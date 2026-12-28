/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.Translations
import MilnorFibres.ShortProofs.ShearMirrors
import MilnorFibres.ShortProofs.Integrable

/-!
# Appendix A.6: the translations are affine in the flat functions, and the rotations multiply the continued flat chart by `e^(it)`

PRINTED TEXT (subsection "Symmetries of the flat structure"): "On the plane with the coordinates $\Re,\Im$ this product is the rotation by $t$. So $Q(\varrho_tz)=e^{\ii t}Q(z)$ for $z\in\cM^\circ$, where $Q$ is continued along $t'\mapsto\varrho_{t'}z$."
"\emph{Translations.} Let $A_0$ be a face and $u\in\C^{A_0}$. On the open set of the $z$ with $\supp\psi(z)\supset A_0$ and $\psi_a+\Re u_a>0$ for $a\in A_0$ the formula $Q^A\mapsto Q^A+u$, $A\supset A_0$, defines in the same way a homeomorphism $\tau_u$ onto an open set. It keeps the mirrors, is affine in the flat functions and commutes with the elements of $W$ that fix $A_0$."
(before A.10: "The local flat functions are the complex combinations of the components of the maps $Q$.")

HAND PROOF. A flat chart `c` at a regular point is on each star a real linear function of the `Q^A`, and the `Q^A` are real linear functions of `c`.
(1) If two continuous families are given in finitely many charts of stars by linear (affine) formulas, then in flat charts the map is at each point near `z₀` one of finitely many affine maps. After the period map `Φ` the chart is a holomorphic function `G` of `x`, so these are finitely many holomorphic functions of `x`, and a continuous function that has everywhere one of the values of finitely many holomorphic functions on a ball is one of them (`EXTENDM.glr`). So one affine map serves near `z₀`.
For `τ_u` the formulas are `Q^A ↦ Q^A + u`. As `τ_u` is defined only on an open set, we compose it with a retraction of the space onto a small closed ball at `z₀`; this changes nothing near `z₀`. If `z₀` is regular, `τ_u z₀` is regular, because `τ_u` keeps each mirror.
(2) Let `ϱ_t = Φ ∘ e^(it/κ) ∘ Φ⁻¹`, `κ = D/2`, `x₀ = Φ⁻¹(z₀)`. By (1), for the identity, each flat chart is after `Φ` a tuple of solutions of the system of level `m` (a linear combination of a frame). Let `c_s` be the continued charts, and `G_s` the solutions near `e^(is/κ)x₀` with `c_s ∘ Φ = G_s`. For `s'` near `s` the charts agree near `ϱ_(s')z₀`, so `G_(s')` and `G_s` agree near `e^(is'/κ)x₀`: this is a continuation of flat functions along the path `e^(is/κ)x₀`. By (3.2) `G_t(e^(it/κ)x₀) = e^(κ·it/κ) G_0(x₀)`, that is `c_t(ϱ_t z₀) = e^(it) c_0(z₀)`.

FIDELITY. `𝓜` is written as the pairs of vectors of `V`; `Stc χ st m A` is `St(A)`, `QU χ st m A z` is `Q^A(z)`, `Tr χ st m A₀ u` the open set of the text, `u` a function on all vertices that is `0` outside `A₀`; `OnMir cs z`: `z` is on some mirror. `FCh χ st m z₀ c`: `c` is a flat chart at `z₀`, a homeomorphism of a neighbourhood onto an open set of `C^n` such that on each star the coordinates of `c` and the `Q^A_a` are real linear combinations of one another; this is the property of the map `Q` of Lemma A.10, and the local flat functions are the complex combinations of the coordinates of such a `c`.
`translation_affine`: `τ` is any map with the printed formula on the open set; by `Translations.translations` it exists, is unique there and is a homeomorphism onto an open set. For each regular `z₀` of the open set, `τ z₀` is regular, flat charts exist at both points, and for ALL flat charts `c` at `z₀` and `c'` at `τ z₀` there are ONE complex linear map `L` and one vector `b` with `c'(τ z) = L c(z) + b` for all `z` near `z₀`. So for each flat function `g` near `τ z₀` the function `g ∘ τ` is near `z₀` a flat function plus a constant. Flat functions are defined only near regular points, so this is the full text.
`rotation_continued`: `ro` is the group of rotations (`IsRot`; it exists and is unique by `ShearMirrors.rotation_group`), `z₀` is any regular point, `c s` is for each real `s` a flat chart at `ϱ_s z₀`, and for `s'` near `s` the charts `c s'` and `c s` are equal near `ϱ_(s') z₀`: this is `Q` continued along the path. Then `c_t(ϱ_t z₀) = e^(it) c_0(z₀)` for ALL real `t`, with no bound on `|t|`.
`W` finite irreducible, `m ≥ 2`. No cited theorem.

Reader verdicts:
- `MilnorFibres.FlatSymmetries.translation_affine`: SAME, Section A.6, translations, "is affine in the flat functions": One complex affine map near each regular point, for all flat charts; tau is any map with Q^A -> Q^A + u, which is the printed definition of tau_u. The other clauses of the sentence are in `MilnorFibres.Translations.translations`.
- `MilnorFibres.FlatSymmetries.rotation_continued`: SAME, Section A.6, rotations, Q(rho_t z) = e^(it) Q(z): The printed formula for every continuation of Q along the orbit and all real t. The group rho is a premise; `MilnorFibres.ShearMirrors.rotation_group` gives its existence.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.FlatSymmetries
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM PLZ5
open MilnorFibres.Translations
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- each flat chart is after the period map a linear function of a given one -/
theorem lin_ch {Φ : Reg cs ≃ₜ Reg cs} {e : Reg cs} {c₁ c₂ : OpenPartialHomeomorph (V × V) (B → ℂ)} (h1 : FCh χ st m (TT Φ 1 e) c₁) (h2 : FCh χ st m (TT Φ 1 e) c₂)
    {G : (B → ℂ) → B → ℂ} (hG : AnalyticAt ℂ G (vc cs e.1)) (hG2 : ∀ᶠ e' in 𝓝 e, c₂ (TT Φ 1 e') = G (vc cs e'.1)) :
    ∃ L : Matrix B B ℂ, ∀ᶠ e' in 𝓝 e, c₁ (TT Φ 1 e') = L.mulVec (G (vc cs e'.1)) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨T, hT⟩ := h1.dn
  obtain ⟨S, hS⟩ := h2.up
  let ι : Type := {A : Finset Cl // A ∈ Fs χ st m}
  let L : ι → Matrix B B ℂ := fun p i j => ∑ a ∈ p.1, (T p.1 i a : ℂ) * (S p.1 a j : ℂ)
  have hc := (TT_emb (cs := cs) Φ 1).continuous
  have h3 := glr (cs := cs) (ι := ι) (F := fun e' => TT Φ 1 e') hc h1.src (f := fun p v => (L p).mulVec (G v)) (fun p =>
      AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.1 hG j)) (by
    filter_upwards [hG2, hc.continuousAt.eventually (c₂.open_source.mem_nhds h2.src), hc.continuousAt.eventually (c₁.open_source.mem_nhds h1.src)] with e' gs g5 g6
    obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst (TT Φ 1 e')
    refine ⟨⟨A, (mem_Fs hM χ hm hst).2 (stc_fac hM χ hm2 hst hA)⟩, funext fun i => ?_⟩
    refine (hT _ g6 A hA i).trans ?_
    rw [← gs]
    change _ = ∑ j, (∑ a ∈ A, (T A i a : ℂ) * (S A a j : ℂ)) * c₂ (TT Φ 1 e') j
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hS _ g5 A hA a ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring)
  obtain ⟨q, hq⟩ := h3
  exact ⟨fun i j => L (q i) i j, hq.mono fun e' h => funext fun i => h i⟩

theorem tv_off {z₀ : V × V} (hz : ¬ OnMir cs z₀) : tv cs z₀ ∈ Reg cs := (reg_mir _).1 (by
  have : (toVC cs).symm (tv cs z₀) = z₀ := (tv cs).symm_apply_apply _
  rw [this]; exact hz)

include hM hst hm2 in
/-- the data of the period map at a regular point -/
theorem at_ex {z₀ : V × V} (hz : ¬ OnMir cs z₀) : ∃ (Φ' : VC cs ≃ₜ VC cs) (Φ : Reg cs ≃ₜ Reg cs) (e₀ : Reg cs), EXTENDM.IsHolForm cs χ st m Φ' ∧ IsPerReg cs χ st m Φ ∧ (∀ e : Reg cs, Φ' e.1 = (Φ e).1) ∧ TT Φ 1 e₀ = z₀ := by
  obtain ⟨Φ', hH⟩ := MPO.period B W M cs hM χ m hm2 st hst
  obtain ⟨Φ, hΦ, hP, -, -⟩ := restr hH
  refine ⟨Φ', Φ, Φ.symm ⟨_, tv_off hz⟩, hH, hP, hΦ, ?_⟩
  rw [TT_eq, rm_val, Homeomorph.apply_symm_apply, ← tv_smul, one_smul]
  exact (tv cs).symm_apply_apply _

include hM hst hm2 in
/-- a flat chart is after the period map a tuple of solutions -/
theorem ch_sol {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ) (e : Reg cs) {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (h : FCh χ st m (TT Φ 1 e) c) :
    ∃ G : (B → ℂ) → B → ℂ, (∀ i, SOLM.IsSolm cs χ m (fun z => G z i) (vc cs e.1)) ∧ ∀ᶠ e' in 𝓝 e, c (TT Φ 1 e') = G (vc cs e'.1) := by
  obtain ⟨c₁, h1, h2⟩ := ch_ex hM χ hm2 hst (TT_off Φ e)
  obtain ⟨G, ⟨gs, -, -⟩, g4⟩ := h2 Φ hP e rfl
  obtain ⟨L, hL⟩ := lin_ch hM χ hm2 hst h h1 (analyticAt_pi_iff.2 fun i => (gs i).1) g4
  exact ⟨fun v => L.mulVec (G v), fun i => solm_sum cs χ Finset.univ (f := fun j z => G z j) gs (L i), hL⟩

variable {A₀ : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {u : Set ((ℤ × B) × (B →₀ ℝ)) → ℂ}

include hM hst hm2 in
/-- **the translations are affine in the flat functions** -/
theorem translation_affine (hu : ∀ a, a ∉ A₀ → u a = 0) (τ : V × V → V × V)
    (hτ : ∀ z ∈ Tr χ st m A₀ u, ∀ A, z ∈ Stc χ st m A → τ z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (τ z) a = QU χ st m A z a + u a) :
    ∀ z₀ ∈ Tr χ st m A₀ u, ¬ OnMir cs z₀ → ¬ OnMir cs (τ z₀) ∧ (∃ c, FCh χ st m z₀ c) ∧ (∃ c', FCh χ st m (τ z₀) c') ∧
      ∀ c c' : OpenPartialHomeomorph (V × V) (B → ℂ), FCh χ st m z₀ c → FCh χ st m (τ z₀) c' →
        ∃ (L : (B → ℂ) →ₗ[ℂ] (B → ℂ)) (b : B → ℂ), ∀ᶠ z in 𝓝 z₀, z ∈ c.source ∧ τ z ∈ c'.source ∧ c' (τ z) = L (c z) + b := by
  intro z₀ hz₀ hz
  obtain ⟨ho, θ, s1, -, hθ⟩ := translations hM χ hm2 hst hu (A₀ := A₀) (u := u)
  have eθ : ∀ z ∈ Tr χ st m A₀ u, τ z = θ z := fun z h => by
    obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z
    exact (hθ z h).2.2.1 _ A hA (hτ z h A hA).1 (hτ z h A hA).2
  have hoff : ¬ OnMir cs (τ z₀) := by
    rw [eθ z₀ hz₀]
    rintro ⟨w, hw, h1, h2⟩
    obtain ⟨b, hb, b0, hfix⟩ := rf_root' hw
    obtain ⟨q1, q2⟩ := ((hθ z₀ hz₀).2.2.2.1 b hb).1 ⟨(ref_fix b0 hfix _).1 h1, (ref_fix b0 hfix _).1 h2⟩
    exact hz ⟨w, hw, (ref_fix b0 hfix _).2 q1, (ref_fix b0 hfix _).2 q2⟩
  obtain ⟨Φ', Φ, e₀, hH, hP, hΦ, h0⟩ := at_ex hM χ hm2 hst hz
  obtain ⟨c₀, k1, -⟩ := ch_ex hM χ hm2 hst hz
  obtain ⟨c₀', k1', -⟩ := ch_ex hM χ hm2 hst hoff
  refine ⟨hoff, ⟨c₀, k1⟩, ⟨c₀', k1'⟩, fun c c' hc hc' => ?_⟩
  -- a continuous map of the whole space that is `θ` near `z₀`
  let h : V × V ≃ₜ (B → ℂ) := (tv cs).trans (vcH cs)
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((ho.preimage h.symm.continuous).mem_nhds (show h.symm (h z₀) ∈ Tr χ st m A₀ u by rw [h.symm_apply_apply]; exact hz₀))
  let R : (B → ℂ) → B → ℂ := fun v => h z₀ + (r / max r ‖v - h z₀‖) • (v - h z₀)
  have hmx : ∀ v, 0 < max r ‖v - h z₀‖ := fun v => lt_max_of_lt_left hr
  have cR : Continuous R := continuous_const.add ((continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm) fun v => (hmx v).ne').smul (continuous_id.sub continuous_const))
  have bR : ∀ v, h.symm (R v) ∈ Tr χ st m A₀ u := fun v => hb (by
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖h z₀ + (r / max r ‖v - h z₀‖) • (v - h z₀) - h z₀‖ ≤ r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (hmx v).le), div_mul_eq_mul_div, div_le_iff₀ (hmx v)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le)
  have iR : ∀ v ∈ Metric.ball (h z₀) r, R v = v := fun v hv => by
    rw [Metric.mem_ball, dist_eq_norm] at hv
    change h z₀ + (r / max r ‖v - h z₀‖) • (v - h z₀) = v
    rw [max_eq_left hv.le, div_self hr.ne', one_smul, add_sub_cancel]
  let σ : V × V → V × V := fun z => θ (h.symm (R (h z)))
  have cσ : Continuous σ := θ.continuousOn.comp_continuous (h.symm.continuous.comp (cR.comp h.continuous)) fun z => by rw [s1]; exact bR _
  have σn : ∀ᶠ z in 𝓝 z₀, σ z = θ z := by
    filter_upwards [h.continuous.continuousAt.eventually (Metric.ball_mem_nhds (h z₀) hr)] with z hz
    change θ (h.symm (R (h z))) = θ z
    rw [iR _ hz, h.symm_apply_apply]
  have σ0 : σ z₀ = τ z₀ := σn.self_of_nhds.trans (eθ z₀ hz₀).symm
  have aσ : Aff χ st m σ z₀ := by
    obtain ⟨ι, i1, A, A₁, K, k, hK⟩ := (hθ z₀ hz₀).2.2.2.2.2
    refine ⟨ι, i1, A, A₁, K, k, ?_⟩
    filter_upwards [hK, σn] with z ⟨p, gs, g2, g3⟩ g
    exact ⟨p, gs, by rw [g]; exact g2, fun a₁ ha₁ => by rw [g]; exact g3 a₁ ha₁⟩
  subst h0
  obtain ⟨G, gs, g4⟩ := ch_sol hM χ hm2 hst hP e₀ hc
  obtain ⟨L, b, hL⟩ := aff_ch χ cσ (e := e₀) aσ (c₁ := c') (by rw [σ0]; exact hc') hc (analyticAt_pi_iff.2 fun i => (gs i).1) g4
  refine ⟨L.mulVecLin, b, ?_⟩
  have key : ∀ᶠ z in 𝓝 (TT Φ 1 e₀), c' (σ z) = L.mulVecLin (c z) + b := by
    rw [← (TT_emb (cs := cs) Φ 1).map_nhds_eq e₀]
    refine eventually_map.2 ?_
    filter_upwards [hL, g4] with e j1 j2
    rw [j1, j2]; rfl
  have s3 : ∀ᶠ z in 𝓝 (TT Φ 1 e₀), σ z ∈ c'.source := cσ.continuousAt.eventually (c'.open_source.mem_nhds (by rw [σ0]; exact hc'.src))
  filter_upwards [c.open_source.mem_nhds hc.src, s3, key, σn, ho.mem_nhds hz₀] with z a1 a2 a3 a4 a5
  have a6 : τ z = σ z := (eθ z a5).trans a4.symm
  rw [a6]; exact ⟨a1, a2, a3⟩

include hM hst hm2 in
/-- **the rotations multiply the continued chart by `e^(it)`** -/
theorem rotation_continued {ro : ℝ → (V × V) ≃ₜ (V × V)} (hR : IsRot cs χ st m ro) {z₀ : V × V} (hz : ¬ OnMir cs z₀)
    (c : ℝ → OpenPartialHomeomorph (V × V) (B → ℂ)) (hc : ∀ s, FCh χ st m (ro s z₀) (c s)) (hcc : ∀ s, ∀ᶠ s' in 𝓝 s, ∀ᶠ z in 𝓝 (ro s' z₀), c s' z = c s z) :
    ∀ t : ℝ, c t (ro t z₀) = Complex.exp ((t : ℂ) * Complex.I) • c 0 z₀ := by
  intro t
  obtain ⟨Φ', Φ, e₀, hH, hP, hΦ, h0⟩ := at_ex hM χ hm2 hst hz
  have hro : ∀ t z, ro t z = Rt χ m Φ' ((t : ℂ) * Complex.I) z := fun t z => hR.uniq hM χ hm2 hst (rt_rot hM χ hm2 hst hH) t z
  have hk : (ka χ m : ℂ) ≠ 0 := by exact_mod_cast (ka_pos χ m).ne'
  have hTv : ∀ e : Reg cs, TT Φ 1 e = (tv cs).symm (Φ' e.1) := fun e => by
    rw [TT_eq, rm_val, ← hΦ, ← tv_smul, one_smul]; rfl
  let τ : ℝ → ℂ := fun s => (s : ℂ) * Complex.I / ka χ m
  have hTT : ∀ s (e : Reg cs), TT Φ 1 (ex (τ s) e) = ro s (TT Φ 1 e) := fun s e => by
    rw [hro, Rt_apply, hTv, hTv, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]; rfl
  let p : ℝ → Reg cs := fun s => ex (τ s) e₀
  have hp : ∀ s, TT Φ 1 (p s) = ro s z₀ := fun s => by rw [hTT, h0]
  have cτ : Continuous τ := (Complex.continuous_ofReal.mul continuous_const).div_const _
  have cp : Continuous p := ex_cont.comp (cτ.prodMk continuous_const)
  have vp : ∀ s, vc cs (p s).1 = Complex.exp (τ s) • vc cs e₀.1 := fun s => vc_mv cs (τ s) e₀.1
  have hG : ∀ s, ∃ G : (B → ℂ) → B → ℂ, (∀ i, SOLM.IsSolm cs χ m (fun z => G z i) (vc cs (p s).1)) ∧ ∀ᶠ e' in 𝓝 (p s), c s (TT Φ 1 e') = G (vc cs e'.1) := fun s =>
    ch_sol hM χ hm2 hst hP (p s) (by rw [hp]; exact hc s)
  choose G gs g2 using hG
  let κ : Reg cs → B → ℂ := fun e => vc cs e.1
  have κe : IsOpenEmbedding κ := (vcH cs).isOpenEmbedding.comp (isOpen_reg cs).isOpenEmbedding_subtypeVal
  -- the continuation
  have g3 : ∀ s, ∀ᶠ s' in 𝓝 s, ∀ᶠ z in 𝓝 (vc cs (p s').1), G s' z = G s z := fun s => by
    filter_upwards [hcc s, cp.continuousAt.eventually (eventually_eventually_nhds.2 (g2 s))] with s' j1 j2
    have j3 : ∀ᶠ e' in 𝓝 (p s'), c s' (TT Φ 1 e') = c s (TT Φ 1 e') := (TT_emb (cs := cs) Φ 1).continuous.continuousAt.eventually (by rw [hp]; exact j1)
    rw [show vc cs (p s').1 = κ (p s') from rfl, ← κe.map_nhds_eq (p s')]
    refine eventually_map.2 ?_
    filter_upwards [g2 s', j2, j3] with e' q1 q2 q3
    exact q1.symm.trans (q3.trans q2)
  have v0 : p 0 = e₀ := (TT_emb (cs := cs) Φ 1).injective (by rw [hp, h0, hR.zero])
  funext i
  have cm : Continuous fun u : ℝ => u * t := continuous_id.mul continuous_const
  have hpath : ∀ u : ℝ, vc cs (p (u * t)).1 = Complex.exp ((u : ℂ) * τ t) • vc cs e₀.1 := fun u => by
    rw [vp]; congr 2; simp only [τ]; push_cast; ring
  have key := MilnorFibres.Integrable.homogeneous cs χ m (vc cs e₀.1) (τ t) (fun u z => G (u * t) z i) fun u _ => ⟨by
    change SOLM.IsSolm cs χ m (fun z => G (u * t) z i) (Complex.exp ((u : ℂ) * τ t) • vc cs e₀.1)
    rw [← hpath]; exact gs _ i, by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [cm.continuousAt.eventually (g3 (u * t))] with u' j
    rw [hpath] at j
    exact j.mono fun z hz => congrFun hz i⟩
  have hκ : ((m : ℂ) * (χ.order : ℂ) + 2) / 2 = ka χ m := by unfold ka; push_cast; rfl
  have e1 : ((m : ℂ) * (χ.order : ℂ) + 2) / 2 * τ t = (t : ℂ) * Complex.I := by rw [hκ]; exact mul_div_cancel₀ _ hk
  rw [e1] at key
  simp only [one_mul, zero_mul] at key
  rw [← vp] at key
  have q1 := (g2 t).self_of_nhds
  have q2 := (g2 0).self_of_nhds
  rw [hp] at q1
  rw [hp, hR.zero, v0] at q2
  rw [q1, key, Pi.smul_apply, q2]; rfl
end MilnorFibres.FlatSymmetries
end
#print axioms MilnorFibres.FlatSymmetries.translation_affine
#print axioms MilnorFibres.FlatSymmetries.rotation_continued
