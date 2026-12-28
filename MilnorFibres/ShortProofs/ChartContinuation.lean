/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.FlatSymmetries

/-!
# Appendix A.6: the continuation of the chart `Q` along the rotations exists, for all times

PRINTED TEXT (subsection "Symmetries of the flat structure"): "So $Q(\varrho_tz)=e^{\ii t}Q(z)$ for $z\in\cM^\circ$, where $Q$ is continued along $t'\mapsto\varrho_{t'}z$."

HAND PROOF. (1) Short times: let `c` be a flat chart at a regular point `z₁`. After the period map `Φ` it is a tuple `G` of solutions near `x₁`, and `ϱ_s` is the multiplication by `e^(is/κ)`. A solution on a neighbourhood satisfies Euler's equation there, so `G(e^(is/κ)x) = e^(is)G(x)` for small `s` and `x` near `x₁`. So `c(ϱ_s z) = e^(is)c(z)` for small `s` and `z` near `z₁`.
(2) Let `E_s(y) = e^(is) c₀(ϱ_(-s) y)`, near `ϱ_s z₀`. We say that `s` is good if `E_s` is near `ϱ_s z₀` equal to a flat chart. `0` is good. Let `s₁` be any time and `d` a flat chart at `ϱ_(s₁) z₀`. There is a neighbourhood of `s₁` such that for two times `s`, `s'` in it, `d` is a flat chart at `ϱ_s z₀` and `ϱ_(s')z₀`, and `d(y) = e^(i(s'-s)) d(ϱ_(-(s'-s)) y)` near `ϱ_(s')z₀`. If `s` is good, with the chart `d'`, then `d'` and `d` are both flat charts at `ϱ_s z₀`, so `d' = R d` near this point with a real invertible matrix `R`.
So `E_(s')(y) = e^(i(s'-s)) E_s(ϱ_(-(s'-s))y) = R d(y)` near `ϱ_(s')z₀`, and `R d` is a flat chart. So `s'` is good. So the good times are an open and closed set, and all times are good. For `s'` near `s` the same formula says that the charts of `s'` and `s` agree near `ϱ_(s')z₀`.

FIDELITY. The definitions are those of the module FlatSymmetries. `continued_chart`: for the group `ro` of the rotations, each regular `z₀` and each flat chart `c₀` at `z₀` there is a family `c s`, `s` real, of flat charts at `ϱ_s z₀` such that `c 0` is `c₀` near `z₀`, for `s'` near `s` the charts `c s'` and `c s` agree near `ϱ_(s')z₀`, and `c_t(ϱ_t z₀) = e^(it) c₀(z₀)` for all real `t`. With `FlatSymmetries.rotation_continued` the last formula holds for each such family. `W` finite irreducible, `m ≥ 2`. No cited theorem.

Reader verdicts:
- `MilnorFibres.ChartContinuation.continued_chart`: SAME, Section A.6, rotations, Q is continued along the path: The continuation exists from each flat chart at a regular point, with the formula of `rotation_continued`; the same premise on rho.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.ChartContinuation
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM PLZ5
open MilnorFibres.FlatSymmetries
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- a flat chart is a flat chart at each point of its domain -/
theorem mvCh {z₀ z₁ : V × V} {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (h : FCh χ st m z₀ c) (hz : z₁ ∈ c.source) : FCh χ st m z₁ c := ⟨hz, h.dn, h.up⟩

set_option maxHeartbeats 800000 in
include hM hst hm2 in
/-- short times, in one flat chart, uniformly near the point -/
theorem short {ro : ℝ → (V × V) ≃ₜ (V × V)} (hR : IsRot cs χ st m ro) {z₁ : V × V} (hz : ¬ OnMir cs z₁) {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (hc : FCh χ st m z₁ c) :
    ∀ᶠ p : ℝ × (V × V) in 𝓝 ((0 : ℝ), z₁), c (ro p.1 p.2) = Complex.exp ((p.1 : ℂ) * Complex.I) • c p.2 := by
  obtain ⟨Φ', Φ, e₀, hH, hP, hΦ, h0⟩ := at_ex hM χ hm2 hst hz
  have hro : ∀ t z, ro t z = Rt χ m Φ' ((t : ℂ) * Complex.I) z := fun t z => hR.uniq hM χ hm2 hst (rt_rot hM χ hm2 hst hH) t z
  have hk : (ka χ m : ℂ) ≠ 0 := by exact_mod_cast (ka_pos χ m).ne'
  have hTv : ∀ e : Reg cs, TT Φ 1 e = (tv cs).symm (Φ' e.1) := fun e => by
    rw [TT_eq, rm_val, ← hΦ, ← tv_smul, one_smul]; rfl
  let τ : ℝ → ℂ := fun s => (s : ℂ) * Complex.I / ka χ m
  have hTT : ∀ s (e : Reg cs), TT Φ 1 (ex (τ s) e) = ro s (TT Φ 1 e) := fun s e => by
    rw [hro, Rt_apply, hTv, hTv, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]; rfl
  have cτ : Continuous τ := (Complex.continuous_ofReal.mul continuous_const).div_const _
  subst h0
  obtain ⟨G, gs, gG⟩ := ch_sol hM χ hm2 hst hP e₀ hc
  let κ : Reg cs → B → ℂ := fun e => vc cs e.1
  have κe : IsOpenEmbedding κ := (vcH cs).isOpenEmbedding.comp (isOpen_reg cs).isOpenEmbedding_subtypeVal
  have gn : ∀ᶠ e in 𝓝 e₀, (∀ i, SOLM.IsSolm cs χ m (fun z => G z i) (vc cs e.1)) ∧ c (TT Φ 1 e) = G (vc cs e.1) := by
    refine Eventually.and ?_ gG
    refine eventually_all.2 fun i => κe.continuous.continuousAt.eventually (p := fun z => SOLM.IsSolm cs χ m (fun z => G z i) z) ?_
    filter_upwards [(gs i).1.eventually_analyticAt, eventually_eventually_nhds.2 (gs i).2] with z a b using ⟨a, b⟩
  -- a box of times and points
  have hcont : Continuous fun p : ℝ × Reg cs => ex (τ p.1) p.2 := ex_cont.comp ((cτ.comp continuous_fst).prodMk continuous_snd)
  have e00 : ex (τ 0) e₀ = e₀ := (TT_emb (cs := cs) Φ 1).injective (by rw [hTT, hR.zero])
  obtain ⟨S, hS, gS⟩ : ∃ S ∈ 𝓝 e₀, ∀ e ∈ S, (∀ i, SOLM.IsSolm cs χ m (fun z => G z i) (vc cs e.1)) ∧ c (TT Φ 1 e) = G (vc cs e.1) := ⟨_, gn, fun e he => he⟩
  have hn : (fun p : ℝ × Reg cs => ex (τ p.1) p.2) ⁻¹' S ∈ 𝓝 ((0 : ℝ), e₀) := by
    have h1 := hcont.tendsto ((0 : ℝ), e₀)
    dsimp only at h1
    rw [e00] at h1
    exact h1 hS
  obtain ⟨P, hPn, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.1 hn
  obtain ⟨ε, hε, hPb⟩ := Metric.mem_nhds_iff.1 hPn
  have key : ∀ s ∈ Metric.ball (0 : ℝ) ε, ∀ e ∈ Q, c (ro s (TT Φ 1 e)) = Complex.exp ((s : ℂ) * Complex.I) • c (TT Φ 1 e) := fun s hs e he => by
    have hb : ∀ u ∈ Icc (0 : ℝ) 1, (∀ i, SOLM.IsSolm cs χ m (fun z => G z i) (vc cs (ex (τ (u * s)) e).1)) ∧ c (TT Φ 1 (ex (τ (u * s)) e)) = G (vc cs (ex (τ (u * s)) e).1) := fun u hu =>
      gS _ (hPQ (show ((u * s, e) : ℝ × Reg cs) ∈ P ×ˢ Q from ⟨hPb (by
        rw [mem_ball_zero_iff] at hs ⊢
        rw [norm_mul, Real.norm_of_nonneg hu.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt hs), he⟩))
    have hv : ∀ u : ℝ, vc cs (ex (τ (u * s)) e).1 = Complex.exp ((u : ℂ) * τ s) • vc cs e.1 := fun u => by
      rw [show vc cs (ex (τ (u * s)) e).1 = Complex.exp (τ (u * s)) • vc cs e.1 from vc_mv cs _ e.1]; congr 2; simp only [τ]; push_cast; ring
    have hκ : ((m : ℂ) * (χ.order : ℂ) + 2) / 2 = ka χ m := by unfold ka; push_cast; rfl
    have e1 : ((m : ℂ) * (χ.order : ℂ) + 2) / 2 * τ s = (s : ℂ) * Complex.I := by rw [hκ]; exact mul_div_cancel₀ _ hk
    have q1 := (hb 1 ⟨zero_le_one, le_rfl⟩).2
    have q0 := (hb 0 ⟨le_rfl, zero_le_one⟩).2
    rw [hTT, hv] at q1 q0
    simp only [one_mul, zero_mul, hR.zero, Complex.ofReal_one, Complex.ofReal_zero, Complex.exp_zero, one_smul] at q1 q0
    rw [q1, q0]
    funext i
    have h1 := MilnorFibres.Integrable.homogeneous cs χ m (vc cs e.1) (τ s) (fun _ z => G z i) fun u hu => ⟨by
      change SOLM.IsSolm cs χ m (fun z => G z i) (Complex.exp ((u : ℂ) * τ s) • vc cs e.1)
      rw [← hv]; exact (hb u hu).1 i, Eventually.of_forall fun _ => EventuallyEq.rfl⟩
    rw [e1] at h1; exact h1
  have n1 : TT Φ 1 '' Q ∈ 𝓝 (TT Φ 1 e₀) := (TT_emb (cs := cs) Φ 1).isOpenMap.image_mem_nhds hQ
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hε) n1] with p hp
  obtain ⟨h1, e, he, h2⟩ := hp
  rw [← h2]; exact key _ h1 e he

include hM hst hm2 in
/-- two flat charts at one point: one is a real linear function of the other -/
theorem lin_real {z₁ : V × V} (hz : ¬ OnMir cs z₁) {c d : OpenPartialHomeomorph (V × V) (B → ℂ)} (hc : FCh χ st m z₁ c) (hd : FCh χ st m z₁ d) :
    ∃ R : Matrix B B ℝ, ∀ᶠ z in 𝓝 z₁, ∀ i, c z i = ∑ j, (R i j : ℂ) * d z j := by
  have hm : 1 ≤ m := by omega
  obtain ⟨Φ', Φ, e, hH, hP, hΦ, h0⟩ := at_ex hM χ hm2 hst hz
  subst h0
  obtain ⟨G, gs, hG2⟩ := ch_sol hM χ hm2 hst hP e hd
  have hG : AnalyticAt ℂ G (vc cs e.1) := analyticAt_pi_iff.2 fun i => (gs i).1
  obtain ⟨T, hT⟩ := hc.dn
  obtain ⟨S, hS⟩ := hd.up
  let ι : Type := {A : Finset Cl // A ∈ Fs χ st m}
  let L : ι → Matrix B B ℝ := fun p i j => ∑ a ∈ p.1, T p.1 i a * S p.1 a j
  have hct := (TT_emb (cs := cs) Φ 1).continuous
  obtain ⟨q, hq⟩ := glr (cs := cs) (ι := ι) (F := fun e' => TT Φ 1 e') hct hc.src (f := fun p v i => ∑ j, (L p i j : ℂ) * G v j) (fun p =>
      AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.1 hG j)) (by
    filter_upwards [hG2, hct.continuousAt.eventually (d.open_source.mem_nhds hd.src), hct.continuousAt.eventually (c.open_source.mem_nhds hc.src)] with e' j1 j5 j6
    obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst (TT Φ 1 e')
    refine ⟨⟨A, (mem_Fs hM χ hm hst).2 (stc_fac hM χ hm2 hst hA)⟩, funext fun i => ?_⟩
    refine (hT _ j6 A hA i).trans ?_
    rw [← j1]
    change _ = ∑ j, ((∑ a ∈ A, T A i a * S A a j : ℝ) : ℂ) * d (TT Φ 1 e') j
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hS _ j5 A hA a ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring)
  refine ⟨fun i j => L (q i) i j, ?_⟩
  rw [← (TT_emb (cs := cs) Φ 1).map_nhds_eq e]
  refine eventually_map.2 ?_
  filter_upwards [hq, hG2] with e' h1 h2 i
  rw [h1 i, h2]

/-- a matrix that is the identity near a point is the identity -/
theorem id_of_near {R : (B → ℂ) →ₗ[ℂ] (B → ℂ)} {v : B → ℂ} (h : ∀ᶠ w in 𝓝 v, R w = w) : ∀ w, R w = w := fun w => by
  have h1 : ∀ᶠ t : ℂ in 𝓝 0, R (v + t • w) = v + t • w := by
    have hc : Continuous fun t : ℂ => v + t • w := by fun_prop
    have := hc.continuousAt (x := (0 : ℂ))
    refine this.eventually (p := fun w => R w = w) ?_
    simpa using h
  obtain ⟨t, h2, ht⟩ : ∃ t : ℂ, R (v + t • w) = v + t • w ∧ t ∈ ({0}ᶜ : Set ℂ) := ((h1.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have h4 := h.self_of_nhds
  rw [map_add, map_smul, h4] at h2
  exact smul_right_injective _ ht (add_left_cancel h2)

include hM hst hm2 in
/-- two flat charts at one point differ by a real invertible matrix, and the changed chart is a flat chart on the whole domain -/
theorem real_ch {z₁ : V × V} (hz : ¬ OnMir cs z₁) {c d : OpenPartialHomeomorph (V × V) (B → ℂ)} (hc : FCh χ st m z₁ c) (hd : FCh χ st m z₁ d) :
    ∃ d' : OpenPartialHomeomorph (V × V) (B → ℂ), d'.source = d.source ∧ FCh χ st m z₁ d' ∧ (∀ᶠ z in 𝓝 z₁, c z = d' z) ∧ ∃ R : (B → ℂ) →ₗ[ℂ] (B → ℂ), ∀ z, d' z = R (d z) := by
  obtain ⟨R, hR⟩ := lin_real hM χ hm2 hst hz hc hd
  obtain ⟨S, hS⟩ := lin_real hM χ hm2 hst hz hd hc
  let r : (B → ℂ) →ₗ[ℂ] (B → ℂ) := (R.map (fun x : ℝ => (x : ℂ))).mulVecLin
  let s : (B → ℂ) →ₗ[ℂ] (B → ℂ) := (S.map (fun x : ℝ => (x : ℂ))).mulVecLin
  have hr : ∀ᶠ z in 𝓝 z₁, c z = r (d z) := hR.mono fun z h => funext h
  have hs : ∀ᶠ z in 𝓝 z₁, d z = s (c z) := hS.mono fun z h => funext h
  have rs : ∀ w, (r ∘ₗ s) w = w := id_of_near (v := c z₁) (by
    rw [← c.map_nhds_eq hc.src]; refine eventually_map.2 ?_
    filter_upwards [hr, hs] with z a b
    rw [LinearMap.comp_apply, ← b, ← a])
  have sr : ∀ w, (s ∘ₗ r) w = w := id_of_near (v := d z₁) (by
    rw [← d.map_nhds_eq hd.src]; refine eventually_map.2 ?_
    filter_upwards [hr, hs] with z a b
    rw [LinearMap.comp_apply, ← a, ← b])
  let E : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.ofLinear r s (LinearMap.ext rs) (LinearMap.ext sr)
  let d' := d.transHomeomorph E.toContinuousLinearEquiv.toHomeomorph
  have hd' : ∀ z, d' z = r (d z) := fun z => rfl
  have hdd : ∀ z, d z = s (d' z) := fun z => (sr (d z)).symm
  obtain ⟨T, hT⟩ := hd.dn
  obtain ⟨U, hU⟩ := hd.up
  refine ⟨d', rfl, ⟨hd.src, ⟨fun A i a => ∑ j, R i j * T A j a, fun z h A hA i => ?_⟩, ⟨fun A a k => ∑ i, U A a i * S i k, fun z h A hA a ha => ?_⟩⟩, hr, r, hd'⟩
  · have h1 : d' z i = ∑ j, (R i j : ℂ) * d z j := rfl
    rw [h1, Finset.sum_congr rfl fun j _ => by rw [hT z h A hA j]]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  · have h1 : ∀ i, d z i = ∑ k, (S i k : ℂ) * d' z k := fun i => congrFun (hdd z) i
    rw [hU z h A hA a ha, Finset.sum_congr rfl fun i _ => by rw [h1 i]]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

/-- `s` is a good time -/
def Good (χ : Bicolouring cs) (st : B → B) (m : ℕ) (ro : ℝ → (V × V) ≃ₜ (V × V)) (z₀ : V × V) (c₀ : V × V → B → ℂ) (s : ℝ) (d : OpenPartialHomeomorph (V × V) (B → ℂ)) : Prop :=
  FCh χ st m (ro s z₀) d ∧ ∀ᶠ y in 𝓝 (ro s z₀), d y = Complex.exp ((s : ℂ) * Complex.I) • c₀ (ro (-s) y)

include hM hst hm2 in
/-- **the continuation of a flat chart along the rotations** -/
theorem continued_chart {ro : ℝ → (V × V) ≃ₜ (V × V)} (hR : IsRot cs χ st m ro) {z₀ : V × V} (hz : ¬ OnMir cs z₀) {c₀ : OpenPartialHomeomorph (V × V) (B → ℂ)} (h₀ : FCh χ st m z₀ c₀) :
    ∃ c : ℝ → OpenPartialHomeomorph (V × V) (B → ℂ), (∀ᶠ z in 𝓝 z₀, c 0 z = c₀ z) ∧ (∀ s, FCh χ st m (ro s z₀) (c s)) ∧ (∀ s, ∀ᶠ s' in 𝓝 s, ∀ᶠ z in 𝓝 (ro s' z₀), c s' z = c s z) ∧
      ∀ t : ℝ, c t (ro t z₀) = Complex.exp ((t : ℂ) * Complex.I) • c₀ z₀ := by
  have hoff : ∀ s, ¬ OnMir cs (ro s z₀) := fun s => ((MilnorFibres.ShearMirrors.rotation_group cs hM χ m hm2 st hst).2 ro hR s z₀ hz).1
  have cz : Continuous fun s => ro s z₀ := hR.cont.comp (continuous_id.prodMk continuous_const)
  have bk : ∀ s s' y, ro (-(s' - s)) y = ro s (ro (-s') y) := fun s s' y => by rw [← hR.add]; congr 2; ring
  -- one chart serves near a time
  have loc : ∀ s₁ (d : OpenPartialHomeomorph (V × V) (B → ℂ)), FCh χ st m (ro s₁ z₀) d → ∃ ε > 0, ∀ s ∈ Metric.ball s₁ ε, ∀ s' ∈ Metric.ball s₁ ε, ro s z₀ ∈ d.source ∧
      ∀ᶠ y in 𝓝 (ro s' z₀), d y = Complex.exp (((s' - s : ℝ) : ℂ) * Complex.I) • d (ro (-(s' - s)) y) := fun s₁ d hd => by
    obtain ⟨P, hP, N, hN, hPN⟩ := mem_nhds_prod_iff.1 (short hM χ hm2 hst hR (hoff s₁) hd)
    obtain ⟨δ, hδ, hP⟩ := Metric.mem_nhds_iff.1 hP
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (cz.continuousAt.preimage_mem_nhds (inter_mem (interior_mem_nhds.2 hN) (d.open_source.mem_nhds hd.src)))
    refine ⟨min ε (δ / 2), lt_min hε (half_pos hδ), fun s hs s' hs' => ?_⟩
    have a1 := hεN (Metric.ball_subset_ball (min_le_left _ _) hs)
    refine ⟨a1.2, ?_⟩
    have a2 : ro (-(s' - s)) (ro s' z₀) = ro s z₀ := by rw [← hR.add]; congr 2; ring
    have a3 : ∀ᶠ y in 𝓝 (ro s' z₀), ro (-(s' - s)) y ∈ N := (ro (-(s' - s))).continuous.continuousAt.eventually (p := fun z => z ∈ N) (by rw [a2]; exact mem_interior_iff_mem_nhds.1 a1.1)
    have a4 : s' - s ∈ Metric.ball (0 : ℝ) δ := by
      have b1 := (Metric.mem_ball.1 hs).trans_le (min_le_right _ _)
      have b2 := (Metric.mem_ball.1 hs').trans_le (min_le_right _ _)
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      linarith [dist_triangle_right s' s s₁]
    filter_upwards [a3] with y hy
    have a5 := hPN (show ((s' - s, ro (-(s' - s)) y) : ℝ × (V × V)) ∈ P ×ˢ N from ⟨hP a4, hy⟩)
    have a6 : ro (s' - s) (ro (-(s' - s)) y) = y := by rw [← hR.add, add_neg_cancel, hR.zero]
    change d (ro (s' - s) (ro (-(s' - s)) y)) = _ at a5
    rwa [a6] at a5
  have ee : ∀ (s s' : ℝ) (v : B → ℂ), Complex.exp (((s' - s : ℝ) : ℂ) * Complex.I) • Complex.exp ((s : ℂ) * Complex.I) • v = Complex.exp ((s' : ℂ) * Complex.I) • v := fun s s' v => by
    rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  have nr : ∀ s s', Tendsto (fun y => ro (-(s' - s)) y) (𝓝 (ro s' z₀)) (𝓝 (ro s z₀)) := fun s s' => by
    have a2 : ro (-(s' - s)) (ro s' z₀) = ro s z₀ := by rw [← hR.add]; congr 2; ring
    have := (ro (-(s' - s))).continuous.tendsto (ro s' z₀)
    rwa [a2] at this
  have mr : ∀ s s' y, ro (-s) (ro (-(s' - s)) y) = ro (-s') y := fun s s' y => by rw [← hR.add]; congr 2; ring
  have step : ∀ s₁, ∃ ε > 0, ∀ s ∈ Metric.ball s₁ ε, ∀ s' ∈ Metric.ball s₁ ε, (∃ d, Good χ st m ro z₀ c₀ s d) → ∃ d, Good χ st m ro z₀ c₀ s' d := fun s₁ => by
    obtain ⟨d, hd, -⟩ := ch_ex hM χ hm2 hst (hoff s₁)
    obtain ⟨ε, hε, h1⟩ := loc s₁ d hd
    refine ⟨ε, hε, fun s hs s' hs' ⟨d₁, k1, k2⟩ => ?_⟩
    obtain ⟨d', e1, e2, e3, R, e4⟩ := real_ch hM χ hm2 hst (hoff s) k1 (mvCh χ hd (h1 s hs s hs).1)
    refine ⟨d', mvCh χ e2 (by rw [e1]; exact (h1 s' hs' s' hs').1), ?_⟩
    filter_upwards [(h1 s hs s' hs').2, (nr s s').eventually e3, (nr s s').eventually k2] with y j1 j2 j3
    rw [e4, j1, map_smul, ← e4, ← j2, j3, ee, mr]
  have good : ∀ s, ∃ d, Good χ st m ro z₀ c₀ s d := by
    have hU : {s | ∃ d, Good χ st m ro z₀ c₀ s d} = univ := IsClopen.eq_univ ⟨⟨isOpen_iff_mem_nhds.2 fun s hs => ?_⟩, isOpen_iff_mem_nhds.2 fun s hs => ?_⟩ ⟨0, c₀, by rw [hR.zero]; exact h₀, ?_⟩
    · exact fun s => (hU ▸ mem_univ s : s ∈ {s | ∃ d, Good χ st m ro z₀ c₀ s d})
    · obtain ⟨ε, hε, h1⟩ := step s
      filter_upwards [Metric.ball_mem_nhds s hε] with s' hs' h2
      exact hs (h1 s' hs' s (Metric.mem_ball_self hε) h2)
    · obtain ⟨ε, hε, h1⟩ := step s
      filter_upwards [Metric.ball_mem_nhds s hε] with s' hs'
      exact h1 s (Metric.mem_ball_self hε) s' hs' hs
    · refine Eventually.of_forall fun y => ?_
      rw [neg_zero, hR.zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  choose c hc using good
  have hcc : ∀ s, ∀ᶠ s' in 𝓝 s, ∀ᶠ z in 𝓝 (ro s' z₀), c s' z = c s z := fun s => by
    obtain ⟨ε, hε, h1⟩ := loc s (c s) (hc s).1
    filter_upwards [Metric.ball_mem_nhds s hε] with s' hs'
    filter_upwards [(h1 s (Metric.mem_ball_self hε) s' hs').2, (nr s s').eventually (hc s).2, (hc s').2] with y j1 j2 j3
    rw [j1, j2, j3, ee, mr]
  have h00 : ∀ᶠ z in 𝓝 z₀, c 0 z = c₀ z := by
    have := (hc 0).2
    rw [hR.zero] at this
    filter_upwards [this] with y hy
    rw [hy, neg_zero, hR.zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  exact ⟨c, h00, fun s => (hc s).1, hcc, fun t => by rw [rotation_continued hM χ hm2 hst hR hz c (fun s => (hc s).1) hcc t, h00.self_of_nhds]⟩
end MilnorFibres.ChartContinuation
end
#print axioms MilnorFibres.ChartContinuation.continued_chart
