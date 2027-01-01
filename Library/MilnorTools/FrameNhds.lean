/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.UpdDerivP
public import Library.MilnorTools.CommZero

@[expose] public section

/-!
# The flow of a real form of solutions

HAND PROOF. Let `R` be a real form of the local solutions on the regular part, and `κ = (m h +
2)/2`. (1) The field. There is one vector field `X` with `df(X) = conj f` for each member `f` of
`R`, because the derivative of a frame is invertible (`fld_iff`). It is smooth and `W`-equivariant.
(2) The bound (`bd`): there is `C` with `|(b, X(z))| ≤ C |(b, z)|` for each positive root `b` and
each regular point `z`. The field obeys the scaling law `X(e^c z) = e^(κ conj c - c m h/2) X(z)`,
because along `t ↦ e^(tc) z` it solves a linear differential equation (`scal`). Multiply `z` by a
number so that each root form is at most a fixed multiple of its real part (`turn`), move the real
part to the chamber by `W`, and make it bounded by a positive factor. So it is sufficient to take `z
= x + iy` with `x` in the chamber, `(α_i, x) ≤ 1` and `|(b, y)| ≤ K (b, x)`. There the edge basis
`p_j` gives `dp_j(X) = ε_j conj p_j` with `|ε_j| = 1` (`field_tube`). At the real point `x` the
determinant of the `dp_j` is bounded from below by means of the product of the root forms
(`det_low`), and with the bounds of the real solutions this gives the estimate (`chamber`).
Gronwall's inequality for the fields with constant coordinates carries it from `x` to `x + iy`
(`trans`, `sector`). (3) The flow. By (2) and Gronwall's inequality the root forms along an integral
curve of `(α/κ) z + β X(z)` stay bounded and away from 0 in bounded time (`noEsc`). So the flow
exists for all times, and it is a one-parameter group that commutes with `W` (`psi_ex`, `phi_ex`).
(4) The values. Along the flow a member `f` of `R` has the derivative `α f + β conj f`, by Euler's
identity for the degree `κ` and by (1). So `f` at the moved point is `exp(α + β conj)` applied to
its value at the start: first for short times with one frame (`step`), then for all times, because
the set of good times is open and closed (`moves`).

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. The hypotheses are `m ≥ 1`, `W` finite and irreducible, a given edge basis `p_j`, and
a real form that on the tube is the real span of multiples `u_j p_j`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace FLOWM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open ORTHM (IsEdgeBasism)

open HREALM (IsRealFormm)

open CLFLOW (gl IsFld BD Moves)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `κ = (m h + 2) / 2` -/
noncomputable def kapm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : ℂ := ((m : ℂ) * (χ.order : ℂ) + 2) / 2

def IsFlowm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (X : Reg cs → B → ℂ) (Φ : ℂ × ℂ → Reg cs → Reg cs) : Prop :=
  (Continuous fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2) ∧ (∀ e, Φ 0 e = e) ∧ (∀ (s t : ℝ) a e, Φ ((s + t) • a) e = Φ (s • a) (Φ (t • a) e)) ∧
    (∀ (a : ℂ × ℂ) (e : Reg cs) (t : ℝ), HasDerivAt (fun t : ℝ => vc cs (Φ (t • a) e).1) ((a.1 / (((m : ℂ) * (χ.order : ℂ) + 2) / 2)) • vc cs (Φ (t • a) e).1 + a.2 • X (Φ (t • a) e)) t) ∧
    (∀ (w : W) a e, Φ a (w • e) = w • Φ a e)

/-- `R` is on the tube the real span of the functions `u_j p_j` -/
def SpanOn (cs : CoxeterSystem M W) (u : B → ℂ) (p : B → (B → ℂ) → ℂ) (R : Reg cs → Set ((B → ℂ) → ℂ)) : Prop :=
  ∀ e : Reg cs, vc cs e.1 ∈ OBEDGE.tube M → ∀ f, f ∈ R e ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * (u i * p i z)

end Def

/-- **THE FLOW AT THE LEVEL `m ≥ 1`.** `W` finite irreducible, `p` the edge basis of level `m`, `R` a real form of the solutions of level `m` that is on the tube the real span of `u_j p_j`, `u_j ≠ 0`. There is a field `X` on the regular points with `df(X) = conj f` for all `f ∈ R`;
it satisfies the inequality `|(u, X(x))| ≤ k |(u, x)|` for all positive roots `u`; and the flows `Φ` of the fields `α x / κ + β X` exist for all real times and move the solutions in `R` by the real matrices `exp(α + β conj)`. The number of nodes and the parity of `m` are not restricted. -/
def UNIT_FLOWM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ ω : B → B →₀ ℝ, F8.IsFundamentalWeights M ω → ∀ p, IsEdgeBasism cs χ m ω p → ∀ u : B → ℂ, (∀ j, u j ≠ 0) → ∀ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealFormm cs χ m R → SpanOn cs u p R →
      ∃ (X : Reg cs → B → ℂ) (Φ : ℂ × ℂ → Reg cs → Reg cs), IsFld cs R X ∧ BD cs X ∧ IsFlowm cs χ m X Φ ∧ Moves cs R Φ (fun a => NormedSpace.exp (gl a))

end FLOWM

namespace FLOWM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open EDGEM (IsRSolm)

open BOUNDM (BVm expand good_tube frame_tube)

open ORTHM (IsFramem)

open HREALM (IsRealFormm EBm EBm.edge isSol_iff sol_sum)

open OBEDGE hiding IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

open CLHREAL hiding IsTurn Via EB TD isSol_iff sol_act sol_sum sol_eqOn sol_ext sol_pre turn_ex turn_uniq turn_uniq' turn_sum turn_congr real_grad UNIT_CLHREAL unitProof_CLHREAL

open CLRFUNIQ (reg_of vc_cont vc_nhds)

open CLFLOW (gl pol IsFld BD Moves gron_two gron_fwd gron_bwd NoEsc flow_ex comb comb_conj XQ ext ext_vc reg_ev Rg Rg_iff Rg_vc Rg_open Rg_wC ord_ne pr_inj box_compact mkR vc_mkR vc_ext lin_ode exp_der exp_exp rco)

open CLFLOWR (RD lv al cb N al_nonneg upd_pos Wall omd om_coord rd Yo gf_Yo gf_Yo_simple Yo_line Yo_oCh Yo_cCh Yo_tube gr vl line_der half_sum prod_RR norm_prodF cvs ex_om pairb form_le_one pr_add pr_smul conn fv turn Rg_smul cas_half to_ch simple_all)

open FLOWMR (IsSm real_bound)

open Topology Filter Set

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Fld

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {X : Reg cs → B → ℂ}

theorem frame_ev {cs : CoxeterSystem M W} {χ : Bicolouring cs} {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFramem cs χ m g e) : ∀ᶠ e' in 𝓝 e, IsFramem cs χ m g e' := by
  have h1 : ∀ᶠ z in 𝓝 (vc cs e.1), (∀ i, IsSolm cs χ m (fun z => g z i) z) ∧ (fderiv ℂ g z).IsInvertible := by
    refine (eventually_all.2 fun i => (h.1 i).1.eventually_analyticAt.and (h.1 i).2.eventually_nhds).and ?_
    obtain ⟨E, hE⟩ := h.2
    have h2 : ContinuousAt (fderiv ℂ g) (vc cs e.1) := (ORTHM.frame_an h).fderiv.continuousAt
    have h3 := E.nhds
    rw [hE] at h3
    filter_upwards [h2.eventually h3] with z hz
    obtain ⟨E', hE'⟩ := hz
    exact ⟨E', hE'⟩
  exact (vc_cont cs).continuousAt.eventually h1

variable {F : Reg cs → Set ((B → ℂ) → ℂ)}

theorem mem_sol (hF : IsRealFormm cs χ m F) {e : Reg cs} {f : (B → ℂ) → ℂ} (hf : f ∈ F e) : IsSolm cs χ m f (vc cs e.1) := by
  obtain ⟨Q, ⟨h1, -⟩, hQ⟩ := hF.1 e
  obtain ⟨c, hc⟩ := (hQ.self_of_nhds f).1 hf
  exact SOLM.isSol_congr cs χ m (hc.mono fun z hz => hz.symm) (sol_sum cs χ m Finset.univ h1 fun i => (c i : ℂ))

theorem inv_iff (hF : IsRealFormm cs χ m F) (w : W) (e : Reg cs) (f : (B → ℂ) → ℂ) : f ∈ F (w • e) ↔ (fun z => f (wC cs w z)) ∈ F e := by
  constructor
  · intro h
    exact hF.2 w e f _ h (Eventually.of_forall fun e' => by rw [wC_vc])
  · intro h
    have h1 : (fun z => f (wC cs w z)) ∈ F (w⁻¹ • (w • e)) := by rwa [inv_smul_smul]
    exact hF.2 w⁻¹ (w • e) _ f h1 (Eventually.of_forall fun e' => by rw [← wC_vc, wC_inv'])

/-- a frame of the real form that is good on a neighbourhood -/
theorem frame_nhds (hR : IsRealFormm cs χ m R) (e : Reg cs) : ∃ Q : (B → ℂ) → B → ℂ, IsFramem cs χ m Q e ∧ ∀ᶠ e' : Reg cs in 𝓝 e, IsFramem cs χ m Q e' ∧ (∀ i, (fun z => Q z i) ∈ R e') ∧
    ∀ f, f ∈ R e' ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e'.1), f z = ∑ i, (c i : ℂ) * Q z i := by
  obtain ⟨Q, h1, h2⟩ := hR.1 e
  refine ⟨Q, h1, ?_⟩
  filter_upwards [h2, frame_ev h1] with e' h3 h4
  refine ⟨h4, fun i => (h3 _).2 ⟨Pi.single i 1, Eventually.of_forall fun z => ?_⟩, h3⟩
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same]; simp

theorem XQ_spec {Q : (B → ℂ) → B → ℂ} {e : Reg cs} (hQ : IsFramem cs χ m Q e) (i : B) : fderiv ℂ (fun z => Q z i) (vc cs e.1) (XQ Q (vc cs e.1)) = starRingEnd ℂ (Q (vc cs e.1) i) := by
  obtain ⟨h1, L, hL⟩ := hQ
  rw [← fd_coord (fun i => (h1 i).1.differentiableAt) _ i, XQ, ← hL, ContinuousLinearMap.inverse_equiv]
  show L (L.symm _) i = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem XQ_uniq {Q : (B → ℂ) → B → ℂ} {e : Reg cs} (hQ : IsFramem cs χ m Q e) {v : B → ℂ} (hv : ∀ i, fderiv ℂ (fun z => Q z i) (vc cs e.1) v = starRingEnd ℂ (Q (vc cs e.1) i)) : v = XQ Q (vc cs e.1) := by
  have h2 := XQ_spec cs hQ
  obtain ⟨h1, L, hL⟩ := hQ
  apply L.injective
  funext i
  have h3 : ∀ w, L w i = fderiv ℂ (fun z => Q z i) (vc cs e.1) w := fun w => by rw [← fd_coord (fun i => (h1 i).1.differentiableAt) w i, ← hL]; rfl
  rw [h3, h3, hv, h2]

theorem fld_iff (hR : IsRealFormm cs χ m R) (e : Reg cs) : ∃! v : B → ℂ, ∀ f ∈ R e, fderiv ℂ f (vc cs e.1) v = starRingEnd ℂ (f (vc cs e.1)) := by
  obtain ⟨Q, h1, h2⟩ := frame_nhds cs hR e
  obtain ⟨-, h3, h4⟩ := h2.self_of_nhds
  refine ⟨XQ Q (vc cs e.1), fun f hf => ?_, fun v hv => XQ_uniq cs h1 fun i => hv _ (h3 i)⟩
  obtain ⟨c, hc⟩ := (h4 f).1 hf
  exact comb_conj (fun i => (h1.1 i).1.differentiableAt) hc (XQ_spec cs h1)

theorem fld_ex (hR : IsRealFormm cs χ m R) : ∃ X, IsFld cs R X := ⟨fun e => (fld_iff cs hR e).choose, fun e => (fld_iff cs hR e).choose_spec.1⟩

variable {X : Reg cs → B → ℂ}

theorem fld_XQ (hX : IsFld cs R X) {Q : (B → ℂ) → B → ℂ} {e : Reg cs} (hQ : IsFramem cs χ m Q e) (h : ∀ i, (fun z => Q z i) ∈ R e) : X e = XQ Q (vc cs e.1) := XQ_uniq cs hQ fun i => hX e _ (h i)

/-- the field commutes with `W` -/
theorem fld_equiv (hR : IsRealFormm cs χ m R) (hX : IsFld cs R X) (w : W) (e : Reg cs) : X (w • e) = wC cs w (X e) := by
  refine (fld_iff cs hR (w • e)).unique (hX _) fun f hf => ?_
  have h1 := (inv_iff cs hR w e f).1 hf
  have h2 := hX e _ h1
  have h3 : wC cs w (vc cs e.1) = vc cs (w • e).1 := wC_vc cs w e.1
  have h4 : DifferentiableAt ℂ f (wC cs w (vc cs e.1)) := by rw [h3]; exact (mem_sol cs hR hf).1.differentiableAt
  have h5 : HasFDerivAt (fun z => f (wC cs w z)) ((fderiv ℂ f (wC cs w (vc cs e.1))).comp (wC cs w)) (vc cs e.1) := h4.hasFDerivAt.comp _ (wC cs w).hasFDerivAt
  rw [h5.fderiv] at h2
  rw [← h3]; exact h2

theorem ext_smooth (hR : IsRealFormm cs χ m R) (hX : IsFld cs R X) (e : Reg cs) (n : ℕ) : ContDiffAt ℝ n (ext cs X) (vc cs e.1) := by
  obtain ⟨Q, h1, h2⟩ := frame_nhds cs hR e
  have h3 : ext cs X =ᶠ[𝓝 (vc cs e.1)] XQ Q := by
    filter_upwards [reg_ev cs e, vc_nhds cs e h2] with z ⟨e', he'⟩ h4
    obtain ⟨h5, h6, -⟩ := h4 e' he'
    rw [← he', ext_vc, fld_XQ cs hX h5 h6]
  refine ContDiffAt.congr_of_eventuallyEq ?_ h3
  have hQ := ORTHM.frame_an h1
  have h4' : ContDiffAt ℂ n (fun z => (fderiv ℂ Q z).inverse) (vc cs e.1) := by
    obtain ⟨L, hL⟩ := h1.2
    have h5 : ContDiffAt ℂ n ContinuousLinearMap.inverse (fderiv ℂ Q (vc cs e.1)) := by rw [← hL]; exact contDiffAt_map_inverse L
    exact h5.comp _ hQ.fderiv.contDiffAt
  have h4 : ContDiffAt ℝ n (fun z => (fderiv ℂ Q z).inverse) (vc cs e.1) := h4'.restrict_scalars ℝ
  have h5 : ContDiffAt ℝ n (fun z i => starRingEnd ℂ (Q z i)) (vc cs e.1) := contDiffAt_pi.2 fun i => by
    have h6 : ContDiffAt ℝ n (fun z => Q z i) (vc cs e.1) := (h1.1 i).1.contDiffAt.restrict_scalars ℝ
    exact Complex.conjCLE.contDiff.contDiffAt.comp _ h6
  have h6 : ContDiffAt ℝ n (fun z => ((fderiv ℂ Q z).inverse).restrictScalars ℝ) (vc cs e.1) := (ContinuousLinearMap.restrictScalarsL ℂ (B → ℂ) (B → ℂ) ℝ ℝ).contDiff.contDiffAt.comp _ h4
  exact h6.clm_apply h5

theorem kapm_ne {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : kapm χ m ≠ 0 := by
  have : ((m : ℂ) * (χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m * χ.order + 1))
  exact div_ne_zero this two_ne_zero

/-- the field `α x / κ + β X` -/
noncomputable def fdm (χ : Bicolouring cs) (m : ℕ) (X : Reg cs → B → ℂ) (a : ℂ × ℂ) (z : B → ℂ) : B → ℂ := (a.1 / kapm χ m) • z + a.2 • ext cs X z

/-- the same with the parameters as constant coordinates -/
noncomputable def Zfm (χ : Bicolouring cs) (m : ℕ) (X : Reg cs → B → ℂ) (p : (ℂ × ℂ) × (B → ℂ)) : (ℂ × ℂ) × (B → ℂ) := (0, fdm cs χ m X p.1 p.2)

theorem Zf_smooth (hR : IsRealFormm cs χ m R) (hX : IsFld cs R X) {p : (ℂ × ℂ) × (B → ℂ)} (hp : p.2 ∈ Rg cs) : ContDiffAt ℝ 1 (Zfm cs χ m X) p := by
  obtain ⟨e, he⟩ := (Rg_iff cs).1 hp
  have h1 : ContDiffAt ℝ 1 (ext cs X) p.2 := by rw [← he]; exact ext_smooth cs hR hX e 1
  have h2 : ContDiffAt ℝ 1 (fun p : (ℂ × ℂ) × (B → ℂ) => ext cs X p.2) p := h1.comp p contDiffAt_snd
  have h3 : ContDiffAt ℝ 1 (fun p : (ℂ × ℂ) × (B → ℂ) => p.1.1 / kapm χ m) p := (contDiffAt_fst.fst).div_const _
  exact contDiffAt_const.prodMk ((h3.smul contDiffAt_snd).add ((contDiffAt_fst.snd).smul h2))

theorem noEsc (hM : IsIrreducible M) (hBD : BD cs X) : NoEsc {p : (ℂ × ℂ) × (B → ℂ) | p.2 ∈ Rg cs} (Zfm cs χ m X) := by
  classical
  obtain ⟨c, hc⟩ := hBD
  intro K hK hKU T hT
  have hc' : ∀ z ∈ Rg cs, ∀ b ∈ PR cs, ‖pr M b (ext cs X z)‖ ≤ |c| * ‖pr M b z‖ := fun z hz b hb => by
    obtain ⟨e, rfl⟩ := (Rg_iff cs).1 hz
    rw [ext_vc]
    exact (hc e ⟨b, (F16.CpfApi.mem_aPos cs b).2 (Or.inl ((mem_PR cs).1 hb))⟩ ((mem_PR cs).1 hb).2).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _))
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isCompact_empty, empty_subset _, fun ρ _ _ γ h => absurd h (notMem_empty _)⟩
  obtain ⟨A, hA⟩ := hK.isBounded.exists_norm_le
  have hA0 : 0 ≤ A := let ⟨x, hx⟩ := hne; (norm_nonneg x).trans (hA x hx)
  have hlow : ∃ m1 > 0, ∀ p ∈ K, ∀ b ∈ PR cs, m1 ≤ ‖pr M b p.2‖ := by
    have h1 : ∀ b ∈ PR cs, ∃ m1 > 0, ∀ p ∈ K, m1 ≤ ‖pr M b p.2‖ := fun b hb => by
      obtain ⟨p₀, hp₀, h2⟩ := hK.exists_isMinOn hne (((pr M b).continuous.comp continuous_snd).norm.continuousOn)
      exact ⟨_, norm_pos_iff.2 (hKU hp₀ b hb), fun p hp => h2 hp⟩
    choose! m1 hm0 hm using h1
    by_cases hP : (PR cs).Nonempty
    · exact ⟨(PR cs).inf' hP m1, (Finset.lt_inf'_iff hP).2 hm0, fun p hp b hb => (Finset.inf'_le m1 hb).trans (hm b hb p hp)⟩
    · exact ⟨1, one_pos, fun p _ b hb => absurd ⟨b, hb⟩ hP⟩
  obtain ⟨m1, hm0, hm⟩ := hlow
  have hup : ∃ M₀, ∀ p ∈ K, ∀ b ∈ PR cs, ‖pr M b p.2‖ ≤ M₀ := by
    refine ⟨(∑ b ∈ PR cs, ‖pr M b‖) * A, fun p hp b hb => ((pr M b).le_opNorm _).trans ?_⟩
    exact mul_le_mul (Finset.single_le_sum (f := fun b => ‖pr M b‖) (fun _ _ => norm_nonneg _) hb) ((norm_snd_le p).trans (hA p hp)) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨M₀, hM₀⟩ := hup
  set c₁ : ℝ := A / ‖kapm χ m‖ + A * |c| with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  obtain ⟨k1, k2⟩ := box_compact cs hM χ (m := m1) (M₀ := M₀) (k := Real.exp (c₁ * T)) hm0
  refine ⟨Metric.closedBall 0 A ×ˢ _, (isCompact_closedBall (0 : ℂ × ℂ) A).prod k1, fun p hp => k2 hp.2, ?_⟩
  intro ρ hρ hρ0 γ h0 hγ t ht
  have h0t : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hpar : ∀ t ∈ Icc (-T) T, (γ t).1 = (γ 0).1 := fun t ht => by
    have h1 := gron_two (y := fun t => (γ t).1 - (γ 0).1) (y' := fun _ => 0) (T := T) (c := 0) le_rfl (fun t ht => by
      have h2 : HasDerivWithinAt (fun t => (γ t).1) ((ρ (γ t) • Zfm cs χ m X (γ t)).1) (Icc (-T) T) t := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (B → ℂ)).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
      have h3 : (ρ (γ t) • Zfm cs χ m X (γ t)).1 = 0 := by rw [Prod.smul_fst]; exact smul_zero _
      rw [h3] at h2
      exact h2.sub_const (γ 0).1) (fun t _ => by simp) t ht
    have h2 := h1.1
    simp only [sub_self, norm_zero, mul_zero] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  have hpA : ‖(γ 0).1‖ ≤ A := (norm_fst_le _).trans (hA _ h0)
  refine ⟨by rw [mem_closedBall_zero_iff, hpar t ht]; exact hpA, fun b hb => ?_⟩
  have h1 := gron_two (y := fun t => pr M b (γ t).2) (y' := fun t => pr M b (ρ (γ t) • Zfm cs χ m X (γ t)).2) (T := T) hc₁0 (fun t ht => by
    exact (((pr M b).restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (B → ℂ))).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)) (fun s hs => by
    show ‖pr M b (ρ (γ s) • fdm cs χ m X (γ s).1 (γ s).2)‖ ≤ c₁ * ‖pr M b (γ s).2‖
    by_cases hU : (γ s).2 ∈ Rg cs
    · rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hρ _).1]
      have h2 : ‖pr M b (fdm cs χ m X (γ s).1 (γ s).2)‖ ≤ c₁ * ‖pr M b (γ s).2‖ := by
        rw [fdm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_div, hpar s hs, hc₁, add_mul]
        have h3 : ‖(γ 0).1.1‖ ≤ A := (norm_fst_le _).trans hpA
        have h4 : ‖(γ 0).1.2‖ ≤ A := (norm_snd_le _).trans hpA
        refine add_le_add (by gcongr) ?_
        rw [mul_assoc]
        exact mul_le_mul h4 (hc' _ hU b hb) (norm_nonneg _) hA0
      calc ρ (γ s) * ‖pr M b (fdm cs χ m X (γ s).1 (γ s).2)‖ ≤ 1 * ‖pr M b (fdm cs χ m X (γ s).1 (γ s).2)‖ := mul_le_mul_of_nonneg_right (hρ _).2 (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h2
    · rw [hρ0 _ hU, zero_smul, map_zero, norm_zero]; positivity) t ht
  exact ⟨h1.1.trans (mul_le_mul_of_nonneg_left (hM₀ _ h0 b hb) (Real.exp_pos _).le), (hm _ h0 b hb).trans h1.2⟩

/-- **the flows of all fields `α x / κ + β X`** -/
theorem psi_ex (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) (hX : IsFld cs R X) (hBD : BD cs X) :
    ∃ ψ : ℝ → ℂ × ℂ → (B → ℂ) → B → ℂ, (∀ a, ∀ z ∈ Rg cs, ψ 0 a z = z ∧ ∀ t, ψ t a z ∈ Rg cs ∧ HasDerivAt (fun t => ψ t a z) (fdm cs χ m X a (ψ t a z)) t) ∧
      ContinuousOn (fun q : ℝ × (ℂ × ℂ) × (B → ℂ) => ψ q.1 q.2.1 q.2.2) {q | q.2.2 ∈ Rg cs} ∧
      ∀ a, ∀ γ : ℝ → B → ℂ, (∀ t, γ t ∈ Rg cs ∧ HasDerivAt γ (fdm cs χ m X a (γ t)) t) → ∀ t, γ t = ψ t a (γ 0) := by
  obtain ⟨Φ, h1, h2, h3⟩ := flow_ex (U := {p : (ℂ × ℂ) × (B → ℂ) | p.2 ∈ Rg cs}) ((Rg_open cs).preimage continuous_snd) (fun p hp => Zf_smooth cs hR hX hp) (noEsc cs (χ := χ) (m := m) hM hBD)
  have hpar : ∀ p : (ℂ × ℂ) × (B → ℂ), p.2 ∈ Rg cs → ∀ t, (Φ t p).1 = p.1 := fun p hp t => by
    have h4 : ∀ t, HasDerivAt (fun t => (Φ t p).1) 0 t := fun t => (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (B → ℂ)).hasFDerivAt.comp_hasDerivAt t ((h1 p hp).2 t).2
    have h5 := is_const_of_deriv_eq_zero (fun t => (h4 t).differentiableAt) (fun t => (h4 t).deriv) t 0
    refine h5.trans ?_
    rw [(h1 p hp).1]
  refine ⟨fun t a z => (Φ t (a, z)).2, fun a z hz => ⟨by show (Φ 0 (a, z)).2 = z; rw [(h1 (a, z) hz).1], fun t => ⟨((h1 (a, z) hz).2 t).1, ?_⟩⟩, ?_, fun a γ hγ t => ?_⟩
  · have h4 := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (B → ℂ)).hasFDerivAt.comp_hasDerivAt t ((h1 (a, z) hz).2 t).2
    have h5 : (Zfm cs χ m X (Φ t (a, z))).2 = fdm cs χ m X a (Φ t (a, z)).2 := by rw [Zfm, hpar (a, z) hz]
    rw [← h5]; exact h4
  · exact (h2.mono fun q hq => ⟨mem_univ _, hq⟩).snd
  · have h4 := h3 (fun t => (a, γ t)) (fun t => ⟨(hγ t).1, (hasDerivAt_const t a).prodMk (hγ t).2⟩) t
    exact congrArg Prod.snd h4

theorem ext_wC (hR : IsRealFormm cs χ m R) (hX : IsFld cs R X) (w : W) {z : B → ℂ} (hz : z ∈ Rg cs) : ext cs X (wC cs w z) = wC cs w (ext cs X z) := by
  obtain ⟨e, rfl⟩ := (Rg_iff cs).1 hz
  rw [wC_vc, ext_vc]
  exact (ext_vc cs X (w • e)).trans (fld_equiv cs hR hX w e)

theorem fd_smul (t : ℝ) (a : ℂ × ℂ) (z : B → ℂ) : fdm cs χ m X (t • a) z = t • fdm cs χ m X a z := by
  funext i
  simp only [fdm, Pi.add_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul]
  ring

theorem phi_ex (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) (hX : IsFld cs R X) (hBD : BD cs X) : ∃ Φ, IsFlowm cs χ m X Φ := by
  obtain ⟨ψ, h1, h2, h3⟩ := psi_ex cs hM hR hX hBD
  have hsc : ∀ a, ∀ z ∈ Rg cs, ∀ s t : ℝ, ψ (s * t) a z = ψ s (t • a) z := fun a z hz s t => by
    have h4 := h3 (t • a) (fun s => ψ (s * t) a z) (fun s => ⟨((h1 a z hz).2 _).1, by
      rw [fd_smul]
      exact ((h1 a z hz).2 (s * t)).2.scomp s (by simpa using (hasDerivAt_id s).mul_const t)⟩) s
    rw [h4]
    simp only [zero_mul]
    rw [(h1 a z hz).1]
  have hadd : ∀ a, ∀ z ∈ Rg cs, ∀ s t : ℝ, ψ (s + t) a z = ψ s a (ψ t a z) := fun a z hz s t => by
    have h4 := h3 a (fun s => ψ (s + t) a z) (fun s => ⟨((h1 a z hz).2 _).1, by
      have := ((h1 a z hz).2 (s + t)).2.scomp s ((hasDerivAt_id s).add_const t)
      rw [one_smul] at this; exact this⟩) s
    rw [h4]; simp only [zero_add]
  have hW : ∀ (w : W) a, ∀ z ∈ Rg cs, ∀ t, ψ t a (wC cs w z) = wC cs w (ψ t a z) := fun w a z hz t => by
    have h4 := h3 a (fun t => wC cs w (ψ t a z)) (fun s => ⟨Rg_wC cs w ((h1 a z hz).2 s).1, by
      have h5 : fdm cs χ m X a (wC cs w (ψ s a z)) = wC cs w (fdm cs χ m X a (ψ s a z)) := by
        rw [fdm, fdm, ext_wC cs hR hX w ((h1 a z hz).2 s).1, map_add, map_smul, map_smul]
      rw [h5]
      exact ((wC cs w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s ((h1 a z hz).2 s).2⟩) t
    rw [h4]
    simp only [(h1 a z hz).1]
  let Φ : ℂ × ℂ → Reg cs → Reg cs := fun a e => mkR cs (ψ 1 a (vc cs e.1)) ((h1 a _ (Rg_vc cs e)).2 1).1
  have hΦ : ∀ a e, vc cs (Φ a e).1 = ψ 1 a (vc cs e.1) := fun a e => vc_mkR cs _ _
  have hΦt : ∀ (t : ℝ) a e, vc cs (Φ (t • a) e).1 = ψ t a (vc cs e.1) := fun t a e => by rw [hΦ, ← hsc a _ (Rg_vc cs e), one_mul]
  refine ⟨Φ, ?_, fun e => ?_, fun s t a e => ?_, fun a e t => ?_, fun w a e => ?_⟩
  · refine Continuous.subtype_mk ((vcH cs).symm.continuous.comp ?_) _
    exact h2.comp_continuous (f := fun q : (ℂ × ℂ) × Reg cs => ((1 : ℝ), q.1, vc cs q.2.1)) (continuous_const.prodMk (continuous_fst.prodMk ((vc_cont cs).comp continuous_snd))) fun q => Rg_vc cs q.2
  · have h4 := hΦt 0 0 e
    rw [zero_smul, (h1 0 _ (Rg_vc cs e)).1] at h4
    exact vc_ext cs h4
  · refine vc_ext cs ?_
    rw [hΦt, hΦt, hΦt, hadd a _ (Rg_vc cs e)]
  · have h4 := ((h1 a _ (Rg_vc cs e)).2 t).2
    have h5 : (fun t : ℝ => vc cs (Φ (t • a) e).1) = fun t => ψ t a (vc cs e.1) := funext fun t => hΦt t a e
    rw [h5, ← ext_vc cs X, hΦt]
    exact h4
  · refine vc_ext cs ?_
    have h4 : vc cs (w • e : Reg cs).1 = wC cs w (vc cs e.1) := (wC_vc cs w e.1).symm
    have h5 : vc cs (w • Φ a e : Reg cs).1 = wC cs w (vc cs (Φ a e).1) := (wC_vc cs w (Φ a e).1).symm
    rw [h5, hΦ, hΦ, h4, hW w a _ (Rg_vc cs e)]

variable {Φ : ℂ × ℂ → Reg cs → Reg cs}

theorem step (hR : IsRealFormm cs χ m R) (hX : IsFld cs R X) (hΦ : IsFlowm cs χ m X Φ) (a₀ : ℂ × ℂ) (e₀ : Reg cs) : ∃ (Q : (B → ℂ) → B → ℂ) (ε : ℝ) (N : Set ((ℂ × ℂ) × Reg cs)), 0 < ε ∧ IsOpen N ∧ (a₀, e₀) ∈ N ∧
    ∀ q ∈ N, ∀ s : ℝ, |s| < ε → (∀ c, rco Q c ∈ R (Φ (s • q.1) q.2)) ∧ (∀ f ∈ R (Φ (s • q.1) q.2), ∃ c, f =ᶠ[𝓝 (vc cs (Φ (s • q.1) q.2).1)] rco Q c) ∧
      ∀ c, rco Q c (vc cs (Φ (s • q.1) q.2).1) = NormedSpace.exp (s • gl q.1) (rco Q c (vc cs q.2.1)) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hΦ
  obtain ⟨Q, -, hQ⟩ := frame_nhds cs hR e₀
  have hc : Continuous fun r : ℝ × ((ℂ × ℂ) × Reg cs) => Φ (r.1 • r.2.1) r.2.2 := h1.comp ((continuous_fst.smul (continuous_snd.fst)).prodMk continuous_snd.snd)
  have h5 : ∀ᶠ r : ℝ × ((ℂ × ℂ) × Reg cs) in 𝓝 (0, (a₀, e₀)), IsFramem cs χ m Q (Φ (r.1 • r.2.1) r.2.2) ∧ (∀ i, (fun z => Q z i) ∈ R (Φ (r.1 • r.2.1) r.2.2)) ∧
      ∀ f, f ∈ R (Φ (r.1 • r.2.1) r.2.2) ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs (Φ (r.1 • r.2.1) r.2.2).1), f z = ∑ i, (c i : ℂ) * Q z i := by
    have h6 := hc.tendsto (0, (a₀, e₀))
    simp only [zero_smul, h2] at h6
    exact h6.eventually hQ
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h5
  obtain ⟨pa, hpa, pb, hpb, h6⟩ := h5
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hpa
  obtain ⟨N, hN, hNo, hN0⟩ := eventually_nhds_iff.1 hpb
  refine ⟨Q, ε, N, hε, hNo, hN0, fun q hq s hs => ?_⟩
  have key : ∀ s : ℝ, |s| < ε → IsFramem cs χ m Q (Φ (s • q.1) q.2) ∧ (∀ i, (fun z => Q z i) ∈ R (Φ (s • q.1) q.2)) ∧
      ∀ f, f ∈ R (Φ (s • q.1) q.2) ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs (Φ (s • q.1) q.2).1), f z = ∑ i, (c i : ℂ) * Q z i := fun s hs => h6 (hεs (by simpa using hs)) (hN q hq)
  have hmem : ∀ c, ∀ s : ℝ, |s| < ε → rco Q c ∈ R (Φ (s • q.1) q.2) := fun c s hs => ((key s hs).2.2 _).2 ⟨c, Eventually.of_forall fun z => rfl⟩
  refine ⟨fun c => hmem c s hs, fun f hf => ((key s hs).2.2 f).1 hf, fun c => ?_⟩
  have h7 := lin_ode (L := gl q.1) (u := fun s : ℝ => rco Q c (vc cs (Φ (s • q.1) q.2).1)) (ε := ε) (fun s hs => ?_) s hs
  · simp only [zero_smul, h2] at h7
    exact h7
  · have h8 := hmem c s hs
    have h9 := mem_sol cs hR h8
    have h10 : HasFDerivAt (rco Q c) ((fderiv ℂ (rco Q c) (vc cs (Φ (s • q.1) q.2).1)).restrictScalars ℝ) (vc cs (Φ (s • q.1) q.2).1) := h9.1.differentiableAt.hasFDerivAt.restrictScalars ℝ
    have h11 := h10.comp_hasDerivAt s (h4 q.1 q.2 s)
    have h12 : fderiv ℂ (rco Q c) (vc cs (Φ (s • q.1) q.2).1) (vc cs (Φ (s • q.1) q.2).1) = (((m : ℂ) * (χ.order : ℂ) + 2) / 2) * rco Q c (vc cs (Φ (s • q.1) q.2).1) := h9.2.self_of_nhds.2
    have h13 := hX _ _ h8
    have h14 : gl q.1 (rco Q c (vc cs (Φ (s • q.1) q.2).1)) = ((fderiv ℂ (rco Q c) (vc cs (Φ (s • q.1) q.2).1)).restrictScalars ℝ) ((q.1.1 / (((m : ℂ) * (χ.order : ℂ) + 2) / 2)) • vc cs (Φ (s • q.1) q.2).1 + q.1.2 • X (Φ (s • q.1) q.2)) := by
      rw [ContinuousLinearMap.coe_restrictScalars', map_add, map_smul, map_smul, h12, h13, smul_eq_mul, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (show ((m : ℂ) * (χ.order : ℂ) + 2) / 2 ≠ 0 from kapm_ne χ m)]
      simp [gl]
    rw [h14]; exact h11

theorem moves (hR : IsRealFormm cs χ m R) (hX : IsFld cs R X) (hΦ : IsFlowm cs χ m X Φ) : Moves cs R Φ (fun a => NormedSpace.exp (gl a)) := by
  intro a e f hf
  have hstep := step cs hR hX hΦ
  obtain ⟨h1, h2, h3, h4, -⟩ := hΦ
  have hc : Continuous fun r : ℝ × ((ℂ × ℂ) × Reg cs) => Φ (r.1 • r.2.1) r.2.2 := h1.comp ((continuous_fst.smul (continuous_snd.fst)).prodMk continuous_snd.snd)
  let P : ℝ → Prop := fun t => ∃ f' ∈ R (Φ (t • a) e), ∀ᶠ r : ℝ × ((ℂ × ℂ) × Reg cs) in 𝓝 (t, (a, e)), f' (vc cs (Φ (r.1 • r.2.1) r.2.2).1) = NormedSpace.exp (r.1 • gl r.2.1) (f (vc cs r.2.2.1))
  have hexp : ∀ (s t : ℝ) (L : ℂ →L[ℝ] ℂ) (v : ℂ), NormedSpace.exp (s • L) (NormedSpace.exp (t • L) v) = NormedSpace.exp ((s + t) • L) v := fun s t L v => by
    exact (exp_exp s t L v)
  have loc : ∀ t₀ : ℝ, ∃ δ > 0, ∀ t₁ t₂, |t₁ - t₀| < δ → |t₂ - t₀| < δ → P t₁ → P t₂ := fun t₀ => by
    obtain ⟨Q, ε, N, hε, hNo, hN0, hN⟩ := hstep a (Φ (t₀ • a) e)
    have h5 : ∀ᶠ t in 𝓝 t₀, (a, Φ (t • a) e) ∈ N := by
      have h6 : Continuous fun t : ℝ => (a, Φ (t • a) e) := continuous_const.prodMk (hc.comp (f := fun t : ℝ => (t, (a, e))) (by fun_prop))
      exact h6.continuousAt.eventually_mem (hNo.mem_nhds hN0)
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 h5
    refine ⟨min δ (ε / 2), lt_min hδ (by linarith), fun t₁ t₂ ht₁ ht₂ => ?_⟩
    rintro ⟨f', hf', hP⟩
    have hN1 := hδs (show dist t₁ t₀ < δ from ht₁.trans_le (min_le_left _ _))
    have hN2 := hδs (show dist t₂ t₀ < δ from ht₂.trans_le (min_le_left _ _))
    have h6 := hN _ hN1 0 (by simpa using hε)
    simp only [zero_smul, h2] at h6
    obtain ⟨c, hc'⟩ := h6.2.1 f' hf'
    have h7 := hN _ hN2 0 (by simpa using hε)
    simp only [zero_smul, h2] at h7
    refine ⟨rco Q c, h7.1 c, ?_⟩
    have ht : |t₂ - t₁| < ε := by
      have a1 := ht₁.trans_le (min_le_right δ (ε / 2)); have a2 := ht₂.trans_le (min_le_right δ (ε / 2))
      rw [abs_lt] at *; constructor <;> linarith
    have c1 : Continuous fun r : ℝ × ((ℂ × ℂ) × Reg cs) => |r.1 - t₁| := by fun_prop
    have c2 : Continuous fun r : ℝ × ((ℂ × ℂ) × Reg cs) => Φ (t₁ • r.2.1) r.2.2 := hc.comp (continuous_const.prodMk continuous_snd)
    have c3 : Continuous fun r : ℝ × ((ℂ × ℂ) × Reg cs) => (r.2.1, Φ (t₁ • r.2.1) r.2.2) := continuous_snd.fst.prodMk c2
    have c4 : Tendsto (fun r : ℝ × ((ℂ × ℂ) × Reg cs) => (t₁, r.2)) (𝓝 (t₂, (a, e))) (𝓝 (t₁, (a, e))) := (continuous_const.prodMk continuous_snd).tendsto (t₂, (a, e))
    have c5 : Tendsto (fun r : ℝ × ((ℂ × ℂ) × Reg cs) => vc cs (Φ (t₁ • r.2.1) r.2.2).1) (𝓝 (t₂, (a, e))) (𝓝 (vc cs (Φ (t₁ • a) e).1)) := ((vc_cont cs).comp c2).tendsto (t₂, (a, e))
    filter_upwards [(isOpen_lt c1 continuous_const).mem_nhds ht, c3.continuousAt.eventually_mem (hNo.mem_nhds hN1), c4.eventually hP, c5.eventually hc'] with r r1 r2 r3 r4
    have h8 := (hN _ r2 (r.1 - t₁) r1).2.2 c
    simp only at h8 r3
    rw [← h3, sub_add_cancel, ← r4, r3, hexp, sub_add_cancel] at h8
    exact h8
  have h0 : P 0 := by
    obtain ⟨Q, ε, N, hε, hNo, hN0, hN⟩ := hstep a e
    have h6 := hN _ hN0 0 (by simpa using hε)
    simp only [zero_smul, h2] at h6
    obtain ⟨c, hc'⟩ := h6.2.1 f hf
    refine ⟨rco Q c, by rw [zero_smul, h2]; exact h6.1 c, ?_⟩
    have c1 : Continuous fun r : ℝ × ((ℂ × ℂ) × Reg cs) => |r.1| := by fun_prop
    have c5 : Tendsto (fun r : ℝ × ((ℂ × ℂ) × Reg cs) => vc cs r.2.2.1) (𝓝 (0, (a, e))) (𝓝 (vc cs e.1)) := ((vc_cont cs).comp continuous_snd.snd).tendsto (0, (a, e))
    filter_upwards [(isOpen_lt c1 continuous_const).mem_nhds (show |(0 : ℝ)| < ε by simpa using hε), continuous_snd.continuousAt.eventually_mem (hNo.mem_nhds hN0), c5.eventually hc'] with r r1 r2 r3
    rw [(hN _ r2 r.1 r1).2.2 c, r3]
  have hall : ∀ t, P t := by
    have hcl : IsClopen {t | P t} := by
      constructor
      · rw [← isOpen_compl_iff, Metric.isOpen_iff]
        intro t₀ ht₀
        obtain ⟨δ, hδ, h5⟩ := loc t₀
        exact ⟨δ, hδ, fun t ht h6 => ht₀ (h5 t t₀ ht (by simpa using hδ) h6)⟩
      · rw [Metric.isOpen_iff]
        intro t₀ ht₀
        obtain ⟨δ, hδ, h5⟩ := loc t₀
        exact ⟨δ, hδ, fun t ht => h5 t₀ t (by simpa using hδ) ht ht₀⟩
    have h5 := hcl.eq_univ ⟨0, h0⟩
    exact fun t => by have : t ∈ {t | P t} := h5 ▸ mem_univ t; exact this
  obtain ⟨f', hf', h5⟩ := hall 1
  rw [one_smul] at hf'
  refine ⟨f', hf', ?_⟩
  have h6 : Tendsto (fun q : (ℂ × ℂ) × Reg cs => ((1 : ℝ), q)) (𝓝 (a, e)) (𝓝 (1, (a, e))) := (continuous_const.prodMk continuous_id).tendsto (a, e)
  filter_upwards [h6.eventually h5] with q hq
  simpa using hq

end Fld

section Br

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {X : Reg cs → B → ℂ}

theorem real_grad {f : (B → ℂ) → ℂ} {q : (B → ℝ) → ℝ} (hf : ∀ z ∈ OBEDGE.tube M, IsSolm cs χ m f z) (ho : IsOpen (oCh M)) (hq : ∀ x ∈ oCh M, f (re2c x) = ((q x : ℝ) : ℂ)) (hqd : ∀ x ∈ oCh M, DifferentiableAt ℝ q x)
    {x : B → ℝ} (hx : x ∈ oCh M) (v : B →₀ ℝ) : fderiv ℂ f (re2c x) (cv v) = ((fderiv ℝ q x v : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun x => f (re2c x)) (((fderiv ℂ f (re2c x)).restrictScalars ℝ).comp (RC B)) x := by
    have h2 : HasFDerivAt f ((fderiv ℂ f (re2c x)).restrictScalars ℝ) (RC B x) := ((hf _ (re2c_tube.2 hx)).1.differentiableAt.hasFDerivAt).restrictScalars ℝ
    exact h2.comp x (RC B).hasFDerivAt
  have h3 : HasFDerivAt (fun x => ((q x : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ q x)) x := Complex.ofRealCLM.hasFDerivAt.comp x (hqd x hx).hasFDerivAt
  have h4 : (fun x => f (re2c x)) =ᶠ[𝓝 x] fun x => ((q x : ℝ) : ℂ) := by filter_upwards [ho.mem_nhds hx] with y hy using hq y hy
  have h5 := h1.unique (h3.congr_of_eventuallyEq h4)
  exact DFunLike.congr_fun h5 (v : B → ℝ)

/-- the gradient is real -/
theorem gr_real (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (j : B) {y : B → ℝ} (hy : ∀ i, 0 < y i) (v : B →₀ ℝ) : fderiv ℂ (p j) (cv (Yo ω y)) (cv v) = ((gr ω (p j) y v : ℝ) : ℂ) := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h1 := real_grad cs (E.bv j).1 (isOpen_oCh hφ) (fun x hx => E.re j x fun i => (hx i).le) (fun x hx => ((E.rs j).diff x hx).1) (Yo_oCh hω hy) v
  have h2 : fderiv ℂ (p j) (cv (Yo ω y)) (cv v) = ((fderiv ℝ (q j) (Yo ω y) v : ℝ) : ℂ) := h1
  show _ = (((fderiv ℂ (p j) (cv (Yo ω y)) (cv v)).re : ℝ) : ℂ)
  rw [h2, Complex.ofReal_re]

/-- the derivative of a derivative of a solution along a curve -/
theorem sol_dd {f : (B → ℂ) → ℂ} {γ : ℝ → B → ℂ} {ξ : B → ℂ} {t : ℝ} (hf : IsSolm cs χ m f (γ t)) (hγ : HasDerivAt γ ξ t) (v : B → ℂ) :
    HasDerivAt (fun t : ℝ => fderiv ℂ f (γ t) v) (∑ b ∈ PR cs, (m : ℂ) * (pr M b ξ * pr M b v / pr M b (γ t) * fderiv ℂ f (γ t) (cv b))) t := by
  have h1 := (isSol_iff cs χ m).1 hf
  rw [← (h1.2.self_of_nhds).1 ξ v]
  have h2 : DifferentiableAt ℂ (fun w => fderiv ℂ f w v) (γ t) := (h1.1.fderiv.differentiableAt).clm_apply (differentiableAt_const v)
  exact (h2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ

theorem iss (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (j : B) : IsSm m gf (CLSOL.RR cs) ω (vl ω (p j)) (gr ω (p j)) where
  dφ := fun y η t ht v => by
    have hz := (E.bv j).1 _ (Yo_tube hω ht)
    have h1 := sol_dd cs (γ := fun t : ℝ => cv (Yo ω (y + t • η))) hz (line_der y η t) (cv v)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    rw [← Finset.mul_sum, half_sum cs (fun b => pr M b (cv (Yo ω η)) * pr M b (cv v) / pr M b (cv (Yo ω (y + t • η))) * fderiv ℂ (p j) (cv (Yo ω (y + t • η))) (cv b)) fun u => by
      simp only [pr_neg, cv_neg, map_neg]; ring]
    have h3 : ∀ b ∈ CLSOL.RR cs, pr M b (cv (Yo ω η)) * pr M b (cv v) / pr M b (cv (Yo ω (y + t • η))) * fderiv ℂ (p j) (cv (Yo ω (y + t • η))) (cv b) =
        ((lv gf ω b η / lv gf ω b (y + t • η) * gf b v * gr ω (p j) (y + t • η) b : ℝ) : ℂ) := fun b _ => by
      rw [gr_real cs hω E j ht, pr_cv, pr_cv, pr_cv, gf_Yo, gf_Yo]; push_cast; ring
    rw [Finset.sum_congr rfl h3, ← Complex.ofReal_sum]
    simp only [Complex.reCLM_apply]
    rw [show ∀ S : ℝ, (m : ℂ) * (1 / 2 * (S : ℂ)) = (((m : ℝ) / 2 * S : ℝ) : ℂ) from fun S => by push_cast; ring, Complex.ofReal_re]
  dp := fun y η t ht => by
    have hz := (E.bv j).1 _ (Yo_tube hω ht)
    have h1 := (hz.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (line_der y η t)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    show (gr ω (p j) (y + t • η)) (Yo ω η) = _
    rw [Yo, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

theorem wal (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (j : B) : Wall (vl ω (p j)) j := by
  intro y hy
  have hc : Continuous fun r : ℝ => (Yo ω (Function.update y j r) : B → ℝ) := by
    refine continuous_pi fun k => ?_
    simp only [Yo, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
    refine continuous_finsetSum _ fun i _ => ?_
    have h0 : Continuous fun a : ℝ => Function.update y j a := continuous_const.update j continuous_id
    have h1 : Continuous fun a : ℝ => Function.update y j a i := (continuous_apply i).comp h0
    exact h1.mul continuous_const
  have h0 : ∀ i, 0 ≤ Function.update y j 0 i := fun i => by
    by_cases hi : i = j
    · subst hi; simp
    · simpa [hi] using (hy i).le
  have h1 := ((E.rs j).cont _ (Yo_cCh hω h0))
  have h2 : q j (Yo ω (Function.update y j 0)) = 0 := E.wall j _ (Yo_cCh hω h0) (by rw [prR_coe, gf_Yo_simple hω]; simp)
  have h3 : Tendsto (fun r : ℝ => q j (Yo ω (Function.update y j r))) (𝓝[>] 0) (𝓝 0) := by
    have h4 := h1.tendsto
    rw [h2] at h4
    refine h4.comp (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Yo_cCh hω fun i => (upd_pos hy j hr i).le
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h5 := E.re j _ (Yo_cCh hω fun i => (upd_pos hy j hr i).le)
  show _ = (p j (re2c (Yo ω (Function.update y j r)))).re
  rw [h5, Complex.ofReal_re]

theorem inv_tube (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {z : B → ℂ} (hz : z ∈ OBEDGE.tube M) : (fderiv ℂ (fun y i => p i y) z).IsInvertible :=
  frame_tube cs χ m hM E.bv (fun F hF => ⟨fun i => F (cv (ω i)), expand cs χ m hm hM hω E.bv (E.edge cs hω) hF⟩) hz

theorem dpi (E : EBm cs χ m ω p q) {z : B → ℂ} (hz : z ∈ OBEDGE.tube M) (v : B → ℂ) (j : B) : fderiv ℂ (fun y i => p i y) z v j = fderiv ℂ (p j) z v :=
  fd_coord (G := fun y i => p i y) (fun i => ((E.bv i).1 z hz).1.differentiableAt) v j

theorem det_low (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ y : B → ℝ, (∀ i, 0 < y i) →
    c₀ * (∏ b ∈ CLSOL.RR cs, al gf ω b y) ^ m ≤ (Matrix.det (Matrix.of fun j k => gr ω (p j) y (ω k))) ^ 2 := by
  classical
  obtain ⟨c, hc⟩ := SOLM.det_const cs χ m isOpen_tube convex_tube (noMirror_tube cs) (p := p) fun i z hz => (E.bv i).1 z hz
  have hc0 : c ≠ 0 := fun h0 => by
    have hz := Yo_tube (y := fun _ => 1) hω fun _ => one_pos
    have := hc _ hz
    rw [h0, zero_mul] at this
    exact HREALM.Jm_ne cs hm hM hω E hz this
  set Ω : Matrix B B ℂ := Matrix.of fun i k => ((ω k i : ℝ) : ℂ) with hΩ
  have hΩ0 : Ω.det ≠ 0 := by
    refine Matrix.det_ne_zero_of_left_inverse (B := Matrix.of fun l i => ((gf (simpleRoot l) (simpleRoot i) : ℝ) : ℂ)) ?_
    ext l k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : gf (simpleRoot l) (ω k) = ∑ i, ω k i * gf (simpleRoot l) (simpleRoot i) := by
      conv_lhs => rw [vec_sum (ω k)]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    rw [omd hω k l] at h1
    simp only [hΩ, Matrix.of_apply]
    rw [show (∑ i, ((gf (simpleRoot l) (simpleRoot i) : ℝ) : ℂ) * ((ω k i : ℝ) : ℂ)) = ((∑ i, ω k i * gf (simpleRoot l) (simpleRoot i) : ℝ) : ℂ) by push_cast; exact Finset.sum_congr rfl fun i _ => mul_comm _ _, ← h1]
    by_cases hkl : k = l
    · subst hkl; simp
    · rw [if_neg hkl, if_neg (Ne.symm hkl)]; simp
  refine ⟨(‖c‖ * ‖Ω.det‖) ^ 2, by positivity, fun y hy => le_of_eq ?_⟩
  set z := cv (Yo ω y) with hzd
  have hz : z ∈ OBEDGE.tube M := Yo_tube hω hy
  have h1 : (Matrix.of fun j k => gr ω (p j) y (ω k)).map (fun r : ℝ => (r : ℂ)) = CLSOL.Jm p z * Ω := by
    ext j k
    rw [Matrix.map_apply, Matrix.of_apply, ← gr_real cs hω E j hy, Matrix.mul_apply]
    conv_lhs => rw [cv_sum (ω k)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm, cv_simple]; rfl
  have h2 : (((Matrix.of fun j k => gr ω (p j) y (ω k)).det : ℝ) : ℂ) = (CLSOL.Jm p z * Ω).det := by
    rw [← h1]; exact Complex.ofRealHom.map_det _
  have h3 := congrArg norm h2
  rw [Complex.norm_real, Matrix.det_mul, hc z hz, norm_mul, norm_mul, norm_pow, norm_prodF] at h3
  rw [← sq_abs (Matrix.det _), ← Real.norm_eq_abs, h3]
  have D := rd cs hM χ hω
  have h4 : ∏ b ∈ CLSOL.RR cs, al gf ω b y = ∏ b ∈ CLSOL.RR cs, ‖pr M b z‖ := Finset.prod_congr rfl fun b hb => by
    obtain ⟨s, hs, h5⟩ := D.sg hb
    rw [hzd, pr_cv, Complex.norm_real, gf_Yo, h5, norm_mul, Real.norm_of_nonneg (al_nonneg b fun i => (hy i).le)]
    rcases hs with rfl | rfl <;> simp
  rw [h4, prod_RR cs (F := fun b => ‖pr M b z‖) fun b => by rw [pr_neg, norm_neg]]
  ring

/-- **the bound at the real points with coordinates at most 1** -/
theorem chamber (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (hin : ∀ z : B → ℂ, (∀ i, pr M (simpleRoot i) z = 0) → z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : B → ℝ, (∀ i, 0 < y i) → (∀ i, y i ≤ 1) → ∀ (u v ε : B → ℂ), (∀ j, ‖ε j‖ = 1) →
      (∀ j, fderiv ℂ (p j) (cv (Yo ω y)) (∑ k, u k • cv (ω k)) = ε j * starRingEnd ℂ (fderiv ℂ (p j) (cv (Yo ω y)) (∑ k, v k • cv (ω k)))) →
      ∀ A : ℝ, 0 ≤ A → (∀ k, ‖v k‖ ≤ A * y k) → ∀ k, ‖u k‖ ≤ C * A * y k := by
  obtain ⟨c₀, hc₀, hdet⟩ := det_low cs hm hM hω E
  obtain ⟨C, hC, h1⟩ := real_bound (rd cs hM χ hω) (Nat.cast_nonneg _) (iss cs hω E) (wal cs hω E) hc₀ hdet
  refine ⟨C, hC, fun y hy hy1 u v ε hε huv => h1 y hy hy1 u v ε hε fun j => ?_⟩
  have h2 : ∀ w : B → ℂ, fderiv ℂ (p j) (cv (Yo ω y)) (∑ k, w k • cv (ω k)) = ∑ k, ((gr ω (p j) y (ω k) : ℝ) : ℂ) * w k := fun w => by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul, gr_real cs hω E j hy, smul_eq_mul, mul_comm]
  rw [← h2, ← h2]; exact huv j

/-- the derivative of `df(v)` when the point and the vector move -/
theorem sol_dd2 {f : (B → ℂ) → ℂ} {γ v : ℝ → B → ℂ} {ξ w : B → ℂ} {t : ℝ} (hf : IsSolm cs χ m f (γ t)) (hγ : HasDerivAt γ ξ t) (hv : HasDerivAt v w t) :
    HasDerivAt (fun t : ℝ => fderiv ℂ f (γ t) (v t)) (∑ b ∈ PR cs, (m : ℂ) * (pr M b ξ * pr M b (v t) / pr M b (γ t) * fderiv ℂ f (γ t) (cv b)) + fderiv ℂ f (γ t) w) t := by
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℂ f (γ t)) ((fderiv ℂ (fderiv ℂ f) (γ t)) ξ) t := ((hf.1.fderiv.differentiableAt).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  have h2 : (fderiv ℂ (fderiv ℂ f) (γ t)) ξ (v t) = ∑ b ∈ PR cs, (m : ℂ) * (pr M b ξ * pr M b (v t) / pr M b (γ t) * fderiv ℂ f (γ t) (cv b)) := by
    have h3 := sol_dd cs hf hγ (v t)
    have h4 : HasDerivAt (fun s : ℝ => fderiv ℂ f (γ s) (v t)) ((fderiv ℂ (fderiv ℂ f) (γ t)) ξ (v t)) t :=
      ((ContinuousLinearMap.apply ℂ ℂ (v t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
    exact h4.unique h3
  rw [← h2]
  have h5 : HasDerivAt (fun t : ℝ => (fderiv ℂ f (γ t)).restrictScalars ℝ) (((fderiv ℂ (fderiv ℂ f) (γ t)) ξ).restrictScalars ℝ) t :=
    (ContinuousLinearMap.restrictScalarsL ℂ (B → ℂ) ℂ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
  exact h5.clm_apply hv

theorem fv_spec (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (l : B → ℂ) {z : B → ℂ} (hz : z ∈ OBEDGE.tube M) (j : B) : fderiv ℂ (p j) z (fv p l z) = l j := by
  obtain ⟨L, hL⟩ := inv_tube cs hm hM hω E hz
  rw [← dpi cs E hz, fv, ← hL, ContinuousLinearMap.inverse_equiv]
  show L (L.symm l) j = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem fv_uniq (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {z v w : B → ℂ} (hz : z ∈ OBEDGE.tube M) (h : ∀ j, fderiv ℂ (p j) z v = fderiv ℂ (p j) z w) : v = w := by
  obtain ⟨L, hL⟩ := inv_tube cs hm hM hω E hz
  refine L.injective (funext fun j => ?_)
  have h2 : ∀ v, L v j = fderiv ℂ (p j) z v := fun v => by rw [← dpi cs E hz, ← hL]; rfl
  rw [h2, h2, h]

theorem fv_der (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (l : B → ℂ) {γ : ℝ → B → ℂ} {ξ : B → ℂ} {t : ℝ} (hγ : HasDerivAt γ ξ t) (hz : ∀ᶠ s in 𝓝 t, γ s ∈ OBEDGE.tube M) :
    HasDerivAt (fun t => fv p l (γ t)) (-∑ b ∈ PR cs, ((m : ℂ) * (pr M b ξ * pr M b (fv p l (γ t)) / pr M b (γ t))) • cv b) t := by
  have hzt := hz.self_of_nhds
  have h1 : DifferentiableAt ℂ (fv p l) (γ t) := by
    obtain ⟨L, hL⟩ := inv_tube cs hm hM hω E hzt
    have h2 : AnalyticAt ℂ (fun y i => p i y) (γ t) := AnalyticAt.pi fun i => ((E.bv i).1 _ hzt).1
    have h3 : ContDiffAt ℂ 1 ContinuousLinearMap.inverse (fderiv ℂ (fun y i => p i y) (γ t)) := by rw [← hL]; exact contDiffAt_map_inverse L
    have h4 : DifferentiableAt ℂ (fun z => (fderiv ℂ (fun y i => p i y) z).inverse) (γ t) := (h3.differentiableAt one_ne_zero).comp _ h2.fderiv.differentiableAt
    exact h4.clm_apply (differentiableAt_const l)
  have h2 : HasDerivAt (fun t => fv p l (γ t)) (fderiv ℂ (fv p l) (γ t) ξ) t := (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  refine h2.congr_deriv (fv_uniq cs hm hM hω E hzt fun j => ?_)
  have h3 := sol_dd2 cs ((E.bv j).1 _ hzt) hγ h2
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℂ (p j) (γ t) (fv p l (γ t))) 0 t := (hasDerivAt_const t (l j)).congr_of_eventuallyEq (hz.mono fun s hs => fv_spec cs hm hM hω E l hs j)
  have h5 := h3.unique h4
  rw [map_neg, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp only [mul_assoc] at h5 ⊢
  linear_combination h5

/-- **transport from `x` to `x + iy`** -/
theorem trans (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ x y : B →₀ ℝ, (∀ i, 0 < gf (simpleRoot i) x) → (∀ b ∈ PR cs, |gf b y| ≤ K * gf b x) →
    ∀ (l : B → ℂ) (A : ℝ), 0 ≤ A → ((∀ b ∈ PR cs, ‖pr M b (fv p l (cv x))‖ ≤ A * gf b x) → ∀ b ∈ PR cs, ‖pr M b (fv p l (ptt x y))‖ ≤ C * A * gf b x) ∧
      ((∀ b ∈ PR cs, ‖pr M b (fv p l (ptt x y))‖ ≤ A * gf b x) → ∀ b ∈ PR cs, ‖pr M b (fv p l (cv x))‖ ≤ C * A * gf b x) := by
  set c : ℝ := m * ((CLSOL.RR cs).card * (3 * K) * (1 + K)) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨Real.exp c, Real.exp_pos _, fun x y hx hxy l A hA => ?_⟩
  have hbx : ∀ b ∈ PR cs, 0 < gf b x := fun b hb => gf_pos cs hb hx
  let γ : ℝ → B → ℂ := fun s => ptt x (s • y)
  have hγr : ∀ s b, pr M b (γ s) = ((gf b x : ℝ) : ℂ) + Complex.I * ((s * gf b y : ℝ) : ℂ) := fun s b => by rw [pr_ptt, map_smul, smul_eq_mul]
  have hγt : ∀ s, γ s ∈ OBEDGE.tube M := fun s i => by rw [hγr]; simpa using hx i
  have hγd : ∀ s, HasDerivAt γ (Complex.I • cv y) s := fun s => by
    have h1 : γ = fun s : ℝ => cv x + s • (Complex.I • cv y) := by funext s; simp only [γ, ptt, cv_smul]; rw [smul_comm]; rfl
    rw [h1]
    simpa using ((hasDerivAt_id s).smul_const (Complex.I • cv y)).const_add (cv x)
  have hlow : ∀ s, ∀ b ∈ PR cs, gf b x ≤ ‖pr M b (γ s)‖ := fun s b hb => by
    have h1 := Complex.abs_re_le_norm (pr M b (γ s))
    rw [hγr] at h1 ⊢
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero] at h1
    exact (le_abs_self _).trans h1
  have hup : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ PR cs, ‖pr M b (γ s)‖ ≤ (1 + K) * gf b x := fun s hs b hb => by
    rw [hγr]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hbx b hb).le, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1, add_mul, one_mul]
    have := mul_le_mul hs.2 (hxy b hb) (abs_nonneg _) zero_le_one
    linarith
  let Y : ℝ → (PR cs → ℂ) := fun s b => pr M b.1 (fv p l (γ s)) / ((gf b.1 x : ℝ) : ℂ)
  let Y' : ℝ → (PR cs → ℂ) := fun s b => pr M b.1 (-∑ u ∈ PR cs, ((m : ℂ) * (pr M u (Complex.I • cv y) * pr M u (fv p l (γ s)) / pr M u (γ s))) • cv u) / ((gf b.1 x : ℝ) : ℂ)
  have hY : ∀ s, HasDerivAt Y (Y' s) s := fun s => hasDerivAt_pi.2 fun b => by
    have h1 := fv_der cs hm hM hω E l (hγd s) (Eventually.of_forall hγt)
    exact (((pr M b.1).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h1).div_const _
  have hYb : ∀ s (A : ℝ), 0 ≤ A → (‖Y s‖ ≤ A ↔ ∀ b ∈ PR cs, ‖pr M b (fv p l (γ s))‖ ≤ A * gf b x) := fun s A hA => by
    rw [pi_norm_le_iff_of_nonneg hA]
    have h1 : ∀ b ∈ PR cs, (‖pr M b (fv p l (γ s)) / ((gf b x : ℝ) : ℂ)‖ ≤ A ↔ ‖pr M b (fv p l (γ s))‖ ≤ A * gf b x) := fun b hb => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hbx b hb).le, div_le_iff₀ (hbx b hb)]
    exact ⟨fun h b hb => (h1 b hb).1 (h ⟨b, hb⟩), fun h b => (h1 b.1 b.2).2 (h b.1 b.2)⟩
  have hsgn : ∀ {P : (B →₀ ℝ) → Prop}, (∀ b ∈ PR cs, P b) → (∀ b, P b → P (-b)) → ∀ b ∈ CLSOL.RR cs, P b := fun {P} h1 h2 b hb => by
    rcases (F73.Bridge.root_nonneg_or_nonpos cs ((CLSOL.mem_RR cs).1 hb)).1 with h | h
    · exact h1 b ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 hb, h⟩)
    · have h3 := h2 _ (h1 (-b) ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 (CLSOL.neg_RR cs hb), fun i => by have := h i; simpa using this⟩))
      rwa [neg_neg] at h3
  have hgr : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Y' s‖ ≤ c * ‖Y s‖ := fun s hs => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
    obtain ⟨b, hb⟩ := b
    have hbR : b ∈ CLSOL.RR cs := (CLSOL.mem_RR cs).2 ((mem_PR cs).1 hb).1
    have h1 := (hYb s ‖Y s‖ (norm_nonneg _)).1 le_rfl
    have h2 := conn cs (z := γ s) (ξ := Complex.I • cv y) (v := fv p l (γ s)) (K := K) (A := ‖Y s‖) hK (norm_nonneg _)
      (hsgn (fun b hb h0 => by have := hlow s b hb; rw [h0, norm_zero] at this; linarith [hbx b hb]) fun b h => by rw [pr_neg]; exact neg_ne_zero.2 h)
      (hsgn (fun b hb => by
        rw [map_smul, pr_cv, smul_eq_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        exact (hxy b hb).trans (mul_le_mul_of_nonneg_left (hlow s b hb) hK)) fun b h => by rw [pr_neg, pr_neg, norm_neg, norm_neg]; exact h)
      (hsgn (fun b hb => (h1 b hb).trans (mul_le_mul_of_nonneg_left (hlow s b hb) (norm_nonneg _))) fun b h => by rw [pr_neg, pr_neg, norm_neg, norm_neg]; exact h) hbR
    show ‖pr M b (-∑ u ∈ PR cs, ((m : ℂ) * (pr M u (Complex.I • cv y) * pr M u (fv p l (γ s)) / pr M u (γ s))) • cv u) / ((gf b x : ℝ) : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hbx b hb).le, div_le_iff₀ (hbx b hb), map_neg, norm_neg, map_sum]
    have h3 : ∑ u ∈ PR cs, pr M b (((m : ℂ) * (pr M u (Complex.I • cv y) * pr M u (fv p l (γ s)) / pr M u (γ s))) • cv u) =
        (m : ℂ) * (1 / 2) * ∑ u ∈ CLSOL.RR cs, pr M u (Complex.I • cv y) * pr M u (fv p l (γ s)) / pr M u (γ s) * (gf b u : ℂ) := by
      rw [mul_assoc, ← half_sum cs (fun u => pr M u (Complex.I • cv y) * pr M u (fv p l (γ s)) / pr M u (γ s) * (gf b u : ℂ)) fun u => by simp only [pr_neg, map_neg]; push_cast; ring]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [map_smul, pr_cv, smul_eq_mul]; ring
    rw [h3, norm_mul]
    have h4 : ‖(m : ℂ) * (1 / 2 : ℂ)‖ ≤ m := by
      rw [norm_mul, Complex.norm_natCast]
      have h6 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
      exact mul_le_of_le_one_right (Nat.cast_nonneg m) h6
    have h5 : 0 ≤ (CLSOL.RR cs).card * (3 * K * ‖Y s‖) := by positivity
    calc _ ≤ m * ((CLSOL.RR cs).card * (3 * K * ‖Y s‖) * ‖pr M b (γ s)‖) := mul_le_mul h4 h2 (norm_nonneg _) (Nat.cast_nonneg m)
      _ ≤ m * ((CLSOL.RR cs).card * (3 * K * ‖Y s‖) * ((1 + K) * gf b x)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hup s hs b hb) h5) (Nat.cast_nonneg m)
      _ = _ := by rw [hc]; ring
  have g1 := CLFLOW.gron_fwd zero_le_one (fun s _ => (hY s).hasDerivWithinAt) hgr
  have g2 := CLFLOW.gron_bwd zero_le_one (fun s _ => (hY s).hasDerivWithinAt) hgr
  rw [sub_zero, mul_one] at g1 g2
  have hγ0 : γ 0 = cv x := by simp only [γ, ptt, zero_smul]; funext k; simp [cv]
  have hγ1 : γ 1 = ptt x y := by simp only [γ, one_smul]
  have hCA : 0 ≤ Real.exp c * A := by positivity
  constructor
  · intro h
    have h1 := (hYb 0 A hA).2 (by rw [hγ0]; exact h)
    have h2 := (hYb 1 _ hCA).1 (g1.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le))
    rwa [hγ1] at h2
  · intro h
    have h1 := (hYb 1 A hA).2 (by rw [hγ1]; exact h)
    have h2 := (hYb 0 _ hCA).1 (g2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le))
    rwa [hγ0] at h2

theorem frame_inj {Q : (B → ℂ) → B → ℂ} {e : Reg cs} (hQ : IsFramem cs χ m Q e) {v w : B → ℂ} (h : ∀ i, fderiv ℂ (fun z => Q z i) (vc cs e.1) v = fderiv ℂ (fun z => Q z i) (vc cs e.1) w) : v = w := by
  obtain ⟨h1, L, hL⟩ := hQ
  refine L.injective (funext fun i => ?_)
  have h3 : ∀ w, L w i = fderiv ℂ (fun z => Q z i) (vc cs e.1) w := fun w => by rw [← fd_coord (fun i => (h1 i).1.differentiableAt) w i, ← hL]; rfl
  rw [h3, h3, h]

/-- **the scaling law**: `X(e^(c t) z) = e^(mu t) X(z)`, `mu = κ conj c - c m h / 2` -/
theorem scal (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) (hX : IsFld cs R X) {z : B → ℂ} (hz : z ∈ Rg cs) (c : ℂ) :
    ext cs X (Complex.exp c • z) = Complex.exp ((((m : ℂ) * (χ.order : ℂ) + 2) / 2) * starRingEnd ℂ c - c * ((m : ℂ) * (χ.order : ℂ) / 2)) • ext cs X z := by
  set κ : ℂ := ((m : ℂ) * (χ.order : ℂ) + 2) / 2 with hκ
  set mu : ℂ := κ * starRingEnd ℂ c - c * ((m : ℂ) * (χ.order : ℂ) / 2) with hmu
  have hκr : starRingEnd ℂ κ = κ := by
    have e1 : κ = ((((m : ℝ) * (χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) := by rw [hκ]; push_cast; rfl
    rw [e1, Complex.conj_ofReal]
  let γ : ℝ → B → ℂ := fun t => Complex.exp (t * c) • z
  have hγz : ∀ t, γ t ∈ Rg cs := fun t => Rg_smul cs (Complex.exp_ne_zero _) hz
  have hexp : ∀ (c : ℂ) (t : ℝ), HasDerivAt (fun t : ℝ => Complex.exp (t * c)) (c * Complex.exp (t * c)) t := fun c t => by
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * c) c t := by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c
    simpa [mul_comm] using h2.cexp
  have hγd : ∀ t, HasDerivAt γ (c • γ t) t := fun t => by
    have := (hexp c t).smul_const z
    rwa [mul_smul] at this
  have hY : ∀ t, HasDerivAt (fun t => ext cs X (γ t)) (mu • ext cs X (γ t)) t := fun t => by
    obtain ⟨e, he⟩ := (Rg_iff cs).1 (hγz t)
    have h1 : DifferentiableAt ℝ (ext cs X) (γ t) := by rw [← he]; exact (ext_smooth cs hR hX e 1).differentiableAt one_ne_zero
    have h2 : HasDerivAt (fun t => ext cs X (γ t)) (fderiv ℝ (ext cs X) (γ t) (c • γ t)) t := h1.hasFDerivAt.comp_hasDerivAt t (hγd t)
    generalize fderiv ℝ (ext cs X) (γ t) (c • γ t) = w at h2 ⊢
    refine h2.congr_deriv ?_
    obtain ⟨Q, hQ, hQn⟩ := frame_nhds cs hR e
    refine frame_inj cs hQ fun i => ?_
    rw [he]
    have hsol : IsSolm cs χ m (fun z => Q z i) (γ t) := by rw [← he]; exact hQ.1 i
    have h3 := sol_dd2 cs hsol (hγd t) h2
    have h4 : ∀ᶠ s in 𝓝 t, fderiv ℂ (fun z => Q z i) (γ s) (ext cs X (γ s)) = starRingEnd ℂ (Q (γ s) i) := by
      have h5 : ∀ᶠ y in 𝓝 (γ t), ∀ e' : Reg cs, vc cs e'.1 = y → (fun z => Q z i) ∈ R e' := by
        rw [← he]; exact vc_nhds cs e (hQn.mono fun e' h => h.2.1 i)
      filter_upwards [(hγd t).continuousAt.eventually h5] with s hs
      obtain ⟨e', he'⟩ := (Rg_iff cs).1 (hγz s)
      have h6 := hX e' _ (hs e' he')
      rw [← he', ext_vc]; exact h6
    have h5 : HasDerivAt (fun s => Q (γ s) i) (fderiv ℂ (fun z => Q z i) (γ t) (c • γ t)) t := (hsol.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγd t)
    have h6 : HasDerivAt (fun s => starRingEnd ℂ (Q (γ s) i)) (starRingEnd ℂ (fderiv ℂ (fun z => Q z i) (γ t) (c • γ t))) t := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t h5
    have h7 := h3.unique (h6.congr_of_eventuallyEq h4)
    have h8 : fderiv ℂ (fun z => Q z i) (γ t) (γ t) = κ * Q (γ t) i := (hsol.2.self_of_nhds).2
    have h9 : ∑ b ∈ PR cs, (m : ℂ) * (pr M b (c • γ t) * pr M b (ext cs X (γ t)) / pr M b (γ t) * fderiv ℂ (fun z => Q z i) (γ t) (cv b)) = c * ((m : ℂ) * (χ.order : ℂ) / 2) * fderiv ℂ (fun z => Q z i) (γ t) (ext cs X (γ t)) := by
      have a1 : ∑ b ∈ PR cs, pr M b (ext cs X (γ t)) * fderiv ℂ (fun z => Q z i) (γ t) (cv b) = ((χ.order : ℂ) / 2) * fderiv ℂ (fun z => Q z i) (γ t) (ext cs X (γ t)) := by
        rw [← smul_eq_mul ((χ.order : ℂ) / 2), ← map_smul, ← cas_half cs hM χ, map_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
      rw [show ∀ D : ℂ, c * ((m : ℂ) * (χ.order : ℂ) / 2) * D = c * m * (((χ.order : ℂ) / 2) * D) from fun D => by ring, ← a1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have := hγz t b hb
      rw [map_smul, smul_eq_mul]; field_simp
    rw [h9, map_smul, smul_eq_mul, h8, map_mul, map_mul, hκr, ← h4.self_of_nhds] at h7
    rw [map_smul, smul_eq_mul, hmu]
    linear_combination h7
  have hG : ∀ t, HasDerivAt (fun t : ℝ => Complex.exp (t * -mu) • ext cs X (γ t)) 0 t := fun t => by
    have h1 := (hexp (-mu) t).smul (hY t)
    refine h1.congr_deriv ?_
    rw [smul_smul, ← add_smul]
    have : Complex.exp (t * -mu) * mu + -mu * Complex.exp (t * -mu) = 0 := by ring
    rw [this, zero_smul]
  have h1 := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt) (fun t => (hG t).deriv) 1 0
  have h2 : Complex.exp (-mu) • ext cs X (Complex.exp c • z) = ext cs X z := by simpa [γ] using h1
  rw [← h2, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

theorem scal_norm (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) (hX : IsFld cs R X) {z : B → ℂ} (hz : z ∈ Rg cs) {l : ℂ} (hl : l ≠ 0) (b : B →₀ ℝ) : ‖pr M b (ext cs X (l • z))‖ = ‖l‖ * ‖pr M b (ext cs X z)‖ := by
  have h1 := scal cs hM hR hX hz (Complex.log l)
  rw [Complex.exp_log hl] at h1
  rw [h1, map_smul, smul_eq_mul, norm_mul, Complex.norm_exp]
  congr 1
  have h2 : ((((m : ℂ) * (χ.order : ℂ) + 2) / 2) * starRingEnd ℂ (Complex.log l) - Complex.log l * ((m : ℂ) * (χ.order : ℂ) / 2)).re = Real.log ‖l‖ := by
    have e1 : ((m : ℂ) * (χ.order : ℂ) + 2) / 2 = ((((m : ℝ) * (χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) := by push_cast; rfl
    have e2 : (m : ℂ) * (χ.order : ℂ) / 2 = (((m : ℝ) * (χ.order : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e1, e2, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_mul_ofReal, Complex.conj_re, Complex.log_re]; ring
  rw [h2, Real.exp_log (norm_pos_iff.2 hl)]

/-- **the bound in the sector of the tube** -/
theorem sector (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : B →₀ ℝ, (∀ i, 0 < gf (simpleRoot i) x) → (∀ i, gf (simpleRoot i) x ≤ 1) →
    (∀ b ∈ PR cs, |gf b y| ≤ K * gf b x) → ∀ (l ε : B → ℂ), (∀ j, ‖ε j‖ = 1) → ∀ A, 0 ≤ A → (∀ b ∈ PR cs, ‖pr M b (fv p l (ptt x y))‖ ≤ A * gf b x) →
    ∀ b ∈ PR cs, ‖pr M b (fv p (fun j => ε j * starRingEnd ℂ (l j)) (ptt x y))‖ ≤ C * A * gf b x := by
  have hin : ∀ z : B → ℂ, (∀ i, pr M (simpleRoot i) z = 0) → z = 0 := fun z h => pr_inj cs hM χ h
  obtain ⟨C₁, hC₁, h1⟩ := trans cs hm hM hω E hK
  obtain ⟨C₂, hC₂, h2⟩ := chamber cs hm hM hω E hin
  refine ⟨C₁ * (C₂ * C₁), by positivity, fun x y hx hx1 hxy l ε hε A hA hl => ?_⟩
  have e1 := (h1 x y hx hxy l A hA).2 hl
  set Y : B → ℝ := fun i => gf (simpleRoot i) x with hY
  have hYx : Yo ω Y = x := by
    have D := rd cs hM χ hω
    conv_rhs => rw [D.exp' x]
    exact Finset.sum_congr rfl fun i _ => by rw [hY]; simp only; rw [F16.Glue.geometricForm_comm]
  have hz : cv x ∈ OBEDGE.tube M := by rw [← hYx]; exact Yo_tube hω hx
  set u₀ := fv p (fun j => ε j * starRingEnd ℂ (l j)) (cv x) with hu₀
  set v₀ := fv p l (cv x) with hv₀
  have e2 := h2 Y hx hx1 (fun k => pr M (simpleRoot k) u₀) (fun k => pr M (simpleRoot k) v₀) ε hε (fun j => by
    rw [← ex_om cs hM χ hω hin, ← ex_om cs hM χ hω hin, hYx, hu₀, hv₀, fv_spec cs hm hM hω E _ hz, fv_spec cs hm hM hω E _ hz]) (C₁ * A) (by positivity) (fun k => e1 _ (simple_PR cs k))
  have e3 := (h1 x y hx hxy (fun j => ε j * starRingEnd ℂ (l j)) (C₂ * (C₁ * A)) (by positivity)).1 (simple_all cs e2)
  intro b hb
  refine (e3 b hb).trans (le_of_eq ?_)
  ring

/-- **the field in the tube**: `dp_j(X) = ε_j conj p_j` with numbers `ε_j` of absolute value 1 -/
theorem field_tube (E : EBm cs χ m ω p q) {u : B → ℂ} (hu : ∀ j, u j ≠ 0) (hS : SpanOn cs u p R) (hX : IsFld cs R X) :
    ∃ ε : B → ℂ, (∀ j, ‖ε j‖ = 1) ∧ ∀ e : Reg cs, vc cs e.1 ∈ OBEDGE.tube M → ∀ j, fderiv ℂ (p j) (vc cs e.1) (X e) = ε j * starRingEnd ℂ (p j (vc cs e.1)) := by
  classical
  refine ⟨fun j => starRingEnd ℂ (u j) / u j, fun j => by rw [norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 (hu j))], fun e he j => ?_⟩
  have h3 : (fun z => u j * p j z) ∈ R e := by
    rw [hS e he]
    refine ⟨Pi.single j 1, Eventually.of_forall fun z => ?_⟩
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp) fun h => absurd (Finset.mem_univ j) h, Pi.single_eq_same]
    push_cast; ring
  have h4 := hX e _ h3
  have h5 : fderiv ℂ (fun z => u j * p j z) (vc cs e.1) = u j • fderiv ℂ (p j) (vc cs e.1) := (((E.bv j).1 _ he).1.differentiableAt.hasFDerivAt.const_mul (u j)).fderiv
  rw [h5, map_mul] at h4
  have h6 : u j * fderiv ℂ (p j) (vc cs e.1) (X e) = starRingEnd ℂ (u j) * starRingEnd ℂ (p j (vc cs e.1)) := h4
  have := hu j
  field_simp
  linear_combination h6

/-- **THE INEQUALITY BD(W)** -/
theorem bd (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {u₀ : B → ℂ} (hu₀ : ∀ j, u₀ j ≠ 0) (hS : SpanOn cs u₀ p R) (hR : IsRealFormm cs χ m R) (hX : IsFld cs R X) : BD cs X := by
  classical
  obtain ⟨ε, hε, hfld⟩ := field_tube cs E hu₀ hS hX
  set K : ℝ := 2 * (1 + ((PR cs).card : ℝ) ^ 2) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨C, hC, hsec⟩ := sector cs hm hM hω E hK0.le
  set κ : ℂ := ((m : ℂ) * (χ.order : ℂ) + 2) / 2 with hκ
  have hκ0 : κ ≠ 0 := kapm_ne χ m
  have hκr : starRingEnd ℂ κ = κ := by
    have e1 : κ = ((((m : ℝ) * (χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) := by rw [hκ]; push_cast; rfl
    rw [e1, Complex.conj_ofReal]
  refine ⟨‖κ⁻¹‖ * (C * (1 + K)), fun e u hu => ?_⟩
  set z := vc cs e.1 with hz
  have hzR : z ∈ Rg cs := Rg_vc cs e
  obtain ⟨l, hl, hl1⟩ := turn (PR cs) (fun b => pr M b z) fun b hb => hzR b hb
  obtain ⟨x', y', hxy'⟩ := ptt_surj (l • z)
  have hpr : ∀ b, l * pr M b z = ((gf b x' : ℝ) : ℂ) + Complex.I * ((gf b y' : ℝ) : ℂ) := fun b => by rw [← pr_ptt, ← hxy', map_smul, smul_eq_mul]
  have hre : ∀ b, (l * pr M b z).re = gf b x' := fun b => by rw [hpr]; simp
  have him : ∀ b, (l * pr M b z).im = gf b y' := fun b => by rw [hpr]; simp
  have hxne : ∀ b ∈ PR cs, gf b x' ≠ 0 := fun b hb h0 => by
    have h3 := hl1 b hb
    rw [hre, h0, abs_zero, mul_zero] at h3
    exact mul_ne_zero hl (hzR b hb) (norm_le_zero_iff.1 h3)
  have hy' : ∀ b ∈ CLSOL.RR cs, |gf b y'| ≤ K * |gf b x'| := by
    have h3 : ∀ b ∈ PR cs, |gf b y'| ≤ K * |gf b x'| := fun b hb => by
      rw [← him, ← hre]; exact (Complex.abs_im_le_norm _).trans (hl1 b hb)
    intro b hb
    rcases (F73.Bridge.root_nonneg_or_nonpos cs ((CLSOL.mem_RR cs).1 hb)).1 with h | h
    · exact h3 b ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 hb, h⟩)
    · have h4 := h3 (-b) ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 (CLSOL.neg_RR cs hb), fun i => by have := h i; simpa using this⟩)
      rwa [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, abs_neg, abs_neg] at h4
  obtain ⟨g, hg⟩ := to_ch cs hxne
  set r : ℝ := (1 + ∑ i, gf (simpleRoot i) (σ g x'))⁻¹ with hr
  have hsum : 0 ≤ ∑ i, gf (simpleRoot i) (σ g x') := Finset.sum_nonneg fun i _ => (hg i).le
  have hr0 : 0 < r := by positivity
  set x := r • σ g x' with hx
  set y := r • σ g y' with hy
  have hx0 : ∀ i, 0 < gf (simpleRoot i) x := fun i => by rw [hx, map_smul, smul_eq_mul]; exact mul_pos hr0 (hg i)
  have hx1 : ∀ i, gf (simpleRoot i) x ≤ 1 := fun i => by
    rw [hx, map_smul, smul_eq_mul, hr, inv_mul_le_iff₀ (by positivity), mul_one]
    have := Finset.single_le_sum (f := fun i => gf (simpleRoot i) (σ g x')) (fun i _ => (hg i).le) (Finset.mem_univ i)
    linarith
  have hroot : ∀ b ∈ CLSOL.RR cs, ∀ g : W, σ g b ∈ CLSOL.RR cs := fun b hb g => (CLSOL.mem_RR cs).2 (F16.Glue.geometricRepresentation_mem_roots cs g ((CLSOL.mem_RR cs).1 hb))
  have hPR : ∀ b ∈ PR cs, b ∈ CLSOL.RR cs := fun b hb => (CLSOL.mem_RR cs).2 ((mem_PR cs).1 hb).1
  have hxy : ∀ b ∈ PR cs, |gf b y| ≤ K * gf b x := fun b hb => by
    have h3 := hy' _ (hroot b (hPR b hb) g⁻¹)
    have h4 : 0 < gf b x := gf_pos cs hb hx0
    rw [← abs_of_pos h4, hx, hy, map_smul, map_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_pos hr0, gf_act, gf_act]
    calc r * |gf (σ g⁻¹ b) y'| ≤ r * (K * |gf (σ g⁻¹ b) x'|) := mul_le_mul_of_nonneg_left h3 hr0.le
      _ = _ := by ring
  set L : ℂ := (r : ℂ) * l with hL
  have hL0 : L ≠ 0 := mul_ne_zero (by exact_mod_cast hr0.ne') hl
  have hz1 : wC cs g (L • z) = ptt x y := by
    rw [hL, mul_smul, hxy', map_smul, wC_ptt, hx, hy, ptt, ptt, cv_smul, cv_smul, smul_add, smul_comm (r : ℂ) Complex.I]
  obtain ⟨e₁, he₁⟩ := (Rg_iff cs).1 (Rg_smul cs hL0 hzR)
  set e₂ : Reg cs := g • e₁ with he₂
  have hv₂ : vc cs e₂.1 = ptt x y := by
    have h3 : wC cs g (vc cs e₁.1) = vc cs e₂.1 := wC_vc cs g e₁.1
    rw [← h3, he₁, hz1]
  have htube : ptt x y ∈ OBEDGE.tube M := fun i => by rw [ptt_re]; exact hx0 i
  set lv : B → ℂ := fun j => κ * p j (ptt x y) with hlv
  have hpt : fv p lv (ptt x y) = ptt x y := fv_uniq cs hm hM hω E htube fun j => by
    rw [fv_spec cs hm hM hω E _ htube]
    exact (((E.bv j).1 _ htube).2.self_of_nhds.2).symm
  have hfl : κ • X e₂ = fv p (fun j => ε j * starRingEnd ℂ (lv j)) (ptt x y) := fv_uniq cs hm hM hω E htube fun j => by
    have h3 := hfld e₂ (by rw [hv₂]; exact htube) j
    rw [hv₂] at h3
    rw [fv_spec cs hm hM hω E _ htube, map_smul, smul_eq_mul, h3]
    simp only [hlv, map_mul, hκr]; ring
  have hup : ∀ b ∈ PR cs, ‖pr M b (ptt x y)‖ ≤ (1 + K) * gf b x := fun b hb => by
    rw [pr_ptt]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (gf_pos cs hb hx0).le, Real.norm_eq_abs, add_mul, one_mul]
    linarith [hxy b hb]
  have h3 := hsec x y hx0 hx1 hxy lv ε hε (1 + K) (by positivity) (by rw [hpt]; exact hup)
  have h4 : ∀ b ∈ PR cs, ‖pr M b (X e₂)‖ ≤ ‖κ⁻¹‖ * (C * (1 + K)) * ‖pr M b (ptt x y)‖ := fun b hb => by
    have h5 : X e₂ = κ⁻¹ • fv p (fun j => ε j * starRingEnd ℂ (lv j)) (ptt x y) := by rw [← hfl, smul_smul, inv_mul_cancel₀ hκ0, one_smul]
    have h6 : gf b x ≤ ‖pr M b (ptt x y)‖ := by
      rw [← ptt_re b x y]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    rw [h5, map_smul, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h3 b hb).trans (mul_le_mul_of_nonneg_left h6 (by positivity))) (norm_nonneg _)
  have h5 : ∀ b ∈ CLSOL.RR cs, ‖pr M b (X e₂)‖ ≤ ‖κ⁻¹‖ * (C * (1 + K)) * ‖pr M b (ptt x y)‖ := fun b hb => by
    rcases (F73.Bridge.root_nonneg_or_nonpos cs ((CLSOL.mem_RR cs).1 hb)).1 with h | h
    · exact h4 b ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 hb, h⟩)
    · have h6 := h4 (-b) ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 (CLSOL.neg_RR cs hb), fun i => by have := h i; simpa using this⟩)
      rwa [pr_neg, pr_neg, norm_neg, norm_neg] at h6
  have huR : u.1 ∈ CLSOL.RR cs := (CLSOL.mem_RR cs).2 (LINEZ.pos_root cs hu)
  have h6 := h5 _ (hroot u.1 huR g)
  have h7 : ∀ w : B → ℂ, pr M (σ g u.1) (wC cs g w) = pr M u.1 w := fun w => by rw [pr_wC, F16.Glue.geometricRepresentation_inv_apply_apply]
  have h8 : X e₂ = wC cs g (ext cs X (L • z)) := by rw [he₂, fld_equiv cs hR hX, ← he₁, ext_vc]
  rw [h8, ← hz1, h7, h7, scal_norm cs hM hR hX hzR hL0, map_smul, smul_eq_mul, norm_mul L, hz, ext_vc] at h6
  have hLp : 0 < ‖L‖ := norm_pos_iff.2 hL0
  refine le_of_mul_le_mul_left (h6.trans (le_of_eq ?_)) hLp
  ring

end Br

theorem unitProof_FLOWM : UNIT_FLOWM := by
  intro B W _ _ M _ _ cs hM χ m hm ω hω p hp u hu R hR hS
  obtain ⟨q, E⟩ := HREALM.ex_model' cs hm hM hω hp
  obtain ⟨X, hX⟩ := fld_ex cs hR
  have hBD := bd cs hm hM hω E hu hS hR hX
  obtain ⟨Φ, hΦ⟩ := phi_ex cs hM hR hX hBD
  exact ⟨X, Φ, hX, hBD, hΦ, moves cs hR hX hΦ⟩

end FLOWM
