/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PrSumRe
public import Library.MilnorTools.ThreeComplex

@[expose] public section

/-!
# A flat vector gives a flat function (Section 3.1)

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Section 3.1, equation (3.2): for a flat vector `w`, that is `dw = Ω w`, and `f = ⟨x, w⟩/κ`, `κ = mh/2 + 1`, we have `df = ⟨w, dx⟩`, and `f` is homogeneous of degree `κ`.

HAND PROOF of `of_flat`. Let `z ∈ U`.
1. By the product rule `κ df_z(ξ) = ⟨ξ, w⟩ + ⟨z, dw(ξ)⟩`. The system gives `dw(ξ)` as `m` times the sum over the positive roots `b` of `b(ξ)/b(z)` times the projection of `w` to the line of `b`.
2. In `⟨z, dw(ξ)⟩` the factor `b(z)` cancels. The rest is `m` times the sum of the products of the projections of `ξ` and `w`. The sum of the projections to the lines of the positive roots is `h/2` times the identity. So `⟨z, dw(ξ)⟩ = (mh/2) ⟨ξ, w⟩`.
3. Together `κ df_z(ξ) = (mh/2 + 1) ⟨ξ, w⟩`, so `df_z(ξ) = ⟨w, ξ⟩`.
4. This holds at each point of the open set `U`, so `f` is holomorphic on `U`, and its second derivatives are `⟨η, dw(ξ)⟩`. By the system for `w` this is the system of second order for `f`. With `ξ = z` step 3 gives the equation of Euler `df_z(z) = ⟨w, z⟩ = κ f(z)`. So `f` is a flat function.

FIDELITY STATEMENT. `W` is finite and irreducible, `U` is an open set of `V_ℂ` without a mirror point, `IsFlatm cs m w U` says `dw = Ω w` on `U`, and `f` is any function that is `⟨x, w⟩/κ` on `U`. `IsSolm cs χ m f z` says that `f` is a flat function of level `m` near `z`: holomorphic, with the system of second order and the equation of Euler. The form `bil` is half of the printed `⟨ , ⟩`, on both sides, and `2/(mh+2) = 1/κ`.
Differences: the law `f(e^t x) = e^(κt) f(x)` along a path is not in this theorem, only its derivative (Euler). The law is in `MilnorFibres.FlatScaling.scaling`. The converse, that each flat function comes from such a `w`, is in `grad_ex` and `to_flat`.
The reader's verdict is in CORRESPONDENCE.md at Section 3.1.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace BOUNDM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLSOL LINEZ LOC6Z SOLM EDGEM

open OBEDGE (prR oCh cCh re2c tube)

open CLBOUND (Zn Ue Cj Dj)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

noncomputable def Omm (cs : CoxeterSystem M W) (m : ℕ) (z ξ x : B → ℂ) : B → ℂ := (m : ℂ) • LINEZ.Om cs z ξ x

/-- `w` is a flat vector on `U`: `w` is holomorphic and `dw = m Om w`, that is `d_ξ w = m ∑_u ((u, ξ)/(u, z)) (u, w) u`, the sum over the positive roots. (`LOC6Z.SolSrc` without a source.) -/
def IsFlatm (cs : CoxeterSystem M W) (m : ℕ) (w : (B → ℂ) → B → ℂ) (U : Set (B → ℂ)) : Prop :=
  ∀ z ∈ U, DifferentiableAt ℂ w z ∧ ∀ ξ, fderiv ℂ w z ξ = Omm cs m z ξ (w z)

/-- BOUND holds on `R`: `R` is open, convex, and has no mirror points; and each solution `f` on `R` has a bounded gradient on each bounded part of `R`, is Lipschitz there, and extends continuously to the closure of `R`. -/
def Goodm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Set (B → ℂ)) : Prop :=
  IsOpen R ∧ Convex ℝ R ∧ NoMirror cs R ∧ ∀ f : (B → ℂ) → ℂ, (∀ z ∈ R, IsSolm cs χ m f z) →
    (∀ r : ℝ, ∃ C : ℝ, ∀ z ∈ R, ‖z‖ ≤ r → ‖fderiv ℂ f z‖ ≤ C) ∧
    (∀ r : ℝ, ∃ L : NNReal, LipschitzOnWith L f (R ∩ Metric.closedBall 0 r)) ∧
    ∃ F : (B → ℂ) → ℂ, ContinuousOn F (closure R) ∧ Set.EqOn F f R

/-- `F` gives the boundary values of the solution `f` on `R`: `F` is continuous on the closure of `R` and equal to `f` on `R`. -/
def BVm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Set (B → ℂ)) (F : (B → ℂ) → ℂ) : Prop :=
  (∀ z ∈ R, IsSolm cs χ m F z) ∧ ContinuousOn F (closure R)

end Def

def UNIT_BOUNDM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
  ((∀ l : (B → ℂ) →L[ℂ] ℂ, ∃! w : B → ℂ, bil M w = l) ∧
    ∀ U : Set (B → ℂ), IsOpen U → NoMirror cs U → ∀ (f : (B → ℂ) → ℂ) (w : (B → ℂ) → B → ℂ),
      (∀ z ∈ U, IsSolm cs χ m f z ∧ HasFDerivAt f (bil M (w z)) z) ↔ IsFlatm cs m w U ∧ ∀ z ∈ U, f z = 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * bil M z (w z)) ∧
  (∀ (e : ℂ) (P Q : Set (B →₀ ℝ)), ‖e‖ = 1 → P ⊆ roots cs → Q ⊆ roots cs → (∀ b ∈ roots cs, b ∈ P ∨ -b ∈ P ∨ b ∈ Q ∨ -b ∈ Q) → Goodm cs χ m (Zn M e P Q)) ∧
  ((∀ e : ℂ, ‖e‖ = 1 → Goodm cs χ m (Ue cs e)) ∧ Goodm cs χ m (tube M) ∧ (∀ j, Goodm cs χ m (Cj cs j)) ∧ ∀ j, ∀ s : ℝ, s = 1 ∨ s = -1 → Goodm cs χ m (Dj cs s j)) ∧
  (∀ j, ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ F₁ F₂ G : (B → ℂ) → ℂ, BVm cs χ m (tube M) F₁ → BVm cs χ m (Cj cs j) F₂ → BVm cs χ m (Dj cs s j) G → Set.EqOn G F₁ (Dj cs s j ∩ tube M) → Set.EqOn G F₂ (Dj cs s j ∩ Cj cs j) →
    ∀ z, pr M (simpleRoot j) z = 0 → (∀ i, 0 ≤ (pr M (simpleRoot i) z).re) → z ∈ closure (tube M) ∧ z ∈ closure (Cj cs j) ∧ z ∈ closure (Dj cs s j) ∧ F₁ z = G z ∧ F₂ z = G z) ∧
  (closure (tube M) = {z | ∀ j, 0 ≤ (pr M (simpleRoot j) z).re} ∧ SolExm cs χ m ∧
    ∀ F, BVm cs χ m (tube M) F → IsRSolm cs χ m (fun x => (F (re2c x)).re) ∧ IsRSolm cs χ m (fun x => (F (re2c x)).im)) ∧
  ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∃ p : B → (B → ℂ) → ℂ, (∀ j, BVm cs χ m (tube M) (p j)) ∧
    (∀ i j, p j (cv (ω i)) = if i = j then 1 else 0) ∧
    (∀ F, BVm cs χ m (tube M) F → ∀ z ∈ closure (tube M), F z = ∑ i, F (cv (ω i)) * p i z) ∧
    (∀ z ∈ tube M, (fderiv ℂ (fun y i => p i y) z).IsInvertible) ∧
    (∀ j, ∀ z ∈ closure (tube M), p j (fun i => (starRingEnd ℂ) (z i)) = (starRingEnd ℂ) (p j z)) ∧
    (∀ j, ∀ x ∈ cCh M, prR M (simpleRoot j) x ≠ 0 → 0 < (p j (re2c x)).re) ∧
    (∀ j, ∀ z ∈ closure (tube M), pr M (simpleRoot j) z = 0 → p j z = 0) ∧
    ∀ j F, BVm cs χ m (tube M) F → (∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → F (re2c x) = 0) → ∀ z ∈ closure (tube M), F z = F (cv (ω j)) * p j z

end BOUNDM

namespace BOUNDM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open EDGEM (IsRSolm SolExm)

open OBEDGE hiding IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

open EDGEM (bridge two_c three_c zero_tube solEx three_complex)

open CLBOUND hiding IsFlat Good BV UNIT_CLBOUND unitProof_CLBOUND hh2 to_flat of_flat grad_ex ray_mono flat_bdd good_Zn good_Ue good_tube good_Cj good_Dj wall bv_re bv_im zero_edges expand wall_open wall_zero frame_tube basis_ex

section Bridge

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "bf" => F16.CoxeterMatrix.geometricForm M

local notation "bil" => LOC6Z.bil

local notation "nrm" => LOC6Z.nrm

theorem Omm_bil (z ξ x η : B → ℂ) : bil M (Omm cs m z ξ x) η =
    ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (m : ℂ) * (pr M u.1 ξ * pr M u.1 η / pr M u.1 z * pr M u.1 x) else 0 := by
  have h1 : bil M (Omm cs m z ξ x) η = (m : ℂ) * bil M (LINEZ.Om cs z ξ x) η := by
    show bilL M ((m : ℂ) • LINEZ.Om cs z ξ x) η = _
    rw [map_smul]; rfl
  rw [h1, Om_bil, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rfl
  · rw [mul_zero]

theorem Omm_nonneg {z v : B → ℂ} (h : ∀ b ∈ roots cs, 0 ≤ (pr M b v * (starRingEnd ℂ) (pr M b z)).re) (y : B → ℂ) : 0 ≤ LOC6Z.hr M (Omm cs m z v y) y := by
  have h1 : Omm cs m z v y = ((m : ℝ) : ℂ) • LINEZ.Om cs z v y := by rw [Complex.ofReal_natCast]; rfl
  rw [h1, LOC6Z.hr_smul]
  exact mul_nonneg (Nat.cast_nonneg _) (LOC6Z.Om_nonneg cs h y)

theorem Omm_conj (z ξ x : B → ℂ) : Omm cs m (CJ B z) (CJ B ξ) (CJ B x) = CJ B (Omm cs m z ξ x) := by
  simp only [Omm, CLBOUND.Om_conj, CJ_smul, map_natCast]

theorem hh2 : ((m : ℂ) * (χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m * χ.order + 1))

theorem to_flat {U : Set (B → ℂ)} (hU : IsOpen U) {f : (B → ℂ) → ℂ} {w : (B → ℂ) → B → ℂ} (H : ∀ z ∈ U, IsSolm cs χ m f z ∧ HasFDerivAt f (bil M (w z)) z) :
    IsFlatm cs m w U ∧ ∀ z ∈ U, f z = 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * bil M z (w z) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : w =ᶠ[𝓝 z] fun y => (bilE cs).symm (fderiv ℂ f y) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      rw [(H y hy).2.fderiv, ← bilE_apply cs, ContinuousLinearEquiv.symm_apply_apply]
    have hd : DifferentiableAt ℂ (fderiv ℂ f) z := (H z hz).1.1.fderiv.differentiableAt
    have h2 : DifferentiableAt ℂ w z := h1.differentiableAt_iff.2 (((bilE cs).symm : ((B → ℂ) →L[ℂ] ℂ) →L[ℂ] (B → ℂ)).differentiableAt.comp z hd)
    refine ⟨h2, fun ξ => bil_inj cs (ContinuousLinearMap.ext fun η => ?_)⟩
    show bil M _ η = bil M _ η
    have h3 : (fun y => fderiv ℂ f y η) =ᶠ[𝓝 z] fun y => bil M η (w y) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      rw [(H y hy).2.fderiv, bil_symm]
    have h4 : HasFDerivAt (fun y => bil M η (w y)) ((bil M η).comp (fderiv ℂ w z)) z := (bil M η).hasFDerivAt.comp z h2.hasFDerivAt
    have h5 := (H z hz).1.2.self_of_nhds.1 ξ η
    rw [h3.fderiv_eq, h4.fderiv] at h5
    rw [bil_symm, Omm_bil]
    refine h5.trans (Finset.sum_congr rfl fun u _ => ?_)
    rw [(H z hz).2.fderiv, bil_symm, bil_vec]
  · have h1 := (H z hz).1.2.self_of_nhds.2
    rw [(H z hz).2.fderiv, bil_symm] at h1
    rw [h1]
    have := hh2 cs χ m
    field_simp <;> ring

theorem of_flat (hM : IsIrreducible M) {U : Set (B → ℂ)} (hU : IsOpen U) (hN : CLSOL.NoMirror cs U) {f : (B → ℂ) → ℂ} {w : (B → ℂ) → B → ℂ} (H : IsFlatm cs m w U)
    (Hf : ∀ z ∈ U, f z = 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * bil M z (w z)) : ∀ z ∈ U, IsSolm cs χ m f z ∧ HasFDerivAt f (bil M (w z)) z := by
  have hh := hh2 cs χ m
  have hg : ∀ z ∈ U, HasFDerivAt f (bil M (w z)) z := fun z hz => by
    have h1 : f =ᶠ[𝓝 z] fun y => 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * bil M y (w y) := by filter_upwards [hU.mem_nhds hz] with y hy using Hf y hy
    have h2 : HasFDerivAt (fun y => bilE cs y) ((bilE cs : (B → ℂ) →L[ℂ] ((B → ℂ) →L[ℂ] ℂ))) z := (bilE cs).hasFDerivAt
    have h3 := (h2.clm_apply (H z hz).1.hasFDerivAt).const_mul (2 / ((m : ℂ) * (χ.order : ℂ) + 2))
    refine HasFDerivAt.congr_of_eventuallyEq ?_ h1
    refine h3.congr_fderiv (ContinuousLinearMap.ext fun ξ => ?_)
    show 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * (bil M z (fderiv ℂ w z ξ) + bil M ξ (w z)) = bil M (w z) ξ
    rw [(H z hz).2 ξ, bil_symm z, Omm_bil]
    have h4 : (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (m : ℂ) * (pr M u.1 ξ * pr M u.1 z / pr M u.1 z * pr M u.1 (w z)) else 0) = (m : ℂ) * ((χ.order : ℂ) / 2 * bil M ξ (w z)) := by
      rw [← pos_bil cs χ hM, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hu
      · rw [mul_div_cancel_right₀ _ (hN z hz u hu)]
      · rw [mul_zero]
    rw [h4, bil_symm (w z)]
    field_simp <;> ring
  intro z hz
  refine ⟨⟨CLSOL.AN.analyticAt_fd (fun y hy => (hg y hy).differentiableAt.differentiableWithinAt) (hU.mem_nhds hz), ?_⟩, hg z hz⟩
  filter_upwards [hU.mem_nhds hz] with y hy
  refine ⟨fun ξ η => ?_, ?_⟩
  · have h3 : (fun y => fderiv ℂ f y η) =ᶠ[𝓝 y] fun y => bil M η (w y) := by
      filter_upwards [hU.mem_nhds hy] with x hx
      rw [(hg x hx).fderiv, bil_symm]
    have h4 : HasFDerivAt (fun y => bil M η (w y)) ((bil M η).comp (fderiv ℂ w y)) y := (bil M η).hasFDerivAt.comp y (H y hy).1.hasFDerivAt
    rw [h3.fderiv_eq, h4.fderiv]
    show bil M η (fderiv ℂ w y ξ) = _
    rw [(H y hy).2, bil_symm, Omm_bil]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [(hg y hy).fderiv, bil_symm (w y), bil_vec]
  · rw [(hg y hy).fderiv, bil_symm, Hf y hy]
    field_simp <;> ring

/-- a solution on `U` has a flat gradient vector -/
theorem grad_ex {U : Set (B → ℂ)} (hU : IsOpen U) {f : (B → ℂ) → ℂ} (H : ∀ z ∈ U, IsSolm cs χ m f z) :
    ∃ w : (B → ℂ) → B → ℂ, IsFlatm cs m w U ∧ ∀ z ∈ U, HasFDerivAt f (bil M (w z)) z := by
  have h : ∀ z ∈ U, HasFDerivAt f (bil M ((bilE cs).symm (fderiv ℂ f z))) z := fun z hz => by
    rw [← bilE_apply cs, ContinuousLinearEquiv.apply_symm_apply]; exact (H z hz).1.differentiableAt.hasFDerivAt
  exact ⟨fun z => (bilE cs).symm (fderiv ℂ f z), (to_flat cs χ m hU fun z hz => ⟨H z hz, h z hz⟩).1, h⟩

end Bridge

section Bound

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "bf" => F16.CoxeterMatrix.geometricForm M

local notation "bil" => LOC6Z.bil

local notation "nrm" => LOC6Z.nrm

/-- the norm of a flat vector does not decrease along the ray -/
theorem ray_mono {w : (B → ℂ) → B → ℂ} {R : Set (B → ℂ)} (hw : IsFlatm cs m w R) {x v : B → ℂ} (hs : ∀ t : ℝ, 0 ≤ t → x + (t : ℂ) • v ∈ R)
    (hv : ∀ t : ℝ, 0 ≤ t → ∀ b ∈ roots cs, 0 ≤ (pr M b v * (starRingEnd ℂ) (pr M b (x + (t : ℂ) • v))).re) : nrm M (w x) ≤ nrm M (w (x + v)) := by
  let γ : ℝ → B → ℂ := fun t => w (x + (t : ℂ) • v)
  have hγ : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (Omm cs m (x + (t : ℂ) • v) v (γ t)) t := fun t ht => by
    obtain ⟨h1, h2⟩ := hw _ (hs t ht)
    rw [← h2 v]
    have h3 : HasDerivAt (fun t : ℝ => x + (t : ℂ) • v) v t := by
      have h4 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      simpa using (h4.smul_const v).const_add x
    exact (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h3
  have h1 : MonotoneOn (fun t => LOC6Z.hr M (γ t) (γ t)) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t ht => (LOC6Z.hr_deriv (hγ t ht.1)).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Icc] at ht
      exact (LOC6Z.hr_deriv (hγ t ht.1.le)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(LOC6Z.hr_deriv (hγ t ht.1.le)).deriv]
      exact mul_nonneg zero_le_two (Omm_nonneg cs m (hv t ht.1.le) _)
  have h2 := h1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h3 : γ 0 = w x := by simp [γ]
  have h4 : γ 1 = w (x + v) := by simp [γ]
  simp only [h3, h4] at h2
  exact Real.sqrt_le_sqrt h2

/-- **the bound**: a flat vector on a region given by signs is bounded on bounded parts -/
theorem flat_bdd {x₀ : B →₀ ℝ} {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ b ∈ roots cs, δ ≤ |bf b x₀|) {e : ℂ} (he : ‖e‖ = 1) {P Q : Set (B →₀ ℝ)} (hP : P ⊆ roots cs) (hQ : Q ⊆ roots cs)
    {w : (B → ℂ) → B → ℂ} (hw : IsFlatm cs m w (Zn M e P Q)) (r : ℝ) : ∃ C : ℝ, ∀ x ∈ Zn M e P Q, ‖x‖ ≤ r → nrm M (w x) ≤ C := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ q, ‖LOC6Z.dir cs x₀ e q‖ ≤ c := by
    obtain ⟨q, hq⟩ := Finite.exists_max fun q => ‖LOC6Z.dir cs x₀ e q‖
    exact ⟨_, hq⟩
  let K : Set (B → ℂ) := {z | (∀ b ∈ P, δ ≤ (e * pr M b z).re) ∧ ∀ b ∈ Q, δ ≤ (e * pr M b z).im} ∩ Metric.closedBall 0 (r + c)
  have hK : IsCompact K := by
    refine (isCompact_closedBall _ _).inter_left ?_
    have : {z | (∀ b ∈ P, δ ≤ (e * pr M b z).re) ∧ ∀ b ∈ Q, δ ≤ (e * pr M b z).im} = (⋂ b ∈ P, {z | δ ≤ (e * pr M b z).re}) ∩ ⋂ b ∈ Q, {z | δ ≤ (e * pr M b z).im} := by ext; simp
    rw [this]
    exact (isClosed_biInter fun b _ => isClosed_le continuous_const (Complex.continuous_re.comp (continuous_const.mul (pr M b).continuous))).inter
      (isClosed_biInter fun b _ => isClosed_le continuous_const (Complex.continuous_im.comp (continuous_const.mul (pr M b).continuous)))
  have hKR : K ⊆ Zn M e P Q := fun z hz => ⟨fun b hb => hδ.trans_le (hz.1.1 b hb), fun b hb => hδ.trans_le (hz.1.2 b hb)⟩
  have hwc : ContinuousOn w K := fun z hz => (hw z (hKR hz)).1.continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (LOC6Z.nrm_cont (M := M) |>.comp_continuousOn hwc)
  refine ⟨A, fun x hx hxr => ?_⟩
  obtain ⟨q, hq⟩ := dir_ex cs hδ h0 he hP hQ hx
  refine (ray_mono cs m hw (fun t ht => (hq t ht).1) fun t ht => (hq t ht).2.2.2).trans ((le_abs_self _).trans (hA _ ⟨?_, ?_⟩))
  · have h4 := hq 1 zero_le_one
    have h5 : x + ((1 : ℝ) : ℂ) • LOC6Z.dir cs x₀ e q = x + LOC6Z.dir cs x₀ e q := by simp
    rw [h5, one_mul] at h4
    exact ⟨h4.2.1, h4.2.2.1⟩
  · rw [mem_closedBall_zero_iff]; exact norm_add_le_of_le hxr (hc q)

/-- **BOUND on a region given by signs** -/
theorem good_Zn (hM : IsIrreducible M) {e : ℂ} (he : ‖e‖ = 1) {P Q : Set (B →₀ ℝ)} (hP : P ⊆ roots cs) (hQ : Q ⊆ roots cs) (hc : ∀ b ∈ roots cs, b ∈ P ∨ -b ∈ P ∨ b ∈ Q ∨ -b ∈ Q) :
    Goodm cs χ m (Zn M e P Q) := by
  have hO : IsOpen (Zn M e P Q) := isOpen_Zn ((roots_fin cs).subset hP) ((roots_fin cs).subset hQ)
  refine ⟨hO, convex_Zn e P Q, noMirror_Zn cs hc, fun f hf => ?_⟩
  obtain ⟨w, hw, hg⟩ := grad_ex cs χ m hO hf
  obtain ⟨x₀, δ, hδ, h0, -, -⟩ := reg_ex cs χ hM
  obtain ⟨c, hc0, hc⟩ := LOC6Z.nrm_le (M := M)
  have h1 : ∀ r : ℝ, ∃ C : ℝ, ∀ z ∈ Zn M e P Q, ‖z‖ ≤ r → ‖fderiv ℂ f z‖ ≤ C := fun r => by
    obtain ⟨C, hC⟩ := flat_bdd cs m hδ h0 he hP hQ hw r
    refine ⟨2 * max C 0 * c, fun z hz hr => ?_⟩
    rw [(hg z hz).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => (LOC6Z.bil_bound cs _ _).trans ?_
    have h2 := (hC z hz hr).trans (le_max_left C 0)
    have h3 := hc fun i => (starRingEnd ℂ) (η i)
    have h4 : ‖fun i => (starRingEnd ℂ) (η i)‖ = ‖η‖ := by simp [Pi.norm_def]
    rw [h4] at h3
    calc _ ≤ 2 * max C 0 * (c * ‖η‖) := mul_le_mul (by linarith) h3 (LOC6Z.nrm_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 : ∀ r : ℝ, ∃ L : NNReal, LipschitzOnWith L f (Zn M e P Q ∩ Metric.closedBall 0 r) := fun r => by
    obtain ⟨C, hC⟩ := h1 r
    refine ⟨C.toNNReal, Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (𝕜 := ℂ) (fun x hx => (hg x hx.1).hasFDerivWithinAt) (fun x hx => ?_) ((convex_Zn e P Q).inter (convex_closedBall _ _))⟩
    have h3 := hC x hx.1 (mem_closedBall_zero_iff.1 hx.2)
    rw [(hg x hx.1).fderiv] at h3
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact h3.trans (Real.le_coe_toNNReal C)
  exact ⟨h1, h2, LOC6Z.extends_cl h2 fun x hx => (hg x hx).continuousAt.continuousWithinAt⟩

end Bound

section Regions

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "bf" => F16.CoxeterMatrix.geometricForm M

local notation "bil" => LOC6Z.bil

local notation "nrm" => LOC6Z.nrm

theorem good_Ue (hM : IsIrreducible M) {e : ℂ} (he : ‖e‖ = 1) : Goodm cs χ m (Ue cs e) := by
  rw [Ue_eq]
  exact good_Zn cs χ m hM he (fun b hb => hb.1) (Set.empty_subset _) fun b hb => (PR_or cs hb).elim Or.inl fun h => Or.inr (Or.inl h)

theorem good_tube (hM : IsIrreducible M) : Goodm cs χ m (tube M) := by
  rw [tube_eq cs]
  exact good_Zn cs χ m hM (by simp) (fun b hb => hb.1) (Set.empty_subset _) fun b hb => (PR_or cs hb).elim Or.inl fun h => Or.inr (Or.inl h)

theorem good_Cj (hM : IsIrreducible M) (j : B) : Goodm cs χ m (Cj cs j) := by
  rw [Cj_eq]
  refine good_Zn cs χ m hM (by simp) ?_ (Set.empty_subset _) fun b hb => ?_
  · rintro _ ⟨b, hb, rfl⟩; exact F16.Glue.geometricRepresentation_mem_roots cs _ hb.1
  · rcases PR_or cs (F16.Glue.geometricRepresentation_mem_roots cs (cs.simple j) hb) with h | h
    · exact Or.inl ⟨_, h, sj_inv cs j b⟩
    · exact Or.inr (Or.inl ⟨_, h, by rw [map_neg, sj_inv]⟩)

theorem good_Dj (hM : IsIrreducible M) (j : B) {s : ℝ} (hs : s = 1 ∨ s = -1) : Goodm cs χ m (Dj cs s j) := by
  rw [Dj_eq]
  refine good_Zn cs χ m hM (by simp) (fun b hb => hb.1.1) (fun b hb => by rw [Set.mem_singleton_iff.1 hb]; exact s_root cs hs j) ?_
  have key : simpleRoot j ∈ ({s • simpleRoot j} : Set (B →₀ ℝ)) ∨ -simpleRoot j ∈ ({s • simpleRoot j} : Set (B →₀ ℝ)) := by
    rcases hs with rfl | rfl
    · left; simp
    · right; simp
  intro b hb
  rcases PR_or cs hb with h | h
  · by_cases h' : b = simpleRoot j
    · subst h'; exact Or.inr (Or.inr key)
    · exact Or.inl ⟨h, h'⟩
  · by_cases h' : -b = simpleRoot j
    · have h2 : b = -simpleRoot j := by rw [← h', neg_neg]
      rw [h2, neg_neg]; exact Or.inr (Or.inr key.symm)
    · exact Or.inr (Or.inl ⟨h, h'⟩)

/-- **the wall** -/
theorem wall (hM : IsIrreducible M) (j : B) {s : ℝ} (hs : s = 1 ∨ s = -1) {F₁ F₂ G : (B → ℂ) → ℂ} (h1 : BVm cs χ m (tube M) F₁) (h2 : BVm cs χ m (Cj cs j) F₂) (hG : BVm cs χ m (Dj cs s j) G)
    (e1 : Set.EqOn G F₁ (Dj cs s j ∩ tube M)) (e2 : Set.EqOn G F₂ (Dj cs s j ∩ Cj cs j)) {z : B → ℂ} (h0 : pr M (simpleRoot j) z = 0) (hz : ∀ i, 0 ≤ (pr M (simpleRoot i) z).re) :
    z ∈ closure (tube M) ∧ z ∈ closure (Cj cs j) ∧ z ∈ closure (Dj cs s j) ∧ F₁ z = G z ∧ F₂ z = G z := by
  obtain ⟨c1, c2⟩ := closure_Dj_tube cs χ hM j hs h0 hz
  have key : ∀ {R : Set (B → ℂ)} {F : (B → ℂ) → ℂ}, ContinuousOn F (closure R) → Set.EqOn G F (Dj cs s j ∩ R) → z ∈ closure (Dj cs s j ∩ R) → F z = G z := fun {R F} hF he hc =>
    (he.of_subset_closure (hG.2.mono (closure_mono Set.inter_subset_left)) (hF.mono (closure_mono Set.inter_subset_right)) subset_closure le_rfl hc).symm
  exact ⟨closure_mono Set.inter_subset_right c1, closure_mono Set.inter_subset_right c2, closure_mono Set.inter_subset_left c1, key h1.2 e1 c1, key h2.2 e2 c2⟩

end Regions

section Edge

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "bf" => F16.CoxeterMatrix.geometricForm M

local notation "bil" => LOC6Z.bil

local notation "nrm" => LOC6Z.nrm

theorem BVm.lin {R : Set (B → ℂ)} {F G : (B → ℂ) → ℂ} (hF : BVm cs χ m R F) (hG : BVm cs χ m R G) (a b : ℂ) : BVm cs χ m R (fun z => a * F z + b * G z) :=
  ⟨fun z hz => (SOLM.isSol_lin cs χ m (hF.1 z hz) (hG.1 z hz) a b).1, (hF.2.const_smul a).add (hG.2.const_smul b)⟩

theorem BVm.zero (R : Set (B → ℂ)) : BVm cs χ m R (fun _ => 0) := ⟨fun z _ => SOLM.isSol_zero cs χ m z, continuousOn_const⟩

theorem BVm.sum {R : Set (B → ℂ)} {p : B → (B → ℂ) → ℂ} (hp : ∀ i, BVm cs χ m R (p i)) (c : B → ℂ) (s : Finset B) : BVm cs χ m R (fun z => ∑ i ∈ s, c i * p i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BVm.zero cs χ m R
  | insert k s hk ih =>
    have h := BVm.lin cs χ m (hp k) ih (c k) 1
    simp only [Finset.sum_insert hk]
    simpa only [one_mul] using h

/-- a solution on a region where BOUND holds has boundary values -/
theorem BVm.ex {R : Set (B → ℂ)} (hR : Goodm cs χ m R) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ R, IsSolm cs χ m f z) : ∃ F, BVm cs χ m R F ∧ Set.EqOn F f R := by
  obtain ⟨-, -, F, h1, h2⟩ := hR.2.2.2 f hf
  exact ⟨F, ⟨fun z hz => SOLM.isSol_congr cs χ m (by filter_upwards [hR.1.mem_nhds hz] with y hy using (h2 hy).symm) (hf z hz), h1⟩, h2⟩

theorem bv_re (hM : IsIrreducible M) {F : (B → ℂ) → ℂ} (h : BVm cs χ m (tube M) F) : IsRSolm cs χ m (fun x => (F (re2c x)).re) := by
  have h1 := (bridge cs (χ := χ) (f := F) fun x hx => h.1 _ (re2c_tube.2 hx)).1
  exact ⟨Complex.continuous_re.comp_continuousOn (h.2.comp (RC B).continuous.continuousOn fun x hx => re2c_cl cs χ hM hx), fun x hx => (h1 x hx).1, fun x hx => (h1 x hx).2.1, fun x hx => (h1 x hx).2.2⟩

theorem bv_im (hM : IsIrreducible M) {F : (B → ℂ) → ℂ} (h : BVm cs χ m (tube M) F) : IsRSolm cs χ m (fun x => (F (re2c x)).im) := by
  have h1 := bv_re cs χ m hM (BVm.lin cs χ m h h (-Complex.I) 0)
  have h2 : (fun x : B → ℝ => (-Complex.I * F (re2c x) + 0 * F (re2c x)).re) = fun x => (F (re2c x)).im := funext fun x => by simp
  rwa [h2] at h1

variable {ω : B → B →₀ ℝ}

/-- a solution that is 0 at the edges is 0 -/
theorem zero_edges (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) {F : (B → ℂ) → ℂ} (h : BVm cs χ m (tube M) F) (h0 : ∀ i, F (cv (ω i)) = 0) : ∀ z ∈ closure (tube M), F z = 0 := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h1 := two_c cs hm hφ hM hω (bv_re cs χ m hM h) (IsRSolm.zero cs) fun i => by rw [← cv_re2c, h0]; rfl
  have h2 := two_c cs hm hφ hM hω (bv_im cs χ m hM h) (IsRSolm.zero cs) fun i => by rw [← cv_re2c, h0]; rfl
  have h3 := zero_tube cs hm hφ hM hω h.1 fun x hx => Complex.ext (h1 x fun j => (hx j).le) (h2 x fun j => (hx j).le)
  exact fun z hz => eq_cl h.2 continuousOn_const (G := fun _ => 0) h3 hz

/-- each solution is the combination of the edge basis -/
theorem expand (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : ∀ j, BVm cs χ m (tube M) (p j)) (hd : ∀ i j, p j (cv (ω i)) = if i = j then 1 else 0)
    {F : (B → ℂ) → ℂ} (h : BVm cs χ m (tube M) F) : ∀ z ∈ closure (tube M), F z = ∑ i, F (cv (ω i)) * p i z := fun z hz => by
  have h1 := zero_edges cs χ m hm hM hω (BVm.lin cs χ m h (BVm.sum cs χ m hp (fun i => F (cv (ω i))) Finset.univ) 1 (-1)) (fun k => by
    simp only [hd]; simp) z hz
  linear_combination h1

theorem BVm.conj (hM : IsIrreducible M) {F : (B → ℂ) → ℂ} (h : BVm cs χ m (tube M) F) : BVm cs χ m (tube M) (fun z => (starRingEnd ℂ) (F (CJ B z))) := by
  obtain ⟨hO, -, hN, -⟩ := good_tube cs χ m hM
  obtain ⟨w, hw, hg⟩ := grad_ex cs χ m hO h.1
  have h2 := (to_flat cs χ m hO fun z hz => ⟨h.1 z hz, hg z hz⟩).2
  constructor
  · refine fun z hz => (of_flat cs χ m hM hO hN (w := fun z => CJ B (w (CJ B z))) (fun z hz => ?_) (fun z hz => ?_) z hz).1
    · obtain ⟨a1, a2⟩ := hw _ (CJ_tube hz)
      have a3 := conj_deriv a1.hasFDerivAt
      refine ⟨a3.differentiableAt, fun ξ => ?_⟩
      rw [a3.fderiv]
      show CJ B (fderiv ℂ w (CJ B z) (CJ B ξ)) = _
      rw [a2, ← Omm_conj, CJ_CJ, CJ_CJ]
    · rw [h2 _ (CJ_tube hz), map_mul, ← bil_conj, CJ_CJ]
      congr 1
      have h3 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
      simp only [map_div₀, map_add, map_mul, map_natCast, h3]
  · refine Complex.continuous_conj.comp_continuousOn (h.2.comp (CJ B).continuous.continuousOn fun z hz => ?_)
    rw [closure_tube cs χ hM] at hz ⊢
    intro j; rw [pr_conj, Complex.conj_re]; exact hz j

end Edge

section Wall

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "bf" => F16.CoxeterMatrix.geometricForm M

local notation "bil" => LOC6Z.bil

local notation "nrm" => LOC6Z.nrm

/-- **the boundary values of a solution that is 0 at the real points of the closed wall are 0 on the complex wall**; first at the points on no other wall -/
theorem wall_open (hM : IsIrreducible M) {F : (B → ℂ) → ℂ} (h : BVm cs χ m (tube M) F) {j : B} (hr : ∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → F (re2c x) = 0)
    {z : B → ℂ} (hj : pr M (simpleRoot j) z = 0) (hz : ∀ i, i ≠ j → 0 < (pr M (simpleRoot i) z).re) : F z = 0 := by
  obtain ⟨x₀, -, -, -, -, hx₀⟩ := reg_ex cs χ hM
  obtain ⟨hO, -, -, hG⟩ := good_tube cs χ m hM
  obtain ⟨-, hL, -⟩ := hG F h.1
  let x : B → ℝ := fun i => (z i).re
  let y : B → ℝ := fun i => (z i).im
  have hzl : ell x y x₀ 0 Complex.I = z := funext fun i => by
    show ((z i).re : ℂ) + Complex.I * ((z i).im : ℂ) + ((0 : ℝ) : ℂ) * _ = z i
    rw [Complex.ofReal_zero, zero_mul, add_zero, mul_comm]; exact Complex.re_add_im _
  have hxy : ∀ b, pr M b z = ((prR M b x : ℝ) : ℂ) + Complex.I * ((prR M b y : ℝ) : ℂ) := fun b => by
    conv_lhs => rw [← hzl]
    rw [ell_pr]; simp
  have hx : ∀ b, (pr M b z).re = prR M b x := fun b => by rw [hxy]; simp
  have hy : ∀ b, (pr M b z).im = prR M b y := fun b => by rw [hxy]; simp
  have hxj : prR M (simpleRoot j) x = 0 := by rw [← hx, hj]; rfl
  have hyj : prR M (simpleRoot j) y = 0 := by rw [← hy, hj]; rfl
  let S : Set ℂ := {ζ | ∀ i, i ≠ j → 0 < prR M (simpleRoot i) x + ζ.re * prR M (simpleRoot i) y}
  have hSO : IsOpen S := by
    have : S = ⋂ i, {ζ : ℂ | i ≠ j → 0 < prR M (simpleRoot i) x + ζ.re * prR M (simpleRoot i) y} := by ext; simp [S]
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases hi : i = j
    · simp [hi]
    · simp only [ne_eq, hi, not_false_eq_true, true_implies]
      exact isOpen_lt continuous_const (continuous_const.add (Complex.continuous_re.mul continuous_const))
  have hSc : Convex ℝ S := fun a ha b hb s t hs ht hst i hi => by
    have h1 := comb_pos hs ht hst (ha i hi) (hb i hi)
    have h2 : (s • a + t • b).re = s * a.re + t * b.re := by simp
    rw [h2]
    have : prR M (simpleRoot i) x = (s + t) * prR M (simpleRoot i) x := by rw [hst, one_mul]
    rw [this]; linarith
  have h0S : (0 : ℂ) ∈ S := fun i hi => by rw [Complex.zero_re, zero_mul, add_zero, ← hx]; exact hz i hi
  have hIS : Complex.I ∈ S := fun i hi => by rw [Complex.I_re, zero_mul, add_zero, ← hx]; exact hz i hi
  have hT : ∀ ζ ∈ S, ∀ ε : ℝ, 0 < ε → ell x y x₀ ε ζ ∈ tube M := fun ζ hζ ε hε i => by
    rw [ell_re, hx₀, mul_one]
    by_cases hi : i = j
    · subst hi; rw [hxj, hyj]; linarith
    · linarith [hζ i hi]
  have hT0 : ∀ ζ ∈ S, ell x y x₀ 0 ζ ∈ closure (tube M) := fun ζ hζ => by
    rw [closure_tube cs χ hM]
    intro i
    rw [ell_re, zero_mul, add_zero]
    by_cases hi : i = j
    · subst hi; rw [hxj, hyj]; simp
    · exact (hζ i hi).le
  let φ : ℝ → ℂ → ℂ := fun ε ζ => F (ell x y x₀ ε ζ)
  have hφ : ∀ ε : ℝ, 0 < ε → DifferentiableOn ℂ (φ ε) S := fun ε hε ζ hζ => by
    have h1 : DifferentiableAt ℂ (ell x y x₀ ε) ζ := ((differentiableAt_const _).add (differentiableAt_id.smul_const _)).add (differentiableAt_const _)
    exact (DifferentiableAt.comp ζ (h.1 _ (hT ζ hζ ε hε)).1.differentiableAt h1).differentiableWithinAt
  have hlim : TendstoLocallyUniformlyOn φ (φ 0) (𝓝[>] 0) S := by
    refine Metric.tendstoLocallyUniformlyOn_iff.2 fun η hη ζ₀ hζ₀ => ?_
    let r : ℝ := ‖re2c x‖ + (‖ζ₀‖ + 1) * ‖re2c y‖ + ‖(cv x₀ : B → ℂ)‖ + 1
    obtain ⟨L, hL⟩ := hL r
    refine ⟨S ∩ Metric.ball ζ₀ 1, inter_mem_nhdsWithin S (Metric.ball_mem_nhds ζ₀ one_pos), ?_⟩
    have hN : 0 < (L : ℝ) * ‖(cv x₀ : B → ℂ)‖ + 1 := by positivity
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min 1 (η / ((L : ℝ) * ‖(cv x₀ : B → ℂ)‖ + 1)) := nhdsWithin_le_nhds (gt_mem_nhds (lt_min one_pos (div_pos hη hN)))
    filter_upwards [h1, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε) ζ hζ
    have hball : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ell x y x₀ ε ζ ∈ Metric.ball (0 : B → ℂ) r := fun ε h0 h1 => by
      rw [mem_ball_zero_iff]
      have a1 : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
        have := norm_sub_norm_le ζ ζ₀
        have h2 := (mem_ball_iff_norm.1 hζ.2).le
        linarith
      have a2 : ‖ell x y x₀ ε ζ‖ ≤ ‖re2c x‖ + ‖ζ‖ * ‖re2c y‖ + ε * ‖(cv x₀ : B → ℂ)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_smul_le _ _))) ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      have a3 := mul_le_mul_of_nonneg_right a1 (norm_nonneg (re2c y))
      have a4 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (cv x₀ : B → ℂ))
      show _ < ‖re2c x‖ + (‖ζ₀‖ + 1) * ‖re2c y‖ + ‖(cv x₀ : B → ℂ)‖ + 1
      linarith
    have hcl : closure (tube M) ∩ Metric.ball (0 : B → ℂ) r ⊆ closure (tube M ∩ Metric.closedBall 0 r) := fun q hq =>
      closure_mono (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall) (by
        have := Metric.isOpen_ball.inter_closure (t := tube M) ⟨hq.2, hq.1⟩
        rwa [Set.inter_comm] at this)
    have h2 := lip_cl hL (h.2.mono (closure_mono Set.inter_subset_left)) (hcl ⟨hT0 ζ hζ.1, hball 0 le_rfl zero_le_one⟩)
      (hcl ⟨subset_closure (hT ζ hζ.1 ε hε0), hball ε hε0.le (hε.le.trans (min_le_left _ _))⟩)
    have h3 : dist (ell x y x₀ 0 ζ) (ell x y x₀ ε ζ) = ε * ‖(cv x₀ : B → ℂ)‖ := by
      have : ell x y x₀ 0 ζ - ell x y x₀ ε ζ = -((ε : ℂ) • (cv x₀ : B → ℂ)) := by simp only [ell, Complex.ofReal_zero, zero_smul]; abel
      rw [dist_eq_norm, this, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    rw [h3] at h2
    refine lt_of_le_of_lt h2 ?_
    have h4 := (lt_div_iff₀ hN).1 (hε.trans_le (min_le_right _ _))
    nlinarith
  have hd : DifferentiableOn ℂ (φ 0) S := hlim.differentiableOn (by filter_upwards [self_mem_nhdsWithin] with ε hε using hφ ε hε) hSO
  have hfr : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), φ 0 ζ = 0 := by
    have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds) ?_
      exact eventually_nhdsWithin_of_forall fun t ht => by simpa using ht
    refine h1.frequently (Eventually.frequently ?_)
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ S := (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).eventually (hSO.mem_nhds h0S)
    filter_upwards [nhdsWithin_le_nhds h2] with t ht
    have h3 : ell x y x₀ 0 (t : ℂ) = re2c (x + t • y) := funext fun i => by simp [ell, re2c]
    show F (ell x y x₀ 0 (t : ℂ)) = 0
    rw [h3]
    have h4 : ∀ b, prR M b (x + t • y) = prR M b x + t * prR M b y := fun b => by rw [map_add, map_smul, smul_eq_mul]
    refine hr _ (fun i => ?_) (by rw [h4, hxj, hyj]; simp)
    rw [h4]
    by_cases hi : i = j
    · subst hi; rw [hxj, hyj]; simp
    · have := ht i hi
      rw [Complex.ofReal_re] at this; exact this.le
  have h5 := (hd.analyticOnNhd hSO).eqOn_zero_of_preconnected_of_frequently_eq_zero hSc.isPreconnected h0S hfr hIS
  have h6 : F (ell x y x₀ 0 Complex.I) = 0 := h5
  rwa [hzl] at h6

theorem wall_zero (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {F : (B → ℂ) → ℂ} (h : BVm cs χ m (tube M) F) {j : B} (hr : ∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → F (re2c x) = 0) :
    ∀ z ∈ closure (tube M), pr M (simpleRoot j) z = 0 → F z = 0 := by
  intro z hz hj
  have hz' := hz
  rw [closure_tube cs χ hM] at hz'
  let v : B →₀ ℝ := ∑ k ∈ Finset.univ.erase j, ω k
  have hv : ∀ i, bf (simpleRoot i) v = if i = j then 0 else 1 := fun i => by
    rw [map_sum]
    simp only [wt_val hω, Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hi : i = j <;> simp [hi]
  have h1 : ∀ t : ℝ, ∀ i, pr M (simpleRoot i) (z + (t : ℂ) • cv v) = pr M (simpleRoot i) z + ((t * if i = j then 0 else 1 : ℝ) : ℂ) := fun t i => by
    rw [map_add, map_smul, CLSOL.pr_cv, hv, smul_eq_mul]; push_cast; rfl
  have h2 : ∀ t : ℝ, 0 < t → F (z + (t : ℂ) • cv v) = 0 := fun t ht =>
    wall_open cs χ m hM h hr (by rw [h1, hj]; simp) fun i hi => by rw [h1, Complex.add_re, Complex.ofReal_re, ite_eq_right hi, mul_one]; linarith [hz' i]
  have h3 : ∀ t : ℝ, 0 < t → z + (t : ℂ) • cv v ∈ closure (tube M) := fun t ht => by
    rw [closure_tube cs χ hM]; intro i
    rw [h1, Complex.add_re, Complex.ofReal_re]
    have : 0 ≤ t * if i = j then (0 : ℝ) else 1 := by split_ifs <;> simp [ht.le]
    linarith [hz' i]
  have h4 : Tendsto (fun t : ℝ => z + (t : ℂ) • (cv v : B → ℂ)) (𝓝[>] 0) (𝓝[closure (tube M)] z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (eventually_nhdsWithin_of_forall h3)
    have : Continuous fun t : ℝ => z + (t : ℂ) • (cv v : B → ℂ) := continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    exact (this.tendsto' 0 z (by simp)).mono_left nhdsWithin_le_nhds
  have h5 : Tendsto (fun t : ℝ => F (z + (t : ℂ) • (cv v : B → ℂ))) (𝓝[>] 0) (𝓝 (F z)) := (h.2 z hz).tendsto.comp h4
  refine tendsto_nhds_unique h5 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht using (h2 t ht).symm

/-- a frame at each point of the tube -/
theorem frame_tube (hM : IsIrreducible M) {p : B → (B → ℂ) → ℂ} (hp : ∀ j, BVm cs χ m (tube M) (p j)) (he : ∀ F, BVm cs χ m (tube M) F → ∃ c : B → ℂ, ∀ z ∈ closure (tube M), F z = ∑ i, c i * p i z)
    {z : B → ℂ} (hz : z ∈ tube M) : (fderiv ℂ (fun y i => p i y) z).IsInvertible := by
  have hR := good_tube cs χ m hM
  have hd : ∀ i, DifferentiableAt ℂ (p i) z := fun i => ((hp i).1 z hz).1.differentiableAt
  have h1 : Function.Injective (fderiv ℂ (fun y i => p i y) z) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => funext fun k => ?_
    have h2 : ∀ i, fderiv ℂ (p i) z v = 0 := fun i => by
      rw [← fd_coord (G := fun y i => p i y) hd v i, hv]; rfl
    obtain ⟨f, hf, hf0⟩ := SOLM.exist_sol cs χ m hM hR.1 hR.2.1 hR.2.2.1 hz (ContinuousLinearMap.proj k)
    obtain ⟨F, hF, hFe⟩ := BVm.ex cs χ m hR hf
    obtain ⟨c, hc⟩ := he F hF
    have h3 : f =ᶠ[𝓝 z] fun y => ∑ i, c i * p i y := by
      filter_upwards [hR.1.mem_nhds hz] with y hy
      rw [← hFe hy, hc y (subset_closure hy)]
    have h4 : HasFDerivAt (fun y => ∑ i, c i * p i y) (∑ i, c i • fderiv ℂ (p i) z) z := HasFDerivAt.fun_sum fun i _ => (hd i).hasFDerivAt.const_mul (c i)
    have h5 := DFunLike.congr_fun hf0 v
    rw [h3.fderiv_eq, h4.fderiv, sum_apply] at h5
    refine h5.symm.trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [smul_apply, h2, smul_zero]
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℂ (fun y i => p i y) z).toLinearMap h1).toContinuousLinearEquiv
  exact ⟨e, ContinuousLinearMap.ext fun w => rfl⟩

/-- the edge basis: the boundary values on the closed chamber are the real solutions `p_j` of EDGE -/
theorem basis_ex (hm : 1 ≤ m) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) : ∃ p : B → (B → ℂ) → ℂ, (∀ j, BVm cs χ m (tube M) (p j)) ∧
    ∀ j, ∃ q : (B → ℝ) → ℝ, IsRSolm cs χ m q ∧ (∀ i, q (ω i) = if i = j then 1 else 0) ∧ ∀ x ∈ cCh M, p j (re2c x) = ((q x : ℝ) : ℂ) := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h1 : ∀ j, ∃ F, BVm cs χ m (tube M) F ∧ ∃ q : (B → ℝ) → ℝ, IsRSolm cs χ m q ∧ (∀ i, q (ω i) = if i = j then 1 else 0) ∧ ∀ x ∈ cCh M, F (re2c x) = ((q x : ℝ) : ℂ) := fun j => by
    obtain ⟨P, hP, ⟨q, hq, hq1, hq2⟩, -⟩ := three_complex cs hm hφ hM hω j
    obtain ⟨F, hF, hFe⟩ := BVm.ex cs χ m (good_tube cs χ m hM) hP
    refine ⟨F, hF, q, hq, hq1, ?_⟩
    have h2 : Set.EqOn (fun x => F (re2c x)) (fun x => ((q x : ℝ) : ℂ)) (oCh M) := fun x hx => by
      show F (re2c x) = _
      rw [hFe (re2c_tube.2 hx), hq2 x hx]
    exact h2.of_subset_closure (t := cCh M) (hF.2.comp (RC B).continuous.continuousOn fun x hx => re2c_cl cs χ hM hx) (Complex.continuous_ofReal.comp_continuousOn hq.cont)
      (fun x hx j => (hx j).le) (closure_oCh cs hφ hM hω χ).ge
  choose p hp hq using h1
  exact ⟨p, hp, hq⟩

end Wall

theorem unitProof_BOUNDM : UNIT_BOUNDM := by
  intro B W _ _ M _ _ cs hM χ m hm
  refine ⟨⟨bil_ex cs, fun U hU hN f w => ⟨to_flat cs χ m hU, fun h => of_flat cs χ m hM hU hN h.1 h.2⟩⟩, fun e P Q he hP hQ hc => good_Zn cs χ m hM he hP hQ hc,
    ⟨fun e he => good_Ue cs χ m hM he, good_tube cs χ m hM, good_Cj cs χ m hM, fun j s hs => good_Dj cs χ m hM j hs⟩,
    fun j s hs F₁ F₂ G h1 h2 hG e1 e2 z h0 hz => wall cs χ m hM j hs h1 h2 hG e1 e2 h0 hz,
    ⟨closure_tube cs χ hM, solEx cs hM χ m, fun F h => ⟨bv_re cs χ m hM h, bv_im cs χ m hM h⟩⟩, fun ω hω => ?_⟩
  obtain ⟨φ, hφ⟩ := ex_model cs
  obtain ⟨p, hp, hq⟩ := basis_ex cs χ m hm hM hω
  have hd : ∀ i j, p j (cv (ω i)) = if i = j then 1 else 0 := fun i j => by
    obtain ⟨q, -, h1, h2⟩ := hq j
    rw [cv_re2c, h2 _ (wt_cl hω i), h1]; split_ifs <;> simp
  have hx := fun F (hF : BVm cs χ m (tube M) F) => expand cs χ m hm hM hω hp hd hF
  have hw : ∀ j, ∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → p j (re2c x) = 0 := fun j x hx h0 => by
    obtain ⟨q, hq0, h1, h2⟩ := hq j
    rw [h2 x hx, (three_c cs hm hφ hM hω hq0 h1).1 x hx h0, Complex.ofReal_zero]
  refine ⟨p, hp, hd, hx, fun z hz => frame_tube cs χ m hM hp (fun F hF => ⟨_, hx F hF⟩) hz, fun j z hz => ?_, fun j x hx h0 => ?_, fun j => wall_zero cs χ m hM hω (hp j) (hw j), fun j F hF h0 z hz => ?_⟩
  · have h1 := hx _ (BVm.conj cs χ m hM (hp j)) z hz
    have h2 : ∀ i, (starRingEnd ℂ) (p j (CJ B (cv (ω i)))) = if i = j then 1 else 0 := fun i => by
      have : CJ B (cv (ω i)) = cv (ω i) := funext fun k => Complex.conj_ofReal _
      rw [this, hd]; split_ifs <;> simp
    simp only [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    rw [← h1, Complex.conj_conj]; rfl
  · obtain ⟨q, hq0, h1, h2⟩ := hq j
    rw [h2 x hx, Complex.ofReal_re]
    exact (three_c cs hm hφ hM hω hq0 h1).2.1 x hx h0
  · rw [hx F hF z hz, Finset.sum_eq_single j]
    · intro i _ hi
      rw [cv_re2c, h0 _ (wt_cl hω i) (by rw [prR_coe, wt_val hω, ite_eq_right (Ne.symm hi)]), zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h

end BOUNDM
