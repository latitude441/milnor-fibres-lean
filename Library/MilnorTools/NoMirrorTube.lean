/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SmulMemCl
public import Library.MilnorTools.TorusMapMemPiSphere

@[expose] public section

/-!
# Solutions on the tube over a chamber, and the solution for an edge

HAND PROOF. The system is `d_ξ d_η f = ∑ ((u, ξ)(u, η)/(u, z)) d_u f` (sum over the positive roots) with `d_z f = ((h+2)/2) f`. The tube is the set of the `z ∈ V_ℂ` with `Re (α_j, z) > 0` for all simple roots.
(1) The tube is open and convex, and it meets no mirror (`noMirror_tube`): a positive root is a combination of the simple roots with coefficients `≥ 0`, not all `0`, so its real part is positive on the tube. So a solution on the tube exists for each given gradient at a base point `x₀`, and it is determined by this gradient (`solEx`).
(2) `grad_uniq`: two real solutions on the chamber with the same gradient at one point are equal; the difference has the gradient `0` there, so it is zero on the open chamber, and by continuity on the closed chamber.
(3) `re_ext`: the real part of a complex solution on the open chamber extends to a real solution on the closed chamber. `zero_tube`: a complex solution that is `0` on the open chamber has the gradient `0` at `x₀`, so it is `0` on the tube.
(4) `three_complex`. By `two_e` there is a real solution `p` with `p(ω_i) = 1` for `i = j` and `0` for `i ≠ j`. Take the complex solution `P` with the gradient of `p` at `x₀`; by (2) and (3) its real part on the chamber is `p` and its imaginary part is `0`. Let `f` be a solution whose limits on the wall `(α_j, y) = 0` are `0`. By `three_c`, the real part of `f` is `r p` and the real part of `-i f` is `s p`, with
real numbers `r`, `s`. So `f - (r + i s) P` is `0` on the chamber, and by (3) it is `0` on the tube.
(5) `unitProof_EDGESOL` adds the existence and the uniqueness of the real solution with given values at the `ω_i` (`two_e`, `two_c`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.haveILetI false

set_option linter.deprecated false

open Topology Filter

namespace OBEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

attribute [local instance high] Finset.decidableDforallFinset

/-- The tube `C + iV` over the open chamber: `Re (α_j, z) > 0` for each simple root `α_j`. -/
def tube {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) : Set (B → ℂ) := {z | ∀ j, 0 < (pr M (simpleRoot j) z).re}

def UNIT_EDGESOL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
  SolEx cs χ ∧
  ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω →
  (∀ c : B → ℝ, ∃ p, IsRSol cs χ p ∧ (∀ i, p (ω i) = c i) ∧ ∀ q, IsRSol cs χ q → (∀ i, q (ω i) = c i) → ∀ x ∈ cCh M, q x = p x) ∧
  ∀ j : B, ∃ P : (B → ℂ) → ℂ, (∀ z ∈ tube M, IsSol cs χ P z) ∧
    (∃ p, IsRSol cs χ p ∧ (∀ i, p (ω i) = if i = j then 1 else 0) ∧ ∀ x ∈ oCh M, P (re2c x) = ((p x : ℝ) : ℂ)) ∧
    ∀ f : (B → ℂ) → ℂ, (∀ z ∈ tube M, IsSol cs χ f z) → (∀ y ∈ cCh M, prR M (simpleRoot j) y = 0 → Tendsto (fun x => f (re2c x)) (𝓝[oCh M] y) (𝓝 0)) →
      ∃ c : ℂ, ∀ z ∈ tube M, f z = c * P z

end OBEDGE

namespace OBEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open scoped RealInnerProductSpace

attribute [local instance high] Finset.decidableDforallFinset

/-- a flat pair with `w z = 0` at one point of the open chamber is `0` on the closed chamber -/
theorem Abs.Flat.zero_grad {E J ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J] [Fintype ι] {a o : J → E} {b : ι → E} {T μ κ : ℝ} {p : E → ℝ} {w : E → E}
    (F : Abs.Fr a o b T) (H : Abs.Flat a b μ κ p w) (hμ : 0 ≤ μ) (hκ : κ ≠ 0) {z : E} (hz : z ∈ Abs.Ch a) (h0 : w z = 0) : ∀ x ∈ Abs.Cl a, p x = 0 := fun x hx => by
  have h3 : ∀ x ∈ Abs.Ch a, p x = 0 := fun x hx => by
    have h4 := H.euler x hx
    rw [H.zero F hμ hz h0 hx, inner_zero_left] at h4
    exact (mul_eq_zero.1 h4.symm).resolve_left hκ
  have h4 : Set.EqOn p (fun _ => 0) (closure (Abs.Ch a)) :=
    Set.EqOn.of_subset_closure (s := Abs.Ch a) (fun x hx => h3 x hx) (by rw [F.closure_Ch]; exact H.cont) continuousOn_const subset_closure le_rfl
  exact h4 (by rw [F.closure_Ch]; exact hx)

section Tube

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

theorem re2c_tube {x : B → ℝ} : re2c x ∈ tube M ↔ x ∈ oCh M := forall_congr' fun j => by rw [pr_re2c, Complex.ofReal_re]

theorem isOpen_tube : IsOpen (tube M) := by
  have : tube M = ⋂ j, {z | 0 < (pr M (simpleRoot j) z).re} := by ext; simp [tube]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_re.comp (pr M (simpleRoot j)).continuous)

theorem convex_tube : Convex ℝ (tube M) := by
  intro x hx y hy s t hs ht hst j
  have h1 : (pr M (simpleRoot j) (s • x + t • y)).re = s * (pr M (simpleRoot j) x).re + t * (pr M (simpleRoot j) y).re := by
    rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul]; simp
  rw [h1]
  rcases hs.eq_or_lt with h | h
  · subst h; rw [zero_add] at hst; subst hst; simpa using hy j
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hx j)) (mul_nonneg ht (hy j).le)

theorem noMirror_tube : CLSOL.NoMirror cs (tube M) := fun z hz u hu h0 => by
  have h1 : pr M u.1 z = ∑ j, ((u.1 j : ℝ) : ℂ) * pr M (simpleRoot j) z := by
    simp only [CLFOLDOPP.pr_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [F73.RootApi.form_eq_sum]; push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, u.1 j * (pr M (simpleRoot j) z).re = 0 := by
    have h3 := congrArg Complex.re h1
    rw [h0, Complex.zero_re, Complex.re_sum] at h3
    rw [h3]
    exact Finset.sum_congr rfl fun j _ => (Complex.re_ofReal_mul _ _).symm
  have h4 : ∀ j, u.1 j = 0 := fun j => by
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hu j) (hz j).le).1 h2 j (Finset.mem_univ j)
    exact (mul_eq_zero.1 h5).resolve_right (hz j).ne'
  have h6 := PL_one cs ⟨u, hu⟩
  have h7 : u.1 = 0 := Finsupp.ext h4
  rw [h7, map_zero] at h6
  exact zero_ne_one h6

variable {φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B} (hφ : ∀ x y, inner ℝ (φ x) (φ y) = F16.CoxeterMatrix.geometricForm M x y) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hφ hM hω

theorem ex_point (χ : Bicolouring cs) : ∃ x₀, x₀ ∈ oCh M :=
  ⟨(Psi φ).symm (Abs.ctr fun j => φ (ω j)), (mem_oCh' hφ).2 (frame cs hφ hM χ hω).ctr_mem⟩

/-- two real solutions with the same gradient at one point of the open chamber are equal -/
theorem grad_uniq {p q : (B → ℝ) → ℝ} (H : IsRSol cs χ p) (H' : IsRSol cs χ q) {x₀ : B → ℝ} (hx₀ : x₀ ∈ oCh M) (h : ∀ η, fderiv ℝ p x₀ η = fderiv ℝ q x₀ η) :
    ∀ x ∈ cCh M, p x = q x := fun x hx => by
  have h1 := ((H.flat cs hφ).comb (H'.flat cs hφ) 1 (-1))
  have h2 := h1.zero_grad (frame cs hφ hM χ hω) zero_le_one (kpos cs hφ hM hω).ne' ((mem_oCh hφ).1 hx₀) (by
    simp only [gr, ContinuousLinearEquiv.symm_apply_apply, h]; module) (Psi φ x) ((mem_cCh hφ).1 hx)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h2
  linarith

theorem closure_oCh (χ : Bicolouring cs) : closure (oCh M) = cCh M := by
  have h1 : oCh M = (Psi φ).toHomeomorph ⁻¹' Abs.Ch (fun j => φ (simpleRoot j)) := Set.ext fun x => mem_oCh hφ
  have h2 : cCh M = (Psi φ).toHomeomorph ⁻¹' Abs.Cl (fun j => φ (simpleRoot j)) := Set.ext fun x => mem_cCh hφ
  rw [h1, h2, ← (frame cs hφ hM χ hω).closure_Ch, Homeomorph.preimage_closure]

/-- the real part of a solution on the tube, with its boundary values -/
theorem re_ext {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ tube M, IsSol cs χ f z) :
    ∃ p, IsRSol cs χ p ∧ (∀ x ∈ oCh M, p x = (f (re2c x)).re) ∧ ∀ x ∈ oCh M, ∀ η, fderiv ℝ p x η = (fderiv ℂ f (re2c x) (re2c η)).re := by
  obtain ⟨g1, g2⟩ := bridge cs (χ := χ) (f := f) fun x hx => hf _ (re2c_tube.2 hx)
  obtain ⟨p, hp, hp2⟩ := g1.ext cs hφ hM hω
  refine ⟨p, hp, hp2, fun x hx η => ?_⟩
  have e1 : p =ᶠ[𝓝 x] fun x => (f (re2c x)).re := by filter_upwards [(isOpen_oCh hφ).mem_nhds hx] with y hy using hp2 y hy
  rw [e1.fderiv_eq, g2 x hx]

/-- a solution on the tube that is 0 on the open chamber is 0 -/
theorem zero_tube {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ tube M, IsSol cs χ f z) (h0 : ∀ x ∈ oCh M, f (re2c x) = 0) : ∀ z ∈ tube M, f z = 0 := by
  obtain ⟨x₀, hx₀⟩ := ex_point cs hφ hM hω χ
  have h1 : ∀ c : ℂ, ∀ η : B → ℝ, (c * fderiv ℂ f (re2c x₀) (re2c η)).re = 0 := fun c η => by
    have hc : ∀ z ∈ tube M, IsSol cs χ (fun z => c * f z + 0 * f z) z := fun z hz => (CLSOL.isSol_lin cs χ (hf z hz) (hf z hz) c 0).1
    obtain ⟨p, hp, hp1, hp2⟩ := re_ext cs hφ hM hω hc
    have h2 := hp2 x₀ hx₀ η
    rw [(CLSOL.isSol_lin cs χ (hf _ (re2c_tube.2 hx₀)) (hf _ (re2c_tube.2 hx₀)) c 0).2] at h2
    have e1 : p =ᶠ[𝓝 x₀] fun _ => 0 := by filter_upwards [(isOpen_oCh hφ).mem_nhds hx₀] with y hy; rw [hp1 y hy, h0 y hy]; simp
    rw [e1.fderiv_eq, fderiv_const_apply] at h2
    simpa using h2.symm
  have h3 : ∀ η : B → ℝ, fderiv ℂ f (re2c x₀) (re2c η) = 0 := fun η => by
    refine Complex.ext (by simpa using h1 1 η) ?_
    have := h1 (-Complex.I) η
    simpa using this
  have h4 : fderiv ℂ f (re2c x₀) = 0 := by
    ext z
    have h5 : z = re2c (fun i => (z i).re) + Complex.I • re2c (fun i => (z i).im) := funext fun i => by
      simp only [re2c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [mul_comm]; exact (Complex.re_add_im _).symm
    rw [h5, map_add, map_smul, h3, h3]; simp
  exact CLSOL.sol_uniq cs χ convex_tube (noMirror_tube cs) (re2c_tube.2 hx₀) hf (fun z _ => CLSOL.isSol_zero cs χ z) (by rw [h4]; simp)

omit hφ hω in
theorem solEx (χ : Bicolouring cs) : SolEx cs χ := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  obtain ⟨ω, k, p, hω, -⟩ := CLHALF.ex_forget cs χ hM
  obtain ⟨x₀, hx₀⟩ := ex_point cs hφ hM hω χ
  exact ⟨x₀, hx₀, fun l => CLSOL.exist_sol cs χ hM isOpen_tube convex_tube (noMirror_tube cs) (re2c_tube.2 hx₀) l⟩

theorem three_complex (χ : Bicolouring cs) (j : B) : ∃ P : (B → ℂ) → ℂ, (∀ z ∈ tube M, IsSol cs χ P z) ∧
    (∃ p, IsRSol cs χ p ∧ (∀ i, p (ω i) = if i = j then 1 else 0) ∧ ∀ x ∈ oCh M, P (re2c x) = ((p x : ℝ) : ℂ)) ∧
    ∀ f : (B → ℂ) → ℂ, (∀ z ∈ tube M, IsSol cs χ f z) → (∀ y ∈ cCh M, prR M (simpleRoot j) y = 0 → Tendsto (fun x => f (re2c x)) (𝓝[oCh M] y) (𝓝 0)) →
      ∃ c : ℂ, ∀ z ∈ tube M, f z = c * P z := by
  obtain ⟨x₀, hx₀⟩ := ex_point cs hφ hM hω χ
  obtain ⟨p, hp, hpω⟩ := two_e cs hφ hM hω (solEx cs hM χ) fun i => if i = j then 1 else 0
  let l : (B → ℂ) →L[ℂ] ℂ := ∑ i, ((fderiv ℝ p x₀ (Pi.single i 1) : ℝ) : ℂ) • ContinuousLinearMap.proj i
  have hl : ∀ η : B → ℝ, l (re2c η) = ((fderiv ℝ p x₀ η : ℝ) : ℂ) := fun η => by
    have h1 : η = ∑ i, η i • (Pi.single i 1 : B → ℝ) := by funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h1, map_sum]
    simp only [l, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, re2c, smul_eq_mul, map_smul]
    push_cast
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨P, hP, hP0⟩ := CLSOL.exist_sol cs χ hM isOpen_tube convex_tube (noMirror_tube cs) (re2c_tube.2 hx₀) l
  have hlin : ∀ (f : (B → ℂ) → ℂ), (∀ z ∈ tube M, IsSol cs χ f z) → ∀ z ∈ tube M, IsSol cs χ (fun z => -Complex.I * f z + 0 * f z) z := fun f hf z hz => (CLSOL.isSol_lin cs χ (hf z hz) (hf z hz) (-Complex.I) 0).1
  have hPr : ∀ x ∈ oCh M, P (re2c x) = ((p x : ℝ) : ℂ) := fun x hx => by
    obtain ⟨p1, h1, h2, h3⟩ := re_ext cs hφ hM hω hP
    obtain ⟨p2, k1, k2, k3⟩ := re_ext cs hφ hM hω (hlin P hP)
    have e1 := grad_uniq cs hφ hM hω h1 hp hx₀ (fun η => by rw [h3 x₀ hx₀, hP0, hl, Complex.ofReal_re]) x fun j => (hx j).le
    have e2 := grad_uniq cs hφ hM hω k1 (IsRSol.zero cs) hx₀ (fun η => by
      rw [k3 x₀ hx₀, (CLSOL.isSol_lin cs χ (hP _ (re2c_tube.2 hx₀)) (hP _ (re2c_tube.2 hx₀)) (-Complex.I) 0).2, hP0, fderiv_const_apply]
      simp [hl]) x fun j => (hx j).le
    rw [h2 x hx] at e1
    rw [k2 x hx] at e2
    refine Complex.ext (by rw [e1, Complex.ofReal_re]) ?_
    rw [Complex.ofReal_im]
    simpa using e2
  refine ⟨P, hP, ⟨p, hp, hpω, hPr⟩, fun f hf hb => ?_⟩
  have key : ∀ g : (B → ℂ) → ℂ, (∀ z ∈ tube M, IsSol cs χ g z) → (∀ y ∈ cCh M, prR M (simpleRoot j) y = 0 → Tendsto (fun x => g (re2c x)) (𝓝[oCh M] y) (𝓝 0)) →
      ∃ r : ℝ, ∀ x ∈ oCh M, (g (re2c x)).re = r * p x := fun g hg hgb => by
    obtain ⟨q, h1, h2, -⟩ := re_ext cs hφ hM hω hg
    refine ⟨q (ω j), fun x hx => ?_⟩
    rw [← h2 x hx]
    refine (three_c cs hφ hM hω hp hpω).2.2 q h1 (fun y hy h0 => ?_) x fun j => (hx j).le
    haveI : (𝓝[oCh M] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_oCh cs hφ hM hω χ]; exact hy)
    have e1 : Tendsto q (𝓝[oCh M] y) (𝓝 (q y)) := ((h1.cont y hy).mono fun x hx j => (hx j).le).tendsto
    have e2 : Tendsto (fun x => (g (re2c x)).re) (𝓝[oCh M] y) (𝓝 0) := (Complex.continuous_re.tendsto 0).comp (hgb y hy h0)
    refine tendsto_nhds_unique e1 (e2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx using (h2 x hx).symm
  obtain ⟨r, hr⟩ := key f hf hb
  obtain ⟨s, hs⟩ := key _ (hlin f hf) fun y hy h0 => by
    have := (hb y hy h0).const_mul (-Complex.I)
    rw [mul_zero] at this
    exact this.congr fun x => by ring
  refine ⟨(r : ℂ) + (s : ℂ) * Complex.I, fun z hz => ?_⟩
  have h1 := zero_tube cs hφ hM hω (f := fun z => 1 * f z + -((r : ℂ) + (s : ℂ) * Complex.I) * P z) (fun z hz => (CLSOL.isSol_lin cs χ (hf z hz) (hP z hz) 1 _).1) (fun x hx => by
    have a1 := hr x hx
    have a2 := hs x hx
    have a3 : (f (re2c x)).im = s * p x := by rw [← a2]; simp
    rw [hPr x hx]
    refine Complex.ext ?_ ?_
    · simp [a1]
    · simp [a3]) z hz
  linear_combination h1

end Tube

theorem unitProof_EDGESOL : UNIT_EDGESOL := by
  intro B W _ _ M _ _ cs hM χ
  obtain ⟨φ, hφ⟩ := ex_model cs
  refine ⟨solEx cs hM χ, fun ω hω => ⟨fun c => ?_, fun j => three_complex cs hφ hM hω χ j⟩⟩
  obtain ⟨p, hp, hc⟩ := two_e cs hφ hM hω (solEx cs hM χ) c
  exact ⟨p, hp, hc, fun q hq hqc => two_c cs hφ hM hω hq hp fun i => by rw [hqc, hc]⟩

end OBEDGE
