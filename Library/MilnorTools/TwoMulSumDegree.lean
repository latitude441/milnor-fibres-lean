/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.CharacteristicEqSignedFixedSpaces
public import Mathlib
public import Library.MilnorTools.CharacteristicEqSignedFixedSpaces
public import Library.ParkingComplex.Step26.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Basic invariants have degree at least two

HAND PROOF. (1) An element `w ∈ W` acts on polynomials by a linear substitution of the variables (`lsub`), and an invariant polynomial does not change (`lsub_inv`). (2) Let `p` be an invariant form of degree one. It is linear, and it takes the same value at `α_b` and at `s_b α_b = -α_b`. So `p(α_b) = 0` for each simple root, and `p = 0`.
A member of a set of basic invariants is not 0 and not constant, so its degree is at least two (`two_le_degree`). (3) The spaces of the forms of a given degree are finite dimensional; the file sets up the space of the forms of degree `a` and the shift to degree `a - e`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

section PartREG

open MvPolynomial

namespace T11

section Reg

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- the matrix of `w` on `V` in the basis of the simple roots -/
noncomputable def rmat (w : W) : Matrix B B ℝ := fun i j => HXPRINTBR.sg cs w (F16.simpleRoot j) i

theorem sg_apply (w : W) (x : B →₀ ℝ) (i : B) : HXPRINTBR.sg cs w x i = ∑ j, rmat cs w i j * x j := by
  have h : x = ∑ j, x j • F16.simpleRoot j := by
    ext k
    rw [Finsupp.finsetSum_apply]
    simp [F16.simpleRoot, Finsupp.single_apply]
  conv_lhs => rw [h]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, rmat]

/-- the linear substitution `x ↦ w x` -/
noncomputable def lsub (w : W) (i : B) : MvPolynomial B ℝ := ∑ j, C (rmat cs w i j) * X j

theorem eval_lsub (w : W) (x : B →₀ ℝ) (p : MvPolynomial B ℝ) :
    eval (fun i => x i) (aeval (lsub cs w) p) = eval (fun i => HXPRINTBR.sg cs w x i) p := by
  have h : (eval (fun i => x i)).comp (aeval (lsub cs w)).toRingHom = eval (fun i => HXPRINTBR.sg cs w x i) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [lsub, sg_apply]
  exact RingHom.congr_fun h p

theorem lsub_inv {p : MvPolynomial B ℝ} (hp : PaperII.IsInvariant cs p) (w : W) : aeval (lsub cs w) p = p := by
  apply MvPolynomial.funext
  intro x
  let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm x
  have hv : (fun i => v i) = x := Finsupp.equivFunOnFinite.apply_symm_apply x
  rw [← hv, eval_lsub]
  exact hp w v

omit [DecidableEq B] in
theorem aeval_smul_hom {A : Type*} [CommRing A] [Algebra ℝ A] {p : MvPolynomial B ℝ} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : A) (z : B → A) : aeval (fun i => c * z i) p = c ^ d * aeval z p := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∑ i, m i = d := by
    have h2 := hp (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h2
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

end Reg

end T11

end PartREG

section PartCNT

open Polynomial

namespace T11

section Cnt

open private fixed_space_sum_of_molien shiftedMolien reflectionEigenvalues_count_one basicInvariant_degree_pos ShiftedMolienIdentity reflectionEigenvalues from Library.MilnorTools.CharacteristicEqSignedFixedSpaces

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem degree_pos (f : PaperII.BasicInvariants cs) (i) : 0 < f.degree i := basicInvariant_degree_pos cs f i

end Cnt

end T11

end PartCNT

section PartEXA

open MvPolynomial

namespace T11

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B}

section Inv

open private gradientSubstitution from Library.MilnorTools.CharacteristicEqSignedFixedSpaces

variable (cs : CoxeterSystem M W) [Fintype W] (f : PaperII.BasicInvariants cs)

theorem gen_inv (k) : PaperII.IsInvariant cs (f.generators k) :=
  (f.generates _).mp (Algebra.subset_adjoin ⟨k, rfl⟩)

end Inv

end T11

end PartEXA

section PartEX2

open MvPolynomial Module

namespace T11

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) [Fintype W] (f : PaperII.BasicInvariants cs)

theorem gen_hom (k) : (f.generators k).IsHomogeneous (f.degree k) := f.homogeneous k

/-- there is no invariant linear form -/
theorem two_le_degree (k) : 2 ≤ f.degree k := by
  by_contra hlt
  have h1 : f.degree k = 1 := by have := degree_pos cs f k; omega
  have hh := gen_hom cs f k
  rw [h1] at hh
  have h0 : ∀ b, eval (fun i => F16.simpleRoot b i) (f.generators k) = 0 := by
    intro b
    have h2 := gen_inv cs f k (cs.simple b) (F16.simpleRoot b)
    have h3 : (F16.CoxeterSystem.geometricRepresentation cs (cs.simple b)) (F16.simpleRoot b) = -F16.simpleRoot b :=
      F16.Glue.geometricRepresentation_simple_simpleRoot cs b
    have h4 := aeval_smul_hom hh (-1 : ℝ) (fun i => F16.simpleRoot b i)
    have h5 : (fun i => (F16.CoxeterSystem.geometricRepresentation cs (cs.simple b)) (F16.simpleRoot b) i) =
        fun i => (-1 : ℝ) * F16.simpleRoot b i := by
      funext i; rw [h3]; simp
    rw [h5] at h2
    simp only [← MvPolynomial.coe_aeval_eq_eval] at h2 ⊢
    change aeval _ _ = aeval _ _ at h2
    change aeval _ _ = _
    rw [h4] at h2
    linarith
  have h6 : f.generators k = 0 := by
    have h7 := hh.sum_X_mul_pderiv
    rw [one_smul] at h7
    rw [← h7]
    refine Finset.sum_eq_zero fun b _ => ?_
    have h8 : (pderiv b (f.generators k)).IsHomogeneous 0 := hh.pderiv
    have h9 := homogeneousComponent_eq_self h8
    rw [homogeneousComponent_zero] at h9
    have h10 := h0 b
    rw [← h7, map_sum, Finset.sum_eq_single b] at h10
    · rw [map_mul, eval_X, F16.Glue.simpleRoot_apply_self, one_mul, ← h9, eval_C] at h10
      rw [← h9, h10, map_zero, mul_zero]
    · intro i _ hi
      rw [map_mul, eval_X]
      simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hi]
    · simp
  have h9 := congrArg totalDegree h6
  rw [totalDegree_zero] at h9
  have : f.degree k = 0 := h9
  omega

end T11

end PartEX2

section PartHIL

open MvPolynomial Module

namespace T11

variable {B : Type} [Fintype B] [DecidableEq B]

/-- forms of degree `a` -/
noncomputable abbrev HS (B : Type) (a : ℕ) : Submodule ℝ (MvPolynomial B ℝ) := homogeneousSubmodule B ℝ a

/-- forms of degree `a - e`, and `0` if `a < e` -/
noncomputable def sh (B : Type) (a e : ℕ) : Submodule ℝ (MvPolynomial B ℝ) := if e ≤ a then HS B (a - e) else ⊥

open private finitePiece finrank_weighted_monomials weightedMonomialSeries from Library.MilnorTools.CharacteristicEqSignedFixedSpaces

instance hsFin (a : ℕ) : FiniteDimensional ℝ (HS B a) := finitePiece B a

instance shFin (a e : ℕ) : FiniteDimensional ℝ (sh B a e) := by
  by_cases h : e ≤ a
  · have h1 : sh B a e = HS B (a - e) := if_pos h
    rw [h1]; infer_instance
  · have h1 : sh B a e = ⊥ := if_neg h
    rw [h1]; infer_instance

variable {W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Fintype W] (f : PaperII.BasicInvariants cs)

end T11

end PartHIL
