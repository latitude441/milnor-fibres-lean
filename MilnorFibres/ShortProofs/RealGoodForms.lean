/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.Existence
import MilnorFibres.ShortProofs.RealHypersurface

/-!
# Section 11, item 9: the good forms with real coefficients are the complement of a real hypersurface

PRINTED TEXT (Section 11, item 9): "the good forms with real coefficients are the complement of a real hypersurface in a vector space".

HAND PROOF. Let `S` be the real vector space of the `W`-invariant forms of degree `D = mh+2` with real coefficients. It is a subspace of the space of the forms of degree `D`, so it has a finite dimension. Take a finite basis `b` of `S`. A member `Σ c_k b_k` is good if and only if `0` is its only critical point in `V_ℂ`. By Theorem 5.1 there is a good member. So `RealHypersurface.hypersurface` gives one real polynomial `R ≠ 0` in the coordinates `c` such that the member is good if and only if `R(c) ≠ 0`.

FIDELITY. For each finite irreducible `W` and each `m ≥ 1`. `S` is the space of the real polynomials that are homogeneous of degree `D` and whose complexification is `W`-invariant; it is given with a basis `b` over `Fin N`, and `b.repr P` are the coordinates of `P`. "Real hypersurface" is read as the zero set of one real polynomial `R` that is not `0`. That the zero set has the real dimension `N - 1` is not said in the paper and not stated here. No cited theorem.

Reader verdicts:
- `good_forms_hypersurface`: SAME, Section 11, item (9): Good if and only if R is not 0, with one nonzero real polynomial R on the space of the real invariant forms of degree D; "real hypersurface" is read as the zero set of R.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.RealGoodForms
open F1 F16 CLFOLDOPP
open MvPolynomial
open MilnorFibres.RealHypersurface
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the real vector space of the invariant forms of degree `D` with real coefficients -/
def InvForms (cs : CoxeterSystem M W) (D : ℕ) : Submodule ℝ (MvPolynomial B ℝ) where
  carrier := {P | P.IsHomogeneous D ∧ ∀ (w : W) (z : B → ℂ), aeval (LINEZ.gC cs w z) P = aeval z P}
  add_mem' := fun ⟨h1, h2⟩ ⟨k1, k2⟩ => ⟨h1.add k1, fun w z => by rw [map_add, map_add, h2, k2]⟩
  zero_mem' := ⟨isHomogeneous_zero _ _ _, fun w z => by rw [map_zero, map_zero]⟩
  smul_mem' := fun c P ⟨h1, h2⟩ => ⟨(homogeneousSubmodule B ℝ D).smul_mem c h1, fun w z => by rw [map_smul, map_smul, h2]⟩

theorem eval_map' (P : MvPolynomial B ℝ) (z : B → ℂ) : eval z (map (algebraMap ℝ ℂ) P) = aeval z P := by
  rw [eval_map, aeval_def]

theorem good_iff (cs : CoxeterSystem M W) {D : ℕ} {P : MvPolynomial B ℝ} (hP : P ∈ InvForms cs D) :
    MILROT.IsGood cs D (map (algebraMap ℝ ℂ) P) ↔ OnlyZero P := by
  constructor
  · intro h x hx
    exact h.crit x fun i => by rw [pderiv_map, eval_map']; exact hx i
  · intro h
    exact ⟨hP.1.map _, fun w z => by rw [eval_map', eval_map', hP.2], fun x hx => h x fun i => by rw [← eval_map', ← pderiv_map]; exact hx i⟩

theorem inv_fin (cs : CoxeterSystem M W) (D : ℕ) : Module.Finite ℝ (InvForms cs D) := by
  have h1 : InvForms cs D ≤ restrictTotalDegree B ℝ D := fun P hP => (mem_restrictTotalDegree _ _ _).2 hP.1.totalDegree_le
  exact Module.Finite.of_injective (Submodule.inclusion h1) (Submodule.inclusion_injective h1)

/-- **Section 11, item 9.** In the real vector space of the invariant forms of degree `D = mh+2` the good forms are the complement of the zero set of one polynomial `R ≠ 0`. -/
theorem good_forms_hypersurface (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (N : ℕ) (b : Module.Basis (Fin N) ℝ (InvForms cs (m * χ.order + 2))) (R : MvPolynomial (Fin N) ℝ), R ≠ 0 ∧
      ∀ P : InvForms cs (m * χ.order + 2), MILROT.IsGood cs (m * χ.order + 2) (map (algebraMap ℝ ℂ) (P : MvPolynomial B ℝ)) ↔ eval (fun k => b.repr P k) R ≠ 0 := by
  classical
  haveI := inv_fin cs (m * χ.order + 2)
  let b := Module.finBasis ℝ (InvForms cs (m * χ.order + 2))
  have hl : ∀ P : InvForms cs (m * χ.order + 2), lin (fun k => (b k : MvPolynomial B ℝ)) (fun k => b.repr P k) = P := fun P => by
    have e : ((∑ i, b.repr P i • b i : InvForms cs (m * χ.order + 2)) : MvPolynomial B ℝ) = P := congrArg Subtype.val (b.sum_repr P)
    rw [← e, Submodule.coe_sum]
    unfold lin
    exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul, smul_eq_C_mul]
  obtain ⟨Q, hQ⟩ := Existence.exists_good cs hM χ m hm
  have hQm : Q ∈ InvForms cs (m * χ.order + 2) := by
    refine ⟨?_, fun w z => by rw [← eval_map', ← eval_map']; exact hQ.inv w z⟩
    exact fun d hd => hQ.hom (by rw [coeff_map]; exact (map_ne_zero _).2 hd)
  obtain ⟨R, h1, h2⟩ := hypersurface (b := fun k => (b k : MvPolynomial B ℝ)) (D := m * χ.order + 2) (by omega) (fun k => (b k).2.1)
    ⟨fun k => b.repr ⟨Q, hQm⟩ k, by rw [hl ⟨Q, hQm⟩]; exact (good_iff cs hQm).1 hQ⟩
  exact ⟨_, b, R, h1, fun P => by rw [good_iff cs P.2, ← h2, hl]⟩
end MilnorFibres.RealGoodForms
end
#print axioms MilnorFibres.RealGoodForms.good_forms_hypersurface
