/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.DihedralWords
public import Library.MilnorBase.RootSystem.TitsLemma
public import Library.MilnorBase.RootSystem.Faithful
public import Library.ParkingComplex.Step8.Inv
public import Library.MilnorBase.RootSystem.PositiveDefinite
public import Library.MilnorBase.RootSystem.Chambers
public import Library.ParkingComplex.Step8.PF
public import Library.ParkingComplex.Step8.BR

@[expose] public section

/-!
# Root systems of Coxeter groups: the main facts without hypotheses

HAND PROOF. Each theorem of this file is a theorem of another file of the library, with its hypotheses supplied here. (1) A reduced word in two letters is alternating, and an alternating word of length `k` is reduced if and only if `k ≤ M_ij` or `M_ij = ∞`: `DihedralWords.lean`. (2) These two facts are the hypothesis of the key lemma in `TitsLemma.lean`. So each root
is `≥ 0` or `≤ 0`, and `σ(w) α_i` has the sign of `ℓ(w s_i) - ℓ(w)`. (3) With (2), the file `Faithful.lean` gives that the geometric representation is injective, that positive roots and reflections correspond one to one, and what the longest element does to the simple roots. The number of the positive roots that `w` carries to negative ones is `ℓ(w)`. (4) For a finite group the
form is positive definite: `PositiveDefinite.lean`. So no `M_ij` is infinite, the Coxeter graph has no circuit, and it has a proper colouring with two colours. (5) With (2), (3) and (4), the file `Chambers.lean` gives the facts on the closed chamber, the stabilizers and the fundamental weights. (6) The theorem of Perron and Frobenius for a symmetric matrix with entries `≥ 0` and a connected graph is quoted
from its own file.

FIDELITY. This is a support file and it states no printed result. All facts are standard, and none of them is a hypothesis: no theorem is cited.
-/

namespace F8

open F1

attribute [local instance high] Finset.decidableDforallFinset

section DIH

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem reducedWord_eq_alternatingWord (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j)
    {ω : List B} (hω : cs.IsReduced ω) (hW : cs.wordProd ω ∈ parabolic cs {i, j}) :
    ω = CoxeterSystem.alternatingWord i j ω.length ∨
      ω = CoxeterSystem.alternatingWord j i ω.length := by
  exact Dih.reducedWord_eq_alternatingWord' cs hij hω hW

theorem isReduced_alternatingWord_iff (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (k : ℕ) :
    cs.IsReduced (CoxeterSystem.alternatingWord i j k) ↔ (M i j = 0 ∨ k ≤ M i j) := by
  exact Dih.isReduced_alternatingWord_iff' cs hij k

end DIH

section ROOT

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ IsNonpos β) ∧ ¬ (IsNonneg β ∧ IsNonpos β) := by
  exact (Tits.titsFacts' cs
    ⟨fun _ _ hij _ hω hW => reducedWord_eq_alternatingWord cs hij hω hW,
      fun _ _ hij k => isReduced_alternatingWord_iff cs hij k⟩).2.2

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs := by
  exact Tits.neg_mem_roots_iff' cs β

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  exact (Tits.titsFacts' cs
    ⟨fun _ _ hij _ hω hW => reducedWord_eq_alternatingWord cs hij hω hW,
      fun _ _ hij k => isReduced_alternatingWord_iff cs hij k⟩).1 w i h

theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  exact (Tits.titsFacts' cs
    ⟨fun _ _ hij _ hω hW => reducedWord_eq_alternatingWord cs hij hω hW,
      fun _ _ hij k => isReduced_alternatingWord_iff cs hij k⟩).2.1 w i h

theorem geometricRepresentation_injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) := by
  exact Roots.geometricRepresentation_injective' cs
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩

theorem inversionRoots_finite_ncard (cs : CoxeterSystem M W) (w : W) :
    (inversionRoots cs w).Finite ∧ (inversionRoots cs w).ncard = cs.length w := by
  exact Inv.inversionRoots_finite_ncard' cs
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩ w

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ := by
  exact Roots.conj_eq_of_root_eq' cs
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩ h

theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  exact Roots.geometricRepresentation_conj_apply' cs w i v

theorem rootReflection_bijective (cs : CoxeterSystem M W) :
    (∀ β ∈ positiveRoots cs, ∃! t : W, IsRootReflection cs β t) ∧
      ∀ t : W, cs.IsReflection t → ∃! β : B →₀ ℝ, β ∈ positiveRoots cs ∧ IsRootReflection cs β t := by
  exact Roots.rootReflection_bijective' cs
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩

theorem longest_roots [Finite W] (cs : CoxeterSystem M W) (w₀ : W) (hw₀ : IsLongest cs Set.univ w₀) :
    (fun β => CoxeterSystem.geometricRepresentation cs w₀ β) '' positiveRoots cs = negativeRoots cs ∧
      ∀ i : B, ∃ j : B, CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot i) = -simpleRoot j := by
  exact Roots.longest_roots' cs
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩ w₀ hw₀

end ROOT

section PDFOR

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v := by
  exact PD.geometricForm_pos' cs v hv

theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 := by
  exact PD.coxeterMatrix_ne_zero' (fun v hv => geometricForm_pos cs v hv) i j

theorem coxeterGraph_isAcyclic [Finite W] (cs : CoxeterSystem M W) :
    (coxeterGraph M).IsAcyclic := by
  exact PD.coxeterGraph_isAcyclic' (fun v hv => geometricForm_pos cs v hv)

theorem exists_bipartition [Finite W] (cs : CoxeterSystem M W) :
    ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2 := by
  exact PD.exists_bipartition' (fun v hv => geometricForm_pos cs v hv)

end PDFOR

section CH

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem exists_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    ∃ w : W, CoxeterSystem.geometricRepresentation cs w x ∈ closedChamber M := by
  exact CH.exists_mem_closedChamber' cs (fun v hv => geometricForm_pos cs v hv)
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩ x

theorem eq_of_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : x ∈ closedChamber M)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ closedChamber M) :
    CoxeterSystem.geometricRepresentation cs w x = x := by
  exact CH.eq_of_mem_closedChamber' cs
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩ hx hwx

theorem fix_iff_mem_parabolic [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ}
    (hx : x ∈ closedChamber M) (w : W) :
    CoxeterSystem.geometricRepresentation cs w x = x ↔ w ∈ parabolic cs (wallIndices M x) := by
  exact CH.fix_iff_mem_parabolic' cs
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩ hx w

theorem eq_one_of_mem_openChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : x ∈ openChamber M)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ openChamber M) : w = 1 := by
  exact CH.eq_one_of_mem_openChamber' cs
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩ hx hwx

theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω := by
  exact CH.exists_isFundamentalWeights' cs (fun v hv => geometricForm_pos cs v hv)

theorem fixer_fundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (T : Set B) (w : W) :
    (∀ t ∈ T, CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔ w ∈ parabolic cs Tᶜ := by
  exact CH.fixer_fundamentalWeights' cs (fun v hv => geometricForm_pos cs v hv)
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩ hω T w

theorem longest_openChamber [Finite W] (cs : CoxeterSystem M W) (w₀ : W)
    (hw₀ : IsLongest cs Set.univ w₀) :
    (fun x => CoxeterSystem.geometricRepresentation cs w₀ x) '' openChamber M =
      {y | -y ∈ openChamber M} := by
  exact CH.longest_openChamber' cs (fun u hu => (longest_roots cs u hu).2) w₀ hw₀

end CH

section PF

theorem perronFrobenius_symm {n : Type*} [Fintype n] [Nonempty n] (N : Matrix n n ℝ)
    (hsymm : N.IsSymm) (hnn : ∀ i j, 0 ≤ N i j) (hirr : (supportGraph N).Connected) :
    ∃ (μ : ℝ) (v : n → ℝ), (∀ i, 0 < v i) ∧ N.mulVec v = μ • v ∧
      (∀ (lam : ℝ) (u : n → ℝ), u ≠ 0 → N.mulVec u = lam • u → |lam| ≤ μ) ∧
      ∀ u : n → ℝ, N.mulVec u = μ • u → ∃ c : ℝ, u = c • v := by
  exact PF.perronFrobenius_symm' N hsymm hnn hirr

end PF

end F8
