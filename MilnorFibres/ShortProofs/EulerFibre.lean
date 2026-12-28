/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.RankTwoForm

/-!
# Example 1.3: the Euler characteristic `-48`, from the ranks of the homology

PRINTED WORDS (Example 1.3): "The complex and the fibre have the Euler characteristic `-48` and are homotopy equivalent
to a wedge of `49` circles."

`euler_48` states the first half, for both spaces. The second half is `RankTwoForm.form_and_types`.

READER VERDICTS

* `euler_48`: WEAKER than the printed sentence: the Euler characteristic is complete for both spaces, and it holds for
  each form of degree 8 with an isolated critical point. Missing: "are homotopy equivalent to a wedge of 49 circles",
  which `RankTwoForm.form_and_types` states for both spaces.
* `homology_of_wedge`: a general lemma on a space that is homotopy equivalent to a wedge of `N` circles. It is no printed
  claim.
* `exists_form`: it states only that a form of degree 8 with `0` as its only critical point exists. It is no printed claim.

The Lean statements and their definitions were read alone, without the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.RankTwoEuler

open CategoryTheory AlgebraicTopology Module
open MvPolynomial (eval)
open MilnorFibres.RankTwoForm
open scoped ContinuousMap

/-- `H_n(X; ℤ)`, the integral singular homology -/
abbrev Hn (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- the Euler characteristic of a space: the alternating sum of the ranks of its integral singular homology -/
def eulerChar (X : Type) [TopologicalSpace X] : ℤ := ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (finrank ℤ (Hn n X) : ℤ)

/-- **The homology of a space that is homotopy equivalent to a wedge of `N` circles.**

This is a general lemma for the proof of `euler_48`; the paper does not print it.

HAND PROOF. Reduced homology is a homotopy invariant, and the reduced homology of a wedge of `N` circles is `ℤ^N` in
degree 1 and `0` in the other degrees. The space is not empty, so `H_n` is the reduced group for `n ≥ 1` and has one
more summand `ℤ` for `n = 0`. So the ranks are `1, N, 0, 0, ...`, and the alternating sum is `1 - N`.

FIDELITY. `eulerChar` is the alternating sum (a finite sum: the groups vanish from degree 2) of the ranks over `ℤ` of
the singular homology. The statement also gives that each `H_n` is finitely generated, so no rank is a default value. -/
theorem homology_of_wedge (X : Type) [TopologicalSpace X] (N : ℕ) (h : Nonempty (X ≃ₕ N3REC.Wdg N 1)) :
    (∀ n, Module.Finite ℤ (Hn n X)) ∧ finrank ℤ (Hn 0 X) = 1 ∧ finrank ℤ (Hn 1 X) = N ∧
      (∀ n, 2 ≤ n → Subsingleton (Hn n X)) ∧ eulerChar X = 1 - (N : ℤ) := by
  obtain ⟨e⟩ := h
  have : Nonempty X := ⟨e.invFun (Classical.arbitrary (TopCat.sphereWedge.{0} (fun _ : Fin N => 1)))⟩
  let i : ∀ n, (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) n).obj (TopCat.of X) ≅
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) n).obj (TopCat.sphereWedge.{0} (fun _ : Fin N => 1)) :=
    fun n => e.reducedSingularHomologyIso (ModuleCat.of ℤ ℤ) n
  have fr : ∀ n, Module.Finite ℤ ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) n).obj (TopCat.of X)) :=
    fun n => Module.Finite.equiv (i n).toLinearEquiv.symm
  have fin : ∀ n, Module.Finite ℤ (Hn n X) := fun n =>
    ModuleCat.finite_singularHomology_of_finite_reducedSingularHomology (ModuleCat.of ℤ ℤ) n
  have rk : ∀ n, finrank ℤ (Hn n X) = (if n = 1 then N else 0) + if n = 0 then 1 else 0 := fun n => by
    rw [ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add, (i n).toLinearEquiv.finrank_eq,
      TopCat.finrank_reducedSingularHomology_sphereWedge, Module.finrank_self]
    congr 1
    by_cases h1 : n = 1
    · subst h1; simp
    · simp [h1, Ne.symm h1]
  have zero : ∀ n, 2 ≤ n → Subsingleton (Hn n X) := fun n hn => by
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    have hz := TopCat.isZero_reducedSingularHomology_sphereWedge_of_forall_ne (K := ℤ) (dim := fun _ : Fin N => 1)
      (q := q + 1) (fun _ => by omega)
    have : Subsingleton ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (q + 1)).obj (TopCat.of X)) :=
      ModuleCat.isZero_iff_subsingleton.1 (hz.of_iso (i (q + 1)))
    exact ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) q).app (TopCat.of X)).toLinearEquiv.symm.toEquiv.subsingleton
  have r0 : finrank ℤ (Hn 0 X) = 1 := by rw [rk]; simp
  have r1 : finrank ℤ (Hn 1 X) = N := by rw [rk]; simp
  refine ⟨fin, r0, r1, zero, ?_⟩
  unfold eulerChar
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, r0, r1]; push_cast; ring
  · intro n hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    refine hn ?_
    change (-1 : ℤ) ^ n * (finrank ℤ (Hn n X) : ℤ) = 0
    rw [rk, ite_eq_right (by omega), ite_eq_right (by omega)]; simp

/-- **Example 1.3**, the Euler characteristic of the Milnor fibre and of the complex, from the ranks of the homology.

PRINTED WORDS (Example 1.3): "The complex and the fibre have the Euler characteristic `-48`".

HAND PROOF. A good form `P` has degree 8 and the only critical point `0`; its fibre `{P = 1}` is homotopy equivalent to
a wedge of 49 circles, and so is the complex of type `A_2` with `m = 2` (`RankTwoForm.form_and_types`). By
`homology_of_wedge` the ranks of the homology are `1, 49, 0, ...`, so the Euler characteristic is `1 - 49 = -48`.

FIDELITY STATEMENT. The fibre is that of each form `P` of degree 8 in two variables whose only critical point is `0`;
by `RankTwoForm.form_and_types` these are the products of 8 pairwise nonproportional linear forms. The invariance of the
printed good form under `S_3` is not a hypothesis, so the statement holds for more forms than the printed one. The
variables are numbered by `Fin 2`, so `V_ℂ` is `ℂ²`. The complex is the geometric realization of the complex of each
Coxeter system of type `A_2` (two generators, `m_ab = 3`) with each two-colouring, for `m = 2`. The Euler characteristic
is the alternating sum of the ranks of the integral singular homology (`eulerChar`). For the fibre the ranks `1, 49, 0`
are stated too. NOT in this statement: the rest of the printed sentence, that both spaces are homotopy equivalent to a
wedge of 49 circles; it is in `RankTwoForm.form_and_types`. The genus and the punctures are not in this statement. No
published theorem is assumed. -/
theorem euler_48 :
    (∀ P : MvPolynomial (Fin 2) ℂ, P.IsHomogeneous 8 → (∀ x : V2, fderiv ℂ (fun z : V2 => eval z P) x = 0 ↔ x = 0) →
      (∀ n, Module.Finite ℤ (Hn n {z : V2 // eval z P = 1})) ∧ finrank ℤ (Hn 0 {z : V2 // eval z P = 1}) = 1 ∧
        finrank ℤ (Hn 1 {z : V2 // eval z P = 1}) = 49 ∧ (∀ n, 2 ≤ n → Subsingleton (Hn n {z : V2 // eval z P = 1})) ∧
        eulerChar {z : V2 // eval z P = 1} = -48) ∧
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (a b : B), (∀ i, i = a ∨ i = b) → M a b = 3 →
      eulerChar (HXP3T95HT.R (MILROT.Kx χ 2)) = -48 := by
  refine ⟨fun P h1 h2 => ?_, fun B W _ _ M _ _ cs χ a b hB h3 => ?_⟩
  · have hw := (form_and_types.2.1 P h1 h2).2.2.2.2.2
    obtain ⟨f, r0, r1, z, e⟩ := homology_of_wedge _ 49 hw
    exact ⟨f, r0, r1, z, by rw [e]; norm_num⟩
  · have hw := (form_and_types.2.2 B W M cs χ a b hB h3).2
    rw [(homology_of_wedge _ 49 hw).2.2.2.2]; norm_num

/-- There is a form to which `euler_48` applies, so its first part is not empty.

This is no printed claim; it shows that `euler_48` is not empty.

HAND PROOF. The forms `z_1 + i z_2`, `i = 0, ..., 7`, are pairwise nonproportional (the determinant is `j - i`).

FIDELITY. The `S_3`-invariance of the printed good form is not asked here. -/
theorem exists_form : ∃ P : MvPolynomial (Fin 2) ℂ, P.IsHomogeneous 8 ∧ ∀ x : V2, fderiv ℂ (fun z : V2 => eval z P) x = 0 ↔ x = 0 := by
  refine ⟨∏ i : Fin 8, lin ![1, (i.1 : ℂ)], (form_and_types.1 _).2 ⟨fun i => ![1, (i.1 : ℂ)], fun i j hij => ?_, rfl⟩⟩
  have : (j.1 : ℂ) ≠ (i.1 : ℂ) := fun h => hij (Fin.ext (Nat.cast_injective h).symm)
  simpa [det, sub_eq_zero] using this

end MilnorFibres.RankTwoEuler
end
#print axioms MilnorFibres.RankTwoEuler.homology_of_wedge
#print axioms MilnorFibres.RankTwoEuler.euler_48
#print axioms MilnorFibres.RankTwoEuler.exists_form
