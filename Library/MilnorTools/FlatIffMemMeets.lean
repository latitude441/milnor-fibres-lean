/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.CardWXNeZero

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Zaslavsky's count of the regions of a central arrangement

HAND PROOF. `(U, H, S)` is the arrangement in a real space `U` of the hyperplanes `ker H_i`, `i ∈
S`; the forms that are `0` on `U` do not count. The theorem `HKZC.unitProof_ZASLP` proves
`HKZC.ZASL`: the number of the regions is `(-1)^(dim U) χ(-1)`, with `χ(t) = ∑_X μ(U, X) t^(dim X)`
over the flats `X`.

(1) `chiA_eq_whitneySum` (Whitney): `χ(t) = ∑_T (-1)^|T| t^(dim U_T)` over the sets `T` of forms,
where `U_T` is the common kernel in `U`. Let `c(X)` be the sum of `(-1)^|T|` over the `T` with `U_T
= X`. For a flat `Y` the sum of `c(X)` over the flats `X ⊇ Y` is the alternating sum over all sets
of forms that are `0` on `Y`; it is `1` if `Y = U` and `0` else. The Möbius function has the same
sums. At a flat `Y` of largest dimension where the two differ, the sums would differ also; so `μ(U,
X) = c(X)`. (2) The alternating sum satisfies `w(s ∪ {e}, U) = w(s, U) - w(s, U ∩ ker H_e)`
(`whitneySum_insert`).

(3) `count_insert`: if `H_e` is not `0` on `U`, then the number of the regions of `s ∪ {e}` in `U`
is that of `s` in `U` plus that of `s` in `U ∩ ker H_e`. A region of `s` meets one side or both
sides of the new hyperplane. It meets both if and only if it meets the hyperplane: a segment between
points of the two sides stays in the region and crosses the hyperplane (`region_crosses`), and from
a point on the hyperplane a small step goes to each side (`perturb_toSide`). (4)
`count_eq_whitneySum`: induction on `s` with (2) and (3); the factor `(-1)^(dim U)` changes the
sign, because the dimension falls by `1` (`rank_cut`).

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. The result is a published theorem (Zaslavsky 1975) in the form for a finite family of
linear forms in a subspace; repeated forms are allowed. `KUNG` is only a definition here (the
statement of Kung's identity); it is not proved in this file.
-/

namespace HKZC

variable {E ι : Type} [AddCommGroup E] [Module ℝ E]

/-- The flats of the arrangement `(U, H, S)`: `U ⊓` the kernels of a finite subfamily of the forms `H i`, `i ∈ S`. -/
def IsFlatA (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E) (S : Set ι) (X : Submodule ℝ E) : Prop :=
  ∃ T : Finset ι, (∀ i ∈ T, i ∈ S) ∧ X = U ⊓ ⨅ i ∈ T, LinearMap.ker (H i)

/-- `μ` is a Möbius function of the lattice of flats of `(U, H, S)`: `μ(X, X) = 1`, and `∑_{Y ⊆ Z ⊆ X} μ(X, Z) = 0` for flats
`Y ⊊ X`. -/
def IsMobA (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E) (S : Set ι) (μ : Submodule ℝ E → Submodule ℝ E → ℤ) : Prop :=
  (∀ X, IsFlatA U H S X → μ X X = 1) ∧
  ∀ X Y, IsFlatA U H S X → IsFlatA U H S Y → Y ≤ X → Y ≠ X →
    ∑ᶠ (Z : Submodule ℝ E) (_ : IsFlatA U H S Z ∧ Y ≤ Z ∧ Z ≤ X), μ X Z = 0

/-- `χ(K, t) = ∑_{X ∈ L_K} μ(V, X) t^(dim X)` for `K = (U, H, S)` (`V = U`). -/
noncomputable def chiA (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E) (S : Set ι) (μ : Submodule ℝ E → Submodule ℝ E → ℤ)
    (t : ℤ) : ℤ :=
  ∑ᶠ (X : Submodule ℝ E) (_ : IsFlatA U H S X), μ U X * t ^ Module.finrank ℝ X

/-- The indices whose form vanishes on `Y` (the hyperplanes containing `Y`: `K_Y = (U, H, S ∩ loc H Y)`). -/
def loc (H : ι → Module.Dual ℝ E) (Y : Submodule ℝ E) : Set ι := {i | Y ≤ LinearMap.ker (H i)}

/-- The form `H i` cuts `(U, H, S)`: `i ∈ S` and `H i` does not vanish on `U`. -/
def CutsA (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E) (S : Set ι) (i : ι) : Prop :=
  i ∈ S ∧ ¬ U ≤ LinearMap.ker (H i)

open Classical in
/-- The regions of `(U, H, S)`, each given by its sign vector at a point of `U` on none of the hyperplanes. -/
def regionsA (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E) (S : Set ι) : Set (ι → SignType) :=
  {σ | ∃ u ∈ U, (∀ i, CutsA U H S i → H i u ≠ 0) ∧ ∀ i, σ i = if CutsA U H S i then SignType.sign (H i u) else 0}

/-- `r(K)`: the number of regions. -/
noncomputable def rA (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E) (S : Set ι) : ℕ := (regionsA U H S).ncard

end HKZC

namespace HKZC

/-- (K) Kung's identity, in the source form ([DJV2025, (33)]; named, cited hypothesis): for every real central arrangement
`K = (U, H, S)`, every Möbius function of its flats and all integers `s, t`: `χ(K, st) = ∑_{Y ∈ L_K} χ(K_Y, s) χ(K^Y, t)`. -/
def KUNG : Prop :=
  ∀ (E ι : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype ι] (U : Submodule ℝ E)
    (H : ι → Module.Dual ℝ E) (S : Set ι) (μ : Submodule ℝ E → Submodule ℝ E → ℤ), IsMobA U H S μ → ∀ s t : ℤ,
      chiA U H S μ (s * t) =
        ∑ᶠ (Y : Submodule ℝ E) (_ : IsFlatA U H S Y), chiA U H (S ∩ loc H Y) μ s * chiA Y H S μ t

/-- (Z) Zaslavsky's region count, in the source form ([DJV2025, p. 30]; Zaslavsky 1975; named, cited hypothesis):
`r(K) = (-1)^(dim V) χ(K, -1)`. -/
def ZASL : Prop :=
  ∀ (E ι : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype ι] (U : Submodule ℝ E)
    (H : ι → Module.Dual ℝ E) (S : Set ι) (μ : Submodule ℝ E → Submodule ℝ E → ℤ), IsMobA U H S μ →
      (rA U H S : ℤ) = (-1) ^ Module.finrank ℝ U * chiA U H S μ (-1)

def UNIT_HKZC : Prop := KUNG → ZASL → P1FLM.HKZ

end HKZC

namespace HXZASLPAux

open HKZC

open scoped BigOperators Classical Topology

variable {E ι : Type} [AddCommGroup E] [Module ℝ E]

private def kernelMeet (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E)
    (s : Finset ι) : Submodule ℝ E :=
  U ⊓ ⨅ i ∈ s, LinearMap.ker (H i)

private theorem le_kernelMeet_iff {U Y : Submodule ℝ E} {H : ι → Module.Dual ℝ E}
    {s : Finset ι} :
    Y ≤ kernelMeet U H s ↔ Y ≤ U ∧ ∀ i ∈ s, Y ≤ LinearMap.ker (H i) := by
  simp only [kernelMeet, le_inf_iff, le_iInf_iff]

private theorem kernelMeet_empty (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E) :
    kernelMeet U H ∅ = U := by
  apply le_antisymm
  · exact inf_le_left
  · exact le_kernelMeet_iff.mpr ⟨le_rfl, by simp⟩

private theorem kernelMeet_insert (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E)
    (e : ι) (s : Finset ι) :
    kernelMeet U H (insert e s) = kernelMeet (U ⊓ LinearMap.ker (H e)) H s := by
  have h (Y : Submodule ℝ E) :
      Y ≤ kernelMeet U H (insert e s) ↔
        Y ≤ kernelMeet (U ⊓ LinearMap.ker (H e)) H s := by
    simp only [le_kernelMeet_iff, Finset.forall_mem_insert, le_inf_iff]
    tauto
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

private noncomputable def cuttingIndices [Fintype ι] (U : Submodule ℝ E)
    (H : ι → Module.Dual ℝ E) (S : Set ι) : Finset ι :=
  Finset.univ.filter (CutsA U H S)

private theorem mem_cuttingIndices [Fintype ι] {U : Submodule ℝ E}
    {H : ι → Module.Dual ℝ E} {S : Set ι} {i : ι} :
    i ∈ cuttingIndices U H S ↔ CutsA U H S i := by
  simp [cuttingIndices]

private theorem flat_iff_mem_meets [Fintype ι] (U : Submodule ℝ E)
    (H : ι → Module.Dual ℝ E) (S : Set ι) (X : Submodule ℝ E) :
    IsFlatA U H S X ↔ X ∈ (cuttingIndices U H S).powerset.image (kernelMeet U H) := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    let T' := T.filter (CutsA U H S)
    have hle (Y : Submodule ℝ E) : Y ≤ kernelMeet U H T' ↔ Y ≤ kernelMeet U H T := by
      rw [le_kernelMeet_iff, le_kernelMeet_iff]
      constructor
      · rintro ⟨hy, h⟩
        refine ⟨hy, fun i hi => ?_⟩
        by_cases hk : U ≤ LinearMap.ker (H i)
        · exact hy.trans hk
        · exact h i (Finset.mem_filter.mpr ⟨hi, hT i hi, hk⟩)
      · rintro ⟨hy, h⟩
        exact ⟨hy, fun i hi => h i (Finset.mem_filter.mp hi).1⟩
    refine Finset.mem_image.mpr ⟨T', Finset.mem_powerset.mpr ?_, ?_⟩
    · exact fun i hi => mem_cuttingIndices.mpr (Finset.mem_filter.mp hi).2
    · exact le_antisymm ((hle _).mp le_rfl) ((hle _).mpr le_rfl)
  · intro hX
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hX
    exact ⟨T, fun i hi => (mem_cuttingIndices.mp (Finset.mem_powerset.mp hT hi)).1, rfl⟩

private theorem finsum_eq_finset {A : Type} (s : Finset A) (P : A → Prop)
    (h : ∀ x, P x ↔ x ∈ s) (f : A → ℤ) :
    (∑ᶠ (x : A) (_ : P x), f x) = ∑ x ∈ s, f x := by
  have hp : P = fun x => x ∈ s := funext fun x => propext (h x)
  rw [hp, finsum_mem_finset_eq_sum]

private theorem signed_sum_insert (s : Finset ι) {e : ι} (he : e ∉ s)
    (f : Finset ι → ℤ) :
    (∑ T ∈ (insert e s).powerset, (-1 : ℤ) ^ T.card * f T) =
      (∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * f T) -
        ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * f (insert e T) := by
  rw [Finset.sum_powerset_insert he, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  have heT : e ∉ T := fun hi => he (Finset.mem_powerset.mp hT hi)
  rw [Finset.card_insert_of_notMem heT, pow_succ]
  ring

private theorem alternating_powerset (s : Finset ι) :
    (∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card) = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he _ =>
    simpa using signed_sum_insert s he (fun _ => 1)

private noncomputable def whitneySum (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E)
    (s : Finset ι) (t : ℤ) : ℤ :=
  ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * t ^ Module.finrank ℝ (kernelMeet U H T)

private theorem whitneySum_insert (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E)
    (s : Finset ι) {e : ι} (he : e ∉ s) (t : ℤ) :
    whitneySum U H (insert e s) t =
      whitneySum U H s t - whitneySum (U ⊓ LinearMap.ker (H e)) H s t := by
  unfold whitneySum
  rw [signed_sum_insert s he (fun T => t ^ Module.finrank ℝ (kernelMeet U H T))]
  refine congrArg (fun n : ℤ => (∑ T ∈ s.powerset,
    (-1 : ℤ) ^ T.card * t ^ Module.finrank ℝ (kernelMeet U H T)) - n) ?_
  apply Finset.sum_congr rfl
  intro T _
  exact congrArg (fun X : Submodule ℝ E => (-1 : ℤ) ^ T.card * t ^ Module.finrank ℝ X)
    (kernelMeet_insert U H e T)

private theorem chiA_eq_whitneySum [Fintype ι] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E) (S : Set ι)
    (μ : Submodule ℝ E → Submodule ℝ E → ℤ) (hμ : IsMobA U H S μ) (t : ℤ) :
    chiA U H S μ t = whitneySum U H (cuttingIndices U H S) t := by
  let s := cuttingIndices U H S
  let f := kernelMeet U H
  let F := s.powerset.image f
  let w (T : Finset ι) : ℤ := (-1 : ℤ) ^ T.card
  let c (X : Submodule ℝ E) : ℤ := ∑ T ∈ s.powerset.filter (fun T => f T = X), w T
  have hF (X : Submodule ℝ E) : IsFlatA U H S X ↔ X ∈ F := flat_iff_mem_meets U H S X
  have hle (X) (hX : X ∈ F) : X ≤ U := by
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hX
    exact inf_le_left
  have hU : U ∈ F :=
    Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), kernelMeet_empty U H⟩
  have hμsum (Y) (hY : Y ∈ F) :
      (∑ X ∈ F.filter (fun X => Y ≤ X), μ U X) = if Y = U then 1 else 0 := by
    by_cases h : Y = U
    · subst Y
      have hfilter : F.filter (fun X => U ≤ X) = {U} := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun hx => le_antisymm (hle X hx.1) hx.2
        · rintro rfl
          exact ⟨hU, le_rfl⟩
      rw [hfilter, Finset.sum_singleton, ite_eq_left rfl]
      exact hμ.1 U ((hF U).mpr hU)
    · rw [ite_eq_right h]
      have hs (X) :
          (IsFlatA U H S X ∧ Y ≤ X ∧ X ≤ U) ↔ X ∈ F.filter (fun X => Y ≤ X) := by
        rw [Finset.mem_filter, hF]
        exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, hle X hx.1⟩⟩
      rw [← finsum_eq_finset _ _ hs]
      exact hμ.2 U Y ((hF U).mpr hU) ((hF Y).mpr hY) (hle Y hY) h
  have hcsum (Y) (hY : Y ∈ F) :
      (∑ X ∈ F.filter (fun X => Y ≤ X), c X) = if Y = U then 1 else 0 := by
    let C := s.filter (fun i => Y ≤ LinearMap.ker (H i))
    have hfilter :
        s.powerset.filter (fun T => f T ∈ F.filter (fun X => Y ≤ X)) = C.powerset := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hTs, _, hYf⟩
        have hker := (le_kernelMeet_iff.mp hYf).2
        exact fun i hi => Finset.mem_filter.mpr ⟨hTs hi, hker i hi⟩
      · intro hTC
        have hTs : T ⊆ s := fun i hi => (Finset.mem_filter.mp (hTC hi)).1
        refine ⟨hTs, Finset.mem_image_of_mem f (Finset.mem_powerset.mpr hTs), ?_⟩
        exact le_kernelMeet_iff.mpr ⟨hle Y hY, fun i hi => (Finset.mem_filter.mp (hTC hi)).2⟩
    have hC : C = ∅ ↔ Y = U := by
      constructor
      · intro h
        obtain ⟨T, hT, hTY⟩ := Finset.mem_image.mp hY
        have hTe : T = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          have hYf : Y ≤ kernelMeet U H T := hTY.ge
          have him : i ∈ C := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mp hT hi, (le_kernelMeet_iff.mp hYf).2 i hi⟩
          simp [h] at him
        simpa [hTe, f, kernelMeet_empty] using hTY.symm
      · rintro rfl
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hi' := Finset.mem_filter.mp hi
        exact (mem_cuttingIndices.mp hi'.1).2 hi'.2
    calc
      _ = ∑ T ∈ s.powerset.filter (fun T => f T ∈ F.filter (fun X => Y ≤ X)), w T :=
        Finset.sum_fiberwise_eq_sum_filter _ _ _ _
      _ = _ := by rw [hfilter]; simpa only [w, hC] using alternating_powerset C
  have hcoeff (X) (hX : X ∈ F) : μ U X = c X := by
    by_contra hn
    let bad := F.filter (fun Y => μ U Y ≠ c Y)
    have hx : X ∈ bad := Finset.mem_filter.mpr ⟨hX, hn⟩
    obtain ⟨Y, hY, hmax⟩ := Finset.exists_max_image bad (fun Z => Module.finrank ℝ Z) ⟨X, hx⟩
    have hy := Finset.mem_filter.mp hY
    have hg := (hμsum Y hy.1).trans (hcsum Y hy.1).symm
    have hone : (∑ Z ∈ F.filter (fun Z => Y ≤ Z), (μ U Z - c Z)) = μ U Y - c Y := by
      apply Finset.sum_eq_single_of_mem Y (Finset.mem_filter.mpr ⟨hy.1, le_rfl⟩)
      intro Z hZ hne
      rw [sub_eq_zero]
      by_contra hnZ
      have hz := Finset.mem_filter.mp hZ
      have hp := hmax Z (Finset.mem_filter.mpr ⟨hz.1, hnZ⟩)
      exact (not_le_of_gt (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne hz.2 hne.symm))) hp
    apply hy.2
    exact sub_eq_zero.mp (by rw [← hone, Finset.sum_sub_distrib, hg, sub_self])
  unfold chiA whitneySum
  rw [finsum_eq_finset F _ hF]
  calc
    _ = ∑ X ∈ F, ∑ T ∈ s.powerset.filter (fun T => f T = X),
        w T * t ^ Module.finrank ℝ X := by
      apply Finset.sum_congr rfl
      intro X hX
      rw [hcoeff X hX]
      exact Finset.sum_mul ..
    _ = ∑ X ∈ F, ∑ T ∈ s.powerset.filter (fun T => f T = X),
        w T * t ^ Module.finrank ℝ (f T) := by
      apply Finset.sum_congr rfl
      intro X _
      apply Finset.sum_congr rfl
      intro T hT
      rw [(Finset.mem_filter.mp hT).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun T hT => Finset.mem_image_of_mem f hT) _

open Filter

/-- The sign cell specified at every index of the finite family. -/
private def hasSigns (H : ι → Module.Dual ℝ E) (s : Finset ι) (x : E)
    (σ : ι → SignType) : Prop :=
  (∀ i ∈ s, H i x ≠ 0) ∧ ∀ i, σ i = if i ∈ s then SignType.sign (H i x) else 0

private def indexedRegions (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E)
    (s : Finset ι) : Set (ι → SignType) :=
  {σ | ∃ x ∈ U, hasSigns H s x σ}

private theorem indexedRegions_cuttingIndices [Fintype ι] (U : Submodule ℝ E)
    (H : ι → Module.Dual ℝ E) (S : Set ι) :
    indexedRegions U H (cuttingIndices U H S) = regionsA U H S := by
  ext σ
  simp only [indexedRegions, Set.mem_ofPred_eq, hasSigns, regionsA, mem_cuttingIndices]

private theorem hasSigns_insert {H : ι → Module.Dual ℝ E} {s : Finset ι}
    {e : ι} (he : e ∉ s) {x : E} {σ : ι → SignType} :
    hasSigns H (insert e s) x σ ↔
      H e x ≠ 0 ∧ σ e = SignType.sign (H e x) ∧ hasSigns H s x (Function.update σ e 0) := by
  constructor
  · intro h
    refine ⟨h.1 e (Finset.mem_insert_self _ _), ?_, ?_⟩
    · simpa using h.2 e
    · refine ⟨fun i hi => h.1 i (Finset.mem_insert_of_mem hi), fun i => ?_⟩
      by_cases hi : i = e
      · subst i
        simp [he]
      · simpa [Function.update_of_ne hi, Finset.mem_insert, hi] using h.2 i
  · rintro ⟨hx, hσe, h⟩
    refine ⟨?_, fun i => ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hx
      · exact h.1 i hi
    · by_cases hi : i = e
      · subst i
        simpa using hσe
      · simpa [Function.update_of_ne hi, Finset.mem_insert, hi] using h.2 i

private def regionsOnSide (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E)
    (s : Finset ι) (e : ι) (c : SignType) : Set (ι → SignType) :=
  {σ | ∃ x ∈ U, SignType.sign (H e x) = c ∧ hasSigns H s x σ}

/-- Forgetting the inserted coordinate gives a bijection on regions on each side. -/
private theorem count_onSide {U : Submodule ℝ E} {H : ι → Module.Dual ℝ E}
    {s : Finset ι} {e : ι} (he : e ∉ s) {c : SignType} (hc : c ≠ 0) :
    ({σ ∈ indexedRegions U H (insert e s) | σ e = c} : Set (ι → SignType)).ncard =
      (regionsOnSide U H s e c).ncard := by
  refine Set.ncard_congr (fun σ _ => Function.update σ e 0) ?_ ?_ ?_
  · rintro σ ⟨⟨x, hx, hcell⟩, hσ⟩
    obtain ⟨_, hv, hz⟩ := (hasSigns_insert he).mp hcell
    exact ⟨x, hx, hv.symm.trans hσ, hz⟩
  · intro σ τ hσ hτ heq
    funext i
    by_cases hi : i = e
    · subst i
      exact hσ.2.trans hτ.2.symm
    · simpa only [Function.update_of_ne hi] using congrFun heq i
  · rintro σ ⟨x, hx, hxs, hcell⟩
    have hz : σ e = 0 := by simpa [he] using hcell.2 e
    have hup : Function.update (Function.update σ e c) e 0 = σ := by
      funext i
      by_cases hi : i = e
      · subst i
        simpa using hz.symm
      · simp [Function.update_of_ne hi]
    refine ⟨Function.update σ e c, ⟨⟨x, hx, (hasSigns_insert he).mpr
      ⟨?_, ?_, ?_⟩⟩, by simp⟩, hup⟩
    · exact sign_ne_zero.mp (by rwa [hxs])
    · simpa only [Function.update_self] using hxs.symm
    · rwa [hup]

/-- Along a line through a point of a sign cell, sufficiently small steps preserve the signs. -/
private theorem perturb_signs {H : ι → Module.Dual ℝ E} {s : Finset ι}
    {x : E} {σ : ι → SignType} (hcell : hasSigns H s x σ) (z : E) :
    ∃ t : ℝ, 0 < t ∧ hasSigns H s (x + t • z) σ := by
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ s, 0 < H i x * (H i x + t * H i z) := by
    apply (Filter.eventually_all_finset s).2
    intro i hi
    have hcont : Continuous (fun t : ℝ => H i x * (H i x + t * H i z)) := by fun_prop
    exact continuousAt_const.eventually_lt hcont.continuousAt
      (by simpa using mul_self_pos.mpr (hcell.1 i hi))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, ht, hgood⟩ := (hpos.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hv (i) (hi : i ∈ s) :
      H i (x + t • z) ≠ 0 ∧ SignType.sign (H i (x + t • z)) = SignType.sign (H i x) := by
    have hp : 0 < H i x * H i (x + t • z) := by
      simpa only [map_add, map_smul, smul_eq_mul] using hgood i hi
    rcases mul_pos_iff.mp hp with hp | hp
    · exact ⟨hp.2.ne', (sign_pos hp.2).trans (sign_pos hp.1).symm⟩
    · exact ⟨hp.2.ne, (sign_neg hp.2).trans (sign_neg hp.1).symm⟩
  refine ⟨t, ht, fun i hi => (hv i hi).1, fun i => ?_⟩
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, (hv i hi).2]
    simpa [hi] using hcell.2 i
  · simpa [hi] using hcell.2 i

private theorem perturb_toSide {U : Submodule ℝ E} {H : ι → Module.Dual ℝ E}
    {s : Finset ι} {e : ι} {x z : E} {σ : ι → SignType} {c : SignType}
    (hx : x ∈ U) (hz : z ∈ U) (he : H e x = 0)
    (hc : SignType.sign (H e z) = c) (hcell : hasSigns H s x σ) :
    σ ∈ regionsOnSide U H s e c := by
  obtain ⟨t, ht, hcell'⟩ := perturb_signs hcell z
  refine ⟨x + t • z, U.add_mem hx (U.smul_mem t hz), ?_, hcell'⟩
  simp only [map_add, map_smul, smul_eq_mul, he, zero_add, sign_mul, sign_pos ht, one_mul, hc]

/-- A deletion region meeting the two sides also meets the inserted hyperplane. -/
private theorem region_crosses {U : Submodule ℝ E} {H : ι → Module.Dual ℝ E}
    {s : Finset ι} {e : ι} {σ : ι → SignType}
    (hpos : σ ∈ regionsOnSide U H s e 1) (hneg : σ ∈ regionsOnSide U H s e (-1)) :
    σ ∈ indexedRegions (U ⊓ LinearMap.ker (H e)) H s := by
  obtain ⟨x, hx, hxe, hxcell⟩ := hpos
  obtain ⟨y, hy, hye, hycell⟩ := hneg
  have hxpos := sign_eq_one_iff.mp hxe
  have hyneg := sign_eq_neg_one_iff.mp hye
  have hypos : 0 < -H e y := by linarith
  let v := (-H e y) • x + (H e x) • y
  have hvU : v ∈ U := U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hy)
  have hvker : v ∈ LinearMap.ker (H e) := by
    simp only [LinearMap.mem_ker, v, map_add, map_smul, smul_eq_mul]
    ring
  have hv (i) (hi : i ∈ s) : H i v ≠ 0 ∧ σ i = SignType.sign (H i v) := by
    have hxσ : σ i = SignType.sign (H i x) := by simpa [hi] using hxcell.2 i
    have hyσ : σ i = SignType.sign (H i y) := by simpa [hi] using hycell.2 i
    rcases lt_or_gt_of_ne (hxcell.1 i hi) with hxi | hxi
    · have hs := hxσ.trans (sign_neg hxi)
      have hyi := sign_eq_neg_one_iff.mp (hyσ.symm.trans hs)
      have hvi : H i v < 0 := by
        simp only [v, map_add, map_smul, smul_eq_mul]
        exact add_neg (mul_neg_of_pos_of_neg hypos hxi) (mul_neg_of_pos_of_neg hxpos hyi)
      exact ⟨hvi.ne, hs.trans (sign_neg hvi).symm⟩
    · have hs := hxσ.trans (sign_pos hxi)
      have hyi := sign_eq_one_iff.mp (hyσ.symm.trans hs)
      have hvi : 0 < H i v := by
        simp only [v, map_add, map_smul, smul_eq_mul]
        exact add_pos (mul_pos hypos hxi) (mul_pos hxpos hyi)
      exact ⟨hvi.ne', hs.trans (sign_pos hvi).symm⟩
  refine ⟨v, Submodule.mem_inf.mpr ⟨hvU, hvker⟩, fun i hi => (hv i hi).1, fun i => ?_⟩
  by_cases hi : i ∈ s
  · simpa [hi] using (hv i hi).2
  · simpa [hi] using hxcell.2 i

private theorem exists_nonzero_eval {U : Submodule ℝ E} {L : Module.Dual ℝ E}
    (hL : ¬ U ≤ LinearMap.ker L) : ∃ z ∈ U, L z ≠ 0 := by
  by_contra! hn
  exact hL (fun z hz => LinearMap.mem_ker.mpr (hn z hz))

private theorem count_insert [Fintype ι] (U : Submodule ℝ E)
    (H : ι → Module.Dual ℝ E) (s : Finset ι) {e : ι}
    (he : e ∉ s) (hcut : ¬ U ≤ LinearMap.ker (H e)) :
    (indexedRegions U H (insert e s)).ncard =
      (indexedRegions U H s).ncard + (indexedRegions (U ⊓ LinearMap.ker (H e)) H s).ncard := by
  let P := regionsOnSide U H s e 1
  let M := regionsOnSide U H s e (-1)
  let P' := {σ ∈ indexedRegions U H (insert e s) | σ e = 1}
  let M' := {σ ∈ indexedRegions U H (insert e s) | σ e = -1}
  have hnew : indexedRegions U H (insert e s) = P' ∪ M' := by
    ext σ
    constructor
    · rintro ⟨x, hx, hcell⟩
      obtain ⟨hn, hσ, _⟩ := (hasSigns_insert he).mp hcell
      rcases lt_or_gt_of_ne hn with hh | hh
      · exact Or.inr ⟨⟨x, hx, hcell⟩, hσ.trans (sign_neg hh)⟩
      · exact Or.inl ⟨⟨x, hx, hcell⟩, hσ.trans (sign_pos hh)⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hnormal : ∃ z ∈ U, 0 < H e z := by
    obtain ⟨z, hz, hn⟩ := exists_nonzero_eval hcut
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · refine ⟨-z, U.neg_mem hz, ?_⟩
      rw [map_neg]
      linarith
    · exact ⟨z, hz, hpos⟩
  obtain ⟨z, hz, hzp⟩ := hnormal
  have hzneg : H e (-z) < 0 := by rw [map_neg]; linarith
  have hboth : indexedRegions (U ⊓ LinearMap.ker (H e)) H s ⊆ P ∩ M := by
    rintro σ ⟨x, hx, hcell⟩
    obtain ⟨hxU, hxker⟩ := Submodule.mem_inf.mp hx
    have hxe := LinearMap.mem_ker.mp hxker
    exact ⟨perturb_toSide hxU hz hxe (sign_pos hzp) hcell,
      perturb_toSide hxU (U.neg_mem hz) hxe (sign_neg hzneg) hcell⟩
  have hunion : P ∪ M = indexedRegions U H s := by
    ext σ
    constructor
    · rintro (⟨x, hx, _, hcell⟩ | ⟨x, hx, _, hcell⟩)
      · exact ⟨x, hx, hcell⟩
      · exact ⟨x, hx, hcell⟩
    · rintro ⟨x, hx, hcell⟩
      rcases lt_trichotomy (H e x) 0 with h | h | h
      · exact Or.inr ⟨x, hx, sign_neg h, hcell⟩
      · exact Or.inl (hboth ⟨x, Submodule.mem_inf.mpr ⟨hx, LinearMap.mem_ker.mpr h⟩, hcell⟩).1
      · exact Or.inl ⟨x, hx, sign_pos h, hcell⟩
  have hinter : P ∩ M = indexedRegions (U ⊓ LinearMap.ker (H e)) H s :=
    Set.Subset.antisymm (fun _ h => region_crosses h.1 h.2) hboth
  have hdisj : Disjoint P' M' := by
    apply Set.disjoint_left.mpr
    intro σ hp hm
    exact (by decide : (1 : SignType) ≠ -1) (hp.2.symm.trans hm.2)
  calc
    _ = P'.ncard + M'.ncard := by
      rw [hnew, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    _ = P.ncard + M.ncard := by
      exact congrArg₂ (· + ·) (count_onSide he (by decide : (1 : SignType) ≠ 0))
        (count_onSide he (by decide : (-1 : SignType) ≠ 0))
    _ = _ := by
      rw [← hunion, ← hinter]
      exact (Set.ncard_union_add_ncard_inter P M (Set.toFinite _) (Set.toFinite _)).symm

private theorem rank_cut [FiniteDimensional ℝ E] {U : Submodule ℝ E} {L : Module.Dual ℝ E}
    (hL : ¬ U ≤ LinearMap.ker L) :
    Module.finrank ℝ U = Module.finrank ℝ (U ⊓ LinearMap.ker L : Submodule ℝ E) + 1 := by
  let W := U ⊓ LinearMap.ker L
  let f : U →ₗ[ℝ] ℝ := L.comp U.subtype
  obtain ⟨z, hz, hn⟩ := exists_nonzero_eval hL
  have hsurj : Function.Surjective f := by
    intro r
    refine ⟨(r / L z) • (⟨z, hz⟩ : U), ?_⟩
    rw [map_smul, smul_eq_mul]
    change (r / L z) * L z = r
    exact div_mul_cancel₀ r hn
  have hk : W.comap U.subtype = LinearMap.ker f := by
    ext u
    change (u : E) ∈ W ↔ f u = 0
    simp [W, Submodule.mem_inf, LinearMap.mem_ker, f, u.property]
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, ← hk,
    (Submodule.comapSubtypeEquivOfLe (inf_le_left : W ≤ U)).finrank_eq] at h
  exact h.symm.trans (Nat.add_comm _ _)

private theorem count_eq_whitneySum [Fintype ι] [FiniteDimensional ℝ E]
    (H : ι → Module.Dual ℝ E) (s : Finset ι) (U : Submodule ℝ E) :
    ((indexedRegions U H s).ncard : ℤ) = (-1) ^ Module.finrank ℝ U * whitneySum U H s (-1) := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have hbase : indexedRegions U H ∅ = {fun _ => 0} := by
      ext σ
      constructor
      · rintro ⟨x, _, hcell⟩
        exact Set.mem_singleton_iff.mpr (funext fun i => by simpa using hcell.2 i)
      · intro h
        have hσ : σ = fun _ => (0 : SignType) := h
        subst σ
        exact ⟨0, U.zero_mem, by simp [hasSigns]⟩
    rw [hbase, Set.ncard_singleton]
    simp only [Nat.cast_one, whitneySum, Finset.powerset_empty, Finset.sum_singleton,
      Finset.card_empty, pow_zero, one_mul]
    have hdim := congrArg (fun X : Submodule ℝ E => Module.finrank ℝ X) (kernelMeet_empty U H)
    rw [hdim, ← pow_add, ← two_mul, pow_mul]
    norm_num
  | @insert e s he ih =>
    rw [whitneySum_insert U H s he]
    by_cases h : U ≤ LinearMap.ker (H e)
    · have hempty : indexedRegions U H (insert e s) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro σ ⟨x, hx, hcell⟩
        exact hcell.1 e (Finset.mem_insert_self _ _) (LinearMap.mem_ker.mp (h hx))
      rw [hempty, inf_of_le_left h, sub_self]
      simp
    · rw [count_insert U H s he h, Nat.cast_add, ih U, ih (U ⊓ LinearMap.ker (H e))]
      have hsign : (-1 : ℤ) ^ Module.finrank ℝ (U ⊓ LinearMap.ker (H e) : Submodule ℝ E) =
          - (-1 : ℤ) ^ Module.finrank ℝ U := by
        rw [rank_cut h, pow_succ]
        ring
      rw [hsign]
      ring

theorem arrangement_region_count [Fintype ι] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (H : ι → Module.Dual ℝ E) (S : Set ι)
    (μ : Submodule ℝ E → Submodule ℝ E → ℤ) (hμ : IsMobA U H S μ) :
    (rA U H S : ℤ) = (-1) ^ Module.finrank ℝ U * chiA U H S μ (-1) := by
  rw [chiA_eq_whitneySum U H S μ hμ, rA, ← indexedRegions_cuttingIndices]
  exact count_eq_whitneySum H (cuttingIndices U H S) U

end HXZASLPAux

theorem HKZC.unitProof_ZASLP : HKZC.ZASL := by
  intro E ι _ _ _ _ U H S μ hμ
  exact HXZASLPAux.arrangement_region_count U H S μ hμ
