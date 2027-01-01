/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.CompEqOfCommon
import all Library.MilnorTools.EqOfAbsOrdOfEqLength
import all Library.MilnorTools.RootFixedOfCommute
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.LayerCounts
public import Library.MilnorTools.PCEqInterHOfIsComp
public import Library.MilnorTools.ParabolicInverseEntryPolynomial

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A recursion for the characteristic polynomials over the lines of a flat

HAND PROOF of `P2C3.unitProof_P2C3`. `W` is finite and irreducible with Coxeter number `h`, and `X` is a flat of dimension `k ≥ 1`. For each integer `m`, `k (-1)^k χ(X, -mh-1) = (mh+2) ∑_L ∏_C (-1)^(dim X_C) χ_C(X_C, -m h_C - 1)`. The sum is over the lines `L ⊆ X`, and the product is over the components `C` of the parabolic subgroup `W_L`.
1. (`marked_chamber_euler`) Fix a simple reflection `i`. The alternating sum over the chamber faces in a flat `F` that contain the ray of `i` is `(-1)^(dim F)` times the number of the translates of that ray in `F`. For the proof, pass from a regular point of `F` to its negative: this complements the set of negative coordinates (`marked_chamber_coordinates`).
2. (`marked_rays`) A ray in `F` spans one line (`singleton_incidence`), and each line has two rays (`two_rays`). So the sum of `|U| (-1)^|U|` times the incidences of the type `U` is `2 (-1)^(dim F)` times the number of the lines in `F`.
3. (`marked_chain_evaluation`) Put this in the count of the chains of parabolic type, and exchange the sums over lines and flats. Above a line the sum is `-2` times a product of powers over the components (`line_power_column`). Möbius inversion changes the powers into the characteristic polynomials of the components. So for each integer `a ≥ 1` the count of the marked chains is `-2 ∑_L ∏_C χ_C(X_C, a h_C - 1)`.
4. (`rotation_character`) An imported theorem on the rotation of the ends of a chain and the face count of the same complex give, for `m ≥ 1`, that `2k χ(X, -mh-1)` is `mh+2` times the value of the marked count at `-m`.
5. (`line_recursion`) The marked count is a polynomial in the number of steps, and its values at `a` and `-a` are the counts of steps 3 and 4 (`marked_chain_polynomial`). The line sum is a polynomial too (`line_sum_polynomial`). Polynomials that agree at all positive integers are equal. So the recursion holds for each integer `m`.
6. The dimensions of the components add to `dim X - 1` above a line (`component_dimension`). This gives the signs (`component_sign`, `signed_line_sum`).

FIDELITY. This is a support file. It states no printed result of the paper.  Only the lemma on the dimensions of the components is used from here. The Lean statement takes any functions `μ` and `ν C` that satisfy the definition of the Möbius function.
-/

namespace P2C3

open Finset F1 F16

/-- For every finite irreducible Coxeter group, `μ` the
Möbius function of its lattice of flats and `ν C` that of the lattice of flats of each component `C` of each `W_Y`, every flat `X`
of dimension `k ≥ 1` and every integer `m`: `k (-1)^k χ(X, -m h - 1) = (m h + 2) ∑_L ∏_C (-1)^(dim X_C) χ_C(X_C, -m h_C - 1)`,
the sum over the lines `L ⊆ X`, the product over the components `C` of `W_L`. -/
def COR3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
      (∀ (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W), P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C)) →
    ∀ (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X → 1 ≤ Module.finrank ℝ X → ∀ m : ℤ,
      (Module.finrank ℝ X : ℚ) * ((-1) ^ Module.finrank ℝ X *
          (P2T1.chiX cs μ X (-m * (P2L2.hC χ : ℤ) - 1) : ℚ)) =
        ((m : ℚ) * (P2L2.hC χ : ℚ) + 2) *
          ∑ᶠ (L : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X),
            ∏ᶠ (C : Set W) (_ : P2L1F.IsComp cs L C),
              (-1) ^ P2L1F.dimXC cs C X *
                P2L1F.chiC cs C (ν C) (P2L1F.PC cs C X) (-(m : ℚ) * P2L1F.coxNumC cs C - 1)

def UNIT_P2C3 : Prop := COR3

end P2C3

namespace HXP2C3Aux

open Classical Finset F1 F16 PRINTBR

noncomputable section

open private normalizedParabolic chamberIncidence pointwise_order_ne_zero restrict_flat translate_flat translate_le_iff translate complement_card all_smaller_counts component_count_from_induction negativeCoordinates weightsIn regular_wall inactive_coordinates perturbed_face_count regular_point boolean_interval_sign surviving_dimension chamberIncidence_empty chamberIncidence_zero_of_lt sameType_finrank recover_flat_count parabolicChains from Library.MilnorTools.CompEqOfCommon

open private sum_subtype_filter comp_of_refl finrank_cut dimensions_after_cut cflat_cut from Library.MilnorTools.RootFixedOfCommute

open private poly_eq_of_positive from Library.MilnorTools.EqOfAbsOrdOfEqLength

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "Space" => Submodule ℝ (B →₀ ℝ)

local notation "Flats" => {Z : Space // P2T1.IsFlat cs Z}

local notation "dim" => Module.finrank ℝ

/-- Summing the first count of Theorem 1 in the deleted subsystem gives its
    incidence column, including the case of an empty subsystem. -/
theorem deleted_column (χ : F16.Bicolouring cs) (U : Finset B) (hU : U ≠ ∅)
    {F : Space} (hF : P2T1.IsFlat cs F) (a : ℕ) (ha : 1 ≤ a) :
    (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F), normalizedParabolic cs χ U Z a) =
      ∑ᶠ (Y : Space) (_ : P2T1.IsFlat cs Y ∧ Y ≤ F),
        chamberIncidence cs χ U Y * P2L1F.Bm cs Y F a := by
  by_cases bound : dim F ≤ U.card
  · exact HXP2PSAux.parabolic_incidence_at_dimension_bound cs χ U hF a bound
  rw [← P2PSBridge.bridge_Bm, HXP2PSAux.chamber_column_as_component_powers cs χ U hF a]
  let S : Set B := (U : Set B)ᶜ
  let G := (F13.restrictMatrix M S).Group
  let : Finite G := Finite.of_injective _ (F13.Para.psi_injective cs S)
  let : Fintype G := Fintype.ofFinite G
  apply (eq_div_iff (pointwise_order_ne_zero cs _)).mpr
  rw [HXP2PSAux.parabolic_column_restriction cs χ U F a]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : translate cs g (fixSp cs (P2L3.gU χ U)) ≤ F
  · simp only [ite_eq_left hg]
    have flat := restrict_flat cs χ U (translate_flat cs g⁻¹ hF)
      ((translate_le_iff cs g _ _).mp hg)
    have card : Fintype.card S + U.card = Fintype.card B := complement_card U
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
    have upper : dim F ≤ Fintype.card B := by simpa only [Module.finrank_finsupp_self] using F.finrank_le
    rw [HXP2PSAux.component_powers_restriction cs χ U g F hg a]
    refine all_smaller_counts _ (Fintype.card B) a ?_ _ (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card S))
      (by omega) _ flat
    intro I H _ _ _ _ _ A s c irr _ P flatP
    apply component_count_from_induction s c flatP a
    intro μ hμ Z hZ
    exact (P2T1.unitProof_P2T1 I H A s c irr μ hμ Z hZ a ha).1
  · simp only [ite_eq_right hg]

/-- Reversing a regular point complements its negative coordinates in each
    chamber that contributes to the Euler sum with a marked ray. -/
theorem marked_chamber_coordinates {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)
    {F : Space} (hF : P2T1.IsFlat cs F) {v : B →₀ ℝ} (hv : v ∈ F)
    (reg : ∀ g : W, v ∈ fixSp cs g → F ≤ fixSp cs g) (g : W) (i : B) :
    insert i (negativeCoordinates cs v g) = weightsIn cs ω F g ↔
      negativeCoordinates cs (-v) g ⊆ {i} ∧ {i} ⊆ weightsIn cs ω F g := by
  let I := weightsIn cs ω F g
  let N := negativeCoordinates cs v g
  let P := negativeCoordinates cs (-v) g
  let x (j : B) := F8.CoxeterMatrix.geometricForm M (F8.simpleRoot j)
    (CoxeterSystem.geometricRepresentation cs g v)
  have n (j : B) : j ∈ N ↔ x j < 0 := by simp [N, negativeCoordinates, x]
  have p (j : B) : j ∈ P ↔ 0 < x j := by simp [P, negativeCoordinates, x]
  have active {j : B} (hj : j ∈ I) : x j ≠ 0 := by
    intro hz
    have h := regular_wall cs reg g j hz (Finset.mem_filter.mp hj).2
    exact one_ne_zero (((hω j j).trans (ite_eq_left rfl)).symm.trans h)
  change insert i N = I ↔ P ⊆ {i} ∧ {i} ⊆ I
  constructor
  · intro eq
    have sub : N ⊆ I := eq ▸ Finset.subset_insert i N
    refine ⟨?_, Finset.singleton_subset_iff.mpr (eq ▸ Finset.mem_insert_self i N)⟩
    intro j hj
    have pos := (p j).mp hj
    have hjI : j ∈ I := by
      by_contra hn
      exact pos.ne' (inactive_coordinates cs hω hF hv g sub j hn)
    rcases Finset.mem_insert.mp (eq.symm ▸ hjI) with he | hn
    · exact Finset.mem_singleton.mpr he
    · exact False.elim ((not_lt_of_ge pos.le) ((n j).mp hn))
  · rintro ⟨hp, hi⟩
    apply Finset.Subset.antisymm
    · apply Finset.insert_subset (Finset.singleton_subset_iff.mp hi)
      intro j hj
      by_contra hnot
      have hz := inactive_coordinates cs hω hF (F.neg_mem hv) g (hp.trans hi) j hnot
      have zero : x j = 0 := by simpa [x] using hz
      exact ((n j).mp hj).ne zero
    · intro j hj
      by_cases he : j = i
      · simp [he]
      · apply Finset.mem_insert_of_mem
        apply (n j).mpr
        exact lt_of_le_of_ne (le_of_not_gt fun h => he (Finset.mem_singleton.mp (hp ((p j).mpr h))))
          (active hj)

/-- The alternating sum over chamber faces containing a specified simple ray
    equals the signed number of translates of that ray in the flat. -/
theorem marked_chamber_euler (χ : F16.Bicolouring cs) {F : Space} (hF : P2T1.IsFlat cs F) (i : B) :
    (∑ U : Finset B, if i ∈ U then (-1 : ℚ)^U.card * chamberIncidence cs χ U F else 0) =
      (-1 : ℚ)^dim F * chamberIncidence cs χ {i} F := by
  obtain ⟨ω,hω⟩ := F8.exists_isFundamentalWeights cs
  obtain ⟨v,hv,reg⟩ := regular_point cs F
  have negReg (g : W) (hg : -v ∈ fixSp cs g) : F ≤ fixSp cs g :=
    reg g (by simpa using (fixSp cs g).neg_mem hg)
  apply mul_right_cancel₀ (pointwise_order_ne_zero cs F)
  rw [Finset.sum_mul, mul_assoc, perturbed_face_count cs χ hω hF (F.neg_mem hv) negReg, Finset.mul_sum]
  simp_rw [ite_mul, zero_mul, mul_assoc, perturbed_face_count cs χ hω hF hv reg, Finset.mul_sum]
  have distribute (U : Finset B) (f : W → ℚ) :
      (if i ∈ U then ∑ g, f g else 0) = ∑ g, if i ∈ U then f g else 0 := by
    by_cases h : i ∈ U <;> simp [h]
  simp_rw [distribute]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  let N := negativeCoordinates cs v g
  let I := weightsIn cs ω F g
  have term (U : Finset B) :
      (if i ∈ U then (-1 : ℚ)^U.card * (if N ⊆ U ∧ U ⊆ I then 1 else 0) else 0) =
        if insert i N ⊆ U ∧ U ⊆ I then (-1 : ℚ)^U.card else 0 := by
    by_cases hi : i ∈ U <;> by_cases hn : N ⊆ U <;> by_cases hI : U ⊆ I <;>
      simp [Finset.insert_subset_iff, hi, hn, hI]
  change (∑ U : Finset B, if i ∈ U then (-1 : ℚ)^U.card * (if N ⊆ U ∧ U ⊆ I then 1 else 0) else 0) = _
  rw [Finset.sum_congr rfl (fun U _ => term U), boolean_interval_sign]
  by_cases he : insert i N = I
  · have sub : N ⊆ I := he ▸ Finset.subset_insert i N
    rw [ite_eq_left he, ite_eq_left ((marked_chamber_coordinates cs hω hF hv reg g i).mp he),
      surviving_dimension cs χ hω hF hv reg g sub, mul_one]
  · rw [ite_eq_right he, ite_eq_right (fun h => he ((marked_chamber_coordinates cs hω hF hv reg g i).mpr h)), mul_zero]

private local instance flatFintype : Fintype Flats := (HXP2L1FAux.finite_flats cs).fintype

/-- A chamber ray in a flat belongs to the unique line it spans. -/
theorem singleton_incidence (χ : F16.Bicolouring cs) (i : B) (F : Space) :
    chamberIncidence cs χ {i} F =
      ∑ L : Flats, if dim L.1 = 1 ∧ L.1 ≤ F then chamberIncidence cs χ {i} L.1 else 0 := by
  let A := fixSp cs (P2L3.gU χ {i})
  let w (Z : Space) : ℚ := if P2L2.SameType cs Z A then
    (P2T1.cardN cs Z : ℚ) / (P2T1.cardWX cs Z : ℚ) else 0
  have dA : dim A = 1 := (HXP2PSAux.deleted_fixed_dimension cs χ {i}).trans (Finset.card_singleton _)
  have van {Z : Space} (h : dim Z ≠ 1) : w Z = 0 :=
    ite_eq_right fun ht => h ((sameType_finrank cs ht).symm.trans dA)
  have expand (Z : Space) : chamberIncidence cs χ {i} Z =
      ∑ T : Flats, if T.1 ≤ Z then w T.1 else 0 :=
    sum_subtype_filter (P2T1.IsFlat cs) _ _
  have onLine (L : Flats) (hL : dim L.1 = 1) : chamberIncidence cs χ {i} L.1 = w L.1 := by
    rw [expand, Finset.sum_eq_single L, ite_eq_left le_rfl]
    · intro Z _ ne
      split_ifs with h
      · apply van
        intro hz
        exact ne (Subtype.ext (Submodule.eq_of_le_of_finrank_le h (by omega)))
      · rfl
    · simp
  rw [expand]
  apply Finset.sum_congr rfl
  intro L _
  by_cases le : L.1 ≤ F <;> by_cases d : dim L.1 = 1 <;> simp [le,d,onLine,van]

/-- The chamber incidences of all simple rays on any one line add up to two. -/
theorem two_rays (χ : F16.Bicolouring cs) {L : Space} (hL : P2T1.IsFlat cs L) (d : dim L = 1) :
    (∑ i : B, chamberIncidence cs χ {i} L) = 2 := by
  let c (U : Finset B) := chamberIncidence cs χ U L
  have zero (U : Finset B) (h : 1 < U.card) : c U = 0 :=
    chamberIncidence_zero_of_lt cs χ (d ▸ h)
  have point (U : Finset B) :
      (-1 : ℚ)^U.card * c U =
        (if U = ∅ then 1 else 0) - (if U.card = 1 then c U else 0) := by
    by_cases e : U = ∅
    · subst U
      simp [c, chamberIncidence_empty]
    by_cases one : U.card = 1
    · simp [one,e]
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)
    simp [e,one,zero U (by omega)]
  have h := HXP2PSAux.chamber_euler cs χ hL
  change (∑ U : Finset B, (-1 : ℚ)^U.card * c U) = _ at h
  rw [Finset.sum_congr rfl (fun U _ => point U),Finset.sum_sub_distrib,d,pow_one] at h
  have image : (Finset.univ.filter (fun U : Finset B => U.card = 1)) =
      Finset.univ.image (fun i : B => ({i} : Finset B)) := by
    ext U
    simp [Finset.card_eq_one,eq_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  rw [← Finset.sum_filter, image, Finset.sum_image (fun i _ j _ e => Finset.singleton_injective e)] at h
  change (∑ i : B, c {i}) = 2
  linarith

/-- Marking one simple reflection in each subset turns its cardinality into
    the sum of the two ray incidences on every contained line. -/
theorem marked_rays (χ : F16.Bicolouring cs) {F : Space} (hF : P2T1.IsFlat cs F) :
    (∑ U : Finset B, (U.card : ℚ) * (-1 : ℚ)^U.card * chamberIncidence cs χ U F) =
      ∑ L : Flats, if dim L.1 = 1 ∧ L.1 ≤ F then 2 * (-1 : ℚ)^dim F else 0 := by
  calc
    _ = ∑ i : B, ∑ U : Finset B, if i ∈ U then
          (-1 : ℚ)^U.card * chamberIncidence cs χ U F else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U _
      rw [← Finset.sum_filter]
      simp [mul_assoc]
    _ = ∑ i : B, (-1 : ℚ)^dim F *
        ∑ L : Flats, if dim L.1 = 1 ∧ L.1 ≤ F then chamberIncidence cs χ {i} L.1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [marked_chamber_euler cs χ hF i, singleton_incidence cs χ i F]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro L _
      by_cases h : dim L.1 = 1 ∧ L.1 ≤ F
      · simp only [ite_eq_left h, ← Finset.mul_sum, two_rays cs χ L.2 h.1, mul_comm]
      · simp [h]

omit [DecidableEq B] [DecidableEq W] in
/-- Component dimensions add to the rank of the interval of flats. -/
theorem component_dimension {Y X : Space} (hY : P2T1.IsFlat cs Y) (hX : P2T1.IsFlat cs X)
    (le : Y ≤ X) :
    (∑ᶠ (C : Set W) (_ : P2L1F.IsComp cs Y C), P2L1F.dimXC cs C X) + dim Y = dim X := by
  let D := {C : Set W // P2L1F.IsComp cs Y C}
  let : Fintype D := Fintype.ofFinite D
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  let f (T : Space) (C : D) := P2L1F.dimXC cs C.1 T
  change (∑ A : D, f X A) + dim Y = dim X
  generalize eq : dim X = d
  induction d using Nat.strong_induction_on generalizing X with
  | h d ih =>
    by_cases e : Y = X
    · subst X
      simpa only [f, HXP2L1FAux.dimXC_at_base cs (Subtype.property _), Finset.sum_const_zero, zero_add] using eq
    have ex : ∃ t ∈ P2L1F.reflsOf cs Y, ¬ X ≤ fixSp cs t := by
      by_contra! hn
      apply e (le_antisymm le ?_)
      obtain ⟨A,hr,cut⟩ := hY
      rw [cut]
      exact le_iInf fun t => le_iInf fun ht => hn t ⟨hr t ht, cut ▸ iInf₂_le t ht⟩
    obtain ⟨t,ht,out⟩ := ex
    obtain ⟨C, hc⟩ := comp_of_refl cs ht
    let Z := X ⊓ fixSp cs t
    have hz : P2T1.IsFlat cs Z := (HXP2L1FAux.isCFlat_all_reflections cs _).mp
      (cflat_cut cs ((HXP2L1FAux.isCFlat_all_reflections cs _).mpr hX) ⟨ht.1,bot_le⟩)
    have dz : dim Z + 1 = dim X := finrank_cut cs ht.1 out
    have smaller : (∑ A : D, f Z A) + dim Y = dim Z := ih (dim Z) (by omega) hz (le_inf le ht.2) rfl
    obtain ⟨drop,rest⟩ := dimensions_after_cut cs hX le C hc out
    have changed : (∑ A : D, f X A) = (∑ A : D, f Z A) + 1 := by
      have correction (A : D) : f X A = f Z A + if A = C then 1 else 0 := by
        by_cases e : A = C
        · subst A
          simpa using drop.symm
        · simpa [e] using (rest A e).symm
      simp only [correction, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    omega

omit [DecidableEq B] [DecidableEq W] in
/-- The sign of the component product is determined by the two flat dimensions. -/
theorem component_sign {Y X : Space} (hY : P2T1.IsFlat cs Y) (hX : P2T1.IsFlat cs X) (le : Y ≤ X) :
    (∏ᶠ (C : Set W) (_ : P2L1F.IsComp cs Y C), (-1 : ℚ)^P2L1F.dimXC cs C X) *
        (-1 : ℚ)^dim Y = (-1 : ℚ)^dim X := by
  let : Fintype {C : Set W // P2L1F.IsComp cs Y C} := Fintype.ofFinite _
  have hd := component_dimension cs hY hX le
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype] at hd
  rw [← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype,
    Finset.prod_pow_eq_pow_sum, ← pow_add, hd]

local notation "wt(" U ")" => ((Finset.card U : ℚ) * (-1 : ℚ)^(Finset.card U))

local notation "powers(" cs "," Y "," F "," a ")" =>
  (∏ᶠ (C : Set _) (_ : P2L1F.IsComp cs Y C),
    ((a : ℚ) * P2L1F.coxNumC cs C - 1) ^ P2L1F.dimXC cs C F)

local notation "chars(" cs "," ν "," Y "," X "," a ")" =>
  (∏ᶠ (C : Set _) (_ : P2L1F.IsComp cs Y C),
    P2L1F.chiC cs C (ν C) (P2L1F.PC cs C X) ((a : ℚ) * P2L1F.coxNumC cs C - 1))

omit [Fintype B] [DecidableEq B] [DecidableEq W] in
/-- Exchange the line and intermediate-flat indices in a flag. -/
theorem sum_line_flags (X : Space) (f : Flats → Flats → ℚ) :
    (∑ Z : Flats, if Z.1 ≤ X then
      ∑ L : Flats, if dim L.1 = 1 ∧ L.1 ≤ Z.1 then f L Z else 0 else 0) =
    ∑ L : Flats, if dim L.1 = 1 ∧ L.1 ≤ X then
      ∑ Z : Flats, if L.1 ≤ Z.1 ∧ Z.1 ≤ X then f L Z else 0 else 0 := by
  calc
    _ = ∑ Z : Flats, ∑ L : Flats, if Z.1 ≤ X ∧ dim L.1 = 1 ∧ L.1 ≤ Z.1 then f L Z else 0 := by
      apply Finset.sum_congr rfl
      intro Z _
      by_cases h : Z.1 ≤ X <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro L _
      by_cases h : dim L.1 = 1 ∧ L.1 ≤ X
      · rw [ite_eq_left h]
        apply Finset.sum_congr rfl
        intro Z _
        simp only [h.1, true_and, and_comm]
      · rw [ite_eq_right h]
        exact Finset.sum_eq_zero fun Z _ => ite_eq_right fun hz => h ⟨hz.2.1,hz.2.2.trans hz.1⟩

omit [DecidableEq B] [DecidableEq W] in
/-- Translating from scalar -1 on a line gives the signed column of the
    component powers above that line. -/
theorem line_power_column {L F : Space} (hL : P2T1.IsFlat cs L) (d : dim L = 1)
    (hF : P2T1.IsFlat cs F) (le : L ≤ F) (a : ℕ) :
    (∑ Z : Flats, if L ≤ Z.1 ∧ Z.1 ≤ F then
      2 * (-1 : ℚ)^dim Z.1 * P2L1F.Bm cs Z.1 F a else 0) = -2 * powers(cs,L,F,a) := by
  have tr := HXP2L1FAux.projected_normals cs L F hL hF le (fun _ => (-1 : ℚ)) (a : ℤ)
  simp only [Int.cast_natCast, neg_add_eq_sub] at tr
  rw [sum_subtype_filter] at tr
  rw [tr,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases h : L ≤ Z.1 ∧ Z.1 ≤ F
  · have sign := component_sign cs hL Z.2 h.1
    rw [d,pow_one] at sign
    simp only [ite_eq_left h]
    rw [← sign]
    ring
  · simp [h]

/-- The normalized marked parabolic counts accumulated below a flat are
    the sum of the component powers on its lines, with coefficient -2. -/
theorem marked_column (χ : F16.Bicolouring cs) {F : Space} (hF : P2T1.IsFlat cs F) (a : ℕ) (ha : 1 ≤ a) :
    (∑ Z : Flats, if Z.1 ≤ F then
      ∑ U : Finset B, wt(U) * normalizedParabolic cs χ U Z.1 a else 0) =
    -2 * ∑ L : Flats, if dim L.1 = 1 ∧ L.1 ≤ F then powers(cs,L.1,F,a) else 0 := by
  calc
    _ = ∑ U : Finset B, wt(U) * (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F),
          normalizedParabolic cs χ U Z a) := by
      simp_rw [sum_subtype_filter,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro Z _
      by_cases h : Z.1 ≤ F <;> simp [h]
    _ = ∑ U : Finset B, wt(U) * (∑ᶠ (Y : Space) (_ : P2T1.IsFlat cs Y ∧ Y ≤ F),
          chamberIncidence cs χ U Y * P2L1F.Bm cs Y F a) := by
      apply Finset.sum_congr rfl
      intro U _
      by_cases empty : U = ∅
      · simp [empty]
      · rw [deleted_column cs χ U empty hF a ha]
    _ = ∑ Y : Flats, if Y.1 ≤ F then
          ∑ L : Flats, if dim L.1 = 1 ∧ L.1 ≤ Y.1 then
            2 * (-1 : ℚ)^dim Y.1 * P2L1F.Bm cs Y.1 F a else 0 else 0 := by
      have expand (U : Finset B) := sum_subtype_filter (P2T1.IsFlat cs) (fun Y => Y ≤ F)
        (fun Y => chamberIncidence cs χ U Y * P2L1F.Bm cs Y F (a : ℤ))
      simp_rw [expand, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro Y _
      by_cases h : Y.1 ≤ F
      · simp only [ite_eq_left h, ← mul_assoc, ← Finset.sum_mul]
        rw [marked_rays cs χ Y.2, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro L _
        by_cases le : dim L.1 = 1 ∧ L.1 ≤ Y.1 <;> simp [le]
      · simp [h]
    _ = _ := by
      rw [sum_line_flags, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro L _
      by_cases h : dim L.1 = 1 ∧ L.1 ≤ F
      · simp only [ite_eq_left h, line_power_column cs L.2 h.1 hF h.2]
      · simp [h]

/-- Möbius inversion in the flat variable replaces the component powers by
    the component characteristic polynomials. -/
theorem marked_chain_evaluation (χ : F16.Bicolouring cs)
    {μ : Space → Space → ℤ} (hμ : P2T1.IsMobius cs μ) (ν : Set W → Space → Space → ℤ)
    (hν : ∀ Y C, P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C))
    {X : Space} (hX : P2T1.IsFlat cs X) (a : ℕ) (ha : 1 ≤ a) :
    (∑ U : Finset B, wt(U) * normalizedParabolic cs χ U X a) =
      -2 * (∑ L : Flats, if dim L.1 = 1 ∧ L.1 ≤ X then chars(cs,ν,L.1,X,a) else 0) := by
  let f (Z : Space) := ∑ U : Finset B, wt(U) * normalizedParabolic cs χ U Z a
  have inv := recover_flat_count cs hμ f hX
  rw [sum_subtype_filter] at inv
  simp_rw [sum_subtype_filter] at inv
  calc
    _ = ∑ F : Flats, if F.1 ≤ X then (μ X F.1 : ℚ) *
          ∑ Z : Flats, if Z.1 ≤ F.1 then f Z.1 else 0 else 0 := inv.symm
    _ = -2 * ∑ F : Flats, if F.1 ≤ X then ∑ L : Flats,
          if dim L.1 = 1 ∧ L.1 ≤ F.1 then powers(cs,L.1,F.1,a) * (μ X F.1 : ℚ) else 0 else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F _
      by_cases h : F.1 ≤ X
      · simp only [ite_eq_left h,f,marked_column cs χ F.2 a ha]
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro L _
        by_cases le : dim L.1 = 1 ∧ L.1 ≤ F.1 <;> simp [le,mul_comm]
      · simp [h]
    _ = _ := by
      rw [sum_line_flags]
      congr 1
      apply Finset.sum_congr rfl
      intro L _
      by_cases h : dim L.1 = 1 ∧ L.1 ≤ X
      · simp only [ite_eq_left h]
        rw [HXP2L1FAux.component_mobius_expansion cs hμ hν L.2 hX h.2, sum_subtype_filter]
      · simp [h]

open Polynomial

omit [DecidableEq B] [DecidableEq W] in
/-- A single polynomial gives the line sum at every rational chain parameter. -/
theorem line_sum_polynomial {μ : Space → Space → ℤ} (hμ : P2T1.IsMobius cs μ)
    (ν : Set W → Space → Space → ℤ)
    (hν : ∀ Y C, P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C))
    {X : Space} (hX : P2T1.IsFlat cs X) :
    ∃ p : Polynomial ℚ, ∀ a : ℚ, p.eval a =
      ∑ L : Flats, if dim L.1 = 1 ∧ L.1 ≤ X then chars(cs,ν,L.1,X,a) else 0 := by
  let (L : Space) : Fintype {D : Set W // P2L1F.IsComp cs L D} := Fintype.ofFinite _
  let powersPoly (L Z : Flats) : Polynomial ℚ :=
    ∏ D : {D : Set W // P2L1F.IsComp cs L.1 D},
      (Polynomial.X * C (P2L1F.coxNumC cs D.1) - 1)^P2L1F.dimXC cs D.1 Z.1
  let charPoly (L : Flats) : Polynomial ℚ := ∑ Z : Flats, if L.1 ≤ Z.1 ∧ Z.1 ≤ X then
    powersPoly L Z * C (μ X Z.1 : ℚ) else 0
  have peval (L Z : Flats) (a : ℚ) : (powersPoly L Z).eval a = powers(cs,L.1,Z.1,a) := by
    rw [← finprod_subtype_eq_finprod_cond,finprod_eq_prod_of_fintype]
    simp only [powersPoly,Polynomial.eval_prod,Polynomial.eval_pow,Polynomial.eval_sub,
      Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one]
  refine ⟨∑ L : Flats, if dim L.1 = 1 ∧ L.1 ≤ X then charPoly L else 0, ?_⟩
  intro a
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro L _
  by_cases h : dim L.1 = 1 ∧ L.1 ≤ X
  · simp only [ite_eq_left h, charPoly, Polynomial.eval_finsetSum]
    rw [HXP2L1FAux.component_mobius_expansion cs hμ hν L.2 hX h.2, sum_subtype_filter]
    apply Finset.sum_congr rfl
    intro Z _
    by_cases inside : L.1 ≤ Z.1 ∧ Z.1 ≤ X <;>
      simp only [inside,true_and,ite_true,ite_false,Polynomial.eval_zero,Polynomial.eval_mul,Polynomial.eval_C,peval]
  · simp [h]

local notation "negMarks(" cs "," χ "," X "," m ")" =>
  (∑ U : Finset _, wt(U) * (P2L3.KnegU cs χ U X m : ℚ))

/-- The positive and inverse zeta powers give opposite evaluations of one
    normalized marked-chain polynomial. -/
theorem marked_chain_polynomial (χ : F16.Bicolouring cs) (X : Space) :
    ∃ p : Polynomial ℚ, ∀ a : ℕ,
      p.eval (a : ℚ) = (∑ U : Finset B, wt(U) * normalizedParabolic cs χ U X a) ∧
      p.eval (-(a : ℚ)) = negMarks(cs,χ,X,a) * ((P2T1.cardN cs X : ℚ) / (P2T1.cardWX cs X : ℚ)) := by
  let b (U : Finset B) := (U.card : ℤ) * (-1 : ℤ)^U.card
  obtain ⟨p,hp⟩ := HXP2T1AAux.HXP2T1Aux.parabolic_chain_polynomial cs χ X b
  refine ⟨p * C ((P2T1.cardN cs X : ℚ) / (P2T1.cardWX cs X : ℚ)), ?_⟩
  intro a
  obtain ⟨hpos,hneg⟩ := hp a
  change p.eval (a : ℚ) = ((∑ U, b U * parabolicChains cs χ U X a : ℤ) : ℚ) at hpos
  rw [Int.cast_sum] at hpos hneg
  simp only [b,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_neg,Int.cast_one] at hpos hneg
  constructor
  · rw [Polynomial.eval_mul,Polynomial.eval_C,hpos,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro U _
    unfold normalizedParabolic
    ring
  · rw [Polynomial.eval_mul,Polynomial.eval_C,hneg]

/-- Endpoint rotation followed by the second face count evaluates the
    normalized marked chains against the ambient characteristic polynomial. -/
theorem rotation_character (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {μ : Space → Space → ℤ} (hμ : P2T1.IsMobius cs μ) {X : Space} (hX : P2T1.IsFlat cs X)
    (m : ℕ) (hm : 1 ≤ m) :
    2 * (dim X : ℚ) * (P2T1.chiX cs μ X (-(m : ℤ) * (P2L2.hC χ : ℤ) - 1) : ℚ) =
      ((m : ℚ) * (P2L2.hC χ : ℚ) + 2) *
        (negMarks(cs,χ,X,m) * ((P2T1.cardN cs X : ℚ) / (P2T1.cardWX cs X : ℚ))) := by
  let ε := (-1 : ℚ)^dim X
  let q := (m : ℚ) * (P2L2.hC χ : ℚ) + 2
  let F := (P2L3.Fall cs χ X m : ℚ)
  let N := (P2T1.cardN cs X : ℚ)
  let D := (P2T1.cardWX cs X : ℚ)
  let p := (P2T1.chiX cs μ X (-(m : ℤ) * (P2L2.hC χ : ℤ) - 1) : ℚ)
  let s := negMarks(cs,χ,X,m)
  have r := congrArg (fun z : ℤ => (z : ℚ)) ((P2L3B.unitProof_P2L3B B W M cs χ hirr X).1 m hm)
  push_cast [P2L3.sU,pow_add] at r
  have rot : 2 * (dim X : ℚ) * F = q * (ε * s) := by
    refine r.trans ?_
    change _ = _ * (ε * ∑ U : Finset B, _)
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    dsimp [ε]
    ring
  have face : F * N = ε * p * D := by
    dsimp [F,N,ε,p,D]
    rw [neg_mul]
    exact_mod_cast (P2T1.unitProof_P2T1 B W M cs χ hirr μ hμ X hX m hm).2.1
  have dn : D ≠ 0 := pointwise_order_ne_zero cs X
  have en : ε ≠ 0 := pow_ne_zero _ (by norm_num)
  change 2 * (dim X : ℚ) * p = q * (s * (N / D))
  rw [← mul_div_assoc, ← mul_div_assoc, eq_div_iff dn]
  apply mul_left_cancel₀ en
  linear_combination N * rot - (2 * (dim X : ℚ)) * face

omit [DecidableEq B] [DecidableEq W] in
/-- Above a line the component dimensions sum to the ambient flat dimension
    minus one, giving the sign of its contribution. -/
theorem signed_line_sum (ν : Set W → Space → Space → ℤ) {X : Space}
    (hX : P2T1.IsFlat cs X) (a : ℚ) :
    (∑ᶠ (L : Space) (_ : P2T1.IsFlat cs L ∧ dim L = 1 ∧ L ≤ X),
      ∏ᶠ (C : Set W) (_ : P2L1F.IsComp cs L C),
        (-1 : ℚ)^P2L1F.dimXC cs C X *
          P2L1F.chiC cs C (ν C) (P2L1F.PC cs C X) (a * P2L1F.coxNumC cs C - 1)) =
    -((-1 : ℚ)^dim X) * ∑ L : Flats, if dim L.1 = 1 ∧ L.1 ≤ X then chars(cs,ν,L.1,X,a) else 0 := by
  rw [sum_subtype_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  by_cases h : dim L.1 = 1 ∧ L.1 ≤ X
  · simp only [ite_eq_left h]
    have hs := component_sign cs L.2 hX h.2
    rw [h.1,pow_one,mul_neg_one] at hs
    let : Fintype {C : Set W // P2L1F.IsComp cs L.1 C} := Fintype.ofFinite _
    rw [← finprod_subtype_eq_finprod_cond,finprod_eq_prod_of_fintype] at hs
    rw [← finprod_subtype_eq_finprod_cond,finprod_eq_prod_of_fintype,Finset.prod_mul_distrib,
      ← finprod_subtype_eq_finprod_cond,finprod_eq_prod_of_fintype, ← hs,neg_neg]
  · simp [h]

/-- The two polynomial continuations of the marked counts yield the
    characteristic-polynomial recursion at every integer. -/
theorem line_recursion (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {μ : Space → Space → ℤ} (hμ : P2T1.IsMobius cs μ) (ν : Set W → Space → Space → ℤ)
    (hν : ∀ Y C, P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C))
    {X : Space} (hX : P2T1.IsFlat cs X) (m : ℤ) :
    (dim X : ℚ) * (P2T1.chiX cs μ X (-m * (P2L2.hC χ : ℤ) - 1) : ℚ) =
      -((m : ℚ) * (P2L2.hC χ : ℚ) + 2) *
        ∑ L : Flats, if dim L.1 = 1 ∧ L.1 ≤ X then chars(cs,ν,L.1,X,-(m : ℚ)) else 0 := by
  obtain ⟨E,hE⟩ := marked_chain_polynomial cs χ X
  obtain ⟨R,hR⟩ := line_sum_polynomial cs hμ ν hν hX
  obtain ⟨P,hP⟩ := HXP2T1AAux.HXP2T1Aux.chiX_polynomial cs μ X
  have er : E = C (-2) * R := by
    apply poly_eq_of_positive
    intro n hn
    rw [(hE n).1, Polynomial.eval_mul,Polynomial.eval_C, hR]
    exact marked_chain_evaluation cs χ hμ ν hν hX n hn
  let h := P2L2.hC χ
  let t : Polynomial ℚ := -Polynomial.X * C (h : ℚ) - 1
  let q : Polynomial ℚ := Polynomial.X * C (h : ℚ) + C 2
  have ep (z : ℤ) : (P.comp t).eval (z : ℚ) =
      (P2T1.chiX cs μ X (-z * (h : ℤ) - 1) : ℚ) := by
    rw [Polynomial.eval_comp]
    convert hP (-z * (h : ℤ) - 1) using 2
    simp [t]
  have identity : C (dim X : ℚ) * P.comp t = -q * R.comp (-Polynomial.X) := by
    apply poly_eq_of_positive
    intro n hn
    have rot := rotation_character cs χ hirr hμ hX n hn
    rw [← (hE n).2, er,Polynomial.eval_mul,Polynomial.eval_C] at rot
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_neg,
      Polynomial.eval_comp (p := R), Polynomial.eval_neg, Polynomial.eval_X]
    have atN := ep (n : ℤ)
    simp only [Int.cast_natCast] at atN
    rw [atN]
    simp only [q,h,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    linear_combination rot / 2
  have ev := congrArg (fun Q : Polynomial ℚ => Q.eval (m : ℚ)) identity
  simp only [Polynomial.eval_mul,Polynomial.eval_C,ep, Polynomial.eval_neg,
    Polynomial.eval_comp (p := R),Polynomial.eval_X,q,Polynomial.eval_add,h,hR] at ev
  exact ev

end

end HXP2C3Aux

theorem P2C3.unitProof_P2C3 : P2C3.UNIT_P2C3 := by
  intro B W _ _ _ _ _ M cs χ hirr μ hμ ν hν X hX _ m
  rw [HXP2C3Aux.signed_line_sum cs ν hX (-(m : ℚ))]
  linear_combination ((-1 : ℚ)^Module.finrank ℝ X) *
    HXP2C3Aux.line_recursion cs χ hirr hμ ν hν hX m
