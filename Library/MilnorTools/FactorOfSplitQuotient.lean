/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.CompEqOfCommon
import all Library.MilnorTools.EqOfAbsOrdOfEqLength
public import Mathlib
public import Library.MilnorTools.TriangularOfRegions
public import Library.MilnorTools.RestrictedFlatSetEq
public import Library.MilnorTools.RootPositiveOrNegative

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Characteristic polynomials of restricted Coxeter arrangements: factors, regions and integral forms

HAND PROOF. For a flat `X` let `χ_X(t) = ∑ μ(X, Y) t^(dim Y)`, over the flats `Y ≤ X`.

(1) `exists_monic_quotient`: `χ_X` is monic of degree `dim X` and has the root 1. So `χ_X = (t - 1) q` with `q` monic.

(2) `mobius_cut_fiber_zero`: for a mirror `H` that does not contain `X` and a flat `Y`, `∑ μ(X, T) = 0` over the `T` with `T ∩ H = Y`. Else take such a `Y` of
largest dimension; the sum of `μ(X, ·)` over the interval above `Y` is 0, which is a contradiction. `mobius_signed_nonneg`: so `(-1)^(dim X - dim Y) μ(X, Y) ≥
0`, by induction, as the other flats of the fibre have one dimension more. So `χ_X` is not 0 at a negative number (`chiX_ne_zero_of_neg`).

(3) `factor_of_split_quotient`: if `q` splits over `ℚ`, its roots are rational and integral, so they are integers, and by (2) they are `≥ 0`. So `χ_X` is a
product of factors `t - e_i` with `e_i ≥ 0` integers. `factor_low`: this holds if `dim X ≤ 2`.

(4) `regions_on_interval` is Zaslavsky's theorem of the library for the mirrors through `Y`, restricted to `X`. If `dim X ≤ dim Y + 2` it gives twice the number
of the hyperplanes (`region_count_short`). `wall_convolution`: for a flat `H` of codimension 1 in `X`, `(1 - t) ∑_(Y ≤ H) χ_Y(-t) r(Y, X) = 2 (-1)^(dim X)
χ_X(t)`. Sort the sum by `U ∩ H`: its dimension is `dim U - 1` if `U` is not in `H`, and the sum of the `μ(X, U) t^(dim (U ∩ H))` is 0.

(5) `local_face_count`: the faces of the type of `X` that contain a given face of `Y` are as many as the local regions times the order of the stabilizer `W_X`:
each sign pattern occurs, and those with one pattern are one orbit of the free action of `W_X`.

(6) `labels_le_four`: in rank at least 5 each label of the diagram is at most 4. Let `a`, `b` have a label at least 5. By connectedness there is a neighbour
`c`, and two further nodes can be added one after the other. The vector `4 α_a + 3 α_b + 3 α_c + 2 α_d + α_e` would have negative norm, against the positive
form (`impossible`).

(7) `integral_form_of_labels`: the diagram is a forest, so scales 1 and `√2` can be chosen node by node such that the lattice of the scaled simple roots is
stable and has integral pairings. `all_roots`: so the set of the scaled roots is a reduced integral root system. A root that is a multiple of another one is `±`
it, because the integer `2t` has a square between 2 and 8.

FIDELITY. Support file: it states no printed result of a paper.
-/

namespace P53G

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "G₇" => F16.CoxeterMatrix.geometricForm M

local notation "a₇" => F16.simpleRoot

local notation "σ₇" => F16.CoxeterSystem.geometricRepresentation

local notation "V₇" => B →₀ ℝ

/-- Positive rescalings give integral Cartan entries and reduced root lines. -/
def WeylRoots (cs : CoxeterSystem M W) : Prop :=
  ∃ s : B → ℝ, (∀ i, 0 < s i) ∧ ∀ (w v : W) (i j : B),
    (∃ z : ℤ, 2 * G₇ (σ₇ cs w (a₇ i)) (σ₇ cs v (a₇ j)) * s j = (z : ℝ) * s i) ∧
    (∀ t : ℝ, t • (s i • σ₇ cs w (a₇ i)) = s j • σ₇ cs v (a₇ j) →
      t = 1 ∨ t = -1)

end P53G

namespace HXP53AAux

open F1 F16

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

omit [Fintype B] [DecidableEq B] [DecidableEq W] in
private theorem exists_bicolouring : Nonempty (F16.Bicolouring cs) := by
  obtain ⟨c, hc⟩ := F16.Glue.exists_bipartition cs
  refine ⟨⟨c, ?_⟩⟩
  intro i j hij
  by_cases h : i = j
  · subst j; rfl
  have hs : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    simpa only [hc i j h hij] using cs.simple_mul_simple_pow i j
  have hinv (k : B) : (cs.simple k)⁻¹ = cs.simple k :=
    inv_eq_of_mul_eq_one_left (by rw [← pow_two, cs.simple_sq])
  have hp : (cs.simple i * cs.simple j)⁻¹ = cs.simple i * cs.simple j :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hs)
  show cs.simple i * cs.simple j = cs.simple j * cs.simple i
  rw [← hp, mul_inv_rev, hinv, hinv]

omit [Fintype B] [DecidableEq B] [Fintype W] in
private theorem isFlat_inf_fix {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X)
    {w : W} (hw : cs.IsReflection w) : P2T1.IsFlat cs (X ⊓ PRINTBR.fixSp cs w) := by
  obtain ⟨A, hA, rfl⟩ := hX
  refine ⟨insert w A, ?_, by rw [Finset.iInf_insert, inf_comm]⟩
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact hw
  · exact hA u hu

omit [DecidableEq B] [DecidableEq W] in
private theorem finrank_inf_fix (X : Submodule ℝ (B →₀ ℝ)) {w : W} (hw : cs.IsReflection w)
    (hcut : ¬ X ≤ PRINTBR.fixSp cs w) :
    Module.finrank ℝ (X ⊓ PRINTBR.fixSp cs w : Submodule ℝ (B →₀ ℝ)) + 1 = Module.finrank ℝ X := by
  let H := PRINTBR.fixSp cs w
  have hCarter : F9.reflLength cs w + Module.finrank ℝ H = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs w
  have hlen : F9.reflLength cs w = 1 := F48.RlApi.reflLength_of_isReflection cs hw
  rw [hlen] at hCarter
  have hlt : X ⊓ H < X := lt_of_le_of_ne inf_le_left (fun he =>
    hcut (he ▸ (inf_le_right : X ⊓ H ≤ H)))
  have hupper := Submodule.finrank_lt_finrank_of_lt hlt
  have hsup := Submodule.finrank_mono (show X ⊔ H ≤ ⊤ from le_top)
  rw [finrank_top, Module.finrank_finsupp_self] at hsup
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq X H
  change Module.finrank ℝ (X ⊓ H : Submodule ℝ (B →₀ ℝ)) + 1 = Module.finrank ℝ X
  omega

/-- For a nonzero flat, removing the root `1` leaves a monic integer polynomial. -/
theorem exists_monic_quotient
    {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hne : X ≠ ⊥) :
    ∃ q : Polynomial ℤ, q.Monic ∧ q.natDegree = Module.finrank ℝ X - 1 ∧
      ∀ t : ℤ, P2T1.chiX cs μ X t = (t - 1) * q.eval t := by
  classical
  obtain ⟨χ⟩ := exists_bicolouring cs
  have hfinite : {Y : Submodule ℝ (B →₀ ℝ) | P2T1.IsFlat cs Y ∧ Y ≤ X}.Finite :=
    (HXP1FLMAux.flats_finite cs).subset (fun _ hY => hY.1)
  let p : Polynomial ℤ := ∑ Y ∈ hfinite.toFinset,
    Polynomial.C (μ X Y) * Polynomial.X ^ Module.finrank ℝ Y
  have heval (t : ℤ) : p.eval t = P2T1.chiX cs μ X t := by
    have hsum : P2T1.chiX cs μ X t = ∑ Y ∈ hfinite.toFinset, μ X Y * t ^ Module.finrank ℝ Y := by
      apply finsum_cond_eq_sum_of_cond_iff
      intro Y _
      exact hfinite.mem_toFinset.symm
    rw [hsum]
    simp [p, Polynomial.eval_finsetSum]
  have hle : p.natDegree ≤ Module.finrank ℝ X := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro Y hY
    have hYX := (hfinite.mem_toFinset.mp hY).2
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Submodule.finrank_mono hYX)
  have hcoeff : p.coeff (Module.finrank ℝ X) = 1 := by
    dsimp only [p]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem X
      (hfinite.mem_toFinset.mpr ⟨hX, le_rfl⟩)]
    · simp [hμ.1 X hX]
    · intro Y hY hYX
      have hlt := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (hfinite.mem_toFinset.mp hY).2 hYX)
      simp [hlt.ne']
  have hp : p.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hle hcoeff
  have hdegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle
    (by rw [hcoeff]; exact one_ne_zero)
  have hroot : p.IsRoot 1 := (heval 1).trans (HXP2T1AAux.HXP2T1Aux.chiX_one cs χ hμ hX hne)
  let q := p /ₘ (Polynomial.X - Polynomial.C (1 : ℤ))
  have hfactor : (Polynomial.X - Polynomial.C (1 : ℤ)) * q = p :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hmonic := Polynomial.monic_X_sub_C (1 : ℤ)
  have hq : q.Monic := hmonic.of_mul_monic_left (hfactor.symm ▸ hp)
  refine ⟨q, hq, ?_, ?_⟩
  · dsimp only [q]
    rw [Polynomial.natDegree_divByMonic p hmonic, Polynomial.natDegree_X_sub_C, hdegree]
  · intro t
    rw [← heval, ← hfactor]
    simp

omit [DecidableEq B] [Fintype W] in
open Classical in
/-- Meeting with a reflecting hyperplane that cuts `X` gives zero total Möbius weight on each fiber. -/
private theorem mobius_cut_fiber_zero
    {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) {w : W} (hw : cs.IsReflection w)
    (hcut : ¬ X ≤ PRINTBR.fixSp cs w)
    (flats : Finset (Submodule ℝ (B →₀ ℝ)))
    (hmem : ∀ {T}, T ∈ flats ↔ P2T1.IsFlat cs T ∧ T ≤ X)
    {Y : Submodule ℝ (B →₀ ℝ)} (hY : Y ∈ flats) (hYH : Y ≤ PRINTBR.fixSp cs w) :
    (∑ T ∈ flats.filter (fun T => T ⊓ PRINTBR.fixSp cs w = Y), μ X T) = 0 := by
  classical
  let H := PRINTBR.fixSp cs w
  let cutFlats := flats.filter (fun T => T ≤ H)
  let meetCut (T : Submodule ℝ (B →₀ ℝ)) := T ⊓ H
  let weight (Z : Submodule ℝ (B →₀ ℝ)) := ∑ T ∈ flats.filter (fun T => meetCut T = Z), μ X T
  have hmeet (T : Submodule ℝ (B →₀ ℝ)) (hT : T ∈ flats) : meetCut T ∈ cutFlats := by
    obtain ⟨hTf, hTX⟩ := hmem.mp hT
    exact Finset.mem_filter.mpr ⟨hmem.mpr ⟨isFlat_inf_fix cs hTf hw, inf_le_left.trans hTX⟩, inf_le_right⟩
  have hsum (Z : Submodule ℝ (B →₀ ℝ)) (hZ : Z ∈ cutFlats) :
      (∑ S ∈ cutFlats.filter (fun S => Z ≤ S), weight S) = 0 := by
    obtain ⟨hZmem, hZH⟩ := Finset.mem_filter.mp hZ
    obtain ⟨hZf, hZX⟩ := hmem.mp hZmem
    have hne : Z ≠ X := fun he => hcut (he ▸ hZH)
    have hfilter :
        flats.filter (fun T => meetCut T ∈ cutFlats.filter (fun S => Z ≤ S)) =
          flats.filter (fun T => Z ≤ T) := by
      ext T
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hT, _, hle⟩
        exact ⟨hT, hle.trans inf_le_left⟩
      · rintro ⟨hT, hle⟩
        exact ⟨hT, hmeet T hT, le_inf hle hZH⟩
    have hinterval (T : Submodule ℝ (B →₀ ℝ)) :
        (P2T1.IsFlat cs T ∧ Z ≤ T ∧ T ≤ X) ↔ T ∈ flats.filter (fun T => Z ≤ T) := by
      rw [Finset.mem_filter, hmem]
      tauto
    calc
      _ = ∑ T ∈ flats.filter (fun T => meetCut T ∈ cutFlats.filter (fun S => Z ≤ S)), μ X T :=
        Finset.sum_fiberwise_eq_sum_filter _ _ _ _
      _ = ∑ T ∈ flats.filter (fun T => Z ≤ T), μ X T := by rw [hfilter]
      _ = 0 := (finsum_cond_eq_sum_of_cond_iff (μ X) (fun {T} _ => hinterval T)).symm.trans
        (hμ.2 X Z hX hZf hZX hne)
  change weight Y = 0
  by_contra hbad
  let nonzero := cutFlats.filter (fun Z => weight Z ≠ 0)
  have hYmem : Y ∈ cutFlats := Finset.mem_filter.mpr ⟨hY, hYH⟩
  obtain ⟨Z, hZ, hmax⟩ := Finset.exists_max_image nonzero (fun T => Module.finrank ℝ T)
    ⟨Y, Finset.mem_filter.mpr ⟨hYmem, hbad⟩⟩
  obtain ⟨hZmem, hZnz⟩ := Finset.mem_filter.mp hZ
  have hsingle : (∑ T ∈ cutFlats.filter (fun T => Z ≤ T), weight T) = weight Z := by
    apply Finset.sum_eq_single_of_mem Z (Finset.mem_filter.mpr ⟨hZmem, le_rfl⟩)
    intro T hT hne
    obtain ⟨hTmem, hZT⟩ := Finset.mem_filter.mp hT
    by_contra hTnz
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hZT hne.symm)
    exact (not_le_of_gt hlt) (hmax T (Finset.mem_filter.mpr ⟨hTmem, hTnz⟩))
  exact hZnz (hsingle.symm.trans (hsum Z hZmem))

/-- The sign of the Möbius weight is controlled by the codimension in `X`. -/
private theorem mobius_signed_nonneg
    {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X Y : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hY : P2T1.IsFlat cs Y) (hYX : Y ≤ X) :
    0 ≤ (-1 : ℤ) ^ (Module.finrank ℝ X - Module.finrank ℝ Y) * μ X Y := by
  classical
  have hfinite : {T : Submodule ℝ (B →₀ ℝ) | P2T1.IsFlat cs T ∧ T ≤ X}.Finite :=
    (HXP1FLMAux.flats_finite cs).subset (fun _ hT => hT.1)
  let flats := hfinite.toFinset
  have hmem {T : Submodule ℝ (B →₀ ℝ)} : T ∈ flats ↔ P2T1.IsFlat cs T ∧ T ≤ X := hfinite.mem_toFinset
  suffices h : ∀ k : ℕ, ∀ Z ∈ flats, Module.finrank ℝ X - Module.finrank ℝ Z = k →
      0 ≤ (-1 : ℤ) ^ k * μ X Z from h _ Y (hmem.mpr ⟨hY, hYX⟩) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Z hZ hk
    by_cases hZXeq : Z = X
    · subst Z
      have hk0 : k = 0 := by omega
      simp [hk0, hμ.1 X hX]
    obtain ⟨hZf, hZX⟩ := hmem.mp hZ
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hZX hZXeq)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨A, hA, hZeq⟩ := hZf
    obtain ⟨w, hwA, hcut⟩ : ∃ w ∈ A, ¬ X ≤ PRINTBR.fixSp cs w := by
      by_contra! h
      apply hZXeq
      refine le_antisymm hZX ?_
      rw [hZeq]
      exact le_iInf fun w => le_iInf fun hw => h w hw
    have hw := hA w hwA
    let H := PRINTBR.fixSp cs w
    have hZH : Z ≤ H := by
      rw [hZeq]
      exact iInf₂_le w hwA
    let fiber := flats.filter (fun T => T ⊓ H = Z)
    have hZfiber : Z ∈ fiber := Finset.mem_filter.mpr ⟨hZ, inf_eq_left.mpr hZH⟩
    have hzero : (∑ T ∈ fiber, μ X T) = 0 := mobius_cut_fiber_zero cs hμ hX hw hcut flats hmem hZ hZH
    rw [← Finset.sum_erase_add _ _ hZfiber] at hzero
    have hdiag : μ X Z = -∑ T ∈ fiber.erase Z, μ X T := by omega
    have hsign : 0 ≤ ∑ T ∈ fiber.erase Z, (-1 : ℤ) ^ j * μ X T := by
      apply Finset.sum_nonneg
      intro T hT
      obtain ⟨hne, ht⟩ := Finset.mem_erase.mp hT
      obtain ⟨hTmem, hTZ⟩ := Finset.mem_filter.mp ht
      have hn : ¬ T ≤ H := fun hh => hne ((inf_eq_left.mpr hh).symm.trans hTZ)
      have hcutDim := finrank_inf_fix cs T hw hn
      change Module.finrank ℝ (T ⊓ H : Submodule ℝ (B →₀ ℝ)) + 1 = Module.finrank ℝ T at hcutDim
      rw [hTZ] at hcutDim
      have hTX := Submodule.finrank_mono (hmem.mp hTmem).2
      exact ih j (Nat.lt_succ_self j) T hTmem (by omega)
    rw [hdiag, pow_succ]
    calc
      _ ≤ ∑ T ∈ fiber.erase Z, (-1 : ℤ) ^ j * μ X T := hsign
      _ = _ := by rw [← Finset.mul_sum]; ring

theorem chiX_ne_zero_of_neg
    {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) {t : ℤ} (ht : t < 0) :
    P2T1.chiX cs μ X t ≠ 0 := by
  classical
  have hfinite : {Y : Submodule ℝ (B →₀ ℝ) | P2T1.IsFlat cs Y ∧ Y ≤ X}.Finite :=
    (HXP1FLMAux.flats_finite cs).subset (fun _ hY => hY.1)
  let d := Module.finrank ℝ X
  have hfactor (Y : Submodule ℝ (B →₀ ℝ)) (hYX : Y ≤ X) :
      (-1 : ℤ) ^ d * t ^ Module.finrank ℝ Y =
        (-1 : ℤ) ^ (d - Module.finrank ℝ Y) * (-t) ^ Module.finrank ℝ Y := by
    have he : d - Module.finrank ℝ Y + Module.finrank ℝ Y = d :=
      Nat.sub_add_cancel (Submodule.finrank_mono hYX)
    conv_lhs => rw [← he]
    rw [pow_add, mul_assoc, ← mul_pow, neg_one_mul]
  have hsum : P2T1.chiX cs μ X t = ∑ Y ∈ hfinite.toFinset, μ X Y * t ^ Module.finrank ℝ Y := by
    apply finsum_cond_eq_sum_of_cond_iff
    intro Y _
    exact hfinite.mem_toFinset.symm
  have hpos : 0 < (-1 : ℤ) ^ d * P2T1.chiX cs μ X t := by
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_pos'
    · intro Y hY
      obtain ⟨hYf, hYX⟩ := hfinite.mem_toFinset.mp hY
      calc
        _ ≤ ((-1 : ℤ) ^ (d - Module.finrank ℝ Y) * μ X Y) * (-t) ^ Module.finrank ℝ Y :=
          mul_nonneg (mobius_signed_nonneg cs hμ hX hYf hYX) (pow_nonneg (by omega) _)
        _ = μ X Y * ((-1 : ℤ) ^ (d - Module.finrank ℝ Y) * (-t) ^ Module.finrank ℝ Y) := by ring
        _ = _ := by rw [← hfactor Y hYX]; ring
    · refine ⟨X, hfinite.mem_toFinset.mpr ⟨hX, le_rfl⟩, ?_⟩
      change 0 < (-1 : ℤ) ^ d * (μ X X * t ^ d)
      rw [hμ.1 X hX, one_mul, ← mul_pow, neg_one_mul]
      exact pow_pos (by omega) _
  intro hz
  rw [hz, mul_zero] at hpos
  exact (lt_irrefl 0) hpos

private theorem indexed_nat_factors (s : Multiset ℤ) (hs : ∀ z ∈ s, ∃ n : ℕ, (n : ℤ) = z) :
    ∃ e : Fin s.card → ℕ,
      (s.map (fun z => Polynomial.X - Polynomial.C z)).prod =
        ∏ i, (Polynomial.X - Polynomial.C (e i : ℤ)) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.card_zero]
    refine ⟨Fin.elim0, ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, Fin.prod_univ_zero]
  | cons z s ih =>
    obtain ⟨n, hn⟩ := hs z (Multiset.mem_cons_self z s)
    obtain ⟨e, he⟩ := ih (fun a ha => hs a (Multiset.mem_cons_of_mem ha))
    rw [Multiset.card_cons]
    refine ⟨Fin.cons n e, ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [he, ← hn]

theorem factor_of_nat_roots {q : Polynomial ℤ} (hq : q.Monic)
    (hroot : ∀ z : ℂ, (q.map (Int.castRingHom ℂ)).IsRoot z → ∃ n : ℕ, (n : ℂ) = z) :
    ∃ e : Fin q.natDegree → ℕ, q = ∏ i, (Polynomial.X - Polynomial.C (e i : ℤ)) := by
  let i : ℤ →+* ℂ := Int.castRingHom ℂ
  have hi : Function.Injective i := Int.cast_injective
  have hsplit : q.Splits := (IsAlgClosed.splits (q.map i)).of_splits_map_of_injective hi (by
    intro z hz
    obtain ⟨n, hn⟩ := hroot z (Polynomial.isRoot_of_mem_roots hz)
    exact ⟨(n : ℤ), by simpa [i] using hn⟩)
  have hnat (z : ℤ) (hz : z ∈ q.roots) : ∃ n : ℕ, (n : ℤ) = z := by
    have hz' := (Polynomial.isRoot_of_mem_roots hz).map i
    obtain ⟨n, hn⟩ := hroot (i z) hz'
    exact ⟨n, hi (by simpa [i] using hn)⟩
  obtain ⟨e, he⟩ := indexed_nat_factors q.roots hnat
  rw [hsplit.natDegree_eq_card_roots]
  exact ⟨e, (hsplit.eq_prod_roots_of_monic hq).trans he⟩

open Classical

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)

/-- Rational splitting remains an alternative criterion at a single flat. -/
theorem factor_of_split_quotient
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : 𝒮} (hX : P2T1.IsFlat cs X) (hdim : 1 ≤ Module.finrank ℝ X)
    {q : Polynomial ℤ} (hq : q.Monic) (hqdegree : q.natDegree = Module.finrank ℝ X - 1)
    (hqeval : ∀ t : ℤ, P2T1.chiX cs μ X t = (t - 1) * q.eval t)
    (hsplit : (q.map (algebraMap ℤ ℚ)).Splits) :
    ∃ e : Fin (Module.finrank ℝ X) → ℕ, ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i, (t - (e i : ℤ)) := by
  suffices h : ∃ e : Fin (Module.finrank ℝ X - 1) → ℕ,
      q = ∏ i, (Polynomial.X - Polynomial.C (e i : ℤ)) by
    obtain ⟨e, he⟩ := h
    have hd : Module.finrank ℝ X - 1 + 1 = Module.finrank ℝ X := by omega
    rw [← hd]
    refine ⟨Fin.cons 1 e, fun t => ?_⟩
    rw [Fin.prod_univ_succ, hqeval t, he]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_one, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← hqdegree]
  apply factor_of_nat_roots hq
  suffices h : ∀ z : ℂ, (q.map (Int.castRingHom ℂ)).IsRoot z → ∃ a : ℤ, (a : ℂ) = z by
    intro z hz
    obtain ⟨a, ha⟩ := h z hz
    have haRoot : q.IsRoot a := by
      apply Polynomial.IsRoot.of_map (f := Int.castRingHom ℂ) _ Int.cast_injective
      change (q.map (Int.castRingHom ℂ)).IsRoot (a : ℂ)
      rwa [ha]
    have haNonneg : 0 ≤ a := by
      by_contra! haNeg
      exact chiX_ne_zero_of_neg cs hμ hX haNeg (by rw [hqeval a, haRoot.eq_zero, mul_zero])
    exact ⟨a.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg haNonneg, ha]⟩
  intro z hz
  have hmap : (q.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) = q.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ, algebraMap_int_eq]
  have hzC : ((q.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)).IsRoot z := by rwa [hmap]
  have hzInt : IsIntegral ℤ z := by
    refine ⟨q, hq, ?_⟩
    rw [algebraMap_int_eq, ← Polynomial.eval_map]
    exact hz.eq_zero
  exact hzInt.mem_range_ratCast_iff.mp
    (hsplit.mem_range_of_isRoot (hq.map (algebraMap ℤ ℚ)).ne_zero hzC)

local notation "dim" => Module.finrank ℝ

/-- In dimensions one and two the monic quotient has degree at most one. -/
theorem factor_low {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : 𝒮} (hX : P2T1.IsFlat cs X) (hd : dim X ≤ 2) :
    ∃ e : Fin (dim X) → ℕ, ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i, (t - (e i : ℤ)) := by
  by_cases hz : X = ⊥
  · subst X
    obtain ⟨χ⟩ := exists_bicolouring cs
    rw [finrank_bot]
    exact ⟨Fin.elim0, fun t => by simp [HXP2T1AAux.HXP2T1Aux.chiX_bot cs χ hμ]⟩
  have hn : dim X ≠ 0 := mt Submodule.finrank_eq_zero.mp hz
  obtain ⟨q, hm, hdeg, he⟩ := exists_monic_quotient cs hμ hX hz
  apply factor_of_split_quotient cs hμ hX (by omega) hm hdeg he
  exact Polynomial.Splits.of_natDegree_le_one
    ((Polynomial.natDegree_map_le).trans (by omega))

omit [Fintype B] [DecidableEq B] [Fintype W] in
private theorem meet_flat {U V : 𝒮} (hU : P2T1.IsFlat cs U) (hV : P2T1.IsFlat cs V) :
    P2T1.IsFlat cs (U ⊓ V) := by
  obtain ⟨A, ha, rfl⟩ := hU
  obtain ⟨D, hd, rfl⟩ := hV
  refine ⟨A ∪ D, ?_, by rw [Finset.iInf_union]⟩
  intro w hw
  exact (Finset.mem_union.mp hw).elim (ha w) (hd w)

omit [DecidableEq B] in
/-- Expand a function on a finite set of subspaces in upper interval indicators. -/
private theorem expand_on (F : Finset 𝒮) (f : 𝒮 → ℤ) :
    ∃ c : 𝒮 → ℤ, ∀ U ∈ F, f U = ∑ Y ∈ F, if Y ≤ U then c Y else 0 := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hn : F.Nonempty
    · obtain ⟨T, ht, hm⟩ := Finset.exists_max_image F (fun U => Module.finrank ℝ U) hn
      obtain ⟨c, hc⟩ := ih (F.erase T) (Finset.erase_ssubset ht)
      let b := f T - ∑ Y ∈ F.erase T, if Y ≤ T then c Y else 0
      refine ⟨fun Y => if Y = T then b else c Y, ?_⟩
      intro U hu
      rw [← Finset.sum_erase_add _ _ ht]
      have he : (∑ Y ∈ F.erase T, if Y ≤ U then (if Y = T then b else c Y) else 0) =
          ∑ Y ∈ F.erase T, if Y ≤ U then c Y else 0 := by
        apply Finset.sum_congr rfl
        intro Y hy
        rw [ite_eq_right (Finset.mem_erase.mp hy).1]
      rw [he]
      simp only
      by_cases heq : U = T
      · subst U
        rw [ite_eq_left le_rfl]
        dsimp [b]
        ring
      · have hnt : ¬ T ≤ U := fun h =>
          heq (Submodule.eq_of_le_of_finrank_le h (hm U hu)).symm
        rw [ite_eq_right hnt, add_zero]
        exact hc U (Finset.mem_erase.mpr ⟨heq, hu⟩)
    · exact ⟨0, fun U hu => (hn ⟨U, hu⟩).elim⟩

omit [Fintype B] [DecidableEq B] in
private theorem sum_expansion (F G : Finset 𝒮) (f c : 𝒮 → ℤ)
    (hc : ∀ U ∈ F, f U = ∑ Y ∈ F, if Y ≤ U then c Y else 0)
    (p : 𝒮 → 𝒮) (hp : ∀ U ∈ G, p U ∈ F) (m : 𝒮 → ℤ) :
    ∑ U ∈ G, m U * f (p U) =
      ∑ Y ∈ F, (∑ U ∈ G with Y ≤ p U, m U) * c Y := by
  calc
    _ = ∑ U ∈ G, ∑ Y ∈ F, m U * (if Y ≤ p U then c Y else 0) := by
      apply Finset.sum_congr rfl
      intro U hu
      rw [hc _ (hp U hu), Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro Y _
      rw [Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro U _
      split <;> simp

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem upper_weight
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ)
    {H : 𝒮} (hH : P2T1.IsFlat cs H)
    (G : Finset 𝒮) (hG : ∀ {U}, U ∈ G ↔ P2T1.IsFlat cs U ∧ U ≤ H)
    {Z : 𝒮} (hZ : P2T1.IsFlat cs Z) :
    (∑ U ∈ G with Z ≤ U, μ H U) = if Z = H then 1 else 0 := by
  by_cases he : Z = H
  · subst Z
    rw [ite_eq_left rfl, Finset.sum_eq_single_of_mem H
      (Finset.mem_filter.mpr ⟨hG.mpr ⟨hH, le_rfl⟩, le_rfl⟩), hμ.1 H hH]
    intro U hu hne
    obtain ⟨hu, hle⟩ := Finset.mem_filter.mp hu
    exact (hne (le_antisymm (hG.mp hu).2 hle)).elim
  rw [ite_eq_right he]
  by_cases hz : Z ≤ H
  · have h := hμ.2 H Z hH hZ hz he
    have hm (U : 𝒮) : (P2T1.IsFlat cs U ∧ Z ≤ U ∧ U ≤ H) ↔ U ∈ G.filter (Z ≤ ·) := by
      rw [Finset.mem_filter, hG]
      tauto
    rwa [finsum_cond_eq_sum_of_cond_iff _ (fun {U} _ => hm U)] at h
  · apply Finset.sum_eq_zero
    intro U hu
    obtain ⟨hu, hle⟩ := Finset.mem_filter.mp hu
    exact (hz (hle.trans (hG.mp hu).2)).elim

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem chi_as_coeff
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : 𝒮} (F : Finset 𝒮) (hF : ∀ {U}, U ∈ F ↔ P2T1.IsFlat cs U ∧ U ≤ X)
    (t : ℤ) (c : 𝒮 → ℤ)
    (hc : ∀ U ∈ F, t ^ Module.finrank ℝ U = ∑ Y ∈ F, if Y ≤ U then c Y else 0)
    {H : 𝒮} (hH : H ∈ F) :
    P2T1.chiX cs μ H t = c H := by
  let G := F.filter (· ≤ H)
  have hg {U} : U ∈ G ↔ P2T1.IsFlat cs U ∧ U ≤ H := by
    rw [show G = F.filter (· ≤ H) from rfl, Finset.mem_filter, hF]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (hF.mp hH).2⟩, h.2⟩⟩
  unfold P2T1.chiX
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {_} _ => hg.symm)]
  have h := sum_expansion F G (fun U => t ^ Module.finrank ℝ U) c hc id
    (fun _ hu => (Finset.mem_filter.mp hu).1) (μ H)
  simp only [id_eq] at h
  rw [h, Finset.sum_eq_single_of_mem H hH]
  · rw [upper_weight cs hμ (hF.mp hH).1 G hg (hF.mp hH).1, ite_eq_left rfl, one_mul]
  · intro Y hy hne
    rw [upper_weight cs hμ (hF.mp hH).1 G hg (hF.mp hy).1, ite_eq_right hne, zero_mul]

omit [DecidableEq B] in
/-- Zaslavsky's formula on [Y,X]. Indexing the arrangement by pairs (group
element, simple generator) allows repeated equations without choosing roots. -/
theorem regions_on_interval {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X Y : 𝒮} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (F : Finset 𝒮) (hF : ∀ {U}, U ∈ F ↔ P2T1.IsFlat cs U ∧ U ≤ X) :
    (P1FLM.rXY cs Y X : ℤ) = (-1) ^ dim X *
      ∑ U ∈ F with Y ≤ U, μ X U * (-1) ^ dim U := by
  let β (p : W × B) := F16.CoxeterSystem.geometricRepresentation cs p.1 (F16.simpleRoot p.2)
  let s (p : W × B) := p.1 * cs.simple p.2 * p.1⁻¹
  let a (p : W × B) : Module.Dual ℝ (B →₀ ℝ) := F16.CoxeterMatrix.geometricForm M (β p)
  let S := HKZC.loc a Y
  have hker (p : W × B) : LinearMap.ker (a p) = PRINTBR.fixSp cs (s p) := by
    ext x
    rw [LinearMap.mem_ker]
    exact (HXP2CFACEAux.mem_fixSp_conj cs p.1 p.2 x).symm
  have hflat {U : 𝒮} : HKZC.IsFlatA X a S U ↔ P2T1.IsFlat cs U ∧ U ≤ X ∧ Y ≤ U := by
    constructor
    · rintro ⟨T, ht, rfl⟩
      refine ⟨meet_flat cs hX ?_, inf_le_left, le_inf hYX
        (le_iInf fun p => le_iInf fun hp => ht p hp)⟩
      refine ⟨T.image s, ?_, ?_⟩
      · intro w hw
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw
        exact ⟨p.1, p.2, rfl⟩
      · ext x
        simp only [Submodule.mem_iInf, hker]
        constructor
        · intro hx w hw
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
          exact hx p hp
        · intro hx p hp
          exact hx _ (Finset.mem_image_of_mem s hp)
    · rintro ⟨⟨A, ha, he⟩, hux, hyu⟩
      let T := Finset.univ.filter fun p => U ≤ LinearMap.ker (a p)
      refine ⟨T, fun p hp => hyu.trans (Finset.mem_filter.mp hp).2, le_antisymm
        (le_inf hux (le_iInf fun p => le_iInf fun hp => (Finset.mem_filter.mp hp).2)) ?_⟩
      conv_rhs => rw [he]
      refine le_iInf fun w => le_iInf fun hw => ?_
      obtain ⟨g, i, rfl⟩ := ha w hw
      have hm : (g, i) ∈ T := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hker, he]
        exact iInf₂_le _ hw
      exact inf_le_right.trans ((iInf₂_le (g, i) hm).trans (hker (g, i)).le)
  have hm : HKZC.IsMobA X a S μ := by
    refine ⟨fun U hu => hμ.1 U (hflat.mp hu).1, ?_⟩
    intro U V hu hv hvu hne
    obtain ⟨huf, hux, _⟩ := hflat.mp hu
    obtain ⟨hvf, _, hyv⟩ := hflat.mp hv
    have heq : {Z | HKZC.IsFlatA X a S Z ∧ V ≤ Z ∧ Z ≤ U} =
        {Z | P2T1.IsFlat cs Z ∧ V ≤ Z ∧ Z ≤ U} := by
      ext Z
      simp only [Set.mem_ofPred_eq, hflat]
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, h.2.2.trans hux, hyv.trans h.2.1⟩, h.2⟩⟩
    exact (finsum_mem_congr heq (fun _ _ => rfl)).trans (hμ.2 U V huf hvf hvu hne)
  have hcut (p : W × B) : HKZC.CutsA X a S p ↔ P1FLM.CutsXY cs Y X (β p) := by
    have hr : β p ∈ F16.roots cs := ⟨p.1, p.2, rfl⟩
    rw [P1FLM.CutsXY, and_iff_right hr]
    change (Y ≤ LinearMap.ker (a p) ∧ ¬ X ≤ LinearMap.ker (a p)) ↔ _
    simp only [IsConcreteLE.le_iff, LinearMap.mem_ker]
    rfl
  have hregions : P1FLM.rXY cs Y X = HKZC.rA X a S := by
    unfold P1FLM.rXY HKZC.rA
    refine Set.ncard_congr (fun f _ p => f (β p)) ?_ ?_ ?_
    · rintro f ⟨x, hx, hreg, hf⟩
      refine ⟨x, hx, fun p hp => hreg _ ((hcut p).mp hp), ?_⟩
      intro p
      dsimp only
      rw [hf, hcut]
    · rintro f g ⟨x, _, _, hf⟩ ⟨z, _, _, hg⟩ he
      funext b
      by_cases hb : b ∈ F16.roots cs
      · obtain ⟨w, i, rfl⟩ := hb
        exact congrFun he (w,i)
      · have hh : ¬P1FLM.CutsXY cs Y X b := fun h => hb h.1
        simp only [hf, hg, hh, ite_false]
    · rintro f ⟨x, hx, hreg, hf⟩
      let g (b : B →₀ ℝ) := if P1FLM.CutsXY cs Y X b then
          SignType.sign (F16.CoxeterMatrix.geometricForm M b x) else 0
      have hg : g ∈ P1FLM.regionSignsXY cs Y X := by
        refine ⟨x, hx, ?_, fun _ => rfl⟩
        intro b hb
        obtain ⟨w, i, rfl⟩ := hb.1
        exact hreg (w,i) ((hcut (w,i)).mpr hb)
      refine ⟨g, hg, ?_⟩
      funext p
      rw [hf, hcut]
  rw [hregions, HKZC.unitProof_ZASLP _ _ X a S μ hm]
  unfold HKZC.chiA
  congr 1
  apply finsum_cond_eq_sum_of_cond_iff
  intro U _
  rw [hflat, Finset.mem_filter, hF, and_assoc]

omit [Fintype W] [DecidableEq W] [DecidableEq B] in
private theorem powers_on_flats {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : 𝒮} (F : Finset 𝒮) (hF : ∀ {U}, U ∈ F ↔ P2T1.IsFlat cs U ∧ U ≤ X)
    (t : ℤ) (U : 𝒮) (hu : U ∈ F) :
    t ^ dim U = ∑ Y ∈ F, if Y ≤ U then P2T1.chiX cs μ Y t else 0 := by
  obtain ⟨c, hc⟩ := expand_on F (fun Z => t ^ dim Z)
  refine (hc U hu).trans (Finset.sum_congr rfl ?_)
  intro Y hy
  rw [chi_as_coeff cs hμ F hF t c hc hy]

omit [DecidableEq B] in
/-- The part of the region convolution supported on a single wall.
The region counts belong to the larger arrangement on X. -/
theorem wall_convolution {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X H : 𝒮} (hX : P2T1.IsFlat cs X) (hH : P2T1.IsFlat cs H) (hle : H ≤ X)
    (hd : dim H + 1 = dim X)
    (F : Finset 𝒮) (hF : ∀ {U}, U ∈ F ↔ P2T1.IsFlat cs U ∧ U ≤ X) (t : ℤ) :
    (1 - t) * (∑ Y ∈ F with Y ≤ H, P2T1.chiX cs μ Y (-t) * (P1FLM.rXY cs Y X : ℤ)) =
      2 * ((-1) ^ dim X * P2T1.chiX cs μ X t) := by
  have hne : H ≠ X := by rintro rfl; omega
  have hp (U : 𝒮) (hu : U ∈ F) : U ⊓ H ∈ F :=
    hF.mpr ⟨meet_flat cs (hF.mp hu).1 hH, inf_le_left.trans (hF.mp hu).2⟩
  have hpush (m : 𝒮 → ℤ) (z : ℤ) :
      (∑ U ∈ F, m U * z ^ dim (U ⊓ H : 𝒮)) =
        ∑ Y ∈ F with Y ≤ H, (∑ U ∈ F with Y ≤ U, m U) * P2T1.chiX cs μ Y z := by
    rw [sum_expansion F F (fun U => z ^ dim U) (fun Y => P2T1.chiX cs μ Y z)
        (powers_on_flats cs hμ F hF z) (· ⊓ H) hp m, Finset.sum_filter (s := F) (p := (· ≤ H))]
    apply Finset.sum_congr rfl
    intro Y hy
    by_cases hh : Y ≤ H
    · simp only [le_inf_iff, hh, and_true, ite_true]
    · simp only [le_inf_iff, hh, and_false, Finset.filter_false, Finset.sum_empty, zero_mul, ite_false]
  have hz : (∑ U ∈ F, μ X U * t ^ dim (U ⊓ H : 𝒮)) = 0 := by
    rw [hpush]
    apply Finset.sum_eq_zero
    intro Y hy
    obtain ⟨hy, hyh⟩ := Finset.mem_filter.mp hy
    have hn : Y ≠ X := fun he => hne (le_antisymm hle (he ▸ hyh))
    rw [upper_weight cs hμ hX F hF (hF.mp hy).1, ite_eq_right hn, zero_mul]
  have hs : (∑ Y ∈ F with Y ≤ H, P2T1.chiX cs μ Y (-t) * (P1FLM.rXY cs Y X : ℤ)) =
      (-1) ^ dim X * ∑ U ∈ F, μ X U * (-1) ^ dim U * (-t) ^ dim (U ⊓ H : 𝒮) := by
    rw [hpush (fun U => μ X U * (-1) ^ dim U) (-t), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Y hy
    rw [regions_on_interval cs hμ hX (hF.mp (Finset.mem_filter.mp hy).1).2 F hF]
    ring
  have he : (1 - t) * (∑ U ∈ F, μ X U * (-1) ^ dim U * (-t) ^ dim (U ⊓ H : 𝒮)) +
      (1 + t) * (∑ U ∈ F, μ X U * t ^ dim (U ⊓ H : 𝒮)) =
      2 * P2T1.chiX cs μ X t := by
    unfold P2T1.chiX
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {_} _ => hF.symm)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro U hu
    have hf (j : ℕ) : (-1 : ℤ) ^ j * (-t) ^ j = t ^ j := by
      rw [← mul_pow, neg_one_mul, neg_neg]
    by_cases h : U ≤ H
    · rw [inf_eq_left.mpr h, mul_assoc (μ X U), hf]
      ring
    · have heq : U ⊔ H = X := by
        have hlt : H < U ⊔ H := lt_of_le_of_ne le_sup_right
          (fun e => h (le_sup_left.trans e.ge))
        have hr := Submodule.finrank_lt_finrank_of_lt hlt
        exact Submodule.eq_of_le_of_finrank_le (sup_le (hF.mp hu).2 hle) (by omega)
      have hr := Submodule.finrank_sup_add_finrank_inf_eq U H
      rw [heq] at hr
      have hr' : dim U = dim (U ⊓ H : 𝒮) + 1 := by omega
      rw [hr', pow_succ, pow_succ t, mul_assoc (μ X U), mul_right_comm _ (-1 : ℤ), hf]
      ring
  rw [hz, mul_zero, add_zero] at he
  rw [hs, mul_left_comm (1 - t), he]
  ring

omit [DecidableEq B] [DecidableEq W] [Fintype W] in
private theorem cover_weight
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X H : 𝒮} (hX : P2T1.IsFlat cs X) (hH : P2T1.IsFlat cs H) (hle : H ≤ X)
    (hd : Module.finrank ℝ H + 1 = Module.finrank ℝ X) : μ X H = -1 := by
  have hne : H ≠ X := by rintro rfl; omega
  have hmem (U : 𝒮) : (P2T1.IsFlat cs U ∧ H ≤ U ∧ U ≤ X) ↔ U ∈ ({H, X} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hHU, hUX⟩
      by_contra! h
      have h1 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hHU h.1.symm)
      have h2 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hUX h.2)
      omega
    · rintro (rfl | rfl)
      · exact ⟨hH, le_rfl, hle⟩
      · exact ⟨hX, hle, le_rfl⟩
  have h := hμ.2 X H hX hH hle hne
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {U} _ => hmem U)] at h
  simp [hne, hμ.1 X hX] at h
  omega

omit [DecidableEq B] in
/-- An interval of rank one or two has twice as many chambers as walls. -/
theorem region_count_short {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X Y : 𝒮} (hX : P2T1.IsFlat cs X) (hY : P2T1.IsFlat cs Y) (hlt : Y < X)
    (hr : dim X ≤ dim Y + 2)
    (A : Finset 𝒮) (hA : ∀ {L}, L ∈ A ↔ P2T1.IsFlat cs L ∧ L ≤ X ∧ dim L + 1 = dim X) :
    (P1FLM.rXY cs Y X : ℤ) = 2 * ((A.filter (Y ≤ ·)).card : ℤ) := by
  have hfin : {U : 𝒮 | P2T1.IsFlat cs U ∧ U ≤ X}.Finite :=
    (HXP1FLMAux.flats_finite cs).subset (fun _ hu => hu.1)
  let F := hfin.toFinset
  have hF {U} : U ∈ F ↔ P2T1.IsFlat cs U ∧ U ≤ X := hfin.mem_toFinset
  let I := F.filter (Y ≤ ·)
  have hI {U} : U ∈ I ↔ P2T1.IsFlat cs U ∧ Y ≤ U ∧ U ≤ X := by
    dsimp only [I]
    rw [Finset.mem_filter, hF]
    tauto
  have hz : (∑ U ∈ I, μ X U) = 0 := by
    have h := hμ.2 X Y hX hY hlt.le hlt.ne
    rwa [finsum_cond_eq_sum_of_cond_iff _ (fun {_} _ => hI.symm)] at h
  have hw : A.filter (Y ≤ ·) = I.filter (fun U : 𝒮 => dim U + 1 = dim X) := by
    ext U
    rw [Finset.mem_filter, hA, Finset.mem_filter, hI]
    tauto
  rw [regions_on_interval cs hμ hX hlt.le F hF, hw]
  calc
    _ = ∑ U ∈ I, (μ X U + if dim U + 1 = dim X then 2 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U hu
      obtain ⟨huf, hyu, hux⟩ := hI.mp hu
      have h₁ := Submodule.finrank_mono hyu
      have h₂ := Submodule.finrank_mono hux
      have he : (-1 : ℤ) ^ dim U * (-1) ^ dim U = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      by_cases h : dim U + 1 = dim X
      · rw [ite_eq_left h, cover_weight cs hμ hX huf hux h, ← h, pow_succ]
        linear_combination he
      rw [ite_eq_right h, add_zero, mul_left_comm]
      rcases (show dim X = dim U ∨ dim X = dim U + 2 by omega) with hh | hh
      · rw [hh, he, mul_one]
      · rw [hh, pow_add, show (-1 : ℤ) ^ 2 = 1 by norm_num, mul_one, he, mul_one]
    _ = _ := by rw [Finset.sum_add_distrib, hz, zero_add, ← Finset.sum_filter,
        Finset.sum_const, Int.nsmul_eq_mul, mul_comm]

omit [Fintype W] [DecidableEq B] [DecidableEq W] in
private theorem unique_wall {X H : 𝒮} (hH : P2T1.IsFlat cs H) (hle : H ≤ X)
    (hd : dim H + 1 = dim X)
    (A : Finset 𝒮) (hA : ∀ {L}, L ∈ A ↔ P2T1.IsFlat cs L ∧ L ≤ X ∧ dim L + 1 = dim X) :
    A.filter (H ≤ ·) = {H} := by
  ext L
  rw [Finset.mem_filter, hA, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, _, hr⟩, hh⟩
    exact (Submodule.eq_of_le_of_finrank_le hh (by omega)).symm
  · rintro rfl
    exact ⟨⟨hH, hle, hd⟩, le_rfl⟩

open private map_top_geom from Library.MilnorTools.EqOfAbsOrdOfEqLength

open HXP2T1AAux.HXP2T1Aux

omit [Fintype B] [Fintype W] [DecidableEq B] [DecidableEq W] in
private theorem full_flat : P2T1.IsFlat cs ⊤ := by
  exact ⟨∅, by simp, by simp⟩

omit [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem two_highest_sums
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (F : Finset 𝒮) (hF : ∀ {U}, U ∈ F ↔ P2T1.IsFlat cs U ∧ U ≤ X) :
    (∑ Y ∈ F.filter (fun Y : 𝒮 => Module.finrank ℝ Y = Module.finrank ℝ X), μ X Y) = 1 ∧
    (∑ Y ∈ F.filter (fun Y : 𝒮 => Module.finrank ℝ Y + 1 = Module.finrank ℝ X), μ X Y) =
      -((F.filter (fun Y : 𝒮 => Module.finrank ℝ Y + 1 = Module.finrank ℝ X)).card : ℤ) := by
  constructor
  · have hx : X ∈ F.filter (fun Y : 𝒮 => Module.finrank ℝ Y = Module.finrank ℝ X) :=
      Finset.mem_filter.mpr ⟨hF.mpr ⟨hX, le_rfl⟩, rfl⟩
    rw [Finset.sum_eq_single_of_mem X hx, hμ.1 X hX]
    intro Y hy hn
    obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy
    exact (hn (Submodule.eq_of_le_of_finrank_le (hF.mp hy).2 he.ge)).elim
  · let D := F.filter (fun Y : 𝒮 => Module.finrank ℝ Y + 1 = Module.finrank ℝ X)
    have h : (∑ Y ∈ D, μ X Y) = ∑ _ ∈ D, (-1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro Y hy
      obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy
      exact cover_weight cs hμ hX (hF.mp hy).1 (hF.mp hy).2 he
    rw [h, Finset.sum_const, Int.nsmul_eq_mul, mul_neg_one]

section Faces

open HXP2CFACEAux

open private small_parameter regular_point from Library.MilnorTools.CompEqOfCommon

local notation "𝕍" => B →₀ ℝ

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "Bf" => F16.CoxeterMatrix.geometricForm M

local notation "α" => F16.simpleRoot

/-- A point generic in a flat selects a standard face with the same
root signs. The translate of its span is precisely that flat. -/
private theorem face_of_regular {X : 𝒮} (hX : P2T1.IsFlat cs X)
    {x : 𝕍} (hx : x ∈ X) (hreg : ∀ b, P2FSPL.CutsY cs X b → Bf b x ≠ 0) :
    ∃ (U : Finset B) (u : W), (P2FCS.YU cs U).map (σ u) = X ∧
      ∀ b ∈ F16.roots cs, SignType.sign (Bf b (σ u (pt cs U))) = SignType.sign (Bf b x) := by
  obtain ⟨w, hw⟩ := fd cs x
  let U := Finset.univ.filter fun i => Bf (α i) (σ w x) ≠ 0
  have hc : InC (M := M) U (σ w x) := by
    intro i
    constructor
    · intro h
      exact lt_of_le_of_ne (hw i) (Finset.mem_filter.mp h).2.symm
    · intro h
      by_contra hn
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  have he : x = σ w⁻¹ (σ w x) := (F16.Glue.geometricRepresentation_inv_apply_apply cs w x).symm
  refine ⟨U, w⁻¹, HXP2CFACEAux.map_eq cs hX hc he hx hreg, ?_⟩
  intro b hb
  conv_rhs => rw [he]
  rw [← bf_inv, ← bf_inv]
  exact sign_const cs (pt_InC cs U) hc (F16.Glue.geometricRepresentation_mem_roots cs _ hb)

theorem flat_is_translated_face {Y : 𝒮} (hY : P2T1.IsFlat cs Y) :
    ∃ (J : Finset B) (g : W), (P2FCS.YU cs J).map (σ g) = Y := by
  obtain ⟨x, hx, hr⟩ := regular_point cs Y
  have hreg : ∀ b, P2FSPL.CutsY cs Y b → Bf b x ≠ 0 := by
    rintro b ⟨⟨w, i, rfl⟩, hn⟩ he
    apply hn
    intro z hz
    exact (mem_fixSp_conj cs w i z).mp
      (hr _ ((mem_fixSp_conj cs w i x).mpr he) hz)
  obtain ⟨J, g, h, _⟩ := face_of_regular cs hY hx hreg
  exact ⟨J, g, h⟩

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem sign_common_chamber {U J : Finset B} {p q b : 𝕍}
    (hp : InC (M := M) U p) (hq : InC (M := M) J q)
    (hb : b ∈ F16.roots cs) (hbp : Bf b p ≠ 0) (hbq : Bf b q ≠ 0) :
    SignType.sign (Bf b p) = SignType.sign (Bf b q) := by
  obtain ⟨v, hv, h⟩ := root_sign' cs hb
  have h₁ := bf_nonneg v p hv hp.nonneg
  have h₂ := bf_nonneg v q hv hq.nonneg
  rcases h with rfl | rfl
  · rw [sign_pos (lt_of_le_of_ne h₁ hbp.symm), sign_pos (lt_of_le_of_ne h₂ hbq.symm)]
  · simp only [map_neg, LinearMap.neg_apply, neg_ne_zero] at hbp hbq ⊢
    rw [Left.sign_neg, Left.sign_neg, sign_pos (lt_of_le_of_ne h₁ hbp.symm),
      sign_pos (lt_of_le_of_ne h₂ hbq.symm)]

omit [DecidableEq B] [DecidableEq W] in
/-- A small positive displacement realizes a local chamber at a
chosen regular point of the lower flat. -/
private theorem signs_of_displacement {X : 𝒮} {x y : 𝕍} (hx : x ∈ X) (hy : y ∈ X) :
    ∃ z ∈ X, ∀ b ∈ F16.roots cs, SignType.sign (Bf b z) =
      if Bf b y = 0 then SignType.sign (Bf b x) else SignType.sign (Bf b y) := by
  let v (p : W × B) := σ p.1 (α p.2)
  obtain ⟨t, ht, h⟩ := small_parameter (fun p => Bf (v p) y) (fun p => Bf (v p) x)
  refine ⟨y + t • x, X.add_mem hy (X.smul_mem _ hx), ?_⟩
  rintro b ⟨w, i, rfl⟩
  change SignType.sign (Bf (v (w,i)) (y + t • x)) = _
  rw [map_add, map_smul, smul_eq_mul]
  let a := Bf (v (w,i)) y
  let c := Bf (v (w,i)) x
  change SignType.sign (a + t * c) = if a = 0 then SignType.sign c else SignType.sign a
  have hp (d : ℝ) (hd : d < 0) : SignType.sign d = -1 := by
    have he := sign_pos (neg_pos.mpr hd)
    rw [Left.sign_neg] at he
    exact neg_eq_iff_eq_neg.mp he
  by_cases ha : a = 0
  · rw [ite_eq_left ha, ha, zero_add]
    rcases lt_trichotomy c 0 with hn | hz | hpos
    · rw [hp _ hn, hp _ (mul_neg_of_pos_of_neg ht hn)]
    · simp [hz]
    · rw [sign_pos hpos, sign_pos (mul_pos ht hpos)]
  rw [ite_eq_right ha]
  have hb : |t * c| < |a| := h (w,i) ha
  rcases lt_or_gt_of_ne ha with hn|hn
  · rw [abs_of_neg hn] at hb
    rw [hp _ hn, hp _ (by linarith [(abs_lt.mp hb).2])]
  · rw [abs_of_pos hn] at hb
    rw [sign_pos hn, sign_pos (by linarith [(abs_lt.mp hb).1] : 0 < a + t*c)]

local notation "Λ" => P2FCS.YU cs

local notation "p₀" => HXP2CFACEAux.pt cs

omit [DecidableEq B] [DecidableEq W] in
private theorem dominate_face {J : Finset B} {u g : W}
    (h : ∀ i, 0 ≤ Bf (α i) (σ u⁻¹ (σ g (p₀ J)))) :
    ∀ v ∈ Λ J, σ u v = σ g v := by
  have hfix : σ (u⁻¹ * g) (p₀ J) = p₀ J :=
    (stab cs (p₀ J) (pt_InC cs J).nonneg).1 _ (by
      intro i
      rw [F16.Glue.geometricRepresentation_mul_apply]
      exact h i)
  have he : σ g (p₀ J) = σ u (p₀ J) := by
    rw [F16.Glue.geometricRepresentation_mul_apply] at hfix
    exact (F16.Glue.geometricRepresentation_apply_inv_apply cs u _).symm.trans (congrArg (σ u) hfix)
  have hf := (fiber_eq cs (U := J) (U' := J) (u := g) (u' := u)
    (fun _ _ => by rw [he])).2
  intro v hv
  have hv' := (mem_fixer cs).mp hf v hv
  rw [F16.Glue.geometricRepresentation_mul_apply] at hv'
  exact (congrArg (σ u) hv').symm.trans
    (F16.Glue.geometricRepresentation_apply_inv_apply cs u _)

/-- Every local chamber at the given face extends to a translated
standard face of X whose translating element agrees with g on Λ J. -/
private theorem lift_local_region
    {Y X : 𝒮} (hX : P2T1.IsFlat cs X) (hy : Y ≤ X)
    {J : Finset B} {g : W} (hg : (Λ J).map (σ g) = Y)
    {x : 𝕍} (hx : x ∈ X) (hreg : ∀ b, P1FLM.CutsXY cs Y X b → Bf b x ≠ 0) :
    ∃ (U : Finset B) (u : W), (Λ U).map (σ u) = X ∧ (∀ v ∈ Λ J, σ u v = σ g v) ∧
      ∀ b, P1FLM.CutsXY cs Y X b →
        SignType.sign (Bf b (σ u (p₀ U))) = SignType.sign (Bf b x) := by
  let y := σ g (p₀ J)
  have hyy : y ∈ Y := inY_of cs hg
  obtain ⟨z, hz, hs⟩ := signs_of_displacement cs hx (hy hyy)
  have hzreg : ∀ b, P2FSPL.CutsY cs X b → Bf b z ≠ 0 := by
    intro b hb
    rw [← sign_ne_zero, hs b hb.1]
    split_ifs with h
    · have he : ∀ v ∈ Y, Bf b v = 0 := by
        by_contra hn
        exact gen_of cs (pt_InC cs J) hg b ⟨hb.1, hn⟩ h
      exact sign_ne_zero.mpr (hreg b ⟨hb.1, he, hb.2⟩)
    · exact sign_ne_zero.mpr h
  obtain ⟨U, u, hu, he⟩ := face_of_regular cs hX hz hzreg
  refine ⟨U, u, hu, dominate_face cs ?_, ?_⟩
  · intro i
    rw [← bf_inv']
    let b := σ u (α i)
    change 0 ≤ Bf b y
    by_cases h : Bf b y = 0
    · exact le_of_eq h.symm
    have hb : b ∈ F16.roots cs := ⟨u, i, rfl⟩
    have hei := hs b hb
    rw [ite_eq_right h] at hei
    rw [← sign_nonneg_iff, ← hei, ← he b hb, sign_nonneg_iff]
    dsimp only [b]
    rw [bf_inv', F16.Glue.geometricRepresentation_inv_apply_apply]
    exact (pt_InC cs U).nonneg i
  · intro b hb
    rw [he b hb.1, hs b hb.1, ite_eq_left (hb.2.1 y hyy)]

omit [DecidableEq B] [DecidableEq W] in
private theorem same_local_region
    {Y X : 𝒮} {J U V : Finset B} {u v g : W}
    (hg : (Λ J).map (σ g) = Y) (hu : (Λ U).map (σ u) = X) (hv : (Λ V).map (σ v) = X)
    (hgu : ∀ z ∈ Λ J, σ u z = σ g z) (hgv : ∀ z ∈ Λ J, σ v z = σ g z)
    (hs : ∀ b, P1FLM.CutsXY cs Y X b →
      SignType.sign (Bf b (σ u (p₀ U))) = SignType.sign (Bf b (σ v (p₀ V)))) :
    U = V ∧ ∀ z ∈ X, σ (v * u⁻¹) z = z := by
  have hcommon {I : Finset B} {w : W} (hw : (Λ I).map (σ w) = X)
      (ha : ∀ z ∈ Λ J, σ w z = σ g z) (b : 𝕍)
      (hbx : P2FSPL.CutsY cs X b) (hby : P2FSPL.CutsY cs Y b) :
      SignType.sign (Bf b (σ w (p₀ I))) = SignType.sign (Bf b (σ g (p₀ J))) := by
    have h₁ := gen_of cs (pt_InC cs I) hw b hbx
    have h₂ := gen_of cs (pt_InC cs J) hg b hby
    rw [← ha _ (pt_mem cs J), ← bf_inv] at h₂
    rw [← bf_inv] at h₁
    rw [← ha _ (pt_mem cs J), ← bf_inv, ← bf_inv]
    exact sign_common_chamber cs (pt_InC cs I) (pt_InC cs J)
      (F16.Glue.geometricRepresentation_mem_roots cs _ hbx.1) h₁ h₂
  have hf : U = V ∧ u⁻¹ * v ∈ HXP2CFACEAux.fixer cs (Λ V : Set 𝕍) := by
    suffices hh : ∀ b ∈ F16.roots cs,
        SignType.sign (Bf b (σ v (p₀ V))) = SignType.sign (Bf b (σ u (p₀ U))) by
      obtain ⟨e, h⟩ := fiber_eq cs hh
      exact ⟨e.symm, h⟩
    intro b hb
    by_cases hx : ∀ x ∈ X, Bf b x = 0
    · rw [hx _ (inY_of cs hv), hx _ (inY_of cs hu)]
    by_cases hy : ∀ y ∈ Y, Bf b y = 0
    · exact (hs b ⟨hb, hy, hx⟩).symm
    exact (hcommon hv hgv b ⟨hb, hx⟩ ⟨hb, hy⟩).trans
      (hcommon hu hgu b ⟨hb, hx⟩ ⟨hb, hy⟩).symm
  obtain ⟨rfl, hf⟩ := hf
  refine ⟨rfl, ?_⟩
  intro z hz
  rw [← hu] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hfix := (mem_fixer cs).mp hf x hx
  rw [F16.Glue.geometricRepresentation_mul_apply] at hfix
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
  exact (F16.Glue.geometricRepresentation_apply_inv_apply cs u _).symm.trans
    (congrArg (σ u) hfix)

omit [DecidableEq B] [DecidableEq W] in
private theorem aligned_translate {Y X : 𝒮} (hy : Y ≤ X) {J U : Finset B} {u g : W}
    (hg : (Λ J).map (σ g) = Y) (hu : (Λ U).map (σ u) = X)
    (ha : ∀ z ∈ Λ J, σ u z = σ g z)
    {w : W} (hw : ∀ z ∈ X, σ w z = z) :
    (Λ U).map (σ (w * u)) = X ∧ (∀ z ∈ Λ J, σ (w * u) z = σ g z) ∧
      σ (w * u) (p₀ U) = σ u (p₀ U) := by
  have he (v) (hv : v ∈ Λ U) : σ (w * u) v = σ u v := by
    rw [F16.Glue.geometricRepresentation_mul_apply]
    exact hw _ (hu ▸ Submodule.mem_map_of_mem hv)
  refine ⟨?_, ?_, he _ (pt_mem cs U)⟩
  · refine Eq.trans ?_ hu
    ext z
    simp only [Submodule.mem_map]
    exact ⟨fun ⟨v,hv,h⟩ => ⟨v,hv,(he v hv).symm.trans h⟩,
      fun ⟨v,hv,h⟩ => ⟨v,hv,(he v hv).trans h⟩⟩
  · intro v hv
    rw [F16.Glue.geometricRepresentation_mul_apply, ha v hv]
    exact hw _ (hy (hg ▸ Submodule.mem_map_of_mem hv))

/-- Count local chambers by translated standard faces. Fix a representative
of the lower face. Each local chamber has exactly |W_X| representatives
that agree with the chosen translate on the lower span. -/
theorem local_face_count {Y X : 𝒮} (hX : P2T1.IsFlat cs X) (hy : Y ≤ X)
    {J : Finset B} {g : W} (hg : (Λ J).map (σ g) = Y) :
    ((Finset.univ.filter fun p : Finset B × W =>
       (Λ p.1).map (σ p.2) = X ∧ ∀ v ∈ Λ J, σ p.2 v = σ g v).card : ℤ) =
        (P1FLM.rXY cs Y X : ℤ) * P2T1.cardWX cs X := by
  let P := Finset.univ.filter fun p : Finset B × W =>
    (Λ p.1).map (σ p.2) = X ∧ ∀ v ∈ Λ J, σ p.2 v = σ g v
  have hP (U u) : (U,u) ∈ P ↔ (Λ U).map (σ u) = X ∧ ∀ v ∈ Λ J, σ u v = σ g v := by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
  let φ (p : Finset B × W) (b : 𝕍) := if P1FLM.CutsXY cs Y X b then
      SignType.sign (Bf b (σ p.2 (p₀ p.1))) else 0
  have himage : (↑(P.image φ) : Set (𝕍 → SignType)) = P1FLM.regionSignsXY cs Y X := by
    ext f
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨⟨U,u⟩, hp, rfl⟩
      have hu := ((hP U u).mp hp).1
      exact ⟨_, inY_of cs hu, fun b hb =>
        gen_of cs (pt_InC cs U) hu b ⟨hb.1, hb.2.2⟩, fun _ => rfl⟩
    · rintro ⟨x, hx, hr, hf⟩
      obtain ⟨U, u, hu, ha, hs⟩ := lift_local_region cs hX hy hg hx hr
      refine ⟨(U,u), (hP U u).mpr ⟨hu, ha⟩, ?_⟩
      funext b
      rw [hf]
      dsimp only [φ]
      split_ifs with h
      · exact hs b h
      · rfl
  let G := Finset.univ.filter fun w : W => ∀ z ∈ X, σ w z = z
  have hG : (G.card : ℤ) = P2T1.cardWX cs X := by
    rw [P2T1.cardWX, ← Set.ncard_coe_finset]
    congr 2
    ext w
    simp [G]
  have hfiber (f) (hf : f ∈ P.image φ) : (P.filter (fun p => φ p = f)).card = G.card := by
    obtain ⟨⟨U,u⟩, hp, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hu, ha⟩ := (hP U u).mp hp
    have he : P.filter (fun p => φ p = φ (U,u)) = G.image (fun w => (U,w*u)) := by
      ext ⟨V,v⟩
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hv, hvu⟩
        obtain ⟨hv, hb⟩ := (hP V v).mp hv
        have hsign (b) (h : P1FLM.CutsXY cs Y X b) :
            SignType.sign (Bf b (σ u (p₀ U))) = SignType.sign (Bf b (σ v (p₀ V))) := by
          simpa only [φ, h, ite_true] using congrFun hvu.symm b
        obtain ⟨e, hw⟩ := same_local_region cs hg hu hv ha hb hsign
        exact ⟨v * u⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩,
          Prod.ext e (inv_mul_cancel_right v u)⟩
      · rintro ⟨w, hw, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨h₁,h₂,h₃⟩ := aligned_translate cs hy hg hu ha (Finset.mem_filter.mp hw).2
        refine ⟨(hP _ _).mpr ⟨h₁,h₂⟩, ?_⟩
        funext b
        simp only [φ, h₃]
    rw [he]
    exact Finset.card_image_of_injective G fun w w' h => mul_right_cancel (Prod.mk.inj h).2
  have hc : ∑ f ∈ P.image φ, (∑ _p ∈ P.filter (fun p => φ p = f), (1 : ℤ)) =
      ∑ _p ∈ P, (1 : ℤ) :=
    Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem φ hp) _
  have hr : P1FLM.rXY cs Y X = (P.image φ).card := by
    rw [P1FLM.rXY, ← himage, Set.ncard_coe_finset]
  change (P.card : ℤ) = _
  rw [hr, ← hG]
  calc
    _ = ∑ f ∈ P.image φ, ((P.filter (fun p => φ p = f)).card : ℤ) := by
        simpa only [Finset.sum_const, Int.nsmul_eq_mul, mul_one] using hc.symm
    _ = ∑ _ ∈ P.image φ, (G.card : ℤ) := Finset.sum_congr rfl fun f hf => by rw [hfiber f hf]
    _ = _ := by rw [Finset.sum_const, Int.nsmul_eq_mul]

open HXP2L6AAux

local notation "Wfix" => (fun X : 𝒮 => HXP2CFACEAux.fixer cs (X : Set (B →₀ ℝ)))

set_option quotPrecheck false in
local notation "Pstd" => (fun I : Finset B => F16.parabolic cs {i | i ∉ I})

set_option quotPrecheck false in
local notation "Pconj" => (fun (I : Finset B) (g : W) =>
  (Pstd I).map (MulAut.conj g).toMonoidHom)

set_option quotPrecheck false in
local notation "pairsAt" => (fun (J : Finset B) (g : W) (P : Subgroup W) =>
  (Finset.univ.filter (fun p : Finset B × W =>
    Pconj p.1 p.2 = P ∧ g⁻¹ * p.2 ∈ Pstd J)).card)

set_option quotPrecheck false in
local notation "aboveP" => (fun (k : ℕ) (P : Subgroup W) =>
  (Finset.univ.filter (fun p : Finset B × W =>
    p.1.card + 1 = k ∧ P ≤ Pconj p.1 p.2)).image (fun p => Pconj p.1 p.2))

set_option quotPrecheck false in
local notation "countN" => (fun (J : Finset B) (g : W) (S : Subgroup W) =>
  (Finset.univ.filter (fun U : Finset B => ∃ u : W, Pconj U u = S ∧ g⁻¹ * u ∈ Pstd J)).card *
    Nat.card (↥(Pconj J g ⊓ Subgroup.normalizer (S : Set W) : Subgroup W)))

end Faces

end HXP53AAux

namespace HXP53AAux

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

open Classical in
/-- The walls of `Z`: the flats of codimension one in `Z`. -/
noncomputable def wallsOf (Z : Submodule ℝ (B →₀ ℝ)) : Finset (Submodule ℝ (B →₀ ℝ)) :=
  (HXP1FLMAux.flats_finite cs).toFinset.filter
    (fun H => H ≤ Z ∧ Module.finrank ℝ H + 1 = Module.finrank ℝ Z)

theorem mem_wallsOf {Z H : Submodule ℝ (B →₀ ℝ)} :
    H ∈ wallsOf cs Z ↔ P2T1.IsFlat cs H ∧ H ≤ Z ∧ Module.finrank ℝ H + 1 = Module.finrank ℝ Z := by
  classical
  unfold wallsOf
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl

end HXP53AAux

set_option maxHeartbeats 1200000 in
/-- The wall recursion and its three consequences, for one irreducible finite system. -/
theorem HXP53AAux.wall_results {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]
    [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hirr : F16.IsIrreducible M)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (hμ : P2T1.IsMobius cs μ) :
    (∀ Z : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Z →
      ∃ w : Submodule ℝ (B →₀ ℝ) → ℝ,
        (∑ H ∈ HXP53AAux.wallsOf cs Z, w H) = (Module.finrank ℝ Z : ℝ) ∧
        ∀ t : ℤ, (Module.finrank ℝ Z : ℝ) * (P2T1.chiX cs μ Z t : ℝ) =
          ∑ H ∈ HXP53AAux.wallsOf cs Z, ((1 + (t : ℝ)) * w H - 2) * (P2T1.chiX cs μ H t : ℝ)) ∧
    (∀ H ∈ HXP53AAux.wallsOf cs ⊤, ∀ K ∈ HXP53AAux.wallsOf cs ⊤,
      ∀ t : ℤ, P2T1.chiX cs μ H t = P2T1.chiX cs μ K t) ∧
    (∀ Z : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Z → ∀ H ∈ HXP53AAux.wallsOf cs Z,
      3 ≤ Module.finrank ℝ Z →
      (∀ K ∈ HXP53AAux.wallsOf cs Z, ∀ t : ℤ, P2T1.chiX cs μ K t = P2T1.chiX cs μ H t) →
      ∀ t : ℤ, P2T1.chiX cs μ Z t =
        (t - (((HXP53AAux.wallsOf cs Z).card : ℤ) - ((HXP53AAux.wallsOf cs H).card : ℤ))) *
          P2T1.chiX cs μ H t) ∧
    (∀ Z : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Z → 0 < Module.finrank ℝ Z →
      ∀ Q : Polynomial ℂ, (∀ H ∈ HXP53AAux.wallsOf cs Z, Q ∣ P2PF.chiPoly cs μ H) →
        Q ∣ P2PF.chiPoly cs μ Z) := by
    classical
    have hb : 0 < Fintype.card B := by
      obtain ⟨i⟩ := hirr.1
      exact Fintype.card_pos_iff.mpr ⟨i⟩
    let d (Z : (Submodule ℝ (B →₀ ℝ))) := Module.finrank ℝ Z
    let F := (HXP1FLMAux.flats_finite cs).toFinset
    have fm {Z : (Submodule ℝ (B →₀ ℝ))} : Z ∈ F ↔ P2T1.IsFlat cs Z :=
      (HXP1FLMAux.flats_finite cs).mem_toFinset
    let walls (Z : (Submodule ℝ (B →₀ ℝ))) := F.filter (fun H => H ≤ Z ∧ d H + 1 = d Z)
    have wm (Z : (Submodule ℝ (B →₀ ℝ))) {H : (Submodule ℝ (B →₀ ℝ))} : H ∈ walls Z ↔ P2T1.IsFlat cs H ∧ H ≤ Z ∧ d H + 1 = d Z := by
      simp only [walls, Finset.mem_filter, fm]
    let down (Z : (Submodule ℝ (B →₀ ℝ))) := F.filter (· ≤ Z)
    have dm (Z : (Submodule ℝ (B →₀ ℝ))) {H : (Submodule ℝ (B →₀ ℝ))} : H ∈ down Z ↔ P2T1.IsFlat cs H ∧ H ≤ Z := by
      simp only [down,Finset.mem_filter,fm]
    let value (Z : (Submodule ℝ (B →₀ ℝ))) (t : ℤ) : ℝ := P2T1.chiX cs μ Z t
    have classRec (S : Finset W) (hS : S.Nonempty) (reflS : ∀ s ∈ S, cs.IsReflection s)
        (conjS : ∀ u : W, ∀ s ∈ S, u * s * u⁻¹ ∈ S)
        {Z : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) :
        ∃ w : (Submodule ℝ (B →₀ ℝ)) → ℝ, (∑ H ∈ walls Z, w H) = d Z ∧
          (∀ H ∈ walls Z, w H ≠ 0 → ∃ s ∈ S, Z ⊓ PRINTBR.fixSp cs s = H) ∧
          ∀ t : ℤ, (d Z : ℝ) * value Z t =
            ∑ H ∈ walls Z, ((1 + (t : ℝ)) * w H - 2) * value H t := by
      let σ := F16.CoxeterSystem.geometricRepresentation cs
      let Λ := P2FCS.YU cs
      let face (U : Finset B) (u : W) := (Λ U).map (σ u)
      let T₀ (Y : (Submodule ℝ (B →₀ ℝ))) := S.filter (fun t => Y ≤ PRINTBR.fixSp cs t)
      let op (t : W) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := LinearMap.id - σ t
      let L₀ (Y : (Submodule ℝ (B →₀ ℝ))) := ∑ t ∈ T₀ Y, op t
      have tm {Y : (Submodule ℝ (B →₀ ℝ))} {s : W} : s ∈ T₀ Y ↔ s ∈ S ∧ Y ≤ PRINTBR.fixSp cs s := Finset.mem_filter
      have commL {Y : (Submodule ℝ (B →₀ ℝ))} {s : W} (hs : cs.IsReflection s ∧ Y ≤ PRINTBR.fixSp cs s) (v : (B →₀ ℝ)) :
          σ s (L₀ Y v) = L₀ Y (σ s v) := by
        have conj {a t : W} (ha : cs.IsReflection a ∧ Y ≤ PRINTBR.fixSp cs a) (ht : t ∈ T₀ Y) : a * t * a⁻¹ ∈ T₀ Y := by
          refine tm.mpr ⟨conjS a t (tm.mp ht).1, ?_⟩
          intro x hx
          apply HXPRINTBR.mem_fix.mpr
          have hax := HXPRINTBR.mem_fix.mp (ha.2 hx)
          have htx := HXPRINTBR.mem_fix.mp ((tm.mp ht).2 hx)
          have hai : σ a⁻¹ x = x := by
            exact (congrArg (σ a⁻¹) hax.symm).trans (F16.Glue.geometricRepresentation_inv_apply_apply cs a x)
          change σ (a * t * a⁻¹) x = x
          change σ a x = x at hax
          change σ t x = x at htx
          rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, hai, htx, hax]
        simp only [L₀, op, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sum, map_sub]
        apply Finset.sum_equiv (MulAut.conj s).toEquiv
        · intro t
          change t ∈ T₀ Y ↔ s * t * s⁻¹ ∈ T₀ Y
          refine ⟨conj hs, fun h => ?_⟩
          have hi : cs.IsReflection s⁻¹ ∧ Y ≤ PRINTBR.fixSp cs s⁻¹ := by rwa [hs.1.inv]
          simpa [mul_assoc] using conj hi h
        · intro t _
          change _ = σ s v - σ (s*t*s⁻¹) (σ s v)
          simp only [σ, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
      have stable {Y Z : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) (hy : Y ≤ Z) {v : (B →₀ ℝ)} (hv : v ∈ Z) :
          L₀ Y v ∈ Z := by
        obtain ⟨A,ha,e⟩ := hz
        rw [e] at hv ⊢
        simp only [Submodule.mem_iInf] at hv ⊢
        intro t ht
        have hz' : Z ≤ PRINTBR.fixSp cs t := by rw [e]; exact iInf₂_le t ht
        apply HXPRINTBR.mem_fix.mpr
        exact (commL ⟨ha t ht,hy.trans hz'⟩ v).trans
          (congrArg (L₀ Y) (HXPRINTBR.mem_fix.mp (hv t ht)))
      let proj (Z : (Submodule ℝ (B →₀ ℝ))) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
        Z.subtype ∘ₗ Z.projectionOnto Z.exists_isCompl.choose Z.exists_isCompl.choose_spec
      have pfix (Z : (Submodule ℝ (B →₀ ℝ))) (v : (B →₀ ℝ)) (hv : v ∈ Z) : proj Z v = v :=
        congrArg (fun z : Z => (z : (B →₀ ℝ))) (Z.projectionOnto_apply_of_mem_left Z.exists_isCompl.choose_spec hv)
      let a (Z : (Submodule ℝ (B →₀ ℝ))) (t : W) := LinearMap.trace ℝ (B →₀ ℝ) (op t ∘ₗ proj Z)
      let D₀ (Y Z : (Submodule ℝ (B →₀ ℝ))) := ∑ t ∈ T₀ Y, a Z t
      have a0 {Z : (Submodule ℝ (B →₀ ℝ))} {t : W} (h : Z ≤ PRINTBR.fixSp cs t) : a Z t = 0 := by
        have he : op t ∘ₗ proj Z = 0 := by
          apply LinearMap.ext
          intro v
          have hm : proj Z v ∈ Z := Subtype.property _
          exact sub_eq_zero.mpr (HXPRINTBR.mem_fix.mp (h hm)).symm
        simp only [a, he, map_zero]
      have diag (Y : (Submodule ℝ (B →₀ ℝ))) : D₀ Y Y = 0 :=
        Finset.sum_eq_zero (fun t ht => a0 (tm.mp ht).2)
      have trace_formula {Y Z : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) (hy : Y ≤ Z)
          (p : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (hmem : ∀ v, p v ∈ Z) (hfix : ∀ v ∈ Z, p v = v) :
          D₀ Y Z = LinearMap.trace ℝ (B →₀ ℝ) (L₀ Y ∘ₗ p) := by
        have hp : p ∘ₗ (L₀ Y ∘ₗ proj Z) = L₀ Y ∘ₗ proj Z := by
          apply LinearMap.ext
          intro v
          exact hfix _ (stable hz hy (show proj Z v ∈ Z from Subtype.property _))
        have hq : (L₀ Y ∘ₗ proj Z) ∘ₗ p = L₀ Y ∘ₗ p := by
          apply LinearMap.ext
          intro v
          exact congrArg (L₀ Y) (pfix _ _ (hmem v))
        rw [← hq, LinearMap.trace_comp_comm' (R := ℝ) p (L₀ Y ∘ₗ proj Z), hp]
        change D₀ Y Z = LinearMap.trace ℝ (B →₀ ℝ) (L₀ Y * proj Z)
        rw [show L₀ Y * proj Z = ∑ t ∈ T₀ Y, op t * proj Z from Finset.sum_mul _ _ _, map_sum]
        rfl
      let b (i : B) := F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      let z (i : B) := (HXP2CFACEAux.exists_dual cs (fun j => if j = i then (1 : ℝ) else 0)).choose
      have bz (j i : B) : b j (z i) = if j = i then 1 else 0 :=
        (HXP2CFACEAux.exists_dual cs (fun j => if j = i then (1 : ℝ) else 0)).choose_spec j
      have coord {U : Finset B} {x : (B →₀ ℝ)} : x ∈ Λ U ↔ ∀ i, i ∉ U → b i x = 0 :=
        HXP2CFACEAux.mem_YU cs U x
      have zmem {i : B} {U : Finset B} (hi : i ∈ U) : z i ∈ Λ U := by
        apply coord.mpr
        intro j hj
        exact (bz j i).trans (ite_eq_right (fun e : j = i => hj (e.symm ▸ hi)))
      have ex_coord (U : Finset B) (v : (B →₀ ℝ)) (hv : v ∈ Λ U) : (∑ i ∈ U, b i v • z i) = v := by
        have he (j : B) : b j ((∑ i ∈ U, b i v • z i) - v) = 0 := by
          rw [map_sub, map_sum]
          simp only [map_smul, smul_eq_mul, bz, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
          split_ifs with h
          · exact sub_self _
          · rw [coord.mp hv j h, sub_zero]
        apply sub_eq_zero.mp
        by_contra hn
        let w := (∑ i ∈ U, b i v • z i) - v
        have hz : F16.CoxeterMatrix.geometricForm M w w = 0 := by
          rw [HXP2CFACEAux.bf_expand, Finsupp.sum]
          exact Finset.sum_eq_zero (fun j _ => mul_eq_zero_of_right _ (he j))
        exact (ne_of_gt (F16.Glue.geometricForm_pos cs w hn)) hz
      let atom (u : W) (i : B) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := ((b i).comp (σ u⁻¹)).smulRight (σ u (z i))
      let wt (Y : (Submodule ℝ (B →₀ ℝ))) (u : W) (i : B) := LinearMap.trace ℝ (B →₀ ℝ) (L₀ Y ∘ₗ atom u i)
      have fd (U : Finset B) (u : W) : d (face U u) = U.card := by
        change Module.finrank ℝ (HXP2L6AAux.tr cs u (Λ U)) = _
        rw [HXP2L6AAux.finrank_tr]
        exact P2DIMYU.unitProof_P2DIMYU B W M cs U
      have ff (U : Finset B) (u : W) : P2T1.IsFlat cs (face U u) :=
        HXP2L6AAux.tr_flat cs u (HXP2L6BSAux.YU_flat cs U)
      have inc (J U : Finset B) (u : W) : face J u ≤ face U u ↔ J ⊆ U := by
        constructor
        · intro h i hi
          obtain ⟨v,hv,he⟩ := h (Submodule.mem_map_of_mem (zmem hi))
          have e : v = z i := by
            simpa only [σ, F16.Glue.geometricRepresentation_inv_apply_apply] using congrArg (σ u⁻¹) he
          by_contra hn
          have ha := coord.mp hv i hn
          rw [e,bz,ite_eq_left rfl] at ha
          exact one_ne_zero ha
        · intro h
          apply Submodule.map_mono
          intro x hx
          exact coord.mpr (fun i hi => coord.mp hx i (fun hi' => hi (h hi')))
      have coords (Y : (Submodule ℝ (B →₀ ℝ))) (U : Finset B) (u : W) (hy : Y ≤ face U u) :
          D₀ Y (face U u) = ∑ i ∈ U, wt Y u i := by
        let p := ∑ i ∈ U, atom u i
        have hp (v : (B →₀ ℝ)) : p v ∈ face U u := by
          simp only [p, LinearMap.sum_apply]
          exact Submodule.sum_mem _ (fun i hi =>
            (face U u).smul_mem (b i (σ u⁻¹ v)) (Submodule.mem_map_of_mem (zmem hi)))
        have hq (v : (B →₀ ℝ)) (hv : v ∈ face U u) : p v = v := by
          obtain ⟨w,hw,rfl⟩ := hv
          simp only [p, atom, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
            σ, F16.Glue.geometricRepresentation_inv_apply_apply]
          simpa only [map_sum, map_smul, σ] using congrArg (σ u) (ex_coord U w hw)
        rw [trace_formula (ff U u) hy p hp hq]
        change LinearMap.trace ℝ (B →₀ ℝ) (L₀ Y * ∑ i ∈ U, atom u i) = _
        rw [Finset.mul_sum, map_sum]
        rfl
      let reg (Y Z : (Submodule ℝ (B →₀ ℝ))) : ℝ := P1FLM.rXY cs Y Z
      let stab (Z : (Submodule ℝ (B →₀ ℝ))) : ℝ := P2T1.cardWX cs Z
      let agree (K : Finset B) (u v : W) := ∀ x ∈ Λ K, σ u x = σ v x
      let extending (J : Finset B) (g : W) (Z : (Submodule ℝ (B →₀ ℝ))) :=
        Finset.univ.filter (fun p : Finset B × W => face p.1 p.2 = Z ∧ agree J p.2 g)
      have em {J : Finset B} {g : W} {Z : (Submodule ℝ (B →₀ ℝ))} {p : Finset B × W} :
          p ∈ extending J g Z ↔ face p.1 p.2 = Z ∧ agree J p.2 g := by
        simp only [extending, Finset.mem_filter, Finset.mem_univ, true_and]
      have ec {Y Z : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) (hy : Y ≤ Z)
          {J : Finset B} {g : W} (hg : face J g = Y) :
          ((extending J g Z).card : ℝ) = reg Y Z * stab Z := by
        have e := HXP53AAux.local_face_count cs hz hy (J := J) (g := g) hg
        change ((extending J g Z).card : ℤ) = (P1FLM.rXY cs Y Z : ℤ) * P2T1.cardWX cs Z at e
        dsimp only [reg, stab]
        exact_mod_cast e
      have agface {K : Finset B} {u v : W} (h : agree K u v) : face K u = face K v := by
        ext x
        simp only [face, Submodule.mem_map]
        exact ⟨fun ⟨z,hz,e⟩ => ⟨z,hz,(h z hz).symm.trans e⟩,
          fun ⟨z,hz,e⟩ => ⟨z,hz,(h z hz).trans e⟩⟩
      have agsub {J K : Finset B} {u v : W} (h : agree K u v) (hle : J ⊆ K) : agree J u v :=
        fun x hx => h x (coord.mpr (fun i hi => coord.mp hx i (fun hj => hi (hle hj))))
      have injface {K I : Finset B} {u : W} (h : face K u = face I u) : K = I :=
        Finset.Subset.antisymm ((inc K I u).mp h.le) ((inc I K u).mp h.ge)
      have two {Z H : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) (hh : H ∈ walls Z) : reg H Z = 2 := by
        obtain ⟨hf,hle,hd⟩ := (wm Z).mp hh
        have hlt : H < Z := lt_of_le_of_ne hle (by rintro rfl; omega)
        have e := HXP53AAux.region_count_short cs hμ hz hf hlt
          (by change d Z ≤ d H + 2; omega) (walls Z) (wm Z)
        rw [HXP53AAux.unique_wall cs hf hle hd (walls Z) (wm Z), Finset.card_singleton] at e
        dsimp only [reg]
        norm_cast at e ⊢
      let through (u : W) (H : (Submodule ℝ (B →₀ ℝ))) := ∃ K, face K u = H
      have lateral {Y H : (Submodule ℝ (B →₀ ℝ))} {J : Finset B} {g u : W}
          (hg : face J g = Y) (ha : agree J u g) (hy : Y ≤ H) :
          (((extending J g H).filter (fun p => agree p.1 u p.2)).card : ℝ) =
          if through u H then stab H else 0 := by
        let G := Finset.univ.filter (fun w : W => ∀ x ∈ H, σ w x = x)
        split_ifs with ht
        · obtain ⟨K,hK⟩ := ht
          have hsub : J ⊆ K := (inc J K u).mp (by rw [agface ha,hg,hK]; exact hy)
          have he : (extending J g H).filter (fun p => agree p.1 u p.2) =
              G.image (fun w => (K,w*u)) := by
            ext ⟨I,v⟩
            simp only [Finset.mem_filter, em, Finset.mem_image, G, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨hv,_⟩,hc⟩
              have ei : K = I := injface (hK.trans ((agface hc).trans hv).symm)
              subst I
              refine ⟨v*u⁻¹,?_,Prod.ext rfl (inv_mul_cancel_right v u)⟩
              intro x hx
              rw [← hK] at hx
              obtain ⟨z,hz,rfl⟩ := hx
              simp only [σ, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
              exact (hc z hz).symm
            · rintro ⟨w,hw,he⟩
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
              have hc : agree K u (w*u) := by
                intro z hz
                rw [F16.Glue.geometricRepresentation_mul_apply]
                exact (hw _ (hK ▸ Submodule.mem_map_of_mem hz)).symm
              exact ⟨⟨(agface hc).symm.trans hK,
                fun x hx => (agsub hc hsub x hx).symm.trans (ha x hx)⟩,hc⟩
          rw [he, Finset.card_image_of_injective G (fun _ _ h => mul_right_cancel (Prod.mk.inj h).2)]
          have hG : (G.card : ℤ) = P2T1.cardWX cs H := by
            rw [P2T1.cardWX, ← Set.ncard_coe_finset]
            congr 2
            ext w
            simp [G,σ]
          dsimp only [stab]
          exact_mod_cast hG
        · have he : (extending J g H).filter (fun p => agree p.1 u p.2) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro p hp
            obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hp
            exact ht ⟨p.1,(agface hc).trans (em.mp hm).1⟩
          rw [he, Finset.card_empty, Nat.cast_zero]
      have incidence {Y Z H : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) (hh : H ∈ walls Z)
          (hy : Y ≤ H) {J : Finset B} {g : W} (hg : face J g = Y) :
          (∑ p ∈ extending J g Z, (if through p.2 H then (1 : ℝ) else 0)) =
            2 * reg Y H * stab Z := by
        obtain ⟨hf,hle,hd⟩ := (wm Z).mp hh
        have lat (q : Finset B × W) (hq : q ∈ extending J g H) :
            (extending J g Z).filter (fun p => agree q.1 p.2 q.2) = extending q.1 q.2 Z := by
          obtain ⟨he,ha⟩ := em.mp hq
          have hsub : J ⊆ q.1 := (inc J q.1 q.2).mp (by rw [agface ha,hg,he]; exact hy)
          ext p
          simp only [Finset.mem_filter, em]
          exact ⟨fun h => ⟨h.1.1,h.2⟩,
            fun h => ⟨⟨h.1,fun x hx => (agsub h.2 hsub x hx).trans (ha x hx)⟩,h.2⟩⟩
        apply mul_right_cancel₀ (show stab H ≠ 0 by
          dsimp only [stab]
          exact_mod_cast HXP1FLMAux.cardWX_ne_zero cs H)
        calc
          _ = ∑ p ∈ extending J g Z, ∑ q ∈ extending J g H,
                (if agree q.1 p.2 q.2 then (1 : ℝ) else 0) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro p hp
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
              lateral hg (em.mp hp).2 hy]
            split <;> simp
          _ = ∑ _q ∈ extending J g H, (2 * stab Z) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro q hq
            rw [← Finset.sum_filter, lat q hq, Finset.sum_const, nsmul_eq_mul, mul_one,
              ec hz hle (em.mp hq).1, two hz hh]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ec hf hy hg]; ring
      let cost (Y Z H : (Submodule ℝ (B →₀ ℝ))) := D₀ Y Z - D₀ Y H
      have decompose {Y Z : (Submodule ℝ (B →₀ ℝ))} {J U : Finset B} {u : W}
          (hj : face J u = Y) (hu : face U u = Z) (hy : Y ≤ Z) :
          (∑ H ∈ (walls Z).filter (Y ≤ ·), (if through u H then (1 : ℝ) else 0) * cost Y Z H) =
            D₀ Y Z := by
        have sub : J ⊆ U := (inc J U u).mp (by rwa [hj,hu])
        let cut (i : B) := face (U.erase i) u
        have cutmem (i) (hi : i ∈ U \ J) : cut i ∈ walls Z ∧ Y ≤ cut i := by
          obtain ⟨hi,hj'⟩ := Finset.mem_sdiff.mp hi
          refine ⟨(wm Z).mpr ⟨ff _ _,?_,?_⟩,?_⟩
          · rw [← hu]
            exact (inc _ _ _).mpr (Finset.erase_subset _ _)
          · dsimp only [cut]
            rw [← hu,fd,fd,Finset.card_erase_of_mem hi]
            have := Finset.card_pos.mpr ⟨i,hi⟩
            omega
          · rw [← hj]
            exact (inc _ _ _).mpr (fun k hk => Finset.mem_erase.mpr
              ⟨fun he => hj' (he ▸ hk),sub hk⟩)
        have hw (i) (hi : i ∈ U \ J) : wt Y u i = cost Y Z (cut i) := by
          have he := coords Y (U.erase i) u (cutmem i hi).2
          have ha := coords Y U u (hu.symm ▸ hy)
          rw [hu] at ha
          dsimp only [cost, cut]
          rw [ha,he,Finset.sum_erase_eq_sub (Finset.mem_sdiff.mp hi).1]
          ring
        have ht : (∑ i ∈ U \ J, wt Y u i) = D₀ Y Z := by
          have he := coords Y J u hj.ge
          have ha := coords Y U u (hu.symm ▸ hy)
          rw [hj,diag] at he
          rw [hu] at ha
          rw [Finset.sum_sdiff_eq_sub sub,← he,sub_zero,← ha]
        simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        rw [← ht]
        symm
        apply Finset.sum_bij (fun i _ => cut i)
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr (cutmem i hi),U.erase i,rfl⟩
        · intro i hi j hj he
          have h := injface he
          by_contra hne
          have hmem : i ∈ U.erase j :=
            Finset.mem_erase.mpr ⟨hne,(Finset.mem_sdiff.mp hi).1⟩
          rw [← h] at hmem
          exact Finset.notMem_erase _ _ hmem
        · intro H hH
          obtain ⟨hH,K,hK⟩ := Finset.mem_filter.mp hH
          obtain ⟨hwall,hY⟩ := Finset.mem_filter.mp hH
          obtain ⟨_,hl,hd⟩ := (wm Z).mp hwall
          have hsub : K ⊆ U := (inc K U u).mp (by rwa [hK,hu])
          have hjk : J ⊆ K := (inc J K u).mp (by rwa [hj,hK])
          rw [← hK,← hu,fd,fd] at hd
          have hn : ¬ U ⊆ K := fun h => by have := Finset.card_le_card h; omega
          obtain ⟨i,hi,hik⟩ := Finset.not_subset.mp hn
          have he : K = U.erase i := by
            apply Finset.eq_of_subset_of_card_le
            · exact fun j h => Finset.mem_erase.mpr ⟨fun e => hik (e ▸ h),hsub h⟩
            · rw [Finset.card_erase_of_mem hi]; omega
          exact ⟨i,Finset.mem_sdiff.mpr ⟨hi,fun e => hik (hjk e)⟩,by dsimp [cut]; rwa [← he]⟩
        · exact hw
      have balance {Y Z : (Submodule ℝ (B →₀ ℝ))} (hy : P2T1.IsFlat cs Y) (hz : P2T1.IsFlat cs Z) (hle : Y ≤ Z) :
          (∑ H ∈ (walls Z).filter (Y ≤ ·), 2 * reg Y H * cost Y Z H) =
            reg Y Z * D₀ Y Z := by
        obtain ⟨J,g,hg⟩ := HXP53AAux.flat_is_translated_face cs hy
        change face J g = Y at hg
        apply mul_right_cancel₀ (show stab Z ≠ 0 by
          dsimp only [stab]
          exact_mod_cast HXP1FLMAux.cardWX_ne_zero cs Z)
        calc
          _ = ∑ H ∈ (walls Z).filter (Y ≤ ·), ∑ p ∈ extending J g Z,
                (if through p.2 H then (1 : ℝ) else 0) * cost Y Z H := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro H hH
            obtain ⟨hw,hl⟩ := Finset.mem_filter.mp hH
            rw [← Finset.sum_mul, incidence hz hw hl hg]
            ring
          _ = ∑ _p ∈ extending J g Z, D₀ Y Z := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro p hp
            exact decompose ((agface (em.mp hp).2).trans hg) (em.mp hp).1 hle
          _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,ec hz hle hg]; ring
      let f (Z : (Submodule ℝ (B →₀ ℝ))) (t : ℤ) : ℝ := (-1 : ℝ) ^ d Z * (P2T1.chiX cs μ Z t : ℝ)
      let v (Y : (Submodule ℝ (B →₀ ℝ))) (t : ℤ) : ℝ := P2T1.chiX cs μ Y (-t)
      have Tcut (Y : (Submodule ℝ (B →₀ ℝ))) : T₀ Y = (T₀ ⊥).filter (fun s => Y ≤ PRINTBR.fixSp cs s) := by
        ext s
        simp only [Finset.mem_filter, tm, bot_le, and_true]
      have integrate {Z : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) (A : (Submodule ℝ (B →₀ ℝ))) (t : ℤ) :
          (1 - (t : ℝ)) * (∑ Y ∈ down Z, v Y t * reg Y Z * D₀ Y A) =
            (2 * D₀ ⊥ A - (1 + (t : ℝ)) * D₀ Z A) * f Z t := by
        have htot : (∑ Y ∈ down Z, v Y t * reg Y Z) = f Z t := by
          have e := HKZC.unitProof_HKZALL B W M cs μ hμ Z hz (-t)
          rw [neg_neg, finsum_cond_eq_sum_of_cond_iff _ (fun {_} _ => (dm Z).symm)] at e
          dsimp only [v, reg, f, d]
          exact_mod_cast e.symm
        have hpart (s : W) (hs : s ∈ T₀ ⊥) :
            (1 - (t : ℝ)) * (∑ Y ∈ down Z with Y ≤ PRINTBR.fixSp cs s, v Y t * reg Y Z) =
            (2 - (1 + (t : ℝ)) * (if Z ≤ PRINTBR.fixSp cs s then 1 else 0)) * f Z t := by
          by_cases h : Z ≤ PRINTBR.fixSp cs s
          · rw [ite_eq_left h, Finset.filter_true_of_mem
              (fun Y hy => ((dm Z).mp hy).2.trans h), htot]
            ring
          let H := Z ⊓ PRINTBR.fixSp cs s
          have he : (down Z).filter (· ≤ PRINTBR.fixSp cs s) = (down Z).filter (· ≤ H) := by
            apply Finset.filter_congr
            intro Y hy
            exact (le_inf_iff.trans (and_iff_right ((dm Z).mp hy).2)).symm
          have hr := reflS s (tm.mp hs).1
          have e := HXP53AAux.wall_convolution cs hμ hz (HXP53AAux.isFlat_inf_fix cs hz hr)
            inf_le_left (HXP53AAux.finrank_inf_fix cs Z hr h) (down Z) (dm Z) t
          rw [ite_eq_right h, mul_zero, sub_zero, he]
          dsimp only [v, reg, f, d, H]
          exact_mod_cast e
        have hswap :
            (∑ Y ∈ down Z, v Y t * reg Y Z * D₀ Y A) =
            ∑ s ∈ T₀ ⊥, a A s * ∑ Y ∈ down Z with Y ≤ PRINTBR.fixSp cs s, v Y t * reg Y Z := by
          simp only [Finset.sum_filter,Finset.mul_sum]
          rw [Finset.sum_comm (s := T₀ ⊥)]
          apply Finset.sum_congr rfl
          intro Y hy
          rw [show D₀ Y A = ∑ s ∈ T₀ Y, a A s from rfl, Tcut Y, Finset.sum_filter, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s hs
          split <;> ring
        rw [hswap, Finset.mul_sum, show D₀ Z A = ∑ s ∈ T₀ Z, a A s from rfl, Tcut Z]
        conv_rhs =>
          rw [show D₀ ⊥ A = ∑ s ∈ T₀ ⊥, a A s from rfl,
            Finset.sum_filter (s := T₀ ⊥) (p := fun s => Z ≤ PRINTBR.fixSp cs s), Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_sub_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s hs
        rw [mul_left_comm, hpart s hs]
        split <;> ring
      let q (Z : (Submodule ℝ (B →₀ ℝ))) := D₀ ⊥ Z
      let weight (Z H : (Submodule ℝ (B →₀ ℝ))) (t : ℤ) := 2 * (q Z - q H) - (1 + (t : ℝ)) * D₀ H Z
      have recurrence {Z : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) (t : ℤ) :
          q Z * f Z t = ∑ H ∈ walls Z, weight Z H t * f H t := by
        have h1 := integrate hz Z t
        rw [diag,mul_zero,sub_zero,mul_assoc] at h1
        have h2 (H) (hh : H ∈ walls Z) :
            (1 - (t : ℝ)) * (∑ Y ∈ down H, v Y t * reg Y H * cost Y Z H) =
              weight Z H t * f H t := by
          have hf := ((wm Z).mp hh).1
          simp only [cost, mul_sub, Finset.sum_sub_distrib]
          rw [integrate hf Z,integrate hf H,diag]
          dsimp only [weight,q]
          ring
        have h3 : (∑ Y ∈ down Z, v Y t * reg Y Z * D₀ Y Z) =
            2 * ∑ H ∈ walls Z, ∑ Y ∈ down H, v Y t * reg Y H * cost Y Z H := by
          have he (H) (hh : H ∈ walls Z) : down H = (down Z).filter (· ≤ H) := by
            ext Y
            simp only [down,Finset.mem_filter]
            exact ⟨fun h => ⟨⟨h.1,h.2.trans ((wm Z).mp hh).2.1⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
          rw [Finset.sum_congr (s₁ := walls Z) (s₂ := walls Z) (f := fun H =>
              ∑ Y ∈ down H, v Y t * reg Y H * cost Y Z H)
              (g := fun H => ∑ Y ∈ (down Z).filter (· ≤ H), v Y t * reg Y H * cost Y Z H)
              rfl (fun H hH => by rw [he H hH])]
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm (s := walls Z), Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro Y hy
          obtain ⟨hf,hl⟩ := (dm Z).mp hy
          rw [mul_assoc,← balance hf hz hl,Finset.sum_filter,Finset.mul_sum,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro H hh
          split <;> ring
        apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
        change 2 * (D₀ ⊥ Z * f Z t) = _
        rw [← h1,h3,mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl h2
      let G := F16.CoxeterMatrix.geometricForm M
      let α : B → (B →₀ ℝ) := F16.simpleRoot
      have rt (i : B) : α i ∈ F16.roots cs :=
        ⟨1,i,F16.Glue.geometricRepresentation_one_apply cs _⟩
      let k₀ (i : B) := G (α i) (L₀ ⊥ (α i))
      have eig (i : B) : L₀ ⊥ (α i) = k₀ i • α i := by
        have hs := F73.RootApi.rootRefl_self cs (rt i)
        have ht : F16.rootRefl cs (α i) = cs.simple i := F48.RootApi.rootRefl_simpleRoot cs i
        rw [ht] at hs
        have hc := commL (Y := ⊥) (s := cs.simple i) ⟨cs.isReflection_simple i,bot_le⟩ (α i)
        change σ (cs.simple i) (α i) = -α i at hs
        rw [hs,map_neg] at hc
        let w := L₀ ⊥ (α i)
        have hv : w - (2 * k₀ i) • α i = -w := (F16.Glue.geometricRepresentation_simple_apply cs i w).symm.trans hc
        have he : (2 : ℝ) • w = (2 * k₀ i) • α i := by
          rw [two_smul]
          exact (by rw [← sub_neg_eq_add w w,← hv]; abel)
        rw [mul_smul] at he
        exact smul_right_injective (B →₀ ℝ) (two_ne_zero : (2 : ℝ) ≠ 0) he
      have along {i j : B} (hij : (F26.coxeterGraph M).Adj i j) : k₀ i = k₀ j := by
        have hn : G (α i) (α j) ≠ 0 := by
          intro he
          have hc := F48.RootApi.commute_rootRefl_of_orthogonal cs (rt i) (rt j) he
          rw [show F16.rootRefl cs (α i) = cs.simple i from F48.RootApi.rootRefl_simpleRoot cs i,
            show F16.rootRefl cs (α j) = cs.simple j from F48.RootApi.rootRefl_simpleRoot cs j] at hc
          have hpow : (cs.simple i * cs.simple j)^2 = 1 := by
            rw [hc.mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
          have hd := orderOf_dvd_of_pow_eq_one hpow
          rw [F16.Glue.orderOf_simple_mul_simple] at hd
          rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
          · exact M.off_diagonal i j hij.1 h1
          · rcases hij.2 with ne | ne
            · exact ne h2
            · exact ne ((M.symmetric j i).trans h2)
        have e : G (L₀ ⊥ (α i)) (α j) = G (α i) (L₀ ⊥ (α j)) := by
          simp only [L₀, op, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sum, map_sub]
          apply Finset.sum_congr rfl
          intro t ht
          have h := F16.Glue.geometricForm_geometricRepresentation cs t (α i) (σ t (α j))
          have hi := F16.Glue.geometricRepresentation_inv_apply_apply cs t (α j)
          rw [(reflS t (tm.mp ht).1).inv] at hi
          change G (σ t (α i)) (σ t (σ t (α j))) = _ at h
          change σ t (σ t (α j)) = _ at hi
          rw [hi] at h
          rw [h]
        rw [eig,eig] at e
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at e
        exact mul_right_cancel₀ hn e
      obtain ⟨o⟩ := hirr.1
      let h := k₀ o
      have scalar : L₀ ⊥ = h • (LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) := by
        have hc (i j : B) : k₀ i = k₀ j := by
          obtain ⟨p⟩ := hirr.2 i j
          induction p with
          | nil => rfl
          | cons e _ ih => exact (along e).trans ih
        apply LinearMap.ext
        intro x
        have he : x = ∑ i ∈ x.support, x i • α i := by
          simp only [α, F16.simpleRoot, Finsupp.smul_single, smul_eq_mul, mul_one]
          exact (Finsupp.sum_single x).symm
        rw [he,map_sum,map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_smul,map_smul,eig,hc i o]
        rfl
      have hn : h ≠ 0 := by
        have tr : LinearMap.trace ℝ (B →₀ ℝ) (L₀ ⊥) = ∑ _t ∈ T₀ ⊥, (2 : ℝ) := by
          rw [show L₀ ⊥ = ∑ t ∈ T₀ ⊥, op t from rfl,map_sum]
          apply Finset.sum_congr rfl
          intro t ht
          obtain ⟨r,hr,rfl⟩ := F48.RootApi.exists_root_of_isReflection cs (reflS t (tm.mp ht).1)
          have he : op (F16.rootRefl cs r) = (2 : ℝ) • (G r).smulRight r := by
            apply LinearMap.ext
            intro x
            change x - F16.CoxeterSystem.geometricRepresentation cs (F16.rootRefl cs r) x = _
            rw [F48.RootApi.rootRefl_apply cs hr, sub_sub_cancel]
            simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, mul_smul,G]
          rw [he,map_smul,LinearMap.trace_smulRight,smul_eq_mul]
          change 2 * F16.CoxeterMatrix.geometricForm M r r = _
          rw [F73.RootApi.form_root_self cs hr,mul_one]
        obtain ⟨s,hs⟩ := hS
        have hp : 0 < (T₀ ⊥).card := Finset.card_pos.mpr ⟨s,tm.mpr ⟨hs,bot_le⟩⟩
        intro he
        rw [scalar,he,zero_smul,map_zero, Finset.sum_const,nsmul_eq_mul] at tr
        exact (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (two_ne_zero : (2 : ℝ) ≠ 0)) tr.symm
      have qval {Z : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) : q Z = h * (d Z : ℝ) := by
        obtain ⟨I,u,hu⟩ := HXP53AAux.flat_is_translated_face cs hz
        change face I u = Z at hu
        subst Z
        have he (i : B) : wt ⊥ u i = h := by
          have hm : L₀ ⊥ ∘ₗ atom u i = h • atom u i := by rw [scalar]; rfl
          dsimp only [wt]
          rw [hm,map_smul,smul_eq_mul]
          dsimp only [atom]
          rw [LinearMap.trace_smulRight,LinearMap.comp_apply]
          change h * b i (F16.CoxeterSystem.geometricRepresentation cs u⁻¹
            (F16.CoxeterSystem.geometricRepresentation cs u (z i))) = _
          rw [F16.Glue.geometricRepresentation_inv_apply_apply,bz,ite_eq_left rfl,mul_one]
        change D₀ ⊥ (face I u) = _
        rw [coords ⊥ I u bot_le,fd]
        simp only [he,Finset.sum_const,nsmul_eq_mul,mul_comm]
      let hit (s : W) := Z ⊓ PRINTBR.fixSp cs s
      let cuts := (T₀ ⊥).filter (fun s => ¬ Z ≤ PRINTBR.fixSp cs s)
      have hc {s : W} (hs : s ∈ cuts) : hit s ∈ walls Z := by
        obtain ⟨ht,hn'⟩ := Finset.mem_filter.mp hs
        have hr := reflS s (tm.mp ht).1
        exact (wm Z).mpr ⟨HXP53AAux.isFlat_inf_fix cs hz hr,inf_le_left,HXP53AAux.finrank_inf_fix cs Z hr hn'⟩
      have fib (H) (hh : H ∈ walls Z) :
          D₀ H Z = ∑ s ∈ cuts with hit s = H, a Z s := by
        obtain ⟨_,hle,hd⟩ := (wm Z).mp hh
        dsimp only [D₀]
        rw [Tcut H]
        simp only [cuts, Finset.filter_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro s hs
        by_cases hzs : Z ≤ PRINTBR.fixSp cs s
        · simp [a0 hzs]
        have he : H ≤ PRINTBR.fixSp cs s ↔ hit s = H := by
          refine ⟨fun e => ?_,fun e => e ▸ (inf_le_right : hit s ≤ PRINTBR.fixSp cs s)⟩
          have hh' := ((wm Z).mp (hc (Finset.mem_filter.mpr ⟨hs,hzs⟩))).2.2
          exact (Submodule.eq_of_le_of_finrank_le (le_inf hle e)
            (show d (hit s) ≤ d H by omega)).symm
        simp only [he,hzs,not_false_eq_true,true_and]
      have htot : (∑ H ∈ walls Z, D₀ H Z) = q Z := by
        calc
          _ = ∑ H ∈ walls Z, ∑ s ∈ cuts with hit s = H, a Z s := Finset.sum_congr rfl fib
          _ = ∑ s ∈ cuts, a Z s := Finset.sum_fiberwise_of_maps_to (fun s hs => hc hs) _
          _ = _ := by
            dsimp only [q,D₀,cuts]
            rw [Finset.sum_filter (s := T₀ ⊥)]
            apply Finset.sum_congr rfl
            intro s hs
            by_cases he : Z ≤ PRINTBR.fixSp cs s
            · rw [ite_eq_right (not_not.mpr he),a0 he]
            · rw [ite_eq_left he]
      refine ⟨fun H => D₀ H Z / h, ?_, ?_, ?_⟩
      · rw [← Finset.sum_div,htot,qval hz,mul_comm,mul_div_cancel_right₀ _ hn]
      · intro H hh hne
        by_contra! neg
        apply hne
        change D₀ H Z / h = 0
        rw [fib H hh,Finset.sum_eq_zero,zero_div]
        intro s hs
        obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hs
        exact (neg s (tm.mp (Finset.mem_filter.mp h₁).1).1 h₂).elim
      · intro t
        have e := recurrence hz t
        rw [qval hz] at e
        apply mul_left_cancel₀ (mul_ne_zero hn (show (-1 : ℝ) ^ d Z ≠ 0 by simp))
        rw [Finset.mul_sum]
        refine Eq.trans (b := h * d Z * f Z t) ?_ (e.trans ?_)
        · dsimp only [f,value]; ring
        apply Finset.sum_congr rfl
        intro H hh
        obtain ⟨hf,_,hd⟩ := (wm Z).mp hh
        dsimp only [weight, f, value]
        rw [qval hz,qval hf,← hd,pow_succ,Nat.cast_add,Nat.cast_one]
        field_simp
        ring
    have wholeRec {Z : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) :
        ∃ w : (Submodule ℝ (B →₀ ℝ)) → ℝ, (∑ H ∈ walls Z, w H) = d Z ∧
        ∀ t : ℤ, (d Z : ℝ) * value Z t =
          ∑ H ∈ walls Z, ((1 + (t : ℝ)) * w H - 2) * value H t := by
      let S := Finset.univ.filter cs.IsReflection
      have hS (s : W) : s ∈ S ↔ cs.IsReflection s := by simp [S]
      obtain ⟨i⟩ := hirr.1
      obtain ⟨w,hw,_,he⟩ := classRec S ⟨_,(hS _).mpr (cs.isReflection_simple i)⟩
        (fun s hs => (hS _).mp hs)
        (fun u s hs => (hS _).mpr (((hS _).mp hs).conj u)) hz
      exact ⟨w,hw,he⟩
    have hasWall {Z : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) (hd : 0 < d Z) : (walls Z).Nonempty := by
      obtain ⟨w,hw,_⟩ := wholeRec hz
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hw
      exact (Nat.cast_ne_zero.mpr hd.ne' : (d Z : ℝ) ≠ 0) hw.symm
    have singleRec {Z H : (Submodule ℝ (B →₀ ℝ))} (w : (Submodule ℝ (B →₀ ℝ)) → ℝ) (hw : (∑ K ∈ walls Z, w K) = d Z)
        (he : ∀ t : ℤ, (d Z : ℝ) * value Z t =
          ∑ K ∈ walls Z, ((1 + (t : ℝ)) * w K - 2) * value K t)
        (same : ∀ K ∈ walls Z, w K ≠ 0 → ∀ t, value K t = value H t) (t : ℤ) :
        (d Z : ℝ) * value Z t = (1 + (t : ℝ)) * d Z * value H t -
          2 * ∑ K ∈ walls Z, value K t := by
      rw [he,← hw,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro K hK
      by_cases h : w K = 0
      · rw [h]; ring
      · rw [same K hK h]; ring
    have topRec {H : (Submodule ℝ (B →₀ ℝ))} (hh : H ∈ walls ⊤) (t : ℤ) :
        (d ⊤ : ℝ) * value ⊤ t = (1 + (t : ℝ)) * d ⊤ * value H t -
          2 * ∑ K ∈ walls ⊤, value K t := by
      obtain ⟨hf,_,hd⟩ := (wm ⊤).mp hh
      have hb' : d ⊤ = Fintype.card B := by
        dsimp only [d]; rw [finrank_top,Module.finrank_finsupp_self]
      obtain ⟨s,hs,hsH⟩ : ∃ s, cs.IsReflection s ∧ PRINTBR.fixSp cs s = H := by
        obtain ⟨A,hA,e⟩ := hf
        have ha : A.Nonempty := by
          by_contra hn
          rw [Finset.not_nonempty_iff_eq_empty.mp hn] at e
          simp at e
          rw [e] at hd
          omega
        obtain ⟨s,hs⟩ := ha
        have hl : H ≤ PRINTBR.fixSp cs s := by rw [e]; exact iInf₂_le s hs
        have hr : 1 + d (PRINTBR.fixSp cs s) = Fintype.card B := by
          have hlen : F9.reflLength cs s = 1 := F48.RlApi.reflLength_of_isReflection cs (hA s hs)
          rw [← hlen]
          exact F9.carter_reflLength_add_finrank_ker cs s
        exact ⟨s,hA s hs,(Submodule.eq_of_le_of_finrank_le hl
          (show d (PRINTBR.fixSp cs s) ≤ d H by omega)).symm⟩
      let S := Finset.univ.image (fun u : W => u * s * u⁻¹)
      have ha : S.Nonempty := ⟨_,Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩⟩
      have hrf (p) (hp : p ∈ S) : cs.IsReflection p := by
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
        exact hs.conj u
      have hcn (u p) (hp : p ∈ S) : u * p * u⁻¹ ∈ S := by
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_image.mpr ⟨u*v,Finset.mem_univ _,by group⟩
      obtain ⟨w,hw,hsupp,he⟩ := classRec S ha hrf hcn (HXP53AAux.full_flat cs)
      refine singleRec w hw he ?_ t
      intro K hk hn m
      obtain ⟨p,hp,hK⟩ := hsupp K hk hn
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
      have e : K = HXP2L6AAux.tr cs u H := by
        rw [← hK,top_inf_eq,← hsH]
        ext x
        exact (HXP2L6AAux.conj_fix_mem cs u s x).trans (HXP2L6AAux.mem_tr_iff cs u x _).symm
      have hx : P2T1.chiX cs μ K m = P2T1.chiX cs μ H m := by
        rw [e]
        exact HXP2L6AAux.sum_below_tr cs hμ u ((wm ⊤).mp hh).1 (fun a j => a * m ^ j)
      exact congrArg (fun n : ℤ => (n : ℝ)) hx
    have sameTop {H K : (Submodule ℝ (B →₀ ℝ))} (hh : H ∈ walls ⊤) (hk : K ∈ walls ⊤) :
        ∀ t : ℤ, value H t = value K t := by
      have hd : d ⊤ = Fintype.card B := by
        dsimp only [d]; rw [finrank_top,Module.finrank_finsupp_self]
      have hpos : 0 < d ⊤ := by omega
      have same (n : ℕ) : P2T1.chiX cs μ H n = P2T1.chiX cs μ K n := by
        have e := sub_left_inj.mp ((topRec hh n).symm.trans (topRec hk n))
        have hp : (1 + ((n : ℤ) : ℝ)) * d ⊤ ≠ 0 := by positivity
        exact Int.cast_injective (α := ℝ) (mul_left_cancel₀ hp e)
      have he : P2PF.chiPoly cs μ H = P2PF.chiPoly cs μ K := by
        apply Polynomial.eq_of_infinite_eval_eq
        refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
        rintro _ ⟨n,rfl⟩
        change (P2PF.chiPoly cs μ H).eval (n : ℂ) = (P2PF.chiPoly cs μ K).eval (n : ℂ)
        rw [← Int.cast_natCast, HXP2C2PFAux.chiPoly_eval, HXP2C2PFAux.chiPoly_eval, same]
      intro t
      have ev := HXP2C2PFAux.chiPoly_eval cs μ H t
      rw [he,HXP2C2PFAux.chiPoly_eval] at ev
      exact congrArg (fun n : ℤ => (n : ℝ)) (Int.cast_injective (α := ℂ) ev.symm)
    let N (Z : (Submodule ℝ (B →₀ ℝ))) : ℤ := (walls Z).card
    let P₀ (Z : (Submodule ℝ (B →₀ ℝ))) := ∑ Y ∈ down Z, Polynomial.C (μ Z Y) * Polynomial.X ^ d Y
    have evalP (Z : (Submodule ℝ (B →₀ ℝ))) (t : ℤ) : (P₀ Z).eval t = P2T1.chiX cs μ Z t := by
      unfold P2T1.chiX
      rw [finsum_cond_eq_sum_of_cond_iff _ (fun {_} _ => (dm Z).symm)]
      simp only [P₀,d,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_pow,Polynomial.eval_X]
    have coeffP (Z : (Submodule ℝ (B →₀ ℝ))) (k : ℕ) :
        (P₀ Z).coeff k = ∑ Y ∈ down Z with d Y = k, μ Z Y := by
      rw [show P₀ Z = ∑ Y ∈ down Z, Polynomial.C (μ Z Y) * Polynomial.X ^ d Y from rfl,
        Polynomial.finsetSum_coeff, Finset.sum_filter (s := down Z) (p := fun Y => d Y = k)]
      apply Finset.sum_congr rfl
      intro Y hy
      simp [eq_comm]
    have leading {Z : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) : (P₀ Z).coeff (d Z) = 1 := by
      rw [coeffP]
      exact (HXP53AAux.two_highest_sums cs hμ hz (down Z) (dm Z)).1
    have second {Z : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) (k : ℕ) (hk : k+1 = d Z) :
        (P₀ Z).coeff k = -N Z := by
      have he : (down Z).filter (fun Y => d Y = k) = walls Z := by
        ext Y
        rw [Finset.mem_filter (s := down Z),dm,wm]
        rw [and_assoc,← hk,Nat.add_right_cancel_iff]
      have hf : (down Z).filter (fun Y => d Y + 1 = d Z) = walls Z := by
        ext Y
        rw [Finset.mem_filter (s := down Z),dm,wm,and_assoc]
      have h₂ := (HXP53AAux.two_highest_sums cs hμ hz (down Z) (dm Z)).2
      change (∑ Y ∈ (down Z).filter (fun Y => d Y + 1 = d Z), μ Z Y) =
        -(((down Z).filter (fun Y => d Y + 1 = d Z)).card : ℤ) at h₂
      rw [hf] at h₂
      rw [coeffP,he]
      exact h₂
    have affine {Z H : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) (hh : H ∈ walls Z) (hd : 3 ≤ d Z)
        {b : ℤ} (he : ∀ t : ℤ, (d Z : ℤ) * P2T1.chiX cs μ Z t =
          (d Z * t + b) * P2T1.chiX cs μ H t) :
        ∀ t : ℤ, P2T1.chiX cs μ Z t = (t - (N Z - N H)) * P2T1.chiX cs μ H t := by
      have hp : Polynomial.C (d Z : ℤ) * P₀ Z =
          Polynomial.C (d Z : ℤ) * (Polynomial.X * P₀ H) + Polynomial.C b * P₀ H := by
        apply Polynomial.eq_of_infinite_eval_eq
        refine Set.infinite_univ.mono ?_
        intro t _
        change Polynomial.eval t _ = Polynomial.eval t _
        simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,evalP]
        rw [he]; ring
      obtain ⟨hf,hl,hr⟩ := (wm Z).mp hh
      let k := d H - 1
      have hk : k+1 = d H := by dsimp only [k]; omega
      have e := congrArg (fun p : Polynomial ℤ => p.coeff (k+1)) hp
      change (Polynomial.C (d Z : ℤ) * P₀ Z).coeff (k+1) =
        (Polynomial.C (d Z : ℤ) * (Polynomial.X * P₀ H) + Polynomial.C b * P₀ H).coeff (k+1) at e
      rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul,second hf k hk,hk,second hz (d H) hr,leading hf] at e
      intro t
      apply mul_left_cancel₀ (show (d Z : ℤ) ≠ 0 by omega)
      rw [he]
      linear_combination -(P2T1.chiX cs μ H t) * e
    have commonStep {Z H : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) (hh : H ∈ walls Z) (hd : 3 ≤ d Z)
        (hs : ∀ K ∈ walls Z, ∀ t, value K t = value H t) :
        ∀ t : ℤ, P2T1.chiX cs μ Z t = (t - (N Z - N H)) * P2T1.chiX cs μ H t := by
      obtain ⟨w,hw,he⟩ := wholeRec hz
      apply affine hz hh hd (b := (d Z : ℤ) - 2 * N Z)
      intro t
      have e := singleRec w hw he (H := H) (fun K hk _ => hs K hk) t
      rw [Finset.sum_congr (s₁ := walls Z) (s₂ := walls Z) (g := fun _ => value H t)
        rfl (fun K hk => hs K hk t), Finset.sum_const,nsmul_eq_mul] at e
      apply Int.cast_injective (α := ℝ)
      dsimp only [N]
      push_cast
      dsimp only [value] at e
      linear_combination e
    let cp := P2PF.chiPoly cs μ
    have cep (Z : (Submodule ℝ (B →₀ ℝ))) (t : ℤ) : (cp Z).eval (t : ℂ) = (P2T1.chiX cs μ Z t : ℂ) :=
      HXP2C2PFAux.chiPoly_eval cs μ Z t
    have transfer {Z : (Submodule ℝ (B →₀ ℝ))} (hz : P2T1.IsFlat cs Z) (hd : 0 < d Z)
        (Q : Polynomial ℂ) (hq : ∀ H ∈ walls Z, Q ∣ cp H) : Q ∣ cp Z := by
      obtain ⟨w,_,he⟩ := wholeRec hz
      let l (H : (Submodule ℝ (B →₀ ℝ))) : Polynomial ℂ :=
        (1 + Polynomial.X) * Polynomial.C (w H : ℂ) - 2
      have e : Polynomial.C (d Z : ℂ) * cp Z = ∑ H ∈ walls Z, l H * cp H := by
        apply Polynomial.eq_of_infinite_eval_eq
        refine (Set.infinite_range_of_injective (Int.cast_injective (α := ℂ))).mono ?_
        rintro _ ⟨t,rfl⟩
        rw [Set.mem_ofPred_eq]
        have h := congrArg (fun x : ℝ => (x : ℂ)) (he t)
        dsimp only [value] at h
        push_cast at h
        simp only [l,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_finsetSum,Polynomial.eval_one,
          Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_X,cep]
        simpa using h
      have hn : (d Z : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hcut : Q ∣ Polynomial.C (d Z : ℂ) * cp Z := by
        rw [e]
        exact Finset.dvd_sum (fun H hh => dvd_mul_of_dvd_right (hq H hh) (l H))
      have h1 := dvd_mul_of_dvd_right hcut (Polynomial.C ((d Z : ℂ)⁻¹))
      rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at h1
    have keyW (Z : Submodule ℝ (B →₀ ℝ)) : HXP53AAux.wallsOf cs Z = walls Z := by
      ext H
      rw [HXP53AAux.mem_wallsOf, wm]
    simp only [keyW]
    refine ⟨fun Z hz => wholeRec hz, ?_, ?_, ?_⟩
    · intro H hh K hk t
      exact Int.cast_injective (α := ℝ) (sameTop hh hk t)
    · intro Z hz H hh hd hs t
      exact commonStep hz hh hd (fun K hk u => by
        show ((P2T1.chiX cs μ K u : ℤ) : ℝ) = (P2T1.chiX cs μ H u : ℝ)
        exact_mod_cast hs K hk u) t
    · intro Z hz hd Q hq
      exact transfer hz hd Q hq

namespace P53D

section Gram

variable {B : Type} {M : CoxeterMatrix B}

local notation "V₅" => B →₀ ℝ

local notation "A₅" => F16.simpleRoot

local notation "g₅" => F16.CoxeterMatrix.geometricForm M

private theorem off {i j : B} (h : i ≠ j) : g₅ (A₅ i) (A₅ j) ≤ 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  exact F8.PD.gram_nonpos h

private theorem edge {i j : B} (h : (F16.coxeterGraph M).Adj i j) :
    g₅ (A₅ i) (A₅ j) ≤ -1 / 2 := by
  have hh : i ≠ j ∧ M i j ≠ 2 := by
    rw [F16.coxeterGraph, SimpleGraph.fromRel_adj] at h
    rcases h with ⟨hn, hx | hx⟩
    · exact ⟨hn, hx⟩
    · exact ⟨hn, by rwa [M.symmetric]⟩
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  exact F8.PD.gram_le_neg_half hh.1 hh.2

private theorem heavy {i j : B} (h : 5 ≤ M i j) :
    g₅ (A₅ i) (A₅ j) ≤ -4 / 5 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have hm : (5 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast h
  have hpi := Real.pi_pos
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi
    (div_nonneg hpi.le (by linarith : (0 : ℝ) ≤ M i j))
    (div_le_self hpi.le (by norm_num : (1 : ℝ) ≤ 5))
    (div_le_div_of_nonneg_left hpi.le (by norm_num : (0 : ℝ) < 5) hm)
  rw [Real.cos_pi_div_five] at hh
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hlo : (11 / 5 : ℝ) ≤ Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  linarith

private theorem add_square (v : V₅) (r : ℝ) (k : B) :
    g₅ (v + r • A₅ k) (v + r • A₅ k) =
      g₅ v v + 2 * r * g₅ v (A₅ k) + r * r := by
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self]
  rw [F16.Glue.geometricForm_comm (M := M) (A₅ k) v]
  ring

/-- A lower bound on coefficients encoded by its effect on every root outside the given set. -/
private def Lower (N : CoxeterMatrix B) (S : Finset B) (v : V₅) (m : ℝ) : Prop :=
  ∀ j, j ∉ S → F16.CoxeterMatrix.geometricForm N v (A₅ j) ≤ 0 ∧
    ∀ i ∈ S, F16.CoxeterMatrix.geometricForm N v (A₅ j) ≤ m * F16.CoxeterMatrix.geometricForm N (A₅ i) (A₅ j)

private theorem lower_one (a : B) :
    Lower M {a} ((4 : ℝ) • A₅ a) 4 := by
  intro j hj
  have ha : a ≠ j := by
    intro h
    exact hj (by simp [h])
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (off ha), ?_⟩
  intro i hi
  have he := Finset.mem_singleton.mp hi
  subst i
  exact le_rfl

variable [DecidableEq B]

private theorem lower_add {S : Finset B} {v : V₅} {m r : ℝ}
    (hv : Lower M S v m) (hr : 0 ≤ r) (hle : r ≤ m) (k : B) :
    Lower M (insert k S) (v + r • A₅ k) r := by
  intro j hj
  have hjS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
  have hkj : k ≠ j := by
    intro h
    exact hj (by simp [h])
  have hk := mul_nonpos_of_nonneg_of_nonpos hr (off (M := M) hkj)
  have hh := hv j hjS
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨add_nonpos hh.1 hk, ?_⟩
  intro i hi
  rcases Finset.mem_insert.mp hi with h | h
  · subst i
    exact add_le_of_nonpos_left hh.1
  · have hij : i ≠ j := fun h' => hjS (h' ▸ h)
    exact (add_le_of_nonpos_right hk).trans
      ((hh.2 i h).trans (mul_le_mul_of_nonpos_right hle (off hij)))

variable [Fintype B]

private theorem boundary (hirr : F16.IsIrreducible M) {S : Finset B}
    (hne : S.Nonempty) (hlt : S.card < Fintype.card B) :
    ∃ i j, i ∈ S ∧ j ∉ S ∧ (F16.coxeterGraph M).Adj i j := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Finset B).card by simpa using hlt)
  obtain ⟨p⟩ := hirr.2.preconnected x y
  obtain ⟨d, -, hi, hj⟩ := p.exists_boundary_dart (S : Set B) hx hy
  exact ⟨d.fst, d.snd, hi, hj, d.adj⟩

private theorem grow (hirr : F16.IsIrreducible M) {S : Finset B} {v : V₅} {m r : ℝ}
    (hne : S.Nonempty) (hlt : S.card < Fintype.card B)
    (hv : Lower M S v m) (hr : 0 ≤ r) (hle : r ≤ m) :
    ∃ k : B, Lower M (insert k S) (v + r • A₅ k) r ∧
        g₅ (v + r • A₅ k) (v + r • A₅ k) ≤ g₅ v v + r * r - r * m := by
  obtain ⟨i, k, hi, hk, hik⟩ := boundary hirr hne hlt
  refine ⟨k, lower_add hv hr hle k, ?_⟩
  have h := ((hv k hk).2 i hi).trans
    (mul_le_mul_of_nonneg_left (edge hik) (hr.trans hle))
  rw [add_square]
  nlinarith [mul_le_mul_of_nonneg_left h hr]

variable {W : Type} [Group W] [Finite W]

private theorem impossible (cs : CoxeterSystem M W) (hirr : F16.IsIrreducible M)
    (hn : 5 ≤ Fintype.card B) {a b c : B}
    (hab : 5 ≤ M a b) (hac : (F16.coxeterGraph M).Adj a c) (hbc : b ≠ c) : False := by
  let v := (4 : ℝ) • A₅ a + (3 : ℝ) • A₅ b
  let w := v + (3 : ℝ) • A₅ c
  let S := insert c (insert b ({a} : Finset B))
  have hv : g₅ v v ≤ 29 / 5 := by
    dsimp only [v]
    rw [add_square]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      F16.Glue.geometricForm_simpleRoot_self]
    linarith [heavy hab]
  have hvc : g₅ v (A₅ c) ≤ -2 := by
    simp only [v, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    linarith [edge hac, off (M := M) hbc]
  have hw : g₅ w w ≤ 14 / 5 := by
    dsimp only [w]
    rw [add_square]
    linarith
  have lb : Lower M (insert b {a}) v 3 :=
    lower_add (lower_one (M := M) a) (by norm_num) (by norm_num) b
  have lc : Lower M S w 3 := lower_add lb (by norm_num) le_rfl c
  have hs : S.card ≤ 3 := by
    have h₁ := Finset.card_insert_le b ({a} : Finset B)
    have h₂ := Finset.card_insert_le c (insert b ({a} : Finset B))
    rw [Finset.card_singleton] at h₁
    dsimp only [S]
    omega
  obtain ⟨d, ld, hd⟩ := grow hirr (S := S) (r := 2)
    ⟨c, by simp [S]⟩ (by omega) lc (by norm_num) (by norm_num)
  have hds : (insert d S).card < Fintype.card B := by
    have := Finset.card_insert_le d S
    omega
  obtain ⟨e, -, he⟩ := grow hirr (r := 1)
    ⟨d, Finset.mem_insert_self d S⟩ hds ld (by norm_num) (by norm_num)
  let z := w + (2 : ℝ) • A₅ d + (1 : ℝ) • A₅ e
  have hz : 0 ≤ g₅ z z := by
    by_cases hzero : z = 0
    · simp [hzero]
    · exact (F16.Glue.geometricForm_pos cs z hzero).le
  dsimp only [z] at hz
  linarith only [hw, hd, he, hz]

/-- A connected finite system of rank at least five has all labels at most four. -/
theorem labels_le_four (cs : CoxeterSystem M W) (hirr : F16.IsIrreducible M)
    (hn : 5 ≤ Fintype.card B) (a b : B) : M a b ≤ 4 := by
  by_contra! h
  have hs : ({a,b} : Finset B).card < Fintype.card B := by
    have hh := Finset.card_insert_le a ({b} : Finset B)
    rw [Finset.card_singleton] at hh
    change (insert a ({b} : Finset B)).card < _
    omega
  obtain ⟨i,c,hi,hc,hic⟩ := boundary hirr (S := {a,b}) ⟨a, by simp⟩ hs
  have hbc : b ≠ c := fun h' => hc (by simp [h'])
  have hac : a ≠ c := fun h' => hc (by simp [h'])
  rcases Finset.mem_insert.mp hi with hi | hi
  · subst i
    exact impossible cs hirr hn (a := a) (b := b) (by omega) hic hbc
  · have hib := Finset.mem_singleton.mp hi
    subst i
    exact impossible cs hirr hn (a := b) (b := a) (by rw [M.symmetric]; omega) hic hac

end Gram

end P53D

namespace P53F

section Rescaling

variable {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B}

local notation "G₆" => F16.CoxeterMatrix.geometricForm

local notation "a₆" => F16.simpleRoot

local notation "V₆" => B →₀ ℝ

private def Scale (t : ℝ) : Prop := t = 1 ∨ t = Real.sqrt 2

private def IntegralEntry (N : CoxeterMatrix B) (i j : B) (s t : ℝ) : Prop :=
  ∃ z : ℤ, 2 * G₆ N (a₆ i) (a₆ j) * t = (z : ℝ) * s

private theorem leaf (cs : CoxeterSystem M W) {S : Finset B} (hs : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, (F16.coxeterGraph M).Adj i j →
      (F16.coxeterGraph M).Adj i k → j = k := by
  by_contra! h
  obtain ⟨i, hi⟩ := hs
  have hp : 0 < G₆ M (∑ j ∈ S, a₆ j) (∑ j ∈ S, a₆ j) :=
    F16.Glue.geometricForm_pos cs _ (F8.PD.sum_simpleRoot_ne_zero hi)
  have hnp := F8.PD.geometricForm_sum_nonpos (M := M) S (by
    intro k hk
    obtain ⟨x, hx, y, hy, ha, hb, hne⟩ := h k hk
    exact ⟨x, y, hne, hx, hy, ha, hb⟩)
  exact (not_le.mpr hp) hnp

private theorem choose_scale (cs : CoxeterSystem M W)
    (hb : ∀ i j, M i j ≤ 4) {i j : B} (ha : (F16.coxeterGraph M).Adj i j)
    {t : ℝ} (ht : Scale t) :
    ∃ s : ℝ, Scale s ∧ IntegralEntry M i j s t ∧ IntegralEntry M j i t s := by
  have hn : i ≠ j ∧ M i j ≠ 2 := F8.PD.coxeterGraph_adj_iff.mp ha
  have hp := orderOf_pos (cs.simple i * cs.simple j)
  rw [F16.Glue.orderOf_simple_mul_simple] at hp
  have h1 := M.off_diagonal i j hn.1
  have h2 := hn.2
  have h4 := hb i j
  have hc : M i j = 3 ∨ M i j = 4 := by omega
  have hsym := F16.Glue.geometricForm_comm (M := M) (a₆ j) (a₆ i)
  rcases hc with hc | hc
  · have hg : G₆ M (a₆ i) (a₆ j) = -1 / 2 := by
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hc]
      norm_num [Real.cos_pi_div_three]
    refine ⟨t, ht, ⟨-1, ?_⟩, ⟨-1, ?_⟩⟩
    · rw [hg]
      push_cast
      ring
    · rw [hsym, hg]
      push_cast
      ring
  · have hg : G₆ M (a₆ i) (a₆ j) = -(Real.sqrt 2 / 2) := by
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hc]
      norm_num [Real.cos_pi_div_four]
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rcases ht with ht | ht
    · refine ⟨Real.sqrt 2, Or.inr rfl, ⟨-1, ?_⟩, ⟨-2, ?_⟩⟩
      · rw [ht, hg]
        push_cast
        ring
      · rw [ht, hsym, hg]
        push_cast
        linarith
    · refine ⟨1, Or.inl rfl, ⟨-2, ?_⟩, ⟨-1, ?_⟩⟩
      · rw [ht, hg]
        push_cast
        linarith
      · rw [ht, hsym, hg]
        push_cast
        ring

private theorem extend_scales (cs : CoxeterSystem M W)
    (hb : ∀ i j, M i j ≤ 4) (S : Finset B) :
    ∃ s : B → ℝ, (∀ i, Scale (s i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, (F16.coxeterGraph M).Adj i j →
        IntegralEntry M i j (s i) (s j) := by
  classical
  refine Finset.strongInductionOn S ?_
  intro T ih
  by_cases ht : T.Nonempty
  · obtain ⟨k, hk, unique⟩ := leaf cs ht
    obtain ⟨s, hs, hsint⟩ := ih (T.erase k) (Finset.erase_ssubset hk)
    obtain ⟨u, hu, hadj⟩ :
        ∃ u, Scale u ∧ ∀ j ∈ T, (F16.coxeterGraph M).Adj k j →
          IntegralEntry M k j u (s j) ∧ IntegralEntry M j k (s j) u := by
      by_cases had : ∃ j ∈ T, (F16.coxeterGraph M).Adj k j
      · obtain ⟨j, hj, ha⟩ := had
        obtain ⟨v, hv, hpair⟩ := choose_scale cs hb ha (hs j)
        refine ⟨v, hv, ?_⟩
        intro l hl hal
        rw [unique l hl j hj hal ha]
        exact hpair
      · exact ⟨1, Or.inl rfl, fun j hj ha => (had ⟨j, hj, ha⟩).elim⟩
    let f : B → ℝ := fun i => if i = k then u else s i
    refine ⟨f, ?_, ?_⟩
    · intro i
      by_cases he : i = k
      · simpa only [f, if_pos he] using hu
      · simpa only [f, if_neg he] using hs i
    intro i hi j hj ha
    by_cases he : i = k
    · subst i
      have hn : j ≠ k := ha.ne.symm
      simpa only [f, if_pos rfl, if_neg hn] using (hadj j hj ha).1
    by_cases he' : j = k
    · subst j
      simpa only [f, if_pos rfl, if_neg he] using (hadj i hi ha.symm).2
    simpa only [f, if_neg he, if_neg he'] using hsint i
      (Finset.mem_erase.mpr ⟨he, hi⟩) j (Finset.mem_erase.mpr ⟨he', hj⟩) ha
  · exact ⟨fun _ => 1, fun _ => Or.inl rfl, fun i hi => (ht ⟨i, hi⟩).elim⟩

private theorem span_stable (cs : CoxeterSystem M W) (s : B → ℝ)
    (h : ∀ i j, IntegralEntry M i j (s i) (s j)) :
    let L := Submodule.span ℤ (Set.range (fun i => s i • a₆ i))
    ∀ w : W, ∀ x ∈ L, F16.CoxeterSystem.geometricRepresentation cs w x ∈ L := by
  let L := Submodule.span ℤ (Set.range (fun i => s i • a₆ i))
  let σ := F16.CoxeterSystem.geometricRepresentation cs
  have hg (i : B) : s i • a₆ i ∈ L := Submodule.subset_span ⟨i, rfl⟩
  have hs (i : B) (x : V₆) (hx : x ∈ L) : σ (cs.simple i) x ∈ L := by
    refine Submodule.span_induction
        (p := fun v _ => σ (cs.simple i) v ∈ L) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      obtain ⟨z, hz⟩ := h i j
      have hcoef : 2 * G₆ M (a₆ i) (s j • a₆ j) = (z : ℝ) * s i := by
        rw [map_smul, smul_eq_mul, ← hz]
        ring
      change F16.CoxeterSystem.geometricRepresentation cs (cs.simple i)
        (s j • a₆ j) ∈ L
      rw [F16.Glue.geometricRepresentation_simple_apply, hcoef, mul_smul,
        Int.cast_smul_eq_zsmul]
      exact L.sub_mem (hg j) (L.smul_mem z (hg i))
    · rw [map_zero]
      exact L.zero_mem
    · intro x y _ _ h₁ h₂
      rw [map_add]
      exact L.add_mem h₁ h₂
    · intro z x _ hx
      rw [map_zsmul]
      exact L.smul_mem z hx
  change ∀ w : W, ∀ x ∈ L, σ w x ∈ L
  intro w
  refine cs.simple_induction_left (p := fun u => ∀ y ∈ L, σ u y ∈ L) w ?_ ?_
  · intro x hx
    rw [map_one]
    exact hx
  · intro v i hv x hx
    rw [map_mul]
    exact hs i _ (hv x hx)

/-- An integral simple-root rescaling for the actual geometric representation. -/
def IntegralForm (cs : CoxeterSystem M W) : Prop :=
  ∃ s : B → ℝ, (∀ i, s i = 1 ∨ s i = Real.sqrt 2) ∧
    (∀ i j, ∃ z : ℤ, 2 * G₆ M (a₆ i) (a₆ j) * s j = (z : ℝ) * s i) ∧
    (let L := Submodule.span ℤ (Set.range (fun i => s i • a₆ i))
     ∀ w : W, ∀ x ∈ L, F16.CoxeterSystem.geometricRepresentation cs w x ∈ L)

/-- All Coxeter labels at most four suffice in a finite system. -/
theorem integral_form_of_labels [Fintype B] (cs : CoxeterSystem M W)
    (hb : ∀ i j, M i j ≤ 4) : IntegralForm cs := by
  obtain ⟨s, hs, hint⟩ := extend_scales cs hb Finset.univ
  have ha (i j : B) : IntegralEntry M i j (s i) (s j) := by
    by_cases he : i = j
    · subst j
      refine ⟨2, ?_⟩
      rw [F16.Glue.geometricForm_simpleRoot_self]
      norm_num
    by_cases hm : M i j = 2
    · refine ⟨0, ?_⟩
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hm]
      norm_num [Real.cos_pi_div_two]
    have had : (F16.coxeterGraph M).Adj i j := by
      rw [F16.coxeterGraph, SimpleGraph.fromRel_adj]
      exact ⟨he, Or.inl hm⟩
    exact hint i (Finset.mem_univ i) j (Finset.mem_univ j) had
  exact ⟨s, hs, ha, span_stable cs s ha⟩

/-- A finite irreducible system of rank at least five admits an integral form. -/
theorem integral_form [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (hirr : F16.IsIrreducible M) (hn : 5 ≤ Fintype.card B) : IntegralForm cs :=
  integral_form_of_labels cs (P53D.labels_le_four cs hirr hn)

end Rescaling

end P53F

namespace P53G

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "G₇" => F16.CoxeterMatrix.geometricForm M

local notation "a₇" => F16.simpleRoot

local notation "σ₇" => F16.CoxeterSystem.geometricRepresentation

local notation "V₇" => B →₀ ℝ

private theorem lattice_pairing (s : B → ℝ)
    (hint : ∀ i j, ∃ z : ℤ, 2 * G₇ (a₇ i) (a₇ j) * s j = (z : ℝ) * s i)
    (i : B) (x : V₇) (hx : x ∈ Submodule.span ℤ (Set.range (fun j => s j • a₇ j))) :
    ∃ z : ℤ, 2 * G₇ (a₇ i) x = (z : ℝ) * s i := by
  refine Submodule.span_induction
    (p := fun y _ => ∃ z : ℤ, 2 * G₇ (a₇ i) y = (z : ℝ) * s i) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩
    obtain ⟨z, hz⟩ := hint i j
    refine ⟨z, ?_⟩
    rw [map_smul, smul_eq_mul, ← hz]
    ring
  · exact ⟨0, by simp⟩
  · rintro y u _ _ ⟨z, hz⟩ ⟨k, hk⟩
    refine ⟨z+k, ?_⟩
    rw [map_add, mul_add, hz, hk, Int.cast_add, add_mul]
  · rintro k y _ ⟨z, hz⟩
    refine ⟨k*z, ?_⟩
    rw [map_zsmul, zsmul_eq_mul, Int.cast_mul]
    linear_combination (k : ℝ) * hz

private theorem ratio_sign {s u t : ℝ} {z : ℤ}
    (hs : s = 1 ∨ s = Real.sqrt 2) (hu : u = 1 ∨ u = Real.sqrt 2)
    (hint : 2 * t = (z : ℝ)) (hn : t^2 * s^2 = u^2) : t = 1 ∨ t = -1 := by
  have sqtwo : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have bound : (2 : ℝ) ≤ (z : ℝ)^2 ∧ (z : ℝ)^2 ≤ 8 := by
    rw [← hint]
    rcases hs with hs | hs <;> rcases hu with hu | hu <;>
      rw [hs, hu] at hn <;> simp only [sqtwo, one_pow, mul_one] at hn <;>
      constructor <;> nlinarith
  have hb : (2 : ℤ) ≤ z^2 ∧ z^2 ≤ 8 := by exact_mod_cast bound
  have h₁ : z < 3 := by nlinarith [hb.2]
  have h₂ : -3 < z := by nlinarith [hb.2]
  have hz : z = 2 ∨ z = -2 := by
    by_contra! hc
    have hlo : -1 ≤ z := by omega
    have hhi : z ≤ 1 := by omega
    nlinarith [hb.1]
  rcases hz with hz | hz
  · left
    rw [hz] at hint
    norm_num at hint
    linarith
  · right
    rw [hz] at hint
    norm_num at hint
    linarith

theorem all_roots (cs : CoxeterSystem M W) (h : P53F.IntegralForm cs) :
    WeylRoots cs := by
  obtain ⟨s, hs, hint, hL⟩ := h
  have hpos (i : B) : 0 < s i := by
    rcases hs i with hi | hi
    · rw [hi]
      norm_num
    · rw [hi]
      exact Real.sqrt_pos.mpr (by norm_num)
  refine ⟨s, hpos, ?_⟩
  intro w v i j
  let L := Submodule.span ℤ (Set.range (fun k => s k • a₇ k))
  have hx : s j • a₇ j ∈ L := Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨z, hz⟩ := lattice_pairing (M := M) s hint i _ (hL w⁻¹ _ (hL v _ hx))
  have he : G₇ (σ₇ cs w (a₇ i)) (σ₇ cs v (a₇ j)) =
      G₇ (a₇ i) (σ₇ cs w⁻¹ (σ₇ cs v (a₇ j))) := by
    have ha := F16.Glue.geometricForm_geometricRepresentation cs w
      (a₇ i) (σ₇ cs w⁻¹ (σ₇ cs v (a₇ j)))
    rw [F16.Glue.geometricRepresentation_apply_inv_apply] at ha
    exact ha
  have pair : 2 * G₇ (σ₇ cs w (a₇ i)) (σ₇ cs v (a₇ j)) * s j = (z : ℝ) * s i := by
    simp only [map_smul, smul_eq_mul] at hz
    rw [he, ← hz]
    ring
  refine ⟨⟨z, pair⟩, ?_⟩
  intro t ht
  have hlin := congrArg (G₇ (σ₇ cs w (a₇ i))) ht
  simp only [map_smul, smul_eq_mul, F16.Glue.geometricForm_root_self, mul_one] at hlin
  have hz' : 2 * t = (z : ℝ) := by
    apply mul_right_cancel₀ (hpos i).ne'
    linear_combination pair + 2 * hlin
  have hnorm := congrArg (fun x : V₇ => G₇ x x) ht
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
    F16.Glue.geometricForm_root_self, mul_one] at hnorm
  apply ratio_sign (hs i) (hs j) hz'
  linear_combination hnorm

theorem high_rank [Finite W] [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (hirr : F16.IsIrreducible M) (h : 5 ≤ Fintype.card B) : WeylRoots cs :=
  all_roots cs (P53F.integral_form cs hirr h)

end P53G
