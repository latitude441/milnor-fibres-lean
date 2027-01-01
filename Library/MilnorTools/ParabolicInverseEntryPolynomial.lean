/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.LayerCounts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The numbers of faces of a given type, and their polynomial

`F(X; m)` is the number of the faces of the word of level `m` whose complement has the type of the flat `X`, and `k = dim X`. `c` is the Coxeter element and `h` its order.

HAND PROOF of `unitProof_P2L3B`.
1. Let `H_t` be the matrix on the noncrossing partitions with the entry `a` at `(x, x t)` when the length goes up by 1. The product of the matrices `1 + H_t` over the interior letters `t` of the word is the sum over the subwords. Its entry from `1` to `p` counts the reduced subwords with the product `p`, with the sign `(-1)^(ℓ(p))` when `a = -1`. By the factorization of the zeta matrix over one period, this product is the power `m` of the inverse zeta matrix. For `p = 1` use the empty subword (`positive_products_identity`).
2. `lemma3I_of_lemma2_first_claim`. Let `U` be the set of the labels of the letters that a face has in the two end blocks. Each simple reflection occurs exactly once in the end blocks (`endpoint_bijOn`). Removal of these letters from the word and from `c` gives the parabolic Coxeter element of `S - U` (`parabolic_top_split`, `augment_product`, `cut_product`). So step 1 counts the faces with the end set `U`: the number is a sign times the kernel number `K` of `W_(S - U)` at `-m`.
3. `Fall_eq_sum_FU`. Each face has exactly one end set, so `F(X; m)` is the sum over `U`.
4. `KnegU_polynomial`. The zeta matrix minus 1 is nilpotent. So the entries of the powers of its inverse are polynomials in `m`, by the binomial theorem.
5. `even_double_count`. For even `m` the conjugation by `c` moves the word by two blocks, and carries the faces to faces of the same type (`even_face_rotation`, `rotated_product`). So two blocks at distance 2 have the same number of marked letters. A face has `k` letters and there are `mh + 2` blocks. This gives `2 k F(X; m) = (m h + 2) ∑_U |U| F_U(X; m)`.
6. `count_from_even`. By steps 2, 3 and 4 both sides are polynomials on the integers `m ≥ 1`. They agree at all positive even integers, so they agree for all `m ≥ 1`.
7. `polynomial_of_count`. For `k ≥ 1` divide by `2k`. The polynomial of `F(X; m)` has the factor `m h + 2`, so it is zero at `m = -2/h`. For `k = 0` the number is 1 (`Fall_of_finrank_zero`).

FIDELITY STATEMENT. This is a support file . The paper does not print its theorem. In Lean the polynomial has rational coefficients, and the equality with it is stated for the integers `m ≥ 1`.
-/

namespace P2L3B

open Finset F1 F16

/-- For every finite irreducible Coxeter group, every bipartition and every
subspace `X` (`k = dim X`): `2 k F(X; m) = (m h + 2) ∑_U |U| s_U K(W_(S - U), X; -m)` for every `m ≥ 1`; and `F(X; m)` is a
polynomial in `m` which, for `k ≥ 1`, vanishes at `m = -2/h`. -/
def LEM3II : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
    ∀ (X : Submodule ℝ (B →₀ ℝ)),
      (∀ m : ℕ, 1 ≤ m →
        2 * (Module.finrank ℝ X : ℤ) * (P2L3.Fall cs χ X m : ℤ) =
          ((m : ℤ) * (P2L2.hC χ : ℤ) + 2) *
            ∑ U : Finset B, (U.card : ℤ) * P2L3.sU (Module.finrank ℝ X) U * P2L3.KnegU cs χ U X m) ∧
      ∃ P : Polynomial ℚ, (∀ m : ℕ, 1 ≤ m → ((P2L3.Fall cs χ X m : ℤ) : ℚ) = P.eval (m : ℚ)) ∧
        (1 ≤ Module.finrank ℝ X → P.eval (-2 / (P2L2.hC χ : ℚ)) = 0)

def UNIT_P2L3B : Prop := LEM3II

end P2L3B

namespace HXP2L3BAux

open Classical Finset Polynomial

section Parabolic

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (U : Finset B)

omit [Fintype B] [DecidableEq B] in
/-- A nonzero strict zeta entry raises reflection length. -/
private theorem nilpotent_of_interval (q : W)
    (Z : Matrix {x : W // PRINTBR.absOrd cs x q} {x : W // PRINTBR.absOrd cs x q} ℤ)
    (hZ : ∀ x y, Z x y = if PRINTBR.absOrd cs x.1 y.1 then 1 else 0) : IsNilpotent (Z - 1) := by
  let r (x : {x : W // PRINTBR.absOrd cs x q}) := PRINTBR.reflLen cs x.1
  let N := Z - 1
  have raises (x y : {x : W // PRINTBR.absOrd cs x q}) (h : N x y ≠ 0) : r x < r y := by
    by_cases e : x = y
    · subst y
      have hx : PRINTBR.absOrd cs x.val x.val := by
        simp [PRINTBR.absOrd, show PRINTBR.reflLen cs 1 = 0 from F9.Carter.reflLength_one cs]
      exact (h (by simp [N, hZ, hx])).elim
    by_cases lexy : PRINTBR.absOrd cs x.val y.val
    · have ne : x.val⁻¹ * y.val ≠ 1 := fun he => e (Subtype.ext (inv_mul_eq_one.mp he))
      have pos : 0 < PRINTBR.reflLen cs (x.val⁻¹ * y.val) :=
        Nat.pos_of_ne_zero (fun h => ne ((F48.RlApi.reflLength_eq_zero_iff cs _).mp h))
      change r x + PRINTBR.reflLen cs (x.val⁻¹ * y.val) = r y at lexy
      omega
    · exact (h (by simp [N, hZ, lexy, e])).elim
  have support (k : ℕ) (x y : {x : W // PRINTBR.absOrd cs x q}) (hlt : r y < r x + k) : (N ^ k) x y = 0 := by
    induction k generalizing y with
    | zero =>
      have hne : x ≠ y := by rintro rfl; omega
      simp [hne]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : N z y = 0
      · rw [hz, mul_zero]
      · have := raises z y hz
        rw [ih z (by omega), zero_mul]
  refine ⟨PRINTBR.reflLen cs q + 1, ?_⟩
  ext x y
  apply support
  have bound := y.property
  change r y + _ = PRINTBR.reflLen cs q at bound
  omega

private theorem parabolic_zeta_nilpotent : IsNilpotent (P2L3.zetaU χ U - 1) :=
  nilpotent_of_interval cs (P2L3.gU χ U) _ (fun _ _ => rfl)

/-- Natural powers of the integer inverse are finite binomial expansions.
The coefficients are the integer entries of powers of the inverse minus one. -/
private theorem parabolic_inverse_entry_polynomial (u w : P2L3.NCU χ U) :
    ∃ p : Polynomial ℚ, ∀ m : ℕ, ((((P2L3.zetaU χ U)⁻¹ ^ m) u w : ℤ) : ℚ) = p.eval (m : ℚ) := by
  let A := P2L3.zetaU χ U
  let T := A⁻¹ - 1
  have hN : IsNilpotent (A - 1) := parabolic_zeta_nilpotent cs χ U
  have hunit : IsUnit A := by simpa only [sub_add_cancel] using hN.isUnit_add_one
  have hdet := A.isUnit_iff_isUnit_det.mp hunit
  have hcomm : Commute A⁻¹ A := (A.nonsing_inv_mul hdet).trans (A.mul_nonsing_inv hdet).symm
  have hT : IsNilpotent T := by
    have hprod : T = A⁻¹ * (1 - A) := by simp [T, mul_sub, A.nonsing_inv_mul hdet]
    rw [hprod]
    apply ((Commute.one_right A⁻¹).sub_right hcomm).isNilpotent_mul_left
    simpa only [neg_sub] using hN.neg
  obtain ⟨d, hd⟩ := hT
  refine ⟨∑ j ∈ Finset.range d, Ring.choose (Polynomial.X : Polynomial ℚ) j *
    C (((T ^ j) u w : ℤ) : ℚ), ?_⟩
  intro m
  have expand : A⁻¹ ^ m = ∑ j ∈ Finset.range (m + 1), m.choose j • T ^ j := by
    have he := (Commute.one_right T).add_pow m
    rw [show T + 1 = A⁻¹ from sub_add_cancel _ _] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro j _
    rw [one_pow, mul_one, nsmul_eq_mul, Nat.cast_comm]
  have cutoff : A⁻¹ ^ m = ∑ j ∈ Finset.range d, m.choose j • T ^ j := by
    rw [expand]
    apply Finset.sum_congr_of_eq_on_inter
    · intro j _ hj
      rw [pow_eq_zero_of_le (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))) hd, smul_zero]
    · intro j _ hj
      have hlt : m < j := by simp only [Finset.mem_range, not_lt] at hj; omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · intros; rfl
  change (((A⁻¹ ^ m) u w : ℤ) : ℚ) = _
  rw [cutoff, Matrix.sum_apply, Int.cast_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  have hc := Ring.map_choose (Polynomial.evalRingHom (m : ℚ)) (Polynomial.X : Polynomial ℚ) j
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Ring.choose_natCast] at hc
  simp [hc, Matrix.smul_apply]

theorem KnegU_polynomial (X : Submodule ℝ (B →₀ ℝ)) :
    ∃ p : Polynomial ℚ, ∀ m : ℕ, (P2L3.KnegU cs χ U X m : ℚ) = p.eval (m : ℚ) := by
  choose P hP using parabolic_inverse_entry_polynomial cs χ U
  let selected (u w : P2L3.NCU χ U) : Prop :=
    P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ w.val = P2L3.gU χ U
  refine ⟨∑ u, ∑ w, if selected u w then P u w else 0, ?_⟩
  intro m
  simp only [P2L3.KnegU, Int.cast_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro w _
  by_cases hs : P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ w.val = P2L3.gU χ U
  · simpa [selected, hs] using hP u w m
  · simp [selected, hs]

end Parabolic

section Faces

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem type_finrank {X Y : Submodule ℝ (B →₀ ℝ)} (h : P2L2.SameType cs X Y) :
    Module.finrank ℝ Y = Module.finrank ℝ X := by
  obtain ⟨u, rfl⟩ := h
  have hinj : Function.Injective (HXPRINTBR.sg cs u) :=
    Function.LeftInverse.injective (HXPRINTBR.sg_inv_sg cs u)
  exact (Submodule.equivMapOfInjective (HXPRINTBR.sg cs u) hinj X).finrank_eq.symm

omit [DecidableEq B] [DecidableEq W] in
private theorem typed_face_card {X : Submodule ℝ (B →₀ ℝ)} {m : ℕ}
    {f : Finset (Fin (P2L2.word χ m).length)} (hf : P2L2.IsFace χ m f)
    (ht : P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ m f)⁻¹ * PRINTBR.coxC χ))) :
    f.card = Module.finrank ℝ X := by
  obtain ⟨hl, ha⟩ := hf
  have hc : PRINTBR.reflLen cs (PRINTBR.coxC χ) = Fintype.card B := F48.Ncc.reflLength_cox cs χ
  have hr : PRINTBR.reflLen cs _ + Module.finrank ℝ (PRINTBR.fixSp cs
      ((P2L2.prodL χ m f)⁻¹ * PRINTBR.coxC χ)) = Fintype.card B :=
    F48.RlApi.reflLength_add_finrank_ker cs _
  rw [type_finrank cs ht] at hr
  rw [PRINTBR.absOrd, hc, hl] at ha
  omega

omit [DecidableEq B] [DecidableEq W] in
/-- In dimension zero the empty face is the unique face of the specified type. -/
private theorem Fall_of_finrank_zero (X : Submodule ℝ (B →₀ ℝ)) (hk : Module.finrank ℝ X = 0) (m : ℕ) :
    P2L3.Fall cs χ X m = 1 := by
  have hfix : PRINTBR.fixSp cs (PRINTBR.coxC χ) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have h := F48.RlApi.reflLength_add_finrank_ker cs (PRINTBR.coxC χ)
    change PRINTBR.reflLen cs (PRINTBR.coxC χ) + Module.finrank ℝ (PRINTBR.fixSp cs _) = _ at h
    rw [show PRINTBR.reflLen cs (PRINTBR.coxC χ) = Fintype.card B from F48.Ncc.reflLength_cox cs χ] at h
    omega
  have hX := Submodule.finrank_eq_zero.mp hk
  have hp : P2L2.prodL χ m ∅ = 1 := by simp [P2L2.prodL]
  unfold P2L3.Fall
  suffices hs : {f : Finset (Fin (P2L2.word χ m).length) | P2L2.IsFace χ m f ∧
      P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ m f)⁻¹ * PRINTBR.coxC χ))} = {∅} by
    simp [hs]
  ext f
  constructor
  · rintro ⟨hf, ht⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp ((typed_face_card cs χ hf ht).trans hk))
  · rintro (rfl : f = ∅)
    constructor
    · constructor
      · rw [hp, Finset.card_empty]
        exact F9.Carter.reflLength_one cs
      · rw [hp]
        exact F48.RlApi.absLe_one_left cs _
    · refine ⟨1, ?_⟩
      simp [hp, hfix, hX]

omit [Fintype W] [DecidableEq W] in
/-- Deleting simple reflections bounds the reflection length of the new top. -/
private theorem gU_length_bound (U : Finset B) :
    PRINTBR.reflLen cs (P2L3.gU χ U) ≤ Fintype.card B - U.card := by
  let K := Finset.univ.filter (fun i => χ.colour i = true ∧ i ∉ U)
  let J := Finset.univ.filter (fun i => χ.colour i = false ∧ i ∉ U)
  have hd : Disjoint K J := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp [K] at hi
    simp [J, hi.1] at hj
  have hu : K ∪ J = Finset.univ \ U := by
    ext i
    cases hc : χ.colour i <;> simp [K, J, hc]
  let l := (K.toList ++ J.toList).map cs.simple
  have hp : l.prod = P2L3.gU χ U := by simp [l, K, J, P2L3.gU]
  have hlen : l.length = Fintype.card B - U.card := by
    simp only [l, List.length_map, List.length_append, Finset.length_toList]
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ]
  rw [← hp, ← hlen]
  apply F48.RlApi.reflLength_le_length
  intro t ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact cs.isReflection_simple i

private theorem KnegU_eq_zero_of_dim_lt (U : Finset B) (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ)
    (hd : Module.finrank ℝ X < U.card) : P2L3.KnegU cs χ U X m = 0 := by
  unfold P2L3.KnegU
  apply Finset.sum_eq_zero
  intro u _
  have hn : ¬ P2L2.SameType cs X (PRINTBR.fixSp cs u.val) := by
    intro ht
    have hc : PRINTBR.reflLen cs u.val + Module.finrank ℝ (PRINTBR.fixSp cs u.val) = Fintype.card B :=
      F48.RlApi.reflLength_add_finrank_ker cs _
    rw [type_finrank cs ht] at hc
    have hu := u.property
    unfold PRINTBR.absOrd at hu
    have := gU_length_bound cs χ U
    have := U.card_le_univ
    omega
  simp [hn]

end Faces

section Word

variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

omit [Fintype W] [DecidableEq W] in
private theorem block_after_pairs (n i : ℕ) :
    P2L2.blk χ (2 * n + i) = (P2L2.blk χ i).map (MulAut.conj ((PRINTBR.coxC χ ^ n)⁻¹)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + i = (2 * n + i) + 2 by omega, P2L2.blk, ih, List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, MulAut.conj_apply, inv_inv, pow_succ, mul_inv_rev]
    group

omit [Fintype W] [DecidableEq W] in
private theorem block_after_even_periods (n i : ℕ) :
    P2L2.blk χ ((2 * n) * P2L2.hC χ + i) = P2L2.blk χ i := by
  rw [mul_assoc, block_after_pairs, Nat.mul_comm n, pow_mul]
  simp [P2L2.hC, pow_orderOf_eq_one]

omit [Fintype W] [DecidableEq W] in
private theorem block_reflection (i : ℕ) : ∀ t ∈ P2L2.blk χ i, cs.IsReflection t := by
  match i with
  | 0 | 1 =>
    intro t ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact cs.isReflection_simple j
  | i + 2 =>
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    simpa only [inv_inv] using HXPRINTBR.isRefl_conj cs (PRINTBR.coxC χ)⁻¹ (block_reflection i s hs)

omit [Fintype W] [DecidableEq W] in
private theorem block_nodup (i : ℕ) : (P2L2.blk χ i).Nodup := by
  match i with
  | 0 | 1 => exact List.Nodup.map (F16.Glue.simple_injective cs) (Finset.nodup_toList _)
  | i + 2 =>
    apply List.Nodup.map _ (block_nodup i)
    intro a b he
    exact mul_left_cancel (mul_right_cancel he)

omit [Fintype W] [DecidableEq W] in
private theorem word_nodup (m : ℕ) : (P2L2.word χ m).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => (block_nodup χ i).map (fun _ _ h => congrArg Prod.snd h), ?_⟩
  apply List.nodup_range.imp
  intro i j hn x hi hj
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
  obtain ⟨b, _, he⟩ := List.mem_map.mp hj
  exact hn (congrArg Prod.fst he.symm)

omit [Fintype W] [DecidableEq W] in
private theorem letter_in_block (m : ℕ) (k : Fin (P2L2.word χ m).length) :
    let x := (P2L2.word χ m).get k
    x.1 < m * P2L2.hC χ + 2 ∧ x.2 ∈ P2L2.blk χ x.1 := by
  have h := List.get_mem (P2L2.word χ m) k
  obtain ⟨i, hi, ht⟩ := List.mem_flatMap.mp h
  obtain ⟨t, ht, he⟩ := List.mem_map.mp ht
  dsimp only
  rw [← he]
  exact ⟨List.mem_range.mp hi, ht⟩

private theorem selected_length {n : ℕ} (f : Finset (Fin n)) :
    ((List.finRange n).filter (fun k => decide (k ∈ f))).length = f.card := by
  let l := (List.finRange n).filter (fun k => decide (k ∈ f))
  have hn : l.Nodup := (List.nodup_finRange n).filter _
  have he : l.toFinset = f := by ext; simp [l]
  exact (List.toFinset_card_of_nodup hn).symm.trans (congrArg Finset.card he)

omit [Fintype W] [DecidableEq W] in
private theorem product_length_le (m : ℕ) (f : Finset (Fin (P2L2.word χ m).length)) :
    PRINTBR.reflLen cs (P2L2.prodL χ m f) ≤ f.card := by
  unfold P2L2.prodL
  apply le_trans (F48.RlApi.reflLength_le_length cs _ ?_)
  · rw [List.length_map, selected_length]
  · intro t ht
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
    exact block_reflection χ _ _ (letter_in_block χ m k).2

end Word

section Products

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem type_conjugate {b : W} (v : W) {X : Submodule ℝ (B →₀ ℝ)}
    (ht : P2L2.SameType cs X (PRINTBR.fixSp cs b)) :
    P2L2.SameType cs X (PRINTBR.fixSp cs (v * b * v⁻¹)) := by
  obtain ⟨u, hu⟩ := ht
  refine ⟨v * u, ?_⟩
  ext y
  constructor
  · intro hy
    have hy' := HXPRINTBR.mem_fix.mp hy
    simp only [HXPRINTBR.sg_mul] at hy'
    have hf : HXPRINTBR.sg cs v⁻¹ y ∈ PRINTBR.fixSp cs b := by
      apply HXPRINTBR.mem_fix.mpr
      simpa only [HXPRINTBR.sg_inv_sg] using congrArg (HXPRINTBR.sg cs v⁻¹) hy'
    rw [hu] at hf
    obtain ⟨x, hx, he⟩ := hf
    refine ⟨x, hx, ?_⟩
    change HXPRINTBR.sg cs (v * u) x = y
    rw [HXPRINTBR.sg_mul, show HXPRINTBR.sg cs u x = _ from he, HXPRINTBR.sg_sg_inv]
  · rintro ⟨x, hx, rfl⟩
    have hf : HXPRINTBR.sg cs u x ∈ PRINTBR.fixSp cs b := hu ▸ ⟨x, hx, rfl⟩
    apply HXPRINTBR.mem_fix.mpr
    change HXPRINTBR.sg cs (v * b * v⁻¹) (HXPRINTBR.sg cs (v * u) x) = HXPRINTBR.sg cs (v * u) x
    simp only [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, HXPRINTBR.mem_fix.mp hf]

/-- Moving a selected prefix behind its suffix conjugates the complement by
the suffix. The upper bound by the number of selected letters forces equality. -/
private theorem rotated_product {g a v : W} {k : ℕ} {X : Submodule ℝ (B →₀ ℝ)}
    (hp : PRINTBR.reflLen cs (a * v) = k) (ha : PRINTBR.absOrd cs (a * v) g)
    (ht : P2L2.SameType cs X (PRINTBR.fixSp cs ((a * v)⁻¹ * g)))
    (bound : PRINTBR.reflLen cs (g * v * g⁻¹ * a) ≤ k) :
    PRINTBR.reflLen cs (g * v * g⁻¹ * a) = k ∧ PRINTBR.absOrd cs (g * v * g⁻¹ * a) g ∧
      P2L2.SameType cs X (PRINTBR.fixSp cs ((g * v * g⁻¹ * a)⁻¹ * g)) := by
  let p := g * v * g⁻¹ * a
  have he : p⁻¹ * g = v * ((a * v)⁻¹ * g) * v⁻¹ := by dsimp [p]; group
  have hl : PRINTBR.reflLen cs (p⁻¹ * g) = PRINTBR.reflLen cs ((a * v)⁻¹ * g) := by
    rw [he, HXPRINTBR.reflLen_conj]
  have tri : PRINTBR.reflLen cs g ≤ PRINTBR.reflLen cs p + PRINTBR.reflLen cs (p⁻¹ * g) := by
    have h := F48.RlApi.reflLength_mul_le cs p (p⁻¹ * g)
    rwa [mul_inv_cancel_left] at h
  change PRINTBR.reflLen cs p ≤ k at bound
  change PRINTBR.reflLen cs p = k ∧ PRINTBR.absOrd cs p g ∧ P2L2.SameType cs X (PRINTBR.fixSp cs (p⁻¹ * g))
  unfold PRINTBR.absOrd at ha ⊢
  exact ⟨by omega, by omega, he ▸ type_conjugate cs v ht⟩

end Products

section Rotation

variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

private def moveLetter (g : W) (s : ℕ) (x : ℕ × W) : ℕ × W :=
  if x.1 < 2 then (s + x.1, x.2) else (x.1 - 2, g * x.2 * g⁻¹)

omit [Fintype W] [DecidableEq W] in
private theorem split_rotated_word (n : ℕ) :
    let m := 2 * n
    let s := m * P2L2.hC χ
    let move := moveLetter (PRINTBR.coxC χ) s
    ∃ A D : List (ℕ × W), P2L2.word χ m = A ++ D ∧
      P2L2.word χ m = D.map move ++ A.map move ∧
      (∀ x ∈ A, x.1 < 2) ∧ (∀ x ∈ D, 2 ≤ x.1) := by
  let s := (2 * n) * P2L2.hC χ
  let tag (i : ℕ) := (P2L2.blk χ i).map (Prod.mk i)
  let move := moveLetter (PRINTBR.coxC χ) s
  let A := (List.range 2).flatMap tag
  let D := (List.range s).flatMap (fun i => tag (2 + i))
  have splitAt (a b : ℕ) : (List.range (a + b)).flatMap tag =
      (List.range a).flatMap tag ++ (List.range b).flatMap (fun i => tag (a + i)) := by
    rw [List.range_add, List.flatMap_append, List.flatMap_map]
  have split₀ : P2L2.word χ (2 * n) = A ++ D := by
    change (List.range (s + 2)).flatMap tag = _
    rw [Nat.add_comm s 2]
    exact splitAt 2 s
  have lower (i : ℕ) : (tag (2 + i)).map move = tag i := by
    simp only [tag, Nat.add_comm 2 i, P2L2.blk, List.map_map]
    apply List.map_congr_left
    intro t _
    simp [move, moveLetter, Function.comp_def, mul_assoc]
  have wrap (i : ℕ) (hi : i < 2) : (tag i).map move = tag (s + i) := by
    simp [tag, s, block_after_even_periods, List.map_map, move, moveLetter, hi, Function.comp_def]
  have hD : D.map move = (List.range s).flatMap tag := by
    simp only [D, List.map_flatMap]
    exact List.flatMap_congr (fun i _ => lower i)
  have hA : A.map move = (List.range 2).flatMap (fun i => tag (s + i)) := by
    simp only [A, List.map_flatMap]
    exact List.flatMap_congr (fun i hi => wrap i (List.mem_range.mp hi))
  refine ⟨A, D, split₀, ?_, ?_, ?_⟩
  · change (List.range (s + 2)).flatMap tag = D.map move ++ A.map move
    rw [hD, hA, splitAt]
  · intro x hx
    obtain ⟨i, hi, ht⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ht
    exact List.mem_range.mp hi
  · intro x hx
    obtain ⟨i, _, ht⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ht
    exact Nat.le_add_right 2 i

private theorem get_permutation {α : Type*} [DecidableEq α] (L A D : List α) (move : α → α)
    (hL : L.Nodup) (h₀ : L = A ++ D) (h₁ : L = D.map move ++ A.map move) :
    ∃ e : Equiv.Perm (Fin L.length), ∀ i, L.get (e i) = move (L.get i) := by
  have perm : (L.map move).Perm L := by
    conv_lhs => rw [h₀, List.map_append]
    conv_rhs => rw [h₁]
    exact List.perm_append_comm
  have lift (i : Fin L.length) : ∃ j : Fin L.length, L.get j = move (L.get i) :=
    List.mem_iff_get.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩))
  choose f hf using lift
  have hinj : Function.Injective f := by
    intro i j he
    have h : move (L.get i) = move (L.get j) := by rw [← hf, ← hf, he]
    have hin := (List.nodup_map_iff_inj_on hL).mp (perm.nodup_iff.mpr hL)
    exact hL.get_inj_iff.mp (hin _ (List.get_mem _ _) _ (List.get_mem _ _) h)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

private theorem mem_get_image {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (f : Finset (Fin L.length)) (i : Fin L.length) :
    L.get i ∈ f.image L.get ↔ i ∈ f := by
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    rwa [← hL.get_inj_iff.mp he]
  · exact Finset.mem_image_of_mem _

private theorem selected_as_filter {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (f : Finset (Fin L.length)) :
    ((List.finRange L.length).filter (fun i => decide (i ∈ f))).map L.get =
      L.filter (fun x => decide (x ∈ f.image L.get)) := by
  have hall : (List.finRange L.length).map L.get = L := by
    simp only [List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_get]
  calc
    _ = ((List.finRange L.length).map L.get).filter (fun x => decide (x ∈ f.image L.get)) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro i _
      simp only [Function.comp_apply, mem_get_image L hL]
    _ = _ := congrArg (List.filter _) hall

omit [Fintype W] in
/-- At an even parameter the two-block rotation permutes word positions and
carries each face to a face of the same type. -/
private theorem even_face_rotation (n : ℕ) :
    let m := 2 * n
    let L := P2L2.word χ m
    ∃ e : Equiv.Perm (Fin L.length),
      (∀ k, L.get (e k) = moveLetter (PRINTBR.coxC χ) (m * P2L2.hC χ) (L.get k)) ∧
      ∀ (X : Submodule ℝ (B →₀ ℝ)) (f : Finset (Fin L.length)),
        P2L2.IsFace χ m f →
        P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ m f)⁻¹ * PRINTBR.coxC χ)) →
        P2L2.IsFace χ m (f.map e.toEmbedding) ∧ P2L2.SameType cs X
          (PRINTBR.fixSp cs ((P2L2.prodL χ m (f.map e.toEmbedding))⁻¹ * PRINTBR.coxC χ)) := by
  let m := 2 * n
  let L := P2L2.word χ m
  let g := PRINTBR.coxC χ
  let move := moveLetter g (m * P2L2.hC χ)
  obtain ⟨A, D, h₀, h₁, hA, hD⟩ := split_rotated_word χ n
  change L = D.map move ++ A.map move at h₁
  change L = A ++ D at h₀
  have hL := word_nodup χ m
  obtain ⟨e, he⟩ := get_permutation L A D move hL h₀ h₁
  refine ⟨e, he, ?_⟩
  intro X f hf ht
  let keep (x : ℕ × W) := decide (x ∈ f.image L.get)
  let keep' (x : ℕ × W) := decide (x ∈ (f.map e.toEmbedding).image L.get)
  have hkeep (x : ℕ × W) (hx : x ∈ L) : keep' (move x) = keep x := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    rw [← he]
    simp only [keep, keep', mem_get_image L hL, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  have moved (l : List (ℕ × W)) (hl : ∀ x ∈ l, x ∈ L) :
      (l.map move).filter keep' = (l.filter keep).map move := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr (fun x hx => hkeep x (hl x hx))
  have product (s : Finset (Fin L.length)) : P2L2.prodL χ m s =
      ((L.filter (fun x => decide (x ∈ s.image L.get))).map Prod.snd).prod := by
    unfold P2L2.prodL
    rw [← selected_as_filter L hL s, List.map_map]
    rfl
  let a := ((A.filter keep).map Prod.snd).prod
  let v := ((D.filter keep).map Prod.snd).prod
  have old : P2L2.prodL χ m f = a * v := by
    rw [product]
    change ((L.filter keep).map Prod.snd).prod = _
    rw [h₀, List.filter_append, List.map_append, List.prod_append]
  have headmap : ((A.filter keep).map move).map Prod.snd = (A.filter keep).map Prod.snd := by
    rw [List.map_map]
    exact List.map_congr_left (fun x hx => by
      simp [move, moveLetter, hA x (List.mem_filter.mp hx).1])
  have tailmap : ((D.filter keep).map move).map Prod.snd =
      ((D.filter keep).map Prod.snd).map (MulAut.conj g) := by
    simp only [List.map_map]
    exact List.map_congr_left (fun x hx => by
      simp [move, moveLetter, not_lt.mpr (hD x (List.mem_filter.mp hx).1)])
  have newprod : P2L2.prodL χ m (f.map e.toEmbedding) = g * v * g⁻¹ * a := by
    rw [product]
    change ((L.filter keep').map Prod.snd).prod = _
    rw [h₁, List.filter_append, moved D (fun x hx => h₀ ▸ List.mem_append_right _ hx),
      moved A (fun x hx => h₀ ▸ List.mem_append_left _ hx), List.map_append, List.prod_append,
      headmap, tailmap, ← map_list_prod]
    rfl
  obtain ⟨hlen, habs⟩ := hf
  rw [old] at hlen habs ht
  have bound := product_length_le χ m (f.map e.toEmbedding)
  rw [newprod, Finset.card_map] at bound
  obtain ⟨hr, har, htr⟩ := rotated_product cs hlen habs ht bound
  exact ⟨⟨by rw [newprod, Finset.card_map]; exact hr, by rwa [newprod]⟩, by rwa [newprod]⟩

end Rotation

section EndBlock

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

private theorem colour_product_commutes (i : B) (b : Bool) (hi : χ.colour i = b) :
    Commute (cs.simple i) (χ.prod b) := by
  apply Finset.noncommProd_commute
  intro j hj
  exact χ.comm i j (hi.trans (Finset.mem_filter.mp hj).2.symm)

/-- The block after (i) is the simple colour class conjugated by the
alternating prefix that starts with the white product. -/
private theorem block_succ_alt (i : ℕ) (t : W) :
    t ∈ P2L2.blk χ (i + 1) ↔ ∃ j, χ.colour j = decide (Odd i) ∧
      MulAut.conj (F9.altProd (χ.prod false) (χ.prod true) i) (cs.simple j) = t := by
  have hg : (PRINTBR.coxC χ)⁻¹ = χ.prod false * χ.prod true := by
    rw [PRINTBR.coxC, mul_inv_rev, HXPRINTBR.prod_inv_self, HXPRINTBR.prod_inv_self]
  match i with
  | 0 => simp [P2L2.blk]
  | 1 =>
    have eqj (j : B) (hj : χ.colour j = true) :
        (PRINTBR.coxC χ)⁻¹ * cs.simple j * PRINTBR.coxC χ = MulAut.conj (χ.prod false) (cs.simple j) := by
      rw [hg, PRINTBR.coxC, MulAut.conj_apply, HXPRINTBR.prod_inv_self,
        mul_assoc (χ.prod false) (χ.prod true), ← (colour_product_commutes χ j true hj).eq]
      have hmul : χ.prod true * χ.prod true = 1 := by
        conv_lhs => lhs; rw [← HXPRINTBR.prod_inv_self cs χ true]
        exact inv_mul_cancel _
      simp only [mul_assoc, ← mul_assoc (χ.prod true) (χ.prod true), hmul, one_mul]
    simp only [P2L2.blk, List.map_map, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and, F9.Word.altProd_one, Nat.odd_iff, Nat.mod_succ, decide_true,
      Function.comp_apply]
    constructor
    · rintro ⟨j, hj, ht⟩
      exact ⟨j, hj, (eqj j hj).symm.trans ht⟩
    · rintro ⟨j, hj, ht⟩
      exact ⟨j, hj, (eqj j hj).trans ht⟩
  | i + 2 =>
    let a := F9.altProd (χ.prod false) (χ.prod true) i
    have ha : F9.altProd (χ.prod false) (χ.prod true) (i + 2) = (PRINTBR.coxC χ)⁻¹ * a := by
      rw [F9.Glue.altProd_succ, F9.Glue.altProd_succ, hg, mul_assoc]
    have parity : decide (Odd (i + 2)) = decide (Odd i) := by simp [Nat.odd_iff]
    change t ∈ (P2L2.blk χ (i + 1)).map _ ↔ _
    rw [List.mem_map, ha, parity]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨j, hj, hj'⟩ := (block_succ_alt i z).mp hz
      refine ⟨j, hj, ?_⟩
      change MulAut.conj a (cs.simple j) = z at hj'
      rw [← hj']
      simp [MulAut.conj_apply, mul_assoc]
    · rintro ⟨j, hj, rfl⟩
      refine ⟨MulAut.conj a (cs.simple j), (block_succ_alt i _).mpr ⟨j, hj, rfl⟩, ?_⟩
      simp [MulAut.conj_apply, mul_assoc]

/-- At every parameter the last block has exactly the white simple labels. -/
private theorem last_block_labels [Fintype W] (hirr : F26.IsIrreducible M) (m : ℕ) (t : W) :
    t ∈ P2L2.blk χ (m * P2L2.hC χ + 1) ↔ ∃ j, χ.colour j = false ∧ cs.simple j = t := by
  let h := P2L2.hC χ
  let o := F9.opp cs Set.univ
  have ho : Function.Involutive o := (F9.Glue.opp_univ_spec cs).1
  have cc := F9.lemmaCC cs hirr (F16.Glue.toF9 χ)
  have colour (j : B) : χ.colour j = decide (Odd h) ↔ χ.colour (o j) = false := by
    rcases Nat.even_or_odd h with ev | od
    · have hc : χ.colour (o j) = χ.colour j := cc.1.mp ev j
      have hn : ¬ Odd h := Nat.not_odd_iff_even.mpr ev
      simp [hc, hn]
    · have hc : χ.colour (o j) ≠ χ.colour j := cc.2.1.mp od j
      cases he : χ.colour j <;> cases he' : χ.colour (o j) <;> simp_all
  have last : t ∈ P2L2.blk χ (h + 1) ↔ ∃ j, χ.colour j = false ∧ cs.simple j = t := by
    have haw : F9.altProd (χ.prod false) (χ.prod true) h = F9.longest cs Set.univ :=
      (F9.lemmaAW_word cs hirr (F16.Glue.toF9 χ)).2
    rw [block_succ_alt, haw]
    simp only [MulAut.conj_apply, F9.Glue.longest_inv, (F9.Glue.opp_univ_spec cs).2.1]
    constructor
    · rintro ⟨j, hj, he⟩
      exact ⟨o j, (colour j).mp hj, he⟩
    · rintro ⟨j, hj, he⟩
      exact ⟨o j, (colour _).mpr (by rwa [ho]), by change cs.simple (o (o j)) = t; rwa [ho]⟩
  rcases Nat.even_or_odd m with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [show m = 2 * n by omega, block_after_even_periods]
    simp [P2L2.blk]
  · have hm : m * P2L2.hC χ + 1 = (2 * n) * P2L2.hC χ + (h + 1) := by
      dsimp [h]
      rw [hn, Nat.add_mul, one_mul, Nat.add_assoc]
    rwa [hm, block_after_even_periods]

end EndBlock

section Incidence

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

private noncomputable def typedFaces (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) :=
  Finset.univ.filter (fun f : Finset (Fin (P2L2.word χ m).length) => P2L2.IsFace χ m f ∧
    P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ m f)⁻¹ * PRINTBR.coxC χ)))

omit [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem typedFaces_card (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) :
    (typedFaces cs χ X m).card = P2L3.Fall cs χ X m := by
  rw [← Set.ncard_coe_finset, P2L3.Fall]
  congr 1
  ext f
  simp [typedFaces]

omit [DecidableEq W] in
/-- Every face belongs to exactly one endpoint fibre, for odd and even parameters. -/
theorem Fall_eq_sum_FU (hirr : F26.IsIrreducible M) (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) :
    P2L3.Fall cs χ X m = ∑ U : Finset B, P2L3.FU cs χ U X m := by
  let L := P2L2.word χ m
  let S := typedFaces cs χ X m
  let label (f : Finset (Fin L.length)) := Finset.univ.filter (fun i => cs.simple i ∈ P2L3.endRefl χ m f)
  have cover (f) : P2L3.endRefl χ m f ⊆ Set.range cs.simple := by
    rintro t ⟨k, _, he, rfl⟩
    have ht := (letter_in_block χ m k).2
    rcases he with h | h
    · rw [h] at ht
      obtain ⟨i, _, hi⟩ := List.mem_map.mp ht
      exact ⟨i, hi⟩
    · rw [h, last_block_labels χ hirr] at ht
      obtain ⟨i, _, hi⟩ := ht
      exact ⟨i, hi⟩
  have classify (f) (U : Finset B) : P2L3.endRefl χ m f = cs.simple '' (U : Set B) ↔ label f = U := by
    have hlabel : (label f : Set B) = cs.simple ⁻¹' (P2L3.endRefl χ m f) := by ext; simp [label]
    have he : cs.simple '' (label f : Set B) = P2L3.endRefl χ m f := by
      rw [hlabel, Set.image_preimage_eq_of_subset (cover f)]
    rw [← he]
    exact (Set.image_injective.mpr (F16.Glue.simple_injective cs)).eq_iff.trans Finset.coe_inj
  have fibre (U : Finset B) : P2L3.FU cs χ U X m = (S.filter (fun f => label f = U)).card := by
    rw [P2L3.FU, ← Set.ncard_coe_finset]
    congr 1
    ext f
    change (_ ∧ _ ∧ P2L3.endRefl χ m f = cs.simple '' (U : Set B)) ↔ f ∈ S.filter _
    simp only [S, classify, Finset.mem_filter, typedFaces, Finset.mem_univ, true_and, and_assoc]
  simp_rw [fibre, ← typedFaces_card]
  exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)

omit [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem end_letter_simple (n : ℕ) {k : Fin (P2L2.word χ (2 * n)).length}
    (he : ((P2L2.word χ (2 * n)).get k).1 = 0 ∨
      ((P2L2.word χ (2 * n)).get k).1 = (2 * n) * P2L2.hC χ + 1) :
    ∃ i : B, χ.colour i = decide (((P2L2.word χ (2 * n)).get k).1 = 0) ∧
      cs.simple i = ((P2L2.word χ (2 * n)).get k).2 := by
  have ht := (letter_in_block χ _ k).2
  rcases he with h | h
  · rw [h] at ht ⊢
    obtain ⟨i, hi, ei⟩ := List.mem_map.mp ht
    exact ⟨i, (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2, ei⟩
  · rw [h, block_after_even_periods] at ht
    obtain ⟨i, hi, ei⟩ := List.mem_map.mp ht
    refine ⟨i, ?_, ei⟩
    rw [h]
    simpa using (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2

omit [Fintype W] in
/-- Classifying faces by their set of endpoint labels counts each marked endpoint once. -/
private theorem endpoint_incidence (X : Submodule ℝ (B →₀ ℝ)) (n : ℕ) :
    let m := 2 * n
    let idx := fun k : Fin (P2L2.word χ m).length => ((P2L2.word χ m).get k).1
    ∑ U : Finset B, U.card * P2L3.FU cs χ U X m =
      ∑ f ∈ typedFaces cs χ X m, (f.filter (fun k => idx k = 0 ∨ idx k = m * P2L2.hC χ + 1)).card := by
  let m := 2 * n
  let L := P2L2.word χ m
  let idx (k : Fin L.length) := (L.get k).1
  let val (k : Fin L.length) := (L.get k).2
  let ends (f : Finset (Fin L.length)) := f.filter (fun k => idx k = 0 ∨ idx k = m * P2L2.hC χ + 1)
  let label (f : Finset (Fin L.length)) := Finset.univ.filter (fun i => cs.simple i ∈ (ends f).image val)
  have image_label (f) : (label f).image cs.simple = (ends f).image val := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hi).2
    · intro ht
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨i, _, hi⟩ := end_letter_simple cs χ n (Finset.mem_filter.mp hk).2
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
      rw [hi]
      exact Finset.mem_image_of_mem _ hk
  have count_label (f) : (label f).card = (ends f).card := by
    rw [← Finset.card_image_of_injective _ (F16.Glue.simple_injective cs), image_label,
      Finset.card_image_iff]
    intro p hp q hq heq
    have ep := (Finset.mem_filter.mp hp).2
    have eq := (Finset.mem_filter.mp hq).2
    obtain ⟨i, ci, hi⟩ := end_letter_simple cs χ n ep
    obtain ⟨j, cj, hj⟩ := end_letter_simple cs χ n eq
    change cs.simple i = val p at hi
    change cs.simple j = val q at hj
    obtain rfl := F16.Glue.simple_injective cs (hi.trans (heq.trans hj.symm))
    change χ.colour i = decide (idx p = 0) at ci
    change χ.colour i = decide (idx q = 0) at cj
    have hzero : idx p = 0 ↔ idx q = 0 := by simpa only [decide_eq_decide] using ci.symm.trans cj
    apply (List.nodup_iff_injective_get.mp (word_nodup χ m))
    apply Prod.ext _ heq
    change idx p = idx q
    rcases ep with h | h
    · rw [h, hzero.mp h]
    · rcases eq with h' | h'
      · rw [hzero.mpr h', h']
      · exact h.trans h'.symm
  have classify (f) (U : Finset B) : P2L3.endRefl χ m f = cs.simple '' (U : Set B) ↔ label f = U := by
    have hset : P2L3.endRefl χ m f = ((ends f).image val : Set W) := by
      ext t
      simp only [P2L3.endRefl, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, ends, Finset.mem_filter]
      change (∃ k ∈ f, _ ∧ val k = t) ↔ _
      grind
    rw [hset, ← image_label, Finset.coe_image]
    exact (Set.image_injective.mpr (F16.Glue.simple_injective cs)).eq_iff.trans Finset.coe_inj
  have fu (U : Finset B) : P2L3.FU cs χ U X m = ((typedFaces cs χ X m).filter (fun f => label f = U)).card := by
    rw [P2L3.FU, ← Set.ncard_coe_finset]
    congr 1
    ext f
    change (_ ∧ _ ∧ P2L3.endRefl χ m f = cs.simple '' (U : Set B)) ↔
      f ∈ (typedFaces cs χ X m).filter (fun z => label z = U)
    simp only [classify, Finset.mem_filter, typedFaces, Finset.mem_univ, true_and, and_assoc]
  change ∑ U : Finset B, U.card * P2L3.FU cs χ U X m = ∑ f ∈ typedFaces cs χ X m, (ends f).card
  simp_rw [fu]
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm, count_label] using
    (Finset.sum_fiberwise' (typedFaces cs χ X m) label Finset.card)

private theorem sum_paired_blocks (N : ℕ → ℕ) (d : ℕ)
    (step : ∀ i < 2 * d, N i = N (i + 2)) :
    ∑ i ∈ Finset.range (2 * d + 2), N i = (d + 1) * (N 0 + N (2 * d + 1)) := by
  have pair (j : ℕ) (hj : j ≤ d) : N (2 * j) = N 0 ∧ N (2 * j + 1) = N 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨ha, hb⟩ := ih (by omega)
      exact ⟨(step (2 * j) (by omega)).symm.trans ha,
        (by simpa only [Nat.mul_succ, Nat.add_right_comm] using (step (2 * j + 1) (by omega)).symm.trans hb)⟩
  have total (j : ℕ) (hj : j ≤ d + 1) :
      ∑ i ∈ Finset.range (2 * j), N i = j * (N 0 + N 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨ha, hb⟩ := pair j (by omega)
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih (by omega), ha, hb, Nat.succ_mul]
      omega
  rw [(pair d le_rfl).2, ← Nat.mul_succ]
  exact total _ le_rfl

/-- The rotation on positions gives equal marked-face counts two blocks apart.
Summing these counts gives the identity with actual endpoint fibres. -/
theorem even_double_count (X : Submodule ℝ (B →₀ ℝ)) (n : ℕ) :
    let m := 2 * n
    2 * (Module.finrank ℝ X : ℤ) * (P2L3.Fall cs χ X m : ℤ) =
      ((m : ℤ) * (P2L2.hC χ : ℤ) + 2) * ∑ U : Finset B, (U.card : ℤ) * (P2L3.FU cs χ U X m : ℤ) := by
  let m := 2 * n
  let s := m * P2L2.hC χ
  let L := P2L2.word χ m
  let S := typedFaces cs χ X m
  let idx (p : Fin L.length) := (L.get p).1
  let hits (f : Finset (Fin L.length)) (i : ℕ) := (f.filter (fun p => idx p = i)).card
  let N (i : ℕ) := ∑ f ∈ S, hits f i
  obtain ⟨e, he, hfaces⟩ := even_face_rotation χ n
  have stable : S.map e.finsetCongr.toEmbedding = S := by
    apply Finset.eq_of_subset_of_card_le _ (by simp)
    intro f hf
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hf
    obtain ⟨ha, ht⟩ := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfaces X z ha ht⟩
  have shift (p : Fin L.length) : idx (e p) = if idx p < 2 then s + idx p else idx p - 2 := by
    change (L.get (e p)).1 = _
    rw [he]
    change (moveLetter (PRINTBR.coxC χ) s (L.get p)).1 = _
    by_cases hp : (L.get p).1 < 2 <;> simp only [moveLetter, idx, hp, ↓reduceIte]
  have step (i : ℕ) (hi : i < s) : N i = N (i + 2) := by
    change ∑ f ∈ S, hits f i = _
    conv_lhs => rw [← stable, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro f _
    change ((f.map e.toEmbedding).filter (fun p => idx p = i)).card = _
    rw [Finset.filter_map, Finset.card_map]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro k _
    change idx (e k) = i ↔ idx k = i + 2
    rw [shift]
    split <;> omega
  have marked : ∑ i ∈ Finset.range (s + 2), N i = P2L3.Fall cs χ X m * Module.finrank ℝ X := by
    simp only [N, Finset.sum_comm (s := Finset.range (s + 2)) (t := S)]
    calc
      _ = ∑ f ∈ S, Module.finrank ℝ X := by
        apply Finset.sum_congr rfl
        intro f hf
        have hc : f.card = ∑ i ∈ Finset.range (s + 2), hits f i :=
          Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_range.mpr (letter_in_block χ m p).1)
        rw [← hc]
        exact typed_face_card cs χ (Finset.mem_filter.mp hf).2.1 (Finset.mem_filter.mp hf).2.2
      _ = _ := by simp [S, typedFaces_card]
  have ends : ∑ U : Finset B, U.card * P2L3.FU cs χ U X m = N 0 + N (s + 1) := by
    rw [endpoint_incidence]
    change ∑ f ∈ S, (f.filter (fun p => idx p = 0 ∨ idx p = s + 1)).card =
      (∑ f ∈ S, hits f 0) + ∑ f ∈ S, hits f (s + 1)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    have hd : Disjoint (f.filter (fun p => idx p = 0)) (f.filter (fun p => idx p = s + 1)) := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      have := (Finset.mem_filter.mp hp).2
      have := (Finset.mem_filter.mp hq).2
      omega
    unfold hits
    rw [← Finset.card_union_of_disjoint hd]
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hs : s = 2 * (n * P2L2.hC χ) := Nat.mul_assoc _ _ _
  have pairs := sum_paired_blocks N (n * P2L2.hC χ) (hs ▸ step)
  rw [← hs, marked, ← ends] at pairs
  have finalNat : 2 * Module.finrank ℝ X * P2L3.Fall cs χ X m =
      (s + 2) * ∑ U : Finset B, U.card * P2L3.FU cs χ U X m := by
    rw [show 2 * Module.finrank ℝ X * P2L3.Fall cs χ X m =
      2 * (P2L3.Fall cs χ X m * Module.finrank ℝ X) by ring, pairs, hs]
    ring
  dsimp only
  dsimp only [s, m] at finalNat
  exact_mod_cast finalNat

end Incidence

section Deletion

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

omit [Fintype W] in
private theorem split_colour (b : Bool) (L : List W) (hn : L.Nodup)
    (hl : ∀ t, t ∈ L ↔ ∃ j, χ.colour j = b ∧ cs.simple j = t) (U : Finset B) :
    let taken := L.filter (fun t => decide (t ∈ U.image cs.simple))
    let rest := ((Finset.univ.filter (fun i => χ.colour i = b ∧ i ∉ U)).toList.map cs.simple).prod
    χ.prod b = taken.prod * rest ∧ χ.prod b = rest * taken.prod ∧
      taken.length = (U.filter (fun i => χ.colour i = b)).card := by
  let S := Finset.univ.filter (fun i => χ.colour i = b)
  let D := Finset.univ.filter (fun i => χ.colour i = b ∧ i ∉ U)
  let V := U.filter (fun i => χ.colour i = b)
  let T := L.filter (fun t => decide (t ∈ U.image cs.simple))
  let R := D.toList.map cs.simple
  let allS := S.toList.map cs.simple
  have inj := F16.Glue.simple_injective cs
  have hmem (i) : cs.simple i ∈ U.image cs.simple ↔ i ∈ U := by simp only [Finset.mem_image, inj.eq_iff, exists_eq_right]
  have mt (t) : t ∈ T ↔ ∃ j ∈ V, cs.simple j = t := by
    simp only [T, List.mem_filter, decide_eq_true_eq, hl]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, ht⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨(hmem j).mp ht, hj⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hU, hb⟩ := Finset.mem_filter.mp hj
      exact ⟨⟨j, hb, rfl⟩, (hmem j).mpr hU⟩
  have mr (t) : t ∈ R ↔ ∃ j, (χ.colour j = b ∧ j ∉ U) ∧ cs.simple j = t := by simp [R, D]
  have ma (t) : t ∈ allS ↔ ∃ j, χ.colour j = b ∧ cs.simple j = t := by simp [allS, S]
  have dis : T.Disjoint R := by
    intro t ht hr
    obtain ⟨i, hi, rfl⟩ := (mt _).mp ht
    obtain ⟨j, hj, he⟩ := (mr _).mp hr
    obtain rfl := inj he
    exact hj.2 (Finset.mem_filter.mp hi).1
  have hT : T.Nodup := hn.filter _
  have nd {s : Finset B} : (s.toList.map cs.simple).Nodup := (Finset.nodup_toList _).map inj
  have perm : allS.Perm (T ++ R) := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_append'.mpr ⟨hT, nd, dis⟩)).mpr
    intro t
    rw [ma, List.mem_append, mt, mr]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases he : i ∈ U
      · exact Or.inl ⟨i, Finset.mem_filter.mpr ⟨he, hi⟩, rfl⟩
      · exact Or.inr ⟨i, ⟨hi, he⟩, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
      · exact ⟨i, hi.1, rfl⟩
  have pair : allS.Pairwise Commute := by
    apply List.pairwise_of_forall_mem_list
    intro t ht u hu
    obtain ⟨i, hi, rfl⟩ := (ma _).mp ht
    obtain ⟨j, hj, rfl⟩ := (ma _).mp hu
    exact χ.comm i j (hi.trans hj.symm)
  have prod : χ.prod b = allS.prod := by
    have hc : Set.Pairwise (S : Set B) (fun i j => Commute (cs.simple i) (cs.simple j)) := by
      intro i hi j hj _
      exact χ.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    have H := Finset.noncommProd_toFinset S.toList cs.simple (by simpa using hc) S.nodup_toList
    simpa [F16.Bicolouring.prod, allS, S] using H
  have pt : T.Perm (V.toList.map cs.simple) := by
    apply (List.perm_ext_iff_of_nodup hT nd).mpr
    intro t
    simp only [mt, List.mem_map, Finset.mem_toList]
  exact ⟨prod.trans ((perm.prod_eq' pair).trans (List.prod_append)), prod.trans
    (((perm.trans List.perm_append_comm).prod_eq' pair).trans (List.prod_append)),
    pt.length_eq.trans (by simp [V])⟩

variable {cs} in
private abbrev atEnd (m : ℕ) (k : Fin (P2L2.word χ m).length) : Prop :=
  ((P2L2.word χ m).get k).1 = 0 ∨ ((P2L2.word χ m).get k).1 = m * P2L2.hC χ + 1

private noncomputable def prescribed (U : Finset B) (m : ℕ) :=
  Finset.univ.filter (fun k : Fin (P2L2.word χ m).length =>
    atEnd χ m k ∧ ((P2L2.word χ m).get k).2 ∈ U.image cs.simple)

private noncomputable abbrev boundaryList (U : Finset B) (i : ℕ) :=
  (P2L2.blk χ i).filter (fun t => decide (t ∈ U.image cs.simple))

private theorem parabolic_top_split (hirr : F26.IsIrreducible M) (U : Finset B) (m : ℕ) :
    let A := boundaryList cs χ U 0
    let D := boundaryList cs χ U (m * P2L2.hC χ + 1)
    PRINTBR.coxC χ = A.prod * P2L3.gU χ U * D.prod ∧
      PRINTBR.reflLen cs (P2L3.gU χ U) + U.card = PRINTBR.reflLen cs (PRINTBR.coxC χ) ∧
      PRINTBR.absOrd cs (P2L3.gU χ U) (PRINTBR.coxC χ) := by
  let A := boundaryList cs χ U 0
  let D := boundaryList cs χ U (m * P2L2.hC χ + 1)
  obtain ⟨hK, _, ksize⟩ := split_colour cs χ true (P2L2.blk χ 0) (block_nodup χ 0)
    (fun t => by simp [P2L2.blk]) U
  obtain ⟨_, hJ, jsize⟩ := split_colour cs χ false (P2L2.blk χ _) (block_nodup χ _)
    (last_block_labels χ hirr m) U
  have factor : PRINTBR.coxC χ = A.prod * P2L3.gU χ U * D.prod := by
    rw [PRINTBR.coxC, hK, hJ, P2L3.gU]
    simp only [A, D, boundaryList, mul_assoc]
  have lengths : A.length + D.length = U.card := by
    change (boundaryList cs χ U 0).length + (boundaryList cs χ U _).length = _
    rw [ksize, jsize]
    simpa using U.card_filter_add_card_filter_not (fun i => χ.colour i = true)
  have ub (i) : PRINTBR.reflLen cs (boundaryList cs χ U i).prod ≤ (boundaryList cs χ U i).length := by
    apply F48.RlApi.reflLength_le_length
    exact fun t ht => block_reflection χ i t (List.mem_filter.mp ht).1
  have ha : PRINTBR.reflLen cs A.prod ≤ A.length := ub 0
  have hd : PRINTBR.reflLen cs D.prod ≤ D.length := ub _
  have tri (x y : W) : PRINTBR.reflLen cs (x * y) ≤ PRINTBR.reflLen cs x + PRINTBR.reflLen cs y :=
    F48.RlApi.reflLength_mul_le cs x y
  have lt := tri A.prod (P2L3.gU χ U)
  have rt := tri (A.prod * P2L3.gU χ U) D.prod
  rw [← factor] at rt
  have full : PRINTBR.reflLen cs (PRINTBR.coxC χ) = Fintype.card B := F48.Ncc.reflLength_cox cs χ
  have := gU_length_bound cs χ U
  have := U.card_le_univ
  have hlen : PRINTBR.reflLen cs (P2L3.gU χ U) + U.card = PRINTBR.reflLen cs (PRINTBR.coxC χ) := by omega
  refine ⟨factor, hlen, ?_⟩
  let q := P2L3.gU χ U
  have he : q⁻¹ * PRINTBR.coxC χ = (q⁻¹ * A.prod * (q⁻¹)⁻¹) * D.prod := by rw [factor]; dsimp [q]; group
  have upper := tri (q⁻¹ * A.prod * (q⁻¹)⁻¹) D.prod
  rw [← he, HXPRINTBR.reflLen_conj] at upper
  have lower := tri q (q⁻¹ * PRINTBR.coxC χ)
  rw [mul_inv_cancel_left] at lower
  change PRINTBR.reflLen cs q + PRINTBR.reflLen cs (q⁻¹ * PRINTBR.coxC χ) = PRINTBR.reflLen cs (PRINTBR.coxC χ)
  change PRINTBR.reflLen cs q + U.card = _ at hlen
  omega

omit [DecidableEq B] [DecidableEq W] in
private theorem endpoint_bijOn (hirr : F26.IsIrreducible M) (m : ℕ) :
    Set.BijOn (fun k : Fin (P2L2.word χ m).length => ((P2L2.word χ m).get k).2)
      {k | atEnd χ m k} (Set.range cs.simple) := by
  let L := P2L2.word χ m
  let s := m * P2L2.hC χ
  have colour (k : Fin L.length) (hk : atEnd χ m k) :
      ∃ i, cs.simple i = (L.get k).2 ∧ χ.colour i = decide ((L.get k).1 = 0) := by
    have ht := (letter_in_block χ m k).2
    rcases hk with he | he
    · rw [he] at ht
      obtain ⟨i, hi, ei⟩ := List.mem_map.mp ht
      exact ⟨i, ei, by change χ.colour i = decide (((P2L2.word χ m).get k).1 = 0); rw [he]
                       exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2⟩
    · rw [he, last_block_labels χ hirr] at ht
      obtain ⟨i, hi, ei⟩ := ht
      refine ⟨i, ei, ?_⟩
      change χ.colour i = decide (((P2L2.word χ m).get k).1 = 0)
      rw [he]
      simpa using hi
  refine ⟨fun k hk => let ⟨i, ei, _⟩ := colour k hk; ⟨i, ei⟩, ?_, ?_⟩
  · intro p hp q hq he
    obtain ⟨i, hi, hci⟩ := colour p hp
    obtain ⟨j, hj, hcj⟩ := colour q hq
    obtain rfl := F16.Glue.simple_injective cs (hi.trans (he.trans hj.symm))
    have hz : (L.get p).1 = 0 ↔ (L.get q).1 = 0 := by simpa only [decide_eq_decide] using hci.symm.trans hcj
    apply (List.nodup_iff_injective_get.mp (word_nodup χ m))
    apply Prod.ext _ he
    change (L.get p).1 = (L.get q).1
    change (L.get p).1 = 0 ∨ (L.get p).1 = s + 1 at hp
    change (L.get q).1 = 0 ∨ (L.get q).1 = s + 1 at hq
    grind
  · rintro t ⟨i, rfl⟩
    have occurs (j) (hj : j = 0 ∨ j = s + 1) (ht : cs.simple i ∈ P2L2.blk χ j) :
        cs.simple i ∈ (fun k : Fin L.length => (L.get k).2) '' {k | atEnd χ m k} := by
      have hm : (j, cs.simple i) ∈ L := List.mem_flatMap.mpr
        ⟨j, List.mem_range.mpr (by change j < s + 2; omega), List.mem_map.mpr ⟨_, ht, rfl⟩⟩
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hm
      refine ⟨k, ?_, congrArg Prod.snd hk⟩
      change (L.get k).1 = 0 ∨ (L.get k).1 = s + 1
      rwa [hk]
    cases hi : χ.colour i with
    | true => exact occurs 0 (Or.inl rfl) (List.mem_map.mpr ⟨i, by simp [hi], rfl⟩)
    | false => exact occurs (s + 1) (Or.inr rfl) ((last_block_labels χ hirr m _).mpr ⟨i, hi, rfl⟩)

omit [DecidableEq B] in
private theorem prescribed_spec (hirr : F26.IsIrreducible M) (U : Finset B) (m : ℕ) :
    let E := prescribed cs χ U m
    E.card = U.card ∧ ∀ f : Finset (Fin (P2L2.word χ m).length),
      P2L3.endRefl χ m f = cs.simple '' (U : Set B) ↔
        ∀ k, atEnd χ m k → (k ∈ f ↔ k ∈ E) := by
  let L := P2L2.word χ m
  let val (k : Fin L.length) := (L.get k).2
  let E := prescribed cs χ U m
  have Bnd := endpoint_bijOn cs χ hirr m
  have memE (k) : k ∈ E ↔ atEnd χ m k ∧ val k ∈ U.image cs.simple := by simp [E, prescribed, val, L]
  have image : E.image val = U.image cs.simple := by
    ext t
    constructor
    · intro ht
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
      exact ((memE k).mp hk).2
    · intro ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨k, hk, he⟩ := Bnd.surjOn (Set.mem_range_self i)
      change val k = cs.simple i at he
      exact Finset.mem_image.mpr ⟨k, (memE k).mpr ⟨hk, he.symm ▸ Finset.mem_image_of_mem _ hi⟩, he⟩
  constructor
  · change E.card = U.card
    rw [← Finset.card_image_of_injective U (F16.Glue.simple_injective cs), ← image]
    exact (Finset.card_image_iff.mpr (fun p hp q hq => Bnd.injOn ((memE p).mp hp).1 ((memE q).mp hq).1)).symm
  · intro f
    change P2L3.endRefl χ m f = cs.simple '' (U : Set B) ↔ ∀ k, atEnd χ m k → (k ∈ f ↔ k ∈ E)
    rw [← Finset.coe_image, ← image]
    constructor
    · intro h k hk
      constructor
      · intro hf
        have ht : val k ∈ P2L3.endRefl χ m f := ⟨k, hf, hk, rfl⟩
        rw [h] at ht
        exact (memE k).mpr ⟨hk, image ▸ ht⟩
      · intro he
        have ht : val k ∈ (E.image val : Set W) := Finset.mem_image_of_mem _ he
        rw [← h] at ht
        obtain ⟨j, hj, hj', hv⟩ := ht
        rwa [← Bnd.injOn hj' hk hv]
    · intro hf
      ext t
      constructor
      · rintro ⟨k, hk, hbd, rfl⟩
        exact Finset.mem_image_of_mem val ((hf k hbd).mp hk)
      · intro ht
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
        have he := ((memE k).mp hk).1
        exact ⟨k, (hf k he).mpr hk, he, rfl⟩

omit [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem split_end_blocks (m : ℕ) :
    let last := m * P2L2.hC χ + 1
    ∃ I : List (ℕ × W), P2L2.word χ m =
        (P2L2.blk χ 0).map (Prod.mk 0) ++ I ++ (P2L2.blk χ last).map (Prod.mk last) ∧
      ∀ x ∈ I, x.1 ≠ 0 ∧ x.1 ≠ last := by
  let s := m * P2L2.hC χ
  let tag (i : ℕ) := (P2L2.blk χ i).map (Prod.mk i)
  let I := (List.range s).flatMap (fun j => tag (j + 1))
  refine ⟨I, ?_, ?_⟩
  · change (List.range ((s + 1) + 1)).flatMap tag = tag 0 ++ I ++ tag (s + 1)
    rw [List.range_succ, List.flatMap_append, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp [I]
  · intro x hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    have hj' := List.mem_range.mp hj
    change j + 1 ≠ 0 ∧ j + 1 ≠ s + 1
    omega

omit [Fintype W] [DecidableEq B] in
private theorem augment_product (U : Finset B) (m : ℕ) (d : Finset (Fin (P2L2.word χ m).length))
    (hd : P2L2.IsPos χ m d) :
    P2L2.prodL χ m (prescribed cs χ U m ∪ d) =
      (boundaryList cs χ U 0).prod * P2L2.prodL χ m d * (boundaryList cs χ U (m * P2L2.hC χ + 1)).prod := by
  let L := P2L2.word χ m
  let last := m * P2L2.hC χ + 1
  let E := prescribed cs χ U m
  let pick := U.image cs.simple
  let mask (f : Finset (Fin L.length)) (x : ℕ × W) := decide (x ∈ f.image L.get)
  obtain ⟨I, splitL, interior⟩ := split_end_blocks cs χ m
  change L = (P2L2.blk χ 0).map (Prod.mk 0) ++ I ++ (P2L2.blk χ last).map (Prod.mk last) at splitL
  have memE (x : ℕ × W) (hx : x ∈ L) : x ∈ E.image L.get ↔ (x.1 = 0 ∨ x.1 = last) ∧ x.2 ∈ pick := by
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hx
    rw [mem_get_image L (word_nodup χ m)]
    simp [E, prescribed, atEnd, L, last, pick]
  have pos (x : ℕ × W) (hx : x ∈ d.image L.get) : x.1 ≠ 0 ∧ x.1 ≠ last := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact hd k hk
  have outer (j : ℕ) (hj : j = 0 ∨ j = last) (hmem : ∀ t ∈ P2L2.blk χ j, (j,t) ∈ L) :
      (((P2L2.blk χ j).map (Prod.mk j)).filter (mask (E ∪ d))).map Prod.snd = boundaryList cs χ U j ∧
      ((P2L2.blk χ j).map (Prod.mk j)).filter (mask d) = [] := by
    have neg (t : W) : (j,t) ∉ d.image L.get := by
      intro h
      exact (not_or.mpr (pos _ h)) hj
    constructor
    · rw [List.filter_map, List.map_map]
      change (List.map id _) = _
      rw [List.map_id]
      apply List.filter_congr
      intro t ht
      simp only [Function.comp_apply, mask, Finset.image_union, Finset.mem_union, neg t, or_false,
        memE _ (hmem t ht), hj, true_and, pick]
    · rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      simpa [mask] using neg t
  obtain ⟨hA, pA⟩ := outer 0 (Or.inl rfl) (fun t ht => splitL ▸ by simp [ht])
  obtain ⟨hD, pD⟩ := outer last (Or.inr rfl) (fun t ht => splitL ▸ by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨t, ht, rfl⟩)
  have mid : I.filter (mask (E ∪ d)) = I.filter (mask d) := by
    apply List.filter_congr
    intro x hx
    have hm : x ∈ L := splitL ▸ List.mem_append_left _ (List.mem_append_right _ hx)
    have hn : ¬ (x.1 = 0 ∨ x.1 = last) := not_or.mpr (interior x hx)
    simp only [mask, Finset.image_union, Finset.mem_union, memE x hm, hn, false_and, false_or]
  have prod (f : Finset (Fin L.length)) : P2L2.prodL χ m f = ((L.filter (mask f)).map Prod.snd).prod := by
    unfold P2L2.prodL
    change _ = ((L.filter (fun x => decide (x ∈ f.image L.get))).map Prod.snd).prod
    rw [← selected_as_filter L (word_nodup χ m), List.map_map]
    rfl
  rw [prod, prod]
  change ((L.filter (mask (E ∪ d))).map Prod.snd).prod = _
  rw [congrArg (List.filter (mask (E ∪ d))) splitL, congrArg (List.filter (mask d)) splitL]
  simp only [List.filter_append, List.map_append, List.prod_append, mid, hA, hD, pA, pD,
    List.map_nil, List.prod_nil, one_mul, mul_one]
  rfl

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem cut_product (a p b g : W) (e r : ℕ) (X : Submodule ℝ (B →₀ ℝ))
    (topLen : PRINTBR.reflLen cs (a * g * b) = PRINTBR.reflLen cs g + e)
    (outerBound : PRINTBR.reflLen cs (a * p * b) ≤ e + r) (innerBound : PRINTBR.reflLen cs p ≤ r) :
    (PRINTBR.reflLen cs (a * p * b) = e + r ∧ PRINTBR.absOrd cs (a * p * b) (a * g * b) ∧
        P2L2.SameType cs X (PRINTBR.fixSp cs ((a * p * b)⁻¹ * (a * g * b)))) ↔
      (PRINTBR.reflLen cs p = r ∧ PRINTBR.absOrd cs p g ∧ P2L2.SameType cs X (PRINTBR.fixSp cs (p⁻¹ * g))) := by
  have he : (a * p * b)⁻¹ * (a * g * b) = b⁻¹ * (p⁻¹ * g) * b := by group
  have hl : PRINTBR.reflLen cs ((a * p * b)⁻¹ * (a * g * b)) = PRINTBR.reflLen cs (p⁻¹ * g) := by
    rw [he]
    simpa only [inv_inv] using HXPRINTBR.reflLen_conj cs b⁻¹ (p⁻¹ * g)
  have ht : P2L2.SameType cs X (PRINTBR.fixSp cs ((a * p * b)⁻¹ * (a * g * b))) ↔
      P2L2.SameType cs X (PRINTBR.fixSp cs (p⁻¹ * g)) := by
    rw [he]
    constructor
    · intro h
      have h' := type_conjugate cs b h
      rwa [show b * (b⁻¹ * (p⁻¹ * g) * b) * b⁻¹ = p⁻¹ * g by group] at h'
    · intro h
      simpa only [inv_inv] using type_conjugate cs b⁻¹ h
  have tri (x y : W) : PRINTBR.reflLen cs y ≤ PRINTBR.reflLen cs x + PRINTBR.reflLen cs (x⁻¹ * y) := by
    have h := F48.RlApi.reflLength_mul_le cs x (x⁻¹ * y)
    rwa [mul_inv_cancel_left] at h
  have h₀ := tri p g
  have h₁ := tri (a * p * b) (a * g * b)
  rw [hl] at h₁
  simp only [PRINTBR.absOrd, ht, hl]
  constructor <;> rintro ⟨h, h', hX⟩ <;> exact ⟨by omega, by omega, hX⟩

/-- Deleting the prescribed endpoint letters identifies the fibre with the
positive reduced subwords below the parabolic Coxeter element. -/
theorem FU_eq_interior_count (hirr : F26.IsIrreducible M) (U : Finset B) (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) :
    P2L3.FU cs χ U X m = {d : Finset (Fin (P2L2.word χ m).length) | P2L2.IsPos χ m d ∧
      PRINTBR.reflLen cs (P2L2.prodL χ m d) = d.card ∧ PRINTBR.absOrd cs (P2L2.prodL χ m d) (P2L3.gU χ U) ∧
      P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ m d)⁻¹ * P2L3.gU χ U))}.ncard := by
  let E := prescribed cs χ U m
  let A := (boundaryList cs χ U 0).prod
  let D := (boundaryList cs χ U (m * P2L2.hC χ + 1)).prod
  let g := P2L3.gU χ U
  let G := PRINTBR.coxC χ
  obtain ⟨hcard, hclass⟩ := prescribed_spec cs χ hirr U m
  obtain ⟨hfactor, hlen, _⟩ := parabolic_top_split cs χ hirr U m
  change G = A * g * D at hfactor
  have htop : PRINTBR.reflLen cs (A * g * D) = PRINTBR.reflLen cs g + U.card := hfactor ▸ hlen.symm
  let inner (d : Finset (Fin (P2L2.word χ m).length)) := PRINTBR.reflLen cs (P2L2.prodL χ m d) = d.card ∧
    PRINTBR.absOrd cs (P2L2.prodL χ m d) g ∧ P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ m d)⁻¹ * g))
  have ends_only (k) (hk : k ∈ E) : atEnd χ m k := (Finset.mem_filter.mp hk).2.1
  have noEnds (d) (hpos : P2L2.IsPos χ m d) (k) (he : atEnd χ m k) : k ∉ d :=
    fun hk => (not_or.mpr (hpos k hk)) he
  have transfer (d) (hpos : P2L2.IsPos χ m d) :
      (P2L2.IsFace χ m (E ∪ d) ∧ P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ m (E ∪ d))⁻¹ * G))) ↔ inner d := by
    have dis : Disjoint E d := Finset.disjoint_left.mpr (fun k hk => noEnds d hpos k (ends_only k hk))
    have hc : (E ∪ d).card = U.card + d.card := by rw [Finset.card_union_of_disjoint dis, hcard]
    have prod : P2L2.prodL χ m (E ∪ d) = A * P2L2.prodL χ m d * D := augment_product cs χ U m d hpos
    have bound := product_length_le χ m (E ∪ d)
    rw [prod, hc] at bound
    change ((PRINTBR.reflLen cs _ = _ ∧ PRINTBR.absOrd cs _ G) ∧ _) ↔ inner d
    rw [and_assoc, prod, hc, hfactor]
    exact cut_product cs A _ D g U.card d.card X htop bound (product_length_le χ m d)
  symm
  apply Set.ncard_congr (fun d _ => E ∪ d)
  · rintro d ⟨hpos, hin⟩
    obtain ⟨hf, ht⟩ := (transfer d hpos).mpr hin
    refine ⟨hf, ht, (hclass _).mpr ?_⟩
    intro k he
    simp only [Finset.mem_union, noEnds d hpos k he, or_false]
    rfl
  · rintro d d' ⟨hp, _⟩ ⟨hp', _⟩ heq
    ext k
    by_cases hk : k ∈ E
    · have he := ends_only k hk
      exact iff_of_false (noEnds d hp k he) (noEnds d' hp' k he)
    · have h := congrArg (fun f => k ∈ f) heq
      simpa only [Finset.mem_union, hk, false_or, eq_iff_iff] using h
  · rintro f ⟨hf, ht, hU⟩
    let d := f.filter (fun k => ¬ atEnd χ m k)
    have hpos : P2L2.IsPos χ m d := fun k hk => not_or.mp (Finset.mem_filter.mp hk).2
    have restore : E ∪ d = f := by
      ext k
      by_cases hk : atEnd χ m k
      · simp only [Finset.mem_union, d, Finset.mem_filter, hk, not_true_eq_false, and_false, or_false]
        exact ((hclass f).mp hU k hk).symm
      · have hn : k ∉ E := fun h => hk (ends_only _ h)
        simp only [Finset.mem_union, hn, false_or, d, Finset.mem_filter, not_false_eq_true, hk, and_true]
    exact ⟨d, ⟨hpos, (transfer d hpos).mp (restore.symm ▸ ⟨hf, ht⟩)⟩, restore⟩

/-- Sum the positive-subword count for a prescribed product over the
complements of a given fixed-space type in the parabolic interval. -/
private theorem fibre_count_of_positive_products (hirr : F26.IsIrreducible M) (U : Finset B)
    (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ)
    (products : ∀ w z : P2L3.NCU χ U, z.val = P2L3.gU χ U →
      let p := P2L3.gU χ U * w.val⁻¹
      ({d : Finset (Fin (P2L2.word χ m).length) | P2L2.IsPos χ m d ∧
        P2L2.prodL χ m d = p ∧ PRINTBR.reflLen cs p = d.card}.ncard : ℤ) =
          (-1 : ℤ) ^ PRINTBR.reflLen cs p * (((P2L3.zetaU χ U)⁻¹) ^ m) w z) :
    (P2L3.FU cs χ U X m : ℤ) = P2L3.sU (Module.finrank ℝ X) U * P2L3.KnegU cs χ U X m := by
  let g := P2L3.gU χ U
  let top : P2L3.NCU χ U := ⟨g, F48.RlApi.absLe_refl cs g⟩
  let x := P2L2.prodL χ m
  let p (w : P2L3.NCU χ U) := g * w.val⁻¹
  let S := Finset.univ.filter (fun d => P2L2.IsPos χ m d ∧ PRINTBR.reflLen cs (x d) = d.card ∧
    PRINTBR.absOrd cs (x d) g ∧ P2L2.SameType cs X (PRINTBR.fixSp cs ((x d)⁻¹ * g)))
  let R (w : P2L3.NCU χ U) := Finset.univ.filter (fun d => P2L2.IsPos χ m d ∧ x d = p w ∧
    PRINTBR.reflLen cs (p w) = d.card)
  let tag (d) : P2L3.NCU χ U :=
    if h : PRINTBR.absOrd cs ((x d)⁻¹ * g) g then ⟨(x d)⁻¹ * g, h⟩ else top
  have tag_val (d) (hd : d ∈ S) : (tag d).val = (x d)⁻¹ * g := by
    have ha := (Finset.mem_filter.mp hd).2.2.2.1
    have hc : PRINTBR.reflLen cs (((x d)⁻¹ * g)⁻¹ * g) = PRINTBR.reflLen cs (x d) := by
      rw [show ((x d)⁻¹ * g)⁻¹ * g = g⁻¹ * x d * g by group]
      simpa only [inv_inv] using HXPRINTBR.reflLen_conj cs g⁻¹ (x d)
    have hw : PRINTBR.absOrd cs ((x d)⁻¹ * g) g := by
      rw [PRINTBR.absOrd, hc, Nat.add_comm]
      exact ha
    simp only [tag, dite_eq_left hw]
  have comp (w : P2L3.NCU χ U) : (p w)⁻¹ * g = w.val := by dsimp [p]; group
  have rank (w : P2L3.NCU χ U) : PRINTBR.reflLen cs (p w) + PRINTBR.reflLen cs w.val = PRINTBR.reflLen cs g := by
    have he : p w = g * (w.val⁻¹ * g) * g⁻¹ := by dsimp [p]; group
    rw [he, HXPRINTBR.reflLen_conj, Nat.add_comm]
    exact w.property
  have fibre (w : P2L3.NCU χ U) : (S.filter (fun d => tag d = w)).card =
      if P2L2.SameType cs X (PRINTBR.fixSp cs w.val) then (R w).card else 0 := by
    by_cases ht : P2L2.SameType cs X (PRINTBR.fixSp cs w.val)
    · rw [ite_eq_left ht]
      apply congrArg Finset.card
      ext d
      constructor
      · intro hd
        obtain ⟨hs, htag⟩ := Finset.mem_filter.mp hd
        have hc : w.val = (x d)⁻¹ * g := htag ▸ tag_val d hs
        have he : x d = p w := by dsimp [p]; rw [hc]; group
        obtain ⟨hpos, hlen, _, _⟩ := (Finset.mem_filter.mp hs).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, he, he ▸ hlen⟩
      · intro hd
        obtain ⟨hp, he, hl⟩ := (Finset.mem_filter.mp hd).2
        have hs : d ∈ S := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, hp, he.symm ▸ hl, ?_, ?_⟩
          · rw [he, PRINTBR.absOrd, comp w]
            exact rank w
          · rwa [he, comp w]
        exact Finset.mem_filter.mpr ⟨hs, Subtype.ext ((tag_val d hs).trans (he.symm ▸ comp w))⟩
    · rw [ite_eq_right ht, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d hs hd
      have h := (Finset.mem_filter.mp hs).2.2.2.2
      apply ht
      rwa [← tag_val d hs, hd] at h
  have red_count (w : P2L3.NCU χ U) : ((R w).card : ℤ) =
      (-1 : ℤ) ^ PRINTBR.reflLen cs (p w) * (((P2L3.zetaU χ U)⁻¹) ^ m) w top := by
    have hc : (R w).card = {d : Finset (Fin (P2L2.word χ m).length) | P2L2.IsPos χ m d ∧
        x d = p w ∧ PRINTBR.reflLen cs (p w) = d.card}.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp [R]
    rw [hc]
    exact products w top rfl
  have sum_count : P2L3.FU cs χ U X m = S.card := by
    rw [FU_eq_interior_count cs χ hirr U X m, ← Set.ncard_coe_finset]
    congr 1
    ext
    simp [S, x, g]
  have total : S.card = ∑ w : P2L3.NCU χ U, (S.filter (fun d => tag d = w)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [sum_count, total, Nat.cast_sum, P2L3.KnegU, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hz (z : P2L3.NCU χ U) : z.val = P2L3.gU χ U ↔ z = top :=
    ⟨fun he => Subtype.ext he, fun he => he ▸ rfl⟩
  by_cases ht : P2L2.SameType cs X (PRINTBR.fixSp cs w.val)
  · simp only [fibre, ht, ite_true, true_and, hz, Finset.sum_ite_eq', Finset.mem_univ, red_count]
    have top_rank : PRINTBR.reflLen cs g + U.card = Fintype.card B :=
      (parabolic_top_split cs χ hirr U m).2.1.trans (F48.Ncc.reflLength_cox cs χ)
    have hc : PRINTBR.reflLen cs w.val + Module.finrank ℝ (PRINTBR.fixSp cs w.val) = Fintype.card B :=
      F48.RlApi.reflLength_add_finrank_ker cs _
    rw [type_finrank cs ht] at hc
    have hr := rank w
    have hs : Module.finrank ℝ X + U.card = PRINTBR.reflLen cs (p w) + 2 * U.card := by omega
    rw [P2L3.sU, hs, pow_add, pow_mul]
    norm_num
  · simp [fibre, ht]

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem absOrd_right_length (a b : W) :
    PRINTBR.absOrd cs a b ↔ PRINTBR.reflLen cs a + PRINTBR.reflLen cs (b * a⁻¹) = PRINTBR.reflLen cs b := by
  have e : b * a⁻¹ = a * (a⁻¹ * b) * a⁻¹ := by group
  rw [PRINTBR.absOrd, e, HXPRINTBR.reflLen_conj]

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem right_quotient_le {a b : W} (h : PRINTBR.absOrd cs a b) :
    PRINTBR.absOrd cs (b * a⁻¹) b := by
  rw [absOrd_right_length] at h
  simpa [PRINTBR.absOrd, mul_assoc, Nat.add_comm] using h

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem right_interval_translation (w x y : W) :
    (PRINTBR.absOrd cs w y ∧ PRINTBR.absOrd cs x (y * w⁻¹)) ↔
      (PRINTBR.absOrd cs w (x * w) ∧ PRINTBR.absOrd cs (x * w) y) := by
  let r := PRINTBR.reflLen cs
  have tri (a b : W) : r b ≤ r a + r (b * a⁻¹) := by
    have h := F48.RlApi.reflLength_mul_le cs (b * a⁻¹) a
    change r (b * a⁻¹ * a) ≤ r (b * a⁻¹) + r a at h
    simpa only [inv_mul_cancel_right, Nat.add_comm] using h
  have e : y * (x * w)⁻¹ = y * w⁻¹ * x⁻¹ := by group
  have h₁ := tri w y
  have h₂ := tri x (y * w⁻¹)
  have h₃ := tri w (x * w)
  have h₄ := tri (x * w) y
  rw [mul_inv_cancel_right] at h₃
  rw [e] at h₄
  simp only [absOrd_right_length, mul_inv_cancel_right, e]
  change (r w + r (y * w⁻¹) = r y ∧ r x + r (y * w⁻¹ * x⁻¹) = r (y * w⁻¹)) ↔
    (r w + r x = r (x * w) ∧ r (x * w) + r (y * w⁻¹ * x⁻¹) = r y)
  omega

/-- Right translation of the interval identifies the inverse zeta entry at its
two endpoints with the entry in the full interval from the identity to the quotient. -/
theorem inverse_entry_full_interval (hirr : F26.IsIrreducible M) (U : Finset B)
    (w z : P2L3.NCU χ U) (hz : z.val = P2L3.gU χ U) (m : ℕ) :
    ∃ p : P2L2.NCt χ, p.val = P2L3.gU χ U * w.val⁻¹ ∧
      (((P2L2.zeta1 χ)⁻¹) ^ m) ⟨1, F48.RlApi.absLe_one_left cs _⟩ p =
        (((P2L3.zetaU χ U)⁻¹) ^ m) w z := by
  let A := P2L2.zeta1 χ
  let D := P2L3.zetaU χ U
  let C : Matrix (P2L2.NCt χ) (P2L3.NCU χ U) ℤ := fun x y =>
    if y.val = x.val * w.val ∧ PRINTBR.absOrd cs w.val y.val then 1 else 0
  have hq := (parabolic_top_split cs χ hirr U 0).2.2
  let toFull (y : P2L3.NCU χ U) (h : PRINTBR.absOrd cs w.val y.val) : P2L2.NCt χ :=
    ⟨y.val * w.val⁻¹, F48.RlApi.absLe_trans cs (right_quotient_le cs h) (F48.RlApi.absLe_trans cs y.property hq)⟩
  have left (A' : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ) (x : P2L2.NCt χ) (y : P2L3.NCU χ U)
      (hy : PRINTBR.absOrd cs w.val y.val) : (A' * C) x y = A' x (toFull y hy) := by
    have iff' (v : P2L2.NCt χ) : y.val = v.val * w.val ↔ v = toFull y hy := by
      constructor
      · intro he; apply Subtype.ext; change v.val = y.val * w.val⁻¹; rw [he, mul_inv_cancel_right]
      · rintro rfl; exact (inv_mul_cancel_right _ _).symm
    change ∑ v : P2L2.NCt χ, A' x v * C v y = _
    simp [C, hy, iff', mul_ite]
  have right (D' : Matrix (P2L3.NCU χ U) (P2L3.NCU χ U) ℤ) (x : P2L2.NCt χ) (y : P2L3.NCU χ U)
      (hx : PRINTBR.absOrd cs w.val (x.val * w.val) ∧ PRINTBR.absOrd cs (x.val * w.val) (P2L3.gU χ U)) :
      (C * D') x y = D' ⟨x.val * w.val, hx.2⟩ y := by
    have iff' (v : P2L3.NCU χ U) :
        (v.val = x.val * w.val ∧ PRINTBR.absOrd cs w.val v.val) ↔ v = ⟨x.val * w.val, hx.2⟩ :=
      ⟨fun h => Subtype.ext h.1, fun he => he ▸ ⟨rfl, hx.1⟩⟩
    change ∑ v : P2L3.NCU χ U, C x v * D' v y = _
    simp [C, iff', ite_mul]
  have zero_right (x : P2L2.NCt χ) (y : P2L3.NCU χ U)
      (hx : ¬ (PRINTBR.absOrd cs w.val (x.val * w.val) ∧ PRINTBR.absOrd cs (x.val * w.val) (P2L3.gU χ U))) :
      (C * D) x y = 0 := by
    have no (v : P2L3.NCU χ U) : ¬ (v.val = x.val * w.val ∧ PRINTBR.absOrd cs w.val v.val) :=
      fun ⟨hv, hl⟩ => hx ⟨hv ▸ hl, hv ▸ v.property⟩
    change ∑ v : P2L3.NCU χ U, C x v * D v y = 0
    simp [C, no]
  have inter : A * C = C * D := by
    ext x y
    by_cases hy : PRINTBR.absOrd cs w.val y.val
    · rw [left A x y hy]
      by_cases hx : PRINTBR.absOrd cs w.val (x.val * w.val) ∧ PRINTBR.absOrd cs (x.val * w.val) (P2L3.gU χ U)
      · rw [right D x y hx]
        have ht := right_interval_translation cs w.val x.val y.val
        simp only [hy, hx.1, true_and] at ht
        simp only [A, D, P2L2.zeta1, P2L3.zetaU, toFull, ht]
      · rw [zero_right x y hx]
        have no : ¬ PRINTBR.absOrd cs x.val (y.val * w.val⁻¹) := by
          intro h
          obtain ⟨hw, hxy⟩ := (right_interval_translation cs w.val x.val y.val).mp ⟨hy, h⟩
          exact hx ⟨hw, F48.RlApi.absLe_trans cs hxy y.property⟩
        simp [A, P2L2.zeta1, toFull, no]
    · have zero_left : (A * C) x y = 0 := by
        change ∑ v : P2L2.NCt χ, A x v * C v y = 0
        simp [C, hy]
      rw [zero_left]
      by_cases hx : PRINTBR.absOrd cs w.val (x.val * w.val) ∧ PRINTBR.absOrd cs (x.val * w.val) (P2L3.gU χ U)
      · rw [right D x y hx]
        have no : ¬ PRINTBR.absOrd cs (x.val * w.val) y.val := fun h => hy (F48.RlApi.absLe_trans cs hx.1 h)
        simp [D, P2L3.zetaU, no]
      · rw [zero_right x y hx]
  have uA : IsUnit A := by
    have hn := nilpotent_of_interval cs (PRINTBR.coxC χ) A (fun _ _ => rfl)
    simpa only [sub_add_cancel] using hn.isUnit_add_one
  have uD : IsUnit D := by
    simpa only [sub_add_cancel] using (parabolic_zeta_nilpotent cs χ U).isUnit_add_one
  have inv_inter : A⁻¹ * C = C * D⁻¹ := calc
    A⁻¹ * C = A⁻¹ * C * (D * D⁻¹) := by rw [D.mul_nonsing_inv (D.isUnit_iff_isUnit_det.mp uD), Matrix.mul_one]
    _ = A⁻¹ * (C * D) * D⁻¹ := by simp only [Matrix.mul_assoc]
    _ = C * D⁻¹ := by rw [← inter, ← Matrix.mul_assoc, A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp uA), Matrix.one_mul]
  have power (j : ℕ) : A⁻¹ ^ j * C = C * D⁻¹ ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Matrix.mul_assoc, inv_inter, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  let one : P2L2.NCt χ := ⟨1, F48.RlApi.absLe_one_left cs _⟩
  have hwz : PRINTBR.absOrd cs w.val z.val := by rw [hz]; exact w.property
  have h1 : PRINTBR.absOrd cs w.val (one.val * w.val) ∧ PRINTBR.absOrd cs (one.val * w.val) (P2L3.gU χ U) := by
    change PRINTBR.absOrd cs w.val (1 * w.val) ∧ PRINTBR.absOrd cs (1 * w.val) (P2L3.gU χ U)
    rw [one_mul]
    exact ⟨F48.RlApi.absLe_refl cs _, w.property⟩
  refine ⟨toFull z hwz, congrArg (fun v => v * w.val⁻¹) hz, ?_⟩
  have eq := congrArg (fun E : Matrix (P2L2.NCt χ) (P2L3.NCU χ U) ℤ => E one z) (power m)
  change (A⁻¹ ^ m * C) one z = (C * D⁻¹ ^ m) one z at eq
  rw [left _ _ _ hwz, right _ _ _ h1] at eq
  have e : (⟨one.val * w.val, h1.2⟩ : P2L3.NCU χ U) = w := Subtype.ext (one_mul _)
  rwa [e] at eq

end Deletion

section Conclusion

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
  (X : Submodule ℝ (B →₀ ℝ))

/-- The dimension-zero instance of the identity holds at every natural parameter. -/
private theorem count_of_finrank_zero (hk : Module.finrank ℝ X = 0) (m : ℕ) :
    2 * (Module.finrank ℝ X : ℤ) * (P2L3.Fall cs χ X m : ℤ) =
      ((m : ℤ) * (P2L2.hC χ : ℤ) + 2) *
        ∑ U : Finset B, (U.card : ℤ) * P2L3.sU (Module.finrank ℝ X) U * P2L3.KnegU cs χ U X m := by
  have hs : (∑ U : Finset B, (U.card : ℤ) * P2L3.sU (Module.finrank ℝ X) U * P2L3.KnegU cs χ U X m) = 0 := by
    apply Finset.sum_eq_zero
    intro U _
    by_cases he : U.card = 0
    · simp [he]
    · rw [KnegU_eq_zero_of_dim_lt cs χ U X m (by omega), mul_zero]
  rw [hs]
  simp [hk]

/-- Positive-dimensional counts directly give the polynomial with its prescribed
linear factor. In dimension zero the constant polynomial is one. -/
theorem polynomial_of_count
    (count : ∀ m : ℕ, 1 ≤ m →
      2 * (Module.finrank ℝ X : ℤ) * (P2L3.Fall cs χ X m : ℤ) =
        ((m : ℤ) * (P2L2.hC χ : ℤ) + 2) *
          ∑ U : Finset B, (U.card : ℤ) * P2L3.sU (Module.finrank ℝ X) U * P2L3.KnegU cs χ U X m) :
    ∃ P : Polynomial ℚ, (∀ m : ℕ, 1 ≤ m → ((P2L3.Fall cs χ X m : ℤ) : ℚ) = P.eval (m : ℚ)) ∧
      (1 ≤ Module.finrank ℝ X → P.eval (-2 / (P2L2.hC χ : ℚ)) = 0) := by
  by_cases hk : Module.finrank ℝ X = 0
  · exact ⟨1, fun m _ => by simp [Fall_of_finrank_zero cs χ X hk m], by omega⟩
  choose p hp using (fun U : Finset B => KnegU_polynomial cs χ U X)
  let G := ∑ U : Finset B,
    C (((U.card : ℤ) * P2L3.sU (Module.finrank ℝ X) U : ℤ) : ℚ) * p U
  have hG (m : ℕ) : G.eval (m : ℚ) =
      ((∑ U : Finset B, (U.card : ℤ) * P2L3.sU (Module.finrank ℝ X) U * P2L3.KnegU cs χ U X m : ℤ) : ℚ) := by
    simp only [G, Polynomial.eval_finsetSum, eval_mul, eval_C, Int.cast_sum, Int.cast_mul, hp]
  have hden : 2 * (Module.finrank ℝ X : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hk
  have hh : (P2L2.hC χ : ℚ) ≠ 0 := by
    exact_mod_cast (orderOf_pos (PRINTBR.coxC χ)).ne'
  refine ⟨C ((2 * (Module.finrank ℝ X : ℚ))⁻¹) * ((Polynomial.X * C (P2L2.hC χ : ℚ)) + C 2) * G, ?_, ?_⟩
  · intro m hm
    have he : 2 * (Module.finrank ℝ X : ℚ) * (P2L3.Fall cs χ X m : ℚ) =
        ((m : ℚ) * (P2L2.hC χ : ℚ) + 2) * G.eval (m : ℚ) := by
      rw [hG]
      exact_mod_cast count m hm
    simp only [eval_mul, eval_add, eval_X, eval_C, Int.cast_natCast, mul_assoc]
    rw [← he, ← mul_assoc, inv_mul_cancel₀ hden, one_mul]
  · intro _
    simp [hh]

end Conclusion

/-- Equality on the positive even integers suffices for the rotation formula
when the two counts agree with rational polynomials on the positive integers. -/
private theorem count_from_even (F G : ℕ → ℤ) (k h : ℕ) (P Q : Polynomial ℚ)
    (hP : ∀ m : ℕ, 1 ≤ m → (F m : ℚ) = P.eval (m : ℚ))
    (hQ : ∀ m : ℕ, (G m : ℚ) = Q.eval (m : ℚ))
    (heven : ∀ r : ℕ, 2 * (k : ℤ) * F (2 * (r + 1)) =
      ((↑(2 * (r + 1) : ℕ) : ℤ) * h + 2) * G (2 * (r + 1))) :
    ∀ m : ℕ, 1 ≤ m → 2 * (k : ℤ) * F m = ((m : ℤ) * h + 2) * G m := by
  let L := C (2 * (k : ℚ)) * P
  let R := (Polynomial.X * C (h : ℚ) + C 2) * Q
  have eval_iff (m : ℕ) (hm : 1 ≤ m) :
      L.eval (m : ℚ) = R.eval (m : ℚ) ↔ 2 * (k : ℤ) * F m = ((m : ℤ) * h + 2) * G m := by
    simp only [L, R, eval_mul, eval_add, eval_X, eval_C, ← hP m hm, ← hQ m]
    norm_cast
  have poly_eq : L = R := by
    apply L.eq_of_infinite_eval_eq R
    let e (r : ℕ) : ℚ := ↑(2 * (r + 1) : ℕ)
    have h_inj : Function.Injective e := by
      intro a b he
      change (↑(2 * (a + 1) : ℕ) : ℚ) = ↑(2 * (b + 1) : ℕ) at he
      exact Nat.cast_injective (R := ℚ) he |> fun h => by omega
    apply (Set.infinite_range_of_injective h_inj).mono
    rintro _ ⟨r, rfl⟩
    exact (eval_iff _ (by omega : 1 ≤ 2 * (r + 1))).mpr (heven r)
  intro m hm
  exact (eval_iff m hm).mp (congrArg (Polynomial.eval (m : ℚ)) poly_eq)

section Sums

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
  (X : Submodule ℝ (B →₀ ℝ))

private theorem parabolic_sum_polynomial (a : Finset B → ℤ) :
    ∃ P : Polynomial ℚ, ∀ m : ℕ, ((∑ U : Finset B, a U * P2L3.KnegU cs χ U X m : ℤ) : ℚ) =
      P.eval (m : ℚ) := by
  choose p hp using (fun U : Finset B => KnegU_polynomial cs χ U X)
  exact ⟨∑ U, C (a U : ℚ) * p U, fun m => by
    simp only [Polynomial.eval_finsetSum, eval_mul, eval_C, Int.cast_sum, Int.cast_mul, hp]⟩

end Sums

/-- Even parameters give complete pairs of blocks at the ends, with the
ordered lists themselves recurring. The polynomial comparison covers odd parameters. -/
theorem lemma3II_of_lemma3I (parts : P2L3.LEM3I) : P2L3B.LEM3II := by
  intro B W _ _ _ _ _ M cs χ hirr X
  suffices count : ∀ m : ℕ, 1 ≤ m →
      2 * (Module.finrank ℝ X : ℤ) * (P2L3.Fall cs χ X m : ℤ) =
        ((m : ℤ) * (P2L2.hC χ : ℤ) + 2) *
          ∑ U : Finset B, (U.card : ℤ) * P2L3.sU (Module.finrank ℝ X) U * P2L3.KnegU cs χ U X m from
    ⟨count, polynomial_of_count cs χ X count⟩
  by_cases hk : Module.finrank ℝ X = 0
  · exact fun m _ => count_of_finrank_zero cs χ X hk m
  have hparts := parts B W M cs χ hirr X
  obtain ⟨P, hP⟩ := parabolic_sum_polynomial cs χ X (P2L3.sU (Module.finrank ℝ X))
  obtain ⟨Q, hQ⟩ := parabolic_sum_polynomial cs χ X
    (fun U => (U.card : ℤ) * P2L3.sU (Module.finrank ℝ X) U)
  apply count_from_even (fun m => (P2L3.Fall cs χ X m : ℤ)) _ _ _ P Q _ hQ
  · intro r
    have h := (hparts (2 * (r + 1)) (by omega)).1
    simpa only [h, mul_assoc] using even_double_count cs χ X (r + 1)
  · intro m hm
    rw [(hparts m hm).2]
    exact hP m

private theorem lemma3I_of_fibre_counts
    (fibres : ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
      ∀ (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ), 1 ≤ m → ∀ U : Finset B,
        (P2L3.FU cs χ U X m : ℤ) = P2L3.sU (Module.finrank ℝ X) U * P2L3.KnegU cs χ U X m) :
    P2L3.LEM3I := by
  intro B W _ _ _ _ _ M cs χ hirr X m hm
  have hf := fibres B W M cs χ hirr X m hm
  refine ⟨hf, ?_⟩
  rw [Fall_eq_sum_FU cs χ hirr X m, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun U _ => hf U)

/-- Summing the prescribed-product counts gives all fibres in Lemma 3(i). -/
private theorem lemma3I_of_positive_products
    (products : ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
      ∀ (m : ℕ), 1 ≤ m → ∀ (U : Finset B) (w z : P2L3.NCU χ U), z.val = P2L3.gU χ U →
        let p := P2L3.gU χ U * w.val⁻¹
        ({d : Finset (Fin (P2L2.word χ m).length) | P2L2.IsPos χ m d ∧
          P2L2.prodL χ m d = p ∧ PRINTBR.reflLen cs p = d.card}.ncard : ℤ) =
            (-1 : ℤ) ^ PRINTBR.reflLen cs p * (((P2L3.zetaU χ U)⁻¹) ^ m) w z) :
    P2L3.LEM3I := by
  apply lemma3I_of_fibre_counts
  intro B W _ _ _ _ _ M cs χ hirr X m hm U
  exact fibre_count_of_positive_products cs χ hirr U X m (products B W M cs χ hirr m hm U)

/-- The first claim in the proof of Lemma 2, for the full Coxeter system, gives Lemma 3(i). -/
theorem lemma3I_of_lemma2_first_claim
    (positive_products : ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
      ∀ (m : ℕ), 1 ≤ m → ∀ p : P2L2.NCt χ,
        ({d : Finset (Fin (P2L2.word χ m).length) | P2L2.IsPos χ m d ∧
          P2L2.prodL χ m d = p.val ∧ PRINTBR.reflLen cs p.val = d.card}.ncard : ℤ) =
            (-1 : ℤ) ^ PRINTBR.reflLen cs p.val *
              (((P2L2.zeta1 χ)⁻¹) ^ m) ⟨1, F48.RlApi.absLe_one_left cs _⟩ p) :
    P2L3.LEM3I := by
  apply lemma3I_of_positive_products
  intro B W _ _ _ _ _ M cs χ hirr m hm U w z hz
  obtain ⟨p, hp, he⟩ := inverse_entry_full_interval cs χ hirr U w z hz m
  simpa only [hp, he] using positive_products B W M cs χ hirr m hm p

section Identity

variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

/-- At the identity the unique reduced positive subword is empty, and every
inverse zeta power has bottom diagonal entry one. -/
theorem positive_products_identity (m : ℕ) (p : P2L2.NCt χ) (hp : p.val = 1) :
    ({d : Finset (Fin (P2L2.word χ m).length) | P2L2.IsPos χ m d ∧ P2L2.prodL χ m d = p.val ∧
      PRINTBR.reflLen cs p.val = d.card}.ncard : ℤ) = (-1 : ℤ) ^ PRINTBR.reflLen cs p.val *
        (((P2L2.zeta1 χ)⁻¹) ^ m) ⟨1, F48.RlApi.absLe_one_left cs _⟩ p := by
  let b : P2L2.NCt χ := ⟨1, F48.RlApi.absLe_one_left cs _⟩
  have hb : p = b := Subtype.ext hp
  have hl : PRINTBR.reflLen cs p.val = 0 := by rw [hp]; exact F9.Carter.reflLength_one cs
  have empty : {d : Finset (Fin (P2L2.word χ m).length) | P2L2.IsPos χ m d ∧
      P2L2.prodL χ m d = p.val ∧ PRINTBR.reflLen cs p.val = d.card} = {∅} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hl]
    constructor
    · intro hd; exact Finset.card_eq_zero.mp hd.2.2.symm
    · rintro rfl; simp [hp, P2L2.IsPos, P2L2.prodL]
  rw [empty, Set.ncard_singleton, hl, pow_zero, one_mul, hb]
  let A := P2L2.zeta1 χ
  let E : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ := fun x _ => if x = b then 1 else 0
  have col (D : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ) (x y : P2L2.NCt χ) : (D * E) x y = D x b := by
    change ∑ v : P2L2.NCt χ, D x v * E v y = _
    simp [E, mul_ite]
  have fixed : A * E = E := by
    ext x y
    have he : PRINTBR.absOrd cs x.val b.val ↔ x = b :=
      ⟨fun h => Subtype.ext (F48.RlApi.absLe_antisymm cs h (F48.RlApi.absLe_one_left cs _)),
       fun e => e ▸ F48.RlApi.absLe_refl cs _⟩
    rw [col]
    simp only [A, P2L2.zeta1, he, E]
  have hunit : IsUnit A := by
    have hn := nilpotent_of_interval cs (PRINTBR.coxC χ) A (fun _ _ => rfl)
    simpa only [sub_add_cancel] using hn.isUnit_add_one
  have inv_fixed : A⁻¹ * E = E := calc
    A⁻¹ * E = A⁻¹ * (A * E) := congrArg (A⁻¹ * ·) fixed.symm
    _ = E := by rw [← mul_assoc, A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp hunit), one_mul]
  have power (j : ℕ) : A⁻¹ ^ j * E = E := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, inv_fixed, ih]
  have h := congrArg (fun D : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ => D b b) (power m)
  change (A⁻¹ ^ m * E) b b = E b b at h
  rw [col] at h
  simpa [E] using h.symm

end Identity

end HXP2L3BAux

theorem P2L3B.unitProof_P2L3B : P2L3B.UNIT_P2L3B := by
  apply HXP2L3BAux.lemma3II_of_lemma3I
  apply HXP2L3BAux.lemma3I_of_lemma2_first_claim
  intro B W _ _ _ _ _ M cs χ hirr m hm p
  by_cases hp : p.val = 1
  · exact HXP2L3BAux.positive_products_identity cs χ m p hp
  · classical
    let N := P2L2.NCt χ
    let Mat := Matrix N N ℤ
    let r := PRINTBR.reflLen cs
    let g := PRINTBR.coxC χ
    let H (a : ℤ) (t : W) : Mat := fun x y =>
      if x.val * t = y.val ∧ r x.val + 1 = r y.val then a else 0
    let select {I : Type} [DecidableEq I] (L : List I) (s : Finset I) := L.filter (fun i => decide (i ∈ s))
    have expand {I : Type} [DecidableEq I] (L : List I) (hn : L.Nodup) (F : I → Mat) :
        (L.map (fun i => 1 + F i)).prod = ∑ s ∈ L.toFinset.powerset, ((select L s).map F).prod := by
      induction L with
      | nil => simp [select]
      | cons i l ih =>
        obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
        have ha : i ∉ l.toFinset := by simpa using hi
        rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.sum_powerset_insert ha,
          add_mul, one_mul, ih hl, Finset.mul_sum]
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl
          intro s hs
          have h : i ∉ s := fun he => ha (Finset.mem_powerset.mp hs he)
          simp [select, h]
        · apply Finset.sum_congr rfl
          intro s _
          have he : select l (insert i s) = select l s := by
            apply List.filter_congr
            intro j hj
            have hne : j ≠ i := fun h => hi (h ▸ hj)
            simp [hne]
          have h : select (i :: l) (insert i s) = i :: select l (insert i s) := by simp [select]
          simp only [h, he, List.map_cons, List.prod_cons]
    have path (a : ℤ) (L : List W) (href : ∀ t ∈ L, cs.IsReflection t) (x y : N) :
        ((L.map (H a)).prod) x y =
          if x.val * L.prod = y.val ∧ r x.val + L.length = r y.val then a ^ L.length else 0 := by
      induction L generalizing x with
      | nil =>
        change (1 : Matrix N N ℤ) x y = _
        by_cases he : x = y
        · subst y; simp
        · have hd : x.val ≠ y.val := fun h => he (Subtype.ext h)
          simp [he, hd]
      | cons t l ih =>
        have ht := href t (by simp)
        have hr (v) (hv : v ∈ l) := href v (List.mem_cons_of_mem _ hv)
        have hrl : r l.prod ≤ l.length := F48.RlApi.reflLength_le_length cs l hr
        have hrt : r t = 1 := F48.RlApi.reflLength_of_isReflection cs ht
        by_cases ok : r x.val + 1 = r (x.val * t) ∧ PRINTBR.absOrd cs (x.val * t) g
        · let z : N := ⟨x.val * t, ok.2⟩
          have hz (v : N) : (x.val * t = v.val ∧ r x.val + 1 = r v.val) ↔ v = z :=
            ⟨fun h => Subtype.ext h.1.symm, fun he => he ▸ ⟨rfl, ok.1⟩⟩
          rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
          simp only [H, hz, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [ih hr z]
          have e : z.val * l.prod = x.val * (t * l.prod) := mul_assoc _ _ _
          have d : r z.val + l.length = r x.val + (l.length + 1) := by
            change r (x.val * t) + _ = _
            rw [← ok.1]
            omega
          simp only [List.prod_cons, List.length_cons, e, d, mul_ite, mul_zero, pow_succ']
        · have no (v : N) : ¬ (x.val * t = v.val ∧ r x.val + 1 = r v.val) := by
            rintro ⟨he, hlen⟩
            exact ok ⟨he ▸ hlen, he ▸ v.property⟩
          have impossible : ¬ (x.val * (t * l.prod) = y.val ∧ r x.val + (l.length + 1) = r y.val) := by
            rintro ⟨he, hlen⟩
            have eq : x.val * t * l.prod = y.val := (mul_assoc _ _ _).trans he
            have t₁ : r (x.val * t) ≤ r x.val + r t := F48.RlApi.reflLength_mul_le cs _ _
            have t₂ : r (x.val * t * l.prod) ≤ r (x.val * t) + r l.prod := F48.RlApi.reflLength_mul_le cs _ _
            rw [eq] at t₂
            have ho : PRINTBR.absOrd cs (x.val * t) y.val := by
              change r (x.val * t) + r ((x.val * t)⁻¹ * y.val) = r y.val
              rw [show (x.val * t)⁻¹ * y.val = l.prod by rw [← eq, inv_mul_cancel_left]]
              omega
            exact ok ⟨by omega, F48.RlApi.absLe_trans cs ho y.property⟩
          rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
          simp [H, no, impossible]
    let transfer (a : ℤ) (L : List W) : Mat := (L.map (fun t => 1 + H a t)).prod
    have selected_card {I : Type} [DecidableEq I] (L : List I) (hn : L.Nodup)
        (s : Finset I) (hs : s ⊆ L.toFinset) : (select L s).length = s.card := by
      have equal : (select L s).toFinset = s := by
        ext i
        simp only [List.mem_toFinset, select, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
        exact fun h => List.mem_toFinset.mp (hs h)
      exact (List.toFinset_card_of_nodup (hn.filter _)).symm.trans (congrArg Finset.card equal)
    have count {I : Type} [DecidableEq I] (L : List I) (hn : L.Nodup) (f : I → W)
        (hrf : ∀ i ∈ L, cs.IsReflection (f i)) (a : ℤ) (x y : N) :
        transfer a (L.map f) x y = ∑ s ∈ L.toFinset.powerset,
          if x.val * ((select L s).map f).prod = y.val ∧ r x.val + s.card = r y.val then a ^ s.card else 0 := by
      simp only [transfer, List.map_map, Function.comp_def]
      rw [expand L hn, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro s hs
      have hr (t : W) (ht : t ∈ (select L s).map f) : cs.IsReflection t := by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
        exact hrf i (List.mem_filter.mp hi).1
      have he := path a ((select L s).map f) hr x y
      simpa only [List.map_map, Function.comp_def, List.length_map,
        selected_card L hn s (Finset.mem_powerset.mp hs)] using he
    let word := P2L2.word χ m
    let I := Fin word.length
    let f (i : I) := (word.get i).2
    let interior (e : ℕ × W) := e.1 ≠ 0 ∧ e.1 ≠ m * P2L2.hC χ + 1
    let L := (List.finRange word.length).filter (fun i => decide (interior (word.get i)))
    have hn : L.Nodup := (List.nodup_finRange _).filter _
    have hrf (i : I) (_ : i ∈ L) : cs.IsReflection (f i) :=
      HXP2L3BAux.block_reflection χ (word.get i).1 _ (HXP2L3BAux.letter_in_block χ m i).2
    have hmL (i : I) : i ∈ L.toFinset ↔ interior (word.get i) := by simp [L]
    have hpL (s : Finset I) : s ⊆ L.toFinset ↔ P2L2.IsPos χ m s :=
      ⟨fun hs i hi => (hmL i).mp (hs hi), fun hs i hi => (hmL i).mpr (hs i hi)⟩
    have hprod (s : Finset I) (hs : s ⊆ L.toFinset) : ((select L s).map f).prod = P2L2.prodL χ m s := by
      have hf : select L s = (List.finRange word.length).filter (fun i => decide (i ∈ s)) := by
        simp only [select, L, List.filter_filter]
        apply List.filter_congr
        intro i _
        by_cases hi : i ∈ s
        · simp [hi]
          exact (hmL _).mp (hs hi)
        · simp [hi]
      rw [hf]
      rfl
    let b : N := ⟨1, F48.RlApi.absLe_one_left cs _⟩
    let good (s : Finset I) := P2L2.prodL χ m s = p.val ∧ r p.val = s.card
    let C := L.toFinset.powerset.filter good
    have hc : {d : Finset (Fin (P2L2.word χ m).length) | P2L2.IsPos χ m d ∧
        P2L2.prodL χ m d = p.val ∧ PRINTBR.reflLen cs p.val = d.card}.ncard = C.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext d
      simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_powerset, hpL, good, Set.mem_ofPred_eq, r]
    have hlen : r b.val = 0 := F9.Carter.reflLength_one cs
    have signedCount : transfer (-1) (L.map f) b p = (-1 : ℤ) ^ r p.val * C.card := by
      rw [count L hn f hrf]
      calc
        _ = ∑ s ∈ L.toFinset.powerset, if good s then (-1 : ℤ) ^ r p.val else 0 := by
          apply Finset.sum_congr rfl
          intro s hs
          have cond : (b.val * ((select L s).map f).prod = p.val ∧ r b.val + s.card = r p.val) ↔ good s := by
            rw [hprod s (Finset.mem_powerset.mp hs), hlen, zero_add]
            change (1 * _ = _ ∧ _ = _) ↔ _
            rw [one_mul]
            exact and_congr_right fun _ => eq_comm
          simp only [cond]
          by_cases h : good s
          · simp [h, h.2]
          · simp [h]
        _ = _ := by rw [← Finset.sum_filter]; simp [C, mul_comm]
    suffices step : transfer (-1) (L.map f) = ((P2L2.zeta1 χ)⁻¹) ^ m by
      rw [hc]
      change (C.card : ℤ) = (-1 : ℤ) ^ r p.val * (((P2L2.zeta1 χ)⁻¹) ^ m) b p
      rw [← step, signedCount, ← mul_assoc, ← mul_pow]
      norm_num
    let h := P2L2.hC χ
    let block (i : ℕ) := P2L2.blk χ (i + 1)
    let letters (s k : ℕ) := (List.range k).flatMap (fun i => block (s + i))
    have list_word : L.map f = letters 0 (m * h) := by
      let n := m * h
      let tag (i : ℕ) := (P2L2.blk χ i).map (Prod.mk i)
      let inner := (List.range n).flatMap (fun i => tag (i + 1))
      have hw : word = tag 0 ++ inner ++ tag (n + 1) := by
        change (List.range ((n + 1) + 1)).flatMap tag = _
        rw [List.range_succ, List.flatMap_append, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp [inner]
      have hget : (List.finRange word.length).map word.get = word := by
        simp only [List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_get]
      have he : L.map f = (word.filter (fun e => decide (interior e))).map Prod.snd := by
        calc
          _ = (((List.finRange word.length).map word.get).filter (fun e => decide (interior e))).map Prod.snd := by
            simp only [List.filter_map, List.map_map, Function.comp_def]
            rfl
          _ = _ := by rw [hget]
      have hinner : inner.filter (fun e => decide (interior e)) = inner := by
        apply List.filter_eq_self.mpr
        intro e he
        obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp he
        apply decide_eq_true
        have hi' := List.mem_range.mp hi
        change i + 1 ≠ 0 ∧ i + 1 ≠ n + 1
        omega
      have beg : (tag 0).filter (fun e => decide (interior e)) = [] := by simp [tag, interior, List.filter_map]
      have last : (tag (n + 1)).filter (fun e => decide (interior e)) = [] := by
        simp [tag, interior, n, h, List.filter_map]
      rw [he, hw, List.filter_append, List.filter_append, beg, last, hinner, List.nil_append, List.append_nil]
      simp [inner, tag, letters, block, n, List.map_flatMap, Function.comp_def]
    have black (t : W) : t ∈ P2L2.blk χ h ↔ ∃ j, χ.colour j = true ∧ cs.simple j = t := by
      have hpos : 0 < h := orderOf_pos g
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      let o := F9.opp cs Set.univ
      have ho : Function.Involutive o := (F9.Glue.opp_univ_spec cs).1
      have cc := F9.lemmaCC cs hirr (F16.Glue.toF9 χ)
      have colour (j : B) : χ.colour j = decide (Odd k) ↔ χ.colour (o j) = true := by
        rcases Nat.even_or_odd h with he | hd
        · have hc : χ.colour (o j) = χ.colour j := cc.1.mp he j
          have hk' : Odd k := by rw [hk, Nat.even_add_one] at he; exact Nat.not_even_iff_odd.mp he
          simp [hk', hc]
        · have hc : χ.colour (o j) ≠ χ.colour j := cc.2.1.mp hd j
          have hk' : ¬ Odd k := by rwa [hk, Nat.odd_add_one] at hd
          cases h1 : χ.colour j <;> cases h2 : χ.colour (o j) <;> simp_all
      let P := F9.altProd (χ.prod false) (χ.prod true) k
      have hw : F9.longest cs Set.univ = P * χ.prod (decide (Odd k)) := by
        have he : F9.altProd (χ.prod false) (χ.prod true) h = F9.longest cs Set.univ :=
          (F9.lemmaAW_word cs hirr (F16.Glue.toF9 χ)).2
        rw [← he, hk, F9.Word.altProd_succ_right]
        rcases Nat.even_or_odd k with hev | hod
        · simp [P, hev, Nat.not_odd_iff_even.mpr hev]
        · simp [P, hod, Nat.not_even_iff_odd.mpr hod]
      have root (j : B) (hj : χ.colour j = decide (Odd k)) :
          MulAut.conj P (cs.simple j) = cs.simple (o j) := by
        let q := χ.prod (decide (Odd k))
        have eq : q * cs.simple j = cs.simple j * q := (HXP2L3BAux.colour_product_commutes χ j _ hj).eq.symm
        have hq : q * cs.simple j * q⁻¹ = cs.simple j := by rw [eq, mul_inv_cancel_right]
        calc
          _ = MulAut.conj (P * q) (cs.simple j) := by
            simp only [MulAut.conj_apply, mul_inv_rev]
            rw [show P * q * cs.simple j * (q⁻¹ * P⁻¹) = P * (q * cs.simple j * q⁻¹) * P⁻¹ by group, hq]
          _ = _ := by rw [← hw, MulAut.conj_apply, F9.Glue.longest_inv, (F9.Glue.opp_univ_spec cs).2.1]
      rw [hk, HXP2L3BAux.block_succ_alt]
      constructor
      · rintro ⟨j, hj, he⟩
        exact ⟨o j, (colour j).mp hj, (root j hj).symm.trans he⟩
      · rintro ⟨j, hj, he⟩
        have hc := (colour (o j)).mpr (by rwa [ho])
        exact ⟨o j, hc, (root _ hc).trans (by rwa [ho])⟩
    have block_perm (i : ℕ) : (P2L2.blk χ (h + i)).Perm (P2L2.blk χ i) := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        match i with
        | 0 =>
          apply (List.perm_ext_iff_of_nodup (HXP2L3BAux.block_nodup χ _) (HXP2L3BAux.block_nodup χ _)).mpr
          intro t
          simp [black, P2L2.blk]
        | 1 =>
          apply (List.perm_ext_iff_of_nodup (HXP2L3BAux.block_nodup χ _) (HXP2L3BAux.block_nodup χ _)).mpr
          intro t
          have he := HXP2L3BAux.last_block_labels χ hirr 1 t
          simpa only [one_mul, h, P2L2.blk, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] using he
        | j + 2 =>
          rw [← Nat.add_assoc h j 2, P2L2.blk, P2L2.blk]
          exact (ih j (by omega)).map _
    have commuteBlock (i : ℕ) (u v : W) (hu : u ∈ block i) (hv : v ∈ block i) : Commute u v := by
      obtain ⟨j, hj, rfl⟩ := (HXP2L3BAux.block_succ_alt χ i u).mp hu
      obtain ⟨j', hj', rfl⟩ := (HXP2L3BAux.block_succ_alt χ i v).mp hv
      exact (χ.comm j j' (hj.trans hj'.symm)).map _
    have factorComm (a : ℤ) (u v : W) (hu : cs.IsReflection u) (hv : cs.IsReflection v)
        (hc : Commute u v) : Commute (1 + H a u) (1 + H a v) := by
      have hH : H a u * H a v = H a v * H a u := by
        ext x y
        have e₁ := path a [u,v] (by simpa using And.intro hu hv) x y
        have e₂ := path a [v,u] (by simpa using And.intro hv hu) x y
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc.eq] at e₁ e₂
        exact e₁.trans e₂.symm
      change (1 + H a u) * (1 + H a v) = (1 + H a v) * (1 + H a u)
      simp only [add_mul, mul_add, one_mul, mul_one, hH]
      abel
    have period (a : ℤ) (i : ℕ) : transfer a (block (h + i)) = transfer a (block i) := by
      have perm : (block (h + i)).Perm (block i) := by
        change (P2L2.blk χ (h + i + 1)).Perm _
        rw [Nat.add_assoc]
        exact block_perm (i + 1)
      apply Eq.symm
      apply (perm.symm.map (fun t => 1 + H a t)).prod_eq'
      apply List.pairwise_of_forall_mem_list
      intro u hu v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
      exact factorComm a j k (HXP2L3BAux.block_reflection χ _ _ hj) (HXP2L3BAux.block_reflection χ _ _ hk)
        (commuteBlock i j k hj hk)
    have periods (a : ℤ) (k i : ℕ) : transfer a (block (k * h + i)) = transfer a (block i) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show (k + 1) * h + i = h + (k * h + i) by rw [Nat.succ_mul]; omega, period, ih]
    have evalBlocks (a : ℤ) (s k : ℕ) : transfer a (letters s k) =
        ((List.range k).map (fun i => transfer a (block (s + i)))).prod := by
      have flatten (l : List ℕ) : transfer a (l.flatMap (fun i => block (s + i))) =
          (l.map (fun i => transfer a (block (s + i)))).prod := by
        induction l with
        | nil => simp [transfer]
        | cons i l ih =>
          simpa only [List.flatMap_cons, List.map_cons, List.prod_cons, transfer, List.map_append, List.prod_append] using
            congrArg (fun A : Mat => transfer a (block (s + i)) * A) ih
      exact flatten _
    let base := letters 0 h
    have repeatPeriod (a : ℤ) (k : ℕ) : transfer a (letters 0 (k * h)) = transfer a base ^ k := by
      simp only [base, evalBlocks, Nat.zero_add]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, List.range_add, List.map_append, List.prod_append, ih, pow_succ]
        apply congrArg (_ * ·)
        congr 1
        rw [List.map_map]
        apply List.map_congr_left
        intro i _
        exact periods a k i
    have href_base (t : W) (ht : t ∈ base) : cs.IsReflection t := by
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
      exact HXP2L3BAux.block_reflection χ _ t hi
    have squareZero (t : W) (ht : cs.IsReflection t) : H 1 t * H 1 t = 0 := by
      ext x y
      have he := path 1 [t,t] (by simpa using ht) x y
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ht.mul_self,
        List.length_cons, List.length_nil] at he
      have hn : ¬ (x.val = y.val ∧ r x.val + (0 + 1 + 1) = r y.val) := by
        rintro ⟨hx, hlen⟩
        rw [hx] at hlen
        omega
      change (H 1 t * H 1 t) x y = (0 : ℤ)
      simpa [hn] using he
    have negH (t : W) : H (-1) t = - H 1 t := by
      ext x y
      change (if x.val * t = y.val ∧ r x.val + 1 = r y.val then (-1 : ℤ) else 0) =
        - (if x.val * t = y.val ∧ r x.val + 1 = r y.val then 1 else 0)
      split <;> simp
    have cancelLetter (t : W) (ht : cs.IsReflection t) : (1 + H (-1) t) * (1 + H 1 t) = 1 := by
      simp only [negH, add_mul, mul_add, one_mul, mul_one, neg_mul, squareZero t ht, neg_zero, add_zero]
      abel
    have cancelPeriod (l : List W) (hr : ∀ t ∈ l, cs.IsReflection t) : transfer (-1) l * transfer 1 l.reverse = 1 := by
      induction l with
      | nil => simp [transfer]
      | cons t l ih =>
        have eql := ih (fun u hu => hr u (List.mem_cons_of_mem _ hu))
        have eqh := cancelLetter t (hr _ (by simp))
        have e : transfer 1 (t :: l).reverse = transfer 1 l.reverse * (1 + H 1 t) := by
          simp [transfer, List.reverse_cons]
        rw [e]
        change ((1 + H (-1) t) * transfer (-1) l) * (transfer 1 l.reverse * (1 + H 1 t)) = 1
        calc
          _ = (1 + H (-1) t) * (transfer (-1) l * transfer 1 l.reverse) * (1 + H 1 t) := by simp [mul_assoc]
          _ = 1 := by rw [eql, mul_one, eqh]
    let Z := P2L2.zeta1 χ
    suffices rising : transfer 1 base.reverse = Z by
      have unitZ : IsUnit Z := by
        have nil := HXP2L3BAux.nilpotent_of_interval cs g Z (fun _ _ => rfl)
        simpa only [sub_add_cancel] using nil.isUnit_add_one
      have eq := cancelPeriod base href_base
      rw [rising] at eq
      have inv : transfer (-1) base = Z⁻¹ := calc
        _ = transfer (-1) base * (Z * Z⁻¹) := by rw [Z.mul_nonsing_inv (Z.isUnit_iff_isUnit_det.mp unitZ), mul_one]
        _ = Z⁻¹ := by rw [← mul_assoc, eq, one_mul]
      rw [list_word, repeatPeriod, inv]
    let seq := base.reverse
    let indices := List.finRange seq.length
    let subprod (s : Finset (Fin seq.length)) := ((select indices s).map seq.get).prod
    have all_indices : indices.map seq.get = seq := by
      simp only [indices, List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_get]
    have hn' : indices.Nodup := List.nodup_finRange _
    have all_ref (i : Fin seq.length) (_ : i ∈ indices) : cs.IsReflection (seq.get i) := by
      apply href_base
      exact List.mem_reverse.mp (seq.get_mem i)
    have subset (s : Finset (Fin seq.length)) : s ⊆ indices.toFinset := fun i _ => by simp [indices]
    have lenprod (s : Finset (Fin seq.length)) : r (subprod s) ≤ s.card := by
      have hr (t) (ht : t ∈ (select indices s).map seq.get) : cs.IsReflection t := by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
        exact all_ref i (List.mem_filter.mp hi).1
      have he := F48.RlApi.reflLength_le_length cs _ hr
      change r (subprod s) ≤ ((select indices s).map seq.get).length at he
      simpa only [List.length_map, selected_card indices hn' s (subset s)] using he
    suffices falling : ∀ q : P2L2.NCt χ, ∃! s : Finset (Fin seq.length), subprod s = q.val ∧ s.card = r q.val by
      ext x y
      change transfer 1 seq x y = _
      rw [← all_indices, count indices hn' seq.get all_ref]
      by_cases xy : PRINTBR.absOrd cs x.val y.val
      · let v := x.val⁻¹ * y.val
        have hv : r x.val + r v = r y.val := xy
        have vy : PRINTBR.absOrd cs v y.val := by
          have he : v⁻¹ * y.val = y.val⁻¹ * x.val * (y.val⁻¹)⁻¹ := by dsimp [v]; group
          rw [PRINTBR.absOrd, he, HXPRINTBR.reflLen_conj]
          exact (Nat.add_comm _ _).trans hv
        let q : N := ⟨v, F48.RlApi.absLe_trans cs vy y.property⟩
        obtain ⟨s₀, hs₀, unique⟩ := falling q
        have cond (s : Finset (Fin seq.length)) :
            (x.val * ((select indices s).map seq.get).prod = y.val ∧ r x.val + s.card = r y.val) ↔ s = s₀ := by
          change (x.val * subprod s = y.val ∧ _) ↔ _
          constructor
          · rintro ⟨hprod, hlen⟩
            apply unique
            refine ⟨?_, by change s.card = r v; omega⟩
            change subprod s = x.val⁻¹ * y.val
            rw [← hprod, inv_mul_cancel_left]
          · rintro rfl
            rw [hs₀.1, hs₀.2]
            exact ⟨mul_inv_cancel_left _ _, hv⟩
        simp only [cond, one_pow, Finset.sum_ite_eq', Finset.mem_powerset, subset, ite_true, Z, P2L2.zeta1, xy]
      · have no (s : Finset (Fin seq.length)) : ¬ (x.val * ((select indices s).map seq.get).prod = y.val ∧
            r x.val + s.card = r y.val) := by
          rintro ⟨e, he⟩
          apply xy
          change r x.val + r (x.val⁻¹ * y.val) = r y.val
          change x.val * subprod s = y.val at e
          rw [show x.val⁻¹ * y.val = subprod s by rw [← e, inv_mul_cancel_left]]
          have t : r (x.val * subprod s) ≤ r x.val + r (subprod s) := F48.RlApi.reflLength_mul_le cs _ _
          rw [e] at t
          have u := lenprod s
          omega
        simp [no, Z, P2L2.zeta1, xy]
    let χ' : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
    let cls := F26.classList χ'
    let Ω := F26.awList χ' false h
    have reduced : cs.IsReduced Ω := F26.hred cs hirr χ' false
    have longest : cs.wordProd Ω = F9.longest cs Set.univ := by
      rw [show Ω = F26.awList χ' false h by rfl, F26.Glue.wordProd_awList]
      exact (F9.lemmaAW_word cs hirr (F16.Glue.toF9 χ)).2
    have apInv (u v : List B) : cs.leftInvSeq (u ++ v) =
        cs.leftInvSeq u ++ (cs.leftInvSeq v).map (MulAut.conj (cs.wordProd u)) := by
      have lc (l : List B) (i : B) : cs.leftInvSeq (l ++ [i]) =
          cs.leftInvSeq l ++ [MulAut.conj (cs.wordProd l) (cs.simple i)] := by
        simpa [List.concat_eq_append, MulAut.conj_apply] using cs.leftInvSeq_concat l i
      induction v using List.reverseRecOn with
      | nil => simp
      | append_singleton l i ih =>
        rw [← List.append_assoc, lc, ih, lc]
        simp [List.map_append, cs.wordProd_append, MulAut.conj_apply, mul_assoc]
    have invComm (l : List B) (hc : ∀ i ∈ l, ∀ j ∈ l, Commute (cs.simple i) (cs.simple j)) :
        cs.leftInvSeq l = l.map cs.simple := by
      induction l with
      | nil => simp
      | cons j l ih =>
        have eq := apInv [j] l
        rw [ih (fun i hi k hk => hc i (by simp [hi]) k (by simp [hk]))] at eq
        simp only [CoxeterSystem.leftInvSeq_singleton, List.map_map,
          List.cons_append, List.nil_append, List.map_cons] at eq ⊢
        rw [eq]
        congr 1
        apply List.map_congr_left
        intro k hk
        have cg := hc j (by simp) k (by simp [hk])
        simp only [Function.comp_apply, MulAut.conj_apply, cs.wordProd_singleton, cg.eq, mul_inv_cancel_right]
    have classInv (e : Bool) : cs.leftInvSeq (cls e) = (cls e).map cs.simple :=
      invComm _ (fun i hi j hj => χ.comm _ _ (((F26.Glue.mem_classList χ' e i).mp hi).trans
        ((F26.Glue.mem_classList χ' e j).mp hj).symm))
    have cprod (e : Bool) : cs.wordProd (cls e) = χ.prod e := (F26.Glue.prod_eq_wordProd_classList χ' e).symm
    have ginv : g⁻¹ = χ.prod false * χ.prod true := by
      simp only [g, PRINTBR.coxC, mul_inv_rev, HXPRINTBR.prod_inv_self]
    have shift (i : ℕ) : block (2 + i) = (block i).map (MulAut.conj g⁻¹) := by
      change P2L2.blk χ (2 + i + 1) = _
      rw [show 2 + i + 1 = (i + 1) + 2 by omega, P2L2.blk]
      apply List.map_congr_left
      intro t _
      simp only [MulAut.conj_apply, inv_inv, g]
    have shL (k : ℕ) : letters 2 k = (letters 0 k).map (MulAut.conj g⁻¹) := by
      simp [letters, List.map_flatMap, shift]
    have fst : block 0 = (cls false).map cs.simple := rfl
    have snd : block 1 = ((cls true).map cs.simple).map (MulAut.conj (χ.prod false)) := by
      change (((cls true).map cs.simple).map (fun t => g⁻¹ * t * g)) = _
      simp only [List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro i hi
      have hc := HXP2L3BAux.colour_product_commutes χ i true ((F26.Glue.mem_classList χ' true i).mp hi)
      change g⁻¹ * cs.simple i * g = χ.prod false * cs.simple i * (χ.prod false)⁻¹
      rw [ginv]
      change _ * _ * _ * (χ.prod true * χ.prod false) = _
      rw [mul_assoc (χ.prod false) (χ.prod true), ← hc.eq, ← HXPRINTBR.prod_inv_self cs χ true]
      simp [mul_assoc, HXPRINTBR.prod_inv_self]
      calc χ.prod true * (χ.prod true * χ.prod false) =
            (χ.prod true)⁻¹ * (χ.prod true * χ.prod false) := by rw [HXPRINTBR.prod_inv_self]
           _ = _ := inv_mul_cancel_left _ _
    have listInv (k : ℕ) : letters 0 k = cs.leftInvSeq (F26.awList χ' false k) := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        match k with
        | 0 => simp [letters, F26.awList]
        | 1 =>
          change block 0 ++ [] = cs.leftInvSeq (cls false ++ [])
          simp [fst, classInv]
        | k + 2 =>
          have split : letters 0 (k + 2) = block 0 ++ block 1 ++ letters 2 k := by
            change (List.range (k + 2)).flatMap _ = _
            rw [Nat.add_comm k 2, List.range_add, List.flatMap_append, List.flatMap_map]
            simp [letters, List.range_succ]
          rw [split, shL, ih k (by omega), fst, snd]
          change _ = cs.leftInvSeq (cls false ++ (cls true ++ F26.awList χ' false k))
          rw [← List.append_assoc, apInv, apInv, classInv, classInv, cs.wordProd_append, cprod, cprod, ginv]
    have invBase : base = cs.leftInvSeq Ω := listInv h
    have seqNodup : seq.Nodup := by
      change base.reverse.Nodup
      rw [invBase]
      exact List.nodup_reverse.mpr reduced.nodup_leftInvSeq
    have enumerates (t : W) (ht : cs.IsReflection t) : t ∈ seq := by
      let R : Finset W := Finset.univ.filter cs.IsReflection
      have subsetR : seq.toFinset ⊆ R := by
        intro t ht'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, href_base _ (List.mem_reverse.mp (List.mem_toFinset.mp ht'))⟩
      have hlen : seq.length = Ω.length := by simp [seq, invBase]
      have hcard : R.card = Nat.card {v : W // cs.IsReflection v} := by
        rw [Nat.card_eq_fintype_card]
        exact (Fintype.card_of_subtype R (fun v => by simp [R])).symm
      have he : seq.toFinset = R := by
        apply Finset.eq_of_subset_of_card_le subsetR
        rw [List.toFinset_card_of_nodup seqNodup, hlen, ← reduced.eq, longest, (F9.Glue.longest_univ_spec cs).2.1, hcard]
      apply List.mem_toFinset.mp
      rw [he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    let J := Fin seq.length
    let t (i : J) := seq.get i
    have selMem (s : Finset J) (i : J) : i ∈ select indices s ↔ i ∈ s := by
      simp only [select, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
      exact fun _ => List.mem_finRange i
    have subAppend (s : Finset J) (i : J) (hi : ∀ j ∈ s, j < i) :
        subprod (insert i s) = subprod s * t i := by
      have hn₁ : (select indices (insert i s)).Nodup := hn'.filter _
      have hn₂ : (select indices s ++ [i]).Nodup := by
        apply List.nodup_append'.mpr
        refine ⟨hn'.filter _, by simp, ?_⟩
        intro j hj hji
        have he : j = i := List.mem_singleton.mp hji
        exact (ne_of_lt (hi j ((selMem _ _).mp hj))) he
      have perm := (List.perm_ext_iff_of_nodup hn₁ hn₂).mpr (by
        intro j
        simp only [selMem, Finset.mem_insert, List.mem_append, List.mem_singleton]
        exact or_comm)
      have sorted : indices.Pairwise (· ≤ ·) := (List.sortedLT_finRange _).pairwise.imp (fun h => le_of_lt h)
      have so : (select indices s ++ [i]).Pairwise (· ≤ ·) := by
        apply List.pairwise_append.mpr
        refine ⟨sorted.filter _, by simp, ?_⟩
        intro j hj v hv
        obtain rfl := List.mem_singleton.mp hv
        exact (hi j ((selMem _ _).mp hj)).le
      have eqL : select indices (insert i s) = select indices s ++ [i] :=
        perm.eq_of_pairwise' (sorted.filter _) so
      change ((select indices (insert i s)).map seq.get).prod = _
      rw [eqL, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    have facLe (s : Finset J) (hs : r (subprod s) = s.card) (i : J) (hi : i ∈ s) :
        PRINTBR.absOrd cs (t i) (subprod s) := by
      let l := (select indices s).map seq.get
      have hr (u) (hu : u ∈ l) : cs.IsReflection u := by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hu
        exact all_ref k (List.mem_filter.mp hk).1
      have he : PRINTBR.reflLen cs l.prod = l.length := by
        rw [show l.length = s.card by simp [l, selected_card indices hn' s (subset s)]]
        exact hs
      have hm' : t i ∈ l := List.mem_map.mpr ⟨i, (selMem s i).mpr hi, rfl⟩
      have pair := F48.Subw.subword cs l [t i] hr he (List.singleton_sublist.mpr hm')
      have rel : PRINTBR.absOrd cs [t i].prod (subprod s) := pair.2
      simpa only [List.prod_singleton] using rel
    suffices avoid : ∀ (s : Finset J) (i : J), r (subprod s) = s.card → PRINTBR.absOrd cs (subprod s) g →
        (∀ j ∈ s, j < i) → ¬ PRINTBR.absOrd cs (t i) (subprod s) by
      have build (k : ℕ) (q : N) (eq : r q.val = k) : ∃! s : Finset J, subprod s = q.val ∧ s.card = r q.val := by
        induction k generalizing q with
        | zero =>
          have hq : q.val = 1 := (F48.RlApi.reflLength_eq_zero_iff cs _).mp eq
          refine ⟨∅, ⟨?_, by simp [eq]⟩, ?_⟩
          · simp [subprod, select, hq]
          · exact fun s hs => Finset.card_eq_zero.mp (hs.2.trans eq)
        | succ k ih =>
          let eligible := Finset.univ.filter (fun i : J => PRINTBR.absOrd cs (t i) q.val)
          have emem (i : J) : i ∈ eligible ↔ PRINTBR.absOrd cs (t i) q.val := by simp [eligible]
          have ne : eligible.Nonempty := by
            obtain ⟨us, hlen, hr, hprod⟩ := F48.RlApi.exists_list_reflLength cs q.val
            cases us with
            | nil =>
              change 0 = r q.val at hlen
              omega
            | cons u us =>
              have hu := hr u (by simp)
              obtain ⟨i, hi⟩ := List.mem_iff_get.mp (enumerates u hu)
              refine ⟨i, (emem _).mpr ?_⟩
              change PRINTBR.absOrd cs (seq.get i) q.val
              rw [hi, ← hprod]
              have H := F48.Subw.subword cs (u :: us) [u] hr (hprod ▸ hlen.symm)
                (List.singleton_sublist.mpr (by simp))
              have rel : PRINTBR.absOrd cs [u].prod (u :: us).prod := H.2
              simpa only [List.prod_singleton] using rel
          let i := eligible.max' ne
          have hi : PRINTBR.absOrd cs (t i) q.val := (emem _).mp (Finset.max'_mem _ _)
          have ub (j : J) (hj : PRINTBR.absOrd cs (t j) q.val) : j ≤ i := Finset.le_max' _ _ ((emem _).mpr hj)
          have ht : cs.IsReflection (t i) := all_ref _ (by simp [indices])
          have rt : r (t i) = 1 := F48.RlApi.reflLength_of_isReflection cs ht
          let v := q.val * t i
          have tq : v * t i = q.val := by simp [v, mul_assoc, ht.mul_self]
          have hlen : r v = k := by
            have he := (HXP2L3BAux.absOrd_right_length cs _ _).mp hi
            change r (t i) + r (q.val * (t i)⁻¹) = r q.val at he
            rw [ht.inv, rt] at he
            change r (q.val * t i) = _
            omega
          have vq : PRINTBR.absOrd cs v q.val := by
            change r v + r (v⁻¹ * q.val) = r q.val
            rw [show v⁻¹ * q.val = t i by rw [← tq, inv_mul_cancel_left], hlen, rt, eq]
          let w : N := ⟨v, F48.RlApi.absLe_trans cs vq q.property⟩
          obtain ⟨s, hs, huniq⟩ := ih w hlen
          have vr : r (subprod s) = s.card := hs.1 ▸ hs.2.symm
          have hslt (j) (hj : j ∈ s) : j < i := by
            have h := facLe s vr j hj
            rw [hs.1] at h
            refine lt_of_le_of_ne (ub j (F48.RlApi.absLe_trans cs h vq)) ?_
            intro ej
            subst j
            have he := (HXP2L3BAux.absOrd_right_length cs _ _).mp h
            change r (t i) + r (v * (t i)⁻¹) = r v at he
            rw [ht.inv, tq, rt] at he
            omega
          have notin : i ∉ s := fun hi' => (lt_irrefl i) (hslt i hi')
          refine ⟨insert i s, ⟨?_, ?_⟩, ?_⟩
          · rw [subAppend s i hslt, hs.1]
            exact tq
          · rw [Finset.card_insert_of_notMem notin, hs.2]
            change r v + 1 = _
            omega
          · intro d hd
            have dr : r (subprod d) = d.card := hd.1 ▸ hd.2.symm
            have dub (j) (hj : j ∈ d) : j ≤ i := ub j (hd.1 ▸ facLe d dr j hj)
            have id : i ∈ d := by
              by_contra hni
              exact avoid d i dr (hd.1 ▸ q.property) (fun j hj => lt_of_le_of_ne (dub j hj) (fun e => hni (e ▸ hj)))
                (hd.1 ▸ hi)
            have dlt (j) (hj : j ∈ d.erase i) : j < i :=
              lt_of_le_of_ne (dub j (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1
            have e := subAppend (d.erase i) i dlt
            rw [Finset.insert_erase id, hd.1] at e
            have deq : subprod (d.erase i) = w.val := by
              change _ = q.val * t i
              rw [e, mul_assoc, ht.mul_self, mul_one]
            have dcard : (d.erase i).card = r w.val := by
              change _ = r v
              rw [Finset.card_erase_of_mem id, hd.2, eq, hlen]
              omega
            have he := huniq (d.erase i) ⟨deq, dcard⟩
            calc d = insert i (d.erase i) := (Finset.insert_erase id).symm
                 _ = insert i s := congrArg (insert i) he
      exact fun q => build (r q.val) q rfl
    clear * - cs χ g r seq J t subprod subAppend facLe all_ref lenprod invBase reduced Ω h cls χ' cprod ginv
    let V := B →₀ ℝ
    let act := HXPRINTBR.sg cs
    let pos (i : J) := Ω.length - 1 - i.val
    have hlen : seq.length = Ω.length := by simp [seq, invBase]
    have bound (i : J) : pos i < Ω.length := by
      have hi := i.isLt
      change i.val < seq.length at hi
      dsimp [pos]
      omega
    let lab (i : J) := getElem Ω (pos i) (bound i)
    let pref (i : J) := cs.wordProd (Ω.take (pos i))
    let root (i : J) : V := act (pref i) (F26.simpleRoot (lab i))
    let coord (i : J) : V →ₗ[ℝ] ℝ := (Finsupp.lapply (lab i)).comp (act (pref i)⁻¹)
    have refEq (i : J) : t i = pref i * cs.simple (lab i) * (pref i)⁻¹ := by
      have hi : i.val < (cs.leftInvSeq Ω).reverse.length := by
        simpa [cs.length_leftInvSeq] using (hlen ▸ i.isLt : i.val < Ω.length)
      have he := List.getElem_reverse (l := cs.leftInvSeq Ω) hi
      have ht : t i = (cs.leftInvSeq Ω).reverse[i.val] := by
        have eq := congrArg (fun l : List W => l.reverse[i.val]?) invBase
        change base.reverse[i.val]? = (cs.leftInvSeq Ω).reverse[i.val]? at eq
        rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem hi] at eq
        exact Option.some.inj eq
      rw [ht, he]
      simpa only [cs.length_leftInvSeq, pos, pref, lab] using cs.getElem_leftInvSeq Ω (pos i) (bound i)
    have rootPos (i : J) (j : B) : 0 ≤ root i j :=
      ((F26.reduced_iff cs Ω).mp reduced (pos i) (bound i)).2 j
    have diag (i : J) : coord i (root i) = 1 := by
      change (HXPRINTBR.sg cs (pref i)⁻¹ (HXPRINTBR.sg cs (pref i) (F26.simpleRoot (lab i)))) (lab i) = _
      rw [HXPRINTBR.sg_inv_sg]
      exact F9.Glue.simpleRoot_apply_self _
    have cross (i j : J) (ij : i < j) : coord i (root j) ≤ 0 := by
      have lt : pos j < pos i := by
        have hj := j.isLt
        change j.val < seq.length at hj
        change i.val < j.val at ij
        dsimp [pos]
        omega
      let l := Ω.take (pos i)
      have hlong : l.length = pos i := by simp only [l, List.length_take, Nat.min_eq_left (bound i).le]
      have kl : pos j < l.length := hlong ▸ lt
      let tail := l.drop (pos j + 1)
      have drop : l.drop (pos j) = lab j :: tail := by
        rw [List.drop_eq_getElem_cons kl]
        simp only [l, List.getElem_take, lab, tail]
      have front : l.take (pos j) = Ω.take (pos j) := by simp [l, List.take_take, Nat.min_eq_left lt.le]
      have whole : l = Ω.take (pos j) ++ lab j :: tail := by
        rw [← front, ← drop, List.take_append_drop]
      have gr : pref i = pref j * cs.wordProd (lab j :: tail) := by
        change cs.wordProd l = _
        rw [whole, cs.wordProd_append]
      have red := (reduced.take (pos i)).drop (pos j)
      change cs.IsReduced (l.drop (pos j)) at red
      rw [drop] at red
      have tailred : cs.IsReduced tail := by simpa using red.drop 1
      let u := (pref i)⁻¹ * pref j
      have uh : u = (cs.wordProd (lab j :: tail))⁻¹ := by dsimp [u]; rw [gr]; group
      have lower : cs.length (u * cs.simple (lab j)) < cs.length u := by
        rw [uh]
        have e : (cs.wordProd (lab j :: tail))⁻¹ * cs.simple (lab j) = (cs.wordProd tail)⁻¹ := by
          rw [cs.wordProd_cons]; group
        rw [e, cs.length_inv, cs.length_inv, red.eq, tailred.eq, List.length_cons]
        omega
      have hn := F9.Glue.nonpos_of_length_gt cs u (lab j) lower (lab i)
      change (act (pref i)⁻¹ (act (pref j) (F26.simpleRoot (lab j)))) (lab i) ≤ 0
      rw [show act (pref i)⁻¹ (act (pref j) (F26.simpleRoot (lab j))) =
          act u (F26.simpleRoot (lab j)) from (HXPRINTBR.sg_mul cs _ _ _).symm]
      exact hn
    let mov := PRINTBR.movSp cs
    have dimMov (v : W) : Module.finrank ℝ (mov v) = r v := by
      have h1 := HXPRINTBR.fin_mov cs v
      have h2 := F48.RlApi.reflLength_add_finrank_ker cs v
      change Module.finrank ℝ (mov v) + Module.finrank ℝ (PRINTBR.fixSp cs v) = Fintype.card B at h1
      change r v + Module.finrank ℝ (PRINTBR.fixSp cs v) = Fintype.card B at h2
      omega
    have monotone {v w : W} (hle : PRINTBR.absOrd cs v w) : mov v ≤ mov w := by
      let z := v⁻¹ * w
      have le : mov w ≤ mov v ⊔ mov z := by
        have e : v * z = w := mul_inv_cancel_left _ _
        exact e ▸ HXPRINTBR.mov_mul cs v z
      have e : mov w = mov v ⊔ mov z := by
        apply Submodule.eq_of_le_of_finrank_le le
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq (mov v) (mov z)
        rw [dimMov v, dimMov z] at hsum
        change r v + r z = r w at hle
        rw [dimMov]
        omega
      rw [e]
      exact le_sup_left
    have rootMove (i : J) : mov (t i) = Submodule.span ℝ {root i} := by
      apply Submodule.eq_of_le_of_finrank_le (HXPRINTBR.root_mov cs ⟨pref i, lab i, rfl, refEq i⟩)
      have nz : root i ≠ 0 := fun e => by have h := diag i; rw [e, map_zero] at h; norm_num at h
      change Module.finrank ℝ (Submodule.span ℝ {root i}) ≤ Module.finrank ℝ (mov (t i))
      rw [finrank_span_singleton (K := ℝ) nz, dimMov]
      exact (F48.RlApi.reflLength_of_isReflection cs (all_ref i (List.mem_finRange i))).ge
    suffices walls : ∀ i : J, mov (g * t i) ≤ (coord i).ker by
      have cone (n : ℕ) (s : Finset J) (hsn : s.card = n) (red : r (subprod s) = s.card)
          (noncross : PRINTBR.absOrd cs (subprod s) g) (x : V) (hx : x ∈ mov (subprod s))
          (posX : ∀ j, 0 ≤ x j) (earlier : ∀ i ∈ s, coord i x ≤ 0) : x = 0 := by
        induction n generalizing x s with
        | zero =>
          have hs := Finset.card_eq_zero.mp hsn
          have he : subprod s = 1 := by simp [hs, subprod, select]
          rw [he] at hx
          change x ∈ PRINTBR.movSp cs 1 at hx
          rwa [HXPRINTBR.mov_one, Submodule.mem_bot] at hx
        | succ n ih =>
          have ne : s.Nonempty := Finset.card_pos.mp (by omega)
          let i := s.max' ne
          have hi : i ∈ s := Finset.max'_mem _ _
          let d := s.erase i
          have hlt (j) (hj : j ∈ d) : j < i := lt_of_le_of_ne
            (Finset.le_max' _ _ (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1
          have eq : subprod s = subprod d * t i := (Finset.insert_erase hi) ▸ subAppend d i hlt
          have dc : d.card = n := by simp [d, Finset.card_erase_of_mem hi, hsn]
          have ti : cs.IsReflection (t i) := all_ref _ (List.mem_finRange _)
          have dr : r (subprod d) = d.card := by
            have tri : r (subprod d * t i) ≤ r (subprod d) + r (t i) := F48.RlApi.reflLength_mul_le cs _ _
            have ht : r (t i) = 1 := F48.RlApi.reflLength_of_isReflection cs ti
            rw [← eq] at tri
            have bound := lenprod d
            omega
          have wn : PRINTBR.absOrd cs (subprod d) (subprod s) := by
            change r (subprod d) + r ((subprod d)⁻¹ * subprod s) = r (subprod s)
            rw [show (subprod d)⁻¹ * subprod s = t i by rw [eq, inv_mul_cancel_left], dr, red, dc, hsn]
            rw [show r (t i) = 1 from F48.RlApi.reflLength_of_isReflection cs ti]
          have vg : PRINTBR.absOrd cs (subprod d) (g * t i) := by
            have hc := (HXP2L3BAux.right_interval_translation cs (t i) (subprod d) g).mpr
              ⟨eq ▸ facLe s red i hi, eq ▸ noncross⟩
            simpa only [ti.inv] using hc.2
          have split : x ∈ mov (subprod d) ⊔ Submodule.span ℝ {root i} := by
            rw [← rootMove]
            exact HXPRINTBR.mov_mul cs _ _ (eq ▸ hx)
          obtain ⟨y, hy, z, hz, ee⟩ := Submodule.mem_sup.mp split
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
          have zero : coord i y = 0 := walls i (monotone vg hy)
          have ce : c ≤ 0 := by
            have l := earlier i hi
            rw [← ee, map_add, map_smul, zero, diag, smul_eq_mul, mul_one, zero_add] at l
            exact l
          have yp (j : B) : 0 ≤ y j := by
            have lx := posX j
            rw [← ee, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at lx
            exact le_trans lx (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg ce (rootPos i j)))
          have ye (j : J) (hj : j ∈ d) : coord j y ≤ 0 := by
            have e := earlier j (Finset.mem_of_mem_erase hj)
            rw [← ee, map_add, map_smul, smul_eq_mul] at e
            exact le_trans (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos ce (cross j i (hlt j hj)))) e
          have y0 := ih d dc dr (F48.RlApi.absLe_trans cs wn noncross) y hy yp ye
          ext j
          apply le_antisymm _ (posX j)
          rw [← ee, y0, zero_add, Finsupp.smul_apply, smul_eq_mul]
          exact mul_nonpos_of_nonpos_of_nonneg ce (rootPos i j)
      intro s i red hq hlt hle
      have hm : root i ∈ mov (subprod s) := by
        apply monotone hle
        rw [rootMove]
        exact Submodule.subset_span (Set.mem_singleton _)
      have zero := cone s.card s rfl red hq (root i) hm (rootPos i) (fun j hj => cross j i (hlt j hj))
      have he := diag i
      rw [zero, map_zero] at he
      norm_num at he
    let cycle := cls false ++ cls true
    have cd : cycle.Nodup := by
      apply List.nodup_append'.mpr
      refine ⟨F26.Glue.nodup_classList χ' _, F26.Glue.nodup_classList χ' _, ?_⟩
      intro i hi hi'
      have u := (F26.Glue.mem_classList χ' false i).mp hi
      have v := (F26.Glue.mem_classList χ' true i).mp hi'
      exact Bool.false_ne_true (u.symm.trans v)
    have cw : cs.wordProd cycle = g⁻¹ := by simp only [cycle, cs.wordProd_append, cprod, ginv]
    let wallWord (l : List B) := ∀ (j : ℕ) (hj : j < l.length), ∃ d : List B, l[j] ∉ d ∧
      (cs.wordProd (l.take j))⁻¹ * g * cs.wordProd (l.take j) * cs.simple l[j] = cs.wordProd d
    have oneCycle (l tail : List B) (he : cycle = l ++ tail) : wallWord l := by
      intro j hj
      let a := l.take j
      let b := l.drop (j + 1) ++ tail
      let e := l[j]
      have split : cycle = a ++ e :: b := by
        rw [he]
        change l ++ tail = l.take j ++ (l[j] :: (l.drop (j + 1) ++ tail))
        rw [← List.cons_append, ← List.append_assoc, List.getElem_cons_drop hj, List.take_append_drop]
      have nd : (a ++ e :: b).Nodup := split ▸ cd
      obtain ⟨_, hnd, dis⟩ := List.nodup_append'.mp nd
      have na : e ∉ a := fun ha => dis ha (List.mem_cons_self ..)
      have nb : e ∉ b := (List.nodup_cons.mp hnd).1
      refine ⟨(b ++ a).reverse, ?_, ?_⟩
      · change e ∉ (b ++ a).reverse
        simp [na, nb]
      · have replace : g = (cs.wordProd a * (cs.simple e * cs.wordProd b))⁻¹ := by
          rw [← cs.wordProd_cons, ← cs.wordProd_append, ← split, cw, inv_inv]
        change (cs.wordProd a)⁻¹ * g * cs.wordProd a * cs.simple e = _
        rw [replace, cs.wordProd_reverse, cs.wordProd_append b a]
        group
    have periodicWord (k : ℕ) : wallWord (F26.awList χ' false k) := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        match k with
        | 0 => intro j hj; simp [F26.awList] at hj
        | 1 =>
          have eq : F26.awList χ' false 1 = cls false := by simp [F26.awList, cls]
          rw [eq]
          exact oneCycle _ (cls true) rfl
        | k + 2 =>
          let rest := F26.awList χ' false k
          have eq : F26.awList χ' false (k + 2) = cycle ++ rest := by
            change cls false ++ (cls true ++ rest) = (cls false ++ cls true) ++ rest
            rw [List.append_assoc]
          rw [eq]
          intro j hj
          by_cases hlt : j < cycle.length
          · have h := oneCycle cycle [] (by simp) j hlt
            simpa only [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le] using h
          · have hle : cycle.length ≤ j := Nat.le_of_not_gt hlt
            have hr : j - cycle.length < rest.length := by rw [List.length_append] at hj; omega
            obtain ⟨d, hd, prod⟩ := ih k (by omega) _ hr
            have tk : (cycle ++ rest).take j = cycle ++ rest.take (j - cycle.length) := by
              rw [List.take_append, List.take_of_length_le hle]
            refine ⟨d, ?_, ?_⟩
            · simpa only [List.getElem_append_right hle] using hd
            · rw [tk, cs.wordProd_append, cw, List.getElem_append_right hle]
              rw [← prod]
              dsimp only [rest]
              group
    have fixed (j : B) (l : List B) (hj : j ∉ l) (x : V) : (act (cs.wordProd l) x) j = x j := by
      induction l with
      | nil => rw [cs.wordProd_nil]; exact congrArg (fun v : V => v j) (HXPRINTBR.sg_one cs x)
      | cons i l ih =>
        have hne : j ≠ i := fun e => hj (e ▸ List.mem_cons_self ..)
        have hn : j ∉ l := fun h => hj (List.mem_cons_of_mem _ h)
        rw [cs.wordProd_cons, show act (cs.simple i * cs.wordProd l) x = act (cs.simple i) (act (cs.wordProd l) x)
          from HXPRINTBR.sg_mul cs _ _ _]
        exact (F8.Inv.simple_apply_apply_of_ne cs i _ hne).trans (ih hn)
    intro i v hv
    obtain ⟨d, hd, hdprod⟩ := periodicWord h (pos i) (bound i)
    change lab i ∉ d at hd
    change (pref i)⁻¹ * g * pref i * cs.simple (lab i) = cs.wordProd d at hdprod
    obtain ⟨x, rfl⟩ := hv
    change coord i (act (g * t i) x - x) = 0
    rw [map_sub, sub_eq_zero]
    have rearrange : (pref i)⁻¹ * (g * t i) = cs.wordProd d * (pref i)⁻¹ := by rw [← hdprod, refEq]; group
    change (act (pref i)⁻¹ (act (g * t i) x)) (lab i) = (act (pref i)⁻¹ x) (lab i)
    have action (u v : W) (z : V) : act (u * v) z = act u (act v z) := HXPRINTBR.sg_mul cs u v z
    rw [← action, rearrange, action]
    exact fixed (lab i) d hd _
