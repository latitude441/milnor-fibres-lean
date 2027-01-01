/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step72.Rot
public import Library.ParkingComplex.Step72.Lev
public import Library.ParkingComplex.Step73.Main
public import Library.ParkingComplex.Step73.RootApi
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section

/-!
# A link between three roots of a cluster at a leaf of the Coxeter graph

HAND PROOF. Notation: `c` is the product of the two colour classes `t_b` (second colour) and `t_w`
(first colour), `R` the rotation of the almost positive roots, `x_a - c x_a = a`, and `Q` the
geometric form. Statement (`leaf_link`): let `e`, `f` be compatible roots of the levels `q + 4` and
`q`, and let `a` be a root of the cluster `C` of level `q + 3` with `Q(x_a, f) ≠ 0` and `Q(x_a, e) ≠
0`. Then `e ∈ C` or `c f ∈ C`. The hypothesis is that the rotation sends clusters to clusters.

(1) `leaf_forcing`: let `u`, `u'` have one colour and `v` the other colour, with `Q(α_v, α_u) ≠ 0`
and `Q(α_v, α_u') ≠ 0`, and let the coordinate at `u` of `t t' α_u'` be `0`, where `t` is the class
of `u` and `t'` the other class. Expand: the sum over the `i` of the other colour of `Q(α_i, α_u')
Q(α_i, α_u)` is `1/4` if `u = u'` and `0` if not. All terms are `≥ 0` and the term of `v` is
positive. So `u = u'` and `∑ Q(α_i, α_u)² = 1/4`. As `cos²(π/m) ≥ 1/4` for `m ≥ 3`, with equality
only for `m = 3`, the order of `s_u s_v` is `3`, and `u` commutes with all generators other than
`v`: `u` is a leaf.

(2) `mem_or_neg_mem_of_leaf`: let `i` commute with all generators other than `j`, and let `-α_j` be
in a cluster `C`. Then `α_i` or `-α_i` is in `C`. If all roots of `C` have the coordinate `0` at
`i`, then `-α_i` is compatible with all of them and is in `C`, as `C` is maximal. If some `β ∈ C`
has `β_i ≠ 0`, then `β_j = 0`, as `β` is compatible with `-α_j`. The support of a positive root is
connected, so `β = α_i`; else `β` is a negative simple root, so `β = -α_i`.

(3) `q = 0`: here `f = -α_i`, `a = R α_j` and `e = R² (-α_i')`, with `i`, `i'` of the first colour
and `j` of the second. A computation gives `Q(x_a, f) = Q(α_j, α_i)` and `Q(x_a, e) = -Q(α_j,
α_i')`. As `e` is compatible with `-α_i`, its coordinate at `i` is `0`. By (1) `i' = i` is a leaf at
`j`. Rotate `C` back two times: the result contains `-α_j`, because `R² (-α_j) = R α_j = a`. By (2)
it contains `α_i` or `-α_i`. As `R² α_i = R f = c f` and `R² (-α_i) = e`, the claim follows.

(4) `q = 1`: the same with the two colours exchanged. For `q ≥ 2` rotate everything back one time;
the levels decrease by `2`, and all hypotheses stay true. Induction gives the claim.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT93

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def ClusterRot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C C' : Finset (B →₀ ℝ), (∀ a ∈ C, a ∈ aPos cs) → (∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b) →
    (IsCluster χ C ↔ IsCluster χ C')

end Inputs

section Leaf

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical

local notation "BF" => CoxeterMatrix.geometricForm M

lemma form_neg_left (u v : B →₀ ℝ) : BF (-u) v = -BF u v := by
  simpa using congr_fun (congrArg DFunLike.coe ((CoxeterMatrix.geometricForm M).map_neg u)) v

lemma prod_coord [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) (j : B) :
    (CoxeterSystem.geometricRepresentation cs (χ.prod b) v) j =
      v j - if χ.colour j = b then 2 * BF (simpleRoot j) v else 0 := by
  rw [F44.Bridge.prod_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  congr 1
  have hs : ∀ i, (simpleRoot i : B →₀ ℝ) j = if i = j then 1 else 0 := fun i => Finsupp.single_apply
  simp only [Finsupp.smul_apply, smul_eq_mul, hs, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma prod_coord_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) (j : B) (hj : χ.colour j = b) :
    (CoxeterSystem.geometricRepresentation cs (χ.prod b) v) j =
      v j - 2 * BF (simpleRoot j) v := by
  rw [prod_coord, if_pos hj]

lemma prod_coord_ne [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) (j : B) (hj : χ.colour j ≠ b) :
    (CoxeterSystem.geometricRepresentation cs (χ.prod b) v) j = v j := by
  rw [prod_coord, if_neg hj, sub_zero]

lemma bool_dichotomy (b c : Bool) : c = b ∨ c = !b := by
  cases b <;> cases c <;> decide

lemma ne_of_colour_ne {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B} {c d : Bool}
    (hi : χ.colour i = c) (hj : χ.colour j = d) (hcd : c ≠ d) : i ≠ j := by
  intro h
  exact hcd (by rw [← hi, ← hj, h])

lemma simpleRoot_injective : Function.Injective (simpleRoot : B → B →₀ ℝ) :=
  Finsupp.single_left_injective (by norm_num : (1 : ℝ) ≠ 0)

lemma neg_simple_ne_simple (i j : B) : -simpleRoot i ≠ simpleRoot j := by
  intro h
  have h1 := DFunLike.congr_fun h i
  simp [simpleRoot, Finsupp.neg_apply, Finsupp.single_apply] at h1
  by_cases hij : j = i
  · simp [hij] at h1
    norm_num at h1
  · simp [hij] at h1

lemma simpleRoot_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ aPos cs := by
  rw [F44.Bridge.mem_aPos]
  refine Or.inl ⟨⟨1, i, F16.Glue.geometricRepresentation_one_apply cs (simpleRoot i)⟩, ?_⟩
  intro k
  rw [simpleRoot, Finsupp.single_apply]
  by_cases h : i = k
  · simp [h]
  · simp [h]

lemma neg_simpleRoot_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    -simpleRoot i ∈ aPos cs := by
  rw [F44.Bridge.mem_aPos]
  exact Or.inr ⟨i, rfl⟩

lemma rphi_white_pos [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = false) : Rphi χ (simpleRoot i) = -simpleRoot i := by
  unfold Rphi
  rw [if_pos ⟨i, hi, rfl⟩]

lemma rphi_black_neg [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = true) : Rphi χ (-simpleRoot i) = simpleRoot i := by
  unfold Rphi
  have h1 : ¬ ∃ k, χ.colour k = false ∧ -simpleRoot i = simpleRoot k := by
    rintro ⟨k, _, hk⟩
    exact neg_simple_ne_simple i k hk
  rw [if_neg h1, if_pos ⟨i, hi, rfl⟩]
  simp

lemma rphi_white_neg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = false) :
    Rphi χ (-simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (-simpleRoot i) := by
  unfold Rphi
  have h1 : ¬ ∃ k, χ.colour k = false ∧ -simpleRoot i = simpleRoot k := by
    rintro ⟨k, _, hk⟩
    exact neg_simple_ne_simple i k hk
  have h2 : ¬ ∃ k, χ.colour k = true ∧ -simpleRoot i = -simpleRoot k := by
    rintro ⟨k, hk, heq⟩
    have hik : i = k := simpleRoot_injective (neg_injective heq)
    rw [hik] at hi
    exact Bool.false_ne_true (hi.symm.trans hk)
  rw [if_neg h1, if_neg h2]

lemma rphi_black_pos [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = true) :
    Rphi χ (simpleRoot j) =
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (simpleRoot j) := by
  unfold Rphi
  have h1 : ¬ ∃ k, χ.colour k = false ∧ simpleRoot j = simpleRoot k := by
    rintro ⟨k, hk, heq⟩
    have : j = k := simpleRoot_injective heq
    rw [this] at hj
    exact Bool.false_ne_true (hk.symm.trans hj)
  have h2 : ¬ ∃ k, χ.colour k = true ∧ simpleRoot j = -simpleRoot k := by
    rintro ⟨k, _, hk⟩
    exact neg_simple_ne_simple k j hk.symm
  rw [if_neg h1, if_neg h2]

lemma sigma_white_neg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = false) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (-simpleRoot i) = simpleRoot i := by
  ext k
  rw [prod_coord cs χ false (-simpleRoot i) k]
  by_cases hk : χ.colour k = false
  · rw [if_pos hk]
    by_cases hki : k = i
    · subst hki
      have hB : BF (simpleRoot k) (-simpleRoot k) = -1 := by
        rw [(CoxeterMatrix.geometricForm M (simpleRoot k)).map_neg,
          F16.Glue.geometricForm_simpleRoot_self]
      rw [hB]
      simp [simpleRoot, Finsupp.neg_apply, Finsupp.single_apply]
      norm_num
    · have hB0 : BF (simpleRoot k) (simpleRoot i) = 0 :=
        F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hki (by rw [hk, hi])
      have hB : BF (simpleRoot k) (-simpleRoot i) = 0 := by
        rw [(CoxeterMatrix.geometricForm M (simpleRoot k)).map_neg, hB0]
        ring
      rw [hB]
      simp [simpleRoot, Finsupp.neg_apply, Finsupp.single_apply, hki]
  · have hki : k ≠ i := by
      intro h
      exact hk (by rw [h, hi])
    rw [if_neg hk]
    simp [simpleRoot, Finsupp.neg_apply, Finsupp.single_apply, Ne.symm hki]

lemma sigma_c_of_white_neg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = false) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (-simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i) := by
  rw [F16.Glue.geometricRepresentation_mul_apply, sigma_white_neg cs χ hi]

lemma rep_white_of_cox [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {x a : B →₀ ℝ}
    (h : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = x - a) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false) x =
      CoxeterSystem.geometricRepresentation cs (χ.prod true) (x - a) := by
  have hmul : χ.prod true * (χ.prod true * χ.prod false) = χ.prod false := by
    rw [← mul_assoc, F44.Bridge.prod_mul_self cs χ true, one_mul]
  apply_fun CoxeterSystem.geometricRepresentation cs (χ.prod true) at h
  rw [← F16.Glue.geometricRepresentation_mul_apply, hmul] at h
  exact h

lemma eq_of_lev_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ lev χ 0) : ∃ i, χ.colour i = false ∧ a = -simpleRoot i := by
  unfold lev at ha
  rw [if_pos (by decide : (0 : ℕ) % 2 = 0)] at ha
  rw [show (0 : ℕ) / 2 = 0 by decide, Function.iterate_zero, Set.image_id] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  exact ⟨i, hi, rfl⟩

lemma eq_of_lev_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ lev χ 1) : ∃ j, χ.colour j = true ∧ a = simpleRoot j := by
  unfold lev at ha
  rw [if_neg (by decide : ¬ (1 : ℕ) % 2 = 0)] at ha
  rw [show (1 : ℕ) / 2 = 0 by decide, Function.iterate_zero, Set.image_id] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  exact ⟨j, hj, rfl⟩

lemma lev_step [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (p : ℕ) :
    lev χ (p + 2) = Rphi χ '' lev χ p := by
  unfold lev
  have hmod : (p + 2) % 2 = p % 2 := by omega
  have hdiv : (p + 2) / 2 = p / 2 + 1 := by omega
  rw [hmod, hdiv]
  by_cases hp : p % 2 = 0
  · rw [if_pos hp, if_pos hp]
    ext a
    constructor
    · rintro ⟨x, hx, ha⟩
      rw [Function.iterate_succ_apply'] at ha
      exact ⟨(Rphi χ)^[p / 2] x, ⟨x, hx, rfl⟩, ha⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, ha⟩
      refine ⟨x, hx, ?_⟩
      rw [Function.iterate_succ_apply']
      exact ha
  · rw [if_neg hp, if_neg hp]
    ext a
    constructor
    · rintro ⟨x, hx, ha⟩
      rw [Function.iterate_succ_apply'] at ha
      exact ⟨(Rphi χ)^[p / 2] x, ⟨x, hx, rfl⟩, ha⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, ha⟩
      refine ⟨x, hx, ?_⟩
      rw [Function.iterate_succ_apply']
      exact ha

lemma exists_lev_pre [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ} {p : ℕ}
    (ha : a ∈ lev χ (p + 2)) : ∃ a0, a0 ∈ lev χ p ∧ Rphi χ a0 = a := by
  rw [lev_step] at ha
  obtain ⟨a0, ha0, hR⟩ := ha
  exact ⟨a0, ha0, hR⟩

lemma mem_aPos_of_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) {a : B →₀ ℝ} {p : ℕ} (hp : p ≤ χ.order + 1) (ha : a ∈ lev χ p) :
    a ∈ aPos cs :=
  Finset.mem_coe.mp ((F72.Rot.levelsL1_of cs hM χ).1 p hp ha)

lemma cosSq_of_bond (n : ℕ) (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    (1 : ℝ) / 4 ≤ (Real.cos (Real.pi / (n : ℝ))) ^ 2 ∧
      ((Real.cos (Real.pi / (n : ℝ))) ^ 2 = 1 / 4 ↔ n = 3) := by
  by_cases h3 : n = 3
  · subst h3
    rw [Nat.cast_ofNat, Real.cos_pi_div_three]
    norm_num
  · by_cases h0 : n = 0
    · subst h0
      rw [Nat.cast_zero, div_zero, Real.cos_zero]
      constructor
      · norm_num
      · constructor
        · intro h
          norm_num at h
        · intro h
          omega
    · have hn4 : 4 ≤ n := by omega
      have hlt : Real.pi / (n : ℝ) < Real.pi / 3 :=
        div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (by omega : 3 < n))
      have hcos : Real.cos (Real.pi / 3) < Real.cos (Real.pi / (n : ℝ)) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi
          (div_nonneg Real.pi_nonneg (Nat.cast_nonneg _))
          (div_le_self Real.pi_nonneg (by norm_num)) hlt
      rw [Real.cos_pi_div_three] at hcos
      have hposc : 0 < Real.cos (Real.pi / (n : ℝ)) := lt_trans (by norm_num) hcos
      have hsq : (1 / 2 : ℝ) ^ 2 < (Real.cos (Real.pi / (n : ℝ))) ^ 2 := by
        rw [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hposc]
        exact hcos
      have hgt : (1 : ℝ) / 4 < (Real.cos (Real.pi / (n : ℝ))) ^ 2 := by
        calc
          (1 : ℝ) / 4 = ((1 : ℝ) / 2) ^ 2 := by norm_num
          _ < (Real.cos (Real.pi / (n : ℝ))) ^ 2 := hsq
      constructor
      · exact hgt.le
      · constructor
        · intro h
          linarith
        · intro h
          omega

lemma cox_sub_of_spec [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (a : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) =
      xv χ a - a := by
  have hspec := F48.XApi.xv_spec cs χ a
  refine eq_sub_of_add_eq ?_
  rw [add_comm]
  exact (sub_eq_iff_eq_add.mp hspec).symm

lemma form_xv_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {j : B} (hj : χ.colour j = true) (l : B) :
    BF (xv χ (simpleRoot j)) (simpleRoot l) = if l = j then (1 : ℝ) / 2 else 0 := by
  have hsig := cox_sub_of_spec cs χ (simpleRoot j)
  have hwhite := rep_white_of_cox cs χ hsig
  have hEq := congr_fun (congrArg DFunLike.coe hwhite) l
  by_cases hl : χ.colour l = true
  · by_cases heq : l = j
    · have hjl : j = l := heq.symm
      subst hjl
      rw [prod_coord_ne cs χ false (xv χ (simpleRoot j)) j (by rw [hj]; decide),
        prod_coord_eq cs χ true (xv χ (simpleRoot j) - simpleRoot j) j hj] at hEq
      have hxj : (xv χ (simpleRoot j) - simpleRoot j) j = xv χ (simpleRoot j) j - 1 := by
        rw [Finsupp.sub_apply, simpleRoot, Finsupp.single_apply]
        simp
      have hBsub : BF (simpleRoot j) (xv χ (simpleRoot j) - simpleRoot j) =
          BF (simpleRoot j) (xv χ (simpleRoot j)) - 1 := by
        rw [(CoxeterMatrix.geometricForm M (simpleRoot j)).map_sub,
          F16.Glue.geometricForm_simpleRoot_self]
      rw [hxj, hBsub] at hEq
      have hB : BF (simpleRoot j) (xv χ (simpleRoot j)) = 1 / 2 := by linarith
      rw [F16.Glue.geometricForm_comm, hB, if_pos rfl]
    · have hlj : l ≠ j := heq
      rw [prod_coord_ne cs χ false (xv χ (simpleRoot j)) l (by rw [hl]; decide),
        prod_coord_eq cs χ true (xv χ (simpleRoot j) - simpleRoot j) l hl] at hEq
      have hxl : (xv χ (simpleRoot j) - simpleRoot j) l = xv χ (simpleRoot j) l := by
        rw [Finsupp.sub_apply, simpleRoot, Finsupp.single_apply, if_neg (Ne.symm hlj)]
        simp
      have horth : BF (simpleRoot l) (simpleRoot j) = 0 :=
        F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hlj (by rw [hl, hj])
      have hBsub : BF (simpleRoot l) (xv χ (simpleRoot j) - simpleRoot j) =
          BF (simpleRoot l) (xv χ (simpleRoot j)) := by
        rw [(CoxeterMatrix.geometricForm M (simpleRoot l)).map_sub, horth]
        ring
      rw [hxl, hBsub] at hEq
      have hB : BF (simpleRoot l) (xv χ (simpleRoot j)) = 0 := by linarith
      rw [F16.Glue.geometricForm_comm, hB, if_neg hlj]
  · have hlfalse : χ.colour l = false := Bool.eq_false_of_ne_true hl
    have hlj : l ≠ j := ne_of_colour_ne χ hlfalse hj (by decide)
    rw [prod_coord_eq cs χ false (xv χ (simpleRoot j)) l hlfalse,
      prod_coord_ne cs χ true (xv χ (simpleRoot j) - simpleRoot j) l (by rw [hlfalse]; decide)] at hEq
    have hxl : (xv χ (simpleRoot j) - simpleRoot j) l = xv χ (simpleRoot j) l := by
      rw [Finsupp.sub_apply, simpleRoot, Finsupp.single_apply, if_neg (Ne.symm hlj)]
      simp
    rw [hxl] at hEq
    have hB : BF (simpleRoot l) (xv χ (simpleRoot j)) = 0 := by linarith
    rw [F16.Glue.geometricForm_comm, hB, if_neg hlj]

lemma form_xv_white_on_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {i m : B} (hi : χ.colour i = false) (hm : χ.colour m = true) :
    BF (xv χ (simpleRoot i)) (simpleRoot m) = BF (simpleRoot m) (simpleRoot i) := by
  have hsig := cox_sub_of_spec cs χ (simpleRoot i)
  have hwhite := rep_white_of_cox cs χ hsig
  have him : i ≠ m := ne_of_colour_ne χ hi hm (by decide)
  have hEq := congr_fun (congrArg DFunLike.coe hwhite) m
  rw [prod_coord_ne cs χ false (xv χ (simpleRoot i)) m (by rw [hm]; decide),
    prod_coord_eq cs χ true (xv χ (simpleRoot i) - simpleRoot i) m hm] at hEq
  have hxm : (xv χ (simpleRoot i) - simpleRoot i) m = xv χ (simpleRoot i) m := by
    rw [Finsupp.sub_apply, simpleRoot, Finsupp.single_apply, if_neg him]
    simp
  have hBsub : BF (simpleRoot m) (xv χ (simpleRoot i) - simpleRoot i) =
      BF (simpleRoot m) (xv χ (simpleRoot i)) - BF (simpleRoot m) (simpleRoot i) := by
    rw [(CoxeterMatrix.geometricForm M (simpleRoot m)).map_sub]
  rw [hxm, hBsub] at hEq
  have hB : BF (simpleRoot m) (xv χ (simpleRoot i)) = BF (simpleRoot m) (simpleRoot i) := by
    linarith
  rw [F16.Glue.geometricForm_comm]
  exact hB

lemma form_xv_black_sigma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {j i : B} (hj : χ.colour j = true) (hi : χ.colour i = false) :
    BF (xv χ (simpleRoot j))
        (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i)) =
      -BF (simpleRoot j) (simpleRoot i) := by
  let s := Finset.univ.filter (fun l => χ.colour l = true)
  have hv := F44.Bridge.prod_apply cs χ true (simpleRoot i)
  have hB : BF (xv χ (simpleRoot j))
        (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i)) =
      BF (xv χ (simpleRoot j)) (simpleRoot i) -
        ∑ l ∈ s, (2 * BF (simpleRoot l) (simpleRoot i)) *
          BF (xv χ (simpleRoot j)) (simpleRoot l) := by
    rw [hv]
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, s]
  have h0 : BF (xv χ (simpleRoot j)) (simpleRoot i) = 0 := by
    rw [form_xv_black cs χ hj i, if_neg (ne_of_colour_ne χ hi hj (by decide))]
  have hjmem : j ∈ s := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hj⟩
  have hsum : ∑ l ∈ s, (2 * BF (simpleRoot l) (simpleRoot i)) *
        BF (xv χ (simpleRoot j)) (simpleRoot l) =
      BF (simpleRoot j) (simpleRoot i) := by
    rw [Finset.sum_eq_single_of_mem j hjmem]
    · rw [form_xv_black cs χ hj j, if_pos rfl]
      ring
    · intro l hl hlj
      rw [form_xv_black cs χ hj l, if_neg hlj]
      ring
  rw [hB, h0, hsum]
  ring

lemma isCluster_preimage [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hROT : ClusterRot cs χ) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) :
    IsCluster χ ((aPos cs).filter (fun g => Rphi χ g ∈ C)) := by
  let C0 := (aPos cs).filter (fun g => Rphi χ g ∈ C)
  have hsub : ∀ a ∈ C0, a ∈ aPos cs := fun a ha => (Finset.mem_filter.mp ha).1
  have hiff : ∀ b, b ∈ C ↔ ∃ a ∈ C0, Rphi χ a = b := by
    intro b
    constructor
    · intro hb
      have hbA : b ∈ aPos cs := ((F44.Bridge.mem_gammaC_iff χ C).mp hC.1).1 hb
      have himg := (F44.Bridge.rphi_bijOn cs χ).surjOn (Finset.mem_coe.mpr hbA)
      rw [Set.mem_image] at himg
      obtain ⟨a, ha, hR⟩ := himg
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp ha, hR ▸ hb⟩, hR⟩
    · rintro ⟨a, ha, rfl⟩
      exact (Finset.mem_filter.mp ha).2
  exact (hROT C0 C hsub hiff).mpr hC

theorem mem_or_neg_mem_of_leaf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {i j : B} (hij : i ≠ j)
    (hleaf : ∀ k : B, k ≠ i → k ≠ j → M i k = 2) (hjC : -simpleRoot j ∈ C) :
    simpleRoot i ∈ C ∨ -simpleRoot i ∈ C := by
  classical
  by_contra h
  have hni : simpleRoot i ∉ C := fun hiC => h (Or.inl hiC)
  have hnn : -simpleRoot i ∉ C := fun hiC => h (Or.inr hiC)
  have hmem := (F44.Bridge.mem_gammaC_iff χ C).mp hC.1
  have hsub : ↑C ⊆ (aPos cs : Set (B →₀ ℝ)) := by
    intro x hx
    exact Finset.mem_coe.mpr (hmem.1 hx)
  have hpair := hmem.2
  by_cases hzero : ∀ β ∈ C, β i = 0
  · have hiA : -simpleRoot i ∈ aPos cs := neg_simpleRoot_mem_aPos cs i
    have hins : insert (-simpleRoot i) C ∈ gammaC χ := by
      rw [F44.Bridge.mem_gammaC_iff]
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hiA
        · exact hmem.1 hx
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha
        · rcases Finset.mem_insert.mp hb with rfl | hb
          · exact absurd rfl hab
          · exact (F72.Rot.compat_neg_simpleRoot cs χ i (hmem.1 hb)).mpr (hzero b hb)
        · rcases Finset.mem_insert.mp hb with rfl | hb
          · have hcomp := (F72.Rot.compat_neg_simpleRoot cs χ i (hmem.1 ha)).mpr (hzero a ha)
            exact ((F49.compat_c1 cs χ).1 (-simpleRoot i) hiA a (hmem.1 ha)).mp hcomp
          · exact hpair a ha b hb hab
    have heq := hC.2 (insert (-simpleRoot i) C) hins (Finset.subset_insert _ _)
    exact hnn (heq ▸ Finset.mem_insert_self _ _)
  · have hex : ∃ β, β ∈ C ∧ β i ≠ 0 := by
      by_contra hn
      apply hzero
      intro β hβ
      by_contra hnz
      exact hn ⟨β, hβ, hnz⟩
    obtain ⟨β, hβC, hβi⟩ := hex
    have hβA : β ∈ aPos cs := hmem.1 hβC
    have hβne : β ≠ -simpleRoot j := by
      intro hβj
      apply hβi
      rw [hβj, Finsupp.neg_apply, simpleRoot, Finsupp.single_apply, if_neg (Ne.symm hij)]
      simp
    have hcomp := hpair (-simpleRoot j) hjC β hβC (Ne.symm hβne)
    have hβj : β j = 0 := (F72.Rot.compat_neg_simpleRoot cs χ j hβA).mp hcomp
    rcases (F44.Bridge.mem_aPos cs β).mp hβA with hpos | ⟨k, rfl⟩
    · have honly : ∀ t, t ≠ i → β t = 0 := by
        intro t ht
        by_contra htnz
        have hconn := F73.root_support_connected cs β hpos.1
        obtain ⟨p⟩ := hconn.preconnected ⟨i, hβi⟩ ⟨t, htnz⟩
        have hstart : (⟨i, hβi⟩ : {x // β x ≠ 0}) ≠ ⟨t, htnz⟩ := by
          intro h
          exact ht (congrArg Subtype.val h).symm
        have hnnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hstart
        rw [SimpleGraph.Walk.not_nil_iff] at hnnil
        obtain ⟨u, hu, -, -⟩ := hnnil
        have hadj : (coxeterGraph M).Adj i u.1 := by
          simpa [SimpleGraph.induce_adj] using hu
        rw [coxeterGraph, SimpleGraph.fromRel_adj] at hadj
        obtain ⟨hui, hMor⟩ := hadj
        have hMne : M i u.1 ≠ 2 := by
          rcases hMor with hM | hM
          · exact hM
          · rwa [← M.symmetric i u.1] at hM
        have huj : u.1 ≠ j := by
          intro h
          have hnz : β j ≠ 0 := by simpa [h] using u.2
          exact hnz hβj
        exact hMne (hleaf u.1 (Ne.symm hui) huj)
      exact hni ((F73.RootApi.eq_simpleRoot_of_support cs hpos i honly) ▸ hβC)
    · have hk : k = i := by
        by_contra hki
        apply hβi
        simp [simpleRoot, Finsupp.neg_apply, Finsupp.single_apply, hki]
      subst hk
      exact hnn hβC

theorem leaf_forcing [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) {u u' v : B}
    (hu : χ.colour u = b) (hu' : χ.colour u' = b) (hv : χ.colour v = !b)
    (hvu : CoxeterMatrix.geometricForm M (simpleRoot v) (simpleRoot u) ≠ 0)
    (hvu' : CoxeterMatrix.geometricForm M (simpleRoot v) (simpleRoot u') ≠ 0)
    (h0 : CoxeterSystem.geometricRepresentation cs (χ.prod b)
      (CoxeterSystem.geometricRepresentation cs (χ.prod (!b)) (simpleRoot u')) u = 0) :
    u' = u ∧ M u v = 3 ∧ ∀ k : B, k ≠ u → k ≠ v → M u k = 2 := by
  classical
  let s : Finset B := Finset.univ.filter (fun i => χ.colour i = !b)
  let δ : ℝ := if u' = u then 1 else 0
  let v1 := CoxeterSystem.geometricRepresentation cs (χ.prod (!b)) (simpleRoot u')
  have hbne : b ≠ !b := by cases b <;> decide
  have huu'ne_col : χ.colour u ≠ !b := by
    intro h
    exact hbne (hu.symm.trans h)
  have hcu : (CoxeterSystem.geometricRepresentation cs (χ.prod b) v1) u =
      v1 u - 2 * BF (simpleRoot u) v1 :=
    prod_coord_eq cs χ b v1 u hu
  have hv1u : v1 u = δ := by
    rw [prod_coord_ne cs χ (!b) (simpleRoot u') u huu'ne_col]
    simp [simpleRoot, Finsupp.single_apply, δ]
  have hHalf : BF (simpleRoot u) v1 = δ / 2 := by
    have h0' := h0
    rw [hcu, hv1u] at h0'
    linarith
  have hv1eq : v1 = simpleRoot u' -
      ∑ i ∈ s, (2 * BF (simpleRoot i) (simpleRoot u')) • simpleRoot i := by
    simpa [v1, s] using F44.Bridge.prod_apply cs χ (!b) (simpleRoot u')
  have hBexp : BF (simpleRoot u) v1 =
      BF (simpleRoot u) (simpleRoot u') -
        ∑ i ∈ s, (2 * BF (simpleRoot i) (simpleRoot u')) * BF (simpleRoot u) (simpleRoot i) := by
    rw [hv1eq]
    simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  have hfac : ∑ i ∈ s, (2 * BF (simpleRoot i) (simpleRoot u')) * BF (simpleRoot u) (simpleRoot i) =
      2 * ∑ i ∈ s, BF (simpleRoot i) (simpleRoot u') * BF (simpleRoot i) (simpleRoot u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [F16.Glue.geometricForm_comm (simpleRoot u) (simpleRoot i)]
    ring
  have hδform : BF (simpleRoot u) (simpleRoot u') = δ := by
    by_cases h : u' = u
    · subst h
      simp [δ, F16.Glue.geometricForm_simpleRoot_self]
    · rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm h) (by rw [hu, hu'])]
      simp [δ, h]
  have hsum : ∑ i ∈ s, BF (simpleRoot i) (simpleRoot u') * BF (simpleRoot i) (simpleRoot u) =
      δ / 4 := by
    have := hBexp
    rw [hfac, hδform, hHalf] at this
    linarith
  have hnn : ∀ i ∈ s, 0 ≤ BF (simpleRoot i) (simpleRoot u') * BF (simpleRoot i) (simpleRoot u) := by
    intro i hi
    have hc : χ.colour i = !b := (Finset.mem_filter.mp hi).2
    have hiu : i ≠ u := ne_of_colour_ne χ hc hu (by cases b <;> decide)
    have hiu' : i ≠ u' := ne_of_colour_ne χ hc hu' (by cases b <;> decide)
    exact mul_nonneg_of_nonpos_of_nonpos
      (F73.RootApi.form_simpleRoot_nonpos i u' hiu')
      (F73.RootApi.form_simpleRoot_nonpos i u hiu)
  have hvs : v ∈ s := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hv⟩
  have hvu_ne : v ≠ u := ne_of_colour_ne χ hv hu (by cases b <;> decide)
  have hvu'_ne : v ≠ u' := ne_of_colour_ne χ hv hu' (by cases b <;> decide)
  have hposv : 0 < BF (simpleRoot v) (simpleRoot u') * BF (simpleRoot v) (simpleRoot u) := by
    have h1 : BF (simpleRoot v) (simpleRoot u) < 0 :=
      lt_of_le_of_ne (F73.RootApi.form_simpleRoot_nonpos v u hvu_ne) hvu
    have h2 : BF (simpleRoot v) (simpleRoot u') < 0 :=
      lt_of_le_of_ne (F73.RootApi.form_simpleRoot_nonpos v u' hvu'_ne) hvu'
    exact mul_pos_of_neg_of_neg h2 h1
  have hsplit := Finset.add_sum_erase s
    (fun i => BF (simpleRoot i) (simpleRoot u') * BF (simpleRoot i) (simpleRoot u)) hvs
  have herase : 0 ≤ ∑ i ∈ s.erase v,
      BF (simpleRoot i) (simpleRoot u') * BF (simpleRoot i) (simpleRoot u) :=
    Finset.sum_nonneg fun i hi => hnn i (Finset.mem_of_mem_erase hi)
  have hsumpos : 0 < ∑ i ∈ s,
      BF (simpleRoot i) (simpleRoot u') * BF (simpleRoot i) (simpleRoot u) := by
    rw [← hsplit]
    linarith
  have hδpos : 0 < δ / 4 := by linarith [hsum, hsumpos]
  have huu : u' = u := by
    by_contra h
    have : δ = 0 := by simp [δ, h]
    rw [this] at hδpos
    norm_num at hδpos
  have huu' : u = u' := huu.symm
  subst huu'
  have hδ1 : δ = 1 := by simp [δ]
  have hsum1 : ∑ i ∈ s, (BF (simpleRoot i) (simpleRoot u)) ^ 2 = 1 / 4 := by
    rw [hδ1] at hsum
    simpa [sq] using hsum
  have huv : u ≠ v := Ne.symm hvu_ne
  have hMne2 : M u v ≠ 2 := by
    intro h
    have hz := (F73.RootApi.form_simpleRoot_eq_zero_iff u v huv).2 h
    exact hvu (by rw [F16.Glue.geometricForm_comm]; exact hz)
  have hbond := cosSq_of_bond (M u v) (M.off_diagonal u v huv) hMne2
  have hsq : (BF (simpleRoot v) (simpleRoot u)) ^ 2 =
      (Real.cos (Real.pi / (M u v : ℝ))) ^ 2 := by
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, neg_sq, M.symmetric v u]
  have hsplit2 := Finset.add_sum_erase s (fun i => (BF (simpleRoot i) (simpleRoot u)) ^ 2) hvs
  have hnn2 : 0 ≤ ∑ i ∈ s.erase v, (BF (simpleRoot i) (simpleRoot u)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvle : (BF (simpleRoot v) (simpleRoot u)) ^ 2 ≤ 1 / 4 := by
    linarith [hsplit2, hsum1, hnn2]
  have hvge : 1 / 4 ≤ (BF (simpleRoot v) (simpleRoot u)) ^ 2 := by
    rw [hsq]
    exact hbond.1
  have hveq : (BF (simpleRoot v) (simpleRoot u)) ^ 2 = 1 / 4 := le_antisymm hvle hvge
  have hM3 : M u v = 3 := hbond.2.mp (by rw [← hsq]; exact hveq)
  have her0 : ∑ i ∈ s.erase v, (BF (simpleRoot i) (simpleRoot u)) ^ 2 = 0 := by
    linarith [hsplit2, hveq, hsum1]
  have hall0 : ∀ i ∈ s.erase v, (BF (simpleRoot i) (simpleRoot u)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp her0
  refine ⟨rfl, hM3, ?_⟩
  intro k hku hkv
  rcases bool_dichotomy b (χ.colour k) with hck | hck
  · have h2 := F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hku (hck.trans hu.symm)
    rw [M.symmetric u k]
    exact h2
  · have hks : k ∈ s := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hck⟩
    have hzsq := hall0 k (Finset.mem_erase.mpr ⟨hkv, hks⟩)
    have hz : BF (simpleRoot k) (simpleRoot u) = 0 := by
      rw [sq] at hzsq
      exact mul_self_eq_zero.mp hzsq
    have hMk : M k u = 2 :=
      (F73.RootApi.form_simpleRoot_eq_zero_iff k u hku).1 hz
    rw [M.symmetric u k]
    exact hMk

lemma leaf_link_at_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hROT : ClusterRot cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    {e f a : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs) (hef : Compat χ e f)
    (hqh : 4 ≤ χ.order + 1) (hep : e ∈ lev χ 4) (hfq : f ∈ lev χ 0) (haC : a ∈ C)
    (haq : a ∈ lev χ 3)
    (hne : BF (xv χ a) f * BF (xv χ a) e ≠ 0) :
    e ∈ C ∨ CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∈ C := by
  classical
  obtain ⟨i, hi, hfi⟩ := eq_of_lev_zero χ hfq
  have ha3 : a ∈ lev χ (1 + 2) := haq
  obtain ⟨a1, ha1, ha1R⟩ := exists_lev_pre χ ha3
  obtain ⟨j, hj, ha1eq⟩ := eq_of_lev_one χ ha1
  have ha_eq : a = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      (simpleRoot j) := by
    rw [← ha1R, ha1eq, rphi_black_pos cs χ hj]
  have he4 : e ∈ lev χ (2 + 2) := hep
  obtain ⟨e2, he2, he2R⟩ := exists_lev_pre χ he4
  have he2' : e2 ∈ lev χ (0 + 2) := he2
  obtain ⟨e0, he0, he0R⟩ := exists_lev_pre χ he2'
  obtain ⟨i', hi', he0eq⟩ := eq_of_lev_zero χ he0
  have he2eq : e2 = CoxeterSystem.geometricRepresentation cs (χ.prod true)
      (simpleRoot i') := by
    rw [← he0R, he0eq, rphi_white_neg cs χ hi', sigma_c_of_white_neg cs χ hi']
  have horder : 3 ≤ χ.order := by omega
  have he_eq : e = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) e2 := by
    rw [← he2R]
    exact F72.Lev.Rphi_eq_cox_of_lev cs hM χ he2 (by decide) horder
  have hxa : xv χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      (xv χ (simpleRoot j)) := by
    rw [ha_eq, F48.XApi.xv_cox]
  have hBf : BF (xv χ a) f = BF (simpleRoot j) (simpleRoot i) := by
    have h1 : BF (xv χ a) f =
        BF f (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
          (xv χ (simpleRoot j))) := by
      rw [hxa, F16.Glue.geometricForm_comm]
    have h2 := F48.XApi.geometricForm_cox_xv cs χ f (simpleRoot j)
    have h3 : BF (xv χ f) (simpleRoot j) = -BF (xv χ (simpleRoot i)) (simpleRoot j) := by
      rw [hfi, F48.XApi.xv_neg, form_neg_left]
    have h4 := form_xv_white_on_black cs χ hi hj
    rw [h1, h2, h3, h4]
    ring
  have hBe : BF (xv χ a) e = -BF (simpleRoot j) (simpleRoot i') := by
    rw [hxa, he_eq, he2eq, F16.Glue.geometricForm_geometricRepresentation]
    exact form_xv_black_sigma cs χ hj hi'
  have hfne : BF (simpleRoot j) (simpleRoot i) ≠ 0 := by
    intro h
    apply hne
    rw [hBf, h]
    simp
  have hene : BF (simpleRoot j) (simpleRoot i') ≠ 0 := by
    intro h
    apply hne
    rw [hBe, h]
    simp
  have hei : e i = 0 := by
    have hsym := ((F49.compat_c1 cs χ).1 e he f hf).mp hef
    rw [hfi] at hsym
    exact (F72.Rot.compat_neg_simpleRoot cs χ i he).mp hsym
  have h0 : (CoxeterSystem.geometricRepresentation cs (χ.prod false)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i'))) i = 0 := by
    have he_exp : e = CoxeterSystem.geometricRepresentation cs (χ.prod true)
        (CoxeterSystem.geometricRepresentation cs (χ.prod false)
          (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i'))) := by
      rw [he_eq, he2eq, F16.Glue.geometricRepresentation_mul_apply]
    rw [he_exp, prod_coord_ne cs χ true _ i (by rw [hi]; decide)] at hei
    exact hei
  have hforce := leaf_forcing cs χ false hi hi' (by simpa [Bool.not_false] using hj) hfne hene h0
  have hi'eq : i' = i := hforce.1
  have hleaf : ∀ k : B, k ≠ i → k ≠ j → M i k = 2 := hforce.2.2
  have hij : i ≠ j := ne_of_colour_ne χ hi hj (by decide)
  let C0 := (aPos cs).filter (fun g => Rphi χ g ∈ C)
  let C1 := (aPos cs).filter (fun g => Rphi χ g ∈ C0)
  have hC0 : IsCluster χ C0 := isCluster_preimage cs χ hROT hC
  have hC1 : IsCluster χ C1 := isCluster_preimage cs χ hROT hC0
  have ha_posj : simpleRoot j ∈ aPos cs := simpleRoot_mem_aPos cs j
  have hnegj : -simpleRoot j ∈ aPos cs := neg_simpleRoot_mem_aPos cs j
  have hαC0 : simpleRoot j ∈ C0 := by
    refine Finset.mem_filter.mpr ⟨ha_posj, ?_⟩
    rw [rphi_black_pos cs χ hj, ← ha_eq]
    exact haC
  have hnjC1 : -simpleRoot j ∈ C1 := by
    refine Finset.mem_filter.mpr ⟨hnegj, ?_⟩
    rw [rphi_black_neg χ hj]
    exact hαC0
  rcases mem_or_neg_mem_of_leaf cs χ C1 hC1 hij hleaf hnjC1 with hα | hnα
  · right
    have hfC0 : f ∈ C0 := by
      have h := (Finset.mem_filter.mp hα).2
      rw [rphi_white_pos χ hi, ← hfi] at h
      exact h
    have hmem := (Finset.mem_filter.mp hfC0).2
    rw [hfi, rphi_white_neg cs χ hi] at hmem
    simpa [hfi] using hmem
  · left
    have he1C0 : e2 ∈ C0 := by
      have h := (Finset.mem_filter.mp hnα).2
      rw [rphi_white_neg cs χ hi, sigma_c_of_white_neg cs χ hi, ← hi'eq, ← he2eq] at h
      exact h
    rw [← he2R]
    exact (Finset.mem_filter.mp he1C0).2

lemma leaf_link_at_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hROT : ClusterRot cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    {e f a : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs) (hef : Compat χ e f)
    (hqh : 5 ≤ χ.order + 1) (hep : e ∈ lev χ 5) (hfq : f ∈ lev χ 1) (haC : a ∈ C)
    (haq : a ∈ lev χ 4)
    (hne : BF (xv χ a) f * BF (xv χ a) e ≠ 0) :
    e ∈ C ∨ CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∈ C := by
  classical
  obtain ⟨j0, hj0, hfj⟩ := eq_of_lev_one χ hfq
  have ha4 : a ∈ lev χ (2 + 2) := haq
  obtain ⟨a2, ha2, ha2R⟩ := exists_lev_pre χ ha4
  have ha2' : a2 ∈ lev χ (0 + 2) := ha2
  obtain ⟨a0, ha0, ha0R⟩ := exists_lev_pre χ ha2'
  obtain ⟨i, hi, ha0eq⟩ := eq_of_lev_zero χ ha0
  have ha2eq : a2 = CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i) := by
    rw [← ha0R, ha0eq, rphi_white_neg cs χ hi, sigma_c_of_white_neg cs χ hi]
  have horder : 4 ≤ χ.order := by omega
  have ha_eq : a = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a2 := by
    rw [← ha2R]
    exact F72.Lev.Rphi_eq_cox_of_lev cs hM χ ha2 (by decide) (by omega)
  have he5 : e ∈ lev χ (3 + 2) := hep
  obtain ⟨e3, he3, he3R⟩ := exists_lev_pre χ he5
  have he3' : e3 ∈ lev χ (1 + 2) := he3
  obtain ⟨e1, he1, he1R⟩ := exists_lev_pre χ he3'
  obtain ⟨j', hj', he1eq⟩ := eq_of_lev_one χ he1
  have he3eq : e3 = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      (simpleRoot j') := by
    rw [← he1R, he1eq, rphi_black_pos cs χ hj']
  have he_eq : e = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) e3 := by
    rw [← he3R]
    exact F72.Lev.Rphi_eq_cox_of_lev cs hM χ he3 (by decide) (by omega)
  have hxa : xv χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      (xv χ a2) := by
    rw [ha_eq, F48.XApi.xv_cox]
  have hBf : BF (xv χ a) f = BF (simpleRoot j0) (simpleRoot i) := by
    have h1 : BF (xv χ a) f = BF f
        (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a2)) := by
      rw [hxa, F16.Glue.geometricForm_comm]
    have h2 := F48.XApi.geometricForm_cox_xv cs χ f a2
    rw [h1, h2, hfj, ha2eq]
    have h3 := form_xv_black_sigma cs χ hj0 hi
    rw [h3]
    ring
  have hBe : BF (xv χ a) e = -BF (simpleRoot j') (simpleRoot i) := by
    have hinv : BF (xv χ a) e = BF (xv χ a2) e3 := by
      rw [hxa, he_eq, F16.Glue.geometricForm_geometricRepresentation]
    rw [hinv, he3eq]
    have hxa2 : xv χ a2 = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (xv χ (-simpleRoot i)) := by
      rw [ha2eq, ← sigma_c_of_white_neg cs χ hi, F48.XApi.xv_cox]
    rw [hxa2, F48.XApi.xv_neg, F16.Glue.geometricForm_geometricRepresentation, form_neg_left,
      form_xv_white_on_black cs χ hi hj']
  have hfne : BF (simpleRoot j0) (simpleRoot i) ≠ 0 := by
    intro h
    apply hne
    rw [hBf, h]
    simp
  have hene : BF (simpleRoot j') (simpleRoot i) ≠ 0 := by
    intro h
    apply hne
    rw [hBe, h]
    simp
  have he3pos : e3 ∈ aPos cs := mem_aPos_of_lev cs hM χ (by omega) he3
  have hnegj : -simpleRoot j0 ∈ aPos cs := neg_simpleRoot_mem_aPos cs j0
  have hcomp : Compat χ e3 (-simpleRoot j0) := by
    have hrot := (F72.Rot.compat_rot cs hM χ e3 he3pos).2 (-simpleRoot j0) hnegj
    have hiff := hrot.1
    rw [he3R, rphi_black_neg χ hj0] at hiff
    rw [hfj] at hef
    exact hiff.mpr hef
  have he3j : e3 j0 = 0 := by
    have hsym := ((F49.compat_c1 cs χ).1 e3 he3pos (-simpleRoot j0) hnegj).mp hcomp
    exact (F72.Rot.compat_neg_simpleRoot cs χ j0 he3pos).mp hsym
  have h0 : (CoxeterSystem.geometricRepresentation cs (χ.prod true)
      (CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot j'))) j0 = 0 := by
    rw [he3eq, F16.Glue.geometricRepresentation_mul_apply] at he3j
    exact he3j
  have hforce := leaf_forcing cs χ true hj0 hj' (by simpa [Bool.not_true] using hi)
    (by rw [F16.Glue.geometricForm_comm]; exact hfne)
    (by rw [F16.Glue.geometricForm_comm]; exact hene) h0
  have hj'eq : j' = j0 := hforce.1
  have hleaf : ∀ k : B, k ≠ j0 → k ≠ i → M j0 k = 2 := hforce.2.2
  have hji : j0 ≠ i := ne_of_colour_ne χ hj0 hi (by decide)
  let C0 := (aPos cs).filter (fun g => Rphi χ g ∈ C)
  let C1 := (aPos cs).filter (fun g => Rphi χ g ∈ C0)
  have hC0 : IsCluster χ C0 := isCluster_preimage cs χ hROT hC
  have hC1 : IsCluster χ C1 := isCluster_preimage cs χ hROT hC0
  have hiA : -simpleRoot i ∈ aPos cs := neg_simpleRoot_mem_aPos cs i
  have ha2A : a2 ∈ aPos cs := mem_aPos_of_lev cs hM χ (by omega) ha2
  have hniC1 : -simpleRoot i ∈ C1 := by
    have ha2C0 : a2 ∈ C0 := Finset.mem_filter.mpr ⟨ha2A, by rw [ha2R]; exact haC⟩
    refine Finset.mem_filter.mpr ⟨hiA, ?_⟩
    rw [← ha0eq, ha0R]
    exact ha2C0
  rcases mem_or_neg_mem_of_leaf cs χ C1 hC1 hji hleaf hniC1 with hα | hnα
  · left
    have he3C0 : e3 ∈ C0 := by
      have h := (Finset.mem_filter.mp hα).2
      have hR : Rphi χ (simpleRoot j0) = e3 := by
        rw [rphi_black_pos cs χ hj0]
        rw [hj'eq] at he3eq
        exact he3eq.symm
      exact hR ▸ h
    rw [← he3R]
    exact (Finset.mem_filter.mp he3C0).2
  · right
    have hfC0 : f ∈ C0 := by
      have h := (Finset.mem_filter.mp hnα).2
      rw [rphi_black_neg χ hj0, ← hfj] at h
      exact h
    have hmem := (Finset.mem_filter.mp hfC0).2
    have hRf := F72.Lev.Rphi_eq_cox_of_lev cs hM χ hfq (by decide) (by omega)
    exact hRf ▸ (hfj.symm ▸ hmem)

theorem leaf_link_low [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hROT : ClusterRot cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    {e f a : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs) (hef : Compat χ e f) {q : ℕ} (hq : q ≤ 1)
    (hqh : q + 4 ≤ χ.order + 1) (hep : e ∈ lev χ (q + 4)) (hfq : f ∈ lev χ q) (haC : a ∈ C)
    (haq : a ∈ lev χ (q + 3))
    (hne : CoxeterMatrix.geometricForm M (xv χ a) f * CoxeterMatrix.geometricForm M (xv χ a) e ≠ 0) :
    e ∈ C ∨ CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∈ C := by
  classical
  cases q with
  | zero =>
      exact leaf_link_at_zero cs hM χ hROT C hC he hf hef hqh hep hfq haC haq hne
  | succ q =>
      have hq0 : q = 0 := by omega
      subst hq0
      exact leaf_link_at_one cs hM χ hROT C hC he hf hef hqh hep hfq haC haq hne

theorem leaf_link [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hROT : ClusterRot cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    {e f a : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs) (hef : Compat χ e f) {q : ℕ}
    (hqh : q + 4 ≤ χ.order + 1) (hep : e ∈ lev χ (q + 4)) (hfq : f ∈ lev χ q) (haC : a ∈ C)
    (haq : a ∈ lev χ (q + 3))
    (hne : CoxeterMatrix.geometricForm M (xv χ a) f * CoxeterMatrix.geometricForm M (xv χ a) e ≠ 0) :
    e ∈ C ∨ CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∈ C := by
  classical
  suffices hsuff : ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (e f a : B →₀ ℝ),
      e ∈ aPos cs → f ∈ aPos cs → Compat χ e f →
      q + 4 ≤ χ.order + 1 → e ∈ lev χ (q + 4) → f ∈ lev χ q →
      a ∈ C → a ∈ lev χ (q + 3) →
      CoxeterMatrix.geometricForm M (xv χ a) f *
        CoxeterMatrix.geometricForm M (xv χ a) e ≠ 0 →
      e ∈ C ∨ CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∈ C from
    hsuff C hC e f a he hf hef hqh hep hfq haC haq hne
  refine Nat.strongRecOn (motive := fun q => ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C →
      ∀ (e f a : B →₀ ℝ),
      e ∈ aPos cs → f ∈ aPos cs → Compat χ e f →
      q + 4 ≤ χ.order + 1 → e ∈ lev χ (q + 4) → f ∈ lev χ q →
      a ∈ C → a ∈ lev χ (q + 3) →
      CoxeterMatrix.geometricForm M (xv χ a) f *
        CoxeterMatrix.geometricForm M (xv χ a) e ≠ 0 →
      e ∈ C ∨ CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∈ C) q ?_
  intro q ih C hC e f a he hf hef hqh hep hfq haC haq hne
  by_cases hq1 : q ≤ 1
  · exact leaf_link_low cs hM χ hROT C hC he hf hef hq1 hqh hep hfq haC haq hne
  · have hq2 : 2 ≤ q := by omega
    have hord : q + 3 ≤ χ.order := by omega
    have hqeq : q = (q - 2) + 2 := by omega
    have haeq : q + 3 = (q + 1) + 2 := by omega
    have heeq : q + 4 = (q + 2) + 2 := by omega
    have hfq0 : f ∈ lev χ ((q - 2) + 2) := by rw [← hqeq]; exact hfq
    have haq0 : a ∈ lev χ ((q + 1) + 2) := by rw [← haeq]; exact haq
    have hep0 : e ∈ lev χ ((q + 2) + 2) := by rw [← heeq]; exact hep
    obtain ⟨f0, hf0, hfR⟩ := exists_lev_pre χ hfq0
    obtain ⟨a0, ha0, haR⟩ := exists_lev_pre χ haq0
    obtain ⟨e0, he0, heR⟩ := exists_lev_pre χ hep0
    have hf0A : f0 ∈ aPos cs := mem_aPos_of_lev cs hM χ (by omega) hf0
    have ha0A : a0 ∈ aPos cs := mem_aPos_of_lev cs hM χ (by omega) ha0
    have he0A : e0 ∈ aPos cs := mem_aPos_of_lev cs hM χ (by omega) he0
    have hRa0 : Rphi χ a0 =
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a0 :=
      F72.Lev.Rphi_eq_cox_of_lev cs hM χ ha0 (by omega) (by omega)
    have hRe0 : Rphi χ e0 =
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) e0 :=
      F72.Lev.Rphi_eq_cox_of_lev cs hM χ he0 (by omega) (by omega)
    have hRf0 : Rphi χ f0 =
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f0 := by
      by_cases hq2eq : q = 2
      · subst hq2eq
        obtain ⟨i, hi, rfl⟩ := eq_of_lev_zero χ (by simpa using hf0)
        exact rphi_white_neg cs χ hi
      · exact F72.Lev.Rphi_eq_cox_of_lev cs hM χ hf0 (by omega) (by omega)
    have hxa : xv χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (xv χ a0) := by
      rw [← haR, hRa0, F48.XApi.xv_cox]
    have hBf : BF (xv χ a) f = BF (xv χ a0) f0 := by
      rw [hxa, ← hfR, hRf0, F16.Glue.geometricForm_geometricRepresentation]
    have hBe : BF (xv χ a) e = BF (xv χ a0) e0 := by
      rw [hxa, ← heR, hRe0, F16.Glue.geometricForm_geometricRepresentation]
    have hne0 : BF (xv χ a0) f0 * BF (xv χ a0) e0 ≠ 0 := by
      rw [← hBf, ← hBe]
      exact hne
    have hef0 : Compat χ e0 f0 := by
      have hrot := (F72.Rot.compat_rot cs hM χ e0 he0A).2 f0 hf0A
      have hiff := hrot.1
      rw [heR, hfR] at hiff
      exact hiff.mpr hef
    let C0 := (aPos cs).filter (fun g => Rphi χ g ∈ C)
    have hC0 : IsCluster χ C0 := isCluster_preimage cs χ hROT hC
    have ha0C : a0 ∈ C0 := Finset.mem_filter.mpr ⟨ha0A, by rw [haR]; exact haC⟩
    have hlt : q - 2 < q := by omega
    have hqh0 : (q - 2) + 4 ≤ χ.order + 1 := by omega
    have hep0' : e0 ∈ lev χ ((q - 2) + 4) := by
      rw [show (q - 2) + 4 = q + 2 by omega]
      exact he0
    have haq0' : a0 ∈ lev χ ((q - 2) + 3) := by
      rw [show (q - 2) + 3 = q + 1 by omega]
      exact ha0
    have hih := ih (q - 2) hlt C0 hC0 e0 f0 a0 he0A hf0A hef0 hqh0 hep0' hf0 ha0C haq0' hne0
    rcases hih with h | h
    · left
      rw [← heR]
      exact (Finset.mem_filter.mp h).2
    · right
      have hfC0 : f ∈ C0 := by
        rw [← hfR, hRf0]
        exact h
      have hRf : Rphi χ f =
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f :=
        F72.Lev.Rphi_eq_cox_of_lev cs hM χ hfq (by omega) (by omega)
      rw [← hRf]
      exact (Finset.mem_filter.mp hfC0).2

end Leaf

end HXT93
