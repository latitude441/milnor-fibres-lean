/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step47.OptApi
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Step73.Main
public import Mathlib

@[expose] public section

/-!
# Belt formulas for the levels and a sign lemma for the points x_a

HAND PROOF. Let omega_i be the fundamental weights, c = c_b c_w the bipartite Coxeter element, and x_a the solution of x - c x = a. A colour product
changes omega_i to omega_i - 2 alpha_i if i has this colour, and fixes it in the other case (`prod_weight`). This gives the two special values: x_a =
omega_j / 2 for a = alpha_j, j black, and x_a = c_w omega_i / 2 for a = -alpha_i, i white. In both cases one checks the equation x - c x = a.
The rotation is equal to c on the levels 0, ..., h - 1 (`rphi_eq_cox`), so level p + 2 is the image of level p under c (`lev_add_two`), and x_{c a} =
c x_a. By induction, a root of level 2m is c^m(-alpha_i) with i white, and x_a = c^m c_w omega_i / 2 (`lev_even`). A root of level 2m + 1 is c^m
alpha_j with j black, and x_a = c^m omega_j / 2 (`lev_odd`). The levels 1, ..., h contain positive roots only (`lev_pos`).
The sign lemma `form_xv_nonpos` says B(x_a, b) <= 0 if the level of b is at least 2 smaller than the level of a. Apply c^{-1} to both roots; this does
not change B(x_a, b) (`form_shift`), and it decreases both levels by 2. So let b be in level 0 or 1.
If b = -alpha_i with i white, then B(x_a, b) is minus one half of the coordinate a_i, and this coordinate is nonnegative on the levels 1, ..., h + 1
(`white_coord_nonneg`). If b = alpha_j with j black, write a = c v with v of a level between 1 and h - 1. The identity B(b, c x_v) = -B(x_b, v) and
x_b = omega_j / 2 give -v_j / 2, and v is a positive root (`form_black_base`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT42

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma prod_weight [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (i : B) (e : Bool) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) =
      if χ.colour i = e then ω i - (2 : ℝ) • simpleRoot i else ω i := by
  classical
  unfold IsFundamentalWeights at hω
  rw [F47.OptApi.prod_apply']
  simp only [hω, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq']
  by_cases hi : χ.colour i = e <;> simp [hi]

/-- SPECIAL VALUE (Lemma 0 (d) at level 1): `x_{α_j} = ½ ω_j` for `j` black. -/
theorem xv_simpleRoot_black [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {j : B} (hj : χ.colour j = true) :
    xv χ (simpleRoot j) = (1 / 2 : ℝ) • ω j := by
  apply (F48.XApi.xv_eq_iff cs χ _ _).mpr
  rw [map_smul, Glue.geometricRepresentation_mul_apply, prod_weight cs χ hω j false,
    if_neg (by simp only [hj]; decide), prod_weight cs χ hω j true, if_pos hj]
  module

/-- SPECIAL VALUE (Lemma 0 (d) at level 0): `x_{-α_i} = ½ σ(c_w) ω_i` for `i` white. -/
theorem xv_neg_simpleRoot_white [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {i : B} (hi : χ.colour i = false) :
    xv χ (-simpleRoot i) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) := by
  apply (F48.XApi.xv_eq_iff cs χ _ _).mpr
  rw [map_smul, Glue.geometricRepresentation_mul_apply,
    ← Glue.geometricRepresentation_mul_apply (w := χ.prod false), F44.Bridge.prod_mul_self,
    map_one, Module.End.one_apply, prod_weight cs χ hω i true,
    if_neg (by simpa only [hi] using Bool.false_ne_true), prod_weight cs χ hω i false, if_pos hi]
  module

/-- `R = c` BELOW LEVEL `h` (Lemma 0 (e)): on `Π^(p)`, `p ≤ h - 1`, `R a = σ(c) a`. -/
theorem rphi_eq_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {p : ℕ} (hp : p + 2 ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ p) :
    Rphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a := by
  classical
  have hL := F72.Rot.levelsL1_of cs hirr χ
  have hwhite : ¬ ∃ i, χ.colour i = false ∧ a = simpleRoot i := by
    intro hh
    have hh' : a ∈ lev χ χ.order := by rw [(F44.top_levels cs χ hL).1]; exact hh
    have := F72.Lev.lev_unique cs hirr χ ha hh' (by omega) (by omega)
    omega
  have hblack : ¬ ∃ i, χ.colour i = true ∧ a = -simpleRoot i := by
    intro hh
    have hh' : a ∈ lev χ (χ.order + 1) := by rw [(F44.top_levels cs χ hL).2]; exact hh
    have := F72.Lev.lev_unique cs hirr χ ha hh' (by omega) (by omega)
    omega
  rw [Rphi, if_neg hwhite, if_neg hblack]

/-- THE SHIFT (Lemma 0 (e)): for `p + 2 ≤ h + 1`, `Π^(p+2) = σ(c) Π^(p)`. -/
theorem lev_add_two [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {p : ℕ} (hp : p + 2 ≤ χ.order + 1) (b : B →₀ ℝ) :
    b ∈ lev χ (p + 2) ↔
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ b ∈ lev χ p := by
  have him : lev χ (p + 2) = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) '' lev χ p := by
    rw [← F44.OptApi.l1_image_lev cs χ p]
    apply Set.image_congr
    intro a ha
    exact rphi_eq_cox cs hirr χ hp ha
  rw [him]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa only [Glue.geometricRepresentation_inv_apply_apply] using ha
  · intro ha
    refine ⟨CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ b, ha, ?_⟩
    rw [← Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one, Module.End.one_apply]

lemma lev_shift_many [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (r m : ℕ) (hm : 2 * m + r ≤ χ.order + 1) {a : B →₀ ℝ}
    (ha : a ∈ lev χ (2 * m + r)) :
    ∃ b ∈ lev χ r, a = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) b := by
  induction m generalizing a with
  | zero => exact ⟨a, by simpa only [mul_zero, zero_add] using ha, by rw [pow_zero, map_one, Module.End.one_apply]⟩
  | succ m ih =>
    have hp : 2 * m + r + 2 ≤ χ.order + 1 := by omega
    have ha' : a ∈ lev χ (2 * m + r + 2) := by
      simpa only [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha
    obtain ⟨b, hb, he⟩ := ih (by omega) ((lev_add_two cs hirr χ hp a).mp ha')
    refine ⟨b, hb, ?_⟩
    have h := congrArg (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) he
    simpa only [← Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one, Module.End.one_apply,
      ← pow_succ'] using h

lemma xv_cox_pow [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (m : ℕ) (a : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) a) =
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (xv χ a) := by
  induction m with
  | zero => simp only [pow_zero, map_one, Module.End.one_apply]
  | succ m ih =>
    rw [pow_succ', Glue.geometricRepresentation_mul_apply, F48.XApi.xv_cox, ih]
    simp only [Glue.geometricRepresentation_mul_apply]

/-- THE BELT, EVEN LEVELS (Lemma 0 (c), (d)): `Π^(2m) = c^m(-Π_w)` and `x_{c^m(-α_i)} = ½ σ(c^m c_w) ω_i`. -/
theorem lev_even [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {m : ℕ}
    (hm : 2 * m ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ (2 * m)) :
    ∃ i, χ.colour i = false ∧
      a = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (-simpleRoot i) ∧
      xv χ a = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
        ((χ.prod true * χ.prod false) ^ m * χ.prod false) (ω i) := by
  obtain ⟨b, hb, he⟩ := lev_shift_many cs hirr χ 0 m (by omega) (by simpa only [add_zero] using ha)
  have hb' : ∃ i, χ.colour i = false ∧ b = -simpleRoot i := by simpa [lev] using hb
  obtain ⟨i, hi, rfl⟩ := hb'
  refine ⟨i, hi, he, ?_⟩
  rw [he, xv_cox_pow, xv_neg_simpleRoot_white cs χ hω hi, map_smul, Glue.geometricRepresentation_mul_apply]

/-- THE BELT, ODD LEVELS (Lemma 0 (c), (d)): `Π^(2m+1) = c^m Π_b` and `x_{c^m α_j} = ½ σ(c^m) ω_j`. -/
theorem lev_odd [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {m : ℕ}
    (hm : 2 * m + 1 ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ (2 * m + 1)) :
    ∃ j, χ.colour j = true ∧
      a = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (simpleRoot j) ∧
      xv χ a = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
        ((χ.prod true * χ.prod false) ^ m) (ω j) := by
  obtain ⟨b, hb, he⟩ := lev_shift_many cs hirr χ 1 m hm ha
  have hb' : ∃ j, χ.colour j = true ∧ b = simpleRoot j := by simpa [lev] using hb
  obtain ⟨j, hj, rfl⟩ := hb'
  refine ⟨j, hj, he, ?_⟩
  rw [he, xv_cox_pow, xv_simpleRoot_black cs χ hω hj, map_smul]

/-- (ROOT): the levels `1 .. h` consist of positive roots (`Π^(0) = -Π_w`, `Π^(h+1) = -Π_b`). -/
theorem lev_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ χ.order) {a : B →₀ ℝ} (ha : a ∈ lev χ p) :
    a ∈ positiveRoots cs := by
  exact F72.Lev.lev_pos cs hirr χ ha hp1 hp

lemma weight_coord [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (i : B) (v : B →₀ ℝ) : CoxeterMatrix.geometricForm M (ω i) v = v i := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply]
  | add v w hv hw => simp only [map_add, hv, hw, Finsupp.add_apply]
  | single j r =>
    have he : Finsupp.single j r = r • simpleRoot j := by simp [simpleRoot]
    rw [he, map_smul, Glue.geometricForm_comm (ω i), hω i j]
    by_cases hj : j = i <;> simp [hj, simpleRoot, smul_eq_mul, eq_comm]

lemma xv_cox_inv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ a) =
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ (xv χ a) := by
  apply Glue.geometricRepresentation_apply_injective cs (χ.prod true * χ.prod false)
  simp only [← F48.XApi.xv_cox, ← Glue.geometricRepresentation_mul_apply,
    mul_inv_cancel, map_one, Module.End.one_apply]

lemma form_shift [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a b : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (xv χ a) b =
      CoxeterMatrix.geometricForm M
        (xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ a))
        (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ b) := by
  rw [xv_cox_inv, Glue.geometricForm_geometricRepresentation]

lemma white_coord_nonneg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ χ.order + 1)
    {a : B →₀ ℝ} (ha : a ∈ lev χ p) {i : B} (hi : χ.colour i = false) : 0 ≤ a i := by
  classical
  by_cases hph : p ≤ χ.order
  · exact (lev_pos cs hirr χ hp1 hph ha).2 i
  · have he : p = χ.order + 1 := by omega
    rw [he, (F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)).2] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    have hji : j ≠ i := by intro h; subst j; rw [hi] at hj; contradiction
    simp [simpleRoot, hji, Ne.symm hji]

lemma form_black_base [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {p : ℕ} (hp : p ≤ χ.order + 1) (hp3 : 3 ≤ p)
    {a : B →₀ ℝ} (ha : a ∈ lev χ p) {j : B} (hj : χ.colour j = true) :
    CoxeterMatrix.geometricForm M (xv χ a) (simpleRoot j) ≤ 0 := by
  classical
  let v := CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ a
  have hv : v ∈ lev χ (p - 2) := (lev_add_two cs hirr χ (p := p - 2) (by omega) a).mp
    (by simpa only [Nat.sub_add_cancel (by omega : 2 ≤ p)] using ha)
  have hvpos := lev_pos cs hirr χ (by omega : 1 ≤ p - 2) (by omega : p - 2 ≤ χ.order) hv
  obtain ⟨ω, hω⟩ := F73.Bridge.exists_fundamentalWeights cs
  have hω' : IsFundamentalWeights M ω := hω
  have he : xv χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ v) := by
    rw [← F48.XApi.xv_cox]
    simp only [v, ← Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [Glue.geometricForm_comm, he, F48.XApi.geometricForm_cox_xv,
    xv_simpleRoot_black cs χ hω' hj, map_smul, LinearMap.smul_apply, smul_eq_mul, weight_coord hω']
  exact neg_nonpos.mpr (mul_nonneg (by norm_num) (hvpos.2 j))

/-- LEMMA S (the sign): `B(x_a, b) ≤ 0` when `level(b) + 2 ≤ level(a)`. -/
theorem form_xv_nonpos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {p q : ℕ} (hp : p ≤ χ.order + 1) (hpq : q + 2 ≤ p) {a b : B →₀ ℝ}
    (ha : a ∈ lev χ p) (hb : b ∈ lev χ q) :
    CoxeterMatrix.geometricForm M (xv χ a) b ≤ 0 := by
  induction q using Nat.strong_induction_on generalizing p a b with
  | h q ih =>
    by_cases hq : q < 2
    · interval_cases q
      · have hb' : ∃ i, χ.colour i = false ∧ b = -simpleRoot i := by simpa [lev] using hb
        obtain ⟨i, hi, rfl⟩ := hb'
        rw [map_neg, Glue.geometricForm_comm, (F44.form_xv cs χ a).1 i hi]
        exact neg_nonpos.mpr (div_nonneg (white_coord_nonneg cs hirr χ (by omega) hp ha hi) (by norm_num))
      · have hb' : ∃ j, χ.colour j = true ∧ b = simpleRoot j := by simpa [lev] using hb
        obtain ⟨j, hj, rfl⟩ := hb'
        exact form_black_base cs hirr χ hp (by omega) ha hj
    · have hpa : p - 2 + 2 = p := by omega
      have hqb : q - 2 + 2 = q := by omega
      have ha' := (lev_add_two cs hirr χ (p := p - 2) (by omega) a).mp (by rw [hpa]; exact ha)
      have hb' := (lev_add_two cs hirr χ (p := q - 2) (by omega) b).mp (by rw [hqb]; exact hb)
      rw [form_shift cs χ a b]
      exact ih (q - 2) (by omega) (by omega) (by omega) ha' hb'

end Theorems

end HXT42
