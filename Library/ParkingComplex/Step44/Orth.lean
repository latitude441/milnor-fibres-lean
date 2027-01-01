/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step44.Bridge

@[expose] public section

/-!
# Products with `x_a`, and reflections that fix `x_a`

HAND PROOF. `x_a` is linear in `a`, and `x_(c a) = c x_a`. From `a = x_a - c x_a` and the invariance
of `B` it follows that `B(a, x_a) = B(a, a)/2`.

`orth`: for `i` white `B(α_i, x_a) = a_i/2`, and for `i` black `B(c_w α_i, x_a) = a_i/2`. Proof:
with the fundamental weight `ω_i` the coordinate is `a_i = B(a, ω_i) = B(x_a, ω_i) - B(c_w x_a, c_b
ω_i)`. For `i` white `c_b ω_i = ω_i` and `c_w ω_i = ω_i - 2 α_i`, so `a_i = 2 B(x_a, α_i)`. For `i`
black `c_b ω_i = ω_i - 2 α_i` and `c_w ω_i = ω_i`, so `a_i = 2 B(x_a, c_w α_i)`.

So if `a_j = 0`, the reflection `s_j` (`j` white) or `c_w s_j c_w` (`j` black) fixes `x_a`. The
other statements of the file follow by computation: for `i` white `c_w x_(-α_i) = x_(-α_i) + α_i`,
and `s_i` sends this vector to `x_(-α_i)`, while `s_j` fixes it for the other white `j`; for `i`
black the same holds with `c_w c_b c_w`, the vector `c_w α_i` and the reflections `c_w s_j c_w`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F44

namespace Orth

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `x_{a + b} = x_a + x_b`. -/
theorem xv_add [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a b : B →₀ ℝ) :
    xv χ (a + b) = xv χ a + xv χ b := by
  have ha := Bridge.xv_sub cs χ a
  have hb := Bridge.xv_sub cs χ b
  have key : ∀ x y z w : B →₀ ℝ, x + y - (z + w) = (x - z) + (y - w) := fun x y z w => by abel
  rw [Bridge.xv_eq_iff, map_add, key, ha, hb]

/-- `x_{r a} = r x_a`. -/
theorem xv_smul [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (r : ℝ) (a : B →₀ ℝ) :
    xv χ (r • a) = r • xv χ a := by
  rw [Bridge.xv_eq_iff, map_smul, ← smul_sub, Bridge.xv_sub]

/-- `x_{-a} = -x_a`. -/
theorem xv_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (-a) = -xv χ a := by
  rw [Bridge.xv_eq_iff, map_neg, neg_sub_neg, ← neg_sub, Bridge.xv_sub]

/-- `x_{c a} = c x_a`. -/
theorem xv_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) := by
  rw [Bridge.xv_eq_iff, ← map_sub, Bridge.xv_sub]

/-- `B(a, x_a) = B(a, a) / 2` for EVERY vector `a` (`a = x - c x`, `σ`-invariance and symmetry of `B`). -/
theorem form_xv_self [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M a (xv χ a) = F16.CoxeterMatrix.geometricForm M a a / 2 := by
  have ha := Bridge.xv_sub cs χ a
  generalize xv χ a = x at ha ⊢
  rw [← ha]
  simp only [map_sub, LinearMap.sub_apply]
  rw [F16.Glue.geometricForm_geometricRepresentation,
    F16.Glue.geometricForm_comm (M := M) x
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x)]
  ring

theorem form_selfAdj (cs : CoxeterSystem M W) {g : W} (hg : g * g = 1) (u v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs g u) v =
      F16.CoxeterMatrix.geometricForm M u (F16.CoxeterSystem.geometricRepresentation cs g v) := by
  calc F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs g u) v
        = F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs g u)
            (F16.CoxeterSystem.geometricRepresentation cs g
              (F16.CoxeterSystem.geometricRepresentation cs g v)) := by
          rw [← F16.Glue.geometricRepresentation_mul_apply, hg,
            F16.Glue.geometricRepresentation_one_apply]
    _ = F16.CoxeterMatrix.geometricForm M u (F16.CoxeterSystem.geometricRepresentation cs g v) :=
          F16.Glue.geometricForm_geometricRepresentation cs g u _

theorem form_weight [DecidableEq B] {ω : B → B →₀ ℝ}
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (v : B →₀ ℝ) (i : B) : F16.CoxeterMatrix.geometricForm M v (ω i) = v i := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, Finsupp.add_apply]
  | single j r =>
    rw [← Finsupp.smul_single_one j r, map_smul, LinearMap.smul_apply, smul_eq_mul, Finsupp.smul_apply,
      smul_eq_mul]
    congr 1
    rw [Finsupp.single_apply]
    exact hω i j

theorem prod_weight_ne [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ}
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    {b : Bool} {i : B} (hi : χ.colour i ≠ b) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (ω i) = ω i := by
  rw [Bridge.prod_apply, Finset.sum_eq_zero, sub_zero]
  intro k hk
  have hki : k ≠ i := by
    rintro rfl
    exact hi (Finset.mem_filter.1 hk).2
  rw [hω i k]
  simp [hki]

theorem prod_weight_eq [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ}
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    {b : Bool} {i : B} (hi : χ.colour i = b) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (ω i) = ω i - (2 : ℝ) • simpleRoot i := by
  rw [Bridge.prod_apply, Finset.sum_eq_single i]
  · rw [hω i i]
    simp
  · intro k hk hki
    rw [hω i k]
    simp [hki]
  · intro hi'
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) hi'

theorem orth [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    (∀ i, χ.colour i = false →
        F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ a) = a i / 2) ∧
      ∀ i, χ.colour i = true →
        F16.CoxeterMatrix.geometricForm M
            (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i)) (xv χ a) = a i / 2 := by
  classical
  obtain ⟨ω, hω⟩ := Bridge.exists_fundamentalWeights cs
  have hx := Bridge.xv_sub cs χ a
  generalize xv χ a = x at hx ⊢
  have hcw := Bridge.prod_mul_self cs χ false
  have hcb := Bridge.prod_mul_self cs χ true
  have hcoef : ∀ i, a i = F16.CoxeterMatrix.geometricForm M x (ω i) -
      F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) x)
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (ω i)) := by
    intro i
    rw [← form_weight hω a i, ← hx, map_sub, LinearMap.sub_apply,
      F16.Glue.geometricRepresentation_mul_apply, form_selfAdj cs hcb]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  ·
    have hb : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (ω i) = ω i :=
      prod_weight_ne cs χ hω (by rw [hi]; decide)
    have hw : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) =
        ω i - (2 : ℝ) • simpleRoot i :=
      prod_weight_eq cs χ hω hi
    have h := hcoef i
    rw [hb, form_selfAdj cs hcw, hw, map_sub, map_smul, smul_eq_mul] at h
    rw [F16.Glue.geometricForm_comm]
    linarith
  ·
    have hb : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (ω i) =
        ω i - (2 : ℝ) • simpleRoot i :=
      prod_weight_eq cs χ hω hi
    have hw : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) = ω i :=
      prod_weight_ne cs χ hω (by rw [hi]; decide)
    have h := hcoef i
    rw [hb, map_sub, map_smul, smul_eq_mul, form_selfAdj cs hcw, form_selfAdj cs hcw, hw] at h
    rw [F16.Glue.geometricForm_comm]
    linarith

/-- A white `s_j` fixes `x_a` when `a_j = 0`. -/
theorem simple_fix_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ)
    {j : B} (hj : χ.colour j = false) (h : a j = 0) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (xv χ a) = xv χ a := by
  rw [F16.Glue.geometricRepresentation_simple_apply, (orth cs χ a).1 j hj, h]
  simp

/-- `c_w` fixes `x_a` when `a_j = 0` for every white `j` (e.g. `a = ±α_i`, `i` black). -/
theorem cw_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ)
    (h : ∀ j, χ.colour j = false → a j = 0) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a) = xv χ a := by
  rw [Bridge.prod_apply, Finset.sum_eq_zero, sub_zero]
  intro i hi
  rw [(orth cs χ a).1 i (Finset.mem_filter.1 hi).2, h i (Finset.mem_filter.1 hi).2]
  simp

/-- For `j` black, the reflection `c_w s_j c_w` (in the root `c_w α_j`) fixes `x_a` when `a_j = 0`. -/
theorem conj_fix_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ)
    {j : B} (hj : χ.colour j = true) (h : a j = 0) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * cs.simple j * χ.prod false) (xv χ a) =
      xv χ a := by
  have hinv : (χ.prod false)⁻¹ = χ.prod false :=
    inv_eq_of_mul_eq_one_right (Bridge.prod_mul_self cs χ false)
  rw [show χ.prod false * cs.simple j * χ.prod false =
      χ.prod false * cs.simple j * (χ.prod false)⁻¹ by rw [hinv],
    F16.Glue.geometricRepresentation_conj_apply, (orth cs χ a).2 j hj, h]
  simp

/-- `i` white: `c_w x_{-α_i} = x_{-α_i} + α_i`. -/
theorem cw_xv_neg_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = false) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (-simpleRoot i)) =
      xv χ (-simpleRoot i) + simpleRoot i := by
  classical
  have hs : ∑ k ∈ Finset.univ.filter (fun k => χ.colour k = false),
      (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot k) (xv χ (-simpleRoot i))) • simpleRoot k =
        -simpleRoot i := by
    rw [Finset.sum_eq_single i]
    · rw [(orth cs χ _).1 i hi]
      simp only [Finsupp.coe_neg, Pi.neg_apply, F16.Glue.simpleRoot_apply_self]
      norm_num
    · intro k hk hki
      rw [(orth cs χ _).1 k (Finset.mem_filter.1 hk).2]
      simp [simpleRoot, Ne.symm hki]
    · intro hi'
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) hi'
  rw [Bridge.prod_apply, hs, sub_neg_eq_add]

/-- `i` white: `s_i (x_{-α_i} + α_i) = x_{-α_i}`. -/
theorem simple_xv_neg_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = false) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (xv χ (-simpleRoot i) + simpleRoot i) =
      xv χ (-simpleRoot i) := by
  rw [F16.Glue.geometricRepresentation_simple_apply, map_add, (orth cs χ _).1 i hi,
    F16.Glue.geometricForm_simpleRoot_self]
  simp only [Finsupp.coe_neg, Pi.neg_apply, F16.Glue.simpleRoot_apply_self]
  norm_num

/-- `i`, `j` white, `j ≠ i`: `s_j` fixes `x_{-α_i} + α_i`. -/
theorem simple_xv_neg_white_ne [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i j : B}
    (hi : χ.colour i = false) (hj : χ.colour j = false) (hij : j ≠ i) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (xv χ (-simpleRoot i) + simpleRoot i) =
      xv χ (-simpleRoot i) + simpleRoot i := by
  rw [F16.Glue.geometricRepresentation_simple_apply, map_add, (orth cs χ _).1 j hj,
    F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij (hj.trans hi.symm)]
  classical
  simp [simpleRoot, Ne.symm hij]

/-- `i` white: `s_i c_w` fixes `x_{-α_i}` (S-LIFT on `-Π_w`). -/
theorem simple_cw_xv_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = false) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple i * χ.prod false) (xv χ (-simpleRoot i)) =
      xv χ (-simpleRoot i) := by
  rw [F16.Glue.geometricRepresentation_mul_apply, cw_xv_neg_white cs χ hi, simple_xv_neg_white cs χ hi]

/-- `i` black: `c_w c_b c_w x_{-α_i} = x_{-α_i} + c_w α_i`. -/
theorem cwcbcw_xv_neg_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = true) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true * χ.prod false)
        (xv χ (-simpleRoot i)) =
      xv χ (-simpleRoot i) + F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i) := by
  classical
  have hcw : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (-simpleRoot i)) =
      xv χ (-simpleRoot i) := by
    apply cw_fix cs χ
    intro j hj
    have hji : j ≠ i := fun h => by
      rw [h, hi] at hj
      exact Bool.noConfusion hj
    simp [simpleRoot, Ne.symm hji]
  have hB : ∀ k, χ.colour k = true →
      F16.CoxeterMatrix.geometricForm M (simpleRoot k) (xv χ (-simpleRoot i)) = (-simpleRoot i) k / 2 := by
    intro k hk
    have h1 := F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false) (simpleRoot k)
      (xv χ (-simpleRoot i))
    rw [hcw] at h1
    rw [← h1]
    exact (orth cs χ _).2 k hk
  have hs : ∑ k ∈ Finset.univ.filter (fun k => χ.colour k = true),
      (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot k) (xv χ (-simpleRoot i))) • simpleRoot k =
        -simpleRoot i := by
    rw [Finset.sum_eq_single i]
    · rw [hB i hi]
      simp only [Finsupp.coe_neg, Pi.neg_apply, F16.Glue.simpleRoot_apply_self]
      norm_num
    · intro k hk hki
      rw [hB k (Finset.mem_filter.1 hk).2]
      simp [simpleRoot, Ne.symm hki]
    · intro hi'
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) hi'
  have hcb : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (xv χ (-simpleRoot i)) =
      xv χ (-simpleRoot i) + simpleRoot i := by
    rw [Bridge.prod_apply, hs, sub_neg_eq_add]
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, hcw, hcb,
    map_add, hcw]

/-- `i` black: `c_w s_i c_w (x_{-α_i} + c_w α_i) = x_{-α_i}`. -/
theorem conj_xv_neg_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = true) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * cs.simple i * χ.prod false)
        (xv χ (-simpleRoot i) + F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i)) =
      xv χ (-simpleRoot i) := by
  have hinv : (χ.prod false)⁻¹ = χ.prod false :=
    inv_eq_of_mul_eq_one_right (Bridge.prod_mul_self cs χ false)
  rw [show χ.prod false * cs.simple i * χ.prod false =
      χ.prod false * cs.simple i * (χ.prod false)⁻¹ by rw [hinv],
    F16.Glue.geometricRepresentation_conj_apply, map_add, (orth cs χ _).2 i hi,
    F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_simpleRoot_self]
  simp only [Finsupp.coe_neg, Pi.neg_apply, F16.Glue.simpleRoot_apply_self]
  norm_num

/-- `i`, `j` black, `j ≠ i`: `c_w s_j c_w` fixes `x_{-α_i} + c_w α_i`. -/
theorem conj_xv_neg_black_ne [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i j : B}
    (hi : χ.colour i = true) (hj : χ.colour j = true) (hij : j ≠ i) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * cs.simple j * χ.prod false)
        (xv χ (-simpleRoot i) + F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i)) =
      xv χ (-simpleRoot i) + F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i) := by
  have hinv : (χ.prod false)⁻¹ = χ.prod false :=
    inv_eq_of_mul_eq_one_right (Bridge.prod_mul_self cs χ false)
  rw [show χ.prod false * cs.simple j * χ.prod false =
      χ.prod false * cs.simple j * (χ.prod false)⁻¹ by rw [hinv],
    F16.Glue.geometricRepresentation_conj_apply, map_add, (orth cs χ _).2 j hj,
    F16.Glue.geometricForm_geometricRepresentation,
    F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij (hj.trans hi.symm)]
  classical
  simp [simpleRoot, Ne.symm hij]

end Orth

end F44
