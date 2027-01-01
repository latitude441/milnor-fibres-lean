/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step73.Bridge
public import Library.ParkingComplex.Step70.Para

@[expose] public section

/-!
# Basic rules for roots, reflections and parabolic subgroups

HAND PROOF. The file proves the usual rules in the notation of this folder. The reflection of a root `b` is `v ↦ v - 2 B(b, v) b`; it fixes `v`
exactly when `B(b, v) = 0`; it depends only on `±b`, and `x s_b x⁻¹ = s_(xb)`. Each reflection comes from a positive root, and `±b` is positive for
each root `b`. The products `B(α_i, α_j)`, `i ≠ j`, are `-cos(π/m) ≤ 0`; they are `0` exactly for the label `2`, and `-1/2` for the label `3`. The
main tool is the descent `posRoot_induction`. For a positive root `b`, `1 = B(b, b) = ∑ b_i B(α_i, b)`, so some `i` has `b_i > 0` and `B(α_i, b) > 0`.
If `b ≠ α_i`, then `s_i b` is a positive root, because another coordinate is positive and does not change, and the sum of its coordinates is smaller.
The roots are finite in number, so a property that holds for simple roots and passes from `s_i b` to `b` holds for all positive roots. The form is not
degenerate, so a subspace is its double orthogonal. An element of `W_J` changes a vector only by a combination of the `α_j`, `j ∈ J`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F73.RootApi

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Membership in `fixer` is "fixes `U` pointwise" (definitional). -/
theorem mem_fixer_iff (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) (g : W) :
    g ∈ F73.fixer cs U ↔ ∀ x ∈ U, F16.CoxeterSystem.geometricRepresentation cs g x = x :=
  Iff.rfl

/-- Membership in `rootsIn` (definitional). -/
theorem mem_rootsIn_iff (cs : CoxeterSystem M W) (P : Subgroup W) (b : B →₀ ℝ) :
    b ∈ F73.rootsIn cs P ↔ b ∈ roots cs ∧ rootRefl cs b ∈ P :=
  Iff.rfl

/-- Membership in a conjugate `x P x⁻¹ = P.map (MulAut.conj x).toMonoidHom`. -/
theorem mem_map_conj (P : Subgroup W) (x w : W) :
    w ∈ P.map (MulAut.conj x).toMonoidHom ↔ x⁻¹ * w * x ∈ P := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : x⁻¹ * ((MulAut.conj x).toMonoidHom y) * x = y := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    rw [e]
    exact hy
  · intro h
    refine ⟨x⁻¹ * w * x, h, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

/-- Membership in `positiveRoots` (definitional). -/
theorem mem_positiveRoots_iff (cs : CoxeterSystem M W) (b : B →₀ ℝ) :
    b ∈ positiveRoots cs ↔ b ∈ roots cs ∧ ∀ i, 0 ≤ b i :=
  Iff.rfl

theorem mem_canonSimple_iff (cs : CoxeterSystem M W) (P : Subgroup W) (b : B →₀ ℝ) :
    b ∈ F73.canonSimple cs P ↔ b ∈ F73.rootsIn cs P ∧ b ∈ positiveRoots cs ∧
      ¬ ∃ c d, c ∈ F73.rootsIn cs P ∧ d ∈ F73.rootsIn cs P ∧ c ∈ positiveRoots cs ∧ d ∈ positiveRoots cs ∧
        c ≠ b ∧ d ≠ b ∧ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ b = x • c + y • d :=
  Iff.rfl

theorem form_root_self (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ roots cs) :
    F16.CoxeterMatrix.geometricForm M b b = 1 := by
  obtain ⟨w, i, rfl⟩ := hb
  exact F16.Glue.geometricForm_root_self cs w i

/-- The chosen reflection of a root is a reflection attached to it (`Classical.epsilon_spec`). -/
theorem rootRefl_spec (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ roots cs) :
    IsRootReflection cs b (rootRefl cs b) := by
  obtain ⟨w, i, hw⟩ := hb
  exact Classical.epsilon_spec (p := IsRootReflection cs b) ⟨w * cs.simple i * w⁻¹, w, i, hw, rfl⟩

theorem rootRefl_apply (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ roots cs) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs b) v =
      v - (2 * F16.CoxeterMatrix.geometricForm M b v) • b := by
  obtain ⟨w, i, hw, ht⟩ := rootRefl_spec cs hb
  rw [ht, F16.Glue.geometricRepresentation_conj_apply, hw]

/-- `σ(s_b) b = -b`. -/
theorem rootRefl_self (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ roots cs) :
    F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs b) b = -b := by
  rw [rootRefl_apply cs hb, form_root_self cs hb, mul_one, two_smul]
  abel

/-- `s_b` fixes `v` iff `B(b, v) = 0`. -/
theorem rootRefl_fix_iff (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ roots cs) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs b) v = v ↔
      F16.CoxeterMatrix.geometricForm M b v = 0 := by
  rw [rootRefl_apply cs hb]
  constructor
  · intro h
    rcases smul_eq_zero.mp (sub_eq_self.mp h) with h3 | h3
    · linarith
    · exact absurd h3 (F16.Glue.root_ne_zero cs hb)
  · intro h
    rw [h, mul_zero, zero_smul, sub_zero]

/-- `s_b ∈ W_U` iff `b ⊥ U` (the second half of N19 (a), by the reflection formula). -/
theorem rootRefl_mem_fixer_iff (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ roots cs)
    (U : Submodule ℝ (B →₀ ℝ)) :
    rootRefl cs b ∈ F73.fixer cs U ↔ ∀ y ∈ U, F16.CoxeterMatrix.geometricForm M b y = 0 := by
  rw [mem_fixer_iff]
  exact forall₂_congr fun y _ => rootRefl_fix_iff cs hb y

theorem rootRefl_eq_of_isRootReflection (cs : CoxeterSystem M W) {b : B →₀ ℝ} {t : W}
    (h : IsRootReflection cs b t) : t = rootRefl cs b := by
  have hb : b ∈ roots cs := by
    obtain ⟨w, i, hw, -⟩ := h
    exact ⟨w, i, hw⟩
  obtain ⟨w, i, hw, ht⟩ := h
  obtain ⟨w', i', hw', ht'⟩ := rootRefl_spec cs hb
  rw [ht, ht']
  exact F16.Glue.conj_eq_of_root_eq cs (hw.trans hw'.symm)

/-- `x s_b x⁻¹ = s_{σ(x) b}`. -/
theorem rootRefl_conj (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ roots cs) (x : W) :
    x * rootRefl cs b * x⁻¹ = rootRefl cs (F16.CoxeterSystem.geometricRepresentation cs x b) := by
  apply rootRefl_eq_of_isRootReflection
  obtain ⟨w, i, hw, ht⟩ := rootRefl_spec cs hb
  refine ⟨x * w, i, ?_, ?_⟩
  · rw [F16.Glue.geometricRepresentation_mul_apply, hw]
  · rw [ht]
    group

/-- Roots of a conjugate `x P x⁻¹`: `b` is a root of it iff `σ(x⁻¹) b` is a root of `P`. -/
theorem mem_rootsIn_map_conj (cs : CoxeterSystem M W) (P : Subgroup W) (x : W) (b : B →₀ ℝ) :
    b ∈ F73.rootsIn cs (P.map (MulAut.conj x).toMonoidHom) ↔
      F16.CoxeterSystem.geometricRepresentation cs x⁻¹ b ∈ F73.rootsIn cs P := by
  rw [mem_rootsIn_iff, mem_rootsIn_iff, mem_map_conj]
  constructor
  · rintro ⟨hb, hP⟩
    refine ⟨F16.Glue.geometricRepresentation_mem_roots cs x⁻¹ hb, ?_⟩
    have e := rootRefl_conj cs hb x⁻¹
    rw [inv_inv] at e
    rw [← e]
    exact hP
  · rintro ⟨hb, hP⟩
    have hb' : b ∈ roots cs := by
      have h := F16.Glue.geometricRepresentation_mem_roots cs x hb
      rwa [F16.Glue.geometricRepresentation_apply_inv_apply] at h
    refine ⟨hb', ?_⟩
    have e := rootRefl_conj cs hb' x⁻¹
    rw [inv_inv] at e
    rw [e]
    exact hP

/-- `s_{-b} = s_b`. -/
theorem rootRefl_neg (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ roots cs) :
    rootRefl cs (-b) = rootRefl cs b := by
  symm
  apply rootRefl_eq_of_isRootReflection
  obtain ⟨w, i, hw, ht⟩ := rootRefl_spec cs hb
  refine ⟨w * cs.simple i, i, ?_, ?_⟩
  · rw [F16.Glue.geometricRepresentation_mul_simple_simpleRoot, hw]
  · rw [ht]
    group

/-- `s_{α_i} = s_i`. -/
theorem rootRefl_simpleRoot (cs : CoxeterSystem M W) (i : B) : rootRefl cs (simpleRoot i) = cs.simple i := by
  symm
  apply rootRefl_eq_of_isRootReflection
  exact ⟨1, i, F16.Glue.geometricRepresentation_one_apply cs _, by group⟩

theorem exists_rootRefl_of_isReflection (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) :
    ∃ b ∈ positiveRoots cs, t = rootRefl cs b := by
  obtain ⟨b, ⟨hbpos, hbt⟩, -⟩ := (F16.Glue.rootReflection_bijective cs).2 t ht
  exact ⟨b, hbpos, rootRefl_eq_of_isRootReflection cs hbt⟩

theorem pos_or_neg_mem_positiveRoots (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ roots cs) :
    b ∈ positiveRoots cs ∨ -b ∈ positiveRoots cs := by
  rcases (Bridge.root_nonneg_or_nonpos cs hb).1 with h | h
  · exact Or.inl ⟨hb, h⟩
  · refine Or.inr ⟨(F16.Glue.neg_mem_roots_iff cs b).2 hb, fun i => ?_⟩
    rw [Finsupp.neg_apply]
    linarith [h i]

/-- The only multiples of `α_i` that are roots are `± α_i`. -/
theorem smul_simpleRoot_mem_roots (cs : CoxeterSystem M W) {c : ℝ} {i : B}
    (h : c • simpleRoot i ∈ roots cs) : c = 1 ∨ c = -1 := by
  have h1 := form_root_self cs h
  rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, F16.Glue.geometricForm_simpleRoot_self,
    mul_one] at h1
  exact mul_self_eq_one_iff.mp h1

/-- A positive root supported on `{i}` is `α_i`. -/
theorem eq_simpleRoot_of_support (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ positiveRoots cs) (i : B)
    (hsupp : ∀ j, j ≠ i → b j = 0) : b = simpleRoot i := by
  classical
  have hbi : b = b i • simpleRoot i := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [simpleRoot]
    · rw [hsupp j hj, Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, if_neg (Ne.symm hj), smul_zero]
  have hroot : b i • simpleRoot i ∈ roots cs := by
    rw [← hbi]
    exact hb.1
  rcases smul_simpleRoot_mem_roots cs hroot with h | h
  · rw [hbi, h, one_smul]
  · exfalso
    have h0 := hb.2 i
    rw [h] at h0
    norm_num at h0

/-- Off-diagonal entries of the Gram matrix are `≤ 0` (`M i j ≥ 2` or `M i j = 0`, read as `∞`). -/
theorem form_simpleRoot_nonpos (i j : B) (hij : i ≠ j) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  rcases Nat.eq_zero_or_pos (M i j) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero, Real.cos_zero]
    norm_num
  · have h2 : (2 : ℝ) ≤ (M i j : ℝ) := by
      have h1 : M i j ≠ 1 := M.off_diagonal i j hij
      exact_mod_cast (by omega : 2 ≤ M i j)
    have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2
    have hge : 0 ≤ Real.pi / (M i j : ℝ) := div_nonneg Real.pi_pos.le (by linarith)
    have hc : 0 ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hle
    linarith

/-- For `i ≠ j`: `B(α_i, α_j) = 0` iff `M i j = 2` (no edge of `coxeterGraph M`). -/
theorem form_simpleRoot_eq_zero_iff (i j : B) (hij : i ≠ j) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 ↔ M i j = 2 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, neg_eq_zero]
  constructor
  · intro h
    by_contra h2
    rcases Nat.eq_zero_or_pos (M i j) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero, Real.cos_zero] at h
      norm_num at h
    · have h1 : M i j ≠ 1 := M.off_diagonal i j hij
      have h3 : (3 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (by omega : 3 ≤ M i j)
      have hlt : Real.pi / (M i j : ℝ) < Real.pi / 2 :=
        div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
      have hgt : 0 < Real.pi / (M i j : ℝ) := div_pos Real.pi_pos (by linarith)
      have hc : 0 < Real.cos (Real.pi / (M i j : ℝ)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      linarith
  · intro h
    rw [h, Nat.cast_ofNat, Real.cos_pi_div_two]

/-- `B(α_i, α_j) = -1/2` when `M i j = 3`. -/
theorem form_simpleRoot_of_eq_three (i j : B) (h : M i j = 3) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -1 / 2 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h, Nat.cast_ofNat, Real.cos_pi_div_three]
  norm_num

/-- Expansion in the first argument: `B(u, v) = Σ_i u_i B(α_i, v)`. -/
theorem form_eq_sum [Fintype B] (u v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M u v = ∑ i, u i * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v := by
  conv_lhs => rw [← Finsupp.univ_sum_single u]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finsupp.smul_single_one i (u i), map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

/-- Expansion in the second argument: `B(α_i, v) = Σ_j v_j B(α_i, α_j)`. -/
theorem form_simpleRoot_eq_sum [Fintype B] (i : B) (v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) v =
      ∑ j, v j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) := by
  rw [F16.Glue.geometricForm_comm, form_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F16.Glue.geometricForm_comm]

/-- The coordinates of `σ(s_i) v`: only the `i`-th one changes, by `-2 B(α_i, v)`. -/
theorem simple_apply_coord [DecidableEq B] (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) (j : B) :
    (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v) j =
      if j = i then v i - 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v else v j := by
  rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot,
    Finsupp.single_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h
    simp
  · rw [if_neg (Ne.symm h), if_neg h, mul_zero, sub_zero]

/-- A positive root has a simple root `α_i` in its support with `B(α_i, b) > 0` (`1 = B(b, b) = Σ_i b_i B(α_i, b)`). -/
theorem exists_form_pos [Fintype B] (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ positiveRoots cs) :
    ∃ i, 0 < b i ∧ 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot i) b := by
  by_contra hcon
  push_neg at hcon
  have h1 := form_root_self cs hb.1
  rw [form_eq_sum] at h1
  have h2 : ∑ i, b i * F16.CoxeterMatrix.geometricForm M (simpleRoot i) b ≤ 0 :=
    Finset.sum_nonpos fun i _ => by
      rcases (hb.2 i).lt_or_eq with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos h.le (hcon i h)
      · rw [← h, zero_mul]
  linarith

/-- `s_i` maps a positive root other than `α_i` to a positive root. -/
theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ positiveRoots cs) (i : B)
    (hne : b ≠ simpleRoot i) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) b ∈ positiveRoots cs := by
  classical
  have hex : ∃ j, j ≠ i ∧ b j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (eq_simpleRoot_of_support cs hb i h)
  obtain ⟨j, hji, hbj⟩ := hex
  have hroot := F16.Glue.geometricRepresentation_mem_roots cs (cs.simple i) hb.1
  refine ⟨hroot, ?_⟩
  rcases (Bridge.root_nonneg_or_nonpos cs hroot).1 with h | h
  · exact h
  · exfalso
    have hj := h j
    rw [simple_apply_coord, if_neg hji] at hj
    exact hbj (le_antisymm hj (hb.2 j))

/-- **Descent induction on positive roots** (finite `W`): a property of vectors that holds for every simple root and
passes from `σ(s_i) b` to `b` whenever `b` is a non-simple positive root, `b_i > 0` and `B(α_i, b) > 0` (then
`σ(s_i) b = b - 2 B(α_i, b) α_i` is a positive root of smaller height), holds for every positive root. -/
theorem posRoot_induction [Fintype B] [Finite W] (cs : CoxeterSystem M W) (p : (B →₀ ℝ) → Prop)
    (hsimple : ∀ i, p (simpleRoot i))
    (hstep : ∀ b ∈ positiveRoots cs, ∀ i, 0 < b i → 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot i) b →
      b ≠ simpleRoot i → p (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) b) → p b) :
    ∀ b ∈ positiveRoots cs, p b := by
  classical
  have hfin : (roots cs).Finite := F70.Ncp.roots_finite cs
  have hone : ∀ i : B, ∑ j, (simpleRoot i : B →₀ ℝ) j = 1 := by
    intro i
    simp [simpleRoot, Finsupp.single_apply]
  have hht : ∀ (i : B) (v : B →₀ ℝ),
      ∑ j, (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v) j =
        ∑ j, v j - 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v := by
    intro i v
    rw [F16.Glue.geometricRepresentation_simple_apply]
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hone,
      mul_one]
  suffices h : ∀ n : ℕ, ∀ b ∈ positiveRoots cs,
      (hfin.toFinset.filter (fun β => ∑ j, β j < ∑ j, b j)).card = n → p b from
    fun b hb => h _ b hb rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hb hn
    by_cases hs : ∃ i, b = simpleRoot i
    · obtain ⟨i, rfl⟩ := hs
      exact hsimple i
    push_neg at hs
    obtain ⟨i, hbi, hfi⟩ := exists_form_pos cs hb
    have hb' := simple_apply_mem_positiveRoots cs hb i (hs i)
    refine hstep b hb i hbi hfi (hs i) (ih _ ?_ _ hb' rfl)
    rw [← hn]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) b, ?_, ?_⟩
      · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        refine ⟨hb'.1, ?_⟩
        rw [hht]
        linarith
      · rw [Finset.mem_filter]
        exact fun h => lt_irrefl _ h.2
    · intro β hβ
      rw [Finset.mem_filter] at hβ ⊢
      refine ⟨hβ.1, ?_⟩
      have h2 := hβ.2
      rw [hht] at h2
      linarith

/-- `B` is symmetric, hence reflexive. -/
theorem geometricForm_isRefl : (F16.CoxeterMatrix.geometricForm M).IsRefl := by
  intro u v h
  rw [F16.Glue.geometricForm_comm]
  exact h

theorem geometricForm_nondegenerate [Finite W] (cs : CoxeterSystem M W) :
    (F16.CoxeterMatrix.geometricForm M).Nondegenerate := by
  refine ⟨fun u hu => ?_, fun v hv => ?_⟩
  · by_contra h
    have := F16.Glue.geometricForm_pos cs u h
    rw [hu u] at this
    exact lt_irrefl 0 this
  · by_contra h
    have := F16.Glue.geometricForm_pos cs v h
    rw [hv v] at this
    exact lt_irrefl 0 this

/-- For finite `W` (and finite `B`): `(S^⊥)^⊥ = S` for every subspace `S`. -/
theorem orthogonal_orthogonal [Fintype B] [Finite W] (cs : CoxeterSystem M W) (S : Submodule ℝ (B →₀ ℝ)) :
    LinearMap.BilinForm.orthogonal (F16.CoxeterMatrix.geometricForm M)
        (LinearMap.BilinForm.orthogonal (F16.CoxeterMatrix.geometricForm M) S) = S :=
  LinearMap.BilinForm.orthogonal_orthogonal (geometricForm_nondegenerate cs) geometricForm_isRefl S

/-- The span of the simple roots `α_j`, `j ∈ J`, is the set of vectors supported on `J`. -/
theorem mem_span_simpleRoot_iff (J : Set B) (v : B →₀ ℝ) :
    v ∈ Submodule.span ℝ (simpleRoot '' J) ↔ ∀ i, i ∉ J → v i = 0 := by
  have h : simpleRoot '' J = (fun i => Finsupp.single i (1 : ℝ)) '' J := rfl
  rw [h, ← Finsupp.supported_eq_span_single, Finsupp.mem_supported']

/-- An element of `W_J` moves every vector only inside `span {α_j : j ∈ J}` (generators: `σ(s_j) v - v = -2 B(α_j, v) α_j`). -/
theorem parabolic_sub_mem_span (cs : CoxeterSystem M W) (J : Set B) {w : W} (hw : w ∈ parabolic cs J)
    (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs w v - v ∈ Submodule.span ℝ (simpleRoot '' J) := by
  change w ∈ Subgroup.closure (cs.simple '' J) at hw
  induction hw using Subgroup.closure_induction generalizing v with
  | mem g hg =>
    obtain ⟨j, hj, rfl⟩ := hg
    rw [F16.Glue.geometricRepresentation_simple_apply, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩))
  | one =>
    rw [F16.Glue.geometricRepresentation_one_apply, sub_self]
    exact Submodule.zero_mem _
  | mul a b _ _ iha ihb =>
    have e : F16.CoxeterSystem.geometricRepresentation cs (a * b) v - v =
        (F16.CoxeterSystem.geometricRepresentation cs a (F16.CoxeterSystem.geometricRepresentation cs b v) -
          F16.CoxeterSystem.geometricRepresentation cs b v) +
        (F16.CoxeterSystem.geometricRepresentation cs b v - v) := by
      rw [F16.Glue.geometricRepresentation_mul_apply]
      abel
    rw [e]
    exact Submodule.add_mem _ (iha _) (ihb v)
  | inv a _ iha =>
    have h := iha (F16.CoxeterSystem.geometricRepresentation cs a⁻¹ v)
    rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
    have e : F16.CoxeterSystem.geometricRepresentation cs a⁻¹ v - v =
        -(v - F16.CoxeterSystem.geometricRepresentation cs a⁻¹ v) := by
      abel
    rw [e]
    exact Submodule.neg_mem _ h

/-- The open chamber is nonempty (finite `W`): a vector `ρ` with `B(α_i, ρ) > 0` for every `i`. -/
theorem exists_openChamber [Fintype B] [Finite W] (cs : CoxeterSystem M W) :
    ∃ ρ : B →₀ ℝ, ∀ i, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot i) ρ :=
  F70.Ncp.exists_openChamber cs

/-- For `ρ` in the open chamber, a root is positive iff it pairs positively with `ρ`. -/
theorem mem_positiveRoots_iff_form_pos [Fintype B] (cs : CoxeterSystem M W) {ρ : B →₀ ℝ}
    (hρ : ∀ i, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot i) ρ) {b : B →₀ ℝ} (hb : b ∈ roots cs) :
    b ∈ positiveRoots cs ↔ 0 < F16.CoxeterMatrix.geometricForm M b ρ :=
  F70.Para.mem_positiveRoots_iff_form_pos cs hρ hb

theorem roots_finite [Fintype B] [Finite W] (cs : CoxeterSystem M W) : (roots cs).Finite :=
  F70.Ncp.roots_finite cs

end F73.RootApi
