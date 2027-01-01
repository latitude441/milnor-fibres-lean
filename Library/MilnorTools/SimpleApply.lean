/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NonnegOfRay

@[expose] public section

/-!
# Period maps when all nodes are orthogonal, and in rank one

HAND PROOF. (1) Let all bonds be `2`. The group acts by all changes of signs of the coordinates (`signs`, `all_signs`), the Coxeter element is `-1`, and `h = 2`. The labels are the roots `±α_i`, and two of them are compatible exactly if their scalar product is `0` (`compat_iff`). So the coordinates of the charts are scalar products with the simple roots.
(2) So the tropical space is `ℝⁿ` (`TH`), its square is `ℂⁿ` (`TC`), and the subset `S` of the statement is the set of the points without a coordinate `0` (`CS_two`). The regular points are described in the same way, and two of them are in one orbit exactly if they have the same squares of coordinates (`orb_two`).
(3) `per_two`: each function `∑ a_j z_j²` is a solution. The map `z ↦ (a_j z_j²)`, all `a_j ≠ 0`, is a homeomorphism from the orbit space to `S`, so it is a period map. `holForm_bondsTwo` uses it for the holomorphic form.
(4) Rank one: each map `z ↦ c z²` is a period map (`per_rankOne`), and there is no other (`per_rankOne_unique`). The quotient of a period map by `z²` is locally constant, and the set of the regular points is connected.

FIDELITY. This is a support file. It states no printed result of the paper. The groups are products of groups of order two; the level is one.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace HOLA1

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance high] Finset.decidableDforallFinset

def UNIT_HOLA1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    (Fintype.card B = 1 → HolForm cs χ) ∧
    (Fintype.card B = 1 →
      (∀ c : ℂ, c ≠ 0 → ∃ Φ : Orb cs ≃ₜ CS χ, IsPer cs χ Φ ∧ ∀ (e : Reg cs) (α : CLHALF.Idx χ) (i : B), wm χ α (Φ (oc cs e)).1 i = (α.1.1 i i : ℂ) * (c * vc cs e.1 i ^ 2)) ∧
      ∀ Φ : Orb cs ≃ₜ CS χ, IsPer cs χ Φ → ∃ c : ℂ, c ≠ 0 ∧ ∀ (e : Reg cs) (α : CLHALF.Idx χ) (i : B), wm χ α (Φ (oc cs e)).1 i = (α.1.1 i i : ℂ) * (c * vc cs e.1 i ^ 2)) ∧
    ((∀ i j, i ≠ j → M i j = 2) →
      HolForm cs χ ∧ ∀ a : B → ℂ, (∀ j, a j ≠ 0) →
        ∃ Φ : Orb cs ≃ₜ CS χ, IsPer cs χ Φ ∧ ∀ (e : Reg cs) (α : CLHALF.Idx χ) (i : B), wm χ α (Φ (oc cs e)).1 i = ∑ j, (α.1.1 i j : ℂ) * (a j * vc cs e.1 j ^ 2))

section Geo

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (h2 : ∀ i j, i ≠ j → M i j = 2)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem sr (i j : B) : (simpleRoot i : B →₀ ℝ) j = if i = j then 1 else 0 := by
  simp [simpleRoot, Finsupp.single_apply]

include h2 in
theorem form_simple (i : B) (v : B →₀ ℝ) : F16.CoxeterMatrix.geometricForm M (simpleRoot i) v = v i := by
  rw [form_sum, Finset.sum_eq_single i]
  · rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, M.diagonal]; simp
  · intro j _ hj
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h2 i j (Ne.symm hj)]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

include h2 in
theorem simple_apply (i : B) (v : B →₀ ℝ) (j : B) : σ (cs.simple i) v j = if i = j then -v j else v j := by
  rw [F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, form_simple h2, Finsupp.sub_apply, Finsupp.smul_apply, sr]
  split_ifs with h
  · subst h; simp; ring
  · simp

include h2 in
/-- each element of `W` changes the signs of some coordinates -/
theorem signs (g : W) : ∃ ε : B → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ v i, σ g v i = ε i * v i := by
  induction g using cs.simple_induction_left with
  | one => exact ⟨fun _ => 1, fun _ => Or.inl rfl, fun v i => by rw [map_one, one_mul]; rfl⟩
  | mul_simple_left g i ih =>
    obtain ⟨ε, h, h'⟩ := ih
    refine ⟨fun j => if i = j then -ε j else ε j, fun j => ?_, fun v j => ?_⟩
    · rcases h j with e | e <;> by_cases hj : i = j <;> simp [hj, e]
    · rw [mul_ap, simple_apply cs h2, h']
      show _ = (if i = j then -ε j else ε j) * v j
      split_ifs <;> ring

include h2 in
theorem all_signs (s : Finset B) : ∃ g : W, ∀ v i, σ g v i = if i ∈ s then -v i else v i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun v i => by rw [map_one]; simp⟩
  | insert a s ha ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨cs.simple a * g, fun v i => ?_⟩
    rw [mul_ap, simple_apply cs h2, hg]
    by_cases h : a = i
    · subst h; simp [ha]
    · simp [h, Ne.symm h]

include h2 in
theorem v0_zero (i j : B) : v0 χ i j = 0 := by
  unfold v0
  by_cases h : i = j
  · subst h; cases χ.colour i <;> simp
  · rw [h2 i j h]; simp

include h2 in
/-- the Coxeter element is `-1` -/
theorem cox (v : B →₀ ℝ) : σ (χ.prod true * χ.prod false) v = -v := by
  ext k
  rw [mul_ap]
  have hs : ∀ (b : Bool) (v : B →₀ ℝ), χ.colour k = b → σ (χ.prod b) v k = -v k := fun b v hk => by
    rw [prod_coord cs χ hk, Finset.sum_eq_zero fun l _ => by rw [v0_zero cs χ h2, zero_mul]]; ring
  cases hk : χ.colour k
  · rw [prod_other cs χ (by rw [hk]; decide), hs false v hk]; rfl
  · rw [hs true _ hk, prod_other cs χ (by rw [hk]; decide)]; rfl

include h2 in
theorem order_two (i : B) : χ.order = 2 := by
  unfold F16.Bicolouring.order
  refine orderOf_eq_prime ?_ ?_
  · refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
    rw [pow_two, mul_ap, cox cs χ h2, cox cs χ h2, neg_neg, map_one]; rfl
  · intro h
    have h1 := congrArg (fun f : B →₀ ℝ => f i) (cox cs χ h2 (simpleRoot i))
    simp only [h, map_one] at h1
    have h3 : (simpleRoot i : B →₀ ℝ) i = 1 := by rw [sr, ite_eq_left rfl]
    have h4 : (simpleRoot i : B →₀ ℝ) i = -(simpleRoot i : B →₀ ℝ) i := h1
    rw [h3] at h4; norm_num at h4

include h2 in
theorem mem_iff (y : B →₀ ℝ) : y ∈ aPos cs ↔ ∃ i, y = simpleRoot i ∨ y = -simpleRoot i := by
  constructor
  · intro h
    rcases (F16.CpfApi.mem_aPos cs y).1 h with h | ⟨i, h⟩
    · obtain ⟨g, i, rfl⟩ := h.1
      obtain ⟨ε, h1, h3⟩ := signs cs h2 g
      refine ⟨i, (h1 i).imp (fun e => ?_) fun e => ?_⟩ <;>
      · ext j
        rw [h3]
        by_cases hj : i = j
        · subst hj; simp [e]
        · simp [sr, hj]
    · exact ⟨i, Or.inr h⟩
  · rintro ⟨i, h | h⟩
    · refine (F16.CpfApi.mem_aPos cs y).2 (Or.inl ⟨⟨1, i, by rw [map_one]; exact h.symm⟩, fun j => ?_⟩)
      rw [h, sr]; split_ifs <;> norm_num
    · exact (F16.CpfApi.mem_aPos cs y).2 (Or.inr ⟨i, h⟩)

include h2 in
theorem rphi (y : B →₀ ℝ) : Rphi χ y = -y := by
  unfold Rphi
  split_ifs
  · rfl
  · rfl
  · exact cox cs χ h2 y

include h2 in
theorem winLift_id (θ : ℕ) (y : B →₀ ℝ) : F79.winLift χ θ y = y := by
  have h : σ (χ.prod true * χ.prod false)⁻¹ y = -y := by
    have h1 := congrArg (σ (χ.prod true * χ.prod false)⁻¹) (cox cs χ h2 (-y))
    rw [← mul_ap, inv_mul_cancel, map_one, neg_neg] at h1
    exact h1.symm
  unfold F79.winLift
  split_ifs
  · rfl
  · rw [h, neg_neg]

/-- the scalar product of the coordinates -/
def dot (x y : B →₀ ℝ) : ℝ := ∑ j, x j * y j

theorem dot_sr (i : B) (y : B →₀ ℝ) : dot (simpleRoot i) y = y i := by
  unfold dot; simp [sr]

theorem dot_neg (x y : B →₀ ℝ) : dot (-x) y = -dot x y := by
  unfold dot; simp

include h2 in
theorem compat_iff {a b : B →₀ ℝ} (ha : a ∈ aPos cs) : Compat χ a b ↔ dot a b = 0 := by
  have hk : ∀ (k : ℕ) (y : B →₀ ℝ), (Rphi χ)^[k] y = (-1 : ℝ) ^ k • y := fun k => by
    induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [Function.iterate_succ_apply, ih, rphi cs χ h2, pow_succ]; simp
  unfold Compat
  simp only [hk]
  constructor
  · rintro ⟨k, i, h1, h3⟩
    have hb : b i = 0 := by
      rcases neg_one_pow_eq_or ℝ k with e | e <;> simpa [e] using h3
    have : dot ((-1 : ℝ) ^ k • a) b = 0 := by rw [h1, dot_neg, dot_sr, hb, neg_zero]
    rcases neg_one_pow_eq_or ℝ k with e | e
    · simpa [e] using this
    · rw [e, neg_one_smul, dot_neg] at this; linarith
  · intro h
    obtain ⟨i, rfl | rfl⟩ := (mem_iff cs h2 a).1 ha
    · exact ⟨1, i, by simp, by rw [dot_sr] at h; simp [h]⟩
    · exact ⟨0, i, by simp, by rw [dot_neg, dot_sr] at h; simpa using h⟩

/-- the label `α_i` -/
noncomputable def pa (i : B) : Lbl cs := ⟨simpleRoot i, (mem_iff cs h2 _).2 ⟨i, Or.inl rfl⟩⟩

/-- the label `-α_i` -/
noncomputable def na (i : B) : Lbl cs := ⟨-simpleRoot i, (mem_iff cs h2 _).2 ⟨i, Or.inr rfl⟩⟩

theorem sr_self (i : B) : (simpleRoot i : B →₀ ℝ) i = 1 := by rw [sr, ite_eq_left rfl]

theorem lbl_bij : Function.Bijective (Sum.elim (pa cs h2) (na cs h2)) := by
  constructor
  · rintro (i | i) (j | j) h <;> have h1 := congrArg (fun b : Lbl cs => b.1 i) h <;> simp only [Sum.elim_inl, Sum.elim_inr, pa, na, Finsupp.neg_apply, sr, ite_true] at h1 <;>
      by_cases e : j = i <;> simp [e] at h1 ⊢ <;> exact absurd h1 (by norm_num)
  · rintro ⟨y, hy⟩
    obtain ⟨i, h | h⟩ := (mem_iff cs h2 y).1 hy
    · exact ⟨Sum.inl i, Subtype.ext h.symm⟩
    · exact ⟨Sum.inr i, Subtype.ext h.symm⟩

include h2 in
theorem lbl_sum {X : Type} [AddCommMonoid X] (F : Lbl cs → X) : ∑ b, F b = ∑ j, (F (pa cs h2 j) + F (na cs h2 j)) := by
  rw [← (Equiv.ofBijective _ (lbl_bij cs h2)).sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl

/-- the matrix of a list -/
def Cm (c : B → B →₀ ℝ) : Matrix B B ℝ := Matrix.of fun i j => c i j

/-- the global coordinates of a tropical point -/
noncomputable def tc (φ : Lbl cs → ℝ) (j : B) : ℝ := ∑ b : Lbl cs, b.1 j * φ b

include h2

/-- two labels with a common place are equal or opposite -/
theorem lbl_eq {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : dot a b ≠ 0) : a = b ∨ a = -b := by
  obtain ⟨i, rfl | rfl⟩ := (mem_iff cs h2 a).1 ha <;> obtain ⟨j, rfl | rfl⟩ := (mem_iff cs h2 b).1 hb <;>
  · have e : j = i := by
      by_contra e
      apply h
      simp [dot_neg, dot_sr, sr, e]
    subst e; simp

theorem dot_self {a : B →₀ ℝ} (ha : a ∈ aPos cs) : dot a a = 1 := by
  obtain ⟨i, rfl | rfl⟩ := (mem_iff cs h2 a).1 ha <;> simp [dot_neg, dot_sr, sr]

theorem list_orth {c : B → B →₀ ℝ} (hc : Lists χ c) (i j : B) : dot (c i) (c j) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; exact dot_self cs h2 (mem_ap cs χ hc i)
  · refine (compat_iff cs χ h2 (mem_ap cs χ hc i)).1 ?_
    exact ((F16.CpfApi.mem_gammaC_iff χ _).1 hc.2.1).2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) fun e => h (hc.1 e)

theorem Cm_mul {c : B → B →₀ ℝ} (hc : Lists χ c) : Cm c * (Cm c).transpose = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← list_orth cs χ h2 hc i j]; rfl

theorem Cm_mul' {c : B → B →₀ ℝ} (hc : Lists χ c) : (Cm c).transpose * Cm c = 1 := mul_eq_one_comm.1 (Cm_mul cs χ h2 hc)

/-- the numbers `G_ab` of the charts are the scalar products -/
theorem col_two {c : B → B →₀ ℝ} (hc : Lists χ c) (y : B →₀ ℝ) (i : B) : col cs χ c y i = dot (c i) y := by
  have hex : ∃ g : B → ℝ, y = ∑ i, g i • F79.winLift χ (levIdx χ y + 1) (c i) := by
    refine ⟨fun i => dot (c i) y, ?_⟩
    simp only [winLift_id cs χ h2]
    ext j
    have h1 := congrFun (congrArg (fun A : Matrix B B ℝ => A.mulVec y) (Cm_mul' cs χ h2 hc)) j
    simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h1
    rw [Finsupp.finsetSum_apply, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]; rfl
  unfold col
  rw [dite_eq_left hex]
  have h3 := hex.choose_spec
  simp only [winLift_id cs χ h2] at h3
  set g := hex.choose
  conv_rhs => rw [h3]
  unfold dot
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · have h4 := list_orth cs χ h2 hc i i
    rw [ite_eq_left rfl] at h4; unfold dot at h4
    calc g i = g i * ∑ j, c i j * c i j := by rw [h4, mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  · intro k _ hk
    have h4 := list_orth cs χ h2 hc i k
    rw [ite_eq_right (Ne.symm hk)] at h4; unfold dot at h4
    calc _ = g k * ∑ j, c i j * c k j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h4, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem q_two {c : B → B →₀ ℝ} (hc : Lists χ c) (φ : Lbl cs → ℝ) (i : B) : q χ c φ i = ∑ j, c i j * tc cs φ j := by
  show ∑ b : Lbl cs, col cs χ c b.1 i * φ b = _
  simp only [col_two cs χ h2 hc, dot, tc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring

theorem tc_two (φ : Lbl cs → ℝ) (j : B) : tc cs φ j = φ (pa cs h2 j) - φ (na cs h2 j) := by
  unfold tc
  rw [lbl_sum cs h2, Finset.sum_eq_single j]
  · simp only [pa, na, Finsupp.neg_apply, sr_self]; ring
  · intro k _ hk; simp only [pa, na, Finsupp.neg_apply, sr, ite_eq_right hk]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the tropical point with given global coordinates -/
noncomputable def ti (t : B → ℝ) : Lbl cs → ℝ := fun b => max (∑ j, b.1 j * t j) 0

theorem ti_pa (t : B → ℝ) (i : B) : ti cs t (pa cs h2 i) = max (t i) 0 := by
  unfold ti pa; simp [sr]

theorem ti_na (t : B → ℝ) (i : B) : ti cs t (na cs h2 i) = max (-t i) 0 := by
  unfold ti na; simp [sr]

theorem ti_mem (t : B → ℝ) : ti cs t ∈ TT χ := by
  refine ⟨fun b => le_max_right _ _, fun a b ha hb hne => (compat_iff cs χ h2 a.2).2 ?_⟩
  by_contra h
  rcases lbl_eq cs h2 a.2 b.2 h with e | e
  · exact hne (Subtype.ext e)
  · unfold ti at ha hb
    have h1 : ∑ j, a.1 j * t j = -∑ j, b.1 j * t j := by rw [e, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by simp
    rw [h1] at ha
    rcases le_total 0 (∑ j, b.1 j * t j) with h | h
    · exact ha (max_eq_right (by linarith))
    · exact hb (max_eq_right h)

theorem tc_ti (t : B → ℝ) : tc cs (ti cs t) = t := by
  funext j
  rw [tc_two cs h2, ti_pa cs h2, ti_na cs h2]
  rcases le_total 0 (t j) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem ti_tc {φ : Lbl cs → ℝ} (hφ : φ ∈ TT χ) : ti cs (tc cs φ) = φ := by
  have hz : ∀ i, φ (pa cs h2 i) = 0 ∨ φ (na cs h2 i) = 0 := fun i => by
    by_contra h
    push Not at h
    have h1 := (compat_iff cs χ h2 (pa cs h2 i).2).1 (hφ.2 _ _ h.1 h.2 fun e => by simpa using (lbl_bij cs h2).1 (a₁ := Sum.inl i) (a₂ := Sum.inr i) e)
    simp [pa, na, dot_sr, sr] at h1
  funext b
  obtain ⟨i | i, rfl⟩ := (lbl_bij cs h2).2 b
  · show ti cs _ (pa cs h2 i) = φ (pa cs h2 i)
    rw [ti_pa cs h2, tc_two cs h2]
    rcases hz i with h | h
    · rw [h]; exact max_eq_right (by linarith [hφ.1 (na cs h2 i)])
    · rw [h, sub_zero]; exact max_eq_left (hφ.1 _)
  · show ti cs _ (na cs h2 i) = φ (na cs h2 i)
    rw [ti_na cs h2, tc_two cs h2]
    rcases hz i with h | h
    · rw [h]; exact (max_eq_left (by linarith [hφ.1 (na cs h2 i)])).trans (by ring)
    · rw [h, sub_zero]; exact max_eq_right (by linarith [hφ.1 (pa cs h2 i)])

/-- the space of the tropical points is `ℝ^B` -/
noncomputable def TH : TT χ ≃ₜ (B → ℝ) where
  toFun φ := tc cs φ.1
  invFun t := ⟨ti cs t, ti_mem cs χ h2 t⟩
  left_inv φ := Subtype.ext (ti_tc cs χ h2 φ.2)
  right_inv t := tc_ti cs h2 t
  continuous_toFun := by unfold tc; exact continuous_pi fun j => continuous_finsetSum _ fun b _ => continuous_const.mul ((continuous_apply b).comp continuous_subtype_val)
  continuous_invFun := by unfold ti; exact Continuous.subtype_mk (continuous_pi fun b => (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).max continuous_const) _

/-- the space `X × X` is `ℂ^B` -/
noncomputable def TC : (TT χ × TT χ) ≃ₜ (B → ℂ) := ((TH cs χ h2).prodCongr (TH cs χ h2)).trans cxH

/-- a chart in the global coordinates -/
theorem wm_two (α : CLHALF.Idx χ) (z : TT χ × TT χ) (i : B) : wm χ α z i = ∑ j, (α.1.1 i j : ℂ) * TC cs χ h2 z j := by
  show ((q χ α.1.1 z.1.1 i : ℝ) : ℂ) + ((q (QGFan.op χ) α.1.1 z.2.1 i : ℝ) : ℂ) * Complex.I = _
  rw [q_two cs χ h2 α.1.2, q_two cs (QGFan.op χ) h2 ((lists_op cs χ).2 α.1.2)]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ = _ * ((tc cs z.1.1 j : ℂ) + (tc cs z.2.1 j : ℂ) * Complex.I)
  ring

theorem list_of {s : B → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) : Lists χ fun i => s i • (simpleRoot i : B →₀ ℝ) := by
  have hm : ∀ i, s i • (simpleRoot i : B →₀ ℝ) ∈ aPos cs := fun i => (mem_iff cs h2 _).2 ⟨i, (hs i).imp (fun e => by rw [e, one_smul]) fun e => by rw [e, neg_one_smul]⟩
  have hn : ∀ i, s i ≠ 0 := fun i => by rcases hs i with e | e <;> rw [e] <;> norm_num
  have hd : ∀ i j, dot (s i • (simpleRoot i : B →₀ ℝ)) (s j • (simpleRoot j : B →₀ ℝ)) = if i = j then 1 else 0 := fun i j => by
    split_ifs with h
    · subst h; exact dot_self cs h2 (hm i)
    · unfold dot; exact Finset.sum_eq_zero fun k _ => by
        simp only [Finsupp.smul_apply, sr, smul_eq_mul]
        by_cases e : i = k
        · subst e; simp [Ne.symm h]
        · simp [e]
  refine ⟨fun i j h => ?_, (F16.CpfApi.mem_gammaC_iff χ _).2 ⟨fun x hx => ?_, fun x hx y hy hne => ?_⟩, fun D hD hsub => hsub.antisymm fun y hy => ?_⟩
  · by_contra e
    have h1 := hd i j
    have h3 : s i • (simpleRoot i : B →₀ ℝ) = s j • (simpleRoot j : B →₀ ℝ) := h
    rw [← h3, dot_self cs h2 (hm i), ite_eq_right e] at h1
    exact one_ne_zero h1
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hm i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact (compat_iff cs χ h2 (hm i)).2 (by rw [hd, ite_eq_right]; rintro rfl; exact hne rfl)
  · have hD' := (F16.CpfApi.mem_gammaC_iff χ _).1 hD
    obtain ⟨i, hi⟩ := (mem_iff cs h2 y).1 (hD'.1 hy)
    have hy' : dot (s i • (simpleRoot i : B →₀ ℝ)) y ≠ 0 := by
      have : dot (s i • (simpleRoot i : B →₀ ℝ)) y = s i * y i := by unfold dot; simp [sr]
      rw [this]
      rcases hi with rfl | rfl <;> simp [sr, hn i]
    by_contra hc
    have hin : s i • (simpleRoot i : B →₀ ℝ) ∈ Finset.univ.image fun i => s i • (simpleRoot i : B →₀ ℝ) := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    exact hy' ((compat_iff cs χ h2 (hm i)).1 (hD'.2 _ (hsub hin) _ hy fun e => hc (e ▸ hin)))

theorem Hhalf_or {z : ℂ} (hz : z ≠ 0) : z ∈ Hhalf ∨ -z ∈ Hhalf := by
  have h : ∀ w : ℂ, w ∈ Hhalf ↔ 0 < w.im ∨ w.im = 0 ∧ 0 < w.re := fun w => by
    conv_lhs => rw [← Complex.re_add_im w]
    exact mem_Hhalf _ _
  rw [h, h, Complex.neg_im, Complex.neg_re]
  rcases lt_trichotomy z.im 0 with h1 | h1 | h1
  · right; left; linarith
  · rcases lt_trichotomy z.re 0 with h3 | h3 | h3
    · right; right; exact ⟨by linarith, by linarith⟩
    · exact absurd (Complex.ext h3 h1) hz
    · left; right; exact ⟨h1, h3⟩
  · left; left; exact h1

/-- **the space `S` is the set of the points with no global coordinate 0** -/
theorem CS_two (z : TT χ × TT χ) : z ∈ CS χ ↔ ∀ j, TC cs χ h2 z j ≠ 0 := by
  have hq : ∀ {c : B → B →₀ ℝ}, Lists χ c → ∀ i, ((q χ c z.1.1 i : ℂ) + (q χ c z.2.1 i : ℂ) * Complex.I) = ∑ j, (c i j : ℂ) * TC cs χ h2 z j := fun hc i => by
    rw [q_two cs χ h2 hc, q_two cs χ h2 hc]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = _ * ((tc cs z.1.1 j : ℂ) + (tc cs z.2.1 j : ℂ) * Complex.I)
    ring
  constructor
  · rintro ⟨c, hc, h⟩ j h0
    have h1 := congrFun (congrFun (Cm_mul' cs χ h2 hc) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1]; exact one_ne_zero)
    have hi' : c i j ≠ 0 := fun e => hi (by show c i j * c i j = 0; rw [e, zero_mul])
    have h3 := h i
    rw [hq hc, Finset.sum_eq_zero] at h3
    · exact h3.1 rfl
    · intro k _
      by_cases hk : k = j
      · rw [hk, h0, mul_zero]
      · have : c i k = 0 := by
          obtain ⟨m, hm | hm⟩ := (mem_iff cs h2 _).1 (mem_ap cs χ hc i) <;>
          · rw [hm] at hi' ⊢
            have : m = j := by by_contra e; exact hi' (by simp [sr, e])
            subst this; simp [sr, Ne.symm hk]
        rw [this]; simp
  · intro h
    have hs : ∀ j, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (s : ℂ) * TC cs χ h2 z j ∈ Hhalf := fun j => by
      rcases Hhalf_or h2 (h j) with e | e
      · exact ⟨1, Or.inl rfl, by simpa using e⟩
      · exact ⟨-1, Or.inr rfl, by simpa using e⟩
    choose s hs1 hs2 using hs
    refine ⟨_, list_of cs χ h2 hs1, fun i => ?_⟩
    rw [hq (list_of cs χ h2 hs1), Finset.sum_eq_single i]
    · simpa [sr] using hs2 i
    · intro k _ hk; simp [sr, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem vc_smul (g : W) {ε : B → ℝ} (hg : ∀ v i, σ g v i = ε i * v i) (e : VC cs) (i : B) : vc cs (g • e) i = (ε i : ℂ) * vc cs e i := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [smul_toVC]
  show ((σ g v.1 i : ℝ) : ℂ) + ((σ g v.2 i : ℝ) : ℂ) * Complex.I = _ * ((v.1 i : ℂ) + (v.2 i : ℂ) * Complex.I)
  rw [hg, hg]; push_cast; ring

theorem reg_two (e : VC cs) : e ∈ Reg cs ↔ ∀ i, vc cs e i ≠ 0 := by
  constructor
  · intro h i h0
    refine h _ (cs.isReflection_simple i) ((vcH cs).injective (funext fun j => ?_))
    have hg : ∀ (v : B →₀ ℝ) j, σ (cs.simple i) v j = (if i = j then -1 else 1) * v j := fun v j => by rw [simple_apply cs h2]; split_ifs <;> ring
    rw [vcH_apply, vcH_apply, vc_smul cs h2 _ hg]
    by_cases hj : i = j
    · subst hj; rw [h0, mul_zero]
    · rw [ite_eq_right hj]; simp
  · rintro h t ⟨g, i, rfl⟩ he
    obtain ⟨ε, h1, h3⟩ := signs cs h2 g
    have h4 : vc cs (cs.simple i • g⁻¹ • e) i = vc cs (g⁻¹ • e) i := by
      have := congrArg (fun x => vc cs (g⁻¹ • x) i) he
      simpa only [mul_smul, inv_smul_smul] using this
    obtain ⟨ε', h1', h3'⟩ := signs cs h2 g⁻¹
    have hg : ∀ (v : B →₀ ℝ) j, σ (cs.simple i) v j = (if i = j then -1 else 1) * v j := fun v j => by rw [simple_apply cs h2]; split_ifs <;> ring
    rw [vc_smul cs h2 _ hg, vc_smul cs h2 _ h3', ite_eq_left rfl] at h4
    have h5 : (ε' i : ℂ) * vc cs e i ≠ 0 := mul_ne_zero (by rcases h1' i with e | e <;> rw [e] <;> norm_num) (h i)
    apply h5
    push_cast at h4
    linear_combination (-1 / 2 : ℂ) * h4

theorem orb_two (e e' : Reg cs) : oc cs e = oc cs e' ↔ ∀ i, vc cs e.1 i ^ 2 = vc cs e'.1 i ^ 2 := by
  classical
  rw [oc_eq]
  constructor
  · rintro ⟨g, hg⟩ i
    obtain ⟨ε, h1, h3⟩ := signs cs h2 g
    rw [← hg, vc_smul cs h2 g h3]
    rcases h1 i with e | e <;> rw [e] <;> push_cast <;> ring
  · intro h
    obtain ⟨g, hg⟩ := all_signs cs h2 (Finset.univ.filter fun i => vc cs e.1 i ≠ vc cs e'.1 i)
    refine ⟨g, (vcH cs).injective (funext fun i => ?_)⟩
    have hg' : ∀ (v : B →₀ ℝ) j, σ g v j = (if vc cs e.1 j ≠ vc cs e'.1 j then -1 else 1) * v j := fun v j => by
      rw [hg]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> ring
    rw [vcH_apply, vcH_apply, vc_smul cs h2 g hg']
    split_ifs with hi
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h i) with h4 | h4
      · exact absurd h4 hi
      · rw [h4]; push_cast; ring
    · push Not at hi; rw [hi]; push_cast; ring

theorem pr_two (i : B) (z : B → ℂ) : pr M (simpleRoot i) z = z i := by
  rw [pr_apply, Finset.sum_eq_single i]
  · rw [form_simple h2, sr_self]; simp
  · intro j _ hj; rw [form_simple h2, sr, ite_eq_right hj]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem hasF (a : B → ℂ) (z : B → ℂ) : HasFDerivAt (fun z : B → ℂ => ∑ j, a j * z j ^ 2) (∑ j, (2 * a j * z j) • (ContinuousLinearMap.proj j : (B → ℂ) →L[ℂ] ℂ)) z := by
  refine HasFDerivAt.fun_sum fun j _ => ?_
  have h1 : HasFDerivAt (fun z : B → ℂ => z j) (ContinuousLinearMap.proj j : (B → ℂ) →L[ℂ] ℂ) z := (ContinuousLinearMap.proj j : (B → ℂ) →L[ℂ] ℂ).hasFDerivAt
  have h3 := (h1.pow 2).const_mul (a j)
  refine h3.congr_fderiv ?_
  ext w; simp; ring

theorem fd (a z w : B → ℂ) : fderiv ℂ (fun z : B → ℂ => ∑ j, a j * z j ^ 2) z w = ∑ j, 2 * a j * z j * w j := by
  rw [(hasF h2 a z).fderiv]; simp

/-- each combination of the squares of the coordinates is a solution -/
theorem sol_two (a : B → ℂ) {z₀ : B → ℂ} (hz : ∀ i, z₀ i ≠ 0) : IsSol cs χ (fun z => ∑ j, a j * z j ^ 2) z₀ := by
  refine ⟨?_, ?_⟩
  · exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (((ContinuousLinearMap.proj j : (B → ℂ) →L[ℂ] ℂ).analyticAt z₀).pow 2)
  · have hev : ∀ᶠ z in 𝓝 z₀, ∀ i, z i ≠ 0 := eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually_ne (hz i)
    filter_upwards [hev] with z hz'
    constructor
    · intro ξ η
      have h1 : (fun w => fderiv ℂ (fun z : B → ℂ => ∑ j, a j * z j ^ 2) w η) = fun w => (∑ j, (2 * a j * η j) • (ContinuousLinearMap.proj j : (B → ℂ) →L[ℂ] ℂ)) w := by
        funext w; rw [fd h2]; simp; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, ContinuousLinearMap.fderiv, lbl_sum cs h2]
      simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp : IsNonneg (pa cs h2 j).1 := fun k => by show 0 ≤ (simpleRoot j : B →₀ ℝ) k; rw [sr]; split_ifs <;> norm_num
      have hn : ¬ IsNonneg (na cs h2 j).1 := fun h => by
        have h3 : 0 ≤ (-simpleRoot j : B →₀ ℝ) j := h j
        rw [Finsupp.neg_apply, sr_self] at h3; linarith
      rw [ite_eq_left hp, ite_eq_right hn, add_zero, fd h2]
      show _ = pr M (simpleRoot j) ξ * pr M (simpleRoot j) η / pr M (simpleRoot j) z * _
      rw [pr_two h2, pr_two h2, pr_two h2, Finset.sum_eq_single j]
      · have : cv (pa cs h2 j).1 j = 1 := by show (((simpleRoot j : B →₀ ℝ) j : ℝ) : ℂ) = 1; rw [sr_self]; norm_num
        rw [this]; have := hz' j; field_simp
      · intro k _ hk
        have : cv (pa cs h2 j).1 k = 0 := by show (((simpleRoot j : B →₀ ℝ) k : ℝ) : ℂ) = 0; rw [sr, ite_eq_right (Ne.symm hk)]; norm_num
        rw [this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [fd h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [order_two cs χ h2 j]; push_cast; ring

/-- the map `z ↦ (a_j z_j²)_j` to `X × X` -/
noncomputable def Ps (a : B → ℂ) (e : VC cs) : TT χ × TT χ := (TC cs χ h2).symm fun j => a j * vc cs e j ^ 2

theorem TC_Ps (a : B → ℂ) (e : VC cs) (j : B) : TC cs χ h2 (Ps cs χ h2 a e) j = a j * vc cs e j ^ 2 := by
  unfold Ps; rw [Homeomorph.apply_symm_apply]

theorem Ps_reg {a : B → ℂ} (ha : ∀ j, a j ≠ 0) (e : VC cs) : Ps cs χ h2 a e ∈ CS χ ↔ e ∈ Reg cs := by
  rw [CS_two cs χ h2, reg_two cs h2]
  refine forall_congr' fun j => ?_
  rw [TC_Ps]; simp [ha j]

theorem Ps_quot {a : B → ℂ} (ha : ∀ j, a j ≠ 0) : IsOpenQuotientMap (Ps cs χ h2 a) := by
  have h1 : IsOpenQuotientMap (Pi.map fun (j : B) (x : ℂ) => a j * x ^ 2) :=
    IsOpenQuotientMap.piMap fun j => (Homeomorph.mulLeft₀ (a j) (ha j)).isOpenQuotientMap.comp (Complex.isOpenQuotientMap_pow 2)
  exact (TC cs χ h2).symm.isOpenQuotientMap.comp (h1.comp (vcH cs).isOpenQuotientMap)

/-- the map as a homeomorphism of the orbit space to `S` -/
theorem Ps_homeo {a : B → ℂ} (ha : ∀ j, a j ≠ 0) : ∃ Φ : Orb cs ≃ₜ CS χ, ∀ e : Reg cs, (Φ (oc cs e)).1 = Ps cs χ h2 a e.1 := by
  have hq0 := (Ps_quot cs χ h2 ha).isQuotientMap
  have hopen : IsOpen (CS χ) := by
    have h : CS χ = Ps cs χ h2 a '' Reg cs := by
      ext z
      constructor
      · intro hz
        obtain ⟨e, rfl⟩ := hq0.surjective z
        exact ⟨e, (Ps_reg cs χ h2 ha e).1 hz, rfl⟩
      · rintro ⟨e, he, rfl⟩; exact (Ps_reg cs χ h2 ha e).2 he
    rw [h]; exact (Ps_quot cs χ h2 ha).isOpenMap _ (isOpen_reg cs)
  have hpre : Ps cs χ h2 a ⁻¹' CS χ = Reg cs := by ext e; exact Ps_reg cs χ h2 ha e
  have h5 : Topology.IsQuotientMap ((CS χ).restrictPreimage (Ps cs χ h2 a)) := hq0.restrictPreimage_isOpen hopen
  let f0 : Reg cs → CS χ := fun e => ⟨Ps cs χ h2 a e.1, (Ps_reg cs χ h2 ha e.1).2 e.2⟩
  have hf0 : Topology.IsQuotientMap f0 := by
    have h6 : f0 = (CS χ).restrictPreimage (Ps cs χ h2 a) ∘ Homeomorph.setCongr hpre.symm := rfl
    rw [h6]
    exact h5.comp (Homeomorph.setCongr hpre.symm).isQuotientMap
  have hrel : ∀ x y : Reg cs, f0 x = f0 y ↔ oc cs x = oc cs y := fun x y => by
    rw [orb_two cs h2, Subtype.ext_iff, ← (TC cs χ h2).injective.eq_iff, funext_iff]
    refine forall_congr' fun j => ?_
    show TC cs χ h2 (Ps cs χ h2 a x.1) j = TC cs χ h2 (Ps cs χ h2 a y.1) j ↔ _
    rw [TC_Ps, TC_Ps]
    exact ⟨fun h => mul_left_cancel₀ (ha j) h, fun h => by rw [h]⟩
  let F0 : Orb cs → CS χ := Quotient.lift f0 fun a b h => (hrel a b).2 (Quotient.sound h)
  have hinj : Function.Injective F0 := fun x y h => by
    obtain ⟨a, rfl⟩ := oc_surj cs x
    obtain ⟨b, rfl⟩ := oc_surj cs y
    exact (hrel a b).1 h
  have hquot : Topology.IsQuotientMap F0 := Topology.IsQuotientMap.of_comp (oc_cont cs) ((oc_quot cs).isQuotientMap.continuous_iff.2 hf0.continuous) hf0
  exact ⟨(Equiv.ofBijective F0 ⟨hinj, hquot.surjective⟩).toHomeomorphOfIsInducing ⟨by
    refine le_antisymm hquot.continuous.le_induced fun U hU => ?_
    exact ⟨F0 '' U, hquot.isOpen_preimage.1 (by rwa [Set.preimage_image_eq _ hinj]), Set.preimage_image_eq _ hinj⟩⟩, fun e => rfl⟩

/-- **All bonds 2**: for all nonzero numbers `a_j` the map `z ↦ (a_j z_j²)_j` is a period map. -/
theorem per_two {a : B → ℂ} (ha : ∀ j, a j ≠ 0) :
    ∃ Φ : Orb cs ≃ₜ CS χ, IsPer cs χ Φ ∧ ∀ (e : Reg cs) (α : CLHALF.Idx χ) (i : B), wm χ α (Φ (oc cs e)).1 i = ∑ j, (α.1.1 i j : ℂ) * (a j * vc cs e.1 j ^ 2) := by
  obtain ⟨Φ, hΦ⟩ := Ps_homeo cs χ h2 ha
  have hw : ∀ (e : Reg cs) (α : CLHALF.Idx χ) (i : B), wm χ α (Φ (oc cs e)).1 i = ∑ j, (α.1.1 i j : ℂ) * (a j * vc cs e.1 j ^ 2) := fun e α i => by
    rw [hΦ, wm_two cs χ h2]; exact Finset.sum_congr rfl fun j _ => by rw [TC_Ps]
  refine ⟨Φ, fun e α _ => ?_, hw⟩
  have hz := (reg_two cs h2 e.1).1 e.2
  let A : B → B → ℂ := fun i j => (α.1.1 i j : ℂ) * a j
  let G : (B → ℂ) → B → ℂ := fun z i => ∑ j, A i j * z j ^ 2
  have hS : ∀ i, IsSol cs χ (fun z => G z i) (vc cs e.1) := fun i => sol_two cs χ h2 (A i) hz
  have hfd : ∀ w i, fderiv ℂ G (vc cs e.1) w i = ∑ j, 2 * A i j * vc cs e.1 j * w j := fun w i => by
    rw [fd_coord (fun i => (hS i).1.differentiableAt), fd h2]
  have hinj : Function.Injective (fderiv ℂ G (vc cs e.1)).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun w hw0 => funext fun k => ?_
    have h1 : ∀ i, ∑ j, 2 * A i j * vc cs e.1 j * w j = 0 := fun i => by rw [← hfd]; exact congrFun hw0 i
    have h3 : ∑ i, (α.1.1 i k : ℂ) * ∑ j, 2 * A i j * vc cs e.1 j * w j = 0 := Finset.sum_eq_zero fun i _ => by rw [h1, mul_zero]
    have h4 : ∀ j, ∑ i, (α.1.1 i k : ℂ) * (α.1.1 i j : ℂ) = if k = j then 1 else 0 := fun j => by
      have h5 := congrFun (congrFun (Cm_mul' cs χ h2 α.1.2) k) j
      rw [Matrix.mul_apply, Matrix.one_apply] at h5
      have h6 : ∑ i, α.1.1 i k * α.1.1 i j = if k = j then 1 else 0 := h5
      have h7 := congrArg (fun r : ℝ => (r : ℂ)) h6
      push_cast at h7; exact h7.trans (by split_ifs <;> simp)
    simp only [Finset.mul_sum] at h3
    rw [Finset.sum_comm] at h3
    have h8 : ∀ j, ∑ i, (α.1.1 i k : ℂ) * (2 * A i j * vc cs e.1 j * w j) = (if k = j then 1 else 0) * (2 * a j * vc cs e.1 j * w j) := fun j => by
      rw [← h4, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by show _ * (2 * ((α.1.1 i j : ℂ) * a j) * _ * _) = _; ring
    simp only [h8, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h3
    have h9 : 2 * a k * vc cs e.1 k ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ha k)) (hz k)
    exact (mul_eq_zero.1 h3).resolve_left h9
  have hinv : (fderiv ℂ G (vc cs e.1)).IsInvertible := by
    refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
    ext w; rfl
  refine ⟨G, Eventually.of_forall fun e' => funext fun i => ?_, hS, hinv, fun f hf => sol_span cs χ (fun u hu => ?_) hf hS hinv⟩
  · rw [hw]; exact Finset.sum_congr rfl fun j _ => by show _ = (α.1.1 i j : ℂ) * a j * _; ring
  · obtain ⟨j, h | h⟩ := (mem_iff cs h2 u.1).1 u.2
    · rw [h, pr_two h2]; exact hz j
    · have h3 : 0 ≤ u.1 j := hu j
      rw [h, Finsupp.neg_apply, sr_self] at h3; linarith

end Geo

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- **All bonds 2** (the group is a product of groups of order 2, of any rank): the holomorphic form holds. -/
theorem holForm_bondsTwo (h2 : ∀ i j, i ≠ j → M i j = 2) : HolForm cs χ := by
  obtain ⟨Φ, h, -⟩ := per_two cs χ h2 (a := fun _ => 1) fun _ => one_ne_zero
  exact ⟨Φ, h⟩

/-- **HOLA1**, with the map: for one simple reflection and each `c ≠ 0` there is a period map that is `z ↦ c z²` in the chart of the cluster `{α}`, and `z ↦ -c z²` in the chart of the cluster `{-α}`. -/
theorem per_rankOne (h1 : Fintype.card B = 1) {c : ℂ} (hc : c ≠ 0) :
    ∃ Φ : Orb cs ≃ₜ CS χ, IsPer cs χ Φ ∧ ∀ (e : Reg cs) (α : CLHALF.Idx χ) (i : B), wm χ α (Φ (oc cs e)).1 i = (α.1.1 i i : ℂ) * (c * vc cs e.1 i ^ 2) := by
  have hs : ∀ i j : B, i = j := fun i j => Fintype.card_le_one_iff.1 h1.le i j
  obtain ⟨Φ, h, h'⟩ := per_two cs χ (fun i j hij => absurd (hs i j) hij) (a := fun _ => c) fun _ => hc
  refine ⟨Φ, h, fun e α i => ?_⟩
  rw [h', Finset.sum_eq_single i (fun j _ hj => absurd (hs j i) hj) fun h => absurd (Finset.mem_univ _) h]

/-- **HOLA1**: the holomorphic form for one simple reflection. -/
theorem holForm_rankOne (h1 : Fintype.card B = 1) : HolForm cs χ := by
  obtain ⟨Φ, h, -⟩ := per_rankOne cs χ h1 one_ne_zero
  exact ⟨Φ, h⟩

/-- the regular points are connected -/
theorem reg_conn (h2 : ∀ i j, i ≠ j → M i j = 2) : IsPreconnected (Reg cs) := by
  have h1 : IsPreconnected (Set.univ.pi fun _ : B => ({0}ᶜ : Set ℂ)) :=
    isPreconnected_univ_pi fun _ => (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0).isPreconnected
  have h3 : Reg cs = (vcH cs).symm '' (Set.univ.pi fun _ : B => ({0}ᶜ : Set ℂ)) := by
    rw [Homeomorph.image_symm]
    ext e
    rw [reg_two cs h2]
    simp [Set.mem_pi, vcH_apply]
  rw [h3]
  exact h1.image _ (vcH cs).symm.continuous.continuousOn

/-- **HOLA1**, uniqueness: for one simple reflection each period map is one of these maps. -/
theorem per_rankOne_unique (h1 : Fintype.card B = 1) {Φ : Orb cs ≃ₜ CS χ} (hΦ : IsPer cs χ Φ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (e : Reg cs) (α : CLHALF.Idx χ) (i : B), wm χ α (Φ (oc cs e)).1 i = (α.1.1 i i : ℂ) * (c * vc cs e.1 i ^ 2) := by
  have hs : ∀ i j : B, i = j := fun i j => Fintype.card_le_one_iff.1 h1.le i j
  have h2 : ∀ i j, i ≠ j → M i j = 2 := fun i j hij => absurd (hs i j) hij
  obtain ⟨b⟩ : Nonempty B := Fintype.card_pos_iff.1 (by omega)
  have hM : IsIrreducible M := ⟨⟨b⟩, { preconnected := fun i j => by rw [hs i j], nonempty := ⟨b⟩ }⟩
  have hsum : ∀ f : B → ℂ, ∑ j, f j = f b := fun f => Finset.sum_eq_single b (fun j _ hj => absurd (hs j b) hj) fun h => absurd (Finset.mem_univ _) h
  obtain ⟨Φ0, h0, h0'⟩ := per_rankOne cs χ h1 one_ne_zero
  have hcb : ∀ α : CLHALF.Idx χ, (α.1.1 b b : ℂ) ≠ 0 := fun α h => by
    have h3 := list_orth cs χ h2 α.1.2 b b
    have h4 : α.1.1 b b = 0 := by exact_mod_cast h
    rw [ite_eq_left rfl, dot, Finset.sum_eq_single b (fun j _ hj => absurd (hs j b) hj) (fun h => absurd (Finset.mem_univ _) h), h4] at h3
    norm_num at h3
  let r : Reg cs → ℂ := fun e => TC cs χ h2 (Φ (oc cs e)).1 b / vc cs e.1 b ^ 2
  have hloc : IsLocallyConstant r := by
    refine (IsLocallyConstant.iff_eventually_eq r).2 fun e => ?_
    have htend : Tendsto (fun e' : Reg cs => vc cs e'.1) (𝓝 e) (𝓝 (vc cs e.1)) := ((vcH cs).continuous.comp continuous_subtype_val).tendsto e
    obtain ⟨α, hα⟩ := (CS_iff cs χ hM _).1 (Φ (oc cs e)).2
    obtain ⟨α0, hα0⟩ := (CS_iff cs χ hM _).1 (Φ0 (oc cs e)).2
    obtain ⟨G, hG1, hG2, -, -⟩ := hΦ e α hα
    obtain ⟨G0, hG01, -, -, hG04⟩ := h0 e α0 hα0
    obtain ⟨c, hc⟩ := hG04 _ (hG2 b)
    have hev : ∀ᶠ e' in 𝓝 e, r e' = (c b * α0.1.1 b b) / (α.1.1 b b : ℂ) := by
      filter_upwards [hG1, hG01, htend.eventually hc] with e' g1 g2 g3
      have g4 := congrFun g1 b
      rw [wm_two cs χ h2, hsum, g3, hsum, ← congrFun g2 b, h0', one_mul] at g4
      have g5 : vc cs e'.1 b ^ 2 ≠ 0 := pow_ne_zero 2 ((reg_two cs h2 e'.1).1 e'.2 b)
      show TC cs χ h2 (Φ (oc cs e')).1 b / vc cs e'.1 b ^ 2 = _
      rw [div_eq_div_iff g5 (hcb α)]
      linear_combination g4
    have hself := hev.self_of_nhds
    filter_upwards [hev] with e' g; rw [g, hself]
  have : PreconnectedSpace (Reg cs) := Subtype.preconnectedSpace (reg_conn cs h2)
  obtain ⟨p, -⟩ := oc_surj cs (Φ0.symm (Φ0 (oc cs ⟨(vcH cs).symm fun _ => 1, (reg_two cs h2 _).2 fun i => by rw [← vcH_apply, Homeomorph.apply_symm_apply]; exact one_ne_zero⟩)))
  have hr : ∀ e, TC cs χ h2 (Φ (oc cs e)).1 b = r p * vc cs e.1 b ^ 2 := fun e => by
    have g5 : vc cs e.1 b ^ 2 ≠ 0 := pow_ne_zero 2 ((reg_two cs h2 e.1).1 e.2 b)
    rw [hloc.apply_eq_of_preconnectedSpace p e]
    exact (div_mul_cancel₀ _ g5).symm
  refine ⟨r p, fun h => (CS_two cs χ h2 _).1 (Φ (oc cs p)).2 b (by rw [hr, h, zero_mul]), fun e α i => ?_⟩
  obtain rfl := hs b i
  rw [wm_two cs χ h2, hsum, hr]

end Main

theorem unitProof_HOLA1 : UNIT_HOLA1 := fun B W _ _ M _ _ cs χ =>
  ⟨holForm_rankOne cs χ, fun h1 => ⟨fun c hc => per_rankOne cs χ h1 hc, fun Φ hΦ => per_rankOne_unique cs χ h1 hΦ⟩, fun h2 => ⟨holForm_bondsTwo cs χ h2, fun a ha => per_two cs χ h2 ha⟩⟩

end HOLA1
