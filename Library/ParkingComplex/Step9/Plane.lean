/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step9.Bic

@[expose] public section

/-!
# The plane of Steinberg

HAND PROOF. Let `N` be the matrix with the entries `cos(π/m_ij)` for `i ≠ j` and `0` on the diagonal. Its entries are `≥ 0`, and its support graph is
the Coxeter graph. So for an irreducible group it has a positive eigenvector `z` for the largest eigenvalue `μ`, by the Perron-Frobenius theorem.
Suppose that there are at least two nodes. For each colour take the sum of the `z_i α_i` over the nodes of this colour. Key computation: the product
of `α_k` with this sum is `z_k` if `k` has the colour, and `-μ z_k` if not, because `N z = μ z` and `N` is `0` between nodes of one colour. So the two
sums have equal norms, and after division by the norm they give vectors `a`, `b` with `B(a, a) = B(b, b) = 1` and `B(a, b) = -μ`. The two colour
products act on the plane of `a`, `b` as the reflections of `a` and `b`. The point `s a + t b` is in the open chamber exactly when `μ t < s` and `μ s
< t`. Here `μ > 0`, because an entry of `N` is positive, and `μ < 1`, because the form is positive definite. For one node `N = 0` and the largest
eigenvalue is `0 = cos(π/2)`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F9.Plane

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

section Matrix

/-- The entries of `cosMatrix M`. -/
theorem cosMatrix_apply [DecidableEq B] (i j : B) :
    cosMatrix M i j = if i = j then 0 else Real.cos (Real.pi / (M i j : ℝ)) := rfl

/-- `cos (π / 2) = 0`, with `2` a natural number cast to `ℝ`. -/
theorem cos_pi_div_two_nat : Real.cos (Real.pi / ((2 : ℕ) : ℝ)) = 0 := by
  rw [Nat.cast_ofNat, Real.cos_pi_div_two]

/-- For finite `W`, the off-diagonal entries of `M` are at least `2`. -/
theorem two_le_of_ne [Finite W] (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) : 2 ≤ M i j := by
  have h0 := Glue.coxeterMatrix_ne_zero cs i j
  have h1 := M.off_diagonal i j hij
  omega

/-- `cos (π / m) ≥ 0` for `m ≥ 2`. -/
theorem cos_pi_div_nonneg {m : ℕ} (hm : 2 ≤ m) : 0 ≤ Real.cos (Real.pi / (m : ℝ)) := by
  apply Real.cos_nonneg_of_mem_Icc
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < m := by linarith
  have h0 : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le hpos.le
  constructor
  · linarith [Real.pi_pos]
  · rw [div_le_div_iff₀ hpos two_pos]
    nlinarith [Real.pi_pos]

/-- `cos (π / m) > 0` for `m ≥ 3`. -/
theorem cos_pi_div_pos {m : ℕ} (hm : 3 ≤ m) : 0 < Real.cos (Real.pi / (m : ℝ)) := by
  apply Real.cos_pos_of_mem_Ioo
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < m := by linarith
  have h0 : 0 < Real.pi / m := div_pos Real.pi_pos hpos
  constructor
  · linarith [Real.pi_pos]
  · rw [div_lt_div_iff₀ hpos two_pos]
    nlinarith [Real.pi_pos]

/-- For finite `W`, `cosMatrix M` is entrywise nonnegative. -/
theorem cosMatrix_nonneg [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (i j : B) :
    0 ≤ cosMatrix M i j := by
  rw [cosMatrix_apply]
  split_ifs with h
  · exact le_rfl
  · exact cos_pi_div_nonneg (two_le_of_ne cs h)

/-- `cosMatrix M` is symmetric. -/
theorem cosMatrix_isSymm [DecidableEq B] : (cosMatrix M).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rw [cosMatrix_apply, cosMatrix_apply, M.symmetric j i]
  by_cases h : i = j
  · subst h
    rfl
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- Off the diagonal, `N i j ≠ 0` iff `M i j ≠ 2` (finite `W`). -/
theorem cosMatrix_ne_zero_iff [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {i j : B}
    (hij : i ≠ j) : cosMatrix M i j ≠ 0 ↔ M i j ≠ 2 := by
  rw [cosMatrix_apply, ite_eq_right hij]
  constructor
  · intro h h2
    apply h
    rw [h2, cos_pi_div_two_nat]
  · intro h2
    have h3 : 3 ≤ M i j := by
      have := two_le_of_ne cs hij
      omega
    exact (cos_pi_div_pos h3).ne'

/-- The support graph of `cosMatrix M` is the Coxeter graph (finite `W`). -/
theorem supportGraph_cosMatrix [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    supportGraph (cosMatrix M) = coxeterGraph M := by
  ext i j
  simp only [supportGraph, coxeterGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hij, h | h⟩
    · exact ⟨hij, Or.inl ((cosMatrix_ne_zero_iff cs hij).1 h)⟩
    · exact ⟨hij, Or.inr ((cosMatrix_ne_zero_iff cs (Ne.symm hij)).1 h)⟩
  · rintro ⟨hij, h | h⟩
    · exact ⟨hij, Or.inl ((cosMatrix_ne_zero_iff cs hij).2 h)⟩
    · exact ⟨hij, Or.inr ((cosMatrix_ne_zero_iff cs (Ne.symm hij)).2 h)⟩

/-- Adjacent nodes give a positive entry. -/
theorem cosMatrix_pos_of_adj [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {i j : B}
    (h : (coxeterGraph M).Adj i j) : 0 < cosMatrix M i j := by
  have hij : i ≠ j := (coxeterGraph M).ne_of_adj h
  have hne : cosMatrix M i j ≠ 0 := by
    rw [← supportGraph_cosMatrix cs] at h
    rcases (SimpleGraph.fromRel_adj _ i j).mp h with ⟨-, h' | h'⟩
    · exact h'
    · rwa [cosMatrix_isSymm.apply i j] at h'
  exact lt_of_le_of_ne (cosMatrix_nonneg cs i j) (Ne.symm hne)

/-- `N` vanishes on two nodes of one colour. -/
theorem cosMatrix_eq_zero_of_colour_eq [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (h : χ.colour i = χ.colour j) : cosMatrix M i j = 0 := by
  rw [cosMatrix_apply]
  split_ifs with hij
  · rfl
  · rw [Glue.coxeterMatrix_eq_two_of_colour_eq χ hij h, cos_pi_div_two_nat]

/-- Off the diagonal, the Gram entry is `-N i j`. -/
theorem form_simpleRoot_of_ne [DecidableEq B] {i j : B} (hij : i ≠ j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cosMatrix M i j := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot, cosMatrix_apply, ite_eq_right hij]

theorem mulVec_apply' {n : Type*} [Fintype n] (N : Matrix n n ℝ) (x : n → ℝ) (i : n) :
    N.mulVec x i = ∑ j, N i j * x j := rfl

/-- Two Booleans different from `c` are equal. -/
theorem bool_eq_of_ne_of_ne {x y c : Bool} (hx : x ≠ c) (hy : y ≠ c) : x = y := by
  cases x <;> cases y <;> cases c <;> simp_all

/-- `(N z)_k` is a sum over the colour class `c` when `k` is not of colour `c`. -/
theorem mulVec_eq_sum_class [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (z : B → ℝ) (c : Bool) (k : B) (hk : χ.colour k ≠ c) :
    (cosMatrix M).mulVec z k =
      ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c), cosMatrix M k i * z i := by
  rw [mulVec_apply', ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => χ.colour i = c)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ χ.colour i = c), cosMatrix M k i * z i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [cosMatrix_eq_zero_of_colour_eq χ (bool_eq_of_ne_of_ne hk hi.2), zero_mul]
  rw [h0, add_zero]

end Matrix

section Plane

/-- The class vector `v_c = Σ_{colour i = c} z_i α_i`. -/
noncomputable def classVec [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : B → ℝ)
    (c : Bool) : B →₀ ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c), z i • simpleRoot i

/-- The squared length `S_c = Σ_{colour i = c} z_i²`. -/
noncomputable def sqSum [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : B → ℝ)
    (c : Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c), z i * z i

/-- Coordinates of the class vector. -/
theorem classVec_apply [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (z : B → ℝ) (c : Bool) (k : B) :
    classVec χ z c k = if χ.colour k = c then z k else 0 := by
  rw [classVec, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The key computation.** `B(α_k, v_c) = z_k` if `k` has colour `c`, `-μ z_k` otherwise. -/
theorem form_simpleRoot_classVec [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) {z : B → ℝ} {μ : ℝ} (hNz : (cosMatrix M).mulVec z = μ • z) (c : Bool)
    (k : B) :
    CoxeterMatrix.geometricForm M (simpleRoot k) (classVec χ z c) =
      if χ.colour k = c then z k else -(μ * z k) := by
  rw [classVec, map_sum]
  simp only [map_smul, smul_eq_mul]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · rw [Glue.geometricForm_simpleRoot_self, mul_one]
    · intro i hi hik
      rw [Finset.mem_filter] at hi
      rw [Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hik) (hk.trans hi.2.symm),
        mul_zero]
    · intro hk'
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) hk'
  · have h1 := congrFun hNz k
    rw [Pi.smul_apply, smul_eq_mul, mulVec_eq_sum_class χ z c k hk] at h1
    rw [← h1, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    have hki : k ≠ i := fun h => hk (h ▸ hi.2)
    rw [form_simpleRoot_of_ne hki]
    ring

/-- Expanding the first argument of `B` along a class vector. -/
theorem form_classVec_left [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : B → ℝ)
    (c : Bool) (y : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (classVec χ z c) y =
      ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c),
        z i * CoxeterMatrix.geometricForm M (simpleRoot i) y := by
  rw [classVec, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- `B(v_c, v_d) = S_c` if `c = d` and `-μ S_c` otherwise. -/
theorem form_classVec_classVec [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) {z : B → ℝ} {μ : ℝ} (hNz : (cosMatrix M).mulVec z = μ • z) (c d : Bool) :
    CoxeterMatrix.geometricForm M (classVec χ z c) (classVec χ z d) =
      (if c = d then 1 else -μ) * sqSum χ z c := by
  rw [form_classVec_left, sqSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_filter] at hi
  rw [form_simpleRoot_classVec χ hNz, hi.2]
  split_ifs <;> ring

/-- `c_c` acts as `-1` on `r • v_c`. -/
theorem prod_apply_classVec_self [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {z : B → ℝ} {μ : ℝ} (hNz : (cosMatrix M).mulVec z = μ • z) (c : Bool)
    (r : ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod c) (r • classVec χ z c) =
      -(r • classVec χ z c) := by
  rw [Bic.prod_apply']
  have hsum : ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c),
      (2 * CoxeterMatrix.geometricForm M (simpleRoot i) (r • classVec χ z c)) • simpleRoot i =
      (2 * r) • classVec χ z c := by
    conv_rhs => rw [classVec, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [map_smul, smul_eq_mul, form_simpleRoot_classVec χ hNz, ite_eq_left hi.2, smul_smul]
    congr 1
    ring
  rw [hsum]
  module

/-- `c_c` acts on `r • v_d` (`d ≠ c`) as `r • v_d + 2 μ (r • v_c)`. -/
theorem prod_apply_classVec_other [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {z : B → ℝ} {μ : ℝ} (hNz : (cosMatrix M).mulVec z = μ • z) {c d : Bool}
    (hdc : d ≠ c) (r : ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod c) (r • classVec χ z d) =
      r • classVec χ z d + (2 * μ) • (r • classVec χ z c) := by
  rw [Bic.prod_apply']
  have hsum : ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c),
      (2 * CoxeterMatrix.geometricForm M (simpleRoot i) (r • classVec χ z d)) • simpleRoot i =
      (-(2 * μ * r)) • classVec χ z c := by
    conv_rhs => rw [classVec, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    have hid : χ.colour i ≠ d := fun h => hdc (h.symm.trans hi.2)
    rw [map_smul, smul_eq_mul, form_simpleRoot_classVec χ hNz, ite_eq_right hid, smul_smul]
    congr 1
    ring
  rw [hsum]
  module

/-- `S_c > 0` when the class `c` is non-empty. -/
theorem sqSum_pos [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {z : B → ℝ}
    (hz : ∀ i, 0 < z i) {c : Bool} {i0 : B} (hi0 : χ.colour i0 = c) : 0 < sqSum χ z c := by
  have hmem : i0 ∈ Finset.univ.filter (fun i => χ.colour i = c) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i0, hi0⟩
  have hle : z i0 * z i0 ≤ sqSum χ z c :=
    Finset.single_le_sum (f := fun i => z i * z i) (fun i _ => mul_self_nonneg (z i)) hmem
  have := mul_pos (hz i0) (hz i0)
  linarith

/-- **Steinberg's plane** from a positive `μ`-eigenvector `z` of `N`, given a black node adjacent to a white
node. -/
theorem isPlane_of_perron [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {z : B → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i)
    (hNz : (cosMatrix M).mulVec z = μ • z) {ib iw : B} (hb : χ.colour ib = true)
    (hw : χ.colour iw = false) (hadj : (coxeterGraph M).Adj ib iw) :
    ∃ a b : B →₀ ℝ, IsPlane cs χ a b μ := by
  have hμ : 0 < μ := by
    have h1 := congrFun hNz ib
    rw [Pi.smul_apply, smul_eq_mul, mulVec_apply'] at h1
    have hle : cosMatrix M ib iw * z iw ≤ ∑ j, cosMatrix M ib j * z j :=
      Finset.single_le_sum (f := fun j => cosMatrix M ib j * z j)
        (fun j _ => mul_nonneg (cosMatrix_nonneg cs ib j) (hz j).le) (Finset.mem_univ iw)
    have hp : 0 < cosMatrix M ib iw * z iw := mul_pos (cosMatrix_pos_of_adj cs hadj) (hz iw)
    have hpos : 0 < μ * z ib := by linarith
    exact pos_of_mul_pos_left hpos (hz ib).le
  have hS : 0 < sqSum χ z true := sqSum_pos χ hz hb
  have hSS : sqSum χ z false = sqSum χ z true := by
    have h1 := form_classVec_classVec χ hNz true false
    have h2 := form_classVec_classVec χ hNz false true
    rw [Glue.geometricForm_comm, h2] at h1
    simp only [Bool.false_eq_true, ite_false, Bool.true_eq_false] at h1
    have hμ' : -μ ≠ 0 := neg_ne_zero.2 hμ.ne'
    exact mul_left_cancel₀ hμ' h1
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = Real.sqrt (sqSum χ z true) := ⟨_, rfl⟩
  have hν : 0 < ν := by
    rw [hνdef]
    exact Real.sqrt_pos.2 hS
  have hνν : ν * ν = sqSum χ z true := by
    rw [hνdef]
    exact Real.mul_self_sqrt hS.le
  have hνi : 0 < ν⁻¹ := inv_pos.2 hν
  obtain ⟨a, ha⟩ : ∃ a : B →₀ ℝ, a = ν⁻¹ • classVec χ z true := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : B →₀ ℝ, b = ν⁻¹ • classVec χ z false := ⟨_, rfl⟩
  have hfa : ∀ k, CoxeterMatrix.geometricForm M (simpleRoot k) a =
      ν⁻¹ * (if χ.colour k = true then z k else -(μ * z k)) := by
    intro k
    rw [ha, map_smul, smul_eq_mul, form_simpleRoot_classVec χ hNz]
  have hfb : ∀ k, CoxeterMatrix.geometricForm M (simpleRoot k) b =
      ν⁻¹ * (if χ.colour k = false then z k else -(μ * z k)) := by
    intro k
    rw [hb', map_smul, smul_eq_mul, form_simpleRoot_classVec χ hNz]
  have hlin : ∀ s t k, CoxeterMatrix.geometricForm M (simpleRoot k) (s • a + t • b) =
      if χ.colour k = true then ν⁻¹ * z k * (s - μ * t) else ν⁻¹ * z k * (t - μ * s) := by
    intro s t k
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfa, hfb]
    cases χ.colour k
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      ring
    · simp only [Bool.true_eq_false, ite_false, ite_true]
      ring
  have hca : ∀ k, a k = ν⁻¹ * (if χ.colour k = true then z k else 0) := by
    intro k
    rw [ha, Finsupp.smul_apply, smul_eq_mul, classVec_apply]
  have hcb : ∀ k, b k = ν⁻¹ * (if χ.colour k = false then z k else 0) := by
    intro k
    rw [hb', Finsupp.smul_apply, smul_eq_mul, classVec_apply]
  have hcab : ∀ s t k, (s • a + t • b) k =
      if χ.colour k = true then s * (ν⁻¹ * z k) else t * (ν⁻¹ * z k) := by
    intro s t k
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hca, hcb]
    cases χ.colour k
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      ring
    · simp only [Bool.true_eq_false, ite_false, ite_true]
      ring
  have hform : ∀ c d : Bool, CoxeterMatrix.geometricForm M (ν⁻¹ • classVec χ z c)
      (ν⁻¹ • classVec χ z d) = ν⁻¹ * ν⁻¹ * ((if c = d then 1 else -μ) * sqSum χ z c) := by
    intro c d
    rw [map_smul, map_smul, LinearMap.smul_apply, form_classVec_classVec χ hNz, smul_eq_mul,
      smul_eq_mul, ← mul_assoc]
  have hνS : ν⁻¹ * ν⁻¹ * sqSum χ z true = 1 := by
    rw [← hνν]
    field_simp
  have haa : CoxeterMatrix.geometricForm M a a = 1 := by
    rw [ha, hform]
    simp only [ite_true, one_mul]
    exact hνS
  have hbb : CoxeterMatrix.geometricForm M b b = 1 := by
    rw [hb', hform]
    simp only [ite_true, one_mul]
    rw [hSS]
    exact hνS
  have hab : CoxeterMatrix.geometricForm M a b = -μ := by
    rw [ha, hb', hform]
    simp only [Bool.true_eq_false, ite_false]
    calc ν⁻¹ * ν⁻¹ * (-μ * sqSum χ z true) = -μ * (ν⁻¹ * ν⁻¹ * sqSum χ z true) := by ring
      _ = -μ := by rw [hνS, mul_one]
  have hne : a + b ≠ 0 := by
    intro h
    have h1 := hcab 1 1 ib
    rw [one_smul, one_smul, h, Finsupp.zero_apply, hb, ite_eq_left rfl, one_mul] at h1
    exact (mul_pos hνi (hz ib)).ne' h1.symm
  have hμ1 : μ < 1 := by
    have hp := Glue.geometricForm_pos cs (a + b) hne
    have hexp : CoxeterMatrix.geometricForm M (a + b) (a + b) =
        CoxeterMatrix.geometricForm M a a + CoxeterMatrix.geometricForm M a b +
          (CoxeterMatrix.geometricForm M b a + CoxeterMatrix.geometricForm M b b) := by
      simp only [map_add, LinearMap.add_apply]
      ring
    rw [hexp, haa, hbb, hab, Glue.geometricForm_comm b a, hab] at hp
    linarith
  refine ⟨a, b, ?_⟩
  exact
    { mu_pos := hμ
      mu_lt_one := hμ1
      indep := by
        intro s t h
        have h1 := hcab s t ib
        have h2 := hcab s t iw
        rw [h, Finsupp.zero_apply, hb, ite_eq_left rfl] at h1
        rw [h, Finsupp.zero_apply, hw, ite_eq_right Bool.false_ne_true] at h2
        have hpb : ν⁻¹ * z ib ≠ 0 := (mul_pos hνi (hz ib)).ne'
        have hpw : ν⁻¹ * z iw ≠ 0 := (mul_pos hνi (hz iw)).ne'
        exact ⟨(mul_eq_zero.1 h1.symm).resolve_right hpb, (mul_eq_zero.1 h2.symm).resolve_right hpw⟩
      form_aa := haa
      form_bb := hbb
      form_ab := hab
      black_a := by
        rw [ha]
        exact prod_apply_classVec_self cs χ hNz true ν⁻¹
      black_b := by
        rw [ha, hb']
        exact prod_apply_classVec_other cs χ hNz (c := true) (d := false) Bool.false_ne_true ν⁻¹
      white_b := by
        rw [hb']
        exact prod_apply_classVec_self cs χ hNz false ν⁻¹
      white_a := by
        rw [ha, hb']
        exact prod_apply_classVec_other cs χ hNz (c := false) (d := true) Bool.false_ne_true.symm ν⁻¹
      chamber := by
        intro s t
        show (∀ k, 0 < CoxeterMatrix.geometricForm M (simpleRoot k) (s • a + t • b)) ↔ _
        simp only [hlin]
        constructor
        · intro h
          have h1 := h ib
          have h2 := h iw
          rw [hb, ite_eq_left rfl] at h1
          rw [hw, ite_eq_right Bool.false_ne_true] at h2
          have hs := pos_of_mul_pos_right h1 (mul_pos hνi (hz ib)).le
          have ht := pos_of_mul_pos_right h2 (mul_pos hνi (hz iw)).le
          constructor <;> linarith
        · rintro ⟨h1, h2⟩ k
          split_ifs
          · exact mul_pos (mul_pos hνi (hz k)) (by linarith)
          · exact mul_pos (mul_pos hνi (hz k)) (by linarith) }

end Plane

/-- For finite irreducible `W` and every bicolouring: either `B` is a single point, or there is Steinberg's plane
`IsPlane cs χ a b μ` whose `μ` is the Perron value of `cosMatrix M`. -/
theorem exists_plane' [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (∃ i : B, ∀ j : B, j = i) ∨
      ∃ (a b : B →₀ ℝ) (μ : ℝ), IsPlane cs χ a b μ ∧ IsPerronValue (cosMatrix M) μ := by
  by_cases h1 : ∃ i : B, ∀ j : B, j = i
  · exact Or.inl h1
  right
  have : Nonempty B := hirr.1
  obtain ⟨i⟩ := hirr.1
  obtain ⟨j, hji⟩ : ∃ j : B, j ≠ i := by
    by_contra h
    exact h1 ⟨i, fun j => Classical.byContradiction fun hj => h ⟨j, hj⟩⟩
  obtain ⟨i0, j0, hadj⟩ : ∃ i0 j0 : B, (coxeterGraph M).Adj i0 j0 := by
    obtain ⟨w⟩ := hirr.2.preconnected i j
    cases w with
    | nil => exact absurd rfl hji
    | cons h _ => exact ⟨_, _, h⟩
  obtain ⟨ib, iw, hb, hw, hadj'⟩ : ∃ ib iw : B, χ.colour ib = true ∧ χ.colour iw = false ∧
      (coxeterGraph M).Adj ib iw := by
    have hne := Glue.colour_ne_of_adj χ hadj
    cases h : χ.colour i0
    · rw [h] at hne
      exact ⟨j0, i0, by simpa using hne.symm, h, hadj.symm⟩
    · rw [h] at hne
      exact ⟨i0, j0, h, by simpa using hne.symm, hadj⟩
  have hconn : (supportGraph (cosMatrix M)).Connected := by
    rw [supportGraph_cosMatrix cs]
    exact hirr.2
  obtain ⟨μ, z, hz, hNz, hmax, -⟩ :=
    Glue.perronFrobenius_symm (cosMatrix M) cosMatrix_isSymm (cosMatrix_nonneg cs) hconn
  obtain ⟨a, b, hP⟩ := isPlane_of_perron cs χ hz hNz hb hw hadj'
  exact ⟨a, b, μ, hP, z, hz, hNz, hmax⟩

/-- Rank one: `cosMatrix M = 0` and its Perron value is `0 = cos (π / 2)`. -/
theorem perron_rank_one' [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (h : ∃ i : B, ∀ j : B, j = i) :
    IsPerronValue (cosMatrix M) (Real.cos (Real.pi / ((2 : ℕ) : ℝ))) := by
  obtain ⟨i, hi⟩ := h
  have hN : ∀ k l : B, cosMatrix M k l = 0 := by
    intro k l
    rw [cosMatrix_apply, ite_eq_left ((hi k).trans (hi l).symm)]
  have h0 : ∀ u : B → ℝ, (cosMatrix M).mulVec u = 0 := by
    intro u
    funext k
    rw [mulVec_apply', Pi.zero_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [hN, zero_mul]
  rw [cos_pi_div_two_nat]
  refine ⟨fun _ => 1, fun _ => one_pos, ?_, ?_⟩
  · rw [h0, zero_smul]
  · intro lam u hu hlu
    rw [h0] at hlu
    rcases smul_eq_zero.1 hlu.symm with h | h
    · rw [h, abs_zero]
    · exact absurd h hu

end F9.Plane
