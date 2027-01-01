/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step79.Basic
public import Library.ParkingComplex.Step78.ClusterGlue
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Step49.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.ThirdParty.Extra.Algebra.ClusterScattering.TropicalSeed
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Sub.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Flips of clusters and the mutation of their exchange matrices

HAND PROOF. First part: linear algebra of frames. `F` is a bilinear form with `F(x, -c y) = F(y, x)`, and `S_t` are sets of vectors with a time `t` (`EulerFrame`): `F(x, x) = 1`, and `F(x, y) ≤ 0` for different `x`, `y` with times `u ≤ v ≤ u + h + 1`. A frame is a list `z_i` of such vectors in a window of times, with `F(z_i, z_j) = 0` for `i ≠ j` and time of `z_i ≤` time of `z_j`, that spans the space. With the Gram matrix `Q` the exchange matrix is `Q⁻¹ - Q⁻ᵀ`.
(1) `solve_hi`, `solve_lo`: the Gram matrix is triangular in the order of the times, so coefficients of an expansion are read from the last or the first time. So `Q` is invertible.
(2) `flip_rel`: let two frames differ only at `k`, with the new member `z'_k` later than `z_k`. In `z'_k = ∑ a_i z_i`, (1) gives `a_i = 0` unless the time of `z_i` is strictly between the two times. Then `F(z_k, z'_k) = a_k` and `1 = F(z'_k, z'_k) = a_k²`; the sign rule gives `a_k = -1`, and `a_i ≥ 0`.
(3) `flip_coeff`: the coefficients are entries of the exchange matrix: `a_i = max(-b_(ik), 0)`. With the matrix `H` that is the identity with the column `k` replaced by `a`, `H² = 1` and the new exchange matrix is `H B Hᵀ` (`exch_congr`). The entries of this product are the rule of matrix mutation (`flip_exch`; cases by the signs).
(4) `exch_move`, `exch_moved`: if the earliest members `z` are replaced by `-c z`, the exchange matrix does not change. So it does not depend on the window.
(5) `flip_main`: the change of the coordinates of a vector `y` under the flip follows from (2) and (3); the sign of the coordinate `k` is known for the lifted roots in the window (`pivot_nonpos`).
Second part: clusters. `F(x, y) = 2 (x, (1 - c)⁻¹ y)`, and the vectors of time `t` are the images `c^k(∓α_j)` of the negative simple roots of one colour (even times) and of the simple roots of the other colour (odd times).
(6) `eulerFrame`: the sign rule is reduced by powers of `c` to a simple root `α_j`, where the form is minus the coefficient at `α_j` of a label of the levels `0, …, h + 1`; the only label with a negative coefficient at `α_j` is `-α_j`.
(7) `eul_compat`: the form is `0` on compatible labels in the order of the levels. By induction on the level: rotation lowers both levels by 2, and at the levels 0 and 1 compatibility is the vanishing of a coefficient. So a cluster, lifted to a window, is a frame (`frame_of_cluster`).
(8) `cluster_flip` is (5) for two clusters that differ in one label. `init_exch` is the exchange matrix of the cluster of the negative simple roots, by a direct computation. `enum_path`: each cluster is reached by a path of flips with names, because the flip graph is connected.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Matrix TauCeti

namespace L73SC

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The library's `c`-matrix (rows = `c`-vectors) at the end of the mutation word `w`, started at the
exchange matrix `B`. -/
abbrev Cm (B : Matrix I I ℤ) (w : List I) : Matrix I I ℤ := (ySeedAtWord B w).cMatrix

@[simp] theorem Cm_nil (B : Matrix I I ℤ) : Cm B [] = 1 := by
  rw [Cm, ySeedAtWord_nil, initialYSeed_cMatrix]

/-- `FlipPath adj x w y`: the word `w` of positions leads from the frame `x` to the frame `y`. -/
inductive FlipPath {X : Type*} (adj : X → I → X → Prop) (x : X) : List I → X → Prop
  | nil : FlipPath adj x [] x
  | snoc {w y k z} : FlipPath adj x w y → adj y k z → FlipPath adj x (w ++ [k]) z

end L73SC

namespace L73EF

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The facts about lifted roots that the flip rule uses. `S t` is the set of lifted roots of time `t`,
`F` is the Euler form `F x y = 𝓔(x, y)` in the normalization `F x x = 1`, `c` is the Coxeter element, `h`
the Coxeter number. -/
structure EulerFrame (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : V →ₗ[ℝ] V) (h : ℤ) (S : ℤ → Set V) : Prop where
  hh : 1 ≤ h
  shift : ∀ x y, F x (-(c y)) = F y x
  up : ∀ t x, x ∈ S t → -(c x) ∈ S (t + h + 2)
  neg : ∀ t x, x ∈ S t → -x ∈ S (t + h)
  neg' : ∀ t x, x ∈ S t → -x ∈ S (t - h)
  nonpos : ∀ u v x y, x ∈ S u → y ∈ S v → u ≤ v → v ≤ u + h + 1 → (u = v → x ≠ y) → F x y ≤ 0
  self : ∀ t x, x ∈ S t → F x x = 1
  refl : ∀ u v x z, x ∈ S u → z ∈ S v → ∃ w, x - (F x z + F z x) • z ∈ S w

variable {F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {c : V →ₗ[ℝ] V} {h : ℤ} {S : ℤ → Set V}

namespace EulerFrame

theorem add_two (H : EulerFrame F c h S) {t : ℤ} {x : V} (hx : x ∈ S t) (n : ℕ) :
    x ∈ S (t + 2 * h * n) ∧ x ∈ S (t - 2 * h * n) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    constructor
    · have := H.neg _ _ (H.neg _ _ ih.1)
      rw [neg_neg] at this
      convert this using 1; push_cast; ring
    · have := H.neg' _ _ (H.neg' _ _ ih.2)
      rw [neg_neg] at this
      convert this using 1; push_cast; ring

/-- A lifted root has a time in every interval of `2h` consecutive integers. -/
theorem normalize (H : EulerFrame F c h S) {t : ℤ} {x : V} (hx : x ∈ S t) (a : ℤ) :
    ∃ w, a ≤ w ∧ w < a + 2 * h ∧ x ∈ S w := by
  have hh := H.hh
  refine ⟨a + (t - a) % (2 * h), ?_, ?_, ?_⟩
  · have := Int.emod_nonneg (t - a) (show 2 * h ≠ 0 by omega); omega
  · have := Int.emod_lt_of_pos (t - a) (show 0 < 2 * h by omega); omega
  · have h1 := Int.emod_add_mul_ediv (t - a) (2 * h)
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg ((t - a) / (2 * h))
    · have := (H.add_two hx n).2
      rw [hn] at h1
      rwa [show a + (t - a) % (2 * h) = t - 2 * h * n by linarith]
    · have := (H.add_two hx n).1
      rw [hn] at h1
      rwa [show a + (t - a) % (2 * h) = t + 2 * h * n by linarith]

theorem nonneg (H : EulerFrame F c h S) {u v : ℤ} {x y : V} (hx : x ∈ S u) (hy : y ∈ S v)
    (h1 : u - h + 1 ≤ v) (h2 : v ≤ u + 1) : 0 ≤ F x y := by
  have := H.nonpos _ _ _ _ (H.neg' _ _ hx) hy (by omega) (by omega) (by omega)
  rw [map_neg, LinearMap.neg_apply] at this
  linarith

end EulerFrame

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A frame: lifted roots `z i` of times `τ i`, pairwise compatible in the form of the Euler
criterion, inside a window of `h + 2` consecutive times, and spanning the space. -/
structure Frame (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h : ℤ) (S : ℤ → Set V) (z : I → V) (τ : I → ℤ) : Prop where
  mem : ∀ i, z i ∈ S (τ i)
  tri : ∀ i j, i ≠ j → τ i ≤ τ j → F (z i) (z j) = 0
  window : ∀ i j, τ j ≤ τ i + h + 1
  span : ∀ x : V, ∃ a : I → ℝ, x = ∑ i, a i • z i

/-- The Euler Gram matrix of a frame. -/
def gram (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (z : I → V) : Matrix I I ℝ := Matrix.of fun i j => F (z i) (z j)

/-- The exchange matrix `Q⁻¹ - Q⁻ᵀ` of a frame with Euler Gram matrix `Q`. -/
noncomputable def exch (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (z : I → V) : Matrix I I ℝ :=
  (gram F z)⁻¹ - ((gram F z)⁻¹)ᵀ

section Triangular

omit [DecidableEq I] in
theorem apply_sum_left (z : I → V) (a : I → ℝ) (y : V) :
    F (∑ i, a i • z i) y = ∑ i, a i * F (z i) y := by
  simp [map_sum, LinearMap.sum_apply]

omit [DecidableEq I] in
theorem apply_sum_right (z : I → V) (a : I → ℝ) (y : V) :
    F y (∑ i, a i • z i) = ∑ i, a i * F y (z i) := by
  simp [map_sum]

variable {z : I → V} {τ : I → ℤ}

theorem solve_hi (h1 : ∀ i, F (z i) (z i) = 1) (ht : ∀ i j, i ≠ j → τ i ≤ τ j → F (z i) (z j) = 0)
    (a : I → ℝ) (J : Set I) (hJ : ∀ j ∈ J, ∀ i, τ j < τ i → i ∈ J)
    (h0 : ∀ j ∈ J, F (∑ i, a i • z i) (z j) = 0) : ∀ j ∈ J, a j = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j₀, hj₀, hne₀⟩ := hcon
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => j ∈ J ∧ a j ≠ 0) τ
    ⟨j₀, by simp [hj₀, hne₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmax
  have h2 := h0 j hj.1
  rw [apply_sum_left, Finset.sum_eq_single j, h1, mul_one] at h2
  · exact hj.2 h2
  · intro i _ hi
    rcases le_or_gt (τ i) (τ j) with hle | hlt
    · rw [ht i j hi hle, mul_zero]
    · by_cases ha : a i = 0
      · rw [ha, zero_mul]
      · exact absurd (hmax i ⟨hJ j hj.1 i hlt, ha⟩) (by omega)
  · simp

theorem solve_lo (h1 : ∀ i, F (z i) (z i) = 1) (ht : ∀ i j, i ≠ j → τ i ≤ τ j → F (z i) (z j) = 0)
    (a : I → ℝ) (J : Set I) (hJ : ∀ j ∈ J, ∀ i, τ i < τ j → i ∈ J)
    (h0 : ∀ j ∈ J, F (z j) (∑ i, a i • z i) = 0) : ∀ j ∈ J, a j = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j₀, hj₀, hne₀⟩ := hcon
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => j ∈ J ∧ a j ≠ 0) τ
    ⟨j₀, by simp [hj₀, hne₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  have h2 := h0 j hj.1
  rw [apply_sum_right, Finset.sum_eq_single j, h1, mul_one] at h2
  · exact hj.2 h2
  · intro i _ hi
    rcases le_or_gt (τ j) (τ i) with hle | hlt
    · rw [ht j i hi.symm hle, mul_zero]
    · by_cases ha : a i = 0
      · rw [ha, zero_mul]
      · exact absurd (hmin i ⟨hJ j hj.1 i hlt, ha⟩) (by omega)
  · simp

theorem isUnit_gram (h1 : ∀ i, F (z i) (z i) = 1)
    (ht : ∀ i j, i ≠ j → τ i ≤ τ j → F (z i) (z j) = 0) : IsUnit (gram F z).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨a, ha, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply ha
  funext j
  refine solve_lo h1 ht a Set.univ (fun _ _ _ _ => Set.mem_univ _) (fun j _ => ?_) j (Set.mem_univ j)
  rw [apply_sum_right]
  have := congrFun h0 j
  simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply, Pi.zero_apply] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `X = ∑ Q⁻¹ i k z i` is the right dual, `Y = ∑ Q⁻¹ k j z j` the left dual. -/
theorem right_dual (hQ : IsUnit (gram F z).det) (j k : I) :
    F (z j) (∑ i, (gram F z)⁻¹ i k • z i) = if j = k then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ hQ) j) k
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [apply_sum_right, ← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem left_dual (hQ : IsUnit (gram F z).det) (j k : I) :
    F (∑ i, (gram F z)⁻¹ k i • z i) (z j) = if k = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hQ) k) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [apply_sum_left, ← h]
  rfl

theorem inv_tri (h1 : ∀ i, F (z i) (z i) = 1) (ht : ∀ i j, i ≠ j → τ i ≤ τ j → F (z i) (z j) = 0)
    (k j : I) (hjk : k ≠ j) (hle : τ k ≤ τ j) : (gram F z)⁻¹ k j = 0 := by
  refine solve_hi h1 ht (fun i => (gram F z)⁻¹ k i) {j | j ≠ k ∧ τ k ≤ τ j} ?_ ?_ j ⟨hjk.symm, hle⟩
  · rintro j ⟨_, h2⟩ i hi
    exact ⟨by rintro rfl; omega, by omega⟩
  · rintro j ⟨h2, _⟩
    rw [left_dual (isUnit_gram h1 ht), if_neg h2.symm]

end Triangular

section FlipRelation

variable {z z' : I → V} {τ τ' : I → ℤ} {k : I}

/-- The exchange relation of a flip, new member later: the expansion of the new member has the
coefficient `-1` at the old one, and coefficients `≥ 0` at the members of times strictly between. -/
theorem flip_rel (H : EulerFrame F c h S) (hz : Frame F h S z τ) (hz' : Frame F h S z' τ')
    (hag : ∀ i, i ≠ k → z' i = z i ∧ τ' i = τ i) (huv : τ k < τ' k) (hvu : τ' k ≤ τ k + h + 1)
    (a : I → ℝ) (ha : z' k = ∑ i, a i • z i) :
    a k = -1 ∧ F (z k) (z' k) = -1 ∧
      ∀ i, i ≠ k → 0 ≤ a i ∧ (a i ≠ 0 → τ k < τ i ∧ τ i < τ' k) := by
  classical
  have h1 : ∀ i, F (z i) (z i) = 1 := fun i => H.self _ _ (hz.mem i)
  have ht := hz.tri
  have hlate : ∀ i, i ≠ k → τ' k ≤ τ i → F (z' k) (z i) = 0 := by
    intro i hi hle
    have := hz'.tri k i hi.symm (by rw [(hag i hi).2]; exact hle)
    rwa [(hag i hi).1] at this
  have hearly : ∀ i, i ≠ k → τ i ≤ τ' k → F (z i) (z' k) = 0 := by
    intro i hi hle
    have := hz'.tri i k hi (by rw [(hag i hi).2]; exact hle)
    rwa [(hag i hi).1] at this
  have hhi : ∀ i, τ' k ≤ τ i → a i = 0 := by
    intro i hi
    refine solve_hi h1 ht a {i | τ' k ≤ τ i} (fun j hj i hij => ?_) (fun j hj => ?_) i hi
    · have hj' : τ' k ≤ τ j := hj
      show τ' k ≤ τ i
      omega
    · have hj' : τ' k ≤ τ j := hj
      rw [← ha]; exact hlate j (by rintro rfl; omega) hj'
  have hlo : ∀ i, i ≠ k → τ i ≤ τ k → a i = 0 := by
    intro i hik hi
    refine solve_lo h1 ht a {i | i ≠ k ∧ τ i ≤ τ k} (fun j hj i hij => ?_) (fun j hj => ?_) i ⟨hik, hi⟩
    · exact ⟨by rintro rfl; have := hj.2; omega, by have := hj.2; omega⟩
    · rw [← ha]; exact hearly j hj.1 (by have := hj.2; omega)
  have hsupp : ∀ i, i ≠ k → a i ≠ 0 → τ k < τ i ∧ τ i < τ' k := by
    intro i hik hi
    constructor
    · by_contra hcon; exact hi (hlo i hik (by omega))
    · by_contra hcon; exact hi (hhi i (by omega))
  have hself' : F (z' k) (z' k) = 1 := H.self _ _ (hz'.mem k)
  have hp1 : F (z k) (z' k) = a k := by
    rw [ha, apply_sum_right, Finset.sum_eq_single k, h1, mul_one]
    · intro i _ hi
      by_cases h0 : a i = 0
      · rw [h0, zero_mul]
      · rw [ht k i hi.symm (hsupp i hi h0).1.le, mul_zero]
    · simp
  have hp2 : a k * F (z k) (z' k) = 1 := by
    rw [← hself']
    conv_rhs => arg 1; rw [ha]
    rw [apply_sum_left, Finset.sum_eq_single k]
    · intro i _ hi
      by_cases h0 : a i = 0
      · rw [h0, zero_mul]
      · rw [hearly i hi (hsupp i hi h0).2.le, mul_zero]
    · simp
  have hp3 : F (z k) (z' k) ≤ 0 :=
    H.nonpos _ _ _ _ (hz.mem k) (hz'.mem k) huv.le hvu (by omega)
  have hak : a k = -1 := by
    rw [hp1] at hp2 hp3
    nlinarith
  refine ⟨hak, by rw [hp1, hak], fun i hi => ⟨?_, hsupp i hi⟩⟩
  have hrel : z' k = -z k + ∑ j ∈ Finset.univ.erase k, a j • z j := by
    rw [ha, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hak, neg_one_smul]
  let U : Finset I → V := fun s => z k - ∑ j ∈ s, a j • z j
  have hstep : ∀ i, i ≠ k → ∀ s : Finset I, k ∉ s → i ∉ s → (∀ j ∈ s, τ j ≤ τ i) →
      (∀ j, j ≠ k → j ∉ s → τ i ≤ τ j) → a i ≠ 0 →
      F (U s) (z i) = 0 ∧ F (z i) (U s) = a i := by
    intro i hik s hks his hs1 hs2 h0
    have hti := hsupp i hik h0
    constructor
    · simp only [U]
      rw [map_sub, LinearMap.sub_apply, ht k i hik.symm hti.1.le, map_sum, LinearMap.sum_apply,
        Finset.sum_eq_zero, sub_zero]
      intro j hj
      rw [map_smul, LinearMap.smul_apply, ht j i (by rintro rfl; exact his hj) (hs1 j hj), smul_zero]
    · have hU : U s = -z' k + ∑ j ∈ (Finset.univ.erase k) \ s, a j • z j := by
        simp only [U]
        rw [hrel, ← Finset.sum_sdiff (s₁ := s) (s₂ := Finset.univ.erase k)
          (fun j hj => by simp; rintro rfl; exact hks hj)]
        abel
      rw [hU, map_add, map_neg, hearly i hik hti.2.le, neg_zero, zero_add, map_sum,
        Finset.sum_eq_single i]
      · rw [map_smul, h1, smul_eq_mul, mul_one]
      · intro j hj hji
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hj
        rw [map_smul, ht i j hji.symm (hs2 j hj.1 hj.2), smul_zero]
      · intro hi'; exact absurd (by simp [hik, his]) hi'
  have hroot : ∀ s : Finset I, k ∉ s → (∀ i ∈ s, ∀ j, j ≠ k → j ∉ s → τ i ≤ τ j) →
      ∃ w, U s ∈ S w := by
    intro s
    refine Finset.induction_on_max_value τ s ?_ ?_
    · intro _ _; exact ⟨τ k, by simpa [U] using hz.mem k⟩
    · intro i s his hmax ih hks hdown
      have hks' : k ∉ s := fun h => hks (Finset.mem_insert_of_mem h)
      have hik : i ≠ k := by rintro rfl; exact hks (Finset.mem_insert_self _ _)
      obtain ⟨w, hw⟩ := ih hks' (fun i' hi' j hj hjs => by
        by_cases hji : j = i
        · rw [hji]; exact hmax i' hi'
        · exact hdown i' (Finset.mem_insert_of_mem hi') j hj (by simp [hji, hjs]))
      have hU : U (insert i s) = U s - a i • z i := by
        simp only [U]; rw [Finset.sum_insert his]; abel
      by_cases h0 : a i = 0
      · exact ⟨w, by rw [hU, h0, zero_smul, sub_zero]; exact hw⟩
      · obtain ⟨e1, e2⟩ := hstep i hik s hks' his hmax (fun j hj hjs => by
          by_cases hji : j = i
          · rw [hji]
          · exact hdown i (Finset.mem_insert_self _ _) j hj (by simp [hji, hjs])) h0
        obtain ⟨w', hw'⟩ := H.refl _ _ _ _ hw (hz.mem i)
        rw [e1, e2, zero_add] at hw'
        exact ⟨w', by rw [hU]; exact hw'⟩
  by_cases h0 : a i = 0
  · rw [h0]
  have hti := hsupp i hi h0
  let s : Finset I := Finset.univ.filter fun j => j ≠ k ∧ τ j < τ i
  have hks : k ∉ s := by simp [s]
  have his : i ∉ s := by simp [s]
  obtain ⟨w₀, hw₀⟩ := hroot s hks (fun i' hi' j hj hjs => by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hi' hjs
    have := hjs hj; omega)
  obtain ⟨-, e2⟩ := hstep i hi s hks his (fun j hj => by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega) (fun j hj hjs => by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hjs
    exact hjs hj) h0
  rw [← e2]
  have hx1 : F (z k) (U s) = 1 := by
    simp only [U]
    rw [map_sub, h1, map_sum, Finset.sum_eq_zero, sub_zero]
    intro j hj
    have hjk : j ≠ k := by rintro rfl; exact hks hj
    by_cases h0 : a j = 0
    · rw [h0, zero_smul, map_zero]
    · rw [map_smul, ht k j hjk.symm (hsupp j hjk h0).1.le, smul_zero]
  have hx2 : F (U s) (z' k) = -1 := by
    simp only [U]
    rw [map_sub, LinearMap.sub_apply, hp1, hak, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero,
      sub_zero]
    intro j hj
    have hjk : j ≠ k := by rintro rfl; exact hks hj
    by_cases h0 : a j = 0
    · rw [h0, zero_smul, map_zero, LinearMap.zero_apply]
    · rw [map_smul, LinearMap.smul_apply, hearly j hjk (hsupp j hjk h0).2.le, smul_zero]
  obtain ⟨w, hw1, hw2, hw⟩ := H.normalize hw₀ (τ' k - h)
  have hh := H.hh
  have hw3 : w ≤ τ' k - 2 := by
    by_contra hcon
    have := H.nonneg hw (hz'.mem k) (by omega) (by omega)
    rw [hx2] at this; linarith
  have hw4 : w ≤ τ k := by
    by_contra hcon
    have := H.nonpos _ _ _ _ (hz.mem k) hw (by omega) (by omega) (by omega)
    rw [hx1] at this; linarith
  exact H.nonneg (hz.mem i) hw (by omega) (by omega)

/-- The sign of the pivot coordinate: if the new member is later, then the coordinate at the old
member of every lifted root `y` of time `t` with `t - h - 1 ≤ τ k`, `τ' k ≤ t + 1` is at most zero. -/
theorem pivot_nonpos (H : EulerFrame F c h S) (hz : Frame F h S z τ) (hz' : Frame F h S z' τ')
    (hag : ∀ i, i ≠ k → z' i = z i ∧ τ' i = τ i) (huv : τ k < τ' k) (hvu : τ' k ≤ τ k + h + 1)
    {t : ℤ} {y : V} (hy : y ∈ S t) (ht1 : t - h - 1 ≤ τ k) (ht2 : τ' k ≤ t + 1)
    (b : I → ℝ) (hb : y = ∑ i, b i • z i) : b k ≤ 0 := by
  classical
  have h1 : ∀ i, F (z i) (z i) = 1 := fun i => H.self _ _ (hz.mem i)
  have ht := hz.tri
  obtain ⟨a, ha⟩ := hz.span (z' k)
  obtain ⟨hak, -, hasupp⟩ := flip_rel H hz hz' hag huv hvu a ha
  have hdual : ∀ s : Finset I, (∀ j ∈ s, j ≠ k ∧ τ j ≤ τ k) →
      ∃ (w : ℤ) (b : I → ℝ), z k - ∑ i ∈ s, b i • z i ∈ S w ∧
        F (z k - ∑ i ∈ s, b i • z i) (z k) = 1 ∧
        ∀ j, j ≠ k → (j ∈ s ∨ τ k < τ j) → F (z k - ∑ i ∈ s, b i • z i) (z j) = 0 := by
    intro s
    refine Finset.induction_on_min_value τ s ?_ ?_
    · intro _
      refine ⟨τ k, 0, by simpa using hz.mem k, by simp [h1], ?_⟩
      intro j hj hjs
      rcases hjs with hjs | hjs
      · simp at hjs
      · simpa using ht k j hj.symm hjs.le
    · intro i s his hmin ih hs
      obtain ⟨w, b, hw, hwk, hw0⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
      obtain ⟨hik, hile⟩ := hs i (Finset.mem_insert_self _ _)
      set W := z k - ∑ i ∈ s, b i • z i with hW
      have e1 : F (z i) W = 0 := by
        rw [hW, map_sub, ht i k hik hile, map_sum, Finset.sum_eq_zero, sub_zero]
        intro j hj
        rw [map_smul, ht i j (by rintro rfl; exact his hj) (hmin j hj), smul_zero]
      obtain ⟨w', hw'⟩ := H.refl _ _ _ _ hw (hz.mem i)
      rw [e1, add_zero] at hw'
      have hWn : z k - ∑ j ∈ insert i s, (Function.update b i (F W (z i))) j • z j =
          W - F W (z i) • z i := by
        have hsum : ∑ j ∈ s, (Function.update b i (F W (z i))) j • z j = ∑ j ∈ s, b j • z j :=
          Finset.sum_congr rfl fun j hj => by
            rw [Function.update_of_ne (by rintro rfl; exact his hj)]
        rw [Finset.sum_insert his, Function.update_self, hsum, hW]
        abel
      refine ⟨w', Function.update b i (F W (z i)), ?_, ?_, ?_⟩
      · rw [hWn]; exact hw'
      · rw [hWn, map_sub, LinearMap.sub_apply, hwk, map_smul, LinearMap.smul_apply,
          ht i k hik hile, smul_zero, sub_zero]
      · intro j hj hjs
        rw [hWn, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply]
        by_cases hji : j = i
        · rw [hji, h1, smul_eq_mul, mul_one, sub_self]
        · have hjs' : j ∈ s ∨ τ k < τ j := by
            rcases hjs with hjs | hjs
            · exact Or.inl ((Finset.mem_insert.mp hjs).resolve_left hji)
            · exact Or.inr hjs
          rw [hw0 j hj hjs', ht i j (Ne.symm hji) (by
            rcases hjs' with hjs | hjs
            · exact hmin j hjs
            · omega), smul_zero, sub_zero]
  obtain ⟨w₀, d, hX, hXk, hX0⟩ := hdual (Finset.univ.filter fun j => j ≠ k ∧ τ j ≤ τ k) (by simp)
  set X := z k - ∑ i ∈ Finset.univ.filter (fun j => j ≠ k ∧ τ j ≤ τ k), d i • z i
  have hX0' : ∀ j, j ≠ k → F X (z j) = 0 := by
    intro j hj
    refine hX0 j hj ?_
    by_cases hjk : τ j ≤ τ k
    · left; simp [hj, hjk]
    · right; omega
  have hcoord : ∀ (b : I → ℝ), F X (∑ i, b i • z i) = b k := by
    intro b
    rw [apply_sum_right, Finset.sum_eq_single k, hXk, mul_one]
    · intro i _ hi; rw [hX0' i hi, mul_zero]
    · simp
  have hXx' : F X (z' k) = -1 := by rw [ha, hcoord, hak]
  have hh := H.hh
  obtain ⟨w, hw1, hw2, hw⟩ := H.normalize hX (τ' k - h)
  have hw3 : w ≤ τ' k - 2 := by
    by_contra hcon
    have := H.nonneg hw (hz'.mem k) (by omega) (by omega)
    rw [hXx'] at this; linarith
  have hw4 : τ k ≤ w := by
    by_contra hcon
    have := H.nonpos _ _ _ _ hw (hz.mem k) (by omega) (by omega) (by omega)
    rw [hXk] at this; linarith
  have := H.nonpos _ _ _ _ hw hy (by omega) (by omega) (by omega)
  rwa [hb, hcoord] at this

end FlipRelation

section Exchange

variable {z z' : I → V} {τ τ' : I → ℤ} {k : I}

theorem gram_congr (z z' : I → V) (H : Matrix I I ℝ) (h : ∀ j, z' j = ∑ i, H i j • z i) :
    gram F z' = Hᵀ * gram F z * H := by
  ext i j
  simp only [gram, Matrix.of_apply]
  rw [h i, h j, apply_sum_left, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [apply_sum_right, Matrix.transpose_apply, Matrix.mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem exch_congr (z z' : I → V) (H H' : Matrix I I ℝ) (hH : H * H' = 1)
    (h : ∀ j, z' j = ∑ i, H i j • z i) (hQ : IsUnit (gram F z).det) :
    IsUnit (gram F z').det ∧ exch F z' = H' * exch F z * H'ᵀ := by
  have hH' : H' * H = 1 := mul_eq_one_comm.mp hH
  have hg := gram_congr (F := F) z z' H h
  have h2 : gram F z' * (H' * (gram F z)⁻¹ * H'ᵀ) = 1 := by
    calc gram F z' * (H' * (gram F z)⁻¹ * H'ᵀ)
        = Hᵀ * (gram F z * (H * H') * (gram F z)⁻¹) * H'ᵀ := by
          rw [hg]; simp only [Matrix.mul_assoc]
      _ = (H' * H)ᵀ := by
          rw [hH, Matrix.mul_one, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one,
            Matrix.transpose_mul]
      _ = 1 := by rw [hH', Matrix.transpose_one]
  have h3 : (gram F z')⁻¹ = H' * (gram F z)⁻¹ * H'ᵀ := Matrix.inv_eq_right_inv h2
  refine ⟨Matrix.isUnit_det_of_right_inverse h2, ?_⟩
  rw [exch, exch, h3, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

/-- The identity with column `k` replaced by `a`. -/
def colMat (k : I) (a : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => if j = k then a i else if i = j then 1 else 0

theorem colMat_mul_apply (k : I) (a : I → ℝ) (M : Matrix I I ℝ) (i j : I) :
    (colMat k a * M) i j = if i = k then a k * M k j else M i j + a i * M k j := by
  rw [Matrix.mul_apply]
  by_cases hi : i = k
  · subst hi
    rw [Finset.sum_eq_single i (fun m _ hm => by simp [colMat, hm, hm.symm]) (by simp)]
    simp [colMat]
  · rw [if_neg hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Finset.sum_eq_single_of_mem i (by simp [hi])
        (fun m hm hmi => by
          simp only [Finset.mem_erase] at hm
          simp [colMat, hm.1, hmi.symm])]
    simp [colMat, hi]; ring

theorem mul_colMat_transpose_apply (k : I) (a : I → ℝ) (M : Matrix I I ℝ) (i j : I) :
    (M * (colMat k a)ᵀ) i j = if j = k then M i k * a k else M i j + M i k * a j := by
  have := colMat_mul_apply k a Mᵀ j i
  rw [← Matrix.transpose_apply (M * (colMat k a)ᵀ) j i, Matrix.transpose_mul,
    Matrix.transpose_transpose, this]
  simp only [Matrix.transpose_apply]
  split_ifs <;> ring

theorem colMat_mul_self (k : I) (a : I → ℝ) (ha : a k = -1) : colMat k a * colMat k a = 1 := by
  ext i j
  rw [colMat_mul_apply]
  by_cases hi : i = k
  · subst hi
    rw [if_pos rfl, ha]
    by_cases hj : j = i
    · subst hj; simp [colMat, ha]
    · simp [colMat, hj, Ne.symm hj]
  · rw [if_neg hi]
    by_cases hj : j = k
    · subst hj; simp [colMat, ha, hi]
    · by_cases hij : i = j
      · subst hij; simp [colMat, hj, Ne.symm hj]
      · simp [colMat, hj, hij, Ne.symm hj]

theorem exch_self (z : I → V) (i : I) : exch F z i i = 0 := by
  simp [exch]

theorem exch_skew (z : I → V) (i j : I) : exch F z i j = -exch F z j i := by
  simp [exch]

/-- Moving the earliest member `w k` to `-c (w k)` does not change the exchange matrix. -/
theorem exch_move (H : EulerFrame F c h S) (w : I → V) (k : I)
    (hsp : ∀ x : V, ∃ a : I → ℝ, x = ∑ i, a i • w i) (hQ : IsUnit (gram F w).det)
    (hk : ∀ i, F (w k) (w i) = if k = i then 1 else 0) :
    (∀ x : V, ∃ a : I → ℝ, x = ∑ i, a i • Function.update w k (-(c (w k))) i) ∧
      IsUnit (gram F (Function.update w k (-(c (w k))))).det ∧
      exch F (Function.update w k (-(c (w k)))) = exch F w := by
  obtain ⟨g, hg⟩ := hsp (-(c (w k)))
  have hgk : g k = 1 := by
    have h1 : F (w k) (-(c (w k))) = 1 := by rw [H.shift, hk, if_pos rfl]
    rw [hg, apply_sum_right, Finset.sum_eq_single k (fun i _ hi => by
      rw [hk, if_neg hi.symm, mul_zero]) (by simp), hk, if_pos rfl, mul_one] at h1
    exact h1
  have hgQ : ∀ i, g i = (gram F w)⁻¹ i k := by
    have h1 : gram F w *ᵥ g = Pi.single k 1 := by
      funext j
      have h2 : F (w j) (-(c (w k))) = F (w k) (w j) := H.shift _ _
      rw [hg, apply_sum_right, hk] at h2
      simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply]
      rw [Pi.single_apply, show (if j = k then (1 : ℝ) else 0) = if k = j then 1 else 0 by
        simp [eq_comm], ← h2]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    intro i
    have h2 : (gram F w)⁻¹ *ᵥ (gram F w *ᵥ g) = g := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mulVec]
    rw [h1, Matrix.mulVec_single_one] at h2
    exact (congrFun h2 i).symm
  have hrow : ∀ i, (gram F w)⁻¹ k i = if k = i then 1 else 0 := by
    intro i
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv _ hQ) k) i
    rw [Matrix.mul_apply, Finset.sum_eq_single k (fun j _ hj => by
      simp only [gram, Matrix.of_apply]; rw [hk, if_neg hj.symm, zero_mul]) (by simp)] at h1
    simp only [gram, Matrix.of_apply] at h1
    rw [hk, if_pos rfl, one_mul, Matrix.one_apply] at h1
    exact h1
  have hBk : ∀ i, i ≠ k → exch F w i k = g i := by
    intro i hi
    rw [exch, Matrix.sub_apply, Matrix.transpose_apply, hrow, if_neg hi.symm, sub_zero, hgQ]
  have hnew : ∀ j, Function.update w k (-(c (w k))) j = ∑ i, colMat k g i j • w i := by
    intro j
    by_cases hj : j = k
    · subst hj; rw [Function.update_self, hg]; simp [colMat]
    · rw [Function.update_of_ne hj, Finset.sum_eq_single j]
      · simp [colMat, hj]
      · intro i _ hi; simp [colMat, hj, hi]
      · simp
  let g' : I → ℝ := fun i => if i = k then 1 else -g i
  have hHH : colMat k g * colMat k g' = 1 := by
    ext i j
    rw [colMat_mul_apply]
    by_cases hi : i = k
    · subst hi
      rw [if_pos rfl, hgk]
      by_cases hj : j = i
      · subst hj; simp [colMat, g']
      · simp [colMat, hj, Ne.symm hj]
    · rw [if_neg hi]
      by_cases hj : j = k
      · subst hj; simp [colMat, g', hi]
      · by_cases hij : i = j
        · subst hij; simp [colMat, hj, Ne.symm hj]
        · simp [colMat, hj, hij, Ne.symm hj]
  obtain ⟨h1, h2⟩ := exch_congr (F := F) w _ _ _ hHH hnew hQ
  refine ⟨?_, h1, ?_⟩
  · intro x
    obtain ⟨a, ha⟩ := hsp x
    refine ⟨fun i => if i = k then a k else a i - a k * g i, ?_⟩
    have e : ∑ i, (if i = k then a k else a i - a k * g i) • Function.update w k (-(c (w k))) i
        = a k • (-(c (w k))) + ∑ i ∈ Finset.univ.erase k, (a i - a k * g i) • w i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≠ k := by simpa using hi
      rw [if_neg hi', Function.update_of_ne hi']
    rw [e, hg, ha, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun i => g i • w i) (Finset.mem_univ k), hgk, one_smul, smul_add,
      add_assoc, Finset.smul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← add_smul]; congr 1; ring
  · rw [h2]
    ext i j
    rw [mul_colMat_transpose_apply]
    simp only [colMat_mul_apply]
    have e1 : ∀ i, i ≠ k → exch F w k i = -g i := fun i hi => by rw [exch_skew, hBk i hi]
    have hg'k : g' k = 1 := by simp [g']
    have hg'i : ∀ i, i ≠ k → g' i = -g i := fun i hi => by simp [g', hi]
    have hBkk := exch_self (F := F) w k
    by_cases hi : i = k
    · subst hi
      by_cases hj : j = i
      · subst hj; simp [hg'k]
      · simp [hj, hg'k, hBkk]
    · by_cases hj : j = k
      · subst hj; simp [hi, hg'k, hBkk]
      · rw [if_neg hj, if_neg hi, if_neg hi, hg'i i hi, hg'i j hj, hBkk, e1 j hj, hBk i hi]; ring

/-- The frame with the members in `K` moved by `-c`. -/
def moved (c : V →ₗ[ℝ] V) (K : Finset I) (z : I → V) : I → V :=
  fun i => if i ∈ K then -(c (z i)) else z i

/-- Moving a set `K` of earliest members by `-c` does not change the exchange matrix. -/
theorem exch_moved (H : EulerFrame F c h S) (h1 : ∀ i, F (z i) (z i) = 1)
    (ht : ∀ i j, i ≠ j → τ i ≤ τ j → F (z i) (z j) = 0)
    (hsp : ∀ x : V, ∃ a : I → ℝ, x = ∑ i, a i • z i) (K : Finset I)
    (hK : ∀ i ∈ K, ∀ j ∉ K, τ i ≤ τ j) :
    (∀ x : V, ∃ a : I → ℝ, x = ∑ i, a i • moved c K z i) ∧ IsUnit (gram F (moved c K z)).det ∧
      exch F (moved c K z) = exch F z := by
  revert hK
  refine Finset.induction_on_max_value τ K ?_ ?_
  · intro _
    have : moved c ∅ z = z := by funext i; simp [moved]
    rw [this]; exact ⟨hsp, isUnit_gram h1 ht, rfl⟩
  · intro k K hkK hmax ih hK
    obtain ⟨i1, i2, i3⟩ := ih fun i hi j hj => by
      by_cases hjk : j = k
      · rw [hjk]; exact hmax i hi
      · exact hK i (Finset.mem_insert_of_mem hi) j (by simp [hjk, hj])
    have hzk : moved c K z k = z k := by simp [moved, hkK]
    have hk : ∀ i, F (moved c K z k) (moved c K z i) = if k = i then 1 else 0 := by
      intro i
      rw [hzk]
      by_cases hik : k = i
      · subst hik; rw [hzk, h1, if_pos rfl]
      · rw [if_neg hik]
        by_cases hiK : i ∈ K
        · simp only [moved, hiK, if_true]
          rw [H.shift]; exact ht i k (Ne.symm hik) (hmax i hiK)
        · simp only [moved, hiK, if_false]
          exact ht k i hik (hK k (Finset.mem_insert_self _ _) i (by simp [Ne.symm hik, hiK]))
    obtain ⟨j1, j2, j3⟩ := exch_move H (moved c K z) k i1 i2 hk
    have hup : Function.update (moved c K z) k (-(c (moved c K z k))) = moved c (insert k K) z := by
      funext i
      by_cases hik : i = k
      · subst hik; rw [Function.update_self, hzk]; simp [moved]
      · rw [Function.update_of_ne hik]; simp [moved, hik]
    rw [hup] at j1 j2 j3
    exact ⟨j1, j2, j3.trans i3⟩

/-- Moving all members of time at most `u` by `-c` gives a frame again, with those times raised by
`h + 2`. -/
theorem frame_moved (H : EulerFrame F c h S) (hz : Frame F h S z τ) (K : Finset I) (u : ℤ)
    (hK : ∀ i, i ∈ K ↔ τ i ≤ u) (hu1 : ∀ i, u - h - 1 ≤ τ i) (hu2 : ∀ i, τ i ≤ u + h + 2) :
    Frame F h S (moved c K z) (fun i => if i ∈ K then τ i + h + 2 else τ i) := by
  have h1 : ∀ i, F (z i) (z i) = 1 := fun i => H.self _ _ (hz.mem i)
  refine ⟨fun i => ?_, fun i j hij hle => ?_, fun i j => ?_, ?_⟩
  · by_cases hi : i ∈ K
    · simp only [moved, hi, if_true]; exact H.up _ _ (hz.mem i)
    · simp only [moved, hi, if_false]; exact hz.mem i
  · have hw := hz.window i j
    by_cases hi : i ∈ K <;> by_cases hj : j ∈ K <;>
      simp only [moved, hi, hj, if_true, if_false] at hle ⊢
    · rw [H.shift, H.shift]; exact hz.tri i j hij (by omega)
    · omega
    · rw [H.shift]
      have h2 := (hK j).mp hj
      have h3 : ¬ τ i ≤ u := fun h => hi ((hK i).mpr h)
      exact hz.tri j i hij.symm (by omega)
    · exact hz.tri i j hij hle
  · have a1 := hu1 i; have a2 := hu2 i; have a3 := hu1 j; have a4 := hu2 j
    have a5 := hK i; have a6 := hK j
    have hh := H.hh
    by_cases hi : i ∈ K <;> by_cases hj : j ∈ K <;> simp only [hi, hj, if_true, if_false]
    · have := hz.window i j; omega
    · have := hz.window i j; omega
    · have := a6.mp hj
      have : ¬ τ i ≤ u := fun h => hi (a5.mpr h)
      omega
    · exact hz.window i j
  · refine (exch_moved H h1 hz.tri hz.span K fun i hi j hj => ?_).1
    have := (hK i).mp hi
    have : ¬ τ j ≤ u := fun h => hj ((hK j).mpr h)
    omega

/-- The exchange coefficients are the entries of the exchange matrix. -/
theorem flip_coeff (H : EulerFrame F c h S) (hz : Frame F h S z τ) (hz' : Frame F h S z' τ')
    (hag : ∀ i, i ≠ k → z' i = z i ∧ τ' i = τ i) (huv : τ k < τ' k) (hvu : τ' k ≤ τ k + h + 1)
    (a : I → ℝ) (ha : z' k = ∑ i, a i • z i) (i : I) (hi : i ≠ k) :
    a i = max (-exch F z i k) 0 := by
  classical
  have h1 : ∀ i, F (z i) (z i) = 1 := fun i => H.self _ _ (hz.mem i)
  have ht := hz.tri
  have hh := H.hh
  obtain ⟨hak, hpair, hsupp⟩ := flip_rel H hz hz' hag huv hvu a ha
  have hQ := isUnit_gram h1 ht
  by_cases hin : τ k < τ i ∧ τ i < τ' k
  ·
    have hB : exch F z i k = (gram F z)⁻¹ i k := by
      rw [exch, Matrix.sub_apply, Matrix.transpose_apply,
        inv_tri h1 ht k i hi.symm hin.1.le, sub_zero]
    have h2 : (gram F z)⁻¹ i k + a i = 0 := by
      refine solve_lo h1 ht (fun i => (gram F z)⁻¹ i k + a i) {j | τ j ≤ τ' k}
        (fun j hj l hl => ?_) (fun j hj => ?_) i hin.2.le
      · have hj' : τ j ≤ τ' k := hj
        show τ l ≤ τ' k
        omega
      · have hj' : τ j ≤ τ' k := hj
        simp only [add_smul, Finset.sum_add_distrib]
        rw [map_add, right_dual hQ, ← ha]
        by_cases hjk : j = k
        · rw [if_pos hjk, hjk, hpair]; ring
        · rw [if_neg hjk]
          have := hz'.tri j k hjk (by rw [(hag j hjk).2]; exact hj')
          rw [(hag j hjk).1] at this
          rw [this, add_zero]
    have h3 := (hsupp i hi).1
    rw [hB, max_eq_left (by linarith)]
    linarith
  ·
    have ha0 : a i = 0 := by
      by_contra h0; exact hin ((hsupp i hi).2 h0)
    rw [ha0]
    suffices hpos : 0 ≤ exch F z i k by rw [max_eq_right (by linarith)]
    let K : Finset I := Finset.univ.filter fun j => τ j ≤ τ k
    let K' : Finset I := Finset.univ.filter fun j => τ' j ≤ τ k
    have hKm : ∀ j, j ∈ K ↔ τ j ≤ τ k := fun j => by simp [K]
    have hKm' : ∀ j, j ∈ K' ↔ τ' j ≤ τ k := fun j => by simp [K']
    have hkK : k ∈ K := (hKm k).mpr le_rfl
    have hkK' : k ∉ K' := fun h => by have := (hKm' k).mp h; omega
    have hw := frame_moved H hz K (τ k) hKm
      (fun j => by have := hz.window j k; omega) (fun j => by have := hz.window k j; omega)
    have hw' := frame_moved H hz' K' (τ k) hKm'
      (fun j => by have := hz'.window j k; omega) (fun j => by
        by_cases hj : j = k
        · rw [hj]; omega
        · rw [(hag j hj).2]; have := hz.window k j; omega)
    have hBw : exch F (moved c K z) = exch F z :=
      (exch_moved H h1 ht hz.span K fun i hi j hj => by
        have := (hKm i).mp hi
        have : ¬ τ j ≤ τ k := fun h => hj ((hKm j).mpr h)
        omega).2.2
    have hKK : ∀ j, j ≠ k → (j ∈ K' ↔ j ∈ K) := fun j hj => by
      rw [hKm, hKm', (hag j hj).2]
    have hag' : ∀ j, j ≠ k → moved c K z j = moved c K' z' j ∧
        (fun i => if i ∈ K then τ i + h + 2 else τ i) j =
          (fun i => if i ∈ K' then τ' i + h + 2 else τ' i) j := by
      intro j hj
      simp only [moved, hKK j hj, (hag j hj).1, (hag j hj).2, and_self]
    set σ : I → ℤ := fun i => if i ∈ K then τ i + h + 2 else τ i with hσ
    set σ' : I → ℤ := fun i => if i ∈ K' then τ' i + h + 2 else τ' i with hσ'
    have hσk : σ k = τ k + h + 2 := by simp [hσ, hkK]
    have hσk' : σ' k = τ' k := by simp [hσ', hkK']
    set w := moved c K z with hwdef
    set w' := moved c K' z' with hwdef'
    obtain ⟨b, hb⟩ := hw'.span (w k)
    obtain ⟨hbk, hbpair, hbsupp⟩ := flip_rel H hw' hw hag' (by rw [hσk, hσk']; omega)
      (by rw [hσk, hσk']; omega) b hb
    have g1 : ∀ i, F (w i) (w i) = 1 := fun i => H.self _ _ (hw.mem i)
    have gt := hw.tri
    have hσi : σ' k ≤ σ i := by
      rw [hσk']
      by_cases hiK : i ∈ K
      · simp only [hσ, hiK, if_true]
        have := hz'.window i k
        rw [(hag i hi).2] at this; omega
      · simp only [hσ, hiK, if_false]
        have : ¬ τ i ≤ τ k := fun h => hiK ((hKm i).mpr h)
        by_contra hcon
        exact hin ⟨by omega, by omega⟩
    have hσle : σ i ≤ σ k := by
      rw [hσk]
      by_cases hiK : i ∈ K
      · simp only [hσ, hiK, if_true]; have := (hKm i).mp hiK; omega
      · simp only [hσ, hiK, if_false]; have := hz.window k i; omega
    have hQw := isUnit_gram g1 gt
    have hB : exch F w i k = -(gram F w)⁻¹ k i := by
      rw [exch, Matrix.sub_apply, Matrix.transpose_apply, inv_tri g1 gt i k hi hσle, zero_sub]
    have hrel : w' k = ∑ j, (fun j => if j = k then -1 else b j) j • w j := by
      have e1 : w k = -w' k + ∑ j ∈ Finset.univ.erase k, b j • w' j := by
        rw [hb, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hbk, neg_one_smul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [if_true]
      have e2 : ∑ j ∈ Finset.univ.erase k, (if j = k then (-1 : ℝ) else b j) • w j
          = ∑ j ∈ Finset.univ.erase k, b j • w' j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≠ k := by simpa using hj
        rw [if_neg hj', (hag' j hj').1]
      rw [e2, e1, neg_one_smul]; abel
    have h2 : (gram F w)⁻¹ k i + (if i = k then -1 else b i) = 0 := by
      refine solve_hi g1 gt (fun j => (gram F w)⁻¹ k j + (if j = k then -1 else b j))
        {j | σ' k ≤ σ j} (fun j hj l hl => ?_) (fun j hj => ?_) i hσi
      · have hj' : σ' k ≤ σ j := hj
        show σ' k ≤ σ l
        omega
      · have hj' : σ' k ≤ σ j := hj
        simp only [add_smul, Finset.sum_add_distrib]
        rw [map_add, LinearMap.add_apply, left_dual hQw, ← hrel]
        by_cases hjk : j = k
        · rw [if_pos hjk.symm, hjk, hbpair]; ring
        · rw [if_neg (Ne.symm hjk)]
          have := hw'.tri k j (Ne.symm hjk) (by rw [← (hag' j hjk).2]; exact hj')
          rw [← (hag' j hjk).1] at this
          rw [this, add_zero]
    rw [if_neg hi] at h2
    rw [← hBw, hB]
    have := (hbsupp i hi).1
    linarith

/-- Matrix mutation over the reals, in the form of 1.5. -/
theorem flip_exch (H : EulerFrame F c h S) (hz : Frame F h S z τ) (hz' : Frame F h S z' τ')
    (hag : ∀ i, i ≠ k → z' i = z i ∧ τ' i = τ i) (huv : τ k < τ' k) (hvu : τ' k ≤ τ k + h + 1)
    (i j : I) : exch F z' i j = if i = k ∨ j = k then -exch F z i j else
      exch F z i j + (exch F z i k)⁺ * (exch F z k j)⁺ - (exch F z i k)⁻ * (exch F z k j)⁻ := by
  classical
  have h1 : ∀ i, F (z i) (z i) = 1 := fun i => H.self _ _ (hz.mem i)
  obtain ⟨a, ha⟩ := hz.span (z' k)
  obtain ⟨hak, -, -⟩ := flip_rel H hz hz' hag huv hvu a ha
  have hc := flip_coeff H hz hz' hag huv hvu a ha
  have hnew : ∀ j, z' j = ∑ i, colMat k a i j • z i := by
    intro j
    by_cases hj : j = k
    · subst hj; rw [ha]; simp [colMat]
    · rw [(hag j hj).1, Finset.sum_eq_single j]
      · simp [colMat, hj]
      · intro i _ hi; simp [colMat, hj, hi]
      · simp
  obtain ⟨-, h2⟩ := exch_congr (F := F) z z' _ _ (colMat_mul_self k a hak) hnew
    (isUnit_gram h1 hz.tri)
  rw [h2, mul_colMat_transpose_apply]
  simp only [colMat_mul_apply]
  have hkk := exch_self (F := F) z k
  by_cases hi : i = k
  · subst hi
    by_cases hj : j = i
    · subst hj; simp [hkk]
    · simp [hj, hak, hkk]
  · by_cases hj : j = k
    · subst hj; simp [hi, hak, hkk]
    · rw [if_neg hj, if_neg hi, if_neg hi, if_neg (by simp [hi, hj]), hkk, hc i hi, hc j hj,
        exch_skew z j k, neg_neg]
      rcases le_total 0 (exch F z i k) with h3 | h3 <;>
        rcases le_total 0 (exch F z k j) with h4 | h4 <;>
        simp [posPart_def, negPart_def, h3, h4] <;> ring

/-- Two different members of a flip have different times. -/
theorem flip_time_ne (H : EulerFrame F c h S) (hz : Frame F h S z τ) (hz' : Frame F h S z' τ')
    (hag : ∀ i, i ≠ k → z' i = z i ∧ τ' i = τ i) (hne : z' k ≠ z k) : τ k ≠ τ' k := by
  intro he
  have h1 : ∀ i, F (z i) (z i) = 1 := fun i => H.self _ _ (hz.mem i)
  have hh := H.hh
  obtain ⟨a, ha⟩ := hz.span (z' k)
  have e1 : F (z k) (z' k) = 0 := le_antisymm
    (H.nonpos _ _ _ _ (hz.mem k) (hz'.mem k) he.le (by omega) (fun _ h => hne h.symm))
    (H.nonneg (hz.mem k) (hz'.mem k) (by omega) (by omega))
  have e2 : F (z' k) (z k) = 0 := le_antisymm
    (H.nonpos _ _ _ _ (hz'.mem k) (hz.mem k) he.ge (by omega) (fun _ h => hne h))
    (H.nonneg (hz'.mem k) (hz.mem k) (by omega) (by omega))
  have h0 : ∀ i, a i = 0 := by
    intro i
    rcases le_total (τ i) (τ k) with hi | hi
    · refine solve_lo h1 hz.tri a {j | τ j ≤ τ k} (fun j hj l hl => ?_) (fun j hj => ?_) i hi
      · have hj' : τ j ≤ τ k := hj
        show τ l ≤ τ k
        omega
      · have hj' : τ j ≤ τ k := hj
        rw [← ha]
        by_cases hjk : j = k
        · rw [hjk, e1]
        · have := hz'.tri j k hjk (by rw [(hag j hjk).2]; omega)
          rwa [(hag j hjk).1] at this
    · refine solve_hi h1 hz.tri a {j | τ k ≤ τ j} (fun j hj l hl => ?_) (fun j hj => ?_) i hi
      · have hj' : τ k ≤ τ j := hj
        show τ k ≤ τ l
        omega
      · have hj' : τ k ≤ τ j := hj
        rw [← ha]
        by_cases hjk : j = k
        · rw [hjk, e2]
        · have := hz'.tri k j (Ne.symm hjk) (by rw [(hag j hjk).2]; omega)
          rwa [(hag j hjk).1] at this
  have h2 := H.self _ _ (hz'.mem k)
  rw [ha, Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_smul]] at h2
  simp at h2

theorem coord_unique (H : EulerFrame F c h S) (hz : Frame F h S z τ) (a b : I → ℝ)
    (he : ∑ i, a i • z i = ∑ i, b i • z i) : a = b := by
  have h1 : ∀ i, F (z i) (z i) = 1 := fun i => H.self _ _ (hz.mem i)
  funext i
  have := solve_hi h1 hz.tri (fun i => a i - b i) Set.univ (fun _ _ _ _ => Set.mem_univ _)
    (fun j _ => by simp only [sub_smul, Finset.sum_sub_distrib]; rw [he, sub_self]; simp) i
    (Set.mem_univ i)
  linarith

/-- **The reference flip.** Two frames in one window agree off `k` and differ at `k`. Then the exchange
matrix mutates at `k`; and for a lifted root `y` with all times of both frames in `[t - h - 1, t + 1]`, the
coordinates `b` of `y` in the old frame become the coordinates `b'` in the new frame by the rule
`b' k = -b k`, `b' i = b i + (s * B i k)⁺ * b k`, where `s` is a sign of `b k`. -/
theorem flip_main (H : EulerFrame F c h S) (hz : Frame F h S z τ) (hz' : Frame F h S z' τ')
    (hag : ∀ i, i ≠ k → z' i = z i ∧ τ' i = τ i) (hne : z' k ≠ z k)
    {t : ℤ} {y : V} (hy : y ∈ S t) (hw : ∀ i, t - h - 1 ≤ τ i ∧ τ i ≤ t + 1)
    (hw' : ∀ i, t - h - 1 ≤ τ' i ∧ τ' i ≤ t + 1)
    (hd : ∀ i j, τ' i ≤ τ j + h + 1 ∧ τ i ≤ τ' j + h + 1) :
    (∀ i j, exch F z' i j = if i = k ∨ j = k then -exch F z i j else
      exch F z i j + (exch F z i k)⁺ * (exch F z k j)⁺ - (exch F z i k)⁻ * (exch F z k j)⁻) ∧
    ∀ b b' : I → ℝ, y = ∑ i, b i • z i → y = ∑ i, b' i • z' i →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * b k ∧ b' k = -b k ∧
        ∀ i, i ≠ k → b' i = b i + max (s * exch F z i k) 0 * b k := by
  classical
  have hag' : ∀ i, i ≠ k → z i = z' i ∧ τ i = τ' i := fun i hi =>
    ⟨(hag i hi).1.symm, (hag i hi).2.symm⟩
  have e1 := hw k; have e2 := hw' k; have e3 := hd k k
  have change : ∀ (x x' : I → V) (a : I → ℝ), (∀ i, i ≠ k → x' i = x i) → a k = -1 →
      x' k = ∑ i, a i • x i → ∀ b : I → ℝ, ∑ i, b i • x i =
        ∑ i, (if i = k then -b k else b i + a i * b k) • x' i := by
    intro x x' a hx hak ha b
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun i => (if i = k then -b k else b i + a i * b k) • x' i)
        (Finset.mem_univ k)]
    simp only [if_true]
    have h2 : ∑ i ∈ Finset.univ.erase k, (if i = k then -b k else b i + a i * b k) • x' i
        = ∑ i ∈ Finset.univ.erase k, b i • x i + b k • ∑ i ∈ Finset.univ.erase k, a i • x i := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≠ k := by simpa using hi
      rw [if_neg hi', hx i hi', smul_smul, ← add_smul]; congr 1; ring
    rw [h2, ha, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hak, neg_one_smul, smul_add,
      smul_neg, neg_smul, neg_smul]
    abel
  rcases lt_or_gt_of_ne (flip_time_ne H hz hz' hag hne) with huv | huv
  ·
    refine ⟨flip_exch H hz hz' hag huv (by omega), fun b b' hb hb' => ?_⟩
    obtain ⟨a, ha⟩ := hz.span (z' k)
    obtain ⟨hak, -, -⟩ := flip_rel H hz hz' hag huv (by omega) a ha
    have hc := flip_coeff H hz hz' hag huv (by omega) a ha
    have hp := pivot_nonpos H hz hz' hag huv (by omega) hy e1.1 e2.2 b hb
    have hch := change z z' a (fun i hi => (hag i hi).1) hak ha b
    have hbb := coord_unique H hz' b' _ (hb'.symm.trans (hb.trans hch))
    refine ⟨-1, Or.inr rfl, by linarith, by rw [hbb]; simp, fun i hi => ?_⟩
    rw [hbb]; simp only [if_neg hi]
    rw [hc i hi, neg_one_mul]
  ·
    have hE := flip_exch H hz' hz hag' huv (by omega)
    have hk1 : ∀ i, exch F z i k = -exch F z' i k := fun i => by rw [hE]; simp
    have hk2 : ∀ i, exch F z k i = -exch F z' k i := fun i => by rw [hE]; simp
    refine ⟨fun i j => ?_, fun b b' hb hb' => ?_⟩
    · split_ifs with h
      · rw [hE, if_pos h, neg_neg]
      · rw [hk1, hk2, hE i j, if_neg h, posPart_neg, posPart_neg, negPart_neg, negPart_neg]; ring
    · obtain ⟨a, ha⟩ := hz'.span (z k)
      obtain ⟨hak, -, -⟩ := flip_rel H hz' hz hag' huv (by omega) a ha
      have hc := flip_coeff H hz' hz hag' huv (by omega) a ha
      have hp := pivot_nonpos H hz' hz hag' huv (by omega) hy e2.1 e1.2 b' hb'
      have hch := change z' z a (fun i hi => (hag' i hi).1) hak ha b'
      have hbb := coord_unique H hz b _ (hb.symm.trans (hb'.trans hch))
      have hbk : b k = -b' k := by rw [hbb]; simp
      refine ⟨1, Or.inl rfl, by linarith, by linarith, fun i hi => ?_⟩
      have h3 : b i = b' i + a i * b' k := by rw [hbb]; simp only [if_neg hi]
      rw [one_mul, hk1, ← hc i hi, hbk]; linarith

end Exchange

end L73EF

namespace L73W

open Real F1 F16

section Kit

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "c" => χ.prod true * χ.prod false

/-- `a ↦ x_a = (1 - c)⁻¹ a` as a linear map. -/
noncomputable def resolv : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) where
  toFun := xv χ
  map_add' := F48.XApi.xv_add cs χ
  map_smul' := fun r a => F48.XApi.xv_smul cs χ r a

noncomputable def eul : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) →ₗ[ℝ] ℝ :=
  (2 : ℝ) • LinearMap.compl₂ (F16.CoxeterMatrix.geometricForm M) (resolv cs χ)

/-- The Coxeter element `c = c_b c_w` as a linear map. -/
noncomputable def coxMap : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := σ c

/-- The lifted roots of time `t`: `c ^ k (-α_j)` at time `2k` for `j` white, `c ^ k (α_j)` at time
`2k + 1` for `j` black. -/
def liftedAt (t : ℤ) : Set (B →₀ ℝ) :=
  {v | ∃ (k : ℤ) (j : B), (χ.colour j = false ∧ t = 2 * k ∧ v = σ (c ^ k) (-simpleRoot j)) ∨
    (χ.colour j = true ∧ t = 2 * k + 1 ∧ v = σ (c ^ k) (simpleRoot j))}

omit [DecidableEq B] in
theorem eul_apply (x y : B →₀ ℝ) : eul cs χ x y = 2 * G x (xv χ y) := rfl

omit [DecidableEq B] in
theorem eul_shift (x y : B →₀ ℝ) : eul cs χ x (-(coxMap cs χ y)) = eul cs χ y x := by
  rw [eul_apply, eul_apply, F48.XApi.xv_neg, coxMap, F48.XApi.xv_cox, map_neg,
    F48.XApi.geometricForm_cox_xv cs χ, F16.Glue.geometricForm_comm]
  ring

omit [DecidableEq B] in
theorem eul_sym (x z : B →₀ ℝ) : eul cs χ x z + eul cs χ z x = 2 * G z x := by
  rw [← eul_shift cs χ x z, eul_apply, eul_apply, F48.XApi.xv_neg, coxMap, F48.XApi.xv_cox,
    ← mul_add, ← map_add, ← sub_eq_add_neg, F48.XApi.xv_spec, F16.Glue.geometricForm_comm]

omit [DecidableEq B] in
theorem eul_cox (x y : B →₀ ℝ) : eul cs χ (σ c x) (σ c y) = eul cs χ x y := by
  rw [eul_apply, eul_apply, F48.XApi.xv_cox, F16.Glue.geometricForm_geometricRepresentation]

omit [DecidableEq B] in
theorem eul_cox_inv (x y : B →₀ ℝ) : eul cs χ (σ c⁻¹ x) (σ c⁻¹ y) = eul cs χ x y := by
  rw [← eul_cox cs χ (σ c⁻¹ x), F16.Glue.geometricRepresentation_apply_inv_apply,
    F16.Glue.geometricRepresentation_apply_inv_apply]

omit [DecidableEq B] in
theorem eul_cox_zpow (k : ℤ) (x y : B →₀ ℝ) :
    eul cs χ (σ (c ^ k) x) (σ (c ^ k) y) = eul cs χ x y := by
  induction k using Int.induction_on with
  | zero => simp [F16.Glue.geometricRepresentation_one_apply]
  | succ n ih =>
    rw [_root_.zpow_add_one, (Commute.refl c).zpow_left n |>.eq,
      F16.Glue.geometricRepresentation_mul_apply cs c (c ^ (n : ℤ)) x,
      F16.Glue.geometricRepresentation_mul_apply cs c (c ^ (n : ℤ)) y, eul_cox, ih]
  | pred n ih =>
    rw [_root_.zpow_sub_one, ((Commute.refl c).inv_right.zpow_left (-(n : ℤ))).eq,
      F16.Glue.geometricRepresentation_mul_apply cs c⁻¹ (c ^ (-(n : ℤ))) x,
      F16.Glue.geometricRepresentation_mul_apply cs c⁻¹ (c ^ (-(n : ℤ))) y, eul_cox_inv, ih]

/-- Pairing with a white negative simple root at time `0`. -/
theorem eul_white {j : B} (hj : χ.colour j = false) (y : B →₀ ℝ) :
    eul cs χ (-simpleRoot j) y = -y j := by
  have h := F72.Prim.coxOn_coord cs χ Finset.univ y (xv χ y) (F48.XApi.xv_spec cs χ y)
    (Finset.mem_univ j)
  simp only [hj, Bool.false_eq_true, ite_false] at h
  rw [map_neg, LinearMap.neg_apply, eul_apply, h]

/-- Pairing with `c⁻¹ α_j` (time `-1`), `j` black. -/
theorem eul_black {j : B} (hj : χ.colour j = true) (y : B →₀ ℝ) :
    eul cs χ (simpleRoot j) (σ c y) = -y j := by
  have h := F72.Prim.coxOn_coord cs χ Finset.univ y (xv χ y) (F48.XApi.xv_spec cs χ y)
    (Finset.mem_univ j)
  simp only [hj, ite_true] at h
  have h2 := eul_shift cs χ (simpleRoot j) y
  rw [map_neg, coxMap] at h2
  have h3 := eul_sym cs χ (simpleRoot j) y
  rw [eul_apply, h, F16.Glue.geometricForm_comm y] at h3
  linarith

omit [DecidableEq B] [Finite W] in
theorem lifted_cast {t t' : ℤ} (e : t = t') {x : B →₀ ℝ} (hx : x ∈ liftedAt cs χ t) :
    x ∈ liftedAt cs χ t' := e ▸ hx

omit [DecidableEq B] [Finite W] in
theorem liftedAt_zpow {t : ℤ} {x : B →₀ ℝ} (hx : x ∈ liftedAt cs χ t) (m : ℤ) :
    σ (c ^ m) x ∈ liftedAt cs χ (t + 2 * m) := by
  obtain ⟨k, j, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩ := hx
  · refine ⟨m + k, j, Or.inl ⟨h1, by omega, ?_⟩⟩
    rw [_root_.zpow_add, F16.Glue.geometricRepresentation_mul_apply]
  · refine ⟨m + k, j, Or.inr ⟨h1, by omega, ?_⟩⟩
    rw [_root_.zpow_add, F16.Glue.geometricRepresentation_mul_apply]

omit [DecidableEq B] in
theorem rphi_below (hM : IsIrreducible M) {p : ℕ} {a : B →₀ ℝ} (ha : a ∈ lev χ p)
    (hp : p < χ.order) : Rphi χ a = σ c a := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  have htop := F44.top_levels cs χ hL
  refine F44.Vert.rphi_other χ ?_ ?_
  · intro hh
    have hm : a ∈ lev χ χ.order := htop.1.symm ▸ hh
    have := F72.Lev.lev_unique cs hM χ ha hm (by omega) (by omega)
    omega
  · intro hh
    have hm : a ∈ lev χ (χ.order + 1) := htop.2.symm ▸ hh
    have := F72.Lev.lev_unique cs hM χ ha hm (by omega) (by omega)
    omega

omit [DecidableEq B] in
/-- A label of level `p ≤ h + 1` is a lifted root of time `p`. -/
theorem lev_lifted (hM : IsIrreducible M) (p : ℕ) : ∀ a, a ∈ lev χ p → p ≤ χ.order + 1 →
    a ∈ liftedAt cs χ p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro a ha hp
    rcases p with _ | _ | p
    · obtain ⟨j, hj, rfl⟩ := (F48.Levels.mem_lev_zero_iff χ a).mp ha
      exact ⟨0, j, Or.inl ⟨hj, by simp, by simp [F16.Glue.geometricRepresentation_one_apply]⟩⟩
    · obtain ⟨j, hj, rfl⟩ := (F48.Levels.mem_lev_one_iff χ a).mp ha
      exact ⟨0, j, Or.inr ⟨hj, by simp, by simp [F16.Glue.geometricRepresentation_one_apply]⟩⟩
    · obtain ⟨b, hb, rfl⟩ := F72.Prim.lev_down χ ha (by omega)
      have hb' : b ∈ lev χ p := by simpa using hb
      rw [rphi_below cs χ hM hb' (by omega)]
      have := liftedAt_zpow cs χ (ih p (by omega) b hb' (by omega)) 1
      rw [zpow_one] at this
      exact lifted_cast cs χ (by push_cast; ring) this

omit [DecidableEq B] in
/-- Conversely, a lifted root of time `p`, `0 ≤ p ≤ h + 1`, is a label of level `p`. -/
theorem lifted_lev (hM : IsIrreducible M) (p : ℕ) : ∀ a, a ∈ liftedAt cs χ p → p ≤ χ.order + 1 →
    a ∈ lev χ p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro a ha hp
    rcases p with _ | _ | p
    · obtain ⟨k, j, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩ := ha
      · have : k = 0 := by push_cast at h2; omega
        subst this
        rw [zpow_zero, F16.Glue.geometricRepresentation_one_apply]
        exact (F48.Levels.mem_lev_zero_iff χ _).mpr ⟨j, h1, rfl⟩
      · push_cast at h2; omega
    · obtain ⟨k, j, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩ := ha
      · push_cast at h2; omega
      · have : k = 0 := by push_cast at h2; omega
        subst this
        rw [zpow_zero, F16.Glue.geometricRepresentation_one_apply]
        exact (F48.Levels.mem_lev_one_iff χ _).mpr ⟨j, h1, rfl⟩
    · have h1 := liftedAt_zpow cs χ ha (-1)
      rw [_root_.zpow_neg_one] at h1
      have h2 : σ c⁻¹ a ∈ lev χ p := ih p (by omega) _
        (lifted_cast cs χ (by push_cast; ring) h1) (by omega)
      have h3 := F72.Prim.Rphi_mem_lev χ h2
      rwa [rphi_below cs χ hM h2 (by omega), F16.Glue.geometricRepresentation_apply_inv_apply] at h3

omit [DecidableEq B] [Finite W] in
theorem cox_pow_order : c ^ (χ.order : ℤ) = 1 := by
  rw [zpow_natCast]; exact pow_orderOf_eq_one _

omit [DecidableEq B] in
theorem lifted_neg (hM : IsIrreducible M) {t : ℤ} {x : B →₀ ℝ} (hx : x ∈ liftedAt cs χ t) :
    -x ∈ liftedAt cs χ (t + χ.order) := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  obtain ⟨k, j, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩ := hx
  · have h3 := lev_lifted cs χ hM _ _ (F48.Levels.simpleRoot_mem_lev_order cs χ hL h1) (by omega)
    have h4 := liftedAt_zpow cs χ h3 k
    rw [map_neg, neg_neg]
    exact lifted_cast cs χ (by rw [h2]; ring) h4
  · have h3 := lev_lifted cs χ hM _ _ (F48.Levels.neg_simpleRoot_mem_lev_order_succ cs χ hL h1) le_rfl
    have h4 := liftedAt_zpow cs χ h3 k
    rw [map_neg] at h4
    exact lifted_cast cs χ (by rw [h2]; push_cast; ring) h4

omit [DecidableEq B] in
theorem lifted_neg' (hM : IsIrreducible M) {t : ℤ} {x : B →₀ ℝ} (hx : x ∈ liftedAt cs χ t) :
    -x ∈ liftedAt cs χ (t - χ.order) := by
  have h1 := liftedAt_zpow cs χ (lifted_neg cs χ hM hx) (-(χ.order : ℤ))
  rw [_root_.zpow_neg, cox_pow_order, inv_one, F16.Glue.geometricRepresentation_one_apply] at h1
  exact lifted_cast cs χ (by ring) h1

omit [DecidableEq B] [Finite W] in
theorem lifted_root {t : ℤ} {x : B →₀ ℝ} (hx : x ∈ liftedAt cs χ t) : x ∈ roots cs := by
  obtain ⟨k, j, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := hx
  · rw [map_neg]
    exact (F16.Glue.neg_mem_roots_iff cs _).mpr ⟨_, j, rfl⟩
  · exact ⟨_, j, rfl⟩

omit [DecidableEq B] in
theorem root_lifted (hM : IsIrreducible M) {x : B →₀ ℝ} (hx : x ∈ roots cs) :
    ∃ t, x ∈ liftedAt cs χ t := by
  rcases (F9.Glue.root_nonneg_or_nonpos cs x hx).1 with h | h
  · obtain ⟨p, _, hp, hxp⟩ := F72.Lev.exists_lev cs hM χ (a := x) ⟨hx, h⟩
    exact ⟨_, lev_lifted cs χ hM p x hxp (by omega)⟩
  · obtain ⟨p, _, hp, hxp⟩ := F72.Lev.exists_lev cs hM χ (a := -x)
      ⟨(F16.Glue.neg_mem_roots_iff cs x).mpr hx, fun i => by have := h i; simpa using this⟩
    have := lifted_neg cs χ hM (lev_lifted cs χ hM p _ hxp (by omega))
    rw [neg_neg] at this
    exact ⟨_, this⟩

/-- A label of level `p ≤ h + 1` has a nonnegative coefficient at `α_j`, unless it is `-α_j`. -/
theorem lev_coeff (hM : IsIrreducible M) {p : ℕ} {a : B →₀ ℝ} (ha : a ∈ lev χ p)
    (hp : p ≤ χ.order + 1) (j : B) (hne : a ≠ -simpleRoot j) : 0 ≤ a j := by
  have hA := F48.Levels.mem_aPos_of_mem_lev cs χ (F72.Rot.levelsL1_of cs hM χ) hp ha
  rcases (F44.Bridge.mem_aPos cs a).mp hA with h | ⟨i, rfl⟩
  · exact h.2 j
  · have hij : i ≠ j := by rintro rfl; exact hne rfl
    simp [simpleRoot, hij]

theorem eul_black_black {i j : B} (h1 : χ.colour j = true) (h3 : χ.colour i = true) (hij : i ≠ j) :
    eul cs χ (simpleRoot j) (simpleRoot i) = 0 := by
  have h8 := F72.Prim.coxOn_coord cs χ Finset.univ (simpleRoot i) (xv χ (simpleRoot i))
    (F48.XApi.xv_spec cs χ (simpleRoot i)) (Finset.mem_univ j)
  simp only [h1, ite_true] at h8
  rw [eul_apply, h8,
    F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hij) (h1.trans h3.symm)]
  simp [simpleRoot, hij]

/-- The sign of the Euler form of an earlier against a later lifted root in one window. -/
theorem eul_nonpos (hM : IsIrreducible M) (u v : ℤ) (x y : B →₀ ℝ) (hx : x ∈ liftedAt cs χ u)
    (hy : y ∈ liftedAt cs χ v) (huv : u ≤ v) (hvu : v ≤ u + χ.order + 1) (hne : u = v → x ≠ y) :
    eul cs χ x y ≤ 0 := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  obtain ⟨k, j, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩ := hx
  ·
    have hy' := liftedAt_zpow cs χ hy (-k)
    obtain ⟨q, hq⟩ : ∃ q : ℕ, v + 2 * -k = q := ⟨(v + 2 * -k).toNat, by omega⟩
    rw [hq] at hy'
    have hq' : q ≤ χ.order + 1 := by omega
    have hyl := lifted_lev cs χ hM q _ hy' hq'
    have hyy : y = σ (c ^ k) (σ (c ^ (-k)) y) := by
      rw [_root_.zpow_neg, F16.Glue.geometricRepresentation_apply_inv_apply]
    rw [hyy, eul_cox_zpow, eul_white cs χ h1]
    have hne' : σ (c ^ (-k)) y ≠ -simpleRoot j := by
      intro h
      rw [h] at hyl
      have h0 : -simpleRoot j ∈ lev χ 0 := (F48.Levels.mem_lev_zero_iff χ _).mpr ⟨j, h1, rfl⟩
      have := F72.Lev.lev_unique cs hM χ hyl h0 hq' (by omega)
      exact hne (by omega) (by rw [hyy, h])
    have := lev_coeff cs χ hM hyl hq' j hne'
    linarith
  ·
    have hyy : y = σ (c ^ k) (σ c (σ (c ^ (-(k + 1))) y)) := by
      rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply,
        ← _root_.zpow_add_one, ← _root_.zpow_add]
      simp [F16.Glue.geometricRepresentation_one_apply]
    rw [hyy, eul_cox_zpow, eul_black cs χ h1]
    by_cases hv : v = u
    ·
      subst hv
      obtain ⟨k', i, ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩⟩ := hy
      · omega
      · have hkk : k' = k := by omega
        subst hkk
        have hij : i ≠ j := by rintro rfl; exact hne rfl h5.symm
        have h6 := eul_black cs χ h1 (σ (c ^ (-(k' + 1))) y)
        have h7 : σ c (σ (c ^ (-(k' + 1))) y) = simpleRoot i := by
          refine F16.Glue.geometricRepresentation_apply_injective cs (c ^ k') ?_
          rw [← hyy, h5]
        rw [← h6, h7]
        exact (eul_black_black cs χ h1 h3 hij).le
    · have hy' := liftedAt_zpow cs χ hy (-(k + 1))
      have hv2 : v ≠ u := hv
      by_cases hodd : 0 ≤ v + 2 * -(k + 1)
      · obtain ⟨q, hq⟩ : ∃ q : ℕ, v + 2 * -(k + 1) = q := ⟨(v + 2 * -(k + 1)).toNat, by omega⟩
        rw [hq] at hy'
        have hq' : q ≤ χ.order := by omega
        have hyl := lifted_lev cs χ hM q _ hy' (by omega)
        have hne' : σ (c ^ (-(k + 1))) y ≠ -simpleRoot j := by
          intro h
          rw [h] at hyl
          have := F72.Lev.lev_unique cs hM χ hyl
            (F48.Levels.neg_simpleRoot_mem_lev_order_succ cs χ hL h1) (by omega) le_rfl
          omega
        have := lev_coeff cs χ hM hyl (by omega) j hne'
        linarith
      · omega

/-- The eight facts of `EulerFrame` hold for every finite irreducible Coxeter group. -/
theorem eulerFrame (hM : IsIrreducible M) :
    L73EF.EulerFrame (eul cs χ) (coxMap cs χ) (χ.order : ℤ) (liftedAt cs χ) where
  hh := by
    have : 0 < χ.order := orderOf_pos _
    omega
  shift := eul_shift cs χ
  up := fun t x hx => by
    have h := liftedAt_zpow cs χ (lifted_neg cs χ hM hx) 1
    rw [zpow_one, map_neg] at h
    exact lifted_cast cs χ (by ring) h
  neg := fun t x hx => lifted_neg cs χ hM hx
  neg' := fun t x hx => lifted_neg' cs χ hM hx
  nonpos := fun u v x y => eul_nonpos cs χ hM u v x y
  self := fun t x hx => by
    rw [eul_apply, F16.Glue.geometricForm_comm,
      F48.XApi.geometricForm_xv_self cs χ (lifted_root cs χ hx)]
    norm_num
  refl := fun u v x z hx hz => by
    have hr := lifted_root cs χ hz
    apply root_lifted cs χ hM
    rw [eul_sym, ← F44.Vert.rootRefl_apply cs hr]
    exact F16.Glue.geometricRepresentation_mem_roots cs _ (lifted_root cs χ hx)

theorem eul_compat (hM : IsIrreducible M) (p : ℕ) : ∀ (q : ℕ) (x y : B →₀ ℝ), x ∈ lev χ p →
    y ∈ lev χ q → p ≤ q → q ≤ χ.order + 1 → x ≠ y → Compat χ x y → eul cs χ x y = 0 := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro q x y hx hy hpq hq hne hxy
    rcases p with _ | _ | p
    · obtain ⟨j, hj, rfl⟩ := (F48.Levels.mem_lev_zero_iff χ x).mp hx
      rw [eul_white cs χ hj, (F72.Rot.compat_neg_simpleRoot cs χ j (hL.1 q hq hy)).mp hxy, neg_zero]
    · obtain ⟨j, hj, rfl⟩ := (F48.Levels.mem_lev_one_iff χ x).mp hx
      by_cases he : q = 1
      · subst he
        obtain ⟨i, hi, rfl⟩ := (F48.Levels.mem_lev_one_iff χ y).mp hy
        exact eul_black_black cs χ hj hi (by rintro rfl; exact hne rfl)
      · obtain ⟨v, hv, rfl⟩ := F72.Prim.lev_down χ hy (by omega)
        have hvA := hL.1 (q - 2) (by omega) hv
        have hN := F44.Vert.neg_simpleRoot_mem_aPos cs j
        rw [← F44.Vert.rphi_black χ hj] at hxy
        have hcomp := ((F72.Rot.compat_rot cs hM χ _ hN).2 v hvA).1.mpr hxy
        rw [rphi_below cs χ hM hv (by omega), eul_black cs χ hj,
          (F72.Rot.compat_neg_simpleRoot cs χ j hvA).mp hcomp, neg_zero]
    · obtain ⟨u, hu, rfl⟩ := F72.Prim.lev_down χ hx (by omega)
      obtain ⟨v, hv, rfl⟩ := F72.Prim.lev_down χ hy (by omega)
      have hu' : u ∈ lev χ p := by simpa using hu
      have huA := hL.1 p (by omega) hu'
      have hvA := hL.1 _ (by omega) hv
      have hc := ((F72.Rot.compat_rot cs hM χ u huA).2 v hvA).1.mpr hxy
      rw [rphi_below cs χ hM hv (by omega), rphi_below cs χ hM hu' (by omega), eul_cox]
      exact ih p (by omega) (q - 2) u v hu' hv (by omega) (by omega)
        (fun hh => hne (hh ▸ rfl)) hc

variable {cs} in
noncomputable def winTime (θ : ℕ) (a : B →₀ ℝ) : ℤ :=
  if HXT41.levIdx χ a ≤ θ then (HXT41.levIdx χ a : ℤ) else (HXT41.levIdx χ a : ℤ) - ((χ.order : ℤ) + 2)

omit [DecidableEq B] in
theorem winLift_mem (hM : IsIrreducible M) (θ : ℕ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    F79.winLift χ θ a ∈ liftedAt cs χ (winTime χ θ a) := by
  obtain ⟨hp, hl⟩ := HXT41.levIdx_spec cs hM χ ha
  have h1 := lev_lifted cs χ hM _ a hl hp
  unfold F79.winLift winTime
  split_ifs
  · exact h1
  · have h2 := liftedAt_zpow cs χ (lifted_neg' cs χ hM h1) (-1)
    rw [_root_.zpow_neg_one, map_neg] at h2
    exact lifted_cast cs χ (by ring) h2

theorem winLift_tri (hM : IsIrreducible M) (θ : ℕ) {x y : B →₀ ℝ} (hx : x ∈ aPos cs)
    (hy : y ∈ aPos cs) (hne : x ≠ y) (hxy : Compat χ x y) (hyx : Compat χ y x)
    (hle : winTime χ θ x ≤ winTime χ θ y) :
    eul cs χ (F79.winLift χ θ x) (F79.winLift χ θ y) = 0 := by
  obtain ⟨hp, hxl⟩ := HXT41.levIdx_spec cs hM χ hx
  obtain ⟨hq, hyl⟩ := HXT41.levIdx_spec cs hM χ hy
  unfold winTime at hle
  unfold F79.winLift
  split_ifs at hle ⊢ with h1 h2 h2
  · exact eul_compat cs χ hM _ _ x y hxl hyl (by omega) hq hne hxy
  · omega
  · have h3 := eul_shift cs χ y (-(σ c⁻¹ x))
    rw [map_neg (coxMap cs χ), neg_neg, coxMap,
      F16.Glue.geometricRepresentation_apply_inv_apply] at h3
    rw [← h3]
    exact eul_compat cs χ hM _ _ y x hyl hxl (by omega) hp hne.symm hyx
  · rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg, eul_cox_inv]
    exact eul_compat cs χ hM _ _ x y hxl hyl (by omega) hq hne hxy

variable {cs} in
/-- An enumeration of a cluster by the nodes. -/
structure IsEnum (a : B → B →₀ ℝ) : Prop where
  inj : Function.Injective a
  cluster : F74.IsCluster χ (Finset.univ.image a)

variable {cs χ}

theorem IsEnum.mem_aPos {a : B → B →₀ ℝ} (ha : IsEnum χ a) (i : B) : a i ∈ aPos cs :=
  ((F16.CpfApi.mem_gammaC_iff χ _).mp ha.cluster.1).1 (Finset.mem_image_of_mem a (Finset.mem_univ i))

theorem IsEnum.compat {a : B → B →₀ ℝ} (ha : IsEnum χ a) {i j : B} (hij : i ≠ j) :
    Compat χ (a i) (a j) :=
  ((F16.CpfApi.mem_gammaC_iff χ _).mp ha.cluster.1).2 _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
    _ (Finset.mem_image_of_mem a (Finset.mem_univ j)) fun h => hij (ha.inj h)

variable (cs χ)

omit [DecidableEq B] in
theorem winTime_bounds (hM : IsIrreducible M) (θ : ℕ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    min 0 ((θ : ℤ) - χ.order - 1) ≤ winTime χ θ a ∧
      winTime χ θ a ≤ min 0 ((θ : ℤ) - χ.order - 1) + χ.order + 1 := by
  obtain ⟨hp, -⟩ := HXT41.levIdx_spec cs hM χ ha
  unfold winTime
  split_ifs <;> omega

/-- The window lifts of a cluster form a frame. -/
theorem frame_of_cluster (hM : IsIrreducible M) (θ : ℕ) {a : B → B →₀ ℝ} (ha : IsEnum χ a) :
    L73EF.Frame (eul cs χ) (χ.order : ℤ) (liftedAt cs χ) (fun i => F79.winLift χ θ (a i))
      (fun i => winTime χ θ (a i)) := by
  have hE := eulerFrame cs χ hM
  have h1 : ∀ i, eul cs χ (F79.winLift χ θ (a i)) (F79.winLift χ θ (a i)) = 1 := fun i =>
    hE.self _ _ (winLift_mem cs χ hM θ (ha.mem_aPos i))
  have ht : ∀ i j, i ≠ j → winTime χ θ (a i) ≤ winTime χ θ (a j) →
      eul cs χ (F79.winLift χ θ (a i)) (F79.winLift χ θ (a j)) = 0 := fun i j hij hle =>
    winLift_tri cs χ hM θ (ha.mem_aPos i) (ha.mem_aPos j) (fun h => hij (ha.inj h)) (ha.compat hij)
      (ha.compat hij.symm) hle
  refine ⟨fun i => winLift_mem cs χ hM θ (ha.mem_aPos i), ht, fun i j => ?_, fun x => ?_⟩
  · have h2 := (winTime_bounds cs χ hM θ (ha.mem_aPos i))
    have h3 := (winTime_bounds cs χ hM θ (ha.mem_aPos j))
    omega
  · have hli : LinearIndependent ℝ fun i => F79.winLift χ θ (a i) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      exact L73EF.solve_hi h1 ht g Set.univ (fun _ _ _ _ => Set.mem_univ _)
        (fun j _ => by rw [hg]; simp) i (Set.mem_univ i)
    haveI : Nonempty B := hM.1
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Module.finrank_finsupp_self])
    refine ⟨b.repr x, ?_⟩
    conv_lhs => rw [← b.sum_repr x]
    simp [b]

/-- The exchange matrix of an enumerated cluster (normalized roots), read in the window `[0, h + 1]`,
where each label is its own lift. -/
noncomputable def clExch (a : B → B →₀ ℝ) : Matrix B B ℝ := L73EF.exch (eul cs χ) a

theorem winLift_top (hM : IsIrreducible M) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    F79.winLift χ (χ.order + 1) a = a := by
  obtain ⟨hp, -⟩ := HXT41.levIdx_spec cs hM χ ha
  unfold F79.winLift
  rw [ite_eq_left hp]

/-- The exchange matrix does not depend on the window. -/
theorem exch_window (hM : IsIrreducible M) (θ : ℕ) {a : B → B →₀ ℝ} (ha : IsEnum χ a) :
    L73EF.exch (eul cs χ) (fun i => F79.winLift χ θ (a i)) = clExch cs χ a := by
  have hE := eulerFrame cs χ hM
  have hf := frame_of_cluster cs χ hM θ ha
  let K : Finset B := Finset.univ.filter fun i => ¬ HXT41.levIdx χ (a i) ≤ θ
  have h := (L73EF.exch_moved hE (fun i => hE.self _ _ (hf.mem i)) hf.tri hf.span K
    (fun i hi j hj => by
      have hi' : ¬ HXT41.levIdx χ (a i) ≤ θ := by simpa [K] using hi
      have hj' : HXT41.levIdx χ (a j) ≤ θ := by simpa [K] using hj
      have := (HXT41.levIdx_spec cs hM χ (ha.mem_aPos i)).1
      simp only [winTime, hi', hj', ite_true, ite_false]
      omega)).2.2
  rw [← h, clExch]
  congr 1
  funext i
  by_cases hi : HXT41.levIdx χ (a i) ≤ θ
  · simp [L73EF.moved, K, hi, F79.winLift]
  · simp only [L73EF.moved, K, hi, F79.winLift, Finset.mem_filter, Finset.mem_univ, true_and,
      not_false_eq_true, ite_true, ite_false]
    rw [map_neg, neg_neg, coxMap, F16.Glue.geometricRepresentation_apply_inv_apply]

/-- **The reference flip for clusters.** `a`, `a'` enumerate two clusters that differ at the node `k`
only. Then the exchange matrix mutates at `k`, and the window coordinates of each label `y` over the
first cluster change by the rule of the reference flip. -/
theorem cluster_flip (hM : IsIrreducible M) {a a' : B → B →₀ ℝ} (ha : IsEnum χ a) (ha' : IsEnum χ a')
    (k : B) (hag : ∀ i, i ≠ k → a' i = a i) (hne : a' k ≠ a k) :
    (∀ i j, clExch cs χ a' i j = if i = k ∨ j = k then -clExch cs χ a i j else
      clExch cs χ a i j + (clExch cs χ a i k)⁺ * (clExch cs χ a k j)⁺ -
        (clExch cs χ a i k)⁻ * (clExch cs χ a k j)⁻) ∧
    ∀ y ∈ aPos cs, ∀ b b' : B → ℝ,
      y = ∑ i, b i • F79.winLift χ (HXT41.levIdx χ y + 1) (a i) →
      y = ∑ i, b' i • F79.winLift χ (HXT41.levIdx χ y + 1) (a' i) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * b k ∧ b' k = -b k ∧
        ∀ i, i ≠ k → b' i = b i + max (s * clExch cs χ a i k) 0 * b k := by
  have hE := eulerFrame cs χ hM
  have main : ∀ y ∈ aPos cs, _ := fun y hy => by
    set θ := HXT41.levIdx χ y + 1 with hθ
    obtain ⟨hp, hyl⟩ := HXT41.levIdx_spec cs hM χ hy
    have hy' := lev_lifted cs χ hM _ y hyl hp
    have hf := frame_of_cluster cs χ hM θ ha
    have hf' := frame_of_cluster cs χ hM θ ha'
    have hb := fun i => winTime_bounds cs χ hM θ (ha.mem_aPos i)
    have hb' := fun i => winTime_bounds cs χ hM θ (ha'.mem_aPos i)
    have hne' : F79.winLift χ θ (a' k) ≠ F79.winLift χ θ (a k) := by
      intro h
      have m1 := hf.mem k
      have m2 := hf'.mem k
      by_cases ht : winTime χ θ (a' k) = winTime χ θ (a k)
      ·
        have q1 := (HXT41.levIdx_spec cs hM χ (ha.mem_aPos k)).1
        have q2 := (HXT41.levIdx_spec cs hM χ (ha'.mem_aPos k)).1
        unfold winTime at ht
        unfold F79.winLift at h
        split_ifs at h ht with h1 h2 h2
        · exact hne h
        · omega
        · omega
        · exact hne (F16.Glue.geometricRepresentation_apply_injective cs _ (neg_injective h))
      · have h1 := hE.self _ _ m1
        rcases lt_or_gt_of_ne ht with hlt | hlt
        · have := hE.nonpos _ _ _ _ (h ▸ m2) m1 hlt.le (by have := hb k; have := hb' k; omega)
            (by omega)
          linarith
        · have := hE.nonpos _ _ _ _ m1 (h ▸ m2) hlt.le (by have := hb k; have := hb' k; omega)
            (by omega)
          linarith
    exact L73EF.flip_main hE hf hf' (k := k)
      (fun i hi => by simp only [hag i hi, and_self]) hne' hy'
      (fun i => by have := hb i; omega) (fun i => by have := hb' i; omega)
      (fun i j => by have := hb i; have := hb' i; have := hb j; have := hb' j; omega)
  refine ⟨?_, fun y hy b b' h1 h2 => ?_⟩
  · have h := (main _ (ha.mem_aPos k)).1
    simpa only [exch_window cs χ hM _ ha, exch_window cs χ hM _ ha'] using h
  · have h := (main y hy).2 b b' h1 h2
    simpa only [exch_window cs χ hM _ ha] using h

theorem init_enum : IsEnum χ (fun i : B => -(simpleRoot i : B →₀ ℝ)) := by
  classical
  have hinj : Function.Injective (fun i : B => -(simpleRoot i : B →₀ ℝ)) := fun i j h =>
    F44.Vert.simpleRoot_injective (neg_injective h)
  have hmem : Finset.univ.image (fun i : B => -(simpleRoot i : B →₀ ℝ)) ∈ gammaC χ := by
    rw [F16.CpfApi.mem_gammaC_iff]
    constructor
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact F44.Vert.neg_simpleRoot_mem_aPos cs i
    · intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      rw [F72.Rot.compat_neg_simpleRoot cs χ i (F44.Vert.neg_simpleRoot_mem_aPos cs j)]
      have hij : j ≠ i := by rintro rfl; exact hxy rfl
      simp [simpleRoot, hij]
  refine ⟨hinj, hmem, fun D hD hsub => ?_⟩
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  convert ((F60.gamma_pure cs χ) D hD).1

theorem init_exch (i j : B) : clExch cs χ (fun i : B => -(simpleRoot i : B →₀ ℝ)) i j =
    if χ.colour i = false ∧ χ.colour j = true then 2 * G (simpleRoot i) (simpleRoot j)
    else if χ.colour i = true ∧ χ.colour j = false then -(2 * G (simpleRoot i) (simpleRoot j))
    else 0 := by
  let L : Matrix B B ℝ := Matrix.of fun i j =>
    if χ.colour i = true ∧ χ.colour j = false then 2 * G (simpleRoot i) (simpleRoot j) else 0
  have hQ : L73EF.gram (eul cs χ) (fun i : B => -(simpleRoot i : B →₀ ℝ)) = 1 + L := by
    ext i j
    have h := F72.Prim.coxOn_coord cs χ Finset.univ (simpleRoot j) (xv χ (simpleRoot j))
      (F48.XApi.xv_spec cs χ (simpleRoot j)) (Finset.mem_univ i)
    simp only [L73EF.gram, Matrix.of_apply, Matrix.add_apply, L]
    rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg, eul_apply, h, Matrix.one_apply]
    have hs : (simpleRoot j : B →₀ ℝ) i = if i = j then 1 else 0 := by
      simp [simpleRoot, Finsupp.single_apply, eq_comm]
    rw [hs]
    by_cases hij : i = j
    · subst hij
      cases hi : χ.colour i <;> simp [F16.Glue.geometricForm_simpleRoot_self]
      norm_num
    · cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp [hij]
      exact F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij (hi.trans hj.symm)
  have hLL : L * L = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [L, Matrix.of_apply]
    cases hm : χ.colour m <;> simp
  have hinv : (1 + L)⁻¹ = 1 - L := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hLL]; simp
  rw [clExch, L73EF.exch, hQ, hinv]
  simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.one_apply, L, Matrix.of_apply]
  have hG := F16.Glue.geometricForm_comm (M := M) (simpleRoot i) (simpleRoot j)
  cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp [eq_comm, hG]

/-- One flip of an enumerated cluster. -/
def EnumFlip (a : B → B →₀ ℝ) (k : B) (a' : B → B →₀ ℝ) : Prop :=
  IsEnum χ a ∧ IsEnum χ a' ∧ (∀ i, i ≠ k → a' i = a i) ∧ a' k ≠ a k

/-- `R` is the pair matrix (window coordinates) of the enumerated clusters `a` (rows), `b` (columns):
Theorem W's `b j = ∑ i, R i j • (a i)^`, with the window that ends at `lev (b j) + 1`. -/
def IsPair (a b : B → B →₀ ℝ) (R : Matrix B B ℝ) : Prop :=
  ∀ j, b j = ∑ i, R i j • F79.winLift χ (HXT41.levIdx χ (b j) + 1) (a i)

theorem isPair_exists (hM : IsIrreducible M) {a : B → B →₀ ℝ} (ha : IsEnum χ a) (b : B → B →₀ ℝ) :
    ∃ R, IsPair cs χ a b R := by
  choose f hf using fun j => (frame_of_cluster cs χ hM (HXT41.levIdx χ (b j) + 1) ha).span (b j)
  exact ⟨Matrix.of fun i j => f j i, fun j => hf j⟩

theorem isPair_unique (hM : IsIrreducible M) {a : B → B →₀ ℝ} (ha : IsEnum χ a) (b : B → B →₀ ℝ)
    {R R' : Matrix B B ℝ} (h : IsPair cs χ a b R) (h' : IsPair cs χ a b R') : R = R' := by
  ext i j
  exact congrFun (L73EF.coord_unique (eulerFrame cs χ hM)
    (frame_of_cluster cs χ hM (HXT41.levIdx χ (b j) + 1) ha) (fun i => R i j) (fun i => R' i j)
    ((h j).symm.trans (h' j))) i

theorem enum_flip {a : B → B →₀ ℝ} (ha : IsEnum χ a) {D : Finset (B →₀ ℝ)}
    (hD : HXT61.IsFlip χ (Finset.univ.image a) D) :
    ∃ (k : B) (a' : B → B →₀ ℝ), EnumFlip cs χ a k a' ∧ Finset.univ.image a' = D := by
  classical
  obtain ⟨-, hDc, h1, h2⟩ := hD
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h2
  have hx' : x ∈ Finset.univ.image a ∧ x ∉ D := by
    have : x ∈ ({x} : Finset (B →₀ ℝ)) := Finset.mem_singleton_self x
    rw [← hx] at this; simpa using this
  have hy' : y ∈ D ∧ y ∉ Finset.univ.image a := by
    have : y ∈ ({y} : Finset (B →₀ ℝ)) := Finset.mem_singleton_self y
    rw [← hy] at this; simpa using this
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx'.1
  have hya : ∀ i, a i ≠ y := fun i h => hy'.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
  have him : Finset.univ.image (Function.update a k y) = D := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hik : i = k
      · subst hik; rw [Function.update_self]; exact hy'.1
      · rw [Function.update_of_ne hik]
        by_contra hcon
        have : a i ∈ ({a k} : Finset (B →₀ ℝ)) := by
          rw [← hx]
          refine (@Finset.mem_sdiff _ (_) _ _ _).mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ i), hcon⟩
        exact hik (ha.inj (Finset.mem_singleton.mp this))
    · intro hv
      by_cases hva : v ∈ Finset.univ.image a
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hva
        have hik : i ≠ k := by rintro rfl; exact hx'.2 hv
        exact ⟨i, by rw [Function.update_of_ne hik]⟩
      · have : v ∈ ({y} : Finset (B →₀ ℝ)) := by
          rw [← hy]
          refine (@Finset.mem_sdiff _ (_) _ _ _).mpr ⟨hv, hva⟩
        exact ⟨k, by rw [Function.update_self, Finset.mem_singleton.mp this]⟩
  refine ⟨k, Function.update a k y, ⟨ha, ⟨?_, ?_⟩, fun i hi => Function.update_of_ne hi _ _, ?_⟩, him⟩
  · intro i j hij
    by_cases hi : i = k <;> by_cases hj : j = k
    · rw [hi, hj]
    · subst hi; rw [Function.update_self, Function.update_of_ne hj] at hij
      exact absurd hij.symm (hya j)
    · subst hj; rw [Function.update_self, Function.update_of_ne hi] at hij
      exact absurd hij (hya i)
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij; exact ha.inj hij
  · have : Finset.univ.image (Function.update a k y) = D := him
    convert (show F74.IsCluster χ D from hDc)
  · rw [Function.update_self]; exact (hya k).symm

theorem enum_path {a : B → B →₀ ℝ} (ha : IsEnum χ a) {D : Finset (B →₀ ℝ)}
    (hD : F74.IsCluster χ D) :
    ∃ (w : List B) (a' : B → B →₀ ℝ), L73SC.FlipPath (EnumFlip cs χ) a w a' ∧
      Finset.univ.image a' = D := by
  classical
  have h := F78.ClusterGlue.flipConnected_glue cs χ (Finset.univ.image a) D (by
    convert (show HXT61.IsCluster χ _ from ha.cluster)) hD
  induction h with
  | refl => exact ⟨[], a, .nil, rfl⟩
  | tail _ hs ih =>
    rename_i E F' _
    obtain ⟨w, b, hb, hbE⟩ := ih hs.1
    have hbe : IsEnum χ b := by
      cases hb with
      | nil => exact ha
      | snoc _ hadj => exact hadj.2.1
    obtain ⟨k, b', hb', hbF⟩ := enum_flip cs χ hbe (D := F') (by rw [hbE]; exact hs)
    exact ⟨w ++ [k], b', .snoc hb hb', hbF⟩

theorem same_image_perm {a e : B → B →₀ ℝ} (ha : Function.Injective a)
    (h : Finset.univ.image a = Finset.univ.image e) : ∃ p : B ≃ B, ∀ i, a i = e (p i) := by
  classical
  have h1 : ∀ i, ∃ j, e j = a i := fun i => by
    have : a i ∈ Finset.univ.image e := by rw [← h]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)
    simpa using this
  choose p hp using h1
  have hpi : Function.Injective p := fun i j hij => ha (by rw [← hp i, ← hp j, hij])
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpi), fun i => (hp i).symm⟩

end Kit

end L73W
