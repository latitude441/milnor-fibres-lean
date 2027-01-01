/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.Interfaces
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# The Perron-Frobenius theorem for symmetric matrices

HAND PROOF. Let `N` be a symmetric matrix with entries `≥ 0` and connected support graph. The theorem gives a number `μ` and an eigenvector for `μ`
with all coordinates positive, such that each eigenvalue has absolute value at most `μ`, and each eigenvector for `μ` is a multiple of this vector.
(1) The quadratic form of `N` has a maximum `μ` on the unit sphere, by compactness, at a point `z`. As the entries are `≥ 0`, the vector `|z|` also
gives the maximum. (2) A vector where the form reaches `μ` times the norm is an eigenvector: the quadratic polynomial in `t` along each line is `≥ 0`
with a zero at `t = 0`, so its linear term is `0`. (3) An eigenvector with coordinates `≥ 0` has no coordinate `0`: if one is `0`, those of its
neighbours are `0`, and the graph is connected. (4) For an eigenvector `u` with eigenvalue `λ`, `|λ| |u|² = |uᵀ N u| ≤ μ |u|²`. (5) If `u` is an
eigenvector for `μ`, subtract the multiple of the positive vector that makes one coordinate `0`; if the difference `w` is not `0`, then `|w|` is an
eigenvector with a coordinate `0`, against (3).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F8.PF

variable {n : Type*} [Fintype n]

/-- The quadratic form of `N` as a double sum. -/
def qf (N : Matrix n n ℝ) (x : n → ℝ) : ℝ := ∑ i, ∑ j, x i * N i j * x j

/-- The squared Euclidean norm. -/
def nsq (x : n → ℝ) : ℝ := ∑ i, x i ^ 2

lemma nsq_nonneg (x : n → ℝ) : 0 ≤ nsq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma eq_zero_of_nsq_eq_zero {x : n → ℝ} (h : nsq x = 0) : x = 0 := by
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).1 h i
    (Finset.mem_univ i)
  exact (pow_eq_zero_iff two_ne_zero).1 h'

lemma nsq_pos {x : n → ℝ} (h : x ≠ 0) : 0 < nsq x :=
  lt_of_le_of_ne (nsq_nonneg x) (fun h' => h (eq_zero_of_nsq_eq_zero h'.symm))

lemma qf_smul (N : Matrix n n ℝ) (t : ℝ) (x : n → ℝ) : qf N (t • x) = t ^ 2 * qf N x := by
  simp only [qf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma nsq_smul (t : ℝ) (x : n → ℝ) : nsq (t • x) = t ^ 2 * nsq x := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma nsq_abs (x : n → ℝ) : nsq (fun i => |x i|) = nsq x := by
  simp only [nsq, sq_abs]

lemma mulVec_apply' (N : Matrix n n ℝ) (x : n → ℝ) (i : n) :
    N.mulVec x i = ∑ j, N i j * x j := rfl

/-- `x ⬝ N x` is the quadratic form. -/
lemma sum_mul_mulVec (N : Matrix n n ℝ) (x : n → ℝ) : ∑ i, x i * N.mulVec x i = qf N x := by
  simp only [mulVec_apply', qf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- An eigenvector for `lam` has `qf N x = lam * nsq x`. -/
lemma qf_of_eigen (N : Matrix n n ℝ) {lam : ℝ} {x : n → ℝ} (h : N.mulVec x = lam • x) :
    qf N x = lam * nsq x := by
  rw [← sum_mul_mulVec, h]
  simp only [nsq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `|qf N x| ≤ qf N |x|` for an entrywise nonnegative `N`. -/
lemma abs_qf_le_qf_abs (N : Matrix n n ℝ) (hnn : ∀ i j, 0 ≤ N i j) (x : n → ℝ) :
    |qf N x| ≤ qf N (fun i => |x i|) := by
  unfold qf
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [abs_mul, abs_mul, abs_of_nonneg (hnn i j)]

lemma qf_le_qf_abs (N : Matrix n n ℝ) (hnn : ∀ i j, 0 ≤ N i j) (x : n → ℝ) :
    qf N x ≤ qf N (fun i => |x i|) :=
  (le_abs_self _).trans (abs_qf_le_qf_abs N hnn x)

lemma exists_max [Nonempty n] (N : Matrix n n ℝ) :
    ∃ z : n → ℝ, nsq z = 1 ∧ ∀ y, nsq y = 1 → qf N y ≤ qf N z := by
  classical
  have hcont_nsq : Continuous (fun x : n → ℝ => nsq x) := by
    unfold nsq
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have hcont_q : Continuous (fun x : n → ℝ => qf N x) := by
    unfold qf
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
  have hclosed : IsClosed {x : n → ℝ | nsq x = 1} := isClosed_eq hcont_nsq continuous_const
  have hsub : {x : n → ℝ | nsq x = 1} ⊆ Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
    intro x hx i _
    have hle : x i ^ 2 ≤ nsq x :=
      Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hx1 : nsq x = 1 := hx
    rw [hx1] at hle
    constructor <;> nlinarith [sq_nonneg (x i - 1), sq_nonneg (x i + 1)]
  have hcpt : IsCompact {x : n → ℝ | nsq x = 1} :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hne : ({x : n → ℝ | nsq x = 1}).Nonempty := by
    refine ⟨fun i => if i = i₀ then 1 else 0, ?_⟩
    show nsq _ = 1
    simp [nsq]
  obtain ⟨z, hz, hmax⟩ := hcpt.exists_isMaxOn hne hcont_q.continuousOn
  exact ⟨z, hz, fun y hy => (isMaxOn_iff.1 hmax) y hy⟩

/-- Step (1), homogeneity: the maximum on the sphere bounds `qf N x / nsq x` everywhere. -/
lemma qf_le_of_max (N : Matrix n n ℝ) {μ : ℝ} (hmax : ∀ y, nsq y = 1 → qf N y ≤ μ)
    (x : n → ℝ) : qf N x ≤ μ * nsq x := by
  by_cases hx : x = 0
  · subst hx
    simp [qf, nsq]
  · have hs := nsq_pos hx
    have ht2 : (Real.sqrt (nsq x))⁻¹ ^ 2 * nsq x = 1 := by
      rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
    have h1 := hmax ((Real.sqrt (nsq x))⁻¹ • x) (by rw [nsq_smul, ht2])
    rw [qf_smul] at h1
    have h2 : (Real.sqrt (nsq x))⁻¹ ^ 2 * qf N x * nsq x ≤ μ * nsq x :=
      mul_le_mul_of_nonneg_right h1 hs.le
    calc qf N x = (Real.sqrt (nsq x))⁻¹ ^ 2 * nsq x * qf N x := by rw [ht2, one_mul]
      _ = (Real.sqrt (nsq x))⁻¹ ^ 2 * qf N x * nsq x := by ring
      _ ≤ μ * nsq x := h2

/-- Expansion of `qf N (x + t • y)` for a symmetric `N`. -/
lemma qf_add_smul (N : Matrix n n ℝ) (hsymm : N.IsSymm) (x y : n → ℝ) (t : ℝ) :
    qf N (x + t • y) = qf N x + t * (2 * ∑ i, y i * N.mulVec x i) + t ^ 2 * qf N y := by
  have hc : ∑ i, ∑ j, x i * N i j * y j = ∑ i, ∑ j, y i * N i j * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm.apply i j]
    ring
  have hm : ∑ i, y i * N.mulVec x i = ∑ i, ∑ j, y i * N i j * x j := by
    simp only [mulVec_apply', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have he : qf N (x + t • y) = qf N x + t * (∑ i, ∑ j, x i * N i j * y j)
      + t * (∑ i, ∑ j, y i * N i j * x j) + t ^ 2 * qf N y := by
    simp only [qf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he, hm, hc]
  ring

lemma nsq_add_smul (x y : n → ℝ) (t : ℝ) :
    nsq (x + t • y) = nsq x + t * (2 * ∑ i, y i * x i) + t ^ 2 * nsq y := by
  simp only [nsq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A real quadratic `2 a t + c t²` with `c ≥ 0` that is nonnegative for every `t` has `a = 0`. -/
lemma eq_zero_of_quad {a c : ℝ} (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 ≤ t * (2 * a) + t ^ 2 * c) :
    a = 0 := by
  have hc1 : c + 1 ≠ 0 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = -a / (c + 1) := ⟨_, rfl⟩
  have htc : t * (c + 1) = -a := by rw [ht]; exact div_mul_cancel₀ _ hc1
  have ha : a = -(t * (c + 1)) := by rw [htc, neg_neg]
  have h1 := h t
  rw [ha] at h1
  have h2 : t ^ 2 * (c + 2) ≤ 0 := by nlinarith
  have h3 : t ^ 2 ≤ 0 := by
    by_contra hpos
    have hpos' : 0 < t ^ 2 := lt_of_not_ge hpos
    have : 0 < t ^ 2 * (c + 2) := mul_pos hpos' (by linarith)
    linarith
  have h4 : t = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _))
  rw [ha, h4, zero_mul, neg_zero]

/-- Step (2): if `qf N y ≤ μ * nsq y` for every `y` and equality holds at `x`, then `N x = μ x`. -/
lemma mulVec_eq_of_qf_eq (N : Matrix n n ℝ) (hsymm : N.IsSymm) {μ : ℝ}
    (hG : ∀ y, qf N y ≤ μ * nsq y) {x : n → ℝ} (hx : qf N x = μ * nsq x) :
    N.mulVec x = μ • x := by
  obtain ⟨r, hr⟩ : ∃ r : n → ℝ, r = μ • x - N.mulVec x := ⟨_, rfl⟩
  have hdot : μ * ∑ i, r i * x i - ∑ i, r i * N.mulVec x i = nsq r := by
    simp only [nsq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hri : r i = μ * x i - N.mulVec x i := by
      rw [hr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hri]
    ring
  have key : ∀ t : ℝ, 0 ≤ t * (2 * nsq r) + t ^ 2 * (μ * nsq r - qf N r) := by
    intro t
    have h1 := hG (x + t • r)
    rw [qf_add_smul N hsymm, nsq_add_smul] at h1
    have e : t * (2 * nsq r) + t ^ 2 * (μ * nsq r - qf N r)
        = μ * (nsq x + t * (2 * ∑ i, r i * x i) + t ^ 2 * nsq r)
          - (qf N x + t * (2 * ∑ i, r i * N.mulVec x i) + t ^ 2 * qf N r) := by
      linear_combination (-2 * t) * hdot + hx
    rw [e]
    linarith
  have hr0 : nsq r = 0 := eq_zero_of_quad (by linarith [hG r]) key
  have hr0' := eq_zero_of_nsq_eq_zero hr0
  rw [hr] at hr0'
  exact (sub_eq_zero.1 hr0').symm

/-- Step (4): a nonnegative nonzero eigenvector of a symmetric nonnegative irreducible `N` is
positive. -/
lemma pos_of_eigen (N : Matrix n n ℝ) (hsymm : N.IsSymm) (hnn : ∀ i j, 0 ≤ N i j)
    (hirr : (supportGraph N).Connected) {μ : ℝ} {x : n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx : x ≠ 0)
    (hev : N.mulVec x = μ • x) : ∀ i, 0 < x i := by
  have hprop : ∀ i j, (supportGraph N).Adj i j → x i = 0 → x j = 0 := by
    intro i j hadj hi
    have hsum : ∑ k, N i k * x k = 0 := by
      have h := congrFun hev i
      rw [mulVec_apply', Pi.smul_apply, smul_eq_mul, hi, mul_zero] at h
      exact h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hnn i k) (hx0 k))).1 hsum j (Finset.mem_univ j)
    have hadj' : i ≠ j ∧ (N i j ≠ 0 ∨ N j i ≠ 0) := hadj
    have hNij : N i j ≠ 0 := by
      rcases hadj'.2 with h | h
      · exact h
      · rwa [hsymm.apply i j] at h
    exact (mul_eq_zero.1 hall).resolve_left hNij
  have hwalk : ∀ {i j : n} (p : (supportGraph N).Walk i j), x i = 0 → x j = 0 := by
    intro i j p
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hi => ih (hprop _ _ h hi)
  intro i
  rcases (hx0 i).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hx
    funext j
    obtain ⟨p⟩ := hirr.preconnected i j
    exact hwalk p h.symm

theorem perronFrobenius_symm' [Nonempty n] (N : Matrix n n ℝ)
    (hsymm : N.IsSymm) (hnn : ∀ i j, 0 ≤ N i j) (hirr : (supportGraph N).Connected) :
    ∃ (μ : ℝ) (v : n → ℝ), (∀ i, 0 < v i) ∧ N.mulVec v = μ • v ∧
      (∀ (lam : ℝ) (u : n → ℝ), u ≠ 0 → N.mulVec u = lam • u → |lam| ≤ μ) ∧
      ∀ u : n → ℝ, N.mulVec u = μ • u → ∃ c : ℝ, u = c • v := by
  obtain ⟨z, hz1, hzmax⟩ := exists_max N
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = qf N z := ⟨_, rfl⟩
  have hG : ∀ y, qf N y ≤ μ * nsq y := qf_le_of_max N (fun y hy => by rw [hμ]; exact hzmax y hy)
  obtain ⟨v, hv⟩ : ∃ v : n → ℝ, v = fun i => |z i| := ⟨_, rfl⟩
  have hv1 : nsq v = 1 := by rw [hv, nsq_abs, hz1]
  have hqv : qf N v = μ * nsq v := by
    apply le_antisymm (hG v)
    rw [hv1, mul_one, hμ, hv]
    exact qf_le_qf_abs N hnn z
  have hev : N.mulVec v = μ • v := mulVec_eq_of_qf_eq N hsymm hG hqv
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hv1
    simp [nsq] at hv1
  have hvpos : ∀ i, 0 < v i :=
    pos_of_eigen N hsymm hnn hirr (fun i => by rw [hv]; exact abs_nonneg (z i)) hv0 hev
  refine ⟨μ, v, hvpos, hev, ?_, ?_⟩
  · intro lam u hu hlu
    have h2 : |lam| * nsq u ≤ μ * nsq u := by
      calc |lam| * nsq u = |qf N u| := by
            rw [qf_of_eigen N hlu, abs_mul, abs_of_nonneg (nsq_nonneg u)]
        _ ≤ qf N (fun i => |u i|) := abs_qf_le_qf_abs N hnn u
        _ ≤ μ * nsq (fun i => |u i|) := hG _
        _ = μ * nsq u := by rw [nsq_abs]
    exact le_of_mul_le_mul_right h2 (nsq_pos hu)
  · intro u hu
    obtain ⟨i₀⟩ := ‹Nonempty n›
    refine ⟨u i₀ / v i₀, ?_⟩
    obtain ⟨w, hw⟩ : ∃ w : n → ℝ, w = u - (u i₀ / v i₀) • v := ⟨_, rfl⟩
    have hwev : N.mulVec w = μ • w := by
      rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hev]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hwi : w i₀ = 0 := by
      rw [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hvpos i₀).ne',
        sub_self]
    by_contra hne
    have hw0 : w ≠ 0 := by
      intro h
      rw [hw] at h
      exact hne (sub_eq_zero.1 h)
    have hqw : qf N w = μ * nsq w := qf_of_eigen N hwev
    have hqaw : qf N (fun i => |w i|) = μ * nsq (fun i => |w i|) := by
      apply le_antisymm (hG _)
      rw [nsq_abs, ← hqw]
      exact qf_le_qf_abs N hnn w
    have hevaw := mulVec_eq_of_qf_eq N hsymm hG hqaw
    have haw0 : (fun i => |w i|) ≠ 0 := by
      intro h
      apply hw0
      funext i
      have hi := congrFun h i
      simpa using hi
    have hpos := pos_of_eigen N hsymm hnn hirr (fun i => abs_nonneg (w i)) haw0 hevaw i₀
    simp [hwi] at hpos

end F8.PF
