/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.Interfaces
public import Library.ParkingComplex.Step1.Chain

@[expose] public section

/-!
# The square of the boundary map is zero

HAND PROOF. Let `K` be a finite family of finite sets that is closed under subsets, and let `d` be the boundary map of its ordered chains over the
integers. The theorem says that `d(d c) = 0`. (1) The matrix of `d` from degree `m` to degree `n` is `0` unless `m = n + 1`, by a count of elements.
(2) In the other case the entry of `d d` at a set `s` and a set `r` is a sum over the pairs of vertices `v`, `w` of `s` whose removal gives `r`. The
two orders of the removal have opposite signs, so the terms cancel in pairs. The set between them is in `K`, because `K` is closed under subsets.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F8.BR

open F1 CategoryTheory

universe u

variable {V : Type u} [LinearOrder V]

/-- Internal: every entry of `bdMatrix K m n` is `0` unless `m = n + 1`. -/
theorem bdMatrix_eq_zero_of_ne (K : Finset (Finset V)) (m n : ℤ) (h : m ≠ n + 1)
    (t : faces K n) (s : faces K m) : bdMatrix K m n t s = 0 := by
  refine Finset.sum_eq_zero fun v hv => ?_
  split_ifs with he
  · exfalso
    apply h
    have hs := s.2
    have ht := t.2
    simp only [faces, Finset.mem_filter] at hs ht
    have hc := Finset.card_erase_of_mem hv
    rw [he] at hc
    have h1 : 0 < (s : Finset V).card := Finset.card_pos.2 ⟨v, hv⟩
    omega
  · rfl

/-- Internal: `bd K m n = 0` unless `m = n + 1`. -/
theorem bd_eq_zero_of_ne (K : Finset (Finset V)) (m n : ℤ) (h : m ≠ n + 1) (c : Chains K m) :
    bd K m n c = 0 := by
  funext t
  simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
  exact Finset.sum_eq_zero fun s _ => by rw [bdMatrix_eq_zero_of_ne K m n h t s, zero_mul]

/-- Internal: the boundary coefficient of the pair `(u, r)` of finite sets, as in `bdMatrix`. -/
def bm (r u : Finset V) : ℤ :=
  ∑ w ∈ u, if u.erase w = r then sign u w else 0

/-- Internal: the inner sum of `bdMatrix * bdMatrix` vanishes on a down-closed family. -/
theorem inner_zero (K : Finset (Finset V)) (hK : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) (k : ℤ)
    (r : faces K k) (s : faces K (k + 1 + 1)) :
    ∑ t : faces K (k + 1), bdMatrix K (k + 1) k r t * bdMatrix K (k + 1 + 1) (k + 1) t s = 0 := by
  let g : Finset V → ℤ := fun u => bm (r : Finset V) u * bm u (s : Finset V)
  have h1 : ∑ t : faces K (k + 1), bdMatrix K (k + 1) k r t * bdMatrix K (k + 1 + 1) (k + 1) t s =
      ∑ u ∈ faces K (k + 1), g u :=
    Finset.sum_coe_sort (faces K (k + 1)) g
  rw [h1]
  have hsK := s.2
  simp only [faces, Finset.mem_filter] at hsK
  have hmem : ∀ v ∈ (s : Finset V), (s : Finset V).erase v ∈ faces K (k + 1) := by
    intro v hv
    simp only [faces, Finset.mem_filter]
    refine ⟨hK _ hsK.1 _ (Finset.erase_subset v _), ?_⟩
    have hc := Finset.card_erase_of_mem hv
    have h1 : 0 < (s : Finset V).card := Finset.card_pos.2 ⟨v, hv⟩
    rw [hc]
    omega
  have h2 : ∑ u ∈ faces K (k + 1), g u =
      ∑ v ∈ (s : Finset V), bm (r : Finset V) ((s : Finset V).erase v) * sign (s : Finset V) v := by
    have e1 : ∀ u ∈ faces K (k + 1), g u =
        ∑ v ∈ (s : Finset V), if (s : Finset V).erase v = u then
          bm (r : Finset V) u * sign (s : Finset V) v else 0 := by
      intro u _
      simp only [g, bm, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (hmem v hv)]
  rw [h2]
  let f : V → V → ℤ := fun v w => sign (s : Finset V) v *
    (if ((s : Finset V).erase v).erase w = (r : Finset V) then sign ((s : Finset V).erase v) w else 0)
  have h3 : ∀ v ∈ (s : Finset V), bm (r : Finset V) ((s : Finset V).erase v) * sign (s : Finset V) v =
      ∑ w ∈ (s : Finset V).erase v, f v w := by
    intro v _
    simp only [bm, f, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [Finset.sum_congr rfl h3]
  refine F1.Chain.sum_erase_antisymm (s : Finset V) f ?_
  intro v hv w hw hvw
  simp only [f]
  rw [Finset.erase_right_comm (a := v) (b := w)]
  by_cases hP : ((s : Finset V).erase w).erase v = (r : Finset V)
  · rw [ite_eq_left hP, ite_eq_left hP]
    exact F1.Chain.sign_erase_swap (s : Finset V) v w hv hw hvw
  · rw [ite_eq_right hP, ite_eq_right hP]
    ring

theorem bdBd (K : Finset (Finset V)) (hK : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) (m n k : ℤ)
    (c : Chains K m) : bd K n k (bd K m n c) = 0 := by
  by_cases hmn : m = n + 1
  swap
  · rw [bd_eq_zero_of_ne K m n hmn c, map_zero]
  by_cases hnk : n = k + 1
  swap
  · exact bd_eq_zero_of_ne K n k hnk _
  subst hmn
  subst hnk
  have hM : bdMatrix K (k + 1) k * bdMatrix K (k + 1 + 1) (k + 1) = 0 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact inner_zero K hK k r s
  show Matrix.mulVec (bdMatrix K (k + 1) k) (Matrix.mulVec (bdMatrix K (k + 1 + 1) (k + 1)) c) = 0
  rw [Matrix.mulVec_mulVec, hM, Matrix.zero_mulVec]

end F8.BR
