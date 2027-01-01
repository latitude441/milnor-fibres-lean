/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step6.Defs
public import Library.ParkingComplex.Step1.Chain

@[expose] public section

/-!
# The boundary squared is zero, and the splitting of the chains of a pair

HAND PROOF. (1) `bdBd`: `∂∂ = 0`. The boundary between two degrees that are not neighbours is `0`, by a count of the vertices. For neighbours, the
coefficient of `r` in `∂∂s` is a sum over pairs of vertices `v ≠ w` of `s` with `s \ {v, w} = r`; the exchange of `v` and `w` changes the sign, so the
sum is `0` (`inner_zero`). The complex is closed under subsets, so no term is missing. (2) `sesFacts` collects the rules for `A ⊆ B`: extension by
zero from `A` to `B` is injective, with the restriction as left inverse; a chain of `A` has restriction `0` to `B \ A`; the lift of a relative chain
restricts to it; each chain of `B` is the sum of its part on `A` and its part on `B \ A`; a chain with zero part on `B \ A` comes from `A`; the
relative boundary is lift, boundary, restriction; so the boundary of the lift of a relative cycle lies in `A`. All are checked on each face.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F6.RelChain

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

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

/-- Internal (suggested): `bd K m n = 0` unless `m = n + 1`. -/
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

theorem bdBd : BdBdProp V := by
  intro K hK m n k c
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

theorem faces_sdiff_subset (B A : Finset (Finset V)) (k : ℤ) : faces (B \ A) k ⊆ faces B k :=
  fun s hs => by
    simp only [faces, Finset.mem_filter, Finset.mem_sdiff] at hs ⊢
    exact ⟨hs.1.1, hs.2⟩

theorem relProj_apply (B A : Finset (Finset V)) (n : ℤ) (c : Chains B n) (t : faces (B \ A) n) :
    relProj B A n c t = c ⟨t, faces_sdiff_subset B A n t.2⟩ := by
  simp only [relProj, extZero, LinearMap.coe_mk, AddHom.coe_mk,
    dite_eq_left (faces_sdiff_subset B A n t.2)]

/-- Internal: `extZero` on a face of the source. -/
theorem extZero_apply_of_mem (A B : Finset (Finset V)) (n : ℤ) (c : Chains A n) (t : faces B n)
    (h : (t : Finset V) ∈ faces A n) : extZero A B n c t = c ⟨t, h⟩ := by
  simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left h]

/-- Internal: `extZero` off the faces of the source. -/
theorem extZero_apply_of_not_mem (A B : Finset (Finset V)) (n : ℤ) (c : Chains A n) (t : faces B n)
    (h : (t : Finset V) ∉ faces A n) : extZero A B n c t = 0 := by
  simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right h]

/-- Internal: `extZero B A` is a retraction of `extZero A B` for `A ⊆ B`. -/
theorem res_ext (A B : Finset (Finset V)) (hAB : A ⊆ B) (n : ℤ) (a : Chains A n) :
    extZero B A n (extZero A B n a) = a := by
  funext t
  have htB : (t : Finset V) ∈ faces B n := by
    have h := t.2
    simp only [faces, Finset.mem_filter] at h ⊢
    exact ⟨hAB h.1, h.2⟩
  rw [extZero_apply_of_mem B A n _ t htB, extZero_apply_of_mem A B n a _ t.2]

/-- Internal: `relProj` kills the image of `C~(A)`. -/
theorem proj_ext (A B : Finset (Finset V)) (n : ℤ) (a : Chains A n) :
    relProj B A n (extZero A B n a) = 0 := by
  funext t
  rw [relProj_apply, Pi.zero_apply]
  apply extZero_apply_of_not_mem
  intro h
  have ht := t.2
  simp only [faces, Finset.mem_filter, Finset.mem_sdiff] at h ht
  exact ht.1.2 h.1

/-- Internal: `extZero (B \ A) B` is a section of `relProj`. -/
theorem proj_lift (A B : Finset (Finset V)) (n : ℤ) (x : relChains B A n) :
    relProj B A n (extZero (B \ A) B n x) = x := by
  funext t
  rw [relProj_apply, extZero_apply_of_mem (B \ A) B n x _ t.2]

/-- Internal: every chain of `B` is its `A`-part plus its `(B \ A)`-part. -/
theorem decomp (A B : Finset (Finset V)) (n : ℤ) (c : Chains B n) :
    c = extZero A B n (extZero B A n c) + extZero (B \ A) B n (relProj B A n c) := by
  funext t
  have ht := t.2
  simp only [faces, Finset.mem_filter] at ht
  rw [Pi.add_apply]
  by_cases hA : (t : Finset V) ∈ A
  · have h1 : (t : Finset V) ∈ faces A n := by
      simp only [faces, Finset.mem_filter]
      exact ⟨hA, ht.2⟩
    have h2 : (t : Finset V) ∉ faces (B \ A) n := by
      simp only [faces, Finset.mem_filter, Finset.mem_sdiff]
      intro h
      exact h.1.2 hA
    rw [extZero_apply_of_mem A B n _ t h1, extZero_apply_of_not_mem (B \ A) B n _ t h2, add_zero,
      extZero_apply_of_mem B A n c _ t.2]
  · have h1 : (t : Finset V) ∉ faces A n := by
      simp only [faces, Finset.mem_filter]
      intro h
      exact hA h.1
    have h2 : (t : Finset V) ∈ faces (B \ A) n := by
      simp only [faces, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨⟨ht.1, hA⟩, ht.2⟩
    rw [extZero_apply_of_not_mem A B n _ t h1, extZero_apply_of_mem (B \ A) B n _ t h2, zero_add,
      relProj_apply]

/-- Internal: a chain of `B` with zero projection comes from `A`. -/
theorem ker_proj (A B : Finset (Finset V)) (n : ℤ) (c : Chains B n) (hc : relProj B A n c = 0) :
    c = extZero A B n (extZero B A n c) := by
  have h := decomp A B n c
  rw [hc, map_zero, add_zero] at h
  exact h

theorem relBd_eq (B A : Finset (Finset V)) (m n : ℤ) (c : relChains B A m) :
    relBd B A m n c = relProj B A n (bd B m n (extZero (B \ A) B m c)) := by
  funext t
  let g : Finset V → ℤ := fun s =>
    (∑ v ∈ s, if s.erase v = (t : Finset V) then sign s v else 0) *
      (if h : s ∈ faces (B \ A) m then c ⟨s, h⟩ else 0)
  have hL : relBd B A m n c t = ∑ s ∈ faces (B \ A) m, g s := by
    simp only [relBd, bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bdMatrix]
    rw [← Finset.sum_coe_sort (faces (B \ A) m) g]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [g, dite_eq_left s.2]
  have hR : relProj B A n (bd B m n (extZero (B \ A) B m c)) t = ∑ s ∈ faces B m, g s := by
    rw [relProj_apply]
    simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bdMatrix, extZero,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_coe_sort (faces B m) g
  rw [hL, hR]
  apply Finset.sum_subset (faces_sdiff_subset B A m)
  intro s _ hs
  simp only [g, dite_eq_right hs, mul_zero]

/-- Internal: the boundary of the lift of a relative cycle lies in `A`, where it is `connChain`. -/
theorem bd_lift (A B : Finset (Finset V)) (m n k : ℤ) (hnk : n = k) (x : relChains B A m)
    (hx : relBd B A m k x = 0) :
    bd B m n (extZero (B \ A) B m x) = extZero A B n (connChain B A m n x) := by
  subst hnk
  rw [relBd_eq] at hx
  exact ker_proj A B n _ hx

theorem sesFacts : SesFacts V := by
  exact ⟨res_ext, fun A B hAB n => Function.LeftInverse.injective (res_ext A B hAB n), proj_ext,
    proj_lift, decomp, ker_proj, fun A B m n x => relBd_eq B A m n x, bd_lift⟩

end F6.RelChain
