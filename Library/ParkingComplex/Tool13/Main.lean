/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step10.Main
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A stellar subdivision at an edge keeps a complete simplicial fan

HAND PROOF. `isCompleteFan_stellar_edge`: let `Φ` be a complete simplicial fan in `E`, `{a, b}` an edge of it, `n` a new index and `α, β > 0`. The
stellar subdivision at the edge, with the ray `α ρ_a + β ρ_b` for `n`, is a complete simplicial fan in `E`.
(1) In a complete simplicial fan the nonnegative coefficients of a point, supported on a face, are unique for all faces together
(`coeff_global_unique`), because two cones meet in the cone of the common face. Conversely this uniqueness gives the meeting property
(`coneOf_inter_of_global_unique`) and the independence of the rays of each face (`independent_of_nonneg_unique`: write a real coefficient as a
difference of two nonnegative ones). (2) A face of the subdivision does not contain both `a` and `b`, and it lies in `d ∪ {n}` for an old face `d`,
with `a, b` in `d` if the new vertex is used (`stellar_carrier`). Replace `ρ_n` by `α ρ_a + β ρ_b`: this changes nonnegative coefficients on the new
face to nonnegative coefficients on `d`. The change is injective on the coefficients for which `a` or `b` has the coefficient `0`
(`expand_injective`). So the uniqueness of `Φ` gives the uniqueness of the subdivision (`stellar_global_unique`).
(3) The new cones cover the old ones (`stellar_cover_old_cone`): for a point of a cone that contains the edge, with coefficients `l`, give `ρ_n` the
coefficient `t = min(l_a/α, l_b/β)` and take `t α` and `t β` away from `l_a` and `l_b`. One of the two becomes `0`, and the point is in a new cone. A
cone that does not contain the edge is a new cone also.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT13

open F1 F10

section Defs

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- The closed cone over the rays `ρ a`, `a ∈ c`: all nonnegative combinations. `coneOf ρ ∅ = {0}`. -/
def coneOf (ρ : ι → U) (c : Finset ι) : Set U :=
  {x | ∃ l : ι → ℝ, (∀ a ∈ c, 0 ≤ l a) ∧ x = ∑ a ∈ c, l a • ρ a}

def IsCompleteFan (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  IsComplex Φ ∧
    (∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E) ∧
    (∀ c ∈ Φ, LinearIndependent ℝ (fun a : c => ρ (a : ι))) ∧
    (∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c')) ∧
    ∀ x ∈ E, ∃ c ∈ Φ, x ∈ coneOf ρ c

end Defs

section GU

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

private def cutCoeff (c : Finset ι) (l : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ c then l i else 0

private theorem sum_cut_subset (ρ : ι → U) {d c : Finset ι} (hdc : d ⊆ c) (l : ι → ℝ) :
    ∑ i ∈ c, cutCoeff d l i • ρ i = ∑ i ∈ d, l i • ρ i := by
  calc
    _ = ∑ i ∈ d, cutCoeff d l i • ρ i :=
      (Finset.sum_subset hdc (by intro i hi hn; simp [cutCoeff, hn])).symm
    _ = _ := Finset.sum_congr rfl (by intro i hi; simp [cutCoeff, hi])

private theorem cut_nonneg {c : Finset ι} {l : ι → ℝ} (hl : ∀ i ∈ c, 0 ≤ l i) :
    ∀ i, 0 ≤ cutCoeff c l i := by
  intro i
  by_cases hi : i ∈ c
  · simpa [cutCoeff, hi] using hl i hi
  · simp [cutCoeff, hi]

private theorem coeff_eq_cut {ρ : ι → U} {d c : Finset ι}
    (hi : LinearIndependent ℝ (fun i : c => ρ (i : ι))) (hdc : d ⊆ c)
    (l k : ι → ℝ) (hl : ∀ i, i ∉ c → l i = 0)
    (he : ∑ i ∈ c, l i • ρ i = ∑ i ∈ d, k i • ρ i) : l = cutCoeff d k := by
  have hs : ∑ i ∈ c, l i • ρ i = ∑ i ∈ c, cutCoeff d k i • ρ i := by
    rw [sum_cut_subset ρ hdc]
    exact he
  have hh := linearIndepOn_finset_iffₛ.mp hi l (cutCoeff d k) hs
  funext i
  by_cases hc : i ∈ c
  · exact hh i hc
  · have hd : i ∉ d := fun h => hc (hdc h)
    simp [hl i hc, cutCoeff, hd]

private theorem cone_mono {ρ : ι → U} {d c : Finset ι} (hdc : d ⊆ c) :
    coneOf ρ d ⊆ coneOf ρ c := by
  rintro x ⟨l, hl, hx⟩
  refine ⟨cutCoeff d l, fun i _ => cut_nonneg hl i, ?_⟩
  rw [sum_cut_subset ρ hdc]
  exact hx

/-- GLOBAL UNIQUENESS (GU): in a complete simplicial fan, nonnegative coefficients supported on two faces that give
the same point are equal. -/
theorem coeff_global_unique {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ)
    {c1 c2 : Finset ι} (h1 : c1 ∈ Φ) (h2 : c2 ∈ Φ) (l1 l2 : ι → ℝ) (n1 : ∀ a, 0 ≤ l1 a) (n2 : ∀ a, 0 ≤ l2 a)
    (s1 : ∀ a, a ∉ c1 → l1 a = 0) (s2 : ∀ a, a ∉ c2 → l2 a = 0)
    (hx : ∑ a ∈ c1, l1 a • ρ a = ∑ a ∈ c2, l2 a • ρ a) : l1 = l2 := by
  have hm : (∑ a ∈ c1, l1 a • ρ a) ∈ coneOf ρ (c1 ∩ c2) := by
    rw [← hF.2.2.2.1 c1 h1 c2 h2]
    exact ⟨⟨l1, fun a _ => n1 a, rfl⟩, ⟨l2, fun a _ => n2 a, hx⟩⟩
  obtain ⟨k, _, hk⟩ := hm
  have e1 := coeff_eq_cut (hF.2.2.1 c1 h1) Finset.inter_subset_left l1 k s1 hk
  have e2 := coeff_eq_cut (hF.2.2.1 c2 h2) Finset.inter_subset_right l2 k s2
    (hx.symm.trans hk)
  exact e1.trans e2.symm

/-- GLOBAL UNIQUENESS GIVES THE FAN AXIOM: if nonnegative coefficients supported on faces are globally unique, two
cones meet in the cone over their common generators. -/
theorem coneOf_inter_of_global_unique {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hGU : ∀ c1 ∈ Φ, ∀ c2 ∈ Φ, ∀ l1 l2 : ι → ℝ, (∀ a, 0 ≤ l1 a) → (∀ a, 0 ≤ l2 a) →
      (∀ a, a ∉ c1 → l1 a = 0) → (∀ a, a ∉ c2 → l2 a = 0) →
      ∑ a ∈ c1, l1 a • ρ a = ∑ a ∈ c2, l2 a • ρ a → l1 = l2) :
    ∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c') := by
  intro c hc d hd
  apply Set.Subset.antisymm
  · rintro x ⟨⟨l, hl, hxl⟩, ⟨k, hk, hxk⟩⟩
    have he := hGU c hc d hd (cutCoeff c l) (cutCoeff d k) (cut_nonneg hl) (cut_nonneg hk)
      (by intro i hi; simp [cutCoeff, hi]) (by intro i hi; simp [cutCoeff, hi])
      (by simpa only [sum_cut_subset ρ (Finset.Subset.refl _)] using hxl.symm.trans hxk)
    refine ⟨cutCoeff c l, fun i _ => cut_nonneg hl i, ?_⟩
    calc
      x = ∑ i ∈ c, cutCoeff c l i • ρ i := by
        rw [sum_cut_subset ρ (Finset.Subset.refl _)]; exact hxl
      _ = ∑ i ∈ c ∩ d, cutCoeff c l i • ρ i := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro i hi hn
        have hid : i ∉ d := fun hid => hn (Finset.mem_inter.mpr ⟨hi, hid⟩)
        rw [congrFun he i]
        simp [cutCoeff, hid]
  · intro x hx
    exact ⟨cone_mono Finset.inter_subset_left hx, cone_mono Finset.inter_subset_right hx⟩

end GU

section Edge

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι]

private theorem stellar_carrier {Φ : Finset (Finset ι)} {a b n : ι}
    (hn : ∀ d ∈ Φ, n ∉ d) (hna : n ≠ a) (hnb : n ≠ b)
    {c : Finset ι} (hc : c ∈ stellar Φ {a, b} n) :
    ¬ (a ∈ c ∧ b ∈ c) ∧ ∃ d ∈ Φ, c ⊆ insert n d ∧ (n ∈ c → a ∈ d ∧ b ∈ d) := by
  rcases (F10.mem_stellar Φ {a,b} n c).mp hc with ⟨hc, he⟩ | ⟨α, hα, β, hβ, rfl⟩
  · refine ⟨?_, c, hc, Finset.subset_insert _ _, ?_⟩
    · intro h
      apply he
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact h.1
      · exact h.2
    · intro h; exact (hn c hc h).elim
  · obtain ⟨hβΦ, hdis, hd⟩ := (F10.Stellar.mem_link_iff Φ {a,b} β).mp hβ
    have haβ : a ∉ β := fun h => Finset.disjoint_left.mp hdis h (by simp)
    have hbβ : b ∉ β := fun h => Finset.disjoint_left.mp hdis h (by simp)
    refine ⟨?_, β ∪ {a,b}, hd, ?_, ?_⟩
    · intro h
      have haα : a ∈ α := by simpa [hna.symm, haβ] using h.1
      have hbα : b ∈ α := by simpa [hnb.symm, hbβ] using h.2
      apply F10.Stellar.ssub_not hα
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact haα
      · exact hbα
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rcases Finset.mem_union.mp hi with hi | hi
        · exact Finset.mem_union_right _ (F10.Stellar.ssub_sub hα hi)
        · exact Finset.mem_union_left _ hi
    · intro _; simp

private def expandCoeff (a b n : ι) (al be : ℝ) (l : ι → ℝ) (i : ι) : ℝ :=
  (if i = n then 0 else l i) + (if i = a then al * l n else 0) +
    (if i = b then be * l n else 0)

private theorem expand_at_a {a b n : ι} (han : a ≠ n) (hab : a ≠ b)
    (al be : ℝ) (l : ι → ℝ) : expandCoeff a b n al be l a = l a + al * l n := by
  simp [expandCoeff, han, hab]

private theorem expand_at_b {a b n : ι} (hbn : b ≠ n) (hab : a ≠ b)
    (al be : ℝ) (l : ι → ℝ) : expandCoeff a b n al be l b = l b + be * l n := by
  simp [expandCoeff, hbn, hab.symm]

private theorem expand_nonneg (a b n : ι) {al be : ℝ} (hal : 0 ≤ al) (hbe : 0 ≤ be)
    {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) : ∀ i, 0 ≤ expandCoeff a b n al be l i := by
  intro i
  unfold expandCoeff
  have hi := hl i
  have hn := hl n
  split_ifs <;> positivity

private theorem expand_supported {a b n : ι} (hna : n ≠ a) (hnb : n ≠ b)
    {c d : Finset ι} (hnd : n ∉ d) (hcd : c ⊆ insert n d)
    (hed : n ∈ c → a ∈ d ∧ b ∈ d) (al be : ℝ) (l : ι → ℝ)
    (hl : ∀ i, i ∉ c → l i = 0) : ∀ i, i ∉ d → expandCoeff a b n al be l i = 0 := by
  intro i hid
  by_cases hin : i = n
  · subst i; simp [expandCoeff, hna, hnb]
  have hic : i ∉ c := fun hi => (Finset.mem_insert.mp (hcd hi)).elim hin hid
  by_cases hnc : n ∈ c
  · have hia : i ≠ a := fun h => hid (h ▸ (hed hnc).1)
    have hib : i ≠ b := fun h => hid (h ▸ (hed hnc).2)
    simp [expandCoeff, hin, hia, hib, hl i hic]
  · simp [expandCoeff, hin, hl i hic, hl n hnc]

private theorem expand_sum_on {ρ : ι → U} {a b n : ι} (al be : ℝ) (l : ι → ℝ)
    {t : Finset ι} (ha : a ∈ t) (hb : b ∈ t) (hn : n ∈ t) :
    ∑ i ∈ t, l i • Function.update ρ n (al • ρ a + be • ρ b) i =
      ∑ i ∈ t, expandCoeff a b n al be l i • ρ i := by
  have hpoint : ∀ i, l i • Function.update ρ n (al • ρ a + be • ρ b) i =
      (if i = n then 0 else l i) • ρ i +
        (if i = n then l n • (al • ρ a + be • ρ b) else 0) := by
    intro i
    by_cases hi : i = n <;> simp [hi, Function.update_of_ne]
  simp_rw [hpoint, Finset.sum_add_distrib, expandCoeff, add_smul]
  simp only [Finset.sum_add_distrib]
  simp [ha, hb, hn, smul_add, smul_smul, mul_comm, add_assoc]

private theorem expand_sum {ρ : ι → U} {a b n : ι} (al be : ℝ) (l : ι → ℝ)
    {c d : Finset ι} (hc : ∀ i, i ∉ c → l i = 0)
    (hd : ∀ i, i ∉ d → expandCoeff a b n al be l i = 0) :
    ∑ i ∈ c, l i • Function.update ρ n (al • ρ a + be • ρ b) i =
      ∑ i ∈ d, expandCoeff a b n al be l i • ρ i := by
  let t := c ∪ d ∪ {a,b,n}
  have hct : c ⊆ t := by intro i hi; simp [t, hi]
  have hdt : d ⊆ t := by intro i hi; simp [t, hi]
  calc
    _ = ∑ i ∈ t, l i • Function.update ρ n (al • ρ a + be • ρ b) i :=
      Finset.sum_subset hct (by intro i _ hi; rw [hc i hi, zero_smul])
    _ = ∑ i ∈ t, expandCoeff a b n al be l i • ρ i :=
      expand_sum_on al be l (by simp [t]) (by simp [t]) (by simp [t])
    _ = _ := (Finset.sum_subset hdt (by intro i _ hi; rw [hd i hi, zero_smul])).symm

private theorem expand_injective {a b n : ι} (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    {al be : ℝ} (hal : 0 < al) (hbe : 0 < be) (l k : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hk : ∀ i, 0 ≤ k i)
    (hzl : l a = 0 ∨ l b = 0) (hzk : k a = 0 ∨ k b = 0)
    (he : expandCoeff a b n al be l = expandCoeff a b n al be k) : l = k := by
  have ha := congrFun he a
  have hb := congrFun he b
  rw [expand_at_a hna.symm hab, expand_at_a hna.symm hab] at ha
  rw [expand_at_b hnb.symm hab, expand_at_b hnb.symm hab] at hb
  have hle : l n ≤ k n := by
    rcases hzk with h | h
    · apply (mul_le_mul_iff_left₀ hal).mp
      rw [h, zero_add] at ha
      linarith [hl a]
    · apply (mul_le_mul_iff_left₀ hbe).mp
      rw [h, zero_add] at hb
      linarith [hl b]
  have hge : k n ≤ l n := by
    rcases hzl with h | h
    · apply (mul_le_mul_iff_left₀ hal).mp
      rw [h, zero_add] at ha
      linarith [hk a]
    · apply (mul_le_mul_iff_left₀ hbe).mp
      rw [h, zero_add] at hb
      linarith [hk b]
  have hn := le_antisymm hle hge
  funext i
  by_cases hin : i = n
  · simpa [hin] using hn
  by_cases hia : i = a
  · subst i; rw [hn] at ha; linarith
  by_cases hib : i = b
  · subst i; rw [hn] at hb; linarith
  simpa [expandCoeff, hin, hia, hib] using congrFun he i

private theorem stellar_global_unique {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {a b n : ι} (hab : a ≠ b) (he : ({a,b} : Finset ι) ∈ Φ)
    (hn : ∀ c ∈ Φ, n ∉ c) {al be : ℝ} (hal : 0 < al) (hbe : 0 < be)
    {c1 c2 : Finset ι} (h1 : c1 ∈ stellar Φ {a,b} n) (h2 : c2 ∈ stellar Φ {a,b} n)
    (l1 l2 : ι → ℝ) (n1 : ∀ i, 0 ≤ l1 i) (n2 : ∀ i, 0 ≤ l2 i)
    (s1 : ∀ i, i ∉ c1 → l1 i = 0) (s2 : ∀ i, i ∉ c2 → l2 i = 0)
    (hx : ∑ i ∈ c1, l1 i • Function.update ρ n (al • ρ a + be • ρ b) i =
      ∑ i ∈ c2, l2 i • Function.update ρ n (al • ρ a + be • ρ b) i) : l1 = l2 := by
  have hna : n ≠ a := by intro h; exact hn _ he (by simp [h])
  have hnb : n ≠ b := by intro h; exact hn _ he (by simp [h])
  obtain ⟨hz1, d1, hd1, hcd1, hed1⟩ := stellar_carrier hn hna hnb h1
  obtain ⟨hz2, d2, hd2, hcd2, hed2⟩ := stellar_carrier hn hna hnb h2
  have hs1 := expand_supported hna hnb (hn _ hd1) hcd1 hed1 al be l1 s1
  have hs2 := expand_supported hna hnb (hn _ hd2) hcd2 hed2 al be l2 s2
  have hpoint : ∑ i ∈ d1, expandCoeff a b n al be l1 i • ρ i =
      ∑ i ∈ d2, expandCoeff a b n al be l2 i • ρ i := by
    rw [← expand_sum al be l1 s1 hs1, ← expand_sum al be l2 s2 hs2]
    exact hx
  have heq := coeff_global_unique hF hd1 hd2 _ _
    (expand_nonneg a b n hal.le hbe.le n1) (expand_nonneg a b n hal.le hbe.le n2) hs1 hs2 hpoint
  apply expand_injective hna hnb hab hal hbe l1 l2 n1 n2 _ _ heq
  · by_cases ha : a ∈ c1
    · exact Or.inr (s1 b (fun hb => hz1 ⟨ha,hb⟩))
    · exact Or.inl (s1 a ha)
  · by_cases ha : a ∈ c2
    · exact Or.inr (s2 b (fun hb => hz2 ⟨ha,hb⟩))
    · exact Or.inl (s2 a ha)

private theorem independent_of_nonneg_unique {ρ : ι → U} {c : Finset ι}
    (hu : ∀ l k : ι → ℝ, (∀ i, 0 ≤ l i) → (∀ i, 0 ≤ k i) →
      (∀ i, i ∉ c → l i = 0) → (∀ i, i ∉ c → k i = 0) →
      ∑ i ∈ c, l i • ρ i = ∑ i ∈ c, k i • ρ i → l = k) :
    LinearIndependent ℝ (fun i : c => ρ (i : ι)) := by
  apply linearIndepOn_finset_iff.mpr
  intro l hl i hi
  have he := hu (cutCoeff c (fun i => l i + |l i|)) (cutCoeff c (fun i => |l i|))
    (cut_nonneg (by intro i _; linarith [neg_abs_le (l i)]))
    (cut_nonneg (by intro i _; exact abs_nonneg _))
    (by intro i hi; simp [cutCoeff,hi]) (by intro i hi; simp [cutCoeff,hi])
    (by simp only [sum_cut_subset ρ (Finset.Subset.refl _), add_smul, Finset.sum_add_distrib, hl, zero_add])
  have h := congrFun he i
  simp only [cutCoeff, if_pos hi] at h
  linarith

private theorem stellar_insert_erase {Φ : Finset (Finset ι)} (hΦ : IsComplex Φ)
    {c e : Finset ι} (hc : c ∈ Φ) (hec : e ⊆ c) {a : ι} (ha : a ∈ e) (n : ι) :
    insert n (c.erase a) ∈ stellar Φ e n := by
  have hlink : c \ e ∈ link Φ e := by
    apply (F10.Stellar.mem_link_iff Φ e (c \ e)).mpr
    refine ⟨hΦ.2 c hc _ Finset.sdiff_subset, ?_, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro i hi hie
      exact (Finset.mem_sdiff.mp hi).2 hie
    · simpa only [Finset.sdiff_union_of_subset hec] using hc
  apply (F10.mem_stellar Φ e n _).mpr
  refine Or.inr ⟨e.erase a, Finset.erase_ssubset ha, c \ e, hlink, ?_⟩
  congr 1
  ext i
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
  have hh : i ∈ e → i ∈ c := fun h => hec h
  by_cases hi : i = a
  · subst i; simp [ha]
  · tauto

private theorem support_erase {c : Finset ι} {a n : ι} {l : ι → ℝ}
    (hl : ∀ i, i ∉ insert n c → l i = 0) (ha : l a = 0) :
    ∀ i, i ∉ insert n (c.erase a) → l i = 0 := by
  intro i hi
  by_cases hia : i = a
  · simpa [hia] using ha
  apply hl i
  intro hic
  rcases Finset.mem_insert.mp hic with rfl | hic
  · exact hi (Finset.mem_insert_self _ _)
  · exact hi (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hia, hic⟩))

private theorem stellar_cover_old_cone {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {a b n : ι} (hab : a ≠ b) (he : ({a,b} : Finset ι) ∈ Φ)
    (hn : ∀ c ∈ Φ, n ∉ c) {al be : ℝ} (hal : 0 < al) (hbe : 0 < be)
    {c : Finset ι} (hc : c ∈ Φ) {x : U} (hx : x ∈ coneOf ρ c) :
    ∃ d ∈ stellar Φ {a,b} n, x ∈ coneOf (Function.update ρ n (al • ρ a + be • ρ b)) d := by
  obtain ⟨l, hl, hxl⟩ := hx
  by_cases hec : ({a,b} : Finset ι) ⊆ c
  · have hac : a ∈ c := hec (by simp)
    have hbc : b ∈ c := hec (by simp)
    have hna : n ≠ a := by intro h; exact hn c hc (h.symm ▸ hac)
    have hnb : n ≠ b := by intro h; exact hn c hc (h.symm ▸ hbc)
    let f := cutCoeff c l
    have hf : ∀ i, 0 ≤ f i := cut_nonneg hl
    have hfn : f n = 0 := by simp [f, cutCoeff, hn c hc]
    let t := min (f a / al) (f b / be)
    have ht : 0 ≤ t := le_min (div_nonneg (hf a) hal.le) (div_nonneg (hf b) hbe.le)
    have hta : al * t ≤ f a := by
      have hh := (le_div_iff₀ hal).mp (min_le_left (f a / al) (f b / be))
      simpa only [mul_comm] using hh
    have htb : be * t ≤ f b := by
      have hh := (le_div_iff₀ hbe).mp (min_le_right (f a / al) (f b / be))
      simpa only [mul_comm] using hh
    let k : ι → ℝ := fun i => if i = n then t else
      if i = a then f a - al*t else if i = b then f b - be*t else f i
    have hkn : k n = t := by simp [k]
    have hka : k a = f a - al*t := by simp [k, hna.symm]
    have hkb : k b = f b - be*t := by simp [k, hnb.symm, hab.symm]
    have hk : ∀ i, 0 ≤ k i := by
      intro i
      dsimp [k]
      split_ifs
      · exact ht
      · linarith
      · linarith
      · exact hf i
    have hs : ∀ i, i ∉ insert n c → k i = 0 := by
      intro i hi
      have hin : i ≠ n := fun h => hi (by simp [h])
      have hic : i ∉ c := fun h => hi (Finset.mem_insert_of_mem h)
      have hia : i ≠ a := fun h => hic (h.symm ▸ hac)
      have hib : i ≠ b := fun h => hic (h.symm ▸ hbc)
      simp [k, hin, hia, hib, f, cutCoeff, hic]
    have hef : expandCoeff a b n al be k = f := by
      funext i
      by_cases hin : i = n
      · subst i; simp [expandCoeff, hna, hnb, hfn]
      by_cases hia : i = a
      · subst i; rw [expand_at_a hna.symm hab, hka, hkn]; ring
      by_cases hib : i = b
      · subst i; rw [expand_at_b hnb.symm hab, hkb, hkn]; ring
      simp [expandCoeff, hin, hia, hib, k]
    have hexp : ∀ i, i ∉ c → expandCoeff a b n al be k i = 0 := by
      intro i hi; rw [congrFun hef i]; simp [f, cutCoeff, hi]
    have hsum : x = ∑ i ∈ c, expandCoeff a b n al be k i • ρ i := by
      rw [hef, sum_cut_subset ρ (Finset.Subset.refl _)]
      exact hxl
    have hchoice : t = f a / al ∨ t = f b / be := min_choice _ _
    rcases hchoice with ht' | ht'
    · have hzero : k a = 0 := by rw [hka, ht']; field_simp [hal.ne']; ring
      have hsupport := support_erase hs hzero
      refine ⟨insert n (c.erase a), stellar_insert_erase hF.1 hc hec (by simp) n, k,
        fun i _ => hk i, ?_⟩
      rw [expand_sum al be k hsupport hexp]
      exact hsum
    · have hzero : k b = 0 := by rw [hkb, ht']; field_simp [hbe.ne']; ring
      have hsupport := support_erase hs hzero
      refine ⟨insert n (c.erase b), stellar_insert_erase hF.1 hc hec (by simp) n, k,
        fun i _ => hk i, ?_⟩
      rw [expand_sum al be k hsupport hexp]
      exact hsum
  · refine ⟨c, (F10.mem_stellar Φ {a,b} n c).mpr (Or.inl ⟨hc,hec⟩), l, hl, ?_⟩
    rw [hxl]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi (hn c hc))]

/-- AN EDGE STELLAR STEP KEEPS A COMPLETE SIMPLICIAL FAN (CUT-3): subdividing at an edge `{a, b}` with a fresh index
`n` whose ray is `al • ρ a + be • ρ b`, `al, be > 0`, gives a complete simplicial fan in the same `E`. -/
theorem isCompleteFan_stellar_edge {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) (a b n : ι) (hab : a ≠ b) (he : ({a, b} : Finset ι) ∈ Φ)
    (hn : ∀ s ∈ Φ, n ∉ s) (al be : ℝ) (hal : 0 < al) (hbe : 0 < be) :
    IsCompleteFan E (Function.update ρ n (al • ρ a + be • ρ b)) (stellar Φ {a, b} n) := by
  have hna : n ≠ a := by intro h; exact hn _ he (by simp [h])
  have hnb : n ≠ b := by intro h; exact hn _ he (by simp [h])
  refine ⟨F10.stellar_isComplex Φ {a,b} n hF.1 he (by simp) hn, ?_, ?_, ?_, ?_⟩
  · intro c hc i hi
    by_cases hin : i = n
    · subst i
      rw [Function.update_self]
      exact E.add_mem (E.smul_mem al (hF.2.1 _ he a (by simp)))
        (E.smul_mem be (hF.2.1 _ he b (by simp)))
    · rw [Function.update_of_ne hin]
      obtain ⟨_, d, hd, hcd, _⟩ := stellar_carrier hn hna hnb hc
      exact hF.2.1 d hd i ((Finset.mem_insert.mp (hcd hi)).resolve_left hin)
  · intro c hc
    apply independent_of_nonneg_unique
    intro l k hl hk sl sk hs
    exact stellar_global_unique hF hab he hn hal hbe hc hc l k hl hk sl sk hs
  · apply coneOf_inter_of_global_unique
    intro c hc d hd l k hl hk sl sk hs
    exact stellar_global_unique hF hab he hn hal hbe hc hd l k hl hk sl sk hs
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := hF.2.2.2.2 x hx
    exact stellar_cover_old_cone hF hab he hn hal hbe hc hxc

end Edge

end HXT13
