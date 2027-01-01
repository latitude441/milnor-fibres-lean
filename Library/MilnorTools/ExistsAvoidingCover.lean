/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# A convex component of the complement of a closed set inside finitely many hyperplanes is an open polyhedral cone

HAND PROOF. Let `Z` be closed and contained in the union of finitely many hyperplanes, and let `Y` be a convex component of the complement of `Z`. `Y` is open.
Each frontier point of `Y` is in `Z`, else it could be added to the component. So the hyperplanes cover the frontier.

(1) `frontier_not_locally_in_kernel`: let the hyperplane `a = 0` meet `Y` at `p`. Near a frontier point `z` the frontier is not in `a = 0` only. Else let `c ∈
Y` be on the hyperplane. The segment from `c` to `z` has a point `p ∈ Y` near `z`, and `p` is on the hyperplane. For each `x` near `z` off the hyperplane, the
segment from `p` to `x` meets the hyperplane at `p` only, so it has no frontier point, and `x ∈ Y`. So a ball round `z` is in the closure of `Y`. As `Y` is open
and convex, `z` is an interior point of `Y`, a contradiction.

(2) `exists_avoiding_cover`: by (1) the hyperplanes that meet `Y` can be left out one at a time, and the others still cover the frontier.

(3) The remaining forms have a constant sign on `Y`. Choose the signs so that they are positive on `Y`. The set where all of them are positive is convex,
contains `Y` and has no frontier point of `Y`. It is connected, so it is `Y`.

FIDELITY. Support file: it states no printed result of a paper.
-/

namespace THALF

def UNIT_THALF.{u} : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : Finset (E →ₗ[ℝ] ℝ)) (Z : Set E),
    (∀ a ∈ A, a ≠ 0) → IsClosed Z → (∀ y ∈ Z, ∃ a ∈ A, a y = 0) → ∀ y0 ∉ Z, Convex ℝ (connectedComponentIn Zᶜ y0) →
      ∃ Ls : Finset (E →ₗ[ℝ] ℝ), (∀ l ∈ Ls, l ∈ A ∨ -l ∈ A) ∧ connectedComponentIn Zᶜ y0 = {y | ∀ l ∈ Ls, 0 < l y}

end THALF

namespace HXTHALFAux

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma dense_off_kernel (a : E →ₗ[ℝ] ℝ) (ha : a ≠ 0) :
    Dense {x | a x ≠ 0} := by
  obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  intro x
  by_cases hx : a x = 0
  · apply closure_mono (s := openSegment ℝ x v) _ (segment_subset_closure_openSegment
        (left_mem_segment ℝ x v))
    rintro _ ⟨s, t, _, ht, _, rfl⟩
    simpa [hx, smul_eq_mul] using mul_ne_zero ht.ne' hv
  · exact subset_closure hx

/-- A hyperplane meeting an open convex set cannot contain a whole local patch of
its frontier. In a ball where the frontier lies in that hyperplane, join a nearby
interior point on the hyperplane to each point of the ball off the hyperplane. -/
lemma frontier_not_locally_in_kernel {Y : Set E} (ho : IsOpen Y) (hc : Convex ℝ Y)
    (a : E →ₗ[ℝ] ℝ) (ha : a ≠ 0) {c z : E} (hcY : c ∈ Y) (hac : a c = 0)
    (hz : z ∈ frontier Y) {r : ℝ} (hr : 0 < r)
    (hwall : ∀ w ∈ Metric.ball z r, w ∈ frontier Y → a w = 0) : False := by
  have hzb := Metric.mem_ball_self hr (x := z)
  have haz := hwall z hzb hz
  have hcz : z ∈ closure (openSegment ℝ c z) :=
    segment_subset_closure_openSegment (right_mem_segment ℝ c z)
  obtain ⟨p, hpb, hpseg⟩ := mem_closure_iff.mp hcz _ Metric.isOpen_ball hzb
  have hpY : p ∈ Y := by
    rw [← ho.interior_eq]
    exact hc.openSegment_interior_closure_subset_interior (ho.interior_eq.symm ▸ hcY)
      (frontier_subset_closure hz) hpseg
  have hap : a p = 0 := by
    obtain ⟨s, t, _, _, _, rfl⟩ := hpseg
    simp [hac, haz]
  have hoff : Metric.ball z r ∩ {x | a x ≠ 0} ⊆ Y := by
    rintro x ⟨hxb, hax⟩
    have hs : segment ℝ p x ⊆ Y := by
      apply (convex_segment (𝕜 := ℝ) p x).isPreconnected.subset_of_closure_inter_subset ho
        ⟨p, left_mem_segment ℝ p x, hpY⟩
      rintro w ⟨hwcl, hwseg⟩
      by_contra hw
      have hwf : w ∈ frontier Y := ⟨hwcl, fun hi ↦ hw (interior_subset hi)⟩
      have haw := hwall w ((convex_ball z r).segment_subset hpb hxb hwseg) hwf
      obtain ⟨s, t, _, _, hst, rfl⟩ := hwseg
      simp only [map_add, map_smul, hap, smul_eq_mul, mul_zero, zero_add] at haw
      have ht := (mul_eq_zero.mp haw).resolve_right hax
      subst t
      simp only [add_zero] at hst
      apply hw
      simpa [hst] using hpY
    exact hs (right_mem_segment ℝ p x)
  have hbcl : Metric.ball z r ⊆ closure Y := fun x hx ↦
    closure_mono hoff (Metric.isOpen_ball.inter_closure ⟨hx, dense_off_kernel a ha x⟩)
  have hzi := (Metric.isOpen_ball.subset_interior_iff.mpr hbcl) hzb
  rw [hc.interior_closure_eq_interior_of_nonempty_interior
    (ho.interior_eq.symm ▸ (show Y.Nonempty from ⟨c, hcY⟩))] at hzi
  exact hz.2 hzi

variable [FiniteDimensional ℝ E]

/-- Discard hyperplanes that meet the component, preserving the finite frontier cover. -/
lemma exists_avoiding_cover {Y : Set E} (ho : IsOpen Y) (hc : Convex ℝ Y)
    (A : Finset (E →ₗ[ℝ] ℝ)) (hn : ∀ a ∈ A, a ≠ 0)
    (hcover : ∀ z ∈ frontier Y, ∃ a ∈ A, a z = 0) :
    ∃ B ⊆ A, (∀ a ∈ B, ∀ x ∈ Y, a x ≠ 0) ∧
      ∀ z ∈ frontier Y, ∃ a ∈ B, a z = 0 := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∀ a ∈ A, ∀ x ∈ Y, a x ≠ 0
    · exact ⟨A, Finset.Subset.rfl, h, hcover⟩
    push Not at h
    obtain ⟨a, ha, c, hcY, hac⟩ := h
    have hrem : ∀ z ∈ frontier Y, ∃ b ∈ A.erase a, b z = 0 := by
      intro z hz
      by_contra! hbad
      let U : Set E := ⋂ b ∈ A.erase a, {x | b x ≠ 0}
      have hU : IsOpen U := isOpen_biInter_finset fun b _ ↦
        isOpen_ne_fun b.continuous_of_finiteDimensional continuous_const
      have hzU : z ∈ U := by simpa [U] using hbad
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU
      apply frontier_not_locally_in_kernel ho hc a (hn a ha) hcY hac hz hr
      intro w hwb hw
      obtain ⟨b, hb, hbw⟩ := hcover w hw
      by_cases he : b = a
      · simpa [he] using hbw
      · have hwU := hball hwb
        have hne : ∀ d ∈ A.erase a, d w ≠ 0 := by simpa [U] using hwU
        exact (hne b (Finset.mem_erase.mpr ⟨he, hb⟩) hbw).elim
    obtain ⟨B, hB, havoids, hcov⟩ := ih (A.erase a) (Finset.erase_ssubset ha)
      (fun b hb ↦ hn b (Finset.mem_of_mem_erase hb)) hrem
    exact ⟨B, fun b hb ↦ Finset.mem_of_mem_erase (hB hb), havoids, hcov⟩

end HXTHALFAux

theorem THALF.unitProof_THALF : THALF.UNIT_THALF := by
  classical
  intro E _ _ _ A Z hn hZ hZA y0 hy0 hc
  let Y := connectedComponentIn Zᶜ y0
  have hy : y0 ∈ Y := mem_connectedComponentIn hy0
  have ho : IsOpen Y := hZ.isOpen_compl.connectedComponentIn
  have hpre : IsPreconnected Y := isPreconnected_connectedComponentIn
  have hcover : ∀ z ∈ frontier Y, ∃ a ∈ A, a z = 0 := by
    intro z hz
    apply hZA
    by_contra hout
    have hi : IsPreconnected (insert z Y) :=
      hpre.subset_closure (Set.subset_insert _ _)
        (Set.insert_subset (frontier_subset_closure hz) subset_closure)
    have hsub : insert z Y ⊆ Zᶜ :=
      Set.insert_subset hout (connectedComponentIn_subset _ _)
    have hzY : z ∈ Y := hi.subset_connectedComponentIn (Set.mem_insert_of_mem _ hy) hsub
      (Set.mem_insert _ _)
    exact hz.2 (ho.interior_eq.symm ▸ hzY)
  obtain ⟨B, hBA, havoid, hcov⟩ := HXTHALFAux.exists_avoiding_cover ho hc A hn hcover
  let Ls := (B ∪ B.image Neg.neg).filter (fun l ↦ ∀ x ∈ Y, 0 < l x)
  refine ⟨Ls, ?_, Set.Subset.antisymm ?_ ?_⟩
  · intro l hl
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hl).1 with h | h
    · exact Or.inl (hBA h)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr (by simpa using hBA ha)
  · intro x hx l hl
    exact (Finset.mem_filter.mp hl).2 x hx
  · let H : Set E := {x | ∀ l ∈ Ls, 0 < l x}
    have hH : Convex ℝ H := by
      intro x hx y hy s t hs ht hst l hl
      exact convex_halfSpace_gt l.isLinear 0 (hx l hl) (hy l hl) hs ht hst
    apply hH.isPreconnected.subset_of_closure_inter_subset ho
      ⟨y0, fun l hl ↦ (Finset.mem_filter.mp hl).2 _ hy, hy⟩
    rintro z ⟨hzcl, hzH⟩
    by_contra hz
    obtain ⟨a, ha, haz⟩ := hcov z ⟨hzcl, fun hi ↦ hz (interior_subset hi)⟩
    rcases hpre.mapsTo_Ioi_or_Iio a.continuous_of_finiteDimensional.continuousOn
        (havoid a ha) with hpos | hneg
    · have hmem : a ∈ Ls := Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ ha, fun _ hx ↦ hpos hx⟩
      exact (ne_of_gt (hzH a hmem)) haz
    · have hmem : -a ∈ Ls := Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha),
          fun x hx ↦ show 0 < -(a x) from neg_pos.mpr (hneg hx : a x < 0)⟩
      simpa [haz] using hzH (-a) hmem
