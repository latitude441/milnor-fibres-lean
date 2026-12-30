/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.FaceSteps

/-!
# Section 7.2: the slit and the cut of a face

HAND PROOF. Steps 2 and 3 of the hand proof in `FaceSteps`: `slit` for an edge with one end on the boundary of the face, `cut` for an edge with two ends there. `opp` is the interchange of the two halves of the disc by `z ↦ -z`.

FIDELITY STATEMENT. Lemmas for `MilnorFibres.PlaneGraph.schoenflies_faces`. No cited hypothesis.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.FaceSteps
open Set Metric Topology Filter DiscCuts

variable {T : Type} [TopologicalSpace T] {X W F : Set T} {f : ℂ → T}

theorem im_closed {Φ : ℂ ≃ₜ ℂ} {z : ℂ} (h : z ∈ Φ '' closedBall 0 1) : z ∈ Φ '' ball 0 1 ∨ z ∈ Φ '' sphere 0 1 := by
  obtain ⟨w, hw, rfl⟩ := h
  exact (cb hw).imp (mem_image_of_mem Φ) (mem_image_of_mem Φ)

/-- a chord through the centre that is symmetric: `z ↦ -z` interchanges the two halves -/
theorem opp {α : ℝ} {K : Set ℂ} (hK : ∀ z ∈ K, -z ∈ K) (hs : ∀ z ∈ K, z ∈ sphere (0 : ℂ) 1 → z = ex α ∨ z = -ex α) {Φ₁ Φ₂ : ℂ ≃ₜ ℂ}
    (h1 : Φ₁ '' sphere 0 1 = ex '' Icc α (α + Real.pi) ∪ K) (hU : Φ₁ '' ball 0 1 ∪ Φ₂ '' ball 0 1 = ball 0 1 \ K) (hd : Disjoint (Φ₁ '' ball 0 1) (Φ₂ '' ball 0 1)) :
    (∀ z ∈ Φ₁ '' ball 0 1, -z ∈ Φ₂ '' ball 0 1) ∧ ∀ z ∈ Φ₂ '' ball 0 1, -z ∈ Φ₁ '' ball 0 1 := by
  have pp := Real.pi_pos
  have o1 : IsOpen (Φ₁ '' ball 0 1) := Φ₁.isOpenMap _ isOpen_ball
  have o2 : IsOpen (Φ₂ '' ball 0 1) := Φ₂.isOpenMap _ isOpen_ball
  have cn : ∀ Φ : ℂ ≃ₜ ℂ, IsPreconnected ((fun z => -z) '' (Φ '' ball 0 1)) := fun Φ => ((convex_ball (0 : ℂ) 1).isPreconnected.image _ Φ.continuous.continuousOn).image _ continuous_neg.continuousOn
  have ng : ∀ z ∈ ball (0 : ℂ) 1 \ K, -z ∈ ball (0 : ℂ) 1 \ K := fun z hz => ⟨by rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hz.1, fun h => hz.2 (by have := hK _ h; rwa [neg_neg] at this)⟩
  have s1 : (fun z => -z) '' (Φ₁ '' ball 0 1) ⊆ Φ₁ '' ball 0 1 ∪ Φ₂ '' ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩; rw [hU]; exact ng z (hU ▸ Or.inl hz)
  have s2 : (fun z => -z) '' (Φ₂ '' ball 0 1) ⊆ Φ₁ '' ball 0 1 ∪ Φ₂ '' ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩; rw [hU]; exact ng z (hU ▸ Or.inr hz)
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- the first half does not go to itself
  have key : ¬ (fun z => -z) '' (Φ₁ '' ball 0 1) ⊆ Φ₁ '' ball 0 1 := fun hh => by
    have c1 : Φ₁ '' closedBall 0 1 = closure (Φ₁ '' ball 0 1) := by rw [← closure_ball (0 : ℂ) one_ne_zero, Φ₁.image_closure]
    have a1 : ex (α + Real.pi / 2) ∈ Φ₁ '' closedBall 0 1 := image_mono sphere_subset_closedBall (h1 ▸ Or.inl ⟨_, ⟨by linarith, by linarith⟩, rfl⟩)
    have a2 : -ex (α + Real.pi / 2) ∈ Φ₁ '' closedBall 0 1 := by
      rw [c1] at a1 ⊢
      exact map_mem_closure continuous_neg a1 fun z hz => hh ⟨z, hz, rfl⟩
    have a3 : -ex (α + Real.pi / 2) ∈ sphere (0 : ℂ) 1 := by rw [← ex_pi]; exact ex_sphere _
    have a4 := (im_closed a2).resolve_left fun h => bs (hU ▸ Or.inl h : _ ∈ ball (0 : ℂ) 1 \ K).1 a3
    rw [h1, ← ex_pi] at a4
    rcases a4 with ⟨θ, hθ, e⟩ | h
    · have := ex_eq e (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩); linarith [hθ.2]
    · rcases hs _ h (ex_sphere _) with e | e
      · have := ex_eq e (abs_lt.2 ⟨by linarith, by linarith⟩); linarith
      · rw [← ex_pi] at e
        have := ex_eq e (abs_lt.2 ⟨by linarith, by linarith⟩); linarith
  have d1 := (isPreconnected_iff_subset_of_disjoint.1 (cn Φ₁) _ _ o1 o2 s1 (by rw [hd.inter_eq, inter_empty])).resolve_left key
  refine ⟨fun z hz => d1 ⟨z, hz, rfl⟩, ?_⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 (cn Φ₂) _ _ o1 o2 s2 (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact fun z hz => h ⟨z, hz, rfl⟩
  · have b1 : Φ₁ 0 ∈ Φ₁ '' ball 0 1 := ⟨0, m0, rfl⟩
    have b2 := h ⟨_, d1 ⟨_, b1, rfl⟩, rfl⟩
    simp only [neg_neg] at b2
    exact absurd b2 (Set.disjoint_left.1 hd b1)

theorem sq_fin {S : Set ℂ} (h : S.Finite) : {z : ℂ | z ^ 2 ∈ S}.Finite := by
  have : {z : ℂ | z ^ 2 ∈ S} ⊆ ⋃ w ∈ S, {z : ℂ | z ^ 2 = w} := fun z hz => mem_biUnion hz rfl
  refine (h.biUnion fun w _ => ?_).subset this
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) (by norm_num)
  refine ((Set.finite_singleton u).insert (-u)).subset fun z hz => ?_
  have hz : z ^ 2 = u ^ 2 := hz.trans hu.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- the square is injective near each point that is not `0` -/
theorem sq_inj {u : ℂ} (hu : u ≠ 0) : InjOn (fun z : ℂ => z ^ 2) (ball u ‖u‖) := fun z hz w hw e => by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show z ^ 2 = w ^ 2 from e) with h | h
  · exact h
  · exfalso
    rw [mem_ball, dist_eq_norm] at hz hw
    have h1 : (z - u) + (w - u) = -(2 * u) := by rw [h]; ring
    have h2 := norm_add_le (z - u) (w - u)
    rw [h1, norm_neg, norm_mul, Complex.norm_ofNat] at h2; linarith

/-- the slit, for a path that ends at the centre -/
theorem slit0 [T2Space T] (h : Dsc X W F f) (hX : Disjoint F X) {e : ℝ → T} (hi : InjOn e (Icc 0 1)) (h0 : e 0 ∈ X ∧ e 0 ∈ W) (h1 : ∀ t ∈ Ioc (0 : ℝ) 1, e t ∈ F) (hW : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∉ W)
    {γ : ℝ → ℂ} (cγ : ContinuousOn γ (Icc 0 1)) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (0 : ℂ) 1 ∧ f (γ t) = e t) (γ1 : γ 1 = 0) :
    ∃ g, Dsc (X ∪ e '' Icc 0 1) (W ∪ {e 1}) (F \ e '' Icc 0 1) g ∧ Tip g (e 1) := by
  have pp := Real.pi_pos
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have γi : InjOn γ (Icc 0 1) := fun s hs t ht hh => hi hs ht (by rw [← (hγ s hs).2, ← (hγ t ht).2, hh])
  have γb : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht => h.inb hX (hγ t ⟨ht.1.le, ht.2⟩).1 (by rw [(hγ t ⟨ht.1.le, ht.2⟩).2]; exact h1 t ht)
  have γ0 : γ 0 ∈ sphere (0 : ℂ) 1 := h.ins hX (hγ 0 z0).1 (by rw [(hγ 0 z0).2]; exact h0.1)
  have γs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ sphere (0 : ℂ) 1 → t = 0 := fun t ht hh => by
    by_contra hn; exact bs (γb t ⟨lt_of_le_of_ne ht.1 (Ne.symm hn), ht.2⟩) hh
  obtain ⟨r, cr, hr⟩ := sqrt_path cγ (fun t ht hh => ht.2.ne (γi ⟨ht.1, ht.2.le⟩ z1 (hh.trans γ1.symm))) γ1
  have ri : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, r s ^ 2 = r t ^ 2 → s = t := fun s hs t ht hh => γi hs ht (by rw [← hr s hs, ← hr t ht, hh])
  have r1 : r 1 = 0 := by have := hr 1 z1; rw [γ1] at this; exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have rn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ {S : ℂ → Prop}, True → ‖r t‖ ^ 2 = ‖γ t‖ := fun t ht _ _ => by rw [← hr t ht, norm_pow]
  have rs : r 0 ∈ sphere (0 : ℂ) 1 := by
    have := rn 0 z0 (S := fun _ => True) trivial
    rw [mem_sphere_zero_iff_norm.1 γ0] at this
    exact mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this)
  have rb : ∀ t ∈ Ioc (0 : ℝ) 1, ‖r t‖ < 1 := fun t ht => by
    have := rn t ⟨ht.1.le, ht.2⟩ (S := fun _ => True) trivial
    have h2 := mem_ball_zero_iff.1 (γb t ht)
    rw [← this] at h2
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h2
  obtain ⟨α, -, hα⟩ := ex_onto 0 rs
  -- the chord
  let Γ : ℝ → ℂ := fun s => if s ≤ 1 / 2 then r (2 * s) else -r (2 - 2 * s)
  have Γ1 : ∀ s, s ≤ 1 / 2 → Γ s = r (2 * s) := fun s hs => if_pos hs
  have Γ2 : ∀ s, 1 / 2 ≤ s → Γ s = -r (2 - 2 * s) := fun s hs => by
    rcases hs.eq_or_lt with h | h
    · rw [← h, Γ1 _ le_rfl]; norm_num; rw [r1, neg_zero]
    · exact if_neg (not_le.2 h)
  have m1 : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) (1 / 2) → 2 * s ∈ Icc (0 : ℝ) 1 := fun {s} hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have m2 : ∀ {s : ℝ}, s ∈ Icc (1 / 2 : ℝ) 1 → 2 - 2 * s ∈ Icc (0 : ℝ) 1 := fun {s} hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have spl : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have Γc : ContinuousOn Γ (Icc 0 1) := by
    rw [spl]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (cr.comp (f := fun s : ℝ => 2 * s) (by fun_prop) fun s hs => m1 hs).congr fun s hs => Γ1 s hs.2
    · exact ((cr.comp (f := fun s : ℝ => 2 - 2 * s) (by fun_prop) fun s hs => m2 hs).neg).congr fun s hs => Γ2 s hs.1
  have Γi : InjOn Γ (Icc 0 1) := by
    have cross : ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (1 / 2 : ℝ) 1, Γ s = Γ t → s = t := fun s hs t ht hh => by
      rw [Γ1 s hs.2, Γ2 t ht.1] at hh
      have h2 := ri _ (m1 hs) _ (m2 ht) (by rw [hh, neg_sq])
      rw [← h2] at hh
      have h3 : r (2 * s) = 0 := by linear_combination hh / 2
      have h4 := ri _ (m1 hs) 1 z1 (by rw [h3, r1])
      linarith
    intro s hs t ht hh
    rw [spl] at hs ht
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · rw [Γ1 s hs.2, Γ1 t ht.2] at hh; have := ri _ (m1 hs) _ (m1 ht) (by rw [hh]); linarith
    · exact cross s hs t ht hh
    · exact (cross t ht s hs hh.symm).symm
    · rw [Γ2 s hs.1, Γ2 t ht.1] at hh; have := ri _ (m2 hs) _ (m2 ht) (by rw [neg_injective hh]); linarith
  have Γb : ∀ s ∈ Ioo (0 : ℝ) 1, Γ s ∈ ball (0 : ℂ) 1 := fun s hs => by
    rw [mem_ball_zero_iff]
    rcases le_total s (1 / 2) with h | h
    · rw [Γ1 s h]; exact rb _ ⟨by linarith [hs.1], by linarith⟩
    · rw [Γ2 s h, norm_neg]; exact rb _ ⟨by linarith [hs.2], by linarith⟩
  have Γ00 : Γ 0 = ex α := by rw [Γ1 0 (by norm_num), mul_zero, hα]
  have Γ11 : Γ 1 = ex (α + Real.pi) := by rw [Γ2 1 (by norm_num), ex_pi, hα]; norm_num
  obtain ⟨Φ₁, Φ₂, P1, -, hU, hd⟩ := chord Γc Γi Γb Γ00 Γ11 (by linarith) (by linarith)
  set K := Γ '' Icc 0 1
  have Kr : ∀ z, z ∈ K ↔ ∃ t ∈ Icc (0 : ℝ) 1, z = r t ∨ z = -r t := fun z => by
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [spl] at hs
      rcases hs with hs | hs
      · exact ⟨_, m1 hs, Or.inl (Γ1 s hs.2)⟩
      · exact ⟨_, m2 hs, Or.inr (Γ2 s hs.1)⟩
    · rintro ⟨t, ht, rfl | rfl⟩
      · exact ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by rw [Γ1 _ (by linarith [ht.2])]; congr 1; ring⟩
      · exact ⟨1 - t / 2, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [Γ2 _ (by linarith [ht.2])]; congr 2; ring⟩
  have Ksq : ∀ z, z ∈ K ↔ z ^ 2 ∈ γ '' Icc 0 1 := fun z => by
    rw [Kr]; constructor
    · rintro ⟨t, ht, rfl | rfl⟩
      · exact ⟨t, ht, (hr t ht).symm⟩
      · exact ⟨t, ht, by rw [neg_sq, hr t ht]⟩
    · rintro ⟨t, ht, hh⟩
      rw [← hr t ht] at hh
      exact ⟨t, ht, sq_eq_sq_iff_eq_or_eq_neg.1 hh.symm⟩
  have Kn : ∀ z ∈ K, -z ∈ K := fun z hz => by rw [Ksq, neg_sq, ← Ksq]; exact hz
  have Ks : ∀ z ∈ K, z ∈ sphere (0 : ℂ) 1 → z = ex α ∨ z = -ex α := fun z hz hs => by
    obtain ⟨t, ht, hh⟩ := (Kr z).1 hz
    have : t = 0 := by
      by_contra hn
      have h2 := rb t ⟨lt_of_le_of_ne ht.1 (Ne.symm hn), ht.2⟩
      rcases hh with rfl | rfl
      · rw [mem_sphere_zero_iff_norm.1 hs] at h2; exact lt_irrefl _ h2
      · rw [mem_sphere_zero_iff_norm, norm_neg] at hs; rw [hs] at h2; exact lt_irrefl _ h2
    rw [hα, ← this]; exact hh
  obtain ⟨O1, O2⟩ := opp Kn Ks P1 hU hd
  have B : ∀ z ∈ ball (0 : ℂ) 1, Φ₁ z ∈ ball (0 : ℂ) 1 \ K := fun z hz => hU ▸ Or.inl ⟨z, hz, rfl⟩
  have S : ∀ z ∈ sphere (0 : ℂ) 1, Φ₁ z ∈ sphere (0 : ℂ) 1 ∨ Φ₁ z ∈ K := fun z hz => by
    have : Φ₁ z ∈ ex '' Icc α (α + Real.pi) ∪ K := P1 ▸ mem_image_of_mem Φ₁ hz
    refine this.imp ?_ id
    rintro ⟨θ, -, hh⟩; rw [← hh]; exact ex_sphere _
  have sqs : ∀ z : ℂ, z ∈ sphere (0 : ℂ) 1 → z ^ 2 ∈ sphere (0 : ℂ) 1 := fun z hz => by rw [mem_sphere_zero_iff_norm, norm_pow, mem_sphere_zero_iff_norm.1 hz, one_pow]
  have sqb : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 ↔ z ^ 2 ∈ ball (0 : ℂ) 1 := fun z => by rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_pow, sq_lt_one_iff₀ (norm_nonneg _)]
  have sqc : ∀ z ∈ closedBall (0 : ℂ) 1, (Φ₁ z) ^ 2 ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rcases cb hz with h | h
    · exact ball_subset_closedBall ((sqb _).1 (B z h).1)
    · rcases S z h with h | h
      · exact sphere_subset_closedBall (sqs _ h)
      · obtain ⟨t, ht, hh⟩ := (Ksq _).1 h; rw [← hh]; exact (hγ t ht).1
  have gc : Continuous fun z => (Φ₁ z) ^ 2 := Φ₁.continuous.pow 2
  have kc : IsClosed (γ '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn cγ).isClosed
  refine ⟨fun z => f ((Φ₁ z) ^ 2), ⟨h.c.comp gc.continuousOn sqc, fun z hz w hw hh => ?_, ?_, fun z hz => ?_, ?_, fun z hz hn => ?_⟩, fun z hz w hw e1 e2 => ?_, fun θ hθ => ?_⟩
  · have h2 := h.i ((sqb _).1 (B z hz).1) ((sqb _).1 (B w hw).1) hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact Φ₁.injective h3
    · have := O1 _ ⟨w, hw, rfl⟩; rw [← h3] at this
      exact absurd this (Set.disjoint_left.1 hd ⟨z, hz, rfl⟩)
  · ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨h.bF ((sqb _).1 (B z hz).1), ?_⟩
      rintro ⟨t, ht, hh⟩
      refine (B z hz).2 ((Ksq _).2 ⟨t, ht, ?_⟩)
      have h2 : γ t ∈ ball (0 : ℂ) 1 := h.inb hX (hγ t ht).1 (by rw [(hγ t ht).2, hh]; exact h.bF ((sqb _).1 (B z hz).1))
      exact h.i h2 ((sqb _).1 (B z hz).1) ((hγ t ht).2.trans hh)
    · rintro ⟨hx, hn⟩
      rw [← h.im] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) (by norm_num)
      have h2 : u ∈ ball (0 : ℂ) 1 \ K := ⟨(sqb u).2 (by rw [hu]; exact hw), fun hK => by
        obtain ⟨t, ht, hh⟩ := (Ksq u).1 hK
        exact hn ⟨t, ht, by rw [← (hγ t ht).2, hh, hu]⟩⟩
      rw [← hU] at h2
      rcases h2 with ⟨z, hz, hh⟩ | h2
      · exact ⟨z, hz, by simp only [hh, hu]⟩
      · obtain ⟨z, hz, hh⟩ := O2 _ h2
        exact ⟨z, hz, by simp only [hh, neg_sq, hu]⟩
  · rcases S z hz with h2 | h2
    · exact Or.inl (h.s _ (sqs _ h2))
    · obtain ⟨t, ht, hh⟩ := (Ksq _).1 h2
      right; show f _ ∈ _; rw [← hh, (hγ t ht).2]; exact ⟨t, ht, rfl⟩
  · refine ((sq_fin ((h.fin.insert (γ 0)).insert 0)).preimage Φ₁.injective.injOn).subset ?_
    rintro z ⟨hz, hw⟩
    show (Φ₁ z) ^ 2 ∈ insert 0 (insert (γ 0) {z | z ∈ sphere (0 : ℂ) 1 ∧ f z ∈ W})
    have ne1 : ∀ x ∈ X, x ≠ e 1 := fun x hx hh => Set.disjoint_left.1 hX (h1 1 ⟨one_pos, le_rfl⟩) (hh ▸ hx)
    rcases S z hz with h2 | h2
    · have h3 := sqs _ h2
      exact Or.inr (Or.inr ⟨h3, hw.resolve_right (ne1 _ (h.s _ h3))⟩)
    · obtain ⟨t, ht, hh⟩ := (Ksq _).1 h2
      have hw : f ((Φ₁ z) ^ 2) ∈ W ∪ {e 1} := hw
      rw [← hh, (hγ t ht).2] at hw
      rw [← hh]
      rcases hw with hw | hw
      · rcases ht.1.eq_or_lt with h4 | h4
        · rw [← h4]; exact Or.inr (Or.inl rfl)
        · rcases ht.2.eq_or_lt with h5 | h5
          · rw [h5, γ1]; exact Or.inl rfl
          · exact absurd hw (hW t ⟨h4, h5⟩)
      · rw [hi ht z1 hw, γ1]; exact Or.inl rfl
  · have hn : f ((Φ₁ z) ^ 2) ∉ W ∪ {e 1} := hn
    have u0 : Φ₁ z ≠ 0 := fun hh => hn (Or.inr (by rw [hh, zero_pow two_ne_zero, ← γ1]; exact (hγ 1 z1).2))
    refine li_comp h gc.continuousAt (N0 := Φ₁ ⁻¹' ball (Φ₁ z) ‖Φ₁ z‖) (Φ₁.continuous.continuousAt (ball_mem_nhds _ (norm_pos_iff.2 u0))) (fun w hw w' hw' hh => Φ₁.injective (sq_inj u0 hw hw' hh)) ?_
    rcases cb (sqc z (sphere_subset_closedBall hz)) with h2 | h2
    · exact Or.inl h2
    · refine Or.inr ⟨h2, fun hh => hn (Or.inl hh), (γ '' Icc 0 1)ᶜ, kc.isOpen_compl.mem_nhds ?_, fun w hw hn' => ?_⟩
      · rintro ⟨t, ht, hh⟩
        have h3 := γs t ht (by rw [hh]; exact h2)
        refine hn (Or.inl ?_)
        rw [← hh, (hγ t ht).2, h3]; exact h0.2
      · rcases S w hw with h3 | h3
        · exact sqs _ h3
        · exact absurd ((Ksq _).1 h3) hn'
  -- the tip
  all_goals
    have T0 : ∀ z ∈ closedBall (0 : ℂ) 1, f ((Φ₁ z) ^ 2) = e 1 → Φ₁ z = 0 := fun z hz hh => by
      have h2 := h.inb hX (sqc z hz) (by rw [hh]; exact h1 1 ⟨one_pos, le_rfl⟩)
      have h3 := h.i h2 (γb 1 ⟨one_pos, le_rfl⟩) (by rw [hh, (hγ 1 z1).2])
      rw [γ1] at h3; exact pow_eq_zero_iff two_ne_zero |>.1 h3
  · exact Φ₁.injective ((T0 z (sphere_subset_closedBall hz) e1).trans (T0 w (sphere_subset_closedBall hw) e2).symm)
  · have u0 := T0 _ (sphere_subset_closedBall (ex_sphere θ)) hθ
    have h2 : ∀ᶠ t in 𝓝 θ, Φ₁ (ex t) ∈ ball (0 : ℂ) 1 := (Φ₁.continuous.comp ex_cont).continuousAt.eventually (isOpen_ball.mem_nhds (by show Φ₁ (ex θ) ∈ _; rw [u0]; exact mem_ball_self one_pos))
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 h2
    let ε := min δ Real.pi
    have ε0 : 0 < ε := lt_min δ0 pp
    have near : ∀ t, |t - θ| < ε → Φ₁ (ex t) ∈ ball (0 : ℂ) 1 ∧ Φ₁ (ex t) ∈ K ∧ (t ≠ θ → Φ₁ (ex t) ≠ 0) := fun t ht => by
      have h3 := hδ (show dist t θ < δ from lt_of_lt_of_le ht (min_le_left _ _))
      refine ⟨h3, (S _ (ex_sphere t)).resolve_left fun h' => bs h3 h', fun hne hh => hne ?_⟩
      exact ex_eq (Φ₁.injective (hh.trans u0.symm)) (by linarith [lt_of_lt_of_le ht (min_le_right _ _)])
    have half : ∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, |t - θ| < ε ∧ t ≠ θ) → InjOn (fun z => f ((Φ₁ z) ^ 2)) (ex '' insert θ J) := fun J hJ hh => by
      have kP : IsClosed (r '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn cr).isClosed
      have kM : IsClosed ((fun t => -r t) '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn cr.neg).isClosed
      have h3 := isPreconnected_iff_subset_of_disjoint.1 (hJ.image (fun t => Φ₁ (ex t)) (Φ₁.continuous.comp ex_cont).continuousOn) _ _ kP.isOpen_compl kM.isOpen_compl (by
          rintro _ ⟨t, ht, rfl⟩
          by_contra hn
          rw [mem_union, not_or, notMem_compl_iff, notMem_compl_iff] at hn
          obtain ⟨⟨a, ha, h4⟩, b, hb, h5⟩ := hn
          have h4 : r a = Φ₁ (ex t) := h4
          have h5 : -r b = r a := h5.trans h4.symm
          have h6 := ri a ha b hb (by rw [← h5, neg_sq])
          rw [← h6] at h5
          exact (near t (hh t ht).1).2.2 (hh t ht).2 (by rw [← h4]; linear_combination -h5 / 2)) (by
          refine Set.eq_empty_iff_forall_notMem.2 ?_
          rintro _ ⟨⟨t, ht, rfl⟩, h4, h5⟩
          obtain ⟨a, ha, h6⟩ := (Kr _).1 (near t (hh t ht).1).2.1
          rcases h6 with h6 | h6
          · exact h4 ⟨a, ha, h6.symm⟩
          · exact h5 ⟨a, ha, h6.symm⟩)
      have bb : ∀ t ∈ insert θ J, Φ₁ (ex t) ∈ ball (0 : ℂ) 1 := by
        rintro t (rfl | ht)
        · rw [u0]; exact mem_ball_self one_pos
        · exact (near t (hh t ht).1).1
      have same : (∀ t ∈ insert θ J, ∃ a ∈ Icc (0 : ℝ) 1, Φ₁ (ex t) = -r a) ∨ (∀ t ∈ insert θ J, ∃ a ∈ Icc (0 : ℝ) 1, Φ₁ (ex t) = r a) := by
        rcases h3 with h3 | h3
        · left; rintro t (rfl | ht)
          · exact ⟨1, z1, by rw [u0, r1, neg_zero]⟩
          · obtain ⟨a, ha, h6⟩ := (Kr _).1 (near t (hh t ht).1).2.1
            exact ⟨a, ha, h6.resolve_left fun h7 => h3 ⟨t, ht, rfl⟩ ⟨a, ha, h7.symm⟩⟩
        · right; rintro t (rfl | ht)
          · exact ⟨1, z1, by rw [u0, r1]⟩
          · obtain ⟨a, ha, h6⟩ := (Kr _).1 (near t (hh t ht).1).2.1
            exact ⟨a, ha, h6.resolve_right fun h7 => h3 ⟨t, ht, rfl⟩ ⟨a, ha, h7.symm⟩⟩
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h4
      have h5 := h.i ((sqb _).1 (bb s hs)) ((sqb _).1 (bb t ht)) h4
      refine Φ₁.injective ?_
      rcases same with h6 | h6
      · obtain ⟨a, ha, h7⟩ := h6 s hs; obtain ⟨b, hb, h8⟩ := h6 t ht
        rw [h7, h8, neg_sq, neg_sq] at h5; rw [h7, h8, ri a ha b hb h5]
      · obtain ⟨a, ha, h7⟩ := h6 s hs; obtain ⟨b, hb, h8⟩ := h6 t ht
        rw [h7, h8] at h5; rw [h7, h8, ri a ha b hb h5]
    refine ⟨ε, ε0, ?_, ?_⟩
    · refine (half (Ioo θ (θ + ε)) isPreconnected_Ioo fun t ht => ⟨abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.1.ne'⟩).mono (image_mono fun t ht => ?_)
      rcases ht.1.eq_or_lt with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr ⟨h', ht.2⟩
    · refine (half (Ioo (θ - ε) θ) isPreconnected_Ioo fun t ht => ⟨abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.2.ne⟩).mono (image_mono fun t ht => ?_)
      rcases ht.2.eq_or_lt with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨ht.1, h'⟩

/-- **the slit**: an edge with one end on the boundary of the face -/
theorem slit [T2Space T] (h : Dsc X W F f) (hX : Disjoint F X) {e : ℝ → T} (he : ContinuousOn e (Icc 0 1)) (hi : InjOn e (Icc 0 1)) (h0 : e 0 ∈ X ∧ e 0 ∈ W) (h1 : ∀ t ∈ Ioc (0 : ℝ) 1, e t ∈ F) (hW : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∉ W) :
    ∃ g, Dsc (X ∪ e '' Icc 0 1) (W ∪ {e 1}) (F \ e '' Icc 0 1) g ∧ Tip g (e 1) := by
  have m1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  obtain ⟨γ, cγ, hγ⟩ := lift_arc h hX he (fun t ht => h1 t ⟨ht.1, ht.2.le⟩) (fib_X h hX h0.1 h0.2) (fib_F h hX (h1 1 m1))
  have b1 : γ 1 ∈ ball (0 : ℂ) 1 := h.inb hX (hγ 1 ⟨zero_le_one, le_rfl⟩).1 (by rw [(hγ 1 ⟨zero_le_one, le_rfl⟩).2]; exact h1 1 m1)
  obtain ⟨Ψ, p1, p2, p3⟩ := move (mem_ball_zero_iff.1 b1)
  have p4 : ∀ z ∈ closedBall (0 : ℂ) 1, Ψ.symm z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rcases cb hz with h | h
    · rw [← p1] at h; obtain ⟨w, hw, rfl⟩ := h; rw [Ψ.symm_apply_apply]; exact ball_subset_closedBall hw
    · rw [← p2] at h; obtain ⟨w, hw, rfl⟩ := h; rw [Ψ.symm_apply_apply]; exact sphere_subset_closedBall hw
  exact slit0 (h.homeo Ψ p1 p2) hX hi h0 h1 hW (γ := fun t => Ψ.symm (γ t)) (Ψ.symm.continuous.comp_continuousOn cγ)
    (fun t ht => ⟨p4 _ (hγ t ht).1, by simp only [Ψ.apply_symm_apply]; exact (hγ t ht).2⟩) (by rw [← p3, Ψ.symm_apply_apply])

/-- one of the two parts of a face that is cut -/
theorem side [T2Space T] {e : ℝ → T} (h : Dsc X (W ∪ {e 0}) F f) (hX : Disjoint F X) (hi : InjOn e (Icc 0 1)) (h0 : e 0 ∈ X) (h1 : e 1 ∈ X ∧ e 1 ∈ W) (hm : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∈ F) (hW : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∉ W)
    (hT : ∀ z ∈ sphere (0 : ℂ) 1, ∀ z' ∈ sphere (0 : ℂ) 1, f z = e 0 → f z' = e 0 → z = z') {γ : ℝ → ℂ} (cγ : ContinuousOn γ (Icc 0 1)) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (0 : ℂ) 1 ∧ f (γ t) = e t)
    {A : Set ℂ} (hA : A ⊆ sphere 0 1) (h0A : γ 0 ∈ A) {N : Set ℂ} (hN : N ∈ 𝓝 (γ 0)) (hNi : InjOn f (A ∩ N)) {Φ : ℂ ≃ₜ ℂ} (P1 : Φ '' sphere 0 1 = A ∪ γ '' Icc 0 1) (P2 : Φ '' ball 0 1 ⊆ ball 0 1) :
    Dsc (X ∪ e '' Icc 0 1) W (f '' (Φ '' ball 0 1)) fun z => f (Φ z) := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have γi : InjOn γ (Icc 0 1) := fun s hs t ht hh => hi hs ht (by rw [← (hγ s hs).2, ← (hγ t ht).2, hh])
  have ends : ∀ t ∈ Icc (0 : ℝ) 1, e t ∈ X → t = 0 ∨ t = 1 := fun t ht hh => by
    by_contra hn; push Not at hn
    exact Set.disjoint_left.1 hX (hm t ⟨lt_of_le_of_ne ht.1 hn.1.symm, lt_of_le_of_ne ht.2 hn.2⟩) hh
  have S : ∀ z ∈ sphere (0 : ℂ) 1, Φ z ∈ A ∨ Φ z ∈ γ '' Icc 0 1 := fun z hz => (P1 ▸ mem_image_of_mem Φ hz : Φ z ∈ A ∪ γ '' Icc 0 1)
  have B : ∀ z ∈ ball (0 : ℂ) 1, Φ z ∈ ball (0 : ℂ) 1 := fun z hz => P2 ⟨z, hz, rfl⟩
  have kc : IsClosed (γ '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn cγ).isClosed
  refine ⟨h.c.comp Φ.continuous.continuousOn fun z hz => ?_, fun z hz w hw hh => Φ.injective (h.i (B z hz) (B w hw) hh), (image_image _ _ _).symm, fun z hz => ?_, ?_, fun z hz hn => ?_⟩
  · rcases cb hz with h' | h'
    · exact ball_subset_closedBall (B z h')
    · rcases S z h' with h2 | ⟨t, ht, hh⟩
      · exact sphere_subset_closedBall (hA h2)
      · rw [← hh]; exact (hγ t ht).1
  · rcases S z hz with h2 | ⟨t, ht, hh⟩
    · exact Or.inl (h.s _ (hA h2))
    · right; show f (Φ z) ∈ _; rw [← hh, (hγ t ht).2]; exact ⟨t, ht, rfl⟩
  · refine (h.fin.preimage Φ.injective.injOn).subset ?_
    rintro z ⟨hz, hw⟩
    have hw : f (Φ z) ∈ W := hw
    refine ⟨?_, Or.inl hw⟩
    rcases S z hz with h2 | ⟨t, ht, hh⟩
    · exact hA h2
    · rw [← hh]; refine h.ins hX (hγ t ht).1 ?_
      rw [← hh, (hγ t ht).2] at hw
      rw [(hγ t ht).2]
      rcases ht.1.eq_or_lt with h4 | h4
      · rw [← h4]; exact h0
      · rcases ht.2.eq_or_lt with h5 | h5
        · rw [h5]; exact h1.1
        · exact absurd hw (hW t ⟨h4, h5⟩)
  · have hn : f (Φ z) ∉ W := hn
    by_cases hb : Φ z ∈ ball (0 : ℂ) 1
    · exact li_comp h Φ.continuous.continuousAt univ_mem Φ.injective.injOn (Or.inl hb)
    by_cases hz0 : Φ z = γ 0
    · -- the point over the tip
      have hg1 : γ 0 ≠ γ 1 := fun hh => zero_ne_one (γi z0 z1 hh)
      refine ⟨Φ ⁻¹' (N ∩ {γ 1}ᶜ), Φ.continuous.continuousAt (by rw [hz0]; exact inter_mem hN (isOpen_compl_singleton.mem_nhds hg1)), ?_⟩
      have mix : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ γ 1 → f x = f (γ t) → t = 0 := fun x hx t ht h2 hh => by
        rw [(hγ t ht).2] at hh
        exact (ends t ht (hh ▸ h.s x (hA hx))).resolve_right fun h3 => h2 (by rw [h3])
      rintro w ⟨hw, hwN, hw1⟩ w' ⟨hw', hwN', hw1'⟩ hh
      have hh : f (Φ w) = f (Φ w') := hh
      refine Φ.injective ?_
      rcases S w hw with h2 | ⟨t, ht, h2⟩ <;> rcases S w' hw' with h3 | ⟨t', ht', h3⟩
      · exact hNi ⟨h2, hwN⟩ ⟨h3, hwN'⟩ hh
      · have := mix _ h2 t' ht' (by rw [h3]; exact hw1') (by rw [h3]; exact hh)
        rw [this] at h3
        exact hNi ⟨h2, hwN⟩ ⟨h3 ▸ h0A, hwN'⟩ hh
      · have := mix _ h3 t ht (by rw [h2]; exact hw1) (by rw [h2]; exact hh.symm)
        rw [this] at h2
        exact hNi ⟨h2 ▸ h0A, hwN⟩ ⟨h3, hwN'⟩ hh
      · rw [← h2, ← h3, (hγ t ht).2, (hγ t' ht').2] at hh
        rw [← h2, ← h3, hi ht ht' hh]
    · have nK : Φ z ∉ γ '' Icc 0 1 := by
        rintro ⟨t, ht, hh⟩
        rcases ht.1.eq_or_lt with h4 | h4
        · exact hz0 (by rw [← hh, ← h4])
        · rcases ht.2.eq_or_lt with h5 | h5
          · exact hn (by rw [← hh, (hγ t ht).2, h5]; exact h1.2)
          · exact hb (by rw [← hh]; exact h.inb hX (hγ t ht).1 (by rw [(hγ t ht).2]; exact hm t ⟨h4, h5⟩))
      have hzA := hA ((S z hz).resolve_right nK)
      refine li_comp h Φ.continuous.continuousAt univ_mem Φ.injective.injOn (Or.inr ⟨hzA, ?_, _, kc.isOpen_compl.mem_nhds nK, fun w hw hw' => hA ((S w hw).resolve_right hw')⟩)
      rintro (h2 | h2)
      · exact hn h2
      · exact hz0 (hT _ hzA _ (hA h0A) h2 (hγ 0 z0).2)

/-- **the cut**: an edge with two ends on the boundary of the face, where the first end is the tip of a slit -/
theorem cut [T2Space T] {e : ℝ → T} (h : Dsc X (W ∪ {e 0}) F f) (hX : Disjoint F X) (hF : IsOpen F) (he : ContinuousOn e (Icc 0 1)) (hi : InjOn e (Icc 0 1)) (h0 : e 0 ∈ X) (h1 : e 1 ∈ X ∧ e 1 ∈ W) (hm : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∈ F) (hW : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∉ W)
    (hT : Tip f (e 0)) :
    ∃ F₁ F₂ g₁ g₂, Dsc (X ∪ e '' Icc 0 1) W F₁ g₁ ∧ Dsc (X ∪ e '' Icc 0 1) W F₂ g₂ ∧ IsOpen F₁ ∧ IsOpen F₂ ∧ F₁ ∪ F₂ = F \ e '' Icc 0 1 ∧ Disjoint F₁ F₂ := by
  have pp := Real.pi_pos
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨γ, cγ, hγ⟩ := lift_arc h hX he hm (fib_X h hX h0 (Or.inr rfl)) (fib_X h hX h1.1 (Or.inl h1.2))
  have γi : InjOn γ (Icc 0 1) := fun s hs t ht hh => hi hs ht (by rw [← (hγ s hs).2, ← (hγ t ht).2, hh])
  have γb : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht => h.inb hX (hγ t (Ioo_subset_Icc_self ht)).1 (by rw [(hγ t (Ioo_subset_Icc_self ht)).2]; exact hm t ht)
  have γ0 : γ 0 ∈ sphere (0 : ℂ) 1 := h.ins hX (hγ 0 z0).1 (by rw [(hγ 0 z0).2]; exact h0)
  have γ1 : γ 1 ∈ sphere (0 : ℂ) 1 := h.ins hX (hγ 1 z1).1 (by rw [(hγ 1 z1).2]; exact h1.1)
  obtain ⟨α, -, hα⟩ := ex_onto 0 γ0
  obtain ⟨β, hβ, hβ'⟩ := ex_onto α γ1
  have hαβ : α < β := lt_of_le_of_ne hβ.1 fun hh => zero_ne_one (γi z0 z1 (by rw [← hα, ← hβ', hh]))
  obtain ⟨Φ₁, Φ₂, P1, P2, hU, hd⟩ := chord cγ γi γb hα.symm hβ'.symm hαβ hβ.2
  obtain ⟨ε, ε0, i1, i2⟩ := hT.2 α (by rw [hα]; exact (hγ 0 z0).2)
  have b1 : Φ₁ '' ball 0 1 ⊆ ball 0 1 := fun z hz => (hU ▸ Or.inl hz : z ∈ ball (0 : ℂ) 1 \ γ '' Icc 0 1).1
  have b2 : Φ₂ '' ball 0 1 ⊆ ball 0 1 := fun z hz => (hU ▸ Or.inr hz : z ∈ ball (0 : ℂ) 1 \ γ '' Icc 0 1).1
  have As : ∀ a b, ex '' Icc a b ⊆ sphere 0 1 := fun a b => by rintro _ ⟨t, -, rfl⟩; exact ex_sphere t
  have cl : ∀ a b, IsClosed (ex '' Icc a b) := fun a b => (isCompact_Icc.image ex_cont).isClosed
  have D1 := side h hX hi h0 h1 hm hW hT.1 cγ hγ (As α β) ⟨α, ⟨le_rfl, hαβ.le⟩, hα⟩ (N := (ex '' Icc (α + ε) β)ᶜ) ((cl _ _).isOpen_compl.mem_nhds (by
      rintro ⟨t, ht, hh⟩
      rw [← hα] at hh
      have := ex_eq hh (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2, hβ.2]⟩); linarith [ht.1])) (i1.mono (by
      rintro _ ⟨⟨t, ht, rfl⟩, hn⟩
      exact ⟨t, ⟨ht.1, not_le.1 fun hh => hn ⟨t, ⟨hh, ht.2⟩, rfl⟩⟩, rfl⟩)) P1 b1
  have D2 := side h hX hi h0 h1 hm hW hT.1 cγ hγ (As β (α + 2 * Real.pi)) ⟨α + 2 * Real.pi, ⟨hβ.2.le, le_rfl⟩, by rw [ex_2pi, hα]⟩ (N := (ex '' Icc β (α + 2 * Real.pi - ε))ᶜ) ((cl _ _).isOpen_compl.mem_nhds (by
      rintro ⟨t, ht, hh⟩
      rw [← hα] at hh
      have := ex_eq hh (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩); linarith [ht.1])) (i2.mono (by
      rintro _ ⟨⟨t, ht, rfl⟩, hn⟩
      refine ⟨t - 2 * Real.pi, ⟨?_, by linarith [ht.2]⟩, by rw [← ex_2pi]; congr 1; ring⟩
      have := not_le.1 fun hh => hn ⟨t, ⟨ht.1, hh⟩, rfl⟩
      linarith)) P2 b2
  refine ⟨_, _, _, _, D1, D2, h.open' hX hF (Φ₁.isOpenMap _ isOpen_ball) b1, h.open' hX hF (Φ₂.isOpenMap _ isOpen_ball) b2, ?_, ?_⟩
  · rw [← image_union, hU]
    ext x; constructor
    · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
      refine ⟨h.bF hz, ?_⟩
      rintro ⟨t, ht, hh⟩
      refine hn ⟨t, ht, ?_⟩
      have hh : f (γ t) = f z := (hγ t ht).2.trans hh
      exact h.i (h.inb hX (hγ t ht).1 (by rw [hh]; exact h.bF hz)) hz hh
    · rintro ⟨hx, hn⟩
      rw [← h.im] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨z, ⟨hz, fun ⟨t, ht, hh⟩ => hn ⟨t, ht, by rw [← (hγ t ht).2, hh]⟩⟩, rfl⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hh⟩
    exact Set.disjoint_left.1 hd hz (h.i (b2 hw) (b1 hz) hh ▸ hw)
end MilnorFibres.FaceSteps
end
#print axioms MilnorFibres.FaceSteps.slit
#print axioms MilnorFibres.FaceSteps.cut
