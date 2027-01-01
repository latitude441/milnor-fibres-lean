/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.SigSub

@[expose] public section

/-!
# Continuation of a real frame of solutions along a path

HAND PROOF. `Cn` says that `G` is a family of solutions along the path `γ` that spans the given real form at each point and is locally constant as a family of germs. (1) `Cn.ext`: let `U` be a convex open set without a mirror point that holds `γ(b)`. Each germ of the family at `γ(b)`
extends to a solution on `U`, and these extensions span the real solutions on `U` by the identity theorem. So the family continues along the part of the path in `U`. (2) `ball_nice`: a regular point has a ball of this kind. (3) `Cn.exists`: the set of the times up to
which a continuation with the given start exists is open and closed in `[0, T]`, by (1) and (2) and the continuity of `γ`. It holds `0`, so it holds `T`.

FIDELITY. This is a support file; it states no printed result.
-/

namespace PLZ1S

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open HREALM (IsRealFormm sol_eqOn)

open BOUNDM (Goodm)

open FOLDU

open SETCMP

open Z3Flat (Nice RLim RlOn Sig IsRl good_nice rl_ex sector_nice sig_iff)

open scoped InnerProductSpace

section Cont

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- `G` is a family of members of the real form along the path `γ` that spans it, continued along the path -/
def Cn (cs : CoxeterSystem M W) (R : Reg cs → Set ((B → ℂ) → ℂ)) (γ : ℝ → B → ℂ) (G : ℝ → B → (B → ℂ) → ℂ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, (∀ e : Reg cs, vc cs e.1 = γ t → (∀ j, G t j ∈ R e) ∧ ∀ f ∈ R e, ∃ d : B → ℝ, f =ᶠ[𝓝 (γ t)] fun z => ∑ j, (d j : ℂ) * G t j z) ∧
    ∀ᶠ t' in 𝓝 t, t' ∈ J → ∀ j, G t' j =ᶠ[𝓝 (γ t')] G t j

theorem Cn.mono {γ : ℝ → B → ℂ} {G : ℝ → B → (B → ℂ) → ℂ} {J J' : Set ℝ} (h : Cn cs R γ G J) (hJ : J' ⊆ J) : Cn cs R γ G J' := fun t ht =>
  ⟨(h t (hJ ht)).1, (h t (hJ ht)).2.mono fun _ h' h'' => h' (hJ h'')⟩

/-- the continuation over one more convex set -/
theorem Cn.ext (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {γ : ℝ → B → ℂ} {G : ℝ → B → (B → ℂ) → ℂ} {b : ℝ} (h0 : 0 ≤ b) (h : Cn cs R γ G (Icc 0 b)) {J : Set ℝ} (hJ : J ⊆ Ici 0) (hJb : b ∈ J)
    (hγ : ContinuousOn γ J) {U : Set (B → ℂ)} (hU : Nice cs U) (hγU : ∀ t ∈ J, b ≤ t → γ t ∈ U) :
    ∃ F : B → (B → ℂ) → ℂ, (∀ j, RlOn cs χ m R U (F j)) ∧ Cn cs R γ (fun t => if t ≤ b then G t else F) J ∧
      ∀ f, RlOn cs χ m R U f → ∃ d : B → ℝ, EqOn f (fun z => ∑ j, (d j : ℂ) * F j z) U := by
  have hbU : γ b ∈ U := hγU b hJb le_rfl
  obtain ⟨e, he⟩ := reg_iff'.2 (hU.2.2 _ hbU)
  obtain ⟨⟨hG, hsp⟩, hev⟩ := (h b ⟨h0, le_rfl⟩)|>.imp_left fun h => h e he
  have hF := fun j => rl_ex hM hR hU (e := e) (by rw [he]; exact hbU) (hG j)
  choose F hF hFG using hF
  rw [he] at hFG
  have hall : ∀ f, RlOn cs χ m R U f → ∃ d : B → ℝ, EqOn f (fun z => ∑ j, (d j : ℂ) * F j z) U := fun f hf => by
    obtain ⟨d, hd⟩ := hsp f (hf.2 e (by rw [he]; exact hbU))
    have h1 : f =ᶠ[𝓝 (γ b)] fun z => ∑ j, (d j : ℂ) * F j z := by
      filter_upwards [hd, eventually_all.2 hFG] with z h1 h2
      rw [h1]; exact Finset.sum_congr rfl fun j _ => by rw [h2 j]
    obtain ⟨V, hV, hVo, hVb⟩ := eventually_nhds_iff.1 h1
    exact ⟨d, sol_eqOn cs χ m hU.2.1 hf.1 (fun z hz => sol_comb' (q := fun z j => F j z) (fun j => (hF j).1 z hz) fun j => (d j : ℂ)) hVo hbU hVb (fun z hz _ => hV z hz) hU.1⟩
  refine ⟨F, hF, fun t ht => ?_, hall⟩
  rcases lt_trichotomy t b with h1 | h1 | h1
  · obtain ⟨h2, h3⟩ := h t ⟨hJ ht, h1.le⟩
    constructor
    · intro e' he'; simp only [if_pos h1.le]; exact h2 e' he'
    · filter_upwards [h3, Iio_mem_nhds h1] with r h4 h5 h6 j
      simp only [if_pos h1.le, if_pos (le_of_lt (mem_Iio.1 h5))]
      exact h4 ⟨hJ h6, (mem_Iio.1 h5).le⟩ j
  · subst h1
    constructor
    · intro e' he'; simp only [if_pos le_rfl]; exact (h t ⟨h0, le_rfl⟩).1 e' he'
    · have h4 : ∀ᶠ r in 𝓝[J] t, ∀ j, F j =ᶠ[𝓝 (γ r)] G t j := (hγ t ht).eventually (eventually_all.2 fun j => (hFG j).eventually_nhds)
      filter_upwards [hev, eventually_nhdsWithin_iff.1 h4] with r h5 h6 h7 j
      simp only [if_pos le_rfl]
      by_cases h8 : r ≤ t
      · simp only [if_pos h8]; exact h5 ⟨hJ h7, h8⟩ j
      · simp only [if_neg h8]; exact h6 h7 j
  · constructor
    · intro e' he'
      simp only [if_neg (not_le.2 h1)]
      have h2 : vc cs e'.1 ∈ U := by rw [he']; exact hγU t ht h1.le
      refine ⟨fun j => (hF j).2 e' h2, fun f hf => ?_⟩
      obtain ⟨f', hf', hff⟩ := rl_ex hM hR hU h2 hf
      obtain ⟨d, hd⟩ := hall f' hf'
      refine ⟨d, ?_⟩
      rw [he'] at hff h2
      filter_upwards [hff, hU.1.mem_nhds h2] with z h3 h4
      rw [← h3]; exact hd h4
    · filter_upwards [Ioi_mem_nhds h1] with r h2 _ j
      simp only [if_neg (not_le.2 h1), if_neg (not_le.2 (mem_Ioi.1 h2))]
      exact EventuallyEq.rfl

theorem ball_nice {z : B → ℂ} (hz : ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0) : ∃ r > 0, Nice cs (Metric.ball z r) := by
  obtain ⟨r, hr, h⟩ := Z3Flat.small_ex cs z
  refine ⟨r, hr, Metric.isOpen_ball, convex_ball _ _, Z3Flat.nm_iff.2 fun x hx b hb => h x hx b hb ?_⟩
  obtain ⟨e, he⟩ := reg_iff'.2 hz
  rw [← he]; exact pr_ne cs hb e.2

/-- the continuation along a compact part of the path -/
theorem Cn.exists (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {γ : ℝ → B → ℂ} {T : ℝ} (hT : 0 ≤ T) (hγ : ContinuousOn γ (Icc 0 T))
    (hr : ∀ t ∈ Icc 0 T, ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 (γ t) ≠ 0) {f : B → (B → ℂ) → ℂ}
    (hf : ∀ e : Reg cs, vc cs e.1 = γ 0 → (∀ j, f j ∈ R e) ∧ ∀ g ∈ R e, ∃ d : B → ℝ, g =ᶠ[𝓝 (γ 0)] fun z => ∑ j, (d j : ℂ) * f j z) :
    ∃ G, Cn cs R γ G (Icc 0 T) ∧ G 0 = f := by
  refine RAY.const_along isPreconnected_Icc (p := fun b => ∃ G, Cn cs R γ G (Icc 0 b) ∧ G 0 = f) (fun t ht => ?_) (t₁ := 0) ⟨le_rfl, hT⟩ ?_ T ⟨hT, le_rfl⟩
  · obtain ⟨r, hr0, hN⟩ := ball_nice (hr t ht)
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 (hγ t ht) r hr0
    have key : ∀ s ∈ Icc 0 T, ∀ s' ∈ Icc 0 T, dist s t < δ → dist s' t < δ → (∃ G, Cn cs R γ G (Icc 0 s) ∧ G 0 = f) → ∃ G, Cn cs R γ G (Icc 0 s') ∧ G 0 = f := by
      rintro s hs s' hs' d d' ⟨G, h2, h3⟩
      rcases le_total s' s with h4 | h4
      · exact ⟨G, h2.mono (Icc_subset_Icc_right h4), h3⟩
      · obtain ⟨F, -, h5, -⟩ := h2.ext hM hR hs.1 (J := Icc 0 s') (fun _ h => h.1) ⟨hs.1, h4⟩ (hγ.mono (Icc_subset_Icc_right hs'.2)) hN fun q hq hq' => h1 ⟨hq.1, hq.2.trans hs'.2⟩ (by
          rw [Real.dist_eq, abs_lt] at d d' ⊢; exact ⟨by linarith [d.1], by linarith [d'.2, hq.2]⟩)
        exact ⟨_, h5, by simp only [if_pos hs.1]; exact h3⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ), self_mem_nhdsWithin] with s h2 h3
    exact ⟨key t ht s h3 (by simpa using hδ) h2, key s h3 t ht h2 (by simpa using hδ)⟩
  · refine ⟨fun _ => f, fun t ht => ?_, rfl⟩
    have : t = 0 := le_antisymm ht.2 ht.1
    subst this
    exact ⟨hf, Eventually.of_forall fun s hs j => EventuallyEq.rfl⟩

end Cont

end PLZ1S
