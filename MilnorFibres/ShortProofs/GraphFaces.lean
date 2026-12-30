/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.FaceBase
import MilnorFibres.ShortProofs.DiscArcs
import MilnorFibres.ShortProofs.GraphQuotient

/-!
# Section 7.2: the faces of a connected finite graph in the sphere

PRINTED TEXT (Section 7.2): "Each face $F$ is an open disc, and there is a continuous map from the closed disc to $\overline F$ that is a homeomorphism from the interior to $F$ and maps the boundary circle to a closed walk $\partial F$ in $\mathcal X$."

HAND PROOF. Let `X` be a connected finite graph in the sphere `ℙ(V)`, `dim V = 2`, with at least one edge. A face is good if it has a presentation `f` as a disc in the sense of `FaceSteps.Dsc`.
1. (`first`) The graph of one edge that is not a loop has one face, the complement of an arc, and it is good (`FaceSteps.base`). For a loop take this for the first half of the edge, and cut the face by the second half (`FaceSteps.cut`).
2. (`step`) Let all faces of the connected subgraph `Y` be good, and let `e` be a further edge with an end in `Y`. The inner part of `e` is in one face `F_0` of `Y`; the other faces do not change. If the other end is not in `Y`, then `F_0` without `e` is one face, and it is good by `FaceSteps.slit`. If both ends are in `Y`, first slit `F_0` along the first half of `e`, and then cut along the second half.
3. (`good_all`) Take a largest set `S` of edges, not empty, such that all faces of the union of its edges are good. If an edge that is not in `S` had an end in this union, then `S` would not be largest, by step 2. So the union of the edges in `S` and the rest of the graph are closed and disjoint, and as `X` is connected, the union is `X`.
4. (`disc_face`) Let `f` present the face `F`. On an interval of angles without a vertex the path `s ↦ f(e^(is))` runs in one edge. In the parameter of this edge it is a continuous locally injective function on an interval, so it is strictly monotone. So the circle has a point over a vertex, and between two consecutive such points the path runs once through one edge. This is the closed walk.
5. (`point_face`) A graph without edges that is connected is one point `[p]`. The map `z ↦ [z p + (1 - |z|²) q]` presents its complement; it takes the circle to the point.

FIDELITY STATEMENT. `PFace X` is the set of the components of the complement of `X`. `DiscFace F a b` is the printed property of a face: a map `f` on the closed unit disc of `ℂ`, continuous, with image the closure of `F`, a homeomorphism from the open disc onto `F`, and the circle is cut into finitely many arcs, each of which runs once through one edge `b j` (in one of the two directions; `φ` is a continuous bijection of intervals), or, for a graph that is one point, stays at a vertex. This is a closed walk.
`schoenflies_faces`: for each complex plane `V`, each face of each connected finite graph in the sphere `ℙ(V)` has this property. Loops and multiple edges are allowed, and the edges are only continuous. The paper cites Mohar and Thomassen, Graphs on Surfaces, 2001, Chapter 2, for it. No cited hypothesis: the theorem of Schoenflies is proved in `Library.ThirdParty.Schoenflies`.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.PlaneGraph
open Topology Set Metric Filter
open scoped LinearAlgebra.Projectivization
open MilnorFibres.DiscCuts MilnorFibres.FaceSteps

/-- the faces of a set: the components of its complement -/
def PFace {T : Type} [TopologicalSpace T] (X : Set T) : Set (Set T) := {C | ∃ l ∈ Xᶜ, C = connectedComponentIn Xᶜ l}

/-- the face `F` of the graph with the vertices `a` and the edges `b` is an open disc, and its boundary is a closed walk -/
def DiscFace {T : Type} [TopologicalSpace T] (F : Set T) {v e : ℕ} (a : Fin v → T) (b : Fin e → ℝ → T) : Prop :=
  ∃ f : ℂ → T, ContinuousOn f (closedBall 0 1) ∧ f '' closedBall 0 1 = closure F ∧ f '' ball 0 1 = F ∧ IsEmbedding (fun z : ball (0 : ℂ) 1 => f z.1) ∧
    ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 2 * Real.pi ∧ ∀ k < n, t k < t (k + 1) ∧
      ((∃ (j : Fin e) (φ : ℝ → ℝ), ContinuousOn φ (Icc (t k) (t (k + 1))) ∧ BijOn φ (Icc (t k) (t (k + 1))) (Icc (-1) 1) ∧
          ∀ s ∈ Icc (t k) (t (k + 1)), f (Complex.exp ((s : ℂ) * Complex.I)) = b j (φ s)) ∨
        ∃ i : Fin v, ∀ s ∈ Icc (t k) (t (k + 1)), f (Complex.exp ((s : ℂ) * Complex.I)) = a i)

section General
variable {T : Type} [TopologicalSpace T] [T2Space T] {X W F : Set T}

/-! ### 1. locally injective functions on an interval -/
theorem no_max {φ : ℝ → ℝ} {c η : ℝ} (h0 : 0 < η) (hc : ContinuousOn φ (Icc (c - η) (c + η))) (hi : InjOn φ (Icc (c - η) (c + η))) (hm : ∀ x ∈ Icc (c - η) (c + η), φ x ≤ φ c) : False := by
  have m0 : c ∈ Icc (c - η) (c + η) := ⟨by linarith, by linarith⟩
  have m1 : c - η ∈ Icc (c - η) (c + η) := ⟨le_rfl, by linarith⟩
  have m2 : c + η ∈ Icc (c - η) (c + η) := ⟨by linarith, le_rfl⟩
  have h1 : φ (c - η) < φ c := lt_of_le_of_ne (hm _ m1) fun h => by have := hi m1 m0 h; linarith
  have h2 : φ (c + η) < φ c := lt_of_le_of_ne (hm _ m2) fun h => by have := hi m2 m0 h; linarith
  obtain ⟨s, hs, e1⟩ := intermediate_value_Icc (by linarith : c - η ≤ c) (hc.mono (Icc_subset_Icc le_rfl (by linarith))) ⟨le_max_left (φ (c - η)) (φ (c + η)), (max_lt h1 h2).le⟩
  obtain ⟨s', hs', e2⟩ := intermediate_value_Icc' (by linarith : c ≤ c + η) (hc.mono (Icc_subset_Icc (by linarith) le_rfl)) ⟨le_max_right (φ (c - η)) (φ (c + η)), (max_lt h1 h2).le⟩
  have h3 := hi ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith [hs'.1], hs'.2⟩ (e1.trans e2.symm)
  have h4 : s = c := le_antisymm hs.2 (by rw [h3]; exact hs'.1)
  rw [h4] at e1
  exact (max_lt h1 h2).ne' e1

theorem loc_inj {φ : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected) (hc : ContinuousOn φ J) (hl : ∀ s ∈ J, ∃ δ > 0, InjOn φ (J ∩ ball s δ)) : InjOn φ J := by
  have key : ∀ x ∈ J, ∀ y ∈ J, x < y → φ x = φ y → False := fun x hx y hy hxy e => by
    have sub : Icc x y ⊆ J := hJ.out hx hy
    obtain ⟨c, hcm, hext⟩ := exists_isLocalExtr_Ioo hxy (hc.mono sub) e
    obtain ⟨δ, δ0, hδ⟩ := hl c (sub (Ioo_subset_Icc_self hcm))
    have fin : ∀ ψ : ℝ → ℝ, ContinuousOn ψ J → InjOn ψ (J ∩ ball c δ) → IsLocalMax ψ c → False := fun ψ h1 h2 h3 => by
      obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff.1 h3
      let η := min (min (δ / 2) (ρ / 2)) (min (c - x) (y - c))
      have η0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hcm.1]) (by linarith [hcm.2]))
      have a1 : η ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have a2 : η ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have a3 : η ≤ c - x := (min_le_right _ _).trans (min_le_left _ _)
      have a4 : η ≤ y - c := (min_le_right _ _).trans (min_le_right _ _)
      have s1 : Icc (c - η) (c + η) ⊆ J ∩ ball c δ := fun u hu => ⟨sub ⟨by linarith [hu.1], by linarith [hu.2]⟩, by rw [mem_ball, Real.dist_eq]; exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
      exact no_max η0 (h1.mono fun u hu => (s1 hu).1) (h2.mono s1) fun u hu => hρ (by rw [Real.dist_eq]; exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    rcases hext with h | h
    · exact fin (fun s => -φ s) hc.neg (fun u hu w hw h' => hδ hu hw (neg_injective h')) h.neg
    · exact fin φ hc hδ h
  intro x hx y hy e
  rcases lt_trichotomy x y with h | h | h
  · exact (key x hx y hy h e).elim
  · exact h
  · exact (key y hy x hx h e.symm).elim

/-! ### 2. the closed disc and the closure of the face -/
theorem disc_emb {f : ℂ → T} (c : ContinuousOn f (closedBall 0 1)) (i : InjOn f (ball 0 1)) (im : f '' ball 0 1 = F) (s : ∀ z ∈ sphere (0 : ℂ) 1, f z ∈ X) (hX : Disjoint F X) (hF : IsOpen F) :
    f '' closedBall 0 1 = closure F ∧ IsEmbedding fun z : ball (0 : ℂ) 1 => f z.1 := by
  constructor
  · refine Subset.antisymm ?_ (closure_minimal (im ▸ image_mono ball_subset_closedBall) ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn c).isClosed)
    have := ContinuousOn.image_closure (s := ball (0 : ℂ) 1) (f := f) (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact c)
    rwa [closure_ball (0 : ℂ) one_ne_zero, im] at this
  · refine (IsOpenEmbedding.of_continuous_injective_isOpenMap (continuousOn_iff_continuous_restrict.1 (c.mono ball_subset_closedBall)) (fun z w h => Subtype.ext (i z.2 w.2 h)) fun U hU => ?_).isEmbedding
    have oV : IsOpen (Subtype.val '' U : Set ℂ) := isOpen_ball.isOpenMap_subtype_val U hU
    show IsOpen ((fun z : ball (0 : ℂ) 1 => f z.1) '' U)
    have h1 : (fun z : ball (0 : ℂ) 1 => f z.1) '' U = F \ f '' (closedBall 0 1 \ (Subtype.val '' U)) := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩
        have hx : f u.1 ∈ F := im ▸ ⟨u.1, u.2, rfl⟩
        refine ⟨hx, ?_⟩
        rintro ⟨w, ⟨hw, hwU⟩, e⟩
        rcases cb hw with h | h
        · exact hwU ⟨u, hu, i u.2 h e.symm⟩
        · have e' : f w = f u.1 := e
          exact Set.disjoint_left.1 hX hx (e' ▸ s w h)
      · rintro ⟨hx, hn⟩
        rw [← im] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        by_contra h'
        refine hn ⟨u, ⟨ball_subset_closedBall hu, ?_⟩, rfl⟩
        rintro ⟨w, hw, rfl⟩; exact h' ⟨w, hw, rfl⟩
    rw [h1]
    exact hF.sdiff (((isCompact_closedBall (0 : ℂ) 1).diff oV).image_of_continuousOn (c.mono diff_subset)).isClosed

/-! ### 3. the closed walk -/
section Walk
variable {v e : ℕ} {a : Fin v → T} {b : Fin e → ℝ → T} {f : ℂ → T}

theorem ang_inj (hg : DISCTOP.Gr X a b) (h : Dsc X (range a) F f) {J : Set ℝ} (hJ : J.OrdConnected) (hne : J.Nonempty) (hv : ∀ s ∈ J, f (ex s) ∉ range a) : InjOn (fun s => f (ex s)) J := by
  have cf : Continuous fun s => f (ex s) := h.c.comp_continuous ex_cont fun s => sphere_subset_closedBall (ex_sphere s)
  obtain ⟨j, φ, cφ, hφ⟩ := hg.edge hJ.isPreconnected hne cf.continuousOn fun s hs => ⟨h.s _ (ex_sphere s), hv s hs⟩
  have : InjOn φ J := loc_inj hJ cφ fun s hs => by
    obtain ⟨N, hN, hi⟩ := h.li _ (ex_sphere s) (hv s hs)
    obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 (ex_cont.continuousAt hN)
    have pp := Real.pi_pos
    refine ⟨min δ Real.pi, lt_min δ0 pp, fun x hx y hy e' => ?_⟩
    have m1 := ball_subset_ball (min_le_left δ Real.pi) hx.2
    have m2 := ball_subset_ball (min_le_left δ Real.pi) hy.2
    have m3 := ball_subset_ball (min_le_right δ Real.pi) hx.2
    have m4 := ball_subset_ball (min_le_right δ Real.pi) hy.2
    rw [mem_ball, Real.dist_eq, abs_lt] at m3 m4
    refine ex_eq (hi ⟨ex_sphere x, hδ m1⟩ ⟨ex_sphere y, hδ m2⟩ ?_) (abs_lt.2 ⟨by linarith [m3.1, m4.2], by linarith [m3.2, m4.1]⟩)
    rw [← (hφ x hx.1).2, ← (hφ y hy.1).2, e']
  exact fun x hx y hy e' => this hx hy ((hg.2.2.1 j _ (hφ x hx).1 j _ (hφ y hy).1 (by rw [(hφ x hx).2, (hφ y hy).2]; exact e')).2)

/-- **a presentation of a face gives the closed walk** -/
theorem disc_face (hg : IsGr X a b) (h : Dsc X (range a) F f) (hX : Disjoint F X) (hF : IsOpen F) : DiscFace F a b := by
  have hg' : DISCTOP.Gr X a b := hg
  have pp := Real.two_pi_pos
  obtain ⟨θ, hθ⟩ : ∃ θ, f (ex θ) ∈ range a := by
    by_contra hn; push Not at hn
    have := ang_inj hg' h (J := Icc 0 (2 * Real.pi)) ordConnected_Icc ⟨0, le_rfl, pp.le⟩ (fun s _ => hn s) ⟨le_rfl, pp.le⟩ ⟨pp.le, le_rfl⟩ (by
      show f (ex 0) = f (ex (2 * Real.pi)); rw [← ex_2pi 0, zero_add])
    linarith
  let Ψ : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (ex θ) (ex_ne θ)
  have hΨ : ∀ z, Ψ z = ex θ * z := fun z => rfl
  have nΨ : ∀ z, ‖Ψ z‖ = ‖z‖ := fun z => by rw [hΨ, norm_mul, ex_norm, one_mul]
  have p1 : Ψ '' ball 0 1 = ball 0 1 := by
    ext w; obtain ⟨z, rfl⟩ := Ψ.surjective w
    rw [Ψ.injective.mem_set_image, mem_ball_zero_iff, mem_ball_zero_iff, nΨ]
  have p2 : Ψ '' sphere 0 1 = sphere 0 1 := by
    ext w; obtain ⟨z, rfl⟩ := Ψ.surjective w
    rw [Ψ.injective.mem_set_image, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, nΨ]
  have h' := h.homeo Ψ p1 p2
  set g : ℂ → T := fun z => f (Ψ z) with hgdef
  obtain ⟨E1, E2⟩ := disc_emb h'.c h'.i h'.im h'.s hX hF
  refine ⟨g, h'.c, E1, h'.im, E2, ?_⟩
  have cγ : Continuous fun s => g (ex s) := h'.c.comp_continuous ex_cont fun s => sphere_subset_closedBall (ex_sphere s)
  have g0 : g (ex 0) ∈ range a := by
    show f (ex θ * ex 0) ∈ _; rw [← ex_add, add_zero]; exact hθ
  have g1 : g (ex (2 * Real.pi)) ∈ range a := by have := ex_2pi 0; rw [zero_add] at this; rw [this]; exact g0
  let Z : Set ℝ := {s | s ∈ Icc 0 (2 * Real.pi) ∧ g (ex s) ∈ range a}
  have fZ : Z.Finite := by
    have f1 : {s | s ∈ Ico 0 (2 * Real.pi) ∧ g (ex s) ∈ range a}.Finite := Set.Finite.of_finite_image (f := ex) (h'.fin.subset (by rintro _ ⟨s, hs, rfl⟩; exact ⟨ex_sphere s, hs.2⟩))
      fun s hs s' hs' e' => ex_eq e' (abs_lt.2 ⟨by linarith [hs.1.1, hs'.1.2], by linarith [hs.1.2, hs'.1.1]⟩)
    refine (f1.union (Set.finite_singleton (2 * Real.pi))).subset fun s hs => ?_
    rcases hs.1.2.eq_or_lt with h3 | h3
    · exact Or.inr h3
    · exact Or.inl ⟨⟨hs.1.1, h3⟩, hs.2⟩
  obtain ⟨n, t, t0, tn, ht⟩ := DISCTOP.steps Z fZ pp ⟨⟨le_rfl, pp.le⟩, g0⟩ ⟨⟨pp.le, le_rfl⟩, g1⟩ fun s hs => hs.1
  refine ⟨n, t, t0, tn, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ht k hk
  refine ⟨h1, Or.inl ?_⟩
  have nv : ∀ s ∈ Ioo (t k) (t (k + 1)), g (ex s) ∉ range a := fun s hs h5 => h4 s hs ⟨⟨h2.1.1.trans hs.1.le, hs.2.le.trans h3.1.2⟩, h5⟩
  exact hg'.arc h1 cγ.continuousOn (ang_inj hg' h' ordConnected_Ioo (nonempty_Ioo.2 h1) nv) h2.2 h3.2 fun s hs => ⟨h'.s _ (ex_sphere s), nv s hs⟩
end Walk

/-! ### 4. one more edge -/
/-- the path `e` on `[0,1]` is an edge with its ends in `W` -/
structure Ed (W : Set T) (e : ℝ → T) : Prop where
  c : ContinuousOn e (Icc 0 1)
  i0 : InjOn e (Ico 0 1)
  i1 : InjOn e (Ioc 0 1)
  h0 : e 0 ∈ W
  h1 : e 1 ∈ W
  hm : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∉ W

def fst (e : ℝ → T) (t : ℝ) : T := e (t / 2)
def snd (e : ℝ → T) (t : ℝ) : T := e ((1 + t) / 2)

variable {e : ℝ → T}
theorem Ed.inj (h : Ed W e) (hne : e 0 ≠ e 1) : InjOn e (Icc 0 1) := fun s hs t ht hh => by
  rcases hs.1.eq_or_lt with h1 | h1
  · rcases ht.2.eq_or_lt with h2 | h2
    · exact absurd (by rw [h1, hh, h2]) hne
    · exact h.i0 ⟨hs.1, by rw [← h1]; exact one_pos⟩ ⟨ht.1, h2⟩ hh
  · rcases ht.1.eq_or_lt with h2 | h2
    · rcases hs.2.eq_or_lt with h3 | h3
      · exact absurd (by rw [h2, ← hh, h3]) hne
      · exact h.i0 ⟨hs.1, h3⟩ ⟨ht.1, by rw [← h2]; exact one_pos⟩ hh
    · exact h.i1 ⟨h1, hs.2⟩ ⟨h2, ht.2⟩ hh
theorem fst0 : fst e 0 = e 0 := by unfold fst; rw [zero_div]
theorem fst1 : fst e 1 = e (1 / 2) := rfl
theorem snd0 : snd e 0 = e (1 / 2) := by unfold snd; rw [add_zero]
theorem snd1 : snd e 1 = e 1 := by unfold snd; norm_num
theorem Ed.fc (h : Ed W e) : ContinuousOn (fst e) (Icc 0 1) := h.c.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
theorem Ed.sc (h : Ed W e) : ContinuousOn (snd e) (Icc 0 1) := h.c.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
theorem Ed.fi (h : Ed W e) : InjOn (fst e) (Icc 0 1) := fun s hs t ht hh => by
  have := h.i0 ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ hh; linarith
theorem Ed.si (h : Ed W e) : InjOn (snd e) (Icc 0 1) := fun s hs t ht hh => by
  have := h.i1 ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ hh; linarith
theorem halves_un : fst e '' Icc 0 1 ∪ snd e '' Icc 0 1 = e '' Icc 0 1 := by
  refine Subset.antisymm (union_subset ?_ ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩; exact ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩; exact ⟨(1 + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    rcases le_total t (1 / 2) with h | h
    · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, by unfold fst; congr 1; ring⟩
    · exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, by unfold snd; congr 1; ring⟩
/-- an inner point of the second half is not in the first half -/
theorem Ed.dis (h : Ed W e) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : snd e t ∉ fst e '' Icc 0 1 := by
  rintro ⟨s, hs, hh⟩
  have := h.i0 (show s / 2 ∈ Ico (0 : ℝ) 1 from ⟨by linarith [hs.1], by linarith [hs.2]⟩) (show (1 + t) / 2 ∈ Ico (0 : ℝ) 1 from ⟨by linarith [ht.1], by linarith [ht.2]⟩) hh
  linarith [hs.2, ht.1]

theorem comp_eq {Y U : Set T} (hU : IsPreconnected U) (oU : IsOpen U) (oR : IsOpen (Yᶜ \ U)) (hs : U ⊆ Yᶜ) {l : T} (hl : l ∈ U) : connectedComponentIn Yᶜ l = U := by
  refine Subset.antisymm ?_ (hU.subset_connectedComponentIn hl hs)
  refine IsPreconnected.subset_left_of_subset_union oU oR disjoint_sdiff_right (fun x hx => ?_) ⟨l, mem_connectedComponentIn (hs hl), hl⟩ isPreconnected_connectedComponentIn
  by_cases h : x ∈ U
  · exact Or.inl h
  · exact Or.inr ⟨connectedComponentIn_subset _ _ hx, h⟩

theorem Dsc.conn {f : ℂ → T} (h : Dsc X W F f) : IsPreconnected F := by
  rw [← h.im]; exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ (h.c.mono ball_subset_closedBall)
theorem Dsc.mono {f : ℂ → T} (h : Dsc X W F f) {Y : Set T} (hY : X ⊆ Y) : Dsc Y W F f := ⟨h.c, h.i, h.im, fun z hz => hY (h.s z hz), h.fin, h.li⟩

/-- all faces have a presentation as a disc -/
def Good (X W : Set T) : Prop := ∀ F ∈ PFace X, ∃ f, Dsc X W F f

/-- the cut along the second half -/
theorem closeup {f : ℂ → T} (hE : Ed W e) (h : Dsc X (W ∪ {e (1 / 2)}) F f) (hX : Disjoint F X) (hF : IsOpen F) (hR : IsOpen (Xᶜ \ F)) (hT : Tip f (e (1 / 2))) (h0 : e (1 / 2) ∈ X) (h1 : e 1 ∈ X) (hm : ∀ t ∈ Ioo (0 : ℝ) 1, snd e t ∈ F)
    {l : T} (hl : l ∈ F \ snd e '' Icc 0 1) : ∃ g, Dsc (X ∪ snd e '' Icc 0 1) W (connectedComponentIn (X ∪ snd e '' Icc 0 1)ᶜ l) g := by
  obtain ⟨F₁, F₂, g₁, g₂, D1, D2, o1, o2, U, dj⟩ := cut (e := snd e) (by rw [snd0]; exact h) hX hF hE.sc hE.si (by rw [snd0]; exact h0) (by rw [snd1]; exact ⟨h1, hE.h1⟩) hm (fun t ht => hE.hm _ ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by rw [snd0]; exact hT)
  have key : ∀ (A B : Set T) (g : ℂ → T), Dsc (X ∪ snd e '' Icc 0 1) W A g → IsOpen A → IsOpen B → A ∪ B = F \ snd e '' Icc 0 1 → Disjoint A B → l ∈ A → ∃ g, Dsc (X ∪ snd e '' Icc 0 1) W (connectedComponentIn (X ∪ snd e '' Icc 0 1)ᶜ l) g := fun A B g hD oA oB hU hd hA => by
    refine ⟨g, ?_⟩
    have hsub : ∀ x ∈ A ∪ B, x ∈ (X ∪ snd e '' Icc 0 1)ᶜ := fun x hx => by
      rw [hU] at hx; rintro (h' | h')
      · exact Set.disjoint_left.1 hX hx.1 h'
      · exact hx.2 h'
    rw [comp_eq (Dsc.conn hD) oA ?_ (fun x hx => hsub x (Or.inl hx)) hA]
    · exact hD
    · convert hR.union oB using 1
      ext x; constructor
      · rintro ⟨h3, h4⟩
        by_cases hx : x ∈ F
        · have : x ∈ A ∪ B := by rw [hU]; exact ⟨hx, fun h' => h3 (Or.inr h')⟩
          exact Or.inr (this.resolve_left h4)
        · exact Or.inl ⟨fun h' => h3 (Or.inl h'), hx⟩
      · rintro (⟨h3, h4⟩ | h3)
        · refine ⟨?_, fun h' => h4 (show x ∈ F \ snd e '' Icc 0 1 by rw [← hU]; exact Or.inl h').1⟩
          rintro (h' | ⟨t, ht, rfl⟩)
          · exact h3 h'
          · rcases ht.1.eq_or_lt with h5 | h5
            · rw [← h5, snd0] at h3; exact h3 h0
            · rcases ht.2.eq_or_lt with h6 | h6
              · rw [h6, snd1] at h3; exact h3 h1
              · exact h4 (hm t ⟨h5, h6⟩)
        · exact ⟨hsub x (Or.inr h3), fun h' => Set.disjoint_left.1 hd h' h3⟩
  rw [← U] at hl
  rcases hl with hl | hl
  · exact key F₁ F₂ g₁ D1 o1 o2 U dj hl
  · exact key F₂ F₁ g₂ D2 o2 o1 (by rw [union_comm]; exact U) dj.symm hl

/-- **one more edge** -/
theorem step [LocallyConnectedSpace T] (hXc : IsClosed X) (hG : Good X W) (hE : Ed W e) (hd : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∉ X) (h0 : e 0 ∈ X) : Good (X ∪ e '' Icc 0 1) W := by
  have mh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set F₀ := connectedComponentIn Xᶜ (e (1 / 2)) with hF0
  have oF : IsOpen F₀ := hXc.isOpen_compl.connectedComponentIn
  have mF : F₀ ∈ PFace X := ⟨_, hd _ mh, rfl⟩
  have dF : Disjoint F₀ X := Set.disjoint_left.2 fun x hx => connectedComponentIn_subset _ _ hx
  have oR : IsOpen (Xᶜ \ F₀) := isOpen_iff_mem_nhds.2 fun y hy => by
    refine Filter.mem_of_superset (hXc.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy.1)) fun z hz => ⟨connectedComponentIn_subset _ _ hz, fun h => hy.2 ?_⟩
    rw [hF0, connectedComponentIn_eq h, ← connectedComponentIn_eq hz]; exact mem_connectedComponentIn hy.1
  have eF : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∈ F₀ := fun t ht => by
    refine (isPreconnected_Ioo.image e (hE.c.mono Ioo_subset_Icc_self)).subset_connectedComponentIn ⟨_, mh, rfl⟩ ?_ ⟨t, ht, rfl⟩
    rintro _ ⟨s, hs, rfl⟩; exact hd s hs
  obtain ⟨f, hf⟩ := hG _ mF
  have inner : ∀ l ∈ F₀ \ e '' Icc 0 1, ∃ g, Dsc (X ∪ e '' Icc 0 1) W (connectedComponentIn (X ∪ e '' Icc 0 1)ᶜ l) g := fun l hl => by
    by_cases h1 : e 1 ∈ X
    · -- both ends in `X`: slit and cut
      obtain ⟨g, D, T1⟩ := slit (e := fst e) hf dF hE.fc hE.fi (by rw [fst0]; exact ⟨h0, hE.h0⟩) (fun t ht => eF _ ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun t ht => hE.hm _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [fst1] at D T1
      have k1 : IsClosed (fst e '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hE.fc).isClosed
      have hh := closeup hE D (Set.disjoint_left.2 fun x hx h' => h'.elim (Set.disjoint_left.1 dF hx.1) hx.2) (oF.sdiff k1) (by
          convert oR using 1
          ext x; constructor
          · rintro ⟨h3, h4⟩; exact ⟨fun h' => h3 (Or.inl h'), fun h' => h4 ⟨h', fun h5 => h3 (Or.inr h5)⟩⟩
          · rintro ⟨h3, h4⟩
            refine ⟨?_, fun h' => h4 h'.1⟩
            rintro (h' | ⟨t, ht, rfl⟩)
            · exact h3 h'
            · rcases ht.1.eq_or_lt with h5 | h5
              · rw [← h5, fst0] at h3; exact h3 h0
              · exact h4 (eF _ ⟨by linarith, by linarith [ht.2]⟩)) T1 (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) (Or.inl h1)
        (fun t ht => ⟨eF _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, hE.dis ht⟩) (l := l) (by
          refine ⟨⟨hl.1, fun h' => hl.2 ?_⟩, fun h' => hl.2 ?_⟩
          · rw [← halves_un]; exact Or.inl h'
          · rw [← halves_un]; exact Or.inr h')
      rwa [union_assoc, halves_un] at hh
    · have e01 : e 0 ≠ e 1 := fun h => h1 (h ▸ h0)
      have e1F : e 1 ∈ F₀ := by
        refine (isPreconnected_Ioc.image e (hE.c.mono Ioc_subset_Icc_self)).subset_connectedComponentIn ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_ ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩
        rintro _ ⟨s, hs, rfl⟩
        rcases hs.2.eq_or_lt with h | h
        · rw [h]; exact h1
        · exact hd s ⟨hs.1, h⟩
      obtain ⟨g, D, -⟩ := slit hf dF hE.c (hE.inj e01) ⟨h0, hE.h0⟩ (fun t ht => by
        rcases ht.2.eq_or_lt with h | h
        · rw [h]; exact e1F
        · exact eF t ⟨ht.1, h⟩) hE.hm
      rw [union_eq_self_of_subset_right (singleton_subset_iff.2 hE.h1)] at D
      refine ⟨g, ?_⟩
      have hsub : F₀ \ e '' Icc 0 1 ⊆ (X ∪ e '' Icc 0 1)ᶜ := fun x hx h' => h'.elim (Set.disjoint_left.1 dF hx.1) hx.2
      rw [comp_eq (Dsc.conn D) (oF.sdiff (isCompact_Icc.image_of_continuousOn hE.c).isClosed) ?_ hsub hl]
      · exact D
      · convert oR using 1
        ext x; constructor
        · rintro ⟨h3, h4⟩; exact ⟨fun h' => h3 (Or.inl h'), fun h' => h4 ⟨h', fun h5 => h3 (Or.inr h5)⟩⟩
        · rintro ⟨h3, h4⟩
          refine ⟨?_, fun h' => h4 h'.1⟩
          rintro (h' | ⟨t, ht, rfl⟩)
          · exact h3 h'
          · rcases ht.1.eq_or_lt with h5 | h5
            · rw [← h5] at h3; exact h3 h0
            · rcases ht.2.eq_or_lt with h6 | h6
              · rw [h6] at h4; exact h4 e1F
              · exact h4 (eF _ ⟨h5, h6⟩)
  rintro F ⟨l, hl, rfl⟩
  by_cases hlF : l ∈ F₀
  · exact inner l ⟨hlF, fun h => hl (Or.inr h)⟩
  · have hlX : l ∈ Xᶜ := fun h => hl (Or.inl h)
    have hC : connectedComponentIn Xᶜ l ⊆ (X ∪ e '' Icc 0 1)ᶜ := by
      rintro x hx (h | ⟨t, ht, rfl⟩)
      · exact connectedComponentIn_subset _ _ hx h
      · have hxX := connectedComponentIn_subset _ _ hx
        have nF : e t ∉ F₀ := fun h => hlF (by
          rw [hF0, connectedComponentIn_eq h, ← connectedComponentIn_eq hx]; exact mem_connectedComponentIn hlX)
        rcases ht.1.eq_or_lt with h5 | h5
        · rw [← h5] at hxX; exact hxX h0
        · rcases ht.2.eq_or_lt with h6 | h6
          · refine nF ((isPreconnected_Ioc.image e (hE.c.mono Ioc_subset_Icc_self)).subset_connectedComponentIn ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_ ⟨t, ⟨h5, ht.2⟩, rfl⟩)
            rintro _ ⟨s, hs, rfl⟩
            rcases hs.2.eq_or_lt with h | h
            · rw [h, ← h6]; exact hxX
            · exact hd s ⟨hs.1, h⟩
          · exact nF (eF t ⟨h5, h6⟩)
    have : connectedComponentIn (X ∪ e '' Icc 0 1)ᶜ l = connectedComponentIn Xᶜ l :=
      Subset.antisymm (connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_left)) (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hlX) hC)
    rw [this]
    obtain ⟨g, hg⟩ := hG _ ⟨l, hlX, rfl⟩
    exact ⟨g, Dsc.mono hg subset_union_left⟩
end General

section Sphere
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **the first edge** -/
theorem first [T2Space (ℙ ℂ V)] (h2 : Module.finrank ℂ V = 2) {W : Set (ℙ ℂ V)} {e : ℝ → ℙ ℂ V} (hE : Ed W e) : Good (e '' Icc 0 1) W := by
  rintro F ⟨l, hl, rfl⟩
  by_cases h01 : e 0 = e 1
  · obtain ⟨g, D, T1⟩ := base (e := fst e) h2 hE.fc hE.fi (by rw [fst0]; exact hE.h0) (fun t ht => hE.hm _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [fst1] at D T1
    have k1 : IsClosed (fst e '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hE.fc).isClosed
    have hh := closeup hE D disjoint_compl_left k1.isOpen_compl (by rw [sdiff_self]; exact isOpen_empty) T1 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [fst0, h01]⟩
      (fun t ht => hE.dis ht) (l := l) (by
        rw [← halves_un] at hl
        exact ⟨fun h' => hl (Or.inl h'), fun h' => hl (Or.inr h')⟩)
    rwa [halves_un] at hh
  · obtain ⟨g, D, -⟩ := base h2 hE.c (hE.inj h01) hE.h0 hE.hm
    rw [union_eq_self_of_subset_right (singleton_subset_iff.2 hE.h1)] at D
    refine ⟨g, ?_⟩
    rw [comp_eq (Dsc.conn D) (isCompact_Icc.image_of_continuousOn hE.c).isClosed.isOpen_compl (by rw [sdiff_self]; exact isOpen_empty) subset_rfl hl]
    exact D

/-! ### 5. all edges -/
section Graph
variable {T : Type} [TopologicalSpace T] {X : Set T} {v e : ℕ} {a : Fin v → T} {b : Fin e → ℝ → T}

/-- the edge `b j` on `[0,1]`, in one of the two directions -/
def dir (b : Fin e → ℝ → T) (j : Fin e) (σ : ℝ) (t : ℝ) : T := b j (σ * (2 * t - 1))

theorem dir_ed (hg : IsGr X a b) (j : Fin e) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Ed (range a) (dir b j σ) := by
  obtain ⟨-, g2, g3, g4, g5, -⟩ := hg
  have io : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → σ * (2 * t - 1) ∈ Ioo (-1 : ℝ) 1 := fun {t} ht => by
    rcases hσ with rfl | rfl <;> exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have ic : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → σ * (2 * t - 1) ∈ Icc (-1 : ℝ) 1 := fun {t} ht => by
    rcases hσ with rfl | rfl <;> exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have σ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have e0 : dir b j σ 0 ∈ range a := by unfold dir; rcases hσ with rfl | rfl <;> norm_num [g5 j]
  have e1 : dir b j σ 1 ∈ range a := by unfold dir; rcases hσ with rfl | rfl <;> norm_num [g5 j]
  have hm : ∀ t ∈ Ioo (0 : ℝ) 1, dir b j σ t ∉ range a := by rintro t ht ⟨i, h⟩; exact g4 i j _ (io ht) h
  have ij : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, dir b j σ s = dir b j σ t → s = t := fun s hs t ht h => by
    have := mul_left_cancel₀ σ0 (g3 j _ (io hs) j _ (io ht) h).2; linarith
  refine ⟨(g2 j).comp (by fun_prop) fun t ht => ic ht, fun s hs t ht h => ?_, fun s hs t ht h => ?_, e0, e1, hm⟩
  · rcases hs.1.eq_or_lt with h1 | h1 <;> rcases ht.1.eq_or_lt with h2 | h2
    · rw [← h1, ← h2]
    · rw [← h1] at h; exact absurd (h ▸ e0) (hm t ⟨h2, ht.2⟩)
    · rw [← h2] at h; exact absurd (h ▸ e0) (hm s ⟨h1, hs.2⟩)
    · exact ij s ⟨h1, hs.2⟩ t ⟨h2, ht.2⟩ h
  · rcases hs.2.eq_or_lt with h1 | h1 <;> rcases ht.2.eq_or_lt with h2 | h2
    · rw [h1, h2]
    · rw [h1] at h; exact absurd (h ▸ e1) (hm t ⟨ht.1, h2⟩)
    · rw [h2] at h; exact absurd (h ▸ e1) (hm s ⟨hs.1, h1⟩)
    · exact ij s ⟨hs.1, h1⟩ t ⟨ht.1, h2⟩ h

theorem dir_im (j : Fin e) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : dir b j σ '' Icc 0 1 = b j '' Icc (-1) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rcases hσ with rfl | rfl <;> exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨(σ * t + 1) / 2, ?_, ?_⟩
    · rcases hσ with rfl | rfl <;> exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    · unfold dir; congr 1; rcases hσ with rfl | rfl <;> ring
end Graph

/-- **all faces of a connected finite graph with an edge are good** -/
theorem good_all [T2Space (ℙ ℂ V)] [LocallyConnectedSpace (ℙ ℂ V)] (h2 : Module.finrank ℂ V = 2) {X : Set (ℙ ℂ V)} {v e : ℕ} {a : Fin v → ℙ ℂ V} {b : Fin e → ℝ → ℙ ℂ V} (hg : IsGr X a b) (hX : IsConnected X) (he : 0 < e) : Good X (range a) := by
  classical
  let XS : Finset (Fin e) → Set (ℙ ℂ V) := fun S => ⋃ j ∈ S, b j '' Icc (-1) 1
  have kj : ∀ j, IsClosed (b j '' Icc (-1) 1) := fun j => (isCompact_Icc.image_of_continuousOn (hg.2.1 j)).isClosed
  have cS : ∀ S, IsClosed (XS S) := fun S => S.finite_toSet.isClosed_biUnion fun j _ => kj j
  have inn : ∀ S : Finset (Fin e), ∀ j ∉ S, ∀ t ∈ Ioo (-1 : ℝ) 1, b j t ∉ XS S := fun S j hj t ht h => by
    obtain ⟨j', hj', s, hs, h⟩ := mem_iUnion₂.1 h
    have hs' : s ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hs.1 fun h' => ?_, lt_of_le_of_ne hs.2 fun h' => ?_⟩
      · obtain ⟨i, hi⟩ := (hg.2.2.2.2.1 j').1; exact hg.2.2.2.1 i j t ht (by rw [hi, ← h, ← h'])
      · obtain ⟨i, hi⟩ := (hg.2.2.2.2.1 j').2; exact hg.2.2.2.1 i j t ht (by rw [hi, ← h, h'])
    exact hj ((hg.2.2.1 j' s hs' j t ht h).1 ▸ hj')
  have f0 : ({⟨0, he⟩} : Finset (Fin e)) ∈ Finset.univ.filter fun S => S.Nonempty ∧ Good (XS S) (range a) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_nonempty _, ?_⟩
    have : XS {⟨0, he⟩} = dir b ⟨0, he⟩ 1 '' Icc 0 1 := by rw [dir_im _ (Or.inl rfl)]; simp [XS]
    rw [this]; exact first h2 (dir_ed hg _ (Or.inl rfl))
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card ⟨_, f0⟩
  obtain ⟨-, hne, hGS⟩ := Finset.mem_filter.1 hS
  have noend : ∀ j ∉ S, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → dir b j σ 0 ∉ XS S := fun j hj σ hσ h => by
    have hE := dir_ed hg j hσ
    have h3 := step (cS S) hGS hE (fun t ht => inn S j hj _ (by rcases hσ with rfl | rfl <;> exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩)) h
    rw [dir_im j hσ] at h3
    have h4 : XS S ∪ b j '' Icc (-1) 1 = XS (insert j S) := by show _ = ⋃ j' ∈ insert j S, _; rw [Finset.set_biUnion_insert, union_comm]
    rw [h4] at h3
    have := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ (insert j S), Finset.insert_nonempty _ _, h3⟩)
    rw [Finset.card_insert_of_notMem hj] at this; omega
  have ne1 : ∀ j ∉ S, b j (-1) ∉ XS S := fun j hj => by have := noend j hj 1 (Or.inl rfl); unfold dir at this; norm_num at this; exact this
  have ne2 : ∀ j ∉ S, b j 1 ∉ XS S := fun j hj => by have := noend j hj (-1) (Or.inr rfl); unfold dir at this; norm_num at this; exact this
  let R : Set (ℙ ℂ V) := (range a \ XS S) ∪ ⋃ j ∈ Sᶜ, b j '' Icc (-1) 1
  have cR : IsClosed R := ((Set.finite_range a).subset diff_subset).isClosed.union (Sᶜ.finite_toSet.isClosed_biUnion fun j _ => kj j)
  have dj : ∀ x, x ∈ XS S → x ∉ R := by
    rintro x hx (h | h)
    · exact h.2 hx
    · obtain ⟨j, hj, t, ht, rfl⟩ := mem_iUnion₂.1 h
      have hj := Finset.mem_compl.1 hj
      rcases ht.1.eq_or_lt with h5 | h5
      · rw [← h5] at hx; exact ne1 j hj hx
      · rcases ht.2.eq_or_lt with h6 | h6
        · rw [h6] at hx; exact ne2 j hj hx
        · exact inn S j hj t ⟨h5, h6⟩ hx
  have hXe := hg.2.2.2.2.2
  have sub : XS S ⊆ X := by
    intro x hx; obtain ⟨j, -, h⟩ := mem_iUnion₂.1 hx
    rw [hXe]; exact Or.inr (mem_iUnion.2 ⟨j, h⟩)
  have cov : X ⊆ XS S ∪ R := fun x hx => by
    by_cases h : x ∈ XS S
    · exact Or.inl h
    · right; rw [hXe] at hx
      rcases hx with hx | hx
      · exact Or.inl ⟨hx, h⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        refine Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_compl.2 fun h' => h (mem_iUnion₂.2 ⟨j, h', hj⟩), hj⟩)
  have : X = XS S := by
    refine Subset.antisymm (fun x hx => (cov hx).resolve_right fun hxR => ?_) sub
    obtain ⟨j, hj⟩ := hne
    have m : b j 1 ∈ XS S := mem_iUnion₂.2 ⟨j, hj, 1, ⟨by norm_num, le_rfl⟩, rfl⟩
    obtain ⟨y, -, h3, h4⟩ := isPreconnected_closed_iff.1 hX.isPreconnected _ _ (cS S) cR cov ⟨_, sub m, m⟩ ⟨x, hx, hxR⟩
    exact dj y h3 h4
  rw [this]; exact hGS

/-! ### 6. the graph that is one point -/
theorem point_face [T2Space (ℙ ℂ V)] (h2 : Module.finrank ℂ V = 2) (x : ℙ ℂ V) : ∃ f : ℂ → ℙ ℂ V, ContinuousOn f (closedBall 0 1) ∧ InjOn f (ball 0 1) ∧ f '' ball 0 1 = {x}ᶜ ∧ ∀ z ∈ sphere (0 : ℂ) 1, f z = x := by
  obtain ⟨q, hq⟩ : ∃ (q : V), Bas x.rep q := by
    haveI : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (by rw [h2]; norm_num)
    have hs : Submodule.span ℂ {x.rep} ≠ ⊤ := fun h => by
      have := finrank_span_singleton (K := ℂ) x.rep_nonzero
      rw [h, finrank_top, h2] at this; norm_num at this
    obtain ⟨q, hq⟩ : ∃ q, q ∉ Submodule.span ℂ {x.rep} := by by_contra h; push Not at h; exact hs (Submodule.eq_top_iff'.2 h)
    have q0 : q ≠ 0 := fun h => hq (by rw [h]; exact Submodule.zero_mem _)
    refine ⟨q, pair h2 x.rep_nonzero q0 fun h => hq ?_⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h.symm
    exact Submodule.mem_span_singleton.2 ⟨c, hc⟩
  let k : ℂ → ℝ := fun z => 1 - ‖z‖ ^ 2
  have hor : ∀ z : ℂ, z ≠ 0 ∨ (k z : ℂ) ≠ 0 := fun z => by
    by_cases h : z = 0
    · right; show ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0; rw [h]; norm_num
    · exact Or.inl h
  let f : ℂ → ℙ ℂ V := fun z => Projectivization.mk ℂ (z • x.rep + (k z : ℂ) • q) (nz hq (hor z))
  have cf : Continuous f := Projectivization.continuous_mk ((continuous_id.smul continuous_const).add ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_norm.pow 2))).smul continuous_const)) _
  have k0 : ∀ z ∈ ball (0 : ℂ) 1, 0 < k z := fun z hz => by
    rw [mem_ball_zero_iff] at hz; show 0 < 1 - ‖z‖ ^ 2; nlinarith [norm_nonneg z]
  have xe : ∀ (c : ℂ) (h : c • x.rep + (0 : ℂ) • q ≠ 0), Projectivization.mk ℂ (c • x.rep + (0 : ℂ) • q) h = x := fun c h => by
    refine Eq.trans ?_ x.mk_rep
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ x.rep_nonzero).2 ⟨c, by rw [zero_smul, add_zero]⟩
  refine ⟨f, cf.continuousOn, fun z hz w hw h => ?_, ?_, fun z hz => ?_⟩
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
    rw [smul_add, smul_smul, smul_smul] at hc
    obtain ⟨h3, h4⟩ := co hq hc
    have kz := k0 z hz; have kw := k0 w hw
    -- `z = c w` with `c > 0`, and `|z| / (1 - |z|²)` is increasing
    have h5 : c = ((k z / k w : ℝ) : ℂ) := by
      push_cast; rw [eq_div_iff (by exact_mod_cast kw.ne')]; exact h4
    have c0 : 0 < k z / k w := div_pos kz kw
    have h6 : ‖z‖ = k z / k w * ‖w‖ := by
      have h11 := congrArg norm h3
      rw [norm_mul, h5, Complex.norm_real, Real.norm_of_nonneg c0.le] at h11; exact h11.symm
    have h7 : ‖z‖ * k w = k z * ‖w‖ := by rw [h6, mul_right_comm, div_mul_cancel₀ _ kw.ne']
    have h8 : (‖z‖ - ‖w‖) * (1 + ‖z‖ * ‖w‖) = 0 := by
      have : ‖z‖ * (1 - ‖w‖ ^ 2) = (1 - ‖z‖ ^ 2) * ‖w‖ := h7
      linear_combination this
    have h9 : ‖z‖ = ‖w‖ := by
      rcases mul_eq_zero.1 h8 with h | h
      · linarith
      · have := mul_nonneg (norm_nonneg z) (norm_nonneg w); linarith
    have h10 : k z = k w := by show 1 - ‖z‖ ^ 2 = 1 - ‖w‖ ^ 2; rw [h9]
    rw [h10, div_self kw.ne'] at h5
    rw [← h3, h5]; simp
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩ h
      have h : f z = x := h
      rw [← x.mk_rep] at h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
      have := (co hq (show c • x.rep + (0 : ℂ) • q = z • x.rep + (k z : ℂ) • q by rw [zero_smul, add_zero]; exact hc)).2
      exact (k0 z hz).ne (by exact_mod_cast this)
    · intro hy
      induction y using Projectivization.ind with
      | h u hu =>
        obtain ⟨c, d, rfl⟩ := hq.2 u
        have d0 : d ≠ 0 := fun h => hy (by
          subst h; exact xe c hu)
        set m := ‖c / d‖ with hm
        have m0 : 0 ≤ m := norm_nonneg _
        set s := Real.sqrt (1 + 4 * m ^ 2) with hs
        have s1 : 1 ≤ s := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg m])
        have s2 : s ^ 2 = 1 + 4 * m ^ 2 := Real.sq_sqrt (by positivity)
        have sp : 0 < 1 + s := by linarith
        set r := 2 / (1 + s) with hr
        have r0 : 0 < r := by positivity
        have kz : k ((r : ℂ) * (c / d)) = r := by
          show 1 - ‖(r : ℂ) * (c / d)‖ ^ 2 = r
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le, ← hm, mul_pow, hr, div_pow]
          field_simp
          nlinarith
        refine ⟨(r : ℂ) * (c / d), ?_, ?_⟩
        · rw [mem_ball_zero_iff]
          have : 1 - ‖(r : ℂ) * (c / d)‖ ^ 2 = r := kz
          nlinarith [norm_nonneg ((r : ℂ) * (c / d))]
        · refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(r : ℂ) / d, ?_⟩
          rw [kz, smul_add, smul_smul, smul_smul]
          congr 2 <;> field_simp
  · have : (k z : ℂ) = 0 := by show ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 0; rw [mem_sphere_zero_iff_norm.1 hz]; norm_num
    have hne := nz hq (hor z)
    show Projectivization.mk ℂ (z • x.rep + (k z : ℂ) • q) hne = x
    generalize (k z : ℂ) = c at this hne ⊢
    subst this; exact xe z hne

theorem proj_loc : LocallyConnectedSpace (ℙ ℂ V) := by
  haveI : LocallyConnectedSpace {x : V // x ≠ 0} := (isOpen_ne (x := (0 : V))).locallyConnectedSpace
  exact (Projectivization.isQuotientMap_mk' (K := ℂ) (V := V)).isCoinducing.locallyConnectedSpace

theorem proj_t2 (h2 : Module.finrank ℂ V = 2) : T2Space (ℙ ℂ V) := by
  haveI : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (by rw [h2]; norm_num)
  let E : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := LinearEquiv.ofFinrankEq _ _ (by rw [h2, finrank_euclideanSpace, Fintype.card_fin])
  haveI : T2Space (ℙ ℂ (EuclideanSpace ℂ (Fin 2))) := DISCTOP.sphere_t2
  refine T2Space.of_injective_continuous (f := Projectivization.map E.toLinearMap E.injective) (Projectivization.map_injective _ E.injective) ?_
  rw [Projectivization.isQuotientMap_mk'.continuous_iff]
  have h1 : Continuous fun v : {v : V // v ≠ 0} => E v.1 := (LinearMap.continuous_of_finiteDimensional E.toLinearMap).comp continuous_subtype_val
  exact Projectivization.continuous_mk h1 fun v => (LinearEquiv.map_ne_zero_iff E).2 v.2

/-- **each face of each connected finite graph in the sphere is an open disc, and its boundary is a closed walk** -/
theorem schoenflies_faces (h2 : Module.finrank ℂ V = 2) (X : Set (ℙ ℂ V)) (v e : ℕ) (a : Fin v → ℙ ℂ V) (b : Fin e → ℝ → ℙ ℂ V) (hg : IsGr X a b) (hX : IsConnected X) : ∀ F ∈ PFace X, DiscFace F a b := by
  haveI : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (by rw [h2]; norm_num)
  haveI := proj_t2 h2
  haveI := proj_loc (V := V)
  have cX : IsClosed X := by
    rw [hg.2.2.2.2.2]
    exact (Set.finite_range a).isClosed.union (isClosed_iUnion_of_finite fun j => (isCompact_Icc.image_of_continuousOn (hg.2.1 j)).isClosed)
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have hXa : X = range a := by rw [hg.2.2.2.2.2]; simp
    have hs : X.Subsingleton := by
      by_contra h
      exact hX.isPreconnected.infinite_of_nontrivial (Set.not_subsingleton_iff.1 h) (by rw [hXa]; exact Set.finite_range a)
    obtain ⟨x, hx⟩ := hX.nonempty
    have hXx : X = {x} := hs.eq_singleton_of_mem hx
    obtain ⟨i, hi⟩ : x ∈ range a := hXa ▸ hx
    obtain ⟨f, f1, f2, f3, f4⟩ := point_face h2 x
    have oF : IsOpen ({x}ᶜ : Set (ℙ ℂ V)) := isOpen_compl_singleton
    rintro F ⟨l, hl, rfl⟩
    rw [hXx] at hl ⊢
    rw [comp_eq (f3 ▸ (convex_ball (0 : ℂ) 1).isPreconnected.image _ (f1.mono ball_subset_closedBall)) oF (by rw [sdiff_self]; exact isOpen_empty) subset_rfl hl]
    obtain ⟨E1, E2⟩ := disc_emb (X := {x}) f1 f2 f3 (fun z hz => f4 z hz) disjoint_compl_left oF
    refine ⟨f, f1, E1, f3, E2, 1, fun n => n * (2 * Real.pi), by simp, by simp, fun k hk => ?_⟩
    have pp := Real.two_pi_pos
    refine ⟨by push_cast; linarith, Or.inr ⟨i, fun s _ => ?_⟩⟩
    rw [hi]; exact f4 _ (ex_sphere s)
  · intro F hF
    obtain ⟨f, hf⟩ := good_all h2 hg hX he F hF
    obtain ⟨l, hl, rfl⟩ := hF
    exact disc_face hg hf (Set.disjoint_left.2 fun x hx => connectedComponentIn_subset _ _ hx) cX.isOpen_compl.connectedComponentIn
end Sphere
end MilnorFibres.PlaneGraph
end
#print axioms MilnorFibres.PlaneGraph.schoenflies_faces
