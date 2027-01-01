/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.DiscCuts

@[expose] public section

/-!
# Section 7.2: one more edge in a face that is a disc

Let `X` be a closed set in a Hausdorff space and let `F` be a set that does not meet `X`. `Dsc X W F f` says: `f` is continuous on the closed unit disc `D`, it is injective on the open disc and has the image `F` there, it takes the circle into `X`, only finitely many points of the circle go into `W`, and `f` is injective on the circle near each other point of the circle.

HAND PROOF.
1. (`lift_arc`) Let `e` be an arc with all inner points in `F` and with ends that have finitely many preimages in `D`. Then `e = f ∘ γ` for a continuous path `γ` in `D`. On the inner points `γ = f⁻¹ ∘ e`, and this is continuous, because `f` takes compact sets to closed sets. At an end, all limit points of `γ` are preimages of the end point of `e`; there are finitely many, and the set of the limit points is connected, so there is one limit point.
2. (`slit`) Let `e(0)` be in `X ∩ W` and `e(t) ∈ F` for `t > 0`. We may assume `γ(1) = 0`, by a homeomorphism of the disc. Let `r` be a continuous square root of `γ`. The arc `Γ = r ∪ (-r)` goes from a point of the circle to the opposite point. By `DiscCuts.chord` it cuts the disc into two discs `U_1, U_2`. The map `z ↦ -z` interchanges them: it takes `U_1` to `U_1` or to `U_2`, and the arc of the circle at `U_1` goes to the other arc. So `z ↦ z²` is injective on `U_1` and takes it onto the open disc without `γ`. Compose `f`, the square, and a homeomorphism from `D` to the closure of `U_1`.
3. (`cut`) Let both ends of `e` be in `X`, with `e(0) ≠ e(1)`. Then `γ` joins two different points of the circle, and by `DiscCuts.chord` it cuts the disc into two discs. Compose `f` with homeomorphisms from `D` to their closures.
The local injectivity on the circle is clear at the points that go to inner points of `e` or to points of `X` that are not ends of `e`. If `e(0)` is the tip of an earlier slit, then `f` is injective near its preimage on each side of the circle (`Tip`). In `cut` each new disc has only one of the two sides, and `e` on the other. So the new maps are injective near the point over the tip.

FIDELITY STATEMENT. Lemmas for `MilnorFibres.PlaneGraph.schoenflies_faces`. No cited hypothesis.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.FaceSteps
open Set Metric Topology Filter DiscCuts

variable {T : Type} [TopologicalSpace T] {X W F : Set T} {f : ℂ → T}

/-- `f` presents `F` as an open disc with its boundary in `X` -/
structure Dsc (X W F : Set T) (f : ℂ → T) : Prop where
  c : ContinuousOn f (closedBall 0 1)
  i : InjOn f (ball 0 1)
  im : f '' ball 0 1 = F
  s : ∀ z ∈ sphere (0 : ℂ) 1, f z ∈ X
  fin : {z | z ∈ sphere (0 : ℂ) 1 ∧ f z ∈ W}.Finite
  li : ∀ z ∈ sphere (0 : ℂ) 1, f z ∉ W → ∃ N ∈ 𝓝 z, InjOn f (sphere 0 1 ∩ N)

/-- `m` has at most one preimage on the circle, and `f` is injective near it on each side -/
def Tip (f : ℂ → T) (m : T) : Prop :=
  (∀ z ∈ sphere (0 : ℂ) 1, ∀ z' ∈ sphere (0 : ℂ) 1, f z = m → f z' = m → z = z') ∧
  ∀ α : ℝ, f (ex α) = m → ∃ ε > 0, InjOn f (ex '' Ico α (α + ε)) ∧ InjOn f (ex '' Ioc (α - ε) α)

theorem cb {z : ℂ} (h : z ∈ closedBall (0 : ℂ) 1) : z ∈ ball (0 : ℂ) 1 ∨ z ∈ sphere (0 : ℂ) 1 := by
  rcases (mem_closedBall_zero_iff.1 h).lt_or_eq with h | h
  · exact Or.inl (mem_ball_zero_iff.2 h)
  · exact Or.inr (mem_sphere_zero_iff_norm.2 h)
theorem bs {z : ℂ} (h : z ∈ ball (0 : ℂ) 1) (h' : z ∈ sphere (0 : ℂ) 1) : False := by
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 h'] at h; exact lt_irrefl _ h

theorem Dsc.bF (h : Dsc X W F f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : f z ∈ F := by rw [← h.im]; exact ⟨z, hz, rfl⟩
/-- a point of the closed disc over `F` is in the open disc -/
theorem Dsc.inb (h : Dsc X W F f) (hX : Disjoint F X) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hF : f z ∈ F) : z ∈ ball (0 : ℂ) 1 :=
  (cb hz).resolve_right fun h' => Set.disjoint_left.1 hX hF (h.s z h')
theorem Dsc.ins (h : Dsc X W F f) (hX : Disjoint F X) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hF : f z ∈ X) : z ∈ sphere (0 : ℂ) 1 :=
  (cb hz).resolve_left fun h' => Set.disjoint_left.1 hX (h.bF h') hF

/-- the image of an open set in the open disc is open -/
theorem Dsc.open' [T2Space T] (h : Dsc X W F f) (hX : Disjoint F X) (hF : IsOpen F) {U : Set ℂ} (hU : IsOpen U) (hb : U ⊆ ball 0 1) : IsOpen (f '' U) := by
  have h1 : f '' U = F \ f '' (closedBall 0 1 \ U) := by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨h.bF (hb hu), ?_⟩
      rintro ⟨w, ⟨hw, hwU⟩, e⟩
      have := h.inb hX hw (by rw [e]; exact h.bF (hb hu))
      exact hwU (by rw [h.i this (hb hu) e]; exact hu)
    · rintro ⟨hx, hn⟩
      rw [← h.im] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨u, by_contra fun h' => hn ⟨u, ⟨ball_subset_closedBall hu, h'⟩, rfl⟩, rfl⟩
  rw [h1]
  exact hF.sdiff (((isCompact_closedBall (0 : ℂ) 1).diff hU).image_of_continuousOn (h.c.mono diff_subset)).isClosed

theorem lift_cont [T2Space T] (h : Dsc X W F f) (hX : Disjoint F X) {J : Set ℝ} {e : ℝ → T} {γ : ℝ → ℂ} (he : ContinuousOn e J) (hγ : ∀ t ∈ J, γ t ∈ ball (0 : ℂ) 1 ∧ f (γ t) = e t) : ContinuousOn γ J := by
  refine continuousOn_iff_isClosed.2 fun C hC => ?_
  obtain ⟨u, hu, hh⟩ := continuousOn_iff_isClosed.1 he _ (((isCompact_closedBall (0 : ℂ) 1).inter_left hC).image_of_continuousOn (h.c.mono inter_subset_right)).isClosed
  refine ⟨u, hu, ?_⟩
  rw [← hh]
  ext t; constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨γ t, ⟨h1, ball_subset_closedBall (hγ t h2).1⟩, (hγ t h2).2⟩, h2⟩
  · rintro ⟨⟨z, ⟨h1, h3⟩, h4⟩, h2⟩
    refine ⟨?_, h2⟩
    have h5 : z ∈ ball (0 : ℂ) 1 := h.inb hX h3 (by rw [h4, ← (hγ t h2).2]; exact h.bF (hγ t h2).1)
    show γ t ∈ C
    rw [h.i (hγ t h2).1 h5 ((hγ t h2).2.trans h4.symm)]; exact h1

theorem lift_end [T2Space T] {K : Set ℂ} (hK : IsCompact K) (hc : ContinuousOn f K) {e : ℝ → T} {γ : ℝ → ℂ} (he : ContinuousOn e (Icc 0 1)) (cγ : ContinuousOn γ (Ioo 0 1)) (hγ : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ K ∧ f (γ t) = e t)
    (hf : {z | z ∈ K ∧ f z = e 0}.Finite) : ∃ p ∈ K, f p = e 0 ∧ Tendsto γ (𝓝[>] 0) (𝓝 p) := by
  classical
  set S := {z | z ∈ K ∧ f z = e 0}
  have I1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have key : ∀ O : Set ℂ, IsOpen O → S ⊆ O → ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ O := fun O hO hS => by
    have K' := ((hK.diff hO).image_of_continuousOn (hc.mono diff_subset)).isClosed
    have h0 : e 0 ∈ (f '' (K \ O))ᶜ := by rintro ⟨z, ⟨hz, hzO⟩, hh⟩; exact hzO (hS ⟨hz, hh⟩)
    have h1 : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), e t ∈ (f '' (K \ O))ᶜ := (he 0 ⟨le_rfl, zero_le_one⟩).eventually (K'.isOpen_compl.mem_nhds h0)
    have h2 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT one_pos]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
    filter_upwards [h2 h1, I1] with t ht ht'
    by_contra hn
    exact ht ⟨γ t, ⟨(hγ t ht').1, hn⟩, (hγ t ht').2⟩
  obtain ⟨U, hU, hd⟩ := hf.t2_separation
  have hO : ∀ Q : Set ℂ, IsOpen (⋃ q ∈ Q, U q) := fun Q => isOpen_biUnion fun q _ => (hU q).2
  obtain ⟨u, hu, hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (inter_mem (key (⋃ q ∈ S, U q) (hO S) fun q hq => mem_biUnion hq (hU q).1) I1)
  have hu : (0 : ℝ) < u := hu
  have hm : u / 2 ∈ Ioo 0 u := ⟨by linarith, by linarith⟩
  obtain ⟨p, hp, hpU⟩ := mem_iUnion₂.1 (hh hm).1
  have dj : Disjoint (U p) (⋃ q ∈ S \ {p}, U q) := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx'
    exact Set.disjoint_left.1 (hd hp hq.1 fun h => hq.2 h.symm) hx hxq
  have h3 : γ '' Ioo 0 u ⊆ U p := by
    refine IsPreconnected.subset_left_of_subset_union (hU p).2 (hO (S \ {p})) dj ?_ ⟨_, mem_image_of_mem _ hm, hpU⟩ (isPreconnected_Ioo.image _ (cγ.mono fun t ht => (hh ht).2))
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hh ht).1
    by_cases h : q = p
    · exact Or.inl (h ▸ hxq)
    · exact Or.inr (mem_biUnion (⟨hq, h⟩ : q ∈ S \ {p}) hxq)
  refine ⟨p, hp.1, hp.2, fun N hN => ?_⟩
  obtain ⟨N', hN', oN, pN⟩ := _root_.mem_nhds_iff.1 hN
  have h4 := key (N' ∪ ⋃ q ∈ S \ {p}, U q) (oN.union (hO _)) fun q hq => by
    by_cases h : q = p
    · exact Or.inl (h ▸ pN)
    · exact Or.inr (mem_biUnion (⟨hq, h⟩ : q ∈ S \ {p}) (hU q).1)
  have h5 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 u := Ioo_mem_nhdsGT hu
  show ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ N
  filter_upwards [h4, h5] with t ht ht'
  exact hN' (ht.resolve_right fun h' => Set.disjoint_left.1 dj (h3 ⟨t, ht', rfl⟩) h')

/-- a lift on the open interval extends to the ends -/
theorem ext_arc [T2Space T] {K : Set ℂ} (hK : IsCompact K) (hc : ContinuousOn f K) {e : ℝ → T} {γ : ℝ → ℂ} (he : ContinuousOn e (Icc 0 1)) (cγ : ContinuousOn γ (Ioo 0 1)) (hγ : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ K ∧ f (γ t) = e t)
    (hf0 : {z | z ∈ K ∧ f z = e 0}.Finite) (hf1 : {z | z ∈ K ∧ f z = e 1}.Finite) :
    ∃ γ' : ℝ → ℂ, ContinuousOn γ' (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ' t ∈ K ∧ f (γ' t) = e t) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, γ' t = γ t := by
  have rv : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun {t} ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have rv' : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → 1 - t ∈ Ioo (0 : ℝ) 1 := fun {t} ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨p, hp, hp', lp⟩ := lift_end hK hc he cγ hγ hf0
  obtain ⟨q, hq, hq', lq⟩ := lift_end (e := fun t => e (1 - t)) (γ := fun t => γ (1 - t)) hK hc (he.comp (by fun_prop) fun t ht => rv ht) (cγ.comp (by fun_prop) fun t ht => rv' ht) (fun t ht => hγ (1 - t) (rv' ht)) (by simpa using hf1)
  have lq' : Tendsto γ (𝓝[<] 1) (𝓝 q) := by
    have h2 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
        rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht : t < 1 := ht
        show 0 < 1 - t; linarith
    have := lq.comp h2
    simpa [Function.comp_def] using this
  refine ⟨extendFrom (Ioo 0 1) γ, continuousOn_Icc_extendFrom_Ioo cγ lp lq', fun t ht => ?_, extendFrom_extends cγ⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, eq_lim_at_left_extendFrom_Ioo one_pos lp]; exact ⟨hp, hp'⟩
  rcases ht.2.eq_or_lt with h2 | h2
  · rw [h2, eq_lim_at_right_extendFrom_Ioo one_pos lq']; exact ⟨hq, by simpa using hq'⟩
  · rw [extendFrom_extends cγ t ⟨h0, h2⟩]; exact hγ t ⟨h0, h2⟩

/-- an arc in `F` is the image of a path in the closed disc -/
theorem lift_arc [T2Space T] (h : Dsc X W F f) (hX : Disjoint F X) {e : ℝ → T} (he : ContinuousOn e (Icc 0 1)) (hm : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∈ F)
    (hf0 : {z | z ∈ closedBall (0 : ℂ) 1 ∧ f z = e 0}.Finite) (hf1 : {z | z ∈ closedBall (0 : ℂ) 1 ∧ f z = e 1}.Finite) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (0 : ℂ) 1 ∧ f (γ t) = e t := by
  have h1 : ∀ t, ∃ z, t ∈ Ioo (0 : ℝ) 1 → z ∈ ball (0 : ℂ) 1 ∧ f z = e t := fun t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have := hm t ht; rw [← h.im] at this
      obtain ⟨z, hz, hh⟩ := this; exact ⟨z, fun _ => ⟨hz, hh⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose γ hγ using h1
  obtain ⟨γ', c, hh, -⟩ := ext_arc (isCompact_closedBall (0 : ℂ) 1) h.c he (lift_cont h hX (he.mono Ioo_subset_Icc_self) hγ) (fun t ht => ⟨ball_subset_closedBall (hγ t ht).1, (hγ t ht).2⟩) hf0 hf1
  exact ⟨γ', c, hh⟩

theorem fib_X (h : Dsc X W F f) (hX : Disjoint F X) {x : T} (h1 : x ∈ X) (h2 : x ∈ W) : {z | z ∈ closedBall (0 : ℂ) 1 ∧ f z = x}.Finite :=
  h.fin.subset fun z hz => ⟨h.ins hX hz.1 (by rw [hz.2]; exact h1), by rw [hz.2]; exact h2⟩
theorem fib_F (h : Dsc X W F f) (hX : Disjoint F X) {x : T} (h1 : x ∈ F) : {z | z ∈ closedBall (0 : ℂ) 1 ∧ f z = x}.Finite :=
  Set.Subsingleton.finite fun z hz w hw => h.i (h.inb hX hz.1 (by rw [hz.2]; exact h1)) (h.inb hX hw.1 (by rw [hw.2]; exact h1)) (hz.2.trans hw.2.symm)

/-- local injectivity of a composite -/
theorem li_comp (h : Dsc X W F f) {g : ℂ → ℂ} {z : ℂ} (hg : ContinuousAt g z) {N0 : Set ℂ} (h0 : N0 ∈ 𝓝 z) (hi : InjOn g N0)
    (hc : g z ∈ ball (0 : ℂ) 1 ∨ (g z ∈ sphere (0 : ℂ) 1 ∧ f (g z) ∉ W ∧ ∃ N1 ∈ 𝓝 (g z), ∀ w ∈ sphere (0 : ℂ) 1, g w ∈ N1 → g w ∈ sphere (0 : ℂ) 1)) :
    ∃ N ∈ 𝓝 z, InjOn (fun w => f (g w)) (sphere 0 1 ∩ N) := by
  rcases hc with h1 | ⟨h1, h2, N1, h3, h4⟩
  · refine ⟨N0 ∩ g ⁻¹' ball 0 1, inter_mem h0 (hg (isOpen_ball.mem_nhds h1)), fun w hw w' hw' e => ?_⟩
    exact hi hw.2.1 hw'.2.1 (h.i hw.2.2 hw'.2.2 e)
  · obtain ⟨N2, h5, h6⟩ := h.li _ h1 h2
    refine ⟨N0 ∩ g ⁻¹' (N1 ∩ N2), inter_mem h0 (hg (inter_mem h3 h5)), fun w hw w' hw' e => ?_⟩
    exact hi hw.2.1 hw'.2.1 (h6 ⟨h4 w hw.1 hw.2.2.1, hw.2.2.2⟩ ⟨h4 w' hw'.1 hw'.2.2.1, hw'.2.2.2⟩ e)

theorem Dsc.homeo (h : Dsc X W F f) (Ψ : ℂ ≃ₜ ℂ) (hb : Ψ '' ball 0 1 = ball 0 1) (hs : Ψ '' sphere 0 1 = sphere 0 1) : Dsc X W F fun z => f (Ψ z) := by
  have mb : ∀ z ∈ ball (0 : ℂ) 1, Ψ z ∈ ball (0 : ℂ) 1 := fun z hz => hb ▸ mem_image_of_mem Ψ hz
  have ms : ∀ z ∈ sphere (0 : ℂ) 1, Ψ z ∈ sphere (0 : ℂ) 1 := fun z hz => hs ▸ mem_image_of_mem Ψ hz
  refine ⟨h.c.comp Ψ.continuous.continuousOn fun z hz => ?_, fun z hz w hw e => Ψ.injective (h.i (mb z hz) (mb w hw) e), ?_, fun z hz => h.s _ (ms z hz), ?_, fun z hz hn => ?_⟩
  · rcases cb hz with h | h
    · exact ball_subset_closedBall (mb z h)
    · exact sphere_subset_closedBall (ms z h)
  · rw [← h.im]; conv_rhs => rw [← hb, image_image]
  · exact (h.fin.preimage Ψ.injective.injOn).subset fun z hz => ⟨ms z hz.1, hz.2⟩
  · exact li_comp h Ψ.continuous.continuousAt univ_mem Ψ.injective.injOn (Or.inr ⟨ms z hz, hn, univ, univ_mem, fun w hw _ => ms w hw⟩)

/-- a homeomorphism of the plane that keeps the disc and moves its centre -/
theorem move {m : ℂ} (hm : ‖m‖ < 1) : ∃ Ψ : ℂ ≃ₜ ℂ, Ψ '' ball 0 1 = ball 0 1 ∧ Ψ '' sphere 0 1 = sphere 0 1 ∧ Ψ 0 = m := by
  let g : ℂ → ℂ := fun z => z + (max 0 (1 - ‖z‖)) • m
  have L : ∀ z w : ℂ, |max 0 (1 - ‖z‖) - max 0 (1 - ‖w‖)| ≤ ‖z - w‖ := fun z w => by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - ‖z‖ - (1 - ‖w‖) = ‖w‖ - ‖z‖ by ring, abs_sub_comm]; exact abs_norm_sub_norm_le z w
  have D : ∀ z w : ℂ, ‖g z - g w - (z - w)‖ ≤ ‖m‖ * ‖z - w‖ := fun z w => by
    have : g z - g w - (z - w) = (max 0 (1 - ‖z‖) - max 0 (1 - ‖w‖)) • m := by show _ + _ - (_ + _) - _ = _; rw [sub_smul]; ring
    rw [this, norm_smul, Real.norm_eq_abs, mul_comm]; exact mul_le_mul_of_nonneg_left (L z w) (norm_nonneg _)
  have A : ApproximatesLinearOn g ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ ‖m‖₊ := fun z _ w _ => D z w
  let Ψ := A.toHomeomorph g (Or.inr (by
    have h1 : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      ext; exact ContinuousLinearMap.norm_id
    rw [h1, inv_one]; exact hm))
  have hΨ : ∀ z, Ψ z = g z := fun z => rfl
  have o : ∀ z : ℂ, 1 ≤ ‖z‖ → Ψ z = z := fun z hz => by rw [hΨ]; show z + _ • m = z; rw [max_eq_left (by linarith), zero_smul, add_zero]
  have b : ∀ z : ℂ, ‖z‖ < 1 → ‖Ψ z‖ < 1 := fun z hz => by
    rw [hΨ]; show ‖z + _ • m‖ < 1
    rw [max_eq_right (by linarith)]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg m]
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact mem_ball_zero_iff.2 (b z (mem_ball_zero_iff.1 hz))
    · intro hw
      obtain ⟨z, rfl⟩ := Ψ.surjective w
      refine ⟨z, mem_ball_zero_iff.2 (not_le.1 fun h => ?_), rfl⟩
      rw [o z h, mem_ball_zero_iff] at hw; linarith
  · ext w; constructor
    · rintro ⟨z, hz, rfl⟩; rw [o z (mem_sphere_zero_iff_norm.1 hz).ge]; exact hz
    · intro hw; exact ⟨w, hw, o w (mem_sphere_zero_iff_norm.1 hw).ge⟩
  · rw [hΨ]; show (0 : ℂ) + _ • m = m; simp

/-- a continuous logarithm on the line -/
theorem log_lift {c : ℝ → ℂ} (hc : Continuous c) (h0 : ∀ s, c s ≠ 0) : ∃ L : ℝ → ℂ, Continuous L ∧ ∀ s, Complex.exp (L s) = c s := by
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts (⟨c, hc⟩ : C(ℝ, ℂ)) (a₀ := 0) (e₀ := Complex.log (c 0)) (Complex.exp_log (h0 0)) (fun s => h0 s)
  exact ⟨L, L.continuous, fun s => congrFun hL s⟩

/-- a continuous square root of a path that ends at `0` -/
theorem sqrt_path {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1)) (h0 : ∀ t ∈ Ico (0 : ℝ) 1, c t ≠ 0) (h1 : c 1 = 0) : ∃ r : ℝ → ℂ, ContinuousOn r (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, r t ^ 2 = c t := by
  let v : ℝ → ℝ := fun s => max 0 s / (1 + max 0 s)
  have p : ∀ s : ℝ, 0 < 1 + max 0 s := fun s => by have := le_max_left 0 s; linarith
  have vm : ∀ s, v s ∈ Ico (0 : ℝ) 1 := fun s => ⟨div_nonneg (le_max_left _ _) (p s).le, (div_lt_one (p s)).2 (by linarith)⟩
  have vc : Continuous v := (continuous_const.max continuous_id).div (continuous_const.add (continuous_const.max continuous_id)) fun s => (p s).ne'
  obtain ⟨L, Lc, hL⟩ := log_lift (hc.comp_continuous vc fun s => Ico_subset_Icc_self (vm s)) fun s => h0 _ (vm s)
  have vu : ∀ t ∈ Ico (0 : ℝ) 1, v (t / (1 - t)) = t := fun t ht => by
    have h2 : 0 < 1 - t := by linarith [ht.2]
    show max 0 _ / (1 + max 0 _) = t
    rw [max_eq_right (div_nonneg ht.1 h2.le)]; field_simp; ring
  let r : ℝ → ℂ := fun t => if t < 1 then Complex.exp (L (t / (1 - t)) / 2) else 0
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, r t ^ 2 = c t := fun t ht => by
    rcases ht.2.lt_or_eq with h | h
    · show (if t < 1 then _ else _) ^ 2 = _
      rw [if_pos h, ← Complex.exp_nat_mul]
      have : Complex.exp (L (t / (1 - t))) = c (v (t / (1 - t))) := hL _
      rw [vu t ⟨ht.1, h⟩] at this
      rw [← this]; congr 1; push_cast; ring
    · rw [h, h1]; show (if (1 : ℝ) < 1 then _ else _) ^ 2 = _; rw [if_neg (lt_irrefl _)]; norm_num
  refine ⟨r, fun t ht => ?_, hr⟩
  rcases ht.2.lt_or_eq with h | h
  · refine ContinuousAt.continuousWithinAt ?_
    have h2 : (1 - t) ≠ 0 := by linarith
    have h3 : ContinuousAt (fun t : ℝ => Complex.exp (L (t / (1 - t)) / 2)) t :=
      Complex.continuous_exp.continuousAt.comp ((Lc.continuousAt.comp (continuousAt_id.div (continuousAt_const.sub continuousAt_id) h2)).div_const 2)
    refine h3.congr ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    exact (if_pos hs).symm
  · subst h
    have r1 : r 1 = 0 := if_neg (lt_irrefl _)
    show Tendsto r (𝓝[Icc 0 1] 1) (𝓝 (r 1))
    rw [r1, tendsto_zero_iff_norm_tendsto_zero]
    have h4 : Tendsto (fun s => Real.sqrt ‖c s‖) (𝓝[Icc 0 1] 1) (𝓝 (Real.sqrt ‖c 1‖)) := (hc 1 ht).norm.sqrt
    rw [h1, norm_zero, Real.sqrt_zero] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← hr s hs, norm_pow, Real.sqrt_sq (norm_nonneg _)]
end MilnorFibres.FaceSteps
end
