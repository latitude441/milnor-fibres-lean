/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.DetNeReg

/-!
# Topology for the disc faces of Section 7.2

Lemmas for `EvenDiscFaces.lean`; nothing here is a sentence of the paper.
`count`: the counting argument. `disc_ext`: the inverse of the map on a face extends to the closed disc. `arcs`: an injective loop in a finite graph is a closed walk.

HAND PROOF. The structure `Half` has an open set `A` in a closed set `C` of a compact, locally
connected Hausdorff space and a continuous map `u` from `C` to the closed unit disc. A point of `C`
is in `A` exactly if `|u| < 1`, the map is open on `A`, and each fibre has at most `κ` points. The
faces are the connected components of the complement of the closed set `X`.

(1) `Half.onto`: `u` maps each component `G` of `A` onto the open disc. The image is open. It is
also closed in the open disc: a limit of values is a value at a point `z` of the closure of `G`,
which is compact; if its absolute value is less than `1`, then `z ∈ A`, and the component of `z`
meets `G`, so `z ∈ G`. The open disc is connected.

(2) `Half.ncard`: let `A` be in the complement of `X`. By (1) each face that meets `A` has a point
of `A` over `0`. Different faces are disjoint, so at most `κ` faces meet `A`. `Half.inj`: if exactly
`κ` faces meet `A`, then `u` is injective on the part in `A` of each face `F`. Else two points of
`F` have the same value `v`; with one point over `v` in each of the other `κ - 1` faces the fibre
would have `κ + 1` points.

(3) `count`: let `A`, `A'` be two disjoint sets of this kind, let `R` be the rest of the space, such
that each neighbourhood of a point of `R` meets `A` and `A'`, and let `X ⊆ R` have `2κ` faces. The
faces are open, so each face meets `A` or `A'`. By (2) at most `κ` faces meet `A` and at most `κ`
meet `A'`. The number is `2κ`, so both numbers are `κ` and no face meets both. So no face has a
point of `R`. This gives `X = R`, and each face is in `A` or in `A'`. By (2) the map is injective on
it.

(4) `disc_ext`: let `u` be injective on a face `F ⊆ A`. By (1) it is a bijection from `F` to the
open disc, and the inverse `g₀` is continuous, as `u` is open. Let `v` be a point of the closed
disc. The intersections of the open disc with small discs at `v` are convex, so their images under
`g₀` are connected. The fibre of `u` over `v` is finite. The lemma `lift_lim` says that then `g₀`
has a limit at `v`, and this limit is in the fibre. So `g₀` extends to a continuous map `g` of the
closed disc with `u(g(z)) = z`. The image of the closed disc is compact and contains `F`, so it is
the closure of `F`. On the open disc `g` is an embedding, with the inverse `u`.

FIDELITY. This is a support file for the disc faces of Section 7.2. It states no printed result.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace DISCTOP
open Topology Set Metric Filter

variable {T : Type} [TopologicalSpace T]

/-- a map from the closed set `C` to the closed disc that is open over the open disc and has at most `κ` points in each fibre -/
structure Half (κ : ℕ) (A C : Set T) (u : T → ℂ) : Prop where
  oA : IsOpen A
  cC : IsClosed C
  sub : A ⊆ C
  cont : ContinuousOn u C
  le : ∀ x ∈ C, ‖u x‖ ≤ 1
  lt : ∀ x ∈ C, (x ∈ A ↔ ‖u x‖ < 1)
  opn : ∀ U : Set T, IsOpen U → U ⊆ A → IsOpen (u '' U)
  fin : ∀ v : ℂ, ‖v‖ ≤ 1 → {x | x ∈ C ∧ u x = v}.Finite
  card : ∀ v : ℂ, ‖v‖ ≤ 1 → {x | x ∈ C ∧ u x = v}.ncard ≤ κ

variable [CompactSpace T] [T2Space T] [LocallyConnectedSpace T]

/-- a component of `A` maps onto the open disc -/
theorem Half.onto {κ : ℕ} {A C : Set T} {u : T → ℂ} (h : Half κ A C u) {x : T} (hx : x ∈ A) : u '' connectedComponentIn A x = ball 0 1 := by
  set G := connectedComponentIn A x with hG
  have gA : G ⊆ A := connectedComponentIn_subset _ _
  have oG : IsOpen G := h.oA.connectedComponentIn
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff]; exact (h.lt y (h.sub (gA hy))).1 (gA hy)
  · refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset (h.opn G oG gA) ?_ ?_
    · refine ⟨u x, ?_, x, mem_connectedComponentIn hx, rfl⟩
      rw [mem_ball_zero_iff]; exact (h.lt x (h.sub hx)).1 hx
    · rintro y ⟨hy, hy1⟩
      have c1 : closure G ⊆ C := closure_minimal (gA.trans h.sub) h.cC
      have c2 : IsClosed (u '' closure G) := (isClosed_closure.isCompact.image_of_continuousOn (h.cont.mono c1)).isClosed
      obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono subset_closure) c2 hy
      refine ⟨z, ?_, rfl⟩
      rw [mem_ball_zero_iff] at hy1
      have zA : z ∈ A := (h.lt z (c1 hz)).2 hy1
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hz _ h.oA.connectedComponentIn (mem_connectedComponentIn zA)
      rw [hG, connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
      exact mem_connectedComponentIn zA

/-- the components of the complement of `X` -/
def Comps (X : Set T) : Set (Set T) := {C | ∃ l ∈ Xᶜ, C = connectedComponentIn Xᶜ l}

theorem Comps.disj {X F F' : Set T} (h : F ∈ Comps X) (h' : F' ∈ Comps X) {x : T} (hx : x ∈ F) (hx' : x ∈ F') : F = F' := by
  obtain ⟨l, -, rfl⟩ := h; obtain ⟨l', -, rfl⟩ := h'
  rw [connectedComponentIn_eq hx, connectedComponentIn_eq hx']

theorem Half.hit {κ : ℕ} {A C X : Set T} {u : T → ℂ} (h : Half κ A C u) (hAX : A ⊆ Xᶜ) {F : Set T} (hF : F ∈ Comps X) {x : T} (hxF : x ∈ F) (hxA : x ∈ A) {v : ℂ} (hv : v ∈ ball (0 : ℂ) 1) :
    ∃ y ∈ F, y ∈ A ∧ u y = v := by
  rw [← h.onto hxA] at hv
  obtain ⟨y, hy, rfl⟩ := hv
  refine ⟨y, ?_, connectedComponentIn_subset _ _ hy, rfl⟩
  obtain ⟨l, hl, rfl⟩ := hF
  rw [connectedComponentIn_eq hxF]
  exact connectedComponentIn_mono x hAX hy

theorem Half.ncard {κ : ℕ} {A C X : Set T} {u : T → ℂ} (h : Half κ A C u) (hAX : A ⊆ Xᶜ) : {F | F ∈ Comps X ∧ (F ∩ A).Nonempty}.ncard ≤ κ := by
  have h1 : ∀ F : Set T, ∃ y : T ⊕ Unit, (F ∈ Comps X ∧ (F ∩ A).Nonempty) → ∃ z, y = Sum.inl z ∧ z ∈ F ∧ z ∈ A ∧ u z = 0 := fun F => by
    by_cases hF : F ∈ Comps X ∧ (F ∩ A).Nonempty
    · obtain ⟨x, hx, hxA⟩ := hF.2
      obtain ⟨y, h1, h2, h3⟩ := h.hit hAX hF.1 hx hxA (mem_ball_self one_pos)
      exact ⟨Sum.inl y, fun _ => ⟨y, rfl, h1, h2, h3⟩⟩
    · exact ⟨Sum.inr (), fun h => absurd h hF⟩
  choose f hf using h1
  have h0 : ‖(0 : ℂ)‖ ≤ 1 := by simp
  refine (Set.ncard_le_ncard_of_injOn (t := Sum.inl '' {x | x ∈ C ∧ u x = 0}) f ?_ ?_ ((h.fin 0 h0).image _)).trans ((Set.ncard_image_le (h.fin 0 h0)).trans (h.card 0 h0))
  · intro F hF
    obtain ⟨z, e, -, h2, h3⟩ := hf F hF
    exact ⟨z, ⟨h.sub h2, h3⟩, e.symm⟩
  · intro F hF F' hF' e
    obtain ⟨z, e1, h1, -⟩ := hf F hF
    obtain ⟨z', e1', h1', -⟩ := hf F' hF'
    have : z = z' := Sum.inl_injective (e1.symm.trans (e.trans e1'))
    subst this
    exact Comps.disj hF.1 hF'.1 h1 h1'

theorem Half.inj {κ : ℕ} {A C X : Set T} {u : T → ℂ} (h : Half κ A C u) (hAX : A ⊆ Xᶜ) (hk : {F | F ∈ Comps X ∧ (F ∩ A).Nonempty}.ncard = κ) {F : Set T} (hF : F ∈ Comps X) : InjOn u (F ∩ A) := by
  classical
  rintro x ⟨hx, hxA⟩ y ⟨hy, hyA⟩ e
  by_contra hne
  have hv1 : ‖u x‖ < 1 := (h.lt x (h.sub hxA)).1 hxA
  have h1 : ∀ F' : Set T, ∃ z : T, (F' ∈ Comps X ∧ (F' ∩ A).Nonempty) → z ∈ F' ∧ z ∈ A ∧ u z = u x := fun F' => by
    by_cases hF' : F' ∈ Comps X ∧ (F' ∩ A).Nonempty
    · obtain ⟨x', hx', hxA'⟩ := hF'.2
      obtain ⟨y, h1, h2, h3⟩ := h.hit hAX hF'.1 hx' hxA' (v := u x) (by rwa [mem_ball_zero_iff])
      exact ⟨y, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨x, fun h => absurd h hF'⟩
  choose f hf using h1
  let g : Set T → T := fun F' => if F' = F then x else f F'
  have hg : ∀ F' : Set T, (F' ∈ Comps X ∧ (F' ∩ A).Nonempty) → g F' ∈ F' ∧ g F' ∈ A ∧ u (g F') = u x := fun F' h' => by
    by_cases e : F' = F
    · subst e; simp only [g, if_true]; exact ⟨hx, hxA, trivial⟩
    · simp only [g, if_neg e]; exact hf F' h'
  have hfin := h.fin (u x) hv1.le
  have hyf : y ∈ {x' | x' ∈ C ∧ u x' = u x} := ⟨h.sub hyA, e.symm⟩
  have h2 := Set.ncard_le_ncard_of_injOn (s := {F | F ∈ Comps X ∧ (F ∩ A).Nonempty}) (t := {x' | x' ∈ C ∧ u x' = u x} \ {y}) g ?_ ?_ (hfin.subset diff_subset)
  · rw [hk] at h2
    have h3 := Set.ncard_diff_singleton_lt_of_mem hyf hfin
    have h4 := h.card (u x) hv1.le
    omega
  · intro F' h'
    obtain ⟨a1, a2, a3⟩ := hg F' h'
    refine ⟨⟨h.sub a2, a3⟩, fun e' => ?_⟩
    have e' : g F' = y := e'
    have e2 : F' = F := Comps.disj h'.1 hF (by rw [← e']; exact a1) hy
    simp only [g, if_pos e2] at e'
    exact hne e'
  · intro F' h' F'' h'' e'
    refine Comps.disj h'.1 h''.1 (hg F' h').1 ?_
    have e' : g F' = g F'' := e'
    rw [e']; exact (hg F'' h'').1

/-- **the counting argument** -/
theorem count {κ : ℕ} (hκ : 1 ≤ κ) {A C A' C' X R : Set T} {u u' : T → ℂ} (h : Half κ A C u) (h' : Half κ A' C' u') (hd : Disjoint A A') (hR : ∀ x, x ∈ A ∨ x ∈ A' ∨ x ∈ R) (hRA : Disjoint R A) (hRA' : Disjoint R A')
    (hX : IsClosed X) (hXR : X ⊆ R) (hRn : ∀ x ∈ R, ∀ U : Set T, IsOpen U → x ∈ U → (U ∩ A).Nonempty ∧ (U ∩ A').Nonempty) (hc : (Comps X).ncard = 2 * κ) :
    X = R ∧ ∀ F ∈ Comps X, (F ⊆ A ∧ InjOn u F) ∨ (F ⊆ A' ∧ InjOn u' F) := by
  have aX : A ⊆ Xᶜ := fun x hx hx' => Set.disjoint_left.1 hRA (hXR hx') hx
  have aX' : A' ⊆ Xᶜ := fun x hx hx' => Set.disjoint_left.1 hRA' (hXR hx') hx
  have oF : ∀ F ∈ Comps X, IsOpen F := by rintro _ ⟨l, hl, rfl⟩; exact hX.isOpen_compl.connectedComponentIn
  have nF : ∀ F ∈ Comps X, F.Nonempty := by rintro _ ⟨l, hl, rfl⟩; exact ⟨l, mem_connectedComponentIn hl⟩
  have hfin : (Comps X).Finite := Set.finite_of_ncard_pos (by omega)
  set S := {F | F ∈ Comps X ∧ (F ∩ A).Nonempty} with hS
  set S' := {F | F ∈ Comps X ∧ (F ∩ A').Nonempty} with hS'
  have fS : S.Finite := hfin.subset fun F h => h.1
  have fS' : S'.Finite := hfin.subset fun F h => h.1
  have cov : S ∪ S' = Comps X := by
    refine Subset.antisymm (union_subset (fun F h => h.1) fun F h => h.1) fun F hF => ?_
    obtain ⟨x, hx⟩ := nF F hF
    rcases hR x with h1 | h1 | h1
    · exact Or.inl ⟨hF, x, hx, h1⟩
    · exact Or.inr ⟨hF, x, hx, h1⟩
    · exact Or.inl ⟨hF, (hRn x h1 F (oF F hF) hx).1⟩
  have n1 : S.ncard ≤ κ := h.ncard aX
  have n2 : S'.ncard ≤ κ := h'.ncard aX'
  have n3 := Set.ncard_union_add_ncard_inter S S' fS fS'
  rw [cov, hc] at n3
  have n4 : (S ∩ S').ncard = 0 := by omega
  have k1 : S.ncard = κ := by omega
  have k2 : S'.ncard = κ := by omega
  have n5 : S ∩ S' = ∅ := (Set.ncard_eq_zero (fS.subset inter_subset_left)).1 n4
  have noR : ∀ F ∈ Comps X, ∀ x ∈ F, x ∉ R := fun F hF x hx hxR => by
    obtain ⟨a, b⟩ := hRn x hxR F (oF F hF) hx
    have : F ∈ S ∩ S' := ⟨⟨hF, a⟩, hF, b⟩
    rw [n5] at this; exact this
  refine ⟨Subset.antisymm hXR fun x hx => ?_, fun F hF => ?_⟩
  · by_contra hx'
    exact noR _ ⟨x, hx', rfl⟩ x (mem_connectedComponentIn hx') hx
  · have hF' := hF
    rw [← cov] at hF'
    rcases hF' with hS1 | hS1
    · have s1 : F ⊆ A := fun x hx => by
        rcases hR x with h1 | h1 | h1
        · exact h1
        · have : F ∈ S ∩ S' := ⟨hS1, hF, x, hx, h1⟩
          rw [n5] at this; exact this.elim
        · exact (noR F hF x hx h1).elim
      have := h.inj aX k1 hF
      rw [inter_eq_self_of_subset_left s1] at this
      exact Or.inl ⟨s1, this⟩
    · have s1 : F ⊆ A' := fun x hx => by
        rcases hR x with h1 | h1 | h1
        · have : F ∈ S ∩ S' := ⟨⟨hF, x, hx, h1⟩, hS1⟩
          rw [n5] at this; exact this.elim
        · exact h1
        · exact (noR F hF x hx h1).elim
      have := h'.inj aX' k2 hF
      rw [inter_eq_self_of_subset_left s1] at this
      exact Or.inr ⟨s1, this⟩

/-- **the inverse extends to the closed disc** -/
theorem disc_ext {κ : ℕ} {A C X F : Set T} {u : T → ℂ} (h : Half κ A C u) (hX : IsClosed X) (hAX : A ⊆ Xᶜ) (hF : F ∈ Comps X) (hFA : F ⊆ A) (hu : InjOn u F) :
    ∃ g : ℂ → T, ContinuousOn g (closedBall 0 1) ∧ g '' closedBall 0 1 = closure F ∧ g '' ball 0 1 = F ∧ IsEmbedding (fun z : ball (0 : ℂ) 1 => g z.1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ C ∧ u (g z) = z := by
  have oF : IsOpen F := by obtain ⟨l, hl, rfl⟩ := hF; exact hX.isOpen_compl.connectedComponentIn
  have nF : F.Nonempty := by obtain ⟨l, hl, rfl⟩ := hF; exact ⟨l, mem_connectedComponentIn hl⟩
  obtain ⟨x0, hx0⟩ := nF
  have hs : ∀ v ∈ ball (0 : ℂ) 1, ∃ y ∈ F, u y = v := fun v hv => by
    obtain ⟨y, h1, -, h3⟩ := h.hit hAX hF hx0 (hFA hx0) hv
    exact ⟨y, h1, h3⟩
  have hs' : ∀ v : ℂ, ∃ y ∈ F, v ∈ ball (0 : ℂ) 1 → u y = v := fun v => by
    by_cases hv : v ∈ ball (0 : ℂ) 1
    · obtain ⟨y, h1, h2⟩ := hs v hv; exact ⟨y, h1, fun _ => h2⟩
    · exact ⟨x0, hx0, fun h => absurd h hv⟩
  choose g0 g1 g2 using hs'
  have uF : ∀ x ∈ F, u x ∈ ball (0 : ℂ) 1 := fun x hx => by rw [mem_ball_zero_iff]; exact (h.lt x (h.sub (hFA hx))).1 (hFA hx)
  have g3 : ∀ x ∈ F, g0 (u x) = x := fun x hx => hu (g1 _) hx (g2 _ (uF x hx))
  have c0 : ContinuousOn g0 (ball 0 1) := by
    refine continuousOn_iff'.2 fun U hU => ⟨u '' (F ∩ U), h.opn _ (oF.inter hU) (inter_subset_left.trans hFA), ?_⟩
    ext z; constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨g0 z, ⟨g1 z, h1⟩, g2 z h2⟩, h2⟩
    · rintro ⟨⟨x, ⟨h1, h1'⟩, rfl⟩, h2⟩; exact ⟨by show g0 (u x) ∈ U; rw [g3 x h1]; exact h1', h2⟩
  have cl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  haveI : CompactSpace C := isCompact_iff_compactSpace.1 h.cC.isCompact
  let p : C → ℂ := fun x => u x.1
  have cp : Continuous p := continuousOn_iff_continuous_restrict.1 h.cont
  let S : ball (0 : ℂ) 1 → C := fun z => ⟨g0 z.1, h.sub (hFA (g1 _))⟩
  have cS : Continuous S := (continuousOn_iff_continuous_restrict.1 c0).subtype_mk _
  have lim : ∀ v ∈ closedBall (0 : ℂ) 1, ∃ y, (y ∈ C ∧ u y = v) ∧ Tendsto g0 (𝓝[ball 0 1] v) (𝓝 y) := fun v hv => by
    have hv' : v ∈ closure (ball (0 : ℂ) 1) := by rw [cl]; exact hv
    have ne : (comap ((↑) : ball (0 : ℂ) 1 → ℂ) (𝓝 v)).NeBot := mem_closure_iff_comap_neBot.1 hv'
    have fp : (p ⁻¹' {v}).Finite := Set.Finite.of_finite_image ((h.fin v (mem_closedBall_zero_iff.1 hv)).subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩)) Subtype.val_injective.injOn
    have hS1 : Tendsto (fun z => p (S z)) (comap ((↑) : ball (0 : ℂ) 1 → ℂ) (𝓝 v)) (𝓝 v) := by
      have e : (fun z => p (S z)) = ((↑) : ball (0 : ℂ) 1 → ℂ) := funext fun z => g2 z.1 z.2
      rw [e]; exact tendsto_comap
    have hS2 : ∀ N ∈ comap ((↑) : ball (0 : ℂ) 1 → ℂ) (𝓝 v), ∃ B ∈ comap ((↑) : ball (0 : ℂ) 1 → ℂ) (𝓝 v), B ⊆ N ∧ IsPreconnected (S '' B) := by
      intro N hN
      obtain ⟨U, hU, hUN⟩ := mem_comap.1 hN
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
      refine ⟨(↑) ⁻¹' ball v ε, preimage_mem_comap (ball_mem_nhds v hε), (preimage_mono hεU).trans hUN, ?_⟩
      refine IsPreconnected.image ?_ _ cS.continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
      exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    obtain ⟨y, h1, h2⟩ := EVRETRACT.lift_lim (p := p) cp.isClosedMap (y := v) fp.isCompact fp.countable hS1 hS2
    refine ⟨y.1, ⟨y.2, h1⟩, ?_⟩
    have h3 : 𝓝[ball 0 1] v = map ((↑) : ball (0 : ℂ) 1 → ℂ) (comap (↑) (𝓝 v)) := by rw [Filter.map_comap, Subtype.range_coe]; rfl
    rw [h3, tendsto_map'_iff]
    exact (continuous_subtype_val.tendsto y).comp h2
  let g : ℂ → T := extendFrom (ball 0 1) g0
  have cg : ContinuousOn g (closedBall 0 1) := continuousOn_extendFrom (by rw [cl]) fun v hv => by
    obtain ⟨y, -, h2⟩ := lim v hv; exact ⟨y, h2⟩
  have gb : ∀ z ∈ ball (0 : ℂ) 1, g z = g0 z := fun z hz => extendFrom_extends c0 z hz
  have gu : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ C ∧ u (g z) = z := fun z hz => by
    obtain ⟨y, h1, h2⟩ := lim z hz
    have : g z = y := extendFrom_eq (by rw [cl]; exact hz) h2
    rw [this]; exact h1
  have ib : g '' ball 0 1 = F := by
    refine Subset.antisymm ?_ fun x hx => ⟨u x, uF x hx, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; rw [gb z hz]; exact g1 z
    · rw [gb _ (uF x hx), g3 x hx]
  refine ⟨g, cg, ?_, ib, ?_, gu⟩
  · refine Subset.antisymm ?_ ?_
    · rw [← ib]; have := cg.mono (subset_of_eq cl) |>.image_closure; rwa [cl] at this
    · refine closure_minimal ?_ ((isCompact_closedBall _ _).image_of_continuousOn cg).isClosed
      rw [← ib]; exact image_mono ball_subset_closedBall
  · refine IsOpenEmbedding.isEmbedding (.of_continuous_injective_isOpenMap ?_ ?_ ?_)
    · exact continuousOn_iff_continuous_restrict.1 (cg.mono ball_subset_closedBall)
    · intro z w e
      have e : g z.1 = g w.1 := e
      refine Subtype.ext ?_
      rw [← (gu _ (ball_subset_closedBall z.2)).2, e, (gu _ (ball_subset_closedBall w.2)).2]
    · intro U hU
      obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
      have h1 : (fun z : ball (0 : ℂ) 1 => g z.1) '' ((↑) ⁻¹' U') = F ∩ u ⁻¹' U' := by
        ext x; constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨by rw [← ib]; exact ⟨z.1, z.2, rfl⟩, ?_⟩
          show u (g z.1) ∈ U'
          rw [(gu _ (ball_subset_closedBall z.2)).2]; exact hz
        · rintro ⟨h1, h2⟩
          exact ⟨⟨u x, uF x h1⟩, h2, by show g (u x) = x; rw [gb _ (uF x h1), g3 x h1]⟩
      rw [h1]
      exact (h.cont.mono (hFA.trans h.sub)).isOpen_inter_preimage oF hU'
end DISCTOP
end
#print axioms DISCTOP.count
#print axioms DISCTOP.disc_ext
