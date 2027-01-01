/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FermatFibBouquet

@[expose] public section

/-!
# A strong deformation retraction from an equivariant homotopy

HAND PROOF. A finite group `G` acts linearly on a normed space. `Y` is a `G`-stable subset of an
open `G`-stable set `U`, and `l` is an equivariant retraction of `U` to `Y`. `σ` is an equivariant
map of `Y` to itself with `σσ = σ` and with compact image `A`, and `k` is an equivariant homotopy
from the identity to `σ`. Then there is an equivariant homotopy from the identity to `σ` that is
constant on `A` (`sdr`).

(1) Let `O` be the set of the `y ∈ Y` for which the segments from `k(t, y)` to `k(t, σ y)` are in
`U` for all `t`. It is open, as the parameters are in a compact set, and it contains `A`: for `y ∈
A` one has `σ y = y`, so the segments are points of `Y`. As `A` is compact, `O` contains all points
with a distance less than some `δ > 0` from `A`.

(2) Let `d(y)` be the sum over `g ∈ G` of the distances of `g y` from `A`. It is continuous and
invariant, it is `0` on `A`, and it is at least the distance of `y`. Put `s(y) = min(1, d(y)/δ)`. So
`s = 0` on `A` and `s = 1` outside `O`.

(3) Take three homotopies, one after the other. The first goes from `y` to `k(s(y), y)` by `k(t
s(y), y)`. The second goes from `k(s(y), y)` to `k(s(y), σ y)` by the image under `l` of the
segment. The segment is in `U`: for `y ∈ O` by (1), and for `y ∉ O` because `s(y) = 1` and both ends
are `σ y`. The third goes from `k(s(y), σ y)` back to `k(0, σ y) = σ y` by `k((1 - t) s(y), σ y)`.

(4) On `A` one has `s = 0` and `σ y = y`, so all three are constant there. They are equivariant,
because `k`, `l`, `σ` are equivariant and `s` is invariant. `glue` joins them. `Core.move` carries
the statement along a homeomorphism that changes the action by a map of the group.

FIDELITY. This is a support file for Theorem 4.1. It states no printed result.

A strong deformation retraction from an equivariant homotopy (used for Theorem 4.1).
-/
noncomputable section
open Set Topology N3REC
namespace MilnorFibres.StrongRetraction
variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [DistribMulAction G Z] [SMulCommClass G ℝ Z] [ContinuousConstSMul G Z]

/-- a strong deformation retraction through `G`-maps from `Y` onto the points of `A` with the end map `σ` -/
def IsSDR (G : Type) [Group G] {Y : Type} [TopologicalSpace Y] [MulAction G Y] (A : Set Y) (σ : C(Y, Y)) : Prop :=
  ∃ H : C(unitInterval × Y, Y), (∀ y, H (0, y) = y) ∧ (∀ y, H (1, y) = σ y) ∧ (∀ t, ∀ y ∈ A, H (t, y) = y) ∧ ∀ (g : G) t y, H (t, g • y) = g • H (t, y)

/-- three `G`-homotopies relative to `A`, one after the other -/
theorem glue {Y : Type} [TopologicalSpace Y] [MulAction G Y] {A : Set Y} {f₀ f₁ f₂ : C(Y, Y)}
    (H : f₀.HomotopyRel f₁ A) (K : f₁.HomotopyRel f₂ A) (hH : ∀ (g : G) t y, H (t, g • y) = g • H (t, y)) (hK : ∀ (g : G) t y, K (t, g • y) = g • K (t, y)) :
    ∃ L : f₀.HomotopyRel f₂ A, ∀ (g : G) t y, L (t, g • y) = g • L (t, y) := by
  refine ⟨H.trans K, fun g t y => ?_⟩
  rw [ContinuousMap.HomotopyRel.trans_apply, ContinuousMap.HomotopyRel.trans_apply]
  split_ifs
  · exact hH g _ y
  · exact hK g _ y

/-- **the homotopy relative to the retract** -/
theorem sdr (U Y : SubMulAction G Z) (hU : IsOpen (U : Set Z)) (hYU : ∀ y ∈ Y, y ∈ U) (l : C(U, Y)) (hl : Eqv G l) (hlY : ∀ y : Y, l ⟨y.1, hYU _ y.2⟩ = y)
    (σ : C(Y, Y)) (hσ : Eqv G σ) (hσσ : ∀ y, σ (σ y) = σ y) (hA : IsCompact (range σ)) (hk : GHo G (ContinuousMap.id Y) σ) : IsSDR G (range σ) σ := by
  classical
  letI := Fintype.ofFinite G
  obtain ⟨k, hk⟩ := hk
  have k0 : ∀ y, k (0, y) = y := fun y => k.map_zero_left y
  have k1 : ∀ y, k (1, y) = σ y := fun y => k.map_one_left y
  have fixA : ∀ y ∈ range σ, σ y = y := by rintro _ ⟨y, rfl⟩; exact hσσ y
  -- the segment
  let sg : unitInterval × unitInterval × Y → Z := fun p => (1 - (p.1 : ℝ)) • (k (p.2.1, p.2.2)).1 + (p.1 : ℝ) • (k (p.2.1, σ p.2.2)).1
  have hsg : Continuous sg := by
    have a1 : Continuous fun p : unitInterval × unitInterval × Y => (k (p.2.1, p.2.2)).1 := continuous_subtype_val.comp (k.continuous.comp continuous_snd)
    have a2 : Continuous fun p : unitInterval × unitInterval × Y => (k (p.2.1, σ p.2.2)).1 :=
      continuous_subtype_val.comp (k.continuous.comp ((continuous_fst.comp continuous_snd).prodMk (σ.continuous.comp (continuous_snd.comp continuous_snd))))
    have a3 : Continuous fun p : unitInterval × unitInterval × Y => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub a3).smul a1).add (a3.smul a2)
  -- the points whose segments stay in `U`
  let O : Set Y := {y | ∀ t u, sg (t, u, y) ∈ U}
  have hO : IsOpen O := by
    have h1 : Oᶜ = (Prod.snd : (unitInterval × unitInterval) × Y → Y) '' {p | sg (p.1.1, p.1.2, p.2) ∉ U} := by
      ext y; constructor
      · intro h; simp only [O, mem_compl_iff, mem_setOf_eq, not_forall] at h
        obtain ⟨t, u, h⟩ := h; exact ⟨((t, u), y), h, rfl⟩
      · rintro ⟨⟨⟨t, u⟩, y⟩, h, rfl⟩ h2; exact h (h2 t u)
    rw [← isClosed_compl_iff, h1]
    refine isClosedMap_snd_of_compactSpace _ ?_
    have h2 : Continuous fun p : (unitInterval × unitInterval) × Y => sg (p.1.1, p.1.2, p.2) := hsg.comp (by fun_prop)
    exact (hU.preimage h2).isClosed_compl
  have hAO : range σ ⊆ O := fun y hy t u => by
    have : sg (t, u, y) = (k (u, y)).1 := by
      change (1 - (t : ℝ)) • (k (u, y)).1 + (t : ℝ) • (k (u, σ y)).1 = _
      rw [fixA y hy, ← add_smul, sub_add_cancel, one_smul]
    rw [this]; exact hYU _ (k (u, y)).2
  obtain ⟨δ, hδ, hδO⟩ := hA.exists_thickening_subset_open hO hAO
  rcases isEmpty_or_nonempty Y with hYe | hYne
  · exact ⟨⟨fun p => p.2, continuous_snd⟩, fun y => hYe.elim y, fun y => hYe.elim y, fun _ y => hYe.elim y, fun _ _ y => hYe.elim y⟩
  have hAne : (range σ).Nonempty := range_nonempty _
  -- the invariant distance
  let d : Y → ℝ := fun y => ∑ g : G, Metric.infDist (g • y) (range σ)
  have hd : Continuous d := continuous_finsetSum _ fun g _ => (Metric.continuous_infDist_pt _).comp (continuous_const_smul g)
  have d0 : ∀ y, 0 ≤ d y := fun y => Finset.sum_nonneg fun g _ => Metric.infDist_nonneg
  have dg : ∀ (g : G) y, d (g • y) = d y := fun g y => by
    simp only [d, ← mul_smul]
    exact Equiv.sum_comp (Equiv.mulRight g) fun h => Metric.infDist (h • y) (range σ)
  have dA : ∀ y ∈ range σ, d y = 0 := by
    rintro _ ⟨y, rfl⟩
    exact Finset.sum_eq_zero fun g _ => Metric.infDist_zero_of_mem ⟨g • y, hσ g y⟩
  have dO : ∀ y, d y < δ → y ∈ O := fun y hy => by
    refine hδO ((Metric.mem_thickening_iff_infDist_lt hAne).2 (lt_of_le_of_lt ?_ hy))
    have := Finset.single_le_sum (f := fun g : G => Metric.infDist (g • y) (range σ)) (fun g _ => Metric.infDist_nonneg) (Finset.mem_univ (1 : G))
    rwa [one_smul] at this
  let s : Y → unitInterval := fun y => ⟨min 1 (d y / δ), le_min zero_le_one (div_nonneg (d0 y) hδ.le), min_le_left _ _⟩
  have hs : Continuous s := (continuous_const.min (hd.div_const δ)).subtype_mk _
  have sg' : ∀ (g : G) y, s (g • y) = s y := fun g y => Subtype.ext (by change min 1 (d (g • y) / δ) = min 1 (d y / δ); rw [dg])
  have sA : ∀ y ∈ range σ, s y = 0 := fun y hy => Subtype.ext (by change min 1 (d y / δ) = 0; rw [dA y hy, zero_div]; simp)
  have s1 : ∀ y, y ∉ O → s y = 1 := fun y hy => Subtype.ext (by
    change min 1 (d y / δ) = 1
    exact min_eq_left ((one_le_div hδ).2 (not_lt.1 fun h => hy (dO y h))))
  have sU : ∀ t y, sg (t, s y, y) ∈ U := fun t y => by
    by_cases h : y ∈ O
    · exact h t (s y)
    · have : sg (t, s y, y) = (σ y).1 := by
        change (1 - (t : ℝ)) • (k (s y, y)).1 + (t : ℝ) • (k (s y, σ y)).1 = _
        rw [s1 y h, k1, k1, hσσ, ← add_smul, sub_add_cancel, one_smul]
      rw [this]; exact hYU _ (σ y).2
  let m₁ : C(Y, Y) := ⟨fun y => k (s y, y), k.continuous.comp (hs.prodMk continuous_id)⟩
  let m₂ : C(Y, Y) := ⟨fun y => k (s y, σ y), k.continuous.comp (hs.prodMk σ.continuous)⟩
  let H₁ : (ContinuousMap.id Y).HomotopyRel m₁ (range σ) :=
    { toFun := fun p => k (p.1 * s p.2, p.2)
      continuous_toFun := k.continuous.comp ((continuous_fst.mul (hs.comp continuous_snd)).prodMk continuous_snd)
      map_zero_left := fun y => by simp only [zero_mul]; exact k0 y
      map_one_left := fun y => by simp only [one_mul]; rfl
      prop' := fun t y hy => by change k (t * s y, y) = y; rw [sA y hy, mul_zero, k0] }
  let H₂ : m₁.HomotopyRel m₂ (range σ) :=
    { toFun := fun p => l ⟨sg (p.1, s p.2, p.2), sU p.1 p.2⟩
      continuous_toFun := l.continuous.comp ((hsg.comp (continuous_fst.prodMk ((hs.comp continuous_snd).prodMk continuous_snd))).subtype_mk _)
      map_zero_left := fun y => by
        refine Eq.trans ?_ (hlY (m₁ y))
        congr 1; refine Subtype.ext ?_
        change (1 - ((0 : unitInterval) : ℝ)) • (k (s y, y)).1 + ((0 : unitInterval) : ℝ) • (k (s y, σ y)).1 = (k (s y, y)).1
        simp
      map_one_left := fun y => by
        refine Eq.trans ?_ (hlY (m₂ y))
        congr 1; refine Subtype.ext ?_
        change (1 - ((1 : unitInterval) : ℝ)) • (k (s y, y)).1 + ((1 : unitInterval) : ℝ) • (k (s y, σ y)).1 = (k (s y, σ y)).1
        simp
      prop' := fun t y hy => by
        change l ⟨sg (t, s y, y), sU t y⟩ = k (s y, y)
        refine Eq.trans ?_ (hlY (k (s y, y)))
        congr 1; refine Subtype.ext ?_
        change (1 - (t : ℝ)) • (k (s y, y)).1 + (t : ℝ) • (k (s y, σ y)).1 = (k (s y, y)).1
        rw [fixA y hy, ← add_smul, sub_add_cancel, one_smul] }
  let H₃ : m₂.HomotopyRel σ (range σ) :=
    { toFun := fun p => k (unitInterval.symm p.1 * s p.2, σ p.2)
      continuous_toFun := k.continuous.comp (((unitInterval.continuous_symm.comp continuous_fst).mul (hs.comp continuous_snd)).prodMk (σ.continuous.comp continuous_snd))
      map_zero_left := fun y => by simp only [unitInterval.symm_zero, one_mul]; rfl
      map_one_left := fun y => by simp only [unitInterval.symm_one, zero_mul]; exact k0 _
      prop' := fun t y hy => by
        change k (unitInterval.symm t * s y, σ y) = k (s y, σ y)
        rw [sA y hy, mul_zero] }
  have g1 : ∀ (g : G) t y, H₁ (t, g • y) = g • H₁ (t, y) := fun g t y => by
    change k (t * s (g • y), g • y) = g • k (t * s y, y); rw [sg', hk]
  have g2 : ∀ (g : G) t y, H₂ (t, g • y) = g • H₂ (t, y) := fun g t y => by
    change l ⟨sg (t, s (g • y), g • y), _⟩ = g • l ⟨sg (t, s y, y), _⟩
    rw [← hl]
    congr 1; refine Subtype.ext ?_
    change (1 - (t : ℝ)) • (k (s (g • y), g • y)).1 + (t : ℝ) • (k (s (g • y), σ (g • y))).1 = g • ((1 - (t : ℝ)) • (k (s y, y)).1 + (t : ℝ) • (k (s y, σ y)).1)
    rw [sg', hσ, hk, hk, smul_add, smul_comm g, smul_comm g]; rfl
  have g3 : ∀ (g : G) t y, H₃ (t, g • y) = g • H₃ (t, y) := fun g t y => by
    change k (unitInterval.symm t * s (g • y), σ (g • y)) = g • k (unitInterval.symm t * s y, σ y); rw [sg', hσ, hk]
  obtain ⟨L, hL⟩ := glue H₁ H₂ g1 g2
  obtain ⟨N, hN⟩ := glue L H₃ hL g3
  exact ⟨⟨fun p => N p, N.continuous⟩, fun y => N.map_zero_left y, fun y => N.map_one_left y, fun t y hy => N.eq_fst t hy, hN⟩

/-- `j` embeds `A` as a closed `G`-stable subset of `Y` that is a strong deformation retract through `G`-maps -/
def Core (G : Type) [Group G] {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y] [MulAction G A] [MulAction G Y] : Prop :=
  ∃ j : C(A, Y), IsClosedEmbedding j ∧ (∀ (g : G) a, j (g • a) = g • j a) ∧ ∃ σ : C(Y, Y), (∀ y, σ y ∈ range j) ∧ IsSDR G (range j) σ

/-- the transport of the last statement along a homeomorphism, perhaps with a twist of the group -/
theorem Core.move {A Y Y' : Type} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace Y'] [MulAction G Y] [MulAction G Y'] (a1 a2 : MulAction G A) (τ : G → G)
    (h : ∀ g x, a2.smul g x = a1.smul (τ g) x) (e : Y ≃ₜ Y') (he : ∀ g y, e (τ g • y) = g • e y) (hC : @Core G _ A Y _ _ a1 _) : @Core G _ A Y' _ _ a2 _ := by
  obtain ⟨j, j1, j2, σ, s1, H, h0, h1, h2, h3⟩ := hC
  have e' : ∀ g y, e.symm (g • y) = τ g • e.symm y := fun g y => e.injective (by rw [he, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])
  let j' : C(A, Y') := ⟨fun a => e (j a), e.continuous.comp j.continuous⟩
  have hr : ∀ y, y ∈ range j' ↔ e.symm y ∈ range j := fun y => by
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, (e.symm_apply_apply _).symm⟩
    · rintro ⟨a, ha⟩; exact ⟨a, by change e (j a) = y; rw [ha, e.apply_symm_apply]⟩
  refine ⟨j', e.isClosedEmbedding.comp j1, fun g a => ?_, ⟨fun y => e (σ (e.symm y)), e.continuous.comp (σ.continuous.comp e.symm.continuous)⟩, fun y => (hr _).2 ?_,
    ⟨fun p => e (H (p.1, e.symm p.2)), e.continuous.comp (H.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩, fun y => ?_, fun y => ?_, fun t y hy => ?_, fun g t y => ?_⟩
  · change e (j (a2.smul g a)) = _
    rw [h]; exact (congrArg e (j2 (τ g) a)).trans (he g _)
  · change e.symm (e (σ (e.symm y))) ∈ _
    rw [e.symm_apply_apply]; exact s1 _
  · change e (H (0, e.symm y)) = y
    rw [h0, e.apply_symm_apply]
  · exact congrArg e (h1 _)
  · change e (H (t, e.symm y)) = y
    rw [h2 t _ ((hr y).1 hy), e.apply_symm_apply]
  · change e (H (t, e.symm (g • y))) = g • e (H (t, e.symm y))
    rw [e', h3, he]
end MilnorFibres.StrongRetraction
