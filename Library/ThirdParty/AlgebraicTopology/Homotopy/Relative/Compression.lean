/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.Homotopy.Relative.Basic
public import Library.ThirdParty.Topology.Homotopy.Cube.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Homotopy/Relative/Compression.lean). -/

public section

universe u v

open Set

open scoped unitInterval Topology Topology.Homotopy

namespace TauCeti

variable {N : Type v} {X : BasedTopPair.{u}}

namespace RelGenLoop

/-- A relative cube of the based pair `(X, A, a₀)` is a map of pairs
`(I × I^N, ∂(I × I^N)) → (X, A)`. -/
theorem mapsTo_prodBoundary {p : C(I × (I^N), X.pair.fst)} (hp : p ∈ RelGenLoop N X) :
    MapsTo p (Cube.prodBoundary N) (range X.pair.map) := by
  rintro ⟨s, t⟩ hz
  rcases Cube.mem_prodBoundary_iff.1 hz with (hs | hs) | ht
  · obtain rfl : s = 0 := hs
    exact (mem_iff.1 hp).1 t
  · exact ⟨_, ((mem_iff.1 hp).2 s t (.inl hs)).symm⟩
  · exact ⟨_, ((mem_iff.1 hp).2 s t (.inr ht)).symm⟩

/-- A homotopy through relative cubes is a homotopy through maps of pairs
`(I × I^N, ∂(I × I^N)) → (X, A)`. -/
theorem Homotopic.homotopicWith {p q : RelGenLoop N X} (h : Homotopic p q) :
    (p : C(I × (I^N), X.pair.fst)).HomotopicWith q
      fun f ↦ MapsTo f (Cube.prodBoundary N) (range X.pair.map) := by
  obtain ⟨F⟩ := homotopic_iff.1 h
  exact ⟨{ toHomotopy := F.toHomotopy, prop' := fun t ↦ mapsTo_prodBoundary (F.prop t) }⟩

/-- Relative cubes that are homotopic relative to the boundary of the cube `I × I^N` are
homotopic through relative cubes. -/
theorem Homotopic.of_homotopicRel {p q : RelGenLoop N X}
    (h : (p : C(I × (I^N), X.pair.fst)).HomotopicRel q (Cube.prodBoundary N)) :
    Homotopic p q :=
  homotopic_iff.2 <| Nonempty.map (fun F =>
    { toHomotopy := F.toHomotopy
      prop' r := by
        refine mem_iff.2 ⟨fun t => ?_, fun s t hst => ?_⟩
        · simpa [F.eq_fst r (Cube.mk_zero_mem_prodBoundary t)] using apply_zero_mem_range p t
        · simpa [F.eq_fst r (Cube.mk_mem_prodBoundary hst)] using (mem_iff.1 p.property).2 s t hst
            }) h

/-- A relative cube that is homotopic, relative to the boundary of the cube `I × I^N`, to a map
with values in `A` is homotopic through relative cubes to the constant cube. -/
theorem homotopic_const_of_homotopicRel {p : RelGenLoop N X} {q : C(I × (I^N), X.pair.fst)}
    (h : (p : C(I × (I^N), X.pair.fst)).HomotopicRel q (Cube.prodBoundary N))
    (hq : ∀ y, q y ∈ range X.pair.map) :
    Homotopic p const := by
  obtain ⟨q', rfl⟩ : ∃ q' : RelGenLoop N X, (q' : C(I × (I^N), X.pair.fst)) = q :=
    ⟨mk q (fun _ => hq _) fun s t hst =>
      (h.fst_eq_snd (Cube.mk_mem_prodBoundary hst)).symm.trans
        ((mem_iff.1 p.property).2 s t hst), coe_mk _ _ _⟩
  exact (Homotopic.of_homotopicRel h).trans (homotopic_const_of_mem_range q' hq)

section Sweep

variable {p : RelGenLoop N X}
  (F : (p : C(I × (I^N), X.pair.fst)).HomotopyWith const.val (· ∈ RelGenLoop N X))

/-- The face in `A` swept out by a homotopy `F` through relative cubes from `p` to the constant
cube, as a map of `I × I^N` with the time of `F` as its first coordinate. -/
private noncomputable def sweepFace : C(I × (I^N), X.pair.fst) :=
  ⟨fun y => F (y.1, (0, y.2)), by fun_prop⟩

private theorem sweepFace_mem_range (y : I × (I^N)) : sweepFace F y ∈ range X.pair.map := by
  simpa [sweepFace] using (mem_iff.1 (F.prop y.1)).1 y.2

/-- The point of the `(u, s)`-square visited at time `y` along the `w`-th segment from the origin.
At `w = 0` this is `(0, y)`, at `w = 1` it is `(y, 0)`, and at `y = 1` it lies on the edge `u = 1`
or `s = 1`, where `F` is constant at the basepoint. -/
private noncomputable def sweep (w y : I) : I × I :=
  (projIcc 0 1 zero_le_one (min 1 (2 * (w : ℝ)) * y),
    projIcc 0 1 zero_le_one (min 1 (2 * (1 - (w : ℝ))) * y))

private theorem continuous_sweep : Continuous fun y : I × I => sweep y.1 y.2 := by
  unfold sweep
  fun_prop

private theorem sweep_zero (y : I) : sweep 0 y = (0, y) := by
  ext <;> simp [sweep]

private theorem sweep_one (y : I) : sweep 1 y = (y, 0) := by
  ext <;> simp [sweep]

private theorem sweep_apply_zero (w : I) : sweep w 0 = (0, 0) := by
  ext <;> simp [sweep]

private theorem sweep_apply_one (w : I) : (sweep w 1).1 = 1 ∨ (sweep w 1).2 = 1 := by
  simp only [sweep, Set.Icc.coe_one, mul_one, projIcc_eq_one]
  rcases le_total (w : ℝ) (1 / 2) with hw | hw
  · exact Or.inr (le_min le_rfl (by linarith))
  · exact Or.inl (le_min le_rfl (by linarith))

/-- Sweeping the path of `F` is a homotopy relative to the boundary of the cube from `p` to the
face swept out in `A`. -/
private theorem homotopicRel_sweepFace :
    (p : C(I × (I^N), X.pair.fst)).HomotopicRel (sweepFace F) (Cube.prodBoundary N) := by
  have hs : Continuous fun y : I × (I × (I^N)) => sweep y.1 y.2.1 :=
    continuous_sweep.comp (f := fun y : I × (I × (I^N)) => (y.1, y.2.1)) (by fun_prop)
  refine ⟨{ toFun y := F ((sweep y.1 y.2.1).1, ((sweep y.1 y.2.1).2, y.2.2))
            continuous_toFun := F.continuous.comp ((continuous_fst.comp hs).prodMk
              ((continuous_snd.comp hs).prodMk (by fun_prop)))
            map_zero_left y := by simp [sweep_zero]
            map_one_left y := by simp [sweep_one, sweepFace]
            prop' w y hy := ?_ }⟩
  obtain ⟨s, t⟩ := y
  rw [ContinuousMap.coe_mk, coe_coe]
  dsimp only
  simp only [Cube.mem_prodBoundary_iff] at hy
  rcases hy with (rfl | rfl) | ht
  · rw [sweep_apply_zero, F.apply_zero, coe_coe]
  · rw [apply_one p]
    rcases sweep_apply_one w with h₁ | h₁
    · rw [h₁, F.apply_one, coe_coe, const_apply]
    · rw [h₁]
      simpa using (mem_iff.1 (F.prop _)).2 1 t (Or.inl rfl)
  · rw [apply_of_mem_boundary p s ht]
    simpa using (mem_iff.1 (F.prop _)).2 _ t (Or.inr ht)

end Sweep

/-- A relative cube that is homotopic through relative cubes to the constant cube is homotopic,
relative to the boundary of the cube `I × I^N`, to a map with values in `A`. -/
theorem exists_homotopicRel_of_homotopic_const {p : RelGenLoop N X} (h : Homotopic p const) :
    ∃ q : C(I × (I^N), X.pair.fst),
      (p : C(I × (I^N), X.pair.fst)).HomotopicRel q (Cube.prodBoundary N) ∧
      ∀ y, q y ∈ range X.pair.map :=
  let ⟨F⟩ := homotopic_iff.1 h
  ⟨sweepFace F, homotopicRel_sweepFace F, sweepFace_mem_range F⟩

end RelGenLoop

namespace RelHomotopyGroup

/-- **The compression criterion** (Hatcher, Section 4.1). A relative cube represents the
distinguished class of `π_{n+1}(X, A, a₀)` exactly when it is homotopic, relative to the boundary
of the cube `I × I^N`, to a map with values in `A`. -/
theorem mk_eq_default_iff {p : RelGenLoop N X} :
    mk p = default ↔
      ∃ q : C(I × (I^N), X.pair.fst),
        (p : C(I × (I^N), X.pair.fst)).HomotopicRel q (Cube.prodBoundary N) ∧
        ∀ y, q y ∈ range X.pair.map := by
  rw [default_eq, mk_eq_mk]
  exact ⟨RelGenLoop.exists_homotopicRel_of_homotopic_const,
    fun ⟨_, h, hq⟩ => RelGenLoop.homotopic_const_of_homotopicRel h hq⟩

/-- The relative homotopy set `π_{n+1}(X, A, a₀)` is trivial exactly when every relative cube is
homotopic, relative to the boundary of the cube `I × I^N`, to a map with values in `A`. -/
theorem subsingleton_iff :
    Subsingleton (RelHomotopyGroup N X) ↔
      ∀ p : RelGenLoop N X, ∃ q : C(I × (I^N), X.pair.fst),
        (p : C(I × (I^N), X.pair.fst)).HomotopicRel q (Cube.prodBoundary N) ∧
        ∀ y, q y ∈ range X.pair.map := by
  refine ⟨fun _ p => mk_eq_default_iff.1 (Subsingleton.elim _ _), fun h => ⟨fun a b => ?_⟩⟩
  obtain ⟨p, rfl⟩ := mk_surjective a
  obtain ⟨q, rfl⟩ := mk_surjective b
  rw [mk_eq_default_iff.2 (h p), mk_eq_default_iff.2 (h q)]

end RelHomotopyGroup

end TauCeti
