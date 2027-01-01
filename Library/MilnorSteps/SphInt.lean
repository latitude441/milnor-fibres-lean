/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorSteps.TendInfty

@[expose] public section

/-!
# The top homology of a sphere and of a one-point compactification

HAND PROOF. (1) `sph_int`: for `k ≠ 0` the group `H_k(S^k; ℤ)` is free and finitely generated of rank 1, by the known rank of the homology of a sphere, so it is isomorphic to `ℤ`. (2) `one_int`: if `E` is a real normed space of dimension `k ≠ 0`, its one-point compactification is homeomorphic to `S^k` (stereographic projection), and a homeomorphism
induces an isomorphism in homology. (3) `gen_unit`: let `A ≅ ℤ` and let `f : A → A` be additive and bijective. In `ℤ` the map is the multiplication by the image `g(1)` of 1. It is onto, so `n g(1) = 1` for some `n`, and `g(1) = ±1`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLTOP

open Topology OnePoint Set Filter N3LAT

theorem sph_int (k : ℕ) (hk : k ≠ 0) : Nonempty (Hh k (TopCat.sphere.{0} k) ≃+ ℤ) := by
  have h1 : Module.Free ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.sphere.{0} k)) := inferInstance
  have h2 : Module.Finite ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.sphere.{0} k)) := inferInstance
  have h3 : Module.finrank ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.sphere.{0} k)) = 1 := by
    rw [ModuleCat.finrank_singularHomology_sphere]
    simp [hk]
  exact ⟨((LinearEquiv.ofFinrankEq _ ℤ (h3.trans (Module.finrank_self ℤ).symm)).toAddEquiv : _ ≃+ ℤ)⟩

/-- the homology of the one-point compactification of a real space of dimension `k` -/
theorem one_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (hE : Module.finrank ℝ E = k) (hk : k ≠ 0) : Nonempty (Hh k (OnePoint E) ≃+ ℤ) := by
  obtain ⟨e⟩ := sph_int k hk
  let a : OnePoint E ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := onePointEquivSphereOfFinrankEq (by rw [hE, Fintype.card_fin])
  have hq : Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = Module.finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin (k + 1)))) := by simp
  let b := TauCeti.sphereHomeomorphOfFinrankEq hq
  let c : OnePoint E ≃ₜ TopCat.sphere.{0} k := (a.trans b).trans (TauCeti.diskBoundaryHomeomorph (k + 1)).symm
  exact ⟨(AddEquiv.ofBijective (hh k c.toHomotopyEquiv.toFun) (hh_equiv k c.toHomotopyEquiv)).trans e⟩

/-- a bijective additive map of a group that is isomorphic to `ℤ` sends the generator to a generator -/
theorem gen_unit {A : Type} [AddCommGroup A] (e : A ≃+ ℤ) (f : A →+ A) (hf : Function.Bijective f) : e (f (e.symm 1)) = 1 ∨ e (f (e.symm 1)) = -1 := by
  let g : ℤ →+ ℤ := (e.toAddMonoidHom.comp f).comp e.symm.toAddMonoidHom
  have hg : Function.Surjective g := e.surjective.comp (hf.2.comp e.symm.surjective)
  obtain ⟨n, hn⟩ := hg 1
  have h1 : g n = n * g 1 := by
    have := map_zsmul g n 1
    simpa using this
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one n (by
    have h2 : n * g 1 = 1 := h1.symm.trans hn
    rw [mul_comm]; exact h2))

end PLTOP
