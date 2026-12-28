/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Library.ThirdParty.Algebra.Homology.ModuleCat.Basic
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Library.ThirdParty.LinearAlgebra.Graded.LinearMap

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/ModuleCat/QuasiIso.lean). -/

public section

open CategoryTheory

namespace HomologicalComplex

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat R) c}

/-- **Surjectivity on homology for complexes of modules, on elements.** A chain map `φ` of
complexes of modules induces an epimorphism on degree-`n` homology exactly when every degree-`n`
cycle `y` of `L` is `φ x + d b` for a cycle `x` of `K`. Here `p = c.prev n` and `m = c.next n`. -/
theorem moduleCat_epi_homologyMap_iff (φ : K ⟶ L) {n p m : ι} (hp : c.prev n = p)
    (hm : c.next n = m) :
    Epi (homologyMap φ n) ↔
      ∀ y : L.X n, L.d n m y = 0 →
        ∃ x : K.X n, K.d n m x = 0 ∧ ∃ b : L.X p, L.d p n b = y - φ.f n x := by
  have hmap (x : K.X n) (hx : K.d n m x = 0) :
      homologyMap φ n (K.homologyπ n (K.moduleCatCyclesMk x m hm hx)) =
        L.homologyπ n (L.moduleCatCyclesMk (φ.f n x) m hm
          (by rw [Hom.comm_apply, hx, map_zero])) :=
    homologyMap_homologyπ_moduleCatCyclesMk φ x m hm hx
  rw [ModuleCat.epi_iff_surjective]
  constructor
  · intro hsurj y hy
    obtain ⟨z, hz⟩ := hsurj (L.homologyπ n (L.moduleCatCyclesMk y m hm hy))
    obtain ⟨x, hx, rfl⟩ := K.exists_homologyπ_moduleCatCyclesMk_eq m hm z
    have hyx : L.d n m (y - φ.f n x) = 0 := by
      rw [map_sub, hy, Hom.comm_apply, hx, map_zero, sub_zero]
    refine ⟨x, hx, ?_⟩
    have hsub : L.moduleCatCyclesMk (y - φ.f n x) m hm hyx =
        L.moduleCatCyclesMk y m hm hy - L.moduleCatCyclesMk (φ.f n x) m hm
          (by rw [Hom.comm_apply, hx, map_zero]) :=
      L.moduleCat_iCycles_injective n (by simp only [map_sub, iCycles_moduleCatCyclesMk])
    obtain ⟨b, hb⟩ := (L.moduleCat_homologyπ_eq_zero_iff hp
      (L.moduleCatCyclesMk (y - φ.f n x) m hm hyx)).1
      (by rw [hsub, map_sub, ← hmap x hx, hz, sub_self])
    refine ⟨b, ?_⟩
    rw [← moduleCat_iCycles_toCycles_apply, hb, iCycles_moduleCatCyclesMk]
  · intro hsurj z
    obtain ⟨y, hy, rfl⟩ := L.exists_homologyπ_moduleCatCyclesMk_eq m hm z
    obtain ⟨x, hx, b, hb⟩ := hsurj y hy
    refine ⟨K.homologyπ n (K.moduleCatCyclesMk x m hm hx), ?_⟩
    rw [hmap]
    exact L.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d (-b) (by
      rw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk, map_neg, hb, neg_sub])

/-- **Quasi-isomorphisms of complexes of modules, on elements.** A chain map `φ` of complexes of
modules is a quasi-isomorphism in degree `n` exactly when every degree-`n` cycle `y` of `L` is
`φ x + d b` for a cycle `x` of `K`, and every degree-`n` cycle `x` of `K` whose image `φ x` is a
boundary is itself a boundary. Here `p = c.prev n` and `m = c.next n`. -/
theorem moduleCat_quasiIsoAt_iff (φ : K ⟶ L) {n p m : ι} (hp : c.prev n = p)
    (hm : c.next n = m) :
    QuasiIsoAt φ n ↔
      (∀ y : L.X n, L.d n m y = 0 →
        ∃ x : K.X n, K.d n m x = 0 ∧ ∃ b : L.X p, L.d p n b = y - φ.f n x) ∧
      (∀ x : K.X n, K.d n m x = 0 → ∀ b : L.X p, L.d p n b = φ.f n x →
        ∃ a : K.X p, K.d p n a = x) := by
  have hzero {M : HomologicalComplex (ModuleCat R) c} (x : M.X n) (hx : M.d n m x = 0) :
      M.homologyπ n (M.moduleCatCyclesMk x m hm hx) = 0 ↔ ∃ b : M.X p, M.d p n b = x := by
    rw [M.moduleCat_homologyπ_eq_zero_iff hp]
    refine exists_congr fun b ↦ ?_
    rw [← (M.moduleCat_iCycles_injective n).eq_iff, iCycles_moduleCatCyclesMk,
      moduleCat_iCycles_toCycles_apply]
  have hmap (x : K.X n) (hx : K.d n m x = 0) :
      homologyMap φ n (K.homologyπ n (K.moduleCatCyclesMk x m hm hx)) =
        L.homologyπ n (L.moduleCatCyclesMk (φ.f n x) m hm
          (by rw [Hom.comm_apply, hx, map_zero])) :=
    homologyMap_homologyπ_moduleCatCyclesMk φ x m hm hx
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective,
    ← moduleCat_epi_homologyMap_iff φ hp hm, ModuleCat.epi_iff_surjective]
  refine and_comm.trans (and_congr Iff.rfl ⟨fun hinj x hx b hb ↦ ?_, fun hinj ↦ ?_⟩)
  · exact (hzero x hx).1 (hinj ((hmap x hx).trans
      (((hzero _ _).2 ⟨b, hb⟩).trans (map_zero _).symm)))
  · refine (injective_iff_map_eq_zero (homologyMap φ n).hom).2 fun z hz ↦ ?_
    obtain ⟨x, hx, rfl⟩ := K.exists_homologyπ_moduleCatCyclesMk_eq m hm z
    have hz' : homologyMap φ n (K.homologyπ n (K.moduleCatCyclesMk x m hm hx)) = 0 := hz
    rw [hmap, hzero] at hz'
    obtain ⟨b, hb⟩ := hz'
    exact (hzero x hx).2 (hinj x hx b hb)

end HomologicalComplex
