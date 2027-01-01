/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.MemAtomsRefl
public import Mathlib
public import Library.ParkingComplex.Step1.Basic
public import Library.MilnorTools.ShellOfKey
public import Library.MilnorTools.RangeTopEqBot
public import Library.MilnorTools.RankOfShelling

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The trace on a lattice and on its rational space

HAND PROOF. Let `L` be a finitely generated free abelian group, `V` a rational vector space and `i : L → V` an injective additive map such that each `y ∈ V` has a multiple `d y` with `d ≥ 1` in `i(L)`. Let `g` be an endomorphism of `L`
and `q` a linear endomorphism of `V` with `q ∘ i = i ∘ g`. Then `tr(g) = tr(q)` (`trace_from_lattice`). The three conditions say that `V` is the localization of `L` at the nonzero integers. So the image under `i` of a `ℤ`-basis of `L` is a `ℚ`-basis
of `V`. The matrix of `q` in this basis is the matrix of `g` in the basis of `L`, because `q ∘ i = i ∘ g`. The two traces are the sums of the same diagonal entries.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXP4THIVAux

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section ChangeOfScalars

private theorem trace_from_lattice {L V : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    [AddCommGroup V] [Module ℚ V] (i : L →ₗ[ℤ] V) (hi : Function.Injective i)
    (hd : ∀ y : V, ∃ (d : ℕ) (x : L), 0 < d ∧ (d : ℚ) • y = i x)
    (g : L →ₗ[ℤ] L) (q : V →ₗ[ℚ] V) (hq : ∀ x, q (i x) = i (g x)) :
    (LinearMap.trace ℤ L g : ℚ) = LinearMap.trace ℚ V q := by
  classical
  let S := nonZeroDivisors ℤ
  let _ : IsLocalizedModule S i :=
    { map_units := fun s => (isLocalizedModule_id S V ℚ).map_units s
      surj := by
        intro y
        obtain ⟨d, x, hpos, hx⟩ := hd y
        have hn : (d : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
        refine ⟨(x, ⟨(d : ℤ), mem_nonZeroDivisors_of_ne_zero hn⟩), ?_⟩
        simpa [Submonoid.smul_def, Nat.cast_smul_eq_nsmul] using hx
      exists_of_eq := fun h => ⟨1, congrArg _ (hi h)⟩ }
  let b := Module.finBasis ℤ L
  rw [LinearMap.trace_eq_matrix_trace ℤ b, LinearMap.trace_eq_matrix_trace ℚ (b.ofIsLocalizedModule ℚ S i)]
  simp [Matrix.trace, LinearMap.toMatrix_apply, hq, Module.Basis.ofIsLocalizedModule_repr_apply]

end ChangeOfScalars

end HXP4THIVAux
