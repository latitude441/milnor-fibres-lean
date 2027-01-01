/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.EqOfClusterPairings
public import Library.MilnorTools.SingletonComplement
public import Library.MilnorTools.LinearApplyEqSum
public import Library.MilnorTools.ReflectedSecondLabel

@[expose] public section

namespace P6L43B

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The link map on a top cochain `φ`: the sum over the facets `(D, z)` of the coordinate of `φ` on `o[D, z]` times `LK(D, z)`. -/
noncomputable def Phi [Finite W] (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (φ : Finset (CPFVtx B) → ℤ)
    (s : Finset (CPFVtx B)) : ℤ :=
  letI : Fintype W := Fintype.ofFinite W
  ∑ D ∈ P6V.clusters χ, ∑ z : W, (o D * P6V.osign χ D z * φ (P6V.cfacet χ D z)) * P6V.LKc χ o D z s

/-- The coboundary of a cochain `ψ` on the ridges, evaluated on a face `s`. -/
noncomputable def cob (ψ : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)) : ℤ :=
  ∑ v ∈ s, F1.sign s v * ψ (s.erase v)

/-- The sign of the re-sorting of the vertices of `s` under the vertex map `g`. -/
noncomputable def vsign (g : CPFVtx B → CPFVtx B) (s : Finset (CPFVtx B)) : ℤ :=
  (-1) ^ ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)).card

/-- The degree of `F ∈ {S, SR}`: `(-1)` to the number of nodes of the colour of `F` (`S`: `true`; `SR`: `false`). -/
noncomputable def degF (χ : Bicolouring cs) (F : F16.Refl) : ℤ :=
  (-1) ^ (Finset.univ.filter fun j => χ.colour j = (match F with | .S => true | .SR => false)).card

end P6L43B
