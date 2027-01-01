/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step74.Basic
public import Library.ParkingComplex.Step74.Def
public import Library.ParkingComplex.Step74.Equivar
public import Library.ParkingComplex.Step74.Fan
public import Library.ParkingComplex.Step74.Disch
public import Library.ParkingComplex.Step71.Main
public import Library.ParkingComplex.Step74.RowFaces
public import Library.ParkingComplex.Step74.RowAtoms
public import Library.ParkingComplex.Step74.RowIso
public import Library.ParkingComplex.Step74.SphPerm
public import Library.ParkingComplex.Step74.Sph

@[expose] public section

/-!
# The doubled complex and its trace: collected statements

HAND PROOF. This file collects results of the files of this folder; each proof is one reference. The fixed space of `σ_w` has the dimension `dim ker(w
- 1) + dim ker(w + 1)`. The two theorems on fans that are used as hypotheses hold. The faces of the doubled complex inside one copy are the faces of
the parking complex (`xi_half_faces`). `xi_trace`: if the doubled complex is a complete fan and `T_w` is a symmetry of it, then the orbit complex is a
complete fan in the fixed space of `σ_w`, and its parts in the two copies are the orbit complexes of `S w` and `S R w`. `exists_perm_xiT`: a
permutation of all the vertices exists that agrees with `T_w` on the complex.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F74

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] XiVtx.linearOrder

section Core1

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem finrank_fixSigma (cs : CoxeterSystem M W) (w : W) :
    Module.finrank ℝ (fixSigma cs w) = F71.eDim cs w := by
  exact Def.finrank_fixSigma cs w

end Core1

theorem traceFan : TraceFan := by
  exact Disch.traceFan

theorem fanSphere : FanSphere := by
  exact Disch.fanSphere

section Core2

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xi_half_faces (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) (b : Bool)
    (s : Finset (CPFVtx B)) : s.image (XiVtx.mk b) ∈ Xi cs χ ω k ↔ s ∈ cpf cs χ := by
  exact RowFaces.xi_half_faces cs χ ω k hU1 b s

theorem xi_trace (hTr : TraceFan) (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) (hXI : XIAt cs χ ω k)
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) (w : W)
    (hSym : XiSymAt cs χ ω k w)
    (π : XiVtx B ≃ XiVtx B) (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) :
    IsCompleteFan (fixSigma cs w) (orbitSum (xiRay χ k)) (orbitC (Xi cs χ ω k) π) ∧
      TraceIsRowAt cs χ ω k w π := by
  exact ⟨Fan.xi_trace_fan hTr cs χ ω k hk hXI w hSym π hπ, RowIso.traceIsRowAt cs χ ω k hU1 w π hπ⟩

theorem exists_perm_xiT (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) (hSym : XiSymAt cs χ ω k w) :
    ∃ π : XiVtx B ≃ XiVtx B, ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v := by
  exact SphPerm.exists_perm_xiT cs χ ω k w hSym

end Core2

end F74
