/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Tool36.Main
public import Library.ParkingComplex.Tool37.Main

@[expose] public section

/-!
# Three theorems on certificates of fans

HAND PROOF. A certificate of a fan is a list of conditions: a complex, facets with independent rays and with as many elements as the dimension,
exactly one neighbour facet at each wall and on the other side of the wall, and one general point in exactly one cone. Two earlier files use a copy of
this definition with the same fields. This file proves, by reference to those files, the three statements that later files take as hypotheses: a
general point lies in exactly one maximal cone; each point lies in a maximal cone; and the two together give a complete fan.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F78.FanPlug

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster RidgeReflection)

open HXT63 (ClusterPairwise BaseAdjacent)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Transport

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

def toT36 {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (h : F76.FanCert E ρ Φ) : HXT36.FanCert E ρ Φ :=
  ⟨h.complex, h.card_eq, h.indep, h.mem, h.closed, h.sep, h.p, h.p_mem, h.p_generic, h.cover⟩

def toT37 {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (h : F76.FanCert E ρ Φ) : HXT37.FanCert E ρ Φ :=
  ⟨h.complex, h.card_eq, h.indep, h.mem, h.closed, h.sep, h.p, h.p_mem, h.p_generic, h.cover⟩

end Transport

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem fanCert_plug : T36ExistsUniqueCone ∧ T36ExistsCone ∧ T37IsCompleteFanOfFanCert := by
  refine ⟨?_, ?_, ?_⟩
  · intro U _ _ ι _ E _ ρ Φ h
    exact HXT36.existsUnique_cone (toT36 h)
  · intro U _ _ ι _ E _ ρ Φ h
    exact HXT36.exists_cone (toT36 h)
  · intro U _ _ ι _ E _ ρ Φ h hN1 hcov hCI
    exact HXT37.isCompleteFan_of_fanCert (toT37 h) hN1 hcov hCI

end Glue

end F78.FanPlug
