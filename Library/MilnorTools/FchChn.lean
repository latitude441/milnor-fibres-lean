/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DqShiftLinear
public import Library.MilnorTools.IsCoord

@[expose] public section

/-!
# The statements on chains of simple objects, from their four inputs

HAND PROOF. There are two forms of a chain between two families of objects of the derived category
of a quiver: the relation `FCh`, and the relation `Chn`, which also records a number at each step.
`fch_chn` shows that one exists if and only if the other does, by induction on the chain. With it
`g4_skel` rewrites the two inputs `G4a` and `G4b` into the form that the general theorem
`unitProof_G5_DQ` needs: the subobjects reached by chains are exactly those with the closure
property of `G4`. The theorems `skel_G5a`, `skel_G5b` and `skel_G5c` are the three parts of that
general theorem, written again with the relation `Chn`.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. The conclusions are conditional: `K3b`, `G2a`, `G4a` and `G4b` are hypotheses of the
theorems here and are not proved in this file.
-/

namespace HEARTS

open CategoryTheory SMCD VIII10C.DG

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem fch_chn {P : (B → DQ B) → Prop} {Y Z : B → DQ B} : FCh P Y Z ↔ ∃ φ, SKEL.Chn P Y Z φ := by
  constructor
  · intro h; induction h with
    | base h => exact ⟨_, .refl h⟩
    | step k _ a b ih => obtain ⟨φ, h⟩ := ih; exact ⟨_, .step h a b⟩
  · rintro ⟨φ, h⟩; induction h with
    | refl h => exact .base h
    | step _ a b ih => exact .step _ ih a b

theorem g4_skel (h4a : SKEL.G4a B) (h4b : SKEL.G4b B) (S : B → DQ B) (hS : ∀ i, IsSimpleAt i (S i)) : G4 S := by
  refine fun Y hY => ⟨(h4a S hS Y hY).subset ?_, fun U h1 h2 h3 => ?_⟩
  · rintro U ⟨Z, c, rfl⟩
    obtain ⟨φ, c⟩ := fch_chn.1 c
    exact ⟨Z, φ, c, rfl⟩
  · obtain ⟨Z, φ, c, h⟩ := h4b S hS Y hY U h1 h2 h3
    exact ⟨Z, fch_chn.2 ⟨φ, c⟩, h⟩

theorem g5_all (hK : SKEL.K3b B) (h2 : SKEL.G2a B) (h4a : SKEL.G4a B) (h4b : SKEL.G4b B) (S : B → DQ B) (hS : ∀ i, IsSimpleAt i (S i)) : G5a S ∧ G5b S ∧ G5c S :=
  unitProof_G5_DQ B S hS hK.1 (fun Y hY => (h2 S hS Y hY).1) (g4_skel h4a h4b S hS)

/-- **NODE G5 (a)** -/
theorem skel_G5a (hK : SKEL.K3b B) (h2 : SKEL.G2a B) (h4a : SKEL.G4a B) (h4b : SKEL.G4b B) : SKEL.G5a B := by
  intro S hS Y hY m hm U h1 h2' h3 h4
  obtain ⟨Z, c, h⟩ := (g5_all hK h2 h4a h4b S hS).1 Y hY m hm U h1 h2' h3 h4
  obtain ⟨φ, c⟩ := fch_chn.1 c
  exact ⟨Z, φ, c, h⟩

/-- **NODE G5 (b)** -/
theorem skel_G5b (hK : SKEL.K3b B) (h2 : SKEL.G2a B) (h4a : SKEL.G4a B) (h4b : SKEL.G4b B) : SKEL.G5b B := fun S hS => (g5_all hK h2 h4a h4b S hS).2.1

/-- **NODE G5 (c)** -/
theorem skel_G5c (hK : SKEL.K3b B) (h2 : SKEL.G2a B) (h4a : SKEL.G4a B) (h4b : SKEL.G4b B) : SKEL.G5c B := fun S hS => (g5_all hK h2 h4a h4b S hS).2.2

end HEARTS
