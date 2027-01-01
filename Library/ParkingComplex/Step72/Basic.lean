/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormB

@[expose] public section

namespace F72

open F1 F16

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def prodOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (b : Bool) : W :=
  (J.filter (fun i => χ.colour i = b)).noncommProd cs.simple
    (fun i hi j hj _ => χ.comm i j
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm))

noncomputable def rhoLev [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B) : B →₀ ℝ :=
  if χ.colour i = true then simpleRoot i
  else F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i)

end Defs

end F72
