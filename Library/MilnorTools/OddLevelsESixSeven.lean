/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DiffConst
public import Library.MilnorTools.PLeIP

@[expose] public section

/-!
# Odd levels in the types `E₆` and `E₇`

HAND PROOF. For a Coxeter matrix `M`, `ODDEQ M` says: for each odd `m ≥ 3` and each invariant form `f` of degree `D = m h + 2` whose only critical point is `0`, the complex and the level `{f = 1}` are equivariantly homotopy equivalent for `W × ℤ/D`. The theorem
`Fr1Norm.odde67_clean` proves this for `E₆` and `E₇` from two inputs: the cancellation theorem of Jacobinski, and the extension of equivariant maps over the fixed planes. The second input is the theorem `oddplanes`. So only the first one stays as a hypothesis. `odde6` and `odde7`
are the two halves.

FIDELITY. This is a support file. It states no printed result of the paper.  The theorem of Jacobinski is a named hypothesis (`N3CANC.JacobinskiSFC`) and is not proved here.
-/

set_option autoImplicit false

namespace Fr1Pr

open Fr1Eich Fr1G3

/-- **ODDEQ for `E₆` and `E₇`** from Jacobinski's theorem (cited) only -/
theorem odde67 (hJac : N3CANC.JacobinskiSFC.{0}) : ODDEQ CoxeterMatrix.E₆ ∧ ODDEQ CoxeterMatrix.E₇ := Fr1Norm.odde67_clean hJac oddplanes

theorem odde6 (hJac : N3CANC.JacobinskiSFC.{0}) : ODDEQ CoxeterMatrix.E₆ := (odde67 hJac).1

theorem odde7 (hJac : N3CANC.JacobinskiSFC.{0}) : ODDEQ CoxeterMatrix.E₇ := (odde67 hJac).2

end Fr1Pr
