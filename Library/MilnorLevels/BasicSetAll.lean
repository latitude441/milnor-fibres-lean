/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restrict.Lin

@[expose] public section

/-!
# A finite intersection of basic sets is basic

HAND PROOF. A basic set is given by finitely many polynomial equations and strict inequalities with rational coefficients. For finitely many basic sets put all the conditions together. The proof is the lemma `PT4.GConv.basic_all`.

FIDELITY. This is a support file; it states no printed result.
-/

open Module MvPolynomial

namespace PT4.Rfl

open PT4.G (Basic)

section

variable {G I : Type} [Group G] [Finite G] [Fintype I] {s : I → G} {d : (I → I → ℝ) × (G → I → ℝ)}

theorem bas_all {ν κ : Type} [Finite κ] {P : κ → (ν → ℝ) → Prop} (h : ∀ k, Basic {x | P k x}) : Basic {x | ∀ k, P k x} := PT4.GConv.basic_all h

end

end PT4.Rfl
