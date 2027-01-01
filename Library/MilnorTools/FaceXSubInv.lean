/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MemGammaM

@[expose] public section

namespace P1OD3

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def yM [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) (a : B →₀ ℝ) : B →₀ ℝ :=
  if b then -TWU.lamV χ (F49.tauC χ true a) else TWU.lamV χ a

/-- The WALL ROOT `r^y_C(a)`: a positive root orthogonal to `y(b)` for every `b ∈ C`, `b ≠ a` (chosen; unique by
Section 2.3). -/
noncomputable def wallR {α : Type*} (cs : CoxeterSystem M W) (y : α → B →₀ ℝ) (C : Finset α) (k : α) : B →₀ ℝ :=
  Classical.epsilon fun r : B →₀ ℝ =>
    r ∈ positiveRoots cs ∧ ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (y a) = 0

open Classical in
/-- The SIGN `e^y_C(a) ∈ {1, -1}`: the sign of `(r^y_C(a), y(a))`, which is not `0`. -/
noncomputable def wallSign {α : Type*} (cs : CoxeterSystem M W) (y : α → B →₀ ℝ) (C : Finset α) (k : α) : ℤ :=
  if 0 < F16.CoxeterMatrix.geometricForm M (wallR cs y C k) (y k) then 1 else -1

/-- `Φ^{y,+}_f`: the positive roots orthogonal to `y(a)` for all `a ∈ f`. -/
def PhiY (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {r | r ∈ positiveRoots cs ∧ ∀ a ∈ f, F16.CoxeterMatrix.geometricForm M r (y a) = 0}

/-- `Π^y_f`: the simple roots of `Φ^{y,+}_f`, the elements that are not a nonnegative combination of other elements. -/
def PiY (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {r | r ∈ PhiY cs y f ∧ ¬ ∃ (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ),
      (↑s : Set (B →₀ ℝ)) ⊆ PhiY cs y f \ {r} ∧ (∀ x ∈ s, 0 ≤ c x) ∧ r = ∑ x ∈ s, c x • x}

/-- The `h`-polynomial `h(X; q) = Σ_φ q^{|φ|} (1 - q)^{n - |φ|}`, the sum over all faces `φ` (proof of Proposition 3.6). -/
noncomputable def hX {V : Type*} (K : Finset (Finset V)) (n : ℕ) : Polynomial ℤ :=
  ∑ φ ∈ K, Polynomial.X ^ φ.card * (1 - Polynomial.X) ^ (n - φ.card)

end Defs

end P1OD3
