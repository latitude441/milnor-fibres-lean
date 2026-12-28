/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Library.ThirdParty.LinearAlgebra.Graded.LinearMap

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/LinearAlgebra/End/LocallyNilpotent.lean). -/

instance p1lvMulEnd_LocNil {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsMulApplyEqComp (Module.End R M) := ⟨fun _ _ _ => rfl⟩

instance p1lvOneEnd_LocNil {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsOneApplyEqSelf (Module.End R M) := ⟨fun _ => rfl⟩

public section

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- A power of `-f` kills a vector exactly when the same power of `f` does, so `-f` is locally
nilpotent exactly when `f` is. -/
@[simp]
theorem Module.End.neg_pow_apply_eq_zero_iff (f : Module.End R M) (n : ℕ) (x : M) :
    ((-f) ^ n) x = 0 ↔ (f ^ n) x = 0 := by
  rcases neg_one_pow_eq_or (Module.End R M) n with h | h <;>
    simp [neg_pow, h]

section Family

namespace Module.End

variable {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The submodule of vectors killed by every composite `f i₁ ∘ ⋯ ∘ f i_d` of `d` members of a
family `f` of endomorphisms (`Module.End.mem_wordKer_iff`). Only `0` is killed by the empty
composite, and `x` is killed by all composites of length `d + 1` exactly when every `f i x` is
killed by all composites of length `d` (`Module.End.mem_wordKer_succ`).
These submodules increase with `d` (`Module.End.monotone_wordKer`). The family is *locally
nilpotent* when they exhaust the module, `⨆ d, wordKer f d = ⊤`: every vector is killed by all
sufficiently long composites (`Module.End.iSup_wordKer_eq_top_iff`). -/
def wordKer (f : ι → Module.End R M) : ℕ → Submodule R M
  | 0 => ⊥
  | d + 1 => ⨅ i, (wordKer f d).comap (f i)

variable (f : ι → Module.End R M)

/-- Only `0` is killed by the empty composite. -/
@[simp]
theorem wordKer_zero : wordKer f 0 = ⊥ :=
  (rfl)

/-- The recursive description of `wordKer f (d + 1)`. -/
theorem wordKer_succ (d : ℕ) : wordKer f (d + 1) = ⨅ i, (wordKer f d).comap (f i) :=
  (rfl)

/-- A vector is killed by all composites of length `d + 1` exactly when its image under every
member of the family is killed by all composites of length `d`. -/
@[simp]
theorem mem_wordKer_succ {d : ℕ} {x : M} : x ∈ wordKer f (d + 1) ↔ ∀ i, f i x ∈ wordKer f d := by
  simp only [wordKer_succ, Submodule.mem_iInf, Submodule.mem_comap]

variable {f} {f' : ι → Module.End R N} {g : M →ₗ[R] N}

end Module.End

end Family
