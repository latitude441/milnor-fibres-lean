/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step6.Basic

@[expose] public section

namespace F6

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Interfaces

variable (V : Type) [LinearOrder V]

def BdBdProp : Prop :=
  ∀ (K : Finset (Finset V)), (∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) → ∀ (m n k : ℤ) (c : Chains K m),
    bd K n k (bd K m n c) = 0

structure SesFacts : Prop where
  res_ext : ∀ (A B : Finset (Finset V)), A ⊆ B → ∀ (n : ℤ) (a : Chains A n),
    extZero B A n (extZero A B n a) = a
  ext_injective : ∀ (A B : Finset (Finset V)), A ⊆ B → ∀ n : ℤ, Function.Injective (extZero A B n)
  proj_ext : ∀ (A B : Finset (Finset V)) (n : ℤ) (a : Chains A n), relProj B A n (extZero A B n a) = 0
  proj_lift : ∀ (A B : Finset (Finset V)) (n : ℤ) (x : relChains B A n),
    relProj B A n (extZero (B \ A) B n x) = x
  decomp : ∀ (A B : Finset (Finset V)) (n : ℤ) (c : Chains B n),
    c = extZero A B n (extZero B A n c) + extZero (B \ A) B n (relProj B A n c)
  ker_proj : ∀ (A B : Finset (Finset V)) (n : ℤ) (c : Chains B n), relProj B A n c = 0 →
    c = extZero A B n (extZero B A n c)
  relBd_eq : ∀ (A B : Finset (Finset V)) (m n : ℤ) (x : relChains B A m),
    relBd B A m n x = relProj B A n (bd B m n (extZero (B \ A) B m x))
  bd_lift : ∀ (A B : Finset (Finset V)) (m n k : ℤ), n = k → ∀ (x : relChains B A m), relBd B A m k x = 0 →
    bd B m n (extZero (B \ A) B m x) = extZero A B n (connChain B A m n x)

structure LesMapFacts : Prop where
  incl_mk : ∀ (A B : Finset (Finset V)), IsComplex A → A ⊆ B → ∀ (n : ℤ)
    (z : LinearMap.ker (bd A n (n - 1))) (hz : extZero A B n z ∈ LinearMap.ker (bd B n (n - 1))),
    inclHom A B n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨extZero A B n z, hz⟩
  proj_mk : ∀ (A B : Finset (Finset V)), IsComplex A → A ⊆ B → ∀ (n : ℤ)
    (z : LinearMap.ker (bd B n (n - 1))) (hz : relProj B A n z ∈ LinearMap.ker (relBd B A n (n - 1))),
    relProjHom B A n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨relProj B A n z, hz⟩
  conn_spec : ∀ (A B : Finset (Finset V)), IsComplex A → IsComplex B → A ⊆ B → ∀ (m n : ℤ), m = n + 1 →
    (∀ x ∈ LinearMap.ker (relBd B A m (m - 1)),
        connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))) ∧
      ∀ (x : LinearMap.ker (relBd B A m (m - 1)))
        (hx : connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))),
        connHom B A m n (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨connChain B A m n x, hx⟩

def ExactBaseProp : Prop :=
  ∀ (A B : Finset (Finset V)), IsComplex A → IsComplex B → A ⊆ B → ∀ n : ℤ,
    LinearMap.range (connHom B A (n + 1) n) = LinearMap.ker (inclHom A B n)

def ExactTotalProp : Prop :=
  ∀ (A B : Finset (Finset V)), IsComplex A → IsComplex B → A ⊆ B → ∀ n : ℤ,
    LinearMap.range (inclHom A B n) = LinearMap.ker (relProjHom B A n)

def ExactRelProp : Prop :=
  ∀ (A B : Finset (Finset V)), IsComplex A → IsComplex B → A ⊆ B → ∀ n : ℤ,
    LinearMap.range (relProjHom B A n) = LinearMap.ker (connHom B A n (n - 1))

end Interfaces

end F6
