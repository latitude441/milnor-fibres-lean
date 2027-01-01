/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: PaperLib (github.com/google-deepmind/formal-papers), commit 91adefe6, file PaperLib/AlgebraicGeometry/SingularityTheory/MilnorAlgebra.lean.
module

public import Mathlib

@[expose] public section

section

namespace RingTheory
section CommRing
variable {k A σ : Type*} [CommRing k] [CommRing A] [Algebra k A]
/-- The Jacobian ideal $J_D(f) = (D_i f : i \in \sigma) \subseteq A$ of $f \in A$. -/
def jacobianIdeal (D : σ → Derivation k A A) (f : A) : Ideal A :=
  Ideal.span (Set.range fun i ↦ D i f)

/-- Definitional unfolding of `jacobianIdeal`. -/
theorem jacobianIdeal_def (D : σ → Derivation k A A) (f : A) :
    jacobianIdeal D f = Ideal.span (Set.range fun i ↦ D i f) := by rfl

/-- Every partial derivative $D_i f$ lies in the Jacobian ideal $J_D(f)$. -/
@[simp] theorem derivation_mem_jacobianIdeal (D : σ → Derivation k A A) (f : A) (i : σ) :
    D i f ∈ jacobianIdeal D f := Ideal.subset_span ⟨i, rfl⟩

/-- Containment of $J_D(f)$ in an ideal $I$ holds iff every $D_i f \in I$. -/
@[grind =] theorem jacobianIdeal_le_iff {D : σ → Derivation k A A} {f : A} {I : Ideal A} :
    jacobianIdeal D f ≤ I ↔ ∀ i, D i f ∈ I := by
  rw [jacobianIdeal, Ideal.span_le, Set.range_subset_iff]; rfl

/-- The Milnor algebra $M_D(f) = A / J_D(f)$ of $f \in A$ with respect to $D$. -/
def MilnorAlgebra (D : σ → Derivation k A A) (f : A) : Type _ := A ⧸ jacobianIdeal D f

/-- Commutative ring structure on `MilnorAlgebra D f`. -/
instance instCommRingMilnorAlgebra (D : σ → Derivation k A A) (f : A) :
    CommRing (MilnorAlgebra D f) := inferInstanceAs (CommRing (A ⧸ jacobianIdeal D f))

/-- Base $k$-algebra structure on `MilnorAlgebra D f`. -/
instance instAlgebraMilnorAlgebra (D : σ → Derivation k A A) (f : A) :
    Algebra k (MilnorAlgebra D f) := inferInstanceAs (Algebra k (A ⧸ jacobianIdeal D f))

/-- The canonical $k$-algebra quotient map $A \twoheadrightarrow M_D(f)$. -/
def mkMilnor (D : σ → Derivation k A A) (f : A) : A →ₐ[k] MilnorAlgebra D f :=
  Ideal.Quotient.mkₐ k (jacobianIdeal D f)

/-- Surjectivity of the quotient map `mkMilnor D f`. -/
theorem mkMilnor_surjective (D : σ → Derivation k A A) (f : A) :
    Function.Surjective (mkMilnor D f) := Ideal.Quotient.mk_surjective

/-- Vanishing of `mkMilnor D f a` is equivalent to membership in $J_D(f)$. -/
@[simp, grind =] theorem mkMilnor_eq_zero_iff {D : σ → Derivation k A A} {f a : A} :
    mkMilnor D f a = 0 ↔ a ∈ jacobianIdeal D f := Ideal.Quotient.eq_zero_iff_mem

/-- Extensionality for $k$-algebra homomorphisms out of `MilnorAlgebra D f`. -/
@[ext] theorem milnorAlgebra_algHom_ext {B : Type*} [Semiring B] [Algebra k B]
    {D : σ → Derivation k A A} {f : A} {φ ψ : MilnorAlgebra D f →ₐ[k] B}
    (h : φ.comp (mkMilnor D f) = ψ.comp (mkMilnor D f)) : φ = ψ :=
  AlgHom.ext fun x ↦ by obtain ⟨a, rfl⟩ := mkMilnor_surjective D f x; exact AlgHom.congr_fun h a

/-- Universal property lifting a $k$-algebra map $A \to B$ killing every $D_i f$ to $M_D(f)$. -/
def liftMilnor {B : Type*} [CommRing B] [Algebra k B] (D : σ → Derivation k A A) (f : A)
    (φ : A →ₐ[k] B) (hφ : ∀ i, φ (D i f) = 0) : MilnorAlgebra D f →ₐ[k] B :=
  Ideal.Quotient.liftₐ (jacobianIdeal D f) φ fun _ ha ↦
    (jacobianIdeal_le_iff (I := RingHom.ker φ.toRingHom)).mpr hφ ha

/-- Evaluation of `liftMilnor` on quotient classes `mkMilnor D f a`. -/
@[simp, grind =] theorem liftMilnor_mkMilnor {B : Type*} [CommRing B] [Algebra k B]
    (D : σ → Derivation k A A) (f : A) (φ : A →ₐ[k] B) (hφ : ∀ i, φ (D i f) = 0) (a : A) :
    liftMilnor D f φ hφ (mkMilnor D f a) = φ a := by rfl

end CommRing

section Field
variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A]
/-- The Milnor number $\mu_D(f) = \mathrm{length}_k\, M_D(f) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def milnorNumber (D : σ → Derivation k A A) (f : A) : ℕ∞ :=
  Module.length k (MilnorAlgebra D f)

/-- Predicate asserting that $f \in A$ has finite Milnor number $\mu_D(f) < \infty$. -/
def HasFiniteMilnorNumber (D : σ → Derivation k A A) (f : A) : Prop := milnorNumber D f < ⊤

/-- Over a field $k$, $\mu_D(f) < \infty$ iff $M_D(f)$ is finite-dimensional over $k$. -/
theorem milnorNumber_lt_top_iff (D : σ → Derivation k A A) (f : A) :
    milnorNumber D f < ⊤ ↔ Module.Finite k (MilnorAlgebra D f) := by
  rw [milnorNumber, lt_top_iff_ne_top, Module.length_ne_top_iff,
    isFiniteLength_iff_isNoetherian_isArtinian]
  refine ⟨fun h ↦ ?_, fun _ ↦ ⟨inferInstance, inferInstance⟩⟩
  have := h.1; infer_instance

/-- Over a field $k$, `HasFiniteMilnorNumber D f` iff $M_D(f)$ is finite-dimensional over $k$. -/
@[grind =] theorem hasFiniteMilnorNumber_iff_finite (D : σ → Derivation k A A) (f : A) :
    HasFiniteMilnorNumber D f ↔ Module.Finite k (MilnorAlgebra D f) :=
  milnorNumber_lt_top_iff D f

end Field

section LocalNakayama
variable {k A σ : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
  [Module.Finite k (IsLocalRing.ResidueField A)]
variable [IsNoetherianRing A]

end LocalNakayama
end RingTheory

namespace MvPolynomial
section CommRing
variable {k σ : Type*} [CommRing k]
/-- Coordinate Jacobian ideal $J_f$ in $k[z_i]$. -/
noncomputable abbrev jacobianIdeal (f : MvPolynomial σ k) : Ideal (MvPolynomial σ k) :=
  RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) f

/-- Polynomial Milnor algebra $M_{\mathrm{poly}}(f) = k[z_i] / J_f$. -/
abbrev MilnorAlgebra (f : MvPolynomial σ k) : Type _ :=
  RingTheory.MilnorAlgebra (MvPolynomial.pderiv (R := k)) f

/-- Canonical quotient map $k[z_i] \twoheadrightarrow M_{\mathrm{poly}}(f)$. -/
noncomputable abbrev mkMilnor (f : MvPolynomial σ k) : MvPolynomial σ k →ₐ[k] MilnorAlgebra f :=
  RingTheory.mkMilnor (MvPolynomial.pderiv (R := k)) f

end CommRing

section Field
variable {k σ : Type*} [Field k]

/-- Predicate asserting $\mu_{\mathrm{poly}}(f) < \infty$. -/
abbrev HasFiniteMilnorNumber (f : MvPolynomial σ k) : Prop :=
  RingTheory.HasFiniteMilnorNumber (MvPolynomial.pderiv (R := k)) f

end Field

end MvPolynomial

namespace MvPowerSeries
section CommRing
variable {k σ : Type*} [CommRing k]

end CommRing

section FieldLocal
variable {k σ : Type*} [Field k]

/-- Over a field $k$, the maximal ideal of $k\llbracket z_i \rrbracket$ is the kernel of
`constantCoeff`. -/
theorem maximalIdeal_eq_ker_constantCoeff :
    IsLocalRing.maximalIdeal (MvPowerSeries σ k) =
      RingHom.ker (constantCoeff (σ := σ) (R := k)) := by
  ext φ; simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]

end FieldLocal

end MvPowerSeries

