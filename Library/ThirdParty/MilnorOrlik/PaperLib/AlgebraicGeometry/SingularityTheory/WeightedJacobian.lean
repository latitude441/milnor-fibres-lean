/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Changed copy (W. J. Cahill, 2026-12-30), Apache-2.0: only the declarations that the theorem of Milnor and Orlik needs, adapted to the pinned Mathlib. Source: PaperLib (github.com/google-deepmind/formal-papers), commit 91adefe6, file PaperLib/AlgebraicGeometry/SingularityTheory/WeightedJacobian.lean.
module

public import Mathlib
public import Library.ThirdParty.MilnorOrlik.PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra

@[expose] public section

section

open scoped DirectSum

namespace MvPolynomial

section WeightedPiece

variable {k σ M : Type*} [CommRing k] [AddCommMonoid M]

/-- The weighted degree-$m$ piece $R(f)_m \subseteq M_{\mathrm{poly}}(f)$ of the polynomial Milnor
algebra of $f$, defined as the image of weighted-homogeneous polynomials of degree $m$ under the
quotient projection $k[X_i] \twoheadrightarrow M_{\mathrm{poly}}(f)$. -/
noncomputable def weightedJacobianPiece (w : σ → M) (f : MvPolynomial σ k) (m : M) :
    Submodule k (MilnorAlgebra f) :=
  Submodule.map (mkMilnor f).toLinearMap (weightedHomogeneousSubmodule k w m)

theorem weightedJacobianPiece_def (w : σ → M) (f : MvPolynomial σ k) (m : M) :
    weightedJacobianPiece w f m =
      Submodule.map (mkMilnor f).toLinearMap (weightedHomogeneousSubmodule k w m) := by
  rfl

@[simp, grind =]
theorem mem_weightedJacobianPiece_iff {w : σ → M} {f : MvPolynomial σ k} {m : M}
    {x : MilnorAlgebra f} :
    x ∈ weightedJacobianPiece w f m ↔ ∃ p, p.IsWeightedHomogeneous w m ∧ mkMilnor f p = x := by
  simp [weightedJacobianPiece]

/-- The residue class of a weighted-homogeneous polynomial of degree $m$ belongs to $R(f)_m$. -/
theorem mkMilnor_mem_weightedJacobianPiece {w : σ → M} {f p : MvPolynomial σ k} {m : M}
    (hp : p.IsWeightedHomogeneous w m) :
    mkMilnor f p ∈ weightedJacobianPiece w f m :=
  mem_weightedJacobianPiece_iff.mpr ⟨p, hp, rfl⟩

/-- When $\sigma$ is finite and all integer weights are positive, each weighted graded piece
$R(f)_m$ is a finitely generated $k$-module. -/
theorem finite_weightedJacobianPiece [Finite σ] {w : σ → ℕ} (hw : ∀ i, w i ≠ 0)
    (f : MvPolynomial σ k) (m : ℕ) :
    Module.Finite k (weightedJacobianPiece w f m) := by
  rw [Module.Finite.iff_fg, weightedJacobianPiece_def]
  exact (weightedHomogeneousSubmodule_fg k w hw m).map _

end WeightedPiece

section WeightedPieceFinrank

variable {k σ M : Type*} [Field k] [AddCommMonoid M]

end WeightedPieceFinrank

section ModularVanishing

variable {k σ : Type*} [CommRing k]

/-- If $X_j^b \in J_f$ and $d_j \ge b$, then every scalar multiple of $X^d$ lies in $J_f$. -/
theorem monomial_mem_jacobianIdeal_of_X_pow_mem {f : MvPolynomial σ k} {j : σ} {b : ℕ}
    (hX : (X j : MvPolynomial σ k) ^ b ∈ jacobianIdeal f) {d : σ →₀ ℕ} (hd : b ≤ d j) (c : k) :
    monomial d c ∈ jacobianIdeal f := by
  classical
  have hle : Finsupp.single j b ≤ d := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simpa using hd
    · simp [Ne.symm hij]
  have hmul : monomial d c =
      monomial (d - Finsupp.single j b) c * (X j : MvPolynomial σ k) ^ b := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
  rw [hmul]
  exact Ideal.mul_mem_left _ _ hX

end ModularVanishing

section WeightedHomogeneousJacobian

variable {k σ : Type*} [CommRing k]

/-- If $f$ is weighted homogeneous of $\mathbb{N}$-degree $D < w_i$, then $\partial_{X_i} f = 0$. -/
theorem pderiv_eq_zero_of_lt_weight {w : σ → ℕ} {D : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w D) {i : σ} (hi : D < w i) :
    pderiv i f = 0 := by
  classical
  ext d
  rw [coeff_pderiv]
  change _ = 0
  by_cases hc : f.coeff (d + Finsupp.single i 1) = 0
  · simp [hc]
  · exfalso
    have hwt := hf hc
    rw [map_add, Finsupp.weight_single, one_smul] at hwt
    omega

/-- Every coordinate partial derivative of a weighted-homogeneous polynomial of $\mathbb{N}$-degree
$D$ is weighted homogeneous of degree $D - w_i$ (and vanishes when $D < w_i$). -/
theorem IsWeightedHomogeneous.pderiv_nat {w : σ → ℕ} {D : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w D) (i : σ) :
    (pderiv i f).IsWeightedHomogeneous w (D - w i) := by
  by_cases hle : w i ≤ D
  · exact hf.pderiv (Nat.sub_add_cancel hle)
  · rw [pderiv_eq_zero_of_lt_weight hf (Nat.lt_of_not_ge hle)]
    exact isWeightedHomogeneous_zero k w (D - w i)

/-- **Homogeneity of the Jacobian ideal**: if $f$ is weighted homogeneous of $\mathbb{N}$-degree
$D$, then $P \in J_f$ if and only if every weighted-homogeneous component of $P$ belongs to
$J_f$. -/
theorem mem_jacobianIdeal_iff_weightedHomogeneousComponent_mem {w : σ → ℕ} {D : ℕ}
    {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w D) (P : MvPolynomial σ k) :
    P ∈ jacobianIdeal f ↔ ∀ m : ℕ, weightedHomogeneousComponent w m P ∈ jacobianIdeal f := by
  let _ := MvPolynomial.weightedGradedAlgebra k w
  have hhom : (jacobianIdeal f).IsHomogeneous (weightedHomogeneousSubmodule k w) := by
    rw [show jacobianIdeal f = Ideal.span (Set.range fun i ↦ pderiv i f) from
      RingTheory.jacobianIdeal_def _ f]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨D - w i, hf.pderiv_nat i⟩
  exact MvPolynomial.mem_iff_weightedHomogeneousComponent_mem k w hhom P

/-- Each weighted-homogeneous component of a polynomial in the Jacobian ideal of a
weighted-homogeneous polynomial lies in the Jacobian ideal. -/
theorem weightedHomogeneousComponent_mem_jacobianIdeal_of_mem {w : σ → ℕ} {D : ℕ}
    {f P : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w D) (hP : P ∈ jacobianIdeal f)
    (m : ℕ) :
    weightedHomogeneousComponent w m P ∈ jacobianIdeal f :=
  (mem_jacobianIdeal_iff_weightedHomogeneousComponent_mem hf P).mp hP m

end WeightedHomogeneousJacobian

section BrieskornPhamWeighted

variable {k σ : Type*} [Field k] [Fintype σ]

end BrieskornPhamWeighted

section EvalZeroOn

variable {k σ : Type*} [CommSemiring k]

end EvalZeroOn

section SteenbrinkRestriction

variable {k σ τ M M' : Type*} [CommRing k] [AddCommMonoid M] [AddCommMonoid M']

end SteenbrinkRestriction

section SteenbrinkFinrank

variable {k σ τ M M' : Type*} [Field k] [AddCommMonoid M] [AddCommMonoid M']

end SteenbrinkFinrank

section DiagonalAutomorphisms

variable {k σ M : Type*} [CommRing k] [AddCommMonoid M]

end DiagonalAutomorphisms

section EigenspaceDecomposition

variable {k σ M : Type*} [Field k] [AddCommMonoid M]

end EigenspaceDecomposition

end MvPolynomial
