/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.SimplexSignEq
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorBase.ComplexReflection.Groups
public import Library.ThirdParty.AlgebraicTopology.Singular.Sphere

@[expose] public section

/-!
# Milnor fibres of weighted homogeneous polynomials: the theorems of Milnor and of Milnor and Orlik as statements, and the case of one variable

HAND PROOF. `one_var`: let `g(x) = a x^k` with `a ≠ 0`, `k > 0`, in one variable. Let `z₀^k = 1/a` and let `ζ` be a primitive `k`-th root of 1. The solutions of `g = 1` are the `k` different points `z₀ ζ^i`. The wedge of `k - 1` spheres of dimension 0 has `k` points: the base point and one more for each sphere (`card_wedge0`), because the sphere of dimension 0 has only the two points `1` and `-1` (`sph0`, `south_ne`). Both spaces are finite and discrete. Two such spaces with the same number of points are homeomorphic (`he_disc`), so they are homotopy equivalent.
`hom_zero`: the partial derivatives of a homogeneous polynomial of degree `N ≥ 2` are homogeneous of degree `N - 1 ≥ 1`, so they are 0 at the origin.
`he_iff` and `he_left` say that this notion of homotopy equivalence is that of the library and that it can be moved along a homeomorphism.

FIDELITY. This is a support file. It proves no printed result of a paper. It names two published theorems as statements, not as axioms: `MilnorBouquet` (Milnor 1968, Theorem 6.5 with 7.2 and Lemma 9.4: the fibre is a wedge of spheres, and their number is the length of the ring modulo the partial derivatives) and `MilnorOrlik` (Milnor and Orlik 1970, Theorem 1: the formula for this number by the weights). Both are proved in this library, `WLevel.milnorBouquet` in `Library/PlaneBouquet/Plane.lean` and `CRGFIB.milnorOrlik` in `Library/MilnorTools/MilnorOrlikProved.lean`, and no theorem has one of them as a hypothesis. `milnorNumber` uses the polynomial ring; the difference from the ring of the power series is explained at `MilnorBouquet`.
-/

section

open MvPolynomial Module Matrix Topology

namespace CRGFIB

open PaperIV (SphereWedge HomotopyEquivalent UnitSphere northPole wedgeRelation isWedgePoint)

open NCL.Dat (grad hom_eval)

/-- the fibre `{g = 1}` in `ℂ^m`, with the subspace topology -/
abbrev Fib {m : ℕ} (g : MvPolynomial (Fin m) ℂ) : Type := {x : Fin m → ℂ // eval x g = 1}

/-- the Milnor number: the length of `ℂ[x]` modulo the partial derivatives of `g` -/
noncomputable def milnorNumber {m : ℕ} (g : MvPolynomial (Fin m) ℂ) : ℕ :=
  finrank ℂ (MvPolynomial (Fin m) ℂ ⧸ Ideal.span (Set.range fun i => pderiv i g))

/-- **Milnor 1968, Theorem 6.5 with 7.2, and Lemma 9.4**, as a statement; it is proved in `WLevel.milnorBouquet`. That the number of spheres is the length of a ring:
V. P. Palamodov, Multiplicity of holomorphic mappings, Funct. Anal. Appl. 1 (1967), 218-226. The length in the literature is that of the ring of
convergent power series at 0 modulo the partial derivatives; `milnorNumber` uses the polynomial ring. The two lengths are equal here,
because 0 is the only common zero of the partial derivatives. -/
def MilnorBouquet : Prop :=
  ∀ (m N : ℕ) (w : Fin m → ℕ) (g : MvPolynomial (Fin m) ℂ), 2 ≤ m → (∀ i, 0 < w i) → IsWeightedHomogeneous w g N →
    (∀ x, grad g x = 0 ↔ x = 0) → HomotopyEquivalent (Fib g) (SphereWedge (m - 1) (milnorNumber g))

/-- **Milnor-Orlik 1970, Theorem 1**, as a statement; it is proved in `CRGFIB.milnorOrlik` -/
def MilnorOrlik : Prop :=
  ∀ (m N : ℕ) (w : Fin m → ℕ) (g : MvPolynomial (Fin m) ℂ), 2 ≤ m → (∀ i, 0 < w i) → IsWeightedHomogeneous w g N →
    (∀ x, grad g x = 0 ↔ x = 0) → (milnorNumber g : ℚ) = ∏ i, ((N : ℚ) / w i - 1)

section top

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem he_iff : HomotopyEquivalent X Y ↔ Nonempty (ContinuousMap.HomotopyEquiv X Y) :=
  ⟨fun ⟨f, g, h1, h2⟩ => ⟨⟨f, g, h1, h2⟩⟩, fun ⟨e⟩ => ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩⟩

theorem he_left (e : X ≃ₜ Y) (h : HomotopyEquivalent Y Z) : HomotopyEquivalent X Z := by
  obtain ⟨h⟩ := he_iff.mp h
  exact he_iff.mpr ⟨e.toHomotopyEquiv.trans h⟩

theorem he_disc [DiscreteTopology X] [DiscreteTopology Y] [Finite X] [Finite Y] (h : Nat.card X = Nat.card Y) : HomotopyEquivalent X Y := by
  obtain ⟨e⟩ := Finite.card_eq.mp h
  let e' : X ≃ₜ Y := ⟨e, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  exact he_iff.mpr ⟨e'.toHomotopyEquiv⟩

end top

def south : UnitSphere 0 := ⟨fun _ => -1, by simp⟩

theorem sph0 (x : UnitSphere 0) : x = northPole 0 ∨ x = south := by
  have h := x.2
  rw [Fin.sum_univ_one] at h
  have h0 : (x.1 0 - 1) * (x.1 0 + 1) = 0 := by linear_combination h
  have h' : x.1 0 = 1 ∨ x.1 0 = -1 := by
    rcases mul_eq_zero.mp h0 with h1 | h1
    · left; linarith
    · right; linarith
  rcases h' with h1 | h1
  · left; refine Subtype.ext (funext fun i => ?_)
    have hi : i = 0 := Fin.ext (by have := i.2; simp at this ⊢)
    rw [hi, h1]; simp [northPole]
  · right; refine Subtype.ext (funext fun i => ?_)
    have hi : i = 0 := Fin.ext (by have := i.2; simp at this ⊢)
    rw [hi, h1]; rfl

theorem south_ne : south ≠ northPole 0 := fun h => by
  have h1 := congrFun (congrArg Subtype.val h) 0
  have h2 : (-1 : ℝ) = 1 := by simpa [south, northPole] using h1
  norm_num at h2

instance : Finite (UnitSphere 0) := Finite.of_surjective (fun b : Bool => if b then northPole 0 else south) fun x => by
  rcases sph0 x with h | h
  · exact ⟨true, by simp [h]⟩
  · exact ⟨false, by simp [h]⟩

instance : DiscreteTopology (UnitSphere 0) := Finite.instDiscreteTopology

instance (m : ℕ) : DiscreteTopology (SphereWedge 0 m) :=
  discreteTopology_iff_forall_isOpen.mpr fun s => isOpen_coinduced.mpr (isOpen_discrete _)

theorem card_wedge0 (m : ℕ) : Nat.card (SphereWedge 0 m) = m + 1 := by
  let φ : Option (Fin m) → SphereWedge 0 m := fun o => o.elim (Quotient.mk (wedgeRelation 0 m) (.inr ())) fun i => Quotient.mk (wedgeRelation 0 m) (.inl (i, south))
  have hφ : Function.Bijective φ := by
    constructor
    · intro a b h
      rcases a with _ | a <;> rcases b with _ | b
      · rfl
      · rcases Quotient.exact h with h1 | ⟨-, h1⟩
        · cases h1
        · exact absurd h1 south_ne
      · rcases Quotient.exact h with h1 | ⟨h1, -⟩
        · cases h1
        · exact absurd h1 south_ne
      · rcases Quotient.exact h with h1 | ⟨h1, -⟩
        · have h2 := Sum.inl.inj h1
          rw [(Prod.mk.inj h2).1]
        · exact absurd h1 south_ne
    · intro y
      induction y using Quotient.inductionOn with
      | h y =>
        rcases y with ⟨i, x⟩ | u
        · rcases sph0 x with rfl | rfl
          · exact ⟨none, Quotient.sound (Or.inr ⟨trivial, rfl⟩)⟩
          · exact ⟨some i, rfl⟩
        · exact ⟨none, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ)]
  simp

/-- `{a z^k = 1}` is `k` points, a wedge of `k - 1` spheres of dimension 0 -/
theorem one_var {g : MvPolynomial (Fin 1) ℂ} {a : ℂ} {k : ℕ} (ha : a ≠ 0) (hk : 0 < k) (hg : ∀ x : Fin 1 → ℂ, eval x g = a * x 0 ^ k) :
    HomotopyEquivalent (Fib g) (SphereWedge 0 (k - 1)) := by
  obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ hk
  have hz : z0 ≠ 0 := by rintro rfl; rw [zero_pow hk.ne'] at hz0; exact inv_ne_zero ha hz0.symm
  have hζ := Complex.isPrimitiveRoot_exp k hk.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / k)
  let φ : Fin k → Fib g := fun i => ⟨fun _ => z0 * ζ ^ (i : ℕ), by
    rw [hg, mul_pow, hz0, ← pow_mul, mul_comm (i : ℕ) k, pow_mul, hζ.pow_eq_one, one_pow, mul_one, mul_inv_cancel₀ ha]⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro i j h
      have h1 : z0 * ζ ^ (i : ℕ) = z0 * ζ ^ (j : ℕ) := congrFun (congrArg Subtype.val h) 0
      exact Fin.ext (hζ.pow_inj i.2 j.2 (mul_left_cancel₀ hz h1))
    · intro x
      have h1 := x.2
      rw [hg] at h1
      have h2 : (x.1 0 / z0) ^ k = 1 := by
        rw [div_pow, hz0, div_inv_eq_mul, mul_comm]; exact h1
      have : NeZero k := ⟨hk.ne'⟩
      obtain ⟨i, hi, h3⟩ := hζ.eq_pow_of_pow_eq_one h2
      refine ⟨⟨i, hi⟩, Subtype.ext (funext fun s => ?_)⟩
      rw [Subsingleton.elim s 0]
      change z0 * ζ ^ i = _
      rw [h3, mul_div_cancel₀ _ hz]
  have : Finite (Fib g) := Finite.of_surjective φ hφ.2
  have : Finite (SphereWedge 0 (k - 1)) := Nat.finite_of_card_ne_zero (by rw [card_wedge0]; omega)
  have : DiscreteTopology (Fib g) := Finite.instDiscreteTopology
  refine he_disc ?_
  rw [card_wedge0, ← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

end CRGFIB

end

section

open MvPolynomial Module Matrix Topology

namespace CRGFIB

open PaperIV (SphereWedge HomotopyEquivalent)

open NCL.Dat (grad hom_eval)

variable {n N : ℕ}

theorem hom_zero {g : MvPolynomial (Fin n) ℂ} (hg : g.IsHomogeneous N) (hN : 2 ≤ N) : grad g 0 = 0 := by
  funext s
  have h1 := hom_eval (n := N - 1) (hg.pderiv (i := s)) 0 0
  rw [zero_smul, zero_pow (by omega), zero_mul] at h1
  exact h1

end CRGFIB

end
