/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.ComplexReflection.Groups
public import Library.MilnorBase.ComplexReflection.GroupsForParking
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength

@[expose] public section

/-!
# Parking spaces from the duality

HAND PROOF. The structure `ParkingSpaces` lists the statements. Let the degrees and the codegrees of `W` satisfy the duality
`d_i + d*_i = h`, and let `c` have an eigenvector on no mirror for a primitive `h`-th root of unity. Such an eigenvector has
a trivial stabilizer (`regFor_iff_mirror`), and `c` satisfies the condition of the main theorem, that is, it is a product
of `n` reflections (`coxC_of_duality`). Each clause is then a theorem on complex reflection groups that is quoted: the
existence of `c` (`exists_regular`), its conjugacy class (`regular_conj`), its reflection length (`rlen_c`), the parking
functions (`reflection_main`) and the chains (`reflection_lattice`). The number of all parking functions is the number of
fixed points for the empty set of conditions, for which the space is `V`; so it is `(k h + 1)^n`.

FIDELITY. The file collects, in one structure, the statements of Theorem 3.1 and of Corollary 7.6 (the number of
factorizations of `c` into `n` reflections is `n! h^n/|W|`) of the paper "The exact range of the Strong Parking Conjecture
for real reflection groups". Here `k = m + 1`.
-/

open MvPolynomial Module Matrix

namespace ComplexParking

namespace WellGen

variable {n : ℕ}

/-- `c` is regular for `ρ`: it has an eigenvector of eigenvalue `ρ` on the mirror of no reflection of `W` -/
def IsRegEl {W : Subgroup (GL (Fin n) ℂ)} (c : W) (ρ : ℂ) : Prop :=
  ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = ρ • v

/-- **the statement**: factorizations and parking spaces of `W`, with the number `h`. The words are those of `reflection_main` and `reflection_lattice`; the element `c` is only assumed to be regular -/
structure ParkingSpaces (W : Subgroup (GL (Fin n) ℂ)) (h : ℕ) : Prop where
  /-- for each primitive `h`-th root of unity `ρ` some `c` in `W` is regular for `ρ` -/
  regular : ∀ ρ : ℂ, IsPrimitiveRoot ρ h → ∃ c : W, IsRegEl c ρ
  /-- two such elements are conjugate in `W` -/
  conj : ∀ ρ : ℂ, IsPrimitiveRoot ρ h → ∀ c c' : W, IsRegEl c ρ → IsRegEl c' ρ → ∃ w : W, c' = w * c * w⁻¹
  /-- `c` is a product of `n` reflections and of no fewer -/
  length : ∀ ρ : ℂ, IsPrimitiveRoot ρ h → ∀ c : W, IsRegEl c ρ → rlen c = n
  /-- the number of the factorizations of `c` into `n` reflections is `n! h^n / |W|` -/
  count : ∀ ρ : ℂ, IsPrimitiveRoot ρ h → ∀ c : W, IsRegEl c ρ →
    Set.ncard {t : Fin n → W | (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c} * Nat.card W = n.factorial * h ^ n
  /-- the braid group has one orbit on them -/
  orbit : ∀ ρ : ℂ, IsPrimitiveRoot ρ h → ∀ c : W, IsRegEl c ρ → ∀ t t' : Fin n → W, (∀ i, IsRefl (t i)) → (List.ofFn t).prod = c →
    (∀ i, IsRefl (t' i)) → (List.ofFn t').prod = c → BraidEq (List.ofFn t) (List.ofFn t')
  /-- the reflections of each of them generate `W` -/
  generate : ∀ ρ : ℂ, IsPrimitiveRoot ρ h → ∀ c : W, IsRegEl c ρ → ∀ t : Fin n → W, (∀ i, IsRefl (t i)) → (List.ofFn t).prod = c →
    Subgroup.closure (Set.range t) = ⊤
  /-- for `p` in `[1, c]` the reflections below `p` generate the pointwise stabilizer of `Fix p`; those of each shortest factorization of `p` generate it already -/
  parabolic : ∀ ρ : ℂ, IsPrimitiveRoot ρ h → ∀ c : W, IsRegEl c ρ → ∀ p ∈ NCpart c,
    (∀ g : W, g ∈ Subgroup.closure {t : W | IsRefl t ∧ absLe t p} ↔ ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) ∧
    ∀ (k : ℕ) (t : Fin k → W), (∀ i, IsRefl (t i)) → (List.ofFn t).prod = p → (k : ℕ∞) = rlen p →
      ∀ g : W, g ∈ Subgroup.closure (Set.range t) ↔ ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y
  /-- on `[1, c]` the absolute order is the reversed inclusion of the fixed spaces, and `Fix` is injective -/
  order : ∀ ρ : ℂ, IsPrimitiveRoot ρ h → ∀ c : W, IsRegEl c ρ → ∀ p ∈ NCpart c, ∀ q ∈ NCpart c,
    (absLe p q ↔ ∀ y : Fin n → ℂ, mat q *ᵥ y = y → mat p *ᵥ y = y) ∧ ((∀ y : Fin n → ℂ, mat q *ᵥ y = y ↔ mat p *ᵥ y = y) → p = q)
  /-- the parking functions (tuples) are the chains of cosets, with the action of `W` -/
  chains : ∀ ρ : ℂ, IsPrimitiveRoot ρ h → ∀ c : W, IsRegEl c ρ → ∀ k : ℕ, 0 < k → Set.BijOn (toChain (k := k)) (LPark c k) (ChainPark c k) ∧
    ∀ (w : W) (a : Set W × (Fin (k + 1) → W)) (i : Fin k), toChain (Ract w a) i = {g | ∃ t ∈ toChain a i, g = w * t}
  /-- for `k = m + 1` and a primitive root of unity `ω` of order `k h` some `c` is regular for `ω^(-k)` -/
  regular' : ∀ m : ℕ, ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → ∃ c : W, IsRegEl c (ω ^ (m + 1))⁻¹
  /-- a homogeneous `W`-map of degree `k h + 1` with the only zero 0 and simple fixed points exists -/
  good : ∀ m : ℕ, ∃ θ, IsGoodMap W ((m + 1) * h + 1) θ
  /-- the fixed points of EACH such map are the `k`-noncrossing parking functions, with the action of `W` and of the cyclic generator -/
  parking : ∀ m : ℕ, ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → ∀ c : W, IsRegEl c (ω ^ (m + 1))⁻¹ → ∀ θ, IsGoodMap W ((m + 1) * h + 1) θ →
    ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ) (LPark c (m + 1)) ∧
      (∀ w : W, ∀ x ∈ VT θ, mat w *ᵥ x ∈ VT θ ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
      (∀ x ∈ VT θ, ω • x ∈ VT θ ∧ Φ (ω • x) = Rgen c (Φ x))
  /-- each set of pairs `(w, j)` fixes exactly `(k h + 1)^d` parking functions, `d = dim {x : ω^j w x = x for each pair}` -/
  fixed : ∀ m : ℕ, ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → ∀ c : W, IsRegEl c (ω ^ (m + 1))⁻¹ → ∀ G : Set (W × ℕ),
    Set.ncard {a | a ∈ LPark c (m + 1) ∧ ∀ g ∈ G, Ract g.1 ((Rgen c)^[g.2] a) = a} =
      ((m + 1) * h + 1) ^ finrank ℂ (Efix ((fun g : W × ℕ => (g.1, (g.2 : ℤ))) '' G) ω)
  /-- there are `(k h + 1)^n` parking functions -/
  card : ∀ m : ℕ, ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → ∀ c : W, IsRegEl c (ω ^ (m + 1))⁻¹ → Set.ncard (LPark c (m + 1)) = ((m + 1) * h + 1) ^ n

variable {W : Subgroup (GL (Fin n) ℂ)}

theorem regFor (hW : IsCRG W) (c : W) (ρ : ℂ) : IsRegFor W c ρ ↔ IsRegEl c ρ := by
  obtain ⟨f, d, θ, ds, hf, hθ⟩ := exists_basic hW.toIsFinIrr hW.gen
  exact regFor_iff_mirror hW.finite ⟨f, d, θ, ds, hf, hθ⟩ c ρ

/-- under the duality each regular element for a primitive `h`-th root of unity has condition (C) -/
theorem isCox_of_regEl (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {c : W} (hc : IsRegEl c ρ) : IsCox W h ρ c :=
  (coxC_of_duality hW.toIsFinIrr hD hρ ((regFor hW c ρ).mpr hc)).toIsCox hW

theorem fixed_empty (ω : ℂ) : finrank ℂ (Efix ((fun g : W × ℕ => (g.1, (g.2 : ℤ))) '' (∅ : Set (W × ℕ))) ω) = n := by
  have h1 : Efix ((fun g : W × ℕ => (g.1, (g.2 : ℤ))) '' (∅ : Set (W × ℕ))) ω = ⊤ := by
    refine top_le_iff.mp fun x _ => ?_
    rw [Set.image_empty]
    intro g hg; exact absurd hg (Set.notMem_empty g)
  rw [h1, finrank_top]; simp

/-- **the duality alone gives the full statement**, for every finite irreducible complex reflection group that is not trivial. No cited theorem -/
theorem parkingSpaces_of_duality (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) : ParkingSpaces W h := by
  have hI := hW.toIsFinIrr
  have hh := duality_pos hI hD
  have hC : ∀ ρ : ℂ, IsPrimitiveRoot ρ h → ∀ c : W, IsRegEl c ρ → IsCox W h ρ c := fun ρ hρ c hc => isCox_of_regEl hW hD hρ hc
  have hR : ∀ ρ : ℂ, IsPrimitiveRoot ρ h → ∃ c : W, IsRegEl c ρ := fun ρ hρ => by
    obtain ⟨c, hc⟩ := exists_regular hI hD hρ
    exact ⟨c, (regFor hW c ρ).mp hc⟩
  have hω : ∀ m : ℕ, ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → IsPrimitiveRoot (ω ^ (m + 1))⁻¹ h := fun m ω hω =>
    (hω.pow (by positivity) rfl).inv
  refine ⟨hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ρ hρ c c' hc hc' => regular_conj hI hD hρ ((regFor hW c ρ).mpr hc) ((regFor hW c' ρ).mpr hc')
  · exact fun ρ hρ c hc => ((hC ρ hρ c hc).toCoxC hW).rlen_c hI hh
  · exact fun ρ hρ c hc => (reflection_main hW hh (hC ρ hρ c hc)).1
  · exact fun ρ hρ c hc => (reflection_main hW hh (hC ρ hρ c hc)).2.1
  · exact fun ρ hρ c hc => (reflection_main hW hh (hC ρ hρ c hc)).2.2.1
  · exact fun ρ hρ c hc => (reflection_lattice hW hh (hC ρ hρ c hc)).1
  · exact fun ρ hρ c hc => (reflection_lattice hW hh (hC ρ hρ c hc)).2.1
  · exact fun ρ hρ c hc => (reflection_lattice hW hh (hC ρ hρ c hc)).2.2
  · exact fun m ω h1 => hR _ (hω m ω h1)
  · intro m
    have h1 := Complex.isPrimitiveRoot_exp ((m + 1) * h) (by positivity)
    obtain ⟨c, hc⟩ := hR _ (hω m _ h1)
    exact ((reflection_main hW hh (hC _ (hω m _ h1) c hc)).2.2.2 m _ h1 rfl).1
  · exact fun m ω h1 c hc => ((reflection_main hW hh (hC _ (hω m ω h1) c hc)).2.2.2 m ω h1 rfl).2.1
  · exact fun m ω h1 c hc => ((reflection_main hW hh (hC _ (hω m ω h1) c hc)).2.2.2 m ω h1 rfl).2.2
  · intro m ω h1 c hc
    have h2 := ((reflection_main hW hh (hC _ (hω m ω h1) c hc)).2.2.2 m ω h1 rfl).2.2 ∅
    rw [fixed_empty] at h2
    rw [← h2]; congr 1; ext a
    exact ⟨fun h => ⟨h, fun g hg => absurd hg (Set.notMem_empty g)⟩, fun h => h.1⟩

end WellGen

end ComplexParking
