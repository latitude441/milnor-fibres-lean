/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Parking functions, their rotation, and the count from a model

HAND PROOF. (1) The conjugation by `g` carries the reflection in the root `a` to the reflection in `g a`, so the
reflection length is invariant under conjugation.
(2) The rotation is `(C; y_0, …, y_m) ↦ (C y_0⁻¹; y_1, …, y_m, c y_0 c⁻¹)`. For `x = (y_m ⋯ y_0)⁻¹ c` the new `x` is
`y_0 x y_0⁻¹`. So the condition on the coset and the condition on the lengths are kept. The action of `W` on the coset
keeps them also, and it commutes with the rotation.
(3) `nc_of_model`: let `Θ` be a map that commutes with `W` and with a scalar `θ`. Let `Ψ` be an injective map from the
parking functions onto the fixed points of `Θ` that commutes with `W` and carries the rotation to `θ⁻¹`. Let `Θ` have
`(M h + 1)^(dim E)` fixed points on each `Θ`-stable subspace `E`. The parking functions that are fixed by `w` and the
`v`-th power of the rotation correspond to the fixed points of `Θ` in the eigenspace of `w` for `θ^v`. This subspace is
`Θ`-stable, so the hypothesis gives their number.

FIDELITY. This is a support file and it states no printed result of the papers. `NCAll` and `Model` are propositions. The
file proves only that a model gives the count; it does not prove here that a model exists.
-/

set_option linter.unusedSectionVars false

open scoped TensorProduct RealInnerProductSpace

open Module

namespace NCCount

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `g` is the orthogonal reflection in the hyperplane orthogonal to `a`. -/
def IsReflIn (a : V) (g : V ≃ₗᵢ[ℝ] V) : Prop := a ≠ 0 ∧ ∀ x, g x = x - (2 * ⟪a, x⟫ / ⟪a, a⟫) • a

def IsRefl (g : V ≃ₗᵢ[ℝ] V) : Prop := ∃ a, IsReflIn a g

/-- Finite irreducible real reflection group. -/
structure IsFinIrrRefl (W : Subgroup (V ≃ₗᵢ[ℝ] V)) : Prop where
  fin : Finite W
  gen : Subgroup.closure {g | g ∈ W ∧ IsRefl g} = W
  nontriv : Nontrivial V
  irr : ∀ E : Submodule ℝ V, (∀ g ∈ W, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = ⊤

/-- Coxeter element: a product, in some order, of the simple reflections of a simple system of `W`. -/
def IsCoxeterElt (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (c : W) : Prop :=
  ∃ (α : Basis (Fin (finrank ℝ V)) ℝ V) (s : Fin (finrank ℝ V) → W),
    (∀ i, ‖α i‖ = 1) ∧ (∀ i, IsReflIn (α i) (s i : V ≃ₗᵢ[ℝ] V)) ∧
    (∀ i j, i ≠ j → ⟪α i, α j⟫ = -Real.cos (Real.pi / orderOf (s i * s j))) ∧
    Subgroup.closure (Set.range s) = ⊤ ∧ c = (List.ofFn s).prod

variable (W : Subgroup (V ≃ₗᵢ[ℝ] V))

/-- Reflection length. -/
noncomputable def refLen (g : W) : ℕ :=
  sInf {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, IsRefl (t : V ≃ₗᵢ[ℝ] V)) ∧ l.prod = g}

/-- `y_(M-1) ... y_0`. -/
def revProd {G : Type*} [Group G] {M : ℕ} (y : Fin M → G) : G := (List.ofFn y).reverse.prod

/-- The coset `u W_X`, `X = Fix x`. -/
def coset (u x : W) : Set W := {g | ∃ t : W, (∀ v : V, (x : V ≃ₗᵢ[ℝ] V) v = v → (t : V ≃ₗᵢ[ℝ] V) v = v) ∧ g = u * t}

abbrev PreP (M : ℕ) := Set W × (Fin M → W)

/-- Fuss noncrossing parking functions of parameter `M` for the Coxeter element `c`. -/
def Park (c : W) (M : ℕ) : Set (PreP W M) :=
  {a | (∃ u, a.1 = coset W u ((revProd a.2)⁻¹ * c)) ∧
    refLen W ((revProd a.2)⁻¹ * c) + ∑ i, refLen W (a.2 i) = finrank ℝ V}

/-- The rotation. -/
def rho (c : W) {m : ℕ} (a : PreP W (m + 1)) : PreP W (m + 1) :=
  ({g | ∃ t ∈ a.1, g = t * (a.2 0)⁻¹}, Fin.snoc (Fin.tail a.2) (c * a.2 0 * c⁻¹))

/-- The action of `W`. -/
def act (w : W) {M : ℕ} (a : PreP W M) : PreP W M := ({g | ∃ t ∈ a.1, g = w * t}, a.2)

/-- `w` on the complexification. -/
noncomputable def cx (w : W) : End ℂ (ℂ ⊗[ℝ] V) :=
  LinearMap.baseChange ℂ ((w : V ≃ₗᵢ[ℝ] V).toLinearEquiv : V →ₗ[ℝ] V)

/-- `exp(2 π i / (M h))`. -/
noncomputable def theta (M h : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((M : ℂ) * h))

noncomputable def eigenE (c w : W) (M v : ℕ) : Submodule ℂ (ℂ ⊗[ℝ] V) :=
  LinearMap.ker (cx W w - (theta M (orderOf c)) ^ v • (1 : End ℂ (ℂ ⊗[ℝ] V)))

/-- (NC) for `W`, `c` and `M = m + 1`. -/
def NCStatement (c : W) (m : ℕ) : Prop :=
  ∀ (w : W) (v : ℕ), Set.ncard {a | a ∈ Park W c (m + 1) ∧ act W w ((rho W c)^[v] a) = a} =
    ((m + 1) * orderOf c + 1) ^ finrank ℂ (eigenE W c w (m + 1) v)

/-- (NC) for every finite irreducible real reflection group. -/
def NCAll : Prop :=
  ∀ (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (m : ℕ),
    IsFinIrrRefl W → IsCoxeterElt W c → NCStatement W c m

/-- A model for `W`, `c`, `M = m + 1`: the three open premises of the reduction in one sentence (the map `Ψ`, the map `Θ` and
the Bezout count). -/
def Model (c : W) (m : ℕ) : Prop :=
  ∃ (Ψ : PreP W (m + 1) → ℂ ⊗[ℝ] V) (Θ : ℂ ⊗[ℝ] V → ℂ ⊗[ℝ] V),
    Set.InjOn Ψ (Park W c (m + 1)) ∧
    (∀ w, ∀ a ∈ Park W c (m + 1), Ψ (act W w a) = cx W w (Ψ a)) ∧
    (∀ a ∈ Park W c (m + 1), Ψ (rho W c a) = (theta (m + 1) (orderOf c))⁻¹ • Ψ a) ∧
    Ψ '' (Park W c (m + 1)) = {x | Θ x = x} ∧
    (∀ w x, Θ (cx W w x) = cx W w (Θ x)) ∧
    (∀ x, Θ (theta (m + 1) (orderOf c) • x) = theta (m + 1) (orderOf c) • Θ x) ∧
    (∀ E : Submodule ℂ (ℂ ⊗[ℝ] V), (∀ x ∈ E, Θ x ∈ E) →
      Set.ncard {x | x ∈ E ∧ Θ x = x} = ((m + 1) * orderOf c + 1) ^ finrank ℂ E)

def UNIT_NCSTAT : Prop :=
  (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (c : W)
    (m : ℕ),
    (∀ a ∈ Park W c (m + 1), rho W c a ∈ Park W c (m + 1)) ∧
    (∀ (w : W), ∀ a ∈ Park W c (m + 1), act W w a ∈ Park W c (m + 1)) ∧
    (Model W c m → NCStatement W c m)) ∧
  ((∀ (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (m : ℕ),
    IsFinIrrRefl W → IsCoxeterElt W c → Model W c m) → NCAll)

end NCCount

open scoped TensorProduct RealInnerProductSpace

open Module

namespace NCCount

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (W : Subgroup (V ≃ₗᵢ[ℝ] V))

theorem isRefl_conj (g t : V ≃ₗᵢ[ℝ] V) (h : IsRefl t) : IsRefl (g * t * g⁻¹) := by
  obtain ⟨a, ha, hx⟩ := h
  refine ⟨g a, by simpa using ha, fun x => ?_⟩
  have h1 : ⟪g a, x⟫ = ⟪a, g⁻¹ x⟫ := by
    have := g.inner_map_map a (g⁻¹ x)
    rwa [show g (g⁻¹ x) = x from g.apply_symm_apply x] at this
  have h2 : (g * t * g⁻¹) x = g (t (g⁻¹ x)) := rfl
  rw [h2, hx, map_sub, map_smul, h1, g.inner_map_map, show g (g⁻¹ x) = x from g.apply_symm_apply x]

theorem refLen_conj_le (g x : W) : refLen W (g * x * g⁻¹) ≤ refLen W x := by
  unfold refLen
  by_cases hne : {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, IsRefl (t : V ≃ₗᵢ[ℝ] V)) ∧ l.prod = x}.Nonempty
  · obtain ⟨l, hl, ht, hp⟩ := Nat.sInf_mem hne
    refine Nat.sInf_le ⟨l.map (MulAut.conj g), by simpa using hl, ?_, ?_⟩
    · intro t h
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      simpa using isRefl_conj (g : V ≃ₗᵢ[ℝ] V) s (ht s hs)
    · rw [← map_list_prod, hp]; simp
  · have : {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, IsRefl (t : V ≃ₗᵢ[ℝ] V)) ∧ l.prod = g * x * g⁻¹} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro k ⟨l, hl, ht, hp⟩
      refine hne ⟨k, l.map (MulAut.conj g⁻¹), by simpa using hl, ?_, ?_⟩
      · intro t h
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
        simpa using isRefl_conj ((g⁻¹ : W) : V ≃ₗᵢ[ℝ] V) s (ht s hs)
      · rw [← map_list_prod, hp]; simp [mul_assoc]
    rw [this]; simp

theorem refLen_conj (g x : W) : refLen W (g * x * g⁻¹) = refLen W x := by
  refine le_antisymm (refLen_conj_le W g x) ?_
  have := refLen_conj_le W g⁻¹ (g * x * g⁻¹)
  simpa [mul_assoc] using this

theorem revProd_succ {G : Type*} [Group G] {m : ℕ} (y : Fin (m + 1) → G) :
    revProd y = revProd (Fin.tail y) * y 0 := by
  simp only [revProd, List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]; rfl

theorem revProd_snoc {G : Type*} [Group G] {m : ℕ} (t : Fin m → G) (z : G) :
    revProd (Fin.snoc t z : Fin (m + 1) → G) = z * revProd t := by
  simp only [revProd, List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
    List.prod_append, List.prod_singleton, Fin.snoc_castSucc, Fin.snoc_last]

theorem rho_x (c : W) {m : ℕ} (a : PreP W (m + 1)) :
    (revProd (rho W c a).2)⁻¹ * c = a.2 0 * ((revProd a.2)⁻¹ * c) * (a.2 0)⁻¹ := by
  simp only [rho, revProd_snoc]
  rw [revProd_succ a.2]
  group

/-- The rotation maps parking functions to parking functions. -/
theorem rho_mem (c : W) {m : ℕ} {a : PreP W (m + 1)} (ha : a ∈ Park W c (m + 1)) :
    rho W c a ∈ Park W c (m + 1) := by
  obtain ⟨⟨u, hu⟩, hl⟩ := ha
  refine ⟨⟨u * (a.2 0)⁻¹, ?_⟩, ?_⟩
  · rw [rho_x]
    generalize (revProd a.2)⁻¹ * c = x at hu
    generalize hy : a.2 0 = y
    ext g
    simp only [rho, hu, coset, Set.mem_ofPred_eq, hy]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨y * t * y⁻¹, fun v hv => ?_, by group⟩
      have h1 : (x : V ≃ₗᵢ[ℝ] V) (((y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) v) = ((y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) v := by
        have := congrArg (((y⁻¹ : W) : V ≃ₗᵢ[ℝ] V)) hv
        refine Eq.trans ?_ this
        change ((x * y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) v = ((y⁻¹ * (y * x * y⁻¹) : W) : V ≃ₗᵢ[ℝ] V) v
        congr 2; group
      have h2 := congrArg ((y : W) : V ≃ₗᵢ[ℝ] V) (ht _ h1)
      have h3 : (y : V ≃ₗᵢ[ℝ] V) (((y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) v) = v := by
        change ((y * y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) v = v
        simp
      rw [h3] at h2
      exact h2
    · rintro ⟨t, ht, rfl⟩
      refine ⟨u * (y⁻¹ * t * y), ⟨y⁻¹ * t * y, fun v hv => ?_, rfl⟩, by group⟩
      have h1 : ((y * x * y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) ((y : V ≃ₗᵢ[ℝ] V) v) = (y : V ≃ₗᵢ[ℝ] V) v := by
        have := congrArg ((y : W) : V ≃ₗᵢ[ℝ] V) hv
        refine Eq.trans ?_ this
        change ((y * x * y⁻¹ * y : W) : V ≃ₗᵢ[ℝ] V) v = ((y * x : W) : V ≃ₗᵢ[ℝ] V) v
        congr 2; group
      have h2 := congrArg ((y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) (ht _ h1)
      have h3 : ((y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) ((y : V ≃ₗᵢ[ℝ] V) v) = v := by
        change ((y⁻¹ * y : W) : V ≃ₗᵢ[ℝ] V) v = v
        simp
      rw [h3] at h2
      exact h2
  · rw [rho_x, refLen_conj, ← hl]
    congr 1
    simp only [rho]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => refLen W (a.2 i))]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, refLen_conj, Fin.tail]
    rw [add_comm]

theorem act_mem (c w : W) {M : ℕ} {a : PreP W M} (ha : a ∈ Park W c M) : act W w a ∈ Park W c M := by
  obtain ⟨⟨u, hu⟩, hl⟩ := ha
  refine ⟨⟨w * u, ?_⟩, hl⟩
  ext g
  simp only [act, hu, coset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by group⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨u * t, ⟨t, ht, rfl⟩, by group⟩

/-- Corollary 8 and Section 6. `Ψ` is an equivariant injective model of the parking functions, its image is the fixed
point set of `Θ`, `Θ` commutes with `W` and with the scalar `θ`, and `Θ` has `(M h + 1)^(dim E)` fixed points on each
`Θ`-stable subspace `E` (Bezout with simple zeros). Then (NC) holds. -/
theorem nc_of_model (c : W) (m : ℕ) (Ψ : PreP W (m + 1) → ℂ ⊗[ℝ] V) (Θ : ℂ ⊗[ℝ] V → ℂ ⊗[ℝ] V)
    (hinj : Set.InjOn Ψ (Park W c (m + 1)))
    (hW : ∀ w, ∀ a ∈ Park W c (m + 1), Ψ (act W w a) = cx W w (Ψ a))
    (hρ : ∀ a ∈ Park W c (m + 1), Ψ (rho W c a) = (theta (m + 1) (orderOf c))⁻¹ • Ψ a)
    (himg : Ψ '' (Park W c (m + 1)) = {x | Θ x = x})
    (hΘW : ∀ w x, Θ (cx W w x) = cx W w (Θ x))
    (hΘθ : ∀ x, Θ (theta (m + 1) (orderOf c) • x) = theta (m + 1) (orderOf c) • Θ x)
    (hBez : ∀ E : Submodule ℂ (ℂ ⊗[ℝ] V), (∀ x ∈ E, Θ x ∈ E) →
      Set.ncard {x | x ∈ E ∧ Θ x = x} = ((m + 1) * orderOf c + 1) ^ finrank ℂ E) :
    NCStatement W c m := by
  intro w v
  set θ := theta (m + 1) (orderOf c) with hθ
  have hθ0 : θ ≠ 0 := Complex.exp_ne_zero _
  have hmem : ∀ (k : ℕ) (a), a ∈ Park W c (m + 1) →
      (rho W c)^[k] a ∈ Park W c (m + 1) ∧ Ψ ((rho W c)^[k] a) = (θ ^ k)⁻¹ • Ψ a := by
    intro k
    induction k with
    | zero => intro a ha; simp [ha]
    | succ k ih =>
      intro a ha
      obtain ⟨h1, h2⟩ := ih a ha
      rw [Function.iterate_succ_apply']
      refine ⟨rho_mem W c h1, ?_⟩
      rw [hρ _ h1, h2, smul_smul, pow_succ, mul_inv_rev]
  have hE : ∀ x, x ∈ eigenE W c w (m + 1) v ↔ cx W w x = θ ^ v • x := by
    intro x
    simp [eigenE, LinearMap.mem_ker, sub_eq_zero, ← hθ]
  have hΘpow : ∀ (k : ℕ) x, Θ (θ ^ k • x) = θ ^ k • Θ x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro x; rw [pow_succ', mul_smul, hΘθ, ih, smul_smul]
  have hstab : ∀ x ∈ eigenE W c w (m + 1) v, Θ x ∈ eigenE W c w (m + 1) v := by
    intro x hx
    rw [hE] at hx ⊢
    rw [← hΘW, hx, hΘpow]
  have hsub : {a | a ∈ Park W c (m + 1) ∧ act W w ((rho W c)^[v] a) = a} ⊆ Park W c (m + 1) := fun a ha => ha.1
  rw [← hBez _ hstab, ← (hinj.mono hsub).ncard_image]
  congr 1
  ext x
  constructor
  · rintro ⟨a, ⟨ha, hfix⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hmem v a ha
    have hx : Ψ a ∈ {x | Θ x = x} := himg ▸ Set.mem_image_of_mem Ψ ha
    refine ⟨?_, hx⟩
    have h3 := hW w _ h1
    rw [hfix, h2, map_smul] at h3
    rw [hE, h3, smul_smul, mul_inv_cancel₀ (pow_ne_zero v hθ0), one_smul]
    rw [← h3]
  · rintro ⟨hx, hfix⟩
    have : x ∈ Ψ '' (Park W c (m + 1)) := himg ▸ hfix
    obtain ⟨a, ha, rfl⟩ := this
    obtain ⟨h1, h2⟩ := hmem v a ha
    refine ⟨a, ⟨ha, hinj (act_mem W c w h1) ha ?_⟩, rfl⟩
    rw [hW w _ h1, h2, map_smul, (hE _).mp hx, smul_smul, inv_mul_cancel₀ (pow_ne_zero v hθ0), one_smul]

theorem nc_of_Model (c : W) (m : ℕ) (h : Model W c m) : NCStatement W c m := by
  obtain ⟨Ψ, Θ, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact nc_of_model W c m Ψ Θ h1 h2 h3 h4 h5 h6 h7

theorem unitProof_NCSTAT : UNIT_NCSTAT :=
  ⟨fun _ _ _ _ W c m => ⟨fun _ ha => rho_mem W c ha, fun w _ ha => act_mem W c w ha, nc_of_Model W c m⟩,
    fun h n W c m h1 h2 => nc_of_Model W c m (h n W c m h1 h2)⟩

end NCCount
