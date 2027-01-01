/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.Basic
public import Library.ParkingComplex.Tool41.Main
public import Library.ParkingComplex.Tool61.Main
public import Library.ParkingComplex.Tool64.Main
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Basis.Prod

@[expose] public section

namespace F79

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY ClusterSpans)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section DefsT77

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def winLift [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) :
    B →₀ ℝ :=
  if levIdx χ a ≤ θ then a
  else -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) a

noncomputable def winSign [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) : ℝ :=
  if levIdx χ a ≤ θ then 1 else -1

noncomputable def elapsed [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) : ℤ :=
  (θ : ℤ) - (if levIdx χ a ≤ θ then (levIdx χ a : ℤ) else (levIdx χ a : ℤ) - ((χ.order : ℤ) + 2))

end DefsT77

section DefsT79

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def rayOf (θ : ℝ) (y : V) : V × V :=
  (Real.cos θ • y, Real.sin θ • y)

end DefsT79

def T77_window_coeffs_exist : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
      (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
      (hCFL : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
        a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a)
      (hCFH : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
        a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a)
      (hCS : ClusterSpans χ) (hPURE : ClusterPure χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ : ℕ)
      (v : B →₀ ℝ),
    ∃ g : (B →₀ ℝ) → ℝ, v = ∑ a ∈ C, g a • winLift χ θ a

def T77_window_form : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
      (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
      (hCFL : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
        a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a)
      (hCFH : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
        a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a)
      (hCS : ClusterSpans χ) (hPURE : ClusterPure χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
      (b : B →₀ ℝ) (p : ℕ) (g : (B →₀ ℝ) → ℝ) (hb : b = ∑ a ∈ C, g a • winLift χ (p + 1) a)
      (Y : (B →₀ ℝ) → ℝ) (hY : labelY cs χ C p b = ∑ a ∈ C, Y a • xv χ a),
    ∀ a ∈ C, Real.sin (Real.pi * ((p : ℝ) + 1 - (levIdx χ a : ℝ)) / ((χ.order : ℝ) + 2)) * Y a =
        Real.sin (Real.pi * (elapsed χ (p + 1) a : ℝ) / ((χ.order : ℝ) + 2)) * g a

def HX77 : Prop :=
  T77_window_coeffs_exist ∧ T77_window_form

def T79_rays_det : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (α β : ι → ℝ) (Y : ι → ι → ℝ),
    (b.prod b).det (Sum.elim (fun i => rayOf (α i) (b i)) (fun j => rayOf (β j) (∑ i, Y i j • b i))) =
        Matrix.det (Matrix.of fun i j => Real.sin (β j - α i) * Y i j)

def T79_prod_det_map : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (g : V →ₗ[ℝ] V)
      (F : ι ⊕ ι → V × V),
    (b.prod b).det ((LinearMap.prodMap g g) ∘ F) = LinearMap.det g ^ 2 * (b.prod b).det F

def T79_prod_det_basis : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type} [Fintype ι] [DecidableEq ι] (b b' : Module.Basis ι ℝ V),
    (b.prod b).det (b'.prod b') = b.det b' ^ 2

def T79_det_update_eq : Prop :=
  ∀ {U : Type} [AddCommGroup U] [Module ℝ U] {κ : Type} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℝ U) (f : κ → U) (u : κ)
      (c : κ → ℝ) (w : U) (hw : w = ∑ k, c k • f k),
    e.det (Function.update f u w) = c u * e.det f

def T79_coord_neg_of_det_mul_neg : Prop :=
  ∀ {U : Type} [AddCommGroup U] [Module ℝ U] {κ : Type} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℝ U) (f : κ → U) (u : κ)
      (c : κ → ℝ) (w : U) (hw : w = ∑ k, c k • f k) (hneg : e.det f * e.det (Function.update f u w) < 0),
    c u < 0

def HX79 : Prop :=
  T79_rays_det ∧ T79_prod_det_map ∧ T79_prod_det_basis ∧ T79_det_update_eq ∧ T79_coord_neg_of_det_mul_neg

section Orient

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

def OrG (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      SignType.sign (Matrix.det (Matrix.of fun i j =>
          Real.sin (Real.pi * (elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j)) =
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a) *
          SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a')

def FlipSign {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ (a : B → B →₀ ℝ) (i : B) (v : B →₀ ℝ), Function.Injective a → v ∉ Set.range a →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image (Function.update a i v)) →
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a *
        (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det (Function.update a i v) < 0

def GoSign (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      SignType.sign (Matrix.det G) =
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a) *
          SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a')

def MSign (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      SignType.sign (Matrix.det (Matrix.of fun i j =>
          Real.sin (Real.pi * (elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j)) =
        SignType.sign (Matrix.det G)

end Orient

def OrGAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, OrG cs χ

def FlipSignAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, FlipSign χ

def XiUnfoldedAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
      IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XiUnfolded cs χ ω k

end F79
