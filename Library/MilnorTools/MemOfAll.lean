/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.VertData
public import Library.MilnorTools.IsExtCl

@[expose] public section

/-!
# The map from stability conditions to the glued space is a homeomorphism if it is one in local charts

HAND PROOF. Let `q` be the projection of the space of stability conditions onto its orbit space, and let `Ω` be a bijection of the orbit space onto a space `𝒮` with charts.
(1) `nhds_core`: if near `x` the map `Ω ∘ q` stays in the domain of a chart `e` and `e ∘ Ω ∘ q = f`, with `f` open and continuous at `x`, then `Ω ∘ q = e⁻¹ ∘ f` near `x`, and this map is open and continuous at `x`.
(2) `homeo_core`: `q` is continuous, open and onto. So the neighbourhoods of `q x` are the images of those of `x`, and by (1) the bijection `Ω` is open and continuous at each point.
(3) `ChargesLocal.map_nhds`: if the charges of a collection `Y` are local coordinates at `σ`, the map `σ' ↦ (Z_σ'(Y_i))_i` is open and continuous at `σ`.
(4) `chart_at`: the cell of `Ω[σ]` has a chart of `𝒮`, and by the local formula this chart has the value `(Z_σ'(Y_i))_i` at `Ω[σ']` for `σ'` near `σ`.
(5) `homeo_of` puts (2) and (3) together: if there are such a `Y` and such a chart at each `σ`, then `Ω` is a homeomorphism.

FIDELITY. This is a support file. It states no printed result of the paper.  `NodeS5` and `NodeG9loc` are only definitions of statements here; the theorems have their conclusions as hypotheses.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace OMHOMEO

open Topology Filter

open CLCHART (TropAtlas)

open BRCHART STABZ VIII10C.DG SMCD

section Source

variable {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- `U_σ = Up Y 0`: the objects with all phases `≥ 0` for `σ` are the extensions of the `Y_i[n]`, `n ≥ 0`. So `Y` is the family of the simple objects of the heart of `σ`. -/
def HeartIs (σ : Stab B) (Y : B → DQ B) : Prop := ∀ E, Uc σ E ↔ Up Y 0 E

/-- The charges `(Z(Y_i))_i` are LOCAL COORDINATES of `Stab(D)` at `σ`: they are a homeomorphism from an open set around `σ` to an open set of `ℂ^B`. -/
def ChargesLocal (Y : B → DQ B) (σ : Stab B) : Prop := ∃ e : OpenPartialHomeomorph (Stab B) (B → ℂ), σ ∈ e.source ∧ ∀ σ' ∈ e.source, e σ' = Zc Y σ'

/-- **NAMED HYPOTHESIS, node S5**: for a simple-minded collection `Y` with `U_σ = Up Y 0` the charges of the `Y_i` are local coordinates at `σ`. -/
def NodeS5 (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] : Prop := ∀ (Y : B → DQ B) (σ : Stab B), SMC Y → HeartIs σ Y → ChargesLocal Y σ

/-- The cone `τ` of node G9: the face of `σ^s` on which the coordinates with the names of the `Y_i` of real charge are 0. -/
def face9 (A : TropAtlas) (s : A.V) (o : B ≃ A.I s) (Y : B → DQ B) (σ : Stab B) : Set A.X := {x | x ∈ sig A s ∧ ∀ i, (σ.Z (Y i)).im = 0 → x.1 s (o i) = 0}

/-- First clause of node G9, THE CELL: `Ω[σ] ∈ F(σ^s, τ)`, for the cone `τ` of `Σ` above. -/
def Cell9 (A : TropAtlas) (Ω : StabBr B → A.S) (Y : B → DQ B) (σ : Stab B) (s : A.V) (o : B ≃ A.I s) : Prop :=
  face9 A s o Y σ ∈ Sig A ∧ (Ω (cl σ)).1 ∈ Fcell A (sig A s) (face9 A s o Y σ)

/-- Second clause of node G9, THE LOCAL FORMULA: for `σ'` near `σ` the point `Ω[σ']` is in `U(σ^s, τ)`, and there `ϖ(σ^s, τ)` is `(Z_σ'(Y_i))_i`. The clause `∈ U(σ^s, τ)` says that `ϖ(σ^s, τ)` is defined at `Ω[σ']`; it cannot be left out for one single `w`. -/
def Formula9 (A : TropAtlas) (Ω : StabBr B → A.S) (Y : B → DQ B) (σ : Stab B) (s : A.V) (o : B ≃ A.I s) : Prop :=
  ∀ w, IsVarpi A s (face9 A s o Y σ) w → ∀ᶠ σ' in 𝓝 σ, (Ω (cl σ')).1 ∈ U A (sig A s) (face9 A s o Y σ) ∧ ∀ i, w (Ω (cl σ')).1 (o i) = σ'.Z (Y i)

/-- **NAMED HYPOTHESIS, node G9 without its first sentence** (steps 1 to 5): for a reachable `Y` with `U_σ = Up Y 0` there are a vertex `s` and a numbering `o` with the matrix of `Y`, the cell and the local formula. -/
def NodeG9loc (A : TropAtlas) (S : B → DQ B) (Ω : StabBr B → A.S) : Prop :=
  ∀ (σ : Stab B) (Y : B → DQ B), Rch S Y → HeartIs σ Y → ∃ (s : A.V) (o : B ≃ A.I s), (∀ i j, A.v s (o i) (o j) = vM Y i j) ∧ Cell9 A Ω Y σ s o ∧ Formula9 A Ω Y σ s o

end Source

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

end OMHOMEO

end

section

open Topology Filter

namespace OMHOMEO

/-- Pointwise topology: at `x` the map `Ω ∘ q` is `e⁻¹ ∘ f` near `x`, with a chart `e` and a map `f` that is open and continuous at `x`; so `Ω ∘ q` is open and continuous at `x`. -/
theorem nhds_core {X Q P E : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace E] {q : X → Q} {Ω : Q → P} {x : X} (e : OpenPartialHomeomorph P E) (f : X → E)
    (hf : map f (𝓝 x) = 𝓝 (f x)) (h : ∀ᶠ x' in 𝓝 x, Ω (q x') ∈ e.source ∧ e (Ω (q x')) = f x') : map (fun x' => Ω (q x')) (𝓝 x) = 𝓝 (Ω (q x)) := by
  obtain ⟨h0, h1⟩ := h.self_of_nhds
  have h2 : (fun x' => Ω (q x')) =ᶠ[𝓝 x] fun x' => e.symm (f x') := by
    filter_upwards [h] with x' h3
    rw [← h3.2, e.left_inv h3.1]
  have h4 : f x ∈ e.symm.source := by rw [← h1]; exact e.map_source h0
  rw [map_congr h2, ← Function.comp_def, ← map_map, hf, e.symm.map_nhds_eq h4, ← h1, e.left_inv h0]

/-- The topology of step 6: `q` is continuous, open and onto, `Ω` is a bijection, and near each `x` the map `Ω ∘ q` stays in the domain of a chart `e` and `e ∘ Ω ∘ q = f` with `f` open and continuous at `x`. Then `Ω` is a homeomorphism. -/
theorem homeo_core {X Q P E : Type*} [TopologicalSpace X] [TopologicalSpace Q] [TopologicalSpace P] [TopologicalSpace E] {q : X → Q} (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q) (Ω : Q ≃ P)
    (H : ∀ x, ∃ (e : OpenPartialHomeomorph P E) (f : X → E), map f (𝓝 x) = 𝓝 (f x) ∧ ∀ᶠ x' in 𝓝 x, Ω (q x') ∈ e.source ∧ e (Ω (q x')) = f x') : IsHomeomorph Ω := by
  have h1 : ∀ y, map Ω (𝓝 y) = 𝓝 (Ω y) := fun y => by
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨e, f, hf, h⟩ := H x
    have h2 : map q (𝓝 x) = 𝓝 (q x) := le_antisymm hc.continuousAt (ho.nhds_le x)
    rw [← h2, map_map]
    exact nhds_core e f hf h
  exact ⟨continuous_iff_continuousAt.2 fun y => (h1 y).le, isOpenMap_iff_nhds_le.2 fun y => (h1 y).ge, Ω.bijective⟩

end OMHOMEO

end

section

open Topology Filter

namespace OMHOMEO

open CLCHART (TropAtlas)

open BRCHART STABZ VIII10C.DG SMCD

section Loc

variable {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- local coordinates are open and continuous at `σ` -/
theorem ChargesLocal.map_nhds {Y : B → DQ B} {σ : Stab B} (h : ChargesLocal Y σ) : map (Zc Y) (𝓝 σ) = 𝓝 (Zc Y σ) := by
  obtain ⟨e, h1, h2⟩ := h
  have h3 : Zc Y =ᶠ[𝓝 σ] e := by
    filter_upwards [e.open_source.mem_nhds h1] with σ' h4
    exact (h2 σ' h4).symm
  rw [map_congr h3, e.map_nhds_eq h1, h2 σ h1]

/-- THE CHART AT `Ω[σ]`: from the cell, the formula and T7 there is a chart `e` of `𝒮` with `e (Ω[σ']) = (Z_σ'(Y_i))_i` near `σ`. -/
theorem chart_at {A : TropAtlas} (hT : TROPICAL.T7 A B) {Ω : StabBr B → A.S} {Y : B → DQ B} {σ : Stab B} {s : A.V} {o : B ≃ A.I s} (hc : Cell9 A Ω Y σ s o) (hf : Formula9 A Ω Y σ s o) :
    ∃ e : OpenPartialHomeomorph A.S (B → ℂ), IsChart A e ∧ ∀ᶠ σ' in 𝓝 σ, Ω (cl σ') ∈ e.source ∧ e (Ω (cl σ')) = Zc Y σ' := by
  obtain ⟨-, -, hu, w, hw, -, -, hE⟩ := hT.2 _ hc.1 s fun x hx => hx.1
  obtain ⟨e, h1, h2, h3⟩ := hE o
  refine ⟨e, h1, ?_⟩
  filter_upwards [hf w hw] with σ' h4
  have h5 : Ω (cl σ') ∈ e.source := by rw [h2]; exact h4.1
  exact ⟨h5, funext fun i => (h3 _ h5 i).trans (h4.2 i)⟩

/-- STEP 6 for one bijection `Ω`: a chart of `𝒮` at each `Ω[σ]` that gives the charges of a `Y` with local coordinates. -/
theorem homeo_of {A : TropAtlas} (Ω : StabBr B ≃ A.S) (H : ∀ σ : Stab B, ∃ (Y : B → DQ B) (e : OpenPartialHomeomorph A.S (B → ℂ)), ChargesLocal Y σ ∧ ∀ᶠ σ' in 𝓝 σ, Ω (cl σ') ∈ e.source ∧ e (Ω (cl σ')) = Zc Y σ') :
    ∃ Ω' : StabBr B ≃ₜ A.S, ∀ x, Ω' x = Ω x :=
  ⟨(homeo_core cl_cont cl_open cl_surj Ω fun σ => by
    obtain ⟨Y, e, h1, h2⟩ := H σ
    exact ⟨e, Zc Y, h1.map_nhds, h2⟩).homeomorph, fun _ => rfl⟩

end Loc

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

end OMHOMEO

end
