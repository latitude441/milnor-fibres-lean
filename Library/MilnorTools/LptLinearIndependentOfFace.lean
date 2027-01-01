/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh

@[expose] public section

/-!
# The points of a cluster, and the elements of `W` that join two facets

HAND PROOF. The file defines the points `l_a = c_w x_a`, the pairings `β_a(l_b)`, the partner elements (the `ρ ∈ W` with `(l_b, ρ l_a) = β_a(l_b)` for all pairs of points of two clusters) and the chains of linked facets. It then proves these facts.
1. The points `l_b` of a face are linearly independent, because the vectors `x_b` are independent and `c_w` acts by an injective map.
2. The points of a cluster span the space, because a cluster has as many elements as there are simple reflections.
3. The form is nondegenerate. So a vector is determined by its pairings with the points of a cluster. A linear map is determined by its values on these points, and the reflection representation is faithful. So there is at most one partner element for two clusters.
4. The facets `(C, z₁)` and `(D, z₂)` are joined if and only if `z₁⁻¹ z₂` is a partner element, because the form is invariant under `W`.
The two propositions `UNIT_P6S4C` and `UNIT_P6S5` are only defined in this file. They are not proved here.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P6V

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `l_a = c_w x_a`. -/
noncomputable def lpt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a)

/-- `col(a)`: the level of the label `a`. -/
noncomputable def col [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  sInf {i : ℕ | a ∈ lev χ i}

/-- `β_a(l_b)`. -/
noncomputable def beta [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) : ℝ :=
  if col χ a + 2 ≤ col χ b then F16.CoxeterMatrix.geometricForm M (lpt χ (Rphi χ a)) (lpt χ b)
  else F16.CoxeterMatrix.geometricForm M (lpt χ a) (lpt χ b)

/-- `W` crystallographic: every off-diagonal Coxeter exponent is 2, 3, 4 or 6. -/
def IsCryst {B' : Type} (Mx : CoxeterMatrix B') : Prop :=
  ∀ i j : B', i ≠ j → Mx i j = 2 ∨ Mx i j = 3 ∨ Mx i j = 4 ∨ Mx i j = 6

/-- A fixed (arbitrary) linear order on the labels, used only to orient the faces of the cluster complex. -/
@[instance_reducible]
noncomputable def rootOrder (B' : Type) : LinearOrder (B' →₀ ℝ) :=
  IsWellOrder.linearOrder WellOrderingRel

/-- The clusters: the facets of the cluster complex `Γ`. -/
noncomputable def clusters [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Finset (Finset (B →₀ ℝ)) :=
  letI : LinearOrder (B →₀ ℝ) := rootOrder B
  F1.facets (gammaC χ)

/-- `ρ` is a partner element of `(C, D)`: `(l_b, ρ l_a) = β_a(l_b)` for `b ∈ C`, `a ∈ D`. -/
def Partner [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C D : Finset (B →₀ ℝ)) (ρ : W) : Prop :=
  ∀ b ∈ C, ∀ a ∈ D,
    F16.CoxeterMatrix.geometricForm M (lpt χ b) (CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) = beta χ a b

/-- The facets `(C, z₁)` and `(D, z₂)` are joined: `(z₁ l_b, z₂ l_a) = β_a(l_b)` for all `b ∈ C`, `a ∈ D`. -/
def joinedAt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (z₁ : W)
    (D : Finset (B →₀ ℝ)) (z₂ : W) : Prop :=
  ∀ b ∈ C, ∀ a ∈ D,
    F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs z₁ (lpt χ b))
      (CoxeterSystem.geometricRepresentation cs z₂ (lpt χ a)) = beta χ a b

/-- `C` and `C'` are distinct clusters sharing a ridge, and `r` is the positive root of their common wall:
`(r, l_b) = 0` for every `b ∈ C ∩ C'`. -/
def IsWall [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) (r : B →₀ ℝ) :
    Prop :=
  C ≠ C' ∧ (C ∩ C').card + 1 = C.card ∧ r ∈ positiveRoots cs ∧
    ∀ b ∈ C ∩ C', F16.CoxeterMatrix.geometricForm M (lpt χ b) r = 0

/-- The reflection of the vector `v` in the root `r`. -/
noncomputable def reflectIn (Mx : CoxeterMatrix B) (r v : B →₀ ℝ) : B →₀ ℝ :=
  v - (2 * F16.CoxeterMatrix.geometricForm Mx v r / F16.CoxeterMatrix.geometricForm Mx r r) • r

/-- The vertex `(a, z l_a)` of `X`. -/
noncomputable def vtx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : W) (a : B →₀ ℝ) : CPFVtx B :=
  ⟨a, CoxeterSystem.geometricRepresentation cs z (lpt χ a)⟩

/-- The facet `(C, z) = {(a, z l_a) : a ∈ C}` of `X`. -/
noncomputable def cfacet [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (z : W) :
    Finset (CPFVtx B) :=
  C.image (vtx χ z)

/-- The sign of the bijection `a ↦ (a, z l_a)` from `C` (label order) to `(C, z)` (vertex order). -/
noncomputable def osign [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (z : W) : ℤ :=
  (-1) ^ ((C ×ˢ C).filter (fun p => @LT.lt (B →₀ ℝ) (rootOrder B).toLT p.1 p.2 ∧ vtx χ z p.2 < vtx χ z p.1)).card

/-- `o` is a top cycle of the cluster complex (an orientation of the sphere `|Γ|` when its values are `± 1`). -/
def IsTopCycle [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) :
    Prop :=
  letI : LinearOrder (B →₀ ℝ) := rootOrder B
  F1.bd (gammaC χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => o s.1) = 0

/-- The coefficient of the facet `s` in `LK(D, z) = ∑_C o(C) [(C, z ρ(C, D)⁻¹)]`. -/
noncomputable def LKc [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ)
    (D : Finset (B →₀ ℝ)) (z : W) (s : Finset (CPFVtx B)) : ℤ :=
  letI : Fintype W := Fintype.ofFinite W
  ∑ C ∈ clusters χ, ∑ ρ ∈ (Finset.univ : Finset W).filter (fun ρ => Partner χ C D ρ),
    if cfacet χ C (z * ρ⁻¹) = s then o C * osign χ C (z * ρ⁻¹) else 0

/-- Lemma S4, first sentence: the sum `LK(D, z)` of all the facets joined to `(D, z)`, oriented by a top cycle `o` of
the cluster complex, is a cycle of `X = CPF(W)` over `ℤ`. -/
def UNIT_P6S4C : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → IsCryst M → ∀ (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ), IsTopCycle χ o →
      ∀ D ∈ clusters χ, ∀ z : W,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => LKc χ o D z s.1) = 0

/-- Proposition S5, second sentence, in chain form: for an orientation `o` of `|Γ|` (a top cycle with values `± 1`),
every top cycle of `X = CPF(W)` over `ℤ` is an integer combination of the link chains `LK(D, z)`; that is, the link map
`Φ` is onto the top homology over `ℤ`. -/
def UNIT_P6S5 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → IsCryst M → ∀ (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ), IsTopCycle χ o →
      (∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) →
      ∀ c : Finset (CPFVtx B) → ℤ,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0 →
        ∃ k : Finset (B →₀ ℝ) → W → ℤ,
          letI : Fintype W := Fintype.ofFinite W
          ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
            c s = ∑ D ∈ clusters χ, ∑ z : W, k D z * LKc χ o D z s

end P6V

namespace HXP6JUAux

open F16 P6V

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs} {C D : Finset (B →₀ ℝ)}

/-- Applying the white colour product preserves independence of the points of a face. -/
theorem lpt_linearIndependent_of_face [DecidableEq B] [Finite W] (hirr : IsIrreducible M)
    (hC : C ∈ gammaC χ) : LinearIndependent ℝ (fun b : C => lpt χ b) := by
  have hx := (F72.full_face_fix cs hirr χ C hC).1
  exact hx.map' (CoxeterSystem.geometricRepresentation cs (χ.prod false))
    (LinearMap.ker_eq_bot.mpr (Glue.geometricRepresentation_apply_injective cs _))

/-- A maximal face has full rank, so its independent points span the representation. -/
theorem span_lpt_of_cluster [DecidableEq B] [Finite W] (hirr : IsIrreducible M)
    (hC : C ∈ clusters χ) :
    Submodule.span ℝ (Set.range (fun b : C => lpt χ b)) = ⊤ := by
  classical
  let : LinearOrder (B →₀ ℝ) := rootOrder B
  change C ∈ F1.facets (gammaC χ) at hC
  obtain ⟨hface, hmax⟩ := F1.Glue.mem_facets_iff.mp hC
  obtain ⟨E, hE, hCE, hcard⟩ := (F60.gamma_pure cs χ C hface).2
  apply (lpt_linearIndependent_of_face hirr hface).span_eq_top_of_card_eq_finrank'
  rw [Fintype.card_coe, Module.finrank_finsupp_self, hmax E hE hCE, hcard]

/-- Pairings against all points of a cluster determine a vector. -/
theorem eq_of_cluster_pairings [DecidableEq B] [Finite W] (hirr : IsIrreducible M)
    (hC : C ∈ clusters χ) {x y : B →₀ ℝ}
    (h : ∀ b ∈ C, F16.CoxeterMatrix.geometricForm M (lpt χ b) x =
      F16.CoxeterMatrix.geometricForm M (lpt χ b) y) : x = y := by
  have hsep := (F73.RootApi.geometricForm_nondegenerate cs).2
  apply LinearMap.ker_eq_bot.mp (LinearMap.separatingRight_iff_flip_ker_eq_bot.mp hsep)
  exact LinearMap.ext_on_range (span_lpt_of_cluster hirr hC) fun b => h b.val b.property

/-- A group element is determined by its action on the points of one cluster. -/
theorem eq_of_action_on_cluster [DecidableEq B] [Finite W] (hirr : IsIrreducible M)
    (hC : C ∈ clusters χ) {u v : W}
    (h : ∀ a ∈ C, CoxeterSystem.geometricRepresentation cs u (lpt χ a) =
      CoxeterSystem.geometricRepresentation cs v (lpt χ a)) : u = v := by
  apply Glue.geometricRepresentation_injective cs
  exact LinearMap.ext_on_range (span_lpt_of_cluster hirr hC) fun a => h a.val a.property

theorem partner_unique [DecidableEq B] [Finite W] (hirr : IsIrreducible M)
    (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {ρ σ : W}
    (hρ : Partner χ C D ρ) (hσ : Partner χ C D σ) : ρ = σ := by
  apply eq_of_action_on_cluster hirr hD
  intro a ha
  apply eq_of_cluster_pairings hirr hC
  intro b hb
  exact (hρ b hb a ha).trans (hσ b hb a ha).symm

theorem joinedAt_mul_iff_partner (z ρ : W) :
    joinedAt χ C z D (z * ρ) ↔ Partner χ C D ρ := by
  simp only [joinedAt, Partner, Glue.geometricRepresentation_mul_apply,
    Glue.geometricForm_geometricRepresentation]

theorem joinedAt_iff_partner {z₁ z₂ : W} :
    joinedAt χ C z₁ D z₂ ↔ Partner χ C D (z₁⁻¹ * z₂) := by
  simpa only [mul_inv_cancel_left] using
    (joinedAt_mul_iff_partner (χ := χ) (C := C) (D := D) z₁ (z₁⁻¹ * z₂))

end HXP6JUAux
