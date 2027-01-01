/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step73.RootApi
public import Library.ParkingComplex.Step73.Supp
public import Library.ParkingComplex.Step73.Defs
public import Library.ParkingComplex.Step73.Fix
public import Library.ParkingComplex.Step70.MainOpt

@[expose] public section

/-!
# The canonical simple roots of a pointwise stabiliser

HAND PROOF. For a reflection subgroup `P`, a canonical simple root is a positive root of `P` that is not a positive combination of two other positive
roots of `P`. (1) `canon_simple_conj`: the pointwise stabiliser `P` of a subspace `U` is `x W_K x⁻¹` with an `x` such that the canonical simple roots
of `P` are the `x α_k`, `k ∈ K`. `P` is `x_0 W_K x_0⁻¹` for some `x_0`. Take a vector `ρ` in the open chamber. By the simply transitive action of `P`
on its positive systems (`Step70`), one element `g ∈ P` carries the positive system of `P` that comes from `x_0` to the roots of `P` that are positive
on `ρ`, that is, to the positive roots of `P`. Then `x = g x_0` maps the positive roots of `W_K` to those of `P`. A linear injective map with this
property carries canonical simple roots to canonical simple roots, and for `W_K` they are the `α_k` (`canonSimple_parabolic`). (2)
`inner_pos_preserving_trivial`: an element of `P` that sends the positive roots of `P` to positive roots is the identity, by the uniqueness in the
same theorem.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F73.Canon

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Every root pairs nonzero with a vector of the open chamber. -/
theorem form_ne_zero_of_openChamber [Fintype B] (cs : CoxeterSystem M W) {ρ : B →₀ ℝ}
    (hρ : ∀ i, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot i) ρ) {b : B →₀ ℝ} (hb : b ∈ roots cs) :
    F16.CoxeterMatrix.geometricForm M b ρ ≠ 0 := by
  rcases RootApi.pos_or_neg_mem_positiveRoots cs hb with h | h
  · exact ((RootApi.mem_positiveRoots_iff_form_pos cs hρ hb).1 h).ne'
  · have hnb : -b ∈ roots cs := h.1
    have h' := (RootApi.mem_positiveRoots_iff_form_pos cs hρ hnb).1 h
    rw [LinearMap.map_neg₂] at h'
    intro h0
    rw [h0, neg_zero] at h'
    exact lt_irrefl _ h'

/-- Transport of canonical simple roots along an injective linear map matching the positive roots. -/
theorem canonSimple_transport (cs : CoxeterSystem M W) (P P' : Subgroup W) (f : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (hf : Function.Injective f)
    (h1 : ∀ c, c ∈ rootsIn cs P → c ∈ positiveRoots cs → f c ∈ rootsIn cs P' ∧ f c ∈ positiveRoots cs)
    (h2 : ∀ b, b ∈ rootsIn cs P' → b ∈ positiveRoots cs →
      ∃ c, c ∈ rootsIn cs P ∧ c ∈ positiveRoots cs ∧ f c = b) :
    canonSimple cs P' = f '' canonSimple cs P := by
  ext b
  constructor
  · intro hb
    rw [RootApi.mem_canonSimple_iff] at hb
    obtain ⟨hbP, hbpos, hbnd⟩ := hb
    obtain ⟨c, hcP, hcpos, rfl⟩ := h2 b hbP hbpos
    refine ⟨c, ?_, rfl⟩
    rw [RootApi.mem_canonSimple_iff]
    refine ⟨hcP, hcpos, ?_⟩
    rintro ⟨c1, d1, hc1, hd1, hc1p, hd1p, hc1ne, hd1ne, x, y, hx, hy, he⟩
    apply hbnd
    obtain ⟨hc1', hc1p'⟩ := h1 c1 hc1 hc1p
    obtain ⟨hd1', hd1p'⟩ := h1 d1 hd1 hd1p
    refine ⟨f c1, f d1, hc1', hd1', hc1p', hd1p', fun h => hc1ne (hf h), fun h => hd1ne (hf h),
      x, y, hx, hy, ?_⟩
    rw [he, map_add, map_smul, map_smul]
  · rintro ⟨c, hc, rfl⟩
    rw [RootApi.mem_canonSimple_iff] at hc
    obtain ⟨hcP, hcpos, hcnd⟩ := hc
    obtain ⟨hbP, hbpos⟩ := h1 c hcP hcpos
    rw [RootApi.mem_canonSimple_iff]
    refine ⟨hbP, hbpos, ?_⟩
    rintro ⟨c', d', hc', hd', hc'p, hd'p, hc'ne, hd'ne, x, y, hx, hy, he⟩
    obtain ⟨c1, hc1, hc1p, rfl⟩ := h2 c' hc' hc'p
    obtain ⟨d1, hd1, hd1p, rfl⟩ := h2 d' hd' hd'p
    apply hcnd
    refine ⟨c1, d1, hc1, hd1, hc1p, hd1p, fun h => hc'ne (by rw [h]), fun h => hd'ne (by rw [h]),
      x, y, hx, hy, ?_⟩
    apply hf
    rw [he, map_add, map_smul, map_smul]

theorem canon_simple_conj [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) :
    ∃ (x : W) (K : Set B), fixer cs U = (parabolic cs K).map (MulAut.conj x).toMonoidHom ∧
      canonSimple cs (fixer cs U) =
        (⇑(F16.CoxeterSystem.geometricRepresentation cs x)) '' (simpleRoot '' K) := by
  obtain ⟨⟨x₀, K, hfix⟩, -⟩ := Fix.fixer_conj_parabolic cs U
  obtain ⟨ρ, hρ⟩ := RootApi.exists_openChamber cs
  have hy : ∀ β ∈ F16.roots cs, (∀ x ∈ (U : Set (B →₀ ℝ)), F16.CoxeterMatrix.geometricForm M β x = 0) →
      F16.CoxeterMatrix.geometricForm M β (F16.CoxeterSystem.geometricRepresentation cs x₀ ρ) ≠ 0 := by
    intro β hβ _
    have e := F16.Glue.geometricForm_geometricRepresentation cs x₀
      (F16.CoxeterSystem.geometricRepresentation cs x₀⁻¹ β) ρ
    rw [F16.Glue.geometricRepresentation_apply_inv_apply] at e
    rw [e]
    exact form_ne_zero_of_openChamber cs hρ (F16.Glue.geometricRepresentation_mem_roots cs x₀⁻¹ hβ)
  have hy' : ∀ β ∈ F16.roots cs, (∀ x ∈ (U : Set (B →₀ ℝ)), F16.CoxeterMatrix.geometricForm M β x = 0) →
      F16.CoxeterMatrix.geometricForm M β ρ ≠ 0 :=
    fun β hβ _ => form_ne_zero_of_openChamber cs hρ hβ
  obtain ⟨g, ⟨hgU, hgs⟩, -⟩ := F70.stab_posSys_simply_transitive_set cs (U : Set (B →₀ ℝ))
    (F16.CoxeterSystem.geometricRepresentation cs x₀ ρ) ρ hy hy'
  have hg : g ∈ fixer cs U := (RootApi.mem_fixer_iff cs U g).2 hgU
  have hfix' : fixer cs U = (parabolic cs K).map (MulAut.conj (g * x₀)).toMonoidHom := by
    ext w
    rw [RootApi.mem_map_conj, show (g * x₀)⁻¹ * w * (g * x₀) = x₀⁻¹ * (g⁻¹ * w * g) * x₀ by group,
      ← RootApi.mem_map_conj, ← hfix]
    constructor
    · intro hw
      exact (fixer cs U).mul_mem ((fixer cs U).mul_mem ((fixer cs U).inv_mem hg) hw) hg
    · intro hw
      have := (fixer cs U).mul_mem ((fixer cs U).mul_mem hg hw) ((fixer cs U).inv_mem hg)
      rwa [show g * (g⁻¹ * w * g) * g⁻¹ = w by group] at this
  have hsign : ∀ c ∈ rootsIn cs (parabolic cs K),
      (F16.CoxeterSystem.geometricRepresentation cs (g * x₀) c ∈ positiveRoots cs ↔ c ∈ positiveRoots cs) := by
    intro c hc
    have hcr : c ∈ roots cs := hc.1
    have hβ : F16.CoxeterSystem.geometricRepresentation cs x₀ c ∈ roots cs :=
      F16.Glue.geometricRepresentation_mem_roots cs x₀ hcr
    have hβin : F16.CoxeterSystem.geometricRepresentation cs x₀ c ∈ rootsIn cs (fixer cs U) := by
      rw [hfix, RootApi.mem_rootsIn_map_conj, F16.Glue.geometricRepresentation_inv_apply_apply]
      exact hc
    have hβU := (RootApi.rootRefl_mem_fixer_iff cs hβ U).1 hβin.2
    have key := hgs _ hβ hβU
    rw [F16.Glue.geometricForm_geometricRepresentation, ← F16.Glue.geometricRepresentation_mul_apply] at key
    rw [RootApi.mem_positiveRoots_iff_form_pos cs hρ
        (F16.Glue.geometricRepresentation_mem_roots cs (g * x₀) hcr),
      RootApi.mem_positiveRoots_iff_form_pos cs hρ hcr]
    exact key
  refine ⟨g * x₀, K, hfix', ?_⟩
  rw [← Defs.canonSimple_parabolic cs K]
  apply canonSimple_transport cs (parabolic cs K) (fixer cs U)
    (F16.CoxeterSystem.geometricRepresentation cs (g * x₀))
    (F16.Glue.geometricRepresentation_apply_injective cs (g * x₀))
  · intro c hc hcp
    refine ⟨?_, (hsign c hc).2 hcp⟩
    rw [hfix', RootApi.mem_rootsIn_map_conj, F16.Glue.geometricRepresentation_inv_apply_apply]
    exact hc
  · intro b hb hbp
    have hc : F16.CoxeterSystem.geometricRepresentation cs (g * x₀)⁻¹ b ∈ rootsIn cs (parabolic cs K) := by
      rw [hfix', RootApi.mem_rootsIn_map_conj] at hb
      exact hb
    refine ⟨_, hc, ?_, F16.Glue.geometricRepresentation_apply_inv_apply cs (g * x₀) b⟩
    rw [← hsign _ hc, F16.Glue.geometricRepresentation_apply_inv_apply]
    exact hbp

theorem inner_pos_preserving_trivial [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) (g : W) (hg : g ∈ fixer cs U)
    (hpos : ∀ b ∈ rootsIn cs (fixer cs U), b ∈ positiveRoots cs →
      F16.CoxeterSystem.geometricRepresentation cs g b ∈ positiveRoots cs) :
    g = 1 := by
  obtain ⟨ρ, hρ⟩ := RootApi.exists_openChamber cs
  have hr : ∀ β ∈ F16.roots cs, (∀ x ∈ (U : Set (B →₀ ℝ)), F16.CoxeterMatrix.geometricForm M β x = 0) →
      F16.CoxeterMatrix.geometricForm M β ρ ≠ 0 :=
    fun β hβ _ => form_ne_zero_of_openChamber cs hρ hβ
  have hu := F70.stab_posSys_simply_transitive_set cs (U : Set (B →₀ ℝ)) ρ ρ hr hr
  refine hu.unique ⟨fun x hx => (RootApi.mem_fixer_iff cs U g).1 hg x hx, ?_⟩
    ⟨fun x _ => F16.Glue.geometricRepresentation_one_apply cs x, ?_⟩
  · intro β hβ hβU
    have hβin : β ∈ rootsIn cs (fixer cs U) :=
      ⟨hβ, (RootApi.rootRefl_mem_fixer_iff cs hβ U).2 hβU⟩
    rcases RootApi.pos_or_neg_mem_positiveRoots cs hβ with h | h
    · have hgβ := hpos β hβin h
      exact iff_of_true ((RootApi.mem_positiveRoots_iff_form_pos cs hρ hgβ.1).1 hgβ)
        ((RootApi.mem_positiveRoots_iff_form_pos cs hρ hβ).1 h)
    · have hnβ : -β ∈ roots cs := h.1
      have hnβin : -β ∈ rootsIn cs (fixer cs U) :=
        ⟨hnβ, by rw [RootApi.rootRefl_neg cs hβ]; exact hβin.2⟩
      have hgβ := hpos (-β) hnβin h
      have h1 := (RootApi.mem_positiveRoots_iff_form_pos cs hρ hgβ.1).1 hgβ
      have h2 := (RootApi.mem_positiveRoots_iff_form_pos cs hρ hnβ).1 h
      rw [map_neg, LinearMap.map_neg₂] at h1
      rw [LinearMap.map_neg₂] at h2
      exact iff_of_false (fun h' => by linarith) (fun h' => by linarith)
  · intro β _ _
    rw [F16.Glue.geometricRepresentation_one_apply]

end F73.Canon
