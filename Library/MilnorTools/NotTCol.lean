/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.ZeroPairingForCompat
public import Library.MilnorTools.MultipleOfRidgeOrthogonal
public import Library.MilnorTools.ZeroPairingForCompat
public import Mathlib
public import Library.MilnorTools.PropositionOfAir
public import Library.MilnorTools.ThetaSurjective
public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.NegSimpleCoord
public import Library.MilnorTools.ProdOtherColourFundW
public import Library.MilnorTools.ImageEraseOfInjOn
public import Library.MilnorTools.BasisFromLinkCycles
public import Library.MilnorTools.UniqueClusterOfCardEq
public import Library.MilnorTools.TauImageLabels

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Partner elements and the folding of the vectors `g^C_a` at a wall

HAND PROOF. For a cluster `C` and a label `a`, the vector `g = g^C_a` is defined by `(l_b, g) = β_a(l_b)` for all `b ∈ C`. The theorem `partners_folds` has three parts, for an irreducible finite `W`.
(1) For clusters `C`, `D` there is exactly one element `ρ` of `W` that is a partner: `(l_b, ρ l_e) = β_e(l_b)` for `b ∈ C`, `e ∈ D`. Existence and uniqueness are `partner_exists` and `partner_unique` of earlier files.
(2) For each `C` and `a` there is exactly one `g^C_a`. The label `a` is in a cluster `D` (`pair_cluster`: a set of pairwise compatible labels extends to a cluster), and `g = ρ l_a` with the partner `ρ` of `C` and `D` is a solution. It is unique because the vectors `l_b`, `b ∈ C`, separate the points of `V` (`eq_of_cluster_pairings`).
(3) At a wall between `C` and `C'` with the root `r`, the vectors `g^C'_e`, `e ∈ D`, are all equal to the `g^C_e`, or all of them are the images of the `g^C_e` under the reflection in `r`. This is `fold_solutions_of_gramLabel` of an earlier file.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P6V
end P6V

namespace P6SEC3

open F1 F16 P6V Classical

attribute [local instance] F16.CPFVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `d_a`: `0` for a label of the last two columns (`SUP1.Terminal`: `α_k`, `k` white, or `-α_k`, `k` black), and `c_w a`
otherwise. -/
noncomputable def dvec (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  if SUP1.Terminal χ a then 0 else CoxeterSystem.geometricRepresentation cs (χ.prod false) a

/-- `ν(a, b) = min{(d_a, l_b), (d_b, l_a)}`. -/
noncomputable def nu (χ : Bicolouring cs) (a b : B →₀ ℝ) : ℝ :=
  min (F16.CoxeterMatrix.geometricForm M (dvec χ a) (lpt χ b)) (F16.CoxeterMatrix.geometricForm M (dvec χ b) (lpt χ a))

/-- `g` is the vector `g^C_a`: `(g, l_b) = β_a(l_b)` for every `b ∈ C`. -/
def IsG (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (a g : B →₀ ℝ) : Prop :=
  ∀ b ∈ C, F16.CoxeterMatrix.geometricForm M (lpt χ b) g = beta χ a b

variable [Finite W]

/-- Corollary 3.15: all partner elements exist, and at every wall the vectors `g^C_e`, `e ∈ D`, all stay or are all reflected
in the root of the wall. -/
def PartnersAndFolds (χ : Bicolouring cs) : Prop :=
  (∀ C ∈ clusters χ, ∀ D ∈ clusters χ, ∃! ρ : W, Partner χ C D ρ) ∧
  (∀ C ∈ clusters χ, ∀ a ∈ aPos cs, ∃! g, IsG χ C a g) ∧
  ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, ∀ D ∈ clusters χ, ∀ r : B →₀ ℝ, IsWall χ C C' r →
    ∀ v v' : (B →₀ ℝ) → (B →₀ ℝ), (∀ e ∈ D, IsG χ C e (v e)) → (∀ e ∈ D, IsG χ C' e (v' e)) →
      (∀ e ∈ D, v' e = v e) ∨ (∀ e ∈ D, v' e = reflectIn M r (v e))

end Defs

end P6SEC3

namespace HXP6SEC3Aux

open F1 F16 P6V Classical P6SEC3

open private column_data terminal_iff zero_pairing_for_compat compat_of_near wall_at_label cluster_labels extend_face single_wall_pair from Library.MilnorTools.ZeroPairingForCompat

attribute [local instance] F16.CPFVtx.linearOrder

set_option maxHeartbeats 1000000

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "V" => (B →₀ ℝ)

theorem compat_symm {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) : Compat χ a b ↔ Compat χ b a :=
  (F49.compat_c1 cs χ).1 a ha b hb

theorem isG_unique (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a g g' : V} (hg : IsG χ C a g)
    (hg' : IsG χ C a g') : g = g' := by
  apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
  intro b hb
  rw [F16.Glue.geometricForm_comm g, F16.Glue.geometricForm_comm g', hg b hb, hg' b hb]

theorem in_cluster {S : Finset V} (h1 : S ⊆ aPos cs) (h2 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Compat χ a b) :
    ∃ D ∈ clusters χ, S ⊆ D := extend_face ((F16.CpfApi.mem_gammaC_iff χ S).mpr ⟨h1, h2⟩)

theorem pair_cluster {a a' : V} (ha : a ∈ aPos cs) (ha' : a' ∈ aPos cs) (h : a = a' ∨ Compat χ a a') :
    ∃ D ∈ clusters χ, a ∈ D ∧ a' ∈ D := by
  obtain ⟨D, hD, hS⟩ := in_cluster (χ := χ) (S := {a, a'}) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · rw [Finset.mem_singleton.mp hx]; exact ha') (by
      intro x hx y hy hxy
      have hsym := compat_symm (χ := χ) ha ha'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact h.resolve_left hxy
      · exact hsym.mp (h.resolve_left hxy.symm)
      · exact absurd rfl hxy)
  exact ⟨D, hD, hS (Finset.mem_insert_self _ _), hS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

theorem partners_folds (hirr : IsIrreducible M) : PartnersAndFolds χ := by
  refine ⟨fun C hC D hD => ?_, fun C hC a ha => ?_, fun C hC C' hC' D hD r hw v v' hv hv' => ?_⟩
  · obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hD
    exact ⟨ρ, hρ, fun ρ' h' => HXP6JUAux.partner_unique hirr hC hD h' hρ⟩
  · obtain ⟨D, hD, haD, _⟩ := pair_cluster (χ := χ) ha ha (Or.inl rfl)
    obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hD
    exact ⟨σ ρ (lpt χ a), fun b hb => hρ b hb a haD, fun g' hg' => isG_unique hirr hC hg' fun b hb => hρ b hb a haD⟩
  · exact HXP6S2Aux.fold_solutions_of_gramLabel hirr (HXP6S2Aux.gramLabel_of_compatible hirr) hC hC' hD hw hv hv'

end HXP6SEC3Aux
