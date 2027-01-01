/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.FacesInOppositeFrame
import all Library.MilnorTools.NotIsNonnegNegSimpleRoot
import all Library.MilnorTools.TriangularOfRegions
public import Mathlib
public import Library.MilnorTools.IsgnImageInvolution
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.TriangularOfRegions
public import Library.MilnorTools.BTopEqBot
public import Library.MilnorTools.FormComplex
public import Library.MilnorTools.RootPositiveOrNegative
public import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Flats in standard position, and the restriction of a shelling

HAND PROOF.
1. (`standard_coordinates`) Let `Y` be an intersection of reflecting hyperplanes. There is an element of `W` whose fixed space is `Y`. A conjugate of it has a fixed space that is cut out by simple roots. So there are `w ∈ W` and a set `P` of nodes such that `z ∈ Y` if and only if `(α_i, w z) = 0` for all `i ∈ P`.
2. (`standard_rank`) The map `x ↦ ((α_i, x))_(i ∈ P)` is onto, because the fundamental weights are dual to the simple roots. Its kernel is the space cut out by `P`. So the dimension of this space is the rank minus the number of the elements of `P`.
3. (`restrict_intervals`) Let `F_0, F_1, …` be the facets of a complex in a shelling order, and let `R_i` be the least new face of `F_i`. Keep only the vertices with a property `p`. A face with all its vertices in `p` is new at `i` if and only if it lies between `R_i` and `F_i ∩ p`. So the sets `F_i ∩ p` with `R_i ⊆ F_i ∩ p`, in the same order, cover the restricted complex and have the least new faces `R_i`. If they all have the same number `d` of elements, this is a shelling of the restricted complex.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXP7PFLATAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section PaperModel

open Finset FUSS P1OF P1BLC

attribute [local instance] FUSS.FussVtx.linearOrder

open private HXP1BLC2Aux.finrankPF from Library.MilnorTools.TriangularOfRegions

open private HXP1BLCAAux.flatsBelow HXP1BLCAAux.memFlatsBelow from Library.MilnorTools.TriangularOfRegions

open private swapLam from Library.MilnorTools.NotIsNonnegNegSimpleRoot

open private listing_exists from Library.MilnorTools.FacesInOppositeFrame

private theorem standard_coordinates (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ))
    (hY : P2T1.IsFlat Q.cs Y) : ∃ (w : Q.G) (P : Finset Q.B), ∀ z,
      z ∈ Y ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation Q.cs w z) = 0 := by
  classical
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let β := CoxeterMatrix.geometricForm Q.M
  obtain ⟨y, hy⟩ := HXU06.U06oAux.joint_fixer Q (Y : Set (Q.B →₀ ℝ))
  obtain ⟨v, x, P, hv, hfix, _⟩ := HXU06.U06oAux.dominant_fixer Q y
  have gmul (u u' : Q.G) (a : Q.B →₀ ℝ) : σ (u * u') a = σ u (σ u' a) :=
    F16.Glue.geometricRepresentation_mul_apply Q.cs u u' a
  have ginv (u : Q.G) (a : Q.B →₀ ℝ) : σ u⁻¹ (σ u a) = a :=
    F16.Glue.geometricRepresentation_inv_apply_apply Q.cs u a
  have invg (u : Q.G) (a : Q.B →₀ ℝ) : σ u (σ u⁻¹ a) = a :=
    F16.Glue.geometricRepresentation_apply_inv_apply Q.cs u a
  have simple_fixed (i : Q.B) (a : Q.B →₀ ℝ) :
      σ (Q.cs.simple i) a = a ↔ β (simpleRoot i) a = 0 := by
    rw [show σ (Q.cs.simple i) a = a - (2 * β (simpleRoot i) a) • simpleRoot i from
      F16.Glue.geometricRepresentation_simple_apply Q.cs i a]
    have hr : (simpleRoot i : Q.B →₀ ℝ) ≠ 0 :=
      F16.Glue.root_ne_zero Q.cs (HXFUSS.simple_pos Q i).1
    simp [sub_eq_self, smul_eq_zero, hr]
  change σ v x = y at hv
  change ∀ g, σ g y = y ↔ ∀ a ∈ Y, σ g a = a at hy
  change ∀ t, σ t x = x ↔ t ∈ F16.parabolic Q.cs ↑P at hfix
  refine ⟨v⁻¹, P, fun z => ⟨?_, ?_⟩⟩
  · intro hz i hi
    have hx := (hfix _).2 (Subgroup.subset_closure ⟨i, hi, rfl⟩)
    have hyi : σ (v * Q.cs.simple i * v⁻¹) y = y := by
      rw [← hv, gmul, gmul, ginv, hx]
    have hz' := (hy _).1 hyi z hz
    apply (simple_fixed i _).1
    have eq := congrArg (σ v⁻¹) hz'
    simpa only [gmul, ginv] using eq
  · intro hz
    have par_fix (t : Q.G) (ht : t ∈ F16.parabolic Q.cs ↑P) : σ t (σ v⁻¹ z) = σ v⁻¹ z := by
      induction ht using Subgroup.closure_induction with
      | mem t ht =>
        obtain ⟨i, hi, rfl⟩ := ht
        exact (simple_fixed i _).2 (hz i hi)
      | one => exact F16.Glue.geometricRepresentation_one_apply Q.cs _
      | mul a b _ _ ha hb => rw [gmul, hb, ha]
      | inv a _ ha => simpa only [ginv] using (congrArg (σ a⁻¹) ha).symm
    obtain ⟨R, _, hR⟩ := hY
    have memFix (t : Q.G) (a : Q.B →₀ ℝ) : a ∈ PRINTBR.fixSp Q.cs t ↔ σ t a = a := by
      change a ∈ LinearMap.ker (σ t - LinearMap.id) ↔ _
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    have stack (a : Q.B →₀ ℝ) : a ∈ Y ↔ ∀ t ∈ R, σ t a = a := by
      rw [hR]
      simp only [Submodule.mem_iInf, memFix]
    apply (stack z).2
    intro t ht
    have hty := (hy t).2 (fun a ha => (stack a).1 ha t ht)
    have hconj : σ (v⁻¹ * t * v) x = x := by
      rw [gmul, gmul, hv, hty, ← hv, ginv]
    have hz' := par_fix _ ((hfix _).1 hconj)
    simpa only [gmul, invg] using congrArg (σ v) hz'

private theorem standard_rank (Q : CoxFactor) (P : Finset Q.B)
    (Z : Submodule ℝ (Q.B →₀ ℝ))
    (hZ : ∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0) :
    Module.finrank ℝ Z + P.card = Fintype.card Q.B := by
  classical
  let β := CoxeterMatrix.geometricForm Q.M
  let π : (Q.B →₀ ℝ) →ₗ[ℝ] (↥P → ℝ) := LinearMap.pi fun i => β (simpleRoot i.1)
  have hz : LinearMap.ker π = Z := by
    ext x
    rw [LinearMap.mem_ker, hZ]
    exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.1 i.2⟩
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights Q.cs
  have pair (j i : Q.B) : β (simpleRoot i) (ω j) = if i = j then 1 else 0 := hω j i
  have hπ : Function.Surjective π := by
    intro a
    refine ⟨∑ i : P, a i • ω i.1, ?_⟩
    funext i
    change β (simpleRoot i.1) (∑ j : P, a j • ω j.1) = a i
    rw [map_sum, Finset.sum_eq_single i]
    · simp [pair]
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      simp [pair, hne]
    · simp
  have h := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.2 hπ, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, Module.finrank_finsupp_self, hz] at h
  omega

private theorem restrict_intervals {V : Type} [LinearOrder V] (K : Finset (Finset V))
    (hK : IsComplex K) (p : V → Prop) [DecidablePred p] (N : ℕ) (F R : ℕ → Finset V) (d : ℕ)
    (hcover : ∀ S ∈ K, ∃ i < N, S ⊆ F i)
    (hnew : ∀ i < N, R i ⊆ F i ∧ ∀ S, S ⊆ F i →
      ((S ∈ K ∧ ∀ j < i, ¬ S ⊆ F j) ↔ R i ⊆ S))
    (hcard : ∀ i < N, R i ⊆ (F i).filter p → ((F i).filter p).card = d) :
    SHL.Shellable (K.filter (fun S => ∀ v ∈ S, p v)) ∧
      dim (K.filter (fun S => ∀ v ∈ S, p v)) = (d : ℤ) - 1 := by
  classical
  let Kp := K.filter (fun S => ∀ v ∈ S, p v)
  let G (i : ℕ) := (F i).filter p
  let I := {i : Fin N // R i.val ⊆ G i.val}
  let key (i : I) := i.val.val
  have hcx : IsComplex Kp := by
    refine ⟨Finset.mem_filter.mpr ⟨hK.1, by simp⟩, ?_⟩
    intro s hs t ht
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hK.2 s h₁ t ht, fun v hv => h₂ v (ht hv)⟩
  have first (s) (hs : s ∈ Kp) : ∃ i : I, s ⊆ G (key i) ∧ R (key i) ⊆ s ∧
      ∀ j < key i, ¬ s ⊆ F j := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hs
    let h := hcover s h₁
    let i := Nat.find h
    obtain ⟨hiN, hi⟩ := Nat.find_spec h
    have hbefore : ∀ j < i, ¬ s ⊆ F j := fun j hj he =>
      (not_lt_of_ge (Nat.find_min' h ⟨hj.trans hiN, he⟩)) hj
    have hR := ((hnew i hiN).2 s hi).1 ⟨h₁, hbefore⟩
    have hsG : s ⊆ G i := fun v hv => Finset.mem_filter.mpr ⟨hi hv, h₂ v hv⟩
    exact ⟨⟨⟨i, hiN⟩, hR.trans hsG⟩, hsG, hR, hbefore⟩
  have hG (i : I) : G (key i) ∈ Kp := by
    have sF : G (key i) ⊆ F (key i) := Finset.filter_subset _ _
    exact Finset.mem_filter.mpr ⟨(((hnew (key i) i.val.isLt).2 _ sF).2 i.2).1,
      fun v hv => (Finset.mem_filter.mp hv).2⟩
  have hi : SHL.IvShell Kp d := by
    apply HXFUSS.shell_of_key Kp hcx d (G ∘ key) (R ∘ key) key
      (fun i => hcard _ i.val.isLt i.2) hG (fun i => i.2)
    · intro s hs
      obtain ⟨i, h, _⟩ := first s hs
      exact ⟨i, h⟩
    · intro i s hsi hRi
      have hs := hcx.2 _ (hG i) s hsi
      obtain ⟨j, hsj, hRj, hbefore⟩ := first s hs
      refine ⟨j, ?_, hsj⟩
      have hle : key j ≤ key i := le_of_not_gt fun hlt =>
        hbefore (key i) hlt (hsi.trans (Finset.filter_subset _ _))
      have hne : key j ≠ key i := by
        intro he
        apply hRi
        change R (key i) ⊆ s
        rw [← he]
        exact hRj
      exact lt_of_le_of_ne hle hne
    · intro i s hsi hRi j hsj
      have h := ((hnew (key i) i.val.isLt).2 s (hsi.trans (Finset.filter_subset _ _))).2 hRi
      have hle : key i ≤ key j := le_of_not_gt fun hlt =>
        h.2 (key j) hlt (hsj.trans (Finset.filter_subset _ _))
      rcases lt_or_eq_of_le hle with hlt | he
      · exact Or.inr hlt
      · exact Or.inl (Subtype.ext (Fin.ext he.symm))
  obtain ⟨hs, hd⟩ := HXSHCMAux.interval_shellable _ Kp d hcx hi
  change SHL.Shellable Kp ∧ dim Kp = _
  exact ⟨hs, by omega⟩

end PaperModel

end HXP7PFLATAux
