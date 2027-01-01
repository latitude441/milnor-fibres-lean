/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.ConjZp
import all Library.MilnorTools.PathConnOfNull
import all Library.MilnorTools.PcSwOne
import all Library.MilnorTools.RotToPMul
public import MilnorFibres.ShortProofs.AllLevelsChordLink

@[expose] public section

/-!
# The coloured roots and the cones of the fan, for every level `m ≥ 1`

The proofs below are those of the theorems for `m ≥ 2` with the same names (without `LV1.`), with the changes that `m = 1` needs. They are steps for `AppendixAllLevels.lean` and `RetractAllLevels.lean`, which have the statements and the words.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000
port_level ROTLEV.sets_proof

port_deps ROTHTY.lw_rowsM Fr1X.zc_inj Fr1X.rot_mem N3Mixed.fanP_two
namespace LV1.ROTHTY
open _root_.ROTHTY
open Module F1 F16 F74 F18 FUSS P1OF ROTCM FUSSRAY
open scoped ContinuousMap
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
section
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ}
include hχ in
theorem lw_rowsM (hm : 1 ≤ m) (D : Set Q.G) (H : Set (ℕ × Q.G)) :
    LW (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) (finrank ℂ (ROTLEV.EM Q.cs χ m D H)) ∧ REM8.IsHCM (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨Φ, hF⟩ := LEVONE.kx_fan Q.irr χ hm
  let H' : Set (ℕ × Q.G) := ((fun g => ((0 : ℕ), g)) '' D) ∪ H
  have hD : (fun g => R3EVEN.fuAct Q.cs g) '' D ∪ rotT χ m '' H = rotT χ m '' H' := by
    rw [Set.image_union, Set.image_image]; rfl
  have hK : orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H) = orbitS (P1OF.cpfL Q.cs χ m) (rotT χ m '' H') := by
    rw [FUSSRED.orbitS_part (FUSSRED.mem_on Q hχ hm1 D), hD]
  let ℋ : Set ((FUSSRED.Cop Bool (FussVtx Q.B) → FUSSRED.Cop Bool (FussVtx Q.B)) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))) :=
    (fun p => (FUSSRED.lft fun _ => rotT χ m p, FUSSRED.lin Q (-FUSSRED.ang Q χ m p.1) p.2)) '' H'
  have hT := traceS hF.1 ℋ
    (by
      rintro _ ⟨p, _, rfl⟩ c hc ⟨b, v⟩ ha
      exact FUSSRED.ray_row' Q hχ hm1 b p (FUSSRED.fan_vert Q hχ hm1 hF hc ha))
    (by
      rintro _ ⟨p, _, rfl⟩ c hc
      exact FUSSRED.fan_rot Q hF p hc)
  have e1 : Prod.fst '' ℋ = FUSSRED.lft '' ((fun T => fun _ : Bool => T) '' (rotT χ m '' H')) := by simp only [ℋ, Set.image_image]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ℋ, LinearMap.ker (σ - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) = eigS χ m (fixSet Q.cs D) H := by
    ext z
    rw [fix_iff, mem_eigS, FUSSRED.mem_YC]
    constructor
    · intro h
      have h' : ∀ p ∈ H', FUSSRED.lin Q (-FUSSRED.ang Q χ m p.1) p.2 z = z := fun p hp => h.2 _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨fun g hg => ?_, fun p hp => (FUSSRED.lin_fix Q _ _ z).1 (h' p (Or.inr hp))⟩
      have := (FUSSRED.lin_fix Q _ _ z).1 (h' (0, g) (Or.inl ⟨g, hg, rfl⟩))
      rw [this]; unfold FUSSRED.ang; rw [rotL_apply]; simp
    · rintro ⟨h1, h2⟩
      refine ⟨Submodule.mem_top, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine (FUSSRED.lin_fix Q _ _ z).2 ?_
      rcases hp with ⟨g, hg, rfl⟩ | hp
      · rw [h1 g hg]; unfold FUSSRED.ang; rw [rotL_apply]; simp
      · exact h2 p hp
  rw [e1, e2] at hT
  have hcx := cpf_cx Q hχ hm1
  have i0 := half_eqM (𝒯 := (fun T => fun _ : Bool => T) '' (rotT χ m '' H')) hF.1.1 hF.2.1 false
  have i1 := half_eqM (𝒯 := (fun T => fun _ : Bool => T) '' (rotT χ m '' H')) hF.1.1 hF.2.1 true
  rw [FUSSRED.at_const, ← hK] at i0 i1
  have hKc : IsComplex (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) := hK ▸ orbitS_isComplex hcx
  exact lw_halves hT (FUSSRED.hf_cover hF.1.1 hF.2.1) (FUSSRED.hf_disj hF.1.1 hF.2.1) hKc _ _ i0 i1 (ROTLEV.finrank_EM Q.cs χ m D H)
    (LV1.ROTLEV.sets_proof Q.B Q.G Q.M Q.cs Q.irr χ m hm D H).1.1.2.2
end
end LV1.ROTHTY
namespace LV1.Fr1X
open _root_.Fr1X
open F1 F16 F74 F18 FUSS P1OF ROTCM FUSSRAY FUSSRED F16.Glue L101E8GRP L101E8E3
open scoped TensorProduct
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder
section
variable (Q' : CoxFactor) {χ : Bicolouring Q'.cs} (hχ : Q'.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)
local notation "XX" => P1OF.cpfL Q'.cs χ m
local notation "Vx" => FUSS.FussVtx Q'.B
local notation "V2" => ((Q'.B →₀ ℝ) × (Q'.B →₀ ℝ))
include hm in
theorem zc_inj {s s' : Finset Vx} (hs : s ∈ XX) (hs' : s' ∈ XX) (h : zc Q' χ m s = zc Q' χ m s') : s = s' := by
  obtain ⟨Φ, hF⟩ := LEVONE.kx_fan Q'.irr χ hm
  have h1 := (N3Mixed.thE Q'.B).symm.injective h
  exact Finset.Subset.antisymm (sub_of_zs Q' hF hs hs' h1) (sub_of_zs Q' hF hs' hs h1.symm)

include hm in
theorem rot_mem (p : ℕ × Q'.G) {s : Finset Vx} (hs : s ∈ XX) : s.image (rotT χ m p) ∈ XX := by
  obtain ⟨Φ, hF⟩ := LEVONE.kx_fan Q'.irr χ hm
  have h := FUSSRED.fan_rot Q' hF p ((hF.2.1 false s).2 hs)
  rw [← hF.2.1 false]
  convert h using 1
  rw [Finset.image_image, Finset.image_image]; rfl
end
end LV1.Fr1X
namespace LV1.N3Mixed
open _root_.N3Mixed
open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
section
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M) (χ : Bicolouring cs)
include hI in
theorem fanP_two (m : ℕ) (hm : 1 ≤ m) : FanP cs χ m := by
  obtain ⟨Φ, hΦ⟩ := LEVONE.kx_fan hI χ hm
  intro f hf f' hf' h
  letI := FUSSRED.Cop.linearOrder (κ := Bool) (V := FussVtx B)
  exact fan_sub hΦ.1 (e := FUSSRED.Cop.mk false) (fun a b hab => (FUSSRED.Cop.mk.inj hab).2) ((hΦ.2.1 false f).2 hf) ((hΦ.2.1 false f').2 hf') h
end
end LV1.N3Mixed
