/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorLevels.LabelCounts
import all Library.MilnorLevels.MobiusExists
public import Library.MilnorLevels.LabelCounts
public import Library.MilnorLevels.SignedFixedSpaces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The number of the clusters and the sum over the fixed spaces

HAND PROOF. Let `P(t) = ∑_w t^(dim Fix w)`. The characteristic polynomial of the reflection arrangement is the signed sum over the fixed spaces, so `χ(V, t) = (-1)^n P(-t)` (`chi_top`, from `L93Mol.characteristic_eq_fixed_spaces`). For the flat `V` the
stabilizer is `W` and the pointwise stabilizer is trivial (`cardN_top`, `cardWX_top`). So the formula of `P2T1.unitProof_P2T1` for the number `F(V; m)` of the faces of the type of `V` becomes `F(V; m) |W| = P(mh + 1)` (`card_Fall`). The vectors of a face
are linearly independent, so a face spans `V` if and only if it has `n` elements, that is, if it is a cluster (`span_top`). With the count of the faces by their type (`wordTypeCounts`), the number of the clusters is `F(V; m)`
(`card_clusters`); the two sides use opposite colourings.

FIDELITY. This is a support file; it states no printed result. The count of the clusters that the paper on Milnor fibres prints has its Lean statement in the folder `MilnorFibres`.
-/

namespace HXD1CNT

open F1 F16 FUSS P1OF

open scoped BigOperators

set_option linter.unusedSectionVars false

set_option linter.unusedDecidableInType false

set_option linter.unusedFintypeInType false

set_option linter.deprecated false

noncomputable section

open private labelTypeCount wordTypeCounts from Library.MilnorLevels.LabelCounts

open private exists_mobius from Library.MilnorLevels.MobiusExists

section Sum

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "Sp" => Submodule ℝ (B →₀ ℝ)

local notation "Fx" => PRINTBR.fixSp cs

/-- `P(t) = ∑_w t^(dim Fix w)`. -/
def P (t : ℤ) : ℤ := ∑ w : W, t ^ Module.finrank ℝ (Fx w)

/-- `χ(V, t) = (-1)^n P(-t)`. -/
theorem chi_top {μ : Sp → Sp → ℤ} (hμ : P2T1.IsMobius cs μ) (t : ℤ) :
    P2T1.chiX cs μ ⊤ t = (-1) ^ Fintype.card B * P cs (-t) := by
  have h := HXP2C2PFAux.chiPoly_eval cs μ ⊤ t
  rw [L93Mol.characteristic_eq_fixed_spaces cs μ hμ] at h
  have h2 : ((P2T1.chiX cs μ ⊤ t : ℤ) : ℂ) = (((-1) ^ Fintype.card B * P cs (-t) : ℤ) : ℂ) := by
    rw [← h]
    simp [P, Polynomial.eval_finsetSum]
  exact_mod_cast h2

variable (χ : Bicolouring cs)

theorem cardN_top : P2T1.cardN cs (⊤ : Sp) = Fintype.card W := by
  unfold P2T1.cardN
  have : {u : W | (⊤ : Sp).map (CoxeterSystem.geometricRepresentation cs u) = ⊤} = Set.univ := by
    refine Set.eq_univ_of_forall fun u => ?_
    refine top_unique fun x _ => ⟨HXPRINTBR.sg cs u⁻¹ x, trivial, HXPRINTBR.sg_sg_inv cs u x⟩
  rw [this, Set.ncard_univ, Nat.card_eq_fintype_card]

theorem fix_top_iff (w : W) : Fx w = ⊤ ↔ w = 1 := by
  constructor
  · intro ht
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro v
    change HXPRINTBR.sg cs w v = HXPRINTBR.sg cs 1 v
    rw [HXPRINTBR.sg_one]
    exact HXPRINTBR.mem_fix.mp (by rw [ht]; exact Submodule.mem_top)
  · rintro rfl
    exact top_unique fun v _ => HXPRINTBR.fix_one cs v

theorem cardWX_top : P2T1.cardWX cs (⊤ : Sp) = 1 := by
  unfold P2T1.cardWX
  have : {u : W | ∀ x ∈ (⊤ : Sp), CoxeterSystem.geometricRepresentation cs u x = x} = {1} := by
    ext u
    rw [Set.mem_singleton_iff, ← fix_top_iff cs u]
    exact ⟨fun h => top_unique fun x hx => HXPRINTBR.mem_fix.2 (h x hx), fun h x _ => HXPRINTBR.mem_fix.1 (by rw [h]; trivial)⟩
  rw [this]; simp

/-- `F(V; m) |W| = P(m h + 1)`. -/
theorem card_Fall (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) :
    (P2L3.Fall cs χ (⊤ : Sp) m : ℤ) * Fintype.card W = P cs ((m : ℤ) * P2L2.hC χ + 1) := by
  obtain ⟨μ, hμ⟩ := exists_mobius cs
  have h := (P2T1.unitProof_P2T1 B W M cs χ hir μ hμ ⊤ ⟨∅, by simp, by simp⟩ m hm).2.1
  rw [cardN_top, cardWX_top, chi_top cs hμ, finrank_top, Module.finrank_finsupp_self, mul_one, ← mul_assoc, ← mul_pow] at h
  rw [h]
  norm_num
  congr 1; ring

theorem type_top (A : Sp) : P2L2.SameType cs ⊤ A ↔ A = ⊤ := by
  constructor
  · rintro ⟨u, rfl⟩
    exact top_unique fun x _ => ⟨HXPRINTBR.sg cs u⁻¹ x, trivial, HXPRINTBR.sg_sg_inv cs u x⟩
  · rintro rfl
    exact ⟨1, (top_unique fun x _ => ⟨HXPRINTBR.sg cs 1⁻¹ x, trivial, HXPRINTBR.sg_sg_inv cs 1 x⟩).symm⟩

end Sum

section Count

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Sp" => Submodule ℝ (B →₀ ℝ)

local notation "Label" => (B →₀ ℝ) × ℕ

/-- A face spans `V` exactly when it is a cluster. -/
theorem span_top (hir : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {f : Finset Label} (hf : f ∈ gammaP χ m) :
    P1BLC.spanPts (pf χ f 1) = (⊤ : Sp) ↔ f.card = Fintype.card B := by
  classical
  have hli := (P1L44S.unitProof_P1L44S B W M cs hir χ m hm).1 f hf
  have h2 : LinearIndependent ℝ (fun a : f => CoxeterSystem.geometricRepresentation cs 1 (lamL χ a.1)) := by
    simpa using hli
  have hs : P1BLC.spanPts (pf χ f 1) =
      Submodule.span ℝ (Set.range fun a : f => CoxeterSystem.geometricRepresentation cs 1 (lamL χ a.1)) := by
    unfold P1BLC.spanPts
    apply congrArg (Submodule.span ℝ)
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.1 (Finset.mem_coe.1 hx)
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hv
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact Finset.mem_coe.2 (P1FCP.mem_image_any.2 ⟨_, P1FCP.mem_image_any.2 ⟨a, a.property, rfl⟩, rfl⟩)
  have hd : Module.finrank ℝ (P1BLC.spanPts (pf χ f 1)) = f.card := by
    rw [hs, finrank_span_eq_card h2]; simp
  constructor
  · intro h
    rw [← hd, h, finrank_top, Module.finrank_finsupp_self]
  · intro h
    exact Submodule.eq_top_of_finrank_eq (by rw [hd, h, Module.finrank_finsupp_self])

/-- The number of the clusters is `F(V; m)`. -/
theorem card_clusters (hir : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) :
    {C : Finset Label | IsCl χ m C}.ncard = P2L3.Fall cs (P1T51B.swapC χ) (⊤ : Sp) m := by
  classical
  rw [← (wordTypeCounts cs χ hir hm ⊤).1]
  unfold labelTypeCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext C
  simp only [Set.mem_setOf_eq, Finset.coe_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (type_top cs _).2 ((span_top hir χ hm h1).2 h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (span_top hir χ hm h1).1 ((type_top cs _).1 h2)⟩

end Count

end

end HXD1CNT
