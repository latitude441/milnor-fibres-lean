/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorLevels.MobiusExists
import all Library.MilnorLevels.SubtypeSums
public import Library.MilnorLevels.MobiusExists
public import Library.MilnorLevels.SubtypeSums
public import Library.MilnorTools.MonicDegreeOfUniqueTop
public import Library.MilnorTools.ReflApply

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The characteristic polynomial of the arrangement as a sum over the group

HAND PROOF. (1) `fixedSpace_isFlat`: `w` is a product of reflections that fix `Fix(w)` (Steinberg), so `Fix(w)` is the intersection of the mirrors that hold it. (2) Let `ε` be the character with `ε = -1` on the simple reflections, so
`ε = -1` on each reflection. For a flat `Y ≠ V` take a reflection `t` that fixes `Y`; `w ↦ wt` pairs opposite signs in the stabilizer of `Y`. So `∑_(w fixes Y) ε(w)` is `1` for `Y = V` and `0` for the other flats (`sum_sign_stabilizer`). (3) The
Möbius values `μ(V, Z)` have the same sums over `Z ⊇ Y`, and such sums determine a function on a finite poset (`eq_of_upper_sums`). So `μ(V, Z)` is the sum of `ε(w)` over the `w` with `Fix(w) = Z`, and
`χ(t) = ∑_w ε(w) t^(dim Fix w)` (`characteristic_eq_signed_fixed_spaces`). (4) `ε(w) = (-1)^ℓ(w)` with the reflection length `ℓ` (`reflectionSign_eq_pow`), and by Carter `ℓ(w) + dim Fix(w) = n`. So
`χ(t) = (-1)^n ∑_w (-t)^(dim Fix w)` (`characteristic_eq_fixed_spaces`).

FIDELITY. This is a support file; it states no printed result.
-/

open scoped BigOperators

namespace L93Mol

open Polynomial

section FixedSpaces

attribute [local instance low] Classical.propDecidable

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "V" => Submodule ℝ (B →₀ ℝ)

local notation "Fix" => PRINTBR.fixSp cs

omit [DecidableEq B] [DecidableEq W] in
/-- The fixed space of any group element is a flat of its reflection arrangement. -/
theorem fixedSpace_isFlat (w : W) : P2T1.IsFlat cs (Fix w) := by
  classical
  let T : Finset W := Finset.univ.filter fun t => cs.IsReflection t ∧ Fix w ≤ Fix t
  have hT (t : W) : t ∈ T ↔ cs.IsReflection t ∧ Fix w ≤ Fix t := by simp [T]
  refine ⟨T, fun t ht => ((hT t).mp ht).1, le_antisymm ?_ ?_⟩
  · exact le_iInf₂ fun t ht => ((hT t).mp ht).2
  · intro v hv
    simp only [Submodule.mem_iInf] at hv
    obtain ⟨reflection_action, stabilizer⟩ := W2.unitProof_W2 B W M cs
    have hw := (stabilizer (Fix w : Set (B →₀ ℝ)) w).mp (fun x hx => HXPRINTBR.mem_fix.mp hx)
    apply HXPRINTBR.mem_fix.mpr
    refine Subgroup.closure_induction (p := fun g _ => HXPRINTBR.sg cs g v = v) ?_ ?_ ?_ ?_ hw
    · intro t ht
      obtain ⟨r, hr, hrefl, horth⟩ := ht
      have hrt : cs.IsReflection t := by
        obtain ⟨a, i, _, he⟩ := hrefl
        exact ⟨a, i, he⟩
      have hle : Fix w ≤ Fix t := fun x hx => HXPRINTBR.mem_fix.mpr (by
        simpa [horth x hx] using reflection_action r t hr hrefl x)
      exact HXPRINTBR.mem_fix.mp (hv t ((hT t).mpr ⟨hrt, hle⟩))
    · exact HXPRINTBR.sg_one cs v
    · intro g k _ _ hg hk
      rw [HXPRINTBR.sg_mul, hk, hg]
    · intro g _ hg
      exact (congrArg (HXPRINTBR.sg cs g⁻¹) hg).symm.trans (HXPRINTBR.sg_inv_sg cs g v)

omit [Fintype B] [DecidableEq B] in
private theorem simpleSignLiftable : M.IsLiftable (fun _ => (-1 : ℤ)) := by
  intro i j
  norm_num

/-- The sign character sending each simple reflection to `-1`. -/
def reflectionSign : W →* ℤ := cs.lift ⟨fun _ => -1, simpleSignLiftable⟩

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
theorem reflectionSign_simple (i : B) : reflectionSign cs (cs.simple i) = -1 :=
  cs.lift_apply_simple simpleSignLiftable i

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
theorem reflectionSign_reflection {t : W} (ht : cs.IsReflection t) : reflectionSign cs t = -1 := by
  obtain ⟨w, i, rfl⟩ := ht
  calc
    _ = -(reflectionSign cs (w * w⁻¹)) := by
      simp only [map_mul, reflectionSign_simple, mul_neg, mul_one, neg_mul]
    _ = -1 := by simp

omit [Fintype B] [DecidableEq B] in
/-- Multiplication by a reflection pairs opposite signs in every proper flat stabilizer. -/
theorem sum_sign_stabilizer (Y : V) (hY : P2T1.IsFlat cs Y) :
    (∑ w : W, if Y ≤ Fix w then reflectionSign cs w else 0) = if Y = ⊤ then 1 else 0 := by
  classical
  by_cases htop : Y = ⊤
  · subst Y
    have hw (w : W) : (⊤ : V) ≤ Fix w ↔ w = 1 := by
      constructor
      · intro hw
        apply F16.Glue.geometricRepresentation_injective cs
        apply LinearMap.ext
        intro v
        change HXPRINTBR.sg cs w v = HXPRINTBR.sg cs 1 v
        rw [HXPRINTBR.sg_one]
        exact HXPRINTBR.mem_fix.mp (hw (Submodule.mem_top : v ∈ (⊤ : V)))
      · rintro rfl v -
        exact HXPRINTBR.fix_one cs v
    simp [hw]
  · obtain ⟨A, hA, hEq⟩ := hY
    have hNE : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun he => htop (by simpa [he] using hEq))
    obtain ⟨t, ht⟩ := hNE
    have htY : Y ≤ Fix t := hEq ▸ iInf₂_le t ht
    let f : W → ℤ := fun w => if Y ≤ Fix w then reflectionSign cs w else 0
    have hle (w : W) : Y ≤ Fix (t * w) ↔ Y ≤ Fix w := by
      have htfix (v : B →₀ ℝ) (hv : v ∈ Y) : HXPRINTBR.sg cs t v = v :=
        HXPRINTBR.mem_fix.mp (htY hv)
      constructor
      · intro hw v hv
        apply HXPRINTBR.mem_fix.mpr
        apply F16.Glue.geometricRepresentation_apply_injective cs t
        rw [← HXPRINTBR.sg_mul, htfix v hv]
        exact HXPRINTBR.mem_fix.mp (hw hv)
      · intro hw v hv
        exact HXPRINTBR.mem_fix.mpr (by rw [HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp (hw hv), htfix v hv])
    have hneg (w : W) : f (t * w) = -f w := by
      simp only [f, hle, map_mul, reflectionSign_reflection cs (hA t ht), neg_one_mul]
      split_ifs <;> simp
    have hsum : (∑ w : W, f w) = -(∑ w : W, f w) := by
      calc
        (∑ w : W, f w) = ∑ w : W, f (t * w) := (Equiv.sum_comp (Equiv.mulLeft t) f).symm
        _ = -(∑ w : W, f w) := by simp only [hneg, Finset.sum_neg_distrib]
    change (∑ w : W, f w) = _
    rw [ite_eq_right htop]
    omega

/-- Upper-interval sums determine a function on a finite partial order. -/
private theorem eq_of_upper_sums {α : Type*} [Fintype α] [PartialOrder α] (f g : α → ℤ)
    (h : ∀ a, (∑ b, if a ≤ b then f b else 0) = ∑ b, if a ≤ b then g b else 0) (a : α) :
    f a = g a := by
  classical
  let : WellFoundedGT α := Finite.to_wellFoundedGT
  induction a using WellFoundedGT.induction with
  | ind a ih =>
    apply sub_eq_zero.mp
    calc
      f a - g a = ∑ b, if a ≤ b then f b - g b else 0 := by
        symm
        rw [Finset.sum_eq_single a]
        · rw [ite_eq_left le_rfl]
        · intro b _ hba
          by_cases hab : a ≤ b
          · rw [ite_eq_left hab, ih b (lt_of_le_of_ne hab hba.symm), sub_self]
          · rw [ite_eq_right hab]
        · simp
      _ = (∑ b, if a ≤ b then f b else 0) - ∑ b, if a ≤ b then g b else 0 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun b _ => by by_cases hab : a ≤ b <;> simp [hab])
      _ = 0 := sub_eq_zero.mpr (h a)

private theorem sum_by_fiber {ι α R : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [Semiring R]
    (p : ι → α) (f : ι → R) (g : α → R) :
    (∑ b, (∑ a, if p a = b then f a else 0) * g b) = ∑ a, f a * g (p a) := by
  classical
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => by simp)

open private sum_subtype_filter from Library.MilnorLevels.SubtypeSums

omit [DecidableEq B] in
/-- The ambient characteristic polynomial is the signed enumerator of fixed spaces. -/
theorem characteristic_eq_signed_fixed_spaces (μ : V → V → ℤ) (hμ : P2T1.IsMobius cs μ) :
    P2PF.chiPoly cs μ ⊤ =
      ∑ w : W, C (reflectionSign cs w : ℂ) * X ^ Module.finrank ℝ (Fix w) := by
  classical
  let Flat := {Z : V // P2T1.IsFlat cs Z}
  let : Fintype Flat := (HXP2L1FAux.finite_flats cs).fintype
  let : DecidableEq Flat := Classical.decEq _
  let F : W → Flat := fun w => ⟨Fix w, fixedSpace_isFlat cs w⟩
  let f : Flat → ℤ := fun Z => ∑ w : W, if F w = Z then reflectionSign cs w else 0
  have htop : P2T1.IsFlat cs (⊤ : V) := ⟨∅, by simp, by simp⟩
  let topFlat : Flat := ⟨⊤, htop⟩
  have hμupper (Y : Flat) :
      (∑ Z : Flat, if Y.1 ≤ Z.1 then μ ⊤ Z.1 else 0) = if Y.1 = ⊤ then 1 else 0 := by
    by_cases hY : Y.1 = ⊤
    · have hle (Z : Flat) : Y.1 ≤ Z.1 ↔ Z = topFlat := by
        rw [hY, top_le_iff]
        exact ⟨fun hz => Subtype.ext hz, fun hz => congrArg Subtype.val hz⟩
      simp only [hle]
      simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hY, topFlat] using hμ.1 _ htop
    · have hz := hμ.2 ⊤ Y.1 htop Y.2 le_top hY
      rw [sum_subtype_filter (P2T1.IsFlat cs) (fun Z => Y.1 ≤ Z ∧ Z ≤ ⊤)] at hz
      simpa only [le_top, and_true, ite_eq_right hY] using hz
  have hfupper (Y : Flat) :
      (∑ Z : Flat, if Y.1 ≤ Z.1 then f Z else 0) = if Y.1 = ⊤ then 1 else 0 := by
    have hs := sum_by_fiber F (reflectionSign cs) (fun Z => if Y.1 ≤ Z.1 then (1 : ℤ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at hs
    exact hs.trans (sum_sign_stabilizer cs Y.1 Y.2)
  have hfμ (Y : Flat) : f Y = μ ⊤ Y.1 :=
    eq_of_upper_sums f (fun Z : Flat => μ ⊤ Z.1) (fun Z => (hfupper Z).trans (hμupper Z).symm) Y
  unfold P2PF.chiPoly
  rw [sum_subtype_filter (P2T1.IsFlat cs) (fun Z => Z ≤ ⊤)]
  simp only [le_top, ite_true, ← hfμ]
  simp only [f, Int.cast_sum, map_sum, apply_ite, Int.cast_zero, C_0]
  simpa only [F] using
    sum_by_fiber F (fun w => C (reflectionSign cs w : ℂ)) (fun Z => X ^ Module.finrank ℝ Z.1)

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
/-- The reflection sign is `(-1)` raised to the reflection length. -/
theorem reflectionSign_eq_pow (w : W) : reflectionSign cs w = (-1) ^ F9.reflLength cs w := by
  have hprod (l : List W) (hl : ∀ t ∈ l, cs.IsReflection t) :
      reflectionSign cs l.prod = (-1) ^ l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.prod_cons, map_mul, List.length_cons, pow_succ']
      rw [reflectionSign_reflection cs (hl a (by simp)), ih (fun t ht => hl t (by simp [ht]))]
  obtain ⟨l, hlen, hl, hw⟩ := F9.Carter.exists_list_reflLength cs w
  rw [← hlen, ← hw]
  exact hprod l hl

omit [DecidableEq B] in
/-- The ambient characteristic polynomial is the parity transform of the fixed-space enumerator. -/
theorem characteristic_eq_fixed_spaces (μ : V → V → ℤ) (hμ : P2T1.IsMobius cs μ) :
    P2PF.chiPoly cs μ ⊤ =
      C ((-1 : ℂ) ^ Fintype.card B) * (∑ w : W, X ^ Module.finrank ℝ (Fix w)).comp (-X) := by
  classical
  rw [characteristic_eq_signed_fixed_spaces cs μ hμ]
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_neg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hc : F9.reflLength cs w + Module.finrank ℝ (Fix w) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs w
  have hs : (reflectionSign cs w : ℂ) = (-1) ^ F9.reflLength cs w := by
    exact_mod_cast reflectionSign_eq_pow cs w
  rw [hs, ← hc, neg_eq_neg_one_mul z, mul_pow, pow_add]
  let k := Module.finrank ℝ (Fix w)
  have hkk : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (-1 : ℂ) ^ F9.reflLength cs w * (((-1 : ℂ) ^ k * (-1) ^ k) * z ^ k) := by
      rw [hkk, one_mul]
    _ = _ := by dsimp [k]; ring

end FixedSpaces

end L93Mol

open private HXP1K57BAux.exists_mobius from Library.MilnorLevels.MobiusExists
