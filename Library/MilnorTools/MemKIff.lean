/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RootImage

@[expose] public section

/-!
# Positive roots are combinations of the extreme ones

HAND PROOF. `𝒦(S)` is the cone of the finite combinations of elements of `S` with coefficients `≥ 0` (`mem_K_iff`).
(1) `ext_gen`. Let `T` be a finite set of non-zero vectors with coordinates `≥ 0`, no two of them positive multiples of each other. An element is extreme if it is not in the cone of the others. Then each element is in the cone of the extreme elements. The proof is by induction on `|T|`. If `r` is extreme, there is nothing to do. If `r` is in the cone of the others, remove it. By induction,
`r` is in the cone of the extreme elements of `T ∖ {r}`, so it is enough that each of these, `x`, is extreme in `T`. If it is not, then `x = α r + y` and `r = β x + y'`, with `y`, `y'` in the cone of the remaining elements. So `x = αβ x + (α y' + y)`. If `αβ < 1`, then `x` is in the cone of the remaining elements, which is a contradiction. If `αβ ≥ 1`, all the coordinates are `≥ 0`, so `y' = 0`
and `r = β x` with `β > 0`; this is excluded.
(2) `pos_proved` applies (1) to the finite set of the positive roots `PhiP cs χ f`: roots have length 1, so they are not zero, and a positive multiple of a root that is a root is the same root.
(3) `dich_proved`: the image of a positive root under an element of `W` is a root, so it is positive or negative, and not both, because it is not zero.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open scoped NNReal

namespace P1MIN1

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

local notation "𝒦" => Submodule.span ℝ≥0

section Cone

variable {ι : Type}

/-- A vector with nonnegative coefficients. -/
def Nonneg (v : ι →₀ ℝ) : Prop := ∀ i, 0 ≤ v i

/-- Membership in the `ℝ≥0`-span is the finite nonnegative-combination form. -/
theorem mem_K_iff (S : Set (ι →₀ ℝ)) (v : ι →₀ ℝ) :
    v ∈ 𝒦 S ↔ ∃ (s : Finset (ι →₀ ℝ)) (c : (ι →₀ ℝ) → ℝ),
      (↑s : Set (ι →₀ ℝ)) ⊆ S ∧ (∀ x ∈ s, 0 ≤ c x) ∧ v = ∑ x ∈ s, c x • x := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_set.1 h
    refine ⟨c.support, fun x => (c x : ℝ), hc, fun x _ => (c x).coe_nonneg, ?_⟩
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [NNReal.smul_def]
  · rintro ⟨s, c, hs, hc, rfl⟩
    refine Submodule.sum_mem _ fun x hx => ?_
    have e : c x • x = (⟨c x, hc x hx⟩ : ℝ≥0) • x := (NNReal.smul_def (⟨c x, hc x hx⟩ : ℝ≥0) x).symm
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hs hx))

/-- The span of nonnegative vectors consists of nonnegative vectors. -/
theorem K_nonneg {S : Set (ι →₀ ℝ)} (hS : ∀ x ∈ S, Nonneg x) {v : ι →₀ ℝ} (hv : v ∈ 𝒦 S) : Nonneg v := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => intro i; simp
  | add x y _ _ hx hy => intro i; rw [Finsupp.add_apply]; exact add_nonneg (hx i) (hy i)
  | smul a x _ hx =>
    intro i
    rw [NNReal.smul_def, Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg a.coe_nonneg (hx i)

/-- The extreme elements of a finite set `T`: those not in the cone of the others. -/
def Ext (T : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ) := {r | r ∈ T ∧ r ∉ 𝒦 ((↑T : Set (ι →₀ ℝ)) \ {r})}

/-- Every element of a finite set of nonzero nonnegative vectors, no two of them positive multiples of each other, is a
nonnegative combination of the extreme elements. -/
theorem ext_gen : ∀ (n : ℕ) (T : Finset (ι →₀ ℝ)), T.card = n →
    (∀ x ∈ T, Nonneg x ∧ x ≠ 0) → (∀ x ∈ T, ∀ y ∈ T, ∀ b : ℝ, 0 < b → y = b • x → y = x) →
    ∀ r ∈ T, r ∈ 𝒦 (Ext T) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn hT hprop r hr
  by_cases hext : r ∈ 𝒦 ((↑T : Set (ι →₀ ℝ)) \ {r})
  · have hcard : (T.erase r).card < n := by
      rw [Finset.card_erase_of_mem hr, ← hn]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨r, hr⟩) one_pos
    have hT'T : ∀ x ∈ T.erase r, x ∈ T := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih _ hcard (T.erase r) rfl (fun x hx => hT x (hT'T x hx))
      (fun x hx y hy => hprop x (hT'T x hx) y (hT'T y hy))
    have hsub : Ext (T.erase r) ⊆ Ext T := by
      rintro x ⟨hxT', hxn⟩
      refine ⟨hT'T x hxT', fun hx => hxn ?_⟩
      have hxr : x ≠ r := Finset.ne_of_mem_erase hxT'
      have hxT : x ∈ T := hT'T x hxT'
      have e1 : (↑T : Set (ι →₀ ℝ)) \ {x} = insert r ((↑(T.erase r) : Set (ι →₀ ℝ)) \ {x}) := by
        ext y
        simp only [Finset.coe_erase, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
        constructor
        · rintro ⟨hy, hyx⟩
          by_cases hyr : y = r
          · exact Or.inl hyr
          · exact Or.inr ⟨⟨hy, hyr⟩, hyx⟩
        · rintro (rfl | ⟨⟨hy, _⟩, hyx⟩)
          · exact ⟨hr, fun h => hxr h.symm⟩
          · exact ⟨hy, hyx⟩
      have e2 : (↑T : Set (ι →₀ ℝ)) \ {r} = insert x ((↑(T.erase r) : Set (ι →₀ ℝ)) \ {x}) := by
        ext y
        simp only [Finset.coe_erase, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
        constructor
        · rintro ⟨hy, hyr⟩
          by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨⟨hy, hyr⟩, hyx⟩
        · rintro (rfl | ⟨⟨hy, hyr⟩, _⟩)
          · exact ⟨hxT, hxr⟩
          · exact ⟨hy, hyr⟩
      have hx' := hx
      have hr' := hext
      rw [e1, Submodule.mem_span_insert] at hx'
      rw [e2, Submodule.mem_span_insert] at hr'
      obtain ⟨a, y, hy, hxe⟩ := hx'
      obtain ⟨b, y', hy', hre⟩ := hr'
      set N : Set (ι →₀ ℝ) := (↑(T.erase r) : Set (ι →₀ ℝ)) \ {x} with hN
      have hNn : ∀ v ∈ N, Nonneg v := fun v hv => (hT v (hT'T v hv.1)).1
      rw [NNReal.smul_def] at hxe hre
      set α : ℝ := (a : ℝ) with hα
      set β : ℝ := (b : ℝ) with hβ
      have hα0 : 0 ≤ α := a.coe_nonneg
      have hβ0 : 0 ≤ β := b.coe_nonneg
      have hay : α • y' ∈ 𝒦 N := by
        have : α • y' = a • y' := by rw [NNReal.smul_def]
        rw [this]; exact Submodule.smul_mem _ _ hy'
      have hsum : x = (α * β) • x + (α • y' + y) := by
        conv_lhs => rw [hxe, hre]
        rw [smul_add, smul_smul, add_assoc]
      by_cases hab : α * β < 1
      · have hw : α • y' + y = (1 - α * β) • x := by
          rw [sub_smul, one_smul]
          exact eq_sub_of_add_eq' hsum.symm
        have hne : (1 - α * β) ≠ 0 := by linarith
        have hx2 : x = (1 - α * β)⁻¹ • (α • y' + y) := by
          rw [hw, smul_smul, inv_mul_cancel₀ hne, one_smul]
        have hpos : 0 ≤ (1 - α * β)⁻¹ := inv_nonneg.2 (by linarith)
        rw [hx2]
        have e3 : (1 - α * β)⁻¹ • (α • y' + y) = (⟨(1 - α * β)⁻¹, hpos⟩ : ℝ≥0) • (α • y' + y) :=
          (NNReal.smul_def (⟨(1 - α * β)⁻¹, hpos⟩ : ℝ≥0) (α • y' + y)).symm
        rw [e3]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ hay hy)
      · exfalso
        have hab' : 1 ≤ α * β := not_lt.1 hab
        have h0 : (α * β - 1) • x + (α • y' + y) = 0 := by
          rw [sub_smul, one_smul]
          have : (α * β) • x - x + (α • y' + y) = ((α * β) • x + (α • y' + y)) - x := by abel
          rw [this, ← hsum, sub_self]
        have hxn0 := (hT x hxT).1
        have hy'n := K_nonneg hNn hy'
        have hyn := K_nonneg hNn hy
        have hcoord : ∀ i, (α * β - 1) * x i = 0 ∧ α * y' i = 0 ∧ y i = 0 := by
          intro i
          have hi := congrArg (fun v : ι →₀ ℝ => v i) h0
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hi
          have t1 : 0 ≤ (α * β - 1) * x i := mul_nonneg (by linarith) (hxn0 i)
          have t2 : 0 ≤ α * y' i := mul_nonneg hα0 (hy'n i)
          have t3 : 0 ≤ y i := hyn i
          refine ⟨by linarith, by linarith, by linarith⟩
        have hx0 : x ≠ 0 := (hT x hxT).2
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          exact hx0 (Finsupp.ext hcon)
        have hab1 : α * β = 1 := by
          have := (hcoord i).1
          rcases mul_eq_zero.1 this with h | h
          · linarith
          · exact absurd h hi
        have hα1 : α ≠ 0 := by intro h; rw [h, zero_mul] at hab1; exact zero_ne_one hab1
        have hy'0 : y' = 0 := by
          ext j
          rcases mul_eq_zero.1 (hcoord j).2.1 with h | h
          · exact absurd h hα1
          · simpa using h
        have hβpos : 0 < β := by
          rcases lt_or_eq_of_le hβ0 with h | h
          · exact h
          · rw [← h, mul_zero] at hab1; exact absurd hab1 zero_ne_one
        have hrx : r = β • x := by rw [hre, hy'0, add_zero]
        exact hxr (hprop x hxT r hr β hβpos hrx).symm
    have hrT' : r ∈ 𝒦 (↑(T.erase r) : Set (ι →₀ ℝ)) := by rwa [Finset.coe_erase]
    have hle : 𝒦 (↑(T.erase r) : Set (ι →₀ ℝ)) ≤ 𝒦 (Ext (T.erase r)) :=
      Submodule.span_le.2 fun x hx => ih' x hx
    exact Submodule.span_mono hsub (hle hrT')
  · exact Submodule.subset_span ⟨hr, hext⟩

end Cone

theorem pos_proved : P1F4R.POS := by
  intro B W _ _ M _ _ cs χ f r hr
  classical
  have hfin : (PhiP cs χ f).Finite := (F73.RootApi.roots_finite cs).subset (fun x hx => hx.1.1)
  have hTmem : ∀ x, x ∈ hfin.toFinset ↔ x ∈ PhiP cs χ f := fun x => hfin.mem_toFinset
  have hcoe : (↑hfin.toFinset : Set (B →₀ ℝ)) = PhiP cs χ f := hfin.coe_toFinset
  have hgen := ext_gen hfin.toFinset.card hfin.toFinset rfl
    (fun x hx => by
      have hx' := (hTmem x).1 hx
      refine ⟨fun i => hx'.1.2 i, fun h0 => ?_⟩
      have h1 := F73.RootApi.form_root_self cs hx'.1.1
      simp only [h0, map_zero, LinearMap.zero_apply] at h1
      exact zero_ne_one h1)
    (fun x hx y hy b hb hyb => by
      have hx1 := F73.RootApi.form_root_self cs ((hTmem x).1 hx).1.1
      have hy1 := F73.RootApi.form_root_self cs ((hTmem y).1 hy).1.1
      rw [hyb, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hx1] at hy1
      have hb1 : b = 1 := by nlinarith
      rw [hyb, hb1, one_smul])
    r ((hTmem r).2 hr)
  have hExt : Ext hfin.toFinset = PiF cs χ f := by
    ext x
    show (x ∈ hfin.toFinset ∧ x ∉ 𝒦 ((↑hfin.toFinset : Set (B →₀ ℝ)) \ {x})) ↔ x ∈ PiF cs χ f
    rw [hTmem, hcoe, mem_K_iff]
    exact Iff.rfl
  rw [hExt, mem_K_iff] at hgen
  exact hgen

theorem dich_proved : P1F4R.DICH := by
  intro B W _ _ M _ _ cs r z hr
  have hroot := P1F4R.root_image cs z hr.1
  constructor
  · intro hp hn
    have hn' : -(CoxeterSystem.geometricRepresentation cs z r) ∈ positiveRoots cs := hn
    have h0 : CoxeterSystem.geometricRepresentation cs z r = 0 := by
      ext i
      have h1 := hp.2 i
      have h2 := hn'.2 i
      rw [Finsupp.neg_apply] at h2
      rw [Finsupp.coe_zero, Pi.zero_apply]
      linarith
    have h1 := F73.RootApi.form_root_self cs hroot
    simp only [h0, map_zero, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  · intro hn
    rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hroot with h | h
    · exact h
    · exact absurd h hn

end P1MIN1
