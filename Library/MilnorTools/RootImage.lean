/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MemGammaM
public import Library.MilnorTools.PfSubIff

@[expose] public section

/-!
# The criterion for the first facet that contains a face

HAND PROOF of `unitProof_THM52R`: a face `f` of the facet `(C, z)` is in no earlier facet if and only if `f` contains the set `T(C, z)`. This set has the elements `x` of `D(C)`, and the elements `x ∈ C` for which `z` makes the wall root `g(C, x)` negative. By the hypotheses `S51` and `COR46`, `f` is in no earlier facet if and only if `D(C) ⊆ f` and `z r > 0` for all positive roots `r` that are orthogonal to the vectors of `f`.
1. Let `f` have these two properties, and let `x ∈ C` with `z g(C, x) < 0`. If `x ∉ f`, then `g(C, x)` is a positive root orthogonal to the vectors of `f` (`L44`). So `z g(C, x) > 0`, a contradiction. So `T(C, z) ⊆ f`.
2. Let `T(C, z) ⊆ f`. Then `D(C) ⊆ f`. Let `r` be a positive root orthogonal to the vectors of `f`. It is orthogonal to the vectors of `D(C)`. So by `POS` and `COR46` it is a nonnegative combination of the wall roots `g(C, k)`, `k ∈ C ∖ D(C)`. If `k ∈ f`, the pairing of this equation with the vector of `k` shows that the coefficient of `g(C, k)` is `0`. If `k ∉ f`, then `k ∉ T(C, z)`, so `z g(C, k)` is a positive root by `DICH`. So `z r` is a nonnegative combination of positive roots, and it is a positive root.

FIDELITY. This is a support file for the paper. `THM52` describes the restriction sets of the shelling. It is proved here from five named hypotheses: `COR46`, `S51`, `L44`, `POS`, `DICH`. The definitions of the file state them, and the file does not prove them.
-/

namespace P1F4R

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

def THM52 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), IsPaperList cs χ m ρ N Cs zs →
        ∀ i < N, ∀ f, f ⊆ Cs i →
          ((∀ j < i, ¬ pf χ f (zs i) ⊆ pf χ (Cs j) (zs j)) ↔ Tset cs χ m ρ (Cs i) (zs i) ⊆ f)

open Classical in
def COR46 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C →
        (∀ f, f ⊆ C → (IsFirst χ m ρ C f ↔ Dset χ m ρ C ⊆ f)) ∧
        (↑((C \ Dset χ m ρ C).image (wallR cs (lamL χ) C)) : Set (B →₀ ℝ)) = PiF cs χ (Dset χ m ρ C)

/-- NAMED HYPOTHESIS: `[f, z]` with `f ⊆ C` lies in no facet before `[C, z]`
if and only if `C` is the first cluster over `f` and `z r > 0` for all `r ∈ Φ⁺(f)`. -/
def S51 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), IsPaperList cs χ m ρ N Cs zs →
        ∀ i < N, ∀ f, f ⊆ Cs i →
          ((∀ j < i, ¬ pf χ f (zs i) ⊆ pf χ (Cs j) (zs j)) ↔
            (IsFirst χ m ρ (Cs i) f ∧
              ∀ r ∈ PhiP cs χ f, CoxeterSystem.geometricRepresentation cs (zs i) r ∈ positiveRoots cs))

/-- NAMED HYPOTHESIS: the wall root: for an `m`-cluster `C` and `k ∈ C`, `g(C, k)` is a positive
root orthogonal to `λ(a)` for `a ∈ C`, `a ≠ k`, and not orthogonal to `λ(k)`. -/
def L44 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C → ∀ k ∈ C,
      wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
      (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0) ∧
      F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ k) ≠ 0

/-- NAMED HYPOTHESIS (standard): every root of `Φ⁺(f)` is a nonnegative combination of `Π(f)`. -/
def POS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)), ∀ r ∈ PhiP cs χ f,
      ∃ (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ), (↑s : Set (B →₀ ℝ)) ⊆ PiF cs χ f ∧ (∀ x ∈ s, 0 ≤ c x) ∧
        r = ∑ x ∈ s, c x • x

/-- NAMED HYPOTHESIS (standard): the image `z r` of a positive root is a positive root exactly when it is not a negative
root. -/
def DICH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (r : B →₀ ℝ) (z : W), r ∈ positiveRoots cs →
      (CoxeterSystem.geometricRepresentation cs z r ∈ positiveRoots cs ↔
        ¬ IsNegRoot cs (CoxeterSystem.geometricRepresentation cs z r))

section Proof

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem root_image (cs : CoxeterSystem M W) (z : W) {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    CoxeterSystem.geometricRepresentation cs z r ∈ roots cs := by
  obtain ⟨u, i, rfl⟩ := hr
  refine ⟨z * u, i, ?_⟩
  rw [map_mul]
  rfl

open Classical in
theorem mem_Tset [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (z : W) (x : (B →₀ ℝ) × ℕ) :
    x ∈ Tset cs χ m ρ C z ↔ x ∈ Dset χ m ρ C ∨
      (x ∈ C ∧ IsNegRoot cs (CoxeterSystem.geometricRepresentation cs z (wallR cs (lamL χ) C x))) := by
  unfold Tset
  rw [Finset.mem_union, Finset.mem_filter]

end Proof

theorem unitProof_THM52R (hC46 : COR46) (h51 : S51) (h44 : L44) (hPOS : POS) (hD : DICH) : THM52 := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ N Cs zs hL i hi f hf
  have hCl := hL.1 i hi
  obtain ⟨hfirst, hwall⟩ := hC46 B W M cs hirr χ m hm ρ hρ (Cs i) hCl
  rw [h51 B W M cs hirr χ m hm ρ hρ N Cs zs hL i hi f hf, hfirst f hf]
  constructor
  · rintro ⟨hDf, hpos⟩ x hx
    rcases (mem_Tset cs χ m ρ (Cs i) (zs i) x).1 hx with hxD | hxN
    · exact hDf hxD
    · obtain ⟨hxC, hneg⟩ := hxN
      by_contra hxf
      obtain ⟨hgp, hgo, _⟩ := h44 B W M cs hirr χ m hm (Cs i) hCl x hxC
      have hgf : wallR cs (lamL χ) (Cs i) x ∈ PhiP cs χ f :=
        ⟨hgp, fun a ha => hgo a (hf ha) (fun h => hxf (h ▸ ha))⟩
      exact (hD B W M cs _ (zs i) hgp).1 (hpos _ hgf) hneg
  · intro hT
    have hDf : Dset χ m ρ (Cs i) ⊆ f := fun x hx => hT ((mem_Tset cs χ m ρ (Cs i) (zs i) x).2 (Or.inl hx))
    refine ⟨hDf, fun r hr => ?_⟩
    have hrD : r ∈ PhiP cs χ (Dset χ m ρ (Cs i)) := ⟨hr.1, fun a ha => hr.2 a (hDf ha)⟩
    obtain ⟨s, c, hs, hc, hrs⟩ := hPOS B W M cs χ _ r hrD
    have hsk : ∀ x ∈ s, ∃ k ∈ Cs i \ Dset χ m ρ (Cs i), wallR cs (lamL χ) (Cs i) k = x := by
      intro x hx
      have hx' : x ∈ (↑((Cs i \ Dset χ m ρ (Cs i)).image (wallR cs (lamL χ) (Cs i))) : Set (B →₀ ℝ)) :=
        hwall ▸ hs hx
      exact Finset.mem_image.mp (Finset.mem_coe.mp hx')
    have hterm : ∀ x ∈ s, c x = 0 ∨ CoxeterSystem.geometricRepresentation cs (zs i) x ∈ positiveRoots cs := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := hsk x hx
      obtain ⟨hkC, _⟩ := Finset.mem_sdiff.mp hk
      obtain ⟨hgp, _, hgne⟩ := h44 B W M cs hirr χ m hm (Cs i) hCl k hkC
      by_cases hkf : k ∈ f
      · left
        have h0 : F16.CoxeterMatrix.geometricForm M r (lamL χ k) = 0 := hr.2 k hkf
        rw [hrs, map_sum, LinearMap.sum_apply] at h0
        rw [Finset.sum_eq_single_of_mem (wallR cs (lamL χ) (Cs i) k) hx] at h0
        · rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_right hgne
        · intro x' hx' hne
          obtain ⟨k', hk', rfl⟩ := hsk x' hx'
          have hkk : k ≠ k' := fun h => hne (h ▸ rfl)
          obtain ⟨_, hgo', _⟩ := h44 B W M cs hirr χ m hm (Cs i) hCl k' (Finset.mem_sdiff.mp hk').1
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hgo' k hkC hkk, mul_zero]
      · right
        have hkT : k ∉ Tset cs χ m ρ (Cs i) (zs i) := fun h => hkf (hT h)
        have hnn : ¬ IsNegRoot cs (CoxeterSystem.geometricRepresentation cs (zs i) (wallR cs (lamL χ) (Cs i) k)) := by
          intro hneg
          exact hkT ((mem_Tset cs χ m ρ (Cs i) (zs i) k).2 (Or.inr ⟨hkC, hneg⟩))
        exact (hD B W M cs _ (zs i) hgp).2 hnn
    refine ⟨root_image cs (zs i) hr.1.1, fun j => ?_⟩
    have happ : ∀ v : B →₀ ℝ, v j = Finsupp.applyAddHom j v := fun v => rfl
    rw [hrs, map_sum, happ, map_sum]
    apply Finset.sum_nonneg
    intro x hx
    rw [← happ, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rcases hterm x hx with h0 | hp
    · rw [h0, zero_mul]
    · exact mul_nonneg (hc x hx) (hp.2 j)

end P1F4R
