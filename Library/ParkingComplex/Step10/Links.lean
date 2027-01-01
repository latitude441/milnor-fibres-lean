/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step10.Defs
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step4.Basic
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step2.CsContract
public import Library.ParkingComplex.Step4.RelPreds
public import Library.ParkingComplex.Step4.RelChain

@[expose] public section

/-!
# Links of the old faces in a stellar subdivision

HAND PROOF. Let `Δ'` be the stellar subdivision of `Δ` at `τ` with the new vertex `n`. A set without
`n` is a face of `Δ'` exactly when it is a face of `Δ` that does not contain `τ`. Let `s` be such a
face. If `s ∪ τ` is not a face of `Δ`, no face of the link of `s` in `Δ` contains `τ ∖ s` and no new
face is a face of the link in `Δ'`, so the link of `s` does not change. If `s ∪ τ` is a face, then
`τ ∖ s` is a non-empty face of the link of `s` in `Δ`, the link of `τ ∖ s` there is the link of `s ∪
τ`, and the link of `s` in `Δ'` is the stellar subdivision of the link of `s` in `Δ` at `τ ∖ s` with
the same new vertex. The proof compares the two sides face by face, with the cases `n ∈ t` and `n ∉
t`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F10.Links

open F1 F10

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

section Helpers

open Finset

/-- A face without the new vertex is a face of the stellar subdivision iff it is an old face not containing `τ`. -/
theorem mem_stellar_of_not_mem {W : Type} [LinearOrder W] (hMem : StellarMemProp) (Δ : Finset (Finset W))
    (τ : Finset W) (n : W)
    (ρ : Finset W) (hρ : n ∉ ρ) : ρ ∈ stellar Δ τ n ↔ ρ ∈ Δ ∧ ¬ τ ⊆ ρ := by
  rw [hMem W Δ τ n ρ]
  constructor
  · rintro (h | ⟨α, -, β, -, rfl⟩)
    · exact h
    · exact absurd (mem_insert_self n _) hρ
  · exact Or.inl

theorem linkOld_of' (hMem : StellarMemProp) : LinkOldProp := by
  intro W _ Δ τ n hΔ hτ hτne hn s hs hns
  have hsO := (mem_stellar_of_not_mem hMem Δ τ n s hns).1 hs
  have hdc := hΔ.2
  have hnτ : n ∉ τ := hn τ hτ
  refine ⟨hsO.1, hsO.2, ?_, ?_⟩
  · intro hsτ
    ext t
    rw [F1.Sphere.mem_link, F1.Sphere.mem_link]
    constructor
    · rintro ⟨-, hts, hU⟩
      rw [hMem W Δ τ n] at hU
      rcases hU with ⟨hU, -⟩ | ⟨α, hα, β, hβ, hEq⟩
      · exact ⟨hdc _ hU t subset_union_left, hts, hU⟩
      · exfalso
        obtain ⟨-, -, hβτΔ⟩ := (F1.Sphere.mem_link _ _ _).1 hβ
        apply hsτ
        apply hdc _ hβτΔ
        intro x hx
        have hpt : x ∈ t ∪ s ↔ x ∈ insert n (α ∪ β) := by rw [hEq]
        have h1 : x ∈ α → x ∈ τ := fun h => hα.1 h
        have h2 : x ∈ s → x ≠ n := fun h e => hns (e ▸ h)
        simp only [mem_union, mem_insert] at hx hpt ⊢
        clear * - hx hpt h1 h2
        tauto
    · rintro ⟨htΔ, hts, hU⟩
      have hτU : ¬ τ ⊆ t ∪ s := fun h => hsτ (hdc _ hU _ (union_subset subset_union_right h))
      have hnt : n ∉ t := fun h => hn _ htΔ h
      have hnU : n ∉ t ∪ s := fun h => hn _ hU h
      exact ⟨(mem_stellar_of_not_mem hMem Δ τ n t hnt).2 ⟨htΔ, fun h => hτU (h.trans subset_union_left)⟩,
        hts, (mem_stellar_of_not_mem hMem Δ τ n _ hnU).2 ⟨hU, hτU⟩⟩
  · intro hsτ
    have hσ : τ \ s ∈ link Δ s := by
      rw [F1.Sphere.mem_link]
      refine ⟨hdc _ hτ _ sdiff_subset, sdiff_disjoint, ?_⟩
      rw [sdiff_union_self_eq_union, union_comm]; exact hsτ
    have hLL : link (link Δ s) (τ \ s) = link Δ (s ∪ τ) := by
      rw [F1.Sphere.link_link Δ s _ hΔ hσ, union_sdiff_self_eq_union]
    have hnL : ∀ t ∈ link Δ s, n ∉ t := fun t ht => hn t ((F1.Sphere.mem_link _ _ _).1 ht).1
    have hne : (τ \ s).Nonempty := sdiff_nonempty.2 hsO.2
    refine ⟨?_, hσ, hne, hnL⟩
    ext t
    rw [F1.Sphere.mem_link, hMem W (link Δ s) (τ \ s) n t, hLL]
    by_cases hnt : n ∈ t
    · have hL : ¬ (t ∈ link Δ s ∧ ¬ τ \ s ⊆ t) := fun h => hnL t h.1 hnt
      simp only [hL, false_or]
      have hnU : n ∈ t ∪ s := mem_union_left _ hnt
      constructor
      · rintro ⟨-, hts, hU⟩
        rw [hMem W Δ τ n] at hU
        rcases hU with ⟨hU, -⟩ | ⟨α, hα, β, hβ, hEq⟩
        · exact absurd hnU (hn _ hU)
        obtain ⟨hβΔ, hβτ, hβτΔ⟩ := (F1.Sphere.mem_link _ _ _).1 hβ
        have hpt : ∀ x, x ∈ t ∪ s ↔ x ∈ insert n (α ∪ β) := fun x => by rw [hEq]
        have hα1 : ∀ x, x ∈ α → x ∈ τ := fun x h => hα.1 h
        have hβ1 : ∀ x, x ∈ β → x ∉ τ := fun x h => disjoint_left.1 hβτ h
        have hts1 : ∀ x, x ∈ t → x ∉ s := fun x h => disjoint_left.1 hts h
        have hns1 : ∀ x, x ∈ s → x ≠ n := fun x h e => hns (e ▸ h)
        refine ⟨α \ s, ⟨sdiff_subset_sdiff hα.1 le_rfl, ?_⟩, β \ s, ?_, ?_⟩
        · intro h
          apply hα.2
          intro x hx
          have a1 := hpt x; have a2 := hα1 x; have a3 := hβ1 x; have a4 := hns1 x; have a5 := @h x
          simp only [mem_union, mem_insert, mem_sdiff] at a1 a5 hx ⊢
          clear * - a1 a2 a3 a4 a5 hx
          tauto
        · rw [F1.Sphere.mem_link]
          refine ⟨hdc _ hβΔ _ sdiff_subset,
            disjoint_union_right.2 ⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset hβτ⟩,
            hdc _ hβτΔ _ ?_⟩
          intro x hx
          have a1 := hpt x; have a2 := hα1 x; have a4 := hns1 x
          simp only [mem_union, mem_insert, mem_sdiff] at a1 hx ⊢
          clear * - a1 a2 a4 hx
          tauto
        · ext x
          have a1 := hpt x; have a2 := hts1 x
          have hxn : x = n → x ∈ t := fun e => e ▸ hnt
          simp only [mem_union, mem_insert, mem_sdiff] at a1 ⊢
          clear * - a1 a2 hxn
          tauto
      · rintro ⟨α', hα', β', hβ', rfl⟩
        obtain ⟨hβ'Δ, hβ'sτ, hβ'Δ2⟩ := (F1.Sphere.mem_link _ _ _).1 hβ'
        have hα1 : ∀ x, x ∈ α' → x ∈ τ ∧ x ∉ s := fun x h => mem_sdiff.1 (hα'.1 h)
        have hβ1 : ∀ x, x ∈ β' → x ∉ s ∧ x ∉ τ := fun x h =>
          ⟨fun h' => disjoint_left.1 hβ'sτ h (mem_union_left _ h'),
            fun h' => disjoint_left.1 hβ'sτ h (mem_union_right _ h')⟩
        have hnτ1 : ∀ x, x ∈ τ → x ≠ n := fun x h e => hnτ (e ▸ h)
        have hns1 : ∀ x, x ∈ s → x ≠ n := fun x h e => hns (e ▸ h)
        have hτα : ¬ τ ⊆ α' := fun h => hα'.2 (sdiff_subset.trans h)
        refine ⟨?_, ?_, ?_⟩
        · rw [hMem W Δ τ n]
          right
          refine ⟨α', ⟨hα'.1.trans sdiff_subset, hτα⟩, β', ?_, rfl⟩
          rw [F1.Sphere.mem_link]
          refine ⟨hβ'Δ, disjoint_of_subset_right subset_union_right hβ'sτ, hdc _ hβ'Δ2 _ ?_⟩
          exact union_subset_union le_rfl subset_union_right
        · rw [disjoint_left]
          intro x hx hxs
          have a2 := hα1 x; have a3 := hβ1 x; have a4 := hns1 x
          simp only [mem_union, mem_insert] at hx
          clear * - hx hxs a2 a3 a4
          tauto
        · rw [hMem W Δ τ n]
          right
          refine ⟨α' ∪ (s ∩ τ), ⟨union_subset (hα'.1.trans sdiff_subset) inter_subset_right, ?_⟩,
            β' ∪ (s \ τ), ?_, ?_⟩
          · intro h
            apply hα'.2
            intro x hx
            have a2 := hα1 x; have a5 := @h x
            simp only [mem_union, mem_inter, mem_sdiff] at a5 hx ⊢
            clear * - a2 a5 hx
            tauto
          · rw [F1.Sphere.mem_link]
            refine ⟨hdc _ hβ'Δ2 _ ?_, ?_, hdc _ hβ'Δ2 _ ?_⟩
            · intro x hx
              simp only [mem_union, mem_sdiff] at hx ⊢
              clear * - hx
              tauto
            · rw [disjoint_left]
              intro x hx hxτ
              have a3 := hβ1 x
              simp only [mem_union, mem_sdiff] at hx
              clear * - a3 hx hxτ
              tauto
            · intro x hx
              simp only [mem_union, mem_sdiff] at hx ⊢
              clear * - hx
              tauto
          · ext x
            simp only [mem_union, mem_insert, mem_inter, mem_sdiff]
            tauto
    · have hnU : n ∉ t ∪ s := by
        rw [mem_union]; exact fun h => h.elim hnt hns
      rw [mem_stellar_of_not_mem hMem Δ τ n t hnt, mem_stellar_of_not_mem hMem Δ τ n _ hnU,
        F1.Sphere.mem_link]
      have hR : ¬ ∃ α, α ⊂ τ \ s ∧ ∃ β ∈ link Δ (s ∪ τ), t = insert n (α ∪ β) := by
        rintro ⟨α, -, β, -, rfl⟩; exact hnt (mem_insert_self _ _)
      simp only [hR, or_false]
      have key : τ \ s ⊆ t ↔ τ ⊆ t ∪ s := by
        constructor
        · intro h x hx
          by_cases hxs : x ∈ s
          · exact mem_union_right _ hxs
          · exact mem_union_left _ (h (mem_sdiff.2 ⟨hx, hxs⟩))
        · intro h x hx
          rw [mem_sdiff] at hx
          rcases mem_union.1 (h hx.1) with h | h
          · exact h
          · exact absurd h hx.2
      rw [key]
      constructor
      · rintro ⟨⟨htΔ, -⟩, hts, hU, hτU⟩
        exact ⟨⟨htΔ, hts, hU⟩, hτU⟩
      · rintro ⟨⟨htΔ, hts, hU⟩, hτU⟩
        exact ⟨⟨htΔ, fun h => hτU (h.trans subset_union_left)⟩, hts, hU, hτU⟩

end Helpers

theorem linkOld_of (hMem : StellarMemProp) : LinkOldProp := by
  exact linkOld_of' hMem

end F10.Links
