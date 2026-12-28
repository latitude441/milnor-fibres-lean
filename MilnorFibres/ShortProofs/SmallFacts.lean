/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.Fan
import Library.MilnorTools.RhoSimple

/-!
# Section 2.2: the number of the elements of an `m`-cluster, and the coordinates of a point in the fan

PRINTED TEXT (Section 2.2): "An `m`-cluster is a maximal set of pairwise compatible `m`-labels. It has `n` elements." And: "So each `z ∈ V_ℂ` has unique coordinates `ψ_v, φ_v ≥ 0` with `z = Σ ψ_v ρ_1(v) + Σ φ_v ρ_2(v)` that are supported on one cone."

HAND PROOF. (Clusters) The roots `d_x` of the lifts `x` in a window of `D` consecutive times of pairwise compatible labels are linearly independent, so there are at most `n` of them. Each set of pairwise compatible labels is a face of a complex in which each face is in a face with `n` vertices. So a maximal set has `n` elements.
(Coordinates) The fan is complete, so `z` is in a cone and has coordinates that are supported on it. Let `a` on the cone `c` and `a'` on the cone `c'` be two families of coordinates of `z`. Then `z` is in the intersection of the two cones, which is the cone of `c ∩ c'`, so `z` has coordinates `l` that are supported on `c ∩ c'`. The vectors of `c` are linearly independent, so `a = l`; the same holds for `a'`. So `a = a'`.

FIDELITY. A label is given by its lift in the window `[s, s + D - 1]`, `D = mh + 2`, and `Cmp χ m s C` says that `C` is a set of such places that are pairwise compatible; the first theorem is for each `s`. `n = Fintype.card B`. In the second theorem `Φ` is the fan of Theorem 2.1 with the vectors `rho χ m ⟨false, v⟩ = ρ_1(v)` and `rho χ m ⟨true, v⟩ = ρ_2(v)`; `a ⟨false, v⟩ = ψ_v`, `a ⟨true, v⟩ = φ_v`. The step from `s` to `s+1` with the product `σ` of reflections is a step in the printed proof that the facets do not depend on `s`, which is `FacetDescriptions.described`. No cited theorem.

Reader verdicts:
- `cluster_card`: SAME, Section 2.2, "It has n elements": Maximal compatible sets have |B| = n elements, m >= 1; m-labels are given by their lifts in one window of length D.
- `coordinates`: SAME, Section 2.2, the coordinates psi_v, phi_v: Existence and uniqueness of the nonnegative coordinates supported on one cone, m >= 2. The text on pairs of facets (A,B), which the paper cites, is not in the statement.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
open F1 F16 F18 F74 F16.Glue FUSS P1OF FUSSPL FUSSRAY FUSSRED R3EVEN ROTCM
open Module Set VIII11M
noncomputable section
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder
namespace MilnorFibres.SmallFacts

/-- the coordinates in a complete simplicial fan are unique -/
theorem coord_unique {U ι : Type*} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (h : IsCompleteFan E ρ Φ) {x : U} (hx : x ∈ E) :
    ∃! a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∃ c ∈ Φ, (∀ i ∉ c, a i = 0) ∧ x = ∑ i ∈ c, a i • ρ i := by
  obtain ⟨-, -, li, int, cov⟩ := h
  have key : ∀ (a : ι → ℝ) (c c' : Finset ι), c ∈ Φ → (∀ i ∉ c, a i = 0) → x = ∑ i ∈ c, a i • ρ i → ∀ l : ι → ℝ, x = ∑ i ∈ c ∩ c', l i • ρ i → a = fun i => if i ∈ c ∩ c' then l i else 0 := by
    intro a c c' hc h0 hs l hl
    funext i
    by_cases hi : i ∈ c
    · have e : ∑ i ∈ c, (a i - if i ∈ c ∩ c' then l i else 0) • ρ i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul]
        rw [← hs, ← Finset.sum_filter, Finset.filter_mem_eq_inter, ← Finset.inter_assoc, Finset.inter_self, ← hl, sub_self]
      have e2 := Fintype.linearIndependent_iff.1 (li c hc) (fun i => a i - if (i : ι) ∈ c ∩ c' then l i else 0) (by
        rw [← e]; exact Finset.sum_coe_sort c fun i => (a i - if i ∈ c ∩ c' then l i else 0) • ρ i) ⟨i, hi⟩
      exact sub_eq_zero.1 e2
    · rw [h0 i hi, if_neg fun h => hi (Finset.mem_inter.1 h).1]
  obtain ⟨c, hc, l, l0, hl⟩ := cov x hx
  refine ⟨fun i => if i ∈ c then l i else 0, ⟨fun i => ?_, c, hc, fun i hi => if_neg hi, ?_⟩, ?_⟩
  · dsimp only; split_ifs with h; exacts [l0 i h, le_rfl]
  · rw [hl]; exact Finset.sum_congr rfl fun i hi => by simp only [if_pos hi]
  · rintro a ⟨a0, c', hc', h0, hs⟩
    have h1 : x ∈ coneOf ρ (c' ∩ c) := by
      rw [← int c' hc' c hc]; exact ⟨⟨a, fun i _ => a0 i, hs⟩, ⟨l, l0, hl⟩⟩
    obtain ⟨k, -, hk⟩ := h1
    rw [key a c' c hc' h0 hs k hk, key (fun i => if i ∈ c then l i else 0) c c' hc (fun i hi => if_neg hi) (by rw [hl]; exact Finset.sum_congr rfl fun i hi => by simp only [if_pos hi]) k (by rw [Finset.inter_comm]; exact hk), Finset.inter_comm]

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- **Section 2.2 and the first claim of Lemma A.7: an `m`-cluster has `n` elements.** -/
theorem cluster_card (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (s : ℤ) (C : Finset (ℤ × B)) (hC : Cmp χ m s C)
    (hmax : ∀ C', Cmp χ m s C' → C ⊆ C' → C' = C) : C.card = Fintype.card B := by
  obtain ⟨C', h1, h2, h3⟩ := ext_Z hM χ hm hC
  rw [← hmax C' h2 h1, h3]

/-- **Section 2.2: the coordinates `ψ_v, φ_v` of a point are unique.** -/
theorem coordinates (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) :
    ∃ Φ : Finset (Finset (Cop Bool (FussVtx B))), IsCompleteFan ⊤ (Fan.rho χ m) Φ ∧ (∀ (b : Bool) (A : Finset (FussVtx B)), A.image (Cop.mk b) ∈ Φ ↔ A ∈ cpfL cs χ m) ∧
      ∀ z, ∃! a : Cop Bool (FussVtx B) → ℝ, (∀ i, 0 ≤ a i) ∧ ∃ c ∈ Φ, (∀ i ∉ c, a i = 0) ∧ z = ∑ i ∈ c, a i • Fan.rho χ m i := by
  obtain ⟨st, V, R, S₁, S₂, Φ, -, -, -, -, -, -, h1, -, -, -, h2, -⟩ := Fan.fan cs hM χ m hm2
  exact ⟨Φ, h1, h2, fun z => coord_unique h1 Submodule.mem_top⟩
end MilnorFibres.SmallFacts
end
#print axioms MilnorFibres.SmallFacts.cluster_card
#print axioms MilnorFibres.SmallFacts.coordinates
