/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step49.Basic
public import Library.ParkingComplex.Step49.BaseApi
public import Library.ParkingComplex.Step49.C1Api
public import Library.ParkingComplex.Step49.ParaApi
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step32.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The negative simple roots in one orbit of the half rotations

HAND PROOF. Let the system be irreducible. The theorem `rot_neg_orbit` says that the orbit of an almost positive root under the two half rotations
contains `-α_i` and `-α_(i*)` for one `i`, with `*` the opposition of the longest element, and no other negative simple root. By the path theorem of
an earlier file, each almost positive root is on the walk that starts at some `-α_t` and applies the half rotations in turn; this walk is the full
orbit; after `h + 2` steps it is at `-α_(t*)`, and the vectors between are positive roots, so none of them is a negative simple root (`orbit_iff`).
The theorem `rot_neg_unique` is the case where the longest element is `-1`: then `i* = i`, and the orbit contains exactly one negative simple root.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F49

namespace RotApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- a negative simple root determines its index. -/
private lemma negSimple_inj {i j : B} (h : -simpleRoot i = (-simpleRoot j : B →₀ ℝ)) : i = j :=
  Finsupp.single_left_injective one_ne_zero (neg_inj.1 h)

/-- the walk from `t` lies in the tau-orbit of `-α_t`. -/
private lemma qWalk_mem [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) (k : ℕ) :
    F32.qWalk (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) t k ∈ tauOrbit χ (-simpleRoot t) := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨(if k % 2 = 0 then χ.colour t else !χ.colour t) :: l, ?_⟩
    rw [List.foldr_cons, hl]
    rfl

/-- a nonnegative vector is never `-α_j`. -/
private lemma not_nonneg_negSimple {j : B} {v : B →₀ ℝ} (hv : ∀ i, 0 ≤ v i) : v ≠ -simpleRoot j := by
  intro h
  have := hv j
  rw [h] at this
  norm_num [simpleRoot] at this

/-- the negative simple roots in the tau-orbit of `-α_t` (irreducible `W`). -/
private lemma orbit_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t j : B) :
    -simpleRoot j ∈ tauOrbit χ (-simpleRoot t) ↔ (j = t ∨ j = opp cs Set.univ t) := by
  have hO := F32.path_O cs hirr (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) t
  have hP := F32.path_P cs hirr (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) t
  have hQ : ∀ n, 1 ≤ n → n ≤ χ.order + 2 →
      F32.qWalk (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) t (n - 1) = -simpleRoot j → (j = t ∨ j = opp cs Set.univ t) := by
    intro n h1 h2 hq
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have : n = 1 := by omega
      subst this
      left
      have h0 : (-simpleRoot t : B →₀ ℝ) = -simpleRoot j := hq
      exact (negSimple_inj h0).symm
    · rcases Nat.lt_or_ge n (χ.order + 2) with hn2 | hn2
      · exfalso
        have hpos := hP.1 n hn (by change n ≤ χ.order + 1; omega)
        exact not_nonneg_negSimple (fun i => hpos.2 i) hq
      · have : n = χ.order + 2 := by omega
        subst this
        right
        have h4 : (-simpleRoot (opp cs Set.univ t) : B →₀ ℝ) = -simpleRoot j := hP.2.symm.trans hq
        exact (negSimple_inj h4).symm
  rw [BaseApi.tauOrbit_eq32]
  have h0 := qWalk_mem χ t 0
  rw [BaseApi.tauOrbit_eq32] at h0
  constructor
  · intro hmem
    by_cases hι : opp cs Set.univ t = t
    · obtain ⟨_, hO2, _⟩ := hO.2 hι
      obtain ⟨n, hn, hq⟩ := (Set.ext_iff.1 hO2 (-simpleRoot j)).1 hmem
      exact hQ n hn.1 (by have := hn.2; change n ≤ (χ.order + 2) / 2 at this; omega) hq
    · have hO1 := (hO.1 hι).2
      obtain ⟨n, hn, hq⟩ := (Set.ext_iff.1 hO1 (-simpleRoot j)).1 hmem
      exact hQ n hn.1 hn.2 hq
  · rintro (h | h)
    · rw [h]; exact h0
    · by_cases hι : opp cs Set.univ t = t
      · rw [h, hι]; exact h0
      · have hO1 := (hO.1 hι).2
        rw [h]
        exact (Set.ext_iff.1 hO1 (-simpleRoot (opp cs Set.univ t))).2
          ⟨χ.order + 2, ⟨by omega, le_refl _⟩, hP.2⟩

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem rot_neg_orbit [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    IsIrreducible M → ∀ a ∈ aPos cs, ∃ i, -simpleRoot i ∈ tauOrbit χ a ∧
      ∀ j, -simpleRoot j ∈ tauOrbit χ a ↔ (j = i ∨ j = opp cs Set.univ i) := by
  intro hirr a ha
  obtain ⟨t, j, hj1, hj2, hq⟩ := (F32.path_E cs hirr (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs)).1 a ha
  have hmem : a ∈ tauOrbit χ (-simpleRoot t) := by
    rw [← hq]
    exact qWalk_mem χ t (j - 1)
  have ht : (-simpleRoot t : B →₀ ℝ) ∈ aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨t, rfl⟩)
  have heq : tauOrbit χ a = tauOrbit χ (-simpleRoot t) :=
    ParaApi.tauOrbit_eq_of_mem cs χ _ ht a hmem
  refine ⟨t, ?_, ?_⟩
  · rw [heq]; exact (orbit_iff cs hirr χ t t).2 (Or.inl rfl)
  · intro j'
    rw [heq]
    exact orbit_iff cs hirr χ t j'

theorem rot_neg_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    IsIrreducible M → (∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) →
      ∀ a ∈ aPos cs, ∃! i, -simpleRoot i ∈ tauOrbit χ a := by
  intro hirr hneg a ha
  have hopp : ∀ i, opp cs Set.univ i = i := by
    intro i
    have h1 : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
        -simpleRoot (opp cs Set.univ i) := F20.Glue.longest_simpleRoot cs i
    rw [hneg] at h1
    exact (negSimple_inj h1).symm
  obtain ⟨i, hi, hall⟩ := rot_neg_orbit cs χ hirr a ha
  refine ⟨i, hi, ?_⟩
  intro j hj
  rcases (hall j).1 hj with h | h
  · exact h
  · rw [h, hopp]

end Exports

end RotApi

end F49
