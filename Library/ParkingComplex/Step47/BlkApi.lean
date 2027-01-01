/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step47.Basic
public import Library.ParkingComplex.Step47.Shared

@[expose] public section

/-!
# `S`, `c_b` and `c_w` permute the levels

HAND PROOF. Let `Π_0, …, Π_(h+1)` be the levels, with `R Π_i = Π_(i+2)`, indices modulo `h + 2`. The
claim is `S Π_i = Π_(-i)`.

`S` fixes the negatives of the white simple roots, so `S Π_0 = Π_0`. `S` sends the black simple
roots to their negatives, and these are the level `h + 1`; so `S Π_1 = Π_(h+1)`. As `S` and `S R`
are involutions, `R S R = S` on the almost positive roots. So `R(S Π_(i+2)) = S Π_i`. By induction
this is `Π_(-i) = R Π_(-i-2)`, and `R` is injective, so `S Π_(i+2) = Π_(-i-2)` (`sphi_lev_of`).

`blocks_lev_of`: `S` is `c_b` outside the level `0`, so `c_b Π_i = Π_(h+2-i)` for `1 ≤ i ≤ h + 1`.
`S R` is `c_w` outside the level `h + 1`, so `c_w Π_i = S Π_(i+2) = Π_(h-i)` for `0 ≤ i ≤ h`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F47

namespace BlkApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `α_j ≠ -α_i` for any two indices (the `j`-coefficients are `1` and `-1` or `0`). -/
theorem simpleRoot_ne_neg_simpleRoot (i j : B) : simpleRoot j ≠ -simpleRoot i := by
  intro h
  have h' : (simpleRoot j : B →₀ ℝ) j = (-simpleRoot i : B →₀ ℝ) j := by rw [h]
  rw [Finsupp.neg_apply] at h'
  unfold F16.simpleRoot at h'
  rw [Finsupp.single_eq_same] at h'
  by_cases hij : i = j
  · subst hij
    rw [Finsupp.single_eq_same] at h'
    norm_num at h'
  · rw [Finsupp.single_eq_of_ne' hij] at h'
    norm_num at h'

theorem sphi_of_negWhite [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : ∃ j, χ.colour j = false ∧ a = -simpleRoot j) : Sphi χ a = a := by
  unfold F16.Sphi
  exact ite_eq_left ha

theorem sphi_simpleRoot_black [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = true) : Sphi χ (simpleRoot j) = -simpleRoot j := by
  have hnot : ¬ ∃ i, χ.colour i = false ∧ simpleRoot j = -simpleRoot i :=
    fun ⟨i, _, h⟩ => simpleRoot_ne_neg_simpleRoot i j h
  have hyes : ∃ i, χ.colour i = true ∧ (simpleRoot j = simpleRoot i ∨ simpleRoot j = -simpleRoot i) :=
    ⟨j, hj, Or.inl rfl⟩
  unfold F16.Sphi
  rw [ite_eq_right hnot, ite_eq_left hyes]

/-- **S0**: `S(Π^(0)) = Π^(0)` (`Π^(0) = -Π_w`; no hypothesis). -/
theorem sphi_image_lev_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Sphi χ '' lev χ 0 = lev χ 0 := by
  rw [Shared.lev_zero]
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [sphi_of_negWhite χ ha]
    exact ha
  · intro hx
    exact ⟨x, hx, sphi_of_negWhite χ hx⟩

/-- `S(Π^(1)) = S(Π_b) = -Π_b` (no hypothesis). -/
theorem sphi_image_lev_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Sphi χ '' lev χ 1 = {a | ∃ j, χ.colour j = true ∧ a = -simpleRoot j} := by
  rw [Shared.lev_one]
  ext x
  constructor
  · rintro ⟨a, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, sphi_simpleRoot_black χ hj⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨simpleRoot j, ⟨j, hj, rfl⟩, sphi_simpleRoot_black χ hj⟩

/-- `R S R = S` on `Φ_{≥-1}` (from `S R S R = 1` and `S S = 1` there; no hypothesis). -/
theorem rsr [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : Rphi χ (Sphi χ (Rphi χ a)) = Sphi χ a := by
  have hx : Rphi χ (Sphi χ (Rphi χ a)) ∈ aPos cs :=
    Shared.rphi_mem_aPos cs χ (Shared.sphi_mem_aPos cs χ (Shared.rphi_mem_aPos cs χ ha))
  calc Rphi χ (Sphi χ (Rphi χ a))
      = Sphi χ (Sphi χ (Rphi χ (Sphi χ (Rphi χ a)))) := (Shared.sphi_sphi cs χ hx).symm
    _ = Sphi χ a := by rw [Shared.sr_sr cs χ ha]

/-- `R(S(Π^(i+2))) = S(Π^(i))` for `i ≤ h + 1` (the levels lie in `Φ_{≥-1}` by (L1)). -/
theorem rphi_sphi_lev_add_two [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) {i : ℕ} (hi : i ≤ χ.order + 1) :
    Rphi χ '' (Sphi χ '' lev χ (i + 2)) = Sphi χ '' lev χ i := by
  rw [Shared.lev_add_two χ i, Set.image_image, Set.image_image]
  exact Set.image_congr (fun a ha => rsr cs χ (hL.1 i hi ha))

theorem sphi_lev_of [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    (htop : lev χ (χ.order + 1) = {a | ∃ j, χ.colour j = true ∧ a = -simpleRoot j}) :
    ∀ i, i ≤ χ.order + 1 → Sphi χ '' lev χ i = lev χ ((χ.order + 2 - i) % (χ.order + 2)) := by
  have hinj : Set.InjOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) := (Shared.rphi_bijOn cs χ).injOn
  have two : ∀ k, (k ≤ χ.order + 1 → Sphi χ '' lev χ k = lev χ ((χ.order + 2 - k) % (χ.order + 2))) ∧
      (k + 1 ≤ χ.order + 1 →
        Sphi χ '' lev χ (k + 1) = lev χ ((χ.order + 2 - (k + 1)) % (χ.order + 2))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · rw [Nat.sub_zero, Nat.mod_self]
        exact sphi_image_lev_zero χ
      · have e : (χ.order + 2 - (0 + 1)) % (χ.order + 2) = χ.order + 1 := by
          rw [show χ.order + 2 - (0 + 1) = χ.order + 1 by omega]
          exact Nat.mod_eq_of_lt (by omega)
        rw [e, htop]
        exact sphi_image_lev_one χ
    | succ k ih =>
      refine ⟨ih.2, fun hk => ?_⟩
      have hk0 : k ≤ χ.order + 1 := by omega
      have hk2 : k + 2 ≤ χ.order + 1 := by omega
      have e : (χ.order + 2 - (k + 1 + 1)) % (χ.order + 2) = χ.order - k := by
        rw [show χ.order + 2 - (k + 1 + 1) = χ.order - k by omega]
        exact Nat.mod_eq_of_lt (by omega)
      rw [e, show k + 1 + 1 = k + 2 from rfl]
      have h1 : Rphi χ '' (Sphi χ '' lev χ (k + 2)) = Rphi χ '' lev χ (χ.order - k) := by
        rw [rphi_sphi_lev_add_two cs χ hL hk0, ih.1 hk0, hL.2.2 (χ.order - k) (by omega),
          show χ.order - k + 2 = χ.order + 2 - k by omega]
      have hs1 : Sphi χ '' lev χ (k + 2) ⊆ (aPos cs : Set (B →₀ ℝ)) := by
        rintro _ ⟨a, ha, rfl⟩
        exact Shared.sphi_mem_aPos cs χ (hL.1 (k + 2) hk2 ha)
      exact (hinj.image_eq_image_iff hs1 (hL.1 (χ.order - k) (by omega))).mp h1
  exact fun i hi => (two i).1 hi

theorem blocks_lev_of [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    (huniq : ∀ {i j : ℕ} {a : B →₀ ℝ}, i ≤ χ.order + 1 → j ≤ χ.order + 1 → a ∈ lev χ i → a ∈ lev χ j →
      i = j)
    (htop : lev χ (χ.order + 1) = {a | ∃ j, χ.colour j = true ∧ a = -simpleRoot j}) :
    (∀ i, 1 ≤ i → i ≤ χ.order + 1 →
        ⇑(F16.CoxeterSystem.geometricRepresentation cs (χ.prod true)) '' lev χ i = lev χ (χ.order + 2 - i)) ∧
      (∀ i, i ≤ χ.order →
        ⇑(F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)) '' lev χ i = lev χ (χ.order - i)) ∧
      ∀ i, i ≤ χ.order + 1 → Sphi χ '' lev χ i = lev χ ((χ.order + 2 - i) % (χ.order + 2)) := by
  have hS := sphi_lev_of cs χ hL htop
  refine ⟨fun i hi1 hi2 => ?_, fun i hi => ?_, hS⟩
  ·
    have hcongr : ⇑(F16.CoxeterSystem.geometricRepresentation cs (χ.prod true)) '' lev χ i =
        Sphi χ '' lev χ i := by
      refine Set.image_congr (fun a ha => (Shared.sphi_of_not_mem_lev_zero χ (fun h0 => ?_)).symm)
      have := huniq hi2 (Nat.zero_le _) ha h0
      omega
    rw [hcongr, hS i hi2, Nat.mod_eq_of_lt (show χ.order + 2 - i < χ.order + 2 by omega)]
  ·
    have hcongr : ⇑(F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)) '' lev χ i =
        Sphi χ '' (Rphi χ '' lev χ i) := by
      rw [Set.image_image]
      refine Set.image_congr (fun a ha => ?_)
      refine (Shared.sr_of_not_negBlack cs χ (hL.1 i (by omega) ha) (fun hb => ?_)).symm
      have hmem : a ∈ lev χ (χ.order + 1) := by
        rw [htop]
        exact hb
      have := huniq (show i ≤ χ.order + 1 by omega) le_rfl ha hmem
      omega
    rw [hcongr, hL.2.2 i (by omega)]
    rcases Nat.lt_or_ge i χ.order with hlt | hge
    · rw [Nat.mod_eq_of_lt (show i + 2 < χ.order + 2 by omega), hS (i + 2) (by omega),
        show χ.order + 2 - (i + 2) = χ.order - i by omega,
        Nat.mod_eq_of_lt (show χ.order - i < χ.order + 2 by omega)]
    · have hih : i = χ.order := le_antisymm hi hge
      rw [hih, Nat.mod_self, Nat.sub_self]
      exact sphi_image_lev_zero χ

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem blocks_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    (∀ i, 1 ≤ i → i ≤ χ.order + 1 →
        ⇑(F16.CoxeterSystem.geometricRepresentation cs (χ.prod true)) '' lev χ i = lev χ (χ.order + 2 - i)) ∧
      (∀ i, i ≤ χ.order →
        ⇑(F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)) '' lev χ i = lev χ (χ.order - i)) ∧
      ∀ i, i ≤ χ.order + 1 → Sphi χ '' lev χ i = lev χ ((χ.order + 2 - i) % (χ.order + 2)) := by
  exact blocks_lev_of cs χ hL (fun hi hj hai haj => Shared.lev_unique cs χ hL hi hj hai haj)
    (Shared.top_levels cs χ hL).2

end Exports

end BlkApi

end F47
