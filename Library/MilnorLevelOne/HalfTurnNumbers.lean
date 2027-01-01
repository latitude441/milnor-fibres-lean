/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.FullTubes

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1

section

namespace FNUM
open _root_.FNUM hiding num_hi num_lo step_dn step_up unitProof_F5
open F1 F16 FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 add_rem flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE (WallC)

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
end Defs
end FNUM
end

section

namespace FNUM
open _root_.FNUM hiding num_hi num_lo step_dn step_up unitProof_F5
open F1 F16 FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 add_rem flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE (WallC)

section Pf
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C : Set (ℤ × B)} {b : ℤ × B}
local notation "LL" => Lp χ m

include hM hm hst in
/-- **the previous flip, with nothing between**: `b` becomes `dn b`, all numbers 0 -/
theorem step_dn {C : Set (ℤ × B)} {q : ℤ × B} (hC : IsCl χ st m C) (hq : q ∈ C) (h0 : ∀ e ∈ Rem χ st m C q, ¬ (q.1 - χ.order < e.1 ∧ e.1 < q.1)) :
    WallC χ st m (Add χ st m (Rem χ st m C q) (dn χ st q)) C (dn χ st q) q fun _ => 0 := by
  obtain ⟨-, ⟨b₀, hb, -⟩⟩ := PERC.flips hM χ hm hst hC hq
  have hn : ∀ e ∈ Rem χ st m C q, ¬ (b₀.1 < e.1 ∧ e.1 < q.1) := fun e he h => h0 e he ⟨by have := hb.hi; omega, h.2⟩
  have e1 : b₀ = dn χ st q := by rw [nxt_up hM χ hst hb hn, dn_up hM χ hst]
  subst e1
  obtain ⟨c, hc⟩ := TUBE.prev_wall hM χ hm hst hC hq hb
  refine zero_wall hM χ hm hst hc fun e he => ?_
  exact hn e (by rwa [(TUBE.wc_facts hM χ hm hst hc).2.2.1])

include hM hm hst in
/-- **the next flip, with nothing between** -/
theorem step_up {C : Set (ℤ × B)} {q : ℤ × B} (hC : IsCl χ st m C) (hq : q ∈ C) (h0 : ∀ e ∈ Rem χ st m C q, ¬ (q.1 < e.1 ∧ e.1 < q.1 + χ.order)) :
    WallC χ st m C (Add χ st m (Rem χ st m C q) (up χ st q)) q (up χ st q) fun _ => 0 := by
  obtain ⟨⟨b₀, hb, -⟩, -⟩ := PERC.flips hM χ hm hst hC hq
  have hn : ∀ e ∈ Rem χ st m C q, ¬ (q.1 < e.1 ∧ e.1 < b₀.1) := fun e he h => h0 e he ⟨h.1, by have := hb.hi; omega⟩
  have e1 : b₀ = up χ st q := nxt_up hM χ hst hb hn
  subst e1
  obtain ⟨c, hc⟩ := TUBE.wallC_ex hM χ hm hst hC hq hb
  exact zero_wall hM χ hm hst hc hn
end Pf

section Pf2
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "LL" => Lp χ m

include hM hm hst in
theorem num_lo {s : ℤ} {l : B} (hl : IsPl χ (s, l)) : NumLo χ st m s l := by
  have hL := LL_ge hM χ hm
  have hh := PERC.two_h hM χ
  have hJ : IsCl χ st m (Joint χ st m s ∅) := joint_cl hM χ hm hst s ∅
  have hbJ : (s, l) ∈ Joint χ st m s ∅ := place_mem χ hM hst hl (Or.inl rfl)
  have hD0 : Rpl χ st m (Joint χ st m s ∅) (s, l) (s, l) = Joint χ st m s ∅ := add_rem hM χ hst hJ.1 hbJ
  have key : ∀ r ≤ m, IsCl χ st m (Rpl χ st m (Joint χ st m s ∅) (s, l) ((dn χ st)^[r] (s, l))) ∧ Rem χ st m (Rpl χ st m (Joint χ st m s ∅) (s, l) ((dn χ st)^[r] (s, l))) ((dn χ st)^[r] (s, l)) = Rem χ st m (Joint χ st m s ∅) (s, l) := by
    intro r
    induction r with
    | zero => intro _; rw [Function.iterate_zero_apply, hD0]; exact ⟨hJ, rfl⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := step_dn hM χ hm hst h1 (Or.inr ⟨0, (sh_zero' χ _).symm⟩) fun e he => by
        rw [h2] at he; rw [dn_pow]; exact gap_dn hM χ hm (by omega) he.1
      have h4 := (TUBE.wc_facts hM χ hm hst h3).2.2.1
      rw [h2] at h3 h4
      rw [Function.iterate_succ_apply']
      exact ⟨h3.clu, h4.symm⟩
  have hw : ∀ r < m, WallC χ st m (Rpl χ st m (Joint χ st m s ∅) (s, l) ((dn χ st)^[r + 1] (s, l))) (Rpl χ st m (Joint χ st m s ∅) (s, l) ((dn χ st)^[r] (s, l))) ((dn χ st)^[r + 1] (s, l)) ((dn χ st)^[r] (s, l)) fun _ => 0 := fun r hr => by
    obtain ⟨h1, h2⟩ := key r hr.le
    have h3 := step_dn hM χ hm hst h1 (Or.inr ⟨0, (sh_zero' χ _).symm⟩) fun e he => by
      rw [h2] at he; rw [dn_pow]; exact gap_dn hM χ hm hr he.1
    rw [h2] at h3; rw [Function.iterate_succ_apply']; exact h3
  have hDm : Rpl χ st m (Joint χ st m s ∅) (s, l) ((dn χ st)^[m] (s, l)) = Add χ st m (Rem χ st m (Joint χ st m s ∅) (s, l)) (s + 2, l) := by
    rw [← sh_dn_m hM χ hst (m := m) (s, l)]; exact (TUBE.add_sh hM χ hst _ 1 _).symm
  have hcl := (key m le_rfl).1
  rw [hDm] at hcl
  have hl2 : IsPl χ (s + 2, l) := PERC.pl2 χ hl
  have hDJ : Add χ st m (Rem χ st m (Joint χ st m s ∅) (s, l)) (s + 2, l) = Joint χ st m s {l} := by
    refine hcl.eq_of_subset (joint_cl hM χ hm hst s {l}).1 ?_
    rintro x (⟨⟨y, h1, h2, h3⟩, h4⟩ | h)
    · refine ⟨y, h1, ?_, h3⟩
      rcases h2 with h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inl ⟨h.1, fun h5 => h4 ?_⟩)
        have : y = (s, l) := Prod.ext h.1 h5
        rw [← this]; exact h3
      · exact absurd h.2 fun h => h
    · exact ⟨_, hl2, Or.inr (Or.inr ⟨rfl, rfl⟩), h⟩
  refine ⟨hD0, hDm.trans hDJ, hw, ?_⟩
  obtain ⟨⟨b', hb, -⟩, -⟩ := PERC.flips hM χ hm hst hJ hbJ
  have e1 : b' = (s + 2, l) := by
    rcases hb.gap (s + 2, l) hl2 hcl (by dsimp only; omega) hb.lo with h | h
    · have := congrArg Prod.fst h; dsimp only at this; omega
    · exact h.symm
  subst e1
  obtain ⟨c, hc⟩ := TUBE.wallC_ex hM χ hm hst hJ hbJ hb
  rw [hDJ] at hc
  obtain ⟨n1, n2⟩ := num_two hM χ hm hst hl hc fun e he => ⟨place_mem χ hM hst he (Or.inr rfl), fun h => by
    have := congrArg Prod.fst (bt_ne hM χ hm (s := s) ⟨by dsimp only; omega, by dsimp only; omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩ h); dsimp only at this; omega⟩
  refine ⟨c, hc, fun k hk hkl => n2 _ ((mem_Wn χ).2 ⟨⟨place_mem χ hM hst hk (Or.inl rfl), fun h => ?_⟩, by dsimp only; omega, by dsimp only; omega⟩) (by dsimp only; omega), n1⟩
  exact hkl (congrArg Prod.snd (bt_ne hM χ hm (s := s) ⟨by dsimp only; omega, by dsimp only; omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩ h)).symm

include hM hm hst in
theorem num_hi {s : ℤ} {l : B} (hl : IsPl χ (s + 1, l)) : NumHi χ st m s l := by
  have hL := LL_ge hM χ hm
  have hh := PERC.two_h hM χ
  have hJ : IsCl χ st m (Joint χ st m s ∅) := joint_cl hM χ hm hst s ∅
  have hbJ : (s + 1, l) ∈ Joint χ st m s ∅ := place_mem χ hM hst hl (Or.inr rfl)
  have hD0 : Rpl χ st m (Joint χ st m s ∅) (s + 1, l) (s + 1, l) = Joint χ st m s ∅ := add_rem hM χ hst hJ.1 hbJ
  have key : ∀ r ≤ m, IsCl χ st m (Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((up χ st)^[r] (s + 1, l))) ∧ Rem χ st m (Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((up χ st)^[r] (s + 1, l))) ((up χ st)^[r] (s + 1, l)) = Rem χ st m (Joint χ st m s ∅) (s + 1, l) := by
    intro r
    induction r with
    | zero => intro _; rw [Function.iterate_zero_apply, hD0]; exact ⟨hJ, rfl⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := step_up hM χ hm hst h1 (Or.inr ⟨0, (sh_zero' χ _).symm⟩) fun e he => by
        rw [h2] at he; rw [up_pow]; exact gap_up hM χ hm (by omega) he.1
      obtain ⟨h5, -, h4, -⟩ := TUBE.wc_facts hM χ hm hst h3
      rw [h2] at h4 h5
      rw [Function.iterate_succ_apply']
      exact ⟨h5, h4⟩
  have hw : ∀ r < m, WallC χ st m (Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((up χ st)^[r] (s + 1, l))) (Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((up χ st)^[r + 1] (s + 1, l))) ((up χ st)^[r] (s + 1, l)) ((up χ st)^[r + 1] (s + 1, l)) fun _ => 0 := fun r hr => by
    obtain ⟨h1, h2⟩ := key r hr.le
    have h3 := step_up hM χ hm hst h1 (Or.inr ⟨0, (sh_zero' χ _).symm⟩) fun e he => by
      rw [h2] at he; rw [up_pow]; exact gap_up hM χ hm hr he.1
    rw [h2] at h3; rw [Function.iterate_succ_apply']; exact h3
  have e0 : shk χ st m (-1) ((up χ st)^[m] (s + 1, l)) = (s - 1, l) := (sh_up_m hM χ hst (m := m) (s + 1, l)).trans (Prod.ext (by dsimp only; ring) rfl)
  have hDm : Rpl χ st m (Joint χ st m s ∅) (s + 1, l) ((up χ st)^[m] (s + 1, l)) = Add χ st m (Rem χ st m (Joint χ st m s ∅) (s + 1, l)) (s - 1, l) := by
    rw [← e0]; exact (TUBE.add_sh hM χ hst _ (-1) _).symm
  have hcl := (key m le_rfl).1
  rw [hDm] at hcl
  have hl2 : IsPl χ (s - 1, l) := by
    unfold IsPl at hl ⊢; dsimp only at hl ⊢; rw [hl]; congr 1; rw [show (s - 1) % 2 = (s + 1) % 2 by omega]
  refine ⟨hD0, ⟨-1, e0.symm⟩, hw, ?_⟩
  rw [hDm]
  obtain ⟨-, ⟨b₀, hb, -⟩⟩ := PERC.flips hM χ hm hst hJ hbJ
  have e1 : b₀ = (s - 1, l) := by
    rcases hb.gap (s - 1, l) hl2 hcl (by have := hb.lo; dsimp only at this ⊢; omega) (by dsimp only; omega) with h | h
    · exact h.symm
    · have := congrArg Prod.fst h; dsimp only at this; omega
  subst e1
  obtain ⟨c, hc⟩ := TUBE.prev_wall hM χ hm hst hJ hbJ hb
  have hR := (TUBE.wc_facts hM χ hm hst hc).2.2.1
  have hc' : WallC χ st m (Add χ st m (Rem χ st m (Joint χ st m s ∅) (s + 1, l)) (s - 1, l)) (Joint χ st m s ∅) (s - 1, l) (s - 1 + 2, l) c := by rw [show s - 1 + 2 = s + 1 by ring]; exact hc
  obtain ⟨n1, n2⟩ := num_two hM χ hm hst hl2 hc' fun e he => by
    rw [← hR]; rw [show s - 1 + 1 = s by ring] at he ⊢
    exact ⟨place_mem χ hM hst he (Or.inl rfl), fun h => by
      have := congrArg Prod.fst (bt_ne hM χ hm (s := s) ⟨by dsimp only; omega, by dsimp only; omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩ h); dsimp only at this; omega⟩
  refine ⟨c, hc, fun k hk => ?_, fun e he hel => n2 _ ((mem_Wn χ).2 ⟨?_, by dsimp only; omega, by dsimp only; omega⟩) (by dsimp only; omega)⟩
  · have := n1 k (by rw [show s - 1 + 1 = s by ring]; exact hk)
    rwa [show s - 1 + 1 = s by ring] at this
  · rw [← hR]
    exact ⟨place_mem χ hM hst he (Or.inr rfl), fun h => hel (congrArg Prod.snd (bt_ne hM χ hm (s := s) ⟨by dsimp only; omega, by dsimp only; omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩ h)).symm⟩
end Pf2

/-- **F5 (NUMBERS)** -/
theorem unitProof_F5 : UNIT_F5 := fun B W _ _ M _ _ cs hM χ m hm st hst s l => ⟨num_lo hM χ hm hst, num_hi hM χ hm hst⟩
end FNUM
end
end K1
