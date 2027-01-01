/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Joined facets stay joined under the two reflections

Setting. A label `a` has a column `col(a)` between `0` and `h + 1`, and `x_a = (1 - c)⁻¹ a`. The number `β_a(l_b)` is a pairing of `x_a` with `x_b`; if `col(b) ≥ col(a) + 2`, then `x_a` is replaced by `c x_a`. Two facets are joined if the pairings of their points are the numbers `β_a(l_b)`. `UNIT_P6S1` says that `(S, SR)` and each element of `W` keep this relation.

HAND PROOF.
1. (`joined_act`) An element of `W` keeps the form and does not change the labels.
2. (`reflected_first_label`, `reflected_second_label`) `S` sends the column `j` to the column `h + 2 - j` for `j ≠ 0` and keeps the column `0`; `SR` sends the column `i` to `h - i`, or keeps the last column. The vectors `x_a`, `x_b` change by the element of the reflection and a sign, but at the column that is kept there is no sign.
3. (`beta_of_levels`) So for columns `i` and `j` with no boundary case, the reflection exchanges the case `j ≥ i + 2` with the case `j ≤ i`, and the pairings are equal because the form is invariant.
4. (`adjacent_orthogonal`) For `j = i + 1` both columns stay consecutive. Here the two possible values agree, because their difference is the pairing of `a` with `x_b`, and this is `0` for labels in consecutive columns. This is proved by induction on the column, with the mesh relation `x_b + c x_b = (sum over the neighbours)`.
5. (`beta_first_boundary`, `beta_last_boundary`, `reflected_pair`) If `b` is in the column `0`, or `a` is in the last column, then both sides change by the sign `-1`. If both cases occur, the two signs cancel.

FIDELITY. This is a support file. `UNIT_P6S1` holds for each finite irreducible Coxeter system. It is not a printed statement of the paper.
-/

namespace P6S1

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `l_a = c_w x_a`. -/
noncomputable def lpt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a)

/-- `col(a)`: the level of the label `a`. -/
noncomputable def col [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  sInf {i : ℕ | a ∈ lev χ i}

/-- `β_a(l_b)`. -/
noncomputable def beta [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) : ℝ :=
  if col χ a + 2 ≤ col χ b then F16.CoxeterMatrix.geometricForm M (lpt χ (Rphi χ a)) (lpt χ b)
  else F16.CoxeterMatrix.geometricForm M (lpt χ a) (lpt χ b)

/-- The facets with vertex sets `s` (first) and `t` (second) are joined. -/
def joined [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (s t : Finset (CPFVtx B)) : Prop :=
  ∀ vb ∈ s, ∀ va ∈ t, F16.CoxeterMatrix.geometricForm M vb.pt va.pt = beta χ va.root vb.root

/-- Lemma S1: joined facets stay joined under `S` on the first and `SR` on the second, and under any `u` on both. -/
def UNIT_P6S1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), ∀ s ∈ facets (cpf cs χ), ∀ t ∈ facets (cpf cs χ), joined χ s t →
      joined χ (s.image (Fx χ Refl.S)) (t.image (Fx χ Refl.SR)) ∧
      ∀ u : W, joined χ (s.image (act cs u)) (t.image (act cs u))

end P6S1

namespace HXP6S1Aux

open F1 F16 P6S1

attribute [local instance] CPFVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]

theorem joined_act {cs : CoxeterSystem M W} (χ : Bicolouring cs) {s t : Finset (CPFVtx B)}
    (h : joined χ s t) (u : W) : joined χ (s.image (act cs u)) (t.image (act cs u)) := by
  intro vb hvb va hva
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hvb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hva
  change F16.CoxeterMatrix.geometricForm M _ _ = beta χ a.root b.root
  exact (F16.Glue.geometricForm_geometricRepresentation cs u b.pt a.pt).trans (h b hb a ha)

local notation "form" => F16.CoxeterMatrix.geometricForm

local notation "rep" => F16.CoxeterSystem.geometricRepresentation

variable [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

private theorem col_of_level (hL : F44.LevelsL1 χ) {a : B →₀ ℝ} {i : ℕ}
    (hi : i ≤ χ.order + 1) (ha : a ∈ lev χ i) : col χ a = i := by
  have hmin : col χ a ≤ i := Nat.sInf_le (s := {k : ℕ | a ∈ lev χ k}) ha
  have hmem : a ∈ lev χ (col χ a) :=
    Nat.sInf_mem (s := {k : ℕ | a ∈ lev χ k}) ⟨i, ha⟩
  exact F47.Shared.lev_unique cs χ hL (hmin.trans hi) hi hmem ha

private theorem rotate_below_top (hL : F44.LevelsL1 χ) {a : B →₀ ℝ} {i : ℕ}
    (hi : i < χ.order) (ha : a ∈ lev χ i) :
    Rphi χ a = rep cs (χ.prod true * χ.prod false) a ∧
    xv χ (Rphi χ a) = rep cs (χ.prod true * χ.prod false) (xv χ a) := by
  obtain ⟨hw, hb⟩ := F44.top_levels cs χ hL
  have hc := col_of_level hL (by omega : i ≤ χ.order + 1) ha
  have hr : Rphi χ a = rep cs (χ.prod true * χ.prod false) a := by
    apply F44.Vert.rphi_other
    · intro h
      have hm : a ∈ lev χ χ.order := by rwa [hw]
      have := col_of_level hL (Nat.le_succ _) hm
      omega
    · intro h
      have hm : a ∈ lev χ (χ.order + 1) := by rwa [hb]
      have := col_of_level hL le_rfl hm
      omega
  exact ⟨hr, by rw [hr, F44.Orth.xv_cox]⟩

private theorem beta_of_levels (hL : F44.LevelsL1 χ) {a b : B →₀ ℝ} {i j : ℕ}
    (hi : i ≤ χ.order + 1) (hj : j ≤ χ.order + 1) (ha : a ∈ lev χ i) (hb : b ∈ lev χ j) :
    beta χ a b = if i + 2 ≤ j then form M (rep cs (χ.prod true * χ.prod false) (xv χ a)) (xv χ b)
                 else form M (xv χ a) (xv χ b) := by
  rw [beta, col_of_level hL hi ha, col_of_level hL hj hb]
  split_ifs with h
  · simp only [lpt, F16.Glue.geometricForm_geometricRepresentation,
      (rotate_below_top hL (by omega : i < χ.order) ha).2]
  · exact F16.Glue.geometricForm_geometricRepresentation cs _ _ _

/-- In consecutive columns the difference between the two possible first arguments
of the pairing is orthogonal to the second. -/
private theorem adjacent_orthogonal (hL : F44.LevelsL1 χ) (i : ℕ) :
    ∀ {a b : B →₀ ℝ}, i ≤ χ.order → a ∈ lev χ i → b ∈ lev χ (i + 1) →
      form M a (xv χ b) = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro a b hi ha hb
    cases i with
    | zero =>
      obtain ⟨k, hk, rfl⟩ := (F44.Bridge.mem_lev_zero χ a).1 ha
      obtain ⟨j, hj, rfl⟩ := (F44.Bridge.mem_lev_one χ b).1 hb
      have hkj : j ≠ k := fun h => by simp [h, hk] at hj
      rw [map_neg, LinearMap.neg_apply, (F44.form_xv cs χ _).1 k hk]
      simp [simpleRoot, hkj]
    | succ i =>
      cases i with
      | zero =>
        obtain ⟨j, hj, rfl⟩ := (F44.Bridge.mem_lev_one χ a).1 ha
        change b ∈ lev χ (0 + 2) at hb
        rw [F47.Shared.lev_add_two] at hb
        obtain ⟨u, hu, rfl⟩ := hb
        obtain ⟨k, hk, rfl⟩ := (F44.Bridge.mem_lev_zero χ u).1 hu
        have hkj : k ≠ j := fun h => by simp [h, hj] at hk
        have hneg : rep cs (χ.prod true) (simpleRoot j) = -simpleRoot j :=
          F20.TauApi.TauInt.prod_simpleRoot_self cs (F44.Bridge.to20 χ) hj
        rw [(rotate_below_top hL (by omega : 0 < χ.order) hu).2,
          F16.Glue.geometricRepresentation_mul_apply,
          ← F44.Orth.form_selfAdj cs (F44.Bridge.prod_mul_self cs χ true), hneg,
          map_neg, LinearMap.neg_apply,
          ← F44.Orth.form_selfAdj cs (F44.Bridge.prod_mul_self cs χ false),
          (F44.form_xv cs χ _).2 j hj]
        simp [simpleRoot, hkj]
      | succ k =>
        change a ∈ lev χ (k + 2) at ha
        change b ∈ lev χ ((k + 1) + 2) at hb
        rw [F47.Shared.lev_add_two] at ha hb
        obtain ⟨u, hu, rfl⟩ := ha
        obtain ⟨v, hv, rfl⟩ := hb
        rw [(rotate_below_top hL (by omega : k < χ.order) hu).1,
          (rotate_below_top hL (by omega : k + 1 < χ.order) hv).2,
          F16.Glue.geometricForm_geometricRepresentation]
        exact ih k (by omega) (by omega) hu hv

private theorem at_first_column (hL : F44.LevelsL1 χ) {b : B →₀ ℝ} {j : ℕ}
    (hj : j ≤ χ.order + 1) (hb : b ∈ lev χ j) :
    (∃ k, χ.colour k = false ∧ b = -simpleRoot k) ↔ j = 0 := by
  rw [← F44.Bridge.mem_lev_zero]
  constructor
  · exact F47.Shared.lev_unique cs χ hL hj (Nat.zero_le _) hb
  · rintro rfl
    exact hb

private theorem at_last_column (hL : F44.LevelsL1 χ) {a : B →₀ ℝ} {i : ℕ}
    (hi : i ≤ χ.order + 1) (ha : a ∈ lev χ i) :
    (∃ k, χ.colour k = true ∧ a = -simpleRoot k) ↔ i = χ.order + 1 := by
  change a ∈ {v | ∃ k, χ.colour k = true ∧ v = -simpleRoot k} ↔ _
  rw [← (F44.top_levels cs χ hL).2]
  constructor
  · exact F47.Shared.lev_unique cs χ hL hi le_rfl ha
  · rintro rfl
    exact ha

private theorem reflected_first_label (hL : F44.LevelsL1 χ) {b : B →₀ ℝ} {j : ℕ}
    (hj : j ≤ χ.order + 1) (hj0 : j ≠ 0) (hb : b ∈ lev χ j) :
    Sphi χ b ∈ lev χ (χ.order + 2 - j) ∧
      xv χ (Sphi χ b) = -rep cs (χ.prod false) (xv χ b) := by
  have hn : b ∉ lev χ 0 := by
    intro hm
    exact hj0 (F47.Shared.lev_unique cs χ hL hj (Nat.zero_le _) hb hm)
  rw [F47.Shared.sphi_of_not_mem_lev_zero χ hn]
  refine ⟨?_, (F44.Bridge.x_comm cs χ b).1⟩
  rw [← (F47.BlkApi.blocks_lev cs χ hL).1 j (by omega) hj]
  exact ⟨b, hb, rfl⟩

private theorem reflected_second_label (hL : F44.LevelsL1 χ) {a : B →₀ ℝ} {i : ℕ}
    (hi : i ≤ χ.order) (ha : a ∈ lev χ i) :
    Sphi χ (Rphi χ a) ∈ lev χ (χ.order - i) ∧
      xv χ (Sphi χ (Rphi χ a)) = -rep cs (χ.prod false * χ.prod true * χ.prod false) (xv χ a) := by
  have hbound : i ≤ χ.order + 1 := by omega
  have hn := (at_last_column hL hbound ha).not.mpr (by omega)
  rw [F47.Shared.sr_of_not_negBlack cs χ (hL.1 i hbound ha) hn]
  refine ⟨?_, (F44.Bridge.x_comm cs χ a).2⟩
  rw [← (F47.BlkApi.blocks_lev cs χ hL).2.1 i hi]
  exact ⟨a, ha, rfl⟩

private theorem beta_interior (hL : F44.LevelsL1 χ) {a b : B →₀ ℝ} {i j : ℕ}
    (hi : i ≤ χ.order) (hj : j ≤ χ.order + 1) (hj0 : j ≠ 0)
    (ha : a ∈ lev χ i) (hb : b ∈ lev χ j) :
    beta χ (Sphi χ (Rphi χ a)) (Sphi χ b) = beta χ a b := by
  obtain ⟨ha', hxa⟩ := reflected_second_label hL hi ha
  obtain ⟨hb', hxb⟩ := reflected_first_label hL hj hj0 hb
  have hplain : form M (xv χ (Sphi χ (Rphi χ a))) (xv χ (Sphi χ b)) =
      form M (rep cs (χ.prod true * χ.prod false) (xv χ a)) (xv χ b) := by
    simp only [hxa, hxb, F16.Glue.geometricRepresentation_mul_apply, map_neg,
      LinearMap.neg_apply, neg_neg, F16.Glue.geometricForm_geometricRepresentation]
  have hshift : form M (rep cs (χ.prod true * χ.prod false) (xv χ (Sphi χ (Rphi χ a))))
        (xv χ (Sphi χ b)) = form M (xv χ a) (xv χ b) := by
    simp only [hxa, hxb, F16.Glue.geometricRepresentation_mul_apply, map_neg,
      LinearMap.neg_apply, neg_neg, F47.OptApi.prod_prod_apply, F16.Glue.geometricForm_geometricRepresentation]
  rw [beta_of_levels hL (by omega) (by omega) ha' hb',
    beta_of_levels hL (by omega) hj ha hb, hplain, hshift]
  by_cases hji : j ≤ i
  · rw [ite_eq_left (by omega : χ.order - i + 2 ≤ χ.order + 2 - j), ite_eq_right (by omega : ¬ i + 2 ≤ j)]
  · rw [ite_eq_right (by omega : ¬ χ.order - i + 2 ≤ χ.order + 2 - j)]
    by_cases hsep : i + 2 ≤ j
    · rw [ite_eq_left hsep]
    · rw [ite_eq_right hsep]
      have he : j = i + 1 := by omega
      have hz := adjacent_orthogonal hL i hi ha (he ▸ hb)
      rw [← F44.Bridge.xv_sub cs χ a, map_sub, LinearMap.sub_apply, sub_eq_zero] at hz
      exact hz.symm

private theorem beta_first_boundary (hL : F44.LevelsL1 χ) {a b : B →₀ ℝ} {i : ℕ}
    (hi : i ≤ χ.order) (ha : a ∈ lev χ i) (hb : b ∈ lev χ 0) :
    beta χ (Sphi χ (Rphi χ a)) (Sphi χ b) = -beta χ a b := by
  obtain ⟨k, hk, rfl⟩ := (F44.Bridge.mem_lev_zero χ b).1 hb
  obtain ⟨ha', hxa⟩ := reflected_second_label hL hi ha
  have hflip : rep cs (χ.prod false) (-simpleRoot k) = simpleRoot k :=
    F20.TauApi.TauInt.prod_neg_simpleRoot_self cs (F44.Bridge.to20 χ) hk
  have hfix := (F44.Bridge.x_comm cs χ (-simpleRoot k)).2
  rw [hflip, F44.Orth.xv_neg, map_neg, neg_neg] at hfix
  have hfixed : rep cs (χ.prod false * χ.prod true * χ.prod false) (xv χ (-simpleRoot k)) =
      xv χ (-simpleRoot k) := by
    simp only [F44.Orth.xv_neg, map_neg, ← hfix]
  rw [F44.Vert.sphi_white χ hk, beta_of_levels hL (by omega) (Nat.zero_le _) ha' hb,
    beta_of_levels hL (by omega) (Nat.zero_le _) ha hb,
    ite_eq_right (by omega : ¬ χ.order - i + 2 ≤ 0), ite_eq_right (by omega : ¬ i + 2 ≤ 0),
    hxa, map_neg, LinearMap.neg_apply]
  apply congrArg Neg.neg
  exact (congrArg (form M _) hfixed.symm).trans
    (F16.Glue.geometricForm_geometricRepresentation cs _ _ _)

private theorem beta_last_boundary (hL : F44.LevelsL1 χ) {a b : B →₀ ℝ} {j : ℕ}
    (hj : j ≤ χ.order + 1) (hj0 : j ≠ 0) (ha : a ∈ lev χ (χ.order + 1)) (hb : b ∈ lev χ j) :
    beta χ (Sphi χ (Rphi χ a)) (Sphi χ b) = -beta χ a b := by
  obtain ⟨k, hk, rfl⟩ := (at_last_column hL le_rfl ha).2 rfl
  obtain ⟨hb', hxb⟩ := reflected_first_label hL hj hj0 hb
  have hfix := F44.Orth.cw_fix cs χ (-simpleRoot k) (by
    intro t ht
    have hkt : k ≠ t := fun h => by simp [h, ht] at hk
    simp [simpleRoot, hkt])
  rw [F44.Vert.srphi_neg_black χ hk, beta_of_levels hL le_rfl (by omega) ha hb',
    beta_of_levels hL le_rfl hj ha hb,
    ite_eq_right (by omega : ¬ χ.order + 1 + 2 ≤ χ.order + 2 - j),
    ite_eq_right (by omega : ¬ χ.order + 1 + 2 ≤ j), hxb, map_neg,
    ← F44.Orth.form_selfAdj cs (F44.Bridge.prod_mul_self cs χ false), hfix]

private theorem reflected_pair (hL : F44.LevelsL1 χ) {a b : CPFVtx B}
    (ha : a ∈ verts (cpf cs χ)) (hb : b ∈ verts (cpf cs χ))
    (hab : form M b.pt a.pt = beta χ a.root b.root) :
    form M (Fx χ Refl.S b).pt (Fx χ Refl.SR a).pt =
      beta χ (Fx χ Refl.SR a).root (Fx χ Refl.S b).root := by
  classical
  obtain ⟨i, ⟨hi, hai⟩, _⟩ := hL.2.1 a.root ((F44.Vert.mem_verts_cpf cs χ a).1 ha).1
  obtain ⟨j, ⟨hj, hbj⟩, _⟩ := hL.2.1 b.root ((F44.Vert.mem_verts_cpf cs χ b).1 hb).1
  change form M (Sx χ b).pt (SRx χ a).pt = beta χ (Sphi χ (Rphi χ a.root)) (Sphi χ b.root)
  rw [F44.sx_eq cs χ b hb, (F44.rx_eq cs χ hL a ha).2]
  simp only [at_first_column hL hj hbj, at_last_column hL hi hai]
  by_cases hzero : j = 0
  · subst j
    by_cases hend : i = χ.order + 1
    · subst i
      obtain ⟨k, hk, hbk⟩ := (F44.Bridge.mem_lev_zero χ b.root).1 hbj
      obtain ⟨l, hl, hal⟩ := (at_last_column hL le_rfl hai).2 rfl
      simpa [hbk, hal, F44.Vert.sphi_white χ hk, F44.Vert.srphi_neg_black χ hl]
        using hab
    · simp [hend, hab, beta_first_boundary hL (by omega) hai hbj]
  · by_cases hend : i = χ.order + 1
    · subst i
      simp [hzero, hab,
        beta_last_boundary hL hj hzero hai hbj]
    · simp only [ite_eq_right hzero, ite_eq_right hend, map_neg, LinearMap.neg_apply, neg_neg, hab,
        beta_interior hL (by omega) hj hzero hai hbj]

theorem joined_reflections (hirr : IsIrreducible M) {s t : Finset (CPFVtx B)}
    (hs : s ∈ facets (cpf cs χ)) (ht : t ∈ facets (cpf cs χ)) (h : joined χ s t) :
    joined χ (s.image (Fx χ Refl.S)) (t.image (Fx χ Refl.SR)) := by
  intro vb hvb va hva
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hvb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hva
  exact reflected_pair (F44.OptApi.levelsL1_at cs hirr χ)
    (cpf_face_subset_verts cs χ t (Finset.mem_filter.mp ht).1 ha)
    (cpf_face_subset_verts cs χ s (Finset.mem_filter.mp hs).1 hb) (h b hb a ha)

end HXP6S1Aux

theorem P6S1.unitProof_P6S1 : P6S1.UNIT_P6S1 := by
  intro B W _ _ M _ _ cs hirr χ s hs t ht h
  exact ⟨HXP6S1Aux.joined_reflections hirr hs ht h, HXP6S1Aux.joined_act χ h⟩
