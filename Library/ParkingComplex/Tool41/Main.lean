/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step72.Lev
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The level index is the unique decoration of the almost positive roots

HAND PROOF. Let h be the order of the bipartite Coxeter element. The almost positive roots are divided into the levels 0, ..., h + 1. Level 0 contains
the negatives of the white simple roots, level 1 the black simple roots, and the rotation R sends level p to level p + 2 modulo h + 2.
A decoration is a function k to the integers modulo 2(h + 2) with these properties: k is 0 on level 0 and 1 on level 1; under R the value increases by
2, and under the reflection S it changes its sign, with an extra h + 2 exactly when the point x_a is sent to -x_a. The file proves that the level
index is a decoration (`isDecoration_kDec`) and that each decoration is equal to it (`eq_kDec_of_isDecoration`).
The level index is well defined, because the levels cover the almost positive roots and are disjoint (`levIdx_spec`, `levIdx_eq`). The maps S and S R
are involutions, so R S R = S (`rsr_eq_s`). By induction in steps of 2, S sends level p to level -p modulo h + 2 (`sphi_lev`): levels 0 and 1 are
direct, and for a = R b the relation R S R b = S b fixes the level of S a.
For the rule on R, the point changes its sign exactly on levels h and h + 1 (`rx_pt_pos`, `rx_pt_neg`), and exactly there p + 2 is reduced modulo h +
2. So the extra term h + 2 is correct modulo 2(h + 2). For S the point is fixed exactly on level 0 (`sx_pt_pos`, `sx_pt_neg`), and on the other levels
h + 2 - p is -p plus h + 2. The two cases of the definition exclude each other because x_a is not zero.
Uniqueness: a decoration is given on levels 0 and 1, and the rule for R gives its values on level p + 2 from those on level p.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT41

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def Twist {n : ℕ} (m : ℕ) (y' y : B →₀ ℝ) (k' k : ZMod n) : Prop :=
  (y' = y ∧ k' = k) ∨ (y' = -y ∧ k' = k + (m : ZMod n))

def IsDecoration [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  (∀ i, χ.colour i = false → k (-simpleRoot i) = 0) ∧
    (∀ j, χ.colour j = true → k (simpleRoot j) = 1) ∧
    (∀ a ∈ aPos cs, Twist (χ.order + 2) (Rx χ ⟨a, xv χ a⟩).pt (xv χ a) (k (Rphi χ a)) (k a + 2)) ∧
    ∀ a ∈ aPos cs, Twist (χ.order + 2) (Sx χ ⟨a, xv χ a⟩).pt (xv χ a) (k (Sphi χ a)) (-k a)

def DecorationExists : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, ∃ k, IsDecoration cs χ k

end Decoration

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

/-- THE DECORATION: the level index read in `ℤ/2(h+2)`, i.e. `ζ(a) = exp(iπ levIdx(a)/(h+2))`
(`k(R^m(-α_i)) = 2m`, `k(R^m(α_j)) = 2m+1`; `k(α_i) = h` for `i` white, `k(-α_j) = h+1` for `j` black). -/
noncomputable def kDec [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    ZMod (2 * (χ.order + 2)) :=
  (levIdx χ a : ZMod (2 * (χ.order + 2)))

end Witness

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private lemma lev_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    lev χ 0 = {a | ∃ j, χ.colour j = false ∧ a = -simpleRoot j} := by
  unfold lev
  have h0 : 0 % 2 = 0 := rfl
  have hd : 0 / 2 = 0 := rfl
  rw [ite_eq_left h0, hd, Function.iterate_zero, Set.image_id]

private lemma lev_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    lev χ 1 = {a | ∃ j, χ.colour j = true ∧ a = simpleRoot j} := by
  unfold lev
  have h1 : ¬ (1 % 2 = 0) := by decide
  have hd : 1 / 2 = 0 := rfl
  rw [ite_eq_right h1, hd, Function.iterate_zero, Set.image_id]

private lemma base_mem_verts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (⟨a, xv χ a⟩ : CPFVtx B) ∈ verts (cpf cs χ) :=
  (F44.Vert.mem_verts_cpf cs χ ⟨a, xv χ a⟩).mpr
    ⟨ha, 1, (F16.Glue.geometricRepresentation_one_apply cs (xv χ a)).symm⟩

private lemma rx_pt_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : F44.LevelsL1 χ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    ((∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨
      ∃ i, χ.colour i = true ∧ a = -simpleRoot i) →
    (Rx χ ⟨a, xv χ a⟩).pt = -xv χ a := by
  have h := congrArg CPFVtx.pt (F44.rx_eq cs χ hL ⟨a, xv χ a⟩ (base_mem_verts cs χ ha)).1
  dsimp only at h
  rw [h]
  split_ifs with hc
  · intro _
    rfl
  · intro hcond
    exact False.elim (hc hcond)

private lemma rx_pt_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hL : F44.LevelsL1 χ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    ¬ ((∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨
      ∃ i, χ.colour i = true ∧ a = -simpleRoot i) →
    (Rx χ ⟨a, xv χ a⟩).pt = xv χ a := by
  have h := congrArg CPFVtx.pt (F44.rx_eq cs χ hL ⟨a, xv χ a⟩ (base_mem_verts cs χ ha)).1
  dsimp only at h
  rw [h]
  split_ifs with hc
  · intro hncond
    exact False.elim (hncond hc)
  · intro _
    rfl

private lemma sx_pt_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (∃ i, χ.colour i = false ∧ a = -simpleRoot i) →
    (Sx χ ⟨a, xv χ a⟩).pt = xv χ a := by
  have h := congrArg CPFVtx.pt (F44.sx_eq cs χ ⟨a, xv χ a⟩ (base_mem_verts cs χ ha))
  dsimp only at h
  rw [h]
  split_ifs with hc
  · intro _
    rfl
  · intro hcond
    exact False.elim (hc hcond)

private lemma sx_pt_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (¬ ∃ i, χ.colour i = false ∧ a = -simpleRoot i) →
    (Sx χ ⟨a, xv χ a⟩).pt = -xv χ a := by
  have h := congrArg CPFVtx.pt (F44.sx_eq cs χ ⟨a, xv χ a⟩ (base_mem_verts cs χ ha))
  dsimp only at h
  rw [h]
  split_ifs with hc
  · intro hncond
    exact False.elim (hncond hc)
  · intro _
    rfl

private lemma xv_ne_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : xv χ a ≠ 0 := by
  intro h0
  have hspec := F48.XApi.xv_spec cs χ a
  rw [h0, map_zero, sub_zero] at hspec
  exact F16.Glue.root_ne_zero cs (F44.Vert.mem_roots_of_mem_aPos cs ha) hspec.symm

private lemma self_ne_neg_of_ne_zero {x : B →₀ ℝ} (hx : x ≠ 0) : x ≠ -x := by
  intro heq
  apply hx
  ext i
  have hi : x i = (-x) i := congrArg (fun f : B →₀ ℝ => f i) heq
  rw [Finsupp.neg_apply] at hi
  rw [Finsupp.zero_apply]
  linarith

/-- THE DIHEDRAL RELATION: `R S R = S` on `Φ_{≥-1}` (equivalently `S R S = R⁻¹`). -/
theorem rsr_eq_s [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {b : B →₀ ℝ}
    (hb : b ∈ aPos cs) : Rphi χ (Sphi χ (Rphi χ b)) = Sphi χ b := by
  have hu : Rphi χ (Sphi χ (Rphi χ b)) ∈ aPos cs :=
    (F44.Bridge.rphi_bijOn cs χ).mapsTo (F44.Bridge.srphi_mem_aPos cs χ hb)
  calc
    Rphi χ (Sphi χ (Rphi χ b))
        = Sphi χ (Sphi χ (Rphi χ (Sphi χ (Rphi χ b)))) := (F44.Bridge.sphi_sphi cs χ hu).symm
    _ = Sphi χ b := congrArg (Sphi χ) (F44.Bridge.srphi_srphi cs χ hb)

open Classical in
private lemma levIdx_spec_aux [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ}
    (hex : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i) :
    levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a) := by
  have heq : levIdx χ a = Nat.find hex := by
    unfold levIdx
    convert dite_eq_left hex
  rw [heq]
  exact Nat.find_spec hex

/-- THE LEVEL INDEX IS A LEVEL: an almost positive root `a` lies in `lev χ (levIdx χ a)`, and
`levIdx χ a ≤ h + 1`. -/
theorem levIdx_spec [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a) := by
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  obtain ⟨i, hi, -⟩ := hL.2.1 a ha
  exact levIdx_spec_aux χ ⟨i, hi⟩

/-- THE LEVEL INDEX IS THE LEVEL: `a ∈ lev χ p` with `p ≤ h + 1` gives `levIdx χ a = p`. -/
theorem levIdx_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {a : B →₀ ℝ} {p : ℕ} (hp : p ≤ χ.order + 1) (ha : a ∈ lev χ p) :
    levIdx χ a = p := by
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  have ha_pos : a ∈ aPos cs := hL.1 p hp ha
  obtain ⟨h_le, h_mem⟩ := levIdx_spec cs hirr χ ha_pos
  exact F72.Lev.lev_unique cs hirr χ h_mem ha h_le hp

/-- S REVERSES THE LEVELS: `S` fixes `Π^(0) = -Π_w` and maps `Π^(p)` into `Π^(h+2-p)`
for `1 ≤ p ≤ h + 1` (on the `(h+2)`-gon of levels, `S` is the reflection fixing level `0`). -/
theorem sphi_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    ∀ p, p ≤ χ.order + 1 → ∀ a ∈ lev χ p, Sphi χ a ∈ lev χ ((χ.order + 2 - p) % (χ.order + 2)) := by
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  intro p
  refine Nat.strongRecOn p (fun p ih => ?_)
  rcases p with _ | _ | p
  · intro _ a ha
    rw [Nat.sub_zero, Nat.mod_self]
    have ha0 := ha
    rw [lev_zero] at ha0
    obtain ⟨j, hj, rfl⟩ := ha0
    rw [F44.Vert.sphi_white χ hj]
    exact ha
  · intro _ a ha
    have hmod : (χ.order + 2 - 1) % (χ.order + 2) = χ.order + 1 := by
      rw [show χ.order + 2 - 1 = χ.order + 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    rw [lev_one] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    rw [F44.Vert.sphi_black_pos χ hj, (F44.top_levels cs χ hL).2]
    exact ⟨j, hj, rfl⟩
  · intro hp2 a ha
    rw [← F44.OptApi.l1_image_lev cs χ p] at ha
    obtain ⟨b, hb_lev, rfl⟩ := ha
    have hb_pos : b ∈ aPos cs := hL.1 p (by omega) hb_lev
    have hSb : Sphi χ b ∈ lev χ ((χ.order + 2 - p) % (χ.order + 2)) :=
      ih p (by omega) (by omega) b hb_lev
    have hSRb_pos : Sphi χ (Rphi χ b) ∈ aPos cs := F44.Bridge.srphi_mem_aPos cs χ hb_pos
    let r : ℕ := levIdx χ (Sphi χ (Rphi χ b))
    obtain ⟨hr_le, hr_mem⟩ := levIdx_spec cs hirr χ hSRb_pos
    change r ≤ χ.order + 1 at hr_le
    change Sphi χ (Rphi χ b) ∈ lev χ r at hr_mem
    have hRSR : Rphi χ (Sphi χ (Rphi χ b)) ∈ lev χ ((r + 2) % (χ.order + 2)) := by
      rw [← hL.2.2 r hr_le]
      exact ⟨Sphi χ (Rphi χ b), hr_mem, rfl⟩
    rw [rsr_eq_s cs χ hb_pos] at hRSR
    have hlt1 : (r + 2) % (χ.order + 2) < χ.order + 2 := Nat.mod_lt _ (by omega)
    have hlt2 : (χ.order + 2 - p) % (χ.order + 2) < χ.order + 2 := Nat.mod_lt _ (by omega)
    have heq_mod : (r + 2) % (χ.order + 2) = (χ.order + 2 - p) % (χ.order + 2) :=
      F72.Lev.lev_unique cs hirr χ hRSR hSb (by omega) (by omega)
    have htarget : (χ.order + 2 - (p + 2)) % (χ.order + 2) = χ.order - p := by
      rw [show χ.order + 2 - (p + 2) = χ.order - p by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have hr_eq : r = χ.order - p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp_pos
      · rw [Nat.sub_zero, Nat.mod_self] at heq_mod
        rcases Nat.lt_or_ge r χ.order with hr_lt | hr_ge
        · rw [Nat.mod_eq_of_lt (by omega : r + 2 < χ.order + 2)] at heq_mod
          omega
        · rcases (show r = χ.order ∨ r = χ.order + 1 by omega) with hr0 | hr1
          · omega
          · rw [hr1, show χ.order + 1 + 2 = (χ.order + 2) + 1 by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega : 1 < χ.order + 2)] at heq_mod
            omega
      · rw [Nat.mod_eq_of_lt (by omega : χ.order + 2 - p < χ.order + 2)] at heq_mod
        rcases Nat.lt_or_ge r χ.order with hr_lt | hr_ge
        · rw [Nat.mod_eq_of_lt (by omega : r + 2 < χ.order + 2)] at heq_mod
          omega
        · rcases (show r = χ.order ∨ r = χ.order + 1 by omega) with hr0 | hr1
          · rw [hr0, Nat.mod_self] at heq_mod
            omega
          · rw [hr1, show χ.order + 1 + 2 = (χ.order + 2) + 1 by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega : 1 < χ.order + 2)] at heq_mod
            omega
    rw [htarget, ← hr_eq]
    exact hr_mem

/-- THE EXPLICIT WITNESS: the level index is a decoration. -/
theorem isDecoration_kDec [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : IsDecoration cs χ (kDec χ) := by
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  have htop := F44.top_levels cs χ hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hmem : -simpleRoot i ∈ lev χ 0 := by
      rw [lev_zero]
      exact ⟨i, hi, rfl⟩
    unfold kDec
    rw [levIdx_eq cs hirr χ (by omega) hmem, Nat.cast_zero]
  · intro j hj
    have hmem : simpleRoot j ∈ lev χ 1 := by
      rw [lev_one]
      exact ⟨j, hj, rfl⟩
    unfold kDec
    rw [levIdx_eq cs hirr χ (by omega) hmem, Nat.cast_one]
  · intro a ha
    let p : ℕ := levIdx χ a
    obtain ⟨hp_le, ha_lev⟩ := levIdx_spec cs hirr χ ha
    change p ≤ χ.order + 1 at hp_le
    change a ∈ lev χ p at ha_lev
    have hRa_lev : Rphi χ a ∈ lev χ ((p + 2) % (χ.order + 2)) := by
      rw [← hL.2.2 p hp_le]
      exact ⟨a, ha_lev, rfl⟩
    have hmod_lt : (p + 2) % (χ.order + 2) < χ.order + 2 := Nat.mod_lt _ (by omega)
    have hRa_idx : levIdx χ (Rphi χ a) = (p + 2) % (χ.order + 2) :=
      levIdx_eq cs hirr χ (by omega) hRa_lev
    rcases Nat.lt_or_ge p χ.order with hp_lt | hp_ge
    · have hncond : ¬ ((∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨
          ∃ i, χ.colour i = true ∧ a = -simpleRoot i) := by
        rintro (hw | hb)
        · have hah : a ∈ lev χ χ.order := htop.1.symm ▸ hw
          have heq := F72.Lev.lev_unique cs hirr χ ha_lev hah hp_le (by omega)
          omega
        · have hah : a ∈ lev χ (χ.order + 1) := htop.2.symm ▸ hb
          have heq := F72.Lev.lev_unique cs hirr χ ha_lev hah hp_le (by omega)
          omega
      refine Or.inl ⟨rx_pt_neg cs χ hL ha hncond, ?_⟩
      unfold kDec
      rw [hRa_idx, Nat.mod_eq_of_lt (by omega : p + 2 < χ.order + 2),
        show levIdx χ a = p from rfl]
      push_cast
      ring
    · rcases (show p = χ.order ∨ p = χ.order + 1 by omega) with hp_h | hp_h1
      · have hcond : (∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨
            ∃ i, χ.colour i = true ∧ a = -simpleRoot i := by
          rw [hp_h, htop.1] at ha_lev
          exact Or.inl ha_lev
        refine Or.inr ⟨rx_pt_pos cs χ hL ha hcond, ?_⟩
        unfold kDec
        rw [hRa_idx, show levIdx χ a = p from rfl, hp_h, Nat.mod_self]
        have hz : ((2 * (χ.order + 2) : ℕ) : ZMod (2 * (χ.order + 2))) = 0 :=
          ZMod.natCast_self (2 * (χ.order + 2))
        push_cast at hz ⊢
        linear_combination -hz
      · have hcond : (∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨
            ∃ i, χ.colour i = true ∧ a = -simpleRoot i := by
          rw [hp_h1, htop.2] at ha_lev
          exact Or.inr ha_lev
        refine Or.inr ⟨rx_pt_pos cs χ hL ha hcond, ?_⟩
        have hmod1 : (χ.order + 1 + 2) % (χ.order + 2) = 1 := by
          rw [show χ.order + 1 + 2 = (χ.order + 2) + 1 by omega, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        unfold kDec
        rw [hRa_idx, show levIdx χ a = p from rfl, hp_h1, hmod1]
        have hz : ((2 * (χ.order + 2) : ℕ) : ZMod (2 * (χ.order + 2))) = 0 :=
          ZMod.natCast_self (2 * (χ.order + 2))
        push_cast at hz ⊢
        linear_combination -hz
  · intro a ha
    let p : ℕ := levIdx χ a
    obtain ⟨hp_le, ha_lev⟩ := levIdx_spec cs hirr χ ha
    change p ≤ χ.order + 1 at hp_le
    change a ∈ lev χ p at ha_lev
    have hSa_lev : Sphi χ a ∈ lev χ ((χ.order + 2 - p) % (χ.order + 2)) :=
      sphi_lev cs hirr χ p hp_le a ha_lev
    have hmod_lt : (χ.order + 2 - p) % (χ.order + 2) < χ.order + 2 := Nat.mod_lt _ (by omega)
    have hSa_idx : levIdx χ (Sphi χ a) = (χ.order + 2 - p) % (χ.order + 2) :=
      levIdx_eq cs hirr χ (by omega) hSa_lev
    rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
    · have hcond : ∃ i, χ.colour i = false ∧ a = -simpleRoot i := by
        rw [hp0, lev_zero] at ha_lev
        exact ha_lev
      refine Or.inl ⟨sx_pt_pos cs χ ha hcond, ?_⟩
      unfold kDec
      rw [hSa_idx, show levIdx χ a = p from rfl, hp0, Nat.sub_zero, Nat.mod_self,
        Nat.cast_zero, neg_zero]
    · have hncond : ¬ ∃ i, χ.colour i = false ∧ a = -simpleRoot i := by
        intro hc
        have ha0 : a ∈ lev χ 0 := by
          rw [lev_zero]
          exact hc
        have heq := F72.Lev.lev_unique cs hirr χ ha_lev ha0 hp_le (by omega)
        omega
      refine Or.inr ⟨sx_pt_neg cs χ ha hncond, ?_⟩
      unfold kDec
      rw [hSa_idx, show levIdx χ a = p from rfl,
        Nat.mod_eq_of_lt (by omega : χ.order + 2 - p < χ.order + 2),
        Nat.cast_sub (by omega : p ≤ χ.order + 2)]
      ring

/-- THE NORMAL FORM: every decoration equals the level index on `Φ_{≥-1}`. -/
theorem eq_kDec_of_isDecoration [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) :
    ∀ a ∈ aPos cs, k a = kDec χ a := by
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  have htop := F44.top_levels cs χ hL
  have hclaim : ∀ p, p ≤ χ.order + 1 → ∀ a ∈ lev χ p, k a = (p : ZMod (2 * (χ.order + 2))) := by
    intro p
    refine Nat.strongRecOn p (fun p ih => ?_)
    rcases p with _ | _ | p
    · intro _ a ha
      rw [lev_zero] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      rw [hk.1 i hi, Nat.cast_zero]
    · intro _ a ha
      rw [lev_one] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      rw [hk.2.1 j hj, Nat.cast_one]
    · intro hp2 a ha
      rw [← F44.OptApi.l1_image_lev cs χ p] at ha
      obtain ⟨b, hb_lev, rfl⟩ := ha
      have hb_pos : b ∈ aPos cs := hL.1 p (by omega) hb_lev
      have hkb : k b = (p : ZMod (2 * (χ.order + 2))) := ih p (by omega) (by omega) b hb_lev
      have hncond : ¬ ((∃ i, χ.colour i = false ∧ b = simpleRoot i) ∨
          ∃ i, χ.colour i = true ∧ b = -simpleRoot i) := by
        rintro (hw | hb)
        · have hbh : b ∈ lev χ χ.order := htop.1.symm ▸ hw
          have heq := F72.Lev.lev_unique cs hirr χ hb_lev hbh (by omega) (by omega)
          omega
        · have hbh : b ∈ lev χ (χ.order + 1) := htop.2.symm ▸ hb
          have heq := F72.Lev.lev_unique cs hirr χ hb_lev hbh (by omega) (by omega)
          omega
      have htwist := hk.2.2.1 b hb_pos
      rw [rx_pt_neg cs χ hL hb_pos hncond] at htwist
      rcases htwist with ⟨-, hk_eq⟩ | ⟨hneg, -⟩
      · rw [hk_eq, hkb]
        push_cast
        ring
      · exact False.elim (self_ne_neg_of_ne_zero (xv_ne_zero cs χ hb_pos) hneg)
  intro a ha
  obtain ⟨hp_le, ha_lev⟩ := levIdx_spec cs hirr χ ha
  unfold kDec
  exact hclaim (levIdx χ a) hp_le a ha_lev

end Theorems

theorem decorationExists : DecorationExists := by
  intro B W _ _ M _ _ cs hirr χ
  exact ⟨kDec χ, isDecoration_kDec cs hirr χ⟩

end HXT41
