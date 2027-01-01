/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step73.Bridge
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The adjacency rule of the two half complexes in terms of one group element

HAND PROOF. Two vertices (a, y) and (b, z) are adjacent by the rule (`mixedAdj`) if one group element g sends y to a positive multiple of a
fundamental weight omega_i, and z to a positive multiple of u_L omega_j. Here u_L is the alternating product of the two colour products, which starts
with the colour of i and has the length L = |dk| - 2 (0 if this is negative).
The main theorem `mixedAdj_iff` says: (a, g x_a) and (b, g' x_b) are adjacent if and only if one group element u sends the pair (x_a, c^e x_b) to (g
x_a, g' x_b), where e = 1 if the level of a is at least the level of b plus 2, and e = 0 in the other case. As a consequence the two pairs have the
same inner product (`form_sheet`).
By `absDk_eq`, |dk| = |level(b) + 1 - level(a)|. Put the vectors c^m omega_i on a line of integers, the belt (`beltY`): c moves the parameter by 2,
c_w sends l to 2 - l, and c_b sends l to 4 - l (`beltY_shift`, `beltY_cw`, `beltY_cb`). The point x_a is one half of the belt vector whose parameter
is the level of a (`xv_belt`), and an alternating product moves omega_i to the parameter 2 + L or 1 - L (`altProd_omega`).
`belt_conj` finds one group element y that sends (x_a, c^e x_b) to (omega_i / 2, u_L omega_j / 2). A power of c moves the parameter of x_a to that of
omega_i. The parameter of c^e x_b then differs from it by A or -A, where A is the absolute value of |dk| - 1. The target u_L omega_j / 2 has one of
these two signs. If the sign is the other one, multiply by the colour product that fixes omega_i; it reflects the belt at this parameter. The proof
checks the four cases of the colour of i and the sign.
For `mixedAdj_iff` in one direction compose u with y. In the other direction, two elements that send the same vector to positive multiples of
fundamental weights give the same weight and the same multiple, because the closed chamber meets each orbit in one point
(`closedChamber_omega_unique`). So the witness of the rule can be compared with y, and u is the quotient of the two.

FIDELITY. This is a support file. It states no printed result of the paper. The value of the decoration on the roots, the facts on the level index and
the belt formulas for the points x_a are explicit hypotheses.
-/

namespace HXT43

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

structure XiVtx (B : Type) where
  /-- `false` = the copy `X+`, `true` = the copy `X-`. -/
  half : Bool
  /-- The vertex of `CPF(W)`. -/
  vtx : CPFVtx B

@[instance_reducible]
noncomputable def XiVtx.linearOrder (B : Type) : LinearOrder (XiVtx B) :=
  IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] XiVtx.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def absDk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (v w : CPFVtx B) : ℕ :=
  min (k w.root + 1 - k v.root).val (2 * (χ.order + 2) - (k w.root + 1 - k v.root).val)

def mixedAdj [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v w : CPFVtx B) : Prop :=
  ∃ (g : W) (i j : B) (t s : ℝ), 0 < t ∧ 0 < s ∧
    CoxeterSystem.geometricRepresentation cs g v.pt = t • ω i ∧
    CoxeterSystem.geometricRepresentation cs g w.pt =
      s • CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k v w - 2)) (ω j)

end Xi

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

/-- `|dk|` IN LEVELS (Lemma 1, the index): for a decoration `k`, `|dk| = |level(b) + 1 - level(a)|`. -/
theorem absDk_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    {v w : CPFVtx B} (hv : v.root ∈ aPos cs) (hw : w.root ∈ aPos cs) :
    absDk χ k v w = ((levIdx χ w.root : ℤ) + 1 - (levIdx χ v.root : ℤ)).natAbs := by
  let p : ℕ := levIdx χ v.root
  let q : ℕ := levIdx χ w.root
  let N : ℕ := 2 * (χ.order + 2)
  have hp : p ≤ χ.order + 1 := (hSPEC hv).1
  have hq : q ≤ χ.order + 1 := (hSPEC hw).1
  have hkv : k v.root = (p : ZMod N) := hDEC v.root hv
  have hkw : k w.root = (q : ZMod N) := hDEC w.root hw
  unfold absDk
  change min (k w.root + 1 - k v.root).val (N - (k w.root + 1 - k v.root).val) =
    ((q : ℤ) + 1 - (p : ℤ)).natAbs
  rw [hkv, hkw]
  have hzN : (N : ZMod N) = 0 := ZMod.natCast_self N
  rcases le_or_gt p (q + 1) with hpq | hqp
  · let d : ℕ := q + 1 - p
    have hd_eq : (q : ZMod N) + 1 - (p : ZMod N) = (d : ZMod N) := by
      have hnat : ((d + p : ℕ) : ZMod N) = ((q + 1 : ℕ) : ZMod N) :=
        congrArg Nat.cast (by omega)
      push_cast at hnat
      linear_combination -hnat
    have hd_lt : d < N := by omega
    rw [hd_eq, ZMod.val_cast_of_lt hd_lt]
    omega
  · let d : ℕ := p - (q + 1)
    let m : ℕ := N - d
    have hm_eq : (q : ZMod N) + 1 - (p : ZMod N) = (m : ZMod N) := by
      have hnat : ((m + p : ℕ) : ZMod N) = ((N + (q + 1) : ℕ) : ZMod N) :=
        congrArg Nat.cast (by omega)
      push_cast at hnat
      linear_combination -hnat - hzN
    have hm_lt : m < N := by omega
    rw [hm_eq, ZMod.val_cast_of_lt hm_lt]
    omega

private noncomputable def cox [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : W :=
  χ.prod true * χ.prod false

private def l0 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (κ : B) : ℤ :=
  if χ.colour κ then 1 else 2

private noncomputable def beltY [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (l : ℤ) (κ : B) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs ((cox χ) ^ ((l - l0 χ κ) / 2)) (ω κ)

private lemma cox_inv [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (cox χ)⁻¹ = χ.prod false * χ.prod true := by
  apply inv_eq_of_mul_eq_one_right
  unfold cox
  calc
    (χ.prod true * χ.prod false) * (χ.prod false * χ.prod true)
        = χ.prod true * ((χ.prod false * χ.prod false) * χ.prod true) := by simp only [mul_assoc]
    _ = χ.prod true * (1 * χ.prod true) := by rw [F44.Bridge.prod_mul_self cs χ false]
    _ = 1 := by rw [one_mul, F44.Bridge.prod_mul_self cs χ true]

private lemma semiconj_inv_pow {G : Type*} [Group G] {s g : G} (hsg : s * g = g⁻¹ * s) :
    ∀ m : ℕ, s * g ^ m = (g⁻¹) ^ m * s
  | 0 => by simp
  | m + 1 => by
      calc
        s * g ^ (m + 1) = (s * g) * g ^ m := by rw [pow_succ', mul_assoc]
        _ = (g⁻¹ * s) * g ^ m := by rw [hsg]
        _ = g⁻¹ * (s * g ^ m) := by rw [mul_assoc]
        _ = g⁻¹ * ((g⁻¹) ^ m * s) := by rw [semiconj_inv_pow hsg m]
        _ = (g⁻¹) ^ (m + 1) * s := by rw [← mul_assoc, ← pow_succ']

private lemma semiconj_inv_zpow {G : Type*} [Group G] {s g : G} (hsg : s * g = g⁻¹ * s)
    (n : ℤ) : s * g ^ n = g ^ (-n) * s := by
  have hsg_inv : s * g⁻¹ = (g⁻¹)⁻¹ * s := by
    rw [inv_inv]
    calc
      s * g⁻¹ = (g * g⁻¹) * s * g⁻¹ := by simp
      _ = g * (g⁻¹ * s) * g⁻¹ := by simp only [mul_assoc]
      _ = g * (s * g) * g⁻¹ := by rw [← hsg]
      _ = (g * s) * (g * g⁻¹) := by simp only [mul_assoc]
      _ = g * s := by simp
  cases n with
  | ofNat m =>
      change s * g ^ (m : ℤ) = g ^ (-(m : ℤ)) * s
      rw [zpow_natCast, zpow_neg, zpow_natCast, semiconj_inv_pow hsg m, inv_pow]
  | negSucc m =>
      change s * g ^ (Int.negSucc m) = g ^ (-Int.negSucc m) * s
      have hn1 : g ^ (Int.negSucc m) = (g⁻¹) ^ (m + 1) := by
        rw [zpow_negSucc, inv_pow]
      have hn2 : g ^ (-Int.negSucc m) = g ^ (m + 1) := by
        change g ^ ((m + 1 : ℕ) : ℤ) = g ^ (m + 1)
        exact zpow_natCast g (m + 1)
      rw [hn1, hn2, semiconj_inv_pow hsg_inv (m + 1), inv_inv]

private lemma cw_cox_zpow [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (n : ℤ) :
    χ.prod false * (cox χ) ^ n = (cox χ) ^ (-n) * χ.prod false := by
  apply semiconj_inv_zpow
  rw [cox_inv cs χ]
  unfold cox
  simp only [mul_assoc]

private lemma prod_other_omega [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    {κ : B} {b : Bool} (hb : χ.colour κ ≠ b) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) (ω κ) = ω κ := by
  rw [F44.Bridge.prod_apply cs χ b (ω κ)]
  suffices hsum : ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
      (2 * CoxeterMatrix.geometricForm M (simpleRoot i) (ω κ)) • simpleRoot i = 0 by
    rw [hsum, sub_zero]
  apply Finset.sum_eq_zero
  intro i hi
  have hik : i ≠ κ := by
    intro heq
    exact hb (heq ▸ (Finset.mem_filter.mp hi).2)
  rw [hω κ i, ite_eq_right hik, mul_zero, zero_smul]

private lemma cw_omega_white [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    {κ : B} (hcol : χ.colour κ = false) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω κ) =
      CoxeterSystem.geometricRepresentation cs ((cox χ)⁻¹) (ω κ) := by
  have hcb : CoxeterSystem.geometricRepresentation cs (χ.prod true) (ω κ) = ω κ :=
    prod_other_omega cs χ hω (by rw [hcol]; decide)
  have hmul : (cox χ)⁻¹ * χ.prod true = χ.prod false := by
    rw [cox_inv cs χ, mul_assoc, F44.Bridge.prod_mul_self cs χ true, mul_one]
  calc
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω κ)
        = CoxeterSystem.geometricRepresentation cs ((cox χ)⁻¹ * χ.prod true) (ω κ) := by rw [hmul]
    _ = CoxeterSystem.geometricRepresentation cs ((cox χ)⁻¹) (ω κ) := by
        rw [F16.Glue.geometricRepresentation_mul_apply, hcb]

private lemma beltY_l0 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (κ : B) :
    beltY cs χ ω (l0 χ κ) κ = ω κ := by
  unfold beltY
  rw [sub_self, Int.zero_ediv, zpow_zero, F16.Glue.geometricRepresentation_one_apply]

private lemma beltY_shift [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (m l : ℤ) (κ : B) :
    CoxeterSystem.geometricRepresentation cs ((cox χ) ^ m) (beltY cs χ ω l κ) =
      beltY cs χ ω (l + 2 * m) κ := by
  unfold beltY
  rw [← F16.Glue.geometricRepresentation_mul_apply, ← zpow_add]
  have hexp : m + (l - l0 χ κ) / 2 = (l + 2 * m - l0 χ κ) / 2 := by omega
  rw [hexp]

private lemma beltY_cw [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {l : ℤ} {κ : B}
    (hl : (l - l0 χ κ) % 2 = 0) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (beltY cs χ ω l κ) =
      beltY cs χ ω (2 - l) κ := by
  unfold beltY
  rw [← F16.Glue.geometricRepresentation_mul_apply, cw_cox_zpow cs χ,
    F16.Glue.geometricRepresentation_mul_apply]
  cases hcol : χ.colour κ
  · have hl0 : l0 χ κ = 2 := by unfold l0; simp [hcol]
    rw [cw_omega_white cs χ hω hcol, ← zpow_neg_one,
      ← F16.Glue.geometricRepresentation_mul_apply, ← zpow_add]
    have hexp : -((l - l0 χ κ) / 2) + -1 = (2 - l - l0 χ κ) / 2 := by omega
    rw [hexp]
  · have hl0 : l0 χ κ = 1 := by unfold l0; simp [hcol]
    have hcw : CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω κ) = ω κ :=
      prod_other_omega cs χ hω (by rw [hcol]; decide)
    rw [hcw]
    have hexp : -((l - l0 χ κ) / 2) = (2 - l - l0 χ κ) / 2 := by omega
    rw [hexp]

private lemma beltY_cb [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {l : ℤ} {κ : B}
    (hl : (l - l0 χ κ) % 2 = 0) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true) (beltY cs χ ω l κ) =
      beltY cs χ ω (4 - l) κ := by
  have hcb : χ.prod true = (cox χ) ^ (1 : ℤ) * χ.prod false := by
    rw [zpow_one]
    unfold cox
    rw [mul_assoc, F44.Bridge.prod_mul_self cs χ false, mul_one]
  rw [hcb, F16.Glue.geometricRepresentation_mul_apply, beltY_cw cs χ hω hl,
    beltY_shift cs χ ω 1 (2 - l) κ]
  have h4 : 2 - l + 2 * 1 = 4 - l := by omega
  rw [h4]

private lemma parity_of_hpar [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (L : ℕ) (c' : Bool) (κ : B)
    (hpar : (if L % 2 = 1 then c' else !c') = χ.colour κ) :
    ((if c' then 2 + (L : ℤ) else 1 - (L : ℤ)) - l0 χ κ) % 2 = 0 := by
  unfold l0
  rw [← hpar]
  rcases Nat.mod_two_eq_zero_or_one L with h0 | h1
  · have h0n : ¬ (L % 2 = 1) := by omega
    rw [ite_eq_right h0n]
    cases c' <;> simp <;> omega
  · rw [ite_eq_left h1]
    cases c' <;> simp <;> omega

private lemma altProd_omega [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) :
    ∀ (L : ℕ) (c1 : Bool) (κ : B),
      (if L % 2 = 1 then c1 else !c1) = χ.colour κ →
      CoxeterSystem.geometricRepresentation cs
          (altProd (χ.prod c1) (χ.prod (!c1)) L) (ω κ) =
        beltY cs χ ω (if c1 then 2 + (L : ℤ) else 1 - (L : ℤ)) κ
  | 0, c1, κ, hpar => by
      have h0n : ¬ ((0 : ℕ) % 2 = 1) := by decide
      rw [ite_eq_right h0n] at hpar
      simp only [altProd, F16.Glue.geometricRepresentation_one_apply, Nat.cast_zero,
        add_zero, sub_zero]
      have hl : (if c1 then (2 : ℤ) else 1) = l0 χ κ := by
        unfold l0
        rw [← hpar]
        cases c1 <;> rfl
      rw [hl, beltY_l0]
  | L + 1, c1, κ, hpar => by
      have hpar' : (if L % 2 = 1 then !c1 else !(!c1)) = χ.colour κ := by
        rw [Bool.not_not]
        rcases Nat.mod_two_eq_zero_or_one L with h0 | h1
        · have h1' : (L + 1) % 2 = 1 := by omega
          have h0n : ¬ (L % 2 = 1) := by omega
          rw [ite_eq_left h1'] at hpar
          rw [ite_eq_right h0n]
          exact hpar
        · have h1n : ¬ ((L + 1) % 2 = 1) := by omega
          rw [ite_eq_right h1n] at hpar
          rw [ite_eq_left h1]
          exact hpar
      have halt : altProd (χ.prod c1) (χ.prod (!c1)) (L + 1) =
          χ.prod c1 * altProd (χ.prod (!c1)) (χ.prod (!(!c1))) L := by
        rw [Bool.not_not]
        rfl
      have hl_par := parity_of_hpar χ L (!c1) κ hpar'
      rw [halt, F16.Glue.geometricRepresentation_mul_apply,
        altProd_omega cs χ hω L (!c1) κ hpar']
      cases c1
      · change CoxeterSystem.geometricRepresentation cs (χ.prod false)
            (beltY cs χ ω (2 + (L : ℤ)) κ) = beltY cs χ ω (1 - ((L + 1 : ℕ) : ℤ)) κ
        change (2 + (L : ℤ) - l0 χ κ) % 2 = 0 at hl_par
        rw [beltY_cw cs χ hω hl_par]
        have hexp : 2 - (2 + (L : ℤ)) = 1 - ((L + 1 : ℕ) : ℤ) := by omega
        rw [hexp]
      · change CoxeterSystem.geometricRepresentation cs (χ.prod true)
            (beltY cs χ ω (1 - (L : ℤ)) κ) = beltY cs χ ω (2 + ((L + 1 : ℕ) : ℤ)) κ
        change (1 - (L : ℤ) - l0 χ κ) % 2 = 0 at hl_par
        rw [beltY_cb cs χ hω hl_par]
        have hexp : 4 - (1 - (L : ℤ)) = 2 + ((L + 1 : ℕ) : ℤ) := by omega
        rw [hexp]

private lemma altProd_target [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (d : ℕ) (c1 : Bool) (κ : B)
    (hd_par : (if d % 2 = 1 then c1 else !c1) = χ.colour κ) :
    CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod c1) (χ.prod (!c1)) (d - 2)) (ω κ) =
      beltY cs χ ω
        (if c1 then 1 + (((d : ℤ) - 1).natAbs : ℤ)
         else 2 - (((d : ℤ) - 1).natAbs : ℤ)) κ := by
  rcases d with _ | _ | L
  · have h0n : ¬ ((0 : ℕ) % 2 = 1) := by decide
    rw [ite_eq_right h0n] at hd_par
    simp only [Nat.zero_sub, Nat.cast_zero, altProd, F16.Glue.geometricRepresentation_one_apply]
    have hl : (if c1 then 1 + (((0 : ℤ) - 1).natAbs : ℤ)
        else 2 - (((0 : ℤ) - 1).natAbs : ℤ)) = l0 χ κ := by
      unfold l0
      rw [← hd_par]
      cases c1 <;> decide
    rw [hl, beltY_l0]
  · have h1 : (1 : ℕ) % 2 = 1 := by decide
    rw [ite_eq_left h1] at hd_par
    have hsub : 1 - 2 = 0 := rfl
    rw [hsub]
    simp only [altProd, F16.Glue.geometricRepresentation_one_apply]
    have hl : (if c1 then 1 + ((((1 : ℕ) : ℤ) - 1).natAbs : ℤ)
        else 2 - ((((1 : ℕ) : ℤ) - 1).natAbs : ℤ)) = l0 χ κ := by
      unfold l0
      rw [← hd_par]
      cases c1 <;> decide
    rw [hl, beltY_l0]
  · have hsub : L + 2 - 2 = L := by omega
    have hparL : (if L % 2 = 1 then c1 else !c1) = χ.colour κ := by
      have hm : (L + 2) % 2 = L % 2 := by omega
      rw [← hm]
      exact hd_par
    rw [hsub, altProd_omega cs χ hω L c1 κ hparL]
    cases c1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hexp : 1 - (L : ℤ) = 2 - ((((L + 2 : ℕ) : ℤ) - 1).natAbs : ℤ) := by omega
      rw [hexp]
    · simp only [↓reduceIte]
      have hexp : 2 + (L : ℤ) = 1 + ((((L + 2 : ℕ) : ℤ) - 1).natAbs : ℤ) := by omega
      rw [hexp]

private lemma xv_belt [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hEVEN : ∀ {m : ℕ}, 2 * m ≤ χ.order + 1 → ∀ {a : B →₀ ℝ}, a ∈ lev χ (2 * m) →
      ∃ i, χ.colour i = false ∧
        a = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (-simpleRoot i) ∧
        xv χ a = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ m * χ.prod false) (ω i))
    (hODD : ∀ {m : ℕ}, 2 * m + 1 ≤ χ.order + 1 → ∀ {a : B →₀ ℝ}, a ∈ lev χ (2 * m + 1) →
      ∃ j, χ.colour j = true ∧
        a = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (simpleRoot j) ∧
        xv χ a = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ m) (ω j))
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    ∃ ι : B, χ.colour ι = decide (levIdx χ a % 2 = 1) ∧
      ((levIdx χ a : ℤ) - l0 χ ι) % 2 = 0 ∧
      xv χ a = (1 / 2 : ℝ) • beltY cs χ ω (levIdx χ a : ℤ) ι := by
  let p : ℕ := levIdx χ a
  obtain ⟨hp_le, ha_lev⟩ := hSPEC ha
  change p ≤ χ.order + 1 at hp_le
  change a ∈ lev χ p at ha_lev
  let m : ℕ := p / 2
  rcases Nat.mod_two_eq_zero_or_one p with hp0 | hp1
  · have hpm : p = 2 * m := by omega
    rw [hpm] at hp_le ha_lev
    obtain ⟨i, hi, -, hxv⟩ := hEVEN hp_le ha_lev
    have hl0_i : l0 χ i = 2 := by unfold l0; rw [hi]; rfl
    refine ⟨i, ?_, ?_, ?_⟩
    · rw [hi, hp0]
      decide
    · change ((p : ℤ) - l0 χ i) % 2 = 0
      rw [hl0_i]
      omega
    · rw [hxv]
      congr 1
      change CoxeterSystem.geometricRepresentation cs ((cox χ) ^ m * χ.prod false) (ω i) =
        beltY cs χ ω (p : ℤ) i
      have hl2 : ((2 : ℤ) - l0 χ i) % 2 = 0 := by
        rw [hl0_i]
        decide
      have hw_i : ω i = beltY cs χ ω 2 i := by
        rw [← hl0_i, beltY_l0]
      rw [F16.Glue.geometricRepresentation_mul_apply, hw_i, beltY_cw cs χ hω hl2,
        ← zpow_natCast (cox χ) m, beltY_shift cs χ ω (m : ℤ) (2 - 2) i]
      have hp_eq : (2 : ℤ) - 2 + 2 * (m : ℤ) = (p : ℤ) := by omega
      rw [hp_eq]
  · have hpm : p = 2 * m + 1 := by omega
    rw [hpm] at hp_le ha_lev
    obtain ⟨j, hj, -, hxv⟩ := hODD hp_le ha_lev
    have hl0_j : l0 χ j = 1 := by unfold l0; rw [hj]; rfl
    refine ⟨j, ?_, ?_, ?_⟩
    · rw [hj, hp1]
      decide
    · change ((p : ℤ) - l0 χ j) % 2 = 0
      rw [hl0_j]
      omega
    · rw [hxv]
      congr 1
      change CoxeterSystem.geometricRepresentation cs ((cox χ) ^ m) (ω j) =
        beltY cs χ ω (p : ℤ) j
      have hw_j : ω j = beltY cs χ ω 1 j := by
        rw [← hl0_j, beltY_l0]
      rw [hw_j, ← zpow_natCast (cox χ) m, beltY_shift cs χ ω (m : ℤ) 1 j]
      have hp_eq : (1 : ℤ) + 2 * (m : ℤ) = (p : ℤ) := by omega
      rw [hp_eq]

/-- THE BELT CONJUGATOR (Lemma 1, the computation): the rule's target pair `(½ ω_i, ½ u_L ω_j)` is the image of
`(x_a, c^e x_b)` under ONE `y ∈ W` (`e = 1` iff `level(b) + 2 ≤ level(a)`; `L = |dk| - 2` in `ℕ`). -/
theorem belt_conj [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hEVEN : ∀ {m : ℕ}, 2 * m ≤ χ.order + 1 → ∀ {a : B →₀ ℝ}, a ∈ lev χ (2 * m) →
      ∃ i, χ.colour i = false ∧
        a = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (-simpleRoot i) ∧
        xv χ a = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ m * χ.prod false) (ω i))
    (hODD : ∀ {m : ℕ}, 2 * m + 1 ≤ χ.order + 1 → ∀ {a : B →₀ ℝ}, a ∈ lev χ (2 * m + 1) →
      ∃ j, χ.colour j = true ∧
        a = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (simpleRoot j) ∧
        xv χ a = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ m) (ω j))
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    ∃ (y : W) (i j : B),
      CoxeterSystem.geometricRepresentation cs y (xv χ a) = (1 / 2 : ℝ) • ω i ∧
      CoxeterSystem.geometricRepresentation cs y
          (CoxeterSystem.geometricRepresentation cs
            ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
        (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k ⟨a, xv χ a⟩ ⟨b, xv χ b⟩ - 2))
          (ω j) := by
  let p : ℕ := levIdx χ a
  let q : ℕ := levIdx χ b
  let e : ℕ := if q + 2 ≤ p then 1 else 0
  let d : ℕ := ((q : ℤ) + 1 - (p : ℤ)).natAbs
  obtain ⟨ι, hcol_ι, hpar_ι, hx_a⟩ := xv_belt cs χ hω hSPEC hEVEN hODD ha
  obtain ⟨κ, hcol_κ, hpar_κ, hx_b⟩ := xv_belt cs χ hω hSPEC hEVEN hODD hb
  have habs : absDk χ k ⟨a, xv χ a⟩ ⟨b, xv χ b⟩ = d :=
    absDk_eq cs χ k hDEC hSPEC ha hb
  have hd_par : (if d % 2 = 1 then χ.colour ι else !χ.colour ι) = χ.colour κ := by
    rw [hcol_ι, hcol_κ]
    change (if d % 2 = 1 then decide (p % 2 = 1) else !decide (p % 2 = 1)) = decide (q % 2 = 1)
    rcases Nat.mod_two_eq_zero_or_one p with hp0 | hp1 <;>
      rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
    · have hd1 : d % 2 = 1 := by omega
      rw [ite_eq_left hd1, hp0, hq0]
    · have hd0 : ¬ (d % 2 = 1) := by omega
      rw [ite_eq_right hd0, hp0, hq1]
      decide
    · have hd0 : ¬ (d % 2 = 1) := by omega
      rw [ite_eq_right hd0, hp1, hq0]
      decide
    · have hd1 : d % 2 = 1 := by omega
      rw [ite_eq_left hd1, hp1, hq1]
  have htgt := altProd_target cs χ hω d (χ.colour ι) κ hd_par
  let A : ℤ := (((d : ℤ) - 1).natAbs : ℤ)
  let n : ℤ := (l0 χ ι - (p : ℤ)) / 2
  let δ : ℤ := (q : ℤ) + 2 * (e : ℤ) - (p : ℤ)
  have hn2 : (p : ℤ) + 2 * n = l0 χ ι := by
    change (levIdx χ a : ℤ) + 2 * ((l0 χ ι - (levIdx χ a : ℤ)) / 2) = l0 χ ι
    omega
  have hshift_a : CoxeterSystem.geometricRepresentation cs ((cox χ) ^ n) (xv χ a) =
      (1 / 2 : ℝ) • ω ι := by
    rw [hx_a, map_smul, beltY_shift, hn2, beltY_l0]
  have hshift_b : CoxeterSystem.geometricRepresentation cs ((cox χ) ^ n)
      (CoxeterSystem.geometricRepresentation cs ((cox χ) ^ e) (xv χ b)) =
        (1 / 2 : ℝ) • beltY cs χ ω (l0 χ ι + δ) κ := by
    rw [hx_b, map_smul, ← zpow_natCast (cox χ) e, beltY_shift, map_smul, beltY_shift]
    have hexp : (q : ℤ) + 2 * (e : ℤ) + 2 * n = l0 χ ι + δ := by omega
    rw [hexp]
  have hδ_par : (l0 χ ι + δ - l0 χ κ) % 2 = 0 := by
    change (l0 χ ι + ((levIdx χ b : ℤ) + 2 * (e : ℤ) - (levIdx χ a : ℤ)) - l0 χ κ) % 2 = 0
    omega
  have hδ_abs : δ = A ∨ δ = -A := by
    by_cases hqp : q + 2 ≤ p
    · have he1 : e = 1 := ite_eq_left hqp
      right
      change (q : ℤ) + 2 * (e : ℤ) - (p : ℤ) = -((((d : ℤ) - 1).natAbs : ℤ))
      omega
    · have he0 : e = 0 := ite_eq_right hqp
      rcases eq_or_lt_of_le (show p ≤ q + 1 by omega) with hpq1 | hpq
      · right
        change (q : ℤ) + 2 * (e : ℤ) - (p : ℤ) = -((((d : ℤ) - 1).natAbs : ℤ))
        omega
      · left
        change (q : ℤ) + 2 * (e : ℤ) - (p : ℤ) = (((d : ℤ) - 1).natAbs : ℤ)
        omega
  change ∃ (y : W) (i j : B),
    CoxeterSystem.geometricRepresentation cs y (xv χ a) = (1 / 2 : ℝ) • ω i ∧
    CoxeterSystem.geometricRepresentation cs y
        (CoxeterSystem.geometricRepresentation cs ((cox χ) ^ e) (xv χ b)) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i))
          (absDk χ k ⟨a, xv χ a⟩ ⟨b, xv χ b⟩ - 2)) (ω j)
  cases hci : χ.colour ι
  · have hl0_ι : l0 χ ι = 2 := by unfold l0; rw [hci]; rfl
    rcases hδ_abs with hA | hmA
    · refine ⟨χ.prod true * (cox χ) ^ n, ι, κ, ?_, ?_⟩
      · rw [F16.Glue.geometricRepresentation_mul_apply, hshift_a, map_smul,
          prod_other_omega cs χ hω (by rw [hci]; decide)]
      · rw [habs, htgt, hci, F16.Glue.geometricRepresentation_mul_apply, hshift_b, map_smul,
          beltY_cb cs χ hω hδ_par]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hexp : 4 - (l0 χ ι + δ) = 2 - A := by omega
        rw [hexp]
    · refine ⟨(cox χ) ^ n, ι, κ, hshift_a, ?_⟩
      rw [habs, htgt, hci, hshift_b]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hexp : l0 χ ι + δ = 2 - A := by omega
      rw [hexp]
  · have hl0_ι : l0 χ ι = 1 := by unfold l0; rw [hci]; rfl
    rcases hδ_abs with hA | hmA
    · refine ⟨(cox χ) ^ n, ι, κ, hshift_a, ?_⟩
      rw [habs, htgt, hci, hshift_b]
      simp only [↓reduceIte]
      have hexp : l0 χ ι + δ = 1 + A := by omega
      rw [hexp]
    · refine ⟨χ.prod false * (cox χ) ^ n, ι, κ, ?_, ?_⟩
      · rw [F16.Glue.geometricRepresentation_mul_apply, hshift_a, map_smul,
          prod_other_omega cs χ hω (by rw [hci]; decide)]
      · rw [habs, htgt, hci, F16.Glue.geometricRepresentation_mul_apply, hshift_b, map_smul,
          beltY_cw cs χ hω hδ_par]
        simp only [↓reduceIte]
        have hexp : 2 - (l0 χ ι + δ) = 1 + A := by omega
        rw [hexp]

private lemma smul_omega_mem_closedChamber [DecidableEq B] {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) {c : ℝ} (hc : 0 ≤ c) (m : B) :
    ∀ r : B, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot r) (c • ω m) := by
  intro r
  rw [map_smul, smul_eq_mul, hω m r]
  by_cases hrm : r = m
  · rw [ite_eq_left hrm, mul_one]
    exact hc
  · rw [ite_eq_right hrm, mul_zero]

private lemma closedChamber_omega_unique [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {w : W} {i ι : B} {c1 c2 : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hw : CoxeterSystem.geometricRepresentation cs w (c1 • ω ι) = c2 • ω i) :
    i = ι ∧ c1 = c2 := by
  have hx := smul_omega_mem_closedChamber hω (le_of_lt hc1) ι
  have hwx : ∀ r : B, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot r)
      (CoxeterSystem.geometricRepresentation cs w (c1 • ω ι)) := by
    rw [hw]
    exact smul_omega_mem_closedChamber hω (le_of_lt hc2) i
  have heq : c1 • ω ι = c2 • ω i :=
    (F73.Bridge.eq_of_mem_closedChamber cs hx hwx).symm.trans hw
  have hpair := congrArg (CoxeterMatrix.geometricForm M (simpleRoot i)) heq
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hω ι i, hω i i, ite_eq_left rfl, mul_one]
    at hpair
  by_cases hi : i = ι
  · refine ⟨hi, ?_⟩
    rw [ite_eq_left hi, mul_one] at hpair
    exact hpair
  · rw [ite_eq_right hi, mul_zero] at hpair
    linarith

/-- LEMMA 1 (THE RULE IN BELT FORM, both directions): `(a, σ(g) x_a) ~ (b, σ(g') x_b)` iff ONE `u ∈ W` maps
`(x_a, c^e x_b)` to `(σ(g) x_a, σ(g') x_b)`, `e = 1` iff `level(b) + 2 ≤ level(a)`. -/
theorem mixedAdj_iff [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hEVEN : ∀ {m : ℕ}, 2 * m ≤ χ.order + 1 → ∀ {a : B →₀ ℝ}, a ∈ lev χ (2 * m) →
      ∃ i, χ.colour i = false ∧
        a = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (-simpleRoot i) ∧
        xv χ a = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ m * χ.prod false) (ω i))
    (hODD : ∀ {m : ℕ}, 2 * m + 1 ≤ χ.order + 1 → ∀ {a : B →₀ ℝ}, a ∈ lev χ (2 * m + 1) →
      ∃ j, χ.colour j = true ∧
        a = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (simpleRoot j) ∧
        xv χ a = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ m) (ω j))
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (g g' : W) :
    mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
        ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
      ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
          CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
        CoxeterSystem.geometricRepresentation cs u
            (CoxeterSystem.geometricRepresentation cs
              ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
          CoxeterSystem.geometricRepresentation cs g' (xv χ b) := by
  let e : ℕ := if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0
  let L : ℕ := absDk χ k ⟨a, xv χ a⟩ ⟨b, xv χ b⟩ - 2
  obtain ⟨y, ι, κ, hy_a, hy_b⟩ := belt_conj cs χ hω k hDEC hSPEC hEVEN hODD ha hb
  change CoxeterSystem.geometricRepresentation cs y
      (CoxeterSystem.geometricRepresentation cs ((cox χ) ^ e) (xv χ b)) =
    (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      (altProd (χ.prod (χ.colour ι)) (χ.prod (!χ.colour ι)) L) (ω κ) at hy_b
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  constructor
  · rintro ⟨g0, i, j, t, s, ht, hs, hg_a, hg_b⟩
    dsimp only at hg_a hg_b
    change CoxeterSystem.geometricRepresentation cs g0
        (CoxeterSystem.geometricRepresentation cs g' (xv χ b)) =
      s • CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) L) (ω j) at hg_b
    have h1 : CoxeterSystem.geometricRepresentation cs (g0 * g * y⁻¹) ((1 / 2 : ℝ) • ω ι) =
        t • ω i := by
      rw [← hy_a, F16.Glue.geometricRepresentation_mul_apply,
        F16.Glue.geometricRepresentation_mul_apply,
        F16.Glue.geometricRepresentation_inv_apply_apply, hg_a]
    obtain ⟨rfl, ht_eq⟩ := closedChamber_omega_unique cs hω hhalf ht h1
    let uL : W := altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) L
    have hy_b' : CoxeterSystem.geometricRepresentation cs (uL⁻¹ * y)
        (CoxeterSystem.geometricRepresentation cs ((cox χ) ^ e) (xv χ b)) =
          (1 / 2 : ℝ) • ω κ := by
      rw [F16.Glue.geometricRepresentation_mul_apply, hy_b, map_smul,
        F16.Glue.geometricRepresentation_inv_apply_apply]
    have hg_b' : CoxeterSystem.geometricRepresentation cs (uL⁻¹ * g0)
        (CoxeterSystem.geometricRepresentation cs g' (xv χ b)) = s • ω j := by
      rw [F16.Glue.geometricRepresentation_mul_apply, hg_b, map_smul,
        F16.Glue.geometricRepresentation_inv_apply_apply]
    have h2 : CoxeterSystem.geometricRepresentation cs
        ((uL⁻¹ * g0) * g' * ((cox χ) ^ e)⁻¹ * (uL⁻¹ * y)⁻¹) ((1 / 2 : ℝ) • ω κ) = s • ω j := by
      rw [← hy_b', F16.Glue.geometricRepresentation_mul_apply,
        F16.Glue.geometricRepresentation_mul_apply,
        F16.Glue.geometricRepresentation_mul_apply,
        F16.Glue.geometricRepresentation_inv_apply_apply,
        F16.Glue.geometricRepresentation_inv_apply_apply, hg_b']
    obtain ⟨rfl, hs_eq⟩ := closedChamber_omega_unique cs hω hhalf hs h2
    refine ⟨g0⁻¹ * y, ?_, ?_⟩
    · rw [F16.Glue.geometricRepresentation_mul_apply, hy_a, ht_eq, ← hg_a,
        F16.Glue.geometricRepresentation_inv_apply_apply]
    · change CoxeterSystem.geometricRepresentation cs (g0⁻¹ * y)
          (CoxeterSystem.geometricRepresentation cs ((cox χ) ^ e) (xv χ b)) =
        CoxeterSystem.geometricRepresentation cs g' (xv χ b)
      rw [F16.Glue.geometricRepresentation_mul_apply, hy_b, hs_eq, ← hg_b,
        F16.Glue.geometricRepresentation_inv_apply_apply]
  · rintro ⟨u, hu_a, hu_b⟩
    change CoxeterSystem.geometricRepresentation cs u
        (CoxeterSystem.geometricRepresentation cs ((cox χ) ^ e) (xv χ b)) =
      CoxeterSystem.geometricRepresentation cs g' (xv χ b) at hu_b
    refine ⟨y * u⁻¹, ι, κ, 1 / 2, 1 / 2, hhalf, hhalf, ?_, ?_⟩
    · dsimp only
      rw [← hu_a, F16.Glue.geometricRepresentation_mul_apply,
        F16.Glue.geometricRepresentation_inv_apply_apply, hy_a]
    · dsimp only
      rw [← hu_b, F16.Glue.geometricRepresentation_mul_apply,
        F16.Glue.geometricRepresentation_inv_apply_apply]
      exact hy_b

theorem form_sheet [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hEVEN : ∀ {m : ℕ}, 2 * m ≤ χ.order + 1 → ∀ {a : B →₀ ℝ}, a ∈ lev χ (2 * m) →
      ∃ i, χ.colour i = false ∧
        a = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (-simpleRoot i) ∧
        xv χ a = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ m * χ.prod false) (ω i))
    (hODD : ∀ {m : ℕ}, 2 * m + 1 ≤ χ.order + 1 → ∀ {a : B →₀ ℝ}, a ∈ lev χ (2 * m + 1) →
      ∃ j, χ.colour j = true ∧
        a = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (simpleRoot j) ∧
        xv χ a = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ m) (ω j))
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (g g' : W)
    (hadj : mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
      ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs g (xv χ a))
        (CoxeterSystem.geometricRepresentation cs g' (xv χ b)) =
      CoxeterMatrix.geometricForm M (xv χ a)
        (CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) := by
  obtain ⟨u, hu_a, hu_b⟩ :=
    (mixedAdj_iff cs χ hω k hDEC hSPEC hEVEN hODD ha hb g g').mp hadj
  rw [← hu_a, ← hu_b]
  exact F16.Glue.geometricForm_geometricRepresentation cs u (xv χ a) _

end Theorems

end HXT43
