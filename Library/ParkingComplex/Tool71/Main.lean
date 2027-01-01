/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step44.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The longest element and the alternating words

HAND PROOF. Let `w₀` be the longest element, `ι` the involution of the simple generators with `w₀
α_i = -α_(ι i)`, `t_e` the product of the generators of the colour `e`, `h` the order of `t_e
t_(!e)`, and `u^e_L` the alternating word of length `L` that starts with `t_e`. Write `e^ = e` if
`h` is even and `e^ = !e` if `h` is odd.

(1) `longest_omega`: `w₀ ω_i = -ω_(ι i)`. Pair both sides with each simple root and use that the
form is invariant; a vector orthogonal to all simple roots is `0`.

(2) `longest_conj_prod`: `w₀ t_e w₀ = t_(e^)`. The generators of one colour commute, so `t_e v = v -
∑ 2 Q(α_i, v) α_i` over the `i` of the colour `e`. Conjugation by `w₀` replaces `i` by `ι i`, and
`ι` keeps the colours for even `h` and exchanges them for odd `h`. As the representation is
faithful, the equality holds in the group. Induction on `L` gives `w₀ u^e_L w₀ = u^(e^)_L`
(`longest_conj_altProd`).

(3) `altProd_mul_longest`: `u^e_L w₀ = t_(!e) u^e_(h - L - 1)` for `L + 1 ≤ h`. Both alternating
words of length `h` are `w₀`. Write `w₀` as the inverse of `u^e_L` followed by an alternating word
of length `h - L`, and cancel; the first letter of this word is written separately. The parity of
`L` decides which of the two words is used. `longest_mul_altProd` follows from (2) and (3).

(4) `prod_omega`: `t_e` fixes `ω_j` if `j` does not have the colour `e`, by the formula for `t_e`.
`altProd_succ_omega`: if the last letter of `u^e_(L+1)` does not have the colour of `j`, then
`u^e_(L+1) ω_j = u^e_L ω_j`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT71

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private lemma altProd_one {G : Type*} [Monoid G] (x y : G) : altProd x y 1 = x := by
  simp [altProd]

private lemma altProd_add {G : Type*} [Monoid G] (x y : G) :
    ∀ (m n : ℕ), altProd x y (m + n) =
      altProd x y m * (if m % 2 = 0 then altProd x y n else altProd y x n)
  | 0, n => by simp [altProd]
  | m + 1, n => by
    rw [Nat.succ_add, altProd, altProd, altProd_add y x m n, mul_assoc]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · have h1 : (m + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_left hm0, ite_eq_right h1]
    · have h1 : (m + 1) % 2 = 0 := by omega
      rw [ite_eq_right (by omega), ite_eq_left h1]

private lemma inv_eq_self_of_mul_self {G : Type*} [Group G] {x : G} (hx : x * x = 1) : x⁻¹ = x := by
  calc
    x⁻¹ = x⁻¹ * (x * x) := by rw [hx, mul_one]
    _ = x := by group

private lemma altProd_inv {G : Type*} [Group G] {x y : G} (hx : x * x = 1) (hy : y * y = 1) :
    ∀ L : ℕ, (altProd x y L)⁻¹ = if L % 2 = 0 then altProd y x L else altProd x y L
  | 0 => by simp [altProd]
  | L + 1 => by
    conv_lhs => rw [altProd]
    rw [mul_inv_rev, altProd_inv hy hx L, inv_eq_self_of_mul_self hx]
    rcases Nat.mod_two_eq_zero_or_one L with h0 | h1
    · have h1' : (L + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_left h0, ite_eq_right h1', altProd_add x y L 1, ite_eq_left h0, altProd_one]
    · have h0' : (L + 1) % 2 = 0 := by omega
      rw [ite_eq_right (by omega), ite_eq_left h0', altProd_add y x L 1, ite_eq_right (by omega), altProd_one]

private lemma eq_zero_of_form_simpleRoot_eq_zero [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) {z : B →₀ ℝ}
    (hz : ∀ m : B, CoxeterMatrix.geometricForm M (simpleRoot m) z = 0) : z = 0 := by
  have hz_sum : z = ∑ m : B, z m • simpleRoot m := by
    ext k
    simp [simpleRoot]
  let φ : (B →₀ ℝ) →ₗ[ℝ] ℝ := CoxeterMatrix.geometricForm M z
  have hφ : ∀ m : B, φ (simpleRoot m) = 0 := by
    intro m
    change CoxeterMatrix.geometricForm M z (simpleRoot m) = 0
    rw [F16.Glue.geometricForm_comm]
    exact hz m
  have hzz : CoxeterMatrix.geometricForm M z z = 0 := by
    change φ z = 0
    conv_lhs => rw [hz_sum]
    rw [map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [map_smul, smul_eq_mul, hφ m, mul_zero]
  by_contra hne
  have hpos := F16.Glue.geometricForm_pos cs z hne
  linarith

theorem longest_mul_longest [Finite W] (cs : CoxeterSystem M W) :
    longest cs Set.univ * longest cs Set.univ = 1 := by
  exact F9.Glue.longest_mul_self cs

private lemma longest_apply_self [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ)
      (CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, longest_mul_longest,
    F16.Glue.geometricRepresentation_one_apply]

/-- `σ(w₀) ω_i = -ω_{ι i}` (`ι = opp cs Set.univ`). -/
theorem longest_omega [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (ω i) = -ω (opp cs Set.univ i) := by
  have hinv : Function.Involutive (opp cs Set.univ) := (F9.opp_univ_involutive cs).1
  apply eq_neg_of_add_eq_zero_left
  refine eq_zero_of_form_simpleRoot_eq_zero cs fun m => ?_
  rw [map_add, ← F16.Glue.geometricForm_geometricRepresentation cs (longest cs Set.univ)
    (simpleRoot m) (CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (ω i)),
    longest_apply_self cs (ω i)]
  have hsr : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot m) =
      -simpleRoot (opp cs Set.univ m) := F9.longest_simpleRoot cs m
  rw [hsr, map_neg, LinearMap.neg_apply, hω i (opp cs Set.univ m), hω (opp cs Set.univ i) m]
  have hiff : opp cs Set.univ m = i ↔ m = opp cs Set.univ i :=
    ⟨fun h => by rw [← h, hinv m], fun h => by rw [h, hinv i]⟩
  by_cases hm : m = opp cs Set.univ i
  · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
    ring
  · rw [ite_eq_right (fun h => hm (hiff.mp h)), ite_eq_right hm]
    ring

/-- (LEMMA CC): `w₀ t_e w₀ = t_{e^}`, `e^ = e` iff `h` is even. -/
theorem longest_conj_prod [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (e : Bool) :
    longest cs Set.univ * χ.prod e * longest cs Set.univ = χ.prod (if χ.order % 2 = 0 then e else !e) := by
  apply F16.Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro v
  set w0 := longest cs Set.univ
  set ι := opp cs Set.univ
  set e' := if χ.order % 2 = 0 then e else !e
  have hinv : Function.Involutive ι := (F9.opp_univ_involutive cs).1
  have hform : ∀ i : B,
      CoxeterMatrix.geometricForm M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs w0 v) =
        -CoxeterMatrix.geometricForm M (simpleRoot (ι i)) v := by
    intro i
    rw [← F16.Glue.geometricForm_geometricRepresentation cs w0 (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w0 v), longest_apply_self cs v]
    have hsr : CoxeterSystem.geometricRepresentation cs w0 (simpleRoot i) = -simpleRoot (ι i) :=
      F9.longest_simpleRoot cs i
    rw [hsr, map_neg, LinearMap.neg_apply]
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    F44.Bridge.prod_apply cs χ e (CoxeterSystem.geometricRepresentation cs w0 v),
    map_sub, longest_apply_self cs v, map_sum, F44.Bridge.prod_apply cs χ e' v]
  congr 1
  have hterm : ∀ i : B,
      CoxeterSystem.geometricRepresentation cs w0
          ((2 * CoxeterMatrix.geometricForm M (simpleRoot i)
              (CoxeterSystem.geometricRepresentation cs w0 v)) • simpleRoot i) =
        (2 * CoxeterMatrix.geometricForm M (simpleRoot (ι i)) v) • simpleRoot (ι i) := by
    intro i
    have hsr : CoxeterSystem.geometricRepresentation cs w0 (simpleRoot i) = -simpleRoot (ι i) :=
      F9.longest_simpleRoot cs i
    rw [map_smul, hform i, hsr]
    have hneg : 2 * -CoxeterMatrix.geometricForm M (simpleRoot (ι i)) v =
        -(2 * CoxeterMatrix.geometricForm M (simpleRoot (ι i)) v) := by ring
    rw [hneg, neg_smul, smul_neg, neg_neg]
  have hsum1 :
      (∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
          CoxeterSystem.geometricRepresentation cs w0
            ((2 * CoxeterMatrix.geometricForm M (simpleRoot i)
                (CoxeterSystem.geometricRepresentation cs w0 v)) • simpleRoot i)) =
        ∑ i : B, if χ.colour i = e then
          (2 * CoxeterMatrix.geometricForm M (simpleRoot (ι i)) v) • simpleRoot (ι i) else 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_filter]
  rw [hsum1, Finset.sum_filter]
  let perm : B ≃ B := { toFun := ι, invFun := ι, left_inv := hinv, right_inv := hinv }
  rw [← Equiv.sum_comp perm (fun i => if χ.colour i = e then
    (2 * CoxeterMatrix.geometricForm M (simpleRoot (ι i)) v) • simpleRoot (ι i) else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (if χ.colour (ι j) = e then
      (2 * CoxeterMatrix.geometricForm M (simpleRoot (ι (ι j))) v) • simpleRoot (ι (ι j)) else 0) =
    if χ.colour j = e' then
      (2 * CoxeterMatrix.geometricForm M (simpleRoot j) v) • simpleRoot j else 0
  rw [hinv j, F44.OptApi.l1_colour_opp cs hirr χ j]
  have hcol : ((if χ.order % 2 = 0 then χ.colour j else !χ.colour j) = e) ↔ (χ.colour j = e') := by
    dsimp only [e']
    by_cases hp : χ.order % 2 = 0 <;> cases χ.colour j <;> cases e <;> simp [hp]
  by_cases hj : χ.colour j = e'
  · rw [ite_eq_left (hcol.mpr hj), ite_eq_left hj]
  · rw [ite_eq_right (fun h => hj (hcol.mp h)), ite_eq_right hj]

/-- third identity: `w₀ u^(e)_L w₀ = u^(e^)_L` for every `L`. -/
theorem longest_conj_altProd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (e : Bool) (L : ℕ) :
    longest cs Set.univ * altProd (χ.prod e) (χ.prod (!e)) L * longest cs Set.univ =
      altProd (χ.prod (if χ.order % 2 = 0 then e else !e)) (χ.prod (!(if χ.order % 2 = 0 then e else !e))) L := by
  induction L generalizing e with
  | zero =>
    simp only [altProd, mul_one]
    exact longest_mul_longest cs
  | succ L ih =>
    set w0 := longest cs Set.univ
    have hsplit : w0 * (χ.prod e * altProd (χ.prod (!e)) (χ.prod e) L) * w0 =
        (w0 * χ.prod e * w0) * (w0 * altProd (χ.prod (!e)) (χ.prod e) L * w0) := by
      calc
        w0 * (χ.prod e * altProd (χ.prod (!e)) (χ.prod e) L) * w0
          = w0 * χ.prod e * (w0 * w0) * altProd (χ.prod (!e)) (χ.prod e) L * w0 := by
              rw [longest_mul_longest cs, mul_one]
              group
        _ = (w0 * χ.prod e * w0) * (w0 * altProd (χ.prod (!e)) (χ.prod e) L * w0) := by group
    have hnot : (if χ.order % 2 = 0 then !e else !(!e)) = !(if χ.order % 2 = 0 then e else !e) := by
      by_cases hp : χ.order % 2 = 0 <;> cases e <;> simp [hp]
    have ih' := ih (!e)
    rw [Bool.not_not] at ih' hnot
    simp only [altProd]
    rw [hsplit, longest_conj_prod cs hirr χ e, ih', hnot, Bool.not_not]

/-- first identity (THE w₀ CANCELLATION, from FACT W0): `u^(e)_L w₀ = t_{!e} u^(e)_{h-L-1}`
for `L + 1 ≤ h`. -/
theorem altProd_mul_longest [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (e : Bool) {L : ℕ} (hL : L + 1 ≤ χ.order) :
    altProd (χ.prod e) (χ.prod (!e)) L * longest cs Set.univ =
      χ.prod (!e) * altProd (χ.prod e) (χ.prod (!e)) (χ.order - L - 1) := by
  have haw : χ.AWWord :=
    (F16.Glue.awWord_iff_F9 χ).mpr
      (F9.lemmaAW_word cs ((F16.Glue.isIrreducible_iff_F9 M).mp hirr) (F16.Glue.toF9 χ))
  set x := χ.prod e
  set y := χ.prod (!e)
  have hx_h : altProd x y χ.order = longest cs Set.univ := by
    cases e
    · exact haw.2
    · exact haw.1
  have hy_h : altProd y x χ.order = longest cs Set.univ := by
    cases e
    · exact haw.1
    · exact haw.2
  have hx : x * x = 1 := F44.Bridge.prod_mul_self cs χ e
  have hy : y * y = 1 := F44.Bridge.prod_mul_self cs χ (!e)
  obtain ⟨k, hk⟩ : ∃ k, χ.order = L + (k + 1) := ⟨χ.order - L - 1, by omega⟩
  have hk_eq : χ.order - L - 1 = k := by omega
  rw [hk_eq]
  have hx_h' : altProd x y (L + (k + 1)) = longest cs Set.univ := hk ▸ hx_h
  have hy_h' : altProd y x (L + (k + 1)) = longest cs Set.univ := hk ▸ hy_h
  rcases Nat.mod_two_eq_zero_or_one L with h0 | h1
  · have hw0 : longest cs Set.univ = altProd y x L * altProd y x (k + 1) := by
      rw [← hy_h', altProd_add y x L (k + 1), ite_eq_left h0]
    have hinv := altProd_inv hy hx L
    rw [ite_eq_left h0] at hinv
    have hcancel : altProd x y L * altProd y x L = 1 := by
      calc
        altProd x y L * altProd y x L = (altProd y x L)⁻¹ * altProd y x L :=
          congrArg (· * altProd y x L) hinv.symm
        _ = 1 := inv_mul_cancel _
    calc
      altProd x y L * longest cs Set.univ
        = (altProd x y L * altProd y x L) * altProd y x (k + 1) := by rw [hw0, ← mul_assoc]
      _ = altProd y x (k + 1) := by rw [hcancel, one_mul]
      _ = y * altProd x y k := rfl
  · have hw0 : longest cs Set.univ = altProd x y L * altProd y x (k + 1) := by
      rw [← hx_h', altProd_add x y L (k + 1), ite_eq_right (by omega)]
    have hinv := altProd_inv hx hy L
    rw [ite_eq_right (by omega)] at hinv
    have hcancel : altProd x y L * altProd x y L = 1 := by
      calc
        altProd x y L * altProd x y L = (altProd x y L)⁻¹ * altProd x y L :=
          congrArg (· * altProd x y L) hinv.symm
        _ = 1 := inv_mul_cancel _
    calc
      altProd x y L * longest cs Set.univ
        = (altProd x y L * altProd x y L) * altProd y x (k + 1) := by rw [hw0, ← mul_assoc]
      _ = altProd y x (k + 1) := by rw [hcancel, one_mul]
      _ = y * altProd x y k := rfl

/-- second identity: `w₀ u^(e)_L = t_{!e^} u^(e^)_{h-L-1}` for `L + 1 ≤ h`. -/
theorem longest_mul_altProd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (e : Bool) {L : ℕ} (hL : L + 1 ≤ χ.order) :
    longest cs Set.univ * altProd (χ.prod e) (χ.prod (!e)) L =
      χ.prod (!(if χ.order % 2 = 0 then e else !e)) *
        altProd (χ.prod (if χ.order % 2 = 0 then e else !e)) (χ.prod (!(if χ.order % 2 = 0 then e else !e)))
          (χ.order - L - 1) := by
  calc
    longest cs Set.univ * altProd (χ.prod e) (χ.prod (!e)) L
      = (longest cs Set.univ * altProd (χ.prod e) (χ.prod (!e)) L * longest cs Set.univ) *
          longest cs Set.univ := by
          rw [mul_assoc (longest cs Set.univ * _), longest_mul_longest cs, mul_one]
    _ = altProd (χ.prod (if χ.order % 2 = 0 then e else !e))
          (χ.prod (!(if χ.order % 2 = 0 then e else !e))) L * longest cs Set.univ := by
          rw [longest_conj_altProd cs hirr χ e L]
    _ = _ := altProd_mul_longest cs hirr χ (if χ.order % 2 = 0 then e else !e) hL

/-- `t_e` FIXES `ω_j` OFF THE COLOUR `e` (the class formula). -/
theorem prod_omega [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (e : Bool) {j : B} (hj : χ.colour j ≠ e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω j) = ω j := by
  rw [F44.Bridge.prod_apply cs χ e (ω j), sub_eq_self]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_filter] at hm
  have hmj : m ≠ j := by
    rintro rfl
    exact hj hm.2
  rw [hω j m, ite_eq_right hmj, mul_zero, zero_smul]

/-- H3' (its core): the last letter of `u^(e)_{L+1}` fixes `ω_j` when `L` is even iff
`colour j ≠ e`, so `u^(e)_{L+1} ω_j = u^(e)_L ω_j`. -/
theorem altProd_succ_omega [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (e : Bool) (L : ℕ) {j : B}
    (hpar : Even L ↔ χ.colour j ≠ e) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) (L + 1)) (ω j) =
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) L) (ω j) := by
  rw [altProd_add (χ.prod e) (χ.prod (!e)) L 1, altProd_one, altProd_one,
    F16.Glue.geometricRepresentation_mul_apply]
  rcases Nat.mod_two_eq_zero_or_one L with h0 | h1
  · have hj_ne : χ.colour j ≠ e := hpar.mp (Nat.even_iff.mpr h0)
    rw [ite_eq_left h0, prod_omega cs χ hω e hj_ne]
  · have hnot_even : ¬ Even L := by
      rw [Nat.even_iff]
      omega
    have hj_ne' : χ.colour j ≠ !e := by
      have hnot_ne : ¬ χ.colour j ≠ e := fun hne => hnot_even (hpar.mpr hne)
      cases hcol : χ.colour j <;> cases e <;> simp_all
    rw [ite_eq_right (by omega), prod_omega cs χ hω (!e) hj_ne']

end Theorems

end HXT71
