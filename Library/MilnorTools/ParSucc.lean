/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RelNonneg

@[expose] public section

/-!
# The last cluster, clusters from height functions, and orientations

HAND PROOF of `unitProof_COLSTART`. A place is a pair (time, node) with the parity of the colouring. Brackets are the values of the pairing of two places.
1. `sl_cl`. Places `(H(i), i)`, one for each node, that lie in one window and have all brackets `0`, give an `m`-cluster: the labels are compatible and there are `n` of them.
2. `OO_cl`. The places at the times 0 and 1 give in this way the cluster `O`.
3. `prev_ex`, `o_mem`. Suppose that no previous flip of a cluster `C` stays at the times `≥ 0`. Then each place of the time 0 or 1 is in `C`, because in the other case the signs of the brackets give a contradiction. By the number of labels `C = O`.
4. `ip_step`, `last_pf`. A previous flip that stays inside lowers the sum of the times in the window. This sum is an integer `≥ 0`, so each chain of such flips ends, and by step 3 it ends at `O`.
5. Let `W` be simply laced. The mesh relation `l_x + l_(x+2) = ∑ l_y` over the neighbours (`mesh`) and an induction on the time difference and the distance show that a height function with the steps `±1` has all brackets `0` and a range of at most `h` (`ht_zero`, `far`). So it gives a cluster (`ht_cl`), and its arrows have the colour 1 or `m + 1` (`ht_col`).
6. `or_pf`. The diagram is a tree, so each orientation of it has a height function (`pot`), and step 5 applies.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

namespace OBSTART

open F1 F16 F18 F74 CLJUMP FUSSPL VIII11M OBCOL

section Stmt

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the lifts of the places at the times 0 and 1: `O = {(0,i) : i ∈ I_0} ∪ {(1,k) : k ∈ I_1}` -/
def OO (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Set (ℤ × B) := {x | ∃ z : ℤ × B, IsPl χ z ∧ (z.1 = 0 ∨ z.1 = 1) ∧ SL χ st m z x}

/-- one INNER PREVIOUS FLIP from `C` to `C'`: `a ∈ C` is a lift in the window `[0, L-1]`, its previous complement `p` in `C - a` has a time `≥ 0`, and `C'` is `C - a` with the label of `p` -/
def InnerPrev (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C C' : Set (ℤ × B)) : Prop :=
  ∃ a ∈ C, 0 ≤ a.1 ∧ a.1 ≤ Lp χ m - 1 ∧ ∃ e : ℤ → ℤ × B, FMSH.Lst χ st m (FIVEFLIPS.Rem χ st m C a) e ∧ e 0 = a ∧ 0 ≤ (e (-1)).1 ∧ C' = FMSH.ad χ st m (FIVEFLIPS.Rem χ st m C a) (e (-1))

def LAST (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  IsCl χ st m (OO χ st m) ∧ (∀ C, IsCl χ st m C → ((¬ ∃ C', InnerPrev χ st m C C') ↔ C = OO χ st m)) ∧
    ∀ C, IsCl χ st m C → Relation.ReflTransGen (InnerPrev χ st m) C (OO χ st m)

/-- the set `C` is an `m`-cluster, `a` is a numbering of its labels by the nodes, and `K(W,m)` has a facet with the cluster `C` and each given group element at the time 0 -/
def Lab (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (a : B → ℤ × B) : Prop :=
  IsCl χ st m C ∧ (∀ i, a i ∈ C) ∧ (∀ x ∈ C, ∃! i, SL χ st m (a i) x) ∧ ∀ u : W, ∃ y f A, Fct χ st m C y f A ∧ f 0 = u

def HEIGHT (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ H : B → ℤ, (∀ i, IsPl χ (H i, i)) → (∀ i j, M i j = 3 → H i = H j + 1 ∨ H i = H j - 1) →
    Lab χ st m {x | ∃ i, SL χ st m (H i, i) x} (fun i => (H i, i)) ∧
    ∀ i j, i ≠ j → Col χ st m {x | ∃ i, SL χ st m (H i, i) x} (H i, i) (H j, j) (if M i j = 3 then (if H i = H j + 1 then 1 else m + 1) else 0)

def ORIENT (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], (∀ i j : B, Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) = if M i j = 3 then 1 else 0) →
    ∃ C a, Lab χ st m C a ∧ ∀ i j, i ≠ j → Col χ st m C (a i) (a j) (Fintype.card (j ⟶ i) + (m + 1) * Fintype.card (i ⟶ j))

end Stmt

def UNIT_COLSTART : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
      LAST χ st m ∧ ((∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → HEIGHT χ st m ∧ ORIENT χ st m)

end OBSTART

namespace OBSTART

open F1 F16 F18 F74 CLJUMP FUSSPL VIII11M OBCOL

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the lifts of the places `(H i, i)` -/
def Sl (χ : Bicolouring cs) (st : B → B) (m : ℕ) (H : B → ℤ) : Set (ℤ × B) := {x | ∃ i, SL χ st m (H i, i) x}

include hM hst in
theorem sl_cl (hm : 1 ≤ m) (H : B → ℤ) (s : ℤ) (hw : ∀ i, s ≤ H i ∧ H i ≤ s + LL - 1) (hp : ∀ i, IsPl χ (H i, i))
    (hz : ∀ i j, i ≠ j → H i ≤ H j → bk χ (H i, i) (H j, j) = 0) : IsCl χ st m (Sl χ st m H) := by
  let Z : Finset (ℤ × B) := Finset.univ.image fun i => (H i, i)
  have hZ : Cmp χ m s Z := by
    refine (Cmp_def χ).2 ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact ⟨hp i, hw i⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact hz i j (fun h => hne (by rw [h])) hle
  have e : Sl χ st m H = orb χ st m Z := by
    ext x; constructor
    · rintro ⟨i, hi⟩; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
    · rintro ⟨z, hz, hx⟩; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact ⟨i, hx⟩
  have hc : Z.card = Fintype.card B := by
    rw [Finset.card_image_of_injective _ fun i j h => (Prod.ext_iff.1 h).2]; rfl
  rw [e]
  exact cl_of_card hM χ hm hst (orb_PC hM χ hm hst hZ) s (by rw [Wn_orb hM χ hm hst hZ, hc])

include hM in
theorem bk_one {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (h : y.1 - x.1 = 1) : bk χ x y = 0 := by
  have h := FANPLACE.n3 cs χ hM (VIII11J.om_fw (cs := cs)) (x := x) (y := y) hx hy (Or.inl h)
  rwa [VIII11J.dd_dv, VIII11J.ll_lv] at h

theorem par_succ (t : ℤ) : decide ((t + 1) % 2 = 1) = !decide (t % 2 = 1) := by
  by_cases h : t % 2 = 1
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

/-- the height function of `O` -/
def H0 (χ : Bicolouring cs) (i : B) : ℤ := if χ.colour i = true then 1 else 0

theorem H0_pl (i : B) : IsPl χ (H0 χ i, i) := by
  unfold IsPl H0
  by_cases h : χ.colour i = true
  · rw [if_pos h, h]; simp
  · rw [if_neg h, Bool.eq_false_iff.2 h]; simp

theorem H0_of {z : ℤ × B} (hz : IsPl χ z) (h : z.1 = 0 ∨ z.1 = 1) : z = (H0 χ z.2, z.2) := by
  refine Prod.ext ?_ rfl
  unfold IsPl at hz; unfold H0
  rcases h with h | h
  · rw [h] at hz ⊢; rw [hz]; simp
  · rw [h] at hz ⊢; rw [hz]; simp

theorem H0_01 (i : B) : H0 χ i = 0 ∨ H0 χ i = 1 := by unfold H0; split_ifs <;> simp

theorem OO_eq : OO χ st m = Sl χ st m (H0 χ) := by
  ext x; constructor
  · rintro ⟨z, h1, h2, h3⟩; exact ⟨z.2, by rw [← H0_of χ h1 h2]; exact h3⟩
  · rintro ⟨i, hi⟩; exact ⟨_, H0_pl χ i, H0_01 χ i, hi⟩

include hM hst in
theorem OO_cl (hm : 1 ≤ m) : IsCl χ st m (OO χ st m) := by
  have hL := FMSH.LL_big hM χ hm
  have hh := FMSH.ho2 hM χ
  rw [OO_eq]
  refine sl_cl hM χ hst hm (H0 χ) 0 (fun i => by rcases H0_01 χ i with h | h <;> omega) (H0_pl χ) fun i j hne hle => ?_
  by_cases h : H0 χ i = H0 χ j
  · rw [e1 hM χ (x := (H0 χ j, j)) (y := (H0 χ i, i)) h.symm, if_neg fun h => hne (Prod.ext_iff.1 h).2]
  · exact bk_one hM χ (H0_pl χ i) (H0_pl χ j) (by dsimp only; rcases H0_01 χ i with h1 | h1 <;> rcases H0_01 χ j with h2 | h2 <;> omega)

include hM hst in
theorem prev_ex (hm2 : 2 ≤ m) {C : Set (ℤ × B)} (hC : IsCl χ st m C) {a : ℤ × B} (ha : a ∈ C) :
    ∃ e, FMSH.Lst χ st m (FIVEFLIPS.Rem χ st m C a) e ∧ e 0 = a ∧ (e (-1)).1 + 2 ≤ a.1 ∧ a.1 ≤ (e (-1)).1 + χ.order ∧ bk χ (e (-1)) a = -1 := by
  obtain ⟨hN, hca, -⟩ := FMSH.rd_of hM χ (by omega) hst hC ha
  obtain ⟨e, he, e0⟩ := FMSH.lst_ex hM χ hst hm2 hN hca
  have h1 := he.lo (-1); have h2 := he.hi (-1); have h3 := he.val (-1) 1 (by omega)
  rw [neg_add_cancel, e0] at h1 h2
  rw [Nat.cast_one, neg_add_cancel, e0, pow_one] at h3
  exact ⟨e, he, e0, h1, h2, h3⟩

include hM hst in
/-- if no previous flip of `C` is inner, then each place at the time 0 or 1 is in `C` -/
theorem o_mem (hm2 : 2 ≤ m) {C : Set (ℤ × B)} (hC : IsCl χ st m C) (hP : ∀ a ∈ C, 0 ≤ a.1 → a.1 ≤ LL - 1 → ∀ e, FMSH.Lst χ st m (FIVEFLIPS.Rem χ st m C a) e → e 0 = a → (e (-1)).1 < 0)
    {o : ℤ × B} (ho : IsPl χ o) (h01 : o.1 = 0 ∨ o.1 = 1) : o ∈ C := by
  have hm : 1 ≤ m := by omega
  have h2h := two_h hM χ hm2
  have hh := FMSH.ho2 hM χ
  have hL := FMSH.LL_big hM χ hm
  by_contra hoC
  have hp : ∀ a ∈ Wn χ m C 0, ∃ p, FMSH.Cpn χ st m (FIVEFLIPS.Rem χ st m C a) p ∧ p.1 < 0 ∧ a.1 ≤ p.1 + χ.order ∧ bk χ p a = -1 := fun a ha => by
    obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
    obtain ⟨e, he, e0, -, e2, e3⟩ := prev_ex hM χ hst hm2 hC a1
    exact ⟨_, he.cp _, hP a a1 a2 (by omega) e he e0, e2, e3⟩
  obtain ⟨c, hc⟩ := d_span hM χ hm hst hC 0 (dv χ o)
  have pair : ∀ y, IsPl χ y → bk χ y o = ∑ a ∈ Wn χ m C 0, c a * bk χ y a := fun y hy => by
    have h := congrArg (fun v => ip M v (ρ cs gg (lv χ y))) hc
    rw [e3 hM χ hy ho, map_sum, LinearMap.sum_apply] at h
    rw [← neg_neg (bk χ y o), h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, LinearMap.smul_apply, e3 hM χ hy (hC.1.pl a ((mem_Wn χ).1 ha).1), smul_eq_mul]; ring
  have cnn : ∀ a ∈ Wn χ m C 0, 0 ≤ c a := fun a ha => by
    obtain ⟨p, p1, p2, p3, p4⟩ := hp a ha
    obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
    have h := pair p p1.1
    rw [Finset.sum_eq_single a, p4] at h
    · have h2 := FIVEFLIPS.bk_np hM χ p1.1 ho (by omega) (by omega)
      linarith
    · intro x hx hne
      obtain ⟨x1, x2, x3⟩ := (mem_Wn χ).1 hx
      obtain ⟨p', -, q2, q3, -⟩ := hp x hx
      have hN := (FMSH.rd_of hM χ hm hst hC a1).1
      rw [FMSH.zr1 hM χ hm hst hN p1 (e := x) ⟨x1, fun h => hne (win_ne hM χ ⟨a2, a3⟩ ⟨x2, x3⟩ h).symm⟩ (by omega) (by omega), mul_zero]
    · exact fun h => absurd ha h
  have h1 := pair o ho
  rw [bk_self hM χ] at h1
  have h2 : ∑ a ∈ Wn χ m C 0, c a * bk χ o a ≤ 0 := by
    refine Finset.sum_nonpos fun a ha => ?_
    obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
    obtain ⟨p, p1, p2, p3, p4⟩ := hp a ha
    have hne : o ≠ a := fun h => hoC (h ▸ a1)
    rcases lt_trichotomy a.1 o.1 with h | h | h
    ·
      have hz := pair a (hC.1.pl a a1)
      rw [bk_one hM χ (hC.1.pl a a1) ho (by omega), Finset.sum_eq_single a, bk_self hM χ, mul_one] at hz
      · rw [← hz, zero_mul]
      · intro x hx hne
        obtain ⟨x1, x2, x3⟩ := (mem_Wn χ).1 hx
        rw [FIVEFLIPS.cp0 hM χ hC.1 x1 a1 hne (by omega) (by omega), mul_zero]
      · exact fun h => absurd ha h
    · rw [e1 hM χ h, if_neg hne, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (cnn a ha) (FIVEFLIPS.bk_np hM χ ho (hC.1.pl a a1) (by omega) (by omega))
  linarith

include hM hst in
theorem ip_step (hm : 1 ≤ m) {C C' : Set (ℤ × B)} (hC : IsCl χ st m C) (h : InnerPrev χ st m C C') :
    IsCl χ st m C' ∧ (∑ x ∈ Wn χ m C' 0, x.1).toNat < (∑ x ∈ Wn χ m C 0, x.1).toNat := by
  obtain ⟨a, a1, a2, a3, e, he, e0, p0, rfl⟩ := h
  have hN := (FMSH.rd_of hM χ hm hst hC a1).1
  have lo := he.lo (-1); rw [neg_add_cancel, e0] at lo
  have hcp := he.cp (-1)
  have ha := he.cp 0; rw [e0] at ha
  have key : ∀ b, FMSH.Cpn χ st m (FIVEFLIPS.Rem χ st m C a) b → 0 ≤ b.1 → b.1 ≤ LL - 1 →
      ∑ x ∈ Wn χ m (FMSH.ad χ st m (FIVEFLIPS.Rem χ st m C a) b) 0, x.1 = b.1 + ∑ x ∈ Wn χ m (FIVEFLIPS.Rem χ st m C a) 0, x.1 := by
    intro b hb b0 b1
    have hbN : b ∉ FIVEFLIPS.Rem χ st m C a := FMSH.cpn_notin hM χ hm hst hN hb
    have e : Wn χ m (FMSH.ad χ st m (FIVEFLIPS.Rem χ st m C a) b) 0 = insert b (Wn χ m (FIVEFLIPS.Rem χ st m C a) 0) := by
      ext x; rw [Finset.mem_insert]
      refine ⟨fun hx => (FMSH.ad_win hM χ hst hx ⟨b0, by omega⟩).symm.imp id fun h => (mem_Wn χ).2 ⟨h, ((mem_Wn χ).1 hx).2⟩, ?_⟩
      rintro (rfl | hx)
      · exact (mem_Wn χ).2 ⟨FMSH.ad_self χ x, b0, by omega⟩
      · exact (mem_Wn χ).2 ⟨Or.inl ((mem_Wn χ).1 hx).1, ((mem_Wn χ).1 hx).2⟩
    rw [e, Finset.sum_insert fun h => hbN ((mem_Wn χ).1 h).1]
  have k1 := key _ hcp p0 (by omega)
  have k2 := key a ha a2 a3
  rw [show FMSH.ad χ st m (FIVEFLIPS.Rem χ st m C a) a = C from (FMSH.rd_of hM χ hm hst hC a1).2.2] at k2
  have k3 : 0 ≤ ∑ x ∈ Wn χ m (FIVEFLIPS.Rem χ st m C a) 0, x.1 := Finset.sum_nonneg fun x hx => ((mem_Wn χ).1 hx).2.1
  refine ⟨hcp.2, ?_⟩
  rw [k1, k2]; omega

include hM hst in
theorem last_pf (hm2 : 2 ≤ m) : LAST χ st m := by
  have hm : 1 ≤ m := by omega
  have hL := FMSH.LL_big hM χ hm
  have hh := FMSH.ho2 hM χ
  have hO := OO_cl hM χ hst (m := m) hm
  have key : ∀ C, IsCl χ st m C → ((¬ ∃ C', InnerPrev χ st m C C') ↔ C = OO χ st m) := by
    intro C hC
    constructor
    · intro h
      have hP : ∀ a ∈ C, 0 ≤ a.1 → a.1 ≤ LL - 1 → ∀ e, FMSH.Lst χ st m (FIVEFLIPS.Rem χ st m C a) e → e 0 = a → (e (-1)).1 < 0 := by
        intro a a1 a2 a3 e he e0
        by_contra h1
        exact h ⟨_, a, a1, a2, a3, e, he, e0, not_lt.1 h1, rfl⟩
      refine (hO.eq_of_le hC.1 ?_).symm
      rintro x ⟨z, z1, z2, k, rfl⟩
      exact hC.1.sh z (o_mem hM χ hst hm2 hC hP z1 z2) k
    · rintro rfl ⟨C', a, ⟨z, z1, z2, z3⟩, a2, a3, e, he, e0, p0, -⟩
      have : z = a := win_ne hM χ (s := 0) ⟨by omega, by omega⟩ ⟨a2, by omega⟩ z3
      have lo := he.lo (-1); rw [neg_add_cancel, e0, ← this] at lo
      omega
  refine ⟨hO, key, fun C => ?_⟩
  induction hn : (∑ x ∈ Wn χ m C 0, x.1).toNat using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    intro hC
    by_cases h : ∃ C', InnerPrev χ st m C C'
    · obtain ⟨C', h'⟩ := h
      obtain ⟨c1, c2⟩ := ip_step hM χ hst hm hC h'
      exact Relation.ReflTransGen.head h' (ih _ (by omega) C' rfl c1)
    · rw [(key C hC).1 h]

theorem nb_pl (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) {i j : B} (h : M i j = 3) : χ.colour j = !χ.colour i := by
  by_contra h1
  have h2 : χ.colour i = χ.colour j := by revert h1; cases χ.colour i <;> cases χ.colour j <;> decide
  have hne : i ≠ j := fun e => by rw [e, M.diagonal] at h; omega
  have h3 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hne h2
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h] at h3
  norm_num at h3

theorem nb_place (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) {t : ℤ} {i j : B} (hx : IsPl χ (t, i)) (h : M i j = 3) : IsPl χ (t + 1, j) := by
  unfold IsPl at hx ⊢; dsimp only at hx ⊢
  rw [nb_pl χ hB h, hx, par_succ]

theorem pl_two {x : ℤ × B} (hx : IsPl χ x) : IsPl χ (x.1 + 2, x.2) := by
  unfold IsPl at hx ⊢; dsimp only
  rw [hx]; congr 1; rw [eq_iff_iff]; omega

theorem Gm_val (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (i j : B) : FANPLACE.Gm M i j = if M i j = 3 then 1 else 0 := by
  unfold FANPLACE.Gm
  by_cases h : i = j
  · rw [if_pos h, if_neg (by rw [h, M.diagonal]; omega)]
  · rw [if_neg h]
    change -(2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) = _
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
    rcases hB i j h with h1 | h1
    · rw [if_neg (by omega), h1]; norm_num
    · rw [if_pos h1, h1]; norm_num

include hM hst in
/-- the mesh relation for the vectors `l` -/
theorem mesh (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm : 1 ≤ m) {x : ℤ × B} (hx : IsPl χ x) :
    lv χ x + lv χ (x.1 + 2, x.2) = ∑ j, (if M x.2 j = 3 then (1 : ℝ) else 0) • lv χ (x.1 + 1, j) := by
  refine gam_inj hM χ hm hst (cs := cs) (m := m) (st := st) ?_
  have h := FANPLACE.n5 cs χ (x := x) hx
  rw [VIII11J.dd_dv] at h
  rw [map_add, add_sub_add_comm, ← dl hM χ hx, ← dl hM χ (pl_two χ hx), add_comm, h, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Gm_val hB, map_smul, ← smul_sub]
  by_cases h1 : M x.2 j = 3
  · rw [← dl hM χ (nb_place χ hB (t := x.1) (i := x.2) hx h1)]
  · rw [if_neg h1, zero_smul, zero_smul]

include hM hst in
theorem lsh (hm : 1 ≤ m) (x : ℤ × B) : (-1 : ℝ) ^ m • lv χ (shk χ st m 1 x) = lv χ (x.1 + 2, x.2) := by
  rw [lv_sh hM χ hm hst, mul_one, zpow_one, sgv_sg, smul_smul, lv_plus hM χ]
  have : (-1 : ℝ) ^ m * sg (m : ℤ) = 1 := by
    unfold sg
    by_cases h : Even m
    · rw [if_pos (by exact_mod_cast h), h.neg_one_pow, mul_one]
    · rw [if_neg (by exact_mod_cast h), (Nat.not_even_iff_odd.1 h).neg_one_pow]; norm_num
  rw [this, one_smul]

include hM hst in
theorem ht_zero (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm : 1 ≤ m) {H : B → ℤ} (hH : ∀ i j, M i j = 3 → H i ≤ H j + 1) (i : B) (hp : IsPl χ (H i, i)) :
    ∀ (n : ℕ) (j : B), j ≠ i → H i + n ≤ H j → IsPl χ (H i + n, j) → bk χ (H i, i) (H i + n, j) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj hle hpl
    match n, ih, hle, hpl with
    | 0, _, _, _ => rw [e1 hM χ (by simp), if_neg fun h => hj (Prod.ext_iff.1 h).2.symm]
    | 1, _, _, hpl => exact bk_one hM χ hp hpl (by push_cast; ring)
    | n + 2, ih, hle, hpl =>
      have hpl0 : IsPl χ (H i + n, j) := by
        unfold IsPl at hpl ⊢; dsimp only at hpl ⊢; rw [hpl]; congr 1; rw [eq_iff_iff]; push_cast; omega
      have h1 := congrArg (ip M (dv χ (H i, i))) (mesh hM χ hst hB hm hpl0)
      rw [map_add, map_sum] at h1
      have h2 := ih n (by omega) j hj (by push_cast at hle; omega) hpl0
      have h3 : ∀ k ∈ (Finset.univ : Finset B), ip M (dv χ (H i, i)) ((if M j k = 3 then (1 : ℝ) else 0) • lv χ (H i + n + 1, k)) = 0 := fun k _ => by
        by_cases hk : M j k = 3
        · have h4 := hH j k hk
          push_cast at hle
          have h5 := ih (n + 1) (by omega) k (fun e => by rw [e] at h4; omega) (by push_cast; omega) (by have := nb_place χ hB hpl0 hk; push_cast; rwa [← add_assoc])
          unfold bk at h5; push_cast at h5; rw [← add_assoc] at h5
          rw [map_smul, h5, smul_zero]
        · rw [if_neg hk, zero_smul, map_zero]
      rw [Finset.sum_eq_zero h3] at h1
      unfold bk at h2 ⊢
      dsimp only at h1
      rw [h2, zero_add] at h1
      push_cast; rw [← add_assoc]; exact h1

theorem adj3 (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) {i j : B} (h : (coxeterGraph M).Adj i j) : M i j = 3 := by
  unfold coxeterGraph at h
  rw [SimpleGraph.fromRel_adj, M.symmetric j i, or_self] at h
  exact (hB i j h.1).resolve_left h.2

theorem adj_of {i j : B} (h : M i j = 3) : (coxeterGraph M).Adj i j := by
  unfold coxeterGraph
  rw [SimpleGraph.fromRel_adj]
  exact ⟨fun e => by rw [e, M.diagonal] at h; omega, Or.inl (by omega)⟩

theorem walk_le {G : SimpleGraph B} {H : B → ℤ} (h : ∀ i j, G.Adj i j → H j ≤ H i + 1) {u v : B} (p : G.Walk u v) : H v ≤ H u + p.length := by
  induction p with
  | nil => simp
  | cons hadj p ih => have := h _ _ hadj; rw [SimpleGraph.Walk.length_cons]; push_cast; omega

theorem closer {G : SimpleGraph B} (hc : G.Connected) {i j : B} {n : ℕ} (h : G.dist i j = n + 1) : ∃ k, G.Adj k j ∧ G.dist i k = n := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist j i
  rw [SimpleGraph.dist_comm, h] at hp
  cases p with
  | nil => simp at hp
  | @cons _ k _ h1 q =>
    rw [SimpleGraph.Walk.length_cons] at hp
    have h2 : G.dist i k ≤ n := by rw [SimpleGraph.dist_comm]; exact (SimpleGraph.dist_le q).trans (by omega)
    have h3 := hc.dist_triangle (u := i) (v := k) (w := j)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 h1.symm] at h3
    exact ⟨k, h1.symm, by omega⟩

theorem dist_all {G : SimpleGraph B} (hc : G.Connected) {i : B} : ∀ (N : ℕ) (j : B), G.dist i j = N → ∀ n ≤ N, ∃ j', G.dist i j' = n := by
  intro N
  induction N with
  | zero => intro j hj n hn; exact ⟨j, by omega⟩
  | succ N ih =>
    intro j hj n hn
    rcases hn.lt_or_eq with h | h
    · obtain ⟨k, -, hk⟩ := closer hc hj; exact ih k hk n (by omega)
    · exact ⟨j, by omega⟩

theorem dist_pl (hc : (coxeterGraph M).Connected) (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) {T : ℤ} {i : B} (hx : IsPl χ (T, i)) :
    ∀ (n : ℕ) (j : B), (coxeterGraph M).dist i j = n → IsPl χ (T + n, j) := by
  intro n
  induction n with
  | zero => intro j hj; rw [hc.dist_eq_zero_iff] at hj; subst hj; simpa using hx
  | succ n ih =>
    intro j hj
    obtain ⟨k, k1, k2⟩ := closer hc hj
    have := nb_place χ hB (ih k k2) (adj3 hB k1)
    push_cast; rwa [← add_assoc]

include hM hst in
/-- the bracket at the distance `n` -/
theorem far (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm : 1 ≤ m) {T : ℤ} {i : B} (hx : IsPl χ (T, i)) :
    ∀ (n : ℕ) (j : B), (coxeterGraph M).dist i j = n → bk χ (T, i) (T + n + 2, j) ≤ -1 := by
  have hc := hM.2
  have step : ∀ {t : ℤ} {j : B}, IsPl χ (t, j) → bk χ (T, i) (t + 2, j) = (∑ k, (if M j k = 3 then bk χ (T, i) (t + 1, k) else 0)) - bk χ (T, i) (t, j) := fun {t j} h => by
    have h1 := congrArg (ip M (dv χ (T, i))) (mesh hM χ hst hB hm h)
    rw [map_add, map_sum] at h1
    unfold bk
    rw [eq_sub_iff_add_eq, add_comm, h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : M j k = 3
    · rw [if_pos hk, if_pos hk, one_smul]
    · rw [if_neg hk, if_neg hk, zero_smul, map_zero]
  have hz : ∀ (n : ℕ) (j : B), j ≠ i → n ≤ (coxeterGraph M).dist i j → IsPl χ (T + n, j) → bk χ (T, i) (T + n, j) = 0 := by
    intro n j h1 h2 h3
    have h := ht_zero hM χ hst hB hm (H := fun k => T + (coxeterGraph M).dist i k) (fun a b h => by
      have h3 := hc.dist_triangle (u := i) (v := b) (w := a)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 (adj_of h).symm] at h3
      omega) i (by simpa using hx) n j h1 (by simp; omega) (by simpa using h3)
    simpa using h
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [hc.dist_eq_zero_iff] at hj; subst hj
    rw [Nat.cast_zero, add_zero, step hx, bk_self hM χ, Finset.sum_eq_zero fun k _ => ?_]
    · norm_num
    · split_ifs with hk
      · exact bk_one hM χ hx (nb_place χ hB hx hk) (by ring)
      · rfl
  | succ n ih =>
    intro j hj
    have pj := dist_pl χ hc hB hx _ j hj
    have hji : j ≠ i := fun e => by rw [e, SimpleGraph.dist_self] at hj; omega
    rw [step pj, hz (n + 1) j hji hj.ge pj, sub_zero]
    obtain ⟨k0, k1, k2⟩ := closer hc hj
    have h1 : ∀ k ∈ (Finset.univ : Finset B), (if M j k = 3 then bk χ (T, i) (T + (n + 1 : ℕ) + 1, k) else 0) ≤ if k = k0 then -1 else 0 := by
      intro k _
      by_cases hk0 : k = k0
      · subst hk0
        rw [if_pos (by rw [M.symmetric]; exact adj3 hB k1), if_pos rfl]
        have := ih k k2
        push_cast; rwa [show T + ((n : ℤ) + 1) + 1 = T + n + 2 by ring]
      · rw [if_neg hk0]
        split_ifs with hk
        · have t1 := hc.dist_triangle (u := i) (v := k) (w := j)
          rw [SimpleGraph.dist_eq_one_iff_adj.2 (adj_of hk).symm, hj] at t1
          have pk := nb_place χ hB pj hk
          rcases (show (coxeterGraph M).dist i k = n ∨ (coxeterGraph M).dist i k = n + 1 ∨ n + 2 ≤ (coxeterGraph M).dist i k by omega) with h | h | h
          · have := ih k h
            push_cast; rw [show T + ((n : ℤ) + 1) + 1 = T + n + 2 by ring]; linarith
          · have p1 := dist_pl χ hc hB hx _ k h
            have p2 := nb_pl χ hB hk
            unfold IsPl at p1 pj; dsimp only at p1 pj
            rw [p1, pj] at p2
            exact absurd p2 (by cases decide ((T + ((n + 1 : ℕ) : ℤ)) % 2 = 1) <;> decide)
          · have := hz (n + 2) k (fun e => by rw [e, SimpleGraph.dist_self] at h; omega) h (by push_cast at pk ⊢; rwa [show T + ((n : ℤ) + 2) = T + (n + 1) + 1 by ring])
            push_cast at this ⊢; rw [show T + ((n : ℤ) + 1) + 1 = T + (n + 2) by ring, this]
        · exact le_rfl
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_ite_eq' Finset.univ k0, if_pos (Finset.mem_univ _)]

include hM hst in
theorem ht_range (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm : 1 ≤ m) {H : B → ℤ} (hp : ∀ i, IsPl χ (H i, i)) (hH : ∀ i j, M i j = 3 → H i = H j + 1 ∨ H i = H j - 1) (i j : B) : H j ≤ H i + χ.order := by
  have hh := FMSH.ho2 hM χ
  obtain ⟨p, hpl⟩ := hM.2.exists_walk_length_eq_dist i j
  have h1 := walk_le (H := H) (fun i j h => by have := hH i j (adj3 hB h); omega) p
  rw [hpl] at h1
  by_contra h2
  obtain ⟨j', hj'⟩ := dist_all hM.2 (i := i) _ j rfl (χ.order - 1) (by omega)
  have h3 := far hM χ hst hB hm (hp i) _ j' hj'
  have h4 := dist_pl χ hM.2 hB (hp i) _ j' hj'
  have h5 := FANPLACE.n3 cs χ hM (VIII11J.om_fw (cs := cs)) (x := (H i, i)) (y := (H i + (χ.order - 1 : ℕ) + 2, j')) (hp i) (pl_two χ h4) (Or.inr (Or.inr (by dsimp only; omega)))
  rw [VIII11J.dd_dv, VIII11J.ll_lv] at h5
  have h6 : bk χ (H i, i) (H i + (χ.order - 1 : ℕ) + 2, j') = 0 := h5
  rw [h6] at h3; norm_num at h3

include hM hst in
theorem ht_cl (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm : 1 ≤ m) {H : B → ℤ} (hp : ∀ i, IsPl χ (H i, i)) (hH : ∀ i j, M i j = 3 → H i = H j + 1 ∨ H i = H j - 1) :
    IsCl χ st m (Sl χ st m H) := by
  have hL := FMSH.LL_big hM χ hm
  have := hM.1
  obtain ⟨i0, h0⟩ := Finite.exists_min H
  refine sl_cl hM χ hst hm H (H i0) (fun i => ⟨h0 i, by have := ht_range hM χ hst hB hm hp hH i0 i; omega⟩) hp fun i j hne hle => ?_
  have h := ht_zero hM χ hst hB hm (fun i j h => by have := hH i j h; omega) i (hp i) (H j - H i).toNat j (Ne.symm hne)
  rw [show H i + ((H j - H i).toNat : ℤ) = H j by omega] at h
  exact h le_rfl (hp j)

include hM hst in
theorem ht_col (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm2 : 2 ≤ m) {H : B → ℤ} (hp : ∀ i, IsPl χ (H i, i)) (hH : ∀ i j, M i j = 3 → H i = H j + 1 ∨ H i = H j - 1)
    (i j : B) (hij : i ≠ j) : Col χ st m (Sl χ st m H) (H i, i) (H j, j) (if M i j = 3 then (if H i = H j + 1 then 1 else m + 1) else 0) := by
  have hm : 1 ≤ m := by omega
  have hL := FMSH.LL_big hM χ hm
  have hh := FMSH.ho2 hM χ
  have hLL : LL = m * χ.order + 2 := rfl
  have hC := ht_cl hM χ hst hB hm hp hH
  have hr := ht_range hM χ hst hB hm hp hH
  have mem : ∀ i, (H i, i) ∈ Sl χ st m H := fun i => ⟨i, SL_refl χ _⟩
  obtain ⟨q, hq⟩ := col_ex hM χ hst hm2 hC (mem j) (H i, i)
  by_cases heq : H i = H j
  · have h0 := col_same hM χ hst hC.1 (a := (H j, j)) (x := (H i, i)) heq hq
    have h1 : ¬ M i j = 3 := fun h => by have := hH i j h; omega
    rw [if_neg h1, ← h0]; exact hq
  have hsl : ∀ i i', SL χ st m (H i, i) (H i', i') → i = i' := fun i i' h =>
    (Prod.ext_iff.1 (SL_win hM χ h (by have := hr i i'; dsimp only; omega) (by have := hr i' i; dsimp only; omega))).2
  let p : B → ℤ × B := fun l => if H j < H l then (H l, l) else shk χ st m 1 (H l, l)
  have pS : ∀ l, SL χ st m (H l, l) (p l) := fun l => by dsimp only [p]; split_ifs; exacts [SL_refl χ _, ⟨1, rfl⟩]
  have pt : ∀ l, H j + 1 ≤ (p l).1 ∧ (p l).1 ≤ H j + 1 + LL - 1 := fun l => by
    have h1 := hr j l; have h2 := hr l j
    dsimp only [p]; split_ifs with h
    · dsimp only; omega
    · rw [sh_fst']; dsimp only; omega
  have pinj : Function.Injective p := fun l l' h => hsl l l' (SL_trans hM χ hst (pS l) (h ▸ SL_symm hM χ hst (pS l')))
  have pj : p j = shk χ st m 1 (H j, j) := by dsimp only [p]; rw [if_neg (lt_irrefl _)]
  obtain ⟨k, k1, k2, k3⟩ := kex hM χ hst hB hm2 hC (mem j)
  let c : B → ℝ := fun l => if M j l = 3 then (if H j < H l then 1 else (-1) ^ m) else 0
  have s1 : (k.sum fun e r => r • lv χ e) = ∑ l, k (p l) • lv χ (p l) := by
    rw [← Finset.sum_image (s := Finset.univ) (g := p) (f := fun e => k e • lv χ e) fun _ _ _ _ h => pinj h]
    refine Finset.sum_subset (fun x hx => ?_) fun x _ hx => by dsimp only; rw [Finsupp.notMem_support_iff.1 hx, zero_smul]
    obtain ⟨⟨l, hl⟩, x1, x2⟩ := k1 x hx
    dsimp only at x1 x2
    have := win_ne hM χ (s := H j + 1) (pt l) ⟨by omega, by omega⟩ (SL_trans hM χ hst (SL_symm hM χ hst (pS l)) hl)
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, this⟩
  have s2 : lv χ (H j, j) + (-1 : ℝ) ^ m • lv χ (shk χ st m 1 (H j, j)) = ∑ l, c l • lv χ (p l) := by
    rw [lsh hM χ hst hm, mesh hM χ hst hB hm (hp j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [c, p]
    by_cases h : M j l = 3
    · rw [if_pos h, if_pos h]
      rcases hH j l h with h1 | h1
      · rw [if_neg (by omega), if_neg (by omega), lsh hM χ hst hm, one_smul]; dsimp only; congr 2; omega
      · rw [if_pos (by omega), if_pos (by omega)]; congr 3; omega
    · rw [if_neg h, if_neg h, zero_smul, zero_smul]
  have li : LinearIndependent ℝ (fun l => lv χ (p l)) := by
    have h1 := l_li hM χ (Wn_Cmp hM χ hC.1 (H j + 1))
    have h2 : ∀ l, p l ∈ Wn χ m (Sl χ st m H) (H j + 1) := fun l => (mem_Wn χ).2 ⟨⟨l, pS l⟩, pt l⟩
    exact h1.comp (fun l => (⟨p l, h2 l⟩ : Wn χ m (Sl χ st m H) (H j + 1))) fun l l' h => pinj (Subtype.ext_iff.1 h)
  have hk : ∀ l, k (p l) = c l := fun l => by
    have h1 : ∑ l, (k (p l) - c l) • lv χ (p l) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]; rw [← s1, ← s2, ← k2, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 li _ h1 l)
  have t1 : (H j, j).1 < (p i).1 := by have := (pt i).1; dsimp only; omega
  have t2 : (p i).1 < (H j, j).1 + LL := by
    dsimp only [p]; split_ifs with h
    · have := hr j i; dsimp only; omega
    · rw [sh_fst']; dsimp only; omega
  have hq' := k3 (p i) ⟨i, pS i⟩ t1 t2 q (col_lift hM χ hst (pS i) hq)
  rw [hk i] at hq'
  have nz : ∀ n : ℕ, (-1 : ℝ) ^ n ≠ 0 := fun n => pow_ne_zero _ (by norm_num)
  have hs : M i j = M j i := M.symmetric i j
  by_cases h3 : M i j = 3
  · have cc : c i = if H j < H i then 1 else (-1) ^ m := if_pos (by rw [← hs]; exact h3)
    rw [if_pos h3]
    rcases hq' with ⟨-, h4⟩ | ⟨n, n1, n2, -, n4, n5⟩
    · rw [cc] at h4; split_ifs at h4
      · norm_num at h4
      · exact absurd h4 (nz m)
    · dsimp only [p] at n4 n5
      rcases hH i j h3 with h5 | h5
      · rw [if_pos (by omega)] at n4 n5
        rw [if_pos h5]
        dsimp only at n4 n5
        have : (n : ℤ) < 1 := by by_contra h; push Not at h; nlinarith
        rw [show 1 = q by omega]; exact hq
      · rw [if_neg (by omega), sh_fst'] at n4 n5
        rw [if_neg (by omega)]
        dsimp only at n4 n5
        have : (m : ℤ) < n + 1 := by by_contra h; push Not at h; nlinarith
        rw [show m + 1 = q by omega]; exact hq
  · have cc : c i = 0 := if_neg (by rw [← hs]; exact h3)
    rw [if_neg h3]
    rcases hq' with ⟨h4, -⟩ | ⟨n, -, -, n3, -⟩
    · rw [← h4]; exact hq
    · rw [cc] at n3; exact absurd n3.symm (nz n)

include hM hst in
theorem ht_pf (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm2 : 2 ≤ m) : HEIGHT χ st m := by
  intro H hp hH
  have hm : 1 ≤ m := by omega
  have hL := FMSH.LL_big hM χ hm
  have hC := ht_cl hM χ hst hB hm hp hH
  have hr := ht_range hM χ hst hB hm hp hH
  refine ⟨⟨hC, fun i => ⟨i, SL_refl χ _⟩, ?_, fun u => ?_⟩, ht_col hM χ hst hB hm2 hp hH⟩
  · rintro x ⟨i, hi⟩
    refine ⟨i, hi, fun i' hi' => ?_⟩
    exact (Prod.ext_iff.1 (SL_win hM χ (SL_trans hM χ hst hi' (SL_symm hM χ hst hi)) (by have := hr i' i; dsimp only; omega) (by have := hr i i'; dsimp only; omega))).2
  · obtain ⟨y, f, h1, h2⟩ := fct_ex hM χ hm hst hC u 0
    exact ⟨y, f, _, h1, h2⟩

/-- the sum of `s` along a walk -/
def ws {G : SimpleGraph B} (s : B → B → ℤ) : ∀ {u v : B}, G.Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => s u w + ws s p

theorem ws_app {G : SimpleGraph B} (s : B → B → ℤ) {u v w : B} (p : G.Walk u v) (q : G.Walk v w) : ws s (p.append q) = ws s p + ws s q := by
  induction p with
  | nil => simp [ws]
  | cons h p ih => rw [SimpleGraph.Walk.cons_append, ws, ws, ih, add_assoc]

theorem pot {G : SimpleGraph B} (hG : G.IsAcyclic) (hc : G.Connected) (s : B → B → ℤ) (hs : ∀ i j, s j i = -s i j) : ∃ H : B → ℤ, ∀ i j, G.Adj i j → H j - H i = s i j := by
  obtain ⟨r⟩ := hc.nonempty
  choose P hP using fun i => hc.exists_isPath r i
  have uq : ∀ {u v : B} (p q : G.Walk u v), p.IsPath → q.IsPath → p = q := fun p q h h' => congrArg Subtype.val (hG.path_unique ⟨p, h⟩ ⟨q, h'⟩)
  refine ⟨fun i => ws s (P i), fun i j h => ?_⟩
  dsimp only
  by_cases hj : j ∈ (P i).support
  · have h1 := (P i).take_spec hj
    have h2 : (P i).takeUntil j hj = P j := uq _ _ ((hP i).takeUntil hj) (hP j)
    have h3 : (P i).dropUntil j hj = .cons h.symm .nil := uq _ _ ((hP i).dropUntil hj) (by simp [h.ne'])
    rw [← h1, ws_app, h2, h3]; simp only [ws]; rw [hs i j]; ring
  · have h1 : (P i).append (.cons h .nil) = P j := by
      refine uq _ _ ?_ (hP j)
      rw [← SimpleGraph.Walk.concat_eq_append]; exact (hP i).concat hj h
    rw [← h1, ws_app]; simp only [ws]; ring

include hM hst in
theorem or_pf (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hm2 : 2 ≤ m) : ORIENT χ st m := by
  intro _ _ hO
  obtain ⟨H1, h1⟩ := pot (F16.Glue.coxeterGraph_isAcyclic cs) hM.2 (fun i j => (Fintype.card (i ⟶ j) : ℤ) - Fintype.card (j ⟶ i)) (fun i j => by ring)
  obtain ⟨r⟩ := hM.1
  let H : B → ℤ := fun i => H1 i - H1 r + if χ.colour r = true then 1 else 0
  have h2 : ∀ i j, (coxeterGraph M).Adj i j → H j - H i = (Fintype.card (i ⟶ j) : ℤ) - Fintype.card (j ⟶ i) := fun i j h => by rw [← h1 i j h]; dsimp only [H]; ring
  have h3 : ∀ i j, M i j = 3 → (Fintype.card (i ⟶ j) = 1 ∧ Fintype.card (j ⟶ i) = 0 ∧ H j = H i + 1) ∨ (Fintype.card (i ⟶ j) = 0 ∧ Fintype.card (j ⟶ i) = 1 ∧ H j = H i - 1) := fun i j h => by
    have a := h2 i j (adj_of h); have b := hO i j; rw [if_pos h] at b; omega
  have hp : ∀ i, IsPl χ (H i, i) := by
    intro i
    obtain ⟨p⟩ := hM.2.preconnected r i
    have base : IsPl χ (H r, r) := by
      by_cases h : χ.colour r = true
      · have e : H r = 1 := by dsimp only [H]; rw [if_pos h]; ring
        unfold IsPl; simp [e, h]
      · have e : H r = 0 := by dsimp only [H]; rw [if_neg h]; ring
        unfold IsPl; simp [e, h]
    clear_value H
    induction p with
    | nil => exact base
    | @cons u v w h p ih =>
      refine ih ?_
      have h4 := nb_place χ hB base (adj3 hB h)
      rcases h3 u v (adj3 hB h) with ⟨-, -, h5⟩ | ⟨-, -, h5⟩
      · rw [h5]; exact h4
      · unfold IsPl at h4 ⊢; dsimp only at h4 ⊢; rw [h4, h5]; congr 1; rw [eq_iff_iff]; omega
  obtain ⟨h4, h5⟩ := ht_pf hM χ hst hB hm2 H hp fun i j h => by rcases h3 i j h with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> omega
  refine ⟨_, _, h4, fun i j hij => ?_⟩
  have h6 := h5 i j hij
  by_cases h : M i j = 3
  · rw [if_pos h] at h6
    rcases h3 i j h with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [if_neg (by omega)] at h6; rw [a, b]; simpa using h6
    · rw [if_pos (by omega)] at h6; rw [a, b]; simpa using h6
  · rw [if_neg h] at h6
    have := hO i j; rw [if_neg h] at this
    rw [show Fintype.card (i ⟶ j) = 0 by omega, show Fintype.card (j ⟶ i) = 0 by omega]; simpa using h6

end A

theorem unitProof_COLSTART : UNIT_COLSTART := by
  intro B W _ _ _ _ M cs hM χ m hm2 st hst
  exact ⟨last_pf hM χ hst hm2, fun hB => ⟨ht_pf hM χ hst hB hm2, or_pf hM χ hst hB hm2⟩⟩

end OBSTART
