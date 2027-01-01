/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.VecAgree

@[expose] public section

/-!
# Percolation: a closed set of m-clusters that holds the belts and the joints holds all

HAND PROOF. An `m`-cluster is a set of places `(t, i)` (time and node) that is stable under a shift of the time; `L` is the length of one period (`Lp χ m`), and a window `[s, s + L - 1]` contains one lift of each label. `Nxt N b b'` says that `b'` is the next complement of `N` after `b`.
(1) `flips`: each label of each `m`-cluster has exactly one next and exactly one previous flip. The cluster is read, through one window, as a cluster of the level `m + 1` (`Lf`, `lf_iff`), where the theorem `unitProof_FIVEFLIPS1` gives the neighbours; the flip stays in the window, so it is a flip of the level `m` (`nxt_of`). The uniqueness follows because no
other complement lies between `b` and `b'`.
(2) `core`: if all other labels have lifts between the times of `p` and of its next complement `q`, then `q` is `p` moved by two times. The vector `l_q` and the vector of the moved place have the same products with the roots of the cluster, by the compatibility relations; these roots span, so the vectors are equal (`ext_d`), and the times are near enough to give
equal places (`same`).
(3) `lemmaP`: let the lifts be in `[s, e]`, `3 ≤ e - s < L`. The next flip of a label at the time `s` and the previous flip of a label at the time `e` go strictly inside `(s, e)`. Otherwise (2) applies and gives a flip by two times, which is inside, as `e - s ≥ 3`.
(4) `joint_cl`, `joint_of`: for a set `J` of nodes the joint has the places of the time `s + 1`, and for the other colour the time `s`, or `s + 2` for the nodes in `J`. All brackets between these places are `0`, so it is an `m`-cluster. Conversely a cluster with all lifts in `[s, s + 2]` has at most one of `(s, i)`, `(s + 2, i)`, because their bracket is `-1`; so it is
contained in a joint, and it is the joint by the number of the places.
(5) `percs`: let `K` hold the joints and be closed under the rule: `C ∈ K` if the next flip of a label at the first time and the previous flip of a label at the last time of a window are in `K`. Induction on the length `d` of the window, then on the number of the lifts at its two ends. If `d ≤ 2`, `C` is a joint by (4). If one end has no lift, the window becomes shorter. Otherwise by (3)
the two flips move an end label strictly inside, so both flipped clusters have fewer lifts at the ends (`en_lt`) and are in `K`; so `C ∈ K`.
(6) `percs_all`: a window of length `L - 1` contains lifts of all labels, so (5) gives each cluster. `perc_all`: the weaker rule with two different labels `a`, `b` and any two other clusters in `K` implies the rule in (5), because a flipped cluster is different from `C` (`add_ne`).

FIDELITY. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

section

namespace PERC

open F1 F16 FUSSPL VIII11M FIVEFLIPS

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `N` is the set of the lifts of `n - 1` labels, `b` and `b'` are places. **`b'` is the next complement of `N` after `b`** (and `b` is the previous one before `b'`): `N + b` and `N + b'` are `m`-clusters,
`t_b + 2 ≤ t_b' ≤ t_b + h`, `⟨d_b, l_b'⟩ = -1`, there is no other complement at a time from `t_b` to `t_b'`, and `d_b + d_b' = ∑ κ_e d_e`, `l_b + l_b' = ∑ κ_e l_e` with `κ_e ≥ 0`, over places `e` of `N` strictly between. -/
structure Nxt (χ : Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b b' : ℤ × B) : Prop where
  pl : IsPl χ b
  pl' : IsPl χ b'
  cl : IsCl χ st m (Add χ st m N b)
  cl' : IsCl χ st m (Add χ st m N b')
  lo : b.1 + 2 ≤ b'.1
  hi : b'.1 ≤ b.1 + χ.order
  brk : bk χ b b' = -1
  gap : ∀ q, IsPl χ q → IsCl χ st m (Add χ st m N q) → b.1 ≤ q.1 → q.1 ≤ b'.1 → q = b ∨ q = b'
  rel : ∃ κ : (ℤ × B) →₀ ℝ, (∀ e ∈ κ.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < b'.1) ∧ (∀ e, 0 ≤ κ e) ∧
    dv χ b + dv χ b' = (κ.sum fun e r => r • dv χ e) ∧ lv χ b + lv χ b' = κ.sum fun e r => r • lv χ e

/-- each label of `C` has a lift at a time in `[s, e]` -/
def InWin (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (s e : ℤ) : Prop := ∀ x ∈ C, ∃ y, SL χ st m x y ∧ s ≤ y.1 ∧ y.1 ≤ e

/-- **the belt cluster at the time `s` with the places of the nodes in `J` moved up**: all lifts of the places `(s + 1, i)`; `(s, i)`, `i` not in `J`; `(s + 2, i)`, `i` in `J`. (A place `(t, i)` has the colour of `i` equal to
the parity of `t`, so each node is used once.) `J = ∅` is the belt cluster of the times `s`, `s + 1`; the full `J` is the next belt cluster; the others are the JOINTS. -/
def Joint (χ : Bicolouring cs) (st : B → B) (m : ℕ) (s : ℤ) (J : Set B) : Set (ℤ × B) :=
  {x | ∃ y, IsPl χ y ∧ (y.1 = s + 1 ∨ y.1 = s ∧ y.2 ∉ J ∨ y.1 = s + 2 ∧ y.2 ∈ J) ∧ SL χ st m y x}

end Defs

section Stmt

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ)

/-- each label of each `m`-cluster has exactly one next and exactly one previous flip -/
def FLIPS : Prop := ∀ C, IsCl χ st m C → ∀ b ∈ C, (∃! b', Nxt χ st m (Rem χ st m C b) b b') ∧ ∃! b₀, Nxt χ st m (Rem χ st m C b) b₀ b

/-- the belt clusters and the joints are `m`-clusters, and they are the `m`-clusters with a lift of each label at three times `s, s + 1, s + 2` -/
def JOINTS : Prop := (∀ s J, IsCl χ st m (Joint χ st m s J)) ∧ ∀ C, IsCl χ st m C → ∀ s, InWin χ st m C s (s + 2) → ∃ J, C = Joint χ st m s J

/-- **LEMMA P.** `C` is an `m`-cluster with a lift of each label at a time in `[s, e]`, `3 ≤ e - s < L`. The next flip of a label at the time `s` and the previous flip of a label at the time `e` go to a time strictly between `s` and `e`. -/
def LEMMAP : Prop := ∀ C, IsCl χ st m C → ∀ s e : ℤ, s + 3 ≤ e → e < s + Lp χ m → InWin χ st m C s e →
  (∀ a ∈ C, a.1 = s → ∀ a', Nxt χ st m (Rem χ st m C a) a a' → s < a'.1 ∧ a'.1 < e) ∧
  ∀ b ∈ C, b.1 = e → ∀ b', Nxt χ st m (Rem χ st m C b) b' b → s < b'.1 ∧ b'.1 < e

/-- **THEOREM P (percolation), the strong form.** A set `K` of `m`-clusters that holds the belt clusters and the joints, and that holds each `m`-cluster `C` for which there are a window `[s, e]`, `3 ≤ e - s < L`, with a lift of each label,
a label `a` at the time `s` with its NEXT flip in `K`, and a label `b` at the time `e` with its PREVIOUS flip in `K`, holds every `m`-cluster. -/
def THMPS : Prop := ∀ K : Set (Set (ℤ × B)), (∀ s J, Joint χ st m s J ∈ K) →
  (∀ C, IsCl χ st m C → ∀ a ∈ C, ∀ b ∈ C, ∀ a' b', ¬ SL χ st m a b → a.1 + 3 ≤ b.1 → b.1 < a.1 + Lp χ m → InWin χ st m C a.1 b.1 →
    Nxt χ st m (Rem χ st m C a) a a' → Nxt χ st m (Rem χ st m C b) b' b → a.1 < a'.1 ∧ a'.1 < b.1 → a.1 < b'.1 ∧ b'.1 < b.1 →
    Add χ st m (Rem χ st m C a) a' ∈ K → Add χ st m (Rem χ st m C b) b' ∈ K → C ∈ K) →
  ∀ C, IsCl χ st m C → C ∈ K

/-- **THEOREM P (percolation).** A set `K` of `m`-clusters that holds the belt clusters and the joints, and that holds each `m`-cluster `C` with two DIFFERENT labels `a`, `b` such that some `m`-cluster `D ≠ C` in `K` has all labels of `C` but `a`,
and some `m`-cluster `D' ≠ C` in `K` has all labels of `C` but `b`, holds every `m`-cluster. -/
def THMP : Prop := ∀ K : Set (Set (ℤ × B)), (∀ s J, Joint χ st m s J ∈ K) →
  (∀ C, IsCl χ st m C → ∀ a ∈ C, ∀ b ∈ C, ¬ SL χ st m a b → ∀ D ∈ K, ∀ D' ∈ K, IsCl χ st m D → IsCl χ st m D' → D ≠ C → D' ≠ C → Rem χ st m C a ⊆ D → Rem χ st m C b ⊆ D' → C ∈ K) →
  ∀ C, IsCl χ st m C → C ∈ K

end Stmt

def UNIT_PERC : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∃! st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
      FLIPS cs χ st m ∧ JOINTS cs χ st m ∧ LEMMAP cs χ st m ∧ THMPS cs χ st m ∧ THMP cs χ st m

end PERC

end

section

namespace PERC

open F1 F16 FUSSPL VIII11M FIVEFLIPS

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C : Set (ℤ × B)}

include hM in
theorem two_h : (2 : ℤ) ≤ χ.order := by exact_mod_cast SGINST.two_le_order cs χ hM

include hM hm in
theorem LL_ge : (χ.order : ℤ) + 2 ≤ LL := by
  have := two_h hM χ
  have h : (1 : ℤ) ≤ m := by exact_mod_cast hm
  unfold Lp; nlinarith

/-- the window of `C` with `b` taken out and `q` put in -/
noncomputable def Ex (χ : Bicolouring cs) (m : ℕ) (C : Set (ℤ × B)) (s : ℤ) (b q : ℤ × B) : Finset (ℤ × B) := insert q ((Wn χ m C s).erase b)

include hM in
theorem rem_win {s : ℤ} {b x : ℤ × B} (hb : b ∈ Wn χ m C s) (hx : x ∈ Wn χ m C s) : x ∈ Rem χ st m C b ↔ x ≠ b := by
  have h1 := (mem_Wn χ).1 hb
  have h2 := (mem_Wn χ).1 hx
  refine ⟨?_, fun h => ⟨h2.1, fun h3 => h (win_ne hM χ h1.2 h2.2 h3).symm⟩⟩
  rintro h rfl
  exact h.2 (SL_refl χ x)

include hM in
theorem wn_add {s : ℤ} {b q : ℤ × B} (hb : b ∈ Wn χ m C s) (hq : s ≤ q.1 ∧ q.1 ≤ s + LL - 1) : Wn χ m (Add χ st m (Rem χ st m C b) q) s = Ex χ m C s b q := by
  ext x
  unfold Ex
  rw [Finset.mem_insert, Finset.mem_erase, mem_Wn]
  constructor
  · rintro ⟨h | h, h2⟩
    · have h3 : x ∈ Wn χ m C s := (mem_Wn χ).2 ⟨h.1, h2⟩
      exact Or.inr ⟨(rem_win (st := st) hM χ hb h3).1 h, h3⟩
    · exact Or.inl (win_ne hM χ hq h2 h).symm
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨mem_add χ x, hq⟩
    · exact ⟨Or.inl ((rem_win (st := st) hM χ hb h2).2 h1), ((mem_Wn χ).1 h2).2⟩

include hM hst in
theorem add_orb (hC : IsPC χ st m C) {s : ℤ} {b q : ℤ × B} (hb : b ∈ Wn χ m C s) : Add χ st m (Rem χ st m C b) q = orb χ st m (Ex χ m C s b q) := by
  ext x
  constructor
  · rintro (h | h)
    · obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) s x
      have h1 := (rem_pc hM χ hst hC b).sh x h k
      have h2 : shk χ st m k x ∈ Wn χ m C s := (mem_Wn χ).2 ⟨h1.1, hk⟩
      exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨(rem_win (st := st) hM χ hb h2).1 h1, h2⟩), SL_symm hM χ hst ⟨k, rfl⟩⟩
    · exact ⟨q, Finset.mem_insert_self _ _, h⟩
  · rintro ⟨z, hz, h⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Or.inr h
    · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hz
      obtain ⟨k, rfl⟩ := h
      exact Or.inl ((rem_pc hM χ hst hC b).sh z ((rem_win (st := st) hM χ hb h2).2 h1) k)

include hM hm hst in
/-- `C - b + q` is a cluster if and only if its window is compatible and has `n` places -/
theorem cl_iff (hC : IsPC χ st m C) {s : ℤ} {b q : ℤ × B} (hb : b ∈ Wn χ m C s) (hq : s ≤ q.1 ∧ q.1 ≤ s + LL - 1) :
    IsCl χ st m (Add χ st m (Rem χ st m C b) q) ↔ Cmp χ m s (Ex χ m C s b q) ∧ (Ex χ m C s b q).card = Fintype.card B := by
  constructor
  · intro h
    rw [← wn_add (st := st) hM χ hb hq]
    exact ⟨Wn_Cmp hM χ h.1 s, cl_card hM χ hm hst h s⟩
  · rintro ⟨h1, h2⟩
    rw [add_orb hM χ hst hC hb]
    exact cl_of_card hM χ hm hst (orb_PC hM χ hm hst h1) s (by rw [Wn_orb hM χ hm hst h1]; exact h2)

/-- the compatibility in a window does not contain the level -/
theorem cmp_lev {m k : ℕ} {s s' : ℤ} {Z : Finset (ℤ × B)} (h : Cmp χ m s Z) (hZ : ∀ x ∈ Z, s' ≤ x.1 ∧ x.1 ≤ s' + Lp χ k - 1) : Cmp χ k s' Z :=
  (Cmp_def χ).2 ⟨fun x hx => ⟨(((Cmp_def χ).1 h).1 x hx).1, hZ x hx⟩, ((Cmp_def χ).1 h).2⟩

include hM in
theorem LL_mono {m k : ℕ} (h : m ≤ k) : Lp χ m ≤ Lp χ k := by
  have := two_h hM χ
  have h : (m : ℤ) ≤ k := by exact_mod_cast h
  unfold Lp; nlinarith

/-- the cluster of the level `m + 1` with the window of `C` -/
noncomputable def Lf (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (s : ℤ) : Set (ℤ × B) := orb χ st (m + 1) (Wn χ m C s)

include hM hm hst in
theorem lf_cmp (hC : IsCl χ st m C) (s : ℤ) : Cmp χ (m + 1) s (Wn χ m C s) :=
  cmp_lev χ (Wn_Cmp hM χ hC.1 s) fun x hx => by have h := ((mem_Wn χ).1 hx).2; have := LL_mono hM χ (show m ≤ m + 1 by omega); omega

include hM hm hst in
theorem lf_wn (hC : IsCl χ st m C) (s : ℤ) : Wn χ (m + 1) (Lf χ st m C s) s = Wn χ m C s := Wn_orb hM χ (Nat.le_add_left 1 m) hst (lf_cmp hM χ hm hst hC s)

include hM hm hst in
theorem lf_cl (hC : IsCl χ st m C) (s : ℤ) : IsCl χ st (m + 1) (Lf χ st m C s) :=
  cl_of_card hM χ (Nat.le_add_left 1 m) hst (orb_PC hM χ (Nat.le_add_left 1 m) hst (lf_cmp hM χ hm hst hC s)) s ((congrArg Finset.card (lf_wn hM χ hm hst hC s)).trans (cl_card hM χ hm hst hC s))

include hM hm hst in
/-- in a window of the level `m` the complements of the level `m` and of the level `m + 1` are the same places -/
theorem lf_iff (hC : IsCl χ st m C) {s : ℤ} {b q : ℤ × B} (hb : b ∈ Wn χ m C s) (hq : s ≤ q.1 ∧ q.1 ≤ s + LL - 1) :
    IsCl χ st m (Add χ st m (Rem χ st m C b) q) ↔ IsCl χ st (m + 1) (Add χ st (m + 1) (Rem χ st (m + 1) (Lf χ st m C s) b) q) := by
  have hl := LL_mono hM χ (show m ≤ m + 1 by omega)
  have hw := lf_wn hM χ hm hst hC s
  have e : Ex χ (m + 1) (Lf χ st m C s) s b q = Ex χ m C s b q := by unfold Ex; rw [hw]
  rw [cl_iff hM χ hm hst hC.1 hb hq, cl_iff hM χ (Nat.le_add_left 1 m) hst (lf_cl hM χ hm hst hC s).1 (by rw [hw]; exact hb) ⟨hq.1, by omega⟩, e]
  have hr : ∀ x ∈ Ex χ m C s b q, s ≤ x.1 ∧ x.1 ≤ s + LL - 1 := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hq
    · exact ((mem_Wn χ).1 (Finset.mem_erase.1 hx).2).2
  exact and_congr_left fun _ => ⟨fun h => cmp_lev χ h fun x hx => ⟨(hr x hx).1, by have := (hr x hx).2; omega⟩, fun h => cmp_lev χ h hr⟩

include hM hm hst in
/-- a next complement of the level `m + 1` in a window of the level `m` is one of the level `m` -/
theorem nxt_of (hC : IsCl χ st m C) {s : ℤ} {b p q : ℤ × B} (hb : b ∈ Wn χ m C s) (hp : s ≤ p.1) (hq : q.1 ≤ s + LL - 1) {c : ℝ} {g : (ℤ × B) →₀ ℝ}
    (h : IsNext χ st (m + 1) (Rem χ st (m + 1) (Lf χ st m C s) b) p q c g)
    (h1 : ∀ r, VIII11C.Cpl χ (VIII11J.om M) st (m + 1) (Rem χ st (m + 1) (Lf χ st m C s) b) r → p.1 ≤ r.1 → r.1 ≤ q.1 → r = p ∨ r = q)
    (h2 : c = 1 ∧ dv χ p + dv χ q = g.sum fun e r => r • dv χ e) (h3 : ∀ e, 0 ≤ g e) : Nxt χ st m (Rem χ st m C b) p q := by
  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hl := LL_mono hM χ (show m ≤ m + 1 by omega)
  have hL := lf_cl hM χ hm hst hC s
  have hw := lf_wn hM χ hm hst hC s
  obtain ⟨p1, p2⟩ := (cpl_iff hM χ hm1 hst _ _).1 h.cpl
  obtain ⟨q1, q2⟩ := (cpl_iff hM χ hm1 hst _ _).1 h.cpl₁
  have hlo := h.lo
  have hsup : ∀ e ∈ g.support, e ∈ Rem χ st m C b ∧ p.1 < e.1 ∧ e.1 < q.1 := fun e he => by
    obtain ⟨x1, x2, x3⟩ := h.sup e he
    have h4 : e ∈ Wn χ m C s := by rw [← hw]; exact (mem_Wn χ).2 ⟨x1.1, by omega, by omega⟩
    exact ⟨(rem_win hM χ hb h4).2 fun e' => x1.2 (by rw [e']; exact SL_refl χ b), x2, x3⟩
  refine ⟨p1, q1, (lf_iff hM χ hm hst hC hb ⟨hp, by omega⟩).2 p2, (lf_iff hM χ hm hst hC hb ⟨by omega, hq⟩).2 q2, hlo, h.hi, by have := h.brk; rw [h2.1] at this; simpa using this, ?_, g, hsup, h3, h2.2, ?_⟩
  · intro r r1 r2 r3 r4
    exact h1 r ((cpl_iff hM χ hm1 hst _ _).2 ⟨r1, (lf_iff hM χ hm hst hC hb ⟨by omega, by omega⟩).1 r2⟩) r3 r4
  · refine gam_inj hM χ hm hst (cs := cs) ?_
    have e1 : (g.sum fun e r => r • lv χ e) - ρ cs gg (g.sum fun e r => r • lv χ e) = g.sum fun e r => r • dv χ e := by
      unfold Finsupp.sum
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e he => by rw [map_smul, ← smul_sub, ← dl hM χ (hC.1.pl e (hsup e he).1.1)]
    rw [e1, map_add, add_sub_add_comm, ← dl hM χ p1, ← dl hM χ q1, h2.2]

include hM hm hst in
theorem flips (hC : IsCl χ st m C) {b : ℤ × B} (hb : b ∈ C) : (∃! b', Nxt χ st m (Rem χ st m C b) b b') ∧ ∃! b₀, Nxt χ st m (Rem χ st m C b) b₀ b := by
  have hL := LL_ge hM χ hm
  have hh := two_h hM χ
  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have F : ∀ s, b ∈ Wn χ m C s → _ := fun s hs => (unitProof_FIVEFLIPS1 cs hM χ (m + 1) (by omega)).2 st hst (Lf χ st m C s) (lf_cl hM χ hm hst hC s) b
    (((mem_Wn χ).1 (by rw [lf_wn hM χ hm hst hC s]; exact hs)).1)
  constructor
  · have hs : b ∈ Wn χ m C b.1 := (mem_Wn χ).2 ⟨hb, le_rfl, by omega⟩
    obtain ⟨⟨b₁, c, g, h⟩, -, h2⟩ := F b.1 hs
    obtain ⟨h3, h4, h5⟩ := h2 b₁ c g h
    have h6 := nxt_of hM χ hm hst hC hs le_rfl (by have := h.hi; omega) h h3 h4 h5
    refine ⟨b₁, h6, fun y hy => ?_⟩
    have a1 := h6.lo; have a2 := hy.lo
    rcases le_total y.1 b₁.1 with h7 | h7
    · exact (h6.gap y hy.pl' hy.cl' (by omega) h7).resolve_left fun e => by rw [e] at a2; omega
    · exact ((hy.gap b₁ h6.pl' h6.cl' (by omega) h7).resolve_left fun e => by rw [e] at a1; omega).symm
  · have hs : b ∈ Wn χ m C (b.1 - LL + 1) := (mem_Wn χ).2 ⟨hb, by omega, by omega⟩
    obtain ⟨-, ⟨b₀, c, g, h⟩, -⟩ := F _ hs
    have hK := lf_cl hM χ hm hst hC (b.1 - LL + 1)
    have hbK : b ∈ Lf χ st m C (b.1 - LL + 1) := ((mem_Wn χ).1 (by rw [lf_wn hM χ hm hst hC]; exact hs)).1
    have h0 := ((cpl_iff hM χ hm1 hst _ _).1 h.cpl).2
    have hn := nin hM χ hst hK.1 hbK h0
    have e : Rem χ st (m + 1) (Add χ st (m + 1) (Rem χ st (m + 1) (Lf χ st m C (b.1 - LL + 1)) b) b₀) b₀ = Rem χ st (m + 1) (Lf χ st m C (b.1 - LL + 1)) b := by
      ext x; constructor
      · rintro ⟨h1 | h1, h2⟩; exacts [h1, absurd h1 h2]
      · refine fun h1 => ⟨Or.inl h1, fun h2 => hn ?_⟩
        obtain ⟨k, rfl⟩ := SL_symm hM χ hst h2
        exact (rem_pc hM χ hst hK.1 b).sh x h1 k
    have h2 := ((unitProof_FIVEFLIPS1 cs hM χ (m + 1) (by omega)).2 st hst _ h0 b₀ (mem_add χ b₀)).2.2 b c g (by rw [e]; exact h)
    rw [e] at h2
    obtain ⟨h3, h4, h5⟩ := h2
    have h6 := nxt_of hM χ hm hst hC hs (by have := h.hi; omega) (by omega) h h3 h4 h5
    refine ⟨b₀, h6, fun y hy => ?_⟩
    have a1 := h6.lo; have a2 := hy.lo
    rcases le_total y.1 b₀.1 with h7 | h7
    · exact ((hy.gap b₀ h6.pl h6.cl h7 (by omega)).resolve_right fun e => by rw [e] at a1; omega).symm
    · exact (h6.gap y hy.pl hy.cl h7 (by omega)).resolve_right fun e => by rw [e] at a2; omega

theorem lv2 (x : ℤ × B) : lv χ (x.1 + 2, x.2) = ρ cs gg (lv χ x) := by
  have h : Fw χ (x.1 + 2) = gg * Fw χ x.1 := by
    unfold Fw
    rw [show (x.1 + 2) / 2 = 1 + x.1 / 2 by omega, show (x.1 + 2) % 2 = x.1 % 2 by omega, zpow_one_add, mul_assoc]
  unfold lv
  dsimp only
  rw [h, rho_mul]

theorem pl2 {x : ℤ × B} (hx : IsPl χ x) : IsPl χ (x.1 + 2, x.2) := by
  unfold IsPl at hx ⊢
  dsimp only
  rw [show (x.1 + 2) % 2 = x.1 % 2 by omega]; exact hx

include hM in
/-- places with one vector `l` in `h + 2` successive times are equal -/
theorem same {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (h : lv χ x = lv χ y) (h0 : x.1 ≤ y.1) (h1 : y.1 ≤ x.1 + χ.order + 1) : x = y := by
  have h2 : bk χ x y = 1 := by
    have := e1 hM χ (x := x) (y := x) rfl
    rw [ite_eq_left rfl] at this
    unfold bk at this ⊢
    rw [← h]; exact this
  rcases eq_or_lt_of_le h0 with h3 | h3
  · by_contra hne
    have := e1 hM χ (x := y) (y := x) h3.symm
    rw [ite_eq_right hne, h2] at this; norm_num at this
  · have := bk_np hM χ hx hy (by omega) (by omega)
    rw [h2] at this; norm_num at this

include hM hst hm in
/-- two vectors with the same products with the roots of one window are equal -/
theorem ext_d (hC : IsCl χ st m C) (s : ℤ) {u v : V} (h : ∀ x ∈ Wn χ m C s, ip M (dv χ x) u = ip M (dv χ x) v) : u = v := by
  have key : ∀ w, ip M w u = ip M w v := fun w => by
    obtain ⟨c, hc⟩ := d_span hM χ hm hst hC s w
    rw [hc, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun x hx => by rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h x hx]
  refine ip_ext cs fun w => ?_
  rw [ip_symm, key, ip_symm]

include hM hst hm in
/-- **the core.** If all other labels have their lifts between the times of `a` and of `a'`, the next complement `a'` is `a` moved by two times -/
theorem core (hC : IsCl χ st m C) {s : ℤ} {b p q : ℤ × B} (hb : b ∈ Wn χ m C s) (h : Nxt χ st m (Rem χ st m C b) p q) (hpq : b = p ∨ b = q)
    (h0 : ∀ x ∈ Wn χ m C s, x ≠ b → p.1 ≤ x.1 ∧ x.1 ≤ q.1) : q = (p.1 + 2, p.2) := by
  have hL := LL_ge hM χ hm
  have hbC := ((mem_Wn χ).1 hb).1
  have hlo := h.lo
  have hhi := h.hi
  have np := nin hM χ hst hC.1 hbC h.cl
  have nq := nin hM χ hst hC.1 hbC h.cl'
  have key : lv χ q = lv χ (p.1 + 2, p.2) := by
    refine ext_d hM χ hm hst hC s fun x hx => ?_
    rw [lv2]
    by_cases hxb : x = b
    · subst hxb
      rcases hpq with rfl | rfl
      · rw [e3 hM χ h.pl h.pl, e1 hM χ rfl, ite_eq_left rfl]; exact h.brk
      · rw [e3 hM χ h.pl h.pl', h.brk, neg_neg]
        exact (e1 hM χ rfl).trans (ite_eq_left rfl)
    · have hxN := (rem_win (st := st) hM χ hb hx).2 hxb
      obtain ⟨h1, h2⟩ := h0 x hx hxb
      rw [e3 hM χ h.pl (hC.1.pl x ((mem_Wn χ).1 hx).1), cp0 hM χ h.cl.1 (Or.inl hxN) (mem_add χ p) (fun e => np (e ▸ hxN)) (by omega) (by omega), neg_zero]
      exact cp0 hM χ h.cl'.1 (mem_add χ q) (Or.inl hxN) (fun e => nq (e ▸ hxN)) (by omega) (by omega)
  exact (same hM χ (pl2 χ h.pl) h.pl' key.symm hlo (by dsimp only; omega)).symm

include hM hst in
theorem win_le (hC : IsPC χ st m C) {s e : ℤ} (h : InWin χ st m C s e) (he : e < s + LL) : ∀ x ∈ Wn χ m C s, x.1 ≤ e := fun x hx => by
  have h1 := (mem_Wn χ).1 hx
  obtain ⟨y, h2, h3, h4⟩ := h x h1.1
  rw [win_ne hM χ h1.2 ⟨h3, by omega⟩ h2]; exact h4

include hM hst hm in
theorem lemmaP (hC : IsCl χ st m C) {s e : ℤ} (h3 : s + 3 ≤ e) (he : e < s + LL) (hw : InWin χ st m C s e) :
    (∀ a ∈ C, a.1 = s → ∀ a', Nxt χ st m (Rem χ st m C a) a a' → s < a'.1 ∧ a'.1 < e) ∧
    ∀ b ∈ C, b.1 = e → ∀ b', Nxt χ st m (Rem χ st m C b) b' b → s < b'.1 ∧ b'.1 < e := by
  have h1 := win_le hM χ hst hC.1 hw he
  constructor
  · rintro a ha rfl a' h
    have hlo := h.lo
    refine ⟨by omega, ?_⟩
    by_contra h2
    have h4 := core hM χ hm hst hC (s := a.1) ((mem_Wn χ).2 ⟨ha, le_rfl, by omega⟩) h (Or.inl rfl) fun x hx _ => ⟨((mem_Wn χ).1 hx).2.1, by have := h1 x hx; omega⟩
    rw [h4] at h2; dsimp only at h2; omega
  · rintro b hb rfl b' h
    have hlo := h.lo
    refine ⟨?_, by omega⟩
    by_contra h2
    have h4 := core hM χ hm hst hC (s := s) ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩) h (Or.inr rfl) fun x hx _ => ⟨by have := ((mem_Wn χ).1 hx).2.1; omega, h1 x hx⟩
    have h5 := congrArg Prod.fst h4
    dsimp only at h5; omega

/-- the place of the node `i` in the joint -/
noncomputable def jp (χ : Bicolouring cs) (s : ℤ) (J : Set B) (i : B) : ℤ × B := if χ.colour i = decide ((s + 1) % 2 = 1) then (s + 1, i) else if i ∈ J then (s + 2, i) else (s, i)

theorem jp_snd (s : ℤ) (J : Set B) (i : B) : (jp χ s J i).2 = i := by unfold jp; split_ifs <;> rfl

theorem jp_iff (s : ℤ) (J : Set B) (y : ℤ × B) : (IsPl χ y ∧ (y.1 = s + 1 ∨ y.1 = s ∧ y.2 ∉ J ∨ y.1 = s + 2 ∧ y.2 ∈ J)) ↔ y = jp χ s J y.2 := by
  obtain ⟨t, i⟩ := y
  unfold IsPl jp
  dsimp only
  rcases Int.emod_two_eq_zero_or_one s with hs | hs
  · have a1 : (s + 1) % 2 = 1 := by omega
    have a2 : (s + 2) % 2 = 0 := by omega
    constructor
    · rintro ⟨h1, rfl | ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ <;> simp_all
    · intro h
      by_cases h1 : χ.colour i = decide ((s + 1) % 2 = 1)
      · rw [ite_eq_left h1] at h
        obtain rfl : t = s + 1 := congrArg Prod.fst h
        exact ⟨h1, Or.inl rfl⟩
      · rw [ite_eq_right h1] at h
        have h1' : χ.colour i = decide (s % 2 = 1) := by rw [a1] at h1; rw [hs]; simpa using h1
        split_ifs at h with h2
        · obtain rfl : t = s + 2 := congrArg Prod.fst h
          exact ⟨by rw [h1', hs, a2], Or.inr (Or.inr ⟨rfl, h2⟩)⟩
        · obtain rfl : t = s := congrArg Prod.fst h
          exact ⟨h1', Or.inr (Or.inl ⟨rfl, h2⟩)⟩
  · have a1 : (s + 1) % 2 = 0 := by omega
    have a2 : (s + 2) % 2 = 1 := by omega
    constructor
    · rintro ⟨h1, rfl | ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ <;> simp_all
    · intro h
      by_cases h1 : χ.colour i = decide ((s + 1) % 2 = 1)
      · rw [ite_eq_left h1] at h
        obtain rfl : t = s + 1 := congrArg Prod.fst h
        exact ⟨h1, Or.inl rfl⟩
      · rw [ite_eq_right h1] at h
        have h1' : χ.colour i = decide (s % 2 = 1) := by rw [a1] at h1; rw [hs]; simpa using h1
        split_ifs at h with h2
        · obtain rfl : t = s + 2 := congrArg Prod.fst h
          exact ⟨by rw [h1', hs, a2], Or.inr (Or.inr ⟨rfl, h2⟩)⟩
        · obtain rfl : t = s := congrArg Prod.fst h
          exact ⟨h1', Or.inr (Or.inl ⟨rfl, h2⟩)⟩

theorem joint_orb (s : ℤ) (J : Set B) : Joint χ st m s J = orb χ st m (Finset.univ.image (jp χ s J)) := by
  ext x
  constructor
  · rintro ⟨y, h1, h2, h3⟩
    exact ⟨y, by rw [(jp_iff χ s J y).1 ⟨h1, h2⟩]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), h3⟩
  · rintro ⟨y, h1, h2⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    have := (jp_iff χ s J (jp χ s J i)).2 (by rw [jp_snd])
    exact ⟨_, this.1, this.2, h2⟩

include hM in
theorem bk_step {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (h : y.1 - x.1 = 1) : bk χ x y = 0 := by
  have h := FANPLACE.n3 cs χ hM (VIII11J.om_fw (cs := cs)) (x := x) (y := y) hx hy (Or.inl h)
  rwa [VIII11J.dd_dv, VIII11J.ll_lv] at h

include hM in
theorem bk_two {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (h : y.1 = x.1 + 2) : bk χ x y = if x.2 = y.2 then -1 else 0 := by
  have hz : IsPl χ (x.1, y.2) := by
    unfold IsPl at hy ⊢; dsimp only; rw [hy, h, show (x.1 + 2) % 2 = x.1 % 2 by omega]
  have e : y = ((x.1, y.2).1 + 2, (x.1, y.2).2) := Prod.ext h rfl
  have h1 : bk χ x y = -bk χ (x.1, y.2) x := by
    rw [← e3 hM χ hz hx, ← lv2 χ (x.1, y.2), ← e]; rfl
  rw [h1, e1 hM χ (x := x) (y := (x.1, y.2)) rfl]
  by_cases h2 : x.2 = y.2
  · rw [ite_eq_left h2, ite_eq_left (show ((x.1, y.2) : ℤ × B) = x from Prod.ext rfl h2.symm)]
  · rw [ite_eq_right h2, ite_eq_right (show ¬ ((x.1, y.2) : ℤ × B) = x from fun h3 => h2 (congrArg Prod.snd h3).symm), neg_zero]

theorem jp_cases (s : ℤ) (J : Set B) (i : B) : IsPl χ (jp χ s J i) ∧ s ≤ (jp χ s J i).1 ∧ (jp χ s J i).1 ≤ s + 2 := by
  have h := (jp_iff χ s J (jp χ s J i)).2 (by rw [jp_snd])
  refine ⟨h.1, ?_, ?_⟩ <;> rcases h.2 with h | h | h <;> omega

include hM hm in
theorem joint_cmp (s : ℤ) (J : Set B) : Cmp χ m s (Finset.univ.image (jp χ s J)) := by
  have hL := LL_ge hM χ hm
  have hh := two_h hM χ
  refine (Cmp_def χ).2 ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2, h3⟩ := jp_cases χ s J i
    exact ⟨h1, h2, by omega⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨h1, h2, h3⟩ := jp_cases χ s J i
    obtain ⟨h1', h2', h3'⟩ := jp_cases χ s J j
    have hij : i ≠ j := fun h => hne (by rw [h])
    rcases (show (jp χ s J i).1 = (jp χ s J j).1 ∨ (jp χ s J j).1 - (jp χ s J i).1 = 1 ∨ (jp χ s J j).1 = (jp χ s J i).1 + 2 by omega) with h | h | h
    · have := e1 hM χ (x := jp χ s J j) (y := jp χ s J i) h.symm
      rwa [ite_eq_right hne] at this
    · exact bk_step hM χ h1 h1' h
    · rw [bk_two hM χ h1 h1' h, jp_snd, jp_snd, ite_eq_right hij]

theorem joint_card (s : ℤ) (J : Set B) : (Finset.univ.image (jp χ s J)).card = Fintype.card B := by
  rw [Finset.card_image_of_injective _ fun i j h => by have := congrArg Prod.snd h; rwa [jp_snd, jp_snd] at this]; rfl

include hM hm hst in
theorem joint_cl (s : ℤ) (J : Set B) : IsCl χ st m (Joint χ st m s J) := by
  rw [joint_orb]
  have h := joint_cmp hM χ hm s J
  exact cl_of_card hM χ hm hst (orb_PC hM χ hm hst h) s (by rw [Wn_orb hM χ hm hst h]; exact joint_card χ s J)

include hM hm hst in
theorem joint_of (hC : IsCl χ st m C) {s : ℤ} (hw : InWin χ st m C s (s + 2)) : ∃ J, C = Joint χ st m s J := by
  have hL := LL_ge hM χ hm
  have hh := two_h hM χ
  have h1 := win_le hM χ hst hC.1 hw (by omega)
  have h2 := (Cmp_def χ).1 (Wn_Cmp hM χ hC.1 s)
  let J : Set B := {i | (s + 2, i) ∈ C}
  have hsub : Wn χ m C s ⊆ Finset.univ.image (jp χ s J) := by
    intro x hx
    have h3 := (mem_Wn χ).1 hx
    have h4 := h1 x hx
    have h5 := (h2.1 x hx).1
    refine Finset.mem_image.2 ⟨x.2, Finset.mem_univ _, ((jp_iff χ s J x).1 ⟨h5, ?_⟩).symm⟩
    rcases (show x.1 = s + 1 ∨ x.1 = s ∨ x.1 = s + 2 by omega) with h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨h, fun h6 => ?_⟩)
      have h7 : (s + 2, x.2) ∈ Wn χ m C s := (mem_Wn χ).2 ⟨h6, by dsimp only; omega, by dsimp only; omega⟩
      have h8 := h2.2 x hx _ h7 (fun e => by have := congrArg Prod.fst e; dsimp only at this; omega) (by dsimp only; omega)
      rw [bk_two hM χ h5 (h2.1 _ h7).1 (by dsimp only; omega), ite_eq_left rfl] at h8
      norm_num at h8
    · exact Or.inr (Or.inr ⟨h, by change (s + 2, x.2) ∈ C; rw [← h]; exact h3.1⟩)
  have h6 := Finset.eq_of_subset_of_card_le hsub (by rw [joint_card, cl_card hM χ hm hst hC s])
  exact ⟨J, by rw [joint_orb, ← h6, orb_Wn hM χ hst hC.1 s]⟩

include hM hst in
theorem win_shr (hC : IsPC χ st m C) {s e : ℤ} (h : ∀ x ∈ Wn χ m C s, x.1 ≤ e) (h0 : ∀ x ∈ Wn χ m C s, x.1 ≠ s) : ∀ x ∈ Wn χ m C (s + 1), x.1 ≤ e := fun x hx => by
  have hL := L_pos hM χ (m := m)
  obtain ⟨h1, h2, h3⟩ := (mem_Wn χ).1 hx
  rcases (show x.1 ≤ s + LL - 1 ∨ x.1 = s + LL by omega) with h4 | h4
  · exact h x ((mem_Wn χ).2 ⟨h1, by omega, h4⟩)
  · have h5 : (shk χ st m (-1) x).1 = s := by rw [sh_fst']; omega
    exact absurd h5 (h0 _ ((mem_Wn χ).2 ⟨hC.sh x h1 (-1), by omega, by omega⟩))

include hM hst in
theorem inwin_of (hC : IsPC χ st m C) {s e : ℤ} (h : ∀ x ∈ Wn χ m C s, x.1 ≤ e) : InWin χ st m C s e := fun x hx => by
  obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) s x
  exact ⟨_, ⟨k, rfl⟩, hk.1, h _ ((mem_Wn χ).2 ⟨hC.sh x hx k, hk⟩)⟩

/-- the number of the lifts at the two ends of the window -/
noncomputable def en (χ : Bicolouring cs) (m : ℕ) (C : Set (ℤ × B)) (s e : ℤ) : ℕ := ((Wn χ m C s).filter fun x => x.1 = s ∨ x.1 = e).card

include hM in
/-- a flip of an end label to a place strictly inside takes one lift away from the ends -/
theorem en_lt {s e : ℤ} {b q : ℤ × B} (hb : b ∈ Wn χ m C s) (hbe : b.1 = s ∨ b.1 = e) (hq : s < q.1 ∧ q.1 < e) (he : e < s + LL) :
    en χ m (Add χ st m (Rem χ st m C b) q) s e < en χ m C s e := by
  unfold en
  rw [wn_add hM χ hb ⟨by omega, by omega⟩]
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    rcases Finset.mem_insert.1 h1 with rfl | h1
    · omega
    · exact Finset.mem_filter.2 ⟨(Finset.mem_erase.1 h1).2, h2⟩
  · have h1 := (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hb, hbe⟩))).1
    rcases Finset.mem_insert.1 h1 with rfl | h1
    · omega
    · exact (Finset.mem_erase.1 h1).1 rfl

include hM hm hst in
theorem percs {K : Set (Set (ℤ × B))} (hJ : ∀ s J, Joint χ st m s J ∈ K)
    (hK : ∀ C, IsCl χ st m C → ∀ a ∈ C, ∀ b ∈ C, ∀ a' b', ¬ SL χ st m a b → a.1 + 3 ≤ b.1 → b.1 < a.1 + LL → InWin χ st m C a.1 b.1 →
      Nxt χ st m (Rem χ st m C a) a a' → Nxt χ st m (Rem χ st m C b) b' b → a.1 < a'.1 ∧ a'.1 < b.1 → a.1 < b'.1 ∧ b'.1 < b.1 →
      Add χ st m (Rem χ st m C a) a' ∈ K → Add χ st m (Rem χ st m C b) b' ∈ K → C ∈ K) :
    ∀ (d n : ℕ) (C : Set (ℤ × B)) (s : ℤ), IsCl χ st m C → (d : ℤ) < LL → (∀ x ∈ Wn χ m C s, x.1 ≤ s + d) → en χ m C s (s + d) = n → C ∈ K := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro C s hC hd hw hn
  by_cases h2 : d ≤ 2
  · obtain ⟨J, rfl⟩ := joint_of hM χ hm hst hC (s := s) (inwin_of hM χ hst hC.1 fun x hx => by have := hw x hx; omega)
    exact hJ s J
  by_cases hs : ∃ a ∈ Wn χ m C s, a.1 = s
  swap
  · push Not at hs
    exact ihd (d - 1) (by omega) _ C (s + 1) hC (by omega) (fun x hx => by have := win_shr hM χ hst hC.1 hw hs x hx; omega) rfl
  by_cases he : ∃ b ∈ Wn χ m C s, b.1 = s + d
  swap
  · push Not at he
    exact ihd (d - 1) (by omega) _ C s hC (by omega) (fun x hx => by have h3 := hw x hx; have h4 := he x hx; omega) rfl
  obtain ⟨a, ha, has⟩ := hs
  obtain ⟨b, hb, hbs⟩ := he
  have haC := (mem_Wn χ).1 ha
  have hbC := (mem_Wn χ).1 hb
  obtain ⟨a', h1, -⟩ := (flips hM χ hm hst hC haC.1).1
  obtain ⟨b', h3, -⟩ := (flips hM χ hm hst hC hbC.1).2
  have hin := inwin_of hM χ hst hC.1 hw
  obtain ⟨p1, p2⟩ := lemmaP hM χ hm hst hC (s := s) (e := s + d) (by omega) (by omega) hin
  have q1 := p1 a haC.1 has a' h1
  have q2 := p2 b hbC.1 hbs b' h3
  have go : ∀ c ∈ Wn χ m C s, ∀ q : ℤ × B, (c.1 = s ∨ c.1 = s + d) → s < q.1 ∧ q.1 < s + d → IsCl χ st m (Add χ st m (Rem χ st m C c) q) → Add χ st m (Rem χ st m C c) q ∈ K := by
    intro c hc q hce hq hcl
    refine ihn _ (by rw [← hn]; exact en_lt (st := st) hM χ hc hce hq (by omega)) _ s hcl hd (fun x hx => ?_) rfl
    rw [wn_add hM χ hc ⟨by omega, by omega⟩] at hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · omega
    · exact hw x (Finset.mem_erase.1 hx).2
  refine hK C hC a haC.1 b hbC.1 a' b' (fun h => ?_) (by omega) (by omega) (by rw [has, hbs]; exact hin) h1 h3 (by rw [has, hbs]; exact q1) (by rw [has, hbs]; exact q2)
    (go a ha a' (Or.inl has) q1 h1.cl') (go b hb b' (Or.inr hbs) q2 h3.cl)
  have := congrArg Prod.fst (win_ne hM χ haC.2 hbC.2 h)
  omega

include hM hm hst in
theorem percs_all : THMPS cs χ st m := by
  intro K hJ hK C hC
  have hL := LL_ge hM χ hm
  have hh := two_h hM χ
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = LL - 1 := ⟨(LL - 1).toNat, by omega⟩
  exact percs hM χ hm hst hJ hK d _ C 0 hC (by omega) (fun x hx => by have := ((mem_Wn χ).1 hx).2.2; omega) rfl

include hM hst in
/-- the flipped cluster is another cluster -/
theorem add_ne (hC : IsPC χ st m C) {b q : ℤ × B} (hb : b ∈ C) (hq : IsCl χ st m (Add χ st m (Rem χ st m C b) q)) (hne : ¬ SL χ st m b q) : Add χ st m (Rem χ st m C b) q ≠ C := fun h =>
  nin hM χ hst hC hb hq ⟨by rw [← h]; exact mem_add χ q, hne⟩

include hM hm hst in
theorem perc_all : THMP cs χ st m := by
  intro K hJ hK
  refine percs_all hM χ hm hst K hJ fun C hC a ha b hb a' b' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => ?_
  refine hK C hC a ha b hb h1 _ h9 _ h10 h5.cl' h6.cl (add_ne hM χ hst hC.1 ha h5.cl' fun h => ?_) (add_ne hM χ hst hC.1 hb h6.cl fun h => ?_) Set.subset_union_left Set.subset_union_left
  · have := congrArg Prod.fst (SL_win hM χ h (by omega) (by omega)); omega
  · have := congrArg Prod.fst (SL_win hM χ h (by omega) (by omega)); omega

end A

theorem unitProof_PERC : UNIT_PERC := by
  intro B W _ _ _ _ M cs hM χ m hm
  classical
  refine ⟨VIII11M.st_ex hM χ, fun st hst => ⟨fun C hC b hb => flips hM χ hm hst hC hb, ⟨joint_cl hM χ hm hst, fun C hC s h => joint_of hM χ hm hst hC h⟩,
    fun C hC s e h1 h2 h3 => lemmaP hM χ hm hst hC h1 h2 h3, percs_all hM χ hm hst, perc_all hM χ hm hst⟩⟩

end PERC

end
