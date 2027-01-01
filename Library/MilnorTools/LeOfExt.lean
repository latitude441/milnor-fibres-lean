/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OverUniq
public import Library.MilnorTools.LiftTrueReal
public import Library.MilnorTools.PlanOddOfOne

@[expose] public section

/-!
# The full tubes over all clusters in rank two, at an odd level

HAND PROOF. The rank is two and `m` is odd. At each time there is one place. Let `L = mh + 2`.
(1) The clusters (`clusters`). Each cluster consists of the labels of two times `x` and `x - 1 - kh`, modulo `L`, with `0 ≤ k ≤ m`. This set is closed under the flips: a next flip moves a label by `h` times, or by 2 times at a belt cluster (`next2`). So there are two kinds of walls (`walls2`): the wall between the numbers `k + 1` and `k` in the star of one label, where the coefficient is 0, and the belt wall.
(2) The numbers of a belt are forced (`num_forced`). An explicit end tube has no flat extension over a real point with one coordinate 1 and the other 0 (`no_ext`). If it had one, points of the chamber with `p_e → 0` would converge to a regular orbit; after a choice of the group element the limit would be a regular point of the closed chamber with `p_e = 0`, which is impossible (`no_lim`). Now let given tubes fit, and let the explicit tubes fit, with factors in the ratios `d_k`, `d_e`. The two fits give the next tube as the explicit one after a linear change with the off-diagonal entry `c(d_e - d_k)`. If `d_k > d_e`, then this would give the forbidden extension (`le_of_ext`). The other wall gives the opposite inequality. So the ratios are equal.
(3) Hence the given belts are the explicit belt maps (`belts_explicit`): the first belt is explicit by the hypothesis on its values at the real points, and a fit determines the next and the previous tube (`next_eq`, `prev_eq`).
(4) The family (`Hf`). A cluster is seen from an odd time `y` with a number `k`, and its tube is the explicit tube number `k`, turned by `mπ(y-1)/2`. Two views of one cluster give the same map, by the period of the tubes and the symmetry `-w₀` (`views`). The inner walls fit by the polar form of the tubes (`bfit`, `wall1`, `wall2`, `wall3`), and the belt walls fit because the belt maps do (`belts`, `wall4`).
So there is a family of full tubes over all clusters that fits at every wall and is the given belt over each belt cluster (`rank2_odd`, `unitProof_RANK2_odd`).

FIDELITY. This is a support file. It states no printed result of the paper. The belts are a hypothesis of the theorem, and the level is odd.
-/


section

namespace RKTWO

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC TUBE

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

/-- the one place of the time `t`; `f` is the node of colour FALSE, `e` the node of colour TRUE -/
def pt (f e : B) (t : ℤ) : ℤ × B := (t, if t % 2 = 1 then e else f)

/-- all lifts of the two labels of the times `x`, `y` -/
def Cl2 (f e : B) (L x y : ℤ) : Set (ℤ × B) := {z | ∃ k : ℤ, z = pt f e (x + k * L) ∨ z = pt f e (y + k * L)}

variable {χ : Bicolouring cs} {m : ℕ} {st : B → B} {f e : B}

local notation "LL" => Lp χ m

/-- the cluster number `k` in the star of the label of the time `x` -/
noncomputable def Far (χ : Bicolouring cs) (m : ℕ) (f e : B) (x : ℤ) (k : ℕ) : Set (ℤ × B) := Cl2 f e (Lp χ m) x (x - 1 - k * χ.order)

theorem cl2_symm (L x y : ℤ) : Cl2 f e L x y = Cl2 f e L y x := by ext z; exact exists_congr fun k => or_comm

theorem cl2_sub {L x y x' y' : ℤ} (h1 : ∃ k : ℤ, x' = x + k * L) (h2 : ∃ k : ℤ, y' = y + k * L) : Cl2 f e L x' y' ⊆ Cl2 f e L x y := by
  obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2
  rintro z ⟨k, rfl | rfl⟩
  · exact ⟨a + k, Or.inl (by congr 1; ring)⟩
  · exact ⟨b + k, Or.inr (by congr 1; ring)⟩

theorem cl2_sh {L x y x' y' : ℤ} (h1 : ∃ k : ℤ, x' = x + k * L) (h2 : ∃ k : ℤ, y' = y + k * L) : Cl2 f e L x' y' = Cl2 f e L x y := by
  refine Set.Subset.antisymm (cl2_sub h1 h2) ?_
  obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2
  exact cl2_sub ⟨-a, by ring⟩ ⟨-b, by ring⟩

theorem pt_inj {s t : ℤ} (h : pt f e s = pt f e t) : s = t := congrArg Prod.fst h

/-- equal clusters have equal pairs of labels -/
theorem cl2_eq {L x y x' y' : ℤ} (h : Cl2 f e L x y = Cl2 f e L x' y') (hne : ¬ ∃ k : ℤ, y = x + k * L) :
    ((∃ k : ℤ, x' = x + k * L) ∧ ∃ k : ℤ, y' = y + k * L) ∨ ((∃ k : ℤ, x' = y + k * L) ∧ ∃ k : ℤ, y' = x + k * L) := by
  have h1 : pt f e x' ∈ Cl2 f e L x y := by rw [h]; exact ⟨0, Or.inl (by simp)⟩
  have h2 : pt f e y' ∈ Cl2 f e L x y := by rw [h]; exact ⟨0, Or.inr (by simp)⟩
  have h3 : pt f e x ∈ Cl2 f e L x' y' := by rw [← h]; exact ⟨0, Or.inl (by simp)⟩
  have h4 : pt f e y ∈ Cl2 f e L x' y' := by rw [← h]; exact ⟨0, Or.inr (by simp)⟩
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; obtain ⟨c, hc⟩ := h3; obtain ⟨d, hd⟩ := h4
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exfalso
    have ha := pt_inj ha; have hb := pt_inj hb
    rcases hd with hd | hd <;> have hd := pt_inj hd
    · exact hne ⟨a + d, by rw [hd, ha]; ring⟩
    · exact hne ⟨b + d, by rw [hd, hb]; ring⟩
  · exact Or.inl ⟨⟨a, pt_inj ha⟩, ⟨b, pt_inj hb⟩⟩
  · exact Or.inr ⟨⟨a, pt_inj ha⟩, ⟨b, pt_inj hb⟩⟩
  · exfalso
    have ha := pt_inj ha; have hb := pt_inj hb
    rcases hc with hc | hc <;> have hc := pt_inj hc
    · exact hne ⟨-(a + c), by rw [hc, ha]; ring⟩
    · exact hne ⟨-(b + c), by rw [hc, hb]; ring⟩

variable (hf : χ.colour f = false) (he : χ.colour e = true) (hB : ∀ i : B, i = f ∨ i = e)

include hf he in
theorem pt_pl (t : ℤ) : IsPl χ (pt f e t) := by
  unfold IsPl pt; dsimp only
  rcases Int.emod_two_eq_zero_or_one t with h | h <;> simp [h, hf, he]

include hf he hB in
theorem pl_pt {x : ℤ × B} (h : IsPl χ x) : x = pt f e x.1 := by
  obtain ⟨t, i⟩ := x
  unfold IsPl at h; unfold pt; dsimp only at h ⊢
  rcases Int.emod_two_eq_zero_or_one t with h' | h' <;> rcases hB i with rfl | rfl <;> simp_all

variable (hM : IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hf he hB hM hst in
theorem sh_pt (k t : ℤ) : shk χ st m k (pt f e t) = pt f e (t + k * LL) :=
  pl_pt hf he hB (sh_pl' hM χ hst (pt_pl hf he t) k)

include hf he hB hM hst in
theorem sl_pt (t : ℤ) (x : ℤ × B) : SL χ st m (pt f e t) x ↔ ∃ k : ℤ, x = pt f e (t + k * LL) :=
  exists_congr fun k => by rw [sh_pt hf he hB hM hst]

include hf he hB hM hst in
theorem joint_pt (s : ℤ) : Joint χ st m s ∅ = Cl2 f e LL s (s + 1) := by
  ext z; constructor
  · rintro ⟨y, hy, h, hz⟩
    rw [pl_pt hf he hB hy, sl_pt hf he hB hM hst] at hz
    obtain ⟨k, hk⟩ := hz
    rcases h with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact ⟨k, Or.inr (by rw [hk, h])⟩
    · exact ⟨k, Or.inl (by rw [hk, h])⟩
    · exact absurd h (Set.notMem_empty _)
  · rintro ⟨k, h | h⟩
    · exact ⟨pt f e s, pt_pl hf he s, Or.inr (Or.inl ⟨rfl, Set.notMem_empty _⟩), (sl_pt hf he hB hM hst _ _).2 ⟨k, h⟩⟩
    · exact ⟨pt f e (s + 1), pt_pl hf he _, Or.inl rfl, (sl_pt hf he hB hM hst _ _).2 ⟨k, h⟩⟩

include hf he hB hM hm hst in
/-- the other label of a cluster -/
theorem other {C : Set (ℤ × B)} (hC : IsCl χ st m C) {b : ℤ × B} (hb : b ∈ C) :
    ∃ o : ℤ, b.1 < o ∧ o < b.1 + LL ∧ C = Cl2 f e LL b.1 o ∧ ∀ x, x ∈ Rem χ st m C b ↔ ∃ k : ℤ, x = pt f e (o + k * LL) := by
  have hL := L_pos hM χ (m := m)
  have hfe : f ≠ e := fun h => by rw [h, he] at hf; exact Bool.noConfusion hf
  have hbp := pl_pt hf he hB (hC.1.pl b hb)
  have hcard : (Wn χ m C b.1).card = 2 := by
    rw [cl_card hM χ hm hst hC b.1, ← Finset.card_univ, show (Finset.univ : Finset B) = {f, e} by ext i; simpa using hB i, Finset.card_pair hfe]
  have hbW : b ∈ Wn χ m C b.1 := (mem_Wn χ).2 ⟨hb, le_rfl, by omega⟩
  obtain ⟨a, ha, hab⟩ := Finset.exists_mem_ne (by rw [hcard]; norm_num) b
  have ha' := (mem_Wn χ).1 ha
  have hap := pl_pt hf he hB (hC.1.pl a ha'.1)
  have hne : b.1 ≠ a.1 := fun h => hab (by rw [hap, hbp, h])
  have hW : ∀ x ∈ Wn χ m C b.1, x = b ∨ x = a := fun x hx => by
    by_contra h
    push Not at h
    have h1 : ({b, a, x} : Finset (ℤ × B)) ⊆ Wn χ m C b.1 := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have h2 := Finset.card_le_card h1
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab.symm, h.1.symm⟩), Finset.card_pair h.2.symm, hcard] at h2
    omega
  have hall : ∀ x ∈ C, ∃ k : ℤ, x = pt f e (b.1 + k * LL) ∨ x = pt f e (a.1 + k * LL) := fun x hx => by
    obtain ⟨k, h1, h2⟩ := win_ex hM χ (st := st) (m := m) b.1 x
    have h3 := hW _ ((mem_Wn χ).2 ⟨hC.1.sh x hx k, h1, h2⟩)
    have h4 : x = shk χ st m (-k) (shk χ st m k x) := by rw [sh_sh' hM χ hst, neg_add_cancel, sh_zero']
    refine ⟨-k, ?_⟩
    rcases h3 with h3 | h3
    · left; rw [h4, h3]; conv_lhs => rw [hbp]
      rw [sh_pt hf he hB hM hst]
    · right; rw [h4, h3]; conv_lhs => rw [hap]
      rw [sh_pt hf he hB hM hst]
  have hin : ∀ {c : ℤ × B}, c ∈ C → c = pt f e c.1 → ∀ k : ℤ, pt f e (c.1 + k * LL) ∈ C := fun {c} hc hcp k => by
    have := hC.1.sh c hc k
    rw [hcp, sh_pt hf he hB hM hst] at this; exact this
  refine ⟨a.1, lt_of_le_of_ne ha'.2.1 hne, by omega, ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · ext x; constructor
    · exact hall x
    · rintro ⟨k, rfl | rfl⟩
      · exact hin hb hbp k
      · exact hin ha'.1 hap k
  · obtain ⟨k, h | h⟩ := hall x hx.1
    · exact absurd (by rw [hbp]; exact (sl_pt hf he hB hM hst _ _).2 ⟨k, h⟩) hx.2
    · exact ⟨k, h⟩
  · rintro ⟨k, rfl⟩
    refine ⟨hin ha'.1 hap k, fun h => ?_⟩
    rw [hbp, sl_pt hf he hB hM hst] at h
    obtain ⟨j, hj⟩ := h
    have h1 := pt_inj hj
    have h2 : a.1 - b.1 = (j - k) * LL := by linear_combination h1
    have h3 : 0 < (j - k) * LL := by omega
    have h4 : (j - k) * LL < 1 * LL := by omega
    have h5 := pos_of_mul_pos_left h3 hL.le
    have h6 := lt_of_mul_lt_mul_right h4 hL.le
    omega

include hf he hB hM hm hst in
/-- **the next flip in rank two** -/
theorem next2 {C : Set (ℤ × B)} (hC : IsCl χ st m C) {b b' : ℤ × B} (hb : b ∈ C) (h : Nxt χ st m (Rem χ st m C b) b b') {o : ℤ} (h1 : b.1 < o) (h2 : o < b.1 + LL)
    (h4 : ∀ x, x ∈ Rem χ st m C b ↔ ∃ k : ℤ, x = pt f e (o + k * LL)) : (b' = pt f e (b.1 + χ.order) ∧ b.1 + χ.order ≤ o) ∨ (b' = pt f e (b.1 + 2) ∧ o = b.1 + 1) := by
  have hLL := LL_ge hM χ hm
  have hbp := pl_pt hf he hB (hC.1.pl b hb)
  have hbp' := pl_pt hf he hB h.pl'
  have hlo := h.lo
  have hhi := h.hi
  have hadd : ∀ t : ℤ, Add χ st m (Rem χ st m C b) (pt f e t) = Cl2 f e LL o t := fun t => by
    ext x; constructor
    · rintro (hx | hx)
      · obtain ⟨k, hk⟩ := (h4 x).1 hx; exact ⟨k, Or.inl hk⟩
      · obtain ⟨k, hk⟩ := (sl_pt hf he hB hM hst _ _).1 hx; exact ⟨k, Or.inr hk⟩
    · rintro ⟨k, hk | hk⟩
      · exact Or.inl ((h4 x).2 ⟨k, hk⟩)
      · exact Or.inr ((sl_pt hf he hB hM hst _ _).2 ⟨k, hk⟩)
  rcases lt_or_ge o b'.1 with h5 | h5
  · right
    have g1 := h.gap (pt f e (o + 1)) (pt_pl hf he _) (by rw [hadd, ← joint_pt hf he hB hM hst]; exact joint_cl hM χ hm hst o ∅) (by show b.1 ≤ o + 1; omega) (by show o + 1 ≤ b'.1; omega)
    have g2 := h.gap (pt f e (o - 1)) (pt_pl hf he _) (by
      rw [hadd, cl2_symm, show Cl2 f e LL (o - 1) o = Cl2 f e LL (o - 1) (o - 1 + 1) by rw [sub_add_cancel], ← joint_pt hf he hB hM hst]; exact joint_cl hM χ hm hst (o - 1) ∅) (by show b.1 ≤ o - 1; omega) (by show o - 1 ≤ b'.1; omega)
    have g1' : o + 1 = b'.1 := by
      rcases g1 with g | g
      · have : o + 1 = b.1 := congrArg Prod.fst g; omega
      · exact congrArg Prod.fst g
    have g2' : o - 1 = b.1 := by
      rcases g2 with g | g
      · exact congrArg Prod.fst g
      · have : o - 1 = b'.1 := congrArg Prod.fst g; omega
    exact ⟨by rw [hbp', ← g1', ← g2']; congr 1; ring, by omega⟩
  · left
    obtain ⟨κ, k1, k2, k3, k4⟩ := h.rel
    have hκ : κ = 0 := by
      rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨a1, a2, a3⟩ := k1 x hx
      obtain ⟨k, rfl⟩ := (h4 x).1 a1
      have b2 : b.1 < o + k * LL := a2
      have b3 : o + k * LL < b'.1 := a3
      have c1 : k * LL < 0 * LL := by omega
      have c2 : (-1) * LL < k * LL := by omega
      have hL := L_pos hM χ (m := m)
      have := lt_of_mul_lt_mul_right c1 hL.le
      have := lt_of_mul_lt_mul_right c2 hL.le
      omega
    rw [hκ, Finsupp.sum_zero_index] at k4
    have h6 : lv χ (up χ st b) = lv χ b' := by rw [lv_up hM χ hst]; exact neg_eq_of_add_eq_zero_right k4
    have h7 := same hM χ h.pl' (up_pl' hM χ hst h.pl) h6.symm (by show b'.1 ≤ b.1 + χ.order; exact hhi) (by show b.1 + (χ.order : ℤ) ≤ _; omega)
    have h8 : b'.1 = b.1 + χ.order := congrArg Prod.fst h7
    exact ⟨by rw [hbp', h8], by omega⟩

include hf he hB hM hm hst in
/-- **all clusters of rank two** -/
theorem clusters {C : Set (ℤ × B)} (hC : IsCl χ st m C) : ∃ (x : ℤ) (k : ℕ), k ≤ m ∧ C = Far χ m f e x k := by
  have hL := L_pos hM χ (m := m)
  have h2 := PERC.two_h hM χ
  have hLd : LL = m * χ.order + 2 := rfl
  refine percs_all hM χ hm hst {C | ∃ (x : ℤ) (k : ℕ), k ≤ m ∧ C = Far χ m f e x k} (fun s J => ?_) (fun C hC a ha b hb a' b' hab h3 h4 hw hna hnb h5 h6 h7 h8 => ?_) C hC
  ·
    have hj : ∃ t, Joint χ st m s J = Cl2 f e LL (t + 1) t := by
      have hs1 : ∀ i, IsPl χ (s, i) → ((s, i) : ℤ × B) = pt f e s := fun i hi => pl_pt hf he hB hi
      by_cases hJ : (pt f e s).2 ∈ J
      · refine ⟨s + 1, ?_⟩
        ext z; constructor
        · rintro ⟨y, hy, h, hz⟩
          have hyp := pl_pt hf he hB hy
          rw [hyp, sl_pt hf he hB hM hst] at hz
          obtain ⟨k, hk⟩ := hz
          rcases h with h | ⟨h, h'⟩ | ⟨h, -⟩
          · exact ⟨k, Or.inr (by rw [hk, h])⟩
          · exact absurd (by rw [hyp, h]; exact hJ) h'
          · exact ⟨k, Or.inl (by rw [hk, h]; congr 1; ring)⟩
        · rintro ⟨k, h | h⟩
          · refine ⟨pt f e (s + 2), pt_pl hf he _, Or.inr (Or.inr ⟨rfl, ?_⟩), (sl_pt hf he hB hM hst _ _).2 ⟨k, by rw [h]; congr 1; ring⟩⟩
            have : (pt f e (s + 2)).2 = (pt f e s).2 := by unfold pt; dsimp only; rw [show (s + 2) % 2 = s % 2 by omega]
            rw [this]; exact hJ
          · exact ⟨pt f e (s + 1), pt_pl hf he _, Or.inl rfl, (sl_pt hf he hB hM hst _ _).2 ⟨k, h⟩⟩
      · refine ⟨s, ?_⟩
        ext z; constructor
        · rintro ⟨y, hy, h, hz⟩
          have hyp := pl_pt hf he hB hy
          rw [hyp, sl_pt hf he hB hM hst] at hz
          obtain ⟨k, hk⟩ := hz
          rcases h with h | ⟨h, -⟩ | ⟨h, h'⟩
          · exact ⟨k, Or.inl (by rw [hk, h])⟩
          · exact ⟨k, Or.inr (by rw [hk, h])⟩
          · refine absurd h' ?_
            have : y.2 = (pt f e s).2 := by rw [hyp, h]; unfold pt; dsimp only; rw [show (s + 2) % 2 = s % 2 by omega]
            rw [this]; exact hJ
        · rintro ⟨k, h | h⟩
          · exact ⟨pt f e (s + 1), pt_pl hf he _, Or.inl rfl, (sl_pt hf he hB hM hst _ _).2 ⟨k, h⟩⟩
          · exact ⟨pt f e s, pt_pl hf he _, Or.inr (Or.inl ⟨rfl, hJ⟩), (sl_pt hf he hB hM hst _ _).2 ⟨k, h⟩⟩
    obtain ⟨t, ht⟩ := hj
    exact ⟨t + 1, 0, Nat.zero_le _, by rw [ht]; unfold Far; congr 1; push_cast; ring⟩
  · obtain ⟨o, o1, o2, o3, o4⟩ := other hf he hB hM hm hst hC ha
    rcases next2 hf he hB hM hm hst hC ha hna o1 o2 o4 with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · obtain ⟨x, k, hk, hx⟩ := h7
      have hadd : Add χ st m (Rem χ st m C a) a' = Cl2 f e LL o (a.1 + χ.order) := by
        rw [g1]; ext x; constructor
        · rintro (hx | hx)
          · obtain ⟨k, hk⟩ := (o4 x).1 hx; exact ⟨k, Or.inl hk⟩
          · obtain ⟨k, hk⟩ := (sl_pt hf he hB hM hst _ _).1 hx; exact ⟨k, Or.inr hk⟩
        · rintro ⟨k, hk | hk⟩
          · exact Or.inl ((o4 x).2 ⟨k, hk⟩)
          · exact Or.inr ((sl_pt hf he hB hM hst _ _).2 ⟨k, hk⟩)
      rw [hadd] at hx
      have hbad : ¬ ∃ j : ℤ, o = a.1 + χ.order - 1 + j * LL := by
        rintro ⟨j, hj⟩
        have c1 : j * LL < 1 * LL := by omega
        have c2 : 0 * LL < j * LL := by omega
        have := lt_of_mul_lt_mul_right c1 hL.le
        have := lt_of_mul_lt_mul_right c2 hL.le
        omega
      have hne : ¬ ∃ j : ℤ, a.1 + χ.order = o + j * LL := by
        rintro ⟨j, hj⟩
        have hnn := nin hM χ hst hC.1 ha hna.cl'
        exact hnn ((o4 _).2 ⟨j, by rw [g1, hj]⟩)
      show ∃ (x : ℤ) (k : ℕ), k ≤ m ∧ C = Far χ m f e x k
      rcases cl2_eq hx hne with ⟨⟨i, hi⟩, j, hj⟩ | ⟨⟨i, hi⟩, j, hj⟩
      · rcases Nat.lt_or_ge k m with hkm | hkm
        · refine ⟨o, k + 1, hkm, ?_⟩
          rw [o3, cl2_symm]; unfold Far
          refine (cl2_sh ⟨0, by ring⟩ ⟨j - i, ?_⟩).symm
          push_cast; linear_combination hj - hi
        · obtain rfl : k = m := le_antisymm hk hkm
          exact absurd ⟨j - i + 1, by rw [hLd] at hi hj ⊢; linear_combination hj - hi⟩ hbad
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact absurd ⟨i - j, by push_cast at hj; linear_combination hi - hj⟩ hbad
        · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          refine ⟨a.1, k, by omega, ?_⟩
          rw [o3]; unfold Far
          refine (cl2_sh ⟨0, by ring⟩ ⟨j - i, ?_⟩).symm
          push_cast at hj ⊢; linear_combination hj - hi
    · refine ⟨a.1 + 1, 0, Nat.zero_le _, ?_⟩
      rw [o3, g2, cl2_symm]; unfold Far; congr 1; push_cast; ring

include hf he hB hM hm hst in
/-- **all walls of rank two**: either the flip `k + 1 → k` in a star, by `h` times, with the coefficient `0`, or the belt wall -/
theorem walls2 {C C' : Set (ℤ × B)} {b b' : ℤ × B} {c : ℤ × B → ℝ} (h : WallC χ st m C C' b b' c) :
    (∃ k : ℕ, k + 1 ≤ m ∧ C = Far χ m f e (b.1 + 1 + (k + 1 : ℕ) * χ.order) (k + 1) ∧ C' = Far χ m f e (b.1 + 1 + (k + 1 : ℕ) * χ.order) k ∧ b = pt f e b.1 ∧ b' = pt f e (b.1 + χ.order) ∧
      pt f e (b.1 + 1 + (k + 1 : ℕ) * χ.order) ∈ Rem χ st m C b ∧ ∀ x ∈ Rem χ st m C b, c x = 0) ∨
    (C = Joint χ st m b.1 ∅ ∧ C' = Joint χ st m (b.1 + 1) ∅ ∧ b = pt f e b.1 ∧ b' = pt f e (b.1 + 2) ∧ pt f e (b.1 + 1) ∈ Rem χ st m C b ∧
      dv χ (pt f e b.1) + dv χ (pt f e (b.1 + 2)) = c (pt f e (b.1 + 1)) • dv χ (pt f e (b.1 + 1))) := by
  have hL := L_pos hM χ (m := m)
  have h2 := PERC.two_h hM χ
  have hLd : LL = m * χ.order + 2 := rfl
  have hC := h.clu
  have hb := h.mem
  have hbp := pl_pt hf he hB (hC.1.pl b hb)
  obtain ⟨o, o1, o2, o3, o4⟩ := other hf he hB hM hm hst hC hb
  have hadd : ∀ t : ℤ, Add χ st m (Rem χ st m C b) (pt f e t) = Cl2 f e LL o t := fun t => by
    ext x; constructor
    · rintro (hx | hx)
      · obtain ⟨k, hk⟩ := (o4 x).1 hx; exact ⟨k, Or.inl hk⟩
      · obtain ⟨k, hk⟩ := (sl_pt hf he hB hM hst _ _).1 hx; exact ⟨k, Or.inr hk⟩
    · rintro ⟨k, hk | hk⟩
      · exact Or.inl ((o4 x).2 ⟨k, hk⟩)
      · exact Or.inr ((sl_pt hf he hB hM hst _ _).2 ⟨k, hk⟩)
  have hor : pt f e o ∈ Rem χ st m C b := (o4 _).2 ⟨0, by simp⟩
  have hN := rem_pc hM χ hst hC.1 b
  rcases next2 hf he hB hM hm hst hC hb h.nx o1 o2 o4 with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · left
    obtain ⟨x, k, hk, hx⟩ := clusters hf he hB hM hm hst hC
    have hne : ¬ ∃ j : ℤ, o = b.1 + j * LL := by
      rintro ⟨j, hj⟩
      have c1 : j * LL < 1 * LL := by omega
      have c2 : 0 * LL < j * LL := by omega
      have := lt_of_mul_lt_mul_right c1 hL.le
      have := lt_of_mul_lt_mul_right c2 hL.le
      omega
    have hbad : ¬ ∃ j : ℤ, o = b.1 + 1 + j * LL := by
      rintro ⟨j, hj⟩
      have c1 : j * LL < 1 * LL := by omega
      have c2 : 0 * LL < j * LL := by omega
      have := lt_of_mul_lt_mul_right c1 hL.le
      have := lt_of_mul_lt_mul_right c2 hL.le
      omega
    have key : ∃ k : ℕ, k ≤ m ∧ ∃ j : ℤ, o = b.1 + 1 + k * χ.order + j * LL := by
      rw [o3] at hx
      rcases cl2_eq hx hne with ⟨⟨i, hi⟩, j, hj⟩ | ⟨⟨i, hi⟩, j, hj⟩
      · refine ⟨m - k, Nat.sub_le _ _, i - j - 1, ?_⟩
        rw [Nat.cast_sub hk, hLd]; rw [hLd] at hi hj; linear_combination hi - hj
      · exact ⟨k, hk, j - i, by linear_combination hj - hi⟩
    obtain ⟨k, hk, j, hj⟩ := key
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact absurd ⟨j, by rw [hj]; push_cast; ring⟩ hbad
      · exact ⟨k - 1, by omega⟩
    have hor' : pt f e (b.1 + 1 + (k + 1 : ℕ) * χ.order) ∈ Rem χ st m C b := (o4 _).2 ⟨-j, by rw [hj]; congr 1; ring⟩
    refine ⟨k, hk, ?_, ?_, hbp, g1, hor', fun x hx => ?_⟩
    · rw [o3, cl2_symm]; unfold Far
      exact cl2_sh ⟨j, hj⟩ ⟨0, by push_cast; ring⟩
    · rw [h.eq, g1, hadd]; unfold Far
      exact cl2_sh ⟨j, hj⟩ ⟨0, by push_cast; ring⟩
    · obtain ⟨i, rfl⟩ := (o4 x).1 hx
      have h5 : c (pt f e (o + i * LL)) = c (pt f e o) := lab_SL hM χ hst hN h.sh hor ((sl_pt hf he hB hM hst _ _).2 ⟨i, rfl⟩)
      rw [h5]; by_contra h6
      have h7 := h.bt (pt f e o) ((mem_Wn χ).2 ⟨hor, by show b.1 ≤ o; omega, by show o ≤ _; omega⟩) h6
      have h8 : o < b'.1 := h7.2
      rw [g1] at h8; have h9 : o < b.1 + χ.order := h8; omega
  · right
    subst g2
    refine ⟨by rw [o3, joint_pt hf he hB hM hst], ?_, hbp, g1, hor, ?_⟩
    · rw [h.eq, g1, hadd, joint_pt hf he hB hM hst]; congr 1; ring
    · have h5 := h.dr
      have h6 : Wn χ m (Rem χ st m C b) b.1 = {pt f e (b.1 + 1)} := by
        ext x; rw [mem_Wn, Finset.mem_singleton]; constructor
        · rintro ⟨hx, h7, h8⟩
          obtain ⟨i, rfl⟩ := (o4 x).1 hx
          have h7 : b.1 ≤ b.1 + 1 + i * LL := h7
          have h8 : b.1 + 1 + i * LL ≤ b.1 + LL - 1 := h8
          have c1 : i * LL < 1 * LL := by omega
          have c2 : (-1) * LL < i * LL := by omega
          have := lt_of_mul_lt_mul_right c1 hL.le
          have := lt_of_mul_lt_mul_right c2 hL.le
          obtain rfl : i = 0 := by omega
          simp
        · rintro rfl; exact ⟨hor, by show b.1 ≤ b.1 + 1; omega, by show b.1 + 1 ≤ _; omega⟩
      rw [h6, Finset.sum_singleton, g1] at h5
      have h9 : dv χ (pt f e b.1) = dv χ b := congrArg _ hbp.symm
      rw [h9]; exact h5

end A

end RKTWO

end

section

open Topology Filter Set

namespace RKTWO

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLHREAL (gf_act)

open OBEDGE (tube re2c oCh cCh)

open ORTHM (IsEdgeBasism)

open HREALM (EBm IsRealFormm)

open ODDREAL (cw)

open CLBASE (Po Po_open Po_convex one)

open JOINM

open ENDSM (Pm AtP TDo half_o)

open BASEM BELTM

open RK2M (Sig Sig_open)

open CLENDS (Kc mem_Kc)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys Pos Tb)

open ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

section P

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}

/-- the point with the real scales `v`, the angle `θ` at the nodes of colour TRUE and `α` at the nodes of colour FALSE -/
noncomputable def wp (χ : Bicolouring cs) (a : (B → ℝ) × (ℝ × ℝ)) : B → ℂ := fun j => (a.1 j : ℂ) * Complex.exp (((if χ.colour j = true then a.2.1 else a.2.2 : ℝ) : ℂ) * Complex.I)

theorem wp_cont : Continuous (wp χ) := by
  refine continuous_pi fun j => ?_
  unfold wp; split_ifs <;> fun_prop

/-- the parameters -/
def Wa (B : Type) (m : ℕ) (s : ℝ) : Set ((B → ℝ) × (ℝ × ℝ)) := {a | a.1 ∈ Po B ∧ |s + a.2.2 - a.2.1| < Am m}

def Wb (B : Type) (m : ℕ) (s : ℝ) : Set ((B → ℝ) × (ℝ × ℝ)) := {a | (a.1 ∈ Po B ∧ |s + a.2.2 - a.2.1| < Am m) ∧ |a.2.1| < Real.pi / 2 ∧ |a.2.2| < Real.pi / 2}

theorem abs_convex {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (hf : ∀ x y : E, ∀ a b : ℝ, a + b = 1 → f (a • x + b • y) = a * f x + b * f y) (r : ℝ) : Convex ℝ {x | |f x| < r} := by
  intro x hx y hy a b ha hb hab
  have hx : |f x| < r := hx
  have hy : |f y| < r := hy
  show |f _| < r
  rw [hf x y a b hab]
  rw [abs_lt] at *
  constructor
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith

theorem Wa_open (s : ℝ) : IsOpen (Wa B m s) := (Po_open.preimage continuous_fst).inter (isOpen_lt (f := fun a : (B → ℝ) × (ℝ × ℝ) => |s + a.2.2 - a.2.1|) (by fun_prop) continuous_const)

theorem Wa_convex (s : ℝ) : Convex ℝ (Wa B m s) := by
  refine Convex.inter (Po_convex.is_linear_preimage (f := Prod.fst) ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (abs_convex (fun a : (B → ℝ) × (ℝ × ℝ) => s + a.2.2 - a.2.1) (fun x y a b h => ?_) _)
  show s + (a * x.2.2 + b * y.2.2) - (a * x.2.1 + b * y.2.1) = _
  linear_combination -s * h

theorem Wb_open (s : ℝ) : IsOpen (Wb B m s) := (Wa_open s).inter ((isOpen_lt (f := fun a : (B → ℝ) × (ℝ × ℝ) => |a.2.1|) (by fun_prop) continuous_const).inter (isOpen_lt (f := fun a : (B → ℝ) × (ℝ × ℝ) => |a.2.2|) (by fun_prop) continuous_const))

theorem Wb_convex (s : ℝ) : Convex ℝ (Wb B m s) := by
  refine (Wa_convex s).inter (Convex.inter (abs_convex (fun a : (B → ℝ) × (ℝ × ℝ) => a.2.1) (fun x y a b h => ?_) _) (abs_convex (fun a : (B → ℝ) × (ℝ × ℝ) => a.2.2) (fun x y a b h => ?_) _)) <;> rfl

/-- the base lift, turned, in the polar coordinates -/
noncomputable def xp (Φ : ℂ × ℂ → Reg cs → Reg cs) (x : (B → ℝ) × ℂ → Reg cs) (ρ : B → ℝ) (s : ℝ) (a : (B → ℝ) × (ℝ × ℝ)) : Reg cs := rt Φ a.2.1 (x (fun j => ρ j * a.1 j, ((s + a.2.2 - a.2.1 : ℝ) : ℂ) * Complex.I))

theorem xp_rfr (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) (s : ℝ) : ∀ a ∈ Wa B m s,
    ContinuousAt (xp Φ x ρ s) a ∧ RFr (χ := χ) (m := m) R (fun a j => (cw χ m j * (ρ j : ℂ) * Complex.exp (((if χ.colour j = true then 0 else s : ℝ) : ℂ) * Complex.I)) * wp χ a j) (xp Φ x ρ s) a := fun a ha => by
  let f : (B → ℝ) × (ℝ × ℝ) → (B → ℝ) × ℂ := fun a => (fun j => ρ j * a.1 j, ((s + a.2.2 - a.2.1 : ℝ) : ℂ) * Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f a ∈ Po B ×ˢ Sig m := ⟨fun j => mul_pos (hρ j) (ha.1 j), by
    show |(((s + a.2.2 - a.2.1 : ℝ) : ℂ) * Complex.I).im| < (m + 1) * Real.pi / 2
    have e : (((s + a.2.2 - a.2.1 : ℝ) : ℂ) * Complex.I).im = s + a.2.2 - a.2.1 := by simp
    rw [e]; exact ha.2⟩
  have h1 := RFr.comp (f := f) (x_rfr C H _ h0) hf.continuousAt
  have h2 : ContinuousAt (x ∘ f) a := ContinuousAt.comp (g := x) (f := f) (H.lo.at (Po_open.prod (Sig_open m)) h0) hf.continuousAt
  obtain ⟨b1, b2⟩ := rot_rfr C.hR hΦ C.hm (θ := fun a : (B → ℝ) × (ℝ × ℝ) => a.2.1) h2 h1 (by fun_prop)
  refine ⟨b1, b2.congr (Eventually.of_forall fun a' => ?_)⟩
  funext j
  show _ * Qr χ m (f a') j = _
  rw [Qr_cw]
  unfold f Pm wp
  by_cases hj : χ.colour j = true
  · simp only [hj, ite_true]; push_cast; rw [zero_mul, Complex.exp_zero]; ring
  · simp only [hj, Bool.false_eq_true, ite_false]
    have e1 : Complex.exp ((a'.2.1 : ℂ) * Complex.I) * Complex.exp (((s + a'.2.2 - a'.2.1 : ℝ) : ℂ) * Complex.I) = Complex.exp ((s : ℂ) * Complex.I) * Complex.exp ((a'.2.2 : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    push_cast at e1 ⊢
    linear_combination (cw χ m j * ((ρ j : ℂ) * (a'.1 j : ℂ))) * e1

theorem wp_RP {a : (B → ℝ) × (ℝ × ℝ)} (h1 : a.1 ∈ Po B) (h2 : |a.2.1| < Real.pi / 2) (h3 : |a.2.2| < Real.pi / 2) : wp χ a ∈ RP B := fun j => by
  unfold wp
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  refine mul_pos (h1 j) (Real.cos_pos_of_mem_Ioo ?_)
  split_ifs
  · exact abs_lt.1 h2
  · exact abs_lt.1 h3

/-- **THE POLAR FORM OF THE BASE TUBES** -/
theorem ff_polar (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) {k : ℕ} (hk : k ≤ m) :
    ∀ a ∈ Wb B m (sg m k).im, ff cs χ m F ρ k (wp χ a) = oc cs (xp Φ x ρ (sg m k).im a) := by
  have hrc : ∀ j, (ρ j : ℂ) ≠ 0 := fun j => by exact_mod_cast (hρ j).ne'
  have hcc : ∀ j, cw χ m j * (ρ j : ℂ) * Complex.exp (((if χ.colour j = true then 0 else (sg m k).im : ℝ) : ℂ) * Complex.I) ≠ 0 := fun j => mul_ne_zero (mul_ne_zero (cw_ne j) (hrc j)) (Complex.exp_ne_zero _)
  let G : (B → ℂ) → Reg cs := fun u => F k fun j => (dk χ m k j)⁻¹ * ((ρ j : ℂ) * u j)
  have l1 : LO cs χ m (wp χ) (Wb B m (sg m k).im) fun a => G (wp χ a) := by
    have h := lo_diag (χ := χ) (m := m) (lo_of_rfr (R := R) (S := Wb B m (sg m k).im) (q := fun a j => (ρ j : ℂ) * wp χ a j) (x := fun a => G (wp χ a)) fun a ha => ?_) (d := fun j => (ρ j : ℂ)⁻¹) fun j => inv_ne_zero (hrc j)
    · have e : (fun (a : (B → ℝ) × (ℝ × ℝ)) j => (ρ j : ℂ)⁻¹ * ((ρ j : ℂ) * wp χ a j)) = wp χ := by funext u j; exact inv_mul_cancel_left₀ (hrc j) _
      rwa [e] at h
    · obtain ⟨c1, c2⟩ := lo_F C H hρ hk _ (wp_RP (χ := χ) ha.1.1 ha.2.1 ha.2.2)
      exact ⟨ContinuousAt.comp (f := wp χ) c1 wp_cont.continuousAt, RFr.comp (f := wp χ) c2 wp_cont.continuousAt⟩
  have l2 : LO cs χ m (wp χ) (Wb B m (sg m k).im) (xp Φ x ρ (sg m k).im) := by
    have h := lo_diag (χ := χ) (m := m) (lo_of_rfr (R := R) (S := Wb B m (sg m k).im) fun a ha => xp_rfr C hΦ H hρ (sg m k).im a ha.1) (d := fun j => (cw χ m j * (ρ j : ℂ) * Complex.exp (((if χ.colour j = true then 0 else (sg m k).im : ℝ) : ℂ) * Complex.I))⁻¹) fun j => inv_ne_zero (hcc j)
    have e : (fun (a : (B → ℝ) × (ℝ × ℝ)) j => (cw χ m j * (ρ j : ℂ) * Complex.exp (((if χ.colour j = true then 0 else (sg m k).im : ℝ) : ℂ) * Complex.I))⁻¹ * ((cw χ m j * (ρ j : ℂ) * Complex.exp (((if χ.colour j = true then 0 else (sg m k).im : ℝ) : ℂ) * Complex.I)) * wp χ a j)) = wp χ := by
      funext u j; exact inv_mul_cancel_left₀ (hcc j) _
    rwa [e] at h
  have hz : |(sg m k - sg m k).im| < Real.pi / 2 := by rw [sub_self, Complex.zero_im, abs_zero]; positivity
  have m0 : ((one B, (0, 0)) : (B → ℝ) × (ℝ × ℝ)) ∈ Wb B m (sg m k).im := by
    refine ⟨⟨fun _ => one_pos, ?_⟩, ?_, ?_⟩
    · show |(sg m k).im + 0 - 0| < Am m
      rw [add_zero, sub_zero]; exact sg_mem hk hz
    · show |(0 : ℝ)| < _; rw [abs_zero]; positivity
    · show |(0 : ℝ)| < _; rw [abs_zero]; positivity
  have hwp : ∀ v : B → ℝ, ∀ b : ℝ × ℝ, wp χ (v, b) = fun j => Complex.exp (((if χ.colour j = true then b.1 else b.2 : ℝ) : ℂ) * Complex.I) * (v j : ℂ) := fun v b => by funext j; unfold wp; ring
  have hsp : ∀ (b : ℝ × ℝ) (v : B → ℝ), CLBASE.Sp (fun v : B → ℝ => wp χ (v, b)) v := fun b v => CLBASE.sp_of_lines fun j => ⟨Complex.exp (((if χ.colour j = true then b.1 else b.2 : ℝ) : ℂ) * Complex.I), fun t => v + t • (Pi.single j 1 : B → ℝ), Complex.exp_ne_zero _, by fun_prop, by simp, fun t => by
    funext i
    rcases eq_or_ne i j with rfl | hi
    · unfold wp; simp; ring
    · unfold wp; simp [Pi.single_eq_of_ne hi]⟩
  have hf : Continuous fun v : B → ℝ => ((v, (0, 0)) : (B → ℝ) × (ℝ × ℝ)) := by fun_prop
  have hrl : ∀ v ∈ Po B, G (wp χ (v, (0, 0))) = xp Φ x ρ (sg m k).im (v, (0, 0)) := fun v hv => by
    have hv1 : (fun j => ρ j * v j) ∈ Po B := fun j => mul_pos (hρ j) (hv j)
    have e1 : (fun j => (dk χ m k j)⁻¹ * ((ρ j : ℂ) * wp χ (v, (0, 0)) j)) = Pm χ (fun j => ρ j * v j, sg m k) := by
      funext j; rw [← dk_pm]; unfold wp; push_cast; simp
    show F k (fun j => (dk χ m k j)⁻¹ * ((ρ j : ℂ) * wp χ (v, (0, 0)) j)) = _
    rw [e1, H.Fx k hk _ hv1 _ hz]
    unfold xp; dsimp only
    rw [rt_zero hΦ, add_zero, sub_zero, ← sg_of]
  have key := LO.uniq C.hM (Wb_open _) (Wb_convex _).isPreconnected (fun a _ => sp_comp (q := wp χ) (f := fun v : B → ℝ => (v, a.2)) (z := a.1) (by fun_prop) (hsp a.2 a.1)) l1 l2 m0
    (LO.sub (f := fun v : B → ℝ => ((v, (0, 0)) : (B → ℝ) × (ℝ × ℝ))) (z := one B) C.hM (Wb_open _) (Wb_open _) l1 l2 hf.continuousAt m0 m0 (hsp (0, 0) (one B)) ((Po_open.eventually_mem (show one B ∈ Po B from fun _ => one_pos)).mono fun v hv => hrl v hv))
  intro a ha
  exact congrArg (oc cs) (key a ha)

end P

end RKTWO

end

section

open Topology Filter Set

namespace RKTWO

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLHREAL (gf_act wC wC_vc)

open OBEDGE (tube re2c oCh cCh)

open ORTHM (IsEdgeBasism)

open HREALM (EBm IsRealFormm)

open ODDREAL (cw)

open CLBASE (Po Po_open Po_convex one)

open JOINM

open ENDSM (Pm AtP TDo half_o)

open BASEM BELTM

open CLORTH (PP)

open RK2M (Sig Sig_open)

open CLENDS (Kc mem_Kc)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys Pos Tb)

open ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

section P

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}

theorem vcC : Continuous (vc cs) := by
  unfold vc CLHALF.cx; fun_prop

theorem reg_oCh {e : Reg cs} {c : ℂ} {y : B → ℝ} (hy : y ∈ cCh M) (h : vc cs e.1 = c • re2c y) : y ∈ oCh M := fun j => by
  refine lt_of_le_of_ne (hy j) fun h0 => e.2 (cs.simple j) (cs.isReflection_simple j) (ODDEND.vc_inj ?_)
  rw [← wC_vc, h, map_smul, HREALM.wC_simple, OBEDGE.pr_re2c, ← h0, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]

/-- **NO LIMIT AT A MIRROR**: orbits of chamber points (times one number) with `p_j → 0` do not converge to a regular orbit -/
theorem no_lim (C : Cm cs χ m ω p R ψ Φ) {ι : Type*} {l : Filter ι} [l.NeBot] {Y : ι → Reg cs} {y : ι → B → ℝ} {c : ℂ} (hc : c ≠ 0) (hy : ∀ᶠ i in l, y i ∈ oCh M ∧ vc cs (Y i).1 = c • re2c (y i))
    {e₀ : Reg cs} (hl : Tendsto (fun i => oc cs (Y i)) l (𝓝 (oc cs e₀))) {j : B} (hj : Tendsto (fun i => PP p (y i) j) l (𝓝 0)) : False := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  have h1 : ∃ w : W, Tendsto (fun i => w • Y i) U (𝓝 e₀) := by
    by_contra hn
    push Not at hn
    have h2 : ∀ w : W, ∃ N ∈ 𝓝 e₀, ∀ᶠ i in (U : Filter ι), w • Y i ∉ N := fun w => by
      have h3 := hn w
      rw [Filter.tendsto_def] at h3; push Not at h3
      obtain ⟨N, hN, h4⟩ := h3
      exact ⟨N, hN, Ultrafilter.compl_mem_iff_notMem.2 h4⟩
    choose N hN hNU using h2
    have h5 : (⋂ w, N w) ∈ 𝓝 e₀ := Filter.iInter_mem.2 hN
    have h6 := (hl.mono_left hU).eventually ((oc_quot cs).isOpenMap.image_mem_nhds h5)
    have h7 : ∀ᶠ i in (U : Filter ι), ∀ w : W, w • Y i ∉ N w := Filter.eventually_all.2 hNU
    obtain ⟨i, ⟨u, hu, hui⟩, h8⟩ := (h6.and h7).exists
    obtain ⟨g, hg⟩ := (oc_eq cs).1 hui
    exact h8 g (by rw [show g • Y i = u from Subtype.ext hg]; exact mem_iInter.1 hu g)
  obtain ⟨w, hw⟩ := h1
  have h2 : Tendsto Y U (𝓝 (w⁻¹ • e₀)) := by
    have := ((continuous_const_smul w⁻¹ : Continuous fun e : Reg cs => w⁻¹ • e).tendsto e₀).comp hw
    refine this.congr fun i => ?_
    exact inv_smul_smul w (Y i)
  have h3 : Tendsto (fun i => vc cs (Y i).1) U (𝓝 (vc cs (w⁻¹ • e₀ : Reg cs).1)) := ((vcC.comp continuous_subtype_val).tendsto _).comp h2
  have hyU : ∀ᶠ i in (U : Filter ι), y i ∈ oCh M ∧ vc cs (Y i).1 = c • re2c (y i) := hU hy
  have h4 : Tendsto (fun i => re2c (y i)) U (𝓝 (c⁻¹ • vc cs (w⁻¹ • e₀ : Reg cs).1)) := by
    refine (h3.const_smul c⁻¹).congr' ?_
    filter_upwards [hyU] with i hi
    rw [hi.2, smul_smul, inv_mul_cancel₀ hc, one_smul]
  set z := c⁻¹ • vc cs (w⁻¹ • e₀ : Reg cs).1 with hz
  have h5 : Tendsto y U (𝓝 fun j => (z j).re) := tendsto_pi_nhds.2 fun j => (Complex.continuous_re.tendsto _).comp ((continuous_apply j).tendsto _ |>.comp h4)
  have h6 : re2c (fun j => (z j).re) = z := by
    refine tendsto_nhds_unique (((show Continuous (re2c (B := B)) by unfold re2c; fun_prop).tendsto _).comp h5) h4
  have hcl : IsClosed (cCh M) := by
    have : cCh M = ⋂ j, {x : B → ℝ | 0 ≤ OBEDGE.prR M (simpleRoot j) x} := by ext x; simp [cCh]
    rw [this]; exact isClosed_iInter fun j => isClosed_le continuous_const (OBEDGE.prR M _).continuous
  have h7 : (fun j => (z j).re) ∈ cCh M := hcl.mem_of_tendsto h5 (hyU.mono fun i hi j => (hi.1 j).le)
  have h8 : (fun j => (z j).re) ∈ oCh M := reg_oCh (e := w⁻¹ • e₀) (c := c) h7 (by rw [h6, hz, smul_smul, mul_inv_cancel₀ hc, one_smul])
  have h9 := (ORTHM.PP_cont cs C.ho.pos C.hM C.hω C.hp) _ h7
  have h10 : Tendsto (fun i => PP p (y i)) U (𝓝 (PP p fun j => (z j).re)) := h9.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h5, hyU.mono fun i hi j => (hi.1 j).le⟩)
  have h11 := tendsto_nhds_unique ((tendsto_pi_nhds.1 h10) j) (hj.mono_left hU)
  exact ((ORTHM.PP_open cs C.ho.pos C.hM C.hω C.hp h7).1 h8 j).ne' h11

/-- the exponential coordinates -/
noncomputable def Ex (t : B → ℂ) : B → ℂ := fun j => Complex.exp (t j)

theorem Ex_op (t : B → ℂ) : OpAt (Ex (B := B)) t := by
  have h := Nn_op (K := (Finset.univ : Finset B)) (ρ := fun _ => 1) (fun _ => one_pos) (one_ne_zero (α := ℂ)) t
  have e : Nn (Finset.univ : Finset B) (fun _ => 1) 1 = Ex := by funext t j; unfold Nn Ex; simp
  rwa [e] at h

variable {tn fn : B} (ht : χ.colour tn = true) (hf : χ.colour fn = false) (hB : ∀ i : B, i = fn ∨ i = tn)

/-- the polar parameters of `exp t` -/
noncomputable def pa (tn fn : B) (t : B → ℂ) : (B → ℝ) × (ℝ × ℝ) := (fun j => Real.exp (t j).re, ((t tn).im, (t fn).im))

theorem pa_cont : Continuous (pa tn fn) := by unfold pa; fun_prop

include ht hf hB in
theorem wp_pa (t : B → ℂ) : wp χ (pa tn fn t) = Ex t := by
  funext j
  unfold wp pa Ex
  conv_rhs => rw [← Complex.re_add_im (t j), Complex.exp_add]
  rcases hB j with rfl | rfl
  · simp [hf]
  · simp [ht]

include ht hf hB in
/-- **NO EXTENSION OVER A MIRROR END** (rank two): the tube `ff m` has no flat extension over the real point with the coordinates `1` at `k` and `0` at `e` -/
theorem no_ext (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) {k e : B} (hke : k ≠ e) {g : (B → ℂ) → Orb cs}
    (hg : Flm cs χ m R g fun j => if j = k then 1 else 0) (hev : ∀ τ : ℝ, 0 < τ → τ < 1 → g =ᶠ[𝓝 fun j => if j = k then 1 else (τ : ℂ)] ff cs χ m F ρ m) : False := by
  have hft : fn ≠ tn := fun h => by rw [h, ht] at hf; exact Bool.noConfusion hf
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpi := Real.pi_pos
  have hor : ∀ j, j = k ∨ j = e := fun j => by
    rcases hB j with rfl | rfl <;> rcases hB k with rfl | rfl <;> rcases hB e with rfl | rfl <;> simp_all
  obtain ⟨N, hN, hzN, hgN⟩ := hg
  have hNn := hN.mem_nhds hzN
  obtain ⟨δ, r, hδ, hbox⟩ : ∃ δ r : ℝ, 0 < δ ∧ ∀ t : B → ℂ, ‖t k‖ < δ → (t e).re < r → Ex t ∈ N := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hN _ hzN
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), dist (Complex.exp z) 1 < ε := by
      have := Complex.continuous_exp.tendsto 0
      rw [Complex.exp_zero] at this
      exact this.eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨δ, Real.log ε, hδ, fun t h3 h4 => hb ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    rcases hor j with rfl | rfl
    · rw [if_pos rfl]; exact h2 (by rwa [dist_zero_right])
    · rw [if_neg hke.symm, dist_zero_right]; unfold Ex
      rw [Complex.norm_exp]; exact (Real.lt_log_iff_exp_lt hε).1 h4
  let S : Set (B → ℂ) := {t | ‖t k‖ < δ ∧ (t e).re < r ∧ |(sg m m).im + (t fn).im - (t tn).im| < Am m}
  have hSo : IsOpen S := by
    have h1 : IsOpen {t : B → ℂ | ‖t k‖ < δ} := isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {t : B → ℂ | (t e).re < r} := isOpen_lt (by fun_prop) continuous_const
    have h3 : IsOpen {t : B → ℂ | |(sg m m).im + (t fn).im - (t tn).im| < Am m} := isOpen_lt (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  have hSc : Convex ℝ S := by
    show Convex ℝ ({t : B → ℂ | ‖t k‖ < δ} ∩ ({t : B → ℂ | (t e).re < r} ∩ {t : B → ℂ | |(sg m m).im + (t fn).im - (t tn).im| < Am m}))
    refine Convex.inter ?_ (Convex.inter ?_ (abs_convex (fun t : B → ℂ => (sg m m).im + (t fn).im - (t tn).im) (fun x y a b h => ?_) _))
    · have := (convex_ball (0 : ℂ) δ).is_linear_preimage (f := fun t : B → ℂ => t k) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      convert this using 1; ext t; simp
    · exact (convex_halfSpace_re_lt r).is_linear_preimage (f := fun t : B → ℂ => t e) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      linear_combination -(sg m m).im * h
  have hExc : Continuous (Ex (B := B)) := by unfold Ex; fun_prop
  have hsm : (sg m m).im = m * Real.pi / 2 := sg_imm
  have hcw : ∀ j, cw χ m j * (ρ j : ℂ) * Complex.exp (((if χ.colour j = true then 0 else (sg m m).im : ℝ) : ℂ) * Complex.I) = ((if χ.colour j = true then ρ j else -ρ j : ℝ) : ℂ) := fun j => by
    unfold cw
    by_cases hj : χ.colour j = true
    · simp [hj]
    · simp only [hj, Bool.false_eq_true, ite_false]
      rw [hsm, ← I_exp]; push_cast; linear_combination (ρ j : ℂ) * I_sq_pow C.ho
  let Y₁ : (B → ℂ) → Orb cs := fun t => oc cs (xp Φ x ρ (sg m m).im (pa tn fn t))
  have hY₁ : ∀ t ∈ S, Loc (Flm cs χ m R) Ex Y₁ t := fun t ht' => by
    have hw : pa tn fn t ∈ Wa B m (sg m m).im := ⟨fun j => Real.exp_pos _, ht'.2.2⟩
    obtain ⟨b1, b2⟩ := xp_rfr C hΦ H hρ (sg m m).im _ hw
    have b3 := RFr.comp (f := pa tn fn) b2 pa_cont.continuousAt
    have hd : ∀ j, (if χ.colour j = true then ρ j else -ρ j) ≠ 0 := fun j => by split_ifs; exacts [(hρ j).ne', neg_ne_zero.2 (hρ j).ne']
    have b4 := RFr.diag C.hR b3 (d := fun j => (if χ.colour j = true then ρ j else -ρ j)⁻¹) fun j => inv_ne_zero (hd j)
    refine loc_of_rfr C.hM C.hR (ContinuousAt.comp (f := pa tn fn) b1 pa_cont.continuousAt) (b4.congr (Eventually.of_forall fun t' => ?_))
    funext j
    show ((_ : ℝ) : ℂ) * ((cw χ m j * (ρ j : ℂ) * _) * wp χ (pa tn fn t') j) = Ex t' j
    rw [hcw, wp_pa ht hf hB, Complex.ofReal_inv, inv_mul_cancel_left₀ (by exact_mod_cast hd j)]
  have hY₂ : ∀ t ∈ S, Loc (Flm cs χ m R) Ex (fun t => g (Ex t)) t := fun t ht' => ⟨g, ⟨N, hN, hbox t ht'.1 ht'.2.1, hgN⟩, Eventually.of_forall fun _ => rfl⟩
  let r₀ : ℝ := min r 0 - 1
  have hr₀ : r₀ < r ∧ r₀ < 0 := ⟨by have := min_le_left r 0; show min r 0 - 1 < r; linarith, by have := min_le_right r 0; show min r 0 - 1 < 0; linarith⟩
  let t₀ : B → ℂ := fun j => if j = k then 0 else (r₀ : ℂ)
  have him : ∀ j, (t₀ j).im = 0 := fun j => by show (if j = k then (0 : ℂ) else (r₀ : ℂ)).im = 0; split_ifs <;> simp
  have hA0 : |(sg m m).im + 0 - 0| < Am m := by
    rw [hsm, add_zero, sub_zero, abs_of_nonneg (by positivity)]; unfold Am; linarith
  have ht₀ : t₀ ∈ S := ⟨by show ‖(if k = k then (0 : ℂ) else _)‖ < δ; rw [if_pos rfl, norm_zero]; exact hδ, by show (if e = k then (0 : ℂ) else (r₀ : ℂ)).re < r; rw [if_neg hke.symm]; simpa using hr₀.1, by rw [him, him]; exact hA0⟩
  have hE0 : Ex t₀ = fun j => if j = k then 1 else ((Real.exp r₀ : ℝ) : ℂ) := by
    funext j; show Complex.exp (if j = k then 0 else (r₀ : ℂ)) = _
    split_ifs <;> simp
  have h0 : Y₁ =ᶠ[𝓝 t₀] fun t => g (Ex t) := by
    have h1 := hev (Real.exp r₀) (Real.exp_pos _) (by rw [Real.exp_lt_one_iff]; exact hr₀.2)
    rw [← hE0] at h1
    have h2 : pa tn fn t₀ ∈ Wb B m (sg m m).im := by
      refine ⟨⟨fun j => Real.exp_pos _, by show |(sg m m).im + (t₀ fn).im - (t₀ tn).im| < _; rw [him, him]; exact hA0⟩, ?_, ?_⟩
      · show |(t₀ tn).im| < _; rw [him, abs_zero]; positivity
      · show |(t₀ fn).im| < _; rw [him, abs_zero]; positivity
    filter_upwards [hExc.continuousAt.eventually h1, pa_cont.continuousAt.eventually ((Wb_open (B := B) (m := m) (sg m m).im).mem_nhds h2)] with t c1 c2
    rw [c1, ← wp_pa ht hf hB]; exact (ff_polar C hΦ H hρ le_rfl _ c2).symm
  have key := loc_uniq (flat_sys C.hM C.hR) hSo hSc.isPreconnected (fun a _ => hExc.continuousAt) (fun a _ => Ex_op a) hY₁ hY₂ ht₀ h0
  let β : ℝ := if χ.colour e = true then m * Real.pi / 2 else -(m * Real.pi / 2)
  let T : ℝ → B → ℂ := fun n j => if j = k then 0 else ((-n : ℝ) : ℂ) + (β : ℂ) * Complex.I
  have hTi : ∀ n j, (T n j).im = if j = k then 0 else β := fun n j => by show (if j = k then (0 : ℂ) else _).im = _; split_ifs <;> simp
  have hTr : ∀ n j, (T n j).re = if j = k then 0 else -n := fun n j => by show (if j = k then (0 : ℂ) else _).re = _; split_ifs <;> simp
  have hσ : ∀ n, (sg m m).im + (T n fn).im - (T n tn).im = 0 := fun n => by
    rw [hTi, hTi, hsm]
    rcases hor fn with h | h <;> rcases hor tn with h' | h'
    · exact absurd (h.trans h'.symm) hft
    · have : β = m * Real.pi / 2 := if_pos (h' ▸ ht)
      rw [if_pos h, if_neg fun h2 => hke (h2.symm.trans h'), this]; ring
    · have : β = -(m * Real.pi / 2) := if_neg (by rw [← h, hf]; exact Bool.false_ne_true)
      rw [if_pos h', if_neg fun h2 => hke (h2.symm.trans h), this]; ring
    · exact absurd (h.trans h'.symm) hft
  have hTS : ∀ᶠ n in atTop, T n ∈ S := by
    filter_upwards [eventually_gt_atTop (-r)] with n hn
    refine ⟨by show ‖(if k = k then (0 : ℂ) else _)‖ < δ; rw [if_pos rfl, norm_zero]; exact hδ, by rw [hTr, if_neg hke.symm]; linarith, by rw [hσ, abs_zero]; exact Am_pos⟩
  obtain ⟨e₀, he₀⟩ := oc_surj cs (g fun j => if j = k then 1 else 0)
  have hTl : Tendsto (fun n => Ex (T n)) atTop (𝓝 fun j => if j = k then 1 else 0) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    by_cases hj : j = k
    · have : (fun n => Ex (T n) j) = fun _ => 1 := by funext n; show Complex.exp (if j = k then 0 else _) = 1; rw [if_pos hj, Complex.exp_zero]
      rw [this, if_pos hj]; exact tendsto_const_nhds
    · rw [if_neg hj, tendsto_zero_iff_norm_tendsto_zero]
      have : (fun n => ‖Ex (T n) j‖) = fun n => Real.exp (-n) := by funext n; unfold Ex; rw [Complex.norm_exp, hTr, if_neg hj]
      rw [this]; exact Real.tendsto_exp_neg_atTop_nhds_zero
  have hv : ∀ n, (fun j => ρ j * Real.exp (T n j).re) ∈ Po B := fun n j => mul_pos (hρ j) (Real.exp_pos _)
  choose y y1 y2 y3 using fun n => H.at' _ (hv n) 0
  let θ : ℝ := if tn = k then 0 else β
  refine no_lim C (l := atTop) (Y := fun n => rt Φ θ (x (fun j => ρ j * Real.exp (T n j).re, ((0 : ℝ) : ℂ)))) (y := y) (c := Complex.exp (((2 * θ / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)) (Complex.exp_ne_zero _) (Eventually.of_forall fun n => ⟨y1 n, by rw [rt_vc hΦ, y2]⟩) (e₀ := e₀) (j := e) ?_ ?_
  · rw [he₀]
    refine ((hgN.1.continuousAt hNn).tendsto.comp hTl).congr' ?_
    filter_upwards [hTS] with n hn
    rw [Function.comp_apply, ← key _ hn]
    show oc cs (rt Φ (T n tn).im (x (fun j => ρ j * Real.exp (T n j).re, (((sg m m).im + (T n fn).im - (T n tn).im : ℝ) : ℂ) * Complex.I))) = _
    rw [hσ, hTi, Complex.ofReal_zero, zero_mul]
  · have : (fun n => PP p (y n) e) = fun n => ρ e * Real.exp (-n) := by
      funext n; rw [y3, Real.exp_zero, one_mul, ite_self]; show ρ e * Real.exp (T n e).re = _; rw [hTr, if_neg hke.symm]
    rw [this]; simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (ρ e)

end P

end RKTWO

end

section

open Topology Filter Set

namespace RKTWO

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLHREAL (gf_act wC wC_vc)

open OBEDGE (tube re2c oCh cCh)

open ORTHM (IsEdgeBasism)

open HREALM (EBm IsRealFormm)

open ODDREAL (cw)

open CLBASE (Po Po_open Po_convex one)

open JOINM

open ENDSM (Pm AtP TDo half_o)

open BASEM BELTM

open CLORTH (PP)

open RK2M (Sig Sig_open)

open CLENDS (Kc mem_Kc)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys Pos Tb)

open ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

section Abs

variable {B : Type} [Fintype B] [DecidableEq B] {X : Type*} {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q : ℝ → X → X}

variable {k e : B} (hke : k ≠ e) (hor : ∀ j : B, j = k ∨ j = e)

theorem Q_inj (hQ : ActSys Fl roA Q) (t : ℝ) {a b : X} (h : Q t a = Q t b) : a = b := by
  have h1 := congrArg (Q (-t)) h
  rwa [← hQ.Cadd, ← hQ.Cadd, neg_add_cancel, hQ.C0, hQ.C0] at h1

/-- the real linear map `w_k ↦ a w_k`, `w_e ↦ b w_e + c w_k` -/
def L2 (k : B) (a b c : ℝ) (w : B → ℂ) : B → ℂ := fun j => if j = k then (a : ℂ) * w k else (b : ℂ) * w j + (c : ℂ) * w k

include hke hor in
theorem fl_L2 (hL : LinSys Fl) {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {f : (B → ℂ) → X} {w : B → ℂ} (h : Fl f (L2 k a b c w)) : Fl (fun v => f (L2 k a b c v)) w := by
  let T : ℝ → ℝ → ℝ → Matrix B B ℝ := fun a b c i j => if i = k then (if j = k then a else 0) else if j = k then c else b
  have hs : ∀ {A : Type} [AddCommMonoid A] (u : B → A), ∑ j, u j = u k + u e := fun u => Fintype.sum_eq_add k e hke fun x hx => absurd (hor x) (not_or.2 hx)
  have e1 : ∀ (a b c : ℝ) (v : B → ℂ), (fun i => ∑ j, (T a b c i j : ℂ) * v j) = L2 k a b c v := fun a b c v => by
    funext i; rw [hs]; unfold L2 T
    rcases hor i with rfl | rfl
    · simp [hke.symm]
    · simp [hke.symm]; ring
  have h1 := hL (T a b c) (T a⁻¹ b⁻¹ (-(c * a⁻¹ * b⁻¹))) (by
    ext i j
    rw [Matrix.mul_apply, hs, Matrix.one_apply]; unfold T
    rcases hor i with rfl | rfl <;> rcases hor j with rfl | rfl
    · simp [hke.symm, ha]
    · simp [hke, hke.symm]
    · simp [hke, hke.symm]; field_simp; ring
    · simp [hke, hke.symm, hb]) f w (by rw [e1]; exact h)
  simpa only [e1] using h1

theorem L2_cont (a b c : ℝ) : Continuous (L2 (B := B) k a b c) := by
  refine continuous_pi fun j => ?_
  unfold L2; split_ifs <;> fun_prop

theorem L2_add (a b c : ℝ) (v w : B → ℂ) : L2 k a b c (v + w) = L2 k a b c v + L2 k a b c w := by
  funext j; unfold L2; simp only [Pi.add_apply]; split_ifs <;> ring

theorem L2_smul (a b c r : ℝ) (v : B → ℂ) : L2 k a b c (r • v) = r • L2 k a b c v := by
  funext j; unfold L2; simp only [Pi.smul_apply, Complex.real_smul]; split_ifs <;> ring

include hke in
theorem L2_inv {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (w : B → ℂ) : L2 k a⁻¹ b⁻¹ (-(c * a⁻¹ * b⁻¹)) (L2 k a b c w) = w := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  funext j; unfold L2
  by_cases hj : j = k
  · subst hj; simp [ha']
  · simp only [hj, ite_true, ite_false]; push_cast; field_simp; ring

include hke in
theorem L2_inv' {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (w : B → ℂ) : L2 k a b c (L2 k a⁻¹ b⁻¹ (-(c * a⁻¹ * b⁻¹)) w) = w := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  funext j; unfold L2
  by_cases hj : j = k
  · subst hj; simp [ha']
  · simp only [hj, ite_true, ite_false]; push_cast; field_simp; ring

/-- `diag` -/
noncomputable def Dg (d : B → ℝ) (w : B → ℂ) : B → ℂ := fun j => (d j : ℂ) * w j

theorem flS1 (c : B → B → ℝ) (w : B → ℂ) (j : B) : flS {k} c w j = if j = k then -w k else w j + (c j k : ℂ) * w k := by
  unfold flS; simp only [Finset.mem_singleton, Finset.sum_singleton]
  split_ifs with h
  · rw [h]
  · rfl

theorem hat1 (f : (B → ℂ) → X) (w : B → ℂ) : ODDEND.hat Q 1 f w = Q (1 * (Real.pi / 2)) (f fun j => -Complex.I * w j) := by
  unfold ODDEND.hat; rw [ODDEND.roA_q (Or.inl rfl)]
  congr 2; funext j; simp

include hke hor in
theorem mem_cone {c : B → B → ℝ} {w : B → ℂ} (h1 : w ∈ RP B) (h2 : (w k).im < 0) (h3 : 0 < (w e).im + c e k * (w k).im) : w ∈ Tb (Pos B) (KS 1 {k} c) := by
  refine ⟨h1, fun j hj => ?_, fun j hj => ?_⟩
  · rw [Finset.mem_singleton.1 hj]; show 1 * (w k).im < 0; rw [one_mul]; exact h2
  · have : j = e := (hor j).resolve_left fun h => hj (Finset.mem_singleton.2 h)
    subst this
    show 0 < 1 * ((w j).im + ∑ i ∈ {k}, c j i * (w i).im)
    rw [one_mul, Finset.sum_singleton]; exact h3

include hke hor in
/-- from `f₀ = g₀ ∘ D` to `f₁ = g₁ ∘ S` -/
theorem fit_fwd (hQ : ActSys Fl roA Q) {c : B → B → ℝ} {f₀ f₁ g₀ g₁ : (B → ℂ) → X} (hf : Fit Q 1 {k} c f₀ f₁) (hg : Fit Q 1 {k} c g₀ g₁) {d : B → ℝ} (hd : ∀ j, 0 < d j) (h0 : ∀ w ∈ RP B, f₀ w = g₀ (Dg d w)) {u : B → ℂ}
    (h1 : u ∈ RP B) (h2 : L2 k (d k) (d e) (c e k * (d e - d k)) u ∈ RP B) (h3 : 0 < (u k).im) (h4 : (u e).im + c e k * (u k).im < 0) : f₁ u = g₁ (L2 k (d k) (d e) (c e k * (d e - d k)) u) := by
  let w : B → ℂ := flS {k} c fun j => Complex.I * u j
  have hwk : w k = -(Complex.I * u k) := by show flS {k} c _ k = _; rw [flS1, if_pos rfl]
  have hwe : w e = Complex.I * u e + (c e k : ℂ) * (Complex.I * u k) := by show flS {k} c _ e = _; rw [flS1, if_neg hke.symm]
  have hw : w ∈ RP B := fun j => by
    rcases hor j with rfl | rfl
    · rw [hwk]; simpa using h3
    · rw [hwe]; simp; linarith
  have w1 : w ∈ Tb (Pos B) (KS 1 {k} c) := mem_cone hke hor hw (by rw [hwk]; simpa using h1 k) (by rw [hwk, hwe]; simp; exact h1 e)
  have hse := h2 e
  have w2 : Dg d w ∈ Tb (Pos B) (KS 1 {k} c) := by
    refine mem_cone hke hor (fun j => ?_) ?_ ?_
    · show 0 < ((d j : ℂ) * w j).re; rw [Complex.re_ofReal_mul]; exact mul_pos (hd j) (hw j)
    · show ((d k : ℂ) * w k).im < 0; rw [Complex.im_ofReal_mul]; exact mul_neg_of_pos_of_neg (hd k) (by rw [hwk]; simpa using h1 k)
    · show 0 < ((d e : ℂ) * w e).im + c e k * ((d k : ℂ) * w k).im
      unfold L2 at hse; rw [if_neg hke.symm] at hse
      rw [hwk, hwe]; simp at hse ⊢; linarith
  have h5 := hf w w1
  rw [h0 w hw, hg _ w2, hat1, hat1] at h5
  have h6 := (Q_inj hQ _ h5).symm
  have e1 : (fun j => -Complex.I * flS {k} c w j) = u := by
    funext j; rw [flS1]
    rcases hor j with rfl | rfl
    · rw [if_pos rfl, hwk]; linear_combination -(u j) * Complex.I_sq
    · rw [if_neg hke.symm, hwk, hwe]; linear_combination -(u j) * Complex.I_sq
  have e2 : (fun j => -Complex.I * flS {k} c (Dg d w) j) = L2 k (d k) (d e) (c e k * (d e - d k)) u := by
    funext j; rw [flS1]; unfold Dg L2
    rcases hor j with rfl | rfl
    · rw [if_pos rfl, if_pos rfl, hwk]; linear_combination -(d j : ℂ) * (u j) * Complex.I_sq
    · rw [if_neg hke.symm, if_neg hke.symm, hwk, hwe]; push_cast
      linear_combination -((d j : ℂ) * u j + (d j : ℂ) * c j k * u k - c j k * d k * u k) * Complex.I_sq
  rwa [e1, e2] at h6

include hke hor in
/-- from `f₁ = g₁ ∘ D` to `f₀ = g₀ ∘ S` -/
theorem fit_bwd {c : B → B → ℝ} {f₀ f₁ g₀ g₁ : (B → ℂ) → X} (hf : Fit Q 1 {k} c f₀ f₁) (hg : Fit Q 1 {k} c g₀ g₁) {d : B → ℝ} (hd : ∀ j, 0 < d j) (h0 : ∀ w ∈ RP B, f₁ w = g₁ (Dg d w)) {w : B → ℂ}
    (h1 : w ∈ RP B) (h2 : L2 k (d k) (d e) (c e k * (d e - d k)) w ∈ RP B) (h3 : (w k).im < 0) (h4 : 0 < (w e).im + c e k * (w k).im) : f₀ w = g₀ (L2 k (d k) (d e) (c e k * (d e - d k)) w) := by
  have w1 := mem_cone (c := c) hke hor h1 h3 h4
  have w2 : L2 k (d k) (d e) (c e k * (d e - d k)) w ∈ Tb (Pos B) (KS 1 {k} c) := by
    refine mem_cone hke hor h2 ?_ ?_
    · unfold L2; rw [if_pos rfl, Complex.im_ofReal_mul]; exact mul_neg_of_pos_of_neg (hd k) h3
    · have := mul_pos (hd e) h4
      unfold L2; rw [if_neg hke.symm, if_pos rfl]; simp; linarith
  rw [hf w w1, hg _ w2, hat1, hat1, h0]
  · congr 2; funext j; unfold Dg; simp only [flS1]; unfold L2
    rcases hor j with rfl | rfl
    · simp only [ite_true]; ring
    · simp only [hke.symm, ite_true, ite_false]; push_cast; ring
  · intro j
    simp only [flS1]
    rcases hor j with rfl | rfl
    · rw [if_pos rfl]; simpa using h3
    · rw [if_neg hke.symm]; simp; exact h4

end Abs

section P

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}

variable {tn fn : B} (ht : χ.colour tn = true) (hf : χ.colour fn = false) (hB : ∀ i : B, i = fn ∨ i = tn)

include ht hf hB in
/-- a full tube that is `ff m ∘ S` near one point: `d_k ≤ d_e` -/
theorem le_of_ext (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) {k e : B} (hke : k ≠ e) {f : (B → ℂ) → Orb cs} (hfl : ∀ w ∈ RP B, Flm cs χ m R f w)
    {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) {o : B → ℂ} (h1 : o ∈ RP B) (h2 : L2 k a b (γ * (b - a)) o ∈ RP B) (h3 : f =ᶠ[𝓝 o] fun w => ff cs χ m F ρ m (L2 k a b (γ * (b - a)) w)) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hor : ∀ j, j = k ∨ j = e := fun j => by
    rcases hB j with rfl | rfl <;> rcases hB k with rfl | rfl <;> rcases hB e with rfl | rfl <;> simp_all
  set c := γ * (b - a) with hc
  have hc0 : c < 0 := mul_neg_of_pos_of_neg hγ (by linarith)
  let T : (B → ℂ) → B → ℂ := L2 k a⁻¹ b⁻¹ (-(c * a⁻¹ * b⁻¹))
  have hT : Continuous T := L2_cont _ _ _
  have hc1 : 0 < -(c * a⁻¹ * b⁻¹) := by
    have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc0 (inv_pos.2 ha)) (inv_pos.2 hb); linarith
  let g : (B → ℂ) → Orb cs := fun w => f (T w)
  have hgf : ∀ w, T w ∈ RP B → Flm cs χ m R g w := fun w hw => fl_L2 hke hor (lin_sys C.hR) (inv_ne_zero ha.ne') (inv_ne_zero hb.ne') (hfl _ hw)
  have hz : ∀ τ : ℝ, 0 ≤ τ → T (fun j => if j = k then 1 else (τ : ℂ)) ∈ RP B := fun τ hτ j => by
    show 0 < (L2 k a⁻¹ b⁻¹ (-(c * a⁻¹ * b⁻¹)) (fun j => if j = k then 1 else (τ : ℂ)) j).re
    unfold L2
    rcases hor j with rfl | rfl
    · simp only [ite_true, mul_one, Complex.ofReal_re]; exact inv_pos.2 ha
    · simp only [hke.symm, ite_true, ite_false, mul_one]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
      have := mul_nonneg (inv_pos.2 hb).le hτ; linarith
  let A : Set (B → ℂ) := RP B ∩ T ⁻¹' RP B
  have hAo : IsOpen A := RP_open.inter (RP_open.preimage hT)
  have hAc : Convex ℝ A := RP_convex.inter (RP_convex.is_linear_preimage ⟨L2_add _ _ _, L2_smul _ _ _⟩)
  have hs : T (L2 k a b c o) = o := L2_inv hke ha.ne' hb.ne' o
  have hsA : L2 k a b c o ∈ A := ⟨h2, by show T _ ∈ RP B; rw [hs]; exact h1⟩
  have h4 : g =ᶠ[𝓝 (L2 k a b c o)] ff cs χ m F ρ m := by
    have h5 : Tendsto T (𝓝 (L2 k a b c o)) (𝓝 o) := by have := hT.tendsto (L2 k a b c o); rwa [hs] at this
    filter_upwards [h5.eventually h3] with w hw
    show f (T w) = _
    rw [hw]; exact congrArg _ (L2_inv' hke ha.ne' hb.ne' w)
  have key := loc_uniq (flat_sys C.hM C.hR) hAo hAc.isPreconnected (q := fun w => w) (fun a _ => continuousAt_id) (fun a _ V hV => by simpa using hV)
    (Y := g) (Y' := ff cs χ m F ρ m) (fun w hw => ⟨g, hgf w hw.2, Eventually.of_forall fun _ => rfl⟩) (fun w hw => ⟨_, ff_fl C H hρ le_rfl w hw.1, Eventually.of_forall fun _ => rfl⟩) hsA h4
  refine no_ext ht hf hB C hΦ H hρ hke (g := g) (hgf _ (by simpa using hz 0 le_rfl)) fun τ h0 _ => ?_
  have hzA : (fun j => if j = k then 1 else (τ : ℂ)) ∈ A := ⟨fun j => by show 0 < (if j = k then (1 : ℂ) else (τ : ℂ)).re; split_ifs; exacts [by simp, by simpa using h0], hz τ h0.le⟩
  filter_upwards [hAo.mem_nhds hzA] with w hw using key w hw

end P

end RKTWO

end

section

open Topology Filter Set

namespace RKTWO

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLHREAL (gf_act wC wC_vc)

open OBEDGE (tube re2c oCh cCh)

open ORTHM (IsEdgeBasism)

open HREALM (EBm IsRealFormm)

open ODDREAL (cw)

open CLBASE (Po Po_open Po_convex one)

open JOINM

open ENDSM (Pm AtP TDo half_o)

open BASEM BELTM

open CLORTH (PP)

open RK2M (Sig Sig_open)

open CLENDS (Kc mem_Kc)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys Pos Tb)

open ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

section P

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem cr_cont : Continuous (re2c (B := B)) := by unfold re2c; fun_prop

theorem flm_lo (hM : IsIrreducible M) {f : (B → ℂ) → Orb cs} {w₀ : B → ℂ} (h : Flm cs χ m R f w₀) {φ : OpenPartialHomeomorph (Reg cs) (Orb cs)} (hφ : oc cs = φ) (h0 : f w₀ ∈ φ.target) :
    ∃ δ > 0, LO cs χ m (fun w => w) (Metric.ball w₀ δ) (fun w => φ.symm (f w)) ∧ ∀ w ∈ Metric.ball w₀ δ, f w = oc cs (φ.symm (f w)) := by
  obtain ⟨N, hN, hw, hT⟩ := h
  have hc : ContinuousAt f w₀ := hT.1.continuousAt (hN.mem_nhds hw)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hN.mem_nhds hw) (hc.preimage_mem_nhds (φ.open_target.mem_nhds h0)))
  have hoc : ∀ w ∈ Metric.ball w₀ δ, f w = oc cs (φ.symm (f w)) := fun w hw => by rw [hφ]; exact (φ.right_inv (hb hw).2).symm
  have hcs : ∀ w ∈ Metric.ball w₀ δ, ContinuousAt (fun w => φ.symm (f w)) w := fun w hw =>
    ContinuousAt.comp (g := φ.symm) (f := f) (φ.continuousAt_symm (hb hw).2) (hT.1.continuousAt (hN.mem_nhds (hb hw).1))
  refine ⟨δ, hδ, ⟨fun w hw => (hcs w hw).continuousWithinAt, fun w hw => ?_⟩, hoc⟩
  obtain ⟨g, ⟨g1, g2, g3⟩, -⟩ := hT.2 w (hb hw).1 _ (hoc w hw)
  refine ⟨g, g2, ?_⟩
  filter_upwards [(continuousAt_id.prodMk (hcs w hw)).eventually g3, Metric.isOpen_ball.mem_nhds hw] with v hv hvb
  exact hv (hoc v hvb)

/-- **two flat maps with the same values at the real points near a real point are equal near it** -/
theorem flm_real (hM : IsIrreducible M) {f f' : (B → ℂ) → Orb cs} {v₀ : B → ℝ} (h : Flm cs χ m R f (re2c v₀)) (h' : Flm cs χ m R f' (re2c v₀)) (he : ∀ᶠ v in 𝓝 v₀, f (re2c v) = f' (re2c v)) : f =ᶠ[𝓝 (re2c v₀)] f' := by
  obtain ⟨e₀, he₀⟩ := oc_surj cs (f (re2c v₀))
  obtain ⟨φ, h1, h2⟩ := (CLDISC.oc_cov (cs := cs) hM χ).isLocalHomeomorph e₀
  have h3 : f (re2c v₀) ∈ φ.target := by rw [← he₀, h2]; exact φ.map_source h1
  have h3' : f' (re2c v₀) ∈ φ.target := by rw [← he.self_of_nhds]; exact h3
  obtain ⟨δ, hδ, l1, o1⟩ := flm_lo hM h h2 h3
  obtain ⟨δ', hδ', l2, o2⟩ := flm_lo hM h' h2 h3'
  have hsp : CLBASE.Sp ((fun w : B → ℂ => w) ∘ fun v : B → ℝ => re2c v) v₀ := CLBASE.sp_of_lines fun j => ⟨1, fun t => v₀ + t • (Pi.single j 1 : B → ℝ), one_ne_zero, by fun_prop, by simp, fun t => by
    funext i
    rcases eq_or_ne i j with rfl | hi
    · simp [re2c]
    · simp [re2c, Pi.single_eq_of_ne hi]⟩
  have hsh := LO.sub (f := fun v : B → ℝ => re2c v) (z := v₀) hM Metric.isOpen_ball Metric.isOpen_ball l1 l2 cr_cont.continuousAt (Metric.mem_ball_self hδ) (Metric.mem_ball_self hδ') hsp (he.mono fun v hv => congrArg φ.symm hv)
  have hm : Metric.ball (re2c v₀) (min δ δ') ⊆ Metric.ball (re2c v₀) δ ∩ Metric.ball (re2c v₀) δ' := fun w hw => ⟨Metric.ball_subset_ball (min_le_left _ _) hw, Metric.ball_subset_ball (min_le_right _ _) hw⟩
  have hid : ∀ u : B → ℂ, CLBASE.Sp (fun w : B → ℂ => w) u := fun u T hT z => by
    have h1 := T.hasFDerivAt (x := u)
    have h2 : HasFDerivAt (fun u : B → ℂ => T u) (ContinuousLinearMap.id ℂ (B → ℂ)) u := (hasFDerivAt_id u).congr_of_eventuallyEq hT
    rw [h1.unique h2]; rfl
  have key := LO.uniq hM Metric.isOpen_ball (convex_ball (re2c v₀) (min δ δ')).isPreconnected (fun a _ => hid a) ⟨l1.1.mono fun w hw => (hm hw).1, fun w hw => l1.2 w (hm hw).1⟩ ⟨l2.1.mono fun w hw => (hm hw).2, fun w hw => l2.2 w (hm hw).2⟩ (Metric.mem_ball_self (lt_min hδ hδ')) hsh
  filter_upwards [Metric.ball_mem_nhds _ (lt_min hδ hδ')] with w hw
  rw [o1 w (hm hw).1, o2 w (hm hw).2]; exact congrArg (oc cs) (key w hw)

/-- full tubes with the same real values are equal -/
theorem full_real (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {f f' : (B → ℂ) → Orb cs} (h : ∀ w ∈ RP B, Flm cs χ m R f w) (h' : ∀ w ∈ RP B, Flm cs χ m R f' w) (he : ∀ v ∈ Po B, f (re2c v) = f' (re2c v)) : ∀ w ∈ RP B, f w = f' w := fun w hw => by
  have h1 : re2c (one B) ∈ RP B := fun j => by simp [re2c, one]
  have h2 := flm_real hM (h _ h1) (h' _ h1) ((Po_open.eventually_mem (show one B ∈ Po B from fun _ => one_pos)).mono he)
  exact ((flat_sys hM hR).eqOn RP_convex.isPreconnected h h' h1 h2 w hw).self_of_nhds

end P

section L

open FUSSPL (IsPl Fw dv shk)

open VIII11M (SL SL_trans SL_symm IsPC IsCl Enu)

open PERC (Joint jp jp_iff jp_snd)

open TUBE (Lab RotM)

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

variable (hM : IsIrreducible M) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst

/-- each list of values at a list of the labels is a function of the labels -/
theorem lab_ex {C : Set (ℤ × B)} (hC : IsPC χ st m C) {x : B → ℤ × B} (hx : Enu χ st m C x) (w : B → ℂ) : ∃ p, Lab χ st m C p ∧ ∀ i, p (x i) = w i := by
  have hrf : ∀ a, SL χ st m a a := fun a => VIII11M.SL_refl χ a
  let p : ℤ × B → ℂ := fun a => if h : ∃ i, SL χ st m (x i) a then w h.choose else 0
  have key : ∀ a ∈ C, ∀ i, SL χ st m (x i) a → p a = w i := fun a ha i hi => by
    have h : ∃ i, SL χ st m (x i) a := ⟨i, hi⟩
    show (if h : ∃ i, SL χ st m (x i) a then w h.choose else 0) = _
    rw [dif_pos h, (hx.2 a ha).unique h.choose_spec hi]
  refine ⟨p, fun a ha => ?_, fun i => key _ (hx.1 i) i (hrf _)⟩
  obtain ⟨i, hi, -⟩ := hx.2 a ha
  rw [key a ha i hi, key _ (hC.sh a ha 1) i (SL_trans hM χ hst hi ⟨1, rfl⟩)]

/-- positive at the list, positive everywhere -/
theorem pos_of {C : Set (ℤ × B)} (hC : IsPC χ st m C) {x : B → ℤ × B} (hx : Enu χ st m C x) {p : ℤ × B → ℂ} (hp : Lab χ st m C p) (h : ∀ i, 0 < (p (x i)).re) : ∀ a ∈ C, 0 < (p a).re := fun a ha => by
  obtain ⟨i, hi, -⟩ := hx.2 a ha
  rw [TUBE.lab_SL hM χ hst hC hp (hx.1 i) hi]; exact h i

end L

end RKTWO

end

section

open Topology Filter Set

namespace RKTWO

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLHREAL (gf_act wC wC_vc)

open OBEDGE (tube re2c oCh cCh)

open ORTHM (IsEdgeBasism)

open HREALM (EBm IsRealFormm)

open ODDREAL (cw)

open CLBASE (Po Po_open Po_convex one)

open JOINM

open ENDSM (Pm AtP TDo half_o)

open BASEM BELTM

open CLORTH (PP)

open RK2M (Sig Sig_open)

open CLENDS (Kc mem_Kc)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys Pos Tb)

open ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

section Abs

variable {B : Type} [Fintype B] [DecidableEq B] {X : Type*} {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q : ℝ → X → X}

variable {k e : B} (hke : k ≠ e) (hor : ∀ j : B, j = k ∨ j = e)

/-- the test point of the forward flip and of the backward flip (`s = 1`, `s = -1`) -/
noncomputable def oo (k : B) (γ N s : ℝ) : B → ℂ := fun j => if j = k then (1 : ℂ) + ((s : ℝ) : ℂ) * Complex.I else (N : ℂ) - ((s * (γ + 1) : ℝ) : ℂ) * Complex.I

include hke hor in
theorem oo_ok {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) : ∃ N, oo k γ N s ∈ RP B ∧ L2 k a b (γ * (b - a)) (oo k γ N s) ∈ RP B := by
  refine ⟨1 + |γ * (b - a)| / b, fun j => ?_, fun j => ?_⟩
  · have h1 : 0 ≤ |γ * (b - a)| / b := by positivity
    unfold oo; split_ifs
    · simp
    · rw [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero]; linarith
  · have h2 : -|γ * (b - a)| ≤ γ * (b - a) := neg_abs_le _
    unfold L2 oo
    rcases hor j with rfl | rfl
    · simp [ha]
    · simp only [hke.symm, ite_true, ite_false]
      have e1 : ((b : ℂ) * (((1 + |γ * (b - a)| / b : ℝ) : ℂ) - ((s * (γ + 1) : ℝ) : ℂ) * Complex.I) + ((γ * (b - a) : ℝ) : ℂ) * (1 + ((s : ℝ) : ℂ) * Complex.I)).re = b * (1 + |γ * (b - a)| / b) + γ * (b - a) := by
        rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; simp
      rw [e1, mul_add, mul_div_cancel₀ _ hb.ne']; linarith

theorem ev_im {o : B → ℂ} {f : (B → ℂ) → ℝ} (hf : Continuous f) (h : 0 < f o) : ∀ᶠ w in 𝓝 o, 0 < f w := (isOpen_lt continuous_const hf).mem_nhds h

include hke hor in
theorem fwd_ev (hQ : ActSys Fl roA Q) {c : B → B → ℝ} {f₀ f₁ g₀ g₁ : (B → ℂ) → X} (hf : Fit Q 1 {k} c f₀ f₁) (hg : Fit Q 1 {k} c g₀ g₁) {d : B → ℝ} (hd : ∀ j, 0 < d j) (h0 : ∀ w ∈ RP B, f₀ w = g₀ (Dg d w)) :
    ∃ o ∈ RP B, L2 k (d k) (d e) (c e k * (d e - d k)) o ∈ RP B ∧ f₁ =ᶠ[𝓝 o] fun w => g₁ (L2 k (d k) (d e) (c e k * (d e - d k)) w) := by
  obtain ⟨N, h1, h2⟩ := oo_ok hke hor (γ := c e k) (hd k) (hd e) 1
  refine ⟨_, h1, h2, ?_⟩
  have h3 : ∀ᶠ w in 𝓝 (oo k (c e k) N 1), 0 < (w k).im := ev_im (f := fun w => (w k).im) (by fun_prop) (by simp [oo])
  have h4 : ∀ᶠ w in 𝓝 (oo k (c e k) N 1), 0 < -((w e).im + c e k * (w k).im) := ev_im (f := fun w => -((w e).im + c e k * (w k).im)) (by fun_prop) (by simp [oo, hke.symm])
  filter_upwards [RP_open.mem_nhds h1, (RP_open.preimage (L2_cont _ _ _)).mem_nhds h2, h3, h4] with w a1 a2 a3 a4
  exact fit_fwd hke hor hQ hf hg hd h0 a1 a2 a3 (by linarith)

include hke hor in
theorem bwd_ev {c : B → B → ℝ} {f₀ f₁ g₀ g₁ : (B → ℂ) → X} (hf : Fit Q 1 {k} c f₀ f₁) (hg : Fit Q 1 {k} c g₀ g₁) {d : B → ℝ} (hd : ∀ j, 0 < d j) (h0 : ∀ w ∈ RP B, f₁ w = g₁ (Dg d w)) :
    ∃ o ∈ RP B, L2 k (d k) (d e) (c e k * (d e - d k)) o ∈ RP B ∧ f₀ =ᶠ[𝓝 o] fun w => g₀ (L2 k (d k) (d e) (c e k * (d e - d k)) w) := by
  obtain ⟨N, h1, h2⟩ := oo_ok hke hor (γ := c e k) (hd k) (hd e) (-1)
  refine ⟨_, h1, h2, ?_⟩
  have h3 : ∀ᶠ w in 𝓝 (oo k (c e k) N (-1)), 0 < -(w k).im := ev_im (f := fun w => -(w k).im) (by fun_prop) (by simp [oo])
  have h4 : ∀ᶠ w in 𝓝 (oo k (c e k) N (-1)), 0 < (w e).im + c e k * (w k).im := ev_im (f := fun w => (w e).im + c e k * (w k).im) (by fun_prop) (by simp [oo, hke.symm])
  filter_upwards [RP_open.mem_nhds h1, (RP_open.preimage (L2_cont _ _ _)).mem_nhds h2, h3, h4] with w a1 a2 a3 a4
  exact fit_bwd hke hor hf hg hd h0 a1 a2 (by linarith) a4

theorem L2_one (w : B → ℂ) (γ : ℝ) : L2 k 1 1 (γ * (1 - 1)) w = w := by funext j; unfold L2; split_ifs with h <;> simp [h]

theorem Dg_one (w : B → ℂ) : Dg (fun _ => 1) w = w := by funext j; simp [Dg]

include hke hor in
/-- a fit determines the next tube -/
theorem next_eq (hF : FlatSys Fl) (hQ : ActSys Fl roA Q) {c : B → B → ℝ} {f₀ f₁ g₀ g₁ : (B → ℂ) → X} (hf : Fit Q 1 {k} c f₀ f₁) (hg : Fit Q 1 {k} c g₀ g₁) (h0 : ∀ w ∈ RP B, f₀ w = g₀ w)
    (h1 : ∀ w ∈ RP B, Fl f₁ w) (h2 : ∀ w ∈ RP B, Fl g₁ w) : ∀ w ∈ RP B, f₁ w = g₁ w := fun w hw => by
  obtain ⟨o, o1, -, o3⟩ := fwd_ev hke hor hQ hf hg (d := fun _ => 1) (fun _ => one_pos) (fun w hw => by rw [Dg_one]; exact h0 w hw)
  simp only [L2_one] at o3
  exact (hF.eqOn RP_convex.isPreconnected h1 h2 o1 o3 w hw).self_of_nhds

include hke hor in
/-- a fit determines the tube before -/
theorem prev_eq (hF : FlatSys Fl) {c : B → B → ℝ} {f₀ f₁ g₀ g₁ : (B → ℂ) → X} (hf : Fit Q 1 {k} c f₀ f₁) (hg : Fit Q 1 {k} c g₀ g₁) (h0 : ∀ w ∈ RP B, f₁ w = g₁ w)
    (h1 : ∀ w ∈ RP B, Fl f₀ w) (h2 : ∀ w ∈ RP B, Fl g₀ w) : ∀ w ∈ RP B, f₀ w = g₀ w := fun w hw => by
  obtain ⟨o, o1, -, o3⟩ := bwd_ev hke hor hf hg (d := fun _ => 1) (fun _ => one_pos) (fun w hw => by rw [Dg_one]; exact h0 w hw)
  simp only [L2_one] at o3
  exact (hF.eqOn RP_convex.isPreconnected h1 h2 o1 o3 w hw).self_of_nhds

end Abs

section P

open FUSSPL (IsPl Fw dv shk)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}

variable {tn fn : B} (ht : χ.colour tn = true) (hf : χ.colour fn = false) (hB : ∀ i : B, i = fn ∨ i = tn)

theorem cM_pos (hM : IsIrreducible M) {k e : B} (hke : k ≠ e) (hor : ∀ j : B, j = k ∨ j = e) : 0 < cM M e k := by
  have h1 : M e k ≠ 2 := by
    haveI : Nontrivial B := ⟨⟨k, e, hke⟩⟩
    obtain ⟨j, hj⟩ := hM.2.preconnected.exists_adj_of_nontrivial e
    rcases hor j with rfl | rfl
    · exact hj.2.elim id fun h h' => h (by rw [M.symmetric]; exact h')
    · exact absurd rfl hj.ne
  have h2 : M e k ≠ 1 := fun h => hke ((M.off_diagonal e k (Ne.symm hke)) h).elim
  unfold cM
  refine mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by have := Real.pi_pos; have : 0 ≤ Real.pi / M e k := by positivity
                                                      linarith, ?_⟩)
  rcases Nat.eq_zero_or_pos (M e k) with h0 | h0
  · rw [h0]; simp; positivity
  · have h3 : (3 : ℝ) ≤ M e k := by exact_mod_cast (show 3 ≤ M e k by omega)
    rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [Real.pi_pos]

include ht hf hB in
theorem Kc_t : Kc χ true = {tn} := by
  ext j; rw [mem_Kc, Finset.mem_singleton]
  constructor
  · intro h; exact (hB j).resolve_left fun h' => by rw [h', hf] at h; exact Bool.noConfusion h
  · rintro rfl; exact ht

include ht hf hB in
theorem Kc_f : Kc χ false = {fn} := by
  ext j; rw [mem_Kc, Finset.mem_singleton]
  constructor
  · intro h; exact (hB j).resolve_right fun h' => by rw [h', ht] at h; exact Bool.noConfusion h
  · rintro rfl; exact hf

theorem ff_Dg {ρ' : B → ℝ} (hρ : ∀ j, 0 < ρ j) (k : ℕ) (w : B → ℂ) : ff cs χ m F ρ' k w = ff cs χ m F ρ k (Dg (fun j => ρ' j / ρ j) w) := by
  unfold ff Dg; congr 2; funext j
  have h : (ρ j : ℂ) ≠ 0 := by exact_mod_cast (hρ j).ne'
  push_cast; field_simp

include ht hf hB in
/-- **THE NUMBERS ARE FORCED** (rank two): full tubes `g'₁, g₀, g₁` that fit, `g₀` the explicit tube with the numbers `ρ'`, the explicit tubes with the numbers `ρ` fit; then `ρ'` is a multiple of `ρ` -/
theorem num_forced (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) (hQ : ActSys (Flm cs χ m R) roA Q) {ρ' : B → ℝ} (hρ' : ∀ j, 0 < ρ' j)
    {g' g₀ g₁ : (B → ℂ) → Orb cs} (h1 : ∀ w ∈ RP B, Flm cs χ m R g₁ w) (h2 : ∀ w ∈ RP B, Flm cs χ m R g' w) (h0 : ∀ w ∈ RP B, g₀ w = ff cs χ m F ρ' 0 w)
    (hw : Fit Q 1 (Kc χ false) (cM M) (ff cs χ m F ρ 0) (ff cs χ m F ρ m)) (hb : Fit Q 1 (Kc χ true) (cM M) (ff cs χ m F ρ m) fun w => Q (((m : ℤ) : ℝ) * Real.pi) (ff cs χ m F ρ 0 w))
    (gw : Fit Q 1 (Kc χ false) (cM M) g₀ g₁) (gb : Fit Q 1 (Kc χ true) (cM M) g' g₀) : ∀ i j, ρ' i / ρ i = ρ' j / ρ j := by
  have hft : fn ≠ tn := fun h => by rw [h, ht] at hf; exact Bool.noConfusion hf
  have hor1 : ∀ j : B, j = fn ∨ j = tn := hB
  have hor2 : ∀ j : B, j = tn ∨ j = fn := fun j => (hB j).symm
  rw [Kc_f ht hf hB] at hw gw
  rw [Kc_t ht hf hB] at hb gb
  have hd : ∀ j, 0 < ρ' j / ρ j := fun j => div_pos (hρ' j) (hρ j)
  have a1 : ρ' fn / ρ fn ≤ ρ' tn / ρ tn := by
    obtain ⟨o, o1, o2, o3⟩ := fwd_ev hft hor1 hQ gw hw (d := fun j => ρ' j / ρ j) hd fun w hw' => by rw [h0 w hw', ff_Dg hρ]
    exact le_of_ext ht hf hB C hΦ H hρ hft h1 (hd fn) (hd tn) (cM_pos C.hM hft hor1) o1 o2 o3
  have a2 : ρ' tn / ρ tn ≤ ρ' fn / ρ fn := by
    obtain ⟨o, o1, o2, o3⟩ := bwd_ev hft.symm hor2 (fit_rot hQ gb (((m : ℤ) : ℝ) * Real.pi)) hb (d := fun j => ρ' j / ρ j) hd fun w hw' => by rw [h0 w hw', ff_Dg hρ]
    exact le_of_ext ht hf hB C hΦ H hρ hft.symm (rot_int (lin_sys C.hR) hQ h2 (m : ℤ)) (hd tn) (hd fn) (cM_pos C.hM hft.symm hor2) o1 o2 o3
  have a3 := le_antisymm a1 a2
  intro i j
  rcases hB i with rfl | rfl <;> rcases hB j with rfl | rfl <;> simp [a3]

end P

end RKTWO

end

section

open Topology Filter Set

namespace RKTWO

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLHREAL (gf_act wC wC_vc)

open OBEDGE (tube re2c oCh cCh)

open ORTHM (IsEdgeBasism)

open HREALM (EBm IsRealFormm)

open ODDREAL (cw)

open CLBASE (Po Po_open Po_convex one)

open JOINM

open ENDSM (Pm AtP TDo half_o)

open BASEM BELTM

open CLORTH (PP)

open RK2M (Sig Sig_open)

open CLENDS (Kc mem_Kc)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys Pos Tb)

open ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

section P

open FUSSPL (IsPl Fw dv shk)

open VIII11M (SL SL_trans SL_symm IsPC IsCl Enu)

open PERC (Joint jp jp_iff jp_snd)

open TUBE (Lab RotM)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R R₀ : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}

variable {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}

/-- the explicit data of given belts -/
structure Dt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (R₀ : Reg cs → Set ((B → ℂ) → ℂ))
    (ψ : (B → ℝ) → B → ℝ) (Φ : ℂ × ℂ → Reg cs → Reg cs) (X₀ : Reg cs → B → ℂ) (x : (B → ℝ) × ℂ → Reg cs) (F : ℕ → (B → ℂ) → Reg cs) (ρ : B → ℝ) (Q : ℝ → Orb cs → Orb cs) : Prop where
  C : Cm cs χ m ω p R₀ ψ Φ
  hΦ : FLOWM.IsFlowm cs χ m X₀ Φ
  H : Bs cs χ m p x F
  hρ : ∀ j, 0 < ρ j
  hρs : ∀ j, ρ (st j) = ρ j
  hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)
  hQ : ActSys (Flm cs χ m R₀) roA Q
  hR : ∀ f w, Flm cs χ m R₀ f w → Flm cs χ m R (fun v => Q (m * Real.pi / 2) (f v)) w
  hH : ∀ s q, Lab χ st m (Joint χ st m s ∅) q → (∀ a ∈ Joint χ st m s ∅, 0 < (q a).re) → Hb (Joint χ st m s ∅) q = Q (m * Real.pi / 2) (fs cs χ m F ρ Q s fun i => q (jp χ s ∅ i))

theorem rotm_q (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) {y y' : Orb cs} (h : RotM cs χ m y y') : y' = Q (Real.pi / 2) y := by
  obtain ⟨e, e', rfl, rfl, h⟩ := h
  rw [hQe]; congr 1
  refine Subtype.ext (ODDEND.vc_inj ?_)
  rw [rt_vc hΦ, h, ODDEND.vc_zc]; congr 4; ring

theorem c0_I (m : ℕ) : Complex.exp (((-(m * Real.pi / 2) : ℝ) : ℂ) * Complex.I) * Complex.I ^ m = 1 := by
  rw [I_exp, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring

theorem span_back (ho : Odd m) (h : FLOWM.SpanOn cs (ODDPLAN.uS χ m) p R) : FLOWM.SpanOn cs (cw χ m) p (Rtw (Complex.exp (((-(m * Real.pi / 2) : ℝ) : ℂ) * Complex.I)) R) := fun e he f => by
  set c₀ := Complex.exp (((-(m * Real.pi / 2) : ℝ) : ℂ) * Complex.I) with hc
  have h0 : c₀ * Complex.I ^ m = 1 := c0_I m
  have h1 : c₀ ≠ 0 := Complex.exp_ne_zero _
  have h2 : c₀ = -Complex.I ^ m := by linear_combination -Complex.I ^ m * h0 + c₀ * I_sq_pow ho
  have key : ∀ (r : B → ℝ) (z : B → ℂ), ∑ i, (((if χ.colour i = true then -r i else r i : ℝ)) : ℂ) * (ODDPLAN.uS χ m i * p i z) = c₀ * ∑ i, (r i : ℂ) * (cw χ m i * p i z) := fun r z => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold cw ODDPLAN.uS
    by_cases hi : χ.colour i = true
    · simp only [hi, ite_true]; push_cast; rw [h2]; ring
    · simp only [hi, Bool.false_eq_true, ite_false]; linear_combination -(r i : ℂ) * p i z * h0
  show (fun z => c₀ * f z) ∈ R e ↔ _
  rw [h e he]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨fun i => if χ.colour i = true then -r i else r i, hr.mono fun z hz => mul_left_cancel₀ h1 ?_⟩
    rw [← key]
    refine hz.trans (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> simp
  · rintro ⟨r, hr⟩
    refine ⟨fun i => if χ.colour i = true then -r i else r i, hr.mono fun z hz => ?_⟩
    show c₀ * f z = _
    rw [hz, key]

/-- the places of the two belt clusters at a wall -/
theorem jp_two (s : ℤ) : (∀ e, IsPl χ (s + 1, e) → jp χ s ∅ e = (s + 1, e) ∧ jp χ (s + 1) ∅ e = (s + 1, e)) ∧ (∀ k, IsPl χ (s, k) → jp χ s ∅ k = (s, k) ∧ jp χ (s + 1) ∅ k = (s + 2, k)) ∧ ∀ k, ¬ IsPl χ (s, k) → IsPl χ (s + 1, k) := by
  have hk2 : ∀ k, IsPl χ (s, k) → IsPl χ (s + 2, k) := fun j h => by unfold IsPl at h ⊢; dsimp only at h ⊢; rw [h]; congr 1; rw [show (s + 2) % 2 = s % 2 by omega]
  refine ⟨fun e he => ⟨((jp_iff χ s ∅ (s + 1, e)).1 ⟨he, Or.inl rfl⟩).symm, ((jp_iff χ (s + 1) ∅ (s + 1, e)).1 ⟨he, Or.inr (Or.inl ⟨rfl, fun h => h⟩)⟩).symm⟩,
    fun k hk => ⟨((jp_iff χ s ∅ (s, k)).1 ⟨hk, Or.inr (Or.inl ⟨rfl, fun h => h⟩)⟩).symm, ((jp_iff χ (s + 1) ∅ (s + 2, k)).1 ⟨hk2 k hk, Or.inl (by ring)⟩).symm⟩, fun k hk => ?_⟩
  unfold IsPl at hk ⊢; dsimp only at hk ⊢
  rcases Int.emod_two_eq_zero_or_one s with h | h
  · rw [show (s + 1) % 2 = 1 by omega]; rw [h] at hk; simpa using hk
  · rw [show (s + 1) % 2 = 0 by omega]; rw [h] at hk; simpa using hk

open Classical in
/-- the numbers of the belt flip -/
theorem bc_ex (s : ℤ) : BC χ s fun e k => if IsPl χ (s + 1, e) then cM M e k else 0 := by
  refine ⟨fun e k h => if_neg h, fun k hk => ?_⟩
  rw [dv_rel hk, map_sum]
  exact Finset.sum_congr rfl fun e _ => map_smul _ _ _

/-- the fits of the given belts, for the tubes in the lists `jp` -/
theorem given_fit (hM : IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hI : ODDPLAN.IsBelts cs χ st m R Hb)
    (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) {f : ℤ → (B → ℂ) → Orb cs}
    (hf : ∀ s q, Lab χ st m (Joint χ st m s ∅) q → (∀ a ∈ Joint χ st m s ∅, 0 < (q a).re) → Hb (Joint χ st m s ∅) q = f s fun i => q (jp χ s ∅ i)) (s : ℤ) :
    Fit Q 1 (Kc χ (decide (s % 2 = 1))) (cM M) (f s) (f (s + 1)) := fun w hw => by
  classical
  have hcl : ∀ s, IsPC χ st m (Joint χ st m s ∅) := fun s => (PERC.joint_cl hM χ hm hst s ∅).1
  have hen : ∀ s, Enu χ st m (Joint χ st m s ∅) (jp χ s ∅) := fun s => ODDEND.jp_enu hM χ hm hst s ∅
  obtain ⟨j1, j2, hor⟩ := jp_two (χ := χ) s
  have hK : ∀ k, k ∈ Kc χ (decide (s % 2 = 1)) ↔ IsPl χ (s, k) := fun k => mem_Kc cs χ _
  obtain ⟨q, q1, q2⟩ := lab_ex hM hst (hcl s) (hen s) w
  obtain ⟨q', q1', q2'⟩ := lab_ex hM hst (hcl (s + 1)) (hen (s + 1)) (flS (Kc χ (decide (s % 2 = 1))) (cM M) w)
  obtain ⟨w1, w2, w3⟩ := hw
  have hpos := pos_of hM hst (hcl s) (hen s) q1 fun i => by rw [q2]; exact w1 i
  have him' : ∀ i, 0 < (flS (Kc χ (decide (s % 2 = 1))) (cM M) w i).im := fun i => by
    by_cases hi : i ∈ Kc χ (decide (s % 2 = 1))
    · unfold flS; rw [if_pos hi, Complex.neg_im]
      have h2 : 1 * (w i).im < 0 := w2 i hi
      linarith
    · rw [ODDEND.flS_im _ _ _ hi]
      have h2 : 0 < 1 * ((w i).im + ∑ k ∈ _, cM M i k * (w k).im) := w3 i hi
      linarith
  have h1 := hI.fit s _ (bc_ex s) q q' q1 q1' (fun k hk => by
      rw [← (j2 k hk).2, ← (j2 k hk).1, q2, q2']; unfold flS; rw [if_pos ((hK k).2 hk)]) (fun e he => by
      have hne : e ∉ Kc χ (decide (s % 2 = 1)) := fun h => by
        have h2 := (hK e).1 h
        unfold IsPl at h2 he; dsimp only at h2 he; rw [h2] at he
        rcases Int.emod_two_eq_zero_or_one s with h | h
        · rw [show (s + 1) % 2 = 1 by omega, h] at he; simp at he
        · rw [show (s + 1) % 2 = 0 by omega, h] at he; simp at he
      have e1 : q' (s + 1, e) = flS (Kc χ (decide (s % 2 = 1))) (cM M) w e := by rw [← (j1 e he).2, q2']
      have e2 : q (s + 1, e) = w e := by rw [← (j1 e he).1, q2]
      rw [e1, e2]; unfold flS; rw [if_neg hne]; congr 1
      have e3 : Kc χ (decide (s % 2 = 1)) = Finset.univ.filter fun k => IsPl χ (s, k) := by ext k; simp [hK]
      rw [e3, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : IsPl χ (s, k)
      · rw [if_pos hk, if_pos hk, if_pos he, ← (j2 k hk).1, q2]
      · rw [if_neg hk, if_neg hk]) hpos (fun k hk => by
      rw [← (j2 k hk).1, q2]
      have h2 : 1 * (w k).im < 0 := w2 k ((hK k).2 hk)
      linarith) (fun e he => by rw [← (j1 e he).2, q2']; exact him' e)
  have h2 := rotm_q hΦ hQe h1
  have q3 : Lab χ st m (Joint χ st m (s + 1) ∅) fun a => -Complex.I * q' a := fun a ha => by show -Complex.I * _ = _; rw [q1' a ha]
  rw [hf s q q1 hpos, hf (s + 1) _ q3 (pos_of hM hst (hcl _) (hen _) q3 fun i => by show 0 < (-Complex.I * q' _).re; rw [q2']; simpa using him' i)] at h2
  rw [hat1, one_mul]
  simpa only [q2, q2'] using h2

/-- **the belts are explicit** -/
theorem belts_explicit (hM : IsIrreducible M) (h2 : Fintype.card B = 2) (ho : Odd m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hI : ODDPLAN.IsBelts cs χ st m R Hb)
    {tn fn : B} (ht : χ.colour tn = true) (hf : χ.colour fn = false) (hB : ∀ i : B, i = fn ∨ i = tn) :
    ∃ ω p R₀ ψ Φ X₀ x F ρ Q, Dt cs χ st m R Hb ω p R₀ ψ Φ X₀ x F ρ Q := by
  have hm : 1 ≤ m := ho.pos
  have hft : fn ≠ tn := fun h => by rw [h, ht] at hf; exact Bool.noConfusion hf
  obtain ⟨ω, p, c, x', hω, hp, hc, hsp, hlift, hreal, hanch⟩ := hI.anch
  choose f f1 f2 using hI.tube
  set t : ℝ := m * Real.pi / 2 with htd
  let c₀ : ℂ := Complex.exp (((-t : ℝ) : ℂ) * Complex.I)
  have hc₀ : c₀ ≠ 0 := Complex.exp_ne_zero _
  let R₀ := Rtw c₀ R
  have hR₀ : IsRealFormm cs χ m R₀ := rtw_real hc₀ hI.real
  have hspan : FLOWM.SpanOn cs (cw χ m) p R₀ := span_back ho hsp
  obtain ⟨ψ, X₀, Φ, C, hΦ⟩ := cm_of (χ := χ) hM ho hω hp hR₀ hspan
  obtain ⟨q, d, E, D⟩ := half_o (cs := cs) (χ := χ) hm ho hM hω hp
  obtain ⟨s₀, a1, a2⟩ := NUMM.num_scale cs hm ho hM h2.ge hω E D
  obtain ⟨σ, b1, b2, b3⟩ := num_sym hst C D a1 a2 (st_cos hst) (st_st hM hst)
  obtain ⟨x, F, H⟩ := bs_ex (cs := cs) (χ := χ) hM h2.ge ho hω hp
  obtain ⟨Q, hQe, hQ⟩ := rot_act hR₀ hΦ C.hm
  have hρ : ∀ j, 0 < (σ j)⁻¹ := fun j => inv_pos.2 (b1 j)
  have hρ' : ∀ j, 0 < (c j)⁻¹ := fun j => inv_pos.2 (hc j)
  have hexp : ∀ v : B → ℂ, c₀ • roA t v = v := fun v => by
    unfold roA; rw [smul_smul, ← Complex.exp_add]
    have : ((-t : ℝ) : ℂ) * Complex.I + (t : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, one_smul]
  let g : ℤ → (B → ℂ) → Orb cs := fun s w => Q (-t) (f s w)
  have hg : ∀ s, ∀ w ∈ RP B, Flm cs χ m R₀ (g s) w := fun s w hw => by
    have h3 := flm_tw (cs := cs) (χ := χ) (m := m) (R := R) (c := c₀) hc₀ (f := f s) (w := roA t w) (by rw [hexp]; exact f1 s w hw)
    have h4 := hQ.move (fun v => f s (c₀ • v)) w (-t) (by rw [neg_neg]; exact h3)
    simpa only [neg_neg, hexp] using h4
  have hfg : ∀ s w, f s w = Q t (g s w) := fun s w => by show _ = Q t (Q (-t) _); rw [← hQ.Cadd, add_neg_cancel, hQ.C0]
  have hfit : ∀ s, Fit Q 1 (Kc χ (decide (s % 2 = 1))) (cM M) (g s) (g (s + 1)) := fun s => fit_rot hQ (given_fit hM hm hst hI hΦ hQe f2 s) (-t)
  have h0 : ∀ w ∈ RP B, g 0 w = ff cs χ m F (fun j => (c j)⁻¹) 0 w := by
    refine full_real hM hR₀ (hg 0) (ff_fl C H hρ' (Nat.zero_le m)) fun v hv => ?_
    have hcl : IsPC χ st m (Joint χ st m 0 ∅) := (PERC.joint_cl hM χ hm hst 0 ∅).1
    have hen : Enu χ st m (Joint χ st m 0 ∅) (jp χ 0 ∅) := ODDEND.jp_enu hM χ hm hst 0 ∅
    obtain ⟨u, u1, u2⟩ := lab_ex hM hst hcl hen (re2c v)
    obtain ⟨j1, j2, -⟩ := jp_two (χ := χ) 0
    have h3 := hanch v hv u u1 (fun j hj => by
      have := (j2 j (by show χ.colour j = _; rw [hj]; rfl)).1
      rw [← this, u2]; rfl) (fun j hj => by
      have := (j1 j (by show χ.colour j = _; rw [hj]; rfl)).1
      rw [← show jp χ 0 ∅ j = (1, j) from this, u2]; rfl)
    rw [f2 0 u u1 (pos_of hM hst hcl hen u1 fun i => by rw [u2]; simpa [re2c] using hv i), show (fun i => u (jp χ 0 ∅ i)) = re2c v from funext u2] at h3
    have h4 := ff_centre C H hρ' hQe (Q := Q) hv
    have l1 : LO cs χ m (ODDPLAN.FamS χ) (ODDPLAN.Orth B ×ˢ ODDPLAN.Strip m) x' := hlift
    have l2 : LO cs χ m (ODDPLAN.FamS χ) (ODDPLAN.Orth B ×ˢ ODDPLAN.Strip m) fun a => rt Φ a.2.im (x (Vs χ (fun j => (c j)⁻¹) a)) := lift_true C hΦ H hρ'
    have hSo : IsOpen (ODDPLAN.Orth B ×ˢ ODDPLAN.Strip m) := Po_open.prod (Sig_open m)
    have hSc : IsPreconnected (ODDPLAN.Orth B ×ˢ ODDPLAN.Strip m) := (Po_convex.prod (RK2M.Sig_convex m)).isPreconnected
    have hspn : ∀ (z : ℂ) (v : B → ℝ), CLBASE.Sp (fun v : B → ℝ => ODDPLAN.FamS χ (v, z)) v := fun z v => CLBASE.sp_of_lines fun j => ⟨if χ.colour j = true then Complex.exp z else 1, fun t => v + t • (Pi.single j 1 : B → ℝ), by split_ifs; exacts [Complex.exp_ne_zero _, one_ne_zero], by fun_prop, by simp, fun t => by
      funext i
      rcases eq_or_ne i j with rfl | hi
      · unfold ODDPLAN.FamS; by_cases hh : χ.colour i = true
        · simp [hh]; ring
        · simp [hh]
      · unfold ODDPLAN.FamS; by_cases hh : χ.colour i = true <;> by_cases hj : χ.colour j = true <;> simp [hh, hj, Pi.single_eq_of_ne hi]⟩
    have hz0 : (0 : ℂ) ∈ ODDPLAN.Strip m := by show |(0 : ℂ).im| < _; rw [Complex.zero_im, abs_zero]; positivity
    have m0 : ((one B, (0 : ℂ)) : (B → ℝ) × ℂ) ∈ ODDPLAN.Orth B ×ˢ ODDPLAN.Strip m := ⟨fun _ => one_pos, hz0⟩
    have hrl : ∀ v ∈ Po B, x' (v, 0) = rt Φ (0 : ℂ).im (x (Vs χ (fun j => (c j)⁻¹) (v, 0))) := fun v hv => by
      obtain ⟨y, y1, y2, y3⟩ := hreal v hv 0
      obtain ⟨y', y1', y2', y3'⟩ := lift_true_real C hΦ H hρ' hv 0
      rw [Complex.ofReal_zero] at y2 y3 y2' y3'
      have e1 : y = y' := ORTHM.PP_inj cs hm hM hω hp (fun i => (y1 i).le) (fun i => (y1' i).le) (funext fun j => by
        have h5 := (y3 j).trans (y3' j).symm
        rw [inv_inv] at h5
        exact congrArg Complex.re (mul_left_cancel₀ (by exact_mod_cast (hc j).ne') h5))
      exact Subtype.ext (ODDEND.vc_inj (by rw [y2, y2', e1]))
    have hcv : Continuous fun v : B → ℝ => ((v, 0) : (B → ℝ) × ℂ) := by fun_prop
    have key := LO.uniq hM hSo hSc (fun a _ => sp_comp (q := ODDPLAN.FamS χ) (f := fun v : B → ℝ => (v, a.2)) (z := a.1) (by fun_prop) (hspn a.2 a.1)) l1 l2 m0
      (LO.sub (f := fun v : B → ℝ => ((v, 0) : (B → ℝ) × ℂ)) (z := one B) hM hSo hSo l1 l2 hcv.continuousAt m0 m0 (hspn 0 (one B)) ((Po_open.eventually_mem (show one B ∈ Po B from fun _ => one_pos)).mono fun v hv => hrl v hv))
    have hcm : ODDPLAN.centre m m ∈ ODDPLAN.Strip m := by
      have := sg_mem (m := m) le_rfl (s := sg m m) (by rw [sub_self, Complex.zero_im, abs_zero]; positivity)
      exact this
    show Q (-t) (f 0 (re2c v)) = _
    rw [h3, show x' (v, ODDPLAN.centre m m) = _ from key (v, ODDPLAN.centre m m) ⟨hv, hcm⟩, ← h4, ← hQ.Cadd, neg_add_cancel, hQ.C0]
    rfl
  have fw := fit_white C hΦ H E D b1 b3 hQ
  have fb := fit_black C hΦ H E D b1 b3 hQ hQe
  have e0 : decide ((0 : ℤ) % 2 = 1) = false := by decide
  have e1 : decide ((-1 : ℤ) % 2 = 1) = true := by decide
  have g0 := hfit 0
  have gm := hfit (-1)
  rw [e0] at g0
  rw [e1] at gm
  have hnum := num_forced ht hf hB C hΦ H hρ hQ hρ' (hg _) (hg _) h0 fw fb g0 gm
  have hcσ : ∀ i j, c i * σ j = c j * σ i := fun i j => by
    have h3 := hnum i j
    have := (hc i).ne'; have := (hc j).ne'; have := (b1 i).ne'; have := (b1 j).ne'
    field_simp at h3; linarith
  have c3 : ∀ j k, j ≠ k → c k * (NUMM.ep m * d j k) = 2 * Real.cos (Real.pi / M j k) * c j := fun j k hjk => by
    refine mul_right_cancel₀ (b1 k).ne' ?_
    linear_combination c k * b3 j k hjk - 2 * Real.cos (Real.pi / M j k) * hcσ j k
  have cs' : ∀ j, c (st j) = c j := fun j => mul_right_cancel₀ (b1 j).ne' (by
    have := hcσ (st j) j; rw [b2] at this; exact this)
  have fw' := fit_white C hΦ H E D hc c3 hQ
  have fb' := fit_black C hΦ H E D hc c3 hQ hQe
  have hfs := fs_fit (ρ := fun j => (c j)⁻¹) hQ fw' fb'
  have hfl := fs_fl (ρ := fun j => (c j)⁻¹) C H hρ' hQ
  have hsing : ∀ b : Bool, ∃ k e, k ≠ e ∧ (∀ j : B, j = k ∨ j = e) ∧ Kc χ b = {k} := fun b => by
    cases b
    · exact ⟨fn, tn, hft, hB, Kc_f ht hf hB⟩
    · exact ⟨tn, fn, hft.symm, fun j => (hB j).symm, Kc_t ht hf hB⟩
  have hF := flat_sys hM hR₀
  have hall : ∀ s : ℤ, ∀ w ∈ RP B, g s w = fs cs χ m F (fun j => (c j)⁻¹) Q s w := fun s => by
    induction s using Int.induction_on with
    | zero =>
      intro w hw; rw [h0 w hw]; unfold fs
      simp [hQ.C0]
    | succ s ih =>
      obtain ⟨k, e, h3, h4, h5⟩ := hsing (decide ((s : ℤ) % 2 = 1))
      have h6 := hfit s; have h7 := hfs s
      rw [h5] at h6 h7
      exact next_eq h3 h4 hF hQ h6 h7 ih (hg _) (hfl _)
    | pred s ih =>
      obtain ⟨k, e, h3, h4, h5⟩ := hsing (decide ((-(s : ℤ) - 1) % 2 = 1))
      have h6 := hfit (-(s : ℤ) - 1); have h7 := hfs (-(s : ℤ) - 1)
      rw [h5, sub_add_cancel] at h6 h7
      exact prev_eq h3 h4 hF h6 h7 ih (hg _) (hfl _)
  refine ⟨ω, p, R₀, ψ, Φ, X₀, x, F, fun j => (c j)⁻¹, Q, C, hΦ, H, hρ', fun j => by rw [cs'], hQe, hQ, fun h w hw => ?_, fun s q hl hpos => ?_⟩
  · have h3 := flm_rot hQ t hw
    have e2 : Rtw (Complex.exp ((t : ℂ) * Complex.I)) R₀ = R := by
      funext e; ext φ
      show (fun z => c₀ * (Complex.exp ((t : ℂ) * Complex.I) * φ z)) ∈ R e ↔ _
      have : (fun z => c₀ * (Complex.exp ((t : ℂ) * Complex.I) * φ z)) = φ := by
        funext z; rw [← mul_assoc, ← Complex.exp_add]
        have : ((-t : ℝ) : ℂ) * Complex.I + (t : ℂ) * Complex.I = 0 := by push_cast; ring
        rw [this, Complex.exp_zero, one_mul]
      rw [this]
    rwa [e2] at h3
  · rw [f2 s q hl hpos, hfg, hall s _ fun i => hpos _ ((ODDEND.jp_enu hM χ hm hst s ∅).1 i)]

end P

end RKTWO

end

section

open Topology Filter Set

namespace RKB

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLBASE (Po Po_open Po_convex one)

open JOINM

open BASEM BELTM

open CLENDS (Kc mem_Kc)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys Pos Tb)

open ODDEND (roA RP LinSys Fit lin_sys flS KS BC FullT)

open FUSSPL VIII11M FIVEFLIPS PERC TUBE

open RKTWO

section P

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}

/-- the coordinate `a` at the node of colour TRUE and `b` at the node of colour FALSE -/
noncomputable def tf (χ : Bicolouring cs) (a b : ℂ) : B → ℂ := fun j => if χ.colour j = true then a else b

theorem tf_RP {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) : tf χ a b ∈ RP B := fun j => by unfold tf; split_ifs; exacts [ha, hb]

theorem q_int (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (hQ : ActSys (Flm cs χ m R) roA Q) (hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) (n : ℤ) (y : Orb cs) : Q ((n : ℝ) * (2 * hp χ m)) y = y := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact_mod_cast q_per hΦ hQe k y
  · have h := q_per hΦ hQe k y
    conv_lhs => rw [← h]
    rw [← hQ.Cadd, show (((-(k : ℤ) : ℤ) : ℝ) * (2 * hp χ m) + (k : ℝ) * (2 * hp χ m)) = 0 by push_cast; ring, hQ.C0]

/-- **THE FIT OF TWO NEXT BASE TUBES** -/
theorem bfit (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) (hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) {k : ℕ} (hk : k + 1 ≤ m) {a b : ℂ}
    (ha : 0 < a.re) (ha' : 0 < a.im) (hb : 0 < b.re) (hb' : b.im < 0) :
    ff cs χ m F ρ (k + 1) (tf χ a b) = Q (Real.pi / 2) (ff cs χ m F ρ k (tf χ (-Complex.I * a) (Complex.I * b))) := by
  have hpi := Real.pi_pos
  have a1 : 0 < a.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 ha'.le) fun h => by
    rw [eq_comm, Complex.arg_eq_zero_iff] at h; exact ha'.ne' h.2
  have a2 : |a.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
  have b1 : b.arg < 0 := Complex.arg_neg_iff.2 hb'
  have b2 : |b.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hb)
  have a3 := (abs_lt.1 a2).2
  have b3 := (abs_lt.1 b2).1
  let v : B → ℝ := fun j => if χ.colour j = true then ‖a‖ else ‖b‖
  have hv : v ∈ Po B := fun j => by
    show 0 < (if χ.colour j = true then ‖a‖ else ‖b‖)
    split_ifs
    · exact norm_pos_iff.2 fun h => by rw [h] at ha; exact lt_irrefl _ ha
    · exact norm_pos_iff.2 fun h => by rw [h] at hb; exact lt_irrefl _ hb
  have e1 : wp χ (v, (a.arg, b.arg)) = tf χ a b := by
    funext j; unfold wp tf; dsimp only [v]
    split_ifs <;> exact Complex.norm_mul_exp_arg_mul_I _
  have hI : Complex.exp ((((Real.pi / 2 : ℝ)) : ℂ) * Complex.I) = Complex.I := by push_cast; exact Complex.exp_pi_div_two_mul_I
  have hI' : Complex.exp ((((-(Real.pi / 2) : ℝ)) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, hI, Complex.inv_I]
  have e2 : wp χ (v, (a.arg - Real.pi / 2, b.arg + Real.pi / 2)) = tf χ (-Complex.I * a) (Complex.I * b) := by
    funext j; unfold wp tf; dsimp only [v]
    split_ifs
    · rw [show (((a.arg - Real.pi / 2 : ℝ) : ℂ) * Complex.I) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I + (a.arg : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, hI']
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I a]
      ring
    · rw [show (((b.arg + Real.pi / 2 : ℝ) : ℂ) * Complex.I) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + (b.arg : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, hI]
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I b]
      ring
  have s1 : (sg m (k + 1)).im = (sg m k).im + Real.pi := by rw [sg_im, sg_im]; push_cast; ring
  have s2 : -(m * Real.pi / 2) ≤ (sg m k).im := by rw [sg_im]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
  have s3 : (sg m (k + 1)).im ≤ m * Real.pi / 2 := by
    have h3 : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk
    rw [sg_im]; nlinarith
  have hA : Am m = m * Real.pi / 2 + Real.pi / 2 := by unfold Am; ring
  have m1 : (v, (a.arg, b.arg)) ∈ Wb B m (sg m (k + 1)).im := ⟨⟨hv, by show |(sg m (k + 1)).im + b.arg - a.arg| < Am m; rw [hA, abs_lt]; constructor <;> linarith⟩, a2, b2⟩
  have m2 : (v, (a.arg - Real.pi / 2, b.arg + Real.pi / 2)) ∈ Wb B m (sg m k).im :=
    ⟨⟨hv, by show |(sg m k).im + (b.arg + Real.pi / 2) - (a.arg - Real.pi / 2)| < Am m; rw [hA, abs_lt]; constructor <;> linarith⟩, by show |a.arg - Real.pi / 2| < _; rw [abs_lt]; constructor <;> linarith,
      by show |b.arg + Real.pi / 2| < _; rw [abs_lt]; constructor <;> linarith⟩
  rw [← e1, ← e2, ff_polar C hΦ H hρ hk _ m1, ff_polar C hΦ H hρ (by omega) _ m2, hQe]
  unfold xp; dsimp only
  rw [← rt_add hΦ, show Real.pi / 2 + (a.arg - Real.pi / 2) = a.arg by ring, show (sg m k).im + (b.arg + Real.pi / 2) - (a.arg - Real.pi / 2) = (sg m (k + 1)).im + b.arg - a.arg by rw [s1]; ring]

theorem rot_of (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) {y y' : Orb cs} (h : y' = Q (Real.pi / 2) y) : RotM cs χ m y y' := by
  obtain ⟨e, rfl⟩ := oc_surj cs y
  refine ⟨e, rt Φ (Real.pi / 2) e, rfl, by rw [h, hQe], ODDEND.vc_inj ?_⟩
  rw [rt_vc hΦ, ODDEND.vc_zc]; congr 4; ring

/-- the view of a cluster from the odd time `y` -/
noncomputable def Gv (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (F : ℕ → (B → ℂ) → Reg cs) (ρ : B → ℝ) (Q : ℝ → Orb cs → Orb cs) (y : ℤ) (k : ℕ) (u : B → ℂ) : Orb cs :=
  Q ((((m : ℤ) * ((y - 1) / 2) : ℤ) : ℝ) * Real.pi) (ff cs χ m F ρ k u)

variable {fn tn : B} (hf : χ.colour fn = false) (ht : χ.colour tn = true) (hB : ∀ i : B, i = fn ∨ i = tn)

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "LL" => Lp χ m

include hst in
theorem ff_sw (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) (hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) (hρs : ∀ j, ρ (st j) = ρ j) (hodd : ¬ Even χ.order) {k k' : ℕ} (hk : k + k' = m)
    {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) : ff cs χ m F ρ k (tf χ a b) = Q (hp χ m - (sg m k').im) (ff cs χ m F ρ k' (tf χ b a)) := by
  have hcol := st_col C.hM hst
  have hd : Ds χ st (-1) (-1) := Or.inr ⟨rfl, rfl, fun i => by rw [hcol, if_neg hodd]⟩
  have hs : (sg m k).im = -1 * (sg m k').im := by rw [sg_im, sg_im, ← hk]; push_cast; ring
  rw [per_F hst C hΦ H hd hρ hρs (by omega) (by omega) hs _ (tf_RP ha hb), ← hQe]
  have e : (fun j => tf χ a b (st j)) = tf χ b a := by
    funext j; unfold tf; rw [hcol, if_neg hodd]; cases χ.colour j <;> simp
  rw [← e]; unfold ff; congr 1; ring

include hst hf ht hB in
theorem ff_ev (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) (hQ : ActSys (Flm cs χ m R) roA Q) (hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) (hρs : ∀ j, ρ (st j) = ρ j) (hev : Even χ.order)
    {k : ℕ} (hk : k ≤ m) {u : B → ℂ} (hu : u ∈ RP B) (n : ℤ) : Q ((n : ℝ) * hp χ m) (ff cs χ m F ρ k u) = ff cs χ m F ρ k u := by
  have hcol := st_col C.hM hst
  have hs : ∀ j, st j = j := fun j => by
    have h := hcol j; rw [if_pos hev] at h
    rcases hB j with rfl | rfl <;> rcases hB (st _) with h' | h'
    · exact h'
    · rw [h', hf, ht] at h; exact Bool.noConfusion h
    · rw [h', hf, ht] at h; exact Bool.noConfusion h
    · exact h'
  have h1 : Q (hp χ m) (ff cs χ m F ρ k u) = ff cs χ m F ρ k u := by
    have h := per_F hst C hΦ H (s := 1) (r := 0) (Or.inl ⟨rfl, rfl, fun i => by rw [hs]⟩) hρ hρs hk hk (by rw [one_mul]) u hu
    conv_rhs => rw [h, ← hQe]
    rw [zero_mul, add_zero]; unfold ff; simp only [hs]
  rcases Int.even_or_odd n with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [show (((a + a : ℤ) : ℝ) * hp χ m) = (a : ℝ) * (2 * hp χ m) by push_cast; ring, q_int hΦ hQ hQe]
  · rw [show (((2 * a + 1 : ℤ) : ℝ) * hp χ m) = (a : ℝ) * (2 * hp χ m) + hp χ m by push_cast; ring, hQ.Cadd, q_int hΦ hQ hQe, h1]

theorem hp_LL : hp χ m = Real.pi * ((LL : ℤ) : ℝ) / 2 := by unfold hp Lp; push_cast; ring

include hf ht hB hst in
/-- one function on the labels -/
theorem lb (hM : IsIrreducible M) {C : Set (ℤ × B)} (hC : IsCl χ st m C) {q : ℤ × B → ℂ} (hq : Lab χ st m C q) {t : ℤ} (h : pt fn tn t ∈ C) (a : ℤ) : q (pt fn tn (t + a * LL)) = q (pt fn tn t) :=
  lab_SL hM χ hst hC.1 hq h ((sl_pt hf ht hB hM hst t _).2 ⟨a, rfl⟩)

theorem far1 (y : ℤ) (k : ℕ) : pt fn tn y ∈ Far χ m fn tn y k := ⟨0, Or.inl (by rw [zero_mul, add_zero])⟩

theorem far2 (y : ℤ) (k : ℕ) : pt fn tn (y - 1 - k * χ.order) ∈ Far χ m fn tn y k := ⟨0, Or.inr (by rw [zero_mul, add_zero])⟩

theorem bds (hM : IsIrreducible M) {k : ℕ} (hk : k ≤ m) : (0 : ℤ) ≤ k * χ.order ∧ (k : ℤ) * χ.order ≤ m * χ.order ∧ (2 : ℤ) ≤ χ.order := by
  have h2 := PERC.two_h hM χ
  have : (k : ℤ) ≤ m := by exact_mod_cast hk
  exact ⟨by positivity, mul_le_mul_of_nonneg_right this (by omega), h2⟩

theorem small {L a z : ℤ} (hL : 0 < L) (h : a * L = z) (h1 : -L < z) (h2 : z < L) : a = 0 := by
  by_contra h0
  rcases lt_or_gt_of_ne h0 with h3 | h3
  · nlinarith [mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) hL.le]
  · nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hL.le]

include hf ht hB hst in
/-- **TWO VIEWS OF ONE CLUSTER AGREE** -/
theorem views (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) (hQ : ActSys (Flm cs χ m R) roA Q) (hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) (hρs : ∀ j, ρ (st j) = ρ j)
    {K : Set (ℤ × B)} (hK : IsCl χ st m K) {q : ℤ × B → ℂ} (hq : Lab χ st m K q) (hpos : ∀ a ∈ K, 0 < (q a).re) {y y' : ℤ} {k k' : ℕ} (hk : k ≤ m) (hk' : k' ≤ m) (hy : y % 2 = 1) (hy' : y' % 2 = 1) (e1 : K = Far χ m fn tn y k) (e2 : K = Far χ m fn tn y' k') :
    Gv cs χ m F ρ Q y' k' (tf χ (q (pt fn tn y')) (q (pt fn tn (y' - 1 - k' * χ.order)))) = Gv cs χ m F ρ Q y k (tf χ (q (pt fn tn y)) (q (pt fn tn (y - 1 - k * χ.order)))) := by
  have hM := C.hM
  have m1 : pt fn tn y ∈ K := e1 ▸ far1 y k
  have m2 : pt fn tn (y - 1 - k * χ.order) ∈ K := e1 ▸ far2 y k
  obtain ⟨c1, c2, h2⟩ := bds (χ := χ) hM hk
  obtain ⟨c1', c2', -⟩ := bds (χ := χ) hM hk'
  have hLd : LL = m * χ.order + 2 := rfl
  have hL : 0 < LL := by omega
  have hhp := hp_LL (χ := χ) (m := m)
  have hne : ¬ ∃ a : ℤ, y - 1 - k * χ.order = y + a * LL := fun ⟨a, h⟩ => by
    have h3 : a * LL = -1 - k * χ.order := by linear_combination -h
    have h4 := small hL h3 (by omega) (by omega)
    rw [h4, zero_mul] at h3; omega
  rcases cl2_eq (e1.symm.trans e2) hne with ⟨⟨a, h3⟩, b, h4⟩ | ⟨⟨a, h3⟩, b, h4⟩
  ·
    have h5 : (a - b) * LL = k' * χ.order - k * χ.order := by linear_combination -h3 + h4
    have h6 := small hL h5 (by omega) (by omega)
    have hab : a = b := by omega
    subst hab
    rw [sub_self, zero_mul] at h5
    have hkk : k' = k := by
      have : ((k' : ℤ) - k) * χ.order = 0 := by linear_combination -h5
      rcases mul_eq_zero.1 this with h | h <;> omega
    subst hkk
    rw [h4, lb hf ht hB hst hM hK hq m2, h3, lb hf ht hB hst hM hK hq m1]
    have hal : (a * LL) % 2 = 0 := by omega
    obtain ⟨z, hz⟩ : ∃ z, a * LL = 2 * z := ⟨a * LL / 2, by omega⟩
    have hzR : (a : ℝ) * ((LL : ℤ) : ℝ) = 2 * (z : ℝ) := by exact_mod_cast hz
    unfold Gv
    rw [show (y + a * LL - 1) / 2 = (y - 1) / 2 + z by omega, show ((((m : ℤ) * ((y - 1) / 2 + z) : ℤ) : ℝ) * Real.pi) = (((m : ℤ) * ((y - 1) / 2) : ℤ) : ℝ) * Real.pi + (m : ℝ) * z * Real.pi by push_cast; ring, hQ.Cadd]
    congr 1
    have hu := tf_RP (χ := χ) (hpos _ m1) (hpos _ m2)
    by_cases hev : Even χ.order
    · have := ff_ev hf ht hB hst C hΦ H hρ hQ hQe hρs hev hk hu ((m : ℤ) * a)
      rwa [show ((((m : ℤ) * a : ℤ) : ℝ) * hp χ m) = (m : ℝ) * z * Real.pi by rw [hhp]; push_cast; linear_combination (m * Real.pi / 2) * hzR] at this
    · obtain ⟨n, hn⟩ : Even a := by
        rcases Int.even_or_odd a with h | h
        · exact h
        · exfalso
          have h7 : Odd (LL) := by rw [hLd]; exact ((C.ho.natCast (R := ℤ)).mul ((Nat.not_even_iff_odd.1 hev).natCast (R := ℤ))).add_even even_two
          have h8 := h.mul h7
          rw [Int.odd_iff] at h8; omega
      have hnR : (a : ℝ) = n + n := by exact_mod_cast hn
      have := q_int hΦ hQ hQe ((m : ℤ) * n) (ff cs χ m F ρ k' (tf χ (q (pt fn tn y)) (q (pt fn tn (y - 1 - k' * χ.order)))))
      rwa [show ((((m : ℤ) * n : ℤ) : ℝ) * (2 * hp χ m)) = (m : ℝ) * z * Real.pi by rw [hhp]; push_cast; rw [hnR] at hzR; linear_combination (m * Real.pi / 2) * hzR] at this
  ·
    have h5 : (a - b - 1) * LL = k * χ.order + k' * χ.order + 2 - LL := by linear_combination h4 - h3
    have h6 := small hL h5 (by omega) (by omega)
    have hab : a = b + 1 := by omega
    subst hab
    rw [show b + 1 - b - 1 = (0 : ℤ) by ring, zero_mul] at h5
    have hkk : k + k' = m := by
      have : ((k : ℤ) + k' - m) * χ.order = 0 := by linear_combination -h5 + hLd
      rcases mul_eq_zero.1 this with h | h <;> omega
    have hod : ¬ Even χ.order := fun hev => by
      obtain ⟨n, hn⟩ := (show Even ((χ.order : ℕ) : ℤ) from hev.natCast).mul_left (k : ℤ)
      obtain ⟨n', hn'⟩ : Even ((b + 1) * LL) := by
        have : Even (LL) := by rw [hLd]; exact ((show Even ((χ.order : ℕ) : ℤ) from hev.natCast).mul_left _).add even_two
        exact this.mul_left _
      omega
    rw [h4, lb hf ht hB hst hM hK hq m1, h3, lb hf ht hB hst hM hK hq m2]
    unfold Gv
    rw [ff_sw hst C hΦ H hρ hQe hρs hod hkk (hpos _ m1) (hpos _ m2), ← hQ.Cadd]
    have hzz : ∃ z, y' - 1 = y - 1 + 2 * z := ⟨(y' - y) / 2, by omega⟩
    obtain ⟨z, hz⟩ := hzz
    have hz2 : 2 * z = -1 - k * χ.order + (b + 1) * LL := by linear_combination -hz + h3
    obtain ⟨n, hn⟩ : ∃ n, (m : ℤ) * (b + 1) - 1 - k = n + n := by
      obtain ⟨h1, hh1⟩ := Nat.not_even_iff_odd.1 hod
      obtain ⟨m1, hm1⟩ := C.ho
      have k1 : (χ.order : ℤ) = 2 * h1 + 1 := by exact_mod_cast hh1
      have k2 : (m : ℤ) = 2 * m1 + 1 := by exact_mod_cast hm1
      refine ⟨m1 * (b + 1) + z + k * h1 - (b + 1) * (2 * m1 * h1 + m1 + h1 + 1), ?_⟩
      rw [hLd, k1, k2] at hz2
      rw [k2]; linear_combination -hz2
    have hzR : (2 : ℝ) * z = -1 - k * χ.order + (b + 1) * ((LL : ℤ) : ℝ) := by exact_mod_cast hz2
    have hnR : (m : ℝ) * (b + 1) - 1 - k = n + n := by exact_mod_cast hn
    have hLR : ((LL : ℤ) : ℝ) = m * χ.order + 2 := by rw [hLd]; push_cast; ring
    have hkR : (k : ℝ) + k' = m := by exact_mod_cast hkk
    rw [← h3, show (y' - 1) / 2 = (y - 1) / 2 + z by omega]
    have := q_int hΦ hQ hQe n (Q ((((m : ℤ) * ((y - 1) / 2) : ℤ) : ℝ) * Real.pi + (hp χ m - (sg m k').im)) (ff cs χ m F ρ k' (tf χ (q (pt fn tn (y - 1 - k * χ.order))) (q (pt fn tn y)))))
    rw [← hQ.Cadd] at this
    rw [← this]; congr 1
    rw [hhp, sg_im]; push_cast
    rw [hLR] at hzR ⊢
    linear_combination (m * Real.pi / 2) * hzR + (Real.pi * (m * χ.order + 2) / 2) * hnR + Real.pi * hkR

end P

end RKB

end

section

open Topology Filter Set

namespace RKB

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLBASE (Po Po_open Po_convex one)

open JOINM

open BASEM BELTM

open CLENDS (Kc mem_Kc)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys Pos Tb)

open ODDEND (roA RP LinSys Fit lin_sys flS KS BC FullT)

open FUSSPL VIII11M FIVEFLIPS PERC TUBE

open RKTWO

section P

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}

local notation "LL" => Lp χ m

open Classical in
/-- **THE FAMILY**: on the cluster `C` the view from one odd time -/
noncomputable def Hf (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (F : ℕ → (B → ℂ) → Reg cs) (ρ : B → ℝ) (Q : ℝ → Orb cs → Orb cs) (fn tn : B) (C : Set (ℤ × B)) (q : ℤ × B → ℂ) : Orb cs :=
  if h : ∃ a : ℤ × ℕ, a.1 % 2 = 1 ∧ a.2 ≤ m ∧ C = Far χ m fn tn a.1 a.2 then Gv cs χ m F ρ Q h.choose.1 h.choose.2 (tf χ (q (pt fn tn h.choose.1)) (q (pt fn tn (h.choose.1 - 1 - h.choose.2 * χ.order))))
  else Gv cs χ m F ρ Q 1 0 fun _ => 0

/-- the explicit belts and the data that they come from -/
structure Dt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (st : B → B) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (ψ : (B → ℝ) → B → ℝ) (Φ : ℂ × ℂ → Reg cs → Reg cs) (X₀ : Reg cs → B → ℂ)
    (x : (B → ℝ) × ℂ → Reg cs) (F : ℕ → (B → ℂ) → Reg cs) (ρ : B → ℝ) (Q : ℝ → Orb cs → Orb cs) (fn tn : B) : Prop where
  C : Cm cs χ m ω p R ψ Φ
  hΦ : FLOWM.IsFlowm cs χ m X₀ Φ
  H : Bs cs χ m p x F
  hρ : ∀ j, 0 < ρ j
  hρs : ∀ j, ρ (st j) = ρ j
  hQ : ActSys (Flm cs χ m R) roA Q
  hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)
  hfit : ∀ s : ℤ, Fit Q 1 (Kc χ (decide (s % 2 = 1))) (cM M) (fs cs χ m F ρ Q s) (fs cs χ m F ρ Q (s + 1))
  hf : χ.colour fn = false
  ht : χ.colour tn = true
  hB : ∀ i : B, i = fn ∨ i = tn
  hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)

variable {fn tn : B} (D : Dt cs χ m st ω p R ψ Φ X₀ x F ρ Q fn tn) {K K' : Set (ℤ × B)} {q q' : ℤ × B → ℂ}

include D

theorem Hf_view (hK : IsCl χ st m K) (hq : Lab χ st m K q) (hpos : ∀ a ∈ K, 0 < (q a).re) {y : ℤ} {k : ℕ} (hk : k ≤ m) (hy : y % 2 = 1) (e : K = Far χ m fn tn y k) :
    Hf cs χ m F ρ Q fn tn K q = Gv cs χ m F ρ Q y k (tf χ (q (pt fn tn y)) (q (pt fn tn (y - 1 - k * χ.order)))) := by
  have h : ∃ a : ℤ × ℕ, a.1 % 2 = 1 ∧ a.2 ≤ m ∧ K = Far χ m fn tn a.1 a.2 := ⟨(y, k), hy, hk, e⟩
  unfold Hf; rw [dif_pos h]
  exact views D.hf D.ht D.hB D.hst D.C D.hΦ D.H D.hρ D.hQ D.hQe D.hρs hK hq hpos hk h.choose_spec.2.1 hy h.choose_spec.1 e h.choose_spec.2.2

theorem pos_far (hK : IsCl χ st m K) (hq : Lab χ st m K q) {y : ℤ} {k : ℕ} (e : K = Far χ m fn tn y k) (h1 : 0 < (q (pt fn tn y)).re) (h2 : 0 < (q (pt fn tn (y - 1 - k * χ.order))).re) : ∀ a ∈ K, 0 < (q a).re := fun a ha => by
  have m1 : pt fn tn y ∈ K := e ▸ far1 y k
  have m2 : pt fn tn (y - 1 - k * χ.order) ∈ K := e ▸ far2 y k
  rw [e] at ha
  obtain ⟨j, rfl | rfl⟩ := ha
  · rw [lb D.hf D.ht D.hB D.hst D.C.hM hK hq m1]; exact h1
  · rw [lb D.hf D.ht D.hB D.hst D.C.hM hK hq m2]; exact h2

theorem L_odd (h : ¬ Even χ.order) : (LL) % 2 = 1 := by
  obtain ⟨h1, hh1⟩ := Nat.not_even_iff_odd.1 h
  obtain ⟨m1, hm1⟩ := D.C.ho
  have k1 : (χ.order : ℤ) = 2 * h1 + 1 := by exact_mod_cast hh1
  have k2 : (m : ℤ) = 2 * m1 + 1 := by exact_mod_cast hm1
  have : LL = 2 * (2 * m1 * h1 + m1 + h1 + 1) + 1 := by unfold Lp; rw [k1, k2]; ring
  omega

theorem h_even (h : Even χ.order) (k : ℕ) : ((k : ℤ) * χ.order) % 2 = 0 := by
  obtain ⟨n, hn⟩ := (show Even ((χ.order : ℕ) : ℤ) from h.natCast).mul_left (k : ℤ)
  omega

theorem lab_mI (hq : Lab χ st m K q) : Lab χ st m K fun a => -Complex.I * q a := fun a ha => by show -Complex.I * _ = _; rw [hq a ha]

/-- the wall between the facets `k + 1` and `k` in the star of an odd time -/
theorem wall1 (hK : IsCl χ st m K) (hK' : IsCl χ st m K') (hq : Lab χ st m K q) (hq' : Lab χ st m K' q') (hpos : ∀ a ∈ K, 0 < (q a).re) {y : ℤ} {k : ℕ} (hk : k + 1 ≤ m) (hy : y % 2 = 1) (e : K = Far χ m fn tn y (k + 1)) (e' : K' = Far χ m fn tn y k)
    (h1 : q' (pt fn tn y) = q (pt fn tn y)) (h2 : q' (pt fn tn (y - 1 - k * χ.order)) = -q (pt fn tn (y - 1 - (k + 1 : ℕ) * χ.order))) (h3 : (q (pt fn tn (y - 1 - (k + 1 : ℕ) * χ.order))).im < 0) (h4 : 0 < (q' (pt fn tn y)).im) :
    Hf cs χ m F ρ Q fn tn K q = Q (Real.pi / 2) (Hf cs χ m F ρ Q fn tn K' fun a => -Complex.I * q' a) := by
  have m1 : pt fn tn y ∈ K := e ▸ far1 y (k + 1)
  have m2 : pt fn tn (y - 1 - (k + 1 : ℕ) * χ.order) ∈ K := e ▸ far2 y (k + 1)
  have hp' : ∀ a ∈ K', 0 < (-Complex.I * q' a).re := pos_far D hK' (lab_mI D hq') e' (by simpa using h4) (by rw [h2]; simpa using h3)
  rw [Hf_view D hK hq hpos hk hy e, Hf_view D hK' (lab_mI D hq') hp' (by omega) hy e', h1, h2]
  unfold Gv
  rw [bfit D.C D.hΦ D.H D.hρ D.hQe hk (hpos _ m1) (h1 ▸ h4) (hpos _ m2) h3, ← D.hQ.Cadd, ← D.hQ.Cadd, add_comm, neg_mul_neg]

/-- the same wall, seen from the two odd times of the labels that are exchanged -/
theorem wall2 (hev : Even χ.order) (hK : IsCl χ st m K) (hK' : IsCl χ st m K') (hq : Lab χ st m K q) (hq' : Lab χ st m K' q') (hpos : ∀ a ∈ K, 0 < (q a).re) {y : ℤ} {k : ℕ} (hk : k + 1 ≤ m) (hy : y % 2 = 1) (e : K = Far χ m fn tn y k)
    (e' : K' = Far χ m fn tn (y + χ.order) (k + 1)) (h1 : q' (pt fn tn (y + χ.order)) = -q (pt fn tn y)) (h2 : q' (pt fn tn (y - 1 - k * χ.order)) = q (pt fn tn (y - 1 - k * χ.order))) (h3 : (q (pt fn tn y)).im < 0)
    (h4 : 0 < (q' (pt fn tn (y - 1 - k * χ.order))).im) : Hf cs χ m F ρ Q fn tn K q = Q (Real.pi / 2) (Hf cs χ m F ρ Q fn tn K' fun a => -Complex.I * q' a) := by
  have m1 : pt fn tn y ∈ K := e ▸ far1 y k
  have m2 : pt fn tn (y - 1 - k * χ.order) ∈ K := e ▸ far2 y k
  have ey : y + χ.order - 1 - (k + 1 : ℕ) * χ.order = y - 1 - k * χ.order := by push_cast; ring
  have h5 := h_even D hev 1
  rw [Nat.cast_one, one_mul] at h5
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (χ.order : ℤ) = 2 * z := ⟨χ.order / 2, by omega⟩
  have hp' : ∀ a ∈ K', 0 < (-Complex.I * q' a).re := pos_far D hK' (lab_mI D hq') e' (by rw [h1]; simpa using h3) (by rw [ey]; simpa using h4)
  rw [Hf_view D hK hq hpos (by omega) hy e, Hf_view D hK' (lab_mI D hq') hp' hk (by omega) e', ey, h1, h2]
  unfold Gv
  have a1 := hpos _ m1
  have a2 := hpos _ m2
  rw [neg_mul_neg, bfit D.C D.hΦ D.H D.hρ D.hQe hk (by simpa using h3) (by simpa using a1) (by simpa using h2 ▸ h4) (by simpa using a2), ← D.hQ.Cadd, ← D.hQ.Cadd,
    show -Complex.I * (Complex.I * q (pt fn tn y)) = q (pt fn tn y) by rw [← mul_assoc]; simp, show Complex.I * (-Complex.I * q (pt fn tn (y - 1 - k * χ.order))) = q (pt fn tn (y - 1 - k * χ.order)) by rw [← mul_assoc]; simp]
  have h6 := ff_ev D.hf D.ht D.hB D.hst D.C D.hΦ D.H D.hρ D.hQ D.hQe D.hρs hev (show k ≤ m by omega) (tf_RP (χ := χ) a1 a2) 1
  conv_lhs => rw [← h6]
  rw [← D.hQ.Cadd]; congr 1
  have hzR : ((χ.order : ℕ) : ℝ) = 2 * z := by exact_mod_cast hz
  rw [show (y + χ.order - 1) / 2 = (y - 1) / 2 + z by omega]
  unfold hp; push_cast; rw [hzR]; ring

/-- each cluster has a view from an odd time -/
theorem oddview (hK : IsCl χ st m K) : ∃ (y : ℤ) (k : ℕ), y % 2 = 1 ∧ k ≤ m ∧ K = Far χ m fn tn y k := by
  obtain ⟨y, k, hk, e⟩ := clusters D.hf D.ht D.hB D.C.hM D.C.ho.pos D.hst hK
  by_cases hy : y % 2 = 1
  · exact ⟨y, k, hy, hk, e⟩
  by_cases hev : Even χ.order
  · have h1 := h_even D hev k
    refine ⟨y - 1 - k * χ.order, m - k, by omega, Nat.sub_le _ _, ?_⟩
    rw [e]; unfold Far; rw [cl2_symm]
    refine (cl2_sh ⟨0, by ring⟩ ⟨-1, ?_⟩).symm
    unfold Lp; push_cast [Nat.cast_sub hk]; ring
  · have h1 := L_odd D hev
    refine ⟨y + LL, k, by omega, hk, ?_⟩
    rw [e]; exact (cl2_sh ⟨1, by ring⟩ ⟨1, by ring⟩).symm

/-- **ALL INNER WALLS** -/
theorem wall3 (hK : IsCl χ st m K) (hK' : IsCl χ st m K') (hq : Lab χ st m K q) (hq' : Lab χ st m K' q') (hpos : ∀ a ∈ K, 0 < (q a).re) {y : ℤ} {k : ℕ} (hk : k + 1 ≤ m) (e : K = Far χ m fn tn y (k + 1)) (e' : K' = Far χ m fn tn y k)
    (h1 : q' (pt fn tn y) = q (pt fn tn y)) (h2 : q' (pt fn tn (y - 1 - k * χ.order)) = -q (pt fn tn (y - 1 - (k + 1 : ℕ) * χ.order))) (h3 : (q (pt fn tn (y - 1 - (k + 1 : ℕ) * χ.order))).im < 0) (h4 : 0 < (q' (pt fn tn y)).im) :
    Hf cs χ m F ρ Q fn tn K q = Q (Real.pi / 2) (Hf cs χ m F ρ Q fn tn K' fun a => -Complex.I * q' a) := by
  by_cases hy : y % 2 = 1
  · exact wall1 D hK hK' hq hq' hpos hk hy e e' h1 h2 h3 h4
  have m1 : pt fn tn y ∈ K := e ▸ far1 y (k + 1)
  have m2 : pt fn tn (y - 1 - (k + 1 : ℕ) * χ.order) ∈ K := e ▸ far2 y (k + 1)
  have m1' : pt fn tn y ∈ K' := e' ▸ far1 y k
  have m2' : pt fn tn (y - 1 - k * χ.order) ∈ K' := e' ▸ far2 y k
  have l1 := lb D.hf D.ht D.hB D.hst D.C.hM hK hq m1
  have l2 := lb D.hf D.ht D.hB D.hst D.C.hM hK hq m2
  have l1' := lb D.hf D.ht D.hB D.hst D.C.hM hK' hq' m1'
  have l2' := lb D.hf D.ht D.hB D.hst D.C.hM hK' hq' m2'
  by_cases hev : Even χ.order
  · have g1 := h_even D hev (k + 1)
    have hc : ((m - (k + 1) : ℕ) : ℤ) = m - (k + 1 : ℕ) := Nat.cast_sub hk
    have g2 : y - 1 - (k + 1 : ℕ) * χ.order - 1 - ((m - (k + 1) : ℕ) : ℤ) * χ.order = y + (-1) * LL := by rw [hc]; unfold Lp; ring
    refine wall2 D hev hK hK' hq hq' hpos (y := y - 1 - (k + 1 : ℕ) * χ.order) (k := m - (k + 1)) (by omega) (by omega) ?_ ?_ ?_ ?_ h3 ?_
    · rw [e]; unfold Far; rw [cl2_symm]
      exact (cl2_sh ⟨0, by ring⟩ ⟨-1, g2⟩).symm
    · rw [e']; unfold Far; rw [cl2_symm]
      refine (cl2_sh ⟨0, by push_cast; ring⟩ ⟨-1, ?_⟩).symm
      push_cast at hc ⊢; rw [hc]; unfold Lp; ring
    · rw [show y - 1 - (k + 1 : ℕ) * (χ.order : ℤ) + χ.order = y - 1 - k * χ.order by push_cast; ring]; exact h2
    · rw [g2, l1', l1]; exact h1
    · rw [g2, l1']; exact h4
  · have g1 := L_odd D hev
    have g2 : ∀ j : ℕ, y + LL - 1 - j * χ.order = y - 1 - j * χ.order + 1 * LL := fun j => by ring
    have g3 : y + LL = y + 1 * LL := by ring
    refine wall1 D hK hK' hq hq' hpos (y := y + LL) hk (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e]; exact (cl2_sh ⟨1, by ring⟩ ⟨1, by ring⟩).symm
    · rw [e']; exact (cl2_sh ⟨1, by ring⟩ ⟨1, by ring⟩).symm
    · rw [g3, l1', l1]; exact h1
    · rw [g2, g2, l2', l2]; exact h2
    · rw [g2, l2]; exact h3
    · rw [g3, l1']; exact h4

theorem Gv_fl (y : ℤ) {k : ℕ} (hk : k ≤ m) : ∀ w ∈ RP B, Flm cs χ m R (Gv cs χ m F ρ Q y k) w := rot_int (lin_sys D.C.hR) D.hQ (ff_fl D.C D.H D.hρ hk) _

omit D in
theorem fl_perm {X : Type} {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} (hL : LinSys Fl) {f : (B → ℂ) → X} {σ : B → B} (hσ : ∀ i, σ (σ i) = i) {w : B → ℂ} (h : Fl f fun i => w (σ i)) : Fl (fun v => f fun i => v (σ i)) w := by
  let T : Matrix B B ℝ := fun i j => if j = σ i then 1 else 0
  have e : ∀ v : B → ℂ, (fun i => ∑ j, (T i j : ℂ) * v j) = fun i => v (σ i) := fun v => by
    funext i; simp [T, apply_ite Complex.ofReal, ite_mul]
  have := hL T T (by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [T, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hσ]
    simp only [eq_comm]) f w (by rw [e]; exact h)
  simpa only [e] using this

/-- the two labels of a cluster are different -/
theorem two_lab {y : ℤ} {k : ℕ} (hk : k ≤ m) : ¬ ∃ a : ℤ, y - 1 - k * χ.order = y + a * LL := fun ⟨a, h⟩ => by
  obtain ⟨c1, c2, h2⟩ := bds (χ := χ) D.C.hM hk
  have hLd : LL = m * χ.order + 2 := rfl
  have h3 : a * LL = -1 - k * χ.order := by linear_combination -h
  have h4 := small (by omega) h3 (by omega) (by omega)
  rw [h4, zero_mul] at h3; omega

/-- **EACH TUBE IS FULL**, in each list of the labels -/
theorem tubes (hK : IsCl χ st m K) {l : B → ℤ × B} (hl : Enu χ st m K l) : ∃ Ψ, FullT cs χ m R Ψ ∧ ∀ q, Lab χ st m K q → (∀ a ∈ K, 0 < (q a).re) → Hf cs χ m F ρ Q fn tn K q = Ψ fun i => q (l i) := by
  have hM := D.C.hM
  obtain ⟨y, k, hy, hk, e⟩ := oddview D hK
  have m1 : pt fn tn y ∈ K := e ▸ far1 y k
  have m2 : pt fn tn (y - 1 - k * χ.order) ∈ K := e ▸ far2 y k
  obtain ⟨a, ha, -⟩ := hl.2 _ m1
  obtain ⟨b, hb, -⟩ := hl.2 _ m2
  have hab : a ≠ b := fun h => by
    subst h
    have h1 := SL_trans hM χ D.hst (SL_symm hM χ D.hst ha) hb
    obtain ⟨j, hj⟩ := (sl_pt D.hf D.ht D.hB hM D.hst y _).1 h1
    exact two_lab D hk ⟨j, congrArg Prod.fst hj⟩
  let σ : B → B := fun j => if χ.colour j = true then a else b
  have s1 : σ tn = a := if_pos D.ht
  have s2 : σ fn = b := if_neg (by rw [D.hf]; exact Bool.false_ne_true)
  have hσ : ∀ i, σ (σ i) = i := fun i => by
    rcases D.hB i with rfl | rfl <;> rcases D.hB a with ha' | ha' <;> rcases D.hB b with hb' | hb' <;> simp_all
  have e1 : ∀ v : B → ℂ, tf χ (v a) (v b) = fun i => v (σ i) := fun v => by funext i; show (if _ then _ else _) = v (if _ then _ else _); split_ifs <;> rfl
  have hfl : ∀ w ∈ RP B, Flm cs χ m R (fun v => Gv cs χ m F ρ Q y k fun i => v (σ i)) w := fun w hw => fl_perm (lin_sys D.C.hR) hσ (Gv_fl D y hk _ fun i => hw _)
  refine ⟨fun v => Gv cs χ m F ρ Q y k fun i => v (σ i), ⟨ODDEND.flatM_of hfl, fun w hw => (hfl w hw).cont.continuousWithinAt, fun w hw e he => (hfl w hw).fr he⟩, fun q hq hpos => ?_⟩
  rw [Hf_view D hK hq hpos hk hy e]
  show _ = Gv cs χ m F ρ Q y k fun i => (fun i => q (l i)) (σ i)
  rw [← e1 fun i => q (l i)]
  rw [lab_SL hM χ D.hst hK.1 hq (hl.1 a) ha, lab_SL hM χ D.hst hK.1 hq (hl.1 b) hb]

/-- the places of the belt cluster `J_s` -/
theorem jp_pt (s : ℤ) : jp χ s ∅ (pt fn tn s).2 = pt fn tn s ∧ jp χ s ∅ (pt fn tn (s + 1)).2 = pt fn tn (s + 1) :=
  ⟨((jp_iff χ s ∅ (pt fn tn s)).1 ⟨pt_pl D.hf D.ht s, Or.inr (Or.inl ⟨rfl, fun h => h⟩)⟩).symm, ((jp_iff χ s ∅ (pt fn tn (s + 1))).1 ⟨pt_pl D.hf D.ht _, Or.inl rfl⟩).symm⟩

/-- **THE FAMILY IS THE GIVEN BELT OVER EACH BELT CLUSTER** -/
theorem belts (s : ℤ) (hq : Lab χ st m (Joint χ st m s ∅) q) (hpos : ∀ a ∈ Joint χ st m s ∅, 0 < (q a).re) : Hf cs χ m F ρ Q fn tn (Joint χ st m s ∅) q = fs cs χ m F ρ Q s fun i => q (jp χ s ∅ i) := by
  have hM := D.C.hM
  have hK := PERC.joint_cl hM χ D.C.ho.pos D.hst s ∅
  have hJ := joint_pt D.hf D.ht D.hB hM (m := m) D.hst s
  obtain ⟨j1, j2⟩ := jp_pt D s
  by_cases hs : s % 2 = 1
  · have e : Joint χ st m s ∅ = Far χ m fn tn s m := by rw [hJ]; exact cl2_sh ⟨0, by ring⟩ ⟨1, by unfold Lp; ring⟩
    have m2 : pt fn tn (s + 1) ∈ Joint χ st m s ∅ := by rw [hJ]; exact ⟨0, Or.inr (by rw [zero_mul, add_zero])⟩
    rw [Hf_view D hK hq hpos le_rfl hs e, show s - 1 - (m : ℤ) * χ.order = s + 1 + (-1) * LL by unfold Lp; ring, lb D.hf D.ht D.hB D.hst hM hK hq m2]
    have n1 : (pt fn tn s).2 = tn := if_pos hs
    have n2 : (pt fn tn (s + 1)).2 = fn := if_neg (by omega)
    rw [n1] at j1; rw [n2] at j2
    unfold Gv fs
    rw [if_neg (by omega), show (s - 1) / 2 = s / 2 by omega]
    congr 2; funext i
    rcases D.hB i with rfl | rfl
    · rw [j2]; unfold tf; rw [if_neg (by rw [D.hf]; exact Bool.false_ne_true)]
    · rw [j1]; unfold tf; rw [if_pos D.ht]
  · have e : Joint χ st m s ∅ = Far χ m fn tn (s + 1) 0 := by rw [hJ, cl2_symm]; exact cl2_sh ⟨0, by ring⟩ ⟨0, by push_cast; ring⟩
    rw [Hf_view D hK hq hpos (Nat.zero_le _) (by omega) e, show s + 1 - 1 - ((0 : ℕ) : ℤ) * χ.order = s by push_cast; ring]
    have n1 : (pt fn tn s).2 = fn := if_neg hs
    have n2 : (pt fn tn (s + 1)).2 = tn := if_pos (by omega)
    rw [n1] at j1; rw [n2] at j2
    unfold Gv fs
    rw [if_pos (by omega), show (s + 1 - 1) / 2 = s / 2 by omega]
    congr 2; funext i
    rcases D.hB i with rfl | rfl
    · rw [j1]; unfold tf; rw [if_neg (by rw [D.hf]; exact Bool.false_ne_true)]
    · rw [j2]; unfold tf; rw [if_pos D.ht]

/-- **THE BELT WALL** -/
theorem wall4 (s : ℤ) {c : ℝ} (hc : dv χ (pt fn tn s) + dv χ (pt fn tn (s + 2)) = c • dv χ (pt fn tn (s + 1))) (hq : Lab χ st m (Joint χ st m s ∅) q) (hq' : Lab χ st m (Joint χ st m (s + 1) ∅) q') (hpos : ∀ a ∈ Joint χ st m s ∅, 0 < (q a).re)
    (h1 : q' (pt fn tn (s + 2)) = -q (pt fn tn s)) (h2 : q' (pt fn tn (s + 1)) = q (pt fn tn (s + 1)) + c * q (pt fn tn s)) (h3 : (q (pt fn tn s)).im < 0) (h4 : 0 < (q' (pt fn tn (s + 1))).im) :
    Hf cs χ m F ρ Q fn tn (Joint χ st m s ∅) q = Q (Real.pi / 2) (Hf cs χ m F ρ Q fn tn (Joint χ st m (s + 1) ∅) fun a => -Complex.I * q' a) := by
  have hM := D.C.hM
  have hK := PERC.joint_cl hM χ D.C.ho.pos D.hst s ∅
  have hK' := PERC.joint_cl hM χ D.C.ho.pos D.hst (s + 1) ∅
  have hJ := joint_pt D.hf D.ht D.hB hM (m := m) D.hst s
  have hJ' := joint_pt D.hf D.ht D.hB hM (m := m) D.hst (s + 1)
  rw [add_assoc, one_add_one_eq_two] at hJ'
  have m1 : pt fn tn s ∈ Joint χ st m s ∅ := by rw [hJ]; exact ⟨0, Or.inl (by rw [zero_mul, add_zero])⟩
  have m2 : pt fn tn (s + 1) ∈ Joint χ st m s ∅ := by rw [hJ]; exact ⟨0, Or.inr (by rw [zero_mul, add_zero])⟩
  have m1' : pt fn tn (s + 1) ∈ Joint χ st m (s + 1) ∅ := by rw [hJ']; exact ⟨0, Or.inl (by rw [zero_mul, add_zero])⟩
  have m2' : pt fn tn (s + 2) ∈ Joint χ st m (s + 1) ∅ := by rw [hJ']; exact ⟨0, Or.inr (by rw [zero_mul, add_zero])⟩
  have hp' : ∀ a ∈ Joint χ st m (s + 1) ∅, 0 < (-Complex.I * q' a).re := fun a ha => by
    rw [hJ'] at ha
    obtain ⟨j, rfl | rfl⟩ := ha
    · rw [lb D.hf D.ht D.hB D.hst hM hK' hq' m1']; simpa using h4
    · rw [lb D.hf D.ht D.hB D.hst hM hK' hq' m2', h1]; simpa using h3
  obtain ⟨j1, j2⟩ := jp_pt D s
  obtain ⟨j1', j2'⟩ := jp_pt D (s + 1)
  rw [add_assoc, one_add_one_eq_two] at j2'
  have n02 : (pt fn tn (s + 2)).2 = (pt fn tn s).2 := by show (if _ then _ else _) = (if _ then _ else _); rw [show (s + 2) % 2 = s % 2 by omega]
  have hnn : ∀ i, i = (pt fn tn s).2 ∨ i = (pt fn tn (s + 1)).2 := fun i => by
    by_cases hs : s % 2 = 1
    · rw [show (pt fn tn s).2 = tn from if_pos hs, show (pt fn tn (s + 1)).2 = fn from if_neg (by omega)]; exact (D.hB i).symm
    · rw [show (pt fn tn s).2 = fn from if_neg hs, show (pt fn tn (s + 1)).2 = tn from if_pos (by omega)]; exact D.hB i
  have hft : fn ≠ tn := fun h => by have := D.hf; rw [h, D.ht] at this; exact Bool.noConfusion this
  have hne : (pt fn tn (s + 1)).2 ≠ (pt fn tn s).2 := by
    by_cases hs : s % 2 = 1
    · rw [show (pt fn tn s).2 = tn from if_pos hs, show (pt fn tn (s + 1)).2 = fn from if_neg (by omega)]; exact hft
    · rw [show (pt fn tn s).2 = fn from if_neg hs, show (pt fn tn (s + 1)).2 = tn from if_pos (by omega)]; exact hft.symm
  rw [n02] at j2'
  set a := (pt fn tn s).2 with ha
  set b := (pt fn tn (s + 1)).2 with hb
  have pa : IsPl χ (s, a) := pt_pl D.hf D.ht s
  have pb : IsPl χ (s + 1, b) := pt_pl D.hf D.ht (s + 1)
  have hKc : Kc χ (decide (s % 2 = 1)) = {a} := by
    ext i
    rw [mem_Kc cs χ, Finset.mem_singleton]
    constructor
    · intro hi
      have hi' : IsPl χ (s, i) := hi
      have := pl_pt D.hf D.ht D.hB hi'
      exact congrArg Prod.snd this
    · rintro rfl; exact pa
  have hcM : cM M b a = c := by
    have hBC : BC χ s fun e k => if e = b then c else 0 := by
      refine ⟨fun e k he => if_neg fun h : e = b => he (by rw [h]; exact pb), fun k hk => ?_⟩
      have hka : k = a := congrArg Prod.snd (pl_pt D.hf D.ht D.hB hk)
      subst hka
      rw [Finset.sum_eq_single b (fun e _ he => by show (if e = b then c else 0) • _ = _; rw [if_neg he, zero_smul]) (fun h => absurd (Finset.mem_univ _) h)]
      show _ = (if b = b then c else 0) • _
      rw [if_pos rfl]
      have e2 : (s + 2, a) = pt fn tn (s + 2) := Prod.ext rfl n02.symm
      show dv χ (pt fn tn s) + dv χ (s + 2, a) = c • dv χ (pt fn tn (s + 1))
      rw [e2]; exact hc
    have := bc_num hBC pb pa
    rw [if_pos rfl] at this; exact this.symm
  rw [belts D s hq hpos, belts D (s + 1) (lab_mI D hq') hp']
  let w : B → ℂ := fun i => q (jp χ s ∅ i)
  have hfl : flS {a} (cM M) w = fun i => q' (jp χ (s + 1) ∅ i) := by
    funext i
    rcases hnn i with rfl | rfl
    · unfold flS; rw [if_pos (Finset.mem_singleton_self _)]; show -q (jp χ s ∅ a) = _; rw [j1, j2', h1]
    · unfold flS; rw [if_neg (by rw [Finset.mem_singleton]; exact hne), Finset.sum_singleton, hcM]; show q (jp χ s ∅ b) + _ * q (jp χ s ∅ a) = _; rw [j1, j2, j1', h2]
  have hw : w ∈ Tb (Pos B) (KS 1 {a} (cM M)) := by
    refine ⟨fun i => ?_, fun k hk => ?_, fun e he => ?_⟩
    · rcases hnn i with rfl | rfl
      · show 0 < (q (jp χ s ∅ a)).re; rw [j1]; exact hpos _ m1
      · show 0 < (q (jp χ s ∅ b)).re; rw [j2]; exact hpos _ m2
    · rw [Finset.mem_singleton.1 hk]; show 1 * (q (jp χ s ∅ a)).im < 0; rw [one_mul, j1]; exact h3
    · have hea : e = b := (hnn e).resolve_left fun h => he (Finset.mem_singleton.2 h)
      have h5 := congrArg Complex.im (congrFun hfl e)
      rw [ODDEND.flS_im _ _ _ he] at h5
      show 0 < 1 * ((w e).im + ∑ k ∈ _, cM M e k * (w k).im)
      rw [one_mul, h5, hea, j1']; exact h4
  have h6 := D.hfit s
  rw [hKc] at h6
  have h7 := h6 w hw
  rw [hfl] at h7
  rw [show (fun i => q (jp χ s ∅ i)) = w from rfl, h7]
  unfold ODDEND.hat
  rw [ODDEND.roA_q (Or.inl rfl), one_mul]; congr 2
  funext i
  show (-(((1 : ℝ) : ℂ) * Complex.I)) * _ = _
  rw [Complex.ofReal_one, one_mul]

/-- **THE FAMILY OF FULL TUBES OVER ALL `m`-CLUSTERS, RANK TWO**: it fits at every wall and it is the explicit belt over each belt cluster -/
theorem fam : FamC χ st m (RotM cs χ m) (FullT cs χ m R) {C | IsCl χ st m C} (Hf cs χ m F ρ Q fn tn) ∧
    ∀ s q, Lab χ st m (Joint χ st m s ∅) q → (∀ a ∈ Joint χ st m s ∅, 0 < (q a).re) → Hf cs χ m F ρ Q fn tn (Joint χ st m s ∅) q = fs cs χ m F ρ Q s fun i => q (jp χ s ∅ i) := by
  refine ⟨⟨fun K hK l hl => tubes D hK hl, fun K hK K' hK' b b' c hW q q' hq hq' h1 h2 hpos h3 h4 => rot_of D.hΦ D.hQe ?_⟩, fun s q => belts D s⟩
  rcases walls2 D.hf D.ht D.hB D.C.hM D.C.ho.pos D.hst hW with ⟨k, hk, e, e', hb, hb', hr, hc⟩ | ⟨e, e', hb, hb', hr, hc⟩
  · have e1 : b.1 + 1 + (k + 1 : ℕ) * (χ.order : ℤ) - 1 - (k + 1 : ℕ) * χ.order = b.1 := by ring
    have e2 : b.1 + 1 + (k + 1 : ℕ) * (χ.order : ℤ) - 1 - k * χ.order = b.1 + χ.order := by push_cast; ring
    refine wall3 D hK hK' hq hq' hpos hk e e' ?_ ?_ ?_ ?_
    · rw [h2 _ hr, hc _ hr]; push_cast; ring
    · rw [e1, e2, ← hb, ← hb']; exact h1
    · rw [e1, ← hb]; exact h3
    · exact h4 _ hr
  · subst e e'
    refine wall4 D b.1 hc hq hq' hpos ?_ ?_ ?_ ?_
    · rw [← hb, ← hb']; exact h1
    · rw [h2 _ hr, ← hb]
    · rw [← hb]; exact h3
    · exact h4 _ hr

end P

end RKB

end

section

open Topology Filter Set

namespace RKB

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open JOINM

open BASEM BELTM

open CLENDS (Kc mem_Kc)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys Pos Tb)

open ODDEND (roA RP LinSys Fit lin_sys flS KS BC FullT)

open FUSSPL VIII11M FIVEFLIPS PERC TUBE

section P

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

open Classical in
theorem rank2_odd (hM : IsIrreducible M) (h2 : Fintype.card B = 2) (ho : Odd m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}
    (hI : ODDPLAN.IsBelts cs χ st m R Hb) : ∃ H, FamC χ st m (RotM cs χ m) (FullT cs χ m R) {C | IsCl χ st m C} H ∧ ∀ s, H (Joint χ st m s ∅) = Hb (Joint χ st m s ∅) := by
  obtain ⟨fn, hf⟩ : ∃ i, χ.colour i = false := by
    obtain ⟨i, hi⟩ := ODDEND.col_ex (cs := cs) hM χ h2.ge 0
    exact ⟨i, by unfold IsPl at hi; simpa using hi⟩
  obtain ⟨tn, ht⟩ : ∃ i, χ.colour i = true := by
    obtain ⟨i, hi⟩ := ODDEND.col_ex (cs := cs) hM χ h2.ge 1
    exact ⟨i, by unfold IsPl at hi; simpa using hi⟩
  have hft : fn ≠ tn := fun h => by rw [h, ht] at hf; exact Bool.noConfusion hf
  have hB : ∀ i : B, i = fn ∨ i = tn := fun i => by
    by_contra h
    push Not at h
    have h3 : ({i, fn, tn} : Finset B).card = 3 := Finset.card_eq_three.2 ⟨i, fn, tn, h.1, h.2, hft, rfl⟩
    have := Finset.card_le_univ ({i, fn, tn} : Finset B)
    omega
  obtain ⟨ω, p, R₀, ψ, Φ, X₀, x, F, ρ, Q, E⟩ := RKTWO.belts_explicit hM h2 ho hst hI ht hf hB
  set t : ℝ := m * Real.pi / 2 with htd
  have hfit : ∀ s : ℤ, Fit Q 1 (Kc χ (decide (s % 2 = 1))) (cM M) (fs cs χ m F ρ Q s) (fs cs χ m F ρ Q (s + 1)) := fun s w hw => by
    have h := RKTWO.given_fit hM ho.pos hst hI E.hΦ E.hQe (f := fun s w => Q t (fs cs χ m F ρ Q s w)) E.hH s w hw
    unfold ODDEND.hat at h ⊢
    rw [← E.hQ.Cadd, add_comm, E.hQ.Cadd] at h
    exact RKTWO.Q_inj E.hQ t h
  have D : Dt cs χ m st ω p R₀ ψ Φ X₀ x F ρ Q fn tn := ⟨E.C, E.hΦ, E.H, E.hρ, E.hρs, E.hQ, E.hQe, hfit, hf, ht, hB, hst⟩
  obtain ⟨hF, hJ⟩ := fam D
  let H : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs := fun C q => if ∃ s, C = Joint χ st m s ∅ then Hb C q else Q t (Hf cs χ m F ρ Q fn tn C q)
  have hH : ∀ C q, Lab χ st m C q → (∀ a ∈ C, 0 < (q a).re) → H C q = Q t (Hf cs χ m F ρ Q fn tn C q) := fun C q hq hpos => by
    show (if _ then _ else _) = _
    split_ifs with h
    · obtain ⟨s, rfl⟩ := h
      rw [E.hH s q hq hpos, hJ s q hq hpos]
    · rfl
  refine ⟨H, ⟨fun C hC l hl => ?_, fun C hC C' hC' b b' c hW q q' hq hq' h1 h2' hpos h3 h4 => ?_⟩, fun s => funext fun q => if_pos ⟨s, rfl⟩⟩
  · obtain ⟨Ψ, h1, h3⟩ := hF.tube C hC l hl
    have hfl : ∀ w ∈ RP B, Flm cs χ m R (fun v => Q t (Ψ v)) w := fun w hw => E.hR _ _ ⟨RP B, ODDEND.RP_open, hw, h1.2⟩
    exact ⟨_, ⟨ODDEND.flatM_of hfl, fun w hw => (hfl w hw).cont.continuousWithinAt, fun w hw e he => (hfl w hw).fr he⟩, fun q hq hpos => (hH C q hq hpos).trans (congrArg (Q t) (h3 q hq hpos))⟩
  · have hp' : ∀ a ∈ C', 0 < (-Complex.I * q' a).re := fun a ha => by
      have e : (-Complex.I * q' a).re = (q' a).im := by simp
      rw [e]
      rw [hW.eq] at ha
      rcases ha with ha | ha
      · exact h4 a ha
      · have hb' : b' ∈ C' := by rw [hW.eq]; exact Or.inr (ODDEND.sl_rfl hM χ hst b')
        have h5 : q' a = q' b' := lab_SL hM χ hst hC'.1 hq' hb' ha
        rw [h5, h1, Complex.neg_im]; linarith
    have hq2 : Lab χ st m C' fun a => -Complex.I * q' a := lab_mI D hq'
    rw [hH C q hq hpos, hH C' _ hq2 hp']
    exact rotm_rot E.hΦ E.hQe t (hF.fit C hC C' hC' b b' c hW q q' hq hq' h1 h2' hpos h3 h4)

end P

end RKB

namespace ODDPLAN

/-- **RANK2 AT EVERY ODD LEVEL** -/
theorem unitProof_RANK2_odd : UNIT_RANK2 Odd := fun B W _ _ M _ _ cs hM h2 χ m ho st hst _ R Hb hI => RKB.rank2_odd hM h2 ho hst hI

end ODDPLAN

end
