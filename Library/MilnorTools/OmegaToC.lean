/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OmDSmulLeft
public import Library.MilnorTools.PosoddOfPeriods
public import Library.MilnorTools.GoodFormRestrictS

@[expose] public section

/-!
# The connection form of type `D` in complex coordinates

HAND PROOF. The simple roots of type `D_n` are `e_i - e_(i+1)` and `e_(n-2) + e_(n-1)` (the coordinates have the numbers `0, …, n-1`).
(1) Each `e_a ± e_b` with `a < b` is an integral combination of the simple roots (`rr2_Lt`): `e_a - e_b` is a sum of consecutive simple roots (`sub_Lt`), and `e_a + e_b` is a sum of such differences and of the last simple root. It has the square length 2, so it is a root.
(2) It is a positive root (`rr2_pos`): the vector `(n-1, n-2, …, 0)` has a product `≥ 0` with each simple root, so also with each positive root. If `e_a ± e_b` were negative, this product would contradict the order `n-1 > n-2 > … > 0`.
(3) Conversely, each positive root has this form (`pos_form`): it has integral coordinates and the square length 2, so it has exactly two non-zero coordinates, which are `±1`; positivity fixes the sign of the first one. Different triples `(a, b, ±)` give different roots (`rr2_inj`).
(4) So a sum over the positive roots is a sum over the pairs `a < b` and the signs (`pos_sum`). In this form the coordinates of the connection form `omega` are the sum `OmD` (`half_sum`: the terms for `(a, b)` and `(b, a)` are equal, so the sum over `a < b` is one half of the sum over `a ≠ b`). This is `omega_toC`.
(5) `reg_toC`: if no root vanishes at `z`, then `z_j ± z_k ≠ 0` for `j ≠ k`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open FOLDU THMRED Set Filter Topology

open scoped InnerProductSpace

namespace DNPOS

variable (n : ℕ) [hn : Fact (4 ≤ n)]

abbrev ED (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- the root `e_a + u e_b` -/
noncomputable def rr2 (a b : Fin n) (u : ℤˣ) : ED n := ev n a + ((u : ℤ) : ℝ) • ev n b

omit hn in
theorem rr2_apply (a b : Fin n) (u : ℤˣ) (k : Fin n) : rr2 n a b u k = (if k = a then 1 else 0) + ((u : ℤ) : ℝ) * (if k = b then 1 else 0) := by
  simp [rr2, ev_apply]

omit hn in
theorem inner_rr2 (a b : Fin n) (u : ℤˣ) (x : ED n) : ⟪rr2 n a b u, x⟫_ℝ = x a + ((u : ℤ) : ℝ) * x b := by
  rw [rr2, inner_add_left, real_inner_smul_left, inner_ev, inner_ev]

/-- the integer span of the simple roots -/
def Lt : AddSubgroup (ED n) where
  carrier := {v | ∃ c : Fin n → ℤ, v = ∑ i, (c i : ℝ) • dv n i}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [← add_smul]; simp⟩
  neg_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨-c, by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [← neg_smul]; simp⟩

theorem dv_Lt (i : Fin n) : dv n i ∈ Lt n := ⟨Pi.single i 1, by
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => (h (Finset.mem_univ i)).elim)]; simp⟩

theorem sub_Lt (d : ℕ) : ∀ a b : Fin n, a.val + d = b.val → ev n a - ev n b ∈ Lt n := by
  induction d with
  | zero => intro a b h; have : a = b := Fin.ext (by omega); subst this; simp [(Lt n).zero_mem]
  | succ d ih =>
    intro a b h
    have hb := b.2
    have h1 : a.val + 1 < n := by omega
    have h2 := dv_Lt n a
    rw [dv_lt n h1] at h2
    have h3 := ih ⟨a.val + 1, h1⟩ b (by simp only; omega)
    have := (Lt n).add_mem h2 h3
    rwa [sub_add_sub_cancel] at this

theorem rr2_Lt {a b : Fin n} (h : a < b) (u : ℤˣ) : rr2 n a b u ∈ Lt n := by
  have h0 := hn.out
  have ha := a.2; have hb := b.2
  have hab : a.val < b.val := h
  have h1 := sub_Lt n (b.val - a.val) a b (by omega)
  rcases Int.units_eq_one_or u with rfl | rfl
  · have h2 := sub_Lt n (n - 2 - a.val) a (ix n 2 (by omega)) (by simp only [ix]; omega)
    have h3 := sub_Lt n (n - 1 - b.val) b (ix n 1 le_rfl) (by simp only [ix]; omega)
    have h4 := dv_Lt n ⟨n - 1, by omega⟩
    rw [dv_last n (by simp only; omega)] at h4
    have := (Lt n).add_mem ((Lt n).add_mem h2 h3) h4
    have e : rr2 n a b 1 = ev n a - ev n (ix n 2 (by omega)) + (ev n b - ev n (ix n 1 le_rfl)) + (ev n (ix n 2 (by omega)) + ev n (ix n 1 le_rfl)) := by
      simp only [rr2, Units.val_one, Int.cast_one, one_smul]; abel
    rw [e]; exact this
  · have e : rr2 n a b (-1) = ev n a - ev n b := by simp [rr2, sub_eq_add_neg]
    rw [e]; exact h1

theorem rr2_norm {a b : Fin n} (h : a ≠ b) (u : ℤˣ) : ⟪rr2 n a b u, rr2 n a b u⟫_ℝ = 2 := by
  rw [inner_rr2, rr2_apply, rr2_apply]
  simp only [if_true, if_neg h, if_neg (Ne.symm h)]
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

theorem rr2_Phi {a b : Fin n} (h : a < b) (u : ℤˣ) : rr2 n a b u ∈ Phi n := ⟨rr2_norm n h.ne u, rr2_Lt n h u⟩

/-- the height functional -/
noncomputable def hv : ED n := WithLp.toLp 2 fun k => ((n : ℝ) - 1 - k.val)

omit hn in
theorem hv_apply (k : Fin n) : hv n k = (n : ℝ) - 1 - k.val := rfl

theorem hv_dv (i : Fin n) : 0 ≤ ⟪dv n i, hv n⟫_ℝ := by
  have h0 := hn.out
  by_cases h : i.val + 1 < n
  · rw [dv_lt n h, inner_sub_left, inner_ev, inner_ev, hv_apply, hv_apply]; push_cast; linarith
  · rw [dv_last n h, inner_add_left, inner_ev, inner_ev, hv_apply, hv_apply]
    have h1 : (((ix n 2 (by omega) : Fin n).val : ℕ) : ℝ) ≤ n - 1 := by
      simp only [ix]; rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have h2 : (((ix n 1 le_rfl : Fin n).val : ℕ) : ℝ) ≤ n - 1 := by
      simp only [ix]; rw [Nat.cast_sub (by omega)]; push_cast; linarith
    linarith

omit hn in
theorem hv_lt {a b : Fin n} (h : a < b) : hv n b < hv n a ∧ 0 ≤ hv n b := by
  rw [hv_apply, hv_apply]
  have h1 : (a.val : ℝ) < b.val := by exact_mod_cast h
  have h2 : (b.val : ℝ) + 1 ≤ n := by exact_mod_cast b.2
  constructor <;> linarith

theorem rr2_pos {a b : Fin n} (h : a < b) (u : ℤˣ) : rr2 n a b u ∈ posRoots (Phi n) (dv n) := by
  have H := realizes_D n
  rcases pos_or_neg H.root H.simple (rr2_Phi n h u) with h1 | h1
  · exact h1
  · exfalso
    have h2 := inner_nonneg_of_pos h1 (hv_dv n)
    rw [inner_neg_left, inner_rr2] at h2
    obtain ⟨h3, h4⟩ := hv_lt n h
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num at h2 <;> linarith

omit hn in
theorem ev_int (k j : Fin n) : ∃ c : ℤ, ev n k j = c := by rw [ev_apply]; split_ifs; exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem dv_int (i k : Fin n) : ∃ c : ℤ, dv n i k = c := by
  by_cases h : i.val + 1 < n
  · obtain ⟨c, h1⟩ := ev_int n i k; obtain ⟨d, h2⟩ := ev_int n ⟨i.val + 1, h⟩ k
    exact ⟨c - d, by rw [dv_lt n h]; simp [h1, h2]⟩
  · have h0 := hn.out
    obtain ⟨c, h1⟩ := ev_int n (ix n 2 (by omega)) k; obtain ⟨d, h2⟩ := ev_int n (ix n 1 le_rfl) k
    exact ⟨c + d, by rw [dv_last n h]; simp [h1, h2]⟩

theorem pos_form {b : ED n} (hb : b ∈ posRoots (Phi n) (dv n)) : ∃ p q : Fin n, ∃ u : ℤˣ, p < q ∧ b = rr2 n p q u := by
  classical
  obtain ⟨hnorm, c, hc⟩ := hb.1
  have h1 : ∀ k, ∃ d : ℤ, b k = d := by
    intro k
    choose e he using fun i => dv_int n i k
    refine ⟨∑ i, c i * e i, ?_⟩
    rw [hc]; simp [he]
  choose d hd using h1
  have h2 : ∑ k, d k ^ 2 = 2 := by
    have h3 : ⟪b, b⟫_ℝ = ∑ k, (d k : ℝ) ^ 2 := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hd]; simp [sq]
    rw [h3] at hnorm; exact_mod_cast hnorm
  have unit : ∀ x : ℤ, x ≠ 0 → x ^ 2 ≤ 2 → x ^ 2 = 1 := by
    intro x hx hx2
    have h5 : -2 < x := by nlinarith
    have h6 : x < 2 := by nlinarith
    interval_cases x <;> simp_all
  obtain ⟨p, hp⟩ : ∃ p, d p ≠ 0 := by
    by_contra h; push Not at h; simp [h] at h2
  have h4 : d p ^ 2 + ∑ k ∈ Finset.univ.erase p, d k ^ 2 = 2 := by rw [Finset.add_sum_erase _ (fun k => d k ^ 2) (Finset.mem_univ p)]; exact h2
  have h4' : 0 ≤ ∑ k ∈ Finset.univ.erase p, d k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 := unit _ hp (by linarith)
  have h6 : ∑ k ∈ Finset.univ.erase p, d k ^ 2 = 1 := by linarith
  obtain ⟨q, hq, hq0⟩ : ∃ q ∈ Finset.univ.erase p, d q ≠ 0 := by
    by_contra h; push Not at h
    rw [Finset.sum_eq_zero fun k hk => by rw [h k hk]; ring] at h6; exact zero_ne_one h6
  have hqp : q ≠ p := (Finset.mem_erase.1 hq).1
  have h7 : d q ^ 2 + ∑ k ∈ (Finset.univ.erase p).erase q, d k ^ 2 = 1 := by rw [Finset.add_sum_erase _ (fun k => d k ^ 2) hq]; exact h6
  have h7' : 0 ≤ ∑ k ∈ (Finset.univ.erase p).erase q, d k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h8 := unit _ hq0 (by linarith)
  have h9 : ∀ k, k ≠ p → k ≠ q → d k = 0 := by
    intro k hk1 hk2
    have h10 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (d k))).1 (by linarith : ∑ k ∈ (Finset.univ.erase p).erase q, d k ^ 2 = 0) k (by simp [hk1, hk2])
    exact pow_eq_zero_iff two_ne_zero |>.1 h10
  have sgn : ∀ x : ℤ, x ^ 2 = 1 → x = 1 ∨ x = -1 := fun x h => sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (one_pow 2).symm)
  have main : ∀ p q : Fin n, p < q → d p ^ 2 = 1 → d q ^ 2 = 1 → (∀ k, k ≠ p → k ≠ q → d k = 0) → ∃ p q : Fin n, ∃ u : ℤˣ, p < q ∧ b = rr2 n p q u := by
    intro p q hpq h5 h8 h9
    have hbk : ∀ x : ED n, ⟪b, x⟫_ℝ = d p * x p + d q * x q := by
      intro x
      rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hpq.ne', Finset.mem_univ q⟩),
        Finset.sum_eq_zero fun k hk => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          rw [hd, h9 k hk.2 hk.1]; simp]
      rw [hd, hd]; simp [mul_comm]
    have h10 := inner_nonneg_of_pos hb (hv_dv n)
    rw [hbk] at h10
    obtain ⟨h11, h12⟩ := hv_lt n hpq
    have hp1 : d p = 1 := by
      rcases sgn _ h5 with h | h
      · exact h
      · exfalso
        rcases sgn _ h8 with h' | h' <;> rw [h, h'] at h10 <;> norm_num at h10 <;> linarith
    refine ⟨p, q, if d q = 1 then 1 else -1, hpq, ?_⟩
    ext k
    rw [rr2_apply, hd]
    have hq1 : ((((if d q = 1 then 1 else -1 : ℤˣ)) : ℤ) : ℝ) = d q := by
      rcases sgn _ h8 with h' | h' <;> simp [h']
    rw [hq1]
    by_cases hk1 : k = p
    · subst hk1; simp [hp1, hpq.ne]
    · by_cases hk2 : k = q
      · subst hk2; simp [hk1]
      · simp [hk1, hk2, h9 k hk1 hk2]
  rcases lt_or_gt_of_ne hqp with h | h
  · exact main q p h h8 h5 fun k a b => h9 k b a
  · exact main p q h h5 h8 h9

/-- the `k`-th complex coordinate as a real linear map -/
noncomputable def tk (k : Fin n) : (ED n × ED n) →ₗ[ℝ] ℂ where
  toFun z := ⟨z.1 k, z.2 k⟩
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' c x := by apply Complex.ext <;> simp

omit hn in
theorem tk_apply (k : Fin n) (z : ED n × ED n) : tk n k z = toC n z k := rfl

omit hn in
theorem cval_rr2 (a b : Fin n) (u : ℤˣ) (z : ED n × ED n) : cval (rr2 n a b u) z = toC n z a + ((u : ℤ) : ℂ) * toC n z b := by
  unfold cval
  rw [inner_rr2, inner_rr2]
  apply Complex.ext <;> simp [toC]

omit hn in
theorem tk_cvec (k : Fin n) (c : ℂ) (b : ED n) : tk n k (cvec c b) = c * (b k : ℂ) := by
  apply Complex.ext <;> simp [tk, cvec]

abbrev Px (n : ℕ) := {q : Fin n × Fin n // q.1 < q.2} × ℤˣ

omit hn in
theorem rr2_inj {i j : Px n} (h : rr2 n i.1.1.1 i.1.1.2 i.2 = rr2 n j.1.1.1 j.1.1.2 j.2) : i = j := by
  obtain ⟨⟨⟨a, b⟩, h1⟩, u⟩ := i
  obtain ⟨⟨⟨c, d⟩, h2⟩, v⟩ := j
  simp only at h h1 h2
  have key : ∀ k, (if k = a then (1 : ℝ) else 0) + ((u : ℤ) : ℝ) * (if k = b then 1 else 0) = (if k = c then 1 else 0) + ((v : ℤ) : ℝ) * (if k = d then 1 else 0) := fun k => by
    rw [← rr2_apply, ← rr2_apply, h]
  have unz : ∀ u : ℤˣ, ((u : ℤ) : ℝ) ≠ 0 := fun u => by rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have ha := key a
  have hc := key c
  have hb := key b
  have hd := key d
  simp only [if_true, if_neg h1.ne, if_neg h2.ne, if_neg h1.ne', if_neg h2.ne', mul_zero, add_zero, mul_one, zero_add] at ha hc hb hd
  have hac : a = c := by
    by_contra hne
    have hne' : c ≠ a := Ne.symm hne
    rw [if_neg hne, zero_add] at ha
    rw [if_neg hne', zero_add] at hc
    have e1 : a = d := by by_contra h3; rw [if_neg h3, mul_zero] at ha; exact one_ne_zero ha
    have e2 : c = b := by by_contra h3; rw [if_neg h3, mul_zero] at hc; exact one_ne_zero hc.symm
    rw [e1, ← e2] at h1; exact absurd h1 (not_lt.2 h2.le)
  subst hac
  have hbd : b = d := by
    by_contra hne
    rw [if_neg h1.ne', if_neg hne] at hb
    simp at hb
  subst hbd
  have huv : u = v := by
    simp only [if_neg h1.ne', if_true, zero_add, mul_one] at hb
    exact Units.ext (by exact_mod_cast hb)
  subst huv; rfl

theorem pos_sum (F : ED n → ED n × ED n) (k : Fin n) : tk n k (∑ᶠ b ∈ posRoots (Phi n) (dv n), F b) = ∑ i : Px n, tk n k (F (rr2 n i.1.1.1 i.1.1.2 i.2)) := by
  have h1 : posRoots (Phi n) (dv n) = Set.range fun i : Px n => rr2 n i.1.1.1 i.1.1.2 i.2 := by
    ext b; constructor
    · intro hb; obtain ⟨p, q, u, h, h2⟩ := pos_form n hb; exact ⟨⟨⟨(p, q), h⟩, u⟩, h2.symm⟩
    · rintro ⟨i, rfl⟩; exact rr2_pos n i.1.2 i.2
  rw [h1, finsum_mem_range (fun i j h => rr2_inj n h), finsum_eq_sum_of_fintype, map_sum]

omit hn in
theorem half_sum (m : ℕ) (z ξ W : CV n) (k : Fin n) :
    (m : ℂ) * ∑ i : Px n, (ξ i.1.1.1 + ((i.2 : ℤ) : ℂ) * ξ i.1.1.2) / (z i.1.1.1 + ((i.2 : ℤ) : ℂ) * z i.1.1.2) * ((W i.1.1.1 + ((i.2 : ℤ) : ℂ) * W i.1.1.2) / 2) *
      ((if k = i.1.1.1 then 1 else 0) + ((i.2 : ℤ) : ℂ) * (if k = i.1.1.2 then 1 else 0)) = OmD m z ξ W k := by
  classical
  let T : Fin n → Fin n → ℂ := fun a b => (ξ a - ξ b) / (z a - z b) * (W a - W b)
  let S : Fin n → Fin n → ℂ := fun a b => (ξ a + ξ b) / (z a + z b) * (W a + W b)
  let δ : Fin n → ℂ := fun a => if k = a then 1 else 0
  let G : Fin n × Fin n → ℂ := fun q => (1 / 2 : ℂ) * ((δ q.1 + δ q.2) * S q.1 q.2 + (δ q.1 - δ q.2) * T q.1 q.2)
  have hS : ∀ a b, S a b = S b a := fun a b => by simp only [S]; rw [add_comm (ξ a), add_comm (z a), add_comm (W a)]
  have hT : ∀ a b, T b a = -T a b := fun a b => by
    have : (ξ a - ξ b) / (z a - z b) = (ξ b - ξ a) / (z b - z a) := by rw [← neg_sub (ξ b), ← neg_sub (z b), neg_div_neg_eq]
    simp only [T]; rw [this]; ring
  have h1 : ∑ i : Px n, (ξ i.1.1.1 + ((i.2 : ℤ) : ℂ) * ξ i.1.1.2) / (z i.1.1.1 + ((i.2 : ℤ) : ℂ) * z i.1.1.2) * ((W i.1.1.1 + ((i.2 : ℤ) : ℂ) * W i.1.1.2) / 2) *
      ((if k = i.1.1.1 then 1 else 0) + ((i.2 : ℤ) : ℂ) * (if k = i.1.1.2 then 1 else 0)) = ∑ a, ∑ b, if a < b then G (a, b) else 0 := by
    rw [Fintype.sum_prod_type]
    have h2 : ∀ q : {q : Fin n × Fin n // q.1 < q.2}, ∑ u : ℤˣ, (ξ q.1.1 + ((u : ℤ) : ℂ) * ξ q.1.2) / (z q.1.1 + ((u : ℤ) : ℂ) * z q.1.2) * ((W q.1.1 + ((u : ℤ) : ℂ) * W q.1.2) / 2) *
        ((if k = q.1.1 then 1 else 0) + ((u : ℤ) : ℂ) * (if k = q.1.2 then 1 else 0)) = G q.1 := fun q => by
      rw [sum_units]
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul, G, S, T, δ, ← sub_eq_add_neg]
      ring
    rw [Finset.sum_congr rfl fun q _ => h2 q, ← Finset.sum_subtype (Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2) (by simp) G, Finset.sum_filter, Fintype.sum_prod_type]
  have h3 : ∑ a, ∑ b, (if a < b then G (a, b) else 0) = ∑ a, ∑ b, (1 / 2 : ℂ) * (δ a * (if b = a then 0 else S a b + T a b)) := by
    refine sum_sym fun a b => ?_
    rcases lt_trichotomy a b with h | h | h
    · simp only [G, if_pos h, if_neg h.not_gt, if_neg h.ne, if_neg h.ne']
      rw [hS b a, hT a b]; ring
    · subst h; simp
    · simp only [G, if_pos h, if_neg h.not_gt, if_neg h.ne, if_neg h.ne']
      rw [hS b a, hT a b]; ring
  rw [h1, h3]
  have h4 : ∀ a, ∑ b, (1 / 2 : ℂ) * (δ a * (if b = a then 0 else S a b + T a b)) = if a = k then (1 / 2) * ∑ b, (if b = k then 0 else S k b + T k b) else 0 := fun a => by
    by_cases h : a = k
    · subst h; simp only [δ, if_true, one_mul]; rw [Finset.mul_sum]
    · simp [δ, h, Ne.symm h]
  simp only [h4]
  rw [Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)]
  unfold OmD
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b = k
  · simp [h]
  · simp only [if_neg h, S, T]; ring

theorem omega_toC (m : ℕ) (x u w : ED n × ED n) : toC n (omega (Phi n) (dv n) m x u w) = OmD m (toC n x) (toC n u) (toC n w) := by
  funext k
  rw [← half_sum, ← tk_apply]
  unfold omega
  rw [map_smul, pos_sum]
  rw [show ∀ c : ℂ, (m : ℝ) • c = (m : ℂ) * c from fun c => by simp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tk_cvec, cval_rr2, cval_rr2, cval_rr2, rr2_apply]
  congr 1
  push_cast
  split_ifs <;> simp

theorem reg_toC {z : ED n × ED n} (h : ∀ b ∈ Phi n, cval b z ≠ 0) : toC n z ∈ RegS n := by
  have key : ∀ a b : Fin n, a < b → toC n z a - toC n z b ≠ 0 ∧ toC n z a + toC n z b ≠ 0 := by
    intro a b hab
    have h1 := h _ (rr2_Phi n hab 1)
    have h2 := h _ (rr2_Phi n hab (-1))
    rw [cval_rr2] at h1 h2
    exact ⟨by simpa [sub_eq_add_neg] using h2, by simpa using h1⟩
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · obtain ⟨h2, h3⟩ := key j k h1
    exact ⟨fun h => h2 (by linear_combination -h), fun h => h3 (by linear_combination h)⟩
  · obtain ⟨h2, h3⟩ := key k j h1
    exact ⟨h2, h3⟩

end DNPOS
