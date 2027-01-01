/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.GcdEqOneOfDvdTwo

@[expose] public section

/-!
# The degrees of a finite reflection group: dual pairs, multiplicities and orbit counts

HAND PROOF. Let `N` and weights `a_i` be given; put `z_i = N/a_i - 2`, `P_v = ∏_(v | a_i) (1 + z_i)` and `T = 2 P_1 - ∑_(v | N) φ(v) P_v`. (1) `TT_eq`: expand the products and use `∑_(v | g) φ(v) = g`. This gives
`T = ∑_J (2 - g_J) z^J` with `g_J = gcd(N, a_j : j in J)`. (2) `thmA`, `thmB1`, `thm6A_odd`, `thm6A_even` bound this sum from below when one weight is `1` or `2` and the other weights are small against `N`. The case of the full set
of degrees takes out the degrees `2`, `h` and one more index first. (3) `DegSys` is a list of degrees, all at least `2`, with `2` once and a dual permutation `d_i + d_σ(i) = h + 2`. Its multiplicities obey the laws `MuSys` (`muSys`).
`thmC` shows that such multiplicities are of one of a short list of kinds: take the least `c` with `μ(c+1) = 1 + μ(c-1)` and treat the cases no such `c`, `c = 1`, `c` odd and `c` even. (4) `lemmaR` (rank at most 4) and `thmM` (rank at
least 5) apply the bounds to each stratum: a divisor `k` of `mh + 2` with `gcd(N, d_i/k) = 1`. The result is `T > N` at each stratum with at least three weights and `m ≥ 3` (`count_T`). One set of numbers, `h = 30`, `k = 4`, `N = 23`,
is done by direct computation (`case_m3`). (5) For a finite irreducible `W` the laws and the duality of the degrees come from the imported files, and they make the degrees of `W` such a system (`unitProof_L101MS`).

FIDELITY. This is a support file; it states no printed result. The kinds in (3) are kinds of multiplicity functions; the classification of the finite reflection groups is not used.
-/

section

namespace L101MS.SP

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- `gJ N a J = gcd(N, a_j : j ∈ J)`; `gJ N a ∅ = N`. -/
def gJ (N : ℕ) (a : ι → ℕ) (J : Finset ι) : ℕ := Nat.gcd N (J.gcd a)

/-- `P_v = ∏_{i ∈ I, v ∣ a_i} (1 + z_i)`. -/
def PV {R : Type*} [CommRing R] (I : Finset ι) (a : ι → ℕ) (z : ι → R) (v : ℕ) : R :=
  ∏ i ∈ I.filter (fun i => v ∣ a i), (1 + z i)

/-- `T = 2 P_1 - ∑_{v ∣ N} φ(v) P_v`, that is `P_1 - ∑_{1 < v ∣ N} φ(v) P_v`. -/
def TT {R : Type*} [CommRing R] (N : ℕ) (I : Finset ι) (a : ι → ℕ) (z : ι → R) : R :=
  2 * PV I a z 1 - ∑ v ∈ N.divisors, (v.totient : R) * PV I a z v

omit [DecidableEq ι] in
theorem filter_divisors_eq (N : ℕ) (hN : N ≠ 0) (a : ι → ℕ) (J : Finset ι) :
    N.divisors.filter (fun v => ∀ j ∈ J, v ∣ a j) = (gJ N a J).divisors := by
  have hg : Nat.gcd N (J.gcd a) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hN)).ne'
  ext v
  simp only [Finset.mem_filter, Nat.mem_divisors, gJ, Nat.dvd_gcd_iff, Finset.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨⟨h1, h2⟩, hg⟩
  · rintro ⟨⟨h1, h2⟩, _⟩
    exact ⟨⟨h1, hN⟩, h2⟩

omit [DecidableEq ι] in
theorem PV_eq {R : Type*} [CommRing R] (I : Finset ι) (a : ι → ℕ) (z : ι → R) (v : ℕ) :
    PV I a z v = ∑ J ∈ I.powerset, if (∀ j ∈ J, v ∣ a j) then ∏ j ∈ J, z j else 0 := by
  unfold PV
  rw [Finset.prod_filter]
  have h : ∀ i ∈ I, (if v ∣ a i then 1 + z i else 1) = 1 + (if v ∣ a i then z i else 0) := by
    intro i _
    split_ifs <;> simp
  rw [Finset.prod_congr rfl h, Finset.prod_one_add]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  exact Finset.prod_ite_zero

omit [DecidableEq ι] in
/-- Lemma 2, first part: `∑_{v ∣ N} φ(v) P_v = ∑_{J ⊆ I} g_J z^J`, for any `z`. -/
theorem sum_totient_PV {R : Type*} [CommRing R] {N : ℕ} (hN : N ≠ 0) (I : Finset ι) (a : ι → ℕ) (z : ι → R) :
    ∑ v ∈ N.divisors, (v.totient : R) * PV I a z v = ∑ J ∈ I.powerset, (gJ N a J : R) * ∏ j ∈ J, z j := by
  simp_rw [PV_eq, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [← Finset.sum_filter, ← Finset.sum_mul, filter_divisors_eq N hN a J, ← Nat.cast_sum, Nat.sum_totient]

omit [DecidableEq ι] in
/-- Lemma 2: `T = ∑_{J ⊆ I} (2 - g_J) z^J`, for any `z`. -/
theorem TT_eq {R : Type*} [CommRing R] {N : ℕ} (hN : N ≠ 0) (I : Finset ι) (a : ι → ℕ) (z : ι → R) :
    TT N I a z = ∑ J ∈ I.powerset, (2 - (gJ N a J : R)) * ∏ j ∈ J, z j := by
  unfold TT
  rw [sum_totient_PV hN]
  have h1 : PV I a z 1 = ∑ J ∈ I.powerset, ∏ j ∈ J, z j := by
    unfold PV
    rw [Finset.filter_true_of_mem (fun i _ => one_dvd (a i)), Finset.prod_one_add]
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  ring

/-- Theorem A, identity: a weight `a_{i0} = 1` with `z_{i0} = N - 2` gives `T = ∑_{J ⊆ I - i0} (N - g_J) z^J`. -/
theorem TT_weight_one {R : Type*} [CommRing R] {N : ℕ} (hN : N ≠ 0) (I' : Finset ι) (a : ι → ℕ) (z : ι → R)
    {i0 : ι} (hi0 : i0 ∉ I') (ha0 : a i0 = 1) (hz0 : z i0 = (N : R) - 2) :
    TT N (insert i0 I') a z = ∑ J ∈ I'.powerset, ((N : R) - gJ N a J) * ∏ j ∈ J, z j := by
  rw [TT_eq hN, Finset.sum_powerset_insert hi0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun J hJ => ?_)
  have hJ' : i0 ∉ J := fun h => hi0 (Finset.mem_powerset.mp hJ h)
  have hg : gJ N a (insert i0 J) = 1 := by
    unfold gJ
    rw [Finset.gcd_insert, ha0]
    simp
  rw [hg, Finset.prod_insert hJ', hz0]
  push_cast
  ring

omit [DecidableEq ι] in
theorem sum_singletons_le (s : Finset ι) (f : Finset ι → ℚ) (hf : ∀ J ∈ s.powerset, 0 ≤ f J) :
    ∑ j ∈ s, f {j} ≤ ∑ J ∈ s.powerset, f J := by
  have hsub : s.map ⟨fun j => ({j} : Finset ι), Finset.singleton_injective⟩ ⊆ s.powerset := by
    intro J hJ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hJ
    simpa using hj
  calc ∑ j ∈ s, f {j} = ∑ J ∈ s.map ⟨fun j => ({j} : Finset ι), Finset.singleton_injective⟩, f J :=
        (Finset.sum_map s ⟨fun j => ({j} : Finset ι), Finset.singleton_injective⟩ f).symm
    _ ≤ ∑ J ∈ s.powerset, f J := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun J hJ _ => hf J hJ)

/-- Theorem A, bound: a weight `1`, at least two other weights, and `3 a_j < N` for each of them give `T > 4N/3`. -/
theorem thmA {N : ℕ} (hN : 0 < N) (I' : Finset ι) (a : ι → ℕ) (z : ι → ℚ) (hz : ∀ i, z i = (N : ℚ) / a i - 2)
    {i0 : ι} (hi0 : i0 ∉ I') (ha0 : a i0 = 1)
    (hpos : ∀ i ∈ I', 0 < a i) (hx : ∀ i ∈ I', 3 * a i < N) (hs : 2 ≤ I'.card) :
    4 * (N : ℚ) < 3 * TT N (insert i0 I') a z := by
  rw [TT_weight_one hN.ne' I' a z hi0 ha0 (by rw [hz, ha0]; simp)]
  have hzpos : ∀ i ∈ I', 0 < z i := by
    intro i hi
    have h1 : (0:ℚ) < a i := by exact_mod_cast hpos i hi
    have h2 : (3:ℚ) * a i < N := by exact_mod_cast hx i hi
    rw [hz, sub_pos, lt_div_iff₀ h1]
    linarith
  have hgle : ∀ J : Finset ι, (gJ N a J : ℚ) ≤ N := fun J => by
    exact_mod_cast Nat.le_of_dvd hN (Nat.gcd_dvd_left _ _)
  have hnonneg : ∀ J ∈ I'.powerset, 0 ≤ ((N : ℚ) - gJ N a J) * ∏ j ∈ J, z j := by
    intro J hJ
    exact mul_nonneg (sub_nonneg.mpr (hgle J))
      (Finset.prod_nonneg fun j hj => (hzpos j (Finset.mem_powerset.mp hJ hj)).le)
  have hsingle : ∀ j ∈ I', 2 * (N : ℚ) / 3 < ((N : ℚ) - gJ N a {j}) * ∏ i ∈ ({j} : Finset ι), z i := by
    intro j hj
    rw [Finset.prod_singleton]
    have hg : (gJ N a {j} : ℚ) ≤ a j := by
      have hd : gJ N a {j} ∣ a j := by
        unfold gJ
        rw [Finset.gcd_singleton, normalize_eq]
        exact Nat.gcd_dvd_right _ _
      exact_mod_cast Nat.le_of_dvd (hpos j hj) hd
    have h1 : (0:ℚ) < a j := by exact_mod_cast hpos j hj
    have h2 : (3:ℚ) * a j < N := by exact_mod_cast hx j hj
    have ht : (N:ℚ) / a j * a j = N := div_mul_cancel₀ _ h1.ne'
    have ht3 : 3 < (N:ℚ) / a j := by
      rw [lt_div_iff₀ h1]
      linarith
    rw [hz]
    generalize (N:ℚ) / a j = t at ht ht3 ⊢
    have key : 2 * (N:ℚ) / 3 < ((N:ℚ) - a j) * (t - 2) := by
      rw [← ht]
      nlinarith [mul_pos h1 (mul_pos (by linarith : (0:ℚ) < 3 * t - 2) (by linarith : (0:ℚ) < t - 3))]
    calc 2 * (N:ℚ) / 3 < ((N:ℚ) - a j) * (t - 2) := key
      _ ≤ ((N:ℚ) - gJ N a {j}) * (t - 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hle : ∑ j ∈ I', ((N : ℚ) - gJ N a {j}) * ∏ i ∈ ({j} : Finset ι), z i
      ≤ ∑ J ∈ I'.powerset, ((N : ℚ) - gJ N a J) * ∏ j ∈ J, z j :=
    sum_singletons_le I' (fun J => ((N : ℚ) - gJ N a J) * ∏ j ∈ J, z j) hnonneg
  have hlt : ∑ j ∈ I', 2 * (N : ℚ) / 3 < ∑ j ∈ I', ((N : ℚ) - gJ N a {j}) * ∏ i ∈ ({j} : Finset ι), z i :=
    Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hsingle
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hc : (2:ℚ) ≤ I'.card := by exact_mod_cast hs
  have hN0 : (0:ℚ) < N := by exact_mod_cast hN
  nlinarith [mul_le_mul_of_nonneg_right hc hN0.le]

/-- (A2) in rank two (`k = 1`, weights `2` and `h`, `N = m h + 2`, `h ≥ 3`): the weight `h` never divides `N`. -/
theorem a2_rank_two {m h : ℕ} (hh : 3 ≤ h) : ¬ h ∣ m * h + 2 := by
  intro hd
  have h2 : h ∣ 2 := (Nat.dvd_add_right (Dvd.intro_left m rfl)).mp hd
  have := Nat.le_of_dvd (by norm_num) h2
  omega

end L101MS.SP

end

section

namespace L101MS.SP

open Finset

section B1

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem gJ_insert' [DecidableEq ι] (N : ℕ) (a : ι → ℕ) (i : ι) (J : Finset ι) :
    gJ N a (insert i J) = Nat.gcd (gJ N a J) (a i) := by
  unfold gJ
  rw [Finset.gcd_insert]
  show Nat.gcd N (Nat.gcd (a i) (J.gcd a)) = Nat.gcd (Nat.gcd N (J.gcd a)) (a i)
  rw [Nat.gcd_comm (a i), ← Nat.gcd_assoc]

theorem sum_powerset_insert3 (s : Finset ι) {a b c : ι} (ha : a ∉ insert b (insert c s)) (hb : b ∉ insert c s)
    (hc : c ∉ s) (f : Finset ι → ℚ) :
    ∑ t ∈ (insert a (insert b (insert c s))).powerset, f t =
      ∑ t ∈ s.powerset, (f t + f (insert c t) + f (insert b t) + f (insert b (insert c t)) + f (insert a t)
        + f (insert a (insert c t)) + f (insert a (insert b t)) + f (insert a (insert b (insert c t)))) := by
  rw [Finset.sum_powerset_insert ha, Finset.sum_powerset_insert hb, Finset.sum_powerset_insert hb,
    Finset.sum_powerset_insert hc, Finset.sum_powerset_insert hc, Finset.sum_powerset_insert hc,
    Finset.sum_powerset_insert hc]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  ring

end B1

/-- the coefficient `C(x)` of step 4 with `z_2`, `z_h` as parameters -/
def Cf (x h : ℕ) (z2 zh : ℚ) : ℚ :=
  (2 - (x : ℚ)) + (2 - (Nat.gcd x h : ℚ)) * zh + (2 - (Nat.gcd x 2 : ℚ)) * z2
    + (2 - (Nat.gcd (Nat.gcd x h) 2 : ℚ)) * (z2 * zh)

theorem gcd_h_dvd_two {m h x : ℕ} (hx : x ∣ m * h + 2) : Nat.gcd x h ∣ 2 := by
  have h1 : Nat.gcd x h ∣ m * h + 2 := dvd_trans (Nat.gcd_dvd_left x h) hx
  have h2 : Nat.gcd x h ∣ m * h := dvd_mul_of_dvd_right (Nat.gcd_dvd_right x h) m
  exact (Nat.dvd_add_right h2).mp h1

theorem gcd_eq_one_of_dvd_two {g x : ℕ} (hg : g ∣ 2) (hgx : g ∣ x) (hx : Odd x) : g = 1 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp hg with h1 | h1
  · exact h1
  · exfalso
    rw [h1] at hgx
    have := Nat.odd_iff.mp hx
    omega

theorem Cf_any {x h : ℕ} {z2 zh : ℚ} (hz2 : 0 ≤ z2) (hzh : 0 ≤ zh) (hx : Nat.gcd x h ∣ 2) :
    2 - (x : ℚ) ≤ Cf x h z2 zh := by
  unfold Cf
  have g1 : (Nat.gcd x h : ℚ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd (by norm_num) hx
  have g2 : (Nat.gcd x 2 : ℚ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right x 2)
  have g3 : (Nat.gcd (Nat.gcd x h) 2 : ℚ) ≤ 2 := by
    exact_mod_cast Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right _ 2)
  have a1 : 0 ≤ (2 - (Nat.gcd x h : ℚ)) * zh := mul_nonneg (by linarith) hzh
  have a2 : 0 ≤ (2 - (Nat.gcd x 2 : ℚ)) * z2 := mul_nonneg (by linarith) hz2
  have a3 : 0 ≤ (2 - (Nat.gcd (Nat.gcd x h) 2 : ℚ)) * (z2 * zh) := mul_nonneg (by linarith) (mul_nonneg hz2 hzh)
  linarith

theorem Cf_odd {x h : ℕ} {z2 zh : ℚ} (hx : Nat.gcd x h ∣ 2) (hxo : Odd x) :
    Cf x h z2 zh = 1 - (x : ℚ) + (1 + z2) * (1 + zh) := by
  have e1 : Nat.gcd x h = 1 := gcd_eq_one_of_dvd_two hx (Nat.gcd_dvd_left x h) hxo
  have e2 : Nat.gcd x 2 = 1 := gcd_eq_one_of_dvd_two (Nat.gcd_dvd_right x 2) (Nat.gcd_dvd_left x 2) hxo
  unfold Cf
  rw [e1, e2]
  norm_num
  ring

theorem Cf_hodd {x h : ℕ} {z2 zh : ℚ} (hz2 : 0 ≤ z2) (hx : Nat.gcd x h ∣ 2) (hho : Odd h) :
    2 - (x : ℚ) + zh * (1 + z2) ≤ Cf x h z2 zh := by
  have e1 : Nat.gcd x h = 1 := gcd_eq_one_of_dvd_two hx (Nat.gcd_dvd_right x h) hho
  have g2 : (Nat.gcd x 2 : ℚ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right x 2)
  have a2 : 0 ≤ (2 - (Nat.gcd x 2 : ℚ)) * z2 := mul_nonneg (by linarith) hz2
  unfold Cf
  rw [e1]
  norm_num
  nlinarith [a2]

/-- `T` with the three indices `i2`, `ih`, `js` taken out: a sum over the subsets `t` of the rest -/
theorem TT_three {ι : Type*} [DecidableEq ι] {N : ℕ} (hN : N ≠ 0) (s : Finset ι) (a : ι → ℕ) (z : ι → ℚ)
    {i2 ih js : ι} (h2 : i2 ∉ insert ih (insert js s)) (hh : ih ∉ insert js s) (hj : js ∉ s)
    (ha2 : a i2 = 2) :
    TT N (insert i2 (insert ih (insert js s))) a z =
      ∑ t ∈ s.powerset, (∏ j ∈ t, z j) *
        (Cf (gJ N a t) (a ih) (z i2) (z ih) + z js * Cf (Nat.gcd (gJ N a t) (a js)) (a ih) (z i2) (z ih)) := by
  rw [TT_eq hN, sum_powerset_insert3 s h2 hh hj]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have hts : t ⊆ s := Finset.mem_powerset.mp ht
  have hjt : js ∉ t := fun hm => hj (hts hm)
  have hht : ih ∉ t := fun hm => hh (Finset.mem_insert_of_mem (hts hm))
  have hhjt : ih ∉ insert js t := by
    rw [Finset.mem_insert, not_or]
    exact ⟨fun he => hh (by rw [he]; exact Finset.mem_insert_self js s), hht⟩
  have h2t : i2 ∉ t := fun hm => h2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hts hm)))
  have h2j : i2 ≠ js := fun he =>
    h2 (by rw [he]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self js s))
  have h2h : i2 ≠ ih := fun he => h2 (by rw [he]; exact Finset.mem_insert_self ih _)
  have h2jt : i2 ∉ insert js t := by
    rw [Finset.mem_insert, not_or]; exact ⟨h2j, h2t⟩
  have h2ht : i2 ∉ insert ih t := by
    rw [Finset.mem_insert, not_or]; exact ⟨h2h, h2t⟩
  have h2hjt : i2 ∉ insert ih (insert js t) := by
    rw [Finset.mem_insert, not_or]; exact ⟨h2h, h2jt⟩
  simp only [Finset.prod_insert h2hjt, Finset.prod_insert h2ht, Finset.prod_insert h2jt,
    Finset.prod_insert h2t, Finset.prod_insert hhjt, Finset.prod_insert hht, Finset.prod_insert hjt,
    gJ_insert', ha2]
  unfold Cf
  ring

set_option maxHeartbeats 400000 in
/-- the core inequality of step 4: each bracket is larger than `D = m h + 2` -/
theorem bracket_gt {m h x dj : ℕ} {w z2 zh : ℚ} (hm : 3 ≤ m) (hh : 4 ≤ h) (hx : x ∣ m * h + 2)
    (hdj : 0 < dj) (hdjh : dj + 1 ≤ h) (hw : 2 * ((m : ℚ) - 1) * h ≤ w * ((h : ℚ) + 2))
    (hpar : Even (m * h + 2) → Even h → Odd dj)
    (hz2 : z2 = ((m * h + 2 : ℕ) : ℚ) / 2 - 2) (hzh : zh = ((m * h + 2 : ℕ) : ℚ) / h - 2) :
    ((m * h + 2 : ℕ) : ℚ) < Cf x h z2 zh + w * Cf (Nat.gcd x dj) h z2 zh := by
  have hD0 : 0 < m * h + 2 := by omega
  have hxle : x ≤ m * h + 2 := Nat.le_of_dvd hD0 hx
  have hx' : Nat.gcd x dj ∣ m * h + 2 := dvd_trans (Nat.gcd_dvd_left x dj) hx
  have hx'le : Nat.gcd x dj ≤ dj := Nat.le_of_dvd hdj (Nat.gcd_dvd_right x dj)
  have g1 : Nat.gcd x h ∣ 2 := gcd_h_dvd_two hx
  have g2 : Nat.gcd (Nat.gcd x dj) h ∣ 2 := gcd_h_dvd_two hx'
  have hmq : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hhq : (4 : ℚ) ≤ h := by exact_mod_cast hh
  have hhpos : (0 : ℚ) < h := by linarith
  have hh0 : (h : ℚ) ≠ 0 := hhpos.ne'
  have hDq : ((m * h + 2 : ℕ) : ℚ) = (m : ℚ) * h + 2 := by push_cast; ring
  have hmh : 3 * (h : ℚ) ≤ m * h := mul_le_mul_of_nonneg_right hmq hhpos.le
  have hA : (1 + z2) * (1 + zh) = (m : ℚ) * (m - 1) * h / 2 + m := by
    rw [hz2, hzh, hDq]; field_simp; ring
  have hB : zh * (1 + z2) = (m : ℚ) * (m - 2) * h / 2 + m := by
    rw [hz2, hzh, hDq]; field_simp; ring
  have hz2nn : 0 ≤ z2 := by rw [hz2, hDq]; linarith
  have hzhnn : 0 ≤ zh := by
    rw [hzh, hDq, sub_nonneg, le_div_iff₀ hhpos]; linarith
  have hw83 : (8 : ℚ) / 3 ≤ w := by
    by_contra hc
    push_neg at hc
    linarith [mul_lt_mul_of_pos_right hc (by linarith : (0 : ℚ) < h + 2)]
  have hAge : (m : ℚ) * h + m ≤ (m : ℚ) * (m - 1) * h / 2 + m := by
    linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℚ) ≤ m) hhpos.le) (by linarith : (0 : ℚ) ≤ m - 3)]
  have hxq : (x : ℚ) ≤ m * h + 2 := by
    have : ((x : ℕ) : ℚ) ≤ ((m * h + 2 : ℕ) : ℚ) := by exact_mod_cast hxle
    linarith
  have hx'q : (Nat.gcd x dj : ℚ) ≤ h - 1 := by
    have h1 : Nat.gcd x dj + 1 ≤ h := by omega
    have h2 : ((Nat.gcd x dj + 1 : ℕ) : ℚ) ≤ h := by exact_mod_cast h1
    push_cast at h2
    linarith
  rcases Nat.even_or_odd (m * h + 2) with hDe | hDo
  · rcases Nat.even_or_odd h with hhe | hho
    ·
      have hx'o : Odd (Nat.gcd x dj) := Odd.of_dvd_nat (hpar hDe hhe) (Nat.gcd_dvd_right x dj)
      have c1 : 2 - (x : ℚ) ≤ Cf x h z2 zh := Cf_any hz2nn hzhnn g1
      rw [Cf_odd g2 hx'o, hA]
      have hc : (m - 1 : ℚ) * h + m + 2 ≤ 1 - (Nat.gcd x dj : ℚ) + ((m : ℚ) * (m - 1) * h / 2 + m) := by
        linarith
      have hc0 : 0 ≤ 1 - (Nat.gcd x dj : ℚ) + ((m : ℚ) * (m - 1) * h / 2 + m) := by linarith
      have hu : (0 : ℚ) ≤ m - 3 := by linarith
      have h2mh : (0 : ℚ) ≤ 2 * ((m : ℚ) - 1) * h := by linarith
      have key := mul_le_mul_of_nonneg_right hw hc0
      have key2 := mul_le_mul_of_nonneg_left hc h2mh
      have poly : (2 * ((m : ℚ) * h + 2) - 2) * ((h : ℚ) + 2)
          < 2 * ((m : ℚ) - 1) * h * ((m - 1 : ℚ) * h + m + 2) := by
        linarith [mul_nonneg (mul_nonneg hu hu) (sq_nonneg (h : ℚ)), mul_nonneg hu (sq_nonneg (h : ℚ)),
          mul_nonneg (mul_nonneg hu hu) hhpos.le, mul_nonneg hu hhpos.le, sq_nonneg (h : ℚ)]
      have hwc : 2 * ((m : ℚ) * h + 2) - 2
          < w * (1 - (Nat.gcd x dj : ℚ) + ((m : ℚ) * (m - 1) * h / 2 + m)) := by
        by_contra hcon
        push_neg at hcon
        have := mul_le_mul_of_nonneg_right hcon (by linarith : (0 : ℚ) ≤ h + 2)
        linarith
      rw [hDq]
      linarith
    ·
      have hmh_e : Even (m * h) := (Nat.even_add.mp hDe).mpr ⟨1, rfl⟩
      have hme : Even m := by
        rcases Nat.even_mul.mp hmh_e with h1 | h1
        · exact h1
        · exact absurd h1 (Nat.not_even_iff_odd.mpr hho)
      have hm4 : 4 ≤ m := by obtain ⟨r, hr⟩ := hme; omega
      have hm4q : (4 : ℚ) ≤ m := by exact_mod_cast hm4
      have c1 := Cf_hodd (zh := zh) hz2nn g1 hho
      have c2 := Cf_hodd (zh := zh) hz2nn g2 hho
      rw [hB] at c1 c2
      have hBge : (m : ℚ) * h + m ≤ (m : ℚ) * (m - 2) * h / 2 + m := by
        linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℚ) ≤ m) hhpos.le) (by linarith : (0 : ℚ) ≤ m - 4)]
      have hmh4 : 4 * (h : ℚ) ≤ m * h := mul_le_mul_of_nonneg_right hm4q hhpos.le
      have hc0 : 0 ≤ Cf (Nat.gcd x dj) h z2 zh := by linarith
      have key := mul_le_mul_of_nonneg_right hw83 hc0
      rw [hDq]
      linarith
  ·
    have hxo : Odd x := Odd.of_dvd_nat hDo hx
    have hx'o : Odd (Nat.gcd x dj) := Odd.of_dvd_nat hDo hx'
    rw [Cf_odd g1 hxo, Cf_odd g2 hx'o, hA]
    have hc0 : 0 ≤ 1 - (Nat.gcd x dj : ℚ) + ((m : ℚ) * (m - 1) * h / 2 + m) := by linarith
    have key := mul_le_mul_of_nonneg_right hw83 hc0
    rw [hDq]
    linarith

/-- a sum over the subsets with nonnegative products and brackets above `c` is above `c` -/
theorem sum_gt_of_bracket {ι : Type*} (s : Finset ι) (z : ι → ℚ) (br : Finset ι → ℚ) (c : ℚ)
    (hz : ∀ i ∈ s, 0 ≤ z i) (hbr : ∀ t ∈ s.powerset, c < br t) (hc : 0 ≤ c) :
    c < ∑ t ∈ s.powerset, (∏ j ∈ t, z j) * br t := by
  have hnn : ∀ t ∈ s.powerset, 0 ≤ (∏ j ∈ t, z j) * br t := by
    intro t ht
    have hts := Finset.mem_powerset.mp ht
    exact mul_nonneg (Finset.prod_nonneg (fun j hj => hz j (hts hj))) (by linarith [hbr t ht])
  have key := Finset.single_le_sum hnn (Finset.empty_mem_powerset s)
  rw [Finset.prod_empty, one_mul] at key
  linarith [hbr ∅ (Finset.empty_mem_powerset s)]

/-- the index `js` of step 4: not the degree 2, not the degree h, `2 d ≤ h + 2`, odd when `D` and `h` are even -/
theorem exists_js {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (h D : ℕ) (σ : Equiv.Perm ι)
    (hdual : ∀ i, d i + d (σ i) = h + 2) {i2 ih : ι} (hi2 : d i2 = 2) (hih : d ih = h)
    (huniq : ∀ i, d i = 2 → i = i2) (hhuniq : ∀ i, d i = h → i = ih)
    (hcard : 3 ≤ Fintype.card ι) (hstrat : gJ D d Finset.univ = 1) :
    ∃ j, j ≠ i2 ∧ j ≠ ih ∧ 2 * d j ≤ h + 2 ∧ (Even D → Even h → Odd (d j)) := by
  by_cases hpar : Even D ∧ Even h
  · obtain ⟨hDe, hhe⟩ := hpar
    have hodd : ∃ i, Odd (d i) := by
      by_contra hc
      push_neg at hc
      have h2 : 2 ∣ gJ D d Finset.univ := by
        unfold gJ
        refine Nat.dvd_gcd (even_iff_two_dvd.mp hDe) ?_
        rw [Finset.dvd_gcd_iff]
        intro i _
        exact even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (hc i))
      rw [hstrat] at h2
      exact absurd (Nat.le_of_dvd one_pos h2) (by norm_num)
    obtain ⟨i, hi⟩ := hodd
    have hi' : d i % 2 = 1 := Nat.odd_iff.mp hi
    have hh' : h % 2 = 0 := Nat.even_iff.mp hhe
    have hi2' : i ≠ i2 := by
      intro he; rw [he, hi2] at hi'; omega
    have hih' : i ≠ ih := by
      intro he; rw [he, hih] at hi'; omega
    by_cases hle : 2 * d i ≤ h + 2
    · exact ⟨i, hi2', hih', hle, fun _ _ => hi⟩
    · have hd := hdual i
      have hs' : d (σ i) % 2 = 1 := by omega
      refine ⟨σ i, ?_, ?_, by omega, fun _ _ => Nat.odd_iff.mpr hs'⟩
      · intro he; rw [he, hi2] at hs'; omega
      · intro he; rw [he, hih] at hs'; omega
  · have hex : ∃ j, j ≠ i2 ∧ j ≠ ih := by
      have hc : ({i2, ih} : Finset ι).card < (Finset.univ : Finset ι).card := by
        rw [Finset.card_univ]
        exact lt_of_le_of_lt Finset.card_le_two (by omega)
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
      exact ⟨j, fun he => hj (by simp [he]), fun he => hj (by simp [he])⟩
    obtain ⟨j, hj2, hjh⟩ := hex
    by_cases hle : 2 * d j ≤ h + 2
    · exact ⟨j, hj2, hjh, hle, fun hD hh => absurd ⟨hD, hh⟩ hpar⟩
    · have hd := hdual j
      refine ⟨σ j, ?_, ?_, by omega, fun hD hh => absurd ⟨hD, hh⟩ hpar⟩
      · intro he
        apply hjh
        apply hhuniq
        rw [he, hi2] at hd
        omega
      · intro he
        apply hj2
        apply huniq
        rw [he, hih] at hd
        omega

theorem thmB1 {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (h m : ℕ) (σ : Equiv.Perm ι)
    (hm : 3 ≤ m) (hdual : ∀ i, d i + d (σ i) = h + 2) (hd2 : ∀ i, 2 ≤ d i)
    {i2 : ι} (hi2 : d i2 = 2) (huniq : ∀ i, d i = 2 → i = i2)
    (hcard : 3 ≤ Fintype.card ι) (hstrat : gJ (m * h + 2) d Finset.univ = 1) :
    ((m * h + 2 : ℕ) : ℚ) < TT (m * h + 2) Finset.univ d (fun i => ((m * h + 2 : ℕ) : ℚ) / d i - 2) := by
  set z : ι → ℚ := fun i => ((m * h + 2 : ℕ) : ℚ) / d i - 2 with hz
  have hih : d (σ.symm i2) = h := by
    have := hdual (σ.symm i2)
    rw [Equiv.apply_symm_apply, hi2] at this
    omega
  have hhuniq : ∀ i, d i = h → i = σ.symm i2 := by
    intro i hi
    have := hdual i
    have h2 : d (σ i) = 2 := by omega
    rw [← huniq _ h2, Equiv.symm_apply_apply]
  obtain ⟨js, hjs2, hjsh, hjsle, hjspar⟩ :=
    exists_js d h (m * h + 2) σ hdual hi2 hih huniq hhuniq hcard hstrat
  have hdjs3 : 3 ≤ d js := by
    have h1 := hd2 js
    by_contra hc
    exact hjs2 (huniq js (by omega))
  have hh4 : 4 ≤ h := by omega
  have hi2ih : i2 ≠ σ.symm i2 := by
    intro he
    have := hih
    rw [← he, hi2] at this
    omega
  have m1 : js ∈ (Finset.univ.erase i2).erase (σ.symm i2) :=
    Finset.mem_erase.mpr ⟨hjsh, Finset.mem_erase.mpr ⟨hjs2, Finset.mem_univ _⟩⟩
  have m2 : σ.symm i2 ∈ Finset.univ.erase i2 :=
    Finset.mem_erase.mpr ⟨hi2ih.symm, Finset.mem_univ _⟩
  set s := ((Finset.univ.erase i2).erase (σ.symm i2)).erase js with hs
  have huniv : insert i2 (insert (σ.symm i2) (insert js s)) = Finset.univ := by
    rw [hs, Finset.insert_erase m1, Finset.insert_erase m2, Finset.insert_erase (Finset.mem_univ _)]
  have hjs_s : js ∉ s := Finset.notMem_erase js _
  have hih_s : σ.symm i2 ∉ insert js s := by
    rw [Finset.mem_insert, not_or]
    exact ⟨fun he => hjsh he.symm,
      fun hm' => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase hm')⟩
  have hi2_s : i2 ∉ insert (σ.symm i2) (insert js s) := by
    rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
    exact ⟨hi2ih, fun he => hjs2 he.symm,
      fun hm' => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm'))⟩
  have hD0 : m * h + 2 ≠ 0 := by omega
  rw [← huniv, TT_three hD0 s d z hi2_s hih_s hjs_s hi2, hih]
  refine sum_gt_of_bracket s z _ _ ?_ ?_ (by positivity)
  · intro i _
    have hdi := hdual i
    have hdsi := hd2 (σ i)
    have hdi2 := hd2 i
    have h3 : 3 * h ≤ m * h := Nat.mul_le_mul_right h hm
    have hle : 2 * d i ≤ m * h + 2 := by omega
    have hpos : (0 : ℚ) < d i := by exact_mod_cast (by omega : 0 < d i)
    show 0 ≤ ((m * h + 2 : ℕ) : ℚ) / d i - 2
    rw [sub_nonneg, le_div_iff₀ hpos]
    exact_mod_cast hle
  · intro t _
    refine bracket_gt hm hh4 (by unfold gJ; exact Nat.gcd_dvd_left _ _) (by omega) (by omega) ?_ hjspar ?_ ?_
    · have hpos : (0 : ℚ) < d js := by exact_mod_cast (by omega : 0 < d js)
      have hle : (2 : ℚ) * d js ≤ h + 2 := by exact_mod_cast hjsle
      show 2 * ((m : ℚ) - 1) * h ≤ (((m * h + 2 : ℕ) : ℚ) / d js - 2) * ((h : ℚ) + 2)
      have hD0q : (0 : ℚ) ≤ ((m * h + 2 : ℕ) : ℚ) := by positivity
      have key : 2 * ((m * h + 2 : ℕ) : ℚ) ≤ ((m * h + 2 : ℕ) : ℚ) / d js * ((h : ℚ) + 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        linarith [mul_le_mul_of_nonneg_left hle hD0q]
      push_cast at key ⊢
      linarith
    · simp only [hz, hi2, Nat.cast_ofNat]
    · simp only [hz, hih]

end L101MS.SP

end

section

namespace L101MS.SU

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- `gJ N a J = gcd(N, a_j : j ∈ J)`; `gJ N a ∅ = N`. -/
def gJ (N : ℕ) (a : ι → ℕ) (J : Finset ι) : ℕ := Nat.gcd N (J.gcd a)

/-- `P_v = ∏_{i ∈ I, v ∣ a_i} (1 + z_i)`. -/
def PV {R : Type*} [CommRing R] (I : Finset ι) (a : ι → ℕ) (z : ι → R) (v : ℕ) : R :=
  ∏ i ∈ I.filter (fun i => v ∣ a i), (1 + z i)

/-- `T = 2 P_1 - ∑_{v ∣ N} φ(v) P_v`, that is `P_1 - ∑_{1 < v ∣ N} φ(v) P_v`. -/
def TT {R : Type*} [CommRing R] (N : ℕ) (I : Finset ι) (a : ι → ℕ) (z : ι → R) : R :=
  2 * PV I a z 1 - ∑ v ∈ N.divisors, (v.totient : R) * PV I a z v

omit [DecidableEq ι] in
theorem filter_divisors_eq (N : ℕ) (hN : N ≠ 0) (a : ι → ℕ) (J : Finset ι) :
    N.divisors.filter (fun v => ∀ j ∈ J, v ∣ a j) = (gJ N a J).divisors := by
  have hg : Nat.gcd N (J.gcd a) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hN)).ne'
  ext v
  simp only [Finset.mem_filter, Nat.mem_divisors, gJ, Nat.dvd_gcd_iff, Finset.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨⟨h1, h2⟩, hg⟩
  · rintro ⟨⟨h1, h2⟩, _⟩
    exact ⟨⟨h1, hN⟩, h2⟩

omit [DecidableEq ι] in
theorem PV_eq {R : Type*} [CommRing R] (I : Finset ι) (a : ι → ℕ) (z : ι → R) (v : ℕ) :
    PV I a z v = ∑ J ∈ I.powerset, if (∀ j ∈ J, v ∣ a j) then ∏ j ∈ J, z j else 0 := by
  unfold PV
  rw [Finset.prod_filter]
  have h : ∀ i ∈ I, (if v ∣ a i then 1 + z i else 1) = 1 + (if v ∣ a i then z i else 0) := by
    intro i _
    split_ifs <;> simp
  rw [Finset.prod_congr rfl h, Finset.prod_one_add]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  exact Finset.prod_ite_zero

omit [DecidableEq ι] in
/-- Lemma 2, first part: `∑_{v ∣ N} φ(v) P_v = ∑_{J ⊆ I} g_J z^J`, for any `z`. -/
theorem sum_totient_PV {R : Type*} [CommRing R] {N : ℕ} (hN : N ≠ 0) (I : Finset ι) (a : ι → ℕ) (z : ι → R) :
    ∑ v ∈ N.divisors, (v.totient : R) * PV I a z v = ∑ J ∈ I.powerset, (gJ N a J : R) * ∏ j ∈ J, z j := by
  simp_rw [PV_eq, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [← Finset.sum_filter, ← Finset.sum_mul, filter_divisors_eq N hN a J, ← Nat.cast_sum, Nat.sum_totient]

omit [DecidableEq ι] in
/-- Lemma 2: `T = ∑_{J ⊆ I} (2 - g_J) z^J`, for any `z`. -/
theorem TT_eq {R : Type*} [CommRing R] {N : ℕ} (hN : N ≠ 0) (I : Finset ι) (a : ι → ℕ) (z : ι → R) :
    TT N I a z = ∑ J ∈ I.powerset, (2 - (gJ N a J : R)) * ∏ j ∈ J, z j := by
  unfold TT
  rw [sum_totient_PV hN]
  have h1 : PV I a z 1 = ∑ J ∈ I.powerset, ∏ j ∈ J, z j := by
    unfold PV
    rw [Finset.filter_true_of_mem (fun i _ => one_dvd (a i)), Finset.prod_one_add]
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  ring

omit [DecidableEq ι] in
/-- `g_J` divides each weight `a_j`, `j ∈ J`. -/
theorem gJ_dvd (N : ℕ) (a : ι → ℕ) {J : Finset ι} {j : ι} (hj : j ∈ J) : gJ N a J ∣ a j := by
  unfold gJ
  exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hj)

omit [DecidableEq ι] in
theorem gJ_empty (N : ℕ) (a : ι → ℕ) : gJ N a ∅ = N := by
  unfold gJ
  simp

/-- `g_{J ∪ p} = gcd(g_J, 2)` when `a_p = 2`. -/
theorem gJ_insert_two (N : ℕ) (a : ι → ℕ) {p : ι} (hp : a p = 2) (J : Finset ι) :
    gJ N a (insert p J) = Nat.gcd (gJ N a J) 2 := by
  unfold gJ
  rw [Finset.gcd_insert, hp]
  show Nat.gcd N (Nat.gcd 2 (J.gcd a)) = Nat.gcd (Nat.gcd N (J.gcd a)) 2
  rw [Nat.gcd_comm 2 (J.gcd a), Nat.gcd_assoc]

/-- Step 4: one-index form of `T` at a weight `a_p = 2`, for any `z`. -/
theorem TT_weight_two {R : Type*} [CommRing R] {N : ℕ} (hN : N ≠ 0) (I' : Finset ι) (a : ι → ℕ) (z : ι → R)
    {p : ι} (hp : p ∉ I') (ha : a p = 2) :
    TT N (insert p I') a z = ∑ J ∈ I'.powerset,
      ((2 - (gJ N a J : R)) + (2 - ((Nat.gcd (gJ N a J) 2 : ℕ) : R)) * z p) * ∏ j ∈ J, z j := by
  rw [TT_eq hN, Finset.sum_powerset_insert hp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun J hJ => ?_)
  have hJ' : p ∉ J := fun h => hp (Finset.mem_powerset.mp hJ h)
  rw [gJ_insert_two N a ha J, Finset.prod_insert hJ']
  ring

theorem f1_four {m a N : ℕ} (hm : 4 ≤ m) (h : m * a < N) : 4 * a < N := by
  have := Nat.mul_le_mul_right a hm
  omega

/-- Step 6A.1: N odd, a weight `2`, at least two more weights, `4 a_i < N` for each: `T > 3N/2`. -/
theorem thm6A_odd {N : ℕ} (hN : 0 < N) (hodd : N % 2 = 1) (I' : Finset ι) (a : ι → ℕ) (z : ι → ℚ)
    (hz : ∀ i, z i = (N : ℚ) / a i - 2) {p : ι} (hp : p ∉ I') (ha : a p = 2)
    (hpos : ∀ i ∈ I', 0 < a i) (hx : ∀ i ∈ I', 4 * a i < N) (hs : 2 ≤ I'.card) :
    3 * (N : ℚ) < 2 * TT N (insert p I') a z := by
  have hzp : z p = (N : ℚ) / 2 - 2 := by rw [hz, ha]; norm_num
  rw [TT_weight_two hN.ne' I' a z hp ha]
  have hg1 : ∀ J : Finset ι, Nat.gcd (gJ N a J) 2 = 1 := by
    intro J
    have h2 : Nat.gcd (gJ N a J) 2 ∣ 2 := Nat.gcd_dvd_right _ _
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
    · exact h
    · exfalso
      have h3 : 2 ∣ N := by
        have h4 := Nat.gcd_dvd_left (gJ N a J) 2
        rw [h] at h4
        exact h4.trans (Nat.gcd_dvd_left _ _)
      omega
  have hsum : ∑ J ∈ I'.powerset,
      ((2 - (gJ N a J : ℚ)) + (2 - ((Nat.gcd (gJ N a J) 2 : ℕ) : ℚ)) * z p) * ∏ j ∈ J, z j
      = ∑ J ∈ I'.powerset, ((N : ℚ) / 2 - gJ N a J) * ∏ j ∈ J, z j := by
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [hg1 J, hzp]
    push_cast
    ring
  rw [hsum]
  have hN0 : (0 : ℚ) < N := by exact_mod_cast hN
  have hzgt : ∀ i ∈ I', 2 < z i := by
    intro i hi
    have h1 : (0 : ℚ) < a i := by exact_mod_cast hpos i hi
    have h2 : (4 : ℚ) * a i < N := by exact_mod_cast hx i hi
    rw [hz, lt_sub_iff_add_lt, lt_div_iff₀ h1]
    linarith
  have hgle : ∀ J : Finset ι, ∀ j ∈ J, j ∈ I' → (gJ N a J : ℚ) ≤ a j := by
    intro J j hj hjI
    exact_mod_cast Nat.le_of_dvd (hpos j hjI) (gJ_dvd N a hj)
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < I'.card)
  have hj0 : j ∉ (∅ : Finset ι) := by simp
  have hi0 : i ∉ (∅ : Finset ι) := by simp
  have hij2 : i ∉ insert j (∅ : Finset ι) := by simp [hij]
  have hsub : (insert i (insert j (∅ : Finset ι))).powerset ⊆ I'.powerset := by
    apply Finset.powerset_mono.mpr
    intro x hx'
    rcases Finset.mem_insert.mp hx' with h | h
    · rw [h]; exact hi
    · rcases Finset.mem_insert.mp h with h' | h'
      · rw [h']; exact hj
      · exact absurd h' (by simp)
  have hnonneg : ∀ J ∈ I'.powerset, J ∉ (insert i (insert j (∅ : Finset ι))).powerset →
      0 ≤ ((N : ℚ) / 2 - gJ N a J) * ∏ x ∈ J, z x := by
    intro J hJ hJn
    have hJI : J ⊆ I' := Finset.mem_powerset.mp hJ
    have hJne : J.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hJn (Finset.empty_mem_powerset _)
    obtain ⟨j0, hj0'⟩ := hJne
    have h1 := hgle J j0 hj0' (hJI hj0')
    have h2 : (4 : ℚ) * a j0 < N := by exact_mod_cast hx j0 (hJI hj0')
    have h3 : (0 : ℚ) ≤ a j0 := Nat.cast_nonneg _
    apply mul_nonneg
    · linarith
    · exact Finset.prod_nonneg (fun x hx' => le_of_lt (lt_trans two_pos (hzgt x (hJI hx'))))
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hfour : ∑ J ∈ (insert i (insert j (∅ : Finset ι))).powerset, ((N : ℚ) / 2 - gJ N a J) * ∏ x ∈ J, z x
      = ((N : ℚ) / 2 - gJ N a ∅) + ((N : ℚ) / 2 - gJ N a (insert j ∅)) * z j
        + ((N : ℚ) / 2 - gJ N a (insert i ∅)) * z i
        + ((N : ℚ) / 2 - gJ N a (insert i (insert j ∅))) * (z i * z j) := by
    rw [Finset.sum_powerset_insert hij2, Finset.sum_powerset_insert hj0, Finset.sum_powerset_insert hj0,
      Finset.powerset_empty]
    simp only [Finset.sum_singleton, Finset.prod_insert hij2, Finset.prod_insert hj0, Finset.prod_insert hi0,
      Finset.prod_empty]
    ring
  rw [hfour, gJ_empty] at hle
  have hzi := hzgt i hi
  have hzj := hzgt j hj
  have hAi : (4 : ℚ) * a i < N := by exact_mod_cast hx i hi
  have hAj : (4 : ℚ) * a j < N := by exact_mod_cast hx j hj
  have hgi := hgle (insert i ∅) i (Finset.mem_insert_self i _) hi
  have hgj := hgle (insert j ∅) j (Finset.mem_insert_self j _) hj
  have hgij := hgle (insert i (insert j ∅)) i (Finset.mem_insert_self i _) hi
  have t1 : (N : ℚ) / 2 < ((N : ℚ) / 2 - gJ N a (insert j ∅)) * z j := by
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ N / 4 - gJ N a (insert j ∅)) (by linarith : (0 : ℚ) ≤ z j),
      mul_pos hN0 (by linarith : (0 : ℚ) < z j - 2)]
  have t2 : (N : ℚ) / 2 < ((N : ℚ) / 2 - gJ N a (insert i ∅)) * z i := by
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ N / 4 - gJ N a (insert i ∅)) (by linarith : (0 : ℚ) ≤ z i),
      mul_pos hN0 (by linarith : (0 : ℚ) < z i - 2)]
  have hP : (4 : ℚ) < z i * z j := by
    nlinarith [mul_pos (by linarith : (0 : ℚ) < z i - 2) (by linarith : (0 : ℚ) < z j - 2)]
  have t3 : (N : ℚ) < ((N : ℚ) / 2 - gJ N a (insert i (insert j ∅))) * (z i * z j) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ N / 4 - gJ N a (insert i (insert j ∅))) (by linarith : (0 : ℚ) ≤ z i * z j),
      mul_pos hN0 (by linarith : (0 : ℚ) < z i * z j - 4)]
  linarith

/-- Step 6A.4 (m = 4): a divisor `g ≠ a` of an odd number `a` has `3 g <= a`. -/
theorem proper_dvd_odd {g a : ℕ} (hd : g ∣ a) (hne : g ≠ a) (hodd : a % 2 = 1) : 3 * g ≤ a := by
  obtain ⟨c, rfl⟩ := hd
  rcases Nat.lt_or_ge c 3 with hc | hc
  · interval_cases c <;> omega
  · calc 3 * g = g * 3 := by ring
      _ ≤ g * c := Nat.mul_le_mul_left g hc

/-- The coefficient of `z^J` in step 4, with `zp = z_p`. -/
def cW (N : ℕ) (a : ι → ℕ) (zp : ℚ) (J : Finset ι) : ℚ :=
  (2 - (gJ N a J : ℚ)) + (2 - ((Nat.gcd (gJ N a J) 2 : ℕ) : ℚ)) * zp

theorem gJ_single (N : ℕ) (a : ι → ℕ) (o : ι) : gJ N a (insert o ∅) = Nat.gcd N (a o) := by
  unfold gJ
  rw [Finset.gcd_insert, Finset.gcd_empty]
  show Nat.gcd N (Nat.gcd (a o) 0) = Nat.gcd N (a o)
  rw [Nat.gcd_zero_right]

/-- Step 6A.4 (bound on `R`): `A` odd, `N` even, `4 A < N`: `(N/2 - gcd(N, A)) (N/A - 2) > 5N/6`. -/
theorem R_bound {N A : ℕ} (hA : 0 < A) (hAodd : A % 2 = 1) (heven : N % 2 = 0) (h4 : 4 * A < N) :
    5 * (N : ℚ) / 6 < ((N : ℚ) / 2 - (Nat.gcd N A : ℚ)) * ((N : ℚ) / A - 2) := by
  have hA' : (0 : ℚ) < A := by exact_mod_cast hA
  by_cases hG : Nat.gcd N A = A
  · obtain ⟨c, hc⟩ : A ∣ N := hG ▸ Nat.gcd_dvd_left N A
    have hc4 : 4 < c := by
      have h5 : A * 4 < A * c := by rw [← hc]; linarith
      exact Nat.lt_of_mul_lt_mul_left h5
    have hceven : c % 2 = 0 := by
      have h6 : Even (A * c) := by rw [← hc]; exact Nat.even_iff.mpr heven
      rcases Nat.even_mul.mp h6 with h | h
      · exact absurd (Nat.even_iff.mp h) (by omega)
      · exact Nat.even_iff.mp h
    have hc6 : (6 : ℚ) ≤ c := by exact_mod_cast (by omega : 6 ≤ c)
    rw [hG, hc]
    push_cast
    have hcA : (A : ℚ) * c / A = c := by field_simp
    rw [hcA]
    have key : 0 < ((c : ℚ) - 6) * (3 * c + 1) + 18 := by nlinarith
    nlinarith [mul_pos hA' key]
  · have h3 : 3 * Nat.gcd N A ≤ A := proper_dvd_odd (Nat.gcd_dvd_right N A) hG hAodd
    have h3' : (3 : ℚ) * (Nat.gcd N A : ℚ) ≤ A := by exact_mod_cast h3
    have h4' : (4 : ℚ) * A < N := by exact_mod_cast h4
    have hu : (N : ℚ) / A * A = N := div_mul_cancel₀ _ hA'.ne'
    have hu4 : 4 < (N : ℚ) / A := by rw [lt_div_iff₀ hA']; linarith
    generalize (N : ℚ) / A = u at hu hu4 ⊢
    rw [← hu]
    nlinarith [mul_pos hA' (mul_pos (by linarith : (0 : ℚ) < 3 * u - 1) (by linarith : (0 : ℚ) < u - 4)),
      mul_nonneg (by linarith : (0 : ℚ) ≤ A / 3 - (Nat.gcd N A : ℚ)) (by linarith : (0 : ℚ) ≤ u - 2)]

/-- Step 6A for N even (6A.2 to 6A.4 in one argument that uses only `4 a_i < N`, so every `m >= 4`): a weight `2`, an odd
weight `a_o`, at least two weights besides the `2`: `T > N`. -/
theorem thm6A_even {N : ℕ} (hN : 0 < N) (heven : N % 2 = 0) (I' : Finset ι) (a : ι → ℕ) (z : ι → ℚ)
    (hz : ∀ i, z i = (N : ℚ) / a i - 2) {p : ι} (hp : p ∉ I') (ha : a p = 2)
    {o : ι} (ho : o ∈ I') (hoodd : a o % 2 = 1)
    (hpos : ∀ i ∈ I', 0 < a i) (hx : ∀ i ∈ I', 4 * a i < N) (hs : 2 ≤ I'.card) :
    (N : ℚ) < TT N (insert p I') a z := by
  rw [TT_weight_two hN.ne' I' a z hp ha]
  show (N : ℚ) < ∑ J ∈ I'.powerset, cW N a (z p) J * ∏ j ∈ J, z j
  have hzp : z p = (N : ℚ) / 2 - 2 := by rw [hz, ha]; norm_num
  have hN0 : (0 : ℚ) < N := by exact_mod_cast hN
  have hxo : (4 : ℚ) * a o < N := by exact_mod_cast hx o ho
  have hao : (1 : ℚ) ≤ a o := by exact_mod_cast hpos o ho
  have hzp0 : 0 ≤ z p := by rw [hzp]; linarith
  have hzgt : ∀ i ∈ I', 2 < z i := by
    intro i hi
    have h1 : (0 : ℚ) < a i := by exact_mod_cast hpos i hi
    have h2 : (4 : ℚ) * a i < N := by exact_mod_cast hx i hi
    rw [hz, lt_sub_iff_add_lt, lt_div_iff₀ h1]
    linarith
  have hgle : ∀ J : Finset ι, ∀ j ∈ J, j ∈ I' → (gJ N a J : ℚ) ≤ a j := by
    intro J j hj hjI
    exact_mod_cast Nat.le_of_dvd (hpos j hjI) (gJ_dvd N a hj)
  have hclb : ∀ J, 2 - (gJ N a J : ℚ) ≤ cW N a (z p) J := by
    intro J
    unfold cW
    have h1 : ((Nat.gcd (gJ N a J) 2 : ℕ) : ℚ) ≤ 2 := by
      exact_mod_cast Nat.le_of_dvd two_pos (Nat.gcd_dvd_right _ _)
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ 2 - ((Nat.gcd (gJ N a J) 2 : ℕ) : ℚ)) hzp0]
  have hcodd : ∀ J : Finset ι, ∀ j ∈ J, a j % 2 = 1 → cW N a (z p) J = (N : ℚ) / 2 - gJ N a J := by
    intro J j hj hjodd
    have h1 : Nat.gcd (gJ N a J) 2 = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right (gJ N a J) 2) with h | h
      · exact h
      · exfalso
        have h4 := Nat.gcd_dvd_left (gJ N a J) 2
        rw [h] at h4
        have h5 := h4.trans (gJ_dvd N a hj)
        omega
    unfold cW
    rw [h1, hzp]
    push_cast
    ring
  have hc0 : cW N a (z p) ∅ = 2 - N := by
    unfold cW
    rw [gJ_empty, Nat.gcd_eq_right (by omega : 2 ∣ N)]
    push_cast
    ring
  have hoI : o ∉ I'.erase o := Finset.notMem_erase o I'
  rw [← Finset.insert_erase ho, Finset.sum_powerset_insert hoI, ← Finset.sum_add_distrib]
  have hphi : ∀ J ∈ (I'.erase o).powerset,
      cW N a (z p) J * ∏ j ∈ J, z j + cW N a (z p) (insert o J) * ∏ j ∈ insert o J, z j
        = (cW N a (z p) J + cW N a (z p) (insert o J) * z o) * ∏ j ∈ J, z j := by
    intro J hJ
    have hoJ : o ∉ J := fun h => hoI (Finset.mem_powerset.mp hJ h)
    rw [Finset.prod_insert hoJ]
    ring
  rw [Finset.sum_congr rfl hphi]
  have hzo := hzgt o ho
  have hbr : ∀ J ∈ (I'.erase o).powerset, J.Nonempty →
      0 ≤ cW N a (z p) J + cW N a (z p) (insert o J) * z o := by
    intro J hJ hne
    obtain ⟨j0, hj0⟩ := hne
    have hj0I : j0 ∈ I' := Finset.mem_of_mem_erase (Finset.mem_powerset.mp hJ hj0)
    have h1 := hgle J j0 hj0 hj0I
    have h2 : (4 : ℚ) * a j0 < N := by exact_mod_cast hx j0 hj0I
    have h3 := hclb J
    have h4 := hcodd (insert o J) o (Finset.mem_insert_self o J) hoodd
    have h5 := hgle (insert o J) o (Finset.mem_insert_self o J) ho
    rw [h4]
    nlinarith [mul_pos (by linarith : (0 : ℚ) < N / 2 - gJ N a (insert o J) - N / 4) (by linarith : (0 : ℚ) < z o),
      mul_pos hN0 (by linarith : (0 : ℚ) < z o - 2)]
  have hcard : 0 < (I'.erase o).card := by rw [Finset.card_erase_of_mem ho]; omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hcard
  have hqI : q ∈ I' := Finset.mem_of_mem_erase hq
  have hqo : q ≠ o := Finset.ne_of_mem_erase hq
  have hq0 : q ∉ (∅ : Finset ι) := by simp
  have ho0 : o ∉ (∅ : Finset ι) := by simp
  have hsub : (insert q (∅ : Finset ι)).powerset ⊆ (I'.erase o).powerset := by
    apply Finset.powerset_mono.mpr
    intro x hx'
    rcases Finset.mem_insert.mp hx' with h | h
    · rw [h]; exact hq
    · exact absurd h (by simp)
  have hnonneg : ∀ J ∈ (I'.erase o).powerset, J ∉ (insert q (∅ : Finset ι)).powerset →
      0 ≤ (cW N a (z p) J + cW N a (z p) (insert o J) * z o) * ∏ j ∈ J, z j := by
    intro J hJ hJn
    have hne : J.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hJn (Finset.empty_mem_powerset _)
    apply mul_nonneg (hbr J hJ hne)
    exact Finset.prod_nonneg (fun x hx' => le_of_lt (lt_trans two_pos
      (hzgt x (Finset.mem_of_mem_erase (Finset.mem_powerset.mp hJ hx')))))
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have htwo : ∑ J ∈ (insert q (∅ : Finset ι)).powerset,
      (cW N a (z p) J + cW N a (z p) (insert o J) * z o) * ∏ j ∈ J, z j
      = (cW N a (z p) ∅ + cW N a (z p) (insert o ∅) * z o)
        + (cW N a (z p) (insert q ∅) + cW N a (z p) (insert o (insert q ∅)) * z o) * z q := by
    rw [Finset.sum_powerset_insert hq0, Finset.powerset_empty]
    simp only [Finset.sum_singleton, Finset.prod_insert hq0, Finset.prod_empty]
    ring
  rw [htwo, hc0] at hle
  have hco := hcodd (insert o ∅) o (Finset.mem_insert_self o ∅) hoodd
  rw [gJ_single] at hco
  have hgo : (Nat.gcd N (a o) : ℚ) ≤ a o := by
    exact_mod_cast Nat.le_of_dvd (hpos o ho) (Nat.gcd_dvd_right N (a o))
  have hqoset : o ∈ insert o (insert q (∅ : Finset ι)) := Finset.mem_insert_self o _
  have hcqo := hcodd (insert o (insert q ∅)) o hqoset hoodd
  have hgqo := hgle (insert o (insert q ∅)) o hqoset ho
  have hgq := hgle (insert q ∅) q (Finset.mem_insert_self q ∅) hqI
  have hxq : (4 : ℚ) * a q < N := by exact_mod_cast hx q hqI
  have hzq := hzgt q hqI
  rcases Nat.mod_two_eq_zero_or_one (a q) with hqe | hqodd
  ·
    have hR := R_bound (hpos o ho) hoodd heven (hx o ho)
    rw [← hz o] at hR
    have hdvd : gJ N a (insert o (insert q ∅)) ∣ Nat.gcd N (a o) := by
      rw [← gJ_single]
      unfold gJ
      exact Nat.gcd_dvd_gcd_of_dvd_right N
        (Finset.gcd_mono (Finset.insert_subset_insert o (Finset.empty_subset _)))
    have hgqo' : (gJ N a (insert o (insert q ∅)) : ℚ) ≤ Nat.gcd N (a o) := by
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hN) hdvd
    have hcq := hclb (insert q ∅)
    have hB : 2 - (N : ℚ) / 4 + ((N : ℚ) / 2 - Nat.gcd N (a o)) * z o
        < cW N a (z p) (insert q ∅) + ((N : ℚ) / 2 - gJ N a (insert o (insert q ∅))) * z o := by
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : (N : ℚ) / 2 - Nat.gcd N (a o)
        ≤ (N : ℚ) / 2 - gJ N a (insert o (insert q ∅))) (by linarith : (0 : ℚ) ≤ z o)]
    have hBpos : 0 < cW N a (z p) (insert q ∅) + ((N : ℚ) / 2 - gJ N a (insert o (insert q ∅))) * z o := by
      linarith
    have hBz := mul_lt_mul_of_pos_left hzq hBpos
    rw [hco] at hle
    rw [hcqo] at hle
    linarith
  ·
    have hcq := hcodd (insert q ∅) q (Finset.mem_insert_self q ∅) hqodd
    rw [hcq, hcqo, hco] at hle
    have t1 : (N : ℚ) / 2 < ((N : ℚ) / 2 - Nat.gcd N (a o)) * z o := by
      nlinarith [mul_pos (by linarith : (0 : ℚ) < N / 4 - Nat.gcd N (a o)) (by linarith : (0 : ℚ) < z o),
        mul_pos hN0 (by linarith : (0 : ℚ) < z o - 2)]
    have t2 : (N : ℚ) / 2 < ((N : ℚ) / 2 - gJ N a (insert q ∅)) * z q := by
      nlinarith [mul_pos (by linarith : (0 : ℚ) < N / 4 - gJ N a (insert q ∅)) (by linarith : (0 : ℚ) < z q),
        mul_pos hN0 (by linarith : (0 : ℚ) < z q - 2)]
    have hP : (4 : ℚ) < z o * z q := by
      nlinarith [mul_pos (by linarith : (0 : ℚ) < z o - 2) (by linarith : (0 : ℚ) < z q - 2)]
    have t3 : (N : ℚ) < ((N : ℚ) / 2 - gJ N a (insert o (insert q ∅))) * (z o * z q) := by
      nlinarith [mul_pos (by linarith : (0 : ℚ) < N / 4 - gJ N a (insert o (insert q ∅))) (by linarith : (0 : ℚ) < z o * z q),
        mul_pos hN0 (by linarith : (0 : ℚ) < z o * z q - 4)]
    nlinarith

theorem thm6A {N m : ℕ} (hN : 0 < N) (hm : 4 ≤ m) (I' : Finset ι) (a : ι → ℕ) (z : ι → ℚ)
    (hz : ∀ i, z i = (N : ℚ) / a i - 2) {p : ι} (hp : p ∉ I') (ha : a p = 2)
    (hpos : ∀ i ∈ I', 0 < a i) (hF1 : ∀ i ∈ I', m * a i < N) (hs : 2 ≤ I'.card)
    (hgI : gJ N a (insert p I') = 1) :
    (N : ℚ) < TT N (insert p I') a z := by
  have hx : ∀ i ∈ I', 4 * a i < N := fun i hi => f1_four hm (hF1 i hi)
  have hN0 : (0 : ℚ) < N := by exact_mod_cast hN
  rcases Nat.mod_two_eq_zero_or_one N with hNe | hNo
  · by_cases hodd : ∃ o ∈ I', a o % 2 = 1
    · obtain ⟨o, ho, hoo⟩ := hodd
      exact thm6A_even hN hNe I' a z hz hp ha ho hoo hpos hx hs
    · exfalso
      push Not at hodd
      have h2 : 2 ∣ gJ N a (insert p I') := by
        unfold gJ
        refine Nat.dvd_gcd (by omega) (Finset.dvd_gcd (fun b hb => ?_))
        rcases Finset.mem_insert.mp hb with h | h
        · simp [h, ha]
        · have h3 := hodd b h
          omega
      rw [hgI] at h2
      omega
  · have h := thm6A_odd hN hNo I' a z hz hp ha hpos hx hs
    linarith

/-- Step 7: if `k N = m h + 2` and `a ∣ N`, then `gcd(a, h)` divides `2`. -/
theorem step7 {k N m h a : ℕ} (hD : k * N = m * h + 2) (ha : a ∣ N) : Nat.gcd a h ∣ 2 := by
  have h1 : Nat.gcd a h ∣ m * h + 2 := by
    rw [← hD]
    exact ((Nat.gcd_dvd_left a h).trans ha).trans (Dvd.intro_left k rfl)
  exact (Nat.dvd_add_right ((Nat.gcd_dvd_right a h).trans (Dvd.intro_left m rfl))).mp h1

/-- Step 7, (A2) from (MS-b): a weight `a` with `gcd(a, h) >= 3` does not divide `N`. -/
theorem step7_A2 {k N m h a : ℕ} (hD : k * N = m * h + 2) (h3 : 3 ≤ Nat.gcd a h) : ¬ a ∣ N := by
  intro ha
  have := Nat.le_of_dvd two_pos (step7 hD ha)
  omega

end L101MS.SU

end

section

namespace L101MS

/-- The arithmetic content of the two laws at `d = h` and `d = h - c`, for the multiplicity `μ e` of the exponent `e`. -/
structure MuSys (h : ℕ) (μ : ℕ → ℕ) : Prop where
  h3 : 3 ≤ h
  z : μ 0 = 0
  one : μ 1 = 1
  dual : ∀ e, e ≤ h → μ (h - e) = μ e
  H : ∀ e e', 1 ≤ e → e < h → 1 ≤ e' → e' < h → e.gcd h = e'.gcd h → μ e = μ e'
  I : ∀ c, 1 ≤ c → 2 * c < h → μ (c + 1) ≤ 1 + μ (c - 1)
  T : ∀ c, 1 ≤ c → 2 * c < h → μ (c + 1) = 1 + μ (c - 1) →
    ∃ ν : ℕ → ℕ, (∀ r, ν (r + c.gcd h) = ν r) ∧ (∀ r, r.Coprime (c.gcd h) → ν r = ν 1) ∧
      (∀ r, r < c → ν r = μ r + μ (c - r)) ∧ (∀ r, c ≤ r → r < h - c → ν r = μ r)

/-- The kinds of Theorem C, in the exponents `e = d - 1`. -/
inductive KindC (h : ℕ) (μ : ℕ → ℕ) : Prop
  | t1 (H : ∀ e, 1 ≤ e → e < h → μ e = 1) : KindC h μ
  | t2 (h2 : 2 ∣ h) (ev : ∀ e, 2 ∣ e → e < h → μ e = 0) (od : ∀ e, ¬ 2 ∣ e → e < h → 2 * e ≠ h → 1 ≤ μ e) : KindC h μ
  | t3 (h4 : 4 ∣ h) (H : ∀ e, e < h → μ e = if 2 ∣ e ∧ 2 * e ≠ h then 0 else 1) : KindC h μ
  | t4a (h12 : h = 12) (H : ∀ e, e < 12 → μ e = if e ∈ ({1, 5, 7, 11} : Finset ℕ) then 1 else 0) : KindC h μ
  | t4b (h12 : h = 12) (H : ∀ e, e < 12 → μ e = if e ∈ ({1, 4, 5, 7, 8, 11} : Finset ℕ) then 1 else 0) : KindC h μ
  | t4c (h12 : h = 12) (H : ∀ e, e < 12 → μ e = if e ∈ ({1, 3, 4, 5, 6, 7, 8, 9, 11} : Finset ℕ) then 1 else 0) : KindC h μ
  | t5a (h18 : h = 18) (H : ∀ e, e < 18 → μ e = if e ∈ ({1, 5, 7, 9, 11, 13, 17} : Finset ℕ) then 1 else 0) : KindC h μ
  | t5b (h30 : h = 30) (H : ∀ e, e < 30 → μ e = if e ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) then 1 else 0) : KindC h μ

theorem per_mod {ν : ℕ → ℕ} {g : ℕ} (hp : ∀ r, ν (r + g) = ν r) {r s : ℕ} (h : r % g = s % g) : ν r = ν s := by
  have P : Function.Periodic ν g := hp
  rw [← P.map_mod_nat r, ← P.map_mod_nat s, h]

theorem per_mul {ν : ℕ → ℕ} {g c : ℕ} (hp : ∀ r, ν (r + g) = ν r) (hgc : g ∣ c) (r : ℕ) : ν (r + c) = ν r := by
  apply per_mod hp
  obtain ⟨k, rfl⟩ := hgc
  simp

theorem gcd_lin {x n : ℕ} (q r : ℕ) (h : n = q * x + r) : x.gcd n = x.gcd r := by
  subst h; simp

theorem gcd_two {x : ℕ} (hx : ¬ 2 ∣ x) : x.gcd 2 = 1 :=
  Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hx)

theorem gcd_four {x : ℕ} (hx : ¬ 2 ∣ x) : x.gcd 4 = 1 := by
  have : x.gcd (2 ^ 2) = 1 := Nat.Coprime.pow_right 2 (gcd_two hx)
  simpa using this

theorem gcd_four' {x : ℕ} (hx : x % 4 = 2) : x.gcd 4 = 2 := by
  obtain ⟨y, rfl⟩ : 2 ∣ x := by omega
  have hy : ¬ 2 ∣ y := by omega
  rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.gcd_mul_left, gcd_two hy]

theorem gcd_eight' {x : ℕ} (hx : x % 4 = 2) : x.gcd 8 = 2 := by
  obtain ⟨y, rfl⟩ : 2 ∣ x := by omega
  have hy : ¬ 2 ∣ y := by omega
  rw [show (8 : ℕ) = 2 * 4 from rfl, Nat.gcd_mul_left, gcd_four hy]

variable {h : ℕ} {μ : ℕ → ℕ}

/-- 2.3: below the least tight number `μ (e) ≤ μ (e - 2)`. -/
theorem MuSys.step (S : MuSys h μ) {c : ℕ} (hc : 2 * c ≤ h) (hb : ∀ b, 1 ≤ b → b < c → μ (b + 1) ≠ 1 + μ (b - 1))
    (e : ℕ) (h2 : 2 ≤ e) (he : e ≤ c) : μ e ≤ μ (e - 2) := by
  have h1 := S.I (e - 1) (by omega) (by omega)
  have h3 := hb (e - 1) (by omega) (by omega)
  rw [show e - 1 + 1 = e by omega, show e - 1 - 1 = e - 2 by omega] at h1 h3
  omega

theorem MuSys.evz (S : MuSys h μ) {c : ℕ} (hc : 2 * c ≤ h) (hb : ∀ b, 1 ≤ b → b < c → μ (b + 1) ≠ 1 + μ (b - 1)) :
    ∀ e, e ≤ c → 2 ∣ e → μ e = 0 := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro he h2
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0]; exact S.z
    · have h1 := S.step hc hb e (by omega) he
      have h3 := ih (e - 2) (by omega) (by omega) (by omega)
      omega

theorem MuSys.mono (S : MuSys h μ) {c : ℕ} (hc : 2 * c ≤ h) (hb : ∀ b, 1 ≤ b → b < c → μ (b + 1) ≠ 1 + μ (b - 1))
    (e : ℕ) : ∀ j, e + 2 * j ≤ c → μ (e + 2 * j) ≤ μ e := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := S.step hc hb (e + 2 * (j + 1)) (by omega) hj
    rw [show e + 2 * (j + 1) - 2 = e + 2 * j by omega] at h1
    exact h1.trans (ih (by omega))

theorem MuSys.mono' (S : MuSys h μ) {c : ℕ} (hc : 2 * c ≤ h) (hb : ∀ b, 1 ≤ b → b < c → μ (b + 1) ≠ 1 + μ (b - 1))
    {e e' : ℕ} (he : ¬ 2 ∣ e) (he' : ¬ 2 ∣ e') (h1 : e ≤ e') (h2 : e' ≤ c) : μ e' ≤ μ e := by
  obtain ⟨j, rfl⟩ : ∃ j, e' = e + 2 * j := ⟨(e' - e) / 2, by omega⟩
  exact S.mono hc hb e j h2

theorem MuSys.le_one (S : MuSys h μ) {c : ℕ} (hc : 2 * c ≤ h) (hb : ∀ b, 1 ≤ b → b < c → μ (b + 1) ≠ 1 + μ (b - 1))
    {e : ℕ} (he : ¬ 2 ∣ e) (h2 : e ≤ c) : μ e ≤ 1 := by
  have := S.mono' hc hb (e := 1) (e' := e) (by omega) he (by omega) h2
  rwa [S.one] at this

/-- 2.4 -/
theorem MuSys.even_h (S : MuSys h μ) (h2 : μ 2 = 0) : 2 ∣ h := by
  by_contra hh
  have h3 := S.h3
  have := S.H 2 1 (by omega) (by omega) (by omega) (by omega) (by
    rw [Nat.gcd_one_left]; exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hh)
  rw [h2, S.one] at this
  omega

/-- 2.5: no tight number. -/
theorem MuSys.none_case (S : MuSys h μ) (hb : ∀ b, 1 ≤ b → 2 * b < h → μ (b + 1) ≠ 1 + μ (b - 1)) : KindC h μ := by
  have h3 := S.h3
  have m2 : μ 2 = 0 := by
    have h1 := S.I 1 le_rfl (by omega)
    have h4 := hb 1 le_rfl (by omega)
    rw [show (1 + 1 : ℕ) = 2 from rfl, show (1 - 1 : ℕ) = 0 from rfl, S.z] at h1 h4
    omega
  obtain ⟨t, rfl⟩ := S.even_h m2
  have hb' : ∀ b, 1 ≤ b → b < t → μ (b + 1) ≠ 1 + μ (b - 1) := fun b h1 h2 => hb b h1 (by omega)
  have hc : 2 * t ≤ 2 * t := le_rfl
  have ev : ∀ e, 2 ∣ e → e < 2 * t → μ e = 0 := by
    intro e he hlt
    by_cases h1 : e ≤ t
    · exact S.evz hc hb' e h1 he
    · rw [← S.dual e hlt.le]
      exact S.evz hc hb' _ (by omega) (by omega)
  have key : ∃ e, ¬ 2 ∣ e ∧ e < t ∧ t ≤ e + 2 ∧ μ e = 1 := by
    by_cases ht : 2 ∣ t
    · refine ⟨t - 1, by omega, by omega, by omega, ?_⟩
      refine (S.H (t - 1) 1 (by omega) (by omega) (by omega) (by omega) ?_).trans S.one
      rw [Nat.gcd_one_left, gcd_lin 2 2 (by omega), gcd_two (by omega)]
    · refine ⟨t - 2, by omega, by omega, by omega, ?_⟩
      refine (S.H (t - 2) 1 (by omega) (by omega) (by omega) (by omega) ?_).trans S.one
      rw [Nat.gcd_one_left, gcd_lin 2 4 (by omega), gcd_four (by omega)]
  obtain ⟨e0, ho, hlt, hge, hv⟩ := key
  have od1 : ∀ e, ¬ 2 ∣ e → e < t → 1 ≤ μ e := by
    intro e he h1
    have h4 := S.mono' hc hb' he ho (by omega) hlt.le
    omega
  refine KindC.t2 (by omega) ev ?_
  intro e he h1 h2
  by_cases h4 : e < t
  · exact od1 e he h4
  · rw [← S.dual e h1.le]
    exact od1 _ (by omega) (by omega)

/-- 2.6: `c = 1`. -/
theorem MuSys.one_case (S : MuSys h μ) (h1 : μ 2 = 1) : KindC h μ := by
  have h3 := S.h3
  obtain ⟨ν, _, h5, _, h7⟩ := S.T 1 le_rfl (by omega) (by simp [S.z, h1])
  have hν : ∀ r, ν r = ν 1 := fun r => h5 r (by simp)
  have h8 : ν 1 = 1 := by rw [h7 1 le_rfl (by omega), S.one]
  refine KindC.t1 (fun e he hlt => ?_)
  by_cases h9 : e < h - 1
  · rw [← h7 e he h9, hν, h8]
  · obtain rfl : e = h - 1 := by omega
    rw [S.dual 1 (by omega), S.one]

/-- 2.7: `c` odd. -/
theorem MuSys.odd_case (S : MuSys h μ) {c : ℕ} (hc3 : 3 ≤ c) (hodd : ¬ 2 ∣ c) (hch : 2 * c < h)
    (hb : ∀ b, 1 ≤ b → b < c → μ (b + 1) ≠ 1 + μ (b - 1)) (htight : μ (c + 1) = 1 + μ (c - 1)) : KindC h μ := by
  have hc : 2 * c ≤ h := hch.le
  have m2 : μ 2 = 0 := S.evz hc hb 2 (by omega) (by omega)
  obtain ⟨t, rfl⟩ := S.even_h m2
  obtain ⟨ν, hper, hcop, hV, hV'⟩ := S.T c (by omega) hch htight
  set g := c.gcd (2 * t) with hg
  have hgc : g ∣ c := Nat.gcd_dvd_left _ _
  have hgh : g ∣ 2 * t := Nat.gcd_dvd_right _ _
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgle : g ≤ c := Nat.le_of_dvd (by omega) hgc
  have hg2 : ¬ 2 ∣ g := fun h2 => hodd (h2.trans hgc)
  have hperc : ∀ r, ν (r + c) = ν r := per_mul hper hgc
  have mc1 : μ (c - 1) = 0 := S.evz hc hb _ (by omega) (by omega)
  have n1 : ν 1 = 1 := by rw [hV 1 (by omega), S.one, mc1]
  have n2 : ν 2 = 1 := by rw [hcop 2 (Nat.coprime_comm.mp (gcd_two hg2)), n1]
  have mc2 : μ (c - 2) = 1 := by
    have := hV 2 (by omega)
    omega
  have od : ∀ e, ¬ 2 ∣ e → e ≤ c - 2 → μ e = 1 := by
    intro e he h1
    have h4 := S.mono' hc hb he (e' := c - 2) (by omega) h1 (by omega)
    have h5 := S.le_one hc hb he (by omega)
    omega
  have nr : ∀ r, 1 ≤ r → r < c → ν r = 1 := by
    intro r h1 h2
    rw [hV r h2]
    by_cases hr : 2 ∣ r
    · rw [S.evz hc hb r (by omega) hr, od (c - r) (by omega) (by omega)]
    · rw [S.evz hc hb (c - r) (by omega) (by omega), od r hr (by omega)]
  have nr' : ∀ r, ¬ c ∣ r → ν r = 1 := by
    intro r hr
    have h1 : r % c < c := Nat.mod_lt _ (by omega)
    have h2 : r % c ≠ 0 := fun h0 => hr (Nat.dvd_of_mod_eq_zero h0)
    rw [per_mod hperc (r := r) (s := r % c) (by rw [Nat.mod_mod])]
    exact nr _ (by omega) h1
  have A : ∀ e, 2 ∣ e → e.gcd (2 * t) = 2 → c < e → e ≤ t → False := by
    intro e he hge h1 h2
    have h3 : μ e = 0 := by
      rw [← m2]
      exact S.H e 2 (by omega) (by omega) (by omega) (by omega) (by rw [hge]; simp)
    have h4 : ν e = 0 := by rw [hV' e h1.le (by omega), h3]
    have h5 : c ∣ e := by
      by_contra h6
      rw [nr' e h6] at h4
      omega
    have h6 : ν 0 = 0 :=
      (per_mod hperc (r := 0) (s := e) (by rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd h5])).trans h4
    have h7 : g = c := by
      by_contra h8
      have h9 := nr g hgpos (by omega)
      have h10 := hper 0
      rw [Nat.zero_add] at h10
      omega
    have h8 : c ∣ e.gcd (2 * t) := Nat.dvd_gcd h5 (h7 ▸ hgh)
    rw [hge] at h8
    have := Nat.le_of_dvd (by omega) h8
    omega
  have ht2 : 2 ∣ t := by
    by_contra ht
    refine A (t - 1) (by omega) ?_ (by omega) (by omega)
    rw [gcd_lin 2 2 (by omega)]
    exact Nat.gcd_eq_right (by omega)
  have hcase : c = t - 1 ∨ (t % 4 = 2 ∧ c = t - 3) := by
    by_cases h4 : t % 4 = 0
    · left
      by_contra hne
      refine A (t - 2) (by omega) ?_ (by omega) (by omega)
      rw [gcd_lin 2 4 (by omega)]
      exact gcd_four' (by omega)
    · by_cases h5 : c = t - 1 ∨ c = t - 3
      · rcases h5 with h5 | h5
        · exact Or.inl h5
        · exact Or.inr ⟨by omega, h5⟩
      · exfalso
        refine A (t - 4) (by omega) ?_ (by omega) (by omega)
        rw [gcd_lin 2 8 (by omega)]
        exact gcd_eight' (by omega)
  rcases hcase with hc1 | ⟨ht4, hc3'⟩
  ·
    have hg1 : g = 1 := by
      rw [hg, gcd_lin (x := c) 2 2 (by omega), gcd_two hodd]
    have nall : ∀ r, ν r = 1 := fun r => by rw [hcop r (by rw [hg1]; exact Nat.coprime_one_right r), n1]
    have low : ∀ e, e ≤ t → μ e = if 2 ∣ e ∧ 2 * e ≠ 2 * t then 0 else 1 := by
      intro e he
      by_cases h1 : e = t
      · rw [ite_eq_right (by omega), ← hV' e (by omega) (by omega), nall]
      · by_cases h2 : 2 ∣ e
        · rw [ite_eq_left ⟨h2, by omega⟩]
          exact S.evz hc hb e (by omega) h2
        · rw [ite_eq_right (by omega)]
          by_cases h3 : e ≤ c - 2
          · exact od e h2 h3
          · obtain rfl : e = c := by omega
            rw [← hV' e le_rfl (by omega), nall]
    refine KindC.t3 (by omega) (fun e he => ?_)
    by_cases h1 : e ≤ t
    · exact low e h1
    · rw [← S.dual e he.le, low _ (by omega)]
      by_cases h2 : 2 ∣ e
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  ·
    have h1 : μ (c + 1) = 1 := by rw [htight, mc1]
    have h4 : μ 4 = 1 := by
      rw [← h1]
      apply S.H 4 (c + 1) (by omega) (by omega) (by omega) (by omega)
      rw [gcd_lin (x := c + 1) 2 4 (by omega), Nat.gcd_eq_right (show 4 ∣ c + 1 by omega)]
      exact Nat.gcd_eq_left (by omega)
    have hc4 : ¬ 4 ≤ c := fun h5 => by
      rw [S.evz hc hb 4 h5 (by omega)] at h4
      omega
    obtain rfl : c = 3 := by omega
    obtain rfl : t = 6 := by omega
    have e1 := S.one
    have e0 := S.z
    have e5 : μ 5 = 1 := by rw [← S.one]; exact S.H 5 1 (by omega) (by omega) (by omega) (by omega) (by decide)
    have e6 : μ 6 = μ 3 := by
      rw [← hV' 6 (by omega) (by omega), ← hV' 3 (by omega) (by omega)]
      exact hperc 3
    have e3 : μ 3 ≤ 1 := S.le_one hc hb (by omega) (by omega)
    have e7 : μ 7 = μ 5 := S.dual 5 (by omega)
    have e8 : μ 8 = μ 4 := S.dual 4 (by omega)
    have e9 : μ 9 = μ 3 := S.dual 3 (by omega)
    have e10 : μ 10 = μ 2 := S.dual 2 (by omega)
    have e11 : μ 11 = μ 1 := S.dual 1 (by omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp e3 with e3' | e3'
    · refine KindC.t4b rfl (fun e he => ?_)
      interval_cases e <;> simp <;> omega
    · refine KindC.t4c rfl (fun e he => ?_)
      interval_cases e <;> simp <;> omega

/-- 2.8: `c` even. -/
theorem MuSys.even_case (S : MuSys h μ) {c : ℕ} (hc2 : 2 ≤ c) (heven : 2 ∣ c) (hch : 2 * c < h)
    (hb : ∀ b, 1 ≤ b → b < c → μ (b + 1) ≠ 1 + μ (b - 1)) (htight : μ (c + 1) = 1 + μ (c - 1)) : KindC h μ := by
  have hc : 2 * c ≤ h := hch.le
  have m2 : μ 2 = 0 := S.evz hc hb 2 (by omega) (by omega)
  have hh2 : 2 ∣ h := S.even_h m2
  obtain ⟨ν, hper, hcop, hV, hV'⟩ := S.T c (by omega) hch htight
  set g := c.gcd h with hg
  have hgc : g ∣ c := Nat.gcd_dvd_left _ _
  have hgh : g ∣ h := Nat.gcd_dvd_right _ _
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgle : g ≤ c := Nat.le_of_dvd (by omega) hgc
  have hg2 : 2 ∣ g := Nat.dvd_gcd heven hh2
  have hperc : ∀ r, ν (r + c) = ν r := per_mul hper hgc
  have hmod : ∀ r, ν r = ν (r % c) := fun r => per_mod hperc (by rw [Nat.mod_mod])
  have nev : ∀ r, 2 ∣ r → ν r = 0 := by
    intro r hr
    have h1 : r % c < c := Nat.mod_lt _ (by omega)
    have h2 : 2 ∣ r % c := (Nat.dvd_mod_iff heven).mpr hr
    rw [hmod, hV _ h1, S.evz hc hb _ h1.le h2, S.evz hc hb (c - r % c) (by omega) (by omega)]
  have ev : ∀ e, 2 ∣ e → e < h → μ e = 0 := by
    intro e he hlt
    by_cases h1 : e ≤ c
    · exact S.evz hc hb e h1 he
    · by_cases h2 : e < h - c
      · rw [← hV' e (by omega) h2, nev e he]
      · rw [← S.dual e hlt.le]
        exact S.evz hc hb _ (by omega) (by omega)
  have mle : μ (c - 1) ≤ 1 := S.le_one hc hb (by omega) (by omega)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp mle with mc | mc
  ·
    obtain ⟨b, rfl⟩ := heven
    have hb2 : 2 ≤ b := by
      by_contra h1
      obtain rfl : b = 1 := by omega
      rw [show 2 * 1 - 1 = 1 from rfl, S.one] at mc
      omega
    have n1 : ν 1 = 1 := by rw [hV 1 (by omega), S.one, mc]
    have key : ∃ r, ¬ 2 ∣ r ∧ r < b ∧ b ≤ r + 2 ∧ (2 ∣ b → r = b - 1) ∧ μ r = 1 ∧ μ (2 * b - r) = 0 := by
      have aux : ∀ r, ¬ 2 ∣ r → r < b → r.gcd (2 * b) = 1 → μ r = 1 ∧ μ (2 * b - r) = 0 := by
        intro r h1 h2 h3
        have h4 : ν r = 1 := by rw [hcop r (Nat.Coprime.coprime_dvd_right hgc h3), n1]
        rw [hV r (by omega)] at h4
        have h5 := S.mono' hc hb h1 (e' := 2 * b - r) (by omega) (by omega) (by omega)
        omega
      by_cases hb0 : 2 ∣ b
      · refine ⟨b - 1, by omega, by omega, by omega, fun _ => rfl, aux _ (by omega) (by omega) ?_⟩
        rw [gcd_lin 2 2 (by omega), gcd_two (by omega)]
      · refine ⟨b - 2, by omega, by omega, by omega, fun h => absurd h hb0, aux _ (by omega) (by omega) ?_⟩
        rw [gcd_lin 2 4 (by omega), gcd_four (by omega)]
    obtain ⟨r0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := key
    have G1 : ∀ e, ¬ 2 ∣ e → e < b → μ e = 1 := by
      intro e he h1
      have h4 := S.mono' hc hb he hr1 (by omega) (by omega)
      have h5 := S.le_one hc hb he (by omega)
      omega
    have G2 : ∀ e, ¬ 2 ∣ e → b < e → e < 2 * b → μ e = 0 := by
      intro e he h1 h2
      have h4 := S.mono' hc hb (e := 2 * b - r0) (e' := e) (by omega) he (by omega) (by omega)
      omega
    have C1 : ∀ r, ¬ 2 ∣ r → r < 2 * b → r ≠ b → ν r = 1 := by
      intro r h1 h2 h3
      rw [hV r h2]
      by_cases h4 : r < b
      · rw [G1 r h1 h4, G2 (2 * b - r) (by omega) (by omega) (by omega)]
      · rw [G2 r h1 (by omega) h2, G1 (2 * b - r) (by omega) (by omega)]
    have C2 : ν b = 2 * μ b := by
      rw [hV b (by omega), show 2 * b - b = b by omega]
      ring
    have Dv : ∀ e, ¬ 2 ∣ e → b < e → e < 2 * b → e ∣ h := by
      intro e h1 h2 h3
      have q1 : e.gcd h ∣ e := Nat.gcd_dvd_left _ _
      have q2 : 0 < e.gcd h := Nat.gcd_pos_of_pos_left _ (by omega)
      have q3 : e.gcd h ≤ e := Nat.le_of_dvd (by omega) q1
      have q4 : ¬ 2 ∣ e.gcd h := fun h4 => h1 (h4.trans q1)
      have q5 : μ (e.gcd h) = 0 := by
        rw [← G2 e h1 h2 h3]
        apply S.H _ _ (by omega) (by omega) (by omega) (by omega)
        exact Nat.gcd_eq_left (Nat.gcd_dvd_right _ _)
      have q6 : b ≤ e.gcd h := by
        by_contra h5
        rw [G1 _ q4 (by omega)] at q5
        omega
      obtain ⟨j, hj⟩ := q1
      have q7 : j < 2 := by
        by_contra h5
        have : e.gcd h * 2 ≤ e.gcd h * j := Nat.mul_le_mul_left _ (by omega)
        omega
      have q8 : e = e.gcd h := by
        interval_cases j <;> omega
      rw [q8]
      exact Nat.gcd_dvd_right _ _
    have Ev : ∀ e, ¬ 2 ∣ e → b < e → e < 2 * b → h = 4 * e ∨ h = 6 * e := by
      intro e h1 h2 h3
      obtain ⟨M, hM⟩ := Dv e h1 h2 h3
      have hM2 : 2 ∣ M := by
        have : 2 ∣ e * M := hM ▸ hh2
        exact ((Nat.Prime.dvd_mul Nat.prime_two).mp this).resolve_left h1
      obtain ⟨s, rfl⟩ := hM2
      by_cases hs : s < 4
      · interval_cases s <;> omega
      · exfalso
        have hp : h = 2 * (s * e) := by rw [hM]; ring
        have hp4 : 4 * e ≤ s * e := Nat.mul_le_mul_right e (by omega)
        have hu : ∃ u, ¬ 2 ∣ u ∧ 3 ≤ u ∧ u.gcd (2 * s) = 1 ∧ (u * e + e = s * e ∨ u * e + 2 * e = s * e) := by
          by_cases h5 : 2 ∣ s
          · refine ⟨s - 1, by omega, by omega, ?_, Or.inl ?_⟩
            · rw [gcd_lin 2 2 (by omega), gcd_two (by omega)]
            · have h6 : (s - 1) * e + e = (s - 1 + 1) * e := by ring
              rw [h6, Nat.sub_add_cancel (by omega)]
          · refine ⟨s - 2, by omega, by omega, ?_, Or.inr ?_⟩
            · rw [gcd_lin 2 4 (by omega), gcd_four (by omega)]
            · have h6 : (s - 2) * e + 2 * e = (s - 2 + 2) * e := by ring
              rw [h6, Nat.sub_add_cancel (by omega)]
        obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hu
        have hue3 : 3 * e ≤ u * e := Nat.mul_le_mul_right e hu2
        have hueodd : ¬ 2 ∣ u * e := fun h5 => ((Nat.Prime.dvd_mul Nat.prime_two).mp h5).elim hu1 h1
        have hgcd : (u * e).gcd h = e := by
          rw [hp, ← Nat.mul_assoc, Nat.gcd_mul_right, hu3, Nat.one_mul]
        have m0 : μ (u * e) = 0 := by
          rw [← G2 e h1 h2 h3]
          apply S.H _ _ (by omega) (by omega) (by omega) (by omega)
          rw [hgcd]
          exact (Nat.gcd_eq_left (Dv e h1 h2 h3)).symm
        have n0 : ν (u * e) = 0 := by rw [hV' _ (by omega) (by omega), m0]
        rw [hmod] at n0
        have r1 : (u * e) % (2 * b) < 2 * b := Nat.mod_lt _ (by omega)
        have r2 : ¬ 2 ∣ (u * e) % (2 * b) := fun h5 => hueodd ((Nat.dvd_mod_iff (Dvd.intro _ rfl)).mp h5)
        have r3 : (u * e) % (2 * b) = b := by
          by_contra h5
          rw [C1 _ r2 r1 h5] at n0
          omega
        rw [r3] at n0 r2
        have hgeq : g = 2 * b := by
          by_contra h5
          obtain ⟨j, hj⟩ := hgc
          have hj2 : 2 ≤ j := by
            by_contra h6
            interval_cases j <;> omega
          have h7 : g * 2 ≤ g * j := Nat.mul_le_mul_left _ hj2
          have h8 : g ≠ b := fun h9 => r2 (h9 ▸ hg2)
          have h9 := C1 (b + g) (by omega) (by omega) (by omega)
          rw [hper] at h9
          omega
        have hbp : b ∣ s * e := by
          have h5 : 2 * b ∣ 2 * (s * e) := by rw [← hp, ← hgeq]; exact hgh
          exact Nat.dvd_of_mul_dvd_mul_left (by omega) h5
        have hbu : b ∣ u * e := by
          have h5 := Nat.div_add_mod (u * e) (2 * b)
          rw [r3] at h5
          rw [← h5]
          exact Dvd.dvd.add (Dvd.intro (2 * (u * e / (2 * b))) (by ring)) dvd_rfl
        have hbe : b ∣ e := by
          rcases hu4 with h5 | h5
          · exact (Nat.dvd_add_right hbu).mp (h5 ▸ hbp)
          · have h6 : b ∣ 2 * e := (Nat.dvd_add_right hbu).mp (h5 ▸ hbp)
            exact Nat.Coprime.dvd_of_dvd_mul_left (gcd_two r2) h6
        obtain ⟨j, hj⟩ := hbe
        have hj2 : j < 2 := by
          by_contra h6
          have : b * 2 ≤ b * j := Nat.mul_le_mul_left _ (by omega)
          omega
        interval_cases j <;> omega
    have hb3 : b = 2 ∨ b = 3 := by
      by_cases hb0 : 2 ∣ b
      · left
        by_contra h1
        have h2 := Ev (b + 1) (by omega) (by omega) (by omega)
        have h3 := Ev (b + 3) (by omega) (by omega) (by omega)
        omega
      · right
        by_contra h1
        have h2 := Ev (b + 2) (by omega) (by omega) (by omega)
        have h3 := Ev (b + 4) (by omega) (by omega) (by omega)
        omega
    have e0 := S.z
    have e1 := S.one
    rcases hb3 with rfl | rfl
    ·
      have e3 : μ 3 = 0 := G2 3 (by omega) (by omega) (by omega)
      have nod : ∀ r, ¬ 2 ∣ r → ν r = 1 := by
        intro r hr
        rw [hmod]
        exact C1 _ (fun h5 => hr ((Nat.dvd_mod_iff (Dvd.intro _ rfl)).mp h5)) (Nat.mod_lt _ (by omega)) (by omega)
      rcases Ev 3 (by omega) (by omega) (by omega) with h1 | h1
      · obtain rfl : h = 12 := by omega
        have e5 : μ 5 = 1 := by rw [← hV' 5 (by omega) (by omega), nod 5 (by omega)]
        have e7 : μ 7 = 1 := by rw [← hV' 7 (by omega) (by omega), nod 7 (by omega)]
        have e9 : μ 9 = μ 3 := S.dual 3 (by omega)
        have e11 : μ 11 = μ 1 := S.dual 1 (by omega)
        have e4 := ev 4 (by omega) (by omega)
        have e6 := ev 6 (by omega) (by omega)
        have e8 := ev 8 (by omega) (by omega)
        have e10 := ev 10 (by omega) (by omega)
        refine KindC.t4a rfl (fun e he => ?_)
        interval_cases e <;> simp <;> omega
      · obtain rfl : h = 18 := by omega
        have e5 : μ 5 = 1 := by rw [← hV' 5 (by omega) (by omega), nod 5 (by omega)]
        have e7 : μ 7 = 1 := by rw [← hV' 7 (by omega) (by omega), nod 7 (by omega)]
        have e9 : μ 9 = 1 := by rw [← hV' 9 (by omega) (by omega), nod 9 (by omega)]
        have e11 : μ 11 = 1 := by rw [← hV' 11 (by omega) (by omega), nod 11 (by omega)]
        have e13 : μ 13 = 1 := by rw [← hV' 13 (by omega) (by omega), nod 13 (by omega)]
        have e15 : μ 15 = μ 3 := S.dual 3 (by omega)
        have e17 : μ 17 = μ 1 := S.dual 1 (by omega)
        have e4 := ev 4 (by omega) (by omega)
        have e6 := ev 6 (by omega) (by omega)
        have e8 := ev 8 (by omega) (by omega)
        have e10 := ev 10 (by omega) (by omega)
        have e12 := ev 12 (by omega) (by omega)
        have e14 := ev 14 (by omega) (by omega)
        have e16 := ev 16 (by omega) (by omega)
        refine KindC.t5a rfl (fun e he => ?_)
        interval_cases e <;> simp <;> omega
    ·
      have e5 : μ 5 = 0 := G2 5 (by omega) (by omega) (by omega)
      have nod : ∀ r, ¬ 2 ∣ r → r % 6 ≠ 3 → ν r = 1 := by
        intro r hr h6
        rw [hmod]
        exact C1 _ (fun h5 => hr ((Nat.dvd_mod_iff (Dvd.intro _ rfl)).mp h5)) (Nat.mod_lt _ (by omega)) h6
      rcases Ev 5 (by omega) (by omega) (by omega) with h1 | h1
      · exfalso
        obtain rfl : h = 20 := by omega
        have h2 : g = 2 := by rw [hg]; decide
        have h3 := hcop 3 (by rw [h2]; decide)
        omega
      · obtain rfl : h = 30 := by omega
        have n9 : ν 9 = ν 3 := hperc 3
        have m9 : μ 9 = μ 3 := S.H 9 3 (by omega) (by omega) (by omega) (by omega) (by decide)
        have e9' := hV' 9 (by omega) (by omega)
        have e3 : μ 3 = 0 := by omega
        have e9 : μ 9 = 0 := by omega
        have n15 : ν 15 = ν 9 := hperc 9
        have n21 : ν 21 = ν 15 := hperc 15
        have e15 : μ 15 = 0 := by rw [← hV' 15 (by omega) (by omega)]; omega
        have e21 : μ 21 = 0 := by rw [← hV' 21 (by omega) (by omega)]; omega
        have e7 : μ 7 = 1 := by rw [← hV' 7 (by omega) (by omega), nod 7 (by omega) (by omega)]
        have e11 : μ 11 = 1 := by rw [← hV' 11 (by omega) (by omega), nod 11 (by omega) (by omega)]
        have e13 : μ 13 = 1 := by rw [← hV' 13 (by omega) (by omega), nod 13 (by omega) (by omega)]
        have e17 : μ 17 = 1 := by rw [← hV' 17 (by omega) (by omega), nod 17 (by omega) (by omega)]
        have e19 : μ 19 = 1 := by rw [← hV' 19 (by omega) (by omega), nod 19 (by omega) (by omega)]
        have e23 : μ 23 = 1 := by rw [← hV' 23 (by omega) (by omega), nod 23 (by omega) (by omega)]
        have e25 : μ 25 = μ 5 := S.dual 5 (by omega)
        have e27 : μ 27 = μ 3 := S.dual 3 (by omega)
        have e29 : μ 29 = μ 1 := S.dual 1 (by omega)
        refine KindC.t5b rfl (fun e he => ?_)
        by_cases h2e : 2 ∣ e
        · rw [ev e h2e he]
          interval_cases e <;> simp <;> omega
        · interval_cases e <;> simp <;> omega
  ·
    refine KindC.t2 hh2 ev (fun e he hlt _ => ?_)
    have low : ∀ e, ¬ 2 ∣ e → e < c → μ e = 1 := by
      intro e he h1
      have h4 := S.mono' hc hb he (e' := c - 1) (by omega) (by omega) (by omega)
      have h5 := S.le_one hc hb he (by omega)
      omega
    by_cases h1 : e < c
    · rw [low e he h1]
    · by_cases h2 : e < h - c
      · have h3 : e % c < c := Nat.mod_lt _ (by omega)
        have h4 : ¬ 2 ∣ e % c := fun h5 => he ((Nat.dvd_mod_iff heven).mp h5)
        rw [← hV' e (by omega) h2, hmod, hV _ h3, low _ h4 h3]
        omega
      · rw [← S.dual e hlt.le, low _ (by omega) (by omega)]

/-- **Theorem C.** The laws at `d = h` and at `d = h - c`, `1 ≤ c < h/2`, with the duality and `μ 1 = 1`, force the exponents. -/
theorem thmC (S : MuSys h μ) : KindC h μ := by
  have h3 := S.h3
  by_cases hex : ∃ c, 1 ≤ c ∧ 2 * c < h ∧ μ (c + 1) = 1 + μ (c - 1)
  · obtain ⟨h1, h2, ht⟩ := Nat.find_spec hex
    have hmin : ∀ b, 1 ≤ b → b < Nat.find hex → μ (b + 1) ≠ 1 + μ (b - 1) := by
      intro b hb1 hb2 h4
      exact Nat.find_min hex hb2 ⟨hb1, by omega, h4⟩
    generalize Nat.find hex = c at h1 h2 ht hmin
    by_cases hc1 : c = 1
    · subst hc1
      exact S.one_case (by simpa [S.z] using ht)
    · by_cases hc2 : 2 ∣ c
      · exact S.even_case (by omega) hc2 h2 hmin ht
      · exact S.odd_case (by omega) hc2 h2 hmin ht
  · push_neg at hex
    exact S.none_case (fun b hb1 hb2 => hex b hb1 hb2)

end L101MS

end

section

namespace L101MS

open Finset

variable {ι : Type*} [Fintype ι]

/-- The multiplicity of the exponent `e`. -/
def mu (d : ι → ℕ) (e : ℕ) : ℕ := (univ.filter (fun i => d i = e + 1)).card

/-- Degrees: each at least 2, the degree 2 exactly once, and the duality `d ↦ h + 2 - d`. -/
structure DegSys (h : ℕ) (d : ι → ℕ) : Prop where
  two_le : ∀ i, 2 ≤ d i
  one_two : ∃ i, d i = 2 ∧ ∀ j, d j = 2 → j = i
  dual : ∃ σ : Equiv.Perm ι, ∀ i, d i + d (σ i) = h + 2

theorem exists_unit {n : ℕ} (hn : 0 < n) (a b : ℕ) (h : a.gcd n = b.gcd n) : ∃ u : (ZMod n)ˣ, (u : ZMod n) * a = b := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a1, n1, hc1, ha, hn1⟩ := Nat.exists_coprime a n
  obtain ⟨b1, n2, hc2, hb, hn2⟩ := Nat.exists_coprime b n
  have hg : 0 < a.gcd n := Nat.gcd_pos_of_pos_right _ hn
  rw [← h] at hb hn2
  generalize a.gcd n = g at ha hn1 hb hn2 hg
  obtain rfl : n1 = n2 := Nat.eq_of_mul_eq_mul_right hg (hn1.symm.trans hn2)
  have hdiv : n1 ∣ n := ⟨g, hn1⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hdiv (ZMod.unitOfCoprime b1 hc2 * (ZMod.unitOfCoprime a1 hc1)⁻¹)
  refine ⟨u, ?_⟩
  have h1 : (((u : ZMod n).val : ℕ) : ZMod n1) * a1 = b1 := by
    rw [ZMod.natCast_val, ← ZMod.unitsMap_val hdiv u, hu, Units.val_mul, mul_assoc]
    have h2 : ((ZMod.unitOfCoprime a1 hc1)⁻¹ : (ZMod n1)ˣ).val * (a1 : ZMod n1) = 1 := by
      rw [← ZMod.coe_unitOfCoprime a1 hc1]
      exact Units.inv_mul _
    rw [h2, mul_one, ZMod.coe_unitOfCoprime]
  have h3 : (u : ZMod n).val * a1 ≡ b1 [MOD n1] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact h1
  have h4 : (u : ZMod n).val * a ≡ b [MOD n] := by
    have h5 := h3.mul_right' g
    rw [← hn1, mul_assoc, ← ha, ← hb] at h5
    exact h5
  have h6 := (ZMod.natCast_eq_natCast_iff _ _ n).mpr h4
  rw [Nat.cast_mul, ZMod.natCast_zmod_val] at h6
  exact h6

variable {h : ℕ} {d : ι → ℕ}

omit [Fintype ι] in
theorem DegSys.le_h (D : DegSys h d) (i : ι) : d i ≤ h := by
  obtain ⟨σ, hσ⟩ := D.dual
  have := hσ i
  have := D.two_le (σ i)
  omega

theorem DegSys.three_le (D : DegSys h d) (hc : 2 ≤ Fintype.card ι) : 3 ≤ h := by
  obtain ⟨i0, h0, hu⟩ := D.one_two
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i0
  have h1 := D.two_le j
  have h2 : d j ≠ 2 := fun h3 => hj (hu j h3)
  have := D.le_h j
  omega

theorem DegSys.mu_zero (D : DegSys h d) : mu d 0 = 0 := by
  rw [mu, card_eq_zero, filter_eq_empty_iff]
  intro i _
  have := D.two_le i
  omega

theorem DegSys.mu_one (D : DegSys h d) : mu d 1 = 1 := by
  obtain ⟨i0, h0, hu⟩ := D.one_two
  rw [mu, card_eq_one]
  refine ⟨i0, ?_⟩
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h1 => hu i h1, fun h1 => h1 ▸ h0⟩

theorem DegSys.mu_ge (D : DegSys h d) {e : ℕ} (he : h ≤ e) : mu d e = 0 := by
  rw [mu, card_eq_zero, filter_eq_empty_iff]
  intro i _
  have := D.le_h i
  omega

theorem DegSys.mu_dual (D : DegSys h d) {e : ℕ} (he : e ≤ h) : mu d (h - e) = mu d e := by
  obtain ⟨σ, hσ⟩ := D.dual
  refine card_equiv σ (fun i => ?_)
  have := hσ i
  simp only [mem_filter, mem_univ, true_and]
  omega

theorem DegSys.aN_eq (D : DegSys h d) {q : ℕ} (hq : h < 2 * q) : aN d q = mu d (q - 1) := by
  rw [aN, mu]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  have h1 := D.le_h i
  have h2 := D.two_le i
  constructor
  · rintro ⟨t, ht⟩
    have h3 : t < 2 := by
      by_contra h4
      have : q * 2 ≤ q * t := Nat.mul_le_mul_left _ (by omega)
      omega
    interval_cases t <;> omega
  · intro h3
    exact ⟨1, by omega⟩

theorem DegSys.bN_eq (D : DegSys h d) {q : ℕ} (hq : h < 2 * q) : bN d q = mu d 1 + mu d (q + 1) := by
  classical
  have hq0 : 0 < q := by omega
  rw [bN, mu, mu, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    have h1 := D.le_h i
    have h2 := D.two_le i
    constructor
    · rintro ⟨t, ht⟩
      have h3 : t < 2 := by
        by_contra h4
        have : q * 2 ≤ q * t := Nat.mul_le_mul_left _ (by omega)
        omega
      interval_cases t <;> omega
    · rintro (h3 | h3)
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
  · rw [disjoint_filter]
    intro i _ h1
    omega

theorem DegSys.cN_eq (D : DegSys h d) {q r : ℕ} (hq : h < 2 * q) (hr : r < q) : cN d q (r : ZMod q) = mu d r + mu d (r + q) := by
  classical
  have hq0 : 0 < q := by omega
  rw [cN, mu, mu, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
    have h1 := D.le_h i
    have h2 := D.two_le i
    constructor
    · intro h3
      have h4 := Nat.div_add_mod (d i - 1) q
      have h5 : (d i - 1) / q < 2 := by
        rw [Nat.div_lt_iff_lt_mul hq0]
        omega
      generalize (d i - 1) / q = t at h4 h5
      interval_cases t <;> omega
    · rintro (h3 | h3)
      · rw [show d i - 1 = r by omega, Nat.mod_eq_of_lt hr]
      · rw [show d i - 1 = r + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · rw [disjoint_filter]
    intro i _ h1
    omega

theorem DegSys.cN_dual (D : DegSys h d) (q : ℕ) (x : ZMod q) : cN d q ((h : ZMod q) - x) = cN d q x := by
  obtain ⟨σ, hσ⟩ := D.dual
  refine card_equiv σ (fun i => ?_)
  simp only [mem_filter, mem_univ, true_and]
  have h1 := hσ i
  have h2 := D.two_le i
  have h3 := D.two_le (σ i)
  have h4 : ((d (σ i) - 1 : ℕ) : ZMod q) = (h : ZMod q) - ((d i - 1 : ℕ) : ZMod q) := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add]
    congr 1
    omega
  rw [h4]
  constructor
  · intro h5
    rw [h5]
    ring
  · intro h5
    linear_combination -h5

/-- The laws at `q = h` and `q = h - c` give the arithmetic system of Theorem C. -/
theorem DegSys.muSys (D : DegSys h d) (hc : 2 ≤ Fintype.card ι) (L1 : LawLS d) (L3 : LawQ d) : MuSys h (mu d) := by
  have h3 := D.three_le hc
  have hdual : ∀ e, e ≤ h → mu d (h - e) = mu d e := fun e he => D.mu_dual he
  refine ⟨h3, D.mu_zero, D.mu_one, hdual, ?_, ?_, ?_⟩
  ·
    intro e e' h1 h2 h1' h2' hg
    have hA : aN d h = 1 := by rw [D.aN_eq (by omega), hdual 1 (by omega), D.mu_one]
    have hB : bN d h = 1 := by rw [D.bN_eq (by omega), D.mu_one, D.mu_ge (by omega)]
    obtain ⟨u, hu⟩ := exists_unit (by omega) e e' hg
    have h4 := L3 h (by omega) (by rw [hA, hB]) u (e : ZMod h)
    rw [hu, D.cN_eq (by omega) h2, D.cN_eq (by omega) h2', D.mu_ge (e := e + h) (by omega), D.mu_ge (e := e' + h) (by omega)] at h4
    omega
  ·
    intro c hc1 hc2
    have h4 := L1 (h - c) (by omega)
    rw [D.aN_eq (by omega), D.bN_eq (by omega), D.mu_one, show h - c - 1 = h - (c + 1) by omega, hdual _ (by omega),
      show h - c + 1 = h - (c - 1) by omega, hdual _ (by omega)] at h4
    exact h4
  ·
    intro c hc1 hc2 ht
    have hq : h < 2 * (h - c) := by omega
    have hAB : aN d (h - c) = bN d (h - c) := by
      rw [D.aN_eq (by omega), D.bN_eq (by omega), D.mu_one, show h - c - 1 = h - (c + 1) by omega, hdual _ (by omega),
        show h - c + 1 = h - (c - 1) by omega, hdual _ (by omega), ht]
    have L := L3 (h - c) (by omega) hAB
    have : NeZero (h - c) := ⟨by omega⟩
    have hqc : ((h : ℕ) : ZMod (h - c)) = (c : ZMod (h - c)) := by
      have h5 : ((h - c : ℕ) : ZMod (h - c)) = 0 := ZMod.natCast_self _
      rw [Nat.cast_sub (by omega), sub_eq_zero] at h5
      exact h5
    have hP : Function.Periodic (cN d (h - c)) ((c : ℕ) : ZMod (h - c)) := by
      intro x
      have h5 := D.cN_dual (h - c) (-x)
      have h6 := L (-1) x
      rw [hqc, sub_neg_eq_add, add_comm] at h5
      rw [h5]
      simpa using h6
    have hgq : c.gcd h = c.gcd (h - c) := by
      conv_lhs => rw [show h = (h - c) + c by omega]
      simp
    have hPg : Function.Periodic (cN d (h - c)) ((c.gcd h : ℕ) : ZMod (h - c)) := by
      have h5 := Nat.gcd_eq_gcd_ab c (h - c)
      have h6 : ((c.gcd h : ℕ) : ZMod (h - c)) = (c.gcdA (h - c)) • ((c : ℕ) : ZMod (h - c)) := by
        have h7 := congrArg (Int.cast : ℤ → ZMod (h - c)) h5
        push_cast at h7
        rw [hgq, h7, zsmul_eq_mul]
        have h8 : ((h - c : ℕ) : ZMod (h - c)) = 0 := ZMod.natCast_self _
        rw [h8]
        ring
      rw [h6]
      exact hP.zsmul _
    refine ⟨fun r => cN d (h - c) (r : ZMod (h - c)), ?_, ?_, ?_, ?_⟩
    · intro r
      have := hPg (r : ZMod (h - c))
      push_cast
      exact this
    · intro r hr
      have hper : ∀ r : ℕ, cN d (h - c) ((r + c.gcd h : ℕ) : ZMod (h - c)) = cN d (h - c) (r : ZMod (h - c)) := by
        intro r
        have := hPg (r : ZMod (h - c))
        push_cast
        exact this
      have hgd : c.gcd h ∣ h - c := by rw [hgq]; exact Nat.gcd_dvd_right _ _
      obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hgd (ZMod.unitOfCoprime r hr)
      have h5 : (((u : ZMod (h - c)).val : ℕ) : ZMod (c.gcd h)) = (r : ZMod (c.gcd h)) := by
        rw [ZMod.natCast_val, ← ZMod.unitsMap_val hgd u, hu, ZMod.coe_unitOfCoprime]
      have h6 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h5
      have h7 := per_mod (ν := fun r : ℕ => cN d (h - c) (r : ZMod (h - c))) hper h6
      have h8 := L u 1
      simp only at h7 ⊢
      rw [← h7, ZMod.natCast_zmod_val, Nat.cast_one, ← h8, mul_one]
    · intro r hr
      simp only
      rw [D.cN_eq hq (by omega), show r + (h - c) = h - (c - r) by omega, hdual _ (by omega)]
    · intro r hr1 hr2
      simp only
      rw [D.cN_eq hq hr2, D.mu_ge (e := r + (h - c)) (by omega), Nat.add_zero]

/-- Theorem C for the degrees. -/
theorem DegSys.kind (D : DegSys h d) (hc : 2 ≤ Fintype.card ι) (L1 : LawLS d) (L3 : LawQ d) : KindC h (mu d) :=
  thmC (D.muSys hc L1 L3)

end L101MS

end

section

namespace L101MS

open Finset

variable {ι : Type*} [Fintype ι] {h : ℕ} {d : ι → ℕ}

/-- (L3), real form, as a pairing: each exponent has a negative partner mod `q`. -/
theorem LawR.partner (L3 : LawR d) {q : ℕ} (hq : 2 ≤ q) (hAB : aN d q = bN d q) (i : ι) :
    ∃ j, q ∣ (d i - 1) + (d j - 1) := by
  have h1 := L3 q hq hAB ((d i - 1 : ℕ) : ZMod q)
  have h2 : 0 < cN d q ((d i - 1 : ℕ) : ZMod q) := by
    rw [cN, card_pos]
    exact ⟨i, by simp⟩
  rw [← h1, cN, card_pos] at h2
  obtain ⟨j, hj⟩ := h2
  simp only [mem_filter, mem_univ, true_and] at hj
  refine ⟨j, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hj, add_neg_cancel]

/-- Lemma R, ordered form: the four degrees are `2 = d i0`, `h = d i1`, `d a ≤ d b`. -/
theorem lemmaR_aux (D : DegSys h d) (L1 : LawLS d) (L3 : LawR d) {i0 i1 a b : ι} (h0 : d i0 = 2) (h1 : d i1 = h)
    (hcov : ∀ i, i = i0 ∨ i = i1 ∨ i = a ∨ i = b) (hab : a ≠ b) (hsum : d a + d b = h + 2) (hle : d a ≤ d b)
    {k : ℕ} (hk : 3 ≤ k) (hka : k ∣ d a) (hkb : k ∣ d b) (hna : d a ≠ k) :
    k = 4 ∧ ((h = 18 ∧ d a = 8 ∧ d b = 12) ∨ (h = 30 ∧ d a = 12 ∧ d b = 20)) := by
  have hx3 : k ≤ d a := Nat.le_of_dvd (by have := D.two_le a; omega) hka
  have hbh := D.le_h b
  have hB : bN d (d b) = 1 := by
    rw [bN, card_eq_one]
    refine ⟨i0, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h2
      rcases hcov i with rfl | rfl | rfl | rfl
      · rfl
      · exfalso
        rw [h1] at h2
        by_cases h4 : d a = 4
        · have h5 := Nat.le_of_dvd (by omega) (h4 ▸ hka)
          have h6 : k = 4 := by
            have h7 : k ∣ 4 := h4 ▸ hka
            interval_cases k <;> omega
          omega
        · rcases Nat.lt_or_ge (d a) 4 with h5 | h5
          · exact nd 0 (by omega) (by omega) h2
          · exact nd 1 (by omega) (by omega) h2
      · exact absurd h2 (nd 0 (by omega) (by omega))
      · exact absurd h2 (nd 0 (by omega) (by omega))
    · rintro rfl
      rw [h0]
      exact dvd_zero _
  have hA1 := L1 (d b) (by omega)
  rw [hB] at hA1
  have hbmem : b ∈ univ.filter (fun i => d b ∣ d i) := by simp
  have hA : aN d (d b) = 1 := le_antisymm hA1 (card_pos.mpr ⟨b, hbmem⟩)
  have hlt : d a < d b := by
    rcases Nat.lt_or_ge (d a) (d b) with h2 | h2
    · exact h2
    · exfalso
      have h3 : a ∈ univ.filter (fun i => d b ∣ d i) := by simp [le_antisymm hle h2]
      exact hab (card_le_one.mp hA1 a h3 b hbmem)
  obtain ⟨j, hj⟩ := L3.partner (q := d b) (by omega) (by rw [hA, hB]) a
  have hy : d b = 2 * d a - 4 := by
    rcases hcov j with rfl | rfl | rfl | rfl
    · exact absurd hj (nd 0 (by omega) (by omega))
    · rw [h1] at hj
      obtain ⟨t, ht⟩ := hj
      have h2 : t < 3 := by
        by_contra h3
        have : d b * 3 ≤ d b * t := Nat.mul_le_mul_left _ (by omega)
        omega
      interval_cases t <;> omega
    · exfalso
      obtain ⟨t, ht⟩ := hj
      have h2 : t < 2 := by
        by_contra h3
        have : d b * 2 ≤ d b * t := Nat.mul_le_mul_left _ (by omega)
        omega
      have h3 : d b = 2 * d j - 2 := by interval_cases t <;> omega
      have h4 : k ∣ 2 := by
        have h5 : k ∣ 2 * d j - d b := Nat.dvd_sub (hka.mul_left 2) hkb
        rwa [show 2 * d j - d b = 2 by omega] at h5
      have := Nat.le_of_dvd (by omega) h4
      omega
    · exact absurd hj (nd 1 (by omega) (by omega))
  have hk4 : k = 4 := by
    have h4 : k ∣ 4 := by
      have h5 : k ∣ 2 * d a - d b := Nat.dvd_sub (hka.mul_left 2) hkb
      rwa [show 2 * d a - d b = 4 by omega] at h5
    have := Nat.le_of_dvd (by omega) h4
    interval_cases k <;> omega
  subst hk4
  refine ⟨rfl, ?_⟩
  by_cases h8 : d a = 8
  · left
    omega
  right
  have h12 : 12 ≤ d a := by omega
  have hA' : aN d (d a) = 1 := by
    rw [aN, card_eq_one]
    refine ⟨a, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h2
      rcases hcov i with rfl | rfl | rfl | rfl
      · exact absurd h2 (nd 0 (by omega) (by omega))
      · rw [h1] at h2
        exact absurd h2 (nd 2 (by omega) (by omega))
      · rfl
      · exact absurd h2 (nd 1 (by omega) (by omega))
    · rintro rfl
      exact dvd_rfl
  have hB' : bN d (d a) = 1 := by
    rw [bN, card_eq_one]
    refine ⟨i0, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h2
      rcases hcov i with rfl | rfl | rfl | rfl
      · rfl
      · rw [h1] at h2
        exact absurd h2 (nd 2 (by omega) (by omega))
      · exact absurd h2 (nd 0 (by omega) (by omega))
      · exact absurd h2 (nd 1 (by omega) (by omega))
    · rintro rfl
      rw [h0]
      exact dvd_zero _
  obtain ⟨j, hj⟩ := L3.partner (q := d a) (by omega) (by rw [hA', hB']) b
  have : d a = 12 := by
    rcases hcov j with rfl | rfl | rfl | rfl
    · exact absurd hj (nd 1 (by omega) (by omega))
    · rw [h1] at hj
      by_contra h9
      exact nd 4 (by omega) (by omega) hj
    · exact absurd hj (nd 2 (by omega) (by omega))
    · exact absurd hj (nd 3 (by omega) (by omega))
  omega

/-- **Lemma R** (rank at most 4). -/
theorem lemmaR (D : DegSys h d) (hc : Fintype.card ι ≤ 4) (L1 : LawLS d) (L3 : LawR d) {m k : ℕ} (hk : 3 ≤ k)
    (hkD : k ∣ m * h + 2) (hnk : ∀ i, d i ≠ k) (hs : 2 ≤ aN d k) :
    aN d k = 2 ∧ k = 4 ∧ ((h = 18 ∧ ∀ i, k ∣ d i → d i = 8 ∨ d i = 12) ∨ (h = 30 ∧ ∀ i, k ∣ d i → d i = 12 ∨ d i = 20)) := by
  classical
  obtain ⟨i0, h0, hu⟩ := D.one_two
  obtain ⟨σ, hσ⟩ := D.dual
  have h1 : d (σ i0) = h := by have := hσ i0; omega
  have k2 : ¬ k ∣ 2 := fun h2 => by have := Nat.le_of_dvd (by omega) h2; omega
  have kh : ¬ k ∣ h := fun h2 => k2 ((Nat.dvd_add_right (h2.mul_left m)).mp hkD)
  have hne : i0 ≠ σ i0 := by
    intro h2
    rw [← h2, h0] at h1
    apply k2
    have h3 : k ≤ h := by
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < aN d k by omega)
      simp only [mem_filter, mem_univ, true_and] at hi
      exact (Nat.le_of_dvd (by have := D.two_le i; omega) hi).trans (D.le_h i)
    omega
  have hsub : univ.filter (fun i => k ∣ d i) ⊆ (univ.erase i0).erase (σ i0) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨fun h2 => kh (by rw [← h1, ← h2]; exact hi), fun h2 => k2 (by rw [← h0, ← h2]; exact hi)⟩
  have hcard : ((univ.erase i0).erase (σ i0)).card ≤ 2 := by
    rw [card_erase_of_mem (by simp [hne.symm]), card_erase_of_mem (mem_univ _), card_univ]
    omega
  have hEq := eq_of_subset_of_card_le hsub (hcard.trans hs)
  have h2 : aN d k = 2 := by
    rw [aN, hEq]
    refine le_antisymm hcard ?_
    rw [← hEq]
    exact hs
  obtain ⟨a, b, hab, hI⟩ := card_eq_two.mp h2
  have ha : k ∣ d a := by
    have : a ∈ univ.filter (fun i => k ∣ d i) := by rw [hI]; simp
    simpa using this
  have hb : k ∣ d b := by
    have : b ∈ univ.filter (fun i => k ∣ d i) := by rw [hI]; simp
    simpa using this
  have hcov : ∀ i, i = i0 ∨ i = σ i0 ∨ i = a ∨ i = b := by
    intro i
    by_cases h3 : i = i0
    · exact Or.inl h3
    · by_cases h4 : i = σ i0
      · exact Or.inr (Or.inl h4)
      · have h5 : i ∈ univ.filter (fun i => k ∣ d i) := by rw [hEq]; simp [h3, h4]
        rw [hI] at h5
        simp only [mem_insert, mem_singleton] at h5
        exact Or.inr (Or.inr h5)
  have hin : ∀ i, k ∣ d i → i = a ∨ i = b := by
    intro i hi
    have h5 : i ∈ univ.filter (fun i => k ∣ d i) := by simpa using hi
    rw [hI] at h5
    simpa using h5
  have hσmem : ∀ i, k ∣ d i → σ i = a ∨ σ i = b := by
    intro i hi
    rcases hcov (σ i) with h3 | h3 | h3
    · exfalso
      have h4 := hσ i
      rw [h3, h0] at h4
      exact kh (by rwa [show h = d i by omega])
    · exfalso
      have h4 := hσ i
      rw [h3, h1] at h4
      exact k2 (by rwa [show 2 = d i by omega])
    · exact h3
  have hsum : d a + d b = h + 2 := by
    rcases hσmem a ha with h3 | h3
    · rcases hσmem b hb with h4 | h4
      · exact absurd (σ.injective (h3.trans h4.symm)) hab
      · have h5 := hσ a
        have h6 := hσ b
        rw [h3] at h5
        rw [h4] at h6
        omega
    · have h5 := hσ a
      rw [h3] at h5
      exact h5
  refine ⟨h2, ?_⟩
  rcases le_total (d a) (d b) with h3 | h3
  · obtain ⟨h4, h5⟩ := lemmaR_aux D L1 L3 h0 h1 hcov hab hsum h3 hk ha hb (hnk a)
    refine ⟨h4, ?_⟩
    rcases h5 with ⟨h6, h7, h8⟩ | ⟨h6, h7, h8⟩
    · exact Or.inl ⟨h6, fun i hi => (hin i hi).elim (fun h9 => h9 ▸ Or.inl h7) (fun h9 => h9 ▸ Or.inr h8)⟩
    · exact Or.inr ⟨h6, fun i hi => (hin i hi).elim (fun h9 => h9 ▸ Or.inl h7) (fun h9 => h9 ▸ Or.inr h8)⟩
  · obtain ⟨h4, h5⟩ := lemmaR_aux D L1 L3 h0 h1 (fun i => by have := hcov i; tauto) hab.symm (by omega) h3 hk hb ha (hnk b)
    refine ⟨h4, ?_⟩
    rcases h5 with ⟨h6, h7, h8⟩ | ⟨h6, h7, h8⟩
    · exact Or.inl ⟨h6, fun i hi => (hin i hi).elim (fun h9 => h9 ▸ Or.inr h8) (fun h9 => h9 ▸ Or.inl h7)⟩
    · exact Or.inr ⟨h6, fun i hi => (hin i hi).elim (fun h9 => h9 ▸ Or.inr h8) (fun h9 => h9 ▸ Or.inl h7)⟩

end L101MS

end

section

namespace L101MS

open Finset

variable {ι : Type*} [Fintype ι] {h : ℕ} {d : ι → ℕ}

/-- `k` is a stratum: `k ∣ D = m h + 2` and `gcd(N, d i / k : k ∣ d i) = 1`, `N = D / k`. -/
def Str (d : ι → ℕ) (h m k : ℕ) : Prop :=
  k ∣ m * h + 2 ∧ Nat.gcd ((m * h + 2) / k) ((univ.filter (fun i => k ∣ d i)).gcd (fun i => d i / k)) = 1

theorem mu_pos {e : ℕ} (H : 0 < mu d e) : ∃ i, d i = e + 1 := by
  obtain ⟨i, hi⟩ := card_pos.mp H
  exact ⟨i, by simpa using hi⟩

theorem mu_pos_of (i : ι) {e : ℕ} (hi : d i = e + 1) : 0 < mu d e :=
  card_pos.mpr ⟨i, by simpa using hi⟩

theorem mu_inj {e : ℕ} (H : mu d e ≤ 1) {i j : ι} (hi : d i = e + 1) (hj : d j = e + 1) : i = j :=
  card_le_one.mp H i (by simpa using hi) j (by simpa using hj)

section ind

variable {S : Finset ℕ}

theorem ind_mem (D : DegSys h d) (H : ∀ e, e < h → mu d e = if e ∈ S then 1 else 0) (i : ι) : d i - 1 ∈ S := by
  have h1 := D.two_le i
  have h2 := D.le_h i
  have h3 := mu_pos_of (d := d) i (e := d i - 1) (by omega)
  have h4 := H (d i - 1) (by omega)
  by_contra h5
  rw [ite_eq_right h5] at h4
  omega

theorem ind_inj (D : DegSys h d) (H : ∀ e, e < h → mu d e = if e ∈ S then 1 else 0) {i j : ι} (hij : d i - 1 = d j - 1) : i = j := by
  have h1 := D.two_le i
  have h2 := D.le_h i
  have h1' := D.two_le j
  refine mu_inj (d := d) (e := d i - 1) ?_ (by omega) (by omega)
  rw [H _ (by omega)]
  split_ifs <;> omega

theorem ind_card (D : DegSys h d) (hS : ∀ e ∈ S, e < h) (H : ∀ e, e < h → mu d e = if e ∈ S then 1 else 0)
    (p : ℕ → Prop) [DecidablePred p] :
    (univ.filter (fun i => p (d i))).card = (S.filter (fun e => p (e + 1))).card := by
  refine card_bij (fun i _ => d i - 1) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    refine ⟨ind_mem D H i, ?_⟩
    rwa [Nat.sub_add_cancel (by have := D.two_le i; omega)]
  · intro i _ j _ hij
    exact ind_inj D H hij
  · intro e he
    simp only [mem_filter] at he
    have h1 := H e (hS e he.1)
    rw [ite_eq_left he.1] at h1
    obtain ⟨i, hi⟩ := mu_pos (d := d) (e := e) (by omega)
    exact ⟨i, by simp [hi, he.2], by omega⟩

end ind

theorem two_dvd_N {m k : ℕ} (h2 : 2 ∣ h) (k2 : ¬ 2 ∣ k) (hkD : k ∣ m * h + 2) : 2 ∣ (m * h + 2) / k := by
  obtain ⟨N, hN⟩ := hkD
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
  rw [hN, Nat.mul_div_cancel_left _ hk0]
  have h3 : 2 ∣ k * N := hN ▸ (Dvd.dvd.add (h2.mul_left m) dvd_rfl)
  exact ((Nat.Prime.dvd_mul Nat.prime_two).mp h3).resolve_left k2

/-- At a stratum with `h` even and `k` odd there is an odd weight. -/
theorem odd_weight {m k : ℕ} (h2 : 2 ∣ h) (k2 : ¬ 2 ∣ k) (hS : Str d h m k) : ∃ i, k ∣ d i ∧ ¬ 2 ∣ d i / k := by
  by_contra hno
  push Not at hno
  have h1 : 2 ∣ 1 := by
    rw [← hS.2]
    exact Nat.dvd_gcd (two_dvd_N h2 k2 hS.1) (Finset.dvd_gcd (fun i hi => hno i (mem_filter.mp hi).2))
  omega

/-- **Theorem M** (rank at least 5): the strata `k ≥ 3`, `k` not a degree, with at least two weights. -/
theorem thmM (D : DegSys h d) (K : KindC h (mu d)) {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) (hnk : ∀ i, d i ≠ k)
    (hs : 2 ≤ aN d k) (hS : Str d h m k) :
    (aN d k = 2 ∧ k = 4 ∧ h = 18 ∧ ∀ i, k ∣ d i → d i = 8 ∨ d i = 12) ∨
    (3 ≤ aN d k ∧ (∃ i, d i = 2 * k) ∧ (4 ≤ m ∨ (k = 4 ∧ h = 30 ∧
      ∀ e, e < 30 → mu d e = if e ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) then 1 else 0))) := by
  obtain ⟨i1, hi1⟩ := card_pos.mp (show 0 < aN d k by omega)
  simp only [mem_filter, mem_univ, true_and] at hi1
  have hkh : k ≤ h := (Nat.le_of_dvd (by have := D.two_le i1; omega) hi1).trans (D.le_h i1)
  have hmu : mu d (k - 1) = 0 := by
    by_contra h0
    obtain ⟨i, hi⟩ := mu_pos (Nat.pos_of_ne_zero h0)
    exact hnk i (by omega)
  have hkD := hS.1
  rcases K with H | ⟨h2, ev, od⟩ | ⟨h4, H⟩ | ⟨rfl, H⟩ | ⟨rfl, H⟩ | ⟨rfl, H⟩ | ⟨rfl, H⟩ | ⟨rfl, H⟩
  · have := H (k - 1) (by omega) (by omega)
    omega
  ·
    exfalso
    by_cases k2 : 2 ∣ k
    · by_cases h5 : 2 * (k - 1) = h
      · obtain ⟨t, ht⟩ := hi1
        have h6 := D.le_h i1
        have h7 := D.two_le i1
        have h8 : t < 2 := by
          by_contra h9
          have : k * 2 ≤ k * t := Nat.mul_le_mul_left _ (by omega)
          omega
        interval_cases t
        · omega
        · exact hnk i1 (by omega)
      · have := od (k - 1) (by omega) (by omega) h5
        omega
    · obtain ⟨i, hi, hodd⟩ := odd_weight h2 k2 hS
      obtain ⟨a, ha⟩ := hi
      rw [ha, Nat.mul_div_cancel_left _ (by omega)] at hodd
      have h5 : ¬ 2 ∣ d i := by
        rw [ha]
        exact fun h6 => ((Nat.Prime.dvd_mul Nat.prime_two).mp h6).elim k2 hodd
      have h6 := D.two_le i
      have h7 := D.le_h i
      have h8 := mu_pos_of (d := d) i (e := d i - 1) (by omega)
      have h9 := ev (d i - 1) (by omega) (by omega)
      omega
  ·
    right
    by_cases k2 : 2 ∣ k
    · exfalso
      have h5 := H (k - 1) (by omega)
      rw [ite_eq_right (by omega)] at h5
      omega
    obtain ⟨i, hi, hodd⟩ := odd_weight (by omega) k2 hS
    have hi' := hi
    obtain ⟨a, ha⟩ := hi
    rw [ha, Nat.mul_div_cancel_left _ (by omega)] at hodd
    have h5 : ¬ 2 ∣ d i := by
      rw [ha]
      exact fun h6 => ((Nat.Prime.dvd_mul Nat.prime_two).mp h6).elim k2 hodd
    have h6 := D.two_le i
    have h7 := D.le_h i
    have h8 := mu_pos_of (d := d) i (e := d i - 1) (by omega)
    have h9 : 2 * (d i - 1) = h := by
      by_contra h10
      rw [H (d i - 1) (by omega), ite_eq_left ⟨by omega, h10⟩] at h8
      omega
    have ha3 : 3 ≤ a := by
      have h10 : a ≠ 1 := by
        rintro rfl
        exact hnk i (by omega)
      have h11 : a ≠ 0 := by
        rintro rfl
        omega
      omega
    have h3k : k * 3 ≤ d i := ha ▸ Nat.mul_le_mul_left _ ha3
    obtain ⟨j2, hj2⟩ := mu_pos (d := d) (e := 2 * k - 1) (by rw [H _ (by omega), ite_eq_right (by omega)]; omega)
    obtain ⟨j4, hj4⟩ := mu_pos (d := d) (e := 4 * k - 1) (by rw [H _ (by omega), ite_eq_right (by omega)]; omega)
    have e2 : d j2 = 2 * k := by omega
    have e4 : d j4 = 4 * k := by omega
    refine ⟨?_, ⟨j2, e2⟩, Or.inl ?_⟩
    · refine two_lt_card.mpr ⟨j2, ?_, j4, ?_, i, ?_, ?_, ?_, ?_⟩
      · simp [e2]
      · simp [e4]
      · simpa using hi'
      · intro h10; rw [h10] at e2; omega
      · intro h10; rw [h10] at e2; omega
      · intro h10; rw [h10] at e4; omega
    · have h10 : k ∣ h + 2 := by
        rw [show h + 2 = 2 * d i by omega]
        exact hi'.mul_left 2
      have h11 : m * (h + 2) = (m * h + 2) + 2 * (m - 1) := by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      have h12 : k ∣ 2 * (m - 1) := (Nat.dvd_add_right hkD).mp (h11 ▸ h10.mul_left m)
      have h13 : k ∣ m - 1 := Nat.Coprime.dvd_of_dvd_mul_left (gcd_two k2) h12
      have := Nat.le_of_dvd (by omega) h13
      omega
  ·
    exfalso
    have h3 : ¬ 3 ∣ k := fun h5 => by have := h5.trans hkD; omega
    have h4 : ¬ 4 ∣ k := fun h5 => by have := h5.trans hkD; omega
    have hk1 : k - 1 ∉ ({1, 5, 7, 11} : Finset ℕ) := fun h5 => by
      have := H (k - 1) (by omega)
      rw [ite_eq_left h5] at this
      omega
    have h5 : aN d k = _ := ind_card D (by decide) H (fun x => k ∣ x)
    have h6 : ∀ k ∈ Finset.Icc 3 12, ¬ 3 ∣ k → ¬ 4 ∣ k → k - 1 ∉ ({1, 5, 7, 11} : Finset ℕ) →
      (({1, 5, 7, 11} : Finset ℕ).filter (fun e => k ∣ e + 1)).card < 2 := by decide
    have := h6 k (by simp; omega) h3 h4 hk1
    omega
  · exfalso
    have h3 : ¬ 3 ∣ k := fun h5 => by have := h5.trans hkD; omega
    have h4 : ¬ 4 ∣ k := fun h5 => by have := h5.trans hkD; omega
    have hk1 : k - 1 ∉ ({1, 4, 5, 7, 8, 11} : Finset ℕ) := fun h5 => by
      have := H (k - 1) (by omega)
      rw [ite_eq_left h5] at this
      omega
    have h5 : aN d k = _ := ind_card D (by decide) H (fun x => k ∣ x)
    have h6 : ∀ k ∈ Finset.Icc 3 12, ¬ 3 ∣ k → ¬ 4 ∣ k → k - 1 ∉ ({1, 4, 5, 7, 8, 11} : Finset ℕ) →
      (({1, 4, 5, 7, 8, 11} : Finset ℕ).filter (fun e => k ∣ e + 1)).card < 2 := by decide
    have := h6 k (by simp; omega) h3 h4 hk1
    omega
  · exfalso
    have h3 : ¬ 3 ∣ k := fun h5 => by have := h5.trans hkD; omega
    have h4 : ¬ 4 ∣ k := fun h5 => by have := h5.trans hkD; omega
    have hk1 : k - 1 ∉ ({1, 3, 4, 5, 6, 7, 8, 9, 11} : Finset ℕ) := fun h5 => by
      have := H (k - 1) (by omega)
      rw [ite_eq_left h5] at this
      omega
    have h5 : aN d k = _ := ind_card D (by decide) H (fun x => k ∣ x)
    have h6 : ∀ k ∈ Finset.Icc 3 12, ¬ 3 ∣ k → ¬ 4 ∣ k → k - 1 ∉ ({1, 3, 4, 5, 6, 7, 8, 9, 11} : Finset ℕ) →
      (({1, 3, 4, 5, 6, 7, 8, 9, 11} : Finset ℕ).filter (fun e => k ∣ e + 1)).card < 2 := by decide
    have := h6 k (by simp; omega) h3 h4 hk1
    omega
  ·
    left
    have h3 : ¬ 3 ∣ k := fun h5 => by have := h5.trans hkD; omega
    have hk1 : k - 1 ∉ ({1, 5, 7, 9, 11, 13, 17} : Finset ℕ) := fun h5 => by
      have := H (k - 1) (by omega)
      rw [ite_eq_left h5] at this
      omega
    have h5 : aN d k = _ := ind_card D (by decide) H (fun x => k ∣ x)
    have h6 : ∀ k ∈ Finset.Icc 3 18, ¬ 3 ∣ k → k - 1 ∉ ({1, 5, 7, 9, 11, 13, 17} : Finset ℕ) →
      2 ≤ (({1, 5, 7, 9, 11, 13, 17} : Finset ℕ).filter (fun e => k ∣ e + 1)).card → k = 4 := by decide
    obtain rfl := h6 k (by simp; omega) h3 hk1 (by omega)
    refine ⟨h5.trans (by decide), rfl, rfl, fun i hi => ?_⟩
    have h7 := ind_mem D H i
    have h8 : ∀ e ∈ ({1, 5, 7, 9, 11, 13, 17} : Finset ℕ), 4 ∣ e + 1 → e = 7 ∨ e = 11 := by decide
    have h9 := D.two_le i
    have := h8 _ h7 (by rwa [Nat.sub_add_cancel (by omega)])
    omega
  ·
    right
    have h3 : ¬ 3 ∣ k := fun h5 => by have := h5.trans hkD; omega
    have h4 : ¬ 5 ∣ k := fun h5 => by have := h5.trans hkD; omega
    have hk1 : k - 1 ∉ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := fun h5 => by
      have := H (k - 1) (by omega)
      rw [ite_eq_left h5] at this
      omega
    have h5 : aN d k = _ := ind_card D (by decide) H (fun x => k ∣ x)
    have h6 : ∀ k ∈ Finset.Icc 3 30, ¬ 3 ∣ k → ¬ 5 ∣ k → k - 1 ∉ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) →
      2 ≤ (({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ).filter (fun e => k ∣ e + 1)).card → k = 4 := by decide
    obtain rfl := h6 k (by simp; omega) h3 h4 hk1 (by omega)
    refine ⟨?_, ?_, Or.inr ⟨rfl, rfl, H⟩⟩
    · rw [h5]
      decide
    · obtain ⟨i, hi⟩ := mu_pos (d := d) (e := 7) (by rw [H 7 (by omega)]; decide)
      exact ⟨i, hi⟩

/-- **(MS)**, as printed: at a stratum `k ≥ 3`, `k` not a degree. -/
theorem MS (D : DegSys h d) (L1 : LawLS d) (L3 : LawR d) (LQ : 5 ≤ Fintype.card ι → LawQ d) {m k : ℕ} (hm : 3 ≤ m)
    (hk : 3 ≤ k) (hnk : ∀ i, d i ≠ k) (hS : Str d h m k) :
    (3 ≤ aN d k → (∃ i, d i = 2 * k) ∧ (m = 3 → k = 4)) ∧
    (aN d k = 2 → ∀ i, k ∣ d i → 3 ≤ d i / k → 3 ≤ Nat.gcd (d i / k) h) := by
  rcases Nat.lt_or_ge (Fintype.card ι) 5 with hc | hc
  · constructor
    · intro hs
      have := (lemmaR D (by omega) L1 L3 hk hS.1 hnk (by omega)).1
      omega
    · intro hs i hi h3
      obtain ⟨_, rfl, h4⟩ := lemmaR D (by omega) L1 L3 hk hS.1 hnk (by omega)
      rcases h4 with ⟨rfl, h5⟩ | ⟨rfl, h5⟩
      · rcases h5 i hi with h6 | h6 <;> rw [h6] at h3 ⊢ <;> revert h3 <;> decide
      · rcases h5 i hi with h6 | h6 <;> rw [h6] at h3 ⊢ <;> revert h3 <;> decide
  · have K := D.kind (by omega) L1 (LQ hc)
    constructor
    · intro hs
      rcases thmM D K hm hk hnk (by omega) hS with h1 | ⟨_, h2, h3⟩
      · omega
      · refine ⟨h2, fun h4 => ?_⟩
        rcases h3 with h3 | h3
        · omega
        · exact h3.1
    · intro hs i hi h3
      rcases thmM D K hm hk hnk (by omega) hS with ⟨_, rfl, rfl, h5⟩ | h1
      · rcases h5 i hi with h6 | h6 <;> rw [h6] at h3 ⊢ <;> revert h3 <;> decide
      · omega

end L101MS

end

section

namespace L101MS

open Finset L101MS.SP

variable {ι : Type*} [Fintype ι] {h : ℕ} {d : ι → ℕ}

theorem f1 (D : DegSys h d) {m k N : ℕ} (hk : 0 < k) (hN : m * h + 2 = k * N) {i : ι} (hi : k ∣ d i) :
    0 < d i / k ∧ m * (d i / k) < N := by
  obtain ⟨a, ha⟩ := hi
  have h1 := D.two_le i
  have h2 := D.le_h i
  rw [ha, Nat.mul_div_cancel_left _ hk]
  constructor
  · rcases Nat.eq_zero_or_pos a with h3 | h3
    · rw [h3] at ha; omega
    · exact h3
  · have h3 : m * d i ≤ m * h := Nat.mul_le_mul_left _ h2
    have h4 : k * (m * a) < k * N := by
      rw [← hN, show k * (m * a) = m * (k * a) by ring, ← ha]
      omega
    exact Nat.lt_of_mul_lt_mul_left h4

/-- The one stratum with `m = 3`: `h = 30`, `k = 4`, `N = 23`, weights `2, 3, 5, 6`; `T = 692`. -/
theorem case_m3 [DecidableEq ι] (D : DegSys 30 d)
    (H : ∀ e, e < 30 → mu d e = if e ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) then 1 else 0) :
    TT 23 (univ.filter (fun i => 4 ∣ d i)) (fun i => d i / 4) (fun i => ((23 : ℕ) : ℚ) / ((d i / 4 : ℕ) : ℚ) - 2) = 692 := by
  have hdiv : Nat.divisors 23 = {1, 23} := by decide
  have h23 : PV (univ.filter (fun i => 4 ∣ d i)) (fun i => d i / 4) (fun i => ((23 : ℕ) : ℚ) / ((d i / 4 : ℕ) : ℚ) - 2) 23 = 1 := by
    unfold PV
    apply prod_eq_one
    intro i hi
    exfalso
    simp only [mem_filter, mem_univ, true_and] at hi
    have h1 := D.two_le i
    have h2 := D.le_h i
    omega
  have h1 : PV (univ.filter (fun i => 4 ∣ d i)) (fun i => d i / 4) (fun i => ((23 : ℕ) : ℚ) / ((d i / 4 : ℕ) : ℚ) - 2) 1 = 714 := by
    unfold PV
    rw [filter_true_of_mem (fun i _ => one_dvd _)]
    have h2 : ∏ i ∈ univ.filter (fun i => 4 ∣ d i), (1 + (((23 : ℕ) : ℚ) / ((d i / 4 : ℕ) : ℚ) - 2))
        = ∏ e ∈ ({7, 11, 19, 23} : Finset ℕ), (1 + (((23 : ℕ) : ℚ) / (((e + 1) / 4 : ℕ) : ℚ) - 2)) := by
      refine prod_nbij (fun i => d i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        have h3 := ind_mem D H i
        have h4 : ∀ e ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), 4 ∣ e + 1 → e ∈ ({7, 11, 19, 23} : Finset ℕ) := by decide
        exact h4 _ h3 (by rwa [Nat.sub_add_cancel (by have := D.two_le i; omega)])
      · intro i _ j _ hij
        exact ind_inj D H hij
      · intro e he
        have h4 : ∀ e ∈ ({7, 11, 19, 23} : Finset ℕ), e < 30 ∧ e ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) ∧ 4 ∣ e + 1 := by decide
        obtain ⟨h5, h6, h7⟩ := h4 e he
        obtain ⟨i, hi⟩ := mu_pos (d := d) (e := e) (by rw [H e h5, ite_eq_left h6]; omega)
        exact ⟨i, by simp [hi, h7], by simp [hi]⟩
      · intro i _
        rw [Nat.sub_add_cancel (by have := D.two_le i; omega)]
    rw [h2]
    norm_num
  unfold TT
  rw [hdiv, sum_insert (by decide), sum_singleton, h1, h23, Nat.totient_one, Nat.totient_prime (by norm_num)]
  norm_num

/-- **The count.** At every stratum `k` with at least three weights, `T > N` (every `m ≥ 3`). -/
theorem count_T [DecidableEq ι] (D : DegSys h d) (L1 : LawLS d) (L3 : LawR d) (LQ : 5 ≤ Fintype.card ι → LawQ d) {m k : ℕ}
    (hm : 3 ≤ m) (hS : Str d h m k) (hs : 3 ≤ aN d k) :
    (((m * h + 2) / k : ℕ) : ℚ) < TT ((m * h + 2) / k) (univ.filter (fun i => k ∣ d i)) (fun i => d i / k)
      (fun i => (((m * h + 2) / k : ℕ) : ℚ) / ((d i / k : ℕ) : ℚ) - 2) := by
  have hkD := hS.1
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; have := Nat.eq_zero_of_zero_dvd hkD; omega)
  obtain ⟨N, hN⟩ := hkD
  have hNk : (m * h + 2) / k = N := by rw [hN, Nat.mul_div_cancel_left _ hk]
  have hg := hS.2
  rw [hNk] at hg ⊢
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hF : ∀ i ∈ univ.filter (fun i => k ∣ d i), 0 < d i / k ∧ m * (d i / k) < N :=
    fun i hi => f1 D hk hN (mem_filter.mp hi).2
  rcases Nat.eq_or_lt_of_le (show 1 ≤ k from hk) with h1 | hk2
  ·
    subst h1
    obtain ⟨i2, hi2, hu⟩ := D.one_two
    obtain ⟨σ, hσ⟩ := D.dual
    have hall : univ.filter (fun i => 1 ∣ d i) = univ := filter_true_of_mem (fun i _ => one_dvd _)
    have hN' : N = m * h + 2 := by omega
    have hf : (fun i => d i / 1) = d := by funext i; simp
    subst hN'
    rw [aN, hall, card_univ] at hs
    rw [hall, hf] at hg
    have := thmB1 d h m σ hm hσ D.two_le hi2 hu hs hg
    simp only [hall, Nat.div_one]
    exact this
  · by_cases hdeg : ∃ i0, d i0 = k
    ·
      obtain ⟨i0, hi0⟩ := hdeg
      have hi0I : i0 ∈ univ.filter (fun i => k ∣ d i) := by simp [hi0]
      rw [← insert_erase hi0I]
      have h2 := thmA hN0 ((univ.filter (fun i => k ∣ d i)).erase i0) (fun i => d i / k)
        (fun i => (N : ℚ) / ((d i / k : ℕ) : ℚ) - 2) (fun _ => rfl) (i0 := i0) (by simp) (by simp [hi0, Nat.div_self hk])
        (fun i hi => (hF i (mem_of_mem_erase hi)).1)
        (fun i hi => by
          have h3 := (hF i (mem_of_mem_erase hi)).2
          have h4 : 3 * (d i / k) ≤ m * (d i / k) := Nat.mul_le_mul_right _ hm
          omega)
        (by rw [card_erase_of_mem hi0I]; rw [aN] at hs; omega)
      have h3 : (0 : ℚ) < N := by exact_mod_cast hN0
      linarith
    · push Not at hdeg
      have hk3 : 3 ≤ k := by
        obtain ⟨i2, hi2, _⟩ := D.one_two
        have := hdeg i2
        omega
      rcases Nat.lt_or_ge (Fintype.card ι) 5 with hc | hc
      · have := (lemmaR D (by omega) L1 L3 hk3 hS.1 hdeg (by omega)).1
        omega
      · rcases thmM D (D.kind (by omega) L1 (LQ hc)) hm hk3 hdeg (by omega) hS with h1 | ⟨_, ⟨p, hp⟩, h4 | ⟨rfl, rfl, H⟩⟩
        · omega
        · have hpI : p ∈ univ.filter (fun i => k ∣ d i) := by simp [hp]
          rw [← insert_erase hpI] at hg ⊢
          exact L101MS.SU.thm6A hN0 h4 ((univ.filter (fun i => k ∣ d i)).erase p) (fun i => d i / k)
            (fun i => (N : ℚ) / ((d i / k : ℕ) : ℚ) - 2) (fun _ => rfl) (by simp)
            (by simp only [hp]; exact Nat.mul_div_cancel _ hk)
            (fun i hi => (hF i (mem_of_mem_erase hi)).1) (fun i hi => (hF i (mem_of_mem_erase hi)).2)
            (by rw [card_erase_of_mem hpI]; rw [aN] at hs; omega) hg
        · rcases Nat.lt_or_ge 3 m with h4 | h4
          · obtain ⟨p, hp⟩ := mu_pos (d := d) (e := 7) (by rw [H 7 (by omega)]; decide)
            have hpI : p ∈ univ.filter (fun i => 4 ∣ d i) := by simp [hp]
            rw [← insert_erase hpI] at hg ⊢
            exact L101MS.SU.thm6A hN0 h4 ((univ.filter (fun i => 4 ∣ d i)).erase p) (fun i => d i / 4)
              (fun i => (N : ℚ) / ((d i / 4 : ℕ) : ℚ) - 2) (fun _ => rfl) (by simp) (by simp only [hp])
              (fun i hi => (hF i (mem_of_mem_erase hi)).1) (fun i hi => (hF i (mem_of_mem_erase hi)).2)
              (by rw [card_erase_of_mem hpI]; rw [aN] at hs; omega) hg
          · obtain rfl : m = 3 := by omega
            obtain rfl : N = 23 := by omega
            rw [case_m3 D H]
            norm_num

/-- **(A2).** At every stratum with exactly two weights: a weight that divides `N`, where the other one does not, is at most 2. -/
theorem count_A2 (D : DegSys h d) (L1 : LawLS d) (L3 : LawR d) (LQ : 5 ≤ Fintype.card ι → LawQ d) {m k : ℕ}
    (hm : 3 ≤ m) (hS : Str d h m k) (hs : aN d k = 2) {i j : ι} (hij : i ≠ j) (hi : k ∣ d i) (hj : k ∣ d j)
    (hiN : d i / k ∣ (m * h + 2) / k) (hjN : ¬ d j / k ∣ (m * h + 2) / k) : d i / k ≤ 2 := by
  classical
  have hkD := hS.1
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; have := Nat.eq_zero_of_zero_dvd hkD; omega)
  have hI : univ.filter (fun i => k ∣ d i) = {i, j} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simpa
    · rw [card_pair hij]
      exact hs.le
  have hin : ∀ x, k ∣ d x → x = i ∨ x = j := by
    intro x hx
    have h1 : x ∈ univ.filter (fun i => k ∣ d i) := by simpa using hx
    rw [hI] at h1
    simpa using h1
  rcases Nat.eq_or_lt_of_le (show 1 ≤ k from hk) with h1 | hk2
  · subst h1
    simp only [Nat.div_one] at *
    obtain ⟨i2, hi2, hu⟩ := D.one_two
    obtain ⟨σ, hσ⟩ := D.dual
    have hc : 2 ≤ Fintype.card ι := by
      rw [aN, filter_true_of_mem (fun i _ => one_dvd _), card_univ] at hs
      omega
    have h3 := D.three_le hc
    have h4 := hσ i2
    have h5 : d (σ i2) = h := by omega
    by_contra h6
    have h7 : d i = h := by
      rcases hin i2 (one_dvd _) with h8 | h8
      · rw [← h8] at h6; omega
      · rcases hin (σ i2) (one_dvd _) with h9 | h9
        · rw [← h9]; exact h5
        · rw [h9, ← h8] at h5; omega
    rw [h7] at hiN
    exact a2_rank_two h3 hiN
  · by_cases hdeg : ∃ i0, d i0 = k
    · obtain ⟨i0, hi0⟩ := hdeg
      rcases hin i0 (by rw [hi0]) with h1 | h1
      · rw [← h1, hi0, Nat.div_self hk]; omega
      · exfalso
        rw [← h1, hi0, Nat.div_self hk] at hjN
        exact hjN (one_dvd _)
    · push Not at hdeg
      have hk3 : 3 ≤ k := by
        obtain ⟨i2, hi2, _⟩ := D.one_two
        have := hdeg i2
        omega
      by_contra h6
      obtain ⟨N, hN⟩ := hkD
      have h3 := (MS D L1 L3 LQ hm hk3 hdeg hS).2 hs i hi (by omega)
      rw [hN, Nat.mul_div_cancel_left _ hk] at hiN
      exact L101MS.SU.step7_A2 hN.symm h3 hiN

end L101MS

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedDecidableInType false

namespace L101MS

open MvPolynomial Finset F16 Classical

section sys

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {d : Fin (Fintype.card B) → ℕ} {p : Fin (Fintype.card B) → MvPolynomial B ℂ}

variable {cs}

theorem degSys_W [Finite W] (hirr : IsIrreducible M) (χ : Bicolouring cs) (hdual : SIGROWS.DegreeDuality χ) (hd : SIGROWS.DegreesOf cs d) : DegSys χ.order d :=
  ⟨(laws_W cs hirr hd).1, (laws_W cs hirr hd).2.1, hdual d hd⟩

/-- **(MS) for `W`** -/
theorem MS_W [Finite W] (hirr : IsIrreducible M) (χ : Bicolouring cs) (hdual : SIGROWS.DegreeDuality χ) (hd : SIGROWS.DegreesOf cs d) {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (hnk : ∀ i, d i ≠ k) (hS : Str d χ.order m k) :
    (3 ≤ aN d k → (∃ i, d i = 2 * k) ∧ (m = 3 → k = 4)) ∧ (aN d k = 2 → ∀ i, k ∣ d i → 3 ≤ d i / k → 3 ≤ Nat.gcd (d i / k) χ.order) := by
  obtain ⟨_, _, L1, L3, LQ⟩ := laws_W cs hirr hd
  exact MS (degSys_W hirr χ hdual hd) L1 L3 (by rwa [Fintype.card_fin]) hm hk hnk hS

end sys

end L101MS

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedDecidableInType false

namespace L101MS

open MvPolynomial Finset F16 Classical

section sys

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {d : Fin (Fintype.card B) → ℕ}

/-- **(MS) for every finite irreducible Coxeter group**, with no cited theorem -/
theorem MS_all (hirr : IsIrreducible M) (χ : Bicolouring cs) (hd : SIGROWS.DegreesOf cs d) {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (hnk : ∀ i, d i ≠ k) (hS : Str d χ.order m k) :
    (3 ≤ aN d k → (∃ i, d i = 2 * k) ∧ (m = 3 → k = 4)) ∧ (aN d k = 2 → ∀ i, k ∣ d i → 3 ≤ d i / k → 3 ≤ Nat.gcd (d i / k) χ.order) :=
  MS_W hirr χ (duality hirr χ) hd hm hk hnk hS

/-- **the count `T > N` for `W`**, at each stratum with at least three weights, with no cited theorem -/
theorem count_T_all (hirr : IsIrreducible M) (χ : Bicolouring cs) (hd : SIGROWS.DegreesOf cs d) {m k : ℕ} (hm : 3 ≤ m) (hS : Str d χ.order m k) (hs : 3 ≤ aN d k) :
    (((m * χ.order + 2) / k : ℕ) : ℚ) < L101MS.SP.TT ((m * χ.order + 2) / k) (univ.filter (fun i => k ∣ d i)) (fun i => d i / k)
      (fun i => (((m * χ.order + 2) / k : ℕ) : ℚ) / ((d i / k : ℕ) : ℚ) - 2) := by
  obtain ⟨_, _, L1, L3, LQ⟩ := laws_W cs hirr hd
  have h := count_T (degSys_W hirr χ (duality hirr χ) hd) L1 L3 (by rwa [Fintype.card_fin]) hm hS hs
  convert h

/-- **(A2) for `W`**, at each stratum with two weights, with no cited theorem -/
theorem count_A2_all (hirr : IsIrreducible M) (χ : Bicolouring cs) (hd : SIGROWS.DegreesOf cs d) {m k : ℕ} (hm : 3 ≤ m) (hS : Str d χ.order m k) (hs : aN d k = 2)
    {i j : Fin (Fintype.card B)} (hij : i ≠ j) (hi : k ∣ d i) (hj : k ∣ d j) (hiN : d i / k ∣ (m * χ.order + 2) / k) (hjN : ¬ d j / k ∣ (m * χ.order + 2) / k) : d i / k ≤ 2 := by
  obtain ⟨_, _, L1, L3, LQ⟩ := laws_W cs hirr hd
  exact count_A2 (degSys_W hirr χ (duality hirr χ) hd) L1 L3 (by rwa [Fintype.card_fin]) hm hS hs hij hi hj hiN hjN

end sys

end L101MS

end

section

set_option linter.unusedSectionVars false

set_option linter.unusedDecidableInType false

namespace L101MS

open Finset

def UNIT_L101MS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M →
  ∀ (χ : F16.Bicolouring cs) (d : Fin (Fintype.card B) → ℕ), SIGROWS.DegreesOf cs d →
    (∃ σ : Equiv.Perm (Fin (Fintype.card B)), ∀ i, d i + d (σ i) = χ.order + 2) ∧
    ∀ m k : ℕ, 3 ≤ m → k ∣ m * χ.order + 2 →
      Nat.gcd ((m * χ.order + 2) / k) ((univ.filter fun i => k ∣ d i).gcd fun i => d i / k) = 1 →
      (3 ≤ k → (∀ i, d i ≠ k) → 3 ≤ (univ.filter fun i => k ∣ d i).card → (∃ i, d i = 2 * k) ∧ (m = 3 → k = 4)) ∧
      (3 ≤ k → (∀ i, d i ≠ k) → (univ.filter fun i => k ∣ d i).card = 2 → ∀ i, k ∣ d i → 3 ≤ d i / k → 3 ≤ Nat.gcd (d i / k) χ.order) ∧
      (3 ≤ (univ.filter fun i => k ∣ d i).card →
        (((m * χ.order + 2) / k : ℕ) : ℚ) <
          ∏ i ∈ univ.filter (fun i => k ∣ d i), ((((m * χ.order + 2) / k : ℕ) : ℚ) / ((d i / k : ℕ) : ℚ) - 1) -
          ∑ v ∈ ((m * χ.order + 2) / k).divisors.erase 1, (v.totient : ℚ) *
            ∏ i ∈ univ.filter (fun i => k ∣ d i ∧ v ∣ d i / k), ((((m * χ.order + 2) / k : ℕ) : ℚ) / ((d i / k : ℕ) : ℚ) - 1)) ∧
      ((univ.filter fun i => k ∣ d i).card = 2 → ∀ i j, i ≠ j → k ∣ d i → k ∣ d j → d i / k ∣ (m * χ.order + 2) / k →
        ¬ d j / k ∣ (m * χ.order + 2) / k → d i / k ≤ 2)

/-- `T` written out -/
theorem TT_out {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : N ≠ 0) (P : ι → Prop) [DecidablePred P] (a : ι → ℕ) :
    L101MS.SP.TT N (univ.filter P) a (fun i => (N : ℚ) / (a i : ℚ) - 2) =
      ∏ i ∈ univ.filter P, ((N : ℚ) / (a i : ℚ) - 1) - ∑ v ∈ N.divisors.erase 1, (v.totient : ℚ) * ∏ i ∈ univ.filter (fun i => P i ∧ v ∣ a i), ((N : ℚ) / (a i : ℚ) - 1) := by
  have h1 : ∀ v, L101MS.SP.PV (univ.filter P) a (fun i => (N : ℚ) / (a i : ℚ) - 2) v = ∏ i ∈ univ.filter (fun i => P i ∧ v ∣ a i), ((N : ℚ) / (a i : ℚ) - 1) := fun v => by
    rw [L101MS.SP.PV, filter_filter]
    exact prod_congr rfl fun i _ => by ring
  have h2 : univ.filter (fun i => P i ∧ 1 ∣ a i) = univ.filter P := filter_congr fun i _ => by simp
  rw [L101MS.SP.TT, ← add_sum_erase _ _ (Nat.one_mem_divisors.2 hN), sum_congr rfl fun v _ => by rw [h1 v], h1, h2, Nat.totient_one]
  push_cast; ring

theorem unitProof_L101MS : UNIT_L101MS := by
  intro B W _ iB _ _ M cs hirr χ d hd
  obtain rfl : iB = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  refine ⟨duality hirr χ d hd, fun m k hm hk hg => ⟨fun h3 hnk hs => (MS_all hirr χ hd hm h3 hnk ⟨hk, hg⟩).1 hs, fun h3 hnk hs => (MS_all hirr χ hd hm h3 hnk ⟨hk, hg⟩).2 hs,
    fun hs => ?_, fun hs i j hij hi hj hiN hjN => count_A2_all hirr χ hd hm ⟨hk, hg⟩ hs hij hi hj hiN hjN⟩⟩
  have h := count_T_all hirr χ hd hm ⟨hk, hg⟩ hs
  have hN : (m * χ.order + 2) / k ≠ 0 := by
    obtain ⟨c, hc⟩ := hk
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
    rw [hc, Nat.mul_div_cancel_left _ hk0]
    rintro rfl; omega
  rw [TT_out hN] at h
  exact h

end L101MS

end
