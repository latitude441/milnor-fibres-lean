/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Extension of a function from regular points to a compact set of cones

HAND PROOF. Let `S` be a closed union of simplicial cones with the coordinates `c_i ≥ 0`, let `K` be
the part with all `c_i ≤ 1`, and let `R` be the set of the regular points; whether a point is
regular depends only on the set of the `i` with `c_i = 0`. Let `φ` be a function on `S` with these
properties. (a) For each `i` the difference `φ(p - s r_i) - φ(p)`, for `p` regular and `0 ≤ s <
c_i(p)`, is the restriction of a continuous function on all of `K` with `c_i > 0`. (b) `|φ(l p) - l
φ(p)| ≤ C l^α` with `α > 0`, for regular `p` in `K` and `0 < l ≤ 1`. (c) The regular points are
dense in `K`. The claim is that `φ` extends to a continuous function on `K` (`Dat.ext`).

(1) Let `p_l` be the point with the coordinates `min(c_i(p), l)`. Go from `p_l` to `p_(l/2)` by one
coordinate at a time. By (a) each step changes `φ` by a function that extends continuously to `K`.
Where `c_i ≤ l/2` the step is trivial, and the two definitions agree at `c_i = l/2`. So `φ(p_(l/2))
- φ(p_l) = G_l(p)` with `G_l` continuous on `K` (`Dat.step`).

(2) Let `l = 2^(-k)`. The point `p_l` is `l q` with `q ∈ K`, and `p_(l/2)` is `l q_(1/2)`. By (b)
`|G_l| ≤ l C_1 + 2 C l^α` at regular points, with `C_1` a bound of `|G_1|` on the compact set `K`;
by (c) this holds on `K`. So the series of the `G_l` converges uniformly and its sum is continuous.

(3) At a regular point `p` the partial sums are `φ(p_l) - φ(p)`. For small `l` the point `p_l` is
`l` times a fixed regular point, so `φ(p_l)` tends to `0` by (b). So `φ(p)` is the negative of the
sum.

FIDELITY. This is a support file. It states no printed result of the paper.
-/


open Topology Filter Set

namespace STAIR

section

variable {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Fintype I]

/-- the point with the coordinates `t` -/
def pt (r : I → E) (t : I → ℝ) : E := ∑ i, t i • r i

/-- **THE DATA.** `S` = a closed union of cones, `c` = the coordinates, `R` = the regular points; the part `c ≤ 1` is `K`. -/
structure Dat (r : I → E) (c : E → I → ℝ) (S R : Set E) : Prop where
  cont : Continuous c
  nn : ∀ p i, 0 ≤ c p i
  rep : ∀ p, pt r (c p) = p
  closed : IsClosed S
  cone : ∀ p ∈ S, ∀ t : I → ℝ, (∀ i, 0 ≤ t i) → (∀ i, c p i = 0 → t i = 0) → pt r t ∈ S ∧ c (pt r t) = t
  reg : ∀ p ∈ S, p ∈ R → ∀ t : I → ℝ, (∀ i, 0 ≤ t i) → (∀ i, c p i = 0 ↔ t i = 0) → pt r t ∈ R

variable {r : I → E} {c : E → I → ℝ} {S R : Set E}

/-- the part of `S` with coordinates at most `1` -/
def KK (c : E → I → ℝ) (S : Set E) : Set E := {p | p ∈ S ∧ ∀ i, c p i ≤ 1}

theorem pt_cont : Continuous (pt r) := by unfold pt; fun_prop

theorem pt_smul (l : ℝ) (t : I → ℝ) : pt r (fun i => l * t i) = l • pt r t := by
  unfold pt; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_smul]

variable (D : Dat r c S R)

include D

theorem Dat.K_comp : IsCompact (KK c S) := by
  have h1 : IsCompact (pt r '' (Set.pi univ fun _ : I => Icc (0 : ℝ) 1)) := (isCompact_univ_pi fun _ => isCompact_Icc).image pt_cont
  refine h1.of_isClosed_subset ?_ fun p hp => ⟨c p, fun i _ => ⟨D.nn p i, hp.2 i⟩, D.rep p⟩
  have : KK c S = S ∩ ⋂ i, {p | c p i ≤ 1} := by ext p; simp [KK]
  rw [this]
  exact D.closed.inter (isClosed_iInter fun i => isClosed_le ((continuous_apply i).comp D.cont) continuous_const)

theorem Dat.zero_iff {p : E} (hp : p ∈ S) {l : ℝ} (hl : 0 < l) (i : I) : min (c p i) l = 0 ↔ c p i = 0 := by
  constructor
  · intro h
    rcases min_choice (c p i) l with h1 | h1
    · rw [← h1, h]
    · rw [h1] at h; exact absurd h hl.ne'
  · intro h; rw [h, min_eq_left hl.le]

open Classical in
/-- the mixed truncation: level `l/2` for the indices in `T`, level `l` for the others -/
noncomputable def mt (r : I → E) (c : E → I → ℝ) (T : Finset I) (l : ℝ) (p : E) : I → ℝ := fun i => if i ∈ T then min (c p i) (l / 2) else min (c p i) l

theorem Dat.mt_nn (T : Finset I) {l : ℝ} (hl : 0 < l) (p : E) (i : I) : 0 ≤ mt r c T l p i := by
  unfold mt; split_ifs
  · exact le_min (D.nn p i) (by linarith)
  · exact le_min (D.nn p i) hl.le

theorem Dat.mt_zero (T : Finset I) {l : ℝ} (hl : 0 < l) {p : E} (hp : p ∈ S) (i : I) : c p i = 0 ↔ mt r c T l p i = 0 := by
  unfold mt; split_ifs
  · exact (D.zero_iff hp (by linarith) i).symm
  · exact (D.zero_iff hp hl i).symm

theorem Dat.mt_le (T : Finset I) {l : ℝ} (hl : 0 < l) (p : E) (i : I) : mt r c T l p i ≤ l := by
  unfold mt; split_ifs
  · exact (min_le_right _ _).trans (by linarith)
  · exact min_le_right _ _

theorem Dat.mt_cont (T : Finset I) (l : ℝ) : Continuous (mt r c T l) := by
  refine continuous_pi fun i => ?_
  have h := (continuous_apply i).comp D.cont
  unfold mt
  by_cases hi : i ∈ T
  · simp only [hi, if_true]; exact h.min continuous_const
  · simp only [hi, if_false]; exact h.min continuous_const

theorem Dat.mt_mem (T : Finset I) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) {p : E} (hp : p ∈ S) : pt r (mt r c T l p) ∈ KK c S ∧ c (pt r (mt r c T l p)) = mt r c T l p := by
  obtain ⟨h1, h2⟩ := D.cone p hp _ (D.mt_nn T hl p) fun i hi => (D.mt_zero T hl hp i).1 hi
  exact ⟨⟨h1, fun i => by rw [h2]; exact (D.mt_le T hl p i).trans hl1⟩, h2⟩

theorem Dat.mt_reg (T : Finset I) {l : ℝ} (hl : 0 < l) {p : E} (hp : p ∈ S) (hR : p ∈ R) : pt r (mt r c T l p) ∈ R :=
  D.reg p hp hR _ (D.mt_nn T hl p) (D.mt_zero T hl hp)

/-- **the translations extend** -/
def TrExt (r : I → E) (c : E → I → ℝ) (S R : Set E) (φ : E → F) : Prop :=
  ∀ i, ∃ Dl : E × ℝ → F, ContinuousOn Dl {q | q.1 ∈ KK c S ∧ 0 < c q.1 i ∧ 0 ≤ q.2 ∧ q.2 < c q.1 i} ∧ ∀ p ∈ KK c S, p ∈ R → ∀ s, 0 ≤ s → s < c p i → φ (p - s • r i) - φ p = Dl (p, s)

theorem Dat.step {φ : E → F} (hT : TrExt r c S R φ) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (T : Finset I) :
    ∃ G : E → F, ContinuousOn G (KK c S) ∧ ∀ p ∈ KK c S, p ∈ R → φ (pt r (mt r c T l p)) - φ (pt r (mt r c ∅ l p)) = G p := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, continuousOn_const, fun p _ _ => sub_self _⟩
  | insert i T hi ih =>
    obtain ⟨G, hG, hG'⟩ := ih
    obtain ⟨Dl, hD, hD'⟩ := hT i
    let q : E → E := fun p => pt r (mt r c T l p)
    let s : E → ℝ := fun p => min (c p i) l - min (c p i) (l / 2)
    have hci : Continuous fun p => c p i := (continuous_apply i).comp D.cont
    have hq : Continuous q := pt_cont.comp (D.mt_cont T l)
    have hs : Continuous s := (hci.min continuous_const).sub (hci.min continuous_const)
    have hqi : ∀ p ∈ S, c (q p) i = min (c p i) l := fun p hp => by
      show c (pt r (mt r c T l p)) i = _
      rw [(D.mt_mem T hl hl1 hp).2]; simp [mt, hi]
    have hdom : ∀ p ∈ KK c S, l / 2 ≤ c p i → 0 < c (q p) i ∧ 0 ≤ s p ∧ s p < c (q p) i := fun p hp h => by
      rw [hqi p hp.1]
      show 0 < min (c p i) l ∧ 0 ≤ min (c p i) l - min (c p i) (l / 2) ∧ min (c p i) l - min (c p i) (l / 2) < min (c p i) l
      rw [min_eq_right h]
      have h1 : l / 2 ≤ min (c p i) l := le_min h (by linarith)
      exact ⟨by linarith, by linarith, by linarith⟩
    let g : E → F := fun p => if c p i ≤ l / 2 then 0 else Dl (q p, s p) - Dl (q p, 0)
    have hg : ContinuousOn g (KK c S) := by
      have h1 : ContinuousOn (fun p => Dl (q p, s p) - Dl (q p, 0)) (KK c S ∩ {p | l / 2 ≤ c p i}) := by
        refine ContinuousOn.sub ?_ ?_
        · exact hD.comp (hq.prodMk hs).continuousOn fun p hp => ⟨(D.mt_mem T hl hl1 hp.1.1).1, hdom p hp.1 hp.2⟩
        · exact hD.comp (f := fun p => (q p, (0 : ℝ))) (hq.prodMk continuous_const).continuousOn fun p hp => ⟨(D.mt_mem T hl hl1 hp.1.1).1, (hdom p hp.1 hp.2).1, le_rfl, (hdom p hp.1 hp.2).1⟩
      have h2 : ContinuousOn g ((KK c S ∩ {p | c p i ≤ l / 2}) ∪ (KK c S ∩ {p | l / 2 ≤ c p i})) := by
        have hc := D.K_comp.isClosed
        refine ContinuousOn.union_of_isClosed ?_ ?_ (hc.inter (isClosed_le hci continuous_const)) (hc.inter (isClosed_le continuous_const hci))
        · exact (continuousOn_const (c := (0 : F))).congr fun p hp => by have : c p i ≤ l / 2 := hp.2; simp [g, this]
        · refine h1.congr fun p hp => ?_
          by_cases h : c p i ≤ l / 2
          · have h3 : c p i = l / 2 := le_antisymm h hp.2
            have h4 : s p = 0 := by show min (c p i) l - min (c p i) (l / 2) = 0; rw [h3, min_self, min_eq_left (by linarith), sub_self]
            simp only [g, h, if_true, h4, sub_self]
          · simp only [g, h, if_false]
      refine h2.mono fun p hp => ?_
      rcases le_total (c p i) (l / 2) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    refine ⟨fun p => G p + g p, hG.add hg, fun p hp hR => ?_⟩
    have e1 : pt r (mt r c (insert i T) l p) = q p - s p • r i := by
      have : mt r c (insert i T) l p = fun k => mt r c T l p k - (if k = i then s p else 0) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [mt, hi, s]
        · simp [mt, hk]
      rw [this]
      show pt r _ = pt r (mt r c T l p) - _
      simp [pt, sub_smul, Finset.sum_sub_distrib]
    have e2 : φ (q p - s p • r i) - φ (q p) = g p := by
      by_cases h : c p i ≤ l / 2
      · have h4 : s p = 0 := by show min (c p i) l - min (c p i) (l / 2) = 0; rw [min_eq_left h, min_eq_left (by linarith), sub_self]
        simp only [g, h, if_true, h4, zero_smul, sub_zero, sub_self]
      · push Not at h
        obtain ⟨d1, d2, d3⟩ := hdom p hp h.le
        have hqK := (D.mt_mem T hl hl1 hp.1).1
        have hqR := D.mt_reg T hl hp.1 hR
        have k1 := hD' (q p) hqK hqR (s p) d2 d3
        have k2 := hD' (q p) hqK hqR 0 le_rfl d1
        rw [zero_smul, sub_zero, sub_self] at k2
        simp only [g, not_le.2 h, if_false, ← k2, sub_zero, k1]
    show φ (pt r (mt r c (insert i T) l p)) - φ (pt r (mt r c ∅ l p)) = G p + g p
    rw [e1, ← hG' p hp hR, ← e2]
    show φ (q p - s p • r i) - _ = φ (q p) - _ + _
    abel

omit [FiniteDimensional ℝ E] D [CompleteSpace F] [NormedSpace ℝ F] [NormedAddCommGroup F] in
theorem mt_univ (l : ℝ) (p : E) : mt r c Finset.univ l p = mt r c ∅ (l / 2) p := by funext i; simp [mt]

/-- **THE STAIRCASE** -/
theorem Dat.ext {φ : E → F} (hT : TrExt r c S R φ) (hden : KK c S ⊆ closure (KK c S ∩ R)) {C α : ℝ} (hα : 0 < α)
    (hs : ∀ p ∈ KK c S, p ∈ R → ∀ l : ℝ, 0 < l → l ≤ 1 → ‖φ (l • p) - l • φ p‖ ≤ C * l ^ α) :
    ∃ ψ : E → F, ContinuousOn ψ (KK c S) ∧ ∀ p ∈ KK c S, p ∈ R → φ p = ψ p := by
  classical
  have hl : ∀ k : ℕ, 0 < ((1 : ℝ) / 2) ^ k ∧ ((1 : ℝ) / 2) ^ k ≤ 1 := fun k => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  choose G hG hG' using fun k => D.step hT (hl k).1 (hl k).2 Finset.univ
  have hG2 : ∀ k p, p ∈ KK c S → p ∈ R → φ (pt r (mt r c ∅ ((1 / 2 : ℝ) ^ (k + 1)) p)) - φ (pt r (mt r c ∅ ((1 / 2 : ℝ) ^ k) p)) = G k p := fun k p hp hR => by
    rw [← hG' k p hp hR, mt_univ, pow_succ, mul_one_div]
  have t1 : ∀ p ∈ KK c S, pt r (mt r c ∅ 1 p) = p := fun p hp => by
    have : mt r c ∅ 1 p = c p := by funext i; simp [mt, hp.2 i]
    rw [this, D.rep]
  obtain ⟨C1, hC1⟩ := D.K_comp.exists_bound_of_continuousOn (hG 0)
  have bR : ∀ k p, p ∈ KK c S → p ∈ R → ‖G k p‖ ≤ (1 / 2 : ℝ) ^ k * C1 + 2 * C * ((1 / 2 : ℝ) ^ k) ^ α := fun k p hp hR => by
    set l := (1 / 2 : ℝ) ^ k with hlk
    have l0 : 0 < l := (hl k).1
    have l1 : l ≤ 1 := (hl k).2
    have ln : l ≠ 0 := l0.ne'
    let t : I → ℝ := fun i => min (c p i) l / l
    have ht0 : ∀ i, 0 ≤ t i := fun i => div_nonneg (le_min (D.nn p i) l0.le) l0.le
    have htz : ∀ i, c p i = 0 ↔ t i = 0 := fun i => by
      show _ ↔ min (c p i) l / l = 0
      rw [div_eq_zero_iff, D.zero_iff hp.1 l0]; simp [ln]
    obtain ⟨q1, q2⟩ := D.cone p hp.1 t ht0 fun i hi => (htz i).1 hi
    set q := pt r t with hq
    have hqR : q ∈ R := D.reg p hp.1 hR t ht0 htz
    have hqK : q ∈ KK c S := ⟨q1, fun i => by rw [q2]; exact (div_le_one l0).2 (min_le_right _ _)⟩
    have e1 : pt r (mt r c ∅ l p) = l • q := by
      rw [hq, ← pt_smul]; congr 1; funext i
      simp only [mt, Finset.notMem_empty, if_false, t]; field_simp
    have e2 : pt r (mt r c ∅ (l / 2) p) = l • pt r (mt r c ∅ (1 / 2) q) := by
      rw [← pt_smul]; congr 1; funext i
      simp only [mt, Finset.notMem_empty, if_false, q2, t]
      rcases le_total (c p i) (l / 2) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith : c p i ≤ l), min_eq_left]
        · field_simp
        · rw [div_le_iff₀ l0]; linarith
      · rw [min_eq_right h, min_eq_right]
        · ring
        · rw [le_div_iff₀ l0]; exact le_min (by linarith) (by linarith)
    have hq'K := (D.mt_mem ∅ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hqK.1).1
    have hq'R := D.mt_reg ∅ (by norm_num : (0 : ℝ) < 1 / 2) hqK.1 hqR
    have k0 := hG2 0 q hqK hqR
    rw [pow_zero, zero_add, pow_one, t1 q hqK] at k0
    have k1 := hs _ hq'K hq'R l l0 l1
    have k2 := hs _ hqK hqR l l0 l1
    have k3 := hC1 q hqK
    rw [← hG2 k p hp hR, pow_succ, mul_one_div, ← hlk, e1, e2]
    calc ‖φ (l • pt r (mt r c ∅ (1 / 2) q)) - φ (l • q)‖ = ‖(φ (l • pt r (mt r c ∅ (1 / 2) q)) - l • φ (pt r (mt r c ∅ (1 / 2) q))) - (φ (l • q) - l • φ q) + l • G 0 q‖ := by rw [← k0, smul_sub]; congr 1; abel
      _ ≤ C * l ^ α + C * l ^ α + l * C1 := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add k1 k2)) ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos l0]; exact mul_le_mul_of_nonneg_left k3 l0.le
      _ = _ := by ring
  have bK : ∀ k p, p ∈ KK c S → ‖G k p‖ ≤ (1 / 2 : ℝ) ^ k * C1 + 2 * C * ((1 / 2 : ℝ) ^ k) ^ α := fun k p hp => by
    have h1 : ContinuousWithinAt (fun p => ‖G k p‖) (KK c S ∩ R) p := ((hG k).norm p hp).mono inter_subset_left
    have : (𝓝[KK c S ∩ R] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hden hp)
    exact le_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun x hx => bR k x hx.1 hx.2)
  have hx : ∀ k : ℕ, ((1 / 2 : ℝ) ^ k) ^ α = ((1 / 2 : ℝ) ^ α) ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  have hα1 : (1 / 2 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hsum : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k * C1 + 2 * C * ((1 / 2 : ℝ) ^ k) ^ α := by
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right C1).add (Summable.mul_left _ ?_)
    simp only [hx]
    exact summable_geometric_of_lt_one (by positivity) hα1
  refine ⟨fun p => -∑' k, G k p, (continuousOn_tsum hG hsum bK).neg, fun p hp hR => ?_⟩
  have s1 : Summable fun k => G k p := Summable.of_norm_bounded hsum fun k => bK k p hp
  have s2 := s1.hasSum.tendsto_sum_nat
  have s3 : ∀ n, ∑ k ∈ Finset.range n, G k p = φ (pt r (mt r c ∅ ((1 / 2 : ℝ) ^ n) p)) - φ p := fun n => by
    have : ∀ k, G k p = φ (pt r (mt r c ∅ ((1 / 2 : ℝ) ^ (k + 1)) p)) - φ (pt r (mt r c ∅ ((1 / 2 : ℝ) ^ k) p)) := fun k => (hG2 k p hp hR).symm
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_range_sub (fun k => φ (pt r (mt r c ∅ ((1 / 2 : ℝ) ^ k) p))), pow_zero, t1 p hp]
  let t : I → ℝ := fun i => if c p i = 0 then 0 else 1
  have ht0 : ∀ i, 0 ≤ t i := fun i => by show 0 ≤ (if c p i = 0 then (0 : ℝ) else 1); split_ifs <;> norm_num
  have htz : ∀ i, c p i = 0 ↔ t i = 0 := fun i => by show _ ↔ (if c p i = 0 then (0 : ℝ) else 1) = 0; split_ifs with h <;> simp [h]
  obtain ⟨q1, q2⟩ := D.cone p hp.1 t ht0 fun i hi => (htz i).1 hi
  have hqR : pt r t ∈ R := D.reg p hp.1 hR t ht0 htz
  have hqK : pt r t ∈ KK c S := ⟨q1, fun i => by rw [q2]; show (if c p i = 0 then (0 : ℝ) else 1) ≤ 1; split_ifs <;> norm_num⟩
  have hsm : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ev : ∀ᶠ n : ℕ in atTop, pt r (mt r c ∅ ((1 / 2 : ℝ) ^ n) p) = (1 / 2 : ℝ) ^ n • pt r t := by
    have h1 : ∀ i, ∀ᶠ n : ℕ in atTop, c p i ≠ 0 → (1 / 2 : ℝ) ^ n ≤ c p i := fun i => by
      by_cases h : c p i = 0
      · exact Eventually.of_forall fun n h' => absurd h h'
      · have : 0 < c p i := lt_of_le_of_ne (D.nn p i) (Ne.symm h)
        exact (hsm.eventually (gt_mem_nhds this)).mono fun n hn _ => le_of_lt hn
    filter_upwards [eventually_all.2 h1] with n hn
    rw [← pt_smul]; congr 1; funext i
    simp only [mt, Finset.notMem_empty, if_false, t]
    by_cases h : c p i = 0
    · simp only [h, if_true, mul_zero]; exact min_eq_left (hl n).1.le
    · simp only [h, if_false, mul_one]; exact min_eq_right (hn i h)
  have lim : Tendsto (fun n : ℕ => φ (pt r (mt r c ∅ ((1 / 2 : ℝ) ^ n) p))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖φ (pt r t)‖ + C * ((1 / 2 : ℝ) ^ α) ^ n) atTop (𝓝 0) := by
      have := (hsm.mul_const ‖φ (pt r t)‖).add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (1 / 2) ^ α) hα1).const_mul C)
      simpa using this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [ev] with n hn
    rw [hn, ← hx]
    have h2 := hs _ hqK hqR _ (hl n).1 (hl n).2
    calc ‖φ ((1 / 2 : ℝ) ^ n • pt r t)‖ = ‖(φ ((1 / 2 : ℝ) ^ n • pt r t) - (1 / 2 : ℝ) ^ n • φ (pt r t)) + (1 / 2 : ℝ) ^ n • φ (pt r t)‖ := by rw [sub_add_cancel]
      _ ≤ C * ((1 / 2 : ℝ) ^ n) ^ α + (1 / 2 : ℝ) ^ n * ‖φ (pt r t)‖ := by
        refine (norm_add_le _ _).trans (add_le_add h2 ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hl n).1]
      _ = _ := by ring
  have s4 : Tendsto (fun n => ∑ k ∈ Finset.range n, G k p) atTop (𝓝 (0 - φ p)) := by simp only [s3]; exact lim.sub_const _
  have := tendsto_nhds_unique s2 s4
  show φ p = -∑' k, G k p
  rw [this]; abel

end

end STAIR
