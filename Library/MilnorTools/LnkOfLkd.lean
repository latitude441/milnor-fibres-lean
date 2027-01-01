/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SlackOne

@[expose] public section

/-!
# Two linked clusters: the walls of a link

HAND PROOF of `unitProof_FUSSWALL`. Let `m ≥ 2`, and let `x`, `y` be lists of two `m`-clusters that are linked through `u ∈ W`. Fix a position `j₀` of `y`. The theorem says that the labels satisfy the label rule, that there is another `m`-cluster `y'` that differs from `y` only at `j₀` and keeps the rule, and that there are at most two choices at `j₀`.
1. An `m`-cluster is read as a periodic family of roots in time. Each `b` has a next complement `b'`, and `b + b'` is a combination with coefficients `≥ 0` of the letters between them (`Cof.next`, by induction over the steps, within one Coxeter number). The previous complement comes from the shift by a period (`Cop.prev`). Neighbours have the pairing `-1` (`Nxt.pair`).
2. The coefficients of `b` in the letters of the other cluster have one sign (`coh`, imported). If they are `≥ 0`, the next complement keeps the linking rule (`fwd`). If they are `≤ 0`, the previous complement keeps it (`bwd`). This gives `y'` (`other`).
3. The coefficients of `b` are not all zero (`row_ne`), and the pairings of complements are `1` or `-1` (`pair_unit`). Two linked complements with coefficients of the same sign are lifts of one label (`uniq_pos`, `uniq_neg`). Among three complements two have the same sign. So there are at most two labels (`two_ends`, by cases on the signs).
4. The vector at `j₀` is determined by its label, because the weights of an `m`-cluster span the space (`vec_eq`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FUSSP1

open F1 F16 F74

/-- The part of the linking rule that sees only the labels: `⟨d_a, l_b'⟩ = 0` for each lift `b'` of `b` with `h + 1 ≤ t_b' - t_a ≤ mh + 1`. -/
def LkT {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (a b : ℤ × (B →₀ ℝ)) : Prop :=
  ∀ k : ℤ, (χ.order : ℤ) + 1 ≤ (sh cs χ m k b).1 - a.1 → (sh cs χ m k b).1 - a.1 < per χ m → M.geometricForm a.2 (lw χ (sh cs χ m k b)) = 0

def UNIT_FUSSWALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ m : ℕ, 2 ≤ m → ∀ x y : B → ℤ × (B →₀ ℝ), Lst cs χ m x → Lst cs χ m y → ∀ u : W,
    (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, cs.geometricRepresentation u (lw χ (y j)))) → ∀ j0 : B,
      (∀ i j, LkT cs χ m (x i) (y j)) ∧
      (∃ y' : B → ℤ × (B →₀ ℝ), Lst cs χ m y' ∧ (∀ i, i ≠ j0 → y' i = y i) ∧ y' j0 ≠ y j0 ∧ ∀ i j, LkT cs χ m (x i) (y' j)) ∧
      ∀ (y1 y2 : B → ℤ × (B →₀ ℝ)) (u1 u2 : W), Lst cs χ m y1 → Lst cs χ m y2 → (∀ i, i ≠ j0 → y1 i = y i) → (∀ i, i ≠ j0 → y2 i = y i) →
        (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y1 j, cs.geometricRepresentation u1 (lw χ (y1 j)))) →
        (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y2 j, cs.geometricRepresentation u2 (lw χ (y2 j)))) →
        (y1 j0 = y j0 ∧ cs.geometricRepresentation u1 (lw χ (y1 j0)) = cs.geometricRepresentation u (lw χ (y j0))) ∨
        (y2 j0 = y j0 ∧ cs.geometricRepresentation u2 (lw χ (y2 j0)) = cs.geometricRepresentation u (lw χ (y j0))) ∨
        (y2 j0 = y1 j0 ∧ cs.geometricRepresentation u2 (lw χ (y2 j0)) = cs.geometricRepresentation u1 (lw χ (y1 j0)))

end FUSSP1

open Finset

namespace MGAL

open SGAL SGAL.Gal

set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V}

variable {L : ℤ} {ε : ℝ}

/-- `N` is an m-cluster without one label; `b` is a lift of this label at the time `τ`. -/
structure Cof (G : Gal V) (L : ℤ) (ε : ℝ) (N : ℤ → Finset V) (τ : ℤ) (b : V) : Prop where
  sub : ∀ t : ℤ, N t ⊆ G.Fr t
  deck' : ∀ (t : ℤ) (a : V), a ∈ N (t + L) → ∃ e ∈ N t, a = ε • G.c e
  van : ∀ (s s' : ℤ) (a e : V), a ∈ N s → e ∈ N s' → s < s' → s' < s + L → G.B (G.X e) a = 0
  line : ∀ t : ℤ, ∃ ψ : V →ₗ[ℝ] ℝ, ∀ v, (∀ s, t ≤ s → s < t + L → ∀ e ∈ N s, G.B (G.X e) v = 0) → ψ v = 0 → v = 0
  fr : b ∈ G.Fr τ
  cb : ∀ s, τ ≤ s → s < τ + L → ∀ e ∈ N s, G.B (G.X e) b = 0

variable {N : ℤ → Finset V} {τ : ℤ} {b : V}

theorem pos_zero {t s s' : ℤ} {z : V} (h1 : t ≤ s) (h2 : s < t + G.h) (hz : z ∈ G.Fr s) (h3 : t ≤ s') (h4 : s' < t + G.h) (hz' : -z ∈ G.Fr s') : False := by
  refine ne_zero_of_mem hz ?_
  have h := G.expand (t - 1) z
  rw [sub_add_cancel] at h
  rw [h, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  · intro a ha
    have e1 := G.cwt_nonneg ha (by omega) (by omega) hz
    have e2 := G.cwt_nonneg ha (by omega) (by omega) hz'
    rw [map_neg] at e2
    rw [le_antisymm (by linarith) e1, zero_smul]
  · intro a ha
    have e1 := G.wt_pos ha h1 h2 hz
    have e2 := G.wt_pos ha h3 h4 hz'
    rw [map_neg] at e2
    rw [le_antisymm (by linarith) e1, zero_smul]

/-- Two roots of one positive system that are compatible with `N` are equal. -/
theorem Cof.eq (hN : Cof G L ε N τ b) {t s s' : ℤ} {z z' : V} (h1 : t ≤ s) (h2 : s < t + G.h) (hz : z ∈ G.Fr s) (h3 : t ≤ s') (h4 : s' < t + G.h)
    (hz' : z' ∈ G.Fr s') (e : ∀ s, t ≤ s → s < t + L → ∀ e ∈ N s, G.B (G.X e) z = 0) (e' : ∀ s, t ≤ s → s < t + L → ∀ e ∈ N s, G.B (G.X e) z' = 0) :
    z = z' := by
  obtain ⟨ψ, hψ⟩ := hN.line t
  have hne : ψ z ≠ 0 := fun h => ne_zero_of_mem hz (hψ z e h)
  have h5 : z' = (ψ z' / ψ z) • z := by
    rw [← sub_eq_zero]
    refine hψ _ (fun s h6 h7 x hx => ?_) ?_
    · rw [map_sub, map_smul, e s h6 h7 x hx, e' s h6 h7 x hx, smul_zero, sub_zero]
    · rw [map_sub, map_smul, smul_eq_mul]; field_simp; ring
  set q := ψ z' / ψ z
  have h6 := G.norm hz'
  rw [h5, map_smul, map_smul, LinearMap.smul_apply, G.norm hz, smul_eq_mul, smul_eq_mul] at h6
  have h7 : (q - 1) * (q + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h7 with h | h
  · rw [h5, show q = 1 by linarith, one_smul]
  · exfalso
    rw [show q = -1 by linarith, neg_one_smul] at h5
    exact pos_zero h1 h2 hz h3 h4 (h5 ▸ hz')

/-- the state after `n` steps: the image of `-b` is a positive multiple of one root `r` with the place `s` -/
structure Stt (G : Gal V) (L : ℤ) (N : ℤ → Finset V) (τ : ℤ) (b : V) (n : ℕ) (s : ℤ) (r : V) : Prop where
  fr : r ∈ G.Fr s
  lo : τ + 1 + n ≤ s
  hi : s < τ + 1 + n + G.h
  al : ∀ s', τ + 1 + n ≤ s' → s' < τ + L → ∀ e ∈ N s', G.B (G.X e) r = 0
  be : ∀ s', τ ≤ s' → s' < τ + 1 + n → ∀ e ∈ N s', G.B (G.c (G.X e)) r = 0
  rep : ∃ k : ℝ, 0 < k ∧ ∃ c : ℕ → V → ℝ, (∀ m e, 0 ≤ c m e) ∧ k • r = -b + ∑ m ∈ range n, ∑ e ∈ N (τ + 1 + m), c m e • e
  eul : ∀ k : ℝ, ∀ c : ℕ → V → ℝ, k • r = -b + ∑ m ∈ range n, ∑ e ∈ N (τ + 1 + m), c m e • e → k * G.B (G.X r) b = -1
  nrm : ∃ k : ℝ, 0 < k ∧ (∃ c : ℕ → V → ℝ, (∀ m e, 0 ≤ c m e) ∧ k • r = -b + ∑ m ∈ range n, ∑ e ∈ N (τ + 1 + m), c m e • e) ∧
    G.B (G.X (k • r)) (k • r) = 1

/-- the equations in the full window -/
theorem Stt.win (hN : Cof G L ε N τ b) {n : ℕ} {s : ℤ} {r : V} (h : Stt G L N τ b n s r) :
    ∀ s', τ + 1 + n ≤ s' → s' < τ + 1 + n + L → ∀ e ∈ N s', G.B (G.X e) r = 0 := by
  intro s' h1 h2 e he
  rcases lt_or_ge s' (τ + L) with h3 | h3
  · exact h.al s' h1 h3 e he
  · obtain ⟨e0, he0, rfl⟩ := hN.deck' (s' - L) e (by rwa [sub_add_cancel])
    rw [Xdeck, h.be (s' - L) (by omega) (by omega) e0 he0, mul_zero]

theorem eul_aux (hN : Cof G L ε N τ b) {n : ℕ} (hn : (n : ℤ) < L) (c : ℕ → V → ℝ) :
    G.B (G.X (-b + ∑ m ∈ range n, ∑ e ∈ N (τ + 1 + m), c m e • e)) b = -1 := by
  rw [map_add, map_neg, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, G.wt_self hN.fr, map_sum, map_sum, LinearMap.sum_apply,
    Finset.sum_eq_zero, add_zero]
  intro m hm
  rw [mem_range] at hm
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, hN.cb _ (by omega) (by omega) e he, smul_zero]

theorem stt_zero (hN : Cof G L ε N τ b) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hne : b ∉ N τ) : Stt G L N τ b 0 (τ + G.h) (-b) := by
  have h2h := G.two_le
  refine ⟨G.neg_mem.mpr (by rw [neg_neg]; exact hN.fr), by push_cast; omega, by push_cast; omega, fun s' h1 h2 e he => ?_, fun s' h1 h2 e he => ?_, ?_, ?_, ?_⟩
  · rw [map_neg, hN.cb s' (by push_cast at h1; omega) h2 e he, neg_zero]
  · obtain rfl : s' = τ := by push_cast at h2; omega
    rw [map_neg, G.euler', G.wt_orth hN.fr (hN.sub _ he) (fun h => hne (h ▸ he))]; simp
  · exact ⟨1, one_pos, fun _ _ => 0, fun _ _ => le_rfl, by simp⟩
  · intro k c h
    rw [Finset.range_zero, Finset.sum_empty, add_zero] at h
    have := G.wt_self hN.fr
    have h3 : G.B (G.X (k • -b)) b = -1 := by rw [h, map_neg, map_neg, LinearMap.neg_apply, this]
    rwa [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
  · refine ⟨1, one_pos, ⟨fun _ _ => 0, fun _ _ => le_rfl, by simp⟩, ?_⟩
    rw [one_smul, map_neg, map_neg, map_neg, LinearMap.neg_apply, neg_neg, G.wt_self hN.fr]

theorem stt_step (hcov : Cov G) (hN : Cof G L ε N τ b) (hL : 2 * (G.h : ℤ) + 2 ≤ L) {n : ℕ} (hn : n + 1 < G.h) {s : ℤ} {r : V}
    (h : Stt G L N τ b n s r) (hs : τ + 1 + n < s) : ∃ s' r', Stt G L N τ b (n + 1) s' r' := by
  classical
  have h2h := G.two_le
  set t : ℤ := τ + 1 + n with ht
  obtain ⟨k0, hk0, ⟨c, hc, hrep⟩, hnrm⟩ := h.nrm
  obtain ⟨T, hT, k, hk, he, hu⟩ := del_pd hcov hN.sub hs (by have := h.hi; omega) h.fr
  have pe : ∀ m < G.h, ∀ z ∈ T m, 0 < k m z → (∀ s', t + 1 ≤ s' → s' < τ + L → ∀ e ∈ N s', G.B (G.X e) z = 0) ∧
      (∀ s', τ ≤ s' → s' < t + 1 → ∀ e ∈ N s', G.B (G.c (G.X e)) z = 0) := by
    intro m hm z hz hpos
    have clip : ∀ ψ : V →ₗ[ℝ] ℝ, (∀ s', (∀ b ∈ G.Fr s', 0 ≤ ψ b) ∨ (∀ b ∈ G.Fr s', ψ b ≤ 0)) →
        ψ r ≤ 0 → (∀ b ∈ N t, ψ b ≤ 0) → ψ z ≤ 0 := by
      intro ψ hψ hψr hψα
      have := hu _ (clip_slack ψ fun s' _ _ => hψ s')
      have hz' : ∑ α ∈ N t, G.B (G.c (G.X α)) r * max 0 (ψ α) = 0 :=
        Finset.sum_eq_zero fun α hα => by rw [max_eq_left (hψα α hα), mul_zero]
      rw [hz', max_eq_left hψr, zero_add] at this
      exact max_eq_left_iff.mp (sum_mul_eq_zero (g := fun _ a => max 0 (ψ a)) hk (fun _ _ _ _ => le_max_left _ _) this m hm z hz hpos)
    have clip0 : ∀ ψ : V →ₗ[ℝ] ℝ, (∀ s', (∀ b ∈ G.Fr s', 0 ≤ ψ b) ∨ (∀ b ∈ G.Fr s', ψ b ≤ 0)) →
        ψ r = 0 → (∀ b ∈ N t, ψ b = 0) → ψ z = 0 := by
      intro ψ hψ hψr hψα
      have e1 := clip ψ hψ hψr.le (fun α hα => (hψα α hα).le)
      have e2 := clip (-ψ) (fun s' => neg_lev (hψ s')) (by rw [LinearMap.neg_apply, hψr, neg_zero])
        (fun α hα => by rw [LinearMap.neg_apply, hψα α hα, neg_zero])
      rw [LinearMap.neg_apply] at e2; linarith
    refine ⟨fun s' h1 h2 e hm' => clip0 _ (lev_sgn (hN.sub _ hm')) (h.al s' (by omega) h2 e hm')
      (fun a ha => hN.van _ _ _ _ ha hm' (by omega) (by omega)), fun s' h1 h2 e hm' => ?_⟩
    rcases eq_or_lt_of_le (show s' ≤ t by omega) with rfl | h3
    · have e1 : ∑ n ∈ range G.h, ∑ a ∈ T n, k n a * G.B (G.c (G.X e)) a = 0 := by
        have := cX_pd hN.sub (hN.sub _ hm') r
        rw [ite_eq_left hm', he, map_sum] at this
        simpa only [map_sum, map_smul, smul_eq_mul] using this
      exact sum_mul_eq_zero (g := fun _ a => G.B (G.c (G.X e)) a) hk (fun n hn a ha =>
        G.cwt_nonneg (hN.sub _ hm') (by omega) (by omega) (hT n ha)) e1.le m hm z hz hpos
    · exact clip0 _ (lev_cX (hN.sub _ hm')) (h.be s' h1 h3 e hm')
        (fun a ha => by rw [G.euler' a e, hN.van _ _ _ _ hm' ha h3 (by omega), neg_zero])
  have win : ∀ z, (∀ s', t + 1 ≤ s' → s' < τ + L → ∀ e ∈ N s', G.B (G.X e) z = 0) → (∀ s', τ ≤ s' → s' < t + 1 → ∀ e ∈ N s', G.B (G.c (G.X e)) z = 0) →
      ∀ s', t + 1 ≤ s' → s' < t + 1 + L → ∀ e ∈ N s', G.B (G.X e) z = 0 := by
    intro z h1 h2 s' h3 h4 e hm'
    rcases lt_or_ge s' (τ + L) with h5 | h5
    · exact h1 s' h3 h5 e hm'
    · obtain ⟨e0, he0, rfl⟩ := hN.deck' (s' - L) e (by rwa [sub_add_cancel])
      rw [Xdeck, h2 (s' - L) (by omega) (by omega) e0 he0, mul_zero]
  have hrep' : k0 • G.pd N t r = -b + ∑ m ∈ range (n + 1), ∑ e ∈ N (τ + 1 + m), (if m = n then k0 * G.B (G.c (G.X e)) r else c m e) • e := by
    rw [Finset.sum_range_succ, pd_apply, smul_add, hrep, add_assoc]
    congr 2
    · refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun e _ => ?_
      rw [mem_range] at hm; rw [ite_eq_right (by omega)]
    · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun e _ => by rw [ite_eq_left rfl, smul_smul]
  have hEul := eul_aux hN (n := n + 1) (by push_cast; omega) (fun m e => if m = n then k0 * G.B (G.c (G.X e)) r else c m e)
  rw [← hrep'] at hEul
  have hex : ∃ m0 < G.h, ∃ z0 ∈ T m0, 0 < k m0 z0 := by
    by_contra! hcon
    rw [he, Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun z hz => ?_] at hEul
    · simp at hEul
    · rw [le_antisymm (hcon m (mem_range.mp hm) z hz) (hk m z), zero_smul]
  obtain ⟨m0, hm0, z0, hz0, hp0⟩ := hex
  have hz0' := pe m0 hm0 z0 hz0 hp0
  have hone : G.pd N t r = (∑ m ∈ range G.h, ∑ z ∈ T m, k m z) • z0 := by
    rw [he, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [mem_range] at hm
    rcases eq_or_lt_of_le (hk m z) with h0 | h0
    · rw [← h0, zero_smul, zero_smul]
    · have hz' := pe m hm z hz h0
      rw [hN.eq (t := t + 1) (by omega) (by omega) (hT m hz) (by omega) (by omega) (hT m0 hz0) (win z hz'.1 hz'.2) (win z0 hz0'.1 hz0'.2)]
  set K := ∑ m ∈ range G.h, ∑ z ∈ T m, k m z with hK
  have hKpos : 0 < K := by
    have h1 : k m0 z0 ≤ ∑ z ∈ T m0, k m0 z := Finset.single_le_sum (f := fun z => k m0 z) (fun z _ => hk m0 z) hz0
    have h2 : ∑ z ∈ T m0, k m0 z ≤ K := Finset.single_le_sum (f := fun m => ∑ z ∈ T m, k m z) (fun m _ => Finset.sum_nonneg fun z _ => hk m z) (mem_range.mpr hm0)
    linarith
  have hnew : (k0 * K) • z0 = k0 • G.pd N t r := by rw [hone, smul_smul]
  have hcn : ∀ m e, 0 ≤ (if m = n ∧ e ∈ N t then k0 * G.B (G.c (G.X e)) r else if m = n then 0 else c m e) := by
    intro m e; split_ifs with h1
    · exact mul_nonneg hk0.le (G.cwt_nonneg (hN.sub _ h1.2) hs (by have := h.hi; omega) h.fr)
    · exact le_rfl
    · exact hc m e
  have hrep'' : (k0 * K) • z0 = -b + ∑ m ∈ range (n + 1), ∑ e ∈ N (τ + 1 + m), (if m = n ∧ e ∈ N t then k0 * G.B (G.c (G.X e)) r else if m = n then 0 else c m e) • e := by
    rw [hnew, hrep']
    congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun e he' => ?_
    by_cases hmn : m = n
    · subst hmn; rw [ite_eq_left rfl, ite_eq_left ⟨rfl, he'⟩]
    · rw [ite_eq_right hmn, ite_eq_right (fun h => hmn h.1), ite_eq_right hmn]
  refine ⟨t + 1 + m0, z0, hT m0 hz0, by push_cast; omega, by push_cast; omega, fun s' h1 h2 => hz0'.1 s' (by push_cast at h1; omega) h2,
    fun s' h1 h2 => hz0'.2 s' h1 (by push_cast at h2; omega), ⟨k0 * K, mul_pos hk0 hKpos, _, hcn, hrep''⟩, ?_, ⟨k0 * K, mul_pos hk0 hKpos, ⟨_, hcn, hrep''⟩, ?_⟩⟩
  · intro k' c' h'
    have := eul_aux hN (n := n + 1) (by push_cast; omega) c'
    rw [← h', map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    exact this
  ·
    rw [hnew, ← map_smul]
    set v := k0 • r with hv
    have a1 : ∀ e ∈ N t, G.B (G.X e) v = 0 := fun e he' => by rw [hv, map_smul, h.al t le_rfl (by omega) e he', smul_zero]
    have a2 : ∀ x y : V, G.B (G.c (G.X y)) x = -G.B (G.X x) y := fun x y => G.euler' x y
    have e3 : G.pd N t v = v + ∑ e ∈ N t, (-G.B (G.X v) e) • e := by
      rw [pd_apply]; congr 1; exact Finset.sum_congr rfl fun e _ => by rw [a2]
    set S := ∑ e ∈ N t, (-G.B (G.X v) e) • e with hS
    have eS : ∀ w, G.B (G.X S) w = ∑ e ∈ N t, (-G.B (G.X v) e) * G.B (G.X e) w := fun w => by
      rw [hS, map_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : G.X ((-G.B (G.X v) e) • e) = (-G.B (G.X v) e) • G.X e := map_smul _ _ _
      have h2 : G.B ((-G.B (G.X v) e) • G.X e) = (-G.B (G.X v) e) • G.B (G.X e) := map_smul _ _ _
      rw [h1, h2, LinearMap.smul_apply, smul_eq_mul]
    have e4 : G.B (G.X S) v = 0 := by
      rw [eS]; exact Finset.sum_eq_zero fun e he' => by rw [a1 e he', mul_zero]
    have e5 : G.B (G.X S) S = ∑ e ∈ N t, (G.B (G.X v) e) ^ 2 := by
      rw [eS]
      refine Finset.sum_congr rfl fun e he' => ?_
      have h1 := X_sum (hN.sub t) (hN.sub _ he') (fun e => -G.B (G.X v) e)
      rw [ite_eq_left he'] at h1
      rw [hS, h1]; ring
    have e6 : G.B (G.X v) S = -∑ e ∈ N t, (G.B (G.X v) e) ^ 2 := by
      rw [hS, map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_eq_mul]; ring
    rw [e3]
    simp only [map_add, LinearMap.add_apply]
    rw [e4, e5, e6, hnrm]; ring

/-- NEXT COMPLEMENT and EXCHANGE RELATION. -/
theorem Cof.next (hcov : Cov G) (hN : Cof G L ε N τ b) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hne : b ∉ N τ) :
    ∃ (n : ℕ) (b1 : V), n + 1 ≤ G.h ∧ b1 ∈ G.Fr (τ + 1 + n) ∧
      (∃ c : ℕ → V → ℝ, (∀ m e, 0 ≤ c m e) ∧ b + b1 = ∑ m ∈ range n, ∑ e ∈ N (τ + 1 + m), c m e • e) ∧
      (∀ s', τ + 1 + n ≤ s' → s' < τ + 1 + n + L → ∀ e ∈ N s', G.B (G.X e) b1 = 0) ∧ b1 ∉ N (τ + 1 + n) ∧
      ∀ (s : ℤ) (x : V), τ ≤ s → s < τ + 1 + n → x ∈ G.Fr s → (∀ s', s ≤ s' → s' < s + L → ∀ e ∈ N s', G.B (G.X e) x = 0) → s = τ ∧ x = b := by
  classical
  have h2h := G.two_le
  have key : ∀ n : ℕ, n + 1 ≤ G.h → (∃ m ≤ n, (∃ r, Stt G L N τ b m (τ + 1 + m) r) ∧ ∀ m' < m, ∃ s r, Stt G L N τ b m' s r ∧ τ + 1 + m' < s) ∨
      (∀ m' ≤ n, ∃ s r, Stt G L N τ b m' s r ∧ τ + 1 + m' < s) := by
    intro n
    induction n with
    | zero =>
      intro _
      right; intro m' hm'
      obtain rfl : m' = 0 := by omega
      exact ⟨_, _, stt_zero hN hL hne, by push_cast; omega⟩
    | succ n ih =>
      intro hn
      rcases ih (by omega) with ⟨m, hm, h1, h2⟩ | h1
      · exact Or.inl ⟨m, by omega, h1, h2⟩
      · obtain ⟨s, r, h2, h3⟩ := h1 n le_rfl
        obtain ⟨s', r', h4⟩ := stt_step hcov hN hL (by omega) h2 h3
        rcases eq_or_lt_of_le h4.lo with h5 | h5
        · left; refine ⟨n + 1, le_rfl, ⟨r', by rw [h5]; exact h4⟩, fun m' hm' => h1 m' (by omega)⟩
        · right; intro m' hm'
          rcases Nat.lt_or_ge m' (n + 1) with h6 | h6
          · exact h1 m' (by omega)
          · obtain rfl : m' = n + 1 := by omega
            exact ⟨s', r', h4, h5⟩
  have hit : ∃ m, m + 1 ≤ G.h ∧ (∃ r, Stt G L N τ b m (τ + 1 + m) r) ∧ ∀ m' < m, ∃ s r, Stt G L N τ b m' s r ∧ τ + 1 + m' < s := by
    rcases key (G.h - 1) (by omega) with ⟨m, hm, h1, h2⟩ | h1
    · exact ⟨m, by omega, h1, h2⟩
    · exfalso
      obtain ⟨s, r, h2, h3⟩ := h1 (G.h - 1) le_rfl
      obtain ⟨k, hk, c, hc, hrep⟩ := h2.rep
      have h4 := h2.eul k c hrep
      have h5 := h2.hi
      have h6 : ((G.h - 1 : ℕ) : ℤ) = G.h - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ G.h)]; ring
      rw [h6] at h3 h5
      have h7 : -r ∈ G.Fr (s - G.h) := G.neg_mem.mp (by rw [sub_add_cancel]; exact h2.fr)
      have h8 := G.wt_nonpos h7 (by omega) (by omega) hN.fr
      rw [map_neg, map_neg, LinearMap.neg_apply] at h8
      nlinarith
  obtain ⟨m, hm, ⟨r, hr⟩, hun⟩ := hit
  obtain ⟨k, hk, ⟨c, hc, hrep⟩, hnrm⟩ := hr.nrm
  have hk1 : k = 1 := by
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, G.wt_self hr.fr, smul_eq_mul, smul_eq_mul, mul_one] at hnrm
    nlinarith
  subst hk1
  refine ⟨m, r, hm, hr.fr, ⟨c, hc, by rw [one_smul] at hrep; rw [hrep]; abel⟩, hr.win hN, fun h => ?_, ?_⟩
  · have := hr.win hN _ le_rfl (by omega) r h
    rw [G.wt_self hr.fr] at this; exact one_ne_zero this
  · intro s x h1 h2 hx h3
    rcases eq_or_lt_of_le h1 with rfl | h4
    · exact ⟨rfl, hN.eq le_rfl (by omega) hx le_rfl (by omega) hN.fr h3 hN.cb⟩
    · exfalso
      obtain ⟨m', rfl⟩ : ∃ m' : ℕ, s = τ + 1 + m' := ⟨(s - τ - 1).toNat, by omega⟩
      obtain ⟨s', r', h5, h6⟩ := hun m' (by omega)
      have h7 := hN.eq (t := τ + 1 + m') le_rfl (by omega) hx h5.lo h5.hi h5.fr h3 (h5.win hN)
      subst h7
      have := G.wt_nonpos h5.fr (by have := h5.hi; omega) h6 hx
      rw [G.wt_self hx] at this; linarith

end MGAL

open Finset

namespace MGAL

open SGAL SGAL.Gal

set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V}

variable {L : ℤ} {ε : ℝ} {T : Tw G L ε}

theorem Tw.succ (T : Tw G L ε) (k : ℤ) (v : V) : T.S (k + 1) v = ε • G.c (T.S k v) := by rw [add_comm, T.add, T.one]

/-- the span property moves to all windows -/
theorem span_all {D : ℤ → Finset V} (hε : ε ≠ 0) (hL : 0 < L) (hsub : ∀ t, D t ⊆ G.Fr t) (hdeck : ∀ (t : ℤ) (a : V), a ∈ D t → ε • G.c a ∈ D (t + L))
    (hdeck' : ∀ (t : ℤ) (a : V), a ∈ D (t + L) → ∃ b ∈ D t, a = ε • G.c b)
    (hvan : ∀ (s s' : ℤ) (a b : V), a ∈ D s → b ∈ D s' → s < s' → s' < s + L → G.B (G.X b) a = 0) (t0 : ℤ)
    (h0 : ∀ v : V, (∀ s : ℤ, t0 ≤ s → s < t0 + L → ∀ x ∈ D s, G.B (G.X x) v = 0) → v = 0) :
    ∀ (t : ℤ) (v : V), (∀ s : ℤ, t ≤ s → s < t + L → ∀ x ∈ D s, G.B (G.X x) v = 0) → v = 0 := by
  classical
  have up : ∀ t : ℤ, (∀ v : V, (∀ s : ℤ, t ≤ s → s < t + L → ∀ x ∈ D s, G.B (G.X x) v = 0) → v = 0) →
      (∀ v : V, (∀ s : ℤ, t + 1 ≤ s → s < t + 1 + L → ∀ x ∈ D s, G.B (G.X x) v = 0) → v = 0) := by
    intro t ih v hv
    have hc0 : ∀ x ∈ D t, G.B (G.c (G.X x)) v = 0 := fun x hx => by
      have := hv (t + L) (by omega) (by omega) _ (hdeck _ _ hx)
      rw [Xdeck] at this; exact (mul_eq_zero.mp this).resolve_left hε
    have hw : G.pc D t v = 0 := by
      refine ih _ fun s h1 h2 x hx => ?_
      rcases eq_or_lt_of_le h1 with rfl | h3
      · rw [X_pc hsub (hsub _ hx), ite_eq_left hx]
      · rw [pc_apply, map_sub, hv s (by omega) (by omega) x hx, map_sum, Finset.sum_eq_zero, sub_zero]
        intro α hα; rw [map_smul, hvan _ _ _ _ hα hx h3 h2, smul_zero]
    rw [pc_apply, sub_eq_zero] at hw
    have hz : ∀ x ∈ D t, G.B (G.X x) v = 0 := fun x hx => by
      have h1 := cX_sum (hsub t) (hsub _ hx) (fun x => G.B (G.X x) v)
      rw [← hw, hc0 x hx, ite_eq_left hx] at h1
      linarith
    rw [hw]; exact Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_smul]
  have down : ∀ t : ℤ, (∀ v : V, (∀ s : ℤ, t + 1 ≤ s → s < t + 1 + L → ∀ x ∈ D s, G.B (G.X x) v = 0) → v = 0) →
      (∀ v : V, (∀ s : ℤ, t ≤ s → s < t + L → ∀ x ∈ D s, G.B (G.X x) v = 0) → v = 0) := by
    intro t ih v hv
    have hc0 : ∀ x ∈ D t, G.B (G.X x) v = 0 := fun x hx => hv t le_rfl (by omega) x hx
    have hw : G.pd D t v = 0 := by
      refine ih _ fun s h1 h2 x hx => ?_
      rcases eq_or_lt_of_le (show s ≤ t + L by omega) with rfl | h3
      · obtain ⟨y, hy, rfl⟩ := hdeck' _ _ hx
        rw [Xdeck, cX_pd hsub (hsub _ hy), ite_eq_left hy, mul_zero]
      · rw [pd_apply, map_add, hv s (by omega) h3 x hx, map_sum, Finset.sum_eq_zero, add_zero]
        intro α hα; rw [map_smul, hvan _ _ _ _ hα hx (by omega) h3, smul_zero]
    rw [pd_apply] at hw
    have hz : ∀ x ∈ D t, G.B (G.c (G.X x)) v = 0 := fun x hx => by
      have h1 := X_sum (hsub t) (hsub _ hx) (fun x => G.B (G.c (G.X x)) v)
      have h2 := congrArg (G.B (G.X x)) hw
      rw [map_add, map_zero, hc0 x hx, h1, ite_eq_left hx] at h2
      linarith
    rw [Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_smul], add_zero] at hw
    exact hw
  have all : ∀ n : ℤ, ∀ v : V, (∀ s : ℤ, t0 + n ≤ s → s < t0 + n + L → ∀ x ∈ D s, G.B (G.X x) v = 0) → v = 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => rw [add_zero]; exact h0
    | succ n ih => rw [← add_assoc]; exact up _ ih
    | pred n ih => exact down _ (by rwa [show t0 + (-(n : ℤ) - 1) + 1 = t0 + -n by ring])
  intro t; have := all (t - t0); rwa [add_sub_cancel] at this

/-- `N` with a complement: also invariant under the shift, and `b` is not a letter of `N`. -/
structure Cop (T : Tw G L ε) (N : ℤ → Finset V) (τ : ℤ) (b : V) : Prop extends Cof G L ε N τ b where
  deck : ∀ (t : ℤ) (a : V), a ∈ N t → ε • G.c a ∈ N (t + L)
  nb : b ∉ N τ

variable {N : ℤ → Finset V} {τ : ℤ} {b : V}

theorem c_inj' (T : Tw G L ε) (hε : ε ≠ 0) {u v : V} (h : ε • G.c u = ε • G.c v) : u = v := by
  rw [← T.one, ← T.one] at h; exact T.inj 1 h

theorem Cop.shift (hN : Cop T N τ b) (hε : ε ≠ 0) (k : ℤ) {t : ℤ} {a : V} (ha : a ∈ N t) : T.S k a ∈ N (t + k * L) := by
  induction k using Int.induction_on with
  | zero => rwa [T.zero, zero_mul, add_zero]
  | succ n ih => rw [T.succ, show t + ((n : ℤ) + 1) * L = t + n * L + L by ring]; exact hN.deck _ _ ih
  | pred n ih =>
    obtain ⟨e, he, h1⟩ := hN.deck' (t + (-(n : ℤ) - 1) * L) (T.S (-(n : ℤ)) a) (by rwa [show t + (-(n : ℤ) - 1) * L + L = t + -(n : ℤ) * L by ring])
    rw [show -(n : ℤ) = (-(n : ℤ) - 1) + 1 by ring, T.succ] at h1
    rwa [c_inj' T hε h1]

/-- the other half of the compatibility of `b` and `N` -/
theorem Cop.cb' (hN : Cop T N τ b) (hε : ε ≠ 0) {s : ℤ} {e : V} (h1 : τ - L < s) (h2 : s < τ) (he : e ∈ N s) : G.B (G.X b) e = 0 := by
  have := hN.cb (s + L) (by omega) (by omega) _ (hN.deck _ _ he)
  rw [Xdeck, G.euler'] at this
  have := (mul_eq_zero.mp this).resolve_left hε
  linarith

open Classical in
/-- the lifts of the m-cluster `N + b` -/
noncomputable def Dn (T : Tw G L ε) (N : ℤ → Finset V) (τ : ℤ) (b : V) (t : ℤ) : Finset V :=
  N t ∪ (if (t - τ) % L = 0 then {T.S ((t - τ) / L) b} else ∅)

theorem mem_Dn (hL : 0 < L) {t : ℤ} {v : V} : v ∈ Dn T N τ b t ↔ v ∈ N t ∨ ∃ k : ℤ, t = τ + k * L ∧ v = T.S k b := by
  classical
  rw [Dn, mem_union]
  refine or_congr_right ?_
  constructor
  · intro h
    split_ifs at h with h1
    · rw [mem_singleton] at h
      refine ⟨(t - τ) / L, ?_, h⟩
      have := Int.emod_add_mul_ediv (t - τ) L; rw [h1, mul_comm] at this; linarith
    · exact absurd h (notMem_empty _)
  · rintro ⟨k, rfl, rfl⟩
    rw [add_sub_cancel_left, Int.mul_emod_left, ite_eq_left rfl, Int.mul_ediv_cancel _ hL.ne', mem_singleton]

theorem Cop.clu (hN : Cop T N τ b) (hε : ε ≠ 0) (hL : 0 < L) : MClu G L ε (Dn T N τ b) := by
  have mem := fun {t v} => mem_Dn (T := T) (N := N) (τ := τ) (b := b) (t := t) (v := v) hL
  have hsub : ∀ t, Dn T N τ b t ⊆ G.Fr t := by
    intro t v hv
    rcases mem.mp hv with h | ⟨k, rfl, rfl⟩
    · exact hN.sub _ h
    · exact T.mem hN.fr k
  have hdeck : ∀ (t : ℤ) (a : V), a ∈ Dn T N τ b t → ε • G.c a ∈ Dn T N τ b (t + L) := by
    intro t v hv
    rcases mem.mp hv with h | ⟨k, rfl, rfl⟩
    · exact mem.mpr (Or.inl (hN.deck _ _ h))
    · exact mem.mpr (Or.inr ⟨k + 1, by ring, (T.succ _ _).symm⟩)
  have hdeck' : ∀ (t : ℤ) (a : V), a ∈ Dn T N τ b (t + L) → ∃ e ∈ Dn T N τ b t, a = ε • G.c e := by
    intro t v hv
    rcases mem.mp hv with h | ⟨k, hk, rfl⟩
    · obtain ⟨e, he, rfl⟩ := hN.deck' _ _ h
      exact ⟨e, mem.mpr (Or.inl he), rfl⟩
    · exact ⟨T.S (k - 1) b, mem.mpr (Or.inr ⟨k - 1, by linarith, rfl⟩), by rw [← T.succ, sub_add_cancel]⟩
  have hvan : ∀ (s s' : ℤ) (a e : V), a ∈ Dn T N τ b s → e ∈ Dn T N τ b s' → s < s' → s' < s + L → G.B (G.X e) a = 0 := by
    intro s s' a e ha he h1 h2
    rcases mem.mp ha with ha | ⟨k, rfl, rfl⟩ <;> rcases mem.mp he with he | ⟨k', rfl, rfl⟩
    · exact hN.van _ _ _ _ ha he h1 h2
    · have h3 := hN.shift hε (-k') ha
      have h4 := hN.cb' hε (s := s + -k' * L) (by linarith) (by linarith) h3
      rw [← T.isoX k', ← T.add, add_neg_cancel, T.zero] at h4; exact h4
    · have h3 := hN.shift hε (-k) he
      have h4 := hN.cb (s' + -k * L) (by linarith) (by linarith) _ h3
      rw [← T.isoX k, ← T.add, add_neg_cancel, T.zero] at h4; exact h4
    · exfalso
      have h3 : k * L < k' * L := by linarith
      have h4 : k' * L < (k + 1) * L := by rw [add_mul]; linarith
      have := lt_of_mul_lt_mul_right h3 hL.le
      have := lt_of_mul_lt_mul_right h4 hL.le
      omega
  refine ⟨hsub, hdeck, hdeck', hvan, span_all hε hL hsub hdeck hdeck' hvan τ fun v hv => ?_⟩
  obtain ⟨ψ, hψ⟩ := hN.line τ
  have hb0 : ψ b ≠ 0 := fun h => ne_zero_of_mem hN.fr (hψ b hN.cb h)
  have h1 : v - (ψ v / ψ b) • b = 0 := by
    refine hψ _ (fun s h1 h2 e he => ?_) ?_
    · rw [map_sub, map_smul, hN.cb s h1 h2 e he, hv s h1 h2 e (mem.mpr (Or.inl he)), smul_zero, sub_zero]
    · rw [map_sub, map_smul, smul_eq_mul]; field_simp; ring
  have h2 := hv τ le_rfl (by omega) b (mem.mpr (Or.inr ⟨0, by ring, (T.zero _).symm⟩))
  rw [sub_eq_zero] at h1
  rw [h1, map_smul, G.wt_self hN.fr, smul_eq_mul, mul_one] at h2
  rw [h1, h2, zero_smul]

/-- `b'` at the time `τ'` is the next complement after `b` at the time `τ`. -/
structure Nxt (G : Gal V) (L : ℤ) (N : ℤ → Finset V) (τ : ℤ) (b : V) (τ' : ℤ) (b' : V) : Prop where
  lt : τ < τ'
  le : τ' ≤ τ + G.h
  ex : ∃ c : ℤ → V → ℝ, (∀ m e, 0 ≤ c m e) ∧ b + b' = ∑ s ∈ Finset.Ioo τ τ', ∑ e ∈ N s, c s e • e
  gap : ∀ (s : ℤ) (x : V), τ ≤ s → s < τ' → x ∈ G.Fr s → (∀ s', s ≤ s' → s' < s + L → ∀ e ∈ N s', G.B (G.X e) x = 0) → s = τ ∧ x = b

theorem Cop.next (hcov : Cov G) (hN : Cop T N τ b) (hL : 2 * (G.h : ℤ) + 2 ≤ L) : ∃ τ' b', Cop T N τ' b' ∧ Nxt G L N τ b τ' b' := by
  classical
  obtain ⟨n, b1, h1, h2, ⟨c, hc, h3⟩, h4, h5, h6⟩ := hN.toCof.next hcov hL hN.nb
  refine ⟨τ + 1 + n, b1, ⟨⟨hN.sub, hN.deck', hN.van, hN.line, h2, h4⟩, hN.deck, h5⟩, ⟨by omega, by omega, ?_, h6⟩⟩
  refine ⟨fun s e => c (s - τ - 1).toNat e, fun _ _ => hc _ _, ?_⟩
  rw [h3]
  refine Finset.sum_bij (fun (m : ℕ) _ => τ + 1 + (m : ℤ)) (fun m hm => ?_) (fun m _ m' _ h => ?_) (fun s hs => ?_) (fun m _ => ?_)
  · rw [mem_range] at hm; rw [Finset.mem_Ioo]; constructor <;> omega
  · omega
  · rw [Finset.mem_Ioo] at hs; exact ⟨(s - τ - 1).toNat, by rw [mem_range]; omega, by omega⟩
  · refine Finset.sum_congr rfl fun e _ => ?_
    beta_reduce; rw [show (τ + 1 + (m : ℤ) - τ - 1).toNat = m by omega]

theorem Cop.shiftb (hN : Cop T N τ b) (hε : ε ≠ 0) (k : ℤ) : Cop T N (τ + k * L) (T.S k b) := by
  refine ⟨⟨hN.sub, hN.deck', hN.van, hN.line, T.mem hN.fr k, fun s h1 h2 e he => ?_⟩, hN.deck, fun h => ?_⟩
  · have h3 := hN.shift hε (-k) he
    have h4 := hN.cb (s + -k * L) (by linarith) (by linarith) _ h3
    rw [← T.isoX k, ← T.add, add_neg_cancel, T.zero] at h4; exact h4
  · have h3 := hN.shift hε (-k) h
    rw [← T.add, neg_add_cancel, T.zero, show τ + k * L + -k * L = τ by ring] at h3
    exact hN.nb h3

/-- the previous complement -/
theorem Cop.prev (hcov : Cov G) (hε : ε ≠ 0) (hN : Cop T N τ b) (hL : 2 * (G.h : ℤ) + 2 ≤ L) : ∃ τ' b', Cop T N τ' b' ∧ Nxt G L N τ' b' τ b := by
  have h2h := G.two_le
  have key : ∀ n : ℕ, ∀ (σ : ℤ) (x : V), Cop T N σ x → σ < τ → τ - σ ≤ n → ∃ τ' b', Cop T N τ' b' ∧ Nxt G L N τ' b' τ b := by
    intro n
    induction n with
    | zero => intro σ x _ h1 h2; push_cast at h2; omega
    | succ n ih =>
      intro σ x hx h1 h2
      obtain ⟨σ', x', h3, h4⟩ := hx.next hcov hL
      rcases lt_trichotomy σ' τ with h5 | h5 | h5
      · exact ih σ' x' h3 h5 (by have := h4.lt; push_cast at h2; omega)
      · subst h5
        have : x' = b := h3.eq (t := σ') le_rfl (by omega) h3.fr le_rfl (by omega) hN.fr h3.cb hN.cb
        subst this; exact ⟨σ, x, hx, h4⟩
      · have := (h4.gap τ b h1.le h5 hN.fr hN.cb).1; omega
  have h1 := hN.shiftb hε (-1)
  exact key L.toNat _ _ h1 (by omega) (by omega)

variable {C : ℤ → Finset V} {τ' : ℤ} {b' : V}

/-- the pairing of two neighbours is `-1` -/
theorem Nxt.pair (hN : Cop T N τ b) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (h : Nxt G L N τ b τ' b') : G.B (G.X b') b = -1 := by
  obtain ⟨c, _, h1⟩ := h.ex
  have h2 : b' = -b + ∑ s ∈ Finset.Ioo τ τ', ∑ e ∈ N s, c s e • e := by rw [← h1]; abel
  have hlt := h.lt; have hle := h.le
  rw [h2, map_add, map_neg, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, G.wt_self hN.fr, map_sum, map_sum, LinearMap.sum_apply,
    Finset.sum_eq_zero, add_zero]
  intro s hs
  rw [Finset.mem_Ioo] at hs
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun e he => ?_
  have h3 : G.X (c s e • e) = c s e • G.X e := map_smul _ _ _
  have h4 : G.B (c s e • G.X e) = c s e • G.B (G.X e) := map_smul _ _ _
  rw [h3, h4, LinearMap.smul_apply, hN.cb s (by omega) (by omega) e he, smul_zero]

/-- The run of a letter `a` of `C` through the letters of `D`: a functional that vanishes on all letters but `b` reads the coefficient of `b`. -/
theorem run_read {D : ℤ → Finset V} (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hD : MClu G L ε D) (hl : Lnk G L C D) {s : ℤ} {a : V}
    (ha : a ∈ C s) (haD : a ∉ D s) (ψ : V →ₗ[ℝ] ℝ) {σ : ℤ} {x : V} (hx : x ∈ D σ) {j : ℕ} (hj : s + 1 + j = σ) (hjh : j + 1 ≤ G.h)
    (h0 : ∀ s', s < s' → s' ≤ s + G.h → ∀ e ∈ D s', (s' = σ ∧ e = x) ∨ ψ e = 0) :
    ψ a = G.B (G.c (G.X x)) (Fw G D (s + 1) j (-a)) * ψ x := by
  classical
  have h2h := G.two_le
  have key : ∀ n : ℕ, n ≤ G.h → ψ (Fw G D (s + 1) n (-a)) = -ψ a + if j < n then G.B (G.c (G.X x)) (Fw G D (s + 1) j (-a)) * ψ x else 0 := by
    intro n
    induction n with
    | zero => intro _; rw [Fw, LinearMap.id_apply, map_neg, ite_eq_right (by omega), add_zero]
    | succ n ih =>
      intro hn
      rw [Fw_succ, pd_apply, map_add, ih (by omega), map_sum]
      by_cases hjn : j = n
      · subst hjn
        rw [ite_eq_right (lt_irrefl _), add_zero, ite_eq_left (Nat.lt_succ_self _), hj, Finset.sum_eq_single x]
        · rw [map_smul, smul_eq_mul]
        · intro e he hne
          rcases h0 σ (by omega) (by omega) e he with h | h
          · exact absurd h.2 hne
          · rw [map_smul, h, smul_zero]
        · intro h; exact absurd hx h
      · rw [Finset.sum_eq_zero, add_zero]
        · congr 1
          by_cases h : j < n
          · rw [ite_eq_left h, ite_eq_left (by omega)]
          · rw [ite_eq_right h, ite_eq_right (by omega)]
        · intro e he
          rcases h0 (s + 1 + n) (by omega) (by omega) e he with h | h
          · omega
          · rw [map_smul, h, smul_zero]
  have := key G.h le_rfl
  rw [Fw_nil hε hL hC hD hl ha haD le_rfl, map_zero, ite_eq_left (by omega)] at this
  linarith

end MGAL

open Finset

namespace MGAL

open SGAL SGAL.Gal

set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V}

variable {L : ℤ} {ε : ℝ} {T : Tw G L ε} {C N : ℤ → Finset V} {τ τ' : ℤ} {b b' : V}

theorem MClu.shift (T : Tw G L ε) (hC : MClu G L ε C) (hε : ε ≠ 0) (k : ℤ) {t : ℤ} {a : V} (ha : a ∈ C t) : T.S k a ∈ C (t + k * L) := by
  induction k using Int.induction_on with
  | zero => rwa [T.zero, zero_mul, add_zero]
  | succ n ih => rw [T.succ, show t + ((n : ℤ) + 1) * L = t + n * L + L by ring]; exact hC.deck _ _ ih
  | pred n ih =>
    obtain ⟨e, he, h1⟩ := hC.deck' (t + (-(n : ℤ) - 1) * L) (T.S (-(n : ℤ)) a) (by rwa [show t + (-(n : ℤ) - 1) * L + L = t + -(n : ℤ) * L by ring])
    rw [show -(n : ℤ) = (-(n : ℤ) - 1) + 1 by ring, T.succ] at h1
    rwa [c_inj' T hε h1]

/-- the row of `b` is nonnegative -/
def Pos (G : Gal V) (L : ℤ) (C D : ℤ → Finset V) (τ : ℤ) (b : V) : Prop :=
  ∀ (s : ℤ) (j : ℕ), τ - L ≤ s → s + 1 + j = τ → ∀ a ∈ C s, a ∉ D s → 0 ≤ G.B (G.c (G.X b)) (Fw G D (s + 1) j (-a))

/-- the row of `b` is nonpositive -/
def Neg (G : Gal V) (L : ℤ) (C D : ℤ → Finset V) (τ : ℤ) (b : V) : Prop :=
  b ∉ C τ ∧ ∀ (s : ℤ) (j : ℕ), τ - L ≤ s → s + 1 + j = τ → ∀ a ∈ C s, a ∉ D s → G.B (G.c (G.X b)) (Fw G D (s + 1) j (-a)) ≤ 0

theorem k_zero (hL : 0 < L) {x k : ℤ} (h1 : x - L < x + k * L) (h2 : x + k * L < x + L) : k = 0 := by
  have h3 : k * L < 1 * L := by linarith
  have h4 : -1 * L < k * L := by linarith
  have := lt_of_mul_lt_mul_right h3 hL.le
  have := lt_of_mul_lt_mul_right h4 hL.le
  omega

/-- To prove the linking rule for `N + b'` it is enough to treat the lift `b'` at the time `τ'`. -/
theorem lnk_of (hε : ε ≠ 0) (hL : 0 < L) (hC : MClu G L ε C) (hN : Cop T N τ b) (hl : Lnk G L C (Dn T N τ b))
    (h : ∀ (s : ℤ) (a : V), a ∈ C s → s + G.h + 1 ≤ τ' → τ' < s + L → G.B (G.X b') a = 0) : Lnk G L C (Dn T N τ' b') := by
  intro s s' a x ha hx h1 h2
  rcases (mem_Dn hL).mp hx with hx | ⟨k, rfl, rfl⟩
  · exact hl _ _ _ _ ha ((mem_Dn hL).mpr (Or.inl hx)) h1 h2
  · have h3 := hC.shift T hε (-k) ha
    have h4 := h _ _ h3 (by linarith) (by linarith)
    rw [← T.isoX k, ← T.add, add_neg_cancel, T.zero] at h4; exact h4

theorem Nxt.weight (hx : Nxt G L N τ b τ' b') (a : V) (h1 : ∀ s, τ < s → s < τ' → ∀ e ∈ N s, G.B (G.X e) a = 0) :
    G.B (G.X b') a = -G.B (G.X b) a := by
  obtain ⟨c, _, h2⟩ := hx.ex
  have h3 : G.B (G.X (b + b')) a = 0 := by
    rw [h2, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.mem_Ioo] at hs
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun e he => ?_
    have h3 : G.X (c s e • e) = c s e • G.X e := map_smul _ _ _
    have h4 : G.B (c s e • G.X e) = c s e • G.B (G.X e) := map_smul _ _ _
    rw [h3, h4, LinearMap.smul_apply, h1 s hs.1 hs.2 e he, smul_zero]
  rw [map_add, map_add, LinearMap.add_apply] at h3; linarith

/-- FORWARD: if the row of `b` is nonnegative, then the next complement keeps the linking rule. -/
theorem fwd (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hN : Cop T N τ b) (hN' : Cop T N τ' b') (hl : Lnk G L C (Dn T N τ b))
    (hx : Nxt G L N τ b τ' b') (hp : Pos G L C (Dn T N τ b) τ b) : Lnk G L C (Dn T N τ' b') := by
  classical
  have h2h := G.two_le
  have hL0 : 0 < L := by omega
  have hD := hN.clu hε hL0
  have hlt := hx.lt; have hle := hx.le
  have hbD : b ∈ Dn T N τ b τ := (mem_Dn hL0).mpr (Or.inr ⟨0, by ring, (T.zero _).symm⟩)
  have hND : ∀ {s e}, e ∈ N s → e ∈ Dn T N τ b s := fun h => (mem_Dn hL0).mpr (Or.inl h)
  refine lnk_of hε hL0 hC hN hl fun s a ha h1 h2 => ?_
  rcases lt_or_ge s (τ - G.h) with h3 | h3
  · rw [hx.weight a fun s' h4 h5 e he => hl _ _ _ _ ha (hND he) (by omega) (by omega), hl _ _ _ _ ha hbD (by omega) (by omega), neg_zero]
  · by_cases haD : a ∈ Dn T N τ b s
    · rcases (mem_Dn hL0).mp haD with h4 | ⟨k, h4, _⟩
      · exact hN'.cb' hε (by omega) (by omega) h4
      · have := k_zero hL0 (x := τ) (k := k) (by omega) (by omega)
        subst this; omega
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, s + 1 + j = τ := ⟨(τ - s - 1).toNat, by omega⟩
      have h5 := run_read hε hL hC hD hl ha haD (G.B (G.X b')) hbD hj (by omega) fun s' h6 h7 e he => by
        rcases (mem_Dn hL0).mp he with h8 | ⟨k, h8, h9⟩
        · exact Or.inr (hN'.cb' hε (by omega) (by omega) h8)
        · have := k_zero hL0 (x := τ) (k := k) (by omega) (by omega)
          subst this; exact Or.inl ⟨by rw [h8]; ring, by rw [h9, T.zero]⟩
      rw [hx.pair hN hL] at h5
      have h6 := hp s j (by omega) hj a ha haD
      have h7 : -a ∈ G.Fr (s + G.h) := G.neg_mem.mpr (by rw [neg_neg]; exact hC.sub _ ha)
      have h8 := G.wt_nonpos hN'.fr (by omega) (by omega) h7
      rw [map_neg] at h8; linarith

/-- the run of a letter of `C`, no letter of `D` seen by `ψ` -/
theorem run_zero {D : ℤ → Finset V} (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hD : MClu G L ε D) (hl : Lnk G L C D) {s : ℤ} {a : V}
    (ha : a ∈ C s) (haD : a ∉ D s) (ψ : V →ₗ[ℝ] ℝ) (h0 : ∀ s', s < s' → s' ≤ s + G.h → ∀ e ∈ D s', ψ e = 0) : ψ a = 0 := by
  classical
  have key : ∀ n : ℕ, n ≤ G.h → ψ (Fw G D (s + 1) n (-a)) = -ψ a := by
    intro n
    induction n with
    | zero => intro _; rw [Fw, LinearMap.id_apply, map_neg]
    | succ n ih =>
      intro hn
      rw [Fw_succ, pd_apply, map_add, ih (by omega), map_sum, Finset.sum_eq_zero, add_zero]
      intro e he; rw [map_smul, h0 _ (by omega) (by omega) e he, smul_zero]
  have := key G.h le_rfl
  rw [Fw_nil hε hL hC hD hl ha haD le_rfl, map_zero] at this
  linarith

/-- BACKWARD: if the row of `b` is nonpositive, then the previous complement keeps the linking rule. -/
theorem bwd (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hN : Cop T N τ b) (hN' : Cop T N τ' b') (hl : Lnk G L C (Dn T N τ b))
    (hx : Nxt G L N τ' b' τ b) (hp : Neg G L C (Dn T N τ b) τ b) : Lnk G L C (Dn T N τ' b') := by
  classical
  have h2h := G.two_le
  have hL0 : 0 < L := by omega
  have hD := hN.clu hε hL0
  have hlt := hx.lt; have hle := hx.le
  have hbD : b ∈ Dn T N τ b τ := (mem_Dn hL0).mpr (Or.inr ⟨0, by ring, (T.zero _).symm⟩)
  have hND : ∀ {s e}, e ∈ N s → e ∈ Dn T N τ b s := fun h => (mem_Dn hL0).mpr (Or.inl h)
  refine lnk_of hε hL0 hC hN hl fun s a ha h1 h2 => ?_
  rcases lt_or_ge τ (s + L) with h3 | h3
  · have h4 := hx.weight a fun s' h4 h5 e he => hl _ _ _ _ ha (hND he) (by omega) (by omega)
    rw [hl _ _ _ _ ha hbD (by omega) (by omega)] at h4; linarith
  · set a1 := ε • G.c a with ha1
    have hm := hC.deck _ _ ha
    rw [← ha1] at hm
    have h4 : G.B (G.X a1) b' = 0 → G.B (G.X b') a = 0 := by
      intro h; rw [ha1, Xdeck, G.euler'] at h
      have := (mul_eq_zero.mp h).resolve_left hε; linarith
    apply h4
    have hψ : ∀ v, (-G.B (G.c (G.X b'))) v = G.B (G.X v) b' := fun v => by rw [LinearMap.neg_apply, G.euler', neg_neg]
    have hzN : ∀ s', s + L < s' → s' ≤ s + L + G.h → ∀ e ∈ N s', (-G.B (G.c (G.X b'))) e = 0 := fun s' h5 h6 e he => by
      rw [hψ]; exact hN'.cb _ (by omega) (by omega) e he
    by_cases haD : a1 ∈ Dn T N τ b (s + L)
    · rcases (mem_Dn hL0).mp haD with h5 | ⟨k, h5, h6⟩
      · exact hN'.cb _ (by omega) (by omega) a1 h5
      · have := k_zero hL0 (x := τ) (k := k) (by omega) (by omega)
        subst this
        rw [T.zero] at h6
        exact absurd (by rw [← h6, show τ = s + L by linarith]; exact hm) hp.1
    · rcases eq_or_lt_of_le h3 with h5 | h5
      · rw [← hψ]
        refine run_zero hε hL hC hD hl hm haD _ fun s' h6 h7 e he => ?_
        rcases (mem_Dn hL0).mp he with h8 | ⟨k, h8, _⟩
        · exact hzN s' h6 h7 e h8
        · have := k_zero hL0 (x := τ) (k := k) (by omega) (by omega)
          subst this; omega
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, s + L + 1 + j = τ := ⟨(τ - (s + L) - 1).toNat, by omega⟩
        have h7 := run_read hε hL hC hD hl hm haD (-G.B (G.c (G.X b'))) hbD hj (by omega) fun s' h6 h7 e he => by
          rcases (mem_Dn hL0).mp he with h8 | ⟨k, h8, h9⟩
          · exact Or.inr (hzN s' h6 h7 e h8)
          · have := k_zero hL0 (x := τ) (k := k) (by omega) (by omega)
            subst this; exact Or.inl ⟨by rw [h8]; ring, by rw [h9, T.zero]⟩
        rw [hψ, hψ, hx.pair hN' hL] at h7
        have h8 := hp.2 (s + L) j (by omega) hj a1 hm haD
        have h9 := G.wt_nonpos (hC.sub _ hm) (by omega) (by omega) hN'.fr
        linarith

/-- EXISTENCE: one of the two neighbours of `b` keeps the linking rule. -/
theorem other (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hN : Cop T N τ b) (hl : Lnk G L C (Dn T N τ b)) :
    ∃ τ' b', Cop T N τ' b' ∧ Lnk G L C (Dn T N τ' b') ∧ (Nxt G L N τ b τ' b' ∨ Nxt G L N τ' b' τ b) := by
  have hL0 : 0 < L := by have := G.two_le; omega
  have hbD : b ∈ Dn T N τ b τ := (mem_Dn hL0).mpr (Or.inr ⟨0, by ring, (T.zero _).symm⟩)
  rcases coh hcov hε hL hC (hN.clu hε hL0) hl hbD with h | h
  · obtain ⟨τ', b', h1, h2⟩ := hN.next hcov hL
    exact ⟨τ', b', h1, fwd hε hL hC hN h1 hl h2 h, Or.inl h2⟩
  · obtain ⟨τ', b', h1, h2⟩ := hN.prev hcov hε hL
    exact ⟨τ', b', h1, bwd hε hL hC hN h1 hl h2 h, Or.inr h2⟩

/-- the pairing of a run with a complement `p` after its time -/
theorem run_const (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hN' : Cop T N τ' b') (hl : Lnk G L C (Dn T N τ' b')) {σ : ℤ} {p : V}
    (hp : Cop T N σ p) {s : ℤ} {a : V} (ha : a ∈ C s) (haD : a ∉ Dn T N τ' b' s) {j n0 : ℕ} (hj : s + 1 + j = τ') (hjh : j + 1 ≤ G.h) (h1 : σ ≤ s + 1 + n0)
    (h2 : s ≤ σ) (h3 : n0 ≤ j) : G.B (G.c (G.X p)) (Fw G (Dn T N τ' b') (s + 1) n0 (-a)) =
      G.B (G.c (G.X b')) (Fw G (Dn T N τ' b') (s + 1) j (-a)) * G.B (G.X b') p := by
  classical
  have h2h := G.two_le
  have hL0 : 0 < L := by omega
  have hD := hN'.clu hε hL0
  have hbD : b' ∈ Dn T N τ' b' τ' := (mem_Dn hL0).mpr (Or.inr ⟨0, by ring, (T.zero _).symm⟩)
  have key : ∀ n : ℕ, n0 ≤ n → n ≤ G.h → G.B (G.c (G.X p)) (Fw G (Dn T N τ' b') (s + 1) n (-a)) = G.B (G.c (G.X p)) (Fw G (Dn T N τ' b') (s + 1) n0 (-a)) +
      if j < n then G.B (G.c (G.X b')) (Fw G (Dn T N τ' b') (s + 1) j (-a)) * -G.B (G.X b') p else 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; rw [ite_eq_right (by omega), add_zero]
    | succ n hn ih =>
      intro hnh
      have hz : ∀ e ∈ Dn T N τ' b' (s + 1 + n), (s + 1 + n = τ' ∧ e = b') ∨ G.B (G.c (G.X p)) e = 0 := by
        intro e he
        rcases (mem_Dn hL0).mp he with h8 | ⟨k, h8, h9⟩
        · right; rw [G.euler', hp.cb _ (by omega) (by omega) e h8, neg_zero]
        · have := k_zero hL0 (x := τ') (k := k) (by omega) (by omega)
          subst this; exact Or.inl ⟨by rw [h8]; ring, by rw [h9, T.zero]⟩
      rw [Fw_succ, pd_apply, map_add, ih (by omega), map_sum]
      by_cases hjn : j = n
      · subst hjn
        rw [ite_eq_right (lt_irrefl _), add_zero, ite_eq_left (Nat.lt_succ_self _), Finset.sum_eq_single b']
        · rw [map_smul, smul_eq_mul, G.euler' b' p]
        · intro e he hne
          rcases hz e he with h | h
          · exact absurd h.2 hne
          · rw [map_smul, h, smul_zero]
        · intro h; rw [hj] at h; exact absurd hbD h
      · rw [Finset.sum_eq_zero, add_zero]
        · congr 1
          by_cases h : j < n
          · rw [ite_eq_left h, ite_eq_left (by omega)]
          · rw [ite_eq_right h, ite_eq_right (by omega)]
        · intro e he
          rcases hz e he with h | h
          · omega
          · rw [map_smul, h, smul_zero]
  have := key G.h (by omega) le_rfl
  rw [Fw_nil hε hL hC hD hl ha haD le_rfl, map_zero, ite_eq_left (by omega)] at this
  linarith

theorem Fw_congr {D D' : ℤ → Finset V} (s0 : ℤ) (v : V) : ∀ n : ℕ, (∀ s, s0 ≤ s → s < s0 + n → D s = D' s) → Fw G D s0 n v = Fw G D' s0 n v
  | 0, _ => rfl
  | n + 1, h => by
    rw [Fw_succ, Fw_succ, Fw_congr s0 v n fun s h1 h2 => h s h1 (by push_cast; omega), pd_apply, pd_apply, h (s0 + n) (by omega) (by push_cast; omega)]

/-- UNIQUENESS: two different complements with a common positive entry in their rows are not both linked with `C`. -/
theorem uniq (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hN : Cop T N τ b) (hN' : Cop T N τ' b')
    (hl' : Lnk G L C (Dn T N τ' b')) (hlt : τ < τ') {s : ℤ} {a : V} (ha : a ∈ C s) (hsτ : s ≤ τ) {j' : ℕ} (hj' : s + 1 + j' = τ')
    (hj'h : j' + 1 ≤ G.h) (haD' : a ∉ Dn T N τ' b' s) (hpos' : 0 < G.B (G.c (G.X b')) (Fw G (Dn T N τ' b') (s + 1) j' (-a)))
    (hpos : (s = τ ∧ a = b) ∨ ∃ j : ℕ, s + 1 + j = τ ∧ 0 < G.B (G.c (G.X b)) (Fw G (Dn T N τ b) (s + 1) j (-a))) : False := by
  classical
  have h2h := G.two_le
  have hL0 : 0 < L := by omega
  have hD' := hN'.clu hε hL0
  have h1 : 0 < G.B (G.X b') b := by
    rcases hpos with ⟨rfl, rfl⟩ | ⟨j, hj, h⟩
    · have h2 := run_const hε hL hC hN' hl' hN ha haD' hj' hj'h (n0 := 0) (by push_cast; omega) le_rfl (by omega)
      rw [Fw, LinearMap.id_apply, map_neg, G.euler', neg_neg, G.wt_self hN.fr] at h2
      by_contra hcon
      nlinarith [mul_nonneg hpos'.le (neg_nonneg.mpr (not_lt.mp hcon))]
    · have h2 := run_const hε hL hC hN' hl' hN ha haD' hj' hj'h (n0 := j) (by omega) hsτ (by omega)
      have h3 : Fw G (Dn T N τ' b') (s + 1) j (-a) = Fw G (Dn T N τ b) (s + 1) j (-a) := by
        refine Fw_congr _ _ _ fun s' h4 h5 => ?_
        ext e
        rw [mem_Dn hL0, mem_Dn hL0]
        refine or_congr_right ⟨?_, ?_⟩
        · rintro ⟨k, h6, _⟩
          have := k_zero hL0 (x := τ') (k := k) (by omega) (by omega)
          subst this; omega
        · rintro ⟨k, h6, _⟩
          have := k_zero hL0 (x := τ) (k := k) (by omega) (by omega)
          subst this; omega
      rw [h3] at h2
      by_contra hcon
      nlinarith [mul_nonneg hpos'.le (neg_nonneg.mpr (not_lt.mp hcon))]
  obtain ⟨τ1, b1, hN1, hx⟩ := hN.next hcov hL
  have hx1 := hx.lt; have hx2 := hx.le
  rcases lt_trichotomy τ' τ1 with h2 | h2 | h2
  · have := (hx.gap τ' b' hlt.le h2 hN'.fr hN'.cb).1; omega
  · subst h2
    have : b' = b1 := hN'.eq (t := τ') le_rfl (by omega) hN'.fr le_rfl (by omega) hN1.fr hN'.cb hN1.cb
    subst this
    rw [hx.pair hN hL] at h1; linarith
  ·
    have h3 : G.B (G.X b') b1 = -G.B (G.X b') b := by
      obtain ⟨c, _, h4⟩ := hx.ex
      have h5 : G.B (G.X b') (b + b1) = 0 := by
        rw [h4, map_sum]
        refine Finset.sum_eq_zero fun s' hs' => ?_
        rw [Finset.mem_Ioo] at hs'
        rw [map_sum]
        exact Finset.sum_eq_zero fun e he => by rw [map_smul, hN'.cb' hε (by omega) (by omega) he, smul_zero]
      rw [map_add] at h5; linarith
    obtain ⟨j1, hj1⟩ : ∃ j1 : ℕ, s + 1 + j1 = τ1 := ⟨(τ1 - s - 1).toNat, by omega⟩
    have h4 := run_const hε hL hC hN' hl' hN1 ha haD' hj' hj'h (n0 := j1) (by omega) (by omega) (by omega)
    obtain ⟨P, hP, hP1⟩ := fam_run hcov hε hL hC hD' hl' s (j1 + 1)
    rw [show s + ((j1 + 1 : ℕ) : ℤ) = τ1 by push_cast; omega] at hP hP1
    have h5 := (hP1 s j1 le_rfl hj1 a ha haD').nonneg (G.B (G.c (G.X b1))) fun σ r hr => ?_
    · rw [h4, h3] at h5
      nlinarith [mul_pos hpos' h1]
    · obtain ⟨h6, h7, h8⟩ := hP.fr _ _ hr
      rcases eq_or_lt_of_le h7 with rfl | h9
      · have h10 := adm_mem hD' h6 (hP.adm _ _ hr)
        have hne : r ≠ b1 := by
          rintro rfl
          rcases (mem_Dn hL0).mp h10 with h11 | ⟨k, h11, _⟩
          · exact hN1.nb h11
          · have := k_zero hL0 (x := τ') (k := k) (by omega) (by omega)
            subst this; omega
        rw [G.euler', G.wt_orth h6 hN1.fr hne, neg_zero]
      · exact G.cwt_nonneg hN1.fr h9 (by omega) h6

end MGAL

open Finset

namespace MGAL

open SGAL SGAL.Gal

set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V}

variable {L : ℤ} {ε : ℝ} {T : Tw G L ε} {C N : ℤ → Finset V} {τ τ' : ℤ} {b b' : V}

/-- If no later letter is seen by `ψ`, then `ψ` is 0 on the run. -/
theorem run_late {D : ℤ → Finset V} (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hD : MClu G L ε D) (hl : Lnk G L C D) {s : ℤ} {a : V}
    (ha : a ∈ C s) (haD : a ∉ D s) (ψ : V →ₗ[ℝ] ℝ) (n0 : ℕ) (h0 : ∀ s', s + 1 + n0 ≤ s' → s' ≤ s + G.h → ∀ e ∈ D s', ψ e = 0) :
    ψ (Fw G D (s + 1) n0 (-a)) = 0 := by
  rcases Nat.lt_or_ge n0 G.h with h1 | h1
  · have key : ∀ n : ℕ, n0 ≤ n → n ≤ G.h → ψ (Fw G D (s + 1) n (-a)) = ψ (Fw G D (s + 1) n0 (-a)) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => intro _; rfl
      | succ n hn ih =>
        intro hnh
        rw [Fw_succ, pd_apply, map_add, ih (by omega), map_sum, Finset.sum_eq_zero, add_zero]
        intro e he; rw [map_smul, h0 _ (by omega) (by omega) e he, smul_zero]
    rw [← key G.h h1.le le_rfl, Fw_nil hε hL hC hD hl ha haD le_rfl, map_zero]
  · rw [Fw_nil hε hL hC hD hl ha haD h1, map_zero]

/-- The row of a letter `b ∉ C` is not zero. -/
theorem row_ne (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hN : Cop T N τ b) (hl : Lnk G L C (Dn T N τ b)) (hbC : b ∉ C τ) :
    ∃ (s : ℤ) (j : ℕ) (a : V), s + 1 + j = τ ∧ j + 1 ≤ G.h ∧ a ∈ C s ∧ a ∉ Dn T N τ b s ∧ G.B (G.c (G.X b)) (Fw G (Dn T N τ b) (s + 1) j (-a)) ≠ 0 := by
  classical
  have h2h := G.two_le
  have hL0 : 0 < L := by omega
  have hD := hN.clu hε hL0
  have hbD : b ∈ Dn T N τ b τ := (mem_Dn hL0).mpr (Or.inr ⟨0, by ring, (T.zero _).symm⟩)
  by_contra! hcon
  have H : Dat G L ε C (Dn T N τ b) := ⟨hcov, hε, hL, hC, hD, hl⟩
  have hn : τ - G.h + (G.h : ℕ) = τ := by ring
  have hz : ∀ s, τ - G.h ≤ s → s < τ → ∀ a ∈ C s, -G.B (G.c (G.X b)) (Fw G (Dn T N τ b) (τ - G.h) G.h a) = 0 := by
    intro s h1 h2 a ha
    by_cases haD : a ∈ Dn T N τ b s
    · rw [read_D hD hn hbD haD h1 (by omega) (by omega), ite_eq_right (by omega)]
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, s + 1 + j = τ := ⟨(τ - s - 1).toNat, by omega⟩
      rw [(read_C hC hD hl hn hbD ha haD h1 (by omega) (by omega)).1 j hj]
      exact hcon s j a hj (by omega) ha haD
  have key : ∀ j : ℕ, j ≤ G.h → -G.B (G.c (G.X b)) (Fw G (Dn T N τ b) (τ - G.h) G.h (G.Qb C j (τ - j) b)) = 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Qb, LinearMap.id_apply, read_D hD hn hbD hbD (by omega) (by omega) (by omega), ite_eq_left ⟨rfl, rfl⟩]
    | succ j ih =>
      intro hj
      rw [Qb, LinearMap.comp_apply, show τ - ((j + 1 : ℕ) : ℤ) + 1 = τ - j by push_cast; ring, pc_apply, map_sub, map_sub, neg_sub, map_sum, map_sum,
        Finset.sum_eq_zero, zero_sub]
      · exact ih (by omega)
      · intro a ha
        have := hz _ (by push_cast; omega) (by push_cast; omega) a ha
        rw [map_smul, map_smul, neg_eq_zero.mp this, smul_zero]
  have h1 := key G.h le_rfl
  rw [Qb_nil H (t := τ - G.h) (b := b) (by rwa [sub_add_cancel]) (by rwa [sub_add_cancel]), map_zero, map_zero, neg_zero] at h1
  exact zero_ne_one h1

theorem pd_S {D : ℤ → Finset V} (hε : ε ≠ 0) (hD : MClu G L ε D) (k t : ℤ) (v : V) : G.pd D (t + k * L) (T.S k v) = T.S k (G.pd D t v) := by
  classical
  rw [pd_apply, pd_apply, map_add, map_sum]
  congr 1
  symm
  refine Finset.sum_bij (fun e _ => T.S k e) (fun e he => hD.shift T hε k he) (fun e _ e' _ h => T.inj k h) (fun x hx => ?_) (fun e _ => ?_)
  · refine ⟨T.S (-k) x, ?_, ?_⟩
    · have := hD.shift T hε (-k) hx; rwa [show t + k * L + -k * L = t by ring] at this
    · rw [← T.add, add_neg_cancel, T.zero]
  · rw [map_smul, G.euler', G.euler', T.isoX]

theorem Fw_S {D : ℤ → Finset V} (hε : ε ≠ 0) (hD : MClu G L ε D) (k s0 : ℤ) (v : V) : ∀ n : ℕ, Fw G D (s0 + k * L) n (T.S k v) = T.S k (Fw G D s0 n v)
  | 0 => rfl
  | n + 1 => by rw [Fw_succ, Fw_succ, Fw_S hε hD k s0 v n, show s0 + k * L + (n : ℤ) = s0 + n + k * L by ring, pd_S hε hD]

theorem Pos.shift {D : ℤ → Finset V} (hε : ε ≠ 0) (hC : MClu G L ε C) (hD : MClu G L ε D) (h : Pos G L C D τ b) (k : ℤ) : Pos G L C D (τ + k * L) (T.S k b) := by
  intro s j h1 h2 a ha haD
  have h3 := hC.shift T hε (-k) ha
  have h4 : T.S (-k) a ∉ D (s + -k * L) := fun h => haD (by
    have := hD.shift T hε k h
    rwa [← T.add, add_neg_cancel, T.zero, show s + -k * L + k * L = s by ring] at this)
  have h5 := h (s + -k * L) j (by linarith) (by linarith) _ h3 h4
  have h6 := Fw_S (T := T) hε hD k (s + -k * L + 1) (-(T.S (-k) a)) j
  rw [map_neg, ← T.add, add_neg_cancel, T.zero, show s + -k * L + 1 + k * L = s + 1 by ring] at h6
  rw [h6, G.euler', T.isoX, ← G.euler']; exact h5

theorem Dn_shift (hL : 0 < L) (k : ℤ) : Dn T N (τ + k * L) (T.S k b) = Dn T N τ b := by
  funext t; ext v
  rw [mem_Dn hL, mem_Dn hL]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨k', h1, h2⟩; exact ⟨k' + k, by rw [h1]; ring, by rw [h2, T.add]⟩
  · rintro ⟨k', h1, h2⟩; exact ⟨k' - k, by rw [h1]; ring, by rw [h2, ← T.add, sub_add_cancel]⟩

/-- the pairing of two complements is `1` or `-1` -/
theorem pair_unit (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hN' : Cop T N τ' b') : ∀ (n : ℕ) (σ : ℤ) (p : V), Cop T N σ p → σ < τ' → τ' - σ ≤ n → τ' < σ + L →
    G.B (G.X b') p = 1 ∨ G.B (G.X b') p = -1 := by
  have h2h := G.two_le
  intro n
  induction n with
  | zero => intro σ p _ h1 h2; push_cast at h2; omega
  | succ n ih =>
    intro σ p hp h1 h2 h3
    obtain ⟨σ1, p1, hp1, hx⟩ := hp.next hcov hL
    have hx1 := hx.lt; have hx2 := hx.le
    rcases lt_trichotomy τ' σ1 with h4 | h4 | h4
    · have := (hx.gap τ' b' h1.le h4 hN'.fr hN'.cb).1; omega
    · subst h4
      obtain rfl : b' = p1 := hN'.eq (t := τ') le_rfl (by omega) hN'.fr le_rfl (by omega) hp1.fr hN'.cb hp1.cb
      exact Or.inr (hx.pair hp hL)
    · obtain ⟨c, _, h5⟩ := hx.ex
      have h6 : G.B (G.X b') (p + p1) = 0 := by
        rw [h5, map_sum]
        refine Finset.sum_eq_zero fun s' hs' => ?_
        rw [Finset.mem_Ioo] at hs'
        rw [map_sum]
        exact Finset.sum_eq_zero fun e he => by rw [map_smul, hN'.cb' hε (by omega) (by omega) he, smul_zero]
      rw [map_add] at h6
      rcases ih σ1 p1 hp1 h4 (by push_cast at h2; omega) (by omega) with h7 | h7
      · right; linarith
      · left; linarith

/-- A witness of a positive entry of the row of `b`, against a second complement with a nonnegative row. -/
theorem uniq_wit (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hN : Cop T N τ b) (hN' : Cop T N τ' b')
    (hl : Lnk G L C (Dn T N τ b)) (hl' : Lnk G L C (Dn T N τ' b')) (hp' : Pos G L C (Dn T N τ' b') τ' b') {s : ℤ} {a : V} (ha : a ∈ C s) (haN : a ∉ N s)
    (h1 : s < τ') (h2 : τ' ≤ s + L) (haD' : a ∉ Dn T N τ' b' s) (h3 : s ≤ τ) (h4 : τ ≤ s + G.h)
    (hpos : (s = τ ∧ a = b) ∨ ∃ j : ℕ, s + 1 + j = τ ∧ a ∉ Dn T N τ b s ∧ 0 < G.B (G.c (G.X b)) (Fw G (Dn T N τ b) (s + 1) j (-a))) : τ' = τ ∧ b' = b := by
  classical
  have h2h := G.two_le
  have hL0 : 0 < L := by omega
  have hD := hN.clu hε hL0
  have hD' := hN'.clu hε hL0
  rcases lt_trichotomy τ' τ with h5 | h5 | h5
  · exfalso
    rcases hpos with ⟨h6, _⟩ | ⟨j, hj, haD, hpos⟩
    · omega
    obtain ⟨j', hj'⟩ : ∃ j' : ℕ, s + 1 + j' = τ' := ⟨(τ' - s - 1).toNat, by omega⟩
    have h7 := run_const hε hL hC hN hl hN' ha haD hj (by omega) (n0 := j') (by omega) h1.le (by omega)
    have h8 : Fw G (Dn T N τ b) (s + 1) j' (-a) = Fw G (Dn T N τ' b') (s + 1) j' (-a) := by
      refine Fw_congr _ _ _ fun s' h9 h10 => ?_
      ext e
      rw [mem_Dn hL0, mem_Dn hL0]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨k, h6, _⟩
        have := k_zero hL0 (x := τ) (k := k) (by omega) (by omega)
        subst this; omega
      · rintro ⟨k, h6, _⟩
        have := k_zero hL0 (x := τ') (k := k) (by omega) (by omega)
        subst this; omega
    rw [h8] at h7
    have h9 := hp' s j' (by omega) hj' a ha haD'
    rcases pair_unit hcov hε hL hN (τ - τ').toNat τ' b' hN' h5 (by omega) (by omega) with h10 | h10
    · refine uniq hcov hε hL hC hN' hN hl h5 ha h1.le hj (by omega) haD hpos (Or.inr ⟨j', hj', ?_⟩)
      rw [h7, h10, mul_one]; exact hpos
    · rw [h7, h10] at h9; linarith
  · subst h5
    exact ⟨rfl, hN'.eq (t := τ') le_rfl (by omega) hN'.fr le_rfl (by omega) hN.fr hN'.cb hN.cb⟩
  · exfalso
    obtain ⟨n0, hn0, hn1, hval⟩ : ∃ n0 : ℕ, τ ≤ s + 1 + n0 ∧ s + 1 + n0 ≤ τ' ∧ 0 < G.B (G.c (G.X b)) (Fw G (Dn T N τ' b') (s + 1) n0 (-a)) := by
      rcases hpos with ⟨rfl, rfl⟩ | ⟨j, hj, _, h⟩
      · refine ⟨0, by push_cast; omega, by push_cast; omega, ?_⟩
        rw [Fw, LinearMap.id_apply, map_neg, G.euler', neg_neg, G.wt_self hN.fr]; exact one_pos
      · refine ⟨j, by omega, by omega, ?_⟩
        have h8 : Fw G (Dn T N τ' b') (s + 1) j (-a) = Fw G (Dn T N τ b) (s + 1) j (-a) := by
          refine Fw_congr _ _ _ fun s' h9 h10 => ?_
          ext e
          rw [mem_Dn hL0, mem_Dn hL0]
          refine or_congr_right ⟨?_, ?_⟩
          · rintro ⟨k, h6, _⟩
            have := k_zero hL0 (x := τ') (k := k) (by omega) (by omega)
            subst this; omega
          · rintro ⟨k, h6, _⟩
            have := k_zero hL0 (x := τ) (k := k) (by omega) (by omega)
            subst this; omega
        rw [h8]; exact h
    rcases le_or_gt τ' (s + G.h) with h6 | h6
    · obtain ⟨j', hj'⟩ : ∃ j' : ℕ, s + 1 + j' = τ' := ⟨(τ' - s - 1).toNat, by omega⟩
      have h7 := run_const hε hL hC hN' hl' hN ha haD' hj' (by omega) (n0 := n0) hn0 h3 (by omega)
      have h9 := hp' s j' (by omega) hj' a ha haD'
      rcases eq_or_lt_of_le h9 with h10 | h10
      · rw [h7, ← h10, zero_mul] at hval; exact lt_irrefl _ hval
      · refine uniq hcov hε hL hC hN hN' hl' h5 ha h3 hj' (by omega) haD' h10 ?_
        rcases hpos with h | ⟨j, hj, _, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, hj, h⟩
    · have := run_late hε hL hC hD' hl' ha haD' (G.B (G.c (G.X b))) n0 fun s' h7 h8 e he => by
        rcases (mem_Dn hL0).mp he with h9 | ⟨k, h9, _⟩
        · rw [G.euler', hN.cb _ (by omega) (by omega) e h9, neg_zero]
        · have := k_zero hL0 (x := τ') (k := k) (by omega) (by omega)
          subst this; omega
      rw [this] at hval; exact lt_irrefl _ hval

/-- Two linked complements with nonnegative rows are lifts of one label. -/
theorem uniq_pos (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hN : Cop T N τ b) (hN' : Cop T N τ' b')
    (hl : Lnk G L C (Dn T N τ b)) (hl' : Lnk G L C (Dn T N τ' b')) (hp : Pos G L C (Dn T N τ b) τ b) (hp' : Pos G L C (Dn T N τ' b') τ' b') :
    ∃ k : ℤ, τ' = τ + k * L ∧ b' = T.S k b := by
  classical
  have h2h := G.two_le
  have hL0 : 0 < L := by omega
  have hD := hN.clu hε hL0
  have hD' := hN'.clu hε hL0
  obtain ⟨s, a, ha, haN, h3, h4, hpos⟩ : ∃ (s : ℤ) (a : V), a ∈ C s ∧ a ∉ N s ∧ s ≤ τ ∧ τ ≤ s + G.h ∧ ((s = τ ∧ a = b) ∨ ∃ j : ℕ, s + 1 + j = τ ∧
      a ∉ Dn T N τ b s ∧ 0 < G.B (G.c (G.X b)) (Fw G (Dn T N τ b) (s + 1) j (-a))) := by
    by_cases hbC : b ∈ C τ
    · exact ⟨τ, b, hbC, hN.nb, le_rfl, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨s, j, a, h1, h2, h3, h4, h5⟩ := row_ne hcov hε hL hC hN hl hbC
      exact ⟨s, a, h3, fun h => h4 ((mem_Dn hL0).mpr (Or.inl h)), by omega, by omega, Or.inr ⟨j, h1, h4, lt_of_le_of_ne (hp s j (by omega) h1 a h3 h4) (Ne.symm h5)⟩⟩
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, s < τ' + k * L ∧ τ' + k * L ≤ s + L := by
    refine ⟨-((τ' - s - 1) / L), ?_, ?_⟩
    · have h5 := Int.emod_nonneg (τ' - s - 1) hL0.ne'
      have h6 := Int.emod_add_mul_ediv (τ' - s - 1) L
      have h7 : -((τ' - s - 1) / L) * L = -(L * ((τ' - s - 1) / L)) := by ring
      rw [h7]; linarith
    · have h5 := Int.emod_lt_of_pos (τ' - s - 1) hL0
      have h6 := Int.emod_add_mul_ediv (τ' - s - 1) L
      have h7 : -((τ' - s - 1) / L) * L = -(L * ((τ' - s - 1) / L)) := by ring
      rw [h7]; linarith
  have hN2 := hN'.shiftb hε k
  have hDs := Dn_shift (T := T) (N := N) (τ := τ') (b := b') hL0 k
  have hp2 := hp'.shift (T := T) hε hC hD' k
  rw [← hDs] at hp2
  have hl2 := hl'
  rw [← hDs] at hl2
  by_cases haD' : a ∈ Dn T N (τ' + k * L) (T.S k b') s
  ·
    rcases (mem_Dn hL0).mp haD' with h5 | ⟨k', h5, h6⟩
    · exact absurd h5 haN
    · rcases hpos with ⟨rfl, rfl⟩ | ⟨j, hj, haD, hpos⟩
      · refine ⟨-(k' + k), by linarith, ?_⟩
        rw [h6, ← T.add, ← T.add]; rw [show -(k' + k) + k' + k = 0 by ring, T.zero]
      · exfalso
        have hN3 := hN'.shiftb hε (k' + k)
        have e1 : τ' + (k' + k) * L = s := by rw [h5]; ring
        have e2 : T.S (k' + k) b' = a := by rw [h6, T.add]
        rw [e1, e2] at hN3
        exact uniq hcov hε hL hC hN3 hN hl (by omega) ha le_rfl hj (by omega) haD hpos (Or.inl ⟨rfl, rfl⟩)
  · obtain ⟨h5, h6⟩ := uniq_wit hcov hε hL hC hN hN2 hl hl2 hp2 ha haN hk1 hk2 haD' h3 h4 hpos
    refine ⟨-k, by linarith, ?_⟩
    rw [← h6, ← T.add, neg_add_cancel, T.zero]

/-- The row of the previous complement is nonnegative if the row of `b` is nonpositive. -/
theorem prev_pos (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) {σ : ℤ} {p : V} (hN : Cop T N τ b) (hNp : Cop T N σ p)
    (hl : Lnk G L C (Dn T N τ b)) (hlp : Lnk G L C (Dn T N σ p)) (hx : Nxt G L N σ p τ b) (hn : Neg G L C (Dn T N τ b) τ b) : Pos G L C (Dn T N σ p) σ p := by
  classical
  have h2h := G.two_le
  have hL0 : 0 < L := by omega
  have hD := hN.clu hε hL0
  have hDp := hNp.clu hε hL0
  have hx1 := hx.lt; have hx2 := hx.le
  intro s j h1 h2 a ha haDp
  rcases Nat.lt_or_ge j G.h with h3 | h3
  · have haD : a ∉ Dn T N τ b s := by
      intro h
      rcases (mem_Dn hL0).mp h with h4 | ⟨k, h4, _⟩
      · exact haDp ((mem_Dn hL0).mpr (Or.inl h4))
      · have := k_zero hL0 (x := τ) (k := k) (by omega) (by omega)
        subst this; omega
    have h8 : Fw G (Dn T N σ p) (s + 1) j (-a) = Fw G (Dn T N τ b) (s + 1) j (-a) := by
      refine Fw_congr _ _ _ fun s' h9 h10 => ?_
      ext e
      rw [mem_Dn hL0, mem_Dn hL0]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨k, h6, _⟩
        have := k_zero hL0 (x := σ) (k := k) (by omega) (by omega)
        subst this; omega
      · rintro ⟨k, h6, _⟩
        have := k_zero hL0 (x := τ) (k := k) (by omega) (by omega)
        subst this; omega
    rw [h8]
    rcases le_or_gt τ (s + G.h) with h4 | h4
    · obtain ⟨j', hj'⟩ : ∃ j' : ℕ, s + 1 + j' = τ := ⟨(τ - s - 1).toNat, by omega⟩
      rw [run_const hε hL hC hN hl hNp ha haD hj' (by omega) (n0 := j) (by omega) (by omega) (by omega), hx.pair hNp hL]
      have := hn.2 s j' (by omega) hj' a ha haD
      linarith
    · refine (run_late hε hL hC hD hl ha haD (G.B (G.c (G.X p))) j fun s' h7 h8 e he => ?_).ge
      rcases (mem_Dn hL0).mp he with h9 | ⟨k, h9, _⟩
      · rw [G.euler', hNp.cb _ (by omega) (by omega) e h9, neg_zero]
      · have := k_zero hL0 (x := τ) (k := k) (by omega) (by omega)
        subst this; omega
  · rw [Fw_nil hε hL hC hDp hlp ha haDp h3, map_zero]

/-- Two linked complements with nonpositive rows are lifts of one label. -/
theorem uniq_neg (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hN : Cop T N τ b) (hN' : Cop T N τ' b')
    (hl : Lnk G L C (Dn T N τ b)) (hl' : Lnk G L C (Dn T N τ' b')) (hp : Neg G L C (Dn T N τ b) τ b) (hp' : Neg G L C (Dn T N τ' b') τ' b') :
    ∃ k : ℤ, τ' = τ + k * L ∧ b' = T.S k b := by
  have h2h := G.two_le
  obtain ⟨σ, p, h1, hx⟩ := hN.prev hcov hε hL
  obtain ⟨σ', p', h1', hx'⟩ := hN'.prev hcov hε hL
  have h2 := bwd hε hL hC hN h1 hl hx hp
  have h2' := bwd hε hL hC hN' h1' hl' hx' hp'
  obtain ⟨k, h3, h4⟩ := uniq_pos hcov hε hL hC h1 h1' h2 h2' (prev_pos hε hL hC hN h1 hl h2 hx hp) (prev_pos hε hL hC hN' h1' hl' h2' hx' hp')
  have a1 := hN.shiftb hε k
  have a2 := hN'.shiftb hε (-k)
  have l1 := hx.lt; have l2 := hx'.lt
  have h5 : τ' ≤ τ + k * L := by
    by_contra hcon
    have := (hx'.gap _ _ (by linarith) (not_le.mp hcon) a1.fr a1.cb).1; linarith
  have h6 : τ ≤ τ' + -k * L := by
    by_contra hcon
    have := (hx.gap _ _ (by linarith) (not_le.mp hcon) a2.fr a2.cb).1; linarith
  have h7 : τ' = τ + k * L := by linarith
  refine ⟨k, h7, ?_⟩
  rw [← h7] at a1
  exact hN'.eq (t := τ') le_rfl (by omega) hN'.fr le_rfl (by omega) a1.fr hN'.cb a1.cb

/-- (P2) FOR LABELS: a linked complement that is not a lift of `b` exists, and any two of them are lifts of one label. -/
theorem two_ends (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hN : Cop T N τ b) (hl : Lnk G L C (Dn T N τ b)) :
    (∃ τ' b', Cop T N τ' b' ∧ Lnk G L C (Dn T N τ' b') ∧ ∀ k : ℤ, τ' ≠ τ + k * L) ∧
    ∀ τ1 b1 τ2 b2, Cop T N τ1 b1 → Cop T N τ2 b2 → Lnk G L C (Dn T N τ1 b1) → Lnk G L C (Dn T N τ2 b2) →
      (∃ k : ℤ, τ1 = τ + k * L ∧ b1 = T.S k b) ∨ (∃ k : ℤ, τ2 = τ + k * L ∧ b2 = T.S k b) ∨ (∃ k : ℤ, τ2 = τ1 + k * L ∧ b2 = T.S k b1) := by
  have h2h := G.two_le
  have hL0 : 0 < L := by omega
  have sgn : ∀ {σ p}, Cop T N σ p → Lnk G L C (Dn T N σ p) → Pos G L C (Dn T N σ p) σ p ∨ Neg G L C (Dn T N σ p) σ p := fun h1 h2 =>
    coh hcov hε hL hC (h1.clu hε hL0) h2 ((mem_Dn hL0).mpr (Or.inr ⟨0, by ring, (T.zero _).symm⟩))
  constructor
  · obtain ⟨τ', b', h1, h2, h3⟩ := other hcov hε hL hC hN hl
    refine ⟨τ', b', h1, h2, fun k h => ?_⟩
    have h4 : -L < k * L ∧ k * L < L ∧ k * L ≠ 0 := by
      rcases h3 with h3 | h3 <;> have a1 := h3.lt <;> have a2 := h3.le <;> refine ⟨by omega, by omega, by omega⟩
    have := k_zero hL0 (x := 0) (k := k) (by linarith [h4.1]) (by linarith [h4.2.1])
    rw [this, zero_mul] at h4; exact h4.2.2 rfl
  · intro τ1 b1 τ2 b2 h1 h2 l1 l2
    rcases sgn hN hl with s0 | s0 <;> rcases sgn h1 l1 with s1 | s1 <;> rcases sgn h2 l2 with s2 | s2
    · exact Or.inl (uniq_pos hcov hε hL hC hN h1 hl l1 s0 s1)
    · exact Or.inl (uniq_pos hcov hε hL hC hN h1 hl l1 s0 s1)
    · exact Or.inr (Or.inl (uniq_pos hcov hε hL hC hN h2 hl l2 s0 s2))
    · exact Or.inr (Or.inr (uniq_neg hcov hε hL hC h1 h2 l1 l2 s1 s2))
    · exact Or.inr (Or.inr (uniq_pos hcov hε hL hC h1 h2 l1 l2 s1 s2))
    · exact Or.inr (Or.inl (uniq_neg hcov hε hL hC hN h2 hl l2 s0 s2))
    · exact Or.inl (uniq_neg hcov hε hL hC hN h1 hl l1 s0 s1)
    · exact Or.inl (uniq_neg hcov hε hL hC hN h1 hl l1 s0 s1)

end MGAL

namespace FUSSP1

open F1 F16 F74 Finset MGAL

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {m : ℕ}

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "GG" => SGINST.gal cs χ hM

local notation "gg" => SGINST.cox cs χ

/-- the lifts of the labels of the list -/
noncomputable def lf (m : ℕ) (x : B → ℤ × V) : ℤ → Finset V := lft (tw cs χ hM m) (fun i => (x i).2) (fun i => (x i).1)

open Classical in
/-- the lifts of the labels of the list without the label `j0` -/
noncomputable def nf (m : ℕ) (x : B → ℤ × V) (j0 : B) (t : ℤ) : Finset V :=
  (lf cs χ hM m x t).filter fun v => ∃ i, i ≠ j0 ∧ ∃ k : ℤ, t = (x i).1 + k * per χ m ∧ v = (tw cs χ hM m).S k (x i).2

theorem mem_lf {x : B → ℤ × V} (hx : Lst cs χ m x) {t : ℤ} {v : V} :
    v ∈ lf cs χ hM m x t ↔ ∃ i, ∃ k : ℤ, t = (x i).1 + k * per χ m ∧ v = (tw cs χ hM m).S k (x i).2 := mem_lft (per_pos cs χ m) (hx.bs cs χ hM m)

theorem mem_nf {x : B → ℤ × V} (hx : Lst cs χ m x) {j0 : B} {t : ℤ} {v : V} :
    v ∈ nf cs χ hM m x j0 t ↔ ∃ i, i ≠ j0 ∧ ∃ k : ℤ, t = (x i).1 + k * per χ m ∧ v = (tw cs χ hM m).S k (x i).2 := by
  classical
  rw [nf, mem_filter, mem_lf cs χ hM hx]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨i, _, k, h1, h2⟩ := h; exact ⟨i, k, h1, h2⟩, h⟩⟩

theorem nf_congr {x y : B → ℤ × V} (hx : Lst cs χ m x) (hy : Lst cs χ m y) {j0 : B} (h : ∀ i, i ≠ j0 → y i = x i) : nf cs χ hM m y j0 = nf cs χ hM m x j0 := by
  funext t; ext v
  rw [mem_nf cs χ hM hx, mem_nf cs χ hM hy]
  constructor
  · rintro ⟨i, hi, k, h1, h2⟩; exact ⟨i, hi, k, by rw [← h i hi]; exact h1, by rw [← h i hi]; exact h2⟩
  · rintro ⟨i, hi, k, h1, h2⟩; exact ⟨i, hi, k, by rw [h i hi]; exact h1, by rw [h i hi]; exact h2⟩

theorem lift_inj {x : B → ℤ × V} (hx : Lst cs χ m x) {i j : B} {k k' : ℤ} (h1 : (x i).1 + k * per χ m = (x j).1 + k' * per χ m)
    (h2 : (tw cs χ hM m).S k (x i).2 = (tw cs χ hM m).S k' (x j).2) : i = j ∧ k = k' := by
  have hL0 := per_pos cs χ m
  obtain ⟨a1, a2⟩ := dm hL0 (hx.lbl i).2.1 (hx.lbl i).2.2 (t := (x i).1 + k * per χ m) rfl
  obtain ⟨a3, a4⟩ := dm hL0 (hx.lbl j).2.1 (hx.lbl j).2.2 (t := (x j).1 + k' * per χ m) rfl
  rw [h1] at a1 a2
  have hk : k = k' := a1.symm.trans a3
  subst hk
  exact ⟨hx.inj (Prod.ext (a2.symm.trans a4) ((tw cs χ hM m).inj k h2)), rfl⟩

/-- the list without one label is a wall in the sense of the galleries -/
theorem cop_of {y : B → ℤ × V} (hy : Lst cs χ m y) (j0 : B) : Cop (tw cs χ hM m) (nf cs χ hM m y j0) (y j0).1 (y j0).2 := by
  classical
  have hL0 := per_pos cs χ m
  have hb := hy.bs cs χ hM m
  have hC : MClu (GG) (per χ m) ((-1 : ℝ) ^ m) (lf cs χ hM m y) := clu_lft hL0 (eps_ne m) hb
  have hsub : ∀ t, nf cs χ hM m y j0 t ⊆ lf cs χ hM m y t := fun t => filter_subset _ _
  have hj : ∀ k : ℤ, (tw cs χ hM m).S k (y j0).2 ∈ lf cs χ hM m y ((y j0).1 + k * per χ m) := fun k => (mem_lf cs χ hM hy).mpr ⟨j0, k, rfl, rfl⟩
  have hj0 : (y j0).2 ∈ lf cs χ hM m y (y j0).1 := by have := hj 0; rwa [(tw cs χ hM m).zero, zero_mul, add_zero] at this
  have hnb : ∀ k : ℤ, (tw cs χ hM m).S k (y j0).2 ∉ nf cs χ hM m y j0 ((y j0).1 + k * per χ m) := fun k h => by
    obtain ⟨i, hi, k', h1, h2⟩ := (mem_nf cs χ hM hy).mp h
    exact hi (lift_inj cs χ hM hy h1 h2).1.symm
  have hnb0 : (y j0).2 ∉ nf cs χ hM m y j0 (y j0).1 := by have := hnb 0; rwa [(tw cs χ hM m).zero, zero_mul, add_zero] at this
  refine ⟨⟨fun t => (hsub t).trans (hC.sub t), ?_, fun s s' a e ha he h1 h2 => hC.van _ _ _ _ (hsub _ ha) (hsub _ he) h1 h2, ?_, hC.sub _ hj0, ?_⟩, ?_, hnb0⟩
  · intro t a ha
    obtain ⟨i, hi, k, h1, h2⟩ := (mem_nf cs χ hM hy).mp ha
    refine ⟨(tw cs χ hM m).S (k - 1) (y i).2, (mem_nf cs χ hM hy).mpr ⟨i, hi, k - 1, by linarith, rfl⟩, ?_⟩
    rw [h2, ← (tw cs χ hM m).succ, sub_add_cancel]
  · intro t
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, t ≤ (y j0).1 + k * per χ m ∧ (y j0).1 + k * per χ m < t + per χ m := by
      refine ⟨-(((y j0).1 - t) / per χ m), ?_, ?_⟩
      · have h5 := Int.emod_nonneg ((y j0).1 - t) hL0.ne'
        have h6 := Int.emod_add_mul_ediv ((y j0).1 - t) (per χ m)
        have h7 : -(((y j0).1 - t) / per χ m) * per χ m = -(per χ m * (((y j0).1 - t) / per χ m)) := by ring
        rw [h7]; linarith
      · have h5 := Int.emod_lt_of_pos ((y j0).1 - t) hL0
        have h6 := Int.emod_add_mul_ediv ((y j0).1 - t) (per χ m)
        have h7 : -(((y j0).1 - t) / per χ m) * per χ m = -(per χ m * (((y j0).1 - t) / per χ m)) := by ring
        rw [h7]; linarith
    refine ⟨(GG).B ((GG).X ((tw cs χ hM m).S k (y j0).2)), fun v h1 h2 => hC.span t v fun s h3 h4 a ha => ?_⟩
    obtain ⟨i, k', h5, h6⟩ := (mem_lf cs χ hM hy).mp ha
    by_cases hi : i = j0
    · subst hi
      have h7 : (k' - k) * per χ m < 1 * per χ m := by linarith
      have h8 : -1 * per χ m < (k' - k) * per χ m := by linarith
      have := lt_of_mul_lt_mul_right h7 hL0.le
      have := lt_of_mul_lt_mul_right h8 hL0.le
      obtain rfl : k' = k := by omega
      rw [h6]; exact h2
    · exact h1 s h3 h4 a ((mem_nf cs χ hM hy).mpr ⟨i, hi, k', h5, h6⟩)
  · intro s h1 h2 e he
    rcases eq_or_lt_of_le h1 with rfl | h3
    · exact (GG).wt_orth (hC.sub _ (hsub _ he)) (hC.sub _ hj0) (fun h => hnb0 (h ▸ he))
    · exact hC.van _ _ _ _ hj0 (hsub _ he) h3 h2
  · intro t a ha
    obtain ⟨i, hi, k, h1, h2⟩ := (mem_nf cs χ hM hy).mp ha
    exact (mem_nf cs χ hM hy).mpr ⟨i, hi, k + 1, by rw [h1]; ring, by rw [h2, ← (tw cs χ hM m).succ]⟩

theorem dn_eq {y : B → ℤ × V} (hy : Lst cs χ m y) (j0 : B) :
    Dn (tw cs χ hM m) (nf cs χ hM m y j0) (y j0).1 (y j0).2 = lf cs χ hM m y := by
  funext t; ext v
  rw [mem_Dn (per_pos cs χ m), mem_nf cs χ hM hy, mem_lf cs χ hM hy]
  constructor
  · rintro (⟨i, _, k, h⟩ | ⟨k, h⟩)
    · exact ⟨i, k, h⟩
    · exact ⟨j0, k, h⟩
  · rintro ⟨i, k, h⟩
    by_cases hi : i = j0
    · subst hi; exact Or.inr ⟨k, h⟩
    · exact Or.inl ⟨i, hi, k, h⟩

/-- the label rule is the linking rule of the galleries -/
theorem lkT_iff {x y : B → ℤ × V} (hx : Lst cs χ m x) (hy : Lst cs χ m y) :
    (∀ i j, LkT cs χ m (x i) (y j)) ↔ Lnk (GG) (per χ m) (lf cs χ hM m x) (lf cs χ hM m y) := by
  have e : ∀ i j (k : ℤ), (GG).B ((GG).X ((tw cs χ hM m).S k (y j).2)) (x i).2 = 2 * M.geometricForm (x i).2 (lw χ (sh cs χ m k (y j))) := fun i j k => by
    rw [B_eq, F16.Glue.geometricForm_comm]; rfl
  constructor
  · intro h s s' a b ha hb h1 h2
    obtain ⟨i, k, rfl, rfl⟩ := (mem_lf cs χ hM hx).mp ha
    obtain ⟨j, k', rfl, rfl⟩ := (mem_lf cs χ hM hy).mp hb
    rw [SGINST.gal_h] at h1
    rw [show k' = k + (k' - k) by ring, (tw cs χ hM m).add, (tw cs χ hM m).isoX, e]
    have h3 := h i j (k' - k)
    change (χ.order : ℤ) + 1 ≤ ((y j).1 + (k' - k) * per χ m) - (x i).1 → ((y j).1 + (k' - k) * per χ m) - (x i).1 < per χ m → _ at h3
    rw [h3 (by linarith) (by linarith), mul_zero]
  · intro h i j k h1 h2
    change (χ.order : ℤ) + 1 ≤ ((y j).1 + k * per χ m) - (x i).1 at h1
    change ((y j).1 + k * per χ m) - (x i).1 < per χ m at h2
    have h3 := h (x i).1 ((y j).1 + k * per χ m) (x i).2 ((tw cs χ hM m).S k (y j).2)
      ((mem_lf cs χ hM hx).mpr ⟨i, 0, by ring, ((tw cs χ hM m).zero _).symm⟩) ((mem_lf cs χ hM hy).mpr ⟨j, k, rfl, rfl⟩)
      (by rw [SGINST.gal_h]; linarith) (by linarith)
    rw [e] at h3; linarith

include hM in
/-- the weights of an m-cluster are a basis -/
theorem Lst.coords {x : B → ℤ × V} (hx : Lst cs χ m x) (v : V) : ∃ c : B → ℝ, v = ∑ i, c i • lw χ (x i) := by
  classical
  have hb := hx.bs cs χ hM m
  let Φ : V →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun i => (GG).B ((GG).X (x i).2)
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    exact fun v hv => hb.span v fun i => congrFun hv i
  have hsur : Function.Surjective Φ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card])).mp hinj
  have hli : LinearIndependent ℝ fun i => lw χ (x i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨w, hw⟩ := hsur c
    have h1 : ∑ i, c i * c i = 0 := by
      have h2 : (GG).B (∑ i, c i • lw χ (x i)) w = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
      rw [map_sum, LinearMap.sum_apply] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      exact (congrFun hw i).symm
    intro i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (c i)).mp h1 i (mem_univ i))
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_finsupp_self])
  have hv' : v ∈ Submodule.span ℝ (Set.range fun i => lw χ (x i)) := by rw [hsp]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv'
  exact ⟨c, hc.symm⟩

theorem lnk_of_lkd (hm : 2 ≤ m) {x y : B → ℤ × V} (hx : Lst cs χ m x) (hy : Lst cs χ m y) {u : W}
    (hl : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, ρ cs u (lw χ (y j)))) : Lnk (GG) (per χ m) (lf cs χ hM m x) (lf cs χ hM m y) := by
  choose P hP using fun j => hx.coords cs χ hM (ρ cs u (lw χ (y j)))
  exact ((lpair cs χ hM hm hx hy hl (P := Matrix.of fun i j => P j i) hP).dat (SGINST.cov cs χ hM) (eps_ne m) (ord_lt cs χ hm)).hl

include hM in
/-- the vector of a linked vertex is fixed by its label -/
theorem vec_eq (hm : 2 ≤ m) {x y y' : B → ℤ × V} (hx : Lst cs χ m x) (hy : Lst cs χ m y) (hy' : Lst cs χ m y') {u u' : W}
    (hl : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, ρ cs u (lw χ (y j)))) (hl' : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y' j, ρ cs u' (lw χ (y' j)))) {j : B}
    (h : y' j = y j) : ρ cs u' (lw χ (y' j)) = ρ cs u (lw χ (y j)) := by
  rw [← sub_eq_zero]
  refine (hx.bs cs χ hM m).span _ fun i => ?_
  rw [map_sub, sub_eq_zero]
  refine ((GG).symm _ _).trans (Eq.trans ?_ ((GG).symm _ _))
  have h1 := claimA cs χ hM hm hx hy hl i j
  have h2 := claimA cs χ hM hm hx hy' hl' i j
  rw [h] at h2
  rw [h]
  exact h2.trans h1.symm

end

theorem unitProof_FUSSWALL : UNIT_FUSSWALL := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm x y hx hy u hl j0
  have hL0 := per_pos cs χ m
  have hcov := SGINST.cov cs χ hM
  have hL : 2 * ((SGINST.gal cs χ hM).h : ℤ) + 2 ≤ per χ m := ord_lt cs χ hm
  have hε := eps_ne m
  have hC : MClu (SGINST.gal cs χ hM) (per χ m) ((-1 : ℝ) ^ m) (lf cs χ hM m x) := clu_lft hL0 hε (hx.bs cs χ hM m)
  have hlk := lnk_of_lkd cs χ hM hm hx hy hl
  have hN := cop_of cs χ hM hy j0
  have key := two_ends hcov hε hL hC hN (by rw [dn_eq cs χ hM hy]; exact hlk)
  refine ⟨(lkT_iff cs χ hM hx hy).mpr hlk, ?_, ?_⟩
  · obtain ⟨τ', b', h1, h2, h3⟩ := key.1
    have hq : τ' + -(τ' / per χ m) * per χ m = τ' % per χ m := by
      have := Int.emod_add_mul_ediv τ' (per χ m); linarith [mul_comm (per χ m) (τ' / per χ m)]
    have h4 := h1.shiftb hε (-(τ' / per χ m))
    have h5 := Dn_shift (T := tw cs χ hM m) (N := nf cs χ hM m y j0) (τ := τ') (b := b') hL0 (-(τ' / per χ m))
    rw [hq] at h4 h5
    set b0 := (tw cs χ hM m).S (-(τ' / per χ m)) b'
    set t0 := τ' % per χ m
    have ht0 : 0 ≤ t0 := Int.emod_nonneg _ hL0.ne'
    have ht1 : t0 < per χ m := Int.emod_lt_of_pos _ hL0
    let y' : B → ℤ × (B →₀ ℝ) := Function.update y j0 (t0, b0)
    have hy0 : y' j0 = (t0, b0) := Function.update_self _ _ _
    have hyi : ∀ i, i ≠ j0 → y' i = y i := fun i hi => Function.update_of_ne hi _ _
    have hD := h4.clu hε hL0
    have hm0 : ∀ (i : B) (k : ℤ), (tw cs χ hM m).S k (y' i).2 ∈ Dn (tw cs χ hM m) (nf cs χ hM m y j0) t0 b0 ((y' i).1 + k * per χ m) := by
      intro i k
      refine (mem_Dn hL0).mpr ?_
      by_cases hi : i = j0
      · subst hi; right; exact ⟨k, by rw [hy0], by rw [hy0]⟩
      · left; rw [hyi i hi]; exact (mem_nf cs χ hM hy).mpr ⟨i, hi, k, rfl, rfl⟩
    have hm1 : ∀ i, (y' i).2 ∈ Dn (tw cs χ hM m) (nf cs χ hM m y j0) t0 b0 (y' i).1 := fun i => by
      have := hm0 i 0; rwa [(tw cs χ hM m).zero, zero_mul, add_zero] at this
    have hinj : Function.Injective y' := by
      have h6 : ∀ i, i ≠ j0 → y' i ≠ y' j0 := by
        intro i hi h
        rw [hy0, hyi i hi] at h
        refine h4.nb ((mem_nf cs χ hM hy).mpr ⟨i, hi, 0, by rw [h]; ring, by rw [h, (tw cs χ hM m).zero]⟩)
      intro i j h
      by_cases hi : i = j0
      · by_cases hj : j = j0
        · rw [hi, hj]
        · rw [hi] at h; exact absurd h.symm (h6 j hj)
      · by_cases hj : j = j0
        · rw [hj] at h; exact absurd h (h6 i hi)
        · rw [hyi i hi, hyi j hj] at h; exact hy.inj h
    have hr : ∀ i, 0 ≤ (y' i).1 ∧ (y' i).1 < per χ m := fun i => by
      by_cases hi : i = j0
      · rw [hi, hy0]; exact ⟨ht0, ht1⟩
      · rw [hyi i hi]; exact (hy.lbl i).2
    have hy' : Lst cs χ m y' := by
      refine ⟨fun i => ⟨(SGINST.mem_Frm cs χ).mp (hD.sub _ (hm1 i)), hr i⟩, hinj, fun i j hij k h6 h7 => ?_⟩
      change 0 ≤ ((y' i).1 + k * per χ m) - (y' j).1 at h6
      change ((y' i).1 + k * per χ m) - (y' j).1 < per χ m at h7
      have h8 : (SGINST.gal cs χ hM).B ((SGINST.gal cs χ hM).X ((tw cs χ hM m).S k (y' i).2)) (y' j).2 = 0 := by
        rcases eq_or_lt_of_le h6 with h9 | h9
        · have e1 : (y' j).1 = (y' i).1 + k * per χ m := by linarith
          have h10 := hm1 j
          rw [e1] at h10
          refine (SGINST.gal cs χ hM).wt_orth (hD.sub _ (hm0 i k)) (hD.sub _ h10) fun h => hij ?_
          have a1 := (dm hL0 (hr i).1 (hr i).2 e1).1
          have a2 := (dm hL0 (hr j).1 (hr j).2 (t := (y' j).1) (k := 0) (by ring)).1
          have hk : k = 0 := a1.symm.trans a2
          subst hk
          rw [(tw cs χ hM m).zero] at h
          exact hinj (Prod.ext (by linarith) h)
        · exact hD.van _ _ _ _ (hm1 j) (hm0 i k) (by linarith) (by linarith)
      rw [B_eq, F16.Glue.geometricForm_comm] at h8
      change 2 * M.geometricForm (y' j).2 (lw χ (sh cs χ m k (y' i))) = 0 at h8
      linarith
    refine ⟨y', hy', hyi, fun h => ?_, (lkT_iff cs χ hM hx hy').mpr ?_⟩
    · rw [hy0] at h
      refine h3 (τ' / per χ m) ?_
      rw [← h]
      change τ' = t0 + _
      have := Int.emod_add_mul_ediv τ' (per χ m); linarith [mul_comm (per χ m) (τ' / per χ m)]
    · have e1 := dn_eq cs χ hM hy' j0
      rw [nf_congr cs χ hM hy hy' hyi, hy0] at e1
      rw [← e1]
      change Lnk _ _ _ (Dn (tw cs χ hM m) (nf cs χ hM m y j0) t0 b0)
      rw [h5]; exact h2
  · intro y1 y2 u1 u2 h1 h2 e1 e2 l1 l2
    have c1 := cop_of cs χ hM h1 j0
    have c2 := cop_of cs χ hM h2 j0
    have d1 := dn_eq cs χ hM h1 j0
    have d2 := dn_eq cs χ hM h2 j0
    rw [nf_congr cs χ hM hy h1 e1] at c1 d1
    rw [nf_congr cs χ hM hy h2 e2] at c2 d2
    have same : ∀ {z z' : B → ℤ × (B →₀ ℝ)}, Lst cs χ m z → Lst cs χ m z' → (∃ k : ℤ, (z' j0).1 = (z j0).1 + k * per χ m ∧ (z' j0).2 = (tw cs χ hM m).S k (z j0).2) →
        z' j0 = z j0 := by
      rintro z z' hz hz' ⟨k, h3, h4⟩
      have a1 := (dm hL0 (hz.lbl j0).2.1 (hz.lbl j0).2.2 h3).1
      have a2 := (dm hL0 (hz'.lbl j0).2.1 (hz'.lbl j0).2.2 (t := (z' j0).1) (k := 0) (by ring)).1
      have hk : k = 0 := a1.symm.trans a2
      subst hk
      rw [(tw cs χ hM m).zero] at h4
      exact Prod.ext (by linarith) h4
    rcases key.2 _ _ _ _ c1 c2 (by rw [d1]; exact lnk_of_lkd cs χ hM hm hx h1 l1) (by rw [d2]; exact lnk_of_lkd cs χ hM hm hx h2 l2) with h | h | h
    · have := same hy h1 h
      exact Or.inl ⟨this, vec_eq cs χ hM hm hx hy h1 hl l1 this⟩
    · have := same hy h2 h
      exact Or.inr (Or.inl ⟨this, vec_eq cs χ hM hm hx hy h2 hl l2 this⟩)
    · have := same h1 h2 h
      exact Or.inr (Or.inr ⟨this, vec_eq cs χ hM hm hx h1 h2 l1 l2 this⟩)

end FUSSP1
