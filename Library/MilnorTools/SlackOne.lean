/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PcSwOne

@[expose] public section

/-!
# Sign coherence of the inverse of the matrix of a linked pair

HAND PROOF. The clusters `C` and `D` are lifted to all integral times, with a period `L`. Let `pd` be the forward step through the letters of `D` at one time.
(1) `slack_one`, `slack_two`: the pairings with a fixed letter, before or after its time, are functions with nonnegative mesh slacks. This follows from the mesh relations.
(2) The forward image of a root `r` is a nonnegative combination of roots at later times, with a deletion inequality for each such function (`IsDec`). Put the functions of (1) into it: each root in the combination is orthogonal to the letters to which `r` is orthogonal (`Rel.one`, `Rel.two`), and to the letters of `D` at this time (`Rel.kill`). So the pieces of an admissible root are admissible (`Rel.adm`).
(3) An admissible root at the time `t` that is in the frame of `t` is a letter of `D` (`adm_mem`). A letter `a` of `C` that is not in `D` gives the new admissible root `-a` (`adm_new`).
(4) `Fam.step`, `fam_run`: start with the empty family and go forward through the times. At each time there is a family of admissible roots, compatible in pairs, whose cone contains the forward images of all letters of `C` before this time.
(5) `coh`: let `b` be a letter of `D` at the time `τ`. If `b` is in the family, all other members are on one side of `b`; if not, they are on the other side. So the coordinate at `b` has the same sign in the forward images of all letters of `C`.
(6) The matrix `Hm` has these coordinates as entries, so each row has one sign (`LPair.Hm_sign`). Read the expansion of a letter of `D` in the letters of `C` after a full run (`read_D`, `read_C`, and `Fw_nil`: the image of a letter of `C` is 0 after `h` steps). This gives `Hm * Gm = 1` (`LPair.Hm_mul`). So `Hm` is the inverse matrix, and `LPair.coherent` and `unitProof_FUSSCOH` follow.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FUSSP1

open F1 F16 F74

def UNIT_FUSSCOH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ m : ℕ, 2 ≤ m → ∀ x y : B → ℤ × (B →₀ ℝ), Lst cs χ m x → Lst cs χ m y → ∀ u : W,
    (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, cs.geometricRepresentation u (lw χ (y j)))) →
    ∀ P : Matrix B B ℝ, (∀ j, cs.geometricRepresentation u (lw χ (y j)) = ∑ i, P i j • lw χ (x i)) →
      (lcM m x y P)⁻¹ * lcM m x y P = 1 ∧ ∀ j, (∀ i, 0 ≤ (lcM m x y P)⁻¹ j i) ∨ (∀ i, (lcM m x y P)⁻¹ j i ≤ 0)

end FUSSP1

open Finset

namespace MGAL

open SGAL SGAL.Gal

set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V}

variable {L : ℤ} {ε : ℝ} {C D : ℤ → Finset V}

/-- `ext(·, y)`: a function with nonnegative mesh slacks -/
theorem slack_one {sy : ℤ} {y : V} (hy : y ∈ G.Fr sy) (t : ℤ) :
    G.Slack t (fun s z => if sy < s then -G.B (G.X z) y else 0) := by
  intro s _ _ a ha
  rcases lt_or_ge sy (s + 1) with h | h
  · have e : ∑ b ∈ G.Fr (s + 1), G.B a b * (if sy < s + 1 then -G.B (G.X b) y else 0) = -G.B (G.X a) y - G.B (G.X (G.c a)) y := by
      have h1 : G.B (G.X (a + G.c a)) y = ∑ b ∈ G.Fr (s + 1), G.B a b * G.B (G.X b) y := by
        rw [G.mesh ha, map_sum, map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun b _ => by rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [map_add, map_add, LinearMap.add_apply] at h1
      rw [show -G.B (G.X a) y - G.B (G.X (G.c a)) y = -(G.B (G.X a) y + G.B (G.X (G.c a)) y) by ring, h1, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [ite_eq_left h]; ring
    rw [e]
    beta_reduce
    rw [ite_eq_left (show sy < s + 2 by omega)]
    split_ifs with h2
    · linarith
    · have h3 : sy = s := by omega
      subst h3
      have : 0 ≤ G.B (G.X a) y := G.wt_pos ha le_rfl (by have := G.two_le; omega) hy
      linarith
  · rw [Finset.sum_eq_zero fun b _ => by beta_reduce; rw [ite_eq_right (by omega), mul_zero]]
    beta_reduce
    rw [ite_eq_right (show ¬ sy < s by omega), zero_add]
    split_ifs with h2
    · have h3 : sy = s + 1 := by omega
      subst h3
      rw [G.wt_adj (t := s + 1) (by rw [show s + 1 + 1 = s + 2 by ring]; exact G.c_mem' ha) hy, neg_zero]
    · exact le_rfl

/-- `ext(y, ·)`: a function with nonnegative mesh slacks -/
theorem slack_two {sy : ℤ} {y : V} (hy : y ∈ G.Fr sy) (t : ℤ) :
    G.Slack t (fun s z => if s < sy then -G.B (G.X y) z else 0) := by
  intro s _ _ a ha
  have h2h := G.two_le
  rcases lt_or_ge (s + 1) sy with h | h
  · have e : ∑ b ∈ G.Fr (s + 1), G.B a b * (if s + 1 < sy then -G.B (G.X y) b else 0) = -G.B (G.X y) a - G.B (G.X y) (G.c a) := by
      have h1 : G.B (G.X y) (a + G.c a) = ∑ b ∈ G.Fr (s + 1), G.B a b * G.B (G.X y) b := by
        rw [G.mesh ha, map_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
      rw [map_add] at h1
      rw [show -G.B (G.X y) a - G.B (G.X y) (G.c a) = -(G.B (G.X y) a + G.B (G.X y) (G.c a)) by ring, h1, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [ite_eq_left h]; ring
    rw [e]
    beta_reduce
    rw [ite_eq_left (show s < sy by omega)]
    split_ifs with h2
    · linarith
    · have h3 : sy = s + 2 := by omega
      subst h3
      have : 0 ≤ G.B (G.X y) (G.c a) := G.wt_pos hy le_rfl (by omega) (G.c_mem' ha)
      linarith
  · rw [Finset.sum_eq_zero fun b _ => by beta_reduce; rw [ite_eq_right (by omega), mul_zero]]
    beta_reduce
    rw [ite_eq_right (show ¬ s + 2 < sy by omega), add_zero]
    split_ifs with h2
    · have := G.wt_nonpos hy (by omega) h2 ha
      linarith
    · exact le_rfl

/-- `T`, `k` is a decomposition of the forward image of the root `r` with the deletion inequality for all slack functions. -/
def IsDec (G : Gal V) (D : ℤ → Finset V) (t s : ℤ) (r : V) (T : ℕ → Finset V) (k : ℕ → V → ℝ) : Prop :=
  (∀ n, T n ⊆ G.Fr (t + 1 + n)) ∧ (∀ n a, 0 ≤ k n a) ∧ G.pd D t r = ∑ n ∈ range G.h, ∑ a ∈ T n, k n a • a ∧
  ∀ u : ℤ → V → ℝ, G.Slack (t + 1) u → ∑ n ∈ range G.h, ∑ a ∈ T n, k n a * u (t + 1 + n) a ≤
        u s r + ∑ b ∈ D t, G.B (G.c (G.X b)) r * u t b

/-- `z` at the place `sz` is a piece of the forward image of `r`. -/
def Rel (G : Gal V) (D : ℤ → Finset V) (t s : ℤ) (r : V) (sz : ℤ) (z : V) : Prop :=
  ∃ T k, IsDec G D t s r T k ∧ ∃ n < G.h, sz = t + 1 + n ∧ z ∈ T n ∧ 0 < k n z

section

variable {t s sz sy : ℤ} {r z y : V}

theorem Rel.one (h : Rel G D t s r sz z) (hy : y ∈ G.Fr sy) (ht : t ≤ sy) (h1 : sy < s → G.B (G.X r) y = 0) (h2 : sy < sz) :
    G.B (G.X z) y = 0 := by
  obtain ⟨T, k, ⟨hT, hk, _, hu⟩, n, hn, rfl, hz, hpos⟩ := h
  have h3 := hu _ (slack_one hy (t + 1))
  have e1 : (if sy < s then -G.B (G.X r) y else 0) = 0 := by split_ifs with h; rw [h1 h, neg_zero]; rfl
  beta_reduce at h3
  have e2 : ∑ b ∈ D t, G.B (G.c (G.X b)) r * (if sy < t then -G.B (G.X b) y else 0) = 0 :=
    Finset.sum_eq_zero fun b _ => by rw [ite_eq_right (by omega), mul_zero]
  rw [e1, e2, add_zero] at h3
  have := sum_mul_eq_zero (g := fun n z => if sy < t + 1 + n then -G.B (G.X z) y else 0) hk (fun n hn a ha => by
    beta_reduce; split_ifs with h
    · have := G.wt_nonpos (hT n ha) (by omega) h hy; linarith
    · exact le_rfl) h3 n hn z hz hpos
  beta_reduce at this
  rw [ite_eq_left h2] at this; linarith

theorem Rel.two (h : Rel G D t s r sz z) (hy : y ∈ G.Fr sy) (ht : sy ≤ t + 1 + G.h) (h1 : s < sy → G.B (G.X y) r = 0)
    (hb : ∀ b ∈ D t, G.B (G.X y) b = 0) (h2 : sz < sy) : G.B (G.X y) z = 0 := by
  obtain ⟨T, k, ⟨hT, hk, _, hu⟩, n, hn, rfl, hz, hpos⟩ := h
  have h3 := hu _ (slack_two hy (t + 1))
  have e1 : (if s < sy then -G.B (G.X y) r else 0) = 0 := by split_ifs with h; rw [h1 h, neg_zero]; rfl
  beta_reduce at h3
  have e2 : ∑ b ∈ D t, G.B (G.c (G.X b)) r * (if t < sy then -G.B (G.X y) b else 0) = 0 :=
    Finset.sum_eq_zero fun b hbD => by rw [hb b hbD, neg_zero, ite_self, mul_zero]
  rw [e1, e2, add_zero] at h3
  have := sum_mul_eq_zero (g := fun n z => if t + 1 + n < sy then -G.B (G.X y) z else 0) hk (fun n hn a ha => by
    beta_reduce; split_ifs with h
    · have := G.wt_nonpos hy (by omega) h (hT n ha); linarith
    · exact le_rfl) h3 n hn z hz hpos
  beta_reduce at this
  rw [ite_eq_left h2] at this; linarith

theorem Rel.kill (hD : ∀ t, D t ⊆ G.Fr t) (h : Rel G D t s r sz z) {b : V} (hb : b ∈ D t) : G.B (G.X z) b = 0 := by
  classical
  obtain ⟨T, k, ⟨hT, hk, he, _⟩, n, hn, rfl, hz, hpos⟩ := h
  have e1 : ∑ n ∈ range G.h, ∑ a ∈ T n, k n a * G.B (G.c (G.X b)) a = 0 := by
    have := cX_pd hD (hD _ hb) r
    rw [ite_eq_left hb, he, map_sum] at this
    simpa only [map_sum, map_smul, smul_eq_mul] using this
  have := sum_mul_eq_zero (g := fun _ a => G.B (G.c (G.X b)) a) hk (fun n hn a ha =>
    G.cwt_nonneg (hD _ hb) (by omega) (by omega) (hT n ha)) e1.le n hn z hz hpos
  beta_reduce at this
  rw [G.euler'] at this; linarith

theorem Rel.fr (h : Rel G D t s r sz z) : z ∈ G.Fr sz ∧ t + 1 ≤ sz ∧ sz < t + 1 + G.h := by
  obtain ⟨T, k, ⟨hT, _⟩, n, hn, rfl, hz, _⟩ := h
  exact ⟨hT n hz, by omega, by omega⟩

/-- The pieces of an admissible root are admissible (the proof of the forward step). -/
theorem Rel.adm (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hD : MClu G L ε D) (hl : Lnk G L C D)
    (h1 : t < s) (h2 : s < t + G.h) (hr : r ∈ G.Fr s) (hadm : Adm G L C D t r) (hR : Rel G D t s r sz z) : Adm G L C D (t + 1) z := by
  classical
  have h2h := G.two_le
  have hlt := h1
  obtain ⟨T, k, ⟨hT, hk, he, hu⟩, n, hn, rfl, ha, hpos⟩ := hR
  revert ha hpos
  generalize z = a
  intro ha hpos
  have clip : ∀ ψ : V →ₗ[ℝ] ℝ, (∀ s', (∀ b ∈ G.Fr s', 0 ≤ ψ b) ∨ (∀ b ∈ G.Fr s', ψ b ≤ 0)) →
      ψ r ≤ 0 → (∀ b ∈ D t, ψ b ≤ 0) → ψ a ≤ 0 := by
    intro ψ hψ hψr hψα
    have := hu _ (clip_slack ψ fun s' _ _ => hψ s')
    have hz : ∑ α ∈ D t, G.B (G.c (G.X α)) r * max 0 (ψ α) = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      rw [max_eq_left (hψα α hα), mul_zero]
    rw [hz, max_eq_left hψr, zero_add] at this
    have h0 := sum_mul_eq_zero (g := fun _ a => max 0 (ψ a)) hk (fun _ _ _ _ => le_max_left _ _) this n hn a ha hpos
    exact max_eq_left_iff.mp h0
  have clip0 : ∀ ψ : V →ₗ[ℝ] ℝ, (∀ s', (∀ b ∈ G.Fr s', 0 ≤ ψ b) ∨ (∀ b ∈ G.Fr s', ψ b ≤ 0)) →
      ψ r = 0 → (∀ b ∈ D t, ψ b = 0) → ψ a = 0 := by
    intro ψ hψ hψr hψα
    have e1 := clip ψ hψ hψr.le (fun α hα => (hψα α hα).le)
    have e2 := clip (-ψ) (fun s' => neg_lev (hψ s')) (by rw [LinearMap.neg_apply, hψr, neg_zero])
      (fun α hα => by rw [LinearMap.neg_apply, hψα α hα, neg_zero])
    rw [LinearMap.neg_apply] at e2; linarith
  refine ⟨fun s' hs1 hs2 a' ha' => ?_, fun s' hs1 hs2 a' ha' => ?_, fun s' hs1 hs2 b' hb' => ?_, fun s' hs1 hs2 b' hb' => ?_⟩
  · refine clip0 (G.B (G.X a')) (lev_sgn (hC.sub _ ha')) ?_ (fun b hb => hl.two hC ha' hb (by omega) (by omega))
    rcases lt_or_ge s' (t + L - G.h - 1) with h3 | h3
    · exact hadm.c0 s' (by omega) h3 a' ha'
    · obtain ⟨a0, ha0, rfl⟩ := hC.deck' (s' - L) a' (by rwa [sub_add_cancel])
      have e1 := hadm.c1 (s' - L) (by omega) (by omega) a0 ha0
      have hr' : -r ∈ G.Fr (s - G.h) := G.neg_mem.mp (by rwa [sub_add_cancel])
      have e2 := G.cwt_nonneg (hC.sub _ ha0) (by omega) (by omega) hr'
      rw [map_neg] at e2
      rw [Xdeck, show G.B (G.c (G.X a0)) r = 0 by linarith, mul_zero]
  · rcases eq_or_lt_of_le (show s' ≤ t by omega) with rfl | h3
    · exact G.cwt_nonneg (hC.sub _ ha') (by omega) (by omega) (hT n ha)
    · have := clip (-G.B (G.c (G.X a'))) (fun s'' => neg_lev (lev_cX (hC.sub _ ha') s''))
        (by rw [LinearMap.neg_apply]; linarith [hadm.c1 s' (by omega) h3 a' ha'])
        (fun b hb => by
          rw [LinearMap.neg_apply]; linarith [G.cwt_nonneg (hC.sub _ ha') h3 (by omega) (hD.sub _ hb)])
      rw [LinearMap.neg_apply] at this; linarith
  · rcases eq_or_lt_of_le (show s' ≤ t + L by omega) with rfl | hs3
    · obtain ⟨b, hb, rfl⟩ := hD.deck' _ _ hb'
      have e1 : ∑ n ∈ range G.h, ∑ a ∈ T n, k n a * G.B (G.c (G.X b)) a = 0 := by
        have := cX_pd (fun t => hD.sub t) (hD.sub _ hb) r
        rw [ite_eq_left hb, he, map_sum] at this
        simpa only [map_sum, map_smul, smul_eq_mul] using this
      have := sum_mul_eq_zero (g := fun _ a => G.B (G.c (G.X b)) a) hk (fun n hn a ha =>
        G.cwt_nonneg (hD.sub _ hb) (by omega) (by omega) (hT n ha)) e1.le n hn a ha hpos
      rw [Xdeck, this, mul_zero]
    · exact clip0 (G.B (G.X b')) (lev_sgn (hD.sub _ hb')) (hadm.d0 s' (by omega) hs3 b' hb')
        (fun β hβ => hD.van _ _ _ _ hβ hb' (by omega) hs3)
  · have hr0 : 0 ≤ G.B (G.X b') r := by
      rcases lt_or_ge s' (t + G.h + 2) with h3 | h3
      · exact hadm.d1 s' (by omega) h3 b' hb'
      · exact (hadm.d0 s' h3 (by omega) b' hb').ge
    have := clip (-G.B (G.X b')) (fun s'' => neg_lev (lev_sgn (hD.sub _ hb') s''))
      (by rw [LinearMap.neg_apply]; linarith)
      (fun β hβ => by rw [LinearMap.neg_apply, hD.van _ _ _ _ hβ hb' (by omega) (by omega), neg_zero])
    rw [LinearMap.neg_apply] at this; linarith

end

theorem adm_mem (hD : MClu G L ε D) {t : ℤ} {r : V} (hr : r ∈ G.Fr t) (hadm : Adm G L C D t r) : r ∈ D t := by
  classical
  have h2h := G.two_le
  have hmem : r ∈ D t := by
    by_contra hno
    refine ne_zero_of_mem hr (hD.span t r fun s' hs1 hs2 b hb => ?_)
    rcases eq_or_lt_of_le hs1 with rfl | hs3
    · exact G.wt_orth (hD.sub _ hb) hr (fun e => hno (e ▸ hb))
    · rcases lt_or_ge s' (t + G.h + 2) with h4 | h4
      · exact le_antisymm (G.wt_nonpos (hD.sub _ hb) (by omega) hs3 hr) (hadm.d1 s' hs1 h4 b hb)
      · exact hadm.d0 s' h4 hs2 b hb
  exact hmem

theorem adm_new (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hD : MClu G L ε D) (hl : Lnk G L C D) {t : ℤ} {a : V}
    (ha : a ∈ C t) (haD : a ∉ D t) : Adm G L C D (t + 1) (-a) := by
  have h2h := G.two_le
  refine ⟨fun s h1 h2 x hx => ?_, fun s h1 h2 x hx => ?_, fun s h1 h2 x hx => ?_, fun s h1 h2 x hx => ?_⟩
  · rw [map_neg, hC.van _ _ _ _ ha hx (by omega) (by omega), neg_zero]
  · rw [map_neg]
    rcases eq_or_lt_of_le (show s ≤ t by omega) with rfl | h3
    · rw [G.euler', neg_neg]; exact G.wt_pos (hC.sub _ ha) le_rfl (by omega) (hC.sub _ hx)
    · rw [hC.pre hx ha h3 (by omega), neg_zero]
  · rw [map_neg]
    rcases eq_or_lt_of_le (show s ≤ t + L by omega) with rfl | h3
    · obtain ⟨b, hb, rfl⟩ := hD.deck' _ _ hx
      rw [Xdeck, G.euler', G.wt_orth (hC.sub _ ha) (hD.sub _ hb) (fun e => haD (e ▸ hb))]; simp
    · rw [hl _ _ _ _ ha hx (by omega) h3, neg_zero]
  · rw [map_neg]
    rcases lt_or_ge s (t + G.h + 1) with h3 | h3
    · have := G.wt_nonpos (hD.sub _ hx) (by omega) (by omega) (hC.sub _ ha); linarith
    · rw [hl _ _ _ _ ha hx (by omega) (by omega), neg_zero]

/-- the cone of a family of placed roots -/
inductive Cn (P : ℤ → V → Prop) : V → Prop
  | zero : Cn P 0
  | cons {c : ℝ} {s : ℤ} {r x : V} : 0 ≤ c → P s r → Cn P x → Cn P (c • r + x)

theorem Cn.add {P : ℤ → V → Prop} {x y : V} (hx : Cn P x) (hy : Cn P y) : Cn P (x + y) := by
  induction hx with
  | zero => rwa [zero_add]
  | cons hc hr _ ih => rw [add_assoc]; exact Cn.cons hc hr ih

theorem Cn.smul {P : ℤ → V → Prop} {x : V} (hx : Cn P x) {c : ℝ} (hc : 0 ≤ c) : Cn P (c • x) := by
  induction hx with
  | zero => rw [smul_zero]; exact Cn.zero
  | cons hc' hr _ ih => rw [smul_add, smul_smul]; exact Cn.cons (mul_nonneg hc hc') hr ih

theorem Cn.map {P Q : ℤ → V → Prop} (φ : V →ₗ[ℝ] V) (h : ∀ s r, P s r → Cn Q (φ r)) {x : V} (hx : Cn P x) : Cn Q (φ x) := by
  induction hx with
  | zero => rw [map_zero]; exact Cn.zero
  | cons hc hr _ ih => rw [map_add, map_smul]; exact ((h _ _ hr).smul hc).add ih

theorem Cn.nonneg {P : ℤ → V → Prop} (ψ : V →ₗ[ℝ] ℝ) (h : ∀ s r, P s r → 0 ≤ ψ r) {x : V} (hx : Cn P x) : 0 ≤ ψ x := by
  induction hx with
  | zero => rw [map_zero]
  | cons hc hr _ ih => rw [map_add, map_smul, smul_eq_mul]; exact add_nonneg (mul_nonneg hc (h _ _ hr)) ih

theorem Cn.sum {P : ℤ → V → Prop} {κ : Type*} (S : Finset κ) (x : κ → V) (h : ∀ i ∈ S, Cn P (x i)) : Cn P (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Cn.zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- the forward run from the cut `s0` -/
noncomputable def Fw (G : Gal V) (D : ℤ → Finset V) (s0 : ℤ) : ℕ → V →ₗ[ℝ] V
  | 0 => LinearMap.id
  | n + 1 => (G.pd D (s0 + n)).comp (Fw G D s0 n)

theorem Fw_succ (s0 : ℤ) (n : ℕ) (v : V) : Fw G D s0 (n + 1) v = G.pd D (s0 + n) (Fw G D s0 n v) := rfl

theorem pd_mem' (hD : MClu G L ε D) {t : ℤ} {b : V} (hb : b ∈ D t) : G.pd D t b = 0 := by
  classical
  rw [pd_apply, Finset.sum_eq_single b]
  · rw [G.euler', G.wt_self (hD.sub _ hb)]; module
  · intro x hx hne
    rw [G.euler', G.wt_orth (hD.sub _ hb) (hD.sub _ hx) hne.symm, neg_zero, zero_smul]
  · intro h; exact absurd hb h

/-- a family of admissible roots at the cut `t` with pairwise compatible places -/
structure Fam (G : Gal V) (L : ℤ) (C D : ℤ → Finset V) (t : ℤ) (P : ℤ → V → Prop) : Prop where
  fr : ∀ s r, P s r → r ∈ G.Fr s ∧ t ≤ s ∧ s < t + G.h
  adm : ∀ s r, P s r → Adm G L C D t r
  cp : ∀ s r s' r', P s r → P s' r' → s < s' → G.B (G.X r') r = 0

/-- ONE STEP: the forward images of a compatible family, with the new letters, form a compatible family. -/
theorem Fam.step (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hD : MClu G L ε D) (hl : Lnk G L C D)
    {t : ℤ} {P : ℤ → V → Prop} (hP : Fam G L C D t P) : ∃ Q, Fam G L C D (t + 1) Q ∧ (∀ s r, P s r → Cn Q (G.pd D t r)) ∧
      ∀ a ∈ C t, a ∉ D t → Q (t + G.h) (-a) := by
  classical
  have h2h := G.two_le
  refine ⟨fun sz z => (∃ s r, P s r ∧ t < s ∧ Rel G D t s r sz z) ∨ (sz = t + G.h ∧ ∃ a ∈ C t, a ∉ D t ∧ z = -a), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro sz z (⟨s, r, _, _, hR⟩ | ⟨rfl, a, ha, _, rfl⟩)
    · exact hR.fr
    · exact ⟨G.neg_mem.mpr (by rw [neg_neg]; exact hC.sub _ ha), by omega, by omega⟩
  · rintro sz z (⟨s, r, hr, hs, hR⟩ | ⟨rfl, a, ha, haD, rfl⟩)
    · obtain ⟨h1, h2, h3⟩ := hP.fr _ _ hr
      exact hR.adm hε hL hC hD hl hs h3 h1 (hP.adm _ _ hr)
    · exact adm_new hL hC hD hl ha haD
  · rintro sz z sz' z' (⟨s, r, hr, hs, hR⟩ | ⟨rfl, a, ha, haD, rfl⟩) (⟨s', r', hr', hs', hR'⟩ | ⟨rfl, a', ha', haD', rfl⟩) hlt
    · obtain ⟨h1, h2, h3⟩ := hR'.fr
      obtain ⟨h4, h5, h6⟩ := hP.fr _ _ hr
      refine hR.two h1 (by omega) (fun h => ?_) (fun b hb => hR'.kill hD.sub hb) hlt
      exact hR'.one h4 h5 (fun h' => hP.cp _ _ _ _ hr hr' h') h
    · refine hR.two (G.neg_mem.mpr (by rw [neg_neg]; exact hC.sub _ ha')) (by omega) (fun _ => ?_) (fun b hb => ?_) hlt
      · rw [map_neg, map_neg, LinearMap.neg_apply, (hP.adm _ _ hr).c0 t le_rfl (by omega) a' ha', neg_zero]
      · rw [map_neg, map_neg, LinearMap.neg_apply, G.wt_orth (hC.sub _ ha') (hD.sub _ hb) (fun e => haD' (e ▸ hb)), neg_zero]
    · obtain ⟨_, h2, h3⟩ := hR'.fr
      omega
    · omega
  · intro s r hr
    obtain ⟨h1, h2, h3⟩ := hP.fr _ _ hr
    rcases eq_or_lt_of_le h2 with rfl | hs
    · rw [pd_mem' hD (adm_mem hD h1 (hP.adm _ _ hr))]; exact Cn.zero
    · obtain ⟨T, hT, k, hk, he, hu⟩ := del_pd hcov (fun t => hD.sub t) hs (by omega) h1
      rw [he]
      refine Cn.sum _ _ fun n hn => Cn.sum _ _ fun z hz => ?_
      rcases eq_or_lt_of_le (hk n z) with h0 | h0
      · rw [← h0, zero_smul]; exact Cn.zero
      · rw [← add_zero (k n z • z)]
        exact Cn.cons h0.le (s := t + 1 + n) (Or.inl ⟨s, r, hr, hs, T, k, ⟨hT, hk, he, hu⟩, n, mem_range.mp hn, rfl, hz, h0⟩) Cn.zero
  · intro a ha haD; exact Or.inr ⟨rfl, a, ha, haD, rfl⟩

/-- The forward images of all letters of `C` with times in `[t0, t0 + n)`, at the cut `t0 + n`. -/
theorem fam_run (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hD : MClu G L ε D) (hl : Lnk G L C D)
    (t0 : ℤ) : ∀ n : ℕ, ∃ P, Fam G L C D (t0 + n) P ∧ ∀ (s : ℤ) (j : ℕ), t0 ≤ s → s + 1 + j = t0 + n → ∀ a ∈ C s, a ∉ D s →
      Cn P (Fw G D (s + 1) j (-a)) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ => False, ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩, fun s j h1 h2 => by push_cast at h2; omega⟩
  | succ n ih =>
    obtain ⟨P, hP, h1⟩ := ih
    obtain ⟨Q, hQ, h2, h3⟩ := hP.step hcov hε hL hC hD hl
    refine ⟨Q, by push_cast; rwa [← add_assoc], fun s j h4 h5 a ha haD => ?_⟩
    push_cast at h5
    rcases j with _ | j
    · have h6 : s = t0 + n := by push_cast at h5; omega
      subst h6
      rw [Fw, LinearMap.id_apply, ← add_zero (-a), ← one_smul ℝ (-a)]
      exact Cn.cons zero_le_one (h3 a ha haD) Cn.zero
    · push_cast at h5
      rw [Fw_succ, show s + 1 + (j : ℤ) = t0 + n by omega]
      exact Cn.map _ h2 (h1 s j h4 (by omega) a ha haD)

/-- SIGN COHERENCE at a cut: a letter `b` of `D` has the same sign in the forward images of all letters of `C`. -/
theorem coh (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hD : MClu G L ε D) (hl : Lnk G L C D)
    {τ : ℤ} {b : V} (hb : b ∈ D τ) :
    (∀ (s : ℤ) (j : ℕ), τ - L ≤ s → s + 1 + j = τ → ∀ a ∈ C s, a ∉ D s → 0 ≤ G.B (G.c (G.X b)) (Fw G D (s + 1) j (-a))) ∨
    (b ∉ C τ ∧ ∀ (s : ℤ) (j : ℕ), τ - L ≤ s → s + 1 + j = τ → ∀ a ∈ C s, a ∉ D s → G.B (G.c (G.X b)) (Fw G D (s + 1) j (-a)) ≤ 0) := by
  classical
  have h2h := G.two_le
  obtain ⟨P, hP, h1⟩ := fam_run hcov hε hL hC hD hl (τ - L) L.toNat
  rw [show τ - L + (L.toNat : ℤ) = τ by omega] at hP h1
  by_cases hbP : P τ b
  · right
    refine ⟨fun hbC => ?_, fun s j h2 h3 a ha haD => ?_⟩
    · have := (hP.adm _ _ hbP).c0 τ le_rfl (by omega) b hbC
      rw [G.wt_self (hD.sub _ hb)] at this; exact one_ne_zero this
    · have := (h1 s j h2 h3 a ha haD).nonneg (-G.B (G.c (G.X b))) fun s r hr => ?_
      · rw [LinearMap.neg_apply] at this; linarith
      · obtain ⟨h4, h5, h6⟩ := hP.fr _ _ hr
        rw [LinearMap.neg_apply, G.euler', neg_neg]
        rcases eq_or_lt_of_le h5 with rfl | h7
        · exact G.wt_pos h4 le_rfl (by omega) (hD.sub _ hb)
        · rw [hP.cp _ _ _ _ hbP hr h7]
  · left
    intro s j h2 h3 a ha haD
    refine (h1 s j h2 h3 a ha haD).nonneg _ fun s r hr => ?_
    obtain ⟨h4, h5, h6⟩ := hP.fr _ _ hr
    rcases eq_or_lt_of_le h5 with rfl | h7
    · rw [G.euler', G.wt_orth h4 (hD.sub _ hb) (fun e => hbP (e ▸ hr)), neg_zero]
    · exact G.cwt_nonneg (hD.sub _ hb) h7 (by omega) h4

end MGAL

open Finset

namespace MGAL

open SGAL SGAL.Gal

set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V}

variable {L : ℤ} {ε : ℝ} {C D : ℤ → Finset V}

theorem pd_fix {t : ℤ} {v : V} (h : ∀ b ∈ D t, G.B (G.X v) b = 0) : G.pd D t v = v := by
  rw [pd_apply, Finset.sum_eq_zero, add_zero]
  intro b hb; rw [G.euler', h b hb, neg_zero, zero_smul]

theorem Fw_fix {s0 : ℤ} {v : V} : ∀ n : ℕ, (∀ s, s0 ≤ s → s < s0 + n → ∀ b ∈ D s, G.B (G.X v) b = 0) → Fw G D s0 n v = v
  | 0, _ => rfl
  | n + 1, h => by
    rw [Fw_succ, Fw_fix n fun s h1 h2 => h s h1 (by push_cast; omega)]
    exact pd_fix (h _ (by omega) (by push_cast; omega))

theorem Fw_add (s0 : ℤ) (m n : ℕ) (v : V) : Fw G D s0 (m + n) v = Fw G D (s0 + m) n (Fw G D s0 m v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, Fw_succ, Fw_succ, ih]; congr 2; push_cast; ring

/-- the coordinate of the letter `b` of `D τ`, read after a run from the cut `s0`: letters of `D` -/
theorem read_D [DecidableEq V] (hD : MClu G L ε D) {s0 τ s : ℤ} {n : ℕ} (hn : s0 + n = τ) {b x : V} (hb : b ∈ D τ) (hx : x ∈ D s) (h1 : s0 ≤ s)
    (h2 : s < s0 + L) (h3 : s < τ + L) : -G.B (G.c (G.X b)) (Fw G D s0 n x) = if s = τ ∧ x = b then 1 else 0 := by
  have h2h := G.two_le
  rcases lt_or_ge s τ with h | h
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, s = s0 + p := ⟨(s - s0).toNat, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = p + 1 + q := ⟨n - p - 1, by omega⟩
    rw [Fw_add, Fw_succ, Fw_fix p fun s' h4 h5 y hy => hD.van _ _ _ _ hy hx h5 (by omega), pd_mem' hD hx, map_zero, map_zero, neg_zero,
      ite_eq_right (by omega)]
  · rw [Fw_fix n fun s' h4 h5 y hy => hD.van _ _ _ _ hy hx (by omega) (by omega), G.euler', neg_neg]
    rcases eq_or_lt_of_le h with rfl | h6
    · by_cases he : x = b
      · rw [ite_eq_left ⟨rfl, he⟩, he, G.wt_self (hD.sub _ hb)]
      · rw [ite_eq_right (fun h => he h.2), G.wt_orth (hD.sub _ hx) (hD.sub _ hb) he]
    · rw [ite_eq_right (by omega), hD.van _ _ _ _ hb hx h6 h3]

/-- letters of `C` -/
theorem read_C (hC : MClu G L ε C) (hD : MClu G L ε D) (hl : Lnk G L C D) {s0 τ s : ℤ} {n : ℕ} (hn : s0 + n = τ) {b x : V} (hb : b ∈ D τ)
    (hx : x ∈ C s) (hxD : x ∉ D s) (h1 : s0 ≤ s) (h2 : s ≤ s0 + L - G.h - 1) (h3 : s ≤ τ + L - G.h - 1) :
    (∀ j : ℕ, s + 1 + j = τ → -G.B (G.c (G.X b)) (Fw G D s0 n x) = G.B (G.c (G.X b)) (Fw G D (s + 1) j (-x))) ∧
    (τ ≤ s → -G.B (G.c (G.X b)) (Fw G D s0 n x) = 0) := by
  have h2h := G.two_le
  have hz : ∀ s', s0 ≤ s' → s' ≤ s → ∀ y ∈ D s', G.B (G.X x) y = 0 := fun s' h4 h5 y hy => by
    rcases eq_or_lt_of_le h5 with rfl | h6
    · exact G.wt_orth (hC.sub _ hx) (hD.sub _ hy) (fun e => hxD (e ▸ hy))
    · exact hl.two hC hx hy h6 (by omega)
  constructor
  · intro j hj
    obtain ⟨p, rfl⟩ : ∃ p : ℕ, s = s0 + p := ⟨(s - s0).toNat, by omega⟩
    obtain rfl : n = p + 1 + j := by omega
    rw [Fw_add, Fw_fix (p + 1) fun s' h4 h5 => hz s' h4 (by push_cast at h5; omega), map_neg, map_neg]
    push_cast; rw [add_assoc]
  · intro h
    rw [Fw_fix n fun s' h4 h5 => hz s' h4 (by omega), G.euler', neg_neg]
    rcases eq_or_lt_of_le h with rfl | h6
    · exact hz _ (by omega) le_rfl b hb
    · exact hl.two hC hx hb h6 (by omega)

/-- the forward image of a letter of `C` is 0 after `h` steps -/
theorem Fw_nil (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (hC : MClu G L ε C) (hD : MClu G L ε D) (hl : Lnk G L C D) {s : ℤ} {x : V}
    (hx : x ∈ C s) (hxD : x ∉ D s) {n : ℕ} (hn : G.h ≤ n) : Fw G D (s + 1) n (-x) = 0 := by
  classical
  have h2h := G.two_le
  have hsub := fun t => hD.sub t
  have key : Fw G D (s + 1) G.h (-x) = 0 := by
    have k1 : ∀ n : ℕ, n ≤ G.h → ∀ s', s + G.h + 1 ≤ s' → s' < s + L → ∀ b ∈ D s', G.B (G.X b) (Fw G D (s + 1) n (-x)) = 0 := by
      intro n
      induction n with
      | zero => intro _ s' h1 h2 b hb; rw [Fw, LinearMap.id_apply, map_neg, hl _ _ _ _ hx hb (by omega) h2, neg_zero]
      | succ n ih =>
        intro hn s' h1 h2 b hb
        rw [Fw_succ, pd_apply, map_add, ih (by omega) s' h1 h2 b hb, map_sum, Finset.sum_eq_zero, add_zero]
        intro y hy; rw [map_smul, hD.van _ _ _ _ hy hb (by omega) (by omega), smul_zero]
    have k2 : ∀ n : ℕ, n ≤ G.h → ∀ s', s ≤ s' → s' < s + 1 + n → ∀ b ∈ D s', G.B (G.c (G.X b)) (Fw G D (s + 1) n (-x)) = 0 := by
      intro n
      induction n with
      | zero =>
        intro _ s' h1 h2 b hb
        obtain rfl : s' = s := by push_cast at h2; omega
        rw [Fw, LinearMap.id_apply, map_neg, G.euler', G.wt_orth (hC.sub _ hx) (hD.sub _ hb) (fun e => hxD (e ▸ hb)), neg_zero, neg_zero]
      | succ n ih =>
        intro hn s' h1 h2 b hb
        push_cast at h2
        rw [Fw_succ]
        rcases eq_or_lt_of_le (show s' ≤ s + 1 + n by omega) with rfl | h3
        · rw [cX_pd hsub (hD.sub _ hb), ite_eq_left hb]
        · rw [pd_apply, map_add, ih (by omega) s' h1 h3 b hb, map_sum, Finset.sum_eq_zero, add_zero]
          intro y hy; rw [map_smul, G.euler' y b, hD.van _ _ _ _ hb hy h3 (by omega), neg_zero, smul_zero]
    refine hD.span (s + 1 + G.h) _ fun s' h1 h2 b hb => ?_
    rcases lt_or_ge s' (s + L) with h3 | h3
    · exact k1 _ le_rfl s' (by omega) h3 b hb
    · obtain ⟨b0, hb0, rfl⟩ := hD.deck' (s' - L) b (by rwa [sub_add_cancel])
      rw [Xdeck, k2 _ le_rfl (s' - L) (by omega) (by omega) b0 hb0, mul_zero]
  obtain ⟨p, rfl⟩ : ∃ p, n = G.h + p := ⟨n - G.h, by omega⟩
  rw [Fw_add, key, map_zero]

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Tw G L ε} {a b : ι → V} {ta tb : ι → ℤ} {Gm : Matrix ι ι ℝ}

variable (hP : LPair T a b ta tb Gm)

open Classical in
/-- The matrix that inverts `Gm`: entry `(j, i)` is the coordinate of `b_j` in the letter `a_i`, both in the window that ends at `tb j`. -/
noncomputable def Hm (T : Tw G L ε) (a b : ι → V) (ta tb : ι → ℤ) : Matrix ι ι ℝ := Matrix.of fun j i =>
  if T.S (kp (ta i) (tb j)) (a i) ∈ lft T b tb (ta i + kp (ta i) (tb j) * L) then
    (if ta i + kp (ta i) (tb j) * L = tb j ∧ T.S (kp (ta i) (tb j)) (a i) = b j then 1 else 0)
  else if ta i + kp (ta i) (tb j) * L < tb j then
    G.B (G.c (G.X (b j))) (Fw G (lft T b tb) (ta i + kp (ta i) (tb j) * L + 1) (tb j - (ta i + kp (ta i) (tb j) * L) - 1).toNat
      (-T.S (kp (ta i) (tb j)) (a i)))
  else 0

include hP

/-- Each row of `Hm` has one sign. -/
theorem LPair.Hm_sign (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (j : ι) :
    (∀ i, 0 ≤ Hm T a b ta tb j i) ∨ (∀ i, Hm T a b ta tb j i ≤ 0) := by
  classical
  have H := hP.dat hcov hε hL
  have hL0 : 0 < L := by have := G.two_le; omega
  have hbD : b j ∈ lft T b tb (tb j) := (mem_lft hL0 hP.hB).mpr ⟨j, 0, by ring, (T.zero _).symm⟩
  have ht : ∀ i, tb j - L ≤ ta i + kp (ta i) (tb j) * L := fun i => by have := (hP.time i j 0).1; rw [zero_add] at this; linarith
  have hmC : ∀ i, T.S (kp (ta i) (tb j)) (a i) ∈ lft T a ta (ta i + kp (ta i) (tb j) * L) := fun i => (mem_lft hL0 hP.hA).mpr ⟨i, _, rfl, rfl⟩
  rcases coh hcov hε hL H.hC H.hD H.hl hbD with h | ⟨h0, h⟩
  · left; intro i
    rw [Hm, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · exact zero_le_one
    · exact le_rfl
    · exact h _ _ (ht i) (by omega) _ (hmC i) h1
    · exact le_rfl
  · right; intro i
    rw [Hm, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h2.1 ▸ h2.2 ▸ hmC i) h0
    · exact le_rfl
    · exact h _ _ (ht i) (by omega) _ (hmC i) h1
    · exact le_rfl

/-- `Hm` is the inverse of `Gm`. -/
theorem LPair.Hm_mul (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) : Hm T a b ta tb * Gm = 1 := by
  classical
  have H := hP.dat hcov hε hL
  have h2h := G.two_le
  have hL0 : 0 < L := by omega
  ext j j'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hbD : b j ∈ lft T b tb (tb j) := (mem_lft hL0 hP.hB).mpr ⟨j, 0, by ring, (T.zero _).symm⟩
  have hmC : ∀ i k, T.S k (a i) ∈ lft T a ta (ta i + k * L) := fun i k => (mem_lft hL0 hP.hA).mpr ⟨i, _, rfl, rfl⟩
  have hmD : ∀ i k, T.S k (b i) ∈ lft T b tb (tb i + k * L) := fun i k => (mem_lft hL0 hP.hB).mpr ⟨i, _, rfl, rfl⟩
  have htb := fun i => (hP.time i j 0)
  have hij : ∀ (i : ι) (k : ℤ), tb i + k * L = tb j → T.S k (b i) = b j → i = j := by
    intro i k h1 h2
    obtain ⟨d1, d2⟩ := dm hL0 (hP.hB.r0 i) (hP.hB.r1 i) h1.symm
    obtain ⟨d3, d4⟩ := dm hL0 (hP.hB.r0 j) (hP.hB.r1 j) (k := 0) (t := tb j) (by ring)
    have hk : k = 0 := d1.symm.trans d3
    subst hk; rw [T.zero] at h2
    exact hP.hB.inj _ _ (by linarith) h2
  by_cases hun : ∃ i', tb j' = ta i' ∧ b j' = a i'
  · obtain ⟨i', h1, h2⟩ := hun
    rw [Finset.sum_eq_single i']
    · rw [hP.G_unit hcov hε hL h1 h2 i', ite_eq_left rfl, mul_one, Hm, Matrix.of_apply, ← h1, ← h2, ite_eq_left (hmD j' _)]
      by_cases hjj : j = j'
      · subst hjj
        have : kp (tb j) (tb j) = 0 := by unfold kp; rw [ite_eq_left le_rfl]
        rw [ite_eq_left rfl, this, ite_eq_left ⟨by ring, T.zero _⟩]
      · rw [ite_eq_right hjj, ite_eq_right fun h => hjj (hij _ _ h.1 h.2).symm]
    · intro i _ hne; rw [hP.G_unit hcov hε hL h1 h2 i, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (mem_univ i') h
  · have hne : ∀ i', tb j' = ta i' → b j' ≠ a i' := fun i' h1 h2 => hun ⟨i', h1, h2⟩
    have hG : ∀ (i : ι) (k : ℤ), Gm i j' ≠ 0 → tb j' + k * L - G.h ≤ ta i + (k + kp (ta i) (tb j')) * L := by
      intro i k h
      by_contra hcon
      refine h (hP.G_out hcov hε hL hne (Or.inr ?_))
      unfold El; rw [not_le, add_mul] at hcon; linarith
    have hT := fun i => hP.time i j'
    by_cases hk : ∃ k : ℤ, tb j - G.h ≤ tb j' + k * L ∧ tb j' + k * L ≤ tb j + G.h
    · obtain ⟨k, h1, h2⟩ := hk
      set s0 := tb j' + k * L - G.h with hs0
      obtain ⟨n, hn⟩ : ∃ n : ℕ, s0 + n = tb j := ⟨(tb j - s0).toNat, by omega⟩
      have e1 := congrArg (fun v => -G.B (G.c (G.X (b j))) (Fw G (lft T b tb) s0 n v)) (hP.lift_exp j' k)
      beta_reduce at e1
      rw [read_D H.hD hn hbD (hmD j' k) (by omega) (by omega) (by omega), map_sum, map_sum, ← Finset.sum_neg_distrib] at e1
      have e2 : (if tb j' + k * L = tb j ∧ T.S k (b j') = b j then (1 : ℝ) else 0) = if j = j' then 1 else 0 := by
        by_cases hjj : j = j'
        · subst hjj
          have h3 : k * L < 1 * L := by linarith
          have h4 : -1 * L < k * L := by linarith
          have h5 := lt_of_mul_lt_mul_right h3 hL0.le
          have h6 := lt_of_mul_lt_mul_right h4 hL0.le
          obtain rfl : k = 0 := by omega
          rw [ite_eq_left rfl, ite_eq_left ⟨by ring, T.zero _⟩]
        · rw [ite_eq_right hjj, ite_eq_right fun h => hjj (hij _ _ h.1 h.2).symm]
      rw [← e2, e1]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hz : Gm i j' = 0
      · rw [hz, mul_zero, zero_smul, map_zero, map_zero, neg_zero]
      rw [map_smul, map_smul, smul_eq_mul, ← mul_neg, mul_comm]
      congr 1
      have h3 := hG i k hz
      have h4 := (hT i k).2
      have h5 := htb i
      rw [zero_mul, zero_add, add_zero] at h5
      rw [Hm, Matrix.of_apply]
      rcases le_or_gt (ta i + (k + kp (ta i) (tb j')) * L) (tb j) with h6 | h6
      ·
        have hkk : k + kp (ta i) (tb j') = kp (ta i) (tb j) := by
          have h7 : (k + kp (ta i) (tb j') - kp (ta i) (tb j)) * L < 1 * L := by rw [sub_mul]; linarith
          have h8 : -1 * L < (k + kp (ta i) (tb j') - kp (ta i) (tb j)) * L := by rw [sub_mul]; linarith
          have := lt_of_mul_lt_mul_right h7 hL0.le
          have := lt_of_mul_lt_mul_right h8 hL0.le
          omega
        rw [hkk] at h3 h4 h6 ⊢
        by_cases hD : T.S (kp (ta i) (tb j)) (a i) ∈ lft T b tb (ta i + kp (ta i) (tb j) * L)
        · rw [ite_eq_left hD, read_D H.hD hn hbD hD (by omega) (by omega) (by omega)]
        · rw [ite_eq_right hD]
          obtain ⟨r1, r2⟩ := read_C H.hC H.hD H.hl hn hbD (hmC i _) hD (by omega) (by omega) (by omega)
          split_ifs with h7
          · exact (r1 _ (by omega)).symm
          · exact (r2 (by omega)).symm
      ·
        have hkk : kp (ta i) (tb j) = k + kp (ta i) (tb j') - 1 := by
          have h7 : 0 * L < (k + kp (ta i) (tb j') - kp (ta i) (tb j)) * L := by rw [sub_mul]; linarith
          have h8 : (k + kp (ta i) (tb j') - kp (ta i) (tb j)) * L < 2 * L := by rw [sub_mul]; linarith
          have := lt_of_mul_lt_mul_right h7 hL0.le
          have := lt_of_mul_lt_mul_right h8 hL0.le
          omega
        have h9 : ta i + kp (ta i) (tb j) * L = ta i + (k + kp (ta i) (tb j')) * L - L := by rw [hkk]; ring
        have r0 : -G.B (G.c (G.X (b j))) (Fw G (lft T b tb) s0 n (T.S (k + kp (ta i) (tb j')) (a i))) = 0 := by
          by_cases hD : T.S (k + kp (ta i) (tb j')) (a i) ∈ lft T b tb (ta i + (k + kp (ta i) (tb j')) * L)
          · rw [read_D H.hD hn hbD hD (by omega) (by omega) (by omega), ite_eq_right (by omega)]
          · exact (read_C H.hC H.hD H.hl hn hbD (hmC i _) hD (by omega) (by omega) (by omega)).2 (by omega)
        rw [r0]
        by_cases hD : T.S (kp (ta i) (tb j)) (a i) ∈ lft T b tb (ta i + kp (ta i) (tb j) * L)
        · rw [ite_eq_left hD, ite_eq_right (by omega)]
        · rw [ite_eq_right hD]
          split_ifs with h7
          · rw [Fw_nil hε hL H.hC H.hD H.hl (hmC i _) hD (by omega), map_zero]
          · rfl
    · have hjj : j ≠ j' := by rintro rfl; exact hk ⟨0, by omega, by omega⟩
      rw [ite_eq_right hjj]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hz : Gm i j' = 0
      · rw [hz, mul_zero]
      have h3 := hG i (kp (ta i) (tb j) - kp (ta i) (tb j')) hz
      have h4 := (hT i (kp (ta i) (tb j) - kp (ta i) (tb j'))).2
      rw [sub_add_cancel] at h3 h4
      have h5 := htb i
      rw [zero_mul, zero_add, add_zero] at h5
      have h6 : ta i + kp (ta i) (tb j) * L + G.h < tb j := by
        by_contra hcon
        exact hk ⟨kp (ta i) (tb j) - kp (ta i) (tb j'), by linarith, by linarith⟩
      rw [Hm, Matrix.of_apply]
      split_ifs with h7 h8 h8
      · omega
      · rw [zero_mul]
      · rw [Fw_nil hε hL H.hC H.hD H.hl (hmC i _) h7 (by omega), map_zero, zero_mul]
      · rw [zero_mul]

/-- SIGN COHERENCE: each row of the inverse of the elapsed-time matrix has one sign. -/
theorem LPair.coherent (hcov : Cov G) (hε : ε ≠ 0) (hL : 2 * (G.h : ℤ) + 2 ≤ L) (j : ι) :
    (∀ i, 0 ≤ Gm⁻¹ j i) ∨ (∀ i, Gm⁻¹ j i ≤ 0) := by
  rw [Matrix.inv_eq_left_inv (hP.Hm_mul hcov hε hL)]
  exact hP.Hm_sign hcov hε hL j

end

end MGAL

theorem FUSSP1.unitProof_FUSSCOH : FUSSP1.UNIT_FUSSCOH := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm x y hx hy u hl P hP
  have hLP := FUSSP1.lpair cs χ hM hm hx hy hl hP
  have hcov := SGINST.cov cs χ hM
  have hL : 2 * ((SGINST.gal cs χ hM).h : ℤ) + 2 ≤ FUSSP1.per χ m := FUSSP1.ord_lt cs χ hm
  refine ⟨?_, hLP.coherent hcov (FUSSP1.eps_ne m) hL⟩
  have h := hLP.Hm_mul hcov (FUSSP1.eps_ne m) hL
  rw [Matrix.inv_eq_left_inv h]; exact h
