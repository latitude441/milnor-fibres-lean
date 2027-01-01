/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LnkOfLkd

@[expose] public section

/-!
# The second facet through a wall that is linked with a given facet

Setting. `x` and `y` are lists of the `n` places of two clusters of level `m`, and an element `u` of the group links the two facets. A place has a time, and its lifts differ by multiples of the period `L = mh + 2`.

HAND PROOF of `unitProof_FUSSSEC`: for each index `j₀` there are another list `y'` and an element `u'` with `y'_j = y_j` for `j ≠ j₀`, `y'_(j₀) ≠ y_(j₀)`, such that `u'` links `x` and `y'` and agrees with `u` on the weights of the places `y_j`, `j ≠ j₀`.
1. (`other`) The exchange theorem gives exactly one other place that completes the lifts of the `y_j`, `j ≠ j₀`, and is linked with the lift of `x`. It is at a time distance of at most `h` from the old place, and the two weights satisfy a relation: their sum, up to a factor, is a combination of the weights of the places between them.
2. (`mk_list`) A window of length `L` contains exactly one lift of each place, so the new cluster is a list `y'` in the first period. As the old and the new place are at a distance larger than 0 and smaller than the period, `y'_(j₀) ≠ y_(j₀)`.
3. (`refl_el`, `win`, `win'`) When a window moves by one unit of time, the weights of the places that leave it change by the Coxeter element and a sign, and the other weights do not. The product of the reflections of the places that leave makes this change. So for each window one element of the group carries the weights of the list to the weights of the lifts in the window. With this element and `u` define `u'`.
4. (`dir`) The pairing of the weight of `x_i` with the image of the weight of `y'_j` has the value that the linking condition asks for. For `j ≠ j₀` this is the old condition. For `j₀` take the pairing of the relation of step 1 with the weight of `x_i`: all terms but one are known.
5. The linking condition for the pair also asks for an element that fixes the weight of `x_i` and moves the image of the weight of `y'_j` to its standard place. Take the element for the window that starts at `x_i`. It moves the weights of all `y'_j` in the right way, and by step 4 the vector that measures how it moves the weight of `x_i` is orthogonal to all the weights of `y'`, which are a basis. So it fixes the weight of `x_i`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace FUSSP1

open F1 F16 F74

/-- The pair `[x; l_x]`, `[y; v]` satisfies the linking rule up to one known fact: the label rule `LkT` holds, and for the lift `sh^k y` with
`0 ≤ t - t_x ≤ mh + 1` there is one `w` in `W` with `w l_x = l_x` and `w g^k l_y = v`. (If `t - t_x ≤ h`, this is rule (b) of `Lkd`. If not, the labels are
compatible, and rule (a) holds because two compatible labels are in one m-cluster.) -/
def LkW {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (x y : ℤ × (B →₀ ℝ)) (v : B →₀ ℝ) : Prop :=
  LkT cs χ m x y ∧ ∃ (k : ℤ) (w : W), 0 ≤ y.1 + k * per χ m - x.1 ∧ y.1 + k * per χ m - x.1 < per χ m ∧
    cs.geometricRepresentation w (lw χ x) = lw χ x ∧ cs.geometricRepresentation w (cs.geometricRepresentation (SGINST.cox cs χ ^ k) (lw χ y)) = v

def UNIT_FUSSSEC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ m : ℕ, 2 ≤ m → ∀ x y : B → ℤ × (B →₀ ℝ), Lst cs χ m x → Lst cs χ m y → ∀ u : W,
    (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, cs.geometricRepresentation u (lw χ (y j)))) → ∀ j0 : B,
      ∃ (y' : B → ℤ × (B →₀ ℝ)) (u' : W), Lst cs χ m y' ∧ (∀ i, i ≠ j0 → y' i = y i) ∧ y' j0 ≠ y j0 ∧
        (∀ i, i ≠ j0 → cs.geometricRepresentation u' (lw χ (y' i)) = cs.geometricRepresentation u (lw χ (y i))) ∧
        ∀ i j, LkW cs χ m (x i) (y' j) (cs.geometricRepresentation u' (lw χ (y' j)))

end FUSSP1

namespace FUSSP1

open F1 F16 F74 Finset MGAL

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {m : ℕ}

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "GG" => SGINST.gal cs χ hM

local notation "gg" => SGINST.cox cs χ

theorem rmul (a b : W) (v : V) : ρ cs (a * b) v = ρ cs a (ρ cs b v) := F16.Glue.geometricRepresentation_mul_apply cs a b v

theorem rone (v : V) : ρ cs 1 v = v := F16.Glue.geometricRepresentation_one_apply cs v

theorem rinv (a : W) (v : V) : ρ cs a⁻¹ (ρ cs a v) = v := by rw [← rmul, inv_mul_cancel, rone]

theorem rinv' (a : W) (v : V) : ρ cs a (ρ cs a⁻¹ v) = v := by rw [← rmul, mul_inv_cancel, rone]

theorem c_eq (v : V) : (GG).c v = ρ cs gg v := rfl

theorem gadd (j k : ℤ) (v : V) : ρ cs (gg ^ (j + k)) v = ρ cs (gg ^ j) (ρ cs (gg ^ k) v) := by rw [zpow_add, rmul]

theorem gginv (v : V) : (GG).c (ρ cs (gg ^ (-1 : ℤ)) v) = v := by rw [c_eq, ← rmul, zpow_neg_one, mul_inv_cancel, rone]

/-- the reflection in a root of a frame is an element of `W` -/
theorem refl_el {t : ℤ} {d : V} (hd : d ∈ (GG).Fr t) : ∃ s : W, ∀ v, ρ cs s v = v - (GG).B d v • d := by
  obtain ⟨i, -, rfl⟩ := (SGINST.mem_Frm cs χ).mp hd
  unfold SGINST.rt
  set w := HXT190.gT χ t
  refine ⟨w * cs.simple i * w⁻¹, fun v => ?_⟩
  rw [rmul, rmul, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, rinv']
  congr 2
  conv_rhs => rw [← rinv' cs w v]
  rw [B_rep, B_eq]

include hM in
/-- the change of the window: the letters of an up-set `A` go one period back -/
theorem win {y : B → ℤ × V} (hy : Lst cs χ m y) : ∀ (n : ℕ) (A : Finset B), A.card = n → (∀ i ∈ A, ∀ j, j ∉ A → (y j).1 ≤ (y i).1) →
    ∃ r : W, ∀ j, ρ cs r (if j ∈ A then ρ cs (gg ^ (-1 : ℤ)) (lw χ (y j)) else lw χ (y j)) = lw χ (y j) := by
  have hb := hy.bs cs χ hM m
  have orth : ∀ i j, i ≠ j → (y i).1 ≤ (y j).1 → (GG).B (lw χ (y j)) (y i).2 = 0 := fun i j hij h => by
    rcases eq_or_lt_of_le h with h1 | h1
    · exact (GG).wt_orth (hb.fr j) (by have := hb.fr i; beta_reduce at this; rw [h1] at this; exact this) (fun h2 => hij (hb.inj i j h1 h2.symm))
    · exact hb.van i j h1
  intro n
  induction n with
  | zero =>
    intro A hA _
    rw [Finset.card_eq_zero] at hA; subst hA
    exact ⟨1, fun j => by rw [ite_eq_right (Finset.notMem_empty j), rone]⟩
  | succ n ih =>
    intro A hA hup
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image A (fun i => (y i).1) (Finset.card_pos.mp (by omega))
    obtain ⟨r, hr⟩ := ih (A.erase j) (by rw [Finset.card_erase_of_mem hj, hA]; rfl) fun i hi i' hi' => by
      by_cases h : i' = j
      · rw [h]; exact hmin i (Finset.mem_of_mem_erase hi)
      · exact hup i (Finset.mem_of_mem_erase hi) i' fun h' => hi' (Finset.mem_erase.mpr ⟨h, h'⟩)
    have hfr := hb.fr j
    beta_reduce at hfr
    rw [show (y j).1 = ((y j).1 - 2) + 2 by ring, (GG).c_mem] at hfr
    obtain ⟨δ, hδ, hcδ⟩ := hfr
    obtain ⟨s, hs⟩ := refl_el cs χ hM hδ
    have hB : ∀ v, (GG).B δ v = (GG).B (y j).2 ((GG).c v) := fun v => by rw [← hcδ, (GG).iso]
    refine ⟨r * s, fun i => ?_⟩
    rw [rmul]
    conv_rhs => rw [← hr i]
    congr 1
    rw [hs]
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi, hB, gginv]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_right (Finset.notMem_erase i A), (GG).symm]
        have h1 : (GG).B (lw χ (y i)) (y i).2 = 1 := (GG).wt_self (hb.fr i)
        rw [h1, one_smul]
        refine cinj cs χ hM ?_
        rw [map_sub, gginv, hcδ, sub_eq_iff_eq_add]
        have := (GG).X_sub (y i).2
        change lw χ (y i) - (GG).c (lw χ (y i)) = (y i).2 at this
        rw [← this]; abel
      · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hij, hi⟩), (GG).symm, orth j i (Ne.symm hij) (hmin i hi), zero_smul, sub_zero]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [ite_eq_right hi, ite_eq_right (fun h => hi (Finset.mem_of_mem_erase h)), hB]
      have h1 : (GG).B (y j).2 ((GG).c (lw χ (y i))) = -(GG).B (lw χ (y j)) (y i).2 := (GG).euler (y j).2 (y i).2
      rw [h1, orth i j hij (hup j hj i hi), neg_zero, zero_smul, sub_zero]

include hM in
/-- for each window one element of `W` carries the weights of the lifts to the weights of the list -/
theorem win' {y : B → ℤ × V} (hy : Lst cs χ m y) (t : ℤ) : ∃ r : W, ∀ (j : B) (k : ℤ), t - per χ m < (y j).1 + k * per χ m → (y j).1 + k * per χ m ≤ t →
    ρ cs r (ρ cs (gg ^ k) (lw χ (y j))) = lw χ (y j) := by
  have hL0 := per_pos cs χ m
  set q := t / per χ m
  set t1 := t % per χ m
  have h1 : t = t1 + q * per χ m := by have := Int.emod_add_mul_ediv t (per χ m); linarith [mul_comm (per χ m) q]
  have h2 : 0 ≤ t1 := Int.emod_nonneg _ hL0.ne'
  have h3 : t1 < per χ m := Int.emod_lt_of_pos _ hL0
  obtain ⟨r, hr⟩ := win cs χ hM hy _ (Finset.univ.filter fun j => t1 < (y j).1) rfl fun i hi j hj => by
    simp only [mem_filter, mem_univ, true_and] at hi hj; omega
  refine ⟨r * (gg ^ (-q)), fun j k h4 h5 => ?_⟩
  have r0 := (hy.lbl j).2.1
  have r1 := (hy.lbl j).2.2
  have a1 : (k - q) * per χ m < 1 * per χ m := by linarith
  have a2 : -2 * per χ m < (k - q) * per χ m := by linarith
  have b1 := lt_of_mul_lt_mul_right a1 hL0.le
  have b2 := lt_of_mul_lt_mul_right a2 hL0.le
  rw [rmul, ← gadd]
  have h6 := hr j
  simp only [mem_filter, mem_univ, true_and] at h6
  rcases (show k - q = 0 ∨ k - q = -1 by omega) with h | h
  · rw [ite_eq_right (by have : k = q := by omega
                         subst this; linarith)] at h6
    rw [show -q + k = 0 by omega, zpow_zero, rone]; exact h6
  · rw [ite_eq_left (by have : k = q - 1 := by omega
                        rw [this, sub_mul] at h4; linarith)] at h6
    rw [show -q + k = -1 by omega]; exact h6

include hM in
/-- a complement of the wall gives an m-cluster in list form -/
theorem mk_list {y : B → ℤ × (B →₀ ℝ)} (hy : Lst cs χ m y) (j0 : B) {τ' : ℤ} {b' : V} (h1 : Cop (tw cs χ hM m) (nf cs χ hM m y j0) τ' b') :
    ∃ (y' : B → ℤ × (B →₀ ℝ)) (q : ℤ), Lst cs χ m y' ∧ (∀ i, i ≠ j0 → y' i = y i) ∧ τ' = (y' j0).1 + q * per χ m ∧ b' = (tw cs χ hM m).S q (y' j0).2 := by
  classical
  have hL0 := per_pos cs χ m
  have hε := eps_ne m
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
  refine ⟨y', τ' / per χ m, hy', hyi, ?_, ?_⟩
  · rw [hy0]; change τ' = t0 + _
    have := Int.emod_add_mul_ediv τ' (per χ m); linarith [mul_comm (per χ m) (τ' / per χ m)]
  · rw [hy0]; change b' = (tw cs χ hM m).S _ ((tw cs χ hM m).S _ b')
    rw [← (tw cs χ hM m).add, add_neg_cancel, (tw cs χ hM m).zero]

variable {x y : B → ℤ × (B →₀ ℝ)}

/-- the products of a weight of `C` in terms of lifts at a short distance -/
theorem dir (hx : Lst cs χ m x) {z : B → ℤ × V} (hz : Lst cs χ m z) (hlk : Lnk (GG) (per χ m) (lf cs χ hM m x) (lf cs χ hM m z)) (i j : B) (ka k : ℤ)
    (h1 : (x i).1 + ka * per χ m - (per χ m - χ.order - 1) ≤ (z j).1 + k * per χ m) (h2 : (z j).1 + k * per χ m < (x i).1 + ka * per χ m + per χ m) :
    (((-1 : ℝ) ^ m) ^ k) * (GG).B (lw χ (x i)) (ρ cs (gg ^ (-kp (x i).1 (z j).1)) (lw χ (z j))) =
      (((-1 : ℝ) ^ m) ^ ka) * (GG).B ((GG).X ((tw cs χ hM m).S ka (x i).2)) ((GG).X ((tw cs χ hM m).S k (z j).2)) := by
  have hL0 := per_pos cs χ m
  have hh : (GG).h = χ.order := SGINST.gal_h cs χ hM
  have hcC : MClu (GG) (per χ m) ((-1 : ℝ) ^ m) (lf cs χ hM m x) := clu_lft hL0 (eps_ne m) (hx.bs cs χ hM m)
  have r0 := (hx.lbl i).2.1
  have r1 := (hx.lbl i).2.2
  have r2 := (hz.lbl j).2.1
  have r3 := (hz.lbl j).2.2
  have e0 : ∀ k' : ℤ, (((-1 : ℝ) ^ m) ^ ka) * (GG).B ((GG).X ((tw cs χ hM m).S ka (x i).2)) ((((-1 : ℝ) ^ m) ^ k) • ρ cs (gg ^ (k')) (lw χ (z j))) =
      (((-1 : ℝ) ^ m) ^ k) * (GG).B (lw χ (x i)) (ρ cs (gg ^ (k' - ka)) (lw χ (z j))) := by
    intro k'
    rw [X_S, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    change _ * (_ * (_ * (GG).B (ρ cs (gg ^ ka) (lw χ (x i))) (ρ cs (gg ^ k') (lw χ (z j))))) = _
    rw [iso_pow]
    have := eps_zz m ka
    calc _ = ((((-1 : ℝ) ^ m) ^ ka) * (((-1 : ℝ) ^ m) ^ ka)) * ((((-1 : ℝ) ^ m) ^ k) * (GG).B (lw χ (x i)) (ρ cs (gg ^ (k' - ka)) (lw χ (z j)))) := by ring
      _ = _ := by rw [this, one_mul]
  have eX : (GG).X ((tw cs χ hM m).S k (z j).2) = (((-1 : ℝ) ^ m) ^ k) • ρ cs (gg ^ k) (lw χ (z j)) := X_S cs χ hM m k (z j).2
  rcases le_or_gt ((x i).1 + ka * per χ m) ((z j).1 + k * per χ m) with h3 | h3
  · have h4 : k - ka = -kp (x i).1 (z j).1 := by
      have a1 : (k - ka) * per χ m < 2 * per χ m := by linarith
      have a2 : -1 * per χ m < (k - ka) * per χ m := by linarith
      have b1 := lt_of_mul_lt_mul_right a1 hL0.le
      have b2 := lt_of_mul_lt_mul_right a2 hL0.le
      unfold kp
      rcases (show k - ka = 0 ∨ k - ka = 1 by omega) with h | h
      · have : k = ka := by omega
        subst this; rw [ite_eq_left (by linarith)]; omega
      · have : k = ka + 1 := by omega
        subst this; rw [ite_eq_right (by intro hc; rw [add_mul] at h2; linarith)]; omega
    rw [eX, e0, h4]
  · have h4 : k + 1 - ka = -kp (x i).1 (z j).1 := by
      have ho : (0 : ℤ) ≤ χ.order := by positivity
      have a1 : (k - ka) * per χ m < 1 * per χ m := by linarith
      have a2 : -2 * per χ m < (k - ka) * per χ m := by linarith
      have b1 := lt_of_mul_lt_mul_right a1 hL0.le
      have b2 := lt_of_mul_lt_mul_right a2 hL0.le
      unfold kp
      rcases (show k - ka = 0 ∨ k - ka = -1 by omega) with h | h
      · have : k = ka := by omega
        subst this; rw [ite_eq_right (by linarith)]; omega
      · have : ka = k + 1 := by omega
        subst this; rw [ite_eq_left (by rw [add_mul] at h1; linarith)]; omega
    have h5 : (GG).B ((GG).X ((tw cs χ hM m).S ka (x i).2)) ((tw cs χ hM m).S k (z j).2) = 0 :=
      hlk.two hcC ((mem_lf cs χ hM hx).mpr ⟨i, ka, rfl, rfl⟩) ((mem_lf cs χ hM hz).mpr ⟨j, k, rfl, rfl⟩) h3 (by rw [hh]; linarith)
    have h6 := (GG).X_sub ((tw cs χ hM m).S k (z j).2)
    have h7 : (GG).B ((GG).X ((tw cs χ hM m).S ka (x i).2)) ((GG).X ((tw cs χ hM m).S k (z j).2)) =
        (GG).B ((GG).X ((tw cs χ hM m).S ka (x i).2)) ((GG).c ((GG).X ((tw cs χ hM m).S k (z j).2))) := by
      rw [← sub_eq_zero, ← map_sub, h6, h5]
    rw [h7, eX, map_smul, c_eq, ← rmul, ← zpow_one_add, e0, add_comm 1 k, h4]

end

theorem unitProof_FUSSSEC : UNIT_FUSSSEC := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm x y hx hy u hl j0
  have hL0 := per_pos cs χ m
  have hcov := SGINST.cov cs χ hM
  have hh : (SGINST.gal cs χ hM).h = χ.order := SGINST.gal_h cs χ hM
  have hL : 2 * ((SGINST.gal cs χ hM).h : ℤ) + 2 ≤ per χ m := ord_lt cs χ hm
  have hL' := ord_lt cs χ hm
  have ho : (0 : ℤ) ≤ χ.order := by positivity
  have hε := eps_ne m
  have hC : MClu (SGINST.gal cs χ hM) (per χ m) ((-1 : ℝ) ^ m) (lf cs χ hM m x) := clu_lft hL0 hε (hx.bs cs χ hM m)
  have hlk := lnk_of_lkd cs χ hM hm hx hy hl
  have hN := cop_of cs χ hM hy j0
  obtain ⟨τ', b', h1, h2, h3⟩ := other hcov hε hL hC hN (by rw [dn_eq cs χ hM hy]; exact hlk)
  obtain ⟨y', q, hy', hyi, hq1, hq2⟩ := mk_list cs χ hM hy j0 h1
  have hlk' : Lnk (SGINST.gal cs χ hM) (per χ m) (lf cs χ hM m x) (lf cs χ hM m y') := by
    have e1 := dn_eq cs χ hM hy' j0
    rw [nf_congr cs χ hM hy hy' hyi] at e1
    have e2 := Dn_shift (T := tw cs χ hM m) (N := nf cs χ hM m y j0) (τ := (y' j0).1) (b := (y' j0).2) hL0 q
    rw [← hq1, ← hq2, e1] at e2
    rw [← e2]; exact h2
  obtain ⟨lo, hi, hlo, hhi, hb1, hb2, hb3, hb4, c, hrel⟩ : ∃ lo hi : ℤ, hi ≤ lo + χ.order ∧ lo < hi ∧ lo ≤ (y j0).1 ∧ (y j0).1 ≤ hi ∧ lo ≤ τ' ∧ τ' ≤ hi ∧
      ∃ c : ℤ → (B →₀ ℝ) → ℝ, (y j0).2 + b' = ∑ s ∈ Finset.Ioo lo hi, ∑ e ∈ nf cs χ hM m y j0 s, c s e • e := by
    rcases h3 with h3 | h3
    · obtain ⟨c, -, h4⟩ := h3.ex
      have := h3.lt; have h5 := h3.le; rw [hh] at h5
      exact ⟨_, _, h5, this, le_rfl, this.le, this.le, le_rfl, c, h4⟩
    · obtain ⟨c, -, h4⟩ := h3.ex
      have := h3.lt; have h5 := h3.le; rw [hh] at h5
      exact ⟨_, _, h5, this, this.le, le_rfl, le_rfl, this.le, c, by rw [add_comm]; exact h4⟩
  have hneq : y' j0 ≠ y j0 := by
    intro h
    rw [h] at hq1
    have h4 : q * per χ m ≠ 0 := fun h5 => by
      rcases h3 with h3 | h3 <;> have := h3.lt <;> omega
    have a1 : q * per χ m < 1 * per χ m := by linarith
    have a2 : -1 * per χ m < q * per χ m := by linarith
    have := lt_of_mul_lt_mul_right a1 hL0.le
    have := lt_of_mul_lt_mul_right a2 hL0.le
    have : q = 0 := by omega
    rw [this, zero_mul] at h4; exact h4 rfl
  have wl : ∀ t s : ℤ, ∃ k : ℤ, t - per χ m < s + k * per χ m ∧ s + k * per χ m ≤ t := by
    intro t s
    refine ⟨(t - s) / per χ m, ?_, ?_⟩
    · have h5 := Int.emod_lt_of_pos (t - s) hL0
      have h6 := Int.emod_add_mul_ediv (t - s) (per χ m)
      linarith [mul_comm (per χ m) ((t - s) / per χ m)]
    · have h5 := Int.emod_nonneg (t - s) hL0.ne'
      have h6 := Int.emod_add_mul_ediv (t - s) (per χ m)
      linarith [mul_comm (per χ m) ((t - s) / per χ m)]
  obtain ⟨r, hr⟩ := win' cs χ hM hy hi
  obtain ⟨r1, hr1⟩ := win' cs χ hM hy' hi
  set w := u * r
  have hw : ∀ (j : B) (k : ℤ), hi - per χ m < (y j).1 + k * per χ m → (y j).1 + k * per χ m ≤ hi → cs.geometricRepresentation w (cs.geometricRepresentation (SGINST.cox cs χ ^ k) (lw χ (y j))) = cs.geometricRepresentation u (lw χ (y j)) :=
    fun j k h4 h5 => by rw [rmul, hr j k h4 h5]
  have hu' : ∀ (j : B) (k : ℤ), hi - per χ m < (y' j).1 + k * per χ m → (y' j).1 + k * per χ m ≤ hi →
      cs.geometricRepresentation (w * r1⁻¹) (lw χ (y' j)) = cs.geometricRepresentation w (cs.geometricRepresentation (SGINST.cox cs χ ^ k) (lw χ (y' j))) :=
    fun j k h4 h5 => by
      conv_lhs => rw [← hr1 j k h4 h5]
      rw [rmul, rinv]
  have hoff : ∀ i, i ≠ j0 → cs.geometricRepresentation (w * r1⁻¹) (lw χ (y' i)) = cs.geometricRepresentation u (lw χ (y i)) := by
    intro i hi'
    obtain ⟨k, h4, h5⟩ := wl hi (y' i).1
    rw [hu' i k h4 h5, hyi i hi']
    rw [hyi i hi'] at h4 h5
    exact hw i k h4 h5
  have cA : ∀ i j, (SGINST.gal cs χ hM).B (lw χ (x i)) (cs.geometricRepresentation u (lw χ (y j))) =
      (SGINST.gal cs χ hM).B (lw χ (x i)) (cs.geometricRepresentation (SGINST.cox cs χ ^ (-kp (x i).1 (y j).1)) (lw χ (y j))) := by
    intro i j
    have h4 := claimA cs χ hM hm hx hy hl i j
    have h5 := iso_pow cs χ hM 0 (kp (x i).1 (y j).1) (lw χ (x i)) (lw χ (y j))
    rw [rep_zero, zero_sub] at h5
    rw [← h5, (SGINST.gal cs χ hM).symm, (SGINST.gal cs χ hM).symm _ (lw χ (y j))]; exact h4
  have star : ∀ i j, (SGINST.gal cs χ hM).B (lw χ (x i)) (cs.geometricRepresentation (w * r1⁻¹) (lw χ (y' j))) =
      (SGINST.gal cs χ hM).B (lw χ (x i)) (cs.geometricRepresentation (SGINST.cox cs χ ^ (-kp (x i).1 (y' j).1)) (lw χ (y' j))) := by
    intro i j
    by_cases hj : j = j0
    swap
    · rw [hoff j hj, hyi j hj]; exact cA i j
    subst hj
    obtain ⟨ka, h4, h5⟩ := wl hi (x i).1
    let φ : (B →₀ ℝ) →ₗ[ℝ] ℝ := ((SGINST.gal cs χ hM).B (lw χ (x i))).comp ((cs.geometricRepresentation w).comp (SGINST.gal cs χ hM).X) -
      (((-1 : ℝ) ^ m) ^ ka) • ((SGINST.gal cs χ hM).B ((SGINST.gal cs χ hM).X ((tw cs χ hM m).S ka (x i).2))).comp (SGINST.gal cs χ hM).X
    have hφ : ∀ v, φ v = (SGINST.gal cs χ hM).B (lw χ (x i)) (cs.geometricRepresentation w ((SGINST.gal cs χ hM).X v)) -
      (((-1 : ℝ) ^ m) ^ ka) * (SGINST.gal cs χ hM).B ((SGINST.gal cs χ hM).X ((tw cs χ hM m).S ka (x i).2)) ((SGINST.gal cs χ hM).X v) := fun v => rfl
    have lett : ∀ (j' : B) (k : ℤ), lo ≤ (y j').1 + k * per χ m → (y j').1 + k * per χ m ≤ hi → φ ((tw cs χ hM m).S k (y j').2) = 0 := by
      intro j' k h6 h7
      rw [hφ, ← dir cs χ hM hx hy hlk i j' ka k (by linarith) (by linarith), X_S, map_smul, map_smul, smul_eq_mul]
      change _ * (SGINST.gal cs χ hM).B (lw χ (x i)) (cs.geometricRepresentation w (cs.geometricRepresentation (SGINST.cox cs χ ^ k) (lw χ (y j')))) - _ = 0
      rw [hw j' k (by linarith) h7, cA, sub_self]
    have hb0 : φ (y j).2 = 0 := by
      have := lett j 0 (by linarith) (by linarith)
      rwa [(tw cs χ hM m).zero] at this
    have hb' : φ b' = 0 := by
      have h6 := congrArg φ hrel
      rw [map_add, hb0, zero_add, map_sum] at h6
      rw [h6]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.mem_Ioo] at hs
      rw [map_sum]
      refine Finset.sum_eq_zero fun e he => ?_
      obtain ⟨j', _, k, h7, rfl⟩ := (mem_nf cs χ hM hy).mp he
      rw [map_smul, lett j' k (by linarith) (by linarith), smul_zero]
    rw [hq2, hφ, ← dir cs χ hM hx hy' hlk' i j ka q (by linarith) (by linarith), X_S, map_smul, map_smul, smul_eq_mul] at hb'
    change _ * (SGINST.gal cs χ hM).B (lw χ (x i)) (cs.geometricRepresentation w (cs.geometricRepresentation (SGINST.cox cs χ ^ q) (lw χ (y' j)))) - _ = 0 at hb'
    rw [← mul_sub] at hb'
    have h8 := (mul_eq_zero.mp hb').resolve_left (zpow_ne_zero _ hε)
    rw [hu' j q (by linarith) (by linarith)]
    linarith
  refine ⟨y', w * r1⁻¹, hy', hyi, hneq, hoff, fun i j => ⟨(lkT_iff cs χ hM hx hy').mpr hlk' i j, ?_⟩⟩
  have kr : ∀ j, 0 ≤ (y' j).1 + -kp (x i).1 (y' j).1 * per χ m - (x i).1 ∧ (y' j).1 + -kp (x i).1 (y' j).1 * per χ m - (x i).1 < per χ m := by
    intro j
    have r0 := (hx.lbl i).2.1
    have r1 := (hx.lbl i).2.2
    have r2 := (hy'.lbl j).2.1
    have r3 := (hy'.lbl j).2.2
    unfold kp
    by_cases h : (x i).1 ≤ (y' j).1
    · rw [ite_eq_left h]; constructor <;> linarith
    · rw [ite_eq_right h]; constructor <;> linarith
  obtain ⟨r2, hr2⟩ := win' cs χ hM hy' ((x i).1 + per χ m - 1)
  have hwi : ∀ j, cs.geometricRepresentation (w * r1⁻¹ * r2) (cs.geometricRepresentation (SGINST.cox cs χ ^ (-kp (x i).1 (y' j).1)) (lw χ (y' j))) =
      cs.geometricRepresentation (w * r1⁻¹) (lw χ (y' j)) := fun j => by
    rw [rmul cs (w * r1⁻¹) r2, hr2 j _ (by have := (kr j).1; linarith) (by have := (kr j).2; linarith)]
  refine ⟨-kp (x i).1 (y' j).1, w * r1⁻¹ * r2, (kr j).1, (kr j).2, ?_, hwi j⟩
  rw [← sub_eq_zero]
  set d := cs.geometricRepresentation (w * r1⁻¹ * r2) (lw χ (x i)) - lw χ (x i) with hd
  have h9 : cs.geometricRepresentation (w * r1⁻¹)⁻¹ d = 0 := by
    refine (hy'.bs cs χ hM m).span _ fun j' => ?_
    have h10 := B_rep cs χ hM (w * r1⁻¹) (lw χ (y' j')) (cs.geometricRepresentation (w * r1⁻¹)⁻¹ d)
    rw [rinv'] at h10
    change (SGINST.gal cs χ hM).B (lw χ (y' j')) _ = 0
    rw [← h10, hd, map_sub]
    conv_lhs => enter [1]; rw [← hwi j']
    rw [B_rep, (SGINST.gal cs χ hM).symm, (SGINST.gal cs χ hM).symm _ (lw χ (x i)), ← star i j', sub_self]
  rw [← rinv' cs (w * r1⁻¹) d, h9, map_zero]

end FUSSP1
