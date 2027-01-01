/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.GoalOddPair

@[expose] public section

/-!
# The period map and the belts in rank one

HAND PROOF. The set of nodes has one element `b`, `W` has order 2, `h = 2`, and `V_ℂ = ℂ`. Put `n = m + 1` and `ζ = e^(iπ/(2n))`.
1. The map `Ph n` of `ℂ` is linear on each ray sector of the fan in the right coordinates; it is a homeomorphism `H` that commutes with the multiplication by `ζ`. In the sector number `j`, a flat coordinate `w = a ± ic` with `a, c ≥ 0` has the fan point `(1/2) ζ^j (a + c ζ^(±1))` (`fc_eq`, `w_ac`), and the inverse `sz j w` satisfies `(sz j w)^n = (1/2) ζ^(jn) w` (`sz_pow`).
2. (`flat_exp`, `rank_one_ex`) A facet has one vertex, so the coordinates of the fan of level `m` are those of step 1, for some `j`. The flat functions of level `m` are the multiples of `z^(m+1)`. So the homeomorphism `Φ` with `Φ(z) = Ph n z` in the coordinate `z` has all properties of the period map (`IsHolForm`).
3. (`frame`, `RR_real`) For `c ≠ 0` the function `c z^(m+1)` is a frame of flat functions, and the real multiples of one of them are a real form.
4. (`belts`, `fit`, `anchor`) Let `m` be odd. For a belt cluster at the time `t` let the belt tube be the orbit of `sz (m t) w` (`HB`). A change of `j` by `2n` changes the sign of the point only (`sz_two`), and opposite points are in one orbit, so the tube is well defined. The turn `w ↦ -i w` is the step from `j` to `j + 1` (`sz_turn`). So the tubes of two consecutive belts fit together. At the chamber the tube has the given lift, by the explicit formula `(v/2)^(1/n)` (`XX_lift`).
5. (`sees`, `one_pkg`, `unit_one_std`) By steps 1 and 2 the map `Φ` agrees with the belt tube over the star of each facet of a belt. The facts together are the data that the induction on the rank needs for the rank one.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HOLM
end HOLM

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

namespace ONEP

open Topology Filter Set Complex

open RANKONE

section Cx

variable {n : ℕ} (hn : 1 ≤ n)

/-- the fan coordinate (in the cone at the first ray) of the flat coordinate `w` -/
noncomputable def fc (n : ℕ) (w : ℂ) : ℂ := ((w.re + |w.im| * Real.cos (ph n) : ℝ) : ℂ) + ((w.im * Real.sin (ph n) : ℝ) : ℂ) * I

theorem fc_cont : Continuous (fc n) := by
  unfold fc
  refine (Complex.continuous_ofReal.comp ?_).add ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
  · exact Complex.continuous_re.add ((continuous_abs.comp Complex.continuous_im).mul continuous_const)
  · exact Complex.continuous_im.mul continuous_const

theorem zt_cs : zt n = (Real.cos (ph n) : ℂ) + (Real.sin (ph n) : ℂ) * I := by
  unfold zt; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem zt_cs' : zt n ^ (-1 : ℤ) = (Real.cos (ph n) : ℂ) - (Real.sin (ph n) : ℂ) * I := by
  rw [zpow_neg_one, ← conj_zt, zt_cs, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring

theorem fc_eq {a c : ℝ} (hc : 0 ≤ c) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : fc n (a + ε * c * I) = a + c * zt n ^ ε := by
  rcases hε with rfl | rfl
  · have e1 : ((a : ℂ) + ((1 : ℤ) : ℂ) * c * I).re = a := by simp
    have e2 : ((a : ℂ) + ((1 : ℤ) : ℂ) * c * I).im = c := by simp
    unfold fc; rw [e1, e2, abs_of_nonneg hc, zpow_one, zt_cs]; push_cast; ring
  · have e1 : ((a : ℂ) + ((-1 : ℤ) : ℂ) * c * I).re = a := by simp
    have e2 : ((a : ℂ) + ((-1 : ℤ) : ℂ) * c * I).im = -c := by simp
    unfold fc; rw [e1, e2, abs_neg, abs_of_nonneg hc, zt_cs']; push_cast; ring

/-- each `w` in the closed right half plane is `a ± i c` -/
theorem w_ac (w : ℂ) (hw : 0 ≤ w.re) : ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ w = a + ε * c * I := by
  rcases le_total 0 w.im with h | h
  · exact ⟨w.re, w.im, hw, h, 1, Or.inl rfl, by push_cast; rw [one_mul]; exact (Complex.re_add_im w).symm⟩
  · exact ⟨w.re, -w.im, hw, by linarith, -1, Or.inr rfl, by push_cast; rw [neg_one_mul, neg_neg]; exact (Complex.re_add_im w).symm⟩

theorem fc_turn {w : ℂ} (h1 : 0 < w.re) (h2 : 0 < w.im) : fc n w = zt n * fc n (-I * w) := by
  have e1 : w = (w.re : ℂ) + ((1 : ℤ) : ℂ) * (w.im : ℂ) * I := by push_cast; rw [one_mul]; exact (Complex.re_add_im w).symm
  have e2 : -I * w = (w.im : ℂ) + ((-1 : ℤ) : ℂ) * (w.re : ℂ) * I := by
    conv_lhs => rw [e1]
    push_cast; linear_combination (-(w.im : ℂ)) * Complex.I_sq
  rw [e2, fc_eq h1.le (Or.inr rfl)]
  conv_lhs => rw [e1, fc_eq h2.le (Or.inl rfl)]
  rw [zpow_one, zpow_neg_one]
  have := zt_ne (n := n)
  field_simp; ring

/-- the system coordinate of the flat coordinate `w` in the cone number `j` -/
noncomputable def sz (n : ℕ) (H : ℂ ≃ₜ ℂ) (j : ℤ) (w : ℂ) : ℂ := H.symm (((1 / 2 : ℝ) : ℂ) * zt n ^ j * fc n w)

variable {H : ℂ ≃ₜ ℂ} (hH : ∀ z, H z = Ph n z)

include hn hH

theorem sz_eq {z w : ℂ} {j : ℤ} (h : Ph n z = ((1 / 2 : ℝ) : ℂ) * zt n ^ j * fc n w) : z = sz n H j w := by
  unfold sz; rw [← h, ← hH, H.symm_apply_apply]

theorem H_rot (i : ℤ) (y : ℂ) : H.symm (zt n ^ i * y) = zt n ^ i * H.symm y := by
  apply H.injective
  rw [H.apply_symm_apply, hH, Ph_rot hn, ← hH, H.apply_symm_apply]

theorem sz_rot (j i : ℤ) (w : ℂ) : sz n H (j + i) w = zt n ^ i * sz n H j w := by
  unfold sz; rw [← H_rot hn hH, zpow_add₀ zt_ne]; congr 1; ring

theorem sz_two (j i : ℤ) (w : ℂ) : sz n H (j + 2 * n * i) w = sz n H j w ∨ sz n H (j + 2 * n * i) w = -sz n H j w := by
  rw [sz_rot hn hH, zpow_mul, zt_neg hn]
  rcases Int.even_or_odd i with h | h
  · left; rw [h.neg_one_zpow, one_mul]
  · right; rw [h.neg_one_zpow, neg_one_mul]

theorem sz_turn {w : ℂ} (h1 : 0 < w.re) (h2 : 0 < w.im) (j : ℤ) : sz n H j w = zt n * sz n H j (-I * w) := by
  have h := H_rot hn hH 1 (((1 / 2 : ℝ) : ℂ) * zt n ^ j * fc n (-I * w))
  rw [zpow_one] at h
  unfold sz; rw [← h, fc_turn h1 h2]; congr 1; ring

theorem sz_Ph (j : ℤ) (w : ℂ) : Ph n (sz n H j w) = ((1 / 2 : ℝ) : ℂ) * zt n ^ j * fc n w := by
  unfold sz; rw [← hH, H.apply_symm_apply]

theorem sz_pow {w : ℂ} (h : 0 ≤ w.re) (j : ℤ) : sz n H j w ^ n = ((1 / 2 : ℝ) : ℂ) * (zt n ^ j) ^ n * w := by
  obtain ⟨a, c, ha, hc, ε, hε, e⟩ := w_ac w h
  have h1 := sz_Ph hn hH j w
  rw [e, fc_eq hc hε] at h1
  have h2 := Ph_flat hn (by norm_num : (0 : ℝ) < 1 / 2) ha hc j hε h1
  rw [div_pow, div_eq_iff (pow_ne_zero _ (zp_ne j))] at h2
  rw [e, h2]; ring

theorem sz_ne {w : ℂ} (h : 0 < w.re) (j : ℤ) : sz n H j w ≠ 0 := by
  intro h0
  have h1 := sz_pow hn hH h.le j
  rw [h0, zero_pow (by omega)] at h1
  have h2 : w ≠ 0 := fun h' => by rw [h'] at h; exact lt_irrefl _ h
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (zp_ne j))) h2 h1.symm
  norm_num

omit hn hH in
theorem sz_cont (j : ℤ) : Continuous (sz n H j) := by
  unfold sz; exact H.symm.continuous.comp (continuous_const.mul fc_cont)

/-- at a positive real flat coordinate the point is on the ray -/
theorem sz_real {v : ℝ} (hv : 0 < v) (j : ℤ) : sz n H j v = zt n ^ j * (((v / 2) ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) := by
  have h5 : 0 ≤ (v / 2) ^ ((n : ℝ)⁻¹) := (Real.rpow_pos_of_pos (by positivity) _).le
  have h1 : Ph n (((v / 2) ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) = ((v / 2 : ℝ) : ℂ) := by
    have := Ph_eq hn 0 (s := (((v / 2) ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)) ⟨_, 0, h5, le_rfl, by simp⟩
    rw [zpow_zero, one_mul, one_mul, fs_real] at this
    rw [this, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  symm
  refine sz_eq hn hH ?_
  rw [Ph_rot hn, h1]
  have h2 : fc n (v : ℂ) = v := by
    have := fc_eq (n := n) (a := v) (c := 0) le_rfl (Or.inl rfl : (1 : ℤ) = 1 ∨ _)
    simpa using this
  rw [h2]; push_cast; ring

end Cx

end ONEP

open Topology Filter Set

namespace RANKONE

section Fan

open Complex F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP HOLM

open VIII11M (bk Lp SL Wn IsPC IsCl Fct Linked Enu IsG rr rv cl sg sg_ne lif)

open FUSSPL (IsPl dv lv sgv shk Fw)

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {m : ℕ} {st : B → B} {b : B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

variable (hs : ∀ i : B, i = b)

include hs

theorem flat_exp (hm : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {A : Set (Set ((ℤ × B) × V))} {x : B → ℤ × B}
    (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) :
    ∃ δ : ℤ, ∀ z w, FlatCo cs χ st m C y A x z w →
      ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ vc cs z b = ((1 / 2 : ℝ) : ℂ) * zt (m + 1) ^ (m * (x b).1 + 2 * (m + 1 : ℕ) * δ : ℤ) * (a + c * zt (m + 1) ^ ε) ∧ w b = a + ε * c * I := by
  have hM := irr (M := M) hs
  have hn : 1 ≤ m + 1 := by omega
  have hsum : ∀ {E : Type} [AddCommMonoid E] (F : B → E), ∑ i, F i = F b := fun F =>
    Finset.sum_eq_single b (fun j _ hj => absurd (hs j) hj) fun h => absurd (Finset.mem_univ _) h
  have hrot : ∀ (β : Bool) (p : ℤ × B) (v : V), co b (rr χ m β (p, v)) = zt (m + 1) ^ (m * p.1 + if β then 1 else 0 : ℤ) * (v b : ℂ) := fun β p v => by
    unfold VIII11M.rr
    rw [co_rot, zt_zpow]
    have e : Real.pi * ((m : ℝ) * (p.1 : ℝ) + if β then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2) = ((m * p.1 + if β then 1 else 0 : ℤ) : ℝ) * ph (m + 1) := by
      rw [ord2 χ hs]; unfold ph; cases β <;> (push_cast; field_simp)
    dsimp only
    rw [e]; unfold co; simp
  have yne : ∀ a ∈ C, y a b ≠ 0 := fun a ha => by
    have h1 := hA.el a.1 a ((VIII11M.mem_Wn χ).2 ⟨ha, le_rfl, by have := VIII11M.L_pos hM χ (m := m); linarith⟩)
    obtain ⟨e, he, h2⟩ := HOLA1.signs cs (bonds hs) (f a.1)
    rw [h1, h2]
    refine mul_ne_zero ?_ (lv_ne χ hs (hA.clu.1.pl a ha))
    rcases he b with h | h <;> rw [h] <;> norm_num
  have hx0 := hx.1 b
  obtain ⟨δ, hk⟩ : ∃ δ : ℤ, co b (rr χ m false (x b, y (x b))) = ((|y (x b) b| : ℝ) : ℂ) * zt (m + 1) ^ (m * (x b).1 + 2 * (m + 1 : ℕ) * δ : ℤ) := by
    rw [hrot]; simp only [Bool.false_eq_true, if_false, add_zero]
    rcases lt_or_gt_of_ne (yne _ hx0) with h | h
    · refine ⟨1, ?_⟩
      rw [mul_one, abs_of_neg h, zpow_add₀ zt_ne, zt_neg hn]; simp [mul_comm]
    · refine ⟨0, ?_⟩
      rw [mul_zero, add_zero, abs_of_pos h]; simp [mul_comm]
  have half : |y (x b) b| = 1 / 2 := by
    have pl := hA.clu.1.pl _ hx0
    have h1 := hA.el (x b).1 (x b) ((VIII11M.mem_Wn χ).2 ⟨hx0, le_rfl, by have := VIII11M.L_pos hM χ (m := m); linarith⟩)
    obtain ⟨e, he, h2⟩ := HOLA1.signs cs (bonds hs) (f (x b).1)
    have h3 : |y (x b) b| = |lv χ (x b) b| := by
      rw [h1, h2, abs_mul]
      rcases he b with h | h <;> rw [h] <;> simp
    have h4 := VIII11M.e1 (irr hs) χ (rfl : (x b).1 = (x b).1)
    rw [ite_eq_left rfl] at h4
    unfold bk at h4
    rw [ip1 hs, dv1 χ hs pl, Finsupp.smul_apply, smul_eq_mul] at h4
    rw [h3]
    have h5 := abs_nonneg (lv χ (x b) b)
    have h6 := sq_abs (lv χ (x b) b)
    have h7 : (|lv χ (x b) b| - 1 / 2) * (|lv χ (x b) b| + 1 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 h7 with h | h <;> linarith
  refine ⟨δ, ?_⟩
  rw [← half]
  generalize (m * (x b).1 + 2 * (m + 1 : ℕ) * δ : ℤ) = k at hk ⊢
  rintro z w ⟨D, y', f', A', x', G, lam, mu, hA', hL, hx', hG, hl, hmu, hz, hw⟩
  have hb := hx'.1 b
  set b' := x' b with hb'
  have hwin := VIII11M.lif_win hM χ (st := st) (m := m) (b'.1 - Lp χ m + 1) (x b)
  have ha' := VIII11M.lif_mem hM χ (st := st) hA.clu.1 (b'.1 - Lp χ m + 1) hx0
  set a' := lif χ st m (b'.1 - Lp χ m + 1) (x b) with ha
  have haC : a' ∈ C := ((VIII11M.mem_Wn χ).1 ha').1
  have hyb : y' b' = G a' b' • y a' := by
    rw [VIII11M.G_vec hM χ hm hst hA hA' hL hG hb, VIII11M.sum_Wn hM χ hst hA.clu.1 hx, hsum]
  have hd0 : 0 ≤ b'.1 - a'.1 := by linarith [hwin.2]
  have hd1 : b'.1 - a'.1 ≤ Lp χ m - 1 := by linarith [hwin.1]
  have pa := hA.clu.1.pl _ haC
  have pb := hA'.clu.1.pl _ hb
  obtain ⟨g, g1, g2, g3⟩ := VIII11M.lk_pair hM χ hm hst hA hA' hL haC hb hd0 hd1
  have g4 : b'.1 - a'.1 ≤ 2 := by
    rcases g3 with h | h
    · rw [ord2 χ hs] at h; exact_mod_cast h
    · exact absurd h (bk_ne χ hs pa pb)
  have par : a'.1 % 2 = b'.1 % 2 := by
    unfold IsPl at pa pb
    rw [hs a'.2] at pa; rw [hs b'.2] at pb
    have h := pa.symm.trans pb
    have := decide_eq_decide.1 h
    omega
  have hray : zt (m + 1) ^ (m * a'.1 : ℤ) * (y a' b : ℂ) = ((|y (x b) b| : ℝ) : ℂ) * zt (m + 1) ^ k := by
    rw [← hk]
    have h1 : co b (rr χ m false (a', y a')) = co b (rr χ m false (x b, y (x b))) := by
      obtain ⟨j, hj⟩ := VIII11M.lif_SL χ (st := st) (m := m) (b'.1 - Lp χ m + 1) (x b)
      rw [ha, hj, VIII11M.tw_all hM χ hst hA.clu.1 hA.tw hx0, VIII11M.rr_sh]
    rw [← h1, hrot]; simp
  obtain ⟨ε, hε, hGe, hεr⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ G a' b' = ε ∧ zt (m + 1) ^ (m * b'.1 + 1 : ℤ) * (ε : ℂ) = zt (m + 1) ^ (m * a'.1 : ℤ) * zt (m + 1) ^ ε := by
    have h0 := yne _ haC
    have h1 := congrArg (fun u : V => u b) hyb
    rw [Finsupp.smul_apply, smul_eq_mul] at h1
    have h2 : b'.1 = a'.1 ∨ b'.1 = a'.1 + 2 := by omega
    rcases h2 with h2 | h2
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · have h3 : b' = a' := Prod.ext h2 ((hs _).trans (hs _).symm)
        have h4 : y' b' = y a' := by rw [g1, g2, h3]
        rw [h4] at h1
        push_cast
        exact mul_right_cancel₀ h0 (by linarith)
      · rw [h2, zpow_add₀ zt_ne]; simp
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · have h3 : b' = (a'.1 + 2, a'.2) := Prod.ext h2 ((hs _).trans (hs _).symm)
        have h4 : y' b' = -y a' := by rw [g1, g2, h3, lv2 χ hs, map_neg]
        rw [h4, Finsupp.neg_apply] at h1
        push_cast
        exact mul_right_cancel₀ h0 (by linarith)
      · have h5 : (m * b'.1 + 1 : ℤ) = m * a'.1 + (2 * (m + 1 : ℕ) + -1) := by rw [h2]; push_cast; ring
        rw [h5, zpow_add₀ zt_ne, zpow_add₀ zt_ne, zt_neg hn]; simp
  refine ⟨lam b, mu b, hl b, hmu b, ε, hε, ?_, ?_⟩
  · have h1 : vc cs z b = lam b * co b (rr χ m false (x b, y (x b))) + mu b * co b (rr χ m true (b', y' b')) := by
      rw [vc_co, hz, hsum, hsum, co_add, co_smul, co_smul]
      unfold VIII11M.rf
      rw [Sum.elim_inl, Sum.elim_inr, VIII11M.rv_cl, VIII11M.rv_cl]
    rw [h1, hk, hrot, hyb, Finsupp.smul_apply, smul_eq_mul, hGe]
    rw [if_pos rfl]
    push_cast
    linear_combination (mu b * y a' b : ℂ) * hεr + (mu b * zt (m + 1) ^ ε : ℂ) * hray
  · have h1 : w b = (lam b : ℂ) + ((G a' b' * mu b : ℝ) : ℂ) * I := by
      rw [hw]; unfold cx VIII11M.Gm Matrix.mulVec dotProduct
      rw [hsum]; rfl
    rw [h1, hGe]; push_cast; ring

end Fan

end RANKONE

namespace RANKONE

section Fin1

open Complex F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP HOLM

open SOLM (IsSolm)

open VIII11M (Fct Enu)

open FUSSPL (Fw)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) {st : B → B} {b : B}

variable (hs : ∀ i : B, i = b)

include hs

theorem rank_one_ex (hm : 1 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : ∃ Φ : VC cs ≃ₜ VC cs, (∀ e, vc cs (Φ e) b = Ph (m + 1) (vc cs e b)) ∧ EXTENDM.IsHolForm cs χ st m Φ := by
  have h2 := bonds (M := M) hs
  have hn : 1 ≤ m + 1 := by omega
  obtain ⟨H, hH⟩ := Ph_homeo hn
  letI : Unique B := ⟨⟨b⟩, hs⟩
  have hdef : (default : B) = b := hs _
  let Φ : VC cs ≃ₜ VC cs := (vcH cs).trans (((Homeomorph.funUnique B ℂ).trans (H.trans (Homeomorph.funUnique B ℂ).symm)).trans (vcH cs).symm)
  have hΦ : ∀ e, vc cs (Φ e) b = Ph (m + 1) (vc cs e b) := fun e => by
    have h1 : vcH cs (Φ e) = (Homeomorph.funUnique B ℂ).symm (H (Homeomorph.funUnique B ℂ (vcH cs e))) := (vcH cs).apply_symm_apply _
    have h3 := congrFun h1 b
    rw [vcH_apply] at h3
    rw [h3, ← hH]
    show H (vcH cs e default) = _
    rw [hdef]; rfl
  have ext : ∀ {e e' : VC cs}, vc cs e b = vc cs e' b → e = e' := fun h => vc_inj cs (funext fun i => by rw [hs i]; exact h)
  have hθ : Real.pi / ((m : ℝ) * χ.order + 2) = ph (m + 1) := by rw [ord2 χ hs]; unfold ph; congr 1; push_cast; ring
  have hzc : ∀ e, vc cs (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) e) b = zt (m + 1) ^ (1 : ℤ) * vc cs e b := fun e => by
    rw [vc_co, vc_co, zpow_one]; unfold zc
    rw [LinearEquiv.symm_apply_apply, co_rot, hθ]; rfl
  have hcj : ∀ e, vc cs (cj cs e) b = (starRingEnd ℂ) (vc cs e b) := fun e => by
    rw [vc_co, vc_co]; unfold cj
    rw [LinearEquiv.symm_apply_apply]; unfold co; simp
  refine ⟨Φ, hΦ, ?_⟩
  unfold EXTENDM.IsHolForm
  refine ⟨ext ?_, fun g e => ext ?_, fun e => ext ?_, fun e => ext ?_, fun e => ?_, ?_⟩
  · have h0 : vc cs (toVC cs 0) b = 0 := by rw [vc_co, LinearEquiv.symm_apply_apply]; unfold co; simp
    rw [hΦ, h0, Ph_zero hn]
  · obtain ⟨ε, h1, h3⟩ := HOLA1.signs cs h2 g
    rw [hΦ, HOLA1.vc_smul cs h2 g h3, HOLA1.vc_smul cs h2 g h3, hΦ]
    rcases h1 b with h | h <;> rw [h]
    · simp
    · push_cast; rw [neg_one_mul, neg_one_mul, Ph_neg hn]
  · rw [hΦ, hcj, hcj, hΦ, Ph_conj hn]
  · rw [hΦ, hzc, hzc, hΦ, Ph_rot hn]
  · have h1 : ∀ e : VC cs, (e.2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs e)).re) ↔ ((vc cs e b).im = 0 ∧ 0 < (vc cs e b).re) := fun e => by
      have i1 : (vc cs e b).im = e.2 b := by unfold vc cx; simp
      refine and_congr ?_ ⟨fun h => by have := h b; rwa [HOLA1.pr_two h2] at this, fun h j => by rw [hs j, HOLA1.pr_two h2]; exact h⟩
      rw [i1]
      exact ⟨fun h => by rw [h]; rfl, fun h => funext fun i => by rw [hs i]; exact h⟩
    rw [h1, h1, hΦ]; exact Ph_real hn _
  · intro e he C y f A x hA hx _
    have he0 : vc cs e b ≠ 0 := (HOLA1.reg_two cs h2 e).1 he b
    obtain ⟨κ, hκ, k, hfl⟩ := flat_one χ hs hm hst hA hx
    have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    let c : ℂ := ((κ : ℂ) * (zt (m + 1) ^ k) ^ (m + 1))⁻¹
    have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero hκ' (pow_ne_zero _ (zp_ne k)))
    let G : (B → ℂ) → B → ℂ := fun z _ => c * z b ^ (m + 1)
    have hS : ∀ i, IsSolm cs χ m (fun z => G z i) (vc cs e) := fun i => sol_pow cs χ m hs hm c he0
    have hfd : ∀ w i, fderiv ℂ G (vc cs e) w i = c * ((m + 1 : ℕ) * vc cs e b ^ m) * w b := fun w i => by
      rw [fd_coord (fun i => (hS i).1.differentiableAt)]; exact fdP c m b _ w
    have hinj : Function.Injective (fderiv ℂ G (vc cs e)).toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun w hw0 => funext fun i => ?_
      have h1 : c * ((m + 1 : ℕ) * vc cs e b ^ m) * w b = 0 := by rw [← hfd w b]; exact congrFun hw0 b
      have h3 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
      rw [hs i]
      exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hc (mul_ne_zero h3 (pow_ne_zero _ he0)))
    have hinv : (fderiv ℂ G (vc cs e)).IsInvertible := by
      refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
      ext w; rfl
    refine ⟨G, Eventually.of_forall fun e' w hw => funext fun i => ?_, hS, hinv, fun f hf => SOLM.sol_span cs χ m (fun u hu => ?_) hf hS hinv⟩
    · obtain ⟨a, d, ha, hd, ε, hε, h1, h3⟩ := hfl _ _ hw
      rw [hΦ] at h1
      have h4 := Ph_flat hn hκ ha hd k hε h1
      rw [hs i, h3]
      show _ = c * vc cs e' b ^ (m + 1)
      rw [div_pow] at h4
      have h5 := pow_ne_zero (m + 1) (zp_ne (n := m + 1) k)
      rw [div_eq_iff h5] at h4
      rw [h4]
      show _ = ((κ : ℂ) * (zt (m + 1) ^ k) ^ (m + 1))⁻¹ * _
      field_simp
    · obtain ⟨j, h | h⟩ := (HOLA1.mem_iff cs h2 u.1).1 u.2
      · rw [h, HOLA1.pr_two h2, hs j]; exact he0
      · have h3 : 0 ≤ u.1 j := hu j
        rw [h, Finsupp.neg_apply, HOLA1.sr_self] at h3; linarith

end Fin1

end RANKONE

namespace ONEP

open Topology Filter Set Complex

open RANKONE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M (IsCl IsPC SL SL_trans SL_symm Fcs Fct Enu cl rv)

open PERC (Joint jp jp_iff)

open TUBE (Lab RotM)

open HOLM (FlatCo HolFormm)

open SOLM (IsSolm)

open ORTHM (IsFramem TFramem IsEdgeBasism)

open ODDPLAN (uS)

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B} {b : B}

theorem vc_symm (v : B → ℂ) : vc cs ((vcH cs).symm v) = v := (vcH_apply cs _).symm.trans ((vcH cs).apply_symm_apply v)

variable (hs : ∀ i : B, i = b)

include hs

omit [DecidableEq B] in
theorem hsum {E : Type} [AddCommMonoid E] (F : B → E) : ∑ i, F i = F b := by
  classical exact Finset.sum_eq_single b (fun j _ hj => absurd (hs j) hj) fun h => absurd (Finset.mem_univ _) h

theorem reg1 (e : VC cs) : e ∈ Reg cs ↔ vc cs e b ≠ 0 := (HOLA1.reg_two cs (bonds hs) e).trans ⟨fun h => h b, fun h i => by rw [hs i]; exact h⟩

theorem regext {e e' : Reg cs} (h : vc cs e.1 b = vc cs e'.1 b) : e = e' := Subtype.ext (vc_inj cs (funext fun i => by rw [hs i]; exact h))

/-- the regular point with the coordinate `z` (and `1` for `z = 0`) -/
noncomputable def mkR (cs : CoxeterSystem M W) (hs : ∀ i : B, i = b) (z : ℂ) : Reg cs := ⟨(vcH cs).symm fun _ => if z = 0 then 1 else z, (reg1 hs _).2 (by rw [vc_symm]; split_ifs with h; exacts [one_ne_zero, h])⟩

theorem mkR_vc {z : ℂ} (hz : z ≠ 0) : vc cs (mkR cs hs z).1 b = z := by
  show vc cs ((vcH cs).symm _) b = z
  rw [vc_symm, ite_eq_right hz]

theorem mkR_cont {z : ℂ} (hz : z ≠ 0) : ContinuousAt (mkR cs hs) z := by
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
  have h1 : ContinuousAt (fun z' : ℂ => (vcH cs).symm fun _ : B => z') z := ((vcH cs).symm.continuous.comp (continuous_pi fun _ => continuous_id)).continuousAt
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with z' hz'
  show _ = (vcH cs).symm _
  congr 1; funext _; exact (ite_eq_right hz').symm

/-- opposite points are in one orbit -/
theorem oc_neg (χ : Bicolouring cs) {e e' : Reg cs} (h : vc cs e'.1 b = -vc cs e.1 b) : oc cs e' = oc cs e := by
  refine (oc_eq cs).2 ⟨χ.prod false * χ.prod true, vc_inj cs (funext fun i => ?_)⟩
  rw [hs i, HOLA1.vc_smul cs (bonds hs) _ (ε := fun _ => -1) (fun v i => by rw [gg_neg χ hs]; simp) e.1 b, h]; push_cast; ring

theorem oc_pm (χ : Bicolouring cs) {e e' : Reg cs} (h : vc cs e'.1 b = vc cs e.1 b ∨ vc cs e'.1 b = -vc cs e.1 b) : oc cs e' = oc cs e := by
  rcases h with h | h
  · rw [regext hs h]
  · exact oc_neg hs χ h

theorem oc_pow {n : ℕ} (hev : Even n) {e e' : Reg cs} (h : oc cs e = oc cs e') : vc cs e.1 b ^ n = vc cs e'.1 b ^ n := by
  obtain ⟨g, hg⟩ := (oc_eq cs).1 h
  obtain ⟨ε, h1, h3⟩ := HOLA1.signs cs (bonds hs) g
  rw [← hg, HOLA1.vc_smul cs (bonds hs) g h3, mul_pow]
  rcases h1 b with h | h <;> rw [h]
  · simp
  · push_cast; rw [hev.neg_one_pow, one_mul]

/-- the orbit of the point with the flat coordinate `w` in the cone number `j` -/
noncomputable def Or (cs : CoxeterSystem M W) (hs : ∀ i : B, i = b) (m : ℕ) (H : ℂ ≃ₜ ℂ) (j : ℤ) (w : ℂ) : Orb cs := oc cs (mkR cs hs (sz (m + 1) H j w))

variable {H : ℂ ≃ₜ ℂ} (hH : ∀ z, H z = Ph (m + 1) z)

include hH in
theorem or_eq (χ : Bicolouring cs) {e : Reg cs} {j : ℤ} {w : ℂ} (hw : 0 < w.re) (h : vc cs e.1 b = sz (m + 1) H j w ∨ vc cs e.1 b = -sz (m + 1) H j w) : oc cs e = Or cs hs m H j w := by
  have h0 := sz_ne (Nat.le_add_left 1 m) hH hw j
  refine oc_pm hs χ ?_
  rw [mkR_vc hs h0]; exact h

include hH in
theorem or_two (χ : Bicolouring cs) {j i : ℤ} {w : ℂ} (hw : 0 < w.re) : Or cs hs m H (j + 2 * (m + 1 : ℕ) * i) w = Or cs hs m H j w := by
  refine or_eq hs hH χ hw ?_
  rw [mkR_vc hs (sz_ne (Nat.le_add_left 1 m) hH hw _)]
  exact sz_two (Nat.le_add_left 1 m) hH j i w

include hH in
theorem or_cont {j : ℤ} {w : ℂ} (hw : 0 < w.re) : ContinuousAt (Or cs hs m H j) w :=
  (oc_cont cs).continuousAt.comp (ContinuousAt.comp (g := mkR cs hs) (f := sz (m + 1) H j) (mkR_cont hs (sz_ne (Nat.le_add_left 1 m) hH hw j)) (sz_cont j).continuousAt)

/-- the coordinate of the flat structure at the places of the time `t` -/
noncomputable def gt (b : B) (m : ℕ) (t : ℤ) (z : B → ℂ) : B → ℂ := fun _ => (2 * ((zt (m + 1) ^ (m * t : ℤ)) ^ (m + 1))⁻¹) * z b ^ (m + 1)

omit hs in
theorem gt_ne (t : ℤ) : (2 * ((zt (m + 1) ^ (m * t : ℤ)) ^ (m + 1))⁻¹ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero _ (zp_ne _)))

/-- `z ↦ c z^(m+1)` is a frame -/
theorem frame (χ : Bicolouring cs) (hm : 1 ≤ m) {c : ℂ} (hc : c ≠ 0) (e : Reg cs) : IsFramem cs χ m (fun z _ => c * z b ^ (m + 1)) e := by
  have he0 : vc cs e.1 b ≠ 0 := (reg1 hs _).1 e.2
  let G : (B → ℂ) → B → ℂ := fun z _ => c * z b ^ (m + 1)
  have hS : ∀ i, IsSolm cs χ m (fun z => G z i) (vc cs e.1) := fun i => sol_pow cs χ m hs hm c he0
  have hfd : ∀ w i, fderiv ℂ G (vc cs e.1) w i = c * ((m + 1 : ℕ) * vc cs e.1 b ^ m) * w b := fun w i => by
    rw [fd_coord (fun i => (hS i).1.differentiableAt)]; exact fdP c m b _ w
  have hinj : Function.Injective (fderiv ℂ G (vc cs e.1)).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun w hw0 => funext fun i => ?_
    have h1 : c * ((m + 1 : ℕ) * vc cs e.1 b ^ m) * w b = 0 := by rw [← hfd w b]; exact congrFun hw0 b
    have h3 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    rw [hs i]
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hc (mul_ne_zero h3 (pow_ne_zero _ he0)))
  exact ⟨hS, (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, by ext w; rfl⟩

/-- the real form: the real multiples of `uS_b z^(m+1)` -/
def RR (χ : Bicolouring cs) (b : B) (m : ℕ) (e : Reg cs) : Set ((B → ℂ) → ℂ) := {f | ∃ r : ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = r * (uS χ m b * z b ^ (m + 1))}

omit hs in
theorem uS_ne (j : B) : uS χ m j ≠ 0 := by unfold uS; split_ifs <;> simp

omit hs in
theorem nhds_vc (e : VC cs) {P : (B → ℂ) → Prop} : (∀ᶠ z in 𝓝 (vc cs e), P z) ↔ ∀ᶠ e' in 𝓝 e, P (vc cs e') := by
  have h := (vcH cs).map_nhds_eq e
  rw [vcH_apply] at h
  rw [← h, Filter.eventually_map]
  exact eventually_congr (Eventually.of_forall fun e' => by rw [vcH_apply])

theorem RR_real (hm : 1 ≤ m) : HREALM.IsRealFormm cs χ m (RR χ b m) := by
  refine ⟨fun e => ⟨_, frame hs χ hm (uS_ne (χ := χ) (m := m) b) e, Eventually.of_forall fun e' f => ⟨fun ⟨r, hr⟩ => ⟨fun _ => r, hr.mono fun z hz => ?_⟩, fun ⟨c, hc⟩ => ⟨c b, hc.mono fun z hz => ?_⟩⟩⟩, fun g e f f' ⟨r, hr⟩ h => ?_⟩
  · rw [hsum hs, hz]
  · rw [hz, hsum hs]
  · obtain ⟨ε, h1, h3⟩ := HOLA1.signs cs (bonds hs) g
    refine ⟨r * ε b ^ (m + 1), (nhds_vc e.1).2 ?_⟩
    have h4 : ∀ᶠ e' in 𝓝 e.1, f (vc cs (g • e')) = r * (uS χ m b * vc cs (g • e') b ^ (m + 1)) :=
      (continuous_const_smul g).continuousAt.eventually ((nhds_vc (g • e).1).1 hr)
    filter_upwards [h, h4] with e' a1 a2
    rw [a1, a2, HOLA1.vc_smul cs (bonds hs) g h3, mul_pow]; push_cast; ring

theorem RR_span : FLOWM.SpanOn cs (uS χ m) (fun _ z => z b ^ (m + 1)) (RR χ b m) := fun e _ f =>
  ⟨fun ⟨r, hr⟩ => ⟨fun _ => r, hr.mono fun z hz => by rw [hsum hs, hz]⟩, fun ⟨c, hc⟩ => ⟨c b, hc.mono fun z hz => by rw [hz, hsum hs]⟩⟩

omit hs in
/-- a power of `i` with an even exponent is a real sign -/
theorem I_two (j : ℤ) : ∃ r : ℝ, r ≠ 0 ∧ (Complex.I ^ (2 * j) : ℂ) = r := by
  rw [zpow_mul, zpow_ofNat, Complex.I_sq]
  rcases Int.even_or_odd j with h | h
  · exact ⟨1, one_ne_zero, by rw [h.neg_one_zpow]; simp⟩
  · exact ⟨-1, by norm_num, by rw [h.neg_one_zpow]; simp⟩

omit hs in
/-- the coordinates `gt t` belong to the real form, `t` the time of a place -/
theorem gt_real {t : ℤ} (ht : IsPl χ (t, b)) (e : Reg cs) (i : B) : (fun z => gt b m t z i) ∈ RR χ b m e := by
  have h0 : (zt (m + 1) ^ (m * t : ℤ)) ^ (m + 1) = Complex.I ^ (m * t : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zt_pow (Nat.le_add_left 1 m)]
  have hI : ∀ j : ℤ, (Complex.I ^ j : ℂ) ≠ 0 := fun j => zpow_ne_zero _ Complex.I_ne_zero
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (2 * (Complex.I ^ (m * t : ℤ))⁻¹ : ℂ) = r * uS χ m b := by
    unfold IsPl at ht; dsimp only at ht
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · obtain ⟨r, r0, hr⟩ := I_two (m * (t / 2))
      have e1 : (m * t : ℤ) = 2 * (m * (t / 2)) := by
        have : t = 2 * (t / 2) := by omega
        conv_lhs => rw [this]
        ring
      have e2 : uS χ m b = 1 := by unfold uS; rw [ite_eq_right (by rw [ht, h]; decide)]
      exact ⟨2 * r⁻¹, by rw [e1, hr, e2]; push_cast; ring⟩
    · obtain ⟨r, r0, hr⟩ := I_two (m * (t / 2) + m)
      have e1 : (2 * (m * (t / 2) + m) : ℤ) = m * t + m := by
        have : t = 2 * (t / 2) + 1 := by omega
        conv_rhs => rw [this]
        ring
      have e2 : uS χ m b = Complex.I ^ m := by unfold uS; rw [ite_eq_left (by rw [ht, h]; decide)]
      rw [e1, zpow_add₀ Complex.I_ne_zero, zpow_natCast] at hr
      refine ⟨2 * r⁻¹, ?_⟩
      rw [e2]; push_cast
      have h1 := hI (m * t)
      have h2 : (Complex.I ^ m : ℂ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
      rw [← hr, mul_inv]; field_simp
  exact ⟨r, Eventually.of_forall fun z => by unfold gt; rw [h0, hr]; ring⟩

end Main

end ONEP

namespace ONEP

open Topology Filter Set Complex

open RANKONE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M (IsCl IsPC SL SL_trans SL_symm Fcs Fct Enu cl rv)

open PERC (Joint jp jp_iff)

open TUBE (Lab RotM)

open HOLM (FlatCo HolFormm)

open SOLM (IsSolm)

open ORTHM (IsFramem TFramem IsEdgeBasism)

open ODDPLAN (uS)

section Belts

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B} {b : B}

variable (hs : ∀ i : B, i = b)

include hs

variable {H : ℂ ≃ₜ ℂ} (hH : ∀ z, H z = Ph (m + 1) z)

open Classical in
/-- the belt tubes in rank one -/
noncomputable def HB (cs : CoxeterSystem M W) (hs : ∀ i : B, i = b) (m : ℕ) (H : ℂ ≃ₜ ℂ) (C : Set (ℤ × B)) (p : ℤ × B → ℂ) : Orb cs :=
  if h : ∃ t : ℤ, (t, b) ∈ C then Or cs hs m H (m * h.choose) (p (h.choose, b)) else oc cs (mkR cs hs 1)

omit hs in
theorem mem_J {s t : ℤ} (ht : IsPl χ (t, b)) (h : t = s ∨ t = s + 1) : (t, b) ∈ Joint χ st m s ∅ := by
  refine ⟨(t, b), ht, ?_, ⟨0, by unfold shk; simp⟩⟩
  rcases h with rfl | rfl
  · exact Or.inr (Or.inl ⟨rfl, fun h => h⟩)
  · exact Or.inl rfl

section St

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hH hst

theorem HB_eq (hm : 1 ≤ m) {s t : ℤ} (ht : (t, b) ∈ Joint χ st m s ∅) {p : ℤ × B → ℂ} (hl : Lab χ st m (Joint χ st m s ∅) p) (hp : 0 < (p (t, b)).re) :
    HB cs hs m H (Joint χ st m s ∅) p = Or cs hs m H (m * t) (p (t, b)) := by
  have hM := irr (M := M) hs
  have h : ∃ t : ℤ, (t, b) ∈ Joint χ st m s ∅ := ⟨t, ht⟩
  have hC := (PERC.joint_cl hM χ hm hst s ∅).1
  have h1 : SL χ st m (t, b) (h.choose, b) := by
    obtain ⟨i, hi, -⟩ := (ODDEND.jp_enu hM χ hm hst s ∅).2 _ ht
    obtain ⟨i', hi', -⟩ := (ODDEND.jp_enu hM χ hm hst s ∅).2 _ h.choose_spec
    rw [hs i] at hi; rw [hs i'] at hi'
    exact SL_trans hM χ hst (SL_symm hM χ hst hi) hi'
  have h2 : p (h.choose, b) = p (t, b) := TUBE.lab_SL hM χ hst hC hl ht h1
  unfold HB
  rw [dite_eq_left h, h2]
  obtain ⟨k, hk⟩ := h1
  have h3 : h.choose = t + k * (m * χ.order + 2) := congrArg Prod.fst hk
  have h4 : (m * h.choose : ℤ) = m * t + 2 * (m + 1 : ℕ) * (m * k) := by rw [h3, ord2 χ hs]; push_cast; ring
  rw [h4]
  exact or_two hs hH χ hp

variable {Φ : VC cs ≃ₜ VC cs} (hΦ : ∀ e, vc cs (Φ e) b = Ph (m + 1) (vc cs e b))

section Fc

include hΦ

theorem fct_sz (hm : 1 ≤ m) {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {x : B → ℤ × B} (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) :
    ∃ δ : ℤ, ∀ (e : VC cs) w, FlatCo cs χ st m C y A x (Φ e) w → 0 ≤ (w b).re ∧ vc cs e b = sz (m + 1) H (m * (x b).1 + 2 * (m + 1 : ℕ) * δ) (w b) := by
  obtain ⟨δ, h⟩ := flat_exp χ hs hm hst hA hx
  refine ⟨δ, fun e w hw => ?_⟩
  obtain ⟨a, c, ha, hc, ε, hε, h1, h2⟩ := h _ _ hw
  rw [hΦ] at h1
  refine ⟨?_, sz_eq (Nat.le_add_left 1 m) hH ?_⟩
  · rw [h2]; rcases hε with rfl | rfl <;> simpa using ha
  · rw [h1, h2, fc_eq hc hε]

theorem fct_or (hm : 1 ≤ m) {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {x : B → ℤ × B} (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) {e : Reg cs} {w : B → ℂ}
    (h : FlatCo cs χ st m C y A x (Φ e.1) w) (hw : 0 < (w b).re) : oc cs e = Or cs hs m H (m * (x b).1) (w b) := by
  obtain ⟨δ, h1⟩ := fct_sz hs hH hst hΦ hm hA hx
  refine or_eq hs hH χ hw ?_
  rw [(h1 e.1 w h).2]; exact sz_two (Nat.le_add_left 1 m) hH _ _ _

theorem fct_gt (hm : 1 ≤ m) (hev : Even (m + 1)) {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {x : B → ℤ × B} (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) {e : VC cs} {w : B → ℂ}
    (h : FlatCo cs χ st m C y A x (Φ e) w) : w = gt b m (x b).1 (vc cs e) := by
  obtain ⟨δ, h1⟩ := fct_sz hs hH hst hΦ hm hA hx
  obtain ⟨h0, h2⟩ := h1 e w h
  have h3 : vc cs e b ^ (m + 1) = ((1 / 2 : ℝ) : ℂ) * (zt (m + 1) ^ (m * (x b).1 : ℤ)) ^ (m + 1) * w b := by
    rcases sz_two (Nat.le_add_left 1 m) hH (m * (x b).1) δ (w b) with h3 | h3
    · rw [h2, h3]; exact sz_pow (Nat.le_add_left 1 m) hH h0 _
    · rw [h2, h3, hev.neg_pow]; exact sz_pow (Nat.le_add_left 1 m) hH h0 _
  funext i; rw [hs i]; unfold gt; rw [h3]
  have := pow_ne_zero (m + 1) (zp_ne (n := m + 1) (m * (x b).1))
  push_cast; field_simp

end Fc

omit hst in
theorem or_flm (hm : 1 ≤ m) (hev : Even (m + 1)) {t : ℤ} (ht : IsPl χ (t, b)) {w : B → ℂ} (hw : w ∈ ODDEND.RP B) : RAYM.Flm cs χ m (RR χ b m) (fun u => Or cs hs m H (m * t) (u b)) w := by
  have ho : IsOpen (ODDEND.RP B) := by
    have : ODDEND.RP B = ⋂ j : B, {w : B → ℂ | 0 < (w j).re} := by ext; simp [ODDEND.RP]
    rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))
  refine ⟨ODDEND.RP B, ho, hw, fun u hu => (ContinuousAt.comp (g := Or cs hs m H (m * t)) (f := fun u : B → ℂ => u b) (or_cont hs hH (hu b)) (continuous_apply b).continuousAt).continuousWithinAt, fun u hu e he =>
    ⟨gt b m t, ⟨he, frame hs χ hm (gt_ne t) e, ?_⟩, fun i => gt_real ht e i⟩⟩
  have h1 : ∀ᶠ p : (B → ℂ) × Reg cs in 𝓝 (u, e), p.1 ∈ ODDEND.RP B := continuous_fst.continuousAt.eventually (ho.mem_nhds hu)
  filter_upwards [h1] with p hp hpe
  have h2 := oc_pow hs hev hpe
  rw [mkR_vc hs (sz_ne (Nat.le_add_left 1 m) hH (hp b) _), sz_pow (Nat.le_add_left 1 m) hH (hp b).le] at h2
  funext i; rw [hs i]; unfold gt; rw [← h2]
  have := pow_ne_zero (m + 1) (zp_ne (n := m + 1) (m * t))
  push_cast; field_simp

omit hH hst in
theorem rot_of (χ : Bicolouring cs) {z z' : ℂ} (hz : z ≠ 0) (h : z' = zt (m + 1) * z ∨ z' = -(zt (m + 1) * z)) : RotM cs χ m (oc cs (mkR cs hs z)) (oc cs (mkR cs hs z')) := by
  have hθ : Real.pi / ((m : ℝ) * χ.order + 2) = ph (m + 1) := by rw [ord2 χ hs]; unfold ph; congr 1; push_cast; ring
  have h1 : vc cs (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (mkR cs hs z).1) b = zt (m + 1) * z := by
    conv_rhs => rw [← mkR_vc (cs := cs) hs hz]
    rw [vc_co, vc_co]; unfold zc
    rw [LinearEquiv.symm_apply_apply, co_rot, hθ]; rfl
  have h2 : zt (m + 1) * z ≠ 0 := mul_ne_zero zt_ne hz
  have hz' : z' ≠ 0 := by rcases h with h | h <;> rw [h]; exacts [h2, neg_ne_zero.2 h2]
  refine ⟨mkR cs hs z, ⟨zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (mkR cs hs z).1, (reg1 hs _).2 (by rw [h1]; exact h2)⟩, rfl, oc_pm hs χ ?_, rfl⟩
  rw [mkR_vc hs hz']
  show z' = vc cs (zc cs _ (mkR cs hs z).1) b ∨ z' = -vc cs (zc cs _ (mkR cs hs z).1) b
  rw [h1]; exact h

open Classical in
/-- **THE FIT** -/
theorem fit (hm : 1 ≤ m) (s : ℤ) (c : B → B → ℝ) (p p' : ℤ × B → ℂ) (hl : Lab χ st m (Joint χ st m s ∅) p) (hl' : Lab χ st m (Joint χ st m (s + 1) ∅) p') (a1 : ∀ k, IsPl χ (s, k) → p' (s + 2, k) = -p (s, k))
    (a2 : ∀ e, IsPl χ (s + 1, e) → p' (s + 1, e) = p (s + 1, e) + ∑ k, if IsPl χ (s, k) then (c e k : ℂ) * p (s, k) else 0) (a3 : ∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) (a4 : ∀ k, IsPl χ (s, k) → (p (s, k)).im < 0)
    (a5 : ∀ e, IsPl χ (s + 1, e) → 0 < (p' (s + 1, e)).im) : RotM cs χ m (HB cs hs m H (Joint χ st m (s + 1) ∅) fun a => -I * p' a) (HB cs hs m H (Joint χ st m s ∅) p) := by
  have hn := Nat.le_add_left 1 m
  have hl2 : Lab χ st m (Joint χ st m (s + 1) ∅) fun a => -I * p' a := fun a ha => by show -I * _ = _; rw [hl' a ha]
  have hre : ∀ z : ℂ, (-I * z).re = z.im := fun z => by simp
  by_cases h : IsPl χ (s, b)
  ·
    have h2 : IsPl χ (s + 2, b) := by unfold IsPl at h ⊢; dsimp only at h ⊢; rw [h]; congr 1; rw [show (s + 2) % 2 = s % 2 by omega]
    have m1 := mem_J (st := st) (m := m) (s := s) h (Or.inl rfl)
    have m2 := mem_J (st := st) (m := m) (s := s + 1) h2 (Or.inr (by ring))
    set w := p (s, b) with hw
    have w1 : 0 < w.re := a3 _ m1
    have w2 : w.im < 0 := a4 b h
    have e1 : -I * p' (s + 2, b) = I * w := by rw [a1 b h]; ring
    have w3 : 0 < (I * w).re := by simpa using w2
    have w4 : 0 < (I * w).im := by simpa using w1
    rw [HB_eq hs hH hst hm m1 hl w1, HB_eq hs hH hst hm m2 hl2 (by rw [e1]; exact w3)]
    rw [e1]
    refine rot_of hs χ (sz_ne hn hH w3 _) ?_
    have k1 : (m * (s + 2) : ℤ) = (m * s + (-2)) + 2 * (m + 1 : ℕ) * 1 := by push_cast; ring
    have k2 : sz (m + 1) H (m * s) (I * w) = zt (m + 1) * sz (m + 1) H (m * s) w := by
      rw [sz_turn hn hH w3 w4]; congr 2; linear_combination (-w) * Complex.I_sq
    have k3 : zt (m + 1) * (zt (m + 1) ^ (-2 : ℤ) * (zt (m + 1) * sz (m + 1) H (m * s) w)) = sz (m + 1) H (m * s) w := by
      have h0 := zt_ne (n := m + 1)
      rw [zpow_neg, zpow_ofNat]; field_simp
    rw [k1]
    rcases sz_two hn hH (m * s + (-2)) 1 (I * w) with k | k
    · left; rw [k, sz_rot hn hH, k2, k3]
    · right; rw [k, sz_rot hn hH, k2, mul_neg, k3, neg_neg]
  ·
    have h2 : IsPl χ (s + 1, b) := by
      unfold IsPl at h ⊢; dsimp only at h ⊢
      rcases Int.emod_two_eq_zero_or_one s with h' | h'
      · rw [show (s + 1) % 2 = 1 by omega]; rw [h'] at h; simpa using h
      · rw [show (s + 1) % 2 = 0 by omega]; rw [h'] at h; simpa using h
    have m1 := mem_J (st := st) (m := m) (s := s) h2 (Or.inr rfl)
    have m2 := mem_J (st := st) (m := m) (s := s + 1) h2 (Or.inl rfl)
    have e1 : p' (s + 1, b) = p (s + 1, b) := by rw [a2 b h2, hsum hs, ite_eq_right h, add_zero]
    have w1 : 0 < (p (s + 1, b)).re := a3 _ m1
    have w2 : 0 < (p (s + 1, b)).im := by rw [← e1]; exact a5 b h2
    rw [HB_eq hs hH hst hm m1 hl w1, HB_eq hs hH hst hm m2 hl2 (by rw [hre, e1]; exact w2)]
    rw [e1]
    exact rot_of hs χ (sz_ne hn hH (by rw [hre]; exact w2) _) (Or.inl (sz_turn hn hH w1 w2 _))

end St

end Belts

end ONEP

namespace ONEP

open Topology Filter Set Complex

open RANKONE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M (IsCl IsPC SL SL_trans SL_symm Fcs Fct Enu cl rv)

open PERC (Joint jp jp_iff)

open TUBE (Lab RotM)

open HOLM (FlatCo HolFormm)

open SOLM (IsSolm)

open ORTHM (IsFramem TFramem IsEdgeBasism)

open ODDPLAN (uS)

section Anch

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B} {b : B}

variable (hs : ∀ i : B, i = b)

include hs

omit hs in
/-- the coordinate of the lift of the family at the chamber -/
noncomputable def XX (χ : Bicolouring cs) (b : B) (m : ℕ) (a : (B → ℝ) × ℂ) : ℂ := (if χ.colour b = true then Complex.exp (a.2 / (m + 1 : ℕ)) else 1) * (((a.1 b / 2) ^ (((m + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ)

omit hs in
theorem XX_ne {a : (B → ℝ) × ℂ} (ha : 0 < a.1 b) : XX χ b m a ≠ 0 := by
  unfold XX
  refine mul_ne_zero (by split_ifs <;> simp) ?_
  exact_mod_cast (Real.rpow_pos_of_pos (by positivity : 0 < a.1 b / 2) _).ne'

omit hs in
theorem XX_cont {a : (B → ℝ) × ℂ} (ha : 0 < a.1 b) : ContinuousAt (XX χ b m) a := by
  unfold XX
  refine ContinuousAt.mul (by split_ifs <;> fun_prop) (Complex.continuous_ofReal.continuousAt.comp ?_)
  exact ContinuousAt.rpow_const (((continuous_apply b).comp continuous_fst).div_const 2).continuousAt (Or.inl (by positivity : a.1 b / 2 ≠ 0))

omit hs in
theorem XX_pow {a : (B → ℝ) × ℂ} (ha : 0 < a.1 b) : ((2 : ℝ) : ℂ) * XX χ b m a ^ (m + 1) = ODDPLAN.FamS χ a b := by
  have h1 : (((a.1 b / 2) ^ (((m + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) ^ (m + 1) = ((a.1 b / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  unfold XX ODDPLAN.FamS
  rw [mul_pow, h1]
  split_ifs with h
  · rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast (by omega : m + 1 ≠ 0))]; push_cast; ring
  · push_cast; ring

/-- the lift of the family over the chamber and its strip -/
theorem XX_lift (hm : 1 ≤ m) : ODDPLAN.IsLiftOn cs χ m (ODDPLAN.FamS χ) (ODDPLAN.Orth B ×ˢ ODDPLAN.Strip m) fun a => mkR cs hs (XX χ b m a) := by
  refine ⟨fun a ha => (ContinuousAt.comp (g := mkR cs hs) (f := XX χ b m) (mkR_cont hs (XX_ne (ha.1 b))) (XX_cont (ha.1 b))).continuousWithinAt, fun a ha =>
    ⟨fun z _ => ((2 : ℝ) : ℂ) * z b ^ (m + 1), frame hs χ hm (by norm_num) _, ?_⟩⟩
  have h1 : ∀ᶠ a' : (B → ℝ) × ℂ in 𝓝 a, 0 < a'.1 b := ((continuous_apply b).comp continuous_fst).continuousAt.eventually (lt_mem_nhds (ha.1 b))
  filter_upwards [h1] with a' ha'
  funext i
  rw [hs i, mkR_vc hs (XX_ne ha')]; exact XX_pow ha'

/-- at real `σ` the lift is in the open chamber -/
theorem XX_real {v : B → ℝ} (hv : v ∈ ODDPLAN.Orth B) (s : ℝ) :
    ∃ y ∈ OBEDGE.oCh M, vc cs (mkR cs hs (XX χ b m (v, (s : ℂ)))).1 = OBEDGE.re2c y ∧ ∀ j, ((2 : ℝ) : ℂ) * (fun (_ : B) (z : B → ℂ) => z b ^ (m + 1)) j (OBEDGE.re2c y) = ODDPLAN.FamS χ (v, (s : ℂ)) j := by
  let r : ℝ := (if χ.colour b = true then Real.exp (s / (m + 1 : ℕ)) else 1) * (v b / 2) ^ (((m + 1 : ℕ) : ℝ)⁻¹)
  have hr : 0 < r := mul_pos (by split_ifs; exacts [Real.exp_pos _, one_pos]) (Real.rpow_pos_of_pos (half_pos (hv b)) _)
  have e : XX χ b m (v, (s : ℂ)) = (r : ℂ) := by
    unfold XX; dsimp only [r]
    split_ifs <;> push_cast <;> rfl
  refine ⟨fun _ => r, fun j => ?_, funext fun i => ?_, fun j => ?_⟩
  · have h1 := HOLA1.pr_two (bonds (M := M) hs) j (OBEDGE.re2c fun _ => r)
    rw [LIFTM.pr_real] at h1
    have h2 : OBEDGE.prR M (simpleRoot j) (fun _ => r) = r := Complex.ofReal_injective h1
    rw [h2]; exact hr
  · rw [hs i, mkR_vc hs (XX_ne (hv b)), e]; rfl
  · have h1 := XX_pow (χ := χ) (m := m) (a := (v, (s : ℂ))) (hv b)
    rw [hs j, ← h1, e]; rfl

variable {H : ℂ ≃ₜ ℂ} (hH : ∀ z, H z = Ph (m + 1) z) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hH hst

/-- **the anchor** -/
theorem anchor (hm : 1 ≤ m) {v : B → ℝ} (hv : v ∈ ODDPLAN.Orth B) {q : ℤ × B → ℂ} (hl : Lab χ st m (Joint χ st m 0 ∅) q) (q0 : ∀ j, χ.colour j = false → q (0, j) = v j) (q1 : ∀ j, χ.colour j = true → q (1, j) = v j) :
    HB cs hs m H (Joint χ st m 0 ∅) q = oc cs (mkR cs hs (XX χ b m (v, ODDPLAN.centre m m))) := by
  have hn := Nat.le_add_left 1 m
  by_cases h : χ.colour b = true
  · have h1 : IsPl χ (1, b) := by unfold IsPl; dsimp only; rw [h]; rfl
    have m1 := mem_J (st := st) (m := m) (s := 0) h1 (Or.inr rfl)
    have e1 := q1 b h
    rw [HB_eq hs hH hst hm m1 hl (by rw [e1]; exact hv b), e1]
    unfold Or; congr 2
    rw [sz_real hn hH (hv b)]
    unfold XX; rw [ite_eq_left h]; congr 1
    rw [zt_zpow]; congr 1
    unfold ODDPLAN.centre ph
    have : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    push_cast at this ⊢; field_simp; ring
  · have h' : χ.colour b = false := by simpa using h
    have h1 : IsPl χ (0, b) := by unfold IsPl; dsimp only; rw [h']; rfl
    have m1 := mem_J (st := st) (m := m) (s := 0) h1 (Or.inl rfl)
    have e1 := q0 b h'
    rw [HB_eq hs hH hst hm m1 hl (by rw [e1]; exact hv b), e1]
    unfold Or; congr 2
    rw [sz_real hn hH (hv b)]
    unfold XX; rw [ite_eq_right h, mul_zero, zpow_zero]

/-- **THE BELTS IN RANK ONE** -/
theorem belts (hm : 1 ≤ m) (hev : Even (m + 1)) : ODDPLAN.IsBelts cs χ st m (RR χ b m) (HB cs hs m H) := by
  have hM := irr (M := M) hs
  have hn := Nat.le_add_left 1 m
  have h2 := bonds (M := M) hs
  refine ⟨RR_real hs hm, fun s => ?_, fun s c hc p p' hl hl' a1 a2 a3 a4 a5 => fit hs hH hst hm s c p p' hl hl' a1 a2 a3 a4 a5, ?_⟩
  · have hj : jp χ s ∅ b = ((jp χ s ∅ b).1, b) := Prod.ext rfl (PERC.jp_snd χ s ∅ b)
    have hJ := (ODDEND.jp_enu hM χ hm hst s ∅).1 b
    refine ⟨fun u => Or cs hs m H (m * (jp χ s ∅ b).1) (u b), fun w hw => or_flm hs hH hm hev (hj ▸ (PERC.joint_cl hM χ hm hst s ∅).1.pl _ hJ) hw, fun p hl hp => ?_⟩
    have h1 := HB_eq hs hH hst hm (s := s) (t := (jp χ s ∅ b).1) (hj ▸ hJ) hl (by rw [← hj]; exact hp _ hJ)
    rw [h1, ← hj]
  · obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
    have hw : ω b b = 1 := by
      have h := hω b b
      rw [ite_eq_left rfl] at h
      rw [← HOLA1.form_simple h2 b (ω b)]; exact h
    refine ⟨ω, fun _ z => z b ^ (m + 1), fun _ => 2, fun a => mkR cs hs (XX χ b m a), hω, ⟨fun j => ⟨fun z hz => ?_, ((continuous_apply b).pow _).continuousOn⟩, fun i j => ?_⟩, fun _ => two_pos, RR_span hs, XX_lift hs hm, fun v hv s => XX_real hs hv s,
      fun v hv q hl q0 q1 => anchor hs hH hst hm hv hl q0 q1⟩
    · have hz0 : z b ≠ 0 := fun h0 => by
        have h1 : 0 < (pr M (simpleRoot b) z).re := hz b
        rw [HOLA1.pr_two h2, h0] at h1; exact lt_irrefl _ h1
      have h1 := sol_pow cs χ m hs hm 1 hz0
      simpa using h1
    · rw [ite_eq_left ((hs i).trans (hs j).symm), hs i]
      show (((ω b b : ℝ) : ℂ)) ^ (m + 1) = 1
      rw [hw]; simp

variable {Φ : VC cs ≃ₜ VC cs} (hΦ : ∀ e, vc cs (Φ e) b = Ph (m + 1) (vc cs e b))

include hΦ

omit hH hst in
theorem reg_iff (hm : 1 ≤ m) (e : VC cs) : e ∈ Reg cs ↔ Φ e ∈ Reg cs := by
  have hn := Nat.le_add_left 1 m
  rw [reg1 hs, reg1 hs, hΦ]
  refine not_congr ⟨fun h => by rw [h, Ph_zero hn], fun h => (Ph_bij hn).1 (by rw [h, Ph_zero hn])⟩

/-- the map is the belt tube over the star of each facet over a belt cluster -/
theorem sees (hm : 1 ≤ m) (s : ℤ) {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {x : B → ℤ × B} (hA : Fct χ st m (Joint χ st m s ∅) y f A) (hx : Enu χ st m (Joint χ st m s ∅) x) (e : Reg cs) (w : B → ℂ)
    (h : FlatCo cs χ st m (Joint χ st m s ∅) y A x (Φ e.1) w) (hw : ∀ i, 0 < (w i).re) (p : ℤ × B → ℂ) (hl : Lab χ st m (Joint χ st m s ∅) p) (hp : ∀ i, p (x i) = w i) : HB cs hs m H (Joint χ st m s ∅) p = oc cs e := by
  have hx1 : x b = ((x b).1, b) := Prod.ext rfl (hs _)
  have h1 := HB_eq hs hH hst hm (s := s) (t := (x b).1) (hx1 ▸ hx.1 b) hl (by rw [← hx1, hp]; exact hw b)
  rw [h1, ← hx1, hp]
  exact (fct_or hs hH hst hΦ hm hA hx h (hw b)).symm

end Anch

section Final

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B} {b : B}

/-- **THE PACKAGE IN RANK ONE** -/
theorem one_pkg (hs : ∀ i : B, i = b) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hm : 1 ≤ m) (ho : Odd m) (X : ODDPLAN.BProp) (hX : ∀ R Hb, X B W M cs χ st m R Hb) :
    ∃ R Hb Φ, ODDPLAN.IsPkg X cs χ st m R Hb Φ := by
  have hn := Nat.le_add_left 1 m
  have hev : Even (m + 1) := ho.add_one
  have h2 := bonds (M := M) hs
  obtain ⟨H, hH⟩ := Ph_homeo hn
  obtain ⟨Φ, hΦ, hol⟩ := rank_one_ex cs χ m (st := st) hs hm hst
  have hreg := reg_iff hs hΦ hm
  let Ψ : Reg cs ≃ₜ Reg cs := Φ.subtype hreg
  have hR : ∀ (e : Reg cs) C y f A x, Fct χ st m C y f A → Enu χ st m C x →
      ∃ g, IsFramem cs χ m g e ∧ (∀ i, (fun z => g z i) ∈ RR χ b m e) ∧ ∀ (e' : VC cs) w, FlatCo cs χ st m C y A x (Φ e') w → w = g (vc cs e') := fun e C y f A x hA hx => by
    have hx1 : x b = ((x b).1, b) := Prod.ext rfl (hs _)
    exact ⟨gt b m (x b).1, frame hs χ hm (gt_ne _) e, fun i => gt_real (hx1 ▸ hA.clu.1.pl _ (hx.1 b)) e i, fun e' w hw => fct_gt hs hH hst hΦ hm hev hA hx hw⟩
  have hinv : ∀ (g : W) (e : VC cs), Φ.symm (g • e) = g • Φ.symm e := fun g e => Φ.injective (by rw [Φ.apply_symm_apply, hol.2.1, Φ.apply_symm_apply])
  refine ⟨RR χ b m, HB cs hs m H, Ψ, belts hs hH hst hm hev, hX _ _, fun v hv => ⟨Φ.symm.toOpenPartialHomeomorph, mem_univ _, fun g _ e _ => ⟨mem_univ _, hinv g e⟩, fun e _ => ?_, fun e _ h C y f A x hA hx _ => ?_, fun s _ y f A x hA hx _ e _ h w hw h0 p hl hp => ?_⟩,
    ⟨fun g e => Subtype.ext (hol.2.1 g e.1), fun e C y f A x hA hx _ => ?_, fun e => hol.2.2.2.2.1 e.1⟩, fun e C y f A x hA hx _ => ?_, fun s y f A x hA hx e w hw h0 p hl hp => sees hs hH hst hΦ hm s hA hx e w hw h0 p hl hp, Φ, fun e => rfl, hol⟩
  · have h := hreg (Φ.symm e)
    rw [Φ.apply_symm_apply] at h; exact h
  · obtain ⟨g, g1, g2, g3⟩ := hR ⟨Φ.symm e, h⟩ C y f A x hA hx
    refine ⟨g, g1, g2, Eventually.of_forall fun e' w hw => ?_⟩
    exact g3 (Φ.symm e') w (by rw [Φ.apply_symm_apply]; exact hw)
  · exact sees hs hH hst hΦ hm s hA hx ⟨Φ.symm e, h⟩ w (by show FlatCo cs χ st m _ y A x (Φ (Φ.symm e)) w; rw [Φ.apply_symm_apply]; exact hw) h0 p hl hp
  · obtain ⟨g, g1, g2, g3⟩ := hR e C y f A x hA hx
    refine ⟨g, Eventually.of_forall fun e' w hw => g3 e'.1 w hw, g1.1, g1.2, fun f hf => SOLM.sol_span cs χ m (fun u hu => ?_) hf g1.1 g1.2⟩
    obtain ⟨j, h | h⟩ := (HOLA1.mem_iff cs h2 u.1).1 u.2
    · rw [h, HOLA1.pr_two h2, hs j]; exact (reg1 hs _).1 e.2
    · have h3 : 0 ≤ u.1 j := hu j
      rw [h, Finsupp.neg_apply, HOLA1.sr_self] at h3; linarith
  · obtain ⟨g, g1, g2, g3⟩ := hR e C y f A x hA hx
    exact ⟨g, g1, g2, Eventually.of_forall fun e' w hw => g3 e'.1 w hw⟩

end Final

end ONEP

namespace ODDPLAN

/-- **UNIT_ONE FOR THE ODD LEVELS** -/
theorem unit_one_std : UNIT_ONE IsStd fun m => Odd m ∧ 2 ≤ m := by
  intro B W _ _ M _ _ cs h1 χ m hm st hst
  obtain ⟨b⟩ : Nonempty B := Fintype.card_pos_iff.1 (by omega)
  exact ONEP.one_pkg (b := b) (fun i => Fintype.card_le_one_iff.1 h1.le i b) hst (by omega) hm.1 IsStd fun R Hb h => absurd h (by omega)

end ODDPLAN
