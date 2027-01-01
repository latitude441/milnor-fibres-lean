/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.RpUniq
public import Library.MilnorSteps.CoordWall

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The set `𝒞` of points between the two chamber cones, and the two paths to its corners

HAND PROOF. (1) `𝒞` is the set of the points `∑ x_l e^(iθ_l) ω_l` with `x_l > 0` and `-πm/D ≤ θ_l ≤ 0`. A ray at an angle between two consecutive multiples of `π/D` is a combination with coefficients `≥ 0` of the two rays there, by the addition formula of the sine (`conv`). (2) `cc_reg`: `𝒞` has no mirror point. For a positive root `b` the pairing with the point is `∑ x_l b_l e^(iθ_l)` with `b_l ≥ 0`, not all 0. All angles are in an interval of length `πm/D < π`, so after a rotation by half of this length all terms have the real part `≥ 0` and one of them has a positive real part. So
the pairing is not 0. (3) `stp1`, `stp2`: let the nodes of one colour move by whole periods, step by step, while the others stay. Two consecutive lists of places are a step in the sense of `Stp`: each mixed list is compatible, and the vector at a moving place changes its sign. The proof is the comparison of the times. (4) `pv1`, `pv2`, `ray_b`: the vertices of these places are the facets `bQ σ p`, with known rays. (5) `b_step`: by (3) and the rule for one step (`stp_rp`), the consecutive facets are linked, and at a point where the moving coordinates are purely imaginary with a positive
imaginary part, the linear form of a real flat function changes by the sign at the moving vertices.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option linter.all false

open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open STARM (Lst)

open Set (Icc)

section Pt

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "ω" => TWM.fundW M

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

/-- `e^(iθ) y` in `V_ℂ = V × V`, `y ∈ V` -/
noncomputable def rp (θ : ℝ) (y : V) : V × V := (Real.cos θ • y, Real.sin θ • y)

/-- the point `∑ x_l e^(iθ_l) ω_l` -/
noncomputable def pC (M : CoxeterMatrix B) (x θ : B → ℝ) : V × V := ∑ l, x l • rp (θ l) (TWM.fundW M l)

/-- the angle `π / D`, `D = mh + 2` -/
noncomputable def al (χ : Bicolouring cs) (m : ℕ) : ℝ := Real.pi / ((m : ℝ) * χ.order + 2)

/-- **the set `𝒞`** of the paper: `∑ x_l e^(iθ_l) ω_l`, `x_l > 0`, `-πm/D ≤ θ_l ≤ 0` -/
def CC (χ : Bicolouring cs) (m : ℕ) : Set (V × V) := {z | ∃ x θ : B → ℝ, (∀ l, 0 < x l) ∧ (∀ l, -(Real.pi * m / ((m : ℝ) * χ.order + 2)) ≤ θ l ∧ θ l ≤ 0) ∧ z = pC M x θ}

theorem al_pos (χ : Bicolouring cs) (m : ℕ) : 0 < al χ m := by unfold al; exact div_pos Real.pi_pos (by positivity)

theorem al_le (χ : Bicolouring cs) (m : ℕ) : al χ m ≤ Real.pi / 2 := by
  unfold al; have : (0 : ℝ) ≤ (m : ℝ) * χ.order := by positivity
  exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith)

theorem rp_phv (χ : Bicolouring cs) (m : ℕ) (n : ℤ) (y : V) : ROTCM.phv (m * χ.order) n y = rp (al χ m * n) y := by
  unfold ROTCM.phv rp al; push_cast; rw [mul_div_right_comm]

/-- between two rays with the angle `π / D` -/
theorem conv (χ : Bicolouring cs) (m : ℕ) (n : ℤ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∀ y : V, rp (al χ m * (n + t)) y = c • ROTCM.phv (m * χ.order) n y + d • ROTCM.phv (m * χ.order) (n + 1) y := by
  have ha := al_pos χ m
  have hb := al_le χ m
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (al χ m) := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have g : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ Real.sin (al χ m * u) := fun u hu hu' => Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ha.le hu) (by nlinarith)
  refine ⟨Real.sin (al χ m * (1 - t)) / Real.sin (al χ m), Real.sin (al χ m * t) / Real.sin (al χ m), div_nonneg (g _ (by linarith) (by linarith)) hs.le, div_nonneg (g _ h0 h1) hs.le, fun y => ?_⟩
  rw [rp_phv, rp_phv]; push_cast
  have e1 : al χ m * (1 - t) = al χ m - al χ m * t := by ring
  have e2 : al χ m * (n + t) = al χ m * n + al χ m * t := by ring
  have e3 : al χ m * (n + 1) = al χ m * n + al χ m := by ring
  have k := Real.sin_sq_add_cos_sq (al χ m)
  unfold rp
  rw [e1, e2, e3, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_add, Real.sin_add]
  refine Prod.ext ?_ ?_
  · show _ • y = _ • _ • y + _ • _ • y
    rw [smul_smul, smul_smul, ← add_smul]; congr 1; field_simp; ring
  · show _ • y = _ • _ • y + _ • _ • y
    rw [smul_smul, smul_smul, ← add_smul]; congr 1; field_simp; ring

theorem rp_cont (y : V) : Continuous fun θ : ℝ => rp θ y := (Real.continuous_cos.smul continuous_const).prodMk (Real.continuous_sin.smul continuous_const)

theorem pC_cont (x : B → ℝ) {θ : ℝ → B → ℝ} (h : ∀ l, Continuous fun s => θ s l) : Continuous fun s => pC M x (θ s) := by
  unfold pC
  exact continuous_finsetSum _ fun l _ => ((rp_cont (TWM.fundW M l)).comp (h l)).const_smul (x l)

theorem chP_pC (x : B → ℝ) : chP M x = pC M x 0 := by
  unfold chP pC rp; simp only [Pi.zero_apply, Real.cos_zero, Real.sin_zero, one_smul, zero_smul]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; rfl
  · rw [Prod.snd_sum]; simp

theorem chZ_pC (χ : Bicolouring cs) (m : ℕ) (x : B → ℝ) : chZ χ m x = pC M x fun _ => al χ m * (-m) := by
  rw [chZ_phv, phv_su]; unfold pC
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [phv_sm, rp_phv]; push_cast; rfl

/-- **`𝒞` contains no mirror point**: for a positive root `b` all terms of `b(z)` are in one open half plane -/
theorem cc_reg (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) {z : V × V} (hz : z ∈ CC χ m) : ¬ OnMir cs z := by
  rintro ⟨g, h1, h2, h3⟩
  obtain ⟨x, θ, hx, hθ, rfl⟩ := hz
  obtain ⟨b, c1, c2, c3⟩ := rf_root' h1
  rw [c3] at h2 h3
  have h4 := (smul_eq_zero.1 (sub_eq_self.1 h2)).resolve_right c2
  have h5 := (smul_eq_zero.1 (sub_eq_self.1 h3)).resolve_right c2
  have hbr : b ∈ roots cs := by obtain ⟨g', l, rfl⟩ := c1; exact F16.Glue.geometricRepresentation_mem_roots cs g' (F16.Glue.simpleRoot_mem_roots cs l)
  have hp := CLHREAL.pb_mem cs hbr
  set b' := CLHREAL.pb b with hb'
  have h6 : ip M b' (pC M x θ).1 = 0 ∧ ip M b' (pC M x θ).2 = 0 := by
    rcases CLHREAL.pb_or b with h | h <;> rw [hb', h]
    · exact ⟨h4, h5⟩
    · rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, h4, h5, neg_zero]; exact ⟨rfl, rfl⟩
  have hbn := ((CLHREAL.mem_PR cs).1 hp).2
  have hb0 : b' ≠ 0 := F16.Glue.root_ne_zero cs ((CLHREAL.mem_PR cs).1 hp).1
  have hc : ∀ l, ip M b' (TWM.fundW M l) = b' l := fun l => by
    conv_lhs => rw [show b' = ∑ j, b' j • simpleRoot j from by ext i; simp [Finsupp.finsetSum_apply, simpleRoot, Finsupp.single_apply]]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single l (fun k _ hk => by rw [map_smul, LinearMap.smul_apply, LINKM.ip_om hM χ l k, ite_eq_right hk, smul_zero]) fun h => absurd (Finset.mem_univ l) h, map_smul, LinearMap.smul_apply, LINKM.ip_om hM χ l l, ite_eq_left rfl]; simp
  have e1 : ip M b' (pC M x θ).1 = ∑ l, x l * Real.cos (θ l) * b' l := by
    unfold pC; rw [Prod.fst_sum, map_sum]; exact Finset.sum_congr rfl fun l _ => by
      show ip M b' (x l • Real.cos (θ l) • TWM.fundW M l) = _
      rw [map_smul, map_smul, hc]; simp only [smul_eq_mul]; ring
  have e2 : ip M b' (pC M x θ).2 = ∑ l, x l * Real.sin (θ l) * b' l := by
    unfold pC; rw [Prod.snd_sum, map_sum]; exact Finset.sum_congr rfl fun l _ => by
      show ip M b' (x l • Real.sin (θ l) • TWM.fundW M l) = _
      rw [map_smul, map_smul, hc]; simp only [smul_eq_mul]; ring
  set μ : ℝ := Real.pi * m / ((m : ℝ) * χ.order + 2) with hμ
  have hh : (2 : ℝ) ≤ χ.order := by exact_mod_cast PERC.two_h hM χ
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hμ1 : μ < Real.pi := by
    rw [hμ, div_lt_iff₀ (by positivity)]
    have : (m : ℝ) < (m : ℝ) * χ.order + 2 := by nlinarith
    exact mul_lt_mul_of_pos_left this Real.pi_pos
  have h7 : ∑ l, x l * b' l * Real.cos (θ l + μ / 2) = 0 := by
    have : ∑ l, x l * b' l * Real.cos (θ l + μ / 2) = Real.cos (μ / 2) * ip M b' (pC M x θ).1 - Real.sin (μ / 2) * ip M b' (pC M x θ).2 := by
      rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [Real.cos_add]; ring
    rw [this, h6.1, h6.2, mul_zero, mul_zero, sub_zero]
  have h8 : ∀ l, 0 < Real.cos (θ l + μ / 2) := fun l => Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ l).1], by linarith [(hθ l).2]⟩
  obtain ⟨l, hl⟩ : ∃ l, b' l ≠ 0 := by by_contra h; push Not at h; exact hb0 (Finsupp.ext h)
  have h9 : 0 < ∑ l, x l * b' l * Real.cos (θ l + μ / 2) := Finset.sum_pos' (fun j _ => mul_nonneg (mul_nonneg (hx j).le (hbn j)) (h8 j).le) ⟨l, Finset.mem_univ l, mul_pos (mul_pos (hx l) (lt_of_le_of_ne (hbn l) hl.symm)) (h8 l)⟩
  exact h9.ne' h7

end Pt

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "ω" => TWM.fundW M

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

/-- the places of `O_p` for the first line -/
noncomputable def x1 (χ : Bicolouring cs) (st : B → B) (p : ℕ) (l : B) : ℤ × B := if χ.colour l = true then (dn χ st)^[p] (-1, l) else (0, l)

/-- the nodes that move -/
def mvF (χ : Bicolouring cs) (σ : Bool) : Finset B := Finset.univ.filter fun l => χ.colour l = !σ

include hM hst hm2 in
theorem stp1 {p : ℕ} (hp : p + 1 ≤ m) : Stp χ st m (x1 χ st (p + 1)) (x1 χ st p) (mvF χ false) (-1 - ((p + 1 : ℕ) : ℤ) * χ.order) := by
  classical
  have hh := PERC.two_h hM χ
  have hL : Lp χ m = (m : ℤ) * χ.order + 2 := rfl
  have tE : ∀ (a : ℕ) l, ((dn χ st)^[a] (-1, l)).1 = -1 - (a : ℤ) * χ.order := fun a l => by rw [(TUBE.dn_it hM χ hst a (-1, l)).1]
  have j1 : ((p + 1 : ℕ) : ℤ) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
  have j2 : ((p + 1 : ℕ) : ℤ) * χ.order = p * χ.order + χ.order := by push_cast; ring
  have j3 : (0 : ℤ) ≤ (p : ℤ) * χ.order := by positivity
  have mem : ∀ l, l ∈ mvF χ false ↔ χ.colour l = true := fun l => by unfold mvF; simp
  refine ⟨fun S => pl_cmp hM χ hst (fun l => ?_) fun l => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · unfold x1; cases hc : χ.colour l
    · left; simp
    · right; simp only [ite_true, true_and]; left; split_ifs; exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  · unfold x1; cases hc : χ.colour l
    · simp only [Bool.false_eq_true, ite_false, ite_self]; omega
    · simp only [ite_true]; split_ifs <;> rw [tE] <;> omega
  · rw [mem] at hl; unfold x1; rw [ite_eq_right hl, ite_eq_right hl]
  · rw [mem] at hl; unfold x1; rw [ite_eq_left hl, ite_eq_left hl, tE, tE]; omega
  · rw [mem] at hl; unfold x1; rw [ite_eq_left hl, ite_eq_left hl, Function.iterate_succ_apply', dv_dn hM χ hst, neg_neg]

include hM hst hm2 in
theorem stp2 {n : ℕ} (hn : n + 1 ≤ m) : Stp χ st m (Xp χ st n m) (Xp χ st (n + 1) m) (mvF χ true) ((n : ℤ) * χ.order) := by
  classical
  have hh := PERC.two_h hM χ
  have hL : Lp χ m = (m : ℤ) * χ.order + 2 := rfl
  have j1 : ((n + 1 : ℕ) : ℤ) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  have j2 : ((n + 1 : ℕ) : ℤ) * χ.order = n * χ.order + χ.order := by push_cast; ring
  have j3 : (0 : ℤ) ≤ (n : ℤ) * χ.order := by positivity
  have mem : ∀ l, l ∈ mvF χ true ↔ χ.colour l = false := fun l => by unfold mvF; simp
  have bU : ∀ a (y z : ℤ × B), bk χ y z = 0 → bk χ ((up χ st)^[a] y) z = 0 := fun a y z h => by
    have : ∃ e : ℝ, dv χ ((up χ st)^[a] y) = e • dv χ y := by
      rcases (LINKM.up_it hM χ hst a y).2.2 with h | h
      · exact ⟨1, by rw [h, one_smul]⟩
      · exact ⟨-1, by rw [h, neg_one_smul]⟩
    obtain ⟨e, he⟩ := this; unfold bk at h ⊢; rw [he, map_smul, LinearMap.smul_apply, h, smul_zero]
  have lU : ∀ a (y z : ℤ × B), bk χ y z = 0 → bk χ y ((up χ st)^[a] z) = 0 := fun a y z h => by unfold bk at h ⊢; rw [LINKM.lv_it hM χ hst, sgv_sg, map_smul, h, smul_zero]
  have q1 : ∀ (t : ℤ) l l', l ≠ l' → bk χ (t, l) (t, l') = 0 := fun t l l' h => by
    have := e1 hM χ (x := (t, l')) (y := (t, l)) rfl
    rwa [ite_eq_right (fun e => h (congrArg Prod.snd e))] at this
  refine ⟨fun S => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · have hx : ∀ l, ∃ a : ℕ, (χ.colour l = true → a = m) ∧ (χ.colour l = false → a = n ∨ a = n + 1) ∧ (if l ∈ S then Xp χ st n m l else Xp χ st (n + 1) m l) = (up χ st)^[a] ((if χ.colour l = true then 1 else 0), l) := fun l => by
      unfold Xp; cases hc : χ.colour l
      · by_cases h : l ∈ S
        · exact ⟨n, by simp, fun _ => Or.inl rfl, by simp [h]⟩
        · exact ⟨n + 1, by simp, fun _ => Or.inr rfl, by simp [h]⟩
      · exact ⟨m, fun _ => rfl, by simp, by simp⟩
    choose a a1 a2 a3 using hx
    have tm : ∀ l, (if l ∈ S then Xp χ st n m l else Xp χ st (n + 1) m l).1 = (if χ.colour l = true then 1 else 0) + (a l : ℤ) * χ.order := fun l => by rw [a3, (LINKM.up_it hM χ hst (a l) _).1]
    have bd : ∀ l, χ.colour l = false → (n : ℤ) * χ.order ≤ (a l : ℤ) * χ.order ∧ (a l : ℤ) * χ.order ≤ m * χ.order := fun l hl => by
      rcases a2 l hl with h | h <;> rw [h] <;> omega
    have hbk : ∀ l l', l ≠ l' → (if l ∈ S then Xp χ st n m l else Xp χ st (n + 1) m l).1 ≤ (if l' ∈ S then Xp χ st n m l' else Xp χ st (n + 1) m l').1 → bk χ (if l ∈ S then Xp χ st n m l else Xp χ st (n + 1) m l) (if l' ∈ S then Xp χ st n m l' else Xp χ st (n + 1) m l') = 0 := fun l l' h ht => by
      rw [tm, tm] at ht
      rw [a3 l, a3 l']
      refine bU _ _ _ (lU _ _ _ ?_)
      cases hc : χ.colour l <;> cases hc' : χ.colour l' <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · exact q1 0 _ _ h
      · exact PERC.bk_step hM χ (by unfold IsPl; simp [hc]) (by unfold IsPl; simp [hc']) (by norm_num)
      · rw [hc, hc'] at ht; have := (bd l' hc').2; rw [a1 l hc] at ht; simp only [Bool.false_eq_true, ite_true, ite_false] at ht; omega
      · exact q1 1 _ _ h
    refine ⟨(Cmp_def χ).2 ⟨fun y hy => ?_, fun y hy z hz hne hle => ?_⟩, fun l l' h => by_contra fun hne => ?_⟩
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
      refine ⟨?_, ?_⟩
      · split_ifs; exacts [xp_pl hM χ hst _ _ _, xp_pl hM χ hst _ _ _]
      · rw [tm]
        cases hc : χ.colour l
        · have := bd l hc; simp only [Bool.false_eq_true, ite_false]; omega
        · rw [a1 l hc]; simp only [ite_true]; omega
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hz
      exact hbk l l' (fun e => hne (by rw [e])) hle
    · dsimp only at h
      have h1 := hbk l l' hne (by rw [h])
      rw [h] at h1
      have h2 := e1 hM χ (x := if l' ∈ S then Xp χ st n m l' else Xp χ st (n + 1) m l') (y := if l' ∈ S then Xp χ st n m l' else Xp χ st (n + 1) m l') rfl
      rw [h1, ite_eq_left rfl] at h2; norm_num at h2
  · rw [mem] at hl; unfold Xp; rw [ite_eq_left (by simpa using hl), ite_eq_left (by simpa using hl)]
  · have hl := (mem l).1 hl
    rw [xp_t hM χ hst, xp_t hM χ hst, ite_eq_right (by rw [hl]; decide), ite_eq_right (by rw [hl]; decide)]; omega
  · have hl := (mem l).1 hl
    unfold Xp; rw [ite_eq_right (by rw [hl]; decide), ite_eq_right (by rw [hl]; decide), Function.iterate_succ_apply', dv_up hM χ hst]

include hM hst hm2 in
theorem pv2 (n : ℕ) : pv cs χ st m 1 (Xp χ st n m) = Vp χ st m n m := by
  funext l; unfold pv Vp; rw [map_one]; rfl

include hM hst hm2 in
theorem pv1 {p : ℕ} (hp : p ≤ m) : pv cs χ st m (g1 χ) (x1 χ st p) = Vp χ st m 0 (m - p) := by
  have hm : 1 ≤ m := by omega
  have csh : ∀ x y, cl χ st m (shk χ st m 1 x) (sgv (m : ℤ) y) = cl χ st m x y := fun x y => by have := cl_sh hM χ hst (m := m) 1 x y; rwa [mul_one] at this
  have dnsh : ∀ p x, shk χ st m 1 ((dn χ st)^[p] x) = (dn χ st)^[p] (shk χ st m 1 x) := fun p => by
    induction p with
    | zero => intro x; rfl
    | succ p ih => intro x; rw [Function.iterate_succ_apply', sh_dn hM χ hst, ih, Function.iterate_succ_apply']
  have dnup : ∀ p q x, p ≤ q → (dn χ st)^[p] ((up χ st)^[q] x) = (up χ st)^[q - p] x := fun p q x h => by
    rw [show (up χ st)^[q] x = (up χ st)^[p] ((up χ st)^[q - p] x) by rw [← Function.iterate_add_apply]; congr 2; omega]
    exact (Function.LeftInverse.iterate (dn_up hM χ hst) p) _
  funext l; unfold pv Vp; rw [xp_lv hM χ hm hst]; unfold x1 Xp
  split_ifs with h
  · rw [lv_dnit hM χ hst, sgv_sg, map_smul, g_lv χ (Or.inr ⟨rfl, h⟩) hM, ← sgv_sg, ← csh ((dn χ st)^[p] (-1, l)), dnsh, LINKM.sh_m1 hM χ hm hst h, dnup _ _ _ hp]
    congr 1
    rw [sgv_sg, sgv_sg, sgv_sg, smul_smul]; congr 1
    have h2 : sg (p : ℤ) * sg (p : ℤ) = 1 := sg_sq _
    rw [show sg (m : ℤ) = sg ((p : ℤ) + ((m - p : ℕ) : ℤ)) by congr 1; omega, sg_add]
    linear_combination (sg ((m - p : ℕ) : ℤ)) * h2
  · have : ρ cs (g1 χ) (lv χ (0, l)) = ω l := by rw [LINKM.lv0]; unfold g1; rw [prod_om hM χ, ite_eq_right h]
    rw [this]; simp [sgv]

/-- the facets of the two paths -/
noncomputable def bQ (χ : Bicolouring cs) (st : B → B) (m : ℕ) (σ : Bool) (p : ℕ) : B → Cl := if σ = true then Vp χ st m p m else Vp χ st m 0 (m - p)

/-- the number `θ_l D / π` at the time `s` -/
def aQ (χ : Bicolouring cs) (m : ℕ) (σ : Bool) (s : ℝ) (l : B) : ℝ := if σ = true then (if χ.colour l = true then -m else -s) else if χ.colour l = true then -m + s else 0

/-- **the two paths**: `θ_l` goes from its value at `O` to `0` (`σ = false`, `I_1` moves), or to `-πm/D` (`σ = true`, `I_0` moves) -/
noncomputable def ZQ (χ : Bicolouring cs) (m : ℕ) (σ : Bool) (x : B → ℝ) (s : ℝ) : V × V := pC M x fun l => al χ m * aQ χ m σ s l

include hM hst hm2 in
/-- the rays of these facets -/
theorem ray_b (σ : Bool) {p : ℕ} (hp : p ≤ m) (b : Bool) (l : B) : rv χ m b (bQ χ st m σ p l) =
    ROTCM.phv (m * χ.order) ((if σ = true then (if χ.colour l = true then -(m : ℤ) else -2 * p) else if χ.colour l = true then -(m : ℤ) + 2 * p else 0) + FUSSRAY.bt b) (ω l) := by
  unfold bQ
  cases σ <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> rw [vp_ray χ hM (by omega) hst] <;> congr 2 <;> split_ifs <;> push_cast [Nat.cast_sub hp] <;> ring

include hM hst hm2 in
/-- the step from `b p` to `b (p+1)`, for both paths -/
theorem b_step (σ : Bool) {p : ℕ} (hp : p + 1 ≤ m) :
    (vs (bQ χ st m σ p) ∈ (PP).F ∧ Lst (vs (bQ χ st m σ p)) (bQ χ st m σ p) ∧ vs (bQ χ st m σ (p + 1)) ∈ (PP).F ∧ Lst (vs (bQ χ st m σ (p + 1))) (bQ χ st m σ (p + 1))) ∧
    (if σ = true then (PP).lk (vs (bQ χ st m σ p)) (vs (bQ χ st m σ (p + 1))) else (PP).lk (vs (bQ χ st m σ (p + 1))) (vs (bQ χ st m σ p))) ∧
    ∀ (z : V × V), ¬ OnMir cs z → (∀ c, c = (if σ = true then p + 1 else p) → z ∈ Stc χ st m (vs (bQ χ st m σ c)) ∧ (∀ k ∈ mvF χ σ, psiV χ st m z (bQ χ st m σ c k) = 0 ∧ 0 < (QU χ st m (vs (bQ χ st m σ c)) z (bQ χ st m σ c k)).im)) →
      ∀ g, Fl χ st m z g → ∀ T, RpC χ st m (vs (bQ χ st m σ p)) (bQ χ st m σ p) T z g → RpC χ st m (vs (bQ χ st m σ (p + 1))) (bQ χ st m σ (p + 1)) (sgF (mvF χ σ) T) z g := by
  classical
  cases σ
  · have h := stp1 hM χ hm2 hst hp
    have k := stp_lk hM χ hm2 hst h (g1 χ)
    have e1 : pv cs χ st m (g1 χ) (x1 χ st p) = bQ χ st m false p := pv1 hM χ hm2 hst (by omega)
    have e2 : pv cs χ st m (g1 χ) (x1 χ st (p + 1)) = bQ χ st m false (p + 1) := pv1 hM χ hm2 hst hp
    rw [e1, e2] at k
    obtain ⟨k1, k2, k3, k4, k5⟩ := k
    refine ⟨⟨k3, k4, k1, k2⟩, by simpa using k5, fun z hz hc g hg T hT => ?_⟩
    obtain ⟨c1, c2⟩ := hc p (by simp)
    have := (stp_rp hM χ hm2 hst h (g1 χ) hz (by rw [e1]; exact c1) (fun k hk => by rw [e1]; exact (c2 k hk).1) (fun k hk => by rw [e1]; exact (c2 k hk).2) hg).2 T
    rw [e1, e2] at this; exact this.1 hT
  · have h := stp2 hM χ hm2 hst hp
    have k := stp_lk hM χ hm2 hst h 1
    have e1 : pv cs χ st m 1 (Xp χ st p m) = bQ χ st m true p := pv2 hM χ hm2 hst _
    have e2 : pv cs χ st m 1 (Xp χ st (p + 1) m) = bQ χ st m true (p + 1) := pv2 hM χ hm2 hst _
    rw [e1, e2] at k
    obtain ⟨k1, k2, k3, k4, k5⟩ := k
    refine ⟨⟨k1, k2, k3, k4⟩, by simpa using k5, fun z hz hc g hg T hT => ?_⟩
    obtain ⟨c1, c2⟩ := hc (p + 1) (by simp)
    have := (stp_rp hM χ hm2 hst h 1 hz (by rw [e2]; exact c1) (fun k hk => by rw [e2]; exact (c2 k hk).1) (fun k hk => by rw [e2]; exact (c2 k hk).2) hg).2 (sgF (mvF χ true) T)
    rw [e1, e2] at this
    refine this.2 ?_
    have : sgF (mvF χ true) (sgF (mvF χ true) T) = T := funext fun l => by unfold sgF; split_ifs <;> simp
    rw [this]; exact hT

end A

end PLZ5
