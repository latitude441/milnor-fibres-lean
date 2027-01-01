/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.HalfO
public import Library.MilnorSteps.SameOn

@[expose] public section

/-!
# The turn round the vertex `v_j` of the base facet

HAND PROOF. (1) `ringO`: the ring of facets round `O ∖ v_j` is a chain of `m + 1` flips from `O` to `s_j O`; the numbers are 0, except at the flip number `p0`, where they are `Γ_lj` (`ring`). (2) `wO` gives the coordinates on the way at the angle `φ` in the star number `p`: the moving coordinate is `(-1)^p δ e^(iφ)`, the others are `x_l`, and after the flip number `p0` they get the term `Γ_lj` times the moving coordinate. After the angle `(m+1)π` the angle stops, and this term goes back to 0 in a last interval of length 1. The functions are continuous. In the window `|φ - pπ| ≤ π/2` all the real parts are `≥ 0` if `δ` is small (`wO_re`), so they are the coordinates of a point of the star. (3) `walkO`: at the end of a window the moving coordinate is `iδ`, and the rule for the two sides of a wall (`wall_val`) shows that the points of the two stars are the same point. So the pieces join to one path (`chain_path`). It starts at the given point and ends at its image under `s_j`. For small `δ` all the coordinates are near those of `z₀`, so the path is in the given neighbourhood of `z₀`, because the inverse of the chart of each star is continuous.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open STARM (Lst)

open Set (Icc)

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

/-- the wall of the ring round `O ∖ v_j` with the numbers `Γ` -/
def p0 (χ : Bicolouring cs) (m : ℕ) (j : B) : ℕ := if χ.colour j = true then m else 0

theorem p0_le (j : B) : p0 χ m j ≤ m := by unfold p0; split_ifs <;> omega

include hM hst hm2 in
/-- the ring round `O ∖ v_j` as a chain of previous flips -/
theorem ringO (j : B) : lR cs χ st m j 0 = vO cs χ st m ∧ (∀ l, lR cs χ st m j (m + 1) l = Wa cs (cs.simple j) (vO cs χ st m l)) ∧ (∀ p ≤ m + 1, vs (lR cs χ st m j p) ∈ (PP).F ∧ Lst (vs (lR cs χ st m j p)) (lR cs χ st m j p)) ∧
    ∀ p ≤ m, FANVM.Flp PP true (vs (lR cs χ st m j p)) (lR cs χ st m j p j) (lR cs χ st m j (p + 1) j) (vs (lR cs χ st m j (p + 1))) (cR cs χ st m j p) := by
  classical
  obtain ⟨r1, r2, r3, r4⟩ := ring hM χ hm2 hst j
  have ec : ∀ a : B → Cl, (vs a : Set Cl) = Set.range a := fun a => by
    ext v; constructor
    · intro h; obtain ⟨l, rfl⟩ := vs_mem (Finset.mem_coe.1 h); exact ⟨l, rfl⟩
    · rintro ⟨l, rfl⟩; exact Finset.mem_coe.2 (mem_vs a l)
  have lj : ∀ p, lR cs χ st m j p j = wR cs χ st m j p := fun p => by unfold lR; rw [ite_eq_left rfl]
  have hF : ∀ p ≤ m + 1, vs (lR cs χ st m j p) ∈ (PP).F := fun p hp => by
    refine (mem_Fs hM χ (by omega) hst).2 ?_
    rw [ec]
    rcases Nat.eq_zero_or_pos p with rfl | h
    · exact (FANVM.wall_mem hM χ hm2 hst (r1 0 (Nat.zero_le _))).2
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      exact (FANVM.wall_mem hM χ hm2 hst (r1 q (by omega))).1
  have hL : ∀ p ≤ m + 1, Lst (vs (lR cs χ st m j p)) (lR cs χ st m j p) := fun p hp => by
    have e : vs (lR cs χ st m j p) = Finset.univ.image (lR cs χ st m j p) := by ext v; rw [← Finset.mem_coe, ec]; simp
    have c : (vs (lR cs χ st m j p)).card = Fintype.card B := (PP).cd (hF p hp)
    refine ⟨fun x y hxy => ?_, fun v => ⟨fun h => by obtain ⟨l, rfl⟩ := vs_mem h; exact ⟨l, rfl⟩, fun ⟨l, h⟩ => h ▸ mem_vs _ l⟩⟩
    rw [e] at c
    exact Finset.card_image_iff.1 (c.trans Finset.card_univ.symm) (Finset.mem_coe.2 (Finset.mem_univ x)) (Finset.mem_coe.2 (Finset.mem_univ y)) hxy
  refine ⟨funext fun l => ?_, fun l => ?_, fun p hp => ⟨hF p hp, hL p hp⟩, fun p hp => ?_⟩
  · unfold lR; split_ifs with h
    · rw [h, r2]
    · rfl
  · unfold lR; split_ifs with h
    · rw [h, r3]
    · exact (r4 l h).symm
  · rw [lj, lj]
    exact FANVM.flp_of_prev hM χ hm2 hst (by rw [ec, ec]; exact r1 p hp)

/-- the angle, stopped at `(m+1)π` -/
noncomputable def ff (m : ℕ) (φ : ℝ) : ℝ := min φ ((m + 1) * Real.pi)

/-- the share of the change at the wall with `Γ`: `1` on the turn, then down to `0` -/
noncomputable def nu (m : ℕ) (φ : ℝ) : ℝ := max 0 (min 1 (1 - (φ - (m + 1) * Real.pi)))

/-- the coordinates on the way: the moving one turns to the angle `(m+1)π`, the others keep `Q_l`; on `[(m+1)π, (m+1)π + 1]` they go back to `x_l` in the star of `s_j O` -/
noncomputable def wO (χ : Bicolouring cs) (m : ℕ) (j : B) (x : B → ℝ) (δ : ℝ) (p : ℕ) (φ : ℝ) (l : B) : ℂ :=
  if l = j then (-1) ^ p * (δ * Complex.exp (ff m φ * Complex.I)) else x l + (if p ≤ p0 χ m j then 0 else (nu m φ * Gam M l j : ℝ) * ((-1) ^ (p0 χ m j) * (δ * Complex.exp (ff m φ * Complex.I))))

theorem wO_cont (j : B) (x : B → ℝ) (δ : ℝ) (p : ℕ) : Continuous (wO χ m j x δ p) := by
  refine continuous_pi fun l => ?_
  unfold wO ff nu
  split_ifs <;> fun_prop

theorem nu_b (φ : ℝ) : 0 ≤ nu m φ ∧ nu m φ ≤ 1 := by unfold nu; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem nE (q : ℕ) (δ φ : ℝ) : ‖(-1 : ℂ) ^ q * (δ * Complex.exp (φ * Complex.I))‖ = |δ| := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem wO_near {j : B} {x : B → ℝ} {δ : ℝ} (p : ℕ) (φ : ℝ) (l : B) : ‖wO χ m j x δ p φ l - (Function.update x j 0 l : ℝ)‖ ≤ (1 + |Gam M l j|) * |δ| := by
  have h0 := abs_nonneg δ
  have h1 := abs_nonneg (Gam M l j)
  unfold wO
  split_ifs with h h'
  · subst h; rw [Function.update_self, Complex.ofReal_zero, sub_zero, nE]; nlinarith
  · rw [Function.update_of_ne h]; simp; positivity
  · rw [Function.update_of_ne h, add_sub_cancel_left, norm_mul, nE, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have := nu_b (m := m) φ
    rw [abs_of_nonneg this.1]
    have : nu m φ * |Gam M l j| ≤ 1 * |Gam M l j| := mul_le_mul_of_nonneg_right this.2 h1
    nlinarith

theorem wO_re {j : B} {x : B → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hx : ∀ l, l ≠ j → (1 + |Gam M l j|) * δ ≤ x l) {p : ℕ} (hp : p ≤ m + 1) {φ : ℝ} (h1 : p * Real.pi - Real.pi / 2 ≤ φ) (h2 : φ ≤ p * Real.pi + Real.pi / 2) (l : B) :
    0 ≤ (wO χ m j x δ p φ l).re := by
  by_cases h : l = j
  · subst h; unfold wO; rw [ite_eq_left rfl]
    have hpi := Real.pi_pos
    rw [show ((-1 : ℂ) ^ p) = (((-1 : ℝ) ^ p : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have g1 : p * Real.pi - Real.pi / 2 ≤ ff m φ := by
      unfold ff; refine le_min h1 ?_
      have : (p : ℝ) ≤ m + 1 := by exact_mod_cast hp
      nlinarith
    have g2 : ff m φ ≤ p * Real.pi + Real.pi / 2 := (min_le_left _ _).trans h2
    have : 0 ≤ (-1) ^ p * Real.cos (ff m φ) := by
      have e : Real.cos (ff m φ) = (-1) ^ p * Real.cos (ff m φ - p * Real.pi) := by rw [Real.cos_sub_nat_mul_pi, ← mul_assoc, ← mul_pow]; norm_num
      rw [e, ← mul_assoc, ← mul_pow]; norm_num
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have := mul_nonneg hδ this; linarith
  · have k := wO_near χ (m := m) (j := j) (x := x) (δ := δ) p φ l
    rw [Function.update_of_ne h, abs_of_nonneg hδ] at k
    have k1 := (Complex.abs_re_le_norm _).trans (k.trans (hx l h))
    rw [Complex.sub_re, Complex.ofReal_re] at k1
    have := (abs_le.1 k1).1; linarith

set_option maxHeartbeats 2000000 in
include hM hst hm2 in
/-- **the turn round `v_j`** near a point with `Q_j = 0`, for all small `δ` -/
theorem walkO (j : B) {x : B → ℝ} (hx : ∀ l, l ≠ j → 0 < x l) {z0 : V × V} (hz0 : AtC χ st m (vs (vO cs χ st m)) (vO cs χ st m) z0 fun l => (Function.update x j 0 l : ℝ)) {U : Set (V × V)} (hU : U ∈ 𝓝 z0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z1, AtC χ st m (vs (vO cs χ st m)) (vO cs χ st m) z1 (fun l => (Function.update x j δ l : ℝ)) → ∃ γ : ℝ → V × V, Continuous γ ∧ γ 0 = z1 ∧ γ ((m + 1) * Real.pi + 1) = FUSSRAY.wL cs (cs.simple j) z1 ∧
      ∀ p ≤ m + 1, ∀ φ, p * Real.pi - Real.pi / 2 ≤ φ → φ ≤ p * Real.pi + Real.pi / 2 → AtC χ st m (vs (lR cs χ st m j p)) (lR cs χ st m j p) (γ φ) (wO χ m j x δ p φ) ∧ γ φ ∈ U := by
  classical
  have hm : 1 ≤ m := by omega
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  obtain ⟨r1, r2, r3, r4⟩ := ringO hM χ hm2 hst j
  have hal : ∀ p l, l ≠ j → lR cs χ st m j p l = vO cs χ st m l := fun p l hl => by unfold lR; rw [ite_eq_right hl]
  have hJ : ∀ p, ∃ J : (B → ℂ) → V × V, Continuous J ∧ (p ≤ m + 1 → (∀ w, (∀ i, 0 ≤ (w i).re) → AtC χ st m (vs (lR cs χ st m j p)) (lR cs χ st m j p) (J w) w) ∧ ∀ z w, AtC χ st m (vs (lR cs χ st m j p)) (lR cs χ st m j p) z w → J w = z) := fun p => by
    by_cases hp : p ≤ m + 1
    · obtain ⟨J, j1, j2, j3⟩ := J_exC hM χ hm2 hst (r3 p hp).1 (r3 p hp).2
      exact ⟨J, j1, fun _ => ⟨j2, j3⟩⟩
    · exact ⟨fun _ => 0, continuous_const, fun h => absurd h hp⟩
  choose J j1 j2 using hJ
  have step : ∀ p ≤ m, ∀ z w w', AtC χ st m (vs (lR cs χ st m j p)) (lR cs χ st m j p) z w → (w j).re = 0 → 0 ≤ (w j).im → w' j = - w j → (∀ l, l ≠ j → w' l = w l + ((if p = p0 χ m j then Gam M l j else 0 : ℝ) : ℂ) * w j) →
      AtC χ st m (vs (lR cs χ st m j (p + 1))) (lR cs χ st m j (p + 1)) z w' := fun p hp z w w' h1 h2 h3 h4 h5 => by
    obtain ⟨f1, f2, f3⟩ := wall_val hM χ hm2 hst (r3 p (by omega)).2 (a' := lR cs χ st m j (p + 1)) (j := j) (fun l hl => by rw [hal _ l hl, hal _ l hl]) (r4 p hp) h1.1 (by rw [← QU_re' χ st m (vs (lR cs χ st m j p)), h1.2 j, h2]) (by rw [h1.2 j]; exact h3)
    refine ⟨f1, fun l => ?_⟩
    by_cases hl : l = j
    · rw [hl, f2, h1.2 j, h4]
    · rw [f3 l hl, h1.2 l, h1.2 j, h5 l hl, hal _ l hl, cR_at hM χ hm2 hst]; rfl
  let v0 : B → ℂ := fun l => (Function.update x j 0 l : ℝ)
  have v0k : v0 j = 0 := by show ((Function.update x j 0 j : ℝ) : ℂ) = 0; simp
  have hz0' : ∀ p ≤ m + 1, AtC χ st m (vs (lR cs χ st m j p)) (lR cs χ st m j p) z0 v0 := fun p => by
    induction p with
    | zero => intro _; rw [r1]; exact hz0
    | succ p ih => intro hp; exact step p (by omega) _ _ _ (ih (by omega)) (by rw [v0k]; rfl) (by rw [v0k]; exact le_rfl) (by rw [v0k, neg_zero]) fun l _ => by rw [v0k, mul_zero, add_zero]
  have hnear : ∀ p ≤ m + 1, ∀ᶠ δ : ℝ in 𝓝 0, ∀ φ, J p (wO χ m j x δ p φ) ∈ U := fun p hp => by
    have h1 : (J p) ⁻¹' U ∈ 𝓝 v0 := (j1 p).continuousAt.preimage_mem_nhds (by rw [(j2 p hp).2 _ _ (hz0' p hp)]; exact hU)
    obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 h1
    have hs : ∀ᶠ δ : ℝ in 𝓝 0, ∀ l : B, (1 + |Gam M l j|) * |δ| < η := Filter.eventually_all.2 fun l => by
      have : Continuous fun δ : ℝ => (1 + |Gam M l j|) * |δ| := by fun_prop
      have := this.tendsto 0; rw [abs_zero, mul_zero] at this
      exact this.eventually (gt_mem_nhds hη)
    filter_upwards [hs] with δ hδ φ
    exact hb (Metric.mem_ball.2 ((dist_pi_lt_iff hη).2 fun l => by rw [dist_eq_norm]; exact (wO_near χ p φ l).trans_lt (hδ l)))
  have hall : ∀ᶠ δ : ℝ in 𝓝[>] 0, (∀ p ∈ Finset.range (m + 2), ∀ φ, J p (wO χ m j x δ p φ) ∈ U) ∧ (∀ l ∈ Finset.univ.erase j, (1 + |Gam M l j|) * δ ≤ x l) ∧ 0 < δ := by
    refine Filter.Eventually.and ((Finset.eventually_all _).2 fun p hp => (hnear p (by have := Finset.mem_range.1 hp; omega)).filter_mono nhdsWithin_le_nhds) (Filter.Eventually.and ((Finset.eventually_all _).2 fun l hl => ?_) self_mem_nhdsWithin)
    have : Continuous fun δ : ℝ => (1 + |Gam M l j|) * δ := by fun_prop
    have h1 := this.tendsto 0; rw [mul_zero] at h1
    exact ((h1.eventually (gt_mem_nhds (hx l (Finset.mem_erase.1 hl).1))).mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
  filter_upwards [hall] with δ hδ z1 hz1
  obtain ⟨d1, d2, d3⟩ := hδ
  have d2' : ∀ l, l ≠ j → (1 + |Gam M l j|) * δ ≤ x l := fun l hl => d2 l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
  have hat : ∀ p ≤ m + 1, ∀ φ, p * Real.pi - Real.pi / 2 ≤ φ → φ ≤ p * Real.pi + Real.pi / 2 → AtC χ st m (vs (lR cs χ st m j p)) (lR cs χ st m j p) (J p (wO χ m j x δ p φ)) (wO χ m j x δ p φ) := fun p hp φ h1 h2 =>
    (j2 p hp).1 _ (wO_re χ d3.le d2' hp h1 h2)
  obtain ⟨γ, g1, -, g3⟩ := chain_path (fun p φ => J p (wO χ m j x δ p φ)) (fun p => (j1 p).comp (wO_cont χ j x δ p)) (m + 1) fun p hp => by
    have hp' : p ≤ m := by omega
    have hpr : (p : ℝ) ≤ m := by exact_mod_cast hp'
    have hle : (p : ℝ) * Real.pi ≤ m * Real.pi := mul_le_mul_of_nonneg_right hpr hpi.le
    have h1 := hat p (by omega) (p * Real.pi + Real.pi / 2) (by linarith) le_rfl
    have ef : ff m (p * Real.pi + Real.pi / 2) = p * Real.pi + Real.pi / 2 := min_eq_left (by nlinarith)
    have en : nu m (p * Real.pi + Real.pi / 2) = 1 := by unfold nu; rw [min_eq_left (by nlinarith), max_eq_right zero_le_one]
    have ek : wO χ m j x δ p (p * Real.pi + Real.pi / 2) j = δ * Complex.I := by
      unfold wO; rw [ite_eq_left rfl, ef, exp_b]; rw [show (-1 : ℂ) ^ p * (δ * ((-1) ^ p * Complex.I)) = ((-1) ^ p * (-1) ^ p) * (δ * Complex.I) by ring, ← mul_pow]; norm_num
    refine ((j2 (p + 1) (by omega)).2 _ _ (step p hp' _ _ _ h1 (by rw [ek]; simp) (by rw [ek]; simpa using d3.le) ?_ fun l hl => ?_)).symm
    · unfold wO; rw [ite_eq_left rfl, ite_eq_left rfl, pow_succ]; ring
    · rw [ek]; unfold wO; rw [ite_eq_right hl, ite_eq_right hl, ef, exp_b, en, add_assoc]; congr 1
      rcases Nat.lt_trichotomy p (p0 χ m j) with h | h | h
      · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]; simp
      · rw [if_neg (by omega), if_pos (by omega), if_pos h, ← h]; push_cast
        have hq : (-1 : ℂ) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
        linear_combination (Gam M l j : ℂ) * δ * Complex.I * hq
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  refine ⟨γ, g1, ?_, ?_, fun p hp φ h1 h2 => ?_⟩
  · rw [g3 0 (Nat.zero_le _) _ (by push_cast; linarith) (by push_cast; linarith)]
    refine (j2 0 (Nat.zero_le _)).2 _ _ ?_
    rw [r1]; convert hz1 using 1
    funext l; unfold wO
    have : ff m 0 = 0 := min_eq_left (by positivity)
    rw [this]
    split_ifs with h
    · subst h; simp
    · rw [Function.update_of_ne h]; simp
    · exact absurd (Nat.zero_le _) ‹_›
  · rw [g3 (m + 1) le_rfl _ (by push_cast; linarith) (by push_cast; linarith)]
    refine (j2 (m + 1) le_rfl).2 _ _ ?_
    obtain ⟨e1, e2⟩ := stc_W hM χ hm2 hst (cs.simple j) hz1.1
    have e3 : WF cs (cs.simple j) (vs (vO cs χ st m)) = vs (lR cs χ st m j (m + 1)) := by
      ext v
      unfold WF
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨l, rfl⟩ := vs_mem hu
        rw [← r2 l]; exact mem_vs _ l
      · intro h; obtain ⟨l, rfl⟩ := vs_mem h
        exact ⟨_, mem_vs (vO cs χ st m) l, (r2 l).symm⟩
    rw [e3] at e1 e2
    refine ⟨e1, fun l => ?_⟩
    rw [r2, e2 _ (mem_vs _ l), hz1.2 l]
    dsimp only
    unfold wO
    have ef : ff m ((m + 1) * Real.pi + 1) = (m + 1) * Real.pi := min_eq_right (by linarith)
    have en : nu m ((m + 1) * Real.pi + 1) = 0 := by unfold nu; rw [show 1 - ((m + 1) * Real.pi + 1 - (m + 1) * Real.pi) = 0 by ring, min_eq_right zero_le_one, max_self]
    rw [ef, en]
    split_ifs with h
    · subst h
      have : Complex.exp ((((m + 1) * Real.pi : ℝ) : ℂ) * Complex.I) = (-1) ^ (m + 1) := by
        push_cast; rw [mul_assoc, show ((m : ℂ) + 1) * (Real.pi * Complex.I) = ((m + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      rw [this, Function.update_self]
      rw [show (-1 : ℂ) ^ (m + 1) * (δ * ((-1) ^ (m + 1))) = ((-1) ^ (m + 1) * (-1) ^ (m + 1)) * δ by ring, ← mul_pow]; norm_num
    · rw [Function.update_of_ne h]; simp
    · rw [Function.update_of_ne h]; simp
  · rw [g3 p hp φ h1 h2]
    exact ⟨hat p hp φ h1 h2, d1 p (Finset.mem_range.2 (by omega)) φ⟩

end A

end PLZ5
