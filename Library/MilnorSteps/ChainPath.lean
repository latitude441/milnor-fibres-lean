/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.PlFct
public import Library.MilnorSteps.CoordWall

@[expose] public section

/-!
# The path in the fan round a wall of the chamber

HAND PROOF. (1) `chain_path`: continuous pieces on the windows `[pπ - π/2, pπ + π/2]` that agree at the common ends glue to one continuous path, by induction on the number of the windows. (2) `wW` gives coordinates on the window `p`: `(-1)^p δ exp(iφ)` at the moving vertex, and at each other vertex the
fixed coordinate plus a real multiple of the moving one. For small `δ` all of them have a real part `≥ 0` in the window, because `(-1)^p cos φ ≥ 0` there (`wW_re`). So they give a point in the star of the facet `p` of the ring of facets at the wall. (3) At the end of a window the moving coordinate is
imaginary, and the points of the two neighbour facets agree. By (1) this gives a path from a point near the wall in `C`, at the angle `φ₀`, to its image under `s_k`, at the angle `φ₀ + (m+1)π`; for small `δ` it stays near the wall point (`walk_ex`).

FIDELITY. This is a support file; it states no printed result by itself. The path is the one that defines the loop of a wall in the appendix of the paper on parking complexes and Milnor fibres.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open STARM (Lst)

open Set (Icc)

/-- pieces on the windows `[b_p - π, b_p]`, `b_p = p π + π/2`, glued -/
theorem chain_path {E : Type} [TopologicalSpace E] (z : ℕ → ℝ → E) (hz : ∀ p, Continuous (z p)) : ∀ N : ℕ, (∀ p < N, z p (p * Real.pi + Real.pi / 2) = z (p + 1) (p * Real.pi + Real.pi / 2)) →
    ∃ γ : ℝ → E, Continuous γ ∧ (∀ φ, (N : ℝ) * Real.pi - Real.pi / 2 ≤ φ → γ φ = z N φ) ∧ ∀ p ≤ N, ∀ φ, p * Real.pi - Real.pi / 2 ≤ φ → φ ≤ p * Real.pi + Real.pi / 2 → γ φ = z p φ
  | 0, _ => ⟨z 0, hz 0, fun _ _ => rfl, fun p hp φ _ _ => by rw [Nat.le_zero.1 hp]⟩
  | N + 1, h => by
    obtain ⟨γ, h1, h2, h3⟩ := chain_path z hz N fun p hp => h p (by omega)
    have hpi := Real.pi_pos
    have hb : ((N + 1 : ℕ) : ℝ) * Real.pi - Real.pi / 2 = N * Real.pi + Real.pi / 2 := by push_cast; ring
    have e0 : γ (N * Real.pi + Real.pi / 2) = z (N + 1) (N * Real.pi + Real.pi / 2) := by rw [h2 _ (by linarith), h N (by omega)]
    refine ⟨fun φ => if φ ≤ N * Real.pi + Real.pi / 2 then γ φ else z (N + 1) φ, Continuous.if_le h1 (hz _) continuous_id continuous_const fun φ hφ => by rw [show φ = N * Real.pi + Real.pi / 2 from hφ, e0], fun φ hφ => ?_, fun p hp φ a1 a2 => ?_⟩
    · rw [hb] at hφ
      dsimp only; split_ifs with h4
      · rw [le_antisymm h4 hφ, e0]
      · rfl
    · dsimp only
      rcases Nat.lt_or_ge p (N + 1) with hp' | hp'
      · have : (p : ℝ) * Real.pi ≤ N * Real.pi := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 hp') hpi.le
        rw [if_pos (by linarith)]; exact h3 p (by omega) φ a1 a2
      · obtain rfl : p = N + 1 := by omega
        rw [hb] at a1
        split_ifs with h4
        · rw [le_antisymm h4 a1, e0]
        · rfl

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

/-- the start angle: `ep = exp (i φ₀)` on the colour `I_1` -/
noncomputable def ph0 (m : ℕ) : ℝ := if m % 2 = 1 then Real.pi / 2 else 0

/-- the end angle -/
noncomputable def ph1 (m : ℕ) : ℝ := (m + 1) * Real.pi + ph0 m

theorem ep_ph {k : B} (hk : χ.colour k = true) : ep χ m k = Complex.exp (ph0 m * Complex.I) := by
  unfold ep ph0
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · simp [h]
  · simp only [hk, h]; simp [Complex.exp_pi_div_two_mul_I]

theorem exp_b (p : ℕ) : Complex.exp (((p * Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I) = (-1) ^ p * Complex.I := by
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, mul_assoc, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- the share of the change of the wall with `Γ` -/
noncomputable def muC (m p : ℕ) (φ : ℝ) : ℝ := if m / 2 + p ≤ m then 0 else if p ≤ m then 1 else (ph1 m - φ) / (ph1 m - (m * Real.pi + Real.pi / 2))

/-- the coordinates on the way: `(-1)^p δ exp (i φ)` at the moving vertex -/
noncomputable def wW (χ : Bicolouring cs) (m : ℕ) (k : B) (x : B → ℝ) (δ : ℝ) (p : ℕ) (φ : ℝ) (l : B) : ℂ :=
  if l = k then (-1) ^ p * (δ * Complex.exp (φ * Complex.I)) else ep χ m l * x l + (muC m p φ * Gam M l k : ℝ) * ((-1) ^ (m - m / 2) * (δ * Complex.exp (φ * Complex.I)))

theorem ph_b (m : ℕ) (hm2 : 2 ≤ m) : m * Real.pi + Real.pi / 2 < ph1 m ∧ 0 ≤ ph0 m ∧ ph0 m ≤ Real.pi / 2 ∧ ph1 m ≤ ((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
  have := Real.pi_pos
  unfold ph1 ph0; push_cast
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem wW_cont (k : B) (x : B → ℝ) (δ : ℝ) (p : ℕ) : Continuous (wW χ m k x δ p) := by
  refine continuous_pi fun l => ?_
  unfold wW muC
  split_ifs <;> fun_prop

/-- the coordinates have a real part `≥ 0` in the window -/
theorem wW_re {k : B} (hm2 : 2 ≤ m) (hk : χ.colour k = true) {x : B → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hx : ∀ l, l ≠ k → |Gam M l k| * δ ≤ x l) {p : ℕ} (hp : p ≤ m + 1) {φ : ℝ} (h1 : p * Real.pi - Real.pi / 2 ≤ φ) (h2 : φ ≤ p * Real.pi + Real.pi / 2) (h3 : φ ≤ ph1 m) (l : B) :
    0 ≤ (wW χ m k x δ p φ l).re := by
  obtain ⟨b1, -, -, -⟩ := ph_b m hm2
  have hre : ∀ q : ℕ, ((-1 : ℂ) ^ q * (δ * Complex.exp (φ * Complex.I))).re = (-1) ^ q * (δ * Real.cos φ) := fun q => by
    rw [show ((-1 : ℂ) ^ q) = (((-1 : ℝ) ^ q : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  unfold wW
  split_ifs with h
  · rw [hre]
    have : 0 ≤ (-1) ^ p * Real.cos φ := by
      have e : Real.cos φ = (-1) ^ p * Real.cos (φ - p * Real.pi) := by rw [Real.cos_sub_nat_mul_pi, ← mul_assoc, ← mul_pow]; norm_num
      rw [e, ← mul_assoc, ← mul_pow]; norm_num
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have := mul_nonneg hδ this; linarith
  · rw [Complex.add_re, Complex.re_ofReal_mul, hre]
    by_cases hc : χ.colour l = true
    · rw [gam_col χ l k h (hc.trans hk.symm)]
      have : 0 ≤ (ep χ m l * (x l : ℂ)).re := by
        have h0 : 0 ≤ x l := by have := hx l h; rw [gam_col χ l k h (hc.trans hk.symm)] at this; simpa using this
        unfold ep; split_ifs <;> simp [h0]
      simpa using this
    · have : ep χ m l = 1 := by unfold ep; simp [hc]
      rw [this, one_mul, Complex.ofReal_re]
      have hmu : |muC m p φ| ≤ 1 := by
        unfold muC; split_ifs with h4 h5
        · simp
        · simp
        · obtain rfl : p = m + 1 := by omega
          have h1' : m * Real.pi + Real.pi / 2 ≤ φ := by push_cast at h1; linarith
          rw [abs_le]; constructor
          · have : 0 ≤ (ph1 m - φ) / (ph1 m - (m * Real.pi + Real.pi / 2)) := div_nonneg (by linarith) (by linarith)
            linarith
          · rw [div_le_one (by linarith)]; linarith
      have h6 : |muC m p φ * Gam M l k * ((-1) ^ (m - m / 2) * (δ * Real.cos φ))| ≤ |Gam M l k| * δ := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hδ]
        have a1 := Real.abs_cos_le_one φ
        calc |muC m p φ| * |Gam M l k| * (δ * |Real.cos φ|) ≤ 1 * |Gam M l k| * (δ * 1) := by gcongr
          _ = _ := by ring
      have := neg_abs_le (muC m p φ * Gam M l k * ((-1) ^ (m - m / 2) * (δ * Real.cos φ)))
      have := hx l h; linarith

include hM hst hm2 in
/-- the points of `C` are in one star, with the coordinates `x_l` or `i x_l` -/
theorem cham_stV (x : B → ℝ) (hx : ∀ l, 0 ≤ x l) : AtC χ st m (vs (Vp χ st m 0 ((m + 1) / 2))) (Vp χ st m 0 ((m + 1) / 2)) (chP M x) fun l => ep χ m l * x l := by
  classical
  have h0 : 0 ≤ (m + 1) / 2 := Nat.zero_le _
  have h1 : (m + 1) / 2 ≤ m := by omega
  obtain ⟨A, hA, hmem⟩ := vp_F hM χ hm2 hst 0 ((m + 1) / 2) h0 h1
  have hi := vp_inj hM χ hm2 hst 0 ((m + 1) / 2) h0 h1
  have e : A = vs (Vp χ st m 0 ((m + 1) / 2)) := by
    ext v; rw [hmem]
    constructor
    · rintro ⟨l, rfl⟩; exact mem_vs _ l
    · intro h; obtain ⟨l, rfl⟩ := vs_mem h; exact ⟨l, rfl⟩
  subst e
  have h2 := ray_sum hM χ (by omega : 1 ≤ m) hst false x
  simp only [Bool.false_eq_true, ite_false] at h2
  rw [← chP_phv χ m x] at h2
  have a0 : ∀ l, 0 ≤ cA χ m false x l := fun l => by unfold cA; split_ifs; exacts [le_rfl, hx l]
  have b0 : ∀ l, 0 ≤ cB χ m false x l := fun l => by unfold cB; split_ifs; exacts [hx l, le_rfl]
  obtain ⟨d1, d2, d3⟩ := diag hA hi hmem _ _ a0 b0
  have h3 : chP M x = ∑ l, cA χ m false x l • (MP hM χ hm2 hst).r1 (Vp χ st m 0 ((m + 1) / 2) l) + ∑ l, cB χ m false x l • (MP hM χ hm2 hst).r2 (Vp χ st m 0 ((m + 1) / 2) l) := h2
  rw [← h3] at d1 d2 d3
  refine ⟨by rw [Stc_eq hM χ hm2 hst]; exact ⟨_, d1⟩, fun l => ?_⟩
  rw [QU_eq hM χ hm2 hst]
  unfold PM.QA
  rw [d2, d3]
  show _ = ep χ m l * (x l : ℂ)
  unfold cA cB ep
  split_ifs <;> simp

include hM hst hm2 in
/-- **the turn round a wall of `C`**: the path of the angles `φ₀ ≤ φ ≤ φ₀ + (m+1)π` near a wall point, from `C` to `s_k C` -/
theorem walk_ex {k : B} (hk : χ.colour k = true) {x : B → ℝ} (hx : ∀ l, l ≠ k → 0 < x l) {U : Set (V × V)} (hU : U ∈ 𝓝 (chP M (Function.update x k 0))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ γ : ℝ → V × V, Continuous γ ∧ γ (ph0 m) = chP M (Function.update x k δ) ∧ γ (ph1 m) = FUSSRAY.wL cs (cs.simple k) (chP M (Function.update x k δ)) ∧
      ∀ p ≤ m + 1, ∀ φ, p * Real.pi - Real.pi / 2 ≤ φ → φ ≤ p * Real.pi + Real.pi / 2 → φ ≤ ph1 m → AtC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) (γ φ) (wW χ m k x δ p φ) ∧ γ φ ∈ U := by
  classical
  have hm : 1 ≤ m := by omega
  have hpi := Real.pi_pos
  obtain ⟨b1, b2, b3, b4⟩ := ph_b m hm2
  obtain ⟨r1, r2, r3⟩ := ringC hM χ hm2 hst hk
  choose c hc using r3
  have hF : ∀ p ≤ m + 1, vs (aC cs χ st m k p) ∈ (PP).F ∧ Lst (vs (aC cs χ st m k p)) (aC cs χ st m k p) := fun p hp => by
    rcases Nat.eq_zero_or_pos p with rfl | h0
    · obtain ⟨-, a1, a2, -⟩ := hc 0 (Nat.zero_le _); exact ⟨a1, a2⟩
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      obtain ⟨-, -, -, a1, a2, -⟩ := hc q (by omega); exact ⟨a1, a2⟩
  have hal : ∀ p l, l ≠ k → aC cs χ st m k p l = lC cs χ st m l := fun p l hl => by unfold aC; rw [ite_eq_right hl]
  have hJ : ∀ p, ∃ J : (B → ℂ) → V × V, Continuous J ∧ (p ≤ m + 1 → (∀ w, (∀ i, 0 ≤ (w i).re) → AtC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) (J w) w) ∧ ∀ z w, AtC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) z w → J w = z) := fun p => by
    by_cases hp : p ≤ m + 1
    · obtain ⟨J, j1, j2, j3⟩ := J_exC hM χ hm2 hst (hF p hp).1 (hF p hp).2
      exact ⟨J, j1, fun _ => ⟨j2, j3⟩⟩
    · exact ⟨fun _ => 0, continuous_const, fun h => absurd h hp⟩
  choose J j1 j2 using hJ
  have step : ∀ p ≤ m, ∀ z w w', AtC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) z w → (w k).re = 0 → 0 ≤ (w k).im → w' k = - w k → (∀ l, l ≠ k → w' l = w l + ((if m / 2 + p = m then Gam M l k else 0 : ℝ) : ℂ) * w k) →
      AtC χ st m (vs (aC cs χ st m k (p + 1))) (aC cs χ st m k (p + 1)) z w' := fun p hp z w w' h1 h2 h3 h4 h5 => by
    obtain ⟨d1, -, d2, -, -, d3⟩ := hc p hp
    obtain ⟨f1, f2, f3⟩ := wall_val hM χ hm2 hst d2 (a' := aC cs χ st m k (p + 1)) (j := k) (fun l hl => by rw [hal _ l hl, hal _ l hl]) d3 h1.1 (by rw [← QU_re' χ st m (vs (aC cs χ st m k p)), h1.2 k, h2]) (by rw [h1.2 k]; exact h3)
    refine ⟨f1, fun l => ?_⟩
    by_cases hl : l = k
    · rw [hl, f2, h1.2 k, h4]
    · rw [f3 l hl, h1.2 l, h1.2 k, h5 l hl, hal _ l hl, d1 l hl]
  have h0C : ∀ y : B → ℝ, (∀ l, 0 ≤ y l) → AtC χ st m (vs (lC cs χ st m)) (lC cs χ st m) (chP M y) fun l => ep χ m l * y l := fun y hy => by
    have := cham_stV hM χ hm2 hst y hy
    rw [← (lC_inj hM χ hm2 hst).2] at this; exact this
  have hup : ∀ δ : ℝ, 0 ≤ δ → ∀ l, 0 ≤ Function.update x k δ l := fun δ hδ l => by
    by_cases h : l = k
    · subst h; simpa using hδ
    · rw [Function.update_of_ne h]; exact (hx l h).le
  let v0 : B → ℂ := fun l => ep χ m l * (Function.update x k 0 l : ℝ)
  have v0k : v0 k = 0 := by show ep χ m k * _ = 0; simp
  have hz0 : ∀ p ≤ m + 1, AtC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) (chP M (Function.update x k 0)) v0 := fun p => by
    induction p with
    | zero => intro _; rw [r1]; exact h0C _ (hup 0 le_rfl)
    | succ p ih => intro hp; exact step p (by omega) _ _ _ (ih (by omega)) (by rw [v0k]; rfl) (by rw [v0k]; exact le_rfl) (by rw [v0k, neg_zero]) fun l _ => by rw [v0k, mul_zero, add_zero]
  have hnear : ∀ p ≤ m + 1, ∀ᶠ δ : ℝ in 𝓝 0, ∀ φ, φ ≤ ph1 m → p * Real.pi - Real.pi / 2 ≤ φ → J p (wW χ m k x δ p φ) ∈ U := fun p hp => by
    have h1 : (J p) ⁻¹' U ∈ 𝓝 v0 := (j1 p).continuousAt.preimage_mem_nhds (by rw [(j2 p hp).2 _ _ (hz0 p hp)]; exact hU)
    obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 h1
    let K : ℝ := 1 + ∑ l, |Gam M l k|
    have hK : ∀ l, |Gam M l k| ≤ K := fun l => (Finset.single_le_sum (f := fun l => |Gam M l k|) (fun i _ => abs_nonneg _) (Finset.mem_univ l)).trans (by show _ ≤ 1 + _; linarith)
    have hK1 : 1 ≤ K := by have : 0 ≤ ∑ l, |Gam M l k| := Finset.sum_nonneg fun i _ => abs_nonneg _
                           show 1 ≤ 1 + _; linarith
    have hs : Tendsto (fun δ : ℝ => K * |δ|) (𝓝 0) (𝓝 0) := by
      have : Continuous fun δ : ℝ => K * |δ| := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hs.eventually (gt_mem_nhds hη)] with δ hδ φ hφ hφ'
    refine hb (Metric.mem_ball.2 ((dist_pi_lt_iff hη).2 fun l => ?_))
    have nE : ∀ q : ℕ, ‖(-1 : ℂ) ^ q * (δ * Complex.exp (φ * Complex.I))‖ = |δ| := fun q => by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine lt_of_le_of_lt ?_ hδ
    rw [dist_eq_norm]; unfold wW
    split_ifs with h
    · rw [h, v0k, sub_zero, nE]; nlinarith [abs_nonneg δ]
    · have : v0 l = ep χ m l * x l := by show _ * _ = _; rw [Function.update_of_ne h]
      rw [this, add_sub_cancel_left, norm_mul, nE, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hmu : |muC m p φ| ≤ 1 := by
        unfold muC; split_ifs with h4 h5
        · simp
        · simp
        · obtain rfl : p = m + 1 := by omega
          have h1' : m * Real.pi + Real.pi / 2 ≤ φ := by push_cast at hφ'; linarith
          rw [abs_le]; constructor
          · have : 0 ≤ (ph1 m - φ) / (ph1 m - (m * Real.pi + Real.pi / 2)) := div_nonneg (by linarith) (by linarith)
            linarith
          · rw [div_le_one (by linarith)]; linarith
      calc |muC m p φ| * |Gam M l k| * |δ| ≤ 1 * K * |δ| := by gcongr; exact hK l
        _ = _ := by ring
  have hall : ∀ᶠ δ : ℝ in 𝓝[>] 0, (∀ p ∈ Finset.range (m + 2), ∀ φ, φ ≤ ph1 m → p * Real.pi - Real.pi / 2 ≤ φ → J p (wW χ m k x δ p φ) ∈ U) ∧ (∀ l ∈ Finset.univ.erase k, |Gam M l k| * δ ≤ x l) ∧ 0 < δ := by
    refine Filter.Eventually.and ((Finset.eventually_all _).2 fun p hp => (hnear p (by have := Finset.mem_range.1 hp; omega)).filter_mono nhdsWithin_le_nhds) (Filter.Eventually.and ((Finset.eventually_all _).2 fun l hl => ?_) self_mem_nhdsWithin)
    have : Continuous fun δ : ℝ => |Gam M l k| * δ := by fun_prop
    have h1 := this.tendsto 0; rw [mul_zero] at h1
    exact ((h1.eventually (gt_mem_nhds (hx l (Finset.mem_erase.1 hl).1))).mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, d1, d2, d3⟩ := hall.exists
  have d2' : ∀ l, l ≠ k → |Gam M l k| * δ ≤ x l := fun l hl => d2 l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
  have hat : ∀ p ≤ m + 1, ∀ φ, p * Real.pi - Real.pi / 2 ≤ φ → φ ≤ p * Real.pi + Real.pi / 2 → φ ≤ ph1 m → AtC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) (J p (wW χ m k x δ p φ)) (wW χ m k x δ p φ) := fun p hp φ h1 h2 h3 =>
    (j2 p hp).1 _ (wW_re χ hm2 hk d3.le d2' hp h1 h2 h3)
  obtain ⟨γ, g1, -, g3⟩ := chain_path (fun p φ => J p (wW χ m k x δ p φ)) (fun p => (j1 p).comp (wW_cont χ k x δ p)) (m + 1) fun p hp => by
    have hp' : p ≤ m := by omega
    have hle : (p : ℝ) * Real.pi ≤ m * Real.pi := mul_le_mul_of_nonneg_right (by exact_mod_cast hp') hpi.le
    have h1 := hat p (by omega) (p * Real.pi + Real.pi / 2) (by linarith) le_rfl (by linarith)
    have ek : wW χ m k x δ p (p * Real.pi + Real.pi / 2) k = δ * Complex.I := by
      unfold wW; rw [ite_eq_left rfl, exp_b]; rw [show (-1 : ℂ) ^ p * (δ * ((-1) ^ p * Complex.I)) = ((-1) ^ p * (-1) ^ p) * (δ * Complex.I) by ring, ← mul_pow]; norm_num
    refine ((j2 (p + 1) (by omega)).2 _ _ (step p hp' _ _ _ h1 (by rw [ek]; simp) (by rw [ek]; simpa using d3.le) ?_ fun l hl => ?_)).symm
    · unfold wW; rw [ite_eq_left rfl, ite_eq_left rfl, pow_succ]; ring
    · rw [ek]; unfold wW; rw [ite_eq_right hl, ite_eq_right hl, exp_b, add_assoc]; congr 1
      have hq : ∀ q : ℕ, (-1 : ℂ) ^ q * (-1) ^ q = 1 := fun q => by rw [← mul_pow]; norm_num
      have m1 : muC m (p + 1) (p * Real.pi + Real.pi / 2) = muC m p (p * Real.pi + Real.pi / 2) + if m / 2 + p = m then 1 else 0 := by
        unfold muC
        rcases Nat.lt_trichotomy (m / 2 + p) m with h | h | h
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h, zero_add]
        · rw [if_neg (by omega : ¬ m / 2 + (p + 1) ≤ m), if_neg (by omega : ¬ m / 2 + p ≤ m), if_pos hp', if_neg (by omega : ¬ m / 2 + p = m), add_zero]
          split_ifs with h5
          · rfl
          · obtain rfl : p = m := by omega
            exact div_self (by linarith)
      rw [m1]
      by_cases h : m / 2 + p = m
      · rw [ite_eq_left h, ite_eq_left h, show m - m / 2 = p by omega]; push_cast
        linear_combination (Gam M l k : ℂ) * δ * Complex.I * hq p
      · rw [ite_eq_right h, ite_eq_right h]; push_cast; ring
  refine ⟨δ, d3, γ, g1, ?_, ?_, fun p hp φ h1 h2 h3 => ?_⟩
  · rw [g3 0 (Nat.zero_le _) _ (by push_cast; linarith) (by push_cast; linarith)]
    refine (j2 0 (Nat.zero_le _)).2 _ _ ?_
    rw [r1]; convert h0C _ (hup δ d3.le) using 1
    funext l; unfold wW
    split_ifs with h
    · subst h; rw [ep_ph χ hk]; simp; ring
    · unfold muC; rw [ite_eq_left (by omega), Function.update_of_ne h]; simp
  · rw [g3 (m + 1) le_rfl _ (by push_cast; linarith) b4]
    refine (j2 (m + 1) le_rfl).2 _ _ ?_
    have h1 := h0C _ (hup δ d3.le)
    obtain ⟨e1, e2⟩ := stc_W hM χ hm2 hst (cs.simple k) h1.1
    have e3 : WF cs (cs.simple k) (vs (lC cs χ st m)) = vs (aC cs χ st m k (m + 1)) := by
      ext v
      unfold WF
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨l, rfl⟩ := vs_mem hu
        rw [← r2 l]; exact mem_vs _ l
      · intro h; obtain ⟨l, rfl⟩ := vs_mem h
        exact ⟨_, mem_vs (lC cs χ st m) l, (r2 l).symm⟩
    rw [e3] at e1 e2
    refine ⟨e1, fun l => ?_⟩
    rw [r2, e2 _ (mem_vs _ l), h1.2 l]
    dsimp only
    unfold wW
    split_ifs with h
    · subst h; rw [ep_ph χ hk]
      have : Complex.exp ((ph1 m : ℂ) * Complex.I) = (-1) ^ (m + 1) * Complex.exp (ph0 m * Complex.I) := by
        unfold ph1; push_cast; rw [add_mul, Complex.exp_add, mul_assoc, show ((m : ℂ) + 1) * (Real.pi * Complex.I) = ((m + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      rw [this, Function.update_self]
      rw [show (-1 : ℂ) ^ (m + 1) * (δ * ((-1) ^ (m + 1) * Complex.exp (ph0 m * Complex.I))) = ((-1) ^ (m + 1) * (-1) ^ (m + 1)) * (δ * Complex.exp (ph0 m * Complex.I)) by ring, ← mul_pow]; norm_num; ring
    · unfold muC; rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self, zero_div, Function.update_of_ne h]; simp
  · rw [g3 p hp φ h1 h2]
    exact ⟨hat p hp φ h1 h2 h3, d1 p (Finset.mem_range.2 (by omega)) φ h3 h1⟩

end A

end PLZ5
