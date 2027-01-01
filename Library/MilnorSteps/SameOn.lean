/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.ChainPath

@[expose] public section

/-!
# The linear form along the turn, and continuation as a function of the coordinates of the period map

HAND PROOF. (1) `track`: the path goes through the stars of the ring of facets round a wall of the chamber facet, one facet in each window of length `π`. In one star the form of a continued real flat function is constant. At the end of a window the moving coordinate is purely imaginary, and the form changes by the rule for one wall: the coefficient `T_k` goes to `-T_k`, plus `∑ T_e Γ_ek` at the one wall that has the numbers `Γ`. The other coefficients stay. So after `p` flips the form is `Tp p`, by induction on `p`. (2) `same_on`: let `H` be holomorphic along the image of the path under the period map
`u`, and let the continuation start as `H ∘ u`. The set of the parameters where the continuation is `H ∘ u` near the point is open and closed: both sides are analytic functions of the coordinate `u` on a common ball, so they agree on the ball if they agree near one point of it. (3) `start_g`: at a point `z` of the open chamber cone the function `ε a p(u(z'))` is real flat, and on the star of the chamber facet it is the coordinate over `l`. Both are true on the cone, by the normalisation of `p`; two real flat functions that agree on the cone are equal near `z`, and the coordinate function in the chart is one of them.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open STARM (Lst)

open SOLM (IsSolm)

open OBEDGE (tube re2c cCh oCh prR pr_re2c)

open Set (Icc)

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ')

local notation "PP" => MP hM χ hm2 hst

theorem gC_wC (w : W) (z : B → ℂ) : LINEZ.gC cs w z = CLHREAL.wC cs w z := by
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  exact (LINEZ.gC_vc cs w e).trans (CLHREAL.wC_vc cs w e).symm

/-- the form of a function after `p` flips of the ring -/
noncomputable def Tp (M : CoxeterMatrix B) (m : ℕ) (k : B) (T : B → ℝ) (p : ℕ) (l : B) : ℝ :=
  if l = k then (-1) ^ p * T k + (if m / 2 + p ≤ m then 0 else (-1) ^ (p + 1 + (m - m / 2)) * ∑ e ∈ Finset.univ.erase k, T e * Gam M e k) else T l

include hM hst hm2 in
/-- **the form of a continuation along the turn**: after `p` flips it is `Tp p` -/
theorem track {k : B} (hk : χ.colour k = true) {x : B → ℝ} {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → V × V} (hγ : Continuous γ)
    (hat : ∀ p ≤ m + 1, ∀ φ, p * Real.pi - Real.pi / 2 ≤ φ → φ ≤ p * Real.pi + Real.pi / 2 → φ ≤ ph1 m → AtC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) (γ φ) (wW χ m k x δ p φ))
    {S : ℝ} (h1 : ph0 m < S) (h2 : S ≤ ph1 m) (hr : ∀ φ ∈ Icc (ph0 m) S, ¬ OnMir cs (γ φ)) {G : ℝ → V × V → ℂ} (hG : FCt χ st m (fun t => γ (ph0 m + t * (S - ph0 m))) G) {T : B → ℝ}
    (h0 : RpC χ st m (vs (aC cs χ st m k 0)) (aC cs χ st m k 0) T (γ (ph0 m)) (G 0)) :
    ∀ p ≤ m + 1, ∀ t ∈ Icc (0 : ℝ) 1, p * Real.pi - Real.pi / 2 ≤ ph0 m + t * (S - ph0 m) → ph0 m + t * (S - ph0 m) ≤ p * Real.pi + Real.pi / 2 →
      RpC χ st m (vs (aC cs χ st m k p)) (aC cs χ st m k p) (Tp M m k T p) (γ (ph0 m + t * (S - ph0 m))) (G t) := by
  classical
  have hpi := Real.pi_pos
  obtain ⟨b1, b2, b3, b4⟩ := ph_b m hm2
  obtain ⟨r1, r2, r3⟩ := ringC hM χ hm2 hst hk
  have hF : ∀ p ≤ m + 1, vs (aC cs χ st m k p) ∈ (PP).F ∧ Lst (vs (aC cs χ st m k p)) (aC cs χ st m k p) := fun p hp => by
    rcases Nat.eq_zero_or_pos p with rfl | h0
    · obtain ⟨-, -, a1, a2, -⟩ := r3 0 (Nat.zero_le _); exact ⟨a1, a2⟩
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      obtain ⟨-, -, -, -, a1, a2, -⟩ := r3 q (by omega); exact ⟨a1, a2⟩
  have hal : ∀ p l, l ≠ k → aC cs χ st m k p l = lC cs χ st m l := fun p l hl => by unfold aC; rw [ite_eq_right hl]
  have hS : 0 < S - ph0 m := by linarith
  let q : ℝ → V × V := fun t => γ (ph0 m + t * (S - ph0 m))
  have hq : ContinuousOn q (Icc 0 1) := (hγ.comp (by fun_prop)).continuousOn
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ph0 m + t * (S - ph0 m) ∈ Icc (ph0 m) S := fun t ht => ⟨by have := mul_nonneg ht.1 hS.le; linarith, by have := mul_le_mul_of_nonneg_right ht.2 hS.le; linarith⟩
  have hqr : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (q t) := fun t ht => hr _ (hin t ht)
  intro p
  induction p with
  | zero =>
    intro _ t ht a1 a2
    have e : Tp M m k T 0 = T := by
      funext l; unfold Tp; split_ifs with h h'
      · rw [h]; simp
      · exact absurd (by omega) h'
      · rfl
    rw [e]
    refine rp_star hM χ hm2 hst (hF 0 (Nat.zero_le _)).1 (hF 0 (Nat.zero_le _)).2 hq hqr hG le_rfl ht.2 ht.1 (fun s hs => ?_) ?_ t (Set.right_mem_Icc.2 ht.1)
    · have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      have := hin s hs'
      exact (hat 0 (Nat.zero_le _) _ (by push_cast; linarith [this.1]) (by have := mul_le_mul_of_nonneg_right hs.2 hS.le; push_cast at a2 ⊢; linarith) (this.2.trans h2)).1
    · show RpC χ st m _ _ T (γ (ph0 m + 0 * (S - ph0 m))) (G 0)
      rw [zero_mul, add_zero]; exact h0
  | succ p ih =>
    intro hp t ht a1 a2
    have hp' : p ≤ m := by omega
    have hpp : (0 : ℝ) ≤ p * Real.pi := by positivity
    have a1' : p * Real.pi + Real.pi / 2 ≤ ph0 m + t * (S - ph0 m) := by push_cast at a1; linarith
    let s : ℝ := (p * Real.pi + Real.pi / 2 - ph0 m) / (S - ph0 m)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hS.le
    have hs1 : s * (S - ph0 m) = p * Real.pi + Real.pi / 2 - ph0 m := div_mul_cancel₀ _ hS.ne'
    have hsφ : ph0 m + s * (S - ph0 m) = p * Real.pi + Real.pi / 2 := by rw [hs1]; ring
    have hst' : s ≤ t := (div_le_iff₀ hS).2 (by linarith)
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hst'.trans ht.2⟩
    have k1 := ih (by omega) s hsI (by rw [hsφ]; linarith) hsφ.le
    obtain ⟨c, d1, d2, d3, d4, d5, d6⟩ := r3 p hp'
    have k2 := hat p (by omega) (ph0 m + s * (S - ph0 m)) (by rw [hsφ]; linarith) hsφ.le ((hin s hsI).2.trans h2)
    have ek : wW χ m k x δ p (ph0 m + s * (S - ph0 m)) k = δ * Complex.I := by
      rw [hsφ]; unfold wW; rw [ite_eq_left rfl, exp_b]; rw [show (-1 : ℂ) ^ p * (δ * ((-1) ^ p * Complex.I)) = ((-1) ^ p * (-1) ^ p) * (δ * Complex.I) by ring, ← mul_pow]; norm_num
    have k3 := rp_wall hM χ hm2 hst d2 d4 d3 d5 (j := k) (fun l hl => by rw [hal _ l hl, hal _ l hl]) d6 (hqr s hsI) k2.1 (by rw [← QU_re' χ st m (vs (aC cs χ st m k p)), k2.2 k, ek]; simp) (by rw [k2.2 k, ek]; simpa using hδ) (hG s hsI).1 k1
    have e : (fun l => if l = k then ∑ e ∈ Finset.univ.erase k, Tp M m k T p e * c (aC cs χ st m k p e) - Tp M m k T p k else Tp M m k T p l) = Tp M m k T (p + 1) := by
      funext l
      split_ifs with h
      · subst h
        have e1 : ∑ e ∈ Finset.univ.erase l, Tp M m l T p e * c (aC cs χ st m l p e) = if m / 2 + p = m then ∑ e ∈ Finset.univ.erase l, T e * Gam M e l else 0 := by
          by_cases h' : m / 2 + p = m
          · rw [ite_eq_left h']; refine Finset.sum_congr rfl fun e he => ?_
            have he' := (Finset.mem_erase.1 he).1
            rw [hal _ e he', d1 e he', ite_eq_left h']; unfold Tp; rw [ite_eq_right he']
          · rw [ite_eq_right h']; refine Finset.sum_eq_zero fun e he => ?_
            have he' := (Finset.mem_erase.1 he).1
            rw [hal _ e he', d1 e he', ite_eq_right h', mul_zero]
        rw [e1]; unfold Tp; rw [ite_eq_left rfl, ite_eq_left rfl]
        rcases Nat.lt_trichotomy (m / 2 + p) m with h | h | h
        · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]; ring
        · rw [if_pos h, if_pos (by omega), if_neg (by omega), show p + 1 + 1 + (m - m / 2) = 2 * (p + 1) by omega, pow_mul]; norm_num; ring
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      · unfold Tp; rw [ite_eq_right h, ite_eq_right h]
    rw [e] at k3
    refine rp_star hM χ hm2 hst (hF (p + 1) hp).1 (hF (p + 1) hp).2 hq hqr hG hs0 ht.2 hst' (fun u hu => ?_) k3 t (Set.right_mem_Icc.2 hst')
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hu.1, hu.2.trans ht.2⟩
    have m1 := mul_le_mul_of_nonneg_right hu.1 hS.le
    have m2 := mul_le_mul_of_nonneg_right hu.2 hS.le
    exact (hat (p + 1) hp _ (by push_cast; linarith) (by linarith) ((hin u hu').2.trans h2)).1

include hM hst hm2 hH in
/-- a continuation that starts as a function `H` of the coordinates of the period map stays equal to `H`, where `H` is holomorphic -/
theorem same_on {q : ℝ → V × V} (hq : ContinuousOn q (Icc 0 1)) (hr : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (q t)) {G : ℝ → V × V → ℂ} (hG : FCt χ st m q G) {H : (B → ℂ) → ℂ} (hA : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ H (uM Φ' (q t)))
    (h0 : ∀ᶠ z in 𝓝 (q 0), G 0 z = H (uM Φ' z)) : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (q t), G t z = H (uM Φ' z) := by
  refine RAYM.const_on isPreconnected_Icc (p := fun t => ∀ᶠ z in 𝓝 (q t), G t z = H (uM Φ' z)) (fun t ht => ?_) (Set.left_mem_Icc.2 zero_le_one) h0
  have uc : ∀ z, ContinuousAt (uM Φ') z := fun z => (uM Φ').continuous.continuousAt
  have us : ∀ y, ContinuousAt (uM Φ').symm y := fun y => (uM Φ').symm.continuous.continuousAt
  have hf := (fl_sol hM χ hm2 hst hH (hr t ht) (hG t ht).1).1
  obtain ⟨r, hr0, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually_analyticAt.and (hA t ht).eventually_analyticAt)
  have eqv : ∀ y ∈ Metric.ball (uM Φ' (q t)) r, (∀ᶠ y' in 𝓝 y, G t ((uM Φ').symm y') = H y') → Set.EqOn (fun y => G t ((uM Φ').symm y)) H (Metric.ball (uM Φ' (q t)) r) := fun y hy h =>
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2) (convex_ball _ _).isPreconnected hy h
  have tr : ∀ {z : V × V} {g : V × V → ℂ}, (∀ᶠ z' in 𝓝 z, g z' = H (uM Φ' z')) ↔ ∀ᶠ y' in 𝓝 (uM Φ' z), g ((uM Φ').symm y') = H y' := fun {z g} => by
    constructor
    · intro h
      have := (us (uM Φ' z)).eventually (by rw [Homeomorph.symm_apply_apply]; exact h)
      filter_upwards [this] with y hy; rwa [Homeomorph.apply_symm_apply] at hy
    · intro h; filter_upwards [(uc z).eventually h] with z' hz'; rwa [Homeomorph.symm_apply_apply] at hz'
  filter_upwards [(hG t ht).2, (hq t ht).eventually ((uc _).eventually (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hr0)))] with t' a1 a2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : ∀ᶠ z in 𝓝 (q t'), G t z = H (uM Φ' z) := by filter_upwards [h, a1] with z b1 b2; rw [← b2, b1]
    have h2 := eqv _ a2 (tr.1 h1)
    exact tr.2 (h2.eventuallyEq_of_mem (Metric.ball_mem_nhds _ hr0))
  · have h2 := eqv _ (Metric.mem_ball_self hr0) (tr.1 h)
    have h1 : ∀ᶠ z in 𝓝 (q t'), G t z = H (uM Φ' z) := tr.2 (h2.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds a2))
    filter_upwards [h1, a1] with z b1 b2; rw [b2, b1]

include hM hst hm2 hH in
/-- the coordinate over `l` at a point of `C` as a function of the coordinates of the period map -/
theorem start_g {l : B} {p : (B → ℂ) → ℂ} {a : ℝ} (hp : ∀ z ∈ tube M, IsSolm cs χ m p z) (ha : ∀ z, Cham M z → (Xc M l z : ℂ) = a * p (uM Φ' z)) {z : V × V} (hz : Cham M z) :
    ∃ g, Fl χ st m z g ∧ RpC χ st m (vs (lC cs χ st m)) (lC cs χ st m) (Pi.single l 1) z g ∧ ∀ᶠ z' in 𝓝 z, g z' = ep χ m l * a * p (uM Φ' z') := by
  have hm : 1 ≤ m := by omega
  obtain ⟨y, hy, e⟩ := (cham_re hM χ hm2 hst hH z).1 hz
  have hty : re2c y ∈ tube M := OBEDGE.re2c_tube.2 hy
  have hr2 : Continuous (re2c : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hreg : ∀ b ∈ roots cs, pr M b (re2c y) ≠ 0 := fun b hb => Z3Flat.nm_iff.1 (BOUNDM.good_tube cs χ m hM).2.2.1 _ hty b hb
  have ez : (uM Φ').symm (re2c y) = z := by rw [← e, Homeomorph.symm_apply_apply]
  have hzr : ¬ OnMir cs z := by rw [← ez]; exact (off_reg hM χ hm2 hst hH _).2 fun b => hreg b.1 ((CLSOL.mem_RR cs).1 b.2)
  have hv := (lC_inj hM χ hm2 hst).2
  have a1 : ∀ z', Cham M z' → AtC χ st m (vs (lC cs χ st m)) (lC cs χ st m) z' fun l => ep χ m l * Xc M l z' := fun z' hz' => by
    have := cham_stV hM χ hm2 hst (fun l => Xc M l z') fun l => (hz'.2 l).le
    rwa [← cham_chP hM χ hz', ← hv] at this
  obtain ⟨c, c1, c2, -⟩ := ch_exD hM χ hm2 hst hzr (lC_inj hM χ hm2 hst).1 (a1 z hz).1
  have hFl := ch_fl c1 c1.src fun j => if j = l then 1 else 0
  have a2 := fl_sol hM χ hm2 hst hH hzr hFl
  have es : ∀ z', ∑ j, ((if j = l then (1 : ℝ) else 0 : ℝ) : ℂ) * c z' j = c z' l := fun z' => by
    rw [Finset.sum_eq_single l (fun j _ hj => by rw [ite_eq_right hj]; simp) fun h => absurd (Finset.mem_univ l) h, ite_eq_left rfl]; simp
  refine ⟨_, hFl, ?_, ?_⟩
  · unfold RpC; filter_upwards [c.open_source.mem_nhds c1.src] with z' b1 b2
    refine (es z').trans ?_
    rw [c2 z' b1 b2 l, Finset.sum_eq_single l (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) fun h => absurd (Finset.mem_univ l) h, Pi.single_eq_same]; simp
  · rw [e] at a2
    have hH' : IsSolm cs χ m (fun w => ep χ m l * a * p w + 0 * p w) (re2c y) := (SOLM.isSol_lin cs χ m (hp _ hty) (hp _ hty) _ 0).1
    have k := real_id χ a2 hH' hreg (by
      have hoo : ∀ᶠ y' in 𝓝 y, y' ∈ oCh M := by
        filter_upwards [hr2.continuousAt.eventually (OBEDGE.isOpen_tube.mem_nhds hty)] with y' h using OBEDGE.re2c_tube.1 h
      have hcs : ∀ᶠ y' in 𝓝 y, (uM Φ').symm (re2c y') ∈ c.source := ((uM Φ').symm.continuous.comp hr2).continuousAt.eventually (c.open_source.mem_nhds (by show (uM Φ').symm (re2c y) ∈ _; rw [ez]; exact c1.src))
      filter_upwards [hoo, hcs] with y' b1 b2
      have hC : Cham M ((uM Φ').symm (re2c y')) := (cham_re hM χ hm2 hst hH _).2 ⟨y', b1, Homeomorph.apply_symm_apply _ _⟩
      refine (es _).trans ?_
      rw [c2 _ b2 (a1 _ hC).1 l, (a1 _ hC).2 l]; dsimp only; rw [ha _ hC, Homeomorph.apply_symm_apply]; ring)
    have k' := ((uM Φ').continuous.continuousAt (x := z)).eventually (by rw [e]; exact k)
    filter_upwards [k'] with z' h
    rw [Homeomorph.symm_apply_apply] at h
    refine h.trans ?_; ring

end A

end PLZ5
