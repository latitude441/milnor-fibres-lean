/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.SameOn

@[expose] public section

/-!
# The scale factors of two neighbour nodes are equal

HAND PROOF. On the chamber the fan coordinate is `x_l = a_l p_l(Ψ(z))` with `a_l > 0`. Let `k` and `i` be neighbours in the diagram, of different colours. Go round the wall of `k` along the path `walk_ex`, from a point of `C` to its image under `s_k`. (1) `wall_im`, `wall_nb`: near the wall only the mirror of
`α_k` is met, and `p_k = β^(m+1) e` with `β = ⟨α_k, ·⟩` and `Re e > 0`. (2) Continue the coordinate `x_k` along the path. At the angle `φ` it gives `δ exp(iφ) = const · a_k β^(m+1) e`, so `β` is never `0` on the path (take the first zero for a contradiction). (3) `re_pos`: a continuous function whose power `n` stays in the right half plane,
and that starts at a positive real number, stays in the right half plane. Use it for `β` divided by `exp(i(φ - φ₀)/(m+1))`: where `Re β = 0`, the imaginary part of `β` is positive. So the path turns round the mirror on one known side. (4) On this side the turn formula of the functions `p` continues `p_i` to
`p_i + Γ p_k`, up to the unit factors, and the fan coordinate `x_i` goes to `x_i + Γ x_k`. Compare at the end point: `a_i (p_i + Γ p_k) = a_i p_i + Γ a_k p_k`. As `Γ ≠ 0` and `p_k ≠ 0`, `a_i = a_k` (`nb_eq`).

FIDELITY. This is a support file; it states no printed result by itself. It is the step "scaled suitably" for the functions `q_j` in the appendix of the paper on parking complexes and Milnor fibres.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open STARM (Lst)

open SOLM (IsSolm)

open HREALM (IsTurnm)

open OBEDGE (tube re2c cCh oCh prR pr_re2c)

open CLHREAL (wC PR mem_PR Dj mem_Dj)

open ODDPLAN (uS)

open Z3Wall (Tq)

open Set (Icc)

/-- a continuous function `E` on an interval, near the positive reals at the start, with `E^n` in the right half plane, stays in the right half plane -/
theorem re_pos {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) {E : ℝ → ℂ} (hE : ContinuousOn E (Icc a b)) (h : ∀ t ∈ Icc a b, 0 < (E t ^ n).re) (h0 : (E a).im = 0 ∧ 0 < (E a).re) : ∀ t ∈ Icc a b, 0 < (E t).re := by
  have hn0 : n ≠ 0 := by omega
  let R : ℝ → ℂ := fun t => (E t ^ n) ^ ((n : ℂ)⁻¹)
  have hsl : ∀ t ∈ Icc a b, E t ^ n ∈ Complex.slitPlane := fun t ht => Or.inl (h t ht)
  have hRc : ContinuousOn R (Icc a b) := fun t ht => (ContinuousAt.comp_continuousWithinAt (f := fun t => E t ^ n) (g := fun z : ℂ => z ^ ((n : ℂ)⁻¹)) (continuousAt_cpow_const (hsl t ht)) ((hE t ht).pow n))
  have hne : ∀ t ∈ Icc a b, E t ^ n ≠ 0 := fun t ht e => by have := h t ht; rw [e] at this; simp at this
  have hRn : ∀ t, R t ^ n = E t ^ n := fun t => Complex.cpow_nat_inv_pow _ hn0
  have hR0 : ∀ t ∈ Icc a b, R t ≠ 0 := fun t ht e => hne t ht (by rw [← hRn, e, zero_pow hn0])
  have hRre : ∀ t ∈ Icc a b, 0 < (R t).re := fun t ht => by
    show 0 < ((E t ^ n) ^ ((n : ℂ)⁻¹)).re
    rw [Complex.cpow_def_of_ne_zero (hne t ht), Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have e1 : (Complex.log (E t ^ n) * (n : ℂ)⁻¹).im = Complex.arg (E t ^ n) / n := by
      rw [show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]; rfl
    have e2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (h t ht))
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e3 : |Complex.arg (E t ^ n) / n| < Real.pi / 2 := by
      rw [abs_div, abs_of_nonneg (by linarith : (0 : ℝ) ≤ n)]
      exact (div_le_self (abs_nonneg _) hn1).trans_lt e2
    rw [e1]; exact abs_lt.1 e3
  have key : ∀ t ∈ Icc a b, E t / R t = 1 := by
    have hfin : ({z : ℂ | z ^ n = 1}).Finite := by
      refine ((Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet).subset fun z hz => ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]; exact hz
    haveI : DiscreteTopology {z : ℂ | z ^ n = 1} := hfin.instDiscreteTopology
    obtain ⟨y, hy, hc⟩ := (isPreconnected_Icc (a := a) (b := b)).eqOn_const_of_mapsTo (f := fun t => E t / R t) (T := {z : ℂ | z ^ n = 1}) ⟨inferInstance⟩ (hE.div hRc hR0) (fun t ht => by
      show (E t / R t) ^ n = 1; rw [div_pow, hRn, div_self (hne t ht)]) ⟨1, one_pow n⟩
    have ha : a ∈ Icc a b := Set.left_mem_Icc.2 hab
    have e1 : R a = E a := by
      show (E a ^ n) ^ ((n : ℂ)⁻¹) = E a
      have e2 : E a = ((E a).re : ℂ) := Complex.ext rfl (by simp [h0.1])
      have e3 : Complex.arg (E a) = 0 := by rw [e2]; exact Complex.arg_ofReal_of_nonneg h0.2.le
      have : 0 < Real.pi / n := div_pos Real.pi_pos (by exact_mod_cast hn)
      exact Complex.pow_cpow_nat_inv hn0 (by rw [e3]; linarith) (by rw [e3]; exact this.le)
    have hy1 : y = 1 := by
      have h9 : E a / R a = y := hc ha
      rw [← h9, e1]; exact div_self (by rw [← e1]; exact hR0 a ha)
    exact fun t ht => (hc ht).trans hy1
  intro t ht
  rw [(div_eq_one_iff_eq (hR0 t ht)).1 (key t ht)]; exact hRre t ht

/-- each angle is in a window -/
theorem win_ex {m : ℕ} {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ ((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) : ∃ p ≤ m + 1, p * Real.pi - Real.pi / 2 ≤ φ ∧ φ ≤ p * Real.pi + Real.pi / 2 := by
  have hpi := Real.pi_pos
  have e : φ = φ / Real.pi * Real.pi := (div_mul_cancel₀ _ hpi.ne').symm
  have h2 : 0 ≤ φ / Real.pi + 1 / 2 := by positivity
  have f1 := Nat.floor_le h2
  have f2 := Nat.lt_floor_add_one (φ / Real.pi + 1 / 2)
  set p := ⌊φ / Real.pi + 1 / 2⌋₊
  have g1 := mul_le_mul_of_nonneg_right f1 hpi.le
  have g2 := mul_lt_mul_of_pos_right f2 hpi
  rw [add_mul, ← e] at g1
  rw [add_mul, ← e, add_mul] at g2
  by_cases hp : p ≤ m + 1
  · exact ⟨p, hp, by linarith, by linarith⟩
  · have : ((m + 1 : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : m + 1 + 1 ≤ p)
    have := mul_le_mul_of_nonneg_right this hpi.le
    exact ⟨m + 1, le_rfl, by linarith, h1⟩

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

include hM χ in
theorem Xc_chP (l : B) (y : B → ℝ) : Xc M l (chP M y) = y l := by
  show ip M (simpleRoot l) (∑ j, y j • TWM.fundW M j) = y l
  rw [map_sum, Finset.sum_eq_single l (fun k _ hk => by rw [map_smul, LINKM.ip_om hM χ k l, ite_eq_right hk.symm, smul_zero]) fun h => absurd (Finset.mem_univ l) h, map_smul, LINKM.ip_om hM χ l l, ite_eq_left rfl]; simp

include hM χ in
theorem cham_of {y : B → ℝ} (h : ∀ l, 0 < y l) : Cham M (chP M y) := ⟨rfl, fun l => by have := Xc_chP hM χ l y; unfold Xc at this; rw [this]; exact h l⟩

theorem chP_cont : Continuous (chP M) := by
  have : Continuous fun y : B → ℝ => ∑ j, y j • TWM.fundW M j := continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
  exact this.prodMk continuous_const

/-- a positive root that is not `α_k` has a positive coefficient at another simple root -/
theorem PR_other {k : B} {b : V} (hb : b ∈ PR cs) (hne : b ≠ simpleRoot k) : ∃ i, i ≠ k ∧ 0 < b i := by
  by_contra hc
  have hc : ∀ i, i ≠ k → b i ≤ 0 := fun i hi => not_lt.1 fun h => hc ⟨i, hi, h⟩
  have h0 := ((mem_PR cs).1 hb).2
  have h1 : b = b k • simpleRoot k := by
    ext i; by_cases h : i = k
    · subst h; simp [simpleRoot]
    · rw [le_antisymm (hc i h) (h0 i)]; simp [simpleRoot, Finsupp.single_apply, Ne.symm h]
  have h2 := ((mem_PR cs).1 (CLHREAL.sj_PR cs k hb hne)).2 k
  have h3 : ρ cs (cs.simple k) (simpleRoot k) = -simpleRoot k := by
    rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self]; module
  rw [h1, map_smul, h3] at h2
  have h4 : 0 ≤ -(b k) := by simpa [simpleRoot] using h2
  have h5 : b k = 0 := le_antisymm (by linarith) (h0 k)
  rw [h5, zero_smul] at h1
  exact F16.Glue.root_ne_zero cs ((mem_PR cs).1 hb).1 h1

include hM hst hm2 hH in
/-- the image of a point of the open wall `x_k = 0` of `C` is a real point of the open wall `α_k = 0` -/
theorem wall_im {k : B} {x : B → ℝ} (hx : ∀ l, l ≠ k → 0 < x l) : ∃ y : B → ℝ, uM Φ' (chP M (Function.update x k 0)) = re2c y ∧ prR M (simpleRoot k) y = 0 ∧ ∀ l, l ≠ k → 0 < prR M (simpleRoot l) y := by
  have hup : ∀ δ : ℝ, 0 < δ → ∀ l, 0 < Function.update x k δ l := fun δ hδ l => by
    by_cases h : l = k
    · subst h; simpa using hδ
    · rw [Function.update_of_ne h]; exact hx l h
  have hc : Continuous fun δ : ℝ => uM Φ' (chP M (Function.update x k δ)) := (uM Φ').continuous.comp (chP_cont.comp (continuous_const.update k continuous_id))
  have hl : Tendsto (fun δ : ℝ => uM Φ' (chP M (Function.update x k δ))) (𝓝[>] 0) (𝓝 (uM Φ' (chP M (Function.update x k 0)))) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hre : ∀ δ : ℝ, 0 < δ → ∃ y ∈ oCh M, uM Φ' (chP M (Function.update x k δ)) = re2c y := fun δ hδ => (cham_re hM χ hm2 hst hH _).1 (cham_of hM χ (hup δ hδ))
  have him : ∀ i, (uM Φ' (chP M (Function.update x k 0)) i).im = 0 := fun i => by
    have h1 : Tendsto (fun δ : ℝ => (uM Φ' (chP M (Function.update x k δ)) i).im) (𝓝[>] 0) (𝓝 ((uM Φ' (chP M (Function.update x k 0)) i).im)) := (Complex.continuous_im.tendsto _).comp ((tendsto_pi_nhds.1 hl) i)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨y, -, e⟩ := hre δ hδ
    rw [e]; simp [re2c]
  let y : B → ℝ := fun i => (uM Φ' (chP M (Function.update x k 0)) i).re
  have ey : uM Φ' (chP M (Function.update x k 0)) = re2c y := funext fun i => Complex.ext rfl (by rw [him i]; simp [re2c])
  have hge : ∀ l, 0 ≤ prR M (simpleRoot l) y := fun l => by
    have h1 : Tendsto (fun δ : ℝ => (pr M (simpleRoot l) (uM Φ' (chP M (Function.update x k δ)))).re) (𝓝[>] 0) (𝓝 (prR M (simpleRoot l) y)) := by
      have h2 := (Complex.continuous_re.tendsto _).comp (((pr M (simpleRoot l)).continuous.tendsto _).comp hl)
      have h3 : (pr M (simpleRoot l) (uM Φ' (chP M (Function.update x k 0)))).re = prR M (simpleRoot l) y := by rw [ey, pr_re2c, Complex.ofReal_re]
      rw [← h3]; exact h2
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨y', hy', e⟩ := hre δ hδ
    rw [e, pr_re2c, Complex.ofReal_re]; exact (hy' l).le
  have hiff : ∀ l, prR M (simpleRoot l) y = 0 ↔ Function.update x k 0 l = 0 := fun l => by
    have h1 := uM_mir χ hH (b := simpleRoot l) ⟨1, l, by rw [map_one]; rfl⟩ (chP M (Function.update x k 0))
    rw [ey, pr_re2c, Complex.ofReal_eq_zero] at h1
    rw [← h1, ← Xc_chP hM χ l (Function.update x k 0)]
    exact ⟨fun h => h.1, fun h => ⟨h, by show ip M (simpleRoot l) (0 : V) = 0; rw [map_zero]⟩⟩
  refine ⟨y, ey, (hiff k).2 (by simp), fun l hl => lt_of_le_of_ne (hge l) fun h => ?_⟩
  have := (hiff l).1 h.symm
  rw [Function.update_of_ne hl] at this; exact (hx l hl).ne' this

include hM hst hm2 hH in
/-- near this point: only the mirror of `α_k`, and `e` has a positive real part -/
theorem wall_nb {k : B} {x : B → ℝ} (hx : ∀ l, l ≠ k → 0 < x l) {p : (B → ℂ) → ℂ} (hpos : ∀ y ∈ oCh M, (p (re2c y)).im = 0 ∧ 0 < (p (re2c y)).re) {N : Set (B → ℂ)} {e : (B → ℂ) → ℂ} (hN : IsOpen N)
    (hNw : ∀ x, prR M (simpleRoot k) x = 0 → (∀ l, l ≠ k → 0 < prR M (simpleRoot l) x) → re2c x ∈ N) (heN : AnalyticOnNhd ℂ e N) (he0 : ∀ z ∈ N, e z ≠ 0) (hpe : ∀ z ∈ N ∩ tube M, p z = pr M (simpleRoot k) z ^ (m + 1) * e z) :
    ∀ᶠ w in 𝓝 (uM Φ' (chP M (Function.update x k 0))), w ∈ N ∧ 0 < (e w).re ∧ ∀ b ∈ PR cs, b ≠ simpleRoot k → 0 < (pr M b w).re := by
  classical
  obtain ⟨y, ey, y1, y2⟩ := wall_im hM χ hm2 hst hH hx
  have hyN : re2c y ∈ N := hNw y y1 y2
  have hup : ∀ δ : ℝ, 0 < δ → ∀ l, 0 < Function.update x k δ l := fun δ hδ l => by
    by_cases h : l = k
    · subst h; simpa using hδ
    · rw [Function.update_of_ne h]; exact hx l h
  have hc : Continuous fun δ : ℝ => uM Φ' (chP M (Function.update x k δ)) := (uM Φ').continuous.comp (chP_cont.comp (continuous_const.update k continuous_id))
  have hl : Tendsto (fun δ : ℝ => uM Φ' (chP M (Function.update x k δ))) (𝓝[>] 0) (𝓝 (re2c y)) := by rw [← ey]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hec : ContinuousAt e (re2c y) := (heN _ hyN).continuousAt
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, (e (uM Φ' (chP M (Function.update x k δ)))).im = 0 ∧ 0 < (e (uM Φ' (chP M (Function.update x k δ)))).re := by
    filter_upwards [hl.eventually (hN.mem_nhds hyN), self_mem_nhdsWithin] with δ h1 h2
    obtain ⟨y', hy', e1⟩ := (cham_re hM χ hm2 hst hH _).1 (cham_of hM χ (hup δ h2))
    rw [e1] at h1 ⊢
    have h3 := hpe _ ⟨h1, OBEDGE.re2c_tube.2 hy'⟩
    obtain ⟨h4, h5⟩ := hpos y' hy'
    rw [h3, pr_re2c, ← Complex.ofReal_pow] at h4 h5
    rw [Complex.im_ofReal_mul] at h4
    rw [Complex.re_ofReal_mul] at h5
    have h6 : 0 < prR M (simpleRoot k) y' ^ (m + 1) := pow_pos (hy' k) _
    exact ⟨(mul_eq_zero.1 h4).resolve_left h6.ne', (mul_pos_iff_of_pos_left h6).1 h5⟩
  have he : 0 < (e (re2c y)).re := by
    have l1 : (e (re2c y)).im = 0 := tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (hec.tendsto.comp hl)) (tendsto_const_nhds.congr' (hev.mono fun δ h => h.1.symm))
    have l2 : 0 ≤ (e (re2c y)).re := ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hec.tendsto.comp hl)) (hev.mono fun δ h => h.2.le)
    exact lt_of_le_of_ne l2 fun h => he0 _ hyN (Complex.ext h.symm l1)
  rw [ey]
  refine (hN.eventually_mem hyN).and (Filter.Eventually.and ((Complex.continuous_re.continuousAt.comp hec).eventually (lt_mem_nhds he)) ((Finset.eventually_all _).2 fun b hb => ?_))
  by_cases hne : b = simpleRoot k
  · exact Eventually.of_forall fun _ h => absurd hne h
  · have h1 : 0 < (pr M b (re2c y)).re := by
      obtain ⟨i, hi, hbi⟩ := PR_other hb hne
      rw [CLHREAL.pr_sum, Complex.re_sum]
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · rw [pr_re2c, Complex.re_ofReal_mul, Complex.ofReal_re]
        refine mul_nonneg (((mem_PR cs).1 hb).2 j) ?_
        by_cases hj : j = k
        · rw [hj, y1]
        · exact (y2 j hj).le
      · rw [pr_re2c, Complex.re_ofReal_mul, Complex.ofReal_re]; exact mul_pos hbi (y2 i hi)
    exact ((Complex.continuous_re.comp (pr M b).continuous).continuousAt.eventually (lt_mem_nhds h1)).mono fun w hw _ => hw

set_option maxHeartbeats 4000000 in
include hM hst hm2 hH in
/-- **the numbers `a_i`, `a_k` of two neighbours are equal** -/
theorem nb_eq {p : B → (B → ℂ) → ℂ} {a : B → ℝ} (hps : ∀ l, ∀ z ∈ tube M, IsSolm cs χ m (p l) z) (hpos : ∀ l, ∀ y ∈ oCh M, (p l (re2c y)).im = 0 ∧ 0 < (p l (re2c y)).re) (ha0 : ∀ l, 0 < a l) (ha : ∀ l z, Cham M z → (Xc M l z : ℂ) = a l * p l (uM Φ' z))
    {k i : B} (hk : χ.colour k = true) (hi : χ.colour i = false) (hG : Gam M i k ≠ 0) (hT : IsTurnm cs χ m 1 k (fun z => uS χ m i * p i z) (Tq χ m (fun k z => uS χ m k * p k z) k i))
    {N : Set (B → ℂ)} {e : (B → ℂ) → ℂ} (hN : IsOpen N) (hNw : ∀ x, prR M (simpleRoot k) x = 0 → (∀ l, l ≠ k → 0 < prR M (simpleRoot l) x) → re2c x ∈ N) (heN : AnalyticOnNhd ℂ e N) (he0 : ∀ z ∈ N, e z ≠ 0) (hpe : ∀ z ∈ N ∩ tube M, p k z = pr M (simpleRoot k) z ^ (m + 1) * e z) :
    a i = a k := by
  classical
  have hm : 1 ≤ m := by omega
  have hpi := Real.pi_pos
  obtain ⟨b1, b2, b3, b4⟩ := ph_b m hm2
  have hik : i ≠ k := fun h => by rw [h, hk] at hi; exact Bool.noConfusion hi
  have huc := (uM Φ').continuous
  have hx1 : ∀ l, l ≠ k → (0 : ℝ) < (fun _ : B => (1 : ℝ)) l := fun _ _ => one_pos
  have hnb := wall_nb hM χ hm2 hst hH (x := fun _ => 1) hx1 (hpos k) hN hNw heN he0 hpe
  obtain ⟨δ, hδ, γ, g1, g2, g3, g4⟩ := walk_ex hM χ hm2 hst hk (x := fun _ => 1) hx1 (U := {z | uM Φ' z ∈ N ∧ 0 < (e (uM Φ' z)).re ∧ ∀ b ∈ PR cs, b ≠ simpleRoot k → 0 < (pr M b (uM Φ' z)).re}) (huc.continuousAt.eventually hnb)
  set z0 : V × V := chP M (Function.update (fun _ => 1) k δ) with hz0d
  have hz0 : Cham M z0 := cham_of hM χ fun l => by
    by_cases h : l = k
    · subst h; simpa using hδ
    · rw [Function.update_of_ne h]; exact one_pos
  have x0k : Xc M k z0 = δ := by rw [hz0d, Xc_chP hM χ]; simp
  have x0i : Xc M i z0 = 1 := by rw [hz0d, Xc_chP hM χ, Function.update_of_ne hik]
  have ht0 : uM Φ' z0 ∈ tube M := by obtain ⟨y, hy, e1⟩ := (cham_re hM χ hm2 hst hH z0).1 hz0; rw [e1]; exact OBEDGE.re2c_tube.2 hy
  have hpp : ph0 m ≤ ph1 m := by nlinarith
  let w : ℝ → B → ℂ := fun φ => uM Φ' (γ φ)
  have hw : Continuous w := huc.comp g1
  have hwin : ∀ φ ∈ Icc (ph0 m) (ph1 m), ∃ q ≤ m + 1, q * Real.pi - Real.pi / 2 ≤ φ ∧ φ ≤ q * Real.pi + Real.pi / 2 := fun φ hφ => win_ex (b2.trans hφ.1) (hφ.2.trans b4)
  have hU : ∀ φ ∈ Icc (ph0 m) (ph1 m), w φ ∈ N ∧ 0 < (e (w φ)).re ∧ ∀ b ∈ PR cs, b ≠ simpleRoot k → 0 < (pr M b (w φ)).re := fun φ hφ => by
    obtain ⟨q, q1, q2, q3⟩ := hwin φ hφ
    exact (g4 q q1 φ q2 q3 hφ.2).2
  let β : ℝ → ℂ := fun φ => pr M (simpleRoot k) (w φ)
  have hβ : Continuous β := (pr M (simpleRoot k)).continuous.comp hw
  have hreg : ∀ φ ∈ Icc (ph0 m) (ph1 m), β φ ≠ 0 → ¬ OnMir cs (γ φ) := fun φ hφ h0 ⟨g, h1, h2, h3⟩ => by
    obtain ⟨b, c1, c2, c3⟩ := rf_root' h1
    have hon : OnM M b (γ φ) := by
      rw [c3] at h2 h3
      exact ⟨(smul_eq_zero.1 (sub_eq_self.1 h2)).resolve_right c2, (smul_eq_zero.1 (sub_eq_self.1 h3)).resolve_right c2⟩
    have h4 := (uM_mir χ hH c1 (γ φ)).1 hon
    have hbr : b ∈ roots cs := by obtain ⟨g', l, rfl⟩ := c1; exact F16.Glue.geometricRepresentation_mem_roots cs g' (F16.Glue.simpleRoot_mem_roots cs l)
    have h5 := CLHREAL.pb_mem cs hbr
    have h6 : pr M (CLHREAL.pb b) (w φ) = 0 := by
      rcases CLHREAL.pb_or b with h | h <;> rw [h]
      · exact h4
      · rw [CLHREAL.pr_neg]; show -(pr M b (uM Φ' (γ φ))) = 0; rw [h4, neg_zero]
    by_cases h7 : CLHREAL.pb b = simpleRoot k
    · rw [h7] at h6; exact h0 h6
    · have := (hU φ hφ).2.2 _ h5 h7; rw [h6] at this; simp at this
  have hβ0 : (β (ph0 m)).im = 0 ∧ 0 < (β (ph0 m)).re := by
    obtain ⟨y, hy, e1⟩ := (cham_re hM χ hm2 hst hH z0).1 hz0
    show (pr M (simpleRoot k) (uM Φ' (γ (ph0 m)))).im = 0 ∧ 0 < (pr M (simpleRoot k) (uM Φ' (γ (ph0 m)))).re
    rw [g2, e1, pr_re2c]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact hy k⟩
  have hepk := ep_ph χ (m := m) hk
  have hq0 : ∀ S, γ (ph0 m + 0 * (S - ph0 m)) = z0 := fun S => by rw [zero_mul, add_zero, g2]
  have star : ∀ S ∈ Icc (ph0 m) (ph1 m), (∀ φ ∈ Icc (ph0 m) S, β φ ≠ 0) → (δ : ℂ) * Complex.exp (S * Complex.I) = ep χ m k * a k * (β S ^ (m + 1) * e (w S)) := by
    intro S hS hnz
    have hin0 : ph0 m ∈ Icc (ph0 m) (ph1 m) := Set.left_mem_Icc.2 hpp
    rcases eq_or_lt_of_le hS.1 with h | h
    · rw [← h, ← hepk]
      have h1 := ha k z0 hz0
      have h2 := hpe _ ⟨by have := (hU _ hin0).1; show uM Φ' z0 ∈ N; rw [← g2]; exact this, ht0⟩
      rw [x0k, h2] at h1
      have h3 : w (ph0 m) = uM Φ' z0 := by show uM Φ' (γ _) = _; rw [g2]
      show _ = _ * (pr M (simpleRoot k) (w (ph0 m)) ^ (m + 1) * _)
      rw [h3, h1]; ring
    · obtain ⟨g, k1, k2, k3⟩ := start_g hM χ hm2 hst hH (l := k) (hps k) (ha k) hz0
      have hS0 : 0 < S - ph0 m := by linarith
      let q : ℝ → V × V := fun t => γ (ph0 m + t * (S - ph0 m))
      have hq : ContinuousOn q (Icc 0 1) := (g1.comp (by fun_prop)).continuousOn
      have hin : ∀ t ∈ Icc (0 : ℝ) 1, ph0 m + t * (S - ph0 m) ∈ Icc (ph0 m) S := fun t ht => ⟨by have := mul_nonneg ht.1 hS0.le; linarith, by have := mul_le_mul_of_nonneg_right ht.2 hS0.le; linarith⟩
      have hin' : ∀ {φ}, φ ∈ Icc (ph0 m) S → φ ∈ Icc (ph0 m) (ph1 m) := fun h => ⟨h.1, h.2.trans hS.2⟩
      have hqr : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (q t) := fun t ht => hreg _ (hin' (hin t ht)) (hnz _ (hin t ht))
      obtain ⟨G, G1, G2⟩ := fct_ex hM χ hm2 hst hq hqr (g := g) (by show Fl χ st m (γ _) g; rw [hq0]; exact k1)
      have t1 := track hM χ hm2 hst hk hδ g1 (fun p hp φ a1 a2 a3 => (g4 p hp φ a1 a2 a3).1) h hS.2 (fun φ hφ => hreg φ (hin' hφ) (hnz φ hφ)) G1 (T := Pi.single k 1) (by rw [G2, g2, (ringC hM χ hm2 hst hk).1]; exact k2)
      have t2 := same_on hM χ hm2 hst hH hq hqr G1 (H := fun z => ep χ m k * a k * (pr M (simpleRoot k) z ^ (m + 1) * e z)) (fun t ht => by
        have := (hU _ (hin' (hin t ht))).1
        exact analyticAt_const.mul ((((pr M (simpleRoot k)).analyticAt _).pow _).mul (heN _ this))) (by
        show ∀ᶠ z in 𝓝 (γ _), _
        rw [hq0, G2]
        have h5 : uM Φ' z0 ∈ N ∩ tube M := ⟨by have := (hU _ hin0).1; rw [← g2]; exact this, ht0⟩
        filter_upwards [k3, huc.continuousAt.eventually ((hN.inter OBEDGE.isOpen_tube).mem_nhds h5)] with z c1 c2
        rw [c1, hpe _ c2])
      have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
      have e1 : ph0 m + 1 * (S - ph0 m) = S := by ring
      obtain ⟨p', p1, p2, p3⟩ := hwin S hS
      have t3 := t1 p' p1 1 h1I (by rw [e1]; exact p2) (by rw [e1]; exact p3)
      have t4 := (t2 1 h1I).self_of_nhds
      change G 1 (γ (ph0 m + 1 * (S - ph0 m))) = _ at t4
      change _ = ep χ m k * a k * (pr M (simpleRoot k) (uM Φ' (γ (ph0 m + 1 * (S - ph0 m)))) ^ (m + 1) * e (uM Φ' (γ (ph0 m + 1 * (S - ph0 m))))) at t4
      rw [e1] at t3 t4
      have h6 := (g4 p' p1 S p2 p3 hS.2).1
      have t5 := t3.self_of_nhds h6.1
      rw [t4] at t5
      show _ = _ * (pr M (simpleRoot k) (uM Φ' (γ S)) ^ (m + 1) * e (uM Φ' (γ S)))
      rw [t5, Finset.sum_eq_single k (fun l _ hl => by unfold Tp; rw [ite_eq_right hl, Pi.single_eq_of_ne hl]; simp) fun h => absurd (Finset.mem_univ k) h, h6.2 k]
      have s0 : ∑ e ∈ Finset.univ.erase k, (Pi.single k 1 : B → ℝ) e * Gam M e k = 0 := Finset.sum_eq_zero fun l hl => by rw [Pi.single_eq_of_ne (Finset.mem_erase.1 hl).1, zero_mul]
      unfold Tp wW; rw [ite_eq_left rfl, ite_eq_left rfl, s0, mul_zero, ite_self, add_zero, Pi.single_eq_same]
      push_cast
      rw [show (-1 : ℂ) ^ p' * 1 * ((-1) ^ p' * (δ * Complex.exp (S * Complex.I))) = ((-1) ^ p' * (-1) ^ p') * (δ * Complex.exp (S * Complex.I)) by ring, ← mul_pow]; norm_num
  have hin0 : ph0 m ∈ Icc (ph0 m) (ph1 m) := Set.left_mem_Icc.2 hpp
  have hin1 : ph1 m ∈ Icc (ph0 m) (ph1 m) := Set.right_mem_Icc.2 hpp
  have hepk0 : ep χ m k ≠ 0 := ep_ne χ k
  have hak0 : (a k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ha0 k).ne'
  have hnz : ∀ φ ∈ Icc (ph0 m) (ph1 m), β φ ≠ 0 := by
    by_contra hcon
    obtain ⟨φ0, hφ0, hφ1⟩ : ∃ φ ∈ Icc (ph0 m) (ph1 m), β φ = 0 := by
      by_contra h; exact hcon fun φ hφ h0 => h ⟨φ, hφ, h0⟩
    let K : Set ℝ := Icc (ph0 m) (ph1 m) ∩ β ⁻¹' {0}
    have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hβ)
    have hm1 := hK.sInf_mem ⟨φ0, hφ0, hφ1⟩
    set S := sInf K with hSd
    have hS0 : β S = 0 := hm1.2
    have hlt : ph0 m < S := lt_of_le_of_ne hm1.1.1 fun h => by have := hβ0.2; rw [h, hS0] at this; simp at this
    have hbel : ∀ T ∈ Set.Ioo (ph0 m) S, (δ : ℂ) * Complex.exp (T * Complex.I) = ep χ m k * a k * (β T ^ (m + 1) * e (w T)) := fun T hT => by
      refine star T ⟨hT.1.le, hT.2.le.trans hm1.1.2⟩ fun φ hφ h0 => ?_
      have : S ≤ φ := csInf_le hK.bddBelow ⟨⟨hφ.1, hφ.2.trans (hT.2.le.trans hm1.1.2)⟩, h0⟩
      linarith [hφ.2, hT.2]
    have c1 : ContinuousAt (fun T : ℝ => ep χ m k * a k * (β T ^ (m + 1) * e (w T))) S :=
      continuousAt_const.mul ((hβ.continuousAt.pow _).mul (ContinuousAt.comp (f := w) (g := e) (heN _ (hU S hm1.1).1).continuousAt hw.continuousAt))
    have c2 : ContinuousAt (fun T : ℝ => (δ : ℂ) * Complex.exp (T * Complex.I)) S := by fun_prop
    haveI : (𝓝[<] S).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, hlt⟩
    have h1 := tendsto_nhds_unique (c2.tendsto.mono_left nhdsWithin_le_nhds) ((c1.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [Ioo_mem_nhdsLT hlt] with T hT using (hbel T hT).symm))
    rw [hS0, zero_pow (by omega), zero_mul, mul_zero] at h1
    exact (mul_ne_zero (Complex.ofReal_ne_zero.2 hδ.ne') (Complex.exp_ne_zero _)) h1
  have star' : ∀ φ ∈ Icc (ph0 m) (ph1 m), (δ : ℂ) * Complex.exp (φ * Complex.I) = ep χ m k * a k * (β φ ^ (m + 1) * e (w φ)) := fun φ hφ => star φ hφ fun ψ hψ => hnz ψ ⟨hψ.1, hψ.2.trans hφ.2⟩
  have hang : ∀ φ ∈ Icc (ph0 m) (ph1 m), (β φ).re = 0 → 0 < (β φ).im := by
    let α : ℝ → ℝ := fun φ => (φ - ph0 m) / (m + 1)
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    let E : ℝ → ℂ := fun φ => β φ * Complex.exp (((-(α φ) : ℝ) : ℂ) * Complex.I)
    have hEc : Continuous E := hβ.mul (by show Continuous fun φ : ℝ => Complex.exp (((-((φ - ph0 m) / (m + 1)) : ℝ) : ℂ) * Complex.I); fun_prop)
    have hEn : ∀ φ ∈ Icc (ph0 m) (ph1 m), 0 < (E φ ^ (m + 1)).re := fun φ hφ => by
      have h1 := star' φ hφ
      have h2 := (hU φ hφ).2.1
      have h3 : e (w φ) ≠ 0 := fun h => by rw [h] at h2; simp at h2
      have h4 : E φ ^ (m + 1) = ((δ / a k : ℝ) : ℂ) * (e (w φ))⁻¹ := by
        show (β φ * _) ^ (m + 1) = _
        rw [mul_pow, ← Complex.exp_nat_mul]
        have h5 : ((m + 1 : ℕ) : ℂ) * (((-(α φ) : ℝ) : ℂ) * Complex.I) = -(φ * Complex.I) + ph0 m * Complex.I := by
          have : ((m + 1 : ℕ) : ℂ) * ((-(α φ) : ℝ) : ℂ) = ((-(φ - ph0 m) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]; congr 1
            show ((m + 1 : ℕ) : ℝ) * -((φ - ph0 m) / (m + 1)) = _
            push_cast; field_simp
          rw [← mul_assoc, this]; push_cast; ring
        rw [h5, Complex.exp_add, ← hepk, Complex.exp_neg]
        have h6 := Complex.exp_ne_zero (φ * Complex.I)
        push_cast; field_simp
        linear_combination -h1
      rw [h4, Complex.re_ofReal_mul, Complex.inv_re]
      exact mul_pos (div_pos hδ (ha0 k)) (div_pos h2 (Complex.normSq_pos.2 h3))
    have hE0 : E (ph0 m) = β (ph0 m) := by show β _ * Complex.exp (((-((ph0 m - ph0 m) / (m + 1)) : ℝ) : ℂ) * Complex.I) = _; simp
    have hEre := re_pos hpp (n := m + 1) (by omega) hEc.continuousOn hEn (by rw [hE0]; exact hβ0)
    intro φ hφ h0
    by_contra hneg
    have h1 := hEre φ hφ
    have h2 : (E φ).re = (β φ).im * Real.sin (α φ) := by
      show (β φ * Complex.exp (((-(α φ) : ℝ) : ℂ) * Complex.I)).re = _
      rw [Complex.mul_re, h0, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
    have h3 : 0 ≤ Real.sin (α φ) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (by linarith [hφ.1]) hm1.le) ((div_le_iff₀ hm1).2 ?_)
      have := hφ.2; unfold ph1 at this; linarith
    rw [h2] at h1
    have := mul_nonneg (by linarith [not_lt.1 hneg] : 0 ≤ -(β φ).im) h3
    linarith
  obtain ⟨F, F1, F2, F3⟩ := hT
  have usi : uS χ m i = 1 := by unfold uS; rw [hi]; rfl
  have epi : ep χ m i = 1 := by unfold ep; simp [hi]
  let al : (B → ℂ) →L[ℂ] ℂ := pr M (simpleRoot k)
  let Q : (B → ℂ) → ℂ := Tq χ m (fun k z => uS χ m k * p k z) k i
  let H : (B → ℂ) → ℂ := fun z => a i * (if 0 < (al z).re then p i z else if (al z).re < 0 then Q (wC cs (cs.simple k) z) else F z)
  have hQd : ∀ z, Q z = uS χ m i * p i z + (Gam M k i : ℂ) * (uS χ m k * p k z) := fun z => by
    show Tq χ m (fun k z => uS χ m k * p k z) k i z = _
    have eG : Z3Wall.Gam M k i = Gam M k i := by rw [gam_cos]; unfold Z3Wall.Gam; first | rfl | (rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]; ring)
    unfold Tq; rw [if_neg hik, if_pos hk, one_mul, eG]
  have hQ : ∀ z ∈ tube M, AnalyticAt ℂ Q z := fun z hz => by
    have e1 : Q = fun z => uS χ m i * p i z + (Gam M k i : ℂ) * (uS χ m k * p k z) := funext hQd
    rw [e1]
    exact (analyticAt_const.mul (hps i z hz).1).add (analyticAt_const.mul (analyticAt_const.mul (hps k z hz).1))
  have hsim : ∀ l, simpleRoot l ∈ PR cs := fun l => CLHREAL.simple_PR cs l
  have htub : ∀ z, (∀ b ∈ PR cs, b ≠ simpleRoot k → 0 < (pr M b z).re) → 0 < (al z).re → z ∈ tube M := fun z h1 h2 l => by
    by_cases h : l = k
    · rw [h]; exact h2
    · exact h1 _ (hsim l) fun e => h (Finsupp.single_left_injective one_ne_zero e)
  have hstub : ∀ z, (∀ b ∈ PR cs, b ≠ simpleRoot k → 0 < (pr M b z).re) → (al z).re < 0 → wC cs (cs.simple k) z ∈ tube M := fun z h1 h2 => htub _ (fun b hb hne => by
      rw [CLHREAL.pr_sj]
      refine h1 _ (CLHREAL.sj_PR cs k hb hne) fun e => ?_
      have h3 : ρ cs (cs.simple k) (simpleRoot k) = -simpleRoot k := by
        rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self]; module
      have h4 : ρ cs (cs.simple k) (ρ cs (cs.simple k) b) = b := by rw [← Module.End.mul_apply, ← map_mul, cs.simple_mul_simple_self, map_one]; rfl
      rw [e, h3] at h4
      have h5 := ((mem_PR cs).1 hb).2 k
      rw [← h4] at h5; simp [simpleRoot] at h5; linarith) (by show 0 < (pr M (simpleRoot k) _).re; rw [CLHREAL.pr_sj_self]; have : (pr M (simpleRoot k) z).re < 0 := h2; simpa using this)
  have hHA : ∀ φ ∈ Icc (ph0 m) (ph1 m), AnalyticAt ℂ H (w φ) := fun φ hφ => by
    have hop : ∀ᶠ z in 𝓝 (w φ), ∀ b ∈ PR cs, b ≠ simpleRoot k → 0 < (pr M b z).re := by
      refine (Finset.eventually_all _).2 fun b hb => ?_
      by_cases h : b = simpleRoot k
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact ((Complex.continuous_re.comp (pr M b).continuous).continuousAt.eventually (lt_mem_nhds ((hU φ hφ).2.2 b hb h))).mono fun _ h _ => h
    have hrc : Continuous fun z => (al z).re := Complex.continuous_re.comp al.continuous
    have hic : Continuous fun z => (al z).im := Complex.continuous_im.comp al.continuous
    rcases lt_trichotomy (β φ).re 0 with h | h | h
    · have h1 : AnalyticAt ℂ (fun z => (a i : ℂ) * Q (wC cs (cs.simple k) z)) (w φ) :=
        analyticAt_const.mul (AnalyticAt.comp (g := Q) (f := fun z => wC cs (cs.simple k) z) (hQ _ (hstub _ (hU φ hφ).2.2 h)) ((wC cs (cs.simple k)).analyticAt _))
      refine h1.congr ?_
      filter_upwards [hrc.continuousAt.eventually (gt_mem_nhds h)] with z hz
      show _ = (a i : ℂ) * (if 0 < (al z).re then _ else if (al z).re < 0 then _ else _)
      rw [if_neg (not_lt.2 (le_of_lt hz)), if_pos hz]
    · have h0 := hang φ hφ h
      have hD : w φ ∈ Dj cs 1 k := (mem_Dj cs).2 ⟨(hU φ hφ).2.2, by rw [one_mul]; exact h0⟩
      refine (analyticAt_const.mul (F1 _ hD).1 : AnalyticAt ℂ (fun z => (a i : ℂ) * F z) (w φ)).congr ?_
      filter_upwards [hop, hic.continuousAt.eventually (lt_mem_nhds h0)] with z hz1 hz2
      have hzD : z ∈ Dj cs 1 k := (mem_Dj cs).2 ⟨hz1, by rw [one_mul]; exact hz2⟩
      show (a i : ℂ) * F z = (a i : ℂ) * (if 0 < (al z).re then _ else if (al z).re < 0 then _ else _)
      split_ifs with c1 c2
      · rw [F2 z (htub z hz1 c1) hzD]; simp only [usi, one_mul]
      · have := F3 (wC cs (cs.simple k) z) (hstub z hz1 c2) (by rw [CLHREAL.wa_eq, CLHREAL.wC_sj]; exact hzD)
        rw [CLHREAL.wa_eq, CLHREAL.wC_sj] at this
        rw [← this]
      · rfl
    · refine (analyticAt_const.mul (hps i _ (htub _ (hU φ hφ).2.2 h)).1 : AnalyticAt ℂ (fun z => (a i : ℂ) * p i z) (w φ)).congr ?_
      filter_upwards [hrc.continuousAt.eventually (lt_mem_nhds h)] with z hz
      show (a i : ℂ) * p i z = (a i : ℂ) * (if 0 < (al z).re then _ else _)
      rw [if_pos hz]
  obtain ⟨g, k1, k2, k3⟩ := start_g hM χ hm2 hst hH (l := i) (hps i) (ha i) hz0
  have h : ph0 m < ph1 m := by nlinarith
  have hS0 : 0 < ph1 m - ph0 m := by linarith
  let q : ℝ → V × V := fun t => γ (ph0 m + t * (ph1 m - ph0 m))
  have hq : ContinuousOn q (Icc 0 1) := (g1.comp (by fun_prop)).continuousOn
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ph0 m + t * (ph1 m - ph0 m) ∈ Icc (ph0 m) (ph1 m) := fun t ht => ⟨by have := mul_nonneg ht.1 hS0.le; linarith, by have := mul_le_mul_of_nonneg_right ht.2 hS0.le; linarith⟩
  have hqr : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (q t) := fun t ht => hreg _ (hin t ht) (hnz _ (hin t ht))
  obtain ⟨G, G1, G2⟩ := fct_ex hM χ hm2 hst hq hqr (g := g) (by show Fl χ st m (γ _) g; rw [hq0]; exact k1)
  have t1 := track hM χ hm2 hst hk hδ g1 (fun p hp φ a1 a2 a3 => (g4 p hp φ a1 a2 a3).1) h le_rfl (fun φ hφ => hreg φ hφ (hnz φ hφ)) G1 (T := Pi.single i 1) (by rw [G2, g2, (ringC hM χ hm2 hst hk).1]; exact k2)
  have t2 := same_on hM χ hm2 hst hH hq hqr G1 (H := H) (fun t ht => hHA _ (hin t ht)) (by
    show ∀ᶠ z in 𝓝 (γ _), _
    rw [hq0, G2]
    filter_upwards [k3, (Complex.continuous_re.comp (al.continuous.comp huc)).continuousAt.eventually (lt_mem_nhds (ht0 k))] with z c1 c2
    rw [c1, epi, one_mul]
    show _ = (a i : ℂ) * (if 0 < (al (uM Φ' z)).re then _ else _)
    rw [if_pos (show 0 < (al (uM Φ' z)).re from c2)])
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have e1 : ph0 m + 1 * (ph1 m - ph0 m) = ph1 m := by ring
  have p2 : ((m + 1 : ℕ) : ℝ) * Real.pi - Real.pi / 2 ≤ ph1 m := by push_cast; linarith
  have t3 := t1 (m + 1) le_rfl 1 h1I (by rw [e1]; exact p2) (by rw [e1]; exact b4)
  have t4 := (t2 1 h1I).self_of_nhds
  change G 1 (γ (ph0 m + 1 * (ph1 m - ph0 m))) = H (uM Φ' (γ (ph0 m + 1 * (ph1 m - ph0 m)))) at t4
  rw [e1] at t3 t4
  have h6 := (g4 (m + 1) le_rfl (ph1 m) p2 b4 le_rfl).1
  have t5 := t3.self_of_nhds h6.1
  rw [t4] at t5
  have hend : uM Φ' (γ (ph1 m)) = wC cs (cs.simple k) (uM Φ' z0) := by rw [g3, uM_W χ hH, gC_wC]
  have hneg : (al (uM Φ' (γ (ph1 m)))).re < 0 := by
    show (pr M (simpleRoot k) _).re < 0
    rw [hend, CLHREAL.pr_sj_self, Complex.neg_re]; have := ht0 k; linarith
  have hHv : H (uM Φ' (γ (ph1 m))) = a i * Q (uM Φ' z0) := by
    show (a i : ℂ) * (if 0 < (al _).re then _ else if (al _).re < 0 then _ else _) = _
    rw [if_neg (not_lt.2 hneg.le), if_pos hneg, hend, CLHREAL.wC_sj]
  have hQv : Q (uM Φ' z0) = p i (uM Φ' z0) + (Gam M k i : ℂ) * (Complex.I ^ m * p k (uM Φ' z0)) := by
    rw [hQd, usi, one_mul]; congr 2; unfold uS; rw [if_pos hk]
  have hS1 : ∑ e ∈ Finset.univ.erase k, (Pi.single i 1 : B → ℝ) e * Gam M e k = Gam M i k := by
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_mul]) fun h => absurd (Finset.mem_erase.2 ⟨hik, Finset.mem_univ i⟩) h, Pi.single_eq_same, one_mul]
  have hex : Complex.exp ((ph1 m : ℂ) * Complex.I) = (-1) ^ (m + 1) * ep χ m k := by
    rw [hepk]; unfold ph1; push_cast; rw [add_mul, Complex.exp_add, mul_assoc, show ((m : ℂ) + 1) * (Real.pi * Complex.I) = ((m + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hHv, hQv, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sum_eq_single i (fun l hl hl' => by unfold Tp; rw [if_neg (Finset.mem_erase.1 hl).1, Pi.single_eq_of_ne hl']; simp) (fun h => absurd (Finset.mem_erase.2 ⟨hik, Finset.mem_univ i⟩) h), h6.2 k, h6.2 i] at t5
  have hmu : muC m (m + 1) (ph1 m) = 0 := by unfold muC; rw [if_neg (by omega), if_neg (by omega), sub_self, zero_div]
  unfold Tp wW at t5
  rw [if_pos rfl, if_pos rfl, if_neg hik, if_neg hik, hS1, if_neg (by omega), Pi.single_eq_same, Pi.single_eq_of_ne hik.symm, hmu, hex, epi] at t5
  have r1 := ha i z0 hz0
  have r2 := ha k z0 hz0
  rw [x0i] at r1; rw [x0k] at r2
  have hpk : p k (uM Φ' z0) ≠ 0 := fun h => by rw [h, mul_zero] at r2; exact hδ.ne' (Complex.ofReal_eq_zero.1 r2)
  have hsgn : (-1 : ℂ) ^ (m + 1 + 1 + (m - m / 2)) * ((-1) ^ (m + 1) * (-1) ^ (m + 1)) * ep χ m k = Complex.I ^ m := by
    have hq : (-1 : ℂ) ^ (m + 1) * (-1) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [hq, mul_one]
    unfold ep
    rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
    · rw [if_neg (by omega), mul_one, show m + 1 + 1 + (m - m / 2) = 2 * (r + 1) + r by omega, hr, pow_mul Complex.I, Complex.I_sq, pow_add, pow_mul]; norm_num
    · rw [if_pos ⟨by rw [hk]; decide, by omega⟩, show m + 1 + 1 + (m - m / 2) = 2 * (r + 2) + r by omega, hr, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq, pow_add, pow_mul]; norm_num
  have hsym : Gam M k i = Gam M i k := by rw [gam_cos, gam_cos, M.symmetric]
  have hGc : (Gam M i k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hG
  have key : (Gam M i k : ℂ) * (Complex.I ^ m * p k (uM Φ' z0)) * ((a i : ℂ) - a k) = 0 := by
    rw [hsym] at t5
    push_cast at t5 r1
    rw [← hsgn] at t5 ⊢
    linear_combination t5 + r1 + (Gam M i k : ℂ) * ((-1 : ℂ) ^ (m + 1 + 1 + (m - m / 2)) * ((-1) ^ (m + 1) * (-1) ^ (m + 1)) * ep χ m k) * r2
  have hIm : Complex.I ^ m ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left (mul_ne_zero hGc (mul_ne_zero hIm hpk)))

end A

end PLZ5
