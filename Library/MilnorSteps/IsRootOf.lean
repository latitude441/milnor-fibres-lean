/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.SolEmpty

@[expose] public section

/-!
# The period map, the mirrors, and the chart at the base point near one wall

HAND PROOF. (1) `mir_uM`: the period map `uM` commutes with `W`. For a simple root, `z` is on the mirror exactly if the reflection fixes `z`, and this holds exactly if the reflection fixes `uM(z)`, because `uM` is injective. A general root is `u α_i`, and the claim follows by the action of `u`. (2) `kap_mir`: let `z` be the point of the path `κ_0` with the coordinates `x_l > 0` for `l ≠ j`, `x_j = 0`, and the angles `θ_l`
in an interval of length `μ = πm/(mh+2) < π`. For a root `b ≥ 0`, `∑ x_l b_l cos(θ_l + μ/2)` is a combination of `⟨b, Re z⟩` and `⟨b, Im z⟩`. If both are 0 the sum is 0. All its terms are `≥ 0` and all cosines are positive, so `b_l = 0` for `l ≠ j`. So the path meets no other mirror than that of `α_j`; the converse is clear. (3) `loc_O`: near a point `z₀` of this kind let `E` be the square of the coordinate that belongs to the vertex
outside `D = O ∖ v_j`. It does not depend on the facet (`sq_eq`), it is analytic in `uM` off the mirrors, and it tends to 0 at the mirrors. The local normal form (`norm_one`) gives an analytic `u` with `u = 1` at the point, such that near each interior point of `St(O)` close to `z₀` the coordinate `Q_j` is a constant times `(α_j · u)^(m+1)`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open STARM (Lst)

open SOLM (IsSolm)

open CLSOL (RR mem_RR)

open Z3Flat

open Z3Sec (YC Zr)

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

include hH in
/-- the period map carries the mirrors to the mirrors -/
theorem mir_uM {b : V} (hb : IsRoot cs b) (z : V × V) : pr M b (uM Φ' z) = 0 ↔ ip M b z.1 = 0 ∧ ip M b z.2 = 0 := by
  obtain ⟨u, i, rfl⟩ := hb
  have key : ∀ z : V × V, pr M (simpleRoot i) (uM Φ' z) = 0 ↔ ip M (simpleRoot i) z.1 = 0 ∧ ip M (simpleRoot i) z.2 = 0 := fun z => by
    have h1 : uM Φ' (FUSSRAY.wL cs (cs.simple i) z) = uM Φ' z - (2 * pr M (simpleRoot i) (uM Φ' z)) • cv (simpleRoot i) := by
      rw [uM_W χ hH, gC_wC, HREALM.wC_simple]
    have hcv : (cv (simpleRoot i) : B → ℂ) ≠ 0 := fun h => by
      have := congrFun h i; simp [cv, simpleRoot] at this
    have hsr : (simpleRoot i : V) ≠ 0 := fun h => by have := DFunLike.congr_fun h i; simp [simpleRoot] at this
    have h2 : pr M (simpleRoot i) (uM Φ' z) = 0 ↔ FUSSRAY.wL cs (cs.simple i) z = z := by
      rw [← (uM Φ').injective.eq_iff, h1, sub_eq_self, smul_eq_zero, or_iff_left hcv, mul_eq_zero, or_iff_right two_ne_zero]
    rw [h2, mir_wL, rho_simple, rho_simple, sub_eq_self, sub_eq_self, smul_eq_zero, smul_eq_zero, or_iff_left hsr, or_iff_left hsr]
  have h3 : pr M (ρ cs u (simpleRoot i)) (uM Φ' z) = pr M (simpleRoot i) (uM Φ' (FUSSRAY.wL cs u⁻¹ z)) := by
    rw [uM_W χ hH, gC_wC, CLHREAL.pr_wC, inv_inv]
  rw [h3, key]
  have h4 : ∀ v, ip M (simpleRoot i) (ρ cs u⁻¹ v) = ip M (ρ cs u (simpleRoot i)) v := fun v => by rw [← ip_rho (cs := cs) u, rho_inv']
  show ip M (simpleRoot i) (ρ cs u⁻¹ z.1) = 0 ∧ ip M (simpleRoot i) (ρ cs u⁻¹ z.2) = 0 ↔ _
  rw [h4, h4]

theorem isRoot_of {b : V} (hb : b ∈ roots cs) : IsRoot cs b := by
  obtain ⟨w, k, hk⟩ := hb
  first | exact ⟨w, k, hk⟩ | exact ⟨w, k, hk.symm⟩

include hM χ in
theorem pC_ip (b : V) (x θ : B → ℝ) : ip M b (pC M x θ).1 = ∑ l, x l * Real.cos (θ l) * b l ∧ ip M b (pC M x θ).2 = ∑ l, x l * Real.sin (θ l) * b l := by
  have hc : ∀ l, ip M b (TWM.fundW M l) = b l := fun l => by
    conv_lhs => rw [show b = ∑ j, b j • simpleRoot j from by ext i; simp [Finsupp.finsetSum_apply, simpleRoot, Finsupp.single_apply]]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single l (fun k _ hk => by rw [map_smul, LinearMap.smul_apply, LINKM.ip_om hM χ l k, ite_eq_right hk, smul_zero]) fun h => absurd (Finset.mem_univ l) h, map_smul, LinearMap.smul_apply, LINKM.ip_om hM χ l l, ite_eq_left rfl]; simp
  constructor
  · unfold pC; rw [Prod.fst_sum, map_sum]; exact Finset.sum_congr rfl fun l _ => by
      show ip M b (x l • Real.cos (θ l) • TWM.fundW M l) = _
      rw [map_smul, map_smul, hc]; simp only [smul_eq_mul]; ring
  · unfold pC; rw [Prod.snd_sum, map_sum]; exact Finset.sum_congr rfl fun l _ => by
      show ip M b (x l • Real.sin (θ l) • TWM.fundW M l) = _
      rw [map_smul, map_smul, hc]; simp only [smul_eq_mul]; ring

include hM hm2 hH in
/-- **the path `κ_0` in `H_j` meets no other mirror**, on the side of `V_ℂ` -/
theorem kap_mir (σ : Bool) {j : B} {x : B → ℝ} (hx : ∀ l, l ≠ j → 0 < x l) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) m) {b : V} (hb : b ∈ RR cs) :
    pr M b (uM Φ' (ZQ χ m σ (Function.update x j 0) s)) = 0 ↔ ∀ i ∈ Finset.univ.erase j, b i = 0 := by
  have hbr := (mem_RR cs).1 hb
  have hbR : IsRoot cs b := isRoot_of hbr
  rw [mir_uM χ hH hbR]
  set x0 := Function.update x j 0 with hx0
  have x0j : x0 j = 0 := by rw [hx0]; simp
  have x0l : ∀ l, l ≠ j → 0 < x0 l := fun l hl => by rw [hx0, Function.update_of_ne hl]; exact hx l hl
  have x0n : ∀ l, 0 ≤ x0 l := fun l => by by_cases h : l = j; · rw [h, x0j]
                                          · exact (x0l l h).le
  have hal := al_pos χ m
  let θ : B → ℝ := fun l => al χ m * aQ χ m σ s l
  have hθ : ∀ l, -(Real.pi * m / ((m : ℝ) * χ.order + 2)) ≤ θ l ∧ θ l ≤ 0 := fun l => by
    have h1 : -m ≤ aQ χ m σ s l ∧ aQ χ m σ s l ≤ 0 := by unfold aQ; split_ifs <;> constructor <;> linarith [hs.1, hs.2, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h2 : -(Real.pi * m / ((m : ℝ) * χ.order + 2)) = al χ m * (-m) := by unfold al; ring
    rw [h2]
    exact ⟨mul_le_mul_of_nonneg_left h1.1 hal.le, mul_nonpos_of_nonneg_of_nonpos hal.le h1.2⟩
  show ip M b (pC M x0 θ).1 = 0 ∧ ip M b (pC M x0 θ).2 = 0 ↔ _
  constructor
  · intro h i hi
    have hp := CLHREAL.pb_mem cs hbr
    set b' := CLHREAL.pb b with hb'
    have h6 : ip M b' (pC M x0 θ).1 = 0 ∧ ip M b' (pC M x0 θ).2 = 0 := by
      rcases CLHREAL.pb_or b with h' | h' <;> rw [hb', h']
      · exact h
      · rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, h.1, h.2, neg_zero]; exact ⟨rfl, rfl⟩
    have hbn := ((CLHREAL.mem_PR cs).1 hp).2
    obtain ⟨e1, e2⟩ := pC_ip hM χ b' x0 θ
    set μ : ℝ := Real.pi * m / ((m : ℝ) * χ.order + 2) with hμ
    have hh : (2 : ℝ) ≤ χ.order := by exact_mod_cast PERC.two_h hM χ
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hμ1 : μ < Real.pi := by
      rw [hμ, div_lt_iff₀ (by positivity)]
      have : (m : ℝ) < (m : ℝ) * χ.order + 2 := by nlinarith
      exact mul_lt_mul_of_pos_left this Real.pi_pos
    have h7 : ∑ l, x0 l * b' l * Real.cos (θ l + μ / 2) = 0 := by
      have : ∑ l, x0 l * b' l * Real.cos (θ l + μ / 2) = Real.cos (μ / 2) * ip M b' (pC M x0 θ).1 - Real.sin (μ / 2) * ip M b' (pC M x0 θ).2 := by
        rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by rw [Real.cos_add]; ring
      rw [this, h6.1, h6.2, mul_zero, mul_zero, sub_zero]
    have h8 : ∀ l, 0 < Real.cos (θ l + μ / 2) := fun l => Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ l).1], by linarith [(hθ l).2]⟩
    have h9 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (mul_nonneg (x0n l) (hbn l)) (h8 l).le).1 h7 i (Finset.mem_univ i)
    have hij := (Finset.mem_erase.1 hi).1
    have h10 : b' i = 0 := by
      rcases mul_eq_zero.1 h9 with h | h
      · exact (mul_eq_zero.1 h).resolve_left (x0l i hij).ne'
      · exact absurd h (h8 i).ne'
    rcases CLHREAL.pb_or b with h' | h'
    · rw [hb', h'] at h10; exact h10
    · rw [hb', h'] at h10; simpa using h10
  · intro h
    obtain ⟨e1, e2⟩ := pC_ip hM χ b x0 θ
    have h0 : ∀ l, x0 l * b l = 0 := fun l => by
      by_cases hl : l = j
      · rw [hl, x0j, zero_mul]
      · rw [h l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩), mul_zero]
    rw [e1, e2]
    exact ⟨Finset.sum_eq_zero fun l _ => by linear_combination Real.cos (θ l) * h0 l, Finset.sum_eq_zero fun l _ => by linear_combination Real.sin (θ l) * h0 l⟩

include hM hst hm2 in
theorem QU_cont' (k1 : ∀ i, Continuous fun z => psiV χ st m z i) (k2 : ∀ i, Continuous fun z => phiV χ st m z i) (A : Finset Cl) (a : Cl) : Continuous fun z => QU χ st m A z a := by
  have : (fun z => QU χ st m A z a) = fun z => (psiV χ st m z a : ℂ) + Complex.I * ((PP).im A z a : ℝ) := funext fun z => by rw [QU_eq hM χ hm2 hst]; rfl
  rw [this]
  refine (Complex.continuous_ofReal.comp (k1 a)).add (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
  unfold PM.im
  exact continuous_finsetSum _ fun b _ => continuous_const.mul (k2 b)

set_option maxHeartbeats 1000000 in
include hM hst hm2 hH in
theorem loc_O {j : B} {z0 : V × V} (h1 : ∀ l, l ≠ j → 0 < psiV χ st m z0 (vO cs χ st m l)) (hz : ∀ b ∈ RR cs, pr M b (uM Φ' z0) = 0 ↔ ∀ i ∈ Finset.univ.erase j, b i = 0) :
    ∃ (u : (B → ℂ) → ℂ) (R : ℝ), 0 < R ∧ AnalyticAt ℂ u (uM Φ' z0) ∧ u (uM Φ' z0) = 1 ∧ ∀ z1, Inn χ st m (OF cs χ st m) z1 → uM Φ' z1 ∈ Metric.ball (uM Φ' z0) R →
      ∃ a : ℂ, ∀ᶠ z in 𝓝 z1, QU χ st m (OF cs χ st m) z (vO cs χ st m j) = a * (pr M (simpleRoot j) (uM Φ' z) * u (uM Φ' z)) ^ (m + 1) := by
  classical
  obtain ⟨k1, k2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨u, R, hR, u1, u2, hu⟩ := norm_one hM χ (by omega : 1 ≤ m) hz
  obtain ⟨r0, hr0, hsm⟩ := small_ex cs (uM Φ' z0)
  set D := Dj' cs χ st m j with hD
  have eO : OF cs χ st m = insert (vO cs χ st m j) D := (Finset.insert_erase (mem_OF χ j)).symm
  have hjD : vO cs χ st m j ∉ D := Finset.notMem_erase _ _
  let U : Set (V × V) := {z | ∀ l, l ≠ j → 0 < psiV χ st m z (vO cs χ st m l)}
  have hU : IsOpen U := by
    have : U = ⋂ l, {z | l ≠ j → 0 < psiV χ st m z (vO cs χ st m l)} := by ext z; simp [U]
    rw [this]; refine isOpen_iInter_of_finite fun l => ?_
    by_cases hl : l = j
    · simp [hl]
    · simpa [hl] using isOpen_lt continuous_const (k1 _)
  obtain ⟨r1, hr1, hb1⟩ := Metric.isOpen_iff.1 (hU.preimage (uM Φ').symm.continuous) (uM Φ' z0) (by show (uM Φ').symm (uM Φ' z0) ∈ U; rw [Homeomorph.symm_apply_apply]; exact h1)
  refine ⟨u, min R (min r0 r1), lt_min hR (lt_min hr0 hr1), u1, u2, fun z1 hI hzb => ?_⟩
  set Y0 := uM Φ' z0 with hY0
  have b0 := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hzb
  have hzr := inn_off hM χ hm2 hst hI
  have hreg : ∀ b ∈ roots cs, pr M b (uM Φ' z1) ≠ 0 := fun b hb => by
    have := (off_reg hM χ hm2 hst hH (uM Φ' z1)).1 (by rw [Homeomorph.symm_apply_apply]; exact hzr); exact this ⟨b, (mem_RR cs).2 hb⟩
  obtain ⟨S, hS, hxS⟩ := Z3Sec.sec_at hr0 hsm b0 hreg
  have hN := Z3Sec.Nr.of_sector hS
  have hfl := inn_fl hM χ hm2 hst hI (mem_OF χ j)
  have hgs := fl_sol hM χ hm2 hst hH hzr hfl
  obtain ⟨F, hF, hFe⟩ := (SOLM.germ_ex cs χ m hM hN.nice.1 hN.nice.2.1 hN.nice.2.2 hxS hgs).exists
  let E : V × V → ℂ := fun z => if h : ∃ a, a ∉ D ∧ z ∈ Stc χ st m (insert a D) then QU χ st m (insert h.choose D) z h.choose ^ 2 else 0
  have hE : ∀ z ∈ U, ∀ a, a ∉ D → z ∈ Stc χ st m (insert a D) → E z = QU χ st m (insert a D) z a ^ 2 := fun z hzU a ha haz => by
    have h : ∃ a, a ∉ D ∧ z ∈ Stc χ st m (insert a D) := ⟨a, ha, haz⟩
    show (if h : ∃ a, a ∉ D ∧ z ∈ Stc χ st m (insert a D) then _ else _) = _
    rw [dif_pos h]; exact sq_eq hM χ hm2 hst hzU ha h.choose_spec.1 haz h.choose_spec.2
  have hst' : ∀ z ∈ U, ∃ a, a ∉ D ∧ z ∈ Stc χ st m (insert a D) := fun z hzU => by
    obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z
    obtain ⟨a, ha, rfl⟩ := ins hM χ hm2 hst hzU hA; exact ⟨a, ha, hA⟩
  have hEa : ∀ z ∈ U, ¬ OnMir cs z → AnalyticAt ℂ (fun w => E ((uM Φ').symm w)) (uM Φ' z) := fun z hzU hzr => by
    obtain ⟨a, ha, haz⟩ := hst' z hzU
    obtain ⟨g, g1, g2⟩ := sq_germ hM χ hm2 hst hzr hzU ha haz
    have g3 := ((fl_sol hM χ hm2 hst hH hzr g1).1.pow 2)
    refine g3.congr ?_
    have : ∀ᶠ z' in 𝓝 z, g z' ^ 2 = E z' := by
      filter_upwards [g2, hU.mem_nhds hzU] with z' b1 b2
      obtain ⟨b, hb, hbz⟩ := hst' z' b2
      rw [hE z' b2 b hb hbz]; exact b1 b hb hbz
    exact (uM Φ').symm.continuous.continuousAt.eventually (by rw [Homeomorph.symm_apply_apply]; exact this)
  have hE0 : ∀ z ∈ U, OnMir cs z → Tendsto E (𝓝 z) (𝓝 0) := fun z hzU hzm => by
    have hq0 : ∀ a, a ∉ D → z ∈ Stc χ st m (insert a D) → QU χ st m (insert a D) z a = 0 := fun a ha haz => by
      obtain ⟨A', hA', a', ha', e1, e2⟩ := ((flat3 hM χ hm2 hst).2.2.2.2.1 z).1 hzm
      obtain ⟨b, hb, rfl⟩ := ins hM χ hm2 hst hzU hA'
      have : a' = b := (Finset.mem_insert.1 ha').resolve_right fun h => by
        obtain ⟨l, hl, rfl⟩ := (mem_Dj hM χ hm2 hst).1 h; exact (hzU l hl).ne' e1
      subst this
      have h0 : QU χ st m (insert a' D) z a' = 0 := Complex.ext (by rw [QU_re', e1]; rfl) (by rw [e2]; rfl)
      have := sq_eq hM χ hm2 hst hzU ha hb haz hA'
      rw [h0] at this; exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [← this]; ring)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hfin : ∀ᶠ z' in 𝓝 z, ∀ A ∈ (PP).F, ∀ a ∈ A, a ∉ D → A = insert a D → z' ∈ Stc χ st m A → dist (QU χ st m A z' a ^ 2) 0 < ε := by
      refine (Finset.eventually_all _).2 fun A _ => (Finset.eventually_all _).2 fun a _ => ?_
      by_cases ha : a ∈ D
      · exact Eventually.of_forall fun _ h => absurd ha h
      by_cases hA : A = insert a D
      · subst hA
        by_cases haz : z ∈ Stc χ st m (insert a D)
        · have hc := ((QU_cont' hM χ hm2 hst k1 k2 (insert a D) a).pow 2).continuousAt (x := z)
          have := (Metric.tendsto_nhds.1 hc.tendsto) ε hε
          filter_upwards [this] with z' h' _ _ _
          have h' : dist (QU χ st m (insert a D) z' a ^ 2) (QU χ st m (insert a D) z a ^ 2) < ε := h'
          rwa [hq0 a ha haz, zero_pow two_ne_zero] at h'
        · have hcl : IsClosed (Stc χ st m (insert a D)) := by rw [Stc_eq hM χ hm2 hst]; exact FANVM.st_closed (P := PP) k1 k2 _
          filter_upwards [hcl.isOpen_compl.mem_nhds haz] with z' h' _ _ h''; exact absurd h'' h'
      · exact Eventually.of_forall fun _ _ h => absurd h hA
    filter_upwards [hfin, hU.mem_nhds hzU] with z' h1 h2
    obtain ⟨b, hb, hbz⟩ := hst' z' h2
    rw [hE z' h2 b hb hbz]
    exact h1 _ ((mem_Fs hM χ (by omega) hst).2 (stc_fac hM χ hm2 hst hbz)) b (Finset.mem_insert_self _ _) hb rfl hbz
  have b1 := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hzb
  have hsq : Set.EqOn (fun w => F w ^ 2) (fun w => E ((uM Φ').symm w)) (S ∩ Metric.ball Y0 r1) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := uM Φ' z1) (fun w hw => (hF.1 w hw.1).1.pow 2) (fun w hw => ?_) (hN.nice.2.1.inter (convex_ball _ _)).isPreconnected ⟨hxS, b1⟩ ?_
    · have := hEa ((uM Φ').symm w) (hb1 hw.2) ((off_reg hM χ hm2 hst hH w).2 fun b => nm_iff.1 hN.nice.2.2 w hw.1 b.1 ((mem_RR cs).1 b.2))
      rwa [Homeomorph.apply_symm_apply] at this
    · have h2 : ∀ᶠ z in 𝓝 z1, QU χ st m (OF cs χ st m) z (vO cs χ st m j) ^ 2 = E z := by
        have h5 : ∀ᶠ z in 𝓝 z1, ∀ l, 0 < psiV χ st m z (vO cs χ st m l) := Filter.eventually_all.2 fun l => (k1 _).continuousAt.eventually (lt_mem_nhds (hI.2 _ (mem_OF χ l)))
        filter_upwards [h5] with z hz
        have := (inn_of hM χ hm2 hst hz).1
        rw [eO] at this
        rw [hE z (fun l _ => hz l) _ hjD this, eO]
      have h3 := ((uM Φ').symm.continuous.continuousAt (x := uM Φ' z1)).eventually (by rw [Homeomorph.symm_apply_apply]; exact h2)
      filter_upwards [hFe, h3] with w c1 c2
      show F w ^ 2 = _
      rw [c1]; exact c2
  have hZr : Zr cs Y0 S F := by
    unfold Zr
    filter_upwards [Metric.ball_mem_nhds Y0 hr1] with y hy hyY
    have hyU : (uM Φ').symm y ∈ U := hb1 hy
    have hym : OnMir cs ((uM Φ').symm y) := by
      by_contra h
      have h2 := (off_reg hM χ hm2 hst hH y).1 h ⟨simpleRoot j, (mem_RR cs).2 (F16.Glue.simpleRoot_mem_roots cs j)⟩
      refine h2 (hyY _ (F16.Glue.simpleRoot_mem_roots cs j) ((hz _ ((mem_RR cs).2 (F16.Glue.simpleRoot_mem_roots cs j))).2 fun i hi => ?_))
      simp [simpleRoot, Finsupp.single_apply, (Finset.mem_erase.1 hi).1.symm]
    have t1 : Tendsto (fun w => E ((uM Φ').symm w)) (𝓝[S] y) (𝓝 0) := ((hE0 _ hyU hym).comp (uM Φ').symm.continuous.continuousAt).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun w => F w ^ 2) (𝓝[S] y) (𝓝 0) := t1.congr' (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hy)] with w c1 c2
      exact (hsq ⟨c1, c2⟩).symm)
    have t3 := (Real.continuous_sqrt.tendsto _).comp t2.norm
    rw [norm_zero, Real.sqrt_zero] at t3
    refine tendsto_zero_iff_norm_tendsto_zero.2 (t3.congr fun w => ?_)
    show Real.sqrt ‖F w ^ 2‖ = _
    rw [norm_pow, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨a, ha⟩ := hu S hS _ hxS (Metric.ball_subset_ball (min_le_left _ _) hzb) hreg F hF.1 hZr
  refine ⟨a, ?_⟩
  filter_upwards [(uM Φ').continuous.continuousAt.eventually ha, (uM Φ').continuous.continuousAt.eventually hFe] with z c1 c2
  have : F (uM Φ' z) = QU χ st m (OF cs χ st m) ((uM Φ').symm (uM Φ' z)) (vO cs χ st m j) := c2
  rw [Homeomorph.symm_apply_apply] at this
  rw [← this]; exact c1

end A

end PLZ5
