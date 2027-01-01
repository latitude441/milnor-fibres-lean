/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.FullSt
public import Library.MilnorSteps.LoopsExist
public import Library.MilnorSteps.DimTwo
public import Library.MilnorTools.BasisOfTri
public import Library.MilnorSteps.TurnCongr
public import Library.MilnorSteps.FlatYUniq

@[expose] public section

/-!
# The coordinate of the fan at a wall, and the full period map up to positive factors

HAND PROOF. Let `Ψ` be the period map of the fan. (1) `fl_sol`: a real flat function of the fan, written in the coordinates of `Ψ`, is a solution of the flat system: the flat charts of the fan are linear combinations of the developing map of `Ψ`. (2) `real_id`: two solutions that agree at the real points near a real regular point agree: all partial
derivatives of the difference are `0` there, and a solution is fixed by its value and its gradient. (3) `cham_st`: the points of `C` are in one star, with the coordinates `x_l` or `i x_l`. (4) `coord_wall`: by (1) and (3) the function `x_l ∘ Ψ^(-1)` on the real chamber is, up to the unit factor, locally the
restriction of a solution. The tube over the chamber is convex and has no mirror point, so one solution `F` on the tube gives it everywhere, by (2). `F` has a limit at each point of the closed chamber. On the wall `l` the limit is `0`, because `Ψ` keeps the mirrors. The function `p_l` is, up to a factor, the only solution with this property.
So `x_l = a_l p_l(Ψ(z))` on `C`, and `a_l > 0` because both sides are positive. (5) `full_b`: put (4) for all `l` together with the symmetries of `Ψ` (`fullW`).

FIDELITY. This is a support file. `full_b` is a first part of the proposition on the full period map in the appendix of the paper on parking complexes and Milnor fibres (label prop:full): the homeomorphism with all its symmetries, and `Q_l = a_l q_l ∘ Ψ` on `C` with positive factors `a_l`. It differs from the printed
statement in two points: the factors `a_l` can depend on `l` here, and the clauses on the loops are absent. The whole proposition is in the folder `MilnorFibres/` (`full_period_map`).
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open SOLM (IsSolm)

open BOUNDM (BVm)

open HREALM (IsTurnm)

open OBEDGE (tube re2c cCh oCh prR pr_re2c)

open ODDPLAN (uS)

open Z3Wall (Tq)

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

include hM hst hm2 hH in
/-- a real flat function of the fan is a flat function of the system in the coordinates of the period map -/
theorem fl_sol {z : V × V} (hz : ¬ OnMir cs z) {g : V × V → ℂ} (h : Fl χ st m z g) : IsSolm cs χ m (fun x => g ((uM Φ').symm x)) (uM Φ' z) := by
  obtain ⟨Φ, hΦ, hP, -, -⟩ := restr hH
  obtain ⟨e, he⟩ := TT_surj (Φ := Φ) hz
  have hT : ∀ e, uM Φ' (TT Φ 1 e) = vc cs e.1 := fun e => by
    have h1 : TT Φ 1 e = (tv cs).symm (Φ' e.1) := by unfold ENDN.TT; rw [one_smul, rm_val, ← hΦ]; rfl
    rw [h1]
    show vcH cs (Φ'.symm (tv cs ((tv cs).symm (Φ' e.1)))) = _
    rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]; rfl
  have hT' : ∀ e, TT Φ 1 e = (uM Φ').symm (vc cs e.1) := fun e => by rw [← hT, Homeomorph.symm_apply_apply]
  have tr : ∀ {P : (B → ℂ) → Prop}, (∀ᶠ e' in 𝓝 e, P (vc cs e'.1)) → ∀ᶠ x in 𝓝 (vc cs e.1), P x := fun {P} h => by
    obtain ⟨r, hr, h1⟩ := ball_of h
    exact Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun x hx => by obtain ⟨e', h2, h3⟩ := h1 x hx; rw [← h2]; exact h3⟩
  obtain ⟨c, hc, h2⟩ := ch_ex hM χ hm2 hst hz
  obtain ⟨G, g1, g2⟩ := h2 Φ hP e he
  obtain ⟨L, hL⟩ := fl_lin hM χ hm2 hst hz hc h
  have hz' : uM Φ' z = vc cs e.1 := by rw [← he, hT]
  have h3 : ∀ᶠ x in 𝓝 (vc cs e.1), c ((uM Φ').symm x) = G x := tr (by filter_upwards [g2] with e' k; rw [← hT', k])
  have h4 : Tendsto (uM Φ').symm (𝓝 (vc cs e.1)) (𝓝 z) := by
    have := (uM Φ').symm.continuous.tendsto (vc cs e.1); rwa [← hz', Homeomorph.symm_apply_apply, hz'] at this
  rw [hz']
  refine SOLM.isSol_congr cs χ m (f := fun x => ∑ i, (L i : ℂ) * G x i) ?_ ?_
  · filter_upwards [h3, h4.eventually hL] with x a b; rw [b, a]
  · have := Z3Sec.flat_sum (cs := cs) (χ := χ) (m := m) (S := {vc cs e.1}) (f := fun i x => G x i) (fun i y hy => by rw [Set.mem_singleton_iff.1 hy]; exact g1.1 i) (fun i => (L i : ℂ)) (vc cs e.1) rfl
    exact this

/-- two flat functions that are equal at the real points near a real point are equal -/
theorem real_id {f g : (B → ℂ) → ℂ} {y : B → ℝ} (hf : IsSolm cs χ m f (re2c y)) (hg : IsSolm cs χ m g (re2c y)) (hr : ∀ b ∈ roots cs, pr M b (re2c y) ≠ 0) (h : ∀ᶠ y' in 𝓝 y, f (re2c y') = g (re2c y')) : f =ᶠ[𝓝 (re2c y)] g := by
  obtain ⟨h1, h2⟩ := SOLM.isSol_lin cs χ m hf hg 1 (-1)
  have h3 : fderiv ℂ (fun z => 1 * f z + -1 * g z) (re2c y) = 0 := by
    refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    show fderiv ℂ (fun z => 1 * f z + -1 * g z) (re2c y) (Pi.single i 1) = 0
    have k1 : HasDerivAt (fun t : ℝ => re2c y + (t : ℂ) • (Pi.single i 1 : B → ℂ)) (Pi.single i 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp.smul_const (Pi.single i 1 : B → ℂ)).const_add (re2c y)).congr_deriv (by simp)
    have k2 : HasFDerivAt (fun z => 1 * f z + -1 * g z) (fderiv ℂ (fun z => 1 * f z + -1 * g z) (re2c y)) (re2c y + ((0 : ℝ) : ℂ) • (Pi.single i 1 : B → ℂ)) := by
      rw [Complex.ofReal_zero, zero_smul, add_zero]; exact h1.1.differentiableAt.hasFDerivAt
    have k3 := (k2.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) k1
    have k4 : ∀ᶠ t : ℝ in 𝓝 0, (1 * f (re2c y + (t : ℂ) • (Pi.single i 1 : B → ℂ)) + -1 * g (re2c y + (t : ℂ) • (Pi.single i 1 : B → ℂ))) = 0 := by
      have c1 : Tendsto (fun t : ℝ => y + t • (Pi.single i 1 : B → ℝ)) (𝓝 0) (𝓝 y) := by
        have : Continuous fun t : ℝ => y + t • (Pi.single i 1 : B → ℝ) := by fun_prop
        have := this.tendsto 0; simpa using this
      filter_upwards [c1.eventually h] with t ht
      have e : re2c y + (t : ℂ) • (Pi.single i 1 : B → ℂ) = re2c (y + t • (Pi.single i 1 : B → ℝ)) := by
        funext j; unfold re2c
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      rw [e, ht]; ring
    exact k3.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq k4)
  have h4 := SOLM.sol_zero cs χ m h1 (Z3Flat.nm_iff.2 (fun x hx b hb => by rw [Set.mem_singleton_iff.1 hx]; exact hr b hb) (re2c y) (Set.mem_singleton _)) h3
  exact h4.mono fun z hz => by linear_combination hz

/-- the factor of the coordinate: `i` if the chamber is on the second copy at `v_l` -/
noncomputable def ep (χ : Bicolouring cs) (m : ℕ) (l : B) : ℂ := if χ.colour l ≠ false ∧ m % 2 = 1 then Complex.I else 1

theorem ep_ne (l : B) : ep χ m l ≠ 0 := by unfold ep; split_ifs <;> simp

include hM hst hm2 in
/-- the points of `C` are in one star, with the coordinates `x_l` or `i x_l` -/
theorem cham_st : ∃ (D : B → Cl), Function.Injective D ∧ ∀ x : B → ℝ, (∀ l, 0 ≤ x l) → chP M x ∈ Stc χ st m (vs D) ∧ ∀ l, QU χ st m (vs D) (chP M x) (D l) = ep χ m l * x l := by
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
  refine ⟨_, hi, fun x hx => ?_⟩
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
  unfold cA cB ep
  split_ifs <;> simp

/-- the coordinate `x_l = ⟨α_l, ·⟩` of the first part of a point of the fan -/
noncomputable def Xc (M : CoxeterMatrix B) (l : B) (z : V × V) : ℝ := ip M (simpleRoot l) z.1

theorem Xc_cont (l : B) : Continuous (Xc M l) := by
  have h1 : Continuous fun v : V => ip M (simpleRoot l) v := LinearMap.continuous_of_finiteDimensional (ip M (simpleRoot l))
  exact h1.comp continuous_fst

include hM χ in
theorem cham_chP {z : V × V} (h : Cham M z) : z = chP M fun l => Xc M l z := by
  refine Prod.ext ?_ h.1
  show z.1 = ∑ l, ip M (simpleRoot l) z.1 • TWM.fundW M l
  exact FUSSORBAux.expand cs z.1

include hM hst hm2 hH in
theorem cham_re (z : V × V) : Cham M z ↔ ∃ y ∈ oCh M, uM Φ' z = re2c y := by
  have ch : ∀ e : VC cs, (e.2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs e)).re) ↔ Cham M ((tv cs).symm e) := fun e => by
    obtain ⟨z, rfl⟩ := (tv cs).surjective e
    rw [Homeomorph.symm_apply_apply]
    refine and_congr ?_ (forall_congr' fun j => ?_)
    · constructor
      · intro h; exact Finsupp.ext fun i => congrFun h i
      · intro h; exact funext fun i => DFunLike.congr_fun h i
    · rw [show (tv cs) z = toVC cs z from rfl, pr_vc]
      have k : ip M (simpleRoot j) z.1 = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) z.1 := rfl
      rw [k]; simp
  have h := hH.2.2.2.2.1 (Φ'.symm (tv cs z))
  rw [Homeomorph.apply_symm_apply, ch (tv cs z), Homeomorph.symm_apply_apply] at h
  rw [← h]
  constructor
  · rintro ⟨h1, h2⟩
    have e : uM Φ' z = re2c (Φ'.symm (tv cs z)).1 := by
      show vc cs (Φ'.symm (tv cs z)) = _
      obtain ⟨v, hv⟩ := (toVC cs).surjective (Φ'.symm (tv cs z))
      rw [← hv] at h1 ⊢
      funext i
      have h3 : (v.2 i : ℝ) = 0 := congrFun h1 i
      show (v.1 i : ℂ) + (v.2 i : ℂ) * Complex.I = (v.1 i : ℂ)
      rw [h3]; simp
    refine ⟨_, fun j => ?_, e⟩
    have := h2 j
    rwa [show vc cs (Φ'.symm (tv cs z)) = _ from e, pr_re2c, Complex.ofReal_re] at this
  · rintro ⟨y, hy, e⟩
    have e' : vc cs (Φ'.symm (tv cs z)) = re2c y := e
    refine ⟨?_, fun j => by rw [e', pr_re2c, Complex.ofReal_re]; exact hy j⟩
    obtain ⟨v, hv⟩ := (toVC cs).surjective (Φ'.symm (tv cs z))
    rw [← hv] at e' ⊢
    have : v.2 = 0 := Finsupp.ext fun i => by
      have := congrArg Complex.im (congrFun e' i)
      have k : ((v.1 i : ℂ) + (v.2 i : ℂ) * Complex.I).im = ((y i : ℝ) : ℂ).im := this
      simpa using k
    exact funext fun i => DFunLike.congr_fun this i

include hM hst hm2 hH in
/-- **the coordinate `x_l` on `C` is a positive multiple of the function `p_l` of lem:wall at `Ψ(x)`** -/
theorem coord_wall (l : B) {p : (B → ℂ) → ℂ}
    (hpos : ∀ y ∈ oCh M, (p (re2c y)).im = 0 ∧ 0 < (p (re2c y)).re)
    (hline : ∀ f, (∀ z ∈ tube M, IsSolm cs χ m f z) → (∀ x ∈ cCh M, prR M (simpleRoot l) x = 0 → Tendsto f (𝓝[tube M] re2c x) (𝓝 0)) → ∃ a : ℂ, ∀ z ∈ tube M, f z = a * p z) :
    ∃ a : ℝ, 0 < a ∧ ∀ z, Cham M z → (Xc M l z : ℂ) = a * p (uM Φ' z) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨D, hD, hst1⟩ := cham_st hM χ hm2 hst
  have gt := BOUNDM.good_tube cs χ m hM
  have hreg : ∀ x ∈ tube M, ∀ b ∈ roots cs, pr M b x ≠ 0 := fun x hx b hb => Z3Flat.nm_iff.1 gt.2.2.1 x hx b hb
  have htc : Convex ℝ (tube M) := gt.2.1
  have hto : IsOpen (tube M) := gt.1
  have hr2 : Continuous (re2c : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hoo : IsOpen (oCh M) := by
    have : oCh M = re2c ⁻¹' tube M := by ext y; exact OBEDGE.re2c_tube.symm
    rw [this]; exact hto.preimage hr2
  have hoc : Convex ℝ (oCh M) := by
    have : oCh M = ⋂ j, {x | 0 < prR M (simpleRoot j) x} := by ext x; simp [oCh]
    rw [this]; exact convex_iInter fun j => convex_halfSpace_gt (prR M (simpleRoot j)).toLinearMap.isLinear 0
  let h : (B → ℝ) → V × V := fun y => (uM Φ').symm (re2c y)
  have hh : Continuous h := (uM Φ').symm.continuous.comp hr2
  have hC : ∀ y ∈ oCh M, Cham M (h y) := fun y hy => (cham_re hM χ hm2 hst hH _).2 ⟨y, hy, Homeomorph.apply_symm_apply _ _⟩
  have loc : ∀ y ∈ oCh M, ∃ f, IsSolm cs χ m f (re2c y) ∧ ∀ᶠ y' in 𝓝 y, f (re2c y') = ep χ m l * Xc M l (h y') := fun y hy => by
    have hz : ¬ OnMir cs (h y) := (off_reg hM χ hm2 hst hH _).2 fun b => hreg _ (OBEDGE.re2c_tube.2 hy) b.1 ((CLSOL.mem_RR cs).1 b.2)
    have a1 : ∀ y' ∈ oCh M, h y' ∈ Stc χ st m (vs D) ∧ QU χ st m (vs D) (h y') (D l) = ep χ m l * Xc M l (h y') := fun y' hy' => by
      have a := hst1 (fun l => Xc M l (h y')) fun l => ((hC y' hy').2 l).le
      rw [← cham_chP hM χ (hC y' hy')] at a
      exact ⟨a.1, a.2 l⟩
    obtain ⟨c, c1, c2, -⟩ := ch_exD hM χ hm2 hst hz hD (a1 y hy).1
    have a2 := fl_sol hM χ hm2 hst hH hz (ch_fl c1 c1.src fun j => if j = l then 1 else 0)
    rw [show uM Φ' (h y) = re2c y from Homeomorph.apply_symm_apply _ _] at a2
    refine ⟨_, a2, ?_⟩
    filter_upwards [hoo.mem_nhds hy, hh.continuousAt.eventually (c.open_source.mem_nhds c1.src)] with y' b1 b2
    show ∑ j, ((if j = l then (1 : ℝ) else 0 : ℝ) : ℂ) * c (h y') j = _
    rw [Finset.sum_eq_single l (fun j _ hj => by rw [ite_eq_right hj]; simp) fun h => absurd (Finset.mem_univ l) h, ite_eq_left rfl, c2 _ b2 (a1 y' b1).1 l, (a1 y' b1).2]; simp
  obtain ⟨y0, hy0⟩ : (oCh M).Nonempty := by
    obtain ⟨z, hz⟩ : ∃ z : V × V, Cham M z := by
      refine ⟨chP M fun _ => 1, rfl, fun j => ?_⟩
      show 0 < ip M (simpleRoot j) (∑ l, (1 : ℝ) • TWM.fundW M l)
      rw [map_sum, Finset.sum_eq_single j (fun k _ hk => by rw [map_smul, LINKM.ip_om hM χ k j, ite_eq_right hk.symm, smul_zero]) fun h => absurd (Finset.mem_univ j) h, map_smul, LINKM.ip_om hM χ j j, ite_eq_left rfl]; simp
    obtain ⟨y, hy, -⟩ := (cham_re hM χ hm2 hst hH z).1 hz
    exact ⟨y, hy⟩
  obtain ⟨f0, f1, f2⟩ := loc y0 hy0
  obtain ⟨F, ⟨F1, F2⟩, -⟩ := SOLM.germ_ex cs χ m hM hto htc gt.2.2.1 (OBEDGE.re2c_tube.2 hy0) f1
  have Fs : ∀ z ∈ tube M, IsSolm cs χ m F z := F1.1
  have key : ∀ y ∈ oCh M, ∀ᶠ y' in 𝓝 y, F (re2c y') = ep χ m l * Xc M l (h y') := by
    refine RAYM.const_on hoc.isPreconnected (p := fun y => ∀ᶠ y' in 𝓝 y, F (re2c y') = ep χ m l * Xc M l (h y')) (fun y hy => ?_) hy0 (by filter_upwards [f2, hr2.continuousAt.eventually F2] with y' a b; rw [b, a])
    obtain ⟨f, g1, g2⟩ := loc y hy
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hto.eventually_mem (OBEDGE.re2c_tube.2 hy)).and (g1.1.eventually_analyticAt.and g1.2.eventually_nhds))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hr2.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)), mem_nhdsWithin_of_mem_nhds g2.eventually_nhds, self_mem_nhdsWithin] with y1 a1 a2 a3
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have e1 := real_id χ (Fs _ (OBEDGE.re2c_tube.2 a3)) (hb _ a1).2 (hreg _ (OBEDGE.re2c_tube.2 a3)) (by filter_upwards [e, a2] with y' b1 b2; exact b1.trans b2.symm)
      have e2 : Set.EqOn F f (Metric.ball (re2c y) δ) := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (fun z hz => (Fs z (hb z hz).1).1) (fun z hz => (hb z hz).2.1) (convex_ball _ _).isPreconnected a1 e1
      filter_upwards [g2, hr2.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)] with y' b1 b2
      rw [e2 b2, b1]
    · have e1 := real_id χ (Fs _ (OBEDGE.re2c_tube.2 hy)) g1 (hreg _ (OBEDGE.re2c_tube.2 hy)) (by filter_upwards [e, g2] with y' b1 b2; exact b1.trans b2.symm)
      have e2 : Set.EqOn F f (Metric.ball (re2c y) δ) := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (fun z hz => (Fs z (hb z hz).1).1) (fun z hz => (hb z hz).2.1) (convex_ball _ _).isPreconnected (Metric.mem_ball_self hδ) e1
      filter_upwards [a2, hr2.continuousAt.eventually (Metric.isOpen_ball.mem_nhds a1)] with y' b1 b2
      rw [e2 b2, b1]
  have kv : ∀ y ∈ oCh M, F (re2c y) = ep χ m l * Xc M l (h y) := fun y hy => (key y hy).self_of_nhds
  obtain ⟨a, ha⟩ := hline F Fs fun x hx hx0 => by
    obtain ⟨F', G1, G2⟩ := BOUNDM.BVm.ex cs χ m gt Fs
    have c0 := CLBOUND.re2c_cl cs χ hM hx
    have lim1 : Tendsto F (𝓝[tube M] re2c x) (𝓝 (F' (re2c x))) := (((G1.2 _ c0).mono subset_closure).tendsto).congr' (by filter_upwards [self_mem_nhdsWithin] with y hy using G2 hy)
    have c1 : Tendsto (fun s : ℝ => x + s • y0) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun s : ℝ => x + s • y0 := by fun_prop
      have := this.tendsto 0; rw [zero_smul, add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have c2 : ∀ᶠ s : ℝ in 𝓝[>] 0, x + s • y0 ∈ oCh M := by
      filter_upwards [self_mem_nhdsWithin] with s hs j
      rw [map_add, map_smul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (hx j) (mul_pos hs (hy0 j))
    have l1 : Tendsto (fun s : ℝ => F (re2c (x + s • y0))) (𝓝[>] 0) (𝓝 (F' (re2c x))) :=
      lim1.comp (tendsto_nhdsWithin_iff.2 ⟨(hr2.tendsto x).comp c1, c2.mono fun s hs => OBEDGE.re2c_tube.2 hs⟩)
    have l2 : Tendsto (fun s : ℝ => ep χ m l * (Xc M l (h (x + s • y0)) : ℂ)) (𝓝[>] 0) (𝓝 (ep χ m l * (Xc M l (h x) : ℂ))) :=
      tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp ((((Xc_cont l).comp hh).tendsto x).comp c1))
    have l3 := tendsto_nhds_unique (l1.congr' (c2.mono fun s hs => kv _ hs)) l2
    have l4 : Xc M l (h x) = 0 := by
      have := (uM_mir χ hH (b := simpleRoot l) ⟨1, l, by rw [map_one]; rfl⟩ (h x)).2 (by
        rw [show uM Φ' (h x) = re2c x from Homeomorph.apply_symm_apply _ _, pr_re2c, hx0, Complex.ofReal_zero])
      exact this.1
    rw [l4, Complex.ofReal_zero, mul_zero] at l3
    rwa [l3] at lim1
  have hep := ep_ne (χ := χ) (m := m) l
  have r1 : ∀ y ∈ oCh M, (Xc M l (h y) : ℂ) = a / ep χ m l * p (re2c y) := fun y hy => by
    have := (kv y hy).symm.trans (ha _ (OBEDGE.re2c_tube.2 hy))
    field_simp; linear_combination this
  have q1 := hpos y0 hy0
  have q2 : p (re2c y0) = ((p (re2c y0)).re : ℂ) := Complex.ext rfl (by rw [q1.1]; simp)
  have q3 : 0 < Xc M l (h y0) := (hC y0 hy0).2 l
  have q4 : a / ep χ m l = ((Xc M l (h y0) / (p (re2c y0)).re : ℝ) : ℂ) := by
    have := r1 y0 hy0
    rw [q2] at this
    have q5 : ((p (re2c y0)).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 q1.2.ne'
    rw [Complex.ofReal_div, eq_div_iff q5]; exact this.symm
  refine ⟨_, div_pos q3 q1.2, fun z hz => ?_⟩
  obtain ⟨y, hy, e⟩ := (cham_re hM χ hm2 hst hH z).1 hz
  have e2 : z = h y := by show z = (uM Φ').symm (re2c y); rw [← e, Homeomorph.symm_apply_apply]
  rw [e, ← q4, e2]; exact r1 y hy

end A

section Final

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- **Proposition `prop:full`: (a), and (b) up to positive factors.** Hand proof and fidelity: head of the file. -/
theorem full_b {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ))) (hR : IsRot cs χ st m ro) :
    ∃ Ψ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), FullSt cs χ m st ro Ψ ∧
      ∃ (p : B → (B → ℂ) → ℂ) (a : B → ℝ), (∀ l, BVm cs χ m (tube M) (p l)) ∧ (∀ l, ∀ y ∈ oCh M, (p l (re2c y)).im = 0 ∧ 0 < (p l (re2c y)).re) ∧
        (∀ l, ∀ z ∈ closure (tube M), pr M (simpleRoot l) z = 0 → p l z = 0) ∧ (∀ j k, IsTurnm cs χ m 1 j (fun z => uS χ m k * p k z) (Tq χ m (fun k z => uS χ m k * p k z) j k)) ∧
        (∀ l, 0 < a l) ∧ ∀ z, Cham M z → ∀ l, QC χ m false z l = a l * (uS χ m l * p l (vc cs (toVC cs (Ψ z)))) := by
  obtain ⟨Φ', hH⟩ := MPO.period B W M cs hM χ m hm2 st hst
  obtain ⟨Ψ, hu, h⟩ := fullW cs hM χ m hm2 st hst ro hR hH
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨p, p1, p2, p3, -, -, -, p7, -, p9⟩ := Z3Wall.lem_wall (m := m) hM χ (by omega) hω
  choose a a1 a2 using fun l => coord_wall hM χ hm2 hst hH l (p := p l) (p2 l) fun f hf hw => (p7 l f hf).1 hw
  refine ⟨Ψ, h, p, a, p1, p2, p3, p9, a1, fun z hz l => ?_⟩
  have e : QCc χ m false l = uS χ m l := by unfold QCc uS; cases χ.colour l <;> simp
  rw [hu]
  have k := a2 l z hz
  unfold QC
  rw [e]; simp only [Bool.false_eq_true, ite_false]
  rw [show ((ip M (simpleRoot l) z.1 : ℝ) : ℂ) = a l * p l (uM Φ' z) from k]; ring

end Final

end PLZ5
