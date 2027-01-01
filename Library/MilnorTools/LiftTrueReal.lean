/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LcESBridge
public import Library.MilnorTools.PlanOddOfOne

@[expose] public section

/-!
# Flat lifts that turn the nodes of the second colour

HAND PROOF. (1) `Rtw c R` is the real form `R` divided by the number `c ≠ 0`. A flat frame times a constant is a flat frame (`frame_c`), so `Rtw c R` is a real form (`rtw_real`), and a flat tube for `R` with the coordinates multiplied by `c` is a flat tube for `Rtw c R` (`flm_tw`). With the
rotation flow `Q` this gives the rotated tube (`flm_rot`). (2) `span_tw`: for odd `m`, `i^m R` is spanned by the coordinates with the real signs `uS`; the identity `(i^m)² = -1` moves the factor from one colour to the other. (3) `lift_true`: the base lift `x` turns the
coordinates of one colour by `e^σ`. Take `x` at the parameter `(v', -i Im σ)`, where `v'` is `v` with the coordinates of colour TRUE multiplied by `e^(Re σ)`, and apply the flow for the angle `Im σ`. The flow multiplies all coordinates by `e^(i Im σ)`: this cancels the turn of the
first colour and leaves the turn `e^σ` at the nodes of colour TRUE. The composition of a lift with a continuous map of the parameters is a lift, and constant factors can be divided out (`lo_diag`). (4) `lift_true_real`: for real `σ` the flow is the identity and the
point is a real point of the chamber with the stated coordinates, by the property of the base lift at the parameter 0. (5) `ff_centre`: at the centre number `m` of the strip the real part is 0 and the imaginary part is `mπ/2`, and both sides are the base lift at the same
parameter, moved by the flow for the time `mπ/2`.

FIDELITY. A support file. It states no printed result. The base lift, the flow and the real form are hypotheses.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

open Topology Filter Set

namespace BELTM

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLHREAL (gf_act)

open OBEDGE (tube re2c oCh cCh)

open ORTHM (IsEdgeBasism)

open HREALM (EBm IsRealFormm)

open ODDREAL (cw)

open CLBASE (Po Po_open Po_convex one)

open JOINM

open ENDSM (Pm AtP TDo half_o)

open BASEM

open CLENDS (Kc mem_Kc)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys Pos Tb)

open ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

open NUMM (ep ep_sq I_pow)

open FUSSPL (IsPl Fw dv shk)

open VIII11M (SL SL_trans SL_symm IsPC IsCl)

open PERC (Joint jp jp_iff jp_snd)

open TUBE (Lab RotM)

section Tw

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {Φ : ℂ × ℂ → Reg cs → Reg cs} {X₀ : Reg cs → B → ℂ} {Q : ℝ → Orb cs → Orb cs} {c : ℂ}

/-- the real form `c⁻¹ R` -/
def Rtw (c : ℂ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (e : Reg cs) : Set ((B → ℂ) → ℂ) := {f | (fun z => c * f z) ∈ R e}

theorem frame_c (hc : c ≠ 0) {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : ORTHM.IsFramem cs χ m g e) : ORTHM.IsFramem cs χ m (fun z => c⁻¹ • g z) e := by
  have h3 := ENDSM.frame_scale (e := e) (e₁ := e) (s := 0) (by rw [Complex.exp_zero, one_smul]) h (LinearEquiv.smulOfNeZero ℂ (B → ℂ) c⁻¹ (inv_ne_zero hc))
  simp only [Complex.exp_zero, one_smul] at h3
  exact h3

theorem rtw_real (hc : c ≠ 0) (hR : IsRealFormm cs χ m R) : IsRealFormm cs χ m (Rtw c R) := by
  refine ⟨fun e => ?_, fun w e f f' hf h => hR.2 w e _ _ hf (h.mono fun e' he => congrArg (c * ·) he)⟩
  obtain ⟨q, h1, h2⟩ := hR.1 e
  refine ⟨fun z => c⁻¹ • q z, frame_c hc h1, h2.mono fun e' he f => ?_⟩
  show (fun z => c * f z) ∈ R e' ↔ _
  rw [he]
  refine exists_congr fun r => eventually_congr (Eventually.of_forall fun z => ?_)
  have e1 : ∑ i, (r i : ℂ) * (c⁻¹ • q z) i = c⁻¹ * ∑ i, (r i : ℂ) * q z i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [e1]
  constructor
  · intro h; rw [← h, inv_mul_cancel_left₀ hc]
  · intro h; show c * f z = _; rw [h, mul_inv_cancel_left₀ hc]

/-- a tube for `R`, turned by `c` in the coordinates, is a tube for `c⁻¹ R` -/
theorem flm_tw (hc : c ≠ 0) {f : (B → ℂ) → Orb cs} {w : B → ℂ} (h : Flm cs χ m R f (c • w)) : Flm cs χ m (Rtw c R) (fun v => f (c • v)) w := by
  obtain ⟨N, h1, h2, h3, h4⟩ := h
  have hk : Continuous fun v : B → ℂ => c • v := by fun_prop
  refine ⟨(fun v => c • v) ⁻¹' N, h1.preimage hk, h2, h3.comp hk.continuousOn fun v hv => hv, fun v hv e he => ?_⟩
  obtain ⟨g, ⟨a1, a2, a3⟩, a4⟩ := h4 _ hv e he
  refine ⟨fun z => c⁻¹ • g z, ⟨he, frame_c hc a2, ?_⟩, fun i => ?_⟩
  · have hk2 : Continuous fun q : (B → ℂ) × Reg cs => (c • q.1, q.2) := by fun_prop
    filter_upwards [(hk2.tendsto (v, e)).eventually a3] with q hq hq'
    show c⁻¹ • g (vc cs q.2.1) = q.1
    rw [hq hq', smul_smul, inv_mul_cancel₀ hc, one_smul]
  · show (fun z => c * (c⁻¹ • g z) i) ∈ R e
    have e1 : (fun z => c * (c⁻¹ • g z) i) = fun z => g z i := by funext z; rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc]
    rw [e1]; exact a4 i

/-- the rotated tube -/
theorem flm_rot (hQ : ActSys (Flm cs χ m R) roA Q) (t : ℝ) {f : (B → ℂ) → Orb cs} {w : B → ℂ} (h : Flm cs χ m R f w) : Flm cs χ m (Rtw (Complex.exp ((t : ℂ) * Complex.I)) R) (fun v => Q t (f v)) w := by
  have e1 : ∀ v : B → ℂ, roA (-t) (Complex.exp ((t : ℂ) * Complex.I) • v) = v := fun v => by
    unfold roA; rw [smul_smul, ← Complex.exp_add]
    have : ((-t : ℝ) : ℂ) * Complex.I + (t : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, one_smul]
  have h1 := flm_tw (Complex.exp_ne_zero ((t : ℂ) * Complex.I)) (hQ.move f (Complex.exp ((t : ℂ) * Complex.I) • w) t (by rw [e1]; exact h))
  simpa only [e1] using h1

theorem rotm_rot (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) (t : ℝ) {y y' : Orb cs} (h : RotM cs χ m y y') : RotM cs χ m (Q t y) (Q t y') := by
  obtain ⟨e, e', rfl, rfl, h⟩ := h
  refine ⟨rt Φ t e, rt Φ t e', hQe t e, hQe t e', ODDEND.vc_inj ?_⟩
  rw [rt_vc hΦ, ODDEND.vc_zc, rt_vc hΦ, h, ODDEND.vc_zc, smul_comm]

/-- `i^m R` has the span `uS` if `R` has the span `cw` -/
theorem span_tw (ho : Odd m) (h : FLOWM.SpanOn cs (cw χ m) p R) : FLOWM.SpanOn cs (ODDPLAN.uS χ m) p (Rtw (Complex.I ^ m) R) := fun e he f => by
  have hI2 := I_sq_pow ho
  have hI : Complex.I ^ m ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have key : ∀ (r : B → ℝ) (z : B → ℂ), ∑ i, (((if χ.colour i = true then -r i else r i : ℝ)) : ℂ) * (cw χ m i * p i z) = Complex.I ^ m * ∑ i, (r i : ℂ) * (ODDPLAN.uS χ m i * p i z) := fun r z => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold cw ODDPLAN.uS
    by_cases hi : χ.colour i = true
    · simp only [hi, ite_true]; push_cast; linear_combination -(r i : ℂ) * p i z * hI2
    · simp only [hi, Bool.false_eq_true, ite_false]; ring
  show (fun z => Complex.I ^ m * f z) ∈ R e ↔ _
  rw [h e he]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨fun i => if χ.colour i = true then -r i else r i, hr.mono fun z hz => mul_left_cancel₀ hI ?_⟩
    rw [← key]
    refine hz.trans (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> simp
  · rintro ⟨r, hr⟩
    refine ⟨fun i => if χ.colour i = true then -r i else r i, hr.mono fun z hz => ?_⟩
    show Complex.I ^ m * f z = _
    rw [hz, key]

end Tw

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {st : B → B} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}

/-- the point of the parameter `(v, σ)` for the base lift of the other colour -/
noncomputable def Vs (χ : Bicolouring cs) (ρ : B → ℝ) (a : (B → ℝ) × ℂ) : (B → ℝ) × ℂ := (fun j => ρ j * if χ.colour j = true then Real.exp a.2.re * a.1 j else a.1 j, ((-a.2.im : ℝ) : ℂ) * Complex.I)

theorem Vs_cont : Continuous (Vs χ ρ) := by
  refine (continuous_pi fun j => ?_).prodMk ?_
  · refine continuous_const.mul ?_
    split_ifs <;> fun_prop
  · fun_prop

/-- **the lift that turns the nodes of colour TRUE** -/
theorem lift_true (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) :
    ODDPLAN.IsLiftOn cs χ m (ODDPLAN.FamS χ) (ODDPLAN.Orth B ×ˢ ODDPLAN.Strip m) fun a => rt Φ a.2.im (x (Vs χ ρ a)) := by
  have hrc : ∀ j, cw χ m j * (ρ j : ℂ) ≠ 0 := fun j => mul_ne_zero (cw_ne j) (by exact_mod_cast (hρ j).ne')
  have h := lo_diag (lo_of_rfr (χ := χ) (m := m) (R := R) (q := fun (a : (B → ℝ) × ℂ) j => (cw χ m j * (ρ j : ℂ)) * ODDPLAN.FamS χ a j) (x := fun a => rt Φ a.2.im (x (Vs χ ρ a))) (S := ODDPLAN.Orth B ×ˢ ODDPLAN.Strip m) fun a ha => ?_) (d := fun j => (cw χ m j * (ρ j : ℂ))⁻¹) fun j => inv_ne_zero (hrc j)
  · have e : (fun (a : (B → ℝ) × ℂ) j => (cw χ m j * (ρ j : ℂ))⁻¹ * ((cw χ m j * (ρ j : ℂ)) * ODDPLAN.FamS χ a j)) = ODDPLAN.FamS χ := by funext a j; exact inv_mul_cancel_left₀ (hrc j) _
    rwa [e] at h
  · have h0 : Vs χ ρ a ∈ Po B ×ˢ RK2M.Sig m := ⟨fun j => by
      show 0 < ρ j * _
      refine mul_pos (hρ j) ?_
      split_ifs
      · exact mul_pos (Real.exp_pos _) (ha.1 j)
      · exact ha.1 j, by
      have h1 : |a.2.im| < (m + 1) * Real.pi / 2 := ha.2
      show |(((-a.2.im : ℝ) : ℂ) * Complex.I).im| < (m + 1) * Real.pi / 2
      have e : (((-a.2.im : ℝ) : ℂ) * Complex.I).im = -a.2.im := by simp
      rw [e, abs_neg]; exact h1⟩
    have h1 := RFr.comp (f := Vs χ ρ) (x_rfr C H _ h0) Vs_cont.continuousAt
    have h2 : ContinuousAt (x ∘ Vs χ ρ) a := ContinuousAt.comp (g := x) (f := Vs χ ρ) (H.lo.at (Po_open.prod (RK2M.Sig_open m)) h0) Vs_cont.continuousAt
    obtain ⟨b1, b2⟩ := rot_rfr C.hR hΦ C.hm (θ := fun a : (B → ℝ) × ℂ => a.2.im) h2 h1 (by fun_prop)
    refine ⟨b1, b2.congr (Eventually.of_forall fun a' => ?_)⟩
    funext j
    show _ * Qr χ m (Vs χ ρ a') j = _
    rw [Qr_cw]
    unfold Vs Pm ODDPLAN.FamS
    by_cases hj : χ.colour j = true
    · simp only [hj, ite_true]
      have e1 : Complex.exp a'.2 = Complex.exp ((a'.2.im : ℂ) * Complex.I) * (Real.exp a'.2.re : ℂ) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; rw [add_comm]; exact (Complex.re_add_im _).symm
      rw [e1]; push_cast; ring
    · simp only [hj, Bool.false_eq_true, ite_false]
      have e1 : Complex.exp ((a'.2.im : ℂ) * Complex.I) * Complex.exp (((-a'.2.im : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; push_cast; rw [neg_mul, add_neg_cancel, Complex.exp_zero]
      push_cast at e1 ⊢
      linear_combination (cw χ m j * ((ρ j : ℂ) * (a'.1 j : ℂ))) * e1

/-- the anchor at the chamber: for real `σ` -/
theorem lift_true_real (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) {v : B → ℝ} (hv : v ∈ ODDPLAN.Orth B) (s : ℝ) :
    ∃ y ∈ oCh M, vc cs (rt Φ (s : ℂ).im (x (Vs χ ρ (v, (s : ℂ))))).1 = re2c y ∧ ∀ j, (((ρ j)⁻¹ : ℝ) : ℂ) * p j (re2c y) = ODDPLAN.FamS χ (v, (s : ℂ)) j := by
  have h0 : (Vs χ ρ (v, (s : ℂ))).1 ∈ Po B := fun j => by
    show 0 < ρ j * _
    refine mul_pos (hρ j) ?_
    split_ifs
    · exact mul_pos (Real.exp_pos _) (hv j)
    · exact hv j
  obtain ⟨y, h1, h2, h3⟩ := H.at' _ h0 0
  have e0 : Vs χ ρ (v, (s : ℂ)) = ((Vs χ ρ (v, (s : ℂ))).1, ((0 : ℝ) : ℂ)) := Prod.ext rfl (by unfold Vs; simp)
  refine ⟨y, h1, by rw [Complex.ofReal_im, rt_zero hΦ, e0]; exact h2, fun j => ?_⟩
  rw [ORTHM.edge_real cs C.ho.pos C.hM C.hω C.hp (fun j => (h1 j).le) j, h3 j, Real.exp_zero, one_mul, ite_self]
  have hr : (ρ j : ℂ) ≠ 0 := by exact_mod_cast (hρ j).ne'
  unfold Vs ODDPLAN.FamS
  by_cases hj : χ.colour j = true
  · simp only [hj, ite_true, Complex.ofReal_re]; push_cast; rw [inv_mul_cancel_left₀ hr]
  · simp only [hj, Bool.false_eq_true, ite_false]; push_cast; rw [inv_mul_cancel_left₀ hr]

/-- the tube of the time 0 at the real points is the lift at the centre number `m` -/
theorem ff_centre (C : Cm cs χ m ω p R ψ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) (hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) {v : B → ℝ} (hv : v ∈ ODDPLAN.Orth B) :
    Q (m * Real.pi / 2) (ff cs χ m F ρ 0 fun j => (v j : ℂ)) = oc cs (rt Φ (ODDPLAN.centre m m).im (x (Vs χ ρ (v, ODDPLAN.centre m m)))) := by
  have c1 : (ODDPLAN.centre m m).im = m * Real.pi / 2 := by unfold ODDPLAN.centre; rw [Complex.im_ofReal_mul, Complex.I_im]; ring
  have c2 : (ODDPLAN.centre m m).re = 0 := by unfold ODDPLAN.centre; rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  have hv1 : (fun j => ρ j * v j) ∈ Po B := fun j => mul_pos (hρ j) (hv j)
  have e1 : (fun j => (dk χ m 0 j)⁻¹ * ((ρ j : ℂ) * (v j : ℂ))) = Pm χ (fun j => ρ j * v j, sg m 0) := by
    funext j; rw [← dk_pm]; push_cast; rfl
  have e2 : Vs χ ρ (v, ODDPLAN.centre m m) = (fun j => ρ j * v j, sg m 0) := by
    refine Prod.ext ?_ ?_
    · funext j; show ρ j * _ = _; rw [c2, Real.exp_zero, one_mul, ite_self]
    · show ((-(ODDPLAN.centre m m).im : ℝ) : ℂ) * Complex.I = sg m 0
      rw [c1, sg_of 0, sg_im0]
  unfold ff
  rw [hQe, e1, H.Fx 0 (Nat.zero_le m) _ hv1 _ (by rw [sub_self, Complex.zero_im, abs_zero]; positivity), e2, c1]

end Main

end BELTM
