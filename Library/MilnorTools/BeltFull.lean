/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LiftTrueReal

@[expose] public section

/-!
# The belt tubes for an odd level exist

HAND PROOF. `W` is irreducible of rank at least 2 and `m` is odd. `J_s` is the belt cluster of the time `s`. The claim is that there are a real form `R` and maps `H_J` from the labelled vectors on `J_s` with positive real parts to the orbit space, flat for `R`, that fit together: the
values at the times `s` and `s + 1` differ by the quarter turn when the vectors are joined by the exchange relation. (1) `belt_full`, the data: `cm_of` gives the flow and its rotations; `half_o` and `num_scale` give the numbers `d_jk` of the half turns of the edge functions and a
scale that makes them `2 cos(π / m_jk)`; `num_sym` makes the scale symmetric for `i ↦ i*`; `bs_ex` gives the base lift with its tubes; `rot_act` gives the action `Q` of the rotations on the orbits. (2) `fit_white` and `fit_black` say that the two base maps, one for each colour class, fit
along the exchange of that class. `fs_fit` turns this into the fit of the maps `fs_s` for all times `s`. (3) `hper`: if `J_s = J_s'`, then `s' - s` is a multiple of `m h + 2` (`jt_eq`), and the maps agree at a shift by `m h + 2` (`fs_per`), so by induction on the multiple the map depends
on the cluster only. So `H_J` is well defined. (4) The fit at `s`: the exchange relation of the vectors is the linear map `flS` in the coordinates of the list of `J_s`, by a check for the nodes of each of the two colours. The signs of the imaginary parts put the vector in the domain of the
fit in (2), and the result is the rotation by the quarter turn. (5) `belts_std`: take the weights, an edge basis and a real form (they exist), use (1) to (4), and rotate all maps by the angle `m π / 2`. (6) `std_belts` checks that the rotated pair has each clause of the definition of
belts: the rotation acts on flat maps by the factor `i^m` on the real form, and it commutes with the quarter turn. `std_anch` is the clause on the value at the centre of `J_0`: at a real vector `v` the map is the lift of `v`, turned to the centre.

FIDELITY. This is a support file. It states no printed result of the paper.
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

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {st : B → B} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}

theorem belt_full (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (ho : Odd m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) (hR : IsRealFormm cs χ m R) (hRe : FLOWM.SpanOn cs (cw χ m) p R) :
    ∃ (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) (ψ : (B → ℝ) → B → ℝ) (X₀ : Reg cs → B → ℂ) (Φ : ℂ × ℂ → Reg cs → Reg cs) (x : (B → ℝ) × ℂ → Reg cs) (F : ℕ → (B → ℂ) → Reg cs) (ρ : B → ℝ) (Q : ℝ → Orb cs → Orb cs) (d : B → B → ℝ),
      Cm cs χ m ω p R ψ Φ ∧ FLOWM.IsFlowm cs χ m X₀ Φ ∧ Bs cs χ m p x F ∧ (∀ j, 0 < ρ j) ∧ (∀ j, ρ (st j) = ρ j) ∧ (∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) ∧ ActSys (Flm cs χ m R) roA Q ∧
      (∃ q, EBm cs χ m ω p q) ∧ Fit Q 1 (Kc χ false) (cM M) (ff cs χ m F ρ 0) (ff cs χ m F ρ m) ∧ (Fit Q 1 (Kc χ true) (cM M) (ff cs χ m F ρ m) fun w => Q (((m : ℤ) : ℝ) * Real.pi) (ff cs χ m F ρ 0 w)) ∧
      TDo cs χ m p d ∧ (∀ j k, j ≠ k → (ρ k)⁻¹ * (ep m * d j k) = 2 * Real.cos (Real.pi / M j k) * (ρ j)⁻¹) ∧
      (∀ s p, Lab χ st m (Joint χ st m s ∅) p → (∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) → Hb (Joint χ st m s ∅) p = fs cs χ m F ρ Q s fun i => p (jp χ s ∅ i)) ∧
      BELTm cs χ st m R (fun _ => 1) (fun _ => Hb) Hb := by
  classical
  have hm : 1 ≤ m := ho.pos
  obtain ⟨ψ, X₀, Φ, C, hΦ⟩ := cm_of (χ := χ) hM ho hω hp hR hRe
  obtain ⟨q, d, E, D⟩ := half_o (cs := cs) (χ := χ) hm ho hM hω hp
  obtain ⟨s₀, a1, a2⟩ := NUMM.num_scale cs hm ho hM h2 hω E D
  obtain ⟨σ, b1, b2, b3⟩ := num_sym hst C D a1 a2 (st_cos hst) (st_st hM hst)
  obtain ⟨x, F, H⟩ := bs_ex (cs := cs) (χ := χ) hM h2 ho hω hp
  obtain ⟨Q, hQe, hQ⟩ := rot_act hR hΦ C.hm
  let ρ : B → ℝ := fun j => (σ j)⁻¹
  have hρ : ∀ j, 0 < ρ j := fun j => inv_pos.2 (b1 j)
  have hρs : ∀ j, ρ (st j) = ρ j := fun j => by show (σ (st j))⁻¹ = (σ j)⁻¹; rw [b2]
  have fw := fit_white C hΦ H E D b1 b3 hQ
  have fb := fit_black C hΦ H E D b1 b3 hQ hQe
  have hfit := fs_fit (ρ := ρ) hQ fw fb
  have hRot : ∀ y y' : Orb cs, y' = Q (Real.pi / 2) y → RotM cs χ m y y' := fun y y' h => by
    obtain ⟨e, rfl⟩ := oc_surj cs y
    refine ⟨e, rt Φ (Real.pi / 2) e, rfl, by rw [h, hQe], ODDEND.vc_inj ?_⟩
    rw [rt_vc hΦ, ODDEND.vc_zc]; congr 4; ring
  have hcl : ∀ s, IsPC χ st m (Joint χ st m s ∅) := fun s => (PERC.joint_cl hM χ hm hst s ∅).1
  have hjp : ∀ s i, jp χ s ∅ i ∈ Joint χ st m s ∅ := fun s i => (ODDEND.jp_enu hM χ hm hst s ∅).1 i
  have hper : ∀ (p : ℤ × B → ℂ) (s s' : ℤ), Joint χ st m s ∅ = Joint χ st m s' ∅ → Lab χ st m (Joint χ st m s ∅) p → (∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) → fs cs χ m F ρ Q s' (fun i => p (jp χ s' ∅ i)) = fs cs χ m F ρ Q s fun i => p (jp χ s ∅ i) := by
    intro p s s' hJ hl hpos
    obtain ⟨k, rfl⟩ := jt_eq hM hst hm h2 hJ
    set L := (m : ℤ) * χ.order + 2 with hL
    have hstep : ∀ t : ℤ, Joint χ st m t ∅ = Joint χ st m s ∅ → fs cs χ m F ρ Q (t + L) (fun i => p (jp χ (t + L) ∅ i)) = fs cs χ m F ρ Q t fun i => p (jp χ t ∅ i) := fun t ht => by
      have h1 : Joint χ st m (t + L) ∅ = Joint χ st m s ∅ := by rw [← ht, ← jt_per hM hst t 1, one_mul]
      rw [fs_per C hΦ H hρ hQ hQe hst hρs t _ fun i => hpos _ (h1 ▸ hjp (t + L) i)]
      congr 1; funext j
      rw [jp_per hM hst ho t j]; exact hl _ (ht ▸ hjp t j)
    have hJk : ∀ k : ℤ, Joint χ st m (s + k * L) ∅ = Joint χ st m s ∅ := fun k => jt_per hM hst s k
    clear hJ
    induction k using Int.induction_on with
    | zero => rw [zero_mul, add_zero]
    | succ n ih => rw [← ih, show s + ((n : ℤ) + 1) * L = s + (n : ℤ) * L + L by ring]; exact hstep _ (hJk _)
    | pred n ih => rw [← ih, show s + -(n : ℤ) * L = s + (-(n : ℤ) - 1) * L + L by ring]; exact (hstep _ (hJk _)).symm
  let Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs := fun C p => if h : ∃ s, C = Joint χ st m s ∅ then fs cs χ m F ρ Q h.choose fun i => p (jp χ h.choose ∅ i) else fs cs χ m F ρ Q 0 fun i => p (jp χ 0 ∅ i)
  have hHb : ∀ s p, Lab χ st m (Joint χ st m s ∅) p → (∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) → Hb (Joint χ st m s ∅) p = fs cs χ m F ρ Q s fun i => p (jp χ s ∅ i) := fun s p hl hpos => by
    have h : ∃ s', Joint χ st m s ∅ = Joint χ st m s' ∅ := ⟨s, rfl⟩
    show (if h : ∃ s', Joint χ st m s ∅ = Joint χ st m s' ∅ then _ else _) = _
    rw [dif_pos h]
    exact hper p s h.choose h.choose_spec hl hpos
  have htube : ∀ s, ∃ f : (B → ℂ) → Orb cs, (∀ w ∈ RP B, Flm cs χ m R f w) ∧ ∀ p, Lab χ st m (Joint χ st m s ∅) p → (∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) → Hb (Joint χ st m s ∅) p = f fun i => p (jp χ s ∅ i) :=
    fun s => ⟨fs cs χ m F ρ Q s, fs_fl C H hρ hQ s, hHb s⟩
  have hnum : ∀ j k, j ≠ k → (ρ k)⁻¹ * (ep m * d j k) = 2 * Real.cos (Real.pi / M j k) * (ρ j)⁻¹ := fun j k hjk => by
    show ((σ k)⁻¹)⁻¹ * _ = _ * ((σ j)⁻¹)⁻¹
    rw [inv_inv, inv_inv]; exact b3 j k hjk
  refine ⟨Hb, ψ, X₀, Φ, x, F, ρ, Q, d, C, hΦ, H, hρ, hρs, hQe, hQ, ⟨q, E⟩, fw, fb, D, hnum, hHb, ⟨htube, ?_, fun _ _ _ _ _ => rfl⟩⟩
  intro s c hc p p' hl hl' h1 h3 hpos him him'
  have j1 : ∀ e, IsPl χ (s + 1, e) → jp χ s ∅ e = (s + 1, e) ∧ jp χ (s + 1) ∅ e = (s + 1, e) := fun e he =>
    ⟨((jp_iff χ s ∅ (s + 1, e)).1 ⟨he, Or.inl rfl⟩).symm, ((jp_iff χ (s + 1) ∅ (s + 1, e)).1 ⟨he, Or.inr (Or.inl ⟨rfl, fun h => h⟩)⟩).symm⟩
  have hk2 : ∀ k, IsPl χ (s, k) → IsPl χ (s + 2, k) := fun j h => by unfold IsPl at h ⊢; dsimp only at h ⊢; rw [h]; congr 1; rw [show (s + 2) % 2 = s % 2 by omega]
  have j2 : ∀ k, IsPl χ (s, k) → jp χ s ∅ k = (s, k) ∧ jp χ (s + 1) ∅ k = (s + 2, k) := fun k hk =>
    ⟨((jp_iff χ s ∅ (s, k)).1 ⟨hk, Or.inr (Or.inl ⟨rfl, fun h => h⟩)⟩).symm, ((jp_iff χ (s + 1) ∅ (s + 2, k)).1 ⟨hk2 k hk, Or.inl (by ring)⟩).symm⟩
  have hK : ∀ k, k ∈ Kc χ (decide (s % 2 = 1)) ↔ IsPl χ (s, k) := fun k => mem_Kc cs χ _
  have hor : ∀ k, ¬ IsPl χ (s, k) → IsPl χ (s + 1, k) := fun k hk => by
    unfold IsPl at hk ⊢; dsimp only at hk ⊢
    rcases Int.emod_two_eq_zero_or_one s with h | h
    · rw [show (s + 1) % 2 = 1 by omega]; rw [h] at hk; simpa using hk
    · rw [show (s + 1) % 2 = 0 by omega]; rw [h] at hk; simpa using hk
  let w : B → ℂ := fun i => p (jp χ s ∅ i)
  have hfl : flS (Kc χ (decide (s % 2 = 1))) (cM M) w = fun i => p' (jp χ (s + 1) ∅ i) := by
    funext i
    unfold flS
    by_cases hi : IsPl χ (s, i)
    · rw [if_pos ((hK i).2 hi)]
      show -p (jp χ s ∅ i) = _
      rw [(j2 i hi).1, (j2 i hi).2, h1 i hi]
    · have hi' := hor i hi
      rw [if_neg fun h => hi ((hK i).1 h)]
      show p (jp χ s ∅ i) + _ = _
      rw [(j1 i hi').1, (j1 i hi').2, h3 i hi']; congr 1
      have e : Kc χ (decide (s % 2 = 1)) = Finset.univ.filter fun k => IsPl χ (s, k) := by ext k; simp [hK]
      rw [e, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : IsPl χ (s, k)
      · rw [if_pos hk, if_pos hk, bc_num hc hi' hk]
        show _ * p (jp χ s ∅ k) = _; rw [(j2 k hk).1]
      · rw [if_neg hk, if_neg hk]
  have hpos' : ∀ i, 0 < (p' (jp χ (s + 1) ∅ i)).im := fun i => by
    by_cases hi : IsPl χ (s, i)
    · rw [(j2 i hi).2, h1 i hi, Complex.neg_im]; linarith [him i hi]
    · rw [(j1 i (hor i hi)).2]; exact him' i (hor i hi)
  have hw : w ∈ Tb (Pos B) (KS 1 (Kc χ (decide (s % 2 = 1))) (cM M)) := by
    refine ⟨fun i => hpos _ (hjp s i), fun k hk => ?_, fun e he => ?_⟩
    · have hk' := (hK k).1 hk
      show 1 * (p (jp χ s ∅ k)).im < 0
      rw [one_mul, (j2 k hk').1]; exact him k hk'
    · have h5 := congrArg Complex.im (congrFun hfl e)
      rw [ODDEND.flS_im _ _ _ he] at h5
      show 0 < 1 * ((w e).im + ∑ k ∈ _, cM M e k * (w k).im)
      rw [one_mul, h5]; exact hpos' e
  have hl2 : Lab χ st m (Joint χ st m (s + 1) ∅) fun a => -Complex.I * p' a := fun a ha => by show -Complex.I * _ = _; rw [hl' a ha]
  have hall : ∀ a ∈ Joint χ st m (s + 1) ∅, 0 < (-Complex.I * p' a).re := fun a ha => by
    obtain ⟨i, hi, -⟩ := (ODDEND.jp_enu hM χ hm hst (s + 1) ∅).2 a ha
    rw [TUBE.lab_SL hM χ hst (hcl (s + 1)) hl' (hjp (s + 1) i) hi]
    have := hpos' i
    simpa using this
  refine hRot _ _ ?_
  rw [hHb s p hl hpos, hHb (s + 1) _ hl2 hall]
  have h6 := hfit s w hw
  rw [hfl] at h6
  rw [show (fun i => p (jp χ s ∅ i)) = w from rfl, h6]
  unfold ODDEND.hat
  rw [ODDEND.roA_q (Or.inl rfl)]
  rw [one_mul]; congr 2
  funext i
  show (-(((1 : ℝ) : ℂ) * Complex.I)) * _ = _
  rw [Complex.ofReal_one, one_mul]

end Main

end BELTM

namespace ODDPLAN

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M (IsCl Fcs Fct Enu cl rv)

open PERC (Joint jp)

open TUBE (Lab RotM)

open ORTHM (IsEdgeBasism)

open HREALM (IsRealFormm)

/-- **THE DATA OF THE CONSTRUCTED BELTS.** `R₀` a real form with `cw_j p_j` real; `Φ` its flow, `rt Φ θ` the rotation by the angle `2θ/(mh+2)`, `Q θ` the same on the orbits; `x` the base lift of the family `Pm` with its tubes `F k`; `ρ` the scale, symmetric for `st`; `d` the numbers of the half turns of the edge functions, `ep m d_jk ρ_j = 2 cos(π/M_jk) ρ_k`; `R = i^(-m) R₀`; and the belt tube of the time `s` in the coordinates of the list `jp χ s ∅` is `Q (mπ/2) (fs … s)`, where `fs … s = Q (mπ s/2) (ff 0)` for even `s` and `Q (mπ (s-1)/2) (ff m)` for odd `s`. -/
structure StdData {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs)
    (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (R₀ : Reg cs → Set ((B → ℂ) → ℂ)) (ψ : (B → ℝ) → B → ℝ) (X₀ : Reg cs → B → ℂ) (Φ : ℂ × ℂ → Reg cs → Reg cs) (x : (B → ℝ) × ℂ → Reg cs) (F : ℕ → (B → ℂ) → Reg cs) (ρ : B → ℝ) (Q : ℝ → Orb cs → Orb cs) (d : B → B → ℝ) : Prop where
  wt : F8.IsFundamentalWeights M ω
  edge : IsEdgeBasism cs χ m ω p
  real : IsRealFormm cs χ m R₀
  span : FLOWM.SpanOn cs (ODDREAL.cw χ m) p R₀
  turnR : R = BELTM.Rtw (Complex.I ^ m) R₀
  cm : BASEM.Cm cs χ m ω p R₀ ψ Φ
  flow : FLOWM.IsFlowm cs χ m X₀ Φ
  bs : BELTM.Bs cs χ m p x F
  pos : ∀ j, 0 < ρ j
  sym : ∀ j, ρ (st j) = ρ j
  act : ∀ t e, Q t (oc cs e) = oc cs (BELTM.rt Φ t e)
  sys : RAY.ActSys (RAYM.Flm cs χ m R₀) ODDEND.roA Q
  ebm : ∃ q, HREALM.EBm cs χ m ω p q
  fit0 : ODDEND.Fit Q 1 (CLENDS.Kc χ false) (BELTM.cM M) (BELTM.ff cs χ m F ρ 0) (BELTM.ff cs χ m F ρ m)
  fit1 : ODDEND.Fit Q 1 (CLENDS.Kc χ true) (BELTM.cM M) (BELTM.ff cs χ m F ρ m) fun w => Q (((m : ℤ) : ℝ) * Real.pi) (BELTM.ff cs χ m F ρ 0 w)
  turn : ENDSM.TDo cs χ m p d
  num : ∀ j k, j ≠ k → (ρ k)⁻¹ * (NUMM.ep m * d j k) = 2 * Real.cos (Real.pi / M j k) * (ρ j)⁻¹
  belt : ∀ s q, Lab χ st m (Joint χ st m s ∅) q → (∀ a ∈ Joint χ st m s ∅, 0 < (q a).re) → Hb (Joint χ st m s ∅) q = Q (m * Real.pi / 2) (BELTM.fs cs χ m F ρ Q s fun i => q (jp χ s ∅ i))

/-- **THE CONSTRUCTED PAIR**, as a property of `(R, Hb)`; in rank one it says nothing. -/
def IsStd (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) : Prop :=
  2 ≤ Fintype.card B → ∃ ω p R₀ ψ X₀ Φ x F ρ Q d, StdData cs χ st m R Hb ω p R₀ ψ X₀ Φ x F ρ Q d

end ODDPLAN

namespace BELTM

open Topology Filter Set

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

section Std

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R₀ : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {X₀ : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs} {d : B → B → ℝ}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}

/-- the anchor of `J_0` for this data: `c_j = ρ_j⁻¹`, and the lift is `(v, σ) ↦ rt Φ (Im σ) (x (Vs χ ρ (v, σ)))` -/
theorem std_anch (hM : IsIrreducible M) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (S : ODDPLAN.StdData cs χ st m R Hb ω p R₀ ψ X₀ Φ x F ρ Q d) {v : B → ℝ} (hv : v ∈ ODDPLAN.Orth B) {q : ℤ × B → ℂ}
    (hl : Lab χ st m (Joint χ st m 0 ∅) q) (q0 : ∀ j, χ.colour j = false → q (0, j) = v j) (q1 : ∀ j, χ.colour j = true → q (1, j) = v j) :
    Hb (Joint χ st m 0 ∅) q = oc cs (rt Φ (ODDPLAN.centre m m).im (x (Vs χ ρ (v, ODDPLAN.centre m m)))) := by
  have hm : 1 ≤ m := S.cm.ho.pos
  have hjq : ∀ i, q (jp χ 0 ∅ i) = v i := fun i => by
    unfold PERC.jp
    by_cases hi : χ.colour i = true
    · rw [ite_eq_left (by rw [hi]; rfl)]; exact q1 i hi
    · have hi' : χ.colour i = false := by simpa using hi
      rw [ite_eq_right (by rw [hi']; decide), ite_eq_right (show i ∉ (∅ : Set B) from fun h => h)]; exact q0 i hi'
  have hpos : ∀ a ∈ Joint χ st m 0 ∅, 0 < (q a).re := fun a ha => by
    obtain ⟨i, hi, -⟩ := (ODDEND.jp_enu hM χ hm hst 0 ∅).2 a ha
    rw [TUBE.lab_SL hM χ hst (PERC.joint_cl hM χ hm hst 0 ∅).1 hl ((ODDEND.jp_enu hM χ hm hst 0 ∅).1 i) hi, hjq, Complex.ofReal_re]; exact hv i
  rw [S.belt 0 q hl hpos, funext hjq]
  have h0 : fs cs χ m F ρ Q 0 (fun j => (v j : ℂ)) = ff cs χ m F ρ 0 fun j => (v j : ℂ) := by
    unfold fs; simp only [EuclideanDomain.zero_mod, ite_true, EuclideanDomain.zero_div, mul_zero, Int.cast_zero, zero_mul]; exact S.sys.C0 _
  rw [h0]
  exact ff_centre S.cm S.bs S.pos S.act hv

/-- **the constructed pair has all clauses of `IsBelts`** -/
theorem std_belts (hM : IsIrreducible M) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (S : ODDPLAN.StdData cs χ st m R Hb ω p R₀ ψ X₀ Φ x F ρ Q d)
    (hB : BELTm cs χ st m R₀ (fun _ => 1) (fun _ => fun C q => Q (-(m * Real.pi / 2)) (Hb C q)) fun C q => Q (-(m * Real.pi / 2)) (Hb C q)) : ODDPLAN.IsBelts cs χ st m R Hb := by
  have hI : Complex.I ^ m = Complex.exp (((m * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := I_exp m
  have hc : ∀ y, Q (m * Real.pi / 2) (Q (-(m * Real.pi / 2)) y) = y := fun y => by rw [← S.sys.Cadd, add_neg_cancel, S.sys.C0]
  refine ⟨S.turnR ▸ rtw_real (pow_ne_zero _ Complex.I_ne_zero) S.real, fun s => ?_, fun s c hc' p p' a1 a2 a3 a4 a5 a6 a7 => ?_, ?_⟩
  · obtain ⟨f, f1, f2⟩ := hB.tube s
    exact ⟨fun u => Q (m * Real.pi / 2) (f u), fun u hu => by rw [S.turnR, hI]; exact flm_rot S.sys _ (f1 u hu), fun p a1 a2 => by show _ = Q (m * Real.pi / 2) (f _); rw [← f2 p a1 a2]; exact (hc _).symm⟩
  · have h := rotm_rot S.flow S.act (m * Real.pi / 2) (hB.fit s c hc' p p' a1 a2 a3 a4 a5 a6 a7)
    rwa [hc, hc] at h
  · exact ⟨ω, p, fun j => (ρ j)⁻¹, fun a => rt Φ a.2.im (x (Vs χ ρ a)), S.wt, S.edge, fun j => inv_pos.2 (S.pos j), S.turnR ▸ span_tw S.cm.ho S.span, lift_true S.cm S.flow S.bs S.pos, fun v hv s => lift_true_real S.cm S.flow S.bs S.pos hv s, fun v hv q hl q0 q1 => std_anch hM hst S hv hl q0 q1⟩

/-- **THE CONSTRUCTED PAIR EXISTS**, for odd `m`, rank `≥ 2` -/
theorem belts_std (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (ho : Odd m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    ∃ R Hb, ODDPLAN.IsBelts cs χ st m R Hb ∧ ∃ ω p R₀ ψ X₀ Φ x F ρ Q d, ODDPLAN.StdData cs χ st m R Hb ω p R₀ ψ X₀ Φ x F ρ Q d := by
  have hm : 1 ≤ m := ho.pos
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
  obtain ⟨p, q, E⟩ := EBm.ex (cs := cs) hm hM χ hω
  have hp : IsEdgeBasism cs χ m ω p := ⟨E.bv, E.edge _ hω⟩
  obtain ⟨a, -, -, -, -, R, hR, hRe⟩ := ODDREAL.unitProof_ODDREAL B W M cs hM χ m hm ω hω p hp
  obtain ⟨Hb, ψ, X₀, Φ, x, F, ρ, Q, d, C, hΦ, H, hρ, hρs, hQe, hQ, he, fw, fb, D, hn, h0, hB⟩ := belt_full (χ := χ) (st := st) hM h2 ho hst hω hp hR hRe
  have S : ODDPLAN.StdData cs χ st m (Rtw (Complex.I ^ m) R) (fun C p => Q (m * Real.pi / 2) (Hb C p)) ω p R ψ X₀ Φ x F ρ Q d :=
    ⟨hω, hp, hR, hRe, rfl, C, hΦ, H, hρ, hρs, hQe, hQ, he, fw, fb, D, hn, fun s q a1 a2 => congrArg (Q _) (h0 s q a1 a2)⟩
  refine ⟨_, _, std_belts hM hst S ?_, ω, p, R, ψ, X₀, Φ, x, F, ρ, Q, d, S⟩
  have e : (fun (C : Set (ℤ × B)) (q : ℤ × B → ℂ) => Q (-(m * Real.pi / 2)) (Q (m * Real.pi / 2) (Hb C q))) = Hb := by
    funext C q; rw [← hQ.Cadd, neg_add_cancel, hQ.C0]
  rw [e]; exact hB

end Std

end BELTM
