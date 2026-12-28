/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.FacetBasis
import Library.MilnorSteps.FlatSpan

/-!
# Proposition 6.1, step (f): the period cone at an even level

HAND PROOF. Let `Ψ` be the period homeomorphism of Theorem 3.5, `A` a facet, `St(A)` its star and `Q^A` the chart of the star, a homeomorphism onto `(ℝ_{≥0} + iℝ)^A`.
(1) `star_linear`. At a point of the open half space the coordinates `Q^A` are, in the coordinates of the period map, a basis of the real flat functions, and the components of `q` are another one. So near this point `q ∘ Ψ` is a real linear function of `Q^A`, and `Q^A` is one of `q ∘ Ψ`.
The open half space is convex, so connected, and both sides are analytic; so one matrix `L_A` serves on the whole interior, and by continuity on `St(A)` (`one_linear`). In the same way the inverse matrix serves on `St(A)`. So `q ∘ Ψ = L_A Q^A` with `L_A` real and invertible.
(2) `cone_new`. The stars cover the space. A point of the closed cone over `A` lies in `St(A)` and has real coordinates `Q^A` (`star_real`), so `q` is real there. If `q` is real at a point of `Ψ(St(A))`, then `Q^A` is real by the inverse matrix, and so the point lies in the period cone. QED

FIDELITY STATEMENT. A support file of Proposition 6.1. `Φ'` is the inverse of `Ψ`; `IsPR` says that it is a period homeomorphism with its real structure (Theorem 3.5). `Stc χ st m A` is `St(A)`, `QU` its chart. `SETCMP.KC` is the period cone, as a set of points of `V_ℂ` without `0`. `Q` is any map with the clauses `EVEN.IsQ`.
Theorem 3.5 enters by the hypothesis `IsPR`, which its Lean proof supplies; no published theorem is a hypothesis.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.EvenPeriodCone
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open SOLM (IsSolm)
open HREALM (IsRealFormm)
open ORTHM (IsFramem)
open HOLM (FlatCo)
open Z3Flat Z3Per
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- a function on a closed half space `(ℝ_{≥0} + iℝ)^ι` that is continuous, and near each point of the open half space equal to a linear map, is one linear map -/
theorem one_linear {ι : Type} [Fintype ι] {F : {q : ι → ℂ | ∀ a, 0 ≤ (q a).re} → ℂ} (hF : Continuous F)
    (h : ∀ w : {q : ι → ℂ | ∀ a, 0 ≤ (q a).re}, (∀ a, 0 < (w.1 a).re) → ∃ c : ι → ℝ, ∀ᶠ w' in 𝓝 w, F w' = ∑ a, (c a : ℂ) * w'.1 a) :
    ∃ c : ι → ℝ, ∀ w, F w = ∑ a, (c a : ℂ) * w.1 a := by
  classical
  let H : Set (ι → ℂ) := {q | ∀ a, 0 ≤ (q a).re}
  let U : Set (ι → ℂ) := {q | ∀ a, 0 < (q a).re}
  have hUH : U ⊆ H := fun q hq a => (hq a).le
  have hUo : IsOpen U := by
    have : U = ⋂ a, {q : ι → ℂ | 0 < (q a).re} := by ext; simp [U]
    rw [this]; exact isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply a))
  have hUc : Convex ℝ U := by
    intro x hx y hy a b ha hb hab i
    have e : ((a • x + b • y) i).re = a * (x i).re + b * (y i).re := by simp
    rw [e]
    rcases ha.eq_or_lt with h0 | h0
    · subst h0; rw [zero_add] at hab; subst hab; simpa using hy i
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 (hx i)) (mul_nonneg hb (hy i).le)
  let G : (ι → ℂ) → ℂ := fun q => if hq : q ∈ H then F ⟨q, hq⟩ else 0
  have hG : ∀ q (hq : q ∈ H), G q = F ⟨q, hq⟩ := fun q hq => dite_eq_left hq
  have loc : ∀ q ∈ U, ∃ c : ι → ℝ, ∀ᶠ q' in 𝓝 q, G q' = ∑ a, (c a : ℂ) * q' a := fun q hq => by
    obtain ⟨c, hc⟩ := h ⟨q, hUH hq⟩ hq
    refine ⟨c, ?_⟩
    have h1 := (eventually_nhds_subtype_iff H ⟨q, hUH hq⟩ fun q' => G q' = ∑ a, (c a : ℂ) * q' a).1 (hc.mono fun w' hw' => by rw [hG _ w'.2]; exact hw')
    rwa [nhdsWithin_eq_nhds.2 (mem_of_superset (hUo.mem_nhds hq) hUH)] at h1
  have hq0 : (fun _ => 1 : ι → ℂ) ∈ U := fun a => by simp
  obtain ⟨c, hc⟩ := loc _ hq0
  have han : ∀ c : ι → ℝ, ∀ q, AnalyticAt ℂ (fun q : ι → ℂ => ∑ a, (c a : ℂ) * q a) q := fun c q =>
    Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul ((ContinuousLinearMap.proj a : (ι → ℂ) →L[ℂ] ℂ).analyticAt q)
  have key : EqOn G (fun q => ∑ a, (c a : ℂ) * q a) U :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun q hq => by
      obtain ⟨c', hc'⟩ := loc q hq
      exact (han c' q).congr (hc'.mono fun q' h => h.symm)) (fun q _ => han c q) hUc.isPreconnected hq0 hc
  refine ⟨c, fun w => ?_⟩
  -- the boundary points are limits of interior points
  let s : ℝ → H := fun t => ⟨fun a => w.1 a + (|t| : ℝ), fun a => by
    have := w.2 a; show 0 ≤ (w.1 a + ((|t| : ℝ) : ℂ)).re; rw [Complex.add_re, Complex.ofReal_re]; positivity⟩
  have hs : Continuous s := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    exact continuous_const.add (Complex.continuous_ofReal.comp continuous_abs)
  have hs0 : s 0 = w := Subtype.ext (funext fun a => by show w.1 a + ((|(0 : ℝ)| : ℝ) : ℂ) = _; simp)
  have h1 : Tendsto (fun t => F (s t)) (𝓝[>] 0) (𝓝 (F w)) := by
    have := (hF.comp hs).tendsto 0
    rw [Function.comp_apply, hs0] at this; exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t => ∑ a, (c a : ℂ) * (s t).1 a) (𝓝[>] 0) (𝓝 (∑ a, (c a : ℂ) * w.1 a)) := by
    have h3 : Continuous fun t => ∑ a, (c a : ℂ) * (s t).1 a := continuous_finsetSum _ fun a _ => continuous_const.mul ((continuous_apply a).comp (continuous_subtype_val.comp hs))
    have := h3.tendsto 0
    rw [hs0] at this; exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h4 : (s t).1 ∈ U := fun a => by
    have := w.2 a; show 0 < (w.1 a + ((|t| : ℝ) : ℂ)).re; rw [Complex.add_re, Complex.ofReal_re]
    exact add_pos_of_nonneg_of_pos this (abs_pos.2 (ne_of_gt ht))
  rw [← hG _ (s t).2]; exact key h4

section Cone
variable (hM : IsIrreducible M) (χ) (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- **`q ∘ Ψ = L_A Q^A` on the star of the facet `A`**, with a real invertible matrix `L_A`: `c` is the matrix and `d` its inverse -/
theorem star_linear (he : Even m) {Φ' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') {Q : (B → ℂ) → B → ℂ} (hQ : EVEN.IsQ cs χ m Q) {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) :
    ∃ (c : B → A → ℝ) (d : A → B → ℝ), ∀ z ∈ Stc χ st m A,
      (∀ i, Q (vc cs (Φ'.symm (toVC cs z))) i = ∑ a, (c i a : ℂ) * QU χ st m A z a) ∧ ∀ a : A, QU χ st m A z a = ∑ i, (d a i : ℂ) * Q (vc cs (Φ'.symm (toVC cs z))) i := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hF.clu
  have hr := vert_rng hM χ hst hF hx
  have hi := vert_inj hM χ hst hF hx
  let a : B ≃ A := Equiv.ofBijective (fun i => ⟨cl χ st m (x i) (y (x i)), Finset.mem_coe.1 (by rw [hr]; exact ⟨i, rfl⟩)⟩)
    ⟨fun i j h => hi (congrArg Subtype.val h), fun a => by
      have := Finset.mem_coe.2 a.2
      rw [hr] at this
      obtain ⟨i, h⟩ := this; exact ⟨i, Subtype.ext h⟩⟩
  have ha : ∀ i, (a i).1 = cl χ st m (x i) (y (x i)) := fun i => rfl
  obtain ⟨p, p1, p2, p3⟩ := PLZ5.pt_ex hM χ hm2 hst hA
  let S : {q : A → ℂ | ∀ a, 0 ≤ (q a).re} → VC cs := fun w => Φ'.symm (toVC cs (p w))
  have hS : Continuous S := Φ'.symm.continuous.comp ((ENDN.tv cs).continuous.comp p1)
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun z => (hQ.ana z).continuousAt
  have hvS : Continuous fun w => Q (vc cs (S w)) := hQc.comp ((vcH cs).continuous.comp hS)
  have hreg : ∀ w : {q : A → ℂ | ∀ a, 0 ≤ (q a).re}, (∀ b, 0 < (w.1 b).re) → S w ∈ Reg cs := fun w hw => by
    have h0 : ¬ OnMir cs (p w) := off_int hM χ hm2 hst hA fun b hb => by
      rw [← PLZ5.QU_re' χ st m A, (p2 w).2 ⟨b, hb⟩]; exact hw _
    obtain ⟨Φ, hΦ, -, -, -⟩ := EXTENDM.restr hP.hol
    have h3 : toVC cs (p w) ∈ Reg cs := by rw [← ENDN.reg_mir, LinearEquiv.symm_apply_apply]; exact h0
    have h4 : S w = (Φ.symm ⟨toVC cs (p w), h3⟩).1 := Φ'.injective (by
      show Φ' (Φ'.symm _) = _
      rw [Φ'.apply_symm_apply]
      exact (congrArg Subtype.val (Φ.apply_symm_apply ⟨toVC cs (p w), h3⟩)).symm.trans (hΦ _).symm)
    rw [h4]; exact (Φ.symm _).2
  have hfl : ∀ w, FlatCo cs χ st m C y (A : Set Cl) x (Φ' (S w)) fun i => w.1 (a i) := fun w => by
    have h1 := ENDC.flatCo hM χ hm2 hst hF hx (p2 w).1
    show FlatCo cs χ st m C y (A : Set Cl) x (Φ' (Φ'.symm _)) _
    rw [Φ'.apply_symm_apply]
    convert h1 using 1
    funext i; exact ((p2 w).2 (a i)).symm
  -- near a point of the interior
  have hloc : ∀ w : {q : A → ℂ | ∀ a, 0 ≤ (q a).re}, (∀ b, 0 < (w.1 b).re) →
      (∀ i, ∃ c : A → ℝ, ∀ᶠ w' in 𝓝 w, Q (vc cs (S w')) i = ∑ b, (c b : ℂ) * w'.1 b) ∧ ∀ b, ∃ d : B → ℝ, ∀ᶠ w' in 𝓝 w, w'.1 b = ∑ i, (d i : ℂ) * Q (vc cs (S w')) i := fun w hw => by
    let e : Reg cs := ⟨S w, hreg w hw⟩
    obtain ⟨g, hg, hgR, hgv⟩ := hP.perR e C y f (A : Set Cl) x hF hx ⟨_, hfl w⟩
    have h1 : ∀ᶠ w' in 𝓝 w, (fun i => w'.1 (a i)) = g (vc cs (S w')) := by
      have h2 := (eventually_nhds_subtype_iff (Reg cs) e fun e' => ∀ w, FlatCo cs χ st m C y (A : Set Cl) x (Φ' e') w → w = g (vc cs e')).1 hgv
      rw [(CLFOLDOPP.isOpen_reg (cs := cs)).nhdsWithin_eq e.2] at h2
      filter_upwards [(hS.tendsto w).eventually h2] with w' h3 using h3 _ (hfl w')
    have hv : Tendsto (fun w' => vc cs (S w')) (𝓝 w) (𝓝 (vc cs e.1)) := ((vcH cs).continuous.comp hS).tendsto w
    constructor
    · intro i
      obtain ⟨c, hc⟩ := real_span hP.real.form hg hgR (q_real hM hm he hP.real hQ e i)
      refine ⟨fun b => c (a.symm b), ?_⟩
      filter_upwards [h1, hv.eventually hc] with w' a1 a2
      rw [a2, ← a1, ← a.sum_comp]
      exact Finset.sum_congr rfl fun k _ => by rw [a.symm_apply_apply]
    · intro b
      obtain ⟨d, hd⟩ := real_span hP.real.form (q_frame hQ e) (fun i => q_real hM hm he hP.real hQ e i) (hgR (a.symm b))
      refine ⟨d, ?_⟩
      filter_upwards [h1, hv.eventually hd] with w' a1 a2
      rw [← a2, ← congrFun a1 (a.symm b), a.apply_symm_apply]
  have hz : ∀ z ∈ Stc χ st m A, ∃ w : {q : A → ℂ | ∀ a, 0 ≤ (q a).re}, z = p w ∧ ∀ b : A, QU χ st m A z b = w.1 b := fun z hz => by
    have h0 : ∀ b : A, 0 ≤ (QU χ st m A z b).re := fun b => by
      rw [PLZ5.QU_re']; exact (MP hM χ hm2 hst).psi0 _ _
    exact ⟨⟨fun b => QU χ st m A z b, h0⟩, p3 z hz _ fun b => rfl, fun b => rfl⟩
  have k1 : ∀ i, ∃ c : A → ℝ, ∀ w, Q (vc cs (S w)) i = ∑ b, (c b : ℂ) * w.1 b := fun i =>
    one_linear ((continuous_apply i).comp hvS) fun w hw => (hloc w hw).1 i
  choose c hc using k1
  -- the inverse matrix
  let w1 : {q : A → ℂ | ∀ a, 0 ≤ (q a).re} := ⟨fun _ => 1, fun _ => by simp⟩
  have hw1 : ∀ b, 0 < (w1.1 b).re := fun b => by show 0 < (1 : ℂ).re; simp
  choose d hd using (hloc w1 hw1).2
  have k2 : ∀ b, ∀ w : {q : A → ℂ | ∀ a, 0 ≤ (q a).re}, w.1 b = ∑ i, (d b i : ℂ) * Q (vc cs (S w)) i := fun b => by
    -- both sides are linear in `w` and equal near `w1`
    obtain ⟨c', hc'⟩ := one_linear (F := fun w => w.1 b - ∑ i, (d b i : ℂ) * Q (vc cs (S w)) i)
      (((continuous_apply b).comp continuous_subtype_val).sub (continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hvS)))
      fun w hw => ⟨fun k => (if k = b then 1 else 0) - ∑ i, d b i * c i k, Eventually.of_forall fun w' => by
        simp only [hc, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
        congr 1
        rw [Finset.sum_eq_single b (fun k _ hk => by rw [ite_eq_right hk]; simp) (fun h => absurd (Finset.mem_univ b) h), ite_eq_left rfl]; simp⟩
    have h1 : ∀ k, c' k = 0 := fun k => by
      let s : ℝ → {q : A → ℂ | ∀ a, 0 ≤ (q a).re} := fun t => ⟨fun a => 1 + (if a = k then ((|t| : ℝ) : ℂ) else 0), fun a => by
        show 0 ≤ (1 + (if a = k then ((|t| : ℝ) : ℂ) else 0)).re
        split_ifs <;> simp <;> positivity⟩
      have hs : Continuous s := by
        refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
        split_ifs
        · exact continuous_const.add (Complex.continuous_ofReal.comp continuous_abs)
        · exact continuous_const
      have hs0 : s 0 = w1 := Subtype.ext (funext fun a => by show 1 + (if a = k then ((|(0 : ℝ)| : ℝ) : ℂ) else 0) = 1; simp)
      have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∑ b, (c' b : ℂ) * (s t).1 b = 0 := by
        have h3 := hs.tendsto 0
        rw [hs0] at h3
        filter_upwards [h3.eventually (hd b)] with t ht
        rw [← hc', ht, sub_self]
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h2
      have e1 := hb (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
      have e0 := hb (y := 0) (by simpa using hε)
      have e2 : ∀ t, ∑ b, (c' b : ℂ) * (s t).1 b = ∑ b, (c' b : ℂ) + c' k * ((|t| : ℝ) : ℂ) := fun t => by
        show ∑ b, (c' b : ℂ) * (1 + (if b = k then ((|t| : ℝ) : ℂ) else 0)) = _
        simp [mul_add, Finset.sum_add_distrib]
      rw [e2] at e0 e1
      rw [abs_zero, Complex.ofReal_zero, mul_zero, add_zero] at e0
      rw [e0, zero_add] at e1
      have e3 := (mul_eq_zero.1 e1).resolve_right (Complex.ofReal_ne_zero.2 (abs_pos.2 (by positivity)).ne')
      exact_mod_cast e3
    intro w
    have h4 := hc' w
    have h5 : ∑ a, (c' a : ℂ) * w.1 a = 0 := Finset.sum_eq_zero fun k _ => by rw [h1 k]; simp
    exact sub_eq_zero.1 (h4.trans h5)
  refine ⟨c, d, fun z hz' => ?_⟩
  obtain ⟨w, rfl, hw⟩ := hz z hz'
  exact ⟨fun i => (hc i w).trans (Finset.sum_congr rfl fun b _ => by rw [hw]), fun b => by rw [hw]; exact k2 b w⟩

include hM hst hm2 in
/-- a point of the closed cone over `A` is in the star of `A` and has real coordinates there -/
theorem star_real {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) {lam : Cl → ℝ} (hl : ∀ a, 0 ≤ lam a) {z : V × V} (hz : z = ∑ a ∈ A, lam a • rv χ m false a) :
    z ∈ Stc χ st m A ∧ ∀ a ∈ A, (QU χ st m A z a).im = 0 := by
  have hm : 1 ≤ m := by omega
  obtain ⟨h1, h2⟩ := SETCMP.cone_crd hM χ hm2 hst hA hl
  rw [← hz] at h1 h2
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  refine ⟨?_, fun a _ => by unfold QU; rw [h1]; simp⟩
  rw [Stc_eq hM χ hm2 hst]
  refine ⟨A, (MP hM χ hm2 hst).self hAF, fun i hi => ?_, fun i _ => congrFun h1 i⟩
  have h := (MP hM χ hm2 hst).uni ((MP hM χ hm2 hst).self hAF) (fun i => if i ∈ A then lam i else 0) (fun _ => 0) (fun i => by split_ifs; exacts [hl i, le_rfl]) (fun _ => le_rfl)
    (fun i hi => ite_eq_right hi) (fun _ _ => rfl) z (by
      rw [Finset.sum_eq_zero (s := A) (f := fun b => (0 : ℝ) • (MP hM χ hm2 hst).r2 b) fun b _ => zero_smul _ _, add_zero, hz]
      exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]; rfl)
  exact (congrFun h.1 i).trans (ite_eq_right hi)

include hM hst hm2 in
/-- **step (f)**: `K` is the set of the `x ≠ 0` with a real value of `q` -/
theorem cone_new (he : Even m) {Φ' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') {Q : (B → ℂ) → B → ℂ} (hQ : EVEN.IsQ cs χ m Q) (z : B → ℂ) :
    z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ i, (Q z i).im = 0 := by
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  have h1 : vcH cs e ∈ SETCMP.KC cs χ st m Φ' ↔ vcH cs e ≠ 0 ∧ Φ' e ∈ SETCMP.Cone1 cs χ st m :=
    and_congr Iff.rfl ⟨by rintro ⟨e', h, h'⟩; rwa [← vc_inj cs h'], fun h => ⟨e, h, rfl⟩⟩
  rw [h1]
  refine and_congr Iff.rfl ?_
  obtain ⟨u, hu⟩ := (toVC cs).surjective (Φ' e)
  have he' : Φ'.symm (toVC cs u) = e := by rw [hu, Φ'.symm_apply_apply]
  rw [← hu]
  have h2 := SETCMP.cone_iff hM χ hm2 hst (toVC cs u)
  rw [LinearEquiv.symm_apply_apply] at h2
  constructor
  · rintro ⟨A, hA, lam, hl, h⟩
    obtain ⟨c, d, hcd⟩ := star_linear χ hM hm2 hst he hP hQ hA
    -- the coordinates of a point of the closed cone are real
    have huA : u ∈ Stc χ st m A ∧ ∀ a ∈ A, (QU χ st m A u a).im = 0 := star_real χ hM hm2 hst hA hl ((toVC cs).injective h)
    intro i
    have h4 := (hcd u huA.1).1 i
    rw [he'] at h4
    show (Q (vc cs e) i).im = 0
    rw [h4, Complex.im_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [Complex.im_ofReal_mul, huA.2 a a.2, mul_zero]
  · intro h
    obtain ⟨A, hA, hz⟩ := GLU.Stc_cover hM χ hm2 hst u
    obtain ⟨c, d, hcd⟩ := star_linear χ hM hm2 hst he hP hQ hA
    refine h2.2 fun b => congrFun (EXTENDM.phi_zero χ hM hm2 hst hz fun a ha => ?_) b
    have h4 := (hcd u hz).2 ⟨a, ha⟩
    rw [he'] at h4
    rw [h4, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [Complex.im_ofReal_mul]; exact mul_eq_zero_of_right _ (h i)
end Cone
end MilnorFibres.EvenPeriodCone
#print axioms MilnorFibres.EvenPeriodCone.cone_new
