/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.TurnSmul
public import Library.MilnorSteps.QuoHty
public import Library.MilnorTools.ConeDense
public import Library.MilnorSteps.SimpleRR

@[expose] public section

/-!
# The coordinate at a vertex, with the same functions `p_l` for the group and the components

HAND PROOF. (1) `WF` lists the properties of the functions `p_l`: flat on the tube, positive on the chamber, zero on the walls, and the rule for the half turns. (2) `edge_of`: an edge basis `q_l` has the same zeros, so `p_l = b_l q_l`; both are real and positive at a real point of the chamber, so `b_l > 0`. (3) `edge_turn`: the rule for the half turns of the `p_l` gives that of the `q_l`, with numbers that contain the quotients `b_j / b_k`. (4) `scale_const`: compare the numbers of the half turns for the group and for a component of the group of the vertex. The number at two neighbours in the diagram is not 0, so the
product of the scales is the same at two neighbours. The component is connected, so it is constant. (5) `coord_tube`: the coordinate at `ω_i` exists for the edge bases with a factor `ρ_l` for each `l`. By (4) all the factors on one component come from one number, and by homogeneity a dilation of the component space removes it. So `p_l = p'_l ∘ P_c` near `ω_i` on the tube. (6) `p_inj`: the `p_l` are local coordinates on the tube, by the inverse function theorem. (7) `p_cj`, `coord_real`: the `p_l` are compatible with the complex conjugation. So for a real point `y` in the chamber near `ω_i` the point `P(y)` and its
conjugate have the same values `p'_l`. By (6), applied near one point and after a dilation, `P(y)` is real there, and by the identity theorem for real analytic functions `P(y)` is real for all real `y` near `ω_i`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open SOLM (IsSolm)

open BOUNDM (BVm)

open HREALM (IsTurnm)

open ORTHM (IsEdgeBasism)

open CLSOL (RR)

open FUSSLINK (em pcs pchi Comps)

open OBEDGE (tube re2c cCh oCh prR pr_re2c)

open ODDPLAN (uS)

open Z3Wall (Tq)

open VEDGE (IsLoc Dat Sec)

attribute [local instance] FUSSLINK.setFin

/-- the properties of the functions `p_l` of `lem:wall` that are used at a vertex: solutions on the tube, positive on `C`, zero on the walls, the scaling (eq:mono) -/
structure WF {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p : B → (B → ℂ) → ℂ) : Prop where
  bv : ∀ l, BVm cs χ m (tube M) (p l)
  pos : ∀ l, ∀ y ∈ oCh M, (p l (re2c y)).im = 0 ∧ 0 < (p l (re2c y)).re
  zero : ∀ l, ∀ z ∈ closure (tube M), pr M (simpleRoot l) z = 0 → p l z = 0
  turn : ∀ j k, IsTurnm cs χ m 1 j (fun z => uS χ m k * p k z) (Tq χ m (fun k z => uS χ m k * p k z) j k)

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem PNorm.wf {u : (B →₀ ℝ) × (B →₀ ℝ) → B → ℂ} {p : B → (B → ℂ) → ℂ} (h : PNorm cs χ m u p) : WF cs χ m p := ⟨h.bv, h.pos, h.zero, h.turn⟩

theorem cv_re2c (v : B →₀ ℝ) : cv v = re2c (v : B → ℝ) := rfl

theorem och_ne (cs : CoxeterSystem M W) (hM : IsIrreducible M) : ∃ y : B → ℝ, y ∈ oCh M := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  refine ⟨(∑ l, ω l : B →₀ ℝ), fun j => ?_⟩
  have h : (prR M (simpleRoot j) (∑ l, ω l : B →₀ ℝ) : ℂ) = 1 := by
    rw [← pr_re2c, ← cv_re2c, CLHREAL.pr_cv, map_sum, Complex.ofReal_sum]
    have h2 : ∀ i, ((F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) : ℝ) : ℂ) = if j = i then 1 else 0 := fun i => by
      rw [← CLHREAL.pr_cv]; exact VEDGE.om_val hω j
    rw [Finset.sum_congr rfl fun i _ => h2 i]; simp
  have h' : prR M (simpleRoot j) (∑ l, ω l : B →₀ ℝ) = 1 := by exact_mod_cast h
  rw [h']; exact one_pos

theorem us_ne (l : B) : uS χ m l ≠ 0 := by unfold uS; split_ifs; exacts [pow_ne_zero _ Complex.I_ne_zero, one_ne_zero]

/-- `p_l` is a positive multiple of the function `q_l` of an edge basis; `q_l` is real on the real points -/
theorem edge_of (hM : IsIrreducible M) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (h : WF cs χ m p) :
    ∃ (q : B → (B → ℂ) → ℂ) (b : B → ℝ), IsEdgeBasism cs χ m ω q ∧ (∀ l, 0 < b l) ∧ (∀ l, ∀ z ∈ closure (tube M), p l z = b l * q l z) ∧ (∀ z ∈ tube M, (fderiv ℂ (fun y i => q i y) z).IsInvertible) ∧
      ∀ l, ∀ z ∈ closure (tube M), q l (CLBOUND.CJ B z) = (starRingEnd ℂ) (q l z) := by
  obtain ⟨q, q1, q2, -, q4, q5, q6, q7, q8⟩ := (BOUNDM.unitProof_BOUNDM B W M cs hM χ m hm).2.2.2.2.2 ω hω
  obtain ⟨y, hy⟩ := och_ne cs hM
  have hyt : re2c y ∈ tube M := OBEDGE.re2c_tube.2 hy
  have hyc := subset_closure hyt
  have hcj : ∀ l, (q l (re2c y)).im = 0 := fun l => by
    have h1 := q5 l (re2c y) hyc
    have h2 : (fun i => (starRingEnd ℂ) (re2c y i)) = re2c y := by funext i; simp [re2c]
    rw [h2] at h1
    exact Complex.conj_eq_iff_im.1 h1.symm
  have e : ∀ l, ∀ z ∈ closure (tube M), p l z = p l (cv (ω l)) * q l z := fun l => q8 l (p l) (h.bv l) fun x hx hx0 => h.zero l _ (CLBOUND.re2c_cl cs χ hM hx) (by rw [pr_re2c, hx0, Complex.ofReal_zero])
  have hb : ∀ l, ∃ b : ℝ, 0 < b ∧ p l (cv (ω l)) = b := fun l => by
    have h1 := e l _ hyc
    obtain ⟨h2, h3⟩ := h.pos l y hy
    have h4 := q6 l y (fun j => (hy j).le) (hy l).ne'
    have e1 : p l (re2c y) = ((p l (re2c y)).re : ℂ) := Complex.ext rfl (by simp [h2])
    have e2 : q l (re2c y) = ((q l (re2c y)).re : ℂ) := Complex.ext rfl (by simp [hcj l])
    refine ⟨(p l (re2c y)).re / (q l (re2c y)).re, div_pos h3 h4, ?_⟩
    have h5 : ((q l (re2c y)).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h4.ne'
    rw [Complex.ofReal_div, eq_div_iff h5, ← e1, ← e2]; exact h1.symm
  choose b b1 b2 using hb
  exact ⟨q, b, ⟨q1, q2⟩, b1, fun l z hz => by rw [e l z hz, b2], q4, q5⟩

/-- the half turns of the edge basis -/
theorem edge_turn {q p : B → (B → ℂ) → ℂ} {b : B → ℝ} (hb : ∀ l, 0 < b l) (e : ∀ l, ∀ z ∈ closure (tube M), p l z = b l * q l z) (h : WF cs χ m p) {j k : B} (hjk : k ≠ j) :
    IsTurnm cs χ m 1 j (q k) fun z => q k z + ((uS χ m k)⁻¹ * (b k : ℂ)⁻¹ * ((if χ.colour j = true then 1 else (-1) ^ m) * (Z3Wall.Gam M j k : ℂ)) * uS χ m j * b j) * q j z := by
  have h1 := turn_smul χ (h.turn j k) ((uS χ m k)⁻¹ * (b k : ℂ)⁻¹)
  have hu := us_ne (χ := χ) (m := m) k
  have hbk : (b k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hb k).ne'
  obtain ⟨F, f1, f2, f3⟩ := h1
  refine ⟨F, f1, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · rw [f2 z hz hz']; show _ * (uS χ m k * p k z) = _; rw [e k z (subset_closure hz)]; field_simp
  · rw [← f3 z hz hz']
    show _ = _ * Tq χ m _ j k z
    unfold Tq
    rw [ite_eq_right hjk]
    dsimp only
    rw [e k z (subset_closure hz), e j z (subset_closure hz)]; field_simp

/-- the image of the numbers of the half turns: `ρ_l` times the scales is constant on a component -/
theorem scale_const {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {p q : B → (B → ℂ) → ℂ} {b : B → ℝ} (hb : ∀ l, 0 < b l) (e : ∀ l, ∀ z ∈ closure (tube M), p l z = b l * q l z) (h : WF cs χ m p)
    (c : Fin r) {p' q' : P c → (P c → ℂ) → ℂ} {b' : P c → ℝ} (hb' : ∀ l, 0 < b' l) (e' : ∀ l, ∀ z ∈ closure (tube (F13.restrictMatrix M (P c))), p' l z = b' l * q' l z) (h' : WF (pcs cs (P c)) (pchi χ (P c)) m p')
    {ρ : P c → ℝ} (hρ : ∀ l, 0 < ρ l) (hn : ∀ (i l : P c) (a a' : ℂ), IsTurnm cs χ m 1 i.1 (q l.1) (fun z => q l.1 z + a * q i.1 z) → IsTurnm (pcs cs (P c)) (pchi χ (P c)) m 1 i (q' l) (fun z => q' l z + a' * q' i z) → (ρ i : ℂ) * a = ρ l * a')
    (k l : P c) : b k.1 * ρ k / b' k = b l.1 * ρ l / b' l := by
  refine VEDGE.con_const (hP.irr c) (fun i : P c => b i.1 * ρ i / b' i) (fun i l n1 n2 => ?_) k l
  have n1' : l.1 ≠ i.1 := fun h => n1 (Subtype.ext h.symm)
  have h1 := hn i l _ _ (edge_turn hb e h n1') (edge_turn hb' e' h' (Ne.symm n1))
  have hG : (Z3Wall.Gam M i.1 l.1 : ℂ) ≠ 0 := by
    have hc : Real.cos (Real.pi / M i.1 l.1) ≠ 0 := by
      have := CXV.gf_adj cs (Ne.symm n1') n2
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot] at this
      exact neg_ne_zero.1 this
    exact Complex.ofReal_ne_zero.2 (mul_ne_zero two_ne_zero hc)
  have g1 : Z3Wall.Gam (F13.restrictMatrix M (P c)) i l = Z3Wall.Gam M i.1 l.1 := rfl
  have g2 : (pchi χ (P c)).colour i = χ.colour i.1 := rfl
  have g3 : ∀ l : P c, uS (pchi χ (P c)) m l = uS χ m l.1 := fun l => rfl
  rw [g1, g2, g3, g3] at h1
  set E : ℂ := if χ.colour i.1 = true then 1 else (-1) ^ m with hE
  have hE0 : E ≠ 0 := by rw [hE]; split_ifs; exacts [one_ne_zero, pow_ne_zero _ (by norm_num)]
  have u1 := us_ne (χ := χ) (m := m) i.1
  have u2 := us_ne (χ := χ) (m := m) l.1
  have b1 : ∀ l, (b l : ℂ) ≠ 0 := fun l => Complex.ofReal_ne_zero.2 (hb l).ne'
  have b2 : ∀ l, (b' l : ℂ) ≠ 0 := fun l => Complex.ofReal_ne_zero.2 (hb' l).ne'
  have b3 := b1 i.1; have b4 := b1 l.1; have b5 := b2 i; have b6 := b2 l
  have h2 : ((b i.1 * ρ i / b' i : ℝ) : ℂ) = ((b l.1 * ρ l / b' l : ℝ) : ℂ) := by
    push_cast
    rw [div_eq_div_iff b5 b6]
    have h3 : (uS χ m i.1 * (uS χ m l.1)⁻¹ * E * (Z3Wall.Gam M i.1 l.1 : ℂ)) * ((ρ i : ℂ) * b i.1 * b' l) = (uS χ m i.1 * (uS χ m l.1)⁻¹ * E * (Z3Wall.Gam M i.1 l.1 : ℂ)) * ((ρ l : ℂ) * b' i * b l.1) := by
      have h4 := congrArg (· * ((b l.1 : ℂ) * b' l)) h1
      have c1 : (b l.1 : ℂ)⁻¹ * b l.1 = 1 := inv_mul_cancel₀ b4
      have c2 : (b' l : ℂ)⁻¹ * b' l = 1 := inv_mul_cancel₀ b6
      linear_combination h4 - ((ρ i : ℂ) * (uS χ m l.1)⁻¹ * E * (Z3Wall.Gam M i.1 l.1 : ℂ) * uS χ m i.1 * b i.1 * b' l) * c1 + ((ρ l : ℂ) * (uS χ m l.1)⁻¹ * E * (Z3Wall.Gam M i.1 l.1 : ℂ) * uS χ m i.1 * b' i * b l.1) * c2
    have h5 := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero u1 (inv_ne_zero u2)) hE0) hG) h3
    linear_combination h5
  exact_mod_cast h2

/-- **the coordinate `P` at `ω_i`, scaled as in (eq:qP)**: `p_l = p'_l ∘ P_c` near `ω_i` on the tube, and `P_c(x)` is in the tube of the component -/
theorem coord_tube (hM : IsIrreducible M) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {p : B → (B → ℂ) → ℂ} (h : WF cs χ m p)
    {p' : ∀ c, P c → (P c → ℂ) → ℂ} (h' : ∀ c, WF (pcs cs (P c)) (pchi χ (P c)) m (p' c)) :
    ∃ (P0 : ∀ c, (B → ℂ) → P c → ℂ) (t : Fin r → ℝ), (∀ c, IsLoc cs χ m (P c) (cv (ω i)) (t c) (P0 c)) ∧
      ∀ k : ℝ, ∀ᶠ x in 𝓝 (cv (ω i)), x ∈ Sec M i k → x ∈ tube M ∧ ∀ c, P0 c x ∈ tube (F13.restrictMatrix M (P c)) ∧ ∀ l : P c, p l.1 x = p' c l (P0 c x) := by
  obtain ⟨q, b, q1, q2, q3, -, -⟩ := edge_of hM hm hω h
  choose ω' hω' using fun c => F9.Glue.exists_isFundamentalWeights (pcs cs (P c))
  choose q' b' r1 r2 r3 r4 r5 using fun c => edge_of (hP.irr c) hm (hω' c) (h' c)
  obtain ⟨p₁, T⟩ := (VEDGE.unitProof_DAT B W M cs χ m i hM hm).2 r P ω q ω' q' hP hω q1 hω' r1
  obtain ⟨ρ, h1, h2, h3⟩ := VEDGE.unitProof_S3 B W M cs χ m i r P ω q ω' q' _ p₁ T
  have all := fun c => scale_const hP q2 q3 h c (r2 c) (r3 c) (h' c) (h1 c) (h3 c)
  let κ : Fin r → ℝ := fun c => ((m : ℝ) * (pchi χ (P c)).order + 2) / 2
  have hκ : ∀ c, 0 < κ c := fun c => by show 0 < ((m : ℝ) * (pchi χ (P c)).order + 2) / 2; positivity
  let l₀ : ∀ c, P c := fun c => (hP.irr c).1.some
  let lam : Fin r → ℝ := fun c => b (l₀ c).1 * ρ c (l₀ c) / b' c (l₀ c)
  have hlam : ∀ c, 0 < lam c := fun c => div_pos (mul_pos (q2 _) (h1 _ _)) (r2 _ _)
  refine ⟨fun c x => (Real.exp (Real.log (lam c) / κ c) : ℂ) • p₁ c x, fun c => Real.exp (Real.log (lam c) / κ c) * 1, fun c => (T.loc c).smul (Real.exp_pos _), fun k => ?_⟩
  filter_upwards [h2 k] with x hx hS
  obtain ⟨a1, a2⟩ := hx hS
  refine ⟨a1, fun c => ?_⟩
  obtain ⟨b1, b2⟩ := a2 c
  have b3 := VEDGE.tube_smul b1 (Real.exp_pos (Real.log (lam c) / κ c))
  refine ⟨b3, fun l => ?_⟩
  have h5 := VEDGE.hom_real (cs := pcs cs (P c)) (χ := pchi χ (P c)) (m := m) (f := q' c l) (w := p₁ c x) (fun r hr => ((r1 c).1 l).1 _ (VEDGE.tube_smul b1 hr)) (Real.exp_pos (Real.log (lam c) / κ c))
  have h6 : ((m : ℝ) * (pchi χ (P c)).order + 2) / 2 * (Real.log (lam c) / κ c) = Real.log (lam c) := mul_div_cancel₀ _ (hκ c).ne'
  rw [Real.log_exp, h6, Real.exp_log (hlam c)] at h5
  rw [q3 _ _ (subset_closure a1), r3 c l _ (subset_closure b3), h5, b2 l]
  have h7 : b l.1 * ρ c l = b' c l * lam c := by
    rw [show lam c = b l.1 * ρ c l / b' c l from all c _ _]; field_simp [(r2 c l).ne']
  have h8 : (b l.1 : ℂ) * ρ c l = b' c l * (lam c : ℂ) := by exact_mod_cast h7
  rw [← mul_assoc, ← mul_assoc, h8]

/-- the functions `p'` are jointly injective near a point of the tube -/
theorem p_inj (hM : IsIrreducible M) (hm : 1 ≤ m) {p : B → (B → ℂ) → ℂ} (h : WF cs χ m p) {v : B → ℂ} (hv : v ∈ tube M) : ∃ N ∈ 𝓝 v, ∀ x ∈ N, ∀ y ∈ N, (∀ l, p l x = p l y) → x = y := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨q, b, q1, q2, q3, q4, -⟩ := edge_of hM hm hω h
  have ha : AnalyticAt ℂ (fun y i => q i y) v := AnalyticAt.pi fun i => ((q1.1 i).1 v hv).1
  obtain ⟨E, hE⟩ := q4 v hv
  have h1 : HasStrictFDerivAt (fun y i => q i y) (E : (B → ℂ) →L[ℂ] (B → ℂ)) v := by rw [hE]; exact ha.hasStrictFDerivAt
  have h2 := (h1.toOpenPartialHomeomorph _).injOn
  refine ⟨(h1.toOpenPartialHomeomorph _).source ∩ tube M, Filter.inter_mem ((h1.toOpenPartialHomeomorph _).open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source) (OBEDGE.isOpen_tube.mem_nhds hv), fun x hx y hy hxy => h2 hx.1 hy.1 ?_⟩
  show (fun i => q i x) = fun i => q i y
  funext i
  have k := hxy i
  rw [q3 i x (subset_closure hx.2), q3 i y (subset_closure hy.2)] at k
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (q2 i).ne') k

theorem p_cj (hM : IsIrreducible M) (hm : 1 ≤ m) {p : B → (B → ℂ) → ℂ} (h : WF cs χ m p) (l : B) {v : B → ℂ} (hv : v ∈ tube M) : p l (CLBOUND.CJ B v) = (starRingEnd ℂ) (p l v) := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨q, b, q1, q2, q3, q4, q5⟩ := edge_of hM hm hω h
  rw [q3 l _ (subset_closure (CLBOUND.CJ_tube hv)), q3 l _ (subset_closure hv), q5 l _ (subset_closure hv), map_mul, Complex.conj_ofReal]

theorem p_hom {p : B → (B → ℂ) → ℂ} (h : WF cs χ m p) (l : B) {v : B → ℂ} (hv : v ∈ tube M) {s : ℝ} (hs : 0 < s) : p l ((s : ℂ) • v) = ((Real.exp ((((m : ℝ) * χ.order + 2) / 2) * Real.log s) : ℝ) : ℂ) * p l v :=
  VEDGE.hom_real (cs := cs) (χ := χ) (m := m) (f := p l) (w := v) (fun r hr => (h.bv l).1 _ (VEDGE.tube_smul hv hr)) hs

/-- **`P` carries the real points of the tube near `ω_i` to real points** -/
theorem coord_real (hM : IsIrreducible M) (hm : 1 ≤ m) {K : Set B} (hK : IsIrreducible (F13.restrictMatrix M K)) {i : B} {yi : B → ℝ} (hyi : ∀ l, 0 ≤ prR M (simpleRoot l) yi) {t : ℝ} {Q : (B → ℂ) → K → ℂ} (L : IsLoc cs χ m K (re2c yi) t Q)
    {p : B → (B → ℂ) → ℂ} (h : WF cs χ m p) {p' : K → (K → ℂ) → ℂ} (h' : WF (pcs cs K) (pchi χ K) m p')
    (hE : ∀ᶠ x in 𝓝 (re2c yi), x ∈ Sec M i 1 → Q x ∈ tube (F13.restrictMatrix M K) ∧ ∀ l : K, p l.1 x = p' l (Q x)) :
    ∀ᶠ y in 𝓝 yi, CLBOUND.CJ K (Q (re2c y)) = Q (re2c y) := by
  obtain ⟨y1, hy1⟩ := och_ne cs hM
  let reL : (B → ℝ) →L[ℝ] (B → ℂ) := ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have hre : ∀ y, reL y = re2c y := fun y => rfl
  have rc : Continuous (re2c : (B → ℝ) → B → ℂ) := reL.continuous
  have hsec : ∀ y ∈ oCh M, re2c y ∈ Sec M i 1 := fun y hy j _ => by
    rw [pr_re2c, Complex.ofReal_re, Complex.ofReal_im, abs_zero]; exact ⟨hy j, by have := hy j; linarith⟩
  set v1 : K → ℂ := (t : ℂ) • CXV.prL cs K (re2c y1) with hv1
  have hv1p : ∀ k : K, pr (F13.restrictMatrix M K) (simpleRoot k) v1 = ((t * prR M (simpleRoot k.1) y1 : ℝ) : ℂ) := fun k => by
    rw [hv1, map_smul, smul_eq_mul, CXV.prL_spec cs K k, pr_re2c]; push_cast; ring
  have hv1t : v1 ∈ tube (F13.restrictMatrix M K) := fun k => by rw [hv1p, Complex.ofReal_re]; exact mul_pos L.pos (hy1 _)
  have hv1c : CLBOUND.CJ K v1 = v1 := by
    have : CLBOUND.CJ K v1 - v1 = 0 := CXV.nondeg (pcs cs K) fun k => by
      rw [map_sub, CLBOUND.pr_conj, hv1p, Complex.conj_ofReal, sub_self]
    exact sub_eq_zero.1 this
  obtain ⟨N, hN, hinj⟩ := p_inj hK hm h' hv1t
  have cc : Continuous (CLBOUND.CJ K) := continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)
  have hN2 : N ∩ CLBOUND.CJ K ⁻¹' N ∈ 𝓝 v1 := Filter.inter_mem hN (cc.continuousAt.preimage_mem_nhds (by rw [hv1c]; exact hN))
  have an : ∀ k, AnalyticAt ℝ (fun y => (Q (re2c y) k).im) yi := fun k => by
    have a1 : AnalyticAt ℝ (fun x => Q x k) (reL yi) := (analyticAt_pi_iff.1 (show AnalyticAt ℂ Q (reL yi) from L.an) k).restrictScalars
    exact (Complex.imCLM.analyticAt _).comp (a1.comp (reL.analyticAt yi))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun k => (an k).eventually_analyticAt)
  have hd : HasDerivAt (fun s : ℝ => Q (re2c (yi + s • y1))) v1 0 := by
    have h4 : HasFDerivAt Q (((t : ℂ) • CXV.prL cs K).restrictScalars ℝ) (re2c (yi + (0 : ℝ) • y1)) := by rw [zero_smul, add_zero]; exact L.der.restrictScalars ℝ
    have h5 : HasDerivAt (fun s : ℝ => re2c (yi + s • y1)) (re2c y1) 0 := by
      have h6 : HasDerivAt (fun s : ℝ => yi + s • y1) ((1 : ℝ) • y1) 0 := ((hasDerivAt_id (0 : ℝ)).smul_const y1).const_add yi
      rw [one_smul] at h6
      exact reL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h6
    exact h4.comp_hasDerivAt (0 : ℝ) h5
  have hlim : Tendsto (fun s : ℝ => s⁻¹ • Q (re2c (yi + s • y1))) (𝓝[>] 0) (𝓝 v1) := by
    have := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
    simp only [zero_add, zero_smul, add_zero, L.zero, sub_zero] at this
    exact this
  have hys : Tendsto (fun s : ℝ => yi + s • y1) (𝓝[>] 0) (𝓝 yi) := by
    have : Continuous fun s : ℝ => yi + s • y1 := by fun_prop
    have := this.tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hE2 := (rc.continuousAt (x := yi)).eventually (hE.and L.an.eventually_analyticAt).eventually_nhds
  obtain ⟨s, ⟨⟨s1, s2⟩, s3⟩, s0⟩ := (((hlim.eventually (eventually_mem_nhds_iff.2 hN2)).and (hys.eventually (Metric.ball_mem_nhds yi hr))).and (hys.eventually hE2) |>.and self_mem_nhdsWithin).exists
  have s0' : 0 < s := s0
  have ho : yi + s • y1 ∈ oCh M := fun l => by
    rw [map_add, map_smul, smul_eq_mul]; exact add_pos_of_nonneg_of_pos (hyi l) (mul_pos s0' (hy1 l))
  have hoO : IsOpen (oCh M) := by
    have : oCh M = ⋂ j, {x | 0 < prR M (simpleRoot j) x} := by ext; simp [oCh]
    rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (prR M (simpleRoot j)).continuous
  have ca : ContinuousAt (fun y => s⁻¹ • Q (re2c y)) (yi + s • y1) := by
    have cq : ContinuousAt (fun y => Q (re2c y)) (yi + s • y1) := ContinuousAt.comp (g := Q) s3.self_of_nhds.2.continuousAt rc.continuousAt
    exact cq.const_smul s⁻¹
  have near : ∀ᶠ y in 𝓝 (yi + s • y1), CLBOUND.CJ K (Q (re2c y)) = Q (re2c y) := by
    filter_upwards [rc.continuousAt.eventually s3, hoO.mem_nhds ho, ca.preimage_mem_nhds s1] with y y1' y2 y3
    obtain ⟨e1, e2⟩ := y1'.1 (hsec y y2)
    set w := Q (re2c y) with hw
    have hsi : 0 < s⁻¹ := inv_pos.2 s0'
    have e3 : s⁻¹ • w = ((s⁻¹ : ℝ) : ℂ) • w := (Complex.coe_smul _ _).symm
    have hy3 : ((s⁻¹ : ℝ) : ℂ) • w ∈ N ∩ CLBOUND.CJ K ⁻¹' N := by rw [← e3]; exact y3
    have hcs : CLBOUND.CJ K (((s⁻¹ : ℝ) : ℂ) • w) = ((s⁻¹ : ℝ) : ℂ) • CLBOUND.CJ K w := by rw [CLBOUND.CJ_smul, Complex.conj_ofReal]
    have e4 := hinj _ hy3.1 _ hy3.2 fun l => by
      have e5 : (starRingEnd ℂ) (p' l w) = p' l w := by rw [← e2 l]; exact Complex.conj_eq_iff_im.2 (h.pos l.1 y y2).1
      rw [hcs, p_hom h' l e1 hsi, p_hom h' l (CLBOUND.CJ_tube e1) hsi, p_cj hK hm h' l e1, e5]
    rw [hcs] at e4
    exact (smul_right_injective _ (Complex.ofReal_ne_zero.2 hsi.ne') e4).symm
  filter_upwards [Metric.ball_mem_nhds yi hr] with y hy
  funext k
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun y => (Q (re2c y) k).im) (fun y hy => hball y hy k) (convex_ball yi r).isPreconnected s2 (near.mono fun y hy => Complex.conj_eq_iff_im.1 (congrFun hy k)) hy
  exact Complex.conj_eq_iff_im.2 this

end A

end PLZ5
