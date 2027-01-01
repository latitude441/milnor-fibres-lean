/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PfFrame
public import Library.MilnorTools.AlPowSj
public import Library.MilnorTools.FrameNhds
public import Library.MilnorTools.CommZero

@[expose] public section

/-!
# Lifts of the edge map over the open tubes, `m` odd

HAND PROOF of `unitProof_BASEM`. `W` is finite and irreducible with at least two simple reflections, and `m` is odd. For positive numbers `v_j` and `|Im σ| < (m+1)π/2`, let the family have the coordinates `v_j` at the black nodes and `e^σ v_j` at the white nodes. The theorem gives a lift `x(v, σ)` of this family into the regular points, which at real `σ` is the point of the open chamber with these values. It also gives, for `k = 0, ..., m`, one lift of the identity on the whole open tube of the angle `σ_k = iπ(k - m/2)`, which agrees with `x` for `|Im(σ - σ_k)| < π/2`.
1. (`cm_ex`) The real form, the flow `Φ` of the frames and the inverse of the edge map on the chamber are imported. Put `λ(σ) = i^m e^σ`. As `m` is odd, `λ` is not real at real `σ` (`lm_real`), and `Im λ` is zero in the strip only for `|Im σ| ≤ mπ/2` (`lm_zero`).
2. Imported theorems give the lift for `Re σ` very negative and very positive. The local lifts agree at real points and glue (`end_glue`).
3. Where `Im λ ≠ 0`, define `F(v, σ) = Φ^μ x(v, σ+t)` with `μ` such that the edge value is correct. This does not depend on `t` (`tr_ind`), so it continues the lift of each end.
4. For one good vector `v₀` a lift over the whole strip exists (`slice_ex`, imported). Both ends agree with it at `v₀`, so they define the same `F` (`Fe_two`).
5. (`joined`) So a lift is given outside a compact set of `σ`, for `v` near each point. The joining theorem `join3m`, which is imported, extends it from `v₀` to all `v`. At real `σ` it is the point of the chamber (`joined_at`).
6. (`tube_lift`, `facet_ex`) After a multiplication of the coordinates by `1` and `e^(-σ_k)` the frame at `σ_k` is real. A lift extends along the segments from real points to the full tube.
7. (`atp_uniq`, `facet_uniq`) Two lifts on a connected set that have the same frame at one point are equal. This gives the uniqueness and the agreement with `x`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace BASEM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open ORTHM (IsEdgeBasism IsFramem)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The family of values `P(v, σ) ∈ ℂ^n` of the edge basis: `v_j` at the black nodes, `e^σ v_j` at the white nodes; `v ∈ ℝ^n`, `σ ∈ ℂ`. -/
noncomputable def Fam {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : (B → ℝ) × ℂ) : B → ℂ := fun j => if χ.colour j = true then (a.1 j : ℂ) else Complex.exp a.2 * (a.1 j : ℂ)

/-- The open strip `|Im σ| < (m+1)π/2`. -/
def Strip (m : ℕ) : Set ℂ := {s | |s.im| < (m + 1) * Real.pi / 2}

/-- The open orthant `(0, ∞)^n`. -/
def Orth (B : Type) : Set (B → ℝ) := {v | ∀ j, 0 < v j}

/-- `x` is a LIFT of the family `q` of points of `ℂ^n` over the set `S` of parameters, at the level `m`: `x` is a continuous map of `S` into the regular points of `V_ℂ`, and near each parameter of `S` there is ONE frame `g` (`n` solutions of level `m` with an invertible derivative) with `g(x(a)) = q(a)`. -/
def IsLiftOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) {P : Type*} [TopologicalSpace P] (q : P → B → ℂ) (S : Set P) (x : P → Reg cs) : Prop :=
  ContinuousOn x S ∧ ∀ a ∈ S, ∃ g, IsFramem cs χ m g (x a) ∧ ∀ᶠ a' in 𝓝 a, g (vc cs (x a').1) = q a'

/-- `e` is the point of the open chamber `C ⊆ V` at which the edge basis `p` has the values `P(v, s)`; `s` is real. -/
def IsChamberPt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (v : B → ℝ) (s : ℝ) (e : Reg cs) : Prop :=
  ∃ y ∈ OBEDGE.oCh M, vc cs e.1 = OBEDGE.re2c y ∧ ∀ j, p j (OBEDGE.re2c y) = Fam χ (v, (s : ℂ)) j

/-- The centre `σ_k = iπ(k - m/2)` of the facet number `k`, `k = 0, …, m`. -/
noncomputable def centre (m k : ℕ) : ℂ := ((((k : ℝ) - (m : ℝ) / 2) * Real.pi : ℝ) : ℂ) * Complex.I

/-- The FULL OPEN TUBE `U_k` of the facet number `k` of the base region: `Re w_j > 0` at the black nodes, `Re (e^(-σ_k) w_j) > 0` at the white nodes; no condition on the imaginary parts. -/
def FacetTube {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m k : ℕ) : Set (B → ℂ) := {w | ∀ j, 0 < ((if χ.colour j = true then 1 else Complex.exp (-centre m k)) * w j).re}

end Def

/-- **THE BASE REGION AT EVERY ODD LEVEL.** `W` is a finite irreducible Coxeter group with at least two simple reflections, `χ` a two-colouring, `m` an odd number, `p` the edge basis of level `m` (`p_j(ω_i) = δ_ij`).
(0) An edge basis exists.
(1) There is a lift `x` of the family `P(v, σ)` over `(0,∞)^n × {|Im σ| < (m+1)π/2}` into the regular points, equal to the point of the open chamber with the values `P(v, s)` at each real `σ = s`; and it is the only lift that is this point of the chamber at `σ = 0`.
(2) For each `k = 0, …, m` there is a lift `F_k` of the identity `w ↦ w` over the full open tube `U_k` (so `F_k` is locally the inverse of a frame of solutions) with `F_k(P(v, σ)) = x(v, σ)` for all `v > 0` and `|Im (σ - σ_k)| < π/2`; and it is the only lift over `U_k` with this property at `σ = σ_k`. -/
def UNIT_BASEM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), Odd m →
    (∃ ω p, F8.IsFundamentalWeights M ω ∧ IsEdgeBasism cs χ m ω p) ∧
    ∀ ω : B → B →₀ ℝ, F8.IsFundamentalWeights M ω → ∀ p, IsEdgeBasism cs χ m ω p → ∃ x : (B → ℝ) × ℂ → Reg cs,
      (IsLiftOn cs χ m (Fam χ) (Orth B ×ˢ Strip m) x ∧ (∀ v ∈ Orth B, ∀ s : ℝ, IsChamberPt cs χ p v s (x (v, (s : ℂ)))) ∧
        ∀ x', IsLiftOn cs χ m (Fam χ) (Orth B ×ˢ Strip m) x' → (∀ v ∈ Orth B, IsChamberPt cs χ p v 0 (x' (v, 0))) → ∀ a ∈ Orth B ×ˢ Strip m, x' a = x a) ∧
      ∀ k ≤ m, ∃ F : (B → ℂ) → Reg cs, IsLiftOn cs χ m (fun w => w) (FacetTube χ m k) F ∧ (∀ v ∈ Orth B, ∀ s : ℂ, |(s - centre m k).im| < Real.pi / 2 → F (Fam χ (v, s)) = x (v, s)) ∧
        ∀ F', IsLiftOn cs χ m (fun w => w) (FacetTube χ m k) F' → (∀ v ∈ Orth B, F' (Fam χ (v, centre m k)) = x (v, centre m k)) → ∀ w ∈ FacetTube χ m k, F' w = F w

end BASEM

open Topology Filter Set

namespace BASEM

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open OBEDGE hiding order_ge IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem)

open HREALM (EBm IsRealFormm)

open CLORTH (PP lif lif_vc lif_cont tube_reg)

open ODDREAL (cw)

open CLJOIN (Qb Qb_cont)

open CLBASE (gl Mm Mm_I Mm_Qb aD aN fl fl_I Moves Po Po_open Po_convex re2c_cont ch_tube RH TO RH_open RH_convex RH_ne TO_open TO_convex Qb_one Sp rv_cont sp_qs' re2c_dist rp qs qs_cont qs_one qs_zero qs_real one)

open CLMAXI (rv rv_emb ev_iff)

open RK2M (Sig Sig_open Sig_convex real_Sig)

open JOINM

open ENDSM (Pm AtP)

open SLICEM (pf pf_frame)

section One

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- `λ(σ) = i^m e^σ` -/
noncomputable def lm (m : ℕ) (s : ℂ) : ℂ := Complex.I ^ m * Complex.exp s

theorem lm_ne (s : ℂ) : lm m s ≠ 0 := mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (Complex.exp_ne_zero _)

theorem lm_cont : Continuous (lm m) := continuous_const.mul Complex.continuous_exp

theorem lm_add (s : ℂ) (t : ℝ) : lm m (s + t) = ((Real.exp t : ℝ) : ℂ) * lm m s := by
  unfold lm; rw [Complex.exp_add, Complex.ofReal_exp]; ring

theorem lm_add_im (s : ℂ) (t : ℝ) : (lm m (s + t)).im = Real.exp t * (lm m s).im := by rw [lm_add, Complex.im_ofReal_mul]

theorem lm_add_im_ne {s : ℂ} (h : (lm m s).im ≠ 0) (t : ℝ) : (lm m (s + t)).im ≠ 0 := by rw [lm_add_im]; exact mul_ne_zero (Real.exp_pos t).ne' h

/-- for odd `m` the numbers `λ(x)`, `x` real, are not real -/
theorem lm_real (ho : Odd m) (x : ℝ) : (lm m x).im ≠ 0 := by
  obtain ⟨k, rfl⟩ := ho
  have h1 : Complex.I ^ (2 * k + 1) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by rw [pow_succ, pow_mul, Complex.I_sq]; push_cast; ring
  have h2 : lm (2 * k + 1) x = (((-1 : ℝ) ^ k * Real.exp x : ℝ) : ℂ) * Complex.I := by
    unfold lm; rw [h1, ← Complex.ofReal_exp]; push_cast; ring
  rw [h2, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.exp_pos x).ne'

/-- the zeros of `Im λ` in the strip -/
theorem lm_zero {s : ℂ} (hs : s ∈ Sig m) (h : (lm m s).im = 0) : |s.im| ≤ m * Real.pi / 2 := by
  have p0 := Real.pi_pos
  have h1 : lm m s = Complex.exp (s + ((m * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    unfold lm
    rw [Complex.exp_add, mul_comm]
    congr 1
    have h2 : Complex.I = Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    conv_lhs => rw [h2]
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, Complex.exp_im, mul_eq_zero] at h
  have h3 : (s + ((m * Real.pi / 2 : ℝ) : ℂ) * Complex.I).im = s.im + m * Real.pi / 2 := by
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  rcases h with h | h
  · exact absurd h (Real.exp_pos _).ne'
  rw [h3] at h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
  have h4 : |s.im| < (m + 1) * Real.pi / 2 := hs
  rw [abs_lt] at h4
  have h5 : (-1 : ℤ) < k := by
    have : (-1 : ℝ) < k := by
      by_contra hc; push_neg at hc
      nlinarith
    exact_mod_cast this
  have h6 : k < (m : ℤ) + 1 := by
    have : (k : ℝ) < m + 1 := by
      by_contra hc; push_neg at hc
      nlinarith
    exact_mod_cast this
  have h7 : (0 : ℝ) ≤ k := by exact_mod_cast (show (0 : ℤ) ≤ k by omega)
  have h8 : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ (m : ℤ) by omega)
  rw [abs_le]
  constructor <;> nlinarith

/-- the family with the real frames: `v_j` for black `j`, `λ(σ) v_j` for white `j` -/
noncomputable def Qr (χ : Bicolouring cs) (m : ℕ) (a : (B → ℝ) × ℂ) : B → ℂ := Qb χ (a.1, lm m a.2)

theorem cw_ne (j : B) : cw χ m j ≠ 0 := by unfold cw; split_ifs; exacts [one_ne_zero, pow_ne_zero _ Complex.I_ne_zero]

theorem Qr_cw (a : (B → ℝ) × ℂ) : Qr χ m a = fun j => cw χ m j * Pm χ a j := by
  funext j
  unfold Qr Qb cw Pm lm
  split_ifs <;> ring

theorem Pm_cont : Continuous (Pm χ) := (Qb_cont cs χ).comp (continuous_fst.prodMk (Complex.continuous_exp.comp continuous_snd))

section Span

variable {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] {q : P → B → ℂ}

theorem sp_comp {f : Z → P} {z : Z} (hf : ContinuousAt f z) (h : Sp (q ∘ f) z) : Sp q (f z) := fun T hT => h T (hf.eventually hT)

end Span

theorem sp_v (v : B → ℝ) {l : ℂ} (hl : l ≠ 0) : Sp (fun v : B → ℝ => Qb χ (v, l)) v := fun T hT => CLBASE.sp_v hl v T hT

theorem sp_Pv (v : B → ℝ) (s : ℂ) : Sp (fun v : B → ℝ => Pm χ (v, s)) v := sp_v v (Complex.exp_ne_zero s)

theorem sp_Rv (v : B → ℝ) (s : ℂ) : Sp (fun v : B → ℝ => Qr χ m (v, s)) v := sp_v v (lm_ne s)

theorem sp_P (a : (B → ℝ) × ℂ) : Sp (Pm χ) a := sp_comp (f := fun v : B → ℝ => (v, a.2)) (z := a.1) (by fun_prop) (sp_Pv a.1 a.2)

theorem sp_R (a : (B → ℝ) × ℂ) : Sp (Qr χ m) a := sp_comp (f := fun v : B → ℝ => (v, a.2)) (z := a.1) (by fun_prop) (sp_Rv a.1 a.2)

/-- the data of the proof of the real form and the flow -/
structure Cx (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Φ : ℂ × ℂ → Reg cs → Reg cs) : Prop where
  hM : IsIrreducible M
  hR : IsRealFormm cs χ m R
  hΦ : Continuous fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2
  h0 : ∀ e, Φ 0 e = e
  hm : Moves cs R Φ (fun a => NormedSpace.exp (gl a))

/-- the data of the edge basis: the frame `u_j p_j` of the real form on the tube, and the inverse `ψ` of the edge map on the chamber -/
structure Cm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (ψ : (B → ℝ) → B → ℝ) (Φ : ℂ × ℂ → Reg cs → Reg cs) : Prop extends Cx cs χ m R Φ where
  ho : Odd m
  hω : IsFundamentalWeights M ω
  hp : IsEdgeBasism cs χ m ω p
  hQ : ∀ e : Reg cs, vc cs e.1 ∈ tube M → ∀ i, (fun z => cw χ m i * p i z) ∈ R e
  hψ : ∀ v ∈ Po B, ψ v ∈ oCh M ∧ PP p (ψ v) = v
  hψc : ∀ v ∈ Po B, ContinuousAt ψ v

theorem cm_ex (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) (ho : Odd m) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p) :
    ∃ R ψ Φ, Cm cs χ m ω p R ψ Φ := by
  obtain ⟨a, -, -, -, -, R, hR, hRe⟩ := ODDREAL.unitProof_ODDREAL B W M cs hM χ m ho.pos ω hω p hp
  obtain ⟨X, Φ, -, -, hΦ, hmo⟩ := FLOWM.unitProof_FLOWM B W M cs hM χ m ho.pos ω hω p hp (cw χ m) cw_ne R hR hRe
  obtain ⟨ψ, b1, b2, b3, b4⟩ := ORTHM.PP_symm cs ho.pos hM hω hp
  refine ⟨R, ψ, Φ, ⟨hM, hR, hΦ.1, hΦ.2.1, hmo⟩, ho, hω, hp, fun e he i => (hRe e he _).2 ⟨Pi.single i 1, Eventually.of_forall fun z => ?_⟩, fun v hv => ⟨b3 v hv, (b1 v fun j => (hv j).le).2⟩, fun v hv => (b4 v hv).continuousAt⟩
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  simp

end One

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] {q : P → B → ℂ} {x x' : P → Reg cs} {a : P} {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem lo_of_rfr {S : Set P} (h : ∀ p ∈ S, ContinuousAt x p ∧ RFr (χ := χ) (m := m) R q x p) : LO cs χ m q S x :=
  ⟨fun p hp => (h p hp).1.continuousWithinAt, fun p hp => by obtain ⟨-, g, hg, -⟩ := h p hp; exact ⟨g, hg⟩⟩

theorem RFr.comp {f : Z → P} {z : Z} (h : RFr (χ := χ) (m := m) R q x (f z)) (hf : ContinuousAt f z) : RFr (χ := χ) (m := m) R (q ∘ f) (x ∘ f) z := by
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨g, ⟨h1, hf.eventually h2⟩, h3⟩

theorem RFr.of_eq (h : RFr (χ := χ) (m := m) R q x a) (he : ∀ᶠ a' in 𝓝 a, x a' = x' a') : RFr (χ := χ) (m := m) R q x' a := by
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := h
  have h0 := he.self_of_nhds
  exact ⟨g, ⟨by rw [← h0]; exact h1, by filter_upwards [h2, he] with a' b c; rw [← c]; exact b⟩, by rw [← h0]; exact h3⟩

theorem frame_diag {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFramem cs χ m g e) {d : B → ℂ} (hd : ∀ j, d j ≠ 0) : IsFramem cs χ m (fun z j => d j * g z j) e := by
  have h1 := ENDSM.frame_scale (g := g) (e := e) (e₁ := e) (s := 0) (by rw [Complex.exp_zero, one_smul]) h (LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfNeZero ℂ ℂ (d j) (hd j))
  have h2 : (fun z => (LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfNeZero ℂ ℂ (d j) (hd j)) (g (Complex.exp 0 • z))) = fun z j => d j * g z j := by
    funext z j
    rw [Complex.exp_zero, one_smul]; rfl
  rw [h2] at h1; exact h1

theorem fr_diag {g : (B → ℂ) → B → ℂ} (h : Fr1 cs χ m q x g a) {d : B → ℂ} (hd : ∀ j, d j ≠ 0) : Fr1 cs χ m (fun a j => d j * q a j) x (fun z j => d j * g z j) a :=
  ⟨frame_diag h.1 hd, h.2.mono fun a' h => by funext j; show d j * g (vc cs (x a').1) j = d j * q a' j; rw [h]⟩

theorem lo_diag {S : Set P} (h : LO cs χ m q S x) {d : B → ℂ} (hd : ∀ j, d j ≠ 0) : LO cs χ m (fun a j => d j * q a j) S x :=
  ⟨h.1, fun a ha => by obtain ⟨g, hg⟩ := h.2 a ha; exact ⟨_, fr_diag hg hd⟩⟩

/-- a real multiple of a function in `R` is in `R` -/
theorem r_smul (hR : IsRealFormm cs χ m R) {e : Reg cs} {f : (B → ℂ) → ℂ} (hf : f ∈ R e) (c : ℝ) : (fun z => (c : ℂ) * f z) ∈ R e := by
  obtain ⟨g, hg, h2⟩ := hR.1 e
  have h3 := h2.self_of_nhds
  obtain ⟨b, hb⟩ := (h3 f).1 hf
  refine (h3 _).2 ⟨c • b, hb.mono fun z hz => ?_⟩
  rw [hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem RFr.diag (hR : IsRealFormm cs χ m R) (h : RFr (χ := χ) (m := m) R q x a) {d : B → ℝ} (hd : ∀ j, d j ≠ 0) : RFr (χ := χ) (m := m) R (fun a j => (d j : ℂ) * q a j) x a := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨_, fr_diag h1 fun j => Complex.ofReal_ne_zero.2 (hd j), fun i => r_smul hR (h2 i) (d i)⟩

/-- uniqueness of flat lifts with their derivatives as data -/
theorem rlift_eqm (hM : IsIrreducible M) {S : Set P} (hS : IsPreconnected S) {N N' : P → (B → ℂ) →L[ℂ] (B → ℂ)} (h : IsRLiftm cs χ m q S x N) (h' : IsRLiftm cs χ m q S x' N')
    {p : P} (hp : p ∈ S) (h1 : x p = x' p) (h2 : N p = N' p) : ∀ q ∈ S, x q = x' q ∧ N q = N' q := fun q hq => by
  have h3 := CLJOIN.lift_eq_of_preconnected (flatWm cs χ m hM) hS ((rlift_iffm cs χ m).1 h) ((rlift_iffm cs χ m).1 h') hp (by simp only [h1]) h2 q hq
  exact ⟨CLJOIN.vc_inj cs h3.1, h3.2⟩

theorem rl_mono {S S' : Set P} {N : P → (B → ℂ) →L[ℂ] (B → ℂ)} (h : IsRLiftm cs χ m q S x N) (hS : S' ⊆ S) : IsRLiftm cs χ m q S' x N := fun a ha => by
  obtain ⟨h1, g, h2, h3⟩ := h a (hS ha)
  exact ⟨h1.mono hS, g, h2, h3.filter_mono (nhdsWithin_mono _ hS)⟩

theorem rl_comp {S : Set P} {N : P → (B → ℂ) →L[ℂ] (B → ℂ)} (h : IsRLiftm cs χ m q S x N) {T : Set Z} {f : Z → P} (hf : ContinuousOn f T) (hm : MapsTo f T S) :
    IsRLiftm cs χ m (fun z => q (f z)) T (fun z => x (f z)) fun z => N (f z) := fun z hz => by
  obtain ⟨h1, g, h2, h3⟩ := h (f z) (hm hz)
  have h4 : Tendsto f (𝓝[T] z) (𝓝[S] f z) := (hf z hz).tendsto_nhdsWithin hm
  exact ⟨h1.tendsto.comp h4, g, h2, h4.eventually h3⟩

theorem nf_ev {S : Set P} (hM : IsIrreducible M) (hS : IsOpen S) (h : LO cs χ m q S x) (ha : a ∈ S) (hs : Sp q a) (he : ∀ᶠ a' in 𝓝 a, x a' = x' a') :
    nf cs χ m q x a = nf cs χ m q x' a := by
  obtain ⟨g, hg⟩ := h.2 a ha
  exact nf_congr hM (h.at hS ha) ((h.at hS ha).congr he) hs (eq_sh hg he)

end Two

section Three

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

theorem atp_uniq (C : Cm cs χ m ω p R ψ Φ) {v : B → ℝ} {s : ℝ} {e e' : Reg cs} (h : AtP cs χ p v s e) (h' : AtP cs χ p v s e') : e = e' := by
  obtain ⟨y, h1, h2, h3⟩ := h
  obtain ⟨y', h1', h2', h3'⟩ := h'
  have h4 : y = y' := ORTHM.PP_inj cs C.ho.pos C.hM C.hω C.hp (fun i => (h1 i).le) (fun i => (h1' i).le) (funext fun j => by rw [h3, h3'])
  exact CLJOIN.vc_inj cs (by rw [h2, h2', h4])

theorem atp_tube (C : Cm cs χ m ω p R ψ Φ) {v : B → ℝ} {s : ℝ} {e : Reg cs} (h : AtP cs χ p v s e) : vc cs e.1 ∈ tube M := by
  obtain ⟨y, h1, h2, -⟩ := h
  rw [h2]; exact ch_tube cs C.hM χ h1

/-- the values of `p` at the chamber point -/
theorem atp_val (C : Cm cs χ m ω p R ψ Φ) {v : B → ℝ} {s : ℝ} {e : Reg cs} (h : AtP cs χ p v s e) : pf p (vc cs e.1) = Pm χ (v, (s : ℂ)) := by
  obtain ⟨y, h1, h2, h3⟩ := h
  funext j
  show p j (vc cs e.1) = _
  rw [h2, ORTHM.edge_real cs C.ho.pos C.hM C.hω C.hp (fun i => (h1 i).le) j, h3 j]
  unfold Pm
  split_ifs <;> push_cast <;> rfl

/-- the values `P(v, s)` for real `s` -/
noncomputable def sc (χ : Bicolouring cs) (a : (B → ℝ) × ℝ) : B → ℝ := fun j => if χ.colour j = true then a.1 j else Real.exp a.2 * a.1 j

theorem sc_cont : Continuous (sc χ) := continuous_pi fun j => by unfold sc; split_ifs <;> fun_prop

theorem sc_mem {a : (B → ℝ) × ℝ} (ha : a.1 ∈ Po B) : sc χ a ∈ Po B := fun j => by
  unfold sc
  split_ifs
  exacts [ha j, mul_pos (Real.exp_pos _) (ha j)]

/-- the chamber lift -/
noncomputable def chs (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e₀ : Reg cs) (ψ : (B → ℝ) → B → ℝ) (a : (B → ℝ) × ℝ) : Reg cs := lif cs e₀ (re2c (ψ (sc χ a)))

theorem chs_at (C : Cm cs χ m ω p R ψ Φ) (e₀ : Reg cs) {v : B → ℝ} (hv : v ∈ Po B) (s : ℝ) : AtP cs χ p v s (chs cs χ e₀ ψ (v, s)) := by
  obtain ⟨h1, h2⟩ := C.hψ (sc χ (v, s)) (sc_mem hv)
  exact ⟨_, h1, lif_vc cs e₀ (tube_reg cs C.hM χ (ch_tube cs C.hM χ h1)), fun j => congrFun h2 j⟩

theorem chs_lo (C : Cm cs χ m ω p R ψ Φ) (e₀ : Reg cs) : LO cs χ m (fun a : (B → ℝ) × ℝ => Pm χ (a.1, (a.2 : ℂ))) (Po B ×ˢ univ) (chs cs χ e₀ ψ) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 := sc_mem (χ := χ) ha.1
    have c1 : ContinuousAt (fun a => ψ (sc χ a)) a := ContinuousAt.comp (g := ψ) (f := sc χ) (C.hψc _ h1) sc_cont.continuousAt
    exact (ContinuousAt.comp (g := lif cs e₀) (f := fun a => re2c (ψ (sc χ a))) (lif_cont cs C.hM χ e₀ (ch_tube cs C.hM χ (C.hψ _ h1).1)) (re2c_cont.continuousAt.comp c1)).continuousWithinAt
  · refine ⟨pf p, pf_frame C.ho.pos C.hM C.hω C.hp (atp_tube C (chs_at C e₀ ha.1 a.2)), ?_⟩
    have h2 : ∀ᶠ a' : (B → ℝ) × ℝ in 𝓝 a, a' ∈ Po B ×ˢ (univ : Set ℝ) := (Po_open.prod isOpen_univ).eventually_mem ha
    exact h2.mono fun a' ha' => atp_val C (chs_at C e₀ ha'.1 a'.2)

/-- at a chamber point a lift has the frame `p` -/
theorem end_fr (C : Cm cs χ m ω p R ψ Φ) {S : Set ((B → ℝ) × ℂ)} (hS : IsOpen S) {x : (B → ℝ) × ℂ → Reg cs} (h : LO cs χ m (Pm χ) S x) {v : B → ℝ} {s : ℝ} (ha : (v, (s : ℂ)) ∈ S)
    (hat : ∀ᶠ v' in 𝓝 v, AtP cs χ p v' s (x (v', (s : ℂ)))) : Fr1 cs χ m (Pm χ) x (pf p) (v, (s : ℂ)) := by
  obtain ⟨g, hg⟩ := h.2 _ ha
  have c := h.at hS ha
  have hf : ContinuousAt (fun v : B → ℝ => (v, (s : ℂ))) v := by fun_prop
  have c' : ContinuousAt (fun v : B → ℝ => x (v, (s : ℂ))) v := ContinuousAt.comp (g := x) (f := fun v : B → ℝ => (v, (s : ℂ))) c hf
  have h1 : Fr1 cs χ m (fun v => Pm χ (v, (s : ℂ))) (fun v => x (v, (s : ℂ))) g v := ⟨hg.1, hf.eventually hg.2⟩
  have hf1 : IsFramem cs χ m (pf p) (x (v, (s : ℂ))) := pf_frame C.ho.pos C.hM C.hω C.hp (atp_tube C hat.self_of_nhds)
  have h2 : Fr1 cs χ m (fun v => Pm χ (v, (s : ℂ))) (fun v => x (v, (s : ℂ))) (pf p) v := ⟨hf1, hat.mono fun v' h => atp_val C h⟩
  have h3 := fr_uniq C.hM c' (sp_Pv v s) h1 h2
  refine ⟨hf1, ?_⟩
  filter_upwards [hg.2, (rv_cont c).eventually h3] with a a1 a2
  rw [← a2]; exact a1

/-- the frame `p` in the tube gives a real frame of the real family -/
theorem fr_real (C : Cm cs χ m ω p R ψ Φ) {x : (B → ℝ) × ℂ → Reg cs} {a : (B → ℝ) × ℂ} (h : Fr1 cs χ m (Pm χ) x (pf p) a) (ht : vc cs (x a).1 ∈ tube M) : RFr (χ := χ) (m := m) R (Qr χ m) x a := by
  refine ⟨_, ⟨(fr_diag h (d := cw χ m) cw_ne).1, (fr_diag h (d := cw χ m) cw_ne).2.mono fun a' h => h.trans (Qr_cw a').symm⟩, fun i => C.hQ _ ht i⟩

end Three

section Four

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

/-- the box `V × {Re σ ∈ I, |Im σ| < A}` -/
def Bx (A : ℝ) (V : Set (B → ℝ)) (I : Set ℝ) : Set ((B → ℝ) × ℂ) := V ×ˢ {s : ℂ | s.re ∈ I ∧ |s.im| < A}

theorem st_open {A : ℝ} {I : Set ℝ} (hI : IsOpen I) : IsOpen {s : ℂ | s.re ∈ I ∧ |s.im| < A} := (hI.preimage Complex.continuous_re).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

theorem st_convex {A : ℝ} {I : Set ℝ} (hI : Convex ℝ I) : Convex ℝ {s : ℂ | s.re ∈ I ∧ |s.im| < A} := fun x hx y hy a b ha hb hab => by
  refine ⟨?_, ?_⟩
  · have := hI hx.1 hy.1 ha hb hab
    simpa using this
  · have h1 := convex_Ioo (-A) A (abs_lt.1 hx.2) (abs_lt.1 hy.2) ha hb hab
    have h2 : (a • x + b • y).im = a • x.im + b • y.im := by simp
    rw [h2, abs_lt]; exact h1

theorem Bx_open {A : ℝ} {V : Set (B → ℝ)} {I : Set ℝ} (hV : IsOpen V) (hI : IsOpen I) : IsOpen (Bx A V I) := hV.prod (st_open hI)

theorem Bx_convex {A : ℝ} {V : Set (B → ℝ)} {I : Set ℝ} (hV : Convex ℝ V) (hI : Convex ℝ I) : Convex ℝ (Bx A V I) := hV.prod (st_convex hI)

/-- a real point in the box -/
theorem Bx_real {A : ℝ} (hA : 0 < A) {V : Set (B → ℝ)} {I : Set ℝ} {v : B → ℝ} (hv : v ∈ V) {s : ℝ} (hs : s ∈ I) : (v, (s : ℂ)) ∈ Bx A V I := ⟨hv, by simpa using hs, by simpa using hA⟩

/-- the domain of an end: the union of the boxes `ball(v₁, ε(v₁)) × {Re σ ∈ H(v₁), |Im σ| < A}` -/
def Wd (A : ℝ) (H : (B → ℝ) → Set ℝ) (ε : (B → ℝ) → ℝ) : Set ((B → ℝ) × ℂ) := {a | ∃ v₁ ∈ Po B, a ∈ Bx A (Metric.ball v₁ (ε v₁)) (H v₁)}

/-- a lift over an end that is the chamber lift at real `σ` -/
structure EndL (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p : B → (B → ℂ) → ℂ) (A : ℝ) (H : (B → ℝ) → Set ℝ) (ε : (B → ℝ) → ℝ) (x : (B → ℝ) × ℂ → Reg cs) : Prop where
  hA : 0 < A
  hε : ∀ v ∈ Po B, 0 < ε v ∧ Metric.ball v (ε v) ⊆ Po B
  hH : ∀ v ∈ Po B, IsOpen (H v) ∧ Convex ℝ (H v)
  hHH : ∀ v ∈ Po B, ∀ v' ∈ Po B, ∃ s : ℝ, s ∈ H v ∧ s ∈ H v'
  lo : LO cs χ m (Pm χ) (Wd A H ε) x
  real : ∀ (v : B → ℝ) (s : ℝ), (v, (s : ℂ)) ∈ Wd A H ε → AtP cs χ p v s (x (v, (s : ℂ)))

variable {A : ℝ} {H : (B → ℝ) → Set ℝ} {ε : (B → ℝ) → ℝ} {x : (B → ℝ) × ℂ → Reg cs}

theorem EndL.sub (E : EndL cs χ m p A H ε x) {v : B → ℝ} (hv : v ∈ Po B) : Bx A (Metric.ball v (ε v)) (H v) ⊆ Wd A H ε := fun a ha => ⟨v, hv, ha⟩

theorem EndL.bo (E : EndL cs χ m p A H ε x) {v : B → ℝ} (hv : v ∈ Po B) : IsOpen (Bx A (Metric.ball v (ε v)) (H v)) := Bx_open Metric.isOpen_ball (E.hH v hv).1

theorem EndL.op (E : EndL cs χ m p A H ε x) : IsOpen (Wd A H ε) := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨v, hv, ha⟩
  exact Filter.mem_of_superset ((E.bo hv).mem_nhds ha) (E.sub hv)

theorem EndL.po (E : EndL cs χ m p A H ε x) {a : (B → ℝ) × ℂ} (ha : a ∈ Wd A H ε) : a.1 ∈ Po B := by
  obtain ⟨v, hv, h1, -⟩ := ha; exact (E.hε v hv).2 h1

/-- the frame at a real point of an end is `p` -/
theorem EndL.fr (E : EndL cs χ m p A H ε x) (C : Cm cs χ m ω p R ψ Φ) {v : B → ℝ} {s : ℝ} (ha : (v, (s : ℂ)) ∈ Wd A H ε) : Fr1 cs χ m (Pm χ) x (pf p) (v, (s : ℂ)) := by
  refine end_fr C E.op E.lo ha ?_
  have hf : ContinuousAt (fun v : B → ℝ => (v, (s : ℂ))) v := by fun_prop
  exact (hf.eventually (E.op.eventually_mem ha)).mono fun v' h => E.real v' s h

/-- the lift over an end has real frames -/
theorem EndL.rfr (E : EndL cs χ m p A H ε x) (C : Cm cs χ m ω p R ψ Φ) {a : (B → ℝ) × ℂ} (ha : a ∈ Wd A H ε) : RFr (χ := χ) (m := m) R (Qr χ m) x a := by
  obtain ⟨v, hv, hb⟩ := ha
  obtain ⟨s, hs, -⟩ := E.hHH v hv v hv
  have h1 : (v, (s : ℂ)) ∈ Bx A (Metric.ball v (ε v)) (H v) := Bx_real E.hA (Metric.mem_ball_self (E.hε v hv).1) hs
  have h2 := E.sub hv h1
  have h3 := fr_real C (E.fr C h2) (atp_tube C (E.real v s h2))
  have h4 : LO cs χ m (Qr χ m) (Bx A (Metric.ball v (ε v)) (H v)) x := by
    have := lo_diag (E.lo.mono (E.sub hv)) (d := cw χ m) cw_ne
    have e : (fun a j => cw χ m j * Pm χ a j) = Qr χ m := (funext Qr_cw).symm
    rwa [e] at this
  exact real_prop C.hM C.hR (E.bo hv) (Bx_convex (convex_ball _ _) (E.hH v hv).2).isPreconnected (fun a _ => sp_R a) h4 h1 h3 a hb

/-- two local ends are equal on the common part of their boxes -/
theorem end_agree (C : Cm cs χ m ω p R ψ Φ) (hA : 0 < A) {V V' : Set (B → ℝ)} {I I' : Set ℝ} {y y' : (B → ℝ) × ℂ → Reg cs} (oV : IsOpen V) (oV' : IsOpen V') (cV : Convex ℝ V) (cV' : Convex ℝ V') (oI : IsOpen I) (oI' : IsOpen I')
    (cI : Convex ℝ I) (cI' : Convex ℝ I') (h : LO cs χ m (Pm χ) (Bx A V I) y) (h' : LO cs χ m (Pm χ) (Bx A V' I') y') (hr : ∀ v ∈ V, ∀ s : ℝ, s ∈ I → AtP cs χ p v s (y (v, (s : ℂ)))) (hr' : ∀ v ∈ V', ∀ s : ℝ, s ∈ I' → AtP cs χ p v s (y' (v, (s : ℂ))))
    {s : ℝ} (hs : s ∈ I) (hs' : s ∈ I') {a : (B → ℝ) × ℂ} (ha : a ∈ Bx A V I) (ha' : a ∈ Bx A V' I') : y a = y' a := by
  have hSo : IsOpen (Bx A (V ∩ V') (I ∩ I')) := Bx_open (oV.inter oV') (oI.inter oI')
  have hSc : IsPreconnected (Bx A (V ∩ V') (I ∩ I')) := (Bx_convex (cV.inter cV') (cI.inter cI')).isPreconnected
  have s1 : Bx A (V ∩ V') (I ∩ I') ⊆ Bx A V I := fun b hb => ⟨hb.1.1, hb.2.1.1, hb.2.2⟩
  have s2 : Bx A (V ∩ V') (I ∩ I') ⊆ Bx A V' I' := fun b hb => ⟨hb.1.2, hb.2.1.2, hb.2.2⟩
  have k1 : a.1 ∈ V ∩ V' := ⟨ha.1, ha'.1⟩
  have k2 : s ∈ I ∩ I' := ⟨hs, hs'⟩
  have m1 : (a.1, (s : ℂ)) ∈ Bx A (V ∩ V') (I ∩ I') := Bx_real hA k1 k2
  have hev : ∀ᶠ v in 𝓝 a.1, v ∈ V ∩ V' := (oV.inter oV').eventually_mem ⟨ha.1, ha'.1⟩
  have l1 := h.mono s1
  have l2 := h'.mono s2
  have hsh : Sh cs χ m (Pm χ) y y' (a.1, (s : ℂ)) :=
    LO.sub (f := fun v : B → ℝ => (v, (s : ℂ))) (z := a.1) C.hM hSo hSo l1 l2 (by fun_prop) m1 m1 (sp_Pv a.1 s) (hev.mono fun v (hv : v ∈ V ∩ V') => atp_uniq C (hr v hv.1 s hs) (hr' v hv.2 s hs'))
  have m2 : a ∈ Bx A (V ∩ V') (I ∩ I') := ⟨⟨ha.1, ha'.1⟩, ⟨ha.2.1, ha'.2.1⟩, ha.2.2⟩
  exact l1.uniq C.hM hSo hSc (fun b _ => sp_P b) l2 m1 hsh a m2

/-- gluing of the local ends -/
theorem end_glue (C : Cm cs χ m ω p R ψ Φ) (e₀ : Reg cs) (hA : 0 < A) (𝓘 : Set (Set ℝ)) (hI : ∀ I ∈ 𝓘, IsOpen I ∧ Convex ℝ I) (hII : ∀ I ∈ 𝓘, ∀ I' ∈ 𝓘, ∃ s : ℝ, s ∈ I ∧ s ∈ I')
    (h : ∀ v₁ ∈ Po B, ∃ V, IsOpen V ∧ v₁ ∈ V ∧ V ⊆ Po B ∧ ∃ I ∈ 𝓘, ∃ x, LO cs χ m (Pm χ) (Bx A V I) x ∧ ∀ v ∈ V, ∀ s : ℝ, s ∈ I → AtP cs χ p v s (x (v, (s : ℂ)))) :
    ∃ H ε x, EndL cs χ m p A H ε x ∧ ∀ v ∈ Po B, H v ∈ 𝓘 := by
  have h' : ∀ v₁ : B → ℝ, ∃ (r : ℝ) (I : Set ℝ) (x : (B → ℝ) × ℂ → Reg cs), v₁ ∈ Po B → (0 < r ∧ Metric.ball v₁ r ⊆ Po B) ∧ I ∈ 𝓘 ∧ LO cs χ m (Pm χ) (Bx A (Metric.ball v₁ r) I) x ∧
      ∀ v ∈ Metric.ball v₁ r, ∀ s : ℝ, s ∈ I → AtP cs χ p v s (x (v, (s : ℂ))) := fun v₁ => by
    by_cases hv : v₁ ∈ Po B
    · obtain ⟨V, h1, h2, h3, I, h4, x, h5, h6⟩ := h v₁ hv
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 h1 v₁ h2
      have hs : Bx A (Metric.ball v₁ r) I ⊆ Bx A V I := fun a ha => ⟨hb ha.1, ha.2⟩
      exact ⟨r, I, x, fun _ => ⟨⟨hr, hb.trans h3⟩, h4, h5.mono hs, fun v hv => h6 v (hb hv)⟩⟩
    · exact ⟨0, ∅, fun _ => e₀, fun h => absurd h hv⟩
  choose r I y hh using h'
  have ho : ∀ i : Po B, IsOpen (Bx A (Metric.ball i.1 (r i.1)) (I i.1)) := fun i => Bx_open Metric.isOpen_ball (hI _ (hh i.1 i.2).2.1).1
  have h4 : ∀ i : Po B, LO cs χ m (Pm χ) (Bx A (Metric.ball i.1 (r i.1)) (I i.1)) (y i.1) := fun i => (hh i.1 i.2).2.2.1
  have hag : ∀ (i j : Po B) (a : (B → ℝ) × ℂ), a ∈ Bx A (Metric.ball i.1 (r i.1)) (I i.1) → a ∈ Bx A (Metric.ball j.1 (r j.1)) (I j.1) → y i.1 a = y j.1 a := fun i j a hi hj => by
    obtain ⟨s, hs, hs'⟩ := hII _ (hh i.1 i.2).2.1 _ (hh j.1 j.2).2.1
    exact end_agree C hA Metric.isOpen_ball Metric.isOpen_ball (convex_ball _ _) (convex_ball _ _) (hI _ (hh i.1 i.2).2.1).1 (hI _ (hh j.1 j.2).2.1).1 (hI _ (hh i.1 i.2).2.1).2 (hI _ (hh j.1 j.2).2.1).2
      (h4 i) (h4 j) (hh i.1 i.2).2.2.2 (hh j.1 j.2).2.2.2 hs hs' hi hj
  obtain ⟨x, hx, hxe⟩ := glue_open (cs := cs) (χ := χ) (m := m) (q := Pm χ) e₀ (fun i : Po B => Bx A (Metric.ball i.1 (r i.1)) (I i.1)) (fun i => y i.1) ho h4 hag
  have hsub : Wd A I r ⊆ ⋃ i : Po B, Bx A (Metric.ball i.1 (r i.1)) (I i.1) := by
    rintro a ⟨v, hv, ha⟩
    exact mem_iUnion.2 ⟨⟨v, hv⟩, ha⟩
  refine ⟨I, r, x, ⟨hA, fun v hv => (hh v hv).1, fun v hv => hI _ (hh v hv).2.1, fun v hv v' hv' => hII _ (hh v hv).2.1 _ (hh v' hv').2.1, hx.mono hsub, ?_⟩, fun v hv => (hh v hv).2.1⟩
  rintro v s ⟨v₁, hv₁, ha⟩
  rw [hxe ⟨v₁, hv₁⟩ _ ha]
  have hs : s ∈ I v₁ := by have := ha.2.1; rwa [Complex.ofReal_re] at this
  exact (hh v₁ hv₁).2.2.2 v ha.1 s hs

end Four

section Five

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {A : ℝ} {H : (B → ℝ) → Set ℝ} {ε : (B → ℝ) → ℝ} {x : (B → ℝ) × ℂ → Reg cs}

/-- the number `μ` with `Re λ(σ+t) + μ Im λ(σ+t) = λ(σ)` -/
noncomputable def mu (m : ℕ) (a : ℂ × ℝ) : ℂ := (lm m a.1 - (((lm m (a.1 + a.2)).re : ℝ) : ℂ)) / (((lm m (a.1 + a.2)).im : ℝ) : ℂ)

theorem mu_Mm {a : ℂ × ℝ} (h : (lm m a.1).im ≠ 0) : Mm (mu m a) (lm m (a.1 + a.2)) = lm m a.1 := by
  have h1 := lm_add_im_ne h a.2
  have h2 : (((lm m (a.1 + a.2)).im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
  unfold Mm mu
  rw [div_mul_cancel₀ _ h2]; ring

theorem mu_im {a : ℂ × ℝ} (h : (lm m a.1).im ≠ 0) : 0 < (mu m a).im := by
  have h1 : (mu m a).im = Real.exp (-a.2) := by
    unfold mu
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero, lm_add_im, Real.exp_neg]
    field_simp
  rw [h1]; exact Real.exp_pos _

theorem mu_zero {s : ℂ} (h : (lm m s).im ≠ 0) : mu m (s, 0) = Complex.I := by
  unfold mu
  simp only [Complex.ofReal_zero, add_zero]
  have h2 : (((lm m s).im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
  rw [div_eq_iff h2]
  apply Complex.ext <;> simp

theorem mu_cont {a : ℂ × ℝ} (h : (lm m a.1).im ≠ 0) : ContinuousAt (mu m) a := by
  have c1 : Continuous fun a : ℂ × ℝ => lm m (a.1 + a.2) := lm_cont.comp (continuous_fst.add (Complex.continuous_ofReal.comp continuous_snd))
  have c2 : Continuous fun a : ℂ × ℝ => lm m a.1 := lm_cont.comp continuous_fst
  unfold mu
  exact (c2.sub (Complex.continuous_ofReal.comp (Complex.continuous_re.comp c1))).continuousAt.div (Complex.continuous_ofReal.comp (Complex.continuous_im.comp c1)).continuousAt
    (Complex.ofReal_ne_zero.2 (lm_add_im_ne h a.2))

/-- the moved lift: `Ph^μ x(v, σ+t)` -/
noncomputable def tr (Φ : ℂ × ℂ → Reg cs → Reg cs) (m : ℕ) (x : (B → ℝ) × ℂ → Reg cs) (a : ((B → ℝ) × ℂ) × ℝ) : Reg cs := fl Φ (mu m (a.1.2, a.2)) (x (a.1.1, a.1.2 + a.2))

theorem tr_rfr (E : EndL cs χ m p A H ε x) (C : Cm cs χ m ω p R ψ Φ) {a : ((B → ℝ) × ℂ) × ℝ} (ha : (a.1.1, a.1.2 + (a.2 : ℂ)) ∈ Wd A H ε) (h : (lm m a.1.2).im ≠ 0) :
    ContinuousAt (tr Φ m x) a ∧ RFr (χ := χ) (m := m) R (fun a : ((B → ℝ) × ℂ) × ℝ => Qr χ m a.1) (tr Φ m x) a := by
  have hf : Continuous fun a : ((B → ℝ) × ℂ) × ℝ => (a.1.1, a.1.2 + (a.2 : ℂ)) := by fun_prop
  have hg : Continuous fun a : ((B → ℝ) × ℂ) × ℝ => (a.1.2, a.2) := by fun_prop
  have c1 : ContinuousAt (fun a : ((B → ℝ) × ℂ) × ℝ => x (a.1.1, a.1.2 + (a.2 : ℂ))) a := ContinuousAt.comp (g := x) (f := fun a : ((B → ℝ) × ℂ) × ℝ => (a.1.1, a.1.2 + (a.2 : ℂ))) (E.lo.at E.op ha) hf.continuousAt
  have r1 : RFr (χ := χ) (m := m) R (fun a : ((B → ℝ) × ℂ) × ℝ => Qr χ m (a.1.1, a.1.2 + (a.2 : ℂ))) (fun a : ((B → ℝ) × ℂ) × ℝ => x (a.1.1, a.1.2 + (a.2 : ℂ))) a :=
    RFr.comp (f := fun a : ((B → ℝ) × ℂ) × ℝ => (a.1.1, a.1.2 + (a.2 : ℂ))) (E.rfr C ha) hf.continuousAt
  have c2 : ContinuousAt (fun a : ((B → ℝ) × ℂ) × ℝ => mu m (a.1.2, a.2)) a := ContinuousAt.comp (g := mu m) (f := fun a : ((B → ℝ) × ℂ) × ℝ => (a.1.2, a.2)) (mu_cont h) hg.continuousAt
  obtain ⟨b1, b2⟩ := flow2 C.hM C.hR C.hΦ C.hm c1 r1 c2 (mu_im (a := (a.1.2, a.2)) h)
  refine ⟨b1, b2.congr ?_⟩
  have h2 : ∀ᶠ a' : ((B → ℝ) × ℂ) × ℝ in 𝓝 a, (lm m a'.1.2).im ≠ 0 := by
    have c3 : Continuous fun a : ((B → ℝ) × ℂ) × ℝ => (lm m a.1.2).im := Complex.continuous_im.comp (lm_cont.comp (continuous_snd.comp continuous_fst))
    exact c3.continuousAt.eventually_ne h
  exact h2.mono fun a' h' => funext fun i => Mm_Qb (mu_Mm (a := (a'.1.2, a'.2)) h') a'.1.1 i

/-- the moved lift does not depend on `t`: one box -/
theorem tr_ind1 (E : EndL cs χ m p A H ε x) (C : Cm cs χ m ω p R ψ Φ) {v₁ : B → ℝ} (hv₁ : v₁ ∈ Po B) {s : ℂ} (hs : |s.im| < A) (h : (lm m s).im ≠ 0) {v : B → ℝ} (hv : v ∈ Metric.ball v₁ (ε v₁)) {t t' : ℝ} (ht : s.re + t ∈ H v₁) (ht' : s.re + t' ∈ H v₁) :
    tr Φ m x ((v, s), t) = tr Φ m x ((v, s), t') := by
  set J : Set ℝ := {t | s.re + t ∈ H v₁} with hJ
  have oJ : IsOpen J := (E.hH v₁ hv₁).1.preimage (continuous_const.add continuous_id)
  have cJ : Convex ℝ J := fun a ha b hb α β h1 h2 h3 => by
    have := (E.hH v₁ hv₁).2 ha hb h1 h2 h3
    show s.re + (α • a + β • b) ∈ H v₁
    convert this using 1
    simp only [smul_eq_mul]
    linear_combination (-s.re) * h3
  have hSo : IsOpen (Metric.ball v₁ (ε v₁) ×ˢ J) := Metric.isOpen_ball.prod oJ
  have hSc : IsPreconnected (Metric.ball v₁ (ε v₁) ×ˢ J) := ((convex_ball _ _).prod cJ).isPreconnected
  have hmem : ∀ b : (B → ℝ) × ℝ, b ∈ Metric.ball v₁ (ε v₁) ×ˢ J → (b.1, s + (b.2 : ℂ)) ∈ Wd A H ε := fun b hb => ⟨v₁, hv₁, hb.1, by have h7 : s.re + b.2 ∈ H v₁ := hb.2; simpa using h7, by simpa using hs⟩
  have l : ∀ f : (B → ℝ) × ℝ → ℝ, Continuous f → (∀ b ∈ Metric.ball v₁ (ε v₁) ×ˢ J, f b ∈ J) →
      LO cs χ m (fun b : (B → ℝ) × ℝ => Qr χ m (b.1, s)) (Metric.ball v₁ (ε v₁) ×ˢ J) (fun b => tr Φ m x ((b.1, s), f b)) := fun f hf hfJ => lo_of_rfr (R := R) fun b hb => by
    have hg : Continuous fun b : (B → ℝ) × ℝ => (((b.1, s), f b) : ((B → ℝ) × ℂ) × ℝ) := by fun_prop
    obtain ⟨b1, b2⟩ := tr_rfr E C (a := ((b.1, s), f b)) (hmem (b.1, f b) ⟨hb.1, hfJ b hb⟩) h
    exact ⟨ContinuousAt.comp (g := tr Φ m x) (f := fun b : (B → ℝ) × ℝ => (((b.1, s), f b) : ((B → ℝ) × ℂ) × ℝ)) b1 hg.continuousAt,
      RFr.comp (f := fun b : (B → ℝ) × ℝ => (((b.1, s), f b) : ((B → ℝ) × ℂ) × ℝ)) b2 hg.continuousAt⟩
  have l1 := l (fun b => b.2) (by fun_prop) fun b hb => hb.2
  have l2 := l (fun b => t') (by fun_prop) fun b hb => ht'
  have hsp : ∀ b : (B → ℝ) × ℝ, Sp (fun b : (B → ℝ) × ℝ => Qr χ m (b.1, s)) b := fun b => sp_comp (f := fun v : B → ℝ => (v, b.2)) (z := b.1) (by fun_prop) (sp_Rv b.1 s)
  have m1 : (v, t') ∈ Metric.ball v₁ (ε v₁) ×ˢ J := ⟨hv, ht'⟩
  have m2 : (v, t) ∈ Metric.ball v₁ (ε v₁) ×ˢ J := ⟨hv, ht⟩
  have hsh := LO.sub (f := fun v : B → ℝ => (v, t')) (z := v) C.hM hSo hSo l1 l2 (by fun_prop) m1 m1 (sp_Rv v s) (Eventually.of_forall fun v' => rfl)
  exact l1.uniq C.hM hSo hSc (fun b _ => hsp b) l2 m1 hsh (v, t) m2

/-- the moved lift does not depend on `t` -/
theorem tr_ind (E : EndL cs χ m p A H ε x) (C : Cm cs χ m ω p R ψ Φ) {v : B → ℝ} {s : ℂ} (hs : |s.im| < A) (h : (lm m s).im ≠ 0) {t t' : ℝ} (ht : (v, s + (t : ℂ)) ∈ Wd A H ε) (ht' : (v, s + (t' : ℂ)) ∈ Wd A H ε) :
    tr Φ m x ((v, s), t) = tr Φ m x ((v, s), t') := by
  obtain ⟨v₁, hv₁, a1, a2, -⟩ := ht
  obtain ⟨v₂, hv₂, b1, b2, -⟩ := ht'
  obtain ⟨u, hu1, hu2⟩ := E.hHH v₁ hv₁ v₂ hv₂
  have e : s.re + (u - s.re) = u := by ring
  have e1 : s.re + t ∈ H v₁ := by simpa using a2
  have e2 : s.re + t' ∈ H v₂ := by simpa using b2
  exact (tr_ind1 E C hv₁ hs h a1 e1 (t' := u - s.re) (by rw [e]; exact hu1)).trans (tr_ind1 E C hv₂ hs h b1 (t := u - s.re) (by rw [e]; exact hu2) e2)

/-- the part of the strip with `Im λ ≠ 0` -/
def Sn (m : ℕ) (A : ℝ) : Set ℂ := {s | |s.im| < A ∧ (lm m s).im ≠ 0}

theorem Sn_open : IsOpen (Sn m A) := (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).inter (isOpen_ne_fun (Complex.continuous_im.comp lm_cont) continuous_const)

open Classical in
/-- the lift `F` over `{v > 0} × {Im λ ≠ 0}` from one end -/
noncomputable def Fe (Φ : ℂ × ℂ → Reg cs → Reg cs) (m : ℕ) (H : (B → ℝ) → Set ℝ) (x : (B → ℝ) × ℂ → Reg cs) (a : (B → ℝ) × ℂ) : Reg cs :=
  tr Φ m x (a, (if h : ∃ s : ℝ, s ∈ H a.1 then h.choose else 0) - a.2.re)

theorem Fe_eq (E : EndL cs χ m p A H ε x) (C : Cm cs χ m ω p R ψ Φ) {a : (B → ℝ) × ℂ} (ha : a ∈ Po B ×ˢ Sn m A) {t : ℝ} (ht : (a.1, a.2 + (t : ℂ)) ∈ Wd A H ε) : Fe Φ m H x a = tr Φ m x (a, t) := by
  obtain ⟨s, hs, -⟩ := E.hHH a.1 ha.1 a.1 ha.1
  have h1 : ∃ s : ℝ, s ∈ H a.1 := ⟨s, hs⟩
  unfold Fe
  rw [dite_eq_left h1]
  refine tr_ind E C (v := a.1) (s := a.2) ha.2.1 ha.2.2 ?_ ht
  refine ⟨a.1, ha.1, Metric.mem_ball_self (E.hε a.1 ha.1).1, ?_, by simpa using ha.2.1⟩
  have h2 := h1.choose_spec
  have e : (a.2 + ((h1.choose - a.2.re : ℝ) : ℂ)).re = h1.choose := by rw [Complex.add_re, Complex.ofReal_re]; ring
  show (a.2 + ((h1.choose - a.2.re : ℝ) : ℂ)).re ∈ H a.1
  rw [e]; exact h2

theorem Fe_rfr (E : EndL cs χ m p A H ε x) (C : Cm cs χ m ω p R ψ Φ) {a : (B → ℝ) × ℂ} (ha : a ∈ Po B ×ˢ Sn m A) : ContinuousAt (Fe Φ m H x) a ∧ RFr (χ := χ) (m := m) R (Qr χ m) (Fe Φ m H x) a := by
  obtain ⟨u, hu, -⟩ := E.hHH a.1 ha.1 a.1 ha.1
  set t : ℝ := u - a.2.re with ht
  have h1 : (a.1, a.2 + (t : ℂ)) ∈ Wd A H ε := by
    refine ⟨a.1, ha.1, Metric.mem_ball_self (E.hε a.1 ha.1).1, ?_, by simpa using ha.2.1⟩
    have e : (a.2 + (t : ℂ)).re = u := by rw [Complex.add_re, Complex.ofReal_re, ht]; ring
    show (a.2 + (t : ℂ)).re ∈ H a.1
    rw [e]; exact hu
  have hg : Continuous fun a : (B → ℝ) × ℂ => ((a, t) : ((B → ℝ) × ℂ) × ℝ) := by fun_prop
  have hf : Continuous fun a : (B → ℝ) × ℂ => (a.1, a.2 + (t : ℂ)) := by fun_prop
  have h2 : ∀ᶠ a' in 𝓝 a, tr Φ m x (a', t) = Fe Φ m H x a' := by
    filter_upwards [(Po_open.prod Sn_open).eventually_mem ha, hf.continuousAt.eventually (E.op.eventually_mem h1)] with a' b1 b2
    exact (Fe_eq E C b1 b2).symm
  obtain ⟨b1, b2⟩ := tr_rfr E C (a := (a, t)) h1 ha.2.2
  have c1 : ContinuousAt (fun a : (B → ℝ) × ℂ => tr Φ m x (a, t)) a := ContinuousAt.comp (g := tr Φ m x) (f := fun a : (B → ℝ) × ℂ => ((a, t) : ((B → ℝ) × ℂ) × ℝ)) b1 hg.continuousAt
  exact ⟨c1.congr h2, RFr.of_eq (RFr.comp (f := fun a : (B → ℝ) × ℂ => ((a, t) : ((B → ℝ) × ℂ) × ℝ)) b2 hg.continuousAt) h2⟩

/-- `F` is the end on the common part -/
theorem Fe_x (E : EndL cs χ m p A H ε x) (C : Cm cs χ m ω p R ψ Φ) {a : (B → ℝ) × ℂ} (ha : a ∈ Wd A H ε) (h : (lm m a.2).im ≠ 0) : Fe Φ m H x a = x a := by
  have h1 : a ∈ Po B ×ˢ Sn m A := ⟨E.po ha, by obtain ⟨_, _, _, _, h3⟩ := ha; exact h3, h⟩
  have h2 : (a.1, a.2 + ((0 : ℝ) : ℂ)) ∈ Wd A H ε := by rw [Complex.ofReal_zero, add_zero]; exact ha
  rw [Fe_eq E C h1 h2]
  show fl Φ (mu m (a.2, 0)) (x (a.1, a.2 + ((0 : ℝ) : ℂ))) = x a
  rw [mu_zero h, fl_I C.h0, Complex.ofReal_zero, add_zero]

end Five

section Six

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {H H' : (B → ℝ) → Set ℝ} {ε ε' : (B → ℝ) → ℝ} {x x' : (B → ℝ) × ℂ → Reg cs}

theorem sh_comp {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] {q : P → B → ℂ} {x x' : P → Reg cs} {f : Z → P} {z : Z} (h : Sh cs χ m q x x' (f z)) (hf : ContinuousAt f z) : Sh cs χ m (fun z => q (f z)) (fun z => x (f z)) (fun z => x' (f z)) z := by
  obtain ⟨h0, g, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨h0, g, ⟨h1, hf.eventually h2⟩, hf.eventually h3⟩

theorem lo_P {P : Type*} [TopologicalSpace P] {S : Set P} {x : P → Reg cs} {f : P → (B → ℝ) × ℂ} (h : LO cs χ m (fun a => Qr χ m (f a)) S x) : LO cs χ m (fun a => Pm χ (f a)) S x := by
  have h1 := lo_diag h (d := fun j => (cw χ m j)⁻¹) fun j => inv_ne_zero (cw_ne j)
  have e : (fun a j => (cw χ m j)⁻¹ * Qr χ m (f a) j) = fun a => Pm χ (f a) := by
    funext a j; rw [Qr_cw]; exact inv_mul_cancel_left₀ (cw_ne j) _
  rwa [e] at h1

/-- the width of the strip -/
noncomputable def Am (m : ℕ) : ℝ := (m + 1) * Real.pi / 2

theorem Am_pos : 0 < Am m := by unfold Am; have := Real.pi_pos; positivity

theorem Fe_lo (E : EndL cs χ m p (Am m) H ε x) (C : Cm cs χ m ω p R ψ Φ) : LO cs χ m (Pm χ) (Po B ×ˢ Sn m (Am m)) (Fe Φ m H x) :=
  lo_P (f := fun a => a) (lo_of_rfr (R := R) fun a ha => Fe_rfr E C ha)

/-- the data at the good `v₀`: a flat lift over the whole strip that is the chamber point, with the frame `p`, at real `σ` -/
structure Sl (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p : B → (B → ℂ) → ℂ) (v₀ : B → ℝ) (y : ℂ → Reg cs) (N : ℂ → (B → ℂ) →L[ℂ] (B → ℂ)) : Prop where
  pos : v₀ ∈ Po B
  lift : IsRLiftm cs χ m (fun s => Pm χ (v₀, s)) (Sig m) y N
  real : ∀ s : ℝ, AtP cs χ p v₀ s (y s) ∧ N s = fderiv ℂ (pf p) (vc cs (y s).1)

variable {v₀ : B → ℝ} {y : ℂ → Reg cs} {N : ℂ → (B → ℂ) →L[ℂ] (B → ℂ)}

/-- an end is the good lift over `v₀` -/
theorem x_slice (E : EndL cs χ m p (Am m) H ε x) (C : Cm cs χ m ω p R ψ Φ) (Y : Sl cs χ m p v₀ y N) {s : ℂ} (hs : |s.im| < Am m) (hsH : s.re ∈ H v₀) :
    x (v₀, s) = y s ∧ nf cs χ m (Pm χ) x (v₀, s) = N s := by
  obtain ⟨u, hu, -⟩ := E.hHH v₀ Y.pos v₀ Y.pos
  have b0 := Metric.mem_ball_self (x := v₀) (E.hε v₀ Y.pos).1
  have hf : Continuous fun s : ℂ => (v₀, s) := by fun_prop
  have hm : MapsTo (fun s : ℂ => (v₀, s)) {s : ℂ | s.re ∈ H v₀ ∧ |s.im| < Am m} (Wd (Am m) H ε) := fun s hs => ⟨v₀, Y.pos, b0, hs⟩
  have r1 := LO.rl C.hM E.op (fun a _ => sp_P a) E.lo hf.continuousOn hm
  have r2 := rl_mono (S' := {s : ℂ | s.re ∈ H v₀ ∧ |s.im| < Am m}) Y.lift fun s hs => hs.2
  have m1 : (u : ℂ) ∈ {s : ℂ | s.re ∈ H v₀ ∧ |s.im| < Am m} := ⟨by simpa using hu, by simpa using Am_pos⟩
  have e1 : x (v₀, (u : ℂ)) = y u := atp_uniq C (E.real v₀ u (hm m1)) (Y.real u).1
  have e2 : nf cs χ m (Pm χ) x (v₀, (u : ℂ)) = N u := by
    rw [nf_eq C.hM (E.lo.at E.op (hm m1)) (sp_P _) (E.fr C (hm m1)), (Y.real u).2, e1]
  exact rlift_eqm C.hM (st_convex (E.hH v₀ Y.pos).2).isPreconnected r1 r2 m1 e1 e2 s ⟨hsH, hs⟩

/-- the lift `F` of an end is the good lift over `v₀` -/
theorem Fe_slice (E : EndL cs χ m p (Am m) H ε x) (C : Cm cs χ m ω p R ψ Φ) (Y : Sl cs χ m p v₀ y N) {s : ℂ} (hs : s ∈ Sn m (Am m)) :
    Fe Φ m H x (v₀, s) = y s ∧ nf cs χ m (Pm χ) (Fe Φ m H x) (v₀, s) = N s := by
  obtain ⟨u, hu, -⟩ := E.hHH v₀ Y.pos v₀ Y.pos
  have b0 := Metric.mem_ball_self (x := v₀) (E.hε v₀ Y.pos).1
  have hSo : IsOpen (Po B ×ˢ Sn m (Am m)) := Po_open.prod Sn_open
  have hl : ∀ t : ℝ, s + (t : ℂ) ∈ Sn m (Am m) := fun t => ⟨by simpa using hs.1, lm_add_im_ne hs.2 t⟩
  have hf : Continuous fun t : ℝ => (v₀, s + (t : ℂ)) := by fun_prop
  have r1 := LO.rl C.hM hSo (fun a _ => sp_P a) (Fe_lo E C) (T := (univ : Set ℝ)) (f := fun t : ℝ => (v₀, s + (t : ℂ))) hf.continuousOn fun t _ => ⟨Y.pos, hl t⟩
  have hg : Continuous fun t : ℝ => s + (t : ℂ) := by fun_prop
  have r2 := rl_comp Y.lift (T := (univ : Set ℝ)) (f := fun t : ℝ => s + (t : ℂ)) hg.continuousOn fun t _ => (hl t).1
  have e0 : (s + ((u - s.re : ℝ) : ℂ)).re = u := by rw [Complex.add_re, Complex.ofReal_re]; ring
  have m1 : (v₀, s + ((u - s.re : ℝ) : ℂ)) ∈ Wd (Am m) H ε := ⟨v₀, Y.pos, b0, by show (s + ((u - s.re : ℝ) : ℂ)).re ∈ _; rw [e0]; exact hu, (hl _).1⟩
  obtain ⟨a1, a2⟩ := x_slice E C Y (s := s + ((u - s.re : ℝ) : ℂ)) (hl _).1 (by rw [e0]; exact hu)
  have e1 : Fe Φ m H x (v₀, s + ((u - s.re : ℝ) : ℂ)) = y (s + ((u - s.re : ℝ) : ℂ)) := (Fe_x E C m1 (hl _).2).trans a1
  have m2 : (v₀, s + ((u - s.re : ℝ) : ℂ)) ∈ Po B ×ˢ Sn m (Am m) := ⟨Y.pos, hl _⟩
  have e2 : nf cs χ m (Pm χ) (Fe Φ m H x) (v₀, s + ((u - s.re : ℝ) : ℂ)) = N (s + ((u - s.re : ℝ) : ℂ)) := by
    rw [← a2]
    refine nf_ev C.hM hSo (Fe_lo E C) m2 (sp_P _) ?_
    filter_upwards [hSo.eventually_mem m2, E.op.eventually_mem m1] with a c1 c2
    exact Fe_x E C c2 c1.2.2
  have h := rlift_eqm C.hM isPreconnected_univ r1 r2 (mem_univ (u - s.re)) e1 e2 0 (mem_univ _)
  simpa only [Complex.ofReal_zero, add_zero] using h

/-- **the two ends give the same lift `F`** -/
theorem Fe_two (E : EndL cs χ m p (Am m) H ε x) (E' : EndL cs χ m p (Am m) H' ε' x') (C : Cm cs χ m ω p R ψ Φ) (Y : Sl cs χ m p v₀ y N) {a : (B → ℝ) × ℂ} (ha : a ∈ Po B ×ˢ Sn m (Am m)) : Fe Φ m H x a = Fe Φ m H' x' a := by
  have hSo : IsOpen (Po B ×ˢ Sn m (Am m)) := Po_open.prod Sn_open
  obtain ⟨v, s⟩ := a
  have hs : s ∈ Sn m (Am m) := ha.2
  have hf : Continuous fun v : B → ℝ => (v, s) := by fun_prop
  have m1 : (v₀, s) ∈ Po B ×ˢ Sn m (Am m) := ⟨Y.pos, hs⟩
  have l1 := LO.comp (f := fun v : B → ℝ => (v, s)) (Fe_lo E C) hSo Po_open hf.continuousOn fun v hv => ⟨hv, hs⟩
  have l2 := LO.comp (f := fun v : B → ℝ => (v, s)) (Fe_lo E' C) hSo Po_open hf.continuousOn fun v hv => ⟨hv, hs⟩
  obtain ⟨a1, a2⟩ := Fe_slice E C Y hs
  obtain ⟨b1, b2⟩ := Fe_slice E' C Y hs
  obtain ⟨g, hg⟩ := (Fe_lo E C).2 _ m1
  obtain ⟨g', hg'⟩ := (Fe_lo E' C).2 _ m1
  have h1 : Sh cs χ m (Pm χ) (Fe Φ m H x) (Fe Φ m H' x') (v₀, s) := sh_of_nf C.hM ((Fe_lo E C).at hSo m1) ((Fe_lo E' C).at hSo m1) (sp_P _) hg hg' (a1.trans b1.symm) (a2.trans b2.symm)
  exact l1.uniq C.hM Po_open Po_convex.isPreconnected (fun v _ => sp_Pv v s) l2 Y.pos (sh_comp (f := fun v : B → ℝ => (v, s)) h1 hf.continuousAt) v ha.1

end Six

section Seven

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {H H' : (B → ℝ) → Set ℝ} {ε ε' : (B → ℝ) → ℝ} {x x' : (B → ℝ) × ℂ → Reg cs} {v₀ : B → ℝ} {y : ℂ → Reg cs} {N : ℂ → (B → ℂ) →L[ℂ] (B → ℂ)}

/-- the set where a lift is given before JOIN: `Im λ ≠ 0`, or in an end -/
noncomputable def S0 (m : ℕ) (H H' : (B → ℝ) → Set ℝ) (ε ε' : (B → ℝ) → ℝ) : Set ((B → ℝ) × ℂ) := (Po B ×ˢ Sn m (Am m) ∪ Wd (Am m) H ε) ∪ Wd (Am m) H' ε'

theorem ln_conn (s : ℂ) : IsPreconnected (Set.range fun t : ℝ => s + (t : ℂ)) := isPreconnected_range (by fun_prop)

/-- the slices of this set are connected (`m` odd) -/
theorem S0_conn (ho : Odd m) (E : EndL cs χ m p (Am m) H ε x) (E' : EndL cs χ m p (Am m) H' ε' x') {w : B → ℝ} (hw : w ∈ Po B) : IsPreconnected {s : ℂ | (w, s) ∈ S0 m H H' ε ε'} := by
  have rl : ∀ t : ℝ, (w, (0 : ℂ) + (t : ℂ)) ∈ S0 m H H' ε ε' := fun t => Or.inl (Or.inl ⟨hw, by simpa using Am_pos, by rw [zero_add]; exact lm_real ho t⟩)
  have key : ∀ {G : (B → ℝ) → Set ℝ} {δ : (B → ℝ) → ℝ} {z : (B → ℝ) × ℂ → Reg cs}, EndL cs χ m p (Am m) G δ z → Wd (Am m) G δ ⊆ S0 m H H' ε ε' → ∀ v₁ ∈ Po B, w ∈ Metric.ball v₁ (δ v₁) →
      {s : ℂ | s.re ∈ G v₁ ∧ |s.im| < Am m} ∪ Set.range (fun t : ℝ => (0 : ℂ) + (t : ℂ)) ⊆ {s : ℂ | (w, s) ∈ S0 m H H' ε ε'} ∧ IsPreconnected ({s : ℂ | s.re ∈ G v₁ ∧ |s.im| < Am m} ∪ Set.range (fun t : ℝ => (0 : ℂ) + (t : ℂ))) := by
    intro G δ z F hF v₁ hv₁ hwb
    refine ⟨?_, ?_⟩
    · rintro s (hs | ⟨t, rfl⟩)
      · exact hF ⟨v₁, hv₁, hwb, hs⟩
      · exact rl t
    · obtain ⟨u, hu, -⟩ := F.hHH v₁ hv₁ v₁ hv₁
      refine IsPreconnected.union (u : ℂ) ⟨by simpa using hu, by simpa using Am_pos⟩ ⟨u, zero_add _⟩ (st_convex (F.hH v₁ hv₁).2).isPreconnected (ln_conn 0)
  have hE : Wd (Am m) H ε ⊆ S0 m H H' ε ε' := fun a ha => Or.inl (Or.inr ha)
  have hE' : Wd (Am m) H' ε' ⊆ S0 m H H' ε ε' := fun a ha => Or.inr ha
  have z0 : (0 : ℂ) ∈ Set.range (fun t : ℝ => (0 : ℂ) + (t : ℂ)) := ⟨0, by simp⟩
  refine isPreconnected_of_forall (0 : ℂ) fun s hs => ?_
  rcases hs with (hs | hs) | hs
  ·
    obtain ⟨k1, k2⟩ := key E hE w hw (Metric.mem_ball_self (E.hε w hw).1)
    obtain ⟨u, hu, -⟩ := E.hHH w hw w hw
    refine ⟨Set.range (fun t : ℝ => s + (t : ℂ)) ∪ ({s : ℂ | s.re ∈ H w ∧ |s.im| < Am m} ∪ Set.range (fun t : ℝ => (0 : ℂ) + (t : ℂ))), ?_, Or.inr (Or.inr z0), Or.inl ⟨0, by simp⟩, ?_⟩
    · rintro s' (⟨t, rfl⟩ | hs')
      · exact Or.inl (Or.inl ⟨hw, by simpa using hs.2.1, lm_add_im_ne hs.2.2 t⟩)
      · exact k1 hs'
    · refine IsPreconnected.union (s + ((u - s.re : ℝ) : ℂ)) ⟨_, rfl⟩ (Or.inl ⟨?_, by simpa using hs.2.1⟩) (ln_conn s) k2
      have e0 : (s + ((u - s.re : ℝ) : ℂ)).re = u := by rw [Complex.add_re, Complex.ofReal_re]; ring
      rw [e0]; exact hu
  · obtain ⟨v₁, hv₁, a1, a2⟩ := hs
    obtain ⟨k1, k2⟩ := key E hE v₁ hv₁ a1
    exact ⟨_, k1, Or.inr z0, Or.inl a2, k2⟩
  · obtain ⟨v₁, hv₁, a1, a2⟩ := hs
    obtain ⟨k1, k2⟩ := key E' hE' v₁ hv₁ a1
    exact ⟨_, k1, Or.inr z0, Or.inl a2, k2⟩

/-- the compact set outside of which a lift is given -/
def Zc (m : ℕ) (r r' : ℝ) : Set ℂ := {s | (lm m s).im = 0 ∧ |s.im| ≤ m * Real.pi / 2 ∧ r ≤ s.re ∧ s.re ≤ r'}

theorem Zc_comp (r r' : ℝ) : IsCompact (Zc m r r') := by
  have h1 : IsCompact (Icc r r' ×ℂ Icc (-(m * Real.pi / 2)) (m * Real.pi / 2)) := isCompact_Icc.reProdIm isCompact_Icc
  refine h1.of_isClosed_subset ?_ fun s hs => ?_
  · exact (isClosed_eq (Complex.continuous_im.comp lm_cont) continuous_const).inter ((isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le Complex.continuous_re continuous_const)))
  · exact Complex.mem_reProdIm.2 ⟨⟨hs.2.2.1, hs.2.2.2⟩, abs_le.1 hs.2.1⟩

theorem Zc_sub (r r' : ℝ) : Zc m r r' ⊆ Sig m := fun s hs => by
  have h1 := hs.2.1
  show |s.im| < (m + 1) * Real.pi / 2
  have := Real.pi_pos
  linarith

/-- the positive vectors as exponentials -/
noncomputable def Ex (u : B → ℝ) : B → ℝ := fun j => Real.exp (u j)

theorem Ex_cont : Continuous (Ex (B := B)) := continuous_pi fun j => Real.continuous_exp.comp (continuous_apply j)

theorem Ex_pos (u : B → ℝ) : Ex u ∈ Po B := fun j => Real.exp_pos _

theorem Ex_log {v : B → ℝ} (hv : v ∈ Po B) : Ex (fun j => Real.log (v j)) = v := funext fun j => Real.exp_log (hv j)

/-- **the joined lift** over `(0,∞)^n × Sig` -/
theorem joined (C : Cm cs χ m ω p R ψ Φ) (E : EndL cs χ m p (Am m) H ε x) (E' : EndL cs χ m p (Am m) H' ε' x') (Y : Sl cs χ m p v₀ y N) (hH : ∀ v ∈ Po B, ∃ r ≤ (0 : ℝ), H v = Iio r) (hH' : ∀ v ∈ Po B, ∃ r ≥ (0 : ℝ), H' v = Ioi r) :
    ∃ X, LO cs χ m (Pm χ) (Po B ×ˢ Sig m) X ∧ ∀ a ∈ Po B ×ˢ Sn m (Am m), X a = Fe Φ m H x a := by
  have e₀ : Reg cs := y 0
  have oF : IsOpen (Po B ×ˢ Sn m (Am m)) := Po_open.prod Sn_open
  obtain ⟨z₁, h1, h2, h3⟩ := glue_two (cs := cs) (χ := χ) (m := m) (q := Pm χ) e₀ oF E.op (Fe_lo E C) E.lo fun a ha ha' => Fe_x E C ha' ha.2.2
  obtain ⟨z, k1, k2, k3⟩ := glue_two (cs := cs) (χ := χ) (m := m) (q := Pm χ) e₀ (oF.union E.op) E'.op h1 E'.lo fun a ha ha' => by
    rcases ha with ha | ha
    · rw [h2 a ha, Fe_two E E' C Y ha]; exact Fe_x E' C ha' ha.2.2
    · exfalso
      obtain ⟨v₁, hv₁, -, b1, -⟩ := ha
      obtain ⟨v₂, hv₂, -, b2, -⟩ := ha'
      obtain ⟨r, hr, e⟩ := hH v₁ hv₁
      obtain ⟨r', hr', e'⟩ := hH' v₂ hv₂
      rw [e] at b1; rw [e'] at b2
      exact absurd (lt_trans b1 (lt_of_le_of_lt (hr.trans hr') b2)) (lt_irrefl _)
  have oS : IsOpen (S0 m H H' ε ε') := (oF.union E.op).union E'.op
  have hz : ∀ a ∈ Po B ×ˢ Sn m (Am m), z a = Fe Φ m H x a := fun a ha => (k2 a (Or.inl ha)).trans (h2 a ha)
  have hsub : ∀ a ∈ S0 m H H' ε ε', a.2 ∈ Sig m := by
    rintro a ((ha | ⟨_, _, _, _, ha⟩) | ⟨_, _, _, _, ha⟩)
    exacts [ha.2.1, ha, ha]
  have hf : Continuous fun a : (B → ℝ) × ℂ => (Ex a.1, a.2) := (Ex_cont.comp continuous_fst).prodMk continuous_snd
  have r1 := LO.rl C.hM oS (fun a _ => sp_P a) k1 (T := {a : (B → ℝ) × ℂ | (Ex a.1, a.2) ∈ S0 m H H' ε ε'}) (f := fun a : (B → ℝ) × ℂ => (Ex a.1, a.2)) hf.continuousOn fun a ha => ha
  have hu₀ : Ex (fun j => Real.log (v₀ j)) = v₀ := Ex_log Y.pos
  have z0 : (0 : ℂ) ∈ Sn m (Am m) := by
    have h5 := lm_real (m := m) C.ho 0
    rw [Complex.ofReal_zero] at h5
    exact ⟨by simpa using Am_pos, h5⟩
  have m0 : (v₀, (0 : ℂ)) ∈ Po B ×ˢ Sn m (Am m) := ⟨Y.pos, z0⟩
  obtain ⟨c1, c2⟩ := Fe_slice E C Y z0
  have hl : IsRLiftm cs χ m (fun l => Pm χ (Ex (fun j => Real.log (v₀ j)), l)) (Sig m) y N := by rw [hu₀]; exact Y.lift
  obtain ⟨X, N', hX, hXx⟩ := join3m cs χ m C.hM (Y := B → ℝ) (Λ := ℂ) (T := Sig m) (Q := fun a : (B → ℝ) × ℂ => Pm χ (Ex a.1, a.2)) (S := {a : (B → ℝ) × ℂ | (Ex a.1, a.2) ∈ S0 m H H' ε ε'}) (Sig_open m) (Pm_cont.comp hf).continuousOn
    (fun v => by
      refine differentiableOn_pi.2 fun j => ?_
      show DifferentiableOn ℂ (fun l : ℂ => if χ.colour j = true then ((Ex v j : ℝ) : ℂ) else Complex.exp l * ((Ex v j : ℝ) : ℂ)) (Sig m)
      split_ifs
      · exact differentiableOn_const _
      · exact (Complex.differentiable_exp.mul_const _).differentiableOn)
    (fun a ha => ⟨mem_univ _, hsub (Ex a.1, a.2) ha⟩) (fun v => S0_conn C.ho E E' (Ex_pos v))
    (fun u₁ => by
      obtain ⟨r, hr, e⟩ := hH (Ex u₁) (Ex_pos u₁)
      obtain ⟨r', hr', e'⟩ := hH' (Ex u₁) (Ex_pos u₁)
      refine ⟨Zc m r r', Zc_sub r r', Zc_comp r r', ?_⟩
      have b1 : ∀ᶠ u in 𝓝 u₁, Ex u ∈ Metric.ball (Ex u₁) (ε (Ex u₁)) := Ex_cont.continuousAt.eventually (Metric.ball_mem_nhds _ (E.hε _ (Ex_pos u₁)).1)
      have b2 : ∀ᶠ u in 𝓝 u₁, Ex u ∈ Metric.ball (Ex u₁) (ε' (Ex u₁)) := Ex_cont.continuousAt.eventually (Metric.ball_mem_nhds _ (E'.hε _ (Ex_pos u₁)).1)
      filter_upwards [b1, b2] with u d1 d2 l hl
      by_cases h0 : (lm m l).im = 0
      · have h5 := lm_zero hl.1 h0
        have h6 : l.re < r ∨ r' < l.re := by
          by_contra hc
          push_neg at hc
          exact hl.2 ⟨h0, h5, hc.1, hc.2⟩
        rcases h6 with h6 | h6
        · exact Or.inl (Or.inr ⟨Ex u₁, Ex_pos u₁, d1, by rw [e]; exact h6, hl.1⟩)
        · exact Or.inr ⟨Ex u₁, Ex_pos u₁, d2, by rw [e']; exact h6, hl.1⟩
      · exact Or.inl (Or.inl ⟨Ex_pos u, hl.1, h0⟩))
    r1 (v₀ := fun j => Real.log (v₀ j)) (l₀ := 0) (x₀ := y) (N₀ := N) hl (by show (Ex _, (0 : ℂ)) ∈ S0 m H H' ε ε'; rw [hu₀]; exact Or.inl (Or.inl m0))
    (by show y 0 = z (Ex _, 0); rw [hu₀, hz _ m0, c1])
    (by
      show N 0 = nf cs χ m (Pm χ) z (Ex _, 0)
      rw [hu₀, ← c2]
      exact nf_ev C.hM oF (Fe_lo E C) m0 (sp_P _) ((oF.eventually_mem m0).mono fun a ha => (hz a ha).symm))
  have hg : ∀ a ∈ Po B ×ˢ Sig m, ContinuousAt (fun a : (B → ℝ) × ℂ => ((fun j => Real.log (a.1 j) : B → ℝ), a.2)) a := fun a ha => by
    refine ContinuousAt.prodMk (continuousAt_pi.2 fun j => ?_) continuousAt_snd
    exact ((continuous_apply j).comp continuous_fst).continuousAt.log (ha.1 j).ne'
  have hT : IsOpen ((univ : Set (B → ℝ)) ×ˢ Sig m) := isOpen_univ.prod (Sig_open m)
  refine ⟨fun a => X (fun j => Real.log (a.1 j), a.2), ⟨fun a ha => ?_, fun a ha => ?_⟩, fun a ha => ?_⟩
  · have h5 := (hX (fun j => Real.log (a.1 j), a.2) ⟨mem_univ _, ha.2⟩).1.continuousAt (hT.mem_nhds ⟨mem_univ _, ha.2⟩)
    exact (ContinuousAt.comp (g := X) (f := fun a : (B → ℝ) × ℂ => ((fun j => Real.log (a.1 j) : B → ℝ), a.2)) h5 (hg a ha)).continuousWithinAt
  · obtain ⟨-, g, g1, g2⟩ := hX (fun j => Real.log (a.1 j), a.2) ⟨mem_univ _, ha.2⟩
    rw [hT.nhdsWithin_eq (show ((fun j => Real.log (a.1 j) : B → ℝ), a.2) ∈ (univ : Set (B → ℝ)) ×ˢ Sig m from ⟨mem_univ _, ha.2⟩)] at g2
    refine ⟨g, g1, ?_⟩
    filter_upwards [(hg a ha).eventually g2, (Po_open.prod (Sig_open m)).eventually_mem ha] with a' c3 c4
    refine c3.1.trans ?_
    show Pm χ (Ex (fun j => Real.log (a'.1 j)), a'.2) = Pm χ a'
    rw [Ex_log c4.1]
  · have h5 : (fun j => Real.log (a.1 j), a.2) ∈ {a : (B → ℝ) × ℂ | (Ex a.1, a.2) ∈ S0 m H H' ε ε'} := by
      show (Ex (fun j => Real.log (a.1 j)), a.2) ∈ S0 m H H' ε ε'
      rw [Ex_log ha.1]; exact Or.inl (Or.inl ha)
    refine (hXx _ h5).1.trans ?_
    show z (Ex (fun j => Real.log (a.1 j)), a.2) = _
    rw [Ex_log ha.1]; exact hz a ha

end Seven

section Eight

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Φ : ℂ × ℂ → Reg cs → Reg cs}

theorem sp_Q {a : (B → ℝ) × ℂ} (hl : a.2 ≠ 0) : Sp (Qb χ) a := sp_comp (f := fun v : B → ℝ => (v, a.2)) (z := a.1) (by fun_prop) (sp_v a.1 hl)

/-- a local lift over a ball about a real point -/
theorem loc (C : Cx cs χ m R Φ) {X : (B → ℝ) × ℂ → Reg cs} (hX : LO cs χ m (Qb χ) (Po B ×ˢ RH) X) (hr : ∀ a ∈ Po B ×ˢ RH, RFr (χ := χ) (m := m) R (Qb χ) X a) {u₀ : B → ℝ} (hu : u₀ ∈ Po B) :
    ∃ r > 0, ∃ L : (B → ℂ) → Reg cs, (∀ w ∈ Metric.ball (re2c u₀) r, ContinuousAt L w ∧ RFr (χ := χ) (m := m) R (fun w => w) L w) ∧ ∀ v : B → ℝ, re2c v ∈ Metric.ball (re2c u₀) r → v ∈ Po B ∧ L (re2c v) = X (v, 1) := by
  have hm : (u₀, (1 : ℂ)) ∈ Po B ×ˢ RH := ⟨hu, show (0 : ℝ) < (1 : ℂ).re by simp⟩
  obtain ⟨g, ⟨hg1, hg2⟩, hg3⟩ := hr _ hm
  have hc := hX.at (Po_open.prod RH_open) hm
  obtain ⟨H, hH1, hH2⟩ := ORTHM.frame_inv hg1
  have hw0 : H (vc cs (X (u₀, 1)).1) = re2c u₀ := by rw [hH2, hg2.self_of_nhds, Qb_one]
  have ht : re2c u₀ ∈ H.target := by rw [← hw0]; exact H.map_source hH1
  have hs0 : H.symm (re2c u₀) = vc cs (X (u₀, 1)).1 := by rw [← hw0]; exact H.left_inv hH1
  have hsc : ∀ w ∈ H.target, ContinuousAt H.symm w := fun w hw => H.symm.continuousAt hw
  have h1 : ∀ᶠ e' in 𝓝 (X (u₀, 1)), ∃ e'' : Reg cs, rv cs e'' = rv cs e' ∧ IsFramem cs χ m g e'' ∧ ∀ i, (fun z => g z i) ∈ R e'' := by
    filter_upwards [FLOWM.frame_ev hg1, eventually_all.2 fun i => r_near C.hR (hg3 i)] with e' a b
    exact ⟨e', rfl, a, b⟩
  have h2 : ∀ᶠ w in 𝓝 (re2c u₀), ∃ e'' : Reg cs, rv cs e'' = H.symm w ∧ IsFramem cs χ m g e'' ∧ ∀ i, (fun z => g z i) ∈ R e'' := by
    have h3 := (hsc _ ht).tendsto
    rw [hs0] at h3
    exact h3.eventually ((ev_iff (e := X (u₀, 1)) (p := fun z => ∃ e'' : Reg cs, rv cs e'' = z ∧ IsFramem cs χ m g e'' ∧ ∀ i, (fun z => g z i) ∈ R e'')).1 h1)
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (H.open_target.eventually_mem ht))
  have hf : Continuous fun v : B → ℝ => (v, (1 : ℂ)) := by fun_prop
  have h4 : ∀ᶠ v in 𝓝 u₀, v ∈ Po B ∧ g (vc cs (X (v, 1)).1) = re2c v ∧ rv cs (X (v, 1)) ∈ H.source := by
    have a1 : ∀ᶠ v in 𝓝 u₀, v ∈ Po B := Po_open.eventually_mem hu
    have a2 : ∀ᶠ v in 𝓝 u₀, g (vc cs (X (v, 1)).1) = Qb χ (v, 1) := (hf.tendsto u₀).eventually hg2
    have a3 : ∀ᶠ e' in 𝓝 (X (u₀, 1)), rv cs e' ∈ H.source := ev_iff.2 (H.open_source.mem_nhds hH1)
    have a4 : ∀ᶠ v in 𝓝 u₀, rv cs (X (v, 1)) ∈ H.source := (hf.tendsto u₀).eventually (hc.eventually a3)
    filter_upwards [a1, a2, a4] with v b1 b2 b3
    exact ⟨b1, by rw [b2, Qb_one], b3⟩
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff_ball.1 h4
  classical
  let L : (B → ℂ) → Reg cs := fun w => if h : ∃ e'' : Reg cs, rv cs e'' = H.symm w then h.choose else X (u₀, 1)
  have hL : ∀ w ∈ Metric.ball (re2c u₀) r₁, rv cs (L w) = H.symm w := fun w hw => by
    obtain ⟨e'', h5, -⟩ := (hb₁ w hw).1
    have h6 : ∃ e'' : Reg cs, rv cs e'' = H.symm w := ⟨e'', h5⟩
    show rv cs (dite _ _ _) = _
    rw [dite_eq_left h6]; exact h6.choose_spec
  have hbo : ∀ w ∈ Metric.ball (re2c u₀) r₁, ∀ᶠ w' in 𝓝 w, w' ∈ Metric.ball (re2c u₀) r₁ := fun w hw => Metric.isOpen_ball.eventually_mem hw
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, L, fun w hw => ?_, fun v hv => ?_⟩
  · have hw : w ∈ Metric.ball (re2c u₀) r₁ := Metric.ball_subset_ball (min_le_left _ _) hw
    refine ⟨?_, g, ⟨?_, ?_⟩, ?_⟩
    · rw [rv_emb.isInducing.continuousAt_iff]
      exact (hsc w (hb₁ w hw).2).congr ((hbo w hw).mono fun w' hw' => (hL w' hw').symm)
    · obtain ⟨e'', h5, h6, -⟩ := (hb₁ w hw).1
      rw [show L w = e'' from rv_emb.injective ((hL w hw).trans h5.symm)]; exact h6
    · exact (hbo w hw).mono fun w' hw' => by
        show g (rv cs (L w')) = w'
        rw [hL w' hw', ← hH2]; exact H.right_inv (hb₁ w' hw').2
    · obtain ⟨e'', h5, -, h6⟩ := (hb₁ w hw).1
      rw [show L w = e'' from rv_emb.injective ((hL w hw).trans h5.symm)]; exact h6
  · have hv1 : re2c v ∈ Metric.ball (re2c u₀) r₁ := Metric.ball_subset_ball (min_le_left _ _) hv
    have hv2 : v ∈ Metric.ball u₀ r₂ := by
      have := Metric.ball_subset_ball (min_le_right r₁ r₂) hv
      rw [Metric.mem_ball, re2c_dist] at this; exact this
    obtain ⟨b1, b2, b3⟩ := hb₂ v hv2
    refine ⟨b1, rv_emb.injective ?_⟩
    rw [hL _ hv1, ← b2]
    show H.symm (g (rv cs (X (v, 1)))) = _
    rw [← hH2]; exact H.left_inv b3

/-- the flow fixes the points over real values -/
theorem fix (C : Cx cs χ m R Φ) {X : (B → ℝ) × ℂ → Reg cs} (hX : LO cs χ m (Qb χ) (Po B ×ˢ RH) X) (hr : ∀ a ∈ Po B ×ˢ RH, RFr (χ := χ) (m := m) R (Qb χ) X a) {v : B → ℝ} (hv : v ∈ Po B) {s : ℝ} (hs : 0 < s) :
    fl Φ ((s : ℂ) * Complex.I) (X (v, 1)) = X (v, 1) := by
  have h1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have hSo : IsOpen (Po B ×ˢ Ioi (0 : ℝ)) := Po_open.prod isOpen_Ioi
  have hf : Continuous fun a : (B → ℝ) × ℝ => (a.1, (1 : ℂ)) := by fun_prop
  have k : ∀ a ∈ Po B ×ˢ Ioi (0 : ℝ), ContinuousAt (fun a : (B → ℝ) × ℝ => X (a.1, 1)) a ∧ RFr (χ := χ) (m := m) R (fun a : (B → ℝ) × ℝ => Qb χ (a.1, 1)) (fun a : (B → ℝ) × ℝ => X (a.1, 1)) a := fun a ha =>
    ⟨ContinuousAt.comp (g := X) (f := fun a : (B → ℝ) × ℝ => (a.1, (1 : ℂ))) (hX.at (Po_open.prod RH_open) ⟨ha.1, h1⟩) hf.continuousAt, RFr.comp (f := fun a : (B → ℝ) × ℝ => (a.1, (1 : ℂ))) (hr _ ⟨ha.1, h1⟩) hf.continuousAt⟩
  have l1 : LO cs χ m (fun a : (B → ℝ) × ℝ => Qb χ (a.1, 1)) (Po B ×ˢ Ioi (0 : ℝ)) (fun a => X (a.1, 1)) := lo_of_rfr k
  have l2 : LO cs χ m (fun a : (B → ℝ) × ℝ => Qb χ (a.1, 1)) (Po B ×ˢ Ioi (0 : ℝ)) (fun a => fl Φ ((a.2 : ℂ) * Complex.I) (X (a.1, 1))) := by
    refine lo_of_rfr (R := R) fun a ha => ?_
    have hm : Continuous fun a : (B → ℝ) × ℝ => (a.2 : ℂ) * Complex.I := by fun_prop
    obtain ⟨b1, b2⟩ := flow2 C.hM C.hR C.hΦ C.hm (k a ha).1 (k a ha).2 hm.continuousAt (by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact ha.2)
    refine ⟨b1, b2.congr (Eventually.of_forall fun a' => funext fun i => Mm_Qb ?_ _ _)⟩
    unfold Mm; simp
  have m : (v, (1 : ℝ)) ∈ Po B ×ˢ Ioi (0 : ℝ) := ⟨hv, show (0 : ℝ) < 1 from one_pos⟩
  have hsp : ∀ a : (B → ℝ) × ℝ, Sp (fun a : (B → ℝ) × ℝ => Qb χ (a.1, 1)) a := fun a => sp_comp (f := fun v : B → ℝ => (v, a.2)) (z := a.1) (by fun_prop) (sp_v (χ := χ) a.1 one_ne_zero)
  exact l2.uniq C.hM hSo (Po_convex.prod (convex_Ioi 0)).isPreconnected (fun a ha => hsp a) l1 m
    (LO.sub (f := fun v : B → ℝ => (v, (1 : ℝ))) (z := v) C.hM hSo hSo l2 l1 (by fun_prop) m m (sp_v (χ := χ) v one_ne_zero) (Eventually.of_forall fun v' => by
      show fl Φ (((1 : ℝ) : ℂ) * Complex.I) (X (v', 1)) = X (v', 1)
      rw [Complex.ofReal_one, one_mul, fl_I C.h0])) (v, s) ⟨hv, hs⟩

theorem sp_qs (a : (B → ℂ) × ℝ) : Sp (qs (B := B)) a := sp_comp (f := fun w : B → ℂ => (w, a.2)) (z := a.1) (by fun_prop) (sp_qs' a.1 a.2)

/-- the lift over the segments from the real points to the points near `w₀` -/
theorem segs (C : Cx cs χ m R Φ) {X : (B → ℝ) × ℂ → Reg cs} (hX : LO cs χ m (Qb χ) (Po B ×ˢ RH) X) (hr : ∀ a ∈ Po B ×ˢ RH, RFr (χ := χ) (m := m) R (Qb χ) X a) {w₀ : B → ℂ} (hw : w₀ ∈ TO B) :
    ∃ δ > 0, ∃ K : (B → ℂ) × ℝ → Reg cs, LO cs χ m qs (Metric.ball w₀ δ ×ˢ Ioo (-1 : ℝ) 2) K ∧ (∀ w ∈ Metric.ball w₀ δ, K (w, 0) = X (rp w, 1)) ∧ ∀ v : B → ℝ, re2c v ∈ Metric.ball w₀ δ → K (re2c v, 1) = X (v, 1) := by
  obtain ⟨r, hr0, L, hL, hLr⟩ := loc C hX hr (u₀ := rp w₀) hw
  set κ : ℝ := r / (4 * (‖w₀‖ + 1)) with hκ
  have hn : 0 < ‖w₀‖ + 1 := by positivity
  have hκ0 : 0 < κ := by positivity
  have hκ1 : 2 * κ * (‖w₀‖ + 1) = r / 2 := by rw [hκ]; field_simp; ring
  set δ : ℝ := min (r / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  let h : (B → ℂ) × ℝ → B → ℂ := fun a => qs (a.1, κ * a.2)
  have hhc : Continuous h := qs_cont.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  have hhm : ∀ a ∈ Metric.ball w₀ δ ×ˢ Ioo (-1 : ℝ) 2, h a ∈ Metric.ball (re2c (rp w₀)) r := by
    rintro ⟨w, s⟩ ⟨hw1, hs1, hs2⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr0]
    intro j
    have a1 : ‖w - w₀‖ < δ := by rw [← dist_eq_norm]; exact hw1
    have a2 : |(w j).re - (w₀ j).re| < r / 2 := by
      have : |((w - w₀) j).re| ≤ ‖w - w₀‖ := (Complex.abs_re_le_norm _).trans (norm_le_pi_norm (w - w₀) j)
      rw [Pi.sub_apply, Complex.sub_re] at this
      exact this.trans_lt (a1.trans_le (min_le_left _ _))
    have a3 : |(w j).im| ≤ ‖w₀‖ + 1 := by
      have b1 : |(w j).im| ≤ ‖w‖ := (Complex.abs_im_le_norm _).trans (norm_le_pi_norm w j)
      have b2 : ‖w‖ ≤ ‖w₀‖ + ‖w - w₀‖ := by have := norm_add_le w₀ (w - w₀); rwa [add_sub_cancel] at this
      have b3 := a1.trans_le (min_le_right (r / 2) 1)
      linarith
    have a4 : |κ * s| ≤ 2 * κ := by
      rw [abs_mul, abs_of_pos hκ0]
      have : |s| ≤ 2 := abs_le.2 ⟨by linarith, hs2.le⟩
      nlinarith
    have e : h (w, s) j - re2c (rp w₀) j = (((w j).re - (w₀ j).re : ℝ) : ℂ) + ((κ * s * (w j).im : ℝ) : ℂ) * Complex.I := by
      show ((w j).re : ℂ) + ((κ * s : ℝ) : ℂ) * (Complex.I * ((w j).im : ℂ)) - (((w₀ j).re : ℝ) : ℂ) = _
      push_cast; ring
    rw [dist_eq_norm, e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have a5 : |κ * s| * |(w j).im| ≤ 2 * κ * (‖w₀‖ + 1) := mul_le_mul a4 a3 (abs_nonneg _) (by positivity)
    rw [hκ1] at a5
    linarith
  have hμ : (0 : ℝ) < (((κ⁻¹ : ℝ) : ℂ) * Complex.I).im := by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity
  refine ⟨δ, hδ0, fun a => fl Φ (((κ⁻¹ : ℝ) : ℂ) * Complex.I) (L (h a)), lo_of_rfr (R := R) fun a ha => ?_, fun w hw1 => ?_, fun v hv => ?_⟩
  · obtain ⟨b1, b2⟩ := hL _ (hhm a ha)
    obtain ⟨b3, b4⟩ := flow2 C.hM C.hR C.hΦ C.hm (ContinuousAt.comp (g := L) (f := h) b1 hhc.continuousAt) (RFr.comp (f := h) b2 hhc.continuousAt) (μ := fun _ => ((κ⁻¹ : ℝ) : ℂ) * Complex.I) continuousAt_const hμ
    refine ⟨b3, b4.congr (Eventually.of_forall fun a' => funext fun i => ?_)⟩
    show Mm _ (((a'.1 i).re : ℂ) + ((κ * a'.2 : ℝ) : ℂ) * (Complex.I * ((a'.1 i).im : ℂ))) = ((a'.1 i).re : ℂ) + (a'.2 : ℂ) * (Complex.I * ((a'.1 i).im : ℂ))
    have e1 : (((a'.1 i).re : ℂ) + ((κ * a'.2 : ℝ) : ℂ) * (Complex.I * ((a'.1 i).im : ℂ))).re = (a'.1 i).re := by simp
    have e2 : (((a'.1 i).re : ℂ) + ((κ * a'.2 : ℝ) : ℂ) * (Complex.I * ((a'.1 i).im : ℂ))).im = κ * a'.2 * (a'.1 i).im := by simp
    unfold Mm
    rw [e1, e2]
    have e3 : ((κ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ0.ne'
    push_cast
    field_simp
  · have e : h (w, 0) = re2c (rp w) := by show qs (w, κ * 0) = _; rw [mul_zero, qs_zero]
    have h2 := hhm (w, 0) ⟨hw1, by norm_num⟩
    rw [e] at h2
    obtain ⟨b1, b2⟩ := hLr _ h2
    show fl Φ _ (L (h (w, 0))) = _
    rw [e, b2]; exact fix C hX hr b1 (inv_pos.2 hκ0)
  · have e : h (re2c v, 1) = re2c v := qs_real _ _
    have h2 := hhm (re2c v, 1) ⟨hv, by norm_num⟩
    rw [e] at h2
    obtain ⟨b1, b2⟩ := hLr _ h2
    show fl Φ _ (L (h (re2c v, 1))) = _
    rw [e, b2]; exact fix C hX hr b1 (inv_pos.2 hκ0)

/-- **the full tube**: a lift `F` of the identity over `{Re w_j > 0}` that is the joined lift on the family -/
theorem tube_lift (C : Cx cs χ m R Φ) (e₀ : Reg cs) {X : (B → ℝ) × ℂ → Reg cs} (hX : LO cs χ m (Qb χ) (Po B ×ˢ RH) X) (hr : ∀ a ∈ Po B ×ˢ RH, RFr (χ := χ) (m := m) R (Qb χ) X a) :
    ∃ F : (B → ℂ) → Reg cs, LO cs χ m (fun w => w) (TO B) F ∧ ∀ a ∈ Po B ×ˢ RH, F (Qb χ a) = X a := by
  have h1 : ∀ w₀ : TO B, ∃ (δ : ℝ) (K : (B → ℂ) × ℝ → Reg cs), 0 < δ ∧ LO cs χ m qs (Metric.ball w₀.1 δ ×ˢ Ioo (-1 : ℝ) 2) K ∧ (∀ w ∈ Metric.ball w₀.1 δ, K (w, 0) = X (rp w, 1)) ∧ ∀ v : B → ℝ, re2c v ∈ Metric.ball w₀.1 δ → K (re2c v, 1) = X (v, 1) := fun w₀ => by
    obtain ⟨δ, a1, K, a2, a3, a4⟩ := segs C hX hr w₀.2
    exact ⟨δ, K, a1, a2, a3, a4⟩
  choose δ K hδ hK hK0 hKr using h1
  have hj : Continuous fun w : B → ℂ => (w, (1 : ℝ)) := by fun_prop
  have hK1 : ∀ i, LO cs χ m (fun w => w) (Metric.ball i.1 (δ i)) (fun w => K i (w, 1)) := fun i => by
    have := LO.comp (f := fun w : B → ℂ => (w, (1 : ℝ))) (T := Metric.ball i.1 (δ i)) (hK i) (Metric.isOpen_ball.prod isOpen_Ioo) Metric.isOpen_ball hj.continuousOn fun w hw => ⟨hw, by norm_num⟩
    rw [show (qs (B := B) ∘ fun w : B → ℂ => (w, (1 : ℝ))) = fun w => w from funext qs_one] at this
    exact this
  obtain ⟨F, hF, hFe⟩ := glue_open (cs := cs) (χ := χ) (m := m) (q := fun w : B → ℂ => w) e₀ (fun i : TO B => Metric.ball i.1 (δ i)) (fun i w => K i (w, 1)) (fun i => Metric.isOpen_ball) hK1 fun i j w hi hj' => by
    have ho : IsOpen (Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j)) := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hSo : IsOpen ((Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j)) ×ˢ Ioo (-1 : ℝ) 2) := ho.prod isOpen_Ioo
    have hSc : IsPreconnected ((Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j)) ×ˢ Ioo (-1 : ℝ) 2) := (((convex_ball _ _).inter (convex_ball _ _)).prod (convex_Ioo _ _)).isPreconnected
    have l1 := (hK i).mono (S' := (Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j)) ×ˢ Ioo (-1 : ℝ) 2) fun a ha => ⟨ha.1.1, ha.2⟩
    have l2 := (hK j).mono (S' := (Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j)) ×ˢ Ioo (-1 : ℝ) 2) fun a ha => ⟨ha.1.2, ha.2⟩
    have m : (w, (0 : ℝ)) ∈ (Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j)) ×ˢ Ioo (-1 : ℝ) 2 := ⟨⟨hi, hj'⟩, by norm_num⟩
    have hev : ∀ᶠ w' in 𝓝 w, w' ∈ Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j) := ho.eventually_mem ⟨hi, hj'⟩
    exact l1.uniq C.hM hSo hSc (fun a ha => sp_qs a) l2 m (LO.sub (f := fun w : B → ℂ => (w, (0 : ℝ))) (z := w) C.hM hSo hSo l1 l2 (by fun_prop) m m (sp_qs' w 0) (hev.mono fun w' hw' => (hK0 i w' hw'.1).trans (hK0 j w' hw'.2).symm))
      (w, 1) ⟨⟨hi, hj'⟩, by norm_num⟩
  have hF' : LO cs χ m (fun w => w) (TO B) F := hF.mono fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, Metric.mem_ball_self (hδ _)⟩
  have hreal : ∀ v ∈ Po B, F (re2c v) = X (v, 1) := fun v hv => by
    have hm : re2c v ∈ TO B := hv
    have hb : re2c v ∈ Metric.ball (re2c v) (δ ⟨re2c v, hm⟩) := Metric.mem_ball_self (hδ _)
    exact (hFe ⟨re2c v, hm⟩ (re2c v) hb).trans (hKr ⟨re2c v, hm⟩ v hb)
  refine ⟨F, hF', ?_⟩
  have hSo : IsOpen (Po B ×ˢ RH) := Po_open.prod RH_open
  have hmp : MapsTo (Qb χ) (Po B ×ˢ RH) (TO B) := fun a ha j => by
    unfold Qb
    split_ifs
    · exact ha.1 j
    · rw [Complex.re_mul_ofReal]; exact mul_pos ha.2 (ha.1 j)
  have l1 : LO cs χ m (Qb χ) (Po B ×ˢ RH) (fun a => F (Qb χ a)) := LO.comp (f := Qb χ) hF' TO_open hSo (Qb_cont cs χ).continuousOn hmp
  have h1 : one B ∈ Po B := fun j => one_pos
  have m : (one B, (1 : ℂ)) ∈ Po B ×ˢ RH := ⟨h1, show (0 : ℝ) < (1 : ℂ).re by simp⟩
  have hev : ∀ᶠ v in 𝓝 (one B), v ∈ Po B := Po_open.eventually_mem h1
  exact l1.uniq C.hM hSo (Po_convex.prod RH_convex).isPreconnected (fun a ha => sp_Q (RH_ne ha.2)) hX m
    (LO.sub (f := fun v : B → ℝ => (v, (1 : ℂ))) (z := one B) C.hM hSo hSo l1 hX (by fun_prop) m m (sp_v _ one_ne_zero) (hev.mono fun v hv => by
      show F (Qb χ (v, 1)) = _
      rw [Qb_one]; exact hreal v hv))

end Eight

section Nine

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {H H' : (B → ℝ) → Set ℝ} {ε ε' : (B → ℝ) → ℝ} {x x' : (B → ℝ) × ℂ → Reg cs} {v₀ : B → ℝ} {y : ℂ → Reg cs} {N : ℂ → (B → ℂ) →L[ℂ] (B → ℂ)}

theorem real_Sn (ho : Odd m) (s : ℝ) : (s : ℂ) ∈ Sn m (Am m) := ⟨by simpa using Am_pos, lm_real ho s⟩

/-- at each real `σ` the joined lift is the chamber point -/
theorem joined_at (C : Cm cs χ m ω p R ψ Φ) (E : EndL cs χ m p (Am m) H ε x) {X : (B → ℝ) × ℂ → Reg cs} (hX : LO cs χ m (Pm χ) (Po B ×ˢ Sig m) X) (hXF : ∀ a ∈ Po B ×ˢ Sn m (Am m), X a = Fe Φ m H x a) {v : B → ℝ} (hv : v ∈ Po B) (s : ℝ) :
    AtP cs χ p v s (X (v, (s : ℂ))) := by
  have e₀ : Reg cs := X (v, 0)
  have hf : Continuous fun a : (B → ℝ) × ℝ => (a.1, (a.2 : ℂ)) := by fun_prop
  have hSo : IsOpen (Po B ×ˢ (univ : Set ℝ)) := Po_open.prod isOpen_univ
  have hSc : IsPreconnected (Po B ×ˢ (univ : Set ℝ)) := (Po_convex.prod convex_univ).isPreconnected
  have l1 := LO.comp (f := fun a : (B → ℝ) × ℝ => (a.1, (a.2 : ℂ))) hX (Po_open.prod (Sig_open m)) hSo hf.continuousOn fun a ha => ⟨ha.1, real_Sig m a.2⟩
  have l2 := chs_lo C e₀
  obtain ⟨u, hu, -⟩ := E.hHH v hv v hv
  have m1 : (v, (u : ℂ)) ∈ Wd (Am m) H ε := E.sub hv (Bx_real E.hA (Metric.mem_ball_self (E.hε v hv).1) hu)
  have m2 : (v, u) ∈ Po B ×ˢ (univ : Set ℝ) := ⟨hv, mem_univ _⟩
  have he : ∀ᶠ a : (B → ℝ) × ℝ in 𝓝 (v, u), (X ∘ fun a : (B → ℝ) × ℝ => (a.1, (a.2 : ℂ))) a = chs cs χ e₀ ψ a := by
    filter_upwards [(hf.continuousAt (x := (v, u))).eventually (E.op.eventually_mem m1), hSo.eventually_mem m2] with a a1 a2
    have h1 : X (a.1, (a.2 : ℂ)) = x (a.1, (a.2 : ℂ)) := (hXF _ ⟨a2.1, real_Sn C.ho a.2⟩).trans (Fe_x E C a1 (lm_real C.ho a.2))
    have h6 : AtP cs χ p a.1 a.2 (X (a.1, (a.2 : ℂ))) := by rw [h1]; exact E.real a.1 a.2 a1
    exact atp_uniq C h6 (chs_at C e₀ a2.1 a.2)
  obtain ⟨g, hg⟩ := l1.2 _ m2
  have hsp : ∀ a : (B → ℝ) × ℝ, Sp (Pm χ ∘ fun a : (B → ℝ) × ℝ => (a.1, (a.2 : ℂ))) a := fun a => sp_comp (f := fun v : B → ℝ => (v, a.2)) (z := a.1) (by fun_prop) (sp_Pv a.1 a.2)
  have h2 := l1.uniq C.hM hSo hSc (fun a _ => hsp a) l2 m2 (eq_sh hg he) (v, s) ⟨hv, mem_univ _⟩
  have h3 : X (v, (s : ℂ)) = chs cs χ e₀ ψ (v, s) := h2
  rw [h3]; exact chs_at C e₀ hv s

/-- the joined lift has real frames for the real family -/
theorem joined_rfr (C : Cm cs χ m ω p R ψ Φ) (E : EndL cs χ m p (Am m) H ε x) {X : (B → ℝ) × ℂ → Reg cs} (hX : LO cs χ m (Pm χ) (Po B ×ˢ Sig m) X) (hXF : ∀ a ∈ Po B ×ˢ Sn m (Am m), X a = Fe Φ m H x a) :
    ∀ a ∈ Po B ×ˢ Sig m, RFr (χ := χ) (m := m) R (Qr χ m) X a := by
  have h1 : one B ∈ Po B := fun j => one_pos
  have oF : IsOpen (Po B ×ˢ Sn m (Am m)) := Po_open.prod Sn_open
  have m1 : (one B, ((0 : ℝ) : ℂ)) ∈ Po B ×ˢ Sn m (Am m) := ⟨h1, real_Sn C.ho 0⟩
  have l : LO cs χ m (Qr χ m) (Po B ×ˢ Sig m) X := by
    have := lo_diag hX (d := cw χ m) cw_ne
    have e : (fun a j => cw χ m j * Pm χ a j) = Qr χ m := (funext Qr_cw).symm
    rwa [e] at this
  exact real_prop C.hM C.hR (Po_open.prod (Sig_open m)) (Po_convex.prod (Sig_convex m)).isPreconnected (fun a _ => sp_R a) l ⟨h1, real_Sig m 0⟩
    (RFr.of_eq (Fe_rfr E C m1).2 ((oF.eventually_mem m1).mono fun a ha => (hXF a ha).symm))

/-- the centre `σ_k = iπ(k - m/2)` of the facet number `k` -/
noncomputable def sg (m k : ℕ) : ℂ := ((((k : ℝ) - (m : ℝ) / 2) * Real.pi : ℝ) : ℂ) * Complex.I

theorem sg_im (k : ℕ) : (sg m k).im = ((k : ℝ) - (m : ℝ) / 2) * Real.pi := by unfold sg; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]

theorem sg_re (k : ℕ) : (sg m k).re = 0 := by unfold sg; rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]

/-- the sign of the white nodes on the facet number `k` -/
theorem lm_sg (k : ℕ) : lm m (sg m k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
  have h1 : Complex.exp (sg m k) = Complex.exp (Real.pi * Complex.I) ^ k * (Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) ^ m)⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; unfold sg; push_cast; ring
  have h2 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  unfold lm
  rw [h1, h2, Complex.exp_pi_mul_I]
  have h3 : Complex.I ^ m ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  push_cast
  field_simp

theorem sg_mem {k : ℕ} (hk : k ≤ m) {s : ℂ} (hs : |(s - sg m k).im| < Real.pi / 2) : s ∈ Sig m := by
  have p0 := Real.pi_pos
  rw [Complex.sub_im, sg_im, abs_lt] at hs
  have h1 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : (k : ℝ) ≤ m := by exact_mod_cast hk
  show |s.im| < (m + 1) * Real.pi / 2
  rw [abs_lt]
  constructor <;> nlinarith

/-- the numbers `1` (black), `e^(-σ_k)` (white) -/
noncomputable def dk (χ : Bicolouring cs) (m k : ℕ) (j : B) : ℂ := if χ.colour j = true then 1 else Complex.exp (-sg m k)

theorem dk_ne (k : ℕ) (j : B) : dk χ m k j ≠ 0 := by unfold dk; split_ifs; exacts [one_ne_zero, Complex.exp_ne_zero _]

/-- the open tube of the facet number `k` -/
def Uk (χ : Bicolouring cs) (m k : ℕ) : Set (B → ℂ) := {w | ∀ j, 0 < (dk χ m k j * w j).re}

theorem dk_cont (k : ℕ) : Continuous fun (w : B → ℂ) (j : B) => dk χ m k j * w j := by fun_prop

theorem Uk_open (k : ℕ) : IsOpen (Uk χ m k) := TO_open.preimage (dk_cont k)

theorem Uk_convex (k : ℕ) : Convex ℝ (Uk χ m k) := fun w hw w' hw' a b ha hb hab j => by
  have h1 := TO_convex (show (fun j => dk χ m k j * w j) ∈ TO B from hw) (show (fun j => dk χ m k j * w' j) ∈ TO B from hw') ha hb hab j
  have e : (a • (fun j => dk χ m k j * w j) + b • fun j => dk χ m k j * w' j) j = dk χ m k j * (a • w + b • w') j := by
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]; ring
  rw [e] at h1; exact h1

/-- **the full tube of the facet number `k`** -/
theorem facet_ex (C : Cm cs χ m ω p R ψ Φ) {X : (B → ℝ) × ℂ → Reg cs} (hX : LO cs χ m (Pm χ) (Po B ×ˢ Sig m) X) (hr : ∀ a ∈ Po B ×ˢ Sig m, RFr (χ := χ) (m := m) R (Qr χ m) X a) {k : ℕ} (hk : k ≤ m) :
    ∃ F : (B → ℂ) → Reg cs, LO cs χ m (fun w => w) (Uk χ m k) F ∧ ∀ v ∈ Po B, ∀ s : ℂ, |(s - sg m k).im| < Real.pi / 2 → F (Pm χ (v, s)) = X (v, s) := by
  have p0 := Real.pi_pos
  have h1 : one B ∈ Po B := fun j => one_pos
  have hmap : ∀ a ∈ Po B ×ˢ RH, (a.1, sg m k + Complex.log a.2) ∈ Po B ×ˢ Sig m := fun a ha => ⟨ha.1, sg_mem hk (by
    rw [add_sub_cancel_left, Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ha.2))⟩
  have hc : ∀ a ∈ Po B ×ˢ RH, ContinuousAt (fun a : (B → ℝ) × ℂ => (a.1, sg m k + Complex.log a.2)) a := fun a ha =>
    continuousAt_fst.prodMk (continuousAt_const.add (continuousAt_snd.clog (Or.inl ha.2)))
  let d : B → ℝ := fun j => if χ.colour j = true then 1 else (-1) ^ k
  have hd : ∀ j, d j ≠ 0 := fun j => by
    show (if χ.colour j = true then (1 : ℝ) else (-1) ^ k) ≠ 0
    split_ifs; exacts [one_ne_zero, pow_ne_zero _ (by norm_num)]
  have hY : ∀ a ∈ Po B ×ˢ RH, ContinuousAt (fun a : (B → ℝ) × ℂ => X (a.1, sg m k + Complex.log a.2)) a ∧ RFr (χ := χ) (m := m) R (Qb χ) (fun a : (B → ℝ) × ℂ => X (a.1, sg m k + Complex.log a.2)) a := fun a ha => by
    refine ⟨ContinuousAt.comp (g := X) (f := fun a : (B → ℝ) × ℂ => (a.1, sg m k + Complex.log a.2)) (hX.at (Po_open.prod (Sig_open m)) (hmap a ha)) (hc a ha), ?_⟩
    have h2 := RFr.diag C.hR (RFr.comp (f := fun a : (B → ℝ) × ℂ => (a.1, sg m k + Complex.log a.2)) (hr _ (hmap a ha)) (hc a ha)) hd
    refine h2.congr (((Po_open.prod RH_open).eventually_mem ha).mono fun b hb => ?_)
    funext j
    show (d j : ℂ) * Qb χ (b.1, lm m (sg m k + Complex.log b.2)) j = Qb χ b j
    have h3 : lm m (sg m k + Complex.log b.2) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * b.2 := by
      rw [← lm_sg (m := m) k]
      unfold lm
      rw [Complex.exp_add, Complex.exp_log (RH_ne hb.2)]; ring
    rw [h3]
    show (((if χ.colour j = true then (1 : ℝ) else (-1) ^ k) : ℝ) : ℂ) * (if χ.colour j = true then ((b.1 j : ℝ) : ℂ) else (((-1 : ℝ) ^ k : ℝ) : ℂ) * b.2 * ((b.1 j : ℝ) : ℂ)) = if χ.colour j = true then ((b.1 j : ℝ) : ℂ) else b.2 * ((b.1 j : ℝ) : ℂ)
    split_ifs
    · push_cast; ring
    · have h4 : (((-1 : ℝ) ^ k : ℝ) : ℂ) * (((-1 : ℝ) ^ k : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← pow_add, ← two_mul, pow_mul]; simp
      linear_combination (b.2 * ((b.1 j : ℝ) : ℂ)) * h4
  obtain ⟨F, hF, hFe⟩ := tube_lift C.toCx (X (one B, 0)) (lo_of_rfr (R := R) hY) fun a ha => (hY a ha).2
  refine ⟨fun w => F fun j => dk χ m k j * w j, ?_, fun v hv s hs => ?_⟩
  · have h2 := LO.comp (f := fun (w : B → ℂ) (j : B) => dk χ m k j * w j) hF TO_open (Uk_open k) (dk_cont k).continuousOn fun w hw => hw
    have h3 := lo_diag h2 (d := fun j => (dk χ m k j)⁻¹) fun j => inv_ne_zero (dk_ne k j)
    have e : (fun (a : B → ℂ) (j : B) => (dk χ m k j)⁻¹ * ((fun w : B → ℂ => w) ∘ fun (w : B → ℂ) (j : B) => dk χ m k j * w j) a j) = fun w => w := by
      funext w j; exact inv_mul_cancel_left₀ (dk_ne k j) _
    rw [e] at h3; exact h3
  · have h2 : (fun j => dk χ m k j * Pm χ (v, s) j) = Qb χ (v, Complex.exp (s - sg m k)) := by
      funext j
      unfold dk Pm Qb
      split_ifs
      · rw [one_mul]
      · rw [sub_eq_add_neg, Complex.exp_add]; ring
    have h3 : Complex.exp (s - sg m k) ∈ RH := by
      show 0 < (Complex.exp (s - sg m k)).re
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hs))
    have h4 : Complex.log (Complex.exp (s - sg m k)) = s - sg m k := Complex.log_exp (by linarith [(abs_lt.1 hs).1]) (by linarith [(abs_lt.1 hs).2])
    show F (fun j => dk χ m k j * Pm χ (v, s) j) = X (v, s)
    rw [h2, hFe _ ⟨hv, h3⟩]
    show X (v, sg m k + Complex.log (Complex.exp (s - sg m k))) = _
    rw [h4, add_sub_cancel]

/-- uniqueness over the tube of a facet -/
theorem facet_uniq (hM : IsIrreducible M) {k : ℕ} {F F' : (B → ℂ) → Reg cs} (h : LO cs χ m (fun w => w) (Uk χ m k) F) (h' : LO cs χ m (fun w => w) (Uk χ m k) F') (he : ∀ v ∈ Po B, F' (Pm χ (v, sg m k)) = F (Pm χ (v, sg m k))) :
    ∀ w ∈ Uk χ m k, F' w = F w := by
  have h1 : one B ∈ Po B := fun j => one_pos
  have hf : Continuous fun v : B → ℝ => Pm χ (v, sg m k) := Pm_cont.comp (by fun_prop)
  have m1 : ∀ v ∈ Po B, Pm χ (v, sg m k) ∈ Uk χ m k := fun v hv j => by
    show 0 < (dk χ m k j * Pm χ (v, sg m k) j).re
    unfold dk Pm
    split_ifs
    · rw [one_mul, Complex.ofReal_re]; exact hv j
    · show 0 < (Complex.exp (-sg m k) * (Complex.exp (sg m k) * ((v j : ℝ) : ℂ))).re
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul, Complex.ofReal_re]; exact hv j
  have hsp : ∀ w : B → ℂ, Sp (fun w : B → ℂ => w) w := fun w T hT u => by
    have h2 : (T : (B → ℂ) → B → ℂ) =ᶠ[𝓝 w] fun w => w := hT
    have h3 : fderiv ℂ (T : (B → ℂ) → B → ℂ) w = ContinuousLinearMap.id ℂ _ := by rw [h2.fderiv_eq]; exact fderiv_id'
    rw [T.fderiv] at h3
    rw [h3]; rfl
  exact h'.uniq hM (Uk_open k) (Uk_convex k).isPreconnected (fun w _ => hsp w) h (m1 _ h1)
    (LO.sub (f := fun v : B → ℝ => Pm χ (v, sg m k)) (z := one B) hM (Uk_open k) (Uk_open k) h' h hf.continuousAt (m1 _ h1) (m1 _ h1) (sp_Pv (one B) (sg m k)) ((Po_open.eventually_mem h1).mono he))

end Nine

section Unit

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem base_odd (cs : CoxeterSystem M W) (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) {m : ℕ} (ho : Odd m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p) :
    ∃ x : (B → ℝ) × ℂ → Reg cs, LO cs χ m (Pm χ) (Po B ×ˢ Sig m) x ∧ (∀ v ∈ Po B, ∀ s : ℝ, AtP cs χ p v s (x (v, (s : ℂ)))) ∧
      (∀ x', LO cs χ m (Pm χ) (Po B ×ˢ Sig m) x' → (∀ v ∈ Po B, AtP cs χ p v 0 (x' (v, 0))) → ∀ a ∈ Po B ×ˢ Sig m, x' a = x a) ∧
      ∀ k ≤ m, ∃ F : (B → ℂ) → Reg cs, LO cs χ m (fun w => w) (Uk χ m k) F ∧ (∀ v ∈ Po B, ∀ s : ℂ, |(s - sg m k).im| < Real.pi / 2 → F (Pm χ (v, s)) = x (v, s)) ∧
        ∀ F', LO cs χ m (fun w => w) (Uk χ m k) F' → (∀ v ∈ Po B, F' (Pm χ (v, sg m k)) = x (v, sg m k)) → ∀ w ∈ Uk χ m k, F' w = F w := by
  have p0 := Real.pi_pos
  obtain ⟨R, ψ, Φ, C⟩ := cm_ex cs χ hM ho hω hp
  obtain ⟨v₀, y, N, hv₀, hy, hyr⟩ := SLICEM.slice_ex hM h2 χ ho hω hp
  have Y : Sl cs χ m p v₀ y N := ⟨hv₀, hy, hyr⟩
  obtain ⟨H, ε, z, E, hH⟩ := end_glue C (y 0) (A := Am m) Am_pos {I | ∃ r ≤ (0 : ℝ), I = Iio r} (by rintro I ⟨r, -, rfl⟩; exact ⟨isOpen_Iio, convex_Iio r⟩)
    (by rintro I ⟨r, -, rfl⟩ I' ⟨r', -, rfl⟩; obtain ⟨s, hs⟩ := exists_lt (min r r'); exact ⟨s, hs.trans_le (min_le_left _ _), hs.trans_le (min_le_right _ _)⟩) fun v₁ hv₁ => by
      obtain ⟨V, a1, a2, a3, r, x, a4, a5⟩ := ENDSM.end_minus cs χ ho.pos ho hM hω hp hv₁ (A := Am m) Am_pos
      have hs : Bx (Am m) V (Iio (min r 0)) ⊆ V ×ˢ {s : ℂ | s.re < r ∧ |s.im| < Am m} := fun a ha => ⟨ha.1, lt_of_lt_of_le ha.2.1 (min_le_left _ _), ha.2.2⟩
      exact ⟨V, a1, a2, a3, _, ⟨min r 0, min_le_right _ _, rfl⟩, x, LO.mono a4 hs, fun v hv s h => a5 v hv s (lt_of_lt_of_le h (min_le_left _ _))⟩
  obtain ⟨H', ε', z', E', hH'⟩ := end_glue C (y 0) (A := Am m) Am_pos {I | ∃ r ≥ (0 : ℝ), I = Ioi r} (by rintro I ⟨r, -, rfl⟩; exact ⟨isOpen_Ioi, convex_Ioi r⟩)
    (by rintro I ⟨r, -, rfl⟩ I' ⟨r', -, rfl⟩; obtain ⟨s, hs⟩ := exists_gt (max r r'); exact ⟨s, (le_max_left _ _).trans_lt hs, (le_max_right _ _).trans_lt hs⟩) fun v₁ hv₁ => by
      obtain ⟨V, a1, a2, a3, r, x, a4, a5⟩ := ENDSM.end_plus cs χ ho.pos ho hM hω hp hv₁ (A := Am m) Am_pos
      have hs : Bx (Am m) V (Ioi (max r 0)) ⊆ V ×ˢ {s : ℂ | r < s.re ∧ |s.im| < Am m} := fun a ha => ⟨ha.1, lt_of_le_of_lt (le_max_left _ _) ha.2.1, ha.2.2⟩
      exact ⟨V, a1, a2, a3, _, ⟨max r 0, le_max_right _ _, rfl⟩, x, LO.mono a4 hs, fun v hv s h => a5 v hv s (lt_of_le_of_lt (le_max_left _ _) h)⟩
  obtain ⟨X, hX, hXF⟩ := joined C E E' Y hH hH'
  have hat : ∀ v ∈ Po B, ∀ s : ℝ, AtP cs χ p v s (X (v, (s : ℂ))) := fun v hv s => joined_at C E hX hXF hv s
  have hr := joined_rfr C E hX hXF
  have h1 : one B ∈ Po B := fun j => one_pos
  refine ⟨X, hX, hat, fun x' hx' h0 => ?_, fun k hk => ?_⟩
  · have m1 : (one B, (0 : ℂ)) ∈ Po B ×ˢ Sig m := ⟨h1, by have := real_Sig m 0; rwa [Complex.ofReal_zero] at this⟩
    have hSo : IsOpen (Po B ×ˢ Sig m) := Po_open.prod (Sig_open m)
    exact hx'.uniq hM hSo (Po_convex.prod (Sig_convex m)).isPreconnected (fun a _ => sp_P a) hX m1
      (LO.sub (f := fun v : B → ℝ => (v, (0 : ℂ))) (z := one B) hM hSo hSo hx' hX (by fun_prop) m1 m1 (sp_Pv (one B) 0) ((Po_open.eventually_mem h1).mono fun v hv => by
        have h5 := hat v hv 0
        rw [Complex.ofReal_zero] at h5
        exact atp_uniq C (h0 v hv) h5))
  · obtain ⟨F, hF, hFe⟩ := facet_ex C hX hr hk
    refine ⟨F, hF, hFe, fun F' hF' h0 => facet_uniq hM hF hF' fun v hv => (h0 v hv).trans (hFe v hv _ ?_).symm⟩
    rw [sub_self, Complex.zero_im, abs_zero]; positivity

end Unit

section Final

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the two forms of 'the chamber point with the values `P(v, s)`' -/
theorem chamber_iff (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p) (v : B → ℝ) (s : ℝ) (e : Reg cs) :
    IsChamberPt cs χ p v s e ↔ AtP cs χ p v s e := by
  have hF : ∀ j, Fam χ (v, (s : ℂ)) j = (((if χ.colour j = true then v j else Real.exp s * v j) : ℝ) : ℂ) := fun j => by
    unfold Fam; split_ifs <;> push_cast <;> rfl
  refine exists_congr fun y => and_congr_right fun hy => and_congr_right fun _ => forall_congr' fun j => ?_
  rw [ORTHM.edge_real cs hm hM hω hp (fun i => (hy i).le) j, hF, Complex.ofReal_inj]

theorem unitProof_BASEM : UNIT_BASEM := by
  intro B W _ _ M _ _ cs hM h2 χ m ho
  refine ⟨?_, fun ω hω p hp => ?_⟩
  · obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
    obtain ⟨p, q, E⟩ := EBm.ex (cs := cs) ho.pos hM χ hω
    exact ⟨ω, p, hω, E.bv, E.edge _ hω⟩
  obtain ⟨x, h1, h2', h3, h4⟩ := base_odd cs hM h2 χ ho hω hp
  have hi := chamber_iff cs hM χ ho.pos hω hp
  exact ⟨x, ⟨h1, fun v hv s => (hi v s _).2 (h2' v hv s), fun x' hx' h0 => h3 x' hx' fun v hv => (hi v 0 _).1 (h0 v hv)⟩, h4⟩

end Final

end BASEM
