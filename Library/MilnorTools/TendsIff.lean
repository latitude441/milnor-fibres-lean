/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SecOConvex
public import Library.MilnorTools.FrameSymm
public import Library.MilnorTools.FrameNhds

@[expose] public section

/-!
# Rotation of the local forms at a vertex by a complex scalar

HAND PROOF. Let `h` be the Coxeter number, `κ = (mh + 2)/2` and `λ = e^(C/κ)`. The turned map of `P` is `x ↦ e^(C/κ_K) P(e^(-C/κ) x)`, with `κ_K` the number of the component. (1) A scaled solution and a multiple of a solution are solutions (`sol_T`).
The Euler flow of a solution is the multiplication by a scalar: the derivative of the quotient is 0 (`flow_vc`). (2) The real form is homogeneous, so a function is in the real form at `e` exactly if its turned function is in the real form at `λe` (`rl_iff`). The statement "the function tends to 0 at `z`" turns in the same way (`tends_iff`).
(3) `unitProof_ROT4`: so the decomposition statement at the vertex `ω_j` goes to the point `λ ω_j`. (4) `unitProof_ROTL`: the chain rule moves a local form at `z` with factor `t` to a local form at `λz` with factor `t e^(C/κ_K - C/κ)`.
(5) `unitProof_ROT3`: near `ω_j` the points of a narrow sector stay in the tubes along the arc from `ω_j` to `λ ω_j` (`near_sec`, `ratio`, `ang`). The two sides of the equation `q_l = ρ_l (q'_l ∘ p_c)` are homogeneous along this arc (`hom_arc`). So the equation holds at the end of the arc with the same constants `ρ_l`.
The bound on the imaginary part of `C` holds for `Im C = ± πm/2` because `h ≥ 2`. (6) `s4_rot` and `s3one_rot` are the two applications.

FIDELITY. This is a support file. It states no printed result of the paper.
-/


namespace VROT

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR)

open FUSSLINK (pcs pchi Comps em)

open HREALM (IsRealFormm)

open OBEDGE (tube)

open VEDGE (Dat IsLoc Sec Tends0)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `λ = e^(C/κ)`, `κ = (m h + 2)/2`. For `C = π i m / 2` this is `ζ^m`, `ζ = e^(i π/(m h + 2))`. -/
noncomputable def lam {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (C : ℂ) : ℂ := Complex.exp (C / (((m : ℂ) * (χ.order : ℂ) + 2) / 2))

/-- the turned map `P'(x) = e^(C/κ_K) P(e^(-C/κ) x)` -/
noncomputable def turn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (C : ℂ) (K : Set B) (P : (B → ℂ) → K → ℂ) : (B → ℂ) → K → ℂ := fun x => lam (pchi χ K) m C • P (lam χ m (-C) • x)

/-- the conclusion of `VEDGE.UNIT_S4` at a point `z` with the maps `p c` (there `z = ω_j`) -/
def S4At (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) {r : ℕ} (P : Fin r → Set B) (R : Reg cs → Set ((B → ℂ) → ℂ)) (R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)) (z : B → ℂ) (p : ∀ c, (B → ℂ) → P c → ℂ) : Prop :=
  ∀ᶠ x in 𝓝 z, ∀ e : Reg cs, vc cs e.1 = x → ∃ e' : ∀ c, Reg (pcs cs (P c)), (∀ c, vc (pcs cs (P c)) (e' c).1 = p c x) ∧
    (∀ f : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f c) (p c x)) → ((fun y => ∑ c, f c (p c y)) ∈ R e ↔ ∀ c, f c ∈ R' c (e' c))) ∧
    (∀ c, ∀ f ∈ R' c (e' c), (fun y => f (p c y)) ∈ R e) ∧
    (∀ f, IsSolm cs χ m f x → (Tends0 cs χ m z f x ↔ ∃ g : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (g c) (p c x)) ∧ ∀ᶠ y in 𝓝 x, f y = ∑ c, g c (p c y))) ∧
    ∀ f ∈ R e, (Tends0 cs χ m z f x ↔ ∃ g : ∀ c, (P c → ℂ) → ℂ, (∀ c, g c ∈ R' c (e' c)) ∧ ∀ᶠ y in 𝓝 x, f y = ∑ c, g c (p c y))

/-- `P` is a local form at `z` with a COMPLEX factor `τ`: the fields of `VEDGE.IsLoc` with `τ ≠ 0` in the place of `0 < t` -/
structure IsLocC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (K : Set B) (z : B → ℂ) (τ : ℂ) (P : (B → ℂ) → K → ℂ) : Prop where
  ne : τ ≠ 0
  an : AnalyticAt ℂ P z
  zero : P z = 0
  der : HasFDerivAt P (τ • CXV.prL cs K) z
  mir : ∀ᶠ x in 𝓝 z, ∀ b ∈ RR (pcs cs K), pr (F13.restrictMatrix M K) b (P x) = 0 ↔ pr M (em K b) x = 0
  sol : ∀ᶠ x in 𝓝 z, (∀ b ∈ RR cs, pr M b x ≠ 0) → ∀ f, IsSolm (pcs cs K) (pchi χ K) m f (P x) → IsSolm cs χ m (fun y => f (P y)) x
  eqv : ∀ g g' σ, LF.Eqv (CXV.aF cs m) (CXV.vF cs m) (CXV.incL K) (CXV.prL cs K) z g g' σ → ∀ᶠ x in 𝓝 z, P (g x) = g' (P x)

/-- **ROTATION OF THE LOCAL FORM**: a local form at `z` with the factor `t` gives by `turn` a local form at `λ z` with the factor `t e^(C/κ_K - C/κ)`. -/
def UNIT_ROTL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (K : Set B) (z : B → ℂ) (t : ℝ) (P : (B → ℂ) → K → ℂ),
    IsLoc cs χ m K z t P → ∀ C : ℂ, IsLocC cs χ m K (lam χ m C • z) ((t : ℂ) * (lam (pchi χ K) m C * lam χ m (-C))) (turn cs χ m C K P)

/-- **ROTATION OF (S4)**: the statement (S4) for the maps `p c` at `ω_j` gives the statement (S4) for the turned maps at `λ ω_j`, for each complex `C`. -/
def UNIT_ROT4 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (j : B) (r : ℕ) (P : Fin r → Set B) ω q ω' q' t p, Dat cs χ m j P ω q ω' q' t p →
    ∀ (u : B → ℂ), (∀ i, u i ≠ 0) → ∀ R, IsRealFormm cs χ m R → FLOWM.SpanOn cs u q R →
    ∀ R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ), (∀ c, IsRealFormm (pcs cs (P c)) (pchi χ (P c)) m (R' c)) → (∀ c, FLOWM.SpanOn (pcs cs (P c)) (fun l : P c => u l.1) (q' c) (R' c)) →
    S4At cs χ m P R R' (cv (ω j)) p → ∀ C : ℂ, S4At cs χ m P R R' (lam χ m C • cv (ω j)) fun c => turn cs χ m C (P c) (p c)

/-- **ROTATION OF (S3)**: `q_l = ρ_l (q'_l ∘ P_c)` on the sectors at `ω_j` gives the same equation with the SAME `ρ_l` for the turned maps on a sector `λ · Sec` at `λ ω_j`; this sector is in the tube of `W` and goes into the tube of `W_c`.
Condition: `|Im C| < π κ/2`, `π κ_c/2`. For `Im C = π m / 2` it is true (last clause). -/
def UNIT_ROT3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (j : B) (r : ℕ) (P : Fin r → Set B) ω q ω' q' t p, Dat cs χ m j P ω q ω' q' t p →
    (∀ ρ : ∀ c, P c → ℝ, (∀ k : ℝ, ∀ᶠ x in 𝓝 (cv (ω j)), x ∈ Sec M j k → x ∈ tube M ∧ ∀ c, p c x ∈ tube (F13.restrictMatrix M (P c)) ∧ ∀ l : P c, q l.1 x = (ρ c l : ℂ) * q' c l (p c x)) →
      ∀ C : ℂ, |C.im| < Real.pi / 2 * (((m : ℝ) * χ.order + 2) / 2) → (∀ c, |C.im| < Real.pi / 2 * (((m : ℝ) * (pchi χ (P c)).order + 2) / 2)) →
        ∃ k : ℝ, 0 < k ∧ ∀ᶠ x in 𝓝 (lam χ m C • cv (ω j)), lam χ m (-C) • x ∈ Sec M j k →
          x ∈ tube M ∧ ∀ c, turn cs χ m C (P c) (p c) x ∈ tube (F13.restrictMatrix M (P c)) ∧ ∀ l : P c, q l.1 x = (ρ c l : ℂ) * q' c l (turn cs χ m C (P c) (p c) x)) ∧
    Real.pi * m / 2 < Real.pi / 2 * (((m : ℝ) * χ.order + 2) / 2) ∧ ∀ c, Real.pi * m / 2 < Real.pi / 2 * (((m : ℝ) * (pchi χ (P c)).order + 2) / 2)

end VROT

namespace VROT

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR)

open FUSSLINK (pcs pchi Comps em)

open HREALM (IsRealFormm)

open OBEDGE (tube)

open VEDGE (Dat IsLoc Sec Tends0)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem kap_ne (χ : Bicolouring cs) (m : ℕ) : ((m : ℂ) * (χ.order : ℂ) + 2) / 2 ≠ 0 := by
  have : ((m : ℂ) * (χ.order : ℂ) + 2) / 2 = ((((m : ℝ) * (χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this]; exact Complex.ofReal_ne_zero.2 (by positivity)

theorem lam_mul (C : ℂ) : lam χ m C * lam χ m (-C) = 1 := by
  unfold lam; rw [← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]

theorem lam_mul' (C : ℂ) : lam χ m (-C) * lam χ m C = 1 := by rw [mul_comm, lam_mul]

theorem lam_ne (C : ℂ) : lam χ m C ≠ 0 := Complex.exp_ne_zero _

theorem lam_c {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ℂ) (x : V) : lam χ m C • lam χ m (-C) • x = x := by rw [smul_smul, lam_mul, one_smul]

theorem lam_c' {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ℂ) (x : V) : lam χ m (-C) • lam χ m C • x = x := by rw [smul_smul, lam_mul', one_smul]

theorem ee (C : ℂ) : Complex.exp C * Complex.exp (-C) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem tend (C : ℂ) (z : B → ℂ) : Tendsto (fun x : B → ℂ => lam χ m (-C) • x) (𝓝 (lam χ m C • z)) (𝓝 z) := by
  have h : Continuous fun x : B → ℂ => lam χ m (-C) • x := continuous_const_smul _
  have := h.tendsto (lam χ m C • z); rwa [lam_c'] at this

/-- multiples and scalings of a solution -/
theorem sol_T {f : (B → ℂ) → ℂ} {x : B → ℂ} (a l : ℂ) (h : IsSolm cs χ m f (l • x)) : IsSolm cs χ m (fun y => a * f (l • y)) x := by
  have h1 := HREALM.sol_sum (cs := cs) (χ := χ) (m := m) (Finset.univ : Finset Unit) (G := fun _ => fun y => f (l • y)) (z₀ := x) (fun _ => ENDSM.sol_scale l h) fun _ => a
  simpa using h1

section Flow

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem r_cong (hR : IsRealFormm cs χ m R) {e : Reg cs} {f g : (B → ℂ) → ℂ} (hf : f ∈ R e) (h : g =ᶠ[𝓝 (vc cs e.1)] f) : g ∈ R e := by
  obtain ⟨q, -, h2⟩ := hR.1 e
  have h3 := h2.self_of_nhds
  obtain ⟨b, hb⟩ := (h3 f).1 hf
  exact (h3 g).2 ⟨b, by filter_upwards [hb, h] with z h4 h5; rw [h5, h4]⟩

/-- the flow of the Euler field is the multiplication by `e^(C/κ)` -/
theorem flow_vc {X : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : FLOWM.IsFlowm cs χ m X Φ) (C : ℂ) (e : Reg cs) : vc cs (Φ (C, 0) e).1 = lam χ m C • vc cs e.1 := by
  set k : ℂ := C / (((m : ℂ) * (χ.order : ℂ) + 2) / 2) with hk
  let g : ℝ → B → ℂ := fun t => Complex.exp (-((t : ℂ) * k)) • vc cs (Φ (t • (C, (0 : ℂ))) e).1
  have hd : ∀ t, HasDerivAt g 0 t := fun t => by
    have h1 := hΦ.2.2.2.1 (C, 0) e t
    simp only [zero_smul, add_zero] at h1
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * k))) (Complex.exp (-((t : ℂ) * k)) * (-(1 * k))) t := (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const k).neg).cexp
    refine (h2.smul h1).congr_deriv ?_
    rw [smul_smul, ← add_smul]; simp [hk]
  have h1 : g 1 = g 0 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  have h2 : g 0 = vc cs e.1 := by show Complex.exp (-(((0 : ℝ) : ℂ) * k)) • vc cs (Φ ((0 : ℝ) • (C, (0 : ℂ))) e).1 = _; rw [zero_smul, hΦ.2.1]; simp
  have h3 : g 1 = Complex.exp (-k) • vc cs (Φ (C, 0) e).1 := by show Complex.exp (-(((1 : ℝ) : ℂ) * k)) • vc cs (Φ ((1 : ℝ) • (C, (0 : ℂ))) e).1 = _; rw [one_smul]; simp
  rw [← h2, ← h1, h3]
  show _ = Complex.exp k • _
  rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

/-- **the real form is homogeneous** -/
theorem rl (hR : IsRealFormm cs χ m R) {X : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : FLOWM.IsFlowm cs χ m X Φ) (hmv : CLFLOW.Moves cs R Φ (fun a => NormedSpace.exp (CLFLOW.gl a)))
    (C : ℂ) {e e' : Reg cs} (he : vc cs e'.1 = lam χ m C • vc cs e.1) {f : (B → ℂ) → ℂ} (hf : f ∈ R e) : (fun y => Complex.exp C * f (lam χ m (-C) • y)) ∈ R e' := by
  obtain ⟨f', h1, h2⟩ := hmv (C, 0) e f hf
  have e0 : Φ (C, 0) e = e' := CLFLOW.vc_ext cs (by rw [flow_vc hΦ, he])
  rw [e0] at h1
  refine r_cong hR h1 ?_
  have h3 : ∀ᶠ e₁ : Reg cs in 𝓝 e, f' (lam χ m C • vc cs e₁.1) = Complex.exp C * f (vc cs e₁.1) := by
    have ht : Tendsto (fun e₁ : Reg cs => (((C, 0) : ℂ × ℂ), e₁)) (𝓝 e) (𝓝 ((C, 0), e)) := (Continuous.prodMk continuous_const continuous_id).tendsto e
    filter_upwards [ht.eventually h2] with e₁ h
    rw [← flow_vc hΦ, h, CLFLOW.exp_scal]
  have h4 : ∀ᶠ z in 𝓝 (vc cs e.1), f' (lam χ m C • z) = Complex.exp C * f z := by
    have : 𝓝 (vc cs e.1) = map (CLMAXI.rv cs) (𝓝 e) := ((CLMAXI.rv_emb (cs := cs)).map_nhds_eq e).symm
    rw [this]; exact h3
  have h5 := (tend (χ := χ) (m := m) C (vc cs e.1)).eventually h4
  rw [← he] at h5
  filter_upwards [h5] with y hy
  rw [lam_c] at hy; exact hy.symm

theorem rl_iff (hR : IsRealFormm cs χ m R) {X : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : FLOWM.IsFlowm cs χ m X Φ) (hmv : CLFLOW.Moves cs R Φ (fun a => NormedSpace.exp (CLFLOW.gl a)))
    (C : ℂ) {e e' : Reg cs} (he : vc cs e'.1 = lam χ m C • vc cs e.1) (f : (B → ℂ) → ℂ) : f ∈ R e' ↔ (fun y => Complex.exp (-C) * f (lam χ m C • y)) ∈ R e := by
  constructor
  · intro h
    have := rl hR hΦ hmv (-C) (e := e') (e' := e) (by rw [he, lam_c']) h
    simpa only [neg_neg] using this
  · intro h
    have := rl hR hΦ hmv C he h
    have e1 : (fun y => Complex.exp C * (Complex.exp (-C) * f (lam χ m C • lam χ m (-C) • y))) = f := by
      funext y; rw [lam_c, ← mul_assoc, ee, one_mul]
    rwa [e1] at this

end Flow

theorem tends_T {z x : B → ℂ} {f : (B → ℂ) → ℂ} (C a : ℂ) (h : Tends0 cs χ m z f x) : Tends0 cs χ m (lam χ m C • z) (fun y => a * f (lam χ m (-C) • y)) (lam χ m C • x) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  have e : ∀ s : ℝ, lam χ m (-C) • (lam χ m C • z + (s : ℂ) • (lam χ m C • x - lam χ m C • z)) = z + (s : ℂ) • (x - z) := fun s => by
    rw [← smul_sub, smul_comm (s : ℂ), ← smul_add, lam_c']
  refine ⟨fun y => a * F (lam χ m (-C) • y), fun s hs hs1 => sol_T a _ (by rw [e]; exact h1 s hs hs1), ?_, ?_⟩
  · filter_upwards [(tend (χ := χ) (m := m) C x).eventually h2] with y hy
    show a * F _ = a * f _; rw [hy]
  · simp only [e]
    simpa using h3.const_mul a

theorem tends_iff {z x : B → ℂ} {f : (B → ℂ) → ℂ} (C : ℂ) : Tends0 cs χ m (lam χ m C • z) f (lam χ m C • x) ↔ Tends0 cs χ m z (fun y => Complex.exp (-C) * f (lam χ m C • y)) x := by
  constructor
  · intro h
    have := tends_T (-C) (Complex.exp (-C)) h
    rw [lam_c', lam_c'] at this
    simpa only [neg_neg] using this
  · intro h
    have := tends_T C (Complex.exp C) h
    have e1 : (fun y => Complex.exp C * (Complex.exp (-C) * f (lam χ m C • lam χ m (-C) • y))) = f := by
      funext y; rw [lam_c, ← mul_assoc, ee, one_mul]
    rwa [e1] at this

end Gen

theorem unitProof_ROT4 : UNIT_ROT4 := by
  intro B W _ _ M _ _ cs χ m j r P ω q ω' q' t p D u hu R hR hS R' hR' hS' h C
  obtain ⟨X, Φ, -, -, hΦ, hmv⟩ := FLOWM.unitProof_FLOWM B W M cs D.irr χ m D.hm ω D.wt q D.edge u hu R hR hS
  have F' : ∀ c, ∃ (X' : Reg (pcs cs (P c)) → P c → ℂ) (Φ' : ℂ × ℂ → Reg (pcs cs (P c)) → Reg (pcs cs (P c))), FLOWM.IsFlowm (pcs cs (P c)) (pchi χ (P c)) m X' Φ' ∧ CLFLOW.Moves (pcs cs (P c)) (R' c) Φ' (fun a => NormedSpace.exp (CLFLOW.gl a)) := fun c => by
    obtain ⟨X', Φ', -, -, h1, h2⟩ := FLOWM.unitProof_FLOWM _ _ _ (pcs cs (P c)) (D.comps.irr c) (pchi χ (P c)) m D.hm (ω' c) (D.wt' c) (q' c) (D.edge' c) (fun l => u l.1) (fun l => hu l.1) (R' c) (hR' c) (hS' c)
    exact ⟨X', Φ', h1, h2⟩
  filter_upwards [(tend (χ := χ) (m := m) C (cv (ω j))).eventually h] with x hx e he
  have v0 : vc cs (EXTENDM.ex (-C / (((m : ℂ) * (χ.order : ℂ) + 2) / 2)) e).1 = lam χ m (-C) • x := by rw [← he]; exact EXTENDM.ex_rv _ e
  obtain ⟨e0', a0, a1, a2, a3, a4⟩ := hx _ v0
  set e0 := EXTENDM.ex (-C / (((m : ℂ) * (χ.order : ℂ) + 2) / 2)) e
  have v1 : vc cs e.1 = lam χ m C • vc cs e0.1 := by rw [v0, lam_c, he]
  have hxx : lam χ m C • lam χ m (-C) • x = x := lam_c C x
  let e' : ∀ c, Reg (pcs cs (P c)) := fun c => EXTENDM.ex (C / (((m : ℂ) * ((pchi χ (P c)).order : ℂ) + 2) / 2)) (e0' c)
  have w0 : ∀ c, vc (pcs cs (P c)) (e' c).1 = lam (pchi χ (P c)) m C • vc (pcs cs (P c)) (e0' c).1 := fun c => EXTENDM.ex_rv _ (e0' c)
  have w1 : ∀ c, vc (pcs cs (P c)) (e' c).1 = turn cs χ m C (P c) (p c) x := fun c => by rw [w0, a0]; rfl
  let T : ∀ c, ((P c → ℂ) → ℂ) → (P c → ℂ) → ℂ := fun c g y => Complex.exp (-C) * g (lam (pchi χ (P c)) m C • y)
  let U : ∀ c, ((P c → ℂ) → ℂ) → (P c → ℂ) → ℂ := fun c g y => Complex.exp C * g (lam (pchi χ (P c)) m (-C) • y)
  have TU : ∀ c g, T c (U c g) = g := fun c g => by funext y; show Complex.exp (-C) * (Complex.exp C * g (_ • _ • y)) = _; rw [lam_c', ← mul_assoc, mul_comm (Complex.exp (-C)), ee, one_mul]
  have tR : ∀ c g, g ∈ R' c (e' c) ↔ T c g ∈ R' c (e0' c) := fun c g => by obtain ⟨X', Φ', h1, h2⟩ := F' c; exact rl_iff (hR' c) h1 h2 C (w0 c) g
  have tS : ∀ c g, IsSolm (pcs cs (P c)) (pchi χ (P c)) m g (turn cs χ m C (P c) (p c) x) → IsSolm (pcs cs (P c)) (pchi χ (P c)) m (T c g) (p c (lam χ m (-C) • x)) := fun c g hg => sol_T _ _ hg
  have uS : ∀ c g, IsSolm (pcs cs (P c)) (pchi χ (P c)) m g (p c (lam χ m (-C) • x)) → IsSolm (pcs cs (P c)) (pchi χ (P c)) m (U c g) (turn cs χ m C (P c) (p c) x) := fun c g hg => sol_T _ _ (by
    show IsSolm _ _ _ _ (lam (pchi χ (P c)) m (-C) • lam (pchi χ (P c)) m C • _); rw [lam_c']; exact hg)
  have pt : ∀ c (g : (P c → ℂ) → ℂ) y, Complex.exp (-C) * g (turn cs χ m C (P c) (p c) (lam χ m C • y)) = T c g (p c y) := fun c g y => by
    show _ * g (_ • p c (_ • _ • y)) = _; rw [lam_c']
  have pt' : ∀ c (g : (P c → ℂ) → ℂ) y, U c g (turn cs χ m C (P c) (p c) y) = Complex.exp C * g (p c (lam χ m (-C) • y)) := fun c g y => by
    show _ * g (_ • _ • p c (_ • y)) = _; rw [lam_c']
  have ex : ∀ (A A0 : ∀ c, ((P c → ℂ) → ℂ) → Prop), (∀ c g, A c g → A0 c (T c g)) → (∀ c g, A0 c g → A c (U c g)) → ∀ f : (B → ℂ) → ℂ,
      (∃ g : ∀ c, (P c → ℂ) → ℂ, (∀ c, A0 c (g c)) ∧ ∀ᶠ y in 𝓝 (lam χ m (-C) • x), Complex.exp (-C) * f (lam χ m C • y) = ∑ c, g c (p c y)) ↔
      ∃ g : ∀ c, (P c → ℂ) → ℂ, (∀ c, A c (g c)) ∧ ∀ᶠ y in 𝓝 x, f y = ∑ c, g c (turn cs χ m C (P c) (p c) y) := fun A A0 k1 k2 f => by
    constructor
    · rintro ⟨g, g1, g2⟩
      refine ⟨fun c => U c (g c), fun c => k2 c _ (g1 c), ?_⟩
      have := tend (χ := χ) (m := m) C (lam χ m (-C) • x)
      rw [lam_c] at this
      filter_upwards [this.eventually g2] with y hy
      rw [lam_c] at hy
      simp only [pt', ← Finset.mul_sum, ← hy]
      rw [← mul_assoc, ee, one_mul]
    · rintro ⟨g, g1, g2⟩
      refine ⟨fun c => T c (g c), fun c => k1 c _ (g1 c), ?_⟩
      have : Tendsto (fun y : B → ℂ => lam χ m C • y) (𝓝 (lam χ m (-C) • x)) (𝓝 x) := by
        have h : Continuous fun y : B → ℂ => lam χ m C • y := continuous_const_smul _
        have := h.tendsto (lam χ m (-C) • x); rwa [lam_c] at this
      filter_upwards [this.eventually g2] with y hy
      rw [hy, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => pt c (g c) y
  refine ⟨e', w1, fun f hf => ?_, fun c f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · rw [rl_iff hR hΦ hmv C v1]
    have e1 : (fun y => Complex.exp (-C) * ∑ c, f c (turn cs χ m C (P c) (p c) (lam χ m C • y))) = fun y => ∑ c, T c (f c) (p c y) := by
      funext y; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => pt c (f c) y
    rw [e1, a1 (fun c => T c (f c)) fun c => tS c _ (hf c)]
    exact forall_congr' fun c => (tR c _).symm
  · rw [rl_iff hR hΦ hmv C v1]
    have e1 : (fun y => Complex.exp (-C) * f (turn cs χ m C (P c) (p c) (lam χ m C • y))) = fun y => T c f (p c y) := funext fun y => pt c f y
    rw [e1]; exact a2 c _ ((tR c f).1 hf)
  · have b1 := tends_iff (cs := cs) (χ := χ) (m := m) (z := cv (ω j)) (x := lam χ m (-C) • x) (f := f) C
    rw [lam_c] at b1
    rw [b1, a3 _ (sol_T _ _ (by rw [lam_c]; exact hf))]
    exact ex (fun c g => IsSolm (pcs cs (P c)) (pchi χ (P c)) m g (turn cs χ m C (P c) (p c) x)) (fun c g => IsSolm (pcs cs (P c)) (pchi χ (P c)) m g (p c (lam χ m (-C) • x))) tS uS f
  · have b1 := tends_iff (cs := cs) (χ := χ) (m := m) (z := cv (ω j)) (x := lam χ m (-C) • x) (f := f) C
    rw [lam_c] at b1
    rw [b1, a4 _ ((rl_iff hR hΦ hmv C v1 f).1 hf)]
    exact ex (fun c g => g ∈ R' c (e' c)) (fun c g => g ∈ R' c (e0' c)) (fun c g => (tR c g).1) (fun c g hg => (tR c _).2 (by rw [TU]; exact hg)) f

theorem unitProof_ROTL : UNIT_ROTL := by
  intro B W _ _ M _ _ cs χ m K z t P L C
  have ht := tend (χ := χ) (m := m) C z
  have hp : ∀ b (a : ℂ) (x : B → ℂ), pr M b (a • x) = a * pr M b x := fun b a x => by rw [map_smul, smul_eq_mul]
  have hp' : ∀ b (a : ℂ) (x : K → ℂ), pr (F13.restrictMatrix M K) b (a • x) = a * pr (F13.restrictMatrix M K) b x := fun b a x => by rw [map_smul, smul_eq_mul]
  let l : (B → ℂ) →L[ℂ] (B → ℂ) := lam χ m (-C) • ContinuousLinearMap.id ℂ (B → ℂ)
  have hl : l (lam χ m C • z) = z := lam_c' C z
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 L.pos.ne') (mul_ne_zero (lam_ne _) (lam_ne _)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : AnalyticAt ℂ P (l (lam χ m C • z)) := by rw [hl]; exact L.an
    exact (analyticAt_const (v := lam (pchi χ K) m C)).smul (h1.comp (l.analyticAt _))
  · show _ • P (_ • _ • z) = 0; rw [lam_c', L.zero, smul_zero]
  · have h1 : HasFDerivAt P ((t : ℂ) • CXV.prL cs K) (l (lam χ m C • z)) := by rw [hl]; exact L.der
    refine ((h1.comp _ l.hasFDerivAt).const_smul (lam (pchi χ K) m C)).congr_fderiv ?_
    ext v i
    show lam (pchi χ K) m C * ((t : ℂ) * CXV.prL cs K (lam χ m (-C) • v) i) = _
    rw [map_smul]
    show lam (pchi χ K) m C * ((t : ℂ) * (lam χ m (-C) * CXV.prL cs K v i)) = ((t : ℂ) * (lam (pchi χ K) m C * lam χ m (-C))) * CXV.prL cs K v i
    ring
  · filter_upwards [ht.eventually L.mir] with x hx b hb
    have := hx b hb
    show pr _ b (_ • P _) = 0 ↔ _
    rw [hp', mul_eq_zero, or_iff_right (lam_ne _), this, hp, mul_eq_zero, or_iff_right (lam_ne _)]
  · filter_upwards [ht.eventually L.sol] with x hx hr f hf
    have h1 := hx (fun b hb => by rw [hp]; exact mul_ne_zero (lam_ne _) (hr b hb)) (fun u => f (lam (pchi χ K) m C • u)) (ENDSM.sol_scale _ hf)
    exact ENDSM.sol_scale (lam χ m (-C)) h1
  · intro g g' σ Q
    have Q' : LF.Eqv (CXV.aF cs m) (CXV.vF cs m) (CXV.incL K) (CXV.prL cs K) z g g' σ := ⟨Q.bij, Q.ga, Q.gv, by
      have := Q.gz; rw [map_smul] at this; exact smul_right_injective _ (lam_ne C) this, Q.gp, Q.ge⟩
    filter_upwards [ht.eventually (L.eqv g g' σ Q')] with x hx
    show _ • P (_ • g x) = g' (_ • P _)
    rw [← map_smul, hx, map_smul]

end VROT

namespace VROT

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR)

open FUSSLINK (pcs pchi Comps em)

open OBEDGE (tube)

open VEDGE (Dat IsLoc Sec)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section Num

/-- a number near the positive half line stays in the right half plane when it is turned by less than `π/2` -/
theorem turn_pos {b w : ℂ} {k θ : ℝ} (h1 : 0 < b.re) (h2 : |b.im| ≤ k * b.re) (hθ : |w.im| ≤ θ) (hθ2 : θ ≤ Real.pi) (hk : k < Real.cos θ) : 0 < (Complex.exp w * b).re := by
  rw [Complex.mul_re, Complex.exp_re, Complex.exp_im]
  have h3 : Real.cos θ ≤ Real.cos w.im := by rw [← Real.cos_abs w.im]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ2 hθ
  have h4 : Real.sin w.im * b.im ≤ k * b.re := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc |Real.sin w.im| * |b.im| ≤ 1 * |b.im| := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2
  have h5 : 0 < Real.cos w.im * b.re - Real.sin w.im * b.im := by nlinarith
  have h6 := mul_pos (Real.exp_pos w.re) h5
  linarith [h6, mul_assoc (Real.exp w.re) (Real.cos w.im) b.re, mul_assoc (Real.exp w.re) (Real.sin w.im) b.im, mul_sub (Real.exp w.re) (Real.cos w.im * b.re) (Real.sin w.im * b.im)]

/-- a number near `t a`, `a` in a sector -/
theorem near_sec {a b : ℂ} {t k : ℝ} (ht : 0 < t) (hk : 0 < k) (hk1 : k ≤ 1) (h1 : 0 < a.re) (h2 : |a.im| ≤ k * a.re) (h : ‖b - (t : ℂ) * a‖ ≤ t * (k / 4) * ‖a‖) : 0 < b.re ∧ |b.im| ≤ 3 * k * b.re := by
  have h3 : ‖a‖ ≤ 2 * a.re := by
    refine (Complex.norm_le_abs_re_add_abs_im a).trans ?_
    rw [abs_of_pos h1]; nlinarith
  have h4 : ‖b - (t : ℂ) * a‖ ≤ t * a.re * (k / 2) := h.trans (by nlinarith [mul_pos ht hk])
  have h5 := (Complex.abs_re_le_norm _).trans h4
  have h6 := (Complex.abs_im_le_norm _).trans h4
  rw [Complex.sub_re, Complex.re_ofReal_mul] at h5
  rw [Complex.sub_im, Complex.im_ofReal_mul] at h6
  have h7 := abs_le.1 h5
  have h8 := abs_le.1 h6
  have h9 := abs_le.1 h2
  have hta : 0 < t * a.re := mul_pos ht h1
  have g1 : t * a.re * (1 / 2) ≤ b.re := by nlinarith
  refine ⟨by nlinarith, abs_le.2 ⟨?_, ?_⟩⟩
  · nlinarith [mul_le_mul_of_nonneg_left h9.1 ht.le, mul_le_mul_of_nonneg_left g1 hk.le, mul_pos hta hk]
  · nlinarith [mul_le_mul_of_nonneg_left h9.2 ht.le, mul_le_mul_of_nonneg_left g1 hk.le, mul_pos hta hk]

end Num

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- a solution on the tube is homogeneous along an arc in the tube -/
theorem hom_arc {q : (B → ℂ) → ℂ} (hq : ∀ z ∈ tube M, IsSolm cs χ m q z) {C : ℂ} {y : B → ℂ} (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((s : ℂ) * (C / (((m : ℂ) * (χ.order : ℂ) + 2) / 2))) • y ∈ tube M) :
    q (lam χ m C • y) = Complex.exp C * q y := by
  set κ : ℂ := ((m : ℂ) * (χ.order : ℂ) + 2) / 2 with hκ
  have hκ0 : κ ≠ 0 := kap_ne χ m
  let γ : ℝ → B → ℂ := fun s => Complex.exp ((s : ℂ) * (C / κ)) • y
  let F : ℝ → ℂ := fun s => Complex.exp (-((s : ℂ) * C)) * q (γ s)
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F 0 s := fun s hs => by
    have h1 : IsSolm cs χ m q (γ s) := hq _ (h s hs)
    have a1 : HasDerivAt (fun s : ℝ => Complex.exp (-((s : ℂ) * C))) (Complex.exp (-((s : ℂ) * C)) * (-(1 * C))) s := (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const C).neg).cexp
    have a2 : HasDerivAt γ ((Complex.exp ((s : ℂ) * (C / κ)) * (1 * (C / κ))) • y) s := (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (C / κ)).cexp).smul_const y
    have a3 : HasDerivAt (fun s => q (γ s)) (fderiv ℂ q (γ s) ((Complex.exp ((s : ℂ) * (C / κ)) * (1 * (C / κ))) • y)) s := by
      have b1 : HasFDerivAt q ((fderiv ℂ q (γ s)).restrictScalars ℝ) (γ s) := h1.1.differentiableAt.hasFDerivAt.restrictScalars ℝ
      exact b1.comp_hasDerivAt s a2
    have a4 : fderiv ℂ q (γ s) ((Complex.exp ((s : ℂ) * (C / κ)) * (1 * (C / κ))) • y) = C * q (γ s) := by
      have e1 : (Complex.exp ((s : ℂ) * (C / κ)) * (1 * (C / κ))) • y = (C / κ) • γ s := by show _ = (C / κ) • _ • y; rw [smul_smul, one_mul, mul_comm]
      rw [e1, map_smul, h1.2.self_of_nhds.2, smul_eq_mul, ← hκ, ← mul_assoc, div_mul_cancel₀ _ hκ0]
    rw [a4] at a3
    refine (a1.mul a3).congr_deriv ?_
    ring
  have h1 := constant_of_has_deriv_right_zero (f := F) (a := 0) (b := 1) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have h2 : F 0 = q y := by show Complex.exp (-(((0 : ℝ) : ℂ) * C)) * q (Complex.exp (((0 : ℝ) : ℂ) * (C / κ)) • y) = _; simp
  have h3 : F 1 = Complex.exp (-C) * q (lam χ m C • y) := by show Complex.exp (-(((1 : ℝ) : ℂ) * C)) * q (Complex.exp (((1 : ℝ) : ℂ) * (C / κ)) • y) = _; rw [Complex.ofReal_one, one_mul, one_mul]; rfl
  rw [h2, h3] at h1
  rw [← h1, ← mul_assoc, ee, one_mul]

/-- **the ratio lemma**: near the point of a local form the root form of the image is `t` times the root form, up to a small multiple of itself -/
theorem ratio {K : Set B} {z : B → ℂ} {t : ℝ} {P : (B → ℂ) → K → ℂ} (L : IsLoc cs χ m K z t P) (l : K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ‖pr (F13.restrictMatrix M K) (simpleRoot l) (P y) - (t : ℂ) * pr M (simpleRoot l.1) y‖ ≤ ε * ‖pr M (simpleRoot l.1) y‖ := by
  let a : (B → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (pr M (simpleRoot l.1))
  let a' : (K → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (pr (F13.restrictMatrix M K) (simpleRoot l))
  let v : B → ℂ := cv (simpleRoot l.1)
  have hv : a v = 1 := by show pr M (simpleRoot l.1) (cv (simpleRoot l.1)) = 1; rw [CLSOL.pr_cv, CLSOL.one_RR cs (CLSOL.simple_RR cs l.1), Complex.ofReal_one]
  have hmir : ∀ᶠ y in 𝓝 z, a y = 0 → a' (P y) = 0 := L.mir.mono fun y hy h => (hy _ (CLSOL.simple_RR (pcs cs K) l)).2 (by rw [FUSSLINK.em_simple]; exact h)
  have hz : a z = 0 := by
    have := (L.mir.self_of_nhds _ (CLSOL.simple_RR (pcs cs K) l)).1 (by rw [L.zero, map_zero])
    rwa [FUSSLINK.em_simple] at this
  let φ : (B → ℂ) → ℂ := fun y => a' (P y) - (t : ℂ) * a y
  have hdz : a'.comp (fderiv ℂ P z) - (t : ℂ) • a = 0 := by
    rw [L.der.fderiv]; ext1 x
    show a' ((t : ℂ) • CXV.prL cs K x) - (t : ℂ) * a x = 0
    rw [map_smul, smul_eq_mul]
    have : a' (CXV.prL cs K x) = a x := CXV.prL_spec cs K l x
    rw [this, sub_self]
  set η : ℝ := ε / (‖v‖ + 1) with hη
  have hη0 : 0 < η := div_pos hε (by positivity)
  have hd : ∀ᶠ y in 𝓝 z, HasFDerivAt φ (a'.comp (fderiv ℂ P y) - (t : ℂ) • a) y ∧ ‖a'.comp (fderiv ℂ P y) - (t : ℂ) • a‖ ≤ η := by
    have c1 : ContinuousAt (fun y => a'.comp (fderiv ℂ P y) - (t : ℂ) • a) z := (continuousAt_const.clm_comp L.an.fderiv.continuousAt).sub continuousAt_const
    have c2 : ∀ᶠ y in 𝓝 z, ‖a'.comp (fderiv ℂ P y) - (t : ℂ) • a‖ < η := by
      exact Filter.Tendsto.eventually_lt_const (u := η) (v := ‖a'.comp (fderiv ℂ P z) - (t : ℂ) • a‖) (by rw [hdz, norm_zero]; exact hη0) c1.norm
    filter_upwards [c2, L.an.eventually_analyticAt] with y h1 h2
    exact ⟨(a'.hasFDerivAt.comp y h2.differentiableAt.hasFDerivAt).sub (a.hasFDerivAt.const_smul (t : ℂ)), h1.le⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and hmir)
  let π : (B → ℂ) → B → ℂ := fun y => y - a y • v
  have cπ : Continuous π := continuous_id.sub (a.continuous.smul continuous_const)
  have πz : π z = z := by show z - a z • v = z; rw [hz, zero_smul, sub_zero]
  have h1 : ∀ᶠ y in 𝓝 z, π y ∈ Metric.ball z δ := by
    have := cπ.tendsto z; rw [πz] at this; exact this.eventually (Metric.ball_mem_nhds z hδ)
  filter_upwards [h1, Metric.ball_mem_nhds z hδ] with y h2 h3
  have h4 : a (π y) = 0 := by show a (y - a y • v) = 0; rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
  have h5 : φ (π y) = 0 := by show a' (P (π y)) - (t : ℂ) * a (π y) = 0; rw [(hb _ h2).2 h4, h4, mul_zero, sub_zero]
  have h6 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := φ) (fun x hx => (hb x hx).1.1.hasFDerivWithinAt) (fun x hx => (hb x hx).1.2) (convex_ball z δ) h2 h3
  rw [h5, sub_zero] at h6
  refine h6.trans ?_
  have h7 : y - π y = a y • v := by show y - (y - a y • v) = _; abel
  rw [h7, norm_smul]
  have h8 : η * ‖v‖ ≤ ε := by rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
  calc η * (‖a y‖ * ‖v‖) = η * ‖v‖ * ‖a y‖ := by ring
    _ ≤ ε * ‖a y‖ := mul_le_mul_of_nonneg_right h8 (norm_nonneg _)

end Gen

theorem ang {C κ : ℂ} {k : ℝ} (hk : κ = ((k : ℝ) : ℂ)) (h0 : 0 < k) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : |((s : ℂ) * (C / κ)).im| ≤ |C.im| / k := by
  rw [hk, Complex.im_ofReal_mul, Complex.div_ofReal_im, abs_mul, abs_div, abs_of_pos h0, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (by positivity) hs.2

theorem unitProof_ROT3 : UNIT_ROT3 := by
  intro B W _ _ M _ _ cs χ m j r P ω q ω' q' t p D
  have kpos : ∀ n : ℕ, 0 < ((m : ℝ) * n + 2) / 2 := fun n => by positivity
  have kc : ∀ n : ℕ, ((m : ℂ) * (n : ℂ) + 2) / 2 = ((((m : ℝ) * n + 2) / 2 : ℝ) : ℂ) := fun n => by push_cast; ring
  have hsp : ∀ n : ℕ, 2 ≤ n → Real.pi * m / 2 < Real.pi / 2 * (((m : ℝ) * n + 2) / 2) := fun n hn => by
    have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h1 h2]
  refine ⟨fun ρ hρ C hC hC' => ?_, hsp _ (SGINST.two_le_order cs χ D.irr), fun c => hsp _ (SGINST.two_le_order (pcs cs (P c)) (pchi χ (P c)) (D.comps.irr c))⟩
  have ang2 : ∀ n : ℕ, |C.im| < Real.pi / 2 * (((m : ℝ) * n + 2) / 2) → 0 < Real.cos (|C.im| / (((m : ℝ) * n + 2) / 2)) ∧ |C.im| / (((m : ℝ) * n + 2) / 2) ≤ Real.pi := fun n h => by
    have h1 : |C.im| / (((m : ℝ) * n + 2) / 2) < Real.pi / 2 := (div_lt_iff₀ (kpos n)).2 h
    have h0 : 0 ≤ |C.im| / (((m : ℝ) * n + 2) / 2) := div_nonneg (abs_nonneg _) (kpos n).le
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩, by linarith [Real.pi_pos]⟩
  obtain ⟨a1, a2⟩ := ang2 _ hC
  have a3 := fun c => ang2 _ (hC' c)
  obtain ⟨k, k0, k1, k2, k3⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ 3 * k < Real.cos (|C.im| / (((m : ℝ) * χ.order + 2) / 2)) ∧ ∀ c, 3 * k < Real.cos (|C.im| / (((m : ℝ) * (pchi χ (P c)).order + 2) / 2)) := by
    have t0 : Tendsto (fun k : ℝ => 3 * k) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun k : ℝ => 3 * k) (𝓝 0) (𝓝 (3 * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have e1 : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := eventually_mem_nhdsWithin
    have e2 : ∀ᶠ k : ℝ in 𝓝[>] 0, k ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
    obtain ⟨k, h1, h2, h3, h4⟩ := (e1.and (e2.and ((t0.eventually (gt_mem_nhds a1)).and (eventually_all.2 fun c => t0.eventually (gt_mem_nhds (a3 c).1))))).exists
    exact ⟨k, h1, h2, h3, h4⟩
  refine ⟨k, k0, ?_⟩
  have hj : pr M (simpleRoot j) (cv (ω j)) = 1 := by
    rw [CLSOL.pr_cv]
    exact (congrArg (fun r : ℝ => (r : ℂ)) ((D.wt j j).trans (by simp))).trans Complex.ofReal_one
  have ev1 : ∀ᶠ y in 𝓝 (cv (ω j)), ‖pr M (simpleRoot j) y - 1‖ < k / 4 := by
    let a : (B → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (pr M (simpleRoot j))
    have c1 : Continuous fun y => ‖a y - 1‖ := (a.continuous.sub continuous_const).norm
    exact c1.continuousAt.eventually (gt_mem_nhds (by show ‖pr M (simpleRoot j) (cv (ω j)) - 1‖ < k / 4; rw [hj, sub_self, norm_zero]; positivity))
  have ev2 : ∀ᶠ y in 𝓝 (cv (ω j)), ∀ c, ∀ l : P c, ‖pr (F13.restrictMatrix M (P c)) (simpleRoot l) (p c y) - (t c : ℂ) * pr M (simpleRoot l.1) y‖ ≤ t c * (k / 4) * ‖pr M (simpleRoot l.1) y‖ :=
    eventually_all.2 fun c => eventually_all.2 fun l => ratio (D.loc c) l (mul_pos (D.loc c).pos (by positivity))
  filter_upwards [(tend (χ := χ) (m := m) C (cv (ω j))).eventually ((hρ k).and (ev1.and ev2))] with x hx hS
  obtain ⟨hx1, hx2, hx3⟩ := hx
  set y := lam χ m (-C) • x with hy
  have hxy : x = lam χ m C • y := by rw [hy, lam_c]
  obtain ⟨-, hx1⟩ := hx1 hS
  have cy : ∀ i, 0 < (pr M (simpleRoot i) y).re ∧ |(pr M (simpleRoot i) y).im| ≤ 3 * k * (pr M (simpleRoot i) y).re := fun i => by
    by_cases hi : i = j
    · subst hi
      have h1 := near_sec (a := 1) (b := pr M (simpleRoot i) y) (t := 1) (k := k) one_pos k0 k1 (by simp) (by simpa using k0.le) (by simpa using hx2.le)
      exact h1
    · obtain ⟨h1, h2⟩ := hS i hi
      exact ⟨h1, h2.trans (by nlinarith)⟩
  have arc : ∀ s ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((s : ℂ) * (C / (((m : ℂ) * (χ.order : ℂ) + 2) / 2))) • y ∈ tube M := fun s hs i => by
    rw [map_smul, smul_eq_mul]
    exact turn_pos (cy i).1 (cy i).2 (ang (kc _) (kpos _) hs) a2 k2
  have cp : ∀ c, ∀ l : P c, 0 < (pr (F13.restrictMatrix M (P c)) (simpleRoot l) (p c y)).re ∧ |(pr (F13.restrictMatrix M (P c)) (simpleRoot l) (p c y)).im| ≤ 3 * k * (pr (F13.restrictMatrix M (P c)) (simpleRoot l) (p c y)).re := fun c l => by
    have hl : l.1 ≠ j := fun h => (D.comps.cover l.1).2 ⟨c, l.2⟩ (by rw [h]; exact Finset.mem_singleton_self j)
    obtain ⟨h1, h2⟩ := hS l.1 hl
    exact near_sec (D.loc c).pos k0 k1 h1 h2 (hx3 c l)
  have arc' : ∀ c, ∀ s ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((s : ℂ) * (C / (((m : ℂ) * ((pchi χ (P c)).order : ℂ) + 2) / 2))) • p c y ∈ tube (F13.restrictMatrix M (P c)) := fun c s hs l => by
    rw [map_smul, smul_eq_mul]
    exact turn_pos (cp c l).1 (cp c l).2 (ang (kc _) (kpos _) hs) (a3 c).2 (k3 c)
  have one : ∀ w : ℂ, ((1 : ℝ) : ℂ) * w = w := fun w => by rw [Complex.ofReal_one, one_mul]
  refine ⟨?_, fun c => ⟨?_, fun l => ?_⟩⟩
  · have := arc 1 ⟨zero_le_one, le_rfl⟩; rw [one] at this; rw [hxy]; exact this
  · have := arc' c 1 ⟨zero_le_one, le_rfl⟩; rw [one] at this; exact this
  · have h1 := hom_arc (fun z hz => (D.edge.1 l.1).1 z hz) arc
    have h2 : q' c l (turn cs χ m C (P c) (p c) x) = Complex.exp C * q' c l (p c y) := hom_arc (fun z hz => ((D.edge' c).1 l).1 z hz) (arc' c)
    rw [← hxy] at h1
    rw [h1, h2, (hx1 c).2 l]; ring

end VROT

namespace VROT

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSLINK (pcs pchi)

open HREALM (IsRealFormm)

open OBEDGE (tube)

open VEDGE (Dat Sec)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

/-- the sectors near `ω_j` are in the tube -/
theorem unit_tube {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {j : B} {r : ℕ} {P : Fin r → Set B} {ω q ω' q' t p} (D : Dat cs χ m j P ω q ω' q' t p) (k : ℝ) :
    ∀ᶠ x in 𝓝 (cv (ω j)), x ∈ Sec M j k → x ∈ tube M := by
  have hj : pr M (simpleRoot j) (cv (ω j)) = 1 := by
    rw [CLSOL.pr_cv]
    exact (congrArg (fun r : ℝ => (r : ℂ)) ((D.wt j j).trans (by simp))).trans Complex.ofReal_one
  let a : (B → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (pr M (simpleRoot j))
  have c1 : Continuous fun y => (a y).re := Complex.continuous_re.comp a.continuous
  have h0 : 0 < (a (cv (ω j))).re := by show 0 < (pr M (simpleRoot j) (cv (ω j))).re; rw [hj]; simp
  filter_upwards [c1.continuousAt.eventually (lt_mem_nhds h0)] with x hx hS i
  by_cases hi : i = j
  · rw [hi]; exact hx
  · exact (hS i hi).1

theorem s4_rot (H : VEDGE.UNIT_S4) (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (j : B) (r : ℕ) (P : Fin r → Set B) (ω q ω' q' t p) (D : Dat cs χ m j P ω q ω' q' t p)
    (u : B → ℂ) (hu : ∀ i, u i ≠ 0) (R) (hR : IsRealFormm cs χ m R) (hS : FLOWM.SpanOn cs u q R) (R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)) (hR' : ∀ c, IsRealFormm (pcs cs (P c)) (pchi χ (P c)) m (R' c))
    (hS' : ∀ c, FLOWM.SpanOn (pcs cs (P c)) (fun l : P c => u l.1) (q' c) (R' c)) (C : ℂ) : S4At cs χ m P R R' (lam χ m C • cv (ω j)) fun c => turn cs χ m C (P c) (p c) :=
  unitProof_ROT4 B W M cs χ m j r P ω q ω' q' t p D u hu R hR hS R' hR' hS' (H B W M cs χ m j r P ω q ω' q' t p D u hu R hR hS R' hR' hS') C

theorem s3one_rot (H : VEDGE.UNIT_S3ONE) (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (j : B) (r : ℕ) (P : Fin r → Set B) (ω q ω' q' t p) (D : Dat cs χ m j P ω q ω' q' t p)
    (d : B → B → ℝ) (d' : ∀ c, P c → P c → ℝ) (hd : ENDSM.TDo cs χ m q d) (hd' : ∀ c, ENDSM.TDo (pcs cs (P c)) (pchi χ (P c)) m (q' c) (d' c)) (s : B → ℝ) (s' : ∀ c, P c → ℝ) (e : ℝ) (he : e ≠ 0) (h1 : ∀ l, 0 < s l) (h2 : ∀ c l, 0 < s' c l)
    (h3 : ∀ i l, i ≠ l → s l * (e * d i l) = 2 * Real.cos (Real.pi / M i l) * s i) (h4 : ∀ c (i l : P c), i ≠ l → s' c l * (e * d' c i l) = 2 * Real.cos (Real.pi / M i.1 l.1) * s' c i) :
    ∃ θ : Fin r → ℝ, (∀ c, 0 < θ c) ∧ Dat cs χ m j P ω q ω' q' (fun c => θ c * t c) (fun c x => (θ c : ℂ) • p c x) ∧ ∀ C : ℂ, |C.im| = Real.pi * m / 2 ∨ C.im = 0 → ∃ k : ℝ, 0 < k ∧ ∀ᶠ x in 𝓝 (lam χ m C • cv (ω j)), lam χ m (-C) • x ∈ Sec M j k →
      x ∈ tube M ∧ ∀ c, turn cs χ m C (P c) (fun x => (θ c : ℂ) • p c x) x ∈ tube (F13.restrictMatrix M (P c)) ∧ ∀ l : P c, (s l.1 : ℂ) * q l.1 x = (s' c l : ℂ) * q' c l (turn cs χ m C (P c) (fun x => (θ c : ℂ) • p c x) x) := by
  obtain ⟨θ, t1, t2, t3⟩ := H B W M cs χ m j r P ω q ω' q' t p D d d' hd hd' s s' e he h1 h2 h3 h4
  have D' : Dat cs χ m j P ω q ω' q' (fun c => θ c * t c) (fun c x => (θ c : ℂ) • p c x) := ⟨D.irr, D.hm, D.comps, D.wt, D.edge, D.wt', D.edge', t2⟩
  refine ⟨θ, t1, D', fun C hC => ?_⟩
  obtain ⟨g1, g2, g3⟩ := unitProof_ROT3 B W M cs χ m j r P ω q ω' q' _ _ D'
  have sne : ∀ l, (s l : ℂ) ≠ 0 := fun l => Complex.ofReal_ne_zero.2 (h1 l).ne'
  have pos : ∀ n : ℕ, 0 < Real.pi / 2 * (((m : ℝ) * n + 2) / 2) := fun n => mul_pos (by positivity) (by positivity)
  obtain ⟨k, k0, hk⟩ := g1 (fun c l => s' c l / s l.1) (fun k => by
    have ht := D'.loc
    filter_upwards [t3 k, unit_tube D' k] with x h5 h6 hS
    exact ⟨h6 hS, fun c => ⟨(h5 hS c).1, fun l => by
      have h7 := (h5 hS c).2 l
      rw [Complex.ofReal_div, div_mul_eq_mul_div, ← h7, mul_div_cancel_left₀ _ (sne _)]⟩⟩) C
    (by rcases hC with h | h <;> rw [h]; exacts [g2, by rw [abs_zero]; exact pos _]) (fun c => by rcases hC with h | h <;> rw [h]; exacts [g3 c, by rw [abs_zero]; exact pos _])
  refine ⟨k, k0, hk.mono fun x hx hS => ⟨(hx hS).1, fun c => ⟨((hx hS).2 c).1, fun l => ?_⟩⟩⟩
  rw [((hx hS).2 c).2 l, Complex.ofReal_div, div_mul_eq_mul_div, mul_div_cancel₀ _ (sne _)]

end VROT
