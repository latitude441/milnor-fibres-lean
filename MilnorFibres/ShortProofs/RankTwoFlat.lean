/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.LocClosed
import Library.MilnorTools.PlanCloses
import MilnorFibres.ShortProofs.RankTwoForm
import MilnorFibres.ShortProofs.RankTwoQuotient

/-!
# Example 1.3, the coordinates and the flat map

From the paper on parking complexes and Milnor fibres of reflection groups, for the type `A_2` (two generators `a`, `b` with `m_ab = 3`) and the level `m = 2`.

(a) The coordinates `(z_1, z_2)` of the example exist: `V` is given by `z_2 = conj z_1`, and the simple reflections are `(z_1, z_2) ↦ (z_2, z_1)` and `(z_1, z_2) ↦ (ξ z_2, ξ⁻¹ z_1)` with `ξ³ = 1`.
(b) Each flat map of the level 2 is, in these coordinates, a real multiple of the printed map `q = (z_1⁴ + 2z_1 z_2³, z_2⁴ + 2z_1³ z_2)` (`flat_eq`).
(c) A positive multiple of a flat map is a flat map (`scale`).

HAND PROOF. (a) Let `ω = e^{2πi/3}` and send the simple roots to `(i, -i)` and `(iω, -iω²)`. For real coefficients the second coordinate is the conjugate of the first, and the two reflections have the stated form with `ξ = ω²`.
(b) A flat map `Q` is `W`-equivariant, homogeneous of degree `mh/2 + 1 = 4`, commutes with the conjugation, is `0` only at `0`, and its differential is invertible exactly at the regular points. In the coordinates it is `F = (f(z_1, z_2), f(z_2, z_1))` with a form `f` of degree 4, because it commutes with the first reflection. It commutes with
`(z_1, z_2) ↦ (ω² z_1, ω z_2)` too, so `f = x z_1⁴ + y z_1 z_2³`. At the point `(1, 1)` of a mirror the matrix of the differential has the entries `4x + y`, `3y`, and it is not invertible, so `(4x + y)² = 9y²`, that is `(x + y)(2x - y) = 0`. As `F(1, 1) ≠ 0`, `x + y ≠ 0`, so `y = 2x`. The point `(1, 1)` is real, so `F(1, 1) = (3x, 3x)` is
real and `x` is a real number, not `0`.
(c) Each of the defining properties is stable under multiplication by a positive number.

FIDELITY. `EVEN.IsQ` is the list of the properties of a flat map that the file on Theorem 1.2 uses. This file has no statement of the paper by itself; the file on the link with Theorem 1.2 uses it.

READER VERDICTS

- `MilnorFibres.RankTwoFlat.flat_eq`: WEAKER than the sentence of Section 11, item (7): every q of level 2 (`IsQ`) is, in the coordinates (z_1, z_2), one nonzero real number times the explicit map of Example 1.3. Missing: the four printed numbers 48, 96, 24, 72 (they are in `MilnorFibres.CountsForSThree.counts`); that such a q exists is a hypothesis (it is Proposition 6.1).
The reader is a separate AI reader. It read the Lean statements and their definitions without the printed text and without the proofs, and its reading was then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.RankTwoFlat
open F1 F16 CLFOLDOPP
open RankTwoQuotient (V2 q V refl P q_hom q_refl)
open MvPolynomial (eval)
open Topology Filter

/-! ### the third root of unity -/
/-- `ω = exp(2πi/3)` -/
def om : ℂ := ⟨-1 / 2, √3 / 2⟩
theorem s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem om_two : om ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
  have := s3
  rw [pow_two]; apply Complex.ext <;> simp [om] <;> nlinarith
theorem om_sum : om ^ 2 = -1 - om := by
  rw [om_two]; apply Complex.ext <;> simp [om]; norm_num
theorem om_cube : om ^ 3 = 1 := by
  linear_combination (om - 1) * om_sum
theorem om_conj : (starRingEnd ℂ) om = om ^ 2 := by rw [om_two]; apply Complex.ext <;> simp [om]
theorem om_ne : om ≠ 1 := fun h => by
  have := congrArg Complex.im h; simp [om] at this
theorem om_ne0 : om ≠ 0 := fun h => by have := om_cube; rw [h] at this; norm_num at this
theorem om_inv : om⁻¹ = om ^ 2 := by
  rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv]
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact om_cube)
theorem om_inv2 : (om ^ 2)⁻¹ = om := by rw [← om_inv, inv_inv]
theorem om_d : om - om ^ 2 ≠ 0 := fun h => by
  have h1 : om * (1 - om) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact om_ne0 h2
  · exact om_ne (by linear_combination -h2)

/-! ### the coordinates `(z_1, z_2)` -/
variable {B : Type} [Fintype B] [DecidableEq B] {a b : B}

/-- the coordinates: `α_a ↦ (i, -i)`, `α_b ↦ (iω, -iω²)` -/
def TT (a b : B) : (B → ℂ) →ₗ[ℂ] V2 where
  toFun z := (Complex.I * (z a + om * z b), -Complex.I * (z a + om ^ 2 * z b))
  map_add' z w := by ext <;> simp <;> ring
  map_smul' r z := by ext <;> simp <;> ring
/-- the inverse coordinates -/
def TS (a b : B) : V2 →ₗ[ℂ] (B → ℂ) where
  toFun w i := if i = a then (om ^ 2 * w.1 + om * w.2) / (Complex.I * (om ^ 2 - om)) else (w.1 + w.2) / (Complex.I * (om - om ^ 2))
  map_add' z w := by funext i; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> ring
  map_smul' r z := by funext i; simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem om_d' : om ^ 2 - om ≠ 0 := fun h => om_d (by linear_combination -h)

theorem TT_TS (hab : a ≠ b) (w : V2) : TT a b (TS a b w) = w := by
  have h1 := om_d; have h2 := om_d'; have hI := Complex.I_ne_zero
  have e : (om ^ 2 * w.1 + om * w.2) / (Complex.I * (om ^ 2 - om)) = -(om ^ 2 * w.1 + om * w.2) / (Complex.I * (om - om ^ 2)) := by
    rw [show Complex.I * (om ^ 2 - om) = -(Complex.I * (om - om ^ 2)) by ring, div_neg, neg_div]
  have h3 := om_cube
  refine Prod.ext ?_ ?_
  · simp only [TT, TS, LinearMap.coe_mk, AddHom.coe_mk, if_true, if_neg hab.symm, e]
    field_simp; ring_nf; linear_combination w.1 * mul_inv_cancel₀ h1
  · simp only [TT, TS, LinearMap.coe_mk, AddHom.coe_mk, if_true, if_neg hab.symm, e]
    field_simp; ring_nf; linear_combination w.2 * mul_inv_cancel₀ h1
theorem TS_TT (hB : ∀ i, i = a ∨ i = b) (hab : a ≠ b) (z : B → ℂ) : TS a b (TT a b z) = z := by
  have h1 := om_d; have h2 := om_d'; have hI := Complex.I_ne_zero
  have h3 := om_cube
  funext i
  rcases hB i with rfl | rfl
  · simp only [TT, TS, LinearMap.coe_mk, AddHom.coe_mk, if_true]
    have h4 : -om + om ^ 2 ≠ 0 := fun h => h2 (by linear_combination h)
    field_simp; ring_nf; linear_combination z i * mul_inv_cancel₀ h4
  · simp only [TT, TS, LinearMap.coe_mk, AddHom.coe_mk, if_neg hab.symm]
    field_simp; ring_nf; linear_combination z i * mul_inv_cancel₀ h1

/-- the coordinates as a linear homeomorphism -/
def T (hB : ∀ i, i = a ∨ i = b) (hab : a ≠ b) : (B → ℂ) ≃L[ℂ] V2 :=
  (LinearEquiv.ofLinear (TT a b) (TS a b) (LinearMap.ext (TT_TS hab)) (LinearMap.ext (TS_TT hB hab))).toContinuousLinearEquiv
variable (hB : ∀ i, i = a ∨ i = b) (hab : a ≠ b)
theorem T_eq (z : B → ℂ) : T hB hab z = (Complex.I * (z a + om * z b), -Complex.I * (z a + om ^ 2 * z b)) := rfl

/-- the conjugation of `V_ℂ` in the coordinates `(z_1, z_2)` -/
def sc (w : V2) : V2 := ((starRingEnd ℂ) w.2, (starRingEnd ℂ) w.1)
theorem mem_V (w : V2) : w ∈ V ↔ sc w = w := by
  constructor
  · intro h
    have h : w.2 = (starRingEnd ℂ) w.1 := h
    exact Prod.ext (by simp only [sc]; rw [h, Complex.conj_conj]) h.symm
  · intro h; exact (congrArg Prod.snd h).symm
theorem T_conj (z : B → ℂ) : T hB hab (fun i => (starRingEnd ℂ) (z i)) = sc (T hB hab z) := by
  have h4 : (starRingEnd ℂ) (om ^ 2) = om := by rw [← om_conj, Complex.conj_conj]
  simp only [T_eq, sc]
  refine Prod.ext ?_ ?_
  · simp only [map_mul, map_neg, map_add, Complex.conj_I, h4]; ring
  · simp only [map_mul, map_neg, map_add, Complex.conj_I, om_conj]
/-- `V` is the set of the real vectors -/
theorem T_real (z : B → ℂ) : (∀ i, (z i).im = 0) ↔ T hB hab z ∈ V := by
  rw [mem_V, ← T_conj, (T hB hab).injective.eq_iff, funext_iff]
  exact forall_congr' fun i => Complex.conj_eq_iff_im.symm

/-! ### the group and the form -/
variable {W : Type} {M : CoxeterMatrix B} [Group W]
include hB hab in
theorem univ_ab : (Finset.univ : Finset B) = {a, b} := by ext i; simpa using hB i
include hB hab in
theorem sum_ab {X : Type} [AddCommMonoid X] (f : B → X) : ∑ i, f i = f a + f b := by rw [univ_ab hB hab, Finset.sum_pair hab]

theorem form_self (i : B) : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 := F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i
theorem form_ab (h3 : M a b = 3) : F16.CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot b) = -(1 / 2) := by
  have : F16.CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot b) = -Real.cos (Real.pi / M a b) := by
    unfold F16.CoxeterMatrix.geometricForm simpleRoot
    simp
  rw [this, h3]; norm_num [Real.cos_pi_div_three]

include hB hab in
theorem gC_a (cs : CoxeterSystem M W) (h3 : M a b = 3) (z : B → ℂ) : LINEZ.gC cs (cs.simple a) z a = -z a + z b ∧ LINEZ.gC cs (cs.simple a) z b = z b := by
  have h1 := F16.Glue.geometricRepresentation_simple_apply cs a (simpleRoot a)
  have h2 := F16.Glue.geometricRepresentation_simple_apply cs a (simpleRoot b)
  rw [form_self] at h1
  rw [form_ab h3] at h2
  have e : ∀ i, LINEZ.gC cs (cs.simple a) z i = z a * ((F16.CoxeterSystem.geometricRepresentation cs (cs.simple a) (simpleRoot a) i : ℝ) : ℂ) + z b * ((F16.CoxeterSystem.geometricRepresentation cs (cs.simple a) (simpleRoot b) i : ℝ) : ℂ) := fun i => by
    simp only [LINEZ.gC, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    rw [sum_ab hB hab]; rfl
  rw [e, e, h1, h2]
  constructor <;> simp [simpleRoot, hab, hab.symm, Finsupp.single_apply] <;> ring

include hB hab in
/-- the first simple reflection is `(z_1, z_2) ↦ (z_2, z_1)` -/
theorem T_sa (cs : CoxeterSystem M W) (h3 : M a b = 3) (z : B → ℂ) : T hB hab (LINEZ.gC cs (cs.simple a) z) = refl 1 (T hB hab z) := by
  obtain ⟨h1, h2⟩ := gC_a hB hab cs h3 z
  rw [T_eq, T_eq, h1, h2]
  refine Prod.ext ?_ ?_
  · simp only [RankTwoQuotient.refl]; linear_combination (Complex.I * z b) * om_sum
  · simp only [RankTwoQuotient.refl, inv_one]; linear_combination (-Complex.I * z b) * om_sum
include hB hab in
/-- the second simple reflection is `(z_1, z_2) ↦ (ω² z_2, ω z_1)` -/
theorem T_sb (cs : CoxeterSystem M W) (h3 : M a b = 3) (z : B → ℂ) : T hB hab (LINEZ.gC cs (cs.simple b) z) = refl (om ^ 2) (T hB hab z) := by
  obtain ⟨h1, h2⟩ := gC_a (fun i => (hB i).symm) hab.symm cs ((M.symmetric b a).trans h3) z
  rw [T_eq, T_eq, h1, h2]
  refine Prod.ext ?_ ?_
  · simp only [RankTwoQuotient.refl]; linear_combination (Complex.I * z a) * om_sum + (Complex.I * z b * om) * om_cube
  · simp only [RankTwoQuotient.refl, om_inv2]; linear_combination (-Complex.I * z a) * om_sum

/-! ### a binary form of degree 4 with the symmetry of the first component -/
/-- a form of degree 4 in two variables, by its coefficients -/
theorem quartic {f : V2 → ℂ} (ha : AnalyticAt ℂ f 0) (hh : ∀ (r : ℂ) w, f (r • w) = r ^ 4 * f w) :
    ∃ c : Fin 5 → ℂ, ∀ u v : ℂ, f (u, v) = c 0 * u ^ 4 + c 1 * u ^ 3 * v + c 2 * u ^ 2 * v ^ 2 + c 3 * u * v ^ 3 + c 4 * v ^ 4 := by
  let L : (Fin 2 → ℂ) →L[ℂ] V2 := (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  have hL : AnalyticAt ℂ (fun x : Fin 2 → ℂ => f (L x)) 0 := by
    have h0 : AnalyticAt ℂ f (L 0) := by rw [map_zero]; exact ha
    exact h0.comp (L.analyticAt 0)
  obtain ⟨P, hP⟩ := NFEXP.hom_poly hL (d := 4) fun r z => by rw [map_smul, hh]
  have h1 : P.IsHomogeneous 4 := NCL.hom_of_eval fun x => by rw [← hP, ← hP, map_smul, hh]
  obtain ⟨l, hl⟩ := RankTwoForm.split (by norm_num) h1
  refine ⟨![l 0 0 * l 1 0 * l 2 0 * l 3 0,
    l 0 1 * l 1 0 * l 2 0 * l 3 0 + l 0 0 * l 1 1 * l 2 0 * l 3 0 + l 0 0 * l 1 0 * l 2 1 * l 3 0 + l 0 0 * l 1 0 * l 2 0 * l 3 1,
    l 0 1 * l 1 1 * l 2 0 * l 3 0 + l 0 1 * l 1 0 * l 2 1 * l 3 0 + l 0 1 * l 1 0 * l 2 0 * l 3 1 + l 0 0 * l 1 1 * l 2 1 * l 3 0 + l 0 0 * l 1 1 * l 2 0 * l 3 1 + l 0 0 * l 1 0 * l 2 1 * l 3 1,
    l 0 0 * l 1 1 * l 2 1 * l 3 1 + l 0 1 * l 1 0 * l 2 1 * l 3 1 + l 0 1 * l 1 1 * l 2 0 * l 3 1 + l 0 1 * l 1 1 * l 2 1 * l 3 0,
    l 0 1 * l 1 1 * l 2 1 * l 3 1], fun u v => ?_⟩
  have h2 := hP ![u, v]
  have h3 : L ![u, v] = (u, v) := rfl
  rw [h3, hl, map_prod, Fin.prod_univ_four] at h2
  simp only [RankTwoForm.ev_lin] at h2
  rw [h2]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- the symmetry leaves two coefficients -/
theorem quartic_sym {f : V2 → ℂ} (ha : AnalyticAt ℂ f 0) (hh : ∀ (r : ℂ) w, f (r • w) = r ^ 4 * f w) (hs : ∀ u v : ℂ, f (om ^ 2 * u, om * v) = om ^ 2 * f (u, v)) :
    ∃ x y : ℂ, ∀ u v : ℂ, f (u, v) = x * u ^ 4 + y * u * v ^ 3 := by
  obtain ⟨c, hc⟩ := quartic ha hh
  have h3 := om_cube
  have k : ∀ u v : ℂ, (c 1 * (om - om ^ 2)) * u ^ 3 * v + (c 2 * (1 - om ^ 2)) * u ^ 2 * v ^ 2 + (c 4 * (om - om ^ 2)) * v ^ 4 = 0 := fun u v => by
    have := hs u v
    rw [hc, hc] at this
    have e6 : om ^ 6 = 1 := by linear_combination (om ^ 3 + 1) * h3
    linear_combination this - (c 0 * u ^ 4 * (om ^ 5 + om ^ 2) + c 1 * u ^ 3 * v * (om ^ 4 + om) + c 2 * u ^ 2 * v ^ 2 * (om ^ 3 + 1) + c 3 * u * v ^ 3 * om ^ 2 + c 4 * v ^ 4 * om) * h3
  have k4 : c 4 = 0 := by
    have := k 0 1; norm_num at this
    exact this.resolve_right om_d
  have k1 := k 1 1; have k2 := k 1 (-1)
  rw [k4] at k1 k2
  have k5 : c 1 = 0 := by
    have : c 1 * (om - om ^ 2) = 0 := by linear_combination (k1 - k2) / 2
    exact (mul_eq_zero.1 this).resolve_right om_d
  have k6 : c 2 = 0 := by
    have : c 2 * (1 - om ^ 2) = 0 := by linear_combination (k1 + k2) / 2
    refine (mul_eq_zero.1 this).resolve_right fun h => om_ne ?_
    linear_combination om * h + h3
  exact ⟨c 0, c 3, fun u v => by rw [hc, k4, k5, k6]; ring⟩

/-! ### the flat map in the coordinates -/
section Flat
variable [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {Q : (B → ℂ) → B → ℂ}

theorem refl_refl (w : V2) : refl (om ^ 2) (refl 1 w) = (om ^ 2 * w.1, om * w.2) := by
  simp only [RankTwoQuotient.refl, om_inv2, inv_one, one_mul]

include hB hab in
/-- **an equivariant flat map of the level 2 for the type `A_2` is a real multiple of `q`** -/
theorem flat_eq (h3 : M a b = 3) (ho : χ.order = 3) (hQ : EVEN.IsQ cs χ 2 Q) : ∃ r : ℝ, r ≠ 0 ∧ ∀ z, T hB hab (Q z) = (r : ℂ) • q (T hB hab z) := by
  have hd : EVEN.deg χ 2 = 4 := by unfold EVEN.deg; rw [ho]
  set E := T hB hab with hE
  let F : V2 → V2 := fun w => E (Q (E.symm w))
  have Fh : ∀ (r : ℂ) w, F (r • w) = r ^ 4 • F w := fun r w => by
    show E (Q (E.symm (r • w))) = r ^ 4 • E (Q (E.symm w))
    rw [map_smul, hQ.hom, hd, map_smul]
  have Fa : AnalyticAt ℂ F 0 := by
    have h1 : AnalyticAt ℂ Q (E.symm 0) := hQ.ana _
    have h2 : AnalyticAt ℂ (fun w => Q (E.symm w)) 0 := h1.comp (E.symm.toContinuousLinearMap.analyticAt 0)
    exact (E.toContinuousLinearMap.analyticAt _).comp h2
  have es : ∀ (g : W) (ρ : V2 → V2), (∀ z, E (LINEZ.gC cs g z) = ρ (E z)) → ∀ w, F (ρ w) = ρ (F w) := fun g ρ h w => by
    have h1 := hQ.equi g (E.symm w)
    rw [EVMIL.wC_gC, EVMIL.wC_gC] at h1
    have h2 : LINEZ.gC cs g (E.symm w) = E.symm (ρ w) := by rw [E.eq_symm_apply, h, E.apply_symm_apply]
    rw [h2] at h1
    show E (Q (E.symm (ρ w))) = ρ (E (Q (E.symm w)))
    rw [h1, h]
  have F1 := es _ _ (T_sa hB hab cs h3)
  have F2 := es _ _ (T_sb hB hab cs h3)
  have Fc : ∀ w, F (sc w) = sc (F w) := fun w => by
    have h1 := hQ.real (E.symm w)
    have h2 : (fun i => (starRingEnd ℂ) (E.symm w i)) = E.symm (sc w) := by rw [E.eq_symm_apply, hE, T_conj, ← hE, E.apply_symm_apply]
    rw [h2] at h1
    show E (Q (E.symm (sc w))) = sc (E (Q (E.symm w)))
    rw [h1, hE, T_conj]
  have F0 : ∀ w, F w = 0 → w = 0 := fun w h => by
    have h1 : Q (E.symm w) = 0 := E.injective (by rw [map_zero]; exact h)
    have h2 := GLU.Q_zero hQ h1
    exact E.symm.injective (by rw [h2, map_zero])
  obtain ⟨x, y, hf⟩ := quartic_sym (f := fun w => (F w).1) (AnalyticAt.comp (g := Prod.fst) (f := F) (ContinuousLinearMap.fst ℂ ℂ ℂ |>.analyticAt _) Fa) (fun r w => by rw [Fh]; rfl) fun u v => by
    have h1 := F2 (refl 1 (u, v))
    rw [F1, refl_refl, refl_refl] at h1
    exact congrArg Prod.fst h1
  have hF : ∀ w, F w = (x * w.1 ^ 4 + y * w.1 * w.2 ^ 3, x * w.2 ^ 4 + y * w.2 * w.1 ^ 3) := fun w => by
    refine Prod.ext (hf w.1 w.2) ?_
    have h1 := congrArg Prod.fst (F1 w)
    simp only [RankTwoQuotient.refl, inv_one, one_mul] at h1
    rw [← h1]; exact hf w.2 w.1
  have hxy : x + y ≠ 0 := fun h => by
    have h1 := F0 (1, 1) (by rw [hF]; simp only [one_pow, mul_one, h]; rfl)
    exact one_ne_zero (congrArg Prod.fst h1)
  -- the differential at a point of a mirror
  have hdet : (4 * x + y) ^ 2 = (3 * y) ^ 2 := by
    by_contra hne
    set p := 4 * x + y with hp
    set r := 3 * y with hr
    have hn : p ^ 2 - r ^ 2 ≠ 0 := sub_ne_zero.2 hne
    let Lm : V2 →L[ℂ] V2 := (p • ContinuousLinearMap.fst ℂ ℂ ℂ + r • ContinuousLinearMap.snd ℂ ℂ ℂ).prod (r • ContinuousLinearMap.fst ℂ ℂ ℂ + p • ContinuousLinearMap.snd ℂ ℂ ℂ)
    let Li : V2 →L[ℂ] V2 := ((p / (p ^ 2 - r ^ 2)) • ContinuousLinearMap.fst ℂ ℂ ℂ + (-r / (p ^ 2 - r ^ 2)) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod ((-r / (p ^ 2 - r ^ 2)) • ContinuousLinearMap.fst ℂ ℂ ℂ + (p / (p ^ 2 - r ^ 2)) • ContinuousLinearMap.snd ℂ ℂ ℂ)
    let Le : V2 ≃L[ℂ] V2 := ContinuousLinearEquiv.equivOfInverse Lm Li (fun v => by
        refine Prod.ext ?_ ?_
        · simp [Lm, Li]; field_simp; ring
        · simp [Lm, Li]; field_simp; ring) (fun v => by
        refine Prod.ext ?_ ?_
        · simp [Lm, Li]; field_simp; ring
        · simp [Lm, Li]; field_simp; ring)
    have h1 : HasFDerivAt F Lm (1, 1) := by
      have hfst : HasFDerivAt (fun w : V2 => w.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (1, 1) := hasFDerivAt_fst
      have hsnd : HasFDerivAt (fun w : V2 => w.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) (1, 1) := hasFDerivAt_snd
      have k1 := ((hfst.pow 4).const_mul x).add ((hfst.const_mul y).mul (hsnd.pow 3))
      have k2 := ((hsnd.pow 4).const_mul x).add ((hsnd.const_mul y).mul (hfst.pow 3))
      have k := k1.prodMk k2
      have e : F = fun w : V2 => (x * w.1 ^ 4 + y * w.1 * w.2 ^ 3, x * w.2 ^ 4 + y * w.2 * w.1 ^ 3) := funext hF
      rw [e]
      convert k using 1
      refine ContinuousLinearMap.ext fun v => ?_
      refine Prod.ext ?_ ?_
      · simp [Lm, hp, hr]; ring
      · simp [Lm, hp, hr]; ring
    have h2 : HasFDerivAt Q ((E.trans (Le.trans E.symm) : (B → ℂ) ≃L[ℂ] (B → ℂ)) : (B → ℂ) →L[ℂ] (B → ℂ)) (E.symm (1, 1)) := by
      have e : Q = fun z => E.symm (F (E z)) := funext fun z => by simp [F]
      have k1 : HasFDerivAt F Lm (E (E.symm (1, 1))) := by rw [E.apply_symm_apply]; exact h1
      have k2 := (E.symm.hasFDerivAt (x := F (E (E.symm (1, 1))))).comp (E.symm (1, 1)) (k1.comp (E.symm (1, 1)) E.hasFDerivAt)
      rw [e]; exact k2
    have h4 : (fderiv ℂ Q (E.symm (1, 1))).IsInvertible := by rw [h2.fderiv]; exact ⟨_, rfl⟩
    have h5 := (hQ.inv _).1 h4
    refine h5 ⟨simpleRoot a, F44.Vert.simpleRoot_mem_aPos cs a⟩ (F8.Inv.isNonneg_simpleRoot a) ?_
    have h6 : E.symm (1, 1) = TS a b (1, 1) := rfl
    have h7 := om_d; have h8 := om_d'; have hI := Complex.I_ne_zero
    rw [h6, pr_apply, sum_ab hB hab, form_self, form_ab h3]
    simp only [TS, LinearMap.coe_mk, AddHom.coe_mk, if_true, if_neg hab.symm]
    have e : Complex.I * (om ^ 2 - om) = -(Complex.I * (om - om ^ 2)) := by ring
    rw [e]; push_cast; field_simp
    ring_nf; linear_combination (-2 * (om - om ^ 2)⁻¹) * om_sum
  have hy : y = 2 * x := by
    have h1 : (x + y) * (2 * x - y) = 0 := by linear_combination hdet / 8
    linear_combination -((mul_eq_zero.1 h1).resolve_left hxy)
  -- the coefficient is real
  have hx : (starRingEnd ℂ) x = x := by
    have h1 := Fc (1, 1)
    have h2 : sc (1, 1) = (1, 1) := by simp [sc]
    rw [h2, hF] at h1
    have h4 := congrArg Prod.fst h1
    simp only [sc, one_pow, mul_one, hy, map_add, map_mul, Complex.conj_ofNat] at h4
    linear_combination -h4 / 3
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 hx
  refine ⟨r, fun h => hxy (by rw [hy, hr, h]; simp), fun z => ?_⟩
  have h1 := hF (E z)
  have h2 : F (E z) = E (Q z) := by simp [F]
  rw [← h2, h1, hy, hr]
  refine Prod.ext ?_ ?_ <;> simp only [q, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
end Flat

/-! ### a positive multiple of a flat map is a flat map -/
theorem scale [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ} (hQ : EVEN.IsQ cs χ m Q) {r : ℝ} (hr : 0 < r) : EVEN.IsQ cs χ m fun z => (r : ℂ) • Q z := by
  have r0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine ⟨fun z => (show AnalyticAt ℂ ((r : ℂ) • Q) z from (hQ.ana z).const_smul), fun c z => by rw [hQ.hom, smul_comm], ?_, fun g z => ?_, fun z => ?_, fun z => ?_, fun z₀ h f => ?_, fun z h j => ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hQ.grow
    refine ⟨r * δ, mul_pos hr hδ, fun z => ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h z) hr.le
  · rw [hQ.equi, EVMIL.wC_gC, EVMIL.wC_gC, map_smul]
  · rw [hQ.real]; funext i; simp [Complex.conj_ofReal]
  · rw [← hQ.inv z]
    have h1 : fderiv ℂ (fun z => (r : ℂ) • Q z) z = (r : ℂ) • fderiv ℂ Q z := fderiv_fun_const_smul (hQ.ana z).differentiableAt _
    let D : (B → ℂ) ≃L[ℂ] (B → ℂ) := ContinuousLinearEquiv.smulLeft (Units.mk0 (r : ℂ) r0)
    have h2 : (r : ℂ) • fderiv ℂ Q z = (D : (B → ℂ) →L[ℂ] (B → ℂ)) ∘L fderiv ℂ Q z := by ext v; rfl
    rw [h1, h2]
    exact ContinuousLinearMap.isInvertible_equiv_comp
  · rw [hQ.sol z₀ h f]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun i => c i / r, hc.mono fun z hz => ?_⟩
      rw [hz]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    · rintro ⟨c, hc⟩
      refine ⟨fun i => c i * r, hc.mono fun z hz => ?_⟩
      rw [hz]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  · have h1 := hQ.chm z h j
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have := mul_pos hr h1
    calc (0 : ℝ) < _ := this
      _ = _ := by ring
end MilnorFibres.RankTwoFlat
end
#print axioms MilnorFibres.RankTwoFlat.flat_eq
