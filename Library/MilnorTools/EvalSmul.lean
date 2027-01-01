/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ConeDense
public import Library.MilnorTools.SegSwapE
public import Library.MilnorTools.InnerDvLast
public import Library.MilnorTools.InnerSmulSmul

@[expose] public section

/-!
# An invariant form with positive real part on the period cone, type D_n and odd level

HAND PROOF. (1) `modelD` gives the Euclidean model of the simple roots. `odd_base`: a library theorem gives the period homeomorphism and shows that its period
cone, in this model, is in the set to which the positivity theorem for `D_n` applies. That theorem gives an invariant form `f` of degree `D = m h + 2` with
positive real part on this set without 0; write it as a polynomial `P₀`. The period cone is stable under the group, the `D`-th roots of unity and positive
scalars, and with 0 it is closed.

(2) `Fe = ∑ x_k^D` in the standard coordinates has 0 as its only critical point (`Fe_good`). It is invariant because `D` is even, as `h = 2 (n - 1)` (`Fe_inv`).

(3) `pos_open`: on the compact slice of the cone by the unit sphere the real part of `P₀` has a positive minimum, so `P₀ + t Fe` has positive real part for
small `t`.

(4) `odddn`: take `P = P₀ + t Fe` with `t` small and outside the finite set of values for which `P` has a critical point other than 0. The map `ρ(z) =
P(z)^(-1/D) z`, with the principal branch as `Re P > 0`, is continuous, has its values in `P = 1`, commutes with the group and with the `D`-th roots of unity,
and is constant on rays.

FIDELITY. Support file: it states no printed result of a paper.
-/


set_option autoImplicit false

open Topology Filter Set

namespace SETCMP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FOLDU

open scoped InnerProductSpace

section Model

/-- the Gram matrix of the simple roots of `D_n` (Mathlib's Cartan matrix) is `-2 cos(π / M_ij)` for the Coxeter matrix `TYPED.coxD n` -/
theorem gramD {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) : ((CartanMatrix.D n i j : ℤ) : ℝ) = 2 * F16.CoxeterMatrix.geometricForm (TYPED.coxD n) (simpleRoot i) (simpleRoot j) := by
  rw [TYPED.formD]
  unfold TYPED.adj CartanMatrix.D
  simp only [Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem linkD {n : ℕ} (hn : 4 ≤ n) (p : Fin n → Prop) (hp : ∀ i j, p i → CartanMatrix.D n i j ≠ 0 → p j) (i j : Fin n) (hi : p i) : p j := by
  have h := (TYPED.irrD (N := n) (by omega)).2.preconnected i j
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hi
  | @cons x y z h w ih =>
    refine ih (hp _ _ hi fun h0 => ?_)
    have h1 := (gramD hn x y).symm.trans (congrArg (fun z : ℤ => (z : ℝ)) h0)
    have h2 : TYPED.adj n x y := by
      obtain ⟨hne, h3⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
      rcases h3 with h3 | h3
      · rw [TYPED.coxD_apply, if_neg hne] at h3
        by_contra h4; rw [if_neg h4] at h3; exact h3 rfl
      · rw [TYPED.coxD_apply, if_neg hne.symm] at h3
        by_contra h4; rw [if_neg fun h5 => h4 ((TYPED.adj_comm _ _).1 h5)] at h3; exact h3 rfl
    rw [TYPED.formD, if_neg (TYPED.adj_ne h2), if_pos h2] at h1
    norm_num at h1

/-- a Euclidean model of the simple roots of `D_n` -/
theorem modelD {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (TYPED.coxD n) W) :
    ∃ (a : Fin n → EuclideanSpace ℝ (Fin (Fintype.card (Fin n)))) (Φ : Set (EuclideanSpace ℝ (Fin (Fintype.card (Fin n))))),
      THMRED.Realizes (fun i j => ((CartanMatrix.D n i j : ℤ) : ℝ)) Φ a := by
  obtain ⟨φ, hφ⟩ := OBEDGE.ex_model cs
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let a : Fin n → EuclideanSpace ℝ (Fin (Fintype.card (Fin n))) := fun i => √2 • φ (simpleRoot i)
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  let ψ := φ.trans (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin (Fintype.card (Fin n)))) (√2) h2)
  have ha : a = ψ ∘ (Finsupp.basisSingleOne (R := ℝ) (ι := Fin n)) := by
    funext i; simp [a, ψ, simpleRoot]
  refine ⟨a, THMRED.latticeRoots a, THMRED.realizes_lattice (fun i j => ?_) (CartanMatrix.D_diag n) (fun i j h => CartanMatrix.D_off_diag_nonpos n i j h) ?_ ?_ (linkD hn)⟩
  · rw [gramD hn, ← hφ]
    simp only [a, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  · rw [ha]; exact (Finsupp.basisSingleOne (R := ℝ) (ι := Fin n)).linearIndependent.map' ψ.toLinearMap ψ.ker
  · rw [ha, Set.range_comp]
    have h3 := Submodule.map_span ψ.toLinearMap (Set.range (Finsupp.basisSingleOne (R := ℝ) (ι := Fin n)))
    rw [Module.Basis.span_eq, Submodule.map_top, LinearEquiv.range] at h3
    exact h3.symm

end Model

section Poly

variable {B : Type} [Fintype B]

theorem eval_smul {P : MvPolynomial B ℂ} {D : ℕ} (hP : P.IsHomogeneous D) (c : ℂ) (z : B → ℂ) : MvPolynomial.eval (c • z) P = c ^ D * MvPolynomial.eval z P := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i ∈ d.support, d i = D := by
    have := hP (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply] at this
    simpa [Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

/-- the map to the level `P = 1` along the ray -/
noncomputable def rho (P : MvPolynomial B ℂ) (D : ℕ) (z : B → ℂ) : B → ℂ := (MvPolynomial.eval z P) ^ (-(1 / (D : ℂ))) • z

theorem rho_val {P : MvPolynomial B ℂ} {D : ℕ} (hD : D ≠ 0) (hP : P.IsHomogeneous D) {z : B → ℂ} (h : 0 < (MvPolynomial.eval z P).re) : MvPolynomial.eval (rho P D z) P = 1 := by
  have h0 : MvPolynomial.eval z P ≠ 0 := fun h1 => by rw [h1] at h; simp at h
  have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hD
  unfold rho
  rw [eval_smul hP, ← Complex.cpow_nat_mul, show (D : ℂ) * -(1 / (D : ℂ)) = -1 by field_simp, Complex.cpow_neg_one, inv_mul_cancel₀ h0]

theorem rho_cont {P : MvPolynomial B ℂ} {D : ℕ} {K : Set (B → ℂ)} (h : ∀ z ∈ K, 0 < (MvPolynomial.eval z P).re) : ContinuousOn (rho P D) K := by
  unfold rho
  refine ContinuousOn.smul (ContinuousOn.cpow_const (MvPolynomial.continuous_eval P).continuousOn fun z hz => ?_) continuousOn_id
  exact Complex.mem_slitPlane_iff.2 (Or.inl (h z hz))

end Poly

end SETCMP

open Topology Filter Set

namespace SETCMP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open ODDPLAN (IsPkg IsSt)

open FOLDU

open scoped InnerProductSpace

section Inv

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ψ : Set E} {a : B → E}

theorem act_ex (hG : IsGram M a) (hΨ : IsRootSystem Ψ) (hs : IsSimpleSystem Ψ a) (w : W) :
    ∃ g ∈ reflGroup Ψ, ∀ v : B →₀ ℝ, g (Tr a v) = Tr a (F16.CoxeterSystem.geometricRepresentation cs w v) := by
  refine cs.simple_induction_left (p := fun w => ∃ g ∈ reflGroup Ψ, ∀ v : B →₀ ℝ, g (Tr a v) = Tr a (F16.CoxeterSystem.geometricRepresentation cs w v)) w ⟨1, one_mem _, fun v => by rw [map_one]; rfl⟩ fun w i ⟨g, hg, h⟩ => ?_
  refine ⟨refl (a i) * g, mul_mem (Subgroup.subset_closure ⟨a i, hs.mem i, rfl⟩) hg, fun v => ?_⟩
  rw [map_mul]
  show refl (a i) (g (Tr a v)) = _
  rw [h, refl_Tr (cs := cs) hG hΨ hs]; rfl

theorem TC_vc (v : (B →₀ ℝ) × (B →₀ ℝ)) : TC a (vc cs (toVC cs v)) = (Tr a v.1, Tr a v.2) := by
  rw [TC_apply]
  have h : ∀ i, vc cs (toVC cs v) i = (v.1 i : ℂ) + (v.2 i : ℂ) * Complex.I := fun i => rfl
  refine Prod.ext ?_ ?_ <;> · refine congrArg (Tr a) (funext fun i => ?_); rw [h]; simp

theorem cval_gen (b : E) (z : B → ℂ) : cval b (TC a z) = ∑ j, ((⟪b, a j⟫_ℝ : ℝ) : ℂ) * z j := by
  rw [cval_eq, TC_apply]
  simp only [Tr_apply, inner_sum, inner_smul_right]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← Complex.re_add_im (z j)]
  ring

theorem TC_inj (hs : IsSimpleSystem Ψ a) {z : B → ℂ} (h : TC a z = 0) : z = 0 := by
  rw [TC_apply] at h
  have h1 := Tr_inj hs ((congrArg Prod.fst h).trans (map_zero (Tr a)).symm)
  have h2 := Tr_inj hs ((congrArg Prod.snd h).trans (map_zero (Tr a)).symm)
  funext i
  exact Complex.ext (congrFun h1 i) (congrFun h2 i)

/-- a form on `E × E` in the coordinates of the simple roots -/
theorem poly_ex {D : ℕ} {f : E × E → ℂ} {S : Subring ℂ} (hf : THMRED.IsForm S D f) (a : B → E) : ∃ P : MvPolynomial B ℂ, P.IsHomogeneous D ∧ ∀ z, MvPolynomial.eval z P = f (TC a z) := by
  obtain ⟨k, b, P0, h0, -, h1⟩ := hf
  refine ⟨MvPolynomial.bind₁ (fun i => ∑ j, MvPolynomial.C ((⟪b i, a j⟫_ℝ : ℝ) : ℂ) * MvPolynomial.X j) P0, ?_, fun z => ?_⟩
  · have := h0.aeval (S := ℂ) (n := 1) (fun i => ∑ j, MvPolynomial.C ((⟪b i, a j⟫_ℝ : ℝ) : ℂ) * MvPolynomial.X j) fun i =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by simpa using (MvPolynomial.isHomogeneous_C B _).mul (MvPolynomial.isHomogeneous_X ℂ j)
    rwa [one_mul] at this
  · rw [h1]
    refine (MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) z _ P0).trans ?_
    show MvPolynomial.eval _ P0 = _
    congr 1
    refine congrArg _ (funext fun i => ?_)
    rw [cval_gen]
    show MvPolynomial.eval z _ = _
    simp

end Inv

section Dn

/-- the punctured cone `K_1 - 0` in the coordinates of the simple roots -/
def KC {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) : Set (B → ℂ) :=
  {z | z ≠ 0 ∧ ∃ e ∈ K1 cs χ st m Φ', vc cs e = z}

theorem rho_real {B : Type} [Fintype B] {P : MvPolynomial B ℂ} {D : ℕ} (hD : D ≠ 0) (hP : P.IsHomogeneous D) {z : B → ℂ} (h : 0 < (MvPolynomial.eval z P).re) {r : ℝ} (hr : 0 < r) :
    rho P D ((r : ℂ) • z) = rho P D z := by
  have h0 : MvPolynomial.eval z P ≠ 0 := fun h1 => by rw [h1] at h; simp at h
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hD
  unfold rho
  rw [eval_smul hP, ← Complex.ofReal_pow, Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 (pow_pos hr D).ne') h0), Complex.cpow_def_of_ne_zero h0,
    Complex.log_ofReal_mul (pow_pos hr D) h0, Real.log_pow, add_mul, Complex.exp_add, smul_smul]
  congr 1
  have h2 : ((((D : ℝ) * Real.log r : ℝ)) : ℂ) * -(1 / (D : ℂ)) = -((Real.log r : ℝ) : ℂ) := by push_cast; field_simp
  rw [h2, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hr]
  field_simp

/-- a form that is positive on a closed cone stays positive after a small change of the coefficients -/
theorem pos_open {B : Type} [Fintype B] {P : MvPolynomial B ℂ} {D : ℕ} (hP : P.IsHomogeneous D) {K : Set (B → ℂ)} (hK : IsClosed (insert 0 K)) (hs : ∀ r : ℝ, 0 < r → ∀ z ∈ K, (r : ℂ) • z ∈ K) (h0 : ∀ z ∈ K, z ≠ 0)
    (h : ∀ z ∈ K, 0 < (MvPolynomial.eval z P).re) (Q : MvPolynomial B ℂ) (hQ : Q.IsHomogeneous D) : ∃ ε > 0, ∀ t : ℂ, ‖t‖ < ε → ∀ z ∈ K, 0 < (MvPolynomial.eval z (P + MvPolynomial.C t * Q)).re := by
  let S : Set (B → ℂ) := insert 0 K ∩ Metric.sphere 0 1
  have hS : IsCompact S := (isCompact_sphere _ _).inter_left hK
  have hSK : ∀ z ∈ S, z ∈ K := fun z hz => by
    rcases hz.1 with h1 | h1
    · have := hz.2; rw [h1] at this; simp at this
    · exact h1
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (MvPolynomial.continuous_eval Q).continuousOn
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ z ∈ S, δ ≤ (MvPolynomial.eval z P).re := by
    rcases S.eq_empty_or_nonempty with h2 | h2
    · exact ⟨1, one_pos, fun z hz => by rw [h2] at hz; exact absurd hz (notMem_empty z)⟩
    · obtain ⟨z, hz, h3⟩ := hS.exists_isMinOn h2 (Complex.continuous_re.comp (MvPolynomial.continuous_eval P)).continuousOn
      exact ⟨_, h z (hSK z hz), fun y hy => h3 hy⟩
  refine ⟨δ / (|C| + 1), by positivity, fun t ht z hz => ?_⟩
  have hz0 := h0 z hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set u : B → ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) • z with hu
  have hu1 : u ∈ S := by
    refine ⟨Or.inr (hs _ (inv_pos.2 hr) z hz), ?_⟩
    rw [mem_sphere_zero_iff_norm, hu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hr).le, inv_mul_cancel₀ hr.ne']
  have hzu : z = ((‖z‖ : ℝ) : ℂ) • u := by
    rw [hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  have hPQ : (P + MvPolynomial.C t * Q).IsHomogeneous D := hP.add (by simpa using (MvPolynomial.isHomogeneous_C B t).mul hQ)
  rw [hzu, eval_smul hPQ, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  refine mul_pos (pow_pos hr D) ?_
  rw [map_add, map_mul, MvPolynomial.eval_C, Complex.add_re]
  have h3 : ‖t * MvPolynomial.eval u Q‖ < δ := by
    rw [norm_mul]
    have h4 : ‖MvPolynomial.eval u Q‖ ≤ |C| + 1 := ((hC u hu1).trans (le_abs_self C)).trans (by linarith)
    calc ‖t‖ * ‖MvPolynomial.eval u Q‖ ≤ ‖t‖ * (|C| + 1) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      _ < δ / (|C| + 1) * (|C| + 1) := mul_lt_mul_of_pos_right ht (by positivity)
      _ = δ := by field_simp
  have h5 := (abs_le.1 (Complex.abs_re_le_norm (t * MvPolynomial.eval u Q))).1
  linarith [h1 u hu1]

/-- the period cone of `D_n`, its symmetries, and an invariant form that is positive on it -/
theorem odd_base {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (TYPED.coxD n) W) (χ : Bicolouring cs) (m : ℕ) (hm : Odd m) (hm2 : 2 ≤ m) (st : Fin n → Fin n) (hst : IsSt cs χ st) :
    ∃ Φ' : VC cs ≃ₜ VC cs, EXTENDM.IsHolForm cs χ st m Φ' ∧
      (∀ w : W, ∀ z ∈ KC cs χ st m Φ', LINEZ.gC cs w z ∈ KC cs χ st m Φ') ∧
      (∀ ζ : ℂ, ζ ^ (m * χ.order + 2) = 1 → ∀ z ∈ KC cs χ st m Φ', ζ • z ∈ KC cs χ st m Φ') ∧
      (∀ r : ℝ, 0 < r → ∀ z ∈ KC cs χ st m Φ', (r : ℂ) • z ∈ KC cs χ st m Φ') ∧ IsClosed (insert 0 (KC cs χ st m Φ')) ∧ (KC cs χ st m Φ').Nonempty ∧
      ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (m * χ.order + 2) ∧ (∀ (w : W) z, MvPolynomial.eval (LINEZ.gC cs w z) P = MvPolynomial.eval z P) ∧
        ∀ z ∈ KC cs χ st m Φ', 0 < (MvPolynomial.eval z P).re := by
  have : Fact (4 ≤ n) := ⟨hn⟩
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hM : F16.IsIrreducible (TYPED.coxD n) := TYPED.irrD (by omega)
  obtain ⟨Φ', hH, hsc, ⟨e₁, he₁⟩, hin⟩ := setcmp.{0} cs hM χ m hm hm2 st hst
  obtain ⟨a, Ψ, hR⟩ := modelD hn cs
  have hG : IsGram (TYPED.coxD n) a := fun i j => (hR.gram i j).trans (gramD hn i j)
  have hs := hR.simple
  obtain ⟨l, hl, hlo⟩ := order_ex hG hR.root hs (THMRED.span_top hR.root hs hR.irred) χ
  have hcol : THMRED.IsCol (fun i j : Fin n => ((CartanMatrix.D n i j : ℤ) : ℝ)) χ.colour := fun i j hij h hc => h (by
    show ((CartanMatrix.D n i j : ℤ) : ℝ) = 0
    rw [gramD hn, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij hc, mul_zero])
  obtain ⟨f, hf, hfW, hfp⟩ := DNPOS.dnpos n m hm χ.colour hcol _ Ψ a hR l hl
  rw [hlo] at hf hfp
  obtain ⟨P, hP, hPf⟩ := poly_ex hf a
  set D := m * χ.order + 2 with hD
  have hD0 : D ≠ 0 := by omega
  have hinv : ∀ (w : W) z, MvPolynomial.eval (LINEZ.gC cs w z) P = MvPolynomial.eval z P := fun w z => by
    obtain ⟨v, rfl⟩ := LINEZ.vc_surj cs z
    obtain ⟨g, hg, h⟩ := act_ex (cs := cs) hG hR.root hs w
    rw [LINEZ.gC_vc', hPf, hPf, TC_vc, TC_vc, ← hfW g hg (Tr a v.1, Tr a v.2)]
    simp only [h]; rfl
  have hpos : ∀ z ∈ KC cs χ st m Φ', 0 < (MvPolynomial.eval z P).re := by
    rintro _ ⟨h0, e, he, rfl⟩
    rw [hPf]
    exact hfp _ (hin _ Ψ a hG hR.root hs e he) fun h => h0 (TC_inj hs h)
  have hvz : ∀ z ∈ KC cs χ st m Φ', ∀ c : ℂ, c ≠ 0 → c • z ≠ 0 := fun z hz c hc => smul_ne_zero hc hz.1
  have hW : ∀ w : W, ∀ z ∈ KC cs χ st m Φ', LINEZ.gC cs w z ∈ KC cs χ st m Φ' := by
    rintro w _ ⟨h0, e, he, rfl⟩
    refine ⟨fun h => h0 ?_, w • e, ?_, (LINEZ.gC_vc cs w e).symm⟩
    · have h1 : LINEZ.gC cs w⁻¹ (LINEZ.gC cs w (vc cs e)) = vc cs e := by rw [LINEZ.gC_vc, LINEZ.gC_vc, inv_smul_smul]
      rw [← h1, h, map_zero]
    · show Φ' (w • e) ∈ Cone1 cs χ st m
      rw [hH.2.1]; exact cone_W hM χ hm2 hst w he
  have hrot : ∀ z ∈ KC cs χ st m Φ', Complex.exp (2 * Real.pi * Complex.I / (D : ℕ)) • z ∈ KC cs χ st m Φ' := by
    rintro _ ⟨h0, e, he, rfl⟩
    refine ⟨smul_ne_zero (Complex.exp_ne_zero _) h0, zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) e), ?_, ?_⟩
    · show Φ' (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) e)) ∈ Cone1 cs χ st m
      rw [hH.2.2.2.1, hH.2.2.2.1]; exact cone_rot hM χ hm2 hst he
    · rw [EXTENDM.zc_mv, EXTENDM.zc_mv, vc_mv, vc_mv, smul_smul, ← Complex.exp_add]
      congr 2
      rw [hD]; push_cast; ring
  have hroot : ∀ ζ : ℂ, ζ ^ D = 1 → ∀ z ∈ KC cs χ st m Φ', ζ • z ∈ KC cs χ st m Φ' := fun ζ hζ z hz => by
    obtain ⟨k, -, rfl⟩ := (Complex.isPrimitiveRoot_exp D hD0).eq_pow_of_pow_eq_one hζ
    induction k with
    | zero => simpa using hz
    | succ k ih => rw [pow_succ', mul_smul]; exact hrot _ (ih (by rw [← pow_mul, mul_comm k D, pow_mul, (Complex.isPrimitiveRoot_exp D hD0).pow_eq_one, one_pow]))
  have hscale : ∀ r : ℝ, 0 < r → ∀ z ∈ KC cs χ st m Φ', (r : ℂ) • z ∈ KC cs χ st m Φ' := by
    rintro r hr _ ⟨h0, e, he, rfl⟩
    refine ⟨smul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h0, _, hsc e he (Real.log r), ?_⟩
    rw [vc_mv, ← Complex.ofReal_exp, Real.exp_log hr]
  have hne' : (KC cs χ st m Φ').Nonempty := by
    refine ⟨vc cs e₁.1, fun h => ?_, e₁.1, he₁, rfl⟩
    have h1 := pr_ne cs (u := simpleRoot (⟨0, by omega⟩ : Fin n)) ⟨1, _, by rw [map_one]; rfl⟩ e₁.2
    rw [h, map_zero] at h1; exact h1 rfl
  refine ⟨Φ', hH, hW, hroot, hscale, ?_, hne', P, hP, hinv, hpos⟩
  · have h1 : insert 0 (KC cs χ st m Φ') = vcH cs '' K1 cs χ st m Φ' := by
      ext z
      constructor
      · rintro (rfl | ⟨-, e, he, rfl⟩)
        · refine ⟨0, ?_, ?_⟩
          · show Φ' 0 ∈ Cone1 cs χ st m
            have h2 : Φ' (toVC cs 0) = toVC cs 0 := hH.1
            rw [map_zero] at h2
            rw [h2]; exact cone_zero hM χ hm2 hst
          · funext i; show vc cs 0 i = 0; show ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0; simp
        · exact ⟨e, he, rfl⟩
      · rintro ⟨e, he, rfl⟩
        by_cases h : vc cs e = 0
        · exact Or.inl h
        · exact Or.inr ⟨h, e, he, rfl⟩
    rw [h1]
    exact (vcH cs).isClosedMap _ ((cone_closed hM χ hm2 hst).preimage Φ'.continuous)

end Dn

end SETCMP

open Topology Filter Set

namespace SETCMP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open ODDPLAN (IsPkg IsSt)

open MvPolynomial (eval C X pderiv)

section Fermat

variable {n : ℕ}

/-- the coordinates of the simple roots of `D_n`: `α_j = e_j - e_(j+1)` for `j < n - 1`, `α_(n-1) = e_(n-2) + e_(n-1)` -/
def crd (n : ℕ) (k j : Fin n) : ℂ :=
  if (j : ℕ) + 1 < n then (if (k : ℕ) = j then 1 else if (k : ℕ) = j + 1 then -1 else 0) else (if (k : ℕ) + 2 = n then 1 else if (k : ℕ) + 1 = n then 1 else 0)

theorem col1 {j : Fin n} (hj : (j : ℕ) + 1 < n) (y : Fin n → ℂ) : ∑ k, crd n k j * y k = y j - y ⟨j + 1, hj⟩ := by
  have hne : j ≠ ⟨(j : ℕ) + 1, hj⟩ := fun h => by have := congrArg Fin.val h; simp at this
  rw [Finset.sum_eq_add j ⟨(j : ℕ) + 1, hj⟩ hne (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
  · simp [crd, hj]; ring
  · have h1 : (k : ℕ) ≠ j := fun h => hk.1 (Fin.ext h)
    have h2 : (k : ℕ) ≠ j + 1 := fun h => hk.2 (Fin.ext h)
    simp [crd, hj, h1, h2]

theorem col2 (hn : 4 ≤ n) {j : Fin n} (hj : ¬ (j : ℕ) + 1 < n) (y : Fin n → ℂ) : ∑ k, crd n k j * y k = y ⟨n - 2, by omega⟩ + y ⟨n - 1, by omega⟩ := by
  have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
  rw [Finset.sum_eq_add ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ hne (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
  · have e1 : n - 2 + 2 = n := by omega
    have e2 : n - 1 + 1 = n := by omega
    have e3 : ¬ n - 1 + 2 = n := by omega
    simp only [crd, hj, e1, e2, e3, if_true, if_false]; ring
  · have h1 : ¬ (k : ℕ) + 2 = n := fun h => hk.1 (Fin.ext (by simp; omega))
    have h2 : ¬ (k : ℕ) + 1 = n := fun h => hk.2 (Fin.ext (by simp; omega))
    simp only [crd, hj, h1, h2, if_false, zero_mul]

/-- the Gram matrix of the `α_j` is the Cartan matrix -/
theorem crd_gram (hn : 4 ≤ n) (i l : Fin n) : ((CartanMatrix.D n i l : ℤ) : ℂ) = ∑ k, crd n k i * crd n k l := by
  have hi := i.2; have hl := l.2
  by_cases h : (i : ℕ) + 1 < n
  · rw [col1 h]
    unfold crd CartanMatrix.D
    simp only [Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [col2 hn h]
    unfold crd CartanMatrix.D
    simp only [Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num

/-- the standard coordinates of `∑ z_j α_j` -/
def xc (n : ℕ) (z : Fin n → ℂ) (k : Fin n) : ℂ := ∑ j, crd n k j * z j

theorem ker_t (hn : 4 ≤ n) {y : Fin n → ℂ} (h : ∀ j, ∑ k, crd n k j * y k = 0) : y = 0 := by
  have h1 : ∀ d : ℕ, ∀ hd : d < n, y ⟨d, hd⟩ = y ⟨0, by omega⟩ := fun d => by
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have h2 := h ⟨d, by omega⟩
      rw [col1 (j := ⟨d, by omega⟩) hd] at h2
      rw [← ih (by omega)]; exact (sub_eq_zero.1 h2).symm
  have h3 := h ⟨n - 1, by omega⟩
  rw [col2 hn (by simp; omega), h1 (n - 2), h1 (n - 1)] at h3
  have h4 : y ⟨0, by omega⟩ = 0 := by linear_combination h3 / 2
  funext k
  rw [show k = ⟨k.1, k.2⟩ from rfl, h1, h4]; rfl

theorem xc_inj (hn : 4 ≤ n) {z : Fin n → ℂ} (h : ∀ k, xc n z k = 0) : z = 0 := by
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of (crd n)
  have hA : Function.Injective A.vecMul := by
    intro u v huv
    refine sub_eq_zero.1 (ker_t hn fun j => ?_)
    have h1 := congrFun huv j
    simp only [Matrix.vecMul, dotProduct, A, Matrix.of_apply] at h1
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simpa only [mul_comm] using h1
  have hB := Matrix.mulVec_injective_iff_isUnit.2 (Matrix.vecMul_injective_iff_isUnit.1 hA)
  refine hB ?_
  rw [Matrix.mulVec_zero]
  funext k
  exact h k

/-- the form `∑_k x_k^D` in the coordinates of the simple roots -/
noncomputable def Fe (n D : ℕ) : N3LAST.Po n := ∑ k, (∑ j, C (crd n k j) * X j) ^ D

theorem Fe_eval (D : ℕ) (z : Fin n → ℂ) : eval z (Fe n D) = ∑ k, xc n z k ^ D := by simp [Fe, xc]

theorem Fe_hom (D : ℕ) : (Fe n D).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
  have h : (∑ j, C (crd n k j) * X j : N3LAST.Po n).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by simpa using (MvPolynomial.isHomogeneous_C (Fin n) (crd n k j)).mul (MvPolynomial.isHomogeneous_X ℂ j)
  simpa using h.pow D

theorem Fe_good (hn : 4 ≤ n) {t : ℕ} (ht : 1 ≤ t) : N3LAST.OnlyZero (N3LAST.grad (Fe n (t + 1))) := by
  intro z hz
  refine xc_inj hn fun k => ?_
  have h1 : (fun k => ((t : ℂ) + 1) * xc n z k ^ t) = 0 := ker_t hn fun i => by
    have h2 := hz i
    unfold N3LAST.grad Fe at h2
    rw [map_sum, map_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : pderiv i (∑ j, C (crd n k j) * X j : N3LAST.Po n) = C (crd n k i) := by
      rw [map_sum, Finset.sum_eq_single i]
      · rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one]
      · intro j _ hj; rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne hj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [MvPolynomial.pderiv_pow, h3]
    simp [xc]; ring
  have h4 := congrFun h1 k
  have h5 : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
  exact pow_eq_zero_iff (by omega) |>.1 ((mul_eq_zero.1 h4).resolve_left h5)

variable {W : Type} [Group W] [Finite W] {cs : CoxeterSystem (TYPED.coxD n) W}

theorem gC_simple (hn : 4 ≤ n) (i : Fin n) (z : Fin n → ℂ) (j : Fin n) : LINEZ.gC cs (cs.simple i) z j = z j - (if j = i then ∑ l, ((CartanMatrix.D n i l : ℤ) : ℂ) * z l else 0) := by
  have h1 : ∀ l : Fin n, F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot l) j = (if l = j then 1 else 0) - ((CartanMatrix.D n i l : ℤ) : ℝ) * (if i = j then 1 else 0) := fun l => by
    rw [F16.Glue.geometricRepresentation_simple_apply, gramD hn i l]
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    congr 1
    · exact Finsupp.single_apply
    · congr 1; exact Finsupp.single_apply
  have h2 : LINEZ.gC cs (cs.simple i) z j = ∑ l, z l * ((F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot l) j : ℝ) : ℂ) := by
    simp [LINEZ.gC, ContinuousLinearMap.sum_apply, Finset.sum_apply]; rfl
  rw [h2]
  simp only [h1]
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single j (fun l _ hl => by rw [if_neg hl]; simp) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]; simp
  by_cases h : i = j
  · rw [if_pos h.symm]; exact Finset.sum_congr rfl fun l _ => by rw [if_pos h]; push_cast; ring
  · rw [if_neg (Ne.symm h)]; exact Finset.sum_eq_zero fun l _ => by rw [if_neg h]; simp

theorem xc_simple (hn : 4 ≤ n) (i : Fin n) (z : Fin n → ℂ) (k : Fin n) : xc n (LINEZ.gC cs (cs.simple i) z) k = xc n z k - crd n k i * ∑ p, crd n p i * xc n z p := by
  have h1 : ∑ l, ((CartanMatrix.D n i l : ℤ) : ℂ) * z l = ∑ p, crd n p i * xc n z p := by
    unfold xc
    simp only [crd_gram hn, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [← h1]
  unfold xc
  simp only [gC_simple hn, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem Fe_inv (hn : 4 ≤ n) {D : ℕ} (hD : Even D) (w : W) (z : Fin n → ℂ) : eval (LINEZ.gC cs w z) (Fe n D) = eval z (Fe n D) := by
  revert z
  refine cs.simple_induction_left (p := fun w => ∀ z : Fin n → ℂ, eval (LINEZ.gC cs w z) (Fe n D) = eval z (Fe n D)) w (fun z => by rw [LINEZ.gC_one]) fun w i ih z => ?_
  rw [LINEZ.gC_mul, ← ih z]
  generalize LINEZ.gC cs w z = z
  rw [Fe_eval, Fe_eval]
  simp only [xc_simple hn]
  set x := xc n z
  have hi := i.2
  by_cases h : (i : ℕ) + 1 < n
  · rw [col1 h, ← Equiv.sum_comp (Equiv.swap i ⟨(i : ℕ) + 1, h⟩) fun k => x k ^ D]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    by_cases h1 : k = i
    · subst h1; rw [Equiv.swap_apply_left]; simp [crd, h]
    by_cases h2 : k = ⟨(i : ℕ) + 1, h⟩
    · subst h2; rw [Equiv.swap_apply_right]; simp [crd, h]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have h1' : (k : ℕ) ≠ i := fun e => h1 (Fin.ext e)
      have h2' : (k : ℕ) ≠ i + 1 := fun e => h2 (Fin.ext e)
      simp [crd, h, h1', h2']
  · rw [col2 hn h, ← Equiv.sum_comp (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) fun k => x k ^ D]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : k = ⟨n - 2, by omega⟩
    · subst h1; rw [Equiv.swap_apply_left, ← hD.neg_pow (x ⟨n - 1, _⟩)]
      have e1 : n - 2 + 2 = n := by omega
      simp only [crd, h, e1, if_true, if_false]; congr 1; ring
    by_cases h2 : k = ⟨n - 1, by omega⟩
    · subst h2; rw [Equiv.swap_apply_right, ← hD.neg_pow (x ⟨n - 2, _⟩)]
      have e1 : ¬ n - 1 + 2 = n := by omega
      have e2 : n - 1 + 1 = n := by omega
      simp only [crd, h, e1, e2, if_true, if_false]; congr 1; ring
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have h1' : ¬ (k : ℕ) + 2 = n := fun e => h1 (Fin.ext (by simp; omega))
      have h2' : ¬ (k : ℕ) + 1 = n := fun e => h2 (Fin.ext (by simp; omega))
      simp only [crd, h, h1', h2', if_false, zero_mul, sub_zero]

end Fermat

section Main

theorem grad_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) {P : N3LAST.Po n} (h : N3LAST.OnlyZero (N3LAST.grad (C c * P))) : N3LAST.OnlyZero (N3LAST.grad P) := fun x hx => h x fun i => by
  have h1 := hx i
  unfold N3LAST.grad at h1 ⊢
  rw [MvPolynomial.pderiv_C_mul, map_mul, h1, mul_zero]

/-- **ODDDN**, all but the reduction theorem -/
theorem odddn {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (TYPED.coxD n) W) (χ : Bicolouring cs) (m : ℕ) (hm : Odd m) (hm2 : 2 ≤ m) (st : Fin n → Fin n) (hst : IsSt cs χ st) :
    ∃ Φ' : VC cs ≃ₜ VC cs, EXTENDM.IsHolForm cs χ st m Φ' ∧ (KC cs χ st m Φ').Nonempty ∧ IsClosed (insert 0 (KC cs χ st m Φ')) ∧ ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (m * χ.order + 2) ∧
      (∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P) ∧
      (∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i P) = 0) → x = 0) ∧
      (∀ z ∈ KC cs χ st m Φ', 0 < (eval z P).re) ∧
      ContinuousOn (fun z => Complex.arg (eval z P)) (KC cs χ st m Φ') ∧
      ContinuousOn (rho P (m * χ.order + 2)) (KC cs χ st m Φ') ∧
      MapsTo (rho P (m * χ.order + 2)) (KC cs χ st m Φ') {z | eval z P = 1} ∧
      (∀ w : W, ∀ z ∈ KC cs χ st m Φ', LINEZ.gC cs w z ∈ KC cs χ st m Φ' ∧ rho P (m * χ.order + 2) (LINEZ.gC cs w z) = LINEZ.gC cs w (rho P (m * χ.order + 2) z)) ∧
      (∀ ζ : ℂ, ζ ^ (m * χ.order + 2) = 1 → ∀ z ∈ KC cs χ st m Φ', ζ • z ∈ KC cs χ st m Φ' ∧ rho P (m * χ.order + 2) (ζ • z) = ζ • rho P (m * χ.order + 2) z) ∧
      ∀ r : ℝ, 0 < r → ∀ z ∈ KC cs χ st m Φ', (r : ℂ) • z ∈ KC cs χ st m Φ' ∧ rho P (m * χ.order + 2) ((r : ℂ) • z) = rho P (m * χ.order + 2) z := by
  obtain ⟨Φ', hH, hW, hroot, hscale, hcl, hne, P0, hP0, hi0, hp0⟩ := odd_base hn cs χ m hm hm2 st hst
  have hev : Even (m * χ.order + 2) := by
    rw [TYPED.order_D (by omega) χ]
    exact (Even.mul_left ⟨n - 1, by omega⟩ m).add ⟨1, rfl⟩
  set D := m * χ.order + 2 with hD
  have hD0 : D ≠ 0 := by omega
  obtain ⟨ε, hε, hpt⟩ := pos_open hP0 hcl hscale (fun z hz => hz.1) hp0 (Fe n D) (Fe_hom D)
  have hbad := N3RATL.bad_fin (p := Fe n D) (q := P0) (t := D - 1) (by rw [Nat.sub_add_cancel (by omega)]; exact Fe_hom D) (by rw [Nat.sub_add_cancel (by omega)]; exact hP0)
    (by have := Fe_good (n := n) hn (t := D - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this)
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℂ, t ≠ 0 ∧ ‖t‖ < ε ∧ N3LAST.OnlyZero (N3LAST.grad (Fe n D + C t⁻¹ * P0)) := by
    have h1 : {t : ℂ | t⁻¹ ∈ {z : ℂ | ¬ N3LAST.OnlyZero (N3LAST.grad (Fe n D + C z * P0))}}.Finite := hbad.preimage inv_injective.injOn
    have h2 : (Metric.ball (0 : ℂ) ε \ {0}).Infinite := by
      have h3 : (Metric.ball (0 : ℂ) ε).Infinite := infinite_of_mem_nhds 0 (Metric.ball_mem_nhds 0 hε)
      exact h3.diff (finite_singleton 0)
    obtain ⟨t, h3, h4⟩ := (h2.diff h1).nonempty
    exact ⟨t, h3.2, by simpa using h3.1, not_not.1 h4⟩
  have hP : (P0 + C t * Fe n D).IsHomogeneous D := hP0.add (by simpa using (MvPolynomial.isHomogeneous_C (Fin n) t).mul (Fe_hom (n := n) D))
  have hinv : ∀ (w : W) z, eval (LINEZ.gC cs w z) (P0 + C t * Fe n D) = eval z (P0 + C t * Fe n D) := fun w z => by
    simp only [map_add, map_mul, hi0, Fe_inv hn hev, MvPolynomial.eval_C]
  have hpos := hpt t ht1
  have hgood : N3LAST.OnlyZero (N3LAST.grad (P0 + C t * Fe n D)) := grad_smul (inv_ne_zero ht0) (by
    rw [mul_add, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ ht0, MvPolynomial.C_1, one_mul, add_comm]; exact ht2)
  refine ⟨Φ', hH, hne, hcl, _, hP, hinv, hgood, hpos, ?_, rho_cont hpos, fun z hz => rho_val hD0 hP (hpos z hz), fun w z hz => ⟨hW w z hz, ?_⟩, fun ζ hζ z hz => ⟨hroot ζ hζ z hz, ?_⟩,
    fun r hr z hz => ⟨hscale r hr z hz, rho_real hD0 hP (hpos z hz) hr⟩⟩
  · exact fun z hz => (ContinuousAt.comp (f := fun z => eval z (P0 + C t * Fe n D)) (g := Complex.arg) (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hpos z hz)))) (MvPolynomial.continuous_eval _).continuousAt).continuousWithinAt
  · unfold rho; rw [hinv, map_smul]
  · unfold rho; rw [eval_smul hP, hζ, one_mul, smul_comm]

end Main

end SETCMP

open F1 F16 F18 CLCHART VIII10A CLHALF CLFOLDOPP in
open MvPolynomial (eval pderiv) in
/-- **ODDDN without the reduction theorem**: for `D_n`, `n ≥ 4`, both colourings and each odd `m ≥ 3`, a good invariant form of degree `D = mh + 2` with positive real part on the period cone minus `0`, and the explicit map `z ↦ P(z)^(-1/D) z` of the cone into `{P = 1}`; it commutes with `W` and with the `D`-th roots of unity and is constant on positive rays. -/
def UNIT_ODDDN : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (TYPED.coxD n) W) (χ : Bicolouring cs) (m : ℕ), Odd m → 2 ≤ m →
    ∀ st : Fin n → Fin n, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
    ∃ Φ' : VC cs ≃ₜ VC cs, EXTENDM.IsHolForm cs χ st m Φ' ∧ (SETCMP.KC cs χ st m Φ').Nonempty ∧ IsClosed (insert 0 (SETCMP.KC cs χ st m Φ')) ∧
      ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (m * χ.order + 2) ∧
      (∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P) ∧
      (∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i P) = 0) → x = 0) ∧
      (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) ∧
      ContinuousOn (fun z => Complex.arg (eval z P)) (SETCMP.KC cs χ st m Φ') ∧
      ContinuousOn (SETCMP.rho P (m * χ.order + 2)) (SETCMP.KC cs χ st m Φ') ∧
      Set.MapsTo (SETCMP.rho P (m * χ.order + 2)) (SETCMP.KC cs χ st m Φ') {z | eval z P = 1} ∧
      (∀ w : W, ∀ z ∈ SETCMP.KC cs χ st m Φ', LINEZ.gC cs w z ∈ SETCMP.KC cs χ st m Φ' ∧ SETCMP.rho P (m * χ.order + 2) (LINEZ.gC cs w z) = LINEZ.gC cs w (SETCMP.rho P (m * χ.order + 2) z)) ∧
      (∀ ζ : ℂ, ζ ^ (m * χ.order + 2) = 1 → ∀ z ∈ SETCMP.KC cs χ st m Φ', ζ • z ∈ SETCMP.KC cs χ st m Φ' ∧ SETCMP.rho P (m * χ.order + 2) (ζ • z) = ζ • SETCMP.rho P (m * χ.order + 2) z) ∧
      ∀ r : ℝ, 0 < r → ∀ z ∈ SETCMP.KC cs χ st m Φ', (r : ℂ) • z ∈ SETCMP.KC cs χ st m Φ' ∧ SETCMP.rho P (m * χ.order + 2) ((r : ℂ) • z) = SETCMP.rho P (m * χ.order + 2) z

theorem unitProof_ODDDN : UNIT_ODDDN := fun _ hn _ _ _ cs χ m hm hm2 st hst => SETCMP.odddn hn cs χ m hm hm2 st hst
