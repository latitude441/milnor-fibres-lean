/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.AlgebraicPoint
public import Library.MilnorLevels.RationalGoodForm

@[expose] public section

/-!
# A Milnor fibre as a basic set over the rational numbers

HAND PROOF. Let `W` be a finite Coxeter group and `D ≠ 0`, and suppose that a good form of degree `D` exists. Then there is a good form `Q` whose fibre `{Q = 1}` is, equivariantly for `W × μ_D`, homeomorphic to a set that rational polynomial
equations and strict inequalities define, and each group element acts there by a basic map (`model`). (1) `rat_good` gives a good form `Q` that is a rational combination of averages over `W` of monomials. (2) The coordinates of the model are the real and
imaginary parts of the point `z`, and one coordinate for each constant: the matrix entries of the elements of `W` and the real and imaginary parts of the roots of unity. (3) All these constants are algebraic (`kpt_alg`), so the condition that
the constant coordinates have their values is basic (`alg_point`). With the constants as variables, `Q(z) = 1` is a system of rational polynomial equations (`Fav_CP`, `Fav_eq`). So the model is basic (`Mdl_basic`). (4) The map from `z` to its coordinates and
the constants is a homeomorphism onto the model (`mdlE`); the action goes over by it, and it is given by rational polynomials in the coordinates (`mdlA_basic`). (5) The model is not empty: `Q` is not the zero form, because its gradient has only the zero `0`,
and a homogeneous form with a value that is not `0` takes the value `1` after a scaling (`lev_ne`).

FIDELITY. This is a support file; it states no printed result.
-/

noncomputable section

open F1 F16

open MvPolynomial (eval pderiv C X aeval)

open Module

namespace CONN

section Model

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (D : ℕ)

/-- the names of the constants: the matrix entries, and the real and imaginary parts of the roots of unity -/
abbrev Kn (B W : Type) (D : ℕ) : Type := (W × B × B) ⊕ (rootsOfUnity D ℂ ⊕ rootsOfUnity D ℂ)

/-- the names of the coordinates: real parts, imaginary parts, constants -/
abbrev Nu (B W : Type) (D : ℕ) : Type := (B ⊕ B) ⊕ Kn B W D

/-- the point of the constants -/
def kpt : Kn B W D → ℝ := Sum.elim (fun q => ent cs q.1 q.2.1 q.2.2) (Sum.elim (fun ζ => ((ζ : ℂˣ) : ℂ).re) fun ζ => ((ζ : ℂˣ) : ℂ).im)

theorem kpt_alg (hD : D ≠ 0) (n : Kn B W D) : IsAlgebraic ℚ (kpt cs D n) := by
  have h : ∀ ζ : rootsOfUnity D ℂ, IsAlgebraic ℚ ((ζ : ℂˣ) : ℂ) := fun ζ => by
    refine IsAlgebraic.of_pow (Nat.pos_of_ne_zero hD) ?_
    have : ((ζ : ℂˣ) : ℂ) ^ D = 1 := (mem_rootsOfUnity' D _).1 ζ.2
    rw [this]; exact isAlgebraic_one
  rcases n with q | ζ | ζ
  exacts [ent_alg _ _ _, alg_re (h ζ), alg_im (h ζ)]

/-- the coordinates of a point of V_C -/
def co (z : B → ℂ) : Nu B W D → ℝ := Sum.elim (Sum.elim (fun b => (z b).re) fun b => (z b).im) (kpt cs D)

variable {D}

/-- the point with given coordinates -/
def zz (x : Nu B W D → ℝ) (b : B) : ℂ := ((x (.inl (.inl b)) : ℝ) : ℂ) + ((x (.inl (.inr b)) : ℝ) : ℂ) * Complex.I

theorem zz_co (z : B → ℂ) : zz (co cs D z) = z := funext fun b => Complex.re_add_im (z b)

theorem co_zz {x : Nu B W D → ℝ} (h : (fun n => x (.inr n)) = kpt cs D) : co cs D (zz x) = x := by
  funext n
  rcases n with (b | b) | n
  · show (zz x b).re = _; simp [zz]
  · show (zz x b).im = _; simp [zz]
  · exact (congrFun h n).symm

theorem co_cont : Continuous (co cs D) := by
  refine continuous_pi fun n => ?_
  rcases n with (b | b) | n
  · exact Complex.continuous_re.comp (continuous_apply b)
  · exact Complex.continuous_im.comp (continuous_apply b)
  · exact continuous_const

theorem zz_cont : Continuous (zz : (Nu B W D → ℝ) → B → ℂ) := by
  refine continuous_pi fun b => ?_
  unfold zz
  exact ((Complex.continuous_ofReal.comp (continuous_apply _))).add ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)

theorem zz_CP (b : B) : CP fun x : Nu B W D → ℝ => zz x b := (CP.re _).add (CP.im _)

/-- the averages with the entries as variables -/
def Fav (S : Finset (B →₀ ℕ)) (r : (B →₀ ℕ) → ℚ) (x : Nu B W D → ℝ) : ℂ :=
  let _ := Fintype.ofFinite W
  ∑ d ∈ S, ((r d : ℚ) : ℂ) * ∑ w : W, ∏ j, (∑ l, ((x (.inr (.inl (w, l, j))) : ℝ) : ℂ) * zz x l) ^ d j

theorem Fav_CP (S : Finset (B →₀ ℕ)) (r : (B →₀ ℕ) → ℚ) : CP (Fav (W := W) (D := D) S r) :=
  let _ := Fintype.ofFinite W
  CP.sum _ fun d => (CP.rat (r d)).mul (CP.sum _ fun w => CP.prod _ fun j => (CP.sum _ fun l => (CP.re _).mul (zz_CP l)).pow (d j))

theorem Fav_eq (S : Finset (B →₀ ℕ)) (r : (B →₀ ℕ) → ℚ) {x : Nu B W D → ℝ} (h : (fun n => x (.inr n)) = kpt cs D) :
    Fav S r x = eval (zz x) (∑ d ∈ S, C ((r d : ℚ) : ℂ) * av cs d) := by
  have h1 : ∀ w l j, x (.inr (.inl (w, l, j))) = ent cs w l j := fun w l j => congrFun h (.inl (w, l, j))
  unfold Fav
  simp only [map_sum, map_mul, MvPolynomial.eval_C, av_eval, gC_ent, h1]

/-- a homogeneous polynomial that is not 0 takes the value 1 -/
theorem lev_ne [Nonempty B] (hD : D ≠ 0) {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) : ∃ z, eval z Q = 1 := by
  have h0 : Q ≠ 0 := fun h => by
    have := hQ.crit (fun _ => 1) fun i => by rw [h]; simp
    exact one_ne_zero (congrFun this (Classical.arbitrary B))
  obtain ⟨z, hz⟩ : ∃ z, eval z Q ≠ 0 := by
    by_contra hc; push Not at hc
    exact h0 (MvPolynomial.funext fun z => by rw [hc, map_zero])
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (eval z Q)⁻¹ (Nat.pos_of_ne_zero hD)
  exact ⟨c • z, by rw [MILROT.ev_smul hQ.hom, hc, inv_mul_cancel₀ hz]⟩

/-- the points of the model -/
def Mdl (Q : MvPolynomial B ℂ) : Set (Nu B W D → ℝ) := {x | (fun n => x (.inr n)) = kpt cs D ∧ eval (zz x) Q = 1}

theorem Mdl_basic (hD : D ≠ 0) (S : Finset (B →₀ ℕ)) (r : (B →₀ ℕ) → ℚ) : PT4.G.Basic (Mdl (D := D) cs (∑ d ∈ S, C ((r d : ℚ) : ℂ) * av cs d)) := by
  haveI : NeZero D := ⟨hD⟩
  have b1 : PT4.G.Basic {x : Nu B W D → ℝ | (fun n => x (.inr n)) ∈ ({kpt cs D} : Set _)} := PT4.Equi.Basic.pull (PT4.Rgq.alg_point _ (kpt_alg cs D hD)) _
  have b2 := (Fav_CP (B := B) (W := W) (D := D) S r).basic
  have e : Mdl (D := D) cs (∑ d ∈ S, C ((r d : ℚ) : ℂ) * av cs d) = {x : Nu B W D → ℝ | (fun n => x (.inr n)) ∈ ({kpt cs D} : Set _)} ∩ {x | Fav S r x = 1} := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (Fav_eq cs S r h1).trans h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (Fav_eq cs S r h1).symm.trans h2⟩
  rw [e]; exact PT4.Equi.Basic.inter b1 b2

/-- the fibre and its model -/
def mdlE {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) : hQ.Lev ≃ₜ Mdl (D := D) cs Q where
  toFun y := ⟨co cs D y.1, rfl, by rw [zz_co]; exact y.2⟩
  invFun x := ⟨zz x.1, x.2.2⟩
  left_inv y := Subtype.ext (zz_co (D := D) cs y.1)
  right_inv x := Subtype.ext (co_zz cs x.2.1)
  continuous_toFun := ((co_cont cs).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (zz_cont.comp continuous_subtype_val).subtype_mk _

/-- the action on the model -/
@[instance_reducible] def mdlA {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) : MulAction (MILROT.GG cs D) (Mdl (D := D) cs Q) := (mdlE cs hQ).symm.toEquiv.mulAction (MILROT.GG cs D)

theorem mdlA_eqv {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) (g : MILROT.GG cs D) (y : hQ.Lev) : letI := mdlA cs hQ; mdlE cs hQ (g • y) = g • mdlE cs hQ y := by
  show _ = mdlE cs hQ (g • (mdlE cs hQ).symm (mdlE cs hQ y))
  rw [Homeomorph.symm_apply_apply]

theorem mdlA_val {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) (g : MILROT.GG cs D) (y : Mdl (D := D) cs Q) : ((mdlA cs hQ).smul g y).1 = co cs D (g • zz y.1) := by
  show ((mdlE cs hQ (g • (mdlE cs hQ).symm y)) : Mdl (D := D) cs Q).1 = _
  rfl

theorem mdlA_basic (hD : D ≠ 0) {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) (hB : PT4.G.Basic (Mdl (D := D) cs Q)) (g : MILROT.GG cs D) :
    letI := mdlA cs hQ; PT4.Equi.BasicMap (S := Mdl (D := D) cs Q) fun y => ((g • y : Mdl (D := D) cs Q) : Nu B W D → ℝ) := by
  haveI : NeZero D := ⟨hD⟩
  letI := mdlA cs hQ
  have h1 : ∀ j, CP fun x : Nu B W D → ℝ => (((x (.inr (.inr (.inl g.2))) : ℝ) : ℂ) + ((x (.inr (.inr (.inr g.2))) : ℝ) : ℂ) * Complex.I) * ∑ l, ((x (.inr (.inl (g.1, l, j))) : ℝ) : ℂ) * zz x l :=
    fun j => ((CP.re _).add (CP.im _)).mul (CP.sum _ fun l => (CP.re _).mul (zz_CP l))
  choose p q hpq using h1
  have h2 : ∀ (y : Mdl (D := D) cs Q) j, (g • zz y.1) j = ((aeval y.1 (p j) : ℝ) : ℂ) + ((aeval y.1 (q j) : ℝ) : ℂ) * Complex.I := fun y j => by
    rw [← hpq j y.1, MILROT.gg_smul, Pi.smul_apply, smul_eq_mul, gC_ent]
    have e1 : y.1 (.inr (.inr (.inl g.2))) = ((g.2 : ℂˣ) : ℂ).re := congrFun y.2.1 (.inr (.inl g.2))
    have e2 : y.1 (.inr (.inr (.inr g.2))) = ((g.2 : ℂˣ) : ℂ).im := congrFun y.2.1 (.inr (.inr g.2))
    have e3 : ∀ l, y.1 (.inr (.inl (g.1, l, j))) = ent cs g.1 l j := fun l => congrFun y.2.1 (.inl (g.1, l, j))
    simp only [e1, e2, e3, Complex.re_add_im]
  refine poly_basicMap hB (Sum.elim (Sum.elim p q) fun n => MvPolynomial.X (.inr n)) fun y n => ?_
  have h3 : ((g • y : Mdl (D := D) cs Q) : Nu B W D → ℝ) = co cs D (g • zz y.1) := mdlA_val cs hQ g y
  rw [h3]
  rcases n with (j | j) | n
  · show ((g • zz y.1) j).re = aeval y.1 (p j); rw [h2]; simp
  · show ((g • zz y.1) j).im = aeval y.1 (q j); rw [h2]; simp
  · show kpt cs D n = aeval y.1 (MvPolynomial.X (.inr n)); rw [MvPolynomial.aeval_X]; exact (congrFun y.2.1 n).symm

theorem model (hD : D ≠ 0) [Nonempty B] (h : ∃ P, MILROT.IsGood cs D P) :
    ∃ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs D Q) (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (_ : MulAction (MILROT.GG cs D) S) (e : hQ.Lev ≃ₜ S),
      PT4.G.Basic S ∧ S.Nonempty ∧ (∀ (g : MILROT.GG cs D) y, e (g • y) = g • e y) ∧ ∀ g : MILROT.GG cs D, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ) := by
  haveI : NeZero D := ⟨hD⟩
  obtain ⟨P, hP⟩ := h
  obtain ⟨S, r, hQ⟩ := rat_good hD hP
  have hB := Mdl_basic cs hD S r
  obtain ⟨z, hz⟩ := lev_ne cs hD hQ
  exact ⟨_, hQ, Nu B W D, inferInstance, Mdl cs _, mdlA cs hQ, mdlE cs hQ, hB, ⟨_, (mdlE cs hQ ⟨z, hz⟩).2⟩, mdlA_eqv cs hQ, mdlA_basic cs hD hQ hB⟩

end Model

end CONN

end
