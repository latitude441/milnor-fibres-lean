/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.Fan
import MilnorFibres.ShortProofs.GoodForms
import Library.MilnorTools.PlAddPi

/-!
# Example 1.3, second part: the good forms and the homotopy types

From the paper on parking complexes and Milnor fibres of reflection groups. The claims for `W = S_3`, `m = 2`, `D = 8`:

(a) A good form is a `W`-invariant product of 8 pairwise nonproportional linear forms in two variables.
(b) Its Milnor fibre is a surface of genus 21 with 8 punctures.
(c) The complex and the Milnor fibre have the Euler characteristic `-48` and are homotopy equivalent to a wedge of 49 circles.

HAND PROOF.
(a) Let `P` be a binary form of degree `D`. The polynomial `P(t, 1)` is a product of linear factors over `ℂ`; with the factors `z_2` for the missing degree this gives `P = ∏ l_i` with `D` linear forms (`split`). If two of them are proportional, they have a common zero `x ≠ 0`, and the differential of `P` is `0` at `x`. Conversely, let the `l_i`
be pairwise nonproportional and let the differential of `P` be `0` at `x ≠ 0`. By the formula of Euler `P(x) = 0`, so `l_i(x) = 0` for one `i`, and then `l_j(x) ≠ 0` for `j ≠ i`. The differential at `x` is `∏_{j ≠ i} l_j(x) · l_i`, so `l_i = 0`, which is false for `D ≥ 2`.
(b) The projective closure of the fibre is the plane curve `P(z_1, z_2) = w⁸`. If all partial derivatives are `0` at a point, then `8w⁷ = 0` and the differential of `P` is `0`; so the point is `0`, and the curve is smooth of degree 8. Its genus is `(8-1)(8-2)/2 = 21`. The points with `w = 0` are the zeros of `P` on the projective line, and there
are 8 of them by (a).
(c) The fibre has the homotopy type of a wedge of `(D-1)² = 49` circles (`GoodForms.wedge`), and the complex too, by Theorem 2.2 for the trivial subgroup (`Fan.fixcomplex`). The Euler characteristic is `1 - 49 = -48`; for the complex it is also `24 - 72` (`RankTwoComplex.complex_graph`).

FIDELITY. (a) "The only critical point is `0`" is: the differential of the polynomial function is `0` at `x` if and only if `x = 0`. `lin a` is the linear form with the coefficients `a`, and two forms are proportional if and only if the determinant `det` of their coefficients is `0`. The invariance under `W` is a condition on both sides of the
equivalence, so it is not in the statement. (b) The library has no genus of a complex curve. So the statement has the facts from which the genus and the punctures follow: the curve `P = w⁸` in the projective plane is smooth (its partial derivatives have no common zero but `0`), it has 8 points with `w = 0`, the other points are those of the
fibre (`w = 1`), and the numbers `(8-1)(8-2)/2 = 21` and `49 = 2 · 21 + 8 - 1`, the number of the circles for a surface of genus 21 with 8 punctures. The formula `(d-1)(d-2)/2` for the genus of a smooth plane curve of degree `d` is the one classical fact that is used and not proved here. (c) The complex is that of each Coxeter system of type
`A_2` (two generators, `m_ab = 3`) with each two-colouring; its Coxeter number `χ.order` is 3 (`a2_order`). `HXP3T95HT.R (MILROT.Kx χ 2)` is the geometric realization, `N3REC.Wdg 49 1` the wedge of 49 circles.

READER VERDICTS

* `form_and_types`: WEAKER than the printed statement 1.3: Missing: that the Milnor fibre is a surface of genus 21 with 8 punctures. Given are the smooth curve of degree 8, the 8 zeros and the arithmetic 21 = 7*6/2. The rest of its part is there: D = 8, product of 8 non-proportional linear forms, both spaces a wedge of 49 circles. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.RankTwoForm
open MvPolynomial (eval pderiv X C)
open Finset
open scoped ContinuousMap

/-! ### binary forms -/
abbrev V2 : Type := Fin 2 → ℂ
/-- the linear form `a_0 z_1 + a_1 z_2` -/
def lin (a : V2) : MvPolynomial (Fin 2) ℂ := C (a 0) * X 0 + C (a 1) * X 1
theorem ev_lin (a x : V2) : eval x (lin a) = a 0 * x 0 + a 1 * x 1 := by simp [lin]
/-- the determinant of two linear forms; they are proportional if and only if it is `0` -/
def det (a b : V2) : ℂ := a 0 * b 1 - a 1 * b 0

theorem ext2 {x y : V2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := funext fun i => by fin_cases i; exacts [h0, h1]

/-- a form that is `0` off the line `z_2 = 0` is `0` -/
theorem zero_of {P : MvPolynomial (Fin 2) ℂ} (h : ∀ x : V2, x 1 ≠ 0 → eval x P = 0) : P = 0 := by
  have h1 : X 1 * P = 0 := MvPolynomial.funext fun x => by
    rw [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases h0 : x 1 = 0
    · rw [h0, zero_mul]
    · rw [h x h0, mul_zero]
  exact (mul_eq_zero.1 h1).resolve_left (MvPolynomial.X_ne_zero _)

/-- a binary form of degree `D ≥ 1` is a product of `D` linear forms -/
theorem split {D : ℕ} (hD : 1 ≤ D) {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsHomogeneous D) : ∃ a : Fin D → V2, P = ∏ i, lin (a i) := by
  by_cases h0 : P = 0
  · refine ⟨fun _ => 0, ?_⟩
    rw [h0]; symm
    exact prod_eq_zero (mem_univ (⟨0, hD⟩ : Fin D)) (by simp [lin])
  let p : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, 1] P
  have hp : ∀ t : ℂ, p.eval t = eval ![t, 1] P := fun t => by
    have h1 : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℂ)]).toRingHom = eval ![t, 1] := by
      refine MvPolynomial.ringHom_ext (fun c => by simp) fun i => ?_
      fin_cases i <;> simp
    exact congrArg (fun f : MvPolynomial (Fin 2) ℂ →+* ℂ => f P) h1
  have hh : ∀ x : V2, x 1 ≠ 0 → eval x P = x 1 ^ D * p.eval (x 0 / x 1) := fun x hx => by
    rw [hp, ← MILROT.ev_smul hP]
    congr 2
    exact ext2 (by simp [mul_div_cancel₀ _ hx]) (by simp)
  have hp0 : p ≠ 0 := fun h => h0 (zero_of fun x hx => by rw [hh x hx, h]; simp)
  have hdeg : p.natDegree ≤ D := by
    have h1 : p = ∑ d ∈ P.support, Polynomial.C (P.coeff d) * Polynomial.X ^ d 0 := by
      change MvPolynomial.aeval _ P = _
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
      simp
    rw [h1]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have h2 := hP (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h2
    simp at h2; omega
  have hs := (IsAlgClosed.splits p).eq_prod_roots
  have hcard : Multiset.card p.roots = p.natDegree := (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  set l : List ℂ := p.roots.toList with hl
  have hll : l.length = p.natDegree := by rw [hl, Multiset.length_toList, hcard]
  let e : Fin D → V2 := fun i => (if i.1 = 0 then p.leadingCoeff else 1) • (if h : i.1 < l.length then ![1, -l[i.1]] else ![0, 1])
  have key : ∀ x : V2, x 1 ≠ 0 → eval x (∏ i, lin (e i)) = eval x P := fun x hx => by
    rw [hh x hx, map_prod]
    have e1 : ∀ i : Fin D, eval x (lin (e i)) = (if i.1 = 0 then p.leadingCoeff else 1) * (x 1 * if h : i.1 < l.length then x 0 / x 1 - l[i.1] else 1) := fun i => by
      rw [ev_lin]
      by_cases h : i.1 < l.length
      · simp only [e, h, dif_pos, Pi.smul_apply, smul_eq_mul]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp; ring
      · simp only [e, h, dif_neg, not_false_iff, Pi.smul_apply, smul_eq_mul]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [prod_congr rfl fun i _ => e1 i, prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    have e2 : ∏ i : Fin D, (if i.1 = 0 then p.leadingCoeff else 1) = p.leadingCoeff := by
      rw [prod_eq_single (⟨0, hD⟩ : Fin D) (fun i _ hi => if_neg fun h => hi (Fin.ext h)) (fun h => absurd (mem_univ _) h)]; simp
    have e3 : ∏ i : Fin D, (if h : i.1 < l.length then x 0 / x 1 - l[i.1] else 1) = (l.map fun r => x 0 / x 1 - r).prod := by
      rw [Fin.prod_univ_eq_prod_range (fun i => if h : i < l.length then x 0 / x 1 - l[i] else 1) D,
        ← prod_subset (range_mono (show l.length ≤ D by rw [hll]; exact hdeg)) (fun i _ hi => dif_neg fun h => hi (mem_range.2 h)), ← Fin.prod_univ_eq_prod_range (fun i => if h : i < l.length then x 0 / x 1 - l[i] else 1) l.length,
        prod_congr rfl fun i _ => dif_pos i.2, ← List.prod_ofFn]
      congr 1
      refine List.ext_getElem (by simp) fun n h1 h2 => by simp
    have e4 : p.eval (x 0 / x 1) = p.leadingCoeff * (l.map fun r => x 0 / x 1 - r).prod := by
      conv_lhs => rw [hs]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      rw [← Multiset.prod_coe, ← Multiset.map_coe, hl, Multiset.coe_toList]
      congr 1
      exact Multiset.map_congr rfl fun r _ => by simp
    rw [e2, e3, e4]; ring
  refine ⟨e, ?_⟩
  have := zero_of (P := P - ∏ i, lin (e i)) fun x hx => by rw [map_sub, key x hx, sub_self]
  exact sub_eq_zero.1 this

theorem fd_lin (a x y : V2) : fderiv ℂ (fun z : V2 => eval z (lin a)) x y = eval y (lin a) := by
  rw [MILROT.fd_grad, Fin.sum_univ_two, ev_lin]
  simp [lin, MvPolynomial.pderiv_X]; ring

/-- the differential of a product with a factor that is `0` at the point -/
theorem fd_mul_zero {A Q : MvPolynomial (Fin 2) ℂ} {x : V2} (h : eval x A = 0) (y : V2) :
    fderiv ℂ (fun z : V2 => eval z (A * Q)) x y = eval x Q * fderiv ℂ (fun z : V2 => eval z A) x y := by
  rw [MILROT.fd_grad, MILROT.fd_grad]
  simp only [Fin.sum_univ_two, MvPolynomial.pderiv_mul, map_add, map_mul, h]; ring

/-- a form is a product of pairwise nonproportional linear forms if and only if its only critical point is `0` -/
theorem crit_iff {D : ℕ} (hD : 2 ≤ D) (P : MvPolynomial (Fin 2) ℂ) :
    (P.IsHomogeneous D ∧ ∀ x : V2, fderiv ℂ (fun z : V2 => eval z P) x = 0 ↔ x = 0) ↔ ∃ a : Fin D → V2, (∀ i j, i ≠ j → det (a i) (a j) ≠ 0) ∧ P = ∏ i, lin (a i) := by
  have cut : ∀ (a : Fin D → V2) (i : Fin D), ∏ j, lin (a j) = lin (a i) * ∏ j ∈ univ.erase i, lin (a j) := fun a i => (mul_prod_erase univ _ (mem_univ i)).symm
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := split (by omega) h1
    refine ⟨a, fun i j hij h => ?_, rfl⟩
    -- a common zero of two factors
    obtain ⟨x, hx, xi, xj⟩ : ∃ x : V2, x ≠ 0 ∧ eval x (lin (a i)) = 0 ∧ eval x (lin (a j)) = 0 := by
      unfold det at h
      by_cases hi : a i = 0
      · by_cases hj : a j = 0
        · exact ⟨![1, 0], fun h => one_ne_zero (α := ℂ) (congrFun h 0), by rw [ev_lin, hi]; simp, by rw [ev_lin, hj]; simp⟩
        · refine ⟨![a j 1, -a j 0], fun h => hj (ext2 (by simpa using congrFun h 1) (congrFun h 0)), by rw [ev_lin, hi]; simp, by rw [ev_lin]; simp; ring⟩
      · exact ⟨![a i 1, -a i 0], fun h => hi (ext2 (by simpa using congrFun h 1) (congrFun h 0)), by rw [ev_lin]; simp; ring, by rw [ev_lin]; simp; linear_combination -h⟩
    refine hx ((h2 x).1 (ContinuousLinearMap.ext fun y => ?_))
    rw [cut a i, fd_mul_zero xi, map_prod, prod_eq_zero (mem_erase.2 ⟨hij.symm, mem_univ j⟩) xj, zero_mul]; rfl
  · rintro ⟨a, h, rfl⟩
    have hom : (∏ i, lin (a i)).IsHomogeneous D := by
      have h1 : ∀ i ∈ (univ : Finset (Fin D)), (lin (a i)).IsHomogeneous 1 := fun i _ =>
        ((MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _))
      simpa using MvPolynomial.IsHomogeneous.prod univ _ _ h1
    refine ⟨hom, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · by_contra hx0
      -- the Euler formula
      have h0 : eval x (∏ i, lin (a i)) = 0 := by
        have h3 : ∑ i, x i * eval x (pderiv i (∏ i, lin (a i))) = 0 := by rw [← MILROT.fd_grad, hx]; rfl
        have h4 := congrArg (eval x) (MvPolynomial.IsHomogeneous.sum_X_mul_pderiv hom)
        simp only [map_sum, map_mul, MvPolynomial.eval_X, map_nsmul] at h4
        rw [h3] at h4
        exact (smul_eq_zero.1 h4.symm).resolve_left (by omega)
      rw [map_prod, prod_eq_zero_iff] at h0
      obtain ⟨i, -, hi⟩ := h0
      have hne : ∀ j ∈ univ.erase i, eval x (lin (a j)) ≠ 0 := fun j hj h5 => by
        have h6 := h i j (mem_erase.1 hj).1.symm
        rw [ev_lin] at hi h5
        have e0 : det (a i) (a j) * x 0 = 0 := by unfold det; linear_combination (a j 1) * hi - (a i 1) * h5
        have e1 : det (a i) (a j) * x 1 = 0 := by unfold det; linear_combination (a i 0) * h5 - (a j 0) * hi
        exact hx0 (ext2 ((mul_eq_zero.1 e0).resolve_left h6) ((mul_eq_zero.1 e1).resolve_left h6))
      have hall : ∀ y : V2, eval y (lin (a i)) = 0 := fun y => by
        have h7 := congrArg (fun l : V2 →L[ℂ] ℂ => l y) hx
        change fderiv ℂ (fun z : V2 => eval z (∏ i, lin (a i))) x y = 0 at h7
        rw [cut a i, fd_mul_zero hi, fd_lin, map_prod] at h7
        exact (mul_eq_zero.1 h7).resolve_left (prod_ne_zero_iff.2 hne)
      obtain ⟨j, hj⟩ : ∃ j : Fin D, i ≠ j := by
        by_cases hi0 : i.1 = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => hi0 (congrArg Fin.val h)⟩
      refine h i j hj ?_
      have a0 := hall ![1, 0]; have a1 := hall ![0, 1]
      rw [ev_lin] at a0 a1
      simp at a0 a1
      unfold det; rw [a0, a1]; ring
    · rintro rfl
      refine ContinuousLinearMap.ext fun y => ?_
      rw [MILROT.fd_grad]
      refine sum_eq_zero fun i _ => ?_
      have h1 : (pderiv i (∏ i, lin (a i))).IsHomogeneous (D - 1) := hom.pderiv
      have h2 := MILROT.ev_smul h1 (0 : ℂ) (0 : V2)
      rw [zero_smul, zero_pow (by omega), zero_mul] at h2
      rw [h2, mul_zero]

/-! ### the plane curve -/

/-- the form `P(z_1, z_2) - w^D` in three variables -/
def curve (D : ℕ) (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 3) ℂ := MvPolynomial.rename Fin.castSucc P - X 2 ^ D

theorem ev_curve (D : ℕ) (P : MvPolynomial (Fin 2) ℂ) (x : Fin 3 → ℂ) : eval x (curve D P) = eval ![x 0, x 1] P - x 2 ^ D := by
  have : x ∘ Fin.castSucc = ![x 0, x 1] := ext2 rfl rfl
  simp [curve, MvPolynomial.eval_rename, this]

/-- the projective closure `P(z_1, z_2) = w^D` of the Milnor fibre is a smooth plane curve -/
theorem curve_smooth {D : ℕ} (hD : 2 ≤ D) {P : MvPolynomial (Fin 2) ℂ} (h : ∀ x : V2, fderiv ℂ (fun z : V2 => eval z P) x = 0 ↔ x = 0) :
    ∀ x : Fin 3 → ℂ, (∀ i, eval x (pderiv i (curve D P)) = 0) → x = 0 := fun x hx => by
  have h1 : ∀ i : Fin 2, eval x (pderiv i.castSucc (curve D P)) = eval ![x 0, x 1] (pderiv i P) := fun i => by
    have e : x ∘ Fin.castSucc = ![x 0, x 1] := ext2 rfl rfl
    have h2 : (2 : Fin 3) ≠ i.castSucc := by revert i; decide
    simp only [curve, map_sub, MvPolynomial.pderiv_rename (Fin.castSucc_injective 2), Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne h2]
    simp [MvPolynomial.eval_rename, e]
  have h3 : ![x 0, x 1] = (0 : V2) := (h _).1 (ContinuousLinearMap.ext fun y => by
    rw [MILROT.fd_grad]
    exact sum_eq_zero fun i _ => by rw [← h1, hx, mul_zero])
  have h4 : x 2 = 0 := by
    have h5 := hx 2
    have h6 : pderiv (2 : Fin 3) (MvPolynomial.rename Fin.castSucc P) = 0 := by
      refine MvPolynomial.pderiv_eq_zero_of_notMem_vars fun h => ?_
      classical
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename Fin.castSucc P h)
      revert hi; revert i; decide
    simp only [curve, map_sub, h6, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self] at h5
    simp at h5
    rcases h5 with h5 | h5
    · omega
    · exact h5.1
  funext i; fin_cases i
  exacts [congrFun h3 0, congrFun h3 1, h4]

/-- the points of the projective line at which the form is `0`: the points of the curve with `w = 0` -/
def zeros (P : MvPolynomial (Fin 2) ℂ) : Set (Projectivization ℂ V2) := {l | eval l.rep P = 0}

theorem zeros_card {D : ℕ} (hD : 2 ≤ D) (a : Fin D → V2) (h : ∀ i j, i ≠ j → det (a i) (a j) ≠ 0) : (zeros (∏ i, lin (a i))).ncard = D := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi => by
    obtain ⟨j, hj⟩ : ∃ j : Fin D, i ≠ j := by
      by_cases hi0 : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => hi0 (congrArg Fin.val h)⟩
    exact h i j hj (by unfold det; rw [hi]; simp)
  have hv : ∀ i, (![a i 1, -a i 0] : V2) ≠ 0 := fun i hh => h0 i (ext2 (by simpa using congrFun hh 1) (congrFun hh 0))
  let f : Fin D → Projectivization ℂ V2 := fun i => Projectivization.mk ℂ _ (hv i)
  have prop : ∀ (i : Fin D) (v : V2), v ≠ 0 → (eval v (lin (a i)) = 0 ↔ ∃ c : ℂ, c ≠ 0 ∧ c • (![a i 1, -a i 0] : V2) = v) := fun i v hv0 => by
    rw [ev_lin]
    constructor
    · intro hh
      by_cases h1 : a i 1 = 0
      · have h2 : a i 0 ≠ 0 := fun h2 => h0 i (ext2 h2 h1)
        have h3 : v 0 = 0 := by rw [h1, zero_mul, add_zero] at hh; exact (mul_eq_zero.1 hh).resolve_left h2
        have h4 : v 1 ≠ 0 := fun h4 => hv0 (ext2 h3 h4)
        exact ⟨-(v 1 / a i 0), neg_ne_zero.2 (div_ne_zero h4 h2), ext2 (by simp [h1, h3]) (by simp [h2])⟩
      · have h4 : v 0 ≠ 0 := fun h4 => by
          rw [h4, mul_zero, zero_add] at hh
          exact hv0 (ext2 h4 ((mul_eq_zero.1 hh).resolve_left h1))
        exact ⟨v 0 / a i 1, div_ne_zero h4 h1, ext2 (by simp [h1]) (by simp; field_simp; linear_combination -hh)⟩
    · rintro ⟨c, -, rfl⟩; simp; ring
  have hf : Function.Injective f := fun i j hij => by
    by_contra hne
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ (hv i) (hv j)).1 hij
    refine h i j hne ?_
    have c0 := congrFun hc 0; have c1 := congrFun hc 1
    simp at c0 c1
    unfold det; rw [← c0]; linear_combination -(a j 1) * c1
  have hr : Set.range f = zeros (∏ i, lin (a i)) := by
    ext l
    change (∃ i, f i = l) ↔ eval l.rep (∏ i, lin (a i)) = 0
    rw [map_prod, prod_eq_zero_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, mem_univ i, (prop i _ (Projectivization.rep_nonzero _)).2 ?_⟩
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ _ (hv i)
      exact ⟨u, u.ne_zero, hu⟩
    · rintro ⟨i, -, hi⟩
      obtain ⟨c, hc, h1⟩ := (prop i _ (Projectivization.rep_nonzero l)).1 hi
      refine ⟨i, ?_⟩
      conv_rhs => rw [← Projectivization.mk_rep l]
      exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ (hv i) l.rep_nonzero).2 ⟨c⁻¹, by rw [← h1, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩)
  rw [← hr, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### the homotopy types -/
section Types
open MILROT N3REC HXP3T95HT
open F1 F16 F74 F18 FUSS P1OF
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- type `A_2` -/
theorem a2_irr {a b : B} (hB : ∀ i, i = a ∨ i = b) (h3 : M a b = 3) : IsIrreducible M := by
  have hab : a ≠ b := by rintro rfl; rw [M.diagonal] at h3; omega
  refine ⟨⟨a⟩, ?_⟩
  haveI : Nonempty B := ⟨a⟩
  have hadj : (coxeterGraph M).Adj a b := by simp [coxeterGraph, h3, hab]
  refine SimpleGraph.Connected.mk fun u v => ?_
  rcases hB u with rfl | rfl <;> rcases hB v with rfl | rfl
  exacts [SimpleGraph.Reachable.refl _, hadj.reachable, hadj.symm.reachable, SimpleGraph.Reachable.refl _]

/-- the Coxeter number of `A_2` is `3` -/
theorem a2_order (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B} (hB : ∀ i, i = a ∨ i = b) (h3 : M a b = 3) : χ.order = 3 := by
  have hab : a ≠ b := by rintro rfl; rw [M.diagonal] at h3; omega
  have hc : χ.colour a ≠ χ.colour b := fun h => by
    have h1 := χ.comm a b h
    have h2 : (cs.simple a * cs.simple b) ^ 2 = 1 := by
      rw [pow_two, mul_assoc, ← mul_assoc (cs.simple b), ← h1.eq, mul_assoc (cs.simple a), cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self]
    have h4 : M a b ∣ 2 := by rw [← F16.Glue.orderOf_simple_mul_simple cs a b]; exact orderOf_dvd_of_pow_eq_one h2
    rw [h3] at h4; omega
  cases ha : χ.colour a <;> cases hb : χ.colour b
  · exact absurd (ha.trans hb.symm) hc
  · exact (CLRANK2.order_eq (χ := χ) ⟨a2_irr hB h3, ha, hb, hB⟩).trans h3
  · exact (CLRANK2.order_eq (χ := χ) ⟨a2_irr hB h3, hb, ha, fun i => (hB i).symm⟩).trans ((M.symmetric b a).trans h3)
  · exact absurd (ha.trans hb.symm) hc

theorem wedge49 (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B} (hB : ∀ i, i = a ∨ i = b) (h3 : M a b = 3) :
    2 * χ.order + 2 = 8 ∧ Nonempty (R (Kx χ 2) ≃ₕ Wdg 49 1) := by
  have hab : a ≠ b := by rintro rfl; rw [M.diagonal] at h3; omega
  have ho := a2_order cs χ hB h3
  have hM := a2_irr hB h3
  have hcard : Fintype.card B = 2 := by
    rw [← card_univ, show (univ : Finset B) = {a, b} from by ext i; simpa using hB i, card_pair hab]
  refine ⟨by rw [ho], ?_⟩
  obtain ⟨-, -, h1, -⟩ := Fan.fixcomplex hM χ (le_refl 2) (⊥ : Subgroup (GG cs (2 * χ.order + 2)))
  letI := vtA hM χ (le_refl 2)
  haveI : GInv (GG cs (2 * χ.order + 2)) (Kx χ 2) := ⟨(vtA_rot hM χ (le_refl 2)).inv⟩
  have htop : fxS (Z := B → ℂ) (⊥ : Subgroup (GG cs (2 * χ.order + 2))) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x g hg => ?_
    rw [Subgroup.mem_bot.1 hg, one_smul]
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, hcard, show (2 * χ.order + 2 - 1) ^ 2 = 49 by rw [ho]; norm_num] at h1
  obtain ⟨u⟩ := h1 (by norm_num)
  let E : R (Kx χ 2) ≃ₜ Fx (⊥ : Subgroup (GG cs (2 * χ.order + 2))) (R (Kx χ 2)) :=
    (Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (by
      ext x
      refine ⟨fun _ g hg => ?_, fun _ => trivial⟩
      rw [Subgroup.mem_bot.1 hg, one_smul]))
  exact ⟨E.toHomotopyEquiv.trans u⟩
end Types

/-- **Example 1.3**, the forms and the homotopy types. Hand proof and fidelity: the head of the file. -/
theorem form_and_types :
    -- a form of degree 8 in two variables has the only critical point `0` if and only if it is a product of 8 pairwise nonproportional linear forms
    (∀ P : MvPolynomial (Fin 2) ℂ, (P.IsHomogeneous 8 ∧ ∀ x : V2, fderiv ℂ (fun z : V2 => eval z P) x = 0 ↔ x = 0) ↔ ∃ a : Fin 8 → V2, (∀ i j, i ≠ j → det (a i) (a j) ≠ 0) ∧ P = ∏ i, lin (a i)) ∧
    -- the projective closure of the Milnor fibre is a smooth plane curve of degree 8 with 8 points at infinity; `(8-1)(8-2)/2 = 21` and `49 = 2·21 + 8 - 1`
    (∀ P : MvPolynomial (Fin 2) ℂ, P.IsHomogeneous 8 → (∀ x : V2, fderiv ℂ (fun z : V2 => eval z P) x = 0 ↔ x = 0) →
      (∀ x : Fin 3 → ℂ, eval x (curve 8 P) = eval ![x 0, x 1] P - x 2 ^ 8) ∧ (∀ x : Fin 3 → ℂ, (∀ i, eval x (pderiv i (curve 8 P)) = 0) → x = 0) ∧
      (zeros P).ncard = 8 ∧ (8 - 1) * (8 - 2) / 2 = 21 ∧ 49 = 2 * 21 + 8 - 1 ∧
      -- the Milnor fibre is homotopy equivalent to a wedge of 49 circles
      Nonempty ({z : V2 // eval z P = 1} ≃ₕ N3REC.Wdg 49 1)) ∧
    -- so is the complex, for each Coxeter system of type `A_2` and each two-colouring; `D = 8`
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (a b : B), (∀ i, i = a ∨ i = b) → M a b = 3 →
      2 * χ.order + 2 = 8 ∧ Nonempty (HXP3T95HT.R (MILROT.Kx χ 2) ≃ₕ N3REC.Wdg 49 1) := by
  refine ⟨fun P => crit_iff (by norm_num) P, fun P h1 h2 => ⟨ev_curve 8 P, curve_smooth (by norm_num) h2, ?_, by norm_num, by norm_num, ?_⟩, fun B W _ _ M _ _ cs χ a b hB h3 => wedge49 cs χ hB h3⟩
  · obtain ⟨a, ha, rfl⟩ := (crit_iff (by norm_num) P).1 ⟨h1, h2⟩
    exact zeros_card (by norm_num) a ha
  · exact GoodForms.wedge (s := 2) (D := 8) (by norm_num) (by norm_num) P h1 h2
end MilnorFibres.RankTwoForm
end
#print axioms MilnorFibres.RankTwoForm.form_and_types
