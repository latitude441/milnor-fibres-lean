/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.RealLevelSets
public import MilnorFibres.ShortProofs.PlaneArcs

@[expose] public section

/-!
# Remark 6.7: complex conjugation

HAND PROOF

**Statement.** In Theorem 1.1 we cannot replace `W × μ_D` by `W × Dih` for all good forms with real coefficients, also with another action of the conjugation on the complex.
(1) (`real_level_sets`) If one space `Y` with an action of `W × Dih` is `W × Dih`-homotopy equivalent to two Milnor fibres `{P = 1}` and `{Q = 1}`, then the real level sets `{P = 1} ∩ V` and `{Q = 1} ∩ V` are homotopy equivalent.
(2) (`even_example`) Let `m` be even and `P = ⟨q, q⟩` as in Theorem 6.2. Then `P` and `-P` are good forms with real coefficients, `P > 0` on `V \ {0}`, `{-P = 1} ∩ V` is empty and `{P = 1} ∩ V` is not. So there is no space `Y` as in (1).
(3) (`odd_example`) Let `W = 𝔖_3` and `m = 3`, so `D = 11`, and `Q_c = z_1 z_2 (z_1³ + z_2³)(z_1⁶ + c z_1³ z_2³ + z_2⁶)`, `c` real, `c ≠ ±2`. This is a good form with real coefficients. At `z_1 = conj z_2 = r e^(iθ)` its value is `2 r¹¹ cos 3θ (2 cos 6θ + c)`. The set
`{Q_c = 1} ∩ V` consists of three disjoint open arcs for `|c| > 2` and of nine for `|c| < 2`. So for two such numbers `c` and `c'` there is no space `Y` as in (1).

**Proof.** (1) An equivariant homotopy equivalence restricts to a homotopy equivalence of the fixed points of the conjugation. In `{P = 1}` these are the real points. (2) `q` is real on `V` and is `0` only at `0`. (3) The reflections of `𝔖_3` are `(z_1, z_2) ↦ (z_2, z_1)` and
`(z_1, z_2) ↦ (ω z_2, ω⁻¹ z_1)`, and `Q_c` is invariant. A critical point `z ≠ 0` would be a double zero on the line; the form has `11` different zeros on the line if `c ≠ ±2`. On `V` we have `z_2 = conj z_1`, which gives the value. On each ray with a positive value there is exactly one point with the
value `1`, and it depends continuously on the angle. So the level set is homeomorphic to the set of the angles with a positive value, which is a sum of three or nine open intervals. Three lines and nine lines are not homotopy equivalent, because they have different numbers of components.

FIDELITY STATEMENT

**The Lean statements and the text.**
* `V_ℂ = B → ℂ` in the coordinates of the simple roots, `V = B → ℝ`. `IsGood cs D P` is a good form of degree `D`, and `hP.Lev` is `{P = 1}`. `EVMIL.sqQ M q` is one half of `⟨q, q⟩` in the normalization of the text.
* `IsLevelAction`: `W` acts as on `V_ℂ`, the rotation `r 1` of the dihedral group with `2D` elements acts as `exp(2πi/D)`, and `sr 0` acts as the complex conjugation. This fixes the action. `level_action` shows that it exists for a form with real
  coefficients; "real coefficients" is `P(conj z) = conj P(z)`.
* `Y` is any topological space with any action of `W × Dih`. So the complex with every action of `W × Dih` is included. `GEquiv` is a homotopy equivalence by equivariant maps with equivariant homotopies.
* In (3) `W` has the Coxeter matrix with two nodes `i ≠ j` and `m_ij = 3`. `z1 i j` and `z2 i j` are the coordinates `z_1, z_2`. That `0` is the only critical point is proved from the partial derivatives; the text says that the `11` linear factors are pairwise not proportional.
* The arcs are given by a homeomorphism of the level set with `Fin 3 × ℝ` or `Fin 9 × ℝ`. "One for each sector in which `Q_c > 0`" is the homeomorphism `level_angles` of the level set with the set of the angles of positive value.

READER VERDICTS

* `real_level_sets` (Remark 6.7)
  AI reader verdict: STRONGER than the printed Remark 6.7: for any space Y with an action of W x Dih, any D and any finite W; the printed sentence has Y = the complex. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `even_example` (Remark 6.7)
  AI reader verdict: SAME as the printed Remark 6.7: -P is good and real, P > 0 on V minus 0, one real level set is empty and the other is not; it also gives that no Y is equivalent to both fibres. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `odd_example` (Remark 6.7)
  AI reader verdict: SAME as the printed Remark 6.7: D = 11, Q_c good and real for c not 2 or -2, the printed value, 3 and 9 open arcs; "one for each sector with Q_c > 0" is not a separate clause, but it follows at once from the value formula. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MilnorFibres.ConjugationExamples
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open Topology MILROT N3REC
open MvPolynomial (eval pderiv X C)
open scoped ContinuousMap

/-! ## Fixed points of one element -/

/-- equivalent spaces have homotopy equivalent sets of fixed points -/
theorem fixed_equiv {G : Type} [Group G] {A A' : Type} [TopologicalSpace A] [TopologicalSpace A'] [MulAction G A] [MulAction G A'] (h : GEquiv G A A') (c : G) :
    Nonempty ({x : A // c • x = x} ≃ₕ {x : A' // c • x = x}) := by
  obtain ⟨f, f', hf, hf', ⟨H, hH⟩, ⟨H', hH'⟩⟩ := h
  have k : ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] [MulAction G P] [MulAction G Q] (g : P → Q) (hg : ∀ x, g (c • x) = c • g x) (x : {x : P // c • x = x}), c • g x.1 = g x.1 :=
    fun g hg x => by rw [← hg, x.2]
  let F : C({x : A // c • x = x}, {x : A' // c • x = x}) := ⟨fun x => ⟨f x.1, k f (hf c) x⟩, by fun_prop⟩
  let F' : C({x : A' // c • x = x}, {x : A // c • x = x}) := ⟨fun x => ⟨f' x.1, k f' (hf' c) x⟩, by fun_prop⟩
  refine ⟨⟨F, F', ⟨⟨⟨fun p => ⟨H (p.1, p.2.1), k (fun x => H (p.1, x)) (fun x => hH c p.1 x) p.2⟩, by fun_prop⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩,
    ⟨⟨⟨fun p => ⟨H' (p.1, p.2.1), k (fun x => H' (p.1, x)) (fun x => hH' c p.1 x) p.2⟩, by fun_prop⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩⟩⟩
  · exact H.map_zero_left x.1
  · exact H.map_one_left x.1
  · exact H'.map_zero_left x.1
  · exact H'.map_one_left x.1

/-- `3 ≠ 9` for lines: homotopy equivalent unions of lines have the same number of lines -/
theorem lines_count {n k : ℕ} (e : (Fin n × ℝ) ≃ₕ (Fin k × ℝ)) : k ≤ n := by
  have cst : ∀ {N : ℕ} {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y] (g : C(Y, Fin N)) (x y : Y), g x = g y := fun g x y => by
    exact (IsPreconnected.constant isPreconnected_univ g.continuous.continuousOn (Set.mem_univ x) (Set.mem_univ y))
  obtain ⟨H⟩ := e.right_inv
  have h1 : ∀ j : Fin k, (e.toFun (e.invFun (j, 0))).1 = j := fun j => by
    have h2 := cst (⟨fun t => (H (t, (j, 0))).1, by fun_prop⟩ : C(unitInterval, Fin k)) 0 1
    have h3 := H.map_zero_left (j, 0)
    have h4 := H.map_one_left (j, 0)
    change (H (0, (j, 0))).1 = (H (1, (j, 0))).1 at h2
    exact (congrArg Prod.fst h3).symm.trans (h2.trans (congrArg Prod.fst h4))
  have h5 : Function.Injective fun j : Fin k => (e.invFun (j, 0)).1 := fun i j h => by
    rw [← h1 i, ← h1 j]
    have h6 := cst (⟨fun t : ℝ => (e.toFun ((e.invFun (i, 0)).1, t)).1, by fun_prop⟩ : C(ℝ, Fin k)) (e.invFun (i, 0)).2 (e.invFun (j, 0)).2
    refine h6.trans ?_
    change (e.toFun ((e.invFun (i, 0)).1, (e.invFun (j, 0)).2)).1 = _
    have h7 : (e.invFun (i, 0)).1 = (e.invFun (j, 0)).1 := h
    rw [h7]
  simpa using Fintype.card_le_of_injective _ h5

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the real level set `{P = 1} ∩ V` -/
def RealLevel (P : MvPolynomial B ℂ) : Set (B → ℝ) := {v | eval (fun i => (v i : ℂ)) P = 1}

/-- `W × Dih` acts on `{P = 1}` by `W`, by the multiplication with `exp(2πi/D)` and by complex conjugation -/
def IsLevelAction {D : ℕ} {P : MvPolynomial B ℂ} (hP : IsGood cs D P) (A : MulAction (W × DihedralGroup D) hP.Lev) : Prop :=
  (∀ (w : W) x, (A.smul (w, 1) x).1 = LINEZ.gC cs w x.1) ∧ (∀ x, (A.smul (1, .r 1) x).1 = Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) • x.1) ∧
    ∀ x i, (A.smul (1, .sr 0) x).1 i = (starRingEnd ℂ) (x.1 i)

/-- for a form with real coefficients this action exists -/
theorem level_action {D : ℕ} (hD : D ≠ 0) {P : MvPolynomial B ℂ} (hP : IsGood cs D P) (hr : ∀ z, eval (cjv z) P = (starRingEnd ℂ) (eval z P)) : ∃ A, IsLevelAction hP A := by
  have cjL : ∀ x : hP.Lev, cjv x.1 ∈ hP.Lev := fun x => by
    show eval (cjv x.1) P = 1
    rw [hr, show eval x.1 P = 1 from x.2, map_one]
  let A : MulAction (PLDIH.DG cs D) hP.Lev := PLDIH.dA hD inferInstance (fun x => ⟨cjv x.1, cjL x⟩) (fun x => Subtype.ext (cjv_cjv _)) fun g x => Subtype.ext (PLDIH.cj_g hD g x.1)
  have hA : ∀ g (x : hP.Lev), (A.smul g x).1 = (PLDIH.aC cs hD).smul g x.1 := fun g x => by
    obtain ⟨w, d⟩ := g; cases d <;> rfl
  have h := PLDIH.aC_ok (cs := cs) hD
  exact ⟨A, fun w x => (hA _ _).trans (h.W w _), fun x => (hA _ _).trans (h.R _), fun x i => (congrFun (hA _ _) i).trans (h.S _ i)⟩

/-- the fixed points of the conjugation are the real level set -/
theorem fixed_real {D : ℕ} {P : MvPolynomial B ℂ} (hP : IsGood cs D P) (A : MulAction (W × DihedralGroup D) hP.Lev) (hA : IsLevelAction hP A) :
    Nonempty ({x : hP.Lev // A.smul (1, .sr 0) x = x} ≃ₜ RealLevel P) := by
  have re : ∀ x : {x : hP.Lev // A.smul (1, .sr 0) x = x}, (fun i => ((x.1.1 i).re : ℂ)) = x.1.1 := fun x => funext fun i => by
    have h1 := hA.2.2 x.1 i
    rw [x.2] at h1
    exact Complex.conj_eq_iff_re.1 h1.symm
  refine ⟨⟨⟨fun x => ⟨fun i => (x.1.1 i).re, by change eval _ P = 1; rw [re]; exact x.1.2⟩, fun v => ⟨⟨fun i => (v.1 i : ℂ), v.2⟩, Subtype.ext (funext fun i => by rw [hA.2.2]; simp)⟩,
    fun x => Subtype.ext (Subtype.ext (re x)), fun v => Subtype.ext (funext fun i => by simp)⟩, ?_, ?_⟩⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact Complex.continuous_re.comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val))
  · refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    exact Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)

/-- **Remark 6.7, first paragraph.** -/
theorem real_level_sets {D : ℕ} {P Q : MvPolynomial B ℂ} (hP : IsGood cs D P) (hQ : IsGood cs D Q) (A : MulAction (W × DihedralGroup D) hP.Lev) (hA : IsLevelAction hP A)
    (A' : MulAction (W × DihedralGroup D) hQ.Lev) (hA' : IsLevelAction hQ A') (Y : Type) [TopologicalSpace Y] [MulAction (W × DihedralGroup D) Y]
    (h1 : letI := A; GEquiv (W × DihedralGroup D) Y hP.Lev) (h2 : letI := A'; GEquiv (W × DihedralGroup D) Y hQ.Lev) : Nonempty (RealLevel P ≃ₕ RealLevel Q) := by
  obtain ⟨e1⟩ := by letI := A; exact fixed_equiv h1 (1, .sr 0)
  obtain ⟨e2⟩ := by letI := A'; exact fixed_equiv h2 (1, .sr 0)
  obtain ⟨f1⟩ := fixed_real hP A hA
  obtain ⟨f2⟩ := fixed_real hQ A' hA'
  exact ⟨((f1.symm.toHomotopyEquiv).trans e1.symm).trans (e2.trans f2.toHomotopyEquiv)⟩

/-- **Remark 6.7, second paragraph.** -/
theorem even_example (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ}
    (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) :
    ∃ (hP : IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q)) (hN : IsGood cs (m * χ.order + 2) (-EVMIL.sqQ M q)),
      (∀ z, eval (cjv z) (EVMIL.sqQ M q) = (starRingEnd ℂ) (eval z (EVMIL.sqQ M q))) ∧ (∀ z, eval (cjv z) (-EVMIL.sqQ M q) = (starRingEnd ℂ) (eval z (-EVMIL.sqQ M q))) ∧
      (∀ v : B → ℝ, v ≠ 0 → (eval (fun i => (v i : ℂ)) (EVMIL.sqQ M q)).im = 0 ∧ 0 < (eval (fun i => (v i : ℂ)) (EVMIL.sqQ M q)).re) ∧
      (RealLevel (EVMIL.sqQ M q)).Nonempty ∧ RealLevel (-EVMIL.sqQ M q) = ∅ ∧
      ∀ (A : MulAction (W × DihedralGroup (m * χ.order + 2)) hP.Lev), IsLevelAction hP A → ∀ (A' : MulAction (W × DihedralGroup (m * χ.order + 2)) hN.Lev), IsLevelAction hN A' →
        ∀ (Y : Type) [TopologicalSpace Y] [MulAction (W × DihedralGroup (m * χ.order + 2)) Y],
          ¬ ((letI := A; GEquiv (W × DihedralGroup (m * χ.order + 2)) Y hP.Lev) ∧ (letI := A'; GEquiv (W × DihedralGroup (m * χ.order + 2)) Y hN.Lev)) := by
  have hP := EVFREE.sq_good hM χ hm2 he hq hQ
  have hN : IsGood cs (m * χ.order + 2) (-EVMIL.sqQ M q) := ⟨hP.hom.neg, fun w z => by rw [map_neg, map_neg, hP.inv], fun x hx => hP.crit x fun i => by
    have := hx i; rw [map_neg, map_neg] at this; exact neg_eq_zero.1 this⟩
  have hr := PLZ1M.cj_sq χ hQ
  have pos : ∀ v : B → ℝ, v ≠ 0 → (eval (fun i => (v i : ℂ)) (EVMIL.sqQ M q)).im = 0 ∧ 0 < (eval (fun i => (v i : ℂ)) (EVMIL.sqQ M q)).re := fun v hv => by
    refine EVMIL.sq_pos hQ (fun h => hv (funext fun i => ?_)) fun i => ?_
    · have := congrFun h i; exact Complex.ofReal_eq_zero.1 this
    · have h1 := congrFun (hQ.real fun i => (v i : ℂ)) i
      simp only [Complex.conj_ofReal] at h1
      exact Complex.conj_eq_iff_im.1 h1.symm
  have ne : (RealLevel (EVMIL.sqQ M q)).Nonempty := by
    obtain ⟨b⟩ := hM.1
    have h1 : (fun _ : B => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h b)
    obtain ⟨h2, h3⟩ := pos _ h1
    set r := (eval (fun _ : B => ((1 : ℝ) : ℂ)) (EVMIL.sqQ M q)).re with hrd
    have h4 : eval (fun _ : B => ((1 : ℝ) : ℂ)) (EVMIL.sqQ M q) = (r : ℂ) := Complex.ext rfl (by rw [h2, Complex.ofReal_im])
    refine ⟨fun _ => r ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℝ))), ?_⟩
    have h5 : (fun i : B => ((r ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℝ))) : ℝ) : ℂ)) = ((r ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℝ))) : ℝ) : ℂ) • fun _ : B => ((1 : ℝ) : ℂ) := funext fun i => by simp
    change eval (fun i : B => ((r ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℝ))) : ℝ) : ℂ)) _ = 1
    rw [h5, SETCMP.eval_smul hP.hom, h4, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_mul h3.le]
    have h6 : ((m * χ.order + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [neg_mul, one_div, inv_mul_cancel₀ h6, Real.rpow_neg_one, inv_mul_cancel₀ h3.ne', Complex.ofReal_one]
  have em : RealLevel (-EVMIL.sqQ M q) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun v hv => by
    have h1 : eval (fun i => (v i : ℂ)) (-EVMIL.sqQ M q) = 1 := hv
    by_cases h0 : v = 0
    · subst h0
      have h2 := SETCMP.eval_smul hN.hom (0 : ℂ) (fun i => (((0 : B → ℝ) i : ℝ) : ℂ))
      rw [show (0 : ℂ) • (fun i => (((0 : B → ℝ) i : ℝ) : ℂ)) = fun i => (((0 : B → ℝ) i : ℝ) : ℂ) from funext fun i => by simp, h1, zero_pow (by omega), zero_mul] at h2
      exact one_ne_zero h2
    · have h2 := (pos v h0).2
      rw [map_neg] at h1
      have h3 := congrArg Complex.re h1
      rw [Complex.neg_re, Complex.one_re] at h3
      linarith
  refine ⟨hP, hN, hr, fun z => by rw [map_neg, map_neg, map_neg, hr], pos, ne, em, fun A hA A' hA' Y _ _ h => ?_⟩
  obtain ⟨e⟩ := real_level_sets hP hN A hA A' hA' Y h.1 h.2
  obtain ⟨v, hv⟩ := ne
  have := (e.toFun ⟨v, hv⟩).2
  exact Set.eq_empty_iff_forall_notMem.1 em _ this

/-! ## The forms `Q_c` for the symmetric group of degree 3 and `m = 3` -/

/-- the cube root of unity `ω = exp(2πi/3)` -/
def om : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((√3 / 2 : ℝ) : ℂ) * Complex.I

theorem om_sq : om ^ 2 = -1 - om := by
  have h : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold om; push_cast
  linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * h + (3 / 4 : ℂ) * Complex.I_sq
theorem om_three : om ^ 3 = 1 := by linear_combination (om - 1) * om_sq
theorem om_conj : (starRingEnd ℂ) om = -1 - om := by
  unfold om; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
theorem om_ne : om ≠ -1 - om := fun h => by
  have h1 := congrArg Complex.im h
  simp [om] at h1
  have : (0 : ℝ) < √3 := by positivity
  linarith

/-- the coordinates `(z_1, z_2)` of the text; `x_i`, `x_j` are the coordinates in the simple roots -/
def z1 (i j : B) (x : B → ℂ) : ℂ := Complex.I * (x i + om ^ 2 * x j)
def z2 (i j : B) (x : B → ℂ) : ℂ := -Complex.I * (x i + om * x j)
def Z1 (i j : B) : MvPolynomial B ℂ := C Complex.I * (X i + C (om ^ 2) * X j)
def Z2 (i j : B) : MvPolynomial B ℂ := C (-Complex.I) * (X i + C om * X j)

/-- `Q_c = z_1 z_2 (z_1^3 + z_2^3)(z_1^6 + c z_1^3 z_2^3 + z_2^6)` as a function of two numbers -/
def qf (c a b : ℂ) : ℂ := a * b * (a ^ 3 + b ^ 3) * (a ^ 6 + c * a ^ 3 * b ^ 3 + b ^ 6)

def Qc (i j : B) (c : ℝ) : MvPolynomial B ℂ := Z1 i j * Z2 i j * (Z1 i j ^ 3 + Z2 i j ^ 3) * (Z1 i j ^ 6 + C (c : ℂ) * Z1 i j ^ 3 * Z2 i j ^ 3 + Z2 i j ^ 6)

theorem ev_Z1 (i j : B) (x : B → ℂ) : eval x (Z1 i j) = z1 i j x := by simp [Z1, z1]
theorem ev_Z2 (i j : B) (x : B → ℂ) : eval x (Z2 i j) = z2 i j x := by simp [Z2, z2]
theorem ev_Qc (i j : B) (c : ℝ) (x : B → ℂ) : eval x (Qc i j c) = qf c (z1 i j x) (z2 i j x) := by simp [Qc, qf, ev_Z1, ev_Z2]

theorem z_conj (i j : B) (x : B → ℂ) : z1 i j (cjv x) = (starRingEnd ℂ) (z2 i j x) ∧ z2 i j (cjv x) = (starRingEnd ℂ) (z1 i j x) := by
  constructor
  · simp only [z1, z2, cjv, map_mul, map_neg, map_add, Complex.conj_I, om_conj, om_sq]; ring
  · simp only [z1, z2, cjv, map_mul, map_pow, map_add, Complex.conj_I, om_conj]
    linear_combination (Complex.I * (starRingEnd ℂ) (x j)) * om_sq

/-- the reflections are `(z_1, z_2) ↦ (z_2, z_1)` and `(z_1, z_2) ↦ (ω z_2, ω⁻¹ z_1)` -/
theorem z_reflection {i j : B} (hij : i ≠ j) (hB : ∀ b, b = i ∨ b = j) (hM3 : M i j = 3) (x : B → ℂ) :
    (z1 i j (LINEZ.gC cs (cs.simple i) x) = z2 i j x ∧ z2 i j (LINEZ.gC cs (cs.simple i) x) = z1 i j x) ∧
    (z1 i j (LINEZ.gC cs (cs.simple j) x) = om * z2 i j x ∧ z2 i j (LINEZ.gC cs (cs.simple j) x) = om ^ 2 * z1 i j x) := by
  have hs : ∀ f : B → ℂ, ∑ b, f b = f i + f j := fun f => Fintype.sum_eq_add i j hij fun b hb => absurd (hB b) (not_or.2 hb)
  have g1 : ∀ b, F16.CoxeterMatrix.geometricForm M (simpleRoot b) (simpleRoot b) = 1 := fun b => by simp [F16.CoxeterMatrix.geometricForm, simpleRoot]
  have hM3' : M j i = 3 := by rw [← hM3]; exact M.symmetric j i
  have g2 : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -(1 / 2) ∧ F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i) = -(1 / 2) := by
    constructor <;> simp [F16.CoxeterMatrix.geometricForm, simpleRoot, hM3, hM3', Real.cos_pi_div_three]
  have cvv : ∀ a b : B, cv (simpleRoot a : B →₀ ℝ) b = if a = b then 1 else 0 := fun a b => by
    unfold cv; rw [show (simpleRoot a : B →₀ ℝ) = Finsupp.single a 1 from rfl, Finsupp.single_apply]; split_ifs <;> simp
  have key : ∀ k (y : B → ℂ), LINEZ.gC cs (cs.simple k) y = y - (2 * pr M (simpleRoot k) y) • cv (simpleRoot k) := fun k y => by
    rw [← EVMIL.wC_gC, GLU.wC_eq]; exact HREALM.wC_simple cs k y
  have pi' : pr M (simpleRoot i) x = x i - x j / 2 := by rw [pr_apply, hs, g1, g2.1]; push_cast; ring
  have pj' : pr M (simpleRoot j) x = x j - x i / 2 := by rw [pr_apply, hs, g1, g2.2]; push_cast; ring
  have a1 : LINEZ.gC cs (cs.simple i) x i = x j - x i := by rw [key, pi']; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cvv, if_true]; ring
  have a2 : LINEZ.gC cs (cs.simple i) x j = x j := by rw [key]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cvv, if_neg hij]; ring
  have a3 : LINEZ.gC cs (cs.simple j) x i = x i := by rw [key]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cvv, if_neg (Ne.symm hij)]; ring
  have a4 : LINEZ.gC cs (cs.simple j) x j = x i - x j := by rw [key, pj']; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cvv, if_true]; ring
  simp only [z1, z2, a1, a2, a3, a4]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linear_combination (Complex.I * x j) * om_sq
  · linear_combination (-Complex.I * x j) * om_sq
  · linear_combination (Complex.I * x i) * om_sq
  · linear_combination (-Complex.I * x i) * om_sq + (-Complex.I * x j * om) * om_three

theorem qf_sym (c a b : ℂ) : qf c b a = qf c a b := by unfold qf; ring
theorem qf_om (c a b : ℂ) : qf c (om * b) (om ^ 2 * a) = qf c a b := by
  have h : ∀ n, om ^ (3 * n) = 1 := fun n => by rw [pow_mul, om_three, one_pow]
  unfold qf
  have e : om * b * (om ^ 2 * a) * ((om * b) ^ 3 + (om ^ 2 * a) ^ 3) * ((om * b) ^ 6 + c * (om * b) ^ 3 * (om ^ 2 * a) ^ 3 + (om ^ 2 * a) ^ 6) =
      om ^ (3 * 1) * (b * a) * (om ^ (3 * 1) * b ^ 3 + om ^ (3 * 2) * a ^ 3) * (om ^ (3 * 2) * b ^ 6 + c * (om ^ (3 * 3) * (b ^ 3 * a ^ 3)) + om ^ (3 * 4) * a ^ 6) := by ring
  rw [e, h, h, h, h]; ring

/-- the partial derivatives of `Q_c` -/
def qa (c a b : ℂ) : ℂ := b * ((a ^ 3 + b ^ 3) * (a ^ 6 + c * a ^ 3 * b ^ 3 + b ^ 6)) + a * b * (3 * a ^ 2) * (a ^ 6 + c * a ^ 3 * b ^ 3 + b ^ 6) + a * b * (a ^ 3 + b ^ 3) * (6 * a ^ 5 + 3 * c * a ^ 2 * b ^ 3)

/-- only the origin is critical -/
theorem crit_two {c : ℝ} (h1 : c ≠ 2) (h2 : c ≠ -2) {a b : ℂ} (ha : qa c a b = 0) (hb : qa c b a = 0) : a = 0 ∧ b = 0 := by
  have h1' : (2 : ℂ) - c ≠ 0 := fun h => h1 (by have := congrArg Complex.re h; simp at this; linarith)
  have h2' : (2 : ℂ) + c ≠ 0 := fun h => h2 (by have := congrArg Complex.re h; simp at this; linarith)
  unfold qa at ha hb
  by_cases h0 : a = 0
  · subst h0
    refine ⟨rfl, pow_eq_zero_iff (n := 10) (by norm_num) |>.1 (by linear_combination ha)⟩
  by_cases h0' : b = 0
  · subst h0'
    exact absurd (pow_eq_zero_iff (n := 10) (by norm_num) |>.1 (by linear_combination hb)) h0
  exfalso
  have hx : a ^ 3 ≠ 0 := pow_ne_zero _ h0
  have hy : b ^ 3 ≠ 0 := pow_ne_zero _ h0'
  have hg : (a ^ 3 + b ^ 3) * (a ^ 6 + c * a ^ 3 * b ^ 3 + b ^ 6) = 0 := by
    have : 11 * (a * b) * ((a ^ 3 + b ^ 3) * (a ^ 6 + c * a ^ 3 * b ^ 3 + b ^ 6)) = 0 := by linear_combination a * ha + b * hb
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) (mul_ne_zero h0 h0'))
  have hg' : (a ^ 6 + c * a ^ 3 * b ^ 3 + b ^ 6) + (a ^ 3 + b ^ 3) * (2 * a ^ 3 + c * b ^ 3) = 0 := by
    have : 3 * a ^ 3 * b * ((a ^ 6 + c * a ^ 3 * b ^ 3 + b ^ 6) + (a ^ 3 + b ^ 3) * (2 * a ^ 3 + c * b ^ 3)) = 0 := by linear_combination ha - b * hg
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hx) h0')
  have opp : a ^ 3 + b ^ 3 = 0 → False := fun h => by
    have h3 : (2 - (c : ℂ)) * (a ^ 3) ^ 2 = 0 := by
      have h4 : b ^ 3 = -a ^ 3 := by linear_combination h
      rw [show b ^ 6 = (b ^ 3) ^ 2 by ring, h4] at hg'
      linear_combination hg'
    exact (mul_ne_zero h1' (pow_ne_zero _ hx)) h3
  rcases mul_eq_zero.1 hg with h | h
  · exact opp h
  · rw [h, zero_add] at hg'
    rcases mul_eq_zero.1 hg' with h3 | h3
    · exact opp h3
    · have h4 : ((2 - (c : ℂ)) * (2 + c)) * (b ^ 3) ^ 2 = 0 := by linear_combination 4 * h - (2 * a ^ 3 + c * b ^ 3) * h3
      exact mul_ne_zero (mul_ne_zero h1' h2') (pow_ne_zero _ hy) h4

theorem pd_Qc {i j : B} (hij : i ≠ j) (c : ℝ) (x : B → ℂ) :
    eval x (pderiv i (Qc i j c)) = Complex.I * qa c (z1 i j x) (z2 i j x) - Complex.I * qa c (z2 i j x) (z1 i j x) ∧
    eval x (pderiv j (Qc i j c)) = Complex.I * om ^ 2 * qa c (z1 i j x) (z2 i j x) - Complex.I * om * qa c (z2 i j x) (z1 i j x) := by
  have d1 : pderiv i (Z1 i j) = C Complex.I := by simp [Z1, MvPolynomial.pderiv_X_of_ne hij.symm, MvPolynomial.pderiv_X_self]
  have d2 : pderiv i (Z2 i j) = C (-Complex.I) := by simp [Z2, MvPolynomial.pderiv_X_of_ne hij.symm, MvPolynomial.pderiv_X_self]
  have d3 : pderiv j (Z1 i j) = C (Complex.I * om ^ 2) := by simp [Z1, MvPolynomial.pderiv_X_of_ne hij, MvPolynomial.pderiv_X_self]
  have d4 : pderiv j (Z2 i j) = C (-Complex.I * om) := by simp [Z2, MvPolynomial.pderiv_X_of_ne hij, MvPolynomial.pderiv_X_self]
  constructor
  · simp only [Qc, Derivation.leibniz, Derivation.leibniz_pow, map_add, MvPolynomial.pderiv_C, d1, d2, smul_eq_mul, map_mul, map_pow, ev_Z1, ev_Z2, MvPolynomial.eval_C, nsmul_eq_mul, map_natCast, map_zero]
    unfold qa; push_cast; ring
  · simp only [Qc, Derivation.leibniz, Derivation.leibniz_pow, map_add, MvPolynomial.pderiv_C, d3, d4, smul_eq_mul, map_mul, map_pow, ev_Z1, ev_Z2, MvPolynomial.eval_C, nsmul_eq_mul, map_natCast, map_zero]
    unfold qa; push_cast; ring

/-- `Q_c` is a good form with real coefficients -/
theorem Qc_good {i j : B} (hij : i ≠ j) (hB : ∀ b, b = i ∨ b = j) (hM3 : M i j = 3) {c : ℝ} (h1 : c ≠ 2) (h2 : c ≠ -2) :
    IsGood cs 11 (Qc i j c) ∧ ∀ z, eval (cjv z) (Qc i j c) = (starRingEnd ℂ) (eval z (Qc i j c)) := by
  refine ⟨⟨?_, fun w => ?_, fun x hx => ?_⟩, fun z => ?_⟩
  · have a1 : (Z1 i j).IsHomogeneous 1 := by
      have := (MvPolynomial.isHomogeneous_C B Complex.I).mul ((MvPolynomial.isHomogeneous_X ℂ i).add ((MvPolynomial.isHomogeneous_C B (om ^ 2)).mul (MvPolynomial.isHomogeneous_X ℂ j)))
      simpa [Z1] using this
    have a2 : (Z2 i j).IsHomogeneous 1 := by
      have := (MvPolynomial.isHomogeneous_C B (-Complex.I)).mul ((MvPolynomial.isHomogeneous_X ℂ i).add ((MvPolynomial.isHomogeneous_C B om).mul (MvPolynomial.isHomogeneous_X ℂ j)))
      simpa [Z2] using this
    have a3 : (C (c : ℂ) * Z1 i j ^ 3 * Z2 i j ^ 3).IsHomogeneous 6 := by simpa using ((MvPolynomial.isHomogeneous_C B (c : ℂ)).mul (a1.pow 3)).mul (a2.pow 3)
    have a4 : (Z1 i j ^ 3 + Z2 i j ^ 3).IsHomogeneous 3 := by simpa using (a1.pow 3).add (a2.pow 3)
    have a5 : (Z1 i j ^ 6 + C (c : ℂ) * Z1 i j ^ 3 * Z2 i j ^ 3 + Z2 i j ^ 6).IsHomogeneous 6 := by
      have b1 : (Z1 i j ^ 6).IsHomogeneous 6 := by simpa using a1.pow 6
      have b2 : (Z2 i j ^ 6).IsHomogeneous 6 := by simpa using a2.pow 6
      exact (b1.add a3).add b2
    exact ((a1.mul a2).mul a4).mul a5
  · refine cs.simple_induction_left (p := fun w => ∀ z : B → ℂ, eval (LINEZ.gC cs w z) (Qc i j c) = eval z (Qc i j c)) w (fun z => by rw [LINEZ.gC_one]) fun w k hw z => ?_
    rw [LINEZ.gC_mul]
    refine Eq.trans ?_ (hw z)
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := z_reflection (cs := cs) hij hB hM3 (LINEZ.gC cs w z)
    rcases hB k with rfl | rfl
    · rw [ev_Qc, ev_Qc, e1, e2]; exact qf_sym _ _ _
    · rw [ev_Qc, ev_Qc, e3, e4]; exact qf_om _ _ _
  · obtain ⟨p1, p2⟩ := pd_Qc hij c x
    rw [hx i] at p1; rw [hx j] at p2
    have hI := Complex.I_ne_zero
    set A := qa c (z1 i j x) (z2 i j x)
    set A' := qa c (z2 i j x) (z1 i j x)
    have e1 : A = A' := by
      have : Complex.I * (A - A') = 0 := by linear_combination -p1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hI)
    have e2 : A' = 0 := by
      have : Complex.I * ((-1 - om - om) * A') = 0 := by rw [e1] at p2; linear_combination -p2 - Complex.I * A' * om_sq
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hI)).resolve_left (sub_ne_zero.2 om_ne.symm)
    obtain ⟨f1, f2⟩ := crit_two h1 h2 (e1.trans e2) e2
    unfold z1 at f1; unfold z2 at f2
    have f1' := (mul_eq_zero.1 f1).resolve_left hI
    have f2' := (mul_eq_zero.1 f2).resolve_left (neg_ne_zero.2 hI)
    have f3 : x j = 0 := by
      have : (-1 - om - om) * x j = 0 := by linear_combination f1' - f2' - x j * om_sq
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 om_ne.symm)
    have f4 : x i = 0 := by rw [f3, mul_zero, add_zero] at f2'; exact f2'
    funext b; rcases hB b with rfl | rfl; exacts [f4, f3]
  · rw [ev_Qc, ev_Qc, (z_conj i j z).1, (z_conj i j z).2, qf_sym]
    unfold qf; simp only [map_mul, map_add, map_pow, Complex.conj_ofReal]

/-- the value of `Q_c` at `z_1 = conj z_2 = r exp(iθ)` -/
theorem Qc_value (c r θ : ℝ) : qf c (r * Complex.exp (θ * Complex.I)) ((starRingEnd ℂ) (r * Complex.exp (θ * Complex.I))) = ((2 * r ^ 11 * Real.cos (3 * θ) * (2 * Real.cos (6 * θ) + c) : ℝ) : ℂ) := by
  have h1 : (starRingEnd ℂ) (r * Complex.exp (θ * Complex.I)) = r * Complex.exp (-θ * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 2; ring
  have h2 : Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
  have h3 : ((Real.cos (3 * θ) : ℝ) : ℂ) = (Complex.exp (θ * Complex.I) ^ 3 + Complex.exp (-θ * Complex.I) ^ 3) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 3 <;> (push_cast; ring_nf)
  have h4 : ((Real.cos (6 * θ) : ℝ) : ℂ) = (Complex.exp (θ * Complex.I) ^ 6 + Complex.exp (-θ * Complex.I) ^ 6) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 3 <;> (push_cast; ring_nf)
  rw [h1]
  push_cast [h3, h4]
  clear h1 h3 h4
  generalize Complex.exp (θ * Complex.I) = E at *
  generalize Complex.exp (-θ * Complex.I) = E' at *
  have h5 : E ^ 3 * E' ^ 3 = 1 := by rw [← mul_pow, h2, one_pow]
  unfold qf
  linear_combination ((r : ℂ) ^ 11 * (E ^ 3 + E' ^ 3) * (E ^ 6 + c * (E ^ 3 * E' ^ 3) + E' ^ 6)) * h2 + ((r : ℂ) ^ 11 * (E ^ 3 + E' ^ 3) * c) * h5

theorem value_turned (c r φ : ℝ) : qf c (r * Complex.exp (((φ + 7 * Real.pi / 6 : ℝ) : ℂ) * Complex.I)) ((starRingEnd ℂ) (r * Complex.exp (((φ + 7 * Real.pi / 6 : ℝ) : ℂ) * Complex.I))) =
    ((r ^ 11 * PlaneArcs.F c φ : ℝ) : ℂ) := by
  rw [Qc_value]
  have h1 : Real.cos (3 * (φ + 7 * Real.pi / 6)) = Real.sin (3 * φ) := by
    rw [show 3 * (φ + 7 * Real.pi / 6) = (3 * φ - Real.pi / 2) + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_sub_pi_div_two]
  have h2 : Real.cos (6 * (φ + 7 * Real.pi / 6)) = -Real.cos (6 * φ) := by
    rw [show 6 * (φ + 7 * Real.pi / 6) = (6 * φ + Real.pi) + ((3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  rw [h1, h2]; unfold PlaneArcs.F; congr 1; ring

/-- the real point with a given value of `z_1` -/
def sol (j : B) (z : ℂ) : B → ℝ := fun b => if b = j then 2 / √3 * z.re else z.im + z.re / √3

theorem z1_sol {i j : B} (hij : i ≠ j) (z : ℂ) : z1 i j (fun b => (sol j z b : ℂ)) = z := by
  have h : (√3 : ℝ) ≠ 0 := by positivity
  have h' : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [z1, sol, if_neg hij, if_true, om_sq]
  unfold om
  apply Complex.ext
  · simp; field_simp
  · simp; field_simp; ring

theorem sol_z1 {i j : B} (hij : i ≠ j) (hB : ∀ b, b = i ∨ b = j) (v : B → ℝ) : sol j (z1 i j fun b => (v b : ℂ)) = v := by
  have h : (√3 : ℝ) ≠ 0 := by positivity
  have h1 : (z1 i j fun b => (v b : ℂ)).re = √3 / 2 * v j := by simp only [z1, om_sq]; unfold om; simp
  have h2 : (z1 i j fun b => (v b : ℂ)).im = v i - v j / 2 := by simp only [z1, om_sq]; unfold om; simp; ring
  funext b
  rcases hB b with rfl | rfl
  · simp only [sol, if_neg hij, h1, h2]; field_simp; ring
  · simp only [sol, if_true, h1]; field_simp

theorem z2_real (i j : B) (v : B → ℝ) : z2 i j (fun b => (v b : ℂ)) = (starRingEnd ℂ) (z1 i j fun b => (v b : ℂ)) := by
  have h : cjv (fun b => (v b : ℂ)) = fun b => (v b : ℂ) := funext fun b => Complex.conj_ofReal _
  have := (z_conj i j fun b => (v b : ℂ)).2
  rwa [h] at this

/-- the direction in which `Q_c = 0` -/
def ep : ℂ := Complex.exp (((7 * Real.pi / 6 : ℝ) : ℂ) * Complex.I)

theorem ep_ne : ep ≠ 0 := Complex.exp_ne_zero _
theorem polar (z : ℂ) : z = ‖z * ep⁻¹‖ * Complex.exp (((Complex.arg (z * ep⁻¹) + 7 * Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  exact (inv_mul_cancel_right₀ ep_ne z).symm

theorem angle_mem {c : ℝ} {z : ℂ} (h : qf c z ((starRingEnd ℂ) z) = 1) :
    z * ep⁻¹ ∈ Complex.slitPlane ∧ Complex.arg (z * ep⁻¹) ∈ Set.Ioo (-Real.pi) Real.pi ∧ ‖z * ep⁻¹‖ ^ 11 * PlaneArcs.F c (Complex.arg (z * ep⁻¹)) = 1 ∧ 0 < PlaneArcs.F c (Complex.arg (z * ep⁻¹)) := by
  have h1 : ‖z * ep⁻¹‖ ^ 11 * PlaneArcs.F c (Complex.arg (z * ep⁻¹)) = 1 := by
    have := value_turned c ‖z * ep⁻¹‖ (Complex.arg (z * ep⁻¹))
    rw [← polar z, h] at this
    exact_mod_cast this.symm
  have h2 : z * ep⁻¹ ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
  have h3 : Complex.arg (z * ep⁻¹) ≠ Real.pi := fun h0 => by
    rw [h0] at h1; unfold PlaneArcs.F at h1
    have : Real.sin (3 * Real.pi) = 0 := by have := Real.sin_nat_mul_pi 3; exact_mod_cast this
    rw [this] at h1; simp at h1
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨h3, h2⟩, ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) h3⟩, h1, ?_⟩
  by_contra h4
  have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (norm_nonneg (z * ep⁻¹)) 11) (not_lt.1 h4)
  linarith

/-- the real level set and the angles with a positive value -/
theorem level_angles {i j : B} (hij : i ≠ j) (hB : ∀ b, b = i ∨ b = j) (c : ℝ) :
    Nonempty (RealLevel (Qc i j c) ≃ₜ {φ : ℝ | φ ∈ Set.Ioo (-Real.pi) Real.pi ∧ 0 < PlaneArcs.F c φ}) := by
  let ζ : (B → ℝ) → ℂ := fun v => z1 i j fun b => (v b : ℂ)
  have hζ : ∀ v : B → ℝ, eval (fun b => (v b : ℂ)) (Qc i j c) = qf c (ζ v) ((starRingEnd ℂ) (ζ v)) := fun v => by rw [ev_Qc, z2_real]
  have hζc : Continuous ζ := by unfold ζ z1; fun_prop
  let ρ : ℝ → ℝ := fun φ => PlaneArcs.F c φ ^ (-(1 / 11) : ℝ)
  have hρ : ∀ φ, 0 < PlaneArcs.F c φ → 0 < ρ φ ∧ ρ φ ^ 11 * PlaneArcs.F c φ = 1 := fun φ h => by
    refine ⟨Real.rpow_pos_of_pos h _, ?_⟩
    have : ρ φ ^ 11 = PlaneArcs.F c φ ^ (-1 : ℝ) := by
      change (PlaneArcs.F c φ ^ (-(1 / 11) : ℝ)) ^ 11 = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]; norm_num
    rw [this, Real.rpow_neg_one, inv_mul_cancel₀ h.ne']
  let g : ℝ → ℂ := fun φ => ρ φ * Complex.exp (((φ + 7 * Real.pi / 6 : ℝ) : ℂ) * Complex.I)
  have hg : ∀ φ, g φ * ep⁻¹ = ρ φ * (Complex.cos φ + Complex.sin φ * Complex.I) := fun φ => by
    change _ * Complex.exp _ * _ = _
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc]
    exact (mul_inv_cancel_right₀ ep_ne _).trans (by rw [Complex.exp_mul_I])
  have mem : ∀ φ, 0 < PlaneArcs.F c φ → sol j (g φ) ∈ RealLevel (Qc i j c) := fun φ h => by
    change eval _ _ = 1
    rw [hζ]; change qf c (z1 i j fun b => (sol j (g φ) b : ℂ)) _ = 1
    rw [show ζ (sol j (g φ)) = g φ from z1_sol hij _, z1_sol hij, value_turned, (hρ φ h).2, Complex.ofReal_one]
  have hv : ∀ v : RealLevel (Qc i j c), qf c (ζ v.1) ((starRingEnd ℂ) (ζ v.1)) = 1 := fun v => by rw [← hζ]; exact v.2
  refine ⟨⟨⟨fun v => ⟨Complex.arg (ζ v.1 * ep⁻¹), (angle_mem (hv v)).2.1, (angle_mem (hv v)).2.2.2⟩, fun φ => ⟨sol j (g φ.1), mem φ.1 φ.2.2⟩, fun v => Subtype.ext ?_, fun φ => Subtype.ext ?_⟩, ?_, ?_⟩⟩
  · change sol j (g (Complex.arg (ζ v.1 * ep⁻¹))) = v.1
    obtain ⟨k1, k2, k3, k4⟩ := angle_mem (hv v)
    have h1 : ρ (Complex.arg (ζ v.1 * ep⁻¹)) = ‖ζ v.1 * ep⁻¹‖ := by
      obtain ⟨m1, m2⟩ := hρ _ k4
      exact (pow_left_inj₀ m1.le (norm_nonneg _) (by norm_num : (11 : ℕ) ≠ 0)).1 (mul_right_cancel₀ k4.ne' (m2.trans k3.symm))
    have h2 : g (Complex.arg (ζ v.1 * ep⁻¹)) = ζ v.1 := by
      change (ρ _ : ℂ) * _ = _
      rw [h1]; exact (polar _).symm
    rw [h2]; exact sol_z1 hij hB v.1
  · change Complex.arg (ζ (sol j (g φ.1)) * ep⁻¹) = φ.1
    rw [show ζ (sol j (g φ.1)) = g φ.1 from z1_sol hij _, hg, Complex.arg_mul_cos_add_sin_mul_I (hρ _ φ.2.2).1 ⟨φ.2.1.1, φ.2.1.2.le⟩]
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun v => ?_) _
    exact ContinuousAt.comp (f := fun v : RealLevel (Qc i j c) => ζ v.1 * ep⁻¹) (Complex.continuousAt_arg (angle_mem (hv v)).1) ((hζc.comp continuous_subtype_val).mul continuous_const).continuousAt
  · refine Continuous.subtype_mk ?_ _
    have hF : Continuous fun φ : {φ : ℝ | φ ∈ Set.Ioo (-Real.pi) Real.pi ∧ 0 < PlaneArcs.F c φ} => PlaneArcs.F c φ.1 := by unfold PlaneArcs.F; fun_prop
    have hr : Continuous fun φ : {φ : ℝ | φ ∈ Set.Ioo (-Real.pi) Real.pi ∧ 0 < PlaneArcs.F c φ} => ρ φ.1 := hF.rpow_const fun φ => Or.inl φ.2.2.ne'
    have hgc : Continuous fun φ : {φ : ℝ | φ ∈ Set.Ioo (-Real.pi) Real.pi ∧ 0 < PlaneArcs.F c φ} => g φ.1 := (Complex.continuous_ofReal.comp hr).mul (by fun_prop)
    refine continuous_pi fun b => ?_
    simp only [sol]
    split_ifs
    · exact continuous_const.mul (Complex.continuous_re.comp hgc)
    · exact (Complex.continuous_im.comp hgc).add ((Complex.continuous_re.comp hgc).div_const _)

/-- the Coxeter number of the symmetric group of degree 3 -/
theorem order_three (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {i j : B} (hij : i ≠ j) (hB : ∀ b, b = i ∨ b = j) (hM3 : M i j = 3) : χ.order = 3 := by
  have hM3' : M j i = 3 := by rw [← hM3]; exact M.symmetric j i
  have hc : χ.colour i ≠ χ.colour j := fun h => by
    have h1 := F16.Glue.orderOf_simple_mul_simple cs i j
    have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
      rw [(χ.comm i j h).mul_pow, pow_two, pow_two, cs.simple_mul_simple_self, cs.simple_mul_simple_self, one_mul]
    have h3 := orderOf_dvd_of_pow_eq_one h2
    rw [h1, hM3] at h3
    omega
  cases hi : χ.colour i with
  | false =>
    have hj : χ.colour j = true := by cases h : χ.colour j; exacts [absurd (hi.trans h.symm) hc, rfl]
    exact (CLRANK2.order_eq ⟨hM, hi, hj, hB⟩).trans hM3
  | true =>
    have hj : χ.colour j = false := by cases h : χ.colour j; exacts [rfl, absurd (hi.trans h.symm) hc]
    exact (CLRANK2.order_eq ⟨hM, hj, hi, fun b => (hB b).symm⟩).trans hM3'

/-- **Remark 6.7, third paragraph.** -/
theorem odd_example (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {i j : B} (hij : i ≠ j) (hB : ∀ b, b = i ∨ b = j) (hM3 : M i j = 3) :
    3 * χ.order + 2 = 11 ∧
    (∀ c : ℝ, c ≠ 2 → c ≠ -2 → IsGood cs 11 (Qc i j c) ∧ ∀ z, eval (cjv z) (Qc i j c) = (starRingEnd ℂ) (eval z (Qc i j c))) ∧
    (∀ (c r θ : ℝ) (v : B → ℝ), z1 i j (fun b => (v b : ℂ)) = r * Complex.exp (θ * Complex.I) →
      z2 i j (fun b => (v b : ℂ)) = (starRingEnd ℂ) (z1 i j fun b => (v b : ℂ)) ∧
      eval (fun b => (v b : ℂ)) (Qc i j c) = ((2 * r ^ 11 * Real.cos (3 * θ) * (2 * Real.cos (6 * θ) + c) : ℝ) : ℂ)) ∧
    (∀ c : ℝ, 2 < |c| → Nonempty (RealLevel (Qc i j c) ≃ₜ Fin 3 × ℝ)) ∧ (∀ c : ℝ, |c| < 2 → Nonempty (RealLevel (Qc i j c) ≃ₜ Fin 9 × ℝ)) ∧
    ∀ c c' : ℝ, 2 < |c| → |c'| < 2 → ∀ (hP : IsGood cs 11 (Qc i j c)) (hP' : IsGood cs 11 (Qc i j c')) (A : MulAction (W × DihedralGroup 11) hP.Lev), IsLevelAction hP A →
      ∀ (A' : MulAction (W × DihedralGroup 11) hP'.Lev), IsLevelAction hP' A' → ∀ (Y : Type) [TopologicalSpace Y] [MulAction (W × DihedralGroup 11) Y],
        ¬ ((letI := A; GEquiv (W × DihedralGroup 11) Y hP.Lev) ∧ (letI := A'; GEquiv (W × DihedralGroup 11) Y hP'.Lev)) := by
  have t : ∀ c : ℝ, 2 < |c| → Nonempty (RealLevel (Qc i j c) ≃ₜ Fin 3 × ℝ) := fun c hc => by
    obtain ⟨e⟩ := level_angles hij hB c; obtain ⟨e'⟩ := PlaneArcs.angles_three hc; exact ⟨e.trans e'⟩
  have n : ∀ c : ℝ, |c| < 2 → Nonempty (RealLevel (Qc i j c) ≃ₜ Fin 9 × ℝ) := fun c hc => by
    obtain ⟨e⟩ := level_angles hij hB c; obtain ⟨e'⟩ := PlaneArcs.angles_nine hc; exact ⟨e.trans e'⟩
  refine ⟨by rw [order_three hM χ hij hB hM3], fun c h1 h2 => Qc_good hij hB hM3 h1 h2, fun c r θ v hv => ⟨z2_real i j v, ?_⟩, t, n, fun c c' h h' hP hP' A hA A' hA' Y _ _ hY => ?_⟩
  · rw [ev_Qc, z2_real, hv, Qc_value]
  · obtain ⟨e⟩ := real_level_sets hP hP' A hA A' hA' Y hY.1 hY.2
    obtain ⟨e1⟩ := t c h; obtain ⟨e2⟩ := n c' h'
    have := lines_count ((e1.symm.toHomotopyEquiv.trans e).trans e2.toHomotopyEquiv)
    omega

end MilnorFibres.ConjugationExamples
end
