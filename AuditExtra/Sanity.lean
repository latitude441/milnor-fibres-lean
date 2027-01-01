/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Challenge
public import Library.MilnorTools.HopfGeTwo
public import Library.MilnorTools.IsolNotRel
public import Library.MilnorTools.LocClosed
public import Library.MilnorSteps.RealLevelSets

@[expose] public section

/-!
# Boundary examples for the definitions under Theorems 1.1 and 1.2

Part 1 is about the definitions of `AuditExtra/Challenge.lean`, with the group of order two on a line as a full model. Part 2 is about the
definitions of the library that the statements of the release use. Each example is a small case in which the value is known, or a case that
the definition must reject.
-/


noncomputable section

/-! ## Part 1: the definitions of the Challenge file -/

namespace MilnorFibres.Sanity

open MvPolynomial MilnorFibres.Challenge

section general

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Group W] {M : CoxeterMatrix ι} {cs : CoxeterSystem M W} (S : Setting cs)

/-- `⟨α_i, α_i⟩ = 2`. -/
example (i : ι) : gram M i i = 2 := by simp [gram]

/-- `⟨α_i, α_j⟩ = -1` for `M i j = 3`, and `0` for `M i j = 2`. -/
example (i j : ι) (h : M i j = 3) : gram M i j = -1 := by simp [gram, h, Real.cos_pi_div_three]
example (i j : ι) (h : M i j = 2) : gram M i j = 0 := by simp [gram, h, Real.cos_pi_div_two]

/-- The form in the basis of the simple roots. -/
theorem ip_simpleRoot (i j : ι) : ip M (Challenge.simpleRoot i) (Challenge.simpleRoot j) = gram M i j := by
  simp [ip, Challenge.simpleRoot, Pi.single_apply]

/-- `ω_i` is the dual basis, if the Gram matrix is invertible. -/
example (h : IsUnit (gram M).det) (i j : ι) : ip M (weight M i) (Challenge.simpleRoot j) = if i = j then 1 else 0 := by
  have := congrFun (congrFun (Matrix.nonsing_inv_mul (gram M) h) i) j
  simpa [ip, weight, Challenge.simpleRoot, Pi.single_apply, Matrix.mul_apply, Matrix.one_apply] using this

/-- Nodes with `M i j = 3` are joined in the diagram, nodes with `M i j = 2` are not. -/
example (i j : ι) (hij : i ≠ j) (h : M i j = 3) : (diagram M).Adj i j := by simp [diagram, hij, h]
example (i j : ι) (h : M i j = 2) : ¬ (diagram M).Adj i j := by simp [diagram, h, M.symmetric j i]

/-- `s_i α_i = -α_i`. -/
example (i : ι) : (S.ρ (cs.simple i)).mulVec (Challenge.simpleRoot i) = -Challenge.simpleRoot i := by
  rw [S.reflection, ip_simpleRoot, show gram M i i = 2 by simp [gram], two_smul]; abel

/-- `F_0 = 1`, `F_1 = c_0` and `F_(-1) = c_(-1)⁻¹`. -/
example : S.F 0 = 1 := by simp [Setting.F]
example : S.F 1 = S.c 0 := by simp [Setting.F]
example : S.F (-1) = (S.c (-1))⁻¹ := by
  change S.F (Int.negSucc 0) = _
  simp [Setting.F]

/-- `F_(t+1) = F_t c_t` for all integers `t`. -/
example (t : ℤ) : S.F (t + 1) = S.F t * S.c t := by
  match t with
  | Int.ofNat n =>
    rw [show Int.ofNat n + 1 = Int.ofNat (n + 1) from rfl]
    simp [Setting.F, List.range_succ]
  | Int.negSucc 0 =>
    rw [show Int.negSucc 0 + 1 = Int.ofNat 0 from rfl]
    simp [Setting.F, show Int.negSucc 0 = -1 from rfl]
  | Int.negSucc (n + 1) =>
    rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n from by omega]
    simp only [Setting.F, List.range_succ (n := n + 1), List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_singleton]
    rw [mul_assoc, show (-(((n + 1 : ℕ) : ℤ) + 1)) = Int.negSucc (n + 1) from by omega, inv_mul_cancel, mul_one]

/-- `D = 2` at the level `0`, and the shift raises the time by `D`. -/
example : S.D 0 = 2 := by simp [Setting.D]
example (m : ℕ) (x : ℤ × ι) : (S.shift m x).1 = x.1 + S.D m := by simp [Setting.shift, Setting.turn, Setting.D]; ring

/-- `x[0] = x`, and `x[2]` has the index of `x`. -/
example (x : ℤ × ι) : S.turn 0 x = x := by simp [Setting.turn]
example (x : ℤ × ι) : (S.turn 2 x).2 = x.2 := by simp [Setting.turn]

/-- `x` is a lift of its label, and so is `sh x`. -/
example (m : ℕ) (x : ℤ × ι) : x ∈ S.label m x ∧ S.shift m x ∈ S.label m x := ⟨.refl _, .rel _ _ rfl⟩

/-- `[sh x; (-1)^m y] = [x; y]`. -/
example (m : ℕ) (x : ℤ × ι) (y : ι → ℝ) : S.cls m (S.shift m x) ((-1 : ℝ) ^ m • y) = S.cls m x y := by
  have e : Relation.EqvGen (fun a b => b = (S.shift m a.1, (-1 : ℝ) ^ m • a.2)) (x, y) (S.shift m x, (-1 : ℝ) ^ m • y) := .rel _ _ rfl
  ext p; exact ⟨fun h => e.trans _ _ _ h, fun h => (e.symm _ _).trans _ _ _ h⟩

/-- The neutral element acts as the identity, and `S_1² = 1`. -/
example (v : Set ((ℤ × ι) × (ι → ℝ))) : S.actV 1 v = v := by simp [Setting.actV]
example (v : Set ((ℤ × ι) × (ι → ℝ))) : S₁ (S₁ v) = v := by simp [S₁, Set.image_image]

/-- The coordinates of a point of the realization are not all zero, and the empty complex would have no points. -/
example (m : ℕ) : (0 : Set ((ℤ × ι) × (ι → ℝ)) → ℝ) ∉ S.realization m := by simp [Setting.realization]

/-- A point of the realization that is a vertex. -/
example (m : ℕ) (A) (hA : S.IsFacet m A) (v) (hv : v ∈ A) : Pi.single v 1 ∈ S.realization m := by
  classical
  refine ⟨fun u => ?_, ⟨A, hA, fun u hu => ?_⟩, ?_⟩
  · by_cases h : u = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · by_cases h : u = v
    · exact h ▸ hv
    · simp [Pi.single_eq_of_ne h] at hu
  · rw [finsum_eq_single _ v fun u hu => Pi.single_eq_of_ne hu _]; simp

/-- Zero is not a good form, and neither is a constant: every point is critical. -/
example (m : ℕ) : ¬ S.IsGoodForm m 0 := fun h => by
  have := S.connected.nonempty
  have := (h.critical 1).1 (by simp)
  exact one_ne_zero (congrFun this (Classical.arbitrary ι))
example (m : ℕ) (a : ℂ) : ¬ S.IsGoodForm m (C a) := fun h => by
  have := S.connected.nonempty
  have := (h.critical 1).1 (by simp)
  exact one_ne_zero (congrFun this (Classical.arbitrary ι))

end general

/-- The identity of the vertices gives the identity of the realization, and a constant map collects all weights in one point. -/
example {X : Type} (b : X → ℝ) : push id b = b := by ext v; simp [push]
example : push (fun _ : Fin 2 => (0 : Fin 2)) ![1 / 3, 2 / 3] 0 = 1 := by
  simp [push, finsum_eq_sum_of_fintype, Fin.sum_univ_two]; norm_num

/-- `(1, i)` is not a real point, and `(1, 2)` is one. -/
example : ¬ IsReal ![1, Complex.I] := fun ⟨y, h⟩ => by have := congrArg Complex.im (congrFun h 1); simp at this
example : IsReal ![1, 2] := ⟨![1, 2], by ext i; fin_cases i <;> simp⟩

/-- The fibre of `x²` over `1` contains `1` and `-1`, and not `i`. -/
example : (fun _ => 1) ∈ Setting.fibre (X () ^ 2 : MvPolynomial Unit ℂ) ∧ (fun _ => -1) ∈ Setting.fibre (X () ^ 2 : MvPolynomial Unit ℂ) ∧
    (fun _ => Complex.I) ∉ Setting.fibre (X () ^ 2 : MvPolynomial Unit ℂ) := by
  simp only [Setting.fibre, Set.mem_ofPred_eq, map_pow, eval_X, Complex.I_sq]; norm_num

section equivariant

variable {Γ E : Type} [TopologicalSpace E]

/-- A stable subspace is a retract of itself and is homeomorphic and homotopy equivalent to itself. -/
theorem retract_self {ψ : Γ → E → E} {Y : Set E} (h : Stable ψ Y) : EquivariantStrongDeformationRetract ψ Y Y :=
  ⟨subset_rfl, h, h, fun _ y => y, continuousOn_snd, fun _ _ => ⟨continuousOn_id, Set.mapsTo_id _, fun _ _ _ => rfl⟩,
    fun _ hy => ⟨rfl, hy⟩, fun _ _ _ _ => rfl⟩
theorem homeo_self {ψ : Γ → E → E} {Y : Set E} (h : Stable ψ Y) : EquivariantlyHomeomorphic ψ ψ Y Y :=
  have hi : IsEquivariantMap ψ ψ Y Y id := ⟨continuousOn_id, Set.mapsTo_id _, fun _ _ _ => rfl⟩
  ⟨h, h, id, id, hi, hi, fun _ _ => rfl, fun _ _ => rfl⟩
theorem equiv_self {ψ : Γ → E → E} {Y : Set E} (h : Stable ψ Y) : EquivariantlyHomotopyEquivalent ψ ψ Y Y :=
  have hi : IsEquivariantMap ψ ψ Y Y id := ⟨continuousOn_id, Set.mapsTo_id _, fun _ _ _ => rfl⟩
  have hh : EquivariantlyHomotopic ψ ψ Y Y (id ∘ id) id := ⟨fun _ y => y, continuousOn_snd, fun _ _ => hi, fun _ _ => ⟨rfl, rfl⟩⟩
  ⟨h, h, id, id, hi, hi, hh, hh⟩

/-- A point is not homotopy equivalent to the empty space. -/
example (ψ : Unit → ℝ → ℝ) : ¬ EquivariantlyHomotopyEquivalent ψ ψ {0} ∅ :=
  fun ⟨_, _, _, _, hf, _⟩ => hf.2.1 (Set.mem_singleton 0)

/-- The equivariance is not empty: for `x ↦ -x` no equivariant map takes the line to the point `1`. -/
example : ¬ ∃ f, IsEquivariantMap (fun (_ : Unit) (x : ℝ) => -x) (fun (_ : Unit) (x : ℝ) => -x) Set.univ {1} f := by
  rintro ⟨f, -, h1, h2⟩
  have a : f 0 = 1 := h1 (Set.mem_univ 0)
  have b : f 0 = -f 0 := by simpa using h2 () 0 (Set.mem_univ _)
  linarith

/-- Two points do not retract to one of them. -/
example : ¬ EquivariantStrongDeformationRetract (fun (_ : Unit) (x : ℝ) => x) {0} {0, 1} := by
  rintro ⟨-, -, -, H, hc, hm, h01, -⟩
  have hp : IsPreconnected ((fun t : ℝ => H t 1) '' Set.Icc 0 1) :=
    isPreconnected_Icc.image _ (hc.comp (f := fun t : ℝ => (t, (1 : ℝ))) (s := Set.Icc 0 1) (by fun_prop) fun t ht => ⟨ht, by simp⟩)
  have h0 := h01 1 (by simp)
  have a : (1 : ℝ) ∈ (fun t : ℝ => H t 1) '' Set.Icc 0 1 := ⟨0, by simp, h0.1⟩
  have b : (0 : ℝ) ∈ (fun t : ℝ => H t 1) '' Set.Icc 0 1 := ⟨1, by simp, h0.2⟩
  obtain ⟨t, ht, e⟩ := hp.ordConnected.out b a (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  have := (hm t ht).2.1 (show (1 : ℝ) ∈ ({0, 1} : Set ℝ) by simp)
  simp only at e
  rw [e] at this
  norm_num at this

end equivariant

/-! ### The group of order two on a line: a full model of the data, with a good form -/

section line

/-- The diagram with one node. -/
def M1 : CoxeterMatrix Unit where
  M := fun _ _ => 1
  isSymm := by ext; rfl
  diagonal := fun _ => rfl
  off_diagonal := fun i j h => (h rfl).elim

abbrev cs1 : CoxeterSystem M1 M1.Group := M1.toCoxeterSystem

theorem lift1 : M1.IsLiftable fun _ => (-1 : Matrix Unit Unit ℝ) := fun _ _ => by simp

/-- The sign of an element of the group of order two. -/
def rho1 : M1.Group →* Matrix Unit Unit ℝ := cs1.lift ⟨_, lift1⟩

theorem rho1_simple (i : Unit) : rho1 (cs1.simple i) = -1 := cs1.lift_apply_simple lift1 i

/-- `W = {1, s}` acts on the line by `s x = -x`. -/
def S1 : Setting cs1 where
  ρ := rho1
  reflection i x := by
    rw [rho1_simple]
    ext j; simp [ip, gram, Challenge.simpleRoot, M1, Matrix.neg_mulVec]; ring
  connected := { preconnected := fun _ _ => .rfl, nonempty := ⟨()⟩ }
  colour _ := 0
  proper i j h := (h.ne rfl).elim

theorem mem_two (w : M1.Group) : w = 1 ∨ w = cs1.simple () := by
  induction w using cs1.simple_induction_left with
  | one => exact .inl rfl
  | mul_simple_left w i ih =>
    obtain rfl | rfl := ih
    · exact .inr (mul_one _)
    · exact .inl (cs1.simple_mul_simple_self ())

instance : Finite M1.Group :=
  Set.finite_univ_iff.1 ((Set.toFinite {1, cs1.simple ()}).subset fun w _ => mem_two w)

theorem rho_simple : S1.ρ (cs1.simple ()) = -1 := rho1_simple ()

/-- The Coxeter number of the group of order two is `2`, and `D = 2m + 2`. -/
theorem h_line : S1.h = 2 := by
  have a : S1.c 0 = cs1.simple () := by simp [Setting.c, S1]
  have b : S1.c 1 = 1 := by simp [Setting.c, S1]
  have n : cs1.simple () ≠ 1 := fun e => by
    have := congrFun (congrFun (rho_simple.symm.trans ((congrArg S1.ρ e).trans (map_one _))) ()) ()
    norm_num at this
  rw [Setting.h, a, b, mul_one]
  exact orderOf_eq_prime ((pow_two _).trans (cs1.simple_mul_simple_self ())) n

theorem D_line (m : ℕ) : S1.D m = 2 * m + 2 := by rw [Setting.D, h_line, mul_comm]

theorem act_line (w : M1.Group) (x : Unit → ℂ) : S1.act w x = x ∨ S1.act w x = -x := by
  obtain rfl | rfl := mem_two w
  · left; ext i; simp [Setting.act, Matrix.mulVec, dotProduct]
  · right; ext i; rw [Setting.act, rho_simple]; simp [Matrix.mulVec, dotProduct]

/-- `x^D` is a good form for the group of order two (Example 2.3), at each level. -/
theorem good_line (m : ℕ) : S1.IsGoodForm m (X () ^ S1.D m) where
  homogeneous := by simpa using (isHomogeneous_X ℂ ()).pow (S1.D m)
  invariant w x := by
    obtain e | e := act_line w x <;> rw [e]
    simp only [map_pow, eval_X, Pi.neg_apply, D_line]
    exact Even.neg_pow ⟨m + 1, by ring⟩ _
  critical x := by
    constructor
    · intro h
      have h1 := h ()
      rw [Derivation.leibniz_pow, pderiv_X_self] at h1
      simp only [D_line, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast, map_pow, eval_X] at h1
      ext i
      have h2 := (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast (by omega : 2 * m + 2 ≠ 0))
      exact pow_eq_zero_iff (by omega) |>.1 h2
    · rintro rfl i
      rw [Derivation.leibniz_pow, pderiv_X_self]
      simp [D_line]

/-- `x^(D+1)` is not a good form: it has a wrong degree. -/
example (m : ℕ) : ¬ S1.IsGoodForm m (X () ^ (S1.D m + 1)) := fun h => by
  have h2 : (X () ^ (S1.D m + 1) : MvPolynomial Unit ℂ).IsHomogeneous (S1.D m + 1) := by simpa using (isHomogeneous_X ℂ ()).pow (S1.D m + 1)
  exact absurd (h.homogeneous.inj_right h2 (pow_ne_zero _ (X_ne_zero ()))) (by omega)

/-- The hypotheses of Theorem 1.1 hold for the group of order two, so the statement has content there. -/
example (h : Theorem_1_1) : ∃ P, S1.IsGoodForm 2 P := (h Unit M1.Group M1 cs1 S1 2 le_rfl).1

end line

end MilnorFibres.Sanity

/-! ## Part 2: the definitions of the library under the statements of the release -/

namespace MilnorFibres.SanityLibrary

open MvPolynomial F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

section roots

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The roots have the length one here: the form of the print is twice this one. -/
example (i : B) : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 := by
  simp [F16.CoxeterMatrix.geometricForm, simpleRoot]
example (i j : B) (h : M i j = 3) : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -(1 / 2) := by
  simp [F16.CoxeterMatrix.geometricForm, simpleRoot, h, Real.cos_pi_div_three]

/-- The simple reflection turns its root around. -/
theorem refl_root (i : B) : F16.CoxeterMatrix.geometricReflection M i (simpleRoot i) = -simpleRoot i := by
  simp [F16.CoxeterMatrix.geometricReflection, F16.CoxeterMatrix.geometricForm, simpleRoot, two_smul]
example (i : B) : F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i := by
  rw [F16.CoxeterSystem.geometricRepresentation, CoxeterSystem.lift_apply_simple]; exact refl_root i

/-- `α_i` is a positive root, and `-α_i` is a root that is not positive. -/
theorem root_mem (i : B) : simpleRoot i ∈ positiveRoots cs :=
  ⟨⟨1, i, by simp⟩, fun j => by by_cases h : i = j <;> simp [simpleRoot, Finsupp.single_apply, h]⟩
theorem neg_root_mem (i : B) : -simpleRoot i ∉ positiveRoots cs := fun h => by
  have := h.2 i; simp [simpleRoot] at this; linarith
example (i : B) : -simpleRoot i ∈ roots cs :=
  ⟨cs.simple i, i, by rw [F16.CoxeterSystem.geometricRepresentation, CoxeterSystem.lift_apply_simple]; exact refl_root i⟩
example (i : B) : ¬ IsNonneg (-simpleRoot i) := fun h => by have := h i; simp [simpleRoot] at this; linarith

/-- Two commuting nodes are not joined, and two nodes with `M i j = 3` are. -/
example (i j : B) (h : M i j = 2) : ¬ (coxeterGraph M).Adj i j := by simp [coxeterGraph, h, M.symmetric j i]
example (i j : B) (hij : i ≠ j) (h : M i j = 3) : (coxeterGraph M).Adj i j := by simp [coxeterGraph, hij, h]

/-- One node is irreducible, two commuting nodes are not. -/
example : F16.IsIrreducible Sanity.M1 := ⟨⟨()⟩, { preconnected := fun _ _ => .rfl, nonempty := ⟨()⟩ }⟩
example (M : CoxeterMatrix (Fin 2)) (h : M 0 1 = 2) : ¬ F16.IsIrreducible M := fun ⟨_, hc⟩ => by
  obtain ⟨p⟩ := hc.preconnected 0 1
  cases p with
  | cons a q =>
    clear q
    rename_i v
    fin_cases v
    · exact a.ne rfl
    · simp [coxeterGraph, h, M.symmetric 1 0] at a

variable (χ : Bicolouring cs)

/-- An empty colour class has the product `1`, and then the order is that of the other product. -/
theorem prod_empty (b : Bool) (h : ∀ i, χ.colour i ≠ b) : χ.prod b = 1 := by
  have : Finset.univ.filter (fun i => χ.colour i = b) = ∅ := by simp [Finset.filter_eq_empty_iff, h]
  simp only [Bicolouring.prod, this, Finset.noncommProd_empty]
example (h : ∀ i, χ.colour i ≠ false) : χ.order = orderOf (χ.prod true) := by
  rw [Bicolouring.order, prod_empty χ false h, mul_one]

/-- The labels: `(α_i, k)` for `1 ≤ k ≤ m`, and `(-α_i, 1)`. -/
example [Finite W] (m : ℕ) (i : B) : (simpleRoot i, m + 1) ∉ labelsM cs m := by simp [labelsM]
example [Finite W] (m : ℕ) (i : B) : (-simpleRoot i, 2) ∉ labelsM cs m := by simp [labelsM, neg_root_mem]
example [Finite W] (m : ℕ) (hm : 1 ≤ m) (i : B) : (-simpleRoot i, 1) ∈ labelsM cs m := by simp [labelsM, aPos, hm]
example [Finite W] (i : B) : -simpleRoot i ∈ aPos cs := by simp [aPos]

/-- The rotation of the labels raises a colour below `m`, and turns a black simple root around. -/
example (m k : ℕ) (hk : k < m) (i : B) : rotP χ m (simpleRoot i, k) = (simpleRoot i, k + 1) := by simp [rotP, root_mem, hk]
theorem RP_black (i : B) (h : χ.colour i = true) : RP χ (simpleRoot i) = -simpleRoot i := by rw [RP, ite_eq_left ⟨i, h, rfl⟩]
example (m : ℕ) (i : B) (h : χ.colour i = true) : rotP χ m (simpleRoot i, m) = (-simpleRoot i, 1) := by simp [rotP, RP_black χ i h]

/-- `-α_i` is compatible with a label whose root has the coefficient `0` at `i`. -/
example (m : ℕ) (i : B) (b : (B →₀ ℝ) × ℕ) (h : b.1 i = 0) : CompatP χ m (-simpleRoot i, 1) b := ⟨0, i, rfl, h⟩

/-- The empty set and the set `{-α_i}` are faces of the cluster complex, and the empty set is a face of the parking complex. -/
example [Finite W] (m : ℕ) : ∅ ∈ gammaP χ m := by simp [gammaP]
example [Finite W] (m : ℕ) (hm : 1 ≤ m) (i : B) : {(-simpleRoot i, 1)} ∈ gammaP χ m := by
  simp [gammaP, labelsM, aPos, hm]
theorem empty_mem_cpfL [Finite W] (m : ℕ) : ∅ ∈ cpfL cs χ m := by
  letI : Fintype W := Fintype.ofFinite W
  simp only [cpfL, Finset.mem_image, Finset.mem_product]
  exact ⟨(∅, 1), ⟨by simp [gammaP], by simp⟩, by simp [pf]⟩
example (z : W) : pf χ ∅ z = ∅ := by simp [pf]

/-- The signs of the two colours, and `λ` at `0`. -/
example (i : B) (h : χ.colour i = true) : TWU.epsCol χ i = 1 := by simp [TWU.epsCol, h]
example (i : B) (h : χ.colour i = false) : TWU.epsCol χ i = -1 := by simp [TWU.epsCol, h]
example (i : B) (h : χ.colour i = true) : TWU.lamV χ (simpleRoot i) = TWM.fundW M i := by simp [TWU.lamV, simpleRoot, TWU.epsCol, h]
example (k : ℕ) : lamL χ (0, k) = 0 := by simp [lamL, TWU.lamV]
example (i : B) : TWM.corootPair M (simpleRoot i) i = 2 := by
  simp [TWM.corootPair, F16.CoxeterMatrix.geometricForm, simpleRoot]

/-- The neutral element fixes each vertex. `R` raises a colour below `m`, and turns a black simple root and its point around. -/
example (v : FussVtx B) : R3EVEN.fuAct cs 1 v = v := by simp [R3EVEN.fuAct]
example (m k : ℕ) (hk : k < m) (i : B) (y) : R3EVEN.fuR χ m ⟨simpleRoot i, k, y⟩ = ⟨simpleRoot i, k + 1, y⟩ := by simp [R3EVEN.fuR, root_mem, hk]
example (m : ℕ) (i : B) (h : χ.colour i = true) (y) : R3EVEN.fuR χ m ⟨simpleRoot i, m, y⟩ = ⟨-simpleRoot i, 1, -y⟩ := by
  rw [R3EVEN.fuR, ite_eq_right (by simp), ite_eq_left (.inl ⟨i, h, rfl⟩)]
example (m : ℕ) (i : B) (h : χ.colour i = false) (y) : R3EVEN.fuS χ m ⟨-simpleRoot i, 1, y⟩ = ⟨simpleRoot i, m, -y⟩ := by
  rw [R3EVEN.fuS, ite_eq_left ⟨i, h, rfl⟩, neg_neg]

/-- The complexified action and the coordinates. -/
example [Finite W] (z : B → ℂ) : LINEZ.gC cs 1 z = z := by rw [LINEZ.gC_one]
example (f : LINEZ.EndV B) : f 0 = 0 := map_zero f
example (i : B) : CLFOLDOPP.cv (simpleRoot i) i = 1 := by simp [CLFOLDOPP.cv, simpleRoot]

/-- Zero is not a good form for a group of positive rank. A good form takes the value `1` on its level. -/
example [Nonempty B] (D : ℕ) : ¬ MILROT.IsGood cs D 0 := fun h =>
  one_ne_zero (congrFun (h.crit 1 (by simp)) (Classical.arbitrary B))
example [Finite W] {D : ℕ} {P : MvPolynomial B ℂ} (h : MILROT.IsGood cs D P) (z : B → ℂ) : z ∈ h.Lev ↔ eval z P = 1 := Iff.rfl
example [Finite W] (D : ℕ) (z : B → ℂ) : (1 : MILROT.GG cs D) • z = z := one_smul _ z

/-- In an action with `IsRot` the neutral element fixes the triple of each vertex, and the identity of the complex shows `CpfEquiv`. -/
example [Finite W] (m : ℕ) (s : Bool) (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a) (v) :
    MILROT.vv (a.smul 1 v) = MILROT.vv v := by
  rw [h.W 1 v rfl]; change R3EVEN.fuAct cs (1 : W) _ = _; simp [R3EVEN.fuAct]
example [Finite W] (m : ℕ) (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h) :
    letI := a; haveI : N3REC.GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h⟩
    MILROT.CpfEquiv χ m a h (HXP3T95HT.R (MILROT.Kx χ m)) :=
  letI := a; haveI : N3REC.GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h⟩
  ⟨.id _, .id _, fun _ _ => rfl, fun _ _ => rfl, ⟨.refl _, fun _ _ _ => rfl⟩, ⟨.refl _, fun _ _ _ => rfl⟩⟩

/-- `⟨q, q⟩` is `0` for `q = 0`. -/
example : EVMIL.sqQ M (0 : B → MvPolynomial B ℂ) = 0 := by simp [EVMIL.sqQ]

/-- The vertices and the faces: the empty set of vertices is a face, and each vertex of the type is a vertex of the complex. -/
example [Finite W] (m : ℕ) : (∅ : Finset (MILROT.VT χ m)) ∈ MILROT.Kx χ m := by simp [MILROT.Kx, empty_mem_cpfL]
example [Finite W] (m : ℕ) (v : MILROT.VT χ m) : MILROT.vv v ∈ verts (cpfL cs χ m) := v.2

/-- The group `W × D_{2D}` has the order `2D · |W|`. -/
example (D : ℕ) [NeZero D] : Nat.card (PLDIH.DG cs D) = Nat.card W * (2 * D) := by
  rw [Nat.card_prod, DihedralGroup.nat_card]

/-- The action on `V_ℂ`: complex conjugation takes `i` to `-i`. -/
example (D : ℕ) (a : MulAction (PLDIH.DG cs D) (B → ℂ)) (h : PLDIH.IsCj cs D a) (i : B) :
    a.smul (1, .sr 0) (fun _ => Complex.I) i = -Complex.I := by rw [h.S]; simp
/-- An action with `IsDih` agrees with the action of `W`. -/
example [Finite W] (m : ℕ) (s : Bool) (a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : PLDIH.IsDih χ m s a) (v) :
    MILROT.vv (a.smul (1, 1) v) = MILROT.vv v := by rw [h.W]; simp [R3EVEN.fuAct]

end roots

section spaces

/-- The vertices of a complex are the points `v` with `{v}` a face. -/
example : verts ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 3))) = {0, 1} := by decide

/-- The realization of an edge contains its middle point; the realization of two points does not. -/
example : ![1 / 2, 1 / 2] ∈ HXP3T95HW.Coord ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) :=
  ⟨fun a => by fin_cases a <;> norm_num, {0, 1}, by simp, fun a h => by fin_cases a <;> simp at h, by simp; norm_num⟩
example : ![1 / 2, 1 / 2] ∉ HXP3T95HW.Coord ({∅, {0}, {1}} : Finset (Finset (Fin 2))) := by
  rintro ⟨-, s, hs, -, h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  obtain rfl | rfl | rfl := hs <;> simp at h <;> norm_num at h
example : IsEmpty (HXP3T95HT.R (∅ : Finset (Finset (Fin 2)))) := ⟨fun ⟨_, _, _, hs, _⟩ => by simp at hs⟩

variable {G A : Type} [Group G] [TopologicalSpace A] [MulAction G A]

/-- The set with the empty face only is stable. -/
example [DecidableEq A] : N3REC.GInv G ({∅} : Finset (Finset A)) := ⟨by simp⟩

/-- `(g x)(v) = x(g⁻¹ v)` on the realization. -/
example {V : Type} [Fintype V] [DecidableEq V] [MulAction G V] {L : Finset (Finset V)} [N3REC.GInv G L] (g : G) (x : HXP3T95HT.R L) (v : V) :
    (g • x).1 v = x.1 (g⁻¹ • v) := rfl

/-- The identity is equivariant and homotopic to itself, and each space is `G`-homotopy equivalent to itself. -/
theorem eqv_id : N3REC.Eqv G (ContinuousMap.id A) := fun _ _ => rfl
theorem gho_refl : N3REC.GHo G (ContinuousMap.id A) (ContinuousMap.id A) := ⟨.refl _, fun _ _ _ => rfl⟩
example : N3REC.GEquiv G A A := ⟨.id A, .id A, eqv_id, eqv_id, gho_refl, gho_refl⟩
/-- A point is not equivalent to the empty space. -/
example [IsEmpty A] [MulAction G Unit] : ¬ N3REC.GEquiv G Unit A := fun ⟨f, _⟩ => isEmptyElim (f ())

end spaces

end MilnorFibres.SanityLibrary
