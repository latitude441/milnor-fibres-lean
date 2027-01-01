/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorLevels.MobiusExists
public import Library.MilnorLevels.LocallyNilpotent
public import Library.MilnorLevels.SimpleMatrix
public import MilnorFibres.ShortProofs.ClusterCount
public import MilnorFibres.ShortProofs.QuotientByW
public import MilnorFibres.ShortProofs.QuotientFibre

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Remark 9.1: the number of the spheres is the number of the (m-1)-clusters

PRINTED TEXT:
\begin{remark}
\emph{The quotient by $W$.} If we divide both sides of Theorem 1.1 by $W$, we get a $\mu_D$-homotopy equivalence between the generalized cluster complex of Fomin and Reading, with its rotation, and a fibre in the space $\VC/W\cong\C^n$. Indeed, two faces of $\Delta$ with the same $m$-labels are $\{[b;ul_b]\}$ and $\{[b;u'l_b]\}$, so $u'u^{-1}$ maps one to the other, and $|\Delta|/W$ is the realization of the complex of the $m$-clusters. If $P=\bar P(p_1,\dots,p_n)$ with basic invariants $p_i$, then $\{P=1\}/W=\{\bar P=1\}\subset\C^n$. By Proposition 9.2 below the number of the spheres is $\prod_i(mh+2-d_i)/d_i=\prod_i((m-1)h+d_i)/d_i$, where $d_i$ are the degrees and the equality holds because $d_i\mapsto h+2-d_i$ permutes them. This is the number of the $(m-1)$-clusters  [Fomin and Reading 2005].
\end{remark}

HAND PROOF.
1. Number the nodes `1, ..., n`. The matrices of `w ∈ W` on `V_ℂ` in the coordinates of the nodes give a homomorphism `rep : W → GL_n(ℂ)`. It is one-to-one, because `W` acts faithfully on `V`. A simple
reflection moves a point by a multiple of the simple root, so its matrix minus `1` has rank one. The simple reflections generate `W`. So the image `Gr` is a finite reflection group.
2. Let `p_1, ..., p_n` be real basic invariants of `W` of the degrees `d_i`. An invariant complex polynomial is `P_1 + i P_2` with real invariant `P_1, P_2`, so the `p_i` generate the complex invariants; the
`p_i` stay algebraically independent over `ℂ`. So the `p_i` are basic invariants of `Gr` with the same degrees.
3. A good form `Q` of degree `D` is a `Gr`-invariant form whose only critical point is `0`. The orbits of `W × 1` on `{Q = 1}` are the orbits of `Gr`. So `{Q = 1}/W = {Q̄ = 1}`.
4. Proposition 9.2 (b) for `Gr` gives a wedge of `∏ (mh+2-d_i)/d_i` spheres of dimension `n-1`. The map `d_i ↦ h+2-d_i` permutes the degrees, so this is `∏ ((m-1)h+d_i)/d_i`, the number of the
`(m-1)`-clusters (theorem `ClusterCount.number_of_lower_clusters`).
5. `{Q = 1}/W` is homotopy equivalent to the realization of the complex of the `m`-clusters (theorem `QuotientByW.quotient_equivalence`). So this complex has the same homotopy type.

FIDELITY STATEMENT
`spheres_are_clusters`: `W` irreducible, `m ≥ 2`, `h = χ.order`. A good form of degree `mh+2` exists. For each good form `Q` the quotient `{Q = 1}/W` (`QW`, the quotient by `W × 1`) is homotopy equivalent to
the wedge of `N` spheres of dimension `n-1`, where `N` is the number of the `(m-1)`-clusters (`P1OF.IsCl χ (m-1)`). The complex of the `m`-clusters (`R (Clus χ m)`) has the same type. Basic invariants of `W`
exist, and for each system of them the degrees are positive, `d_i ↦ h+2-d_i` permutes them, and `N` is each of the two printed products.
`matrix_group`: the link between the Coxeter group and the matrix group, steps 1 to 3, for each system of basic invariants of a finite Coxeter group.
CITED HYPOTHESIS of `spheres_are_clusters`: `MilnorBouquet` (Milnor 1968, Theorem 6.5 with Section 9). The printed proof of Proposition 9.2 cites it, and also Milnor and Orlik 1970, Theorem 1; that theorem is proved
(`CRGFIB.milnorOrlik`) and is not a hypothesis. `matrix_group` has no hypothesis of this kind.
NOT IN THIS FILE: the equivalence for the action of `μ_D` on the quotients, and the orbits of the faces; these are the theorems of `QuotientByW`.

READER VERDICTS

* `spheres_are_clusters`: WEAKER than the printed statement 9.1: Number of spheres, both products, d_i -> h+2-d_i and the count of (m-1)-clusters are all there. Missing: the mu_D-homotopy equivalence of cluster complex and {P=1}/W (only one common wedge type is given), and |Delta|/W = cluster complex. Conditional on two cited theorems (Milnor 1968; Milnor-Orlik 1970), which the paper cites too. This is the verdict on the earlier form; the second theorem is now proved and is no longer a hypothesis, and nothing else changed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `matrix_group`: WEAKER than the printed statement 9.1: {P=1}/W and {Pbar=1} are homeomorphic, but the map is not named: missing that it is induced by (p_1,...,p_n), and that it respects mu_D. Wider than the paper: any D, reducible W allowed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
noncomputable section
namespace MilnorFibres.SpheresAndClusters
open F1 F16
open MvPolynomial Module Matrix
open CRGFIB
open PaperIV (SphereWedge HomotopyEquivalent)
open ComplexParking (mat BasicInv IsDegrees IsRefl)
open N3REC HXP3T95HT MILROT QuotientByW
open private exists_mobius from Library.MilnorLevels.MobiusExists

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- the numbering of the nodes -/
abbrev nu : B ≃ Fin (Fintype.card B) := Fintype.equivFin B

/-- the action of `w` on `V_ℂ` in the numbered coordinates -/
def lin (w : W) : (Fin (Fintype.card B) → ℂ) →ₗ[ℂ] (Fin (Fintype.card B) → ℂ) :=
  (LinearMap.funLeft ℂ ℂ (nu (B := B)).symm).comp ((LINEZ.gC cs w).toLinearMap.comp (LinearMap.funLeft ℂ ℂ (nu (B := B))))
theorem lin_apply (w : W) (x : Fin (Fintype.card B) → ℂ) : lin cs w x = (LINEZ.gC cs w (x ∘ nu)) ∘ (nu (B := B)).symm := rfl

/-- the matrices of the elements of `W` -/
def matHom : W →* Matrix (Fin (Fintype.card B)) (Fin (Fintype.card B)) ℂ where
  toFun w := LinearMap.toMatrix' (lin cs w)
  map_one' := by
    rw [← LinearMap.toMatrix'_one]; congr 1
    refine LinearMap.ext fun x => ?_
    rw [lin_apply, LINEZ.gC_one]; funext i; simp
  map_mul' u v := by
    rw [← LinearMap.toMatrix'_mul]; congr 1
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, lin_apply, lin_apply, lin_apply, LINEZ.gC_mul]
    congr 2; funext i; simp

/-- `W` as a group of complex matrices: the homomorphism `W → GL_n(ℂ)` of the complexified reflection representation -/
def rep : W →* GL (Fin (Fintype.card B)) ℂ := (matHom cs).toHomUnits
theorem rep_mulVec (w : W) (x : Fin (Fintype.card B) → ℂ) : ((rep cs w : GL _ ℂ) : Matrix _ _ ℂ) *ᵥ x = (LINEZ.gC cs w (x ∘ nu)) ∘ (nu (B := B)).symm := by
  show LinearMap.toMatrix' (lin cs w) *ᵥ x = _
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', lin_apply]

attribute [irreducible] rep
/-- the group of matrices -/
abbrev Gr : Subgroup (GL (Fin (Fintype.card B)) ℂ) := (rep cs).range

theorem mat_rep (w : W) : mat (W := Gr cs) ⟨rep cs w, w, rfl⟩ = ((rep cs w : GL _ ℂ) : Matrix _ _ ℂ) := rfl

theorem rep_injective : Function.Injective (rep cs) := fun u v h => by
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun y => Finsupp.ext fun i => ?_)
  have h1 := (rep_mulVec cs u (CLFOLDOPP.cv y ∘ (nu (B := B)).symm)).symm.trans ((by rw [h]) : _ = _) |>.trans (rep_mulVec cs v (CLFOLDOPP.cv y ∘ (nu (B := B)).symm))
  have h2 := congrFun h1 (nu i)
  have e : (CLFOLDOPP.cv y ∘ (nu (B := B)).symm) ∘ nu = CLFOLDOPP.cv y := funext fun j => by simp
  simp only [e, Function.comp_apply, Equiv.symm_apply_apply, LINEZ.gC_cv] at h2
  exact Complex.ofReal_injective h2

theorem refl_simple (i : B) : IsRefl (W := Gr cs) ⟨rep cs (cs.simple i), cs.simple i, rfl⟩ := by
  unfold IsRefl; rw [mat_rep]
  have hv : ∀ x, ∃ c : ℂ, (1 - (rep cs (cs.simple i)).val) *ᵥ x = c • (CLFOLDOPP.cv (simpleRoot i) ∘ (nu (B := B)).symm) := fun x => by
    obtain ⟨c, hc⟩ : ∃ c : ℂ, LINEZ.gC cs (cs.simple i) (x ∘ nu) = x ∘ nu - c • CLFOLDOPP.cv (simpleRoot i) := ⟨_, CLSTEIN.gC_simple cs i _⟩
    refine ⟨c, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, rep_mulVec, hc]
    funext j; simp
  have hf : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 := F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i
  have ha : (1 - (rep cs (cs.simple i)).val) *ᵥ (CLFOLDOPP.cv (simpleRoot i) ∘ (nu (B := B)).symm) = (2 : ℂ) • (CLFOLDOPP.cv (simpleRoot i) ∘ (nu (B := B)).symm) := by
    have e : (CLFOLDOPP.cv (simpleRoot i) ∘ (nu (B := B)).symm) ∘ nu = CLFOLDOPP.cv (simpleRoot i) := funext fun j => by simp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, rep_mulVec, e, LINEZ.gC_cv, F16.Glue.geometricRepresentation_simple_apply, hf]
    funext j; simp [CLFOLDOPP.cv]
    try ring
  have hne : (CLFOLDOPP.cv (simpleRoot i) ∘ (nu (B := B)).symm) ≠ 0 := fun h => by
    have := congrFun h (nu i); simp [CLFOLDOPP.cv, simpleRoot] at this
  have hr : LinearMap.range (1 - (rep cs (cs.simple i)).val).mulVecLin = Submodule.span ℂ {CLFOLDOPP.cv (simpleRoot i) ∘ (nu (B := B)).symm} := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨c, hc⟩ := hv x
      rw [Matrix.mulVecLin_apply, hc]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨(2 : ℂ)⁻¹ • (CLFOLDOPP.cv (simpleRoot i) ∘ (nu (B := B)).symm), ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, ha, smul_smul]; norm_num
  rw [Matrix.rank, hr, finrank_span_singleton hne]

/-- the group of matrices is a finite group generated by reflections -/
theorem isReflGroup : IsReflGroup (Gr cs) where
  finite := Finite.of_surjective _ (rep cs).rangeRestrict_surjective
  gen := by
    refine eq_top_iff.2 ?_
    rintro ⟨_, w, rfl⟩ -
    show (rep cs).rangeRestrict w ∈ _
    induction w using cs.simple_induction_left with
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul_simple_left w i ih => rw [map_mul]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (refl_simple cs i)) ih

/-! ### real and complex invariants -/
theorem re_im (P : MvPolynomial B ℂ) : ∃ P1 P2 : MvPolynomial B ℝ, P = map (algebraMap ℝ ℂ) P1 + C Complex.I * map (algebraMap ℝ ℂ) P2 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a.re, C a.im, ?_⟩
    rw [map_C, map_C, ← C_mul, ← C_add]; congr 1
    show a = (a.re : ℂ) + Complex.I * (a.im : ℂ)
    rw [mul_comm]; exact (Complex.re_add_im a).symm
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp; obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a + c, b + d, by rw [map_add, map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨a, b, rfl⟩ := hp
    exact ⟨a * X i, b * X i, by rw [map_mul, map_mul, map_X]; ring⟩

theorem ev_real (P : MvPolynomial B ℝ) (v : B →₀ ℝ) : eval (CLFOLDOPP.cv v) (map (algebraMap ℝ ℂ) P) = ((eval (fun i => v i) P : ℝ) : ℂ) := by
  rw [eval_map]
  exact (MvPolynomial.eval₂_comp_left (algebraMap ℝ ℂ) (RingHom.id ℝ) (fun i => v i) P).symm

theorem ev_aeval (l : B → MvPolynomial B ℝ) (g : MvPolynomial B ℝ) (x : B → ℝ) : eval x (aeval l g) = eval (fun j => eval x (l j)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]
theorem ev_aeval_cx (l : B → MvPolynomial B ℝ) (g : MvPolynomial B ℝ) (z : B → ℂ) :
    eval z (map (algebraMap ℝ ℂ) (aeval l g)) = eval (fun j => eval z (map (algebraMap ℝ ℂ) (l j))) (map (algebraMap ℝ ℂ) g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X, eval_X]

/-- a real invariant is an invariant of the action on `V_ℂ` -/
theorem inv_cx {g : MvPolynomial B ℝ} (hg : PaperII.IsInvariant cs g) (w : W) (z : B → ℂ) : eval (LINEZ.gC cs w z) (map (algebraMap ℝ ℂ) g) = eval z (map (algebraMap ℝ ℂ) g) := by
  let l : B → MvPolynomial B ℝ := fun j => ∑ k, C (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot k) j) * X k
  have h1 : aeval l g = g := by
    refine MvPolynomial.funext fun x => ?_
    have e : ∀ j, eval x (l j) = F16.CoxeterSystem.geometricRepresentation cs w (Finsupp.equivFunOnFinite.symm x) j := fun j => by
      have h2 : Finsupp.equivFunOnFinite.symm x = ∑ k, x k • simpleRoot k := by
        ext i; simp [simpleRoot, Finsupp.single_apply]
      rw [h2, map_sum (F16.CoxeterSystem.geometricRepresentation cs w), Finsupp.finsetSum_apply]
      simp only [l, map_sum, map_mul, eval_C, eval_X, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h3 := hg w (Finsupp.equivFunOnFinite.symm x)
    rw [ev_aeval]
    simp only [e]
    exact h3
  have h5 : ∀ j, LINEZ.gC cs w z j = eval z (map (algebraMap ℝ ℂ) (l j)) := fun j => by
    simp only [l, LINEZ.gC, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, map_sum, map_mul, map_C, map_X, eval_C, eval_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  conv_rhs => rw [← h1, ev_aeval_cx]
  rw [funext h5]

variable {cs}
/-- the complex invariants in the numbered coordinates -/
def cxInv (f : PaperII.BasicInvariants cs) (i : Fin (Fintype.card B)) : MvPolynomial (Fin (Fintype.card B)) ℂ := rename nu (map (algebraMap ℝ ℂ) (f.generators i))

theorem eval_ren (x : Fin (Fintype.card B) → ℂ) (P : MvPolynomial B ℂ) (w : W) : eval (((rep cs w : GL _ ℂ) : Matrix _ _ ℂ) *ᵥ x) (rename nu P) = eval (LINEZ.gC cs w (x ∘ nu)) P := by
  rw [eval_rename, rep_mulVec]; congr 2; funext i; simp

/-- the basic invariants of the Coxeter system are basic invariants of the group of matrices, with the same degrees -/
theorem basicInv (f : PaperII.BasicInvariants cs) : BasicInv (Gr cs) (cxInv f) f.degree where
  hom i := ((f.homogeneous i).map (algebraMap ℝ ℂ)).rename_isHomogeneous
  inv := by
    rintro i ⟨_, w, rfl⟩ x
    unfold cxInv
    rw [mat_rep, eval_ren, inv_cx cs ((f.generates _).1 (Algebra.subset_adjoin ⟨i, rfl⟩)), eval_rename]
  gen := by
    intro p hp
    obtain ⟨P, hpP⟩ : ∃ P : MvPolynomial B ℂ, p = rename nu P := ⟨rename (nu (B := B)).symm p, by simp [rename_rename]⟩
    obtain ⟨P1, P2, hP⟩ := re_im P
    have hinv : ∀ (w : W) (v : B →₀ ℝ), eval (CLFOLDOPP.cv (F16.CoxeterSystem.geometricRepresentation cs w v)) P = eval (CLFOLDOPP.cv v) P := fun w v => by
      have h1 := hp ⟨rep cs w, w, rfl⟩ (CLFOLDOPP.cv v ∘ (nu (B := B)).symm)
      have e : (CLFOLDOPP.cv v ∘ (nu (B := B)).symm) ∘ nu = CLFOLDOPP.cv v := funext fun j => by simp
      rw [hpP, mat_rep, eval_ren, eval_rename, e, LINEZ.gC_cv] at h1
      exact h1
    have h12 : ∀ (w : W) (v : B →₀ ℝ), eval (fun i => F16.CoxeterSystem.geometricRepresentation cs w v i) P1 = eval (fun i => v i) P1 ∧
        eval (fun i => F16.CoxeterSystem.geometricRepresentation cs w v i) P2 = eval (fun i => v i) P2 := fun w v => by
      have h := hinv w v
      rw [hP] at h
      simp only [map_add, map_mul, eval_C, ev_real] at h
      have a := congrArg Complex.re h; have b := congrArg Complex.im h
      simp at a b
      exact ⟨a, b⟩
    obtain ⟨q1, h1⟩ := (Algebra.adjoin_range_eq_range_aeval ℝ f.generators ▸ (f.generates P1).2 fun w v => (h12 w v).1 : P1 ∈ (aeval f.generators).range)
    obtain ⟨q2, h2⟩ := (Algebra.adjoin_range_eq_range_aeval ℝ f.generators ▸ (f.generates P2).2 fun w v => (h12 w v).2 : P2 ∈ (aeval f.generators).range)
    have key : ∀ q : MvPolynomial (Fin (Fintype.card B)) ℝ, rename nu (map (algebraMap ℝ ℂ) (aeval f.generators q)) = aeval (cxInv f) (map (algebraMap ℝ ℂ) q) := fun q => by
      induction q using MvPolynomial.induction_on with
      | C a => simp [algebraMap_eq]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X]; rfl
    refine ⟨map (algebraMap ℝ ℂ) q1 + C Complex.I * map (algebraMap ℝ ℂ) q2, ?_⟩
    rw [hpP, hP, ← h1, ← h2, map_add, map_mul, rename_C]
    erw [key, key]
    rw [map_add, map_mul, aeval_C]; rfl

theorem deg_pos' (f : PaperII.BasicInvariants cs) (i : Fin (Fintype.card B)) : 0 < f.degree i := deg_pos (isReflGroup cs).finite (basicInv f) i

/-- the basic invariants have the degrees of the library theorem on the complex invariants -/
theorem degreesOf (f : PaperII.BasicInvariants cs) : SIGROWS.DegreesOf cs f.degree := by
  have hm : ∀ (w : W) (x : B → ℂ), (C86.mC cs w).mulVec x = LINEZ.gC cs w x := fun w x => by
    funext i
    simp only [Matrix.mulVec, dotProduct, C86.mC, Matrix.map_apply, C86.mR_apply, LINEZ.gC, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨fun i => map (algebraMap ℝ ℂ) (f.generators i), fun i => ⟨deg_pos' f i, (f.homogeneous i).map _, fun w x => ?_⟩, ?_, fun P hP => ?_⟩
  · rw [hm, inv_cx cs ((f.generates _).1 (Algebra.subset_adjoin ⟨i, rfl⟩))]
  · have h := basic_indep (isReflGroup cs).finite (basicInv f)
    rw [algebraicIndependent_iff_injective_aeval] at h ⊢
    refine Function.Injective.of_comp (f := rename (nu (B := B))) ?_
    convert h using 1
    funext q
    show rename nu (aeval _ q) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  · obtain ⟨q, hq⟩ := (basicInv f).gen (rename nu P) (by
      rintro ⟨_, w, rfl⟩ x
      rw [mat_rep, eval_ren, ← hm, hP w, eval_rename])
    rw [Algebra.adjoin_range_eq_range_aeval]
    refine ⟨q, rename_injective _ (nu (B := B)).injective ?_⟩
    rw [hq]
    show rename nu (aeval _ q) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl

/-- a good form is an invariant form of the group of matrices with the only critical point `0` -/
theorem critForm {D : ℕ} {Q : MvPolynomial B ℂ} (hQ : IsGood cs D Q) : IsCritForm (Gr cs) D (rename nu Q) where
  hom := hQ.hom.rename_isHomogeneous
  inv := by
    rintro ⟨_, w, rfl⟩ x
    rw [mat_rep, eval_ren, hQ.inv, eval_rename]
  crit v hv := by
    have h1 : v ∘ nu = 0 := hQ.crit _ fun i => by
      have := congrFun hv (nu i)
      simp only [NCL.Dat.grad, pderiv_rename (nu (B := B)).injective, eval_rename] at this
      exact this
    funext j
    have := congrFun h1 ((nu (B := B)).symm j)
    simpa using this

/-- the element `(w, 1)` -/
def gw1 (cs : CoxeterSystem M W) (D : ℕ) (w : W) : GG cs D := (w, 1)

/-- the quotient of the Milnor fibre by `W` is the quotient by the group of matrices -/
theorem quot_same {D : ℕ} {Q : MvPolynomial B ℂ} (hQ : IsGood cs D Q) : Nonempty (QW cs D hQ.Lev ≃ₜ Quotient (orb (Gr cs) (rename nu Q))) := by
  let E : hQ.Lev ≃ₜ Fib (rename (nu (B := B)) Q) := (Homeomorph.piCongrLeft (Y := fun _ => ℂ) (nu (B := B))).subtype fun z => by
    show eval z Q = 1 ↔ eval _ (rename nu Q) = 1
    rw [eval_rename]
    have : (Homeomorph.piCongrLeft (Y := fun _ => ℂ) (nu (B := B)) z) ∘ nu = z := funext fun i => Equiv.piCongrLeft_apply_apply (fun _ => ℂ) (nu (B := B)) z i
    rw [this]
  have hE : ∀ (z : hQ.Lev) i, (E z).1 (nu i) = z.1 i := fun z i => Equiv.piCongrLeft_apply_apply (fun _ => ℂ) (nu (B := B)) z.1 i
  have hr : ∀ x y : hQ.Lev, (∃ g ∈ W1 cs D, g • x = y) ↔ (orb (Gr cs) (rename nu Q)) (E x) (E y) := fun x y => by
    have k : ∀ w : W, ((rep cs w : GL _ ℂ) : Matrix _ _ ℂ) *ᵥ (E x).1 = (E y).1 ↔ LINEZ.gC cs w x.1 = y.1 := fun w => by
      rw [rep_mulVec, show (E x).1 ∘ nu = x.1 from funext (hE x)]
      constructor
      · intro h; funext i; rw [← hE y, ← h]; simp
      · intro h; funext j; obtain ⟨i, rfl⟩ := (nu (B := B)).surjective j; rw [hE y, ← h]; simp
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨⟨_, g.1, rfl⟩, (k g.1).2 ?_⟩
      have h2 : g.2 = 1 := hg
      show _ = g • x.1
      rw [MILROT.gg_smul, h2]; simp
    · rintro ⟨⟨_, w, rfl⟩, h⟩
      refine ⟨gw1 cs D w, rfl, Subtype.ext ?_⟩
      show gw1 cs D w • x.1 = y.1
      rw [MILROT.gg_smul]
      show (((1 : rootsOfUnity D ℂ) : ℂˣ) : ℂ) • LINEZ.gC cs w x.1 = y.1
      have := (k w).1 h
      simpa using this
  exact ⟨⟨⟨Quot.lift (fun x => Quotient.mk _ (E x)) fun x y h => Quotient.sound ((hr x y).1 h),
    Quotient.lift (fun y => Quot.mk _ (E.symm y)) fun x y h => Quot.sound ((hr _ _).2 (by simpa using h)),
    by rintro ⟨x⟩; exact congrArg (Quot.mk _) (E.symm_apply_apply x), by rintro ⟨y⟩; exact congrArg (Quotient.mk _) (E.apply_symm_apply y)⟩,
    continuous_quot_lift _ (continuous_quotient_mk'.comp E.continuous), continuous_quot_lift _ (continuous_quot_mk.comp E.symm.continuous)⟩⟩

theorem he_homeo {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (e : X ≃ₜ Y) (h : HomotopyEquivalent Y Z) : HomotopyEquivalent X Z := by
  obtain ⟨f, g, ⟨h1⟩, ⟨h2⟩⟩ := h
  let u : ContinuousMap.HomotopyEquiv Y Z := ⟨f, g, ⟨h1⟩, ⟨h2⟩⟩
  let v := e.toHomotopyEquiv.trans u
  exact ⟨v.toFun, v.invFun, v.left_inv, v.right_inv⟩

/-- **Remark 9.1: the number of the spheres is the number of the `(m-1)`-clusters.** Hand proof and fidelity: the head of the file. -/
theorem spheres_are_clusters (hMB : MilnorBouquet) (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) :
    -- a good form exists; for each good form `Q` the quotient `{Q = 1}/W` is a wedge of as many spheres of dimension `n - 1` as there are `(m-1)`-clusters
    (∃ Q : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) Q) ∧
    (∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q),
      HomotopyEquivalent (QW cs (m * χ.order + 2) hQ.Lev) (SphereWedge (Fintype.card B - 1) {C : Finset ((B →₀ ℝ) × ℕ) | P1OF.IsCl χ (m - 1) C}.ncard)) ∧
    -- so is the complex of the `m`-clusters
    HomotopyEquivalent (R (Clus χ m)) (SphereWedge (Fintype.card B - 1) {C : Finset ((B →₀ ℝ) × ℕ) | P1OF.IsCl χ (m - 1) C}.ncard) ∧
    -- this number is each of the two products over the degrees `d_i`, for each system of basic invariants of `W`, and one exists
    Nonempty (PaperII.BasicInvariants cs) ∧
    ∀ f : PaperII.BasicInvariants cs, (∀ i, 0 < f.degree i) ∧ (∃ σ : Equiv.Perm (Fin (Fintype.card B)), ∀ i, f.degree i + f.degree (σ i) = χ.order + 2) ∧
      ({C : Finset ((B →₀ ℝ) × ℕ) | P1OF.IsCl χ (m - 1) C}.ncard : ℚ) = ∏ i, (((m * χ.order + 2 : ℕ) : ℚ) - f.degree i) / f.degree i ∧
      ({C : Finset ((B →₀ ℝ) × ℕ) | P1OF.IsCl χ (m - 1) C}.ncard : ℚ) = ∏ i, (((m : ℚ) - 1) * χ.order + f.degree i) / f.degree i := by
  classical
  haveI : Nonempty B := hM.1
  letI : Fintype W := Fintype.ofFinite W
  obtain ⟨μ, hμ⟩ := exists_mobius cs
  have hne : Nonempty (PaperII.BasicInvariants cs) := (PaperII.theorem2c B W M cs χ hM μ hμ).1
  have hsym := fun f : PaperII.BasicInvariants cs => QuotientFibre.degrees_symmetric hM χ (degreesOf f)
  have hcl := fun f : PaperII.BasicInvariants cs => ClusterCount.number_of_lower_clusters hM χ hm f (deg_pos' f)
  obtain ⟨hex, heq⟩ := QuotientByW.quotient_equivalence hM χ hm
  have main : ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q),
      HomotopyEquivalent (QW cs (m * χ.order + 2) hQ.Lev) (SphereWedge (Fintype.card B - 1) {C : Finset ((B →₀ ℝ) × ℕ) | P1OF.IsCl χ (m - 1) C}.ncard) := fun Q hQ => by
    obtain ⟨f⟩ := hne
    obtain ⟨N, -, h2, h3⟩ := QuotientFibre.number_of_spheres hMB Fintype.card_pos (isReflGroup cs) ⟨_, basicInv f⟩ (h := χ.order) (m := m) (by omega) (hsym f) (critForm hQ)
    have : N = {C : Finset ((B →₀ ℝ) × ℕ) | P1OF.IsCl χ (m - 1) C}.ncard := by exact_mod_cast h2.trans (hcl f).symm
    rw [this] at h3
    exact he_homeo (quot_same hQ).some h3
  refine ⟨hex, main, ?_, hne, fun f => ⟨deg_pos' f, hsym f, ?_, hcl f⟩⟩
  · obtain ⟨Q, hQ⟩ := hex
    obtain ⟨A, -, h⟩ := heq Q hQ true
    letI := A
    obtain ⟨u, v, -, -, ⟨h1, -⟩, ⟨h2, -⟩⟩ := h
    obtain ⟨u', v', k1, k2⟩ := main Q hQ
    let a : ContinuousMap.HomotopyEquiv (R (Clus χ m)) (QW cs (m * χ.order + 2) hQ.Lev) := ⟨u, v, ⟨h1⟩, ⟨h2⟩⟩
    let b : ContinuousMap.HomotopyEquiv (QW cs (m * χ.order + 2) hQ.Lev) (SphereWedge (Fintype.card B - 1) {C : Finset ((B →₀ ℝ) × ℕ) | P1OF.IsCl χ (m - 1) C}.ncard) := ⟨u', v', k1, k2⟩
    exact ⟨(a.trans b).toFun, (a.trans b).invFun, (a.trans b).left_inv, (a.trans b).right_inv⟩
  · rw [hcl f, QuotientFibre.product_eq (deg_pos' f) (hsym f)]

/-- **the bridge**: `W` as a reflection group in `GL_n(ℂ)`. The basic invariants `p_i` of the Coxeter system are basic invariants of the group of matrices, with the same degrees, and `{Q = 1}/W = {Q̄ = 1}` for `Q = Q̄(p_1, …, p_n)` -/
theorem matrix_group (f : PaperII.BasicInvariants cs) :
    Function.Injective (rep cs) ∧ (∀ w x, ((rep cs w : GL _ ℂ) : Matrix _ _ ℂ) *ᵥ x = (LINEZ.gC cs w (x ∘ nu)) ∘ (nu (B := B)).symm) ∧
    IsReflGroup (Gr cs) ∧ BasicInv (Gr cs) (cxInv f) f.degree ∧ SIGROWS.DegreesOf cs f.degree ∧
    ∀ (D : ℕ) (Q : MvPolynomial B ℂ) (hQ : IsGood cs D Q), IsCritForm (Gr cs) D (rename nu Q) ∧ ∃ Qbar : MvPolynomial (Fin (Fintype.card B)) ℂ, rename nu Q = aeval (cxInv f) Qbar ∧
      Nonempty (QW cs D hQ.Lev ≃ₜ {y : Fin (Fintype.card B) → ℂ // eval y Qbar = 1}) := by
  refine ⟨rep_injective cs, rep_mulVec cs, isReflGroup cs, basicInv f, degreesOf f, fun D Q hQ => ⟨critForm hQ, ?_⟩⟩
  obtain ⟨q, hq⟩ := (basicInv f).gen _ (critForm hQ).inv
  obtain ⟨E, -⟩ := QuotientFibre.fibre_mod_W (isReflGroup cs).finite (basicInv f) (deg_pos' f) hq
  exact ⟨q, hq, ⟨(quot_same hQ).some.trans E⟩⟩
end MilnorFibres.SpheresAndClusters
end
