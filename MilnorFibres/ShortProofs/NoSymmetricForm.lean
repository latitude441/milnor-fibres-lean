/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 11, item 11: a group that is not real has no invariant symmetric bilinear form

PRINTED TEXT (Section 11, item (11)): "But if `W` is not real, there is no invariant symmetric bilinear form other than `0`, so the form `⟨q,q⟩` has no direct analogue."

HAND PROOF (Frobenius and Schur). Let `W ⊂ GL(V)` be finite and irreducible, and let `β ≠ 0` be an invariant symmetric bilinear form. Choose an invariant hermitian scalar product `( , )`, antilinear in the first argument, and define `J : V → V` by `β(x,y) = (Jx, y)`. The map `J` is antilinear and commutes with `W`. As `β` is symmetric, `(J²x, x) = β(Jx, x) = β(x, Jx) = (Jx, Jx) ≥ 0`. The map `J²` is linear and commutes with `W`, so by Schur's lemma it is a number `c`, and `c|x|² = |Jx|²`. So `c ≥ 0`, and `c ≠ 0`, since `J ≠ 0`. Put `J' = J/√c`. Then `J'² = 1`, and `V_0 = {x : J'x = x}` is a real subspace that is stable under `W`. Each `x` is `x_1 + i x_2` with `x_1 = (x + J'x)/2` and `x_2 = (x - J'x)/(2i)` in `V_0`, and `V_0 ∩ iV_0 = 0`. A real basis of `V_0` is a basis of `V` in which all elements of `W` have real matrices. So `W` is real.

FIDELITY. `V` is a complex vector space of finite dimension, `ρ` a representation of a finite group `G` on `V` that is irreducible: a stable subspace is `0` or `V`, and `V ≠ 0`. For the reflection representation of a well-generated irreducible complex reflection group this is the case of the paper. "Real" is: there is a basis of `V` in which all matrices of the group have real entries. `no_symmetric_form`: if the representation is not real, each invariant symmetric bilinear form is `0`. `real_of_symmetric` is the same fact in the positive form. No cited theorem.

Reader verdicts:
- `no_symmetric_form`: STRONGER, Section 11, item (11): For every finite group with an irreducible complex representation that is not real, not only for reflection groups.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.NoSymmetricForm
open Module

/-- there is a basis in which all matrices are real -/
def IsReal {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  ∃ (n : ℕ) (b : Basis (Fin n) ℂ V), ∀ g i j, (b.repr (ρ g (b j)) i).im = 0

/-- a stable subspace is `0` or `V` -/
def Irr {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  Nontrivial V ∧ ∀ U : Submodule ℂ V, (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤

/-- an antilinear involution that commutes with the group gives a real basis -/
theorem real_of_involution {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (J : V → V) (hadd : ∀ x y, J (x + y) = J x + J y) (hsm : ∀ (c : ℂ) x, J (c • x) = (starRingEnd ℂ) c • J x) (h2 : ∀ x, J (J x) = x) (hg : ∀ g x, J (ρ g x) = ρ g (J x)) : IsReal ρ := by
  classical
  have hr : ∀ (r : ℝ) (x : V), r • x = (r : ℂ) • x := fun r x => (algebraMap_smul ℂ r x).symm
  let V0 : Submodule ℝ V :=
    { carrier := {x | J x = x}
      add_mem' := fun {x y} hx hy => by rw [Set.mem_setOf_eq] at *; rw [hadd, hx, hy]
      zero_mem' := by have := hsm 0 0; simpa using this
      smul_mem' := fun r x hx => by rw [Set.mem_setOf_eq] at *; rw [hr, hsm, hx, Complex.conj_ofReal] }
  haveI : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  let b0 := finBasis ℝ V0
  let v : Fin (finrank ℝ V0) → V := fun i => (b0 i : V)
  have hJv : ∀ i, J (v i) = v i := fun i => (b0 i).2
  have hJsum : ∀ (s : Finset (Fin (finrank ℝ V0))) (c : Fin (finrank ℝ V0) → ℂ), J (∑ i ∈ s, c i • v i) = ∑ i ∈ s, (starRingEnd ℂ) (c i) • v i := fun s c => by
    induction s using Finset.induction_on with
    | empty => have := hsm 0 0; simpa using this
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, hsm, hJv, ih]
  have reli : ∀ c : Fin (finrank ℝ V0) → ℝ, ∑ i, (c i : ℂ) • v i = 0 → ∀ i, c i = 0 := fun c hc => by
    refine Fintype.linearIndependent_iff.1 b0.linearIndependent c (Subtype.ext ?_)
    rw [Submodule.coe_sum, Submodule.coe_zero, ← hc]
    exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul, hr]
  have hli : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h1 : ∑ i, (starRingEnd ℂ) (c i) • v i = 0 := by
      rw [← hJsum, hc]; have := hsm 0 0; simpa using this
    have hre : ∑ i, ((c i).re : ℂ) • v i = 0 := by
      have : (2 : ℂ) • ∑ i, ((c i).re : ℂ) • v i = 0 := by
        have e : ∑ i, c i • v i + ∑ i, (starRingEnd ℂ) (c i) • v i = 0 := by rw [hc, h1, add_zero]
        rw [← e, ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← add_smul, smul_smul, Complex.add_conj]; push_cast; rfl
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have him : ∑ i, ((c i).im : ℂ) • v i = 0 := by
      have : (2 * Complex.I) • ∑ i, ((c i).im : ℂ) • v i = 0 := by
        have e : ∑ i, c i • v i - ∑ i, (starRingEnd ℂ) (c i) • v i = 0 := by rw [hc, h1, sub_zero]
        rw [← e, ← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_smul, smul_smul, Complex.sub_conj]; push_cast; congr 1; ring
      exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    exact fun i => Complex.ext (reli _ hre i) (reli _ him i)
  have hin : ∀ x, J x = x → x ∈ Submodule.span ℂ (Set.range v) := fun x hx => by
    have h1 : ((∑ i, b0.repr ⟨x, hx⟩ i • b0 i : V0) : V) = x := by rw [b0.sum_repr]
    rw [← h1, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Submodule.coe_smul, hr]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := fun x _ => by
    have e : x = (2⁻¹ : ℂ) • (x + J x) + (2⁻¹ * Complex.I) • ((-Complex.I) • (x - J x)) := by
      rw [smul_smul, show 2⁻¹ * Complex.I * -Complex.I = (2⁻¹ : ℂ) by linear_combination (-(2⁻¹ : ℂ)) * Complex.I_mul_I, ← smul_add, show x + J x + (x - J x) = (2 : ℂ) • x by rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [e]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hin _ ?_)) (Submodule.smul_mem _ _ (hin _ ?_))
    · rw [hadd, h2, add_comm]
    · have hsub : J (x - J x) = J x - x := by
        rw [sub_eq_add_neg, hadd, ← neg_one_smul ℂ (J x), hsm, h2]; simp [sub_eq_add_neg]
      rw [hsm, hsub, map_neg, Complex.conj_I, neg_neg, neg_smul, ← smul_neg, neg_sub]
  let b := Basis.mk hli hsp
  have hb : ∀ i, b i = v i := fun i => Basis.mk_apply hli hsp i
  refine ⟨_, b, fun g i j => ?_⟩
  have h1 : J (ρ g (b j)) = ρ g (b j) := by rw [hg, hb, hJv]
  have h3 : ∀ k, (starRingEnd ℂ) (b.repr (ρ g (b j)) k) = b.repr (ρ g (b j)) k := by
    have h4 : ∑ k, (starRingEnd ℂ) (b.repr (ρ g (b j)) k) • b k = ∑ k, b.repr (ρ g (b j)) k • b k := by
      have h5 := hJsum Finset.univ fun k => b.repr (ρ g (b j)) k
      simp only [← hb] at h5
      rw [← h5, b.sum_repr, h1]
    intro k
    have h6 := b.repr_sum_self fun k => (starRingEnd ℂ) (b.repr (ρ g (b j)) k)
    rw [h4, b.repr_sum_self] at h6
    exact (congrFun h6 k).symm
  exact Complex.conj_eq_iff_im.1 (h3 i)

/-- the case of a unitary representation -/
theorem real_unitary {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hirr : Irr ρ)
    (hu : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) (β : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hs : ∀ x y, β x y = β y x) (hi : ∀ g x y, β (ρ g x) (ρ g y) = β x y) (h0 : β ≠ 0) : IsReal ρ := by
  haveI := hirr.1
  let J : V → V := fun x => (InnerProductSpace.toDual ℂ V).symm (LinearMap.toContinuousLinearMap (β x))
  have hJ : ∀ x y, inner ℂ (J x) y = β x y := fun x y => InnerProductSpace.toDual_symm_apply
  have hadd : ∀ x y, J (x + y) = J x + J y := fun x y => ext_inner_right ℂ fun z => by rw [inner_add_left, hJ, hJ, hJ, map_add]; rfl
  have hsm : ∀ (c : ℂ) x, J (c • x) = (starRingEnd ℂ) c • J x := fun c x => ext_inner_right ℂ fun z => by
    rw [inner_smul_left, hJ, hJ, map_smul, Complex.conj_conj]; rfl
  have hinv : ∀ g x, ρ g (ρ g⁻¹ x) = x := fun g x => by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hg : ∀ g x, J (ρ g x) = ρ g (J x) := fun g x => ext_inner_right ℂ fun z => by
    conv_rhs => rw [← hinv g z, hu, hJ]
    rw [hJ, ← hi g x, hinv]
  let T : V →ₗ[ℂ] V := { toFun := fun x => J (J x), map_add' := fun x y => by rw [hadd, hadd], map_smul' := fun c x => by rw [hsm, hsm, Complex.conj_conj]; rfl }
  have hT : ∀ x, inner ℂ (T x) x = inner ℂ (J x) (J x) := fun x => by
    show inner ℂ (J (J x)) x = _
    rw [hJ, hs, ← hJ]
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  have hall : ∀ x, T x = c • x := by
    rcases hirr.2 (Module.End.eigenspace T c) (fun g x hx => by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      show J (J (ρ g x)) = _
      rw [hg, hg, show J (J x) = c • x from hx, map_smul]) with h | h
    · exact absurd h hc
    · exact fun x => Module.End.mem_eigenspace_iff.1 (h ▸ Submodule.mem_top)
  have hcx : ∀ x, (starRingEnd ℂ) c * (‖x‖ : ℂ) ^ 2 = (‖J x‖ : ℂ) ^ 2 := fun x => by
    have := hT x
    rwa [hall, inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  obtain ⟨x0, hx0⟩ : ∃ x, J x ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (LinearMap.ext fun x => LinearMap.ext fun y => by rw [← hJ, h x, inner_zero_left]; rfl)
  have hx00 : x0 ≠ 0 := fun h => hx0 (by have := hsm 0 0; rw [h]; simpa using this)
  let r : ℝ := ‖J x0‖ ^ 2 / ‖x0‖ ^ 2
  have hr0 : 0 < r := div_pos (pow_pos (norm_pos_iff.2 hx0) 2) (pow_pos (norm_pos_iff.2 hx00) 2)
  have hcr : c = (r : ℂ) := by
    have hn : ((‖x0‖ : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx00))
    have h1 : (starRingEnd ℂ) c = (r : ℂ) := by
      rw [eq_div_of_mul_eq hn (hcx x0)]; simp only [r]; push_cast; rfl
    rw [← Complex.conj_conj c, h1, Complex.conj_ofReal]
  let a : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  have ha : a * a * c = 1 := by
    rw [hcr]; show ((_ : ℝ) : ℂ) * ((_ : ℝ) : ℂ) * _ = 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr0.le, inv_mul_cancel₀ hr0.ne', Complex.ofReal_one]
  have hac : (starRingEnd ℂ) a = a := Complex.conj_ofReal _
  refine real_of_involution ρ (fun x => a • J x) (fun x y => by rw [hadd, smul_add]) (fun c x => by rw [hsm, smul_smul, smul_smul, mul_comm]) (fun x => ?_) fun g x => by rw [hg, map_smul]
  show a • J (a • J x) = x
  rw [hsm, hac, show J (J x) = c • x from hall x, smul_smul, smul_smul, ha, one_smul]

/-- the scalar product that is the mean over the group -/
def meanCore {G V : Type*} [Group G] [Fintype G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : Representation ℂ G V) : InnerProductSpace.Core ℂ V where
  inner x y := ∑ g, inner ℂ (ρ g x) (ρ g y)
  conj_inner_symm x y := by rw [map_sum]; exact Finset.sum_congr rfl fun g _ => inner_conj_symm _ _
  re_inner_nonneg x := by rw [map_sum]; exact Finset.sum_nonneg fun g _ => inner_self_nonneg
  add_left x y z := by simp only [map_add, inner_add_left, Finset.sum_add_distrib]
  smul_left x y c := by simp only [map_smul, inner_smul_left, Finset.mul_sum]
  definite x hx := by
    have h1 : ∑ g, ‖ρ g x‖ ^ 2 = 0 := by
      have := congrArg Complex.re hx
      simpa [← Complex.ofReal_pow, ← Complex.ofReal_sum, inner_self_eq_norm_sq_to_K] using this
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => sq_nonneg _).1 h1 1 (Finset.mem_univ _)
    simpa using h2

/-- a finite irreducible group with an invariant symmetric bilinear form `≠ 0` is real -/
theorem real_of_symmetric {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hirr : Irr ρ)
    (β : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hs : ∀ x y, β x y = β y x) (hi : ∀ g x y, β (ρ g x) (ρ g y) = β x y) (h0 : β ≠ 0) : IsReal ρ := by
  classical
  haveI := Fintype.ofFinite G
  let n := finrank ℂ V
  let e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) := LinearEquiv.ofFinrankEq _ _ (by simp [n])
  let c0 : InnerProductSpace.Core ℂ V :=
    { inner := fun x y => inner ℂ (e x) (e y)
      conj_inner_symm := fun x y => inner_conj_symm _ _
      re_inner_nonneg := fun x => inner_self_nonneg
      add_left := fun x y z => by simp only [map_add, inner_add_left]
      smul_left := fun x y c => by simp only [map_smul, inner_smul_left]
      definite := fun x hx => e.map_eq_zero_iff.1 (inner_self_eq_zero.1 hx) }
  letI N0 : NormedAddCommGroup V := c0.toNormedAddCommGroup
  letI I0 : InnerProductSpace ℂ V := InnerProductSpace.ofCore c0.toCore
  let c1 : InnerProductSpace.Core ℂ V := meanCore ρ
  letI N1 : NormedAddCommGroup V := c1.toNormedAddCommGroup
  letI I1 : InnerProductSpace ℂ V := InnerProductSpace.ofCore c1.toCore
  refine @real_unitary G V _ N1 I1 _ ρ hirr (fun g x y => ?_) β hs hi h0
  show c1.inner (ρ g x) (ρ g y) = c1.inner x y
  show ∑ k, _ = ∑ k, _
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => ?_
  simp only [Equiv.coe_mulRight, map_mul, Module.End.mul_apply]

/-- **Section 11, item 11.** If the finite irreducible group is not real, there is no invariant symmetric bilinear form other than `0`. -/
theorem no_symmetric_form {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hirr : Irr ρ) (hW : ¬ IsReal ρ)
    (β : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hs : ∀ x y, β x y = β y x) (hi : ∀ g x y, β (ρ g x) (ρ g y) = β x y) : β = 0 :=
  not_not.1 fun h => hW (real_of_symmetric ρ hirr β hs hi h)
end MilnorFibres.NoSymmetricForm
end
#print axioms MilnorFibres.NoSymmetricForm.no_symmetric_form
