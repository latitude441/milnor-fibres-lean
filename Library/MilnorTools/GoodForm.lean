/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OddLevelsESixSeven
public import Library.MilnorTools.SpringerEigen
public import Library.MilnorTools.BasicTwoH

@[expose] public section

/-!
# Good invariant forms, the unitary model, and the full equivariant statement for one type

HAND PROOF. Let `D = mh + 2` and let `G = W × ℤ/D` act on `V_ℂ`, where `k` in `ℤ/D` acts by a power of a primitive root of unity.
1. `cx`, `cx_act`: real coordinates of `V` give complex coordinates of `V_ℂ`, and a real operator has the same matrix in both.
2. `real_ex`: in orthonormal coordinates `W` is a finite real reflection group, and `N3LAST.FEX.form_20_1_all` gives for each `m ≥ 1` an invariant homogeneous polynomial of degree `D` with a gradient that is `0` only at `0`.
3. `good_form`: this polynomial in the coordinates of step 1 is a `W`-invariant function on the unitary model. The scalars of `ℤ/D` do not change it, because its degree is `D`. Its derivative is not `0` outside `0`.
4. `model_ex`: `W` acts on `ℂ^n` by real orthogonal matrices and `ℤ/D` by scalars of absolute value `1` (`sc_add`, `sc_nrm`, `cm_nrm`). So the product acts by isometries, and this is the unitary model.
5. `full_of`: the full statement for one matrix has three parts: an action on the vertices of the complex, a unitary model, and for each invariant form with an isolated critical point the equivariant homotopy equivalence of the complex and the level set `{f = 1}`. The first two and the existence of a form are theorems; the last part is the hypothesis `ODDEQ`.
6. `full_e6`, `full_e7`, `full_e8`: step 5 with the statements `ODDEQ` for `E₆`, `E₇`, `E₈`.

FIDELITY. This is a support file and states no printed result. The three theorems for `E₆`, `E₇`, `E₈` have one cited theorem, the theorem of Jacobinski on stably free cancellation, as the named hypothesis `JacobinskiSFC`. The other theorems of the file have no such hypothesis.
-/

namespace N3Cor
end N3Cor

set_option autoImplicit false


noncomputable section

namespace Fr1Oj

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor Topology Set N3REC N3RATL N3CANC N3LAT Fr1G3 N3LAST

open scoped TensorProduct

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section coord

variable {B : Type} {n : ℕ}

/-- the complex coordinates `V_ℂ → ℂ^n` of real coordinates `V → ℝ^n` -/
def cx (e : (B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) : ROTHOM.VC B ≃ₗ[ℂ] (Fin n → ℂ) :=
  (LinearEquiv.baseChange ℝ ℂ (B →₀ ℝ) (Fin n → ℝ) e).trans (TensorProduct.piScalarRight ℝ ℂ ℂ (Fin n))

theorem cx_tmul (e : (B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (z : ℂ) (v : B →₀ ℝ) (i : Fin n) : cx e (z ⊗ₜ v) i = (e v i : ℂ) * z := by
  change TensorProduct.piScalarRight ℝ ℂ ℂ (Fin n) (LinearEquiv.baseChange ℝ ℂ (B →₀ ℝ) (Fin n → ℝ) e (z ⊗ₜ v)) i = _
  rw [LinearEquiv.baseChange_tmul, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  exact Complex.real_smul

/-- a real operator with the matrix `R` in the real coordinates has the matrix `R` in the complex coordinates -/
theorem cx_act (e : (B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (R : Matrix (Fin n) (Fin n) ℝ) (h : ∀ v, e (T v) = R.mulVec (e v)) (x : ROTHOM.VC B) :
    cx e (LinearMap.baseChange ℂ T x) = (cm R).mulVec (cx e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mulVec_add]
  | tmul z v =>
    funext i
    rw [LinearMap.baseChange_tmul, cx_tmul, h, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cx_tmul, Complex.ofReal_mul]
    change _ = ((R i j : ℝ) : ℂ) * _
    ring

end coord

section good

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem real_ex (cs : CoxeterSystem M W) (hI : IsIrreducible M) (χ : Bicolouring cs) : ∃ (n : ℕ) (ρ : W →* Matrix (Fin n) (Fin n) ℝ) (e : (B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ)),
    Orth ρ ∧ (∀ (w : W) v, e (F16.CoxeterSystem.geometricRepresentation cs w v) = (ρ w).mulVec (e v)) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ p : Po n, InvPoly ρ p ∧ p.IsHomogeneous (m * χ.order + 2) ∧ OnlyZero (grad p) := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hI
  obtain ⟨ρ, hR⟩ := N3RECB.realizes_ex Q
  obtain ⟨hO, e, he⟩ := id hR
  letI : Fintype W := Fintype.ofFinite W
  letI : Fintype Q.G := Fintype.ofFinite W
  obtain ⟨h1, h2⟩ := N3RECB.realizes_refl hR
  refine ⟨_, ρ, e, hO, he, fun m hm => ?_⟩
  obtain ⟨p, -, a, b, c⟩ := N3LAST.FEX.form_20_1_all h1 h2 hm (Or.inl rfl)
  exact ⟨p, a, b, c⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

/-- **A good form exists**, every finite irreducible `W`, every `m ≥ 1`, no hypothesis. -/
theorem good_form (hI : IsIrreducible M) (hm : 1 ≤ m) {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hL : IsVC (χ := χ) (m := m) L) :
    ∃ f : E → ℂ, ∃ _ : Iv (GD χ m) f, PolF (m * χ.order + 2) f ∧ ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0 := by
  obtain ⟨n, ρ, e, -, he, h⟩ := real_ex cs hI χ
  obtain ⟨p, h1, h2, h3⟩ := h m hm
  let T : E ≃ₗ[ℂ] (Fin n → ℂ) := L.symm.trans (cx e)
  have hp : PolF (m * χ.order + 2) fun x => MvPolynomial.eval (T x) p := PolF.mk' h2 T.toLinearMap
  refine ⟨_, iv_of_W hL hp fun w x => ?_, hp, nd_of T h3⟩
  obtain ⟨y, rfl⟩ := L.surjective x
  have e1 : ∀ z, T (L z) = cx e z := fun z => congrArg (cx e) (L.symm_apply_apply z)
  change MvPolynomial.eval (T _) p = MvPolynomial.eval (T _) p
  rw [hL.w, e1, e1, cx_act e _ _ (he w), h1.eval_eq]

end good

section model

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem sc_one (k : ℕ) : sc χ m k = sc χ m 1 ^ k := by
  unfold sc
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem sc_add (a b : ZMod (dg χ m)) : sc χ m (a + b).val = sc χ m a.val * sc χ m b.val := by
  rw [sc_one, sc_one a.val, sc_one b.val, ← pow_add, ZMod.val_add]
  have h : sc χ m 1 ^ (dg χ m) = 1 := sc_pow 1
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) (dg χ m), pow_add, pow_mul, h, one_pow, mul_one]

theorem sc_nrm (k : ℕ) : ‖sc χ m k‖ = 1 := by
  have h : ‖sc χ m k‖ ^ (m * χ.order + 2) = 1 := by rw [← norm_pow, sc_pow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h

theorem cm_nrm {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (h : R * R.transpose = 1) (x : Fin n → ℂ) : ∑ i, ‖(cm R).mulVec x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have key : ∀ y : Fin n → ℂ, ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := fun y => by
    rw [dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have h2 : (cm R).conjTranspose * cm R = 1 := by
    have e : (cm R).conjTranspose = cm R.transpose := by
      ext i j; exact Complex.conj_ofReal _
    rw [e, ← cm_mul, mul_eq_one_comm.1 h]; exact cm_one
  apply Complex.ofReal_injective
  rw [key, key, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]

/-- **The unitary model `E` of `V_ℂ` exists**, every finite irreducible `W` and every `m`. -/
theorem model_ex (hI : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : FiniteDimensional ℂ E) (_ : DistribMulAction (GD χ m) E)
    (_ : UA (GD χ m) E) (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L := by
  obtain ⟨n, ρ, e, hO, he, -⟩ := real_ex cs hI χ
  let T : (Fin n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  let S : GD χ m → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun g x => (sc χ m (pr g).1)⁻¹ • T ((cm (ρ g.1)).mulVec (T.symm x))
  letI act : DistribMulAction (GD χ m) (EuclideanSpace ℂ (Fin n)) :=
    { smul := S
      one_smul := fun x => by
        change (sc χ m (ZMod.val (0 : ZMod (dg χ m))))⁻¹ • T ((cm (ρ 1)).mulVec (T.symm x)) = x
        rw [ZMod.val_zero, sc_one, pow_zero, inv_one, one_smul, map_one, show cm (1 : Matrix (Fin n) (Fin n) ℝ) = 1 from cm_one, Matrix.one_mulVec, LinearEquiv.apply_symm_apply]
      mul_smul := fun g g' x => by
        change (sc χ m (ZMod.val (Multiplicative.toAdd g.2 + Multiplicative.toAdd g'.2)))⁻¹ • T ((cm (ρ (g.1 * g'.1))).mulVec (T.symm x)) =
          (sc χ m (ZMod.val (Multiplicative.toAdd g.2)))⁻¹ • T ((cm (ρ g.1)).mulVec (T.symm ((sc χ m (ZMod.val (Multiplicative.toAdd g'.2)))⁻¹ • T ((cm (ρ g'.1)).mulVec (T.symm x)))))
        rw [sc_add, mul_inv, map_mul, cm_mul, map_smul T.symm, LinearEquiv.symm_apply_apply, Matrix.mulVec_smul, map_smul T, smul_smul, Matrix.mulVec_mulVec]
      smul_zero := fun g => by
        change (sc χ m (pr g).1)⁻¹ • T ((cm (ρ g.1)).mulVec (T.symm 0)) = 0
        rw [map_zero, Matrix.mulVec_zero, map_zero, smul_zero]
      smul_add := fun g x y => by
        change (sc χ m (pr g).1)⁻¹ • T ((cm (ρ g.1)).mulVec (T.symm (x + y))) = (sc χ m (pr g).1)⁻¹ • T ((cm (ρ g.1)).mulVec (T.symm x)) + (sc χ m (pr g).1)⁻¹ • T ((cm (ρ g.1)).mulVec (T.symm y))
        rw [map_add, Matrix.mulVec_add, map_add, smul_add] }
  have hs : ∀ (g : GD χ m) (x : EuclideanSpace ℂ (Fin n)), g • x = (sc χ m (pr g).1)⁻¹ • T ((cm (ρ g.1)).mulVec (T.symm x)) := fun g x => rfl
  refine ⟨EuclideanSpace ℂ (Fin n), inferInstance, inferInstance, inferInstance, act, ⟨fun g c x => ?_, fun g x => ?_⟩, (cx e).trans T, ⟨fun w x => ?_, fun k x => ?_⟩⟩
  · rw [hs, hs, map_smul, Matrix.mulVec_smul, map_smul, smul_comm]
  · rw [hs, norm_smul, norm_inv, sc_nrm, inv_one, one_mul]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact cm_nrm _ (hO _) _
  · rw [hs]
    change (sc χ m (ZMod.val (0 : ZMod (dg χ m))))⁻¹ • T ((cm (ρ w)).mulVec (T.symm (T (cx e x)))) = T (cx e _)
    rw [ZMod.val_zero, sc_one, pow_zero, inv_one, one_smul, LinearEquiv.symm_apply_apply, cx_act e _ _ (he w)]
  · rw [hs]
    change (sc χ m _)⁻¹ • T ((cm (ρ 1)).mulVec (T.symm x)) = _
    rw [map_one, show cm (1 : Matrix (Fin n) (Fin n) ℝ) = 1 from cm_one, Matrix.one_mulVec, LinearEquiv.apply_symm_apply]
    rfl

end model

section rows

/-- **The full row for the matrix `M`**: for each finite Coxeter system of type `M`, each two-colouring and each odd `m ≥ 3`, with `D = m h + 2` and `G = W × ℤ/D`:
(1) there is an action `A` of `G` on the vertices of `CPF^(m)(W)` in which `(w, k)` is `R^k w`, and it keeps the faces; (2) there is a unitary model `E` of `V_ℂ`, `(w, k)` acting as `exp(-2πi k/D) w`;
(3) for each such `A` and `E` there is a `G`-invariant form `f` of degree `D` on `E` with 0 as its only critical point, and for EVERY such form `CPF^(m)(W)` is `G`-homotopy equivalent to `{f = 1}`. -/
def ODDEQFULL {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ), 3 ≤ m → Odd m →
  (∃ A : GD χ m →* Equiv.Perm (Vx cs χ m), IsFull A ∧ GInv (GD χ m) (KA A)) ∧
  (∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : FiniteDimensional ℂ E) (_ : DistribMulAction (GD χ m) E) (_ : UA (GD χ m) E) (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L) ∧
  ∀ (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (_ : IsFull A) [GInv (GD χ m) (KA A)] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
    (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L →
      (∃ f : E → ℂ, ∃ _ : Iv (GD χ m) f, PolF (m * χ.order + 2) f ∧ ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) ∧
      ∀ (f : E → ℂ) [Iv (GD χ m) f], PolF (m * χ.order + 2) f → (∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) → GEquiv (GD χ m) (HXP3T95HT.R (KA A)) (Lv f)

/-- **The joining step**, one argument for every irreducible `M`: ODDEQ gives the full row; the action, the space and the good form are theorems. -/
theorem full_of {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} (hI : IsIrreducible M) (h : ODDEQ M) : ODDEQFULL M := by
  intro W _ _ cs χ m hm ho
  have hm1 : 1 ≤ m := by omega
  refine ⟨?_, model_ex hI χ m, fun A hA _ E _ _ _ _ _ L hL => ⟨good_form hI hm1 hL, fun f _ hf nd => h W cs χ m hm ho A hA E L hL f hf nd⟩⟩
  obtain ⟨A, hA⟩ := exists_act cs χ m hI hm1
  exact ⟨A, hA, ginv A hA hI hm1⟩

/-- **ODDEQ for `E₈`**, one cited theorem: Jacobinski -/
theorem odde8 (hJac : JacobinskiSFC.{0}) : ODDEQ CoxeterMatrix.E₈ := E8SphFree.unitProof_E8CSPHFREE.2.2.2.2.2.2.2.2 hJac Fr1Pr.oddplanes Fr1Norm.normtwo

/-- **The full row for `E₆`**, one cited theorem: Jacobinski -/
theorem full_e6 (hJac : JacobinskiSFC.{0}) : ODDEQFULL CoxeterMatrix.E₆ := full_of L85Row.TE6.irr (Fr1Pr.odde6 hJac)

/-- **The full row for `E₇`**, one cited theorem: Jacobinski -/
theorem full_e7 (hJac : JacobinskiSFC.{0}) : ODDEQFULL CoxeterMatrix.E₇ := full_of L85Row.TE7.irr (Fr1Pr.odde7 hJac)

/-- **The full row for `E₈`**, one cited theorem: Jacobinski -/
theorem full_e8 (hJac : JacobinskiSFC.{0}) : ODDEQFULL CoxeterMatrix.E₈ := full_of L85Row.TE8.irr (odde8 hJac)

/-- five sentences that were hypotheses of other forms of the theorem for `E₈` are theorems -/
theorem inputs : Fr1G3.ODDPLANES ∧ Fr1Eich.NORMTWO ∧ Fr1G3.SpringerEigen ∧ E8Sph.SpringerMax ∧ Fr1G3.E8COMPLEX :=
  ⟨Fr1Pr.oddplanes, Fr1Norm.normtwo, E8SphFree.unitProof_E8CSPHFREE.2.1, E8SphFree.unitProof_E8CSPHFREE.1, E8SphFree.unitProof_E8CSPHFREE.2.2.2.1⟩

end rows

end Fr1Oj

end
