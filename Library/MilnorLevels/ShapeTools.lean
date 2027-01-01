/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MirrorEverySpace.Definitions
public import Library.SymmetryNoMirror.Trivial

@[expose] public section

noncomputable section

open MvPolynomial (aeval)

open Module

namespace CONN

open PT4.Syd (Ed pE)

/-- the real and the imaginary part of F are polynomials over ℚ in the coordinates -/
def CP {ν : Type} (F : (ν → ℝ) → ℂ) : Prop := ∃ p q : MvPolynomial ν ℚ, ∀ x, F x = ((aeval x p : ℝ) : ℂ) + ((aeval x q : ℝ) : ℂ) * Complex.I

variable {ν : Type}

theorem CP.add {F G : (ν → ℝ) → ℂ} (hF : CP F) (hG : CP G) : CP fun x => F x + G x := by
  obtain ⟨p, q, h⟩ := hF
  obtain ⟨p', q', h'⟩ := hG
  refine ⟨p + p', q + q', fun x => ?_⟩
  show F x + G x = _
  rw [h, h', map_add, map_add]; push_cast; ring

theorem CP.mul {F G : (ν → ℝ) → ℂ} (hF : CP F) (hG : CP G) : CP fun x => F x * G x := by
  obtain ⟨p, q, h⟩ := hF
  obtain ⟨p', q', h'⟩ := hG
  refine ⟨p * p' - q * q', p * q' + q * p', fun x => ?_⟩
  show F x * G x = _
  rw [h, h']; simp only [map_add, map_sub, map_mul]; push_cast
  linear_combination ((aeval x q : ℝ) : ℂ) * ((aeval x q' : ℝ) : ℂ) * Complex.I_sq

theorem CP.rat (r : ℚ) : CP fun _ : ν → ℝ => (r : ℂ) := ⟨MvPolynomial.C r, 0, fun x => by simp⟩

theorem CP.re (n : ν) : CP fun x : ν → ℝ => ((x n : ℝ) : ℂ) := ⟨MvPolynomial.X n, 0, fun x => by simp⟩

theorem CP.im (n : ν) : CP fun x : ν → ℝ => ((x n : ℝ) : ℂ) * Complex.I := ⟨0, MvPolynomial.X n, fun x => by simp⟩

theorem CP.sum {κ : Type} (s : Finset κ) {F : κ → (ν → ℝ) → ℂ} (h : ∀ k, CP (F k)) : CP fun x => ∑ k ∈ s, F k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CP.rat (ν := ν) 0
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

theorem CP.pow {F : (ν → ℝ) → ℂ} (h : CP F) (n : ℕ) : CP fun x => F x ^ n := by
  induction n with
  | zero => simpa using CP.rat (ν := ν) 1
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem CP.prod {κ : Type} (s : Finset κ) {F : κ → (ν → ℝ) → ℂ} (h : ∀ k, CP (F k)) : CP fun x => ∏ k ∈ s, F k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CP.rat (ν := ν) 1
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (h a).mul ih

/-- the solutions of F = 1 are given by two equations over ℚ -/
theorem CP.basic {F : (ν → ℝ) → ℂ} (h : CP F) : PT4.G.Basic {x | F x = 1} := by
  classical
  obtain ⟨p, q, h⟩ := h
  refine ⟨{p - 1, q}, ∅, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, map_sub, map_one, sub_eq_zero, Finset.notMem_empty, false_imp_iff, implies_true, and_true, h]
  constructor
  · intro e
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]; simp

theorem alg_re {z : ℂ} (h : IsAlgebraic ℚ z) : IsAlgebraic ℚ z.re := by
  have h1 : IsAlgebraic ℚ ((starRingEnd ℂ) z) := h.algHom (Complex.conjAe.restrictScalars ℚ : ℂ ≃ₐ[ℚ] ℂ).toAlgHom
  have h2 : IsAlgebraic ℚ ((z + (starRingEnd ℂ) z) * ((1 / 2 : ℚ) : ℂ)) := (h.add h1).mul (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (1 / 2))
  have h3 : (z + (starRingEnd ℂ) z) * ((1 / 2 : ℚ) : ℂ) = (Complex.ofRealAm.restrictScalars ℚ) z.re := by
    rw [Complex.add_conj]; simp [mul_comm]
  rw [h3] at h2
  exact (isAlgebraic_algHom_iff _ Complex.ofReal_injective).1 h2

theorem alg_im {z : ℂ} (h : IsAlgebraic ℚ z) : IsAlgebraic ℚ z.im := by
  have h1 : IsAlgebraic ℚ (z * -Complex.I) := h.mul (IsAlgebraic.neg (IsAlgebraic.of_pow (n := 2) (by norm_num) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)))
  simpa using alg_re h1

theorem alg_cos (k : ℕ) : IsAlgebraic ℚ (Real.cos (Real.pi / k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using isAlgebraic_one (R := ℚ) (A := ℝ)
  have h1 : IsAlgebraic ℚ (Complex.exp ((Real.pi / k : ℝ) * Complex.I)) := by
    refine IsAlgebraic.of_pow (n := 2 * k) (by omega) ?_
    have : Complex.exp ((Real.pi / k : ℝ) * Complex.I) ^ (2 * k) = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨1, ?_⟩
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      push_cast; field_simp
    rw [this]; exact isAlgebraic_one
  have := alg_re h1
  rwa [Complex.exp_ofReal_mul_I_re] at this

/-- a finite group with a faithful real representation of dimension at most k is isomorphic to a finite group of isometries of ℝ^k.
HAND PROOF. Add a trivial representation, so that the dimension is k. The sum over the group of the translates of an inner product is an invariant inner product, and the coordinates in an orthonormal basis carry the group to isometries. -/
theorem iso_rep {G : Type} [Group G] [Finite G] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (ρ : G →* (E →ₗ[ℝ] E)) (hρ : Function.Injective ρ) {k : ℕ} (hk : finrank ℝ E ≤ k) :
    ∃ r : G →* (Ed k ≃ₗᵢ[ℝ] Ed k), Function.Injective r ∧ ∃ o : (E × (Fin (k - finrank ℝ E) → ℝ)) ≃ₗ[ℝ] Ed k, ∀ g x, r g (o x) = o (ρ g x.1, x.2) := by
  classical
  let _ := Fintype.ofFinite G
  let F := E × (Fin (k - finrank ℝ E) → ℝ)
  have hF : finrank ℝ F = k := by rw [Module.finrank_prod, Module.finrank_fin_fun]; omega
  let σ : G → F → F := fun g x => (ρ g x.1, x.2)
  let b := Module.finBasis ℝ F
  let ip : F → F → ℝ := fun x y => ∑ g : G, ∑ i, b.repr (σ g x) i * b.repr (σ g y) i
  have σa : ∀ g x y, σ g (x + y) = σ g x + σ g y := fun g x y => Prod.ext (map_add (ρ g) x.1 y.1) rfl
  have σm : ∀ g (c : ℝ) x, σ g (c • x) = c • σ g x := fun g c x => Prod.ext (map_smul (ρ g) c x.1) rfl
  have σ1 : ∀ x, σ 1 x = x := fun x => Prod.ext (by simp [σ]) rfl
  have σσ : ∀ g h x, σ (g * h) x = σ g (σ h x) := fun g h x => Prod.ext (by simp [σ]) rfl
  let core : InnerProductSpace.Core ℝ F :=
    { inner := ip
      conj_inner_symm := fun x y => by
        show ip y x = ip x y
        exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
      re_inner_nonneg := fun x => by
        show 0 ≤ ip x x
        exact Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _
      add_left := fun x y z => by
        show ip (x + y) z = ip x z + ip y z
        simp only [ip, σa, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
      smul_left := fun x y r => by
        show ip (r • x) y = r * ip x y
        simp only [ip, σm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
      definite := fun x h => by
        have h0 : ip x x = 0 := h
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _).1 h0 1 (Finset.mem_univ _)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h1
        apply b.repr.injective
        ext i
        have := mul_self_eq_zero.1 (h2 i (Finset.mem_univ i))
        rw [σ1] at this
        rw [this]; simp }
  let _ : NormedAddCommGroup F := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ F := InnerProductSpace.ofCore core.toCore
  have inv : ∀ g x y, ip (σ g x) (σ g y) = ip x y := fun g x y => by
    show ∑ h : G, _ = ∑ h : G, _
    simp only [← σσ]
    exact Equiv.sum_comp (Equiv.mulRight g) fun h => ∑ i, b.repr (σ h x) i * b.repr (σ h y) i
  let S : G → (F ≃ₗᵢ[ℝ] F) := fun g =>
    { toFun := σ g
      map_add' := σa g
      map_smul' := σm g
      invFun := σ g⁻¹
      left_inv := fun x => by rw [← σσ, inv_mul_cancel, σ1]
      right_inv := fun x => by rw [← σσ, mul_inv_cancel, σ1]
      norm_map' := fun x => by
        have h1 : ‖σ g x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; exact inv g x x
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1 }
  let o : F ≃ₗᵢ[ℝ] Ed k := ((stdOrthonormalBasis ℝ F).reindex (finCongr hF)).repr
  refine ⟨{ toFun := fun g => (o.symm.trans (S g)).trans o, map_one' := ?_, map_mul' := fun g h => ?_ }, fun g h e => hρ ?_, o.toLinearEquiv, fun g x => ?_⟩
  · ext1 x; show o (σ 1 (o.symm x)) = x; rw [σ1, o.apply_symm_apply]
  · ext1 x
    show o (σ (g * h) (o.symm x)) = o (σ g (o.symm (o (σ h (o.symm x)))))
    rw [o.symm_apply_apply, σσ]
  · refine LinearMap.ext fun x => ?_
    have h1 := DFunLike.congr_fun e (o (x, 0))
    have h2 : o (σ g (o.symm (o (x, 0)))) = o (σ h (o.symm (o (x, 0)))) := h1
    rw [o.symm_apply_apply] at h2
    exact congrArg Prod.fst (o.injective h2)
  · show o (σ g (o.symm (o x))) = o (σ g x)
    rw [o.symm_apply_apply]

/-- a map whose coordinates are polynomials over ℚ on a basic set is a basic map -/
theorem poly_basicMap {ν μ : Type} [Finite ν] [Finite μ] {S : Set (ν → ℝ)} (hS : PT4.G.Basic S) (P : μ → MvPolynomial ν ℚ) {f : S → μ → ℝ} (hf : ∀ y i, f y i = aeval y.1 (P i)) : PT4.Equi.BasicMap (S := S) f := by
  refine ⟨continuous_pi fun i => ?_, PEmpty, inferInstance, fun _ => PEmpty.elim, continuous_const, ?_⟩
  · simp only [hf]; exact ((MvPolynomial.continuous_eval ((P i).map (algebraMap ℚ ℝ))).comp continuous_subtype_val).congr fun y => by simp [MvPolynomial.aeval_def, MvPolynomial.eval_map]
  · have b1 : PT4.G.Basic {z : ν ⊕ (PEmpty ⊕ μ) → ℝ | (fun n => z (.inl n)) ∈ S} := PT4.Equi.Basic.pull hS _
    have b2 : PT4.G.Basic {z : ν ⊕ (PEmpty ⊕ μ) → ℝ | ∀ n : μ, z ∈ {z : ν ⊕ (PEmpty ⊕ μ) → ℝ | z (.inr (.inr n)) = aeval (fun m => z (.inl m)) (P n)}} := PT4.Equi.Basic.iInter fun n =>
      ⟨{MvPolynomial.X (.inr (.inr n)) - MvPolynomial.rename Sum.inl (P n)}, ∅, by ext z; simp [sub_eq_zero, MvPolynomial.aeval_rename, Function.comp_def]⟩
    have e : (Set.range fun y : S => (Sum.elim y.1 (Sum.elim (PEmpty.elim : PEmpty → ℝ) (f y)) : ν ⊕ (PEmpty ⊕ μ) → ℝ)) = {z | (fun n => z (.inl n)) ∈ S} ∩ {z | ∀ n : μ, z ∈ {z : ν ⊕ (PEmpty ⊕ μ) → ℝ | z (.inr (.inr n)) = aeval (fun m => z (.inl m)) (P n)}} := by
      ext z; constructor
      · rintro ⟨y, rfl⟩; exact ⟨y.2, fun n => hf y n⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨_, h1⟩, funext fun q => ?_⟩
        rcases q with q | q | q
        · rfl
        · exact q.elim
        · exact (hf _ q).trans (h2 q).symm
    rw [e]; exact PT4.Equi.Basic.inter b1 b2

end CONN

end
