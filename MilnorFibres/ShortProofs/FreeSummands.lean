/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 11, item 5: the character bounds the number of free summands

PRINTED TEXT (Section 11, item (5)): "What is the largest `r` such that `ℤ[Γ]^r` is a direct summand of the homology of `{Q = 1}` in degree `n - 1`? … The character of the homology gives an upper bound, the largest `r` such that `ℚ[Γ]^r` is a direct summand of the homology over `ℚ`."

HAND PROOF. Let `A` be `ℤ` or `ℚ`. A free module `A[Γ]^r` is a direct summand of an `A[Γ]`-module `H` if and only if there are elements `v_1, …, v_r` of `H` and `A`-linear forms `φ_1, …, φ_r` on `H` with `φ_j(g v_l) = 1` for `j = l`, `g = 1`, and `0` otherwise: the elements are the images of the basis, and `φ_j` is the coefficient at `1` in the component `j` of the projection. For elements and forms over `ℤ` the elements `1 ⊗ v_j` and the forms `1 ⊗ φ_j` have the same property over `ℚ`. So a summand `ℤ[Γ]^r` of `H` gives a summand `ℚ[Γ]^r` of `ℚ ⊗ H`. The dimension gives `r |Γ| ≤ dim`, so there is a largest `r` over `ℚ`. It depends only on the character: the group ring `ℚ[Γ]` is semisimple (Maschke), and the dimension of `Hom(S, M)` is `|Γ|^{-1} Σ_g χ_M(g) χ_S(g^{-1})` for all `S`. If `M` and `N` have the same character, a simple submodule `S` of `M` has a nonzero map to `N`, so `S` is a summand of both; the complements have again equal numbers `dim Hom(T, ·)` for all `T`, and by induction on the dimension `M ≅ N`.

FIDELITY. `H` is a finitely generated abelian group with an action `ρ` of the finite group `Γ` (in the paper the homology of `{Q = 1}` in degree `n - 1`); its homology over `ℚ` is `ℚ ⊗ H` with the representation `overQ ρ`, since `ℚ` is flat over `ℤ`. The module `A[Γ]^r` is written as the functions on `Fin r × Γ` with `(g f)(j, x) = f(j, g⁻¹x)`. `FreeSummand A ρ r`: there are equivariant `A`-linear maps `i : A[Γ]^r → H` and `p : H → A[Γ]^r` with `p i = 1`. `character_bound`: the numbers `r` over `ℚ` are bounded and there is a largest one `r_0`; each `r` over `ℤ` is at most `r_0`; and `r_0` is the same for each representation over `ℚ` with the same character. No cited theorem.

Reader verdicts:
- `character_bound`: STRONGER, Section 11, item (5): The rational number exists, bounds the integral one and depends only on the character, for each finite group and each finitely generated module.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.FreeSummands
open Module TensorProduct

section Def
variable {G : Type} [Group G] {A : Type} [CommRing A] {H : Type} [AddCommGroup H] [Module A H]

/-- `A[G]^r` is a direct summand of the `A[G]`-module `H` -/
def FreeSummand (A : Type) [CommRing A] {H : Type} [AddCommGroup H] [Module A H] (ρ : Representation A G H) (r : ℕ) : Prop :=
  ∃ (i : (Fin r × G → A) →ₗ[A] H) (p : H →ₗ[A] (Fin r × G → A)),
    (∀ g f, i (fun x => f (x.1, g⁻¹ * x.2)) = ρ g (i f)) ∧ (∀ g h, p (ρ g h) = fun x => p h (x.1, g⁻¹ * x.2)) ∧ ∀ f, p (i f) = f

/-- the test with elements and linear forms -/
theorem free_iff [Finite G] (ρ : Representation A G H) (r : ℕ) :
    FreeSummand A ρ r ↔ ∃ (v : Fin r → H) (φ : Fin r → H →ₗ[A] A), ∀ j l g, φ j (ρ g (v l)) = (by classical exact if j = l ∧ g = 1 then 1 else 0) := by
  classical
  haveI := Fintype.ofFinite G
  constructor
  · rintro ⟨i, p, hi, hp, hpi⟩
    refine ⟨fun l => i (Pi.single (l, 1) 1), fun j => (LinearMap.proj (j, 1)).comp p, fun j l g => ?_⟩
    rw [LinearMap.comp_apply, hp, LinearMap.proj_apply, hpi]
    show (Pi.single (l, 1) 1 : Fin r × G → A) (j, g⁻¹ * 1) = _
    rw [Pi.single_apply]
    refine (if_congr ?_ rfl rfl)
    rw [mul_one, Prod.mk.injEq, inv_eq_one]
  · rintro ⟨v, φ, h⟩
    refine ⟨∑ x : Fin r × G, (LinearMap.toSpanSingleton A H (ρ x.2 (v x.1))).comp (LinearMap.proj x), LinearMap.pi fun x => (φ x.1).comp (ρ x.2⁻¹), fun g f => ?_, fun g k => ?_, fun f => ?_⟩
    · simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.toSpanSingleton_apply, map_sum, map_smul]
      refine Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.mulLeft g⁻¹)) _ _ fun x => ?_
      show f (x.1, g⁻¹ * x.2) • ρ x.2 (v x.1) = f (x.1, g⁻¹ * x.2) • ρ g (ρ (g⁻¹ * x.2) (v x.1))
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    · funext x
      show φ x.1 (ρ x.2⁻¹ (ρ g k)) = φ x.1 (ρ (g⁻¹ * x.2)⁻¹ k)
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv]
    · funext x
      show φ x.1 (ρ x.2⁻¹ ((∑ y : Fin r × G, (LinearMap.toSpanSingleton A H (ρ y.2 (v y.1))).comp (LinearMap.proj y)) f)) = f x
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.toSpanSingleton_apply, map_sum, map_smul]
      rw [Finset.sum_eq_single x]
      · rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, h, if_pos ⟨rfl, rfl⟩, smul_eq_mul, mul_one]
      · intro y _ hy
        rw [← Module.End.mul_apply, ← map_mul, h, if_neg, smul_zero]
        rintro ⟨h1, h2⟩
        exact hy (Prod.ext h1.symm (inv_mul_eq_one.1 h2).symm)
      · intro h; exact absurd (Finset.mem_univ _) h
end Def

section Iso
variable {k G : Type} [Field k] [Group G]
open MonoidAlgebra

/-- two modules of finite dimension over a semisimple algebra are isomorphic if the numbers `dim Hom(S, ·)` agree -/
theorem iso_of_hom {R : Type} [Ring R] [Algebra k R] [IsSemisimpleRing R] : ∀ (n : ℕ) (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N] [Module R M] [Module R N]
    [IsScalarTower k R M] [IsScalarTower k R N] [FiniteDimensional k M] [FiniteDimensional k N], finrank k M = n →
    (∀ (S : Type) [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S] [FiniteDimensional k S], finrank k (S →ₗ[R] M) = finrank k (S →ₗ[R] N)) → Nonempty (M ≃ₗ[R] N) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M N _ _ _ _ _ _ _ _ _ _ hn hS
  have fin : ∀ (S T : Type) [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S] [FiniteDimensional k S] [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T] [FiniteDimensional k T],
      FiniteDimensional k (S →ₗ[R] T) := fun S T _ _ _ _ _ _ _ _ _ _ =>
    FiniteDimensional.of_injective (LinearMap.restrictScalarsₗ k R S T k) (LinearMap.restrictScalars_injective k)
  rcases subsingleton_or_nontrivial M with hM | hM
  · have h1 : finrank k (N →ₗ[R] N) = 0 := by rw [← hS N]; exact finrank_zero_of_subsingleton
    haveI := fin N N
    haveI := finrank_zero_iff.1 h1
    haveI : Subsingleton N := ⟨fun x y => by
      have : (LinearMap.id : N →ₗ[R] N) = 0 := Subsingleton.elim _ _
      rw [← LinearMap.id_apply (R := R) x, ← LinearMap.id_apply (R := R) y, this]; rfl⟩
    exact ⟨0⟩
  · haveI : FiniteDimensional k (⊤ : Submodule R M) := Module.Finite.equiv ((Submodule.topEquiv (R := R) (M := M)).restrictScalars k).symm
    obtain ⟨S, hS1⟩ : ∃ S : Submodule R M, IsSimpleModule R S := by
      obtain ⟨S, hS1⟩ := IsAtomic.exists_atom (Submodule R M)
      exact ⟨S, isSimpleModule_iff_isAtom.2 hS1⟩
    haveI : FiniteDimensional k S := FiniteDimensional.of_injective (S.subtype.restrictScalars k) S.subtype_injective
    haveI := fin S M
    haveI := fin S N
    haveI : Nontrivial S := IsSimpleModule.nontrivial R S
    have h1 : 0 < finrank k (S →ₗ[R] N) := by
      rw [← hS S]
      refine finrank_pos_iff_exists_ne_zero.2 ⟨S.subtype, fun h => ?_⟩
      obtain ⟨x, hx⟩ := exists_ne (0 : S)
      exact hx (Subtype.ext (LinearMap.congr_fun h x))
    obtain ⟨f, hf⟩ := finrank_pos_iff_exists_ne_zero.1 h1
    have hfi : Function.Injective f := (LinearMap.injective_or_eq_zero f).resolve_right hf
    obtain ⟨M', hM'⟩ := exists_isCompl S
    obtain ⟨N', hN'⟩ := exists_isCompl (LinearMap.range f)
    haveI : FiniteDimensional k M' := FiniteDimensional.of_injective (M'.subtype.restrictScalars k) M'.subtype_injective
    haveI : FiniteDimensional k N' := FiniteDimensional.of_injective (N'.subtype.restrictScalars k) N'.subtype_injective
    let eM : (S × M') ≃ₗ[R] M := Submodule.prodEquivOfIsCompl S M' hM'
    let eN : (S × N') ≃ₗ[R] N := ((LinearEquiv.ofInjective f hfi).prodCongr (LinearEquiv.refl R N')).trans (Submodule.prodEquivOfIsCompl _ N' hN')
    have hd : ∀ (T P Q : Type) [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T] [FiniteDimensional k T] [AddCommGroup P] [Module k P] [Module R P] [IsScalarTower k R P] [FiniteDimensional k P]
        [AddCommGroup Q] [Module k Q] [Module R Q] [IsScalarTower k R Q] [FiniteDimensional k Q] (e : (S × P) ≃ₗ[R] Q), finrank k (T →ₗ[R] Q) = finrank k (T →ₗ[R] S) + finrank k (T →ₗ[R] P) := by
      intro T P Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e
      haveI := fin T S
      haveI := fin T P
      rw [← finrank_prod]
      refine LinearEquiv.finrank_eq
        { toFun := fun u => ((LinearMap.fst R S P).comp (e.symm.toLinearMap.comp u), (LinearMap.snd R S P).comp (e.symm.toLinearMap.comp u))
          invFun := fun u => e.toLinearMap.comp (u.1.prod u.2)
          map_add' := fun u v => by ext <;> simp
          map_smul' := fun c u => ?_
          left_inv := fun u => by ext x; simp
          right_inv := fun u => by ext x <;> simp }
      refine Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
      · show (e.symm (c • u x)).1 = c • (e.symm (u x)).1
        rw [← algebraMap_smul R c (u x), map_smul, algebraMap_smul]; rfl
      · show (e.symm (c • u x)).2 = c • (e.symm (u x)).2
        rw [← algebraMap_smul R c (u x), map_smul, algebraMap_smul]; rfl
    have hlt : finrank k M' < n := by
      rw [← hn, ← (eM.restrictScalars k).finrank_eq, finrank_prod]
      exact Nat.lt_add_of_pos_left finrank_pos
    obtain ⟨e⟩ := ih _ hlt M' N' rfl fun T _ _ _ _ _ => by
      have := hS T
      rw [hd T M' M eM, hd T N' N eN] at this
      exact Nat.add_left_cancel this
    exact ⟨eM.symm.trans (((LinearEquiv.refl R S).prodCongr e).trans eN)⟩

/-- two representations over a field of characteristic `0` with the same character are isomorphic -/
theorem iso_of_character [Finite G] [CharZero k] {V U : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (ρ : Representation k G V) (σ : Representation k G U) (h : ρ.character = σ.character) : ∃ e : V ≃ₗ[k] U, ∀ g x, e (ρ g x) = σ g (e x) := by
  classical
  haveI := Fintype.ofFinite G
  haveI : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  letI : Invertible (Nat.card G : k) := invertibleOfNonzero (NeZero.ne _)
  letI mV : Module (MonoidAlgebra k G) V := Module.compHom V ρ.asAlgebraHom.toRingHom
  letI mU : Module (MonoidAlgebra k G) U := Module.compHom U σ.asAlgebraHom.toRingHom
  have sV : ∀ (a : MonoidAlgebra k G) (x : V), a • x = ρ.asAlgebraHom a x := fun _ _ => rfl
  have sU : ∀ (a : MonoidAlgebra k G) (x : U), a • x = σ.asAlgebraHom a x := fun _ _ => rfl
  haveI : IsScalarTower k (MonoidAlgebra k G) V := ⟨fun c a x => by rw [sV, sV, map_smul]; rfl⟩
  haveI : IsScalarTower k (MonoidAlgebra k G) U := ⟨fun c a x => by rw [sU, sU, map_smul]; rfl⟩
  have gen : ∀ (S T : Type) [AddCommGroup S] [Module k S] [Module (MonoidAlgebra k G) S] [IsScalarTower k (MonoidAlgebra k G) S] [FiniteDimensional k S]
      [AddCommGroup T] [Module k T] [Module (MonoidAlgebra k G) T] [IsScalarTower k (MonoidAlgebra k G) T] [FiniteDimensional k T] (τ : Representation k G T), (∀ g x, τ g x = MonoidAlgebra.of k G g • x) →
      ((finrank k (S →ₗ[MonoidAlgebra k G] T) : ℕ) : k) = (Nat.card G : k)⁻¹ * ∑ g : G, τ.character g * (Representation.ofModule' (k := k) (G := G) S).character g⁻¹ := by
    intro S T _ _ _ _ _ _ _ _ _ _ τ hτ
    rw [Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
    have hS : ∀ g (x : S), Representation.ofModule' (k := k) (G := G) S g x = MonoidAlgebra.of k G g • x := fun g x => rfl
    refine congrArg _ (LinearEquiv.finrank_eq
      { toFun := fun f => ⟨f.restrictScalars k, fun g => LinearMap.ext fun x => ?_⟩
        invFun := fun f => { toFun := f, map_add' := map_add f, map_smul' := fun a x => ?_ }
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    · show f (Representation.ofModule' (k := k) (G := G) S g x) = τ g (f x)
      rw [hS, hτ, map_smul]
    · show f (a • x) = a • f x
      induction a using MonoidAlgebra.induction_on with
      | of g => rw [← hS, ← hτ]; exact LinearMap.congr_fun (f.isIntertwining' g) x
      | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
      | smul c a ha => rw [smul_assoc, map_smul, ha, smul_assoc]
  have hV : ∀ g (x : V), ρ g x = MonoidAlgebra.of k G g • x := fun g x => by
    rw [sV, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
  have hU : ∀ g (x : U), σ g x = MonoidAlgebra.of k G g • x := fun g x => by
    rw [sU, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
  obtain ⟨e⟩ := iso_of_hom (k := k) (R := MonoidAlgebra k G) _ V U rfl fun S _ _ _ _ _ => by
    have h1 := gen S V ρ hV
    have h2 := gen S U σ hU
    rw [h, ← h2] at h1
    exact Nat.cast_injective h1
  exact ⟨e.restrictScalars k, fun g x => by
    show e (ρ g x) = σ g (e x)
    rw [hV, hU, map_smul]⟩
end Iso

/-- the property depends only on the isomorphism class -/
theorem free_of_iso {G : Type} [Group G] {A V U : Type} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup U] [Module A U] (ρ : Representation A G V) (σ : Representation A G U)
    (e : V ≃ₗ[A] U) (he : ∀ g x, e (ρ g x) = σ g (e x)) {r : ℕ} (h : FreeSummand A ρ r) : FreeSummand A σ r := by
  obtain ⟨i, p, h1, h2, h3⟩ := h
  have he' : ∀ g y, e.symm (σ g y) = ρ g (e.symm y) := fun g y => e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  exact ⟨e.toLinearMap.comp i, p.comp e.symm.toLinearMap, fun g f => by
    show e (i _) = σ g (e (i f)); rw [h1, he], fun g y => by
    show p (e.symm (σ g y)) = _; rw [he', h2]; rfl, fun f => by
    show p (e.symm (e (i f))) = f; rw [e.symm_apply_apply, h3]⟩

/-- the representation on `ℚ ⊗ H` -/
def overQ {Γ H : Type} [Group Γ] [AddCommGroup H] (ρ : Representation ℤ Γ H) : Representation ℚ Γ (ℚ ⊗[ℤ] H) where
  toFun g := (ρ g).baseChange ℚ
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

/-- **Section 11, item 5.** Let the finite group `Γ` act on the finitely generated abelian group `H`. There is a largest `r₀` such that `ℚ[Γ]^{r₀}` is a direct summand of `ℚ ⊗ H`; if `ℤ[Γ]^r` is a direct summand of `H`, then `r ≤ r₀`; and `r₀` is determined by the character. -/
theorem character_bound {Γ H : Type} [Group Γ] [Finite Γ] [AddCommGroup H] [Module.Finite ℤ H] (ρ : Representation ℤ Γ H) :
    ∃ r₀ : ℕ, FreeSummand ℚ (overQ ρ) r₀ ∧ (∀ r, FreeSummand ℚ (overQ ρ) r → r ≤ r₀) ∧ (∀ r, FreeSummand ℤ ρ r → r ≤ r₀) ∧
      ∀ (U : Type) [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] (σ : Representation ℚ Γ U), σ.character = (overQ ρ).character →
        FreeSummand ℚ σ r₀ ∧ ∀ r, FreeSummand ℚ σ r → r ≤ r₀ := by
  classical
  haveI := Fintype.ofFinite Γ
  have hbd : ∀ r, FreeSummand ℚ (overQ ρ) r → r ≤ finrank ℚ (ℚ ⊗[ℤ] H) := by
    rintro r ⟨i, p, -, -, h3⟩
    have h4 := LinearMap.finrank_le_finrank_of_injective (f := i) fun x y h => by rw [← h3 x, h, h3]
    rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h4
    exact (Nat.le_mul_of_pos_right r Fintype.card_pos).trans h4
  have h0 : FreeSummand ℚ (overQ ρ) 0 := (free_iff _ _).2 ⟨Fin.elim0, Fin.elim0, fun j => j.elim0⟩
  have hs := Nat.findGreatest_spec (P := fun r => FreeSummand ℚ (overQ ρ) r) (Nat.zero_le (finrank ℚ (ℚ ⊗[ℤ] H))) h0
  have hm : ∀ r, FreeSummand ℚ (overQ ρ) r → r ≤ Nat.findGreatest (fun r => FreeSummand ℚ (overQ ρ) r) (finrank ℚ (ℚ ⊗[ℤ] H)) := fun r hr => Nat.le_findGreatest (hbd r hr) hr
  refine ⟨_, hs, hm, fun r hr => hm r ?_, fun U _ _ _ σ hσ => ?_⟩
  · obtain ⟨v, φ, h⟩ := (free_iff ρ r).1 hr
    refine (free_iff _ _).2 ⟨fun l => 1 ⊗ₜ v l, fun j => (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap.comp ((φ j).baseChange ℚ), fun j l g => ?_⟩
    have : (overQ ρ) g (1 ⊗ₜ v l) = (1 : ℚ) ⊗ₜ[ℤ] ρ g (v l) := rfl
    rw [this]
    show TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ ((φ j).baseChange ℚ (1 ⊗ₜ ρ g (v l))) = _
    rw [LinearMap.baseChange_tmul, h, TensorProduct.AlgebraTensorModule.rid_tmul]
    split_ifs <;> simp
  · obtain ⟨e, he⟩ := iso_of_character (overQ ρ) σ hσ.symm
    refine ⟨free_of_iso _ _ e he hs, fun r hr => hm r (free_of_iso _ _ e.symm (fun g y => e.injective ?_) hr)⟩
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
end MilnorFibres.FreeSummands
end
#print axioms MilnorFibres.FreeSummands.character_bound
