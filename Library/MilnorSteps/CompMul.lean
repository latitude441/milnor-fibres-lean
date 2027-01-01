/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.SclCoeff

@[expose] public section

/-!
# Forms with only the zero `0`: finiteness, spanning differentials, irreducibility

HAND PROOF. Let `p_i` be forms of positive degree with only the common zero `0`. (1) `pow_mem`: by the Nullstellensatz a power of each variable is in the ideal of the `p_i`. (2) `integ`: by induction on the degree each polynomial is a combination of finitely many monomials with coefficients in `ℂ[p]`, so `ℂ[X]` is
integral over `ℂ[p]`. (3) `der_zero`: a derivation that is `0` on the `p_i` is `0` on the ring `ℂ[p]`, and so on each integral element, by the derivative of its minimal equation. (4) `span_gen`: if the differentials of the `p_i` did not span over the field of fractions, a linear form that is `0` on them would give a derivation against (3). So
they span at each point where one non-zero polynomial `G` is not `0`. (5) `two_zero`: two forms in at least three variables have a common zero other than `0`, because two differentials cannot span. (6) `irr`: let `P` have degree at least `2` and the only critical point `0`, and let `P = AB`. The factors are forms. If both have a positive
degree, take a common zero `y ≠ 0`; then `grad P(y) = A grad B + B grad A = 0`, a contradiction.

FIDELITY. This is a support file; it states no printed result.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open MvPolynomial Matrix

variable {s : ℕ}

theorem comp_mul {p : PS s} {d : ℕ} (hp : p.IsHomogeneous d) (g : PS s) (n : ℕ) : ∃ g', homogeneousComponent n (g * p) = g' * p ∧ (g' = 0 ∨ ∃ e, e + d = n ∧ g'.IsHomogeneous e) := by
  classical
  have h : homogeneousComponent n (g * p) = ∑ i ∈ Finset.range (g.totalDegree + 1), if n = i + d then homogeneousComponent i g * p else 0 := by
    conv_lhs => rw [← sum_homogeneousComponent g, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i g).mul hp)]
  by_cases hd : d ≤ n
  · refine ⟨if n - d ∈ Finset.range (g.totalDegree + 1) then homogeneousComponent (n - d) g else 0, ?_, ?_⟩
    · rw [h]
      have : ∀ i ∈ Finset.range (g.totalDegree + 1), (if n = i + d then homogeneousComponent i g * p else 0) = if n - d = i then homogeneousComponent i g * p else 0 := by
        intro i _
        congr 1
        exact propext ⟨fun h => by omega, fun h => by omega⟩
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
      split_ifs <;> simp
    · split_ifs
      · exact Or.inr ⟨n - d, by omega, homogeneousComponent_isHomogeneous _ _⟩
      · exact Or.inl rfl
  · refine ⟨0, ?_, Or.inl rfl⟩
    rw [h, zero_mul]
    exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

section fam

variable {ι : Type} [Fintype ι] {p : ι → PS s} {d : ι → ℕ} (hd : ∀ i, 0 < d i) (hp : ∀ i, (p i).IsHomogeneous (d i)) (hz : ∀ y : Fin s → ℂ, (∀ i, eval y (p i) = 0) → y = 0)

include hz in
theorem pow_mem : ∃ N : ℕ, ∀ l, (X l : PS s) ^ N ∈ Ideal.span (Set.range p) := by
  have h1 : ∀ l, (X l : PS s) ∈ (Ideal.span (Set.range p)).radical := by
    intro l
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    have : y = 0 := hz y fun i => by simpa using hy (p i) (Ideal.subset_span ⟨i, rfl⟩)
    simp [this]
  choose N hN using h1
  refine ⟨∑ l, N l, fun l => ?_⟩
  exact Ideal.mem_of_dvd _ (pow_dvd_pow _ (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))) (hN l)

include hd hp hz in
/-- if the forms `p i` have only the common zero 0, then `ℂ[X]` is integral over `ℂ[p]` -/
theorem integ (P : PS s) : IsIntegral (Algebra.adjoin ℂ (Set.range p)) P := by
  classical
  obtain ⟨N, hN⟩ := pow_mem hz
  let A := Algebra.adjoin ℂ (Set.range p)
  let T : Submodule A (PS s) := Submodule.span A (Set.range fun μ : Fin s → Fin N => (monomial (Finsupp.equivFunOnFinite.symm fun l => (μ l : ℕ)) 1 : PS s))
  have key : ∀ n, ∀ f : PS s, f.IsHomogeneous n → f ∈ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro f hf
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    have hn : μ.degree = n := by
      by_contra h
      exact (mem_support_iff.1 hμ) (hf.coeff_eq_zero h)
    have e1 : (monomial μ (f.coeff μ) : PS s) = (algebraMap ℂ A (f.coeff μ)) • (monomial μ 1 : PS s) := by
      rw [Algebra.smul_def]
      change _ = C (f.coeff μ) * _
      rw [C_mul_monomial, mul_one]
    rw [e1]
    refine Submodule.smul_mem _ _ ?_
    by_cases hb : ∀ l, μ l < N
    · refine Submodule.subset_span ⟨fun l => ⟨μ l, hb l⟩, ?_⟩
      change (monomial (Finsupp.equivFunOnFinite.symm fun l => μ l) 1 : PS s) = _
      exact congrArg (fun ν => (monomial ν 1 : PS s)) (Finsupp.ext fun l => rfl)
    · push Not at hb
      obtain ⟨l, hl⟩ := hb
      have h1 : (monomial μ 1 : PS s) ∈ Ideal.span (Set.range p) := by
        have h2 : (monomial μ 1 : PS s) = monomial (μ - Finsupp.single l N) 1 * X l ^ N := by
          rw [X_pow_eq_monomial, monomial_mul, mul_one, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hl)]
        rw [h2]; exact Ideal.mul_mem_left _ _ (hN l)
      obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
      have h3 : (monomial μ 1 : PS s) = ∑ i, homogeneousComponent n (g i * p i) := by
        rw [← map_sum, hg]
        exact (homogeneousComponent_eq_self (isHomogeneous_monomial 1 hn)).symm
      rw [h3]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨g', h4, h5⟩ := comp_mul (hp i) (g i) n
      rw [h4]
      rcases h5 with h5 | ⟨e, he, h5⟩
      · rw [h5, zero_mul]; exact Submodule.zero_mem _
      · have h6 := ih e (by have := hd i; omega) g' h5
        have h7 : g' * p i = (⟨p i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : A) • g' := by rw [Algebra.smul_def, mul_comm]; rfl
        rw [h7]; exact Submodule.smul_mem _ _ h6
  have hT : T = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [← sum_homogeneousComponent f]
    exact Submodule.sum_mem _ fun i _ => key i _ (homogeneousComponent_isHomogeneous _ _)
  haveI : Module.Finite A (PS s) := ⟨⟨(Set.finite_range fun μ : Fin s → Fin N => (monomial (Finsupp.equivFunOnFinite.symm fun l => (μ l : ℕ)) 1 : PS s)).toFinset, by rw [Set.Finite.coe_toFinset]; exact hT⟩⟩
  exact Algebra.IsIntegral.isIntegral P

include hd hp hz in
/-- a derivation of `ℂ[X]` that is 0 on the `p i` is 0 -/
theorem der_zero (δ : Derivation ℂ (PS s) (PS s)) (h : ∀ i, δ (p i) = 0) : δ = 0 := by
  let A := Algebra.adjoin ℂ (Set.range p)
  have hA : ∀ a ∈ A, δ a = 0 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | algebraMap r => exact δ.map_algebraMap r
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  let δ' : Derivation A (PS s) (PS s) := Derivation.mk'
    { toFun := δ, map_add' := map_add δ, map_smul' := fun a P => by
        change δ ((a : PS s) * P) = (a : PS s) * δ P
        rw [Derivation.leibniz, hA a a.2, smul_zero, add_zero, smul_eq_mul] }
    (fun a b => δ.leibniz a b)
  refine Derivation.ext fun P => ?_
  have hi := integ hd hp hz P
  have hm := minpoly.monic hi
  have h1 := δ'.map_aeval (minpoly A P) P
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · exfalso
    have hn := minpoly.natDegree_pos hi
    set n := (minpoly A P).natDegree with hn'
    let c : A := algebraMap ℂ A ((n : ℂ)⁻¹)
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hcn : c * (n : A) = 1 := by
      have : (n : A) = algebraMap ℂ A (n : ℂ) := by simp
      rw [this, ← map_mul, inv_mul_cancel₀ hnC, map_one]
    have hlc : (Polynomial.C c * Polynomial.derivative (minpoly A P)).coeff (n - 1) = 1 := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
      have e : n - 1 + 1 = n := by omega
      rw [e, show (minpoly A P).coeff n = 1 from hm, one_mul]
      have : ((n - 1 : ℕ) : A) + 1 = (n : A) := by exact_mod_cast e
      rw [this, hcn]
    have hdeg : (Polynomial.C c * Polynomial.derivative (minpoly A P)).natDegree ≤ n - 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_derivative_le _)
    have hmon : (Polynomial.C c * Polynomial.derivative (minpoly A P)).Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hdeg hlc
    have h3 := minpoly.min A P hmon (by rw [map_mul, h2, mul_zero])
    have h4 := Polynomial.natDegree_le_natDegree h3
    omega
  · exact h2

include hd hp hz in
/-- if the forms `p i` have only the common zero 0, then their differentials span at each point where a certain polynomial, not 0, is not 0 -/
theorem span_gen : ∃ G : PS s, G ≠ 0 ∧ ∀ x, eval x G ≠ 0 → Submodule.span ℂ (Set.range fun i => gr (p i) x) = ⊤ := by
  classical
  let K := FractionRing (PS s)
  let M : ι → Fin s → K := fun i l => algebraMap (PS s) K (pderiv l (p i))
  have hs : Submodule.span K (Set.range M) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let v : Fin s → K := fun l => f (Pi.single l 1)
    have hfv : ∀ w : Fin s → K, f w = ∑ l, w l * v l := by
      intro w
      conv_lhs => rw [← Finset.univ_sum_single w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have : (Pi.single l (w l) : Fin s → K) = w l • Pi.single l 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul]
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (PS s)) Finset.univ v
    choose u hu using fun l => hb l (Finset.mem_univ l)
    have hb0 : algebraMap (PS s) K (b : PS s) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have hu' : ∀ l, algebraMap (PS s) K (u l) = algebraMap (PS s) K b * v l := fun l => by rw [hu l, Algebra.smul_def]
    let δ : Derivation ℂ (PS s) (PS s) := mkDerivation ℂ u
    have hδ : ∀ P, δ P = ∑ l, pderiv l P * u l := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => rw [show δ (C a) = 0 from δ.map_algebraMap a]; simp
      | add p q hp hq => rw [map_add, hp, hq, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by rw [map_add]; ring
      | mul_X p j hp =>
        rw [Derivation.leibniz, hp, mkDerivation_X, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
        have : ∀ l, pderiv l (p * X j) * u l = p * (if l = j then u l else 0) + X j * (pderiv l p * u l) := by
          intro l
          rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
          by_cases h : l = j
          · subst h; simp; ring
          · simp [h, Pi.single_apply, Ne.symm h]; ring
        rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq']
        simp
    have h0 : δ = 0 := der_zero hd hp hz δ fun i => by
      apply IsFractionRing.injective (PS s) K
      rw [hδ, map_sum, map_zero]
      have h1 : f (M i) = 0 := hf (Submodule.subset_span ⟨i, rfl⟩)
      rw [hfv] at h1
      have h2 : ∑ l, algebraMap (PS s) K (pderiv l (p i) * u l) = algebraMap (PS s) K b * ∑ l, M i l * v l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_mul, hu']; ring
      rw [h2, h1, mul_zero]
    apply hf0
    refine LinearMap.ext fun w => ?_
    rw [hfv]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h3 : u l = 0 := by
      have := DFunLike.congr_fun h0 (X l)
      rwa [mkDerivation_X] at this
    have h4 := hu' l
    rw [h3, map_zero] at h4
    rw [(mul_eq_zero.1 h4.symm).resolve_left hb0, mul_zero]
  obtain ⟨f, hf1, hf2, hf3⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M)
  have hr : Module.finrank K (Submodule.span K (Set.range M)) = s := by rw [hs, finrank_top, Module.finrank_fin_fun]
  choose σ hσ using hf1
  let σ' : Fin s → ι := fun a => σ (Fin.cast hr.symm a)
  let N : Matrix (Fin s) (Fin s) (PS s) := Matrix.of fun a l => pderiv l (p (σ' a))
  refine ⟨N.det, ?_, ?_⟩
  · intro h0
    have h1 : LinearIndependent K (N.map (algebraMap (PS s) K)).row := by
      have : (N.map (algebraMap (PS s) K)).row = f ∘ Fin.cast hr.symm := by funext a; exact hσ _
      rw [this]; exact hf3.comp _ (Fin.cast_injective _)
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at h1
    apply h1.ne_zero
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  · intro x hx
    have h1 : (N.map (eval x)).det ≠ 0 := by rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have h2 : LinearIndependent ℂ (N.map (eval x)).row := by
      rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det]; exact h1.isUnit
    have h3 : Submodule.span ℂ (Set.range (N.map (eval x)).row) = ⊤ := h2.span_eq_top_of_card_eq_finrank' (by simp)
    rw [eq_top_iff, ← h3]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨σ' a, rfl⟩

end fam

/-- two forms of positive degree in at least 3 variables have a common zero other than 0 -/
theorem two_zero (hs : 3 ≤ s) {A B : PS s} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hA : A.IsHomogeneous a) (hB : B.IsHomogeneous b) : ∃ y : Fin s → ℂ, y ≠ 0 ∧ eval y A = 0 ∧ eval y B = 0 := by
  by_contra h
  push Not at h
  obtain ⟨G, hG, h1⟩ := span_gen (ι := Fin 2) (p := ![A, B]) (d := ![a, b]) (by simp [Fin.forall_fin_two, ha, hb]) (by simp [Fin.forall_fin_two, hA, hB]) (fun y hy => by
    by_contra hy0
    exact h y hy0 (by simpa using hy 0) (by simpa using hy 1))
  obtain ⟨x, hx⟩ := gen {G}
  have h2 := h1 x (hx G (by simp) hG)
  have h3 := finrank_range_le_card (R := ℂ) fun i : Fin 2 => gr ((![A, B] : Fin 2 → PS s) i) x
  rw [Set.finrank, h2, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h3
  omega

/-- the only critical point is 0 -/
def Crit0 (P : PS s) : Prop := ∀ y : Fin s → ℂ, gr P y = 0 → y = 0

/-- **Lemma 0.** a form of degree at least 2 with the only critical point 0, in at least 3 variables, is irreducible -/
theorem irr (hs : 3 ≤ s) {P : PS s} {n : ℕ} (hn : 2 ≤ n) (hP : P.IsHomogeneous n) (hc : Crit0 P) : Irreducible P := by
  have h0 : P ≠ 0 := by
    rintro rfl
    have := hc (fun _ => 1) (by funext l; simp [gr])
    have := congrFun this ⟨0, by omega⟩
    simp at this
  refine ⟨fun hu => ?_, fun A B h => ?_⟩
  · have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.1 hu).2
    rw [hP.totalDegree h0] at this
    omega
  · obtain ⟨a, b, hab, hA, hB⟩ := fac_hom hP h0 h
    have hA0 : A ≠ 0 := fun e => h0 (by rw [h, e, zero_mul])
    have hB0 : B ≠ 0 := fun e => h0 (by rw [h, e, mul_zero])
    have hun : ∀ Q : PS s, Q ≠ 0 → Q.IsHomogeneous 0 → IsUnit Q := by
      intro Q hQ hQ0
      obtain ⟨c, rfl⟩ := hom_zero hQ0
      exact (Ne.isUnit fun e => hQ (by rw [e, map_zero])).map C
    rcases Nat.eq_zero_or_pos a with ha | ha
    · exact Or.inl (hun A hA0 (ha ▸ hA))
    rcases Nat.eq_zero_or_pos b with hb | hb
    · exact Or.inr (hun B hB0 (hb ▸ hB))
    exfalso
    obtain ⟨y, hy0, h1, h2⟩ := two_zero hs ha hb hA hB
    exact hy0 (hc y (by rw [h, gr_mul, h1, h2, zero_smul, zero_smul, add_zero]))

end PLUF

end
