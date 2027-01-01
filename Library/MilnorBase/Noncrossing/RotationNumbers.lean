/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength

@[expose] public section

/-!
# The Intermediate Conjecture for real reflection groups

HAND PROOF. (1) `exists_points` quotes the invariant theory of this library: there is a map `Θ`, equivariant, homogeneous
of degree `k h + 1`, with the only zero `0` and with `(k h + 1)^n` fixed points, all simple. They are in bijection with the
parking functions; the bijection commutes with `W` and carries the rotation to the multiplication by `ω⁻¹`.
(2) The coordinates of `Θ` generate an ideal of finite codimension: modulo this ideal each variable is nilpotent by the
Nullstellensatz (`finite_quot`).
(3) The inverse of a Coxeter element is a Coxeter element: reverse the order of the simple reflections.
(4) The map `(C; y) ↦ (C; x⁻¹, y_0⁻¹, …)` is a bijection from the parking functions of (1) for `c` onto those of Rhoades
for `c⁻¹`, because `g` and `g⁻¹` have the same fixed space and the same length. It carries the inverse of the rotation to
the generator of Rhoades (`dict_bij`, `dict_gen`).
(5) Apply (1) to `c⁻¹` and use the inverse of the bijection. If `x` is a fixed point, so is `ω x`, because
`ω^(k h + 1) = ω` (`intermediate`, `unit_RHOINT`).

FIDELITY. The file states the Intermediate Conjecture of B. Rhoades for each finite irreducible real reflection group, each
Coxeter element, each `k = m + 1 ≥ 1` and `ω = exp(2πi/(k h))`. For the paper it is a support file: it
states none of their numbered results. No theorem of the literature is a hypothesis.
-/

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix NCCount NCL

open scoped RealInnerProductSpace TensorProduct

namespace C86

variable {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))

/-- the matrix of `w` on `V = ℂ^n` in the standard coordinates -/
noncomputable def cM (w : W) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (((w.1 (EuclideanSpace.single j 1)) i : ℝ) : ℂ)

/-- Rhoades's noncrossing parking functions of Fuss parameter `k`: a coset `w W_X`, `X = Fix v_0`, and an `ℓ_T`-additive factorization
`c = v_0 v_1 ... v_k` -/
noncomputable def RPark (c : W) (k : ℕ) : Set (Set W × (Fin (k + 1) → W)) :=
  {a | (∃ u, a.1 = coset W u (a.2 0)) ∧ (List.ofFn a.2).prod = c ∧ ∑ i, refLen W (a.2 i) = refLen W c}

/-- his generator `g` of the cyclic group of order `k h`, `k = m + 1`: `g.[w; v_0, ..., v_k] = [w u_k c⁻¹; b v_0 b⁻¹, b, v_1, ..., v_(k-1)]` with
`u_k = v_0 ... v_(k-1)` and `b = c v_k c⁻¹` -/
noncomputable def Rgen (c : W) {m : ℕ} (a : Set W × (Fin (m + 2) → W)) : Set W × (Fin (m + 2) → W) :=
  ({g | ∃ t ∈ a.1, g = t * ((List.ofFn (Fin.init a.2)).prod * c⁻¹)},
    Fin.cons (c * a.2 (Fin.last _) * c⁻¹ * a.2 0 * (c * a.2 (Fin.last _) * c⁻¹)⁻¹)
      (Fin.cons (c * a.2 (Fin.last _) * c⁻¹) (fun i : Fin m => a.2 i.succ.castSucc)))

/-- the action of `W` on the coset -/
noncomputable def Ract (w : W) {k : ℕ} (a : Set W × (Fin k → W)) : Set W × (Fin k → W) := ({g | ∃ t ∈ a.1, g = w * t}, a.2)

/-- `V^Θ`: the zeros of `θ_i - x_i` -/
def VT (θ : Fin n → MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) := {x | ∀ i, eval x (θ i - X i) = 0}

/-- **the Intermediate Conjecture of Rhoades** for `W`, `c`, `k = m + 1`, with `ω = exp(2 π i / (k h))` -/
def Intermediate (c : W) (m : ℕ) : Prop :=
  ∃ θ : Fin n → MvPolynomial (Fin n) ℂ,
    (∀ i, (θ i).IsHomogeneous ((m + 1) * orderOf c + 1)) ∧
    (∀ x, (∀ i, eval x (θ i) = 0) → x = 0) ∧
    Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range θ)) ∧
    (∀ (w : W) (x : Fin n → ℂ) (i : Fin n), eval (cM W w *ᵥ x) (θ i) = ∑ j, cM W w i j * eval x (θ j)) ∧
    (VT θ).ncard = ((m + 1) * orderOf c + 1) ^ n ∧
    (∀ x ∈ VT θ, (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0) ∧
    ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ) (RPark W c (m + 1)) ∧
      (∀ (w : W), ∀ x ∈ VT θ, cM W w *ᵥ x ∈ VT θ ∧ Φ (cM W w *ᵥ x) = Ract W w (Φ x)) ∧
      (∀ x ∈ VT θ, Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) • x ∈ VT θ ∧
        Φ (Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) • x) = Rgen W c (Φ x))

variable {W}

theorem cM_eq (w : W) : cM W w = cmat w.1 := by
  ext i j
  rw [cmat, Matrix.map_apply, cM, Matrix.of_apply, mat, LinearMap.toMatrix'_apply]
  rfl

theorem rev_ofFn {G : Type} {k : ℕ} (f : Fin k → G) : (List.ofFn f).reverse = List.ofFn fun i => f (Fin.rev i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  congr 1; apply Fin.ext
  simp only [List.length_ofFn, Fin.val_rev]; omega

theorem cox_inv {c : W} (hc : IsCoxeterElt W c) : IsCoxeterElt W c⁻¹ := by
  obtain ⟨α, s, h1, h2, h3, h4, rfl⟩ := hc
  have hs : ∀ i, (s i)⁻¹ = s i := by
    intro i
    rw [inv_eq_iff_mul_eq_one]
    refine Subtype.ext (LinearIsometryEquiv.ext fun x => ?_)
    change (s i).1 ((s i).1 x) = x
    obtain ⟨ha, h⟩ := h2 i
    have hp : ⟪α i, α i⟫ ≠ 0 := inner_self_ne_zero.mpr ha
    rw [h, h, inner_sub_right, inner_smul_right, _root_.sub_sub, ← add_smul]
    have : 2 * ⟪α i, x⟫ / ⟪α i, α i⟫ + 2 * (⟪α i, x⟫ - 2 * ⟪α i, x⟫ / ⟪α i, α i⟫ * ⟪α i, α i⟫) / ⟪α i, α i⟫ = 0 := by field_simp; ring
    rw [this, zero_smul, sub_zero]
  refine ⟨α.reindex Fin.revPerm, fun i => s (Fin.rev i), fun i => by simpa using h1 _, fun i => by simpa using h2 _, fun i j hij => ?_, ?_, ?_⟩
  · simpa using h3 _ _ (fun h => hij (Fin.rev_injective h))
  · rw [← h4]; congr 1; exact (Fin.rev_surjective.range_comp s)
  · rw [List.prod_inv_reverse]; congr 1
    rw [List.map_ofFn, rev_ofFn]; congr 1; funext i; exact hs _

theorem finite_quot {θ : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ x, (∀ i, eval x (θ i) = 0) → x = 0) :
    Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range θ)) := by
  set I := Ideal.span (Set.range θ) with hI
  have h1 : ∀ i, (X i : MvPolynomial (Fin n) ℂ) ∈ I.radical := by
    intro i
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have h2 : x = 0 := h x fun j => by
      have := MvPolynomial.mem_zeroLocus_iff.mp hx (θ j) (Ideal.subset_span ⟨j, rfl⟩)
      exact this
    subst h2; simp
  have h3 : Algebra.IsIntegral ℂ (MvPolynomial (Fin n) ℂ ⧸ I) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap (R := ℂ) (A := MvPolynomial (Fin n) ℂ ⧸ I) (x := a)
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]; refine hp.mul ?_
      obtain ⟨N, hN⟩ := h1 i
      refine IsIntegral.of_pow (n := N + 1) (by omega) ?_
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_succ]; exact I.mul_mem_right _ hN)]
      exact isIntegral_zero
  exact Algebra.IsIntegral.finite

section Tup

variable (c : W) {m : ℕ}

theorem prod_inv' {G : Type} [Group G] {M : ℕ} (y : Fin M → G) : (List.ofFn fun i => (y i)⁻¹).prod = (revProd y)⁻¹ := by
  rw [revProd, List.prod_inv_reverse, List.map_reverse, List.reverse_reverse, List.map_ofFn]; rfl

theorem fix_inv (x : W) (v : EuclideanSpace ℝ (Fin n)) : (x⁻¹).1 v = v ↔ x.1 v = v := by
  constructor
  · intro h
    have h1 : x.1 ((x⁻¹).1 v) = v := x.1.apply_symm_apply v
    rwa [h] at h1
  · intro h
    have h1 : (x⁻¹).1 (x.1 v) = v := x.1.symm_apply_apply v
    rwa [h] at h1

theorem coset_inv (u x : W) : coset W u x⁻¹ = coset W u x := by
  unfold coset; ext g; simp only [Set.mem_setOf_eq, fix_inv]

/-- the dictionary: `(C; y) ↦ (C; x⁻¹, y_0⁻¹, ..., y_(M-1)⁻¹)` -/
noncomputable def dict (a : PreP W (m + 1)) : Set W × (Fin (m + 2) → W) :=
  (a.1, Fin.cons ((revProd a.2)⁻¹ * c)⁻¹ (fun i => (a.2 i)⁻¹))

theorem refLen_inv (g : W) : refLen W g⁻¹ = refLen W g := by
  have key : ∀ g : W, {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, IsRefl t.1) ∧ l.prod = g} ⊆ {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, IsRefl t.1) ∧ l.prod = g⁻¹} := by
    rintro g k ⟨l, h1, h2, h3⟩
    refine ⟨(l.map (·⁻¹)).reverse, by simpa using h1, fun t ht => ?_, by rw [← h3, List.prod_inv_reverse]⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
    obtain ⟨a, ha, h⟩ := h2 s hs
    refine ⟨a, ha, fun x => ?_⟩
    have hp : ⟪a, a⟫ ≠ 0 := inner_self_ne_zero.mpr ha
    have h4 : s.1 (x - (2 * ⟪a, x⟫ / ⟪a, a⟫) • a) = x := by
      rw [h, inner_sub_right, inner_smul_right, _root_.sub_sub, ← add_smul]
      have : 2 * ⟪a, x⟫ / ⟪a, a⟫ + 2 * (⟪a, x⟫ - 2 * ⟪a, x⟫ / ⟪a, a⟫ * ⟪a, a⟫) / ⟪a, a⟫ = 0 := by field_simp; ring
      rw [this, zero_smul, sub_zero]
    conv_lhs => rw [← h4]
    exact s.1.symm_apply_apply _
  unfold refLen
  congr 1
  refine Set.Subset.antisymm ?_ (key g)
  have := key g⁻¹
  rwa [inv_inv] at this

theorem dict_bij (hn : refLen W c = n) : Set.BijOn (dict c) (Park W c (m + 1)) (RPark W c⁻¹ (m + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨⟨u, hu⟩, hl⟩
    refine ⟨⟨u, by simp only [dict, Fin.cons_zero]; rw [coset_inv]; exact hu⟩, ?_, ?_⟩
    · rw [dict, List.ofFn_succ, List.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [prod_inv']; group
    · rw [Fin.sum_univ_succ]
      simp only [dict, Fin.cons_zero, Fin.cons_succ, refLen_inv]
      rw [hl, hn, finrank_euclideanSpace, Fintype.card_fin]
  · rintro ⟨A, y⟩ _ ⟨A', y'⟩ _ h
    simp only [dict, Prod.mk.injEq] at h
    refine Prod.ext h.1 (funext fun i => ?_)
    have := congrFun h.2 i.succ
    simp only [Fin.cons_succ] at this
    exact _root_.inv_injective this
  · rintro ⟨A, v⟩ ⟨⟨u, hu⟩, hp, hl⟩
    simp only at hu hp hl
    have hx : ((revProd fun i : Fin (m + 1) => (v i.succ)⁻¹)⁻¹ * c) = (v 0)⁻¹ := by
      rw [← prod_inv']
      simp only [inv_inv]
      rw [List.ofFn_succ, List.prod_cons] at hp
      rw [eq_inv_iff_mul_eq_one, ← inv_inv c, ← hp]; group
    refine ⟨(A, fun i => (v i.succ)⁻¹), ⟨⟨u, ?_⟩, ?_⟩, ?_⟩
    · simp only; rw [hx, coset_inv]; exact hu
    · simp only; rw [hx, refLen_inv, finrank_euclideanSpace, Fintype.card_fin]
      simp only [refLen_inv]
      rw [refLen_inv, hn, Fin.sum_univ_succ] at hl; exact hl
    · refine Prod.ext rfl (funext fun i => ?_)
      simp only [dict]; rw [hx]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, inv_inv]
      · rw [Fin.cons_succ, inv_inv]

theorem dict_gen (a : PreP W (m + 1)) : Rgen W c⁻¹ (dict c (rho W c a)) = dict c a := by
  have hlast : (dict c (rho W c a)).2 (Fin.last (m + 1)) = (c * a.2 0 * c⁻¹)⁻¹ := by
    simp only [dict, ← Fin.succ_last, Fin.cons_succ, rho, Fin.snoc_last]
  have hb : c⁻¹ * (c * a.2 0 * c⁻¹)⁻¹ * c⁻¹⁻¹ = (a.2 0)⁻¹ := by group
  have h0 : (dict c (rho W c a)).2 0 = a.2 0 * ((revProd a.2)⁻¹ * c)⁻¹ * (a.2 0)⁻¹ := by
    simp only [dict, Fin.cons_zero]; rw [rho_x]; group
  have hprod : (List.ofFn (Fin.init (dict c (rho W c a)).2)).prod * c⁻¹⁻¹ = a.2 0 := by
    have h1 : (List.ofFn (dict c (rho W c a)).2).prod = c⁻¹ := by
      rw [dict, List.ofFn_succ, List.prod_cons]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [prod_inv']; group
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, hlast] at h1
    have h2 : (List.ofFn (Fin.init (dict c (rho W c a)).2)).prod * (c * a.2 0 * c⁻¹)⁻¹ = c⁻¹ := h1
    rw [mul_inv_eq_iff_eq_mul] at h2
    rw [h2]; group
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [Rgen]
    rw [hprod]
    ext g; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; simpa [dict] using ht
    · intro hg; exact ⟨g * (a.2 0)⁻¹, ⟨g, hg, rfl⟩, by group⟩
  · simp only [Rgen]
    rw [hlast, hb, h0]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]; simp only [dict, Fin.cons_zero]; group
    · rw [Fin.cons_succ]; simp only [dict, Fin.cons_succ]
      refine Fin.cases ?_ (fun l => ?_) j
      · rw [Fin.cons_zero]
      · rw [Fin.cons_succ]
        rw [← Fin.succ_castSucc, Fin.cons_succ]
        simp only [rho, Fin.snoc_castSucc, Fin.tail]

end Tup

/-- the points: `Ψ` on the coordinates, with the polynomials `θ` -/
theorem exists_points {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ) :
    refLen W c = n ∧ ∃ (θ : Fin n → MvPolynomial (Fin n) ℂ) (ψ : PreP W (m + 1) → Fin n → ℂ),
    (∀ i, (θ i).IsHomogeneous ((m + 1) * orderOf c + 1)) ∧
    (∀ x, (∀ i, eval x (θ i) = 0) → x = 0) ∧
    (∀ (w : W) (x : Fin n → ℂ) (i : Fin n), eval (cmat w.1 *ᵥ x) (θ i) = ∑ j, cmat w.1 i j * eval x (θ j)) ∧
    (VT θ).ncard = ((m + 1) * orderOf c + 1) ^ n ∧
    (∀ x ∈ VT θ, ∀ x' : Fin n → ℂ, (∀ t, ∑ j, eval x (pderiv j (θ t)) * x' j = x' t) → x' = 0) ∧
    Set.BijOn ψ (Park W c (m + 1)) (VT θ) ∧
    (∀ (w : W), ∀ a ∈ Park W c (m + 1), ψ (act W w a) = cmat w.1 *ᵥ ψ a) ∧
    (∀ a ∈ Park W c (m + 1), ψ (rho W c a) = (theta (m + 1) (orderOf c))⁻¹ • ψ a) := by
  classical
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨D, hD1, hρ⟩ := exists_dat chevalleyThm coxeterThm W c (fun y g hg h => steinbergW hW hc y g hg h) hW hc
  have hM : 1 ≤ m + 1 := by omega
  have hh : D.h = orderOf c := by rw [← D.c_ord, hD1]
  have hth : theta (m + 1) (orderOf c) = D.th (m + 1) := by rw [theta, Dat.th, hh]
  have hR : ∀ (w : W) x, cmat w.1 *ᵥ x = D.act w x := fun w x => by rw [Dat.act_apply, Dat.R, hρ]; rfl
  have hP := park_iff D hρ hD1 (m + 1)
  have hBG := bgSplit
  let ψ : PreP W (m + 1) → Fin n → ℂ := fun a => if h : ∃ v, D.Rel hM a v then h.choose else 0
  have hψ : ∀ a ∈ Park W c (m + 1), ∀ v, D.Rel hM a v → ψ a = v := by
    intro a ha v hv
    have h : ∃ v, D.Rel hM a v := ⟨v, hv⟩
    simp only [ψ, dif_pos h]
    exact Dat.R2 hM (hP ▸ ha) h.choose_spec hv
  have hψ' : ∀ a ∈ Park W c (m + 1), D.Rel hM a (ψ a) := by
    intro a ha
    obtain ⟨v, hv⟩ := Dat.R1 hBG hM (hP ▸ ha)
    rw [hψ a ha v hv]; exact hv
  have hV : ∀ x, x ∈ VT (D.Tp (m + 1)) ↔ D.Th (m + 1) x = x := by
    intro x
    unfold VT Dat.Th
    simp only [Set.mem_setOf_eq, map_sub, eval_X, sub_eq_zero, funext_iff]
  have hlen : refLen W c = n := by
    rw [refLen_cod D hρ, ← hD1]
    have h1 : D.fixS D.c = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      exact D.c_fix x (D.mem_fixS.mp hx)
    unfold Dat.cod
    rw [h1]; simp
  refine ⟨hlen, D.Tp (m + 1), ψ, fun i => hh ▸ D.Tp_hom (m + 1) i, fun x hx => D.Th_zero _ x (funext hx), ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro w x i
    have h1 := congrFun (D.Th_act (m + 1) w x) i
    rw [← hR, ← hR] at h1; exact h1
  · have h1 := D.Th_count (m + 1) hM ⊤ (fun _ _ => trivial)
    rw [finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin, hh] at h1
    rw [← h1]; congr 1; ext x; rw [hV]; simp
  · intro x hx x' h; exact D.Th_simple (m + 1) hM x ((hV x).mp hx) x' h
  · intro a ha; exact (hV _).mpr (Dat.R6 hM (hψ' a ha))
  · intro a ha a' ha' h
    exact Dat.R5 hM (hP ▸ ha) (hP ▸ ha') (hψ' a ha) (h ▸ hψ' a' ha')
  · intro x hx
    obtain ⟨a, ha, h2⟩ := Dat.R7 hM ((hV x).mp hx)
    have ha' : a ∈ Park W c (m + 1) := hP ▸ ha
    exact ⟨a, ha', hψ a ha' _ h2⟩
  · intro w a ha
    rw [hR]; exact hψ _ (act_mem W c w ha) _ (Dat.R3 hM w (hψ' a ha))
  · intro a ha
    rw [hth]
    refine hψ _ (rho_mem W c ha) _ ?_
    have := Dat.R4 hM (hψ' a ha)
    rw [hD1] at this; exact this

/-- **THEOREM (Rhoades's Intermediate Conjecture)** for every finite irreducible real reflection group, every Coxeter element and every
`k = m + 1 ≥ 1`, with `ω = exp(2 π i / (k h))`. -/
theorem intermediate {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ) : Intermediate W c m := by
  obtain ⟨hlen, θ, ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_points hW (cox_inv hc) m
  rw [orderOf_inv] at h1 h4 h8
  have hd := dict_bij (m := m) c⁻¹ hlen
  rw [inv_inv] at hd
  let φ : (Fin n → ℂ) → PreP W (m + 1) := Function.invFunOn ψ (Park W c⁻¹ (m + 1))
  have hφ : ∀ a ∈ Park W c⁻¹ (m + 1), φ (ψ a) = a := fun a ha => h6.2.1.leftInvOn_invFunOn ha
  have hφb : Set.BijOn φ (VT θ) (Park W c⁻¹ (m + 1)) := by
    refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun a ha => ⟨ψ a, h6.1 ha, hφ a ha⟩⟩
    · obtain ⟨a, ha, rfl⟩ := h6.2.2 hx; rw [hφ a ha]; exact ha
    · obtain ⟨a, ha, rfl⟩ := h6.2.2 hx
      obtain ⟨b, hb, rfl⟩ := h6.2.2 hy
      rw [hφ a ha, hφ b hb] at h; rw [h]
  have hω : theta (m + 1) (orderOf c) = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) := rfl
  have hω0 : theta (m + 1) (orderOf c) ≠ 0 := Complex.exp_ne_zero _
  have hω1 : theta (m + 1) (orderOf c) ^ ((m + 1) * orderOf c + 1) = theta (m + 1) (orderOf c) := by
    have := hW.fin
    have h0 : (((m + 1 : ℕ) : ℂ) * orderOf c) ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : m + 1 ≠ 0)) (by exact_mod_cast (orderOf_pos c).ne')
    have h9 : theta (m + 1) (orderOf c) ^ ((m + 1) * orderOf c) = 1 := by
      rw [hω, ← Complex.exp_nat_mul]
      have e : (((m + 1) * orderOf c : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) = 2 * Real.pi * Complex.I := by
        rw [Nat.cast_mul, mul_div_cancel₀ _ h0]
      rw [e, Complex.exp_two_pi_mul_I]
    rw [pow_succ, h9, one_mul]
  refine ⟨θ, h1, h2, finite_quot h2, fun w x i => by rw [cM_eq]; exact h3 w x i, h4, ?_, fun x => dict c⁻¹ (φ x), hd.comp hφb, ?_, ?_⟩
  · intro x hx h0
    obtain ⟨x', hx', h9⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine hx' (h5 x hx x' fun t => ?_)
    have h10 := congrFun h9 t
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sub, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, sub_eq_zero] at h10
    rw [h10, Finset.sum_eq_single t]
    · simp
    · intro j _ hj; rw [pderiv_X_of_ne (Ne.symm hj)]; simp
    · simp
  · intro w x hx
    obtain ⟨a, ha, rfl⟩ := h6.2.2 hx
    rw [cM_eq, ← h7 w a ha]
    have hw := act_mem W c⁻¹ w ha
    refine ⟨h6.1 hw, ?_⟩
    simp only [hφ _ hw, hφ a ha]; rfl
  · intro x hx
    rw [← hω]
    have hy : theta (m + 1) (orderOf c) • x ∈ VT θ := by
      intro i
      have h10 : eval x (θ i) = x i := by have := hx i; rwa [map_sub, eval_X, sub_eq_zero] at this
      have h11 : eval (theta (m + 1) (orderOf c) • x) (θ i) = theta (m + 1) (orderOf c) ^ ((m + 1) * orderOf c + 1) * eval x (θ i) := by
        exact NCL.Dat.hom_eval (h1 i) _ x
      rw [map_sub, eval_X, h11, hω1, h10]; simp
    refine ⟨hy, ?_⟩
    obtain ⟨a, ha, hax⟩ := h6.2.2 hy
    have h12 : x = ψ (rho W c⁻¹ a) := by rw [h8 a ha, hax, inv_smul_smul₀ hω0]
    have hr := rho_mem W c⁻¹ ha
    simp only [← hax, hφ a ha]
    rw [h12, hφ _ hr]
    have := dict_gen c⁻¹ a
    rw [inv_inv] at this; exact this.symm

end C86

end

namespace C86

/-- the Intermediate Conjecture of Rhoades, for every finite irreducible real reflection group, every Coxeter element and every `k = m + 1 ≥ 1` -/
theorem unit_RHOINT : ∀ (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (m : ℕ),
    NCCount.IsFinIrrRefl W → NCCount.IsCoxeterElt W c → Intermediate W c m := fun _ _ _ m hW hc => intermediate hW hc m

end C86
