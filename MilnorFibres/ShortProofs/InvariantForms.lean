/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.SingularPoints
public import Library.MilnorSteps.MinorEx

@[expose] public section

/-!
# Lemma 7.14 and Proposition 7.15: irreducible forms, and an invariant form with an `A₃` point

HAND PROOF

**Lemma 7.14.** Let `s ≥ 3`, and let `P` be a form on `E` of degree at least `2` whose only critical point is `0`. Then `P` is irreducible.

*Proof.* If `P = A B` with forms `A, B` of positive degree, then `A` and `B` have a common zero `y ≠ 0`, because `s ≥ 3`. There `dP_y = 0`.

**Proposition 7.15.** Let `m ≥ 3` be odd, let `H ≤ G` with `s = dim E ≥ 3`, `E = E_H`, and let `f` be a good form. There are a `W`-invariant form `F` of degree `D = mh + 2` and a point `x ∈ E` with `f(x) ≠ 0` such that each
element of `N_G(H)` that preserves the line `ℂx` is a scalar on `E`, and `F|_E` has an `A₃` point at `x`.

*Proof.* Take a general point `x` of `E`: outside the zero sets of finitely many nonzero polynomials and outside the proper eigenspaces of the elements of `N_G(H)`. Let `p_i` be basic invariants, `d_i` their degrees, `𝓘` the set of the `i`
with `p_i|_E ≠ 0`, `g` the greatest common divisor of the `d_i`, `i ∈ 𝓘`, and `d_1` the smallest one. The `p_i`, `i ∈ 𝓘`, have only the common zero `0` on `E`, so their differentials at `x` span `E*`. By Proposition 7.13 `d_1 = g` or
`d_1 = 2g`. If `d_1 = g`, the polynomials `u_i = p_i - c_i p_1^(d_i/g)` with `u_i(x) = 0` have differentials that span the forms on `E` that are `0` at `x`. Powers of `p_1` are coefficients of the degrees `D - 2e_1`, `D - e_1 - 2e_2`, `D - 2e_i`,
because these numbers are multiples of `g` and at least `D - 3h ≥ 2`. Lemma 7.12 applies. If `d_1 = 2g`, let `p_o` be the invariant of the smallest degree that is an odd multiple of `g`. Take
`u_i = p_i - c_i p_1^(d_i/2g)` for the even multiples, `u_j = p_j - c_j p_o p_1^((d_j-d_o)/2g)` for the odd ones, and `u_o = p_o² - c_o p_1^(d_o/g)`, and use the coefficients `p_1^r` and `p_o p_1^r`. Lemma 7.14 for `f|_E` shows that for odd `D/g` a
second polynomial `u_j` has a nonzero differential. A choice of the order of the `u_i` gives the first or the second form of Lemma 7.12.

FIDELITY STATEMENT

**The Lean statements and the text.**
* `irreducible_form`: `E` is `ℂ^s`, and "critical point" is a common zero of the partial derivatives. "Irreducible" is `Irreducible` in the ring of polynomials.
* `invariant_form`: `B` is the set of the nodes, and `V_ℂ = B → ℂ` in the coordinates of the simple roots. `M` is an irreducible Coxeter matrix of a finite group `W`, `χ` a two-colouring, `χ.order = h`, `MILROT.GG cs D = W × μ_D`.
  `MILROT.IsGood cs D f` says that `f` is a homogeneous `W`-invariant polynomial of degree `D` whose only critical point is `0`.
* `E` is given by `hE`: it is the subspace of the vectors that all elements of `H` fix. `H` is any subgroup.
* `F` is a polynomial on `V_ℂ`, and `A3Point T (fun y : E => F y) x` is the `A₃` point of `F|_E`, for every complement `T` of `ℂx` in `E`.

READER VERDICTS

* `irreducible_form` (Lemma 7.14)
  AI reader verdict: SAME as the printed Lemma 7.14: s >= 3, degree >= 2, only critical point 0, so irreducible; E = C^s in coordinates. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `invariant_form` (Proposition 7.15)
  AI reader verdict: SAME as the printed Proposition 7.15: F is W-invariant of degree D, f(x) is not 0, the line of x is kept only by scalars, and F on E has an A_3 point at x (for each complement T). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MilnorFibres.InvariantForms
open MvPolynomial Topology Filter F16 DegM MilnorFibres.SingularPoints

/-- **Lemma 7.14.** A form `P` of degree at least 2 on a space of dimension `s ≥ 3` whose only critical point is `0` is irreducible. -/
theorem irreducible_form {s n : ℕ} (hs : 3 ≤ s) (hn : 2 ≤ n) {P : MvPolynomial (Fin s) ℂ} (hP : P.IsHomogeneous n)
    (hc : ∀ y : Fin s → ℂ, (∀ i, eval y (pderiv i P) = 0) → y = 0) : Irreducible P :=
  PLUF.irr hs hn hP fun y hy => hc y fun i => congrFun hy i

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem invariant_form_aux (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m) {D : ℕ} (hD : D = m * χ.order + 2) (H : Subgroup (MILROT.GG cs D))
    (E : Submodule ℂ (B → ℂ)) (hE : ∀ x, x ∈ E ↔ ∀ g ∈ H, g • x = x) (hs : 3 ≤ Module.finrank ℂ E)
    {f : MvPolynomial B ℂ} (hf : MILROT.IsGood cs D f) :
    ∃ F : MvPolynomial B ℂ, F.IsHomogeneous D ∧ (∀ (w : W) z, eval (LINEZ.gC cs w z) F = eval z F) ∧
      ∃ x : E, eval x.1 f ≠ 0 ∧
        (∀ g ∈ Subgroup.normalizer (H : Set (MILROT.GG cs D)), (∃ c : ℂ, g • x.1 = c • x.1) → ∃ c' : ℂ, ∀ y ∈ E, g • y = c' • y) ∧
        ∀ T : Submodule ℂ E, IsCompl (ℂ ∙ x) T → A3Point T (fun y : E => eval y.1 F) x := by
  classical
  have hdec : ‹DecidableEq B› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hdec
  have hD0 : D ≠ 0 := by omega
  haveI : NeZero D := ⟨hD0⟩
  haveI : Finite (MILROT.GG cs D) := inferInstanceAs (Finite (W × rootsOfUnity D ℂ))
  haveI : Fintype (MILROT.GG cs D) := Fintype.ofFinite _
  set s := Module.finrank ℂ E with hsdef
  let e : E ≃L[ℂ] (Fin s → ℂ) := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let a : (Fin s → ℂ) →ₗ[ℂ] (B → ℂ) := E.subtype ∘ₗ e.symm.toLinearEquiv.toLinearMap
  have hae : ∀ y : E, a (e y) = y.1 := fun y => by
    change (e.symm (e y)).1 = _; rw [e.symm_apply_apply]
  have ha : Function.Injective a := fun x y h => e.symm.injective (Subtype.ext h)
  have har : ∀ x, x ∈ FE cs D H ↔ ∃ y, a y = x := fun x => by
    constructor
    · intro hx; exact ⟨e ⟨x, (hE x).2 hx⟩, hae _⟩
    · rintro ⟨y, rfl⟩; exact (hE _).1 (e.symm y).2
  -- the restriction of `f`
  have hcr := PLUF.crit_res hD0 (H := H) hf.hom hf.inv (fun g _ => (mem_rootsOfUnity' D _).1 g.2.2) hf.crit a ha har
  have hq0 : PLUF.res a f ≠ 0 := fun h0 => by
    have h1 := hcr (fun _ => 1) (by rw [h0]; funext l; simp [PLUF.gr])
    exact one_ne_zero (congrFun h1 ⟨0, by omega⟩)
  -- the elements of the normalizer
  have hN : ∀ g ∈ Subgroup.normalizer (H : Set (MILROT.GG cs D)), ∀ y ∈ E, g • y ∈ E := fun g hg y hy => by
    rw [hE] at hy ⊢
    intro k hk
    have h1 : g⁻¹ * k * g ∈ H := by
      have := (Subgroup.mem_normalizer_iff.1 (inv_mem hg) k).1 hk
      simpa using this
    have h2 := hy _ h1
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at h2
    exact h2
  have hP : ∀ g : MILROT.GG cs D, ∃ P : PLUF.PS s, P ≠ 0 ∧ (g ∈ Subgroup.normalizer (H : Set (MILROT.GG cs D)) → ∀ x : E, eval (e x) P ≠ 0 → (∃ c : ℂ, g • x.1 = c • x.1) → ∃ c' : ℂ, ∀ y ∈ E, g • y = c' • y) := by
    intro g
    by_cases hg : g ∈ Subgroup.normalizer (H : Set (MILROT.GG cs D))
    · let S : E →ₗ[ℂ] E :=
        { toFun := fun y => ⟨g • y.1, hN g hg _ y.2⟩
          map_add' := fun x y => Subtype.ext (by change g • (x.1 + y.1) = _; exact smul_add g x.1 y.1)
          map_smul' := fun c y => Subtype.ext (by change g • (c • y.1) = c • (g • y.1); exact smul_comm g c y.1) }
      obtain ⟨P, h1, h2⟩ := PLUF.minor_ex (e.toLinearEquiv.toLinearMap ∘ₗ S ∘ₗ e.symm.toLinearEquiv.toLinearMap)
      refine ⟨P, h1, fun _ x hx ⟨c, hc⟩ => ?_⟩
      obtain ⟨c', h3⟩ := h2 (e x) hx c (by
        change e (S (e.symm (e x))) = _
        rw [e.symm_apply_apply, ← map_smul]
        exact congrArg e (Subtype.ext hc))
      refine ⟨c', fun y hy => ?_⟩
      have h4 := h3 (e ⟨y, hy⟩)
      change e (S (e.symm (e ⟨y, hy⟩))) = _ at h4
      rw [e.symm_apply_apply, ← map_smul] at h4
      exact congrArg Subtype.val (e.injective h4)
    · exact ⟨1, one_ne_zero, fun h => absurd h hg⟩
  choose P hP0 hP1 using hP
  obtain ⟨F, hF, hFi, x, hx, hA⟩ := PLUF.form_coord hM χ hm hmo hD H hs a ha har (PLUF.res a f * ∏ g, P g) (mul_ne_zero hq0 (Finset.prod_ne_zero_iff.2 fun g _ => hP0 g))
  rw [map_mul, map_prod] at hx
  have hx1 := left_ne_zero_of_mul hx
  have hx2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx)
  have hex : e (e.symm x) = x := e.apply_symm_apply x
  refine ⟨F, hF, hFi, e.symm x, ?_, fun g hg h => hP1 g hg (e.symm x) (by rw [hex]; exact hx2 g (Finset.mem_univ g)) h, fun T hT => ?_⟩
  · rwa [PLUF.res_ev] at hx1
  · refine a3_on_complement ?_ ?_ T hT
    · intro h0
      have h1 : PLUF.res a f = PLUF.res a f := rfl
      rw [PLUF.res_ev] at hx1
      change eval (e.symm x).1 f ≠ 0 at hx1
      rw [h0] at hx1
      apply hx1
      change eval (0 : B → ℂ) f = 0
      rw [← zero_smul ℂ (0 : B → ℂ), PLUF.hom_smul hf.hom, zero_pow hD0, zero_mul]
    · have h1 := PLUF.IsA3At.trans e (F := fun y : Fin s → ℂ => eval (a y) F) (x := e.symm x) (by rw [hex]; exact hA)
      have h2 : (fun y : E => eval (a (e y)) F) = fun y : E => eval y.1 F := funext fun y => by rw [hae]
      exact h2 ▸ h1

/-- **Proposition 7.15.** -/
theorem invariant_form (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m) (H : Subgroup (MILROT.GG cs (m * χ.order + 2)))
    (E : Submodule ℂ (B → ℂ)) (hE : ∀ x, x ∈ E ↔ ∀ g ∈ H, g • x = x) (hs : 3 ≤ Module.finrank ℂ E)
    {f : MvPolynomial B ℂ} (hf : MILROT.IsGood cs (m * χ.order + 2) f) :
    ∃ F : MvPolynomial B ℂ, F.IsHomogeneous (m * χ.order + 2) ∧ (∀ (w : W) z, eval (LINEZ.gC cs w z) F = eval z F) ∧
      ∃ x : E, eval x.1 f ≠ 0 ∧
        (∀ g ∈ Subgroup.normalizer (H : Set (MILROT.GG cs (m * χ.order + 2))), (∃ c : ℂ, g • x.1 = c • x.1) → ∃ c' : ℂ, ∀ y ∈ E, g • y = c' • y) ∧
        ∀ T : Submodule ℂ E, IsCompl (ℂ ∙ x) T → A3Point T (fun y : E => eval y.1 F) x :=
  invariant_form_aux hM χ hm hmo rfl H E hE hs hf

end MilnorFibres.InvariantForms
end
