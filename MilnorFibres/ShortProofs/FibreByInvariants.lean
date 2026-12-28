/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.SpheresAndClusters
import MilnorFibres.ShortProofs.SphereQuotient

/-!
# Remark 9.1: the quotient of the Milnor fibre by W is given by the basic invariants

PRINTED TEXT. "If we divide both sides of Theorem 1.1 by $W$, we get a $\mu_D$-homotopy equivalence between the generalized cluster complex of Fomin and Reading, with its rotation, and a fibre in the space $\VC/W\cong\C^n$. [...] If $P=\bar P(p_1,\dots,p_n)$ with basic invariants $p_i$, then $\{P=1\}/W=\{\bar P=1\}\subset\C^n$."

HAND PROOF. Let `P` be an invariant form of degree `D` and `P = P̄(p_1, …, p_n)`. The map `p = (p_1, …, p_n) : V_ℂ → ℂⁿ` is continuous, onto and closed, and its fibres are the orbits of `W`. So it induces a homeomorphism of `{P = 1}/W` with `{P̄ = 1}`. For `ζ ∈ μ_D` we have `p_i(ζ z) = ζ^(d_i) p_i(z)`, because `p_i` is homogeneous of degree `d_i`.
So the homeomorphism turns the multiplication by `ζ` into `y ↦ (ζ^(d_1) y_1, …, ζ^(d_n) y_n)`, and `{P̄ = 1}` is stable under these maps because `p` is onto.

FIDELITY. `W` is a finite Coxeter group with its simple generators, `V_ℂ = B → ℂ` in the coordinates of the simple roots, `f` any system of basic invariants with the generators `p_i` (`f.generators i`, read as complex polynomials) and the degrees `d_i`. `hQ.Lev` is `{Q = 1}`, `QW cs D hQ.Lev` its quotient by `W` with the quotient topology and the action of
`μ_D`. The theorem names the homeomorphism (the class of `z` goes to `(p_1(z), …, p_n(z))`), and it states the equivariance for `μ_D`. The earlier `matrix_group` states that a homeomorphism exists. `Q̄` is unique, because the `p_i` are algebraically independent; the theorem holds for each `Q̄` with `Q = Q̄(p_1, …, p_n)`, and one exists.

Reader verdict:
- `MilnorFibres.FibreByInvariants.fibre_quotient`: WEAKER, the printed statement 9.1: Gives {P=1}/W = {Pbar=1} with the mu_D action. Missing: the equivalence with the generalized cluster complex, |Delta|/W as the complex of the m-clusters, the number of spheres.
The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.FibreByInvariants
open F1 F16
open MvPolynomial Matrix Topology
open CRGFIB
open ComplexParking (mat BasicInv)
open N3REC MILROT QuotientByW SpheresAndClusters
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the basic invariant `p_i` as a complex polynomial -/
def pC (f : PaperII.BasicInvariants cs) (i : Fin (Fintype.card B)) : MvPolynomial B ℂ := MvPolynomial.map (algebraMap ℝ ℂ) (f.generators i)

/-- **Remark 9.1, the quotient of the fibre.** Hand proof and fidelity: the head of the file. -/
theorem fibre_quotient (f : PaperII.BasicInvariants cs) {D : ℕ} {Q : MvPolynomial B ℂ} (hQ : IsGood cs D Q) :
    (∃ Qbar : MvPolynomial (Fin (Fintype.card B)) ℂ, Q = aeval (pC f) Qbar) ∧
    ∀ Qbar : MvPolynomial (Fin (Fintype.card B)) ℂ, Q = aeval (pC f) Qbar →
      -- `{Q̄ = 1}` is stable under `y ↦ (ζ^(d_i) y_i)`
      (∀ (ζ : rootsOfUnity D ℂ) (y : Fin (Fintype.card B) → ℂ), eval y Qbar = 1 → eval (fun i => ((ζ : ℂˣ) : ℂ) ^ f.degree i * y i) Qbar = 1) ∧
      ∃ E : QW cs D hQ.Lev ≃ₜ {y : Fin (Fintype.card B) → ℂ // eval y Qbar = 1},
        -- the class of `z` goes to `(p_1(z), …, p_n(z))`
        (∀ (z : hQ.Lev) i, (E (Quot.mk _ z)).1 i = eval z.1 (pC f i)) ∧
        -- and the multiplication by `ζ` goes to `y ↦ (ζ^(d_i) y_i)`
        ∀ (ζ : rootsOfUnity D ℂ) (q : QW cs D hQ.Lev) i, (E (ζ • q)).1 i = ((ζ : ℂˣ) : ℂ) ^ f.degree i * (E q).1 i := by
  have hren : ∀ Qbar : MvPolynomial (Fin (Fintype.card B)) ℂ, rename (nu (B := B)) (aeval (pC f) Qbar) = aeval (cxInv f) Qbar := fun Qbar => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  have hfin := (isReflGroup cs).finite
  have hb := basicInv f
  have hev : ∀ (x : Fin (Fintype.card B) → ℂ) i, eval x (cxInv f i) = eval (x ∘ nu) (pC f i) := fun x i => eval_rename _ _ _
  have hhom : ∀ (c : ℂ) (z : B → ℂ) i, eval (c • z) (pC f i) = c ^ f.degree i * eval z (pC f i) := fun c z i => ev_smul ((f.homogeneous i).map (algebraMap ℝ ℂ)) c z
  refine ⟨?_, fun Qbar hP => ?_⟩
  · obtain ⟨q, hq⟩ := hb.gen _ (critForm hQ).inv
    exact ⟨q, rename_injective _ (nu (B := B)).injective (hq.trans (hren q).symm)⟩
  · have hP' : rename nu Q = aeval (cxInv f) Qbar := by rw [hP, hren]
    have hQe : ∀ z : B → ℂ, eval z Q = eval (fun i => eval z (pC f i)) Qbar := fun z => (congrArg (eval z) hP).trans (NCL.eval_aeval _ _ _)
    obtain ⟨E0, hE0⟩ := QuotientFibre.fibre_mod_W hfin hb (deg_pos' f) hP'
    let e : hQ.Lev ≃ₜ Fib (rename (nu (B := B)) Q) := (Homeomorph.piCongrLeft (Y := fun _ => ℂ) (nu (B := B))).subtype fun z => by
      show eval z Q = 1 ↔ eval _ (rename nu Q) = 1
      rw [eval_rename]
      have : (Homeomorph.piCongrLeft (Y := fun _ => ℂ) (nu (B := B)) z) ∘ nu = z := funext fun i => Equiv.piCongrLeft_apply_apply (fun _ => ℂ) (nu (B := B)) z i
      rw [this]
    have he : ∀ z : hQ.Lev, (e z).1 ∘ nu = z.1 := fun z => funext fun i => Equiv.piCongrLeft_apply_apply (fun _ => ℂ) (nu (B := B)) z.1 i
    let φ : hQ.Lev → {y : Fin (Fintype.card B) → ℂ // eval y Qbar = 1} := fun z => E0 (Quotient.mk _ (e z))
    have hφ : ∀ z i, (φ z).1 i = eval z.1 (pC f i) := fun z i => by rw [show (φ z).1 i = _ from hE0 (e z) i, hev, he]
    have hq : IsQuotientMap φ := E0.isQuotientMap.comp (isQuotientMap_quot_mk.comp e.isQuotientMap)
    have hr : ∀ x y : hQ.Lev, (∃ g ∈ W1 cs D, g • x = y) ↔ φ x = φ y := fun x y => by
      have k : ∀ w : W, ((rep cs w : GL _ ℂ) : Matrix _ _ ℂ) *ᵥ (e x).1 = (e y).1 ↔ LINEZ.gC cs w x.1 = y.1 := fun w => by
        rw [rep_mulVec, he]
        constructor
        · intro h; funext i; rw [← he y, ← h]; simp
        · intro h
          funext j
          obtain ⟨i, rfl⟩ := (nu (B := B)).surjective j
          rw [show (e y).1 (nu i) = y.1 i from congrFun (he y) i, ← h]; simp
      have k2 : φ x = φ y ↔ (orb (Gr cs) (rename nu Q)) (e x) (e y) := E0.injective.eq_iff.trans Quotient.eq
      rw [k2]
      constructor
      · rintro ⟨g, hg, h⟩
        refine ⟨⟨_, g.1, rfl⟩, (k g.1).2 ?_⟩
        have h2 : g.2 = 1 := hg
        rw [← h]
        show _ = g • x.1
        rw [MILROT.gg_smul, h2]; simp
      · rintro ⟨⟨_, w, rfl⟩, h⟩
        refine ⟨gw1 cs D w, rfl, Subtype.ext ?_⟩
        show gw1 cs D w • x.1 = y.1
        rw [MILROT.gg_smul]
        show (((1 : rootsOfUnity D ℂ) : ℂˣ) : ℂ) • LINEZ.gC cs w x.1 = y.1
        have := (k w).1 h
        simpa using this
    obtain ⟨E, hE⟩ := SphereQuotient.quot_of hq _ hr
    have hmu : ∀ (ζ : rootsOfUnity D ℂ) (z : hQ.Lev) i, (φ (mu cs ζ • z)).1 i = ((ζ : ℂˣ) : ℂ) ^ f.degree i * (φ z).1 i := fun ζ z i => by
      rw [hφ, hφ, ← hhom]
      have h1 : (mu cs ζ • z).1 = ((ζ : ℂˣ) : ℂ) • z.1 := by
        show mu cs ζ • z.1 = _
        rw [MILROT.gg_smul]
        show ((ζ : ℂˣ) : ℂ) • LINEZ.gC cs 1 z.1 = _
        rw [LINEZ.gC_one]
      rw [h1]
    refine ⟨fun ζ y hy => ?_, E, fun z i => by rw [hE, hφ], ?_⟩
    · obtain ⟨z, hz⟩ := hq.surjective ⟨y, hy⟩
      have h1 := (φ (mu cs ζ • z)).2
      rwa [show (φ (mu cs ζ • z)).1 = fun i => ((ζ : ℂˣ) : ℂ) ^ f.degree i * y i from funext fun i => by rw [hmu, hz]] at h1
    · rintro ζ ⟨z⟩ i
      show (E (Quot.mk _ (mu cs ζ • z))).1 i = _ * (E (Quot.mk _ z)).1 i
      rw [hE, hE, hmu]
end MilnorFibres.FibreByInvariants
end
#print axioms MilnorFibres.FibreByInvariants.fibre_quotient
