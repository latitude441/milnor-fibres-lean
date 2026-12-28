/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.Criterion
import MilnorFibres.ShortProofs.PeriodExistence
import MilnorFibres.ShortProofs.PeriodStages
import MilnorFibres.ShortProofs.PeriodCone
import MilnorFibres.ShortProofs.Existence
import MilnorFibres.ShortProofs.OddUniform

/-!
# Theorem 4.1 for the period map of Theorem 3.5, without further hypotheses

PRINTED TEXT (Theorem 4.1): "Let `m ≥ 2`, and suppose that there is a homogeneous `W`-invariant polynomial `P_0` on `V_ℂ` of degree `D` with `Re P_0(x) > 0` for all `x ∈ 𝒦`, and that a good form exists. Then (1) there is a good form `P` with `Re P > 0` on `𝒦`, and for each such `P` the map `x ↦ P(x)^{-1/D} x` is a `G`-homotopy equivalence `𝒦 → {P=1}`; (2) for each good form `Q` and each of the two signs `±`, the complex `|Δ|`, on which `e^{2πi/D}` acts as `R^{±1}`, is `G`-homotopy equivalent to `{Q=1}`; (3) for each `P` as in (1) the set `A_P = {P(x)^{-1/D}x : x ∈ 𝒦}` is closed in `{P=1}`, and it is a strong deformation retract of `{P=1}` by a homotopy that commutes with `G`; (4) for each good form `Q` and each of the two signs `±`, the fibre `{Q=1}` contains a closed `G`-stable subset that is `G`-homeomorphic to `|Δ|`, on which `e^{2πi/D}` acts as `R^{±1}`, and that is a strong deformation retract of `{Q=1}` by a homotopy that commutes with `G`."

HAND PROOF. By `PeriodStages.period_exists` (Theorem 3.5 with the properties of its proof in the appendix) there are the involution `i ↦ i^*`, a real form `R` and a homeomorphism `Ψ` with all properties of Theorem 3.5, and `Ψ^{-1}` has the property `IsHolForm`. The period cone is `𝒦 = Ψ(C_1) \ {0}`. `Criterion.criterion_new` is Theorem 4.1 for each homeomorphism whose inverse has the property `IsHolForm`, so it applies to `Ψ`.

FIDELITY. `criterion_printed` has no hypothesis on a homeomorphism: for each finite irreducible `W`, each two-colouring and each `m ≥ 2` it says that the period map of Theorem 3.5 exists and that for each such map the four parts hold for its cone `𝒦`. `IsPeriodMap cs χ st m R Ψ` is the conjunction of the properties (1), (2), (3) of Theorem 3.5 as printed (the clauses of `PeriodExistence.period_map`), and of the two properties `IsHolForm` and `IsPR` of `Ψ^{-1}` from the appendix; the first clause says that a map with all of them exists, so the theorem speaks about the period map that the paper fixes after Theorem 3.5. The involution `st` is unique. `KC cs χ st m Ψ⁻¹` is `𝒦`, and the theorem says that it is `Ψ(C_1) \ {0}`, the set of Definition 3.6. The hypothesis "a good form exists" is dropped in `criterion_all`, because Theorem 5.1 proves it. No cited theorem.

Reader verdicts:
- `criterion_printed`: SAME, Theorem 4.1: Parts (1) to (4) with the two printed hypotheses (a positive P_0, a good form exists), both signs, for every map with the properties of Theorem 3.5; it also states that such a map exists.
- `criterion_all`: STRONGER, Theorem 4.1 with Theorem 5.1: The same four parts for each period map, without the hypothesis that a good form exists.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.CriterionPrinted
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open ODDPLAN (IsPkg IsSt)
open N3REC HXP3T95HT MILROT MilnorFibres.StrongRetraction MilnorFibres.Criterion MilnorFibres.PeriodStages
open MvPolynomial (eval pderiv)
open Topology
open scoped ContinuousMap
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- the four parts of Theorem 4.1 for the period cone of the homeomorphism `Ψ` -/
def Parts (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Ψ : VC cs ≃ₜ VC cs) : Prop :=
  -- (1)
  ((∃ P : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) P ∧ ∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < (eval z P).re) ∧
    ∀ (P : MvPolynomial B ℂ) (hP : IsGood cs (m * χ.order + 2) P), (∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < (eval z P).re) →
      ∃ K : SubMulAction (GG cs (m * χ.order + 2)) (B → ℂ), (K : Set (B → ℂ)) = SETCMP.KC cs χ st m Ψ.symm ∧
        ∃ f : C(K, hP.Lev), (∀ x, (f x : B → ℂ) = (eval (x : B → ℂ) P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • (x : B → ℂ)) ∧ IsGHE (GG cs (m * χ.order + 2)) f) ∧
  -- (2)
  (∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q) (s : Bool),
    ∃ (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (h : IsRot χ m s a), CpfEquiv χ m a h.inv hQ.Lev) ∧
  -- (3)
  (∀ (P : MvPolynomial B ℂ) (hP : IsGood cs (m * χ.order + 2) P), (∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < (eval z P).re) →
    let A : Set hP.Lev := {y | ∃ x ∈ SETCMP.KC cs χ st m Ψ.symm, (y : B → ℂ) = (eval x P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • x}
    IsClosed A ∧ ∃ σ : C(hP.Lev, hP.Lev), (∀ y, σ y ∈ A) ∧ IsSDR (GG cs (m * χ.order + 2)) A σ) ∧
  -- (4)
  ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q) (s : Bool),
    ∃ (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (h : IsRot χ m s a), CpfCore χ m a h.inv hQ.Lev

/-- **Theorem 4.1** for the period map of Theorem 3.5. -/
theorem criterion_printed (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) :
    ∃! st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
      -- the period map exists
      (∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsPeriodMap cs χ st m R Ψ) ∧
      -- and Theorem 4.1 holds for the cone of each period map
      ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsPeriodMap cs χ st m R Ψ →
        -- the cone is `Ψ(C_1) \ {0}`, as in Definition 3.6
        SETCMP.KC cs χ st m Ψ.symm = vc cs '' (Ψ '' SETCMP.Cone1 cs χ st m) \ {0} ∧
        ∀ P₀ : MvPolynomial B ℂ, P₀.IsHomogeneous (m * χ.order + 2) → (∀ (w : W) z, eval (LINEZ.gC cs w z) P₀ = eval z P₀) → (∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < (eval z P₀).re) →
          (∃ Q : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) Q) → Parts cs χ st m Ψ := by
  obtain ⟨st, hst, hu⟩ := PeriodExistence.star_unique (cs := cs) hM χ
  refine ⟨st, ⟨hst, period_exists hM χ hm2 hst, fun R Ψ hΨ => ⟨(PeriodCone.period_cone χ hM hm2 hst hΨ.2.2.1).1, fun P₀ h1 h2 h3 h4 => ?_⟩⟩, fun st' h => hu st' h.1⟩
  obtain ⟨⟨a1, a2⟩, b, c, d⟩ := criterion_new hM χ hm2 hst (Φ' := Ψ.symm) hΨ.2.1 h1 h2 h3 h4
  exact ⟨⟨a1, fun P hP hp => ⟨KK hM χ hm2 hst hΨ.2.1, rfl, a2 P hP hp⟩⟩, b, c, d⟩

/-- Theorem 4.1 without the hypothesis that a good form exists (Theorem 5.1) -/
theorem criterion_all (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {R : Reg cs → Set ((B → ℂ) → ℂ)} {Ψ : VC cs ≃ₜ VC cs} (hΨ : IsPeriodMap cs χ st m R Ψ)
    {P₀ : MvPolynomial B ℂ} (h1 : P₀.IsHomogeneous (m * χ.order + 2)) (h2 : ∀ (w : W) z, eval (LINEZ.gC cs w z) P₀ = eval z P₀) (h3 : ∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < (eval z P₀).re) :
    Parts cs χ st m Ψ := by
  obtain ⟨st', ⟨h, -, k⟩, -⟩ := criterion_printed cs hM χ m hm2
  obtain rfl := (PeriodExistence.star_unique (cs := cs) hM χ).unique h hst
  obtain ⟨Q, hQ⟩ := Existence.exists_good cs hM χ m (by omega)
  exact (k R Ψ hΨ).2 P₀ h1 h2 h3 ⟨_, hQ⟩
end MilnorFibres.CriterionPrinted
end
#print axioms MilnorFibres.CriterionPrinted.criterion_printed
#print axioms MilnorFibres.CriterionPrinted.criterion_all
