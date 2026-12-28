/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.CriterionPrinted
import Library.MilnorSteps.OddRetraction
import Library.MilnorSteps.OddPositiveSigma

/-!
# The text after Theorem 8.1: a formula for the equivalence at odd levels

PRINTED TEXT (after Theorem 8.1): "So for these groups and odd `m ≥ 3` there is by Theorems 4.1(1) and 5.1 a good form `P` with `Re P > 0` on `𝒦`, and `x ↦ P(x)^{-1/D} x` is a `G`-homotopy equivalence `𝒦 → {P = 1}`."

HAND PROOF. Theorem 8.1 gives an invariant form `P_0` of degree `D` with `Re P_0 > 0` on `Σ(W) \ {0}`. By Proposition 3.7(3) the period cone `𝒦` is in `Σ(W)`, and it does not contain `0`. So `Re P_0 > 0` on `𝒦`. A good form exists by Theorem 5.1. Theorem 4.1 gives the claim.

FIDELITY. The types are given by their Coxeter matrices (`A_n`, `n ≥ 1`; `B_n`, `n ≥ 2`; `D_n`, `n ≥ 4`; `H_3`; `I_2(k)`, `k ≥ 3`, where `CoxeterMatrix.I s` has `k = s + 2`), with any two-colouring. `𝒦` is the cone of each period map of Theorem 3.5 (`IsPeriodMap`), and `Parts` are the four parts of Theorem 4.1 for it; part (1) is the printed sentence. No cited theorem.

Reader verdicts:
- `odd_formula`: STRONGER, the text after Theorem 8.1: All printed types, every colouring, odd m >= 3: a good positive P and the explicit equivalence, and also the parts (2) to (4) of Theorem 4.1. Theorem 8.1 itself (positivity on Sigma) is not stated.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.OddFormula
open F1 F16 F18 F74 CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL MILROT MilnorFibres.PeriodStages MilnorFibres.CriterionPrinted
open Z3Flat (Sig IsRl)
open MvPolynomial (eval)
open scoped RealInnerProductSpace
open SETCMP (IsGram poly_ex act_ex TC TC_vc Tr gramD)
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- there is a period map, and for the cone of each period map the four parts of Theorem 4.1 hold -/
def Formula {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Prop :=
  ∃! st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    (∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsPeriodMap cs χ st m R Ψ) ∧
    ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsPeriodMap cs χ st m R Ψ → Parts cs χ st m Ψ

theorem of_pos {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)
    (hPO : REDS.POSODDS.{0} (THMRED.gramOf M) m) : Formula cs χ m := by
  haveI : Nonempty B := hM.1
  obtain ⟨st, ⟨hst, hex, -⟩, hu⟩ := criterion_printed cs hM χ m hm2
  have hst' := (PeriodExistence.star_unique (cs := cs) hM χ)
  refine ⟨st, ⟨hst, hex, fun R Ψ hΨ => ?_⟩, fun st' h => hst'.unique h.1 hst⟩
  obtain ⟨a, Φ, hR⟩ := MILROT.model_ex cs hM
  have hG : IsGram M a := fun i j => (hR.gram i j).trans (MILROT.gram_two i j)
  have hs := hR.simple
  have hPO' : REDS.POSODDS.{0} (fun i j => ⟪a i, a j⟫) m := by
    have : (fun i j => ⟪a i, a j⟫) = THMRED.gramOf M := funext fun i => funext fun j => hR.gram i j
    rw [this]; exact hPO
  obtain ⟨f, hf, hfW, hfp⟩ := PLZ1S.pos_sig hM (by omega : 1 ≤ m) hΨ.1 hG hR.root hs hR.irred hPO'
  obtain ⟨P, hP, hPf⟩ := poly_ex hf a
  refine criterion_all cs hM χ m hm2 hst hΨ hP (fun w z => ?_) fun z hz => ?_
  · obtain ⟨v, rfl⟩ := LINEZ.vc_surj cs z
    obtain ⟨g, hg, h⟩ := act_ex (cs := cs) hG hR.root hs w
    rw [LINEZ.gC_vc', hPf, hPf, TC_vc, TC_vc, ← hfW g hg (Tr a v.1, Tr a v.2)]
    simp only [h]; rfl
  · rw [hPf]
    exact hfp z (PeriodCone.cone_sig hM χ hm2 hst hΨ.2.2.1 hz) hz.1

theorem posD (n : ℕ) (hn : 4 ≤ n) (m : ℕ) (hm : Odd m) : REDS.POSODDS.{0} (THMRED.gramOf (TYPED.coxD n)) m := by
  haveI : Fact (4 ≤ n) := ⟨hn⟩
  have h : (fun i j : Fin n => (CartanMatrix.D n i j : ℝ)) = THMRED.gramOf (TYPED.coxD n) := funext fun i => funext fun j => (gramD hn i j).trans (MILROT.gram_two i j).symm
  rw [← h]; exact DNPOS.dnpos n m hm

/-- **The text after Theorem 8.1.** Hand proof and fidelity: the head of the file. -/
theorem odd_formula : ∀ m : ℕ, Odd m → 3 ≤ m →
    (∀ n : ℕ, 1 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs), Formula cs χ m) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (χ : Bicolouring cs), Formula cs χ m) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (TYPED.coxD n) W) (χ : Bicolouring cs), Formula cs χ m) ∧
    (∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W) (χ : Bicolouring cs), Formula cs χ m) ∧
    ∀ s : ℕ, 1 ≤ s → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W) (χ : Bicolouring cs), Formula cs χ m := by
  intro m hm hm3
  have hm2 : 2 ≤ m := by omega
  have hI : ∀ s : ℕ, 1 ≤ s → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W) (χ : Bicolouring cs), Formula cs χ m :=
    fun s hs W _ _ cs χ => of_pos (MILJOIN.ord_I hs cs χ).1 χ hm2 (ANPOS.levelone_I.{0} s hs m hm)
  refine ⟨fun n hn W _ _ cs χ => of_pos (DICTA.path_irreducible (by omega)) χ hm2 (ANPOS.levelone_A.{0} n hn m hm), fun n hn W _ _ cs χ => ?_, fun n hn W _ _ cs χ => ?_,
    fun W _ _ cs χ => of_pos irrH3x χ hm2 (DNPOS.posoddS_H3.{0} m hm), hI⟩
  · rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl : n = 2 := by omega
      have key : ∀ M : CoxeterMatrix (Fin 2), M = CoxeterMatrix.I 2 → ∀ (cs : CoxeterSystem M W) (χ : Bicolouring cs), Formula cs χ m := by
        rintro _ rfl cs χ; exact hI 2 (by norm_num) W cs χ
      exact key _ PLF5.B2_I2 cs χ
    · exact of_pos (MILJOIN.irr_B (by omega)) χ hm2 (L101LB.levelone_B.{0} n h m hm)
  · exact of_pos (TYPED.irrD (by omega)) χ hm2 (posD n hn m hm)
end MilnorFibres.OddFormula
end
#print axioms MilnorFibres.OddFormula.odd_formula
