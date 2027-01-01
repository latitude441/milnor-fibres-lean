/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.ExplicitSdr

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Corollary 8.2.

HAND PROOF

Corollary 8.2. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

By Proposition 3.7(3) the form $P_0$ of Theorem 8.1 has positive real part on $\Kper$, and good forms exist by Theorem 5.1. So Theorem 4.1(4) applies.

The Lean proof was not compared with this proof step by step.

FIDELITY STATEMENT

* `PLF5.unit_sdrodd` (Corollary 8.2). The theorem is for odd `m ≥ 3` and the types of Theorem 8.1. It says also that a good form and both actions of the rotation exist. The complex is the library model: its vertices are the coloured almost positive roots.
  AI reader verdict: SAME, Corollary 8.2: The same types and ranges, all two-colourings, odd m >= 3, each good form, both signs of the rotation, the closed copy and the equivariant strong deformation retraction; it also proves that good forms exist. The complex is given by labels (positive root, colour), and the paper defines it by places; this theorem does not state that the two are isomorphic. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

set_option maxHeartbeats 4000000

noncomputable section

namespace PLF5

open F1 F16 F18 N3REC HXP3T95HT MILROT

open MvPolynomial (eval)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- the statement for one group, one colouring and one level: good forms exist, both rotation actions exist, and for EACH good form `Q` and each of the two signs the
fibre `{Q = 1}` contains a `W × μ_D`-equivariant copy of the complex as a closed strong equivariant deformation retract -/
def SdrAt {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Prop :=
  (∃ Q : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) Q) ∧ (∀ s : Bool, ∃ a : MulAction (GG cs (m * χ.order + 2)) (VT χ m), IsRot χ m s a) ∧
  ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q) (s : Bool) (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (h : IsRot χ m s a),
    letI := a; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨h.inv⟩
    IsCopy (X := hQ.Lev) (fun (g : GG cs (m * χ.order + 2)) (t : R (Kx χ m)) => g • t)

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem rot_ex (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) (s : Bool) : ∃ a : MulAction (GG cs (m * χ.order + 2)) (VT χ m), IsRot χ m s a := by
  cases s with
  | false => exact ⟨_, vtA_rot hM χ hm2⟩
  | true => exact ⟨_, vtB_rot hM χ hm2⟩

/-- **the criterion**: one invariant form with positive real part on the period cone is enough -/
theorem sdr_criterion (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')
    (hpos : ∃ P₀ : MvPolynomial B ℂ, P₀.IsHomogeneous (m * χ.order + 2) ∧ (∀ (w : W) z, eval (LINEZ.gC cs w z) P₀ = eval z P₀) ∧ ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P₀).re) :
    SdrAt cs χ m := by
  obtain ⟨P₀, h1, h2, h3⟩ := hpos
  exact ⟨OddJoin.good_ex χ m hM (by omega), rot_ex hM χ hm2, fun Q hQ s a h => copy_all hM χ hm2 hst hH h1 h2 h3 Q hQ s a h⟩

/-- odd levels: positivity on the closed set `Σ(W)` is enough -/
theorem sdr_odd (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : Odd m) (hm2 : 2 ≤ m) (hPO : REDS.POSODDS.{0} (THMRED.gramOf M) m) : SdrAt cs χ m := by
  letI : Quiver.{0} B := ⟨fun _ _ => Empty⟩
  haveI : (i j : B) → Fintype (i ⟶ j) := fun _ _ => (inferInstance : Fintype Empty)
  obtain ⟨st, hst⟩ := ENDN.st_ex hM χ
  obtain ⟨Φ', hH, -, -, -, -, -, P, h1, h2, h3⟩ := SETCMP.pos_base cs hM χ m hm hm2 hPO st hst
  exact sdr_criterion hM χ hm2 hst hH ⟨P, h1, h2, h3⟩

end Gen

theorem B2_I2 : CoxeterMatrix.B 2 = CoxeterMatrix.I 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CoxeterMatrix.B, CoxeterMatrix.I]

def UNIT_SDRODD : Prop := ∀ m : ℕ, Odd m → 3 ≤ m →
  (∀ n : ℕ, 1 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs), SdrAt cs χ m) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (χ : Bicolouring cs), SdrAt cs χ m) ∧
  (∀ n : ℕ, 4 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (TYPED.coxD n) W) (χ : Bicolouring cs), SdrAt cs χ m) ∧
  (∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W) (χ : Bicolouring cs), SdrAt cs χ m) ∧
  ∀ s : ℕ, 1 ≤ s → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W) (χ : Bicolouring cs), SdrAt cs χ m

theorem unit_sdrodd : UNIT_SDRODD := by
  intro m hm hm3
  have hm2 : 2 ≤ m := by omega
  have hI : ∀ s : ℕ, 1 ≤ s → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W) (χ : Bicolouring cs), SdrAt cs χ m :=
    fun s hs W _ _ cs χ => sdr_odd (MILJOIN.ord_I hs cs χ).1 χ hm hm2 (ANPOS.levelone_I.{0} s hs m hm)
  refine ⟨fun n hn W _ _ cs χ => ?_, fun n hn W _ _ cs χ => ?_, fun n hn W _ _ cs χ => ?_, fun W _ _ cs χ => ?_, hI⟩
  · exact sdr_odd (DICTA.path_irreducible (by omega)) χ hm hm2 (ANPOS.levelone_A.{0} n hn m hm)
  · rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl : n = 2 := by omega
      have key : ∀ M : CoxeterMatrix (Fin 2), M = CoxeterMatrix.I 2 → ∀ (cs : CoxeterSystem M W) (χ : Bicolouring cs), SdrAt cs χ m := by
        rintro _ rfl cs χ; exact hI 2 (by norm_num) W cs χ
      exact key _ B2_I2 cs χ
    · exact sdr_odd (MILJOIN.irr_B (by omega)) χ hm hm2 (L101LB.levelone_B.{0} n h m hm)
  · have hM : F16.IsIrreducible (TYPED.coxD n) := TYPED.irrD (by omega)
    obtain ⟨st, hst⟩ := ENDN.st_ex hM χ
    obtain ⟨Φ', hH, -, -, P, h1, h2, -, h3, -⟩ := unitProof_ODDDN n hn W cs χ m hm hm2 st hst
    exact sdr_criterion hM χ hm2 hst hH ⟨P, h1, h2, h3⟩
  · exact sdr_odd irrH3x χ hm hm2 (DNPOS.posoddS_H3.{0} m hm)

end PLF5

end
