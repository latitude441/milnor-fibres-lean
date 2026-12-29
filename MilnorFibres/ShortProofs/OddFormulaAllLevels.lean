/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.LevelOneTypes

/-!
# The sentence after Theorem 8.1, for every odd level `m ≥ 1`

SOURCE. The paper on cluster parking complexes and Milnor fibres of reflection groups, the sentence after Theorem 8.1: "So for these groups and all odd `m` there is by Theorems 4.1(1) and 5.1 a good form `P` with `Re P > 0` on `𝒦`, and `x ↦ P(x)^{-1/D} x` is a `G`-homotopy equivalence `𝒦 → {P = 1}`."
"These groups" are the types of Theorem 8.1: `A_n`, `B_n`, `D_n`, `H_3`, `I_2(k)`. `MilnorFibres.OddFormula.odd_formula` has the sentence for odd `m ≥ 3`. This file has it for every odd `m ≥ 1`, so also for `m = 1`.

HAND PROOF. Let `m ≥ 1` be odd, `D = mh + 2`, `κ = D/2`, `ζ = e^{πi/D}`, and `G = W × μ_D`.
1. The period map `Ψ` of Theorem 3.5 exists for every `m ≥ 1` (`K1.Z3Per.thm_period`). Let `Ψ` be any period map, `C_1` the cone over the first copy of the complex in the fan, and `𝒦 = Ψ(C_1) \ {0}`.
2. Theorem 8.1 gives a homogeneous `W`-invariant polynomial `P_0` of degree `D` with `Re P_0(x) > 0` for all `x ≠ 0` in `Σ(W)` (`PLZ1S.pos_sig`; its hypothesis is the positivity for the type, which is proved for every odd `m`). The period cone is contained in `Σ(W)` (`K1.LevelOneForms.cone_sig`): the regular points of `𝒦` are dense in it,
all real flat functions are real at them, and `Σ(W)` is closed. As `0` is not in `𝒦`, `Re P_0 > 0` on `𝒦`.
3. A good form `Q` of degree `D` exists for every `m ≥ 1` (Theorem 5.1, `OddJoin.good_ex`). For all but finitely many `t` the form `P_0 + tQ` is good. The points of norm 1 in `𝒦` are a compact set and `𝒦` is stable under positive scaling, so `Re(P_0 + tQ) > 0` on `𝒦` for small `t` (`LEVONE.good_near`). This gives `P`.
4. Let `P` be any good form with `Re P > 0` on `𝒦`, and `U = {Re P > 0}`. The fan is complete. Keep the coordinates of a point in the first copy and drop those in the second copy. Through `Ψ` this gives a continuous `G`-map `ϱ` of `V_ℂ` to `𝒦 ∪ {0}` that is the identity on `𝒦`, and `ϱ(x) = 0` only for `x` in `ζ𝒦 ∪ {0}`.
As `P(ζx) = -P(x)`, no such point is in `U`. So `ϱ` is a `G`-retraction of `U` onto `𝒦`.
5. Let `H` be a subgroup of `G` and `s` the dimension of its fixed space in `V_ℂ`. For `s = 0` the fixed sets of `𝒦` and of `{P = 1}` are empty. For `s ≥ 1` both have the homotopy type of a wedge of `(D-1)^s` spheres of dimension `s - 1`: for `𝒦` by the theorem on the fixed complexes, which holds for every `m ≥ 1`, and for `{P = 1}` by the theorem
on the levels of a form whose only critical point is `0`. The map `λ : U → {P = 1}`, `λ(x) = P(x)^{-1/D} x`, is a `G`-homotopy equivalence with the inclusion as inverse. So the map `𝒦 → {P = 1}`, `x ↦ P(x)^{-1/D} x`, has on each fixed set a left inverse up to homotopy, and a map with a left inverse between two such wedges is a homotopy equivalence
(homology and the theorem of Whitehead for `s ≥ 3`, finitely generated free groups are Hopfian for `s = 2`, a count of points for `s = 1`). By the equivariant theorem of Whitehead the map is a `G`-homotopy equivalence (`LEVONE.red_all_free`).
6. The types. `A_n`, `n ≥ 1`; `B_n`, `n ≥ 3`; `D_n`, `n ≥ 4`; `H_3`; `I_2(k)`, `k ≥ 3`: the positivity is `ANPOS.levelone_A`, `L101LB.levelone_B`, `DNPOS.dnpos`, `DNPOS.posoddS_H3`, `ANPOS.levelone_I`. The matrix of `B_2` is that of `I_2(4)`.
At `m = 1` no step needs another argument.

FIDELITY. `odd_formula_all` is for every odd `m`; `level_one_formula` is its case `m = 1`. The types are given by their Coxeter matrices with the standard nodes: `A_n`, `n ≥ 1`; `B_n`, `n ≥ 2`; `D_n`, `n ≥ 4`; `H_3`; `I_2(k)`, `k ≥ 3`, where `CoxeterMatrix.I s` has `k = s + 2`. `W` is any finite group with such a Coxeter system, and `χ` is any two-colouring. The degree is
`D = m * χ.order + 2`, and `χ.order` is the Coxeter number. `Formula cs χ m` says: the involution `i ↦ i*` (`st`) exists and is unique; a period map exists; and for each period map `Ψ` there is a `G`-stable set `K` that is `Ψ(C_1)` without `0` (the period cone of Definition 3.6), on which the sentence holds: a good form `P` of degree `D` with `Re P > 0` on `K` exists,
and for each such `P` there is a continuous map `f : K → {P = 1}` with `f(x) = P(x)^(-1/D) x` that is a `G`-homotopy equivalence (`IsGHE`: `f` commutes with `G` and has an inverse up to homotopies through `G`-maps). The power is the principal one, and `Re P > 0`. `IsGood cs D P` is the definition of a good form: homogeneous of degree `D`, `W`-invariant, `0` the only critical point.
`IsPeriodMap` has the clauses (1), (2), (3) of Theorem 3.5 and the two properties `IsHolForm` and `IsPR` of `Ψ⁻¹` from the appendix. It is the definition of `MilnorFibres.PeriodStages`, word for word.
Stronger than the print: the equivalence holds for each good `P` with `Re P > 0` on `𝒦`, and for each period map. Not stated here: Theorem 8.1 itself, which is `K1.LevelOneForms.form_ex` for every odd `m ≥ 1`. No hypothesis is added, and no published theorem is assumed.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.OddFormulaAllLevels

section Def
open Topology Filter Set F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open ORTHM (IsFramem)
open Z3Flat Z3Per
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

/-- `Ψ` is a period map of level `m` with the real structure `R`: the clauses (1), (2), (3) of Theorem 3.5, and the properties `IsHolForm` and `IsPR` of `Ψ⁻¹` from the appendix. The text is that of `MilnorFibres.PeriodStages.IsPeriodMap`. -/
def IsPeriodMap (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs) : Prop :=
    IsRl cs χ m R ∧ EXTENDM.IsHolForm cs χ st m Ψ.symm ∧ IsPR cs χ st m R Ψ.symm ∧
      (Ψ (toVC cs 0) = toVC cs 0 ∧ Ψ '' Ch cs = Ch cs ∧ (∀ (w : W) z, Ψ (w • z) = w • Ψ z) ∧ (∀ z, Ψ (cj cs z) = cj cs (Ψ z)) ∧
        (∀ z, Ψ (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) z) = zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (Ψ z)) ∧
        ∀ r : ℝ, 0 < r → ∀ z, Ψ ((r ^ (((m : ℝ) * χ.order + 2) / 2)) • z) = r • Ψ z) ∧
      (∀ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → (∀ z ∈ C1o cs χ m A, Ψ z ∈ Reg cs) ∧
        ∃ (a : B ≃ A) (O : Set (B → ℂ)) (u : (B → ℂ) → B → ℂ), IsOpen O ∧ (∀ z ∈ C1o cs χ m A, vc cs (Ψ z) ∈ O) ∧ (∀ z ∈ O, ∃ e : Reg cs, vc cs e.1 = z) ∧
          (∀ e : Reg cs, vc cs e.1 ∈ O → IsFramem cs χ m u e ∧ (∀ i, (fun z => u z i) ∈ R e) ∧ ∀ f ∈ R e, ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * u z i) ∧
          ∀ ψ : Cl → ℝ, (∀ a ∈ A, 0 < ψ a) → ∀ i, u (vc cs (Ψ (toVC cs (∑ a ∈ A, ψ a • rv χ m false a)))) i = ψ (a i).1) ∧
      ∀ e : Reg cs, (∀ f ∈ R e, (f (vc cs e.1)).im = 0) → e.1 ∈ Ψ '' SETCMP.Cone1 cs χ st m

theorem period_exists {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) :
    ∃ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
      ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsPeriodMap cs χ st m R Ψ := by
  obtain ⟨st, hst, R, Ψ, h1, h2, h3⟩ := K1.Z3Per.thm_period (m := m) hM χ hm
  exact ⟨st, hst, R, Ψ, h1, h2.hol, h2, h3⟩
end Def

section Main
open F1 F16 F18 F74 CLCHART CLHALF CLFOLDOPP
open FUSSPL MILROT
open Z3Flat (Sig IsRl)
open MvPolynomial (eval)
open scoped RealInnerProductSpace
open SETCMP (IsGram poly_ex act_ex TC TC_vc Tr gramD)
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- **the sentence after Theorem 8.1 for one system and one level**: a period map exists, and for each period map `Ψ`, with the period cone `𝒦 = Ψ(C_1) \ {0}`, there is a good form `P` with `Re P > 0` on `𝒦`, and for each such `P` the map
`x ↦ P(x)^(-1/D) x` is a `G`-homotopy equivalence `𝒦 → {P = 1}`, with `D = mh + 2` and `G = W × μ_D` -/
def Formula (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Prop :=
  ∃! st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    (∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsPeriodMap cs χ st m R Ψ) ∧
    ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsPeriodMap cs χ st m R Ψ →
      ∃ K : SubMulAction (GG cs (m * χ.order + 2)) (B → ℂ), (K : Set (B → ℂ)) = vc cs '' (Ψ '' SETCMP.Cone1 cs χ st m) \ {0} ∧
        (∃ P : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) P ∧ ∀ z ∈ K, 0 < (eval z P).re) ∧
        ∀ (P : MvPolynomial B ℂ) (hP : IsGood cs (m * χ.order + 2) P), (∀ z ∈ K, 0 < (eval z P).re) →
          ∃ f : C(K, hP.Lev), (∀ x, (f x : B → ℂ) = (eval (x : B → ℂ) P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • (x : B → ℂ)) ∧ IsGHE (GG cs (m * χ.order + 2)) f

theorem of_pos {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
    (hPO : REDS.POSODDS.{0} (THMRED.gramOf M) m) : Formula cs χ m := by
  haveI : Nonempty B := hM.1
  obtain ⟨st, hst, hex⟩ := period_exists (cs := cs) hM χ hm
  refine ⟨st, ⟨hst, hex, fun R Ψ hΨ => ?_⟩, fun st' h => funext fun i => ?_⟩
  swap
  · have h1 := (h.1 i).symm.trans (hst i)
    exact Finsupp.single_left_injective (one_ne_zero (α := ℝ)) (neg_injective h1)
  have hP := hΨ.2.2.1
  have hH := hP.hol
  -- the inverse of the period map in the coordinates of the simple roots
  have hE : LEVONE.IsEqv χ m (Ps Ψ.symm) := ⟨fun w z => Ps_W χ hH w z, fun z => Ps_eta χ hH z⟩
  have hK : ∀ z, z ∈ LEVONE.KP hM χ hm hE ↔ z ∈ SETCMP.KC cs χ st m Ψ.symm := fun z => by
    rw [mem_KC χ hH z]
    exact and_congr Iff.rfl (K1.LevelOneForms.cone_both hM χ hm hst _)
  have hcone : ((LEVONE.KP hM χ hm hE : SubMulAction (GG cs (m * χ.order + 2)) (B → ℂ)) : Set (B → ℂ)) = vc cs '' (Ψ '' SETCMP.Cone1 cs χ st m) \ {0} := by
    ext z
    refine (hK z).trans ⟨?_, ?_⟩
    · rintro ⟨h0, e, he, rfl⟩
      exact ⟨⟨e, ⟨Ψ.symm e, he, Ψ.apply_symm_apply e⟩, rfl⟩, h0⟩
    · rintro ⟨⟨e, ⟨e', he', rfl⟩, rfl⟩, h0⟩
      exact ⟨h0, Ψ e', by change Ψ.symm (Ψ e') ∈ SETCMP.Cone1 cs χ st m; rw [Homeomorph.symm_apply_apply]; exact he', rfl⟩
  have hrad : LEVONE.IsRad (Ps Ψ.symm) := fun t ht z => by
    refine ⟨_, Real.rpow_pos_of_pos ht (((m : ℝ) * χ.order + 2) / 2), (Ps Ψ.symm).symm.injective ?_⟩
    rw [Homeomorph.symm_apply_apply, K1.LevelOneForms.Ps_scale hM χ hm hst hH ht, Homeomorph.symm_apply_apply]
  refine ⟨LEVONE.KP hM χ hm hE, hcone, ?_, fun P hP' hp => ?_⟩
  · -- Theorem 8.1 on `Σ(W)`, which contains the period cone
    obtain ⟨a, Φ, hR⟩ := MILROT.model_ex cs hM
    have hG : IsGram M a := fun i j => (hR.gram i j).trans (MILROT.gram_two i j)
    have hs := hR.simple
    have hPO' : REDS.POSODDS.{0} (fun i j => ⟪a i, a j⟫) m := by
      have : (fun i j => ⟪a i, a j⟫) = THMRED.gramOf M := funext fun i => funext fun j => hR.gram i j
      rw [this]; exact hPO
    obtain ⟨f, hf, hfW, hfp⟩ := PLZ1S.pos_sig hM hm hΨ.1 hG hR.root hs hR.irred hPO'
    obtain ⟨P₀, hP₀, hPf⟩ := poly_ex hf a
    obtain ⟨Q, hQ⟩ := OddJoin.good_ex (cs := cs) χ m hM hm
    refine LEVONE.good_near hM χ hm hE hrad (by omega) ⟨hP₀, fun w z => ?_⟩ hQ fun z hz => ?_
    · obtain ⟨v, rfl⟩ := LINEZ.vc_surj cs z
      obtain ⟨g, hg, h⟩ := act_ex (cs := cs) hG hR.root hs w
      rw [LINEZ.gC_vc', hPf, hPf, TC_vc, TC_vc, ← hfW g hg (Tr a v.1, Tr a v.2)]
      simp only [h]; rfl
    · rw [hPf]
      exact hfp z (K1.LevelOneForms.cone_sig hM χ hm hst hP ((hK z).1 hz)) hz.1
  · obtain ⟨f, h1, h2⟩ := LEVONE.red_all_free hM χ hm hE hP' hp
    exact ⟨f, fun x => h1 x, h2⟩

theorem posD (n : ℕ) (hn : 4 ≤ n) (m : ℕ) (hm : Odd m) : REDS.POSODDS.{0} (THMRED.gramOf (TYPED.coxD n)) m := by
  haveI : Fact (4 ≤ n) := ⟨hn⟩
  have h : (fun i j : Fin n => (CartanMatrix.D n i j : ℝ)) = THMRED.gramOf (TYPED.coxD n) := funext fun i => funext fun j => (gramD hn i j).trans (MILROT.gram_two i j).symm
  rw [← h]; exact DNPOS.dnpos n m hm

theorem B2_I2 : CoxeterMatrix.B 2 = CoxeterMatrix.I 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **The sentence after Theorem 8.1, for every odd `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem odd_formula_all : ∀ m : ℕ, Odd m →
    (∀ n : ℕ, 1 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs), Formula cs χ m) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (χ : Bicolouring cs), Formula cs χ m) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (TYPED.coxD n) W) (χ : Bicolouring cs), Formula cs χ m) ∧
    (∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W) (χ : Bicolouring cs), Formula cs χ m) ∧
    ∀ s : ℕ, 1 ≤ s → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W) (χ : Bicolouring cs), Formula cs χ m := by
  intro m hm
  have hm1 : 1 ≤ m := hm.pos
  have hI : ∀ s : ℕ, 1 ≤ s → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W) (χ : Bicolouring cs), Formula cs χ m :=
    fun s hs W _ _ cs χ => of_pos (MILJOIN.ord_I hs cs χ).1 χ hm1 (ANPOS.levelone_I.{0} s hs m hm)
  refine ⟨fun n hn W _ _ cs χ => of_pos (DICTA.path_irreducible (by omega)) χ hm1 (ANPOS.levelone_A.{0} n hn m hm), fun n hn W _ _ cs χ => ?_, fun n hn W _ _ cs χ => ?_,
    fun W _ _ cs χ => of_pos irrH3x χ hm1 (DNPOS.posoddS_H3.{0} m hm), hI⟩
  · rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl : n = 2 := by omega
      have key : ∀ M : CoxeterMatrix (Fin 2), M = CoxeterMatrix.I 2 → ∀ (cs : CoxeterSystem M W) (χ : Bicolouring cs), Formula cs χ m := by
        rintro _ rfl cs χ; exact hI 2 (by norm_num) W cs χ
      exact key _ B2_I2 cs χ
    · exact of_pos (MILJOIN.irr_B (by omega)) χ hm1 (L101LB.levelone_B.{0} n h m hm)
  · exact of_pos (TYPED.irrD (by omega)) χ hm1 (posD n hn m hm)

/-- **The sentence after Theorem 8.1 at the level `m = 1`.** -/
theorem level_one_formula :
    (∀ n : ℕ, 1 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs), Formula cs χ 1) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (χ : Bicolouring cs), Formula cs χ 1) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (TYPED.coxD n) W) (χ : Bicolouring cs), Formula cs χ 1) ∧
    (∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W) (χ : Bicolouring cs), Formula cs χ 1) ∧
    ∀ s : ℕ, 1 ≤ s → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W) (χ : Bicolouring cs), Formula cs χ 1 :=
  odd_formula_all 1 odd_one
end Main
end MilnorFibres.OddFormulaAllLevels
end
#print axioms MilnorFibres.OddFormulaAllLevels.odd_formula_all
#print axioms MilnorFibres.OddFormulaAllLevels.level_one_formula
