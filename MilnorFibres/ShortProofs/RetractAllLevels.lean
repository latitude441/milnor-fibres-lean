/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.AllLevelsOddRetraction
public import MilnorFibres.ShortProofs.LevelOneTypes

@[expose] public section

/-!
# The retraction of Corollary 8.2 for every odd level `m ≥ 1`

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Corollary 8.2 (label cor:oddretract). It is printed for odd `m ≥ 3`.

WORDS. Let `m ≥ 1` be odd, let `W` be of type `A_n` (`n ≥ 1`), `B_n` (`n ≥ 2`), `D_n` (`n ≥ 4`), `H_3` or `I_2(k)` (`k ≥ 3`), with any two-colouring. Let `D = mh + 2` and `G = W × μ_D`. A good form of degree `D` exists.
For each good form `Q` and each of the two signs, on which `e^(2πi/D)` acts on `CPF^(m)(W)` as `R` or as `R⁻¹`, the fibre `{Q = 1}` contains a closed `G`-stable subset that is `G`-homeomorphic to `|CPF^(m)(W)|`,
and that is a strong deformation retract of `{Q = 1}` by a homotopy that commutes with `G`. So for `m = 1` the retraction holds in all ranks.

HAND PROOF. 1. The period theorem holds for every `m ≥ 1` (`K1.Z3Per.per_ex`). Let `Ψ` be the period map, `R` the real form and `K_per` the period cone.
2. By Theorem 8.1, which holds for each odd `m ≥ 1`, there is a homogeneous `W`-invariant polynomial `P` of degree `D` with `Re P > 0` on `Σ(W)` without `0` (`K1.LevelOneForms.form_ex`).
3. `K_per ⊆ Σ(W)` for every `m ≥ 1` (`K1.LevelOneForms.cone_sig`: the point is a limit of regular points at which all real flat functions are real), and `0 ∉ K_per`. So `Re P > 0` on `K_per`.
4. Theorem 4.1 (4) for every `m ≥ 1` (`LV1.PLF5.sdr_criterion`). Its proof is the printed one. It uses these facts at `m = 1`: the cones over the doubled complex are a complete fan (`LEVONE.kx_fan`), `Ψ` commutes with `G`,
and `Ψ(cos t z + sin t ζz) = e^(it/κ) Ψ(z)` on `C_1`, `0 ≤ t ≤ π/2`. In the printed proof of the last formula the points are in the cones `τ(A, A)`, and the pair `(A, A)` is linked for each `m ≥ 1`.

FIDELITY. `SdrAt cs χ m` is the predicate of the theorem `PLF5.unit_sdrodd`: existence of a good form, existence of the two actions, and for each good form, each sign and each action of this kind the closed equivariant copy
of the complex with the equivariant strong deformation retraction. The complex is that of the coloured almost positive roots, not that of the places. `retract_odd` has the types as `OddType` of the Gram matrix of the Coxeter matrix.
`retract_families` is the statement `PLF5.UNIT_SDRODD` with `3 ≤ m` left out. `CoxeterMatrix.I s` is the type `I_2(s + 2)`. No cited hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace LV1.RetractLevelOne
open F1 F16 F18 N3REC HXP3T95HT MILROT
open MvPolynomial (eval)
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- Corollary 8.2 for every odd `m ≥ 1`, one group of the types of Theorem 8.1. Words, hand proof and fidelity: the head of the file. -/
theorem retract_odd {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : Odd m) (hT : PLZ1S.OddType B (THMRED.gramOf M)) : PLF5.SdrAt cs χ m := by
  haveI : Nonempty B := hM.1
  have h1 : 1 ≤ m := hm.pos
  obtain ⟨st, hst, R, Φ', hP⟩ := K1.Z3Per.per_ex (m := m) hM χ h1
  obtain ⟨P, p1, p2, p3⟩ := K1.LevelOneForms.form_ex hM χ hm hT hP.real
  exact LV1.PLF5.sdr_criterion hM χ h1 hst hP.hol ⟨P, p1, p2, fun z hz => p3 z (K1.LevelOneForms.cone_sig hM χ h1 hst hP hz) hz.1⟩

theorem gram_coxD {n : ℕ} (hn : 4 ≤ n) : THMRED.gramOf (TYPED.coxD n) = fun i j => (CartanMatrix.D n i j : ℝ) := by
  funext i j
  exact (_root_.MILROT.gram_two i j).trans (SETCMP.gramD hn i j).symm

/-- **Corollary 8.2 for every odd `m ≥ 1`**: the five families, in the words of `PLF5.UNIT_SDRODD`. At `m = 1` it is the retraction at level one in all ranks. Hand proof and fidelity: the head of the file. -/
theorem retract_families : ∀ m : ℕ, Odd m →
    (∀ n : ℕ, 1 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs), PLF5.SdrAt cs χ m) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (χ : Bicolouring cs), PLF5.SdrAt cs χ m) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (TYPED.coxD n) W) (χ : Bicolouring cs), PLF5.SdrAt cs χ m) ∧
    (∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W) (χ : Bicolouring cs), PLF5.SdrAt cs χ m) ∧
    ∀ s : ℕ, 1 ≤ s → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W) (χ : Bicolouring cs), PLF5.SdrAt cs χ m := by
  intro m hm
  have hI : ∀ s : ℕ, 1 ≤ s → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W) (χ : Bicolouring cs), PLF5.SdrAt cs χ m :=
    fun s hs W _ _ cs χ => retract_odd (MILJOIN.ord_I hs cs χ).1 χ hm (.I2 s hs)
  refine ⟨fun n hn W _ _ cs χ => retract_odd (DICTA.path_irreducible (by omega)) χ hm (.A n hn), fun n hn W _ _ cs χ => ?_, fun n hn W _ _ cs χ => ?_, fun W _ _ cs χ => retract_odd _root_.irrH3x χ hm .H3, hI⟩
  · rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl : n = 2 := by omega
      have key : ∀ M : CoxeterMatrix (Fin 2), M = CoxeterMatrix.I 2 → ∀ (cs : CoxeterSystem M W) (χ : Bicolouring cs), PLF5.SdrAt cs χ m := by
        rintro _ rfl cs χ; exact hI 2 (by norm_num) W cs χ
      exact key _ PLF5.B2_I2 cs χ
    · exact retract_odd (MILJOIN.irr_B (by omega)) χ hm (.B n hn)
  · refine retract_odd (TYPED.irrD (by omega)) χ hm ?_
    rw [gram_coxD hn]; exact .D n hn
end LV1.RetractLevelOne
end
