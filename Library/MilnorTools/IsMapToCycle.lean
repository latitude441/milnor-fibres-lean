/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OddeqLow
public import Library.MilnorTools.OvNegSimple
public import Mathlib
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step49.MainOpt
public import Library.ParkingComplex.Step28.SwapXOpt
public import Library.ParkingComplex.Step39.SxSign
public import Library.MilnorTools.VertexConeSums
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step49.Main
public import Library.MilnorTools.FacePointsNotOpposite
public import Library.MilnorTools.WeightImageEqIffCosetEq
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.LevNegWhite
public import Library.ParkingComplex.Step62.Main
public import Library.ParkingComplex.Step44.Main
public import Library.MilnorTools.EqOfPairings
public import Library.MilnorTools.WindowMatrixEqShear
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step47.MainOpt
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step20.Glue
public import Library.ParkingComplex.Step18.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step18.OptApi
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step50.Faith
public import Library.ParkingComplex.Step50.Schur
public import Library.ParkingComplex.Step50.LemmaD
public import Library.ParkingComplex.Step59.Basic
public import Library.ParkingComplex.Step22.Basic
public import Library.ParkingComplex.Step13.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step16.CpfApi
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.ParkingComplex.Step19.Main
public import Library.ParkingComplex.Step19.Glue
public import Library.ParkingComplex.Step19.TProd
public import Library.MilnorTools.MemFix
public import Library.ParkingComplex.Step20.VecApi
public import Library.ParkingComplex.Step62.Exch
public import Library.MilnorTools.EqZeroOfNegEq
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.CosNonnegOfNeOne
public import Library.ParkingComplex.Step13.Para
public import Library.MilnorTools.TauImageLabels
public import Library.MilnorTools.ParSuccNe
public import Library.MilnorTools.AbsSinAddPi
public import Library.MilnorTools.SegSwapE
public import Mathlib.Analysis.Convex.KreinMilman
public import Library.MilnorTools.ShellingOrder
public import Library.MilnorTools.FormSimpleEmbPos
public import Library.MilnorTools.MapMemFacesPush
public import Library.ParkingComplex.Step74.Main
public import Library.ParkingComplex.Step39.Shared
public import Library.ParkingComplex.Step73.Main
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Module.Submodule.Union
public import Library.MilnorTools.TEEqNegSimpleRoot
public import Library.MilnorTools.ImageEraseOfInjOn
public import Library.MilnorTools.BasisFromLinkCycles
public import Library.MilnorTools.ZeroPairingForCompat
public import Library.MilnorTools.UniqueClusterOfCardEq
public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.FactorOfSplitQuotient
public import Library.MilnorTools.ValLeftSub
public import Library.MilnorTools.ReflApply
public import Library.ParkingComplex.Step25.TVGraph
public import Library.MilnorTools.TriangularOfRegions
public import Library.MilnorTools.RestrictedFlatSetEq
public import Library.MilnorTools.RootPositiveOrNegative
public import Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.CardWXNeZero
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.AlternatingWordTwoMulSucc
public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.ParkingComplex.Step48.Ncc
public import Library.ParkingComplex.Step48.RlApi
public import Library.ParkingComplex.Step48.RootApi
public import Library.MilnorTools.FacesInOppositeFrame
public import Library.ParkingComplex.Step60.Rot
public import Library.ParkingComplex.Step61.RankApi
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.Tactic

@[expose] public section

/-!
# The opposition involution: it is trivial for E₇, E₈, F₄, H₄ and moves two nodes for E₆

HAND PROOF. `w₀` is the longest element, `ι` the involution of the nodes with `w₀ α_j = -α_(ι j)`, and `opp0 = -w₀`.
(1) `opp_inv`, `opp_M`: `ι² = 1` and `ι` keeps the Coxeter matrix. `opp0_exp`, `opp0_coef`: `-w₀ (∑ v_i α_i) = ∑ v_i α_(ι i)`, so the coefficient of `-w₀ v` at `ι j` is `v_j`. If `ι` is the identity, then `-w₀ = 1`, and the inequality in `EveryPointOne` is an equality (`triv_of`, `opptriv_of`).
(2) `char_opp`: a homomorphism `W → {1, -1}` has the same value at `s_j` and at `s_(ι j) = w₀ s_j w₀`, because the target is commutative.
(3) `aut_E7`, `aut_E8`, `triv_E7`, `triv_E8`, `triv_H4`: the only map of the nodes that keeps the listed entries of the Coxeter matrix is the identity. The kernel checks this by a finite search over the nodes; there is no further argument. So `ι = 1`. For `F₄` (`triv_F4`) the diagram has a symmetry of order two; it is excluded by (2) with
the character that is `-1` on the first two nodes and `1` on the others.
(4) `int_act`, `int_opp`: assume that all `2(α_i, α_j)` are integers and that all `2(α_i, v)` are integers. By induction on a word for `g ∈ W`, with `s_i x = x - 2(α_i, x) α_i`, the coefficients of `g v - v` are integers. For `g = w₀` this gives `v_(ι j) + v_j ∈ ℤ`.
(5) `opp_E6`: for `E₆` take `v = (4/3, 1, 5/3, 2, 4/3, 2/3)`; then `2(α_i, v)` is `1` for the first node and `0` for the others, by computation. If `ι` fixed the first node, then `8/3` would be an integer; if it fixed the third node, then `10/3` would be. So `ι` moves both.

FIDELITY. This is a support file. It proves no printed result. `CMFORM` is only the definition of a printed sentence, as its own comment says: the product of the commuting reflections of a set of nodes of one colour has square `1` and acts by `x ↦ x - ∑ 2(α_i, x) α_i`; the roots have norm one there.
-/

namespace REM5

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

open F16 F16.CoxeterMatrix

/-- (Section 2, the display before "Labels") For a set `N` of nodes inside one class the product `c_N` of the `s_i`, `i ∈ N`, has square `1`, and
`c_N x = x - ∑_{i ∈ N} ⟨x, α_i^∨⟩ α_i`; the roots have norm one here, so `⟨x, α_i^∨⟩ = 2 (α_i, x)`. -/
def CMFORM : Prop :=
  ∀ (B W : Type) (M : CoxeterMatrix B) [Group W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (N : Finset B)
    (_ : ∀ i ∈ N, χ.colour i = e) (hc : (N : Set B).Pairwise (Function.onFun Commute cs.simple)),
    N.noncommProd cs.simple hc * N.noncommProd cs.simple hc = 1 ∧
      ∀ x : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (N.noncommProd cs.simple hc) x =
        x - ∑ i ∈ N, (2 * geometricForm M (simpleRoot i) x) • simpleRoot i

end REM5

namespace HXREM5

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

open F16 F16.CoxeterMatrix

/-- helper, all roots of norm one: every point of the open chamber satisfies the hypothesis of Theorem 4.27 for the class of `F` -/
def EveryPointOne {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl)
    (ω : B → (B →₀ ℝ)) : Prop :=
  ∀ ξ : B →₀ ℝ, (∀ i, 0 < geometricForm M (simpleRoot i) ξ) →
    ∀ j, χ.colour j = P5P63.jcol F → geometricForm M ξ (ω j) ≤ geometricForm M (P5T427.opp0 cs ξ) (ω j)

/-- helper, all roots of norm one: `-w_0 = 1`, and every point of the open chamber satisfies the hypothesis, for both classes -/
def OppTrivialOne {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W), (∀ ξ, P5T427.opp0 cs ξ = ξ) ∧
    ∀ (χ : Bicolouring cs) (F : Refl) (ω : B → (B →₀ ℝ)), P5FANO.IsFundW M ω → EveryPointOne χ F ω

end HXREM5

namespace HXREM5

open F16 EarLimit REM5

instance (e f : ℕ × ℕ) : Decidable (Cross e f) := by unfold Cross; infer_instance

end HXREM5

namespace HXREM5

open F16 REM5 EarLimit

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

instance (e f : ℕ × ℕ) : Decidable (Cross e f) := by unfold Cross; infer_instance

end HXREM5

namespace HXREM5

open F16 REM5 F16.CoxeterMatrix

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "ι" => F16.opp cs Set.univ

theorem opp_inv (j : B) : ι (ι j) = j := (F9.opp_univ_involutive cs).1 j

theorem opp_M (i j : B) : M (ι i) (ι j) = M i j := (F9.opp_univ_involutive cs).2 i j

theorem opp0_exp (v : B →₀ ℝ) : P5T427.opp0 cs v = ∑ i, v i • simpleRoot (ι i) := by
  have h : v = ∑ i, v i • (simpleRoot i : B →₀ ℝ) := by
    ext k; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
    · simp [simpleRoot]
    · intro b _ hb; simp [simpleRoot, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs : ∀ i, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) = -simpleRoot (ι i) := fun i => by
    have := HXP5T427Aux.opp0_simple (cs := cs) i
    unfold P5T427.opp0 at this; rw [← this, neg_neg]
  unfold P5T427.opp0
  conv_lhs => rw [h]
  rw [map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hs, smul_neg, neg_neg]

theorem opp0_coef (v : B →₀ ℝ) (j : B) : P5T427.opp0 cs v (ι j) = v j := by
  rw [opp0_exp, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp [simpleRoot]
  · intro b _ hb
    have : ι b ≠ ι j := fun h => hb (by rw [← opp_inv cs b, h, opp_inv])
    simp [simpleRoot, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem triv_of (h : ∀ j, ι j = j) (ξ : B →₀ ℝ) : P5T427.opp0 cs ξ = ξ := by
  ext k; have := opp0_coef cs ξ k; rwa [h] at this

theorem opptriv_of (M : CoxeterMatrix B) (h : ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (j : B), F16.opp cs Set.univ j = j) : OppTrivialOne M := by
  intro W _ _ cs
  exact ⟨triv_of cs (h W cs), fun χ F ω _ ξ _ j _ => by rw [triv_of cs (h W cs)]⟩

/-- a character of `W` has the same value at `s_j` and at `s_ι(j)` -/
theorem char_opp (f : B → ℤˣ) (hf : ∀ i j, (f i * f j) ^ M i j = 1) (j : B) : f (ι j) = f j := by
  have h : longest cs Set.univ * cs.simple j * longest cs Set.univ = cs.simple (ι j) := (F9.Glue.opp_univ_spec cs).2.1 j
  let φ := cs.lift ⟨f, hf⟩
  have hφ : ∀ i, φ (cs.simple i) = f i := cs.lift_apply_simple hf
  have h2 := congrArg φ h
  rw [map_mul, map_mul, hφ] at h2
  rw [hφ] at h2
  rw [← h2, mul_comm (φ _) (f j), mul_assoc, Int.units_mul_self, mul_one]

/-- for a simply laced form: `v - w v` has integer coefficients when `v` has integer pairings -/
theorem int_act (hM : ∀ i j, ∃ z : ℤ, 2 * geometricForm M (simpleRoot i) (simpleRoot j) = z) (v : B →₀ ℝ)
    (hv : ∀ i, ∃ z : ℤ, 2 * geometricForm M (simpleRoot i) v = z) (g : W) :
    (∀ i, ∃ z : ℤ, 2 * geometricForm M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs g v) = z) ∧
      ∀ k, ∃ z : ℤ, (CoxeterSystem.geometricRepresentation cs g v - v) k = z := by
  refine cs.simple_induction_left (p := fun g => (∀ i, ∃ z : ℤ, 2 * geometricForm M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs g v) = z) ∧
      ∀ k, ∃ z : ℤ, (CoxeterSystem.geometricRepresentation cs g v - v) k = z) g ?_ ?_
  · rw [Glue.geometricRepresentation_one_apply]
    exact ⟨hv, fun k => ⟨0, by simp⟩⟩
  · rintro g i ⟨h1, h2⟩
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_simple_apply]
    obtain ⟨z, hz⟩ := h1 i
    constructor
    · intro j
      obtain ⟨a, ha⟩ := h1 j
      obtain ⟨b, hb⟩ := hM j i
      refine ⟨a - z * b, ?_⟩
      rw [map_sub, map_smul, smul_eq_mul, hz]; push_cast
      rw [← ha, ← hb]; ring
    · intro k
      obtain ⟨a, ha⟩ := h2 k
      by_cases hik : i = k
      · refine ⟨a - z, ?_⟩
        subst hik
        rw [Finsupp.sub_apply] at ha
        rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply, hz]; push_cast
        rw [← ha]; simp [simpleRoot]; ring
      · refine ⟨a, ?_⟩
        rw [← ha, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply]
        simp [simpleRoot, hik]

theorem int_opp (hM : ∀ i j, ∃ z : ℤ, 2 * geometricForm M (simpleRoot i) (simpleRoot j) = z) (v : B →₀ ℝ)
    (hv : ∀ i, ∃ z : ℤ, 2 * geometricForm M (simpleRoot i) v = z) (j : B) : ∃ z : ℤ, v (ι j) + v j = z := by
  obtain ⟨z, hz⟩ := (int_act cs hM v hv (longest cs Set.univ)).2 (ι j)
  have h := opp0_coef cs v j
  unfold P5T427.opp0 at h
  rw [Finsupp.neg_apply] at h
  refine ⟨-z, ?_⟩
  rw [Finsupp.sub_apply] at hz
  push_cast; rw [← hz]; linarith

end Gen

def mx {B : Type} (M : CoxeterMatrix B) (i j : B) : ℕ := M i j

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4000 in
set_option maxRecDepth 4000 in
theorem aut_E7 : ∀ a3 a2, mx CoxeterMatrix.E₇ a2 a3 = 3 → ∀ a0, mx CoxeterMatrix.E₇ a0 a2 = 3 → mx CoxeterMatrix.E₇ a0 a3 = 2 → ∀ a1, mx CoxeterMatrix.E₇ a1 a3 = 3 → mx CoxeterMatrix.E₇ a1 a2 = 2 →
    ∀ a4, mx CoxeterMatrix.E₇ a4 a3 = 3 → mx CoxeterMatrix.E₇ a4 a2 = 2 → mx CoxeterMatrix.E₇ a4 a1 = 2 → ∀ a5, mx CoxeterMatrix.E₇ a5 a4 = 3 → mx CoxeterMatrix.E₇ a5 a3 = 2 →
    ∀ a6, mx CoxeterMatrix.E₇ a6 a5 = 3 → mx CoxeterMatrix.E₇ a6 a4 = 2 → a0 = 0 ∧ a1 = 1 ∧ a2 = 2 ∧ a3 = 3 ∧ a4 = 4 ∧ a5 = 5 ∧ a6 = 6 := by decide +kernel

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4000 in
set_option maxRecDepth 4000 in
theorem aut_E8 : ∀ a3 a2, mx CoxeterMatrix.E₈ a2 a3 = 3 → ∀ a0, mx CoxeterMatrix.E₈ a0 a2 = 3 → mx CoxeterMatrix.E₈ a0 a3 = 2 → ∀ a1, mx CoxeterMatrix.E₈ a1 a3 = 3 → mx CoxeterMatrix.E₈ a1 a2 = 2 →
    ∀ a4, mx CoxeterMatrix.E₈ a4 a3 = 3 → mx CoxeterMatrix.E₈ a4 a2 = 2 → mx CoxeterMatrix.E₈ a4 a1 = 2 → ∀ a5, mx CoxeterMatrix.E₈ a5 a4 = 3 → mx CoxeterMatrix.E₈ a5 a3 = 2 →
    ∀ a6, mx CoxeterMatrix.E₈ a6 a5 = 3 → mx CoxeterMatrix.E₈ a6 a4 = 2 → ∀ a7, mx CoxeterMatrix.E₈ a7 a6 = 3 → mx CoxeterMatrix.E₈ a7 a5 = 2 →
    a0 = 0 ∧ a1 = 1 ∧ a2 = 2 ∧ a3 = 3 ∧ a4 = 4 ∧ a5 = 5 ∧ a6 = 6 ∧ a7 = 7 := by decide +kernel

theorem triv_E7 : OppTrivialOne CoxeterMatrix.E₇ := opptriv_of _ fun W _ _ cs j => by
  have h : ∀ i j, mx _ (F16.opp cs Set.univ i) (F16.opp cs Set.univ j) = mx _ i j := opp_M cs
  have := aut_E7 _ _ (h 2 3) _ (h 0 2) (h 0 3) _ (h 1 3) (h 1 2) _ (h 4 3) (h 4 2) (h 4 1) _ (h 5 4) (h 5 3) _ (h 6 5) (h 6 4)
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := this
  fin_cases j <;> assumption

theorem triv_E8 : OppTrivialOne CoxeterMatrix.E₈ := opptriv_of _ fun W _ _ cs j => by
  have h : ∀ i j, mx _ (F16.opp cs Set.univ i) (F16.opp cs Set.univ j) = mx _ i j := opp_M cs
  have := aut_E8 _ _ (h 2 3) _ (h 0 2) (h 0 3) _ (h 1 3) (h 1 2) _ (h 4 3) (h 4 2) (h 4 1) _ (h 5 4) (h 5 3) _ (h 6 5) (h 6 4) _ (h 7 6) (h 7 5)
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := this
  fin_cases j <;> assumption

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4000 in
set_option maxRecDepth 4000 in
theorem triv_H4 : OppTrivialOne CoxeterMatrix.H₄ := opptriv_of _ fun W _ _ cs j => by
  have h : ∀ i j, mx _ (F16.opp cs Set.univ i) (F16.opp cs Set.univ j) = mx _ i j := opp_M cs
  have := (by decide +kernel : ∀ a b c d, mx CoxeterMatrix.H₄ a b = 3 → mx CoxeterMatrix.H₄ b c = 3 → mx CoxeterMatrix.H₄ c d = 5 → mx CoxeterMatrix.H₄ a c = 2 → a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3)
    _ _ _ _ (h 0 1) (h 1 2) (h 2 3) (h 0 2)
  obtain ⟨e0, e1, e2, e3⟩ := this
  fin_cases j <;> assumption

theorem triv_F4 : OppTrivialOne CoxeterMatrix.F₄ := opptriv_of _ fun W _ _ cs j => by
  have h : ∀ i j, mx _ (F16.opp cs Set.univ i) (F16.opp cs Set.univ j) = mx _ i j := opp_M cs
  have hc := char_opp cs (![-1, -1, 1, 1] : Fin 4 → ℤˣ) (by decide +kernel) 0
  have := (by decide +kernel : ∀ a b c d, mx CoxeterMatrix.F₄ a b = 3 → mx CoxeterMatrix.F₄ b c = 4 → mx CoxeterMatrix.F₄ c d = 3 →
    (![-1, -1, 1, 1] : Fin 4 → ℤˣ) a = (![-1, -1, 1, 1] : Fin 4 → ℤˣ) 0 → a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) _ _ _ _ (h 0 1) (h 1 2) (h 2 3) hc
  obtain ⟨e0, e1, e2, e3⟩ := this
  fin_cases j <;> assumption

theorem E6_int (i j : Fin 6) : ∃ z : ℤ, 2 * geometricForm CoxeterMatrix.E₆ (simpleRoot i) (simpleRoot j) = z := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot]
  change ∃ z : ℤ, 2 * -Real.cos (Real.pi / mx CoxeterMatrix.E₆ i j) = z
  have : mx CoxeterMatrix.E₆ i j = 1 ∨ mx CoxeterMatrix.E₆ i j = 2 ∨ mx CoxeterMatrix.E₆ i j = 3 := by revert i j; decide +kernel
  rcases this with h | h | h <;> rw [h]
  · exact ⟨2, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨-1, by rw [show ((3:ℕ):ℝ) = 3 by norm_num, Real.cos_pi_div_three]; norm_num⟩

theorem form_sum {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (i : B) (v : B →₀ ℝ) :
    geometricForm M (simpleRoot i) v = ∑ k, v k * geometricForm M (simpleRoot i) (simpleRoot k) := by
  have h : v = ∑ i, v i • (simpleRoot i : B →₀ ℝ) := by
    ext k; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
    · simp [simpleRoot]
    · intro b _ hb; simp [simpleRoot, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [h]
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]

theorem opp_E6 {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₆ W) : F16.opp cs Set.univ 0 ≠ 0 ∧ F16.opp cs Set.univ 2 ≠ 2 := by
  let v : Fin 6 →₀ ℝ := Finsupp.equivFunOnFinite.symm ![4/3, 1, 5/3, 2, 4/3, 2/3]
  have hv : ∀ i, v i = (![4/3, 1, 5/3, 2, 4/3, 2/3] : Fin 6 → ℝ) i := fun i => rfl
  have e : ∀ i j : Fin 6, geometricForm CoxeterMatrix.E₆ (simpleRoot i) (simpleRoot j) = if mx CoxeterMatrix.E₆ i j = 1 then 1 else if mx CoxeterMatrix.E₆ i j = 3 then -(1/2) else 0 := by
    intro i j
    rw [Glue.geometricForm_simpleRoot_simpleRoot]
    change -Real.cos (Real.pi / mx CoxeterMatrix.E₆ i j) = _
    have : mx CoxeterMatrix.E₆ i j = 1 ∨ mx CoxeterMatrix.E₆ i j = 2 ∨ mx CoxeterMatrix.E₆ i j = 3 := by revert i j; decide +kernel
    rcases this with h | h | h <;> rw [h]
    · norm_num
    · norm_num
    · rw [show ((3:ℕ):ℝ) = 3 by norm_num, Real.cos_pi_div_three]; norm_num
  have hp : ∀ i, ∃ z : ℤ, 2 * geometricForm CoxeterMatrix.E₆ (simpleRoot i) v = z := by
    intro i
    refine ⟨if i = 0 then 1 else 0, ?_⟩
    rw [form_sum]
    simp only [e, hv, Fin.sum_univ_six]
    fin_cases i <;> simp [mx, CoxeterMatrix.E₆] <;> norm_num
  have key := int_opp cs E6_int v hp
  constructor
  · intro h
    obtain ⟨z, hz⟩ := key 0
    rw [h, hv] at hz; simp at hz
    have : (8 : ℤ) = 3 * z := by exact_mod_cast (by linarith : (8 : ℝ) = 3 * z)
    omega
  · intro h
    obtain ⟨z, hz⟩ := key 2
    rw [h, hv] at hz; simp at hz
    have : (10 : ℤ) = 3 * z := by exact_mod_cast (by linarith : (10 : ℝ) = 3 * z)
    omega

end HXREM5
