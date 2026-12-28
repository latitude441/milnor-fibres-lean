/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroup.BasepointChange
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroup.Homeomorph
public import Library.ThirdParty.AlgebraicTopology.UniversalCover.AddCircle
public import Library.ThirdParty.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Library.ThirdParty.Topology.Circle.AddCircle
public import Library.ThirdParty.Topology.Circle.Degree
public import Mathlib.Topology.Path
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/UniversalCover/Circle/FundamentalGroup.lean). -/

public section

open TauCeti AddSubgroup

namespace AddCircle

variable {𝕜 : Type*} [AddCommGroup 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
  {p : 𝕜} [SimplyConnectedSpace 𝕜]
  [TotallyDisconnectedSpace (zmultiples p)]

/-- For a covering projection `(↑) : 𝕜 → AddCircle p` from a simply connected preconnected
topological additive commutative group with totally disconnected period subgroup, the
fundamental group of `AddCircle p` is the multiplicative period subgroup. -/
noncomputable def fundamentalGroupMulEquivZMultiples (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p))
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x}) :
    FundamentalGroup (AddCircle p) x ≃* Multiplicative (zmultiples p) :=
  (Deck.isRegular_addCircleCoe.fundamentalGroupDeckEquiv hcov e
    (fun a b => Deck.addCircleMulEquiv.symm.injective (by simp [mul_comm]))).trans
    Deck.addCircleMulEquiv.symm

/-- Characterization of the period-subgroup element assigned by
`fundamentalGroupMulEquivZMultiples`: a loop class maps to `n` exactly when its monodromy
translate of the chosen lift differs by the element `n`. -/
lemma fundamentalGroupMulEquivZMultiples_apply_eq_iff (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p))
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x})
    (γ : FundamentalGroup (AddCircle p) x) (n : Multiplicative (zmultiples p)) :
    fundamentalGroupMulEquivZMultiples hcov e γ = n ↔
      (hcov.monodromy γ.toPath e : 𝕜) = (e : 𝕜) + (n.toAdd : 𝕜) := by
  rw [fundamentalGroupMulEquivZMultiples, MulEquiv.trans_apply, MulEquiv.symm_apply_eq,
    Deck.IsRegular.fundamentalGroupDeckEquiv_apply_eq_iff]
  simp only [deck.smul_eq_apply, Deck.addCircleMulEquiv_apply,
    Deck.addRightZMultiples_apply, eq_comm]

/-- The inverse of the period-subgroup equivalence sends `n` to the loop class whose monodromy
translates the chosen lift by `n`. -/
@[simp]
lemma fundamentalGroupMulEquivZMultiples_symm_monodromy
    (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p))
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x}) (n : Multiplicative (zmultiples p)) :
    (hcov.monodromy ((fundamentalGroupMulEquivZMultiples hcov e).symm n).toPath e : 𝕜) =
      (e : 𝕜) + (n.toAdd : 𝕜) := by
  exact (fundamentalGroupMulEquivZMultiples_apply_eq_iff hcov e
    ((fundamentalGroupMulEquivZMultiples hcov e).symm n) n).1
      (MulEquiv.apply_symm_apply _ _)

/-- For a covering projection `(↑) : 𝕜 → AddCircle p` from a simply connected preconnected
topological additive commutative group with totally disconnected non-torsion period subgroup,
the fundamental group of `AddCircle p` is infinite cyclic:
`FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ`. -/
noncomputable def fundamentalGroupMulEquivInt
    (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p)) (hp : ¬ IsOfFinAddOrder p)
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x}) :
    FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ :=
  (fundamentalGroupMulEquivZMultiples hcov e).trans (intEquivZMultiples hp).toMultiplicative.symm

/-- Characterization of the integer assigned by `fundamentalGroupMulEquivInt`: a loop
class maps to `n` exactly when its monodromy translate of the chosen lift differs by `n • p`. -/
lemma fundamentalGroupMulEquivInt_apply_eq_iff
    (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p)) (hp : ¬ IsOfFinAddOrder p)
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x})
    (γ : FundamentalGroup (AddCircle p) x) (n : Multiplicative ℤ) :
    fundamentalGroupMulEquivInt hcov hp e γ = n ↔
      (hcov.monodromy γ.toPath e : 𝕜) = (e : 𝕜) + n.toAdd • p := by
  dsimp [fundamentalGroupMulEquivInt]
  rw [MulEquiv.symm_apply_eq]
  simpa using fundamentalGroupMulEquivZMultiples_apply_eq_iff hcov e γ
    ((intEquivZMultiples hp).toMultiplicative n)

/-- The inverse generic integer equivalence sends `n` to the loop class whose monodromy
translates the chosen lift by `n • p`. -/
@[simp]
lemma fundamentalGroupMulEquivInt_symm_monodromy
    (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p)) (hp : ¬ IsOfFinAddOrder p)
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x}) (n : Multiplicative ℤ) :
    (hcov.monodromy ((fundamentalGroupMulEquivInt hcov hp e).symm n).toPath e : 𝕜) =
      (e : 𝕜) + n.toAdd • p := by
  exact (fundamentalGroupMulEquivInt_apply_eq_iff hcov hp e
    ((fundamentalGroupMulEquivInt hcov hp e).symm n) n).1
      (MulEquiv.apply_symm_apply _ _)

variable (p : ℝ)

/-- For a nonzero real period `p`, the fundamental group of the circle `AddCircle p`, based at
any point `x` with a chosen lift `e : (↑) ⁻¹' {x}`, is infinite cyclic:
`FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ`. -/
noncomputable def fundamentalGroupMulEquiv (hp : p ≠ 0) {x : AddCircle p}
    (e : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) :
    FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ :=
  fundamentalGroupMulEquivInt (AddCircle.isCoveringMap_coe p)
    (not_isOfFinAddOrder_of_isAddTorsionFree hp) e

/-- Characterization of the integer assigned by `fundamentalGroupMulEquiv`: a loop class maps
to `n` exactly when its monodromy translate of the chosen lift differs by `n • p`. -/
lemma fundamentalGroupMulEquiv_apply_eq_iff (hp : p ≠ 0) {x : AddCircle p}
    (e : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) (γ : FundamentalGroup (AddCircle p) x)
    (n : Multiplicative ℤ) :
    fundamentalGroupMulEquiv p hp e γ = n ↔
      ((AddCircle.isCoveringMap_coe p).monodromy γ.toPath e : ℝ) = (e : ℝ) + n.toAdd • p :=
  fundamentalGroupMulEquivInt_apply_eq_iff (AddCircle.isCoveringMap_coe p)
    (not_isOfFinAddOrder_of_isAddTorsionFree hp) e γ n

/-- The inverse equivalence sends `n` to the loop class whose monodromy translates the chosen
lift by `n • p`. -/
@[simp]
lemma fundamentalGroupMulEquiv_symm_monodromy (hp : p ≠ 0) {x : AddCircle p}
    (e : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) (n : Multiplicative ℤ) :
    ((AddCircle.isCoveringMap_coe p).monodromy ((fundamentalGroupMulEquiv p hp e).symm n).toPath e :
      ℝ) = (e : ℝ) + n.toAdd • p :=
  fundamentalGroupMulEquivInt_symm_monodromy (AddCircle.isCoveringMap_coe p)
    (not_isOfFinAddOrder_of_isAddTorsionFree hp) e n

/-- The fundamental group of the circle `AddCircle p` based at `0`, with the lift `0 : ℝ`, is
`Multiplicative ℤ`. -/
noncomputable def fundamentalGroupMulEquivZero (hp : p ≠ 0) :
    FundamentalGroup (AddCircle p) 0 ≃* Multiplicative ℤ :=
  fundamentalGroupMulEquiv p hp ⟨0, by simp⟩

/-- Characterization of the integer assigned by the basepoint-`0` specialization. -/
lemma fundamentalGroupMulEquivZero_apply_eq_iff (hp : p ≠ 0)
    (γ : FundamentalGroup (AddCircle p) 0) (n : Multiplicative ℤ) :
    fundamentalGroupMulEquivZero p hp γ = n ↔
      ((AddCircle.isCoveringMap_coe p).monodromy γ.toPath ⟨0, by simp⟩ : ℝ) = n.toAdd • p := by
  rw [fundamentalGroupMulEquivZero]
  simpa using fundamentalGroupMulEquiv_apply_eq_iff p hp ⟨0, by simp⟩ γ n

@[simp]
lemma fundamentalGroupMulEquivZero_apply (hp : p ≠ 0) (γ : FundamentalGroup (AddCircle p) 0) :
    fundamentalGroupMulEquivZero p hp γ = fundamentalGroupMulEquiv p hp ⟨0, by simp⟩ γ := by
  apply (fundamentalGroupMulEquivZero_apply_eq_iff p hp γ _).2
  simpa using (fundamentalGroupMulEquiv_apply_eq_iff p hp ⟨0, by simp⟩ γ _).1 rfl

@[simp]
lemma fundamentalGroupMulEquivZero_symm_apply (hp : p ≠ 0) (n : Multiplicative ℤ) :
    (fundamentalGroupMulEquivZero p hp).symm n =
      (fundamentalGroupMulEquiv p hp ⟨0, by simp⟩).symm n := by
  apply (fundamentalGroupMulEquivZero p hp).injective
  rw [MulEquiv.apply_symm_apply, fundamentalGroupMulEquivZero_apply, MulEquiv.apply_symm_apply]

/-- For positive periods, the chosen-lift equivalence agrees with Mathlib's winding-number
isomorphism. In particular it is independent of the chosen lift and has the same orientation. -/
lemma fundamentalGroupMulEquiv_eq_windingNumberIso [hp : Fact (0 < p)] {x : AddCircle p}
    (e : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) :
    fundamentalGroupMulEquiv p hp.out.ne' e = windingNumberIso x := by
  ext ⟨γ⟩ : 1
  induction γ using Path.Homotopic.Quotient.ind with
  | _ γ =>
    obtain ⟨f, hf, hf0⟩ := (isCoveringMap_coe p).exists_path_lifts γ.toContinuousMap e
      (γ.source.trans e.2.symm)
    have hm := (isCoveringMap_coe p).monodromy_eq_apply_one hf hf0
    have hn := (fundamentalGroupMulEquiv_apply_eq_iff p hp.out.ne' e
      (FundamentalGroup.fromPath (.mk γ)) _).mp rfl
    rw [hm] at hn
    apply Multiplicative.toAdd.injective
    apply Int.cast_injective (α := ℝ)
    have hw := windingNumber_eq_div γ f hf
    rw [hf0, hn, zsmul_eq_mul] at hw
    simpa [windingNumber, hp.out.ne'] using hw.symm

/-- Mathlib's winding-number isomorphism sends a loop class to `n` exactly when monodromy
translates any chosen lift by `n • p`. -/
lemma windingNumberIso_apply_eq_iff [hp : Fact (0 < p)] {x : AddCircle p}
    (e : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) (γ : FundamentalGroup (AddCircle p) x)
    (n : Multiplicative ℤ) :
    windingNumberIso x γ = n ↔
      ((isCoveringMap_coe p).monodromy γ.toPath e : ℝ) = (e : ℝ) + n.toAdd • p := by
  rw [← fundamentalGroupMulEquiv_eq_windingNumberIso p e]
  exact fundamentalGroupMulEquiv_apply_eq_iff p hp.out.ne' e γ n

end AddCircle

namespace UnitAddCircle

/-- Characterization of the integer assigned by the unit-circle equivalence. -/
lemma windingNumberIso_apply_eq_iff (γ : FundamentalGroup UnitAddCircle 0)
    (n : Multiplicative ℤ) :
    AddCircle.windingNumberIso (p := 1) 0 γ = n ↔
      ((AddCircle.isCoveringMap_coe 1).monodromy γ.toPath ⟨0, by simp⟩ : ℝ) = n.toAdd := by
  simpa using AddCircle.windingNumberIso_apply_eq_iff 1 ⟨0, by simp⟩ γ n

/-- The inverse of the unit-circle equivalence has monodromy translation by `n`. -/
@[simp]
lemma windingNumberIso_symm_monodromy (n : Multiplicative ℤ) :
    ((AddCircle.isCoveringMap_coe 1).monodromy
      ((AddCircle.windingNumberIso (p := 1) 0).symm n).toPath ⟨0, by simp⟩ : ℝ) = n.toAdd := by
  exact (windingNumberIso_apply_eq_iff _ n).mp (MulEquiv.apply_symm_apply _ _)

end UnitAddCircle

noncomputable section

namespace Circle

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The fundamental group of the complex unit circle `Circle = {z : ℂ | ‖z‖ = 1}`, based at
`x`, is `Multiplicative ℤ`: `π₁(S¹, x) ≅ ℤ`. It is obtained by changing the basepoint to
`1 : Circle`, then transporting the additive-circle computation at `0` across
`AddCircle.homeomorphCircle : AddCircle (2 * π) ≃ₜ Circle`. -/
def fundamentalGroupMulEquiv (x : Circle) : FundamentalGroup Circle x ≃* Multiplicative ℤ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x 1).trans
    ((FundamentalGroup.homeomorphMulEquivOfEq
          (AddCircle.homeomorphCircle (T := 2 * Real.pi) Real.two_pi_pos.ne').symm
          (AddCircle.homeomorphCircle_symm_one Real.two_pi_pos.ne')).trans
      (AddCircle.windingNumberIso (p := 2 * Real.pi) 0))

/-- `fundamentalGroupMulEquiv` factors as Mathlib's basepoint-change isomorphism
`FundamentalGroup Circle x ≃* FundamentalGroup Circle 1`, followed by the canonical-basepoint
computation transported from `AddCircle (2 * π)` along `AddCircle.homeomorphCircle`. -/
theorem fundamentalGroupMulEquiv_def (x : Circle) :
    fundamentalGroupMulEquiv x =
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x 1).trans
        ((FundamentalGroup.homeomorphMulEquivOfEq
          (AddCircle.homeomorphCircle (T := 2 * Real.pi) Real.two_pi_pos.ne').symm
            (AddCircle.homeomorphCircle_symm_one Real.two_pi_pos.ne')).trans
          (AddCircle.windingNumberIso (p := 2 * Real.pi) 0)) :=
  (rfl)

/-- **The angle lift computes the monodromy.** Transport a loop `γ` at `1 : Circle` to
`AddCircle (2 * π)` along `AddCircle.homeomorphCircle`. Its monodromy carries the lift `0` of the
basepoint to the endpoint of any continuous angle lift `θ` of `γ` starting at `0`. -/
private theorem monodromy_homeomorphMulEquivOfEq_fromPath (γ : Path (1 : Circle) 1) {a : ℝ}
    (θ : Path (0 : ℝ) a) (hθ : ∀ t, exp (θ t) = γ t) :
    ((AddCircle.isCoveringMap_coe (2 * Real.pi)).monodromy
      ((FundamentalGroup.homeomorphMulEquivOfEq
        (AddCircle.homeomorphCircle (T := 2 * Real.pi) Real.two_pi_pos.ne').symm
          (AddCircle.homeomorphCircle_symm_one Real.two_pi_pos.ne'))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toPath
      ⟨0, by simp⟩ : ℝ) = a := by
  have hcoe (r : ℝ) : ((r : ℝ) : AddCircle (2 * Real.pi)) =
      (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm (exp r) := by
    rw [Homeomorph.eq_symm_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    congr 1
    field_simp
  have ha : a ∈ ((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' {0} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, hcoe, ← θ.target, hθ, γ.target,
      AddCircle.homeomorphCircle_symm_one]
  refine congrArg Subtype.val ((AddCircle.isCoveringMap_coe (2 * Real.pi)).monodromy_eq_of_map_eq
    (ey := ⟨a, ha⟩) (Path.Homotopic.Quotient.mk θ) ?_)
  rw [FundamentalGroup.homeomorphMulEquivOfEq_apply, FundamentalGroup.mapOfEq_apply,
    ← Path.Homotopic.Quotient.mk_map]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  have ht : ((θ t : ℝ) : AddCircle (2 * Real.pi)) =
      (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm (γ t) := by
    rw [hcoe, hθ]
  exact ht

/-- **The degree at the basepoint `1`.** The additive-circle computation, transported to `Circle`
along `AddCircle.homeomorphCircle`, sends the class of a loop at `1` to its degree. -/
private theorem homeomorphMulEquivOfEq_trans_windingNumberIso_fromPath
    (γ : Path (1 : Circle) 1) :
    ((FundamentalGroup.homeomorphMulEquivOfEq
          (AddCircle.homeomorphCircle (T := 2 * Real.pi) Real.two_pi_pos.ne').symm
          (AddCircle.homeomorphCircle_symm_one Real.two_pi_pos.ne')).trans
      (AddCircle.windingNumberIso (p := 2 * Real.pi) 0))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (degree γ) := by
  rw [MulEquiv.trans_apply, AddCircle.windingNumberIso_apply_eq_iff (2 * Real.pi) ⟨0, by simp⟩]
  simp only [zero_add]
  obtain ⟨θ, hθ, hθ0⟩ := isCoveringMap_exp.exists_path_lifts γ.toContinuousMap 0 (by simp)
  have hθγ (t : unitInterval) : exp (θ t) = γ t := congr_fun hθ t
  rw [monodromy_homeomorphMulEquivOfEq_fromPath γ ⟨θ, hθ0, rfl⟩ hθγ]
  simpa [hθ0, zsmul_eq_mul] using sub_eq_degree_mul γ θ.continuous hθγ

/-- **The isomorphism `π₁(S¹) ≃* ℤ` is the degree.** The class of a loop is sent to its degree
`Circle.degree`, the number of full turns of any continuous angle lift. -/
theorem fundamentalGroupMulEquiv_fromPath {x : Circle} (γ : Path x x) :
    fundamentalGroupMulEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (degree γ) := by
  rw [fundamentalGroupMulEquiv_def, MulEquiv.trans_apply,
    FundamentalGroup.fundamentalGroupMulEquivOfPathConnected,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  exact (homeomorphMulEquivOfEq_trans_windingNumberIso_fromPath _).trans
    (congrArg Multiplicative.ofAdd (degree_symm_trans_trans γ _))

/-- **The counterclockwise loop generates `π₁(S¹)` positively.** The isomorphism
`π₁(Circle, 1) ≃* Multiplicative ℤ` sends the class of `t ↦ exp(2πit)` to `ofAdd 1`. -/
@[simp]
theorem fundamentalGroupMulEquiv_expLoop :
    fundamentalGroupMulEquiv 1
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk expLoop)) =
      Multiplicative.ofAdd 1 := by
  rw [fundamentalGroupMulEquiv_fromPath, degree_expLoop]

/-- The fundamental group of the circle is torsion-free, being isomorphic to `ℤ`. -/
instance (x : Circle) : IsMulTorsionFree (FundamentalGroup Circle x) :=
  (fundamentalGroupMulEquiv x).injective.isMulTorsionFree (fundamentalGroupMulEquiv x).toMonoidHom

/-- **A loop class in `π₁(S¹)` has finite order iff the loop has degree `0`.** -/
@[simp]
theorem isOfFinOrder_fromPath_iff {x : Circle} (γ : Path x x) :
    IsOfFinOrder (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ↔ degree γ = 0 := by
  rw [isOfFinOrder_iff_eq_one, ← (fundamentalGroupMulEquiv x).map_eq_one_iff,
    fundamentalGroupMulEquiv_fromPath, ofAdd_eq_one]

end Circle

end
