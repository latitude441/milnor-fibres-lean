/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Library.MilnorTools.CJCoordOther
import Library.MilnorTools.ShellingOrder
import Library.MilnorTools.FormSimpleEmbPos
import Library.MilnorTools.SubMemMov
import Library.ParkingComplex.Step9.Main
import Library.MilnorTools.OsignInsertDelete
import Library.MilnorTools.SubsingletonHomologyHigh
import Library.MilnorTools.ImageEraseOfInjOn
import Library.MilnorTools.BasisFromLinkCycles
import Library.MilnorTools.ZeroPairingForCompat
import Library.MilnorTools.UniqueClusterOfCardEq
import Library.MilnorTools.LptLinearIndependentOfFace
import Library.MilnorTools.TauImageLabels
import Library.MilnorTools.ParSuccNe
import Library.MilnorTools.WeightImageEqIffCosetEq
import Library.MilnorTools.MapMemFacesPush
import Library.MilnorTools.CosNonnegOfNeOne
import Library.ParkingComplex.Step13.Para
import Library.MilnorTools.EqZeroOfNegEq
import Library.ParkingComplex.Step18.Basic
import Library.ParkingComplex.Step44.MainOpt
import Library.ParkingComplex.Step47.Main
import Library.ParkingComplex.Step47.MainOpt
import Library.ParkingComplex.Step20.Main
import Library.ParkingComplex.Step20.Glue
import Library.ParkingComplex.Step16.Main
import Library.ParkingComplex.Step18.Main
import Library.MilnorBase.RootSystem.FormABridge
import Library.MilnorBase.RootSystem.Main
import Library.MilnorTools.SimpleSelf
import Library.ParkingComplex.Step1.Basic
import Library.MilnorBase.RootSystem.FormB
import Library.ParkingComplex.Step49.Basic
import Library.MilnorTools.FormNonnegOfNonneg
import Library.ParkingComplex.Step2.Basic
import Library.MilnorTools.PaperListExists
import Library.MilnorTools.PfSubIff
import Library.MilnorTools.RootImage
import Library.MilnorTools.LexAsymmNat
import Library.MilnorTools.FaceXSubInv
import Library.MilnorTools.EGamGam
import Library.MilnorTools.GammaPEqGammaMSwap
import Library.MilnorTools.MemKIff
import Library.MilnorTools.ProvedLemmaPairs
import Library.MilnorTools.ClSubLabels
import Library.MilnorTools.FaceOfCone
import Library.MilnorTools.CoordZeroOfSplit
import Library.MilnorTools.PureMinusOne
import Library.ParkingComplex.Step26.Main
import Library.ParkingComplex.Step60.Gamma
import Library.ParkingComplex.Step73.Supp
import Library.ParkingComplex.Step49.C1Api
import Library.ParkingComplex.Step16.CpfApi
import Library.ParkingComplex.Step25.Main
import Library.MilnorTools.ReflApply
import Library.ParkingComplex.Step26.Basic
import Library.ParkingComplex.Step26.Glue
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Submonoid.Membership
import Library.MilnorTools.BrOfLe
import Mathlib.Analysis.Convex.Intrinsic
import Library.MilnorTools.KappaOneNobranch
import Library.ParkingComplex.Step10.Main
import Library.MilnorTools.CardLeOfShelling
import Library.ParkingComplex.Step74.Main
import Library.ParkingComplex.Step39.Basic
import Library.ParkingComplex.Step39.Shared
import Library.ParkingComplex.Step16.OrbitApi
import Library.ParkingComplex.Step73.Main
import Mathlib.LinearAlgebra.Dimension.Constructions
import Library.MilnorTools.GrpCancelInv
import Library.MilnorTools.SignFan
import Library.MilnorTools.ForkAltProdZero
import Library.ParkingComplex.Step74.Act
import Library.ParkingComplex.Step1.Main
import Library.ParkingComplex.Step1.Glue
import Library.ParkingComplex.Step10.Stellar
import Library.ParkingComplex.Step11.Main
import Library.ParkingComplex.Step11.Iso
import Library.ParkingComplex.Step44.Main
import Library.ParkingComplex.Step44.OptApi
import Library.ParkingComplex.Step78.Main
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Set.Card
import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Sum.Order
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Library.ParkingComplex.Step6.Basic
import Library.ParkingComplex.Step10.Basic
import Library.ParkingComplex.Step11.Basic
import Library.ParkingComplex.Step1.Sphere
import Library.ParkingComplex.Step2.Defs
import Library.ParkingComplex.Step5.CC
import Library.ParkingComplex.Step10.PureConn
import Library.ParkingComplex.Step52.Shared
import Library.ParkingComplex.Step18.OptApi
import Library.ParkingComplex.Step16.Opt
import Library.ParkingComplex.Step50.Faith
import Library.ParkingComplex.Step50.Schur
import Library.ParkingComplex.Step50.LemmaD
import Library.ParkingComplex.Step16.MainOpt
import Library.ParkingComplex.Step18.MainOpt
import Library.ParkingComplex.Step43.Main
import Library.ParkingComplex.Step53.Shared
import Library.ParkingComplex.Step61.RankApi
import Library.MilnorBase.RootSystem.FormBBridge
import Library.ParkingComplex.Step53.PresApi
import Library.ParkingComplex.Step43.Shared
import Library.ParkingComplex.Step43.Atom
import Library.ParkingComplex.Step43.LinkOrbit
import Library.ParkingComplex.Step18.JoinApi
import Library.ParkingComplex.Step43.Transport
import Library.ParkingComplex.Step49.Main
import Library.ParkingComplex.Step49.MainOpt
import Library.ParkingComplex.Step58.Main
import Library.ParkingComplex.Step53.EmbApi
import Library.ParkingComplex.Step60.Main
import Library.ParkingComplex.Step24.Glue
import Library.ParkingComplex.Step72.Main
import Library.ParkingComplex.Step2.Main
import Library.ParkingComplex.Step32.Main
import Library.ParkingComplex.Step78.PointedGlue
import Library.MilnorTools.WedgeFromShelling
import Library.MilnorTools.NegSimpleApply
import Library.MilnorTools.ProdOtherColourFundW
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Library.ParkingComplex.Step44.Bridge
import Library.ParkingComplex.Step60.Rot
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Geometry.Convex.Cone.Simplicial
import Mathlib.Tactic
import Library.ParkingComplex.Step9.Bic
import Library.ParkingComplex.Step81.MainOpt
import Library.ParkingComplex.Step39.SxSign
import Library.ParkingComplex.Tool90.Main
import Library.MilnorTools.DualExtCobOnFace
import Library.MilnorTools.ExtendPartnerOfFolds
import Library.MilnorTools.ActVertexInjective
import Library.MilnorTools.IncidenceInOrder
import Library.ParkingComplex.Step49.ProdApi
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Library.ParkingComplex.Step4.TopUct
import Library.ParkingComplex.Step4.RelChain
import Library.ParkingComplex.Step44.JvS
import Library.ParkingComplex.Step44.JvSR
import Library.ParkingComplex.Step44.Vert
import Library.ParkingComplex.Step44.RLift
import Library.MilnorTools.RankOfShelling
import Library.ParkingComplex.Step62.Main
import Library.ParkingComplex.Step56.Base
import Library.ParkingComplex.Step39.Main
import Library.ParkingComplex.Step56.Rot
import Library.MilnorBase.RootSystem.Fixer
import Library.ParkingComplex.Step48.Main
import Library.ParkingComplex.Step48.EdgeAux
import Library.ParkingComplex.Step49.BaseApi
import Library.MilnorTools.NotIsNonnegNegSimpleRoot
import Library.MilnorTools.FacesInOppositeFrame
import Library.MilnorTools.IntervalRepresentative
import Library.MilnorTools.TriangularOfRegions
import Library.MilnorTools.RestrictedFlatSetEq
import Library.MilnorTools.IsgnImageInvolution
import Library.MilnorTools.EndpointOrder
import Library.ParkingComplex.Step13.MainOpt
import Library.MilnorTools.TradeReflEqFpp
import Library.MilnorTools.SparseWindow
import Library.MilnorTools.ProvedCorollaries
import Library.MilnorTools.ProvedLemmaCounts

/-!
# Two simple roots of a finite root system

HAND PROOF. All roots have square length 2, and `α_i ≠ α_j` are simple.
1. (`plane_sign`) A root that is a combination of `α_i` and `α_j` has two coefficients of one sign. The root `s_i(α_j) = α_j - (α_i, α_j) α_i` has the coefficient `1` at `α_j`. So `(α_i, α_j) ≤ 0`. As `α_i + α_j ≠ 0`, `(α_i, α_j) > -2`. So `(α_i, α_j) = -2 cos p` with `0 < p ≤ π/2`.
2. (`mul_xp`, `pow_xp`) Let `x(t) = sin(t + p) α_i + sin(t) α_j`. The addition formulas give `s_i s_j x(t) = x(t + 2p)`.
3. (`xp_root`) `x(0)/sin p = α_i`, and the reflections carry `x(kp)/sin p` to values of the same form. So `x(kp)/sin p` is a root for each integer `k ≥ 0`.
4. (`inner_eq`) Let `N` be the least number with `Np ≥ π`. For `k = N - 1` the root of step 3 has the coefficients `sin(Np)/sin p` and `sin((N-1)p)/sin p`, and the second one is positive. By step 1 `sin(Np) ≥ 0`. As `π ≤ Np < π + p`, this gives `Np = π`. So `(α_i, α_j) = -2 cos(π/N)`.
5. By step 2, `(s_i s_j)^k` moves `x(t)` to `x(t + 2kp)`. So it is the identity on the plane if `k = N`, and not for `0 < k < N`. It is the identity on the orthogonal complement of the plane for all `k`. So `N` is the order of `s_i s_j`.

FIDELITY. This is a support file. It states no printed result.
-/

noncomputable section 

open scoped InnerProductSpace Classical

open Module

namespace HeadA3

section Groups

variable {I V : Type} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The reflection in the hyperplane orthogonal to `b`. -/
def refl (b : V) : V ≃ₗᵢ[ℝ] V := (ℝ ∙ b)ᗮ.reflection

/-- The group generated by the simple reflections. -/
def Wgrp (al : I → V) : Subgroup (V ≃ₗᵢ[ℝ] V) := Subgroup.closure (Set.range fun i => refl (al i))

/-- The roots: the images of the simple roots. -/
def Roots (al : I → V) : Set V := {b | ∃ w ∈ Wgrp al, ∃ i, b = w (al i)}

variable (I V) in
/-- A finite Coxeter group of rank `|I|`, acting by reflections on a real inner product space `V`
of dimension `|I|`, with its simple roots of squared length `2`. -/
structure Cox where
  /-- the simple roots -/
  al : Basis I ℝ V
  norm_two : ∀ i, ⟪al i, al i⟫_ℝ = 2
  fin : Finite (Wgrp al)
  simple : ∀ b ∈ Roots al, (∀ i, 0 ≤ al.repr b i) ∨ (∀ i, al.repr b i ≤ 0)

namespace Cox

variable (C : Cox I V)

abbrev W : Subgroup (V ≃ₗᵢ[ℝ] V) := Wgrp C.al

abbrev Phi : Set V := Roots C.al

/-- The Coxeter graph: an edge where the two simple reflections do not commute. -/
def graph : SimpleGraph I where
  Adj i j := i ≠ j ∧ ⟪C.al i, C.al j⟫_ℝ ≠ 0
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- Definition 1.1: a colouring `(J, J')`, with `J'` the complement of `J`; no edge in a class. -/
def Colouring (J : Finset I) : Prop := ∀ i j, C.graph.Adj i j → ¬ (i ∈ J ↔ j ∈ J)

/-- The fundamental weights: the basis dual to the simple roots. -/
def IsWeights (om : I → V) : Prop := ∀ i j, ⟪om i, C.al j⟫_ℝ = if i = j then 1 else 0

end Cox

end Groups

end HeadA3

end 

noncomputable section 

open scoped InnerProductSpace Classical

open Module Real

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.style.haveILetI false

namespace HeadA3

variable {I V : Type} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem refl_apply {b : V} (hb : ⟪b, b⟫_ℝ = 2) (x : V) : refl b x = x - ⟪b, x⟫_ℝ • b := by
  have hn : ‖b‖ ^ 2 = 2 := by rw [← real_inner_self_eq_norm_sq, hb]
  unfold refl
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id, hn]
  rw [two_smul, ← add_smul, neg_sub]
  congr 2
  ring

namespace Cox

variable (C : Cox I V)

theorem refl_mem (i : I) : refl (C.al i) ∈ C.W := Subgroup.subset_closure ⟨i, rfl⟩

theorem root_mem {w : V ≃ₗᵢ[ℝ] V} (hw : w ∈ C.W) {b : V} (hb : b ∈ C.Phi) : w b ∈ C.Phi := by
  obtain ⟨u, hu, i, rfl⟩ := hb
  exact ⟨w * u, mul_mem hw hu, i, rfl⟩

theorem al_mem (i : I) : C.al i ∈ C.Phi := ⟨1, one_mem _, i, rfl⟩

/-- a root in the plane of two simple roots has coefficients of one sign -/
theorem plane_sign {i j : I} (hij : i ≠ j) {s t : ℝ} (h : s • C.al i + t • C.al j ∈ C.Phi) (ht : 0 < t) :
    0 ≤ s := by
  have hi : C.al.repr (s • C.al i + t • C.al j) i = s := by
    simp [Finsupp.single_apply, hij.symm]
  have hj : C.al.repr (s • C.al i + t • C.al j) j = t := by
    simp [Finsupp.single_apply, hij]
  rcases C.simple _ h with h' | h'
  · have := h' i; rwa [hi] at this
  · have := h' j; rw [hj] at this; linarith

theorem inner_nonpos {i j : I} (hij : i ≠ j) : ⟪C.al i, C.al j⟫_ℝ ≤ 0 := by
  have h : (-⟪C.al i, C.al j⟫_ℝ) • C.al i + (1 : ℝ) • C.al j ∈ C.Phi := by
    have := C.root_mem (C.refl_mem i) (C.al_mem j)
    rw [refl_apply (C.norm_two i)] at this
    convert this using 1
    rw [one_smul, neg_smul]; abel
  have := C.plane_sign hij h one_pos
  linarith

theorem inner_gt {i j : I} (hij : i ≠ j) : -2 < ⟪C.al i, C.al j⟫_ℝ := by
  have h0 : C.al i + C.al j ≠ 0 := by
    intro h
    have := congrArg (fun x => C.al.repr x i) h
    simp [Finsupp.single_apply, hij.symm] at this
  have h1 : 0 < ⟪C.al i + C.al j, C.al i + C.al j⟫_ℝ := real_inner_self_pos.2 h0
  rw [inner_add_left, inner_add_right, inner_add_right, C.norm_two, C.norm_two, real_inner_comm (C.al i) (C.al j)] at h1
  linarith

/-- the points of the plane of `α_i, α_j` in the angle coordinate -/
def xp (i j : I) (p t : ℝ) : V := Real.sin (t + p) • C.al i + Real.sin t • C.al j

theorem refl_xp {i j : I} {p : ℝ} (hp : ⟪C.al i, C.al j⟫_ℝ = -2 * Real.cos p) (t : ℝ) :
    refl (C.al j) (C.xp i j p t) = C.xp j i p (t + p) := by
  unfold xp
  rw [refl_apply (C.norm_two j), inner_add_right, inner_smul_right, inner_smul_right, C.norm_two, real_inner_comm, hp]
  have h : Real.sin (t + p + p) = 2 * Real.cos p * Real.sin (t + p) - Real.sin t := by
    have h1 := Real.sin_add (t + p) p
    have h2 := Real.sin_sub (t + p) p
    rw [add_sub_cancel_right] at h2
    linarith
  rw [h]
  module

theorem mul_xp {i j : I} {p : ℝ} (hp : ⟪C.al i, C.al j⟫_ℝ = -2 * Real.cos p) (t : ℝ) :
    (refl (C.al i) * refl (C.al j)) (C.xp i j p t) = C.xp i j p (t + 2 * p) := by
  change refl (C.al i) (refl (C.al j) _) = _
  rw [C.refl_xp hp, C.refl_xp (by rw [real_inner_comm, hp])]
  congr 1; ring

theorem pow_xp {i j : I} {p : ℝ} (hp : ⟪C.al i, C.al j⟫_ℝ = -2 * Real.cos p) (k : ℕ) (t : ℝ) :
    ((refl (C.al i) * refl (C.al j)) ^ k) (C.xp i j p t) = C.xp i j p (t + 2 * k * p) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change ((refl (C.al i) * refl (C.al j)) ^ k) ((refl (C.al i) * refl (C.al j)) _) = _
    rw [C.mul_xp hp, ih]
    congr 1; push_cast; ring

theorem xp_root {p : ℝ} (hs : Real.sin p ≠ 0) (k : ℕ) : ∀ {i j : I}, ⟪C.al i, C.al j⟫_ℝ = -2 * Real.cos p →
    (Real.sin p)⁻¹ • C.xp i j p (k * p) ∈ C.Phi := by
  induction k with
  | zero =>
    intro i j _
    have : (Real.sin p)⁻¹ • C.xp i j p ((0 : ℕ) * p) = C.al i := by
      unfold xp; simp [smul_smul, hs]
    rw [this]; exact C.al_mem i
  | succ k ih =>
    intro i j hp
    have h1 := C.root_mem (C.refl_mem i) (ih (i := j) (j := i) (by rw [real_inner_comm, hp]))
    rw [map_smul, C.refl_xp (by rw [real_inner_comm, hp])] at h1
    convert h1 using 3
    push_cast; ring

/-- `(α_i, α_j) = - 2 cos (π / N)` with `N` the order of `s_i s_j`, and `N ≥ 2`. -/
theorem inner_eq {i j : I} (hij : i ≠ j) : 2 ≤ orderOf (refl (C.al i) * refl (C.al j)) ∧
    ⟪C.al i, C.al j⟫_ℝ = -2 * Real.cos (π / orderOf (refl (C.al i) * refl (C.al j))) := by
  set t := ⟪C.al i, C.al j⟫_ℝ with ht
  have t0 : t ≤ 0 := C.inner_nonpos hij
  have t2 : -2 < t := C.inner_gt hij
  set p := Real.arccos (-t / 2) with hpdef
  have hcos : Real.cos p = -t / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hp : ⟪C.al i, C.al j⟫_ℝ = -2 * Real.cos p := by rw [hcos, ← ht]; ring
  have p0 : 0 < p := Real.arccos_pos.2 (by linarith)
  have p1 : p ≤ π / 2 := Real.arccos_le_pi_div_two.2 (by linarith)
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin p := Real.sin_pos_of_pos_of_lt_pi p0 (by linarith)
  have hex : ∃ k : ℕ, π ≤ k * p := by
    obtain ⟨k, hk⟩ := exists_nat_ge (π / p)
    exact ⟨k, (div_le_iff₀ p0).1 hk⟩
  set N := Nat.find hex with hN
  have hN1 : π ≤ N * p := Nat.find_spec hex
  have hN2 : 2 ≤ N := by
    by_contra h
    have : (N : ℝ) ≤ 1 := by exact_mod_cast (by omega : N ≤ 1)
    nlinarith
  have hN3 : ((N - 1 : ℕ) : ℝ) * p < π := not_le.1 (Nat.find_min hex (by omega))
  have hc : ((N - 1 : ℕ) : ℝ) = N - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ N)]; ring
  have hN4 : 0 < ((N - 1 : ℕ) : ℝ) * p := by
    have : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
    positivity
  have hNp : (N : ℝ) * p = π := by
    have h1 := C.xp_root hs.ne' (N - 1) hp
    have e : (Real.sin p)⁻¹ • C.xp i j p (((N - 1 : ℕ) : ℝ) * p) =
        ((Real.sin p)⁻¹ * Real.sin (N * p)) • C.al i + ((Real.sin p)⁻¹ * Real.sin (((N - 1 : ℕ) : ℝ) * p)) • C.al j := by
      unfold xp
      rw [smul_add, smul_smul, smul_smul]
      congr 4
      rw [hc]; ring
    rw [e] at h1
    have h2 := C.plane_sign hij h1 (by have := Real.sin_pos_of_pos_of_lt_pi hN4 hN3; positivity)
    have h3 : 0 ≤ Real.sin (N * p) := by
      by_contra h
      have := mul_neg_of_pos_of_neg (inv_pos.2 hs) (not_le.1 h)
      linarith
    by_contra hne
    have h4 : π < N * p := lt_of_le_of_ne hN1 (Ne.symm hne)
    have h5 : N * p < 2 * π := by rw [hc] at hN3; nlinarith
    have h6 : 0 < Real.sin (N * p - π) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h6
    linarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpN : p = π / N := by field_simp; linarith
  set g := refl (C.al i) * refl (C.al j) with hg
  have hgi : (g ^ N) (C.al i) = C.al i := by
    have h1 := C.pow_xp hp N 0
    have h2 : C.xp i j p (0 + 2 * N * p) = C.xp i j p 0 := by
      unfold xp
      rw [show (0 : ℝ) + 2 * N * p + p = (0 + p) + 2 * π by rw [← hNp]; ring, Real.sin_add_two_pi,
        show (0 : ℝ) + 2 * N * p = 0 + 2 * π by rw [← hNp]; ring, Real.sin_add_two_pi]
    rw [h2] at h1
    have h3 : C.xp i j p 0 = Real.sin p • C.al i := by unfold xp; simp
    rw [h3, map_smul] at h1
    exact smul_right_injective V hs.ne' h1
  have hgj : (g ^ N) (C.al j) = C.al j := by
    have h1 := C.pow_xp hp N (-p)
    have h2 : C.xp i j p (-p + 2 * N * p) = C.xp i j p (-p) := by
      unfold xp
      rw [show -p + 2 * N * p + p = (-p + p) + 2 * π by rw [← hNp]; ring, Real.sin_add_two_pi,
        show -p + 2 * N * p = -p + 2 * π by rw [← hNp]; ring, Real.sin_add_two_pi]
    rw [h2] at h1
    have h3 : C.xp i j p (-p) = (-Real.sin p) • C.al j := by unfold xp; simp
    rw [h3, map_smul] at h1
    exact smul_right_injective V (neg_ne_zero.2 hs.ne') h1
  have hfix : ∀ y, ⟪C.al i, y⟫_ℝ = 0 → ⟪C.al j, y⟫_ℝ = 0 → ∀ k : ℕ, (g ^ k) y = y := by
    intro y hi hj k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ]
      change (g ^ k) (refl (C.al i) (refl (C.al j) y)) = y
      rw [refl_apply (C.norm_two j), hj, zero_smul, sub_zero, refl_apply (C.norm_two i), hi, zero_smul, sub_zero, ih]
  have hgN : g ^ N = 1 := by
    ext x
    change (g ^ N) x = x
    haveI : FiniteDimensional ℝ (Submodule.span ℝ {C.al i, C.al j}) :=
      FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
    have hx : x ∈ Submodule.span ℝ {C.al i, C.al j} ⊔ (Submodule.span ℝ {C.al i, C.al j})ᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
    have hz' := (Submodule.mem_orthogonal _ _).1 hz
    rw [map_add, map_add, map_smul, map_smul, hgi, hgj,
      hfix z (hz' _ (Submodule.subset_span (by simp))) (hz' _ (Submodule.subset_span (by simp))) N]
  have hdvd : ∀ k : ℕ, g ^ k = 1 → N ∣ k := by
    intro k hk
    have h1 := C.pow_xp hp k 0
    rw [← hg, hk] at h1
    change C.xp i j p 0 = _ at h1
    have h2 : Real.sin (2 * k * p) = 0 ∧ Real.sin (2 * k * p + p) = Real.sin p := by
      have hi := congrArg (fun x => C.al.repr x i) h1
      have hj := congrArg (fun x => C.al.repr x j) h1
      simp [xp, Finsupp.single_apply, hij, hij.symm] at hi hj
      exact ⟨hj.symm, hi.symm⟩
    have h3 : Real.cos (2 * k * p) = 1 := by
      have := h2.2
      rw [Real.sin_add, h2.1, zero_mul, zero_add] at this
      exact mul_right_cancel₀ hs.ne' (by rw [this, one_mul])
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h3
    have h4 : (n : ℝ) * N = k := by
      have h5 : (n : ℝ) * (2 * (N * p)) = 2 * k * p := by rw [hNp]; exact hn
      have : ((n : ℝ) * N - k) * (2 * p) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have h6 : n * (N : ℤ) = (k : ℤ) := by exact_mod_cast h4
    exact Int.natCast_dvd_natCast.1 ⟨n, by rw [← h6]; ring⟩
  have hord : orderOf g = N :=
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hgN) (hdvd _ (pow_orderOf_eq_one g))
  rw [hord]
  exact ⟨hN2, by rw [← hpN]; exact hp⟩

end Cox

end HeadA3

end 

noncomputable section 

open scoped InnerProductSpace Classical

open Module Real F16

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

namespace HeadA3

namespace Cox

variable {I V : Type} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (C : Cox I V)

attribute [local instance] Cox.fin

instance finW : Finite C.W := C.fin

variable (J : Finset I) (hJ : C.Colouring J)

variable {om : I → V} (hom : C.IsWeights om)

include hom

omit hom

include hom

omit hom

end Cox

end HeadA3

end 
