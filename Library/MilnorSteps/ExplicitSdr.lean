/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.ConeSdr
public import Library.MilnorSteps.ExReal
public import Library.MilnorSteps.LevHomeo
public import Library.MilnorTools.RayC
public import Library.MilnorTools.HopfGeTwo
public import Library.MilnorTools.FacesOne
public import Mathlib
public import Library.MilnorTools.ExistsSplitTop
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.ParkingComplex.Step56.Rot
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step56.Base
public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step62.Main
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.CosNonnegOfNeOne
public import Library.ParkingComplex.Step13.Para
public import Library.ParkingComplex.Step26.Basic
public import Library.ParkingComplex.Step26.Glue
public import Library.ParkingComplex.Step25.Main
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Ring
public import Library.MilnorTools.BrOfLe
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step60.Rot
public import Library.ParkingComplex.Step61.RankApi
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.Tactic
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step9.Bic
public import Library.ParkingComplex.Step81.MainOpt
public import Library.ParkingComplex.Step60.Gamma
public import Library.ParkingComplex.Step39.Shared
public import Library.ParkingComplex.Step39.SxSign
public import Library.ParkingComplex.Tool90.Main
public import Library.MilnorTools.DualExtCobOnFace
public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.BasisFromLinkCycles
public import Library.MilnorTools.TauImageLabels
public import Library.MilnorTools.ExtendPartnerOfFolds
public import Library.MilnorTools.ZeroPairingForCompat
public import Library.MilnorTools.UniqueClusterOfCardEq
public import Library.MilnorTools.ActVertexInjective
public import Library.MilnorTools.IncidenceInOrder
public import Library.ParkingComplex.Step49.ProdApi
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Library.ParkingComplex.Step4.TopUct
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step4.RelChain
public import Library.ParkingComplex.Step44.JvS
public import Library.ParkingComplex.Step44.JvSR
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step44.RLift
public import Library.ParkingComplex.Step44.OptApi
public import Library.MilnorTools.RankOfShelling
public import Library.MilnorTools.RankFromShelling
public import Library.MilnorTools.IsgnImageInvolution
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.RootFixedOfCommute
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Library.MilnorTools.ClusterSpanOfWallZero
public import Library.MilnorTools.LayerCounts
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step49.StabApi
public import Library.ParkingComplex.Step59.BaseApi
public import Library.MilnorTools.ExistsPolyChoose
public import Library.ParkingComplex.Step62.Shared
public import Library.MilnorTools.ListOfFace
public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step47.Shared
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step47.BlkApi
public import Library.MilnorTools.ZpwImageZero
public import Library.MilnorTools.ForkAltProdZero
public import Library.MilnorTools.RfReflOfNotMem
public import Library.MilnorTools.MemFacFalse
public import Library.MilnorTools.ImageCones
public import Library.ParkingComplex.Step79.Kit
public import Library.ParkingComplex.Step84.Plugs
public import Library.ParkingComplex.Tool77.Main
public import Library.ParkingComplex.Tool80.Main
public import Library.ParkingComplex.Tool191.Main
public import Library.MilnorTools.SheetMemFacets
public import Library.ParkingComplex.Step79.MainOpt
public import Library.ParkingComplex.Step84.Main
public import Library.ParkingComplex.Step84.Opt
public import Library.MilnorTools.WindowMatrixEqShear
public import Library.ParkingComplex.Step24.Glue
public import Library.ParkingComplex.Step8.BR
public import Library.MilnorTools.SignFan
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Linarith
public import Library.MilnorTools.NonnegIff
public import Library.MilnorTools.MulAp
public import Library.MilnorTools.BasisUnique
public import Library.ParkingComplex.Tool198.Main
public import Library.ParkingComplex.Step28.Glue
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Invariance
public import Library.ThirdParty.AlgebraicTopology.Singular.Excision
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroupoid.Glue
public import Library.ThirdParty.AlgebraicTopology.Singular.LocalHomology.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Topology.PartialHomeomorph.Defs
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Library.ThirdParty.Algebra.Group.ZMultiples
public import Library.ThirdParty.AlgebraicTopology.Singular.DirectedUnion
public import Mathlib.Order.Filter.Basic
public import Library.ThirdParty.Algebra.Homology.ShortComplex.ShortExact
public import Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
public import Library.ThirdParty.CategoryTheory.Limits.Shapes.Biproduct
public import Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.Relative
public import Library.ThirdParty.Topology.Category.TopPair
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Library.ThirdParty.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Library.ThirdParty.Algebra.Module.Equiv.SpanSingleton
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.Homotopy.Affine
public import Library.MilnorTools.ZtZtNe
public import Library.MilnorTools.ColOmOther
public import Library.MilnorTools.InvOfBase
public import Library.MilnorTools.ImrOneAdd
public import Library.MilnorTools.SumNonposZero
public import Library.MilnorTools.LdChartSymm
public import Library.MilnorTools.MemClTube
public import Library.MilnorTools.OmegaUnique
public import Library.MilnorTools.OrientBelongs
public import Library.MilnorTools.AddIso
public import Library.MilnorTools.ExpSmulSmul
public import Library.MilnorTools.AllOfHol
public import Library.MilnorTools.VMSimples

@[expose] public section

/-!
# An explicit copy of the complex in the level of a good form

HAND PROOF. Let `K` be the image of the cone over `CPF^(m)(W)` under the inverse of the period map `Ψ`, and let `P` be a good form of degree `D = mh + 2` with a positive real part on `K`. (1) `cpx_sec`: `x ↦ Ψ^(-1)(∑ x_v ρ(v))` is a continuous equivariant map of `|CPF^(m)(W)|` to `K` that meets each ray of `K` in one point,
because the coordinates of a point of the fan are unique and `Ψ` takes rays to rays. (2) `pos_lev`: with `λ(z) = P(z)^(-1/D) z`, the set `λ(K)` is closed in the level `P = 1` and is a strong deformation retract that commutes with `W × μ_D`; this is the general statement for cones, with the deformation of the fan onto the cone of the first copy.
`explicit_sdr` writes the same with the formula for `λ`. (3) `pos_copy`: `λ ∘ (1)` is an embedding, so the level has an equivariant copy of `|CPF^(m)(W)|` (`IsCopy`). (4) `copy_all`: let `Q` be any good form of degree `D`. Some good form near a given positive form is positive on `K`, and its level is equivariantly homeomorphic to the level of `Q`. For the
other direction of the rotation use the complex conjugation, which goes from the level of the conjugate form to the level of `Q` (`cjH`).

FIDELITY. This is a support file; it states no printed result by itself. The statements for the paper are in the folder `MilnorFibres/`.
-/

set_option maxHeartbeats 4000000

noncomputable section

namespace PLF5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT MILROT

open MvPolynomial (eval)

open Topology Function

open scoped unitInterval

/-- `X` contains an equivariant copy of `A` as a closed subset that is a strong equivariant deformation retract. `aA` is the action on `A`. -/
def IsCopy {G A X : Type} [Group G] [TopologicalSpace A] [TopologicalSpace X] [MulAction G X] (aA : G → A → A) : Prop :=
  ∃ ι : C(A, X), IsClosedEmbedding ι ∧ (∀ g t, ι (aA g t) = g • ι t) ∧
    ∃ H : C(I × X, X), (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) ∈ Set.range ι) ∧ (∀ s t, H (s, ι t) = ι t) ∧ ∀ (g : G) s x, H (s, g • x) = g • H (s, x)

theorem IsCopy.map {G A X Y : Type} [Group G] [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {aA aA' : G → A → A}
    (h : IsCopy (X := X) aA) (τ : G → G) (e : X ≃ₜ Y) (he : ∀ g x, e (τ g • x) = g • e x) (ha : ∀ g t, aA' g t = aA (τ g) t) : IsCopy (X := Y) aA' := by
  obtain ⟨ι, h1, h2, H, a1, a2, a3, a4⟩ := h
  have he' : ∀ g y, e.symm (g • y) = τ g • e.symm y := fun g y => by rw [Homeomorph.symm_apply_eq, he, e.apply_symm_apply]
  refine ⟨⟨fun t => e (ι t), e.continuous.comp ι.continuous⟩, e.isClosedEmbedding.comp h1, fun g t => ?_, ⟨fun p => e (H (p.1, e.symm p.2)), by fun_prop⟩, fun y => ?_, fun y => ?_, fun s t => ?_, fun g s y => ?_⟩
  · show e (ι (aA' g t)) = g • e (ι t)
    rw [ha, h2, he]
  · show e (H (0, e.symm y)) = y
    rw [a1, e.apply_symm_apply]
  · obtain ⟨t, ht⟩ := a2 (e.symm y)
    exact ⟨t, congrArg e ht⟩
  · show e (H (s, e.symm (e (ι t)))) = e (ι t)
    rw [e.symm_apply_apply, a3]
  · show e (H (s, e.symm (g • y))) = g • e (H (s, e.symm y))
    rw [he', a4, he]

section Core

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hM hm2 hst hH in
theorem cpx_sec :
    letI := vtA hM χ hm2; haveI := vtA_inv hM χ hm2
    ∃ u : C(R (Kx χ m), KK hM χ hm2 hst hH), (∀ (g : GG cs (m * χ.order + 2)) t, u (g • t) = g • u t) ∧
      (∀ x y (c : ℝ), 0 < c → (u x).1 = c • (u y).1 → x = y) ∧ ∀ z : KK hM χ hm2 hst hH, ∃ x, ∃ c : ℝ, 0 < c ∧ z.1 = c • (u x).1 := by
  letI := vtA hM χ hm2
  haveI := vtA_inv hM χ hm2
  let ρ : VT χ m → B → ℂ := fun v => rc χ (m := m) (vv v)
  have hρ : ∀ (g : GG cs (m * χ.order + 2)) v, ρ (g • v) = g • ρ v := fun g v => mvx_rc hM χ hm2 g v
  have uq : ∀ s ∈ Kx χ m, ∀ t ∈ Kx χ m, ∀ a b : VT χ m → ℝ, (∀ v, 0 ≤ a v) → (∀ v, 0 ≤ b v) → (∀ v, v ∉ s → a v = 0) → (∀ v, v ∉ t → b v = 0) → ∑ v, a v • ρ v = ∑ v, b v • ρ v → a = b :=
    fun s hs t ht a b a0 b0 a1 b1 e => kx_uq hM χ hm2 hs ht a0 b0 a1 b1 e
  have hC := CC_iff hM χ hm2 hst hH
  let F0 : R (Kx χ m) → B → ℂ := fun x => ∑ v, x.1 v • ρ v
  have F0c : Continuous F0 := continuous_finsetSum _ fun v _ => ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  have F0ne : ∀ x, F0 x ≠ 0 := fun x h => by
    obtain ⟨a, b, s, hs, c⟩ := mem_co.1 x.2
    have h1 := uq s hs ∅ (kx_empty hM χ hm2) x.1 (fun _ => 0) a (fun _ => le_rfl) c (fun _ _ => rfl) (h.trans (by simp))
    rw [h1] at b; simp at b
  have F0C : ∀ x, F0 x ∈ CC hM χ hm2 hst hH := fun x => by
    obtain ⟨a, b, s, hs, c⟩ := mem_co.1 x.2
    refine (hC _).2 ⟨F0ne x, s, hs, x.1, fun v _ => a v, ?_⟩
    exact (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [c v hv, zero_smul]).symm
  have F0g : ∀ (g : GG cs (m * χ.order + 2)) x, F0 (g • x) = g • F0 x := fun g x => by
    change ∑ v, x.1 (g⁻¹ • v) • ρ v = g • ∑ v, x.1 v • ρ v
    rw [Finset.smul_sum, ← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (VT χ m))]
    refine Finset.sum_congr rfl fun v _ => ?_
    change x.1 (g⁻¹ • g • v) • ρ (g • v) = _
    rw [inv_smul_smul, hρ, ← smul_comm g]
  have ray : ∀ {t : ℝ}, 0 < t → ∀ z, Ps Φ' (t • z) = t ^ (((m : ℝ) * χ.order + 2) / 2) • Ps Φ' z := fun ht z => KEYEXT.ray_c hM χ (by omega) hst hH ht z
  have uK : ∀ x, (Ps Φ').symm (F0 x) ∈ SETCMP.KC cs χ st m Φ' := fun x => F0C x
  have hu : ∀ x, Ps Φ' ((Ps Φ').symm (F0 x)) = F0 x := fun x => (Ps Φ').apply_symm_apply _
  let u : C(R (Kx χ m), KK hM χ hm2 hst hH) := ⟨fun x => ⟨(Ps Φ').symm (F0 x), uK x⟩, ((Ps Φ').symm.continuous.comp F0c).subtype_mk _⟩
  refine ⟨u, fun g t => Subtype.ext ?_, fun x y c hc h => ?_, fun z => ?_⟩
  · change (Ps Φ').symm (F0 (g • t)) = g • (Ps Φ').symm (F0 t)
    rw [F0g, Psi_G χ hH]
  · have h2 := congrArg (Ps Φ') h
    change Ps Φ' ((Ps Φ').symm (F0 x)) = Ps Φ' (c • (Ps Φ').symm (F0 y)) at h2
    rw [ray hc, hu, hu] at h2
    have qy := Real.rpow_pos_of_pos hc (((m : ℝ) * χ.order + 2) / 2)
    set β := c ^ (((m : ℝ) * χ.order + 2) / 2)
    obtain ⟨a, b, s, hs, k⟩ := mem_co.1 x.2
    obtain ⟨a', b', s', hs', k'⟩ := mem_co.1 y.2
    have h3 := uq s hs s' hs' x.1 (fun v => β * y.1 v) a (fun v => mul_nonneg qy.le (a' v)) k (fun v hv => by change _ * _ = _; rw [k' v hv, mul_zero]) (by
      rw [show ∑ v, (β * y.1 v) • ρ v = β • ∑ v, y.1 v • ρ v by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [mul_smul]]
      exact h2)
    have h4 : 1 = β := by
      have := congrArg (fun a : VT χ m → ℝ => ∑ v, a v) h3
      simp only [← Finset.mul_sum] at this
      rw [b, b', mul_one] at this; exact this
    refine Subtype.ext (h3.trans (funext fun v => ?_))
    change β * y.1 v = y.1 v
    rw [← h4, one_mul]
  · have hzC : Ps Φ' z.1 ∈ CC hM χ hm2 hst hH := by
      change (Ps Φ').symm (Ps Φ' z.1) ∈ KK hM χ hm2 hst hH; rw [Homeomorph.symm_apply_apply]; exact z.2
    obtain ⟨h1, s, hs, l, hl', e⟩ := (hC _).1 hzC
    let l' : VT χ m → ℝ := fun v => if v ∈ s then l v else 0
    have l0 : ∀ v, 0 ≤ l' v := fun v => by change 0 ≤ if v ∈ s then l v else 0; split_ifs with h; exacts [hl' v h, le_rfl]
    have l1 : ∀ v, v ∉ s → l' v = 0 := fun v hv => if_neg hv
    have e' : Ps Φ' z.1 = ∑ v, l' v • ρ v := by
      rw [e]
      refine (Finset.sum_congr rfl fun v hv => ?_).trans (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [l1 v hv, zero_smul])
      change _ = (if v ∈ s then l v else 0) • ρ v
      rw [if_pos hv]
    have lp : 0 < ∑ v, l' v := by
      refine (Finset.sum_nonneg fun v _ => l0 v).lt_of_ne fun h => h1 ?_
      rw [e']
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun v _ => l0 v).1 h.symm v hv, zero_smul]
    let x : R (Kx χ m) := ⟨fun v => (∑ v, l' v)⁻¹ * l' v, mem_co.2 ⟨fun v => mul_nonneg (inv_nonneg.2 lp.le) (l0 v), by rw [← Finset.mul_sum, inv_mul_cancel₀ lp.ne'], s, hs, fun v hv => by rw [l1 v hv, mul_zero]⟩⟩
    have e2 : F0 x = (∑ v, l' v)⁻¹ • Ps Φ' z.1 := by
      rw [e', Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ => by change (_ * _) • _ = _; rw [mul_smul]
    have dp : 0 < ((m : ℝ) * χ.order + 2) / 2 := by positivity
    set b := (∑ v, l' v)⁻¹ with hb
    have bp : 0 < b := inv_pos.2 lp
    have cp : 0 < b ^ (((m : ℝ) * χ.order + 2) / 2)⁻¹ := Real.rpow_pos_of_pos bp _
    have e3 : (Ps Φ').symm (F0 x) = b ^ (((m : ℝ) * χ.order + 2) / 2)⁻¹ • z.1 := by
      apply (Ps Φ').injective
      rw [hu, ray cp, e2]
      congr 1
      rw [← Real.rpow_mul bp.le, inv_mul_cancel₀ dp.ne', Real.rpow_one]
    refine ⟨x, (b ^ (((m : ℝ) * χ.order + 2) / 2)⁻¹)⁻¹, inv_pos.2 cp, ?_⟩
    change z.1 = _ • (Ps Φ').symm (F0 x)
    rw [e3, smul_smul, inv_mul_cancel₀ cp.ne', one_smul]

theorem dne (χ : Bicolouring cs) (m : ℕ) : m * χ.order + 2 ≠ 0 := by omega

include hM hm2 hst hH in
/-- the explicit set in the level of a good form with positive real part on the period cone: `λ(K)` is closed and is a strong equivariant deformation retract -/
theorem pos_lev {P : MvPolynomial B ℂ} (hP : IsGood cs (m * χ.order + 2) P) (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) :
    ∃ hKU : ∀ z ∈ KK hM χ hm2 hst hH, z ∈ (hP.goodF (dne χ m)).U,
      IsClosed (Set.range fun x : KK hM χ hm2 hst hH => (hP.goodF (dne χ m)).lam (inc hKU x)) ∧
      ∃ H : C(I × (hP.goodF (dne χ m)).M, (hP.goodF (dne χ m)).M), (∀ y, H (0, y) = y) ∧ (∀ y, H (1, y) ∈ Set.range fun x : KK hM χ hm2 hst hH => (hP.goodF (dne χ m)).lam (inc hKU x)) ∧
        (∀ t, ∀ y ∈ Set.range (fun x : KK hM χ hm2 hst hH => (hP.goodF (dne χ m)).lam (inc hKU x)), H (t, y) = y) ∧ ∀ (g : GG cs (m * χ.order + 2)) t y, H (t, g • y) = g • H (t, y) := by
  have hD0 : m * χ.order + 2 ≠ 0 := by omega
  haveI : NeZero (m * χ.order + 2) := ⟨hD0⟩
  have hF := hP.goodF hD0
  have hKU : ∀ z ∈ KK hM χ hm2 hst hH, z ∈ hF.U := fun z hz => hpos z hz
  have hne : ∀ z ∈ SETCMP.KC cs χ st m Φ', eval z P ≠ 0 := fun z hz h => by have := hpos z hz; rw [h] at this; simp at this
  have rs : ∀ (t : ℝ) (z : B → ℂ), (t : ℂ) • z = t • z := fun t z => algebraMap_smul ℂ t z
  have rn : ∀ z : hF.U, rr χ st m Φ' z.1 ≠ 0 := fun z h0 => by
    obtain ⟨y, hy, e⟩ := rr_zero hM χ hm2 hst hH (hF.U_ne z.2) h0
    have h1 : 0 < (eval z.1 P).re := z.2
    have h2 : Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) ^ (m * χ.order + 2) = -1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
      congr 1
      have : ((m : ℂ) * χ.order + 2) ≠ 0 := by exact_mod_cast hD0
      push_cast; field_simp
    rw [e, ev_smul hP.hom, h2] at h1
    have h3 := hpos y hy
    simp at h1; linarith
  let r : C(hF.U, KK hM χ hm2 hst hH) := ⟨fun z => ⟨rr χ st m Φ' z.1, rr_mem hM χ hm2 hst hH (rn z)⟩, ((rr_cont hM χ hm2 hst).comp continuous_subtype_val).subtype_mk _⟩
  have hr : Eqv (GG cs (m * χ.order + 2)) r := fun g z => Subtype.ext (rr_G hM χ hm2 hst hH g z.1)
  have hrK : ∀ z : KK hM χ hm2 hst hH, r ⟨z.1, hKU z.1 z.2⟩ = z := fun z => Subtype.ext (rr_id hM χ hm2 hst hH z.2)
  have hi : GHo (GG cs (m * χ.order + 2)) ((inc hKU).comp r) (ContinuousMap.id hF.U) := by
    obtain ⟨Ph, h1, -, f', h2, -, h3⟩ := (unitProof_MILROTRED_free B W M cs hM χ m hm2 st hst Φ' hH P hP.hom hP.inv hne).2.2.1 hP hpos
    have e1 : Ph = hF.lam.comp (inc hKU) := ContinuousMap.ext fun x => Subtype.ext ((h1 x).trans (by
      change _ = ex (m * χ.order + 2) 0 (eval x.1 P) • x.1
      unfold SETCMP.rho ex
      congr 2
      push_cast; ring))
    rw [e1] at h3
    have ei : Eqv (GG cs (m * χ.order + 2)) (inc hKU) := fun _ _ => rfl
    have ej : Eqv (GG cs (m * χ.order + 2)) (inc hF.M_U) := fun _ _ => rfl
    let g : C(hF.U, KK hM χ hm2 hst hH) := f'.comp hF.lam
    have eg : Eqv (GG cs (m * χ.order + 2)) g := fun k x => by change f' (hF.lam (k • x)) = k • f' (hF.lam x); rw [hF.lam_eqv]; exact h2 k _
    have x1 : GHo (GG cs (m * χ.order + 2)) ((inc hF.M_U).comp (hF.lam.comp ((inc hKU).comp g))) ((inc hKU).comp g) := hF.inc_lam.right ((inc hKU).comp g) (fun k x => by change inc hKU (g (k • x)) = _; rw [eg]; rfl)
    have x2 : GHo (GG cs (m * χ.order + 2)) ((inc hF.M_U).comp (hF.lam.comp ((inc hKU).comp g))) ((inc hF.M_U).comp hF.lam) := (h3.right hF.lam hF.lam_eqv).left (inc hF.M_U) ej
    have b' : GHo (GG cs (m * χ.order + 2)) ((inc hKU).comp g) (ContinuousMap.id hF.U) := x1.symm.trans (x2.trans hF.inc_lam)
    have x3 : GHo (GG cs (m * χ.order + 2)) (r.comp ((inc hKU).comp g)) (r.comp (ContinuousMap.id hF.U)) := b'.left r hr
    have e3 : r.comp ((inc hKU).comp g) = g := ContinuousMap.ext fun x => hrK (g x)
    rw [e3, ContinuousMap.comp_id] at x3
    exact ((x3.left (inc hKU) ei).symm).trans b'
  obtain ⟨HU, u0, u1, u2, u3⟩ := cone_sdr hF (KK hM χ hm2 hst hH) hKU r hr hrK hi
  exact ⟨hKU, lev_sdr hF (KK hM χ hm2 hst hH) hKU (KC_closed hM χ hm2 hst hH) (fun c hc z hz => by rw [← rs]; exact KC_real hM χ hm2 hst hH hc hz)
    (fun z hz u hu h => circ hM χ hm2 hst hH hz hu h) HU u0 u1 u2 u3⟩

include hM hm2 hst hH in
theorem explicit_sdr {P : MvPolynomial B ℂ} (hP : IsGood cs (m * χ.order + 2) P) (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) :
    IsClosed {y : hP.Lev | ∃ x ∈ SETCMP.KC cs χ st m Φ', (y : B → ℂ) = (eval x P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • x} ∧
      ∃ H : C(I × hP.Lev, hP.Lev), (∀ y, H (0, y) = y) ∧ (∀ y, ∃ x ∈ SETCMP.KC cs χ st m Φ', (H (1, y) : B → ℂ) = (eval x P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • x) ∧
        (∀ t (y : hP.Lev), (∃ x ∈ SETCMP.KC cs χ st m Φ', (y : B → ℂ) = (eval x P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • x) → H (t, y) = y) ∧
        ∀ (g : GG cs (m * χ.order + 2)) t y, H (t, g • y) = g • H (t, y) := by
  obtain ⟨hKU, h1, H, a0, a1, a2, a3⟩ := pos_lev hM χ hm2 hst hH hP hpos
  have key : ∀ y : hP.Lev, y ∈ (Set.range fun x : KK hM χ hm2 hst hH => (hP.goodF (dne χ m)).lam (inc hKU x)) ↔
      ∃ x ∈ SETCMP.KC cs χ st m Φ', (y : B → ℂ) = (eval x P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • x := fun y => by
    have e : ∀ x : B → ℂ, ex (m * χ.order + 2) 0 (eval x P) • x = (eval x P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • x := fun x => by
      unfold ex; congr 2; push_cast; ring
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, e x.1⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨⟨x, hx⟩, Subtype.ext ((e x).trans h.symm)⟩
  refine ⟨?_, H, a0, fun y => (key _).1 (a1 y), fun t y h => a2 t y ((key y).2 h), a3⟩
  have e : {y : hP.Lev | ∃ x ∈ SETCMP.KC cs χ st m Φ', (y : B → ℂ) = (eval x P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • x} =
      Set.range fun x : KK hM χ hm2 hst hH => (hP.goodF (dne χ m)).lam (inc hKU x) := Set.ext fun y => (key y).symm
  rw [e]; exact h1

include hM hm2 hst hH in
/-- the copy in the level of a good form with positive real part on the period cone -/
theorem pos_copy {P : MvPolynomial B ℂ} (hP : IsGood cs (m * χ.order + 2) P) (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) :
    letI := vtA hM χ hm2; haveI := vtA_inv hM χ hm2
    IsCopy (X := hP.Lev) (fun (g : GG cs (m * χ.order + 2)) (t : R (Kx χ m)) => g • t) := by
  letI := vtA hM χ hm2
  haveI := vtA_inv hM χ hm2
  have hD0 : m * χ.order + 2 ≠ 0 := dne χ m
  have hne : ∀ z ∈ SETCMP.KC cs χ st m Φ', eval z P ≠ 0 := fun z hz h => by have := hpos z hz; rw [h] at this; simp at this
  have rs : ∀ (t : ℝ) (z : B → ℂ), (t : ℂ) • z = t • z := fun t z => algebraMap_smul ℂ t z
  have hF := hP.goodF hD0
  obtain ⟨hKU, -, H, a0, a1, a2, a3⟩ := pos_lev hM χ hm2 hst hH hP hpos
  obtain ⟨u, ug, ui, us⟩ := cpx_sec hM χ hm2 hst hH
  haveI := co_compact (L := Kx χ m)
  let ι : C(R (Kx χ m), hP.Lev) := hF.lam.comp ((inc hKU).comp u)
  have ιi : Injective ι := fun x y h => by
    have h1 : ex (m * χ.order + 2) 0 (eval (u x).1 P) • (u x).1 = ex (m * χ.order + 2) 0 (eval (u y).1 P) • (u y).1 := congrArg Subtype.val h
    have nz : ∀ t, ex (m * χ.order + 2) 0 (eval (u t).1 P) ≠ 0 := fun t h0 => by
      have := ex_pow hD0 (hne _ (u t).2) 0
      rw [h0, zero_pow hD0] at this; simp at this
    set w : ℂ := (ex (m * χ.order + 2) 0 (eval (u x).1 P))⁻¹ * ex (m * χ.order + 2) 0 (eval (u y).1 P) with hw
    have h2 : (u x).1 = w • (u y).1 := by rw [hw, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (nz x), one_smul]
    have w0 : w ≠ 0 := mul_ne_zero (inv_ne_zero (nz x)) (nz y)
    have c0 : 0 < ‖w‖ := norm_pos_iff.2 w0
    have c1 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
    have h3 : ((‖w‖⁻¹ : ℝ) : ℂ) • (u x).1 = (((‖w‖⁻¹ : ℝ) : ℂ) * w) • (u y).1 := by rw [h2, smul_smul]
    have h4 : (((‖w‖⁻¹ : ℝ) : ℂ) * w) ^ (m * χ.order + 2) = 1 := circ hM χ hm2 hst hH (u y).2 (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 c0).le, inv_mul_cancel₀ c0.ne']) (by
      rw [← h3]; exact KC_real hM χ hm2 hst hH (inv_pos.2 c0) (u x).2)
    have h5 : w ^ (m * χ.order + 2) = ((‖w‖ ^ (m * χ.order + 2) : ℝ) : ℂ) := by
      have : w = (‖w‖ : ℂ) * (((‖w‖⁻¹ : ℝ) : ℂ) * w) := by push_cast; field_simp
      conv_lhs => rw [this, mul_pow, h4, mul_one]
      push_cast; rfl
    have h6 : eval (u x).1 P = ((‖w‖ ^ (m * χ.order + 2) : ℝ) : ℂ) * eval (u y).1 P := by rw [h2, ev_smul hP.hom, h5]
    rw [h6, ex_real hD0 c0 (hne _ (u y).2), mul_comm, mul_smul] at h1
    have h7 := smul_right_injective _ (nz y) h1
    refine ui x y ‖w‖ c0 ?_
    rw [← h7, rs, smul_smul, mul_inv_cancel₀ c0.ne', one_smul]
  have ιr : (Set.range fun x : KK hM χ hm2 hst hH => hF.lam (inc hKU x)) = Set.range ι := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, c, hc, e⟩ := us z
      exact ⟨x, (lam_ray hF (x := inc hKU z) (y := inc hKU (u x)) hc e).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨u x, rfl⟩
  refine ⟨ι, ι.continuous.isClosedEmbedding ιi, fun g t => ?_, H, a0, fun x => ιr ▸ a1 x, fun s t => a2 s _ (ιr ▸ ⟨t, rfl⟩), a3⟩
  change hF.lam (inc hKU (u (g • t))) = g • hF.lam (inc hKU (u t))
  rw [ug]
  exact hF.lam_eqv g (inc hKU (u t))

/-- complex conjugation between the levels of a form and of its conjugate -/
def cjH {D : ℕ} {Q : MvPolynomial B ℂ} (hQ : IsGood cs D Q) : hQ.cj.Lev ≃ₜ hQ.Lev where
  toFun z := ⟨cjv z.1, levC1 hQ z⟩
  invFun z := ⟨cjv z.1, levC2 hQ z⟩
  left_inv z := Subtype.ext (cjv_cjv _)
  right_inv z := Subtype.ext (cjv_cjv _)
  continuous_toFun := (cjv_c.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (cjv_c.comp continuous_subtype_val).subtype_mk _

include hM hm2 hst hH in
theorem copy_all {P₀ : MvPolynomial B ℂ} (h1 : P₀.IsHomogeneous (m * χ.order + 2)) (h2 : ∀ (w : W) z, eval (LINEZ.gC cs w z) P₀ = eval z P₀)
    (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P₀).re) (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q)
    (s : Bool) (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (h : IsRot χ m s a) :
    letI := a; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨h.inv⟩
    IsCopy (X := hQ.Lev) (fun (g : GG cs (m * χ.order + 2)) (t : R (Kx χ m)) => g • t) := by
  have hD : 2 ≤ m * χ.order + 2 := by omega
  obtain ⟨ε, hε, hs⟩ := SETCMP.pos_open h1 (KC_closed hM χ hm2 hst hH) (fun r hr z hz => KC_real hM χ hm2 hst hH hr hz) (fun z hz => hz.1) hpos Q hQ.hom
  obtain ⟨t, ht, hg⟩ := near_good (cs := cs) (by omega) h1 h2 hQ hε
  have key := pos_copy hM χ hm2 hst hH hg (hs t ht)
  cases s with
  | false =>
    have : a = vtA hM χ hm2 := MulAction.ext (funext fun g => funext fun v => IsRot.unique hM χ hm2 h (vtA_rot hM χ hm2) g v)
    subst this
    obtain ⟨e, he⟩ := lev_homeo hD hg hQ
    exact key.map id e he fun _ _ => rfl
  | true =>
    have : a = vtB hM χ hm2 := MulAction.ext (funext fun g => funext fun v => IsRot.unique hM χ hm2 h (vtB_rot hM χ hm2) g v)
    subst this
    obtain ⟨e, he⟩ := lev_homeo hD hg hQ.cj
    refine key.map (twg cs (m * χ.order + 2)) (e.trans (cjH hQ)) (fun g x => Subtype.ext ?_) fun _ _ => rfl
    change cjv (e (twg cs _ g • x)).1 = g • cjv (e x).1
    rw [he]
    exact twg_cj (by omega) g _

end Core

end PLF5

end
