/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Library.MilnorTools.SubMemMov
import Library.ParkingComplex.Step9.Main
import Library.MilnorTools.OsignInsertDelete
import Library.MilnorTools.SubsingletonHomologyHigh
import Library.MilnorTools.BrOfLe
import Library.MilnorTools.ImageEraseOfInjOn
import Library.MilnorTools.BasisFromLinkCycles
import Library.MilnorTools.ZeroPairingForCompat
import Library.MilnorTools.UniqueClusterOfCardEq
import Library.MilnorTools.LptLinearIndependentOfFace
import Library.MilnorTools.TauImageLabels
import Library.MilnorTools.EqOfClusterPairings
import Library.MilnorTools.NonnegOfReducedAppend
import Library.MilnorTools.RankMapField
import Library.MilnorTools.DualExtCobOnFace
import Library.MilnorTools.ExtendPartnerOfFolds
import Library.MilnorTools.ActVertexInjective
import Library.MilnorTools.PropositionOfAir
import Library.MilnorTools.NegSimpleCoord
import Library.MilnorTools.ThetaSurjective
import Batteries.Tactic.OpenPrivate
import Library.MilnorTools.TriangularOfRegions
import Library.MilnorTools.RestrictedFlatSetEq
import Library.MilnorTools.RootPositiveOrNegative
import Library.MilnorTools.IntervalRepresentative
import Library.MilnorTools.CardWXNeZero
import Library.MilnorTools.EGamGam
import Library.MilnorTools.LayerPositivity
import Library.MilnorTools.AlternatingWordTwoMulSucc
import Library.MilnorTools.NotIsNonnegNegSimpleRoot
import Library.ParkingComplex.Step48.Ncc
import Library.ParkingComplex.Step48.RlApi
import Library.ParkingComplex.Step48.RootApi
import Library.MilnorTools.FacesInOppositeFrame
import Library.MilnorTools.TakeSuccReverseProd
import Library.MilnorTools.FinrankAddLeOfInfEqBot
import Library.MilnorTools.OneSubSurjective
import Library.MilnorTools.GeometricRepresentationInvApplyApply
import Library.MilnorBase.RootSystem.FormB
import Library.ParkingComplex.Step49.Basic
import Library.MilnorTools.PureMinusOne
import Library.MilnorTools.FormNonnegOfNonneg
import Library.ParkingComplex.Step13.Para
import Library.ParkingComplex.Step2.Basic
import Library.MilnorTools.RotPEqRotMSwap
import Library.ParkingComplex.Step2.Defs
import Library.ParkingComplex.Step1.Main
import Library.ParkingComplex.Step2.CsContract
import Library.MilnorTools.RootFixedOfCommute
import Library.MilnorTools.EqOfAbsOrdOfEqLength
import Library.MilnorTools.ReflApply
import Library.MilnorTools.MapMemFacesPush
import Library.MilnorTools.PaperListExists
import Library.MilnorTools.GammaPEqGammaMSwap
import Library.MilnorTools.ProvedLemmaPairs
import Library.MilnorTools.ProvedCorollaries
import Library.MilnorTools.RootCoordinateDetSq
import Library.ParkingComplex.Tool84.Main
import Library.ParkingComplex.Step47.Shared
import Library.MilnorTools.FactorOfSplitQuotient
import Library.MilnorTools.ValLeftSub
import Library.ParkingComplex.Step25.TVGraph
import Library.MilnorTools.LColFalse
import Library.MilnorTools.ZtZtNe
import Library.MilnorTools.ColOmOther
import Library.MilnorTools.ForkAltProdZero
import Library.MilnorTools.SignFan
import Library.MilnorTools.FiniteOfFan
import Library.ParkingComplex.Tool5.Main
import Library.ParkingComplex.Step75.Basic
import Library.ParkingComplex.Tool6.Main
import Library.ParkingComplex.Tool8.Main
import Library.ParkingComplex.Tool11.Main
import Library.ParkingComplex.Tool12.Main
import Library.ParkingComplex.Tool13.Main
import Library.ParkingComplex.Tool14.Main
import Library.ParkingComplex.Tool15.Main
import Library.ParkingComplex.Step2.Main
import Library.ParkingComplex.Step16.Main
import Library.MilnorBase.RootSystem.FormBBridge
import Library.ParkingComplex.Step37.Glue
import Library.ParkingComplex.Tool22.Main
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Library.ParkingComplex.Step18.RkPiece
import Library.ParkingComplex.Step39.Basic
import Library.ParkingComplex.Step56.Base
import Library.ParkingComplex.Step18.Main
import Library.ParkingComplex.Step39.Main
import Library.ParkingComplex.Step56.Rot
import Library.ParkingComplex.Step59.Basic
import Library.ParkingComplex.Step13.Main
import Library.ParkingComplex.Step13.Glue
import Library.ParkingComplex.Step44.Main
import Library.ParkingComplex.Step44.MainOpt
import Library.ParkingComplex.Step47.Main
import Library.ParkingComplex.Step47.MainOpt
import Library.ParkingComplex.Step59.Orb
import Library.ParkingComplex.Step59.BaseApi
import Library.ParkingComplex.Step25.Main
import Mathlib.LinearAlgebra.Trace
import Library.ParkingComplex.Step59.OppAux
import Library.ParkingComplex.Tool34.Main
import Library.ParkingComplex.Step52.Shared
import Library.ParkingComplex.Step72.Main
import Library.ParkingComplex.Step1.Sphere
import Library.ParkingComplex.Step43.Main
import Library.ParkingComplex.Step7.Main
import Library.MilnorTools.WeightImageEqIffCosetEq
import Library.ParkingComplex.Tool38.Main
import Library.MilnorTools.IsgInsert
import Library.ParkingComplex.Step78.Main
import Library.MilnorBase.Noncrossing.InvariantTheory
import Library.MilnorBase.RootSystem.Fixer
import Library.MilnorBase.RootSystem.Main
import Library.MilnorBase.Noncrossing.ReflectionLength
import Library.MilnorTools.LayerCounts
import Library.MilnorTools.EvalZeroOfHom
import Library.MilnorTools.OpenSumCongr
import Library.MilnorTools.MutMMutM

/-!
# The quotient of the complexified space by the group, in the coordinates of an exchange atlas

HAND PROOF. `V_ℂ = V + iV` (`VC cs`). The points of `TT χ` are functions on the almost positive roots. `labFun b x` has the value `x_j` at the label `b_j` and `0` at the other labels; if `b` lists a cluster and `x ≥ 0`, it is in `TT χ`
(`labFun_TT`), and it goes to the vector `∑_j x_j b_j` (`ofF_labFun`). `IsPi` says that a map `P` sends the point of a maximal cone with the coefficients `y` in the first copy and `x` in the second copy to the pair (function of `x`, function of `y`).
`viii_10_5` follows from the chart theorem `unitProof_CLCHART` by a change of coordinates.
(1) A decoration `k` exists. For each `k` the chart theorem gives a map `p : V_ℂ → ℝ^B × ℝ^B` that is a quotient map, is proper, has the `W`-orbits as fibres, has the regular set as the inverse image of the set `S(v₀)`, and is a covering with group `W` on the
regular set.
(2) The coordinates of a function of `TT χ` at the cluster of the negative simple roots give a homeomorphism `q : TT χ → ℝ^B`. Put `P = (q⁻¹ × q⁻¹) ∘ p`. The formula for `p` on the maximal cones shows that `P` has the property `IsPi`. The maximal cones cover
`V_ℂ`, so `P` is the only such map. `P` is continuous, proper and surjective, and its fibres are the orbits, because `p` has these properties.
(3) Let `A` be an exchange atlas with a chart `s₀` whose matrix is `v₀`. The chart is a homeomorphism `c : A.X → ℝ^B`. So `T = c⁻¹ ∘ q` is the only homeomorphism `TT χ → A.X` with the property `IsTheta`, and `(T × T) ∘ P = (c⁻¹ × c⁻¹) ∘ p`. The set `A.S` corresponds to
`S(v₀)` in the chart (`atlas_S`). So all properties of `p` in (1) go over: the quotient `V_ℂ / W` is homeomorphic to `A.X × A.X`, the regular part goes to `A.S`, `A.S` is open and path connected, `W` acts freely on the regular set, and the map from the regular
set to `A.S` is a covering with group `W`.

FIDELITY. This is a support file. It states no printed result. `W` is a finite irreducible Coxeter group with any two-colouring; there is no other hypothesis.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

set_option linter.style.longLine false

namespace JOIN68

section

open MvPolynomial Matrix F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFQ68s (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

end

section

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A

open FANCHAR (Lists lft time num IsWindow)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- the function on the labels with the value `x j` at the label `b j` and the value 0 at all other labels -/
noncomputable def labFun (b : B → B →₀ ℝ) (x : B → ℝ) : Lbl cs → ℝ := fun v => ∑ j, if b j = v.1 then x j else 0

/-- `Π`: the point of the maximal cone `τ(C, D, g)` with the coefficients `y` on the vertices of the first copy (over the cluster `C`, list `a`) and `x` on
those of the second copy (over the cluster `D`, list `b`) goes to `(φ, ψ)`, `φ` = the coefficients of the second copy, `ψ` = those of the first copy. -/
def IsPi (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (P : VC cs → TT χ × TT χ) : Prop :=
  ∀ (g : W) (a b : B → B →₀ ℝ) (r : W) (y x : B → ℝ), Lists χ a → Lists χ b → IsTrans χ a b r → (∀ i, 0 ≤ y i) → (∀ j, 0 ≤ x j) →
    (P (toVC cs (CLSTAB.act cs g (pt cs χ k a b r y x)))).1.1 = labFun cs b x ∧
    (P (toVC cs (CLSTAB.act cs g (pt cs χ k a b r y x)))).2.1 = labFun cs a y

/-- `ϑ`: the homeomorphism with `φ(κ₀) ∘ ϑ = q_O`, for the cluster `O` of the negative simple roots -/
def IsTheta (χ : Bicolouring cs) (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) (T : TT χ ≃ₜ A.X) : Prop :=
  ∀ G : B → Lbl cs → ℝ, IsG χ CLCHART.O G → ∀ (φ : TT χ) (i : B), (T φ).1 s₀ (e i) = qC G φ.1 i

end

end JOIN68

section

namespace JOIN68

open MvPolynomial Matrix F16 F18

section Links

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFQ68 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

end Links

end JOIN68

end

section

namespace JOIN68

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A

open FANCHAR (Lists lft time num IsWindow)

section Stab

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

theorem ofF_labFun {χ : Bicolouring cs} {b : B → B →₀ ℝ} (hb : Lists χ b) (x : B → ℝ) : ofF cs (labFun cs b x) = vec b x := by
  ext y
  by_cases hy : y ∈ aPos cs
  · rw [show y = (⟨y, hy⟩ : Lbl cs).1 from rfl, ofF_apply]
    unfold labFun vec
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.single_apply]
  · rw [ofF_out cs _ hy]
    symm
    by_contra h
    have : ¬ ∀ j, b j ≠ y := fun hc => h (vec_out x hc)
    push Not at this
    obtain ⟨j, rfl⟩ := this
    exact hy (FANCHAR.mem_ap cs χ hb j)

theorem labFun_TT {χ : Bicolouring cs} {b : B → B →₀ ℝ} (hb : Lists χ b) {x : B → ℝ} (hx : ∀ j, 0 ≤ x j) : labFun cs b x ∈ TT χ := by
  have h0 : ∀ v, 0 ≤ labFun cs b x v := fun v => Finset.sum_nonneg fun j _ => by split_ifs; exacts [hx j, le_rfl]
  have h1 : ∀ v : Lbl cs, labFun cs b x v ≠ 0 → ∃ j, b j = v.1 := by
    intro v hv
    by_contra hc; push Not at hc
    exact hv (Finset.sum_eq_zero fun j _ => ite_eq_right (hc j))
  exact ((TTD_iff cs χ hb).2 ⟨h0, h1⟩).1

/-- VIII 10.5 -/
theorem viii_10_5 (hM : IsIrreducible M) (χ : Bicolouring cs) :
    (∃ k, IsDecoration cs χ k) ∧ ∀ k, IsDecoration cs χ k →
      (∃! P : VC cs → TT χ × TT χ, IsPi cs χ k P) ∧ ∀ P : VC cs → TT χ × TT χ, IsPi cs χ k P →
        (Continuous P ∧ IsProperMap P ∧ Function.Surjective P ∧ ∀ u v, P u = P v ↔ ∃ g : W, g • v = u) ∧
        ∀ (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀), (∀ i j, A.v s₀ (e i) (e j) = v0 χ i j) →
          (∃! T : TT χ ≃ₜ A.X, IsTheta cs χ A s₀ e T) ∧ ∀ T : TT χ ≃ₜ A.X, IsTheta cs χ A s₀ e T →
            (∃ Ψ : MulAction.orbitRel.Quotient W (VC cs) ≃ₜ A.X × A.X, (∀ u, Ψ (Quotient.mk _ u) = (T (P u).1, T (P u).2)) ∧
              Ψ '' (Quotient.mk _ '' Reg cs) = A.S) ∧
            Nonempty (MulAction.orbitRel.Quotient W (Reg cs) ≃ₜ A.S) ∧ IsOpen A.S ∧ IsPathConnected A.S ∧
            (∀ u ∈ Reg cs, ∀ w : W, w • u = u → w = 1) ∧
            ∃ h : Set.MapsTo (fun u => (T (P u).1, T (P u).2)) (Reg cs) A.S,
              IsQuotientCoveringMap (h.restrict (fun u => (T (P u).1, T (P u).2)) (Reg cs) A.S) W ∧
              IsCoveringMap (h.restrict (fun u => (T (P u).1, T (P u).2)) (Reg cs) A.S) := by
  obtain ⟨ω, hω⟩ := F20.Glue.exists_isFundamentalWeights cs
  refine ⟨F78.PointedGlue.decorationExists_glue B W M cs hM χ, fun k hk => ?_⟩
  obtain ⟨⟨p, hp, -⟩, h2⟩ := unitProof_CLCHART.2 B W M cs hM χ ω hω k hk |>.imp id And.left
  obtain ⟨hq, hpr, hf, hpre, hstab, hpc, hm, hcov, -⟩ := h2 p hp
  have hO : Lists χ (CLCHART.O (B := B)) := lists_O cs χ
  let q : TT χ ≃ₜ (B → ℝ) := (homeo cs χ hM hO).homeomorph
  have hqv : ∀ φ, q φ = qC (GG cs χ CLCHART.O) φ.1 := fun _ => rfl
  let P₀ : VC cs → TT χ × TT χ := fun u => (q.symm (p u).1, q.symm (p u).2)
  have hqp : ∀ (b : B → B →₀ ℝ) (hb : Lists χ b) (x : B → ℝ) (hx : ∀ j, 0 ≤ x j), q.symm (CLSTAB.Q cs χ CLCHART.O (vec b x)) = ⟨labFun cs b x, labFun_TT cs hb hx⟩ := by
    intro b hb x hx
    rw [Homeomorph.symm_apply_eq, hqv, ← Q_ofF cs χ, ofF_labFun cs hb]
  have hP₀ : IsPi cs χ k P₀ := by
    intro g a b r y x ha hb hr hy hx
    have := forget_eq cs χ hM hp (g := g) ha hb hr hy hx
    constructor
    · show (q.symm (p _).1).1 = _; rw [this]; exact congrArg Subtype.val (hqp b hb x hx)
    · show (q.symm (p _).2).1 = _; rw [this]; exact congrArg Subtype.val (hqp a ha y hy)
  have huniq : ∀ P, IsPi cs χ k P → P = P₀ := by
    intro P hP
    funext u
    obtain ⟨g, a, b, r, y, x, ha, hb, hr, hy, hx, rfl⟩ := cover cs χ hM hω hk u
    have h1 := hP g a b r y x ha hb hr hy hx
    have h3 := hP₀ g a b r y x ha hb hr hy hx
    exact Prod.ext (Subtype.ext (h1.1.trans h3.1.symm)) (Subtype.ext (h1.2.trans h3.2.symm))
  refine ⟨⟨P₀, hP₀, huniq⟩, fun P hP => ?_⟩
  obtain rfl := huniq P hP
  let qq : TT χ × TT χ ≃ₜ (B → ℝ) × (B → ℝ) := q.prodCongr q
  have hPp : P₀ = qq.symm ∘ p := rfl
  refine ⟨⟨by rw [hPp]; exact qq.symm.continuous.comp hq.continuous, by rw [hPp]; exact qq.symm.isProperMap.comp hpr,
    by rw [hPp]; exact qq.symm.surjective.comp hq.surjective, fun u v => by rw [hPp]; exact (qq.symm.injective.eq_iff.trans (hf u v))⟩, ?_⟩
  intro A s₀ e he
  have hA := (atlas_S A e he).2
  let c : A.X ≃ₜ (B → ℝ) := (chartH A s₀).trans (Homeomorph.piCongrLeft (Y := fun _ : B => ℝ) e.symm)
  have hc : ∀ x i, c x i = x.1 s₀ (e i) := fun x i => by
    show (Homeomorph.piCongrLeft (Y := fun _ : B => ℝ) e.symm) (x.1 s₀) i = _
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : B => ℝ) e.symm (x.1 s₀) (e i)
    rw [Equiv.symm_apply_apply] at this
    exact this
  have hTc : ∀ T : TT χ ≃ₜ A.X, IsTheta cs χ A s₀ e T ↔ T = q.trans c.symm := by
    intro T
    constructor
    · intro h
      ext1 φ
      show T φ = c.symm (q φ)
      rw [Homeomorph.eq_symm_apply]
      funext i
      rw [hc]
      exact h _ ((isG_GG cs χ hM hO).2 rfl) φ i
    · rintro rfl G hG φ i
      obtain rfl := (isG_GG cs χ hM hO).1 hG
      show (c.symm (q φ)).1 s₀ (e i) = _
      rw [← hc, Homeomorph.apply_symm_apply, hqv]
  refine ⟨⟨q.trans c.symm, (hTc _).2 rfl, fun T h => (hTc T).1 h⟩, fun T hT => ?_⟩
  obtain rfl := (hTc T).1 hT
  let C : A.X × A.X ≃ₜ (B → ℝ) × (B → ℝ) := c.prodCongr c
  have hC : ∀ z, C z ∈ S (v0 χ) ↔ z ∈ A.S := fun z => by
    rw [hA z]
    have : C z = ((fun i => z.1.1 s₀ (e i), fun i => z.2.1 s₀ (e i)) : (B → ℝ) × (B → ℝ)) := Prod.ext (funext fun i => hc z.1 i) (funext fun i => hc z.2 i)
    rw [this]
  have hF : (fun u => ((q.trans c.symm) (P₀ u).1, (q.trans c.symm) (P₀ u).2)) = C.symm ∘ p := by
    funext u
    exact Prod.ext (congrArg c.symm (q.apply_symm_apply _)) (congrArg c.symm (q.apply_symm_apply _))
  rw [hF]
  have hF' : ∀ u, ((q.trans c.symm) (P₀ u).1, (q.trans c.symm) (P₀ u).2) = (C.symm ∘ p) u := fun u => congrFun hF u
  simp only [hF']
  have hq' : Topology.IsQuotientMap (C.symm ∘ p) := C.symm.isQuotientMap.comp hq
  have hmem : ∀ u, (C.symm ∘ p) u ∈ A.S ↔ u ∈ Reg cs := fun u => by
    rw [← hC, ← hpre]; show C (C.symm (p u)) ∈ S (v0 χ) ↔ p u ∈ S (v0 χ); rw [Homeomorph.apply_symm_apply]
  have hpre' : (C.symm ∘ p) ⁻¹' A.S = Reg cs := Set.ext hmem
  have him : (C.symm ∘ p) '' Reg cs = A.S := by rw [← hpre']; exact Set.image_preimage_eq _ hq'.surjective
  have hf' : ∀ u v, (C.symm ∘ p) u = (C.symm ∘ p) v ↔ (MulAction.orbitRel W (VC cs)) u v := fun u v => (C.symm.injective.eq_iff.trans (hf u v)).trans Iff.rfl
  have hopen : IsOpen (Reg cs) := by
    have : Reg cs = ⋂ t : {t : W // cs.IsReflection t}, {e | t.1 • e ≠ e} := by ext u; simp [Reg]
    rw [this]
    exact isOpen_iInter_of_finite fun t => isOpen_ne_fun (cont_smul cs t.1) continuous_id
  have hm' : Set.MapsTo (C.symm ∘ p) (Reg cs) A.S := fun u hu => (hmem u).2 hu
  let D : S (v0 χ) ≃ₜ A.S := C.symm.subtype fun z => by rw [← hC, Homeomorph.apply_symm_apply]
  have hr : hm'.restrict (C.symm ∘ p) (Reg cs) A.S = D ∘ hm.restrict p (Reg cs) (S (v0 χ)) := rfl
  have hqc : IsQuotientCoveringMap (hm'.restrict (C.symm ∘ p) (Reg cs) A.S) W := by
    rw [hr]
    refine { toIsQuotientMap := D.isQuotientMap.comp hcov.toIsQuotientMap, continuous_const_smul := hcov.continuous_const_smul, apply_eq_iff_mem_orbit := fun {u v} => ?_, disjoint := hcov.disjoint }
    exact D.injective.eq_iff.trans hcov.apply_eq_iff_mem_orbit
  obtain ⟨Ψ, hΨ⟩ := orbH hq' hf'
  obtain ⟨Θ, -⟩ := orbH hqc.toIsQuotientMap fun u v => hqc.apply_eq_iff_mem_orbit
  refine ⟨⟨Ψ, hΨ, ?_⟩, ⟨Θ⟩, ?_, ?_, fun u hu => (hstab u).1 hu, hm', hqc, hqc.isCoveringMap⟩
  · rw [Set.image_image, ← him]
    exact Set.image_congr fun u _ => hΨ u
  · rw [← hq'.isOpen_preimage, hpre']; exact hopen
  · rw [← him]; exact hpc.image hq'.continuous

end Stab

end JOIN68

end
