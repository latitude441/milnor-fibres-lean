/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LateNonpos
public import Library.MilnorTools.FwalkRun
public import Library.MilnorTools.DetOneSubSmul
public import Library.MilnorTools.MapMemFacesPush
public import Library.ParkingComplex.Step74.Main
public import Library.MilnorTools.NumberEqAbs
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step60.Rot
public import Library.ParkingComplex.Step61.RankApi
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.Tactic
public import Mathlib
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step9.Bic
public import Library.ParkingComplex.Step81.MainOpt
public import Library.ParkingComplex.Step60.Gamma
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step39.Shared
public import Library.ParkingComplex.Step39.SxSign
public import Library.ParkingComplex.Step16.Main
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
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step44.RLift
public import Library.ParkingComplex.Step44.OptApi
public import Library.MilnorTools.RankOfShelling
public import Library.MilnorTools.TransUnique
public import Library.MilnorTools.MulAp
public import Library.MilnorTools.DetNeZero
public import Library.MilnorTools.MemFacFalse
public import Library.MilnorTools.ImageEraseOfInjOn
public import Library.MilnorTools.ZpwImageZero
public import Library.MilnorTools.BasisUnique
public import Library.ParkingComplex.Tool198.Main
public import Library.ParkingComplex.Step28.Glue
public import Library.MilnorTools.SVEqSpan
public import Library.MilnorTools.ForkAltProdZero
public import Library.MilnorTools.FormSimpleEmbPos
public import Library.MilnorTools.CardLeOfShelling
public import Library.ParkingComplex.Step49.Main
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.ShellingOrder
public import Library.ParkingComplex.Step56.Base
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step56.Rot
public import Library.ParkingComplex.Step60.Main
public import Library.ParkingComplex.Step74.Act
public import Library.MilnorTools.RegSmulIff

@[expose] public section

/-!
# The product over the components, and the faces of a simplicial cone

HAND PROOF. (1) `splitC` and `irrC`: two nodes in different components of the Coxeter graph have the entry 2, and the graph of one component is connected, so the restricted matrix is irreducible. `facC` is the factor of the component `k`, with the restricted colouring. (2) `prodC`:
`W` is the product of the factors `W_k`. The map `Ψ` has the projections `W → W_k` as its components, so it takes a simple reflection `s_b` to the element with `s_b` at the component of `b` and 1 at the others. `Ψ` is injective: if `Ψ(w) = 1`, then `w` fixes each simple root, because the
action on the span of the roots of one component is the action of the projection, and the geometric representation is injective. `Ψ` is surjective, because its image contains each factor: the composition with the inclusion `W_k → W` is the inclusion of the factor in
the product, as both agree on the simple reflections. (3) `faces_cone`: let `f` be a set with independent rays. A linear form `L` that is `≥ 0` on the cone of `f` is `≥ 0` at each ray, and a sum of numbers `≥ 0` is 0 only if each one is 0, so the zero set of `L` in the
cone is the cone of the rays with `L = 0`. In the other direction, for `f' ⊆ f` there is a linear form that is 0 on the rays of `f'` and 1 on the other rays, because the rays are independent.

FIDELITY. A support file. It states no printed result.
-/

open F16 F1 F74 TensorProduct


attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

namespace VIII1STEP

section SComps

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The irreducible components: the connected components of the Coxeter graph. -/
abbrev Comp (M : CoxeterMatrix B) : Type := (coxeterGraph M).ConnectedComponent

/-- the node `b` belongs to the component `k` -/
def InC (M : CoxeterMatrix B) (k : Comp M) (b : B) : Prop := (coxeterGraph M).connectedComponentMk b = k

noncomputable instance decC (M : CoxeterMatrix B) (k : Comp M) : DecidablePred (InC M k) := Classical.decPred _

noncomputable instance finComp (M : CoxeterMatrix B) : Fintype (Comp M) := Fintype.ofFinite _

noncomputable instance decComp (M : CoxeterMatrix B) : DecidableEq (Comp M) := Classical.decEq _

theorem splitC (k : Comp M) : HXBRGAux.Split (M := M) (p := InC M k) := by
  intro b b' hb hb'
  by_contra h
  have hne : b ≠ b' := fun e => hb' (e ▸ hb)
  have : (coxeterGraph M).Adj b b' := (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl h⟩
  exact hb' ((SimpleGraph.ConnectedComponent.sound this.reachable.symm).trans hb)

theorem irrC (k : Comp M) : F16.IsIrreducible (HXBRGAux.restr M (InC M k)) := by
  have h := k.connected_toSimpleGraph
  have e : coxeterGraph (HXBRGAux.restr M (InC M k)) = k.toSimpleGraph := by
    ext x y
    have a1 : (coxeterGraph M).Adj x.1 y.1 ↔ x.1 ≠ y.1 ∧ (M x.1 y.1 ≠ 2 ∨ M y.1 x.1 ≠ 2) := SimpleGraph.fromRel_adj _ _ _
    have a2 : (coxeterGraph (HXBRGAux.restr M (InC M k))).Adj x y ↔ x ≠ y ∧ (M x.1 y.1 ≠ 2 ∨ M y.1 x.1 ≠ 2) := SimpleGraph.fromRel_adj _ _ _
    have a3 : k.toSimpleGraph.Adj x y ↔ (coxeterGraph M).Adj x.1 y.1 := Iff.rfl
    rw [a3, a1, a2]
    exact and_congr_left fun _ => not_congr Subtype.ext_iff
  refine ⟨h.nonempty, ?_⟩
  rw [e]; exact h

/-- The irreducible factor `W_k` with its colouring: the Coxeter system on the nodes of the component `k`, with the restricted matrix and the restricted colouring. -/
noncomputable def facC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : Comp M) : F18.CoxFactor :=
  @F18.CoxFactor.mk {b // InC M k b} inferInstance inferInstance (HXBRGAux.restr M (InC M k)) (HXBRGAux.restr M (InC M k)).Group inferInstance
    (HXBRGAux.finite_restr cs (splitC k)) (HXBRGAux.restr M (InC M k)).toCoxeterSystem (HXBRGAux.chiR cs (splitC k) χ) (irrC k)

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

end SComps

section SFaces

variable {U : Type} [AddCommGroup U] [Module ℝ U]

/-- A face of the cone `K`: the zero set in `K` of a linear form that is not negative on `K`. -/
def IsFaceC (K F : Set U) : Prop := ∃ L : U →ₗ[ℝ] ℝ, (∀ z ∈ K, 0 ≤ L z) ∧ F = {z | z ∈ K ∧ L z = 0}

end SFaces

end VIII1STEP

namespace VIII1STEP

section Comps

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem prodC : ∃ e : W ≃* (∀ k : Comp M, (facC cs χ k).G), ∀ (k : Comp M) (b : {b // InC M k b}), e (cs.simple b.1) = Pi.mulSingle k ((facC cs χ k).cs.simple b) := by
  classical
  let Ψ : W →* (∀ k : Comp M, (facC cs χ k).G) := Pi.monoidHom fun k => HXBRGAux.psi cs (splitC k)
  have hs : ∀ (k : Comp M) (b : {b // InC M k b}), Ψ (cs.simple b.1) = Pi.mulSingle k ((facC cs χ k).cs.simple b) := by
    intro k b
    funext l
    show HXBRGAux.psi cs (splitC l) (cs.simple b.1) = _
    rw [HXBRGAux.psi_simple]
    by_cases h : l = k
    · subst h
      rw [Pi.mulSingle_eq_same]
      unfold HXBRGAux.fC
      rw [dif_pos b.2]; rfl
    · rw [Pi.mulSingle_eq_of_ne h]
      unfold HXBRGAux.fC
      rw [dif_neg fun h' => h (h'.symm.trans b.2)]; rfl
  refine ⟨MulEquiv.ofBijective Ψ ⟨?_, ?_⟩, hs⟩
  · rw [injective_iff_map_eq_one]
    intro w hw
    refine F16.Glue.geometricRepresentation_injective cs ?_
    rw [map_one]
    refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
    have h1 := HXBRGAux.grep_emb cs (splitC ((coxeterGraph M).connectedComponentMk b)) w (Finsupp.single ⟨b, rfl⟩ 1)
    have h2 : HXBRGAux.psi cs (splitC ((coxeterGraph M).connectedComponentMk b)) w = 1 := congrFun hw _
    rw [h2, map_one, HXBRGAux.emb_single] at h1
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    refine h1.trans ?_
    show HXBRGAux.emb _ (Finsupp.single _ 1) = _
    rw [HXBRGAux.emb_single]; rfl
  · intro y
    have : y ∈ Ψ.range := by
      refine Subgroup.pi_mem_of_mulSingle_mem y fun k => ?_
      have e : Ψ.comp (HXBRGAux.iota cs : (HXBRGAux.restr M (InC M k)).Group →* W) = MonoidHom.mulSingle (fun k : Comp M => (facC cs χ k).G) k := by
        refine (HXBRGAux.restr M (InC M k)).toCoxeterSystem.ext_simple fun i => ?_
        rw [MonoidHom.comp_apply, CoxeterMatrix.toCoxeterSystem_simple, HXBRGAux.iota_simple, hs]; rfl
      exact ⟨HXBRGAux.iota cs (y k), DFunLike.congr_fun e (y k)⟩
    exact this

end Comps

section Fan

variable {U : Type} [AddCommGroup U] [Module ℝ U]

variable {ι : Type} [LinearOrder ι] {ρ : ι → U} {Φ : Finset (Finset ι)}

theorem ray_mem {c : Finset ι} {a : ι} (ha : a ∈ c) : ρ a ∈ coneOf ρ c := by
  refine ⟨fun b => if b = a then 1 else 0, fun b _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ha]

variable {f : U → ℝ} (hF : IsCompleteFan ⊤ ρ Φ) (hlin : ∀ c ∈ Φ, ∃ L : U →ₗ[ℝ] ℝ, ∀ z ∈ coneOf ρ c, f z = L z) (hsub : ∀ z z', f (z + z') ≤ f z + f z')
  (hstr : ∀ z z', f (z + z') = f z + f z' → ∃ c ∈ Φ, z ∈ coneOf ρ c ∧ z' ∈ coneOf ρ c) (h1 : ∀ a, {a} ∈ Φ → f (ρ a) = 1)

end Fan

section FaceC

variable {U : Type} [AddCommGroup U] [Module ℝ U]

variable {ι : Type} [LinearOrder ι] {ρ : ι → U}

theorem cone_restrict {f f' : Finset ι} (h : f' ⊆ f) {l : ι → ℝ} (hl : ∀ a ∈ f, 0 ≤ l a) (h0 : ∀ a ∈ f, a ∉ f' → l a = 0) : ∑ a ∈ f, l a • ρ a ∈ coneOf ρ f' :=
  ⟨l, fun a ha => hl a (h ha), (Finset.sum_subset h fun a ha ha' => by rw [h0 a ha ha', zero_smul]).symm⟩

/-- the faces of a simplicial cone are the cones over the subsets of its generators -/
theorem faces_cone {f : Finset ι} (li : LinearIndependent ℝ (fun a : f => ρ (a : ι))) (F : Set U) : IsFaceC (coneOf ρ f) F ↔ ∃ f' ⊆ f, F = coneOf ρ f' := by
  classical
  have key : ∀ (L : U →ₗ[ℝ] ℝ) (f' : Finset ι), f' ⊆ f → (∀ a ∈ f, 0 ≤ L (ρ a)) → (∀ a ∈ f, a ∈ f' ↔ L (ρ a) = 0) → {z | z ∈ coneOf ρ f ∧ L z = 0} = coneOf ρ f' := by
    intro L f' hf h1 h2
    ext z
    constructor
    · rintro ⟨⟨l, hl, rfl⟩, h3⟩
      refine cone_restrict hf hl fun a ha ha' => ?_
      rw [map_sum] at h3
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => by rw [map_smul]; exact mul_nonneg (hl a ha) (h1 a ha)).1 h3 a ha
      rw [map_smul, smul_eq_mul] at h4
      exact (mul_eq_zero.1 h4).resolve_right fun h => ha' ((h2 a ha).2 h)
    · rintro ⟨l, hl, rfl⟩
      refine ⟨⟨fun a => if a ∈ f' then l a else 0, fun a _ => by dsimp only; split_ifs with h; exacts [hl a h, le_rfl], ?_⟩, ?_⟩
      · refine (Finset.sum_subset hf fun a _ ha' => by dsimp only; rw [ite_eq_right ha', zero_smul]).symm.trans (Finset.sum_congr rfl fun a ha => by dsimp only; rw [ite_eq_left ha]) |>.symm
      · rw [map_sum]; exact Finset.sum_eq_zero fun a ha => by rw [map_smul, (h2 a (hf ha)).1 ha, smul_zero]
  constructor
  · rintro ⟨L, hL, rfl⟩
    exact ⟨f.filter fun a => L (ρ a) = 0, Finset.filter_subset _ _, key L _ (Finset.filter_subset _ _) (fun a ha => hL _ (ray_mem ha)) fun a ha => by simp [ha]⟩
  · rintro ⟨f', hf, rfl⟩
    obtain ⟨N, hN⟩ := LinearMap.exists_extend ((Module.Basis.span li).constr ℝ fun a : f => (if (a : ι) ∈ f' then (0:ℝ) else 1))
    have hN' : ∀ a ∈ f, N (ρ a) = if a ∈ f' then 0 else 1 := fun a ha => by
      have h2 := LinearMap.congr_fun hN (Module.Basis.span li ⟨a, ha⟩)
      rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply] at h2
      exact h2
    have h1 : ∀ a ∈ f, 0 ≤ N (ρ a) := fun a ha => by rw [hN' a ha]; split_ifs <;> norm_num
    refine ⟨N, ?_, (key N f' hf h1 fun a ha => ?_).symm⟩
    · rintro z ⟨l, hl, rfl⟩
      rw [map_sum]; exact Finset.sum_nonneg fun a ha => by rw [map_smul]; exact mul_nonneg (hl a ha) (h1 a ha)
    · rw [hN' a ha]; by_cases h : a ∈ f' <;> simp [h]

end FaceC

end VIII1STEP
