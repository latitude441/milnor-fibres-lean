/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.TriangularOfRegions
public import Library.MilnorTools.RestrictedFlatSetEq
public import Library.MilnorTools.RootPositiveOrNegative
public import Library.MilnorTools.NotBranchOfPath
public import Library.MilnorTools.CosNonnegOfNeOne
public import Library.MilnorTools.KappaOneNobranch
public import Library.MilnorTools.TradeReflEqFpp
public import Library.MilnorTools.ValLeftSub
public import Library.ParkingComplex.Step13.Para
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.FactorOfSplitQuotient
public import Library.MilnorTools.ReflApply
public import Library.ParkingComplex.Step25.TVGraph
public import Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.CardWXNeZero
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.AlternatingWordTwoMulSucc
public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.ParkingComplex.Step48.Ncc
public import Library.ParkingComplex.Step48.RlApi
public import Library.ParkingComplex.Step48.RootApi
public import Library.MilnorTools.FacesInOppositeFrame
public import Library.MilnorTools.PositiveDimIffMoved
public import Library.MilnorTools.IsMobiusC
public import Library.MilnorTools.ShellingOnFlats
public import Library.MilnorTools.CpfLComplex
public import Library.MilnorTools.TakeSuccReverseProd
public import Library.MilnorTools.FinrankAddLeOfInfEqBot
public import Library.MilnorTools.OneSubSurjective
public import Library.MilnorTools.GeometricRepresentationInvApplyApply
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.ParkingComplex.Step2.Basic
public import Library.MilnorTools.RotPEqRotMSwap
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step2.CsContract
public import Library.MilnorTools.RootFixedOfCommute
public import Library.MilnorTools.EqOfAbsOrdOfEqLength
public import Library.MilnorTools.MapMemFacesPush
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.PaperListExists
public import Library.MilnorTools.GammaPEqGammaMSwap
public import Library.MilnorTools.ProvedLemmaPairs
public import Library.MilnorTools.ProvedCorollaries
public import Library.MilnorTools.RootCoordinateDetSq
public import Library.ParkingComplex.Tool84.Main
public import Library.ParkingComplex.Step47.Shared
public import Library.MilnorTools.RankOfShelling
public import Library.MilnorTools.WedgeFromShelling
public import Library.ParkingComplex.Step9.Carter
public import Library.ParkingComplex.Step9.CarterRoot
public import Mathlib.LinearAlgebra.Determinant
public import Library.MilnorTools.FinrankRangeSubEqFinrankMovSp
public import Library.MilnorTools.AbsSinAddPi
public import Library.MilnorTools.OvNegSimple
public import Library.ParkingComplex.Step1.Chain
public import Library.ParkingComplex.Step1.Bridge

@[expose] public section

/-!
# The rational parking complex and the action of the symmetric group

HAND PROOF. The vertices of the complex `C_(a,b)` are the subsets `S` of `{1, ..., a}` and one vertex `v_x` for each function `x` from `{1, ..., a}` to `{0, ..., b-1}`. A face is a chain of proper nonempty subsets, or a chain `G` with one vertex `v_x`. In the second case `x ≠ 0` is a rational parking function, `G` and the chain `F_x` of the sets `{i : x(i) ≤ t}` form a chain together, and `F_x` is not contained in `G`. The result is `ratC_act`: a permutation `g` maps faces to faces, with `S ↦ gS` and `v_x ↦ v_(gx)`, `(gx)(i) = x(g⁻¹ i)`.
1. (`rat_act`) The set `{i : (gx)(i) ≤ j}` is the image under `g` of `{i : x(i) ≤ j}`. So the two sets have the same number of elements, and `gx` is a rational parking function.
2. (`runs_act`) For the same reason `F_(gx) = g F_x`.
3. (`ch_act`) The image of a chain of proper nonempty subsets under a bijection is again such a chain.
4. Apply this to the two kinds of faces. `F_(gx) ⊆ gG` would give `F_x ⊆ G`, because `g` is injective on the subsets.
The key of a vertex (`RV.key`) is injective by cases on the kind of the vertex. It gives the linear order of the vertices.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXN3SEC.H
end HXN3SEC.H

namespace HXN3SEC.I
end HXN3SEC.I

namespace HXN3SEC.J
end HXN3SEC.J

namespace HXN3SEC.K
end HXN3SEC.K

namespace N3SEC
end N3SEC

namespace SHL
end SHL

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

namespace HXN3SEC.N

open Finset F1 F16 F18 FUSS P1OF N3SEC HXN3SEC.H HXN3SEC.I HXN3SEC.J HXN3SEC.K

section TypeB

variable {m : ℕ}

abbrev WB (m : ℕ) := (CoxeterMatrix.B (m + 1)).Group

instance (m : ℕ) : Finite (WB m) := HXP5T415Aux.finite_B (CoxeterMatrix.B (m + 1)).toCoxeterSystem

noncomputable instance (m : ℕ) : Fintype (WB m) := Fintype.ofFinite _

noncomputable instance (m : ℕ) : DecidableEq (WB m) := Classical.decEq _

end TypeB

end HXN3SEC.N

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

namespace HXN3SEC.TA

open Finset

variable {O : Type*} [Fintype O] [DecidableEq O] {c : ℕ}

/-- The set of the first `k` elements in the order `p`. -/
def pre (p : O ≃ Fin c) (k : ℕ) : Finset O := Finset.univ.filter fun o => (p o).val < k

/-- The flag of `p`: the proper nonempty prefixes. -/
def Fl (p : O ≃ Fin c) : Finset (Finset O) := (Finset.Ico 1 c).image (pre p)

/-- A chain of proper nonempty subsets. -/
def IsCh (G : Finset (Finset O)) : Prop := (∀ S ∈ G, S ≠ ∅ ∧ S ≠ Finset.univ) ∧ ∀ S ∈ G, ∀ T ∈ G, S ⊆ T ∨ T ⊆ S

end HXN3SEC.TA

set_option maxHeartbeats 1000000

namespace HXN3SEC.TB

open Finset F1 SHL HXN3SEC.TA

section Cx

variable {O X V : Type*} [Fintype O] [DecidableEq O] [Fintype X] [LinearOrder V] {c : ℕ}

/-- The facets: the flags, and for each `x` the flags through `F_x` without one set of `F_x`, with the vertex of `x`. -/
def Jt (c : ℕ) (Fx : X → Finset (Finset O)) : Type _ :=
  (O ≃ Fin c) ⊕ {t : X × Fin c × (O ≃ Fin c) // Fx t.1 ⊆ Fl t.2.2 ∧ 1 ≤ t.2.1.val ∧ pre t.2.2 t.2.1.val ∈ Fx t.1}

noncomputable instance (Fx : X → Finset (Finset O)) : Fintype (Jt c Fx) := by
  classical
  unfold Jt; infer_instance

variable (iS : Finset O → V) (iX : X → V) (Fx : X → Finset (Finset O)) (f : O → ℕ)

variable {iS iX Fx f}

end Cx

end HXN3SEC.TB

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

set_option maxHeartbeats 1000000

namespace N3SEC

open F1

/-- The vertices of `C_{a,b}`: the subsets `S` of `[a]` and one vertex `v_x` for each function `x : [a] → {0, …, b-1}`. -/
inductive RV (a b : ℕ) : Type
  | set (S : Finset (Fin a)) : RV a b
  | cone (x : Fin a → Fin b) : RV a b

variable {a b : ℕ}

/-- The key of a vertex: the cone vertices come first, the subsets follow by size. -/
noncomputable def RV.key : RV a b → ℕ ×ₗ ℕ
  | .set S => toLex (S.card + 1, (Fintype.equivFin (Finset (Fin a)) S).val)
  | .cone x => toLex (0, (Fintype.equivFin (Fin a → Fin b) x).val)

theorem RV.key_inj : Function.Injective (RV.key (a := a) (b := b)) := by
  intro v w h
  cases v with
  | set S =>
    cases w with
    | set T =>
      have h1 := congrArg (fun z => (ofLex z).2) h
      exact congrArg RV.set ((Fintype.equivFin _).injective (Fin.ext h1))
    | cone y =>
      have h1 := congrArg (fun z => (ofLex z).1) h
      exact absurd h1 (Nat.succ_ne_zero _)
  | cone x =>
    cases w with
    | set T =>
      have h1 := congrArg (fun z => (ofLex z).1) h
      exact absurd h1.symm (Nat.succ_ne_zero _)
    | cone y =>
      have h1 := congrArg (fun z => (ofLex z).2) h
      exact congrArg RV.cone ((Fintype.equivFin _).injective (Fin.ext h1))

/-- A linear order on the vertices; each permutation of `[a]` keeps it on the vertices of a face. -/
noncomputable instance RV.linearOrder : LinearOrder (RV a b) := LinearOrder.lift' RV.key RV.key_inj

noncomputable instance RV.fintype : Fintype (RV a b) := by
  classical
  exact Fintype.ofInjective (fun v : RV a b => match v with | .set S => (Sum.inl S : Finset (Fin a) ⊕ (Fin a → Fin b)) | .cone x => Sum.inr x)
    (by intro v w h; cases v <;> cases w <;> simp_all)

/-- A rational parking function: `b #{i : x(i) ≤ j} ≥ a (j+1)` for `0 ≤ j < b`. -/
def RatPark (x : Fin a → Fin b) : Prop := ∀ j : Fin b, a * (j.val + 1) ≤ b * (Finset.univ.filter fun i => x i ≤ j).card

/-- The chain `F_x`: the proper nonempty subsets among the sets `{i : x(i) ≤ t}`. -/
def runs (x : Fin a → Fin b) : Finset (Finset (Fin a)) :=
  ((Finset.univ : Finset (Fin b)).image fun t => Finset.univ.filter fun i => x i ≤ t).filter fun S => S ≠ ∅ ∧ S ≠ Finset.univ

/-- A chain of proper nonempty subsets of `[a]`: a face of `Σ_a`. -/
def IsChain' (G : Finset (Finset (Fin a))) : Prop := (∀ S ∈ G, S ≠ ∅ ∧ S ≠ Finset.univ) ∧ ∀ S ∈ G, ∀ T ∈ G, S ⊆ T ∨ T ⊆ S

open Classical in
/-- The rational parking complex `C_{a,b}`. -/
noncomputable def ratC (a b : ℕ) [NeZero b] : Finset (Finset (RV a b)) := Finset.univ.filter fun s =>
  (∃ G, IsChain' G ∧ s = G.image RV.set) ∨
    ∃ x G, RatPark x ∧ x ≠ 0 ∧ IsChain' (G ∪ runs x) ∧ ¬ runs x ⊆ G ∧ s = insert (RV.cone x) (G.image RV.set)

/-- The action of `S_a` on the vertices: `S ↦ gS`, `v_x ↦ v_{gx}` with `(gx)(i) = x(g⁻¹ i)`. -/
def actR (g : Equiv.Perm (Fin a)) : Equiv.Perm (RV a b) where
  toFun v := match v with | .set S => .set (S.image g) | .cone x => .cone fun i => x (g⁻¹ i)
  invFun v := match v with | .set S => .set (S.image (g⁻¹ : Equiv.Perm (Fin a))) | .cone x => .cone fun i => x (g i)
  left_inv v := by cases v <;> simp [Finset.image_image, Function.comp_def]
  right_inv v := by cases v <;> simp [Finset.image_image, Function.comp_def]

end N3SEC

set_option maxHeartbeats 1000000

namespace HXN3SEC.TF

open Finset F1 SHL N3SEC HXN3SEC.TA HXN3SEC.TB

theorem inv_ap {α : Type*} (g : Equiv.Perm α) (x : α) : g⁻¹ (g x) = x := g.symm_apply_apply x

theorem ap_inv {α : Type*} (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x := g.apply_symm_apply x

section Tr

variable {a b : ℕ} [NeZero b] {H : Subgroup (Equiv.Perm (Fin a))} {O : Type} [Fintype O] [DecidableEq O] {π : Fin a → O} (hπ : Function.Surjective π)
  (hH : ∀ i j, π i = π j ↔ ∃ h ∈ H, h i = j)

/-- The nonzero fixed rational parking functions. -/
abbrev Xt (a b : ℕ) [NeZero b] {O : Type} (π : Fin a → O) : Type := {x : Fin a → Fin b // (RatPark x ∧ ∀ i j, π i = π j → x i = x j) ∧ x ≠ 0}

theorem mem_runs {x : Fin a → Fin b} {S : Finset (Fin a)} : S ∈ runs x ↔ (∃ t, (univ.filter fun i => x i ≤ t) = S) ∧ S ≠ ∅ ∧ S ≠ univ := by
  unfold runs
  rw [mem_filter, mem_image]
  simp only [mem_univ, true_and]

variable {g : Equiv.Perm (Fin a)} {gO : Equiv.Perm O} (hgO : ∀ i, π (g i) = gO (π i))

theorem rat_act (g : Equiv.Perm (Fin a)) {x : Fin a → Fin b} (hx : RatPark x) : RatPark fun i => x (g⁻¹ i) := by
  intro j
  have h1 : (univ.filter fun i => x (g⁻¹ i) ≤ j) = (univ.filter fun i => x i ≤ j).image g := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => ⟨g⁻¹ i, h, ap_inv g i⟩, fun ⟨k, hk, e⟩ => by rw [← e, inv_ap]; exact hk⟩
  rw [h1, Finset.card_image_of_injective _ g.injective]
  exact hx j

theorem runs_act (g : Equiv.Perm (Fin a)) (x : Fin a → Fin b) : runs (fun i => x (g⁻¹ i)) = (runs x).image fun S => S.image g := by
  have h1 : ∀ t, (univ.filter fun i => x (g⁻¹ i) ≤ t) = (univ.filter fun i => x i ≤ t).image g := by
    intro t; ext i
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => ⟨g⁻¹ i, h, ap_inv g i⟩, fun ⟨k, hk, e⟩ => by rw [← e, inv_ap]; exact hk⟩
  have h2 : (univ : Finset (Fin a)).image g = univ := Finset.image_univ_of_surjective g.surjective
  ext S
  rw [mem_runs, mem_image]
  constructor
  · rintro ⟨⟨t, rfl⟩, h3, h4⟩
    rw [h1] at h3 h4 ⊢
    exact ⟨_, mem_runs.2 ⟨⟨t, rfl⟩, fun h => h3 (by rw [h, image_empty]), fun h => h4 (by rw [h, h2])⟩, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨⟨t, rfl⟩, h3, h4⟩ := mem_runs.1 hT
    exact ⟨⟨t, h1 t⟩, fun h => h3 (Finset.image_eq_empty.1 h), fun h => h4 (Finset.image_injective g.injective (h.trans h2.symm))⟩

theorem ch_act (gO : Equiv.Perm O) {G : Finset (Finset O)} (hG : IsCh G) : IsCh (G.image fun S => S.image gO) := by
  have h2 : (univ : Finset O).image gO = univ := Finset.image_univ_of_surjective gO.surjective
  refine ⟨fun S hS => ?_, fun S hS T hT => ?_⟩
  · obtain ⟨S', hS', rfl⟩ := mem_image.1 hS
    exact ⟨fun h => (hG.1 S' hS').1 (Finset.image_eq_empty.1 h), fun h => (hG.1 S' hS').2 (Finset.image_injective gO.injective (h.trans h2.symm))⟩
  · obtain ⟨S', hS', rfl⟩ := mem_image.1 hS
    obtain ⟨T', hT', rfl⟩ := mem_image.1 hT
    exact (hG.2 S' hS' T' hT').imp (fun h => Finset.image_subset_image h) fun h => Finset.image_subset_image h

end Tr

end HXN3SEC.TF

set_option maxHeartbeats 1000000

namespace HXN3SEC.TG

open Finset F1 SHL N3SEC HXN3SEC.TA HXN3SEC.TB HXN3SEC.TF

section Gen

variable {a b : ℕ} [NeZero b]

theorem chain_act (g : Equiv.Perm (Fin a)) {G : Finset (Finset (Fin a))} (hG : IsChain' G) : IsChain' (G.image fun S => S.image g) := ch_act g hG

/-- The group acts on the complex. -/
theorem ratC_act (g : Equiv.Perm (Fin a)) {s : Finset (RV a b)} (hs : s ∈ ratC a b) : s.image (actR g) ∈ ratC a b := by
  classical
  unfold ratC at hs ⊢
  rw [mem_filter] at hs ⊢
  have h1 : ∀ G : Finset (Finset (Fin a)), (G.image (RV.set (b := b))).image (actR g) = (G.image fun S => S.image g).image RV.set := by
    intro G
    rw [Finset.image_image, Finset.image_image]; rfl
  refine ⟨mem_univ _, ?_⟩
  rcases hs.2 with ⟨G, hG, rfl⟩ | ⟨x, G, hx, hx0, hG, hn, rfl⟩
  · exact Or.inl ⟨_, chain_act g hG, h1 G⟩
  · refine Or.inr ⟨fun i => x (g⁻¹ i), G.image fun S => S.image g, rat_act g hx, fun h => hx0 (funext fun i => ?_), ?_, fun h => hn ?_, ?_⟩
    · have := congrFun h (g i)
      simp only [inv_ap] at this
      exact this
    · rw [runs_act, ← Finset.image_union]; exact chain_act g hG
    · rw [runs_act] at h; exact (Finset.image_subset_image_iff (Finset.image_injective g.injective)).1 h
    · rw [Finset.image_insert, h1]; rfl

variable {H : Subgroup (Equiv.Perm (Fin a))} {O : Type} [Fintype O] [DecidableEq O] {π : Fin a → O} (hπ : Function.Surjective π)
  (hH : ∀ i j, π i = π j ↔ ∃ h ∈ H, h i = j)

noncomputable instance : Fintype (Xt a b π) := by classical exact Fintype.ofFinite _

end Gen

end HXN3SEC.TG
