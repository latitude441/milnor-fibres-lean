/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.CoordOfPer
public import Library.MilnorTools.ExpSmulSmul
public import Library.MilnorTools.TubeOfHol
public import Library.MilnorTools.FrameOfIndep
public import Library.MilnorTools.ProdFlatMapEq
public import Library.MilnorTools.OrientBelongs
public import Library.MilnorTools.TframeNear

@[expose] public section

/-!
# The period map is a real analytic diffeomorphism of the orbit space

HAND PROOF. `W` is a finite irreducible Coxeter group with a two-colouring. `Orb` is the space of the regular orbits, `CS` the space of the pairs of tropical points for which some cluster has all its coordinates `x_i + i y_i` in the half-plane `0 ≤ arg z < π`, `z ≠ 0`, and `HolForm` says that there is a homeomorphism `Orb ≃ CS` that is given in
the charts by solutions of the flat system. (1) `hol_all`, rank one: `HolForm` is proved directly for one node (`unitProof_HOLA1`). (2) `hol_all`, rank at least two: take the fundamental weights and an edge basis of the solutions (`unitProof_CLBOUND`). The same edge basis serves
the two colourings (`edge_op`), because the equation of the solutions does not see the colouring. `BaseAll` gives a flat base map for each colouring, `BridgeAll` gives a scale and one flat map on the full tube for each cluster list, and `hol_of_base` makes the homeomorphism from
them. (3) `base_all` and `bridge_all` prove these two inputs (`CLBASE.baseEx`, `CLBELT.bridge_all`). (4) `all_of_hol`, the other clauses follow from `HolForm`: `hol_iff` turns it into a diffeomorphism `Ψ` in solution coordinates; the orbit map is the quotient covering of a free
action (`oc_cov`) and a local diffeomorphism, so its composition with `Ψ` is both; a homeomorphism is an isomorphism of the fundamental groups (`pi_bij`: the maps of `Ψ` and of its inverse compose to the identity). (5) For an exchange graph with the start matrix of the colouring,
`viii_10_5` gives a homeomorphism `T` from the tropical points to those of the graph, and `theta_S` says that `T × T` maps `CS` onto the space of the graph, because the condition on both sides is the same condition on the coordinates at the start vertex. So `Ψ` followed by `T × T` is the
last homeomorphism. (6) The statement on tubes follows from `HolForm` by `unitProof_REDUCEALL`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

open Topology Filter

open scoped Manifold ContDiff

namespace HOLALL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

def UNIT_HOLALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs),
    HolForm cs χ ∧
    (letI := CLMFD.sCharted χ hM
      ∃ Ψ : Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ CS χ, CLMFD.SolCoord cs χ Ψ ∧
        (IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (fun e : Reg cs => Ψ (oc cs e)) ∧ IsQuotientCoveringMap (fun e : Reg cs => Ψ (oc cs e)) W) ∧
        (∀ x : Orb cs, Function.Bijective (FundamentalGroup.map (⟨Ψ, Ψ.continuous⟩ : C(Orb cs, CS χ)) x)) ∧
        ∀ (A : TropAtlas) (s₀ : A.V) (o : B ≃ A.I s₀), (∀ i j, A.v s₀ (o i) (o j) = v0 χ i j) →
          ∃ T : TT χ ≃ₜ A.X, JOIN68.IsTheta cs χ A s₀ o T ∧ ∃ Ω : Orb cs ≃ₜ A.S, ∀ x, (Ω x).1 = (T (Ψ x).1.1, T (Ψ x).1.2)) ∧
    REDUCE.TubeStar cs χ

end HOLALL

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace HOLALL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

def BaseAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    ∀ u : B → B →₀ ℝ, F8.IsFundamentalWeights M u → ∀ p, CLORTH.IsEdgeBasis cs χ u p → ∃ Γ₀, CLCROSS.Base cs χ p (fun _ => 1) Γ₀

def BridgeAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    ∀ u : B → B →₀ ℝ, F8.IsFundamentalWeights M u → ∀ p, CLORTH.IsEdgeBasis cs χ u p →
      (∃ Γ₀, CLCROSS.Base cs χ p (fun _ => 1) Γ₀) → (∃ Γ₀, CLCROSS.Base cs (QGFan.op χ) p (fun _ => 1) Γ₀) →
      ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∃ Γ₀, CLCROSS.Base cs χ p s Γ₀ ∧ CLCROSS.Bridge χ Γ₀

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

theorem sol_op (f : (B → ℂ) → ℂ) (z : B → ℂ) : IsSol cs (QGFan.op χ) f z ↔ IsSol cs χ f z := by unfold IsSol; rw [QGFan.op_order]

/-- one edge basis serves both colourings -/
theorem edge_op {u : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} (hp : CLORTH.IsEdgeBasis cs χ u p) : CLORTH.IsEdgeBasis cs (QGFan.op χ) u p :=
  ⟨fun j => ⟨fun z hz => (sol_op χ _ _).2 ((hp.1 j).1 z hz), (hp.1 j).2⟩, hp.2⟩

variable {χ}

/-- the orbit map is the quotient covering of a free action of `W` -/
theorem oc_cov : IsQuotientCoveringMap (oc cs) W := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- a homeomorphism is an isomorphism of the fundamental groups -/
theorem pi_bij {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (Φ : X ≃ₜ Y) (x : X) : Function.Bijective (FundamentalGroup.map (⟨Φ, Φ.continuous⟩ : C(X, Y)) x) := by
  let f : C(X, Y) := ⟨Φ, Φ.continuous⟩
  let g : C(Y, X) := ⟨Φ.symm, Φ.symm.continuous⟩
  have h1 : g.comp f = ContinuousMap.id X := ContinuousMap.ext fun x => Φ.symm_apply_apply x
  have h2 : f.comp g = ContinuousMap.id Y := ContinuousMap.ext fun y => Φ.apply_symm_apply y
  have e1 : CategoryTheory.Functor.id (FundamentalGroupoid X) = (FundamentalGroupoid.map f).comp (FundamentalGroupoid.map g) := by rw [← FundamentalGroupoid.map_comp, h1, FundamentalGroupoid.map_id]
  have e2 : (FundamentalGroupoid.map g).comp (FundamentalGroupoid.map f) = CategoryTheory.Functor.id (FundamentalGroupoid Y) := by rw [← FundamentalGroupoid.map_comp, h2, FundamentalGroupoid.map_id]
  have E : (FundamentalGroupoid.map f).IsEquivalence := (CategoryTheory.Equivalence.mk (FundamentalGroupoid.map f) (FundamentalGroupoid.map g) (CategoryTheory.eqToIso e1) (CategoryTheory.eqToIso e2)).isEquivalence_functor
  obtain ⟨h3, h4⟩ := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (FundamentalGroupoid.map f)).map_bijective ⟨x⟩ ⟨x⟩
  refine ⟨fun a b h => ?_, fun c => ?_⟩
  · have h5 := h3 (congrArg CategoryTheory.End.asHom h)
    cases a; cases b; exact congrArg _ h5
  · obtain ⟨a, ha⟩ := h4 c.asHom
    refine ⟨⟨a⟩, ?_⟩
    cases c; exact congrArg _ ha

/-- `ϑ × ϑ` maps `S = CS χ` onto the space `A.S` of the exchange graph -/
theorem theta_S (hM : IsIrreducible M) {A : TropAtlas} {s₀ : A.V} {o : B ≃ A.I s₀} (hv : ∀ i j, A.v s₀ (o i) (o j) = v0 χ i j) {T : TT χ ≃ₜ A.X} (hT : JOIN68.IsTheta cs χ A s₀ o T) (z : TT χ × TT χ) :
    z ∈ CS χ ↔ (T.prodCongr T) z ∈ A.S := by
  obtain ⟨-, -, -, -, -, hG, -, -, -, -, -, ⟨hC, -⟩, -⟩ := CLHALF.unitProof_CLHALF B W M cs hM χ
  have hO := (hG _ (lists_O cs χ)).1
  have h1 : ∀ φ : TT χ, (fun i => (T φ).1 s₀ (o i)) = q χ CLCHART.O φ.1 := fun φ => funext fun i => hT _ hO φ i
  obtain ⟨x, y⟩ := z
  rw [hC x y, ((CLCHART.unitProof_CLCHART.1 A B (v0 χ) s₀ o hv).2 _)]
  show _ ↔ ((fun i => (T x).1 s₀ (o i), fun i => (T y).1 s₀ (o i)) : (B → ℝ) × (B → ℝ)) ∈ _
  rw [h1, h1]

end Gen

theorem hol_all (H1 : BaseAll) (H2 : BridgeAll) {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) : HolForm cs χ := by
  have h0 : 0 < Fintype.card B := Fintype.card_pos_iff.2 hM.1
  rcases (by omega : Fintype.card B = 1 ∨ 2 ≤ Fintype.card B) with h | h
  · exact (HOLA1.unitProof_HOLA1 B W M cs χ).1 h
  · obtain ⟨u, hu⟩ := F8.exists_isFundamentalWeights cs
    obtain ⟨-, -, -, -, -, hB⟩ := CLBOUND.unitProof_CLBOUND B W M cs hM χ
    obtain ⟨p, hp', hd, -⟩ := hB u hu
    have hp : CLORTH.IsEdgeBasis cs χ u p := ⟨hp', hd⟩
    obtain ⟨s, hs, Γ₀, h1, h2⟩ := H2 B W M cs hM h χ u hu p hp (H1 B W M cs hM h χ u hu p hp) (H1 B W M cs hM h (QGFan.op χ) u hu p (edge_op χ hp))
    exact CLCROSS.hol_of_base hM h hu hp hs h1 h2

/-- all clauses from the first one -/
theorem all_of_hol (H : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, HolForm cs χ) : UNIT_HOLALL := by
  intro B W _ _ M _ _ cs hM χ
  have h1 := H B W M cs hM χ
  let _ := CLMFD.sCharted χ hM
  refine ⟨h1, ?_, (REDUCEALL.unitProof_REDUCEALL B W M cs hM χ).1.1 h1⟩
  obtain ⟨Ψ, hΨ⟩ := (CLMFD.hol_iff χ hM).1 h1
  refine ⟨Ψ, hΨ, ⟨fun e => ?_, oc_cov.homeomorph_comp Ψ.toHomeomorph⟩, fun x => pi_bij Ψ.toHomeomorph x, fun A s₀ o hv => ?_⟩
  · exact (CLMFD.oc_local cs e).comp _ _ (Ψ.isLocalDiffeomorph (oc cs e))
  · obtain ⟨⟨k, hk⟩, hJ⟩ := JOIN68.viii_10_5 cs hM χ
    obtain ⟨⟨P, hP, -⟩, hJ'⟩ := hJ k hk
    obtain ⟨⟨T, hT, -⟩, -⟩ := (hJ' P hP).2 A s₀ o hv
    exact ⟨T, hT, Ψ.toHomeomorph.trans ((T.prodCongr T).subtype (theta_S hM hv hT)), fun x => rfl⟩

/-- **THE THEOREM FROM THE TWO INPUTS** -/
theorem from_two (H1 : BaseAll) (H2 : BridgeAll) : UNIT_HOLALL := all_of_hol fun _ _ _ _ _ _ _ _ hM χ => hol_all H1 H2 hM χ

end HOLALL

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace HOLALL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

theorem base_all : BaseAll := fun _ _ _ _ _ _ _ _ hM h2 χ _ hu _ hp => CLBASE.baseEx hM h2 χ hu hp

/-- **THE THEOREM FROM THE BRIDGE ALONE** -/
theorem from_bridge (H : BridgeAll) : UNIT_HOLALL := from_two base_all H

end HOLALL

end

namespace HOLALL

theorem bridge_all : BridgeAll := CLBELT.bridge_all

/-- **THE THEOREM, with no hypothesis** -/
theorem unitProof_HOLALL : UNIT_HOLALL := from_bridge bridge_all

end HOLALL
