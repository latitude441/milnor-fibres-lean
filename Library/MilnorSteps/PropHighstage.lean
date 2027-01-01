/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.ThreadedCycles
public import Library.MilnorSteps.TwoFreeSummands

@[expose] public section

/-!
# Stages of an equivariant map: change of the target, and the trivial subgroup

HAND PROOF. (1) The fixed points of the trivial subgroup are the whole space (`fxBot`), and the two group actions agree. So two free summands in the homology for `Γ` give two free summands for `N(1)/1` on these fixed points (`reg2_bot`). (2) `stage_any`: the stage condition for `H` can be checked on maps between the fixed sets: a map on the points with a larger stabiliser, compatible with `N(H)/H`, that extends to a homotopy equivalence of the `H`-fixed sets, gives the extension that the stage asks for; outside the fixed set nothing changes. (3) `stok_to`: let the target `Z` be
replaced by an equivariantly homotopy equivalent `Y`. Compose the given map with `Y → Z`, use the stage for `Z`, and go back with `Z → Y`. On the part where the map was given the result differs from it by the equivariant homotopy; the equivariant extension of homotopies for the cell complex `X` corrects this. A map that is homotopic to a homotopy equivalence is one. (4) `gam_st`: a cell of `X^H` with a stabiliser `≠ 1` in `N(H)/H` has a stabiliser in `G` that is larger than `H`, because the group acts freely on the other cells.

FIDELITY. The file is a support file for the stages of Section 7 (Proposition 7.10). The printed statements are in the folder `MilnorFibres/`.
-/

set_option autoImplicit false


set_option maxHeartbeats 4000000

set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace PLZ4

open N3CANC N3LAT N3RATL N3REC Topology Set Topology.RelCWComplex ContinuousMap AbstractSimplicialComplex Fr1G3

open scoped unitInterval ContinuousMap MonoidAlgebra

section bot

variable {Γ : Type} [Group Γ] {Z : Type} [TopologicalSpace Z] [MulAction Γ Z] [ContinuousConstSMul Γ Z]

/-- the fixed points of the trivial subgroup are all points -/
def fxBot : Fx (⊥ : Subgroup Γ) Z ≃ₜ Z where
  toFun x := x.1
  invFun z := ⟨z, fun g hg => by rw [Subgroup.mem_bot.1 hg, one_smul]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- the action of a group element on `H_q` with the trivial character -/
theorem single_smul {N : Type} [Group N] {T : Type} [TopologicalSpace T] [MulAction N T] [ContinuousConstSMul N T] (q : ℕ) (n : N) (w : KTw (1 : N →* ℤˣ) q T) :
    ((MonoidAlgebra.single n 1 : ℤ[N]) • w : KTw (1 : N →* ℤˣ) q T) = hh q (⟨fun z => n • z, continuous_const_smul n⟩ : C(T, T)) w := by
  refine (repMod_single (hrepT (1 : N →* ℤˣ) q T) n 1 w).trans ?_
  rw [one_smul]
  change (((1 : N →* ℤˣ) n : ℤˣ) : ℤ) • hh q (⟨fun z => n • z, continuous_const_smul n⟩ : C(T, T)) w = _
  rw [MonoidHom.one_apply, Units.val_one, one_smul]

/-- two free summands for `Γ` acting on `Z` give two free summands for `N(1)/1` acting on the fixed points of the trivial subgroup -/
theorem reg2_bot (q : ℕ) (h : Fr1Eich.Reg2 Γ (KTw (1 : Γ →* ℤˣ) q Z)) :
    Fr1Eich.Reg2 (Nq (⊥ : Subgroup Γ)) (KTw (1 : Nq (⊥ : Subgroup Γ) →* ℤˣ) q (Fx (⊥ : Subgroup Γ) Z)) := by
  classical
  obtain ⟨w, l, hw⟩ := h
  let i : C(Fx (⊥ : Subgroup Γ) Z, Z) := ⟨fun x => x.1, by fun_prop⟩
  let r : C(Z, Fx (⊥ : Subgroup Γ) Z) := ⟨fxBot.symm, fxBot.symm.continuous⟩
  let hi : KTw (1 : Nq (⊥ : Subgroup Γ) →* ℤˣ) q (Fx (⊥ : Subgroup Γ) Z) →+ KTw (1 : Γ →* ℤˣ) q Z := hh q i
  let w' : Fin 2 → KTw (1 : Nq (⊥ : Subgroup Γ) →* ℤˣ) q (Fx (⊥ : Subgroup Γ) Z) := fun j => hh q r (w j)
  refine ⟨w', fun j => (l j).comp hi, fun a b n => ?_⟩
  induction n using QuotientGroup.induction_on with
  | _ n =>
    have h1 : ((QuotientGroup.mk n : Nq (⊥ : Subgroup Γ)) = 1) ↔ n.1 = 1 := by
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_bot]
    have h2 := hw a b n.1
    rw [single_smul] at h2
    refine (congrArg (fun t => l a (hi t)) (single_smul q (QuotientGroup.mk n : Nq (⊥ : Subgroup Γ)) (w' b))).trans ?_
    have h3 : ∀ x : Hh q Z, hh q i (hh q (⟨fun z => (QuotientGroup.mk n : Nq (⊥ : Subgroup Γ)) • z, continuous_const_smul _⟩ : C(Fx (⊥ : Subgroup Γ) Z, Fx (⊥ : Subgroup Γ) Z)) (hh q r x)) =
        hh q (⟨fun z => n.1 • z, continuous_const_smul n.1⟩ : C(Z, Z)) x := fun x => by
      rw [← hh_comp, ← hh_comp]; rfl
    refine (congrArg (l a) (h3 (w b))).trans ?_
    simp only [h1]
    exact h2

end bot

section transfer

variable {G : Type} [Group G] [Finite G] {X Y Z : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]

theorem stage_any (H : Subgroup G) [Nonempty Y]
    (h : ∀ g : C((Subtype.val ⁻¹' Sg H X : Set (Fx H X)), (Subtype.val ⁻¹' Sg H Y : Set (Fx H Y))),
      (∀ (n : Nq H) (x : Fx H X) (hx : x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))) (hx' : n • x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))), (g ⟨n • x, hx'⟩ : Fx H Y) = n • (g ⟨x, hx⟩ : Fx H Y)) →
      (∀ (J : Subgroup G) (hJ : H < J), ∃ e : Fx J X ≃ₕ Fx J Y, ∀ x : Fx J X, (e x : Y) = (g ⟨⟨x.1, Fx_anti hJ.le x.2⟩, Fx_sub_Sg hJ x.2⟩ : Fx H Y).1) →
      ∃ f : C(Fx H X, Fx H Y), (∀ (n : Nq H) (x : Fx H X), f (n • x) = n • f x) ∧ (∀ x : (Subtype.val ⁻¹' Sg H X : Set (Fx H X)), f x = g x) ∧ ∃ e : Fx H X ≃ₕ Fx H Y, e.toFun = f) :
    StOK X Y H := by
  classical
  intro f hc he hJ
  have hm1 : MapsTo f (Sg H X) (Sg H Y) := fun x hx => lt_of_lt_of_le hx (mem_Fx.1 ((hJ _ hx).maps (mem_Fx.2 le_rfl)))
  let g : C((Subtype.val ⁻¹' Sg H X : Set (Fx H X)), (Subtype.val ⁻¹' Sg H Y : Set (Fx H Y))) :=
    ⟨fun x => ⟨⟨f x.1.1, Sg_sub (hm1 x.2)⟩, hm1 x.2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact hc.comp_continuous (by fun_prop) fun x => x.2⟩
  obtain ⟨F, F1, F2, ⟨e, F3⟩⟩ := h g (by
    intro n x hx hx'
    induction n using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (he n.1 n.2 x.1 hx)) (fun J hJ' => (hJ J hJ').imp fun e he x => he x)
  let F' : X → Y := fun x => if h : x ∈ Fx H X then (F ⟨x, h⟩ : Y) else f x
  have hF' : ∀ x (h : x ∈ Fx H X), F' x = F ⟨x, h⟩ := fun x h => dite_eq_left h
  have mk : ∀ {n : G} (_ : n ∈ Subgroup.normalizer (H : Set G)) {x : X} (_ : x ∈ Fx H X), n • x ∈ Fx H X := fun {n} h {x} hx => by
    have := Fx_smul n hx; rwa [norm_iff.1 h] at this
  refine ⟨F', fun n hn x hx => ?_, fun x hx => ?_, e, fun x => ?_⟩
  · rw [hF' x hx, hF' _ (mk hn hx)]
    exact congrArg Subtype.val (F1 (QuotientGroup.mk ⟨n, hn⟩) ⟨x, hx⟩)
  · rw [hF' x (Sg_sub hx)]
    exact congrArg Subtype.val (F2 ⟨⟨x, Sg_sub hx⟩, hx⟩)
  · rw [hF' x x.2, ← F3]

/-- the stage for a target `Z` gives the stage for each target `Y` that is equivariantly homotopy equivalent to `Z`; no cell structure on `Y` or `Z` -/
theorem stok_to (c : NCW G X) (H : Subgroup G) [Nonempty Y] (M : ℕ) (dX : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n))
    (E : GEquiv G Z Y) (hs : StOK X Z H) : StOK X Y H := by
  classical
  obtain ⟨u, v, hu, hv, h1, h2⟩ := E
  have hvu := h2
  obtain ⟨K, hK⟩ := h2
  refine stage_any H fun g hg he => ?_
  let y0 : Y := Classical.arbitrary Y
  let f : X → Z := fun x => if h : x ∈ Sg H X then v (g ⟨⟨x, Sg_sub h⟩, h⟩ : Fx H Y).1 else v y0
  have hf : ∀ x (h : x ∈ Sg H X), f x = v (g ⟨⟨x, Sg_sub h⟩, h⟩ : Fx H Y).1 := fun x h => dite_eq_left h
  obtain ⟨F, F1, F2, F3⟩ := hs f (by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun x : Sg H X => v (g ⟨⟨x.1, Sg_sub x.2⟩, x.2⟩ : Fx H Y).1 := by fun_prop
      exact this.congr fun x => (hf x.1 x.2).symm)
    (fun n hn x hx => by
      have hx' : n • x ∈ Sg H X := by
        have := @NCW.Sub.set_inv (Nq H) _ (Fx H X) _ _ _ _ (cwF c H) (ncwF c H) (sgS c H) (QuotientGroup.mk ⟨n, hn⟩) ⟨x, Sg_sub hx⟩ hx
        exact this
      rw [hf x hx, hf _ hx', ← hv]
      refine congrArg v ?_
      have := congrArg Subtype.val (hg (QuotientGroup.mk ⟨n, hn⟩) ⟨x, Sg_sub hx⟩ hx hx')
      exact this)
    (fun J hJ => by
      obtain ⟨e, he'⟩ := he J hJ
      obtain ⟨e2, h4⟩ := ge_he hv hu hvu h1 J
      refine ⟨e.trans e2, fun x => ?_⟩
      rw [hf x.1 (Fx_sub_Sg hJ x.2)]
      exact (h4 (e x)).trans (congrArg v (he' x)))
  obtain ⟨e3, h5⟩ := F3
  obtain ⟨e4, h6⟩ := ge_he hu hv h1 hvu H
  let P : C(Fx H X, Fx H Y) := (e3.trans e4).toFun
  have hP : ∀ x, (P x : Y) = u (F x.1) := fun x => (h6 (e3 x)).trans (congrArg u (h5 x))
  have hPe : Eqv (Nq H) P := fun n x => by
    induction n using QuotientGroup.induction_on with
    | _ n =>
      refine Subtype.ext ?_
      rw [hP]
      change u (F (n.1 • x.1)) = n.1 • (P x : Y)
      rw [hP, F1 n.1 n.2 x.1 x.2, hu]
  have kF : ∀ (t : I) (x : (Subtype.val ⁻¹' Sg H X : Set (Fx H X))), K (t, (g x : Fx H Y).1) ∈ Fx H Y := fun t x b hb => by rw [← hK, (g x : Fx H Y).2 b hb]
  let _ : CWComplex (univ : Set (Fx H X)) := cwF c H
  let q : C((Subtype.val ⁻¹' Sg H X : Set (Fx H X)) × I, Fx H Y) := ⟨fun p => ⟨K (p.2, (g p.1 : Fx H Y).1), kF p.2 p.1⟩, by fun_prop⟩
  obtain ⟨R, r1, r2, r3⟩ := nhep (ncwF c H) (sgS c H) (sgS_free c H) M (fun n hn => ⟨fun e => (dX n hn).false (upc c H e).1⟩) P hPe q.curry (fun n x hx hx' => by
      refine ContinuousMap.ext fun t => ?_
      induction n using QuotientGroup.induction_on with
      | _ n =>
        refine Subtype.ext ?_
        change K (t, (g ⟨_, hx'⟩ : Fx H Y).1) = n.1 • K (t, (g ⟨x, hx⟩ : Fx H Y).1)
        rw [← hK]
        refine congrArg (fun y => K (t, y)) ?_
        exact congrArg Subtype.val (hg (QuotientGroup.mk n) x hx hx'))
    (fun a => by
      refine Subtype.ext ?_
      change K (0, (g a : Fx H Y).1) = _
      rw [hP, K.apply_zero, F2 a.1.1 a.2, hf a.1.1 a.2]; rfl)
  obtain ⟨e, h7⟩ := he_congr (e3.trans e4) R r3.hom
  refine ⟨R, r1, fun x => (r2 x).trans (Subtype.ext ?_), e, h7⟩
  change K (1, (g x : Fx H Y).1) = _
  rw [K.apply_one]; rfl

end transfer

section gam

variable {G : Type} [Group G] [Finite G] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [CWComplex (univ : Set Y)] (c : NCW G X) (c' : NCW G Y) (H : Subgroup G)

/-- a cell of `X^H` with a stabiliser `≠ 1` in `N(H)/H` has a stabiliser in `G` that is larger than `H` -/
theorem gam_st {n : ℕ} (e : @cell _ _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) n)
    (h : (⊥ : Subgroup (Nq H)) < @cst (Nq H) _ (Fx H X) _ _ (cwF c H) (ncwF c H) n e) : H < cst c (upc c H e).1 := by
  obtain ⟨g, hg, h1⟩ := Set.exists_of_ssubset (SetLike.coe_ssubset_coe.2 h)
  refine lt_of_le_of_ne (upc c H e).2 fun h2 => h1 ?_
  exact (Subgroup.mem_bot).2 (sgS_free c H n g e (fun h3 => (show H < cst c (upc c H e).1 from h3).ne h2) hg)

end gam

end PLZ4

end
