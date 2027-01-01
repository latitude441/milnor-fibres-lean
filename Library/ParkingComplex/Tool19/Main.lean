/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Mathlib.LinearAlgebra.Trace
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The trace and the minus index of an involution on an invariant subspace

HAND PROOF. For an endomorphism `f` and a subspace `U`, `indOn f U` is the dimension of the part of `U` on which `f = -1`, and `trOn f U` is the trace
on `U`.
(1) `inv_trace`, `inv_trace_on`: if `t² = 1` then the trace is `dim U - 2 indOn t U`, because `(1 - t)/2` is the projection to the space `t = -1` and
the trace of a projection is its rank. (2) `exch_pair_on`: if an involution exchanges two subspaces `U₁`, `U₂` with intersection `0`, its minus index
on `U₁ + U₂` is `dim U₁`, because `x ↦ x - t x` is an isomorphism from `U₁` to the minus space. (3) `indOn_sup`: the minus index is additive for a
direct sum of invariant subspaces.
(4) `cancel_trace`: let `w` map the simple root of each `j` in a set `J` of one colour to its negative, and let `U` be invariant under `w` and contain
these roots. Multiply `w` on the left by the product of the reflections of `J`. This raises the trace on `U` by `2 |J|` and lowers the minus index by
`|J|`. The simple roots of one colour are orthogonal and of norm `1` for the form, so `P x = ∑_J (α_j, x) α_j` is a projection of rank `|J|`; the
product of the reflections is `1 - 2 P`, and `w P = P w = -P` on `U`. So the new map is `w + 2 P`, and `cancel_projection` compares its trace and its
minus index with those of `w`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT19

open F1 F16

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable abbrev sig (cs : CoxeterSystem M W) (w : W) : Module.End ℝ (B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation cs w

/-- `prodOn cs χ J b`: the product of the simple reflections `s_j`, `j ∈ J`, of colour `b` (they commute). -/
noncomputable def prodOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (b : Bool) : W :=
  (J.filter (fun i => χ.colour i = b)).noncommProd cs.simple
    (fun i hi j hj _ => χ.comm i j
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm))

open Classical in
noncomputable def trOn (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) : ℝ :=
  if h : ∀ x ∈ U, f x ∈ U then LinearMap.trace ℝ U (f.restrict h) else 0

noncomputable def indOn (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (f + 1) ⊓ U : Submodule ℝ (B →₀ ℝ))

end Defs

section Core

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- INV-TRACE (N16): an involution of a finite-dimensional real space has trace `dim V - 2 dim ker (t + 1)`. -/
theorem inv_trace {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (t : Module.End ℝ V)
    (ht : t * t = 1) :
    LinearMap.trace ℝ V t =
      (Module.finrank ℝ V : ℝ) - 2 * (Module.finrank ℝ (LinearMap.ker (t + 1)) : ℝ) := by
  let q : Module.End ℝ V := (1 / 2 : ℝ) • (1 - t)
  have htt : ∀ x, t (t x) = x := fun x => congrArg (fun f : Module.End ℝ V => f x) ht
  have hq : LinearMap.IsProj (LinearMap.ker (t + 1)) q := by
    constructor
    · intro x
      change t ((1 / 2 : ℝ) • (x - t x)) + (1 / 2 : ℝ) • (x - t x) = 0
      rw [map_smul, map_sub, htt]
      module
    · intro x hx
      have hx' : t x = -x := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx)
      change (1 / 2 : ℝ) • (x - t x) = x
      rw [hx']
      module
  have htr := hq.trace
  change LinearMap.trace ℝ V ((1 / 2 : ℝ) • (1 - t)) = _ at htr
  rw [map_smul, map_sub] at htr
  simp only [smul_eq_mul, show (1 : Module.End ℝ V) = LinearMap.id by rfl,
    LinearMap.trace_id] at htr
  linarith

private theorem involution_apply {V : Type} [AddCommGroup V] [Module ℝ V]
    {t : Module.End ℝ V} (ht : t * t = 1) (x : V) : t (t x) = x :=
  congrArg (fun f : Module.End ℝ V => f x) ht

private theorem exchange_dim {V : Type} [AddCommGroup V] [Module ℝ V]
    (t : Module.End ℝ V) (ht : t * t = 1) (U1 U2 : Submodule ℝ V)
    (hd : Disjoint U1 U2) (hmap : U1.map t = U2) :
    Module.finrank ℝ (LinearMap.ker (t + 1) ⊓ (U1 ⊔ U2) : Submodule ℝ V) = Module.finrank ℝ U1 := by
  have hm : ∀ x ∈ U1, t x ∈ U2 := by
    intro x hx
    rw [← hmap]
    exact ⟨x,hx,rfl⟩
  have hm' : ∀ x ∈ U2, t x ∈ U1 := by
    intro x hx
    rw [← hmap] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    change t (t y) ∈ U1
    rw [involution_apply ht]
    exact hy
  let K := LinearMap.ker (t + 1) ⊓ (U1 ⊔ U2)
  let f : U1 →ₗ[ℝ] K := ((1 - t).comp U1.subtype).codRestrict K (by
    intro x
    constructor
    · change t ((x : V) - t x) + ((x : V) - t x) = 0
      rw [map_sub, involution_apply ht]
      abel
    · exact Submodule.sub_mem _ (Submodule.mem_sup_left x.property)
        (Submodule.mem_sup_right (hm x x.property)))
  have hinj : Function.Injective f := by
    intro x y he
    have he' : (x : V) - t x = (y : V) - t y := congrArg Subtype.val he
    have hfix : t ((x : V) - y) = (x : V) - y := by
      rw [map_sub]
      apply sub_eq_zero.mp
      calc
        _ = -(((x : V) - t x) - ((y : V) - t y)) := by abel
        _ = 0 := by rw [he', sub_self, neg_zero]
    have hzero : (x : V) - y = 0 := hd.le_bot
      ⟨U1.sub_mem x.property y.property, hfix ▸ hm _ (U1.sub_mem x.property y.property)⟩
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp x.property.2
    have hx : t (x : V) + (x : V) = 0 := LinearMap.mem_ker.mp x.property.1
    have heq : a + t b = -(t a + b) := by
      rw [← hab, map_add] at hx
      apply eq_neg_of_add_eq_zero_left
      calc
        _ = t a + t b + (a + b) := by abel
        _ = 0 := hx
    have hzero : a + t b = 0 := hd.le_bot ⟨U1.add_mem ha (hm' b hb),
      heq ▸ U2.neg_mem (U2.add_mem (hm a ha) hb)⟩
    have hzero' : t a + b = 0 := by
      have h := congrArg t hzero
      simpa only [map_add, map_zero, involution_apply ht] using h
    have hb' : b = -t a := eq_neg_of_add_eq_zero_right hzero'
    refine ⟨⟨a,ha⟩,Subtype.ext ?_⟩
    change a - t a = (x : V)
    rw [← hab, hb']
    exact sub_eq_add_neg _ _
  exact (LinearEquiv.ofBijective f ⟨hinj,hsurj⟩).finrank_eq.symm

private noncomputable def kernelRestrictEquiv {V : Type} [AddCommGroup V] [Module ℝ V]
    (t : Module.End ℝ V) (U : Submodule ℝ V) (hU : ∀ x ∈ U, t x ∈ U) :
    LinearMap.ker (t.restrict hU + 1) ≃ₗ[ℝ] (LinearMap.ker (t + 1) ⊓ U : Submodule ℝ V) where
  toFun x := ⟨x.val.val, ⟨by
    have h := congrArg (fun y : U => (y : V)) (LinearMap.mem_ker.mp x.property)
    exact h, x.val.property⟩⟩
  invFun x := ⟨⟨x.val,x.property.2⟩, by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact LinearMap.mem_ker.mp x.property.1⟩
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl
  map_smul' a x := rfl

/-- INV-TRACE on an invariant subspace, in the map's vocabulary: `trOn t U = dim U - 2 indOn t U`. -/
theorem inv_trace_on [Fintype B] (t : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1) (U : Submodule ℝ (B →₀ ℝ))
    (hU : ∀ x ∈ U, t x ∈ U) :
    trOn t U = (Module.finrank ℝ U : ℝ) - 2 * (indOn t U : ℝ) := by
  have htU : t.restrict hU * t.restrict hU = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact involution_apply ht x
  have hdim := (kernelRestrictEquiv t U hU).finrank_eq
  simpa only [trOn, dif_pos hU, hdim, indOn] using inv_trace (V := U) (t.restrict hU) htU

/-- EXCH-PAIR on `U1 ⊔ U2`: an involution exchanging two disjoint subspaces has minus index `dim U1` on their sum. -/
theorem exch_pair_on (t : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1) (U1 U2 : Submodule ℝ (B →₀ ℝ))
    (hd : Disjoint U1 U2) (hmap : U1.map t = U2) :
    indOn t (U1 ⊔ U2) = Module.finrank ℝ U1 := by
  exact exchange_dim t ht U1 U2 hd hmap

/-- Minus indices add over an invariant direct sum (GL7). -/
theorem indOn_sup [Fintype B] (f : Module.End ℝ (B →₀ ℝ)) (U1 U2 : Submodule ℝ (B →₀ ℝ)) (hd : Disjoint U1 U2)
    (h1 : ∀ x ∈ U1, f x ∈ U1) (h2 : ∀ x ∈ U2, f x ∈ U2) :
    indOn f (U1 ⊔ U2) = indOn f U1 + indOn f U2 := by
  let K := LinearMap.ker (f + 1)
  have heq : K ⊓ (U1 ⊔ U2) = (K ⊓ U1) ⊔ (K ⊓ U2) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx.2
      have hsum : (f a + a) + (f b + b) = 0 := by
        have h : f (a + b) + (a + b) = 0 := LinearMap.mem_ker.mp hx.1
        rw [map_add] at h
        calc
          _ = f a + f b + (a + b) := by abel
          _ = 0 := h
      have hneg : f a + a = -(f b + b) := eq_neg_of_add_eq_zero_left hsum
      have hzero : f a + a = 0 := hd.le_bot
        ⟨U1.add_mem (h1 a ha) ha, hneg ▸ U2.neg_mem (U2.add_mem (h2 b hb) hb)⟩
      have hzero' : f b + b = 0 := by rw [hzero, zero_add] at hsum; exact hsum
      exact Submodule.mem_sup.mpr ⟨a,⟨hzero,ha⟩,b,⟨hzero',hb⟩,rfl⟩
    · exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  have hdK : Disjoint (K ⊓ U1) (K ⊓ U2) := hd.mono inf_le_right inf_le_right
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K ⊓ U1) (K ⊓ U2)
  rw [hdK.eq_bot, finrank_bot, add_zero, ← heq] at hdim
  exact hdim

private theorem cancel_projection {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f P : Module.End ℝ V) (hP : P * P = P)
    (hfP : ∀ x, f (P x) = -P x) (hPf : ∀ x, P (f x) = -P x) :
    LinearMap.trace ℝ V f = LinearMap.trace ℝ V (f + 2 • P) -
      2 * (Module.finrank ℝ (LinearMap.range P) : ℝ) ∧
    Module.finrank ℝ (LinearMap.ker (f + 1)) = Module.finrank ℝ (LinearMap.range P) +
      Module.finrank ℝ (LinearMap.ker (f + 2 • P + 1)) := by
  have hPP : ∀ x, P (P x) = P x := fun x => congrArg (fun g : Module.End ℝ V => g x) hP
  have hproj : LinearMap.IsProj (LinearMap.range P) P :=
    (LinearMap.isProj_range_iff_isIdempotentElem P).mpr hP
  have htrace := hproj.trace
  constructor
  · simp only [map_add, map_nsmul, htrace]
    push_cast
    ring
  · let g := f + 2 • P
    have hrg : LinearMap.range P ≤ LinearMap.ker (f + 1) := by
      rintro _ ⟨x,rfl⟩
      change f (P x) + P x = 0
      rw [hfP, neg_add_cancel]
    have hkg : LinearMap.ker (g + 1) ≤ LinearMap.ker (f + 1) := by
      intro x hx
      have hx' : f x + (2 : ℝ) • P x + x = 0 := by
        have h : f x + 2 • P x + x = 0 := LinearMap.mem_ker.mp hx
        simpa only [two_smul] using h
      have hp := congrArg P hx'
      rw [map_add, map_add, map_smul, map_zero, hPf, hPP] at hp
      have hzero : (2 : ℝ) • P x = 0 := by
        calc
          _ = -P x + (2 : ℝ) • P x + P x := by abel
          _ = 0 := hp
      have hPx : P x = 0 := (smul_eq_zero.mp hzero).resolve_left (by norm_num)
      change f x + x = 0
      simpa only [hPx, smul_zero, add_zero] using hx'
    have heq : LinearMap.ker (f + 1) = LinearMap.range P ⊔ LinearMap.ker (g + 1) := by
      apply le_antisymm
      · intro x hx
        have hfx : f x = -x := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx)
        refine Submodule.mem_sup.mpr ⟨P x,⟨x,rfl⟩,x - P x,?_,by abel⟩
        change f (x - P x) + 2 • P (x - P x) + (x - P x) = 0
        rw [map_sub, map_sub, hfP, hPP, hfx, sub_self, smul_zero, add_zero]
        abel
      · exact sup_le hrg hkg
    have hd : Disjoint (LinearMap.range P) (LinearMap.ker (g + 1)) := by
      refine disjoint_iff.mpr (le_antisymm ?_ bot_le)
      intro x hx
      obtain ⟨y,rfl⟩ := hx.1
      have h : f (P y) + (2 : ℝ) • P (P y) + P y = 0 := by
        have hh : f (P y) + 2 • P (P y) + P y = 0 := LinearMap.mem_ker.mp hx.2
        simpa only [two_smul] using hh
      rw [hfP, hPP] at h
      have hzero : (2 : ℝ) • P y = 0 := by
        calc
          _ = -P y + (2 : ℝ) • P y + P y := by abel
          _ = 0 := h
      exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range P) (LinearMap.ker (g + 1))
    rw [hd.eq_bot, finrank_bot, add_zero, ← heq] at hdim
    exact hdim

private theorem prodOn_insert_formula [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (J : Finset B) (i : B) (Y : Bool) (hi : i ∉ J) (hY : χ.colour i = Y) :
    prodOn cs χ (insert i J) Y = cs.simple i * prodOn cs χ J Y := by
  classical
  have hif : i ∉ J.filter (fun j => χ.colour j = Y) := fun h => hi (Finset.mem_filter.mp h).1
  simp only [prodOn, Finset.filter_insert, hY, ite_true,
    Finset.noncommProd_insert_of_notMem _ _ _ _ hif]

private theorem colour_product_formula (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (J : Finset B) (Y : Bool) (hY : ∀ j ∈ J, χ.colour j = Y) (x : B →₀ ℝ) :
    sig cs (prodOn cs χ J Y) x = x - ∑ j ∈ J,
      (2 * CoxeterMatrix.geometricForm M (simpleRoot j) x) • simpleRoot j := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [prodOn, sig, Glue.geometricRepresentation_one_apply]
  | @insert i J hi ih =>
    have hYi := hY i (Finset.mem_insert_self _ _)
    have hYJ : ∀ j ∈ J, χ.colour j = Y := fun j hj => hY j (Finset.mem_insert_of_mem hj)
    rw [prodOn_insert_formula cs χ J i Y hi hYi]
    change CoxeterSystem.geometricRepresentation cs (cs.simple i * prodOn cs χ J Y) x = _
    rw [Glue.geometricRepresentation_mul_apply, ih hYJ, Glue.geometricRepresentation_simple_apply]
    have hz : CoxeterMatrix.geometricForm M (simpleRoot i)
        (∑ j ∈ J, (2 * CoxeterMatrix.geometricForm M (simpleRoot j) x) • simpleRoot j) = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [map_smul, Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ
        (show i ≠ j from fun h => hi (h.symm ▸ hj)) (hYi.trans (hYJ j hj).symm), smul_zero]
    rw [map_sub, hz, sub_zero, Finset.sum_insert hi]
    abel

private theorem projection_rank {V : Type} [AddCommGroup V] [Module ℝ V]
    {J : Type} [Fintype J] (q : (J → ℝ) →ₗ[ℝ] V) (p : V →ₗ[ℝ] (J → ℝ))
    (hpq : ∀ x, p (q x) = x) : Module.finrank ℝ (LinearMap.range (q.comp p)) = Fintype.card J := by
  have hinj : Function.Injective q := Function.LeftInverse.injective hpq
  have hr : LinearMap.range (q.comp p) = LinearMap.range q := by
    apply le_antisymm
    · rintro _ ⟨y,rfl⟩
      exact ⟨p y,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨q x,by change q (p (q x)) = q x; rw [hpq]⟩
  rw [hr, ← (LinearEquiv.ofInjective q hinj).finrank_eq]
  simp

private noncomputable def rootSum (J : Finset B) (U : Submodule ℝ (B →₀ ℝ))
    (hJ : ∀ j ∈ J, simpleRoot j ∈ U) : (J → ℝ) →ₗ[ℝ] U :=
  { toFun := fun l => ∑ j : J, l j • (⟨simpleRoot (j : B),hJ j j.property⟩ : U)
    map_add' := by intro l k; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by intro a l; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

private theorem rootSum_val (J : Finset B) (U : Submodule ℝ (B →₀ ℝ))
    (hJ : ∀ j ∈ J, simpleRoot j ∈ U) (l : J → ℝ) :
    ((rootSum J U hJ l : U) : B →₀ ℝ) = ∑ j : J, l j • simpleRoot (j : B) := by
  simp only [rootSum, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Submodule.coe_smul]

private noncomputable def rootCoordinates (J : Finset B) (U : Submodule ℝ (B →₀ ℝ)) :
    U →ₗ[ℝ] (J → ℝ) := LinearMap.pi
  (fun j => (CoxeterMatrix.geometricForm M (simpleRoot j)).comp U.subtype)

theorem cancel_trace [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (J0 : Finset B)
    (Y : Bool) (U : Submodule ℝ (B →₀ ℝ))
    (hY : ∀ j ∈ J0, χ.colour j = Y)
    (hJ0U : ∀ j ∈ J0, simpleRoot j ∈ U)
    (hneg : ∀ j ∈ J0, sig cs w (simpleRoot j) = -simpleRoot j)
    (hU : ∀ x ∈ U, sig cs w x ∈ U) :
    trOn (sig cs w) U = trOn (sig cs (prodOn cs χ J0 Y * w)) U - 2 * (J0.card : ℝ) ∧
      indOn (sig cs w) U = J0.card + indOn (sig cs (prodOn cs χ J0 Y * w)) U := by
  classical
  let q := rootSum J0 U hJ0U
  let p := rootCoordinates (M := M) J0 U
  let P : Module.End ℝ U := q.comp p
  let f : Module.End ℝ U := (sig cs w).restrict hU
  have hqval : ∀ l, ((q l : U) : B →₀ ℝ) = ∑ j : J0, l j • simpleRoot (j : B) := by
    intro l
    exact rootSum_val J0 U hJ0U l
  have hpair : ∀ i j : J0, CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) =
      if j = i then 1 else 0 := by
    intro i j
    by_cases h : j = i
    · subst j
      simp [Glue.geometricForm_simpleRoot_self]
    · rw [if_neg h]
      exact Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ
        (fun he => h (Subtype.ext he.symm)) ((hY i i.property).trans (hY j j.property).symm)
  have hpq : ∀ l, p (q l) = l := by
    intro l
    funext i
    change CoxeterMatrix.geometricForm M (simpleRoot i) ((q l : U) : B →₀ ℝ) = l i
    rw [hqval, map_sum]
    simp only [map_smul, smul_eq_mul, hpair]
    simp
  have hPP : P * P = P := by
    apply LinearMap.ext
    intro x
    change q (p (q (p x))) = q (p x)
    rw [hpq]
  have hfP : ∀ x, f (P x) = -P x := by
    intro x
    apply Subtype.ext
    change sig cs w ((q (p x) : U) : B →₀ ℝ) = -((q (p x) : U) : B →₀ ℝ)
    rw [hqval, map_sum]
    simp only [map_smul, hneg _ (Subtype.coe_prop _), smul_neg, Finset.sum_neg_distrib]
  have hform : ∀ j ∈ J0, ∀ x, CoxeterMatrix.geometricForm M (simpleRoot j) (sig cs w x) =
      -CoxeterMatrix.geometricForm M (simpleRoot j) x := by
    intro j hj x
    have h := Glue.geometricForm_geometricRepresentation cs w (simpleRoot j) x
    change CoxeterMatrix.geometricForm M (sig cs w (simpleRoot j)) (sig cs w x) = _ at h
    rw [hneg j hj, map_neg, LinearMap.neg_apply] at h
    linarith
  have hPf : ∀ x, P (f x) = -P x := by
    intro x
    have h : p (f x) = -p x := by
      funext j
      exact hform j j.property x
    change q (p (f x)) = -q (p x)
    rw [h, map_neg]
  have hrank : Module.finrank ℝ (LinearMap.range P) = J0.card := by
    simpa only [Fintype.card_coe] using projection_rank (V := U) (J := J0) q p hpq
  have hPval : ∀ x : U, ((P x : U) : B →₀ ℝ) = ∑ j ∈ J0,
      CoxeterMatrix.geometricForm M (simpleRoot j) x • simpleRoot j := by
    intro x
    rw [show P x = q (p x) from rfl, hqval]
    exact Finset.sum_coe_sort J0
      (fun j : B => CoxeterMatrix.geometricForm M (simpleRoot j) x • simpleRoot j)
  have hchange : ∀ x : U, sig cs (prodOn cs χ J0 Y * w) x = ((f x + 2 • P x : U) : B →₀ ℝ) := by
    intro x
    change CoxeterSystem.geometricRepresentation cs (prodOn cs χ J0 Y * w) x = _
    rw [Glue.geometricRepresentation_mul_apply, colour_product_formula cs χ J0 Y hY]
    have hs : (∑ j ∈ J0, (2 * CoxeterMatrix.geometricForm M (simpleRoot j) (sig cs w x)) • simpleRoot j) =
        - (2 : ℝ) • ((P x : U) : B →₀ ℝ) := by
      rw [hPval, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hform j hj]
      module
    rw [hs]
    change sig cs w x - -(2 : ℝ) • ((P x : U) : B →₀ ℝ) = sig cs w x + 2 • ((P x : U) : B →₀ ℝ)
    simp only [neg_smul, sub_neg_eq_add, two_smul]
  have hgU : ∀ x ∈ U, sig cs (prodOn cs χ J0 Y * w) x ∈ U := by
    intro x hx
    rw [hchange ⟨x,hx⟩]
    exact (f ⟨x,hx⟩ + 2 • P ⟨x,hx⟩).property
  have hrestr : (sig cs (prodOn cs χ J0 Y * w)).restrict hgU = f + 2 • P := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (hchange x)
  obtain ⟨htrace,hindex⟩ := cancel_projection (V := U) f P hPP hfP hPf
  rw [hrank] at htrace hindex
  have hkw := (kernelRestrictEquiv (sig cs w) U hU).finrank_eq
  have hkg := (kernelRestrictEquiv (sig cs (prodOn cs χ J0 Y * w)) U hgU).finrank_eq
  rw [hrestr] at hkg
  constructor
  · simpa only [trOn, dif_pos hU, dif_pos hgU, hrestr] using htrace
  · simpa only [indOn, ← hkw, ← hkg] using hindex

end Core

end HXT19
