/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step73.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step73.RootApi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Zero coordinates of the canonical simple roots of a pointwise stabilizer

HAND PROOF. Let `U = ker(z - 1)` and `U' = ker(z' - 1)` for `z, z' ∈ W`, and let `J` be a set of
generators with `U ⊆ U'`, `ω_j ∈ U'` for `j ∈ J`, `dim U' = dim U + |J|`, and `α_j` a root of the
pointwise stabilizer `P` of `U` for `j ∈ J`. Let `Δ` be the canonical simple roots of `P`. Statement
(`canonVanish`): each `b ∈ Δ` that is not one of the `α_j`, `j ∈ J`, has the coordinate `0` at all
`j ∈ J`.

(1) `P` is conjugate to a standard parabolic subgroup by an element that sends the standard simple
roots to `Δ`. So `Δ` is linearly independent (`canonSimple_linearIndependent`), and each root of `P`
is a combination of `Δ` with coefficients of one sign (`rootsIn_signed_comb`).

(2) `finrank_span_rootsIn`: the roots of the stabilizer of `ker(z - 1)` span the orthogonal
complement of this space. So `|Δ| = n - dim U`, and the roots of the stabilizer of `U'` span a space
of dimension `n - dim U' = |Δ| - |J|`.

(3) Let `D` be the set of the `b ∈ Δ` with a coordinate that is not `0` at some `j ∈ J`. A root `β`
of the stabilizer of `U'` is a root of `P`, and `β_j = Q(β, ω_j) = 0` for `j ∈ J`. Write `β` as in
(1). The elements of `Δ` are positive roots, so all terms of the coordinate at `j` have one sign and
are `0`. So the elements of `D` do not occur, and `β` is in the span of `Δ ∖ D`.

(4) So `|Δ| - |J| ≤ |Δ| - |D|`, that is, `|D| ≤ |J|`. The roots `α_j`, `j ∈ J`, are in `Δ` and in
`D`, because a simple root that is in `P` is a canonical simple root. So `D` is the set of these
roots, which is the statement.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT98

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

def CanonVanish : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ (z z' : W) (J : Finset B),
      LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1) ≤
          LinearMap.ker (CoxeterSystem.geometricRepresentation cs z' - 1) →
      (∀ j ∈ J, ω j ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs z' - 1)) →
      Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z' - 1)) =
          Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1)) + J.card →
      (∀ j ∈ J, simpleRoot j ∈
        F73.rootsIn cs (F73.fixer cs (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1)))) →
      ∀ b ∈ F73.canonSimple cs (F73.fixer cs (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1))),
        (∀ j ∈ J, b ≠ simpleRoot j) → ∀ j ∈ J, b j = 0

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem canonSimple_linearIndependent [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) :
    LinearIndependent ℝ (fun b : F73.canonSimple cs (F73.fixer cs U) => (b : B →₀ ℝ)) := by
  classical
  obtain ⟨x, K, -, hcan⟩ := F73.canon_simple_conj cs U
  let σx := CoxeterSystem.geometricRepresentation cs x
  have hker : LinearMap.ker σx = ⊥ :=
    LinearMap.ker_eq_bot.mpr (F16.Glue.geometricRepresentation_apply_injective cs x)
  have hα : LinearIndependent ℝ (fun i : B => (simpleRoot i : B →₀ ℝ)) := by
    simpa [simpleRoot] using Finsupp.linearIndependent_single_one ℝ B
  have hK : LinearIndependent ℝ (fun k : K => (simpleRoot k.1 : B →₀ ℝ)) :=
    hα.comp Subtype.val Subtype.val_injective
  have himg : LinearIndependent ℝ (fun k : K => σx (simpleRoot k.1)) := hK.map' σx hker
  let S := F73.canonSimple cs (F73.fixer cs U)
  let φ : K → S := fun k =>
    ⟨σx (simpleRoot k.1), by
      change σx (simpleRoot k.1) ∈ F73.canonSimple cs (F73.fixer cs U)
      rw [hcan]
      exact ⟨simpleRoot k.1, ⟨k.1, k.2, rfl⟩, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro k₁ k₂ hk
      apply Subtype.ext
      exact Finsupp.single_left_injective (b := (1 : ℝ)) one_ne_zero
        (F16.Glue.geometricRepresentation_apply_injective cs x (congrArg Subtype.val hk))
    · intro b
      have hb : (b : B →₀ ℝ) ∈ (σx '' (simpleRoot '' K)) := by rw [← hcan]; exact b.2
      obtain ⟨a, ha, he⟩ := hb
      obtain ⟨i, hi, rfl⟩ := ha
      exact ⟨⟨i, hi⟩, Subtype.ext he⟩
  let e : K ≃ S := Equiv.ofBijective φ hbij
  have hcomp : (fun b : S => (b : B →₀ ℝ)) ∘ e = fun k => σx (simpleRoot k.1) := by
    ext k; rfl
  exact (linearIndependent_equiv' e hcomp).mp himg

theorem rootsIn_signed_comb [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) {β : B →₀ ℝ} (hβ : β ∈ F73.rootsIn cs (F73.fixer cs U)) :
    ∃ (D : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ), (↑D : Set (B →₀ ℝ)) ⊆ F73.canonSimple cs (F73.fixer cs U) ∧
      (∀ b ∈ D, 0 ≤ c b) ∧ (β = ∑ b ∈ D, c b • b ∨ β = -∑ b ∈ D, c b • b) := by
  classical
  obtain ⟨x, K, hfix, hcan⟩ := F73.canon_simple_conj cs U
  let σx := CoxeterSystem.geometricRepresentation cs x
  rw [hfix] at hβ
  have hγmem : CoxeterSystem.geometricRepresentation cs x⁻¹ β ∈
      F73.rootsIn cs (parabolic cs K) :=
    (F73.RootApi.mem_rootsIn_map_conj cs (parabolic cs K) x β).1 hβ
  set γ : B →₀ ℝ := CoxeterSystem.geometricRepresentation cs x⁻¹ β
  have hγroot : γ ∈ roots cs := ((F73.RootApi.mem_rootsIn_iff cs (parabolic cs K) γ).1 hγmem).1
  have hsupp : ∀ i, i ∉ K → γ i = 0 :=
    (F73.root_support_iff cs K γ hγroot).2 hγmem
  have hγsum : γ = ∑ i ∈ γ.support, γ i • simpleRoot i := by
    ext t
    have happly (E : Finset B) :
        (∑ i ∈ E, γ i • simpleRoot i) t = ∑ i ∈ E, (γ i • simpleRoot i) t := by
      induction E using Finset.induction_on with
      | empty => simp
      | insert i E hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]
    rw [happly]
    simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply]
    rw [Finset.sum_eq_single t]
    · simp
    · intro i _ hit
      simp [hit]
    · intro ht
      simp [show γ t = 0 by simpa [Finsupp.mem_support_iff] using ht]
  have hβeq : β = ∑ i ∈ γ.support, γ i • σx (simpleRoot i) := by
    have hback : σx γ = β := F16.Glue.geometricRepresentation_apply_inv_apply cs x β
    calc
      β = σx γ := hback.symm
      _ = σx (∑ i ∈ γ.support, γ i • simpleRoot i) := congrArg σx hγsum
      _ = ∑ i ∈ γ.support, σx (γ i • simpleRoot i) := by rw [map_sum]
      _ = ∑ i ∈ γ.support, γ i • σx (simpleRoot i) := by simp_rw [map_smul]
  have hmemK : ∀ i ∈ γ.support, i ∈ K := by
    intro i hi
    by_contra hk
    exact (Finsupp.mem_support_iff.mp hi) (hsupp i hk)
  let s := γ.support
  let f : B → B →₀ ℝ := fun i => σx (simpleRoot i)
  have hinj : Set.InjOn f (s : Set B) := by
    intro i _ j _ hij
    exact Finsupp.single_left_injective (b := (1 : ℝ)) one_ne_zero
      (F16.Glue.geometricRepresentation_apply_injective cs x hij)
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hγroot with hpos | hneg
  · let D := s.image f
    let c : (B →₀ ℝ) → ℝ := fun b =>
      if h : ∃ i ∈ s, f i = b then γ (Classical.choose h) else 0
    have hcval : ∀ i ∈ s, c (f i) = γ i := by
      intro i hi
      have hex : ∃ j ∈ s, f j = f i := ⟨i, hi, rfl⟩
      simp only [c, dite_eq_left hex]
      have hspec := Classical.choose_spec hex
      rw [hinj hspec.1 hi hspec.2]
    refine ⟨D, c, ?_, ?_, Or.inl ?_⟩
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_image] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      rw [hcan]
      exact ⟨simpleRoot i, ⟨i, hmemK i hi, rfl⟩, rfl⟩
    · intro b hb
      rw [Finset.mem_image] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      have hex : ∃ j ∈ s, f j = f i := ⟨i, hi, rfl⟩
      simp only [c, dite_eq_left hex]
      exact ((F73.RootApi.mem_positiveRoots_iff cs γ).1 hpos).2 _
    · rw [Finset.sum_image hinj, hβeq]
      refine Finset.sum_congr rfl fun i hi => by rw [hcval i hi]
  · let D := s.image f
    let c : (B →₀ ℝ) → ℝ := fun b =>
      if h : ∃ i ∈ s, f i = b then -γ (Classical.choose h) else 0
    have hcval : ∀ i ∈ s, c (f i) = -γ i := by
      intro i hi
      have hex : ∃ j ∈ s, f j = f i := ⟨i, hi, rfl⟩
      simp only [c, dite_eq_left hex]
      have hspec := Classical.choose_spec hex
      rw [hinj hspec.1 hi hspec.2]
    refine ⟨D, c, ?_, ?_, Or.inr ?_⟩
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_image] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      rw [hcan]
      exact ⟨simpleRoot i, ⟨i, hmemK i hi, rfl⟩, rfl⟩
    · intro b hb
      rw [Finset.mem_image] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      have hex : ∃ j ∈ s, f j = f i := ⟨i, hi, rfl⟩
      simp only [c, dite_eq_left hex]
      have hnn : 0 ≤ (-γ) (Classical.choose hex) :=
        ((F73.RootApi.mem_positiveRoots_iff cs (-γ)).1 hneg).2 _
      simpa using hnn
    · rw [Finset.sum_image hinj]
      have hrewrite : ∑ i ∈ s, c (f i) • f i = ∑ i ∈ s, (-γ i) • f i := by
        refine Finset.sum_congr rfl fun i hi => by rw [hcval i hi]
      rw [hrewrite, hβeq, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_smul, neg_neg]

theorem finrank_span_rootsIn [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (z : W) :
    Module.finrank ℝ (Submodule.span ℝ
        (F73.rootsIn cs (F73.fixer cs (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1))))) +
      Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1)) = Fintype.card B := by
  have hspan := (F73.fixer_rootspan cs z).2
  have horth := LinearMap.BilinForm.finrank_orthogonal
    (B := CoxeterMatrix.geometricForm M)
    (F73.RootApi.geometricForm_nondegenerate cs)
    (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1))
  have hle : Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1)) ≤
      Module.finrank ℝ (B →₀ ℝ) := Submodule.finrank_le _
  rw [hspan, horth, Nat.sub_add_cancel hle]
  simp

theorem canonVanish : CanonVanish := by
  classical
  intro B W _ _ M _ _ cs ω hω z z' J hle hωfix hdim hroot b hb hne j hj
  let σz := CoxeterSystem.geometricRepresentation cs z
  let σz' := CoxeterSystem.geometricRepresentation cs z'
  let U := LinearMap.ker (σz - 1)
  let U' := LinearMap.ker (σz' - 1)
  let P := F73.fixer cs U
  let Δ := F73.canonSimple cs P
  let D' : Set (B →₀ ℝ) := {a | a ∈ Δ ∧ ∃ t ∈ J, a t ≠ 0}
  have hpair (v : B →₀ ℝ) (i : B) : CoxeterMatrix.geometricForm M v (ω i) = v i := by
    have hv : v = ∑ k : B, v k • simpleRoot k := by
      ext t
      have happly (E : Finset B) :
          (∑ k ∈ E, v k • simpleRoot k) t = ∑ k ∈ E, (v k • simpleRoot k) t := by
        induction E using Finset.induction_on with
        | empty => simp
        | insert k E hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih]
      rw [happly Finset.univ]
      simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    have hL : CoxeterMatrix.geometricForm M v (ω i) =
        CoxeterMatrix.geometricForm M (∑ k : B, v k • simpleRoot k) (ω i) :=
      congrArg (fun w => CoxeterMatrix.geometricForm M w (ω i)) hv
    rw [hL, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, hω i]
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_univ]
  have hPP : F73.fixer cs U' ≤ F73.fixer cs U := by
    intro g hg x hx
    exact hg x (hle hx)
  have hΦ : F73.rootsIn cs (F73.fixer cs U') ⊆ F73.rootsIn cs P := by
    intro β hβ
    obtain ⟨hr, hp⟩ := (F73.RootApi.mem_rootsIn_iff cs _ β).1 hβ
    exact (F73.RootApi.mem_rootsIn_iff cs _ β).2 ⟨hr, hPP hp⟩
  have hzero (β : B →₀ ℝ) (hβ : β ∈ F73.rootsIn cs (F73.fixer cs U')) (t : B) (ht : t ∈ J) :
      β t = 0 := by
    have hr : β ∈ roots cs := ((F73.RootApi.mem_rootsIn_iff cs _ β).1 hβ).1
    have hp : rootRefl cs β ∈ F73.fixer cs U' := ((F73.RootApi.mem_rootsIn_iff cs _ β).1 hβ).2
    have horth := ((F73.fixer_conj_parabolic cs U').2 β hr).1 hp
    rw [← hpair β t]
    exact horth (ω t) (hωfix t ht)
  have hposcoef (a : B →₀ ℝ) (ha : a ∈ Δ) (t : B) : 0 ≤ a t := by
    have hpos : a ∈ positiveRoots cs := ((F73.RootApi.mem_canonSimple_iff cs P a).1 ha).2.1
    exact ((F73.RootApi.mem_positiveRoots_iff cs a).1 hpos).2 t
  have hspanle : Submodule.span ℝ (F73.rootsIn cs (F73.fixer cs U')) ≤ Submodule.span ℝ (Δ \ D') := by
    rw [Submodule.span_le]
    intro β hβ
    obtain ⟨D, c, hD, hc, hsign⟩ := rootsIn_signed_comb cs U (hΦ hβ)
    have hkill : ∀ a ∈ D, a ∈ D' → c a = 0 := by
      intro a ha ha'
      obtain ⟨t, ht, ht0⟩ := ha'.2
      have haΔ : a ∈ Δ := hD (Finset.mem_coe.mpr ha)
      have hgt : 0 < a t := lt_of_le_of_ne (hposcoef a haΔ t) (Ne.symm ht0)
      have hsum0 : ∑ x ∈ D, c x * x t = 0 := by
        have hβt : β t = 0 := hzero β hβ t ht
        have hcoord (E : Finset (B →₀ ℝ)) (d : (B →₀ ℝ) → ℝ) :
            (∑ x ∈ E, d x • x) t = ∑ x ∈ E, d x * x t := by
          induction E using Finset.induction_on with
          | empty => simp
          | insert a E ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih,
              Finsupp.smul_apply, smul_eq_mul]
        rcases hsign with h | h
        · rw [← hcoord, ← h, hβt]
        · rw [h, Finsupp.neg_apply, hcoord] at hβt
          exact neg_eq_zero.mp hβt
      have hnn : ∀ x ∈ D, 0 ≤ c x * x t := fun x hx =>
        mul_nonneg (hc x hx) (hposcoef x (hD (Finset.mem_coe.mpr hx)) t)
      exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum0 a ha)).resolve_right
        (ne_of_gt hgt)
    let E := D.filter (fun a => a ∉ D')
    have hsumE : ∑ a ∈ D, c a • a = ∑ a ∈ E, c a • a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a ha => ?_
      by_cases ha' : a ∉ D'
      · simp [ha']
      · have haD' : a ∈ D' := by simpa using ha'
        simp [ha', hkill a ha haD', zero_smul]
    have hEsub : ∀ a ∈ E, a ∈ Δ \ D' := by
      intro a haE
      obtain ⟨haD, haout⟩ := Finset.mem_filter.mp haE
      exact ⟨hD (Finset.mem_coe.mpr haD), haout⟩
    rcases hsign with h | h
    · rw [h, hsumE]
      exact Submodule.sum_mem _ fun a haE =>
        Submodule.smul_mem _ _ (Submodule.subset_span (hEsub a haE))
    · rw [h, hsumE]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun a haE =>
        Submodule.smul_mem _ _ (Submodule.subset_span (hEsub a haE)))
  have hΔroot : Δ ⊆ roots cs := fun a ha => ((F73.RootApi.mem_canonSimple_iff cs P a).1 ha).1.1
  have hfinΔ : Δ.Finite := (F73.RootApi.roots_finite cs).subset hΔroot
  have hcardΔ : Module.finrank ℝ (Submodule.span ℝ Δ) = Δ.ncard :=
    finrank_span_set_eq_ncard ((linearIndependent_subtype_iff (R := ℝ)).1
      (canonSimple_linearIndependent cs U))
  have hspanΦ : Submodule.span ℝ (F73.rootsIn cs P) = Submodule.span ℝ Δ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro β hβ
      obtain ⟨D, c, hD, _, hsign⟩ := rootsIn_signed_comb cs U hβ
      rcases hsign with h | h
      · rw [h]
        exact Submodule.sum_mem _ fun a ha =>
          Submodule.smul_mem _ _ (Submodule.subset_span (hD (Finset.mem_coe.mpr ha)))
      · rw [h]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun a ha =>
          Submodule.smul_mem _ _ (Submodule.subset_span (hD (Finset.mem_coe.mpr ha))))
    · exact Submodule.span_mono fun a ha => ((F73.RootApi.mem_canonSimple_iff cs P a).1 ha).1
  have hdimΔ : Δ.ncard + Module.finrank ℝ U = Fintype.card B := by
    have h := finrank_span_rootsIn cs z
    have hspan : Submodule.span ℝ (F73.rootsIn cs (F73.fixer cs
        (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1)))) =
        Submodule.span ℝ Δ := by simpa [σz, U, P] using hspanΦ
    rw [hspan, hcardΔ] at h
    simpa [σz, U] using h
  have hp' : Module.finrank ℝ (Submodule.span ℝ (F73.rootsIn cs (F73.fixer cs U'))) =
      Δ.ncard - J.card := by
    have hz' := finrank_span_rootsIn cs z'
    have hker : Module.finrank ℝ
        (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z' - 1)) = Module.finrank ℝ U' := by
      simp [σz', U']
    rw [hker, hdim] at hz'
    have hspan' : Module.finrank ℝ (Submodule.span ℝ (F73.rootsIn cs (F73.fixer cs U'))) =
        Module.finrank ℝ (Submodule.span ℝ (F73.rootsIn cs (F73.fixer cs
          (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z' - 1))))) := by
      simp [σz', U']
    rw [hspan']
    have hU : Module.finrank ℝ U =
        Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1)) := by
      simp [σz, U]
    omega
  have hDsub : D' ⊆ Δ := fun a ha => ha.1
  have hfinD : D'.Finite := hfinΔ.subset hDsub
  have hlefin : Module.finrank ℝ (Submodule.span ℝ (F73.rootsIn cs (F73.fixer cs U'))) ≤
      Δ.ncard - D'.ncard := by
    calc
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Δ \ D')) := Submodule.finrank_mono hspanle
      _ ≤ (Δ \ D').ncard := finrank_span_le_ncard _ (hfinΔ.subset Set.sdiff_subset)
      _ = Δ.ncard - D'.ncard := Set.ncard_sdiff hDsub hfinD
  have hdle : D'.ncard ≤ J.card := by
    have hdd : D'.ncard ≤ Δ.ncard := Set.ncard_le_ncard hDsub hfinΔ
    omega
  let A : Set (B →₀ ℝ) := simpleRoot '' (↑J : Set B)
  have hA : A ⊆ D' := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := ha
    refine ⟨F73.simple_mem_canonSimple cs P t (hroot t ht), t, ht, ?_⟩
    simp [F16.Glue.simpleRoot_apply_self]
  have hAcard : A.ncard = J.card := by
    have hinjS : Function.Injective (simpleRoot : B → B →₀ ℝ) := by
      intro i₁ i₂ hi
      exact Finsupp.single_left_injective (b := (1 : ℝ)) one_ne_zero (by simpa [simpleRoot] using hi)
    have hcard : (J.image (simpleRoot : B → B →₀ ℝ)).card = J.card :=
      Finset.card_image_of_injective J hinjS
    have hset : A = ((J.image (simpleRoot : B → B →₀ ℝ)) : Set (B →₀ ℝ)) := by
      ext a
      simp [A, Set.mem_image]
    have : Fintype ((J.image (simpleRoot : B → B →₀ ℝ)) : Set (B →₀ ℝ)) :=
      (J.image (simpleRoot : B → B →₀ ℝ)).finite_toSet.fintype
    rw [hset, Set.ncard_eq_toFinset_card', Finset.toFinset_coe]
    exact hcard
  have hAeq : A = D' := by
    have hge : D'.ncard ≤ A.ncard := by rw [hAcard]; exact hdle
    exact Set.eq_of_subset_of_ncard_le hA hge hfinD
  have hbnot : b ∉ D' := by
    intro hb'
    rw [← hAeq] at hb'
    obtain ⟨t, ht, rfl⟩ := hb'
    exact hne t ht rfl
  by_contra hnz
  exact hbnot ⟨hb, j, hj, hnz⟩

end Theorems

end HXT98
