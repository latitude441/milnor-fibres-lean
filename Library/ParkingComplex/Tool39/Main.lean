/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step73.Main
public import Library.ParkingComplex.Step73.MainOpt
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Trace bounds for a colour product on a component of a parabolic root system

HAND PROOF. Let U be a subspace, P its pointwise stabiliser, and C a component of the roots of P. Let t be the product of the simple reflections of
one colour Y outside a set I, and let t keep C. Let J0 be the set of the nodes of this product whose simple roots are in C, and let d be the product
of the reflections of J0 with t.
The canonical simple roots of P in C are a basis of the span of C (`canon_basis`). They are independent because one group element sends a set of
simple roots to the canonical simple roots of P, and by hypothesis their number is the dimension of the span of C. An element that keeps C and its
positive roots permutes them (`canon_perm`). This applies to d (`cancel_maps`). Removal of J0 changes the trace by 2|J0|, so the trace of t on the
span of C is the number of the canonical simple roots in C that d fixes, minus 2|J0| (`trace_fixed_count`).
The fixed canonical simple roots split into two classes: the simple roots of J0, and the others. Two different roots of one class are orthogonal
(`fixed_bipartition`). If s is the set of the first class, |s| = |J0|, and t' the second, then the trace is |t'| - |s|.
`trace_moved`: if d moves a canonical simple root of C, then the absolute value of the trace is at most 1. The diagram of C is a tree with at most one
vertex of degree 3, d acts on it as a nontrivial automorphism, and the hypothesis on fixed classes of tree automorphisms applies.
`trace_fixed_all`: if d fixes all of C, then the two classes are the two colour classes of the tree. The hypotheses on trees give: trace at most 2;
absolute value at most 1 if the diagram is a path; trace at most 0 if there is a branch vertex and it is not in J0, because three arms of length at
least 2 do not occur.
`nonreal_le`: if the trace of an involution t on a space is at most 2k + 1, then for each g that keeps the space, the dimension of its nonreal part is
at most twice the (-1)-index of t plus 2k. The trace is dim - 2 index, so the nonreal dimension is at most 2 index + 2k + 1, and it is even.

FIDELITY. This is a support file. It states no printed result of the paper. The dimension of the span, the tree property and the degree bounds of the
diagram, the counting facts on trees and the parity of the nonreal dimension are explicit hypotheses.
-/

namespace HXT39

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

noncomputable def nonrealOn (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  Module.finrank ℝ U - Module.finrank ℝ (LinearMap.ker (f * f - 1) ⊓ U : Submodule ℝ (B →₀ ℝ))

end Defs

section Defs2

variable {B : Type}

def formGraph (M : CoxeterMatrix B) : SimpleGraph (B →₀ ℝ) :=
  SimpleGraph.fromRel fun x y => F16.CoxeterMatrix.geometricForm M x y ≠ 0

end Defs2

section Core

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def gamma (cs : CoxeterSystem M W) (x : W) (i : B) : B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs x (simpleRoot i)

lemma simple_inj : Function.Injective (simpleRoot : B → B →₀ ℝ) := by
  classical
  intro i j h
  by_contra hij
  have hh := congrArg (fun v : B →₀ ℝ => v i) h
  simp [simpleRoot, hij] at hh

lemma gamma_inj (cs : CoxeterSystem M W) (x : W) : Function.Injective (gamma cs x) :=
  fun _ _ h => simple_inj (F16.Glue.geometricRepresentation_apply_injective cs x h)

lemma canon_image [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) : ∃ x : W, ∃ K : Set B,
      F73.fixer cs U = (parabolic cs K).map (MulAut.conj x).toMonoidHom ∧
      F73.canonSimple cs (F73.fixer cs U) = gamma cs x '' K := by
  obtain ⟨x, K, hP, hS⟩ := F73.canon_simple_conj cs U
  exact ⟨x, K, hP, by rw [hS, Set.image_image]; rfl⟩

lemma gamma_independent (cs : CoxeterSystem M W) (x : W) : LinearIndependent ℝ (gamma cs x) := by
  have h : LinearIndependent ℝ (simpleRoot : B → B →₀ ℝ) := Finsupp.linearIndependent_single_one (ι := B) (R := ℝ)
  exact h.map' (F16.CoxeterSystem.geometricRepresentation cs x)
    (LinearMap.ker_eq_bot.mpr (F16.Glue.geometricRepresentation_apply_injective cs x))

/-- (1) CANONICAL BASIS. -/
theorem canon_basis [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ))
    (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (hspan26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      Module.finrank ℝ (Submodule.span ℝ C) = (F73.canonSimple cs (F73.fixer cs U) ∩ C).ncard) :
    (F73.canonSimple cs (F73.fixer cs U) ∩ C).Finite ∧
      LinearIndependent ℝ ((↑) : (F73.canonSimple cs (F73.fixer cs U) ∩ C : Set (B →₀ ℝ)) → B →₀ ℝ) ∧
      Submodule.span ℝ (F73.canonSimple cs (F73.fixer cs U) ∩ C) = Submodule.span ℝ C := by
  classical
  obtain ⟨x, K, _, hS⟩ := canon_image cs U
  have hfin : (F73.canonSimple cs (F73.fixer cs U) ∩ C).Finite :=
    ((Set.toFinite K).image (gamma cs x)).subset (Set.inter_subset_left.trans hS.subset)
  letI := hfin.fintype
  have hind : LinearIndepOn ℝ id (F73.canonSimple cs (F73.fixer cs U) ∩ C) :=
    ((gamma_independent cs x).linearIndepOn K).id_image.mono (Set.inter_subset_left.trans hS.subset)
  refine ⟨hfin, hind, ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono Set.inter_subset_right)
  rw [finrank_span_set_eq_card hind, hspan26 U C hC, Set.ncard_eq_toFinset_card']

lemma component_comb_right (cs : CoxeterSystem M W) (P : Subgroup W)
    (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs P C)
    {v c e : B →₀ ℝ} (hv : v ∈ C) (hc : c ∈ C) (he : e ∈ F73.rootsIn cs P)
    {a b : ℝ} (hb : b ≠ 0) (h : v = a • c + b • e) : e ∈ C := by
  by_contra heC
  have hve : F16.CoxeterMatrix.geometricForm M v e = 0 :=
    by_contra fun hn => heC (hC.2.2.1 v hv e he hn)
  have hce : F16.CoxeterMatrix.geometricForm M c e = 0 :=
    by_contra fun hn => heC (hC.2.2.1 c hc e he hn)
  have hh := congrArg (fun w => F16.CoxeterMatrix.geometricForm M e w) h
  simp only [map_add, map_smul, smul_eq_mul] at hh
  rw [Glue.geometricForm_comm e v, hve, Glue.geometricForm_comm e c, hce,
    F73.RootApi.form_root_self cs he.1] at hh
  exact hb (by linarith)

lemma component_comb (cs : CoxeterSystem M W) (P : Subgroup W)
    (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs P C)
    {v c e : B →₀ ℝ} (hv : v ∈ C) (hc : c ∈ F73.rootsIn cs P) (he : e ∈ F73.rootsIn cs P)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : v = a • c + b • e) : c ∈ C ∧ e ∈ C := by
  have hor : c ∈ C ∨ e ∈ C := by
    by_contra hn
    push_neg at hn
    have hvc : F16.CoxeterMatrix.geometricForm M v c = 0 :=
      by_contra fun hh => hn.1 (hC.2.2.1 v hv c hc hh)
    have hve : F16.CoxeterMatrix.geometricForm M v e = 0 :=
      by_contra fun hh => hn.2 (hC.2.2.1 v hv e he hh)
    have hh := congrArg (fun w => F16.CoxeterMatrix.geometricForm M v w) h
    simp only [map_add, map_smul, smul_eq_mul] at hh
    rw [F73.RootApi.form_root_self cs (hC.2.1 hv).1, hvc, hve] at hh
    norm_num at hh
  rcases hor with hcC | heC
  · exact ⟨hcC, component_comb_right cs P C hC hv hcC he hb h⟩
  · exact ⟨component_comb_right cs P C hC hv heC hc ha (h.trans (add_comm _ _)), heC⟩

/-- (2) CANONICAL PERMUTATION. -/
theorem canon_perm [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (P : Subgroup W)
    (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs P C) (d : W)
    (hdC : ∀ β ∈ C, sig cs d β ∈ C) (hdpos : ∀ β ∈ C, β ∈ positiveRoots cs → sig cs d β ∈ positiveRoots cs)
    (b : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs P ∩ C) :
    sig cs d b ∈ F73.canonSimple cs P ∩ C := by
  classical
  let A := C ∩ positiveRoots cs
  have hfin : A.Finite := (F73.RootApi.roots_finite cs).subset (fun x hx => (hC.2.1 hx.1).1)
  letI := hfin.fintype
  let f : A → A := fun x => ⟨sig cs d x, hdC x x.property.1, hdpos x x.property.1 x.property.2⟩
  have hinj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (Glue.geometricRepresentation_apply_injective cs d (congrArg Subtype.val he))
  have hsurj := Finite.surjective_of_injective hinj
  have hpre : ∀ x ∈ A, ∃ y ∈ A, sig cs d y = x := by
    intro x hx
    obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
    exact ⟨y, y.property, congrArg Subtype.val hy⟩
  have hdbC := hdC b hb.2
  refine ⟨⟨hC.2.1 hdbC, hdpos b hb.2 hb.1.2.1, ?_⟩, hdbC⟩
  rintro ⟨c, e, hcP, heP, hcpos, hepos, hcne, hene, a, q, ha, hq, heq⟩
  have hce := component_comb cs P C hC hdbC hcP heP (ne_of_gt ha) (ne_of_gt hq) heq
  obtain ⟨c0, hc0, hcc⟩ := hpre c ⟨hce.1, hcpos⟩
  obtain ⟨e0, he0, hee⟩ := hpre e ⟨hce.2, hepos⟩
  apply hb.1.2.2
  refine ⟨c0, e0, hC.2.1 hc0.1, hC.2.1 he0.1, hc0.2, he0.2,
    fun h => hcne (hcc.symm.trans (congrArg (sig cs d) h)),
    fun h => hene (hee.symm.trans (congrArg (sig cs d) h)), a, q, ha, hq, ?_⟩
  apply Glue.geometricRepresentation_apply_injective cs d
  change sig cs d b = sig cs d (a • c0 + q • e0)
  rw [map_add, map_smul, map_smul, hcc, hee]
  exact heq

private theorem prodOn_union [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (J K : Finset B) (Y : Bool) (hJK : Disjoint J K) :
    prodOn cs χ (J ∪ K) Y = prodOn cs χ J Y * prodOn cs χ K Y := by
  classical
  have hc : Set.Pairwise (((J ∪ K).filter (fun i => χ.colour i = Y)) : Set B)
      (fun i j => Commute (cs.simple i) (cs.simple j)) := by
    intro i hi j hj hij
    exact χ.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  change ((J ∪ K).filter (fun i => χ.colour i = Y)).noncommProd cs.simple hc = _
  have he := Finset.noncommProd_congr (Finset.filter_union (fun i => χ.colour i = Y) J K)
    (fun i hi => rfl : ∀ i ∈ (J.filter (fun i => χ.colour i = Y)) ∪ (K.filter (fun i => χ.colour i = Y)), cs.simple i = cs.simple i) hc
  exact he.trans (Finset.noncommProd_union_of_disjoint
    (hJK.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)) cs.simple _)

private theorem prodOn_square [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (J : Finset B) (Y : Bool) : prodOn cs χ J Y * prodOn cs χ J Y = 1 := by
  classical
  let s := J.filter (fun i => χ.colour i = Y)
  have hc : Set.Pairwise (s : Set B) (fun i j => Commute (cs.simple i) (cs.simple j)) := by
    intro i hi j hj hij
    exact χ.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have h := Finset.noncommProd_mul_distrib cs.simple cs.simple hc hc hc
  apply h.symm.trans
  calc
    _ = s.noncommProd (fun _ : B => (1 : W)) (fun _ _ _ _ _ => Commute.refl 1) :=
      Finset.noncommProd_congr rfl (fun i hi => cs.simple_mul_simple_self i) _
    _ = 1 := (Finset.noncommProd_eq_pow_card s (fun _ : B => (1 : W)) _ 1 (fun _ _ => rfl)).trans (one_pow _)

/-- Colour-product cancellation: for `J0 ⊆ J`, `prodOn J0 Y * prodOn J Y = prodOn (J \ J0) Y`. -/
theorem prodOn_mul_prodOn [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J J0 : Finset B) (Y : Bool)
    (hJ0 : J0 ⊆ J) :
    prodOn cs χ J0 Y * prodOn cs χ J Y = prodOn cs χ (J \ J0) Y := by
  classical
  have hsplit : J = J0 ∪ (J \ J0) := (Finset.union_sdiff_of_subset hJ0).symm
  have hp : prodOn cs χ J Y = prodOn cs χ J0 Y * prodOn cs χ (J \ J0) Y := by
    conv_lhs => rw [hsplit]
    exact prodOn_union cs χ J0 (J \ J0) Y (Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi))
  rw [hp,← mul_assoc,prodOn_square,one_mul]

/-- (3) FIXED BIPARTITION. -/
theorem fixed_bipartition [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (Y : Bool) (I : Finset B) (P : Subgroup W) (C : Set (B →₀ ℝ)) (J0 : Finset B)
    (hCP : C ⊆ F73.rootsIn cs P)
    (hJ0 : ∀ j, j ∈ J0 ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C)
    (hCI : ∀ b ∈ C, ∀ i ∈ I, b i = 0)
    (hmulti : ∀ b ∈ F73.canonSimple cs P, b ∈ C → (∀ j ∈ J0, b ≠ simpleRoot j) → ∀ j ∈ J0, b j = 0)
    (hN34 : ∀ (J : Finset B) (Y' : Bool) (b1 b2 : B →₀ ℝ), b1 ∈ roots cs → b2 ∈ roots cs →
      (∀ i, i ∉ J → b1 i = 0) → (∀ i, i ∉ J → b2 i = 0) →
      sig cs (prodOn cs χ J Y') b1 = b1 → sig cs (prodOn cs χ J Y') b2 = b2 →
      (b1 = b2 ∨ b1 = -b2) ∨ F16.CoxeterMatrix.geometricForm M b1 b2 = 0)
    (b b' : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs P) (hb' : b' ∈ F73.canonSimple cs P) (hbC : b ∈ C)
    (hbC' : b' ∈ C)
    (hdb : sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b)
    (hdb' : sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b' = b')
    (hne : b ≠ b') (hcls : (∃ j ∈ J0, b = simpleRoot j) ↔ (∃ j ∈ J0, b' = simpleRoot j)) :
    F16.CoxeterMatrix.geometricForm M b b' = 0 := by
  classical
  by_cases hbj : ∃ j ∈ J0, b = simpleRoot j
  · obtain ⟨j,hj,rfl⟩ := hbj
    obtain ⟨k,hk,rfl⟩ := hcls.mp ⟨j,hj,rfl⟩
    have hjk : j ≠ k := by intro he; exact hne (congrArg simpleRoot he)
    exact Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hjk
      (((hJ0 j).mp hj).1.trans ((hJ0 k).mp hk).1.symm)
  · have hb'j : ¬ ∃ j ∈ J0, b' = simpleRoot j := mt hcls.mpr hbj
    have hzero := hmulti b hb hbC (fun j hj he => hbj ⟨j,hj,he⟩)
    have hzero' := hmulti b' hb' hbC' (fun j hj he => hb'j ⟨j,hj,he⟩)
    have hsub : J0 ⊆ Finset.univ \ I := by
      intro j hj
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,((hJ0 j).mp hj).2.1⟩
    have hsupport : ∀ i, i ∉ (Finset.univ \ I) \ J0 → b i = 0 := by
      intro i hi
      by_cases hiI : i ∈ I
      · exact hCI b hbC i hiI
      · by_cases hiJ : i ∈ J0
        · exact hzero i hiJ
        · exact (hi (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hiI⟩,hiJ⟩)).elim
    have hsupport' : ∀ i, i ∉ (Finset.univ \ I) \ J0 → b' i = 0 := by
      intro i hi
      by_cases hiI : i ∈ I
      · exact hCI b' hbC' i hiI
      · by_cases hiJ : i ∈ J0
        · exact hzero' i hiJ
        · exact (hi (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hiI⟩,hiJ⟩)).elim
    have hfix := hdb
    have hfix' := hdb'
    rw [prodOn_mul_prodOn cs χ _ _ Y hsub] at hfix hfix'
    rcases hN34 _ Y b b' (hCP hbC).1 (hCP hbC').1 hsupport hsupport' hfix hfix' with (he | he) | he
    · exact (hne he).elim
    · have hz : b = 0 := by
        ext i
        have hbi : 0 ≤ b i := hb.2.1.2 i
        have hb'i : 0 ≤ b' i := hb'.2.1.2 i
        have hi := congrArg (fun x : B →₀ ℝ => x i) he
        change b i = -b' i at hi
        simp only [Finsupp.zero_apply]
        linarith
      exact (Glue.root_ne_zero cs (hCP hbC).1 hz).elim
    · exact he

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

lemma prodOn_neg [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (J : Finset B) (Y : Bool) (j : B) (hj : j ∈ J) (hY : χ.colour j = Y) :
    sig cs (prodOn cs χ J Y) (simpleRoot j) = -simpleRoot j := by
  classical
  let K := J.filter fun i => χ.colour i = Y
  have hjK : j ∈ K := Finset.mem_filter.mpr ⟨hj, hY⟩
  have hf : prodOn cs χ K Y = prodOn cs χ J Y := by simp [K, prodOn, Finset.filter_filter]
  have h := colour_product_formula cs χ K Y (fun i hi => (Finset.mem_filter.mp hi).2) (simpleRoot j)
  rw [hf] at h
  have hs : ∑ i ∈ K, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) • simpleRoot i =
      (2 : ℝ) • simpleRoot j := by
    rw [Finset.sum_eq_single j]
    · rw [Glue.geometricForm_simpleRoot_self, mul_one]
    · intro i hi hij
      rw [Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij
        ((Finset.mem_filter.mp hi).2.trans hY.symm), mul_zero, zero_smul]
    · exact fun hn => (hn hjK).elim
  rw [hs] at h
  simpa only [two_smul, sub_add_eq_sub_sub, sub_self, zero_sub] using h

lemma component_neg (cs : CoxeterSystem M W) (P : Subgroup W) (C : Set (B →₀ ℝ))
    (hC : F73.IsRootComponent cs P C) {b : B →₀ ℝ} (hb : b ∈ C) : -b ∈ C := by
  have hbP := hC.2.1 hb
  apply hC.2.2.1 b hb (-b)
  · exact ⟨(Glue.neg_mem_roots_iff cs b).mpr hbP.1, by
      rw [F73.RootApi.rootRefl_neg cs hbP.1]; exact hbP.2⟩
  · rw [map_neg, F73.RootApi.form_root_self cs hbP.1]
    norm_num

lemma component_simple (cs : CoxeterSystem M W) (P : Subgroup W) (C : Set (B →₀ ℝ))
    (hC : F73.IsRootComponent cs P C) (j : B) (hj : simpleRoot j ∈ C)
    (b : B →₀ ℝ) (hb : b ∈ C) : sig cs (cs.simple j) b ∈ C := by
  have hs : cs.simple j ∈ P := by
    rw [← F73.RootApi.rootRefl_simpleRoot cs j]
    exact (hC.2.1 hj).2
  have hbP := hC.2.1 hb
  have hp : sig cs (cs.simple j) b ∈ F73.rootsIn cs P :=
    ⟨Glue.geometricRepresentation_mem_roots cs _ hbP.1, by
      rw [← F73.RootApi.rootRefl_conj cs hbP.1]
      exact P.mul_mem (P.mul_mem hs hbP.2) (P.inv_mem hs)⟩
  by_cases hz : CoxeterMatrix.geometricForm M (simpleRoot j) b = 0
  · simpa only [sig, Glue.geometricRepresentation_simple_apply, hz, mul_zero, zero_smul, sub_zero] using hb
  · apply hC.2.2.1 (simpleRoot j) hj _ hp
    change CoxeterMatrix.geometricForm M (simpleRoot j)
      (F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) b) ≠ 0
    rw [Glue.geometricRepresentation_simple_apply, map_sub, map_smul,
      Glue.geometricForm_simpleRoot_self, smul_eq_mul, mul_one]
    intro he
    exact hz (by linarith)

lemma component_maps_of_pos (cs : CoxeterSystem M W) (P : Subgroup W) (C : Set (B →₀ ℝ))
    (hC : F73.IsRootComponent cs P C) (d : W)
    (hpos : ∀ b ∈ C, b ∈ positiveRoots cs → sig cs d b ∈ C) : ∀ b ∈ C, sig cs d b ∈ C := by
  intro b hb
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs (hC.2.1 hb).1 with hp | hn
  · exact hpos b hb hp
  · have h := component_neg cs P C hC (hpos (-b) (component_neg cs P C hC hb) hn)
    simpa only [map_neg, neg_neg] using h

lemma maps_span (f : Module.End ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    (hC : ∀ x ∈ C, f x ∈ C) : ∀ x ∈ Submodule.span ℝ C, f x ∈ Submodule.span ℝ C := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (hC x hx)
  | zero => simpa only [map_zero] using (Submodule.zero_mem (Submodule.span ℝ C))
  | add x y hx hy ihx ihy => simpa only [map_add] using Submodule.add_mem _ ihx ihy
  | smul a x hx ih => simpa only [map_smul] using Submodule.smul_mem _ a ih

lemma cancel_maps [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (Y : Bool) (I : Finset B) (P : Subgroup W) (C : Set (B →₀ ℝ)) (J0 : Finset B)
    (hC : F73.IsRootComponent cs P C)
    (hJ0 : ∀ j, j ∈ J0 ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C)
    (hCt : ∀ β ∈ C, sig cs (prodOn cs χ (Finset.univ \ I) Y) β ∈ C)
    (hpos20 : ∀ (J : Finset B) (Y : Bool) (C : Set (B →₀ ℝ)) (J0 : Finset B)
      (hJ0 : ∀ j, j ∈ J0 ↔ j ∈ J ∧ χ.colour j = Y ∧ simpleRoot j ∈ C)
      (hCt : ∀ β ∈ C, sig cs (prodOn cs χ J Y) β ∈ C)
      (hCs : ∀ j ∈ J0, ∀ β ∈ C, sig cs (cs.simple j) β ∈ C)
      (β : B →₀ ℝ) (hβC : β ∈ C) (hβ : β ∈ positiveRoots cs),
      sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ C ∧
        sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ positiveRoots cs) :
    (∀ b ∈ C, sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b ∈ C) ∧
    (∀ b ∈ C, b ∈ positiveRoots cs →
      sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b ∈ positiveRoots cs) := by
  have hJ : ∀ j, j ∈ J0 ↔ j ∈ Finset.univ \ I ∧ χ.colour j = Y ∧ simpleRoot j ∈ C := by
    intro j
    rw [hJ0]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hp := hpos20 (Finset.univ \ I) Y C J0 hJ hCt
    (fun j hj b hb => component_simple cs P C hC j ((hJ0 j).mp hj).2.2 b hb)
  exact ⟨component_maps_of_pos cs P C hC _ (fun b hb hbp => (hp b hb hbp).1),
    fun b hb hbp => (hp b hb hbp).2⟩

/-- (4) TRACE COUNT. -/
theorem trace_fixed_count [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (Y : Bool) (I : Finset B) (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (J0 : Finset B)
    (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (hJ0 : ∀ j, j ∈ J0 ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C)
    (hCt : ∀ β ∈ C, sig cs (prodOn cs χ (Finset.univ \ I) Y) β ∈ C)
    (hspan26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      Module.finrank ℝ (Submodule.span ℝ C) = (F73.canonSimple cs (F73.fixer cs U) ∩ C).ncard)
    (hcancel : ∀ (w : W) (J0 : Finset B) (Y : Bool) (U : Submodule ℝ (B →₀ ℝ)),
      (∀ j ∈ J0, χ.colour j = Y) → (∀ j ∈ J0, simpleRoot j ∈ U) →
      (∀ j ∈ J0, sig cs w (simpleRoot j) = -simpleRoot j) → (∀ x ∈ U, sig cs w x ∈ U) →
      trOn (sig cs w) U = trOn (sig cs (prodOn cs χ J0 Y * w)) U - 2 * (J0.card : ℝ) ∧
        indOn (sig cs w) U = J0.card + indOn (sig cs (prodOn cs χ J0 Y * w)) U)
    (hpos20 : ∀ (J : Finset B) (Y : Bool) (C : Set (B →₀ ℝ)) (J0 : Finset B)
      (hJ0 : ∀ j, j ∈ J0 ↔ j ∈ J ∧ χ.colour j = Y ∧ simpleRoot j ∈ C)
      (hCt : ∀ β ∈ C, sig cs (prodOn cs χ J Y) β ∈ C)
      (hCs : ∀ j ∈ J0, ∀ β ∈ C, sig cs (cs.simple j) β ∈ C)
      (β : B →₀ ℝ) (hβC : β ∈ C) (hβ : β ∈ positiveRoots cs),
      sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ C ∧
        sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ positiveRoots cs)
    (htrace38 : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (U : Submodule ℝ V) (S : Set V)
      (hS : S.Finite) (hli : LinearIndependent ℝ ((↑) : S → V)) (hspan : Submodule.span ℝ S = U)
      (f : Module.End ℝ V) (hfS : Set.MapsTo f S S) (hU : ∀ x ∈ U, f x ∈ U),
      LinearMap.trace ℝ U (f.restrict hU) = ((S ∩ {x | f x = x}).ncard : ℝ)) :
    trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) =
      ((F73.canonSimple cs (F73.fixer cs U) ∩ C ∩
          {b | sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b}).ncard : ℝ) -
        2 * (J0.card : ℝ) := by
  classical
  obtain ⟨hmap, hpos⟩ := cancel_maps cs χ Y I (F73.fixer cs U) C J0 hC hJ0 hCt hpos20
  have hmaps := maps_span _ C hmap
  have hcancel' := (hcancel (prodOn cs χ (Finset.univ \ I) Y) J0 Y (Submodule.span ℝ C)
    (fun j hj => ((hJ0 j).mp hj).1)
    (fun j hj => Submodule.subset_span ((hJ0 j).mp hj).2.2)
    (fun j hj => prodOn_neg cs χ _ Y j (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, ((hJ0 j).mp hj).2.1⟩) ((hJ0 j).mp hj).1)
    (maps_span _ C hCt)).1
  rw [hcancel', trOn, dif_pos hmaps]
  obtain ⟨hfin, hli, hspan⟩ := canon_basis cs U C hC hspan26
  rw [htrace38 _ _ hfin hli hspan _
    (fun b hb => canon_perm cs _ C hC _ hmap hpos b hb) hmaps]

lemma form_adj_iff (v w : B →₀ ℝ) :
    (formGraph M).Adj v w ↔ v ≠ w ∧ F16.CoxeterMatrix.geometricForm M v w ≠ 0 := by
  simp only [formGraph, SimpleGraph.fromRel_adj]
  rw [Glue.geometricForm_comm w v]
  tauto

lemma filter_card_val (A : Set (B →₀ ℝ)) [Fintype A] (p : (B →₀ ℝ) → Prop)
    [DecidablePred (fun b : A => p b)] :
    (Finset.univ.filter fun b : A => p b).card = (A ∩ {b | p b}).ncard := by
  classical
  have he : Subtype.val '' ((Finset.univ.filter fun b : A => p b) : Set A) = A ∩ {b | p b} := by
    ext b
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c.property, (Finset.mem_filter.mp hc).2⟩
    · intro hb
      exact ⟨⟨b, hb.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2⟩, rfl⟩
  rw [← he, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

lemma induced_degree (A : Set (B →₀ ℝ)) [Fintype A] [DecidableRel ((formGraph M).induce A).Adj]
    (b : A) : ((formGraph M).induce A).degree b =
      {c | c ∈ A ∧ c ≠ (b : B →₀ ℝ) ∧ CoxeterMatrix.geometricForm M b c ≠ 0}.ncard := by
  classical
  let G := (formGraph M).induce A
  have he : G.neighborFinset b = Finset.univ.filter fun c : A =>
      (c : B →₀ ℝ) ≠ b ∧ CoxeterMatrix.geometricForm M b c ≠ 0 := by
    ext c
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    change (formGraph M).Adj (b : B →₀ ℝ) c ↔ _
    rw [form_adj_iff, ne_comm]
  rw [← G.card_neighborFinset_eq_degree b, he]
  exact filter_card_val A (fun c => c ≠ (b : B →₀ ℝ) ∧ CoxeterMatrix.geometricForm M b c ≠ 0)

lemma diagram_degrees [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (U : Submodule ℝ (B →₀ ℝ))
    (C : Set (B →₀ ℝ)) [Fintype (F73.canonSimple cs (F73.fixer cs U) ∩ C : Set (B →₀ ℝ))]
    [DecidableRel ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).Adj]
    (hdeg26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (b : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs (F73.fixer cs U)),
      {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∧ c ≠ b ∧ CoxeterMatrix.geometricForm M b c ≠ 0}.ncard ≤ 3) :
    (∀ b, ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).degree b ≤ 3) ∧
    (∀ b b', 3 ≤ ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).degree b →
      3 ≤ ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).degree b' → b = b') := by
  classical
  obtain ⟨x, K, _, hS⟩ := canon_image cs U
  have hfin : (F73.canonSimple cs (F73.fixer cs U)).Finite := by
    rw [hS]
    exact (Set.toFinite K).image _
  have hle (b : (F73.canonSimple cs (F73.fixer cs U) ∩ C : Set (B →₀ ℝ))) :
      ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).degree b ≤
      {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∧ c ≠ (b : B →₀ ℝ) ∧
        CoxeterMatrix.geometricForm M b c ≠ 0}.ncard := by
    rw [induced_degree]
    exact Set.ncard_le_ncard (fun c hc => ⟨hc.1.1, hc.2⟩) (hfin.subset (fun c hc => hc.1))
  refine ⟨fun b => (hle b).trans (hdeg26 U b b.property.1), ?_⟩
  intro b b' hb hb'
  exact Subtype.ext (F73.para_one_branch cs hirr U b b' b.property.1 b'.property.1
    (hb.trans (hle b)) (hb'.trans (hle b')))

lemma root_partition [DecidableEq B] (A : Set (B →₀ ℝ)) [Fintype A]
    (f : Module.End ℝ (B →₀ ℝ)) (J : Finset B)
    (hJ : ∀ j ∈ J, simpleRoot j ∈ A) (hfix : ∀ j ∈ J, f (simpleRoot j) = simpleRoot j)
    (horth : ∀ (b b' : A), f b = b → f b' = b' → (b : B →₀ ℝ) ≠ b' →
      ((∃ j ∈ J, (b : B →₀ ℝ) = simpleRoot j) ↔ (∃ j ∈ J, (b' : B →₀ ℝ) = simpleRoot j)) →
      CoxeterMatrix.geometricForm M b b' = 0) :
    ∃ s t : Finset A,
      (∀ b, b ∈ s ↔ ∃ j ∈ J, (b : B →₀ ℝ) = simpleRoot j) ∧
      (∀ b, b ∈ t ↔ f b = b ∧ ¬ ∃ j ∈ J, (b : B →₀ ℝ) = simpleRoot j) ∧
      s.card = J.card ∧ (A ∩ {b | f b = b}).ncard = s.card + t.card ∧ Disjoint s t ∧
      (∀ x ∈ s, ∀ y ∈ s, ¬ ((formGraph M).induce A).Adj x y) ∧
      (∀ x ∈ t, ∀ y ∈ t, ¬ ((formGraph M).induce A).Adj x y) ∧
      (∀ b : A, f b = b ↔ b ∈ s ∨ b ∈ t) := by
  classical
  let p (b : A) := ∃ j ∈ J, (b : B →₀ ℝ) = simpleRoot j
  let s := Finset.univ.filter p
  let t := Finset.univ.filter fun b : A => f b = b ∧ ¬ p b
  have hs (b : A) : b ∈ s ↔ p b := by simp [s]
  have ht (b : A) : b ∈ t ↔ f b = b ∧ ¬ p b := by simp [t]
  have hsf (b : A) (hb : b ∈ s) : f b = b := by
    obtain ⟨j, hj, he⟩ := (hs b).mp hb
    rw [he]
    exact hfix j hj
  have hdis : Disjoint s t := Finset.disjoint_left.mpr (fun b hb hc => ((ht b).mp hc).2 ((hs b).mp hb))
  have hst (b : A) : f b = b ↔ b ∈ s ∨ b ∈ t := by
    rw [hs, ht]
    constructor
    · intro hf
      exact (em (p b)).elim Or.inl (fun hn => Or.inr ⟨hf, hn⟩)
    · exact fun h => h.elim (fun hp => hsf b ((hs b).mpr hp)) And.left
  refine ⟨s, t, hs, ht, ?_, ?_, hdis, ?_, ?_, hst⟩
  · apply Finset.card_bij (fun b hb => Classical.choose ((hs b).mp hb))
    · intro b hb
      exact (Classical.choose_spec ((hs b).mp hb)).1
    · intro b hb c hc he
      apply Subtype.ext
      exact (Classical.choose_spec ((hs b).mp hb)).2.trans
        ((congrArg simpleRoot he).trans (Classical.choose_spec ((hs c).mp hc)).2.symm)
    · intro j hj
      let b : A := ⟨simpleRoot j, hJ j hj⟩
      have hb : b ∈ s := (hs b).mpr ⟨j, hj, rfl⟩
      refine ⟨b, hb, ?_⟩
      exact simple_inj (Classical.choose_spec ((hs b).mp hb)).2.symm
  · have hu : s ∪ t = Finset.univ.filter fun b : A => f b = b := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ← hst]
    calc
      _ = (Finset.univ.filter fun b : A => f b = b).card := (filter_card_val A (fun b => f b = b)).symm
      _ = _ := by rw [← hu, Finset.card_union_of_disjoint hdis]
  · intro x hx y hy hxy
    have hh := (form_adj_iff _ _).mp hxy
    exact hh.2 (horth x y (hsf x hx) (hsf y hy) hh.1
      ⟨fun _ => (hs y).mp hy, fun _ => (hs x).mp hx⟩)
  · intro x hx y hy hxy
    have hh := (form_adj_iff _ _).mp hxy
    exact hh.2 (horth x y ((ht x).mp hx).1 ((ht y).mp hy).1 hh.1
      ⟨fun h => (((ht x).mp hx).2 h).elim, fun h => (((ht y).mp hy).2 h).elim⟩)

lemma parts_bipartite {V : Type} [DecidableEq V] (G : SimpleGraph V) (s t : Finset V)
    (hdis : Disjoint s t) (hcover : ∀ v, v ∈ s ∨ v ∈ t)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) (ht : ∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y) :
    G.IsBipartiteWith (s : Set V) (t : Set V) := by
  refine ⟨Finset.disjoint_coe.mpr hdis, ?_⟩
  intro x y hxy
  rcases hcover x with hx | hx <;> rcases hcover y with hy | hy
  · exact (hs x hx y hy hxy).elim
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · exact (ht x hx y hy hxy).elim

/-- (5) MOVED COMPONENT. -/
theorem trace_moved [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (Y : Bool) (I : Finset B) (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    (J0 : Finset B)
    (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (hJ0 : ∀ j, j ∈ J0 ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C)
    (hCt : ∀ β ∈ C, sig cs (prodOn cs χ (Finset.univ \ I) Y) β ∈ C)
    (hCI : ∀ b ∈ C, ∀ i ∈ I, b i = 0)
    (hmulti : ∀ b ∈ F73.canonSimple cs (F73.fixer cs U), b ∈ C → (∀ j ∈ J0, b ≠ simpleRoot j) →
      ∀ j ∈ J0, b j = 0)
    (hN34 : ∀ (J : Finset B) (Y' : Bool) (b1 b2 : B →₀ ℝ), b1 ∈ roots cs → b2 ∈ roots cs →
      (∀ i, i ∉ J → b1 i = 0) → (∀ i, i ∉ J → b2 i = 0) →
      sig cs (prodOn cs χ J Y') b1 = b1 → sig cs (prodOn cs χ J Y') b2 = b2 →
      (b1 = b2 ∨ b1 = -b2) ∨ F16.CoxeterMatrix.geometricForm M b1 b2 = 0)
    (hspan26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      Module.finrank ℝ (Submodule.span ℝ C) = (F73.canonSimple cs (F73.fixer cs U) ∩ C).ncard)
    (htree26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).IsTree)
    (hdeg26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (b : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs (F73.fixer cs U)),
      {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∧ c ≠ b ∧ F16.CoxeterMatrix.geometricForm M b c ≠ 0}.ncard ≤ 3)
    (hcancel : ∀ (w : W) (J0 : Finset B) (Y : Bool) (U : Submodule ℝ (B →₀ ℝ)),
      (∀ j ∈ J0, χ.colour j = Y) → (∀ j ∈ J0, simpleRoot j ∈ U) →
      (∀ j ∈ J0, sig cs w (simpleRoot j) = -simpleRoot j) → (∀ x ∈ U, sig cs w x ∈ U) →
      trOn (sig cs w) U = trOn (sig cs (prodOn cs χ J0 Y * w)) U - 2 * (J0.card : ℝ) ∧
        indOn (sig cs w) U = J0.card + indOn (sig cs (prodOn cs χ J0 Y * w)) U)
    (hpos20 : ∀ (J : Finset B) (Y : Bool) (C : Set (B →₀ ℝ)) (J0 : Finset B)
      (hJ0 : ∀ j, j ∈ J0 ↔ j ∈ J ∧ χ.colour j = Y ∧ simpleRoot j ∈ C)
      (hCt : ∀ β ∈ C, sig cs (prodOn cs χ J Y) β ∈ C)
      (hCs : ∀ j ∈ J0, ∀ β ∈ C, sig cs (cs.simple j) β ∈ C)
      (β : B →₀ ℝ) (hβC : β ∈ C) (hβ : β ∈ positiveRoots cs),
      sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ C ∧
        sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ positiveRoots cs)
    (hfix20 : ∀ (J : Finset B) (Y : Bool) (J0 : Finset B) (hJ0 : ∀ j ∈ J0, j ∈ J ∧ χ.colour j = Y) (j : B)
      (hj : j ∈ J0), sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) (simpleRoot j) = simpleRoot j)
    (htrace38 : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (U : Submodule ℝ V) (S : Set V)
      (hS : S.Finite) (hli : LinearIndependent ℝ ((↑) : S → V)) (hspan : Submodule.span ℝ S = U)
      (f : Module.End ℝ V) (hfS : Set.MapsTo f S S) (hU : ∀ x ∈ U, f x ∈ U),
      LinearMap.trace ℝ U (f.restrict hU) = ((S ∩ {x | f x = x}).ncard : ℝ))
    (hcls38 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (c : V) (hc : G.degree c ≤ 3) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2)
      (φ : G ≃g G) (hφ : ∃ v, φ v ≠ v) (s t : Finset V) (hst : ∀ v, φ v = v ↔ v ∈ s ∨ v ∈ t)
      (hdisj : Disjoint s t) (hs : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) (ht : ∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y),
      |(t.card : ℤ) - s.card| ≤ 1)
    (hmove : ∃ b ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
      sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b ≠ b) :
    |trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C)| ≤ 1 := by
  classical
  let A := F73.canonSimple cs (F73.fixer cs U) ∩ C
  let d := prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y
  have hfin := (canon_basis cs U C hC hspan26).1
  letI : Fintype A := hfin.fintype
  let G := (formGraph M).induce A
  obtain ⟨hmap, hpos⟩ := cancel_maps cs χ Y I (F73.fixer cs U) C J0 hC hJ0 hCt hpos20
  let f : A → A := fun b => ⟨sig cs d b, canon_perm cs _ C hC d hmap hpos b b.property⟩
  have hfi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (Glue.geometricRepresentation_apply_injective cs d (congrArg Subtype.val he))
  let φ : G ≃g G :=
    { toEquiv := Equiv.ofBijective f ⟨hfi, Finite.surjective_of_injective hfi⟩
      map_rel_iff' := by
        intro b b'
        change (formGraph M).Adj (sig cs d b) (sig cs d b') ↔ (formGraph M).Adj (b : B →₀ ℝ) b'
        rw [form_adj_iff, form_adj_iff, Glue.geometricForm_geometricRepresentation,
          (Glue.geometricRepresentation_apply_injective cs d).ne_iff] }
  have hφ : ∃ b, φ b ≠ b := by
    obtain ⟨b, hb, hne⟩ := hmove
    exact ⟨⟨b, hb⟩, fun he => hne (congrArg Subtype.val he)⟩
  have hJ : ∀ j ∈ J0, simpleRoot j ∈ A := by
    intro j hj
    have hc := ((hJ0 j).mp hj).2.2
    exact ⟨F73.simple_mem_canonSimple cs _ j (hC.2.1 hc), hc⟩
  have hfix : ∀ j ∈ J0, sig cs d (simpleRoot j) = simpleRoot j :=
    hfix20 _ Y J0 (fun j hj => ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((hJ0 j).mp hj).2.1⟩,
      ((hJ0 j).mp hj).1⟩)
  obtain ⟨s, t, hs, ht, hsc, hct, hdis, hsi, hti, hst⟩ := root_partition A (sig cs d) J0 hJ hfix
    (fun b b' hdb hdb' hne hcls => fixed_bipartition cs χ Y I _ C J0 hC.2.1 hJ0 hCI hmulti hN34
      b b' b.property.1 b'.property.1 b.property.2 b'.property.2 hdb hdb' hne hcls)
  obtain ⟨hdeg, hone⟩ := diagram_degrees cs hirr U C hdeg26
  have hcentre : ∃ c : A, G.degree c ≤ 3 ∧ ∀ v, v ≠ c → G.degree v ≤ 2 := by
    by_cases hb : ∃ c : A, 3 ≤ G.degree c
    · obtain ⟨c, hc⟩ := hb
      refine ⟨c, hdeg c, ?_⟩
      intro v hv
      by_contra hn
      have hv3 : 3 ≤ G.degree v := by omega
      exact hv (hone v c hv3 hc)
    · obtain ⟨c, _⟩ := hφ
      refine ⟨c, hdeg c, ?_⟩
      intro v hv
      have hn : ¬ 3 ≤ G.degree v := fun hh => hb ⟨v, hh⟩
      omega
  obtain ⟨c, hc, hdc⟩ := hcentre
  have hz := hcls38 G (htree26 U C hC) c hc hdc φ hφ s t
    (fun b => (show φ b = b ↔ sig cs d b = b from
      ⟨fun he => congrArg Subtype.val he, fun he => by apply Subtype.ext; exact he⟩).trans (hst b))
    hdis hsi hti
  have htrace := trace_fixed_count cs χ Y I U C J0 hC hJ0 hCt hspan26 hcancel hpos20 htrace38
  change trOn _ _ = ((A ∩ {b | sig cs d b = b}).ncard : ℝ) - 2 * (J0.card : ℝ) at htrace
  rw [hct, Nat.cast_add, ← hsc] at htrace
  have hr : |(t.card : ℝ) - s.card| ≤ 1 := by exact_mod_cast hz
  rw [htrace]
  rw [show (s.card : ℝ) + t.card - 2 * s.card = (t.card : ℝ) - s.card by ring]
  exact hr

lemma trOn_span_fixed [Fintype B] (f : Module.End ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    (hf : ∀ b ∈ C, f b = b) : trOn f (Submodule.span ℝ C) = (Module.finrank ℝ (Submodule.span ℝ C) : ℝ) := by
  classical
  letI : Module.Free ℝ (Submodule.span ℝ C) := Module.Free.of_divisionRing ℝ (Submodule.span ℝ C)
  have hker : Submodule.span ℝ C ≤ LinearMap.ker (f - 1) := by
    apply Submodule.span_le.mpr
    intro b hb
    apply LinearMap.mem_ker.mpr
    change f b - b = 0
    exact sub_eq_zero.mpr (hf b hb)
  have hfix : ∀ x ∈ Submodule.span ℝ C, f x = x := fun x hx => sub_eq_zero.mp (LinearMap.mem_ker.mp (hker hx))
  have hkeep : ∀ x ∈ Submodule.span ℝ C, f x ∈ Submodule.span ℝ C := fun x hx => (hfix x hx).symm ▸ hx
  have hrest : f.restrict hkeep = 1 := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (hfix x x.property)
  rw [trOn, dif_pos hkeep, hrest]
  exact LinearMap.trace_one ℝ (Submodule.span ℝ C)

/-- (6) FIXED COMPONENT. -/
theorem trace_fixed_all [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (Y : Bool) (I : Finset B) (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    (J0 : Finset B)
    (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (hJ0 : ∀ j, j ∈ J0 ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C)
    (hCt : ∀ β ∈ C, sig cs (prodOn cs χ (Finset.univ \ I) Y) β ∈ C)
    (hCI : ∀ b ∈ C, ∀ i ∈ I, b i = 0)
    (hmulti : ∀ b ∈ F73.canonSimple cs (F73.fixer cs U), b ∈ C → (∀ j ∈ J0, b ≠ simpleRoot j) →
      ∀ j ∈ J0, b j = 0)
    (hN34 : ∀ (J : Finset B) (Y' : Bool) (b1 b2 : B →₀ ℝ), b1 ∈ roots cs → b2 ∈ roots cs →
      (∀ i, i ∉ J → b1 i = 0) → (∀ i, i ∉ J → b2 i = 0) →
      sig cs (prodOn cs χ J Y') b1 = b1 → sig cs (prodOn cs χ J Y') b2 = b2 →
      (b1 = b2 ∨ b1 = -b2) ∨ F16.CoxeterMatrix.geometricForm M b1 b2 = 0)
    (hspan26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      Module.finrank ℝ (Submodule.span ℝ C) = (F73.canonSimple cs (F73.fixer cs U) ∩ C).ncard)
    (htree26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).IsTree)
    (hdeg26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (b : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs (F73.fixer cs U)),
      {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∧ c ≠ b ∧ F16.CoxeterMatrix.geometricForm M b c ≠ 0}.ncard ≤ 3)
    (hno222 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (f : Fin 7 → B →₀ ℝ) (hf : Function.Injective f)
      (hfS : ∀ k, f k ∈ F73.canonSimple cs (F73.fixer cs U)),
      ¬ ((formGraph M).Adj (f 0) (f 1) ∧ (formGraph M).Adj (f 1) (f 2) ∧ (formGraph M).Adj (f 0) (f 3) ∧
        (formGraph M).Adj (f 3) (f 4) ∧ (formGraph M).Adj (f 0) (f 5) ∧ (formGraph M).Adj (f 5) (f 6)))
    (hcancel : ∀ (w : W) (J0 : Finset B) (Y : Bool) (U : Submodule ℝ (B →₀ ℝ)),
      (∀ j ∈ J0, χ.colour j = Y) → (∀ j ∈ J0, simpleRoot j ∈ U) →
      (∀ j ∈ J0, sig cs w (simpleRoot j) = -simpleRoot j) → (∀ x ∈ U, sig cs w x ∈ U) →
      trOn (sig cs w) U = trOn (sig cs (prodOn cs χ J0 Y * w)) U - 2 * (J0.card : ℝ) ∧
        indOn (sig cs w) U = J0.card + indOn (sig cs (prodOn cs χ J0 Y * w)) U)
    (hpath24 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
      (hdeg : ∀ v, G.degree v ≤ 2),
      |(t.card : ℤ) - s.card| ≤ 1)
    (htwo24 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
      (c : V) (hc : G.degree c = 3) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2),
      (t.card : ℤ) - s.card ≤ 2 ∧
        ((t.card : ℤ) - s.card = 2 ↔ c ∈ s ∧ ∀ v, G.degree v = 1 → v ∈ t))
    (hcentre24 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
      (c : V) (hc : G.degree c = 3) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2) (hct : c ∈ t)
      (h222 : ∀ f : Fin 7 → V, Function.Injective f →
        ¬ (G.Adj (f 0) (f 1) ∧ G.Adj (f 1) (f 2) ∧ G.Adj (f 0) (f 3) ∧ G.Adj (f 3) (f 4) ∧
          G.Adj (f 0) (f 5) ∧ G.Adj (f 5) (f 6))),
      (t.card : ℤ) - s.card ≤ 0)
    (hall : ∀ b ∈ C, sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b) :
    trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) ≤ 2 ∧
      ((∀ b ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
          {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b ∧
            F16.CoxeterMatrix.geometricForm M b c ≠ 0}.ncard ≤ 2) →
        |trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C)| ≤ 1) ∧
      (∀ b0 ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
        3 ≤ {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b0 ∧
            F16.CoxeterMatrix.geometricForm M b0 c ≠ 0}.ncard →
        (∀ j ∈ J0, b0 ≠ simpleRoot j) →
        trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) ≤ 0) := by
  classical
  let A := F73.canonSimple cs (F73.fixer cs U) ∩ C
  let d := prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y
  have hfin := (canon_basis cs U C hC hspan26).1
  letI : Fintype A := hfin.fintype
  let G := (formGraph M).induce A
  have hJ : ∀ j ∈ J0, simpleRoot j ∈ A := by
    intro j hj
    have hc := ((hJ0 j).mp hj).2.2
    exact ⟨F73.simple_mem_canonSimple cs _ j (hC.2.1 hc), hc⟩
  obtain ⟨s, t, hs, ht, hsc, hct, hdis, hsi, hti, hst⟩ := root_partition A (sig cs d) J0 hJ
    (fun j hj => hall _ ((hJ0 j).mp hj).2.2)
    (fun b b' hdb hdb' hne hcls => fixed_bipartition cs χ Y I _ C J0 hC.2.1 hJ0 hCI hmulti hN34
      b b' b.property.1 b'.property.1 b.property.2 b'.property.2 hdb hdb' hne hcls)
  have hcover : ∀ b : A, b ∈ s ∨ b ∈ t := fun b => (hst b).mp (hall b b.property.2)
  have hB := parts_bipartite G s t hdis hcover hsi hti
  have hu : s ∪ t = Finset.univ := by
    ext b
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact hcover b
  have hset : A ∩ {b | sig cs d b = b} = A := by
    apply Set.inter_eq_left.mpr
    exact fun b hb => hall b hb.2
  rw [hset] at hct
  have htrace := (hcancel (prodOn cs χ (Finset.univ \ I) Y) J0 Y (Submodule.span ℝ C)
    (fun j hj => ((hJ0 j).mp hj).1)
    (fun j hj => Submodule.subset_span ((hJ0 j).mp hj).2.2)
    (fun j hj => prodOn_neg cs χ _ Y j (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, ((hJ0 j).mp hj).2.1⟩) ((hJ0 j).mp hj).1)
    (maps_span _ C hCt)).1
  rw [trOn_span_fixed _ C hall, hspan26 U C hC] at htrace
  change trOn _ _ = (A.ncard : ℝ) - 2 * (J0.card : ℝ) at htrace
  rw [hct, Nat.cast_add, ← hsc] at htrace
  have he : trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) =
      (t.card : ℝ) - s.card := by rw [htrace]; ring
  obtain ⟨hdeg, hone⟩ := diagram_degrees cs hirr U C hdeg26
  have hother (c : A) (hc : G.degree c = 3) : ∀ v, v ≠ c → G.degree v ≤ 2 := by
    intro v hv
    by_contra hn
    have hv3 : 3 ≤ G.degree v := by omega
    have hc3 : 3 ≤ G.degree c := by omega
    exact hv (hone v c hv3 hc3)
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    by_cases hb : ∃ c : A, G.degree c = 3
    · obtain ⟨c, hc⟩ := hb
      have h := (htwo24 G (htree26 U C hC) s t hB hu c hc (hother c hc)).1
      exact_mod_cast h
    · have hd2 : ∀ v : A, G.degree v ≤ 2 := by
        intro v
        have hn : G.degree v ≠ 3 := fun hv => hb ⟨v, hv⟩
        have hv : G.degree v ≤ 3 := hdeg v
        omega
      have h := hpath24 G (htree26 U C hC) s t hB hu hd2
      have hr : |(t.card : ℝ) - s.card| ≤ 1 := by exact_mod_cast h
      exact (le_abs_self _).trans (hr.trans (by norm_num))
  · intro hpath
    rw [he]
    have hd2 : ∀ v : A, G.degree v ≤ 2 := by
      intro v
      rw [induced_degree]
      exact hpath v v.property
    exact_mod_cast hpath24 G (htree26 U C hC) s t hB hu hd2
  · intro b0 hb0 hb3 hbnot
    let c : A := ⟨b0, hb0⟩
    have hc : G.degree c = 3 := by
      have hh : 3 ≤ G.degree c := by rw [induced_degree]; exact hb3
      have hu : G.degree c ≤ 3 := hdeg c
      omega
    have hct' : c ∈ t := (ht c).mpr ⟨hall b0 hb0.2, by
      rintro ⟨j, hj, heq⟩
      exact hbnot j hj heq⟩
    have h222 : ∀ f : Fin 7 → A, Function.Injective f →
        ¬ (G.Adj (f 0) (f 1) ∧ G.Adj (f 1) (f 2) ∧ G.Adj (f 0) (f 3) ∧ G.Adj (f 3) (f 4) ∧
          G.Adj (f 0) (f 5) ∧ G.Adj (f 5) (f 6)) := by
      intro f hf
      exact hno222 U (fun i => (f i : B →₀ ℝ)) (Subtype.val_injective.comp hf) (fun i => (f i).property.1)
    have h := hcentre24 G (htree26 U C hC) s t hB hu c hc (hother c hc) hct' h222
    rw [he]
    exact_mod_cast h

/-- (7) NONREAL BOUND. -/
theorem nonreal_le [Fintype B] [Finite W] (cs : CoxeterSystem M W) (t g : W) (U : Submodule ℝ (B →₀ ℝ)) (k : ℕ)
    (ht : t * t = 1) (hUt : ∀ x ∈ U, sig cs t x ∈ U) (hUg : ∀ x ∈ U, sig cs g x ∈ U)
    (htr : trOn (sig cs t) U ≤ 2 * (k : ℝ) + 1)
    (heven38 : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Bf : LinearMap.BilinForm ℝ V) (hcomm : ∀ x y, Bf x y = Bf y x) (hpos : ∀ x, x ≠ 0 → 0 < Bf x x)
      (g : Module.End ℝ V) (hg : ∀ x y, Bf (g x) (g y) = Bf x y) (U : Submodule ℝ V)
      (hU : ∀ x ∈ U, g x ∈ U),
      Even (Module.finrank ℝ U - Module.finrank ℝ (LinearMap.ker (g * g - 1) ⊓ U : Submodule ℝ V)))
    (hinv19 : ∀ (t : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1) (U : Submodule ℝ (B →₀ ℝ))
      (hU : ∀ x ∈ U, t x ∈ U),
      trOn t U = (Module.finrank ℝ U : ℝ) - 2 * (indOn t U : ℝ)) :
    nonrealOn (sig cs g) U ≤ 2 * indOn (sig cs t) U + 2 * k := by
  have hts : sig cs t * sig cs t = 1 := by
    change (F16.CoxeterSystem.geometricRepresentation cs t) * _ = _
    rw [← map_mul, ht, map_one]
  have hi := hinv19 (sig cs t) hts U hUt
  have he : Even (nonrealOn (sig cs g) U) := heven38
    (F16.CoxeterMatrix.geometricForm M) (fun x y => Glue.geometricForm_comm x y)
    (Glue.geometricForm_pos cs) (sig cs g) (Glue.geometricForm_geometricRepresentation cs g) U hUg
  have hn : Module.finrank ℝ U ≤ 2 * indOn (sig cs t) U + 2 * k + 1 := by
    have hr : (Module.finrank ℝ U : ℝ) ≤ 2 * (indOn (sig cs t) U : ℝ) + 2 * (k : ℝ) + 1 := by
      linarith
    exact_mod_cast hr
  have hb : nonrealOn (sig cs g) U ≤ Module.finrank ℝ U := Nat.sub_le _ _
  obtain ⟨n, hn'⟩ := he
  omega

end Core

end HXT39
