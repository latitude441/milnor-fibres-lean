/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Basic

@[expose] public section

/-!
# Products of one colour, canonical diagrams and trees

HAND PROOF. The file proves the inputs for the trace estimates of this folder. (1) Products of commuting reflections of one colour: what they fix,
what they keep, and that such a product sends each positive root other than its own simple roots to a positive root. (2) `n34`: two roots with support
in `J` that are fixed by the product of one colour over `J` are equal up to sign or orthogonal. If they are not orthogonal, the union `K` of their
supports is connected. For connected `K` the longest element of `W_K` is the alternating product of the two colour products. So one colour product is
conjugate to the longest element `w_0`, or to `w_0` times a colour product (`conj_n34`). No root is fixed by `w_0`, so the conjugated roots are, up to
sign, simple roots of one colour (`fa_n34`); these are equal or orthogonal. (3) The canonical simple roots in a component `C` of the stabiliser of a
subspace are a basis of the span of `C` and form a tree; each has at most `3` neighbours, and the tree does not contain a branch node with three arms
of length `2`. These facts pass from the Coxeter graph through one conjugating element. (4) `three21`: in a graph with labels `3` and a node `c` with
three neighbours, three pairwise orthogonal positive roots of a certain kind at a node `j` can exist only if `j` has the colour of `c`. Each of them
has the coordinate `1` on one branch of the graph at a neighbour of `j` and `0` elsewhere (`root_comp_t21`, with an identity for the norm in a
forest), so `j` has three neighbours if the colours differ, and `j = c`. (5) For a tree with two classes of vertices, counting of degrees gives that
the class sizes differ by at most `1` if all degrees are at most `2`, and by at most `2`, or `0`, in the cases with one node of degree `3`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Ext

set_option linter.unusedVariables false

section Gap

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Induction along `prodOn`: a property of `W` closed under products, true at `1` and at every simple reflection
`s_i`, `i ∈ K` of colour `Y`, holds at `prodOn cs χ K Y`. -/
theorem prodOn_induction_ext (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) (Y : Bool)
    (p : W → Prop) (hom : ∀ a b, p a → p b → p (a * b)) (unit : p 1)
    (base : ∀ i ∈ K, χ.colour i = Y → p (cs.simple i)) : p (prodOn cs χ K Y) := by
  unfold prodOn
  exact Finset.noncommProd_induction _ _ _ p hom unit
    (fun i hi => base i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)

/-- `prodOn cs χ K Y` fixes a vector fixed by each of its factors. -/
theorem prodOn_fix_ext (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) (Y : Bool)
    (v : B →₀ ℝ) (hv : ∀ i ∈ K, χ.colour i = Y →
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v = v) :
    F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ K Y) v = v := by
  refine prodOn_induction_ext cs χ K Y (fun g => F16.CoxeterSystem.geometricRepresentation cs g v = v)
    ?_ ?_ hv
  · intro a b ha hb
    have ha' : F16.CoxeterSystem.geometricRepresentation cs a v = v := ha
    have hb' : F16.CoxeterSystem.geometricRepresentation cs b v = v := hb
    show F16.CoxeterSystem.geometricRepresentation cs (a * b) v = v
    rw [F16.Glue.geometricRepresentation_mul_apply, hb', ha']
  · exact F16.Glue.geometricRepresentation_one_apply cs v

/-- `prodOn cs χ K Y` maps a set into itself when each of its factors does. -/
theorem prodOn_mapsTo_ext (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) (Y : Bool)
    (C : Set (B →₀ ℝ)) (hC : ∀ i ∈ K, χ.colour i = Y → ∀ β ∈ C,
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ C) :
    ∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ K Y) β ∈ C := by
  refine prodOn_induction_ext cs χ K Y
    (fun g => ∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation cs g β ∈ C) ?_ ?_ hC
  · intro a b ha hb β hβ
    have hb' := hb β hβ
    have ha' := ha _ hb'
    rw [F16.Glue.geometricRepresentation_mul_apply]
    exact ha'
  · intro β hβ
    rw [F16.Glue.geometricRepresentation_one_apply]
    exact hβ

/-- `prodOn cs χ K Y` (a product of commuting reflections in pairwise orthogonal simple roots) keeps every positive root
other than its own simple roots `α_k` (`k ∈ K` of colour `Y`) positive, and never maps it to one of them. -/
theorem prodOn_pos_ext (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) (Y : Bool) :
    ∀ γ ∈ positiveRoots cs, (∀ k ∈ K, χ.colour k = Y → γ ≠ simpleRoot k) →
      F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ K Y) γ ∈ positiveRoots cs ∧
        ∀ k ∈ K, χ.colour k = Y →
          F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ K Y) γ ≠ simpleRoot k := by
  refine prodOn_induction_ext cs χ K Y (fun g => ∀ γ ∈ positiveRoots cs,
      (∀ k ∈ K, χ.colour k = Y → γ ≠ simpleRoot k) →
      F16.CoxeterSystem.geometricRepresentation cs g γ ∈ positiveRoots cs ∧
        ∀ k ∈ K, χ.colour k = Y → F16.CoxeterSystem.geometricRepresentation cs g γ ≠ simpleRoot k)
    ?_ ?_ ?_
  · intro a b ha hb γ hγ hγK
    obtain ⟨h1, h2⟩ := hb γ hγ hγK
    obtain ⟨h3, h4⟩ := ha _ h1 h2
    rw [F16.Glue.geometricRepresentation_mul_apply]
    exact ⟨h3, h4⟩
  · intro γ hγ hγK
    rw [F16.Glue.geometricRepresentation_one_apply]
    exact ⟨hγ, hγK⟩
  · intro i hiK hiY γ hγ hγK
    refine ⟨F73.RootApi.simple_apply_mem_positiveRoots cs hγ i (hγK i hiK hiY), ?_⟩
    intro k hkK hkY hk
    have hγ' : γ = F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot k) := by
      rw [← hk, ← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
        F16.Glue.geometricRepresentation_one_apply]
    by_cases hki : k = i
    · rw [hki, F16.Glue.geometricRepresentation_simple_simpleRoot] at hγ'
      have h0 := hγ.2 i
      rw [hγ', Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self] at h0
      norm_num at h0
    · rw [F16.Glue.geometricRepresentation_simple_apply,
        F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hki) (hiY.trans hkY.symm),
        mul_zero, zero_smul, sub_zero] at hγ'
      exact hγK k hkK hkY hγ'

/-- Adjacent images `σ(x) α_a ~ σ(x) α_b` in `formGraph M` come from an edge `a ~ b` of the Coxeter graph. -/
theorem adj_of_formAdj_ext (cs : CoxeterSystem M W) (x : W) (a b : B)
    (h : (formGraph M).Adj (F16.CoxeterSystem.geometricRepresentation cs x (simpleRoot a))
      (F16.CoxeterSystem.geometricRepresentation cs x (simpleRoot b))) : (coxeterGraph M).Adj a b := by
  simp only [formGraph, SimpleGraph.fromRel_adj, F16.Glue.geometricForm_geometricRepresentation] at h
  obtain ⟨hne, hB⟩ := h
  have hab : a ≠ b := fun hab => hne (by rw [hab])
  have hB' : F16.CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot b) ≠ 0 := by
    rcases hB with hB | hB
    · exact hB
    · rwa [F16.Glue.geometricForm_comm] at hB
  simp only [F16.coxeterGraph, SimpleGraph.fromRel_adj]
  exact ⟨hab, Or.inl (fun h2 => hB' ((F73.RootApi.form_simpleRoot_eq_zero_iff a b hab).2 h2))⟩

/-- Orthogonality of two sets extends to their spans (bilinearity of the form). -/
theorem form_span_orth_ext (X Y : Set (B →₀ ℝ))
    (h : ∀ a ∈ X, ∀ b ∈ Y, F16.CoxeterMatrix.geometricForm M a b = 0) :
    ∀ u ∈ Submodule.span ℝ X, ∀ v ∈ Submodule.span ℝ Y, F16.CoxeterMatrix.geometricForm M u v = 0 := by
  intro u hu v hv
  have h1 : ∀ a ∈ X, F16.CoxeterMatrix.geometricForm M v a = 0 := by
    intro a ha
    have hle : Submodule.span ℝ Y ≤ LinearMap.ker (F16.CoxeterMatrix.geometricForm M a) :=
      Submodule.span_le.mpr (fun b hb => LinearMap.mem_ker.mpr (h a ha b hb))
    rw [F16.Glue.geometricForm_comm]
    exact LinearMap.mem_ker.mp (hle hv)
  have hle : Submodule.span ℝ X ≤ LinearMap.ker (F16.CoxeterMatrix.geometricForm M v) :=
    Submodule.span_le.mpr (fun a ha => LinearMap.mem_ker.mpr (h1 a ha))
  rw [F16.Glue.geometricForm_comm]
  exact LinearMap.mem_ker.mp (hle hu)

/-- Every root of a root component `C` of `fixer cs U` lies in the span of the canonical simple roots in `C`
(the roots of `fixer cs U = x W_K x⁻¹` lie in the span of `σ(x) α_k`, `k ∈ K`; the part outside `C` is orthogonal to
`C`, hence to itself, hence `0` by positive definiteness). -/
theorem comp_span_ext [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (x : W) (K : Set B) (hP : F73.fixer cs U = (F16.parabolic cs K).map (MulAut.conj x).toMonoidHom)
    (hS : F73.canonSimple cs (F73.fixer cs U) = HXT39.gamma cs x '' K) :
    ∀ β ∈ C, β ∈ Submodule.span ℝ (F73.canonSimple cs (F73.fixer cs U) ∩ C) := by
  have hroot : ∀ β ∈ F73.rootsIn cs (F73.fixer cs U),
      β ∈ Submodule.span ℝ (F73.canonSimple cs (F73.fixer cs U)) := by
    intro β hβ
    rw [hP, F73.RootApi.mem_rootsIn_map_conj] at hβ
    have hsupp := (F73.root_support_iff cs K _ hβ.1).mpr hβ
    have hspan := (F73.RootApi.mem_span_simpleRoot_iff K _).mpr hsupp
    have h2 := Submodule.apply_mem_span_image_of_mem_span
      (F16.CoxeterSystem.geometricRepresentation cs x) hspan
    rw [F16.Glue.geometricRepresentation_apply_inv_apply, Set.image_image] at h2
    rw [hS]
    exact h2
  have horth : ∀ a ∈ C, ∀ b ∈ F73.canonSimple cs (F73.fixer cs U) \ C,
      F16.CoxeterMatrix.geometricForm M a b = 0 := by
    intro a ha b hb
    by_contra hne
    exact hb.2 (hC.2.2.1 a ha b hb.1.1 hne)
  intro β hβ
  have hβs : β ∈ Submodule.span ℝ (F73.canonSimple cs (F73.fixer cs U) ∩ C) ⊔
      Submodule.span ℝ (F73.canonSimple cs (F73.fixer cs U) \ C) := by
    rw [← Submodule.span_union, Set.inter_union_sdiff]
    exact hroot β (hC.2.1 hβ)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hβs
  have hzz : F16.CoxeterMatrix.geometricForm M z z = 0 := by
    have h1 := form_span_orth_ext C _ horth β (Submodule.subset_span hβ) z hz
    have h2 := form_span_orth_ext C _ horth y (Submodule.span_mono Set.inter_subset_right hy) z hz
    have hzeq : β - y = z := by
      rw [← hyz]
      abel
    calc F16.CoxeterMatrix.geometricForm M z z = F16.CoxeterMatrix.geometricForm M (β - y) z := by
          rw [hzeq]
      _ = F16.CoxeterMatrix.geometricForm M β z - F16.CoxeterMatrix.geometricForm M y z := by
          rw [map_sub, LinearMap.sub_apply]
      _ = 0 := by rw [h1, h2, sub_zero]
  have hz0 : z = 0 := by
    by_contra hne
    have := F16.Glue.geometricForm_pos cs z hne
    linarith
  rw [← hyz, hz0, add_zero]
  exact hy

/-- The canonical diagram on a set `S` of images `σ(x) α_k` is acyclic (it embeds in the Coxeter graph). -/
theorem induce_acyclic_ext [Finite W] (cs : CoxeterSystem M W) (x : W) (S : Set (B →₀ ℝ))
    (hSg : ∀ s ∈ S, ∃ k, HXT39.gamma cs x k = s) : ((formGraph M).induce S).IsAcyclic := by
  have hk : ∀ s : S, ∃ k : B, HXT39.gamma cs x k = s.1 := fun s => hSg s.1 s.2
  choose g hg using hk
  let f : (formGraph M).induce S →g coxeterGraph M :=
    ⟨g, fun {a b} hab => by
      apply adj_of_formAdj_ext cs x (g a) (g b)
      show (formGraph M).Adj (HXT39.gamma cs x (g a)) (HXT39.gamma cs x (g b))
      rw [hg a, hg b]
      exact hab⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hab' : g a = g b := hab
    apply Subtype.ext
    rw [← hg a, ← hg b, hab']
  exact SimpleGraph.IsAcyclic.comap f hinj (F16.Glue.coxeterGraph_isAcyclic cs)

theorem induce_connected_ext [Fintype B] [Finite W] (cs : CoxeterSystem M W) (P : Subgroup W)
    (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs P C) (x : W) (S : Set (B →₀ ℝ))
    (hSC : ∀ s ∈ S, s ∈ C) (hSg : ∀ s ∈ S, ∃ k, HXT39.gamma cs x k = s)
    (hspan : ∀ γ ∈ C, γ ∈ Submodule.span ℝ S) :
    ((formGraph M).induce S).Connected := by
  classical
  have hsupp : ∀ γ ∈ C, ∀ i, HXT39.gamma cs x i ∉ S →
      F16.CoxeterSystem.geometricRepresentation cs x⁻¹ γ i = 0 := by
    intro γ hγ
    have h1 : γ ∈ Submodule.span ℝ (HXT39.gamma cs x '' {i | HXT39.gamma cs x i ∈ S}) := by
      refine Submodule.span_mono ?_ (hspan γ hγ)
      intro s hs
      obtain ⟨k, hk⟩ := hSg s hs
      refine ⟨k, ?_, hk⟩
      show HXT39.gamma cs x k ∈ S
      rw [hk]
      exact hs
    have h2 := Submodule.apply_mem_span_image_of_mem_span
      (F16.CoxeterSystem.geometricRepresentation cs x⁻¹) h1
    rw [Set.image_image] at h2
    have h3 : (fun i => F16.CoxeterSystem.geometricRepresentation cs x⁻¹ (HXT39.gamma cs x i)) =
        simpleRoot :=
      funext (fun i => F16.Glue.geometricRepresentation_inv_apply_apply cs x (simpleRoot i))
    rw [h3] at h2
    exact (F73.RootApi.mem_span_simpleRoot_iff _ _).mp h2
  obtain ⟨β0, hβ0⟩ := hC.1
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h := hspan β0 hβ0
    rw [hne, Submodule.span_empty, Submodule.mem_bot] at h
    exact F16.Glue.root_ne_zero cs (hC.2.1 hβ0).1 h
  obtain ⟨s0v, hs0⟩ := hSne
  obtain ⟨k0, hk0⟩ := hSg s0v hs0
  have hk0S : HXT39.gamma cs x k0 ∈ S := by
    rw [hk0]
    exact hs0
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨HXT39.gamma cs x k0, hk0S⟩, ?_⟩
  by_contra hnot
  push_neg at hnot
  obtain ⟨v, hv⟩ := hnot
  obtain ⟨K1, hK1⟩ : ∃ K1 : Set B, ∀ k, k ∈ K1 ↔ ∃ h : HXT39.gamma cs x k ∈ S,
      ((formGraph M).induce S).Reachable ⟨HXT39.gamma cs x k0, hk0S⟩ ⟨HXT39.gamma cs x k, h⟩ :=
    ⟨{k | ∃ h : HXT39.gamma cs x k ∈ S,
      ((formGraph M).induce S).Reachable ⟨HXT39.gamma cs x k0, hk0S⟩ ⟨HXT39.gamma cs x k, h⟩},
      fun k => Iff.rfl⟩
  have hB1 : ∀ k1 ∈ K1, ∀ k2, HXT39.gamma cs x k2 ∈ S → k2 ∉ K1 → ¬ (coxeterGraph M).Adj k1 k2 := by
    intro k1 hk1 k2 hk2S hk2 hadj
    obtain ⟨h1, hr⟩ := (hK1 k1).mp hk1
    apply hk2
    refine (hK1 k2).mpr ⟨hk2S, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
    show (formGraph M).Adj (HXT39.gamma cs x k1) (HXT39.gamma cs x k2)
    have hne : k1 ≠ k2 := hadj.ne
    have hM : M k1 k2 ≠ 2 := by
      have h' := hadj
      simp only [F16.coxeterGraph, SimpleGraph.fromRel_adj] at h'
      rcases h'.2 with h | h
      · exact h
      · rwa [M.symmetric] at h
    have hB : F16.CoxeterMatrix.geometricForm M (simpleRoot k1) (simpleRoot k2) ≠ 0 :=
      fun h0 => hM ((F73.RootApi.form_simpleRoot_eq_zero_iff k1 k2 hne).mp h0)
    simp only [formGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => hne (HXT39.gamma_inj cs x h), Or.inl ?_⟩
    show F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs x (simpleRoot k1))
      (F16.CoxeterSystem.geometricRepresentation cs x (simpleRoot k2)) ≠ 0
    rw [F16.Glue.geometricForm_geometricRepresentation]
    exact hB
  have hB3 : ∀ γ ∈ C, (∀ i, i ∉ K1 → F16.CoxeterSystem.geometricRepresentation cs x⁻¹ γ i = 0) ∨
      (∀ i, i ∈ K1 → F16.CoxeterSystem.geometricRepresentation cs x⁻¹ γ i = 0) := by
    intro γ hγ
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨i2, hi2, hρ2⟩, ⟨i1, hi1, hρ1⟩⟩ := hcon
    have hρ : F16.CoxeterSystem.geometricRepresentation cs x⁻¹ γ ∈ roots cs :=
      F16.Glue.geometricRepresentation_mem_roots cs x⁻¹ (hC.2.1 hγ).1
    obtain ⟨p⟩ := (F73.root_support_connected cs _ hρ).preconnected ⟨i1, hρ1⟩ ⟨i2, hρ2⟩
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {w | w.1 ∈ K1} hi1 hi2
    have hsnd : HXT39.gamma cs x d.snd.1 ∈ S := by
      by_contra hns
      exact d.snd.2 (hsupp γ hγ d.snd.1 hns)
    exact hB1 d.fst.1 hd1 d.snd.1 hsnd hd2 d.adj
  have hD1 : {β | β ∈ C ∧ ∀ i, i ∉ K1 → F16.CoxeterSystem.geometricRepresentation cs x⁻¹ β i = 0} = C := by
    apply hC.2.2.2
    · intro β hβ
      exact hβ.1
    · refine ⟨HXT39.gamma cs x k0, hSC _ hk0S, fun i hi => ?_⟩
      show F16.CoxeterSystem.geometricRepresentation cs x⁻¹
        (F16.CoxeterSystem.geometricRepresentation cs x (simpleRoot k0)) i = 0
      rw [F16.Glue.geometricRepresentation_inv_apply_apply]
      have hik : i ≠ k0 := fun h =>
        hi (by rw [h]; exact (hK1 k0).mpr ⟨hk0S, SimpleGraph.Reachable.refl _⟩)
      rw [simpleRoot, Finsupp.single_apply, if_neg (Ne.symm hik)]
    · rintro β ⟨hβC, hβK1⟩ γ hγ hB
      refine ⟨hγ, ?_⟩
      rcases hB3 γ hγ with h | h
      · exact h
      · exfalso
        apply hB
        rw [← F16.Glue.geometricForm_geometricRepresentation cs x⁻¹ β γ]
        refine form_span_orth_ext (simpleRoot '' K1)
          (simpleRoot '' {i | HXT39.gamma cs x i ∈ S ∧ i ∉ K1}) ?_ _
          ((F73.RootApi.mem_span_simpleRoot_iff _ _).mpr hβK1) _
          ((F73.RootApi.mem_span_simpleRoot_iff _ _).mpr ?_)
        · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun hij => hj.2 (by rw [← hij]; exact hi)
          refine (F73.RootApi.form_simpleRoot_eq_zero_iff i j hij).mpr ?_
          by_contra hM
          refine hB1 i hi j hj.1 hj.2 ?_
          simp only [F16.coxeterGraph, SimpleGraph.fromRel_adj]
          exact ⟨hij, Or.inl hM⟩
        · intro i hi
          by_cases hiK1 : i ∈ K1
          · exact h i hiK1
          · exact hsupp γ hγ i (fun hS' => hi ⟨hS', hiK1⟩)
  obtain ⟨kv, hkv⟩ := hSg v.1 v.2
  have hkvK1 : kv ∉ K1 := by
    intro hk
    obtain ⟨h, hr⟩ := (hK1 kv).mp hk
    apply hv
    have he : (⟨HXT39.gamma cs x kv, h⟩ : ↥S) = v := Subtype.ext hkv
    rw [← he]
    exact hr
  have hvD : v.1 ∈ {β | β ∈ C ∧ ∀ i, i ∉ K1 → F16.CoxeterSystem.geometricRepresentation cs x⁻¹ β i = 0} := by
    rw [hD1]
    exact hSC _ v.2
  have h0 := hvD.2 kv hkvK1
  rw [← hkv] at h0
  change F16.CoxeterSystem.geometricRepresentation cs x⁻¹
    (F16.CoxeterSystem.geometricRepresentation cs x (simpleRoot kv)) kv = 0 at h0
  rw [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.simpleRoot_apply_self] at h0
  exact one_ne_zero h0

/-- The alternating product with an even number `2 m` of factors is `(x y)^m`. -/
theorem altProd_even_n34 {G : Type*} [Monoid G] (x y : G) : ∀ m : ℕ,
    F16.altProd x y (2 * m) = (x * y) ^ m
  | 0 => by simp [F16.altProd]
  | m + 1 => by
    have h : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [h]
    simp only [F16.altProd]
    rw [altProd_even_n34 x y m, pow_succ', mul_assoc]

/-- The alternating product with an odd number `2 m + 1` of factors is `(x y)^m x`. -/
theorem altProd_odd_n34 {G : Type*} [Monoid G] (x y : G) (m : ℕ) :
    F16.altProd x y (2 * m + 1) = (x * y) ^ m * x := by
  have h1 : F16.altProd x y (2 * m + 1) = x * F16.altProd y x (2 * m) := by simp only [F16.altProd]
  rw [h1, altProd_even_n34]
  have hs : SemiconjBy x (y * x) (x * y) := by
    unfold SemiconjBy
    rw [mul_assoc]
  exact hs.pow_right m

/-- A monoid hom maps alternating products to alternating products. -/
theorem map_altProd_n34 {G H : Type*} [Monoid G] [Monoid H] (φ : G →* H) : ∀ (k : ℕ) (x y : G),
    φ (F16.altProd x y k) = F16.altProd (φ x) (φ y) k
  | 0, x, y => by simp only [F16.altProd, map_one]
  | k + 1, x, y => by simp only [F16.altProd, map_mul, map_altProd_n34 φ k y x]

/-- The conjugation step of P06: for involutions `f, g` with `(f g)^n = 1` and `w₀` the alternating product of `n` factors
starting with `f`, some `x` (a word in `f, g`: `p x` for every `p` closed under products and true at `1`, `f`, `g`)
conjugates `f` to `w₀` (`n` odd), `w₀ f` (`n ≡ 0 mod 4`) or `w₀ g` (`n ≡ 2 mod 4`). -/
theorem conj_n34 {G : Type*} [Group G] (f g w0 : G) (n : ℕ) (hf : f * f = 1) (hg : g * g = 1)
    (hn : (f * g) ^ n = 1) (haw : F16.altProd f g n = w0) (p : G → Prop)
    (hmul : ∀ a b, p a → p b → p (a * b)) (hp1 : p 1) (hpf : p f) (hpg : p g) :
    ∃ x, p x ∧ (x * f * x⁻¹ = w0 ∨ x * f * x⁻¹ = w0 * f ∨ x * f * x⁻¹ = w0 * g) := by
  have hfi : f⁻¹ = f := inv_eq_of_mul_eq_one_right hf
  have hgi : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg
  have hdi : (f * g)⁻¹ = g * f := by rw [mul_inv_rev, hfi, hgi]
  have hfdf : f * (f * g) * f⁻¹ = (f * g)⁻¹ := by
    rw [hfi, hdi, ← mul_assoc, hf, one_mul]
  have hconj : ∀ q : ℕ, f * (f * g) ^ q * f⁻¹ = ((f * g) ^ q)⁻¹ := by
    intro q
    rw [← conj_pow, hfdf, inv_pow]
  have hpow : ∀ q : ℕ, (f * g) ^ q * f * ((f * g) ^ q)⁻¹ = (f * g) ^ (2 * q) * f := by
    intro q
    rw [← hconj q, hfi, two_mul, pow_add]
    calc (f * g) ^ q * f * (f * (f * g) ^ q * f) = (f * g) ^ q * (f * f) * (f * g) ^ q * f := by
          simp only [mul_assoc]
      _ = (f * g) ^ q * (f * g) ^ q * f := by rw [hf, mul_one]
  have hpd : ∀ k : ℕ, p ((f * g) ^ k) := by
    intro k
    induction k with
    | zero => simpa using hp1
    | succ k ih =>
      rw [pow_succ]
      exact hmul _ _ ih (hmul _ _ hpf hpg)
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [altProd_even_n34] at haw
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' m
    · refine ⟨(f * g) ^ q, hpd q, Or.inr (Or.inl ?_)⟩
      rw [hpow, haw]
    · refine ⟨f * (f * g) ^ (q + 1), hmul _ _ hpf (hpd _), Or.inr (Or.inr ?_)⟩
      have hD : f * w0 * f⁻¹ = w0⁻¹ := by
        rw [← haw, hconj]
      have hDD : w0⁻¹ = w0 := by
        rw [← haw]
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_add, show 2 * q + 1 + (2 * q + 1) = 2 * (2 * q + 1) by ring]
        exact hn
      have e1 : f * (f * g) ^ (q + 1) * f * (f * (f * g) ^ (q + 1))⁻¹ =
          f * ((f * g) ^ (q + 1) * f * ((f * g) ^ (q + 1))⁻¹) * f⁻¹ := by
        rw [mul_inv_rev]
        simp only [mul_assoc]
      rw [e1, hpow]
      have e2 : (f * g) ^ (2 * (q + 1)) = (f * g) ^ (2 * q + 1) * (f * g) := by
        rw [← pow_succ, show 2 * (q + 1) = 2 * q + 1 + 1 by ring]
      rw [e2, haw]
      calc f * (w0 * (f * g) * f) * f⁻¹ = f * w0 * (f * g) := by
            simp only [mul_assoc, mul_inv_cancel, mul_one]
        _ = (f * w0 * f⁻¹) * g := by
            rw [hfi]
            simp only [mul_assoc]
        _ = w0 * g := by rw [hD, hDD]
  · rw [altProd_odd_n34] at haw
    refine ⟨(f * g) ^ (m * (m + 1)), hpd _, Or.inl ?_⟩
    rw [hpow, ← haw]
    have e : 2 * (m * (m + 1)) = (2 * m + 1) * m + m := by ring
    rw [e, pow_add, pow_mul, hn, one_pow, one_mul]

theorem fix_orth_n34 [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (b : Bool)
    (v : B →₀ ℝ) (hv : sig cs (prodOn cs χ J b) v = v) :
    ∀ j ∈ J, χ.colour j = b → F16.CoxeterMatrix.geometricForm M (simpleRoot j) v = 0 := by
  intro j hj hjb
  have h : F16.CoxeterSystem.geometricRepresentation cs (F72.prodOn cs χ J b) v = v := hv
  rw [F72.Prim.prodOn_apply, sub_eq_self] at h
  have h2 := congrArg (fun u : B →₀ ℝ => u j) h
  have hmem : j ∈ J.filter (fun i => χ.colour i = b) := Finset.mem_filter.mpr ⟨hj, hjb⟩
  simp only [F72.Prim.sum_smul_simpleRoot_apply, Finsupp.coe_zero, Pi.zero_apply, hmem, ↓reduceIte] at h2
  linarith

/-- A vector orthogonal to the simple roots of `prodOn cs χ K b` is fixed by it. -/
theorem orth_fix_n34 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) (b : Bool) (v : B →₀ ℝ)
    (h : ∀ j ∈ K, χ.colour j = b → F16.CoxeterMatrix.geometricForm M (simpleRoot j) v = 0) :
    sig cs (prodOn cs χ K b) v = v := by
  show F16.CoxeterSystem.geometricRepresentation cs (F72.prodOn cs χ K b) v = v
  rw [F72.Prim.prodOn_apply, sub_eq_self]
  apply Finset.sum_eq_zero
  intro k hk
  rw [h k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2, mul_zero, zero_smul]

/-- `prodOn cs χ K b` keeps the vectors supported on `K` supported on `K`. -/
theorem prodOn_supp_n34 [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) (b : Bool)
    (v : B →₀ ℝ) (hv : ∀ i, i ∉ K → v i = 0) : ∀ i, i ∉ K → sig cs (prodOn cs χ K b) v i = 0 := by
  intro i hi
  show F16.CoxeterSystem.geometricRepresentation cs (F72.prodOn cs χ K b) v i = 0
  have hmem : i ∉ K.filter (fun k => χ.colour k = b) := fun h => hi (Finset.mem_filter.mp h).1
  rw [F72.Prim.prodOn_apply, Finsupp.sub_apply, F72.Prim.sum_smul_simpleRoot_apply, hv i hi]
  simp [hmem]

theorem prodOn_mul_self_n34 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B) (b : Bool) :
    prodOn cs χ K b * prodOn cs χ K b = 1 :=
  F72.Prim.prodOn_mul_self cs χ K b

theorem aw_on_n34 [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B)
    (hK : ((coxeterGraph M).induce (K : Set B)).Connected) :
    F16.altProd (prodOn cs χ K true) (prodOn cs χ K false)
        (orderOf (prodOn cs χ K true * prodOn cs χ K false)) = F16.longest cs (K : Set B) ∧
      F16.altProd (prodOn cs χ K false) (prodOn cs χ K true)
        (orderOf (prodOn cs χ K true * prodOn cs χ K false)) = F16.longest cs (K : Set B) := by
  classical
  obtain ⟨cs', hsimple, hlen⟩ := F13.Para.parabolicCoxeter_fact cs (K : Set B)
  let χ13 : F13.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  let χ' := F13.CC.restrictBic cs χ13 (K : Set B) cs' hsimple
  have hirr : F13.IsIrreducible (F13.restrictMatrix M (K : Set B)) :=
    (F13.Glue.isConnectedOn_iff_isIrreducible M K).mp hK
  have : Finite (F13.parabolic cs (K : Set B)) := F13.Glue.finite_parabolic cs (K : Set B)
  have hAW := F9.lemmaAW_word cs' hirr (F13.Glue.toF9 χ')
  obtain ⟨hA, hB⟩ := hAW
  have hprod : ∀ b, (((F13.Glue.toF9 χ').prod b : F13.parabolic cs (K : Set B)) : W) = prodOn cs χ K b := by
    intro b
    rw [← F13.Glue.prod_eq_F9]
    exact F13.CC.restrictBic_prod cs χ13 K cs' hsimple b
  have hord : (F13.Glue.toF9 χ').order = orderOf (prodOn cs χ K true * prodOn cs χ K false) := by
    rw [← F13.Glue.order_eq_F9]
    exact F13.CC.restrictBic_order cs χ13 K cs' hsimple
  have hlong : ((F9.longest cs' Set.univ : F13.parabolic cs (K : Set B)) : W) = F16.longest cs (K : Set B) :=
    F13.CC.longest_parabolic_eq cs (K : Set B) cs' hsimple hlen
  have hA' := congrArg Subtype.val hA
  have hB' := congrArg Subtype.val hB
  rw [← F16.Glue.altProd_eq_F9] at hA' hB'
  have hc := map_altProd_n34 (F13.parabolic cs (K : Set B)).subtype
  simp only [Subgroup.coe_subtype] at hc
  rw [hc, hprod, hprod, hord, hlong] at hA' hB'
  exact ⟨hA', hB'⟩

theorem longest_nonpos_n34 [Finite W] (cs : CoxeterSystem M W) (K : Finset B) (v : B →₀ ℝ)
    (hvK : ∀ i, i ∉ K → v i = 0) (hv : ∀ i, 0 ≤ v i) (i : B) :
    sig cs (F16.longest cs (K : Set B)) v i ≤ 0 := by
  classical
  have hsum : sig cs (F16.longest cs (K : Set B)) v =
      ∑ k ∈ v.support, v k • sig cs (F16.longest cs (K : Set B)) (simpleRoot k) := by
    conv_lhs => rw [F13.Glue.eq_sum_simpleRoot v]
    rw [map_sum]
    simp only [map_smul]
    rfl
  rw [hsum, Finsupp.finsetSum_apply]
  apply Finset.sum_nonpos
  intro k hk
  have hkK : k ∈ (K : Set B) := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hk) (hvK k h)
  rw [show sig cs (F16.longest cs (K : Set B)) (simpleRoot k) = -simpleRoot (F16.opp cs (K : Set B) k) from
    F59.BaseApi.longest_simpleRoot cs (K : Set B) hkK, Finsupp.smul_apply, Finsupp.neg_apply, smul_eq_mul]
  have h1 : 0 ≤ simpleRoot (F16.opp cs (K : Set B) k) i := by
    unfold simpleRoot
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  nlinarith [hv k, h1]

/-- No root supported on `K` is fixed by `σ(w₀(K))`. -/
theorem fa1_n34 [Finite W] (cs : CoxeterSystem M W) (K : Finset B) (r : B →₀ ℝ) (hr : r ∈ roots cs)
    (hrK : ∀ i, i ∉ K → r i = 0) (h : sig cs (F16.longest cs (K : Set B)) r = r) : False := by
  have hsg := (F9.Glue.root_nonneg_or_nonpos cs r hr)
  rcases hsg.1 with hpos | hneg
  · apply hsg.2
    refine ⟨hpos, fun i => ?_⟩
    have := longest_nonpos_n34 cs K r hrK hpos i
    rwa [h] at this
  · have hr' : -r ∈ roots cs := (F9.Glue.neg_mem_roots_iff cs r).mpr hr
    have hsg' := F9.Glue.root_nonneg_or_nonpos cs (-r) hr'
    have hpos' : ∀ i, 0 ≤ (-r) i := fun i => by
      rw [Finsupp.neg_apply]
      linarith [hneg i]
    apply hsg'.2
    refine ⟨hpos', fun i => ?_⟩
    have := longest_nonpos_n34 cs K (-r) (fun i hi => by rw [Finsupp.neg_apply, hrK i hi, neg_zero]) hpos' i
    rwa [map_neg, h] at this

/-- The fixed-root analysis: a root `r` supported on `K` with `σ(c_Z(K)) r = σ(w₀(K)) r` is `±α_j`, `j ∈ K` of
colour `Z` (`σ(c_Z(K))` keeps the other positive roots positive, `σ(w₀(K))` makes them nonpositive). -/
theorem fa_n34 [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Finset B)
    (Z : Bool) (r : B →₀ ℝ) (hr : r ∈ roots cs) (hrK : ∀ i, i ∉ K → r i = 0)
    (h : sig cs (prodOn cs χ K Z) r = sig cs (F16.longest cs (K : Set B)) r) :
    ∃ j ∈ K, χ.colour j = Z ∧ (r = simpleRoot j ∨ r = -simpleRoot j) := by
  have pos : ∀ γ : B →₀ ℝ, γ ∈ positiveRoots cs → (∀ i, i ∉ K → γ i = 0) →
      sig cs (prodOn cs χ K Z) γ = sig cs (F16.longest cs (K : Set B)) γ →
        ∃ j ∈ K, χ.colour j = Z ∧ γ = simpleRoot j := by
    intro γ hγ hγK hγf
    by_contra hne
    have hp := (prodOn_pos_ext cs χ K Z γ hγ (fun k hk hkZ hγk => hne ⟨k, hk, hkZ, hγk⟩)).1
    have hsg := F9.Glue.root_nonneg_or_nonpos cs _ hp.1
    apply hsg.2
    refine ⟨hp.2, fun i => ?_⟩
    have := longest_nonpos_n34 cs K γ hγK hγ.2 i
    rwa [← hγf] at this
  rcases (F9.Glue.root_nonneg_or_nonpos cs r hr).1 with hpos | hneg
  · obtain ⟨j, hj, hjZ, hjr⟩ := pos r ⟨hr, hpos⟩ hrK h
    exact ⟨j, hj, hjZ, Or.inl hjr⟩
  · have hr' : -r ∈ roots cs := (F9.Glue.neg_mem_roots_iff cs r).mpr hr
    have hpos' : IsNonneg (-r) := fun i => by
      rw [Finsupp.neg_apply]
      linarith [hneg i]
    obtain ⟨j, hj, hjZ, hjr⟩ := pos (-r) ⟨hr', hpos'⟩
      (fun i hi => by rw [Finsupp.neg_apply, hrK i hi, neg_zero]) (by rw [map_neg, map_neg, h])
    exact ⟨j, hj, hjZ, Or.inr (by rw [← hjr, neg_neg])⟩

/-- `n34` on a connected node set `K` (the content of `fixed_colour_roots_conn`, by an argument in `W` itself: AW on
`K`, the conjugation step, the fixed-root analysis). -/
theorem conn_n34 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (K : Finset B) (hK : ((coxeterGraph M).induce (K : Set B)).Connected) (Y' : Bool) (b1 b2 : B →₀ ℝ)
    (h1 : b1 ∈ roots cs) (h2 : b2 ∈ roots cs) (hK1 : ∀ i, i ∉ K → b1 i = 0) (hK2 : ∀ i, i ∉ K → b2 i = 0)
    (hf1 : sig cs (prodOn cs χ K Y') b1 = b1) (hf2 : sig cs (prodOn cs χ K Y') b2 = b2) :
    (b1 = b2 ∨ b1 = -b2) ∨ F16.CoxeterMatrix.geometricForm M b1 b2 = 0 := by
  have hAW : F16.altProd (prodOn cs χ K Y') (prodOn cs χ K (!Y'))
      (orderOf (prodOn cs χ K Y' * prodOn cs χ K (!Y'))) = F16.longest cs (K : Set B) := by
    obtain ⟨hA, hB⟩ := aw_on_n34 cs χ K hK
    cases Y'
    · have ho : orderOf (prodOn cs χ K false * prodOn cs χ K true) =
          orderOf (prodOn cs χ K true * prodOn cs χ K false) := by
        rw [← orderOf_inv (prodOn cs χ K true * prodOn cs χ K false), mul_inv_rev,
          inv_eq_of_mul_eq_one_right (prodOn_mul_self_n34 cs χ K true),
          inv_eq_of_mul_eq_one_right (prodOn_mul_self_n34 cs χ K false)]
      simp only [Bool.not_false]
      rw [ho]
      exact hB
    · simp only [Bool.not_true]
      exact hA
  let p : W → Prop := fun w => ∀ v : B →₀ ℝ, (∀ i, i ∉ K → v i = 0) → ∀ i, i ∉ K → sig cs w v i = 0
  have hpmul : ∀ a b, p a → p b → p (a * b) := by
    intro a b ha hb v hv i hi
    show F16.CoxeterSystem.geometricRepresentation cs (a * b) v i = 0
    rw [F16.Glue.geometricRepresentation_mul_apply]
    exact ha _ (hb v hv) i hi
  have hp1 : p 1 := by
    intro v hv i hi
    show F16.CoxeterSystem.geometricRepresentation cs 1 v i = 0
    rw [F16.Glue.geometricRepresentation_one_apply]
    exact hv i hi
  obtain ⟨x, hpx, hx⟩ := conj_n34 (prodOn cs χ K Y') (prodOn cs χ K (!Y')) (F16.longest cs (K : Set B))
    _ (prodOn_mul_self_n34 cs χ K Y') (prodOn_mul_self_n34 cs χ K (!Y')) (pow_orderOf_eq_one _) hAW p
    hpmul hp1 (fun v hv => prodOn_supp_n34 cs χ K Y' v hv) (fun v hv => prodOn_supp_n34 cs χ K (!Y') v hv)
  have hw0 : F16.longest cs (K : Set B) * F16.longest cs (K : Set B) = 1 :=
    F59.BaseApi.longest_mul_self cs (K : Set B)
  have hfix : ∀ r, sig cs (prodOn cs χ K Y') r = r →
      sig cs (x * prodOn cs χ K Y' * x⁻¹) (sig cs x r) = sig cs x r := by
    intro r hr
    show F16.CoxeterSystem.geometricRepresentation cs (x * prodOn cs χ K Y' * x⁻¹)
      (F16.CoxeterSystem.geometricRepresentation cs x r) = F16.CoxeterSystem.geometricRepresentation cs x r
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
      F16.Glue.geometricRepresentation_mul_apply]
    exact congrArg _ hr
  have hstep : ∀ (e : W) (r' : B →₀ ℝ), sig cs (F16.longest cs (K : Set B) * e) r' = r' →
      sig cs e r' = sig cs (F16.longest cs (K : Set B)) r' := by
    intro e r' h
    have h' := congrArg (sig cs (F16.longest cs (K : Set B))) h
    change F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs (K : Set B))
      (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs (K : Set B) * e) r') =
        F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs (K : Set B)) r' at h'
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← mul_assoc, hw0, one_mul] at h'
    exact h'
  have key : ∃ Z : Bool, ∀ r, r ∈ roots cs → (∀ i, i ∉ K → r i = 0) → sig cs (prodOn cs χ K Y') r = r →
      ∃ j ∈ K, χ.colour j = Z ∧ (sig cs x r = simpleRoot j ∨ sig cs x r = -simpleRoot j) := by
    rcases hx with h | h | h
    · refine ⟨Y', fun r hr hrK hfr => ?_⟩
      exfalso
      have h3 := hfix r hfr
      rw [h] at h3
      exact fa1_n34 cs K _ (F16.Glue.geometricRepresentation_mem_roots cs x hr) (hpx r hrK) h3
    · refine ⟨Y', fun r hr hrK hfr => ?_⟩
      have h3 := hfix r hfr
      rw [h] at h3
      exact fa_n34 cs χ K Y' _ (F16.Glue.geometricRepresentation_mem_roots cs x hr) (hpx r hrK)
        (hstep _ _ h3)
    · refine ⟨!Y', fun r hr hrK hfr => ?_⟩
      have h3 := hfix r hfr
      rw [h] at h3
      exact fa_n34 cs χ K (!Y') _ (F16.Glue.geometricRepresentation_mem_roots cs x hr) (hpx r hrK)
        (hstep _ _ h3)
  obtain ⟨Z, hZ⟩ := key
  obtain ⟨j, hj, hjZ, hj1⟩ := hZ b1 h1 hK1 hf1
  obtain ⟨k, hk, hkZ, hk2⟩ := hZ b2 h2 hK2 hf2
  have hinj := F16.Glue.geometricRepresentation_apply_injective cs x
  by_cases hjk : j = k
  · subst hjk
    left
    rcases hj1 with e1 | e1 <;> rcases hk2 with e2 | e2
    · exact Or.inl (hinj (e1.trans e2.symm))
    · refine Or.inr (hinj ?_)
      show F16.CoxeterSystem.geometricRepresentation cs x b1 = F16.CoxeterSystem.geometricRepresentation cs x (-b2)
      rw [map_neg]
      exact e1.trans (by rw [show F16.CoxeterSystem.geometricRepresentation cs x b2 = _ from e2, neg_neg])
    · refine Or.inr (hinj ?_)
      show F16.CoxeterSystem.geometricRepresentation cs x b1 = F16.CoxeterSystem.geometricRepresentation cs x (-b2)
      rw [map_neg]
      exact e1.trans (by rw [show F16.CoxeterSystem.geometricRepresentation cs x b2 = _ from e2])
    · exact Or.inl (hinj (e1.trans e2.symm))
  · right
    have h0 : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot k) = 0 :=
      F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hjk (hjZ.trans hkZ.symm)
    rw [← F16.Glue.geometricForm_geometricRepresentation cs x b1 b2]
    change F16.CoxeterMatrix.geometricForm M (sig cs x b1) (sig cs x b2) = 0
    rcases hj1 with e1 | e1 <;> rcases hk2 with e2 | e2 <;> rw [e1, e2] <;>
      simp only [map_neg, LinearMap.neg_apply, neg_neg, neg_eq_zero, h0]

theorem n34 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ (J : Finset B) (Y' : Bool) (b1 b2 : B →₀ ℝ), b1 ∈ roots cs → b2 ∈ roots cs →
      (∀ i, i ∉ J → b1 i = 0) → (∀ i, i ∉ J → b2 i = 0) →
      sig cs (prodOn cs χ J Y') b1 = b1 → sig cs (prodOn cs χ J Y') b2 = b2 →
      (b1 = b2 ∨ b1 = -b2) ∨ F16.CoxeterMatrix.geometricForm M b1 b2 = 0 := by
  intro J Y' b1 b2 h1 h2 hJ1 hJ2 hf1 hf2
  by_cases hB : F16.CoxeterMatrix.geometricForm M b1 b2 = 0
  · exact Or.inr hB
  obtain ⟨i, hi, k, hk, hik⟩ : ∃ i, b1 i ≠ 0 ∧ ∃ k, b2 k ≠ 0 ∧
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k) ≠ 0 := by
    by_contra hcon
    apply hB
    refine form_span_orth_ext (simpleRoot '' {i | b1 i ≠ 0}) (simpleRoot '' {k | b2 k ≠ 0}) ?_ b1 ?_ b2 ?_
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨k, hk, rfl⟩
      by_contra hne
      exact hcon ⟨i, hi, k, hk, hne⟩
    · refine (F73.RootApi.mem_span_simpleRoot_iff _ _).mpr (fun x hx => ?_)
      by_contra h
      exact hx h
    · refine (F73.RootApi.mem_span_simpleRoot_iff _ _).mpr (fun x hx => ?_)
      by_contra h
      exact hx h
  let K : Finset B := b1.support ∪ b2.support
  have hKset : (K : Set B) = {x | b1 x ≠ 0} ∪ {x | b2 x ≠ 0} := by
    ext x
    simp [K, Finsupp.mem_support_iff]
  have c1 := F73.root_support_connected cs b1 h1
  have c2 := F73.root_support_connected cs b2 h2
  have hconn : ((coxeterGraph M).induce (K : Set B)).Connected := by
    rw [hKset]
    by_cases hik' : i = k
    · subst hik'
      exact SimpleGraph.induce_union_connected c1.preconnected c2.preconnected ⟨i, hi, hk⟩
    · have hadj : (coxeterGraph M).Adj i k := by
        refine (F13.Glue.coxeterGraph_adj_iff M i k).mpr ⟨hik', fun h2' => hik ?_⟩
        exact (F73.RootApi.form_simpleRoot_eq_zero_iff i k hik').mpr h2'
      exact SimpleGraph.connected_induce_union c1.preconnected c2.preconnected hi hk hadj
  have hK1 : ∀ x, x ∉ K → b1 x = 0 := by
    intro x hx
    by_contra h
    exact hx (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
  have hK2 : ∀ x, x ∉ K → b2 x = 0 := by
    intro x hx
    by_contra h
    exact hx (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h))
  have hKJ : ∀ x ∈ K, x ∈ J := by
    intro x hx
    by_contra hxJ
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finsupp.mem_support_iff.mp h) (hJ1 x hxJ)
    · exact (Finsupp.mem_support_iff.mp h) (hJ2 x hxJ)
  have hf1' := orth_fix_n34 cs χ K Y' b1 (fun j hj hjc => fix_orth_n34 cs χ J Y' b1 hf1 j (hKJ j hj) hjc)
  have hf2' := orth_fix_n34 cs χ K Y' b2 (fun j hj hjc => fix_orth_n34 cs χ J Y' b2 hf2 j (hKJ j hj) hjc)
  exact conn_n34 cs χ K hconn Y' b1 b2 h1 h2 hK1 hK2 hf1' hf2'

theorem span26 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      Module.finrank ℝ (Submodule.span ℝ C) = (F73.canonSimple cs (F73.fixer cs U) ∩ C).ncard := by
  classical
  intro U C hC
  obtain ⟨x, K, hP, hS⟩ := HXT39.canon_image cs U
  have hfin : (F73.canonSimple cs (F73.fixer cs U) ∩ C).Finite :=
    ((Set.toFinite K).image (HXT39.gamma cs x)).subset (Set.inter_subset_left.trans hS.subset)
  letI := hfin.fintype
  have hind : LinearIndepOn ℝ id (F73.canonSimple cs (F73.fixer cs U) ∩ C) :=
    ((HXT39.gamma_independent cs x).linearIndepOn K).id_image.mono
      (Set.inter_subset_left.trans hS.subset)
  have heq : Submodule.span ℝ C = Submodule.span ℝ (F73.canonSimple cs (F73.fixer cs U) ∩ C) :=
    le_antisymm (Submodule.span_le.mpr (comp_span_ext cs U C hC x K hP hS))
      (Submodule.span_mono Set.inter_subset_right)
  rw [heq, finrank_span_set_eq_card hind, Set.ncard_eq_toFinset_card']

theorem tree26 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).IsTree := by
  classical
  intro U C hC
  obtain ⟨x, K, hP, hS⟩ := HXT39.canon_image cs U
  have hSg : ∀ s ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C, ∃ k, HXT39.gamma cs x k = s := by
    intro s hs
    have h := hs.1
    rw [hS] at h
    obtain ⟨k, -, hk⟩ := h
    exact ⟨k, hk⟩
  exact ⟨induce_connected_ext cs (F73.fixer cs U) C hC x _ (fun s hs => hs.2) hSg
    (comp_span_ext cs U C hC x K hP hS), induce_acyclic_ext cs x _ hSg⟩

theorem deg26 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ (U : Submodule ℝ (B →₀ ℝ)) (b : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs (F73.fixer cs U)),
      {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∧ c ≠ b ∧ F16.CoxeterMatrix.geometricForm M b c ≠ 0}.ncard ≤ 3 := by
  classical
  intro U b hb
  obtain ⟨x, K, -, hcs⟩ := F73.canon_simple_conj cs U
  rw [hcs] at hb ⊢
  obtain ⟨_, ⟨k, -, rfl⟩, rfl⟩ := hb
  have hN3 : (Finset.univ.filter (fun j => (coxeterGraph M).Adj k j)).card ≤ 3 :=
    (F25.tvStar cs k (N := Finset.univ.filter (fun j => (coxeterGraph M).Adj k j)) (fun j => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)).2.1
  calc _ ≤ ((fun j => F16.CoxeterSystem.geometricRepresentation cs x (simpleRoot j)) ''
          (↑(Finset.univ.filter (fun j => (coxeterGraph M).Adj k j)) : Set B)).ncard := by
        refine Set.ncard_le_ncard ?_ ((Set.toFinite _).image _)
        rintro c ⟨⟨_, ⟨j, -, rfl⟩, rfl⟩, hne, hB⟩
        refine ⟨j, ?_, rfl⟩
        have hjk : k ≠ j := by
          rintro rfl
          exact hne rfl
        rw [F16.Glue.geometricForm_geometricRepresentation] at hB
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [F16.coxeterGraph, SimpleGraph.fromRel_adj]
        exact ⟨hjk, Or.inl (fun h2 => hB ((F73.RootApi.form_simpleRoot_eq_zero_iff k j hjk).2 h2))⟩
    _ ≤ (↑(Finset.univ.filter (fun j => (coxeterGraph M).Adj k j)) : Set B).ncard :=
        Set.ncard_image_le (Set.toFinite _)
    _ = (Finset.univ.filter (fun j => (coxeterGraph M).Adj k j)).card := Set.ncard_coe_finset _
    _ ≤ 3 := hN3

theorem no222 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∀ (U : Submodule ℝ (B →₀ ℝ)) (f : Fin 7 → B →₀ ℝ) (hf : Function.Injective f)
      (hfS : ∀ k, f k ∈ F73.canonSimple cs (F73.fixer cs U)),
      ¬ ((formGraph M).Adj (f 0) (f 1) ∧ (formGraph M).Adj (f 1) (f 2) ∧ (formGraph M).Adj (f 0) (f 3) ∧
        (formGraph M).Adj (f 3) (f 4) ∧ (formGraph M).Adj (f 0) (f 5) ∧ (formGraph M).Adj (f 5) (f 6)) := by
  classical
  intro U f hf hfS hadj
  obtain ⟨x, K, -, hcs⟩ := F73.canon_simple_conj cs U
  have hg : ∀ k, ∃ j : B, F16.CoxeterSystem.geometricRepresentation cs x (simpleRoot j) = f k := by
    intro k
    have hk := hfS k
    rw [hcs] at hk
    obtain ⟨_, ⟨j, -, rfl⟩, hj⟩ := hk
    exact ⟨j, hj⟩
  choose g hg using hg
  have hginj : Function.Injective g := by
    intro k l hkl
    apply hf
    rw [← hg k, ← hg l, hkl]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hadj
  apply F25.arm1 cs g hginj
  exact ⟨adj_of_formAdj_ext cs x (g 0) (g 1) (by rw [hg 0, hg 1]; exact h1),
    adj_of_formAdj_ext cs x (g 1) (g 2) (by rw [hg 1, hg 2]; exact h2),
    adj_of_formAdj_ext cs x (g 0) (g 3) (by rw [hg 0, hg 3]; exact h3),
    adj_of_formAdj_ext cs x (g 3) (g 4) (by rw [hg 3, hg 4]; exact h4),
    adj_of_formAdj_ext cs x (g 0) (g 5) (by rw [hg 0, hg 5]; exact h5),
    adj_of_formAdj_ext cs x (g 5) (g 6) (by rw [hg 5, hg 6]; exact h6)⟩

theorem pos20 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ (J : Finset B) (Y : Bool) (C : Set (B →₀ ℝ)) (J0 : Finset B)
      (hJ0 : ∀ j, j ∈ J0 ↔ j ∈ J ∧ χ.colour j = Y ∧ simpleRoot j ∈ C)
      (hCt : ∀ β ∈ C, sig cs (prodOn cs χ J Y) β ∈ C)
      (hCs : ∀ j ∈ J0, ∀ β ∈ C, sig cs (cs.simple j) β ∈ C)
      (β : B →₀ ℝ) (hβC : β ∈ C) (hβ : β ∈ positiveRoots cs),
      sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ C ∧
        sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ positiveRoots cs := by
  intro J Y C J0 hJ0 hCt hCs β hβC hβ
  have hsub : J0 ⊆ J := by
    intro j hj
    exact ((hJ0 j).mp hj).1
  refine ⟨?_, ?_⟩
  · show F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ C
    rw [F16.Glue.geometricRepresentation_mul_apply]
    exact prodOn_mapsTo_ext cs χ J0 Y C (fun i hi _ => hCs i hi) _ (hCt β hβC)
  · show F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈
      positiveRoots cs
    rw [HXT39.prodOn_mul_prodOn cs χ J J0 Y hsub]
    refine (prodOn_pos_ext cs χ (J \ J0) Y β hβ ?_).1
    intro k hk hkY hβk
    apply (Finset.mem_sdiff.mp hk).2
    refine (hJ0 k).mpr ⟨(Finset.mem_sdiff.mp hk).1, hkY, ?_⟩
    rw [← hβk]
    exact hβC

theorem fix20 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ (J : Finset B) (Y : Bool) (J0 : Finset B) (hJ0 : ∀ j ∈ J0, j ∈ J ∧ χ.colour j = Y) (j : B)
      (hj : j ∈ J0), sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) (simpleRoot j) = simpleRoot j := by
  intro J Y J0 hJ0 j hj
  have hsub : J0 ⊆ J := by
    intro i hi
    exact (hJ0 i hi).1
  show F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J0 Y * prodOn cs χ J Y) (simpleRoot j) =
    simpleRoot j
  rw [HXT39.prodOn_mul_prodOn cs χ J J0 Y hsub]
  refine prodOn_fix_ext cs χ (J \ J0) Y (simpleRoot j) ?_
  intro i hi hiY
  have hij : i ≠ j := by
    rintro rfl
    exact (Finset.mem_sdiff.mp hi).2 hj
  rw [F16.Glue.geometricRepresentation_simple_apply,
    F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij (hiY.trans (hJ0 j hj).2.symm),
    mul_zero, zero_smul, sub_zero]

theorem split25 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ (J J0 : Finset B) (Y : Bool) (hJ0 : J0 ⊆ J),
      prodOn cs χ J0 Y * prodOn cs χ J Y = prodOn cs χ (J \ J0) Y := by
  intro J J0 Y hJ0
  exact HXT39.prodOn_mul_prodOn cs χ J J0 Y hJ0

/-- (three21, step 1) Adjacent nodes of the Coxeter graph have different colours. -/
theorem colour_ne_t21 (cs : CoxeterSystem M W) (χ : Bicolouring cs) {u v : B}
    (h : (coxeterGraph M).Adj u v) : χ.colour u ≠ χ.colour v := by
  intro hc
  have h0 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h.ne hc
  have h2 := (F73.RootApi.form_simpleRoot_eq_zero_iff (M := M) u v h.ne).1 h0
  rcases (SimpleGraph.fromRel_adj _ _ _).1 h with ⟨-, h' | h'⟩
  · exact h' h2
  · exact h' ((M.symmetric v u).trans h2)

/-- (three21, step 2) When every edge has `M u v = 3`: `B(α_v, x) = x_v - ½ Σ_{u ~ v} x_u`. -/
theorem form_simple_apply_t21 [Fintype B] [DecidableEq B] [DecidableRel (coxeterGraph M).Adj]
    (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3) (v : B) (x : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot v) x =
      x v - 1 / 2 * ∑ u ∈ Finset.univ.filter (fun u => (coxeterGraph M).Adj v u), x u := by
  have hpt : ∀ u, x u * F16.CoxeterMatrix.geometricForm M (simpleRoot v) (simpleRoot u) =
      (if v = u then x u else 0) - 1 / 2 * (if (coxeterGraph M).Adj v u then x u else 0) := by
    intro u
    by_cases hvu : v = u
    · subst hvu
      rw [F16.Glue.geometricForm_simpleRoot_self, ite_eq_left rfl, ite_eq_right (SimpleGraph.irrefl _)]
      ring
    · rw [ite_eq_right hvu]
      by_cases hadj : (coxeterGraph M).Adj v u
      · rw [ite_eq_left hadj, F73.RootApi.form_simpleRoot_of_eq_three v u (hall3 v u hadj)]
        ring
      · rw [ite_eq_right hadj, (F73.RootApi.form_simpleRoot_eq_zero_iff v u hvu).2 ?_]
        · ring
        · by_contra hM
          exact hadj ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hvu, Or.inl hM⟩)
  rw [F73.RootApi.form_simpleRoot_eq_sum, Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_sub_distrib,
    Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum, Finset.sum_filter]

/-- (three21, step 3) A vector fixed by `prodOn` over `univ \ D` of colour `Y` is orthogonal to every simple root of
colour `Y` outside `D`. -/
theorem fix_orth_t21 [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Finset B)
    (Y : Bool) (x : B →₀ ℝ) (hfix : sig cs (prodOn cs χ (Finset.univ \ D) Y) x = x) (y : B) (hyD : y ∉ D)
    (hyY : χ.colour y = Y) : F16.CoxeterMatrix.geometricForm M (simpleRoot y) x = 0 := by
  have h1 : F16.CoxeterSystem.geometricRepresentation cs (F72.prodOn cs χ (Finset.univ \ D) Y) x = x := hfix
  rw [F72.Prim.prodOn_apply] at h1
  have h2 := sub_eq_self.mp h1
  have h3 := congrArg (fun z : B →₀ ℝ => z y) h2
  simp only [F72.Prim.sum_smul_simpleRoot_apply, Finsupp.coe_zero, Pi.zero_apply] at h3
  rw [ite_eq_left (by simp [hyD, hyY])] at h3
  linarith

theorem branch_unique_t21 [Fintype B] [DecidableEq B] [Finite W] [DecidableRel (coxeterGraph M).Adj]
    (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3) {v w : B}
    (hv : 3 ≤ (Finset.univ.filter (fun u => (coxeterGraph M).Adj v u)).card)
    (hw : 3 ≤ (Finset.univ.filter (fun u => (coxeterGraph M).Adj w u)).card) : v = w := by
  have hinj : Function.Injective (simpleRoot : B → B →₀ ℝ) := fun a b h =>
    Finsupp.single_left_injective one_ne_zero h
  have hfx : F73.fixer cs ⊥ = ⊤ := by
    ext g
    simp only [F73.mem_fixer, Submodule.mem_bot, Subgroup.mem_top, iff_true]
    rintro x rfl
    exact map_zero _
  have hcs : ∀ u, simpleRoot u ∈ F73.canonSimple cs (F73.fixer cs ⊥) := by
    intro u
    rw [hfx, F73.canonSimple_top]
    exact ⟨u, rfl⟩
  have key : ∀ v, 3 ≤ (Finset.univ.filter (fun u => (coxeterGraph M).Adj v u)).card →
      3 ≤ {c | c ∈ F73.canonSimple cs (F73.fixer cs ⊥) ∧ c ≠ simpleRoot v ∧
        F16.CoxeterMatrix.geometricForm M (simpleRoot v) c ≠ 0}.ncard := by
    intro v hv
    calc 3 ≤ (Finset.univ.filter (fun u => (coxeterGraph M).Adj v u)).card := hv
      _ = ((Finset.univ.filter (fun u => (coxeterGraph M).Adj v u)).image simpleRoot).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ = (↑((Finset.univ.filter (fun u => (coxeterGraph M).Adj v u)).image simpleRoot) :
            Set (B →₀ ℝ)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ _ := by
          have hfin : Set.Finite {c | c ∈ F73.canonSimple cs (F73.fixer cs ⊥) ∧ c ≠ simpleRoot v ∧
              F16.CoxeterMatrix.geometricForm M (simpleRoot v) c ≠ 0} := by
            refine (Set.finite_range (simpleRoot : B → B →₀ ℝ)).subset ?_
            intro c hc
            have h1 := hc.1
            rw [hfx, F73.canonSimple_top] at h1
            exact h1
          refine Set.ncard_le_ncard ?_ hfin
          intro c hc
          rw [Finset.coe_image] at hc
          obtain ⟨u, hu, rfl⟩ := hc
          have hu' : (coxeterGraph M).Adj v u := (Finset.mem_filter.mp hu).2
          refine ⟨hcs u, ?_, ?_⟩
          · intro h
            exact hu'.ne (hinj h).symm
          · rw [F73.RootApi.form_simpleRoot_of_eq_three v u (hall3 v u hu')]
            norm_num
  exact hinj (F73.para_one_branch cs hirr ⊥ (simpleRoot v) (simpleRoot w) (hcs v) (hcs w) (key v hv) (key w hw))

/-- (three21, step 5) The norm identity `4 B(x,x) = Σ (4 - 2 deg' i) x_i² + Σ_{i ~' u} (x_i - x_u)²` for a subgraph
`G'` of a Coxeter graph whose edges all have `M u v = 3`, carrying every product `x_i x_u` along an edge. -/
theorem norm4_t21 [Fintype B] [DecidableEq B] [DecidableRel (coxeterGraph M).Adj]
    (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3)
    (G' : SimpleGraph B) [DecidableRel G'.Adj] (hle : ∀ i u, G'.Adj i u → (coxeterGraph M).Adj i u)
    (x : B →₀ ℝ) (hx : ∀ i u, (coxeterGraph M).Adj i u → ¬ G'.Adj i u → x i * x u = 0) :
    4 * F16.CoxeterMatrix.geometricForm M x x =
      ∑ i, (4 - 2 * ∑ u, (if G'.Adj i u then (1 : ℝ) else 0)) * x i ^ 2 +
      ∑ i, ∑ u, (if G'.Adj i u then (x i - x u) ^ 2 else 0) := by
  have hB : F16.CoxeterMatrix.geometricForm M x x =
      ∑ i, x i ^ 2 - 1 / 2 * ∑ i, ∑ u, (if G'.Adj i u then x i * x u else 0) := by
    rw [F73.RootApi.form_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hS : x i * ∑ u, (if (coxeterGraph M).Adj i u then x u else 0) =
        ∑ u, (if G'.Adj i u then x i * x u else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases h1 : G'.Adj i u
      · rw [ite_eq_left (hle i u h1), ite_eq_left h1]
      · rw [ite_eq_right h1]
        by_cases h2 : (coxeterGraph M).Adj i u
        · rw [ite_eq_left h2]
          exact hx i u h2 h1
        · rw [ite_eq_right h2, mul_zero]
    rw [form_simple_apply_t21 hall3 i x, Finset.sum_filter, ← hS]
    ring
  have hE : ∑ i, ∑ u, (if G'.Adj i u then (x i - x u) ^ 2 else 0) =
      ∑ i, ∑ u, (if G'.Adj i u then x i ^ 2 else 0) - 2 * ∑ i, ∑ u, (if G'.Adj i u then x i * x u else 0)
        + ∑ i, ∑ u, (if G'.Adj i u then x u ^ 2 else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs <;> ring
  have hS : ∑ i, ∑ u, (if G'.Adj i u then x u ^ 2 else 0) =
      ∑ i, ∑ u, (if G'.Adj i u then x i ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun u _ => ?_))
    by_cases h : G'.Adj i u
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h]
  have hD : ∑ i, (4 - 2 * ∑ u, (if G'.Adj i u then (1 : ℝ) else 0)) * x i ^ 2 =
      4 * ∑ i, x i ^ 2 - 2 * ∑ i, ∑ u, (if G'.Adj i u then x i ^ 2 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : ∑ u, (if G'.Adj i u then x i ^ 2 else 0) = (∑ u, (if G'.Adj i u then (1 : ℝ) else 0)) * x i ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun u _ => by split_ifs <;> ring)
    rw [this]
    ring
  rw [hD, hE, hS, hB]
  ring

/-- (three21, step 6) In a finite forest, a vertex farthest from `r` in its component has at most one neighbour. -/
theorem far_leaf_t21 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (col : V → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) (r : V) :
    ∃ m, G.Reachable r m ∧ (∀ v, G.Reachable r v → G.dist r v ≤ G.dist r m) ∧
      (Finset.univ.filter (G.Adj m)).card ≤ 1 := by
  classical
  obtain ⟨f1, f2, f3, -⟩ := F25.Forest.forestFacts G hG
  obtain ⟨m, hm, hmax⟩ := (Finset.univ.filter (G.Reachable r)).exists_max_image (G.dist r)
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl r⟩⟩
  have hm' : G.Reachable r m := (Finset.mem_filter.mp hm).2
  refine ⟨m, hm', fun v hv => hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩), ?_⟩
  have hpar : ∀ p, G.Adj m p → G.dist r p + 1 = G.dist r m := by
    intro p hp
    obtain ⟨hrp, -⟩ := f1 r m p hp hm'
    have hle2 := hmax p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrp⟩)
    have hle3 := (f1 r p m hp.symm hrp).2
    have e1 := f2 col hcol r p hrp
    have e2 := f2 col hcol r m hm'
    have hne := hcol m p hp
    have hdne : G.dist r p ≠ G.dist r m := by
      intro heq
      rw [heq] at e1
      have key : (col p = col r ↔ col m = col r) := e1.trans e2.symm
      apply hne
      revert key
      generalize col p = a
      generalize col m = b
      generalize col r = c
      cases a <;> cases b <;> cases c <;> simp
    omega
  rw [Finset.card_le_one]
  intro a ha b hb
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  exact f3 r m a b hm' ha'.symm hb'.symm (hpar a ha') (hpar b hb')

/-- (three21, step 7) In a tree, two paths `c - a - x` and `c - b - x` (with `x ≠ c`) have the same middle vertex
(copy of the graph helper `tree_two_paths_ext` below, placed before its use). -/
theorem tree_two_paths_t21 {V : Type} (G : SimpleGraph V) (hT : G.IsTree) {c a b x : V}
    (hca : G.Adj c a) (hax : G.Adj a x) (hcb : G.Adj c b) (hbx : G.Adj b x) (hxc : x ≠ c) : a = b := by
  classical
  have hp1 : (SimpleGraph.Walk.cons hca (SimpleGraph.Walk.cons hax SimpleGraph.Walk.nil)).IsPath := by
    simp [hca.ne, hax.ne, Ne.symm hxc]
  have hp2 : (SimpleGraph.Walk.cons hcb (SimpleGraph.Walk.cons hbx SimpleGraph.Walk.nil)).IsPath := by
    simp [hcb.ne, hbx.ne, Ne.symm hxc]
  have he := (hT.isAcyclic.subsingleton_path c x).elim ⟨_, hp1⟩ ⟨_, hp2⟩
  have hs := congrArg (fun p : G.Path c x => p.1.support) he
  simpa using hs

set_option maxHeartbeats 1000000 in
/-- (three21, step 8) Seven pairwise distinct values give an injective `Fin 7`-tuple (copy of `inj7_ext` below). -/
theorem inj7_t21 {V : Type} {c a a' b b' d d' : V}
    (h01 : c ≠ a) (h02 : c ≠ a') (h03 : c ≠ b) (h04 : c ≠ b') (h05 : c ≠ d) (h06 : c ≠ d')
    (h12 : a ≠ a') (h13 : a ≠ b) (h14 : a ≠ b') (h15 : a ≠ d) (h16 : a ≠ d')
    (h23 : a' ≠ b) (h24 : a' ≠ b') (h25 : a' ≠ d) (h26 : a' ≠ d')
    (h34 : b ≠ b') (h35 : b ≠ d) (h36 : b ≠ d') (h45 : b' ≠ d) (h46 : b' ≠ d') (h56 : d ≠ d') :
    Function.Injective ![c, a, a', b, b', d, d'] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first
    | exact absurd hij ‹_›
    | exact absurd hij.symm ‹_›

theorem root_comp_t21 [Fintype B] [DecidableEq B] [Finite W] [DecidableRel (coxeterGraph M).Adj]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M)
    (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3)
    (c : B) (hc3 : (Finset.univ.filter (fun u => (coxeterGraph M).Adj c u)).card = 3)
    (j : B) (D : Finset B) (hjD : j ∈ D) (hDY : ∀ i ∈ D, χ.colour i = χ.colour j)
    (hcY : χ.colour c ≠ χ.colour j)
    (G' : SimpleGraph B) [DecidableRel G'.Adj]
    (hG' : ∀ u v, G'.Adj u v ↔ (coxeterGraph M).Adj u v ∧ u ∉ D ∧ v ∉ D)
    (x : B →₀ ℝ) (hx : x ∈ positiveRoots cs) (hsupp : ∀ i ∈ D, x i = 0)
    (horth : ∀ y, y ∉ D → χ.colour y = χ.colour j → F16.CoxeterMatrix.geometricForm M (simpleRoot y) x = 0)
    (hpair : F16.CoxeterMatrix.geometricForm M (simpleRoot j) x = -1 / 2)
    (hint : ∀ i, ∃ z : ℤ, x i = z)
    (hconn : ((coxeterGraph M).induce {i | x i ≠ 0}).Connected) :
    ∃ n, (coxeterGraph M).Adj j n ∧ ∀ v, (G'.Reachable n v → x v = 1) ∧ (¬ G'.Reachable n v → x v = 0) := by
  classical
  choose z hz using hint
  have hnn : ∀ i, 0 ≤ x i := hx.2
  have hzn : ∀ i, 0 ≤ z i := fun i => by
    have h := hnn i
    rw [hz i] at h
    exact_mod_cast h
  have hcol : ∀ u v, (coxeterGraph M).Adj u v → χ.colour u ≠ χ.colour v := fun u v h => colour_ne_t21 cs χ h
  have hdeg : ∀ v, v ≠ c → (Finset.univ.filter (fun u => (coxeterGraph M).Adj v u)).card ≤ 2 := by
    intro v hv
    by_contra h
    exact hv (branch_unique_t21 cs hirr hall3 (by omega) (by omega))
  have heqY : ∀ y, y ∉ D → χ.colour y = χ.colour j →
      2 * x y = ∑ u ∈ Finset.univ.filter (fun u => (coxeterGraph M).Adj y u), x u := by
    intro y hyD hyY
    have h := horth y hyD hyY
    rw [form_simple_apply_t21 hall3 y x] at h
    linarith
  have hsumj : ∑ u ∈ Finset.univ.filter (fun u => (coxeterGraph M).Adj j u), x u = 1 := by
    rw [form_simple_apply_t21 hall3 j x, hsupp j hjD] at hpair
    linarith
  obtain ⟨n, hn, hn0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsumj]; norm_num : ∑ u ∈
    Finset.univ.filter (fun u => (coxeterGraph M).Adj j u), x u ≠ 0)
  have hjn : (coxeterGraph M).Adj j n := (Finset.mem_filter.mp hn).2
  have hn1 : x n = 1 := by
    have hle : x n ≤ 1 := calc
      x n ≤ ∑ u ∈ Finset.univ.filter (fun u => (coxeterGraph M).Adj j u), x u :=
          Finset.single_le_sum (fun u _ => hnn u) hn
      _ = 1 := hsumj
    have h1 : (1 : ℤ) ≤ z n := by
      have h0 : z n ≠ 0 := fun h => hn0 (by rw [hz n, h]; simp)
      have := hzn n
      omega
    have h1' : (1 : ℝ) ≤ x n := by
      rw [hz n]
      exact_mod_cast h1
    linarith
  have hnY : χ.colour n ≠ χ.colour j := fun h => hcol j n hjn h.symm
  have hnD : n ∉ D := fun h => hnY (hDY n h)
  have hS1 : ∀ v, x v ≠ 0 → G'.Reachable n v := by
    intro v hv
    have hr := hconn.preconnected ⟨n, hn0⟩ ⟨v, hv⟩
    let φ : (coxeterGraph M).induce {i | x i ≠ 0} →g G' :=
      { toFun := Subtype.val
        map_rel' := fun {a b} h => (hG' a.1 b.1).2 ⟨h, fun ha => a.2 (hsupp a.1 ha),
          fun hb => b.2 (hsupp b.1 hb)⟩ }
    exact hr.map φ
  have hKD : ∀ v, G'.Reachable n v → v ∉ D := by
    intro v hv
    rw [SimpleGraph.reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => exact hnD
    | tail _ hadj _ => exact ((hG' _ _).1 hadj).2.2
  have hS2 : ∀ v, G'.Reachable n v →
      (χ.colour v ≠ χ.colour j → Odd (z v)) ∧
      (χ.colour v = χ.colour j → ∃ u1 u2, u1 ≠ u2 ∧
        Finset.univ.filter (fun u => (coxeterGraph M).Adj v u) = {u1, u2} ∧ Odd (z u1) ∧ Odd (z u2)) := by
    intro v hv
    rw [SimpleGraph.reachable_iff_reflTransGen] at hv
    induction hv with
    | refl =>
      refine ⟨fun _ => ?_, fun h => absurd h hnY⟩
      have h1 : z n = 1 := by
        have h := hz n
        rw [hn1] at h
        exact_mod_cast h.symm
      rw [h1]
      exact odd_one
    | @tail a w _ hadj ih =>
      have hadj' := (hG' a w).1 hadj
      have hcaw := hcol a w hadj'.1
      by_cases hwY : χ.colour w = χ.colour j
      · have haY : χ.colour a ≠ χ.colour j := fun h => hcaw (h.trans hwY.symm)
        have hoa := ih.1 haY
        refine ⟨fun h => absurd hwY h, fun _ => ?_⟩
        have hwc : w ≠ c := fun h => hcY (h ▸ hwY)
        have hd := hdeg w hwc
        have ha_mem : a ∈ Finset.univ.filter (fun u => (coxeterGraph M).Adj w u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj'.1.symm⟩
        have heq := heqY w hadj'.2.2 hwY
        have hpos : 0 < (Finset.univ.filter (fun u => (coxeterGraph M).Adj w u)).card :=
          Finset.card_pos.mpr ⟨a, ha_mem⟩
        rcases (show (Finset.univ.filter (fun u => (coxeterGraph M).Adj w u)).card = 1 ∨
            (Finset.univ.filter (fun u => (coxeterGraph M).Adj w u)).card = 2 by omega) with h1 | h2
        · exfalso
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
          rw [hu] at heq ha_mem
          rw [Finset.sum_singleton] at heq
          have hau : a = u := Finset.mem_singleton.mp ha_mem
          rw [← hau] at heq
          have h2z : 2 * z w = z a := by
            have h' : (2 : ℝ) * (z w : ℝ) = (z a : ℝ) := by rw [← hz w, ← hz a]; exact heq
            exact_mod_cast h'
          obtain ⟨k, hk⟩ := hoa
          omega
        · obtain ⟨u1, u2, hne, hu⟩ := Finset.card_eq_two.mp h2
          rw [hu] at heq ha_mem
          rw [Finset.sum_pair hne] at heq
          have h2z : 2 * z w = z u1 + z u2 := by
            have h' : (2 : ℝ) * (z w : ℝ) = (z u1 : ℝ) + (z u2 : ℝ) := by
              rw [← hz w, ← hz u1, ← hz u2]; exact heq
            exact_mod_cast h'
          refine ⟨u1, u2, hne, hu, ?_⟩
          rcases Finset.mem_insert.mp ha_mem with h | h
          · rw [h] at hoa
            refine ⟨hoa, ?_⟩
            obtain ⟨k, hk⟩ := hoa
            exact ⟨z w - k - 1, by omega⟩
          · rw [Finset.mem_singleton.mp h] at hoa
            refine ⟨?_, hoa⟩
            obtain ⟨k, hk⟩ := hoa
            exact ⟨z w - k - 1, by omega⟩
      · have haY : χ.colour a = χ.colour j := by
          revert hcaw hwY
          generalize χ.colour a = p
          generalize χ.colour w = q
          generalize χ.colour j = r
          cases p <;> cases q <;> cases r <;> simp
        refine ⟨fun _ => ?_, fun h => absurd h hwY⟩
        obtain ⟨u1, u2, -, hu, ho1, ho2⟩ := ih.2 haY
        have hw_mem : w ∈ Finset.univ.filter (fun u => (coxeterGraph M).Adj a u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj'.1⟩
        rw [hu] at hw_mem
        rcases Finset.mem_insert.mp hw_mem with h | h
        · rw [h]; exact ho1
        · rw [Finset.mem_singleton.mp h]; exact ho2
  by_cases hA : G'.Reachable n c ∧ ∀ a, (coxeterGraph M).Adj c a → a ∉ D
  ·
    exfalso
    obtain ⟨hcK, hcD⟩ := hA
    have hY : ∀ a, (coxeterGraph M).Adj c a → χ.colour a = χ.colour j := by
      intro a hca
      have h1 := hcol c a hca
      revert h1 hcY
      generalize χ.colour a = p
      generalize χ.colour c = q
      generalize χ.colour j = r
      cases p <;> cases q <;> cases r <;> simp
    have hsec : ∀ a, (coxeterGraph M).Adj c a → ∃ a', (coxeterGraph M).Adj a a' ∧ a' ≠ c := by
      intro a hca
      have haK : G'.Reachable n a :=
        hcK.trans ((hG' c a).2 ⟨hca, hKD c hcK, hcD a hca⟩).reachable
      obtain ⟨u1, u2, hne, hu, -, -⟩ := (hS2 a haK).2 (hY a hca)
      have hu1 : u1 ∈ Finset.univ.filter (fun u => (coxeterGraph M).Adj a u) := by rw [hu]; simp
      have hu2 : u2 ∈ Finset.univ.filter (fun u => (coxeterGraph M).Adj a u) := by rw [hu]; simp
      by_cases h1 : u1 = c
      · exact ⟨u2, (Finset.mem_filter.mp hu2).2, fun h => hne (h1.trans h.symm)⟩
      · exact ⟨u1, (Finset.mem_filter.mp hu1).2, h1⟩
    obtain ⟨a1, a2, a3, h12, h13, h23, hN⟩ := Finset.card_eq_three.mp hc3
    have hm : ∀ a, a ∈ Finset.univ.filter (fun u => (coxeterGraph M).Adj c u) → (coxeterGraph M).Adj c a :=
      fun a h => (Finset.mem_filter.mp h).2
    have ha1 : (coxeterGraph M).Adj c a1 := hm a1 (by rw [hN]; simp)
    have ha2 : (coxeterGraph M).Adj c a2 := hm a2 (by rw [hN]; simp)
    have ha3 : (coxeterGraph M).Adj c a3 := hm a3 (by rw [hN]; simp)
    obtain ⟨b1, hb1, hb1c⟩ := hsec a1 ha1
    obtain ⟨b2, hb2, hb2c⟩ := hsec a2 ha2
    obtain ⟨b3, hb3, hb3c⟩ := hsec a3 ha3
    have hT : (coxeterGraph M).IsTree := ⟨hirr.2, F16.Glue.coxeterGraph_isAcyclic cs⟩
    have hab : ∀ a a' b, (coxeterGraph M).Adj c a → (coxeterGraph M).Adj c a' → (coxeterGraph M).Adj a' b →
        a ≠ b := by
      intro a a' b hca hca' ha'b h
      rw [h] at hca
      exact hcol a' b ha'b ((hY a' hca').trans (hY b hca).symm)
    have hbb : ∀ a a' b b', (coxeterGraph M).Adj c a → (coxeterGraph M).Adj c a' → (coxeterGraph M).Adj a b →
        (coxeterGraph M).Adj a' b' → b ≠ c → a ≠ a' → b ≠ b' := by
      intro a a' b b' hca hca' hab' ha'b' hbc haa' h
      rw [← h] at ha'b'
      exact haa' (tree_two_paths_t21 _ hT hca hab' hca' ha'b' hbc)
    exact F25.arm1 cs ![c, a1, b1, a2, b2, a3, b3]
      (inj7_t21 ha1.ne hb1c.symm ha2.ne hb2c.symm ha3.ne hb3c.symm
        hb1.ne h12 (hab a1 a2 b2 ha1 ha2 hb2) h13 (hab a1 a3 b3 ha1 ha3 hb3)
        (hab a2 a1 b1 ha2 ha1 hb1).symm (hbb a1 a2 b1 b2 ha1 ha2 hb1 hb2 hb1c h12)
        (hab a3 a1 b1 ha3 ha1 hb1).symm (hbb a1 a3 b1 b3 ha1 ha3 hb1 hb3 hb1c h13)
        hb2.ne h23 (hab a2 a3 b3 ha2 ha3 hb3)
        (hab a3 a2 b2 ha3 ha2 hb2).symm (hbb a2 a3 b2 b3 ha2 ha3 hb2 hb3 hb2c h23)
        hb3.ne)
      ⟨ha1, hb1, ha2, hb2, ha3, hb3⟩
  ·
    have hdeg' : ∀ v, G'.Reachable n v → (Finset.univ.filter (G'.Adj v)).card ≤ 2 := by
      intro v hv
      by_cases hvc : v = c
      · rw [hvc] at hv ⊢
        have hA' : ∃ a, (coxeterGraph M).Adj c a ∧ a ∈ D := by
          by_contra h
          exact hA ⟨hv, fun a hca haD => h ⟨a, hca, haD⟩⟩
        obtain ⟨a, hca, haD⟩ := hA'
        have hsub : Finset.univ.filter (G'.Adj c) ⊆
            (Finset.univ.filter (fun u => (coxeterGraph M).Adj c u)).erase a := by
          intro u hu
          have h := (hG' c u).1 (Finset.mem_filter.mp hu).2
          exact Finset.mem_erase.mpr ⟨fun h' => h.2.2 (h' ▸ haD),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩⟩
        have h := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩), hc3] at h
        omega
      · have hsub : Finset.univ.filter (G'.Adj v) ⊆ Finset.univ.filter (fun u => (coxeterGraph M).Adj v u) := by
          intro u hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hG' v u).1 (Finset.mem_filter.mp hu).2).1⟩
        exact (Finset.card_le_card hsub).trans (hdeg v hvc)
    have hxx : F16.CoxeterMatrix.geometricForm M x x = 1 := F73.RootApi.form_root_self cs hx.1
    have hN := norm4_t21 hall3 G' (fun i u h => ((hG' i u).1 h).1) x (fun i u hiu hn' => by
      by_cases hi : i ∈ D
      · rw [hsupp i hi, zero_mul]
      · by_cases hu : u ∈ D
        · rw [hsupp u hu, mul_zero]
        · exact absurd ((hG' i u).2 ⟨hiu, hi, hu⟩) hn')
    rw [hxx] at hN
    have hdegR : ∀ i, (∑ u, (if G'.Adj i u then (1 : ℝ) else 0)) =
        ((Finset.univ.filter (G'.Adj i)).card : ℝ) := by
      intro i
      rw [Finset.sum_boole]
    have hT0 : ∀ i, 0 ≤ (4 - 2 * ∑ u, (if G'.Adj i u then (1 : ℝ) else 0)) * x i ^ 2 := by
      intro i
      by_cases hi : x i = 0
      · rw [hi]
        simp
      · have hd := hdeg' i (hS1 i hi)
        rw [hdegR i]
        have h2 : ((Finset.univ.filter (G'.Adj i)).card : ℝ) ≤ 2 := by exact_mod_cast hd
        exact mul_nonneg (by linarith) (sq_nonneg _)
    have hleaf : ∀ m, G'.Reachable n m → (Finset.univ.filter (G'.Adj m)).card ≤ 1 → 1 ≤ x m ^ 2 := by
      intro m hm hd
      have hmY : χ.colour m ≠ χ.colour j := by
        intro hmY
        obtain ⟨u1, u2, hne, hu, -, -⟩ := (hS2 m hm).2 hmY
        have hmD := hKD m hm
        have hsub : ({u1, u2} : Finset B) ⊆ Finset.univ.filter (G'.Adj m) := by
          intro u hu'
          have hu'' : u ∈ Finset.univ.filter (fun u => (coxeterGraph M).Adj m u) := by rw [hu]; exact hu'
          have hmu := (Finset.mem_filter.mp hu'').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hG' m u).2 ⟨hmu, hmD, fun huD => ?_⟩⟩
          exact hcol m u hmu (hmY.trans (hDY u huD).symm)
        have h := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at h
        omega
      obtain ⟨k, hk⟩ := (hS2 m hm).1 hmY
      have h0 : 1 ≤ z m := by
        have := hzn m
        omega
      have h1 : (1 : ℤ) ≤ z m ^ 2 := by nlinarith
      rw [hz m]
      exact_mod_cast h1
    have hTleaf : ∀ m, G'.Reachable n m → (Finset.univ.filter (G'.Adj m)).card ≤ 1 →
        2 ≤ (4 - 2 * ∑ u, (if G'.Adj m u then (1 : ℝ) else 0)) * x m ^ 2 := by
      intro m hm hd
      have hl := hleaf m hm hd
      rw [hdegR m]
      have hd' : ((Finset.univ.filter (G'.Adj m)).card : ℝ) ≤ 1 := by exact_mod_cast hd
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - 2 * ((Finset.univ.filter (G'.Adj m)).card : ℝ))
        (by linarith : (0 : ℝ) ≤ x m ^ 2 - 1)]
    have hacyc : G'.IsAcyclic :=
      SimpleGraph.IsAcyclic.comap (G' := coxeterGraph M) ⟨id, fun h => ((hG' _ _).1 h).1⟩ (fun a b h => h)
        (F16.Glue.coxeterGraph_isAcyclic cs)
    have hcolG : ∀ u v, G'.Adj u v → χ.colour u ≠ χ.colour v := fun u v h => hcol u v ((hG' u v).1 h).1
    obtain ⟨m1, hm1, hmax1, hd1⟩ := far_leaf_t21 G' hacyc χ.colour hcolG n
    have hsum4 : 4 ≤ ∑ i, (4 - 2 * ∑ u, (if G'.Adj i u then (1 : ℝ) else 0)) * x i ^ 2 := by
      rcases Nat.lt_or_ge (Finset.univ.filter (G'.Adj m1)).card 1 with h0 | h1
      · have hc0 : (Finset.univ.filter (G'.Adj m1)).card = 0 := by omega
        have hs := Finset.single_le_sum (f := fun i => (4 - 2 * ∑ u, (if G'.Adj i u then (1 : ℝ) else 0)) * x i ^ 2)
          (fun i _ => hT0 i) (Finset.mem_univ m1)
        have hl := hleaf m1 hm1 (by omega)
        rw [hdegR m1, hc0] at hs
        push_cast at hs
        nlinarith
      · have hc1 : (Finset.univ.filter (G'.Adj m1)).card = 1 := by omega
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
        have hpadj : G'.Adj m1 p := by
          have hpm : p ∈ Finset.univ.filter (G'.Adj m1) := by rw [hp]; exact Finset.mem_singleton_self p
          exact (Finset.mem_filter.mp hpm).2
        obtain ⟨m2, hm2, hmax2, hd2⟩ := far_leaf_t21 G' hacyc χ.colour hcolG m1
        have hne : m1 ≠ m2 := by
          intro h
          have h' := hmax2 p hpadj.reachable
          rw [← h, SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hpadj] at h'
          omega
        have hT1 := hTleaf m1 hm1 hd1
        have hT2 := hTleaf m2 (hm1.trans hm2) hd2
        have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {m1, m2})
          (f := fun i => (4 - 2 * ∑ u, (if G'.Adj i u then (1 : ℝ) else 0)) * x i ^ 2) (fun i _ _ => hT0 i)
        rw [Finset.sum_pair hne] at hs
        linarith
    have hEnn : ∀ i, 0 ≤ ∑ u, (if G'.Adj i u then (x i - x u) ^ 2 else 0) := fun i =>
      Finset.sum_nonneg (fun u _ => by split_ifs <;> positivity)
    have hE0 : ∑ i, ∑ u, (if G'.Adj i u then (x i - x u) ^ 2 else 0) = 0 := by
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hEnn i)
      linarith
    have hedge : ∀ i u, G'.Adj i u → x i = x u := by
      intro i u h
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hEnn i)).1 hE0 i (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => by split_ifs <;> positivity)).1 h1 u
        (Finset.mem_univ _)
      rw [ite_eq_left h] at h2
      have h3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
      linarith
    have hK1 : ∀ v, G'.Reachable n v → x v = 1 := by
      intro v hv
      rw [SimpleGraph.reachable_iff_reflTransGen] at hv
      induction hv with
      | refl => exact hn1
      | tail _ hadj ih => rw [← hedge _ _ hadj]; exact ih
    refine ⟨n, hjn, fun v => ⟨hK1 v, fun hv => ?_⟩⟩
    by_contra h
    exact hv (hS1 v h)

theorem three21 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ (c : B) (N : Finset B) (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj c b) (h3 : N.card = 3)
      (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3)
      (j : B) (D : Finset B) (hjD : j ∈ D) (hDY : ∀ i ∈ D, χ.colour i = χ.colour j)
      (b : Fin 3 → B →₀ ℝ) (hpos : ∀ k, b k ∈ positiveRoots cs)
      (hsupp : ∀ k, ∀ i ∈ D, b k i = 0)
      (horth : ∀ k l, k ≠ l → F16.CoxeterMatrix.geometricForm M (b k) (b l) = 0)
      (hfix : ∀ k, sig cs (prodOn cs χ (Finset.univ \ D) (χ.colour j)) (b k) = b k)
      (hpair : ∀ k, 2 * F16.CoxeterMatrix.geometricForm M (b k) (simpleRoot j) = -1)
      (hirr : IsIrreducible M)
      (hint : ∀ β ∈ roots cs, ∀ i, ∃ z : ℤ, β i = z)
      (hconnsupp : ∀ b ∈ roots cs, ((coxeterGraph M).induce {i | b i ≠ 0}).Connected),
      χ.colour j = χ.colour c := by
  classical
  intro c N hN h3 hall3 j D hjD hDY b hpos hsupp horth hfix hpair hirr hint hconnsupp
  by_contra hne
  have hcY : χ.colour c ≠ χ.colour j := fun h => hne h.symm
  let G' : SimpleGraph B :=
    { Adj := fun u v => (coxeterGraph M).Adj u v ∧ u ∉ D ∧ v ∉ D
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun u h => SimpleGraph.irrefl _ h.1⟩ }
  have hG' : ∀ u v, G'.Adj u v ↔ (coxeterGraph M).Adj u v ∧ u ∉ D ∧ v ∉ D := fun u v => Iff.rfl
  have hc3 : (Finset.univ.filter (fun u => (coxeterGraph M).Adj c u)).card = 3 := by
    have hNc : Finset.univ.filter (fun u => (coxeterGraph M).Adj c u) = N := by
      ext u
      simp [hN]
    rw [hNc, h3]
  have hroot : ∀ k, ∃ n, (coxeterGraph M).Adj j n ∧
      ∀ v, (G'.Reachable n v → b k v = 1) ∧ (¬ G'.Reachable n v → b k v = 0) := by
    intro k
    refine root_comp_t21 cs χ hirr hall3 c hc3 j D hjD hDY hcY G' hG' (b k) (hpos k) (hsupp k) ?_ ?_
      (hint (b k) (hpos k).1) (hconnsupp (b k) (hpos k).1)
    · intro y hyD hyY
      exact fix_orth_t21 cs χ D (χ.colour j) (b k) (hfix k) y hyD hyY
    · have h := hpair k
      rw [F16.Glue.geometricForm_comm] at h
      linarith
  choose n hn hval using hroot
  have heq : ∀ k l, n k = n l → b k = b l := by
    intro k l h
    ext v
    by_cases hv : G'.Reachable (n k) v
    · rw [(hval k v).1 hv, (hval l v).1 (h ▸ hv)]
    · rw [(hval k v).2 hv, (hval l v).2 (h ▸ hv)]
  have hdist : ∀ k l, k ≠ l → n k ≠ n l := by
    intro k l hkl h
    have h1 := horth k l hkl
    rw [heq k l h, F73.RootApi.form_root_self cs (hpos l).1] at h1
    norm_num at h1
  have hj3 : 3 ≤ (Finset.univ.filter (fun u => (coxeterGraph M).Adj j u)).card := by
    have hsub : ({n 0, n 1, n 2} : Finset B) ⊆ Finset.univ.filter (fun u => (coxeterGraph M).Adj j u) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn _⟩
    have hcard : ({n 0, n 1, n 2} : Finset B).card = 3 :=
      Finset.card_eq_three.mpr ⟨n 0, n 1, n 2, hdist 0 1 (by decide), hdist 0 2 (by decide),
        hdist 1 2 (by decide), rfl⟩
    calc 3 = ({n 0, n 1, n 2} : Finset B).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hjc := branch_unique_t21 cs hirr hall3 hj3 (by rw [hc3])
  exact hne (by rw [hjc])

end Gap

/-- Degree sums of a bipartitioned tree: each side sums to the number of edges, and edges + 1 = vertices. -/
theorem tree_counts_ext {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ) :
    ∑ v ∈ s, G.degree v = G.edgeFinset.card ∧ ∑ v ∈ t, G.degree v = G.edgeFinset.card ∧
      G.edgeFinset.card + 1 = s.card + t.card := by
  refine ⟨SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges h,
    SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' h, ?_⟩
  rw [hT.card_edgeFinset, ← Finset.card_union_of_disjoint (Finset.disjoint_coe.mp h.disjoint), hst,
    Finset.card_univ]

theorem deg_le_ext {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (k : ℕ) (hk : ∀ v ∈ s, G.degree v ≤ k) : ∑ v ∈ s, G.degree v ≤ k * s.card := by
  calc ∑ v ∈ s, G.degree v ≤ ∑ _v ∈ s, k := Finset.sum_le_sum hk
    _ = k * s.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem deg_eq_ext {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (k : ℕ) (hk : ∀ v ∈ s, G.degree v = k) : ∑ v ∈ s, G.degree v = k * s.card := by
  rw [Finset.sum_congr rfl hk, Finset.sum_const, smul_eq_mul, mul_comm]

theorem deg_split_ext {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (a : V) (ha : a ∈ s) :
    ∑ v ∈ s, G.degree v = G.degree a + ∑ v ∈ s.erase a, G.degree v ∧ (s.erase a).card + 1 = s.card :=
  ⟨(Finset.add_sum_erase s (fun v => G.degree v) ha).symm, Finset.card_erase_add_one ha⟩

/-- The two ends of an edge lie on opposite sides of a bipartition. -/
theorem bip_side_ext {V : Type} (G : SimpleGraph V) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t)
    {u v : V} (huv : G.Adj u v) : (u ∈ s → v ∈ t) ∧ (u ∈ t → v ∈ s) := by
  have hd := Finset.disjoint_left.mp (Finset.disjoint_coe.mp h.disjoint)
  rcases h.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨fun _ => hv, fun hut => absurd hut (hd hu)⟩
  · exact ⟨fun hus => absurd hu (hd hus), fun _ => hv⟩

/-- In a tree with a vertex of positive degree, every vertex has positive degree. -/
theorem tree_degree_pos_ext {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c v : V) (hc : 0 < G.degree c) : 0 < G.degree v := by
  by_cases hvc : v = c
  · rw [hvc]
    exact hc
  · exact SimpleGraph.Reachable.degree_pos_left hvc (hT.connected.preconnected v c)

/-- In a tree, two paths `c - a - x` and `c - b - x` (with `x ≠ c`) have the same middle vertex. -/
theorem tree_two_paths_ext {V : Type} (G : SimpleGraph V) (hT : G.IsTree) {c a b x : V}
    (hca : G.Adj c a) (hax : G.Adj a x) (hcb : G.Adj c b) (hbx : G.Adj b x) (hxc : x ≠ c) : a = b := by
  classical
  have hp1 : (SimpleGraph.Walk.cons hca (SimpleGraph.Walk.cons hax SimpleGraph.Walk.nil)).IsPath := by
    simp [hca.ne, hax.ne, Ne.symm hxc]
  have hp2 : (SimpleGraph.Walk.cons hcb (SimpleGraph.Walk.cons hbx SimpleGraph.Walk.nil)).IsPath := by
    simp [hcb.ne, hbx.ne, Ne.symm hxc]
  have he := (hT.isAcyclic.subsingleton_path c x).elim ⟨_, hp1⟩ ⟨_, hp2⟩
  have hs := congrArg (fun p : G.Path c x => p.1.support) he
  simpa using hs

set_option maxHeartbeats 1000000 in
/-- Seven pairwise distinct values give an injective `Fin 7`-tuple. -/
theorem inj7_ext {V : Type} {c a a' b b' d d' : V}
    (h01 : c ≠ a) (h02 : c ≠ a') (h03 : c ≠ b) (h04 : c ≠ b') (h05 : c ≠ d) (h06 : c ≠ d')
    (h12 : a ≠ a') (h13 : a ≠ b) (h14 : a ≠ b') (h15 : a ≠ d) (h16 : a ≠ d')
    (h23 : a' ≠ b) (h24 : a' ≠ b') (h25 : a' ≠ d) (h26 : a' ≠ d')
    (h34 : b ≠ b') (h35 : b ≠ d) (h36 : b ≠ d') (h45 : b' ≠ d) (h46 : b' ≠ d') (h56 : d ≠ d') :
    Function.Injective ![c, a, a', b, b', d, d'] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first
    | exact absurd hij ‹_›
    | exact absurd hij.symm ‹_›

theorem path24 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
      (hdeg : ∀ v, G.degree v ≤ 2),
      |(t.card : ℤ) - s.card| ≤ 1 := by
  intro V _ _ G _ hT s t h hst hdeg
  obtain ⟨hs, ht, hE⟩ := tree_counts_ext G hT s t h hst
  have h1 := deg_le_ext G s 2 (fun v _ => hdeg v)
  have h2 := deg_le_ext G t 2 (fun v _ => hdeg v)
  rw [abs_le]
  constructor <;> omega

theorem two24 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
      (c : V) (hc : G.degree c = 3) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2),
      (t.card : ℤ) - s.card ≤ 2 ∧
        ((t.card : ℤ) - s.card = 2 ↔ c ∈ s ∧ ∀ v, G.degree v = 1 → v ∈ t) := by
  intro V _ _ G _ hT s t h hst c hc hdeg
  obtain ⟨hs, ht, hE⟩ := tree_counts_ext G hT s t h hst
  have hpos : ∀ v, 0 < G.degree v := fun v => tree_degree_pos_ext G hT c v (by omega)
  have hdj := Finset.disjoint_left.mp (Finset.disjoint_coe.mp h.disjoint)
  have hmem : ∀ v, v ∈ s ∨ v ∈ t := fun v =>
    Finset.mem_union.mp (by rw [hst]; exact Finset.mem_univ v)
  have hct_bound : c ∈ t → ∑ v ∈ s, G.degree v ≤ 2 * s.card := fun hct =>
    deg_le_ext G s 2 (fun v hv => hdeg v (fun hvc => hdj hv (by rw [hvc]; exact hct)))
  have hcs_bound : ∑ v ∈ s.erase c, G.degree v ≤ 2 * (s.erase c).card :=
    deg_le_ext G (s.erase c) 2 (fun v hv => hdeg v (Finset.ne_of_mem_erase hv))
  refine ⟨?_, ?_⟩
  · rcases hmem c with hcs | hct
    · obtain ⟨h1, h1'⟩ := deg_split_ext G s c hcs
      omega
    · have h3 := hct_bound hct
      omega
  · constructor
    · intro h2
      rcases hmem c with hcs | hct
      · refine ⟨hcs, fun v hv => ?_⟩
        rcases hmem v with hvs | hvt
        · exfalso
          have hvc : v ≠ c := by
            intro hvc
            rw [hvc] at hv
            omega
          have hv' : v ∈ s.erase c := Finset.mem_erase.mpr ⟨hvc, hvs⟩
          obtain ⟨h1, h1'⟩ := deg_split_ext G s c hcs
          obtain ⟨h4, h4'⟩ := deg_split_ext G (s.erase c) v hv'
          have h5 := deg_le_ext G ((s.erase c).erase v) 2
            (fun w hw => hdeg w (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)))
          omega
        · exact hvt
      · exfalso
        have h3 := hct_bound hct
        omega
    · rintro ⟨hcs, hleaf⟩
      obtain ⟨h1, h1'⟩ := deg_split_ext G s c hcs
      have h3 : ∑ v ∈ s.erase c, G.degree v = 2 * (s.erase c).card := by
        refine deg_eq_ext G (s.erase c) 2 (fun v hv => ?_)
        have hvc := Finset.ne_of_mem_erase hv
        have hvs := Finset.mem_of_mem_erase hv
        have h6 := hdeg v hvc
        have h7 := hpos v
        by_contra hne
        exact hdj hvs (hleaf v (by omega))
      omega

theorem centre24 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
      (c : V) (hc : G.degree c = 3) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2) (hct : c ∈ t)
      (h222 : ∀ f : Fin 7 → V, Function.Injective f →
        ¬ (G.Adj (f 0) (f 1) ∧ G.Adj (f 1) (f 2) ∧ G.Adj (f 0) (f 3) ∧ G.Adj (f 3) (f 4) ∧
          G.Adj (f 0) (f 5) ∧ G.Adj (f 5) (f 6))),
      (t.card : ℤ) - s.card ≤ 0 := by
  intro V _ _ G _ hT s t h hst c hc hdeg hct h222
  obtain ⟨hs, ht, hE⟩ := tree_counts_ext G hT s t h hst
  have hdj := Finset.disjoint_left.mp (Finset.disjoint_coe.mp h.disjoint)
  have hsc : ∀ v ∈ s, v ≠ c := fun v hv hvc => hdj hv (by rw [hvc]; exact hct)
  by_cases hleaf : ∃ v ∈ s, G.degree v ≤ 1
  · obtain ⟨v0, hv0s, hv0⟩ := hleaf
    obtain ⟨h1, h1'⟩ := deg_split_ext G s v0 hv0s
    have h2 := deg_le_ext G (s.erase v0) 2 (fun w hw => hdeg w (hsc w (Finset.mem_of_mem_erase hw)))
    omega
  · exfalso
    push_neg at hleaf
    have hdeg2 : ∀ v ∈ s, G.degree v = 2 := fun v hv => by
      have h1 := hdeg v (hsc v hv)
      have h2 := hleaf v hv
      omega
    have hc3 : (G.neighborFinset c).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hc
    obtain ⟨a, b, d, hab, had, hbd, hN⟩ := Finset.card_eq_three.mp hc3
    have hadjN : ∀ x, x ∈ G.neighborFinset c → G.Adj c x := fun x hx => by
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact hx
    have ha : G.Adj c a := hadjN a (by rw [hN]; simp)
    have hb : G.Adj c b := hadjN b (by rw [hN]; simp)
    have hd : G.Adj c d := hadjN d (by rw [hN]; simp)
    have hnb : ∀ x, G.Adj c x → ∃ x', G.Adj x x' ∧ x' ≠ c ∧ x ∈ s ∧ x' ∈ t := by
      intro x hcx
      have hxs : x ∈ s := (bip_side_ext G s t h hcx).2 hct
      have h2 : 1 < (G.neighborFinset x).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 x hxs]
        norm_num
      obtain ⟨x', hx'N, hx'c⟩ := Finset.exists_mem_ne h2 c
      rw [SimpleGraph.mem_neighborFinset] at hx'N
      exact ⟨x', hx'N, hx'c, hxs, (bip_side_ext G s t h hx'N).1 hxs⟩
    obtain ⟨a', haa', ha'c, has, ha't⟩ := hnb a ha
    obtain ⟨b', hbb', hb'c, hbs, hb't⟩ := hnb b hb
    obtain ⟨d', hdd', hd'c, hds, hd't⟩ := hnb d hd
    have hne : ∀ x y, x ∈ s → y ∈ t → x ≠ y := fun x y hx hy hxy => hdj hx (by rw [hxy]; exact hy)
    have n1 : c ≠ a := ha.ne
    have n2 : c ≠ b := hb.ne
    have n3 : c ≠ d := hd.ne
    have n4 : a ≠ a' := haa'.ne
    have n5 : b ≠ b' := hbb'.ne
    have n6 : d ≠ d' := hdd'.ne
    have n7 : a ≠ b' := hne a b' has hb't
    have n8 : a ≠ d' := hne a d' has hd't
    have n9 : b ≠ a' := hne b a' hbs ha't
    have n10 : b ≠ d' := hne b d' hbs hd't
    have n11 : d ≠ a' := hne d a' hds ha't
    have n12 : d ≠ b' := hne d b' hds hb't
    have n13 : a' ≠ b' := fun he =>
      hab (tree_two_paths_ext G hT ha haa' hb (by rw [he]; exact hbb') ha'c)
    have n14 : a' ≠ d' := fun he =>
      had (tree_two_paths_ext G hT ha haa' hd (by rw [he]; exact hdd') ha'c)
    have n15 : b' ≠ d' := fun he =>
      hbd (tree_two_paths_ext G hT hb hbb' hd (by rw [he]; exact hdd') hb'c)
    exact h222 ![c, a, a', b, b', d, d']
      (inj7_ext n1 (Ne.symm ha'c) n2 (Ne.symm hb'c) n3 (Ne.symm hd'c) n4 hab n7 had n8 (Ne.symm n9) n13
        (Ne.symm n11) n14 n5 hbd n10 (Ne.symm n12) n15 n6)
      ⟨ha, haa', hb, hbb', hd, hdd'⟩

end Ext

end F77
