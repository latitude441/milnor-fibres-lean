/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.StratumTranslate
public import Library.MilnorLevels.WordFaces
public import Library.MilnorTools.TriangularOfRegions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Faces of the m-cluster complex and subwords, counted by type

HAND PROOF. (1) The vectors of a face of `CPF^(m)(W)` are linearly independent, so the span of a face, and of each translate of it, has as dimension the number of its elements (`finrankPF`, `spanPF`). (2) The span of a face `f`, moved by
the product of the first colour class, is the fixed space of `(product of f)^(-1) c`; here the product of a face is the product of its reflections in the word order (`wordSpan`). (3) The coloured roots are in bijection with the
positions of the word of reflections of the level `m`, and a set of coloured roots is a face if and only if the reflections at its positions multiply in the right way. So the number of the faces of a given type is the number of the
subwords of this type, for all faces and for the positive faces (`wordTypeCounts`). The word belongs to the opposite colouring of the nodes.

FIDELITY. This is a support file; it states no printed result.
-/

namespace HXP1BLC2Aux

open F1 F16 F16.Glue FUSS P1OF P1BLK P1C53B P1BLC

open scoped BigOperators

set_option maxHeartbeats 1200000

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

section Geometry

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => B →₀ ℝ

local notation "Λ" => V × ℕ

local notation "σ" => CoxeterSystem.geometricRepresentation cs

private theorem spanPF (f : Finset Λ) (u : W) :
    spanPts (pf χ f u) = Submodule.span ℝ (Set.range fun a : f => σ u (lamL χ a.1)) := by
  classical
  unfold spanPts
  apply congrArg (Submodule.span ℝ)
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.1 (Finset.mem_coe.1 hx)
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hv
    exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact Finset.mem_coe.2 (P1FCP.mem_image_any.2 ⟨_, P1FCP.mem_image_any.2 ⟨a, a.property, rfl⟩, rfl⟩)

private theorem finrankPF (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {f : Finset Λ} (hf : f ∈ gammaP χ m) (u : W) :
    Module.finrank ℝ (spanPts (pf χ f u)) = f.card := by
  have hf' := (P1L44S.unitProof_P1L44S B W M cs hir χ m hm).1 f hf
  have h : LinearIndependent ℝ (fun a : f => σ u (lamL χ a.1)) :=
    hf'.map' (σ u) (LinearMap.ker_eq_bot.mpr (geometricRepresentation_apply_injective cs u))
  rw [spanPF, finrank_span_eq_card h]
  simp

private theorem memFix (w : W) (x : V) : x ∈ PRINTBR.fixSp cs w ↔ σ w x = x := by
  change x ∈ LinearMap.ker (σ w - LinearMap.id) ↔ _
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

end Geometry

section FaceCounts

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "Space" => Submodule ℝ (B →₀ ℝ)

local notation "Λ" => (B →₀ ℝ) × ℕ

local notation "Face" => Finset (FussVtx B)

local notation "Block" => Finset Face

local notation "σ" => CoxeterSystem.geometricRepresentation cs

open Classical in
private theorem spanShift (f : Finset Λ) (u : W) :
    spanPts (pf χ f u) = (spanPts (pf χ f 1)).map (σ u) := by
  rw [spanPF, spanPF, Submodule.map_span, ← Set.range_comp]
  simp only [geometricRepresentation_one_apply] <;> rfl

private noncomputable def labelTypeCount (L : Finset (Finset Λ)) (Y : Space) : ℕ := by
  classical
  exact (L.filter (fun f => P2L2.SameType cs Y (spanPts (pf χ f 1)))).card

open Classical in
private theorem labelCount_image {ι : Type} [Fintype ι] (e : ι → Λ) (inj : Function.Injective e)
    (L : Finset (Finset Λ)) (P : Finset ι → Prop) (Y : Space)
    (lift : ∀ s ∈ L, ∀ a ∈ s, ∃ i, e i = a)
    (test : ∀ f : Finset ι, (f.image e ∈ L ∧ P2L2.SameType cs Y (spanPts (pf χ (f.image e) 1))) ↔ P f) :
    labelTypeCount cs χ L Y = {f | P f}.ncard := by
  classical
  let A := (Finset.univ : Finset (Finset ι)).filter P
  let T := L.filter fun s => P2L2.SameType cs Y (spanPts (pf χ s 1))
  have image_eq : A.image (fun f => f.image e) = T := by
    ext s
    constructor
    · intro hs
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hs
      exact Finset.mem_filter.2 ((test f).2 (Finset.mem_filter.1 hf).2)
    · intro hs
      obtain ⟨hsL, ht⟩ := Finset.mem_filter.1 hs
      let f := Finset.univ.filter fun i => e i ∈ s
      have he : f.image e = s := by
        ext a
        constructor
        · intro h
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
          exact (Finset.mem_filter.1 hi).2
        · intro ha
          obtain ⟨i, rfl⟩ := lift s hsL a ha
          exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩
      exact Finset.mem_image.2 ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, (test f).1 (he ▸ ⟨hsL, ht⟩)⟩, he⟩
  have hA : (A : Set (Finset ι)) = {f | P f} := by ext f; simp [A]
  change T.card = _
  rw [← hA, Set.ncard_coe_finset, ← image_eq, Finset.card_image_of_injective _ (Finset.image_injective inj)]

open Classical in
private theorem wordSpan (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    (e : Fin (P2L2.word (P1T51B.swapC χ) m).length → Λ) (inj : Function.Injective e)
    (root : ∀ k, (e k).1 ∈ roots cs)
    (letter : ∀ k, rootRefl cs (e k).1 = ((P2L2.word (P1T51B.swapC χ) m).get k).2)
    (f : Finset (Fin (P2L2.word (P1T51B.swapC χ) m).length))
    (hf : P2L2.IsFace (P1T51B.swapC χ) m f) (hl : f.image e ∈ gammaP χ m) :
    spanPts (pf χ (f.image e) ((P1T51B.swapC χ).prod false)) =
      PRINTBR.fixSp cs ((P2L2.prodL (P1T51B.swapC χ) m f)⁻¹ * PRINTBR.coxC (P1T51B.swapC χ)) := by
  classical
  let ψ := P1T51B.swapC χ
  let w := P2L2.word ψ m
  let ks := (List.finRange w.length).filter (fun k => decide (k ∈ f))
  let rs := ks.map fun k => (e k).1
  have mem (k : Fin w.length) : k ∈ ks ↔ k ∈ f := by simp [ks]
  have hr : ∀ r ∈ rs, r ∈ roots cs := by
    intro r h
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 h
    exact root k
  have hp : (rs.map (rootRefl cs)).prod = P2L2.prodL ψ m f := by
    change ((ks.map _).map _).prod = (ks.map _).prod
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun k _ => letter k)
  have hlen : rs.length = f.card := by
    have eqs : ks.toFinset = f := by ext k; simpa using mem k
    rw [← eqs, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    exact List.length_map _
  have pair := (HXP2WFRAux.reduced_prefix_iff_ordered_pairings cs ψ rs hr).1
    (by rw [hp, hlen]; exact hf)
  have frame (a : Λ) : σ (ψ.prod false) (lamL χ a) = -F16.xv ψ a.1 := by
    have neg : TWU.lamV ψ a.1 = -TWU.lamV χ a.1 := by
      unfold TWU.lamV
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases hc : χ.colour i <;> simp [ψ, P1T51B.swapC, TWU.epsCol, hc]
    have eqv := congrArg (σ (ψ.prod false)) (LD1Aux.lam_eq_cw_xv cs ψ a.1)
    rw [neg, map_neg, LD1Aux.colour_twice] at eqv
    exact neg_eq_iff_eq_neg.mp eqv
  apply Submodule.eq_of_le_of_finrank_le
  · rw [spanPF, Submodule.span_le, Set.range_subset_iff]
    intro a
    obtain ⟨k, hk, he⟩ := Finset.mem_image.1 a.property
    rw [← he, frame]
    apply Submodule.neg_mem
    apply (memFix cs _ _).2
    have fix := F48.Bw39.fix_xv cs ψ rs hr pair (e k).1
      (List.mem_map.2 ⟨k, (mem k).2 hk, rfl⟩)
    rw [hp] at fix
    change σ ((P2L2.prodL ψ m f)⁻¹ * (ψ.prod true * ψ.prod false)) _ = _
    rw [geometricRepresentation_mul_apply, ← fix, geometricRepresentation_inv_apply_apply]
  · rw [finrankPF cs χ hir hm hl, Finset.card_image_of_injective _ inj]
    have hcox : PRINTBR.reflLen cs (PRINTBR.coxC ψ) = Fintype.card B := F48.Ncc.reflLength_cox cs ψ
    have hcar := F48.RlApi.reflLength_add_finrank_ker cs ((P2L2.prodL ψ m f)⁻¹ * PRINTBR.coxC ψ)
    change PRINTBR.reflLen cs ((P2L2.prodL ψ m f)⁻¹ * PRINTBR.coxC ψ) +
      Module.finrank ℝ (PRINTBR.fixSp cs ((P2L2.prodL ψ m f)⁻¹ * PRINTBR.coxC ψ)) = Fintype.card B at hcar
    obtain ⟨hred, hnc⟩ := hf
    change PRINTBR.reflLen cs (P2L2.prodL ψ m f) + PRINTBR.reflLen cs ((P2L2.prodL ψ m f)⁻¹ * PRINTBR.coxC ψ) =
      PRINTBR.reflLen cs (PRINTBR.coxC ψ) at hnc
    change PRINTBR.reflLen cs (P2L2.prodL ψ m f) = f.card at hred
    change Module.finrank ℝ (PRINTBR.fixSp cs ((P2L2.prodL ψ m f)⁻¹ * PRINTBR.coxC ψ)) ≤ _
    omega

open Classical in
private theorem wordTypeCounts (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) (Y : Space) :
    labelTypeCount cs χ (gammaP χ m) Y = P2L3.Fall cs (P1T51B.swapC χ) Y m ∧
    labelTypeCount cs χ ((gammaP χ m).filter (fun s => ∀ a ∈ s, a.1 ∈ positiveRoots cs)) Y =
      P2L2.Fpos cs (P1T51B.swapC χ) Y m := by
  classical
  let Q : F18.CoxFactor := ⟨B, M, W, cs, P1T51B.swapC χ, hir⟩
  let w := P2L2.word Q.chi m
  obtain ⟨c, hc, ci, onto⟩ := HXP2WFRAux.word_vertex_codes Q m
  let e (k : Fin w.length) := HXFUSS.icode Q m (c k)
  have code (k) : HXFUSS.Cod Q m (e k) (c k) := HXFUSS.icode_cod Q m (hc k).1
  have decode (k) := HXFUSS.cod_code Q m (code k)
  have inj : Function.Injective e := fun i j he => ci (by rw [← decode i, ← decode j, he])
  have label (k) : e k ∈ labelsM cs m := (HXFUSS.mem_labels Q m hm).2 (decode k ▸ code k)
  have lift (s) (hs : s ∈ gammaP χ m) (a) (ha : a ∈ s) : ∃ k, e k = a := by
    have h := (HXFUSS.mem_labels Q m hm).1 (Finset.mem_powerset.1 (P1FCP.mem_filter_any.1 hs).1 ha)
    obtain ⟨k, he⟩ := onto _ (HXFUSS.cod_lab Q m h)
    exact ⟨k, (congrArg (HXFUSS.icode Q m) he).trans (HXFUSS.cod_icode Q m h)⟩
  have face (f : Finset (Fin w.length)) : P2L2.IsFace Q.chi m f ↔ f.image e ∈ gammaP χ m := by
    rw [P1MKB.gammaP_eq_gammaM_swap]
    change _ ↔ f.image e ∈ gammaM Q.chi m
    rw [HXP2WFRAux.word_face_iff_related Q m c hc ci f, HXFUSS.mem_gammaM]
    constructor
    · intro h
      refine ⟨fun a ha => ?_, fun a ha b hb hn => ?_⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 ha
        exact label k
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
        exact (HXFUSS.compat_rel Q m hm (code i) (code j) hn).2 (h i hi j hj (fun he => hn (congrArg e he)))
    · intro h i hi j hj hn
      exact (HXFUSS.compat_rel Q m hm (code i) (code j) (inj.ne hn)).1
        (h.2 _ (Finset.mem_image_of_mem e hi) _ (Finset.mem_image_of_mem e hj) (inj.ne hn))
  have pos (f : Finset (Fin w.length)) : P2L2.IsPos Q.chi m f ↔ ∀ a ∈ f.image e, a.1 ∈ positiveRoots cs := by
    have iffpos (k) : (e k).1 ∈ positiveRoots cs ↔
        (w.get k).1 ≠ 0 ∧ (w.get k).1 ≠ m * P2L2.hC Q.chi + 1 := by
      rw [← show HXFUSS.pos Q true (c k) = (w.get k).1 from congrArg Prod.fst (hc k).2]
      exact HXP2WFRAux.label_positive_iff_interior Q m (hc k).1
    constructor
    · intro h a ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
      exact (iffpos k).2 (h k hk)
    · intro h k hk
      exact (iffpos k).1 (h _ (Finset.mem_image_of_mem e hk))
  have letters (k : Fin w.length) : (e k).1 ∈ roots cs ∧ rootRefl cs (e k).1 = (w.get k).2 := by
    have hr := (HXFUSS.lab_pos Q m (hc k).1).1
    have he := congrArg Prod.snd (hc k).2
    by_cases hint : 1 ≤ (c k).2 ∧ (c k).2 ≤ m
    · simpa only [e, HXFUSS.icode, if_pos hint] using And.intro hr he
    · simp only [e, HXFUSS.icode, if_neg hint, neg_mem_roots_iff, F48.RootApi.rootRefl_neg cs hr]
      exact ⟨hr, he⟩
  have type (f : Finset (Fin w.length)) (hf : P2L2.IsFace Q.chi m f) :
      P2L2.SameType cs Y (spanPts (pf χ (f.image e) 1)) ↔
      P2L2.SameType cs Y (PRINTBR.fixSp cs ((P2L2.prodL Q.chi m f)⁻¹ * PRINTBR.coxC Q.chi)) := by
    have h := wordSpan cs χ hir hm e inj (fun k => (letters k).1) (fun k => (letters k).2) f hf ((face f).1 hf)
    rw [spanShift] at h
    rw [← h]
    exact (HXP2L6BSAux.st_tr cs Y _ _).symm
  constructor
  · apply labelCount_image cs χ e inj _ _ Y lift
    intro f
    rw [← face]
    exact and_congr_right fun hf => type f hf
  · apply labelCount_image cs χ e inj _ _ Y (fun s hs => lift s (P1FCP.mem_filter_any.1 hs).1)
    intro f
    rw [P1FCP.mem_filter_any, ← face, ← pos]
    constructor
    · rintro ⟨⟨hf, hp⟩, ht⟩
      exact ⟨hf, hp, (type f hf).1 ht⟩
    · rintro ⟨hf, hp, ht⟩
      exact ⟨⟨hf, hp⟩, (type f hf).2 ht⟩

end FaceCounts

end HXP1BLC2Aux
