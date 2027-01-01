/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Batteries.Tactic.OpenPrivate
public import Library.MilnorTools.MemFix
public import Library.MilnorTools.RelVanishIffInclusion
public import Library.MilnorTools.FaceOfCone
public import Library.MilnorTools.OldOfEarlier
public import Library.MilnorTools.QZeroSimple
public import Library.MilnorTools.ExistsAvoidingCover
public import Library.MilnorTools.ProjMemConeIff
public import Library.MilnorTools.BasicPair
public import Library.MilnorTools.NegativeSimpleNotPos
public import Library.MilnorTools.BrOfLe
public import Library.MilnorTools.TranslateIntoRelInt
public import Library.MilnorTools.NumberByKey
public import Library.MilnorTools.RealIffPartner
public import Library.MilnorTools.SegmentRelIntFace
public import Library.MilnorTools.SupportAddIff
public import Library.MilnorTools.ChamberOfPreimage
public import Library.MilnorTools.ChartConeEq
public import Library.MilnorTools.FaceOfSummands

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Shellability of the orbit-face complexes from two hypotheses

HAND PROOF of `SHEND.unitProof_SHEND`. The theorem has two hypotheses. `THMT.ORDERFN` says that the fan of the cones of the cluster faces is the normal fan of a polytope (Hohlweg, Lange and Thomas; Reading and Speyer). `STR.StarAt` says, for each irreducible factor, that a component of new points that meets each wall of a set of walls has a point on all of them. Neither is proved in this file. The conclusion is that each orbit-face complex `K(F, w)` of a finite irreducible Coxeter system is pure and shellable, and so Cohen-Macaulay over the integers.
1. (`SHCM`) A partition of the faces into intervals `[R_i, A_i]` in a suitable order is a shelling. A shellable complex is Cohen-Macaulay: filter the link of a face by the shelling; each step adds an interval, which changes the homology only in the top degree. Both properties are invariant under isomorphism.
2. (`SCAT`) Shellings of layers can be put one after the other, if the faces of each facet are in the same layer or in earlier ones.
3. (`SPRD`) A shelling stays a shelling after a simplex is added to each face. A product of shellings, in any linear extension of the product order, is a shelling.
4. (`NCON`, `NDSC`) `K(F, w)` is divided into blocks. A new face of a block is the union of a new face without atoms of `N`-type and of a set between two fixed sets of `N`-atoms. A block with a new face without such atoms has no descent of the colour `J` at its least element.
5. (`FACP`) The new faces without `N`-atoms are the product over the irreducible parabolic factors, and the dimensions add.
6. (`TPCO`, `FRST`, `TASV`) For the first block the cells of a chart are a complex of cones that covers the orthant. The chambers of regular points near a base point are ordered by their distance from it, and each new face belongs to the nearest chamber. The facets, ordered by rank, chamber and value, give the intervals of step 1. This step uses the two hypotheses.
7. (`SBLK`) The other blocks follow from relative shellings and steps 3 to 5.
8. (`SKFW`) Conjugate `w` to a normal form, filter the complex by the order of the blocks and use step 2.

FIDELITY. This is a support file. It states no printed result of the paper. The two hypotheses are explicit in the type of the theorem.
-/

namespace SHL

open F1

section Defs

variable {V : Type*} [LinearOrder V]

/-- `Fc 0, ..., Fc (N - 1)` is a SHELLING of `K` (the usual definition, for a pure complex): `K` is the set of all subsets of the `Fc i`, `N > 0`; the `Fc i` are different and all
have `dim K + 1` vertices; and for `i < j` there is `k < j` with `Fc i ∩ Fc j ⊆ Fc k` such that `Fc k ∩ Fc j` is `Fc j` without one vertex. -/
def IsShelling (K : Finset (Finset V)) (N : ℕ) (Fc : ℕ → Finset V) : Prop :=
  0 < N ∧ (∀ S, S ∈ K ↔ ∃ i < N, S ⊆ Fc i) ∧ (∀ i < N, ((Fc i).card : ℤ) = dim K + 1) ∧
    ∀ i j, i < j → j < N → Fc i ≠ Fc j ∧ ∃ k < j, Fc i ∩ Fc j ⊆ Fc k ∧ ∃ x ∈ Fc j, Fc k ∩ Fc j = (Fc j).erase x

/-- `K` is PURE AND SHELLABLE: it has a shelling by facets with `dim K + 1` vertices. -/
def Shellable (K : Finset (Finset V)) : Prop := ∃ (N : ℕ) (Fc : ℕ → Finset V), IsShelling K N Fc

/-- The set `M` of faces has an INTERVAL SHELLING by facets with `m` vertices: sets `Fc i` with `m` vertices, `i < N`, and `τ i ⊆ Fc i`, such that the subsets of `Fc i` that
are in `M` and in no earlier `Fc j` are exactly the sets `S` with `τ i ⊆ S ⊆ Fc i`; and every set of `M` is a subset of some `Fc i`. (For `M` a complex this is a
shelling; for `M = U \ O` a relative shelling, where `τ i` may be empty.) -/
def IvShell (M : Finset (Finset V)) (m : ℕ) : Prop :=
  ∃ (N : ℕ) (Fc τ : ℕ → Finset V),
    (∀ i < N, (Fc i).card = m ∧ τ i ⊆ Fc i ∧ ∀ S, S ⊆ Fc i → ((S ∈ M ∧ ∀ j < i, ¬ S ⊆ Fc j) ↔ τ i ⊆ S)) ∧
    ∀ S ∈ M, ∃ i < N, S ⊆ Fc i

end Defs

end SHL

namespace SHCM

open F1 F16 SHL

/-- (A) an interval shelling of a complex is a shelling of it, and the number of vertices of its facets is `dim K + 1`. -/
def SHCM_A.{u} : Prop :=
  ∀ (V : Type u) [LinearOrder V] (K : Finset (Finset V)) (m : ℕ), IsComplex K → IvShell K m → Shellable K ∧ (m : ℤ) = dim K + 1

/-- (B) a pure shellable complex is Cohen-Macaulay over `ℤ`. -/
def SHCM_B.{u} : Prop :=
  ∀ (V : Type u) [LinearOrder V] (K : Finset (Finset V)), Shellable K → IsCM K

/-- (C) a complex that is isomorphic to a pure shellable complex is pure and shellable. -/
def SHCM_C.{u, v} : Prop :=
  ∀ (V : Type u) [LinearOrder V] (V' : Type v) [LinearOrder V'] (X : Finset (Finset V)) (Y : Finset (Finset V')), IsComplex Y → SimpIso X Y → Shellable X → Shellable Y

def UNIT_SHCM.{u, v} : Prop := SHCM_A.{u} ∧ SHCM_B.{u} ∧ SHCM_C.{u, v}

end SHCM

namespace HXSHCMAux

open F1 F16 SHL

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

theorem interval_shellable : SHCM.SHCM_A := by
  classical
  intro V _ K m hK
  rintro ⟨N, F, R, hr, cover⟩
  have facet (i) (hi : i < N) := ((hr i hi).2.2 (F i) (Finset.Subset.rfl)).2 (hr i hi).2.1
  obtain ⟨a, ha, _⟩ := cover ∅ hK.1
  have hm : K.sup Finset.card = m := by
    apply le_antisymm
    · apply Finset.sup_le
      intro s hs
      obtain ⟨i, hi, hf⟩ := cover s hs
      exact (Finset.card_le_card hf).trans (hr i hi).1.le
    · rw [← (hr a ha).1]
      exact Finset.le_sup (f := Finset.card) (facet a ha).1
  have hd : (m : ℤ) = dim K + 1 := by simp [dim, hm]
  refine ⟨⟨N, F, by omega, fun s => ⟨cover s, ?_⟩, ?_, ?_⟩, hd⟩
  · rintro ⟨i, hi, h⟩
    exact hK.2 _ (facet i hi).1 _ h
  · intro i hi
    rw [(hr i hi).1, hd]
  · intro i j hij hj
    have fresh := (facet j hj).2
    refine ⟨fun he => fresh i hij (by rw [he]), ?_⟩
    let S := F i ∩ F j
    have hS : S ⊆ F j := Finset.inter_subset_right
    have miss : ¬ R j ⊆ S := fun h => (((hr j hj).2.2 S hS).2 h).2 i hij Finset.inter_subset_left
    obtain ⟨x, hx, hxs⟩ := Finset.not_subset.mp miss
    have hxj := (hr j hj).2.1 hx
    have he := Finset.erase_subset x (F j)
    have old : ∃ k < j, (F j).erase x ⊆ F k := by
      by_contra! hn
      exact Finset.notMem_erase x (F j) ((((hr j hj).2.2 _ he).1
        ⟨hK.2 _ (facet j hj).1 _ he, hn⟩) hx)
    obtain ⟨k, hk, hsub⟩ := old
    have hxk : x ∉ F k := fun h => fresh k hk (by
      rw [← Finset.insert_erase hxj]
      exact Finset.insert_subset h hsub)
    refine ⟨k, hk, ?_, x, hxj, ?_⟩
    · intro y hy
      exact hsub (Finset.mem_erase.mpr ⟨fun h => hxs (h ▸ hy), hS hy⟩)
    · ext y
      rw [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun h => ⟨fun e => hxk (e ▸ h.1), h.2⟩,
        fun h => ⟨hsub (Finset.mem_erase.mpr h), h.2⟩⟩

theorem complex_of_shelling {K : Finset (Finset V)} {N F} (h : IsShelling K N F) : IsComplex K := by
  refine ⟨(h.2.1 _).2 ⟨0, h.1, Finset.empty_subset _⟩, ?_⟩
  intro s hs t ht
  obtain ⟨i, hi, hsub⟩ := (h.2.1 _).1 hs
  exact (h.2.1 _).2 ⟨i, hi, ht.trans hsub⟩

omit [LinearOrder V] in
theorem dim_map (f : V ↪ W) (K : Finset (Finset V)) :
    dim (K.image (Finset.map f)) = dim K := by
  unfold dim
  rw [Finset.sup_image]
  congr 2
  exact Finset.sup_congr rfl fun s _ => Finset.card_map _

theorem shelling_map_iff (f : V ↪ W) (K : Finset (Finset V)) (N : ℕ) (F : ℕ → Finset V) :
    IsShelling (K.image (Finset.map f)) N (fun i => (F i).map f) ↔ IsShelling K N F := by
  classical
  have mapped (s : Finset V) : s.map f ∈ K.image (Finset.map f) ↔ s ∈ K := by simp
  have ridge (j k : ℕ) :
      (∃ x ∈ (F j).map f, (F k).map f ∩ (F j).map f = ((F j).map f).erase x) ↔
      ∃ x ∈ F j, F k ∩ F j = (F j).erase x := by
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact ⟨x, hx, by simpa only [← Finset.map_inter, ← Finset.map_erase, Finset.map_inj] using he⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨f x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, by rw [← Finset.map_inter, he, Finset.map_erase]⟩
  unfold IsShelling
  simp only [dim_map, Finset.card_map, ne_eq, Finset.map_inj, ← Finset.map_inter,
    Finset.map_subset_map]
  simp only [Finset.map_inter, ridge]
  constructor
  · rintro ⟨hN, h, hc, hr⟩
    refine ⟨hN, fun s => ?_, hc, hr⟩
    simpa only [mapped, Finset.map_subset_map] using h (s.map f)
  · rintro ⟨hN, h, hc, hr⟩
    refine ⟨hN, fun t => ⟨?_, ?_⟩, hc, hr⟩
    · rintro ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨i, hi, hf⟩ := (h s).1 hs
      exact ⟨i, hi, Finset.map_subset_map.mpr hf⟩
    · rintro ⟨i, hi, hf⟩
      obtain ⟨s, hs, rfl⟩ := Finset.subset_map_iff.mp hf
      exact (mapped s).2 ((h s).2 ⟨i, hi, hs⟩)

theorem shellable_map_iff (f : V ↪ W) (K : Finset (Finset V)) :
    Shellable (K.image (Finset.map f)) ↔ Shellable K := by
  classical
  constructor
  · rintro ⟨N, G, hG⟩
    have pick (i : ℕ) (hi : i < N) : ∃ s ∈ K, s.map f = G i :=
      Finset.mem_image.mp ((hG.2.1 _).2 ⟨i, hi, Finset.Subset.rfl⟩)
    let F (i : ℕ) := if h : i < N then (pick i h).choose else ∅
    have he (i : ℕ) (hi : i < N) : (F i).map f = G i := by
      simpa only [F, dite_eq_left hi] using (pick i hi).choose_spec.2
    apply Exists.intro N
    refine ⟨F, (shelling_map_iff f K N F).1 ⟨hG.1, ?_, ?_, ?_⟩⟩
    · intro s
      rw [hG.2.1]
      exact exists_congr fun i => and_congr_right fun hi => by simp only [he i hi]
    · intro i hi
      simpa only [he i hi] using hG.2.2.1 i hi
    · intro i j hij hj
      obtain ⟨hne, k, hk, hs, hx⟩ := hG.2.2.2 i j hij hj
      simp only [he i (hij.trans hj), he j hj]
      exact ⟨hne, k, hk, by simpa only [he k (hk.trans hj)] using hs,
        by simpa only [he k (hk.trans hj)] using hx⟩
  · rintro ⟨N, F, h⟩
    exact ⟨N, _, (shelling_map_iff f K N F).2 h⟩

theorem shellable_iso : SHCM.SHCM_C := by
  classical
  intro V _ W _ X Y _ hiso hX
  obtain ⟨e, hv, hw, he⟩ := hiso
  let a := Function.Embedding.subtype (· ∈ verts X)
  let b := Function.Embedding.subtype (· ∈ verts Y)
  let Z := (Finset.univ : Finset (Finset (verts X))).filter (fun s => s.map a ∈ X)
  have hZX : Z.image (Finset.map a) = X := by
    ext s
    constructor
    · intro h
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp ht).2
    · intro hs
      have h := Finset.subtype_map_of_mem (s := s) (fun _ hx => hv s hs hx)
      exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [a, h]⟩, h⟩
  have hZY : Z.image (Finset.map (e.toEmbedding.trans b)) = Y := by
    ext s
    constructor
    · intro h
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      simpa only [b, Finset.map_map] using (he t).1 (Finset.mem_filter.mp ht).2
    · intro hs
      let t := (s.subtype (· ∈ verts Y)).map e.symm.toEmbedding
      have h : (t.map e.toEmbedding).map b = s := by
        rw [show t.map e.toEmbedding = s.subtype (· ∈ verts Y) from
          F4.RelChain.map_map_symm e _]
        exact Finset.subtype_map_of_mem (fun _ hx => hw s hs hx)
      exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he t).2 (by
        change (t.map e.toEmbedding).map b ∈ Y
        rwa [h])⟩,
        by simpa only [Finset.map_map] using h⟩
  rw [← hZX] at hX
  rw [← hZY]
  exact (shellable_map_iff _ _).2 ((shellable_map_iff _ _).1 hX)

private abbrev push (f : W ↪o V) (K : Finset (Finset W)) := K.image (Finset.map f.toEmbedding)

private theorem mem_link_iff (K : Finset (Finset V)) (s t : Finset V) :
    t ∈ link K s ↔ t ∈ K ∧ Disjoint t s ∧ t ∪ s ∈ K := Finset.mem_filter

theorem sign_map (f : W ↪o V) (s : Finset W) (v : W) :
    sign (s.map f.toEmbedding) (f v) = sign s v := by
  unfold sign
  rw [Finset.filter_map, Finset.card_map]
  congr 2
  exact Finset.filter_congr (fun u _ => by simp)

theorem mem_push_iff (f : W ↪o V) (K : Finset (Finset W)) (t : Finset V) :
    t ∈ push f K ↔ ∃ s ∈ K, s.map f.toEmbedding = t := by
  unfold push
  exact Finset.mem_image

theorem map_mem_push_iff (f : W ↪o V) (K : Finset (Finset W)) (s : Finset W) :
    s.map f.toEmbedding ∈ push f K ↔ s ∈ K := by
  rw [mem_push_iff]
  constructor
  · rintro ⟨s', hs', h⟩
    rw [Finset.map_inj] at h
    exact h ▸ hs'
  · intro hs
    exact ⟨s, hs, rfl⟩

theorem push_isComplex_iff (f : W ↪o V) (K : Finset (Finset W)) :
    IsComplex (push f K) ↔ IsComplex K := by
  constructor
  · rintro ⟨h0, hd⟩
    refine ⟨(map_mem_push_iff f K ∅).1 (by rw [Finset.map_empty]; exact h0), fun s hs t hts => ?_⟩
    exact (map_mem_push_iff f K t).1
      (hd _ ((map_mem_push_iff f K s).2 hs) _ (Finset.map_subset_map.2 hts))
  · rintro ⟨h0, hd⟩
    refine ⟨by rw [← Finset.map_empty f.toEmbedding]; exact (map_mem_push_iff f K ∅).2 h0,
      fun s' hs' t ht => ?_⟩
    obtain ⟨s, hs, rfl⟩ := (mem_push_iff f K s').1 hs'
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 ht
    exact (map_mem_push_iff f K u).2 (hd s hs u hu)

theorem push_link_eq (f : W ↪o V) (K : Finset (Finset W)) (s : Finset W) :
    link (push f K) (s.map f.toEmbedding) = push f (link K s) := by
  ext u
  rw [mem_link_iff]
  constructor
  · rintro ⟨hu, hd, hun⟩
    obtain ⟨t, ht, rfl⟩ := (mem_push_iff f K u).1 hu
    rw [Finset.disjoint_map] at hd
    rw [← Finset.map_union, map_mem_push_iff] at hun
    exact (mem_push_iff f _ _).2 ⟨t, (mem_link_iff K s t).2 ⟨ht, hd, hun⟩, rfl⟩
  · intro hu
    obtain ⟨t, ht, rfl⟩ := (mem_push_iff f _ u).1 hu
    rw [mem_link_iff] at ht
    refine ⟨(map_mem_push_iff f K t).2 ht.1, (Finset.disjoint_map _).2 ht.2.1, ?_⟩
    rw [← Finset.map_union, map_mem_push_iff]
    exact ht.2.2

theorem map_mem_faces_push (f : W ↪o V) {K : Finset (Finset W)} {n : ℤ} {s : Finset W}
    (hs : s ∈ faces K n) : s.map f.toEmbedding ∈ faces (push f K) n := by
  unfold faces at hs ⊢
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨(map_mem_push_iff f K s).2 hs.1, by rw [Finset.card_map]; exact hs.2⟩

noncomputable def pfaceEquiv (f : W ↪o V) (K : Finset (Finset W)) (n : ℤ) :
    faces K n ≃ faces (push f K) n :=
  Equiv.ofBijective (fun s => ⟨(s : Finset W).map f.toEmbedding, map_mem_faces_push f s.2⟩) (by
    constructor
    · intro a b h
      exact Subtype.ext (Finset.map_inj.1 (congrArg Subtype.val h))
    · rintro ⟨t, ht⟩
      have ht' := ht
      unfold faces at ht'
      rw [Finset.mem_filter] at ht'
      obtain ⟨s, hs, rfl⟩ := (mem_push_iff f K t).1 ht'.1
      refine ⟨⟨s, ?_⟩, rfl⟩
      unfold faces
      rw [Finset.mem_filter]
      exact ⟨hs, by rw [Finset.card_map] at ht'; exact ht'.2⟩)

noncomputable def pchainEquiv (f : W ↪o V) (K : Finset (Finset W)) (n : ℤ) :
    Chains (push f K) n ≃ₗ[ℤ] Chains K n where
  toFun c s := c (pfaceEquiv f K n s)
  invFun d t := d ((pfaceEquiv f K n).symm t)
  map_add' c d := rfl
  map_smul' r c := rfl
  left_inv c := by
    funext t
    simp only [Equiv.apply_symm_apply]
  right_inv d := by
    funext s
    simp only [Equiv.symm_apply_apply]

theorem bdSum_map (f : W ↪o V) (S T : Finset W) :
    (∑ v ∈ S.map f.toEmbedding,
        if (S.map f.toEmbedding).erase v = T.map f.toEmbedding then sign (S.map f.toEmbedding) v
        else 0) =
      ∑ v ∈ S, if S.erase v = T then sign S v else 0 := by
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [← Finset.map_erase, Finset.map_inj]
  split_ifs
  · exact sign_map f S v
  · rfl

theorem bdMatrix_push (f : W ↪o V) (K : Finset (Finset W)) (m n : ℤ) (t : faces K n)
    (s : faces K m) :
    bdMatrix (push f K) m n (pfaceEquiv f K n t) (pfaceEquiv f K m s) = bdMatrix K m n t s := by
  unfold bdMatrix
  exact bdSum_map f (s : Finset W) (t : Finset W)

theorem bd_pchainEquiv (f : W ↪o V) (K : Finset (Finset W)) (m n : ℤ) (x : Chains (push f K) m) :
    pchainEquiv f K n (bd (push f K) m n x) = bd K m n (pchainEquiv f K m x) := by
  funext t
  show bd (push f K) m n x (pfaceEquiv f K n t) = _
  rw [F4.RelChain.bd_apply_sum, F4.RelChain.bd_apply_sum, ← (pfaceEquiv f K m).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [bdMatrix_push]
  rfl

theorem push_homology_equiv (f : W ↪o V) (K : Finset (Finset W)) (i : ℤ) :
    Nonempty (homology (push f K) i ≃ₗ[ℤ] homology K i) :=
  F4.RelChain.homologyLike_equiv _ _ _ _ (pchainEquiv f K (i + 1)) (pchainEquiv f K i)
    (pchainEquiv f K (i - 1)) (fun x => bd_pchainEquiv f K (i + 1) i x)
    (fun y => bd_pchainEquiv f K i (i - 1) y)

theorem isCM_push (f : W ↪o V) {K : Finset (Finset W)} (hc : IsCM K) : IsCM (push f K) := by
  refine ⟨(push_isComplex_iff f K).2 hc.1, ?_⟩
  intro t ht n hn
  obtain ⟨s, hs, rfl⟩ := (mem_push_iff f K t).1 ht
  rw [push_link_eq] at hn ⊢
  rw [show dim (push f (link K s)) = dim (link K s) from dim_map _ _] at hn
  let := hc.2 s hs n hn
  obtain ⟨e⟩ := push_homology_equiv f (link K s) n
  exact e.injective.subsingleton

private noncomputable def restriction (F : ℕ → Finset V) (j : ℕ) : Finset V := by
  classical
  exact (F j).filter (fun x => ∃ k ∈ Finset.range j, (F j).erase x ⊆ F k)

theorem fresh_iff {K : Finset (Finset V)} {N F} (h : IsShelling K N F)
    {j : ℕ} (hj : j < N) {t : Finset V} (ht : t ⊆ F j) :
    (¬ ∃ k < j, t ⊆ F k) ↔ restriction F j ⊆ t := by
  classical
  constructor
  · intro hf x hx
    obtain ⟨_, k, hk, he⟩ := Finset.mem_filter.mp hx
    by_contra hxt
    apply hf
    refine ⟨k, Finset.mem_range.mp hk, ?_⟩
    intro y hy
    exact he (Finset.mem_erase.mpr ⟨fun eq => hxt (eq ▸ hy), ht hy⟩)
  · rintro hR ⟨i, hi, hti⟩
    obtain ⟨_, k, hk, hijk, x, hx, he⟩ := h.2.2.2 i j hi hj
    have hxr : x ∈ restriction F j := Finset.mem_filter.mpr ⟨hx, k, Finset.mem_range.mpr hk,
      by rw [← he]; exact Finset.inter_subset_left⟩
    have hxt := hR hxr
    have hmem : x ∈ F k ∩ F j := Finset.mem_inter.mpr ⟨hijk (Finset.mem_inter.mpr ⟨hti hxt, ht hxt⟩), hx⟩
    exact Finset.notMem_erase x (F j) (he ▸ hmem)

theorem shellable_cm_small {V : Type} [LinearOrder V] (K : Finset (Finset V))
    (hK : Shellable K) : IsCM K := by
  classical
  obtain ⟨N, F, h⟩ := hK
  have cx := complex_of_shelling h
  refine ⟨cx, ?_⟩
  intro s hs n hn
  let L := link K s
  let S (j : ℕ) := L.filter (fun t => ∃ i < j, t ∪ s ⊆ F i)
  have memS (j : ℕ) (t : Finset V) : t ∈ S j ↔ t ∈ L ∧ ∃ i < j, t ∪ s ⊆ F i := Finset.mem_filter
  have down {t u : Finset V} (ht : t ∈ L) (hu : u ⊆ t) : u ∈ L := by
    obtain ⟨ht, hd, hts⟩ := (mem_link_iff K s t).1 ht
    exact (mem_link_iff K s u).2 ⟨cx.2 _ ht _ hu, hd.mono_left hu,
      cx.2 _ hts _ (Finset.union_subset_union hu Finset.Subset.rfl)⟩
  have monoS (j) : S j ⊆ S (j+1) := by
    intro t ht
    obtain ⟨ht, i, hi, hf⟩ := (memS _ _).1 ht
    exact (memS _ _).2 ⟨ht, i, by omega, hf⟩
  have fresh (j) (t : Finset V) : t ∈ S (j+1) \ S j ↔
      t ∈ L ∧ t ∪ s ⊆ F j ∧ ¬ ∃ i < j, t ∪ s ⊆ F i := by
    rw [Finset.mem_sdiff, memS, memS]
    constructor
    · rintro ⟨⟨ht, i, hi, hf⟩, ho⟩
      have he : i = j := by
        by_contra hne
        exact ho ⟨ht, i, by omega, hf⟩
      exact ⟨ht, he ▸ hf, fun hex => ho ⟨ht, hex⟩⟩
    · rintro ⟨ht, hf, ho⟩
      exact ⟨⟨ht, j, by omega, hf⟩, fun hh => ho hh.2⟩
  apply HXRF.U04Aux.Extreme.filtration_lower L (dim L) S N _ _ _ monoS _ n hn
  · ext t
    rw [memS]
    exact ⟨And.left, fun ht => ⟨ht, (h.2.1 _).1 ((mem_link_iff K s t).1 ht).2.2⟩⟩
  · ext t
    simp [memS]
  · intro j
    by_cases h0 : S j = ∅
    · exact Or.inl h0
    · apply Or.inr
      obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have closed : ∀ t ∈ S j, ∀ u, u ⊆ t → u ∈ S j := by
        intro t ht u hu
        obtain ⟨ht, i, hi, hf⟩ := (memS _ _).1 ht
        exact (memS _ _).2 ⟨down ht hu, i, hi,
          (Finset.union_subset_union hu Finset.Subset.rfl).trans hf⟩
      exact ⟨closed t ht ∅ (Finset.empty_subset _), closed⟩
  · intro j hj q hq
    by_cases hsj : s ⊆ F j
    · let A := F j \ s
      let I := restriction F j \ s
      have hf : F j ∈ K := (h.2.1 _).2 ⟨j, hj, Finset.Subset.rfl⟩
      apply HXRF.U04Aux.Extreme.interval_lower I A
      · intro t
        rw [fresh]
        constructor
        · rintro ⟨ht, hts, hold⟩
          have hr := (fresh_iff h hj hts).1 hold
          refine ⟨?_, Finset.subset_sdiff.mpr ⟨Finset.subset_union_left.trans hts, ((mem_link_iff K s t).1 ht).2.1⟩⟩
          intro x hx
          exact (Finset.mem_union.mp (hr (Finset.mem_sdiff.mp hx).1)).resolve_right (Finset.mem_sdiff.mp hx).2
        · rintro ⟨hI, ht⟩
          obtain ⟨htF, hdt⟩ := Finset.subset_sdiff.mp ht
          have hts := Finset.union_subset htF hsj
          refine ⟨(mem_link_iff K s t).2 ⟨cx.2 _ hf _ htF, hdt, cx.2 _ hf _ hts⟩, hts,
            (fresh_iff h hj hts).2 ?_⟩
          intro x hx
          by_cases hxs : x ∈ s
          · exact Finset.mem_union_right _ hxs
          · exact Finset.mem_union_left _ (hI (Finset.mem_sdiff.mpr ⟨hx,hxs⟩))
      · intro _
        have bound : L.sup Finset.card ≤ A.card := by
          apply Finset.sup_le
          intro t ht
          obtain ⟨_, hd, hu⟩ := (mem_link_iff K s t).1 ht
          obtain ⟨i, hi, hfi⟩ := (h.2.1 _).1 hu
          have hc := Finset.card_le_card hfi
          rw [Finset.card_union_of_disjoint hd] at hc
          have ha := Finset.card_sdiff_add_card_eq_card hsj
          have hcj := h.2.2.1 j hj
          have hci := h.2.2.1 i hi
          change t.card ≤ (F j \ s).card
          omega
        unfold dim at hq
        omega
    · have hempty : S (j+1) \ S j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun t ht => hsj (Finset.subset_union_right.trans ((fresh _ _).1 ht).2.1)
      rw [hempty]
      exact HXRF.U03Aux.empty_homology _

theorem shellable_cm : SHCM.SHCM_B := by
  classical
  intro V _ K hK
  let A := K.biUnion id
  let f := A.orderEmbOfFin rfl
  let D := (Finset.univ : Finset (Finset (Fin A.card))).filter
    (fun s => s.map f.toEmbedding ∈ K)
  have he : push f D = K := by
    ext t
    rw [mem_push_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (Finset.mem_filter.mp hs).2
    · intro ht
      have hsub : t ⊆ Finset.univ.map f.toEmbedding := by
        rw [show Finset.univ.map f.toEmbedding = A from A.map_orderEmbOfFin_univ rfl]
        exact fun x hx => Finset.mem_biUnion.mpr ⟨t, ht, hx⟩
      obtain ⟨s, _, he⟩ := Finset.subset_map_iff.mp hsub
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ ht⟩, he.symm⟩
  rw [← he] at hK ⊢
  exact isCM_push f (shellable_cm_small D ((shellable_map_iff _ _).1 hK))

end HXSHCMAux

theorem SHCM.unitProof_SHCM : SHCM.UNIT_SHCM := by
  exact ⟨HXSHCMAux.interval_shellable, HXSHCMAux.shellable_cm, HXSHCMAux.shellable_iso⟩

namespace SCAT

open F1 SHL

def UNIT_SCAT.{u} : Prop :=
  ∀ (V : Type u) [LinearOrder V] (K : Finset (Finset V)) (m r : ℕ) (Nb : ℕ → Finset (Finset V)),
    (∀ S, S ∈ K ↔ ∃ b < r, S ∈ Nb b) → (∀ b < r, ∀ b' < r, ∀ S, S ∈ Nb b → S ∈ Nb b' → b = b') →
      (∀ b < r, ∀ G ∈ Nb b, ∀ S, S ⊆ G → ∃ b' ≤ b, S ∈ Nb b') → (∀ b < r, IvShell (Nb b) m) → IvShell K m

end SCAT

namespace HXSCATAux

/-- Append the shelling of a new part after the shelling of a downward-closed part. -/
theorem append {V : Type*} [LinearOrder V] {A B K : Finset (Finset V)} {m : ℕ}
    (hK : ∀ S, S ∈ K ↔ S ∈ A ∨ S ∈ B)
    (hdisj : ∀ S, S ∈ B → S ∉ A)
    (hdown : ∀ G ∈ A, ∀ S : Finset V, S ⊆ G → S ∈ A)
    (hA : SHL.IvShell A m) (hB : SHL.IvShell B m) : SHL.IvShell K m := by
  rcases hA with ⟨n, F, t, hF, hcoverF⟩
  rcases hB with ⟨k, G, u, hG, hcoverG⟩
  let facet (i : ℕ) := if i < n then F i else G (i - n)
  let lower (i : ℕ) := if i < n then t i else u (i - n)
  have hmemF (i : ℕ) (hi : i < n) : F i ∈ A :=
    (((hF i hi).2.2 (F i) (by rfl)).mpr (hF i hi).2.1).1
  refine ⟨n + k, facet, lower, ?_, ?_⟩
  · intro i hi
    by_cases hfirst : i < n
    · simp only [facet, lower, ite_eq_left hfirst]
      refine ⟨(hF i hfirst).1, (hF i hfirst).2.1, ?_⟩
      intro S hS
      have hSA := hdown (F i) (hmemF i hfirst) S hS
      constructor
      · rintro ⟨_, hprev⟩
        apply ((hF i hfirst).2.2 S hS).mp
        refine ⟨hSA, ?_⟩
        intro j hj
        simpa [lt_trans hj hfirst] using hprev j hj
      · intro ht
        obtain ⟨_, hprev⟩ := ((hF i hfirst).2.2 S hS).mpr ht
        refine ⟨(hK S).mpr (Or.inl hSA), ?_⟩
        intro j hj
        simpa [lt_trans hj hfirst] using hprev j hj
    · have hlocal : i - n < k := by omega
      simp only [facet, lower, ite_eq_right hfirst]
      refine ⟨(hG _ hlocal).1, (hG _ hlocal).2.1, ?_⟩
      intro S hS
      constructor
      · rintro ⟨hSK, hprev⟩
        have hnotA : S ∉ A := by
          intro hSA
          obtain ⟨j, hj, hSj⟩ := hcoverF S hSA
          exact hprev j (by omega) (by simpa [hj] using hSj)
        apply ((hG _ hlocal).2.2 S hS).mp
        refine ⟨((hK S).mp hSK).resolve_left hnotA, ?_⟩
        intro j hj
        simpa [show ¬ n + j < n by omega] using hprev (n + j) (by omega)
      · intro hu
        obtain ⟨hSB, hprev⟩ := ((hG _ hlocal).2.2 S hS).mpr hu
        refine ⟨(hK S).mpr (Or.inr hSB), ?_⟩
        intro j hj hSj
        by_cases hjn : j < n
        · exact hdisj S hSB (hdown (F j) (hmemF j hjn) S (by simpa [hjn] using hSj))
        · exact hprev (j - n) (by omega) (by simpa [hjn] using hSj)
  · intro S hSK
    rcases (hK S).mp hSK with hSA | hSB
    · obtain ⟨j, hj, hSj⟩ := hcoverF S hSA
      exact ⟨j, by omega, by simpa [facet, hj] using hSj⟩
    · obtain ⟨j, hj, hSj⟩ := hcoverG S hSB
      exact ⟨n + j, by omega, by simpa [facet, show ¬ n + j < n by omega] using hSj⟩

end HXSCATAux

theorem SCAT.unitProof_SCAT : SCAT.UNIT_SCAT := by
  classical
  intro V inst K m r Nb
  induction r generalizing K with
  | zero =>
    intro hK _ _ _
    refine ⟨0, fun _ => ∅, fun _ => ∅, ?_, ?_⟩
    · intro i hi
      omega
    · intro S hS
      obtain ⟨b, hb, _⟩ := (hK S).mp hS
      omega
  | succ r ih =>
    intro hK hdisj hdown hshell
    let A := (Finset.range r).biUnion Nb
    have hA (S : Finset V) : S ∈ A ↔ ∃ b < r, S ∈ Nb b := by
      simp [A]
    have hprefix : SHL.IvShell A m :=
      ih A hA
        (fun b hb c hc => hdisj b (by omega) c (by omega))
        (fun b hb => hdown b (by omega))
        (fun b hb => hshell b (by omega))
    apply HXSCATAux.append (A := A) (B := Nb r) _ _ _ hprefix (hshell r (by omega))
    · intro S
      rw [hK S, hA S]
      constructor
      · rintro ⟨b, hb, hS⟩
        by_cases heq : b = r
        · exact Or.inr (heq ▸ hS)
        · exact Or.inl ⟨b, by omega, hS⟩
      · rintro (⟨b, hb, hS⟩ | hS)
        · exact ⟨b, by omega, hS⟩
        · exact ⟨r, by omega, hS⟩
    · intro S hSr hSA
      obtain ⟨b, hb, hSb⟩ := (hA S).mp hSA
      have := hdisj b (by omega) r (by omega) S hSb hSr
      omega
    · intro G hGA S hSG
      obtain ⟨b, hb, hGb⟩ := (hA G).mp hGA
      obtain ⟨c, hc, hSc⟩ := hdown b (by omega) G hGb S hSG
      exact (hA S).mpr ⟨c, by omega, hSc⟩

namespace SPRD

open F1 SHL

/-- (A) adding a simplex: `R ⊆ A`, `A` disjoint from the faces of `M`, and `N` the set of the `t ∪ a`, `t ∈ M`, `R ⊆ a ⊆ A`. -/
def SPRD_A.{u} : Prop :=
  ∀ (V : Type u) [LinearOrder V] (M N : Finset (Finset V)) (A R : Finset V) (m : ℕ), R ⊆ A → (∀ t ∈ M, Disjoint t A) →
    (∀ S, S ∈ N ↔ ∃ t ∈ M, ∃ a, R ⊆ a ∧ a ⊆ A ∧ S = t ∪ a) → IvShell M m → IvShell N (m + A.card)

/-- (B) products: `N` is the set of the unions of the images `f_j(s_j)` of faces `s_j ∈ M_j`, `j < r`, where the maps `f_j` are together injective on the vertices that
occur in the faces of the `M_j`. For `r = 0` the set `N` is `{∅}`. -/
def SPRD_B.{u, v} : Prop :=
  ∀ (r : ℕ) (V : Fin r → Type u) [∀ j, LinearOrder (V j)] (X : Type v) [LinearOrder X] (M : ∀ j, Finset (Finset (V j))) (N : Finset (Finset X))
    (m : Fin r → ℕ) (f : ∀ j, V j → X),
    (∀ j j' x x', (∃ s ∈ M j, x ∈ s) → (∃ s ∈ M j', x' ∈ s) → f j x = f j' x' → (⟨j, x⟩ : Σ j, V j) = ⟨j', x'⟩) →
      (∀ S, S ∈ N ↔ ∃ s : ∀ j, Finset (V j), (∀ j, s j ∈ M j) ∧ ∀ y, y ∈ S ↔ ∃ j, ∃ x ∈ s j, f j x = y) →
        (∀ j, IvShell (M j) (m j)) → IvShell N (∑ j, m j)

def UNIT_SPRD.{u, v, w} : Prop := SPRD_A.{u} ∧ SPRD_B.{v, w}

end SPRD

namespace HXSPRDAux

open SHL

/-- Every member lies in an interval, and the index of an interval is the
least index of a facet containing its lower endpoint. -/
structure Intervals {V : Type*} (M : Finset (Finset V)) (m : ℕ)
    (P : Type*) [PartialOrder P] where
  facet : P → Finset V
  base : P → Finset V
  size : ∀ p, (facet p).card = m
  nested : ∀ p, base p ⊆ facet p
  inside : ∀ p S, base p ⊆ S → S ⊆ facet p → S ∈ M
  least : ∀ p q, base p ⊆ facet q → p ≤ q
  cover : ∀ S ∈ M, ∃ p, base p ⊆ S ∧ S ⊆ facet p

theorem intervals_of_shell {V : Type*} [LinearOrder V] {M : Finset (Finset V)}
    {m : ℕ} (h : IvShell M m) : ∃ n, Nonempty (Intervals M m (Fin n)) := by
  classical
  obtain ⟨n, F, b, row, cover⟩ := h
  refine ⟨n, ⟨{
    facet := fun p => F p
    base := fun p => b p
    size := fun p => (row p p.isLt).1
    nested := fun p => (row p p.isLt).2.1
    inside := fun p S hb hF => (((row p p.isLt).2.2 S hF).2 hb).1
    least := ?_
    cover := ?_ }⟩⟩
  · intro p q hsub
    have hp := row p p.isLt
    have fresh := ((hp.2.2 (b p) hp.2.1).2 (Finset.Subset.refl _)).2
    exact le_of_not_gt fun hqp => fresh q hqp hsub
  · intro S hS
    have hex := cover S hS
    let i := Nat.find hex
    have hi : i < n ∧ S ⊆ F i := Nat.find_spec hex
    refine ⟨⟨i, hi.1⟩, ((row i hi.1).2.2 S hi.2).1 ⟨hS, ?_⟩, hi.2⟩
    intro j hj hjS
    exact Nat.find_min hex hj ⟨hj.trans hi.1, hjS⟩

theorem Intervals.shell {V P : Type*} [LinearOrder V] [PartialOrder P]
    [Fintype P] {M : Finset (Finset V)} {m : ℕ} (I : Intervals M m P) :
    IvShell M m := by
  classical
  let _ : Fintype (LinearExtension P) := ‹Fintype P›
  let n := Fintype.card (LinearExtension P)
  let e : Fin n ≃o LinearExtension P := Fintype.orderIsoFinOfCardEq _ rfl
  let point (i : Fin n) : P := e i
  let idx (p : P) : Fin n := e.symm (toLinearExtension p)
  have left (p : P) : point (idx p) = p := e.apply_symm_apply _
  have right (i : Fin n) : idx (point i) = i := e.symm_apply_apply _
  have mono {p q : P} (h : p ≤ q) : idx p ≤ idx q :=
    e.symm.monotone (toLinearExtension.monotone h)
  let extend (f : P → Finset V) (k : ℕ) := if h : k < n then f (point ⟨k, h⟩) else ∅
  have at_idx (f : P → Finset V) (p : P) : extend f (idx p).val = f p := by
    simp [extend, (idx p).isLt, left]
  refine ⟨n, extend I.facet, extend I.base, ?_, ?_⟩
  · intro k hk
    simp only [extend, dite_eq_left hk]
    let p := point ⟨k, hk⟩
    refine ⟨I.size p, I.nested p, ?_⟩
    intro S htop
    constructor
    · rintro ⟨hS, fresh⟩
      obtain ⟨q, hbase, hfacet⟩ := I.cover S hS
      have hle := mono (I.least q p (Finset.Subset.trans hbase htop))
      have hr : idx p = ⟨k, hk⟩ := right _
      rw [hr] at hle
      have heq : idx q = ⟨k, hk⟩ := le_antisymm hle (le_of_not_gt (by
        intro earlier
        apply fresh (idx q).val earlier
        change S ⊆ extend I.facet (idx q).val
        rwa [at_idx]))
      have hqp : q = p := (left q).symm.trans (congrArg point heq)
      rw [hqp] at hbase
      exact hbase
    · intro hb
      refine ⟨I.inside p S hb htop, ?_⟩
      intro j hj hSj
      have hjn := hj.trans hk
      simp only [dite_eq_left hjn] at hSj
      have hle := mono (I.least p (point ⟨j, hjn⟩) (Finset.Subset.trans hb hSj))
      change idx (point ⟨k, hk⟩) ≤ idx (point ⟨j, hjn⟩) at hle
      rw [right, right] at hle
      exact (Nat.not_le_of_gt hj) hle
  · intro S hS
    obtain ⟨p, _, hp⟩ := I.cover S hS
    exact ⟨(idx p).val, (idx p).isLt, (at_idx I.facet p).symm ▸ hp⟩

theorem addSimplex : SPRD.SPRD_A := by
  classical
  intro V _ M N A R m hRA hdis hN hM
  obtain ⟨n, ⟨I⟩⟩ := intervals_of_shell hM
  have dis (p : Fin n) : Disjoint (I.facet p) A :=
    hdis _ (I.inside p _ (I.nested p) (Finset.Subset.refl _))
  apply Intervals.shell (P := Fin n)
  refine {
    facet := fun p => I.facet p ∪ A
    base := fun p => I.base p ∪ R
    size := fun p => by rw [Finset.card_union_of_disjoint (dis p), I.size]
    nested := fun p => Finset.union_subset_union (I.nested p) hRA
    inside := ?_
    least := ?_
    cover := ?_ }
  · intro p S hlo hhi
    have hb : I.base p ⊆ S \ A := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hlo (Finset.mem_union_left _ hx),
        Finset.disjoint_left.mp (dis p) (I.nested p hx)⟩
    have hF : S \ A ⊆ I.facet p := by
      intro x hx
      obtain ⟨hS, ha⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp (hhi hS)).resolve_right ha
    refine (hN S).2 ⟨S \ A, I.inside p _ hb hF, S ∩ A, ?_, Finset.inter_subset_right, ?_⟩
    · exact fun x hx => Finset.mem_inter.mpr ⟨hlo (Finset.mem_union_right _ hx), hRA hx⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
  · intro p q h
    apply I.least
    intro x hx
    exact (Finset.mem_union.mp (h (Finset.mem_union_left _ hx))).resolve_right
      (Finset.disjoint_left.mp (dis p) (I.nested p hx))
  · intro S hS
    obtain ⟨t, ht, a, hR, hA, rfl⟩ := (hN S).1 hS
    obtain ⟨p, hb, hF⟩ := I.cover t ht
    exact ⟨p, Finset.union_subset_union hb hR, Finset.union_subset_union hF hA⟩

theorem productShell : SPRD.SPRD_B := by
  classical
  intro r V _ X _ M N m f hinj hN hM
  choose n nonemptyI using fun j => intervals_of_shell (hM j)
  let I (j : Fin r) := Classical.choice (nonemptyI j)
  let P := (j : Fin r) → Fin (n j)
  let F (p : P) (j : Fin r) := (I j).facet (p j)
  let b (p : P) (j : Fin r) := (I j).base (p j)
  let pack (s : ∀ j, Finset (V j)) := Finset.univ.biUnion fun j => (s j).image (f j)
  have memPack (s : ∀ j, Finset (V j)) (y : X) :
      y ∈ pack s ↔ ∃ j, ∃ x ∈ s j, f j x = y := by simp [pack]
  have packMono {s t : ∀ j, Finset (V j)} (h : ∀ j, s j ⊆ t j) : pack s ⊆ pack t := by
    intro y hy
    obtain ⟨j, x, hx, he⟩ := (memPack s y).1 hy
    exact (memPack t y).2 ⟨j, x, h j hx, he⟩
  have nested (p : P) (j : Fin r) : b p j ⊆ F p j := (I j).nested (p j)
  have face (p : P) (j : Fin r) : F p j ∈ M j :=
    (I j).inside (p j) _ (nested p j) (Finset.Subset.refl _)
  apply Intervals.shell (P := P)
  refine {
    facet := fun p => pack (F p)
    base := fun p => pack (b p)
    size := ?_
    nested := fun p => packMono (nested p)
    inside := ?_
    least := ?_
    cover := ?_ }
  · intro p
    have hd : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
        (fun j => (F p j).image (f j)) := by
      intro j _ k _ hjk
      apply Finset.disjoint_left.mpr
      intro y hy hz
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hz
      have he := hinj j k x z ⟨_, face p j, hx⟩ ⟨_, face p k, hz⟩ (hxy.trans hzy.symm)
      exact hjk (congrArg Sigma.fst he)
    change (Finset.univ.biUnion (fun j => (F p j).image (f j))).card = _
    rw [Finset.card_biUnion hd]
    apply Finset.sum_congr rfl
    intro j _
    have hj : Set.InjOn (f j) (↑(F p j) : Set (V j)) := by
      intro x hx z hz he
      exact eq_of_heq (Sigma.mk.inj_iff.mp
        (hinj j j x z ⟨_, face p j, hx⟩ ⟨_, face p j, hz⟩ he)).2
    exact (Finset.card_image_of_injOn hj).trans ((I j).size (p j))
  · intro p S hlo hhi
    let s (j : Fin r) := (F p j).filter fun x => f j x ∈ S
    apply (hN S).2
    refine ⟨s, ?_, ?_⟩
    · intro j
      apply (I j).inside (p j)
      · intro x hx
        exact Finset.mem_filter.mpr ⟨nested p j hx, hlo ((memPack (b p) _).2 ⟨j, x, hx, rfl⟩)⟩
      · exact Finset.filter_subset _ _
    · intro y
      constructor
      · intro hy
        obtain ⟨j, x, hx, he⟩ := (memPack (F p) y).1 (hhi hy)
        exact ⟨j, x, Finset.mem_filter.mpr ⟨hx, he.symm ▸ hy⟩, he⟩
      · rintro ⟨j, x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
  · intro p q hsub j
    apply (I j).least (p j) (q j)
    intro x hx
    have hy := hsub ((memPack (b p) _).2 ⟨j, x, hx, rfl⟩)
    obtain ⟨k, z, hz, he⟩ := (memPack (F q) _).1 hy
    have heq := hinj k j z x ⟨_, face q k, hz⟩ ⟨_, face p j, nested p j hx⟩ he
    obtain ⟨rfl, hzx⟩ := Sigma.mk.inj_iff.mp heq
    exact eq_of_heq hzx ▸ hz
  · intro S hS
    obtain ⟨s, hs, hmem⟩ := (hN S).1 hS
    choose p hb hF using fun j => (I j).cover (s j) (hs j)
    have heq : S = pack s := Finset.ext fun y => (hmem y).trans (memPack s y).symm
    rw [heq]
    exact ⟨p, packMono hb, packMono hF⟩

end HXSPRDAux

theorem SPRD.unitProof_SPRD : SPRD.UNIT_SPRD := by
  exact ⟨HXSPRDAux.addSimplex, HXSPRDAux.productShell⟩

namespace NCON

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def UNIT_NCON : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z →
    Rblk Q F u 1 L b z ⊆ Ablk Q F u 1 L b ∧ (∀ t ∈ Mblk Q F u 1 L b, Disjoint t (Ablk Q F u 1 L b)) ∧
    ∀ σ, σ ∈ Ublk Q F u 1 L b \ Oblk Q F u 1 L tb b ↔
      ∃ t ∈ Mblk Q F u 1 L b \ Mpblk Q F u 1 L tb b, ∃ a, Rblk Q F u 1 L b z ⊆ a ∧ a ⊆ Ablk Q F u 1 L b ∧ σ = t ∪ a

end NCON

section NCONproof

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open HXRF in
theorem NCON.unitProof_NCON : NCON.UNIT_NCON := by
  classical
  intro Q F u L hn tb htb b z hz
  have hdis : ∀ t ∈ HXRF.Mblk Q F u 1 L b, Disjoint t (HXRF.Ablk Q F u 1 L b) := by
    intro t ht
    rw [Finset.disjoint_left]
    intro a ha hA
    exact (Finset.mem_filter.mp ht).2 a ha (Finset.mem_filter.mp hA).2
  have hjoin : ∀ f, f ∈ HXRF.Ublk Q F u 1 L b → ∃ a ⊆ HXRF.Ablk Q F u 1 L b, ∃ t ∈ HXRF.Mblk Q F u 1 L b, f = t ∪ a := by
    intro f hf
    refine ⟨f.filter (HXRF.IsNAtom Q F), ?_, f.filter (fun A => ¬ HXRF.IsNAtom Q F A), ?_, ?_⟩
    · intro A hA
      obtain ⟨hA, hN⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, hf, hA⟩, hN⟩
    · exact Finset.mem_filter.mpr ⟨HXRF.U03Aux.block_down hf (Finset.filter_subset _ _), fun A hA => (Finset.mem_filter.mp hA).2⟩
    · ext A; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have ho : ∀ s ∈ HXRF.Oblk Q F u 1 L tb b, ∀ t, t ⊆ s → t ∈ HXRF.Oblk Q F u 1 L tb b := by
    intro s hs t hsub
    obtain ⟨hu, hbefore⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨HXRF.U03Aux.block_down hu hsub, HXRF.U03Aux.before_down Q F u 1 L tb b _ hbefore _ hsub⟩
  have hold : ∀ a ⊆ HXRF.Ablk Q F u 1 L b, ∀ t ∈ HXRF.Mblk Q F u 1 L b,
      (a ∪ t ∈ HXRF.Oblk Q F u 1 L tb b ↔ ¬ HXRF.Rblk Q F u 1 L b z ⊆ a ∨ t ∈ HXRF.Mpblk Q F u 1 L tb b) := by
    intro a ha t ht
    have h := HXRF.U03Aux.old_of_vertical_steps ho (fun _ ha _ ht h => HXRF.U03Aux.missing_descent_old hn htb hz ha ht h)
      (fun a ha t ht v hv hnv hold => HXRF.U03Aux.ascent_step hn htb hz ha ht hv hnv hold) ha ht
    have hfull := HXRF.U03Aux.full_faces Q hn t ht
    simpa only [HXRF.Oblk, HXRF.Mpblk, Finset.mem_filter, hfull, ht, true_and] using h
  refine ⟨Finset.filter_subset _ _, hdis, fun σ => ?_⟩
  constructor
  · intro hσ
    obtain ⟨hU, hO⟩ := Finset.mem_sdiff.mp hσ
    obtain ⟨a, ha, t, ht, rfl⟩ := hjoin σ hU
    have h := hold a ha t ht
    rw [Finset.union_comm] at h
    have h1 : HXRF.Rblk Q F u 1 L b z ⊆ a := by by_contra hc; exact hO (h.2 (Or.inl hc))
    exact ⟨t, Finset.mem_sdiff.mpr ⟨ht, fun hc => hO (h.2 (Or.inr hc))⟩, a, h1, ha, rfl⟩
  · rintro ⟨t, ht, a, hR, ha, rfl⟩
    obtain ⟨hM, hM'⟩ := Finset.mem_sdiff.mp ht
    have h := hold a ha t hM
    rw [Finset.union_comm] at h
    refine Finset.mem_sdiff.mpr ⟨?_, fun hc => (h.1 hc).elim (fun h => h hR) hM'⟩
    refine HXRF.U03Aux.block_down (HXRF.U03Aux.full_faces Q hn t hM) ?_
    rw [Finset.union_comm]
    exact Finset.union_subset_union ha Finset.Subset.rfl

end NCONproof

namespace NDSC

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def UNIT_NDSC : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z →
    Ablk Q F u 1 L b = ∅ → NewFace Q F u 1 L tb b → ¬ JDescent Q F 1 z

end NDSC

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem NDSC.unitProof_NDSC : NDSC.UNIT_NDSC := by
  classical
  intro Q F u L hnf tb ho b z hz hA hnew hdesc
  obtain ⟨σ, hU, hnotOld⟩ := hnew
  have hM := (HXRF.U04Aux.nfree_pairs Q F u L tb b hA).1
  have hbefore := HXRF.U04Aux.B_old_of_J_descent Q F u L tb b z hnf ho hz hdesc
    (hM.symm ▸ hU)
  exact hnotOld (Finset.mem_filter.mpr ⟨hU, hbefore⟩)

namespace FACP

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The factors of a block: let `β` be a block of an untwisted member `K` in normal form, with the N-atoms `A_β`. There are finitely many irreducible factors `C_j` with a member
`K_j` in normal form `(S_j, v_j)` (same `F`), a block order `t_j` and a block (of `w_j`) without N-atoms, and maps `f_j` from the atoms of `C_j` to those of `Q`, together
injective on the vertices of the `K_j`, such that: the faces `τ` without N-atoms for which `τ ∪ A_β` is new are exactly the unions of the `f_j(s_j)`, `s_j` a new face
of the block of `w_j`; and `dim K + 1 = |A_β| + Σ (dim K_j + 1)`. -/
def FACT : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → ∀ tb, IsBlockOrder Q L tb → ∀ b : Q.G,
    ∃ (r : ℕ) (C : Fin r → CoxFactor) (v w : ∀ j, (C j).G) (S : ∀ j, Finset (C j).B) (t : ∀ j, (C j).G → ℕ)
      (f : ∀ j, AtomOf (CPFVtx (C j).B) → AtomOf (CPFVtx Q.B)),
      (∀ j, IsNF (C j) (S j) (v j) 1 ∧ IsBlockOrder (C j) (S j) (t j) ∧ Ablk (C j) F (v j) 1 (S j) (w j) = ∅) ∧
      (∀ j j' x x', ({x} : Finset _) ∈ piece (C j) (some F) (v j) 1 → ({x'} : Finset _) ∈ piece (C j') (some F) (v j') 1 → f j x = f j' x' →
        (⟨j, x⟩ : Σ j, AtomOf (CPFVtx (C j).B)) = ⟨j', x'⟩) ∧
      (∀ τ, τ ∈ Mblk Q F u 1 L b \ Mpblk Q F u 1 L tb b ↔
        ∃ s : ∀ j, Finset (AtomOf (CPFVtx (C j).B)),
          (∀ j, s j ∈ Ublk (C j) F (v j) 1 (S j) (w j) \ Oblk (C j) F (v j) 1 (S j) (t j) (w j)) ∧ ∀ y, y ∈ τ ↔ ∃ j, ∃ x ∈ s j, f j x = y) ∧
      dim (piece Q (some F) u 1) + 1 = ((Ablk Q F u 1 L b).card : ℤ) + ∑ j, (dim (piece (C j) (some F) (v j) 1) + 1)

def UNIT_FACP : Prop := TBRI.DIMRHO → FACT

end FACP

namespace HXFACPAux

open F1 F16 F18 HXRF HXRF.U04Aux

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open HXRF.U04Aux (jColour restrictedAction component_data identity_fiber_nfree joint_chart chartMap chart_new_iff raw_pair_new moveAtom_inv moveFace_inv moveAtom_verts preimageFace familyPack mem_familyPack familyPack_mem_iff link_complex linkCoord parabolic_vector)

/-- Reading a finite family of faces after mapping its tagged vertices. -/
private theorem mem_packed_image {r : ℕ} {B : Fin r → Type} [∀ j, LinearOrder (B j)]
    {A : Type} [DecidableEq A] (a : ∀ j, Finset (B j)) (k : (Σₗ j, B j) → A) (y : A) :
    y ∈ (HXRF.U04Aux.familyPack a).image k ↔ ∃ j, ∃ x ∈ a j, k (toLex ⟨j,x⟩) = y := by
  constructor
  · intro hy
    obtain ⟨⟨j,x⟩,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨j,x,(HXRF.U04Aux.mem_familyPack a j x).1 hx,rfl⟩
  · rintro ⟨j,x,hx,rfl⟩
    exact Finset.mem_image_of_mem k ((HXRF.U04Aux.mem_familyPack a j x).2 hx)

/-- Pull the tagged factor vertices back through a common simplicial chart. -/
private theorem pullback_factors {r : ℕ} {B : Fin r → Type} [∀ j, LinearOrder (B j)]
    {V W : Type} [LinearOrder V] [LinearOrder W] [Nonempty V]
    (X N : Finset (Finset V)) (Y : Finset (Finset W))
    (K T : ∀ j, Finset (Finset (B j)))
    (hX : IsComplex X) (hY : IsComplex Y) (hK : ∀ j, IsComplex (K j))
    (f : V → W) (g : (Σₗ j, B j) → W)
    (hf : Set.BijOn f ↑(verts X) ↑(verts Y))
    (hxf : ∀ s ⊆ verts X, s ∈ X ↔ s.image f ∈ Y)
    (hg : Set.BijOn g ↑(verts (joinF K)) ↑(verts Y))
    (hkg : ∀ s ⊆ verts (joinF K), s ∈ joinF K ↔ s.image g ∈ Y)
    (hN : N ⊆ X) (hT : ∀ j, T j ⊆ K j)
    (hc : ∀ a, (∀ j, a j ∈ K j) → ∀ τ ∈ X, τ.image f = (HXRF.U04Aux.familyPack a).image g →
      (τ ∈ N ↔ ∀ j, a j ∈ T j)) :
    ∃ k : ∀ j, B j → V,
      (∀ j j' x x', {x} ∈ K j → {x'} ∈ K j' → k j x = k j' x' →
        (⟨j,x⟩ : Σ j, B j) = ⟨j',x'⟩) ∧
      (∀ τ, τ ∈ N ↔ ∃ a : ∀ j, Finset (B j), (∀ j, a j ∈ T j) ∧
        ∀ y, y ∈ τ ↔ ∃ j, ∃ x ∈ a j, k j x = y) := by
  classical
  let inv (z : W) : V := if hz : ∃ x ∈ verts X, f x = z then hz.choose else Classical.arbitrary V
  have hs (z : W) (hz : z ∈ verts Y) : inv z ∈ verts X ∧ f (inv z) = z := by
    have hh : ∃ x ∈ verts X, f x = z := hf.surjOn hz
    simpa only [inv, dite_eq_left hh] using hh.choose_spec
  have hl (x : V) (hx : x ∈ verts X) : inv (f x) = x := by
    have hh := hs _ (hf.mapsTo hx)
    exact hf.injOn hh.1 hx hh.2
  let k (j : Fin r) (x : B j) := inv (g (toLex ⟨j,x⟩))
  have tag (j : Fin r) (x : B j) (hx : {x} ∈ K j) :
      toLex (⟨j,x⟩ : Σ j, B j) ∈ verts (joinF K) :=
    (F18.mem_verts_joinF K hK j x).2 ((F11.Iso.mem_verts _ _).2 hx)
  refine ⟨k,?_,?_⟩
  · intro j j' x x' hx hx' h
    have h₁ := tag j x hx
    have h₂ := tag j' x' hx'
    have he := congrArg f h
    change f (inv (g (toLex ⟨j,x⟩))) = f (inv (g (toLex ⟨j',x'⟩))) at he
    rw [(hs _ (hg.mapsTo h₁)).2, (hs _ (hg.mapsTo h₂)).2] at he
    exact congrArg ofLex (hg.injOn h₁ h₂ he)
  have repr (a : ∀ j, Finset (B j)) (τ : Finset V) (ht : τ ∈ X)
      (hm : τ.image f = (HXRF.U04Aux.familyPack a).image g) :
      ∀ y, y ∈ τ ↔ ∃ j, ∃ x ∈ a j, k j x = y := by
    have hinv : (τ.image f).image inv = τ := by
      rw [Finset.image_image]
      calc
        _ = τ.image id := Finset.image_congr (fun x hx => hl x (F18.JoinApi.face_subset_verts _ hX τ ht hx))
        _ = _ := Finset.image_id
    rw [hm, Finset.image_image] at hinv
    intro y
    rw [← hinv]
    exact mem_packed_image a (inv ∘ g) y
  intro τ
  constructor
  · intro hn
    have ht := hN hn
    have hy := (hxf τ (F18.JoinApi.face_subset_verts _ hX τ ht)).1 ht
    obtain ⟨s,hk,he⟩ := HXRF.U04Aux.preimageFace (joinF K) Y hY g hg hkg hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
    have has := Fintype.mem_piFinset.mp ha
    exact ⟨a,(hc a has τ ht he.symm).1 hn,repr a τ ht he.symm⟩
  · rintro ⟨a,ha,hτ⟩
    have has : ∀ j, a j ∈ K j := fun j => hT j (ha j)
    have hk := (HXRF.U04Aux.familyPack_mem_iff K a).2 has
    have hy := (hkg _ (F18.JoinApi.face_subset_verts _ (F18.joinF_isComplex K hK) _ hk)).1 hk
    obtain ⟨s,hx,hm⟩ := HXRF.U04Aux.preimageFace X Y hY f hf hxf hy
    have he : τ = s := Finset.ext (fun y => (hτ y).trans (repr a s hx hm y).symm)
    exact he ▸ (hc a has s hx hm).2 ha

/-- Change each factor's atom coordinates by an equivalence, including on singleton faces. -/
private theorem reindex_factors {r : ℕ} {B : Fin r → Type} [∀ j, LinearOrder (B j)]
    {V : Type} [LinearOrder V] (N : Finset (Finset V))
    (K T K' T' : ∀ j, Finset (Finset (B j))) (e : ∀ j, B j ≃ B j)
    (hK : ∀ j (a : Finset (B j)), a.image (e j) ∈ K' j ↔ a ∈ K j)
    (hT : ∀ j (a : Finset (B j)), a ∈ T j ↔ a.image (e j) ∈ T' j)
    (k : ∀ j, B j → V)
    (hi : ∀ j j' x x', {x} ∈ K j → {x'} ∈ K j' → k j x = k j' x' →
      (⟨j,x⟩ : Σ j, B j) = ⟨j',x'⟩)
    (hn : ∀ τ, τ ∈ N ↔ ∃ a : ∀ j, Finset (B j), (∀ j, a j ∈ T j) ∧
      ∀ y, y ∈ τ ↔ ∃ j, ∃ x ∈ a j, k j x = y) :
    ∃ f : ∀ j, B j → V,
      (∀ j j' x x', {x} ∈ K' j → {x'} ∈ K' j' → f j x = f j' x' →
        (⟨j,x⟩ : Σ j, B j) = ⟨j',x'⟩) ∧
      (∀ τ, τ ∈ N ↔ ∃ a : ∀ j, Finset (B j), (∀ j, a j ∈ T' j) ∧
        ∀ y, y ∈ τ ↔ ∃ j, ∃ x ∈ a j, f j x = y) := by
  classical
  let inv (j : Fin r) := (e j).symm
  have hs (j) (x : B j) (hx : {x} ∈ K' j) : {inv j x} ∈ K j :=
    (hK j _).1 (by simpa [inv] using hx)
  refine ⟨fun j x => k j (inv j x),?_,?_⟩
  · intro j j' x x' hx hx' hh
    have h := hi _ _ _ _ (hs _ _ hx) (hs _ _ hx') hh
    simpa [inv] using congrArg (fun p : Σ j, B j => (⟨p.1,e p.1 p.2⟩ : Σ j, B j)) h
  intro τ
  rw [hn]
  constructor
  · rintro ⟨a,ha,hm⟩
    refine ⟨fun j => (a j).image (e j),fun j => (hT j _).1 (ha j),?_⟩
    intro y
    rw [hm]
    constructor
    · rintro ⟨j,x,hx,rfl⟩
      exact ⟨j,e j x,Finset.mem_image_of_mem _ hx,by simp [inv]⟩
    · rintro ⟨j,z,hz,rfl⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨j,x,hx,by simp [inv]⟩
  · rintro ⟨a,ha,hm⟩
    refine ⟨fun j => (a j).image (inv j),fun j => (hT j _).2 ?_,?_⟩
    · simpa [inv,Finset.image_image,Function.comp_def] using ha j
    intro y
    rw [hm]
    constructor
    · rintro ⟨j,x,hx,rfl⟩
      exact ⟨j,inv j x,Finset.mem_image_of_mem _ hx,rfl⟩
    · rintro ⟨j,z,hz,rfl⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨j,x,hx,rfl⟩

private noncomputable def atomMotion (Q : CoxFactor) (w : Q.G) :
    AtomOf (CPFVtx Q.B) ≃ AtomOf (CPFVtx Q.B) where
  toFun := F43.Shared.amap (act Q.cs w)
  invFun := F43.Shared.amap (act Q.cs w⁻¹)
  left_inv := HXRF.U04Aux.moveAtom_inv Q w
  right_inv x := by simpa only [inv_inv] using HXRF.U04Aux.moveAtom_inv Q w⁻¹ x

private theorem block_link_dim (hρ : TBRI.DIMRHO) (Q : CoxFactor) (F : Refl)
    (u : Q.G) (L : Finset Q.B) (b : Q.G) (hnf : IsNF Q L u 1) :
    dim (piece Q (some F) u 1) + 1 =
      (Ablk Q F u 1 L b).card + dim (link (piece Q (some F) u 1) (Ablk Q F u 1 L b)) + 1 := by
  classical
  by_cases hA : Ablk Q F u 1 L b = ∅
  · simp [hA,link]
  · have hbelow : DimRhoBelow (Fintype.card Q.B) := fun C F' v S _ h => hρ C F' v S h
    have hd := unitProof_NLinkStep unitProof_RhoInv _ hbelow Q F u L (Nat.lt_succ_self _) hnf
      _ (negative_face Q F u L b hnf) ⟨Finset.nonempty_iff_ne_empty.mpr hA,
        fun a ha => (Finset.mem_filter.mp ha).2⟩
    rw [hρ Q F u L hnf]
    omega

set_option maxHeartbeats 2000000 in
private theorem factorization (hρ : TBRI.DIMRHO) : FACP.FACT := by
  classical
  intro Q F u L hnf tb ho b
  let I := negativeTypes Q F u L b
  let J := Finset.univ \ I
  obtain ⟨G,inst,N,cs,χ,ι,hM,hcol,hi,hin,hrange⟩ := restrict_types Q I
  letI : Group G := inst
  letI : Finite G := Finite.of_injective ι hin
  let e : J → Q.B := Subtype.val
  have hr (i : Q.B) : i ∉ I ↔ ∃ j : J, e j = i := by
    constructor
    · exact fun h => ⟨⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      exact (Finset.mem_sdiff.mp j.property).2
  obtain ⟨P,hP,hbij,_,_⟩ := component_presentation cs χ
  obtain ⟨v,hv,hmap⟩ := parabolic_action_link_data Q F u L b hnf cs χ e
    Subtype.val_injective hr hM hcol ι hi
  obtain ⟨vs,rfl⟩ := hbij.2 v
  obtain ⟨E,hdom,hE⟩ := HXRF.U04Aux.parabolic_vector Q L
  obtain ⟨y,hy,hframe,hn⟩ := HXRF.U04Aux.component_data Q F u L b P hP e
    Subtype.val_injective hr hM hcol ι hi hnf vs hv E hE
  choose w S hNF hw hst using hn
  choose t ht using fun j => exists_block_order (P.Q j) (S j)
  let vn (j : Fin P.r) := w j * vs j * (w j)⁻¹
  let A := Ablk Q F u 1 L b
  let X := link (piece Q (some F) u 1) A
  let Y := orbitC (cpf cs χ)
    (HXRF.U04Aux.restrictedAction cs χ (pelt P vs) (HXRF.U04Aux.jColour F))
  let K (j : Fin P.r) := piece (P.Q j) (some F) (vs j) 1
  let Kn (j : Fin P.r) := piece (P.Q j) (some F) (vn j) 1
  let T (j : Fin P.r) := rawBlockAt (P.Q j) F (vs j) (y j) \ rawOldAt (P.Q j) F (vs j) (y j)
  let Tn (j : Fin P.r) := Ublk (P.Q j) F (vn j) 1 (S j) (w j) \ Oblk (P.Q j) F (vn j) 1 (S j) (t j) (w j)
  let newFaces := Mblk Q F u 1 L b \ Mpblk Q F u 1 L tb b
  let f := F43.Shared.amap (HXRF.U04Aux.linkCoord Q F u L b e)
  let g := HXRF.U04Aux.chartMap P
  have hX : IsComplex X := HXRF.U04Aux.link_complex (piece_complex Q F u 1) (negative_face Q F u L b hnf)
  have hY : IsComplex Y := F16.orbitC_isComplex _ _ (F16.cpf_isComplex cs χ)
  have hK (j) : IsComplex (K j) := piece_complex _ F _ 1
  have hchart := HXRF.U04Aux.joint_chart F P hP vs
  have hN := HXRF.U04Aux.identity_fiber_nfree Q F u L tb b P hP e
    Subtype.val_injective hr hM hcol ι hi hnf ho vs hmap
  letI : Nonempty (AtomOf (CPFVtx Q.B)) := ⟨⟨∅⟩⟩
  obtain ⟨k,hkinj,hknew⟩ := pullback_factors X newFaces Y K T hX hY hK f g
    hmap.1 hmap.2 hchart.1 hchart.2
    (fun _ hs => M_in_ambient_link Q F u L b hnf (Finset.mem_sdiff.mp hs).1)
    (fun _ _ hs => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1)
    (HXRF.U04Aux.chart_new_iff Q F u L tb b P hP e Subtype.val_injective hr hM hcol ι hi
      hnf ho hrange hbij.2 E hdom hE y hy hframe vs)
  obtain ⟨fn,hfinj,hfnew⟩ := reindex_factors newFaces K T Kn Tn (fun j => atomMotion (P.Q j) (w j))
    (fun j a => moveFace_piece (P.Q j) F (vs j) (w j) a)
    (fun j a => HXRF.U04Aux.raw_pair_new (P.Q j) F (vs j) (S j) (t j) (w j) (y j)
      (hw j) (hst j) (ht j) a) k hkinj hknew
  refine ⟨P.r,P.Q,vn,w,S,t,fn,?_,hfinj,hfnew,?_⟩
  · exact fun j => ⟨hNF j,ht j,normalized_nfree_of_sheet (P.Q j) F (vs j) (S j) (w j) (hNF j) (hN j)⟩
  · have dX : dim X = dim Y := (F11.simpIso_homIso _ _
        (F43.Shared.simpIso_of_vmap X Y hX hY f hmap.1 hmap.2)).1
    have dJ : dim (joinF K) = dim Y := (F11.simpIso_homIso _ _
        (F43.Shared.simpIso_of_vmap (joinF K) Y (F18.joinF_isComplex K hK) hY g hchart.1 hchart.2)).1
    have dK (j) : dim (K j) = dim (Kn j) := (raw_pair_transport (P.Q j) F (vs j)
      (S j) (t j) (w j) (y j) (hw j) (hst j) (ht j)).1
    have dsum : (∑ j, (dim (K j) + 1)) = ∑ j, (dim (Kn j) + 1) :=
      Finset.sum_congr rfl (fun j _ => by rw [dK])
    have hd : dim (piece Q (some F) u 1) + 1 = A.card + dim X + 1 :=
      block_link_dim hρ Q F u L b hnf
    rw [dX,← dJ,dim_joinFamily K hK,dsum] at hd
    change dim (piece Q (some F) u 1) + 1 = (A.card : ℤ) + ∑ j, (dim (Kn j) + 1)
    omega

end HXFACPAux

theorem FACP.unitProof_FACP : FACP.UNIT_FACP := by
  exact HXFACPAux.factorization

namespace SBLK

open F1 F16 F18 HXRF SHL

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The statement FIRST at `Q`: the first block (`z = 1`) of an untwisted member in normal form, if it has no N-atoms, has an interval shelling by facets with `dim K + 1` atoms
(all its faces are new). -/
def FirstAt (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → ∀ tb, IsBlockOrder Q L tb → ∀ b, IsBlockMin Q L b 1 → Ablk Q F u 1 L b = ∅ →
    ∃ m : ℕ, (m : ℤ) = dim (piece Q (some F) u 1) + 1 ∧ IvShell (Ublk Q F u 1 L b \ Oblk Q F u 1 L tb b) m

/-- The new faces of EVERY block of every untwisted member of `Q` in normal form have an interval shelling by facets with `dim K + 1` atoms. -/
def BlocksAt (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → ∀ tb, IsBlockOrder Q L tb → ∀ b,
    ∃ m : ℕ, (m : ℤ) = dim (piece Q (some F) u 1) + 1 ∧ IvShell (Ublk Q F u 1 L b \ Oblk Q F u 1 L tb b) m

end SBLK

namespace TASV

open F1

def UNIT_TASV.{u, v} : Prop :=
  ∀ (V : Type u) [LinearOrder V] (ι : Type v) [Finite ι] (U O : Finset (Finset V)) (m : ℕ) (rk : ι → ℕ) (Fs : ι → Finset (Finset V))
    (τ : ι → Finset V → Finset V) (val : ι → Finset V → ℝ) (Own : ι → Finset V → Prop) (Fac : ι → Finset V → Finset V),
    IsComplex U → O ⊆ U → TASM.PieceData U O ((m : ℤ) - 1) rk Fs τ val Own Fac → SHL.IvShell (U \ O) m

end TASV

namespace HXTASVAux

/-- Number finite entries in increasing key order. An arbitrary finite numbering breaks ties. -/
theorem numberByKey {α K : Type*} [Fintype α] [LinearOrder K] (key : α → K) :
    ∃ pos : α ≃ Fin (Fintype.card α), ∀ a b, key a < key b → pos a < pos b := by
  classical
  let tie := Fintype.equivFin α
  let tagged (a : α) : K ×ₗ Fin (Fintype.card α) := toLex (key a, tie a)
  have inj : Function.Injective tagged := by
    intro a b h
    exact tie.injective (congrArg (fun t : K ×ₗ Fin (Fintype.card α) => (ofLex t).2) h)
  let : LinearOrder α := LinearOrder.lift' tagged inj
  let e := Fintype.orderIsoFinOfCardEq α rfl
  refine ⟨e.symm.toEquiv, fun a b h => ?_⟩
  apply e.symm.strictMono
  change tagged a < tagged b
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

end HXTASVAux

theorem TASV.unitProof_TASV : TASV.UNIT_TASV := by
  classical
  intro V _ ι _ U O m rk Fs τ val Own Fac hU hOU data
  let : Fintype ι := Fintype.ofFinite ι
  let E := (i : ι) × ↥(Fs i)
  let N := Fintype.card E
  let key (a : E) : ℕ ×ₗ Fin (Fintype.card ι) ×ₗ ℝ :=
    toLex (rk a.1, toLex (Fintype.equivFin ι a.1, -val a.1 a.2.val))
  obtain ⟨pos, hpos⟩ := HXTASVAux.numberByKey key
  let chosen (i : ι) (S : Finset V) (h : Own i S) : E :=
    ⟨i, ⟨Fac i S, (data.own i S h).2.1⟩⟩
  have earliest (i : ι) (S : Finset V) (h : Own i S) (a : E) (hs : S ⊆ a.2.val) :
      a = chosen i S h ∨ pos (chosen i S h) < pos a := by
    rcases a with ⟨j, F, hF⟩
    rcases data.far i S h j F hF hs with heq | hr
    · subst j
      by_cases he : F = Fac i S
      · subst F
        exact Or.inl rfl
      · apply Or.inr
        apply hpos
        exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,
          Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, neg_lt_neg (data.first i S h F hF hs he)⟩)⟩)
    · apply Or.inr
      apply hpos
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hr)
  have intervalAt (a : E) (S : Finset V) (hs : S ⊆ a.2.val) :
      (S ∉ O ∧ ∀ b : E, pos b < pos a → ¬ S ⊆ b.2.val) ↔ τ a.1 a.2.val ⊆ S := by
    constructor
    · rintro ⟨hnew, hbefore⟩
      have hSU := hU.2 _ (data.facet a.1 _ a.2.property).1 S hs
      obtain ⟨i, h⟩ := data.cover S hSU hnew
      rcases earliest i S h a hs with rfl | hlt
      · exact (data.interval i _ (data.own i S h).2.1 S hs).mpr ⟨h, rfl⟩
      · exact (hbefore _ hlt (data.own i S h).2.2).elim
    · intro hτ
      obtain ⟨h, he⟩ := (data.interval a.1 _ a.2.property S hs).mp hτ
      have ha : chosen a.1 S h = a := by
        rcases a with ⟨i, F, hF⟩
        change Fac i S = F at he
        subst F
        rfl
      refine ⟨(data.own _ _ h).1, fun b hb hSb => ?_⟩
      rcases earliest a.1 S h b hSb with heq | hlt
      · exact (ne_of_lt hb) (congrArg pos (heq.trans ha))
      · rw [ha] at hlt
        exact (not_lt_of_gt hb) hlt
  let Fc (k : ℕ) : Finset V := if hk : k < N then (pos.symm ⟨k, hk⟩).2.val else ∅
  let T (k : ℕ) : Finset V :=
    if hk : k < N then τ (pos.symm ⟨k, hk⟩).1 (pos.symm ⟨k, hk⟩).2.val else ∅
  have hFc (a : E) : Fc (pos a).val = a.2.val := by
    calc
      Fc (pos a).val = (pos.symm (pos a)).2.val := dite_eq_left (pos a).isLt
      _ = a.2.val := congrArg (fun b : E => b.2.val) (pos.symm_apply_apply a)
  have hT (a : E) : T (pos a).val = τ a.1 a.2.val := by
    calc
      T (pos a).val = τ (pos.symm (pos a)).1 (pos.symm (pos a)).2.val :=
        dite_eq_left (pos a).isLt
      _ = τ a.1 a.2.val := congrArg (fun b : E => τ b.1 b.2.val) (pos.symm_apply_apply a)
  refine ⟨N, Fc, T, ?_, ?_⟩
  · intro k hk
    let a := pos.symm ⟨k, hk⟩
    have ha : (pos a).val = k := congrArg Fin.val (pos.apply_symm_apply ⟨k, hk⟩)
    rw [← ha, hFc, hT]
    obtain ⟨_, hcard, hsub⟩ := data.facet a.1 _ a.2.property
    refine ⟨by omega, hsub, ?_⟩
    · intro S hs
      rw [← intervalAt a S hs, Finset.mem_sdiff, and_iff_right (hU.2 _ (data.facet a.1 _ a.2.property).1 S hs)]
      apply and_congr_right
      intro _
      constructor
      · intro h b hb
        simpa only [hFc] using h (pos b).val hb
      · intro h j hj
        let b := pos.symm ⟨j, lt_trans hj (pos a).isLt⟩
        have hb : (pos b).val = j := congrArg Fin.val (pos.apply_symm_apply _)
        have hlt : pos b < pos a := (show (pos b).val < (pos a).val by simpa only [hb] using hj)
        rw [← hb, hFc]
        exact h b hlt
  · intro S hS
    obtain ⟨hSU, hSO⟩ := Finset.mem_sdiff.mp hS
    obtain ⟨i, h⟩ := data.cover S hSU hSO
    let a := chosen i S h
    refine ⟨(pos a).val, (pos a).isLt, ?_⟩
    rw [hFc]
    exact (data.own i S h).2.2

namespace TPCO

open F1 F16 F18 HXRF THMT

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def PIECEO : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 h : Q.G) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)), IsChart Q F q g0 h r → HXU06.Nq Q q = ∅ →
    ∀ Kc : Finset (Finset (Fin n → ℝ)), (∀ S, S ∈ Kc ↔ ∃ T, IsCell Q F q g0 h r S T) → ∀ Ds ⊆ walls n, BASEPT.Setting Kc (walls n) Ds ∅

def UNIT_TPCO : Prop := FRC.FRC_A → FRC.FRC_B → REA.REA_A → REA.REA_B → REA.REA_C → PIECEO

end TPCO

namespace HXTPCOAux

open F1 F16 F18 HXRF THMT BASEPT

open scoped BigOperators

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Sums

variable {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]

theorem relInt_image_iff {ι : Type*} [DecidableEq E] (T : Finset ι) (f : ι → E) (v : E) :
    v ∈ RelInt (T.image f) ↔ ∃ k : ι → ℝ, (∀ i ∈ T, 0 < k i) ∧ v = ∑ i ∈ T, k i • f i := by
  classical
  let B (e : E) := T.filter (fun i => f i = e)
  have bn {e} (he : e ∈ T.image f) : (B e).Nonempty := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i => c (f i) / ((B (f i)).card : ℝ), fun i hi =>
      div_pos (hc _ (Finset.mem_image_of_mem _ hi))
        (Nat.cast_pos.mpr (Finset.card_pos.mpr (bn (Finset.mem_image_of_mem _ hi)))), ?_⟩
    rw [Finset.sum_comp (s := T) (fun e => (c e / ((B e).card : ℝ)) • e) f]
    apply Finset.sum_congr rfl
    intro e he
    change c e • e = (B e).card • ((c e / ((B e).card : ℝ)) • e)
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp [Nat.ne_of_gt (Finset.card_pos.mpr (bn he))]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun e => ∑ i ∈ B e, c i, fun e he => Finset.sum_pos
      (fun i hi => hc i (Finset.mem_filter.mp hi).1) (bn he), ?_⟩
    symm
    calc
      _ = ∑ e ∈ T.image f, ∑ i ∈ B e, c i • f i := by
        apply Finset.sum_congr rfl
        intro e he
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem f hi) _

theorem relInt_map [DecidableEq D] (L : E →ₗ[ℝ] D) (S : Finset E) :
    L '' RelInt S = RelInt (S.image L) := by
  ext y
  rw [relInt_image_iff]
  constructor
  · rintro ⟨x, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, by simp⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨k, hk, rfl⟩, by simp⟩

theorem relInt_nonneg {n : ℕ} {S : Finset (Fin n → ℝ)} (h : ∀ s ∈ S, ∀ i, 0 ≤ s i)
    {s} (hs : s ∈ RelInt S) : ∀ i, 0 ≤ s i := by
  obtain ⟨c, hc, rfl⟩ := hs
  intro i
  simpa [Finset.sum_apply] using Finset.sum_nonneg
    (s := S) (fun e he => mul_nonneg (hc e he).le (h e he i))

end Sums

section Chart

variable {Q : CoxFactor} {F : Refl} {q : Q.B →₀ ℝ} {g0 h : Q.G} {n : ℕ}
  {r : Fin n → (Q.B →₀ ℝ)} {S S' : Finset (Fin n → ℝ)} {T : Finset (Q.B →₀ ℝ)}

noncomputable abbrev chartVec (Q : CoxFactor) (h : Q.G) {n : ℕ} (r : Fin n → (Q.B →₀ ℝ)) :=
  (grp Q h⁻¹).comp (Fintype.linearCombination ℝ r)

noncomputable abbrev chartPt (Q : CoxFactor) (h : Q.G) {n : ℕ} (r : Fin n → (Q.B →₀ ℝ)) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).toLinearMap.comp (chartVec Q h r)

theorem vec_inj (hr : LinearIndependent ℝ r) : Function.Injective (chartVec Q h r) :=
  (HXU06.U06sAux.grp_injective Q h⁻¹).comp hr.fintypeLinearCombination_injective

theorem cell_image (hc : IsCell Q F q g0 h r S T) :
    chartVec Q h r '' (S : Set _) = Mv Q F '' (T : Set _) := by
  have eq := congrArg (Set.image (grp Q h⁻¹)) hc.2.2
  change (fun x => grp Q h⁻¹ (comb Q r x)) '' (S : Set _) = _
  simpa only [Set.image_image, Function.comp_def,
    show ∀ x, grp Q h⁻¹ (grp Q h x) = x from fun x => by
      simpa using grp_inv_apply Q h⁻¹ x] using eq

theorem cell_relInt (hc : IsCell Q F q g0 h r S T) (hr : LinearIndependent ℝ r) (s : Fin n → ℝ) :
    s ∈ RelInt S ↔ ∃ k : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < k a) ∧
      chartVec Q h r s = ∑ a ∈ T, k a • Mv Q F a := by
  classical
  have hi : S.image (chartVec Q h r) = T.image (Mv Q F) := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image] using cell_image hc
  rw [← relInt_image_iff, ← hi, ← relInt_map]
  exact ((vec_inj hr).mem_set_image).symm

theorem point_face (hf : FRC.FRC_A) (hc : IsCell Q F q g0 h r S T) (hr : LinearIndependent ℝ r)
    {s} (hs : s ∈ RelInt S) : FRC.Cell Q F T (chartVec Q h r s) := by
  obtain ⟨k,hk,he⟩ := (cell_relInt hc hr s).mp hs
  rw [he]
  exact ((hf Q F).2 T hc.1.2.1 k hk).2

theorem restrict_cell (hc : IsCell Q F q g0 h r S T) (inc : S' ⊆ S) :
    ∃ T', IsCell Q F q g0 h r S' T' := by
  classical
  let P (a : Q.B →₀ ℝ) := grp Q h (Mv Q F a) ∈ comb Q r '' (S' : Set _)
  let T' := T.filter P
  have memT {a} : a ∈ T' ↔ a ∈ T ∧ P a := Finset.mem_filter
  have act (a : Q.B →₀ ℝ) : grp Q (HXU06.cK Q F) a = cKb Q F a := by cases F <;> rfl
  have same (a) : Mv Q F (cKb Q F a) = Mv Q F a := by
    simp only [Mv, U09b2Aux.k_twice, add_comm (lam Q (cKb Q F a))]
  obtain ⟨hq, ⟨hg, hp, hi⟩, hreal⟩ := hc.1
  have stable {a} (ha : a ∈ T) : cKb Q F a ∈ T := by
    rw [← hi, ← act]
    exact Finset.mem_image_of_mem _ ha
  have step {a} (ha : a ∈ T') : cKb Q F a ∈ T' := by
    obtain ⟨ha,hp'⟩ := memT.mp ha
    exact memT.mpr ⟨stable ha, by simpa only [P, same] using hp'⟩
  refine ⟨T', ⟨hq, ⟨(gammaC_isComplex Q.cs Q.chi).2 T hg T' (Finset.filter_subset ..),
    fun a ha => hp a (memT.mp ha).1, ?_⟩, fun a ha => hreal a (memT.mp ha).1⟩,
    fun s hs => hc.2.1 s (inc hs), ?_⟩
  · ext a
    constructor
    · rintro ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      rw [act]
      exact step hb
    · intro ha
      exact Finset.mem_image.mpr ⟨_, step ha, (act _).trans (U09b2Aux.k_twice Q F a)⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      have hm : comb Q r s ∈ (fun a => grp Q h (Mv Q F a)) '' (T : Set _) :=
        hc.2.2 ▸ Set.mem_image_of_mem _ (inc hs)
      obtain ⟨a,ha,he⟩ := hm
      exact ⟨a, memT.mpr ⟨ha,s,hs,he.symm⟩,he⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact (memT.mp ha).2

theorem cone_complex (hf : FRC.FRC_A) (hl : REA.REA_C) (hr : LinearIndependent ℝ r)
    {K : Finset (Finset (Fin n → ℝ))}
    (hK : ∀ S, S ∈ K ↔ ∃ T, IsCell Q F q g0 h r S T) : IsConeComplex K := by
  constructor
  · intro S hS S' inc
    obtain ⟨T,hc⟩ := (hK S).mp hS
    exact (hK S').mpr (restrict_cell hc inc)
  constructor
  · intro S hS
    obtain ⟨T,hc⟩ := (hK S).mp hS
    have li := (hl Q F T hc.1.2.1).2
    rw [← cell_image hc] at li
    exact LinearIndependent.of_comp (chartVec Q h r) (li.comp_of_image (vec_inj hr).injOn)
  · rintro S hS S' hS' ⟨s,hs,hs'⟩
    obtain ⟨T,hc⟩ := (hK S).mp hS
    obtain ⟨T',hc'⟩ := (hK S').mp hS'
    have f := point_face hf hc hr hs
    have f' := point_face hf hc' hr hs'
    obtain ⟨k,hk,he⟩ := (cell_relInt hc hr s).mp hs
    have c0 := ((hf Q F).2 T hc.1.2.1 k hk).1
    rw [← he] at c0
    obtain rfl := ((hf Q F).1 _ c0).1.unique f f'
    exact Finset.coe_injective ((vec_inj hr).image_injective ((cell_image hc).trans (cell_image hc').symm))

theorem cell_of_realised (hf : FRC.FRC_A) (hc : IsChart Q F q g0 h r) {s : Fin n → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hv : chartVec Q h r s ∈ FRC.C0v Q F)
    (hfT : FRC.Cell Q F T (chartVec Q h r s)) (ht : FRC.RealAt Q F (h⁻¹ * g0 * h) T) :
    ∃ S, IsCell Q F q g0 h r S T ∧ s ∈ RelInt S := by
  classical
  obtain ⟨_,_,hq,hr,_,lift⟩ := hc
  obtain ⟨k,hk,he⟩ := (((hf Q F).1 _ hv).2 T hfT).1
  have realC : RealCell Q F q g0 h T := ⟨hq,hfT.1,ht⟩
  have eq := congrArg (grp Q h) he
  change grp Q h (grp Q h⁻¹ (comb Q r s)) = _ at eq
  rw [grp_inv_apply, map_sum] at eq
  simp only [map_smul] at eq
  have hex := lift T realC k hk ⟨s,hs,eq.symm⟩
  let f (a : Q.B →₀ ℝ) := if ha : a ∈ T then (hex a ha).choose else 0
  have spec (a) (ha : a ∈ T) : (∀ i, 0 ≤ f a i) ∧ grp Q h (Mv Q F a) = comb Q r (f a) := by
    simpa only [f,dite_eq_left ha] using (hex a ha).choose_spec
  let S := T.image f
  have cell : IsCell Q F q g0 h r S T := by
    refine ⟨realC, ?_, ?_⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact (spec a ha).1
    · change comb Q r '' ((T.image f : Finset _) : Set _) = _
      rw [Finset.coe_image, Set.image_image]
      exact Set.image_congr fun a ha => (spec a ha).2.symm
  exact ⟨S,cell,(cell_relInt cell hr s).mpr ⟨k,hk,he⟩⟩

theorem ell_conj (hg : FRC.Ell Q q g0) (hh : grp Q h q = q) :
    FRC.Ell Q q (h⁻¹ * g0 * h) := by
  have inv (w : Q.G) (a b : Q.B →₀ ℝ) : bf Q (grp Q w a) (grp Q w b) = bf Q a b :=
    U07Aux.form_invariant Q w a b
  have cancel (v) : grp Q h⁻¹ (grp Q h v) = v := by simpa using grp_inv_apply Q h⁻¹ v
  have hi : grp Q h⁻¹ q = q := by simpa only [hh] using cancel q
  have maps {w : Q.G} (hw : grp Q w q = q) {a} (ha : a ∈ RSD.PhiG Q q) :
      grp Q w a ∈ RSD.PhiG Q q := by
    refine ⟨HXU06.U06sAux.grp_mem_roots Q w ha.1, ?_⟩
    simpa only [hw, ha.2] using inv w a q
  intro x
  rw [HXU06.U06sAux.grp_mul_apply, HXU06.U06sAux.grp_mul_apply]
  constructor
  · intro hfix a ha
    have e := congrArg (grp Q h) hfix
    rw [grp_inv_apply] at e
    exact (inv h a x).symm.trans ((hg _).mp e _ (maps hh ha))
  · intro orth
    apply (HXU06.U06sAux.grp_injective Q h)
    rw [grp_inv_apply]
    apply (hg _).mpr
    intro a ha
    have z := orth _ (maps hi ha)
    simpa only [grp_inv_apply, z] using inv h (grp Q h⁻¹ a) x

theorem chart_domain (hc : IsChart Q F q g0 h r) :
    ∀ v : Q.B →₀ ℝ, ⇑v ∈ KA Q h r →
      v ∈ RSD.Dq Q F q ∧ v ∈ FRC.C0v Q F ∧ grp Q (h⁻¹ * g0 * h) v = -v := by
  classical
  rintro v ⟨s, hs, he⟩
  have ev : v = grp Q h⁻¹ (comb Q r s) := DFunLike.coe_injective he
  subst v
  obtain ⟨_,_,_,_,rays,_⟩ := hc
  have expand : grp Q h⁻¹ (comb Q r s) = ∑ i, s i • grp Q h⁻¹ (r i) := by
    simp [comb]
  constructor
  · rw [expand]
    constructor
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (rays i).2.1.1
    · intro g hg hp
      change (RSIDE.InInv Q _ g → epsJ F * (HXU06.gf Q g) _ ≤ 0) ∧
        (¬ RSIDE.InInv Q _ g → 0 ≤ epsJ F * (HXU06.gf Q g) _)
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      constructor
      · intro ha
        apply Finset.sum_nonpos
        intro i _
        rw [mul_left_comm]
        exact mul_nonpos_of_nonneg_of_nonpos (hs i) (((rays i).2.1.2 g hg hp).1 ha)
      · intro ha
        apply Finset.sum_nonneg
        intro i _
        rw [mul_left_comm]
        exact mul_nonneg (hs i) (((rays i).2.1.2 g hg hp).2 ha)
  constructor
  · choose x hpos hsupp heq using fun i => (rays i).2.2
    refine ⟨fun j => ∑ i, s i * x i j, fun j => Finset.sum_nonneg
      (fun i _ => mul_nonneg (hs i) (hpos i j)), fun j hj => by simp [hsupp _ j hj], ?_⟩
    rw [expand]
    calc
      _ = ∑ i, (epsJ F / 2) • ∑ j, (s i * x i j) • simpleRoot j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [heq i, smul_comm (s i), Finset.smul_sum]
        simp only [smul_smul]
      _ = _ := by rw [← Finset.smul_sum, Finset.sum_comm]; simp_rw [Finset.sum_smul]
  · rw [HXU06.U06sAux.grp_mul_apply, HXU06.U06sAux.grp_mul_apply, grp_inv_apply,
      ← map_neg]
    congr 1
    simp [comb, fun i => (rays i).1, Finset.sum_neg_distrib]

theorem convex_KA : Convex ℝ (KA Q h r) := by
  have eq : KA Q h r = chartPt Q h r '' (Set.Ici (0 : Fin n → ℝ)) := by
    ext y
    exact ⟨fun ⟨s,hs,he⟩ => ⟨s,hs,he.symm⟩, fun ⟨s,hs,he⟩ => ⟨s,hs,he.symm⟩⟩
  rw [eq]
  exact (convex_Ici _).linear_image _

end Chart

theorem pieceo (faces : FRC.FRC_A) (realise : REA.REA_A) (simplicial : REA.REA_C) :
    TPCO.PIECEO := by
  classical
  intro Q F q g0 h n r hc hn K hK Ds hDs
  have memX (s : Fin n → ℝ) : s ∈ Xset (walls n) ∅ ↔ ∀ i, 0 ≤ s i := by
    simp [Xset, walls]
  refine ⟨cone_complex faces simplicial hc.2.2.2.1 hK, hDs, ?_, ?_⟩
  · intro S hS _ s hs
    obtain ⟨T, cell⟩ := (hK S).mp hS
    exact (memX s).mpr (relInt_nonneg cell.2.1 hs)
  · intro s hx
    have hs := (memX s).mp hx
    have ka : ptc Q h r s ∈ KA Q h r := ⟨s, hs, rfl⟩
    have dom := chart_domain hc (chartVec Q h r s) ka
    obtain ⟨T, hT, _⟩ := ((faces Q F).1 _ dom.2.1).1
    have new_eq : REA.NewIn Q F q (KA Q h r) = KA Q h r := by
      ext y
      simp [REA.NewIn, REA.NewT, hn]
    have zero_mem : (0 : Q.B → ℝ) ∈ KA Q h r :=
      ⟨0, fun _ => le_rfl, (map_zero (chartPt Q h r)).symm⟩
    have component : KA Q h r ⊆ connectedComponentIn (REA.NewIn Q F q (KA Q h r)) 0 := by
      rw [new_eq]
      exact (convex_KA (Q := Q) (h := h) (r := r)).isPreconnected.subset_connectedComponentIn
        zero_mem (fun _ hy => hy)
    have cell_zero : FRC.Cell Q F ∅ 0 :=
      ⟨⟨(gammaC_isComplex Q.cs Q.chi).1, by simp, by simp⟩,
        fun _ => 1, by simp, by simp⟩
    have real_zero : FRC.RealAt Q F (h⁻¹ * g0 * h) ∅ := by simp [FRC.RealAt]
    have ht := realise Q F q _ hc.1 (ell_conj hc.2.1 hc.2.2.1) _ (chart_domain hc)
      0 (new_eq.symm ▸ zero_mem) 0 ∅ rfl cell_zero real_zero
      (ptc Q h r s) (component ka) (chartVec Q h r s) T rfl hT
    obtain ⟨S, cell, hrel⟩ := cell_of_realised faces hc hs dom.2.1 hT ht
    exact ⟨S, (hK S).mpr ⟨T, cell⟩, hrel⟩

end HXTPCOAux

theorem TPCO.unitProof_TPCO : TPCO.UNIT_TPCO := by
  intro faces _ realise _ simplicial
  exact HXTPCOAux.pieceo faces realise simplicial

namespace FRST

def UNIT_FRST : Prop :=
  RSD.RSD_2 → FRC.FRC_A → FRC.FRC_B → FRC.FRC_C → REA.REA_A → REA.REA_B → REA.REA_C → CHT.CHT_B → CHT.CHT_C → CHT.CHT_D → CHT.CHT_E →
  BASEPT.UNIT_BASEPT.{0} → TKINK.UNIT_TKINK.{0} → TASV.UNIT_TASV.{0, 0} → TLIFT.LIFT → TPCO.PIECEO → TORD.ORD → DIMCH.DIMCH_A → TBRI.DIMRHO →
    ∀ Q : F18.CoxFactor, SBLK.FirstAt Q

end FRST

namespace HXFRSTAux

open F1 F16 F18 HXRF THMT

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem blockComplex (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (b : Q.G) :
    IsComplex (Ublk Q F u 1 L b) := by
  classical
  have hK := HXU06.U06oAux.memberComplex Q F u
  refine ⟨Finset.mem_filter.mpr ⟨hK.1, 1, Subgroup.one_mem _, by simp [InSheet]⟩, ?_⟩
  intro S hS T hT
  obtain ⟨hm, hb⟩ := Finset.mem_filter.mp hS
  exact Finset.mem_filter.mpr ⟨hK.2 S hm T hT, HXU06.U06oAux.inBlock_down Q L hb hT⟩

private theorem first_old_void (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (b : Q.G) (htb : IsBlockOrder Q L tb)
    (hmin : IsBlockMin Q L b 1) : Oblk Q F u δ L tb b = ∅ := by
  classical
  obtain ⟨⟨g, hg, he⟩, hlen⟩ := hmin
  have hk : kap Q L b = 0 := hlen.symm.trans (Q.cs.length_eq_zero_iff.mpr rfl)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨b', hlt, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2
  by_cases hk' : kap Q L b' = 0
  · have hn : ({n | ∃ a ∈ F16.parabolic Q.cs ↑L, Q.cs.length (a * b' * cw Q) = n} : Set ℕ).Nonempty :=
      ⟨_, 1, Subgroup.one_mem _, rfl⟩
    obtain ⟨a, ha, hlen'⟩ := Nat.sInf_mem hn
    change Q.cs.length (a * b' * cw Q) = kap Q L b' at hlen'
    have ha' := Q.cs.length_eq_zero_iff.mp (hlen'.trans hk')
    have hab : a * b' = g * b := mul_right_cancel (ha'.trans he)
    have heq : b' * b⁻¹ = a⁻¹ * g := by
      calc
        b' * b⁻¹ = a⁻¹ * (a * b') * b⁻¹ := by group
        _ = a⁻¹ * g := by rw [hab]; group
    exact hlt.ne ((htb.1 b b').mpr (heq ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ ha) hg)).symm
  · exact (not_lt_of_gt (htb.2 b b' (by omega))) hlt

private theorem first_nq_empty (Q : CoxFactor) (L : Finset Q.B) :
    HXU06.Nq Q (qv Q L 1) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hpos, hneg⟩ := hr
  change bf Q r (grp Q (1 : Q.G)⁻¹ (eL Q L)) < 0 at hneg
  rw [inv_one, U09pAux.grp_one, U09b2Aux.pair_comm, U09b2Aux.expand_pair] at hneg
  apply (not_lt_of_ge _ hneg)
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hpos.2 j)
    (by rw [eL_pair Q L (U09b2Aux.omega_exists Q)]; split <;> norm_num)

theorem existsRegular (Q : CoxFactor) (q : Q.B →₀ ℝ) (g0 : Q.G) :
    ∃ d, CHT.RegE Q q g0 d := by
  let E : Submodule ℝ (Q.B →₀ ℝ) := (grp Q g0).eqLocus (-LinearMap.id)
  obtain ⟨d, hd, h⟩ := U09pAux.generic_point E (U09pAux.allRoots Q)
    (F16.CoxeterMatrix.geometricForm Q.M)
  exact ⟨d, hd, fun g hg hx => h g ((U09pAux.mem_allRoots Q).2 hg.1) hx⟩

section Geometry

variable (Q : CoxFactor)

local notation "V" => (Q.B →₀ ℝ)

private theorem act_mul (g h : Q.G) (x : V) : grp Q (g * h) x = grp Q g (grp Q h x) :=
  F16.Glue.geometricRepresentation_mul_apply Q.cs g h x

private theorem act_cancel (h : Q.G) (x : V) : grp Q h⁻¹ (grp Q h x) = x := by
  simpa only [inv_inv] using grp_inv_apply Q h⁻¹ x

private theorem form_move (h : Q.G) (g x : V) :
    bf Q (grp Q h⁻¹ g) x = bf Q g (grp Q h x) := by
  have e := F16.Glue.geometricForm_geometricRepresentation Q.cs h (grp Q h⁻¹ g) x
  change bf Q (grp Q h (grp Q h⁻¹ g)) (grp Q h x) = bf Q (grp Q h⁻¹ g) x at e
  rwa [grp_inv_apply, eq_comm] at e

private theorem phi_act {q : V} {h : Q.G} (hh : grp Q h q = q) {g : V}
    (hg : g ∈ RSD.PhiG Q q) : grp Q h⁻¹ g ∈ RSD.PhiG Q q :=
  ⟨U07Aux.root_action Q _ _ hg.1, by rw [form_move, hh]; exact hg.2⟩

private theorem ell_conj {q : V} {g0 h : Q.G} (he : FRC.Ell Q q g0)
    (hh : grp Q h q = q) : FRC.Ell Q q (h⁻¹ * g0 * h) := by
  have hhi : grp Q h⁻¹ q = q := (congrArg (grp Q h⁻¹) hh).symm.trans (act_cancel Q h q)
  intro x
  have hc : grp Q (h⁻¹ * g0 * h) x = x ↔ grp Q g0 (grp Q h x) = grp Q h x := by
    rw [act_mul, act_mul]
    constructor
    · intro e
      simpa only [grp_inv_apply] using congrArg (grp Q h) e
    · intro e
      rw [e, act_cancel]
  rw [hc, he]
  constructor
  · intro H g hg
    have hmem : grp Q h g ∈ RSD.PhiG Q q := by simpa using phi_act Q hhi hg
    simpa only [← form_move, act_cancel] using H _ hmem
  · intro H g hg
    rw [← form_move]
    exact H _ (phi_act Q hh hg)

private theorem real_inE {F : F16.Refl} {q : V} {g0 h : Q.G} {T : Finset V}
    (ht : RealCell Q F q g0 h T) {a : V} (ha : a ∈ T) :
    CHT.InE Q g0 (grp Q h (Mv Q F a)) := by
  have e := congrArg (grp Q h) ((ht.2.2 a ha).1)
  simpa only [CHT.InE, act_mul, grp_inv_apply, map_neg] using e

private theorem cK_eq (F : F16.Refl) : HXU06.cK Q F = HXRF.cK Q F := by cases F <;> rfl

private theorem partner_mem {F : F16.Refl} {T : Finset V} (ht : HXU06.IsOmFace Q F T)
    {a : V} (ha : a ∈ T) : cKb Q F a ∈ T := by
  have e := ht.2.2
  rw [cK_eq] at e
  exact e ▸ Finset.mem_image_of_mem (grp Q (HXRF.cK Q F)) ha

private theorem atom_mem_C0 (f : FRC.FRC_A) {F : F16.Refl} {T : Finset V}
    (ht : HXU06.IsOmFace Q F T) {a : V} (ha : a ∈ T) : Mv Q F a ∈ FRC.C0v Q F := by
  classical
  let a' := cKb Q F a
  have ha' : a' ∈ T := partner_mem Q ht ha
  have back : cKb Q F a' = a := by simpa only [a', cKb, cK_eq] using HXU06.U06oAux.cK_involutive Q F a
  have sub : ({a, a'} : Finset V) ⊆ T := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr ha')
  have face : HXU06.IsOmFace Q F {a, a'} :=
    ⟨(F16.gammaC_isComplex Q.cs Q.chi).2 _ ht.1 _ sub, fun b hb => ht.2.1 b (sub hb), by
      rw [cK_eq]
      change Finset.image (cKb Q F) {a, a'} = {a, a'}
      simp only [Finset.image_insert, Finset.image_singleton, back]
      exact Finset.pair_comm ..⟩
  have same : Mv Q F a' = Mv Q F a := by
    simp only [Mv, back]
    rw [add_comm]
  by_cases e : a = a'
  · have s : HXU06.IsOmFace Q F {a} := by simpa only [← e, Finset.pair_eq_singleton] using face
    simpa using ((f Q F).2 {a} s (fun _ => 1) (by simp)).1
  · have v := ((f Q F).2 {a,a'} face (fun _ => (1 / 2 : ℝ)) (by norm_num)).1
    norm_num [e, same, ← add_smul] at v
    exact v

private theorem atom_mem_Dq (rs : RSD.RSD_2) {F : F16.Refl} {q : V} {g0 h : Q.G}
    (hq : FRC.QJ0 Q F q) (he : FRC.Ell Q q g0) {T : Finset V}
    (ht : RealCell Q F q g0 h T) {a : V} (ha : a ∈ T) : Mv Q F a ∈ RSD.Dq Q F q := by
  have ha' : cKb Q F a ∈ T := partner_mem Q ht.2.1 ha
  exact (rs Q F q hq).2.1 a (ht.2.1.2.1 a ha).1 (ht.2.1.2.1 _ ha').1
    ((ell_conj Q he ht.1 _).1 (ht.2.2 a ha).2)

private theorem sign_on_Dq (rs : RSD.RSD_2) {F : F16.Refl} {q g v x : V}
    (hq : FRC.QJ0 Q F q) (hg : g ∈ RSD.PhiG Q q) (hv : v ∈ RSD.Dq Q F q)
    (hx : x ∈ RSD.Dq Q F q) (hpos : 0 < bf Q g v) : 0 ≤ bf Q g x := by
  obtain ⟨y, _, hy, hd⟩ := (rs Q F q hq).1
  rw [hd] at hx hv
  rcases lt_or_gt_of_ne (hy g hg) with H | H
  · have ng : -g ∈ RSD.PhiG Q q :=
      ⟨(F16.Glue.neg_mem_roots_iff Q.cs g).2 hg.1, by simpa [bf] using congrArg Neg.neg hg.2⟩
    have hh := hv.2 (-g) ng (by simpa [bf] using neg_pos.mpr H)
    simp [bf] at hh
    exact (not_lt_of_ge hh hpos).elim
  · exact hx.2 g hg H

theorem chamber_of_preimage (rs : RSD.RSD_2) {F : F16.Refl} {q d x : V} {g0 h : Q.G}
    (hq : FRC.QJ0 Q F q) (hh : grp Q h q = q) (hd : CHT.RegE Q q g0 d)
    (hm : ∀ y ∈ CHT.ChE Q q g0 d, grp Q h⁻¹ y ∈ RSD.Dq Q F q)
    (hx : CHT.InE Q g0 x) (hx' : grp Q h⁻¹ x ∈ RSD.Dq Q F q) : x ∈ CHT.ChE Q q g0 d := by
  have hdm := hm d ⟨hd.1, fun g _ hp => hp.le⟩
  refine ⟨hx, fun g hg hp => ?_⟩
  have inv (v : V) : bf Q (grp Q h⁻¹ g) (grp Q h⁻¹ v) = bf Q g v :=
    F16.Glue.geometricForm_geometricRepresentation Q.cs h⁻¹ g v
  simpa only [inv] using sign_on_Dq Q rs hq (phi_act Q hh hg) hdm hx' ((inv d).symm ▸ hp)

end Geometry

section Charts

variable {Q : CoxFactor} {F : F16.Refl} {q : Q.B →₀ ℝ} {g0 : Q.G}

local notation "V" => (Q.B →₀ ℝ)

/-- A chamber with fixed rays and chart map. The selected indices retain their indices
in the full chamber, so the descent-wall test uses the same coefficients. -/
structure Chart (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 : Q.G) where
  d : Q.B →₀ ℝ
  reg : CHT.RegE Q q g0 d
  k : ℕ
  ρ : Fin k → (Q.B →₀ ℝ)
  rays : CHT.IsRays Q q g0 d k ρ
  h : Q.G
  fixes : grp Q h q = q
  maps : ∀ x ∈ CHT.ChE Q q g0 d, grp Q h⁻¹ x ∈ RSD.Dq Q F q

namespace Chart

variable (C : Chart Q F q g0)

abbrev Index := {i : Fin C.k // grp Q C.h⁻¹ (C.ρ i) ∈ FRC.C0v Q F}

noncomputable instance : Fintype C.Index := Fintype.ofFinite _

noncomputable abbrev n := Fintype.card C.Index

noncomputable def idx (j : Fin C.n) : Fin C.k := ((Fintype.equivFin C.Index).symm j).val

noncomputable def r (j : Fin C.n) : V := C.ρ (C.idx j)

theorem idx_inj : Function.Injective C.idx :=
  Subtype.val_injective.comp (Fintype.equivFin C.Index).symm.injective

theorem idx_range (i : Fin C.k) : i ∈ Set.range C.idx ↔ grp Q C.h⁻¹ (C.ρ i) ∈ FRC.C0v Q F := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ((Fintype.equivFin C.Index).symm j).property
  · intro hi
    exact ⟨Fintype.equivFin C.Index ⟨i, hi⟩, congrArg Subtype.val ((Fintype.equivFin C.Index).symm_apply_apply ⟨i, hi⟩)⟩

theorem independent : LinearIndependent ℝ C.r := C.rays.1.comp C.idx C.idx_inj

theorem ray_mem (i : Fin C.k) : C.ρ i ∈ CHT.ChE Q q g0 C.d := by
  rw [C.rays.2]
  refine ⟨fun j => if j = i then 1 else 0, fun j => by by_cases h : j = i <;> simp [h], ?_⟩
  simp [ite_smul]

theorem coords (hc : CHT.CHT_C) (hq : FRC.QJ0 Q F q) (he : FRC.Ell Q q g0)
    {x : V} (hx : x ∈ CHT.ChE Q q g0 C.d) (hx0 : grp Q C.h⁻¹ x ∈ FRC.C0v Q F) :
    ∃ s : Fin C.n → ℝ, (∀ j, 0 ≤ s j) ∧ x = comb Q C.r s := by
  rw [C.rays.2] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have pos := ((hc Q F q g0 hq he C.d C.reg).2 C.k C.ρ C.rays C.h C.fixes C.maps t ht).1 hx0
  refine ⟨t ∘ C.idx, fun j => ht _, Eq.symm ?_⟩
  apply Fintype.sum_of_injective C.idx C.idx_inj
  · intro i h
    have hi : t i = 0 := le_antisymm (not_lt.mp (fun hpos => h ((C.idx_range i).2 (pos i hpos)))) (ht i)
    simp [hi]
  · intro i
    rfl

theorem cell_coords (rs : RSD.RSD_2) (fa : FRC.FRC_A) (hc : CHT.CHT_C)
    (hq : FRC.QJ0 Q F q) (he : FRC.Ell Q q g0) {T : Finset V}
    (ht : RealCell Q F q g0 C.h T) {a : V} (ha : a ∈ T) :
    ∃ s : Fin C.n → ℝ, (∀ j, 0 ≤ s j) ∧ grp Q C.h (Mv Q F a) = comb Q C.r s := by
  apply C.coords hc hq he
  · apply chamber_of_preimage Q rs hq C.fixes C.reg C.maps (real_inE Q ht ha)
    rw [act_cancel]
    exact atom_mem_Dq Q rs hq he ht ha
  · rw [act_cancel]
    exact atom_mem_C0 Q fa ht.2.1 ha

theorem isChart (rs : RSD.RSD_2) (fa : FRC.FRC_A) (hc : CHT.CHT_C)
    (hq : FRC.QJ0 Q F q) (he : FRC.Ell Q q g0) : IsChart Q F q g0 C.h C.r :=
  ⟨hq, he, C.fixes, C.independent, fun j => ⟨(C.ray_mem (C.idx j)).1, C.maps _ (C.ray_mem _),
    (C.idx_range _).1 ⟨j, rfl⟩⟩, fun _ hT _ _ _ _ ha => C.cell_coords rs fa hc hq he hT ha⟩

end Chart

end Charts

structure Block (Q : CoxFactor) where
  F : F16.Refl
  u : Q.G
  L : Finset Q.B
  nf : IsNF Q L u 1
  tb : Q.G → ℕ
  ord : IsBlockOrder Q L tb
  b : Q.G
  hm : IsBlockMin Q L b 1
  noAtoms : Ablk Q F u 1 L b = ∅

namespace Block

variable {Q : CoxFactor} (B : Block Q)

local notation "V" => (Q.B →₀ ℝ)

local notation "AType" => (AtomOf (CPFVtx Q.B))

abbrev z (_B : Block Q) : Q.G := 1

noncomputable abbrev U := Ublk Q B.F B.u 1 B.L B.b

noncomputable abbrev O := Oblk Q B.F B.u 1 B.L B.tb B.b

noncomputable abbrev q := qv Q B.L B.z

abbrev g0 := vpr Q B.u B.z

abbrev Ch := Chart Q B.F B.q B.g0

theorem old_empty : B.O = ∅ := first_old_void Q B.F B.u 1 B.L B.tb B.b B.ord B.hm

theorem newFace : NewFace Q B.F B.u 1 B.L B.tb B.b :=
  ⟨∅, (blockComplex Q B.F B.u B.L B.b).1, by change ∅ ∉ B.O; rw [B.old_empty]; simp⟩

theorem core : IsCoreBlock Q B.F B.u 1 B.L B.b B.z := by
  refine ⟨B.noAtoms, ?_⟩
  rintro ⟨j, _, hj, _⟩
  change Q.cs.length (1 * Q.cs.simple j) < Q.cs.length 1 at hj
  simp only [Q.cs.length_one, Nat.not_lt_zero] at hj

def Rep (h : Q.G) (σ : Finset AType) : Prop :=
  RealCell Q B.F B.q B.g0 h (labels Q σ) ∧
    ∀ A ∈ σ, A.val.Nonempty ∧ ∀ x ∈ A.val, vec Q B.z A = grp Q h (Mv Q B.F x.root)

theorem realise (lift : TLIFT.LIFT) {σ : Finset AType} (hσ : σ ∈ B.U) : ∃ h, B.Rep h σ :=
  (lift Q B.F B.u B.L B.nf B.tb B.ord B.b B.z B.hm B.core B.newFace).2.2.1 σ hσ

theorem qj (lift : TLIFT.LIFT) : FRC.QJ0 Q B.F B.q :=
  (lift Q B.F B.u B.L B.nf B.tb B.ord B.b B.z B.hm B.core B.newFace).1

theorem ell (lift : TLIFT.LIFT) : FRC.Ell Q B.q B.g0 :=
  (lift Q B.F B.u B.L B.nf B.tb B.ord B.b B.z B.hm B.core B.newFace).2.1

theorem uc : IsComplex B.U := blockComplex Q B.F B.u B.L B.b

theorem vec_inj (lift : TLIFT.LIFT) {A A' : AType} {σ σ' : Finset AType}
    (hσ : σ ∈ B.U) (hσ' : σ' ∈ B.U) (ha : A ∈ σ) (ha' : A' ∈ σ') :
    vec Q B.z A = vec Q B.z A' → A = A' :=
  (lift Q B.F B.u B.L B.nf B.tb B.ord B.b B.z B.hm B.core B.newFace).2.2.2.2.1 A A'
    (B.uc.2 _ hσ _ (Finset.singleton_subset_iff.mpr ha))
    (B.uc.2 _ hσ' _ (Finset.singleton_subset_iff.mpr ha'))

private theorem label_iff {σ : Finset AType} {a : V} :
    a ∈ labels Q σ ↔ ∃ A ∈ σ, ∃ x ∈ A.val, x.root = a := by
  classical
  simp [labels]

private theorem labels_mono {σ τ : Finset AType} (sub : σ ⊆ τ) : labels Q σ ⊆ labels Q τ := by
  intro a ha
  obtain ⟨A, hA, x, hx, rfl⟩ := label_iff.mp ha
  exact label_iff.mpr ⟨A, sub hA, x, hx, rfl⟩

noncomputable def pos (σ : Finset AType) (a : V) : V := by
  classical
  exact if h : ∃ A ∈ σ, ∃ x ∈ A.val, x.root = a then vec Q B.z h.choose else 0

theorem pos_eq {h : Q.G} {σ : Finset AType} (hr : B.Rep h σ) {a : V} (ha : a ∈ labels Q σ) :
    B.pos σ a = grp Q h (Mv Q B.F a) := by
  classical
  have e := label_iff.mp ha
  rw [pos, dite_eq_left e]
  obtain ⟨hx, x, hmem, rfl⟩ := e.choose_spec
  exact (hr.2 _ hx).2 _ hmem

noncomputable def point (σ : Finset AType) : V := ∑ a ∈ labels Q σ, B.pos σ a

theorem point_eq {h : Q.G} {σ : Finset AType} (hr : B.Rep h σ) :
    B.point σ = grp Q h (∑ a ∈ labels Q σ, Mv Q B.F a) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun a ha => B.pos_eq hr ha)

theorem point_inE (lift : TLIFT.LIFT) {σ : Finset AType} (hu : σ ∈ B.U) :
    CHT.InE Q B.g0 (B.point σ) := by
  obtain ⟨h, hr⟩ := B.realise lift hu
  change grp Q B.g0 (∑ a ∈ labels Q σ, B.pos σ a) = -∑ a ∈ labels Q σ, B.pos σ a
  rw [map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [B.pos_eq hr ha]
  exact real_inE Q hr.1 ha

theorem rep_down (lift : TLIFT.LIFT) {h : Q.G} {σ τ : Finset AType} (ht : τ ∈ B.U)
    (hr : B.Rep h τ) (sub : σ ⊆ τ) : B.Rep h σ := by
  obtain ⟨_, hr'⟩ := B.realise lift (B.uc.2 _ ht _ sub)
  exact ⟨⟨hr.1.1, hr'.1.2.1, fun a ha => hr.1.2.2 _ (labels_mono sub ha)⟩,
    fun A ha => hr.2 A (sub ha)⟩

theorem rep_in_chamber (rs : RSD.RSD_2) (fa : FRC.FRC_A) (fb : FRC.FRC_B)
    (rb : REA.REA_B) (cb : CHT.CHT_B) (lift : TLIFT.LIFT) (C : B.Ch)
    {σ : Finset AType} (hu : σ ∈ B.U) (hy : B.point σ ∈ CHT.ChE Q B.q B.g0 C.d) :
    B.Rep C.h σ := by
  classical
  obtain ⟨h, hr⟩ := B.realise lift hu
  let T := labels Q σ
  let v := ∑ a ∈ T, Mv Q B.F a
  have hq := B.qj lift
  have he := B.ell lift
  have hv : v ∈ FRC.C0v Q B.F ∧ FRC.Cell Q B.F T v := by
    simpa [v] using (fa Q B.F).2 T hr.1.2.1 (fun _ => 1) (by simp)
  have hdq : v ∈ RSD.Dq Q B.F B.q := by
    obtain ⟨y, _, _, e⟩ := (rs Q B.F B.q hq).1
    have hm (a : V) (ha : a ∈ T) := atom_mem_Dq Q rs hq he hr.1 ha
    rw [e] at hm ⊢
    refine ⟨Submodule.sum_mem _ fun a ha => (hm a ha).1, fun g hg hp => ?_⟩
    change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M g (∑ a ∈ T, Mv Q B.F a)
    rw [map_sum]
    exact Finset.sum_nonneg (fun a ha => (hm a ha).2 g hg hp)
  have hy' : B.point σ = grp Q h v := B.point_eq hr
  have hfix : grp Q C.h⁻¹ B.q = B.q := (congrArg (grp Q C.h⁻¹) C.fixes).symm.trans (act_cancel ..)
  have hv' : grp Q C.h⁻¹ (B.point σ) = v := by
    have h := (cb Q B.F B.q B.g0 hq he).2 (C.h⁻¹ * h) v
      (by rw [act_mul, hr.1.1, hfix]) hdq
    simpa only [act_mul, ← hy'] using h (by simpa only [act_mul, ← hy'] using C.maps _ hy)
  have hvy : grp Q C.h v = B.point σ := by rw [← hv', grp_inv_apply]
  have hel := ell_conj Q he C.fixes
  have ev : grp Q (C.h⁻¹ * B.g0 * C.h) v = -v := by
    rw [act_mul, act_mul, hvy, hy.1, map_neg, hv']
  have realised : FRC.RealAt Q B.F (C.h⁻¹ * B.g0 * C.h) T :=
    ((fb Q B.F B.q _ hq hel v hv.1 ev T hv.2).1).2
      (fun a ha => (ell_conj Q he hr.1.1 _).1 (hr.1.2.2 a ha).2)
  have eqs := (rb Q B.F B.q B.g0 h C.h hq he hr.1.1 C.fixes T T hr.1.2.1 hr.1.2.1
    hr.1.2.2 realised (fun _ => 1) (fun _ => 1) (by simp) (by simp)
    (by simpa [v] using hy'.symm.trans hvy.symm)).2
  refine ⟨⟨C.fixes, hr.1.2.1, realised⟩, fun A ha => ⟨(hr.2 A ha).1, fun x hx => ?_⟩⟩
  exact ((hr.2 A ha).2 x hx).trans (eqs _ (label_iff.mpr ⟨A, ha, x, hx, rfl⟩))

noncomputable def coor (C : B.Ch) : V → (Fin C.n → ℝ) := Function.invFun (comb Q C.r)

theorem comb_injective (C : B.Ch) : Function.Injective (comb Q C.r) :=
  C.independent.fintypeLinearCombination_injective

theorem coor_comb (C : B.Ch) (s : Fin C.n → ℝ) : B.coor C (comb Q C.r s) = s :=
  Function.leftInverse_invFun (B.comb_injective C) s

noncomputable def enc (C : B.Ch) (σ : Finset AType) : Finset (Fin C.n → ℝ) := by
  classical
  exact σ.image (fun A => B.coor C (vec Q B.z A))

theorem vertex_coords (rs : RSD.RSD_2) (fa : FRC.FRC_A) (cc : CHT.CHT_C) (lift : TLIFT.LIFT)
    {C : B.Ch} {σ : Finset AType} (hr : B.Rep C.h σ) {A : AType} (ha : A ∈ σ) :
    (∀ i, 0 ≤ B.coor C (vec Q B.z A) i) ∧ comb Q C.r (B.coor C (vec Q B.z A)) = vec Q B.z A := by
  obtain ⟨x, hx⟩ := (hr.2 _ ha).1
  have hl := label_iff.mpr ⟨A, ha, x, hx, rfl⟩
  obtain ⟨s, hs, eq⟩ := C.cell_coords rs fa cc (B.qj lift) (B.ell lift) hr.1 hl
  rw [(hr.2 _ ha).2 _ hx, eq, B.coor_comb]
  exact ⟨hs, rfl⟩

theorem enc_cell (rs : RSD.RSD_2) (fa : FRC.FRC_A) (cc : CHT.CHT_C) (lift : TLIFT.LIFT)
    {C : B.Ch} {σ : Finset AType} (hr : B.Rep C.h σ) :
    IsCell Q B.F B.q B.g0 C.h C.r (B.enc C σ) (labels Q σ) := by
  classical
  refine ⟨hr.1, ?_, ?_⟩
  · intro s hs
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hs
    exact (B.vertex_coords rs fa cc lift hr ha).1
  · ext v
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨x, hx⟩ := (hr.2 A ha).1
      exact ⟨x.root, label_iff.mpr ⟨A, ha, x, hx, rfl⟩,
        ((B.vertex_coords rs fa cc lift hr ha).2.trans ((hr.2 A ha).2 x hx)).symm⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨A, hA, x, hx, rfl⟩ := label_iff.mp ha
      exact ⟨_, Finset.mem_image_of_mem _ hA,
        (B.vertex_coords rs fa cc lift hr hA).2.trans ((hr.2 A hA).2 x hx)⟩

noncomputable def cells (C : B.Ch) : Finset (Finset (Fin C.n → ℝ)) := by
  classical
  exact (B.U.filter (B.Rep C.h)).image (B.enc C)

theorem cells_spec (rs : RSD.RSD_2) (fa : FRC.FRC_A) (cc : CHT.CHT_C) (lift : TLIFT.LIFT)
    (C : B.Ch) (S : Finset (Fin C.n → ℝ)) :
    S ∈ B.cells C ↔ ∃ T, IsCell Q B.F B.q B.g0 C.h C.r S T := by
  classical
  constructor
  · intro h
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp h
    exact ⟨_, B.enc_cell rs fa cc lift (Finset.mem_filter.mp hσ).2⟩
  · rintro ⟨T, ht⟩
    obtain ⟨σ, hu, hl, hv⟩ := (lift Q B.F B.u B.L B.nf B.tb B.ord B.b B.z B.hm B.core
      B.newFace).2.2.2.1 C.h T ht.1
    subst T
    have hr : B.Rep C.h σ := ⟨ht.1, hv⟩
    refine Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨hu, hr⟩, ?_⟩
    apply Finset.coe_injective
    apply Set.image_injective.mpr (B.comb_injective C)
    exact (B.enc_cell rs fa cc lift hr).2.2.trans ht.2.2.symm

theorem enc_subset_iff (rs : RSD.RSD_2) (fa : FRC.FRC_A) (cc : CHT.CHT_C) (lift : TLIFT.LIFT)
    {C : B.Ch} {σ τ : Finset AType} (hu : σ ∈ B.U) (hv : τ ∈ B.U)
    (hs : B.Rep C.h σ) (ht : B.Rep C.h τ) : B.enc C σ ⊆ B.enc C τ ↔ σ ⊆ τ := by
  classical
  constructor
  · intro h A hA
    obtain ⟨A', ha', eq⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hA))
    have e := congrArg (comb Q C.r) eq
    rw [(B.vertex_coords rs fa cc lift ht ha').2, (B.vertex_coords rs fa cc lift hs hA).2] at e
    exact B.vec_inj lift hv hu ha' hA e ▸ ha'
  · intro sub
    exact Finset.image_mono (f := fun A => B.coor C (vec Q B.z A)) sub

noncomputable def center (C : B.Ch) (σ : Finset AType) : Fin C.n → ℝ :=
  ∑ a ∈ labels Q σ, B.coor C (B.pos σ a)

theorem center_spec (rs : RSD.RSD_2) (fa : FRC.FRC_A) (cc : CHT.CHT_C) (lift : TLIFT.LIFT)
    {C : B.Ch} {σ : Finset AType} (hr : B.Rep C.h σ) :
    B.center C σ ∈ BASEPT.RelInt (B.enc C σ) ∧ comb Q C.r (B.center C σ) = B.point σ := by
  classical
  let T := labels Q σ
  let f := fun a => B.coor C (B.pos σ a)
  have coords (a : V) (ha : a ∈ T) : comb Q C.r (f a) = B.pos σ a := by
    obtain ⟨A, hA, x, hx, rfl⟩ := label_iff.mp ha
    have eq := (B.pos_eq hr ha).trans ((hr.2 A hA).2 x hx).symm
    simpa only [f, eq] using (B.vertex_coords rs fa cc lift hr hA).2
  have image_eq : T.image f = B.enc C σ := by
    ext s
    constructor
    · intro hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨A, hA, x, hx, rfl⟩ := label_iff.mp ha
      exact Finset.mem_image.mpr ⟨A, hA, congrArg (B.coor C) (((hr.2 A hA).2 x hx).trans (B.pos_eq hr ha).symm)⟩
    · intro hs
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨x, hx⟩ := (hr.2 A hA).1
      have hl := label_iff.mpr ⟨A, hA, x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨_, hl, congrArg (B.coor C) ((B.pos_eq hr hl).trans ((hr.2 A hA).2 x hx).symm)⟩
  constructor
  · rw [← image_eq]
    let fiber (s : Fin C.n → ℝ) := T.filter (fun a => f a = s)
    refine ⟨fun s => ((fiber s).card : ℝ), ?_, ?_⟩
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      change 0 < ((fiber (f a)).card : ℝ)
      exact_mod_cast Finset.card_pos.mpr (show (fiber (f a)).Nonempty from ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩)
    · change (∑ a ∈ T, f a) = _
      rw [← Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem f ha : ∀ a ∈ T, f a ∈ T.image f) f]
      apply Finset.sum_congr rfl
      intro s hs
      calc
        _ = ∑ _a ∈ fiber s, s := Finset.sum_congr rfl (fun a ha => (Finset.mem_filter.mp ha).2)
        _ = _ := by simp [Nat.cast_smul_eq_nsmul]
  · change (Fintype.linearCombination ℝ C.r) (∑ a ∈ T, f a) = _
    rw [map_sum]
    exact Finset.sum_congr rfl coords

end Block

section Nearest

variable {Q : CoxFactor} {F : F16.Refl} {q : Q.B →₀ ℝ} {g0 : Q.G}

local notation "V" => (Q.B →₀ ℝ)

theorem near_of_same {b0 y d d' : V} (hn : CHT.Near Q q g0 b0 y d) (hd : CHT.RegE Q q g0 d')
    (eq : CHT.ChE Q q g0 d' = CHT.ChE Q q g0 d) : CHT.Near Q q g0 b0 y d' := by
  have dd : d' ∈ CHT.ChE Q q g0 d := eq ▸ (show d' ∈ CHT.ChE Q q g0 d' from ⟨hd.1, fun _ _ hp => hp.le⟩)
  refine ⟨hd, eq.symm ▸ hn.2.1, fun g hg hy => ?_⟩
  have hb := hn.2.2 g hg hy
  rcases lt_trichotomy 0 (bf Q g d) with hp | hz | hm
  · exact mul_nonneg (dd.2 g hg hp) (nonneg_of_mul_nonneg_right hb hp)
  · have zero : bf Q g d' = 0 := by
      by_contra h
      exact (hn.1.2 g hg ⟨d', hd.1, h⟩) hz.symm
    simp [zero]
  · have ng : -g ∈ RSD.PhiG Q q :=
      ⟨(F16.Glue.neg_mem_roots_iff Q.cs _).2 hg.1, by simpa [bf] using congrArg Neg.neg hg.2⟩
    have hm' := dd.2 _ ng (by simpa [bf] using neg_pos.mpr hm)
    have hle : bf Q g d' ≤ 0 := by simpa [bf] using hm'
    exact mul_nonneg_of_nonpos_of_nonpos hle (nonpos_of_mul_nonneg_right hb hm)

namespace Chart

variable (C : Chart Q F q g0)

def Bad (b0 : V) (i : Fin C.k) : Prop := ∃ g ∈ RSD.PhiG Q q, 0 < bf Q g (C.ρ i) ∧
  (∀ j, j ≠ i → bf Q g (C.ρ j) = 0) ∧ bf Q g b0 < 0

noncomputable def ds (b0 : V) : Finset ((Fin C.n → ℝ) →ₗ[ℝ] ℝ) := by
  classical
  exact (Finset.univ.filter fun j => C.Bad b0 (C.idx j)).image (fun j => LinearMap.proj j)

theorem ds_sub (b0 : V) : C.ds b0 ⊆ walls C.n := by
  classical
  exact Finset.image_mono (fun j : Fin C.n => (LinearMap.proj j : (Fin C.n → ℝ) →ₗ[ℝ] ℝ)) (Finset.filter_subset ..)

noncomputable def full (s : Fin C.n → ℝ) : Fin C.k → ℝ := Function.extend C.idx s (fun _ => 0)

theorem full_at (s : Fin C.n → ℝ) (j : Fin C.n) : C.full s (C.idx j) = s j :=
  C.idx_inj.extend_apply ..

theorem full_off (s : Fin C.n → ℝ) {i : Fin C.k} (hi : i ∉ Set.range C.idx) : C.full s i = 0 :=
  Function.extend_apply' _ _ _ hi

theorem full_pos {s : Fin C.n → ℝ} (hs : ∀ j, 0 ≤ s j) (i : Fin C.k) : 0 ≤ C.full s i := by
  by_cases hi : i ∈ Set.range C.idx
  · obtain ⟨j, rfl⟩ := hi
    rw [C.full_at]
    exact hs j
  · rw [C.full_off s hi]

theorem comb_full (s : Fin C.n → ℝ) : comb Q C.r s = ∑ i, C.full s i • C.ρ i := by
  apply Fintype.sum_of_injective C.idx C.idx_inj
  · intro i hi
    simp [C.full_off s hi]
  · intro j
    rw [C.full_at]
    rfl

theorem comb_mem (s : Fin C.n → ℝ) (hs : ∀ j, 0 ≤ s j) : comb Q C.r s ∈ CHT.ChE Q q g0 C.d := by
  rw [C.rays.2]
  exact ⟨C.full s, C.full_pos hs, C.comb_full _⟩

theorem near_iff (ce : CHT.CHT_E) (he : FRC.Ell Q q g0) {b0 : V} (hb : CHT.RegE Q q g0 b0)
    {s : Fin C.n → ℝ} (hs : ∀ j, 0 ≤ s j) :
    CHT.Near Q q g0 b0 (comb Q C.r s) C.d ↔ ∀ i, C.Bad b0 i → 0 < C.full s i := by
  rw [C.comb_full]
  exact ce Q q g0 b0 C.d he hb C.reg C.k C.ρ C.rays (C.full s) (C.full_pos hs)

end Chart

theorem relInt_wall {n : ℕ} {S : Finset (Fin n → ℝ)} {s : Fin n → ℝ}
    (hs : s ∈ BASEPT.RelInt S) (hpos : ∀ e ∈ S, ∀ i, 0 ≤ e i) (j : Fin n) :
    0 ≤ s j ∧ (s j = 0 ↔ ∀ e ∈ S, e j = 0) := by
  obtain ⟨k, hk, rfl⟩ := hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have nonneg e he := mul_nonneg (hk e he).le (hpos e he j)
  refine ⟨Finset.sum_nonneg nonneg, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg nonneg]
  exact ⟨fun h e he => (mul_eq_zero.mp (h e he)).resolve_left (hk e he).ne',
    fun h e he => by simp [h e he]⟩

end Nearest

/-- Inputs used in constructing the pieces of one fixed block. -/
structure Parts {Q : CoxFactor} (B : Block Q) where
  rs : RSD.RSD_2
  fa : FRC.FRC_A
  fb : FRC.FRC_B
  rb : REA.REA_B
  cb : CHT.CHT_B
  cc : CHT.CHT_C
  cd : CHT.CHT_D
  ce : CHT.CHT_E
  base : BASEPT.UNIT_BASEPT.{0}
  kink : TKINK.UNIT_TKINK.{0}
  lift : TLIFT.LIFT
  pc : TPCO.PIECEO
  ord : TORD.ORD
  dimch : DIMCH.DIMCH_A
  b0 : Q.B →₀ ℝ
  reg : CHT.RegE Q B.q B.g0 b0

namespace Parts

variable {Q : CoxFactor} {B : Block Q} (P : Parts B)

local notation "V" => (Q.B →₀ ℝ)

local notation "AType" => (AtomOf (CPFVtx Q.B))

abbrev Chamber (B : Block Q) := {D : Set V // ∃ d, CHT.RegE Q B.q B.g0 d ∧ CHT.ChE Q B.q B.g0 d = D}

abbrev New (B : Block Q) := {σ : Finset AType // σ ∈ B.U ∧ σ ∉ B.O}

noncomputable def chart (D : Chamber B) : B.Ch := by
  classical
  let d := D.property.choose
  have hr := D.property.choose_spec.1
  let h := ((P.cb Q B.F B.q B.g0 (B.qj P.lift) (B.ell P.lift)).1 d hr).choose
  have hm := ((P.cb Q B.F B.q B.g0 (B.qj P.lift) (B.ell P.lift)).1 d hr).choose_spec
  let rays := (P.cc Q B.F B.q B.g0 (B.qj P.lift) (B.ell P.lift) d hr).1
  exact ⟨d, hr, rays.choose, rays.choose_spec.choose, rays.choose_spec.choose_spec, h, hm.1, hm.2⟩

theorem chart_eq (D : Chamber B) : CHT.ChE Q B.q B.g0 (P.chart D).d = D.val :=
  D.property.choose_spec.2

private theorem near_exists (σ : New B) : ∃ d, CHT.Near Q B.q B.g0 P.b0 (B.point σ) d :=
  (P.cd Q B.q B.g0 P.b0 (B.ell P.lift) P.reg _ (B.point_inE P.lift σ.property.1)).1

noncomputable def nearest (σ : New B) : Chamber B :=
  let d := (P.near_exists σ).choose
  ⟨CHT.ChE Q B.q B.g0 d, d, (P.near_exists σ).choose_spec.1, rfl⟩

theorem near_seed (σ : New B) : CHT.Near Q B.q B.g0 P.b0 (B.point σ) (P.chart (P.nearest σ)).d :=
  near_of_same (P.near_exists σ).choose_spec (P.chart _).reg (P.chart_eq _)

theorem seed_rep (σ : New B) : B.Rep (P.chart (P.nearest σ)).h σ :=
  B.rep_in_chamber P.rs P.fa P.fb P.rb P.cb P.lift _ σ.property.1 (P.near_seed σ).2.1

include P

theorem encoded {C : B.Ch} {σ : Finset AType} (hr : B.Rep C.h σ) :
    IsCell Q B.F B.q B.g0 C.h C.r (B.enc C σ) (labels Q σ) :=
  B.enc_cell P.rs P.fa P.cc P.lift hr

theorem center_nonneg {C : B.Ch} {σ : Finset AType} (hr : B.Rep C.h σ) (j : Fin C.n) :
    0 ≤ B.center C σ j :=
  (relInt_wall (B.center_spec P.rs P.fa P.cc P.lift hr).1 (P.encoded hr).2.1 j).1

theorem center_eq {C : B.Ch} {σ : Finset AType} (hr : B.Rep C.h σ) :
    comb Q C.r (B.center C σ) = B.point σ := (B.center_spec P.rs P.fa P.cc P.lift hr).2

theorem center_chamber {C : B.Ch} {σ : Finset AType} (hr : B.Rep C.h σ) :
    B.point σ ∈ CHT.ChE Q B.q B.g0 C.d := P.center_eq hr ▸ C.comb_mem _ (P.center_nonneg hr)

theorem active {C : B.Ch} {σ : Finset AType} (hr : B.Rep C.h σ)
    (hn : CHT.Near Q B.q B.g0 P.b0 (B.point σ) C.d) :
    ∀ i, C.Bad P.b0 i → i ∈ Set.range C.idx := by
  rw [← P.center_eq hr] at hn
  have h := (C.near_iff P.ce (B.ell P.lift) P.reg (P.center_nonneg hr)).1 hn
  intro i hi
  by_contra h'
  have := h i hi
  rw [C.full_off _ h'] at this
  exact lt_irrefl _ this

theorem no_descent_iff {C : B.Ch} {σ : Finset AType} (hr : B.Rep C.h σ)
    (act : ∀ i, C.Bad P.b0 i → i ∈ Set.range C.idx) :
    (¬ BASEPT.InDescent (C.ds P.b0) (B.enc C σ)) ↔ CHT.Near Q B.q B.g0 P.b0 (B.point σ) C.d := by
  classical
  have hwall j := (relInt_wall (B.center_spec P.rs P.fa P.cc P.lift hr).1 (P.encoded hr).2.1 j).2
  rw [← P.center_eq hr, C.near_iff P.ce (B.ell P.lift) P.reg (P.center_nonneg hr)]
  constructor
  · intro h i hi
    obtain ⟨j, rfl⟩ := act i hi
    rw [C.full_at]
    by_contra hle
    have z := le_antisymm (not_lt.mp hle) (P.center_nonneg hr j)
    exact h ⟨LinearMap.proj j, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩, (hwall j).1 z⟩
  · rintro h ⟨w, hw, hz⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    have hp := h _ (Finset.mem_filter.mp hj).2
    rw [C.full_at, (hwall j).2 hz] at hp
    exact lt_irrefl _ hp

noncomputable abbrev Idx := Set.range P.nearest

instance finiteNew : Finite (New B) := by
  classical
  exact Finite.of_injective (fun s : New B => (⟨s.val, s.property.1⟩ : B.U))
    (fun a b eq => Subtype.ext (congrArg (fun x : B.U => x.val) eq))

noncomputable abbrev seed (i : P.Idx) : New B := i.property.choose

noncomputable abbrev chamber (i : P.Idx) := P.chart i.val

theorem seed_D (i : P.Idx) : P.nearest (P.seed i) = i.val := i.property.choose_spec

theorem seed_R (i : P.Idx) : B.Rep (P.chamber i).h (P.seed i) := by
  rw [chamber, ← P.seed_D i]
  exact P.seed_rep _

theorem all_bad_selected (i : P.Idx) : ∀ j, (P.chamber i).Bad P.b0 j → j ∈ Set.range (P.chamber i).idx := by
  rw [chamber, ← P.seed_D i]
  exact P.active (P.seed_rep _) (P.near_seed _)

end Parts

private theorem walls_independent (n : ℕ) :
    LinearIndependent ℝ (fun w : walls n => (w : (Fin n → ℝ) →ₗ[ℝ] ℝ)) := by
  classical
  let proj : Fin n → ((Fin n → ℝ) →ₗ[ℝ] ℝ) := fun i => LinearMap.proj i
  have li : LinearIndependent ℝ proj := by
    rw [Fintype.linearIndependent_iff]
    intro t ht i
    have e := DFunLike.congr_fun ht (Pi.single i 1)
    simpa [proj, LinearMap.sum_apply, LinearMap.smul_apply, Pi.single_apply] using e
  have eq : (walls n : Set ((Fin n → ℝ) →ₗ[ℝ] ℝ)) = Set.range proj := by simp [walls, proj]
  change LinearIndepOn ℝ id (walls n : Set ((Fin n → ℝ) →ₗ[ℝ] ℝ))
  rw [eq]
  exact li.linearIndepOn_id

namespace Parts

variable {Q : CoxFactor} {B : Block Q} (P : Parts B)

local notation "V" => (Q.B →₀ ℝ)

local notation "AType" => (AtomOf (CPFVtx Q.B))

structure Data (i : P.Idx) where
  p : Fin (P.chamber i).n → ℝ
  g : (Fin (P.chamber i).n → ℝ) → ℝ
  gF : Finset (Fin (P.chamber i).n → ℝ) → ((Fin (P.chamber i).n → ℝ) →ₗ[ℝ] ℝ)
  setting : BASEPT.Setting (B.cells (P.chamber i)) (walls _) ((P.chamber i).ds P.b0) ∅
  basePt : BASEPT.IsBase (B.cells (P.chamber i)) (walls _) ((P.chamber i).ds P.b0) ∅ p
  kinked : BASEPT.IsKinked (B.cells (P.chamber i)) (walls _) ∅ g gF
  dimension : (P.chamber i).n = rhoL Q B.F B.L B.u

noncomputable def data (i : P.Idx) : P.Data i := by
  classical
  let C := P.chamber i
  let σ := P.seed i
  have hr : B.Rep C.h σ := P.seed_R i
  have hc := C.isChart P.rs P.fa P.cc (B.qj P.lift) (B.ell P.lift)
  have spec := B.cells_spec P.rs P.fa P.cc P.lift C
  have nq : HXU06.Nq Q B.q = ∅ := first_nq_empty Q B.L
  have setting := P.pc Q B.F B.q B.g0 C.h C.n C.r hc nq (B.cells C) spec _ (C.ds_sub P.b0)
  have zero_mem : (0 : Fin C.n → ℝ) ∈ BASEPT.Xset (walls _) ∅ := by
    constructor <;> simp
  let bp := P.base.1 _ _ _ _ _ setting (walls_independent _) 0 zero_mem (by simp)
  let fnc := P.ord Q B.F B.q B.g0 C.h C.n C.r hc _ spec
  let kk := P.kink _ _ _ _ _ fnc.choose setting fnc.choose_spec
  have newT : REA.NewT Q B.q (labels Q σ) := by simp [REA.NewT, nq]
  have hmem : grp Q C.h (∑ a ∈ labels Q σ, (1 : ℝ) • Mv Q B.F a) ∈ CHT.ChE Q B.q B.g0 C.d := by
    simpa only [one_smul, ← B.point_eq hr] using P.center_chamber hr
  have count := P.dimch Q B.F B.L B.u B.z B.nf (B.qj P.lift) C.d C.reg C.h ⟨C.fixes, C.maps⟩
    C.h C.fixes _ hr.1.2.1 hr.1.2.2 newT (fun _ => 1) (by simp) hmem C.k C.ρ C.rays
  have indices : Set.range C.idx = {j | CHT.ChartRay Q B.F C.h C.k C.ρ j} :=
    Set.ext C.idx_range
  rw [← indices, Set.ncard_range_of_injective C.idx_inj, Nat.card_fin] at count
  exact ⟨bp.choose, _, kk.choose, setting, bp.choose_spec, kk.choose_spec, count⟩

end Parts

namespace Parts

variable {Q : CoxFactor} {B : Block Q} (P : Parts B)

local notation "AType" => (AtomOf (CPFVtx Q.B))

local notation "face" => (Finset AType)

include P

noncomputable abbrev S (i : P.Idx) (σ : face) := B.enc (P.chamber i) σ

noncomputable abbrev X (i : P.Idx) := BASEPT.CellX (B.cells (P.chamber i)) (walls _) ∅

noncomputable abbrev FX (i : P.Idx) := BASEPT.FacetX (B.cells (P.chamber i)) (walls _) ∅

noncomputable abbrev desc (i : P.Idx) := BASEPT.InDescent ((P.chamber i).ds P.b0)

noncomputable abbrev rk (i : P.Idx) := CHT.sep Q B.q P.b0 (P.chamber i).d

noncomputable def Fs (i : P.Idx) : Finset face := by
  classical
  exact B.U.filter (fun τ => B.Rep (P.chamber i).h τ ∧ P.FX i (P.S i τ))

def Own (i : P.Idx) (σ : face) : Prop :=
  σ ∈ B.U ∧ B.Rep (P.chamber i).h σ ∧ P.X i (P.S i σ) ∧ ¬ P.desc i (P.S i σ)

def Attaches (i : P.Idx) (σ τ : face) : Prop :=
  τ ∈ P.Fs i ∧ σ ⊆ τ ∧ BASEPT.NegOff (P.data i).p (P.S i τ) (P.S i σ)

private theorem enc_le {i : P.Idx} {σ τ : face} (hu : σ ∈ B.U) (hv : τ ∈ B.U)
    (hr : B.Rep (P.chamber i).h σ) (ht : B.Rep (P.chamber i).h τ) :
    P.S i σ ⊆ P.S i τ ↔ σ ⊆ τ := B.enc_subset_iff P.rs P.fa P.cc P.lift hu hv hr ht

private theorem enc_inj {i : P.Idx} {σ τ : face} (hu : σ ∈ B.U) (hv : τ ∈ B.U)
    (hr : B.Rep (P.chamber i).h σ) (ht : B.Rep (P.chamber i).h τ)
    (eq : P.S i σ = P.S i τ) : σ = τ :=
  Finset.Subset.antisymm ((P.enc_le hu hv hr ht).1 eq.subset) ((P.enc_le hv hu ht hr).1 eq.symm.subset)

private theorem coord_inj {i : P.Idx} {σ : face} (hu : σ ∈ B.U) (hr : B.Rep (P.chamber i).h σ)
    {a b : AType} (ha : a ∈ σ) (hb : b ∈ σ)
    (e : B.coor (P.chamber i) (vec Q B.z a) = B.coor (P.chamber i) (vec Q B.z b)) : a = b := by
  apply B.vec_inj P.lift hu hu ha hb
  exact (B.vertex_coords P.rs P.fa P.cc P.lift hr ha).2.symm.trans
    ((congrArg (comb Q (P.chamber i).r) e).trans (B.vertex_coords P.rs P.fa P.cc P.lift hr hb).2)

private theorem facet_spec {i : P.Idx} {τ : face} (h : τ ∈ P.Fs i) :
    τ ∈ B.U ∧ B.Rep (P.chamber i).h τ ∧ P.FX i (P.S i τ) := by
  classical
  exact Finset.mem_filter.mp h

theorem unique_attachment {i : P.Idx} {σ : face} (ho : P.Own i σ) : ∃! τ, P.Attaches i σ τ := by
  classical
  obtain ⟨u, hu, uniq⟩ := P.base.2.1 _ _ _ _ _ (P.data i).setting _ (P.data i).basePt
    _ ho.2.2.1 ho.2.2.2
  obtain ⟨τ, ht, rfl⟩ := Finset.mem_image.mp hu.1.1.1
  obtain ⟨hU, hR⟩ := Finset.mem_filter.mp ht
  refine ⟨τ, ⟨Finset.mem_filter.mpr ⟨hU, hR, hu.1⟩, (P.enc_le ho.1 hU ho.2.1 hR).1 hu.2.1, hu.2.2⟩, ?_⟩
  intro τ' h'
  obtain ⟨hu', hr', hf'⟩ := P.facet_spec h'.1
  exact P.enc_inj hu' hU hr' hR (uniq _ ⟨hf', (P.enc_le ho.1 hu' ho.2.1 hr').2 h'.2.1, h'.2.2⟩)

noncomputable def ownerFacet (i : P.Idx) (σ : face) : face := by
  classical
  exact if ho : P.Own i σ then (P.unique_attachment ho).exists.choose else ∅

theorem chosen {i : P.Idx} {σ : face} (ho : P.Own i σ) : P.Attaches i σ (P.ownerFacet i σ) := by
  classical
  simpa [ownerFacet, ho] using (P.unique_attachment ho).exists.choose_spec

noncomputable def tau (i : P.Idx) (τ : face) : face := by
  classical
  exact τ.filter (fun a => BASEPT.InTau (P.data i).p (P.S i τ) (B.coor (P.chamber i) (vec Q B.z a)))

noncomputable def val (i : P.Idx) (τ : face) : ℝ := (P.data i).gF (P.S i τ) (P.data i).p

theorem tau_le {i : P.Idx} {τ σ : face} (hf : τ ∈ P.Fs i) (sub : σ ⊆ τ) :
    P.tau i τ ⊆ σ ↔ ∀ e, BASEPT.InTau (P.data i).p (P.S i τ) e → e ∈ P.S i σ := by
  classical
  constructor
  · intro ht e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he.1
    exact Finset.mem_image_of_mem _ (ht (Finset.mem_filter.mpr ⟨ha, he⟩))
  · intro h a ha
    obtain ⟨hat, het⟩ := Finset.mem_filter.mp ha
    obtain ⟨b, hb, eq⟩ := Finset.mem_image.mp (h _ het)
    obtain ⟨hu, hr, _⟩ := P.facet_spec hf
    exact P.coord_inj hu hr (sub hb) hat eq ▸ hb

theorem cover {σ : face} (hu : σ ∈ B.U) (ho : σ ∉ B.O) : ∃ i, P.Own i σ := by
  classical
  let s : New B := ⟨σ, hu, ho⟩
  let i : P.Idx := ⟨P.nearest s, s, rfl⟩
  have hr : B.Rep (P.chamber i).h σ := P.seed_rep s
  have hn := P.near_seed s
  refine ⟨i, hu, hr, ?_, (P.no_descent_iff hr (P.all_bad_selected i)).2 hn⟩
  have he := P.encoded hr
  have hmem := (B.cells_spec P.rs P.fa P.cc P.lift (P.chamber i) _).2 ⟨_, he⟩
  refine ⟨hmem, (P.data i).setting.2.2.1 _ hmem ⟨_, (B.center_spec P.rs P.fa P.cc P.lift hr).1, ?_⟩⟩
  constructor
  · intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    exact P.center_nonneg hr j
  · simp

theorem interval {i : P.Idx} {τ σ : face} (hf : τ ∈ P.Fs i) (sub : σ ⊆ τ) :
    P.tau i τ ⊆ σ ↔ P.Own i σ ∧ P.ownerFacet i σ = τ := by
  classical
  obtain ⟨hu, hr, hx⟩ := P.facet_spec hf
  have hσ := B.uc.2 τ hu σ sub
  have hrσ := B.rep_down P.lift hu hr sub
  have H := P.base.2.2.1 _ _ _ _ _ (P.data i).setting _ (P.data i).basePt _ hx _
    ((P.enc_le hσ hu hrσ hr).2 sub)
  rw [P.tau_le hf sub, ← H]
  constructor
  · rintro ⟨hcell, hnd, hneg⟩
    have own : P.Own i σ := ⟨hσ, hrσ, hcell, hnd⟩
    exact ⟨own, (P.unique_attachment own).unique (P.chosen own) ⟨hf, sub, hneg⟩⟩
  · rintro ⟨own, rfl⟩
    exact ⟨own.2.2.1, own.2.2.2, (P.chosen own).2.2⟩

theorem far {i : P.Idx} {σ : face} (ho : P.Own i σ) {j : P.Idx} {τ : face}
    (hf : τ ∈ P.Fs j) (sub : σ ⊆ τ) : j = i ∨ P.rk i < P.rk j := by
  obtain ⟨hu, hr, hx⟩ := P.facet_spec hf
  have hσ := B.rep_down P.lift hu hr sub
  have near := (P.no_descent_iff ho.2.1 (P.all_bad_selected i)).1 ho.2.2.2
  obtain same | lt := (P.cd Q B.q B.g0 P.b0 (B.ell P.lift) P.reg _ (B.point_inE P.lift ho.1)).2 _
    near _ (P.chamber j).reg (P.center_chamber hσ)
  · have D : j.val = i.val := Subtype.ext ((P.chart_eq _).symm.trans (same.trans (P.chart_eq _)))
    exact Or.inl (Subtype.ext D)
  · exact Or.inr lt

theorem shell (asm : TASV.UNIT_TASV.{0,0}) :
    SHL.IvShell (B.U \ B.O) (rhoL Q B.F B.L B.u) := by
  classical
  apply asm AType P.Idx B.U B.O (rhoL Q B.F B.L B.u) P.rk P.Fs P.tau P.val P.Own P.ownerFacet B.uc (Finset.filter_subset ..)
  constructor
  · intro i τ ht
    obtain ⟨hu, hr, hx⟩ := P.facet_spec ht
    have card : (P.S i τ).card = τ.card :=
      Finset.card_image_of_injOn (fun _ ha _ hb h => P.coord_inj hu hr ha hb h)
    have size := hx.2
    rw [Module.finrank_fin_fun, card] at size
    have eq := size.trans (P.data i).dimension
    exact ⟨hu, by rw [eq]; omega, Finset.filter_subset ..⟩
  · exact fun _ hu ho => P.cover hu ho
  · intro i σ ho
    exact ⟨by rw [B.old_empty]; simp, (P.chosen ho).1, (P.chosen ho).2.1⟩
  · exact fun _ _ hf _ sub => P.interval hf sub
  · exact fun _ _ ho _ _ hf sub => P.far ho hf sub
  · intro i σ ho τ ht sub hne
    obtain ⟨hF, hsub, hneg⟩ := P.chosen ho
    obtain ⟨hu, hr, hfx⟩ := P.facet_spec hF
    obtain ⟨hu', hr', hfx'⟩ := P.facet_spec ht
    exact P.base.2.2.2 _ _ _ _ _ (P.data i).setting _ (P.data i).basePt _ _ (P.data i).kinked
      _ ho.2.2.1 ho.2.2.2 _ hfx ((P.enc_le ho.1 hu ho.2.1 hr).2 hsub) hneg
      _ hfx' ((P.enc_le ho.1 hu' ho.2.1 hr').2 sub) (fun e => hne (P.enc_inj hu' hu hr' hr e))

end Parts

end HXFRSTAux

theorem FRST.unitProof_FRST : FRST.UNIT_FRST := by
  intro rs fa fb _ _ rb _ cb cc cd ce base kink asm lift pc ord dimch dimrho Q F u L nf tb order b hm noAtoms
  let B : HXFRSTAux.Block Q := ⟨F, u, L, nf, tb, order, b, hm, noAtoms⟩
  obtain ⟨b0, reg⟩ := HXFRSTAux.existsRegular Q B.q B.g0
  let P : HXFRSTAux.Parts B := ⟨rs, fa, fb, rb, cb, cc, cd, ce, base, kink, lift, pc, ord, dimch, b0, reg⟩
  exact ⟨HXRF.rhoL Q F L u, (dimrho Q F u L nf).symm, P.shell asm⟩

namespace SBLK

def UNIT_SBLK : Prop :=
  NCON.UNIT_NCON → NDSC.UNIT_NDSC → FACP.FACT → SPRD.UNIT_SPRD.{0, 0, 0} → (∀ Q : F18.CoxFactor, FirstAt Q) → (∀ Q : F18.CoxFactor, RELSH.ShellAt Q) →
    ∀ Q : F18.CoxFactor, BlocksAt Q

end SBLK

open F1 F16 F18 HXRF SHL

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace HXSBLKAux

theorem emptyShell {V : Type*} [LinearOrder V] (m : ℕ) :
    IvShell (∅ : Finset (Finset V)) m := by
  refine ⟨0, fun _ => ∅, fun _ => ∅, ?_, ?_⟩
  · intro i hi
    exact (Nat.not_lt_zero i hi).elim
  · simp

theorem intervalOfRelative {V : Type*} [LinearOrder V] {U O : Finset (Finset V)}
    {d : ℤ} {m : ℕ} (hm : (m : ℤ) = d + 1) (h : RELSH.RelShellable U O d) :
    IvShell (U \ O) m := by
  obtain ⟨N, Fc, τ, _, _, _, hstep, hcover⟩ := h
  refine ⟨N, Fc, τ, ?_, ?_⟩
  · intro i hi
    obtain ⟨hcard, _, hsub, hrest⟩ := hstep i hi
    refine ⟨by exact_mod_cast hcard.trans hm.symm, hsub, ?_⟩
    intro S hS
    have hU := (hcover S).2 (Or.inr ⟨i, hi, hS⟩)
    simpa only [Finset.mem_sdiff, hU, true_and] using hrest S hS
  · intro S hS
    obtain ⟨hU, hO⟩ := Finset.mem_sdiff.mp hS
    exact ((hcover S).1 hU).resolve_left hO

theorem mixedOfNew (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
    (tb : Q.G → ℕ) (b z : Q.G) (hn : IsNF Q L u 1) (ho : IsBlockOrder Q L tb)
    (hz : IsBlockMin Q L b z) (hne : z ≠ 1) (hA : Ablk Q F u 1 L b = ∅)
    (hnew : NewFace Q F u 1 L tb b) : Mixed Q u 1 := by
  have hold := (HXU06.U06oAux.oldComplex Q F u L tb b z ho hz hne).1
  constructor
  · intro hp
    have hfull := U04Aux.full_parabolic_of_fixPlus Q u L hn hp
    rw [(U04Aux.single_block Q F u L tb b hfull ho).2] at hold
    exact Finset.notMem_empty _ hold
  · intro hm
    obtain ⟨s, hs, hnot⟩ := hnew
    rw [U04Aux.nfree_block_of_fixMinus Q F u L b hm hA, Finset.mem_singleton] at hs
    subst s
    exact hnot hold

theorem shellWithoutN (hnd : NDSC.UNIT_NDSC) (Q : CoxFactor) (hfirst : SBLK.FirstAt Q)
    (hT : RELSH.ShellAt Q) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
    (hn : IsNF Q L u 1) (tb : Q.G → ℕ) (ho : IsBlockOrder Q L tb) (b : Q.G)
    (hA : Ablk Q F u 1 L b = ∅) :
    ∃ m : ℕ, (m : ℤ) = dim (piece Q (some F) u 1) + 1 ∧
      IvShell (Ublk Q F u 1 L b \ Oblk Q F u 1 L tb b) m := by
  classical
  obtain ⟨z, hz⟩ := U03Aux.blockMin_exists Q L b
  by_cases hz1 : z = 1
  · subst z
    exact hfirst F u L hn tb ho b hz hA
  let m := (piece Q (some F) u 1).sup Finset.card
  have hm : (m : ℤ) = dim (piece Q (some F) u 1) + 1 := by simp [dim, m]
  refine ⟨m, hm, ?_⟩
  by_cases hnew : NewFace Q F u 1 L tb b
  · have hc : IsCoreBlock Q F u 1 L b z := ⟨hA, hnd Q F u L hn tb ho b z hz hA hnew⟩
    have hmix := mixedOfNew Q F u L tb b z hn ho hz hz1 hA hnew
    exact intervalOfRelative hm (hT F u L hn hmix tb ho b z hz hc hz1 hnew)
  · have hempty : Ublk Q F u 1 L b \ Oblk Q F u 1 L tb b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact hnew ⟨s, (Finset.mem_sdiff.mp hs).1, (Finset.mem_sdiff.mp hs).2⟩
    rw [hempty]
    exact emptyShell m

end HXSBLKAux

theorem SBLK.unitProof_SBLK : SBLK.UNIT_SBLK := by
  classical
  intro hnc hnd hfac hsprd hfirst hT Q F u L hn tb ho b
  obtain ⟨r, C, v, w, S, t, f, hpart, hinj, hfaces, hdim⟩ := hfac Q F u L hn tb ho b
  let M (j : Fin r) := Ublk (C j) F (v j) 1 (S j) (w j) \ Oblk (C j) F (v j) 1 (S j) (t j) (w j)
  have hfactor (j : Fin r) : ∃ m : ℕ, (m : ℤ) = dim (piece (C j) (some F) (v j) 1) + 1 ∧ IvShell (M j) m :=
    HXSBLKAux.shellWithoutN hnd (C j) (hfirst _) (hT _) F (v j) (S j) (hpart j).1 (t j) (hpart j).2.1 (w j) (hpart j).2.2
  choose m hm hsh using hfactor
  have vertex (j : Fin r) (x : AtomOf (CPFVtx (C j).B)) (hx : ∃ s ∈ M j, x ∈ s) :
      ({x} : Finset _) ∈ piece (C j) (some F) (v j) 1 := by
    obtain ⟨s, hs, hx⟩ := hx
    have hsU : s ∈ Ublk (C j) F (v j) 1 (S j) (w j) := (Finset.mem_sdiff.mp hs).1
    exact (U04Aux.piece_complex (C j) F (v j) 1).2 s (Finset.mem_filter.mp hsU).1 {x}
      (Finset.singleton_subset_iff.mpr hx)
  have hprod := hsprd.2 r (fun j => AtomOf (CPFVtx (C j).B)) (AtomOf (CPFVtx Q.B)) M
    (Mblk Q F u 1 L b \ Mpblk Q F u 1 L tb b) m f
    (fun j j' x x' hx hx' he => hinj j j' x x' (vertex j x hx) (vertex j' x' hx') he)
    hfaces hsh
  obtain ⟨z, hz⟩ := U03Aux.blockMin_exists Q L b
  obtain ⟨hR, hdis, hnew⟩ := hnc Q F u L hn tb ho b z hz
  refine ⟨(∑ j, m j) + (Ablk Q F u 1 L b).card, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_sum, hdim]
    simp_rw [hm]
    exact add_comm _ _
  · exact hsprd.1 _ _ _ _ _ _ hR (fun s hs => hdis s (Finset.mem_sdiff.mp hs).1) hnew hprod

namespace SHEND

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- **SHELLABILITY**: for every finite irreducible Coxeter system (one node and non-crystallographic ones included), every colouring `χ` of the nodes by two classes of pairwise
commuting simple reflections, `F ∈ {S, SR}` and every `w ∈ W`, the orbit-face complex `K(F, w)` is pure and shellable. -/
def SHELLTHM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (F : Refl) (w : W), SHL.Shellable (Kfw cs χ F w)

def UNIT_SHEND : Prop :=
  THMT.ORDERFN → (∀ Q : F18.CoxFactor, STR.StarAt Q) → SHELLTHM ∧ F16.MainTheorem

end SHEND

namespace SKFW

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def UNIT_SKFW : Prop :=
  SCAT.UNIT_SCAT.{0} → SHCM.UNIT_SHCM.{0, 0} → (∀ Q : F18.CoxFactor, SBLK.BlocksAt Q) → SHEND.SHELLTHM

end SKFW

namespace HXSKFWAux

open F1 F16 F18 HXRF HXRF.U03Aux SHL

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- A face present at stage `n` first appeared in a difference before `n`. -/
private theorem exists_layer {α : Type*} [DecidableEq α] (S : ℕ → Finset α)
    (h0 : S 0 = ∅) {s : α} {n : ℕ} (hs : s ∈ S n) :
    ∃ i < n, s ∈ S (i + 1) \ S i := by
  induction n with
  | zero => simp [h0] at hs
  | succ n ih =>
    by_cases hp : s ∈ S n
    · obtain ⟨i, hi, h⟩ := ih hp
      exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
    · exact ⟨n, Nat.lt_succ_self n, Finset.mem_sdiff.mpr ⟨hs, hp⟩⟩

private theorem shellable_normalForm (Q : CoxFactor) (F : F16.Refl) (u : Q.G)
    (L : Finset Q.B) (hnf : IsNF Q L u 1) (hcat : SCAT.UNIT_SCAT.{0})
    (hA : SHCM.SHCM_A.{0}) (hblocks : SBLK.BlocksAt Q) :
    Shellable (piece Q (some F) u 1) := by
  classical
  obtain ⟨tb, ht⟩ := blockOrder_exists Q L
  let S := stage Q F u 1 L tb
  let Nb (i : ℕ) := S (i + 1) \ S i
  have h0 : S 0 = ∅ := stage_zero Q F u 1 L tb
  have monoS {i j : ℕ} (h : i ≤ j) : S i ⊆ S j := stage_mono Q F u 1 L tb h
  obtain ⟨r, hr⟩ := stage_covers Q F u 1 L tb
  change S r = piece Q (some F) u 1 at hr
  have hK := U03Aux.piece_complex Q F u 1
  have blocks := hblocks F u L hnf tb ht
  obtain ⟨m, hm, _⟩ := blocks 1
  refine (hA _ _ m hK (hcat _ _ m r Nb ?_ ?_ ?_ ?_)).1
  · intro s
    rw [← hr]
    constructor
    · exact exists_layer S h0
    · rintro ⟨i, hi, hs⟩
      exact monoS hi (Finset.mem_sdiff.mp hs).1
  · intro i _ j _ s hi hj
    apply le_antisymm
    · by_contra! h
      exact (Finset.mem_sdiff.mp hi).2 (monoS h (Finset.mem_sdiff.mp hj).1)
    · by_contra! h
      exact (Finset.mem_sdiff.mp hj).2 (monoS h (Finset.mem_sdiff.mp hi).1)
  · intro i _ G hG s hs
    have hG' : G ∈ S (i + 1) := (Finset.mem_sdiff.mp hG).1
    have hsub := (stage_complex Q F u 1 L tb (i + 1) hK ⟨G, hG'⟩).2 G hG' s hs
    obtain ⟨j, hj, h⟩ := exists_layer S h0 hsub
    exact ⟨j, Nat.le_of_lt_succ hj, h⟩
  · intro i _
    change IvShell (stage Q F u 1 L tb (i + 1) \ stage Q F u 1 L tb i) m
    by_cases hb : ∃ b, tb b = i
    · obtain ⟨b, rfl⟩ := hb
      rw [stage_excision Q F u 1 L tb ht b]
      obtain ⟨k, hk, h⟩ := blocks b
      have heq : k = m := by omega
      exact heq ▸ h
    · rw [stage_gap Q F u 1 L tb i (not_exists.mp hb), Finset.sdiff_self]
      exact ⟨0, fun _ => ∅, fun _ => ∅, by simp, by simp⟩

theorem shellable_Kfw (Q : CoxFactor) (F : F16.Refl) (w : Q.G)
    (hcat : SCAT.UNIT_SCAT.{0}) (hsh : SHCM.UNIT_SHCM.{0, 0})
    (hblocks : SBLK.BlocksAt Q) : Shellable (Kfw Q.cs Q.chi F w) := by
  have hmap : pieceT Q (some F) w 1 = Tmap Q.chi F w := by
    funext x
    change Fx Q.chi F (act Q.cs w (dact (1 : Equiv.Perm Q.B) x)) = Fx Q.chi F (act Q.cs w x)
    rw [U04Aux.Extreme.HalfTurn.dact_one_v Q x]
  unfold Kfw
  rw [← hmap]
  change Shellable (piece Q (some F) w 1)
  obtain ⟨g, L, hnf⟩ := U04Aux.Extreme.normalize_untwisted Q w
  have iso := U04Aux.Extreme.conjugate_piece Q F w g
  exact hsh.2.2 _ _ _ _ (U03Aux.piece_complex Q F w 1) (F11.simpIso_symm _ _ iso)
    (shellable_normalForm Q F _ L hnf hcat hsh.1 hblocks)

end HXSKFWAux

theorem SKFW.unitProof_SKFW : SKFW.UNIT_SKFW := by
  intro hcat hsh hblocks B W _ _ M _ _ cs hirr χ F w
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr }
  exact HXSKFWAux.shellable_Kfw Q F w hcat hsh (hblocks Q)

namespace SHX

theorem cf91 : HXU06.CF91 := unitProof_CF91

theorem lift : TLIFT.LIFT :=
  TLIFT.unitProof_TLIFT S1REG.unitProof_S1REG.2.2 OWNB.unitProof_OWNB.2.1 RSALL.faces.1 (RSALL.realised cf91).2.1 (RSALL.realised cf91).2.2

theorem piece : TPIECE.PIECE :=
  TPIECE.unitProof_TPIECE (RSALL.walls cf91).1 RSALL.faces.1 RSALL.faces.2.1 (RSALL.realised cf91).1 (RSALL.realised cf91).2.1 (RSALL.realised cf91).2.2
    (RSALL.convex cf91) THALF.unitProof_THALF.{0}

theorem ord (h : THMT.ORDERFN) : TORD.ORD := TORD.unitProof_TORD h RSALL.faces.1 (RSALL.realised cf91).2.2

theorem bridge : TBRI.BRI_A ∧ TBRI.BRI_B := TBRI.unitProof_TBRI lift CHALL.chartRays

theorem dimrho : TBRI.DIMRHO := fun Q F u L h => (L65CT.closed.1 Q F u L h).2.1

theorem dimch : DIMCH.DIMCH_A := TDIM.dimch cf91

/-- Theorem T in the wording of the assembly: no input but the cited order function. -/
theorem theoremT (h : THMT.ORDERFN) : TMAIN.THEOREMT :=
  TMAIN.unitProof_TMAIN RSALL.rootSide.2.2 RSALL.faces.1 RSALL.faces.2.1 RSALL.faces.2.2 (RSALL.realised cf91).1 (RSALL.realised cf91).2.1
    (RSALL.realised cf91).2.2 CHALL.chartMap.2.1 CHALL.chartRays CHALL.nearest.1 CHALL.nearest.2 BASEPT.unitProof_BASEPT.{0}
    TKINK.unitProof_TKINK.{0} TASM.unitProof_TASM.{0, 0} lift piece (ord h)

theorem star (Q : F18.CoxFactor) (H : STR.StarAt Q) : CHT.StarAt Q :=
  STB.unitProof_STB RSALL.rootSide.2.2 RSALL.faces.1 RSALL.faces.2.1 CHALL.chartMap.2.1 CHALL.chartRays CHALL.chartMap.2.2 Q H

/-- Theorem T at the factor `Q`: from the cited order function and STAR at `Q`. -/
theorem shell (hO : THMT.ORDERFN) (Q : F18.CoxFactor) (hS : STR.StarAt Q) : RELSH.ShellAt Q :=
  theoremT hO Q (bridge.1 Q (star Q hS)) (bridge.2 dimch dimrho Q)

/-- The first block, at every factor: from the cited order function; no STAR. -/
theorem first (hO : THMT.ORDERFN) : ∀ Q : F18.CoxFactor, SBLK.FirstAt Q :=
  FRST.unitProof_FRST RSALL.rootSide.2.2 RSALL.faces.1 RSALL.faces.2.1 RSALL.faces.2.2 (RSALL.realised cf91).1 (RSALL.realised cf91).2.1
    (RSALL.realised cf91).2.2 CHALL.chartMap.2.1 CHALL.chartRays CHALL.nearest.1 CHALL.nearest.2 BASEPT.unitProof_BASEPT.{0}
    TKINK.unitProof_TKINK.{0} TASV.unitProof_TASV.{0, 0} lift
    (TPCO.unitProof_TPCO RSALL.faces.1 RSALL.faces.2.1 (RSALL.realised cf91).1 (RSALL.realised cf91).2.1 (RSALL.realised cf91).2.2) (ord hO) dimch dimrho

/-- Every block of every member in normal form, at every factor. -/
theorem blocks (hO : THMT.ORDERFN) (hS : ∀ Q : F18.CoxFactor, STR.StarAt Q) : ∀ Q : F18.CoxFactor, SBLK.BlocksAt Q :=
  SBLK.unitProof_SBLK NCON.unitProof_NCON NDSC.unitProof_NDSC (FACP.unitProof_FACP dimrho) SPRD.unitProof_SPRD.{0, 0, 0} (first hO) (fun Q => shell hO Q (hS Q))

end SHX

section SHENDproof

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem SHEND.unitProof_SHEND : SHEND.UNIT_SHEND := by
  intro hO hS
  have h : SHEND.SHELLTHM := SKFW.unitProof_SKFW SCAT.unitProof_SCAT.{0} SHCM.unitProof_SHCM.{0, 0} (SHX.blocks hO hS)
  exact ⟨h, fun B W _ _ M _ _ cs hirr χ F w => SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ (h B W M cs hirr χ F w)⟩

end SHENDproof
