/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step78.Basic

@[expose] public section

/-!
# The symmetry in copies of the doubled complex

HAND PROOF. Some earlier files define the doubled complex with their own vertex type. The file shows that the statement "`T_w` maps the family of
faces onto itself" is the same for all copies. The general lemma `symAt_transport`: if an injective map of vertices carries one family onto the other
and commutes with the two vertex maps, then one family is invariant exactly when the other one is. For the two copies the file checks these
conditions: facets go to facets, faces to faces, and the map of vertices keeps the copy and the vertex of the parking complex, so it commutes with
`T_w`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F78.SymTransport

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster RidgeReflection)

open HXT63 (ClusterPairwise BaseAdjacent)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

attribute [local instance] HXT73.XiVtx.linearOrder HXT74.XiVtx.linearOrder

theorem symAt_transport {A A' : Type*} [DecidableEq A] [DecidableEq A'] (T : A ↪ A')
    {X : Finset (Finset A)} {X' : Finset (Finset A')} {t : A → A} {t' : A' → A'}
    (hX : ∀ c', c' ∈ X' ↔ ∃ c ∈ X, c.map T = c')
    (ht : ∀ c : Finset A, (c.map T).image t' = (c.image t).map T) :
    X'.image (fun c => c.image t') = X' ↔ X.image (fun c => c.image t) = X := by
  constructor
  · intro h
    ext c
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨d, hd, rfl⟩
      have h1 : (d.map T).image t' ∈ X' := by
        rw [← h]
        exact Finset.mem_image_of_mem _ ((hX _).2 ⟨d, hd, rfl⟩)
      rw [ht] at h1
      obtain ⟨c0, hc0, he⟩ := (hX _).1 h1
      rw [Finset.map_inj] at he
      rw [← he]
      exact hc0
    · intro hc
      have h1 : c.map T ∈ X'.image (fun c => c.image t') := by
        rw [h]
        exact (hX _).2 ⟨c, hc, rfl⟩
      simp only [Finset.mem_image] at h1
      obtain ⟨d', hd', he⟩ := h1
      obtain ⟨d, hd, rfl⟩ := (hX _).1 hd'
      rw [ht, Finset.map_inj] at he
      exact ⟨d, hd, he⟩
  · intro h
    ext c'
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨d', hd', rfl⟩
      obtain ⟨d, hd, rfl⟩ := (hX _).1 hd'
      rw [ht]
      refine (hX _).2 ⟨d.image t, ?_, rfl⟩
      rw [← h]
      exact Finset.mem_image_of_mem _ hd
    · intro hc'
      obtain ⟨c, hc, rfl⟩ := (hX _).1 hc'
      rw [← h] at hc
      simp only [Finset.mem_image] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      exact ⟨d.map T, (hX _).2 ⟨d, hd, rfl⟩, ht d⟩

def toX73 (B : Type) : XiVtx B ↪ HXT73.XiVtx B where
  toFun v := ⟨v.half, v.vtx⟩
  inj' a b h := by
    cases a
    cases b
    injection h with h1 h2
    subst h1
    subst h2
    rfl

theorem mem_xiFacets73_iff {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (F' : Finset (HXT73.XiVtx B)) :
    F' ∈ HXT73.xiFacets cs χ ω k ↔ ∃ F ∈ xiFacets cs χ ω k, F.map (toX73 B) = F' := by
  have hf : ∀ p : Finset (CPFVtx B) × Finset (CPFVtx B),
      (p.1.image (XiVtx.mk false) ∪ p.2.image (XiVtx.mk true)).map (toX73 B) =
        p.1.image (HXT73.XiVtx.mk false) ∪ p.2.image (HXT73.XiVtx.mk true) := by
    intro p
    ext u
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨x, (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩), rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨_, Or.inl ⟨v, hv, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, rfl⟩
  unfold HXT73.xiFacets xiFacets
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, hf p⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, (hf p).symm⟩

theorem mem_Xi73_iff {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (c' : Finset (HXT73.XiVtx B)) :
    c' ∈ HXT73.Xi cs χ ω k ↔ ∃ c ∈ Xi cs χ ω k, c.map (toX73 B) = c' := by
  unfold HXT73.Xi Xi
  simp only [Finset.mem_biUnion, Finset.mem_powerset]
  constructor
  · rintro ⟨F', hF', hc'⟩
    obtain ⟨F, hF, rfl⟩ := (mem_xiFacets73_iff cs χ ω k F').1 hF'
    refine ⟨F.filter (fun v => toX73 B v ∈ c'), ⟨F, hF, Finset.filter_subset _ _⟩, ?_⟩
    ext u
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩
      exact hv
    · intro hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 (hc' hu)
      exact ⟨v, ⟨hv, hu⟩, rfl⟩
  · rintro ⟨c, ⟨F, hF, hcF⟩, rfl⟩
    exact ⟨F.map (toX73 B), (mem_xiFacets73_iff cs χ ω k _).2 ⟨F, hF, rfl⟩, Finset.map_subset_map.2 hcF⟩

theorem map_image_xiT73 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (w : W) (c : Finset (XiVtx B)) :
    (c.map (toX73 B)).image (HXT73.xiT χ w) = (c.image (xiT χ w)).map (toX73 B) := by
  ext u
  simp only [Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩

def toX74 (B : Type) : XiVtx B ↪ HXT74.XiVtx B where
  toFun v := ⟨v.half, v.vtx⟩
  inj' a b h := by
    cases a
    cases b
    injection h with h1 h2
    subst h1
    subst h2
    rfl

theorem mem_xiFacets74_iff {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (F' : Finset (HXT74.XiVtx B)) :
    F' ∈ HXT74.xiFacets cs χ ω k ↔ ∃ F ∈ xiFacets cs χ ω k, F.map (toX74 B) = F' := by
  have hf : ∀ p : Finset (CPFVtx B) × Finset (CPFVtx B),
      (p.1.image (XiVtx.mk false) ∪ p.2.image (XiVtx.mk true)).map (toX74 B) =
        p.1.image (HXT74.XiVtx.mk false) ∪ p.2.image (HXT74.XiVtx.mk true) := by
    intro p
    ext u
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨x, (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩), rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨_, Or.inl ⟨v, hv, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, rfl⟩
  unfold HXT74.xiFacets xiFacets
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, hf p⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, (hf p).symm⟩

theorem mem_Xi74_iff {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (c' : Finset (HXT74.XiVtx B)) :
    c' ∈ HXT74.Xi cs χ ω k ↔ ∃ c ∈ Xi cs χ ω k, c.map (toX74 B) = c' := by
  unfold HXT74.Xi Xi
  simp only [Finset.mem_biUnion, Finset.mem_powerset]
  constructor
  · rintro ⟨F', hF', hc'⟩
    obtain ⟨F, hF, rfl⟩ := (mem_xiFacets74_iff cs χ ω k F').1 hF'
    refine ⟨F.filter (fun v => toX74 B v ∈ c'), ⟨F, hF, Finset.filter_subset _ _⟩, ?_⟩
    ext u
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩
      exact hv
    · intro hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 (hc' hu)
      exact ⟨v, ⟨hv, hu⟩, rfl⟩
  · rintro ⟨c, ⟨F, hF, hcF⟩, rfl⟩
    exact ⟨F.map (toX74 B), (mem_xiFacets74_iff cs χ ω k _).2 ⟨F, hF, rfl⟩, Finset.map_subset_map.2 hcF⟩

theorem map_image_xiT74 {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (w : W) (c : Finset (XiVtx B)) :
    (c.map (toX74 B)).image (HXT74.xiT χ w) = (c.image (xiT χ w)).map (toX74 B) := by
  ext u
  simp only [Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩

theorem xiSymAt_hxt73_iff {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (w : W) : HXT73.XiSymAt cs χ ω k w ↔ XiSymAt cs χ ω k w := by
  exact symAt_transport (toX73 B) (mem_Xi73_iff cs χ ω k) (map_image_xiT73 χ w)

theorem xiSymAt_hxt74_iff {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (w : W) : HXT74.XiSymAt cs χ ω k w ↔ XiSymAt cs χ ω k w := by
  exact symAt_transport (toX74 B) (mem_Xi74_iff cs χ ω k) (map_image_xiT74 χ w)

end F78.SymTransport
