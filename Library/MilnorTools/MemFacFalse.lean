/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SignFan
public import Library.MilnorTools.ForkAltProdZero
public import Library.ParkingComplex.Step18.JoinApi

@[expose] public section

/-!
# The doubled cluster fan: number of facets, cones and faces

HAND PROOF of `unitProof_FANCOUNT`. `W` is finite and irreducible with a two-colouring. Let `Cat` be the number of clusters.
1. Completeness of the fan of the doubled complex in the sum of two copies of `V` is an imported theorem (`SIGN1FAN`). Each facet has `2|B|` vertices.
2. The points of a face are linearly independent. So a ray that is in the cone of a face, with coordinates in a part of the face, belongs to that part (`mem_of_ray`). Two cones meet in the cone of the common face. So a ray in the cone of a face `c` is a vertex of `c` (`face_of_ray`). Hence faces with equal cones are equal (`cone_inj`).
3. For two clusters `C`, `C'` there is exactly one adjacent element `r = r(C, C')` of `W`. The facets are the images of the triples `(C, C', u)`, `u ∈ W`: the first half consists of the points `u x_a`, `a ∈ C`, and the second half of the points `u r x_b`, `b ∈ C'`. The labels of a facet give `C` and `C'`. The points of a cluster span `V`, so they give `u` (`fac_inj`). So there are `|W| Cat²` facets (`card_facets`).
4. Each vertex of the parking complex gives one ray in each half, and no two rays are proportional. A set of vertices in one half spans a cone of the fan if and only if it is a face of the parking complex. This follows from steps 2 and 3.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FANCOUNT

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- `Cat(W)`: the number of clusters. -/
noncomputable def Cat {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ :=
  Nat.card {C : Finset (B →₀ ℝ) // IsCluster χ C}

def UNIT_FANCOUNT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ χ : Bicolouring cs, (∃ ω k, IsFundamentalWeights M ω ∧ IsDecoration cs χ k) ∧
      ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
        IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) ∧
        ((∀ c ∈ facets (Xi cs χ ω k), c.card = 2 * Fintype.card B) ∧ (facets (Xi cs χ ω k)).card = Nat.card W * Cat χ ^ 2) ∧
        ((∀ c ∈ Xi cs χ ω k, ∀ c' ∈ Xi cs χ ω k, coneOf (xiRay χ k) c = coneOf (xiRay χ k) c' → c = c') ∧
          {K | ∃ c ∈ facets (Xi cs χ ω k), K = coneOf (xiRay χ k) c}.ncard = Nat.card W * Cat χ ^ 2) ∧
        ((∀ (b : Bool), ∀ v ∈ verts (cpf cs χ), {(⟨b, v⟩ : XiVtx B)} ∈ Xi cs χ ω k) ∧
          ∀ v v' : XiVtx B, v.vtx ∈ verts (cpf cs χ) → v'.vtx ∈ verts (cpf cs χ) → v ≠ v' → ∀ t : ℝ, 0 < t → xiRay χ k v ≠ t • xiRay χ k v') ∧
        ∀ (b : Bool) (A : Finset (CPFVtx B)), A ⊆ verts (cpf cs χ) →
          ((∃ c ∈ Xi cs χ ω k, coneOf (xiRay χ k) (A.image (XiVtx.mk b)) = coneOf (xiRay χ k) c) ↔ A ∈ cpf cs χ)

end FANCOUNT

namespace FANCOUNT

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Fan

variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U}

theorem ray_mem {c : Finset ι} {a : ι} (ha : a ∈ c) : ρ a ∈ coneOf ρ c :=
  ⟨fun b => if b = a then 1 else 0, fun b _ => by simp only; split_ifs <;> norm_num, by simp [ha]⟩

/-- if the ray of a vertex of a face lies in the cone of a part of the face, the vertex is in the part -/
theorem mem_of_ray {c t : Finset ι} (hI : LinearIndependent ℝ fun a : c => ρ (a : ι)) (ht : t ⊆ c) {a : ι} (ha : a ∈ c) (h : ρ a ∈ coneOf ρ t) : a ∈ t := by
  obtain ⟨l, -, hl⟩ := h
  by_contra hat
  have h0 : ∑ b ∈ c, ((if b ∈ t then l b else 0) - if b = a then 1 else 0) • ρ b = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq', ha, ite_true]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 ht, ← hl, sub_self]
  have := ROTCM.eq_zero_of hI h0 ha
  simp [hat] at this

theorem face_of_ray {E : Submodule ℝ U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {a : ι} (ha : {a} ∈ Φ) {c : Finset ι} (hc : c ∈ Φ)
    (h : ρ a ∈ coneOf ρ c) : a ∈ c := by
  have h1 : ρ a ∈ coneOf ρ ({a} ∩ c) := by
    rw [← hF.2.2.2.1 _ ha _ hc]; exact ⟨ray_mem (Finset.mem_singleton_self a), h⟩
  exact (Finset.mem_inter.1 (mem_of_ray (hF.2.2.1 _ ha) Finset.inter_subset_left (Finset.mem_singleton_self a) h1)).2

theorem cone_inj {E : Submodule ℝ U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ)
    (h : coneOf ρ c = coneOf ρ c') : c = c' := by
  have key : ∀ {c c' : Finset ι}, c ∈ Φ → c' ∈ Φ → coneOf ρ c = coneOf ρ c' → c ⊆ c' := fun {c c'} hc hc' h a ha =>
    face_of_ray hF (hF.1.2 _ hc _ (Finset.singleton_subset_iff.2 ha)) hc' (h ▸ ray_mem ha)
  exact Finset.Subset.antisymm (key hc hc' h) (key hc' hc h.symm)

end Fan

section Count

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- the facet of a translated sheet -/
noncomputable def fac (r : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → W) (p : Finset (B →₀ ℝ) × Finset (B →₀ ℝ) × W) : Finset (XiVtx B) :=
  p.1.image (fun a => (⟨false, ⟨a, CoxeterSystem.geometricRepresentation cs p.2.2 (xv χ a)⟩⟩ : XiVtx B)) ∪
    p.2.1.image (fun b => (⟨true, ⟨b, CoxeterSystem.geometricRepresentation cs (p.2.2 * r p.1 p.2.1) (xv χ b)⟩⟩ : XiVtx B))

theorem mem_fac_false {r : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → W} {p : Finset (B →₀ ℝ) × Finset (B →₀ ℝ) × W} {v : CPFVtx B} :
    (⟨false, v⟩ : XiVtx B) ∈ fac cs χ r p ↔ v.root ∈ p.1 ∧ v.pt = CoxeterSystem.geometricRepresentation cs p.2.2 (xv χ v.root) := by
  unfold fac
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · have h2 := (XiVtx.mk.inj h).2
      subst h2; exact ⟨ha, rfl⟩
    · exact absurd (XiVtx.mk.inj h).1 (by decide)
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨v.root, h1, by rw [← h2]⟩

theorem mem_fac_true {r : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → W} {p : Finset (B →₀ ℝ) × Finset (B →₀ ℝ) × W} {v : CPFVtx B} :
    (⟨true, v⟩ : XiVtx B) ∈ fac cs χ r p ↔ v.root ∈ p.2.1 ∧ v.pt = CoxeterSystem.geometricRepresentation cs (p.2.2 * r p.1 p.2.1) (xv χ v.root) := by
  unfold fac
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · exact absurd (XiVtx.mk.inj h).1 (by decide)
    · have h2 := (XiVtx.mk.inj h).2
      subst h2; exact ⟨ha, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨v.root, h1, by rw [← h2]⟩

theorem fac_inj (r : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → W) {p p' : Finset (B →₀ ℝ) × Finset (B →₀ ℝ) × W} (hp : IsCluster χ p.1)
    (h : fac cs χ r p = fac cs χ r p') : p = p' := by
  have h1 : p.1 = p'.1 := by
    ext a
    constructor
    · intro ha
      have := (mem_fac_false cs χ (r := r) (p := p) (v := ⟨a, CoxeterSystem.geometricRepresentation cs p.2.2 (xv χ a)⟩)).2 ⟨ha, rfl⟩
      rw [h, mem_fac_false] at this; exact this.1
    · intro ha
      have := (mem_fac_false cs χ (r := r) (p := p') (v := ⟨a, CoxeterSystem.geometricRepresentation cs p'.2.2 (xv χ a)⟩)).2 ⟨ha, rfl⟩
      rw [← h, mem_fac_false] at this; exact this.1
  have h2 : p.2.1 = p'.2.1 := by
    ext a
    constructor
    · intro ha
      have := (mem_fac_true cs χ (r := r) (p := p) (v := ⟨a, CoxeterSystem.geometricRepresentation cs (p.2.2 * r p.1 p.2.1) (xv χ a)⟩)).2 ⟨ha, rfl⟩
      rw [h, mem_fac_true] at this; exact this.1
    · intro ha
      have := (mem_fac_true cs χ (r := r) (p := p') (v := ⟨a, CoxeterSystem.geometricRepresentation cs (p'.2.2 * r p'.1 p'.2.1) (xv χ a)⟩)).2 ⟨ha, rfl⟩
      rw [← h, mem_fac_true] at this; exact this.1
  have h3 : p.2.2 = p'.2.2 := by
    have hg := (F76.OneSheet.isCluster_iff cs χ p.1).mp hp
    have hs := F76.OneSheet.span_xv_eq_top cs χ p.1 hg.1 hg.2
    refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext_on_range hs fun a => ?_)
    have := (mem_fac_false cs χ (r := r) (p := p) (v := ⟨a, CoxeterSystem.geometricRepresentation cs p.2.2 (xv χ a)⟩)).2 ⟨a.2, rfl⟩
    rw [h, mem_fac_false] at this; exact this.2
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem card_facets (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) : (facets (Xi cs χ ω k)).card = Nat.card W * Cat χ ^ 2 := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hU := ROTCM.u1e B W M cs hM χ ω hω k hk
  have hr : ∃ r : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → W, ∀ C C', IsCluster χ C → IsCluster χ C' → SheetAdj cs χ ω k C C' (r C C') := by
    refine ⟨fun C C' => if h : IsCluster χ C ∧ IsCluster χ C' then (hU C C' h.1 h.2).choose else 1, fun C C' h h' => ?_⟩
    simp only [dite_eq_left (show IsCluster χ C ∧ IsCluster χ C' from ⟨h, h'⟩)]
    exact (hU C C' h h').choose_spec
  obtain ⟨r, hr⟩ := hr
  have hspan : HXT60.ClusterSpans χ := fun C hC => by
    have hg := (F76.OneSheet.isCluster_iff cs χ C).mp hC
    have hs := F76.OneSheet.span_xv_eq_top cs χ C hg.1 hg.2
    rwa [show Set.range (fun a : C => xv χ (a : B →₀ ℝ)) = xv χ '' (C : Set (B →₀ ℝ)) from by rw [Set.image_eq_range]; rfl] at hs
  let 𝒞 := (gammaC χ).filter (IsCluster χ)
  have h𝒞 : ∀ {C}, C ∈ 𝒞 ↔ IsCluster χ C := fun {C} => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨h.1, h⟩⟩
  have hcat : Cat χ = 𝒞.card := by
    unfold Cat
    rw [← Nat.card_eq_finsetCard 𝒞]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun C => h𝒞.symm)
  have himg : facets (Xi cs χ ω k) = (𝒞 ×ˢ 𝒞 ×ˢ (Finset.univ : Finset W)).image (fac cs χ r) := by
    ext c
    rw [F79.mem_facets_xi_iff, Finset.mem_image]
    constructor
    · rintro ⟨C, C', hC, hC', u, s, hs, rfl⟩
      have := HXT60.sheet_unique cs χ ω hω k hspan C C' hC hC' s (r C C') hs (hr C C' hC hC')
      subst this
      exact ⟨(C, C', u), by simp [h𝒞, hC, hC'], rfl⟩
    · rintro ⟨⟨C, C', u⟩, hp, rfl⟩
      simp only [Finset.mem_product, h𝒞, Finset.mem_univ, and_true] at hp
      exact ⟨C, C', hp.1, hp.2, u, r C C', hr C C' hp.1 hp.2, rfl⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_univ, hcat, Nat.card_eq_fintype_card]
  · ring
  · intro p hp p' _ h
    have hp' := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    exact fac_inj cs χ r (h𝒞.1 hp'.1) h

end Count

theorem unitProof_FANCOUNT : UNIT_FANCOUNT := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨?_, fun ω hω k hk => ?_⟩
  · obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
    obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
    exact ⟨ω, k, hω, hk⟩
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hH := F74.xi_half_faces cs χ ω k (ROTCM.u1e B W M cs hM χ ω hω k hk)
  have hcard := card_facets cs χ hM hω k hk
  have hcone : ∀ c ∈ Xi cs χ ω k, ∀ c' ∈ Xi cs χ ω k, coneOf (xiRay χ k) c = coneOf (xiRay χ k) c' → c = c' := fun c hc c' hc' h => cone_inj hF hc hc' h
  have hv : ∀ (b : Bool), ∀ v ∈ verts (cpf cs χ), {(⟨b, v⟩ : XiVtx B)} ∈ Xi cs χ ω k := by
    intro b v hv
    have := (hH b {v}).2 ((F18.JoinApi.mem_verts_iff _ v).1 hv)
    rwa [Finset.image_singleton] at this
  refine ⟨hF, ⟨fun c hc => F79.Kit.card_facet cs χ ω k hc, hcard⟩, ⟨hcone, ?_⟩, ⟨hv, ?_⟩, ?_⟩
  · have : {K | ∃ c ∈ facets (Xi cs χ ω k), K = coneOf (xiRay χ k) c} = coneOf (xiRay χ k) '' (facets (Xi cs χ ω k) : Set (Finset (XiVtx B))) := by
      ext K; exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩
    rw [this, Set.InjOn.ncard_image ?_, Set.ncard_coe_finset, hcard]
    intro c hc c' hc' h
    exact hcone c (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).1 c' (Finset.mem_filter.1 (Finset.mem_coe.1 hc')).1 h
  · intro v v' h h' hne t ht he
    have h1 := hv v.half v.vtx h
    have h2 := hv v'.half v'.vtx h'
    refine hne (Finset.mem_singleton.1 (face_of_ray hF (a := v) (c := {v'}) h1 h2 ?_))
    exact ⟨fun _ => t, fun _ _ => ht.le, by rw [he, Finset.sum_singleton]⟩
  · intro b A hA
    constructor
    · rintro ⟨c, hc, h⟩
      rw [← hH b A]
      refine hF.1.2 _ hc _ fun x hx => ?_
      obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.1 hx
      exact face_of_ray hF (hv b v (hA hvA)) hc (h ▸ ray_mem hx)
    · intro h
      exact ⟨_, (hH b A).2 h, rfl⟩

end FANCOUNT
