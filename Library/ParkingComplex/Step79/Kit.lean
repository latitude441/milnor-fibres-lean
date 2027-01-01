/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step79.Rays
public import Library.ParkingComplex.Step79.SepFun
public import Library.ParkingComplex.Step79.Base
public import Library.ParkingComplex.Step79.Facets
public import Library.ParkingComplex.Step79.FacetDet
public import Library.ParkingComplex.Step76.Main
public import Library.ParkingComplex.Tool60.Main

@[expose] public section

/-!
# Tools for the determinants and the walls of the doubled complex

HAND PROOF. (1) Signs of determinants: two numbers with the signs `o o_1` and `o o_2`, `o ≠ 0`, `o_1 o_2 < 0`, have a negative product; the
determinant of a family changes by a factor under a change of basis and by `det(g)²` under `g × g`. (2) Sets given by a list: independence and the
conditions for a separating functional pass from the list to the set; if a facet `c'` contains `c` without one vertex, it has exactly one new vertex;
replacing one entry of a list keeps it injective. (3) Each facet of the doubled complex is a sheet moved by a group element, with lists of the two
clusters (`exists_sheet_enum`). If a second facet contains all vertices of one half, this half has the same cluster and the same group element on its
labels (`plus_part`, `minus_part`). The vectors `x_a` of a cluster are a basis. (4) `rootDet_ne_zero`: the roots of a cluster have a determinant
different from `0`: apply the hypothesis `OrG` to the cluster with itself; the matrix is the identity and the sines are positive. (5) `sheetDet_sign`:
by `facet_det` and `OrG` the determinant of the rays of a sheet has the sign `o(C) o(C')`, the product of the signs of the determinants of the two
clusters; so it is not `0`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F79.Kit

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY ClusterSpans)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Generic

theorem sign_mul_self_cases (d : ℝ) :
    (SignType.sign d * SignType.sign d = 1 ↔ d ≠ 0) ∧ SignType.sign d * SignType.sign d ≠ -1 := by
  rcases lt_trichotomy d 0 with h | h | h
  · rw [sign_neg h]
    exact ⟨⟨fun _ => h.ne, fun _ => by decide⟩, by decide⟩
  · subst h
    rw [sign_zero]
    exact ⟨⟨fun h0 => absurd h0 (by decide), fun h0 => absurd rfl h0⟩, by decide⟩
  · rw [sign_pos h]
    exact ⟨⟨fun _ => h.ne', fun _ => by decide⟩, by decide⟩

/-- Two determinants whose signs are `o o₁` and `o o₂` with `o ≠ 0` and `o₁ o₂ < 0` have a negative product. -/
theorem mul_neg_of_signs (X Y s s1 s2 : ℝ) (hX : SignType.sign X = SignType.sign s * SignType.sign s1)
    (hY : SignType.sign Y = SignType.sign s * SignType.sign s2) (hs : s ≠ 0) (h12 : s1 * s2 < 0) :
    X * Y < 0 := by
  rw [← sign_mul] at hX hY
  have h : SignType.sign (X * Y) = SignType.sign ((s * s1) * (s * s2)) := by
    rw [sign_mul, sign_mul (s * s1), hX, hY]
  have hpos : 0 < s * s := mul_self_pos.2 hs
  have hneg : (s * s1) * (s * s2) < 0 := by
    have heq : (s * s1) * (s * s2) = (s * s) * (s1 * s2) := by ring
    rw [heq]
    exact mul_neg_of_pos_of_neg hpos h12
  rw [sign_eq_neg_one_iff.2 hneg] at h
  exact sign_eq_neg_one_iff.1 h

/-- A family with nonzero determinant in some basis is linearly independent. -/
theorem linearIndependent_of_det_ne_zero {κ U : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup U] [Module ℝ U]
    (e : Module.Basis κ ℝ U) (f : κ → U) (h : e.det f ≠ 0) : LinearIndependent ℝ f :=
  ((Module.Basis.is_basis_iff_det e).2 (isUnit_iff_ne_zero.2 h)).1

/-- CHANGE OF BASIS for the determinant of a family: `det_e v = det_e e' * det_e' v`. -/
theorem det_change {κ U : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup U] [Module ℝ U]
    (e e' : Module.Basis κ ℝ U) (v : κ → U) : e.det v = e.det e' * e'.det v := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul,
    Module.Basis.toMatrix_mul_toMatrix]

theorem det_mul_neg_map (hT79 : HX79) {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℝ V) (g : V →ₗ[ℝ] V) (hg : LinearMap.det g ≠ 0) (F : ι ⊕ ι → V × V)
    (s : ι ⊕ ι) (w : V × V) (h : (b.prod b).det F * (b.prod b).det (Function.update F s w) < 0) :
    (b.prod b).det (LinearMap.prodMap g g ∘ F) *
      (b.prod b).det (Function.update (LinearMap.prodMap g g ∘ F) s (LinearMap.prodMap g g w)) < 0 := by
  rw [← Function.comp_update, hT79.2.1 b g F, hT79.2.1 b g (Function.update F s w)]
  have hp : 0 < LinearMap.det g ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hg))
  have heq : LinearMap.det g ^ 2 * (b.prod b).det F *
      (LinearMap.det g ^ 2 * (b.prod b).det (Function.update F s w)) =
      (LinearMap.det g ^ 2 * LinearMap.det g ^ 2) * ((b.prod b).det F * (b.prod b).det (Function.update F s w)) := by
    ring
  rw [heq]
  exact mul_neg_of_pos_of_neg (mul_pos hp hp) h

/-- BACK FROM AN ENUMERATION (independence): if `f : κ → X` is injective onto the finset `c`, independence of
`g ∘ f` is independence of `g` on `c`. -/
theorem linearIndependent_of_enum {κ X P : Type} [AddCommGroup P] [Module ℝ P] (f : κ → X)
    (hf : Function.Injective f) (g : X → P) (c : Finset X) (hc : ∀ x, x ∈ c ↔ ∃ s, f s = x)
    (h : LinearIndependent ℝ (g ∘ f)) : LinearIndependent ℝ (fun x : c => g x) := by
  let φ : κ → c := fun s => ⟨f s, (hc (f s)).2 ⟨s, rfl⟩⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun s t hst => hf (congrArg Subtype.val hst), fun x => ?_⟩
    obtain ⟨s, hs⟩ := (hc x).1 x.2
    exact ⟨s, Subtype.ext hs⟩
  exact (linearIndependent_equiv (Equiv.ofBijective φ hφ)).1 h

/-- BACK FROM AN ENUMERATION (separation): the coordinate functional at `s0` of an enumeration of `c` gives
`FanCert.sep`'s three conditions at the vertex `f s0`, when `a'` is the only vertex of `c'` outside `c`. -/
theorem sep_of_enum {κ X P : Type} [DecidableEq X] [AddCommGroup P] [Module ℝ P] (g : X → P) (f : κ → X)
    (c c' : Finset X) (hc : ∀ x, x ∈ c ↔ ∃ s, f s = x) (s0 : κ) (a' : X) (hnew : ∀ x ∈ c', x ∉ c → x = a')
    (ℓ : P →ₗ[ℝ] ℝ) (h1 : ℓ (g (f s0)) = 1) (h0 : ∀ s, s ≠ s0 → ℓ (g (f s)) = 0) (hneg : ℓ (g a') < 0) :
    ℓ (g (f s0)) = 1 ∧ (∀ x ∈ c.erase (f s0), ℓ (g x) = 0) ∧ ∀ x ∈ c', x ∉ c → ℓ (g x) < 0 := by
  refine ⟨h1, fun x hx => ?_, fun x hx hxc => ?_⟩
  · obtain ⟨hne, hxc⟩ := Finset.mem_erase.1 hx
    obtain ⟨s, rfl⟩ := (hc x).1 hxc
    exact h0 s (fun h => hne (congrArg f h))
  · rw [hnew x hx hxc]
    exact hneg

/-- THE RIDGE: a second facet `c' ≠ c` of the same size through the ridge `c - {a}` has exactly one vertex `a'`
outside `c`, and `c' = insert a' (c - {a})`. -/
theorem ridge_new {X : Type} [DecidableEq X] (c c' : Finset X) (hcard : c'.card = c.card) (a : X) (ha : a ∈ c)
    (hne : c' ≠ c) (hsub : c.erase a ⊆ c') :
    ∃ a', a' ∈ c' ∧ a' ∉ c ∧ c' = insert a' (c.erase a) ∧ ∀ x ∈ c', x ∉ c → x = a' := by
  have hpos : 0 < c.card := Finset.card_pos.2 ⟨a, ha⟩
  have hcard1 : (c' \ c.erase a).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem ha, hcard]
    omega
  obtain ⟨a', ha'⟩ := Finset.card_eq_one.1 hcard1
  have hmem : a' ∈ c' \ c.erase a := by
    rw [ha']
    exact Finset.mem_singleton_self a'
  obtain ⟨ha'c', ha'e⟩ := Finset.mem_sdiff.1 hmem
  have hc'eq : c' = insert a' (c.erase a) := by
    conv_lhs => rw [← Finset.sdiff_union_of_subset hsub]
    rw [ha', Finset.insert_eq]
  have ha'a : a' ≠ a := by
    rintro rfl
    exact hne (by rw [hc'eq, Finset.insert_erase ha])
  have ha'c : a' ∉ c := fun h => ha'e (Finset.mem_erase.2 ⟨ha'a, h⟩)
  refine ⟨a', ha'c', ha'c, hc'eq, fun x hx hxc => ?_⟩
  have hx' : x ∈ c' \ c.erase a := Finset.mem_sdiff.2 ⟨hx, fun h => hxc (Finset.mem_of_mem_erase h)⟩
  rw [ha'] at hx'
  exact Finset.mem_singleton.1 hx'

/-- A FLIP IN AN ENUMERATION: replacing the value at `j0` by a new value keeps the map injective. -/
theorem injective_update {ι X : Type} [DecidableEq ι] (e : ι → X) (he : Function.Injective e) (j0 : ι) (v : X)
    (hv : v ∉ Set.range e) : Function.Injective (Function.update e j0 v) := by
  intro i j hij
  by_cases hi : i = j0 <;> by_cases hj : j = j0
  · exact hi.trans hj.symm
  · rw [hi, Function.update_self, Function.update_of_ne hj] at hij
    exact (hv (Set.mem_range.2 ⟨j, hij.symm⟩)).elim
  · rw [hj, Function.update_self, Function.update_of_ne hi] at hij
    exact (hv (Set.mem_range.2 ⟨i, hij⟩)).elim
  · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
    exact he hij

/-- A FLIP IN AN ENUMERATION: the image of `update e j0 v` is `insert v (image e - {e j0})`. -/
theorem image_update {ι X : Type} [Fintype ι] [DecidableEq ι] [DecidableEq X] (e : ι → X)
    (he : Function.Injective e) (j0 : ι) (v : X) :
    Finset.univ.image (Function.update e j0 v) = insert v ((Finset.univ.image e).erase (e j0)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = j0
    · left
      rw [hj, Function.update_self]
    · right
      rw [Function.update_of_ne hj]
      exact ⟨fun h => hj (he h), j, rfl⟩
  · rintro (rfl | ⟨hne, j, rfl⟩)
    · exact ⟨j0, Function.update_self j0 _ e⟩
    · have hj : j ≠ j0 := fun h => hne (congrArg e h)
      exact ⟨j, Function.update_of_ne hj v e⟩

end Generic

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- THE TRANSLATED SHEET `σ(u)((C, 1)+ ∪ (C', r)-)` for enumerations `e`, `e'` of `C`, `C'` by `B`: the X+ vertex
`(e i, σ(u) x_(e i))` at `inl i`, the X- vertex `(e' j, σ(u r) x_(e' j))` at `inr j`. -/
noncomputable def sheetVtx (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u r : W) (e e' : B → B →₀ ℝ)
    (s : B ⊕ B) : XiVtx B :=
  Sum.elim (fun i => (⟨false, ⟨e i, CoxeterSystem.geometricRepresentation cs u (xv χ (e i))⟩⟩ : XiVtx B))
    (fun j => (⟨true, ⟨e' j, CoxeterSystem.geometricRepresentation cs (u * r) (xv χ (e' j))⟩⟩ : XiVtx B)) s

/-- FACET-DET's family: the rays of the base sheet `(C, 1)+ ∪ (C', r)-` (X+ rays first, then X- rays). -/
noncomputable def sheetFam {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (r : W) (e e' : B → B →₀ ℝ) (s : B ⊕ B) : (B →₀ ℝ) × (B →₀ ℝ) :=
  Sum.elim (fun i => xiRay χ k ⟨false, ⟨e i, xv χ (e i)⟩⟩)
    (fun j => xiRay χ k ⟨true, ⟨e' j, CoxeterSystem.geometricRepresentation cs r (xv χ (e' j))⟩⟩) s

theorem sheetVtx_inl (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u r : W) (e e' : B → B →₀ ℝ) (i : B) :
    sheetVtx cs χ u r e e' (Sum.inl i) =
      ⟨false, ⟨e i, CoxeterSystem.geometricRepresentation cs u (xv χ (e i))⟩⟩ := rfl

theorem sheetVtx_inr (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u r : W) (e e' : B → B →₀ ℝ) (j : B) :
    sheetVtx cs χ u r e e' (Sum.inr j) =
      ⟨true, ⟨e' j, CoxeterSystem.geometricRepresentation cs (u * r) (xv χ (e' j))⟩⟩ := rfl

theorem sheetFam_inr {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (r : W) (e e' : B → B →₀ ℝ) (j : B) :
    sheetFam χ k r e e' (Sum.inr j) =
      xiRay χ k ⟨true, ⟨e' j, CoxeterSystem.geometricRepresentation cs r (xv χ (e' j))⟩⟩ := rfl

/-- The vertex map of a translated sheet is injective (the halves differ; each half keeps the root). -/
theorem sheetVtx_injective (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u r : W) (e e' : B → B →₀ ℝ)
    (he : Function.Injective e) (he' : Function.Injective e') : Function.Injective (sheetVtx cs χ u r e e') := by
  rintro (i | j) (i' | j') h
  · have h2 : e i = e i' := congrArg (fun v : XiVtx B => v.vtx.root) h
    exact congrArg Sum.inl (he h2)
  · have h2 : false = true := congrArg XiVtx.half h
    exact absurd h2 (by decide)
  · have h2 : true = false := congrArg XiVtx.half h
    exact absurd h2 (by decide)
  · have h2 : e' j = e' j' := congrArg (fun v : XiVtx B => v.vtx.root) h
    exact congrArg Sum.inr (he' h2)

/-- RAYS (b) ON A SHEET: the rays of the translated sheet are `σ(u) ⊕ σ(u)` of FACET-DET's family. -/
theorem xiRay_sheetVtx (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (u r : W) (e e' : B → B →₀ ℝ) (s : B ⊕ B) :
    xiRay χ k (sheetVtx cs χ u r e e' s) =
      LinearMap.prodMap (CoxeterSystem.geometricRepresentation cs u) (CoxeterSystem.geometricRepresentation cs u)
        (sheetFam χ k r e e' s) := by
  rcases s with i | j
  · exact F79.Rays.xiRay_act cs χ k u false ⟨e i, xv χ (e i)⟩
  · show xiRay χ k ⟨true, ⟨e' j, CoxeterSystem.geometricRepresentation cs (u * r) (xv χ (e' j))⟩⟩ =
      LinearMap.prodMap (CoxeterSystem.geometricRepresentation cs u) (CoxeterSystem.geometricRepresentation cs u)
        (xiRay χ k ⟨true, ⟨e' j, CoxeterSystem.geometricRepresentation cs r (xv χ (e' j))⟩⟩)
    rw [← F79.Rays.xiRay_act cs χ k u true ⟨e' j, CoxeterSystem.geometricRepresentation cs r (xv χ (e' j))⟩,
      map_mul, Module.End.mul_apply]
    rfl

/-- `σ(u)` is invertible: `det σ(u) ≠ 0`. -/
theorem det_rep_ne_zero (cs : CoxeterSystem M W) (u : W) :
    LinearMap.det (CoxeterSystem.geometricRepresentation cs u) ≠ 0 :=
  (((Group.isUnit u).map (CoxeterSystem.geometricRepresentation cs)).map LinearMap.det).ne_zero

/-- Two elements acting alike on the labels of a basis act alike on `V`. -/
theorem rep_eq_of_labels (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : B → B →₀ ℝ)
    (b : Module.Basis B ℝ (B →₀ ℝ)) (hb : ∀ i, b i = xv χ (e i)) (g g' : W)
    (h : ∀ i, CoxeterSystem.geometricRepresentation cs g (xv χ (e i)) =
      CoxeterSystem.geometricRepresentation cs g' (xv χ (e i))) :
    CoxeterSystem.geometricRepresentation cs g = CoxeterSystem.geometricRepresentation cs g' :=
  b.ext fun i => by rw [hb]; exact h i

theorem card_facet (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {c : Finset (XiVtx B)} (hc : c ∈ facets (Xi cs χ ω k)) :
    c.card = 2 * Fintype.card B := by
  rw [F76.facets_xi cs χ ω k] at hc
  exact F76.card_of_mem_xiFacets cs χ ω k c hc

/-- ENUMERATION (`ClusterPure`): a cluster is the image of an injective map `B → V`. -/
theorem exists_enum (cs : CoxeterSystem M W) (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) :
    ∃ e : B → B →₀ ℝ, Function.Injective e ∧ Finset.univ.image e = C := by
  have hcard : Fintype.card B = Fintype.card C := by
    rw [Fintype.card_coe, F79.Base.clusterPure cs χ C hC]
  let eqv : B ≃ C := Fintype.equivOfCardEq hcard
  refine ⟨fun i => (eqv i : B →₀ ℝ), fun i j h => eqv.injective (Subtype.ext h), ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (eqv i).2
  · intro hx
    exact ⟨eqv.symm ⟨x, hx⟩, by simp⟩

/-- EVERY FACET IS A TRANSLATED SHEET WITH ENUMERATIONS (FACETS + `ClusterPure`). -/
theorem exists_sheet_enum (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {c : Finset (XiVtx B)} (hc : c ∈ facets (Xi cs χ ω k)) :
    ∃ (e e' : B → B →₀ ℝ) (u r : W), Function.Injective e ∧ Function.Injective e' ∧
      IsCluster χ (Finset.univ.image e) ∧ IsCluster χ (Finset.univ.image e') ∧
      SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image e') r ∧
      ∀ x, x ∈ c ↔ ∃ s, sheetVtx cs χ u r e e' s = x := by
  obtain ⟨C, C', hC, hC', u, r, hr, rfl⟩ := (F79.Facets.mem_facets_xi_iff cs χ ω k c).1 hc
  obtain ⟨e, he, hCe⟩ := exists_enum cs χ hC
  obtain ⟨e', he', hCe'⟩ := exists_enum cs χ hC'
  subst hCe hCe'
  refine ⟨e, e', u, r, he, he', hC, hC', hr, fun x => ?_⟩
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Sum.exists, sheetVtx, Sum.elim_inl,
    Sum.elim_inr, exists_exists_eq_and]

/-- A WHOLE X+ HALF INSIDE A SECOND SHEET: if every X+ vertex of the sheet `(u, r, e, e')` is a vertex of the sheet
`c'` enumerated by `(u', r', d, d')`, the two X+ clusters are equal and `σ(u')` agrees with `σ(u)` on the labels of `e`. -/
theorem plus_part (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u r u' r' : W) (e e' d d' : B → B →₀ ℝ)
    (he : Function.Injective e) (hd : Function.Injective d) (c' : Finset (XiVtx B))
    (hc' : ∀ x, x ∈ c' ↔ ∃ s, sheetVtx cs χ u' r' d d' s = x)
    (h : ∀ i, sheetVtx cs χ u r e e' (Sum.inl i) ∈ c') :
    Finset.univ.image d = Finset.univ.image e ∧
      ∀ i, CoxeterSystem.geometricRepresentation cs u' (xv χ (e i)) =
        CoxeterSystem.geometricRepresentation cs u (xv χ (e i)) := by
  have key : ∀ i, ∃ i', d i' = e i ∧ CoxeterSystem.geometricRepresentation cs u' (xv χ (e i)) =
      CoxeterSystem.geometricRepresentation cs u (xv χ (e i)) := by
    intro i
    obtain ⟨s, hs⟩ := (hc' _).1 (h i)
    rcases s with i' | j'
    · have h1 : d i' = e i := congrArg (fun v : XiVtx B => v.vtx.root) hs
      have h2 : CoxeterSystem.geometricRepresentation cs u' (xv χ (d i')) =
          CoxeterSystem.geometricRepresentation cs u (xv χ (e i)) := congrArg (fun v : XiVtx B => v.vtx.pt) hs
      rw [h1] at h2
      exact ⟨i', h1, h2⟩
    · have h3 : true = false := congrArg XiVtx.half hs
      exact absurd h3 (by decide)
  have hsub : Finset.univ.image e ⊆ Finset.univ.image d := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨i', hi', -⟩ := key i
    exact Finset.mem_image.2 ⟨i', Finset.mem_univ _, hi'⟩
  have hcard : (Finset.univ.image d).card ≤ (Finset.univ.image e).card := by
    rw [Finset.card_image_of_injective _ hd, Finset.card_image_of_injective _ he]
  refine ⟨(Finset.eq_of_subset_of_card_le hsub hcard).symm, fun i => ?_⟩
  obtain ⟨-, -, h2⟩ := key i
  exact h2

/-- A WHOLE X- HALF INSIDE A SECOND SHEET: if every X- vertex of the sheet `(u, r, e, e')` is a vertex of the sheet
`c'` enumerated by `(u', r', d, d')`, the two X- clusters are equal and `σ(u' r')` agrees with `σ(u r)` on the labels
of `e'`. -/
theorem minus_part (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u r u' r' : W) (e e' d d' : B → B →₀ ℝ)
    (he' : Function.Injective e') (hd' : Function.Injective d') (c' : Finset (XiVtx B))
    (hc' : ∀ x, x ∈ c' ↔ ∃ s, sheetVtx cs χ u' r' d d' s = x)
    (h : ∀ j, sheetVtx cs χ u r e e' (Sum.inr j) ∈ c') :
    Finset.univ.image d' = Finset.univ.image e' ∧
      ∀ j, CoxeterSystem.geometricRepresentation cs (u' * r') (xv χ (e' j)) =
        CoxeterSystem.geometricRepresentation cs (u * r) (xv χ (e' j)) := by
  have key : ∀ j, ∃ j', d' j' = e' j ∧ CoxeterSystem.geometricRepresentation cs (u' * r') (xv χ (e' j)) =
      CoxeterSystem.geometricRepresentation cs (u * r) (xv χ (e' j)) := by
    intro j
    obtain ⟨s, hs⟩ := (hc' _).1 (h j)
    rcases s with i' | j'
    · have h3 : false = true := congrArg XiVtx.half hs
      exact absurd h3 (by decide)
    · have h1 : d' j' = e' j := congrArg (fun v : XiVtx B => v.vtx.root) hs
      have h2 : CoxeterSystem.geometricRepresentation cs (u' * r') (xv χ (d' j')) =
          CoxeterSystem.geometricRepresentation cs (u * r) (xv χ (e' j)) :=
        congrArg (fun v : XiVtx B => v.vtx.pt) hs
      rw [h1] at h2
      exact ⟨j', h1, h2⟩
  have hsub : Finset.univ.image e' ⊆ Finset.univ.image d' := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j', hj', -⟩ := key j
    exact Finset.mem_image.2 ⟨j', Finset.mem_univ _, hj'⟩
  have hcard : (Finset.univ.image d').card ≤ (Finset.univ.image e').card := by
    rw [Finset.card_image_of_injective _ hd', Finset.card_image_of_injective _ he']
  refine ⟨(Finset.eq_of_subset_of_card_le hsub hcard).symm, fun j => ?_⟩
  obtain ⟨-, -, h2⟩ := key j
  exact h2

/-- THE LABEL BASIS `x_C` (`ClusterSpans` and `n` labels in dimension `n`). -/
theorem exists_labelBasis (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (e : B → B →₀ ℝ) (hC : IsCluster χ (Finset.univ.image e)) :
    ∃ b : Module.Basis B ℝ (B →₀ ℝ), ∀ i, b i = xv χ (e i) := by
  have hspan : Submodule.span ℝ (Set.range (fun i => xv χ (e i))) = ⊤ := by
    have h := F79.Base.clusterSpans cs hM χ _ hC
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp] at h
    exact h
  have hli : LinearIndependent ℝ (fun i => xv χ (e i)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by rw [Module.finrank_finsupp_self])
  exact ⟨Module.Basis.mk hli hspan.ge, fun i => Module.Basis.mk_apply hli hspan.ge i⟩

theorem exists_window (hT77 : HX77) (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (e e' : B → B →₀ ℝ) (he : Function.Injective e) (hC : IsCluster χ (Finset.univ.image e)) :
    ∃ G : Matrix B B ℝ, ∀ j, e' j = ∑ i, G i j • winLift χ (levIdx χ (e' j) + 1) (e i) := by
  have hg : ∀ j, ∃ g : (B →₀ ℝ) → ℝ,
      e' j = ∑ x ∈ Finset.univ.image e, g x • winLift χ (levIdx χ (e' j) + 1) x :=
    fun j => hT77.1 cs χ (F79.Base.spec cs hM χ) (F79.Base.chainFixLow cs hM χ) (F79.Base.chainFixHigh cs hM χ)
      (F79.Base.clusterSpans cs hM χ) (F79.Base.clusterPure cs χ) (Finset.univ.image e) hC
      (levIdx χ (e' j) + 1) (e' j)
  choose g hg using hg
  refine ⟨fun i j => g j (e i), fun j => ?_⟩
  have h := hg j
  rw [Finset.sum_image he.injOn] at h
  exact h

theorem rootDet_ne_zero (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hO : OrG cs χ) (a : B → B →₀ ℝ)
    (ha : Function.Injective a) (hC : IsCluster χ (Finset.univ.image a)) :
    (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a ≠ 0 := by
  have hdiag : ∀ j, a j = ∑ i, (1 : Matrix B B ℝ) i j • winLift χ (levIdx χ (a j) + 1) (a i) := by
    intro j
    rw [Finset.sum_eq_single j]
    · rw [Matrix.one_apply_eq, one_smul]
      simp only [winLift, Nat.le_add_right, ↓reduceIte]
    · intro i _ hij
      rw [Matrix.one_apply_ne hij, zero_smul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have he1 : ∀ x : B →₀ ℝ, elapsed χ (levIdx χ x + 1) x = 1 := by
    intro x
    simp only [elapsed, Nat.le_add_right, ↓reduceIte]
    omega
  have hsd : (Matrix.of fun i j =>
        Real.sin (Real.pi * (elapsed χ (levIdx χ (a j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) *
          (1 : Matrix B B ℝ) i j) =
      Matrix.diagonal (fun _ => Real.sin (Real.pi / ((χ.order : ℝ) + 2))) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, he1]
    · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  have hsin : 0 < Real.sin (Real.pi / ((χ.order : ℝ) + 2)) := by
    have h0 : (0 : ℝ) ≤ (χ.order : ℝ) := Nat.cast_nonneg _
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos Real.pi_pos (by linarith)
    · exact div_lt_self Real.pi_pos (by linarith)
  have h := hO a a ha ha hC hC 1 hdiag
  rw [hsd, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, sign_pos (pow_pos hsin _)] at h
  exact (sign_mul_self_cases _).1.1 h.symm

/-- THE SIGN OF A SHEET DETERMINANT (FACET-DET + `OrG`): in the label basis of `C`, `sign det = o(C) o(C')`. -/
theorem sheetDet_sign (hT77 : HX77) (hT79 : HX79) (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hORG : OrG cs χ)
    (e e' : B → B →₀ ℝ) (he : Function.Injective e) (he' : Function.Injective e')
    (hC : IsCluster χ (Finset.univ.image e)) (hC' : IsCluster χ (Finset.univ.image e')) (r : W)
    (hr : SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image e') r)
    (b : Module.Basis B ℝ (B →₀ ℝ)) (hb : ∀ i, b i = xv χ (e i)) :
    SignType.sign ((b.prod b).det (sheetFam χ k r e e')) =
      SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det e) *
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det e') := by
  obtain ⟨G, hG⟩ := exists_window hT77 cs hM χ e e' he hC
  rw [show (b.prod b).det (sheetFam χ k r e e') = _ from
    F79.FacetDet.facet_det hT77 hT79 cs hM χ ω hω k hk e e' he he' hC hC' r hr b hb G hG]
  exact hORG e e' he he' hC hC' G hG

/-- A SHEET DETERMINANT IS NONZERO (`sheetDet_sign`, `rootDet_ne_zero`). -/
theorem sheetDet_ne_zero (hT77 : HX77) (hT79 : HX79) (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hORG : OrG cs χ)
    (e e' : B → B →₀ ℝ) (he : Function.Injective e) (he' : Function.Injective e')
    (hC : IsCluster χ (Finset.univ.image e)) (hC' : IsCluster χ (Finset.univ.image e')) (r : W)
    (hr : SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image e') r)
    (b : Module.Basis B ℝ (B →₀ ℝ)) (hb : ∀ i, b i = xv χ (e i)) :
    (b.prod b).det (sheetFam χ k r e e') ≠ 0 := by
  intro h0
  have hs := sheetDet_sign hT77 hT79 cs hM χ ω hω k hk hORG e e' he he' hC hC' r hr b hb
  rw [h0, sign_zero, ← sign_mul] at hs
  exact mul_ne_zero (rootDet_ne_zero cs χ hORG e he hC) (rootDet_ne_zero cs χ hORG e' he' hC')
    (sign_eq_zero_iff.1 hs.symm)

end U3

end F79.Kit
