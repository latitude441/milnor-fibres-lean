/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step72.Rot

@[expose] public section

/-!
# The reflection `σ_1` is a symmetry of the doubled complex, from the pair lemma

HAND PROOF. The complex `Ξ(W)` has two copies of the vertices of `X`. Its facets are the unions `F₁
∪ F₂` of a facet of `X` in each copy such that each vertex of `F₁` is adjacent to each vertex of
`F₂`; its faces are the subsets. The map `σ_1` is the reflection `S` on the first copy and `S R` on
the second copy.

(1) `S` and `S R` are automorphisms of `X` and involutions on its vertices (`tmap_aut`, `tmap_tmap`;
from the results on these two maps in another file). An automorphism that is an involution sends a
maximal face to a maximal face (`facet_image_tmap`).

(2) `xiSymAt_one`: the hypothesis (the pair lemma) is that `S v` and `S R w` are adjacent when `v`
and `w` are. So `σ_1` sends the facet from `(F₁, F₂)` to the facet from `(S F₁, S R F₂)`, and a
face, as a subset of a facet, to a face. As `σ_1` is an involution on the vertices of `Ξ(W)`, each
face is the image of its own image. So the image of `Ξ(W)` is `Ξ(W)`.

(3) `xiConj` is (2) for all irreducible finite Coxeter groups, bicolourings, fundamental weights and
decorations, with the pair lemma as the hypothesis.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT73

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

def Twist {n : ℕ} (m : ℕ) (y' y : B →₀ ℝ) (k' k : ZMod n) : Prop :=
  (y' = y ∧ k' = k) ∨ (y' = -y ∧ k' = k + (m : ZMod n))

def IsDecoration [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  (∀ i, χ.colour i = false → k (-simpleRoot i) = 0) ∧
    (∀ j, χ.colour j = true → k (simpleRoot j) = 1) ∧
    (∀ a ∈ aPos cs, Twist (χ.order + 2) (Rx χ ⟨a, xv χ a⟩).pt (xv χ a) (k (Rphi χ a)) (k a + 2)) ∧
    ∀ a ∈ aPos cs, Twist (χ.order + 2) (Sx χ ⟨a, xv χ a⟩).pt (xv χ a) (k (Sphi χ a)) (-k a)

end Decoration

structure XiVtx (B : Type) where
  /-- `false` = the copy `X+`, `true` = the copy `X-`. -/
  half : Bool
  /-- The vertex of `CPF(W)`. -/
  vtx : CPFVtx B

@[instance_reducible]
noncomputable def XiVtx.linearOrder (B : Type) : LinearOrder (XiVtx B) :=
  IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] XiVtx.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def absDk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (v w : CPFVtx B) : ℕ :=
  min (k w.root + 1 - k v.root).val (2 * (χ.order + 2) - (k w.root + 1 - k v.root).val)

def mixedAdj [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v w : CPFVtx B) : Prop :=
  ∃ (g : W) (i j : B) (t s : ℝ), 0 < t ∧ 0 < s ∧
    CoxeterSystem.geometricRepresentation cs g v.pt = t • ω i ∧
    CoxeterSystem.geometricRepresentation cs g w.pt =
      s • CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k v w - 2)) (ω j)

open Classical in
noncomputable def xiFacets [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Finset (Finset (XiVtx B)) :=
  ((F1.facets (cpf cs χ) ×ˢ F1.facets (cpf cs χ)).filter
      (fun p => ∀ v ∈ p.1, ∀ w ∈ p.2, mixedAdj cs χ ω k v w)).image
    fun p => p.1.image (XiVtx.mk false) ∪ p.2.image (XiVtx.mk true)

noncomputable def Xi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Finset (Finset (XiVtx B)) :=
  (xiFacets cs χ ω k).biUnion Finset.powerset

noncomputable def xiT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (w : W) (v : XiVtx B) : XiVtx B :=
  ⟨v.half, Tmap χ (if v.half then Refl.SR else Refl.S) w v.vtx⟩

end Xi

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def XiSymAt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) : Prop :=
  (Xi cs χ ω k).image (fun c => c.image (xiT χ w)) = Xi cs χ ω k

end Inputs

def XiConj : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
      IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XiSymAt cs χ ω k 1

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma tmap_one_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) :
    Tmap χ F 1 = Fx χ F := by
  funext v
  have hv : act cs 1 v = v := by cases v; simp only [act, Glue.geometricRepresentation_one_apply]
  simp only [Tmap, hv]

lemma tmap_aut [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (F : Refl) : F18.IsSimpAut (cpf cs χ) (Tmap χ F 1) := by
  rw [tmap_one_eq cs χ F]
  cases F
  · exact (F44.JvS.jvS_amb cs hirr χ).1
  · exact (F44.JvSR.jvSR_amb cs hirr χ (F72.Rot.levelsL1_of cs hirr χ)).1

theorem tmap_tmap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (F : Refl) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : Tmap χ F 1 (Tmap χ F 1 v) = v := by
  rw [tmap_one_eq cs χ F]
  cases F
  · exact (F44.JvS.jvS_amb cs hirr χ).2.2 v hv
  · exact (F44.JvSR.jvSR_amb cs hirr χ (F72.Rot.levelsL1_of cs hirr χ)).2.2 v hv

lemma face_vertices [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ) : s ⊆ verts (cpf cs χ) := by
  intro v hv
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨s, hs, hv⟩, ?_⟩
  exact (F44.Bridge.cpf_isComplex cs χ).2 s hs {v} (Finset.singleton_subset_iff.mpr hv)

lemma image_tmap_twice [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (F : Refl) (s : Finset (CPFVtx B)) (hs : s ⊆ verts (cpf cs χ)) :
    (s.image (Tmap χ F 1)).image (Tmap χ F 1) = s := by
  classical
  calc
    _ = s.image (fun v => v) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro v hv
      exact tmap_tmap cs hirr χ F (hs hv)
    _ = s := by simp

theorem facet_image_tmap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (F : Refl) {s : Finset (CPFVtx B)} (hs : s ∈ F1.facets (cpf cs χ)) :
    s.image (Tmap χ F 1) ∈ F1.facets (cpf cs χ) := by
  classical
  obtain ⟨hs, hmax⟩ := Finset.mem_filter.mp hs
  have hvs := face_vertices cs χ hs
  have hAut := tmap_aut cs hirr χ F
  refine Finset.mem_filter.mpr ⟨(hAut.2 s hvs).mp hs, ?_⟩
  intro u hu hsu
  have hvu := face_vertices cs χ hu
  have he : s = u.image (Tmap χ F 1) := hmax _ ((hAut.2 u hvu).mp hu) (by
    rw [← image_tmap_twice cs hirr χ F s hvs]
    exact Finset.image_subset_image hsu)
  calc
    _ = (u.image (Tmap χ F 1)).image (Tmap χ F 1) := congrArg (Finset.image (Tmap χ F 1)) he
    _ = u := image_tmap_twice cs hirr χ F u hvu

lemma xi_face_vertex [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) {v : XiVtx B} (hv : v ∈ c) :
    v.vtx ∈ verts (cpf cs χ) := by
  classical
  obtain ⟨P, hP, hcP⟩ := Finset.mem_biUnion.mp hc
  have hvP := (Finset.mem_powerset.mp hcP) hv
  obtain ⟨⟨s, t⟩, hst, rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hst).1
  rcases Finset.mem_union.mp hvP with hv | hv
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact face_vertices cs χ (Finset.mem_filter.mp hs).1 hu
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact face_vertices cs χ (Finset.mem_filter.mp ht).1 hu

lemma xiT_twice [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (v : XiVtx B) (hv : v.vtx ∈ verts (cpf cs χ)) :
    xiT χ 1 (xiT χ 1 v) = v := by
  change (⟨v.half, Tmap χ (if v.half then Refl.SR else Refl.S) 1
    (Tmap χ (if v.half then Refl.SR else Refl.S) 1 v.vtx)⟩ : XiVtx B) = v
  rw [tmap_tmap cs hirr χ _ hv]

/-- THE THEOREM AT ONE `(W, χ)`: with the pair lemma H5, `conj = σ_1` is a symmetry of `Ξ(W)`. -/
theorem xiSymAt_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hPAIR : ∀ {v w : CPFVtx B}, v ∈ verts (cpf cs χ) → w ∈ verts (cpf cs χ) → mixedAdj cs χ ω k v w →
      mixedAdj cs χ ω k (Tmap χ Refl.S 1 v) (Tmap χ Refl.SR 1 w)) :
    XiSymAt cs χ ω k 1 := by
  classical
  have hfacet {P : Finset (XiVtx B)} (hP : P ∈ xiFacets cs χ ω k) :
      P.image (xiT χ 1) ∈ xiFacets cs χ ω k := by
    obtain ⟨⟨s, t⟩, hst, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hfac, hadj⟩ := Finset.mem_filter.mp hst
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hfac
    apply Finset.mem_image.mpr
    refine ⟨(s.image (Tmap χ Refl.S 1), t.image (Tmap χ Refl.SR 1)), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨facet_image_tmap cs hirr χ Refl.S hs,
        facet_image_tmap cs hirr χ Refl.SR ht⟩, ?_⟩
      intro v hv w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
      exact hPAIR (face_vertices cs χ (Finset.mem_filter.mp hs).1 ha)
        (face_vertices cs χ (Finset.mem_filter.mp ht).1 hb) (hadj a ha b hb)
    · simp only [Finset.image_union, Finset.image_image, Function.comp_def,
        xiT, Bool.false_eq_true, ite_false, ite_true]
  have hface {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) :
      c.image (xiT χ 1) ∈ Xi cs χ ω k := by
    obtain ⟨P, hP, hcP⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_biUnion.mpr ⟨P.image (xiT χ 1), hfacet hP,
      Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hcP))⟩
  apply Finset.Subset.antisymm
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    exact hface hd
  · intro c hc
    refine Finset.mem_image.mpr ⟨c.image (xiT χ 1), hface hc, ?_⟩
    calc
      _ = c.image (fun v => v) := by
        rw [Finset.image_image]
        apply Finset.image_congr
        intro v hv
        exact xiT_twice cs hirr χ v (xi_face_vertex cs χ ω k hc hv)
      _ = c := by simp

end Theorems

theorem xiConj
    (hPAIR : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
        IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ {v w : CPFVtx B}, v ∈ verts (cpf cs χ) →
          w ∈ verts (cpf cs χ) → mixedAdj cs χ ω k v w →
            mixedAdj cs χ ω k (Tmap χ Refl.S 1 v) (Tmap χ Refl.SR 1 w)) :
    XiConj := by
  intro B W _ _ M _ _ cs hirr χ ω hω k hk
  exact xiSymAt_one cs hirr χ ω k (hPAIR B W M cs hirr χ ω hω k hk)

end HXT73
