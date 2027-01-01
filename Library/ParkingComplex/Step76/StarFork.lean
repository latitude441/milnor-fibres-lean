/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.Basic
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The star of a real chamber in the notation of vertices

HAND PROOF. The theorem `xiRealStar_of_star` changes the form of a statement. One form describes the facets of the star of a real chamber by a pair of
clusters, one on each copy, for a choice of sign at each node. The other form uses three families of vertices: the real vertices, and the two
neighbours at each node. The two forms agree node by node: at a node of one colour the real vertex comes from the first cluster and the vertex with a
sign from the second, at a node of the other colour the roles change (`starFacet_eq`, `image_union_swap`). The choice `+` or `-` at a node is
translated by its colour; the cases of the two truth values are checked.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F76.StarFork

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Helpers

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

/-- Two pairs of families whose images meet node by node (`{P i, Q i} = {R i, S i}`) have the same union of images. -/
private theorem image_union_swap {α ι : Type*} [DecidableEq α] [Fintype ι] (P Q R S : ι → α)
    (h : ∀ i, (P i = R i ∧ Q i = S i) ∨ (P i = S i ∧ Q i = R i)) :
    Finset.univ.image P ∪ Finset.univ.image Q = Finset.univ.image R ∪ Finset.univ.image S := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> rcases h i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨i, h1.symm⟩
    · exact Or.inr ⟨i, h1.symm⟩
    · exact Or.inr ⟨i, h2.symm⟩
    · exact Or.inl ⟨i, h2.symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> rcases h i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨i, h1⟩
    · exact Or.inr ⟨i, h2⟩
    · exact Or.inr ⟨i, h2⟩
    · exact Or.inl ⟨i, h1⟩

/-- `starVtx g e i` depends on `e i` only. -/
private theorem starVtx_congr (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W) {e e' : B → Bool} {i : B}
    (h : e i = e' i) : starVtx cs χ g e i = starVtx cs χ g e' i := by
  unfold starVtx
  rw [h]

/-- `starBase g` is the image of the node vertices `baseVtx g`. -/
private theorem starBase_eq [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W) :
    starBase cs χ g = Finset.univ.image (baseVtx cs χ g) := by
  ext v
  simp only [starBase, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by simp [baseVtx, hi]⟩
    · exact ⟨i, by simp [baseVtx, hi]⟩
  · rintro ⟨i, rfl⟩
    cases h : χ.colour i
    · exact Or.inl ⟨i, h, by simp [baseVtx, h]⟩
    · exact Or.inr ⟨i, h, by simp [baseVtx, h]⟩

/-- `starFacet g e` is `starBase g` (as the image of `baseVtx g`) together with the image of `starVtx g e`. -/
private theorem starFacet_eq [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W)
    (e : B → Bool) :
    starFacet cs χ g e = Finset.univ.image (baseVtx cs χ g) ∪ Finset.univ.image (starVtx cs χ g e) := by
  rw [starFacet, starCluster, starCluster, Finset.image_image, Finset.image_image]
  apply image_union_swap
  intro i
  cases h : χ.colour i
  · exact Or.inl ⟨by simp [baseVtx, h], by simp [starVtx, h]⟩
  · exact Or.inr ⟨by simp [starVtx, h], by simp [baseVtx, h]⟩

/-- The Boolean identity behind the converse clause: `(if (a = c) then c else !c) = a`. -/
private theorem bool_if_decide (a c : Bool) : (if decide (a = c) = true then c else !c) = a := by
  cases a <;> cases c <;> rfl

end Helpers

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xiRealStar_of_star [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hS : XiStar cs χ ω k) (hR : XiStarRays cs χ ω k) :
    XiRealStar cs χ ω k := by
  obtain ⟨hτ, hv, hty⟩ := hR 1
  have himg : ∀ e : B → Bool,
      Finset.univ.image (fun i => if e i then starVtx cs χ 1 χ.colour i
        else starVtx cs χ 1 (fun j => !χ.colour j) i) =
        Finset.univ.image (starVtx cs χ 1 (fun i => if e i then χ.colour i else !χ.colour i)) := by
    intro e
    congr 1
    funext i
    by_cases he : e i = true
    · rw [ite_eq_left he]
      exact starVtx_congr cs χ 1 (by simp [he])
    · rw [ite_eq_right he]
      exact starVtx_congr cs χ 1 (by simp [he])
  unfold XiRealStar
  refine ⟨1, baseVtx cs χ 1, starVtx cs χ 1 χ.colour, starVtx cs χ 1 (fun j => !χ.colour j), hτ, ?_, ?_, ?_, ?_⟩
  ·
    intro i
    have h1 := hv χ.colour i
    have e1 : (if χ.colour i = χ.colour i then Real.sin (Real.pi / ((χ.order : ℝ) + 2))
        else -Real.sin (Real.pi / ((χ.order : ℝ) + 2))) = Real.sin (Real.pi / ((χ.order : ℝ) + 2)) :=
      ite_eq_left rfl
    rw [e1] at h1
    exact h1
  ·
    intro i
    have h1 : OnRay (xiRay χ k (starVtx cs χ 1 (fun j => !χ.colour j) i))
        (Real.cos (Real.pi / ((χ.order : ℝ) + 2)) • CoxeterSystem.geometricRepresentation cs 1 (ω i),
          (if (!χ.colour i) = χ.colour i then Real.sin (Real.pi / ((χ.order : ℝ) + 2))
            else -Real.sin (Real.pi / ((χ.order : ℝ) + 2))) •
              CoxeterSystem.geometricRepresentation cs 1 (ω i)) :=
      hv (fun j => !χ.colour j) i
    have e1 : (if (!χ.colour i) = χ.colour i then Real.sin (Real.pi / ((χ.order : ℝ) + 2))
        else -Real.sin (Real.pi / ((χ.order : ℝ) + 2))) = -Real.sin (Real.pi / ((χ.order : ℝ) + 2)) :=
      ite_eq_right (fun h => (Bool.not_eq_self _).mp h)
    rw [e1, neg_smul] at h1
    exact h1
  ·
    intro e
    have h2 := ((hS 1 (starFacet cs χ 1 (fun i => if e i then χ.colour i else !χ.colour i))).mpr ⟨_, rfl⟩).1
    rw [starFacet_eq] at h2
    rw [himg e]
    exact h2
  ·
    intro F hF hray
    have hsub : starBase cs χ 1 ⊆ F := by
      intro v hv'
      rw [starBase_eq] at hv'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv'
      obtain ⟨u, huF, hur⟩ := hray i
      rw [← hty F hF u huF i hur]
      exact huF
    obtain ⟨e, rfl⟩ := (hS 1 F).mp ⟨hF, hsub⟩
    have he2 : (fun i => if decide (e i = χ.colour i) = true then χ.colour i else !χ.colour i) = e :=
      funext fun i => bool_if_decide (e i) (χ.colour i)
    refine ⟨fun i => decide (e i = χ.colour i), ?_⟩
    rw [starFacet_eq, himg]
    exact congrArg (fun f => Finset.univ.image (baseVtx cs χ 1) ∪ Finset.univ.image (starVtx cs χ 1 f)) he2.symm

end Statements

end F76.StarFork
