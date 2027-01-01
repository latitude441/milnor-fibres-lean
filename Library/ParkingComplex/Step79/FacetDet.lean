/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step79.Rays
public import Library.ParkingComplex.Step79.Base
public import Library.ParkingComplex.Tool80.Main

@[expose] public section

/-!
# The determinant of the rays of a facet

HAND PROOF. Let `C = {a_i}` and `C' = {a'_j}` be clusters and `r` the sheet of the pair. Take the basis `b` of the vectors `x_(a_i)`, and the basis `b
× b` of `V × V`. The theorem computes the determinant of the `2n` rays of the facet: it is `det(sin(π e_ij/(h+2)) G_ij)`, where `G` gives `a'_j` as a
combination of the `a_i`, taken in the window of the level of `a'_j`, and `e_ij` is the elapsed number of levels. (1) The rays are `(cos θ y, sin θ
y)` with the angle `π/(h+2)` times the level, plus one step on the second copy. By a formula for such determinants, it is `det(sin(β_j - α_i) Y_ij)`,
where `Y` gives the point `r x_(a'_j)` in the basis `x_(a_i)`. (2) The point `r x_(a'_j)` is the label of `a'_j` over `C` (`sheet_label`). (3) The
formula for windows says that `sin(β_j - α_i) Y_ij = sin(π e_ij/(h+2)) G_ij`. The two formulas on determinants and windows are hypotheses.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F79.FacetDet

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY ClusterSpans)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem facet_det (hT77 : HX77) (hT79 : HX79) (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (a a' : B → B →₀ ℝ) (ha : Function.Injective a) (ha' : Function.Injective a')
    (hC : IsCluster χ (Finset.univ.image a)) (hC' : IsCluster χ (Finset.univ.image a')) (r : W)
    (hr : SheetAdj cs χ ω k (Finset.univ.image a) (Finset.univ.image a') r)
    (b : Module.Basis B ℝ (B →₀ ℝ)) (hb : ∀ i, b i = xv χ (a i))
    (G : Matrix B B ℝ) (hG : ∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) :
    (b.prod b).det (Sum.elim (fun i => xiRay χ k ⟨false, ⟨a i, xv χ (a i)⟩⟩)
        (fun j => xiRay χ k ⟨true, ⟨a' j, CoxeterSystem.geometricRepresentation cs r (xv χ (a' j))⟩⟩)) =
      Matrix.det (Matrix.of fun i j =>
        Real.sin (Real.pi * (elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j) := by
  obtain ⟨-, hWF⟩ := hT77
  have hmemC : ∀ i, a i ∈ Finset.univ.image a := fun i => Finset.mem_image_of_mem a (Finset.mem_univ i)
  have hmemC' : ∀ j, a' j ∈ Finset.univ.image a' := fun j => Finset.mem_image_of_mem a' (Finset.mem_univ j)
  have hposC : ∀ i, a i ∈ aPos cs := fun i => HXT80.mem_aPos_of_isCluster hC (hmemC i)
  have hposC' : ∀ j, a' j ∈ aPos cs := fun j => HXT80.mem_aPos_of_isCluster hC' (hmemC' j)
  have hlab : ∀ j, CoxeterSystem.geometricRepresentation cs r (xv χ (a' j)) =
      labelY cs χ (Finset.univ.image a) (levIdx χ (a' j)) (a' j) := fun j =>
    HXT80.sheet_label cs χ ω k (F79.Base.spec cs hM χ) (F79.Base.levEq cs hM χ)
      (F79.Base.mixIff cs hM χ ω hω k hk) (F79.Base.chainFixLow cs hM χ) (F79.Base.chainFixHigh cs hM χ)
      (F79.Base.clusterSpans cs hM χ)
      (Finset.univ.image a) (Finset.univ.image a') hC hC' r hr (a' j) (hmemC' j) (levIdx χ (a' j))
      (F79.Base.spec cs hM χ (hposC' j)).1 (F79.Base.spec cs hM χ (hposC' j)).2
  obtain ⟨Y, hY⟩ : ∃ Y : B → B → ℝ, ∀ j, ∑ i, Y i j • b i =
      CoxeterSystem.geometricRepresentation cs r (xv χ (a' j)) :=
    ⟨fun i j => b.repr (CoxeterSystem.geometricRepresentation cs r (xv χ (a' j))) i, fun j => b.sum_repr _⟩
  have hfam : Sum.elim (fun i => xiRay χ k ⟨false, ⟨a i, xv χ (a i)⟩⟩)
        (fun j => xiRay χ k ⟨true, ⟨a' j, CoxeterSystem.geometricRepresentation cs r (xv χ (a' j))⟩⟩) =
      Sum.elim (fun i => rayOf (xiAngle χ k ⟨false, ⟨a i, xv χ (a i)⟩⟩) (b i))
        (fun j => rayOf (xiAngle χ k ⟨true, ⟨a' j, CoxeterSystem.geometricRepresentation cs r (xv χ (a' j))⟩⟩)
          (∑ i, Y i j • b i)) := by
    funext x
    cases x with
    | inl i =>
      simp only [Sum.elim_inl, hb i]
      exact F79.Rays.xiRay_eq_rayOf χ k _
    | inr j =>
      simp only [Sum.elim_inr, hY j]
      exact F79.Rays.xiRay_eq_rayOf χ k _
  rw [hfam]
  refine (hT79.1 b (fun i => xiAngle χ k ⟨false, ⟨a i, xv χ (a i)⟩⟩)
    (fun j => xiAngle χ k ⟨true, ⟨a' j, CoxeterSystem.geometricRepresentation cs r (xv χ (a' j))⟩⟩) Y).trans ?_
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  have hβα : xiAngle χ k ⟨true, ⟨a' j, CoxeterSystem.geometricRepresentation cs r (xv χ (a' j))⟩⟩ -
      xiAngle χ k ⟨false, ⟨a i, xv χ (a i)⟩⟩ =
      Real.pi * ((levIdx χ (a' j) : ℝ) + 1 - (levIdx χ (a i) : ℝ)) / ((χ.order : ℝ) + 2) := by
    have hβ : xiAngle χ k ⟨true, ⟨a' j, CoxeterSystem.geometricRepresentation cs r (xv χ (a' j))⟩⟩ =
        Real.pi * ((levIdx χ (a' j) : ℝ) + 1) / ((χ.order : ℝ) + 2) :=
      F79.Rays.xiAngle_of_isDecoration cs hM χ k hk true
        ⟨a' j, CoxeterSystem.geometricRepresentation cs r (xv χ (a' j))⟩ (hposC' j)
    have hα : xiAngle χ k ⟨false, ⟨a i, xv χ (a i)⟩⟩ =
        Real.pi * ((levIdx χ (a i) : ℝ) + 0) / ((χ.order : ℝ) + 2) :=
      F79.Rays.xiAngle_of_isDecoration cs hM χ k hk false ⟨a i, xv χ (a i)⟩ (hposC i)
    rw [hβ, hα]
    ring
  rw [hβα]
  have : Nonempty B := ⟨j⟩
  have hinv : ∀ i, Function.invFun a (a i) = i := Function.leftInverse_invFun ha
  have hg : a' j = ∑ x ∈ Finset.univ.image a,
      G (Function.invFun a x) j • winLift χ (levIdx χ (a' j) + 1) x := by
    rw [Finset.sum_image ha.injOn]
    simp only [hinv]
    exact hG j
  have hYC : labelY cs χ (Finset.univ.image a) (levIdx χ (a' j)) (a' j) =
      ∑ x ∈ Finset.univ.image a, Y (Function.invFun a x) j • xv χ x := by
    rw [Finset.sum_image ha.injOn]
    simp only [hinv]
    rw [← hlab j, ← hY j]
    simp only [hb]
  have key := hWF cs χ (F79.Base.spec cs hM χ) (F79.Base.chainFixLow cs hM χ)
    (F79.Base.chainFixHigh cs hM χ) (F79.Base.clusterSpans cs hM χ) (F79.Base.clusterPure cs χ)
    (Finset.univ.image a) hC (a' j) (levIdx χ (a' j))
    (fun x => G (Function.invFun a x) j) hg (fun x => Y (Function.invFun a x) j) hYC (a i) (hmemC i)
  simp only [hinv] at key
  exact key

end U3

end F79.FacetDet
