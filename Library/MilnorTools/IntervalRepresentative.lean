/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.MilnorTools.FacesInOppositeFrame
public import Library.MilnorTools.ProvedCorollaries
public import Library.MilnorTools.OfExtensionAndWalls

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Blocks of faces: membership, the least face, and when two blocks are equal

HAND PROOF. A face of the complex is written `[f, z]` (`pf χ f z`), with `f` a set of labels and `z ∈ W`. `W_f` (`WF cs χ f`) is the pointwise stabiliser of the vectors `λ(a)`, `a ∈ f`. For `D ⊆ C` the block `B(C, uW_D)` is the set of the faces `[f, uv]` with `D ⊆ f ⊆ C` and `v ∈ W_D` (`parkBlock`).
`W_f` contains `1` and is closed under products and inverses, and `W_f' ⊆ W_f` for `f ⊆ f'` (`wfOne`, `wfMul`, `wfInv`, `wfMono`).
(1) `pfLe`: `[f, z] ⊆ [f', z']` if and only if `f ⊆ f'` and `z⁻¹ z' ∈ W_f`. This is the criterion `pf_sub_iff2` with `z` moved to the other side.
(2) `leastFace`: `[D, u]` is in the block, with `v = 1`, and by (1) it is a subset of each face `[f, uv]` of the block, because `u⁻¹ u v = v ∈ W_D`.
(3) `cosetBlock`: the blocks of `u` and `u'` are equal if and only if `u⁻¹ u' ∈ W_D`. If `u⁻¹ u' ∈ W_D`, then `u' v = u (u⁻¹ u' v)`, so each block is contained in the other (`sameBlock`). Conversely let one face `[f, uv] = [f', u'v']` be in both blocks (`meetingBlock`). By (1), `(uv)⁻¹ u'v' ∈ W_f ⊆ W_D`, and
`u⁻¹ u' = v (uv)⁻¹ (u'v') v'⁻¹ ∈ W_D`. So two blocks with a common face are equal.
(4) `actBlock`: the block of `w u` is the image of the block of `u` under `w`, because `[f, w z] = w [f, z]`. `memFull` unfolds the definition of the whole complex: its faces are the `[f, z]` with `f` a face of the fundamental domain and `z ∈ W`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace P1BLK

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- The left action of `w ∈ W` on vertices: `(a, y) ↦ (a, w y)`. -/
noncomputable def actVtx {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (x : FussVtx B) :
    FussVtx B :=
  ⟨x.root, x.colour, CoxeterSystem.geometricRepresentation cs w x.pt⟩

open Classical in
/-- The block `B(C, uG) = {[f, uv] : D ⊆ f ⊆ C, v ∈ G}`, `G = W_D` the pointwise stabiliser of `λ(D)`. -/
noncomputable def parkBlock {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (D C : Finset ((B →₀ ℝ) × ℕ)) (u : W) : Finset (Finset (FussVtx B)) :=
  ((C.powerset.filter fun f => D ⊆ f) ×ˢ P1C53B.WF cs χ D).image fun p => pf χ p.1 (u * p.2)

end P1BLK

namespace HXP1BLKAux

open F1 F16 FUSS P1OF P1BLK P1C53B

open P1T51B (H swapC cpfPos)

open F16.Glue (geometricRepresentation_mul_apply geometricRepresentation_one_apply
  geometricRepresentation_inv_apply_apply geometricRepresentation_apply_inv_apply
  geometricRepresentation_mem_roots geometricForm_geometricRepresentation)

open HXP1T51BAux (halfStep_cluster_iff halfStep_image_subset halfStep_injOn
  first_cluster firstPositiveLift positive_halfStep transported_agreement transported_subset
  restriction_criterion mem_cpfPos_iff)

attribute [local instance] FUSS.FussVtx.linearOrder

section

variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "Λ" => (B →₀ ℝ) × ℕ

local notation "σ" => CoxeterSystem.geometricRepresentation cs

local notation "β" => F16.CoxeterMatrix.geometricForm M

private theorem memWF {f : Finset Λ} {v : W} :
    v ∈ WF cs χ f ↔ ∀ a ∈ f, σ v (lamL χ a) = lamL χ a := by
  classical
  simp only [WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]

private theorem wfOne (f : Finset Λ) : (1 : W) ∈ WF cs χ f :=
  (memWF χ).2 fun a _ => geometricRepresentation_one_apply cs (lamL χ a)

private theorem wfMul {f : Finset Λ} {v w : W}
    (hv : v ∈ WF cs χ f) (hw : w ∈ WF cs χ f) : v * w ∈ WF cs χ f := by
  apply (memWF χ).2
  intro a ha
  rw [geometricRepresentation_mul_apply, (memWF χ).1 hw a ha, (memWF χ).1 hv a ha]

private theorem wfInv {f : Finset Λ} {v : W} (hv : v ∈ WF cs χ f) :
    v⁻¹ ∈ WF cs χ f := by
  apply (memWF χ).2
  intro a ha
  conv_lhs => rw [← (memWF χ).1 hv a ha]
  exact geometricRepresentation_inv_apply_apply cs v _

private theorem wfMono {f f' : Finset Λ} (hf : f ⊆ f') :
    WF cs χ f' ⊆ WF cs χ f :=
  fun _ hw => (memWF χ).2 fun a ha => (memWF χ).1 hw a (hf ha)

private theorem memBlock {D C : Finset Λ} {u : W} {S : Finset (FussVtx B)} :
    S ∈ parkBlock cs χ D C u ↔
      ∃ f v, D ⊆ f ∧ f ⊆ C ∧ v ∈ WF cs χ D ∧ pf χ f (u * v) = S := by
  classical
  simp only [parkBlock, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_filter_any,
    Finset.mem_powerset]
  constructor
  · rintro ⟨⟨f, v⟩, ⟨⟨hf, hD⟩, hv⟩, rfl⟩
    exact ⟨f, v, hD, hf, hv, rfl⟩
  · rintro ⟨f, v, hD, hf, hv, rfl⟩
    exact ⟨(f, v), ⟨⟨hf, hD⟩, hv⟩, rfl⟩

private theorem pfLe {f f' : Finset Λ} {z z' : W} :
    pf χ f z ⊆ pf χ f' z' ↔ f ⊆ f' ∧ z⁻¹ * z' ∈ WF cs χ f := by
  rw [HXP1T51BAux.P1MIN3.pf_sub_iff2, memWF χ]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h a ha
    rw [geometricRepresentation_mul_apply, h a ha, geometricRepresentation_inv_apply_apply]
  · intro h a ha
    have eq := congrArg (σ z) (h a ha)
    rwa [geometricRepresentation_mul_apply, geometricRepresentation_apply_inv_apply] at eq

private theorem leastFace {D C : Finset Λ} (hD : D ⊆ C) (u : W) :
    pf χ D u ∈ parkBlock cs χ D C u ∧
      ∀ S ∈ parkBlock cs χ D C u, pf χ D u ⊆ S := by
  refine ⟨(memBlock χ).2 ⟨D, 1, Finset.Subset.refl _, hD, wfOne χ D, by rw [mul_one]⟩, ?_⟩
  intro S hS
  obtain ⟨f, v, hDf, _, hv, rfl⟩ := (memBlock χ).1 hS
  exact (pfLe χ).2 ⟨hDf, by simpa using hv⟩

private theorem sameBlock {D C : Finset Λ} {u u' : W}
    (h : u⁻¹ * u' ∈ WF cs χ D) : parkBlock cs χ D C u = parkBlock cs χ D C u' := by
  have inc {x y : W} (hxy : x⁻¹ * y ∈ WF cs χ D) :
      parkBlock cs χ D C y ⊆ parkBlock cs χ D C x := by
    intro S hS
    obtain ⟨f, v, hDf, hf, hv, rfl⟩ := (memBlock χ).1 hS
    exact (memBlock χ).2 ⟨f, (x⁻¹ * y) * v, hDf, hf, wfMul χ hxy hv,
      by rw [← mul_assoc x, mul_inv_cancel_left]⟩
  exact Finset.Subset.antisymm (inc (by simpa using wfInv χ h)) (inc h)

private theorem meetingBlock {D C : Finset Λ} {u u' : W} {S : Finset (FussVtx B)}
    (h : S ∈ parkBlock cs χ D C u) (h' : S ∈ parkBlock cs χ D C u') :
    u⁻¹ * u' ∈ WF cs χ D := by
  obtain ⟨f, v, hf, _, hv, rfl⟩ := (memBlock χ).1 h
  obtain ⟨f', v', _, _, hv', he⟩ := (memBlock χ).1 h'
  have hag := wfMono χ hf ((pfLe χ).1 (le_of_eq he.symm)).2
  have heq : v * ((u * v)⁻¹ * (u' * v')) * v'⁻¹ = u⁻¹ * u' := by group
  rw [← heq]
  exact wfMul χ (wfMul χ hv hag) (wfInv χ hv')

private theorem cosetBlock {D C : Finset Λ} (hD : D ⊆ C) (u u' : W) :
    parkBlock cs χ D C u = parkBlock cs χ D C u' ↔ u⁻¹ * u' ∈ WF cs χ D := by
  refine ⟨fun eq => meetingBlock χ (leastFace χ hD u).1 (eq ▸ (leastFace χ hD u).1), sameBlock χ⟩

private theorem actBlock (D C : Finset Λ) (u w : W) :
    parkBlock cs χ D C (w * u) = (parkBlock cs χ D C u).image fun S => S.image (actVtx cs w) := by
  classical
  have move (f : Finset Λ) (z : W) : pf χ f (w * z) = (pf χ f z).image (actVtx cs w) :=
    P1FCP.pf_mul cs χ f w z
  ext S
  rw [memBlock χ, P1FCP.mem_image_any]
  constructor
  · rintro ⟨f, v, hDf, hf, hv, rfl⟩
    exact ⟨pf χ f (u * v), (memBlock χ).2 ⟨f, v, hDf, hf, hv, rfl⟩,
      by rw [← move, mul_assoc]⟩
  · rintro ⟨S', hS', rfl⟩
    obtain ⟨f, v, hDf, hf, hv, rfl⟩ := (memBlock χ).1 hS'
    exact ⟨f, v, hDf, hf, hv, by rw [mul_assoc, move]⟩

variable [DecidableEq B]

omit [DecidableEq B] in
private theorem memFull {m : ℕ} {S : Finset (FussVtx B)} :
    S ∈ cpfL cs χ m ↔ ∃ f z, f ∈ gammaP χ m ∧ pf χ f z = S := by
  classical
  simp only [cpfL, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true]
  exact ⟨fun ⟨⟨f, z⟩, h, eq⟩ => ⟨f, z, h, eq⟩, fun ⟨f, z, h, eq⟩ => ⟨(f, z), h, eq⟩⟩

end

end HXP1BLKAux
