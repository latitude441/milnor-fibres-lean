/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.FacesInOppositeFrame
import all Library.MilnorTools.IntervalRepresentative
import all Library.MilnorTools.RankFromShelling
import all Library.MilnorTools.TriangularOfRegions
public import Mathlib
public import Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.TriangularOfRegions
public import Library.MilnorTools.RestrictedFlatSetEq
public import Library.MilnorTools.RankFromShelling
public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.MilnorTools.FacesInOppositeFrame
public import Library.MilnorTools.MapMemFacesPush
public import Library.MilnorTools.Tplus
public import Library.MilnorTools.MemCpfPosIffWhole
public import Library.ParkingComplex.Step4.RelChain
public import Library.ParkingComplex.Step1.Basic
public import Library.MilnorTools.BTopEqBot
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.GammaPEqGammaMSwap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The part of the complex in a flat is shellable

HAND PROOF. Let Y be a flat of the reflection arrangement. The file proves that the part of the full complex in Y, and the part of the positive complex in Y, are pure of dimension dim Y − 1 and shellable (`shellingFull`, `shellingPositive`).
(1) Let α_i be orthogonal to all vectors z λ(a), a in T, for a subset T of a cluster C, where z keeps the restriction set. Then z⁻¹α_i is a nonnegative combination of the wall roots g(a) with a in C and not in T, and z makes these wall roots positive. The root α_i is simple. So one z g(a) is a multiple of α_i, and α_i is orthogonal to z λ(b) for all b ≠ a (`standardNormalIsWall`).
(2) Let Z be the standard flat α_i = 0, i in P. By (1) each of these equations removes at most one vertex of the facet. So at least n − |P| = dim Z vertices lie in Z, and by independence there are at most dim Z (`standardFacetCard`).
(3) The shelling of the full complex has a partition into intervals. This partition restricts to the faces in Z, and by (2) the restriction is a shelling.
(4) Each flat is a W-translate of a standard flat, and W acts on the complex, so the result holds for each flat (`flatShellingFromStandard`).
(5) The half step carries positive clusters to clusters for the exchanged colours and carries the vertices to ± the same points (`positive_halfStep`). So the same count holds for the positive complex.
The sentence `FLATINT`, on the homology of the part in a flat with its group action, is only defined here. It is not proved in this file.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P7P38

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

open Classical in
/-- `Σ_Y` of the full complex: the faces of `cpfL` all of whose vertex vectors lie in `Y`. -/
noncomputable def cpfFlatF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) :
    Finset (Finset (FussVtx B)) :=
  (cpfL cs χ m).filter fun S => ∀ v ∈ S, v.pt ∈ Y

open Classical in
/-- `Σ_Y` of the positive complex: the faces of `cpfPos` all of whose vertex vectors lie in `Y`. -/
noncomputable def cpfFlatP (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) :
    Finset (Finset (FussVtx B)) :=
  (P1T51B.cpfPos cs χ m).filter fun S => ∀ v ∈ S, v.pt ∈ Y

/-- The orientation sign `(-1)^(number of inversions of g on s)` of a vertex map `g` on the face `s`. -/
noncomputable def invSign (g : FussVtx B → FussVtx B) (s : Finset (FussVtx B)) : ℤ :=
  (-1) ^ ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)).card

open Classical in
/-- The action of `n ∈ W` on the oriented chains of the face set `K` (degree `k`): coefficient at `t` is the sign times the coefficient at `n⁻¹ t`. -/
noncomputable def actC (cs : CoxeterSystem M W) (n : W) (K : Finset (Finset (FussVtx B))) (k : ℤ) (c : Chains K k) : Chains K k :=
  fun t =>
    if h : t.1.image (P1BLK.actVtx cs n⁻¹) ∈ faces K k then
      invSign (P1BLK.actVtx cs n) (t.1.image (P1BLK.actVtx cs n⁻¹)) * c ⟨t.1.image (P1BLK.actVtx cs n⁻¹), h⟩
    else 0

open Classical in
/-- The action of `n ∈ W` on a block (a set of faces): `n` applied to every vertex of every face. -/
noncomputable def blockAct (cs : CoxeterSystem M W) (n : W) (Bk : Finset (Finset (FussVtx B))) : Finset (Finset (FussVtx B)) :=
  Bk.image fun S => S.image (P1BLK.actVtx cs n)

/-- `det_Y(n)`: the determinant of the geometric representation of `n`, restricted to the stable subspace `Y`. -/
noncomputable def detY (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) (n : W)
    (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) : ℝ :=
  LinearMap.det (A := ℝ) (M := Y) ((CoxeterSystem.geometricRepresentation cs n).restrict hn)

open Classical in
/-- Proposition 3.8 for one complex: the face set `K` of `Σ_Y`, the set `Bl` of blocks with base flat in `Y`, the flat `Y` with `e = finrank Y`. -/
def FLATINT (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) (K : Finset (Finset (FussVtx B)))
    (Bl : Set (Finset (Finset (FussVtx B)))) : Prop :=
  ((∀ k : ℤ, k ≠ (Module.finrank ℝ Y : ℤ) - 1 → Subsingleton (homology K k)) ∧
    Module.Free ℤ (homology K ((Module.finrank ℝ Y : ℤ) - 1)) ∧ Module.Finite ℤ (homology K ((Module.finrank ℝ Y : ℤ) - 1))) ∧
  ∃ Θ : homology K ((Module.finrank ℝ Y : ℤ) - 1) ≃ₗ[ℤ] ↥(Finsupp.supported ℤ ℤ Bl),
    ∀ (n : W) (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) (s : ℤ),
      (s : ℝ) = detY cs Y n hn →
      ∀ (z z' : LinearMap.ker (bd K ((Module.finrank ℝ Y : ℤ) - 1) ((Module.finrank ℝ Y : ℤ) - 1 - 1)))
        (f f' : ↥(Finsupp.supported ℤ ℤ Bl)),
        (z' : Chains K ((Module.finrank ℝ Y : ℤ) - 1)) = actC cs n K ((Module.finrank ℝ Y : ℤ) - 1) (z : Chains K ((Module.finrank ℝ Y : ℤ) - 1)) →
        Θ (Submodule.Quotient.mk z) = f →
        (f' : Finset (Finset (FussVtx B)) →₀ ℤ) = Finsupp.mapDomain (blockAct cs n) (f : Finset (Finset (FussVtx B)) →₀ ℤ) →
        Θ (Submodule.Quotient.mk z') = s • f'

end Defs

end P7P38

attribute [local instance] FUSS.FussVtx.linearOrder

namespace HXP7P38Aux

open F1 F16 F16.Glue F18 FUSS P1OF P1BLC P7P38

attribute [local instance] FUSS.FussVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open private HXP7PFLATAux.standard_coordinates HXP7PFLATAux.standard_rank HXP7PFLATAux.restrict_intervals from Library.MilnorTools.RankFromShelling

open private HXP1BLC2Aux.finrankPF from Library.MilnorTools.TriangularOfRegions

open private listing_exists from Library.MilnorTools.FacesInOppositeFrame

open private HXP1BLKAux.memFull HXP1BLKAux.actBlock from Library.MilnorTools.IntervalRepresentative

private theorem standardNormalIsWall (Q : CoxFactor) (χ : Bicolouring Q.cs)
    (m : ℕ) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) (z : Q.G) (i : Q.B)
    (orth : ∀ a ∈ Tset Q.cs χ m ρ C z,
      CoxeterMatrix.geometricForm Q.M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation Q.cs z (lamL χ a)) = 0) :
    ∃ a ∈ C, ∀ b ∈ C, b ≠ a → CoxeterMatrix.geometricForm Q.M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation Q.cs z (lamL χ b)) = 0 := by
  classical
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let β := CoxeterMatrix.geometricForm Q.M
  let T := Tset Q.cs χ m ρ C z
  let U := C \ T
  let g := wallR Q.cs (lamL χ) C
  have hD : Dset χ m ρ C ⊆ T := by
    intro a ha
    exact (P1FCP.mem_Tset Q.cs χ m ρ C z a).2 (Or.inl ha)
  have hdata := HXP1T51BAux.P1MIN5.minimal_cluster_data Q.irr χ hm hρ hC
    (P1FCP.Tset_sub Q.cs χ m ρ C z) (P1F3R.minimal_of_D χ m ρ hρ C T hC hD)
  have pos (a) (ha : a ∈ U) : HXRF.IsPosRoot Q (σ z (g a)) := by
    have hp := (hdata.2.2.1 a ha).1
    have hr := F16.Glue.geometricRepresentation_mem_roots Q.cs z hp.1
    rcases HXFUSS.sign_root Q hr with h | h
    · exact h
    · exact ((Finset.mem_sdiff.mp ha).2 ((P1FCP.mem_Tset Q.cs χ m ρ C z a).2
        (Or.inr ⟨(Finset.mem_sdiff.mp ha).1, h⟩))).elim
  have expand (r : Q.B →₀ ℝ) (hr : r ∈ PhiP Q.cs χ T) :
      ∃ c : (Q.B →₀ ℝ) × ℕ → ℝ, (∀ a ∈ U, 0 ≤ c a) ∧
        σ z r = ∑ a ∈ U, c a • σ z (g a) := by
    obtain ⟨c, hc, h⟩ := hdata.2.2.2 r hr
    refine ⟨c, hc, ?_⟩
    calc
      σ z r = σ z (∑ a ∈ U, c a • g a) := congrArg (σ z) h
      _ = ∑ a ∈ U, c a • σ z (g a) := by simp only [map_sum, map_smul]
  let r := σ z⁻¹ (simpleRoot i)
  have hre : σ z r = simpleRoot i := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs z _
  have horth (a) (ha : a ∈ T) : β r (lamL χ a) = 0 := by
    rw [← F16.Glue.geometricForm_geometricRepresentation Q.cs z, hre]
    exact orth a ha
  have sum_pos (c : (Q.B →₀ ℝ) × ℕ → ℝ) (hc : ∀ a ∈ U, 0 ≤ c a) (j : Q.B) :
      0 ≤ ∑ a ∈ U, (c a • σ z (g a)) j := by
    refine Finset.sum_nonneg fun a ha => ?_
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (hc a ha) ((pos a ha).2 j)
  have hr := F16.Glue.geometricRepresentation_mem_roots Q.cs z⁻¹ (HXFUSS.simple_pos Q i).1
  have hrp : HXRF.IsPosRoot Q r := by
    rcases HXFUSS.sign_root Q hr with hp | hn
    · exact hp
    · obtain ⟨c, hc, h⟩ := expand (-r) ⟨hn, fun a ha => by
        change β (-r) (lamL χ a) = 0
        rw [map_neg, LinearMap.neg_apply, horth a ha, neg_zero]⟩
      rw [map_neg, hre] at h
      have eq := congrArg (fun a : Q.B →₀ ℝ => a i) h
      simp only [Finsupp.neg_apply, Finsupp.finsetSum_apply] at eq
      have h1 : (simpleRoot i : Q.B →₀ ℝ) i = 1 := by simp [simpleRoot]
      rw [h1] at eq
      linarith [sum_pos c hc i]
  obtain ⟨c, hc, h⟩ := expand r ⟨hrp, horth⟩
  rw [hre] at h
  obtain ⟨a, ha, hca⟩ : ∃ a ∈ U, c a ≠ 0 := by
    by_contra! hn
    apply F16.Glue.root_ne_zero Q.cs (HXFUSS.simple_pos Q i).1
    rw [h]
    exact Finset.sum_eq_zero fun a ha => by rw [hn a ha, zero_smul]
  have hcpos := lt_of_le_of_ne (hc a ha) (Ne.symm hca)
  have support (j : Q.B) (hj : j ≠ i) : σ z (g a) j = 0 := by
    have eq := congrArg (fun x : Q.B →₀ ℝ => x j) h
    simp only [Finsupp.finsetSum_apply] at eq
    have h0 : (simpleRoot i : Q.B →₀ ℝ) j = 0 := by simp [simpleRoot, Ne.symm hj]
    rw [h0] at eq
    have hle := Finset.single_le_sum (f := fun b => (c b • σ z (g b)) j)
      (fun b hb => by
        rw [Finsupp.smul_apply, smul_eq_mul]
        exact mul_nonneg (hc b hb) ((pos b hb).2 j)) ha
    rw [← eq, Finsupp.smul_apply, smul_eq_mul] at hle
    nlinarith [(pos a ha).2 j]
  have ray : σ z (g a) = (σ z (g a) i) • simpleRoot i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [simpleRoot]
    · simp [simpleRoot, Ne.symm hj, support j hj]
  have coord : σ z (g a) i ≠ 0 := fun hz => F16.Glue.root_ne_zero Q.cs (pos a ha).1
    (by rw [ray, hz, zero_smul])
  have haC := (Finset.mem_sdiff.mp ha).1
  refine ⟨a, haC, fun b hb hba => ?_⟩
  have hw := (P1MIN2.l44_proved Q.B Q.G Q.M Q.cs Q.irr χ m hm C hC a haC).2.1 b hb hba
  have hh : β (σ z (g a)) (σ z (lamL χ b)) = 0 :=
    (F16.Glue.geometricForm_geometricRepresentation Q.cs z _ _).trans hw
  rw [ray, map_smul, LinearMap.smul_apply, smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left coord

open Classical in
open Classical in
private theorem filterPf {B W : Type} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : W)
    (f : Finset ((B →₀ ℝ) × ℕ)) (Z : Submodule ℝ (B →₀ ℝ)) :
    (pf χ f z).filter (fun v => v.pt ∈ Z) =
      pf χ (f.filter fun a => CoxeterSystem.geometricRepresentation cs z (lamL χ a) ∈ Z) z := by
  rw [P1FCP.pf_eq, P1FCP.pf_eq, Finset.filter_image]
  rfl

open Classical in
private theorem standardFacetCard (Q : CoxFactor) (χ : Bicolouring Q.cs)
    (m : ℕ) (hm : 1 ≤ m) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) (z : Q.G)
    (Z : Submodule ℝ (Q.B →₀ ℝ)) (P : Finset Q.B)
    (hZ : ∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0)
    (hT : pf χ (Tset Q.cs χ m ρ C z) z ⊆ (pf χ C z).filter (fun a => a.pt ∈ Z)) :
    ((pf χ C z).filter (fun a => a.pt ∈ Z)).card = Module.finrank ℝ Z := by
  classical
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let f := C.filter (fun a => σ z (lamL χ a) ∈ Z)
  have hf : f ⊆ C := Finset.filter_subset _ _
  have reform : (pf χ C z).filter (fun a => a.pt ∈ Z) = pf χ f z := filterPf χ z C Z
  have ctr (i) (hi : i ∈ P) : ∃ a ∈ C, ∀ b ∈ C, b ≠ a →
      CoxeterMatrix.geometricForm Q.M (simpleRoot i) (σ z (lamL χ b)) = 0 := by
    apply standardNormalIsWall Q χ m hm ρ hρ C hC z i
    intro a ha
    have hp : P1FCP.vtxL Q.cs χ z a ∈ pf χ (Tset Q.cs χ m ρ C z) z := by
      rw [P1FCP.pf_eq]
      exact P1FCP.mem_image_any.mpr ⟨a, ha, rfl⟩
    exact (hZ _).1 (Finset.mem_filter.mp (hT hp)).2 i hi
  choose a ha horth using ctr
  have omitted : C \ f ⊆ P.attach.image (fun i => a i.1 i.2) := by
    intro b hb
    obtain ⟨hbC, hbf⟩ := Finset.mem_sdiff.mp hb
    have hz' : σ z (lamL χ b) ∉ Z := fun h => hbf (Finset.mem_filter.mpr ⟨hbC, h⟩)
    rw [hZ] at hz'
    push Not at hz'
    obtain ⟨i, hi, hn⟩ := hz'
    refine Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, ?_⟩
    by_contra he
    exact hn (horth i hi b hbC (Ne.symm he))
  have hrest : (C \ f).card ≤ P.card := (Finset.card_le_card omitted).trans
    (Finset.card_image_le.trans_eq Finset.card_attach)
  have hsplit := Finset.card_sdiff_add_card_eq_card hf
  have hrank := HXP7PFLATAux.standard_rank Q P Z hZ
  have hle : spanPts (pf χ f z) ≤ Z := by
    rw [spanPts, Submodule.span_le]
    intro x hx
    obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.mp (Finset.mem_coe.mp hx)
    rw [← reform] at hv
    exact (Finset.mem_filter.mp hv).2
  have hupper := Submodule.finrank_mono hle
  rw [HXP1BLC2Aux.finrankPF Q.cs χ Q.irr hm (P1FCP.gammaP_sub χ m hC.1 hf) z] at hupper
  rw [reform, P1FCP.pf_card]
  have hCcard := hC.2
  omega

open Classical in
private theorem flatShellingFromStandard (Q : CoxFactor)
    (Y : Submodule ℝ (Q.B →₀ ℝ)) (hY : P2T1.IsFlat Q.cs Y)
    (K : Finset (Finset (FussVtx Q.B)))
    (hact : ∀ w s, s ∈ K → s.image (P1BLK.actVtx Q.cs w) ∈ K)
    (hstandard : ∀ (Z : Submodule ℝ (Q.B →₀ ℝ)) (P : Finset Q.B),
      (∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0) →
      SHL.Shellable (K.filter fun s => ∀ v ∈ s, v.pt ∈ Z) ∧
        dim (K.filter fun s => ∀ v ∈ s, v.pt ∈ Z) = (Module.finrank ℝ Z : ℤ) - 1) :
    SHL.Shellable (K.filter fun s => ∀ v ∈ s, v.pt ∈ Y) ∧
      dim (K.filter fun s => ∀ v ∈ s, v.pt ∈ Y) = (Module.finrank ℝ Y : ℤ) - 1 := by
  classical
  obtain ⟨w, P, hP⟩ := HXP7PFLATAux.standard_coordinates Q Y hY
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let Z := LinearMap.ker (LinearMap.pi fun i : ↥P => CoxeterMatrix.geometricForm Q.M (simpleRoot i.1))
  have hZ (x : Q.B →₀ ℝ) : x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0 := by
    change (LinearMap.pi (fun i : ↥P => CoxeterMatrix.geometricForm Q.M (simpleRoot i.1))) x = 0 ↔ _
    exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.1 i.2⟩
  have frame (x : Q.B →₀ ℝ) : x ∈ Y ↔ σ w x ∈ Z := (hP x).trans (hZ _).symm
  have hmap : Y.map (σ w) = Z := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (frame y).1 hy
    · intro hx
      have h := geometricRepresentation_apply_inv_apply Q.cs w x
      exact ⟨σ w⁻¹ x, (frame _).2 (h.symm ▸ hx), h⟩
  let E := LinearEquiv.ofBijective (σ w)
    ⟨geometricRepresentation_apply_injective Q.cs w, fun x =>
      ⟨σ w⁻¹ x, geometricRepresentation_apply_inv_apply Q.cs w x⟩⟩
  have hrank : Module.finrank ℝ Z = Module.finrank ℝ Y := hmap ▸ E.finrank_map_eq Y
  let e : FussVtx Q.B ≃ FussVtx Q.B :=
    { toFun := P1BLK.actVtx Q.cs w
      invFun := P1BLK.actVtx Q.cs w⁻¹
      left_inv := by rintro ⟨a, i, x⟩; simp [P1BLK.actVtx]
      right_inv := by rintro ⟨a, i, x⟩; simp [P1BLK.actVtx] }
  have move (s : Finset (FussVtx Q.B)) (hs : s ∈ K) : s.map e.toEmbedding ∈ K := by
    rw [Finset.map_eq_image]
    exact hact w s hs
  have back (s : Finset (FussVtx Q.B)) (hs : s ∈ K) : s.map e.symm.toEmbedding ∈ K := by
    rw [Finset.map_eq_image]
    exact hact w⁻¹ s hs
  have hpts (s : Finset (FussVtx Q.B)) :
      (∀ v ∈ s, v.pt ∈ Y) ↔ ∀ v ∈ s.map e.toEmbedding, v.pt ∈ Z := by
    constructor
    · intro h v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      exact (frame _).1 (h u hu)
    · intro h v hv
      exact (frame _).2 (h _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩))
  have heq : (K.filter (fun s => ∀ v ∈ s, v.pt ∈ Y)).image (Finset.map e.toEmbedding) =
      K.filter (fun s => ∀ v ∈ s, v.pt ∈ Z) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨s, ⟨hs, hsY⟩, rfl⟩
      exact ⟨move s hs, (hpts s).1 hsY⟩
    · rintro ⟨ht, htZ⟩
      let s := t.map e.symm.toEmbedding
      have hs : s.map e.toEmbedding = t := by
        ext v
        simp [s, Finset.mem_map_equiv]
      exact ⟨s, ⟨back t ht, (hpts s).2 (hs.symm ▸ htZ)⟩, hs⟩
  obtain ⟨hs, hd⟩ := hstandard Z P hZ
  rw [← heq] at hs hd
  exact ⟨(HXSHCMAux.shellable_map_iff _ _).1 hs,
    (HXSHCMAux.dim_map _ _).symm.trans (by simpa only [hrank] using hd)⟩

set_option maxHeartbeats 1000000 in
private theorem shellingFull (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (Y : Submodule ℝ (Q.B →₀ ℝ)) (hY : P2T1.IsFlat Q.cs Y) :
    SHL.Shellable (cpfFlatF Q.cs χ m Y) ∧
      dim (cpfFlatF Q.cs χ m Y) = (Module.finrank ℝ Y : ℤ) - 1 := by
  classical
  change SHL.Shellable ((cpfL Q.cs χ m).filter _) ∧ dim ((cpfL Q.cs χ m).filter _) = _
  apply flatShellingFromStandard Q Y hY (cpfL Q.cs χ m)
  · intro w s hs
    obtain ⟨f, z, hf, rfl⟩ := (HXP1BLKAux.memFull χ).1 hs
    exact (HXP1BLKAux.memFull χ).2 ⟨f, w * z, hf, P1FCP.pf_mul Q.cs χ f w z⟩
  · intro Z P hZ
    obtain ⟨N, Cs, zs, hlist⟩ := listing_exists Q.cs χ m ρ hρ
    obtain ⟨hint, hcov⟩ := P1MIN6.thm51a_proved Q.B Q.G Q.M Q.cs Q.irr χ m hm ρ hρ N Cs zs hlist
    exact HXP7PFLATAux.restrict_intervals (cpfL Q.cs χ m) (HXP1T51ASAux.cpfL_complex Q.cs χ m)
      (fun a => a.pt ∈ Z) N (fun i => pf χ (Cs i) (zs i))
      (fun i => pf χ (Tset Q.cs χ m ρ (Cs i) (zs i)) (zs i)) _ hcov
      (fun i hi => (hint i hi).2)
      (fun i hi hri => standardFacetCard Q χ m hm ρ hρ (Cs i) (hlist.1 i hi) (zs i) Z P hZ hri)

open P1T51B in
open Classical in
set_option maxHeartbeats 1500000 in
private theorem standardPositiveFacetCard (Q : CoxFactor) (χ : Bicolouring Q.cs)
    (m : ℕ) (hm : 1 ≤ m) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs (swapC χ) m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C)
    (hp : ∀ a ∈ C, a.1 ∈ positiveRoots Q.cs) (w : Q.G)
    (Z : Submodule ℝ (Q.B →₀ ℝ)) (P : Finset Q.B)
    (hZ : ∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0)
    (hT : pf χ (P1T51BT.Tplus Q.cs χ m ρ C w) w ⊆ (pf χ C w).filter (fun a => a.pt ∈ Z)) :
    ((pf χ C w).filter (fun a => a.pt ∈ Z)).card = Module.finrank ℝ Z := by
  classical
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let h := H χ m
  let C' := C.image h
  let z := w * χ.prod false
  let T := Tset Q.cs (swapC χ) m ρ C' z
  let R := P1T51BT.Tplus Q.cs χ m ρ C w
  have hCL := HXP1T51BAux.P1MIN3.cl_sub_labels hC
  have hc' : IsCl (swapC χ) m C' := (HXP1T51BAux.halfStep_cluster_iff χ hm hCL).2 hC
  have hTC : T ⊆ C' := P1FCP.Tset_sub Q.cs _ _ _ _ _
  have cancel (x : Q.B →₀ ℝ) : σ z (σ (χ.prod false) x) = σ w x := by
    rw [← geometricRepresentation_mul_apply]
    simp only [z, σ, mul_assoc, HXP1T51BAux.Half.prod_mul_self, mul_one]
  have points (a) (ha : a ∈ C) : σ z (lamL (swapC χ) (h a)) ∈ Z ↔ σ w (lamL χ a) ∈ Z := by
    rcases HXP1T51BAux.positive_halfStep χ (m := m) (hp a ha) with he | he
    · rw [show h a = H χ m a from rfl, he, cancel]
    · rw [show h a = H χ m a from rfl, he, map_neg, cancel]
      simp
  have rest : pf (swapC χ) T z ⊆ (pf (swapC χ) C' z).filter (fun a => a.pt ∈ Z) := by
    intro v hv
    have hs := (P1FCP.pf_sub_iff (swapC χ) T C' z).2 hTC hv
    rw [P1FCP.pf_eq] at hv
    obtain ⟨b, hb, rfl⟩ := P1FCP.mem_image_any.mp hv
    have hbC : b ∈ C.image h := hTC hb
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hbC
    have har : a ∈ R := by
      simp only [R, P1T51BT.Tplus, Finset.mem_filter]
      exact ⟨ha, by convert hb⟩
    have hav : P1FCP.vtxL Q.cs χ w a ∈ pf χ R w := by
      rw [P1FCP.pf_eq]
      exact P1FCP.mem_image_any.mpr ⟨a, har, rfl⟩
    exact Finset.mem_filter.mpr ⟨hs, (points a ha).2 (Finset.mem_filter.mp (hT hav)).2⟩
  have filt : (C'.filter fun b => σ z (lamL (swapC χ) b) ∈ Z) =
      (C.filter fun a => σ w (lamL χ a) ∈ Z).image h := by
    ext b
    constructor
    · intro hb
      obtain ⟨hbC, hbZ⟩ := Finset.mem_filter.mp hb
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hbC
      exact P1FCP.mem_image_any.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, (points a ha).1 hbZ⟩, rfl⟩
    · intro hb
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hb
      obtain ⟨haC, haZ⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem h haC, (points a haC).2 haZ⟩
  have eqcard : ((pf (swapC χ) C' z).filter (fun a => a.pt ∈ Z)).card =
      ((pf χ C w).filter (fun a => a.pt ∈ Z)).card := by
    rw [filterPf, filterPf, P1FCP.pf_card, P1FCP.pf_card, filt]
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    exact HXP1T51BAux.halfStep_injOn χ hm (hCL (Finset.mem_filter.mp ha).1)
      (hCL (Finset.mem_filter.mp hb).1) he
  rw [← eqcard]
  exact standardFacetCard Q (swapC χ) m hm ρ hρ C' hc' z Z P hZ rest

open P1T51B in
set_option maxHeartbeats 1000000 in
private theorem shellingPositive (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs (swapC χ) m ρ)
    (Y : Submodule ℝ (Q.B →₀ ℝ)) (hY : P2T1.IsFlat Q.cs Y) :
    SHL.Shellable (cpfFlatP Q.cs χ m Y) ∧
      dim (cpfFlatP Q.cs χ m Y) = (Module.finrank ℝ Y : ℤ) - 1 := by
  classical
  change SHL.Shellable ((cpfPos Q.cs χ m).filter _) ∧ dim ((cpfPos Q.cs χ m).filter _) = _
  apply flatShellingFromStandard Q Y hY (cpfPos Q.cs χ m)
  · intro w s hs
    obtain ⟨f, z, hf, hp, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hs
    exact (HXP1T51BAux.mem_cpfPos_iff χ).2 ⟨f, w * z, hf, hp, P1FCP.pf_mul Q.cs χ f w z⟩
  · intro Z P hZ
    obtain ⟨N, Cs, ws, hlist⟩ := HXP1PALLAux.posListExists Q.cs χ m hm ρ hρ
    obtain ⟨hint, hcov⟩ :=
      P1T51BT.unitProof_P1T51BT Q.B Q.G Q.M Q.cs Q.irr χ m hm ρ hρ N Cs ws hlist
    have hcomplex : IsComplex (cpfPos Q.cs χ m) := by
      refine ⟨HXP1PALLAux.empty_mem_cpfPos Q.cs χ m, ?_⟩
      intro s hs t ht
      obtain ⟨f, z, hf, hp, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hs
      obtain ⟨g, hg, rfl⟩ := P1FCP.sub_pf χ f z t ht
      exact (HXP1T51BAux.mem_cpfPos_iff χ).2
        ⟨g, z, P1FCP.gammaP_sub χ m hf hg, fun a ha => hp a (hg ha), rfl⟩
    apply HXP7PFLATAux.restrict_intervals (cpfPos Q.cs χ m) hcomplex (fun a => a.pt ∈ Z) N
      (fun i => pf χ (Cs i) (ws i)) (fun i => pf χ (P1T51BT.Tplus Q.cs χ m ρ (Cs i) (ws i)) (ws i))
      _ hcov
    · intro i hi
      refine ⟨(P1FCP.pf_sub_iff χ _ _ _).2 ?_, (hint i hi).2⟩
      intro a ha
      unfold P1T51BT.Tplus at ha
      exact (P1FCP.mem_filter_any.mp ha).1
    · intro i hi hri
      exact standardPositiveFacetCard Q χ m hm ρ hρ (Cs i) (hlist.1 i hi).1
        (hlist.1 i hi).2 (ws i) Z P hZ hri

end HXP7P38Aux
