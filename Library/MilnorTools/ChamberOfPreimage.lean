/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BasicPair
public import Library.MilnorTools.RelVanishIffInclusion
public import Library.MilnorTools.FaceOfCone
public import Library.MilnorTools.ExistsAvoidingCover
public import Library.MilnorTools.TranslateIntoRelInt
public import Library.MilnorTools.NumberByKey
public import Library.MilnorTools.RealIffPartner
public import Library.MilnorTools.SegmentRelIntFace
public import Library.MilnorTools.SupportAddIff

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Relative shellability of a core block from two named hypotheses

HAND PROOF. The theorem `unitProof_TMAIN` states `THEOREMT`: at every factor `Q` with the hypotheses
`STARAt` and `DIMCHAt`, every core block `z ≠ 1` with a new face is relatively shellable in the
dimension `dim K`. `STARAt` states that a connected component of the new points over a chart has a
point on all walls of the chart that the component meets. `DIMCHAt` states that a chart that
contains a relative interior point of a new cell has `dim K + 1` rays. The other premises of the
theorem are named statements that other files supply; the premise on the order of the chambers
(`TORD.ORD`) is deduced there from a cited order function.

(1) Chambers and charts. Let `q` and `g0` be the vector and the group element of the block, and `E =
Fix(-g0)`. A chamber of `E` with an element `h` that carries it into the domain `D_q` has a chart:
the coordinates are along the rays whose images are in the cone `C_0` (`Chart`). If a point of `E`
has its image under `h⁻¹` in `D_q`, then it is in the chamber, because no root changes its sign on
`D_q` (`chamber_of_preimage`).

(2) Cells. Each face `σ` of the block is realised at some `h` (`realise`) and has a point, the sum
of its vertex vectors. If the point is in a chamber, then `σ` is realised in the chart of this
chamber (`rep_in_chamber`). There it is a simplicial cone with a relative interior point, and
inclusion of faces is inclusion of cones (`enc_cell`, `center_spec`, `enc_subset_iff`).

(3) Pieces. Fix a regular base vector `b0` of `E`. For a new face `σ` let `D` be the chamber next to
its point on the side of `b0` (`nearest`). The pieces are the pairs of a chamber `D` and a connected
component of the new points over its chart (`key`). A wall of `D` is a descent wall if it separates
`D` from `b0` (`Bad`). `D` is the nearest chamber for a face in its chart if and only if the face is
on no descent wall (`no_descent_iff`), and all descent walls of a piece are walls of its chart
(`active`).

(4) One piece (`Data`). By `STARAt` the component has a point `p0` on all chart walls that it meets.
A small change of `p0` gives a base point `p` in general position. A convex function that is linear
on each cell orders the maximal cells by the values at `p` of their linear parts. By `DIMCHAt` the
maximal cells have the dimension `dim K`.

(5) Attachment. A piece owns the new faces of its component that are on no descent wall (`Own`). For
each owned face `σ` there is exactly one maximal cell `τ ⊇ σ` such that all coordinates of `p` at
the vertices of `τ` outside `σ` are negative (`unique_attachment`). So the faces that `τ` gets are
an interval of faces with the top `τ` (`interval`).

(6) The shelling (`shell`). Every new face is owned by the piece of its nearest chamber (`cover`).
If an owned face of the piece `i` is in a maximal cell of the piece `j`, then `j = i` or the rank of
`j` is larger, by the order of the chambers by their distance from `b0`; if the chambers are the
same, the components are the same (`far`). In one piece a face that is attached to `τ` is in no
maximal cell that comes before `τ`, by the convex function. These are the conditions of the assembly
theorem for relative shellings, which gives the result.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace TMAIN

open F1 F16 F18 HXRF THMT

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `r` is the family of the CHART RAYS of the chamber of a regular vector `d` of `E = Fix(-g0)`, and `h⁻¹` carries this chamber into `D_q`: the rays `ρ` of the chamber with
`h⁻¹ ρ` in `C_0`, each once. The cone of `r` is the largest chart cone `C(D)` inside the chamber. -/
def IsTop (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 h : Q.G) {n : ℕ} (r : Fin n → (Q.B →₀ ℝ)) : Prop :=
  grp Q h q = q ∧ Function.Injective r ∧ ∃ (d : Q.B →₀ ℝ) (k : ℕ) (ρ : Fin k → (Q.B →₀ ℝ)), CHT.RegE Q q g0 d ∧ CHT.IsRays Q q g0 d k ρ ∧
    (∀ x ∈ CHT.ChE Q q g0 d, grp Q h⁻¹ x ∈ RSD.Dq Q F q) ∧ Set.range r = {x | ∃ i, x = ρ i ∧ grp Q h⁻¹ (ρ i) ∈ FRC.C0v Q F}

/-- **STAR** at `Q` (a named hypothesis): at every CORE block `z ≠ 1` with a new face of an untwisted mixed member in normal form, over every chart `C(D)`: a connected component of the new
points of `K_A` whose faces are realised has a point on all the walls of the chart that the component meets. -/
def STARAt (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → z ≠ 1 → NewFace Q F u 1 L tb b →
      ∀ (h : Q.G) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)), IsTop Q F (qv Q L z) (vpr Q u z) h r →
        ∀ s0 : Fin n → ℝ, ptc Q h r s0 ∈ REA.NewIn Q F (qv Q L z) (KA Q h r) →
          (∃ T, FRC.Cell Q F T (grp Q h⁻¹ (comb Q r s0)) ∧ FRC.RealAt Q F (h⁻¹ * vpr Q u z * h) T) →
            ∃ p : Fin n → ℝ, ptc Q h r p ∈ connectedComponentIn (REA.NewIn Q F (qv Q L z) (KA Q h r)) (ptc Q h r s0) ∧
              ∀ i, (∃ s : Fin n → ℝ, s i = 0 ∧ ptc Q h r s ∈ connectedComponentIn (REA.NewIn Q F (qv Q L z) (KA Q h r)) (ptc Q h r s0)) → p i = 0

/-- **DIM-CH** at `Q` (a named hypothesis): at every such block, if a chart `C(D)` contains a relative interior point of a new cell realised at `h`, then it has exactly `dim K + 1` rays. -/
def DIMCHAt (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → Mixed Q u 1 →
    ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → z ≠ 1 → NewFace Q F u 1 L tb b →
      ∀ (h : Q.G) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)), IsTop Q F (qv Q L z) (vpr Q u z) h r →
        ∀ T, RealCell Q F (qv Q L z) (vpr Q u z) h T → REA.NewT Q (qv Q L z) T →
          ∀ k : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < k a) → ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → ∑ a ∈ T, k a • grp Q h (Mv Q F a) = comb Q r s →
            (n : ℤ) = dim (piece Q (some F) u 1) + 1

/-- The conclusion: at every factor with STAR and DIM-CH every non-first CORE block with a new face is relatively shellable in dimension `dim K` (Theorem T). -/
def THEOREMT : Prop := ∀ Q : CoxFactor, STARAt Q → DIMCHAt Q → RELSH.ShellAt Q

def UNIT_TMAIN : Prop :=
  RSD.RSD_2 → FRC.FRC_A → FRC.FRC_B → FRC.FRC_C → REA.REA_A → REA.REA_B → REA.REA_C → CHT.CHT_B → CHT.CHT_C → CHT.CHT_D → CHT.CHT_E →
  BASEPT.UNIT_BASEPT.{0} → TKINK.UNIT_TKINK.{0} → TASM.UNIT_TASM.{0, 0} → TLIFT.LIFT → TPIECE.PIECE → TORD.ORD → THEOREMT

end TMAIN

namespace HXTMAINAux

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

theorem nonemptyNq (lift : TLIFT.LIFT) (Q : CoxFactor) (F : F16.Refl) (u : Q.G)
    (L : Finset Q.B) (nf : IsNF Q L u 1) (tb : Q.G → ℕ) (ord : IsBlockOrder Q L tb)
    (b z : Q.G) (hm : IsBlockMin Q L b z) (hc : IsCoreBlock Q F u 1 L b z)
    (hz : z ≠ 1) (hn : NewFace Q F u 1 L tb b) : (HXU06.Nq Q (qv Q L z)).Nonempty := by
  classical
  have he := (HXU06.U06oAux.oldComplex Q F u L tb b z ord hm hz).1
  have old := (lift Q F u L nf tb ord b z hm hc hn).2.2.2.2.2
  have hn' := (old ∅ (blockComplex Q F u L b).1).mp he
  exact of_not_not (fun h => hn' (fun g hg => (h ⟨g, hg⟩).elim))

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

theorem top : TMAIN.IsTop Q F q g0 C.h C.r := by
  refine ⟨C.fixes, C.independent.injective, C.d, C.k, C.ρ, C.reg, C.rays, C.maps, ?_⟩
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨C.idx j, rfl, (C.idx_range _).1 ⟨j, rfl⟩⟩
  · rintro ⟨i, rfl, hi⟩
    obtain ⟨j, rfl⟩ := (C.idx_range i).2 hi
    exact ⟨j, rfl⟩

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
  mixed : Mixed Q u 1
  tb : Q.G → ℕ
  ord : IsBlockOrder Q L tb
  b : Q.G
  z : Q.G
  hm : IsBlockMin Q L b z
  core : IsCoreBlock Q F u 1 L b z
  ne : z ≠ 1
  newFace : NewFace Q F u 1 L tb b

namespace Block

variable {Q : CoxFactor} (B : Block Q)

local notation "V" => (Q.B →₀ ℝ)

local notation "AType" => (AtomOf (CPFVtx Q.B))

noncomputable abbrev U := Ublk Q B.F B.u 1 B.L B.b

noncomputable abbrev O := Oblk Q B.F B.u 1 B.L B.tb B.b

noncomputable abbrev q := qv Q B.L B.z

abbrev g0 := vpr Q B.u B.z

noncomputable abbrev dimK := dim (piece Q (some B.F) B.u 1)

abbrev Ch := Chart Q B.F B.q B.g0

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

theorem oc : IsComplex B.O := HXU06.U06oAux.oldComplex Q B.F B.u B.L B.tb B.b B.z B.ord B.hm B.ne

theorem new_iff (lift : TLIFT.LIFT) {σ : Finset AType} (hσ : σ ∈ B.U) :
    REA.NewT Q B.q (labels Q σ) ↔ σ ∉ B.O := by
  have iff := (lift Q B.F B.u B.L B.nf B.tb B.ord B.b B.z B.hm B.core B.newFace).2.2.2.2.2 σ hσ
  exact ⟨fun hn ho => iff.mp ho hn, fun hn => of_not_not fun h => hn (iff.mpr h)⟩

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
  pc : TPIECE.PIECE
  ord : TORD.ORD
  star : TMAIN.STARAt Q
  dimch : TMAIN.DIMCHAt Q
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

noncomputable def comp (_P : Parts B) (C : B.Ch) (σ : Finset AType) : Set (Q.B → ℝ) :=
  connectedComponentIn (REA.NewIn Q B.F B.q (KA Q C.h C.r)) (ptc Q C.h C.r (B.center C σ))

noncomputable def key (σ : New B) : Chamber B × Set (Q.B → ℝ) :=
  ⟨P.nearest σ, P.comp (P.chart (P.nearest σ)) σ⟩

noncomputable abbrev Idx := Set.range P.key

instance finiteNew : Finite (New B) := by
  classical
  exact Finite.of_injective (fun s : New B => (⟨s.val, s.property.1⟩ : B.U))
    (fun a b eq => Subtype.ext (congrArg (fun x : B.U => x.val) eq))

noncomputable abbrev seed (i : P.Idx) : New B := i.property.choose

theorem seed_key (i : P.Idx) : P.key (P.seed i) = i.val := i.property.choose_spec

noncomputable abbrev chamber (i : P.Idx) := P.chart i.val.1

theorem seed_D (i : P.Idx) : P.nearest (P.seed i) = i.val.1 := congrArg Prod.fst (P.seed_key i)

theorem seed_R (i : P.Idx) : B.Rep (P.chamber i).h (P.seed i) := by
  rw [chamber, ← P.seed_D i]
  exact P.seed_rep _

theorem seed_component (i : P.Idx) : P.comp (P.chamber i) (P.seed i) = i.val.2 := by
  have h := congrArg Prod.snd (P.seed_key i)
  change P.comp (P.chart (P.nearest (P.seed i))) (P.seed i) = i.val.2 at h
  rwa [P.seed_D] at h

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
  Ls : Finset ((Fin (P.chamber i).n → ℝ) →ₗ[ℝ] ℝ)
  p : Fin (P.chamber i).n → ℝ
  g : (Fin (P.chamber i).n → ℝ) → ℝ
  gF : Finset (Fin (P.chamber i).n → ℝ) → ((Fin (P.chamber i).n → ℝ) →ₗ[ℝ] ℝ)
  setting : BASEPT.Setting (B.cells (P.chamber i)) (walls _) ((P.chamber i).ds P.b0) Ls
  basePt : BASEPT.IsBase (B.cells (P.chamber i)) (walls _) ((P.chamber i).ds P.b0) Ls p
  kinked : BASEPT.IsKinked (B.cells (P.chamber i)) (walls _) Ls g gF
  cell_new : ∀ {σ}, B.Rep (P.chamber i).h σ →
    BASEPT.CellX (B.cells (P.chamber i)) (walls _) Ls (B.enc (P.chamber i) σ) → REA.NewT Q B.q (labels Q σ)
  down_new : ∀ {τ σ}, BASEPT.CellX (B.cells (P.chamber i)) (walls _) Ls (B.enc (P.chamber i) τ) →
    σ ⊆ τ → B.Rep (P.chamber i).h σ → REA.NewT Q B.q (labels Q σ) →
    BASEPT.CellX (B.cells (P.chamber i)) (walls _) Ls (B.enc (P.chamber i) σ)
  component : BASEPT.Xset (walls _) Ls = {s | (∀ j, 0 ≤ s j) ∧ ptc Q (P.chamber i).h (P.chamber i).r s ∈ i.val.2}
  dimension : ((P.chamber i).n : ℤ) = B.dimK + 1

noncomputable def data (i : P.Idx) : P.Data i := by
  classical
  let C := P.chamber i
  let σ := P.seed i
  let s := B.center C σ
  have hr : B.Rep C.h σ := P.seed_R i
  have hs := (B.center_spec P.rs P.fa P.cc P.lift hr).1
  have hc := C.isChart P.rs P.fa P.cc (B.qj P.lift) (B.ell P.lift)
  have spec := B.cells_spec P.rs P.fa P.cc P.lift C
  have newT := (B.new_iff P.lift σ.property.1).2 σ.property.2
  have nq := nonemptyNq P.lift Q B.F B.u B.L B.nf B.tb B.ord B.b B.z B.hm B.core B.ne B.newFace
  let ex := P.pc Q B.F B.q B.g0 C.h C.n C.r hc nq (B.cells C) spec _ _ (P.encoded hr) newT
  let Ls := ex.choose
  have H := ex.choose_spec
  have setting : BASEPT.Setting (B.cells C) (walls _) (C.ds P.b0) Ls := H.1 _ (C.ds_sub _)
  have eq := H.2.2.2.2 _ hs
  have hcomp : s ∈ BASEPT.Xset (walls _) Ls := H.2.1.2 hs
  rw [eq] at hcomp
  have hpt := hcomp.2
  have memNew := connectedComponentIn_subset _ _ hpt
  have geom : grp Q C.h⁻¹ (comb Q C.r s) = ∑ a ∈ labels Q σ, Mv Q B.F a := by
    rw [P.center_eq hr, B.point_eq hr, act_cancel]
  have fcell : FRC.Cell Q B.F (labels Q σ) (grp Q C.h⁻¹ (comb Q C.r s)) := by
    rw [geom]
    simpa using ((P.fa Q B.F).2 _ hr.1.2.1 (fun _ => 1) (by simp)).2
  have star := P.star B.F B.u B.L B.nf B.mixed B.tb B.ord B.b B.z B.hm B.core B.ne B.newFace
    C.h C.n C.r C.top s memNew ⟨_, fcell, hr.1.2.2⟩
  let p0 := star.choose
  have p0comp := star.choose_spec.1
  have nn : ∀ j, 0 ≤ p0 j := by
    have hnew : ptc Q C.h C.r p0 ∈ REA.NewIn Q B.F B.q (KA Q C.h C.r) := connectedComponentIn_subset _ _ p0comp
    obtain ⟨t, ht, he⟩ := hnew.1
    have e : grp Q C.h⁻¹ (comb Q C.r p0) = grp Q C.h⁻¹ (comb Q C.r t) :=
      Finsupp.ext (fun a => congrFun he a)
    have e' := (U09pAux.grp_inj Q C.h⁻¹) e
    exact (B.comb_injective C e').symm ▸ ht
  have p0x : p0 ∈ BASEPT.Xset (walls _) Ls := by rw [eq]; exact ⟨nn, p0comp⟩
  have pm : ∀ w ∈ walls C.n, BASEPT.Meets (walls _) Ls w → w p0 = 0 := by
    rintro w hw ⟨t, ht, hz⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    rw [eq] at ht
    exact star.choose_spec.2 j ⟨t, hz, ht.2⟩
  let bp := P.base.1 _ _ _ _ _ setting (walls_independent _) p0 p0x pm
  let fnc := P.ord Q B.F B.q B.g0 C.h C.n C.r hc _ spec
  let kk := P.kink _ _ _ _ _ fnc.choose setting fnc.choose_spec
  have hdim := P.dimch B.F B.u B.L B.nf B.mixed B.tb B.ord B.b B.z B.hm B.core B.ne B.newFace
    C.h C.n C.r C.top _ hr.1 newT (fun _ => 1) (by simp) s (P.center_nonneg hr)
    (by simpa only [one_smul, map_sum] using (B.point_eq hr).symm.trans (P.center_eq hr).symm)
  refine ⟨Ls, bp.choose, _, kk.choose, setting, bp.choose_spec, kk.choose_spec, ?_, ?_, ?_, hdim⟩
  · exact fun hr' hx => H.2.2.1 _ _ (P.encoded hr') hx
  · exact fun ht sub hr' hnew => H.2.2.2.1 _ _ _ ht (Finset.image_mono (fun A => B.coor C (vec Q B.z A)) sub) (P.encoded hr') hnew
  · change BASEPT.Xset (walls _) Ls = {t | (∀ j, 0 ≤ t j) ∧ ptc Q C.h C.r t ∈ i.val.2}
    rw [← P.seed_component i]
    exact eq

end Parts

namespace Parts

variable {Q : CoxFactor} {B : Block Q} (P : Parts B)

local notation "AType" => (AtomOf (CPFVtx Q.B))

local notation "face" => (Finset AType)

include P

private theorem center_new {C : B.Ch} {σ : face} (hr : B.Rep C.h σ)
    (hn : REA.NewT Q B.q (labels Q σ)) :
    ptc Q C.h C.r (B.center C σ) ∈ REA.NewIn Q B.F B.q (KA Q C.h C.r) := by
  obtain ⟨hv, hcell⟩ := (P.fa Q B.F).2 _ hr.1.2.1 (fun _ => 1) (by simp)
  have geom : grp Q C.h⁻¹ (comb Q C.r (B.center C σ)) = ∑ a ∈ labels Q σ, (1 : ℝ) • Mv Q B.F a := by
    rw [P.center_eq hr, B.point_eq hr, act_cancel]
    simp
  refine ⟨⟨_, P.center_nonneg hr, rfl⟩, ?_⟩
  intro v T heq ht
  have e : v = grp Q C.h⁻¹ (comb Q C.r (B.center C σ)) := Finsupp.ext (fun a => congrFun heq a)
  rw [e.trans geom] at ht
  have t := ((P.fa Q B.F).1 _ hv).1.unique ht hcell
  exact t.symm ▸ hn

noncomputable abbrev S (i : P.Idx) (σ : face) := B.enc (P.chamber i) σ

noncomputable abbrev X (i : P.Idx) := BASEPT.CellX (B.cells (P.chamber i)) (walls _) (P.data i).Ls

noncomputable abbrev FX (i : P.Idx) := BASEPT.FacetX (B.cells (P.chamber i)) (walls _) (P.data i).Ls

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

theorem component_of_cell {i : P.Idx} {σ : face} (hr : B.Rep (P.chamber i).h σ)
    (hx : P.X i (P.S i σ)) : i.val.2 = P.comp (P.chamber i) σ := by
  have h := hx.2 (B.center_spec P.rs P.fa P.cc P.lift hr).1
  rw [(P.data i).component] at h
  have e := h.2
  rw [← P.seed_component i] at e ⊢
  exact connectedComponentIn_eq e

theorem cover {σ : face} (hu : σ ∈ B.U) (ho : σ ∉ B.O) : ∃ i, P.Own i σ := by
  classical
  let s : New B := ⟨σ, hu, ho⟩
  let i : P.Idx := ⟨P.key s, s, rfl⟩
  have hr : B.Rep (P.chamber i).h σ := P.seed_rep s
  have hn := P.near_seed s
  refine ⟨i, hu, hr, ?_, (P.no_descent_iff hr (P.all_bad_selected i)).2 hn⟩
  have he := P.encoded hr
  have hmem := (B.cells_spec P.rs P.fa P.cc P.lift (P.chamber i) _).2 ⟨_, he⟩
  refine ⟨hmem, (P.data i).setting.2.2.1 _ hmem ⟨_, (B.center_spec P.rs P.fa P.cc P.lift hr).1, ?_⟩⟩
  rw [(P.data i).component]
  exact ⟨P.center_nonneg hr, mem_connectedComponentIn (P.center_new hr ((B.new_iff P.lift hu).2 ho))⟩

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
  · have D : j.val.1 = i.val.1 := Subtype.ext ((P.chart_eq _).symm.trans (same.trans (P.chart_eq _)))
    have hnew := (P.data i).cell_new ho.2.1 ho.2.2.1
    have hcell := (P.data j).down_new hx.1 sub hσ hnew
    exact Or.inl (Subtype.ext (Prod.ext D ((P.component_of_cell hσ hcell).trans
      ((congrArg (fun d => P.comp (P.chart d) σ) D).trans (P.component_of_cell ho.2.1 ho.2.2.1).symm))))
  · exact Or.inr lt

theorem shell (asm : TASM.UNIT_TASM.{0,0}) : RELSH.RelShellable B.U B.O B.dimK := by
  classical
  apply asm AType P.Idx B.U B.O B.dimK P.rk P.Fs P.tau P.val P.Own P.ownerFacet B.uc B.oc (Finset.filter_subset ..)
  constructor
  · intro i τ ht
    obtain ⟨hu, hr, hx⟩ := P.facet_spec ht
    have card : (P.S i τ).card = τ.card :=
      Finset.card_image_of_injOn (fun _ ha _ hb h => P.coord_inj hu hr ha hb h)
    have size := hx.2
    rw [Module.finrank_fin_fun, card] at size
    exact ⟨hu, (congrArg (fun k : ℕ => (k : ℤ)) size).trans (P.data i).dimension, Finset.filter_subset ..⟩
  · exact fun _ hu ho => P.cover hu ho
  · intro i σ ho
    exact ⟨(B.new_iff P.lift ho.1).1 ((P.data i).cell_new ho.2.1 ho.2.2.1), (P.chosen ho).1, (P.chosen ho).2.1⟩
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

end HXTMAINAux

theorem TMAIN.unitProof_TMAIN : TMAIN.UNIT_TMAIN := by
  intro rs fa fb _ _ rb _ cb cc cd ce base kink asm lift pc ord Q star dimch F u L nf mixed tb order b z hm core ne newFace
  let B : HXTMAINAux.Block Q := ⟨F, u, L, nf, mixed, tb, order, b, z, hm, core, ne, newFace⟩
  obtain ⟨b0, reg⟩ := HXTMAINAux.existsRegular Q B.q B.g0
  let P : HXTMAINAux.Parts B := ⟨rs, fa, fb, rb, cb, cc, cd, ce, base, kink, lift, pc, ord, star, dimch, b0, reg⟩
  exact P.shell asm
