/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RhoSimple
public import Library.MilnorTools.IpSmul
public import Library.MilnorTools.CJCoordOther
public import Library.MilnorTools.LabelExists
public import Library.MilnorTools.ProdFlatMapEq
public import Library.MilnorTools.OrderOfFree

@[expose] public section

/-!
# Two descriptions of cones, fans and linked facets agree

HAND PROOF. (1) The clusters, the facets and the linked pairs of facets are defined in two notations. The definitions agree, by unfolding and by the periodicity of the shift (`mcl_cl`, `fct_fac`, `lkp_iff`).
(2) The set of finite nonnegative sums of given vectors is their span over ℝ≥0 (`coneOf_cone`).
(3) If the rays of a cone are independent, a ray that lies in the cone of a subset c' of them belongs to c' (`ray_sub`). So in a complete fan of sets of vertices, inclusion of the cones is inclusion of the sets (`sub_iff`).
(4) So a complete fan of sets of vertices gives a complete simplicial fan of sets of points (`csfan`), and its maximal cones are the cones of the facets (`max_iff`).
(5) The vectors that the paper attaches to a vertex are the vectors of its class (`rv_Th`, `ray_rp`).

FIDELITY. This is a support file. It proves no printed result of a paper by itself. It contains the definition `IsCSFan` of a complete simplicial fan, which statements of `MilnorFibres/` use: a finite set of simplicial cones, closed under faces, in which two cones meet in a common face and the union is the whole space.
-/

namespace VIII11J

open F1 F16 F74 FUSSPL

open scoped TensorProduct

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section FanDefs

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The cone spanned by a set `X` of vectors: all finite sums with coefficients `≥ 0`. -/
def cone (X : Set E) : Set E := (Submodule.span NNReal X : Set E)

/-- `F` is a COMPLETE SIMPLICIAL FAN in the space `E`, as a set of cones (sets of points): it is finite; each cone is simplicial (spanned by linearly independent vectors);
each face of a cone of `F` is in `F`; two cones of `F` meet in a common face; the cones cover `E`. -/
def IsCSFan (F : Set (Set E)) : Prop :=
  F.Finite ∧ (∀ σ ∈ F, ∃ d, VIII11M.IsSimp σ d) ∧ (∀ σ ∈ F, ∀ τ, VIII11M.IsFaceOf τ σ → τ ∈ F) ∧
    (∀ σ ∈ F, ∀ σ' ∈ F, VIII11M.IsFaceOf (σ ∩ σ') σ ∧ VIII11M.IsFaceOf (σ ∩ σ') σ') ∧ ⋃₀ F = Set.univ

/-- The maximal cones of a set `F` of cones. -/
def maxC (F : Set (Set E)) : Set (Set E) := {T | Maximal (fun σ => σ ∈ F) T}

end FanDefs

section StA

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The printed vectors (9.fussrays) of a vertex `v = (a, y)` of `CPF^(m)(W)`: `ρ_1(v) = ε(a) ζ^(m p(a)) y` (`b = false`) and `ρ_2(v) = ζ ρ_1(v)` (`b = true`), `ζ = exp(πi/(mh + 2))`. -/
noncomputable def rp (χ : Bicolouring cs) (m : ℕ) (b : Bool) (v : FUSS.FussVtx B) : (B →₀ ℝ) × (B →₀ ℝ) :=
  ROTCM.rotL B (Real.pi * ((m : ℝ) * (P1OF.pos χ m (v.root, v.colour) : ℝ) + if b then 1 else 0) / ((m : ℝ) * χ.order + 2)) (VIII11M.eps χ m (v.root, v.colour) • v.pt, 0)

end StA

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

end VIII11J

namespace VIII11J

open F1 F16 F74 FUSSPL

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Br

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

noncomputable def om (M : CoxeterMatrix B) (i : B) : B →₀ ℝ := (2 : ℝ) • TWM.fundW M i

include cs in
theorem om_fw : IsFundamentalWeights M (om M) := by
  intro i j
  have h := HXE1Aux.weight_pair cs i (simpleRoot j)
  unfold E1.formP at h
  unfold om
  rw [map_smul, F16.Glue.geometricForm_comm, smul_eq_mul, h]
  unfold simpleRoot
  rw [Finsupp.single_apply]

theorem om_half (i : B) : (1 / 2 : ℝ) • om M i = TWM.fundW M i := by unfold om; rw [smul_smul]; norm_num

theorem Fs_Fw (t : ℤ) : FANPLACE.Fs χ t = Fw χ t := by
  unfold FANPLACE.Fs
  rw [FUSSFAN.gT_F cs χ t, ← mul_assoc, HXT190.colour_prod_sq, one_mul]

theorem dd_dv : FANPLACE.dd χ = dv χ := by
  funext x; unfold FANPLACE.dd dv; rw [Fs_Fw]

theorem ll_lv : FANPLACE.ll χ (om M) = lv χ := by
  funext x; unfold FANPLACE.ll lv; rw [Fs_Fw, om_half]

include hM in
/-- the two descriptions of `i ↦ i*` agree -/
theorem lon_Fw : F16.longest cs Set.univ = Fw χ χ.order := by
  have h := FANPLACE.Fs_h cs χ hM 0
  rw [zero_add, Fs_Fw, Fs_Fw] at h
  have h0 : Fw χ 0 = 1 := by unfold Fw; simp
  rw [h0, one_mul] at h
  exact h.symm

theorem per_Lp : VIII11C.per χ m = VIII11M.Lp χ m := rfl

theorem rv_rv (b : Bool) (v : Cl) : VIII11C.rv χ m (b, v) = VIII11M.rv χ m b v := by
  unfold VIII11C.rv VIII11M.rv VIII11M.rr
  rfl

theorem lkd_lkv (v v' : Cl) : VIII11C.Lkd χ (om M) st m v v' ↔ VIII11M.LkV χ st m v v' := by
  unfold VIII11C.Lkd VIII11M.LkV VIII11M.bk
  rw [ll_lv, dd_dv]; rfl

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
theorem comp_pc (hm : 1 ≤ m) (C : Set (ℤ × B)) : VIII11C.Comp χ (om M) st m C ↔ VIII11M.IsPC χ st m C := by
  have hL := VIII11M.L_pos hM χ (m := m)
  unfold VIII11C.Comp
  rw [ll_lv, dd_dv]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => (h1 x hx).1, fun x hx => (h1 x hx).2, fun x hx y hy hne x' y' hx' hy' h3 h4 => ?_⟩
    obtain ⟨k, rfl⟩ := hx'
    obtain ⟨l, rfl⟩ := hy'
    refine h2 _ ((h1 x hx).2 k) _ ((h1 y hy).2 l) (fun e => hne ?_) h3 h4
    exact VIII11M.SL_trans hM χ hst ⟨k, rfl⟩ (e ▸ VIII11M.SL_symm hM χ hst ⟨l, rfl⟩)
  · intro h
    refine ⟨fun x hx => ⟨h.pl x hx, h.sh x hx⟩, fun x hx y hy hne h3 h4 => ?_⟩
    refine h.cp x hx y hy (fun e => hne ?_) x y (VIII11M.SL_refl χ x) (VIII11M.SL_refl χ y) h3 h4
    have h4' : x.1 - y.1 ≤ VIII11M.Lp χ m - 1 := h4
    exact VIII11M.SL_win hM χ e (by omega) (by omega)

include hM hst in
theorem mcl_cl (hm : 1 ≤ m) (C : Set (ℤ × B)) : VIII11C.MCl χ (om M) st m C ↔ VIII11M.IsCl χ st m C := by
  unfold VIII11C.MCl VIII11M.IsCl
  rw [maximal_iff, comp_pc hM χ hst hm]
  refine and_congr_right fun _ => ⟨fun h C' h1 h2 => (h C' ((comp_pc hM χ hst hm C').2 h1) h2).symm, fun h C' h1 h2 => (h ((comp_pc hM χ hst hm C').1 h1) h2).symm⟩

theorem fct_fac (C : Set (ℤ × B)) (g : W) (s : ℤ) : VIII11C.Fct χ (om M) st m C g s = VIII11M.fac χ st m C g s := by
  unfold VIII11C.Fct VIII11M.fac
  rw [ll_lv]
  ext v
  constructor
  · rintro ⟨a, h1, h2, h3, h4⟩; exact ⟨a, (VIII11M.mem_Wn χ).2 ⟨h1, h2, h3⟩, h4⟩
  · rintro ⟨a, h1, h4⟩; obtain ⟨h1, h2, h3⟩ := (VIII11M.mem_Wn χ).1 h1; exact ⟨a, h1, h2, h3, h4⟩

include hM hst in
/-- **the two definitions of a linked pair of facets agree** -/
theorem lkp_iff (hm : 1 ≤ m) (A A' : Set Cl) :
    (∃ C D, VIII11C.LkP χ (om M) st m C D A A') ↔ A ∈ VIII11M.Fcs χ st m ∧ A' ∈ VIII11M.Fcs χ st m ∧ VIII11M.Linked χ st m A A' := by
  constructor
  · rintro ⟨C, D, h1, h2, ⟨g, s, rfl⟩, ⟨g', s', rfl⟩, h⟩
    rw [mcl_cl hM χ hst hm] at h1 h2
    rw [fct_fac, fct_fac] at h ⊢
    exact ⟨VIII11M.fac_mem hM χ hm hst h1 g s, VIII11M.fac_mem hM χ hm hst h2 g' s', fun v hv v' hv' => (lkd_lkv χ v v').1 (h v hv v' hv')⟩
  · rintro ⟨⟨C, g, h1, rfl⟩, ⟨D, g', h2, rfl⟩, h⟩
    exact ⟨C, D, (mcl_cl hM χ hst hm C).2 h1, (mcl_cl hM χ hst hm D).2 h2, ⟨g, 0, (fct_fac χ C g 0).symm⟩, ⟨g', 0, (fct_fac χ D g' 0).symm⟩,
      fun v hv v' hv' => (lkd_lkv χ v v').2 (h v hv v' hv')⟩

end Br

end VIII11J

namespace VIII11J

open F1 F16

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section Fan

variable {E : Type} [AddCommGroup E] [Module ℝ E] {ι : Type} [LinearOrder ι] {r : ι → E} {Φ : Finset (Finset ι)}

theorem coneOf_cone (c : Finset ι) : F75.coneOf r c = cone (r '' (c : Set ι)) := by
  classical
  unfold cone
  rw [show r '' (c : Set ι) = Set.range fun a : c => r a from by rw [Set.image_eq_range]; rfl]
  ext z
  rw [VIII11M.mem_cone]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨fun a => l a, fun a => hl a a.2, (Finset.sum_coe_sort c fun a => l a • r a).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨fun a => if h : a ∈ c then l ⟨a, h⟩ else 0, fun a ha => by dsimp only; rw [dite_eq_left ha]; exact hl _, ?_⟩
    rw [← Finset.sum_coe_sort c]
    exact Finset.sum_congr rfl fun a _ => by dsimp only; rw [dite_eq_left a.2]

theorem ray_sub {c c' : Finset ι} (li : LinearIndependent ℝ (fun a : c => r (a : ι))) (hc : c' ⊆ c) {a : ι} (ha : a ∈ c) (h : r a ∈ F75.coneOf r c') : a ∈ c' := by
  classical
  by_contra hn
  obtain ⟨l, -, e⟩ := h
  have h1 : ∑ b ∈ c, (if b = a then (1:ℝ) else if b ∈ c' then -l b else 0) • r b = 0 := by
    rw [← Finset.add_sum_erase c _ ha, ite_eq_left rfl, one_smul]
    have h2 : ∑ x ∈ c.erase a, (if x = a then (1:ℝ) else if x ∈ c' then -l x else 0) • r x = ∑ x ∈ c', (-l x) • r x := by
      symm
      rw [← Finset.sum_subset (show c' ⊆ c.erase a from fun x hx => Finset.mem_erase.2 ⟨fun e => hn (e ▸ hx), hc hx⟩)]
      · exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_right (fun e : x = a => hn (e ▸ hx)), ite_eq_left hx]
      · intro x hx hx'; rw [ite_eq_right (Finset.mem_erase.1 hx).1, ite_eq_right hx', zero_smul]
    rw [h2, e, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun x _ => by rw [neg_smul, add_neg_cancel]
  rw [← Finset.sum_coe_sort c fun b => (if b = a then (1:ℝ) else if b ∈ c' then -l b else 0) • r b] at h1
  have h3 := Fintype.linearIndependent_iff.1 li _ h1 ⟨a, ha⟩
  simp at h3

/-- the set of the cones of `Φ` -/
def pts (r : ι → E) (Φ : Finset (Finset ι)) : Set (Set E) := {σ | ∃ c ∈ Φ, σ = F75.coneOf r c}

theorem ray_mem' {c : Finset ι} {a : ι} (ha : a ∈ c) : r a ∈ F75.coneOf r c :=
  VIII1STEP.ray_mem ha

theorem cone_mono' {c c' : Finset ι} (h : c ⊆ c') : F75.coneOf r c ⊆ F75.coneOf r c' := by
  rw [coneOf_cone, coneOf_cone]; exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 h))

variable (hF : F75.IsCompleteFan ⊤ r Φ)

include hF

theorem sub_iff {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) : F75.coneOf r c ⊆ F75.coneOf r c' ↔ c ⊆ c' := by
  refine ⟨fun h a ha => ?_, cone_mono'⟩
  have h1 : r a ∈ F75.coneOf r (c ∩ c') := by
    rw [← hF.2.2.2.1 c hc c' hc']; exact ⟨ray_mem' ha, h (ray_mem' ha)⟩
  exact (Finset.mem_inter.1 (ray_sub (hF.2.2.1 c hc) Finset.inter_subset_left ha h1)).2

theorem eq_iff {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) : F75.coneOf r c = F75.coneOf r c' ↔ c = c' := by
  rw [Set.Subset.antisymm_iff, sub_iff hF hc hc', sub_iff hF hc' hc, Finset.Subset.antisymm_iff]

theorem face_iff {c : Finset ι} (hc : c ∈ Φ) (σ : Set E) : VIII11M.IsFaceOf σ (F75.coneOf r c) ↔ ∃ c' ⊆ c, σ = F75.coneOf r c' :=
  VIII1STEP.faces_cone (hF.2.2.1 c hc) σ

theorem simp_iff {c : Finset ι} (hc : c ∈ Φ) (d : ℕ) : VIII11M.IsSimp (F75.coneOf r c) d ↔ c.card = d := by
  have li := hF.2.2.1 c hc
  have e1 : F75.coneOf r c = (Submodule.span NNReal (Set.range fun a : c => r a) : Set E) := by
    rw [coneOf_cone]; unfold cone; rw [Set.image_eq_range]; rfl
  have key : ∀ {κ : Type} [Fintype κ] (w : κ → E), LinearIndependent ℝ w →
      Module.finrank ℝ (Submodule.span ℝ (Submodule.span NNReal (Set.range w) : Set E)) = Fintype.card κ := by
    intro κ _ w hw
    rw [show Submodule.span ℝ (Submodule.span NNReal (Set.range w) : Set E) = Submodule.span ℝ (Set.range w) from Submodule.span_span_of_tower _ _ _]
    exact finrank_span_eq_card hw
  constructor
  · rintro ⟨w, hw, e⟩
    have h1 := key w hw
    have h2 := key (fun a : c => r a) li
    rw [← e, e1] at h1
    rw [h1, Fintype.card_fin, Fintype.card_coe] at h2
    exact h2.symm
  · rintro rfl
    let e : Fin c.card ≃ c := c.equivFin.symm
    refine ⟨fun i => r (e i), li.comp _ e.injective, ?_⟩
    rw [e1]
    have := e.surjective.range_comp fun a : c => r a
    rw [← this]; rfl

theorem down {c c' : Finset ι} (hc : c ∈ Φ) (h : c' ⊆ c) : c' ∈ Φ := hF.1.2 c hc _ h

/-- a complete fan of vertex sets gives a complete simplicial fan of point sets -/
theorem csfan : IsCSFan (pts r Φ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (Φ.finite_toSet.image (F75.coneOf r)).subset ?_
    rintro _ ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩; exact ⟨_, (simp_iff hF hc _).2 rfl⟩
  · rintro _ ⟨c, hc, rfl⟩ τ h
    obtain ⟨c', h1, rfl⟩ := (face_iff hF hc τ).1 h
    exact ⟨c', down hF hc h1, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    rw [hF.2.2.2.1 c hc c' hc']
    exact ⟨(face_iff hF hc _).2 ⟨_, Finset.inter_subset_left, rfl⟩, (face_iff hF hc' _).2 ⟨_, Finset.inter_subset_right, rfl⟩⟩
  · refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨c, hc, h⟩ := hF.2.2.2.2 z trivial
    exact ⟨_, ⟨c, hc, rfl⟩, h⟩

theorem max_iff (σ : Set E) : σ ∈ maxC (pts r Φ) ↔ ∃ c ∈ facets Φ, σ = F75.coneOf r c := by
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, h⟩
    refine ⟨c, ?_, rfl⟩
    unfold facets
    refine Finset.mem_filter.2 ⟨hc, fun c' hc' hs => ?_⟩
    have h1 := h ⟨c', hc', rfl⟩ (cone_mono' hs)
    exact Finset.Subset.antisymm hs ((sub_iff hF hc' hc).1 h1)
  · rintro ⟨c, hc, rfl⟩
    unfold facets at hc
    obtain ⟨hc, h⟩ := Finset.mem_filter.1 hc
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro _ ⟨c', hc', rfl⟩ hs
    have h2 := (sub_iff hF hc hc').1 hs
    have h3 := h c' hc' h2
    exact cone_mono' h3.symm.subset

end Fan

end VIII11J

namespace VIII11J

open F1 F16 F74 FUSSPL

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section PfA

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

set_option quotPrecheck false in
local notation "RR" => fun a : FUSSRED.Cop Bool (FUSS.FussVtx B) => FUSSRAY.ray χ m a.cp a.vx

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
/-- the vectors of a vertex, computed from its class -/
theorem rv_Th (hm : 1 ≤ m) {p : V × ℕ → ℤ × B} (hp : ∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a)) (b : Bool) {v : FUSS.FussVtx B} (hv : v ∈ verts (P1OF.cpfL cs χ m)) :
    VIII11M.rv χ m b (VIII11M.Th χ st m p v) = rp χ m b v := by
  unfold VIII11M.Th rp
  rw [VIII11M.rv_cl χ]
  unfold VIII11M.rr
  dsimp only
  rw [(hp _ (VIII11M.vert_lab hM χ hm hv)).2.1]
  push_cast; rfl

include hM in
theorem ray_rp (hm : 2 ≤ m) (b : Bool) {v : FUSS.FussVtx B} (hv : v ∈ verts (P1OF.cpfL cs χ m)) : FUSSRAY.ray χ m b v = rp χ m b v := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨⟨st, hst, -⟩, h⟩ := VIII11M.unitProof_VIII11M cs hM χ m hm
  obtain ⟨⟨p, hp, -⟩, -⟩ := (h st hst).1
  have hp' : ∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a) := fun a ha => (hp a ha).1
  rw [← rv_Th hM χ hst hm1 hp' b hv]
  obtain ⟨x, g, hx, h0, h1, rfl⟩ := (VIII11M.vert_VV hM χ hm1 v).1 hv
  rw [VIII11M.Th_VV hM χ hm1 hst hp' hx h0 h1, VIII11M.rv_cl χ, VIII11M.rr_phv]
  have hx' := (Pl_iff QQ (χ := χ) rfl x).1 hx
  have hh := FUSSRAY.hh_order QQ (χ := χ) rfl
  have h3 := (VV_spec QQ (χ := χ) rfl hm1 hx' g).2
  have e : HXRF.grp QQ g (lq QQ x) = ρ cs g (lv χ x) := by rw [lv_eq QQ (χ := χ) rfl hm1]; rfl
  rw [e, hh] at h3
  rw [e]
  cases b
  · rw [h3]; exact FUSSRAY.phv_same (by simp [FUSSRAY.bt]) _
  · rw [FUSSRAY.ray_tt QQ (χ := χ) rfl, h3, hh]; exact (FUSSRAY.rotL_phv _ _ _ _).trans (FUSSRAY.phv_same (by simp [FUSSRAY.bt]) _)

variable {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

end PfA

end VIII11J
