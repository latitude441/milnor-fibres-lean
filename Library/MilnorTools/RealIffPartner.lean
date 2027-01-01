/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BasicPair

@[expose] public section

/-!
# The faces of a block are cells of the fan, moved by a stabiliser

HAND PROOF of `unitProof_TLIFT`. Let `q = z⁻¹ e_L` be the block vector, and let `g₀ = z⁻¹ u z`.
1. (`elliptic`) `z h z⁻¹` is in the parabolic subgroup of `L` if and only if `h` fixes `q` (`stabilizes_q`). As `u` is in normal form, a vector fixed by `u` is fixed by this subgroup. So a vector fixed by `g₀` is orthogonal to all roots orthogonal to `q`. The converse is `fixes_perp`: an element that fixes `q` fixes each vector orthogonal to these roots.
2. (`frame_of_sheet`, `sheet_of_frame`) The sheets of the block are the elements `z h` with `h q = q`.
3. (`sheet_data`, `forward`) Let `σ` be a face in the sheet of `h`. Its vertices are `(a, z h λ_a)` with the labels `a`, and `u` with the reflection keeps each atom. This says that `h⁻¹ g₀ h` maps `λ_a` to `-λ_(a')`, where `a'` is the partner of `a` (`action_vertex`). This is the condition that the labels are realised at `h` (`real_iff_partner`). The mean of the points of an atom is `z h M_a`, where `M_a` is the mean of `λ_a` and `λ_(a')` (`mean_pair`, `vectors`).
4. (`backward`) For a face `T` of labels that is realised at `h`, the atoms `{(a, z h λ_a), (a', z h λ_(a'))}`, `a ∈ T`, are a face of the block with the labels `T`.
5. (`unique_atom`) If two atoms of the block have the same vector, the two one-atom cells have a common inner point. By the hypothesis on cells (`REA_B`) the labels and the points agree, so the atoms are equal.
6. (`old_iff`) By the hypothesis `OWNBB` a face is old if and only if a positive root with a negative pairing with `q` is orthogonal to all `λ_a`. So it is new if and only if its labels are new in the sense of the fan.
These steps, with `q` orthogonal to the simple roots of the colour (hypothesis `S1C`), are the parts of `LIFT`.

FIDELITY. This is a support file. It states no printed result. `S1C`, `OWNBB`, `FRC_A`, `REA_B` and `REA_C` are hypotheses of `UNIT_TLIFT`; other files prove them.
-/

namespace THMT

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- The set of the labels of a face `σ` of the orbit complex. -/
noncomputable def labels (Q : CoxFactor) (σ : Finset (AtomOf (CPFVtx Q.B))) : Finset (Q.B →₀ ℝ) :=
  σ.biUnion fun A => A.val.image fun x => x.root

/-- The vector of an atom `A` in the frame of `z`: `z⁻¹` of the mean of the points of its one or two vertices. -/
noncomputable def vec (Q : CoxFactor) (z : Q.G) (A : AtomOf (CPFVtx Q.B)) : Q.B →₀ ℝ :=
  grp Q z⁻¹ ((A.val.card : ℝ)⁻¹ • ∑ x ∈ A.val, x.pt)

/-- `T` is a face of non-N atoms REALISED AT `h`: `h` fixes `q`, and `h⁻¹ g0 h` realises `T`. -/
def RealCell (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 h : Q.G) (T : Finset (Q.B →₀ ℝ)) : Prop :=
  grp Q h q = q ∧ HXU06.IsOmFace Q F T ∧ FRC.RealAt Q F (h⁻¹ * g0 * h) T

end THMT

namespace TLIFT

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def S1C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 →
    ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → NewFace Q F u 1 L tb b →
      ∀ j, InJ Q F j → bf Q (qv Q L z) (simpleRoot j) = 0

def OWNBB : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ), IsBlockOrder Q L tb →
    ∀ b z, IsBlockMin Q L b z → ∀ σ ∈ Ublk Q F u 1 L b,
      (σ ∈ Oblk Q F u 1 L tb b ↔ ∃ r ∈ positiveRoots Q.cs, bf Q r (qv Q L z) < 0 ∧ ∀ A ∈ σ, ∀ x ∈ A.val, bf Q r (lam Q x.root) = 0)

/-- At a CORE block with a new face (block vector `q = z⁻¹ e_L`, `g0 = z⁻¹ u z`): `q_J = 0` and `g0` is elliptic; (A) every face `σ` of `U_β` is a
realised cell: its labels are a face of non-N atoms realised at some `h`, and the vector of every atom of `σ` is `h M_a` for its labels `a`;
(B) every realised cell comes from a face of `U_β`; (C) different vertices of `U_β` have different vectors; (D) `σ` is in `O_β` iff its set of labels is not new. -/
def LIFT : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 →
    ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u 1 L b z → NewFace Q F u 1 L tb b →
      FRC.QJ0 Q F (qv Q L z) ∧ FRC.Ell Q (qv Q L z) (vpr Q u z) ∧
      (∀ σ ∈ Ublk Q F u 1 L b, ∃ h, THMT.RealCell Q F (qv Q L z) (vpr Q u z) h (THMT.labels Q σ) ∧
        ∀ A ∈ σ, A.val.Nonempty ∧ ∀ x ∈ A.val, THMT.vec Q z A = grp Q h (Mv Q F x.root)) ∧
      (∀ h T, THMT.RealCell Q F (qv Q L z) (vpr Q u z) h T → ∃ σ ∈ Ublk Q F u 1 L b, THMT.labels Q σ = T ∧
        ∀ A ∈ σ, A.val.Nonempty ∧ ∀ x ∈ A.val, THMT.vec Q z A = grp Q h (Mv Q F x.root)) ∧
      (∀ A A', {A} ∈ Ublk Q F u 1 L b → {A'} ∈ Ublk Q F u 1 L b → THMT.vec Q z A = THMT.vec Q z A' → A = A') ∧
      ∀ σ ∈ Ublk Q F u 1 L b, σ ∈ Oblk Q F u 1 L tb b ↔ ¬ REA.NewT Q (qv Q L z) (THMT.labels Q σ)

def UNIT_TLIFT : Prop := S1C → OWNBB → FRC.FRC_A → REA.REA_B → REA.REA_C → LIFT

end TLIFT

namespace HXTLIFTAux

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor)

open U09b2Aux (group_mul pair_comm k_twice)

open F16.Glue (geometricRepresentation_apply_injective)

lemma conj_apply_iff (z v : Q.G) (x y : Q.B →₀ ℝ) :
    grp Q (z⁻¹ * v * z) x = y ↔ grp Q v (grp Q z x) = grp Q z y := by
  have hinj : Function.Injective (grp Q z) := geometricRepresentation_apply_injective Q.cs z
  rw [← hinj.eq_iff]
  simp only [group_mul, grp_inv_apply]

lemma stabilizes_q (L : Finset Q.B) (z h : Q.G) :
    grp Q h (qv Q L z) = qv Q L z ↔ z*h*z⁻¹ ∈ parabolic Q.cs ↑L := by
  rw [← LD3BAux.el_stabilizer]
  change grp Q h (grp Q z⁻¹ _) = grp Q z⁻¹ _ ↔ _
  have hinj : Function.Injective (grp Q z) := geometricRepresentation_apply_injective Q.cs z
  rw [← hinj.eq_iff]
  simp only [group_mul, grp_inv_apply]

lemma fixes_perp (q x : Q.B →₀ ℝ) (h : Q.G) (hh : grp Q h q = q)
    (hx : ∀ r ∈ RSD.PhiG Q q, bf Q r x = 0) : grp Q h x = x := by
  apply LD4Aux.fixer_of_root_condition Q (Submodule.span ℝ {q}) x h
  · have hi : Submodule.span ℝ {q} ≤ LinearMap.ker (grp Q h - LinearMap.id) := by
      apply Submodule.span_le.mpr
      rintro y (rfl : y = q)
      exact sub_eq_zero.mpr hh
    exact fun y hy => sub_eq_zero.mp (hi hy)
  · exact fun r hr hp => hx r ⟨hr, hp q (Submodule.subset_span (Set.mem_singleton q))⟩

lemma elliptic {L : Finset Q.B} {u : Q.G} (z : Q.G) (hn : IsNF Q L u 1) :
    FRC.Ell Q (qv Q L z) (vpr Q u z) := by
  intro x
  constructor
  · intro hx r hr
    obtain ⟨⟨v,i,he⟩,hp⟩ := hr
    subst r
    let s := v * Q.cs.simple i * v⁻¹
    have hs : grp Q s (qv Q L z) = qv Q L z := (U07Aux.reflection_fixed Q v i _).mpr hp
    have hu := (conj_apply_iff Q z u x x).mp hx
    have he := U03Aux.fix_parabolic Q hn hu _ ((stabilizes_q Q L z s).mp hs)
    have hcon : z⁻¹ * (z*s*z⁻¹) * z = s := by group
    have h := (conj_apply_iff Q z _ x x).mpr he
    rw [hcon] at h
    exact (U07Aux.reflection_fixed Q v i _).mp h
  · exact fixes_perp Q _ _ _ (LD3BAux.axis_fixed Q hn)

lemma frame_of_sheet {L : Finset Q.B} {b z g : Q.G} (hz : IsBlockMin Q L b z)
    (hg : g ∈ parabolic Q.cs ↑L) :
    ∃ h, grp Q h (qv Q L z) = qv Q L z ∧ (g*b)*cw Q = z*h := by
  obtain ⟨k,hk,ek⟩ := hz.1
  refine ⟨z⁻¹*(g*b*cw Q), (stabilizes_q Q L z _).mpr ?_, by group⟩
  rw [show z*(z⁻¹*(g*b*cw Q))*z⁻¹ = g*k⁻¹ by rw [ek]; group]
  exact Subgroup.mul_mem _ hg (Subgroup.inv_mem _ hk)

lemma sheet_of_frame {L : Finset Q.B} {b z h : Q.G} (hz : IsBlockMin Q L b z)
    (hh : grp Q h (qv Q L z) = qv Q L z) :
    ∃ g ∈ parabolic Q.cs ↑L, (g*b)*cw Q = z*h := by
  obtain ⟨k,hk,ek⟩ := hz.1
  refine ⟨(z*h*z⁻¹)*k, Subgroup.mul_mem _ ((stabilizes_q Q L z h).mp hh) hk, ?_⟩
  rw [ek]
  group

lemma mem_labels (σ : Finset (AtomOf (CPFVtx Q.B))) (a : Q.B →₀ ℝ) :
    a ∈ THMT.labels Q σ ↔ ∃ A ∈ σ, ∃ x ∈ A.val, x.root = a := by
  classical
  simp [THMT.labels]

lemma old_iff (ho : TLIFT.OWNBB) {F : Refl} {u b z : Q.G} {L : Finset Q.B}
    {tb : Q.G → ℕ} (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ Ublk Q F u 1 L b) :
    σ ∈ Oblk Q F u 1 L tb b ↔ ¬ REA.NewT Q (qv Q L z) (THMT.labels Q σ) := by
  classical
  rw [ho Q F u L tb ht b z hz σ hs]
  constructor
  · rintro ⟨r,hr,hn,hp⟩ hnew
    apply hnew r ⟨hr,hn⟩
    intro a ha
    obtain ⟨A,hA,x,hx,rfl⟩ := (mem_labels Q σ a).mp ha
    exact hp A hA x hx
  · intro hn
    unfold REA.NewT at hn
    push Not at hn
    obtain ⟨r,⟨hr,hneg⟩,hp⟩ := hn
    exact ⟨r,hr,hneg,fun A hA x hx => hp x.root ((mem_labels Q σ _).mpr ⟨A,hA,x,hx,rfl⟩)⟩

noncomputable def vertex (z h : Q.G) (a : Q.B →₀ ℝ) : CPFVtx Q.B :=
  ⟨a, grp Q (z*h) (lam Q a)⟩

lemma point_eq (s z h : Q.G) (ef : s*cw Q = z*h) (a : Q.B →₀ ℝ) :
    (vertex Q z h a).pt = grp Q s (xv Q.chi a) := by
  change grp Q (z*h) (lam Q a) = _
  rw [← ef, group_mul]
  exact congrArg (grp Q s) (U09b2Aux.undo_white Q _)

lemma frame_action (z h u : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (z*h) (grp Q (h⁻¹ * vpr Q u z * h) x) = grp Q u (grp Q (z*h) x) := by
  simp only [← group_mul]
  rw [show (z*h)*(h⁻¹ * vpr Q u z * h) = u*(z*h) by unfold vpr; group]

lemma cK_eq (F : Refl) : HXU06.cK Q F = HXRF.cK Q F := by cases F <;> rfl

lemma partner_mem {F : Refl} {T : Finset (Q.B →₀ ℝ)} (ht : HXU06.IsOmFace Q F T)
    {a : Q.B →₀ ℝ} (ha : a ∈ T) : cKb Q F a ∈ T := by
  have hm := Finset.mem_image_of_mem (grp Q (HXU06.cK Q F)) ha
  rw [ht.2.2, cK_eq] at hm
  exact hm

lemma action_vertex {F : Refl} {u s z h : Q.G} (ef : s*cw Q = z*h)
    {a : Q.B →₀ ℝ} (hp : a ∈ positiveRoots Q.cs) :
    pieceT Q (some F) u 1 (vertex Q z h a) =
      ⟨cKb Q F a, -grp Q u (grp Q (z*h) (lam Q a))⟩ := by
  apply LD3BAux.U09b3Aux.sheet_action Q (LD3BAux.all_B_action Q F) s u (point_eq Q s z h ef a)
  · exact (mem_aPos Q.cs _).mpr (.inl hp)
  · rintro ⟨j,_,he⟩
    change a = -simpleRoot j at he
    have h0 := hp.2 j
    rw [he,Finsupp.neg_apply,F16.Glue.simpleRoot_apply_self] at h0
    linarith

lemma real_iff_partner {F : Refl} {w : Q.G} {T : Finset (Q.B →₀ ℝ)}
    (ht : HXU06.IsOmFace Q F T) :
    FRC.RealAt Q F w T ↔ ∀ a ∈ T, grp Q w (lam Q a) = -lam Q (cKb Q F a) := by
  constructor
  · intro hr a ha
    obtain ⟨hm,hp⟩ := hr a ha
    rw [← Pv_add_Mv Q F a, map_add, hp, hm]
    unfold Pv Mv
    module
  · intro hp a ha
    have h₁ := hp a ha
    have h₂ := hp _ (partner_mem Q ht ha)
    rw [k_twice] at h₂
    constructor
    · simp only [Mv,map_smul,map_add,h₁,h₂]
      module
    · simp only [Pv,map_smul,map_sub,h₁,h₂]
      module

def Describes (F : Refl) (z h : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B))) : Prop :=
  ∀ A ∈ σ, A.val.Nonempty ∧ ∀ x ∈ A.val,
    x = vertex Q z h x.root ∧
    A.val = {vertex Q z h x.root, vertex Q z h (cKb Q F x.root)}

lemma mean_pair (v v' : CPFVtx Q.B) :
    ((({v,v'} : Finset _).card : ℝ)⁻¹ • ∑ x ∈ ({v,v'} : Finset _), x.pt) =
      (1 / 2 : ℝ) • (v.pt + v'.pt) := by
  classical
  by_cases he : v = v'
  · subst v'
    simp
    module
  · simp [he, Finset.card_insert_of_notMem, one_div]

lemma vectors {F : Refl} {z h : Q.G} {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hd : Describes Q F z h σ) :
    ∀ A ∈ σ, A.val.Nonempty ∧ ∀ x ∈ A.val, THMT.vec Q z A = grp Q h (Mv Q F x.root) := by
  intro A hA
  refine ⟨(hd A hA).1, ?_⟩
  intro x hx
  unfold THMT.vec
  rw [((hd A hA).2 x hx).2, mean_pair]
  change grp Q z⁻¹ ((1/2 : ℝ) • (grp Q (z*h) _ + grp Q (z*h) _)) = _
  rw [← map_add, ← map_smul, group_mul]
  exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs z _

open HXU06.U06oAux (sheet sheet_in_omega labelAtom omega_spec)

lemma sheet_data {F : Refl} {u b z h s : Q.G} {L : Finset Q.B}
    {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hc : IsCoreBlock Q F u 1 L b z) (hb : s*b⁻¹ ∈ parabolic Q.cs ↑L)
    (hs : InSheet Q s σ) (hk : σ ∈ piece Q (some F) u 1) (ef : s*cw Q = z*h) :
    HXU06.IsOmFace Q F (THMT.labels Q σ) ∧
    FRC.RealAt Q F (h⁻¹ * vpr Q u z * h) (THMT.labels Q σ) ∧ Describes Q F z h σ := by
  classical
  let S := σ.image (labelAtom Q)
  have hm : σ ∈ sheet Q F u s := Finset.mem_filter.mpr ⟨hk,hs⟩
  have hOm : S ∈ HXU06.Omega Q F :=
    sheet_in_omega Q F u L b s hb hc.1 (Finset.mem_image_of_mem _ hm)
  obtain ⟨hT,hAtoms⟩ := omega_spec Q F hOm
  have eT : S.biUnion AtomOf.val = THMT.labels Q σ := by
    ext a
    simp [S,THMT.labels,labelAtom]
  rw [eT] at hT
  have coords (A) (hA : A ∈ σ) (x) (hx : x ∈ A.val) :
      x = vertex Q z h x.root := by
    apply F58.ProjApi.cpfvtx_eq
    · rfl
    · exact (hs A hA x hx).trans (point_eq Q s z h ef x.root).symm
  refine ⟨hT,(real_iff_partner Q hT).mpr ?_,?_⟩
  · intro a ha
    obtain ⟨A,hA,x,hx,rfl⟩ := (mem_labels Q σ a).mp ha
    have hat := ((U09pAux.mem_orbit_iff _ _ _).mp hk).1 A hA
    have hfix := (atoms_spec _ _ _ hat).2.2
    let y := pieceT Q (some F) u 1 x
    have hy : y ∈ A.val := hfix ▸ Finset.mem_image_of_mem _ hx
    have hyact : y = ⟨cKb Q F x.root, -grp Q u (grp Q (z*h) (lam Q x.root))⟩ :=
      (congrArg (pieceT Q (some F) u 1) (coords A hA x hx)).trans
        (action_vertex Q ef (hT.2.1 x.root ha).1)
    have he := (coords A hA y hy)
    have hpt := congrArg CPFVtx.pt he
    rw [hyact] at hpt
    change -grp Q u (grp Q (z*h) (lam Q x.root)) = grp Q (z*h) (lam Q (cKb Q F x.root)) at hpt
    apply geometricRepresentation_apply_injective Q.cs (z*h)
    change grp Q (z*h) (grp Q _ _) = grp Q (z*h) (-_)
    rw [frame_action,map_neg,← hpt,neg_neg]
  · intro A hA
    obtain ⟨hne,hpair⟩ := hAtoms (labelAtom Q A) (Finset.mem_image_of_mem _ hA)
    have hn : A.val.Nonempty := Finset.image_nonempty.mp hne
    refine ⟨hn,?_⟩
    intro x hx
    refine ⟨coords A hA x hx,?_⟩
    have he := congrArg AtomOf.val (hpair x.root (Finset.mem_image_of_mem _ hx))
    change {x.root, grp Q (HXU06.cK Q F) x.root} = A.val.image CPFVtx.root at he
    rw [cK_eq] at he
    change {x.root,cKb Q F x.root} = _ at he
    have recover : (A.val.image CPFVtx.root).image (vertex Q z h) = A.val := by
      rw [Finset.image_image]
      exact (Finset.image_congr (g := id) (fun y hy => (coords A hA y hy).symm)).trans Finset.image_id
    rw [← he] at recover
    simpa using recover.symm

lemma forward {F : Refl} {u b z : Q.G} {L : Finset Q.B} (hz : IsBlockMin Q L b z)
    (hc : IsCoreBlock Q F u 1 L b z) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Ublk Q F u 1 L b) :
    ∃ h, THMT.RealCell Q F (qv Q L z) (vpr Q u z) h (THMT.labels Q σ) ∧ Describes Q F z h σ := by
  classical
  obtain ⟨hk,g,hg,hsh⟩ := Finset.mem_filter.mp hs
  obtain ⟨h,hh,ef⟩ := frame_of_sheet Q hz hg
  have hb : (g*b)*b⁻¹ ∈ parabolic Q.cs ↑L := by simpa using hg
  obtain ⟨hT,hr,hd⟩ := sheet_data Q hc hb hsh hk ef
  exact ⟨h,⟨hh,hT,hr⟩,hd⟩

lemma backward {F : Refl} {u b z h : Q.G} {L : Finset Q.B} (hz : IsBlockMin Q L b z)
    (hc : IsCoreBlock Q F u 1 L b z) {T : Finset (Q.B →₀ ℝ)}
    (hr : THMT.RealCell Q F (qv Q L z) (vpr Q u z) h T) :
    ∃ σ ∈ Ublk Q F u 1 L b, THMT.labels Q σ = T ∧ Describes Q F z h σ := by
  classical
  obtain ⟨hh,hT,hr⟩ := hr
  obtain ⟨g,hg,ef⟩ := sheet_of_frame Q hz hh
  let v := vertex Q z h
  let f := cKb Q F
  let pair (a : Q.B →₀ ℝ) : AtomOf (CPFVtx Q.B) := ⟨{v a,v (f a)}⟩
  let σ := T.image pair
  let S := T.image v
  have hv (a) : (v a).root = a := rfl
  have hcl (a) (ha : a ∈ T) : f a ∈ T := partner_mem Q hT ha
  have hu : σ.biUnion AtomOf.val = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨A,hA,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_image_of_mem v ha
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_image_of_mem v (hcl a ha)
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨pair a,Finset.mem_image_of_mem pair ha,Finset.mem_insert_self ..⟩
  have hS : S ∈ cpf Q.cs Q.chi := by
    apply (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).mpr
    refine ⟨T,hT.1,g*b,fun x => ?_⟩
    rw [show S = T.image v from rfl, Finset.mem_image]
    have ev (a) : v a = ⟨a,grp Q (g*b) (xv Q.chi a)⟩ :=
      F58.ProjApi.cpfvtx_eq rfl (point_eq Q _ _ _ ef a)
    simp only [ev]
    rfl
  have hact (a) (ha : a ∈ T) : pieceT Q (some F) u 1 (v a) = v (f a) := by
    rw [show v a = vertex Q z h a from rfl, action_vertex Q ef (hT.2.1 a ha).1]
    apply F58.ProjApi.cpfvtx_eq
    · rfl
    change -grp Q u (grp Q (z*h) (lam Q a)) = grp Q (z*h) (lam Q (cKb Q F a))
    rw [← frame_action Q z h u, (real_iff_partner Q hT).mp hr a ha, map_neg, neg_neg]
  have hk : σ ∈ piece Q (some F) u 1 := by
    apply (U09pAux.mem_orbit_iff _ _ _).mpr
    refine ⟨?_,hu ▸ hS⟩
    intro A hA
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
    have hs : (pair a).val ⊆ S := by
      rw [← hu]
      exact Finset.subset_biUnion_of_mem AtomOf.val (Finset.mem_image_of_mem pair ha)
    apply HXU06.U06oAux.pair_is_atom _ _ _ _ ((cpf_isComplex _ _).2 _ hS _ hs) (hact _ ha)
    exact (hact _ (hcl a ha)).trans (congrArg v (k_twice Q F a))
  have memS {A} (hA : A ∈ σ) {x} (hx : x ∈ A.val) : x ∈ S :=
    hu ▸ Finset.mem_biUnion.mpr ⟨A,hA,hx⟩
  have hsh : InSheet Q (g*b) σ := by
    intro A hA x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (memS hA hx)
    exact point_eq Q _ _ _ ef a
  refine ⟨σ,Finset.mem_filter.mpr ⟨hk,g,hg,hsh⟩,?_,
    (sheet_data Q hc (by simpa using hg : (g*b)*b⁻¹ ∈ parabolic Q.cs ↑L) hsh hk ef).2.2⟩
  ext a
  rw [mem_labels]
  constructor
  · rintro ⟨A,hA,x,hx,rfl⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (memS hA hx)
    exact ha
  · exact fun ha => ⟨pair a,Finset.mem_image_of_mem pair ha,v a,Finset.mem_insert_self ..,hv a⟩

lemma normalized_sum {T : Finset (Q.B →₀ ℝ)} (hT : T.Nonempty) (h : Q.G)
    (f : (Q.B →₀ ℝ) → Q.B →₀ ℝ) (x : Q.B →₀ ℝ) (hf : ∀ a ∈ T, grp Q h (f a) = x) :
    grp Q h (∑ a ∈ T, (T.card : ℝ)⁻¹ • f a) = x := by
  have hn : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_ne_zero
  rw [map_sum, Finset.sum_congr rfl (fun a ha => by rw [map_smul,hf a ha]),
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn, one_smul]

lemma fixed_P {F : Refl} {q : Q.B →₀ ℝ} {g₀ h : Q.G} {T : Finset (Q.B →₀ ℝ)}
    (he : FRC.Ell Q q g₀) (hr : THMT.RealCell Q F q g₀ h T) {a : Q.B →₀ ℝ}
    (ha : a ∈ T) : grp Q h (Pv Q F a) = Pv Q F a := by
  have hf := (conj_apply_iff Q h g₀ _ _).mp (hr.2.2 a ha).2
  exact geometricRepresentation_apply_injective Q.cs h (fixes_perp Q q _ h hr.1 ((he _).mp hf))

lemma single_labels (A : AtomOf (CPFVtx Q.B)) :
    THMT.labels Q {A} = A.val.image CPFVtx.root := by classical simp [THMT.labels]

lemma single_image {F : Refl} {z h : Q.G} {A : AtomOf (CPFVtx Q.B)}
    (hd : Describes Q F z h {A}) :
    (THMT.labels Q {A}).image (vertex Q z h) = A.val := by
  classical
  rw [single_labels, Finset.image_image]
  apply (Finset.image_congr (g := id) ?_).trans Finset.image_id
  exact fun x hx => ((hd A (Finset.mem_singleton_self A)).2 x hx).1.symm

lemma single_center {F : Refl} {z h : Q.G} {A : AtomOf (CPFVtx Q.B)}
    (hd : Describes Q F z h {A}) :
    (THMT.labels Q {A}).Nonempty ∧
    grp Q h (∑ a ∈ THMT.labels Q {A}, ((THMT.labels Q {A}).card : ℝ)⁻¹ • Mv Q F a) =
      THMT.vec Q z A := by
  have hv := vectors Q hd A (Finset.mem_singleton_self A)
  have hn : (THMT.labels Q {A}).Nonempty := by rw [single_labels]; exact hv.1.image _
  refine ⟨hn,normalized_sum Q hn h _ _ ?_⟩
  intro a ha
  rw [single_labels] at ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  exact (hv.2 x hx).symm

lemma unique_atom (cells : REA.REA_B) {F : Refl} {u b z : Q.G} {L : Finset Q.B}
    (hz : IsBlockMin Q L b z) (hc : IsCoreBlock Q F u 1 L b z) (hq : FRC.QJ0 Q F (qv Q L z))
    (he : FRC.Ell Q (qv Q L z) (vpr Q u z)) {A B : AtomOf (CPFVtx Q.B)}
    (hA : {A} ∈ Ublk Q F u 1 L b) (hB : {B} ∈ Ublk Q F u 1 L b)
    (hab : THMT.vec Q z A = THMT.vec Q z B) : A = B := by
  classical
  obtain ⟨h,hr,hd⟩ := forward Q hz hc hA
  obtain ⟨k,kr,kd⟩ := forward Q hz hc hB
  obtain ⟨an,ac⟩ := single_center Q hd
  obtain ⟨bn,bc⟩ := single_center Q kd
  obtain ⟨et,em⟩ := cells Q F _ _ h k hq he hr.1 kr.1 _ _ hr.2.1 kr.2.1 hr.2.2 kr.2.2
    (fun _ => ((THMT.labels Q {A}).card : ℝ)⁻¹) (fun _ => ((THMT.labels Q {B}).card : ℝ)⁻¹)
    (fun _ _ => inv_pos.mpr (by exact_mod_cast an.card_pos))
    (fun _ _ => inv_pos.mpr (by exact_mod_cast bn.card_pos)) (ac.trans (hab.trans bc.symm))
  have eqv (a) (ha : a ∈ THMT.labels Q {A}) : vertex Q z h a = vertex Q z k a := by
    apply congrArg (CPFVtx.mk a)
    rw [group_mul,group_mul]
    apply congrArg (grp Q z)
    rw [← Pv_add_Mv Q F a, map_add, map_add, fixed_P Q he hr ha,
      fixed_P Q he kr (et ▸ ha), em a ha]
  apply (show Function.Injective (@AtomOf.val (CPFVtx Q.B)) from fun ⟨_⟩ ⟨_⟩ e => congrArg _ e)
  calc
    A.val = _ := (single_image Q hd).symm
    _ = (THMT.labels Q {A}).image (vertex Q z k) := Finset.image_congr eqv
    _ = B.val := et ▸ single_image Q kd

end HXTLIFTAux

theorem TLIFT.unitProof_TLIFT : TLIFT.UNIT_TLIFT := by
  classical
  intro s₁ old _ cells _ Q F u L hn tb ht b z hz hc hnew
  have hq : FRC.QJ0 Q F (HXRF.qv Q L z) := by
    intro j hj
    rw [HXRF.U09b2Aux.pair_comm]
    exact s₁ Q F u L hn tb ht b z hz hc hnew j hj
  have he := HXTLIFTAux.elliptic Q z hn
  refine ⟨hq,he,?_,?_,?_,?_⟩
  · intro σ hs
    obtain ⟨h,hr,hd⟩ := HXTLIFTAux.forward Q hz hc hs
    exact ⟨h,hr,HXTLIFTAux.vectors Q hd⟩
  · intro h T hr
    obtain ⟨σ,hs,et,hd⟩ := HXTLIFTAux.backward Q hz hc hr
    exact ⟨σ,hs,et,HXTLIFTAux.vectors Q hd⟩
  · exact fun _ _ => HXTLIFTAux.unique_atom Q cells hz hc hq he
  · exact fun σ hs => HXTLIFTAux.old_iff Q old ht hz hs
