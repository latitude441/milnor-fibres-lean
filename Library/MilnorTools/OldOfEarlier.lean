/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PureMinusOne

@[expose] public section

/-!
# Old and new faces of a block, and the first block of a face

HAND PROOF. A block `b` has a representative `z` of least length `κ(b)`. The blocks are in an order in which a smaller `κ` comes first. A face of the block is old if it is a face of an earlier block. For a root `r`, the reflection neighbour is the block of `z t_r c⁻¹`; `q` is the vector `z⁻¹ e_L`, where `e_L` is a point of the closed chamber whose stabiliser is the parabolic subgroup of `L`.
(A) If `(r, q) < 0` for a positive root `r`, then `z r` is a negative root, because a positive root has a pairing `≥ 0` with `e_L`. So `z t_r` is shorter than `z`, and the neighbour has a smaller `κ`.
(B) A face `σ` is old exactly when there is a positive root `r`, orthogonal to the vectors of all the labels of `σ`, with `(r, q) < 0`. This is the criterion `new_iff_chamber` with its span condition written on the generators.
(C) If `r` is orthogonal to the vectors of `σ`, the reflection `t_r` fixes these vectors, so `σ` is also a face of the reflection neighbour (`partC1`). By (A) this neighbour is earlier, so each face that the two blocks have in common is old.
(D) `σ` is new in `b` exactly when `b` has the least `κ` among the blocks that contain `σ`. If another block with `σ` has a smaller `κ`, it is earlier and `σ` is old. If `b` has the least `κ` and `σ` is old, (B) and (C) give a neighbour with `σ` and with a smaller `κ`, which is a contradiction. Two such blocks have the same place in the order, so they are the same block up to the parabolic subgroup.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace OWNB

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The vector `r` is orthogonal to the label vectors `λ_a` of all labels `a` of the face `σ`. -/
def OrthTo (Q : CoxFactor) (r : Q.B →₀ ℝ) (σ : Finset (AtomOf (CPFVtx Q.B))) : Prop :=
  ∀ A ∈ σ, ∀ x ∈ A.val, bf Q r (lam Q x.root) = 0

/-- A representative of the reflection neighbour `β_r`: the block of `z t_r c_w⁻¹`. -/
noncomputable def nbr (Q : CoxFactor) (z : Q.G) (r : Q.B →₀ ℝ) : Q.G :=
  z * rootRefl Q.cs r * (cw Q)⁻¹

/-- (A) descent. -/
def OWN_A : Prop :=
  ∀ (Q : CoxFactor) (L : Finset Q.B) (b z : Q.G), IsBlockMin Q L b z →
    ∀ r ∈ positiveRoots Q.cs, bf Q r (qv Q L z) < 0 → kap Q L (nbr Q z r) < kap Q L b

/-- (B) the old part of a block is the union of its reflection cuts. -/
def OWN_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ), IsBlockOrder Q L tb →
    ∀ b z, IsBlockMin Q L b z → ∀ σ ∈ Ublk Q F u 1 L b,
      (σ ∈ Oblk Q F u 1 L tb b ↔ ∃ r ∈ positiveRoots Q.cs, bf Q r (qv Q L z) < 0 ∧ OrthTo Q r σ)

/-- (C) a cut lies in the reflection neighbour, and the overlap with a reflection neighbour is old. -/
def OWN_C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ), IsBlockOrder Q L tb →
    ∀ b z, IsBlockMin Q L b z → ∀ σ ∈ Ublk Q F u 1 L b, ∀ r ∈ positiveRoots Q.cs, bf Q r (qv Q L z) < 0 →
      (OrthTo Q r σ → σ ∈ Ublk Q F u 1 L (nbr Q z r)) ∧
        (σ ∈ Ublk Q F u 1 L (nbr Q z r) → σ ∈ Oblk Q F u 1 L tb b)

/-- `Q_L b` contains `σ` and has the least `κ` among the blocks that contain `σ`. -/
def IsOwner (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (σ : Finset (AtomOf (CPFVtx Q.B))) (b : Q.G) : Prop :=
  σ ∈ Ublk Q F u 1 L b ∧ ∀ b', σ ∈ Ublk Q F u 1 L b' → kap Q L b ≤ kap Q L b'

def OWN_D : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (σ : Finset (AtomOf (CPFVtx Q.B))),
    (∀ tb, IsBlockOrder Q L tb → ∀ b, σ ∈ Ublk Q F u 1 L b → (σ ∉ Oblk Q F u 1 L tb b ↔ IsOwner Q F u L σ b)) ∧
      ∀ b b', IsOwner Q F u L σ b → IsOwner Q F u L σ b' → b' * b⁻¹ ∈ F16.parabolic Q.cs ↑L

def UNIT_OWNB : Prop := OWN_A ∧ OWN_B ∧ OWN_C ∧ OWN_D

end OWNB

namespace HXOWNBAux

open F1 F16 F18 HXRF OWNB

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor)

theorem eL_chamber (L : Finset Q.B) : eL Q L ∈ F8.closedChamber Q.M := by
  intro i
  change 0 ≤ bf Q (simpleRoot i) (eL Q L)
  rw [HXRF.LD4Aux.U09b2Aux.pair_comm,eL_pair Q L (HXRF.LD4Aux.U09b2Aux.omega_exists Q)]
  split <;> norm_num

theorem eL_fix (L : Finset Q.B) (g : Q.G) : grp Q g (eL Q L) = eL Q L ↔ g ∈ parabolic Q.cs ↑L := by
  have hh := F9.Glue.fix_iff_mem_parabolic Q.cs (eL_chamber Q L) g
  have he : F9.wallIndices Q.M (eL Q L) = (↑L : Set Q.B) := by
    ext j
    change bf Q (simpleRoot j) (eL Q L) = 0 ↔ j ∈ L
    rw [HXRF.LD4Aux.U09b2Aux.pair_comm,eL_pair Q L (HXRF.LD4Aux.U09b2Aux.omega_exists Q)]
    by_cases hj : j ∈ L <;> simp [hj]
  rwa [he] at hh

theorem pair_move (z : Q.G) (r y : Q.B →₀ ℝ) : bf Q r (grp Q z⁻¹ y) = bf Q (grp Q z r) y := by
  have h := F16.Glue.geometricForm_geometricRepresentation Q.cs z r (grp Q z⁻¹ y)
  change bf Q (grp Q z r) (grp Q z (grp Q z⁻¹ y)) = bf Q r (grp Q z⁻¹ y) at h
  rw [← h]
  exact congrArg (bf Q (grp Q z r)) (F16.Glue.geometricRepresentation_apply_inv_apply Q.cs z y)

theorem shorter (L : Finset Q.B) (z : Q.G) {r : Q.B →₀ ℝ} (hr : r ∈ positiveRoots Q.cs)
    (hq : bf Q r (qv Q L z) < 0) : Q.cs.length (z * rootRefl Q.cs r) < Q.cs.length z := by
  obtain ⟨w,i,he,hw⟩ : ∃ w i, grp Q w (simpleRoot i) = r ∧ rootRefl Q.cs r = w * Q.cs.simple i * w⁻¹ := by
    obtain ⟨w₀,i₀,he₀⟩ := hr.1
    have hex : ∃ t : Q.G, IsRootReflection Q.cs r t := ⟨w₀ * Q.cs.simple i₀ * w₀⁻¹, w₀, i₀, he₀, rfl⟩
    obtain ⟨w,i,h1,h2⟩ := Classical.epsilon_spec hex
    exact ⟨w,i,h1,h2⟩
  have hn : F8.IsNonpos (grp Q z r) := by
    rcases (F8.root_nonneg_or_nonpos Q.cs _ (F16.Glue.geometricRepresentation_mem_roots Q.cs z hr.1)).1 with hp | hn
    · exfalso
      have hnn : 0 ≤ bf Q (grp Q z r) (eL Q L) := by
        change 0 ≤ F8.CoxeterMatrix.geometricForm Q.M _ _
        rw [F8.CH.form_eq_sum]
        exact Finset.sum_nonneg (fun k _ => mul_nonneg (hp k) (eL_chamber Q L k))
      unfold qv at hq
      rw [pair_move] at hq
      linarith
    · exact hn
  rw [hw]
  exact HXRF.LD4Aux.U04Aux.reflection_shortens Q z w i (he ▸ hr.2) (he ▸ hn)

theorem partA : OWN_A := by
  intro Q L b z hz r hr hq
  have hle : kap Q L (nbr Q z r) ≤ Q.cs.length (z * rootRefl Q.cs r) := by
    apply Nat.sInf_le
    exact ⟨1, (parabolic Q.cs ↑L).one_mem, by simp [nbr, mul_assoc]⟩
  exact hle.trans_lt ((shorter Q L z hr hq).trans_eq hz.2)

theorem new_iff (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (ho : IsBlockOrder Q L tb)
    (b z : Q.G) (hz : IsBlockMin Q L b z) {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u 1 L b) :
    σ ∉ Kbefore Q F u 1 L tb b ↔ ∀ r ∈ positiveRoots Q.cs, OrthTo Q r σ → 0 ≤ bf Q r (qv Q L z) := by
  have h : σ ∉ Kbefore Q F u 1 L tb b ↔ ∀ r ∈ positiveRoots Q.cs,
      (∀ y ∈ Submodule.span ℝ {y | ∃ a ∈ σ, ∃ x ∈ a.val, lam Q x.root = y}, bf Q r y = 0) →
        0 ≤ bf Q r (qv Q L z) :=
    HXRF.U04Aux.new_iff_chamber Q F u L tb b z ho hz hσ (eL Q L) (eL_chamber Q L) (eL_fix Q L)
  rw [h]
  refine forall₂_congr fun r _ => imp_congr_left ⟨fun H A hA x hx => H _ (Submodule.subset_span ⟨A,hA,x,hx,rfl⟩), fun H y hy => ?_⟩
  suffices Submodule.span ℝ {y | ∃ a ∈ σ, ∃ x ∈ a.val, lam Q x.root = y} ≤
      LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M r) from this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨A,hA,x,hx,rfl⟩
  exact H A hA x hx

theorem mem_O (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b : Q.G)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u 1 L b) :
    σ ∈ Oblk Q F u 1 L tb b ↔ σ ∈ Kbefore Q F u 1 L tb b := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hσ,h⟩⟩

theorem old_of_earlier (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b b' : Q.G) (hlt : tb b' < tb b)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u 1 L b) (hσ' : σ ∈ Ublk Q F u 1 L b') :
    σ ∈ Oblk Q F u 1 L tb b := by
  classical
  obtain ⟨hk,hb⟩ := Finset.mem_filter.mp hσ'
  exact Finset.mem_filter.mpr ⟨hσ, Finset.mem_filter.mpr ⟨hk, b', hlt, hb⟩⟩

theorem partB : OWN_B := by
  classical
  intro Q F u L tb ho b z hz σ hσ
  rw [mem_O Q F u L tb b hσ, ← not_iff_not, new_iff Q F u L tb ho b z hz hσ]
  push Not
  exact ⟨fun h r hr hq hor => absurd (h r hr hor) (not_le.mpr hq), fun h r hr hor => not_lt.mp fun hq => h r hr hq hor⟩

theorem partC1 (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
    (b z : Q.G) (hz : IsBlockMin Q L b z) {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ Ublk Q F u 1 L b)
    {r : Q.B →₀ ℝ} (hr : r ∈ positiveRoots Q.cs) (hor : OrthTo Q r σ) : σ ∈ Ublk Q F u 1 L (nbr Q z r) := by
  classical
  obtain ⟨hk,g,hg,hs⟩ := Finset.mem_filter.mp hσ
  obtain ⟨g₀,hg₀,hz₀⟩ := hz.1
  refine Finset.mem_filter.mpr ⟨hk, g * g₀⁻¹,
    (parabolic Q.cs ↑L).mul_mem hg ((parabolic Q.cs ↑L).inv_mem hg₀), ?_⟩
  have hcc : cw Q * cw Q = 1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hci : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_left hcc
  intro A hA x hx
  have hfix : grp Q (rootRefl Q.cs r) (lam Q x.root) = lam Q x.root := by
    have h := F44.Vert.rootRefl_apply Q.cs hr.1 (lam Q x.root)
    have h0 := hor A hA x hx
    unfold bf at h0
    change grp Q (rootRefl Q.cs r) (lam Q x.root) = _ at h
    rw [h, h0]
    simp
  have hword : g * g₀⁻¹ * nbr Q z r = (g * b) * (cw Q * (rootRefl Q.cs r * cw Q)) := by
    simp [nbr, hz₀, hci, mul_assoc]
  rw [hword, hs A hA x hx]
  have hx1 : grp Q (cw Q * (rootRefl Q.cs r * cw Q)) (xv Q.chi x.root) = xv Q.chi x.root := by
    rw [HXRF.LD4Aux.U09b2Aux.group_mul, HXRF.LD4Aux.U09b2Aux.group_mul]
    change grp Q (cw Q) (grp Q (rootRefl Q.cs r) (lam Q x.root)) = _
    rw [hfix]
    change grp Q (cw Q) (grp Q (cw Q) (xv Q.chi x.root)) = _
    rw [← HXRF.LD4Aux.U09b2Aux.group_mul, hcc]
    exact F16.Glue.geometricRepresentation_one_apply Q.cs _
  rw [HXRF.LD4Aux.U09b2Aux.group_mul Q (g * b), hx1]

theorem partC : OWN_C := by
  intro Q F u L tb ho b z hz σ hσ r hr hq
  exact ⟨partC1 Q F u L b z hz hσ hr, fun h => old_of_earlier Q F u L tb b _ (ho.2 _ _ (partA Q L b z hz r hr hq)) hσ h⟩

theorem exists_min (L : Finset Q.B) (b : Q.G) : ∃ z, IsBlockMin Q L b z := by
  let S : Set ℕ := {n | ∃ g ∈ parabolic Q.cs ↑L, Q.cs.length (g*b*cw Q) = n}
  have hS : S.Nonempty := ⟨_,1,(parabolic Q.cs ↑L).one_mem,rfl⟩
  obtain ⟨g,hg,hl⟩ := Nat.sInf_mem hS
  exact ⟨_,⟨g,hg,rfl⟩,hl⟩

theorem new_of_owner (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (ho : IsBlockOrder Q L tb)
    (b : Q.G) {σ : Finset (AtomOf (CPFVtx Q.B))} (h : IsOwner Q F u L σ b) : σ ∉ Oblk Q F u 1 L tb b := by
  obtain ⟨z,hz⟩ := exists_min Q L b
  rw [partB Q F u L tb ho b z hz σ h.1]
  rintro ⟨r,hr,hq,hor⟩
  exact absurd (h.2 _ (partC1 Q F u L b z hz h.1 hr hor)) (not_le.mpr (partA Q L b z hz r hr hq))

theorem owner_unique (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (ho : IsBlockOrder Q L tb)
    {b b' : Q.G} {σ : Finset (AtomOf (CPFVtx Q.B))} (h : σ ∈ Ublk Q F u 1 L b) (h' : σ ∈ Ublk Q F u 1 L b')
    (hn : σ ∉ Oblk Q F u 1 L tb b) (hn' : σ ∉ Oblk Q F u 1 L tb b') : tb b = tb b' := by
  rcases lt_trichotomy (tb b) (tb b') with hl | he | hl
  · exact absurd (old_of_earlier Q F u L tb b' b hl h' h) hn'
  · exact he
  · exact absurd (old_of_earlier Q F u L tb b b' hl h h') hn

theorem partD : OWN_D := by
  classical
  intro Q F u L σ
  constructor
  · intro tb ho b hσ
    refine ⟨fun hn => ⟨hσ, ?_⟩, new_of_owner Q F u L tb ho b⟩
    intro b' hb'
    by_contra hlt
    exact hn (old_of_earlier Q F u L tb b b' (ho.2 _ _ (not_le.mp hlt)) hσ hb')
  · intro b b' h h'
    obtain ⟨tb,ho⟩ := HXRF.U04Aux.exists_block_order Q L
    exact (ho.1 b b').mp (owner_unique Q F u L tb ho h.1 h'.1 (new_of_owner Q F u L tb ho b h) (new_of_owner Q F u L tb ho b' h'))

end HXOWNBAux

theorem OWNB.unitProof_OWNB : OWNB.UNIT_OWNB := by
  exact ⟨HXOWNBAux.partA, HXOWNBAux.partB, HXOWNBAux.partC, HXOWNBAux.partD⟩
