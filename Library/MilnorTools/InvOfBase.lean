/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.IsCoord
public import Library.MilnorTools.MutMMutM

@[expose] public section

/-!
# Twists keep the coordinates, and the space of stability conditions is connected

HAND PROOF. First part. `S = (S_a)` is a collection of objects, `Φ` the twist in `S_a`, and `q` a family of coordinates on the collections that can be reached from `S` by simple tilts; `q` follows the mutation rule under a forward tilt and does not change under isomorphisms (`QRule`).
(1) `dt_zero`, `dt_one`: the twist triangle of `E` has the sum of the spaces `Hom(S_a[n], E) ⊗ S_a[n]` as first term. So `ΦE = E` if all these spaces are `0`, and `ΦE` is the cone of a nonzero map `S_a[m] → E` if there is one dimension, in one degree `m`.
(2) `tw_bwd`: let `Z` be the backward tilt of `S` at `a`. Then `ΦS` is the backward tilt of `Z` at `a`. For `a` itself, `Φ S_a = S_a[-2]`. For `j ≠ a` there are three cases: `Hom(S_a, S_j[*])` is `0`, or has one dimension in degree `1`, or one in degree `2`. In each case the triangle of (1) is the triangle of the tilt, because two nonzero maps in a space
of dimension one have isomorphic cones (`cone_uniq`, `mid_uniq`).
(3) `act_fwd`, `act_bwd`, `act_vRe`, `act_rch`: a linear triangulated equivalence keeps tilts, the matrix of the dimensions and reachability. `inv_of_base`: so if `Φ` keeps the coordinates of `S`, it keeps the coordinates of each reachable collection, by induction on the tilts; a backward tilt is treated as the inverse of a forward one, and the mutation is injective (`mutT_inj`).
(4) `inv_twist`: by (2) `S` comes from `ΦS` by two forward tilts at `a`. The two mutations at `a` cancel, so `ΦS` has the coordinates of `S`, and (3) applies. `inv_gen`: the same for products and inverses of twists, by induction; for the inverse it uses that reachability is symmetric (`rch_symm`).

Second part. `Cell X` is the set of the stability conditions whose objects of phase `≥ 0` are the class `Up X 0`.
(5) `cell_of`: if `Hrt X` is the class of the phases in `[-α, 1 - α)` for `τ` and the charges of the `X_i` are in the half plane `0 ≤ arg < π`, then no factor has a negative phase, because its charge would have a negative imaginary part. So `τ ∈ Cell X`. `section_ex`, `cell_conn`: by `S1` each point of the product of the half planes is the charge of exactly one point of
`Cell X`, and by the local coordinates `S5` and `cell_of` this section is continuous. So `Cell X` is the continuous image of a convex set, and it is connected.
(6) `Turned.semi`, `Turned.cell`, `touch`: turn only the charge of `X_k` a little, to `1 - ti` with `0 < t < 1`, and let the other charges be `i`. The real part and the imaginary part plus `t` times the real part of the charge count the factors `X_k` and the other factors. With these two numbers `X_k` stays semistable, with a phase in `[-α, 0)`, and the turned condition is in the cell of
the forward tilt `Y` at `k`. For `t → 0` it tends to a point of `Cell X`. So `Cell X` has a point in the closure of `Cell Y`.
(7) `connected`: two connected sets, one with a point in the closure of the other, have a connected union (`union_conn`). By induction on the tilts each reachable cell is in one connected set with `Cell S`; as each stability condition is in a reachable cell, the space is connected. `g11` is the case of the derived category of a finite quiver.

FIDELITY. This is a support file. It states no printed result. The hypotheses of `connected` and `g11` (`S1`, `S5`, and for `g11` also `K2`, `K3b`, `G2a`, `G5b`) are named statements that other files prove or assume; they are not proved here.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace INVAR

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD CLCHART Topology Filter

open KTWIST (TwGen Aut3 Sph3 Dt hd)

open VIII10C.DG (DQ IsSimpleAt Stab)

open scoped ZeroObject

universe v u w

section Tw

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

section One

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] {S E F : C} {η : E ⟶ F}

theorem dt_zero (D : Dt S E F η) (h : ∀ n, hd S E n = 0) : Nonempty (E ≅ F) := by
  have hJ : IsEmpty D.J := ⟨fun p => D.ne p (by have := D.fin (D.r p); exact KTWIST.zero_of_hd (h _) _)⟩
  have hX : IsZero D.X := (IsZero.iff_id_eq_zero _).2 (by rw [← D.hs]; simp)
  exact Tri.iso₂₃ ⟨D.ev, η, D.δ, D.tri⟩ hX

theorem dt_one (D : Dt S E F η) (m : ℤ) (h : ∀ n, hd S E n = if n = m then 1 else 0) :
    ∃ (u : S⟦m⟧ ⟶ E) (v : F ⟶ S⟦m⟧⟦(1:ℤ)⟧), u ≠ 0 ∧ Triangle.mk u η v ∈ distTriang C := by
  have hr : ∀ p, D.r p = m := fun p => by
    by_contra hp
    have h1 := h (D.r p)
    rw [ite_eq_right hp] at h1
    exact D.ne p (by have := D.fin (D.r p); exact KTWIST.zero_of_hd h1 _)
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 ((D.cnt m).trans (by rw [h, ite_eq_left rfl]))
  have hall : ∀ q, q = p := fun q => by
    have : q ∈ Finset.univ.filter fun p => D.r p = m := by simp [hr q]
    rw [hp] at this; simpa using this
  have hs : D.π p ≫ D.ι p = 𝟙 D.X := by
    rw [← D.hs, Finset.sum_eq_single p (fun q _ hq => absurd (hall q) hq) (by simp)]
  let e : S⟦m⟧ ≅ D.X := (eqToIso (by rw [hr p])) ≪≫ (⟨D.ι p, D.π p, D.h1 p, hs⟩ : S⟦D.r p⟧ ≅ D.X)
  refine ⟨e.hom ≫ D.ev, D.δ ≫ e.inv⟦(1:ℤ)⟧', fun h0 => D.ne p ?_, ?_⟩
  · have : D.ev = 0 := by rw [← cancel_epi e.hom, h0, comp_zero]
    rw [this, comp_zero]
  · refine isomorphic_distinguished _ D.tri _ (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_)
    simp [← Functor.map_comp]

/-- two nonzero maps of a space of dimension 1 have isomorphic cones -/
theorem cone_uniq {P E F F' : C} (h1 : Module.finrank ℂ (P ⟶ E) = 1) {u u' : P ⟶ E} (hu : u ≠ 0) (hu' : u' ≠ 0) {f : E ⟶ F} {g : F ⟶ P⟦(1:ℤ)⟧} {f' : E ⟶ F'} {g' : F' ⟶ P⟦(1:ℤ)⟧}
    (H : Triangle.mk u f g ∈ distTriang C) (H' : Triangle.mk u' f' g' ∈ distTriang C) : Nonempty (F ≅ F') := by
  obtain ⟨t, ht⟩ := span1 h1 hu u'
  have ht0 : t ≠ 0 := by rintro rfl; exact hu' (by rw [ht, zero_smul])
  let e : P ≅ P := ⟨t • 𝟙 P, t⁻¹ • 𝟙 P, by simp [smul_smul, ht0], by simp [smul_smul, ht0]⟩
  exact ⟨(Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ H' H e (Iso.refl _) (by simp [e, ht]))).symm⟩

/-- the same for the middle object and the third maps -/
theorem mid_uniq {A E E' D : C} (h1 : Module.finrank ℂ (D ⟶ A⟦(1:ℤ)⟧) = 1) {f : A ⟶ E} {g : E ⟶ D} {h : D ⟶ A⟦(1:ℤ)⟧} {f' : A ⟶ E'} {g' : E' ⟶ D} {h' : D ⟶ A⟦(1:ℤ)⟧}
    (hu : h ≠ 0) (hu' : h' ≠ 0) (H : Triangle.mk f g h ∈ distTriang C) (H' : Triangle.mk f' g' h' ∈ distTriang C) : Nonempty (E ≅ E') := by
  obtain ⟨e⟩ := cone_uniq h1 hu hu' (rot_of_distTriang _ (rot_of_distTriang _ H)) (rot_of_distTriang _ (rot_of_distTriang _ H'))
  exact ⟨(shiftFunctor C (1:ℤ)).preimageIso e⟩

end One

variable {B : Type w}

/-- the numbers `dim Hom(S_a, S_j[m])` that the proof uses (K3 (b)): all Hom spaces are finite-dimensional, `S_a` is 3-spherical, and for `j ≠ a` there is at most one dimension, in degree 1 or 2 -/
def HomNum (S : B → C) (a : B) : Prop := (∀ E F : C, Module.Finite ℂ (E ⟶ F)) ∧ Sph3 (S a) ∧ ∀ j ≠ a,
  (∀ m : ℤ, m ≠ 1 → m ≠ 2 → Module.finrank ℂ (S a ⟶ (S j)⟦m⟧) = 0) ∧ Module.finrank ℂ (S a ⟶ (S j)⟦(1:ℤ)⟧) + Module.finrank ℂ (S a ⟶ (S j)⟦(2:ℤ)⟧) ≤ 1

theorem hz_fr {E F : C} [Module.Finite ℂ (E ⟶ F)] (h : Module.finrank ℂ (E ⟶ F) = 0) : HZ E F := fun f => by
  have : Subsingleton (E ⟶ F) := Module.finrank_zero_iff.1 h
  exact Subsingleton.elim _ _

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

theorem hd_num (S E : C) (n m : ℤ) (h : n + m = 0) : hd S E n = Module.finrank ℂ (S ⟶ E⟦m⟧) := by
  have h1 := (KTWIST.shE' S E n m 0 h).finrank_eq
  rw [hd, h1]
  exact finrank_iso (sh0 S) (Iso.refl _)

variable {S Z : B → C} {a : B} {Φ : C ⥤ C}

/-- **G2 (b) at `S`, for the twist itself.** If `Z` is the backward tilt of `S` at `a` and `Φ` is the twist in `S_a`, then `Φ S` is the backward tilt of `Z` at `a`. -/
theorem tw_bwd (hN : HomNum S a) (hΦ : IsTwist (S a) Φ) (hZ : Bwd S a Z) : Bwd Z a (fun i => Φ.obj (S i)) := by
  obtain ⟨hF, hS, hj⟩ := hN
  obtain ⟨-, -, -, η, hη⟩ := hΦ
  obtain ⟨⟨eZ⟩, hZ⟩ := hZ
  have D : ∀ E, Nonempty (Dt (S a) E (Φ.obj E) (η.app E)) := fun E => KTWIST.exists_dt (hη E)
  refine ⟨?_, fun j hja => ?_⟩
  · obtain ⟨e⟩ := (D (S a)).some.at_self hS
    exact ⟨e ≪≫ (shc (S a) (by norm_num : (-1:ℤ) + -1 = -2)).symm ≪≫ shi (-1) eZ.symm⟩
  obtain ⟨h0, h12⟩ := hj j hja
  obtain ⟨Dj⟩ := D (S j)
  have hnum : ∀ n, hd (S a) (S j) n = Module.finrank ℂ (S a ⟶ (S j)⟦-n⟧) := fun n => hd_num _ _ _ _ (by ring)
  have hof2 : HZ (S a) ((S j)⟦(2:ℤ)⟧) → HZ (Z a) ((S j)⟦(1:ℤ)⟧) := fun h => ((hz_sh (n := -1) (a := 2) (b := 1) (by norm_num)).2 h).isoL eZ
  rcases hZ j hja with ⟨hz1, ⟨e⟩⟩ | ⟨h1, f, g, c, hc, H⟩
  · have e1 : Module.finrank ℂ (S a ⟶ (S j)⟦(1:ℤ)⟧) = 0 := by
      have : Subsingleton (S a ⟶ (S j)⟦(1:ℤ)⟧) := ⟨fun x y => (hz1 x).trans (hz1 y).symm⟩
      exact Module.finrank_zero_of_subsingleton
    by_cases e2 : Module.finrank ℂ (S a ⟶ (S j)⟦(2:ℤ)⟧) = 0
    · have := hF (S a) ((S j)⟦(2:ℤ)⟧)
      obtain ⟨e'⟩ := dt_zero Dj fun n => by
        rw [hnum]
        by_cases n1 : -n = 1
        · rw [n1, e1]
        by_cases n2 : -n = 2
        · rw [n2, e2]
        exact h0 _ n1 n2
      exact .inl ⟨(hof2 (hz_fr e2)).isoR (shi 1 e), ⟨e'.symm ≪≫ e.symm⟩⟩
    · have e2 : Module.finrank ℂ (S a ⟶ (S j)⟦(2:ℤ)⟧) = 1 := by omega
      obtain ⟨u, v, hu, H⟩ := dt_one Dj (-2) fun n => by
        rw [hnum]
        by_cases n1 : -n = 1
        · rw [n1, e1, ite_eq_right (by omega)]
        by_cases n2 : -n = 2
        · rw [n2, e2, ite_eq_left (by omega)]
        rw [h0 _ n1 n2, ite_eq_right (by omega)]
      let κ : Z a ≅ (S a)⟦(-2:ℤ)⟧⟦(1:ℤ)⟧ := eZ ≪≫ (shc (S a) (by norm_num : (-2:ℤ) + 1 = -1)).symm
      refine .inr ⟨?_, _, _, _, ?_, tri_isoT (rot_of_distTriang _ H) e (Iso.refl _) κ⟩
      · rw [← e2, (KTWIST.shE'' (S a) (S j) 2 (-1) 1 (by norm_num)).finrank_eq]
        exact finrank_iso eZ (shi 1 e)
      · intro h
        apply hu
        have h' : κ.hom ≫ (-(u⟦(1:ℤ)⟧')) ≫ e.inv⟦(1:ℤ)⟧' = 0 := h
        have h2 : -(u⟦(1:ℤ)⟧') = 0 := by
          rw [← cancel_epi κ.hom, ← cancel_mono (e.inv⟦(1:ℤ)⟧'), Category.assoc, h']; simp
        exact (shiftFunctor C (1:ℤ)).map_injective (by rw [Functor.map_zero]; exact neg_eq_zero.1 h2)
  · have e2 : Module.finrank ℂ (S a ⟶ (S j)⟦(2:ℤ)⟧) = 0 := by omega
    have := hF (S a) ((S j)⟦(2:ℤ)⟧)
    have := hF (S a) ((S a)⟦(2:ℤ)⟧)
    refine .inl ⟨?_, ?_⟩
    · have t : Tri ((S j)⟦(2:ℤ)⟧) ((Z j)⟦(2:ℤ)⟧) ((S a)⟦(2:ℤ)⟧) := Tri.shift ⟨f, g, c, H⟩ 2
      have h3 : HZ (S a) ((Z j)⟦(2:ℤ)⟧) := t.hzR (hz_fr e2) (hz_fr (by rw [hS 2]; norm_num))
      exact ((hz_sh (n := -1) (a := 2) (b := 1) (by norm_num)).2 h3).isoL eZ
    · obtain ⟨u, v, hu, H1⟩ := dt_one Dj (-1) fun n => by
        rw [hnum]
        by_cases n1 : -n = 1
        · rw [n1, h1, ite_eq_left (by omega)]
        by_cases n2 : -n = 2
        · rw [n2, e2, ite_eq_right (by omega)]
        rw [h0 _ n1 n2, ite_eq_right (by omega)]
      let κ : S a ≅ (S a)⟦(-1:ℤ)⟧⟦(1:ℤ)⟧ := (shiftNegShift (S a) (1:ℤ)).symm
      refine mid_uniq h1 ?_ hc (tri_isoT (rot_of_distTriang _ H1) (Iso.refl _) (Iso.refl _) κ) H
      intro h
      have h' : κ.hom ≫ (-(u⟦(1:ℤ)⟧')) ≫ (Iso.refl (S j)).inv⟦(1:ℤ)⟧' = 0 := h
      have h2 : -(u⟦(1:ℤ)⟧') = 0 := by
        rw [← cancel_epi κ.hom]; simpa using h'
      exact hu ((shiftFunctor C (1:ℤ)).map_injective (by rw [Functor.map_zero]; exact neg_eq_zero.1 h2))

section Act

variable {X Y Y' S' : B → C} {k : B}

/-- a `ℂ`-linear triangulated equivalence, on maps to a shift -/
theorem act_fr (h : Aut3 Φ) (E F : C) (n : ℤ) : Module.finrank ℂ (Φ.obj E ⟶ (Φ.obj F)⟦n⟧) = Module.finrank ℂ (E ⟶ F⟦n⟧) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  let e : (E ⟶ F⟦n⟧) ≃ₗ[ℂ] (Φ.obj E ⟶ Φ.obj (F⟦n⟧)) := LinearEquiv.ofBijective (Functor.mapLinearMap ℂ Φ) ⟨Φ.map_injective, Φ.map_surjective⟩
  rw [e.finrank_eq]
  exact finrank_iso (Iso.refl _) ((Φ.commShiftIso n).app F).symm

theorem act_hz (h : Aut3 Φ) (E F : C) (n : ℤ) (h0 : HZ E (F⟦n⟧)) : HZ (Φ.obj E) ((Φ.obj F)⟦n⟧) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  refine HZ.isoR (D := Φ.obj (F⟦n⟧)) (fun f => ?_) ((Φ.commShiftIso n).app F).symm
  obtain ⟨g, rfl⟩ := Φ.map_surjective f
  rw [h0 g, Φ.map_zero]

theorem act_tri (h : Aut3 Φ) {A E D : C} {a : A ⟶ E} {b : E ⟶ D} {c : D ⟶ A⟦(1:ℤ)⟧} (hc : c ≠ 0) (H : Triangle.mk a b c ∈ distTriang C) :
    ∃ (a' : Φ.obj A ⟶ Φ.obj E) (b' : Φ.obj E ⟶ Φ.obj D) (c' : Φ.obj D ⟶ (Φ.obj A)⟦(1:ℤ)⟧), c' ≠ 0 ∧ Triangle.mk a' b' c' ∈ distTriang C := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  refine ⟨Φ.map a, Φ.map b, Φ.map c ≫ (Φ.commShiftIso (1:ℤ)).hom.app A, fun h0 => hc (Φ.map_injective ?_), Φ.map_distinguished _ H⟩
  rw [← cancel_mono ((Φ.commShiftIso (1:ℤ)).hom.app A), h0, Φ.map_zero, zero_comp]

theorem act_sh (h : Aut3 Φ) {E F : C} (n : ℤ) (e : E ≅ F⟦n⟧) : Nonempty (Φ.obj E ≅ (Φ.obj F)⟦n⟧) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  exact ⟨Φ.mapIso e ≪≫ (Φ.commShiftIso n).app F⟩

theorem act_fwd (h : Aut3 Φ) (H : Fwd X k Y) : Fwd (fun i => Φ.obj (X i)) k (fun i => Φ.obj (Y i)) := by
  refine ⟨act_sh h 1 H.1.some, fun j hj => ?_⟩
  rcases H.2 j hj with ⟨h1, ⟨e⟩⟩ | ⟨h1, a, b, c, hc, h2⟩
  · exact .inl ⟨act_hz h _ _ 1 h1, ⟨Φ.mapIso e⟩⟩
  · exact .inr ⟨(act_fr h _ _ 1).trans h1, act_tri h hc h2⟩

theorem act_bwd (h : Aut3 Φ) (H : Bwd X k Y) : Bwd (fun i => Φ.obj (X i)) k (fun i => Φ.obj (Y i)) := by
  refine ⟨act_sh h (-1) H.1.some, fun j hj => ?_⟩
  rcases H.2 j hj with ⟨h1, ⟨e⟩⟩ | ⟨h1, a, b, c, hc, h2⟩
  · exact .inl ⟨act_hz h _ _ 1 h1, ⟨Φ.mapIso e⟩⟩
  · exact .inr ⟨(act_fr h _ _ 1).trans h1, act_tri h hc h2⟩

theorem act_vM (h : Aut3 Φ) (X : B → C) : vM (fun i => Φ.obj (X i)) = vM X := by
  funext i j
  simp only [vM, act_fr h]

theorem act_rch (h : Aut3 Φ) (H : Rch S Y) : Rch (fun i => Φ.obj (S i)) (fun i => Φ.obj (Y i)) := by
  induction H with
  | base e => exact .base fun i => ⟨Φ.mapIso (e i).some⟩
  | fwd _ h1 ih => exact .fwd ih (act_fwd h h1)
  | bwd _ h1 ih => exact .bwd ih (act_bwd h h1)

theorem fwd_iso (H : Fwd X k Y) (e : ∀ i, Nonempty (Y' i ≅ Y i)) : Fwd X k Y' := by
  refine ⟨⟨(e k).some ≪≫ H.1.some⟩, fun j hj => ?_⟩
  rcases H.2 j hj with ⟨h1, ⟨e1⟩⟩ | ⟨h1, a, b, c, hc, h2⟩
  · exact .inl ⟨h1, ⟨(e j).some ≪≫ e1⟩⟩
  · exact .inr ⟨h1, _, _, _, by simpa using hc, tri_isoT h2 (Iso.refl _) (e j).some (Iso.refl _)⟩

theorem bwd_iso (H : Bwd X k Y) (e : ∀ i, Nonempty (Y' i ≅ Y i)) : Bwd X k Y' := by
  refine ⟨⟨(e k).some ≪≫ H.1.some⟩, fun j hj => ?_⟩
  rcases H.2 j hj with ⟨h1, ⟨e1⟩⟩ | ⟨h1, a, b, c, hc, h2⟩
  · exact .inl ⟨h1, ⟨(e j).some ≪≫ e1⟩⟩
  · exact .inr ⟨h1, _, _, _, by simpa using hc, tri_isoT h2 (Iso.refl _) (e j).some (Iso.refl _)⟩

theorem rch_iso (H : Rch S Y) (e : ∀ i, Nonempty (Y' i ≅ Y i)) : Rch S Y' := by
  cases H with
  | base h => exact .base fun i => ⟨(e i).some ≪≫ (h i).some⟩
  | fwd h1 h2 => exact .fwd h1 (fwd_iso h2 e)
  | bwd h1 h2 => exact .bwd h1 (bwd_iso h2 e)

theorem rch_trans (H : Rch S X) (H' : Rch X Y) : Rch S Y := by
  induction H' with
  | base h => exact rch_iso H h
  | fwd _ h1 ih => exact .fwd ih h1
  | bwd _ h1 ih => exact .bwd ih h1

/-- if all members reachable from `S` are simple-minded, then reachability from `S` is symmetric -/
theorem rch_symm (hR : ∀ Y, Rch S Y → SMC Y) (H : Rch S Y) : Rch Y S := by
  induction H with
  | base h => exact .base fun i => ⟨(h i).some.symm⟩
  | fwd h1 h2 ih => exact rch_trans (.bwd (.base fun i => ⟨Iso.refl _⟩) (h2.bwd (hR _ h1))) ih
  | bwd h1 h2 ih => exact rch_trans (.fwd (.base fun i => ⟨Iso.refl _⟩) (h2.fwd (hR _ h1))) ih

end Act

section Coord

variable {B : Type} [DecidableEq B] {S Z : B → C} {a : B} {Φ : C ⥤ C}

/-- the matrix `vM` with real entries -/
noncomputable def vRe (Y : B → C) : Matrix B B ℝ := fun i j => (vM Y i j : ℝ)

theorem act_vRe (h : Aut3 Φ) (X : B → C) : vRe (fun i => Φ.obj (X i)) = vRe X := by
  funext i j
  simp only [vRe, act_vM h]

/-- the rules (b) and (c) of G6 (for (c): with the same labels) for a family `q` on the collections that are reachable from `S` -/
def QRule (S : B → C) {T : Type*} (q : (B → C) → T → B → ℝ) : Prop :=
  (∀ Y Y' k, Rch S Y → Fwd Y k Y' → ∀ x, q Y' x = mutT (vRe Y) k (q Y x)) ∧
  ∀ Y Y', Rch S Y → Rch S Y' → (∀ i, Nonempty (Y i ≅ Y' i)) → ∀ x i, q Y x i = q Y' x i

variable {T : Type*} {q : (B → C) → T → B → ℝ}

theorem mutT_inj {v : Matrix B B ℝ} {k : B} {w w' : B → ℝ} (h : mutT v k w = mutT v k w') : w = w' := by
  rw [← mutT_mutT v k w, h, mutT_mutT]

/-- the coordinates of `Φ S` decide those of all `Φ Y` -/
theorem inv_of_base (hq : QRule S q) (hR : ∀ Y, Rch S Y → SMC Y) (hΦ : Aut3 Φ) (h0 : Rch S fun i => Φ.obj (S i)) (hb : ∀ x, q (fun i => Φ.obj (S i)) x = q S x) {Y : B → C} (hY : Rch S Y) :
    Rch S (fun i => Φ.obj (Y i)) ∧ ∀ x, q (fun i => Φ.obj (Y i)) x = q Y x := by
  have hS0 : Rch S S := .base fun _ => ⟨Iso.refl _⟩
  have key : ∀ {Y}, Rch S Y → Rch S (fun i => Φ.obj (Y i)) := fun h => rch_trans h0 (act_rch hΦ h)
  refine ⟨key hY, ?_⟩
  induction hY with
  | base e =>
    intro x
    funext i
    rw [hq.2 _ _ (key (.base e)) h0 (fun i => by obtain ⟨-, -, -⟩ := hΦ; exact ⟨Φ.mapIso (e i).some⟩) x i, hb, hq.2 _ _ (.base e) hS0 e x i]
  | @fwd X Y k h1 h2 ih =>
    intro x
    rw [hq.1 _ _ k h1 h2 x, hq.1 _ _ k (key h1) (act_fwd hΦ h2) x, ih, act_vRe hΦ]
  | @bwd X Y k h1 h2 ih =>
    intro x
    have h3 := h2.fwd (hR _ h1)
    have e1 := hq.1 _ _ k (.bwd h1 h2) h3 x
    have e2 := hq.1 _ _ k (key (.bwd h1 h2)) (act_fwd hΦ h3) x
    rw [ih, e1, act_vRe hΦ] at e2
    exact (mutT_inj e2).symm

/-- **G7, one twist**: `S` comes from `Φ S` by two mutations at `a`, and these cancel -/
theorem inv_twist [IsTriangulated C] (hq : QRule S q) (hR : ∀ Y, Rch S Y → SMC Y ∧ ∀ k, HZ (Y k) ((Y k)⟦(1:ℤ)⟧))
    (hM : ∀ Y Y' k, Rch S Y → Fwd Y k Y' → vRe Y' = mutM (vRe Y) k) (hN : HomNum S a) (hΦ : IsTwist (S a) Φ) {Y : B → C} (hY : Rch S Y) :
    Rch S (fun i => Φ.obj (Y i)) ∧ ∀ x, q (fun i => Φ.obj (Y i)) x = q Y x := by
  have hA : Aut3 Φ := ⟨hΦ.1, hΦ.2.1, hΦ.2.2.1⟩
  have hS0 : Rch S S := .base fun _ => ⟨Iso.refl _⟩
  obtain ⟨hS, hSr⟩ := hR S hS0
  obtain ⟨Z, hZ⟩ := (m2b S a hS (hSr a)).1 fun j hj => by
    have := hN.1 (S a) ((S j)⟦(1:ℤ)⟧)
    have := (hN.2.2 j hj).2
    by_cases h0 : Module.finrank ℂ (S a ⟶ (S j)⟦(1:ℤ)⟧) = 0
    · exact .inl (hz_fr h0)
    · exact .inr (by omega)
  have hZR : Rch S Z := .bwd hS0 hZ
  have hT := tw_bwd hN hΦ hZ
  have h0 : Rch S fun i => Φ.obj (S i) := .bwd hZR hT
  have f1 := hZ.fwd hS
  have f2 := hT.fwd (hR Z hZR).1
  refine inv_of_base hq (fun Y h => (hR Y h).1) hA h0 (fun x => ?_) hY
  have e1 := hq.1 _ _ a hZR f1 x
  have e2 := hq.1 _ _ a h0 f2 x
  have e3 := hM _ _ a h0 f2
  rw [e1, e2, e3, mutT_mutT]

/-- **G7 for a general category.** The coordinates do not change under a product of twists in the `S_a` and their inverses. `s` is a class of objects that are isomorphic to some `S_a`. -/
theorem inv_gen [IsTriangulated C] (hq : QRule S q) (hR : ∀ Y, Rch S Y → SMC Y ∧ ∀ k, HZ (Y k) ((Y k)⟦(1:ℤ)⟧))
    (hM : ∀ Y Y' k, Rch S Y → Fwd Y k Y' → vRe Y' = mutM (vRe Y) k) (hN : ∀ a, HomNum S a) {s : C → Prop} (hs : ∀ T, s T → ∃ a, Nonempty (T ≅ S a)) {Θ : C ⥤ C} (hΘ : TwGen s Θ) :
    ∀ Y : B → C, Rch S Y → Rch S (fun i => Θ.obj (Y i)) ∧ ∀ x, q (fun i => Θ.obj (Y i)) x = q Y x := by
  have hS0 : Rch S S := .base fun _ => ⟨Iso.refl _⟩
  induction hΘ with
  | id => exact fun Y hY => ⟨hY, fun _ => rfl⟩
  | @twist T Φ hT h =>
    obtain ⟨a, ⟨e⟩⟩ := hs T hT
    exact fun Y hY => inv_twist hq hR hM (hN a) (KTWIST.isTwist_iso e h) hY
  | @comp Φ Ψ _ _ ih ih' =>
    intro Y hY
    obtain ⟨h1, e1⟩ := ih Y hY
    obtain ⟨h2, e2⟩ := ih' _ h1
    exact ⟨h2, fun x => (e2 x).trans (e1 x)⟩
  | @inv Φ Ψ h i j ih =>
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    have hA : Aut3 Ψ := h.aut.inv i j
    have h1 := (ih S hS0).1
    have h2 : Rch S fun i => Ψ.obj (S i) :=
      rch_trans (.base fun k => ⟨i.app (S k)⟩) (act_rch hA (rch_symm (fun Y h => (hR Y h).1) h1))
    intro Y hY
    have h3 : Rch S fun i => Ψ.obj (Y i) := rch_trans h2 (act_rch hA hY)
    obtain ⟨h4, e4⟩ := ih _ h3
    exact ⟨h3, fun x => (e4 x).symm.trans (funext fun k => hq.2 _ _ h4 hY (fun k => ⟨j.app (Y k)⟩) x k)⟩

end Coord

end Tw

section Conn

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [Linear ℂ C]

variable {B : Type w}

/-- the chamber of `X`: the stability conditions with `U_σ = Up X 0` -/
def Cell (X : B → C) : Set (Cond C) := {σ | ∀ E, Uc σ E ↔ Up X 0 E}

/-- `Hrt X` is the class of the phases in `[-α, 1-α)` of `τ` -/
def InHt (X : B → C) (α : ℝ) (τ : Cond C) : Prop := ∀ E, Hrt X E ↔ SKEL.Hw τ (-α) E

theorem hh_iff (z : ℂ) : z ∈ Hhalf ↔ 0 < z.im ∨ z.im = 0 ∧ 0 < z.re := by
  have := mem_Hhalf z.re z.im
  rwa [Complex.re_add_im] at this

theorem im_ch (m φ : ℝ) : ((m : ℂ) * Complex.exp (Real.pi * φ * Complex.I)).im = m * Real.sin (Real.pi * φ) := by
  rw [show (Real.pi * φ * Complex.I : ℂ) = ((Real.pi * φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem re_ch (m φ : ℝ) : ((m : ℂ) * Complex.exp (Real.pi * φ * Complex.I)).re = m * Real.cos (Real.pi * φ) := by
  rw [show (Real.pi * φ * Complex.I : ℂ) = ((Real.pi * φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem sin_neg_ph {φ : ℝ} (h1 : -1 < φ) (h2 : φ < 0) : Real.sin (Real.pi * φ) < 0 :=
  Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos h2) (by nlinarith [Real.pi_pos])

theorem sin_pos_ph {φ : ℝ} (h1 : 0 ≤ φ) (h2 : φ < 1) : 0 ≤ Real.sin (Real.pi * φ) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h1) (by nlinarith [Real.pi_pos])

variable {X Y : B → C} {τ : Cond C} {α : ℝ}

theorem hn_one' {φ : ℝ} {E : C} (h : τ.P φ E) : ∃ l, HN τ.P E l ∧ ∀ p ∈ l, p.1 = φ := by
  by_cases hE : IsZero E
  · exact ⟨[], .nil hE, by simp⟩
  · exact ⟨[] ++ [(φ, E)], .snoc (0 : (0 : C) ⟶ E) (𝟙 E) 0 (.nil (isZero_zero C)) (contractible_distinguished₁ E) h hE (by simp), by simp⟩

theorem hn_mem {P : ℝ → C → Prop} {E : C} {l : List (ℝ × C)} (h : HN P E l) : ∀ p ∈ l, P p.1 p.2 ∧ ¬ IsZero p.2 := by
  induction h with
  | nil h => simp
  | snoc f g h _ _ hA hA0 _ ih =>
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact ih p hp
    · rw [List.mem_singleton.1 hp]; exact ⟨hA, hA0⟩

/-- a semistable object of phase `≥ -α` is in `Up X 0` -/
theorem up_of_ph (hα : α < 1) (H : InHt X α τ) {φ : ℝ} {E : C} (hφ : -α ≤ φ) (h : τ.P φ E) : Up X 0 E := by
  have h1 := Int.floor_le (φ + α)
  have h2 := Int.lt_floor_add_one (φ + α)
  have h3 : 0 ≤ ⌊φ + α⌋ := Int.floor_nonneg.2 (by linarith)
  obtain ⟨l, hl, hl'⟩ := hn_one' ((P_sh (σ := τ) φ E (-⌊φ + α⌋)).2 h)
  have h4 : Hrt X (E⟦-⌊φ + α⌋⟧) := (H _).2 ⟨l, hl, fun p hp => by
    rw [hl' p hp]; push_cast; constructor <;> linarith⟩
  exact Up.mono h3 ((up_shift (a := ⌊φ + α⌋) (b := 0) (-⌊φ + α⌋) (by ring)).1 (hrt_up h4))

theorem uc_up (hα : α < 1) (h0 : 0 ≤ α) (H : InHt X α τ) {E : C} (h : Uc τ E) : Up X 0 E :=
  (isExtCl_up X 0 E).1 (ExtCl.bind (fun _ ⟨φ, h1, h2⟩ => .base (up_of_ph hα H (by have := Set.mem_Ici.1 h1; linarith) h2)) ((uc_iff E).1 h))

theorem hh_add {x y : ℂ} (hx : x ∈ Hhalf) (hy : y ∈ Hhalf) : x + y ∈ Hhalf := by
  rw [hh_iff] at *
  rw [Complex.add_im, Complex.add_re]
  rcases hx with hA | ⟨hA, hA'⟩ <;> rcases hy with hD | ⟨hD, hD'⟩
  · exact .inl (by linarith)
  · exact .inl (by linarith)
  · exact .inl (by linarith)
  · exact .inr ⟨by linarith, by linarith⟩

theorem hh_tri (τ : Cond C) {A E D : C} (t : Tri A E D) (hA : IsZero A ∨ τ.Z A ∈ Hhalf) (hD : IsZero D ∨ τ.Z D ∈ Hhalf) : IsZero E ∨ τ.Z E ∈ Hhalf := by
  have ha : Addv τ.Z := τ.add
  rcases hA with hA | hA <;> rcases hD with hD | hD
  · obtain ⟨e⟩ := t.iso₁₂ hD
    exact .inl (hA.of_iso e.symm)
  · exact .inr (by rw [ha.tri t, ha.zero hA, zero_add]; exact hD)
  · exact .inr (by rw [ha.tri t, ha.zero hD, add_zero]; exact hA)
  · exact .inr (by rw [ha.tri t]; exact hh_add hA hD)

/-- the charge of a nonzero object of the heart is in the half plane -/
theorem hh_hrt (hz : ∀ i, τ.Z (X i) ∈ Hhalf) {E : C} (hE : Hrt X E) : IsZero E ∨ τ.Z E ∈ Hhalf :=
  ExtCl.ind (R := fun E => IsZero E ∨ τ.Z E ∈ Hhalf) (fun _ => .inl) (fun E ⟨i, ⟨e⟩⟩ => .inr (by rw [Addv.iso (ξ := τ.Z) τ.add e]; exact hz i)) (fun _ _ _ t => hh_tri τ t) hE

/-- a nonzero object with all phases in `[0,1)` has its charge in the half plane -/
theorem hh_hc {E : C} {l : List (ℝ × C)} (h : HN τ.P E l) (hl : ∀ p ∈ l, 0 ≤ p.1 ∧ p.1 < 1) : IsZero E ∨ τ.Z E ∈ Hhalf := by
  induction h with
  | nil h => exact .inl h
  | @snoc E' E A l φ f g h h1 H hA hA0 hlt ih =>
    refine hh_tri τ ⟨f, g, h, H⟩ (ih fun p hp => hl p (List.mem_append_left _ hp)) (.inr ?_)
    obtain ⟨h2, h3⟩ := hl (φ, A) (by simp)
    obtain ⟨m, hm, hZ⟩ := τ.charge hA hA0
    dsimp at h2 h3
    rw [hh_iff, hZ, im_ch, re_ch]
    rcases h2.lt_or_eq with h2 | rfl
    · exact .inl (mul_pos hm (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h2) (by nlinarith [Real.pi_pos])))
    · exact .inr (by simpa using hm)

theorem up_le_uc (h : ∀ i, Uc τ (X i)) {E : C} (hE : Up X 0 E) : Uc τ E := by
  obtain ⟨hU, h1, -⟩ := s2 (B := B) τ
  have h2 : ∀ (n : ℕ) E, Uc τ E → Uc τ (E⟦(n : ℤ)⟧) := by
    intro n
    induction n with
    | zero => exact fun E hE => hU.iso (sh0 E) hE
    | succ n ih => exact fun E hE => hU.iso (shc E (by push_cast; rfl)).symm (h1 _ (ih E hE))
  refine hU.up_le (fun i n hn => ?_) hE
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  exact h2 m _ (h i)

/-- **Step 1.** If the simple objects have charges in the half plane, `τ` is in the chamber of `X`. -/
theorem cell_of (hα : α < 1) (h0 : 0 ≤ α) (H : InHt X α τ) (hz : ∀ i, τ.Z (X i) ∈ Hhalf) : τ ∈ Cell X := by
  refine fun E => ⟨uc_up hα h0 H, up_le_uc fun i => ?_⟩
  obtain ⟨l, hl, hl'⟩ := (H _).1 (hrt_gen X i)
  refine ⟨l, hl, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hn_mem hl p hp
  obtain ⟨l', hl1, hl2⟩ := hn_one' h1
  have h3 : Hrt X p.2 := (H _).2 ⟨l', hl1, fun q hq => by rw [hl2 q hq]; exact hl' p hp⟩
  have h4 := (hh_hrt hz h3).resolve_left h2
  obtain ⟨m, hm, hZ⟩ := τ.charge h1 h2
  by_contra hs
  push Not at hs
  have h5 := sin_neg_ph (by have := (hl' p hp).1; linarith) hs
  rw [hh_iff, hZ, im_ch] at h4
  have h6 := mul_neg_of_pos_of_neg hm h5
  rcases h4 with h4 | ⟨h4, -⟩ <;> linarith

section Turn

variable {t : ℝ} {k : B}

/-- the number of the factors `X j`, `j ≠ k` -/
noncomputable def muF (τ : Cond C) (t : ℝ) (E : C) : ℝ := (τ.Z E).im + t * (τ.Z E).re

/-- the number of the factors `X k` -/
noncomputable def laF (τ : Cond C) (E : C) : ℝ := (τ.Z E).re

theorem laF_add (τ : Cond C) : Addv (laF τ) := fun T hT => by simp only [laF, τ.add T hT, Complex.add_re]

theorem muF_add (τ : Cond C) (t : ℝ) : Addv (muF τ t) := fun T hT => by simp only [muF, τ.add T hT, Complex.add_re, Complex.add_im]; ring

/-- the charges after the turn: `Z(X k) = 1 - t i`, `Z(X j) = i` -/
def Turned (X : B → C) (k : B) (t : ℝ) (τ : Cond C) : Prop := τ.Z (X k) = 1 - t * Complex.I ∧ ∀ j ≠ k, τ.Z (X j) = Complex.I

theorem Turned.v (T : Turned X k t τ) : laF τ (X k) = 1 ∧ muF τ t (X k) = 0 ∧ ∀ j ≠ k, laF τ (X j) = 0 ∧ muF τ t (X j) = 1 := by
  refine ⟨by simp [laF, T.1], by simp [muF, T.1], fun j hj => ⟨by simp [laF, T.2 j hj], by simp [muF, T.2 j hj]⟩⟩

/-- an additive function with the values 0 and 1 on the simple objects is 0 or `≥ 1` on the heart -/
theorem int_hrt {ξ : C → ℝ} (hξ : Addv ξ) (h : ∀ i, ξ (X i) = 0 ∨ ξ (X i) = 1) {E : C} (hE : Hrt X E) : ξ E = 0 ∨ 1 ≤ ξ E := by
  refine ExtCl.ind (R := fun E => ξ E = 0 ∨ 1 ≤ ξ E) (fun _ h => .inl (hξ.zero h)) ?_ ?_ hE
  · rintro E ⟨i, ⟨e⟩⟩
    rw [hξ.iso e]; exact (h i).imp_right ge_of_eq
  · intro A E D t h1 h2
    rw [hξ.tri t]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact .inl (by linarith)
    · exact .inr (by linarith)
    · exact .inr (by linarith)
    · exact .inr (by linarith)

variable (T : Turned X k t τ)

include T

theorem Turned.la {E : C} (hE : Hrt X E) : laF τ E = 0 ∨ 1 ≤ laF τ E :=
  int_hrt (laF_add τ) (fun i => by by_cases h : i = k; exacts [.inr (h ▸ T.v.1), .inl (T.v.2.2 i h).1]) hE

theorem Turned.mu {E : C} (hE : Hrt X E) : muF τ t E = 0 ∨ 1 ≤ muF τ t E :=
  int_hrt (muF_add τ t) (fun i => by by_cases h : i = k; exacts [.inl (h ▸ T.v.2.1), .inr (T.v.2.2 i h).2]) hE

/-- an object of the heart without factors is zero -/
theorem Turned.zero {E : C} (hE : Hrt X E) (h1 : laF τ E = 0) (h2 : muF τ t E = 0) : IsZero E := by
  have hs : Addv fun E => laF τ E + muF τ t E := fun T' hT => by
    simp only [laF_add τ T' hT, muF_add τ t T' hT]; ring
  refine (hs.pos (X := X) (fun i => ?_) hE).resolve_right (by simp only [h1, h2]; norm_num)
  by_cases h : i = k
  · subst h; simp only [T.v.1, T.v.2.1]; norm_num
  · simp only [(T.v.2.2 i h).1, (T.v.2.2 i h).2]; norm_num

/-- an object of the heart with the class of a multiple of `X k` is an extension of copies of `X k` -/
theorem Turned.pure {E : C} (hE : Hrt X E) (h : muF τ t E = 0) : ExtCl (fun F => Nonempty (F ≅ X k)) E := by
  have : 0 ≤ muF τ t E ∧ (muF τ t E = 0 → ExtCl (fun F => Nonempty (F ≅ X k)) E) := by
    refine ExtCl.ind (R := fun E => 0 ≤ muF τ t E ∧ (muF τ t E = 0 → ExtCl (fun F => Nonempty (F ≅ X k)) E)) (fun E h => ⟨((muF_add τ t).zero h).ge, fun _ => .zero h⟩)
      ?_ ?_ hE
    · rintro E ⟨i, ⟨e⟩⟩
      rw [(muF_add τ t).iso e]
      by_cases hi : i = k
      · subst hi; exact ⟨T.v.2.1.ge, fun _ => .base ⟨e⟩⟩
      · rw [(T.v.2.2 i hi).2]; exact ⟨zero_le_one, fun h => absurd h one_ne_zero⟩
    · rintro A E D s ⟨h1, h2⟩ ⟨h3, h4⟩
      rw [(muF_add τ t).tri s]
      exact ⟨add_nonneg h1 h3, fun h => .tri s (h2 (by linarith)) (h4 (by linarith))⟩
  exact this.2 h

/-- `X k` is semistable, of a phase in `[-α, 0)` -/
theorem Turned.semi (hX : SMC X) (hα : α < 1) (h0 : 0 ≤ α) (ht : 0 < t) (H : InHt X α τ) : ∃ ψ, -α ≤ ψ ∧ ψ < 0 ∧ τ.P ψ (X k) := by
  obtain ⟨l, hl, hl'⟩ := (H _).1 (hrt_gen X k)
  have key : ∀ {E : C}, HN τ.P E l → Nonempty (E ≅ X k) → ∃ ψ, -α ≤ ψ ∧ ψ < -α + 1 ∧ τ.P ψ E := by
    intro E hl e
    cases hl with
    | nil h => exact absurd (h.of_iso e.some.symm) (hX.nz k)
    | @snoc E' _ A l φ f g h h1 H' hA hA0 hlt =>
      have s : Tri E' E A := ⟨f, g, h, H'⟩
      have hφ := hl' (φ, A) (by simp)
      obtain ⟨l', hl1, hl2⟩ := hn_one' hA
      have hA1 : Hrt X A := (H _).2 ⟨l', hl1, fun q hq => by rw [hl2 q hq]; exact hφ⟩
      have hE1 : Hrt X E' := (H _).2 ⟨l, h1, fun q hq => hl' q (List.mem_append_left _ hq)⟩
      have e1 := (laF_add τ).tri s
      have e2 := (muF_add τ t).tri s
      rw [(laF_add τ).iso e.some, T.v.1] at e1
      rw [(muF_add τ t).iso e.some, T.v.2.1] at e2
      have m1 := T.mu hA1
      have m2 := T.mu hE1
      have l1 := T.la hA1
      have l2 := T.la hE1
      have m1' : muF τ t A = 0 := by rcases m1 with h | h <;> rcases m2 with h' | h' <;> linarith
      have m2' : muF τ t E' = 0 := by linarith
      have l1' : laF τ A ≠ 0 := fun h => hA0 (T.zero hA1 h m1')
      have l2' : laF τ E' = 0 := by
        rcases l2 with h | h
        · exact h
        · have := l1.resolve_left l1'; linarith
      obtain ⟨e'⟩ := s.iso₂₃ (T.zero hE1 l2' m2')
      exact ⟨φ, hφ.1, hφ.2, τ.iso hA e'.symm⟩
  obtain ⟨ψ, h1, h2, h3⟩ := key hl ⟨Iso.refl _⟩
  refine ⟨ψ, h1, ?_, h3⟩
  by_contra hs
  push Not at hs
  obtain ⟨m, hm, hZ⟩ := τ.charge h3 (hX.nz k)
  have h4 := congrArg Complex.im hZ
  rw [im_ch, T.1] at h4
  have h5 := mul_nonneg hm.le (sin_pos_ph hs (by linarith))
  simp at h4
  linarith

/-- **Step 2.** After the turn `τ` is in the chamber of the forward tilt at `k`. -/
theorem Turned.cell [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (hX : SMC X) (hr : HZ (X k) ((X k)⟦(1:ℤ)⟧)) (hY : Fwd X k Y) (hα : α < 1) (h0 : 0 ≤ α) (ht : 0 < t) (ht1 : t < 1) (H : InHt X α τ) : τ ∈ Cell Y := by
  obtain ⟨ψ, h1, h2, h3⟩ := T.semi hX hα h0 ht H
  refine fun E => ⟨fun hE => (Fwd.up_iff hX hY hr E).2 ⟨uc_up hα h0 H hE, ?_⟩, up_le_uc fun j => ?_⟩
  · exact ExtCl.hzL (fun F ⟨φ, hφ, hF⟩ => τ.hom (lt_of_lt_of_le h2 (Set.mem_Ici.1 hφ)) hF h3) ((uc_iff E).1 hE)
  by_cases hj : j = k
  · subst hj
    obtain ⟨e⟩ := hY.1
    obtain ⟨l, hl, hl'⟩ := hn_one' (τ.iso (τ.shift.2 h3) e.symm)
    exact ⟨l, hl, fun p hp => by rw [hl' p hp]; linarith⟩
  have hYj : Hrt X (Y j) ∧ laF τ (Y j) ≤ 1 := by
    rcases hY.tri hX hj with ⟨⟨e⟩⟩ | s
    · exact ⟨.base ⟨j, ⟨e⟩⟩, by rw [(laF_add τ).iso e, (T.v.2.2 j hj).1]; exact zero_le_one⟩
    · exact ⟨.tri s (hrt_gen X k) (hrt_gen X j), by rw [(laF_add τ).tri s, T.v.1, (T.v.2.2 j hj).1, add_zero]⟩
  obtain ⟨l, hl, hl'⟩ := (H _).1 hYj.1
  refine ⟨l, hl, ?_⟩
  have hz := hY.hz0 hX hj
  cases hl with
  | nil h => simp
  | @snoc E' _ A l φ f g h h1 H' hA hA0 hlt =>
    have s : Tri E' (Y j) A := ⟨f, g, h, H'⟩
    have hφ := hl' (φ, A) (by simp)
    obtain ⟨l', hl1, hl2⟩ := hn_one' hA
    have hA1 : Hrt X A := (H _).2 ⟨l', hl1, fun q hq => by rw [hl2 q hq]; exact hφ⟩
    have hE1 : Hrt X E' := (H _).2 ⟨l, h1, fun q hq => hl' q (List.mem_append_left _ hq)⟩
    have hφ0 : 0 ≤ φ := by
      by_contra hs
      push Not at hs
      obtain ⟨m, hm, hZ⟩ := τ.charge hA hA0
      have e1 := (laF_add τ).tri s
      have l2 : 0 ≤ laF τ E' := by rcases T.la hE1 with h | h <;> linarith
      have l1 : laF τ A ≤ 1 := by linarith [hYj.2]
      have h4 : (τ.Z A).im < 0 := by
        rw [hZ, im_ch]
        exact mul_neg_of_pos_of_neg hm (sin_neg_ph (by have := hφ.1; dsimp at this; linarith) hs)
      have h5 : muF τ t A < 1 := by
        have : t * laF τ A < 1 := by nlinarith
        unfold muF laF at *; linarith
      have h6 : muF τ t A = 0 := (T.mu hA1).resolve_right (not_le.2 h5)
      exact hn_last s h1 hA hA0 hlt (ExtCl.hzR (fun F ⟨e⟩ => hz.isoR e) (T.pure hA1 h6))
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hφ0.trans (hlt p hp).le
    · rw [List.mem_singleton.1 hp]; exact hφ0

end Turn

theorem hh_convex : Convex ℝ Hhalf := by
  intro x hx y hy a b ha hb hab
  rw [hh_iff] at *
  simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re, smul_eq_mul]
  have hz : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u + v = 1 → 0 < u ∨ u = 0 ∧ v = 1 := fun hu _ h => hu.lt_or_eq.imp_right fun h' => ⟨h'.symm, by linarith⟩
  rcases hz ha hb hab with ha' | ⟨rfl, rfl⟩
  · rcases hz hb ha (by linarith) with hb' | ⟨rfl, rfl⟩
    · rcases hx with hx | ⟨hx, hx'⟩ <;> rcases hy with hy | ⟨hy, hy'⟩
      · exact .inl (by positivity)
      · exact .inl (by rw [hy]; simp; positivity)
      · exact .inl (by rw [hx]; simp; positivity)
      · exact .inr ⟨by rw [hx, hy]; simp, by positivity⟩
    · simpa using hx
  · simpa using hy

/-- the half planes, one for each simple object -/
def HB (B : Type w) : Set (B → ℂ) := {z | ∀ i, z i ∈ Hhalf}

theorem hb_convex : Convex ℝ (HB B) := fun _ hx _ hy _ _ ha hb hab i => hh_convex (hx i) (hy i) ha hb hab

/-- the section of the charges over the chamber of `X`: continuous on the half planes, and the chamber is its image -/
theorem section_ex [Finite B] (b : Module.Basis B ℤ (K0 C)) (H1 : SKEL.S1 C B) (H5 : SKEL.S5 C B) (hX : SMC X) : ∃ g : (B → ℂ) → Cond C, ContinuousOn g (HB B) ∧ g '' HB B = Cell X ∧ ∀ z ∈ HB B, ∀ i, (g z).Z (X i) = z i := by
  classical
  have : Nonempty (Cond C) := ⟨(H1 b X hX (fun _ => Complex.I) fun _ => (hh_iff _).2 (.inl (by simp))).exists.choose⟩
  choose! g hg using fun z (hz : z ∈ HB B) => H1 b X hX z hz
  have huq : ∀ τ ∈ Cell X, ∀ z ∈ HB B, (∀ i, τ.Z (X i) = z i) → τ = g z := fun τ hτ z hz h => (hg z hz).2 τ ⟨h, hτ⟩
  refine ⟨g, fun z hz => ?_, ?_, fun z hz => (hg z hz).1.1⟩
  · obtain ⟨α, h, h0, h1, hs, hc, hH⟩ := H5 b X hX (g z) (hg z hz).1.2
    have hhz : h (g z) = z := funext fun i => (hc _ hs i).trans ((hg z hz).1.1 i)
    have hzt : z ∈ h.target := hhz ▸ h.map_source hs
    have hev : g =ᶠ[𝓝[HB B] z] h.symm := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.open_target.mem_nhds hzt)] with y hy hyt
      have h2 := h.map_target hyt
      have h3 : ∀ i, (h.symm y).Z (X i) = y i := fun i => by rw [← hc _ h2 i, h.right_inv hyt]
      exact (huq _ (cell_of h1 h0.le (hH _ h2) fun i => by rw [h3 i]; exact hy i) y hy h3).symm
    refine ((h.continuousAt_symm hzt).continuousWithinAt).congr_of_eventuallyEq hev ?_
    exact hev.self_of_nhdsWithin hz
  · ext τ
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (hg z hz).1.2
    · intro hτ
      have hz : (fun i => τ.Z (X i)) ∈ HB B := fun i => by
        refine (hh_hrt (E := X i) (τ := τ) (X := X) ?_ (hrt_gen X i)).resolve_left (hX.nz i)
        intro j
        obtain ⟨l, hl, hl'⟩ := ((s2 (B := B) τ).2.2.2 X hX hτ (X j)).1 (hrt_gen X j)
        exact (hh_hc hl hl').resolve_left (hX.nz j)
      exact ⟨_, hz, (huq τ hτ _ hz fun _ => rfl).symm⟩

theorem hb_nonempty : (HB B).Nonempty := ⟨fun _ => Complex.I, fun _ => (hh_iff _).2 (.inl (by simp))⟩

theorem cell_conn [Finite B] (b : Module.Basis B ℤ (K0 C)) (H1 : SKEL.S1 C B) (H5 : SKEL.S5 C B) (hX : SMC X) : IsPreconnected (Cell X) ∧ (Cell X).Nonempty := by
  obtain ⟨g, hg, hi, -⟩ := section_ex b H1 H5 hX
  rw [← hi]
  exact ⟨hb_convex.isPreconnected.image g hg, hb_nonempty.image g⟩

/-- **Step 3.** The chamber of the forward tilt touches the chamber of `X`. -/
theorem touch [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] [Finite B] (b : Module.Basis B ℤ (K0 C)) (H1 : SKEL.S1 C B) (H5 : SKEL.S5 C B) (hX : SMC X) {k : B} (hr : HZ (X k) ((X k)⟦(1:ℤ)⟧)) (hY : Fwd X k Y) : ∃ σ ∈ Cell X, σ ∈ closure (Cell Y) := by
  classical
  let z : ℝ → B → ℂ := fun t i => if i = k then 1 - t * Complex.I else Complex.I
  have hz0 : ∀ i, z 0 i ∈ Hhalf := fun i => by
    rw [hh_iff]
    by_cases h : i = k <;> simp [z, h]
  have hzc : Continuous z := continuous_pi fun i => by
    by_cases h : i = k
    · simp only [z, h, ite_true]; fun_prop
    · simp only [z, h, ite_false]; fun_prop
  obtain ⟨σ, ⟨hσ, hσ'⟩, -⟩ := H1 b X hX (z 0) hz0
  obtain ⟨α, h, h0, h1, hs, hc, hH⟩ := H5 b X hX σ hσ'
  have hhz : h σ = z 0 := funext fun i => (hc _ hs i).trans (hσ i)
  have hzt : z 0 ∈ h.target := hhz ▸ h.map_source hs
  refine ⟨σ, hσ', mem_closure_of_tendsto (f := fun t => h.symm (z t)) (b := 𝓝[>] (0:ℝ)) ?_ ?_⟩
  · have h2 : Tendsto (fun t => h.symm (z t)) (𝓝 0) (𝓝 (h.symm (z 0))) := (h.continuousAt_symm hzt).tendsto.comp (hzc.tendsto 0)
    rw [← hhz, h.left_inv hs] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ h.target := mem_nhdsWithin_of_mem_nhds (hzc.continuousAt.preimage_mem_nhds (h.open_target.mem_nhds hzt))
    filter_upwards [h3, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t h4 ht ht1
    have h5 := h.map_target h4
    have h6 : ∀ i, (h.symm (z t)).Z (X i) = z t i := fun i => by rw [← hc _ h5 i, h.right_inv h4]
    exact Turned.cell (t := t) (k := k) ⟨by rw [h6 k]; simp [z], fun j hj => by rw [h6 j]; simp [z, hj]⟩ hX hr hY h1 h0.le ht ht1 (hH _ h5)

theorem union_conn {T : Type*} [TopologicalSpace T] {P Q : Set T} (hP : IsPreconnected P) (hQ : IsPreconnected Q) {x : T} (h1 : x ∈ P) (h2 : x ∈ closure Q) : IsPreconnected (P ∪ Q) := by
  have h3 : IsPreconnected (insert x Q) := hQ.subset_closure (Set.subset_insert _ _) (Set.insert_subset h2 subset_closure)
  have h4 := hP.union x h1 (Set.mem_insert _ _) h3
  rwa [Set.union_insert, Set.insert_eq_of_mem (Set.mem_union_left _ h1)] at h4

theorem cell_iso (h : ∀ i, Nonempty (X i ≅ Y i)) : Cell X = Cell Y := by
  have key : ∀ {X Y : B → C}, (∀ i, Nonempty (X i ≅ Y i)) → ∀ E, Up X 0 E → Up Y 0 E := fun {X Y} h E =>
    ExtCl.bind fun _ ⟨i, n, hn, ⟨e⟩⟩ => .base ⟨i, n, hn, ⟨e ≪≫ (shiftFunctor C n).mapIso (h i).some⟩⟩
  ext σ
  have h2 : ∀ E, Up X 0 E ↔ Up Y 0 E := fun E => ⟨key h E, key (fun i => ⟨(h i).some.symm⟩) E⟩
  exact forall_congr' fun E => by rw [h2]

/-- **G11 for a general category.** If each stability condition is in the chamber of a collection that is reachable from `S` by simple tilts, and the members of these collections are rigid, then the space of the stability conditions is connected. -/
theorem connected [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] [Finite B] (b : Module.Basis B ℤ (K0 C)) (H1 : SKEL.S1 C B) (H5 : SKEL.S5 C B) (S : B → C) (hS : SMC S)
    (hR : ∀ Y, Rch S Y → SMC Y ∧ ∀ k, ∀ f : Y k ⟶ (Y k)⟦(1:ℤ)⟧, f = 0) (hG : ∀ σ : Cond C, ∃ Y, Rch S Y ∧ ∀ E, Uc σ E ↔ Up Y 0 E) : ConnectedSpace (Cond C) := by
  have key : ∀ Y, Rch S Y → ∃ T : Set (Cond C), IsPreconnected T ∧ Cell S ⊆ T ∧ Cell Y ⊆ T := by
    intro Y hY
    induction hY with
    | @base Y h => exact ⟨Cell S, (cell_conn b H1 H5 hS).1, subset_rfl, (cell_iso h).le⟩
    | @fwd X Y k hX h ih =>
      obtain ⟨T, h1, h2, h3⟩ := ih
      obtain ⟨σ, h4, h5⟩ := touch b H1 H5 (hR X hX).1 ((hR X hX).2 k) h
      exact ⟨T ∪ Cell Y, union_conn h1 (cell_conn b H1 H5 (hR Y (.fwd hX h)).1).1 (h3 h4) h5, h2.trans Set.subset_union_left, Set.subset_union_right⟩
    | @bwd X Y k hX h ih =>
      obtain ⟨T, h1, h2, h3⟩ := ih
      have hY := Rch.bwd hX h
      obtain ⟨σ, h4, h5⟩ := touch b H1 H5 (hR Y hY).1 ((hR Y hY).2 k) (h.fwd (hR X hX).1)
      exact ⟨Cell Y ∪ T, union_conn (cell_conn b H1 H5 (hR Y hY).1).1 h1 h4 (closure_mono h3 h5), h2.trans Set.subset_union_right, Set.subset_union_left⟩
  obtain ⟨σ₀, h0⟩ := (cell_conn b H1 H5 hS).2
  have : Nonempty (Cond C) := ⟨σ₀⟩
  have : PreconnectedSpace (Cond C) := ⟨isPreconnected_of_forall σ₀ fun σ _ => by
    obtain ⟨Y, hY, h⟩ := hG σ
    obtain ⟨T, h1, h2, h3⟩ := key Y hY
    exact ⟨T, Set.subset_univ _, h2 h0, h3 h, h1⟩⟩
  exact ⟨inferInstance⟩

end Conn

section Fin

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem tri_dq : IsTriangulated (DQ B) := inferInstance

/-- the reachable collections are simple-minded, and their members have no self-extension -/
theorem rigid_of (h3 : SKEL.K3b B) (h2 : SKEL.G2a B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) (Y : B → DQ B) (hY : Rch S Y) : SMC Y ∧ ∀ k, HZ (Y k) ((Y k)⟦(1:ℤ)⟧) := by
  obtain ⟨⟨h, h', -⟩, -⟩ := h2 S hS Y hY
  refine ⟨h, fun k => ?_⟩
  have := h3.1 (Y k) ((Y k)⟦(1:ℤ)⟧)
  exact hz_fr (by rw [h' k 1]; norm_num)

/-- **NODE G11.** `Stab(D)` is connected. From K2, K3 (b), G2 (a), S1, S5 and G5 (b). -/
theorem g11 (hK2 : SKEL.K2 B) (hK3 : SKEL.K3b B) (hG2 : SKEL.G2a B) (hS1 : SKEL.S1 (DQ B) B) (hS5 : SKEL.S5 (DQ B) B) (hG5 : SKEL.G5b B) : SKEL.G11 B := by
  have := tri_dq (B := B)
  obtain ⟨S, hS⟩ := hK2.1
  obtain ⟨b, -⟩ := (hK2.2 S hS).2.1
  have hR := rigid_of hK3 hG2 hS
  exact connected b hS1 hS5 S (hR S (.base fun _ => ⟨Iso.refl _⟩)).1 hR (hG5 S hS)

end Fin

end INVAR
