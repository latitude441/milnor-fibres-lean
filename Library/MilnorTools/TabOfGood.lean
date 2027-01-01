/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.GoodOfBig
public import Library.MilnorTools.FlipInj

@[expose] public section

/-!
# The flip rule for the colours of a collection under a forward tilt

HAND PROOF. `Y` is a collection of `N`-spherical objects in which two different members have at most one map, up to scalars, in all degrees together. The colour `q(i, j)` is the degree `d`, `1 ≤ d ≤ N - 1`, with `Hom(Y_i, Y_j[d]) ≠ 0`, or 0 if there is none.
(1) `hz_col`: the colour is the only degree with maps; all these degrees are between 1 and `N - 1` by the duality. `tab_of_good`: the duality gives that `q(i, j)` and `q(j, i)` are both 0, or both are not 0 with the sum `N`.
(2) In the forward tilt at `k` the new member at `k` is `Y_k[1]`. For `j ≠ k` the new member is `Y_j` if `q(j, k) ≠ 1`, and it is the middle `W_j` of a triangle `Y_k → W_j → Y_j` if `q(j, k) = 1` (`place`).
(3) `rule_one`: the colours to `k` go down by 1, because of the shift; the value 1 becomes `N - 1` (`one_B`: if there were no map in degree `N - 1`, the triangle would give `Hom(Y_k, Y_k[N]) = 0`).
(4) `rule_two`: if both or none of `i`, `l` have the colour 1 to `k`, the colour of the pair does not change. For two triangles use the exact sequences of both; `W_i` has maps to the shifts of `Y_k` only in degree `N` (`only_N`).
(5) `rule_thr`: let `q(i, k) = 1` and `q(l, k) ≠ 1`. If one of `q(k, l)`, `q(i, l)` is 0, the exact sequence gives the other one. If both are not 0, then `q(i, l) = q(k, l) + 1` (`thr_shift`): if not, `W_i` has maps in two degrees (`two_maps` excludes that the two degrees are the same). With this relation `W_i` has maps in both degrees or in none (`two_degs`), and both is not possible, so the new colour is 0.
(6) The last clause of the flip rule follows from the symmetry in (1) (`flip_of`). `cls_of`: the classes in `K₀` are additive on the triangles of (2).
(7) `unitProof_COLCAT`: each collection that tilts reach from the simple objects has the property at the start (`reach_good`), so (1) to (6) apply to it.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

namespace COLCAT

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD TOPN

open NONCYC (HomFin hz_iff fr_iso)

universe v u w

section Def

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w}

/-- **the colour** `e_Y(i,j)`: the degree `d`, `1 ≤ d ≤ N - 1`, with `Hom(Y_i, Y_j[d]) ≠ 0`, and 0 if there is no such degree -/
noncomputable def colr (N : ℤ) (Y : B → C) (i j : B) : ℤ :=
  open Classical in if h : ∃ d : ℤ, 1 ≤ d ∧ d ≤ N - 1 ∧ ¬ HZ (Y i) ((Y j)⟦d⟧) then h.choose else 0

end Def

export COLRULE (Flip Tab Shf)

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w} {N : ℤ} {Y W : B → C}

/-- the colour is the only degree with maps -/
theorem hz_col (hN : 3 ≤ N) (h : GoodN N Y) {i j : B} (hij : i ≠ j) (d : ℤ) : ¬ HZ (Y i) ((Y j)⟦d⟧) ↔ d ≠ 0 ∧ colr N Y i j = d := by
  have hr : ∀ {d}, ¬ HZ (Y i) ((Y j)⟦d⟧) → 1 ≤ d ∧ d ≤ N - 1 := fun {d} hd => by
    have h1 := h.pos hij hd
    have h2 := h.pos hij.symm (h.dual (d' := N - d) (by omega) hd)
    omega
  unfold colr
  split_ifs with hx
  · have hs := hx.choose_spec
    refine ⟨fun hd => ⟨by have := hr hd; omega, h.uniq i j hij _ _ hs.2.2 hd⟩, fun hd => ?_⟩
    rw [← hd.2]; exact hs.2.2
  · exact ⟨fun hd => absurd ⟨d, (hr hd).1, (hr hd).2, hd⟩ hx, fun hd => absurd hd.2.symm hd.1⟩

theorem col_range (h : GoodN N Y) (hN : 3 ≤ N) {i j : B} : 0 ≤ colr N Y i j ∧ colr N Y i j ≤ N - 1 := by
  unfold colr
  split_ifs with hx
  · have := hx.choose_spec; omega
  · omega

/-- the colours of a `GoodN` collection are a colour table -/
theorem tab_of_good (hN : 3 ≤ N) (h : GoodN N Y) : Tab N (colr N Y) := fun i j hij => by
  refine ⟨(col_range h hN).1, (col_range h hN).2, ?_⟩
  have key : ∀ i j, i ≠ j → colr N Y i j ≠ 0 → colr N Y j i = N - colr N Y i j ∧ colr N Y j i ≠ 0 := fun i j hij h0 => by
    have := (hz_col hN h hij.symm _).1 (h.dual (d' := N - colr N Y i j) (by omega) ((hz_col hN h hij _).2 ⟨h0, rfl⟩))
    exact ⟨this.2, this.2 ▸ this.1⟩
  by_cases h0 : colr N Y i j = 0
  · refine .inl ⟨h0, by_contra fun h1 => (key j i hij.symm h1).2 h0⟩
  · have := key i j hij h0; exact .inr ⟨h0, this.2, by omega⟩

/-- two tables of maps with the same zero degrees have the same colour -/
theorem col_eq (hN : 3 ≤ N) (h : GoodN N Y) {i j : B} (hij : i ≠ j) {q : ℤ} (h0 : q ≠ 0 → ¬ HZ (Y i) ((Y j)⟦q⟧)) (h1 : q = 0 → ∀ d : ℤ, d ≠ 0 → HZ (Y i) ((Y j)⟦d⟧)) : colr N Y i j = q := by
  by_cases hq : q = 0
  · by_contra h2
    exact (hz_col hN h hij (colr N Y i j)).2 ⟨by rwa [hq] at h2, rfl⟩ (h1 hq _ (by rwa [hq] at h2))
  · exact ((hz_col hN h hij q).1 (h0 hq)).2

section Tr

variable {A E D X : C} {a : A ⟶ E} {b : E ⟶ D} {c : D ⟶ A⟦(1:ℤ)⟧}

theorem span_one {X Y : C} (h : Module.finrank ℂ (X ⟶ Y) ≤ 1) (hF : HomFin C) {f : X ⟶ Y} (hf : f ≠ 0) (g : X ⟶ Y) : ∃ t : ℂ, g = t • f := by
  have h1 : Module.finrank ℂ (X ⟶ Y) = 1 := by
    have : Module.finrank ℂ (X ⟶ Y) ≠ 0 := fun h0 => hf ((hz_iff hF).1 h0 f)
    omega
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' f hf).1 h1 g
  exact ⟨t, ht.symm⟩

/-- maps from both ends in one degree give two independent maps from the middle -/
theorem two_maps (hF : HomFin C) (H : Triangle.mk a b c ∈ distTriang C) (h1 : ¬ HZ A X) (h2 : ¬ HZ D X) (h3 : HZ (A⟦(1:ℤ)⟧) X) (h4 : HZ (D⟦(-1:ℤ)⟧) X) :
    ¬ Module.finrank ℂ (E ⟶ X) ≤ 1 := fun h => by
  obtain ⟨v, hv⟩ := not_forall.1 h1
  obtain ⟨u, hu⟩ := not_forall.1 h2
  obtain ⟨w, hw⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ H) v (h4 _)
  have hbu : b ≫ u ≠ 0 := fun h0 => hu (by
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ H u h0
    rw [hg, h3 g, comp_zero])
  obtain ⟨t, ht⟩ := span_one h hF hbu w
  apply hv
  have hz : a ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ H
  rw [hw]
  show a ≫ w = 0
  rw [ht, Linear.comp_smul, ← Category.assoc, hz, zero_comp, smul_zero]

/-- the connecting map between two lines: the middle has maps in the two degrees, or in none of them -/
theorem two_degs (hF : HomFin C) (hL : ∀ {X Y : C}, Module.finrank ℂ (X⟦(1:ℤ)⟧ ⟶ Y⟦(1:ℤ)⟧) = Module.finrank ℂ (X ⟶ Y)) (H : Triangle.mk a b c ∈ distTriang C)
    (k1 : Module.finrank ℂ (A ⟶ X) ≤ 1) (k2 : Module.finrank ℂ (D ⟶ X⟦(1:ℤ)⟧) ≤ 1) (h1 : ¬ HZ A X) (h2 : ¬ HZ D (X⟦(1:ℤ)⟧)) (h3 : HZ D X) (h4 : HZ A (X⟦(1:ℤ)⟧)) :
    HZ E X ↔ HZ E (X⟦(1:ℤ)⟧) := by
  have hz : a ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ H
  have hz2 : b ≫ c = 0 := comp_distTriang_mor_zero₂₃ _ H
  have hz3 : c ≫ a⟦(1:ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ H
  constructor
  · intro h
    by_contra h0
    obtain ⟨w, hw⟩ := not_forall.1 h0
    obtain ⟨u, hu⟩ := Triangle.yoneda_exact₂ _ H w (h4 _)
    replace hu : w = b ≫ u := hu
    have hu0 : u ≠ 0 := fun h0 => hw (by rw [hu, h0, comp_zero])
    obtain ⟨v, hv⟩ := not_forall.1 h1
    obtain ⟨t, ht⟩ := span_one k2 hF hu0 (c ≫ v⟦(1:ℤ)⟧')
    have h5 : t • w = 0 := by rw [hu, ← Linear.comp_smul, ← ht, ← Category.assoc, hz2, zero_comp]
    have h6 : c ≫ v⟦(1:ℤ)⟧' = 0 := by rw [ht, (smul_eq_zero.1 h5).resolve_right hw, zero_smul]
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ H) (v⟦(1:ℤ)⟧') h6
    have hg0 : g = 0 := (hz_shift (1:ℤ)).2 h g
    subst hg0
    exact hv (((shiftFunctor C (1:ℤ)).map_eq_zero_iff).1 (hg.trans comp_zero))
  · intro h
    by_contra h0
    obtain ⟨w, hw⟩ := not_forall.1 h0
    have hv : a ≫ w ≠ 0 := fun h0 => hw (by
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ H w h0
      rw [hg, h3 g, comp_zero])
    obtain ⟨u, hu⟩ := not_forall.1 h2
    obtain ⟨v', hv'⟩ := Triangle.yoneda_exact₃ _ H u (h _)
    have hv1 : (a ≫ w)⟦(1:ℤ)⟧' ≠ 0 := fun h0 => hv (((shiftFunctor C (1:ℤ)).map_eq_zero_iff).1 h0)
    obtain ⟨t, ht⟩ := span_one (hL.trans_le k1) hF hv1 v'
    apply hu
    rw [hv']
    show c ≫ v' = 0
    rw [ht, Functor.map_comp, Linear.comp_smul, ← Category.assoc, hz3, zero_comp, smul_zero]

end Tr

end Gen

end COLCAT

namespace COLCAT

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD TOPN

open NONCYC (HomFin hz_iff fr_iso)

universe v u w

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w} {N : ℤ} {Y W : B → C} {k : B}

/-- the two kinds of places of a forward tilt -/
theorem place (hN : 3 ≤ N) (h : GoodN N Y) (t : Fwd Y k W) {j : B} (hj : j ≠ k) : (colr N Y j k ≠ 1 ∧ Nonempty (W j ≅ Y j)) ∨
    (colr N Y j k = 1 ∧ ∃ (a : Y k ⟶ W j) (b : W j ⟶ Y j) (c : Y j ⟶ (Y k)⟦(1:ℤ)⟧), c ≠ 0 ∧ Triangle.mk a b c ∈ distTriang C) := by
  rcases t.2 j hj with ⟨h1, h2⟩ | ⟨h1, a, b, c, hc, H⟩
  · exact .inl ⟨fun h0 => (hz_col hN h hj 1).2 ⟨one_ne_zero, h0⟩ h1, h2⟩
  · exact .inr ⟨((hz_col hN h hj 1).1 (fun h0 => hc (h0 c))).2, a, b, c, hc, H⟩

/-- maps into the new member at `k` -/
theorem into_k (t : Fwd Y k W) (E : C) (d : ℤ) : HZ E ((W k)⟦d⟧) ↔ HZ E ((Y k)⟦1 + d⟧) := by
  obtain ⟨e⟩ := t.1
  exact ⟨fun h => h.isoR ((shc _ rfl).symm ≪≫ shi d e.symm), fun h => h.isoR (shi d e ≪≫ shc _ rfl)⟩

theorem ne_col (hN : 3 ≤ N) (h : GoodN N Y) {i j : B} (hij : i ≠ j) {d : ℤ} (hd : colr N Y i j ≠ d) : HZ (Y i) ((Y j)⟦d⟧) := by
  by_contra h0; exact hd ((hz_col hN h hij d).1 h0).2

theorem nz_col (hN : 3 ≤ N) (h : GoodN N Y) {i j : B} (hij : i ≠ j) (h0 : colr N Y i j ≠ 0) : ¬ HZ (Y i) ((Y j)⟦colr N Y i j⟧) := (hz_col hN h hij _).2 ⟨h0, rfl⟩

theorem sphN (hN : 3 ≤ N) (h : GoodN N Y) (i : B) : ¬ HZ (Y i) ((Y i)⟦N⟧) := fun h0 => by
  have h1 := h.sph i N
  rw [DICT.fr_zero h0] at h1
  simp at h1

/-- (i), the place with a triangle -/
theorem one_B (hF : HomFin C) (hN : 3 ≤ N) (h : GoodN N Y) (hW : GoodN N W) (t : Fwd Y k W) {i : B} (hi : i ≠ k) (h1 : colr N Y i k = 1) (T : Tri (Y k) (W i) (Y i)) : colr N W i k = N - 1 := by
  refine ((hz_col hN hW hi (N - 1)).1 fun h0 => ?_).2
  have h2 : HZ (W i) ((Y k)⟦N⟧) := by have := (into_k t (W i) (N - 1)).1 h0; rwa [show 1 + (N - 1) = N by omega] at this
  refine sphN hN h k (T.inv.hzL ?_ h2)
  have h3 : HZ (Y i) ((Y k)⟦N + 1⟧) := ne_col hN h hi (by omega)
  exact (hz_sh (n := -1) (a := N + 1) (b := N) (by omega)).2 h3

/-- after the tilt a member with a triangle has maps to the shifts of `Y k` in degree `N` only -/
theorem only_N (hF : HomFin C) (hN : 3 ≤ N) (h : GoodN N Y) (hW : GoodN N W) (t : Fwd Y k W) {i : B} (hi : i ≠ k) (h1 : colr N Y i k = 1) (T : Tri (Y k) (W i) (Y i)) {n : ℤ} (hn : n ≠ N) : HZ (W i) ((Y k)⟦n⟧) := by
  have := (into_k t (W i) (n - 1)).1 (ne_col hN hW hi (by rw [one_B hF hN h hW t hi h1 T]; omega))
  rwa [show 1 + (n - 1) = n by omega] at this

/-- (i) -/
theorem rule_one (hF : HomFin C) (hN : 3 ≤ N) (h : GoodN N Y) (hW : GoodN N W) (t : Fwd Y k W) {i : B} (hi : i ≠ k) :
    colr N W i k = if colr N Y i k = 0 then 0 else if colr N Y i k = 1 then N - 1 else colr N Y i k - 1 := by
  rcases place hN h t hi with ⟨h1, ⟨e⟩⟩ | ⟨h1, a, b, c, hc, H⟩
  · refine col_eq hN hW hi (fun h0 h2 => ?_) (fun h0 d hd => ?_)
    · have h3 : colr N Y i k ≠ 0 := fun h3 => h0 (ite_eq_left h3)
      rw [ite_eq_right h3, ite_eq_right h1] at h2
      have h4 := (into_k t (W i) _).1 h2
      rw [show 1 + (colr N Y i k - 1) = colr N Y i k by omega] at h4
      exact nz_col hN h hi h3 (h4.isoL e.symm)
    · have h3 : colr N Y i k = 0 := by
        by_contra h3
        rw [ite_eq_right h3, ite_eq_right h1] at h0; omega
      by_cases h5 : (1 : ℤ) + d = 0
      · by_contra h6
        have := ((hz_col hN hW hi d).1 h6).2
        have := col_range hW hN (i := i) (j := k); omega
      · exact (into_k t (W i) d).2 ((ne_col hN h hi (by omega)).isoL e)
  · rw [ite_eq_right (by omega), ite_eq_left h1]
    exact one_B hF hN h hW t hi h1 (Tri.of H)

/-- (ii), two triangles, one direction outside the degree `N - 1` -/
theorem two_fwd (hF : HomFin C) (hN : 3 ≤ N) (h : GoodN N Y) (hW : GoodN N W) (t : Fwd Y k W) {i l : B} (hi : i ≠ k) (hl : l ≠ k) (hil : i ≠ l) (h1 : colr N Y i k = 1) (h2 : colr N Y l k = 1)
    (T : Tri (Y k) (W i) (Y i)) (T' : Tri (Y k) (W l) (Y l)) {d : ℤ} (hd : d ≠ N - 1) (h0 : ¬ HZ (Y i) ((Y l)⟦d⟧)) : ¬ HZ (W i) ((W l)⟦d⟧) := fun h3 => by
  have hkl : colr N Y k l = N - 1 := by have := (tab_of_good hN h k l hl.symm).2.2; omega
  have hd1 : d ≤ N - 1 := ((hz_col hN h hil d).1 h0).2 ▸ (col_range h hN).2
  have h4 : HZ (W i) ((Y l)⟦d⟧) := (T'.rot.shift d).hzR h3 ((only_N hF hN h hW t hi h1 T (n := 1 + d) (by omega)).isoR (shc _ rfl))
  refine h0 (T.rot.hzL h4 ?_)
  exact (hz_sh (n := 1) (a := d - 1) (b := d) (by omega)).2 (ne_col hN h hl.symm (by omega))

theorem two_bwd (hF : HomFin C) (hN : 3 ≤ N) (h : GoodN N Y) (hW : GoodN N W) (t : Fwd Y k W) {i l : B} (hi : i ≠ k) (hl : l ≠ k) (hil : i ≠ l) (h1 : colr N Y i k = 1) (h2 : colr N Y l k = 1)
    (T : Tri (Y k) (W i) (Y i)) (T' : Tri (Y k) (W l) (Y l)) {d : ℤ} (hd : d ≠ N - 1) (h0 : ¬ HZ (W i) ((W l)⟦d⟧)) : ¬ HZ (Y i) ((Y l)⟦d⟧) := fun h3 => by
  have hkl : colr N Y k l = N - 1 := by have := (tab_of_good hN h k l hl.symm).2.2; omega
  have hd1 : d ≤ N - 1 := ((hz_col hN hW hil d).1 h0).2 ▸ (col_range hW hN).2
  have h4 : HZ (W i) ((Y l)⟦d⟧) := T.hzL (ne_col hN h hl.symm (by omega)) h3
  exact h0 ((T'.shift d).hzR (only_N hF hN h hW t hi h1 T (by omega)) h4)

/-- (ii) -/
theorem rule_two (hF : HomFin C) (hN : 3 ≤ N) (h : GoodN N Y) (hW : GoodN N W) (t : Fwd Y k W) {i l : B} (hi : i ≠ k) (hl : l ≠ k) (hil : i ≠ l) (hc : colr N Y i k = 1 ↔ colr N Y l k = 1) : colr N W i l = colr N Y i l := by
  rcases place hN h t hi with ⟨h1, ⟨e⟩⟩ | ⟨h1, a, b, c, -, H⟩
  · rcases place hN h t hl with ⟨h2, ⟨f⟩⟩ | ⟨h2, -⟩
    · exact col_eq hN hW hil (fun h0 h3 => nz_col hN h hil h0 (h3.iso e.symm (shi _ f.symm))) fun h0 d hd => (ne_col hN h hil (by omega)).iso e (shi _ f)
    · exact absurd (hc.2 h2) h1
  · rcases place hN h t hl with ⟨h2, -⟩ | ⟨h2, a', b', c', -, H'⟩
    · exact absurd (hc.1 h1) h2
    have T : Tri (Y k) (W i) (Y i) := Tri.of H
    have T' : Tri (Y k) (W l) (Y l) := Tri.of H'
    have u1 := tab_of_good hN h i l hil
    have u2 := tab_of_good hN hW i l hil
    have f1 := fun hd h0 => ((hz_col hN hW hil _).1 (two_fwd hF hN h hW t hi hl hil h1 h2 T T' (d := colr N Y i l) hd h0)).2
    have f2 := fun hd h0 => ((hz_col hN hW hil.symm _).1 (two_fwd hF hN h hW t hl hi hil.symm h2 h1 T' T (d := colr N Y l i) hd h0)).2
    have b1 := fun hd h0 => ((hz_col hN h hil _).1 (two_bwd hF hN h hW t hi hl hil h1 h2 T T' (d := colr N W i l) hd h0)).2
    have b2 := fun hd h0 => ((hz_col hN h hil.symm _).1 (two_bwd hF hN h hW t hl hi hil.symm h2 h1 T' T (d := colr N W l i) hd h0)).2
    by_cases q0 : colr N Y i l = 0
    · by_contra hne
      have q1 : colr N W i l ≠ 0 := by omega
      by_cases q2 : colr N W i l = N - 1
      · have := b2 (by omega) (nz_col hN hW hil.symm (by omega)); omega
      · have := b1 q2 (nz_col hN hW hil q1); omega
    · by_cases q2 : colr N Y i l = N - 1
      · have := f2 (by omega) (nz_col hN h hil.symm (by omega)); omega
      · exact f1 q2 (nz_col hN h hil q0)

end Gen

end COLCAT

namespace COLCAT

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD TOPN

open NONCYC (HomFin hz_iff fr_iso)

universe v u w

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w} {N : ℤ} {Y W : B → C} {k : B}

theorem fr_sh1 [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] {X Z : C} : Module.finrank ℂ (X⟦(1:ℤ)⟧ ⟶ Z⟦(1:ℤ)⟧) = Module.finrank ℂ (X ⟶ Z) :=
  (LinearEquiv.ofBijective ((shiftFunctor C (1:ℤ)).mapLinearMap ℂ) ⟨(shiftFunctor C (1:ℤ)).map_injective, (shiftFunctor C (1:ℤ)).map_surjective⟩).finrank_eq.symm

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

/-- maps out of the middle of `Y_k → W_i → Y_i`, outside the two degrees -/
theorem thr_out (hN : 3 ≤ N) (h : GoodN N Y) {i l : B} (hi : i ≠ k) (hl : l ≠ k) (hil : i ≠ l) (T : Tri (Y k) (W i) (Y i)) {d : ℤ} (h1 : colr N Y i l ≠ d) (h2 : colr N Y k l ≠ d) : HZ (W i) ((Y l)⟦d⟧) :=
  T.hzL (ne_col hN h hl.symm h2) (ne_col hN h hil h1)

/-- two colours that are not 0 differ by one -/
theorem thr_shift (hF : HomFin C) (hN : 3 ≤ N) (h : GoodN N Y) (hW : GoodN N W) (t : Fwd Y k W) {i l : B} (hi : i ≠ k) (hl : l ≠ k) (hil : i ≠ l) (h1 : colr N Y i k = 1) (h2 : colr N Y l k ≠ 1)
    (p0 : colr N Y k l ≠ 0) (q0 : colr N Y i l ≠ 0) : colr N Y i l = colr N Y k l + 1 := by
  rcases place hN h t hi with ⟨h3, -⟩ | ⟨-, a, b, c, -, H⟩
  · exact absurd h1 h3
  rcases place hN h t hl with ⟨-, ⟨f⟩⟩ | ⟨h3, -⟩
  swap
  · exact absurd h3 h2
  by_contra hne
  have T : Tri (Y k) (W i) (Y i) := Tri.of H
  have hf : ∀ d, ¬ HZ (W i) ((Y l)⟦d⟧) → ¬ HZ (W i) ((W l)⟦d⟧) := fun d hd h0 => hd (h0.isoR (shi d f.symm))
  have m1 : ¬ HZ (W i) ((Y l)⟦colr N Y k l⟧) := fun h0 => nz_col hN h hl.symm p0 (T.inv.hzL ((hz_sh (n := -1) (a := colr N Y k l + 1) (by omega)).2 (ne_col hN h hil hne)) h0)
  have m2 : ¬ HZ (W i) ((Y l)⟦colr N Y i l⟧) := fun h0 => nz_col hN h hil q0 (T.rot.hzL h0 ((hz_sh (n := 1) (a := colr N Y i l - 1) (by omega)).2 (ne_col hN h hl.symm (by omega))))
  have hpq := hW.uniq i l hil _ _ (hf _ m1) (hf _ m2)
  have n1 := nz_col hN h hl.symm p0
  rw [hpq] at n1 hne
  refine two_maps hF H n1 (nz_col hN h hil q0) ?_ ?_ (by rw [← fr_iso (Iso.refl _) (shi _ f)]; exact hW.le_one i l hil _)
  · exact (hz_sh (n := 1) (a := colr N Y i l - 1) (by omega)).2 (ne_col hN h hl.symm (by omega))
  · exact (hz_sh (n := -1) (a := colr N Y i l + 1) (by omega)).2 (ne_col hN h hil (by omega))

/-- (iii) -/
theorem rule_thr (hF : HomFin C) (hN : 3 ≤ N) (h : GoodN N Y) (hW : GoodN N W) (t : Fwd Y k W) {i l : B} (hi : i ≠ k) (hl : l ≠ k) (hil : i ≠ l) (h1 : colr N Y i k = 1) (h2 : colr N Y l k ≠ 1) :
    colr N W i l = if colr N Y k l = 0 then colr N Y i l else if colr N Y i l = 0 then colr N Y k l else 0 := by
  have hsh := thr_shift hF hN h hW t hi hl hil h1 h2
  rcases place hN h t hi with ⟨h3, -⟩ | ⟨-, a, b, c, -, H⟩
  · exact absurd h1 h3
  rcases place hN h t hl with ⟨-, ⟨f⟩⟩ | ⟨h3, -⟩
  swap
  · exact absurd h3 h2
  have T : Tri (Y k) (W i) (Y i) := Tri.of H
  by_cases p0 : colr N Y k l = 0
  · rw [ite_eq_left p0]
    refine col_eq hN hW hil (fun q0 h0 => ?_) fun q0 d hd => (thr_out hN h hi hl hil T (by omega) (by omega)).isoR (shi d f)
    exact nz_col hN h hil q0 (T.rot.hzL (h0.isoR (shi _ f.symm)) ((hz_sh (n := 1) (a := colr N Y i l - 1) (by omega)).2 (by
      by_cases hq : colr N Y i l - 1 = 0
      · rw [hq]; exact (show HZ (Y k) (Y l) from h.smc.orth k l hl.symm).isoR (sh0 _)
      · exact ne_col hN h hl.symm (by omega))))
  rw [ite_eq_right p0]
  by_cases q0 : colr N Y i l = 0
  · rw [ite_eq_left q0]
    refine col_eq hN hW hil (fun _ h0 => ?_) fun h0 => absurd h0 p0
    have := (col_range h hN (i := k) (j := l)).1
    exact nz_col hN h hl.symm p0 (T.inv.hzL ((hz_sh (n := -1) (a := colr N Y k l + 1) (by omega)).2 (ne_col hN h hil (by omega))) (h0.isoR (shi _ f.symm)))
  rw [ite_eq_right q0]
  have hs := hsh p0 q0
  have e := shc (Y l) (show colr N Y k l + 1 = colr N Y i l by omega)
  have key := two_degs hF fr_sh1 H (X := (Y l)⟦colr N Y k l⟧) (h.le_one k l hl.symm _) (by rw [fr_iso (Iso.refl _) e]; exact h.le_one i l hil _) (nz_col hN h hl.symm p0)
    (fun h0 => nz_col hN h hil q0 (h0.isoR e.symm)) (ne_col hN h hil (by omega)) ((ne_col hN h hl.symm (by omega)).isoR e)
  have hf : ∀ d, ¬ HZ (W i) ((W l)⟦d⟧) → ¬ HZ (W i) ((Y l)⟦d⟧) := fun d hd h0 => hd (h0.isoR (shi d f))
  have hg : ∀ d, ¬ HZ (W i) ((Y l)⟦d⟧) → ¬ HZ (W i) ((W l)⟦d⟧) := fun d hd h0 => hd (h0.isoR (shi d f.symm))
  have z1 : HZ (W i) ((Y l)⟦colr N Y k l⟧) := by
    by_contra h0
    have h3 : ¬ HZ (W i) ((Y l)⟦colr N Y i l⟧) := fun h4 => h0 (key.2 (h4.isoR e))
    have := hW.uniq i l hil _ _ (hg _ h0) (hg _ h3); omega
  have z2 : HZ (W i) ((Y l)⟦colr N Y i l⟧) := (key.1 z1).isoR e.symm
  refine col_eq hN hW hil (fun h0 => absurd rfl h0) fun _ d hd => ?_
  refine HZ.isoR ?_ (shi d f)
  by_cases d1 : colr N Y k l = d
  · rw [← d1]; exact z1
  by_cases d2 : colr N Y i l = d
  · rw [← d2]; exact z2
  exact thr_out hN h hi hl hil T d2 d1

/-- **5.4 (b).** The colours of a forward tilt of a `GoodN` collection come from the old ones by the flip rule -/
theorem flip_of (hF : HomFin C) (hN : 3 ≤ N) (h : GoodN N Y) (hW : GoodN N W) (t : Fwd Y k W) : Flip N (colr N Y) (colr N W) k where
  one _ hi := rule_one hF hN h hW t hi
  two _ _ hi hl hil hc := rule_two hF hN h hW t hi hl hil hc
  thr _ _ hi hl hil h1 h2 := rule_thr hF hN h hW t hi hl hil h1 h2
  fou i l _ _ hil _ _ := by
    have := (tab_of_good hN hW i l hil).2.2
    split_ifs <;> omega

/-- **5.4 (a).** The classes after the tilt -/
theorem cls_of (hN : 3 ≤ N) (h : GoodN N Y) (t : Fwd Y k W) : cls (W k) = -cls (Y k) ∧ ∀ j, j ≠ k → cls (W j) = if colr N Y j k = 1 then cls (Y j) + cls (Y k) else cls (Y j) := by
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨e⟩ := t.1
    rw [Addv.iso cls_add e, Addv.sh cls_add]
  · rcases place hN h t hj with ⟨h1, ⟨e⟩⟩ | ⟨h1, a, b, c, -, H⟩
    · rw [ite_eq_right h1, Addv.iso cls_add e]
    · rw [ite_eq_left h1]
      exact (Addv.tri cls_add (Tri.of H)).trans (add_comm _ _)

end Gen

end COLCAT

namespace COLCAT

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD TOPN HEARTN DN

open NONCYC (HomFin hz_iff fr_iso)

universe w

def UNIT_COLCAT : Prop := ∀ N : ℤ, 3 ≤ N → ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], REDUC.DynR B →
  ∀ S : B → DQN B N, Simples N B S → ∀ Y : B → DQN B N, Rch S Y →
    (∀ i j, i ≠ j → ∀ d : ℤ, Module.finrank ℂ (Y i ⟶ (Y j)⟦d⟧) = if d ≠ 0 ∧ colr N Y i j = d then 1 else 0) ∧ Tab N (colr N Y) ∧
    ∀ (k : B) (Y' : B → DQN B N), Fwd Y k Y' →
      (cls (Y' k) = -cls (Y k) ∧ ∀ j, j ≠ k → cls (Y' j) = if colr N Y j k = 1 then cls (Y j) + cls (Y k) else cls (Y j)) ∧
      Flip N (colr N Y) (colr N Y') k ∧ Shf (colr N Y) k

theorem unitProof_COLCAT : UNIT_COLCAT := by
  intro N hN B _ _ _ _ hB S hS Y hY
  have hb := base_dqn hN hB hS
  obtain ⟨t1, -, t2⟩ := (TWISTN.unitProof_TWISTN N hN B).2 (REDUC.dyn_circ hB)
  have good : ∀ {X : B → DQN B N}, Rch S X → GoodN N X := fun hX => reach_good (s := fun T => ∃ i, IsSimpleAtN N i T) hb (fun a => ⟨a, hS a⟩) (fun a => by
    obtain ⟨T, hT⟩ := t1 a (S a) (hS a)
    exact ⟨T, hT, (t2 a (S a) T (hS a) hT).1⟩) hX
  have h := good hY
  refine ⟨fun i j hij d => ?_, tab_of_good hN h, fun k Y' t => ⟨cls_of hN h t, flip_of hb.fin hN h (good (.fwd hY t)) t, fun i l hi hl hil h1 h2 p0 q0 => thr_shift hb.fin hN h (good (.fwd hY t)) t hi hl hil h1 h2 p0 q0⟩⟩
  have h1 := hz_col hN h hij d
  have h2 := h.le_one i j hij d
  have h3 := hz_iff (E := Y i) (F := (Y j)⟦d⟧) hb.fin
  split_ifs with hc
  · have : Module.finrank ℂ (Y i ⟶ (Y j)⟦d⟧) ≠ 0 := fun h0 => h1.2 hc (h3.1 h0)
    omega
  · exact h3.2 (by_contra fun h0 => hc (h1.1 h0))

end COLCAT
