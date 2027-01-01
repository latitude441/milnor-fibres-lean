/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.IsCoord
public import Library.MilnorTools.AcyclicOfFinrank

@[expose] public section

/-!
# At most one extension between two objects of a tilted collection

HAND PROOF. `S` is a simple-minded collection in a triangulated category with finite-dimensional spaces of maps, `Hrt S` is its heart, and `rf` is an integral bilinear form with `dim Hom(E, F) - dim Hom(E, F[1]) = rf(e, f)` for objects of the heart with the class vectors `e`, `f` (`K3c`). The heart has no second extensions in the sense of `K3d`.
(1) `k9`: if the quiver is an orientation of a diagram with labels 2 and 3 of a finite Coxeter group, then `rf(x, x)` is the form of the group at `x`, because `cos(π/3) = 1/2`. The form is positive definite and `rf` has integral values, so `rf(x, x) ≥ 1` for `x ≠ 0`.
(2) `same_side`: let `T`, `T'` be spherical objects of the heart with no maps between them. With the class vectors `t`, `t' ≥ 0`, `1 ≤ rf(t + t', t + t') = 2 - dim Hom(T, T'[1]) - dim Hom(T', T[1])`. So the sum of the two dimensions is at most 1.
(3) `not_both`: let `F → T` be a non-zero map of the heart, with only scalar endomorphisms of `T` and `F` and no extensions `T → F[1]`, `T → T[1]`, `F → F[1]`. Then `Hom(F, T[1]) = 0`. Factor the map through its image; `K3d` lifts the extension class. If the lifted class is `0`, `T` is a retract of the image, and a map `F → T[1]` factors through `F → F[1]`, which is `0`. If not, `F` is a retract of the image, and the map
factors through `T → T[1]`, which is `0`.
(4) `two_sides`: let `T`, `F` be spherical objects of the heart with no maps `T → F` and `T → F[1]`. By (3), one of the spaces `Hom(F, T)`, `Hom(F, T[1])` is `0`. The form is `≥ 1` at `f + t` and at `f - t`, so the other space has a dimension at most 1. Duality (`Perf`) changes `Hom(T, F[2])` into `Hom(F, T[1])`.
(5) `g1`: let `Y` be a simple-minded collection in the interval of `S`, with spherical objects. Each `Y_i` is in the heart or is the shift by 1 of an object of the heart. So each pair is of the type in (2), up to a shift, or of the type in (4). In all cases `dim Hom(Y_i, Y_j[1]) + dim Hom(Y_j, Y_i[1]) ≤ 1`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace NONCYC

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD KTWIST

universe v u w

section Defs

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] {B : Type w}

/-- all spaces of maps are finite-dimensional -/
def HomFin (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] : Prop := ∀ E F : C, Module.Finite ℂ (E ⟶ F)

/-- the form `⟨e,f⟩ = ∑ e_i f_i - ∑ n(j,i) e_i f_j`; `n i j` = the number of the arrows `i → j` gives `SKEL.eul` -/
def rf [Fintype B] (n : B → B → ℕ) (e f : B → ℤ) : ℤ := ∑ i, e i * f i - ∑ i, ∑ j, (n j i : ℤ) * e i * f j

/-- the Ringel formula for the heart of `S` and the form of `n` (the text of `SKEL.K3c` for a general category) -/
def K3c [Fintype B] (n : B → B → ℕ) (S : B → C) : Prop := ∀ (E F : C) (e f : B → ℤ), Hrt S E → Hrt S F → cls E = ∑ i, e i • cls (S i) → cls F = ∑ i, f i • cls (S i) →
  (Module.finrank ℂ (E ⟶ F) : ℤ) - Module.finrank ℂ (E ⟶ F⟦(1:ℤ)⟧) = rf n e f

/-- no second extensions inside the heart of `S` (the text of `SKEL.K3d` for a general category) -/
def K3d (S : B → C) : Prop := ∀ (F' F F'' N : C) (a : F' ⟶ F) (b : F ⟶ F'') (c : F'' ⟶ F'⟦(1:ℤ)⟧), Triangle.mk a b c ∈ distTriang C → Hrt S F' → Hrt S F → Hrt S F'' → Hrt S N →
  (∀ y : F' ⟶ N⟦(1:ℤ)⟧, ∃ x : F ⟶ N⟦(1:ℤ)⟧, a ≫ x = y) ∧ ∀ y : N ⟶ F''⟦(1:ℤ)⟧, ∃ x : N ⟶ F⟦(1:ℤ)⟧, x ≫ b⟦(1:ℤ)⟧' = y

end Defs

end NONCYC

namespace NONCYC

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD KTWIST

universe v u w

section Form

variable {B : Type w} [Fintype B] (n : B → B → ℕ)

theorem rf_add_left (e e' f : B → ℤ) : rf n (e + e') f = rf n e f + rf n e' f := by
  simp only [rf, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]; ring

theorem rf_add_right (e f f' : B → ℤ) : rf n e (f + f') = rf n e f + rf n e f' := by
  simp only [rf, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

theorem rf_sub_left (e e' f : B → ℤ) : rf n (e - e') f = rf n e f - rf n e' f := by
  have := rf_add_left n (e - e') e' f; rw [sub_add_cancel] at this; linarith

theorem rf_sub_right (e f f' : B → ℤ) : rf n e (f - f') = rf n e f - rf n e f' := by
  have := rf_add_right n e (f - f') f'; rw [sub_add_cancel] at this; linarith

theorem rf_zero (f : B → ℤ) : rf n 0 f = 0 := by simp [rf]

end Form

/-- K9 -/
theorem k9 {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hs : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3)
    [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : VIII10C.IsOrient M) (x : B → ℤ) (hx : x ≠ 0) : 1 ≤ rf (fun i j : B => Fintype.card (i ⟶ j)) x x := by
  let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => (x i : ℝ)
  have hv : v ≠ 0 := fun h => hx (funext fun i => by
    have := DFunLike.congr_fun h i
    simpa [v] using this)
  have h1 := F16.Glue.geometricForm_pos cs v hv
  have h2 : F16.CoxeterMatrix.geometricForm M v v = ∑ i, ∑ j, (x i : ℝ) * (x j) * -Real.cos (Real.pi / M i j) := by
    simp only [F16.CoxeterMatrix.geometricForm, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype _ _ (by simp), LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [v]; ring
  have h3 : ∀ i j, -Real.cos (Real.pi / M i j) = (if i = j then 1 else 0) - (((Fintype.card (j ⟶ i)) : ℝ) + (Fintype.card (i ⟶ j))) / 2 := fun i j => by
    have h4 := hQ i j
    have h5 : (((Fintype.card (j ⟶ i)) : ℝ) + (Fintype.card (i ⟶ j))) = if M i j = 3 then 1 else 0 := by
      rw [add_comm]; exact_mod_cast h4
    rw [h5]
    by_cases hij : i = j
    · subst hij; simp
    · rcases hs i j hij with h | h
      · simp [h, hij]
      · simp [h, hij, Real.cos_pi_div_three]
  have h6 : ∑ i, ∑ j, (x i : ℝ) * (x j) * ((Fintype.card (i ⟶ j)) : ℝ) = ∑ i, ∑ j, (x i : ℝ) * (x j) * ((Fintype.card (j ⟶ i)) : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h7 : F16.CoxeterMatrix.geometricForm M v v = (rf (fun i j : B => Fintype.card (i ⟶ j)) x x : ℝ) := by
    rw [h2]
    have h8 : ∀ i j, (x i : ℝ) * (x j) * -Real.cos (Real.pi / M i j) = (if i = j then (x i : ℝ) * x j else 0) - ((x i : ℝ) * (x j) * ((Fintype.card (j ⟶ i)) : ℝ)) / 2 - ((x i : ℝ) * (x j) * ((Fintype.card (i ⟶ j)) : ℝ)) / 2 := fun i j => by
      rw [h3]; split_ifs <;> ring
    simp only [h8, Finset.sum_sub_distrib, ← Finset.sum_div, h6, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h9 : ∑ i, ∑ j, (x i : ℝ) * (x j) * ((Fintype.card (j ⟶ i)) : ℝ) = ∑ i, ∑ j, ((Fintype.card (j ⟶ i)) : ℝ) * (x i : ℝ) * (x j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h9]
    simp only [rf]; push_cast; ring
  rw [h7] at h1
  have : 0 < rf (fun i j : B => Fintype.card (i ⟶ j)) x x := by exact_mod_cast h1
  omega

end NONCYC

namespace NONCYC

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD KTWIST

universe v u w

section Move

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

theorem fr_iso {E F E' F' : C} (a : E ≅ E') (b : F ≅ F') : Module.finrank ℂ (E ⟶ F) = Module.finrank ℂ (E' ⟶ F') := LinearEquiv.finrank_eq (Linear.homCongr ℂ a b)

theorem fr_map (Φ : C ⥤ C) [Φ.Full] [Φ.Faithful] [Φ.Additive] [Φ.Linear ℂ] (E F : C) : Module.finrank ℂ (Φ.obj E ⟶ Φ.obj F) = Module.finrank ℂ (E ⟶ F) :=
  (LinearEquiv.finrank_eq (LinearEquiv.ofBijective (Φ.mapLinearMap ℂ (X := E) (Y := F)) ⟨Φ.map_injective, Φ.map_surjective⟩)).symm

theorem sph3_iso {S S' : C} (e : S ≅ S') (h : Sph3 S) : Sph3 S' := fun m => (fr_iso e (shi m e)).symm.trans (h m)

theorem sph3_map (Φ : C ⥤ C) [Φ.Full] [Φ.Faithful] [Φ.Additive] [Φ.Linear ℂ] (hs : ∀ X (n : ℤ), Nonempty (Φ.obj (X⟦n⟧) ≅ (Φ.obj X)⟦n⟧)) {S : C} : Sph3 (Φ.obj S) ↔ Sph3 S :=
  forall_congr' fun m => by
    obtain ⟨e⟩ := hs S m
    rw [fr_iso (Iso.refl _) e.symm, fr_map]

theorem perf_iso {S S' : C} (e : S ≅ S') (h : Perf S) : Perf S' := fun E => by
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · obtain ⟨g, hg⟩ := (h E).1 (e.hom ≫ f) (fun h0 => hf (by rw [← cancel_epi e.hom, h0, comp_zero]))
    refine ⟨g ≫ (shi 3 e).hom, fun h0 => hg ?_⟩
    rw [← cancel_mono (shi 3 e).hom, Category.assoc, Category.assoc, h0, comp_zero, zero_comp]
  · obtain ⟨f, hf⟩ := (h E).2 (g ≫ (shi 3 e).inv) (fun h0 => hg (by rw [← cancel_mono (shi 3 e).inv, h0, zero_comp]))
    refine ⟨e.inv ≫ f, fun h0 => hf ?_⟩
    rw [← cancel_epi e.inv, ← Category.assoc, ← Category.assoc, h0, zero_comp, comp_zero]

theorem perf_map (Φ : C ⥤ C) [Φ.IsEquivalence] [Φ.Additive] (hs : ∀ X (n : ℤ), Nonempty (Φ.obj (X⟦n⟧) ≅ (Φ.obj X)⟦n⟧)) {S : C} (h : Perf S) : Perf (Φ.obj S) := fun E => by
  let e : Φ.obj (Φ.objPreimage E) ≅ E := Φ.objObjPreimageIso E
  obtain ⟨σ⟩ := hs S 3
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · obtain ⟨f', hf'⟩ := Φ.map_surjective (f ≫ e.inv)
    obtain ⟨g', hg'⟩ := (h _).1 f' (by
      rintro rfl
      rw [Φ.map_zero] at hf'
      exact hf (by rw [← cancel_mono e.inv, ← hf', zero_comp]))
    refine ⟨e.inv ≫ Φ.map g' ≫ σ.hom, fun h0 => hg' (Φ.map_injective ?_)⟩
    rw [Φ.map_comp, hf', Φ.map_zero, ← cancel_mono σ.hom, zero_comp, ← h0]; simp only [Category.assoc]
  · obtain ⟨g', hg'⟩ := Φ.map_surjective (e.hom ≫ g ≫ σ.inv)
    obtain ⟨f', hf'⟩ := (h _).2 g' (by
      rintro rfl
      rw [Φ.map_zero] at hg'
      exact hg (by rw [← cancel_mono σ.inv, ← cancel_epi e.hom, ← hg', zero_comp, comp_zero]))
    refine ⟨Φ.map f' ≫ e.hom, fun h0 => hf' (Φ.map_injective ?_)⟩
    rw [Φ.map_comp, hg', Φ.map_zero, ← Category.assoc, ← Category.assoc, h0, zero_comp]

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

theorem sph3_shift {S : C} (n : ℤ) : Sph3 (S⟦n⟧) ↔ Sph3 S := sph3_map (shiftFunctor C n) fun X m => ⟨(shiftFunctorComm C m n).app X⟩

omit [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem perf_shift {S : C} (n : ℤ) (h : Perf S) : Perf (S⟦n⟧) := perf_map (shiftFunctor C n) (fun X m => ⟨(shiftFunctorComm C m n).app X⟩) h

omit [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem aut_perf {Θ : C ⥤ C} (h : Aut3 Θ) {S : C} (hS : Perf S) : Perf (Θ.obj S) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  exact perf_map Θ (fun X n => ⟨(Θ.commShiftIso n).app X⟩) hS

omit [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem aut_sph {Θ : C ⥤ C} (h : Aut3 Θ) {S : C} (hS : Sph3 S) : Sph3 (Θ.obj S) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  exact (sph3_map Θ (fun X n => ⟨(Θ.commShiftIso n).app X⟩)).2 hS

end Move

section Heart

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w}

/-- step 5: `Hom(F,T)` and `Hom(F,T[1])` are not both different from 0 -/
theorem not_both [IsTriangulated C] {S : B → C} (hS : SMC S) (hd : K3d S) {T F : C} (hT : Hrt S T) (hF : Hrt S F) (eT : ∀ x : T ⟶ T, ∃ c : ℂ, x = c • 𝟙 T)
    (eF : ∀ x : F⟦(1:ℤ)⟧ ⟶ F⟦(1:ℤ)⟧, ∃ c : ℂ, x = c • 𝟙 _) (hTF : HZ T (F⟦(1:ℤ)⟧)) (hTT : HZ T (T⟦(1:ℤ)⟧)) (hFF : HZ F (F⟦(1:ℤ)⟧)) (g : F ⟶ T) (hg : g ≠ 0) : HZ F (T⟦(1:ℤ)⟧) := by
  obtain ⟨K, I, Q, i, p, δ, j, v, d', H1, H2, hpj, hK, hI, hQ⟩ := m1c2 S hS F T g hF hT
  obtain ⟨e', he'⟩ := (hd K F I Q i p δ H1 hK hF hI hQ).2 d'
  obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ _ H2 e' (hTF _)
  dsimp at w hw
  obtain ⟨c, hc⟩ := eF (p⟦(1:ℤ)⟧' ≫ w)
  have h1 : e' = c • e' := by
    conv_lhs => rw [hw, ← he', Category.assoc, hc, Linear.comp_smul, Category.comp_id]
  intro z
  by_cases h0 : e' = 0
  · have hd0 : d' = 0 := by rw [← he', h0, zero_comp]
    obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ H2 (𝟙 Q) (by dsimp; rw [hd0, comp_zero])
    dsimp at s hs
    obtain ⟨c', hc'⟩ := eT (v ≫ s)
    have hjv : j ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ H2
    have hj : j ≠ 0 := fun h => hg (by rw [← hpj, h, comp_zero])
    have h2 : c' • j = 0 := by
      have : j ≫ v ≫ s = c' • j := by rw [hc', Linear.comp_smul, Category.comp_id]
      rw [← this, ← Category.assoc, hjv, zero_comp]
    have h3 : c' = 0 := (smul_eq_zero.1 h2).resolve_right hj
    have h4 : v = 0 := by
      calc v = v ≫ 𝟙 Q := (Category.comp_id _).symm
        _ = (v ≫ s) ≫ v := by rw [hs, Category.assoc]
        _ = 0 := by rw [hc', h3, zero_smul, zero_comp]
    obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₂ _ H2 (𝟙 T) (by dsimp; rw [h4, comp_zero])
    dsimp at r hr
    obtain ⟨x, hx⟩ := (hd K F I F i p δ H1 hK hF hI hF).2 (z ≫ r⟦(1:ℤ)⟧')
    calc z = (z ≫ r⟦(1:ℤ)⟧') ≫ j⟦(1:ℤ)⟧' := by rw [Category.assoc, ← Functor.map_comp, ← hr]; exact ((congrArg (z ≫ ·) ((shiftFunctor C (1:ℤ)).map_id T)).trans (Category.comp_id z)).symm
      _ = 0 := by rw [← hx, hFF x, zero_comp, zero_comp]
  · have h2 : c = 1 := by
      by_contra h
      have : (1 - c) • e' = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      exact (smul_eq_zero.1 this).elim (fun h' => h (sub_eq_zero.1 h').symm) h0
    obtain ⟨u, rfl⟩ := (shiftFunctor C (1:ℤ)).map_surjective w
    have h3 : p ≫ u = 𝟙 F := (shiftFunctor C (1:ℤ)).map_injective (by rw [Functor.map_comp, hc, h2, one_smul]; exact ((shiftFunctor C (1:ℤ)).map_id F).symm)
    obtain ⟨x, hx⟩ := (hd I T Q T j v d' H2 hI hT hQ hT).1 (u ≫ z)
    calc z = p ≫ u ≫ z := by rw [← Category.assoc, h3, Category.id_comp]
      _ = 0 := by rw [← hx, hTT x, comp_zero, comp_zero]

end Heart

end NONCYC

namespace NONCYC

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD KTWIST

universe v u w

section Cls

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem cls_add : SIMPLES.IsAddG (cls : C → K0 C) := fun t ht => by
  have h : (QuotientAddGroup.mk (FreeAbelianGroup.of t.obj₂ - FreeAbelianGroup.of t.obj₁ - FreeAbelianGroup.of t.obj₃) : K0 C) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨t, ht, rfl⟩)
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h
  exact h

variable {B : Type w} [Fintype B]

/-- each object of the heart has a class vector with entries `≥ 0`; the vector is not 0 if the object is not 0 -/
theorem exists_vec {S : B → C} {E : C} (hE : Hrt S E) : ∃ e : B → ℤ, 0 ≤ e ∧ cls E = ∑ i, e i • cls (S i) ∧ (IsZero E ∨ e ≠ 0) := by
  classical
  refine hE.ind (R := fun E => ∃ e : B → ℤ, 0 ≤ e ∧ cls E = ∑ i, e i • cls (S i) ∧ (IsZero E ∨ e ≠ 0)) ?_ ?_ ?_
  · exact fun E h => ⟨0, le_rfl, by simp [SIMPLES.add_zero' cls_add h], .inl h⟩
  · rintro E ⟨i, ⟨a⟩⟩
    refine ⟨Pi.single i 1, Pi.single_nonneg.2 zero_le_one, ?_, .inr fun h => ?_⟩
    · rw [SIMPLES.add_iso cls_add a, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_smul]
    · simpa using congrFun h i
  · rintro A E D ⟨f, g, h, H⟩ ⟨a, ha, hca, hza⟩ ⟨d, hd, hcd, hzd⟩
    refine ⟨a + d, add_nonneg ha hd, ?_, ?_⟩
    · have := cls_add _ H
      dsimp at this
      rw [this, hca, hcd, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
    · by_cases h0 : a + d = 0
      · have h1 : a = 0 := le_antisymm (fun i => by have := congrFun h0 i; have := hd i; simp only [Pi.add_apply, Pi.zero_apply] at *; omega) ha
        have h2 : d = 0 := by rwa [h1, zero_add] at h0
        left
        have hA := hza.resolve_right (not_not.2 h1)
        have hD := hzd.resolve_right (not_not.2 h2)
        exact (HZ.self (Tri.hzL ⟨f, g, h, H⟩ (HZ.src hA) (HZ.src hD)))
      · exact .inr h0

end Cls

section Main

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w}

theorem hz_iff (h : HomFin C) {E F : C} : Module.finrank ℂ (E ⟶ F) = 0 ↔ HZ E F := by
  have := h E F
  rw [Module.finrank_zero_iff]
  exact ⟨fun _ f => Subsingleton.elim _ _, fun h => ⟨fun a b => (h a).trans (h b).symm⟩⟩

theorem scalar {E : C} (h : Module.finrank ℂ (E ⟶ E) = 1) (x : E ⟶ E) : ∃ c : ℂ, x = c • 𝟙 E := by
  have h1 : 𝟙 E ≠ 0 := fun h0 => by
    have : Subsingleton (E ⟶ E) := ⟨fun a b => by rw [← Category.comp_id a, ← Category.comp_id b, h0, comp_zero, comp_zero]⟩
    rw [Module.finrank_zero_of_subsingleton] at h; exact absurd h (by omega)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 E) h1).1 h x
  exact ⟨c, hc.symm⟩

variable [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] [Fintype B] {n : B → B → ℕ} {S : B → C}

omit [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem sph_facts {T : C} (h : Sph3 T) : Module.finrank ℂ (T ⟶ T) = 1 ∧ Module.finrank ℂ (T ⟶ T⟦(1:ℤ)⟧) = 0 :=
  ⟨by have := h 0; rwa [fr_iso (Iso.refl T) (sh0 T)] at this, by have := h 1; simpa using this⟩

omit [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
/-- step 3 -/
theorem same_side (hf : HomFin C) (hc : K3c n S) (pos : ∀ x : B → ℤ, x ≠ 0 → 1 ≤ rf n x x) {T T' : C} (hT : Hrt S T) (hT' : Hrt S T') (sT : Sph3 T) (sT' : Sph3 T') (h1 : HZ T T') (h2 : HZ T' T) :
    Module.finrank ℂ (T ⟶ T'⟦(1:ℤ)⟧) + Module.finrank ℂ (T' ⟶ T⟦(1:ℤ)⟧) ≤ 1 := by
  obtain ⟨t, ht, ct, -⟩ := exists_vec hT
  obtain ⟨t', ht', ct', -⟩ := exists_vec hT'
  have e1 := hc T T t t hT hT ct ct
  have e2 := hc T' T' t' t' hT' hT' ct' ct'
  have e3 := hc T T' t t' hT hT' ct ct'
  have e4 := hc T' T t' t hT' hT ct' ct
  rw [(sph_facts sT).1, (sph_facts sT).2] at e1
  rw [(sph_facts sT').1, (sph_facts sT').2] at e2
  rw [(hz_iff hf).2 h1] at e3
  rw [(hz_iff hf).2 h2] at e4
  have ht0 : t ≠ 0 := fun h => by rw [h, rf_zero] at e1; norm_num at e1
  have := pos (t + t') (fun h => ht0 (le_antisymm (fun i => by have := congrFun h i; have := ht' i; simp only [Pi.add_apply, Pi.zero_apply] at *; omega) ht))
  rw [rf_add_left, rf_add_right, rf_add_right, ← e1, ← e2, ← e3, ← e4] at this
  push_cast at this; omega

/-- step 4 -/
theorem two_sides (hS : SMC S) (hf : HomFin C) (hc : K3c n S) (hd : K3d S) (pos : ∀ x : B → ℤ, x ≠ 0 → 1 ≤ rf n x x) {T F : C} (hT : Hrt S T) (hF : Hrt S F) (sT : Sph3 T) (pT : Perf T) (sF : Sph3 F)
    (h0 : HZ T F) (h1 : HZ T (F⟦(1:ℤ)⟧)) : Module.finrank ℂ (T ⟶ F⟦(1:ℤ)⟧⟦(1:ℤ)⟧) + Module.finrank ℂ (F⟦(1:ℤ)⟧ ⟶ T⟦(1:ℤ)⟧) ≤ 1 := by
  have a1 : Module.finrank ℂ (F⟦(1:ℤ)⟧ ⟶ T⟦(1:ℤ)⟧) = Module.finrank ℂ (F ⟶ T) := fr_map (shiftFunctor C (1:ℤ)) F T
  have a2 : Module.finrank ℂ (T ⟶ F⟦(1:ℤ)⟧⟦(1:ℤ)⟧) = Module.finrank ℂ (F ⟶ T⟦(1:ℤ)⟧) := by
    have := hf T (F⟦(1:ℤ)⟧⟦(1:ℤ)⟧)
    rw [← (perf_dim (by simpa using sT 3) pT).2, fr_iso (shc F (show (1:ℤ) + 1 = 2 by norm_num)) (Iso.refl _)]
    exact (LinearEquiv.finrank_eq (shE'' F T 1 2 3 (by norm_num))).symm
  rw [a1, a2]
  obtain ⟨t, ht, ct, -⟩ := exists_vec hT
  obtain ⟨f, hf', cf, -⟩ := exists_vec hF
  have e1 := hc T T t t hT hT ct ct
  have e2 := hc F F f f hF hF cf cf
  have e3 := hc T F t f hT hF ct cf
  have e4 := hc F T f t hF hT cf ct
  rw [(sph_facts sT).1, (sph_facts sT).2] at e1
  rw [(sph_facts sF).1, (sph_facts sF).2] at e2
  rw [(hz_iff hf).2 h0, (hz_iff hf).2 h1] at e3
  have ht0 : t ≠ 0 := fun h => by rw [h, rf_zero] at e1; norm_num at e1
  have p1 := pos (f + t) (fun h => ht0 (le_antisymm (fun i => by have := congrFun h i; have := hf' i; simp only [Pi.add_apply, Pi.zero_apply] at *; omega) ht))
  have p2 := pos (f - t) (fun h => by
    rw [sub_eq_zero.1 h, ← e1] at e3; norm_num at e3)
  rw [rf_add_left, rf_add_right, rf_add_right, ← e1, ← e2, ← e3, ← e4] at p1
  rw [rf_sub_left, rf_sub_right, rf_sub_right, ← e1, ← e2, ← e3, ← e4] at p2
  have key : Module.finrank ℂ (F ⟶ T) = 0 ∨ Module.finrank ℂ (F ⟶ T⟦(1:ℤ)⟧) = 0 := by
    by_cases hg : HZ F T
    · exact .inl ((hz_iff hf).2 hg)
    · obtain ⟨g, hg⟩ := not_forall.1 hg
      exact .inr ((hz_iff hf).2 (not_both hS hd hT hF (scalar (sph_facts sT).1) (scalar (sph_facts ((sph3_shift 1).2 sF)).1) h1 ((hz_iff hf).1 (sph_facts sT).2) ((hz_iff hf).1 (sph_facts sF).2) g hg))
  push_cast at p1 p2; omega

/-- **G1** in a general category -/
theorem g1 (hS : SMC S) (hf : HomFin C) (hc : K3c n S) (hd : K3d S) (pos : ∀ x : B → ℤ, x ≠ 0 → 1 ≤ rf n x x) {Y : B → C} (hY : SMC Y) (hI : Itv S Y) (sY : ∀ i, Sph3 (Y i)) (pY : ∀ i, Perf (Y i)) : Good Y := by
  refine ⟨hY, sY, fun i j hij => ?_⟩
  have mixed : ∀ i j, i ≠ j → Hrt S (Y i) → (∃ F, Hrt S F ∧ Nonempty (Y j ≅ F⟦(1:ℤ)⟧)) → Module.finrank ℂ (Y i ⟶ (Y j)⟦(1:ℤ)⟧) + Module.finrank ℂ (Y j ⟶ (Y i)⟦(1:ℤ)⟧) ≤ 1 := by
    rintro i j hij hi ⟨F, hF, ⟨e⟩⟩
    have h1 : HZ (Y i) (F⟦(1:ℤ)⟧) := (show HZ (Y i) (Y j) from hY.orth i j hij).isoR e.symm
    have h0 : HZ (Y i) F := (show HZ (Y i) ((Y j)⟦(-1:ℤ)⟧) from hY.neg i j (-1) (by norm_num)).isoR (((shiftEquiv C (1:ℤ)).unitIso.app F) ≪≫ shi (-1) e.symm)
    rw [fr_iso (Iso.refl (Y i)) (shi 1 e), fr_iso e (Iso.refl ((Y i)⟦(1:ℤ)⟧))]
    exact two_sides hS hf hc hd pos hi hF (sY i) (pY i) ((sph3_shift 1).1 (sph3_iso e (sY j))) h0 h1
  rcases m5a S Y hS hY hI i with hi | hi <;> rcases m5a S Y hS hY hI j with hj | hj
  · exact same_side hf hc pos hi hj (sY i) (sY j) (hY.orth i j hij) (hY.orth j i hij.symm)
  · exact mixed i j hij hi hj
  · rw [add_comm]; exact mixed j i hij.symm hj hi
  · obtain ⟨F, hF, ⟨a⟩⟩ := hi
    obtain ⟨F', hF', ⟨a'⟩⟩ := hj
    have h1 : HZ F F' := (hz_shift 1).1 ((show HZ (Y i) (Y j) from hY.orth i j hij).iso a.symm a'.symm)
    have h2 : HZ F' F := (hz_shift 1).1 ((show HZ (Y j) (Y i) from hY.orth j i hij.symm).iso a'.symm a.symm)
    have := same_side hf hc pos hF hF' ((sph3_shift 1).1 (sph3_iso a (sY i))) ((sph3_shift 1).1 (sph3_iso a' (sY j))) h1 h2
    rw [fr_iso a (shi 1 a'), fr_iso a' (shi 1 a)]
    rwa [show Module.finrank ℂ (F⟦(1:ℤ)⟧ ⟶ F'⟦(1:ℤ)⟧⟦(1:ℤ)⟧) = _ from fr_map (shiftFunctor C (1:ℤ)) F (F'⟦(1:ℤ)⟧), show Module.finrank ℂ (F'⟦(1:ℤ)⟧ ⟶ F⟦(1:ℤ)⟧⟦(1:ℤ)⟧) = _ from fr_map (shiftFunctor C (1:ℤ)) F' (F⟦(1:ℤ)⟧)]

end Main

end NONCYC
