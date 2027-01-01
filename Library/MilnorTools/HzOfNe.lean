/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.IsCoord

@[expose] public section

/-!
# Spherical twists act on the simple-minded collections reached by tilts

HAND PROOF. All categories are triangulated and linear over `ℂ`, with finite Hom spaces.
1. An autoequivalence keeps vanishing of Hom, dimensions, triangles, forward and backward tilts, extension closures, simple-minded collections, Good collections and reachability (`fwd_map`, `bwd_map`, `smc_map`, `good_map`, `rch_iso`, `rch_trans`).
2. A perfect pairing passes to isomorphic objects, images and shifts (`perf_iso`, `perf_map`, `perf_shift`), so a vanishing on one side gives the dual one (`perf_hz`).
3. The twist in a spherical object `K` does not move `E` if there are no maps from the shifts of `K` to `E` (`tw_zero`). It is a cone if there is one map in one degree (`tw_one`). It shifts `K` itself by `-2` (`tw_self`).
4. In a Good collection `Y` with `j ≠ k` there are maps from `Y_k` to `Y_j` only in two degrees (`van`). By step 3 the backward tilt at `k` is the twist of `Y_j`, and the twist of the forward tilt is `Y_j` (`tw_fix`, `tw_bwd`, `tw_fwd`). So the twist at `k` carries the forward tilt to the backward tilt (`place`).
5. If a member is the image of a shift of a simple object under a product of twists, the twist in this member is a conjugate of a generator (`place_gen`), and the tilts keep this property (`twObj_fwd`, `twObj_bwd`).
6. `g2_main`: by induction over the tilts, each reachable collection is the image, under a product of twists, of a collection in the interval of the simple objects. If a tilt leaves the interval, step 4 brings it back by one more twist.
7. `g2a`, `g2b`, `g2c`: so each reachable collection is Good, reachability is symmetric, and the twists keep it.

FIDELITY. This is a support file and states no printed result. The last theorem gives the statement for the category of the Ginzburg algebra from named inputs: finite Hom spaces, the pairings, the simple objects, the existence of the twists, and the statement that a simple-minded collection in the interval with twist images as members is Good.
-/

set_option linter.unusedSectionVars false

namespace REACH

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD KTWIST

universe v u w

section Map

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w}

section Inst

variable (Φ : C ⥤ C) [Φ.IsEquivalence] [Φ.Additive] [Φ.Linear ℂ] [Φ.CommShift ℤ] [Φ.IsTriangulated]

/-- a linear equivalence of categories on a space of maps -/
noncomputable def mE0 (A D : C) : (A ⟶ D) ≃ₗ[ℂ] (Φ.obj A ⟶ Φ.obj D) :=
  LinearEquiv.ofBijective { toFun := fun f => Φ.map f, map_add' := fun _ _ => Φ.map_add, map_smul' := fun c f => Φ.map_smul c f } ⟨Φ.map_injective, Φ.map_surjective⟩

/-- the same with a shift in the target -/
noncomputable def mE (A D : C) (n : ℤ) : (A ⟶ D⟦n⟧) ≃ₗ[ℂ] (Φ.obj A ⟶ (Φ.obj D)⟦n⟧) :=
  (mE0 Φ A (D⟦n⟧)).trans (Linear.homCongr ℂ (Iso.refl _) ((Φ.commShiftIso n).app D))

theorem mE_apply (A D : C) (n : ℤ) (f : A ⟶ D⟦n⟧) : mE Φ A D n f = Φ.map f ≫ (Φ.commShiftIso n).hom.app D := by
  change (Linear.homCongr ℂ _ _) (Φ.map f) = _
  simp [Linear.homCongr]

theorem hz_map0 {A D : C} (h : HZ A D) : HZ (Φ.obj A) (Φ.obj D) := fun f => by
  obtain ⟨g, rfl⟩ := Φ.map_surjective f
  rw [h g, Φ.map_zero]

theorem hz_map {A D : C} {n : ℤ} (h : HZ A (D⟦n⟧)) : HZ (Φ.obj A) ((Φ.obj D)⟦n⟧) := (hz_map0 Φ h).isoR ((Φ.commShiftIso n).app D).symm

theorem fr_map (A D : C) (n : ℤ) : Module.finrank ℂ (Φ.obj A ⟶ (Φ.obj D)⟦n⟧) = Module.finrank ℂ (A ⟶ D⟦n⟧) := (mE Φ A D n).finrank_eq.symm

theorem map_tri {A E D : C} {a : A ⟶ E} {b : E ⟶ D} {c : D ⟶ A⟦(1:ℤ)⟧} (H : Triangle.mk a b c ∈ distTriang C) :
    Triangle.mk (Φ.map a) (Φ.map b) (Φ.map c ≫ (Φ.commShiftIso (1:ℤ)).hom.app A) ∈ distTriang C := Φ.map_distinguished _ H

theorem map_ne {A D : C} {c : D ⟶ A⟦(1:ℤ)⟧} (h : c ≠ 0) : Φ.map c ≫ (Φ.commShiftIso (1:ℤ)).hom.app A ≠ 0 := fun h0 => h ((mE Φ D A 1).injective (by rw [mE_apply, h0, map_zero]))

theorem fwd_map {X Y : B → C} {k : B} (h : Fwd X k Y) : Fwd (fun i => Φ.obj (X i)) k (fun i => Φ.obj (Y i)) := by
  obtain ⟨⟨e⟩, h⟩ := h
  refine ⟨⟨Φ.mapIso e ≪≫ (Φ.commShiftIso (1:ℤ)).app _⟩, fun j hj => ?_⟩
  rcases h j hj with ⟨h1, ⟨i⟩⟩ | ⟨h1, a, b, c, hc, H⟩
  · exact .inl ⟨hz_map Φ h1, ⟨Φ.mapIso i⟩⟩
  · exact .inr ⟨(fr_map Φ _ _ _).trans h1, _, _, _, map_ne Φ hc, map_tri Φ H⟩

theorem bwd_map {X Y : B → C} {k : B} (h : Bwd X k Y) : Bwd (fun i => Φ.obj (X i)) k (fun i => Φ.obj (Y i)) := by
  obtain ⟨⟨e⟩, h⟩ := h
  refine ⟨⟨Φ.mapIso e ≪≫ (Φ.commShiftIso (-1:ℤ)).app _⟩, fun j hj => ?_⟩
  rcases h j hj with ⟨h1, ⟨i⟩⟩ | ⟨h1, a, b, c, hc, H⟩
  · exact .inl ⟨hz_map Φ h1, ⟨Φ.mapIso i⟩⟩
  · exact .inr ⟨(fr_map Φ _ _ _).trans h1, _, _, _, map_ne Φ hc, map_tri Φ H⟩

theorem extCl_map {P Q : C → Prop} (h : ∀ E, P E → ExtCl Q (Φ.obj E)) {E : C} (hE : ExtCl P E) : ExtCl Q (Φ.obj E) := by
  induction hE with
  | zero h => exact .zero (Φ.map_isZero h)
  | base h' => exact h _ h'
  | step a b c H _ _ h1 h2 => exact .step _ _ _ (map_tri Φ H) h1 h2

theorem up_map {X : B → C} {m : ℤ} {E : C} (hE : Up X m E) : Up (fun i => Φ.obj (X i)) m (Φ.obj E) :=
  extCl_map Φ (fun _ ⟨i, n, hn, ⟨e⟩⟩ => .base ⟨i, n, hn, ⟨Φ.mapIso e ≪≫ (Φ.commShiftIso n).app _⟩⟩) hE

theorem smc_map {X : B → C} (h : SMC X) : SMC (fun i => Φ.obj (X i)) where
  neg i j m hm := hz_map Φ (h.neg i j m hm)
  orth i j hij := hz_map0 Φ (h.orth i j hij)
  one i := (mE0 Φ (X i) (X i)).finrank_eq.symm.trans (h.one i)
  gen E := by
    obtain ⟨m, hm⟩ := h.gen (Φ.objPreimage E)
    exact ⟨m, ExtCl.iso (up_map Φ hm) (Φ.objObjPreimageIso E).symm⟩

theorem good_map {X : B → C} (h : Good X) : Good (fun i => Φ.obj (X i)) :=
  ⟨smc_map Φ h.1, fun i m => (fr_map Φ _ _ _).trans (h.2.1 i m), fun i j hij => by rw [fr_map, fr_map]; exact h.2.2 i j hij⟩

end Inst

theorem fr_iso {A D A' D' : C} (a : A ≅ A') (d : D ≅ D') : Module.finrank ℂ (A ⟶ D) = Module.finrank ℂ (A' ⟶ D') := (Linear.homCongr ℂ a d).finrank_eq

theorem ne_iso {A D A' D' : C} (a : A' ≅ A) (d : D ≅ D') {c : A ⟶ D} (h : c ≠ 0) : a.hom ≫ c ≫ d.hom ≠ 0 := fun h0 => h (by
  rw [← cancel_epi a.hom, ← cancel_mono d.hom, Category.assoc, h0]; simp)

theorem fwd_iso {X Y X' Y' : B → C} {k : B} (a : ∀ i, Nonempty (X i ≅ X' i)) (b : ∀ i, Nonempty (Y i ≅ Y' i)) (h : Fwd X k Y) : Fwd X' k Y' := by
  obtain ⟨⟨e⟩, h⟩ := h
  obtain ⟨ak⟩ := a k
  obtain ⟨bk⟩ := b k
  refine ⟨⟨bk.symm ≪≫ e ≪≫ shi 1 ak⟩, fun j hj => ?_⟩
  obtain ⟨aj⟩ := a j
  obtain ⟨bj⟩ := b j
  rcases h j hj with ⟨h1, ⟨i⟩⟩ | ⟨h1, x, y, c, hc, H⟩
  · exact .inl ⟨HZ.iso h1 aj.symm (shi 1 ak.symm), ⟨bj.symm ≪≫ i ≪≫ aj⟩⟩
  · exact .inr ⟨(fr_iso aj (shi 1 ak)).symm.trans h1, _, _, _, ne_iso aj.symm (shi 1 ak) hc, tri_isoT H ak.symm bj.symm aj.symm⟩

theorem bwd_iso {X Y X' Y' : B → C} {k : B} (a : ∀ i, Nonempty (X i ≅ X' i)) (b : ∀ i, Nonempty (Y i ≅ Y' i)) (h : Bwd X k Y) : Bwd X' k Y' := by
  obtain ⟨⟨e⟩, h⟩ := h
  obtain ⟨ak⟩ := a k
  obtain ⟨bk⟩ := b k
  refine ⟨⟨bk.symm ≪≫ e ≪≫ shi (-1) ak⟩, fun j hj => ?_⟩
  obtain ⟨aj⟩ := a j
  obtain ⟨bj⟩ := b j
  rcases h j hj with ⟨h1, ⟨i⟩⟩ | ⟨h1, x, y, c, hc, H⟩
  · exact .inl ⟨HZ.iso h1 ak.symm (shi 1 aj.symm), ⟨bj.symm ≪≫ i ≪≫ aj⟩⟩
  · exact .inr ⟨(fr_iso ak (shi 1 aj)).symm.trans h1, _, _, _, ne_iso ak.symm (shi 1 aj) hc, tri_isoT H aj.symm bj.symm ak.symm⟩

theorem up_iso {X X' : B → C} (a : ∀ i, Nonempty (X i ≅ X' i)) {m : ℤ} {E : C} (h : Up X m E) : Up X' m E :=
  ExtCl.bind (fun _ ⟨i, n, hn, ⟨e⟩⟩ => .base ⟨i, n, hn, ⟨e ≪≫ shi n (a i).some⟩⟩) h

theorem smc_iso {X X' : B → C} (a : ∀ i, Nonempty (X i ≅ X' i)) (h : SMC X) : SMC X' where
  neg i j m hm := HZ.iso (h.neg i j m hm) (a i).some.symm (shi m (a j).some.symm)
  orth i j hij := HZ.iso (h.orth i j hij) (a i).some.symm (a j).some.symm
  one i := (fr_iso (a i).some (a i).some).symm.trans (h.one i)
  gen E := (h.gen E).imp fun _ => up_iso a

theorem good_iso {X X' : B → C} (a : ∀ i, Nonempty (X i ≅ X' i)) (h : Good X) : Good X' :=
  ⟨smc_iso a h.1, fun i m => (fr_iso (a i).some (shi m (a i).some)).symm.trans (h.2.1 i m), fun i j hij => by
    rw [← fr_iso (a i).some (shi 1 (a j).some), ← fr_iso (a j).some (shi 1 (a i).some)]; exact h.2.2 i j hij⟩

variable {Φ : C ⥤ C}

theorem _root_.KTWIST.Aut3.fwd (h : Aut3 Φ) {X Y : B → C} {k : B} (h' : Fwd X k Y) : Fwd (fun i => Φ.obj (X i)) k (fun i => Φ.obj (Y i)) := by
  obtain ⟨_, ⟨_, _⟩, _, _⟩ := h; exact fwd_map Φ h'

theorem _root_.KTWIST.Aut3.bwd (h : Aut3 Φ) {X Y : B → C} {k : B} (h' : Bwd X k Y) : Bwd (fun i => Φ.obj (X i)) k (fun i => Φ.obj (Y i)) := by
  obtain ⟨_, ⟨_, _⟩, _, _⟩ := h; exact bwd_map Φ h'

theorem _root_.KTWIST.Aut3.good (h : Aut3 Φ) {X : B → C} (h' : Good X) : Good (fun i => Φ.obj (X i)) := by
  obtain ⟨_, ⟨_, _⟩, _, _⟩ := h; exact good_map Φ h'

theorem _root_.KTWIST.Aut3.shi (h : Aut3 Φ) (E : C) (n : ℤ) : Nonempty (Φ.obj (E⟦n⟧) ≅ (Φ.obj E)⟦n⟧) := by
  obtain ⟨_, ⟨_, _⟩, _, _⟩ := h; exact ⟨(Φ.commShiftIso n).app E⟩

/-- a functor of the class `TwGen s` has a quasi-inverse in this class -/
theorem _root_.KTWIST.TwGen.exists_inv {s : C → Prop} {Θ : C ⥤ C} (h : TwGen s Θ) : ∃ Ω, TwGen s Ω ∧ (∀ E, Nonempty (Ω.obj (Θ.obj E) ≅ E)) ∧ ∀ E, Nonempty (Θ.obj (Ω.obj E) ≅ E) := by
  have := h.aut.1
  let q := Θ.asEquivalence
  exact ⟨q.inverse, .inv h ⟨q.unitIso.symm⟩ ⟨q.counitIso⟩, fun E => ⟨q.unitIso.symm.app E⟩, fun E => ⟨q.counitIso.app E⟩⟩

theorem rch_iso {S X X' : B → C} (a : ∀ i, Nonempty (X i ≅ X' i)) (h : Rch S X) : Rch S X' := by
  cases h with
  | base h => exact .base fun i => ⟨(a i).some.symm ≪≫ (h i).some⟩
  | fwd h h' => exact .fwd h (fwd_iso (fun i => ⟨Iso.refl _⟩) a h')
  | bwd h h' => exact .bwd h (bwd_iso (fun i => ⟨Iso.refl _⟩) a h')

theorem rch_trans {S S' X : B → C} (h : Rch S S') (h' : Rch S' X) : Rch S X := by
  induction h' with
  | base a => exact rch_iso (fun i => ⟨(a i).some.symm⟩) h
  | fwd _ t ih => exact .fwd ih t
  | bwd _ t ih => exact .bwd ih t

theorem _root_.KTWIST.Aut3.rch (h : Aut3 Φ) {S X : B → C} (h' : Rch S X) : Rch (fun i => Φ.obj (S i)) (fun i => Φ.obj (X i)) := by
  have := h.1
  induction h' with
  | base a => exact .base fun i => ⟨Φ.mapIso (a i).some⟩
  | fwd _ t ih => exact .fwd ih (h.fwd t)
  | bwd _ t ih => exact .bwd ih (h.bwd t)

end Map

end REACH

namespace REACH

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD KTWIST

universe v u w

section Perf

open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

/-- `S⟦m⟧⟦3⟧ ≅ S⟦3⟧⟦m⟧` -/
noncomputable def swp (S : C) (m n : ℤ) : S⟦m⟧⟦n⟧ ≅ S⟦n⟧⟦m⟧ := shc S rfl ≪≫ (shc S (add_comm n m)).symm

theorem perf_iso {S S' : C} (e : S ≅ S') (h : Perf S) : Perf S' := fun E => by
  constructor
  · intro f hf
    obtain ⟨g, hg⟩ := (h E).1 (e.hom ≫ f) (fun h0 => hf (by rw [← cancel_epi e.hom, h0, comp_zero]))
    exact ⟨g ≫ (shi 3 e).hom, fun h0 => hg (by rw [← cancel_mono (shi 3 e).hom, Category.assoc, Category.assoc, h0]; simp)⟩
  · intro g hg
    obtain ⟨f, hf⟩ := (h E).2 (g ≫ (shi 3 e).inv) (fun h0 => hg (by rw [← cancel_mono (shi 3 e).inv, h0, zero_comp]))
    exact ⟨e.inv ≫ f, fun h0 => hf (by rw [← cancel_epi e.inv, ← Category.assoc, ← Category.assoc, h0]; simp)⟩

theorem perf_map {S : C} {Θ : C ⥤ C} (hΘ : Aut3 Θ) (h : Perf S) : Perf (Θ.obj S) := by
  obtain ⟨_, ⟨_, _⟩, _, _⟩ := hΘ
  intro E
  let e : Θ.obj (Θ.objPreimage E) ≅ E := Θ.objObjPreimageIso E
  let i : Θ.obj (S⟦(3:ℤ)⟧) ≅ (Θ.obj S)⟦(3:ℤ)⟧ := (Θ.commShiftIso (3:ℤ)).app S
  constructor
  · intro f hf
    obtain ⟨f0, hf0⟩ := Θ.map_surjective (f ≫ e.inv)
    obtain ⟨g, hg⟩ := (h _).1 f0 (fun h0 => hf (by rw [← cancel_mono e.inv, ← hf0, h0]; simp))
    refine ⟨e.inv ≫ Θ.map g ≫ i.hom, fun h0 => hg ?_⟩
    apply Θ.map_injective
    rw [Θ.map_comp, hf0, ← cancel_mono i.hom, Category.assoc, Category.assoc, h0]; simp
  · intro g hg
    obtain ⟨g0, hg0⟩ := Θ.map_surjective (e.hom ≫ g ≫ i.inv)
    obtain ⟨f, hf⟩ := (h _).2 g0 (fun h0 => ne_iso e i.symm hg (by rw [Iso.symm_hom, ← hg0, h0]; simp))
    refine ⟨Θ.map f ≫ e.hom, fun h0 => hf ?_⟩
    apply Θ.map_injective
    rw [Θ.map_comp, hg0, ← Category.assoc, ← Category.assoc, h0]; simp

theorem perf_shift {S : C} (h : Perf S) (m : ℤ) : Perf (S⟦m⟧) := fun E => by
  let e : E⟦-m⟧⟦m⟧ ≅ E := shc E (by omega) ≪≫ sh0 E
  constructor
  · intro f hf
    obtain ⟨f0, hf0⟩ := (shiftFunctor C m).map_surjective (f ≫ e.inv)
    obtain ⟨g, hg⟩ := (h _).1 f0 (fun h0 => hf (by rw [← cancel_mono e.inv, ← hf0, h0]; simp))
    refine ⟨e.inv ≫ g⟦m⟧' ≫ (swp S 3 m).hom, fun h0 => hg ?_⟩
    apply (shiftFunctor C m).map_injective
    rw [Functor.map_comp, hf0, ← cancel_mono (swp S 3 m).hom, Category.assoc, Category.assoc, h0]; simp
  · intro g hg
    obtain ⟨g0, hg0⟩ := (shiftFunctor C m).map_surjective (e.hom ≫ g ≫ (swp S 3 m).inv)
    obtain ⟨f, hf⟩ := (h _).2 g0 (fun h0 => ne_iso e (swp S 3 m).symm hg (by rw [Iso.symm_hom, ← hg0, h0]; simp))
    refine ⟨f⟦m⟧' ≫ e.hom, fun h0 => hf ?_⟩
    apply (shiftFunctor C m).map_injective
    rw [Functor.map_comp, hg0, ← Category.assoc, ← Category.assoc, h0]; simp

/-- the pairing `Hom(S[n], E) × Hom(E, S[n+3])` -/
theorem perf_at {S : C} (h : Perf S) {n l : ℤ} (hl : n + 3 = l) (E : C) :
    (∀ f : S⟦n⟧ ⟶ E, f ≠ 0 → ∃ g : E ⟶ S⟦l⟧, f ≫ g ≠ 0) ∧ ∀ g : E ⟶ S⟦l⟧, g ≠ 0 → ∃ f : S⟦n⟧ ⟶ E, f ≫ g ≠ 0 := by
  constructor
  · intro f hf
    obtain ⟨g, hg⟩ := (perf_shift h n E).1 f hf
    exact ⟨g ≫ (shc S hl).hom, fun h0 => hg (by rw [← cancel_mono (shc S hl).hom, Category.assoc, h0, zero_comp])⟩
  · intro g hg
    obtain ⟨f, hf⟩ := (perf_shift h n E).2 (g ≫ (shc S hl).inv) (fun h0 => hg (by rw [← cancel_mono (shc S hl).inv, h0, zero_comp]))
    exact ⟨f, fun h0 => hf (by rw [← Category.assoc, h0, zero_comp])⟩

/-- the vanishing part of the duality -/
theorem perf_hz {S : C} (h : Perf S) {n l : ℤ} (hl : n + 3 = l) {E : C} (h0 : HZ E (S⟦l⟧)) : HZ (S⟦n⟧) E := fun f => by
  by_contra hf
  obtain ⟨g, hg⟩ := (perf_at h hl E).1 f hf
  exact hg (by rw [h0 g, comp_zero])

theorem twTri_shift {S : C} {Φ : C ⥤ C} (h : TwTri S Φ) (m : ℤ) : TwTri (S⟦m⟧) Φ := by
  obtain ⟨η, h⟩ := h
  refine ⟨η, fun E => ?_⟩
  obtain ⟨d, b, X, ι, ev, δ, hfin, ⟨hc⟩, hb, hT⟩ := h E
  let q0 : (Σ n : ℤ, Fin (d (m + n))) → Σ n : ℤ, Fin (d n) := fun p => ⟨m + p.1, p.2⟩
  have hq : Function.Bijective q0 := by
    constructor
    · rintro ⟨n, i⟩ ⟨n', i'⟩ h
      have h1 : m + n = m + n' := congrArg Sigma.fst h
      obtain rfl : n = n' := by omega
      have h2 : i = i' := eq_of_heq (Sigma.mk.inj h).2
      exact congrArg _ h2
    · rintro ⟨n, i⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
      exact ⟨⟨k, i⟩, rfl⟩
  let q : (Σ n : ℤ, Fin (d (m + n))) ≃ Σ n : ℤ, Fin (d n) := Equiv.ofBijective q0 hq
  let ι' : ∀ p : Σ n : ℤ, Fin (d (m + n)), S⟦m⟧⟦p.1⟧ ⟶ X := fun p => (shc S rfl).hom ≫ ι ⟨m + p.1, p.2⟩
  have hι : ∀ (p : Σ n : ℤ, Fin (d (m + n))) {Z : C} (f : X ⟶ Z), ι' p ≫ f = (shc S rfl).hom ≫ ι ⟨m + p.1, p.2⟩ ≫ f := fun p Z f => Category.assoc _ _ _
  refine ⟨fun n => d (m + n), fun n => (b (m + n)).map (Linear.homCongr ℂ (shc S rfl).symm (Iso.refl E)), X, ι', ev, δ, ?_, ⟨?_⟩, fun p => ?_, hT⟩
  · exact (hfin.preimage (f := fun n => m + n) (add_right_injective m).injOn)
  · have ex : ∀ s : Cofan fun p : Σ n : ℤ, Fin (d (m + n)) => S⟦m⟧⟦p.1⟧, ∃ f : X ⟶ s.pt, ∀ p, ι' p ≫ f = s.inj p := fun s => by
      let F : ∀ p : Σ n : ℤ, Fin (d n), S⟦p.1⟧ ⟶ s.pt := Equiv.piCongrLeft (fun p => S⟦p.1⟧ ⟶ s.pt) q fun p => (shc S rfl).inv ≫ s.inj p
      refine ⟨Cofan.IsColimit.desc hc F, fun p => ?_⟩
      have h1 : ι ⟨m + p.1, p.2⟩ ≫ Cofan.IsColimit.desc hc F = F ⟨m + p.1, p.2⟩ := Cofan.IsColimit.fac hc F _
      have h2 : F ⟨m + p.1, p.2⟩ = (shc S rfl).inv ≫ s.inj p := Equiv.piCongrLeft_apply_apply (fun p => S⟦p.1⟧ ⟶ s.pt) q _ p
      rw [hι, h1, h2, Iso.hom_inv_id_assoc]
    exact Cofan.IsColimit.mk _ (fun s => (ex s).choose) (fun s p => (ex s).choose_spec p) (fun s f hf => Cofan.IsColimit.hom_ext hc _ _ fun p => by
      obtain ⟨p, rfl⟩ := q.surjective p
      have h1 : ι' p ≫ f = ι' p ≫ (ex s).choose := (hf p).trans ((ex s).choose_spec p).symm
      rw [hι, hι] at h1
      have h2 := congrArg (fun t => (shc S rfl).inv ≫ t) h1
      simp only [Iso.inv_hom_id_assoc] at h2
      exact h2)
  · rw [hι, hb, Module.Basis.map_apply]
    simp [Linear.homCongr]

theorem isTwist_shift {S : C} {Φ : C ⥤ C} (h : IsTwist S Φ) (m : ℤ) : IsTwist (S⟦m⟧) Φ := ⟨h.1, h.2.1, h.2.2.1, twTri_shift h.2.2.2 m⟩

/-- all maps from the shifts of `K` to `E` are 0: the twist does not move `E` -/
theorem tw_zero {K : C} {T : C ⥤ C} (h : IsTwist K T) {E : C} (h0 : ∀ n : ℤ, HZ (K⟦n⟧) E) : Nonempty (T.obj E ≅ E) := by
  obtain ⟨η, hη⟩ := h.2.2.2
  have hs : ∀ n : ℤ, Subsingleton (K⟦n⟧ ⟶ E) := fun n => ⟨fun a b => (h0 n a).trans (h0 n b).symm⟩
  refine cone_iso (hη E) (η' := 𝟙 E) ⟨fun _ => 0, fun n => Module.Basis.empty _, 0, fun p => p.2.elim0, 0, 0, by simp, ⟨?_⟩, fun p => p.2.elim0, contractible_distinguished₁ E⟩
  exact Cofan.IsColimit.mk _ (fun s => 0) (fun s p => p.2.elim0) (fun s f _ => (isZero_zero C).eq_of_src _ _)

/-- the maps from the shifts of `K` to `E` are the multiples of one map `p` in one degree: the twist moves `E` to the cone of `p` -/
theorem tw_one {K : C} {T : C ⥤ C} (h : IsTwist K T) {E F : C} {m : ℤ} (h0 : ∀ n : ℤ, n ≠ m → HZ (K⟦n⟧) E) (p : K⟦m⟧ ⟶ E) (hp : p ≠ 0) (h1 : ∀ f : K⟦m⟧ ⟶ E, ∃ c : ℂ, c • p = f)
    {η' : E ⟶ F} {δ : F ⟶ K⟦m⟧⟦(1:ℤ)⟧} (H : Triangle.mk p η' δ ∈ distTriang C) : Nonempty (T.obj E ≅ F) := by
  obtain ⟨η, hη⟩ := h.2.2.2
  have ex : ∀ n : ℤ, ∃ (k : ℕ) (b : Module.Basis (Fin k) ℂ (K⟦n⟧ ⟶ E)), (∀ e : n = m, k = 1 ∧ ∀ i, b i = eqToHom (by rw [e]) ≫ p) ∧ (n ≠ m → k = 0) := fun n => by
    by_cases e : n = m
    · subst e
      have l1 : LinearIndependent ℂ (fun _ : Fin 1 => p) := linearIndependent_unique_iff.2 hp
      have l2 : ⊤ ≤ Submodule.span ℂ (Set.range fun _ : Fin 1 => p) := fun f _ => by
        obtain ⟨c, rfl⟩ := h1 f
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      exact ⟨1, Module.Basis.mk l1 l2, fun _ => ⟨rfl, fun i => by rw [Module.Basis.mk_apply, eqToHom_refl, Category.id_comp]⟩, fun h => absurd rfl h⟩
    · have : Subsingleton (K⟦n⟧ ⟶ E) := ⟨fun a b => (h0 n e a).trans (h0 n e b).symm⟩
      exact ⟨0, Module.Basis.empty _, fun h => absurd h e, fun _ => rfl⟩
  choose d b hb1 hb0 using ex
  have hm : ∀ q : Σ n : ℤ, Fin (d n), q.1 = m := fun q => by
    by_contra e
    exact (Fin.cast (hb0 _ e) q.2).elim0
  let q0 : Σ n : ℤ, Fin (d n) := ⟨m, Fin.cast (hb1 m rfl).1.symm 0⟩
  have hq0 : ∀ q, q = q0 := fun ⟨n, i⟩ => by
    obtain rfl : n = m := hm ⟨n, i⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Fin.ext
    have := i.2
    have := (hb1 n rfl).1
    change (i : ℕ) = 0
    omega
  refine cone_iso (hη E) ⟨d, b, K⟦m⟧, fun q => eqToHom (by rw [hm q]), p, δ, (Set.finite_singleton m).subset fun n hn => ?_, ⟨?_⟩, fun q => ((hb1 q.1 (hm q)).2 q.2).symm, H⟩
  · by_contra e; exact hn (hb0 n e)
  · exact Cofan.IsColimit.mk _ (fun s => s.inj q0) (fun s q => by obtain rfl := hq0 q; exact Category.id_comp (s.inj q0))
      (fun s f hf => (Category.id_comp f).symm.trans (hf q0))

theorem tw_self [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] {K : C} {T : C ⥤ C} (h : IsTwist K T) (hK : Sph3 K) {n l : ℤ} (hl : -2 + n = l) : Nonempty (T.obj (K⟦n⟧) ≅ K⟦l⟧) := by
  obtain ⟨η, hη⟩ := h.2.2.2
  obtain ⟨D⟩ := exists_dt (hη K)
  obtain ⟨e⟩ := D.at_self hK
  have ha : Aut3 T := ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨i⟩ := ha.shi K n
  exact ⟨i ≪≫ shi n e ≪≫ shc K hl⟩

end Perf

end REACH

namespace REACH

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD KTWIST

universe v u w

section Core

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w}

variable (C) in
/-- all Hom spaces of `C` are finite-dimensional -/
def HomFin : Prop := ∀ E F : C, Module.Finite ℂ (E ⟶ F)

theorem HomFin.hz (h : HomFin C) {E F : C} (h0 : Module.finrank ℂ (E ⟶ F) = 0) : HZ E F := fun f => by
  have := h E F
  have : Subsingleton (E ⟶ F) := Module.finrank_zero_iff.1 h0
  exact Subsingleton.elim _ _

theorem hz_or (h : HomFin C) {E F : C} (h1 : Module.finrank ℂ (E ⟶ F) ≤ 1) : HZ E F ∨ Module.finrank ℂ (E ⟶ F) = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h0 | h0
  · exact .inl (h.hz h0)
  · exact .inr h0

theorem _root_.SMCD.Good.rigid (hF : HomFin C) {Y : B → C} (h : Good Y) (k : B) : HZ (Y k) ((Y k)⟦(1:ℤ)⟧) := hF.hz ((h.2.1 k 1).trans (by simp))

theorem _root_.SMCD.Good.le_one {Y : B → C} (h : Good Y) {i j : B} (hij : i ≠ j) : Module.finrank ℂ (Y i ⟶ (Y j)⟦(1:ℤ)⟧) ≤ 1 := (Nat.le_add_right _ _).trans (h.2.2 i j hij)

/-- no 2-cycle -/
theorem _root_.SMCD.Good.hz_of_ne (hF : HomFin C) {Y : B → C} (h : Good Y) {i j : B} (hij : i ≠ j) (h1 : ¬ HZ (Y i) ((Y j)⟦(1:ℤ)⟧)) : HZ (Y j) ((Y i)⟦(1:ℤ)⟧) := by
  refine hF.hz ?_
  have h2 := h.2.2 i j hij
  have h3 : Module.finrank ℂ (Y i ⟶ (Y j)⟦(1:ℤ)⟧) ≠ 0 := fun h0 => h1 (hF.hz h0)
  omega

/-- the maps from a shift of the source: `Hom(A[n], E) = 0` from `Hom(A, E[l]) = 0` -/
theorem hz_src {A E : C} {n l : ℤ} (h : l + n = 0) (h0 : HZ A (E⟦l⟧)) : HZ (A⟦n⟧) E := ((hz_sh (b := 0) h).2 h0).isoR (sh0 E).symm

theorem hz_tgt {A E : C} {n l : ℤ} (h : l + n = 0) (h0 : HZ (A⟦n⟧) E) : HZ A (E⟦l⟧) := (hz_sh (b := 0) h).1 (h0.isoR (sh0 E))

section Van

variable (hF : HomFin C) {Y : B → C} (hY : Good Y) {k : B} (hP : Perf (Y k)) {j : B} (hj : j ≠ k)

include hF hY hP hj

/-- the maps from the shifts of `Y k` to `Y j`, outside the degrees -1 and -2 -/
theorem van {n : ℤ} (h1 : n ≠ -1) (h2 : n ≠ -2) : HZ ((Y k)⟦n⟧) (Y j) := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · refine perf_hz hP (l := n + 3) rfl ?_
    rcases eq_or_lt_of_le (show n + 3 ≤ 0 by omega) with h3 | h3
    · rw [h3]; exact HZ.isoR (hY.1.orth j k hj) (sh0 _)
    · exact hY.1.neg j k _ h3
  · exact HZ.isoL (hY.1.orth k j hj.symm) (sh0 _)
  · exact hz_src (l := -n) (by omega) (hY.1.neg k j _ (by omega))

theorem van2 (h : HZ (Y j) ((Y k)⟦(1:ℤ)⟧)) : HZ ((Y k)⟦(-2:ℤ)⟧) (Y j) := perf_hz hP (by omega) h

/-- the maps from the shifts of `Y k` to `Y k` -/
theorem van_self {n : ℤ} (h0 : n ≠ 0) (h3 : n ≠ -3) : HZ ((Y k)⟦n⟧) (Y k) :=
  hz_src (l := -n) (by omega) (hF.hz ((hY.2.1 k (-n)).trans (ite_eq_right (by omega))))

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

omit hP hj in
theorem scal3 {n l : ℤ} (h : n + 3 = l) (g : (Y k)⟦n⟧ ⟶ (Y k)⟦l⟧) (hg : g ≠ 0) (f : (Y k)⟦n⟧ ⟶ (Y k)⟦l⟧) : ∃ c : ℂ, c • g = f := by
  have h1 : Module.finrank ℂ ((Y k)⟦n⟧ ⟶ (Y k)⟦l⟧) = 1 := by
    rw [← (shE'' (Y k) (Y k) 3 n l (by omega)).finrank_eq, hY.2.1 k 3]; simp
  exact (finrank_eq_one_iff_of_nonzero' g hg).1 h1 f

variable {T : C ⥤ C} (hT : IsTwist (Y k) T)

include hT

/-- **no extension on either side: the twist does not move `Y j`** -/
theorem tw_fix (h1 : HZ (Y j) ((Y k)⟦(1:ℤ)⟧)) (h2 : HZ (Y k) ((Y j)⟦(1:ℤ)⟧)) : Nonempty (T.obj (Y j) ≅ Y j) :=
  tw_zero hT fun n => by
    by_cases e1 : n = -1
    · subst e1; exact hz_src (l := 1) (by omega) h2
    by_cases e2 : n = -2
    · subst e2; exact van2 hF hY hP hj h1
    exact van hF hY hP hj e1 e2

/-- **the backward tilt is the twist of `Y j`** -/
theorem tw_bwd {D : C} (hd : Module.finrank ℂ (Y k ⟶ (Y j)⟦(1:ℤ)⟧) = 1) {a : Y j ⟶ D} {b : D ⟶ Y k} {c : Y k ⟶ (Y j)⟦(1:ℤ)⟧} (hc : c ≠ 0) (H : Triangle.mk a b c ∈ distTriang C) :
    Nonempty (T.obj (Y j) ≅ D) := by
  have h1 : HZ (Y j) ((Y k)⟦(1:ℤ)⟧) := hY.hz_of_ne hF hj.symm fun h => hc (h c)
  let p : (Y k)⟦(-1:ℤ)⟧ ⟶ Y j := (Triangle.mk a b c).invRotate.mor₁
  have H' := inv_rot_of_distTriang _ H
  have hp : p ≠ 0 := fun h0 => hc ((Triangle.mor₃_eq_zero_iff_mono₁ _ H).2 ((Triangle.mor₁_eq_zero_iff_mono₂ _ H').1 h0))
  have hd' : Module.finrank ℂ ((Y k)⟦(-1:ℤ)⟧ ⟶ Y j) = 1 := by
    rw [← hd, (shE'' (Y k) (Y j) 1 (-1) 0 (by omega)).finrank_eq]
    exact fr_iso (Iso.refl _) (sh0 _).symm
  refine tw_one hT (m := -1) (fun n hn => ?_) p hp ((finrank_eq_one_iff_of_nonzero' p hp).1 hd') H'
  by_cases e2 : n = -2
  · subst e2; exact van2 hF hY hP hj h1
  exact van hF hY hP hj hn e2

/-- **the twist of the forward tilt is `Y j`** -/
theorem tw_fwd {E : C} (hd : Module.finrank ℂ (Y j ⟶ (Y k)⟦(1:ℤ)⟧) = 1) {a : Y k ⟶ E} {b : E ⟶ Y j} {c : Y j ⟶ (Y k)⟦(1:ℤ)⟧} (hc : c ≠ 0) (H : Triangle.mk a b c ∈ distTriang C) :
    Nonempty (T.obj E ≅ Y j) := by
  have h1 : HZ (Y k) ((Y j)⟦(1:ℤ)⟧) := hY.hz_of_ne hF hj fun h => hc (h c)
  have z1 : a ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ H
  have z2 : b ≫ c = 0 := comp_distTriang_mor_zero₂₃ _ H
  have z3 : c ≫ a⟦(1:ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ H
  have fac : ∀ {A : C} (f : A ⟶ E), f ≫ b = 0 → ∃ g : A ⟶ Y k, f = g ≫ a := fun f h => Triangle.coyoneda_exact₂ _ H f h
  have ha : a ≠ 0 := fun h0 => by
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ H (𝟙 ((Y k)⟦(1:ℤ)⟧)) (by change 𝟙 _ ≫ a⟦(1:ℤ)⟧' = 0; rw [h0]; simp)
    have hg0 : g = 0 := hz_src (l := -1) (by omega) (hY.1.neg k j _ (by omega)) g
    rw [hg0, zero_comp] at hg
    exact hY.1.nz k ((isZero_shift 1).1 ((IsZero.iff_id_eq_zero _).2 hg))
  obtain ⟨u0, hu0⟩ := (perf_at hP (show (-2:ℤ) + 3 = 1 by norm_num) (Y j)).2 c hc
  let i0 : (Y k)⟦(0:ℤ)⟧ ≅ Y k := sh0 _
  have H' : Triangle.mk (i0.hom ≫ a) b (c ≫ i0.inv⟦(1:ℤ)⟧') ∈ distTriang C := by
    have := tri_isoT H i0 (Iso.refl _) (Iso.refl _)
    simpa using this
  refine tw_one hT (m := 0) (fun n hn f => ?_) (i0.hom ≫ a) (fun h0 => ha ?_) (fun f => ?_) H'
  · have key : ∀ f : (Y k)⟦n⟧ ⟶ E, f ≫ b = 0 := fun f => by
      by_cases e1 : n = -1
      · subst e1; exact hz_src (l := 1) (by omega) h1 _
      by_cases e2 : n = -2
      · subst e2
        by_contra hu
        obtain ⟨g, hg⟩ := (perf_at hP (show (-2:ℤ) + 3 = 1 by norm_num) (Y j)).1 _ hu
        obtain ⟨r, rfl⟩ := (finrank_eq_one_iff_of_nonzero' c hc).1 hd g
        exact hg (by rw [Linear.comp_smul, Category.assoc, z2, comp_zero, smul_zero])
      exact van hF hY hP hj e1 e2 _
    obtain ⟨g, rfl⟩ := fac f (key f)
    by_cases e3 : n = -3
    · subst e3
      let i : (Y k)⟦(-3:ℤ)⟧⟦(1:ℤ)⟧ ≅ (Y k)⟦(-2:ℤ)⟧ := shc _ (by norm_num)
      obtain ⟨r, hr⟩ := scal3 hF hY (show (-2:ℤ) + 3 = 1 by norm_num) _ hu0 (i.inv ≫ g⟦(1:ℤ)⟧')
      apply (shiftFunctor C (1:ℤ)).map_injective
      rw [Functor.map_comp, Functor.map_zero, ← cancel_epi i.inv, ← Category.assoc, ← hr, Linear.smul_comp, Category.assoc, z3, comp_zero, smul_zero, comp_zero]
    · rw [van_self hF hY hP hj hn e3 g, zero_comp]
  · rw [← cancel_epi i0.hom, h0, comp_zero]
  · obtain ⟨g, hg⟩ := fac (i0.inv ≫ f) (hY.1.orth k j hj.symm _)
    obtain ⟨r, rfl⟩ := hY.1.scalar k g
    refine ⟨r, ?_⟩
    rw [← cancel_epi i0.inv, hg]
    simp

end Van

section Place

variable (hF : HomFin C) {Y : B → C} (hY : Good Y) {k : B} (hP : Perf (Y k)) [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] {T : C ⥤ C} (hT : IsTwist (Y k) T)

include hF hY hP hT

theorem place_fwd {Y' : B → C} (h : Fwd Y k Y') {j : B} (hj : j ≠ k) : Nonempty (Y' j ≅ Y j) ∨ Nonempty (T.obj (Y' j) ≅ Y j) := by
  rcases h.2 j hj with ⟨-, h1⟩ | ⟨h1, a, b, c, hc, H⟩
  · exact .inl h1
  · exact .inr (tw_fwd hF hY hP hj hT h1 hc H)

theorem place_bwd {Y' : B → C} (h : Bwd Y k Y') {j : B} (hj : j ≠ k) : Nonempty (Y' j ≅ Y j) ∨ Nonempty (T.obj (Y j) ≅ Y' j) := by
  rcases h.2 j hj with ⟨-, h1⟩ | ⟨h1, a, b, c, hc, H⟩
  · exact .inl h1
  · exact .inr (tw_bwd hF hY hP hj hT h1 hc H)

/-- **G2 (b) for a collection whose simple at `k` carries the twist `T`**: `T` moves the forward tilt to the backward tilt -/
theorem place {Yp Ym : B → C} (hp : Fwd Y k Yp) (hm : Bwd Y k Ym) (i : B) : Nonempty (T.obj (Yp i) ≅ Ym i) := by
  have := hT.1
  by_cases hi : i = k
  · subst hi
    obtain ⟨e⟩ := tw_self hT (hY.2.1 i) (show (-2:ℤ) + 1 = -1 by norm_num)
    exact ⟨T.mapIso hp.1.some ≪≫ e ≪≫ hm.1.some.symm⟩
  rcases hp.2 i hi with ⟨h1, ⟨e1⟩⟩ | ⟨h1, a, b, c, hc, H⟩
  · rcases hm.2 i hi with ⟨h2, ⟨e2⟩⟩ | ⟨h2, a, b, c, hc, H⟩
    · obtain ⟨e⟩ := tw_fix hF hY hP hi hT h1 h2
      exact ⟨T.mapIso e1 ≪≫ e ≪≫ e2.symm⟩
    · obtain ⟨e⟩ := tw_bwd hF hY hP hi hT h2 hc H
      exact ⟨T.mapIso e1 ≪≫ e⟩
  · obtain ⟨e⟩ := tw_fwd hF hY hP hi hT h1 hc H
    have h2 : HZ (Y k) ((Y i)⟦(1:ℤ)⟧) := hY.hz_of_ne hF hi fun h => hc (h c)
    rcases hm.2 i hi with ⟨-, ⟨e2⟩⟩ | ⟨-, a', b', c', hc', H'⟩
    · exact ⟨e ≪≫ e2.symm⟩
    · exact absurd (h2 c') hc'

end Place

end Core

end REACH

namespace REACH

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD KTWIST

universe v u w

section Defs

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w}

/-- `E` is the image `Θ (S_a[m])` of a shift of a member of `S` under a functor `Θ` that is made from the twists -/
def TwObj (s : C → Prop) (S : B → C) (E : C) : Prop := ∃ (Θ : C ⥤ C) (a : B) (m : ℤ), TwGen s Θ ∧ Nonempty (E ≅ Θ.obj ((S a)⟦m⟧))

/-- **the node G1**, as a named hypothesis: a simple-minded collection in the interval of `S` whose members are twist images of shifts of members of `S` is `Good` -/
def G1C (s : C → Prop) (S : B → C) : Prop := ∀ Y : B → C, SMC Y → Itv S Y → (∀ i, TwObj s S (Y i)) → Good Y

/-- G2 (a) -/
def G2aC (s : C → Prop) (S : B → C) : Prop := ∀ Y : B → C, Rch S Y → Good Y ∧ (∀ i, TwObj s S (Y i)) ∧
  ∃ (Θ : C ⥤ C) (Y₀ : B → C), TwGen s Θ ∧ Rch S Y₀ ∧ Good Y₀ ∧ Itv S Y₀ ∧ (∀ i, TwObj s S (Y₀ i)) ∧ ∀ i, Nonempty (Y i ≅ Θ.obj (Y₀ i))

/-- G2 (b) -/
def G2bC (s : C → Prop) (S : B → C) : Prop := ∀ (Y Yp Ym : B → C) (k : B), Rch S Y → Fwd Y k Yp → Bwd Y k Ym →
  (∀ (T : C) (Φ : C ⥤ C) (m : ℤ), IsTwist T Φ → Nonempty (Y k ≅ T⟦m⟧) → ∀ i, Nonempty (Φ.obj (Yp i) ≅ Ym i)) ∧ ∃ Ψ : C ⥤ C, TwGen s Ψ ∧ ∀ i, Nonempty (Ψ.obj (Yp i) ≅ Ym i)

/-- G2 (c), an addition for the node G7: the functors of the class keep `Rch` -/
def G2cC (s : C → Prop) (S : B → C) : Prop := (∀ (Θ : C ⥤ C) (Y : B → C), TwGen s Θ → Rch S Y → Rch S fun i => Θ.obj (Y i)) ∧ ∀ Y : B → C, Rch S Y → Rch Y S

end Defs

section Main

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [Linear ℂ C]

variable {B : Type w} {s : C → Prop} {S : B → C}

theorem TwObj.iso {E E' : C} (h : TwObj s S E) (e : Nonempty (E' ≅ E)) : TwObj s S E' := by
  obtain ⟨Θ, a, m, h, ⟨i⟩⟩ := h
  exact ⟨Θ, a, m, h, ⟨e.some ≪≫ i⟩⟩

theorem TwObj.map {E : C} (h : TwObj s S E) {Ψ : C ⥤ C} (hΨ : TwGen s Ψ) : TwObj s S (Ψ.obj E) := by
  obtain ⟨Θ, a, m, h, ⟨i⟩⟩ := h
  exact ⟨Θ ⋙ Ψ, a, m, h.comp hΨ, ⟨Ψ.mapIso i⟩⟩

theorem TwObj.shift {E : C} (h : TwObj s S E) (n : ℤ) : TwObj s S (E⟦n⟧) := by
  obtain ⟨Θ, a, m, h, ⟨i⟩⟩ := h
  exact ⟨Θ, a, m + n, h, ⟨shi n i ≪≫ (h.aut.shi _ n).some.symm ≪≫ Θ.mapIso (shc _ rfl)⟩⟩

theorem twObj_self (a : B) : TwObj s S (S a) := ⟨𝟭 C, a, 0, .id, ⟨(sh0 _).symm⟩⟩

section Pl

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (hs : ∀ a, s (S a)) (hF : HomFin C) (hP : ∀ a, Perf (S a)) (hT : ∀ a, ∃ T : C ⥤ C, IsTwist (S a) T)

include hs hF hP hT

/-- the twist at the place `k` of a Good collection `Y` whose member `Y k` is a twist image of a shift of a member of `S` -/
theorem place_gen {Y : B → C} (hY : Good Y) {k : B} (hk : TwObj s S (Y k)) : ∃ Ψ : C ⥤ C, TwGen s Ψ ∧
    (∀ Yp Ym : B → C, Fwd Y k Yp → Bwd Y k Ym → ∀ i, Nonempty (Ψ.obj (Yp i) ≅ Ym i)) ∧
    (∀ Yp : B → C, Fwd Y k Yp → ∀ j ≠ k, Nonempty (Yp j ≅ Y j) ∨ Nonempty (Ψ.obj (Yp j) ≅ Y j)) ∧
    ∀ Ym : B → C, Bwd Y k Ym → ∀ j ≠ k, Nonempty (Ym j ≅ Y j) ∨ Nonempty (Ψ.obj (Y j) ≅ Ym j) := by
  obtain ⟨Θ, a, m, hΘ, ⟨e⟩⟩ := hk
  obtain ⟨Ω, hΩ, i1, i2⟩ := hΘ.exists_inv
  obtain ⟨T, hT⟩ := hT a
  let e' : (S a)⟦m⟧ ≅ Ω.obj (Y k) := (i1 _).some.symm ≪≫ Ω.mapIso e.symm
  have hY' : Good fun i => Ω.obj (Y i) := hΩ.aut.good hY
  have hP' : Perf (Ω.obj (Y k)) := perf_iso e' (perf_shift (hP a) m)
  have hT' : IsTwist (Ω.obj (Y k)) T := isTwist_iso e' (isTwist_shift hT m)
  have c1 : ∀ {E F : C}, Nonempty (T.obj (Ω.obj E) ≅ Ω.obj F) → Nonempty ((Ω ⋙ T ⋙ Θ).obj E ≅ F) := fun ⟨i⟩ => ⟨Θ.mapIso i ≪≫ (i2 _).some⟩
  have c2 : ∀ {E F : C}, Nonempty (Ω.obj E ≅ Ω.obj F) → Nonempty (E ≅ F) := fun ⟨i⟩ => ⟨(i2 _).some.symm ≪≫ Θ.mapIso i ≪≫ (i2 _).some⟩
  refine ⟨Ω ⋙ T ⋙ Θ, hΩ.comp ((TwGen.twist (hs a) hT).comp hΘ), fun Yp Ym h h' i => c1 ?_, fun Yp h j hj => ?_, fun Ym h j hj => ?_⟩
  · exact place hF hY' hP' hT' (hΩ.aut.fwd h) (hΩ.aut.bwd h') i
  · exact (place_fwd hF hY' hP' hT' (hΩ.aut.fwd h) hj).imp c2 c1
  · exact (place_bwd hF hY' hP' hT' (hΩ.aut.bwd h) hj).imp c2 c1

theorem twObj_fwd {Y Y' : B → C} (hY : Good Y) (h0 : ∀ i, TwObj s S (Y i)) {k : B} (h : Fwd Y k Y') (i : B) : TwObj s S (Y' i) := by
  by_cases hi : i = k
  · subst hi; exact ((h0 i).shift 1).iso h.1
  obtain ⟨Ψ, hΨ, -, h1, -⟩ := place_gen hs hF hP hT hY (h0 k)
  rcases h1 Y' h i hi with h1 | ⟨e⟩
  · exact (h0 i).iso h1
  · obtain ⟨Ω, hΩ, i1, -⟩ := hΨ.exists_inv
    exact ((h0 i).map hΩ).iso ⟨(i1 _).some.symm ≪≫ Ω.mapIso e.some⟩

theorem twObj_bwd {Y Y' : B → C} (hY : Good Y) (h0 : ∀ i, TwObj s S (Y i)) {k : B} (h : Bwd Y k Y') (i : B) : TwObj s S (Y' i) := by
  by_cases hi : i = k
  · subst hi; exact ((h0 i).shift (-1)).iso h.1
  obtain ⟨Ψ, hΨ, -, -, h1⟩ := place_gen hs hF hP hT hY (h0 k)
  rcases h1 Y' h i hi with h1 | ⟨e⟩
  · exact (h0 i).iso h1
  · exact ((h0 i).map hΨ).iso ⟨e.some.symm⟩

variable (hSs : SMC S) (hG : G1C s S)

omit hs hP hT in
theorem ex_fwd {Y : B → C} (hY : Good Y) (k : B) : ∃ Z, Fwd Y k Z := (m2f Y k hY.1 (hY.rigid hF k)).1 fun _ hj => hz_or hF (hY.le_one hj)

omit hs hP hT in
theorem ex_bwd {Y : B → C} (hY : Good Y) (k : B) : ∃ Z, Bwd Y k Z := (m2b Y k hY.1 (hY.rigid hF k)).1 fun _ hj => hz_or hF (hY.le_one hj.symm)

include hSs hG

theorem g2_main {Y : B → C} (h : Rch S Y) :
    ∃ (Θ : C ⥤ C) (Y₀ : B → C), TwGen s Θ ∧ Rch S Y₀ ∧ SMC Y₀ ∧ Itv S Y₀ ∧ (∀ i, TwObj s S (Y₀ i)) ∧ ∀ i, Nonempty (Y i ≅ Θ.obj (Y₀ i)) := by
  induction h with
  | base a => exact ⟨𝟭 C, S, .id, .base fun i => ⟨Iso.refl _⟩, hSs, ⟨fun _ => Up.mono (by norm_num), fun _ h => h⟩, twObj_self, a⟩
  | @fwd X X' k _ t ih =>
    obtain ⟨Θ, Y, hΘ, r, h1, h2, h3, h4⟩ := ih
    have hY := hG Y h1 h2 h3
    obtain ⟨Ω, hΩ, i1, i2⟩ := hΘ.exists_inv
    have t' : Fwd Y k fun i => Ω.obj (X' i) := fwd_iso (fun i => ⟨Ω.mapIso (h4 i).some ≪≫ (i1 _).some⟩) (fun i => ⟨Iso.refl _⟩) (hΩ.aut.fwd t)
    rcases m5a S Y hSs h1 h2 k with hk | hk
    · exact ⟨Θ, _, hΘ, r.fwd t', ((m2f Y k h1 (hY.rigid hF k)).2 _ t').1, (m5b S Y _ hSs h1 h2 k (hY.rigid hF k)).1 hk t', twObj_fwd hs hF hP hT hY h3 t', fun i => ⟨(i2 _).some.symm⟩⟩
    · obtain ⟨Z, hZ⟩ := ex_bwd hF hY k
      obtain ⟨Ψ, hΨ, p, -, -⟩ := place_gen hs hF hP hT hY (h3 k)
      obtain ⟨Ψ', hΨ', j1, -⟩ := hΨ.exists_inv
      refine ⟨Ψ' ⋙ Θ, Z, hΨ'.comp hΘ, r.bwd hZ, ((m2b Y k h1 (hY.rigid hF k)).2 _ hZ).1, (m5b S Y _ hSs h1 h2 k (hY.rigid hF k)).2 hk hZ, twObj_bwd hs hF hP hT hY h3 hZ, fun i => ?_⟩
      exact ⟨(i2 _).some.symm ≪≫ Θ.mapIso ((j1 _).some.symm ≪≫ Ψ'.mapIso (p _ _ t' hZ i).some)⟩
  | @bwd X X' k _ t ih =>
    obtain ⟨Θ, Y, hΘ, r, h1, h2, h3, h4⟩ := ih
    have hY := hG Y h1 h2 h3
    obtain ⟨Ω, hΩ, i1, i2⟩ := hΘ.exists_inv
    have t' : Bwd Y k fun i => Ω.obj (X' i) := bwd_iso (fun i => ⟨Ω.mapIso (h4 i).some ≪≫ (i1 _).some⟩) (fun i => ⟨Iso.refl _⟩) (hΩ.aut.bwd t)
    rcases m5a S Y hSs h1 h2 k with hk | hk
    · obtain ⟨Z, hZ⟩ := ex_fwd hF hY k
      obtain ⟨Ψ, hΨ, p, -, -⟩ := place_gen hs hF hP hT hY (h3 k)
      refine ⟨Ψ ⋙ Θ, Z, hΨ.comp hΘ, r.fwd hZ, ((m2f Y k h1 (hY.rigid hF k)).2 _ hZ).1, (m5b S Y _ hSs h1 h2 k (hY.rigid hF k)).1 hk hZ, twObj_fwd hs hF hP hT hY h3 hZ, fun i => ?_⟩
      exact ⟨(i2 _).some.symm ≪≫ Θ.mapIso (p _ _ hZ t' i).some.symm⟩
    · exact ⟨Θ, _, hΘ, r.bwd t', ((m2b Y k h1 (hY.rigid hF k)).2 _ t').1, (m5b S Y _ hSs h1 h2 k (hY.rigid hF k)).2 hk t', twObj_bwd hs hF hP hT hY h3 t', fun i => ⟨(i2 _).some.symm⟩⟩

theorem g2a : G2aC s S := fun Y h => by
  obtain ⟨Θ, Y₀, hΘ, r, h1, h2, h3, h4⟩ := g2_main hs hF hP hT hSs hG h
  have hY := hG Y₀ h1 h2 h3
  exact ⟨good_iso (fun i => ⟨(h4 i).some.symm⟩) (hΘ.aut.good hY), fun i => ((h3 i).map hΘ).iso (h4 i), Θ, Y₀, hΘ, r, hY, h2, h3, h4⟩

theorem g2b : G2bC s S := fun Y Yp Ym k h hp hm => by
  obtain ⟨hY, h3, -⟩ := g2a hs hF hP hT hSs hG Y h
  obtain ⟨Ψ, hΨ, p, -, -⟩ := place_gen hs hF hP hT hY (h3 k)
  refine ⟨fun T Φ m hΦ e => ?_, Ψ, hΨ, p _ _ hp hm⟩
  obtain ⟨Θ, a, l, hΘ, ⟨e'⟩⟩ := h3 k
  exact place hF hY (perf_iso e'.symm (perf_map hΘ.aut (perf_shift (hP a) l))) (isTwist_iso e.some.symm (isTwist_shift hΦ m)) hp hm

theorem g2c (hs' : ∀ E, s E → ∃ a, Nonempty (E ≅ S a)) : G2cC s S := by
  have good : ∀ Y, Rch S Y → Good Y := fun Y h => (g2a hs hF hP hT hSs hG Y h).1
  have symm : ∀ Y : B → C, Rch S Y → Rch Y S := fun Y h => by
    induction h with
    | base a => exact .base fun i => ⟨(a i).some.symm⟩
    | @fwd X Y k r t ih =>
      have hX := good X r
      exact rch_trans (.bwd (.base fun i => ⟨Iso.refl _⟩) ((m2f X k hX.1 (hX.rigid hF k)).2 _ t).2.2) ih
    | @bwd X Y k r t ih =>
      have hX := good X r
      exact rch_trans (.fwd (.base fun i => ⟨Iso.refl _⟩) ((m2b X k hX.1 (hX.rigid hF k)).2 _ t).2.2) ih
  have r0 : Rch S S := .base fun i => ⟨Iso.refl _⟩
  have key : ∀ Θ : C ⥤ C, TwGen s Θ → Rch S fun i => Θ.obj (S i) := fun Θ h => by
    induction h with
    | id => exact r0
    | @twist E T hE hT' =>
      obtain ⟨a, ⟨e⟩⟩ := hs' E hE
      have hS := good S r0
      obtain ⟨Z, hZ⟩ := ex_bwd hF hS a
      have rZ : Rch S Z := r0.bwd hZ
      have t : Fwd Z a S := ((m2b S a hS.1 (hS.rigid hF a)).2 _ hZ).2.2
      obtain ⟨Z', hZ'⟩ := ex_bwd hF (good Z rZ) a
      have ea := hZ.1.some.symm
      have := place hF (good Z rZ) (perf_iso ea (perf_shift (hP a) (-1))) (isTwist_iso ea (isTwist_shift (isTwist_iso e hT') (-1))) t hZ'
      exact rch_iso (fun i => ⟨(this i).some.symm⟩) (rZ.bwd hZ')
    | comp a b h h' => exact rch_trans h' (b.aut.rch h)
    | @inv Φ Ψ a i j h => exact rch_iso (X := fun i => Ψ.obj (S i)) (fun i => ⟨Iso.refl _⟩) (rch_trans (.base fun b => ⟨i.some.app (S b)⟩) ((a.inv i j).aut.rch (symm _ h)))
  exact ⟨fun Θ Y hΘ h => rch_trans (key Θ hΘ) (hΘ.aut.rch h), symm⟩

end Pl

end Main

end REACH

namespace REACH

open CategoryTheory VIII10C.CatStab VIII10C.DG SMCD KTWIST

/-- an addition to G2 for the node G7: the functors of `𝒢` keep reachability, and reachability is symmetric -/
def G2c (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) →
  (∀ (Θ : DQ B ⥤ DQ B) (Y : B → DQ B), SKEL.Tw Θ → Rch S Y → Rch S fun i => Θ.obj (Y i)) ∧ ∀ Y : B → DQ B, Rch S Y → Rch Y S

def UNIT_REACH : Prop := ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)],
  SKEL.K2 B → SKEL.K3b B → SKEL.K4 B → SKEL.K8a B → SKEL.G1 B → SKEL.G2a B ∧ SKEL.G2b B ∧ G2c B

theorem smc_simple {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (h2 : SKEL.K2 B) (h3 : SKEL.K3b B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) :
    SMC S where
  neg i j m hm := HomFin.hz h3.1 (by rw [h3.2.2 S hS, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
  orth i j hij := by
    have : HZ (S i) ((S j)⟦(0:ℤ)⟧) := HomFin.hz h3.1 (by rw [h3.2.2 S hS, ite_eq_left rfl, ite_eq_right hij])
    exact this.isoR (sh0 _).symm
  one i := by rw [← fr_iso (Iso.refl _) (sh0 (S i)), h3.2.2 S hS, ite_eq_left rfl, ite_eq_left rfl]
  gen := (h2.2 S hS).2.2

theorem unitProof_REACH : UNIT_REACH := by
  intro B _ _ _ _ h2 h3 h4 h8 h1
  have hF : HomFin (DQ B) := h3.1
  have key : ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → _ := fun S hS =>
    And.intro (g2a (s := fun S : DQ B => ∃ i : B, IsSimpleAt i S) (fun a => ⟨a, hS a⟩) hF (fun a => h4 a _ (hS a)) (fun a => h8 a _ (hS a)) (smc_simple h2 h3 hS) (h1 S hS))
      (And.intro (g2b (s := fun S : DQ B => ∃ i : B, IsSimpleAt i S) (fun a => ⟨a, hS a⟩) hF (fun a => h4 a _ (hS a)) (fun a => h8 a _ (hS a)) (smc_simple h2 h3 hS) (h1 S hS))
        (g2c (s := fun S : DQ B => ∃ i : B, IsSimpleAt i S) (fun a => ⟨a, hS a⟩) hF (fun a => h4 a _ (hS a)) (fun a => h8 a _ (hS a)) (smc_simple h2 h3 hS) (h1 S hS) (fun E ⟨a, ha⟩ => ⟨a, by
          have := (h2.2 S hS).1 (Function.update S a E) (fun i => by
            by_cases h : i = a
            · subst h; rwa [Function.update_self]
            · rw [Function.update_of_ne h]; exact hS i) a
          rw [Function.update_self] at this
          exact ⟨this.some.symm⟩⟩)))
  refine ⟨fun S hS Y hY => ?_, fun S hS => (key S hS).2.1, fun S hS => (key S hS).2.2⟩
  obtain ⟨a, b, Θ, Y₀, c, d, -, e, -, f⟩ := (key S hS).1 Y hY
  exact ⟨a, ⟨Θ, Y₀, c, d, e, f⟩, b⟩

end REACH
