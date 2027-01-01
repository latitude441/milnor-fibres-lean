/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.HrtNonneg
public import Library.MilnorTools.DqShiftLinear
public import Library.MilnorTools.DoubleMulMem
public import Library.MilnorTools.ClsOfEq
public import Library.MilnorTools.InvOfBase
public import Library.MilnorTools.NoCircleDyn
public import Library.MilnorTools.HzOfNe
public import Library.MilnorTools.GoodSimples
public import Library.MilnorTools.ChhZeroRight
public import Library.MilnorTools.StabSC
public import Library.MilnorTools.SumNonposZero
public import Library.MilnorTools.UJPmNe

@[expose] public section

/-!
# The stability space of the `N`-Calabi-Yau category of a finite simply laced quiver

HAND PROOF. `D_N` is the category of the Ginzburg algebra of dimension `N ≥ 3`, and `S` is the family of its simple objects.
1. `stab_of`: if each reachable collection has no first self-extensions (rigidity) and the interval of each reachable collection is finite and is reached by tilts (`G4`), then the stability space is connected and simply connected. So these two facts are what is to be proved.
2. Case `N = 3`: they are the theorems for the 3-Calabi-Yau category (`g4_three`). From here `N ≥ 4`.
3. The big window is the class of the objects with parts in the degrees `0, ..., N - 2`. An object in it with only scalar endomorphisms is one shifted object of the heart, or has parts in the degrees `0` and `N - 2` only (`one_deg`, `two_deg`). A member of a simple-minded collection in it is always one shifted object of the heart (`m5`).
4. `good_of_big`: a simple-minded collection of spherical objects in the big window is Good: between two different members there is at most one map, in all degrees together. This follows from the positive definite form of the diagram.
5. `step_fwd`, `step_bwd`, `reach`, `reach_good`: after a tilt that leaves the big window, one spherical twist brings the collection back. So each reachable collection is the image, under a product of twists, of one in the big window, and it is Good. This gives rigidity.
6. `count`: for `N ≥ 5`, let a spherical object have a part of class `e` in degree `N - 2` and a part of class `g` in degree `0`. The long exact sequences of its triangle give the ranks of the Hom spaces, and the Euler form then gives the value 1 at `g + e`. So `g + e` is a root.
7. `cls_mem`, `roots_fin`: the classes of the spherical objects in the big window are in a finite set, because a positive definite form takes the value 1 at finitely many integer vectors. A collection is determined by its classes, so the intervals are finite (`fin_itv`, `g4a`).
8. `g4`: let `U` be an extension class in the interval of `Y`. Among the finitely many collections that are reached from `Y` and lie above `U` there is a smallest one. If it is not `U`, one more tilt gives a smaller one. So `U` is reached.
9. `unitProof_TOPN` puts 1 to 8 together.

FIDELITY. This is a support file and states no printed result. `UNIT_TOPN` is for quivers that orient the diagram of a finite simply laced Coxeter group, reducible groups included, and for each integer `N ≥ 3`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace TOPN

open DN HEARTN

def UNIT_TOPN : Prop := ∀ N : ℤ, 3 ≤ N → ∀ (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], REDUC.DynR B →
  (∃ S : B → DQN B N, Simples N B S) ∧
  (∀ S : B → DQN B N, Simples N B S → HEARTS.Rigid S ∧ HEARTS.G4 S ∧ HEARTS.G5a S ∧ HEARTS.G5b S ∧ HEARTS.G5c S) ∧
  ConnectedSpace (StabN B N) ∧ SimplyConnectedSpace (StabN B N)

end TOPN

section

namespace NALL

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD VIII10C.CatStab

universe v u w

section Gen

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

variable (B : Type w) [Finite B]

/-- S1, S4 (b), S5 hold for each category -/
theorem s145 : SKEL.S1 C B ∧ SKEL.S4b C B ∧ SKEL.S5 C B := ⟨CONDONE.s1, METR.skel_s4b C B, S5LOC.skel_S5 CONDONE.s1 (METR.skel_s4b C B)⟩

variable {C B}

/-- **from the finite interval (G4) and the rigidity of the reachable collections to the topology of `Stab`** -/
theorem stab_of (b : Module.Basis B ℤ (K0 C)) (S : B → C) (hr : HEARTS.Rigid S) (h4 : HEARTS.G4 S) :
    HEARTS.G5a S ∧ HEARTS.G5b S ∧ HEARTS.G5c S ∧ ConnectedSpace (Cond C) ∧ SimplyConnectedSpace (Cond C) := by
  obtain ⟨a, b', c⟩ := HEARTS.unitProof_G5 C B S hr h4
  obtain ⟨h1, h4', h5⟩ := s145 C B
  refine ⟨a, b', c, INVAR.connected b h1 h5 S (hr S (.base fun _ => ⟨Iso.refl _⟩)).1 hr b', SIMPLY.stab_sc b h1 h4' h5 S (fun Y hY => (hr Y hY).1) (fun Y hY m hm U e s l t => ?_) b' c⟩
  obtain ⟨Z, hZ, e'⟩ := a Y hY m hm U e s l t
  refine ⟨Z, ?_, e'⟩
  clear e'
  induction hZ with
  | base _ => exact .refl
  | step k _ h _ ih => exact ih.tail ⟨k, h⟩

end Gen

section Quiv

open DN HEARTN

/-- the shift functors of `D_N` are `ℂ`-linear (the proof of `KTWIST.dq_shift_linear`, word for word) -/
instance dqn_lin (N : ℤ) (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (n : ℤ) : (shiftFunctor (DQN Q N) n).Linear ℂ := by
  let P := (VIII10C.DG.FinCoh (gamN Q N) ⊓ VIII10C.DG.KProj (gamN Q N))
  refine ⟨fun {X Y} f r => P.ι.map_injective ?_⟩
  have k : ∀ g : X ⟶ Y, P.ι.map (g⟦n⟧') = (P.ι.commShiftIso n).hom.app X ≫ (P.ι.map g)⟦n⟧' ≫ (P.ι.commShiftIso n).inv.app Y := fun g => by
    rw [← Functor.commShiftIso_hom_naturality_assoc]; simp
  rw [k, P.ι.map_smul, P.ι.map_smul, k, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

end Quiv

end NALL

end

section

namespace K3N

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD DN HEARTN RINGEL

universe v u w

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {B : Type w}

/-- a vanishing between the members of a family goes to the hearts -/
theorem hrt_hz {S : B → C} {d : ℤ} (h : ∀ i j, HZ (S i) ((S j)⟦d⟧)) {E F : C} (hE : Hrt S E) (hF : Hrt S F) : HZ E (F⟦d⟧) := by
  have h1 : ∀ i, HZ (S i) (F⟦d⟧) := fun i => by
    refine hF.ind (R := fun F => HZ (S i) (F⟦d⟧)) (fun F h => HZ.tgt ((shiftFunctor C d).map_isZero h)) ?_ ?_
    · rintro F ⟨j, ⟨e⟩⟩; exact (h i j).isoR (shi d e)
    · intro A E D t a b; exact (t.shift d).hzR a b
  refine hE.ind (R := fun E => HZ E (F⟦d⟧)) (fun E h => HZ.src h) ?_ ?_
  · rintro E ⟨j, ⟨e⟩⟩; exact (h1 j).isoL e
  · intro A E D t a b; exact t.hzL a b

theorem zc_of {S : B → C} (h : ∀ i j, HZ (S i) ((S j)⟦(2:ℤ)⟧)) {A : C} (hA : Hrt S A) : Zc (Hrt S) A := fun F N _ hN x y => by
  have := (hrt_hz h hA hN).isoR (shc N (show (1:ℤ) + 1 = 2 by norm_num))
  exact this _

end Gen

section Statement

variable (N : ℤ) (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- **K3 (c) for `N`**, the text of `SKEL.K3c` -/
def K3c : Prop := ∀ S : B → DQN B N, Simples N B S → ∀ E F : DQN B N, Hrt S E → Hrt S F → ∀ e f : B → ℤ, cls E = ∑ i, e i • cls (S i) → cls F = ∑ i, f i • cls (S i) →
  (Module.finrank ℂ (E ⟶ F) : ℤ) - Module.finrank ℂ (E ⟶ F⟦(1:ℤ)⟧) = SKEL.eul e f

/-- **K3 (d) for `N`**, the text of `SKEL.K3d` -/
def K3d : Prop := ∀ S : B → DQN B N, Simples N B S → ∀ (F' F F'' A : DQN B N) (a : F' ⟶ F) (b : F ⟶ F'') (c : F'' ⟶ F'⟦(1:ℤ)⟧), Triangle.mk a b c ∈ distTriang (DQN B N) →
  Hrt S F' → Hrt S F → Hrt S F'' → Hrt S A → (∀ y : F' ⟶ A⟦(1:ℤ)⟧, ∃ z : F ⟶ A⟦(1:ℤ)⟧, a ≫ z = y) ∧ ∀ y : A ⟶ F''⟦(1:ℤ)⟧, ∃ z : A ⟶ F⟦(1:ℤ)⟧, z ≫ b⟦(1:ℤ)⟧' = y

end Statement

section Main

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- products of two classes of degree 1 in the heart, for any dg algebra on the Ginzburg quiver -/
def ZC (t : Dat B) : Prop := ∀ S : B → VIII10C.DG.D t.h, (∀ i, t.simp i (S i)) → ∀ A, Hrt S A → Zc (Hrt S) A

theorem zc3 (hl : ∀ i : B, IsEmpty (i ⟶ i)) : ZC (B := B) ⟨degN 3, dGN B 3, gamN B 3⟩ := by
  rw [dat3]
  exact fun S hS A hA F N hF hN => RINGEL.hrt_zero (Q := B) hl (S := S) hS hA F N (deg0_hrt hS hF) (deg0_hrt hS hN)

theorem hz_simple {N : ℤ} (hb : K3b N B) {S : B → DQN B N} (hS : Simples N B S) {d : ℤ} (h0 : d ≠ 0) (h1 : d ≠ 1) (h2 : d ≠ N - 1) (h3 : d ≠ N) (i j : B) : HZ (S i) ((S j)⟦d⟧) := by
  have h := hb.2.2 S hS i j d
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at h
  have := hb.1 (S i) ((S j)⟦d⟧)
  exact fun f => (Module.finrank_zero_iff.1 h).elim f 0

theorem zcN {N : ℤ} (hN : 3 ≤ N) (hb : K3b N B) (hl : ∀ i : B, IsEmpty (i ⟶ i)) {S : B → DQN B N} (hS : Simples N B S) {A : DQN B N} (hA : Hrt S A) : Zc (Hrt S) A := by
  rcases hN.eq_or_lt with rfl | h
  · exact zc3 hl S hS A hA
  · exact zc_of (hz_simple hb hS (by omega) (by omega) (by omega) (by omega)) hA

theorem k3d {N : ℤ} (hN : 3 ≤ N) (hb : K3b N B) (hl : ∀ i : B, IsEmpty (i ⟶ i)) : K3d N B := by
  intro S hS F' F F'' A a b c t h1 _ h3 hA
  exact ⟨onto_left t (zcN hN hb hl hS h3) h1 hA, onto_right t (zcN hN hb hl hS hA) h1 h3⟩

theorem k3c {N : ℤ} (hN : 3 ≤ N) (hb : K3b N B) (hc : CHAR N B) (hl : ∀ i : B, IsEmpty (i ⟶ i)) : K3c N B := by
  intro S hS E F hE hF e f he hf
  obtain ⟨χ, hv, hχ⟩ := hc
  have h1 (i j : B) : χ i (S j) = if i = j then 1 else 0 := hχ i j _ (hS j)
  have hx {E : DQN B N} {e : B → ℤ} (he : cls E = ∑ i, e i • cls (S i)) : (fun i => χ i E) = e := funext fun i => by
    rw [vec_eq (hv i) he]; simp [h1]
  have key := ringel (S := S) (q := fun i j => (Fintype.card (j ⟶ i) : ℤ)) hv h1 (fun i j => ?_) hb.1 (hz_simple hb hS (by omega) (by omega) (by omega) (by omega)) (fun A hA => zcN hN hb hl hS hA) hE hF
  · rw [hx he, hx hf] at key
    exact key
  · have h0 := hb.2.2 S hS i j 0
    have h2 := hb.2.2 S hS i j 1
    rw [ite_eq_left rfl] at h0
    rw [ite_eq_right one_ne_zero, ite_eq_left rfl] at h2
    have h4 : Module.finrank ℂ (S i ⟶ S j) = if i = j then 1 else 0 := (LinearEquiv.finrank_eq (Linear.homCongr ℂ (Iso.refl (S i)) (sh0 (S j)))).symm.trans h0
    unfold chh
    rw [h2, h4]
    push_cast; rfl

end Main

end K3N

end

section

namespace TOPN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

open KTWIST (TwGen Aut3 TwTri)

open REACH (swp ne_iso hz_src hz_tgt)

open NONCYC (fr_iso fr_map)

universe v u w

section Cat

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

/-- `S` is `N`-spherical (the text of `TWISTN.Sph`) -/
def Sph (N : ℤ) (S : C) : Prop := ∀ m : ℤ, Module.finrank ℂ (S ⟶ S⟦m⟧) = if m = 0 ∨ m = N then 1 else 0

/-- the pairing of `S` with each `E` is not degenerate (the text of `TWISTN.Perf`) -/
def Perf (N : ℤ) (S : C) : Prop := ∀ E : C, (∀ f : S ⟶ E, f ≠ 0 → ∃ g : E ⟶ S⟦N⟧, f ≫ g ≠ 0) ∧ ∀ g : E ⟶ S⟦N⟧, g ≠ 0 → ∃ f : S ⟶ E, f ≫ g ≠ 0

variable {N : ℤ}

theorem perf_iso {S S' : C} (e : S ≅ S') (h : Perf N S) : Perf N S' := fun E => by
  constructor
  · intro f hf
    obtain ⟨g, hg⟩ := (h E).1 (e.hom ≫ f) (fun h0 => hf (by rw [← cancel_epi e.hom, h0, comp_zero]))
    exact ⟨g ≫ (shi N e).hom, fun h0 => hg (by rw [← cancel_mono (shi N e).hom, Category.assoc, Category.assoc, h0]; simp)⟩
  · intro g hg
    obtain ⟨f, hf⟩ := (h E).2 (g ≫ (shi N e).inv) (fun h0 => hg (by rw [← cancel_mono (shi N e).inv, h0, zero_comp]))
    exact ⟨e.inv ≫ f, fun h0 => hf (by rw [← cancel_epi e.inv, ← Category.assoc, ← Category.assoc, h0]; simp)⟩

theorem perf_map {S : C} {Θ : C ⥤ C} (hΘ : Aut3 Θ) (h : Perf N S) : Perf N (Θ.obj S) := by
  obtain ⟨_, ⟨_, _⟩, _, _⟩ := hΘ
  intro E
  let e : Θ.obj (Θ.objPreimage E) ≅ E := Θ.objObjPreimageIso E
  let i : Θ.obj (S⟦N⟧) ≅ (Θ.obj S)⟦N⟧ := (Θ.commShiftIso N).app S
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

theorem perf_shift {S : C} (h : Perf N S) (m : ℤ) : Perf N (S⟦m⟧) := fun E => by
  let e : E⟦-m⟧⟦m⟧ ≅ E := shc E (by omega) ≪≫ sh0 E
  constructor
  · intro f hf
    obtain ⟨f0, hf0⟩ := (shiftFunctor C m).map_surjective (f ≫ e.inv)
    obtain ⟨g, hg⟩ := (h _).1 f0 (fun h0 => hf (by rw [← cancel_mono e.inv, ← hf0, h0]; simp))
    refine ⟨e.inv ≫ g⟦m⟧' ≫ (swp S N m).hom, fun h0 => hg ?_⟩
    apply (shiftFunctor C m).map_injective
    rw [Functor.map_comp, hf0, ← cancel_mono (swp S N m).hom, Category.assoc, Category.assoc, h0]; simp
  · intro g hg
    obtain ⟨g0, hg0⟩ := (shiftFunctor C m).map_surjective (e.hom ≫ g ≫ (swp S N m).inv)
    obtain ⟨f, hf⟩ := (h _).2 g0 (fun h0 => ne_iso e (swp S N m).symm hg (by rw [Iso.symm_hom, ← hg0, h0]; simp))
    refine ⟨f⟦m⟧' ≫ e.hom, fun h0 => hf ?_⟩
    apply (shiftFunctor C m).map_injective
    rw [Functor.map_comp, hg0, ← Category.assoc, ← Category.assoc, h0]; simp

/-- the pairing `Hom(S[n], E) × Hom(E, S[n+N])` -/
theorem perf_at {S : C} (h : Perf N S) {n l : ℤ} (hl : n + N = l) (E : C) :
    (∀ f : S⟦n⟧ ⟶ E, f ≠ 0 → ∃ g : E ⟶ S⟦l⟧, f ≫ g ≠ 0) ∧ ∀ g : E ⟶ S⟦l⟧, g ≠ 0 → ∃ f : S⟦n⟧ ⟶ E, f ≫ g ≠ 0 := by
  constructor
  · intro f hf
    obtain ⟨g, hg⟩ := (perf_shift h n E).1 f hf
    exact ⟨g ≫ (shc S hl).hom, fun h0 => hg (by rw [← cancel_mono (shc S hl).hom, Category.assoc, h0, zero_comp])⟩
  · intro g hg
    obtain ⟨f, hf⟩ := (perf_shift h n E).2 (g ≫ (shc S hl).inv) (fun h0 => hg (by rw [← cancel_mono (shc S hl).inv, h0, zero_comp]))
    exact ⟨f, fun h0 => hf (by rw [← Category.assoc, h0, zero_comp])⟩

theorem sph_iso {S S' : C} (e : S ≅ S') (h : Sph N S) : Sph N S' := fun m => (fr_iso e (shi m e)).symm.trans (h m)

theorem sph_map (Φ : C ⥤ C) [Φ.Full] [Φ.Faithful] [Φ.Additive] [Φ.Linear ℂ] (hs : ∀ X (n : ℤ), Nonempty (Φ.obj (X⟦n⟧) ≅ (Φ.obj X)⟦n⟧)) {S : C} : Sph N (Φ.obj S) ↔ Sph N S :=
  forall_congr' fun m => by
    obtain ⟨e⟩ := hs S m
    rw [fr_iso (Iso.refl _) e.symm, fr_map]

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

theorem sph_shift {S : C} (n : ℤ) : Sph N (S⟦n⟧) ↔ Sph N S := sph_map (shiftFunctor C n) fun X m => ⟨(shiftFunctorComm C m n).app X⟩

omit [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem aut_sph {Θ : C ⥤ C} (h : Aut3 Θ) {S : C} (hS : Sph N S) : Sph N (Θ.obj S) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  exact (sph_map Θ (fun X n => ⟨(Θ.commShiftIso n).app X⟩)).2 hS

/-- the dimensions of the duality -/
theorem perf_eq (hC : NONCYC.HomFin C) {T : C} (h1 : Module.finrank ℂ (T ⟶ T⟦N⟧) = 1) (h : Perf N T) (E : C) : Module.finrank ℂ (T ⟶ E) = Module.finrank ℂ (E ⟶ T⟦N⟧) := by
  have := hC T E
  have := hC E (T⟦N⟧)
  exact le_antisymm (DICT.pair_le h1 (Linear.comp T E (T⟦N⟧)) (h E).1) (DICT.pair_le h1 (Linear.comp T E (T⟦N⟧)).flip (h E).2)

/-- the facts on the twist `T` in `K` that the tilts need -/
structure TA (N : ℤ) (T : C ⥤ C) (K : C) : Prop where
  self : ∀ m l : ℤ, m + (1 - N) = l → Nonempty (T.obj (K⟦m⟧) ≅ K⟦l⟧)
  zero : ∀ J : C, (∀ m : ℤ, HZ (K⟦m⟧) J) → Nonempty (T.obj J ≅ J)
  one : ∀ (J F : C) (m : ℤ), (∀ n : ℤ, n ≠ m → HZ (K⟦n⟧) J) → Module.finrank ℂ (K⟦m⟧ ⟶ J) = 1 → ∀ (p : K⟦m⟧ ⟶ J) (η : J ⟶ F) (δ : F ⟶ K⟦m⟧⟦(1:ℤ)⟧), p ≠ 0 → Triangle.mk p η δ ∈ distTriang C → Nonempty (T.obj J ≅ F)

omit [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem TA.of {T : C ⥤ C} {K : C} (h : IsTwist K T) (e : Nonempty (T.obj K ≅ K⟦1 - N⟧)) : TA N T K where
  self m l hl := by
    have ha : Aut3 T := ⟨h.1, h.2.1, h.2.2.1⟩
    obtain ⟨i⟩ := ha.shi K m
    exact ⟨i ≪≫ shi m e.some ≪≫ shc K (by omega)⟩
  zero J h0 := REACH.tw_zero h h0
  one J F m h0 h1 p η δ hp H := REACH.tw_one h h0 p hp ((finrank_eq_one_iff_of_nonzero' p hp).1 h1) H

omit [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem TA.iso {T : C ⥤ C} {K K' : C} (h : TA N T K) (hT : Aut3 T) (e : K ≅ K') : TA N T K' where
  self m l hl := by
    have := hT.1
    exact ⟨T.mapIso (shi m e.symm) ≪≫ (h.self m l hl).some ≪≫ shi l e⟩
  zero J h0 := h.zero J fun m => (h0 m).isoL (shi m e)
  one J F m h0 h1 p η δ hp H := by
    refine h.one J F m (fun n hn => (h0 n hn).isoL (shi n e)) ((fr_iso (shi m e) (Iso.refl _)).trans h1) ((shi m e).hom ≫ p) η (δ ≫ (shi m e).inv⟦(1:ℤ)⟧') (fun h => hp ?_) ?_
    · rw [← cancel_epi (shi m e).hom, h, comp_zero]
    · simpa using tri_isoT H (shi m e) (Iso.refl _) (Iso.refl _)

omit [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem TA.shift {T : C ⥤ C} {K : C} (h : TA N T K) (hT : Aut3 T) (a : ℤ) : TA N T (K⟦a⟧) where
  self m l hl := by
    have := hT.1
    exact ⟨T.mapIso (shc K rfl) ≪≫ (h.self (a + m) (a + l) (by omega)).some ≪≫ (shc K rfl).symm⟩
  zero J h0 := h.zero J fun m => (h0 (m - a)).isoL (shc K (by omega)).symm
  one J F m h0 h1 p η δ hp H := by
    refine h.one J F (a + m) (fun n hn => (h0 (n - a) (by omega)).isoL (shc K (by omega)).symm) ((fr_iso (shc K rfl).symm (Iso.refl _)).trans h1) ((shc K rfl).inv ≫ p) η (δ ≫ (shc K rfl).hom⟦(1:ℤ)⟧') (fun h => hp ?_) ?_
    · rw [← cancel_epi (shc K (rfl : a + m = a + m)).inv, h, comp_zero]
    · simpa using tri_isoT H (shc K (rfl : a + m = a + m)).symm (Iso.refl _) (Iso.refl _)

omit [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
/-- the facts for the conjugate functor `Θ⁻¹ T Θ` at `Θ K` -/
theorem TA.conj {T Θ Ω : C ⥤ C} {K : C} (h : TA N T K) (hT : Aut3 T) (hΘ : Aut3 Θ) (hΩ : Aut3 Ω) (i1 : ∀ E, Nonempty (Ω.obj (Θ.obj E) ≅ E)) (i2 : ∀ E, Nonempty (Θ.obj (Ω.obj E) ≅ E)) :
    TA N (Ω ⋙ T ⋙ Θ) (Θ.obj K) := by
  have hz : ∀ (n : ℤ) (J : C), HZ ((Θ.obj K)⟦n⟧) J → HZ (K⟦n⟧) (Ω.obj J) := fun n J h0 f => by
    have := hΘ.1
    obtain ⟨_, ⟨_, _⟩, _, _⟩ := hΘ
    apply Θ.map_injective
    rw [Θ.map_zero]
    exact (h0.iso ((Θ.commShiftIso n).app K) (i2 J).some) _
  have := hT.1
  refine ⟨fun m l hl => ?_, fun J h0 => ?_, fun J F m h0 h1 p η δ hp H => ?_⟩
  · exact ⟨Θ.mapIso (T.mapIso (Ω.mapIso (hΘ.shi K m).some.symm ≪≫ (i1 _).some) ≪≫ (h.self m l hl).some) ≪≫ (hΘ.shi K l).some⟩
  · exact ⟨Θ.mapIso (h.zero _ fun m => hz m J (h0 m)).some ≪≫ (i2 J).some⟩
  · have hs := hΘ.shi K m
    obtain ⟨_, ⟨_, _⟩, _, _⟩ := hΩ
    let a : Ω.obj ((Θ.obj K)⟦m⟧) ≅ K⟦m⟧ := Ω.mapIso hs.some.symm ≪≫ (i1 _).some
    have H1 := REACH.map_tri Ω H
    have H2 := tri_isoT H1 a.symm (Iso.refl _) (Iso.refl _)
    have hp' : Ω.map p ≠ 0 := fun h0 => hp (Ω.map_injective (by rw [h0, Ω.map_zero]))
    have key := h.one (Ω.obj J) (Ω.obj F) m (fun n hn => hz n J (h0 n hn)) ?_ _ _ _ ?_ H2
    · exact ⟨Θ.mapIso key.some ≪≫ (i2 F).some⟩
    · rw [← h1, ← fr_map Ω ((Θ.obj K)⟦m⟧) J]; exact fr_iso a.symm (Iso.refl _)
    · intro h0
      refine hp' ?_
      rw [← cancel_epi a.inv]
      simpa using h0

/-- **the twist of the cocone**: `K → E → J → K[1]` with the maps from the shifts of `K` to `J` in the one degree `1 - N`: the twist in `K` sends `E` to `J` -/
theorem TA.fwd {T : C ⥤ C} {K : C} (h : TA N T K) (hF : NONCYC.HomFin C) (hN : 3 ≤ N) (hS : Sph N K) (hP : Perf N K) {J E : C} (h0 : ∀ n : ℤ, n ≠ 1 - N → HZ (K⟦n⟧) J)
    (hd : Module.finrank ℂ (J ⟶ K⟦(1:ℤ)⟧) = 1) {a : K ⟶ E} {b : E ⟶ J} {c : J ⟶ K⟦(1:ℤ)⟧} (hc : c ≠ 0) (H : Triangle.mk a b c ∈ distTriang C) : Nonempty (T.obj E ≅ J) := by
  have z1 : a ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ H
  have z2 : b ≫ c = 0 := comp_distTriang_mor_zero₂₃ _ H
  have z3 : c ≫ a⟦(1:ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ H
  have fac : ∀ {A : C} (f : A ⟶ E), f ≫ b = 0 → ∃ g : A ⟶ K, f = g ≫ a := fun f h => Triangle.coyoneda_exact₂ _ H f h
  have hKK : ∀ n : ℤ, n ≠ 0 → n ≠ -N → HZ (K⟦n⟧) K := fun n h0 h3 => hz_src (l := -n) (by omega) ((NONCYC.hz_iff hF).1 ((hS (-n)).trans (ite_eq_right (by omega))))
  have hK1 : Module.finrank ℂ (K ⟶ K) = 1 := by have := hS 0; rwa [fr_iso (Iso.refl K) (sh0 K), ite_eq_left (Or.inl rfl)] at this
  have hJ0 : HZ K J := (h0 0 (by omega)).isoL (sh0 K).symm
  have ha : a ≠ 0 := fun h0' => by
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ H (𝟙 (K⟦(1:ℤ)⟧)) (by change 𝟙 _ ≫ a⟦(1:ℤ)⟧' = 0; rw [h0']; simp)
    have hg0 : g = 0 := h0 1 (by omega) g
    rw [hg0, zero_comp] at hg
    have hz : IsZero K := (isZero_shift 1).1 ((IsZero.iff_id_eq_zero _).2 hg)
    have : Subsingleton (K ⟶ K) := ⟨fun a b => hz.eq_of_src a b⟩
    rw [Module.finrank_zero_of_subsingleton] at hK1
    exact zero_ne_one hK1
  obtain ⟨u0, hu0⟩ := (perf_at hP (show (1 - N) + N = 1 by omega) J).2 c hc
  let i0 : K⟦(0:ℤ)⟧ ≅ K := sh0 _
  have H' : Triangle.mk (i0.hom ≫ a) b (c ≫ i0.inv⟦(1:ℤ)⟧') ∈ distTriang C := by
    have := tri_isoT H i0 (Iso.refl _) (Iso.refl _)
    simpa using this
  have hall : ∀ f : K⟦(0:ℤ)⟧ ⟶ E, ∃ r : ℂ, r • (i0.hom ≫ a) = f := fun f => by
    obtain ⟨g, hg⟩ := fac (i0.inv ≫ f) (hJ0 _)
    obtain ⟨r, rfl⟩ := NONCYC.scalar hK1 g
    refine ⟨r, ?_⟩
    rw [← cancel_epi i0.inv, hg]
    simp
  have hne : i0.hom ≫ a ≠ 0 := fun h0 => ha (by rw [← cancel_epi i0.hom, h0, comp_zero])
  refine h.one E J 0 (fun n hn f => ?_) ((finrank_eq_one_iff_of_nonzero' _ hne).2 hall) (i0.hom ≫ a) _ _ hne H'
  have key : ∀ f : K⟦n⟧ ⟶ E, f ≫ b = 0 := fun f => by
    by_cases e2 : n = 1 - N
    · subst e2
      by_contra hu
      obtain ⟨g, hg⟩ := (perf_at hP (show (1 - N) + N = 1 by omega) J).1 _ hu
      obtain ⟨r, rfl⟩ := (finrank_eq_one_iff_of_nonzero' c hc).1 hd g
      exact hg (by rw [Linear.comp_smul, Category.assoc, z2, comp_zero, smul_zero])
    exact h0 n e2 _
  obtain ⟨g, rfl⟩ := fac f (key f)
  by_cases e3 : n = -N
  · subst e3
    let i : K⟦-N⟧⟦(1:ℤ)⟧ ≅ K⟦1 - N⟧ := shc _ (by omega)
    have h1 : Module.finrank ℂ (K⟦1 - N⟧ ⟶ K⟦(1:ℤ)⟧) = 1 := by
      rw [← (KTWIST.shE'' K K N (1 - N) 1 (by omega)).finrank_eq, hS N]; simp
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ hu0).1 h1 (i.inv ≫ g⟦(1:ℤ)⟧')
    apply (shiftFunctor C (1:ℤ)).map_injective
    rw [Functor.map_comp, Functor.map_zero, ← cancel_epi i.inv, ← Category.assoc, ← hr, Linear.smul_comp, Category.assoc, z3, comp_zero, smul_zero, comp_zero]
  · rw [hKK n hn e3 g, zero_comp]

end Cat

end TOPN

end

section

namespace TOPN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

open REACH (swp ne_iso hz_src hz_tgt)

open NONCYC (fr_iso HomFin hz_iff)

universe v u w

section Big

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [Linear ℂ C]

variable {B : Type w} {S Y : B → C}

omit [IsTriangulated C] [Linear ℂ C] in
theorem wn_empty {I : Set ℤ} (hI : ∀ x, x ∉ I) {E : C} (h : Wn S I E) : IsZero E := HZ.self (ExtCl.hzR (fun _ ⟨_, _, hn, _⟩ => absurd hn (hI _)) h)

omit [IsTriangulated C] [Linear ℂ C] in
theorem wn_sing {p : ℤ} {E : C} (h : Wn S {p} E) : ∃ F, Hrt S F ∧ Nonempty (E ≅ F⟦p⟧) :=
  ⟨E⟦-p⟧, hrt_iff.2 (Wn.shift (-p) (by simp) h), ⟨(shc E (by omega : -p + p = 0) ≪≫ sh0 E).symm⟩⟩

omit [IsTriangulated C] [Linear ℂ C] in
/-- no maps between two windows, from the table of the members of `S` -/
theorem hz_win {I J : Set ℤ} (h : ∀ a ∈ I, ∀ b ∈ J, ∀ i j, HZ (S i) ((S j)⟦b - a⟧)) {E F : C} (hE : Wn S I E) (hF : Wn S J F) : HZ E F :=
  ExtCl.hzL (fun _ ⟨i, a, ha, ⟨e⟩⟩ => (ExtCl.hzR (fun _ ⟨j, b, hb, ⟨e'⟩⟩ => ((hz_sh (a := b - a) (by omega)).2 (h a ha b hb i j)).isoR e') hF).isoL e) hE

/-- an object with scalar endomorphisms and with parts in at most `r ≤ n` neighbouring degrees has all parts in one degree, if there are no maps of the degrees `2, ..., n` between the members of `S` -/
theorem one_deg (hS : SMC S) {n : ℤ} (h : ∀ r : ℤ, 2 ≤ r → r ≤ n → ∀ i j, HZ (S i) ((S j)⟦r⟧)) {E : C} (h1 : ∀ x : E ⟶ E, ∃ c : ℂ, x = c • 𝟙 E) (h0 : ¬ IsZero E) (b : ℤ) :
    ∀ (r : ℕ) (a : ℤ), b - a ≤ r → (r : ℤ) ≤ n → Wn S (Set.Ico a b) E → ∃ d, a ≤ d ∧ d < b ∧ Wn S {d} E := by
  intro r
  induction r with
  | zero => exact fun a hr _ hE => absurd (wn_empty (fun x hx => by have := hx.1; have := hx.2; push_cast at hr; omega) hE) h0
  | succ r ih =>
    intro a hr hn hE
    have hab : a < b := by
      by_contra hab
      exact h0 (wn_empty (fun x hx => by have := hx.1; have := hx.2; omega) hE)
    obtain ⟨D, Q, ⟨f, g, δ, H⟩, hD, hQ⟩ := hS.dec (a + 1) hE
    have hδ : δ = 0 := by
      refine hz_win (I := Set.Ico a b ∩ Set.Iio (a + 1)) (J := Set.Ico (a + 2) (b + 1)) (fun x hx y hy i j => h _ ?_ ?_ i j) hQ (Wn.shift 1 (fun x hx => ?_) hD) δ
      · have := hx.1.1; have := Set.mem_Iio.1 hx.2; have := hy.1; omega
      · have := hx.1.1; have := hy.2; push_cast at hr hn; omega
      · have := hx.1.2; have := Set.mem_Ici.1 hx.2; exact ⟨by omega, by omega⟩
    obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ H (𝟙 Q) (by dsimp; rw [hδ, comp_zero])
    dsimp at s hs
    obtain ⟨c, hc⟩ := h1 (g ≫ s)
    by_cases hc0 : c = 0
    · have hs0 : s = 0 := by
        calc s = (s ≫ g) ≫ s := by rw [← hs, Category.id_comp]
          _ = 0 := by rw [Category.assoc, hc, hc0, zero_smul, comp_zero]
      have hQ0 : IsZero Q := (IsZero.iff_id_eq_zero _).2 (by rw [hs, hs0, zero_comp])
      obtain ⟨e⟩ := (Tri.of H).iso₁₂ hQ0
      obtain ⟨d, h2, h3, h4⟩ := ih (a + 1) (by push_cast at hr; omega) (by push_cast at hn; omega) ((hD.mono (J := Set.Ico (a + 1) b) fun x (hx : x ∈ Set.Ico a b ∩ Set.Ici (a + 1)) => ⟨hx.2, hx.1.2⟩).iso e.symm)
      exact ⟨d, by omega, h3, h4⟩
    · have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ H
      have hf : f = 0 := by
        have h2 : c • f = 0 := by
          calc c • f = f ≫ (g ≫ s) := by rw [hc, Linear.comp_smul, Category.comp_id]
            _ = 0 := by rw [← Category.assoc, hfg, zero_comp]
        exact (smul_eq_zero.1 h2).resolve_left hc0
      obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₁ _ H (𝟙 (D⟦(1:ℤ)⟧)) (by dsimp; rw [hf]; simp)
      dsimp at t ht
      have hD0 : IsZero D := (isZero_shift 1).1 ((IsZero.iff_id_eq_zero _).2 (by rw [ht, hδ, comp_zero]))
      obtain ⟨e⟩ := (Tri.of H).iso₂₃ hD0
      exact ⟨a, le_rfl, hab, (hQ.mono fun x (hx : x ∈ Set.Ico a b ∩ Set.Iio (a + 1)) => by have := hx.1.1; have := Set.mem_Iio.1 hx.2; exact Set.mem_singleton_iff.2 (by omega)).iso e⟩

/-- `Y` is in the big interval of `S`: each member has its parts in the degrees `0, ..., n` -/
def Big (n : ℤ) (S Y : B → C) : Prop := ∀ i, Wn S (Set.Ico 0 (n + 1)) (Y i)

variable {n : ℤ}

theorem Big.up (hS : SMC S) (hY : SMC Y) (h : Big n S Y) {E : C} (hE : Up S n E) : Up Y 0 E := (hY.m1b 0 E).2 fun i m hm => by
  have h1 : Lo S (n + 1) (Y i) := lo_iff.2 ((h i).mono fun x (hx : x ∈ Set.Ico 0 (n + 1)) => hx.2)
  exact hS.hzUL (a := n) (b := n) le_rfl hE (Lo.mono (by omega) ((lo_shift (b := n + 1 + m) m rfl).2 h1))

theorem Big.le (h : Big n S Y) {E : C} (hE : Up Y 0 E) : Up S 0 E := up_le_up (fun i => up_iff.2 ((h i).mono fun x (hx : x ∈ Set.Ico 0 (n + 1)) => hx.1)) hE

/-- **M5 for `N`** (`n = N - 2`): each member of a simple-minded collection in the big interval of `S` is a shift `F[d]` of an object `F` of the heart of `S`, `0 ≤ d ≤ n` -/
theorem m5 (hS : SMC S) (hn : 0 ≤ n) (h : ∀ r : ℤ, 2 ≤ r → r ≤ n → ∀ i j, HZ (S i) ((S j)⟦r⟧)) (hY : SMC Y) (hB : Big n S Y) (i : B) : ∃ d, 0 ≤ d ∧ d ≤ n ∧ Wn S {d} (Y i) := by
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  obtain ⟨P, Q, ⟨f, g, δ, H⟩, hP, hQ⟩ := hS.dec (r : ℤ) (hB i)
  by_cases hf : f = 0
  · obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₁ _ H (𝟙 (P⟦(1:ℤ)⟧)) (by dsimp; rw [hf]; simp)
    dsimp at t ht
    have ht0 : t = 0 := hS.hzW (I := Set.Ici ((r : ℤ) + 1)) (J := Set.Ico 0 ((r : ℤ) + 1) ∩ Set.Iio (r : ℤ)) (fun a ha b hb => by have := Set.mem_Ici.1 ha; have := Set.mem_Iio.1 hb.2; omega)
      (Wn.shift 1 (fun x hx => by have := Set.mem_Ici.1 hx.2; exact Set.mem_Ici.2 (by omega)) hP) hQ t
    have hP0 : IsZero P := (isZero_shift 1).1 ((IsZero.iff_id_eq_zero _).2 (by rw [ht, ht0, zero_comp]))
    obtain ⟨e⟩ := (Tri.of H).iso₂₃ hP0
    obtain ⟨d, h1, h2, h3⟩ := one_deg hS h (hY.scalar i) (hY.nz i) r r 0 (by simp) le_rfl ((hQ.mono (J := Set.Ico 0 (r : ℤ)) fun x (hx : x ∈ Set.Ico 0 ((r : ℤ) + 1) ∩ Set.Iio (r : ℤ)) => ⟨hx.1.1, hx.2⟩).iso e)
    exact ⟨d, h1, h2.le, h3⟩
  · have hP1 : Up S r P := up_iff.2 (hP.mono fun x (hx : x ∈ Set.Ico 0 ((r : ℤ) + 1) ∩ Set.Ici (r : ℤ)) => hx.2)
    have h1 : Up S 0 (Q⟦(-1:ℤ)⟧) := hB.le (hY.cocone_up i (hB.up hS hY hP1) f hf (inv_rot_of_distTriang _ H))
    have h2 : Wn S (Set.Ico 1 (r : ℤ)) Q := hS.wn_inter ((up_shift (-1) (by norm_num)).1 h1) (lo_iff.2 (hQ.mono fun x (hx : x ∈ Set.Ico 0 ((r : ℤ) + 1) ∩ Set.Iio (r : ℤ)) => hx.2))
    have hr : (1:ℤ) ≤ r ∨ (r : ℤ) = 0 := by omega
    rcases hr with hr | hr
    · have h3a : Wn S (Set.Ico 1 ((r : ℤ) + 1)) P := Wn.mono (J := Set.Ico 1 ((r : ℤ) + 1)) (fun x (hx : x ∈ Set.Ico 0 ((r : ℤ) + 1) ∩ Set.Ici (r : ℤ)) => ⟨le_trans hr hx.2, hx.1.2⟩) hP
      have h3b : Wn S (Set.Ico 1 ((r : ℤ) + 1)) Q := Wn.mono (J := Set.Ico 1 ((r : ℤ) + 1)) (fun x (hx : x ∈ Set.Ico 1 (r : ℤ)) => ⟨hx.1, by have := hx.2; omega⟩) h2
      have h3 : Wn S (Set.Ico 1 ((r : ℤ) + 1)) (Y i) := ExtCl.tri (Tri.of H) h3a h3b
      obtain ⟨d, h1, h2, h3⟩ := one_deg hS h (hY.scalar i) (hY.nz i) (r + 1) r 1 (by omega) le_rfl h3
      exact ⟨d, by omega, by omega, h3⟩
    · exact ⟨0, le_rfl, hn, (hB i).mono fun x (hx : x ∈ Set.Ico 0 ((r : ℤ) + 1)) => by have := hx.1; have := hx.2; exact Set.mem_singleton_iff.2 (by omega)⟩

end Big

section Good

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w}

/-- **`Good` for `N`**: simple-minded, each member is `N`-spherical with the pairing, and between two different members there is at most one map, up to scalars, in all degrees together -/
structure GoodN (N : ℤ) (Y : B → C) : Prop where
  smc : SMC Y
  sph : ∀ i, Sph N (Y i)
  perf : ∀ i, Perf N (Y i)
  le_one : ∀ i j, i ≠ j → ∀ d : ℤ, Module.finrank ℂ (Y i ⟶ (Y j)⟦d⟧) ≤ 1
  uniq : ∀ i j, i ≠ j → ∀ d d' : ℤ, ¬ HZ (Y i) ((Y j)⟦d⟧) → ¬ HZ (Y i) ((Y j)⟦d'⟧) → d = d'

variable [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] [Fintype B] {q : B → B → ℕ} {S : B → C} {N : ℤ}

omit [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] [Fintype B] in
theorem sph_facts (hN : 3 ≤ N) {T : C} (h : Sph N T) : Module.finrank ℂ (T ⟶ T) = 1 ∧ Module.finrank ℂ (T ⟶ T⟦(1:ℤ)⟧) = 0 :=
  ⟨by have := h 0; rwa [fr_iso (Iso.refl T) (sh0 T), ite_eq_left (Or.inl rfl)] at this, by have := h 1; rwa [ite_eq_right (by omega)] at this⟩

/-- the hypotheses on `S`: finite dimensions, simple-minded, the Ringel formula with a positive form, no second extensions in the heart, and the table of the degrees -/
structure Base (N : ℤ) (q : B → B → ℕ) (S : B → C) : Prop where
  hN : 3 ≤ N
  fin : HomFin C
  smc : SMC S
  ringel : NONCYC.K3c q S
  ext2 : NONCYC.K3d S
  pos : ∀ x : B → ℤ, x ≠ 0 → 1 ≤ NONCYC.rf q x x
  tab : ∀ i j (m : ℤ), m ≠ 0 → m ≠ 1 → m ≠ N - 1 → m ≠ N → HZ (S i) ((S j)⟦m⟧)
  sph : ∀ i, Sph N (S i)
  perf : ∀ i, Perf N (S i)

variable (hb : Base N q S)

include hb

/-- at most one map in all degrees together, for two spherical objects of the heart -/
theorem four {T F : C} (hT : Hrt S T) (hF : Hrt S F) (sT : Sph N T) (sF : Sph N F) (h0 : HZ T F) (h1 : HZ T (F⟦(1:ℤ)⟧) ∨ HZ F T) :
    Module.finrank ℂ (T ⟶ F⟦(1:ℤ)⟧) + Module.finrank ℂ (F ⟶ T) + Module.finrank ℂ (F ⟶ T⟦(1:ℤ)⟧) ≤ 1 := by
  have hf := hb.fin
  have hc := hb.ringel
  have pos := hb.pos
  obtain ⟨t, ht, ct, -⟩ := NONCYC.exists_vec hT
  obtain ⟨f, hf', cf, -⟩ := NONCYC.exists_vec hF
  have e1 := hc T T t t hT hT ct ct
  have e2 := hc F F f f hF hF cf cf
  have e3 := hc T F t f hT hF ct cf
  have e4 := hc F T f t hF hT cf ct
  rw [(sph_facts hb.hN sT).1, (sph_facts hb.hN sT).2] at e1
  rw [(sph_facts hb.hN sF).1, (sph_facts hb.hN sF).2] at e2
  rw [(hz_iff hf).2 h0] at e3
  have ht0 : t ≠ 0 := fun h => by rw [h, NONCYC.rf_zero] at e1; norm_num at e1
  have p1 := pos (f + t) (fun h => ht0 (le_antisymm (fun i => by have := congrFun h i; have := hf' i; simp only [Pi.add_apply, Pi.zero_apply] at *; omega) ht))
  rw [NONCYC.rf_add_left, NONCYC.rf_add_right, NONCYC.rf_add_right, ← e1, ← e2, ← e3, ← e4] at p1
  rcases h1 with h1 | h1
  · rw [(hz_iff hf).2 h1] at e3 p1 ⊢
    have p2 := pos (f - t) (fun h => by
      rw [sub_eq_zero.1 h, ← e1] at e3; norm_num at e3)
    rw [NONCYC.rf_sub_left, NONCYC.rf_sub_right, NONCYC.rf_sub_right, ← e1, ← e2, ← e3, ← e4] at p2
    have key : Module.finrank ℂ (F ⟶ T) = 0 ∨ Module.finrank ℂ (F ⟶ T⟦(1:ℤ)⟧) = 0 := by
      by_cases hg : HZ F T
      · exact .inl ((hz_iff hf).2 hg)
      · obtain ⟨g, hg⟩ := not_forall.1 hg
        exact .inr ((hz_iff hf).2 (NONCYC.not_both hb.smc hb.ext2 hT hF (NONCYC.scalar (sph_facts hb.hN sT).1) (NONCYC.scalar (sph_facts hb.hN ((sph_shift 1).2 sF)).1) h1
          ((hz_iff hf).1 (sph_facts hb.hN sT).2) ((hz_iff hf).1 (sph_facts hb.hN sF).2) g hg))
    push_cast at p1 p2; omega
  · rw [(hz_iff hf).2 h1] at p1 ⊢
    push_cast at p1; omega

/-- **G1 for `N`**: a simple-minded collection in the big interval of `S` with spherical members is `GoodN` -/
theorem good_of_big {Y : B → C} (hY : SMC Y) (hB : Big (N - 2) S Y) (sY : ∀ i, Sph N (Y i)) (pY : ∀ i, Perf N (Y i)) : GoodN N Y := by
  have hN := hb.hN
  have hf := hb.fin
  have main : ∀ i j, i ≠ j → ∃ (E F : C) (s : ℤ), (∀ d : ℤ, Module.finrank ℂ (Y i ⟶ (Y j)⟦d⟧) = Module.finrank ℂ (E ⟶ F⟦s + d⟧)) ∧
      (∀ r : ℤ, r ≠ 0 → r ≠ 1 → r ≠ N - 1 → r ≠ N → Module.finrank ℂ (E ⟶ F⟦r⟧) = 0) ∧ Module.finrank ℂ (E ⟶ F⟦(0:ℤ)⟧) + Module.finrank ℂ (E ⟶ F⟦(1:ℤ)⟧) + Module.finrank ℂ (E ⟶ F⟦N - 1⟧) + Module.finrank ℂ (E ⟶ F⟦N⟧) ≤ 1 := by
    intro i j hij
    have ht : ∀ r : ℤ, 2 ≤ r → r ≤ N - 2 → ∀ i j, HZ (S i) ((S j)⟦r⟧) := fun r h1 h2 i j => hb.tab i j r (by omega) (by omega) (by omega) (by omega)
    obtain ⟨p, -, -, hp⟩ := m5 hb.smc (by omega) ht hY hB i
    obtain ⟨p', -, -, hp'⟩ := m5 hb.smc (by omega) ht hY hB j
    obtain ⟨E, hE, ⟨e⟩⟩ := wn_sing hp
    obtain ⟨F, hF, ⟨e'⟩⟩ := wn_sing hp'
    have sE : Sph N E := (sph_shift p).1 (sph_iso e (sY i))
    have sF : Sph N F := (sph_shift p').1 (sph_iso e' (sY j))
    have pE : Perf N E := perf_iso (shc E (by omega : p + -p = 0) ≪≫ sh0 E) (perf_shift (perf_iso e (pY i)) (-p))
    have dim : ∀ {E F : C} {p p' : ℤ} {i j : B} (_ : Y i ≅ E⟦p⟧) (_ : Y j ≅ F⟦p'⟧) (d : ℤ), Module.finrank ℂ (Y i ⟶ (Y j)⟦d⟧) = Module.finrank ℂ (E ⟶ F⟦p' - p + d⟧) := fun {E F p p' i j} e e' d => by
      rw [(KTWIST.shE'' E F (p' - p + d) p (p' + d) (by omega)).finrank_eq]
      exact fr_iso e (shi d e' ≪≫ shc F rfl)
    have dual : ∀ r r' : ℤ, r + r' = N → Module.finrank ℂ (E ⟶ F⟦r⟧) = Module.finrank ℂ (F ⟶ E⟦r'⟧) := fun r r' hr => by
      rw [perf_eq hf (by rw [sE N]; simp) pE (F⟦r⟧), (KTWIST.shE'' F E r' r N (by omega)).finrank_eq]
    have z1 : ∀ d ≤ (0:ℤ), HZ (Y i) ((Y j)⟦d⟧) := fun d hd => by
      rcases hd.eq_or_lt with rfl | hd
      · exact (show HZ (Y i) (Y j) from hY.orth i j hij).isoR (sh0 _)
      · exact hY.neg i j d hd
    have z2 : ∀ d ≤ (0:ℤ), HZ (Y j) ((Y i)⟦d⟧) := fun d hd => by
      rcases hd.eq_or_lt with rfl | hd
      · exact (show HZ (Y j) (Y i) from hY.orth j i hij.symm).isoR (sh0 _)
      · exact hY.neg j i d hd
    have w1 : ∀ r ≤ p' - p, HZ E (F⟦r⟧) := fun r hr => (hz_iff hf).1 (by
      have := dim e e' (r - (p' - p)); rw [show p' - p + (r - (p' - p)) = r by ring] at this; rw [← this]; exact (hz_iff hf).2 (z1 _ (by omega)))
    have w2 : ∀ r ≤ p - p', HZ F (E⟦r⟧) := fun r hr => (hz_iff hf).1 (by
      have := dim e' e (r - (p - p')); rw [show p - p' + (r - (p - p')) = r by ring] at this; rw [← this]; exact (hz_iff hf).2 (z2 _ (by omega)))
    refine ⟨E, F, p' - p, dim e e', fun r r0 r1 r2 r3 => (hz_iff hf).2 (K3N.hrt_hz (fun i j => hb.tab i j r r0 r1 r2 r3) hE hF), ?_⟩
    rw [dual (N - 1) 1 (by omega), dual N 0 (by omega), fr_iso (Iso.refl E) (sh0 F), fr_iso (Iso.refl F) (sh0 E)]
    rcases le_total p p' with h | h
    · have h0 : HZ E F := (w1 0 (by omega)).isoR (sh0 F).symm
      have := four hb hE hF sE sF h0 (by
        rcases h.eq_or_lt with h | h
        · exact .inr ((w2 0 (by omega)).isoR (sh0 E).symm)
        · exact .inl (w1 1 (by omega)))
      rw [(hz_iff hf).2 h0]; omega
    · have h0 : HZ F E := (w2 0 (by omega)).isoR (sh0 E).symm
      have := four hb hF hE sF sE h0 (by
        rcases h.eq_or_lt with h | h
        · exact .inr ((w1 0 (by omega)).isoR (sh0 F).symm)
        · exact .inl (w2 1 (by omega)))
      rw [(hz_iff hf).2 h0]; omega
  refine ⟨hY, sY, pY, fun i j hij d => ?_, fun i j hij d d' hd hd' => ?_⟩
  · obtain ⟨E, F, s, h1, h2, h3⟩ := main i j hij
    rw [h1]
    by_cases r0 : s + d = 0
    · rw [r0]; omega
    by_cases r1 : s + d = 1
    · rw [r1]; omega
    by_cases r2 : s + d = N - 1
    · rw [r2]; omega
    by_cases r3 : s + d = N
    · rw [r3]; omega
    rw [h2 _ r0 r1 r2 r3]; omega
  · obtain ⟨E, F, s, h1, h2, h3⟩ := main i j hij
    have key : ∀ d : ℤ, ¬ HZ (Y i) ((Y j)⟦d⟧) → (s + d = 0 ∧ Module.finrank ℂ (E ⟶ F⟦(0:ℤ)⟧) ≠ 0) ∨ (s + d = 1 ∧ Module.finrank ℂ (E ⟶ F⟦(1:ℤ)⟧) ≠ 0) ∨
        (s + d = N - 1 ∧ Module.finrank ℂ (E ⟶ F⟦N - 1⟧) ≠ 0) ∨ (s + d = N ∧ Module.finrank ℂ (E ⟶ F⟦N⟧) ≠ 0) := fun d hd => by
      have h4 : Module.finrank ℂ (E ⟶ F⟦s + d⟧) ≠ 0 := fun h => hd ((hz_iff hf).1 ((h1 d).trans h))
      by_cases r0 : s + d = 0
      · rw [r0] at h4; exact .inl ⟨r0, h4⟩
      by_cases r1 : s + d = 1
      · rw [r1] at h4; exact .inr (.inl ⟨r1, h4⟩)
      by_cases r2 : s + d = N - 1
      · rw [r2] at h4; exact .inr (.inr (.inl ⟨r2, h4⟩))
      by_cases r3 : s + d = N
      · rw [r3] at h4; exact .inr (.inr (.inr ⟨r3, h4⟩))
      exact absurd (h2 _ r0 r1 r2 r3) h4
    have a := key d hd
    have b := key d' hd'
    omega

end Good

end TOPN

end

section

namespace TOPN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

open KTWIST (TwGen Aut3 TwTri)

open REACH (swp ne_iso hz_src hz_tgt TwObj)

open NONCYC (fr_iso HomFin hz_iff)

universe v u w

section Col

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w} {N : ℤ} {Y : B → C}

theorem GoodN.pos (h : GoodN N Y) {i j : B} (hij : i ≠ j) {d : ℤ} (hd : ¬ HZ (Y i) ((Y j)⟦d⟧)) : 1 ≤ d := by
  by_contra h0
  rcases (show d ≤ 0 by omega).eq_or_lt with rfl | h1
  · exact hd ((show HZ (Y i) (Y j) from h.smc.orth i j hij).isoR (sh0 _))
  · exact hd (h.smc.neg i j d h1)

/-- the duality of the degrees -/
theorem GoodN.dual (h : GoodN N Y) {i j : B} {d d' : ℤ} (hd' : d + d' = N) (hd : ¬ HZ (Y i) ((Y j)⟦d⟧)) : ¬ HZ (Y j) ((Y i)⟦d'⟧) := by
  obtain ⟨f, hf⟩ := not_forall.1 hd
  obtain ⟨g, hg⟩ := (h.perf i _).1 f hf
  intro h0
  exact hg (by rw [(hz_sh (n := d) (a := d') (b := N) (by omega)).2 h0 g, comp_zero])

/-- the maps from the shifts of `Y k` to `Y j` are 0 outside one degree -/
theorem GoodN.van (h : GoodN N Y) {k j : B} (hj : j ≠ k) {e : ℤ} (he : ¬ HZ (Y k) ((Y j)⟦e⟧)) {n : ℤ} (hn : n ≠ -e) : HZ ((Y k)⟦n⟧) (Y j) := by
  by_contra h1
  have := h.uniq k j hj.symm (-n) e (fun h0 => h1 (hz_src (l := -n) (by omega) h0)) he
  omega

variable {T : C ⥤ C} [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

/-- the twist of `Y j`: an extension of `Y j` by one shift of `Y k` -/
theorem GoodN.cone (h : GoodN N Y) (hF : HomFin C) {k j : B} (hj : j ≠ k) (hT : TA N T (Y k)) {e : ℤ} (he : ¬ HZ (Y k) ((Y j)⟦e⟧)) : ∃ F, Tri (Y j) F ((Y k)⟦1 - e⟧) ∧ Nonempty (T.obj (Y j) ≅ F) := by
  have hn : ¬ HZ ((Y k)⟦-e⟧) (Y j) := fun h0 => he (hz_tgt (by omega) h0)
  obtain ⟨p, hp⟩ := not_forall.1 hn
  obtain ⟨F, η, δ, H⟩ := distinguished_cocone_triangle p
  refine ⟨F, (Tri.of H).rot.iso (Iso.refl _) (Iso.refl _) (shc _ (by omega)).symm, hT.one (Y j) F (-e) (fun n hn => h.van hj he hn) ?_ p η δ hp H⟩
  have h1 : Module.finrank ℂ ((Y k)⟦-e⟧ ⟶ Y j) = Module.finrank ℂ (Y k ⟶ (Y j)⟦e⟧) := by
    rw [(KTWIST.shE'' (Y k) (Y j) e (-e) 0 (by omega)).finrank_eq]; exact fr_iso (Iso.refl _) (sh0 _).symm
  have h2 := h.le_one k j hj.symm e
  rw [← h1] at h2
  have h3 : Module.finrank ℂ ((Y k)⟦-e⟧ ⟶ Y j) ≠ 0 := fun h0 => hn ((hz_iff hF).1 h0)
  omega

/-- the object that the twist sends to `Y j`: an extension of `Y j` by one shift of `Y k` -/
theorem GoodN.cocone (h : GoodN N Y) (hF : HomFin C) (hN : 3 ≤ N) {k j : B} (hj : j ≠ k) (hT : TA N T (Y k)) (ha : Aut3 T) {e : ℤ} (he : ¬ HZ (Y j) ((Y k)⟦e⟧)) :
    ∃ E, Tri ((Y k)⟦e - 1⟧) E (Y j) ∧ Nonempty (T.obj E ≅ Y j) := by
  have hn : ¬ HZ (Y j) ((Y k)⟦e - 1⟧⟦(1:ℤ)⟧) := fun h0 => he (h0.isoR (shc _ (by omega)).symm)
  obtain ⟨c, hc⟩ := not_forall.1 hn
  obtain ⟨E, a, b, H⟩ := distinguished_cocone_triangle₂ c
  have hk := h.dual (d' := N - e) (by omega) he
  refine ⟨E, Tri.of H, (hT.shift ha (e - 1)).fwd hF hN ((sph_shift _).2 (h.sph k)) (perf_shift (h.perf k) _) (fun n hn => ?_) ?_ hc H⟩
  · exact (h.van hj hk (n := e - 1 + n) (by omega)).isoL (shc _ rfl)
  · have h2 := h.le_one j k hj e
    rw [fr_iso (Iso.refl (Y j)) (shc (Y k) (show e - 1 + 1 = e by omega)).symm] at h2
    have h3 : Module.finrank ℂ (Y j ⟶ (Y k)⟦e - 1⟧⟦(1:ℤ)⟧) ≠ 0 := fun h0 => hn ((hz_iff hF).1 h0)
    omega

/-- a forward tilt at another place: `Y j` stays, or the twist sends the new member to `Y j` -/
theorem GoodN.place_fwd (h : GoodN N Y) (hF : HomFin C) (hN : 3 ≤ N) {k : B} (hT : TA N T (Y k)) {W : B → C} (t : Fwd Y k W) {j : B} (hj : j ≠ k) :
    (HZ (Y j) ((Y k)⟦(1:ℤ)⟧) ∧ Nonempty (W j ≅ Y j)) ∨ (Tri (Y k) (W j) (Y j) ∧ Nonempty (T.obj (W j) ≅ Y j)) := by
  rcases t.2 j hj with h1 | ⟨h1, a, b, c, hc, H⟩
  · exact .inl h1
  · have hk := h.dual (d' := N - 1) (by omega) (fun h0 => hc (h0 c) : ¬ HZ (Y j) ((Y k)⟦(1:ℤ)⟧))
    exact .inr ⟨Tri.of H, hT.fwd hF hN (h.sph k) (h.perf k) (fun n hn => h.van hj hk (by omega)) h1 hc H⟩

/-- a backward tilt at another place: `Y j` stays, or the new member is the twist of `Y j` -/
theorem GoodN.place_bwd (h : GoodN N Y) {k : B} (hT : TA N T (Y k)) {W : B → C} (t : Bwd Y k W) {j : B} (hj : j ≠ k) :
    (HZ (Y k) ((Y j)⟦(1:ℤ)⟧) ∧ Nonempty (W j ≅ Y j)) ∨ (Tri (Y j) (W j) (Y k) ∧ Nonempty (T.obj (Y j) ≅ W j)) := by
  rcases t.2 j hj with h1 | ⟨h1, a, b, c, hc, H⟩
  · exact .inl h1
  · refine .inr ⟨Tri.of H, ?_⟩
    let p : (Y k)⟦(-1:ℤ)⟧ ⟶ Y j := (Triangle.mk a b c).invRotate.mor₁
    have H' := inv_rot_of_distTriang _ H
    have hp : p ≠ 0 := fun h0 => hc ((Triangle.mor₃_eq_zero_iff_mono₁ _ H).2 ((Triangle.mor₁_eq_zero_iff_mono₂ _ H').1 h0))
    refine hT.one (Y j) (W j) (-1) (fun n hn => h.van hj (e := 1) (fun h0 => hc (h0 c)) hn) ?_ p _ _ hp H'
    rw [← h1, (KTWIST.shE'' (Y k) (Y j) 1 (-1) 0 (by omega)).finrank_eq]
    exact fr_iso (Iso.refl _) (sh0 _).symm

end Col

section Main

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w} {N : ℤ} {s : C → Prop} {S : B → C}

theorem goodN_iso {X X' : B → C} (a : ∀ i, Nonempty (X i ≅ X' i)) (h : GoodN N X) : GoodN N X' :=
  ⟨REACH.smc_iso a h.smc, fun i => sph_iso (a i).some (h.sph i), fun i => perf_iso (a i).some (h.perf i), fun i j hij d => by
    rw [← fr_iso (a i).some (shi d (a j).some)]; exact h.le_one i j hij d, fun i j hij d d' h1 h2 =>
      h.uniq i j hij d d' (fun h0 => h1 (h0.iso (a i).some.symm (shi d (a j).some.symm))) (fun h0 => h2 (h0.iso (a i).some.symm (shi d' (a j).some.symm)))⟩

theorem smc_aut {Φ : C ⥤ C} (ha : Aut3 Φ) {X : B → C} (h : SMC X) : SMC (fun i => Φ.obj (X i)) := by
  obtain ⟨_, ⟨_, _⟩, _, _⟩ := ha; exact REACH.smc_map Φ h

theorem goodN_map {Φ : C ⥤ C} (ha : Aut3 Φ) {X : B → C} (h : GoodN N X) : GoodN N (fun i => Φ.obj (X i)) := by
  refine ⟨smc_aut ha h.smc, fun i => aut_sph ha (h.sph i), fun i => perf_map ha (h.perf i), fun i j hij d => ?_, fun i j hij d d' h1 h2 => ?_⟩
  · obtain ⟨_, ⟨_, _⟩, _, _⟩ := ha
    exact (REACH.fr_map Φ _ _ _).trans_le (h.le_one i j hij d)
  · obtain ⟨_, ⟨_, _⟩, _, _⟩ := ha
    exact h.uniq i j hij d d' (fun h0 => h1 (REACH.hz_map Φ h0)) (fun h0 => h2 (REACH.hz_map Φ h0))

variable [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] [Fintype B] {q : B → B → ℕ}

/-- a collection that a simple-minded one in the big interval with twist images as members -/
structure Inv (N : ℤ) (s : C → Prop) (S Y : B → C) : Prop where
  smc : SMC Y
  big : Big (N - 2) S Y
  tw : ∀ i, TwObj s S (Y i)

variable (hb : Base N q S) (hs : ∀ a, s (S a)) (hT : ∀ a, ∃ T : C ⥤ C, IsTwist (S a) T ∧ Nonempty (T.obj (S a) ≅ (S a)⟦1 - N⟧))

include hb

theorem tw_sph {E : C} (h : TwObj s S E) : Sph N E ∧ Perf N E := by
  obtain ⟨Θ, a, m, hΘ, ⟨e⟩⟩ := h
  exact ⟨sph_iso e.symm (aut_sph hΘ.aut ((sph_shift m).2 (hb.sph a))), perf_iso e.symm (perf_map hΘ.aut (perf_shift (hb.perf a) m))⟩

theorem Inv.good {Y : B → C} (h : Inv N s S Y) : GoodN N Y := good_of_big hb h.smc h.big (fun i => (tw_sph hb (h.tw i)).1) fun i => (tw_sph hb (h.tw i)).2

theorem inv_self : Inv N s S S := ⟨hb.smc, fun i => mem_gen i ⟨le_rfl, by have := hb.hN; omega⟩, REACH.twObj_self⟩

include hs hT

/-- the twist at a member that is a twist image of a shift of a member of `S` -/
theorem ta_gen {K : C} (hK : TwObj s S K) : ∃ Ψ : C ⥤ C, TwGen s Ψ ∧ TA N Ψ K := by
  obtain ⟨Θ, a, m, hΘ, ⟨e⟩⟩ := hK
  obtain ⟨Ω, hΩ, i1, i2⟩ := hΘ.exists_inv
  obtain ⟨T, hT, e'⟩ := hT a
  have g : TwGen s T := .twist (hs a) hT
  have g' : TwGen s (Ω ⋙ T ⋙ Θ) := hΩ.comp (g.comp hΘ)
  exact ⟨_, g', (((TA.of hT e').shift g.aut m).conj g.aut hΘ.aut hΩ.aut i1 i2).iso g'.aut e.symm⟩

theorem step_fwd {Y W : B → C} (hY : Inv N s S Y) {k : B} (t : Fwd Y k W) : ∃ Ψ : C ⥤ C, TwGen s Ψ ∧ Inv N s S fun i => Ψ.obj (W i) := by
  have hN := hb.hN
  have hF := hb.fin
  have g := hY.good hb
  obtain ⟨Ψ, hΨ, ta⟩ := ta_gen hb hs hT (hY.tw k)
  obtain ⟨Ω, hΩ, i1, i2⟩ := hΨ.exists_inv
  have hrig : HZ (Y k) ((Y k)⟦(1:ℤ)⟧) := (hz_iff hF).1 (sph_facts hN (g.sph k)).2
  have hW : SMC W := ((m2f Y k hY.smc hrig).2 W t).1
  have tw : ∀ i, TwObj s S (W i) := fun i => by
    by_cases hi : i = k
    · subst hi; exact ((hY.tw i).shift 1).iso t.1
    rcases g.place_fwd hF hN ta t hi with ⟨-, h1⟩ | ⟨-, ⟨e⟩⟩
    · exact (hY.tw i).iso h1
    · exact ((hY.tw i).map hΩ).iso ⟨(i1 _).some.symm ≪≫ Ω.mapIso e⟩
  obtain ⟨d, h0, h1, h2⟩ := m5 hb.smc (by omega) (fun r a b i j => hb.tab i j r (by omega) (by omega) (by omega) (by omega)) hY.smc hY.big k
  have hk : ∀ {a b : ℤ}, d + a = b → 0 ≤ b → b < N - 2 + 1 → Wn S (Set.Ico 0 (N - 2 + 1)) ((Y k)⟦a⟧) := fun {a b} hab hb0 hb1 =>
    Wn.shift a (fun x hx => by rw [Set.mem_singleton_iff.1 hx, hab]; exact ⟨hb0, hb1⟩) h2
  rcases h1.lt_or_eq with h1 | rfl
  · refine ⟨𝟭 C, .id, hW, fun i => ?_, tw⟩
    show Wn S (Set.Ico 0 (N - 2 + 1)) (W i)
    by_cases hi : i = k
    · subst hi; exact (hk (a := 1) rfl (by omega) (by omega)).iso t.1.some
    rcases g.place_fwd hF hN ta t hi with ⟨-, ⟨e⟩⟩ | ⟨h3, -⟩
    · exact (hY.big i).iso e
    · exact ExtCl.tri h3 (hY.big k) (hY.big i)
  · refine ⟨Ψ, hΨ, smc_aut hΨ.aut hW, fun i => ?_, fun i => (tw i).map hΨ⟩
    show Wn S (Set.Ico 0 (N - 2 + 1)) (Ψ.obj (W i))
    have := hΨ.aut.1
    by_cases hi : i = k
    · subst hi
      exact (hk (a := 2 - N) (b := 0) (by omega) le_rfl (by omega)).iso (Ψ.mapIso t.1.some ≪≫ (ta.self 1 (2 - N) (by omega)).some)
    rcases g.place_fwd hF hN ta t hi with ⟨h3, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩
    · by_cases hall : ∀ m : ℤ, HZ ((Y k)⟦m⟧) (Y i)
      · exact (hY.big i).iso (Ψ.mapIso e ≪≫ (ta.zero _ hall).some)
      · obtain ⟨m, hm⟩ := not_forall.1 hall
        have hm' : ¬ HZ (Y k) ((Y i)⟦-m⟧) := fun h => hm (hz_src (by omega) h)
        obtain ⟨F, hF1, ⟨e1⟩⟩ := g.cone hF hi ta hm'
        have p1 := g.pos (Ne.symm hi) hm'
        have p2 := g.dual (d' := N - -m) (by omega) hm'
        have p3 := g.pos hi p2
        have p4 : N - -m ≠ 1 := fun h => p2 (by rw [h]; exact h3)
        exact (ExtCl.tri hF1 (hY.big i) (hk (a := 1 - -m) rfl (by omega) (by omega))).iso (Ψ.mapIso e ≪≫ e1)
    · exact (hY.big i).iso e

theorem step_bwd {Y W : B → C} (hY : Inv N s S Y) {k : B} (t : Bwd Y k W) : ∃ Ψ : C ⥤ C, TwGen s Ψ ∧ Inv N s S fun i => Ψ.obj (W i) := by
  have hN := hb.hN
  have hF := hb.fin
  have g := hY.good hb
  obtain ⟨Ψ, hΨ, ta⟩ := ta_gen hb hs hT (hY.tw k)
  obtain ⟨Ω, hΩ, i1, i2⟩ := hΨ.exists_inv
  have hrig : HZ (Y k) ((Y k)⟦(1:ℤ)⟧) := (hz_iff hF).1 (sph_facts hN (g.sph k)).2
  have hW : SMC W := ((m2b Y k hY.smc hrig).2 W t).1
  have tw : ∀ i, TwObj s S (W i) := fun i => by
    by_cases hi : i = k
    · subst hi; exact ((hY.tw i).shift (-1)).iso t.1
    rcases g.place_bwd ta t hi with ⟨-, h1⟩ | ⟨-, ⟨e⟩⟩
    · exact (hY.tw i).iso h1
    · exact ((hY.tw i).map hΨ).iso ⟨e.symm⟩
  obtain ⟨d, h0, h1, h2⟩ := m5 hb.smc (by omega) (fun r a b i j => hb.tab i j r (by omega) (by omega) (by omega) (by omega)) hY.smc hY.big k
  have hk : ∀ {a b : ℤ}, d + a = b → 0 ≤ b → b < N - 2 + 1 → Wn S (Set.Ico 0 (N - 2 + 1)) ((Y k)⟦a⟧) := fun {a b} hab hb0 hb1 =>
    Wn.shift a (fun x hx => by rw [Set.mem_singleton_iff.1 hx, hab]; exact ⟨hb0, hb1⟩) h2
  have inv : ∀ {E F : C}, Nonempty (Ψ.obj E ≅ F) → Nonempty (Ω.obj F ≅ E) := fun ⟨e⟩ => by
    have := hΩ.aut.1
    exact ⟨Ω.mapIso e.symm ≪≫ (i1 _).some⟩
  rcases h0.lt_or_eq with h0 | rfl
  · refine ⟨𝟭 C, .id, hW, fun i => ?_, tw⟩
    show Wn S (Set.Ico 0 (N - 2 + 1)) (W i)
    by_cases hi : i = k
    · subst hi; exact (hk (a := -1) rfl (by omega) (by omega)).iso t.1.some
    rcases g.place_bwd ta t hi with ⟨-, ⟨e⟩⟩ | ⟨h3, -⟩
    · exact (hY.big i).iso e
    · exact ExtCl.tri h3 (hY.big i) (hY.big k)
  · refine ⟨Ω, hΩ, smc_aut hΩ.aut hW, fun i => ?_, fun i => (tw i).map hΩ⟩
    show Wn S (Set.Ico 0 (N - 2 + 1)) (Ω.obj (W i))
    have := hΩ.aut.1
    by_cases hi : i = k
    · subst hi
      exact (hk (a := N - 2) (b := N - 2) (by omega) (by omega) (by omega)).iso (Ω.mapIso t.1.some ≪≫ (inv (ta.self (N - 2) (-1) (by omega))).some)
    rcases g.place_bwd ta t hi with ⟨h3, ⟨e⟩⟩ | ⟨-, e⟩
    · by_cases hall : ∀ m : ℤ, HZ (Y i) ((Y k)⟦m⟧)
      · have hall' : ∀ m : ℤ, HZ ((Y k)⟦m⟧) (Y i) := fun m => by
          by_contra hm
          exact g.dual (d := -m) (d' := N - -m) (by omega) (fun h => hm (hz_src (by omega) h)) (hall _)
        exact (hY.big i).iso (Ω.mapIso e ≪≫ (inv (ta.zero _ hall')).some)
      · obtain ⟨m, hm⟩ := not_forall.1 hall
        obtain ⟨E, hE, e1⟩ := g.cocone hF hN hi ta hΨ.aut hm
        have p1 := g.pos hi hm
        have p2 := g.dual (d' := N - m) (by omega) hm
        have p3 := g.pos (Ne.symm hi) p2
        have p4 : N - m ≠ 1 := fun h => p2 (by rw [h]; exact h3)
        exact (ExtCl.tri hE (hk (a := m - 1) rfl (by omega) (by omega)) (hY.big i)).iso (Ω.mapIso e ≪≫ (inv e1).some)
    · exact (hY.big i).iso (inv e).some

/-- **G2 (a) for `N`**: a reachable collection is the image, under a functor made from the twists, of a simple-minded collection in the big interval of `S` whose members are twist images of shifts of members of `S` -/
theorem reach {X : B → C} (h : Rch S X) : ∃ (Θ : C ⥤ C) (Y : B → C), TwGen s Θ ∧ Inv N s S Y ∧ ∀ i, Nonempty (X i ≅ Θ.obj (Y i)) := by
  have go : ∀ {X X' : B → C} {k : B}, (∃ (Θ : C ⥤ C) (Y : B → C), TwGen s Θ ∧ Inv N s S Y ∧ ∀ i, Nonempty (X i ≅ Θ.obj (Y i))) → (Fwd X k X' ∨ Bwd X k X') →
      ∃ (Θ : C ⥤ C) (Y : B → C), TwGen s Θ ∧ Inv N s S Y ∧ ∀ i, Nonempty (X' i ≅ Θ.obj (Y i)) := by
    rintro X X' k ⟨Θ, Y, hΘ, hY, h4⟩ t
    obtain ⟨Ω, hΩ, i1, i2⟩ := hΘ.exists_inv
    have hs2 : ∃ Ψ : C ⥤ C, TwGen s Ψ ∧ Inv N s S fun i => Ψ.obj (Ω.obj (X' i)) := by
      rcases t with t | t
      · exact step_fwd hb hs hT hY (REACH.fwd_iso (fun i => ⟨Ω.mapIso (h4 i).some ≪≫ (i1 _).some⟩) (fun i => ⟨Iso.refl _⟩) (hΩ.aut.fwd t))
      · exact step_bwd hb hs hT hY (REACH.bwd_iso (fun i => ⟨Ω.mapIso (h4 i).some ≪≫ (i1 _).some⟩) (fun i => ⟨Iso.refl _⟩) (hΩ.aut.bwd t))
    obtain ⟨Ψ, hΨ, hI⟩ := hs2
    obtain ⟨Ψ', hΨ', j1, -⟩ := hΨ.exists_inv
    exact ⟨Ψ' ⋙ Θ, _, hΨ'.comp hΘ, hI, fun i => ⟨(i2 _).some.symm ≪≫ Θ.mapIso (j1 _).some.symm⟩⟩
  induction h with
  | base a => exact ⟨𝟭 C, S, .id, inv_self hb, a⟩
  | fwd _ t ih => exact go ih (.inl t)
  | bwd _ t ih => exact go ih (.inr t)

/-- each reachable collection is `GoodN` -/
theorem reach_good {X : B → C} (h : Rch S X) : GoodN N X := by
  obtain ⟨Θ, Y, hΘ, hY, e⟩ := reach hb hs hT h
  exact goodN_iso (fun i => ⟨(e i).some.symm⟩) (goodN_map hΘ.aut (hY.good hb))

end Main

end TOPN

end

section

namespace TOPN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

open KTWIST (TwGen Aut3 TwTri)

open REACH (hz_src hz_tgt TwObj)

open NONCYC (fr_iso HomFin hz_iff)

universe v u w

section Seq

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

/-- the ranks of the maps `Hom(X, -)` in the long exact sequence: `a (k+1) = r k + r (k+1)`, `r k ≤ a k` -/
theorem seq_cov (hF : HomFin C) (X : C) : ∀ (k : ℕ) (T : Triangle C), T ∈ distTriang C →
    Module.finrank ℂ (X ⟶ ((Triangle.rotate (C := C))^[k + 1] T).obj₁) =
      Module.finrank ℂ (LinearMap.range (Linear.rightComp ℂ X ((Triangle.rotate (C := C))^[k] T).mor₁)) + Module.finrank ℂ (LinearMap.range (Linear.rightComp ℂ X ((Triangle.rotate (C := C))^[k + 1] T).mor₁)) := by
  intro k
  induction k with
  | zero =>
    intro T hT
    have := hF X T.obj₂
    have e := (Linear.rightComp ℂ X T.mor₂).finrank_range_add_finrank_ker
    have h : LinearMap.range (Linear.rightComp ℂ X T.mor₁) = LinearMap.ker (Linear.rightComp ℂ X T.mor₂) := by
      ext u
      constructor
      · rintro ⟨w, rfl⟩
        show (w ≫ T.mor₁) ≫ T.mor₂ = 0
        rw [Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]
      · intro hu
        obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ hT u hu
        exact ⟨w, hw.symm⟩
    rw [← h] at e
    exact e.symm.trans (add_comm _ _)
  | succ k ih => exact fun T hT => ih T.rotate (rot_of_distTriang _ hT)

/-- the same for `Hom(-, X)` -/
theorem seq_con (hF : HomFin C) (X : C) : ∀ (k : ℕ) (T : Triangle C), T ∈ distTriang C →
    Module.finrank ℂ (((Triangle.rotate (C := C))^[k + 1] T).obj₁ ⟶ X) =
      Module.finrank ℂ (LinearMap.range (Linear.leftComp ℂ X ((Triangle.rotate (C := C))^[k] T).mor₁)) + Module.finrank ℂ (LinearMap.range (Linear.leftComp ℂ X ((Triangle.rotate (C := C))^[k + 1] T).mor₁)) := by
  intro k
  induction k with
  | zero =>
    intro T hT
    have := hF T.obj₂ X
    have e := (Linear.leftComp ℂ X T.mor₁).finrank_range_add_finrank_ker
    have h : LinearMap.range (Linear.leftComp ℂ X T.mor₂) = LinearMap.ker (Linear.leftComp ℂ X T.mor₁) := by
      ext u
      constructor
      · rintro ⟨w, rfl⟩
        show T.mor₁ ≫ T.mor₂ ≫ w = 0
        rw [← Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, zero_comp]
      · intro hu
        obtain ⟨w, hw⟩ := Triangle.yoneda_exact₂ _ hT u hu
        exact ⟨w, hw.symm⟩
    rw [← h] at e
    exact e.symm
  | succ k ih => exact fun T hT => ih T.rotate (rot_of_distTriang _ hT)

theorem rk_cov_le (hF : HomFin C) (X : C) {A D : C} (f : A ⟶ D) : Module.finrank ℂ (LinearMap.range (Linear.rightComp ℂ X f)) ≤ Module.finrank ℂ (X ⟶ A) := by
  have := hF X A; exact LinearMap.finrank_range_le _

/-- **the dimensions of `Hom^d(X, -)`** in a triangle `A → E → D`, from the degree `s` upwards, by the ranks `r` of the maps of the long exact sequence -/
theorem les_cov (hF : HomFin C) (X : C) {A E D : C} (t : Tri A E D) (s : ℤ) : ∃ r : ℕ → ℕ, r 0 ≤ Module.finrank ℂ (X ⟶ A⟦s⟧) ∧ ∀ (k : ℕ) (d : ℤ), d = s + k →
    Module.finrank ℂ (X ⟶ E⟦d⟧) = r (3 * k) + r (3 * k + 1) ∧ Module.finrank ℂ (X ⟶ D⟦d⟧) = r (3 * k + 1) + r (3 * k + 2) ∧ Module.finrank ℂ (X ⟶ A⟦d + 1⟧) = r (3 * k + 2) + r (3 * k + 3) := by
  obtain ⟨f, g, h, H⟩ := t.shift s
  let T := Triangle.mk f g h
  have ob : ∀ k : ℕ, Nonempty (((Triangle.rotate (C := C))^[3 * k] T).obj₁ ≅ A⟦s + k⟧) ∧ Nonempty (((Triangle.rotate (C := C))^[3 * k] T).obj₂ ≅ E⟦s + k⟧) ∧ Nonempty (((Triangle.rotate (C := C))^[3 * k] T).obj₃ ≅ D⟦s + k⟧) := by
    intro k
    induction k with
    | zero => exact ⟨⟨eqToIso (by simp [T])⟩, ⟨eqToIso (by simp [T])⟩, ⟨eqToIso (by simp [T])⟩⟩
    | succ k ih =>
      obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := ih
      rw [show 3 * (k + 1) = 3 + 3 * k by ring, Function.iterate_add_apply]
      exact ⟨⟨shi 1 a ≪≫ shc A (by push_cast; ring)⟩, ⟨shi 1 b ≪≫ shc E (by push_cast; ring)⟩, ⟨shi 1 c ≪≫ shc D (by push_cast; ring)⟩⟩
  have o1 : ∀ k : ℕ, ((Triangle.rotate (C := C))^[k + 1] T).obj₁ = ((Triangle.rotate (C := C))^[k] T).obj₂ := fun k => by rw [Function.iterate_succ_apply']; rfl
  have o2 : ∀ k : ℕ, ((Triangle.rotate (C := C))^[k + 2] T).obj₁ = ((Triangle.rotate (C := C))^[k] T).obj₃ := fun k => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl
  let a : ℕ → ℕ := fun k => Module.finrank ℂ (X ⟶ ((Triangle.rotate (C := C))^[k] T).obj₁)
  let r : ℕ → ℕ := fun k => Module.finrank ℂ (LinearMap.range (Linear.rightComp ℂ X ((Triangle.rotate (C := C))^[k] T).mor₁))
  have hr : ∀ k, a (k + 1) = r k + r (k + 1) := fun k => seq_cov hF X k T H
  refine ⟨r, rk_cov_le hF X _, fun k d hd => ?_⟩
  subst hd
  have a0 : a (3 * (k + 1)) = Module.finrank ℂ (X ⟶ A⟦s + k + 1⟧) := fr_iso (Iso.refl _) ((ob (k + 1)).1.some ≪≫ eqToIso (by push_cast; rw [add_assoc]))
  have a1 : a (3 * k + 1) = Module.finrank ℂ (X ⟶ E⟦s + k⟧) := fr_iso (Iso.refl _) (eqToIso (o1 _) ≪≫ (ob k).2.1.some)
  have a2 : a (3 * k + 2) = Module.finrank ℂ (X ⟶ D⟦s + k⟧) := fr_iso (Iso.refl _) (eqToIso (o2 _) ≪≫ (ob k).2.2.some)
  exact ⟨a1.symm.trans (hr _), a2.symm.trans (hr _), a0.symm.trans (hr (3 * k + 2))⟩

/-- **the dimensions of `Hom^d(-, X)`** in a triangle `A → E → D`, from the degree `s` downwards -/
theorem les_con [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (hF : HomFin C) (X : C) {A E D : C} (t : Tri A E D) (s : ℤ) : ∃ r : ℕ → ℕ, r 0 ≤ Module.finrank ℂ (A ⟶ X⟦s⟧) ∧ ∀ (k : ℕ) (d : ℤ), d = s - k →
    Module.finrank ℂ (E ⟶ X⟦d⟧) = r (3 * k) + r (3 * k + 1) ∧ Module.finrank ℂ (D ⟶ X⟦d⟧) = r (3 * k + 1) + r (3 * k + 2) ∧ Module.finrank ℂ (A ⟶ X⟦d - 1⟧) = r (3 * k + 2) + r (3 * k + 3) := by
  obtain ⟨f, g, h, H⟩ := t.shift (-s)
  let T := Triangle.mk f g h
  have ob : ∀ k : ℕ, Nonempty (((Triangle.rotate (C := C))^[3 * k] T).obj₁ ≅ A⟦-s + k⟧) ∧ Nonempty (((Triangle.rotate (C := C))^[3 * k] T).obj₂ ≅ E⟦-s + k⟧) ∧ Nonempty (((Triangle.rotate (C := C))^[3 * k] T).obj₃ ≅ D⟦-s + k⟧) := by
    intro k
    induction k with
    | zero => exact ⟨⟨eqToIso (by simp [T])⟩, ⟨eqToIso (by simp [T])⟩, ⟨eqToIso (by simp [T])⟩⟩
    | succ k ih =>
      obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := ih
      rw [show 3 * (k + 1) = 3 + 3 * k by ring, Function.iterate_add_apply]
      exact ⟨⟨shi 1 a ≪≫ shc A (by push_cast; ring)⟩, ⟨shi 1 b ≪≫ shc E (by push_cast; ring)⟩, ⟨shi 1 c ≪≫ shc D (by push_cast; ring)⟩⟩
  have o1 : ∀ k : ℕ, ((Triangle.rotate (C := C))^[k + 1] T).obj₁ = ((Triangle.rotate (C := C))^[k] T).obj₂ := fun k => by rw [Function.iterate_succ_apply']; rfl
  have o2 : ∀ k : ℕ, ((Triangle.rotate (C := C))^[k + 2] T).obj₁ = ((Triangle.rotate (C := C))^[k] T).obj₃ := fun k => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl
  have dg : ∀ (G : C) (a b : ℤ), a + b = 0 → Module.finrank ℂ (G⟦a⟧ ⟶ X) = Module.finrank ℂ (G ⟶ X⟦b⟧) := fun G a b hab => by
    rw [(KTWIST.shE'' G X b a 0 (by omega)).finrank_eq]; exact fr_iso (Iso.refl _) (sh0 X).symm
  let a : ℕ → ℕ := fun k => Module.finrank ℂ (((Triangle.rotate (C := C))^[k] T).obj₁ ⟶ X)
  let r : ℕ → ℕ := fun k => Module.finrank ℂ (LinearMap.range (Linear.leftComp ℂ X ((Triangle.rotate (C := C))^[k] T).mor₁))
  have hr : ∀ k, a (k + 1) = r k + r (k + 1) := fun k => seq_con hF X k T H
  refine ⟨r, ?_, fun k d hd => ?_⟩
  · have : Module.Finite ℂ (((Triangle.rotate (C := C))^[0] T).obj₁ ⟶ X) := hF _ _
    exact (Submodule.finrank_le _).trans_eq (dg A (-s) s (by omega))
  subst hd
  have a0 : a (3 * (k + 1)) = Module.finrank ℂ (A ⟶ X⟦s - k - 1⟧) := (fr_iso (ob (k + 1)).1.some (Iso.refl _)).trans (dg _ _ _ (by push_cast; ring))
  have a1 : a (3 * k + 1) = Module.finrank ℂ (E ⟶ X⟦s - k⟧) := (fr_iso (eqToIso (o1 _) ≪≫ (ob k).2.1.some) (Iso.refl _)).trans (dg _ _ _ (by ring))
  have a2 : a (3 * k + 2) = Module.finrank ℂ (D ⟶ X⟦s - k⟧) := (fr_iso (eqToIso (o2 _) ≪≫ (ob k).2.2.some) (Iso.refl _)).trans (dg _ _ _ (by ring))
  exact ⟨a1.symm.trans (hr _), a2.symm.trans (hr _), a0.symm.trans (hr (3 * k + 2))⟩

end Seq

section Count

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w} [Fintype B] {q : B → B → ℕ} {S : B → C} {N : ℤ}

/-- `e` is the class vector of `E` -/
def Vec (S : B → C) (E : C) (e : B → ℤ) : Prop := cls E = ∑ i, e i • cls (S i)

/-- the Euler form on the class vectors -/
def Eul (N : ℤ) (q : B → B → ℕ) (S : B → C) : Prop := ∀ (E G : C) (e g : B → ℤ), Vec S E e → Vec S G g → DICT.chi E G = NONCYC.rf q e g + (N.negOnePow : ℤ) * NONCYC.rf q g e

/-- the Euler form of two objects with maps in the degrees `0, 1, N - 1, N` only -/
theorem chi_four (hN : 3 ≤ N) {E G : C} (h : ∀ r : ℤ, r ≠ 0 → r ≠ 1 → r ≠ N - 1 → r ≠ N → Module.finrank ℂ (E ⟶ G⟦r⟧) = 0) :
    DICT.chi E G = (Module.finrank ℂ (E ⟶ G⟦(0:ℤ)⟧) : ℤ) - Module.finrank ℂ (E ⟶ G⟦(1:ℤ)⟧) - (N.negOnePow : ℤ) * Module.finrank ℂ (E ⟶ G⟦N - 1⟧) + (N.negOnePow : ℤ) * Module.finrank ℂ (E ⟶ G⟦N⟧) := by
  have hs : (Function.support fun m : ℤ => (m.negOnePow : ℤ) * (Module.finrank ℂ (E ⟶ G⟦m⟧) : ℤ)) ⊆ (({0, 1, N - 1, N} : Finset ℤ) : Set ℤ) := by
    intro m hm
    by_contra h'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h'
    refine hm ?_
    show (m.negOnePow : ℤ) * (Module.finrank ℂ (E ⟶ G⟦m⟧) : ℤ) = 0
    rw [h m h'.1 h'.2.1 h'.2.2.1 h'.2.2.2, Nat.cast_zero, mul_zero]
  unfold DICT.chi
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton,
    Int.negOnePow_sub, Int.negOnePow_zero, Int.negOnePow_one]
  push_cast; ring

variable [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (hb : Base N q S) (hE : Eul N q S)

include hb

theorem tab_hrt {E G : C} (hE : Hrt S E) (hG : Hrt S G) {r : ℤ} (h0 : r ≠ 0) (h1 : r ≠ 1) (h2 : r ≠ N - 1) (h3 : r ≠ N) : Module.finrank ℂ (E ⟶ G⟦r⟧) = 0 :=
  (hz_iff hb.fin).2 (K3N.hrt_hz (fun i j => hb.tab i j r h0 h1 h2 h3) hE hG)

theorem low {E G : C} {e g : B → ℤ} (h1 : Hrt S E) (h2 : Hrt S G) (he : Vec S E e) (hg : Vec S G g) : (Module.finrank ℂ (E ⟶ G⟦(0:ℤ)⟧) : ℤ) - Module.finrank ℂ (E ⟶ G⟦(1:ℤ)⟧) = NONCYC.rf q e g := by
  rw [fr_iso (Iso.refl E) (sh0 G)]; exact hb.ringel E G e g h1 h2 he hg

include hE in
/-- the maps of the degrees `N - 1`, `N` in the heart -/
theorem upp {E G : C} {e g : B → ℤ} (h1 : Hrt S E) (h2 : Hrt S G) (he : Vec S E e) (hg : Vec S G g) : (Module.finrank ℂ (E ⟶ G⟦N - 1⟧) : ℤ) - Module.finrank ℂ (E ⟶ G⟦N⟧) = -NONCYC.rf q g e := by
  have a := chi_four hb.hN (fun r r0 r1 r2 r3 => tab_hrt hb h1 h2 r0 r1 r2 r3)
  rw [hE E G e g he hg] at a
  have c := low hb h1 h2 he hg
  rcases (Int.even_or_odd N).imp (Int.negOnePow_even N) (Int.negOnePow_odd N) with h | h <;> rw [h] at a <;> push_cast at a <;> linarith

include hE in
/-- **the count**: an `N`-spherical object `F`, `N ≥ 5`, with parts `P` in the degree `N - 2` and `Q` in the degree 0: the sum of the two class vectors is a root -/
theorem count (hN : 5 ≤ N) {P F Q E : C} (t : Tri P F Q) (hEh : Hrt S E) (eP : P ≅ E⟦N - 2⟧) (hQ : Hrt S Q) (sF : Sph N F) {e g : B → ℤ} (he : Vec S E e) (hg : Vec S Q g) :
    NONCYC.rf q (g + e) (g + e) = 1 := by
  have hF := hb.fin
  have QP : ∀ d d' : ℤ, N - 2 + d = d' → Module.finrank ℂ (Q ⟶ P⟦d⟧) = Module.finrank ℂ (Q ⟶ E⟦d'⟧) := fun d d' h => fr_iso (Iso.refl _) (shi d eP ≪≫ shc E h)
  have PQ : ∀ d d' : ℤ, d' + (N - 2) = d → Module.finrank ℂ (P ⟶ Q⟦d⟧) = Module.finrank ℂ (E ⟶ Q⟦d'⟧) := fun d d' h => by
    rw [(KTWIST.shE'' E Q d' (N - 2) d h).finrank_eq]; exact fr_iso eP (Iso.refl _)
  have PP : ∀ d : ℤ, Module.finrank ℂ (P ⟶ P⟦d⟧) = Module.finrank ℂ (E ⟶ E⟦d⟧) := fun d => by
    rw [(KTWIST.shE'' E E d (N - 2) (N - 2 + d) (by omega)).finrank_eq]; exact fr_iso eP (shi d eP ≪≫ shc E rfl)
  have PP0 : ∀ d : ℤ, d ≠ 0 → d ≠ 1 → d ≠ N - 1 → d ≠ N → Module.finrank ℂ (P ⟶ P⟦d⟧) = 0 := fun d h0 h1 h2 h3 => (PP d).trans (tab_hrt hb hEh hEh h0 h1 h2 h3)
  have PQ0 : ∀ d : ℤ, d < N - 2 → Module.finrank ℂ (P ⟶ Q⟦d⟧) = 0 := fun d h => (PQ d (d - (N - 2)) (by omega)).trans (tab_hrt hb hEh hQ (by omega) (by omega) (by omega) (by omega))
  have QQ0 : ∀ d : ℤ, d ≠ 0 → d ≠ 1 → d ≠ N - 1 → d ≠ N → Module.finrank ℂ (Q ⟶ Q⟦d⟧) = 0 := fun d h0 h1 h2 h3 => tab_hrt hb hQ hQ h0 h1 h2 h3
  have PF0 : ∀ d : ℤ, d < 0 → Module.finrank ℂ (P ⟶ F⟦d⟧) = 0 := fun d hd => by
    obtain ⟨r, r0, h⟩ := les_cov hF P t d
    obtain ⟨a1, a2, -⟩ := h 0 d (by simp)
    rw [PP0 d (by omega) (by omega) (by omega) (by omega)] at r0
    rw [PQ0 d (by omega)] at a2
    simp only [mul_zero, zero_add] at a1 a2; omega
  obtain ⟨r, r0, h⟩ := les_cov hF P t (-1)
  obtain ⟨-, a2, a3⟩ := h 0 (-1) (by simp)
  obtain ⟨b1, b2, b3⟩ := h 1 0 (by simp)
  obtain ⟨c1, c2, c3⟩ := h 2 1 (by simp)
  obtain ⟨d1, d2, -⟩ := h 3 2 (by simp)
  rw [PQ0 _ (by omega)] at a2 b2 c2 d2
  rw [show (-1:ℤ) + 1 = 0 by norm_num] at a3
  rw [show (0:ℤ) + 1 = 1 by norm_num] at b3
  rw [show (1:ℤ) + 1 = 2 by norm_num, PP0 2 (by omega) (by omega) (by omega) (by omega)] at c3
  simp only [mul_zero, zero_add, mul_one] at a2 a3 b1 b2 b3 c1 c2 c3 d1 d2
  norm_num at a2 a3 b1 b2 b3 c1 c2 c3 d1 d2
  have e0 : Module.finrank ℂ (P ⟶ F⟦(0:ℤ)⟧) = Module.finrank ℂ (E ⟶ E⟦(0:ℤ)⟧) := by rw [← PP 0]; omega
  have e1 : Module.finrank ℂ (P ⟶ F⟦(1:ℤ)⟧) = Module.finrank ℂ (E ⟶ E⟦(1:ℤ)⟧) := by rw [← PP 1]; omega
  have e2 : Module.finrank ℂ (P ⟶ F⟦(2:ℤ)⟧) = 0 := by omega
  clear a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 h r0 r
  have QE : ∀ d d' : ℤ, N - 2 + d = d' → d' ≤ 1 → Module.finrank ℂ (Q ⟶ E⟦d'⟧) = 0 := fun d d' hd hd' => by
    rw [← QP d d' hd]
    have z : Module.finrank ℂ (Q ⟶ F⟦d⟧) = 0 := by
      obtain ⟨r, r0, h⟩ := les_con hF F t d
      obtain ⟨a1, a2, a3⟩ := h 0 d (by simp)
      rw [PF0 _ (by omega)] at r0 a3
      rw [sF d, ite_eq_right (by omega)] at a1
      simp only [mul_zero, zero_add] at a1 a2 a3; omega
    obtain ⟨r, r0, h⟩ := les_cov hF Q t (d - 1)
    obtain ⟨-, a2, a3⟩ := h 0 (d - 1) (by simp)
    obtain ⟨b1, -, -⟩ := h 1 d (by simp)
    rw [QQ0 _ (by omega) (by omega) (by omega) (by omega)] at a2
    rw [show d - 1 + 1 = d by ring] at a3
    rw [z] at b1
    simp only [mul_zero, zero_add, mul_one] at a2 a3 b1
    norm_num at b1
    omega
  have l1 := low hb hQ hEh hg he
  rw [QE (2 - N) 0 (by omega) (by omega), QE (3 - N) 1 (by omega) (by omega)] at l1
  have l2 := low hb hQ hQ hg hg
  have l3 := low hb hEh hEh he he
  have l4 := upp hb hE hQ hEh hg he
  rw [← QP 1 (N - 1) (by omega), ← QP 2 N (by omega)] at l4
  obtain ⟨r, r0, h⟩ := les_cov hF Q t 0
  obtain ⟨a1, a2, a3⟩ := h 0 0 (by simp)
  obtain ⟨b1, b2, b3⟩ := h 1 1 (by simp)
  obtain ⟨c1, c2, -⟩ := h 2 2 (by simp)
  rw [QP 0 (N - 2) (by omega), tab_hrt hb hQ hEh (by omega) (by omega) (by omega) (by omega)] at r0
  rw [QQ0 2 (by omega) (by omega) (by omega) (by omega)] at c2
  rw [show (0:ℤ) + 1 = 1 by norm_num] at a3
  rw [show (1:ℤ) + 1 = 2 by norm_num] at b3
  simp only [mul_zero, zero_add, mul_one] at a1 a2 a3 b1 b2 b3 c1 c2
  norm_num at a1 a2 a3 b1 b2 b3 c1 c2
  obtain ⟨r', r0', h'⟩ := les_con hF F t 2
  obtain ⟨a1', a2', a3'⟩ := h' 0 2 (by simp)
  obtain ⟨b1', b2', b3'⟩ := h' 1 1 (by norm_num)
  obtain ⟨c1', c2', c3'⟩ := h' 2 0 (by norm_num)
  rw [e2] at r0'
  rw [sF 2, ite_eq_right (by omega)] at a1'
  rw [show (2:ℤ) - 1 = 1 by norm_num, e1] at a3'
  rw [sF 1, ite_eq_right (by omega)] at b1'
  rw [show (1:ℤ) - 1 = 0 by norm_num, e0] at b3'
  rw [sF 0, ite_eq_left (Or.inl rfl)] at c1'
  rw [PF0 _ (by omega)] at c3'
  simp only [mul_zero, zero_add, mul_one] at a1' a2' a3' b1' b2' b3' c1' c2' c3'
  norm_num at a1' a2' a3' b1' b2' b3' c1' c2' c3'
  rw [NONCYC.rf_add_left, NONCYC.rf_add_right, NONCYC.rf_add_right, ← l1, ← l2, ← l3]
  have l5 : NONCYC.rf q e g = -((Module.finrank ℂ (Q ⟶ P⟦(1:ℤ)⟧) : ℤ) - Module.finrank ℂ (Q ⟶ P⟦(2:ℤ)⟧)) := by rw [l4, neg_neg]
  rw [l5]
  push_cast
  omega

end Count

end TOPN

end

section

namespace TOPN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

open KTWIST (TwGen Aut3 TwTri)

open REACH (hz_src hz_tgt TwObj)

open NONCYC (fr_iso HomFin hz_iff)

universe v u w

section Split

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w} {S : B → C}

/-- a retract of an object with scalar endomorphisms is 0 or the object -/
theorem retract {F M : C} (h1 : ∀ x : F ⟶ F, ∃ c : ℂ, x = c • 𝟙 F) (s : M ⟶ F) (ρ : F ⟶ M) (h : s ≫ ρ = 𝟙 M) : IsZero M ∨ Nonempty (F ≅ M) := by
  obtain ⟨c, hc⟩ := h1 (ρ ≫ s)
  have hρ : ρ = c • ρ := by
    calc ρ = (ρ ≫ s) ≫ ρ := by rw [Category.assoc, h, Category.comp_id]
      _ = c • ρ := by rw [hc, Linear.smul_comp, Category.id_comp]
  by_cases hc0 : c = 0
  · left
    refine (IsZero.iff_id_eq_zero _).2 ?_
    rw [← h, hρ, hc0, zero_smul, comp_zero]
  · right
    have h2 : 𝟙 M = c • 𝟙 M := by
      rw [← h, ← Linear.comp_smul, ← hρ]
    have h3 : c⁻¹ • 𝟙 M = 𝟙 M := by
      conv_lhs => rw [h2, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    exact ⟨⟨ρ, c⁻¹ • s, by rw [Linear.comp_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul], by rw [Linear.smul_comp, h, h3]⟩⟩

variable [IsTriangulated C]

/-- an object with scalar endomorphisms and parts in the degrees `0, ..., n` has all parts in one degree, or parts in the two degrees `0` and `n` only -/
theorem two_deg (hS : SMC S) {n : ℕ} (hn : 2 ≤ n) (h : ∀ r : ℤ, 2 ≤ r → r ≤ n → ∀ i j, HZ (S i) ((S j)⟦r⟧)) {F : C} (h1 : ∀ x : F ⟶ F, ∃ c : ℂ, x = c • 𝟙 F) (h0 : ¬ IsZero F)
    (hF : Wn S (Set.Ico 0 ((n : ℤ) + 1)) F) : (∃ d : ℤ, Wn S {d} F) ∨ ∃ P Q, Tri P F Q ∧ Wn S {(n : ℤ)} P ∧ Wn S {0} Q := by
  obtain ⟨D, Q, t, hD, hQ⟩ := hS.dec 1 hF
  have hD' : Wn S (Set.Ico 1 ((n : ℤ) + 1)) D := Wn.mono (J := Set.Ico 1 ((n : ℤ) + 1)) (fun x (hx : x ∈ Set.Ico 0 ((n : ℤ) + 1) ∩ Set.Ici 1) => ⟨hx.2, hx.1.2⟩) hD
  have hQ' : Wn S {0} Q := Wn.mono (J := {0}) (fun x (hx : x ∈ Set.Ico 0 ((n : ℤ) + 1) ∩ Set.Iio 1) => by have := hx.1.1; have := Set.mem_Iio.1 hx.2; exact Set.mem_singleton_iff.2 (by omega)) hQ
  obtain ⟨P, M, t', hP, hM⟩ := hS.dec (n : ℤ) hD'
  have hP' : Wn S {(n : ℤ)} P := Wn.mono (J := {(n : ℤ)}) (fun x (hx : x ∈ Set.Ico 1 ((n : ℤ) + 1) ∩ Set.Ici (n : ℤ)) => by have := hx.1.2; have := Set.mem_Ici.1 hx.2; exact Set.mem_singleton_iff.2 (by omega)) hP
  have hM' : Wn S (Set.Ico 1 (n : ℤ)) M := Wn.mono (J := Set.Ico 1 (n : ℤ)) (fun x (hx : x ∈ Set.Ico 1 ((n : ℤ) + 1) ∩ Set.Iio (n : ℤ)) => ⟨hx.1.1, hx.2⟩) hM
  obtain ⟨X, ⟨i, p, δ, H⟩, ⟨a, b, δ', H'⟩⟩ := t.assocR t'
  have hδ' : δ' = 0 := hz_win (I := {0}) (J := Set.Ico 2 ((n : ℤ) + 1)) (fun x hx y hy i j => h _ (by have := Set.mem_singleton_iff.1 hx; have := hy.1; omega) (by have := Set.mem_singleton_iff.1 hx; have := hy.2; omega) i j) hQ'
    (Wn.shift (J := Set.Ico 2 ((n : ℤ) + 1)) 1 (fun x (hx : x ∈ Set.Ico 1 (n : ℤ)) => ⟨by have := hx.1; omega, by have := hx.2; omega⟩) hM') δ'
  obtain ⟨π, hπ⟩ : ∃ π : X ⟶ M, a ≫ π = 𝟙 M := by
    have H2 := inv_rot_of_distTriang _ H'
    have hm : Mono a := (Triangle.mor₃_eq_zero_iff_mono₁ _ H').1 hδ'
    have h2 := (Triangle.mor₁_eq_zero_iff_mono₂ _ H2).2 hm
    obtain ⟨π, hπ⟩ := Triangle.yoneda_exact₂ _ H2 (𝟙 M) ((congrArg (· ≫ 𝟙 M) h2).trans zero_comp)
    exact ⟨π, hπ.symm⟩
  have hz : a ≫ δ = 0 := hz_win (I := Set.Ico 1 (n : ℤ)) (J := {(n : ℤ) + 1}) (fun x hx y hy i j => h _ (by have := Set.mem_singleton_iff.1 hy; have := hx.2; omega) (by have := Set.mem_singleton_iff.1 hy; have := hx.1; omega) i j) hM'
    (Wn.shift (J := {(n : ℤ) + 1}) 1 (fun x (hx : x ∈ ({(n : ℤ)} : Set ℤ)) => by have := Set.mem_singleton_iff.1 hx; exact Set.mem_singleton_iff.2 (by omega)) hP') _
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ H a hz
  dsimp at s hs
  rcases retract h1 s (p ≫ π) (by rw [← Category.assoc, ← hs, hπ]) with hM0 | e
  · obtain ⟨e⟩ := (Tri.of H').iso₂₃ hM0
    exact .inr ⟨P, Q, (Tri.of H).iso (Iso.refl _) (Iso.refl _) e.symm, hP', hQ'⟩
  · obtain ⟨e⟩ := e
    obtain ⟨d, -, -, hd⟩ := one_deg hS (n := (n : ℤ)) h h1 h0 (n : ℤ) n 1 (by omega) le_rfl (hM'.iso e)
    exact .inl ⟨d, hd⟩

end Split

section Fin

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

variable {B : Type w} [Fintype B] {q : B → B → ℕ} {S : B → C} {N : ℤ}

/-- the class of a vector -/
def cv (S : B → C) (x : B → ℤ) : K0 C := ∑ i, x i • cls (S i)

omit [Linear ℂ C] [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem cls_sh (d : ℤ) (E : C) : cls (E⟦d⟧) = cls E ∨ cls (E⟦d⟧) = -cls E := by
  have h1 : ∀ E : C, cls (E⟦(1:ℤ)⟧) = -cls E := SIMPLES.add_shift1 NONCYC.cls_add
  have hi : ∀ {E F : C}, (E ≅ F) → cls E = cls F := fun e => SIMPLES.add_iso NONCYC.cls_add e
  have h2 : ∀ (n : ℕ) (E : C), cls (E⟦(n : ℤ)⟧) = cls E ∨ cls (E⟦(n : ℤ)⟧) = -cls E := by
    intro n
    induction n with
    | zero => exact fun E => .inl (hi (sh0 E))
    | succ n ih =>
      intro E
      rw [show cls (E⟦((n + 1 : ℕ) : ℤ)⟧) = -cls (E⟦(n : ℤ)⟧) from (hi (shc E (by push_cast; ring)).symm).trans (h1 _)]
      rcases ih E with h | h <;> rw [h]
      · exact .inr rfl
      · exact .inl (neg_neg _)
  rcases le_total 0 d with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact h2 n E
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    have h3 := h2 n (E⟦d⟧)
    rw [show cls ((E⟦d⟧)⟦(n : ℤ)⟧) = cls E from hi (shc E (by omega : d + (n : ℤ) = 0) ≪≫ sh0 E)] at h3
    rcases h3 with h3 | h3
    · exact .inl h3.symm
    · exact .inr (by rw [h3, neg_neg])

/-- the classes that the spherical objects in the window can have: `±[a] ± [b]` with `a, b ≥ 0`, `a + b` a root; or `[f]` with a root `f` -/
def Cset (q : B → B → ℕ) (S : B → C) : Set (K0 C) := {c | ∃ a b : B → ℤ, 0 ≤ a ∧ 0 ≤ b ∧ NONCYC.rf q (a + b) (a + b) = 1 ∧ (c = cv S a + cv S b ∨ c = cv S a - cv S b ∨ c = cv S b - cv S a ∨ c = -(cv S a + cv S b))} ∪
  {c | ∃ f : B → ℤ, NONCYC.rf q f f = 1 ∧ c = cv S f}

omit [Linear ℂ C] [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem cset_fin (hfin : {x : B → ℤ | NONCYC.rf q x x = 1}.Finite) : (Cset q S).Finite := by
  classical
  refine Set.Finite.union ?_ ((hfin.image (cv S)).subset fun c ⟨f, h1, h2⟩ => ⟨f, h1, h2.symm⟩)
  have h1 : (⋃ x ∈ {x : B → ℤ | NONCYC.rf q x x = 1}, (Set.Icc (0 : B → ℤ) x) ×ˢ (Set.Icc (0 : B → ℤ) x)).Finite := hfin.biUnion fun x _ => (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine (((h1.image fun p => cv S p.1 + cv S p.2).union (h1.image fun p => cv S p.1 - cv S p.2)).union ((h1.image fun p => cv S p.2 - cv S p.1).union (h1.image fun p => -(cv S p.1 + cv S p.2)))).subset ?_
  rintro c ⟨a, b, ha, hb, hab, h⟩
  have hm : (a, b) ∈ ⋃ x ∈ {x : B → ℤ | NONCYC.rf q x x = 1}, (Set.Icc (0 : B → ℤ) x) ×ˢ (Set.Icc (0 : B → ℤ) x) :=
    Set.mem_biUnion (show a + b ∈ {x : B → ℤ | NONCYC.rf q x x = 1} from hab) ⟨⟨ha, le_add_of_nonneg_right hb⟩, ⟨hb, le_add_of_nonneg_left ha⟩⟩
  rcases h with h | h | h | h
  · exact .inl (.inl ⟨_, hm, h.symm⟩)
  · exact .inl (.inr ⟨_, hm, h.symm⟩)
  · exact .inr (.inl ⟨_, hm, h.symm⟩)
  · exact .inr (.inr ⟨_, hm, h.symm⟩)

variable (hb : Base N q S) (hE : Eul N q S) (hN : 4 ≤ N)

include hb hE hN

/-- **the classes of the spherical objects in the big window** -/
theorem cls_mem {F : C} (hF : Wn S (Set.Ico 0 (N - 2 + 1)) F) (sF : Sph N F) : cls F ∈ Cset q S := by
  have hN3 := hb.hN
  have hsc := NONCYC.scalar (sph_facts hN3 sF).1
  have h0 : ¬ IsZero F := fun h => by
    have h1 := (sph_facts hN3 sF).1
    have : Subsingleton (F ⟶ F) := ⟨fun a b => h.eq_of_src a b⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ N - 2 by omega)
  have htab : ∀ r : ℤ, 2 ≤ r → r ≤ n → ∀ i j, HZ (S i) ((S j)⟦r⟧) := fun r h1 h2 i j => hb.tab i j r (by omega) (by omega) (by omega) (by omega)
  rw [hn] at hF
  have one : ∀ d : ℤ, Wn S {d} F → cls F ∈ Cset q S := fun d hd => by
    obtain ⟨E, hE', ⟨e⟩⟩ := wn_sing hd
    obtain ⟨x, hx, cx, -⟩ := NONCYC.exists_vec hE'
    have sE : Sph N E := (sph_shift d).1 (sph_iso e sF)
    have h1 := hb.ringel E E x x hE' hE' cx cx
    rw [(sph_facts hN3 sE).1, (sph_facts hN3 sE).2] at h1
    refine .inl ⟨x, 0, hx, le_rfl, by rw [add_zero]; push_cast at h1; linarith, ?_⟩
    have h2 : cv S (0 : B → ℤ) = 0 := by simp [cv]
    rw [h2, add_zero, SIMPLES.add_iso NONCYC.cls_add e]
    rcases cls_sh d E with h | h <;> rw [h, cx]
    · exact .inl rfl
    · exact .inr (.inr (.inr rfl))
  rcases hN.eq_or_lt with rfl | hN5
  ·
    obtain ⟨f, hf⟩ : ∃ f : B → ℤ, cls F = cv S f := by
      have h1 : ∀ {E : C}, Hrt S E → ∃ f : B → ℤ, cls E = cv S f := fun h => by
        obtain ⟨f, -, h, -⟩ := NONCYC.exists_vec h; exact ⟨f, h⟩
      rcases two_deg hb.smc (by omega) htab hsc h0 hF with ⟨d, hd⟩ | ⟨P, Q, t, hP, hQ⟩
      · obtain ⟨E, hE', ⟨e⟩⟩ := wn_sing hd
        obtain ⟨f, hf⟩ := h1 hE'
        rw [SIMPLES.add_iso NONCYC.cls_add e]
        rcases cls_sh d E with h | h <;> rw [h, hf]
        · exact ⟨f, rfl⟩
        · exact ⟨-f, by simp [cv]⟩
      · obtain ⟨E, hE', ⟨e⟩⟩ := wn_sing hP
        obtain ⟨f, hf⟩ := h1 hE'
        obtain ⟨g, hg⟩ := h1 (hrt_iff.2 hQ)
        obtain ⟨a, b, c, H⟩ := t
        have h3 : cls F = cls P + cls Q := NONCYC.cls_add _ H
        rw [h3, hg, SIMPLES.add_iso NONCYC.cls_add e]
        rcases cls_sh _ E with h | h <;> rw [h, hf]
        · exact ⟨f + g, by simp [cv, add_smul, Finset.sum_add_distrib]⟩
        · exact ⟨-f + g, by simp [cv, add_smul, Finset.sum_add_distrib]⟩
    refine .inr ⟨f, ?_, hf⟩
    have h1 := hE F F f f hf hf
    rw [chi_four (N := 4) (by norm_num) (fun r r0 r1 r2 r3 => (sF r).trans (ite_eq_right (by omega))), sF 0, sF 1, sF (4 - 1), sF 4] at h1
    rw [show ((4:ℤ).negOnePow : ℤ) = 1 from by rw [Int.negOnePow_even 4 (by decide)]; rfl] at h1
    norm_num at h1
    omega
  · rcases two_deg hb.smc (by omega) htab hsc h0 hF with ⟨d, hd⟩ | ⟨P, Q, t, hP, hQ⟩
    · exact one d hd
    · obtain ⟨E, hE', ⟨e⟩⟩ := wn_sing hP
      obtain ⟨f, hf0, hf, -⟩ := NONCYC.exists_vec hE'
      obtain ⟨g, hg0, hg, -⟩ := NONCYC.exists_vec (hrt_iff.2 hQ)
      have key := count hb hE (by omega) t hE' (e ≪≫ eqToIso (by rw [hn])) (hrt_iff.2 hQ) sF hf hg
      refine .inl ⟨g, f, hg0, hf0, key, ?_⟩
      obtain ⟨a, b, c, H⟩ := t
      have h3 : cls F = cls P + cls Q := NONCYC.cls_add _ H
      rw [h3, SIMPLES.add_iso NONCYC.cls_add e, hg]
      rcases cls_sh _ E with h | h <;> rw [h, hf]
      · exact .inl (add_comm _ _)
      · exact .inr (.inl (by rw [neg_add_eq_sub]; rfl))

variable (hfin : {x : B → ℤ | NONCYC.rf q x x = 1}.Finite) (b₀ : Module.Basis B ℤ (K0 C))

include hfin b₀

/-- the classes `Up Z 0` for the simple-minded collections `Z` with spherical members in the interval of a collection in the big window are finitely many -/
theorem fin_itv {Y : B → C} (hY : SMC Y) (hB : Big (N - 2) S Y) : {U : C → Prop | ∃ Z : B → C, SMC Z ∧ (∀ i, Sph N (Z i)) ∧ Itv Y Z ∧ U = Up Z 0}.Finite := by
  have hK : (Cset q S ∪ (fun c => -c) '' Cset q S).Finite := (cset_fin hfin).union ((cset_fin hfin).image _)
  have hf : {c : B → K0 C | ∀ i, c i ∈ Cset q S ∪ (fun c => -c) '' Cset q S}.Finite := by
    have := Set.Finite.pi (ι := B) (fun _ => hK)
    exact this.subset fun c hc i _ => hc i
  have : Nonempty (B → C) := ⟨Y⟩
  have key : ∀ U ∈ {U : C → Prop | ∃ Z : B → C, SMC Z ∧ (∀ i, Sph N (Z i)) ∧ Itv Y Z ∧ U = Up Z 0}, ∃ Z : B → C, SMC Z ∧ (∀ i, Sph N (Z i)) ∧ Itv Y Z ∧ U = Up Z 0 := fun _ h => h
  choose! F h1 h2 h3 h4 using key
  refine Set.Finite.of_injOn (t := {c : B → K0 C | ∀ i, c i ∈ Cset q S ∪ (fun c => -c) '' Cset q S}) (f := fun (U : C → Prop) (i : B) => cls (F U i)) (fun U hU i => ?_) ?_ hf
  · have hw : ∀ {E : C}, Hrt Y E → Wn S (Set.Ico 0 (N - 2 + 1)) E := fun h => ExtCl.bind (fun _ ⟨j, ⟨e⟩⟩ => ExtCl.iso (hB j) e) h
    rcases m5a Y (F U) hY (h1 U hU) (h3 U hU) i with h | ⟨G, hG, ⟨e⟩⟩
    · exact .inl (cls_mem hb hE hN (hw h) (h2 U hU i))
    · refine .inr ⟨cls G, cls_mem hb hE hN (hw hG) ((sph_shift 1).1 (sph_iso e (h2 U hU i))), ?_⟩
      show -cls G = cls (F U i)
      rw [SIMPLES.add_iso NONCYC.cls_add e]
      exact (SIMPLES.add_shift1 NONCYC.cls_add G).symm
  · intro U hU U' hU' he
    obtain ⟨b1, hb1⟩ := m1d b₀ (F U) (h1 U hU)
    rw [h4 U hU, h4 U' hU']
    funext E
    exact propext (m6cls Y (F U) (F U') hY (h1 U hU) (h1 U' hU') (h3 U hU) (h3 U' hU') ⟨b1, hb1⟩ ⟨Equiv.refl B, fun i => (congrFun he i).symm⟩ E)

variable {s : C → Prop} (hs : ∀ a, s (S a)) (hT : ∀ a, ∃ T : C ⥤ C, IsTwist (S a) T ∧ Nonempty (T.obj (S a) ≅ (S a)⟦1 - N⟧))

include hs hT

/-- **G4 (a)**, for each reachable collection -/
theorem g4a {Y : B → C} (hY : Rch S Y) : {U : C → Prop | ∃ Z, HEARTS.FCh (Itv Y) Y Z ∧ U = Up Z 0}.Finite := by
  obtain ⟨Θ, Y0, hΘ, hI, e⟩ := reach hb hs hT hY
  obtain ⟨Ω, hΩ, i1, i2⟩ := hΘ.exists_inv
  have hfin0 := fin_itv hb hE hN hfin b₀ hI.smc hI.big
  have up_iso' : ∀ {X X' : B → C}, (∀ i, Nonempty (X i ≅ X' i)) → ∀ (m : ℤ) (E : C), Up X m E → Up X' m E := fun a m E h => REACH.up_iso a h
  have upm : ∀ {Φ : C ⥤ C}, Aut3 Φ → ∀ {X : B → C} {m : ℤ} {E : C}, Up X m E → Up (fun i => Φ.obj (X i)) m (Φ.obj E) := fun {Φ} ha {X m E} h => by
    obtain ⟨_, ⟨_, _⟩, _, _⟩ := ha; exact REACH.up_map Φ h
  have hΩ1 := hΩ.aut.1
  have hΘ1 := hΘ.aut.1
  have tr : ∀ (Z : B → C) (m : ℤ) (E : C), Up Z m E ↔ Up (fun i => Ω.obj (Z i)) m (Ω.obj E) := fun Z m E =>
    ⟨fun h => upm hΩ.aut h, fun h => ExtCl.iso (up_iso' (fun i => i2 (Z i)) m _ (upm hΘ.aut h)) (i2 E).some.symm⟩
  have eY : ∀ i, Nonempty (Ω.obj (Y i) ≅ Y0 i) := fun i => ⟨Ω.mapIso (e i).some ≪≫ (i1 _).some⟩
  refine (hfin0.image fun (V : C → Prop) E => V (Ω.obj E)).subset ?_
  rintro U ⟨Z, hZ, rfl⟩
  have hR : Rch S Z := by
    clear hfin0
    induction hZ with
    | base _ => exact hY
    | step k _ h _ ih => exact .fwd ih h
  have hG := reach_good hb hs hT hR
  have hItv : Itv Y Z := by cases hZ with | base h => exact h | step _ _ _ h => exact h
  refine ⟨Up (fun i => Ω.obj (Z i)) 0, ⟨_, smc_aut hΩ.aut hG.smc, fun i => aut_sph hΩ.aut (hG.sph i), ⟨fun E hE1 => ?_, fun E hE1 => ?_⟩, rfl⟩, funext fun E => propext (tr Z 0 E).symm⟩
  · have h1 : Up Y 1 (Θ.obj E) := up_iso' (fun i => ⟨(e i).some.symm⟩) 1 _ (upm hΘ.aut hE1)
    exact ExtCl.iso ((tr Z 0 _).1 (hItv.1 _ h1)) (i1 E).some.symm
  · have h1 : Up Z 0 (Θ.obj E) := up_iso' (fun i => i2 (Z i)) 0 _ (upm hΘ.aut hE1)
    exact ExtCl.iso (up_iso' eY 0 _ ((tr Y 0 _).1 (hItv.2 _ h1))) (i1 E).some.symm

/-- **the rigidity and G4** for `N ≥ 4` -/
theorem g4 : HEARTS.Rigid S ∧ HEARTS.G4 S := by
  have hF := hb.fin
  have good := fun {Y : B → C} (h : Rch S Y) => reach_good hb hs hT h
  have rig : ∀ {Y : B → C}, Rch S Y → ∀ k, HZ (Y k) ((Y k)⟦(1:ℤ)⟧) := fun h k => (hz_iff hF).1 (sph_facts hb.hN ((good h).sph k)).2
  refine ⟨fun Y hY => ⟨(good hY).smc, rig hY⟩, fun Y hY => ⟨g4a hb hE hN hfin b₀ hs hT hY, fun U hU hU1 hU0 => ?_⟩⟩
  let P : (B → C) → Prop := fun Z' => Itv Y Z' ∧ ∀ E, U E → Up Z' 0 E
  have mono : ∀ {Z : B → C}, HEARTS.FCh P Y Z → HEARTS.FCh (Itv Y) Y Z := fun h => by
    induction h with
    | base h => exact .base h.1
    | step k _ h h' ih => exact .step k ih h h'.1
  have last : ∀ {Z : B → C}, HEARTS.FCh P Y Z → P Z := fun h => by cases h with | base h => exact h | step _ _ _ h => exact h
  have rch : ∀ {Z : B → C}, HEARTS.FCh P Y Z → Rch S Z := fun h => by
    induction h with
    | base _ => exact hY
    | step k _ h _ ih => exact .fwd ih h
  have hf : {V : C → Prop | ∃ Z, HEARTS.FCh P Y Z ∧ V = Up Z 0}.Finite := (g4a hb hE hN hfin b₀ hs hT hY).subset fun V ⟨Z, hZ, hV⟩ => ⟨Z, mono hZ, hV⟩
  have hne : {V : C → Prop | ∃ Z, HEARTS.FCh P Y Z ∧ V = Up Z 0}.Nonempty := ⟨_, Y, .base ⟨⟨fun E h => Up.mono (by norm_num) h, fun _ h => h⟩, hU0⟩, rfl⟩
  obtain ⟨V, hV⟩ := hf.exists_minimal hne
  obtain ⟨Z, hZ, rfl⟩ := hV.prop
  refine ⟨Z, hZ, fun E => ⟨(last hZ).2 E, fun hE => ?_⟩⟩
  by_contra hUE
  have hR := rch hZ
  have hG := good hR
  have hr := rig hR
  have h10 : ∀ E, Up Z 1 E → U E := fun E h => by
    refine hU1 E ?_
    have h1 : Up Z 0 (E⟦(-1:ℤ)⟧) := (up_shift (-1) (by norm_num)).2 h
    exact (up_shift (-1) (by norm_num)).1 ((last hZ).1.2 _ h1)
  obtain ⟨⟨k, hk⟩, h4⟩ := m3 Z U hG.smc hU h10 (last hZ).2 ⟨E, hE, hUE⟩
  obtain ⟨Z', hZ'⟩ := (m2f Z k hG.smc (hr k)).1 fun j hj => REACH.hz_or hF (hG.le_one j k hj 1)
  have h5 := ((m2f Z k hG.smc (hr k)).2 Z' hZ').2.1
  have h6 := (h4 k hk).2 (hr k) Z' hZ'
  have hP : P Z' := ⟨⟨fun E h => h6 E (hU1 E h), fun E h => (last hZ).1.2 E ((h5 E).1 h).1⟩, h6⟩
  have h7 := hV.le_of_le ⟨Z', .step k hZ hZ' hP, rfl⟩ (fun E h => ((h5 E).1 h).1)
  exact hG.smc.nz k ((IsZero.iff_id_eq_zero _).2 (((h5 (Z k)).1 (h7 (Z k) (up_gen Z k))).2 (𝟙 _)))

end Fin

end TOPN

end

section

namespace TOPN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

open DN HEARTN

open NONCYC (rf)

section Roots

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- the number of the arrows -/
abbrev ar (B : Type) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] : B → B → ℕ := fun i j => Fintype.card (i ⟶ j)

/-- the form over the real numbers -/
noncomputable def qR (x : B → ℝ) : ℝ := ∑ i, x i * x i - ∑ i, ∑ j, (Fintype.card (j ⟶ i) : ℝ) * x i * x j

theorem qR_pos (hB : REDUC.DynR B) (x : B → ℝ) (hx : x ≠ 0) : 0 < qR x := by
  obtain ⟨M, W, _, _, cs, hs, hQ⟩ := hB
  let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm x
  have hv : v ≠ 0 := fun h => hx (funext fun i => by
    have := DFunLike.congr_fun h i
    simpa [v] using this)
  have h1 := F16.Glue.geometricForm_pos cs v hv
  have h2 : F16.CoxeterMatrix.geometricForm M v v = ∑ i, ∑ j, x i * x j * -Real.cos (Real.pi / M i j) := by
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
  have h6 : ∑ i, ∑ j, x i * x j * ((Fintype.card (i ⟶ j)) : ℝ) = ∑ i, ∑ j, x i * x j * ((Fintype.card (j ⟶ i)) : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h7 : F16.CoxeterMatrix.geometricForm M v v = qR x := by
    rw [h2]
    have h8 : ∀ i j, x i * x j * -Real.cos (Real.pi / M i j) = (if i = j then x i * x j else 0) - (x i * x j * ((Fintype.card (j ⟶ i)) : ℝ)) / 2 - (x i * x j * ((Fintype.card (i ⟶ j)) : ℝ)) / 2 := fun i j => by
      rw [h3]; split_ifs <;> ring
    simp only [h8, Finset.sum_sub_distrib, ← Finset.sum_div, h6, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h9 : ∑ i, ∑ j, x i * x j * ((Fintype.card (j ⟶ i)) : ℝ) = ∑ i, ∑ j, ((Fintype.card (j ⟶ i)) : ℝ) * x i * x j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h9]
    unfold qR; ring
  rwa [h7] at h1

theorem qR_smul (c : ℝ) (x : B → ℝ) : qR (c • x) = c ^ 2 * qR x := by
  unfold qR
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- **the integer vectors with the value 1 are finitely many** (the form is positive definite on the real space) -/
theorem roots_fin (hB : REDUC.DynR B) : {x : B → ℤ | rf (ar B) x x = 1}.Finite := by
  have hc : Continuous (qR (B := B)) := by unfold qR; fun_prop
  obtain ⟨c, hc0, hcx⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Metric.sphere (0 : B → ℝ) 1, c ≤ qR x := by
    rcases (Metric.sphere (0 : B → ℝ) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
    · obtain ⟨y, hy, hm⟩ := (isCompact_sphere (0 : B → ℝ) 1).exists_isMinOn h hc.continuousOn
      exact ⟨qR y, qR_pos hB y (fun h0 => by rw [h0] at hy; simp at hy), fun x hx => hm hx⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / c)
  refine (Set.finite_Icc (fun _ : B => -((n : ℤ) + 1)) (fun _ : B => (n : ℤ) + 1)).subset fun x hx => ?_
  let v : B → ℝ := fun i => (x i : ℝ)
  have hv : qR v = 1 := by
    have h : ((rf (ar B) x x : ℤ) : ℝ) = 1 := by rw [show rf (ar B) x x = 1 from hx]; norm_num
    rw [← h]; unfold qR rf; push_cast; rfl
  have h1 : c * ‖v‖ ^ 2 ≤ 1 := by
    rcases eq_or_ne v 0 with h0 | h0
    · rw [h0]; simp
    · have h2 := hcx (‖v‖⁻¹ • v) (by simp [norm_smul, h0])
      rw [qR_smul, hv, mul_one] at h2
      have h3 : 0 < ‖v‖ := norm_pos_iff.2 h0
      calc c * ‖v‖ ^ 2 ≤ (‖v‖⁻¹) ^ 2 * ‖v‖ ^ 2 := by gcongr
        _ = 1 := by field_simp
  have h4 : ‖v‖ ^ 2 ≤ n := by
    have : ‖v‖ ^ 2 ≤ 1 / c := by rw [le_div_iff₀ hc0]; linarith
    linarith
  have h5 : ‖v‖ ≤ n + 1 := by nlinarith [norm_nonneg v, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h6 : ∀ i, |x i| ≤ (n : ℤ) + 1 := fun i => by
    have h := (norm_le_pi_norm v i).trans h5
    rw [Real.norm_eq_abs] at h
    have h' : ((|x i| : ℤ) : ℝ) ≤ (((n : ℤ) + 1 : ℤ) : ℝ) := by push_cast; exact h
    exact Int.cast_le.1 h'
  exact ⟨fun i => (abs_le.1 (h6 i)).1, fun i => (abs_le.1 (h6 i)).2⟩

end Roots

section Conv

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] {B : Type}

theorem fch_conv {P : (B → C) → Prop} {Y Z : B → C} : INTERVAL.FCh P Y Z ↔ HEARTS.FCh P Y Z := by
  constructor <;> intro h
  · induction h with
    | base h => exact .base h
    | step k _ h h' ih => exact .step k ih h h'
  · induction h with
    | base h => exact .base h
    | step k _ h h' ih => exact .step k ih h h'

/-- the two texts of G4 -/
theorem g4_conv {S : B → C} (h : INTERVAL.G4 S) : HEARTS.G4 S := fun Y hY =>
  ⟨(h Y hY).1.subset fun _ ⟨Z, hZ, e⟩ => ⟨Z, fch_conv.2 hZ, e⟩, fun U h1 h2 h3 => by
    obtain ⟨Z, hZ, e⟩ := (h Y hY).2 U h1 h2 h3
    exact ⟨Z, fch_conv.1 hZ, e⟩⟩

end Conv

section Inst

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] {N : ℤ}

/-- the hypotheses `Base` hold for the simple objects of `D_N` -/
theorem base_dqn (hN : 3 ≤ N) (hB : REDUC.DynR B) {S : B → DQN B N} (hS : Simples N B S) : Base N (ar B) S := by
  obtain ⟨-, -, hc, h, -⟩ := unitProof_HEARTN N hN B
  obtain ⟨h2, -, hb, h4, hsm, -⟩ := h (REDUC.dyn_circ hB)
  have hl := REDUC.dyn_noloop hB
  have hl0 := (REDUC.dyn_arrows hB).1
  have h3d := K3N.k3d hN hb hl S hS
  have hr : K3N.K3c N B := K3N.k3c hN hb hc hl
  refine ⟨hN, hb.1, hsm S hS, ?_, ?_, fun x hx => REDUC.k9 hB x hx, fun i j m h0 h1 h2 h3 => K3N.hz_simple hb hS h0 h1 h2 h3 i j, fun i m => ?_, fun i E => h4 i (S i) (hS i) E⟩
  · intro E F e f hE hF he hf
    rw [hr S hS E F hE hF e f he hf]
    unfold SKEL.eul rf ar; rfl
  · unfold NONCYC.K3d
    with_reducible exact h3d
  · rw [hb.2.2 S hS i i m]
    by_cases m0 : m = 0
    · subst m0; simp
    by_cases m1 : m = 1
    · subst m1; rw [ite_eq_right one_ne_zero, ite_eq_left rfl, hl0 i, ite_eq_right (by omega)]
    by_cases m2 : m = N - 1
    · subst m2; rw [ite_eq_right m0, ite_eq_right m1, ite_eq_left rfl, hl0 i, ite_eq_right (by omega)]
    by_cases m3 : m = N
    · subst m3; simp [m0, m1, m2]
    simp [m0, m1, m2, m3]

/-- the Euler form on the class vectors -/
theorem eul_dqn (hN : 3 ≤ N) (hB : REDUC.DynR B) {S : B → DQN B N} (hS : Simples N B S) : Eul N (ar B) S := by
  obtain ⟨-, -, -, h, -⟩ := unitProof_HEARTN N hN B
  obtain ⟨-, -, -, -, -, h1, h2, h3, -⟩ := h (REDUC.dyn_circ hB)
  intro E G e g he hg
  rw [RINGEL.vec_eq (ξ := fun E => DICT.chi E G) (h3 G) he]
  have h4 : ∀ i, DICT.chi (S i) G = ∑ j, g j * DICT.chi (S i) (S j) := fun i => RINGEL.vec_eq (h2 (S i)) hg
  simp only [h4, h1 S hS]
  have h5 : ∑ i, ∑ j, (Fintype.card (j ⟶ i) : ℤ) * g i * e j = ∑ i, ∑ j, (Fintype.card (i ⟶ j) : ℤ) * g j * e i := Finset.sum_comm
  have h6 : ∀ i j : B, g j * ((if i = j then 1 + (N.negOnePow : ℤ) else 0) - (Fintype.card (j ⟶ i) : ℤ) - (N.negOnePow : ℤ) * (Fintype.card (i ⟶ j) : ℤ)) =
      (if i = j then g j * (1 + (N.negOnePow : ℤ)) else 0) - (Fintype.card (j ⟶ i) : ℤ) * g j - (N.negOnePow : ℤ) * ((Fintype.card (i ⟶ j) : ℤ) * g j) := fun i j => by split_ifs <;> ring
  simp only [h6, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_sub, rf, ar, h5]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_one]
  have a1 : ∑ i, g i * e i = ∑ i, e i * g i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  have a2 : ∑ i, e i * (g i * (N.negOnePow : ℤ)) = ∑ i, (N.negOnePow : ℤ) * (g i * e i) := Finset.sum_congr rfl fun i _ => by ring
  have a3 : ∑ i, ∑ j, e i * ((Fintype.card (j ⟶ i) : ℤ) * g j) = ∑ i, ∑ j, (Fintype.card (j ⟶ i) : ℤ) * e i * g j := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have a4 : ∑ i, ∑ j, e i * ((N.negOnePow : ℤ) * ((Fintype.card (i ⟶ j) : ℤ) * g j)) = ∑ i, ∑ j, (N.negOnePow : ℤ) * ((Fintype.card (i ⟶ j) : ℤ) * g j * e i) := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [a2, a3, a4]; ring

/-- `N ≥ 4`: from the simple objects and the twists -/
theorem g4_big (hN : 4 ≤ N) (hB : REDUC.DynR B) (S : B → DQN B N) (hS : Simples N B S) : HEARTS.Rigid S ∧ HEARTS.G4 S := by
  have hN3 : 3 ≤ N := by omega
  obtain ⟨-, -, -, h, -⟩ := unitProof_HEARTN N hN3 B
  obtain ⟨b, -⟩ := ((h (REDUC.dyn_circ hB)).1.2 S hS).2.1
  obtain ⟨t1, -, t2⟩ := (TWISTN.unitProof_TWISTN N hN3 B).2 (REDUC.dyn_circ hB)
  refine g4 (s := fun T => ∃ i, IsSimpleAtN N i T) (base_dqn hN3 hB hS) (eul_dqn hN3 hB hS) hN (roots_fin hB) b (fun a => ⟨a, hS a⟩) fun a => ?_
  obtain ⟨T, hT⟩ := t1 a (S a) (hS a)
  exact ⟨T, hT, (t2 a (S a) T (hS a) hT).1⟩

/-- the sentence for any dg algebra on the Ginzburg quiver -/
def RG (t : Dat B) : Prop := ∀ S : B → VIII10C.DG.D t.h, (∀ i, t.simp i (S i)) → HEARTS.Rigid S ∧ HEARTS.G4 S

theorem g4_three (hB : REDUC.DynR B) : RG (B := B) ⟨degN 3, dGN B 3, gamN B 3⟩ := by
  rw [dat3]
  intro S hS
  have n := REDUC.nodes_all hB
  exact ⟨fun Y hY => ⟨(n.g2a S hS Y hY).1.1, fun k => (NONCYC.hz_iff n.k3b.1).1 (by have := (n.g2a S hS Y hY).1.2.1 k 1; rw [this]; norm_num)⟩, g4_conv (REDUC.g4_gen hB n.k2 n.k3b n.g2a n.g3a S hS)⟩

end Inst

theorem unitProof_TOPN : UNIT_TOPN := by
  intro N hN B _ _ _ _ hB
  obtain ⟨-, -, -, h, -⟩ := unitProof_HEARTN N hN B
  have h2 := (h (REDUC.dyn_circ hB)).1
  have key : ∀ S : B → DQN B N, Simples N B S → (HEARTS.Rigid S ∧ HEARTS.G4 S ∧ HEARTS.G5a S ∧ HEARTS.G5b S ∧ HEARTS.G5c S) ∧ ConnectedSpace (StabN B N) ∧ SimplyConnectedSpace (StabN B N) := fun S hS => by
    obtain ⟨b, -⟩ := (h2.2 S hS).2.1
    obtain ⟨r, g⟩ : HEARTS.Rigid S ∧ HEARTS.G4 S := by
      rcases hN.eq_or_lt with rfl | hN4
      · exact g4_three hB S hS
      · exact g4_big (by omega) hB S hS
    obtain ⟨a1, a2, a3, a4, a5⟩ := NALL.stab_of b S r g
    exact ⟨⟨r, g, a1, a2, a3⟩, a4, a5⟩
  obtain ⟨S, hS⟩ := h2.1
  exact ⟨h2.1, fun S hS => (key S hS).1, (key S hS).2⟩

end TOPN

end
