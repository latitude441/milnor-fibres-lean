/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.IsCoord
public import Library.MilnorTools.PosAgreeOf

@[expose] public section

/-!
# The charts of the reachable collections

HAND PROOF. The upper half of a collection is the smallest class of objects that contains its objects and their positive shifts and is closed under extensions. The structure of hypotheses on the start `S` has the numbered facts that the proof uses.
1. `IsoP`. Two collections that are isomorphic up to the labels have the same upper halves and the same matrices up to the labels. A collection has no isomorphism to itself that changes the labels. Tilts can be copied along an isomorphism.
2. `RT` is the relation of the forward tilts. A forward tilt makes the upper half strictly smaller (`fwd_lt`). Between two shifts of `S` there is a finite number of classes, so there is no infinite chain of forward tilts there (`pn_wf`).
3. `coef_tilt`, `chain_pos`. The classes of a tilt change by the tilt formula. A chain from a collection `Y` that stays above a class `U`, with `U` between the upper half of `Y` and its shift, is positive, because the class of an object of the heart has coefficients `≥ 0` (`hrt_nonneg`).
4. `bounded`. Let `b` and `c` be two forward tilts of one collection `a`. Let `U` be the intersection of the upper halves of `b` and of `c`. It is closed under extensions and contains the shifted upper half of `a`. The hypothesis `g4` gives a chain from `b` and a chain from `c`, each to a collection with the upper half `U`. The two ends are isomorphic. By step 3 both chains from `a` are positive, and `PosAgree` gives the same coordinate change.
5. `g6_gen`. So the hypotheses of the theorem `confluence` hold, and each reachable collection has one chart.
6. `inp_dq`, `skel_of`. For the category of a quiver the hypotheses hold, and the result is written in the notation of its use.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace CONF

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD

open CLCHART (TropAtlas mutM mutT)

universe v u

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type} [DecidableEq B]

section

variable [Linear ℂ C]

/-- a chain of forward tilts from `Y` such that the class `U` is contained in `Up Z' 0` for each collection `Z'` of the chain (G4 (b), G5 (a)) -/
inductive FwdIn (U : C → Prop) (Y : B → C) : (B → C) → Prop
  | refl : (∀ E, U E → Up Y 0 E) → FwdIn U Y Y
  | step {Z Z' : B → C} {k : B} : FwdIn U Y Z → Fwd Z k Z' → (∀ E, U E → Up Z' 0 E) → FwdIn U Y Z'

/-- the matrix `vM` with real entries -/
noncomputable def vR (Y : B → C) : Matrix B B ℝ := fun i j => (vM Y i j : ℝ)

variable (S : B → C)

/-- NODE G3 (a), with the correction P3 (hypothesis `Rch S Y`): the classes and the matrix after a forward tilt -/
def NG3 : Prop := ∀ (Y Y' : B → C) (k : B), Rch S Y → Fwd Y k Y' →
  cls (Y' k) = -cls (Y k) ∧ (∀ j, j ≠ k → cls (Y' j) = cls (Y j) + max 0 (vM Y k j) • cls (Y k)) ∧ vR Y' = mutM (vR Y) k

/-- NODE G4 (b): each extension class between `Up Y 1` and `Up Y 0` is reached from `Y` by forward tilts with `U ⊆ Up Z' 0` at each step -/
def NG4 : Prop := ∀ Y, Rch S Y → ∀ U : C → Prop, IsExtCl U → (∀ E, Up Y 1 E → U E) → (∀ E, U E → Up Y 0 E) → ∃ Z, FwdIn U Y Z ∧ ∀ E, U E ↔ Up Z 0 E

/-- NODE G5 (c): between two shifts of `S` there are finitely many classes of reachable collections -/
def NG5 : Prop := ∀ N : ℕ, {U : C → Prop | ∃ Y, Rch S Y ∧ (∀ E, Up S N E → Up Y 0 E) ∧ (∀ E, Up Y 0 E → Up S (-N) E) ∧ U = Up Y 0}.Finite

/-- the rules (a), (b), (c) of G6 for a family `q_Y : A.X → B → ℝ` on the collections `Y` with `Rch S Y` -/
def IsQ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀) (q : (Y : B → C) → Rch S Y → A.X → B → ℝ) : Prop :=
  (∀ h x i, q S h x i = x.1 s₀ (e₀ i)) ∧
  (∀ Y Y' k (h : Rch S Y) (h' : Rch S Y'), Fwd Y k Y' → ∀ x, q Y' h' x = mutT (vR Y) k (q Y h x)) ∧
  ∀ Y Y' (π : B ≃ B) (h : Rch S Y) (h' : Rch S Y'), (∀ i, Nonempty (Y i ≅ Y' (π i))) → ∀ x i, q Y h x i = q Y' h' x (π i)

/-- **G6** for a collection `S` and an exchange graph `A` that has the matrix of `S` at the vertex `s₀`: there is exactly one family `q` with (a), (b), (c), and each `q_Y` is a chart of `A` with the matrix `vM Y` -/
def G6At (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀) : Prop :=
  (∃! q : (Y : B → C) → Rch S Y → A.X → B → ℝ, IsQ S A s₀ e₀ q) ∧
  ∀ q, IsQ S A s₀ e₀ q → ∀ Y (h : Rch S Y), ∃ (s : A.V) (o : B ≃ A.I s), (∀ x i, q Y h x i = x.1 s (o i)) ∧ ∀ i j, (vM Y i j : ℝ) = A.v s (o i) (o j)

end

end Gen

section DQ

open VIII10C VIII10C.DG

variable (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- **NODE G6** of the plan for `DQ B`: for each family `S` of simple objects and each exchange graph `A` with a vertex `s₀` and a labelling `e₀` that has the matrix of the quiver -/
def G6 : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = quivM B i j) → G6At S A s₀ e₀

end DQ

end CONF

section

namespace CONF

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD

universe v u

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type}

/-- `X i ≅ Y (π i)` for all `i` -/
def IsoP (X : B → C) (π : B ≃ B) (Y : B → C) : Prop := ∀ i, Nonempty (X i ≅ Y (π i))

theorem IsoP.refl (X : B → C) : IsoP X (Equiv.refl B) X := fun _ => ⟨Iso.refl _⟩

theorem IsoP.symm {X Y : B → C} {π : B ≃ B} (h : IsoP X π Y) : IsoP Y π.symm X := fun i => by
  obtain ⟨e⟩ := h (π.symm i)
  rw [π.apply_symm_apply] at e
  exact ⟨e.symm⟩

theorem IsoP.trans {X Y Z : B → C} {π ρ : B ≃ B} (h : IsoP X π Y) (h' : IsoP Y ρ Z) : IsoP X (π.trans ρ) Z := fun i => by
  obtain ⟨e⟩ := h i
  obtain ⟨e'⟩ := h' (π i)
  exact ⟨e ≪≫ e'⟩

theorem IsoP.up {X Y : B → C} {π : B ≃ B} (h : IsoP X π Y) {m : ℤ} {E : C} (hE : Up X m E) : Up Y m E :=
  ExtCl.bind (fun F ⟨i, n, hn, ⟨e⟩⟩ => by
    obtain ⟨e'⟩ := h i
    exact .base ⟨π i, n, hn, ⟨e ≪≫ shi n e'⟩⟩) hE

/-- the class in `K_0` is additive on the distinguished triangles -/
theorem clsTri {A E D : C} (t : Tri A E D) : cls E = cls A + cls D := by
  obtain ⟨f, g, h, H⟩ := t
  have h0 : FreeAbelianGroup.of E - FreeAbelianGroup.of A - FreeAbelianGroup.of D ∈ SMCD.Rel C := AddSubgroup.subset_closure ⟨_, H, rfl⟩
  have h1 := (QuotientAddGroup.eq_zero_iff _).2 h0
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h1
  exact h1

theorem clsZero {E : C} (h : IsZero E) : (cls E : K0 C) = 0 := left_eq_add.1 (clsTri (tri_zero_left (A := E) (Iso.refl E) h))

/-- isomorphic objects have the same class in `K_0` -/
theorem clsIso {E F : C} (e : E ≅ F) : (cls E : K0 C) = cls F := by
  rw [clsTri (tri_zero_left e.symm (isZero_zero C)), clsZero (isZero_zero C), zero_add]

/-- a class in the heart of `X` has coefficients `≥ 0` in the basis of the classes of `X` -/
theorem hrt_nonneg {X : B → C} (b : Module.Basis B ℤ (K0 C)) (hb : ∀ i, b i = cls (X i)) {E : C} (hE : Hrt X E) (j : B) : 0 ≤ b.repr (cls E) j := by
  classical
  refine ExtCl.ind (R := fun E => 0 ≤ b.repr (cls E) j) ?_ ?_ ?_ hE
  · intro E h
    rw [clsZero h]; simp
  · rintro E ⟨i, ⟨e⟩⟩
    rw [clsIso e, ← hb i, b.repr_self, Finsupp.single_apply]; split_ifs <;> simp
  · intro A E D t h1 h2
    rw [clsTri t, map_add, Finsupp.add_apply]; exact add_nonneg h1 h2

/-- step 2 of G6: two collections that generate are bounded by each other -/
theorem up_bound [Finite B] {X Y : B → C} (hX : ∀ E, ∃ m, Up X m E) : ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∀ E, Up Y 0 E → Up X (-(m:ℤ)) E := by
  choose f hf using fun i => hX (Y i)
  obtain ⟨n, hn⟩ := (Set.finite_range fun i => (f i).natAbs).bddAbove
  refine ⟨n, fun m hm E hE => (isExtCl_up X _).up_le (fun i k hk => ?_) hE⟩
  have h1 : (f i).natAbs ≤ n := hn ⟨i, rfl⟩
  exact Up.mono (a := f i + k) (by omega) ((up_shift k rfl).2 (hf i))

theorem up_bound' [Finite B] {X Y : B → C} (hX : ∀ E, ∃ m, Up X m E) : ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∀ E, Up Y (m:ℤ) E → Up X 0 E := by
  obtain ⟨n, hn⟩ := up_bound (Y := Y) hX
  refine ⟨n, fun m hm E hE => ?_⟩
  have h1 : Up Y 0 (E⟦(-(m:ℤ))⟧) := (up_shift (a := (m:ℤ)) (-(m:ℤ)) (by ring)).2 hE
  exact (up_shift (a := 0) (-(m:ℤ)) (by ring)).1 (hn m hm _ h1)

variable [Linear ℂ C]

theorem fr_iso {E F E' F' : C} (e : E ≅ E') (f : F ≅ F') : Module.finrank ℂ (E ⟶ F) = Module.finrank ℂ (E' ⟶ F') := (Linear.homCongr ℂ e f).finrank_eq

theorem IsoP.vM {X Y : B → C} {π : B ≃ B} (h : IsoP X π Y) (i j : B) : SMCD.vM X i j = SMCD.vM Y (π i) (π j) := by
  obtain ⟨e⟩ := h i
  obtain ⟨f⟩ := h j
  unfold SMCD.vM
  rw [fr_iso f (shi 1 e), fr_iso e (shi 1 f)]

/-- the line that step 5 of the plan does not have: a simple-minded collection has no relabelling up to isomorphism -/
theorem IsoP.eq_refl {X : B → C} (hX : SMC X) {π : B ≃ B} (h : IsoP X π X) : π = Equiv.refl B := by
  ext i
  by_contra hne
  obtain ⟨e⟩ := h i
  refine hX.nz i ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← e.hom_inv_id, hX.orth i (π i) (fun h => hne h.symm) e.hom, zero_comp]

/-- a tilt can be copied along an isomorphism -/
theorem IsoP.fwd {X X' Y : B → C} {π : B ≃ B} {k : B} (h : IsoP X π X') (hf : Fwd X k Y) : Fwd X' (π k) (fun j => Y (π.symm j)) := by
  obtain ⟨ek⟩ := h k
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨e⟩ := hf.1
    simp only [Equiv.symm_apply_apply]
    exact ⟨e ≪≫ shi 1 ek⟩
  · obtain ⟨i, rfl⟩ := π.surjective j
    obtain ⟨ei⟩ := h i
    let ey : Y (π.symm (π i)) ≅ Y i := eqToIso (by rw [π.symm_apply_apply])
    rcases hf.2 i (fun h => hj (h ▸ rfl)) with ⟨h0, ⟨e⟩⟩ | ⟨h1, a, b, c, hc, H⟩
    · exact .inl ⟨HZ.iso h0 ei.symm (shi 1 ek.symm), ⟨ey ≪≫ e ≪≫ ei⟩⟩
    · refine .inr ⟨by rw [← fr_iso ei (shi 1 ek), h1], _, _, ei.symm.hom ≫ c ≫ ek.symm.inv⟦(1:ℤ)⟧', fun h0 => hc ?_, tri_isoT H ek.symm ey ei.symm⟩
      have := congrArg (fun f => ei.hom ≫ f ≫ ek.inv⟦(1:ℤ)⟧') h0
      simpa [← Functor.map_comp] using this

end Gen

end CONF

end

section

namespace CONF

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD

open CLCHART (TropAtlas mutM mutT)

open TROPCONF

universe v u

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type} [DecidableEq B] {S : B → C}

/-- what the proof of G6 uses of the nodes G2 (a), M2, G3 (a), G4 (b), G5 (c) for the collections with `Rch S Y` -/
structure Inp (S : B → C) : Prop where
  smc : ∀ Y, Rch S Y → SMC Y
  up : ∀ Y Y' k, Rch S Y → Fwd Y k Y' → ∀ E, Up Y' 0 E ↔ Up Y 0 E ∧ ∀ f : E ⟶ Y k, f = 0
  bw : ∀ Y Y' k, Rch S Y → Bwd Y k Y' → Fwd Y' k Y
  g3 : NG3 S
  g4 : NG4 S
  g5 : NG5 S

variable (hS : Inp S)

/-- the reachable collections with the forward tilts, the isomorphisms up to labels, and the matrices `vM` -/
noncomputable def RT : Tilts B {Y : B → C // Rch S Y} where
  v a := vR a.1
  fw a k b := Fwd a.1 k b.1
  iso a π b := IsoP a.1 π b.1
  refl a := IsoP.refl _
  symm h := h.symm
  trans h h' := h.trans h'
  rigid {a π} h := h.eq_refl (hS.smc _ a.2)
  v_iso h i j := by simp only [vR, h.vM i j]
  v_fw {a k b} h := (hS.g3 _ _ _ a.2 h).2.2
  copy {a π b k c} h hf := ⟨⟨fun j => c.1 (π.symm j), .fwd b.2 (h.fwd hf)⟩, h.fwd hf, fun i => ⟨eqToIso (congrArg c.1 (π.symm_apply_apply i).symm)⟩⟩

/-- the start -/
def S0 (S : B → C) : {Y : B → C // Rch S Y} := ⟨S, .base fun _ => ⟨Iso.refl _⟩⟩

theorem zig_all : ∀ a, (RT hS).Zig (S0 S) a := by
  rintro ⟨Y, hY⟩
  induction hY with
  | base hX => exact .iso (π := Equiv.refl B) .base (fun i => (hX i).map Iso.symm)
  | fwd hX hf ih => exact .fwd ih hf
  | bwd hX hf ih => exact .bwd ih (hS.bw _ _ _ hX hf)

/-- the collections whose class is between two shifts of `S` -/
def Pn (S : B → C) (n : ℕ) : Set {Y : B → C // Rch S Y} := {a | (∀ E, Up S n E → Up a.1 0 E) ∧ ∀ E, Up a.1 0 E → Up S (-(n:ℤ)) E}

include hS

theorem fwd_lt {Y Y' : B → C} {k : B} (hY : Rch S Y) (hf : Fwd Y k Y') : (∀ E, Up Y' 0 E → Up Y 0 E) ∧ ¬ Up Y' 0 (Y k) := by
  refine ⟨fun E hE => ((hS.up _ _ _ hY hf E).1 hE).1, fun h => (hS.smc _ hY).nz k ?_⟩
  exact (IsZero.iff_id_eq_zero _).2 (((hS.up _ _ _ hY hf _).1 h).2 _)

/-- step 2: no infinite chain of forward tilts between two shifts of `S` -/
theorem pn_wf (n : ℕ) : WellFounded fun b a : {Y : B → C // Rch S Y} => a ∈ Pn S n ∧ b ∈ Pn S n ∧ ∃ k, (RT hS).fw a k b := by
  let F := {U : C → Prop | ∃ Y, Rch S Y ∧ (∀ E, Up S n E → Up Y 0 E) ∧ (∀ E, Up Y 0 E → Up S (-(n:ℤ)) E) ∧ U = Up Y 0}
  have hF : F.Finite := hS.g5 n
  refine Subrelation.wf (r := InvImage (· < ·) fun a : {Y : B → C // Rch S Y} => {U ∈ F | ∀ E, U E → Up a.1 0 E}.ncard) ?_ (InvImage.wf _ wellFounded_lt)
  rintro b a ⟨ha, hb, k, hf⟩
  obtain ⟨h1, h2⟩ := fwd_lt hS a.2 hf
  refine Set.ncard_lt_ncard ⟨fun U hU => ⟨hU.1, fun E hE => h1 E (hU.2 E hE)⟩, fun h => h2 ?_⟩ (hF.subset fun U hU => hU.1)
  exact (h ⟨⟨a.1, a.2, ha.1, ha.2, rfl⟩, fun E hE => hE⟩).2 _ (up_gen a.1 k)

omit hS in
/-- the coefficients of the classes of `Z` in a basis of `K_0` -/
noncomputable def coef (b : Module.Basis B ℤ (K0 C)) (Z : B → C) : Matrix B B ℝ := fun i j => (b.repr (cls (Z i)) j : ℝ)

omit hS in
theorem coef_self {b : Module.Basis B ℤ (K0 C)} {Y : B → C} (hb : ∀ i, b i = cls (Y i)) : coef b Y = 1 := by
  ext i j
  rw [coef, ← hb i, b.repr_self, Finsupp.single_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem coef_tilt (b : Module.Basis B ℤ (K0 C)) {Z Z' : B → C} {k : B} (hZ : Rch S Z) (hf : Fwd Z k Z') : coef b Z' = tiltC (vR Z) k (coef b Z) := by
  obtain ⟨h1, h2, -⟩ := hS.g3 _ _ _ hZ hf
  ext i j
  unfold tiltC
  split_ifs with hi
  · subst hi
    simp [coef, h1]
  · simp [coef, h2 i hi, vR]

/-- steps 3 and 4: a chain of G4 (b) from a tilt `Y'` of `Y`, with `Up Y 1 ⊆ U`, stays in `P_n` and is a positive chain from `Y` -/
theorem chain_pos (h5 : M5c C B) {n : ℕ} {a a' : {Y : B → C // Rch S Y}} {k : B} (ha : a ∈ Pn S n) (ha' : a' ∈ Pn S n) (hf : Fwd a.1 k a'.1) {b : Module.Basis B ℤ (K0 C)}
    (hb : ∀ i, b i = cls (a.1 i)) {U : C → Prop} (h1 : ∀ E, Up a.1 1 E → U E) (hn : ∀ E, Up S n E → U E) {Z : B → C} (hc : FwdIn U a'.1 Z) :
    ∃ (hZ : Rch S Z) (φ : (B → ℝ) → (B → ℝ)), (RT hS).Ch (Pn S n) a' ⟨Z, hZ⟩ φ ∧ PosCh (vR a.1) (vR Z) (φ ∘ mutT (vR a.1) k) (coef b Z) ∧ (∀ E, Up Z 0 E → Up a.1 0 E) ∧ ∀ E, U E → Up Z 0 E := by
  induction hc with
  | refl hU =>
    refine ⟨a'.2, id, .refl ha', ?_, (fwd_lt hS a.2 hf).1, hU⟩
    rw [(hS.g3 _ _ _ a.2 hf).2.2, coef_tilt hS b a.2 hf, coef_self hb]
    exact PosCh.step k .base fun j => by rw [Matrix.one_apply]; split_ifs <;> simp
  | @step Z Z' l hc hfl hU' ih =>
    obtain ⟨hZ, φ, c1, c2, c3, c4⟩ := ih
    have hle : ∀ E, Up Z' 0 E → Up a.1 0 E := fun E hE => c3 E ((fwd_lt hS hZ hfl).1 E hE)
    refine ⟨.fwd hZ hfl, _, .step c1 (show (RT hS).fw ⟨Z, hZ⟩ l ⟨Z', .fwd hZ hfl⟩ from hfl) ⟨fun E hE => hU' E (hn E hE), fun E hE => ha.2 E (hle E hE)⟩, ?_, hle, hU'⟩
    rw [(hS.g3 _ _ _ hZ hfl).2.2, coef_tilt hS b hZ hfl]
    refine PosCh.step l c2 fun j => ?_
    have hH : Hrt a.1 (Z l) := h5 _ _ _ (hS.smc _ a.2) (hS.smc _ hZ) ⟨fun E hE => c4 E (h1 E hE), c3⟩ l hfl ⟨fun E hE => hU' E (h1 E hE), hle⟩
    exact Int.cast_nonneg (hrt_nonneg b hb hH j)

omit hS in
theorem up1_le {X Y : B → C} (h : ∀ E, Up X 0 E → Up Y 0 E) (E : C) (hE : Up X 1 E) : Up Y 1 E :=
  (up_shift (a := 1) (b := 0) (-1) (by ring)).1 (h _ ((up_shift (a := 1) (b := 0) (-1) (by ring)).2 hE))

variable [IsTriangulated C] [Fintype B]

theorem up1_fwd {Y Y' : B → C} {k : B} (hY : Rch S Y) (hf : Fwd Y k Y') (E : C) (hE : Up Y 1 E) : Up Y' 0 E :=
  (hS.up _ _ _ hY hf E).2 ⟨Up.mono (by norm_num) hE, (hS.smc _ hY).hzUL le_rfl hE (lo_gen Y k)⟩

/-- step 1: the matrix of each reachable collection is the matrix of a seed of `A` -/
theorem seed_ex {A : TropAtlas} {q₀ : A.X → B → ℝ} (h0 : IsSeed A (vR S) q₀) (a : {Y : B → C // Rch S Y}) : ∃ q, IsSeed A (vR a.1) q := by
  have := zig_all hS a
  induction this with
  | base => exact ⟨_, h0⟩
  | fwd h hf ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨_, by rw [show vR _ = _ from (RT hS).v_fw hf]; exact seed_mut hq _⟩
  | bwd h hf ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨_, by rw [show vR _ = _ from v_back hf]; exact seed_mut hq _⟩
  | @iso a π b h hi ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨fun x i => q x (π.symm i), ?_⟩
    rw [show vR b.1 = _ from funext fun i => funext fun j => (RT hS).v_iso ((RT hS).symm hi) i j]
    exact seed_perm hq π.symm

/-- steps 2, 3, 4: the hypothesis of the abstract confluence theorem -/
theorem bounded (h1d : M1d C B) (h1e : M1e C B) (h5 : M5c C B) (bs : Module.Basis B ℤ (K0 C)) {A : TropAtlas} (hA : PosAgree B A) {q₀ : A.X → B → ℝ} (h0 : IsSeed A (vR S) q₀) :
    (RT hS).Bounded (S0 S) (Pn S) where
  mono := fun m n hmn a ha => ⟨fun E hE => ha.1 E (Up.mono (by exact_mod_cast hmn) hE), fun E hE => Up.mono (by simpa using hmn) (ha.2 E hE)⟩
  cover := fun a _ => by
    obtain ⟨n₁, h1⟩ := up_bound (Y := a.1) (hS.smc _ (S0 S).2).gen
    obtain ⟨n₂, h2⟩ := up_bound' (Y := S) (hS.smc _ a.2).gen
    exact ⟨max n₁ n₂, h2 _ (le_max_right _ _), h1 _ (le_max_left _ _)⟩
  iso_mem := fun {n a π b} hi ha => ⟨fun E hE => IsoP.up hi (ha.1 E hE), fun E hE => ha.2 E (IsoP.up (IsoP.symm hi) hE)⟩
  wf := pn_wf hS
  loc := fun {n a k b l c} ha hb hc hab hac => by
    let U : C → Prop := fun E => Up b.1 0 E ∧ Up c.1 0 E
    have hU : IsExtCl U := .of (fun E h => ⟨.zero h, .zero h⟩) fun A E D t h h' => ⟨(isExtCl_up _ _).tri t h.1 h'.1, (isExtCl_up _ _).tri t h.2 h'.2⟩
    have hU1 : ∀ E, Up a.1 1 E → U E := fun E hE => ⟨up1_fwd hS a.2 hab E hE, up1_fwd hS a.2 hac E hE⟩
    have hUn : ∀ E, Up S n E → U E := fun E hE => ⟨hb.1 E hE, hc.1 E hE⟩
    obtain ⟨z₁, c₁, e₁⟩ := hS.g4 b.1 b.2 U hU (fun E hE => hU1 E (up1_le (fwd_lt hS a.2 hab).1 E hE)) fun E hE => hE.1
    obtain ⟨z₂, c₂, e₂⟩ := hS.g4 c.1 c.2 U hU (fun E hE => hU1 E (up1_le (fwd_lt hS a.2 hac).1 E hE)) fun E hE => hE.2
    obtain ⟨bb, hbb⟩ := h1d bs a.1 (hS.smc _ a.2)
    obtain ⟨r₁, φ₁, p₁, s₁, -⟩ := chain_pos hS h5 ha hb hab hbb hU1 hUn c₁
    obtain ⟨r₂, φ₂, p₂, s₂, -⟩ := chain_pos hS h5 ha hc hac hbb hU1 hUn c₂
    obtain ⟨π, hπ⟩ := h1e z₁ z₂ (hS.smc _ r₁) (hS.smc _ r₂) fun E => (e₁ E).symm.trans (e₂ E)
    obtain ⟨q, hq⟩ := seed_ex hS h0 a
    refine ⟨⟨z₁, r₁⟩, ⟨z₂, r₂⟩, φ₁, φ₂, π, p₁, p₂, hπ, hA _ q hq _ _ _ _ _ _ s₁ s₂ π (fun i j => ?_) fun i j => ?_⟩
    · obtain ⟨e⟩ := hπ i
      rw [coef, coef, clsIso e]
    · exact (RT hS).v_iso (a := ⟨z₁, r₁⟩) (b := ⟨z₂, r₂⟩) hπ i j

/-- **G6 in a general category**, from the nodes below it -/
theorem g6_gen (h1d : M1d C B) (h1e : M1e C B) (h5 : M5c C B) (bs : Module.Basis B ℤ (K0 C)) {A : TropAtlas} (hA : PosAgree B A) (s₀ : A.V) (e₀ : B ≃ A.I s₀)
    (h0 : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = vM S i j) : G6At S A s₀ e₀ := by
  have hs : IsSeed A (vR S) fun x i => x.1 s₀ (e₀ i) := ⟨s₀, e₀, fun _ _ => rfl, fun i j => (h0 i j).symm⟩
  obtain ⟨⟨q, hq, hu⟩, hse⟩ := confluence _ (RT hS) (S0 S) (Pn S) (bounded hS h1d h1e h5 bs hA hs) A _ hs
  have key : ∀ r : (Y : B → C) → Rch S Y → A.X → B → ℝ, IsQ S A s₀ e₀ r → (RT hS).IsQ (S0 S) (fun x i => x.1 s₀ (e₀ i)) fun a => r a.1.1 a.1.2 := fun r hr =>
    ⟨funext fun x => funext fun i => hr.1 _ x i, fun a b k hf x => hr.2.1 _ _ k a.1.2 b.1.2 hf x, fun a b π hi x i => hr.2.2 _ _ π a.1.2 b.1.2 hi x i⟩
  refine ⟨⟨fun Y h => q ⟨⟨Y, h⟩, zig_all hS _⟩, ⟨fun h x i => congrFun (congrFun hq.1 x) i, fun Y Y' k h h' hf x => hq.2.1 ⟨⟨Y, h⟩, zig_all hS _⟩ ⟨⟨Y', h'⟩, zig_all hS _⟩ k hf x,
    fun Y Y' π h h' hi x i => hq.2.2 ⟨⟨Y, h⟩, zig_all hS _⟩ ⟨⟨Y', h'⟩, zig_all hS _⟩ π hi x i⟩, fun r hr => ?_⟩, fun r hr Y h => hse _ (key r hr) ⟨⟨Y, h⟩, zig_all hS _⟩⟩
  funext Y h
  exact congrFun (hu _ (key r hr)) ⟨⟨Y, h⟩, zig_all hS _⟩

end Gen

end CONF

end

section

namespace CONF

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD

open CLCHART (TropAtlas mutM mutT)

open VIII10C.DG (DQ IsSimpleAt)

open TROPCONF

section DQ

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem vM_simple (hK3 : SKEL.K3b B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) (i j : B) : vM S i j = VIII10C.quivM B i j := by
  rw [vM, hK3.2.2 S hS j i 1, hK3.2.2 S hS i j 1]
  simp [VIII10C.quivM]

theorem chn_fwdIn {P : (B → DQ B) → Prop} {U : DQ B → Prop} (hP : ∀ Z, P Z → ∀ E, U E → Up Z 0 E) {Y Z : B → DQ B} {φ} (h : SKEL.Chn P Y Z φ) : FwdIn U Y Z := by
  induction h with
  | refl h => exact .refl (hP _ h)
  | step _ hf h ih => exact .step ih hf (hP _ h)

theorem inp_dq (hK3 : SKEL.K3b B) (h2 : SKEL.G2a B) (h3 : SKEL.G3a B) (h4 : SKEL.G4b B) (h5 : SKEL.G5c B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) : Inp S := by
  have hs : ∀ Y, Rch S Y → SMC Y := fun Y h => (h2 S hS Y h).1.1
  have hr : ∀ Y, Rch S Y → ∀ k, ∀ f : Y k ⟶ (Y k)⟦(1:ℤ)⟧, f = 0 := fun Y h k => by
    have h1 := (h2 S hS Y h).1.2.1 k 1
    rw [ite_eq_right (by norm_num)] at h1
    have := hK3.1 (Y k) ((Y k)⟦(1:ℤ)⟧)
    have := Module.finrank_zero_iff.1 h1
    exact fun f => Subsingleton.elim _ _
  exact {
    smc := hs
    up := fun Y Y' k h hf => ((m2f Y k (hs Y h) (hr Y h k)).2 Y' hf).2.1
    bw := fun Y Y' k h hf => ((m2b Y k (hs Y h) (hr Y h k)).2 Y' hf).2.2
    g3 := fun Y Y' k h hf => (h3 S hS Y Y' k h).1 hf
    g4 := fun Y h U hU h1 h0 => by
      obtain ⟨Z, φ, hc, hZ⟩ := h4 S hS Y h U hU h1 h0
      exact ⟨Z, chn_fwdIn (fun Z hZ => hZ.2) hc, hZ⟩
    g5 := fun N => (h5 S hS N).subset fun U ⟨Y, a, b, c, d⟩ => ⟨Y, a, d, b, c⟩ }

/-- the text `CONF.G6` (the family `q` takes the proof of `Rch S Y`) gives the common text `SKEL.G6` -/
theorem skel_of (h : G6 B) : SKEL.G6 B := by
  classical
  intro S hS A s₀ e₀ hA
  obtain ⟨⟨q, hq, hu⟩, hs⟩ := h S hS A s₀ e₀ hA
  have hS0 : Rch S S := .base fun _ => ⟨Iso.refl _⟩
  have e : ∀ Y (hY : Rch S Y), (fun Y => if h : Rch S Y then q Y h else 0) Y = q Y hY := fun Y hY => dite_eq_left hY
  refine ⟨fun Y => if h : Rch S Y then q Y h else 0, ⟨fun x i => ?_, fun Y Y' k hY hf x => ?_, fun Y Y' π hY hY' hi x i => ?_⟩, fun q' hq' Y hY => ?_, fun Y hY => ?_⟩
  · exact (congrFun (congrFun (e S hS0) x) i).trans (hq.1 _ x i)
  · refine (congrFun (e Y' (.fwd hY hf)) x).trans ((hq.2.1 Y Y' k hY (.fwd hY hf) hf x).trans ?_)
    exact congrArg _ (congrFun (e Y hY) x).symm
  · exact (congrFun (congrFun (e Y hY) x) i).trans ((hq.2.2 Y Y' π hY hY' hi x i).trans (congrFun (congrFun (e Y' hY') x) (π i)).symm)
  · have := hu (fun Y _ => q' Y) ⟨fun _ => hq'.1, fun Y Y' k h h' hf x => hq'.2.1 Y Y' k h hf x, hq'.2.2⟩
    exact (congrFun (congrFun this Y) hY).trans (e Y hY).symm
  · obtain ⟨s, o, a, b⟩ := hs q hq Y hY
    exact ⟨s, o, fun x i => (congrFun (congrFun (e Y hY) x) i).trans (a x i), b⟩

end DQ

end CONF

end
