/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.IsExtCl
public import Library.MilnorTools.ChiDSimple

@[expose] public section

/-!
# Simple-minded collections: classes, tilts and stability conditions

HAND PROOF. Let `X_i` be a simple-minded collection in a triangulated category. `Up X m` is the extension closure of the shifts `X_i[n]` with `n ≥ m`, and `Lo X m` is the one with `n < m`. (1) The octahedron axiom makes extensions associative (`assocL`, `assocR`), so a chain of extensions can be sorted by its shifts.
So each object is an extension of a part in `Lo` and a part in `Up`, and `Up X m` is the class of the objects without maps to the `X_i[n]`, `n < m`. (2) The cocone of a nonzero map from an object of `Up` to some `X_k` stays in `Up`. This gives kernels, images and cokernels in the heart.
(3) The classes `[X_i]` generate `K_0`. A surjective map from a free module onto a free module of the same finite rank is bijective, so the classes are a basis. The class of a heart fixes the collection up to its labels.
(4) Tilts: a tilt exists by the choice of cocones or cones. The groups `Hom` of the new collection are computed from long exact sequences, by the cases `i = k` and `j = k`. A backward tilt is inverse to a forward tilt, and the new class `Up` is the set of the objects of `Up X 0` without maps to `X_k`.
(5) If a class `U` of the same kind is properly contained in `Up X 0`, some `X_k` is not in `U`, and then `Hom(U, X_k) = 0`. So `U` lies in the tilt at `k`. For a collection `Y` between `X[1]` and `X`, each `Y_i` lies in the heart of `X` or in its shift.
(6) An additive function that is positive on the two collections forces their classes to be equal. (7) For a stability condition the Harder-Narasimhan filtrations show that the class of the phases `≥ 0` lies between `Up X N` and `Up X (-N)` for some `N`, and its heart is the class of the phases in `[0, 1)`. A rotation of the stability conditions is an isometry.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace SMCD

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u w

section Nodes

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable (B : Type w)

section Plain

variable {C} {B}

/-- the other side of `Up`: extensions of the shifts `X_i[n]`, `n < m` -/
def Lo (X : B → C) (m : ℤ) : C → Prop := ExtCl fun E => ∃ i, ∃ n < m, Nonempty (E ≅ (X i)⟦n⟧)

/-- the class of the objects with all HN phases in `[0,1)` -/
def Hc (σ : VIII10C.CatStab.Cond C) (E : C) : Prop := ∃ l, VIII10C.CatStab.HN σ.P E l ∧ ∀ p ∈ l, 0 ≤ p.1 ∧ p.1 < 1

/-- `f` is additive on the distinguished triangles, with values in an abelian group -/
def Addv {G : Type*} [AddCommGroup G] (f : C → G) : Prop := ∀ T ∈ distTriang C, f T.obj₂ = f T.obj₁ + f T.obj₃

end Plain

def Rel : AddSubgroup (FreeAbelianGroup C) :=
  AddSubgroup.closure {r | ∃ t ∈ distTriang C, r = FreeAbelianGroup.of t.obj₂ - FreeAbelianGroup.of t.obj₁ - FreeAbelianGroup.of t.obj₃}

/-- the Grothendieck group `K_0(C)` (the same text as `K0FREE.K0`) -/
abbrev K0 : Type u := FreeAbelianGroup C ⧸ Rel C

variable {C} in
/-- the class of an object in `K_0(C)` -/
def cls (X : C) : K0 C := QuotientAddGroup.mk (FreeAbelianGroup.of X)

/-- M4 (no hypothesis on `X`): `U₁ = ExtCl (U ∪ Up X 1)` is an extension class between `Up X 1` and `Up X 0`, it contains `U`, and `U₁[m-1] ⊆ U`. -/
def M4 : Prop := ∀ (X : B → C) (m : ℤ) (U : C → Prop), 1 ≤ m → IsExtCl U → (∀ E, U E → U (E⟦(1:ℤ)⟧)) → (∀ E, Up X m E → U E) → (∀ E, U E → Up X 0 E) →
  IsExtCl (ExtCl fun E => U E ∨ Up X 1 E) ∧ (∀ E, Up X 1 E → ExtCl (fun E => U E ∨ Up X 1 E) E) ∧ (∀ E, ExtCl (fun E => U E ∨ Up X 1 E) E → Up X 0 E) ∧
    (∀ E, U E → ExtCl (fun E => U E ∨ Up X 1 E) E) ∧ ∀ E, ExtCl (fun E => U E ∨ Up X 1 E) E → U (E⟦m - 1⟧)

/-- S3, the rotation: `σ'.Z = exp(-iπα) σ.Z`, `σ'.P φ = σ.P (φ+α)`; it keeps `dst`. -/
def S3 : Prop := ∃ R : ℝ → VIII10C.CatStab.Cond C → VIII10C.CatStab.Cond C,
  (∀ α σ, (∀ E, (R α σ).Z E = Complex.exp (-(Real.pi * α * Complex.I)) * σ.Z E) ∧ ∀ φ E, (R α σ).P φ E ↔ σ.P (φ + α) E) ∧
  ∀ α σ τ, VIII10C.CatStab.dst (R α σ) (R α τ) = VIII10C.CatStab.dst σ τ

variable [Linear ℂ C]

/-- M1 (a) -/
def M1a : Prop := ∀ X : B → C, SMC X → ∀ (E : C) (m : ℤ),
  ∃ (E₁ E₂ : C) (f : E₁ ⟶ E) (g : E ⟶ E₂) (h : E₂ ⟶ E₁⟦(1:ℤ)⟧), Triangle.mk f g h ∈ distTriang C ∧ Up X m E₁ ∧ Lo X m E₂

/-- M1 (b), for each threshold `m` -/
def M1b : Prop := ∀ X : B → C, SMC X → ∀ (m : ℤ) (E : C), Up X m E ↔ ∀ i, ∀ n < m, ∀ f : E ⟶ (X i)⟦n⟧, f = 0

/-- M1 (c), first part: the cocone of a nonzero map from `Up X 0` to a simple object is in `Up X 0` -/
def M1c1 : Prop := ∀ X : B → C, SMC X → ∀ (k : B) (K E : C) (a : K ⟶ E) (f : E ⟶ X k) (h : X k ⟶ K⟦(1:ℤ)⟧),
  Triangle.mk a f h ∈ distTriang C → f ≠ 0 → Up X 0 E → Up X 0 K

/-- M1 (c), second part: kernel, image and cokernel in the heart -/
def M1c2 : Prop := ∀ X : B → C, SMC X → ∀ (E F : C) (f : E ⟶ F), Hrt X E → Hrt X F →
  ∃ (K I Q : C) (i : K ⟶ E) (p : E ⟶ I) (d : I ⟶ K⟦(1:ℤ)⟧) (j : I ⟶ F) (q : F ⟶ Q) (d' : Q ⟶ I⟦(1:ℤ)⟧),
    Triangle.mk i p d ∈ distTriang C ∧ Triangle.mk j q d' ∈ distTriang C ∧ p ≫ j = f ∧ Hrt X K ∧ Hrt X I ∧ Hrt X Q

/-- M1 (d): if `K_0(C)` is free of rank `|B|`, the classes of the `X i` are a basis -/
def M1d : Prop := ∀ [Finite B] (_ : Module.Basis B ℤ (K0 C)) (X : B → C), SMC X → ∃ b : Module.Basis B ℤ (K0 C), ∀ i, b i = cls (X i)

/-- M1 (e): the class `Up X 0` fixes the collection up to the labels -/
def M1e : Prop := ∀ X Y : B → C, SMC X → SMC Y → (∀ E, Up X 0 E ↔ Up Y 0 E) → ∃ π : B ≃ B, ∀ i, Nonempty (X i ≅ Y (π i))

/-- M2, forward: existence of the tilt; each tilt is simple-minded; its class; the inverse. (`finrank = 0` is also true for a space of infinite dimension, so the vanishing is stated for the maps.
The shift functors must be `ℂ`-linear: without this the statement is false.) -/
def M2f : Prop := ∀ [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (X : B → C) (k : B), SMC X → (∀ f : X k ⟶ (X k)⟦(1:ℤ)⟧, f = 0) →
  ((∀ j ≠ k, (∀ f : X j ⟶ (X k)⟦(1:ℤ)⟧, f = 0) ∨ Module.finrank ℂ (X j ⟶ (X k)⟦(1:ℤ)⟧) = 1) → ∃ Y, Fwd X k Y) ∧
  ∀ Y, Fwd X k Y → SMC Y ∧ (∀ E, Up Y 0 E ↔ Up X 0 E ∧ ∀ f : E ⟶ X k, f = 0) ∧ Bwd Y k X

/-- M2, backward. The class is given on the other side, `Lo · 1` -/
def M2b : Prop := ∀ [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (X : B → C) (k : B), SMC X → (∀ f : X k ⟶ (X k)⟦(1:ℤ)⟧, f = 0) →
  ((∀ j ≠ k, (∀ f : X k ⟶ (X j)⟦(1:ℤ)⟧, f = 0) ∨ Module.finrank ℂ (X k ⟶ (X j)⟦(1:ℤ)⟧) = 1) → ∃ Y, Bwd X k Y) ∧
  ∀ Y, Bwd X k Y → SMC Y ∧ (∀ E, Lo Y 1 E ↔ Lo X 1 E ∧ ∀ f : X k ⟶ E, f = 0) ∧ Fwd Y k X

/-- M3 (the last part uses the class formula of M2, so it needs `ℂ`-linear shifts) -/
def M3 : Prop := ∀ (X : B → C) (U : C → Prop), SMC X → IsExtCl U → (∀ E, Up X 1 E → U E) → (∀ E, U E → Up X 0 E) → (∃ E, Up X 0 E ∧ ¬ U E) →
  (∃ k, ¬ U (X k)) ∧ ∀ k, ¬ U (X k) → (∀ E, U E → ∀ f : E ⟶ X k, f = 0) ∧
    (∀ [∀ n : ℤ, (shiftFunctor C n).Linear ℂ], (∀ f : X k ⟶ (X k)⟦(1:ℤ)⟧, f = 0) → ∀ Y, Fwd X k Y → ∀ E, U E → Up Y 0 E)

/-- M5 (a): each member of a collection in the interval of `X` is positive or negative -/
def M5a : Prop := ∀ X Y : B → C, SMC X → SMC Y → Itv X Y → ∀ i, Hrt X (Y i) ∨ ∃ F, Hrt X F ∧ Nonempty (Y i ≅ F⟦(1:ℤ)⟧)

/-- M5 (b), for a rigid `Y k` and `ℂ`-linear shifts -/
def M5b : Prop := ∀ [∀ n : ℤ, (shiftFunctor C n).Linear ℂ], ∀ X Y Y' : B → C, SMC X → SMC Y → Itv X Y → ∀ k, (∀ f : Y k ⟶ (Y k)⟦(1:ℤ)⟧, f = 0) →
  (Hrt X (Y k) → Fwd Y k Y' → Itv X Y') ∧ ((∃ F, Hrt X F ∧ Nonempty (Y k ≅ F⟦(1:ℤ)⟧)) → Bwd Y k Y' → Itv X Y')

/-- M5 (c) -/
def M5c : Prop := ∀ X Y Y' : B → C, SMC X → SMC Y → Itv X Y → ∀ k, Fwd Y k Y' → Itv X Y' → Hrt X (Y k)

/-- M6, with an additive function that is positive on both collections in place of the classes -/
def M6 : Prop := ∀ X Y Y' : B → C, SMC X → SMC Y → SMC Y' → Itv X Y → Itv X Y' → ∀ ξ : C → ℝ, Addv ξ → (∀ i, 0 < ξ (Y i)) → (∀ i, 0 < ξ (Y' i)) →
  ∀ E, Up Y 0 E ↔ Up Y' 0 E

/-- M6 in the form of the plan: the classes `[Y i]` are a basis of `K_0(C)` and `[Y' i] = [Y (π i)]` -/
def M6cls : Prop := ∀ X Y Y' : B → C, SMC X → SMC Y → SMC Y' → Itv X Y → Itv X Y' → (∃ b : Module.Basis B ℤ (K0 C), ∀ i, b i = cls (Y i)) →
  (∃ π : B ≃ B, ∀ i, cls (Y' i) = cls (Y (π i))) → ∀ E, Up Y 0 E ↔ Up Y' 0 E

/-- S2 -/
def S2 : Prop := ∀ σ : VIII10C.CatStab.Cond C, IsExtCl (Uc σ) ∧ (∀ E, Uc σ E → Uc σ (E⟦(1:ℤ)⟧)) ∧
  (∀ [Finite B] (X : B → C), SMC X → ∃ N : ℤ, (∀ E, Up X N E → Uc σ E) ∧ ∀ E, Uc σ E → Up X (-N) E) ∧
  ∀ X : B → C, SMC X → (∀ E, Uc σ E ↔ Up X 0 E) → ∀ E, Hrt X E ↔ Hc σ E

def Nodes : Prop := (M1a C B ∧ M1b C B ∧ M1c1 C B ∧ M1c2 C B ∧ M1d C B ∧ M1e C B) ∧ (M2f C B ∧ M2b C B) ∧ M3 C B ∧ M4 C B ∧ (M5a C B ∧ M5b C B ∧ M5c C B) ∧
  (M6 C B ∧ M6cls C B) ∧ S2 C B ∧ S3 C

end Nodes

def UNIT_SMC : Prop := ∀ (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] [Linear ℂ C] (B : Type w), Nodes C B

end SMCD

section

namespace SMCD

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

open scoped ZeroObject

set_option linter.unusedSectionVars false

universe v u w

section Basic

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `E` is an extension of `D` by `A` -/
def Tri (A E D : C) : Prop := ∃ (f : A ⟶ E) (g : E ⟶ D) (h : D ⟶ A⟦(1:ℤ)⟧), Triangle.mk f g h ∈ distTriang C

/-- all maps `A ⟶ D` are zero -/
abbrev HZ (A D : C) : Prop := ∀ f : A ⟶ D, f = 0

theorem Tri.of {T : Triangle C} (h : T ∈ distTriang C) : Tri T.obj₁ T.obj₂ T.obj₃ := ⟨T.mor₁, T.mor₂, T.mor₃, h⟩

theorem Tri.rot {A E D : C} (h : Tri A E D) : Tri E D (A⟦(1:ℤ)⟧) := by
  obtain ⟨f, g, h, H⟩ := h
  exact Tri.of (rot_of_distTriang _ H)

theorem Tri.inv {A E D : C} (h : Tri A E D) : Tri (D⟦(-1:ℤ)⟧) A E := by
  obtain ⟨f, g, h, H⟩ := h
  exact Tri.of (inv_rot_of_distTriang _ H)

theorem Tri.shift {A E D : C} (h : Tri A E D) (n : ℤ) : Tri (A⟦n⟧) (E⟦n⟧) (D⟦n⟧) := by
  obtain ⟨f, g, h, H⟩ := h
  exact Tri.of (Triangle.shift_distinguished _ H n)

theorem tri_isoT {A E D : C} {f : A ⟶ E} {g : E ⟶ D} {h : D ⟶ A⟦(1:ℤ)⟧} (H : Triangle.mk f g h ∈ distTriang C) {A' E' D' : C} (a : A' ≅ A) (e : E' ≅ E) (d : D' ≅ D) :
    Triangle.mk (a.hom ≫ f ≫ e.inv) (e.hom ≫ g ≫ d.inv) (d.hom ≫ h ≫ a.inv⟦(1:ℤ)⟧') ∈ distTriang C := by
  refine isomorphic_distinguished _ H _ (Triangle.isoMk _ _ a e d (by simp) (by simp) ?_)
  simp [← Functor.map_comp]

theorem Tri.iso {A E D A' E' D' : C} (h : Tri A E D) (a : A' ≅ A) (e : E' ≅ E) (d : D' ≅ D) : Tri A' E' D' := by
  obtain ⟨f, g, h, H⟩ := h
  exact ⟨_, _, _, tri_isoT H a e d⟩

theorem tri_zero_right {A E D : C} (e : A ≅ E) (hD : IsZero D) : Tri A E D :=
  ⟨e.hom, 0, 0, (Triangle.distinguished_iff_of_isZero₃ _ hD).2 (by dsimp; infer_instance)⟩

theorem tri_zero_left {A E D : C} (e : E ≅ D) (hA : IsZero A) : Tri A E D :=
  ⟨0, e.hom, 0, (Triangle.distinguished_iff_of_isZero₁ _ hA).2 (by dsimp; infer_instance)⟩

theorem Tri.iso₂₃ {A E D : C} (h : Tri A E D) (hA : IsZero A) : Nonempty (E ≅ D) := by
  obtain ⟨f, g, h, H⟩ := h
  have := (Triangle.isZero₁_iff_isIso₂ _ H).1 hA
  dsimp at this
  exact ⟨asIso g⟩

theorem Tri.iso₁₂ {A E D : C} (h : Tri A E D) (hD : IsZero D) : Nonempty (A ≅ E) := by
  obtain ⟨f, g, h, H⟩ := h
  have := (Triangle.isZero₃_iff_isIso₁ _ H).1 hD
  dsimp at this
  exact ⟨asIso f⟩

theorem isZero_shift {E : C} (n : ℤ) : IsZero (E⟦n⟧) ↔ IsZero E := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, ← (shiftFunctor C n).map_id, Functor.map_eq_zero_iff]

/-- `X⟦a⟧⟦b⟧ ≅ X⟦c⟧` for `a + b = c` -/
noncomputable def shc (X : C) {a b c : ℤ} (h : a + b = c) : X⟦a⟧⟦b⟧ ≅ X⟦c⟧ := ((shiftFunctorAdd' C a b c h).app X).symm

noncomputable def sh0 (X : C) : X⟦(0:ℤ)⟧ ≅ X := (shiftFunctorZero C ℤ).app X

noncomputable def shi {X Y : C} (n : ℤ) (e : X ≅ Y) : X⟦n⟧ ≅ Y⟦n⟧ := (shiftFunctor C n).mapIso e

theorem HZ.self {E : C} (h : HZ E E) : IsZero E := (IsZero.iff_id_eq_zero E).2 (h _)

theorem HZ.src {E D : C} (h : IsZero E) : HZ E D := fun f => h.eq_of_src f 0

theorem HZ.tgt {E D : C} (h : IsZero D) : HZ E D := fun f => h.eq_of_tgt f 0

theorem HZ.iso {A D A' D' : C} (h : HZ A D) (a : A' ≅ A) (d : D' ≅ D) : HZ A' D' := fun f => by
  have := h (a.inv ≫ f ≫ d.hom)
  rw [← cancel_epi a.inv, ← cancel_mono d.hom, Category.assoc, this]; simp

theorem HZ.isoL {A D A' : C} (h : HZ A D) (a : A' ≅ A) : HZ A' D := h.iso a (Iso.refl _)

theorem HZ.isoR {A D D' : C} (h : HZ A D) (d : D' ≅ D) : HZ A D' := h.iso (Iso.refl _) d

theorem hz_shift {A D : C} (n : ℤ) : HZ (A⟦n⟧) (D⟦n⟧) ↔ HZ A D := by
  constructor
  · intro h f
    exact ((shiftFunctor C n).map_eq_zero_iff).1 (h (f⟦n⟧'))
  · intro h f
    obtain ⟨g, rfl⟩ := (shiftFunctor C n).map_surjective f
    rw [h g, Functor.map_zero]

/-- shift of both sides: `Hom(A[n], D[b]) = Hom(A, D[a])` for `a + n = b` -/
theorem hz_sh {A D : C} {n a b : ℤ} (h : a + n = b) : HZ (A⟦n⟧) (D⟦b⟧) ↔ HZ A (D⟦a⟧) :=
  ⟨fun H => (hz_shift n).1 (H.isoR (shc D h)), fun H => ((hz_shift n).2 H).isoR (shc D h).symm⟩

theorem Tri.hzL {A E D Z : C} (h : Tri A E D) (h1 : HZ A Z) (h2 : HZ D Z) : HZ E Z := fun e => by
  obtain ⟨f, g, h, H⟩ := h
  obtain ⟨t, ht⟩ := Triangle.yoneda_exact₂ _ H e (h1 _)
  rw [ht, h2 t, comp_zero]

theorem Tri.hzR {A E D Z : C} (h : Tri A E D) (h1 : HZ Z A) (h2 : HZ Z D) : HZ Z E := fun e => by
  obtain ⟨f, g, h, H⟩ := h
  obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₂ _ H e (h2 _)
  rw [ht, h1 t, zero_comp]

/-- if `A → E` is zero and there is no map `A[1] → D`, then `A = 0` -/
theorem Tri.zero₁ {A E D : C} (h : Tri A E D) (h1 : HZ A E) (h2 : HZ (A⟦(1:ℤ)⟧) D) : IsZero A := by
  obtain ⟨f, g, h, H⟩ := h
  obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₁ _ H (𝟙 _) (by dsimp; rw [h1 f]; simp)
  rw [h2 t, zero_comp] at ht
  exact (isZero_shift 1).1 ((IsZero.iff_id_eq_zero _).2 ht)

/-- if `E → D` is zero and there is no map `A[1] → D`, then `D = 0` -/
theorem Tri.zero₃ {A E D : C} (h : Tri A E D) (h1 : HZ E D) (h2 : HZ (A⟦(1:ℤ)⟧) D) : IsZero D := by
  obtain ⟨f, g, h, H⟩ := h
  obtain ⟨t, ht⟩ := Triangle.yoneda_exact₃ _ H (𝟙 _) (h1 _)
  rw [h2 t, comp_zero] at ht
  exact (IsZero.iff_id_eq_zero _).2 ht

/-- a triangle with zero connecting map splits, so the two ends can change places -/
theorem tri_swap {A E D : C} {f : A ⟶ E} {g : E ⟶ D} {h : D ⟶ A⟦(1:ℤ)⟧} (H : Triangle.mk f g h ∈ distTriang C) (h0 : h = 0) : Tri D E A := by
  obtain ⟨e, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ H h0
  exact (Tri.of (binaryBiproductTriangle_distinguished D A)).iso (Iso.refl _) (e ≪≫ biprod.braiding _ _) (Iso.refl _)

theorem tri_cocone {E D : C} (g : E ⟶ D) : ∃ (K : C) (a : K ⟶ E) (h : D ⟶ K⟦(1:ℤ)⟧), Triangle.mk a g h ∈ distTriang C := distinguished_cocone_triangle₁ g

section Octa

variable [IsTriangulated C]

/-- `A * (B * D) = (A * B) * D`, from right to left -/
theorem Tri.assocL {A E F B D : C} (h1 : Tri A E F) (h2 : Tri B F D) : ∃ G, Tri A G B ∧ Tri G E D := by
  obtain ⟨a, p, d, H⟩ := h1
  obtain ⟨b, q, d', H'⟩ := h2
  obtain ⟨G, c, d'', H''⟩ := tri_cocone (p ≫ q)
  exact ⟨G, Tri.of (someOctahedron' rfl H H' H'').mem, ⟨_, _, _, H''⟩⟩

/-- `(A * B) * D = A * (B * D)`, from left to right -/
theorem Tri.assocR {A G E B D : C} (h1 : Tri G E D) (h2 : Tri A G B) : ∃ F, Tri A E F ∧ Tri B F D := by
  obtain ⟨a, p, d, H⟩ := h2
  obtain ⟨b, q, d', H'⟩ := h1
  obtain ⟨F, c, d'', H''⟩ := distinguished_cocone_triangle (a ≫ b)
  exact ⟨F, ⟨_, _, _, H''⟩, Tri.of (someOctahedron rfl H H' H'').mem⟩

end Octa

variable {P Q : C → Prop}

theorem ExtCl.tri {A E D : C} (h : Tri A E D) (h1 : ExtCl P A) (h2 : ExtCl P D) : ExtCl P E := by
  obtain ⟨f, g, h, H⟩ := h
  exact ExtCl.step f g h H h1 h2

theorem ExtCl.iso {E F : C} (h : ExtCl P E) (e : F ≅ E) : ExtCl P F :=
  ExtCl.tri (tri_zero_right e.symm (isZero_zero C)) h (ExtCl.zero (isZero_zero C))

/-- the induction principle for `Tri` -/
theorem ExtCl.ind {R : C → Prop} (h0 : ∀ E, IsZero E → R E) (h1 : ∀ E, P E → R E) (h2 : ∀ A E D, Tri A E D → R A → R D → R E) {E : C} (h : ExtCl P E) : R E := by
  induction h with
  | zero h => exact h0 _ h
  | base h => exact h1 _ h
  | step f g h H _ _ a b => exact h2 _ _ _ ⟨f, g, h, H⟩ a b

theorem ExtCl.bind (h : ∀ E, P E → ExtCl Q E) {E : C} (hE : ExtCl P E) : ExtCl Q E :=
  hE.ind (fun _ => ExtCl.zero) h fun _ _ _ => ExtCl.tri

theorem isExtCl_extCl (P : C → Prop) : IsExtCl (ExtCl P) := fun _ => ⟨fun h => h.bind fun _ => id, ExtCl.base⟩

theorem IsExtCl.isZero {U : C → Prop} (h : IsExtCl U) {E : C} (hE : IsZero E) : U E := (h E).1 (.zero hE)

theorem IsExtCl.tri {U : C → Prop} (h : IsExtCl U) {A E D : C} (t : Tri A E D) (h1 : U A) (h2 : U D) : U E := (h E).1 (.tri t (.base h1) (.base h2))

theorem IsExtCl.iso {U : C → Prop} (h : IsExtCl U) {E F : C} (e : F ≅ E) (h1 : U E) : U F := (h F).1 ((ExtCl.base h1).iso e)

theorem IsExtCl.of {U : C → Prop} (h0 : ∀ E, IsZero E → U E) (h : ∀ A E D, Tri A E D → U A → U D → U E) : IsExtCl U :=
  fun _ => ⟨fun hE => hE.ind h0 (fun _ => id) h, ExtCl.base⟩

/-- the shift of an extension closure -/
theorem ExtCl.shift (n : ℤ) (h : ∀ E, P E → ExtCl Q (E⟦n⟧)) {E : C} (hE : ExtCl P E) : ExtCl Q (E⟦n⟧) :=
  hE.ind (R := fun E => ExtCl Q (E⟦n⟧)) (fun _ h => .zero ((isZero_shift n).2 h)) h fun _ _ _ t a b => .tri (t.shift n) a b

theorem ExtCl.hzL {Z : C} (h : ∀ E, P E → HZ E Z) {E : C} (hE : ExtCl P E) : HZ E Z :=
  hE.ind (R := fun E => HZ E Z) (fun _ => HZ.src) h fun _ _ _ t => t.hzL

theorem ExtCl.hzR {Z : C} (h : ∀ E, P E → HZ Z E) {E : C} (hE : ExtCl P E) : HZ Z E :=
  hE.ind (R := fun E => HZ Z E) (fun _ => HZ.tgt) h fun _ _ _ t => t.hzR

variable {B : Type w}

/-- extensions of the shifts `X_i[n]`, `n ∈ I` -/
def Wn (X : B → C) (I : Set ℤ) : C → Prop := ExtCl fun E => ∃ i, ∃ n ∈ I, Nonempty (E ≅ (X i)⟦n⟧)

variable {X : B → C}

theorem up_iff {m : ℤ} {E : C} : Up X m E ↔ Wn X (Set.Ici m) E := Iff.rfl

theorem lo_iff {m : ℤ} {E : C} : Lo X m E ↔ Wn X (Set.Iio m) E := Iff.rfl

theorem Wn.mono {I J : Set ℤ} (h : I ⊆ J) {E : C} (hE : Wn X I E) : Wn X J E :=
  ExtCl.bind (fun _ ⟨i, n, hn, e⟩ => .base ⟨i, n, h hn, e⟩) hE

theorem Wn.gen {I : Set ℤ} (i : B) {n : ℤ} (hn : n ∈ I) : Wn X I ((X i)⟦n⟧) := .base ⟨i, n, hn, ⟨Iso.refl _⟩⟩

theorem Wn.shift {I J : Set ℤ} (n : ℤ) (h : ∀ a ∈ I, a + n ∈ J) {E : C} (hE : Wn X I E) : Wn X J (E⟦n⟧) :=
  ExtCl.shift n (fun _ ⟨i, a, ha, ⟨e⟩⟩ => .base ⟨i, a + n, h a ha, ⟨shi n e ≪≫ shc _ rfl⟩⟩) hE

theorem Wn.unshift {I J : Set ℤ} (n : ℤ) (h : ∀ a ∈ I, a - n ∈ J) {E : C} (hE : Wn X I (E⟦n⟧)) : Wn X J E :=
  ExtCl.iso (Wn.shift (J := J) (-n) (fun a ha => by simpa [sub_eq_add_neg] using h a ha) hE) (shiftShiftNeg E n).symm

theorem hrt_iff {E : C} : Hrt X E ↔ Wn X {0} E := by
  constructor
  · exact ExtCl.bind fun _ ⟨i, ⟨e⟩⟩ => .base ⟨i, 0, rfl, ⟨e ≪≫ (sh0 _).symm⟩⟩
  · exact ExtCl.bind fun _ ⟨i, n, hn, ⟨e⟩⟩ => .base ⟨i, by obtain rfl : n = 0 := hn; exact ⟨e ≪≫ sh0 _⟩⟩

theorem mem_gen (i : B) {I : Set ℤ} (h : (0:ℤ) ∈ I) : Wn X I (X i) := (Wn.gen i h).iso (sh0 _).symm

end Basic

section Smc

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w} {X : B → C} (hX : SMC X)

include hX

theorem SMC.hzgen (i j : B) {n m : ℤ} (h : m < n) : HZ ((X i)⟦n⟧) ((X j)⟦m⟧) :=
  (hz_sh (a := m - n) (by ring)).2 (hX.neg i j _ (by omega))

theorem SMC.hzne {i j : B} (h : i ≠ j) (n : ℤ) : HZ ((X i)⟦n⟧) ((X j)⟦n⟧) := (hz_shift n).2 (hX.orth i j h)

theorem SMC.nz (i : B) : ¬ IsZero (X i) := fun h => by
  have h1 := hX.one i
  have : Subsingleton (X i ⟶ X i) := ⟨fun a b => h.eq_of_src a b⟩
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

theorem SMC.scalar (i : B) (f : X i ⟶ X i) : ∃ c : ℂ, f = c • 𝟙 (X i) := by
  have h1 : 𝟙 (X i) ≠ 0 := fun h => hX.nz i ((IsZero.iff_id_eq_zero _).2 h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 (hX.one i) f
  exact ⟨c, hc.symm⟩

theorem SMC.isIso (i : B) (n : ℤ) (f : (X i)⟦n⟧ ⟶ (X i)⟦n⟧) (hf : f ≠ 0) : IsIso f := by
  obtain ⟨g, rfl⟩ := (shiftFunctor C n).map_surjective f
  obtain ⟨c, rfl⟩ := hX.scalar i g
  have hc : c ≠ 0 := by rintro rfl; simp at hf
  have : IsIso (c • 𝟙 (X i)) := ⟨c⁻¹ • 𝟙 _, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩
  infer_instance

theorem SMC.hzW {I J : Set ℤ} (h : ∀ a ∈ I, ∀ b ∈ J, b < a) {E F : C} (hE : Wn X I E) (hF : Wn X J F) : HZ E F :=
  ExtCl.hzL (fun _ ⟨i, a, ha, ⟨e⟩⟩ => (ExtCl.hzR (fun _ ⟨j, b, hb, ⟨e'⟩⟩ => (hX.hzgen i j (h a ha b hb)).isoR e') hF).isoL e) hE

section Octa

variable [IsTriangulated C]

/-- M1 (c), first part, for windows -/
theorem SMC.cocone_mem {I : Set ℤ} {m : ℤ} (hI : ∀ n ∈ I, m ≤ n) (k : B) {E : C} (hE : Wn X I E) :
    ∀ (f : E ⟶ (X k)⟦m⟧), f ≠ 0 → ∀ (K : C) (a : K ⟶ E) (h : (X k)⟦m⟧ ⟶ K⟦(1:ℤ)⟧), Triangle.mk a f h ∈ distTriang C → Wn X I K := by
  induction hE with
  | zero h => exact fun f hf => absurd (h.eq_of_src f 0) hf
  | @base E h =>
    obtain ⟨i, n, hn, ⟨e⟩⟩ := h
    intro f hf K a h H
    have h1 : e.inv ≫ f ≠ 0 := fun h => hf (by rw [← cancel_epi e.inv, h, comp_zero])
    obtain rfl : n = m := by
      by_contra hne
      exact h1 (hX.hzgen i k (lt_of_le_of_ne (hI n hn) (Ne.symm hne)) _)
    obtain rfl : i = k := by
      by_contra hne
      exact h1 (hX.hzne hne _ _)
    have := hX.isIso i n _ h1
    have h2 : IsIso f := by
      have : f = e.hom ≫ (e.inv ≫ f) := by simp
      rw [this]; infer_instance
    exact .zero ((Triangle.isZero₁_iff_isIso₂ _ H).2 h2)
  | @step A E D u v w H0 hA hD ihA ihD =>
    intro f hf K a h H
    by_cases hu : u ≫ f = 0
    · obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ H0 f hu
      dsimp at g hg
      have hg0 : g ≠ 0 := by rintro rfl; exact hf (by rw [hg, comp_zero])
      obtain ⟨L, b, h', H'⟩ := tri_cocone g
      exact .tri (Tri.of (someOctahedron' hg.symm H0 H' H).mem) hA (ihD g hg0 _ _ _ H')
    · obtain ⟨L, b, h', H'⟩ := tri_cocone (u ≫ f)
      have t := (Tri.of (someOctahedron' rfl (inv_rot_of_distTriang _ H0) H H').mem).rot
      exact .tri (t.iso (Iso.refl _) (Iso.refl _) (shiftNegShift D (1:ℤ)).symm) (ihA _ hu _ _ _ H') hD

/-- M1 (a) for windows, with a tail -/
theorem SMC.dec_aux {I : Set ℤ} (m : ℤ) {E : C} (hE : Wn X I E) : ∀ Z F : C, Tri E Z F →
    (∃ F₁ F₂, Tri F₁ F F₂ ∧ Wn X (I ∩ Set.Ici m) F₁ ∧ Wn X (I ∩ Set.Iio m) F₂) → ∃ Z₁ Z₂, Tri Z₁ Z Z₂ ∧ Wn X (I ∩ Set.Ici m) Z₁ ∧ Wn X (I ∩ Set.Iio m) Z₂ := by
  refine ExtCl.ind (R := fun E => ∀ Z F : C, Tri E Z F → (∃ F₁ F₂, Tri F₁ F F₂ ∧ Wn X (I ∩ Set.Ici m) F₁ ∧ Wn X (I ∩ Set.Iio m) F₂) →
    ∃ Z₁ Z₂, Tri Z₁ Z Z₂ ∧ Wn X (I ∩ Set.Ici m) Z₁ ∧ Wn X (I ∩ Set.Iio m) Z₂) ?_ ?_ ?_ hE
  · rintro E h0 Z F t ⟨F₁, F₂, t', h1, h2⟩
    obtain ⟨e⟩ := t.iso₂₃ h0
    exact ⟨F₁, F₂, t'.iso (Iso.refl _) e (Iso.refl _), h1, h2⟩
  · rintro E ⟨i, n, hn, ⟨e⟩⟩ Z F t ⟨F₁, F₂, t', h1, h2⟩
    obtain ⟨G, t1, t2⟩ := t.assocL t'
    by_cases hm : m ≤ n
    · exact ⟨G, F₂, t2, .tri t1 (.base ⟨i, n, ⟨hn, hm⟩, ⟨e⟩⟩) h1, h2⟩
    · push Not at hm
      have hE' : Wn X (I ∩ Set.Iio m) E := .base ⟨i, n, ⟨hn, hm⟩, ⟨e⟩⟩
      obtain ⟨f, g, δ, H⟩ := t1
      by_cases h0 : δ = 0
      · obtain ⟨F', t3, t4⟩ := t2.assocR (tri_swap H h0)
        exact ⟨F₁, F', t3, h1, .tri t4 hE' h2⟩
      · have e1 : E⟦(1:ℤ)⟧ ≅ (X i)⟦n + 1⟧ := shi 1 e ≪≫ shc _ rfl
        obtain rfl : n + 1 = m := by
          by_contra hne
          refine h0 ((hX.hzW (I := I ∩ Set.Ici m) (J := {n + 1}) ?_ h1 (Wn.gen i rfl)).isoR e1 δ)
          rintro a ⟨-, ha⟩ b rfl
          have := Set.mem_Ici.1 ha
          omega
        have H' := tri_isoT (rot_of_distTriang _ H) (Iso.refl _) (Iso.refl _) e1.symm
        refine ⟨G, F₂, t2, hX.cocone_mem (I := I ∩ Set.Ici (n + 1)) (m := n + 1) (fun a ha => ha.2) i h1 _ ?_ _ _ _ H', h2⟩
        intro h
        refine h0 ?_
        rw [← cancel_mono e1.hom]
        simpa using h
  · intro A E D t ihA ihD Z F t' h
    obtain ⟨F', t1, t2⟩ := t'.assocR t
    exact ihA _ _ t1 (ihD _ _ t2 h)

/-- M1 (a) for windows -/
theorem SMC.dec {I : Set ℤ} (m : ℤ) {E : C} (hE : Wn X I E) : ∃ E₁ E₂, Tri E₁ E E₂ ∧ Wn X (I ∩ Set.Ici m) E₁ ∧ Wn X (I ∩ Set.Iio m) E₂ :=
  hX.dec_aux m hE E 0 (tri_zero_right (Iso.refl _) (isZero_zero C)) ⟨0, 0, tri_zero_right (Iso.refl _) (isZero_zero C), .zero (isZero_zero C), .zero (isZero_zero C)⟩

theorem SMC.m1a (E : C) (m : ℤ) : ∃ E₁ E₂, Tri E₁ E E₂ ∧ Up X m E₁ ∧ Lo X m E₂ := by
  obtain ⟨a, ha⟩ := hX.gen E
  obtain ⟨E₁, E₂, t, h1, h2⟩ := hX.dec m (up_iff.1 ha)
  exact ⟨E₁, E₂, t, h1.mono Set.inter_subset_right, h2.mono Set.inter_subset_right⟩

/-- M1 (b) -/
theorem SMC.m1b (m : ℤ) (E : C) : Up X m E ↔ ∀ i, ∀ n < m, HZ E ((X i)⟦n⟧) := by
  constructor
  · intro h i n hn
    exact hX.hzW (J := {n}) (by rintro a ha b rfl; exact lt_of_lt_of_le hn ha) (up_iff.1 h) (Wn.gen i rfl)
  · intro h
    obtain ⟨E₁, E₂, t, h1, h2⟩ := hX.m1a E m
    have h3 : HZ E E₂ := ExtCl.hzR (fun _ ⟨i, n, hn, ⟨e⟩⟩ => (h i n hn).isoR e) h2
    have h4 : HZ (E₁⟦(1:ℤ)⟧) E₂ := hX.hzW (I := Set.Ici (m + 1)) (J := Set.Iio m) (fun a ha b hb => by have := Set.mem_Ici.1 ha; have := Set.mem_Iio.1 hb; omega)
      (Wn.shift 1 (fun a ha => by have := Set.mem_Ici.1 ha; exact Set.mem_Ici.2 (by omega)) (up_iff.1 h1)) h2
    obtain ⟨e⟩ := t.iso₁₂ (t.zero₃ h3 h4)
    exact ExtCl.iso h1 e.symm

/-- the other side of M1 (b) -/
theorem SMC.m1b' (m : ℤ) (E : C) : Lo X m E ↔ ∀ i, ∀ n ≥ m, HZ ((X i)⟦n⟧) E := by
  constructor
  · intro h i n hn
    exact hX.hzW (I := {n}) (by rintro a rfl b hb; exact lt_of_lt_of_le hb hn) (Wn.gen i rfl) (lo_iff.1 h)
  · intro h
    obtain ⟨E₁, E₂, t, h1, h2⟩ := hX.m1a E m
    have h3 : HZ E₁ E := ExtCl.hzL (fun _ ⟨i, n, hn, ⟨e⟩⟩ => (h i n hn).isoL e) h1
    have h4 : HZ (E₁⟦(1:ℤ)⟧) E₂ := hX.hzW (I := Set.Ici (m + 1)) (J := Set.Iio m) (fun a ha b hb => by have := Set.mem_Ici.1 ha; have := Set.mem_Iio.1 hb; omega)
      (Wn.shift 1 (fun a ha => by have := Set.mem_Ici.1 ha; exact Set.mem_Ici.2 (by omega)) (up_iff.1 h1)) h2
    obtain ⟨e⟩ := t.iso₂₃ (t.zero₁ h3 h4)
    exact ExtCl.iso h2 e

/-- a window is cut out by the two sides -/
theorem SMC.wn_inter {a b : ℤ} {E : C} (h1 : Up X a E) (h2 : Lo X b E) : Wn X (Set.Ico a b) E := by
  obtain ⟨E₁, E₂, t, h3, h4⟩ := hX.dec b (up_iff.1 h1)
  have h5 : HZ E₁ E := hX.hzW (I := Set.Ici b) (J := Set.Iio b) (fun x hx y hy => lt_of_lt_of_le hy hx) (h3.mono Set.inter_subset_right) h2
  have h6 : HZ (E₁⟦(1:ℤ)⟧) E₂ := hX.hzW (I := Set.Ici (b + 1)) (J := Set.Iio b) (fun x hx y hy => by have := Set.mem_Ici.1 hx; have := Set.mem_Iio.1 hy; omega)
    (Wn.shift 1 (fun a ha => by have := Set.mem_Ici.1 ha; exact Set.mem_Ici.2 (by omega)) (h3.mono Set.inter_subset_right)) (h4.mono Set.inter_subset_right)
  obtain ⟨e⟩ := t.iso₂₃ (t.zero₁ h5 h6)
  exact ExtCl.iso (Wn.mono (J := Set.Ico a b) (fun x (hx : x ∈ Set.Ici a ∩ Set.Iio b) => ⟨hx.1, hx.2⟩) h4) e

theorem SMC.hrt_iff' {E : C} : Hrt X E ↔ Up X 0 E ∧ Lo X 1 E := by
  constructor
  · intro h
    exact ⟨up_iff.2 (Wn.mono (by simp) (hrt_iff.1 h)), lo_iff.2 (Wn.mono (by simp) (hrt_iff.1 h))⟩
  · rintro ⟨h1, h2⟩
    exact hrt_iff.2 ((hX.wn_inter h1 h2).mono fun x hx => by have := hx.1; have := hx.2; exact Set.mem_singleton_iff.2 (by omega))

end Octa

end Smc

end SMCD

end

section

namespace SMCD

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

open scoped ZeroObject

set_option linter.unusedSectionVars false

universe v u w

section Smc

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type w}

theorem Up.mono {X : B → C} {a b : ℤ} (h : b ≤ a) {E : C} (hE : Up X a E) : Up X b E := Wn.mono (J := Set.Ici b) (Set.Ici_subset_Ici.2 h) (up_iff.1 hE)

theorem Lo.mono {X : B → C} {a b : ℤ} (h : a ≤ b) {E : C} (hE : Lo X a E) : Lo X b E := Wn.mono (J := Set.Iio b) (Set.Iio_subset_Iio h) (lo_iff.1 hE)

theorem up_shift {X : B → C} {a b : ℤ} (n : ℤ) (h : a + n = b) {E : C} : Up X b (E⟦n⟧) ↔ Up X a E := by
  constructor
  · exact fun hE => Wn.unshift (J := Set.Ici a) n (fun x hx => by have := Set.mem_Ici.1 hx; exact Set.mem_Ici.2 (by omega)) (up_iff.1 hE)
  · exact fun hE => Wn.shift (J := Set.Ici b) n (fun x hx => by have := Set.mem_Ici.1 hx; exact Set.mem_Ici.2 (by omega)) (up_iff.1 hE)

theorem lo_shift {X : B → C} {a b : ℤ} (n : ℤ) (h : a + n = b) {E : C} : Lo X b (E⟦n⟧) ↔ Lo X a E := by
  constructor
  · exact fun hE => Wn.unshift (J := Set.Iio a) n (fun x hx => by have := Set.mem_Iio.1 hx; exact Set.mem_Iio.2 (by omega)) (lo_iff.1 hE)
  · exact fun hE => Wn.shift (J := Set.Iio b) n (fun x hx => by have := Set.mem_Iio.1 hx; exact Set.mem_Iio.2 (by omega)) (lo_iff.1 hE)

theorem up_gen (X : B → C) (i : B) : Up X 0 (X i) := mem_gen (I := Set.Ici 0) i (Set.mem_Ici.2 le_rfl)

theorem lo_gen (X : B → C) (i : B) : Lo X 1 (X i) := mem_gen (I := Set.Iio 1) i (Set.mem_Iio.2 one_pos)

theorem hrt_gen (X : B → C) (i : B) : Hrt X (X i) := .base ⟨i, ⟨Iso.refl _⟩⟩

/-- `Up X m ⊆ U` for an extension class `U` with the generators -/
theorem IsExtCl.up_le {X : B → C} {m : ℤ} {U : C → Prop} (hU : IsExtCl U) (h : ∀ i, ∀ n ≥ m, U ((X i)⟦n⟧)) {E : C} (hE : Up X m E) : U E :=
  (hU E).1 (ExtCl.bind (fun _ ⟨i, n, hn, ⟨e⟩⟩ => .base (hU.iso e (h i n hn))) hE)

theorem isExtCl_up (X : B → C) (m : ℤ) : IsExtCl (Up X m) := isExtCl_extCl _

theorem isExtCl_lo (X : B → C) (m : ℤ) : IsExtCl (Lo X m) := isExtCl_extCl _

theorem m4 : M4 C B := by
  intro X m U hm hU h1 h2 h3
  have h1' : ∀ n : ℕ, ∀ E, U E → U (E⟦(n:ℤ)⟧) := by
    intro n
    induction n with
    | zero => exact fun E hE => hU.iso (sh0 E) hE
    | succ n ih => exact fun E hE => hU.iso (shc E (by push_cast; ring)).symm (h1 _ (ih E hE))
  refine ⟨isExtCl_extCl _, fun E hE => .base (.inr hE), fun E => ExtCl.bind (Q := fun E => ∃ i, ∃ n ≥ (0:ℤ), Nonempty (E ≅ (X i)⟦n⟧)) ?_, fun E hE => .base (.inl hE), fun E hE => ?_⟩
  · rintro E (h | h)
    · exact h3 E h
    · exact Up.mono (by norm_num) h
  · refine (hU _).1 (ExtCl.shift (m - 1) ?_ hE)
    rintro E (h | h)
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - 1 by omega)
      rw [hn]
      exact .base (h1' n E h)
    · exact .base (h2 _ ((up_shift (m - 1) (by ring)).2 h))

variable [Linear ℂ C] {X Y : B → C}

section Octa

variable [IsTriangulated C]

/-- no maps from `Up X a` to `Lo X b`, `b ≤ a` -/
theorem SMC.hzUL (hX : SMC X) {a b : ℤ} (h : b ≤ a) {E F : C} (hE : Up X a E) (hF : Lo X b F) : HZ E F :=
  hX.hzW (I := Set.Ici a) (J := Set.Iio b) (fun _ hx _ hy => lt_of_lt_of_le hy (h.trans hx)) hE hF

theorem SMC.zeroUL (hX : SMC X) {a b : ℤ} (h : b ≤ a) {E : C} (hE : Up X a E) (hF : Lo X b E) : IsZero E := (hX.hzUL h hE hF).self

/-- M1 (c), first part, with `Tri` in place of the maps -/
theorem SMC.cocone_up (hX : SMC X) (k : B) {E : C} (hE : Up X 0 E) (f : E ⟶ X k) (hf : f ≠ 0) {K : C} {a : K ⟶ E} {h : X k ⟶ K⟦(1:ℤ)⟧} (H : Triangle.mk a f h ∈ distTriang C) : Up X 0 K := by
  have H' := tri_isoT H (Iso.refl _) (Iso.refl _) (sh0 (X k))
  refine hX.cocone_mem (I := Set.Ici 0) (m := 0) (fun _ hn => hn) k (up_iff.1 hE) _ ?_ _ _ _ H'
  intro h
  refine hf ?_
  rw [← cancel_mono (sh0 (X k)).inv]
  simpa using h

theorem m1c1 : M1c1 C B := fun _ hX k _ _ _ f _ H hf hE => hX.cocone_up k hE f hf H

theorem m1c2 : M1c2 C B := by
  intro X hX E F f hE hF
  obtain ⟨G, g, h, H⟩ := distinguished_cocone_triangle f
  have hE' := hrt_iff.1 hE
  have hF' := hrt_iff.1 hF
  have hG : Wn X {0, 1} G := .tri (Tri.of (rot_of_distTriang _ H)) (Wn.mono (by simp) hF') (Wn.shift (J := {0, 1}) 1 (by simp) hE')
  obtain ⟨G₁, Q, ⟨a, q, d, H₁⟩, h1, h2⟩ := hX.dec 1 hG
  have h1' : Wn X {1} G₁ := h1.mono (fun x hx => by rcases hx with ⟨rfl | rfl, hx⟩ <;> simp at hx ⊢)
  have h2' : Hrt X Q := hrt_iff.2 (h2.mono (fun x hx => by rcases hx with ⟨rfl | rfl, hx⟩ <;> simp at hx ⊢))
  obtain ⟨I, j, d', H₂⟩ := tri_cocone (g ≫ q)
  let o := someOctahedron' rfl H H₁ H₂
  have t : Tri E I G₁ := Tri.of o.mem
  have hI : Hrt X I := by
    refine hX.hrt_iff'.2 ⟨.tri t (hX.hrt_iff'.1 hE).1 (Wn.mono (J := Set.Ici 0) (by simp) h1'), ?_⟩
    exact .tri (Tri.of H₂).inv (Wn.shift (I := {0}) (J := Set.Iio 1) (-1) (by simp) (hrt_iff.1 h2')) (hX.hrt_iff'.1 hF).2
  have hK : Hrt X (G₁⟦(-1:ℤ)⟧) := hrt_iff.2 (Wn.shift (I := {1}) (-1) (by simp) h1')
  exact ⟨G₁⟦(-1:ℤ)⟧, I, Q, _, _, _, j, g ≫ q, d', inv_rot_of_distTriang _ o.mem, H₂, o.comm₁, hK, hI, h2'⟩

/-- M5 (a) -/
theorem m5a : M5a C B := by
  intro X Y hX hY hI i
  have hYi := hI.2 _ (up_gen Y i)
  obtain ⟨D, E₂, t, hD, hE⟩ := hX.dec 1 (up_iff.1 hYi)
  have hD1 : Up X 1 D := Wn.mono (J := Set.Ici 1) Set.inter_subset_right hD
  have hE2 : Hrt X E₂ := hrt_iff.2 (hE.mono fun x hx => by have := Set.mem_Ici.1 hx.1; have := Set.mem_Iio.1 hx.2; exact Set.mem_singleton_iff.2 (by omega))
  obtain ⟨f, g, d, H⟩ := t
  by_cases hf : f = 0
  · left
    have h0 : IsZero D := by
      obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₁ _ H (𝟙 _) (by dsimp; rw [hf]; simp)
      rw [hX.hzUL (a := 1) (b := 1) le_rfl (Up.mono (by norm_num) ((up_shift (a := 1) (b := 2) 1 (by norm_num)).2 hD1)) (hX.hrt_iff'.1 hE2).2 s, zero_comp] at hs
      exact (isZero_shift 1).1 ((IsZero.iff_id_eq_zero _).2 hs)
    obtain ⟨e⟩ := (Tri.of H).iso₂₃ h0
    exact ExtCl.iso hE2 e
  · right
    have h1 : Up Y 0 (E₂⟦(-1:ℤ)⟧) := hY.cocone_up i (hI.1 _ hD1) f hf (inv_rot_of_distTriang _ H)
    have h2 : Up X 1 E₂ := (up_shift (-1) (by norm_num)).1 (hI.2 _ h1)
    obtain ⟨e⟩ := (Tri.of H).iso₁₂ (hX.zeroUL le_rfl h2 (hX.hrt_iff'.1 hE2).2)
    have hYi1 : Up X 1 (Y i) := ExtCl.iso hD1 e.symm
    obtain ⟨D', E', t', hD', hE'⟩ := hX.dec 2 (up_iff.1 hYi1)
    have hD2 : Up X 2 D' := Wn.mono (J := Set.Ici 2) Set.inter_subset_right hD'
    have hE1 : Wn X {1} E' := hE'.mono fun x hx => by have := Set.mem_Ici.1 hx.1; have := Set.mem_Iio.1 hx.2; exact Set.mem_singleton_iff.2 (by omega)
    have h3 : Up Y 1 D' := (up_shift (-1) (by norm_num)).1 (hI.1 _ ((up_shift (-1) (by norm_num)).2 hD2))
    have h4 : IsZero D' := t'.zero₁ (hY.hzUL le_rfl h3 (lo_gen Y i))
      (hX.hzUL (a := 3) (b := 2) (by norm_num) ((up_shift 1 (by norm_num)).2 hD2) (Wn.mono (J := Set.Iio 2) (by simp) hE1))
    obtain ⟨e'⟩ := t'.iso₂₃ h4
    exact ⟨E'⟦(-1:ℤ)⟧, hrt_iff.2 (Wn.shift (-1) (by simp) hE1), ⟨e' ≪≫ (shiftNegShift E' (1:ℤ)).symm⟩⟩

/-- a nonzero object of the heart has a nonzero map to some `X k` -/
theorem SMC.exists_map (_hX : SMC X) {E : C} (hE : Hrt X E) (h0 : ¬ IsZero E) : ∃ k, ∃ f : E ⟶ X k, f ≠ 0 := by
  by_contra h
  push Not at h
  exact h0 (HZ.self (ExtCl.hzR (fun _ ⟨i, ⟨e⟩⟩ => HZ.isoR (h i) e) hE))

theorem m1e_aux (hX : SMC X) (hY : SMC Y) (h : ∀ E, Up X 0 E ↔ Up Y 0 E) (i : B) : ∃ j, Nonempty (X i ≅ Y j) := by
  have hU1 : ∀ E, Up X 1 E → Up Y 1 E := fun E hE => (up_shift (-1) (by norm_num)).1 ((h _).1 ((up_shift (-1) (by norm_num)).2 hE))
  have hU2 : ∀ E, Up Y 1 E → Up X 1 E := fun E hE => (up_shift (-1) (by norm_num)).1 ((h _).2 ((up_shift (-1) (by norm_num)).2 hE))
  have hL : ∀ E, Lo X 1 E → Lo Y 1 E := fun E hE => (hY.m1b' 1 E).2 fun j n hn => hX.hzUL le_rfl (hU2 _ (Wn.gen (I := Set.Ici 1) j hn)) hE
  have hL' : ∀ E, Lo Y 1 E → Lo X 1 E := fun E hE => (hX.m1b' 1 E).2 fun j n hn => hY.hzUL le_rfl (hU1 _ (Wn.gen (I := Set.Ici 1) j hn)) hE
  have hXi : Hrt Y (X i) := hY.hrt_iff'.2 ⟨(h _).1 (up_gen X i), hL _ (lo_gen X i)⟩
  obtain ⟨j, f, hf⟩ := hY.exists_map hXi (hX.nz i)
  obtain ⟨K, a, d, H⟩ := tri_cocone f
  have hK : Up X 0 K := (h _).2 (hY.cocone_up j ((h _).1 (up_gen X i)) f hf H)
  have hYj : Lo X 1 (Y j) := hL' _ (lo_gen Y j)
  refine ⟨j, ?_⟩
  by_cases ha : a = 0
  · refine (Tri.of H).iso₂₃ ?_
    obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₁ _ H (𝟙 _) (by dsimp; rw [ha]; simp)
    rw [hX.hzUL (a := 1) (b := 1) le_rfl ((up_shift 1 (by norm_num)).2 hK) hYj s, zero_comp] at hs
    exact (isZero_shift 1).1 ((IsZero.iff_id_eq_zero _).2 hs)
  · exfalso
    have h1 : Up X 0 ((Y j)⟦(-1:ℤ)⟧) := hX.cocone_up i hK a ha (inv_rot_of_distTriang _ H)
    exact hY.nz j (hX.zeroUL le_rfl ((up_shift (-1) (by norm_num)).1 h1) hYj)

/-- M1 (e) -/
theorem m1e : M1e C B := by
  intro X Y hX hY h
  choose π hπ using m1e_aux hX hY h
  choose ρ hρ using m1e_aux hY hX fun E => (h E).symm
  have inj : ∀ {Z : B → C}, SMC Z → ∀ {i j}, Nonempty (Z i ≅ Z j) → i = j := by
    rintro Z hZ i j ⟨e⟩
    by_contra hne
    exact hZ.nz i ((IsZero.iff_id_eq_zero _).2 (by rw [← e.hom_inv_id, hZ.orth i j hne e.hom, zero_comp]))
  refine ⟨⟨π, ρ, fun i => ?_, fun j => ?_⟩, hπ⟩
  · obtain ⟨e⟩ := hπ i; obtain ⟨e'⟩ := hρ (π i)
    exact (inj hX ⟨e ≪≫ e'⟩).symm
  · obtain ⟨e⟩ := hρ j; obtain ⟨e'⟩ := hπ (ρ j)
    exact (inj hY ⟨e ≪≫ e'⟩).symm

end Octa

end Smc

end SMCD

end

section

namespace SMCD

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

open scoped ZeroObject

set_option linter.unusedSectionVars false

universe v u w

section Smc

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w} {X Y : B → C} {k : B}

/-- a space with `finrank = 1` is spanned by each nonzero vector -/
theorem span1 {E F : C} (h : Module.finrank ℂ (E ⟶ F) = 1) {c : E ⟶ F} (hc : c ≠ 0) (f : E ⟶ F) : ∃ t : ℂ, f = t • c := by
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' _ hc).1 h f
  exact ⟨t, ht.symm⟩

theorem exists_ne {E F : C} (h : Module.finrank ℂ (E ⟶ F) = 1) : ∃ c : E ⟶ F, c ≠ 0 := by
  by_contra h1
  push Not at h1
  have : Subsingleton (E ⟶ F) := ⟨fun a b => by rw [h1 a, h1 b]⟩
  rw [Module.finrank_zero_of_subsingleton] at h
  exact zero_ne_one h

theorem fr1 {E F : C} {c : E ⟶ F} (hc : c ≠ 0) (h : ∀ f : E ⟶ F, ∃ t : ℂ, f = t • c) : Module.finrank ℂ (E ⟶ F) = 1 :=
  (finrank_eq_one_iff_of_nonzero' _ hc).2 fun f => by obtain ⟨t, ht⟩ := h f; exact ⟨t, ht.symm⟩

theorem hz_z0 {A D : C} : HZ A (D⟦(0:ℤ)⟧) ↔ HZ A D := ⟨fun H => H.isoR (sh0 D).symm, fun H => H.isoR (sh0 D)⟩

theorem finrank_shift [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (E F : C) (n : ℤ) : Module.finrank ℂ (E⟦n⟧ ⟶ F⟦n⟧) = Module.finrank ℂ (E ⟶ F) :=
  (LinearEquiv.finrank_eq (LinearEquiv.ofBijective ((shiftFunctor C n).mapLinearMap ℂ (X := E) (Y := F)) ⟨(shiftFunctor C n).map_injective, (shiftFunctor C n).map_surjective⟩)).symm

theorem finrank_iso {E F E' F' : C} (e : E ≅ E') (f : F ≅ F') : Module.finrank ℂ (E ⟶ F) = Module.finrank ℂ (E' ⟶ F') := (Linear.homCongr ℂ e f).finrank_eq

/-- `neg` and `orth` in one line -/
theorem SMC.hzle (hX : SMC X) {i j : B} {m : ℤ} (h : m < 0 ∨ m = 0 ∧ i ≠ j) : HZ (X i) ((X j)⟦m⟧) := by
  rcases h with h | ⟨rfl, h⟩
  · exact hX.neg i j m h
  · exact hz_z0.2 (hX.orth i j h)

section F

variable (hX : SMC X) (h : Fwd X k Y)

include hX h

theorem Fwd.tri {j : B} (hj : j ≠ k) : Nonempty (Y j ≅ X j) ∨ Tri (X k) (Y j) (X j) := by
  rcases h.2 j hj with ⟨-, h2⟩ | ⟨-, a, b, c, -, H⟩
  · exact .inl h2
  · exact .inr ⟨a, b, c, H⟩

theorem Fwd.hz0 {j : B} (hj : j ≠ k) : HZ (Y j) (X k) := by
  rcases h.2 j hj with ⟨-, ⟨e⟩⟩ | ⟨-, a, b, c, hc, H⟩
  · exact HZ.isoL (hX.orth j k hj) e
  · intro e
    by_cases h0 : a ≫ e = 0
    · obtain ⟨t, ht⟩ := Triangle.yoneda_exact₂ _ H e h0
      rw [ht, hX.orth j k hj t, comp_zero]
    · exfalso
      obtain ⟨s, hs⟩ := hX.scalar k (a ≫ e)
      have hs0 : s ≠ 0 := by rintro rfl; exact h0 (by rw [hs, zero_smul])
      have : IsSplitMono a := ⟨⟨s⁻¹ • e, by rw [Linear.comp_smul, hs, smul_smul, inv_mul_cancel₀ hs0, one_smul]⟩⟩
      exact hc (Triangle.mor₃_eq_zero_of_mono₁ _ H (by dsimp; infer_instance))

theorem Fwd.hzle0 {j : B} (hj : j ≠ k) {l : ℤ} (hl : l ≤ 0) : HZ (Y j) ((X k)⟦l⟧) := by
  rcases hl.lt_or_eq with hl | rfl
  · rcases h.tri hX hj with ⟨⟨e⟩⟩ | t
    · exact HZ.isoL (hX.neg j k l hl) e
    · exact t.hzL (hX.neg k k l hl) (hX.neg j k l hl)
  · exact hz_z0.2 (h.hz0 hX hj)

theorem Fwd.hz1 (hr : HZ (X k) ((X k)⟦(1:ℤ)⟧)) {j : B} (hj : j ≠ k) : HZ (Y j) ((X k)⟦(1:ℤ)⟧) := by
  rcases h.2 j hj with ⟨h1, ⟨e⟩⟩ | ⟨h1, a, b, c, hc, H⟩
  · exact HZ.isoL h1 e
  · intro e
    obtain ⟨t, ht⟩ := Triangle.yoneda_exact₂ _ H e (hr _)
    obtain ⟨s, rfl⟩ := span1 h1 hc t
    have h0 : b ≫ c = 0 := comp_distTriang_mor_zero₂₃ _ H
    rw [ht]
    exact (Linear.comp_smul _ _ _ _ _ _).trans (by rw [show (Triangle.mk a b c).mor₂ = b from rfl, h0, smul_zero])

theorem Fwd.hzk {j : B} (hj : j ≠ k) {l : ℤ} (hl : l ≤ 0) : HZ ((X k)⟦(1:ℤ)⟧) ((Y j)⟦l⟧) := by
  rcases h.tri hX hj with ⟨⟨e⟩⟩ | t
  · exact (hX.hzgen k j (by omega)).isoR (shi l e)
  · exact (t.shift l).hzR (hX.hzgen k k (by omega)) (hX.hzgen k j (by omega))

theorem Fwd.hzle (hr : HZ (X k) ((X k)⟦(1:ℤ)⟧)) {i j : B} {m : ℤ} (hm : m < 0 ∨ m = 0 ∧ i ≠ j) : HZ (Y i) ((Y j)⟦m⟧) := by
  obtain ⟨⟨ek⟩, -⟩ := id h
  have em : (Y k)⟦m⟧ ≅ (X k)⟦1 + m⟧ := shi m ek ≪≫ shc _ rfl
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi; subst hj
    have hm' : m < 0 := hm.resolve_right fun h => h.2 rfl
    exact (hX.hzgen _ _ (by omega)).iso ek em
  · subst hi
    exact (h.hzk hX hj (by omega)).isoL ek
  · subst hj
    refine HZ.isoR ?_ em
    by_cases h1 : m = 0
    · subst h1; exact h.hz1 hX hr hi
    · exact h.hzle0 hX hi (by omega)
  · have hXj : HZ (Y i) ((X j)⟦m⟧) := by
      rcases h.tri hX hi with ⟨⟨e⟩⟩ | t
      · exact (hX.hzle hm).isoL e
      · exact t.hzL (hX.hzle (hm.imp id fun h => ⟨h.1, Ne.symm hj⟩)) (hX.hzle hm)
    rcases h.tri hX hj with ⟨⟨e⟩⟩ | t
    · exact hXj.isoR (shi m e)
    · exact (t.shift m).hzR (h.hzle0 hX hi (by omega)) hXj

theorem Fwd.one [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (i : B) : Module.finrank ℂ (Y i ⟶ Y i) = 1 := by
  by_cases hi : i = k
  · subst hi
    obtain ⟨⟨e⟩, -⟩ := h
    rw [finrank_iso e e, finrank_shift]; exact hX.one i
  · rcases h.2 i hi with ⟨-, ⟨e⟩⟩ | ⟨-, a, b, c, hc, H⟩
    · rw [finrank_iso e e]; exact hX.one i
    · have hY : 𝟙 (Y i) ≠ 0 := by
        intro h0
        obtain ⟨e⟩ := (Tri.of (rot_of_distTriang _ H)).iso₂₃ ((IsZero.iff_id_eq_zero _).2 h0)
        have h1 : HZ (X i) (X i) := ((hz_z0.1 (hX.hzgen k i (by norm_num : (0:ℤ) < 1)))).isoL e
        exact hX.nz i h1.self
      refine fr1 hY fun f => ?_
      obtain ⟨t, ht⟩ := Triangle.yoneda_exact₂ _ H (f ≫ b) (by
        rw [← Category.assoc]; exact hX.orth k i (Ne.symm hi) _)
      obtain ⟨s, rfl⟩ := hX.scalar i t
      refine ⟨s, sub_eq_zero.1 ?_⟩
      obtain ⟨t', ht'⟩ := Triangle.coyoneda_exact₂ _ H (f - s • 𝟙 _) (by
        have h1 : f ≫ b = s • b := ht.trans (by rw [Linear.comp_smul]; exact congrArg (s • ·) (Category.comp_id b))
        change (f - s • 𝟙 _) ≫ b = 0
        rw [Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, h1, sub_self])
      rw [ht', h.hz0 hX hi t', zero_comp]

theorem Fwd.up_X (i : B) : Up Y (-1) (X i) := by
  by_cases hi : i = k
  · subst hi
    obtain ⟨⟨e⟩, -⟩ := h
    exact ExtCl.iso (Wn.gen (X := Y) (I := Set.Ici (-1)) i (Set.mem_Ici.2 le_rfl)) ((shiftShiftNeg (X i) (1:ℤ)).symm ≪≫ shi (-1) e.symm)
  · rcases h.tri hX hi with ⟨⟨e⟩⟩ | t
    · exact ExtCl.iso ((up_gen Y i).mono (by norm_num)) e.symm
    · refine ExtCl.tri t.rot ((up_gen Y i).mono (by norm_num)) ?_
      obtain ⟨⟨e⟩, -⟩ := h
      exact ExtCl.iso ((up_gen Y k).mono (by norm_num)) e.symm

theorem Fwd.smc [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (hr : HZ (X k) ((X k)⟦(1:ℤ)⟧)) : SMC Y where
  neg i j m hm := h.hzle hX hr (.inl hm)
  orth i j hij := hz_z0.1 (h.hzle hX hr (.inr ⟨rfl, hij⟩))
  one := h.one hX
  gen E := by
    obtain ⟨m, hm⟩ := hX.gen E
    exact ⟨m - 1, (isExtCl_up Y _).up_le (fun i n hn => Up.mono (by omega) ((up_shift (a := -1) (b := n - 1) n (by ring)).2 (h.up_X hX i))) hm⟩

theorem Fwd.y_up (i : B) : Up X 0 (Y i) := by
  by_cases hi : i = k
  · subst hi
    obtain ⟨⟨e⟩, -⟩ := h
    exact ExtCl.iso (Wn.gen (X := X) (I := Set.Ici 0) i (Set.mem_Ici.2 (by norm_num))) e
  · rcases h.tri hX hi with ⟨⟨e⟩⟩ | t
    · exact ExtCl.iso (up_gen X i) e
    · exact ExtCl.tri t (up_gen X k) (up_gen X i)

theorem Fwd.up_sub {E : C} (hE : Up Y 0 E) : Up X 0 E ∧ HZ E (X k) := by
  refine ⟨(isExtCl_up X 0).up_le (fun i n hn => Up.mono (a := n) hn ((up_shift n (by ring)).2 (h.y_up hX i))) hE, ExtCl.hzL ?_ hE⟩
  rintro E ⟨i, n, hn, ⟨e⟩⟩
  refine HZ.isoL ?_ e
  refine ((hz_sh (n := n) (a := -n) (b := 0) (by ring)).2 ?_).isoR (sh0 _).symm
  by_cases hi : i = k
  · subst hi
    obtain ⟨⟨e⟩, -⟩ := h
    exact (hX.hzgen i i (by omega)).isoL e
  · exact h.hzle0 hX hi (by omega)

theorem Fwd.up_iff [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (hr : HZ (X k) ((X k)⟦(1:ℤ)⟧)) (E : C) : Up Y 0 E ↔ Up X 0 E ∧ HZ E (X k) := by
  refine ⟨h.up_sub hX, fun ⟨h1, h2⟩ => ((h.smc hX hr).m1b 0 E).2 fun i n hn => ?_⟩
  have h3 := (hX.m1b 0 E).1 h1
  by_cases hi : i = k
  · subst hi
    obtain ⟨⟨e⟩, -⟩ := h
    refine HZ.isoR ?_ (shi n e ≪≫ shc _ rfl)
    by_cases hn1 : 1 + n = 0
    · rw [hn1]; exact hz_z0.2 h2
    · exact h3 i _ (by omega)
  · rcases h.tri hX hi with ⟨⟨e⟩⟩ | t
    · exact (h3 i n hn : HZ _ _).isoR (shi n e)
    · exact (t.shift n).hzR (h3 k n hn) (h3 i n hn)

theorem Fwd.bwd [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] : Bwd Y k X := by
  obtain ⟨⟨e⟩, h2⟩ := id h
  refine ⟨⟨(shiftShiftNeg (X k) (1:ℤ)).symm ≪≫ shi (-1) e.symm⟩, fun j hj => ?_⟩
  rcases h2 j hj with ⟨h1, ⟨e'⟩⟩ | ⟨h1, a, b, c, hc, H⟩
  · exact .inl ⟨((hz_shift (1:ℤ)).2 (hX.orth k j (Ne.symm hj))).iso e (shi 1 e'), ⟨e'.symm⟩⟩
  · right
    have ha : a ≠ 0 := by
      rintro rfl
      obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₁ _ H (𝟙 _) (by dsimp; simp)
      rw [hz_z0.1 (hX.hzgen k j (by norm_num : (0:ℤ) < 1)) s, zero_comp] at hs
      exact hX.nz k ((isZero_shift 1).1 ((IsZero.iff_id_eq_zero _).2 hs))
    have ha1 : e.hom ≫ (-a⟦(1:ℤ)⟧') ≠ 0 := by
      intro h0
      rw [← cancel_epi e.inv, comp_zero, Iso.inv_hom_id_assoc, neg_eq_zero, Functor.map_eq_zero_iff] at h0
      exact ha h0
    have H' := tri_isoT (rot_of_distTriang _ H) (Iso.refl _) (Iso.refl _) e
    refine ⟨fr1 ha1 fun f => ?_, b, c ≫ e.inv, e.hom ≫ (-a⟦(1:ℤ)⟧'), ha1, ?_⟩
    · obtain ⟨g, hg⟩ := (shiftFunctor C (1:ℤ)).map_surjective (e.inv ≫ f)
      obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₂ _ H g (hX.orth k j (Ne.symm hj) _)
      obtain ⟨s, rfl⟩ := hX.scalar k t
      have hg' : g = s • a := ht.trans (by rw [Linear.smul_comp, Category.id_comp]; rfl)
      refine ⟨-s, ?_⟩
      rw [← cancel_epi e.inv, ← hg, hg', Functor.map_smul, Linear.comp_smul, Iso.inv_hom_id_assoc, smul_neg, neg_smul, neg_neg]
    · simpa using H'

end F

section F

variable (hX : SMC X) (h : Bwd X k Y)

include hX h

theorem Bwd.tri {j : B} (hj : j ≠ k) : Nonempty (Y j ≅ X j) ∨ Tri (X j) (Y j) (X k) := by
  rcases h.2 j hj with ⟨-, h2⟩ | ⟨-, a, b, c, -, H⟩
  · exact .inl h2
  · exact .inr ⟨a, b, c, H⟩

theorem Bwd.hz0 {j : B} (hj : j ≠ k) : HZ (X k) (Y j) := by
  rcases h.2 j hj with ⟨-, ⟨e⟩⟩ | ⟨-, a, b, c, hc, H⟩
  · exact HZ.isoR (hX.orth k j (Ne.symm hj)) e
  · intro e
    by_cases h0 : e ≫ b = 0
    · obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₂ _ H e h0
      rw [ht, hX.orth k j (Ne.symm hj) t, zero_comp]
    · exfalso
      obtain ⟨s, hs⟩ := hX.scalar k (e ≫ b)
      have hs0 : s ≠ 0 := by rintro rfl; exact h0 (by rw [hs, zero_smul])
      have : IsSplitEpi b := ⟨⟨s⁻¹ • e, by rw [Linear.smul_comp, hs, smul_smul, inv_mul_cancel₀ hs0, one_smul]⟩⟩
      exact hc (Triangle.mor₃_eq_zero_of_epi₂ _ H (by dsimp; infer_instance))

/-- maps `X k ⟶ Y j[l]`, `l ≤ 0` -/
theorem Bwd.hzle0 {j : B} (hj : j ≠ k) {l : ℤ} (hl : l ≤ 0) : HZ (X k) ((Y j)⟦l⟧) := by
  rcases hl.lt_or_eq with hl | rfl
  · rcases h.tri hX hj with ⟨⟨e⟩⟩ | t
    · exact HZ.isoR (hX.neg k j l hl) (shi l e)
    · exact (t.shift l).hzR (hX.neg k j l hl) (hX.neg k k l hl)
  · exact hz_z0.2 (h.hz0 hX hj)

theorem Bwd.hz1 (hr : HZ (X k) ((X k)⟦(1:ℤ)⟧)) {j : B} (hj : j ≠ k) : HZ ((X k)⟦(-1:ℤ)⟧) (Y j) := by
  have h' : HZ (X k) ((Y j)⟦(1:ℤ)⟧) := by
    rcases h.2 j hj with ⟨h1, ⟨e⟩⟩ | ⟨h1, a, b, c, hc, H⟩
    · exact HZ.isoR h1 (shi 1 e)
    · intro e
      obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₁ _ (rot_of_distTriang _ H) e (hr _)
      obtain ⟨s, rfl⟩ := span1 h1 hc t
      have h0 : c ≫ a⟦(1:ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ H
      rw [ht]
      change (s • c) ≫ (-a⟦(1:ℤ)⟧') = 0
      rw [Linear.smul_comp, Preadditive.comp_neg, h0, neg_zero, smul_zero]
  exact HZ.isoR ((hz_shift (-1:ℤ)).2 h') (shiftShiftNeg (Y j) (1:ℤ)).symm

theorem Bwd.hzle (hr : HZ (X k) ((X k)⟦(1:ℤ)⟧)) {i j : B} {m : ℤ} (hm : m < 0 ∨ m = 0 ∧ i ≠ j) : HZ (Y i) ((Y j)⟦m⟧) := by
  obtain ⟨⟨ek⟩, -⟩ := id h
  have em : (Y k)⟦m⟧ ≅ (X k)⟦-1 + m⟧ := shi m ek ≪≫ shc _ rfl
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi; subst hj
    have hm' : m < 0 := hm.resolve_right fun h => h.2 rfl
    exact (hX.hzgen _ _ (by omega)).iso ek em
  · subst hi
    refine HZ.isoL ?_ ek
    by_cases h1 : m = 0
    · subst h1; exact hz_z0.2 (h.hz1 hX hr hj)
    · exact (hz_sh (A := X i) (D := Y j) (n := -1) (a := m + 1) (b := m) (by ring)).2 (h.hzle0 hX hj (by omega))
  · subst hj
    refine HZ.isoR ?_ em
    rcases h.tri hX hi with ⟨⟨e⟩⟩ | t
    · exact (hX.hzle (.inl (by omega))).isoL e
    · exact t.hzL (hX.hzle (.inl (by omega))) (hX.hzle (.inl (by omega)))
  · have hXj : HZ (X i) ((Y j)⟦m⟧) := by
      rcases h.tri hX hj with ⟨⟨e⟩⟩ | t
      · exact (hX.hzle hm).isoR (shi m e)
      · exact (t.shift m).hzR (hX.hzle hm) (hX.hzle (hm.imp id fun h => ⟨h.1, hi⟩))
    rcases h.tri hX hi with ⟨⟨e⟩⟩ | t
    · exact hXj.isoL e
    · exact t.hzL hXj (h.hzle0 hX hj (by omega))

theorem Bwd.one [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (i : B) : Module.finrank ℂ (Y i ⟶ Y i) = 1 := by
  by_cases hi : i = k
  · subst hi
    obtain ⟨⟨e⟩, -⟩ := h
    rw [finrank_iso e e, finrank_shift]; exact hX.one i
  · rcases h.2 i hi with ⟨-, ⟨e⟩⟩ | ⟨-, a, b, c, hc, H⟩
    · rw [finrank_iso e e]; exact hX.one i
    · have hY : 𝟙 (Y i) ≠ 0 := by
        intro h0
        obtain ⟨e⟩ := (Tri.of (rot_of_distTriang _ H)).iso₂₃ ((IsZero.iff_id_eq_zero _).2 h0)
        have h1 : HZ (X k) (X k) := (hz_z0.1 (hX.hzgen i k (by norm_num : (0:ℤ) < 1))).isoL e
        exact hX.nz k h1.self
      refine fr1 hY fun f => ?_
      obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₂ _ H (a ≫ f) (by
        rw [Category.assoc]; exact hX.orth i k hi _)
      obtain ⟨s, rfl⟩ := hX.scalar i t
      refine ⟨s, sub_eq_zero.1 ?_⟩
      obtain ⟨t', ht'⟩ := Triangle.yoneda_exact₂ _ H (f - s • 𝟙 _) (by
        have h1 : a ≫ f = s • a := ht.trans (by rw [Linear.smul_comp]; exact congrArg (s • ·) (Category.id_comp a))
        change a ≫ (f - s • 𝟙 _) = 0
        rw [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, h1, sub_self])
      rw [ht', h.hz0 hX hi t', comp_zero]

theorem Bwd.up_X (i : B) : Up Y 0 (X i) := by
  by_cases hi : i = k
  · subst hi
    obtain ⟨⟨e⟩, -⟩ := h
    exact ExtCl.iso (Wn.gen (X := Y) (I := Set.Ici 0) i (Set.mem_Ici.2 (by norm_num : (0:ℤ) ≤ 1))) ((shiftNegShift (X i) (1:ℤ)).symm ≪≫ shi 1 e.symm)
  · rcases h.tri hX hi with ⟨⟨e⟩⟩ | t
    · exact ExtCl.iso (up_gen Y i) e.symm
    · obtain ⟨⟨e⟩, -⟩ := h
      exact ExtCl.tri t.inv (ExtCl.iso (up_gen Y k) e.symm) (up_gen Y i)

theorem Bwd.smc [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (hr : HZ (X k) ((X k)⟦(1:ℤ)⟧)) : SMC Y where
  neg i j m hm := h.hzle hX hr (.inl hm)
  orth i j hij := hz_z0.1 (h.hzle hX hr (.inr ⟨rfl, hij⟩))
  one := h.one hX
  gen E := by
    obtain ⟨m, hm⟩ := hX.gen E
    exact ⟨m, (isExtCl_up Y _).up_le (fun i n hn => Up.mono hn ((up_shift n (by ring)).2 (h.up_X hX i))) hm⟩

theorem Bwd.y_lo (i : B) : Lo X 1 (Y i) := by
  by_cases hi : i = k
  · subst hi
    obtain ⟨⟨e⟩, -⟩ := h
    exact ExtCl.iso (Wn.gen (X := X) (I := Set.Iio 1) i (Set.mem_Iio.2 (by norm_num))) e
  · rcases h.tri hX hi with ⟨⟨e⟩⟩ | t
    · exact ExtCl.iso (lo_gen X i) e
    · exact ExtCl.tri t (lo_gen X i) (lo_gen X k)

theorem Bwd.lo_sub {E : C} (hE : Lo Y 1 E) : Lo X 1 E ∧ HZ (X k) E := by
  refine ⟨((isExtCl_lo X 1) E).1 (ExtCl.bind (fun F ⟨i, n, hn, ⟨e⟩⟩ => .base (ExtCl.iso (Lo.mono (a := 1 + n) (by omega) ((lo_shift n rfl).2 (h.y_lo hX i))) e)) hE), ExtCl.hzR ?_ hE⟩
  rintro E ⟨i, n, hn, ⟨e⟩⟩
  refine HZ.isoR ?_ e
  by_cases hi : i = k
  · subst hi
    obtain ⟨⟨e⟩, -⟩ := h
    exact HZ.isoR (hX.neg i i (-1 + n) (by omega)) (shi n e ≪≫ shc _ rfl)
  · exact h.hzle0 hX hi (by omega)

theorem Bwd.lo_iff [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (hr : HZ (X k) ((X k)⟦(1:ℤ)⟧)) (E : C) : Lo Y 1 E ↔ Lo X 1 E ∧ HZ (X k) E := by
  refine ⟨h.lo_sub hX, fun ⟨h1, h2⟩ => ((h.smc hX hr).m1b' 1 E).2 fun i n hn => ?_⟩
  have h3 := (hX.m1b' 1 E).1 h1
  by_cases hi : i = k
  · subst hi
    obtain ⟨⟨e⟩, -⟩ := h
    refine HZ.isoL ?_ (shi n e ≪≫ shc _ rfl)
    by_cases hn1 : -1 + n = 0
    · rw [hn1]; exact HZ.isoL h2 (sh0 _)
    · exact h3 i _ (by omega)
  · rcases h.tri hX hi with ⟨⟨e⟩⟩ | t
    · exact HZ.isoL (h3 i n hn) (shi n e)
    · exact (t.shift n).hzL (h3 i n hn) (h3 k n hn)

theorem Bwd.fwd : Fwd Y k X := by
  obtain ⟨⟨e⟩, h2⟩ := id h
  let w : X k ≅ (Y k)⟦(1:ℤ)⟧ := (shiftNegShift (X k) (1:ℤ)).symm ≪≫ shi 1 e.symm
  refine ⟨⟨w⟩, fun j hj => ?_⟩
  rcases h2 j hj with ⟨h1, ⟨e'⟩⟩ | ⟨h1, a, b, c, hc, H⟩
  · exact .inl ⟨HZ.iso (hX.orth j k hj) e' w.symm, ⟨e'.symm⟩⟩
  · right
    have hb : b ≠ 0 := by
      rintro rfl
      obtain ⟨s, hs⟩ := Triangle.yoneda_exact₃ _ H (𝟙 _) (by dsimp; simp)
      rw [hz_z0.1 (hX.hzgen j k (by norm_num : (0:ℤ) < 1)) s, comp_zero] at hs
      exact hX.nz k ((IsZero.iff_id_eq_zero _).2 hs)
    have hb1 : b ≫ w.hom ≠ 0 := by
      intro h0
      rw [← cancel_mono w.inv, zero_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h0
      exact hb h0
    have H' := tri_isoT (inv_rot_of_distTriang _ H) e (Iso.refl _) (Iso.refl _)
    refine ⟨fr1 hb1 fun f => ?_, e.hom ≫ (-c⟦(-1:ℤ)⟧' ≫ (shiftEquiv C (1:ℤ)).unitIso.inv.app (X j)), a, b ≫ w.hom, hb1, ?_⟩
    · obtain ⟨t, ht⟩ := Triangle.yoneda_exact₂ _ H (f ≫ w.inv) (hX.orth j k hj _)
      obtain ⟨s, rfl⟩ := hX.scalar k t
      refine ⟨s, ?_⟩
      rw [← cancel_mono w.inv, ht, Linear.comp_smul, Linear.smul_comp, Category.assoc, Iso.hom_inv_id]
      rfl
    · refine isomorphic_distinguished _ H' _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
      · dsimp; simp only [Category.comp_id, Category.id_comp]
      · dsimp; simp
      · dsimp [w, shi]; simp; exact (Category.assoc _ _ _).symm

end F

theorem m2f [IsTriangulated C] : M2f C B := by
  intro _ X k hX hr
  refine ⟨fun h => ?_, fun Y hY => ⟨hY.smc hX hr, fun E => hY.up_iff hX hr E, hY.bwd hX⟩⟩
  have : ∀ j, ∃ Z : C, (j = k → Nonempty (Z ≅ (X k)⟦(1:ℤ)⟧)) ∧ (j ≠ k → ((∀ f : X j ⟶ (X k)⟦(1:ℤ)⟧, f = 0) ∧ Nonempty (Z ≅ X j)) ∨ (Module.finrank ℂ (X j ⟶ (X k)⟦(1:ℤ)⟧) = 1 ∧
      ∃ (a : X k ⟶ Z) (b : Z ⟶ X j) (c : X j ⟶ (X k)⟦(1:ℤ)⟧), c ≠ 0 ∧ Triangle.mk a b c ∈ distTriang C)) := by
    intro j
    by_cases hj : j = k
    · exact ⟨_, fun _ => ⟨Iso.refl _⟩, fun h => absurd hj h⟩
    · rcases h j hj with h1 | h1
      · exact ⟨X j, fun h => absurd h hj, fun _ => .inl ⟨h1, ⟨Iso.refl _⟩⟩⟩
      · obtain ⟨c, hc⟩ := exists_ne h1
        obtain ⟨Z, a, b, H⟩ := distinguished_cocone_triangle₂ c
        exact ⟨Z, fun h => absurd h hj, fun _ => .inr ⟨h1, a, b, c, hc, H⟩⟩
  choose Y h1 h2 using this
  exact ⟨Y, h1 k rfl, h2⟩

theorem m2b [IsTriangulated C] : M2b C B := by
  intro _ X k hX hr
  refine ⟨fun h => ?_, fun Y hY => ⟨hY.smc hX hr, fun E => hY.lo_iff hX hr E, hY.fwd hX⟩⟩
  have : ∀ j, ∃ Z : C, (j = k → Nonempty (Z ≅ (X k)⟦(-1:ℤ)⟧)) ∧ (j ≠ k → ((∀ f : X k ⟶ (X j)⟦(1:ℤ)⟧, f = 0) ∧ Nonempty (Z ≅ X j)) ∨ (Module.finrank ℂ (X k ⟶ (X j)⟦(1:ℤ)⟧) = 1 ∧
      ∃ (a : X j ⟶ Z) (b : Z ⟶ X k) (c : X k ⟶ (X j)⟦(1:ℤ)⟧), c ≠ 0 ∧ Triangle.mk a b c ∈ distTriang C)) := by
    intro j
    by_cases hj : j = k
    · exact ⟨_, fun _ => ⟨Iso.refl _⟩, fun h => absurd hj h⟩
    · rcases h j hj with h1 | h1
      · exact ⟨X j, fun h => absurd h hj, fun _ => .inl ⟨h1, ⟨Iso.refl _⟩⟩⟩
      · obtain ⟨c, hc⟩ := exists_ne h1
        obtain ⟨Z, a, b, H⟩ := distinguished_cocone_triangle₂ c
        exact ⟨Z, fun h => absurd h hj, fun _ => .inr ⟨h1, a, b, c, hc, H⟩⟩
  choose Y h1 h2 using this
  exact ⟨Y, h1 k rfl, h2⟩

end Smc

end SMCD

end

section

namespace SMCD

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

open scoped ZeroObject

set_option linter.unusedSectionVars false

universe v u w

section Smc

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type w}

section Add

variable {G : Type*} [AddCommGroup G] {ξ : C → G} (hξ : Addv ξ)

include hξ

theorem Addv.tri {A E D : C} (t : Tri A E D) : ξ E = ξ A + ξ D := by
  obtain ⟨f, g, h, H⟩ := t
  exact hξ _ H

theorem Addv.zero {E : C} (h : IsZero E) : ξ E = 0 := by
  have := hξ.tri (tri_zero_right (Iso.refl E) h)
  simpa using this

theorem Addv.iso {E F : C} (e : E ≅ F) : ξ E = ξ F := by
  have := hξ.tri (tri_zero_right e (isZero_zero C))
  rw [hξ.zero (isZero_zero C), add_zero] at this
  exact this.symm

theorem Addv.sh (E : C) : ξ (E⟦(1:ℤ)⟧) = -ξ E := by
  have := hξ.tri (Tri.of (contractible_distinguished₂ E))
  rw [show ξ (Triangle.mk (0 : E ⟶ 0) 0 (𝟙 (E⟦1⟧))).obj₁ = ξ E from rfl] at this
  have h0 : ξ (0 : C) = 0 := hξ.zero (isZero_zero C)
  exact eq_neg_of_add_eq_zero_right (this.symm.trans h0)

theorem Addv.sh' (E : C) (n : ℤ) : ξ (E⟦n⟧) = ξ E ∨ ξ (E⟦n⟧) = -ξ E := by
  induction n using Int.induction_on with
  | zero => exact .inl (hξ.iso (sh0 E))
  | succ n ih =>
    have h1 := hξ.iso (shc E (rfl : (n:ℤ) + 1 = n + 1))
    rw [hξ.sh] at h1
    rcases ih with h | h
    · exact .inr (by rw [← h1, h])
    · exact .inl (by rw [← h1, h, neg_neg])
  | pred n ih =>
    have h1 := hξ.iso (shc E (by ring : (-(n:ℤ) - 1) + 1 = -n))
    rw [hξ.sh] at h1
    have h2 : ξ (E⟦-(n:ℤ) - 1⟧) = -ξ (E⟦-(n:ℤ)⟧) := by rw [← h1, neg_neg]
    rcases ih with h | h
    · exact .inr (by rw [h2, h])
    · exact .inl (by rw [h2, h, neg_neg])

end Add

/-- an additive function that is positive on the simple objects is positive on the heart -/
theorem Addv.pos {ξ : C → ℝ} (hξ : Addv ξ) {X : B → C} (h : ∀ i, 0 < ξ (X i)) {E : C} (hE : Hrt X E) : IsZero E ∨ 0 < ξ E := by
  refine ExtCl.ind (R := fun E => IsZero E ∨ 0 < ξ E) (fun _ => .inl) (fun E ⟨i, ⟨e⟩⟩ => .inr (by rw [hξ.iso e]; exact h i)) ?_ hE
  rintro A E D t (hA | hA) (hD | hD)
  · obtain ⟨e⟩ := t.iso₁₂ hD
    exact .inl (hA.of_iso e.symm)
  · exact .inr (by rw [hξ.tri t, hξ.zero hA, zero_add]; exact hD)
  · exact .inr (by rw [hξ.tri t, hξ.zero hD, add_zero]; exact hA)
  · exact .inr (by rw [hξ.tri t]; exact add_pos hA hD)

theorem cls_add : Addv (cls : C → K0 C) := fun t ht => by
  have h : (FreeAbelianGroup.of t.obj₂ - FreeAbelianGroup.of t.obj₁ - FreeAbelianGroup.of t.obj₃ : FreeAbelianGroup C) ∈ Rel C := AddSubgroup.subset_closure ⟨t, ht, rfl⟩
  have h1 := (QuotientAddGroup.eq_zero_iff _).2 h
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h1
  exact h1

theorem k0_span {S : AddSubgroup (K0 C)} (h : ∀ E : C, cls E ∈ S) (x : K0 C) : x ∈ S := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction y using FreeAbelianGroup.induction_on with
  | zero => exact S.zero_mem
  | of E => exact h E
  | neg E _ => exact S.neg_mem (h E)
  | add a b ha hb => exact S.add_mem ha hb

variable [Linear ℂ C] {X Y Y' : B → C}

/-- the classes of the `X i` generate `K_0(C)` -/
theorem SMC.gen_cls (hX : SMC X) (S : AddSubgroup (K0 C)) (h : ∀ i, cls (X i) ∈ S) (E : C) : cls E ∈ S := by
  obtain ⟨m, hm⟩ := hX.gen E
  refine ExtCl.ind (R := fun E => cls E ∈ S) (fun E hE => by rw [cls_add.zero hE]; exact S.zero_mem) ?_ (fun A E D t h1 h2 => by rw [cls_add.tri t]; exact S.add_mem h1 h2) hm
  rintro E ⟨i, n, -, ⟨e⟩⟩
  rw [cls_add.iso e]
  rcases cls_add.sh' (X i) n with h1 | h1 <;> rw [h1]
  · exact h i
  · exact S.neg_mem (h i)

/-- M1 (d) -/
theorem m1d : M1d C B := by
  intro _ b X hX
  have := Module.Finite.of_basis b
  let F : K0 C →ₗ[ℤ] K0 C := b.constr ℤ fun i => cls (X i)
  have hF : Function.Surjective F := fun x => k0_span (S := F.toAddMonoidHom.range) (fun E => hX.gen_cls F.toAddMonoidHom.range (fun i => ⟨b i, b.constr_basis ℤ _ i⟩) E) x
  exact ⟨b.map (LinearEquiv.ofBijective F (OrzechProperty.bijective_of_surjective_endomorphism F hF)), fun i => by simp [F]⟩

section Octa

variable [IsTriangulated C]

/-- M3 -/
theorem m3 : M3 C B := by
  intro X U hX hU h1 h2 ⟨E, hE, hE'⟩
  have key : ∀ k, ¬ U (X k) → ∀ E, U E → HZ E (X k) := by
    intro k hk E hE f
    by_contra hf
    obtain ⟨K, a, d, H⟩ := tri_cocone f
    have hK : Up X 0 K := hX.cocone_up k (h2 E hE) f hf H
    exact hk (hU.tri (Tri.of H).rot hE (h1 _ ((up_shift 1 (by norm_num)).2 hK)))
  refine ⟨?_, fun k hk => ⟨key k hk, ?_⟩⟩
  · by_contra h
    push Not at h
    refine hE' (hU.up_le (fun i n hn => ?_) hE)
    rcases hn.lt_or_eq with hn | rfl
    · exact h1 _ (Wn.gen (I := Set.Ici 1) i (Set.mem_Ici.2 (by omega)))
    · exact hU.iso (sh0 _) (h i)
  · intro _ hr Y hY E hE
    exact (hY.up_iff hX hr E).2 ⟨h2 E hE, key k hk E hE⟩

theorem hrt_up {E : C} (h : Hrt X E) : Up X 0 E := up_iff.2 (Wn.mono (by simp) (hrt_iff.1 h))

theorem hrt_lo {E : C} (h : Hrt X E) : Lo X 1 E := lo_iff.2 (Wn.mono (by simp) (hrt_iff.1 h))

theorem up_le_up {m : ℤ} (h : ∀ i, Up Y m (X i)) {E : C} (hE : Up X 0 E) : Up Y m E :=
  (isExtCl_up Y m).up_le (fun i n hn => Up.mono (a := m + n) (by omega) ((up_shift n rfl).2 (h i))) hE

/-- M5 (b) -/
theorem m5b : M5b C B := by
  intro _ X Y Y' hX hY hI k hr
  constructor
  · intro hk hF
    exact ⟨fun E hE => (hF.up_iff hY hr E).2 ⟨hI.1 E hE, hX.hzUL le_rfl hE (hrt_lo hk)⟩, fun E hE => hI.2 E (hF.up_sub hY hE).1⟩
  · rintro ⟨F, hF, ⟨e⟩⟩ hB
    have hY' := hB.smc hY hr
    refine ⟨fun E hE => ((hB.fwd hY).up_sub hY' (hI.1 E hE)).1, fun _ => up_le_up fun i => ?_⟩
    by_cases hi : i = k
    · subst hi
      obtain ⟨⟨e'⟩, -⟩ := hB
      exact ExtCl.iso (hrt_up hF) (e' ≪≫ shi (-1) e ≪≫ shiftShiftNeg F (1:ℤ))
    · rcases hB.tri hY hi with ⟨⟨e'⟩⟩ | t
      · exact ExtCl.iso (hI.2 _ (up_gen Y i)) e'
      · exact .tri t (hI.2 _ (up_gen Y i)) (hI.2 _ (up_gen Y k))

/-- M5 (c) -/
theorem m5c : M5c C B := by
  intro X Y Y' hX hY hI k hF hI'
  rcases m5a X Y hX hY hI k with h | ⟨F, hF', ⟨e⟩⟩
  · exact h
  · exfalso
    have h1 : Up X 1 (Y k) := ExtCl.iso ((up_shift 1 (by norm_num)).2 (hrt_up hF')) e
    exact hY.nz k ((hF.up_sub hY (hI'.1 _ h1)).2.self)

/-- M6 -/
theorem m6_aux (_hX : SMC X) (hY : SMC Y) (hY' : SMC Y') (hI : Itv X Y) (hI' : Itv X Y') {ξ : C → ℝ} (hξ : Addv ξ) (h : ∀ i, 0 < ξ (Y i)) (h' : ∀ i, 0 < ξ (Y' i)) (i : B) : Up Y' 0 (Y i) := by
  have up1 : ∀ {Z : B → C}, Itv X Z → ∀ E, Up Z 1 E → Up X 1 E := fun hZ E hE => (up_shift (-1) (by norm_num)).1 (hZ.2 _ ((up_shift (-1) (by norm_num)).2 hE))
  have h1 : Up Y' (-1) (Y i) := (up_shift 1 (by norm_num)).1 (hI'.1 _ ((up_shift 1 (by norm_num)).2 (hI.2 _ (up_gen Y i))))
  obtain ⟨E₁, E₂, t, h2, h3⟩ := hY'.dec 0 (up_iff.1 h1)
  have h2' : Up Y' 0 E₁ := Wn.mono (J := Set.Ici 0) Set.inter_subset_right h2
  have h3' : Hrt Y' (E₂⟦(1:ℤ)⟧) := hrt_iff.2 (Wn.shift 1 (fun x hx => by have := Set.mem_Ici.1 hx.1; have := Set.mem_Iio.1 hx.2; exact Set.mem_singleton_iff.2 (by omega)) h3)
  have h4 : Up Y 0 E₂ := .tri t.rot (up_gen Y i) (hI.1 _ (up1 hI' _ ((up_shift 1 (by norm_num)).2 h2')))
  have h5 : Lo Y 1 E₂ := (hY.m1b' 1 E₂).2 fun j n hn => hY'.hzUL (a := 0) (b := 0) le_rfl (hI'.1 _ (up1 hI _ (Wn.gen (I := Set.Ici 1) j hn))) (Wn.mono (J := Set.Iio 0) Set.inter_subset_right h3)
  have h6 : IsZero E₂ := by
    rcases hξ.pos h' h3' with h7 | h7
    · exact (isZero_shift 1).1 h7
    rcases hξ.pos h (hY.hrt_iff'.2 ⟨h4, h5⟩) with h8 | h8
    · exact h8
    · rw [hξ.sh] at h7; linarith
  obtain ⟨e⟩ := t.iso₁₂ h6
  exact ExtCl.iso h2' e.symm

theorem m6 : M6 C B := fun _ _ _ hX hY hY' hI hI' _ hξ h h' _ =>
  ⟨up_le_up (m6_aux hX hY hY' hI hI' hξ h h'), up_le_up (m6_aux hX hY' hY hI' hI hξ h' h)⟩

theorem m6cls : M6cls C B := by
  rintro X Y Y' hX hY hY' hI hI' ⟨b, hb⟩ ⟨π, hπ⟩
  let φ : K0 C →ₗ[ℤ] ℝ := b.constr ℤ fun _ => (1:ℝ)
  have h1 : ∀ i, φ (cls (Y i)) = 1 := fun i => by rw [← hb i]; simp [φ]
  have h0 : Addv fun E : C => φ (cls E) := fun t ht => by
    have := cls_add t ht
    simp only [this, map_add]
  exact m6 X Y Y' hX hY hY' hI hI' _ h0 (fun i => by rw [h1]; exact one_pos) (fun i => by rw [hπ, h1]; exact one_pos)

end Octa

end Smc

end SMCD

end

section

namespace SMCD

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated VIII10C.CatStab

open scoped ZeroObject

set_option linter.unusedSectionVars false

universe v u w

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type w} (σ : Cond C)

/-- extensions of semistable objects with phases in `I` -/
def Ph (I : Set ℝ) : C → Prop := ExtCl fun E => ∃ φ ∈ I, σ.P φ E

variable {σ}

theorem Ph.mono {I J : Set ℝ} (h : I ⊆ J) {E : C} (hE : Ph σ I E) : Ph σ J E := ExtCl.bind (fun _ ⟨φ, h1, h2⟩ => .base ⟨φ, h h1, h2⟩) hE

theorem Ph.hz {I J : Set ℝ} (h : ∀ a ∈ I, ∀ b ∈ J, b < a) {E F : C} (hE : Ph σ I E) (hF : Ph σ J F) : HZ E F :=
  ExtCl.hzL (fun _ ⟨a, ha, h1⟩ => ExtCl.hzR (fun _ ⟨b, hb, h2⟩ => σ.hom (h a ha b hb) h1 h2) hF) hE

theorem P_sh (φ : ℝ) (E : C) (n : ℤ) : σ.P (φ + n) (E⟦n⟧) ↔ σ.P φ E := by
  have iso : ∀ {ψ ψ' : ℝ} {E F : C}, ψ = ψ' → (E ≅ F) → (σ.P ψ E ↔ σ.P ψ' F) := by
    rintro ψ _ E F rfl e
    exact ⟨fun h => σ.iso h e, fun h => σ.iso h e.symm⟩
  induction n using Int.induction_on with
  | zero => exact iso (by simp) (sh0 E)
  | succ n ih => exact (iso (by push_cast; ring) (shc E rfl).symm).trans (σ.shift.trans ih)
  | pred n ih =>
    refine Iff.trans ?_ ih
    refine σ.shift.symm.trans (iso (by push_cast; ring) (shc E (by ring)))

theorem Ph.shift {I J : Set ℝ} (n : ℤ) (h : ∀ a ∈ I, a + n ∈ J) {E : C} (hE : Ph σ I E) : Ph σ J (E⟦n⟧) :=
  ExtCl.shift n (fun _ ⟨a, ha, h1⟩ => .base ⟨a + n, h a ha, (P_sh a _ n).2 h1⟩) hE

theorem hn_ph {I : Set ℝ} {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) (hl : ∀ p ∈ l, p.1 ∈ I) : Ph σ I E := by
  induction h with
  | nil h => exact .zero h
  | @snoc E' E A l φ f g h _ H hA _ _ ih =>
    exact .step f g h H (ih fun p hp => hl p (List.mem_append_left _ hp)) (.base ⟨φ, hl (φ, A) (by simp), hA⟩)

/-- the last factor of a HN filtration receives a nonzero map -/
theorem hn_last {E' E A : C} {l : List (ℝ × C)} {φ : ℝ} (t : Tri E' E A) (h : HN σ.P E' l) (hA : σ.P φ A) (hA0 : ¬ IsZero A) (hl : ∀ p ∈ l, φ < p.1) : ¬ HZ E A := fun h0 =>
  hA0 (t.zero₃ h0 (Ph.hz (I := Set.Ioi (φ + 1)) (J := {φ}) (by rintro a ha b rfl; have := Set.mem_Ioi.1 ha; linarith)
    (Ph.shift (I := Set.Ioi φ) 1 (fun a ha => by have := Set.mem_Ioi.1 ha; rw [Set.mem_Ioi]; push_cast; linarith) (hn_ph h hl)) (.base ⟨φ, rfl, hA⟩)))

/-- the least phase is seen by the maps to objects of small phase -/
theorem hn_ge {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) (s : ℝ) (h0 : ∀ F, Ph σ (Set.Iio s) F → HZ E F) : ∀ p ∈ l, s ≤ p.1 := by
  cases h with
  | nil h => simp
  | @snoc E' _ A l φ f g h h1 H hA hA0 hl =>
    have hφ : s ≤ φ := by
      by_contra hs
      exact hn_last ⟨f, g, h, H⟩ h1 hA hA0 hl (h0 _ (.base ⟨φ, not_le.1 hs, hA⟩))
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hφ.trans (hl p hp).le
    · rw [List.mem_singleton.1 hp]; exact hφ

/-- the largest phase is seen by the maps from objects of large phase -/
theorem hn_lt {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) (s : ℝ) (h0 : ∀ F, Ph σ (Set.Ici s) F → HZ F E) : ∀ p ∈ l, p.1 < s := by
  induction h with
  | nil h => simp
  | @snoc E' E A l φ f g h h1 H hA hA0 hl ih =>
    have t : Tri E' E A := ⟨f, g, h, H⟩
    have hφ : φ < s := by
      by_contra hs
      push Not at hs
      have h2 : Ph σ (Set.Ici s) E := .tri t (hn_ph h1 fun p hp => hs.trans (hl p hp).le) (.base ⟨φ, hs, hA⟩)
      exact hn_last t h1 hA hA0 hl (HZ.src (h0 _ h2).self)
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · refine ih (fun F hF => t.inv.hzR ?_ (h0 F hF)) p hp
      exact Ph.hz (J := {φ - 1}) (by rintro a ha b rfl; have := Set.mem_Ici.1 ha; linarith) hF (Ph.shift (I := {φ}) (-1) (by rintro a rfl; simp [sub_eq_add_neg]) (.base ⟨φ, rfl, hA⟩))
    · rw [List.mem_singleton.1 hp]; exact hφ

/-- `U_σ` is the class of the extensions of semistable objects of phase `≥ 0` -/
theorem uc_iff (E : C) : Uc σ E ↔ Ph σ (Set.Ici 0) E := by
  constructor
  · rintro ⟨l, h1, h2⟩
    exact hn_ph h1 h2
  · intro h
    obtain ⟨l, hl⟩ := σ.hn E
    exact ⟨l, hl, hn_ge hl 0 fun F hF => Ph.hz (fun a ha b hb => lt_of_lt_of_le hb ha) h hF⟩

theorem ph_bounds (E : C) : (∃ N : ℤ, ∀ n ≥ N, Ph σ (Set.Ici 0) (E⟦n⟧)) ∧ ∃ N : ℤ, ∀ n ≤ N, Ph σ (Set.Iio 0) (E⟦n⟧) := by
  obtain ⟨l, hl⟩ := σ.hn E
  have h := hn_ph (I := Set.univ) hl fun _ _ => trivial
  refine ExtCl.ind (R := fun E : C => (∃ N : ℤ, ∀ n ≥ N, Ph σ (Set.Ici 0) (E⟦n⟧)) ∧ ∃ N : ℤ, ∀ n ≤ N, Ph σ (Set.Iio 0) (E⟦n⟧)) ?_ ?_ ?_ h
  · exact fun E hE => ⟨⟨0, fun n _ => .zero ((isZero_shift n).2 hE)⟩, 0, fun n _ => .zero ((isZero_shift n).2 hE)⟩
  · rintro E ⟨φ, -, hφ⟩
    refine ⟨⟨⌈-φ⌉, fun n hn => .base ⟨φ + n, ?_, (P_sh φ E n).2 hφ⟩⟩, ⌈-φ⌉ - 1, fun n hn => .base ⟨φ + n, ?_, (P_sh φ E n).2 hφ⟩⟩
    · have := Int.ceil_le.1 hn
      rw [Set.mem_Ici]; linarith
    · have := Int.lt_ceil.1 (show n < ⌈-φ⌉ by omega)
      rw [Set.mem_Iio]; linarith
  · rintro A E D t ⟨⟨a, ha⟩, a', ha'⟩ ⟨⟨d, hd⟩, d', hd'⟩
    exact ⟨⟨max a d, fun n hn => .tri (t.shift n) (ha n ((le_max_left _ _).trans hn)) (hd n ((le_max_right _ _).trans hn))⟩,
      min a' d', fun n hn => .tri (t.shift n) (ha' n (hn.trans (min_le_left _ _))) (hd' n (hn.trans (min_le_right _ _)))⟩

theorem hn_rot {P P' : ℝ → C → Prop} (c : ℝ) (hP : ∀ φ E, P φ E → P' (φ + c) E) {E : C} {l : List (ℝ × C)} (h : HN P E l) : HN P' E (l.map fun p => (p.1 + c, p.2)) := by
  induction h with
  | nil h => exact .nil h
  | snoc f g h _ H hA hA0 hl ih =>
    rw [List.map_append]
    refine .snoc f g h ih H (hP _ _ hA) hA0 fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := hl q hq
    show _ + c < q.1 + c
    linarith

theorem hn_ne {P : ℝ → C → Prop} {E : C} {l : List (ℝ × C)} (h : HN P E l) (h0 : ¬ IsZero E) : l ≠ [] := by
  cases h with
  | nil h => exact absurd h h0
  | snoc => simp

theorem top_map {l : List (ℝ × C)} (h : l ≠ []) (c : ℝ) : top (l.map fun p => (p.1 + c, p.2)) = top l + c := by
  unfold top
  rw [List.head?_map, List.head?_eq_some_head h]; rfl

theorem bot_map {l : List (ℝ × C)} (h : l ≠ []) (c : ℝ) : bot (l.map fun p => (p.1 + c, p.2)) = bot l + c := by
  unfold bot
  rw [List.getLast?_map, List.getLast?_eq_some_getLast h]; rfl

theorem dst_rot {σ τ σ' τ' : Cond C} (c : ℝ) (h1 : ∀ φ E, σ'.P φ E → σ.P (φ + c) E) (h2 : ∀ φ E, τ'.P φ E → τ.P (φ + c) E) (h3 : ∀ E, ‖σ'.Z E‖ = ‖σ.Z E‖) (h4 : ∀ E, ‖τ'.Z E‖ = ‖τ.Z E‖) :
    dst σ' τ' ≤ dst σ τ := by
  refine iSup_le fun E => iSup_le fun hE => iSup_le fun l => iSup_le fun m => iSup_le fun hl => iSup_le fun hm => ?_
  refine le_trans (le_of_eq ?_) (le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le (hn_rot c h1 hl) (le_iSup_of_le (hn_rot c h2 hm) le_rfl))))))
  have h5 : ∀ {σ σ' : Cond C}, (∀ E, ‖σ'.Z E‖ = ‖σ.Z E‖) → ∀ l : List (ℝ × C), mass σ (l.map fun p => (p.1 + c, p.2)) = mass σ' l := fun h l => by
    unfold mass
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p _ => (h p.2).symm)
  rw [top_map (hn_ne hl hE), top_map (hn_ne hm hE), bot_map (hn_ne hl hE), bot_map (hn_ne hm hE), h5 h3, h5 h4, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

theorem nrm (α : ℝ) (z : ℂ) : ‖Complex.exp (-(Real.pi * α * Complex.I)) * z‖ = ‖z‖ := by
  have : -((Real.pi : ℂ) * α * Complex.I) = ((-(Real.pi * α) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- the rotation by `α` -/
noncomputable def rotC (α : ℝ) (σ : Cond C) : Cond C where
  Z E := Complex.exp (-(Real.pi * α * Complex.I)) * σ.Z E
  P φ := σ.P (φ + α)
  add T hT := by rw [σ.add T hT, mul_add]
  iso h e := σ.iso h e
  zero h := σ.zero h
  sum h h' := σ.sum h h'
  charge {φ E} h h0 := by
    obtain ⟨m, hm, h1⟩ := σ.charge h h0
    refine ⟨m, hm, ?_⟩
    rw [h1, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  shift {φ E} := by
    rw [show φ + 1 + α = φ + α + 1 by ring]
    exact σ.shift
  hom h h1 h2 := σ.hom (by linarith) h1 h2
  hn E := by
    obtain ⟨l, hl⟩ := σ.hn E
    exact ⟨_, hn_rot (-α) (fun φ E h => by rw [neg_add_cancel_right]; exact h) hl⟩
  supp f hf := by
    obtain ⟨K, hK⟩ := σ.supp f hf
    exact ⟨K, fun φ E h => by rw [nrm]; exact hK _ E h⟩

/-- S3 -/
theorem s3 : S3 C := ⟨rotC, fun _ _ => ⟨fun _ => rfl, fun _ _ => Iff.rfl⟩, fun α σ τ => le_antisymm
  (dst_rot α (fun _ _ => id) (fun _ _ => id) (fun _ => nrm α _) fun _ => nrm α _)
  (dst_rot (-α) (fun φ E h => by change σ.P (φ + -α + α) E; rw [neg_add_cancel_right]; exact h) (fun φ E h => by change τ.P (φ + -α + α) E; rw [neg_add_cancel_right]; exact h)
    (fun _ => (nrm α _).symm) fun _ => (nrm α _).symm)⟩

variable [Linear ℂ C] [IsTriangulated C]

theorem s2 : S2 C B := by
  intro σ
  have hU : IsExtCl (Uc σ) := IsExtCl.of (fun E h => (uc_iff E).2 (.zero h)) fun A E D t h1 h2 => (uc_iff E).2 (.tri t ((uc_iff A).1 h1) ((uc_iff D).1 h2))
  refine ⟨hU, fun E hE => (uc_iff _).2 (Ph.shift 1 (fun a ha => ?_) ((uc_iff E).1 hE)), ?_, ?_⟩
  · have := Set.mem_Ici.1 ha
    rw [Set.mem_Ici]; push_cast; linarith
  · intro _ X hX
    choose N hN using fun i => (ph_bounds (σ := σ) (X i)).1
    choose N' hN' using fun i => (ph_bounds (σ := σ) (X i)).2
    obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
    obtain ⟨M', hM'⟩ := (Set.finite_range N').bddBelow
    refine ⟨max M (-M'), fun E hE => hU.up_le (fun i n hn => (uc_iff _).2 (hN i n ?_)) hE, fun E hE => (hX.m1b _ E).2 fun i n hn => ?_⟩
    · exact (hM ⟨i, rfl⟩).trans ((le_max_left _ _).trans hn)
    · refine Ph.hz (fun a ha b hb => lt_of_lt_of_le hb ha) ((uc_iff E).1 hE) (hN' i n ?_)
      have h1 := hM' ⟨i, rfl⟩
      have h2 := le_max_right M (-M')
      omega
  · intro X hX h E
    rw [hX.hrt_iff', ← h E]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨l, hl, h3⟩ := id h1
      refine ⟨l, hl, fun p hp => ⟨h3 p hp, hn_lt hl 1 (fun F hF => ?_) p hp⟩⟩
      have h4 : Up X 0 (F⟦(-1:ℤ)⟧) := (h _).1 ((uc_iff _).2 (Ph.shift (-1) (fun a ha => by have := Set.mem_Ici.1 ha; rw [Set.mem_Ici]; push_cast; linarith) hF))
      exact hX.hzUL le_rfl ((up_shift (-1) (by norm_num)).1 h4) h2
    · rintro ⟨l, hl, h3⟩
      refine ⟨⟨l, hl, fun p hp => (h3 p hp).1⟩, (hX.m1b' 1 E).2 fun i n hn => ?_⟩
      have h4 := (uc_iff _).1 ((h _).2 (up_gen X i))
      refine Ph.hz (I := Set.Ici 1) (J := Set.Iio 1) (fun a ha b hb => lt_of_lt_of_le hb ha) (Ph.shift n (fun a ha => ?_) h4) (hn_ph hl fun p hp => (h3 p hp).2)
      have h5 := Set.mem_Ici.1 ha
      have h6 : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [Set.mem_Ici]; linarith

end Gen

theorem unitProof_SMC : UNIT_SMC := by
  intro C _ _ _ _ _ _ _ _ B
  refine ⟨⟨?_, fun X hX m E => hX.m1b m E, m1c1, m1c2, m1d, m1e⟩, ⟨m2f, m2b⟩, m3, m4, ⟨m5a, m5b, m5c⟩, ⟨m6, m6cls⟩, s2, s3⟩
  intro X hX E m
  obtain ⟨E₁, E₂, ⟨f, g, h, H⟩, h1, h2⟩ := hX.m1a E m
  exact ⟨E₁, E₂, f, g, h, H, h1, h2⟩

end SMCD

end
