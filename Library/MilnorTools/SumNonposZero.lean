/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MovedDiffeo

@[expose] public section

/-!
# Stability conditions modulo twists and the orbit space: the central charge as a frame of flat coordinates

HAND PROOF. `Stab` is the space of the stability conditions on the category `D` of the quiver, `Br` the group that the twists generate, and `dst` the generalized metric.
(1) An autoequivalence carries filtrations to filtrations with the same phases and masses, in both directions (`hn_map`, `hn_lift`). So `Br` keeps `dst` (`dst_eq`, `br_dst`) and acts by homeomorphisms, and the class map to `Stab/Br` is open (`quo_open`).
(2) `uniq` (Bridgeland, Lemma 6.4): two stability conditions with the same central charge and distance less than 1 are equal. Let `E` be semistable of the phase `φ` for the first one. In the filtration of `E` for the second one, the part `A` of the phases greater than `φ` has no map from semistable objects of larger phase for the first one (`stage`). So the imaginary part of `Z(A) e^(-iπφ)` is at most 0 by the first and positive by the second filtration, and `A = 0`. The other factors have imaginary parts at most 0 with the sum 0, so all have the phase `φ` (`sum_nonpos_zero`), and `E` is semistable of the phase `φ` for the second one (`semi_eq`).
(3) `loc_of`: the hypothesis `BR94Z` gives a homeomorphism `Ω` from `Stab/Br` to the space of the cluster charts, for which the chart coordinates are the charges of objects `T_i`. The classes of the `T_i` are an integral invertible combination of the classes of the simple objects, and the charge is additive. So near each point the charges of the simple objects are a linear isomorphism after a chart (`Loc`, `mat_iso`).
(4) So the charts of the central charge exist at each class (`chart_ex`), are a holomorphic atlas, and make `Ω` biholomorphic (`lin_of`, `lin_mfd`, `linDiffeo`).
(5) `cl_cov`: near a point the charge determines the class by (3) and the condition by (2) (`ball_inj`). So the balls of a small radius around the points of one orbit are disjoint and the class map is a covering; and the map of the charges is a local homeomorphism (`Zc_loc`).
(6) `unitProof_STABZ`: compose `Ω` with the known biholomorphic maps from the orbit space of the regular points to the space of the cluster charts. In the charts the last map is a frame of solutions of the flat system, and a linear isomorphism carries a frame to a frame (`frame_lin`). So near corresponding points the central charge is a frame of solutions.

FIDELITY. This is a support file. It states no printed result of the paper. The theorem of Bridgeland and Ruddat on `Stab/Br` (Theorem 9.4, with the coordinates from its proof) is not proved here; it is the named hypothesis `BR94Z`. That the classes of the simple objects generate `K₀` is the hypothesis `K0Gen` in (5).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

open Topology Filter

open scoped Manifold ContDiff

namespace STABZ

open CLCHART (TropAtlas)

open BRCHART VIII10C.DG

section Source

section Add

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

/-- `f` is an additive function on the objects of a triangulated category: `f(E_2) = f(E_1) + f(E_3)` for each distinguished triangle `E_1 → E_2 → E_3 → E_1[1]`. This is a homomorphism `K_0(C) → ℂ`. -/
def IsAdd {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (f : C → ℂ) : Prop :=
  ∀ t ∈ distTriang C, f t.obj₂ = f t.obj₁ + f t.obj₃

end Add

variable {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- The class in `Stab(D)/Br(D)` of a stability condition. -/
noncomputable def cl (σ : Stab B) : StabBr B := Quotient.mk'' σ

/-- `S i` is the simple object at the node `i` of the standard heart, for each `i` (source, Section 9.1: "we denote a corresponding simple object by `S(i)`"). -/
def IsSimples (S : B → DQ B) : Prop := ∀ i, IsSimpleAt i (S i)

/-- The central charges `(Z(S_i))_i ∈ ℂ^B` of the simple objects of the standard heart. The classes `[S_i]` are the basis of `K_0(D) = ℤ^B` (Section 9.1), so these are the coordinates of `Z` in `Hom(K_0(D), ℂ)`. -/
def Zc (S : B → DQ B) (σ : Stab B) : B → ℂ := fun i => σ.Z (S i)

/-- **THE NATURAL CHARTS** of `Stab(D)/Br(D)`: `h` is a chart of the central charge if near each class `x` of its domain it is `[τ] ↦ (Z_τ(S_i))_i` on a local lift: for some stability condition `σ` with the class `x`, `h [τ] = (Z_τ(S_i))_i` for all `τ` near `σ`. -/
def IsZChart (S : B → DQ B) (h : OpenPartialHomeomorph (StabBr B) (B → ℂ)) : Prop :=
  ∀ x ∈ h.source, ∃ σ : Stab B, cl σ = x ∧ ∀ᶠ τ in 𝓝 σ, h (cl τ) = Zc S τ

/-- **THE NATURAL STRUCTURE** of `Stab(D)/Br(D)`: the structure of a space with charts whose atlas is the set of the charts of the central charge. -/
def IsZAtlas (S : B → DQ B) (c : ChartedSpace (B → ℂ) (StabBr B)) : Prop := c.atlas = {h | IsZChart S h}

/-- Section 8.1: `F(σ, τ)`: the pairs `(x, y)` with `q_τ(x) ∈ int(q_τ(σ))` and `y ∈ int(τ)`. (`U(σ, τ)` has the open star of `τ` in the place of `int(τ)`.) -/
def Fcell (A : TropAtlas) (σ τ : Set A.X) : Set (A.X × A.X) := {p | qt A τ p.1 ∈ interior (qt A τ '' σ) ∧ p.2 ∈ rint A τ}

/-- `[T_i] = ∑_j g_ij [S_j]` in the Grothendieck group `K_0(D)`, tested on the additive functions: each additive function `f` of the objects with values in `ℂ` has `f(T_i) = ∑_j g_ij f(S_j)`. -/
def IsClass (S T : B → DQ B) (g : Matrix B B ℤ) : Prop :=
  ∀ f : DQ B → ℂ, IsAdd f → ∀ i, f (T i) = ∑ j, (g i j : ℂ) * f (S j)

/-- **THE NAMED, CITED HYPOTHESIS**: Bridgeland and Ruddat, Theorem 9.4, WITH the structure of the central charge, in coordinates, as its proof gives it. There is a bijection `Ω : Stab(D)/Br(D) → 𝒮`, a homeomorphism, and for each stability condition `σ` on `D`, with `p = Ω[σ]`:
there are a vertex `s` and a cone `τ ⊆ σ^s` of `Σ` with `p ∈ F(σ^s, τ)`, and objects `T_i`, `i ∈ I(s)`, of `D` (the images of the simple objects `S(i)` of the standard heart of `D(s)` under an equivalence `D(s) → D`), such that:
THE CLASSES: `[T_i] = ∑_j g_ij [S_j]` in `K_0(D)`, with a matrix `g` that is invertible over `ℤ`; so the `[T_i]` are a basis of `K_0(D)`;
THE SIGNS: `v_ij = χ(T_i, T_j)` for the matrix `v` of `A` at `s` (Section 9.1), where `χ(S_k, S_l) = quivM k l`; in the basis `[S_j]` this is `v = g (quivM) gᵀ`. (This clause fixes the conventions. The proofs do not use it.)
THE CHARTS: for all `σ' = (Z', P')` near `σ` the chart `ϖ(σ^s, τ)` of `𝒮` at `Ω[σ']` is `(Z'(T_i))_i`, with no other sign or factor. The numbering `o` of `I(s)` by `B` only names the coordinates. -/
def BR94Z [DecidableEq B] (A : TropAtlas) (S : B → DQ B) : Prop :=
  ∃ Ω : StabBr B ≃ₜ A.S, ∀ σ : Stab B, ∃ (s : A.V) (τ : Set A.X) (w : A.X × A.X → A.I s → ℂ) (o : B ≃ A.I s) (T : B → DQ B) (g : Matrix B B ℤ),
    τ ∈ Sig A ∧ τ ⊆ sig A s ∧ IsVarpi A s τ w ∧ (Ω (cl σ)).1 ∈ Fcell A (sig A s) τ ∧ IsUnit g ∧ IsClass S T g ∧
      (∀ i j, A.v s (o i) (o j) = ∑ k, ∑ l, (g i k : ℝ) * VIII10C.quivM B k l * g j l) ∧
      ∀ᶠ σ' in 𝓝 σ, ∀ i, w (Ω (cl σ')).1 (o i) = σ'.Z (T i)

/-- Section 9.1: "This gives a natural identification `K_0(D) = ℤ^B`". Only this part of it is used: the classes `[S_i]` generate `K_0(D)`, so an additive function of the objects that is 0 at each `S_i` is 0. -/
def K0Gen (S : B → DQ B) : Prop :=
  ∀ f : DQ B → ℂ, IsAdd f → (∀ i, f (S i) = 0) → ∀ E, f E = 0

end Source

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

def IsFrame {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (G : (B → ℂ) → B → ℂ) (z₀ : B → ℂ) : Prop :=
  (∀ i, IsSol cs χ (fun z => G z i) z₀) ∧ (fderiv ℂ G z₀).IsInvertible ∧ ∀ f, IsSol cs χ f z₀ → ∃ c : B → ℂ, ∀ᶠ z in 𝓝 z₀, f z = ∑ i, c i * G z i

def UNIT_STABZ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ χ : Bicolouring cs,
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M → ∀ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) →
      ∀ S : B → DQ B, IsSimples S → BR94Z A S →
        (∃ c : ChartedSpace (B → ℂ) (StabBr B), IsZAtlas S c) ∧ ∀ c : ChartedSpace (B → ℂ) (StabBr B), IsZAtlas S c →
          letI := c
          IsManifold 𝓘(ℂ, B → ℂ) ω (StabBr B) ∧
          (∀ cA : ChartedSpace (B → ℂ) A.S, IsAtlas A cA → BridgelandRuddat94For A cA 𝓘(ℂ, B → ℂ) (StabBr B)) ∧
          ∃ Ξ : StabBr B ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Orb cs,
            (∀ (σ : Stab B) (e : Reg cs), Ξ (cl σ) = oc cs e → ∃ G, IsFrame cs χ G (vc cs e.1) ∧
              ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, Ξ (cl p.1) = oc cs p.2 → Zc S p.1 = G (vc cs p.2.1)) ∧
            ∀ (σ : C(unitInterval, Stab B)) (e : C(unitInterval, Reg cs)), (∀ t, Ξ (cl (σ t)) = oc cs (e t)) → ∀ t₀, ∃ G, IsFrame cs χ G (vc cs (e t₀).1) ∧ ∀ᶠ t in 𝓝 t₀, Zc S (σ t) = G (vc cs (e t).1)

end STABZ

end

section

namespace STABZ

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab

open scoped ZeroObject

universe v u

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- an additive function is 0 at a zero object -/
theorem add_zero' {f : C → ℂ} (hf : ∀ T ∈ distTriang C, f T.obj₂ = f T.obj₁ + f T.obj₃) {X : C} (hX : IsZero X) : f X = 0 := by
  have h : Triangle.mk (𝟙 X) (0 : X ⟶ X) 0 ∈ distTriang C := (Triangle.distinguished_iff_of_isZero₃ _ hX).2 (by dsimp; infer_instance)
  have := hf _ h
  dsimp at this
  exact (left_eq_add.1 this)

/-- an additive function has the same value at isomorphic objects -/
theorem add_iso {f : C → ℂ} (hf : ∀ T ∈ distTriang C, f T.obj₂ = f T.obj₁ + f T.obj₃) {X Y : C} (i : X ≅ Y) : f X = f Y := by
  have h : Triangle.mk i.hom (0 : Y ⟶ (0 : C)) 0 ∈ distTriang C := (Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).2 (by dsimp; infer_instance)
  have := hf _ h
  dsimp at this
  rw [this, add_zero' hf (isZero_zero C), add_zero]

/-- the central charge is additive -/
theorem isAdd_Z (σ : Cond C) : IsAdd σ.Z := σ.add

theorem isAdd_sub {f g : C → ℂ} (hf : IsAdd f) (hg : IsAdd g) : IsAdd fun E => f E - g E := fun t ht => by
  show f t.obj₂ - g t.obj₂ = (f t.obj₁ - g t.obj₁) + (f t.obj₃ - g t.obj₃)
  rw [hf t ht, hg t ht]; ring

/-- a filtration of `E` is a filtration of each isomorphic object -/
theorem hn_iso {P : ℝ → C → Prop} {E F : C} {l : List (ℝ × C)} (h : HN P E l) (i : E ≅ F) : HN P F l := by
  cases h with
  | nil h => exact .nil (h.of_iso i.symm)
  | snoc f g k h1 h2 h3 h4 h5 =>
    refine .snoc (f ≫ i.hom) (i.inv ≫ g) k h1 (isomorphic_distinguished _ h2 _ ?_) h3 h4 h5
    exact Triangle.isoMk _ _ (Iso.refl _) i.symm (Iso.refl _) (by simp) (by simp) (by simp)

variable {Φ : C ⥤ C} [Φ.IsEquivalence] [Φ.CommShift ℤ] [Φ.IsTriangulated] {σ τ σ' τ' : Cond C}

theorem zero_of_map {X : C} (h : IsZero (Φ.obj X)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero] at h ⊢
  exact Φ.map_injective (by rw [Φ.map_id, Φ.map_zero]; exact h)

/-- a filtration goes to a filtration -/
theorem hn_map (h : Carries Φ σ τ) {E : C} {l : List (ℝ × C)} (hl : HN σ.P E l) : HN τ.P (Φ.obj E) (l.map fun p => (p.1, Φ.obj p.2)) := by
  induction hl with
  | nil h0 => exact .nil (Φ.map_isZero h0)
  | snoc f g k h1 h2 h3 h4 h5 ih =>
    rw [List.map_append]
    refine .snoc (Φ.map f) (Φ.map g) (Φ.map k ≫ (Φ.commShiftIso (1 : ℤ)).hom.app _) ih (Φ.map_distinguished _ h2) ((h.2 _ _).2 h3) (fun h6 => h4 (zero_of_map h6)) fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact h5 q hq

/-- a filtration of the image comes from a filtration with the same phases and charges -/
theorem hn_lift (h : Carries Φ σ τ) {F : C} {l : List (ℝ × C)} (hl : HN τ.P F l) : ∀ E : C, (Φ.obj E ≅ F) → ∃ l', HN σ.P E l' ∧ l'.map (fun p => (p.1, σ.Z p.2)) = l.map fun p => (p.1, τ.Z p.2) := by
  induction hl with
  | nil h0 => exact fun E i => ⟨[], .nil (zero_of_map (Φ := Φ) (h0.of_iso i)), rfl⟩
  | @snoc F' F A l φ f g k h1 h2 h3 h4 h5 ih =>
    intro E i
    obtain ⟨T, hT, ⟨j⟩⟩ := Φ.mem_mapTriangle_essImage_of_distinguished _ h2
    have j1 : Φ.obj T.obj₁ ≅ F' := Triangle.π₁.mapIso j
    have j2 : Φ.obj T.obj₂ ≅ F := Triangle.π₂.mapIso j
    have j3 : Φ.obj T.obj₃ ≅ A := Triangle.π₃.mapIso j
    obtain ⟨l', h6, h7⟩ := ih _ j1
    refine ⟨l' ++ [(φ, T.obj₃)], hn_iso (.snoc T.mor₁ T.mor₂ T.mor₃ h6 hT ((h.2 _ _).1 (τ.iso h3 j3.symm)) (fun h8 => h4 ((Φ.map_isZero h8).of_iso j3.symm)) fun p hp => ?_) (Φ.preimageIso (j2 ≪≫ i.symm)), ?_⟩
    · have h8 : (p.1, σ.Z p.2) ∈ l.map fun p => (p.1, τ.Z p.2) := h7 ▸ List.mem_map_of_mem hp
      obtain ⟨q, hq, h9⟩ := List.mem_map.1 h8
      exact (congrArg Prod.fst h9) ▸ h5 q hq
    · rw [List.map_append, List.map_append, h7]
      simp only [List.map_cons, List.map_nil]
      rw [← h.1, add_iso τ.add j3]

end Gen

theorem fst_eq {α β γ : Type*} {l : List (ℝ × α)} {l' : List (ℝ × β)} {f : ℝ × α → γ} {f' : ℝ × β → γ} (h : l.map (fun p => (p.1, f p)) = l'.map fun p => (p.1, f' p)) : l.map Prod.fst = l'.map Prod.fst ∧ l.map f = l'.map f' := by
  have h1 := congrArg (List.map Prod.fst) h
  have h2 := congrArg (List.map Prod.snd) h
  rw [List.map_map, List.map_map] at h1 h2
  exact ⟨h1, h2⟩

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {Φ : C ⥤ C} [Φ.IsEquivalence] [Φ.CommShift ℤ] [Φ.IsTriangulated] {σ τ σ' τ' : Cond C}

/-- the number that `dst` takes from two filtrations depends only on the phases and the charges -/
theorem term_eq {l l1 : List (ℝ × C)} {m m1 : List (ℝ × C)} (h : l.map (fun p => (p.1, σ.Z p.2)) = l1.map fun p => (p.1, τ.Z p.2)) (h' : m.map (fun p => (p.1, σ'.Z p.2)) = m1.map fun p => (p.1, τ'.Z p.2)) :
    max (max |top l - top m| |bot l - bot m|) |Real.log (mass σ l / mass σ' m)| = max (max |top l1 - top m1| |bot l1 - bot m1|) |Real.log (mass τ l1 / mass τ' m1)| := by
  have ht : ∀ l : List (ℝ × C), top l = ((l.map Prod.fst).head?).getD 0 := fun l => by unfold top; rw [List.head?_map]
  have hb : ∀ l : List (ℝ × C), bot l = ((l.map Prod.fst).getLast?).getD 0 := fun l => by unfold bot; rw [List.getLast?_map]
  have hm : ∀ (σ : Cond C) (l : List (ℝ × C)), mass σ l = ((l.map fun p => σ.Z p.2).map fun z => ‖z‖).sum := fun σ l => by unfold mass; rw [List.map_map]; rfl
  obtain ⟨a1, a2⟩ := fst_eq (f := fun p : ℝ × C => σ.Z p.2) (f' := fun p : ℝ × C => τ.Z p.2) h
  obtain ⟨b1, b2⟩ := fst_eq (f := fun p : ℝ × C => σ'.Z p.2) (f' := fun p : ℝ × C => τ'.Z p.2) h'
  rw [ht, ht, hb, hb, hm, hm, ht l1, ht m1, hb l1, hb m1, hm τ, hm τ', a1, a2, b1, b2]

/-- an autoequivalence keeps the generalized metric -/
theorem dst_eq (h : Carries Φ σ τ) (h' : Carries Φ σ' τ') : dst τ τ' = dst σ σ' := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun F => iSup_le fun hF => iSup_le fun l => iSup_le fun m => iSup_le fun hl => iSup_le fun hm => ?_
    obtain ⟨l1, h1, h2⟩ := hn_lift h hl _ (Φ.objObjPreimageIso F)
    obtain ⟨m1, h3, h4⟩ := hn_lift h' hm _ (Φ.objObjPreimageIso F)
    rw [← term_eq h2 h4]
    exact le_iSup_of_le (Φ.objPreimage F) (le_iSup_of_le (fun h5 => hF ((Φ.map_isZero h5).of_iso (Φ.objObjPreimageIso F).symm)) (le_iSup_of_le l1 (le_iSup_of_le m1 (le_iSup_of_le h1 (le_iSup_of_le h3 le_rfl)))))
  · refine iSup_le fun E => iSup_le fun hE => iSup_le fun l => iSup_le fun m => iSup_le fun hl => iSup_le fun hm => ?_
    have h1 : ∀ {σ τ : Cond C}, Carries Φ σ τ → ∀ l : List (ℝ × C), l.map (fun p => (p.1, σ.Z p.2)) = (l.map fun p => (p.1, Φ.obj p.2)).map fun p => (p.1, τ.Z p.2) := fun h l => by
      rw [List.map_map]; exact List.map_congr_left fun p _ => Prod.ext rfl (h.1 p.2).symm
    rw [term_eq (h1 h l) (h1 h' m)]
    have h2 := hn_map h hl
    have h3 := hn_map h' hm
    generalize (l.map fun p => (p.1, Φ.obj p.2)) = l1 at h2 ⊢
    generalize (m.map fun p => (p.1, Φ.obj p.2)) = m1 at h3 ⊢
    have h4 : ¬ IsZero (Φ.obj E) := fun h5 => hE (zero_of_map h5)
    exact le_iSup_of_le (Φ.obj E) (le_iSup_of_le h4 (le_iSup_of_le l1 (le_iSup_of_le m1 (le_iSup_of_le h2 (le_iSup_of_le h3 le_rfl)))))

variable [Linear ℂ C]

/-- the permutations that keep the generalized metric -/
noncomputable def IsoG (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] : Subgroup (Equiv.Perm (Cond C)) where
  carrier := {π | ∀ σ τ, dst (π σ) (π τ) = dst σ τ}
  one_mem' := fun σ τ => rfl
  mul_mem' := fun {a b} ha hb σ τ => (ha (b σ) (b τ)).trans (hb σ τ)
  inv_mem' := fun {a} ha σ τ => by
    have h := ha (a.symm σ) (a.symm τ)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

/-- the elements of the twist group keep the generalized metric -/
theorem br_dst {s : C → Prop} {π : Equiv.Perm (Cond C)} (h : π ∈ Br s) (σ τ : Cond C) : dst (π σ) (π τ) = dst σ τ := by
  have h1 : Br s ≤ IsoG C := by
    refine (Subgroup.closure_le _).2 ?_
    rintro π ⟨S, Φ, -, hΦ, hc⟩ σ τ
    obtain ⟨h1, -, ⟨h2, h3⟩, -⟩ := hΦ
    exact dst_eq (hc σ) (hc τ)
  exact h1 h σ τ

theorem br_cont {s : C → Prop} {π : Equiv.Perm (Cond C)} (h : π ∈ Br s) : Continuous π := by
  refine ⟨fun U hU σ hσ => ?_⟩
  obtain ⟨ε, h1, h2⟩ := hU _ hσ
  exact ⟨ε, h1, fun τ hτ => h2 _ (by rw [br_dst h]; exact hτ)⟩

instance br_smul (s : C → Prop) : ContinuousConstSMul (Br s) (Cond C) := ⟨fun g => br_cont g.2⟩

/-- the class map to the quotient by the twist group is open -/
theorem quo_open (s : C → Prop) : IsOpenMap (Quotient.mk'' : Cond C → Quo s) := by
  intro U hU
  refine isOpen_coinduced.2 ?_
  have h : (Quotient.mk'' : Cond C → Quo s) ⁻¹' (Quotient.mk'' '' U) = ⋃ g : Br s, (fun x : Cond C => g • x) ⁻¹' U := by
    ext x
    rw [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, h1⟩
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.eq''.1 h1)
      exact ⟨g, by have h2 : g • x = y := hg; rw [Set.mem_preimage, h2]; exact hy⟩
    · rintro ⟨g, hg⟩
      exact ⟨g • x, hg, Quotient.eq''.2 (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)⟩
  exact h ▸ isOpen_iUnion fun g => hU.preimage (br_cont g.2)

end Gen

end STABZ

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace STABZ

section Lin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [cY : ChartedSpace E Y]

/-- near each point of its domain, `h` is a chart of `Y` after the homeomorphism `Θ` and before a linear isomorphism -/
def LinCh (Θ : X ≃ₜ Y) (h : OpenPartialHomeomorph X E) : Prop :=
  ∀ x ∈ h.source, ∃ e ∈ atlas E Y, ∃ L : E ≃L[ℂ] E, Θ x ∈ e.source ∧ ∀ᶠ y in 𝓝 x, h y = L (e (Θ y))

variable {Θ : X ≃ₜ Y}

theorem lin_mfd [IsManifold 𝓘(ℂ, E) ω Y] [cX : ChartedSpace E X] (H : ∀ h ∈ atlas E X, LinCh Θ h) : IsManifold 𝓘(ℂ, E) ω X := by
  refine isManifold_of_contDiffOn _ _ _ fun h h' hh hh' => ?_
  rintro v ⟨hv, -⟩
  replace hv : v ∈ (h.symm ≫ₕ h').source := hv
  rw [OpenPartialHomeomorph.trans_source] at hv
  have hv1 : v ∈ h.target := hv.1
  have hv2 : h.symm v ∈ h'.source := hv.2
  have hx : h.symm v ∈ h.source := h.map_target hv1
  obtain ⟨e, he, L, h1, h2⟩ := H h hh _ hx
  obtain ⟨e', he', L', h1', h2'⟩ := H h' hh' _ hv2
  have h3 : v = L (e (Θ (h.symm v))) := (h.right_inv hv1).symm.trans h2.self_of_nhds
  have a1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e' (e.symm (L.symm v)) := by
    refine contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he') ?_
    rw [h3, L.symm_apply_apply, e.left_inv h1]; exact h1'
  have a2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm (L.symm v) := by
    refine contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) ?_
    rw [h3, L.symm_apply_apply]; exact e.map_source h1
  have a3 : ContDiffAt ℂ ω (fun u => L' (e' (e.symm (L.symm u)))) v :=
    L'.contDiff.contDiffAt.comp v (((a1.comp (L.symm v) a2).contDiffAt).comp v L.symm.contDiff.contDiffAt)
  refine (a3.congr_of_eventuallyEq ?_).contDiffWithinAt
  have c1 : Tendsto h.symm (𝓝 v) (𝓝 (h.symm v)) := h.continuousAt_symm hv1
  filter_upwards [c1.eventually h2, c1.eventually h2', h.open_target.mem_nhds hv1, c1.eventually (Θ.continuous.continuousAt.eventually (e.open_source.mem_nhds h1))] with u b1 b2 b3 b4
  show h' (h.symm u) = _
  rw [b2]
  have b5 : L.symm u = e (Θ (h.symm u)) := by rw [L.symm_apply_eq, ← b1, h.right_inv b3]
  rw [b5, e.left_inv b4]

/-- `Θ` is biholomorphic -/
noncomputable def linDiffeo [IsManifold 𝓘(ℂ, E) ω Y] [cX : ChartedSpace E X] (H : ∀ h ∈ atlas E X, LinCh Θ h) : X ≃ₘ^ω⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ Y where
  toEquiv := Θ.toEquiv
  contMDiff_toFun := fun x => by
    have := lin_mfd H
    have hx := mem_chart_source E x
    obtain ⟨e, he, L, h1, h2⟩ := H _ (chart_mem_atlas E x) x hx
    have a1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E x) x := contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas E x)) hx
    have h3 : L.symm (chartAt E x x) = e (Θ x) := by rw [L.symm_apply_eq]; exact h2.self_of_nhds
    have a2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm (L.symm (chartAt E x x)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) (by rw [h3]; exact e.map_source h1)
    have a3 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω L.symm (chartAt E x x) := L.symm.contDiff.contMDiff.contMDiffAt
    refine ((a2.comp _ a3).comp x a1).congr_of_eventuallyEq ?_
    filter_upwards [h2, Θ.continuous.continuousAt.eventually (e.open_source.mem_nhds h1)] with y b1 b2
    show Θ y = e.symm (L.symm (chartAt E x y))
    rw [b1, L.symm_apply_apply, e.left_inv b2]
  contMDiff_invFun := fun y => by
    have := lin_mfd H
    have hx := mem_chart_source E (Θ.symm y)
    obtain ⟨e, he, L, h1, h2⟩ := H _ (chart_mem_atlas E (Θ.symm y)) _ hx
    rw [Θ.apply_symm_apply] at h1
    have h3 : L (e y) = chartAt E (Θ.symm y) (Θ.symm y) := by have := h2.self_of_nhds; rw [Θ.apply_symm_apply] at this; exact this.symm
    have a1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e y := contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) h1
    have a2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E (Θ.symm y)).symm (L (e y)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas E (Θ.symm y))) (by rw [h3]; exact (chartAt E (Θ.symm y)).map_source hx)
    have a3 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω L (e y) := L.contDiff.contMDiff.contMDiffAt
    refine ((a2.comp _ a3).comp y a1).congr_of_eventuallyEq ?_
    have c1 : Tendsto Θ.symm (𝓝 y) (𝓝 (Θ.symm y)) := Θ.symm.continuous.continuousAt
    filter_upwards [c1.eventually h2, c1.eventually ((chartAt E (Θ.symm y)).open_source.mem_nhds hx)] with u b1 b2
    show Θ.symm u = (chartAt E (Θ.symm y)).symm (L (e u))
    rw [Θ.apply_symm_apply] at b1
    rw [← b1, (chartAt E (Θ.symm y)).left_inv b2]

end Lin

/-- an integral matrix that is invertible over `ℤ` gives a linear isomorphism of `ℂ^B` -/
theorem mat_iso {B : Type} [Fintype B] [DecidableEq B] {g : Matrix B B ℤ} (hg : IsUnit g) : ∃ L : (B → ℂ) ≃L[ℂ] (B → ℂ), ∀ v i, L v i = ∑ j, (g i j : ℂ) * v j := by
  have h1 : IsUnit (g.map (Int.castRingHom ℂ)) := hg.map (Int.castRingHom ℂ).mapMatrix
  obtain ⟨u, hu⟩ := h1
  let L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.ofLinearMap (Matrix.toLin' u.1) (Matrix.toLin' (u⁻¹).1)
    (by rw [← Matrix.toLin'_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.toLin'_one]) (by rw [← Matrix.toLin'_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.toLin'_one])
  refine ⟨L.toContinuousLinearEquiv, fun v i => ?_⟩
  show Matrix.toLin' u.1 v i = _
  rw [Matrix.toLin'_apply, hu]
  rfl

end STABZ

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace STABZ

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open BRCHART VIII10C.DG

section Chart

variable {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem cl_cont : Continuous (cl : Stab B → StabBr B) := continuous_quotient_mk'

theorem cl_open : IsOpenMap (cl : Stab B → StabBr B) := quo_open _

theorem cl_surj : Function.Surjective (cl : Stab B → StabBr B) := Quotient.mk''_surjective

/-- a property of the classes near `σ` holds near the class of `σ` -/
theorem cl_ev {σ : Stab B} {p : StabBr B → Prop} (h : ∀ᶠ τ in 𝓝 σ, p (cl τ)) : ∀ᶠ y in 𝓝 (cl σ), p y := cl_open.nhds_le σ h

variable [DecidableEq B] {A : TropAtlas} {S : B → DQ B}

/-- the local form of the hypothesis: near each `σ` the central charge is a linear image of a chart of the source after `Ω` -/
def Loc (A : TropAtlas) (S : B → DQ B) (Ω : StabBr B ≃ₜ A.S) : Prop :=
  ∀ σ : Stab B, ∃ (e : OpenPartialHomeomorph A.S (B → ℂ)) (L : (B → ℂ) ≃L[ℂ] (B → ℂ)), IsChart A e ∧ Ω (cl σ) ∈ e.source ∧ ∀ᶠ τ in 𝓝 σ, Ω (cl τ) ∈ e.source ∧ Zc S τ = L (e (Ω (cl τ)))

theorem loc_of (hE : ∀ τ ∈ Sig A, ∀ s : A.V, τ ⊆ sig A s → Nonempty (B ≃ A.I s) ∧ ∀ o : B ≃ A.I s, ∃ (e : OpenPartialHomeomorph A.S (B → ℂ)) (w : A.X × A.X → A.I s → ℂ),
      IsChart A e ∧ IsVarpi A s τ w ∧ e.source = {p | p.1 ∈ U A (sig A s) τ} ∧ ∀ p ∈ e.source, ∀ i, e p i = w p.1 (o i))
    (hU : ∀ τ ∈ Sig A, ∀ s : A.V, τ ⊆ sig A s → ∀ w w', IsVarpi A s τ w → IsVarpi A s τ w' → Set.EqOn w w' (U A (sig A s) τ)) (H : BR94Z A S) : ∃ Ω : StabBr B ≃ₜ A.S, Loc A S Ω := by
  obtain ⟨Ω, H⟩ := H
  refine ⟨Ω, fun σ => ?_⟩
  obtain ⟨s, τ, w, o, T, g, hτ, hs, hw, hF, hg, hT, -, hZ⟩ := H σ
  obtain ⟨e, w', h1, h2, h3, h4⟩ := (hE τ hτ s hs).2 o
  obtain ⟨L, hL⟩ := mat_iso hg
  have h5 : Ω (cl σ) ∈ e.source := by rw [h3]; exact ⟨hF.1, τ, hτ, subset_rfl, hF.2⟩
  have h6 : ∀ᶠ σ' in 𝓝 σ, Ω (cl σ') ∈ e.source := (Ω.continuous.comp cl_cont).continuousAt.eventually (e.open_source.mem_nhds h5)
  refine ⟨e, L.symm, h1, h5, ?_⟩
  filter_upwards [h6, hZ] with σ' h7 h8
  refine ⟨h7, ?_⟩
  rw [L.eq_symm_apply]
  funext i
  have h9 : (Ω (cl σ')).1 ∈ U A (sig A s) τ := by rw [h3] at h7; exact h7
  have h10 : e (Ω (cl σ')) i = σ'.Z (T i) := (h4 _ h7 i).trans ((congrFun (hU τ hτ s hs w' w h2 hw h9) (o i)).trans (h8 i))
  have h11 : σ'.Z (T i) = ∑ j, (g i j : ℂ) * σ'.Z (S j) := hT σ'.Z (isAdd_Z σ') i
  have h12 : L (Zc S σ') i = ∑ j, (g i j : ℂ) * σ'.Z (S j) := hL (Zc S σ') i
  exact h12.trans (h11.symm.trans h10.symm)

/-- a chart of the central charge is, near each class, a linear image of a chart of the source after `Ω` -/
theorem lin_of {Ω : StabBr B ≃ₜ A.S} (hL : Loc A S Ω) [cA : ChartedSpace (B → ℂ) A.S] (hA : IsAtlas A cA) {h : OpenPartialHomeomorph (StabBr B) (B → ℂ)} (hh : IsZChart S h) : LinCh Ω h := by
  intro x hx
  obtain ⟨σ, rfl, h1⟩ := hh x hx
  obtain ⟨e, L, h2, h3, h4⟩ := hL σ
  have he : e ∈ cA.atlas := by rw [hA]; exact h2
  refine ⟨e, he, L, h3, cl_ev (p := fun y => h y = L (e (Ω y))) ?_⟩
  filter_upwards [h1, h4] with τ a b
  rw [a, b.2]

/-- there is a chart of the central charge at each class -/
theorem chart_ex {Ω : StabBr B ≃ₜ A.S} (hL : Loc A S Ω) (x : StabBr B) : ∃ h, IsZChart S h ∧ x ∈ h.source := by
  obtain ⟨σ, rfl⟩ := cl_surj x
  obtain ⟨e, L, h2, h3, h4⟩ := hL σ
  obtain ⟨V, h5, h6, h7⟩ := eventually_nhds_iff.1 h4
  refine ⟨((Ω.toOpenPartialHomeomorph.trans e).trans L.toHomeomorph.toOpenPartialHomeomorph).restrOpen (cl '' V) (cl_open _ h6), ?_, ?_⟩
  · intro x hx
    rw [OpenPartialHomeomorph.restrOpen_source] at hx
    obtain ⟨σ', h8, rfl⟩ := hx.2
    refine ⟨σ', rfl, ?_⟩
    filter_upwards [h6.mem_nhds h8] with τ hτ
    exact (h5 τ hτ).2.symm
  · rw [OpenPartialHomeomorph.restrOpen_source]
    refine ⟨?_, σ, h7, rfl⟩
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and, and_true]
    exact h3

end Chart

section Sol

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem lin_sum (K : (B → ℂ) →ₗ[ℂ] (B → ℂ)) (v : B → ℂ) (i : B) : K v i = ∑ j, K (fun k => if j = k then 1 else 0) i * v j := by
  rw [LinearMap.pi_apply_eq_sum_univ K v, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- a linear isomorphism takes a frame of solutions to a frame of solutions -/
theorem frame_lin {G : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (h : IsFrame cs χ G z₀) (L : (B → ℂ) ≃L[ℂ] (B → ℂ)) : IsFrame cs χ (fun z => L (G z)) z₀ := by
  obtain ⟨h1, ⟨N, h2⟩, h3⟩ := h
  refine ⟨fun i => ?_, ⟨N.trans L, ?_⟩, fun f hf => ?_⟩
  · have : (fun z => L (G z) i) = fun z => ∑ j, L (fun k => if j = k then 1 else 0) i * G z j := funext fun z => lin_sum L.toLinearEquiv.toLinearMap (G z) i
    rw [this]
    exact CLHREAL.sol_sum cs χ Finset.univ h1 _
  · have : fderiv ℂ (fun z => L (G z)) z₀ = (L : (B → ℂ) →L[ℂ] (B → ℂ)).comp (fderiv ℂ G z₀) := L.comp_fderiv (f := G)
    rw [this, ← h2]; rfl
  · obtain ⟨c, hc⟩ := h3 f hf
    refine ⟨fun j => ∑ i, c i * L.symm (fun k => if j = k then 1 else 0) i, ?_⟩
    filter_upwards [hc] with z hz
    rw [hz]
    have h4 : ∀ i, G z i = ∑ j, L.symm (fun k => if j = k then 1 else 0) i * L (G z) j := fun i => by
      have := lin_sum L.symm.toLinearEquiv.toLinearMap (L (G z)) i
      exact (congrFun (L.symm_apply_apply (G z)) i).symm.trans this
    calc ∑ i, c i * G z i = ∑ i, ∑ j, c i * (L.symm (fun k => if j = k then 1 else 0) i * L (G z) j) := Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, ← h4 i]
      _ = ∑ j, ∑ i, c i * (L.symm (fun k => if j = k then 1 else 0) i * L (G z) j) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

end Sol

theorem unitProof_STABZ : UNIT_STABZ := by
  intro B W _ _ M _ _ cs hM hs χ _ _ hQ A s₀ e₀ he S hS H
  obtain ⟨t, f, hf⟩ := VIII10C.orient_belongs cs hM hs hQ χ A s₀ e₀ he
  obtain ⟨-, ⟨Ψ, hΨ, -, -, h5⟩, -⟩ := HOLALL.unitProof_HOLALL B W M cs hM χ
  obtain ⟨T, hT, -⟩ := h5 A t f hf
  obtain ⟨⟨-, -, c1⟩, -, c2, ⟨cA, hcA⟩, c3⟩ := unitProof_BRCHART B W M cs hM χ A t f hf
  obtain ⟨Ω, hL⟩ := loc_of c2 (fun τ hτ s hs => (c1 τ hτ s hs).2.2.2) H
  refine ⟨⟨⟨{h | IsZChart S h}, fun x => (chart_ex hL x).choose, fun x => (chart_ex hL x).choose_spec.2, fun x => (chart_ex hL x).choose_spec.1⟩, rfl⟩, fun c hc => ?_⟩
  let _ := c
  have hch : ∀ h ∈ atlas (B → ℂ) (StabBr B), IsZChart S h := fun h hh => by have : h ∈ c.atlas := hh; rw [hc] at this; exact this
  have key : ∀ cA : ChartedSpace (B → ℂ) A.S, IsAtlas A cA → letI := cA; IsManifold 𝓘(ℂ, B → ℂ) ω A.S ∧ ∀ h ∈ atlas (B → ℂ) (StabBr B), LinCh Ω h := fun cA hcA =>
    letI := cA; ⟨(c3 cA hcA).1, fun h hh => lin_of hL hcA (hch h hh)⟩
  let _ := cA
  let _ := CLMFD.sCharted χ hM
  have hmf := (key cA hcA).1
  have hlin := (key cA hcA).2
  obtain ⟨-, c4, -⟩ := c3 cA hcA
  obtain ⟨⟨Θ, hΘ⟩, hiff⟩ := c4 T hT
  have hP : IsPer cs χ Ψ.toHomeomorph := CLMFD.per_of_hol hM (Φ := Ψ.toHomeomorph) Ψ.symm.contMDiff hΨ
  let Ξ : StabBr B ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Orb cs := (linDiffeo hlin).trans (Ψ.trans Θ).symm
  have hΞ : ∀ (τ : Stab B) (e : Reg cs), Ξ (cl τ) = oc cs e → Ω (cl τ) = Θ (Ψ (oc cs e)) := fun τ e h => by
    rw [← h]; exact ((Ψ.trans Θ).apply_symm_apply (Ω (cl τ))).symm
  have h3 : ∀ (σ : Stab B) (e : Reg cs), Ξ (cl σ) = oc cs e → ∃ G, IsFrame cs χ G (vc cs e.1) ∧ ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, Ξ (cl p.1) = oc cs p.2 → Zc S p.1 = G (vc cs p.2.1) := by
    intro σ e hσ
    obtain ⟨ε, L, a1, a2, a3⟩ := hL σ
    obtain ⟨α, b1, b2⟩ := (hiff ε).1 a1
    have b3 : ∀ e' : Reg cs, ∃ h : (T (Ψ (oc cs e')).1.1, T (Ψ (oc cs e')).1.2) ∈ A.S, Θ (Ψ (oc cs e')) = ⟨_, h⟩ := fun e' => ⟨hΘ (Ψ (oc cs e')) ▸ (Θ (Ψ (oc cs e'))).2, Subtype.ext (hΘ _)⟩
    obtain ⟨b4, b5⟩ := b3 e
    have b6 : (Ψ (oc cs e)).1 ∈ Ut χ α := (b1 _ b4).1 (by rw [← b5, ← hΞ σ e hσ]; exact a2)
    obtain ⟨G, g1, g2, g3, g4⟩ := hP e α b6
    refine ⟨fun z => L (G z), frame_lin cs χ ⟨g2, g3, g4⟩ L, ?_⟩
    filter_upwards [a3.prod_inl (𝓝 e), g1.prod_inr (𝓝 σ)] with p p1 p2 p3
    obtain ⟨b7, b8⟩ := b3 p.2
    have b9 := hΞ p.1 p.2 p3
    rw [p1.2, b9, b8]
    have b10 : (Ψ (oc cs p.2)).1 ∈ Ut χ α := (b1 _ b7).1 (by rw [← b8, ← b9]; exact p1.1)
    exact congrArg L ((b2 _ b10 b7).trans p2)
  refine ⟨lin_mfd hlin, fun cA' hcA' => ?_, Ξ, h3, fun σ e h t₀ => ?_⟩
  · let _ := cA'
    have hmf' := (key cA' hcA').1
    exact ⟨linDiffeo (key cA' hcA').2⟩
  · obtain ⟨G, g1, g2⟩ := h3 (σ t₀) (e t₀) (h t₀)
    refine ⟨G, g1, ?_⟩
    have : Tendsto (fun t => (σ t, e t)) (𝓝 t₀) (𝓝 (σ t₀) ×ˢ 𝓝 (e t₀)) := (σ.continuous.tendsto t₀).prodMk (e.continuous.tendsto t₀)
    filter_upwards [this.eventually g2] with t ht
    exact ht (h t)

end STABZ

end

section

namespace STABZ

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab

open scoped ZeroObject

universe v u

theorem sum_nonpos_zero : ∀ l : List ℝ, (∀ x ∈ l, x ≤ 0) → l.sum ≤ 0 ∧ (l.sum = 0 → ∀ x ∈ l, x = 0)
  | [], _ => ⟨le_rfl, fun _ x hx => absurd hx List.not_mem_nil⟩
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := sum_nonpos_zero l fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h3 := h a List.mem_cons_self
    rw [List.sum_cons]
    refine ⟨by linarith, fun h4 x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · linarith
    · exact h2 (by linarith) x hx

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {P : ℝ → C → Prop} {σ τ : Cond C}

theorem hn_mem {E : C} {l : List (ℝ × C)} (h : HN P E l) : ∀ p ∈ l, P p.1 p.2 ∧ ¬ IsZero p.2 := by
  induction h with
  | nil _ => exact fun p hp => absurd hp List.not_mem_nil
  | snoc f g k h1 h2 h3 h4 h5 ih =>
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact ih p hp
    · rw [List.mem_singleton.1 hp]; exact ⟨h3, h4⟩

theorem hn_Z {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) : σ.Z E = (l.map fun p => σ.Z p.2).sum := by
  induction h with
  | nil h0 => exact add_zero' σ.add h0
  | snoc f g k h1 h2 h3 h4 h5 ih => rw [List.map_append, List.sum_append, ← ih]; simpa using σ.add _ h2

theorem hn_nil {E : C} (h : HN P E []) : IsZero E := by
  generalize hl : ([] : List (ℝ × C)) = l at h
  cases h with
  | nil h => exact h
  | snoc f g k h1 h2 h3 h4 h5 => exact absurd hl.symm (by simp)

theorem bot_snoc (l : List (ℝ × C)) (q : ℝ × C) : bot (l ++ [q]) = q.1 := by unfold bot; simp

theorem top_snoc (l : List (ℝ × C)) (q : ℝ × C) : top (l ++ [q]) = if l = [] then q.1 else top l := by
  cases l with
  | nil => rfl
  | cons a l => rfl

theorem hn_bd {E : C} {l : List (ℝ × C)} (h : HN P E l) : ∀ p ∈ l, bot l ≤ p.1 ∧ p.1 ≤ top l := by
  induction h with
  | nil _ => exact fun p hp => absurd hp List.not_mem_nil
  | @snoc E' E A l φ f g k h1 h2 h3 h4 h5 ih =>
    intro p hp
    rw [bot_snoc, top_snoc]
    rcases List.mem_append.1 hp with hp | hp
    · rw [ite_eq_right (List.ne_nil_of_mem hp)]
      exact ⟨(h5 p hp).le, (ih p hp).2⟩
    · rw [List.mem_singleton.1 hp]
      refine ⟨le_rfl, ?_⟩
      split_ifs with h
      · exact le_rfl
      · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil l h
        exact (h5 q hq).le.trans (ih q hq).2

theorem bot_mem {E : C} {l : List (ℝ × C)} (h : HN P E l) (hl : l ≠ []) : ∃ p ∈ l, p.1 = bot l := by
  cases h with
  | nil _ => exact absurd rfl hl
  | snoc f g k h1 h2 h3 h4 h5 => exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), (bot_snoc _ _).symm⟩

/-- there is no map from a semistable object of a phase greater than all phases of `E` -/
theorem hom_zero {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) {χ : ℝ} {X : C} (hX : σ.P χ X) : (∀ p ∈ l, p.1 < χ) → ∀ f : X ⟶ E, f = 0 := by
  induction h with
  | nil h0 => exact fun _ f => h0.eq_of_tgt _ _
  | snoc f g k h1 h2 h3 h4 h5 ih =>
    intro hl u
    have h6 : u ≫ g = 0 := σ.hom (hl _ (List.mem_append_right _ (List.mem_singleton_self _))) hX h3 _
    obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ h2 u h6
    have h7 : w = 0 := ih (fun p hp => hl p (List.mem_append_left _ hp)) w
    rw [hw, h7]; exact zero_comp

/-- a map `f : X → E_1` with `f ≫ (E_1 → E_2) = 0` is 0 if there is no map from `X[1]` to the third object -/
theorem lift_zero {E' E A X : C} {f : E' ⟶ E} {g : E ⟶ A} {k : A ⟶ E'⟦(1 : ℤ)⟧} (hT : Triangle.mk f g k ∈ distTriang C) {u : X ⟶ E'} (hu : u ≫ f = 0) (h : ∀ w : X⟦(1 : ℤ)⟧ ⟶ A, w = 0) : u = 0 := by
  have h1 : u⟦(1 : ℤ)⟧' ≫ f⟦(1 : ℤ)⟧' = 0 := by rw [← Functor.map_comp, hu, Functor.map_zero]
  obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₁ _ hT (u⟦(1 : ℤ)⟧') h1
  rw [h w, zero_comp] at hw
  exact (shiftFunctor C (1 : ℤ)).map_injective (by rw [hw, Functor.map_zero])

/-- there is a non-zero map to `E` from a semistable object of the largest phase -/
theorem hom_top {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) (hl : l ≠ []) : ∃ (X : C) (f : X ⟶ E), σ.P (top l) X ∧ f ≠ 0 := by
  induction h with
  | nil h0 => exact absurd rfl hl
  | @snoc E' E A l φ f g k h1 h2 h3 h4 h5 ih =>
    rw [top_snoc]
    split_ifs with h
    · subst h
      have h6 : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ h2).1 (hn_nil h1)
      refine ⟨A, inv g, h3, fun h7 => h4 ?_⟩
      rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id g, h7, zero_comp]
    · obtain ⟨X, u, hX, hu⟩ := ih h
      refine ⟨X, u ≫ f, hX, fun h6 => hu (lift_zero h2 h6 fun w => ?_)⟩
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil l h
      exact σ.hom (((h5 q hq).trans_le (hn_bd h1 q hq).2).trans (lt_add_one _)) (σ.shift.2 hX) h3 w

/-- the filtration of a semistable object -/
theorem hn_one {φ : ℝ} {E : C} (h : P φ E) (hE : ¬ IsZero E) : HN P E [(φ, E)] :=
  .snoc (l := []) (0 : (0 : C) ⟶ E) (𝟙 E) 0 (.nil (isZero_zero C)) (contractible_distinguished₁ E) h hE fun p hp => absurd hp List.not_mem_nil

theorem dst_bd (hd : dst σ τ < 1) {E : C} (hE : ¬ IsZero E) {l l' : List (ℝ × C)} (h : HN σ.P E l) (h' : HN τ.P E l') : |top l - top l'| < 1 ∧ |bot l - bot l'| < 1 := by
  have h1 : ENNReal.ofReal (max (max |top l - top l'| |bot l - bot l'|) |Real.log (mass σ l / mass τ l')|) ≤ dst σ τ :=
    le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le l (le_iSup_of_le l' (le_iSup_of_le h (le_iSup_of_le h' le_rfl)))))
  have h2 := ENNReal.ofReal_lt_one.1 (h1.trans_lt hd)
  exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt h2, ((le_max_right _ _).trans (le_max_left _ _)).trans_lt h2⟩

/-- the imaginary part of `z e^(-iπφ)` -/
noncomputable def imr (φ : ℝ) (z : ℂ) : ℝ := (z * Complex.exp (-(Real.pi * φ * Complex.I))).im

theorem imr_sum (φ : ℝ) (l : List ℂ) : imr φ l.sum = (l.map (imr φ)).sum := by
  induction l with
  | nil => simp [imr]
  | cons a l ih => rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih]; unfold imr; rw [add_mul, Complex.add_im]

theorem imr_P (φ : ℝ) {ψ : ℝ} {A : C} (h : σ.P ψ A) (hA : ¬ IsZero A) : ∃ m : ℝ, 0 < m ∧ imr φ (σ.Z A) = m * Real.sin (Real.pi * (ψ - φ)) := by
  obtain ⟨m, hm, h1⟩ := σ.charge h hA
  refine ⟨m, hm, ?_⟩
  unfold imr
  have h2 : (m : ℂ) * Complex.exp (Real.pi * ψ * Complex.I) * Complex.exp (-(Real.pi * φ * Complex.I)) = (m : ℂ) * Complex.exp (((Real.pi * (ψ - φ) : ℝ) : ℂ) * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, h2, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

end Gen

end STABZ

end

section

namespace STABZ

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab

open scoped ZeroObject

universe v u

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {σ τ ρ : Cond C}

theorem dst_symm (σ τ : Cond C) : dst σ τ = dst τ σ := by
  have h : ∀ σ τ : Cond C, dst σ τ ≤ dst τ σ := fun σ τ => by
    refine iSup_le fun E => iSup_le fun hE => iSup_le fun l => iSup_le fun m => iSup_le fun hl => iSup_le fun hm => ?_
    have h1 : |Real.log (mass σ l / mass τ m)| = |Real.log (mass τ m / mass σ l)| := by rw [← inv_div, Real.log_inv, abs_neg]
    rw [abs_sub_comm (top l), abs_sub_comm (bot l), h1]
    exact le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le m (le_iSup_of_le l (le_iSup_of_le hm (le_iSup_of_le hl le_rfl)))))
  exact le_antisymm (h σ τ) (h τ σ)

theorem mass_pos {E : C} (hE : ¬ IsZero E) {l : List (ℝ × C)} (h : HN σ.P E l) : 0 < mass σ l := by
  unfold mass
  refine List.sum_pos _ (fun x hx => ?_) fun h1 => hE (hn_nil (List.map_eq_nil_iff.1 h1 ▸ h))
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h1, h2⟩ := hn_mem h p hp
  obtain ⟨m, hm, h3⟩ := σ.charge h1 h2
  rw [norm_pos_iff, h3]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne') (Complex.exp_ne_zero _)

theorem dst_tri (σ τ ρ : Cond C) : dst σ ρ ≤ dst σ τ + dst τ ρ := by
  refine iSup_le fun E => iSup_le fun hE => iSup_le fun l => iSup_le fun m => iSup_le fun hl => iSup_le fun hm => ?_
  obtain ⟨n, hn⟩ := τ.hn E
  have h1 : ENNReal.ofReal (max (max |top l - top n| |bot l - bot n|) |Real.log (mass σ l / mass τ n)|) ≤ dst σ τ :=
    le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le l (le_iSup_of_le n (le_iSup_of_le hl (le_iSup_of_le hn le_rfl)))))
  have h2 : ENNReal.ofReal (max (max |top n - top m| |bot n - bot m|) |Real.log (mass τ n / mass ρ m)|) ≤ dst τ ρ :=
    le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le n (le_iSup_of_le m (le_iSup_of_le hn (le_iSup_of_le hm le_rfl)))))
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← ENNReal.ofReal_add (le_max_of_le_right (abs_nonneg _)) (le_max_of_le_right (abs_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have a1 := (mass_pos hE hl).ne'
  have a2 := (mass_pos hE hn).ne'
  have a3 := (mass_pos hE hm).ne'
  have h3 : Real.log (mass σ l / mass ρ m) = Real.log (mass σ l / mass τ n) + Real.log (mass τ n / mass ρ m) := by
    rw [Real.log_div a1 a3, Real.log_div a1 a2, Real.log_div a2 a3]; ring
  refine max_le (max_le ?_ ?_) ?_
  · exact (abs_sub_le _ (top n) _).trans (add_le_add ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (abs_sub_le _ (bot n) _).trans (add_le_add ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)))
  · rw [h3]; exact (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- the step `A` of the filtration of `F` for `τ` with the phases greater than `φ`: if there is no map to `F` from the `σ`-semistable objects of phase greater than `φ`, then there is none to `A` -/
theorem stage (hd : dst σ τ < 1) (φ : ℝ) {F : C} {l : List (ℝ × C)} (h : HN τ.P F l) : (∀ ψ, φ < ψ → ∀ X, σ.P ψ X → ∀ f : X ⟶ F, f = 0) →
    ∃ (A : C) (l1 l2 : List (ℝ × C)), HN τ.P A l1 ∧ l = l1 ++ l2 ∧ (∀ p ∈ l1, φ < p.1) ∧ (∀ p ∈ l2, p.1 ≤ φ) ∧ ∀ ψ, φ < ψ → ∀ X, σ.P ψ X → ∀ f : X ⟶ A, f = 0 := by
  induction h with
  | @nil E h0 => exact fun h => ⟨E, [], [], .nil h0, rfl, fun p hp => absurd hp List.not_mem_nil, fun p hp => absurd hp List.not_mem_nil, h⟩
  | @snoc E' E A l φn f g k h1 h2 h3 h4 h5 ih =>
    intro h
    rcases lt_or_ge φ φn with h6 | h6
    · refine ⟨E, l ++ [(φn, A)], [], .snoc f g k h1 h2 h3 h4 h5, (List.append_nil _).symm, fun p hp => ?_, fun p hp => absurd hp List.not_mem_nil, h⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact h6.trans (h5 p hp)
      · rw [List.mem_singleton.1 hp]; exact h6
    · obtain ⟨A', l1, l2, b1, b2, b3, b4, b5⟩ := ih fun ψ hψ X hX u => lift_zero h2 (h ψ hψ X hX (u ≫ f)) fun w => by
        obtain ⟨m, hm⟩ := σ.hn A
        have h7 := (dst_bd hd h4 hm (hn_one h3 h4)).1
        have h8 : top [(φn, A)] = φn := rfl
        rw [h8] at h7
        exact hom_zero hm (σ.shift.2 hX) (fun p hp => by have := (hn_bd hm p hp).2; have := (abs_lt.1 h7).2; linarith) w
      refine ⟨A', l1, l2 ++ [(φn, A)], b1, by rw [b2, List.append_assoc], b3, fun p hp => ?_, b5⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact b4 p hp
      · rw [List.mem_singleton.1 hp]; exact h6

theorem sin_neg' {x : ℝ} (h1 : -1 < x) (h2 : x < 0) : Real.sin (Real.pi * x) < 0 :=
  Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos h2) (by nlinarith [Real.pi_pos])

theorem sin_pos' {x : ℝ} (h1 : 0 < x) (h2 : x < 1) : 0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h1) (by nlinarith [Real.pi_pos])

/-- one half of Bridgeland's Lemma 6.4 -/
theorem semi_eq (hZ : σ.Z = τ.Z) (hd : dst σ τ < 1) {φ : ℝ} {E : C} (h : σ.P φ E) : τ.P φ E := by
  by_cases hE : IsZero E
  · exact τ.zero hE
  obtain ⟨l, hl⟩ := τ.hn E
  have h1 := dst_bd hd hE (hn_one h hE) hl
  have h2 : top [(φ, E)] = φ := rfl
  have h3 : bot [(φ, E)] = φ := rfl
  rw [h2, h3] at h1
  have h4 := abs_lt.1 h1.1
  have h5 := abs_lt.1 h1.2
  have him : ∀ {ρ : Cond C} {F : C} {m : List (ℝ × C)}, HN ρ.P F m → imr φ (ρ.Z F) = (m.map fun p => imr φ (ρ.Z p.2)).sum := fun hm => by
    rw [hn_Z hm, imr_sum, List.map_map]; rfl
  obtain ⟨A, l1, l2, b1, b2, b3, b4, b5⟩ := stage hd φ hl fun ψ hψ X hX f => σ.hom hψ hX h f
  have b6 : l1 = [] := by
    by_contra hne
    obtain ⟨X, f, -, hf⟩ := hom_top b1 hne
    have hA : ¬ IsZero A := fun h => hf (h.eq_of_tgt _ _)
    obtain ⟨m, hm⟩ := σ.hn A
    have hm0 : m ≠ [] := fun h => hA (hn_nil (h ▸ hm))
    obtain ⟨X', f', hX', hf'⟩ := hom_top hm hm0
    have c1 : top m ≤ φ := by by_contra h6; exact hf' (b5 _ (not_le.1 h6) X' hX' f')
    obtain ⟨q, hq, hq'⟩ := bot_mem b1 hne
    have c2 := (abs_lt.1 (dst_bd hd hA hm b1).2).1
    have c3 := b3 q hq
    have c4 : (m.map fun p => imr φ (σ.Z p.2)).sum ≤ 0 := (sum_nonpos_zero _ fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨d1, d2⟩ := hn_mem hm p hp
      obtain ⟨a, ha, h7⟩ := imr_P φ d1 d2
      have d3 := hn_bd hm p hp
      show imr φ (σ.Z p.2) ≤ 0
      rw [h7]
      rcases eq_or_lt_of_le (d3.2.trans c1) with d4 | d4
      · rw [d4, sub_self, mul_zero, Real.sin_zero, mul_zero]
      · exact (mul_neg_of_pos_of_neg ha (sin_neg' (by linarith) (by linarith))).le).1
    have c5 : 0 < (l1.map fun p => imr φ (τ.Z p.2)).sum := List.sum_pos _ (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨d1, d2⟩ := hn_mem b1 p hp
      obtain ⟨a, ha, h7⟩ := imr_P φ d1 d2
      have d3 := (hn_bd hl p (b2 ▸ List.mem_append_left _ hp)).2
      show 0 < imr φ (τ.Z p.2)
      rw [h7]
      exact mul_pos ha (sin_pos' (by have := b3 p hp; linarith) (by linarith))) fun h => hne (List.map_eq_nil_iff.1 h)
    rw [← him hm, hZ, him b1] at c4
    exact absurd c5 (not_lt.2 c4)
  have b7 : ∀ p ∈ l, p.1 ≤ φ := fun p hp => b4 p (by rw [b2, b6, List.nil_append] at hp; exact hp)
  have b8 : ∀ p ∈ l, imr φ (τ.Z p.2) ≤ 0 ∧ (imr φ (τ.Z p.2) = 0 → p.1 = φ) := fun p hp => by
    obtain ⟨d1, d2⟩ := hn_mem hl p hp
    obtain ⟨a, ha, h7⟩ := imr_P φ d1 d2
    rcases eq_or_lt_of_le (b7 p hp) with d4 | d4
    · rw [h7, d4, sub_self, mul_zero, Real.sin_zero, mul_zero]; exact ⟨le_rfl, fun _ => rfl⟩
    · have d5 := (hn_bd hl p hp).1
      have d6 := mul_neg_of_pos_of_neg ha (sin_neg' (x := p.1 - φ) (by linarith) (by linarith))
      rw [h7]; exact ⟨d6.le, fun h => absurd h d6.ne⟩
  have b9 : (l.map fun p => imr φ (τ.Z p.2)).sum = 0 := by
    obtain ⟨a, -, h7⟩ := imr_P φ h hE
    rw [← him hl, ← hZ, h7, sub_self, mul_zero, Real.sin_zero, mul_zero]
  have b10 : ∀ p ∈ l, p.1 = φ := fun p hp => (b8 p hp).2 ((sum_nonpos_zero _ fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact (b8 p hp).1).2 b9 _ (List.mem_map_of_mem hp))
  cases hl with
  | nil h0 => exact absurd h0 hE
  | @snoc E' _ A' l' φn f g k e1 e2 e3 e4 e5 =>
    have e6 : φn = φ := b10 _ (List.mem_append_right _ (List.mem_singleton_self _))
    have e7 : l' = [] := by
      by_contra hne
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil l' hne
      have := e5 q hq
      rw [b10 q (List.mem_append_left _ hq), e6] at this
      exact lt_irrefl _ this
    subst e7
    have e8 : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ e2).1 (hn_nil e1)
    exact τ.iso (e6 ▸ e3) (asIso g).symm

/-- **Bridgeland 2007, Lemma 6.4**: two stability conditions with the same central charge and distance less than 1 are equal. -/
theorem uniq (hZ : σ.Z = τ.Z) (hd : dst σ τ < 1) : σ = τ := by
  have hP : σ.P = τ.P := by
    funext φ E
    exact propext ⟨semi_eq hZ hd, semi_eq hZ.symm (dst_symm σ τ ▸ hd)⟩
  cases σ; cases τ
  cases hZ; cases hP; rfl

/-- the ball with its centre is an open neighbourhood -/
def Bl (σ : Cond C) (r : ENNReal) : Set (Cond C) := insert σ {τ | dst σ τ < r}

theorem bl_open (σ : Cond C) {r : ENNReal} (hr : 0 < r) : IsOpen (Bl σ r) := by
  rintro τ (rfl | h)
  · exact ⟨r, hr, fun ρ h => Or.inr h⟩
  · have h : dst σ τ < r := h
    refine ⟨r - dst σ τ, tsub_pos_of_lt h, fun ρ h1 => Or.inr ?_⟩
    exact (dst_tri σ τ ρ).trans_lt ((ENNReal.add_lt_add_left h.ne_top h1).trans_eq (add_tsub_cancel_of_le h.le))

theorem bl_sub {σ : Cond C} {U : Set (Cond C)} (hU : IsOpen U) (h : σ ∈ U) : ∃ r, 0 < r ∧ Bl σ r ⊆ U := by
  obtain ⟨r, h1, h2⟩ := hU σ h
  exact ⟨r, h1, fun τ hτ => hτ.elim (fun e => e ▸ h) (h2 τ)⟩

end Gen

end STABZ

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace STABZ

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open BRCHART VIII10C.DG VIII10C.CatStab

section Cov

variable {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- the group `Br(D)`, as a group of permutations of `Stab(D)` -/
noncomputable abbrev Gr (B : Type) [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] : Subgroup (Equiv.Perm (Stab B)) := Br (C := DQ B) fun S => ∃ i : B, IsSimpleAt i S

theorem cl_iff (σ τ : Stab B) : cl σ = cl τ ↔ ∃ g : Gr B, g • τ = σ := Quotient.eq''.trans MulAction.orbitRel_apply

theorem cl_smul (g : Gr B) (τ : Stab B) : cl (g • τ) = cl τ := (cl_iff _ _).2 ⟨g, rfl⟩

theorem bl_smul (g : Gr B) (σ τ : Stab B) (r : ENNReal) : g • τ ∈ Bl (g • σ) r ↔ τ ∈ Bl σ r := by
  have h1 : dst (g • σ) (g • τ) = dst σ τ := br_dst g.2 σ τ
  have h2 : g • τ = g • σ ↔ τ = σ := (MulAction.injective g).eq_iff
  show (g • τ = g • σ ∨ dst (g • σ) (g • τ) < r) ↔ (τ = σ ∨ dst σ τ < r)
  rw [h1, h2]

/-- the fibre with the discrete topology -/
def Fib (σ₀ : Stab B) : Type 1 := {τ : Stab B // cl τ = cl σ₀}

instance (σ₀ : Stab B) : TopologicalSpace (Fib σ₀) := ⊥

instance (σ₀ : Stab B) : DiscreteTopology (Fib σ₀) := ⟨rfl⟩

instance (σ₀ : Stab B) : Nonempty (Fib σ₀) := ⟨⟨σ₀, rfl⟩⟩

variable [DecidableEq B] {A : TropAtlas} {S : B → DQ B}

/-- two stability conditions with the same charges of the `S_i` have the same central charge -/
theorem Z_eq (hK : K0Gen S) {σ τ : Stab B} (h : Zc S σ = Zc S τ) : σ.Z = τ.Z := by
  funext E
  exact sub_eq_zero.1 (hK (fun E => σ.Z E - τ.Z E) (isAdd_sub (isAdd_Z σ) (isAdd_Z τ)) (fun i => sub_eq_zero.2 (congrFun h i)) E)

/-- near `σ₀` no two stability conditions have the same class -/
theorem ball_inj {Ω : StabBr B ≃ₜ A.S} (hL : Loc A S Ω) (hK : K0Gen S) (σ₀ : Stab B) : ∃ r : ENNReal, 0 < r ∧ ∀ α ∈ Bl σ₀ r, ∀ β ∈ Bl σ₀ r, cl α = cl β → α = β := by
  obtain ⟨e, L, -, -, h3⟩ := hL σ₀
  obtain ⟨V, h5, h6, h7⟩ := eventually_nhds_iff.1 h3
  obtain ⟨r, h8, h9⟩ := bl_sub h6 h7
  have hlt : ∀ {x : ENNReal}, x < min r (1 / 2) → x < 1 / 2 := fun h => h.trans_le (min_le_right _ _)
  have hle : (1 / 2 : ENNReal) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  refine ⟨min r (1 / 2), lt_min h8 (ENNReal.half_pos one_ne_zero), fun α hα β hβ h => ?_⟩
  have hsub : ∀ γ ∈ Bl σ₀ (min r (1 / 2)), γ ∈ V := fun γ hγ => h9 (hγ.imp id fun h : dst σ₀ γ < _ => h.trans_le (min_le_left _ _))
  have hZ : α.Z = β.Z := Z_eq hK (by rw [(h5 α (hsub α hα)).2, (h5 β (hsub β hβ)).2, h])
  rcases hα with rfl | hα
  · rcases hβ with rfl | hβ
    · rfl
    · exact uniq hZ ((hlt hβ).trans hle)
  · rcases hβ with rfl | hβ
    · exact (uniq hZ.symm ((hlt hα).trans hle)).symm
    · refine uniq hZ ((dst_tri α σ₀ β).trans_lt ?_)
      rw [dst_symm α σ₀]
      exact (ENNReal.add_lt_add (hlt hα) (hlt hβ)).trans_eq (ENNReal.add_halves 1)

theorem cl_cov {Ω : StabBr B ≃ₜ A.S} (hL : Loc A S Ω) (hK : K0Gen S) : IsCoveringMap (cl : Stab B → StabBr B) := by
  intro x
  obtain ⟨σ₀, rfl⟩ := cl_surj x
  obtain ⟨r, hr, hinj⟩ := ball_inj hL hK σ₀
  have hinj' : ∀ g : Gr B, ∀ α ∈ Bl (g • σ₀) r, ∀ β ∈ Bl (g • σ₀) r, cl α = cl β → α = β := fun g α hα β hβ h => by
    rw [← smul_inv_smul g α, bl_smul] at hα
    rw [← smul_inv_smul g β, bl_smul] at hβ
    exact MulAction.injective g⁻¹ (hinj _ hα _ hβ (by rw [cl_smul, cl_smul, h]))
  have hR : (0 : ENNReal) < r / 2 := ENNReal.half_pos hr.ne'
  have hRr : ∀ σ : Stab B, Bl σ (r / 2) ⊆ Bl σ r := fun σ τ h => h.imp id fun h : dst σ τ < r / 2 => h.trans_le ENNReal.half_le_self
  have hfib : ∀ i : Fib σ₀, ∃ g : Gr B, g • σ₀ = i.1 := fun i => (cl_iff _ _).1 i.2
  have hsurj : ∀ i : Fib σ₀, Set.SurjOn (cl : Stab B → StabBr B) (Bl i.1 (r / 2)) (cl '' Bl σ₀ (r / 2)) := by
    rintro i _ ⟨u, hu, rfl⟩
    obtain ⟨g, hg⟩ := hfib i
    exact ⟨g • u, hg ▸ (bl_smul g σ₀ u _).2 hu, cl_smul g u⟩
  have : Nonempty (StabBr B → Stab B) := ⟨fun _ => σ₀⟩
  refine (IsEvenlyCovered.of_trivialization (I := Fib σ₀) (t := (cl_open _ (bl_open σ₀ hR)).trivializationDiscrete (fun i : Fib σ₀ => Bl i.1 (r / 2)) (cl '' Bl σ₀ (r / 2)) (fun i s hs => ⟨fun h => ?_, fun h => ?_⟩) (fun i α hα β hβ h => ?_) hsurj
    (fun i j hij => ?_) fun τ hτ => ?_) ⟨σ₀, Or.inl rfl, rfl⟩).to_isEvenlyCovered_preimage
  · exact (h.preimage cl_cont).inter (bl_open _ hR)
  · have : s = cl '' ((cl : Stab B → StabBr B) ⁻¹' s ∩ Bl i.1 (r / 2)) := by
      ext y
      constructor
      · intro hy
        obtain ⟨u, hu, rfl⟩ := hsurj i (hs hy)
        exact ⟨u, ⟨hy, hu⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact hu.1
    rw [this]; exact cl_open _ h
  · obtain ⟨g, hg⟩ := hfib i
    have hα' : α ∈ Bl (g • σ₀) r := hRr _ (hg.symm ▸ hα)
    have hβ' : β ∈ Bl (g • σ₀) r := hRr _ (hg.symm ▸ hβ)
    exact hinj' g α hα' β hβ' h
  · refine Set.disjoint_left.2 fun τ h1 h2 => hij ?_
    obtain ⟨g, hg⟩ := hfib i
    have h3 : j.1 ∈ Bl i.1 r := by
      rcases h1 with rfl | h1
      · rcases h2 with h2 | h2
        · exact Or.inl h2.symm
        · exact Or.inr ((dst_symm _ _).trans_lt (h2.trans_le ENNReal.half_le_self))
      · rcases h2 with rfl | h2
        · exact Or.inr (h1.trans_le ENNReal.half_le_self)
        · refine Or.inr ((dst_tri i.1 τ j.1).trans_lt ?_)
          rw [dst_symm τ j.1]
          exact (ENNReal.add_lt_add h1 h2).trans_eq (ENNReal.add_halves r)
    rw [← hg] at h3
    exact Subtype.ext (hg.symm.trans (hinj' g _ (Or.inl rfl) _ h3 (by rw [hg, i.2, j.2])))
  · obtain ⟨u, hu, h⟩ := hτ
    obtain ⟨g, rfl⟩ := (cl_iff _ _).1 h.symm
    exact Set.mem_iUnion.2 ⟨⟨g • σ₀, cl_smul g σ₀⟩, (bl_smul g σ₀ u _).2 hu⟩

theorem Zc_loc {Ω : StabBr B ≃ₜ A.S} (hL : Loc A S Ω) (hK : K0Gen S) : IsLocalHomeomorph (Zc S) := by
  refine IsLocalHomeomorph.mk _ fun σ => ?_
  obtain ⟨φ, h1, h2⟩ := (cl_cov hL hK).isLocalHomeomorph σ
  obtain ⟨e, L, -, h3, h4⟩ := hL σ
  obtain ⟨V, h5, h6, h7⟩ := eventually_nhds_iff.1 h4
  refine ⟨((φ.trans (Ω.toOpenPartialHomeomorph.trans e)).trans L.toHomeomorph.toOpenPartialHomeomorph).restrOpen V h6, ?_, fun τ hτ => ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    refine ⟨?_, h7⟩
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and, and_true]
    refine ⟨h1, ?_⟩
    rw [← h2]; exact h3
  · rw [OpenPartialHomeomorph.restrOpen_source] at hτ
    rw [(h5 τ hτ.2).2]
    exact congrArg (fun y => L (e (Ω y))) (congrFun h2 τ)

end Cov

end STABZ

end
