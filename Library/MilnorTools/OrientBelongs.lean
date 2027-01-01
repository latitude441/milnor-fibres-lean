/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MutMMutM
public import Library.ThirdParty.Algebra.Homology.Curved.Module.Right.Cone.Triangulated
public import Library.ThirdParty.Algebra.Homology.Ginzburg.ThreeDimensional

@[expose] public section

/-!
# Stability conditions of a quiver, and orientations of a tree

The file has two parts. The first defines a stability condition on a triangulated category with its filtrations, the metric and topology of the space of the stability conditions, spherical twists, the group that they generate, and the category of the modules with finite cohomology over the Ginzburg algebra of a quiver. The second part connects the orientations of a tree by mutations.

HAND PROOF, first part.
1. `fin_iff`. The cohomology of a module is finite-dimensional exactly if a finite-dimensional space of vectors contains a representative of each cohomology class. In one direction take a linear section of the quotient map. The other direction is the surjection onto the cohomology.
2. The condition is invariant under homotopy equivalences and under shifts: carry the representatives by the closed maps, and note that a shift changes the differential only by a sign.
3. `cone_fin`. For a cone take representatives of the classes of the second term. Add, for each class of the first term that maps to a boundary, one lift. An element with differential zero differs from a sum of these by a boundary. So the modules with finite cohomology are a triangulated subcategory. The same holds for the right part of the orthogonal pair of the acyclic modules.

HAND PROOF, second part.
4. `exists_height`. In a tree there is one path from the root to each node. The sum of an antisymmetric function `q` along this path is a height `ξ` with `q(i, j) = ξ(j) - ξ(i)` on the edges.
5. `mut_source`. The mutation at a source raises the height of the source by 2 and changes nothing else.
6. `reach`, `connect`. Let `ζ` be another height function with the steps `±1`. After a constant is added, `ξ ≤ ζ`, and the differences are even. If `ξ ≠ ζ`, take a node with the smallest height among the nodes with `ξ < ζ`. It is a source, and step 5 lowers `∑ (ζ - ξ)`. So a finite number of mutations gives `ζ`.
7. `orient_belongs`. The bipartite orientation is given by a height function. So the exchange graph of each orientation of the diagram contains it.
8. `colouring`. The Coxeter graph of a finite group is a tree or a forest, so it has two colours. Two nodes of one colour are not joined, so their reflections commute.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace VIII10C.CatStab

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

section Gen

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {C} in
/-- `HN P E l`: the object `E` has a filtration `0 = E_0 → E_1 → ... → E_n = E` by distinguished triangles `E_{j-1} → E_j → A_j → E_{j-1}[1]` with non-zero `A_j` in `P φ_j` and
`φ_1 > ... > φ_n`; `l` is the list of the pairs `(φ_j, A_j)`. -/
inductive HN (P : ℝ → C → Prop) : C → List (ℝ × C) → Prop
  | nil {E : C} : IsZero E → HN P E []
  | snoc {E' E A : C} {l : List (ℝ × C)} {φ : ℝ} (f : E' ⟶ E) (g : E ⟶ A) (h : A ⟶ E'⟦(1 : ℤ)⟧) : HN P E' l → Triangle.mk f g h ∈ distTriang C → P φ A → ¬ IsZero A →
      (∀ p ∈ l, φ < p.1) → HN P E (l ++ [(φ, A)])

/-- A stability condition `(Z, P)` (Bridgeland, "Stability conditions on triangulated categories", Definition 5.1), with the support property: `Z` is additive on the distinguished triangles, that is a
homomorphism from the Grothendieck group; `P φ` is the full additive subcategory of the semistable objects of phase `φ`. -/
structure Cond where
  /-- the central charge -/
  Z : C → ℂ
  /-- the semistable objects of phase `φ` -/
  P : ℝ → C → Prop
  add : ∀ T ∈ distTriang C, Z T.obj₂ = Z T.obj₁ + Z T.obj₃
  iso : ∀ {φ : ℝ} {E F : C}, P φ E → (E ≅ F) → P φ F
  zero : ∀ {φ : ℝ} {E : C}, IsZero E → P φ E
  sum : ∀ {φ : ℝ} {E F : C}, P φ E → P φ F → P φ (E ⊞ F)
  charge : ∀ {φ : ℝ} {E : C}, P φ E → ¬ IsZero E → ∃ m : ℝ, 0 < m ∧ Z E = m * Complex.exp (Real.pi * φ * Complex.I)
  shift : ∀ {φ : ℝ} {E : C}, P (φ + 1) (E⟦(1 : ℤ)⟧) ↔ P φ E
  hom : ∀ {φ ψ : ℝ} {E F : C}, ψ < φ → P φ E → P ψ F → ∀ f : E ⟶ F, f = 0
  hn : ∀ E : C, ∃ l, HN P E l
  /-- the support property: each additive function of the objects is bounded on the semistable objects by a multiple of `|Z|` -/
  supp : ∀ f : C → ℝ, (∀ T ∈ distTriang C, f T.obj₂ = f T.obj₁ + f T.obj₃) → ∃ K : ℝ, ∀ (φ : ℝ) (E : C), P φ E → |f E| ≤ K * ‖Z E‖

variable {C}

/-- the largest phase `φ⁺` of a filtration -/
def top (l : List (ℝ × C)) : ℝ := (l.head?.map Prod.fst).getD 0

/-- the smallest phase `φ⁻` of a filtration -/
def bot (l : List (ℝ × C)) : ℝ := (l.getLast?.map Prod.fst).getD 0

/-- the mass: the sum of `|Z|` over the semistable factors -/
noncomputable def mass (σ : Cond C) (l : List (ℝ × C)) : ℝ := (l.map fun p => ‖σ.Z p.2‖).sum

/-- Bridgeland's generalized metric on the stability conditions (Proposition 8.1 of the same paper): the supremum over the non-zero objects of `|φ⁺ - φ'⁺|`, `|φ⁻ - φ'⁻|` and `|log (m/m')|`. -/
noncomputable def dst (σ τ : Cond C) : ENNReal :=
  ⨆ (E : C) (_ : ¬ IsZero E) (l : List (ℝ × C)) (l' : List (ℝ × C)) (_ : HN σ.P E l) (_ : HN τ.P E l'),
    ENNReal.ofReal (max (max |top l - top l'| |bot l - bot l'|) |Real.log (mass σ l / mass τ l')|)

/-- The topology of the space of the stability conditions: the topology of the generalized metric. -/
noncomputable instance : TopologicalSpace (Cond C) where
  IsOpen U := ∀ σ ∈ U, ∃ ε : ENNReal, 0 < ε ∧ ∀ τ, dst σ τ < ε → τ ∈ U
  isOpen_univ := fun _ _ => ⟨1, one_pos, fun _ _ => Set.mem_univ _⟩
  isOpen_inter := fun U V hU hV σ hσ => by
    obtain ⟨a, ha, h1⟩ := hU σ hσ.1
    obtain ⟨b, hb, h2⟩ := hV σ hσ.2
    exact ⟨min a b, lt_min ha hb, fun τ hτ => ⟨h1 τ (hτ.trans_le (min_le_left _ _)), h2 τ (hτ.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion := fun s hs σ ⟨U, hU, hσ⟩ => by
    obtain ⟨a, ha, h1⟩ := hs U hU σ hσ
    exact ⟨a, ha, fun τ hτ => ⟨U, hU, h1 τ hτ⟩⟩

variable [Linear ℂ C]

/-- `Φ` is the spherical twist in the object `S`: a `ℂ`-linear triangulated autoequivalence with a natural transformation from the identity such that, for each `E`, the evaluation map
`⊕_n Hom(S[n], E) ⊗ S[n] → E` (written with a basis `b n` of each `Hom(S[n], E)`, a finite number of vectors in all, and the direct sum `X` with the inclusions `ι`) and `E → Φ E` are two maps of a
distinguished triangle. -/
def IsTwist (S : C) (Φ : C ⥤ C) : Prop :=
  Φ.IsEquivalence ∧ (∃ _ : Φ.Additive, Φ.Linear ℂ) ∧ (∃ _ : Φ.CommShift ℤ, Φ.IsTriangulated) ∧ ∃ η : 𝟭 C ⟶ Φ, ∀ E : C,
    ∃ (d : ℤ → ℕ) (b : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ (S⟦n⟧ ⟶ E)) (X : C) (ι : ∀ p : Σ n : ℤ, Fin (d n), S⟦p.1⟧ ⟶ X) (ev : X ⟶ E) (δ : Φ.obj E ⟶ X⟦(1 : ℤ)⟧),
      {n | d n ≠ 0}.Finite ∧ Nonempty (IsColimit (Cofan.mk X ι)) ∧ (∀ p, ι p ≫ ev = b p.1 p.2) ∧ Triangle.mk ev (η.app E) δ ∈ distTriang C

/-- `τ` is the image of `σ` under the autoequivalence `Φ`: `τ = (Z ∘ Φ⁻¹, Φ P)`. -/
def Carries (Φ : C ⥤ C) (σ τ : Cond C) : Prop := (∀ E, τ.Z (Φ.obj E) = σ.Z E) ∧ ∀ φ E, τ.P φ (Φ.obj E) ↔ σ.P φ E

/-- The group of the permutations of the space of the stability conditions that is generated by the spherical twists in the objects with the property `s`. -/
def Br (s : C → Prop) : Subgroup (Equiv.Perm (Cond C)) := Subgroup.closure {π | ∃ (S : C) (Φ : C ⥤ C), s S ∧ IsTwist S Φ ∧ ∀ σ, Carries Φ σ (π σ)}

/-- The quotient of the space of the stability conditions by the group of the spherical twists, with the quotient topology. -/
abbrev Quo (s : C → Prop) : Type _ := MulAction.orbitRel.Quotient (Br s) (Cond C)

end Gen

end VIII10C.CatStab

namespace VIII10C.DG

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti TauCeti.CurvedDGRightModuleCat

section Gen

variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} (h : IsDGAlgebra 𝒜 d)

abbrev Mdl : Type 1 := CurvedDGRightModuleCat.{0, 0, 0} h.isCurvedDGAlgebra_zero

abbrev Ho : Type 1 := DGHomotopyCategory ℂ (Mdl h)

variable {h}

def bnd (M : Mdl h) : Submodule ℂ (LinearMap.ker M.differential) := (LinearMap.range M.differential).comap (LinearMap.ker M.differential).subtype

abbrev Coh (M : Mdl h) : Type := LinearMap.ker M.differential ⧸ bnd M

variable (h)

def FinCoh : ObjectProperty (Ho h) := fun E => Module.Finite ℂ (Coh E.obj)

def Acyclic : ObjectProperty (Ho h) := fun E => ∀ x : E.obj, E.obj.differential x = 0 → ∃ y, E.obj.differential y = x

def KProj : ObjectProperty (Ho h) := (Acyclic h).leftOrthogonal

abbrev D : Type 1 := (FinCoh h ⊓ KProj h).FullSubcategory

variable {h}

theorem sq0 (M : Mdl h) (x : M) : M.differential (M.differential x) = 0 := by
  rw [M.isCurvedDGRightModule.sq_eq, MulOpposite.op_zero, zero_smul]

/-- a finite-dimensional space of vectors that contains a representative of each cohomology class -/
theorem fin_iff (M : Mdl h) : Module.Finite ℂ (Coh M) ↔ ∃ V : Submodule ℂ M, V.FG ∧ ∀ z, M.differential z = 0 → ∃ v ∈ V, ∃ y, z = v + M.differential y := by
  constructor
  · intro hf
    obtain ⟨s, hs⟩ := (bnd M).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
    refine ⟨LinearMap.range ((LinearMap.ker M.differential).subtype.comp s), Module.Finite.iff_fg.1 inferInstance, fun z hz => ?_⟩
    refine ⟨_, ⟨(bnd M).mkQ ⟨z, hz⟩, rfl⟩, ?_⟩
    have h1 : (bnd M).mkQ (⟨z, hz⟩ - s ((bnd M).mkQ ⟨z, hz⟩)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun hs ((bnd M).mkQ ⟨z, hz⟩)).symm
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨y, hy⟩ := h1
    refine ⟨y, ?_⟩
    have h2 : M.differential y = z - (s ((bnd M).mkQ ⟨z, hz⟩)).1 := hy
    rw [h2]
    show z = (s ((bnd M).mkQ ⟨z, hz⟩)).1 + _
    abel
  · rintro ⟨V, hV, hz⟩
    have : Module.Finite ℂ V := Module.Finite.iff_fg.2 hV
    let K := LinearMap.ker M.differential
    have h1 : Module.Finite ℂ (V.comap K.subtype) := Module.Finite.of_injective (K.subtype.restrict (p := V.comap K.subtype) (q := V) fun x hx => hx) (fun a b hab => by
      apply Subtype.ext; apply Subtype.ext; exact congrArg (fun t : V => (t : M)) hab)
    refine Module.Finite.of_surjective ((bnd M).mkQ.comp (V.comap K.subtype).subtype) fun q => ?_
    obtain ⟨z, rfl⟩ := (bnd M).mkQ_surjective q
    obtain ⟨v, hv, y, hy⟩ := hz z.1 z.2
    have hvk : M.differential v = 0 := by
      have := z.2
      rw [LinearMap.mem_ker, hy, map_add, sq0, add_zero] at this
      exact this
    refine ⟨⟨⟨v, hvk⟩, hv⟩, ?_⟩
    show (bnd M).mkQ ⟨v, hvk⟩ = (bnd M).mkQ z
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨-y, ?_⟩
    show M.differential (-y) = v - z.1
    rw [hy, map_neg]; abel

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy DGHomotopyCategory.of DGHomotopyCategory.underlying

abbrev Cl (M N : Mdl h) := ForgetEnrichment.of (CochainComplex (ModuleCat ℂ) ℤ) M ⟶ ForgetEnrichment.of (CochainComplex (ModuleCat ℂ) ℤ) N

/-- a map of the homotopy category is the class of a closed map -/
theorem rep {M N : Mdl h} (f : DGHomotopyCategory.of ℂ M ⟶ DGHomotopyCategory.of ℂ N) : ∃ g : Cl M N, (dgClosedToHomotopy ℂ).map g = f :=
  (dgClosedToHomotopy ℂ).map_surjective f

theorem iso_maps {M N : Mdl h} (e : DGHomotopyCategory.of ℂ M ≅ DGHomotopyCategory.of ℂ N) : ∃ (a : Cl M N) (b : Cl N M) (k : N → N),
    ∀ z, N.differential z = 0 → z = closedHom a (closedHom b z) + N.differential (k z) := by
  obtain ⟨a, ha⟩ := rep e.hom
  obtain ⟨b, hb⟩ := rep e.inv
  have h1 : (dgClosedToHomotopy ℂ).map (b ≫ a) = (dgClosedToHomotopy ℂ).map (𝟙 _) := by
    rw [Functor.map_comp, ha, hb, e.inv_hom_id]; exact ((dgClosedToHomotopy ℂ).map_id _).symm
  obtain ⟨k, hk⟩ := (quotient_map_eq_iff_exists_homotopy _ _).1 h1
  refine ⟨a, b, fun z => -k.1 z, fun z hz => ?_⟩
  have := hk z
  rw [closedHom_comp, closedHom_id, hz, map_zero, add_zero] at this
  rw [map_neg, ← this]
  simp

theorem finCoh_iff (E : Ho h) : FinCoh h E ↔ ∃ V : Submodule ℂ E.obj, V.FG ∧ ∀ z, E.obj.differential z = 0 → ∃ v ∈ V, ∃ y, z = v + E.obj.differential y := fin_iff E.obj

instance : (FinCoh h).IsClosedUnderIsomorphisms where
  of_iso {E F} e hE := by
    obtain ⟨V, hV, hz⟩ := (finCoh_iff E).1 hE
    obtain ⟨a, b, k, hk⟩ := iso_maps (M := E.obj) (N := F.obj) e
    refine (finCoh_iff F).2 ⟨V.map ((closedHom a).restrictScalars ℂ), hV.map _, fun z h0 => ?_⟩
    obtain ⟨v, hv, y, hy⟩ := hz (closedHom b z) (by rw [differential_closedHom, h0, map_zero])
    refine ⟨closedHom a v, ⟨v, hv, rfl⟩, closedHom a y + k z, ?_⟩
    rw [map_add, differential_closedHom, ← add_assoc, ← map_add, ← hy]
    exact hk z h0

theorem sgn (M : Mdl h) (n : ℤ) (x : M) : (M.shift n).differential x = M.differential (((n.negOnePow : ℤˣ) : ℤ) • x) := by
  rw [shift_differential_apply, Units.smul_def, map_zsmul]

theorem sgn_sq (n : ℤ) : ((n.negOnePow : ℤˣ) : ℤ) * ((n.negOnePow : ℤˣ) : ℤ) = 1 := by
  rcases Int.units_eq_one_or n.negOnePow with h | h <;> rw [h] <;> rfl

theorem cyc_shift (M : Mdl h) (n : ℤ) (x : M) (hx : (M.shift n).differential x = 0) : M.differential x = 0 := by
  rw [sgn, map_zsmul] at hx
  have := congrArg (fun y : M => ((n.negOnePow : ℤˣ) : ℤ) • y) hx
  simpa only [smul_smul, sgn_sq, one_smul, smul_zero] using this

theorem bnd_shift (M : Mdl h) (n : ℤ) (y : M) : ∃ y' : M, (M.shift n).differential y' = M.differential y :=
  ⟨((n.negOnePow : ℤˣ) : ℤ) • y, by rw [sgn, smul_smul, sgn_sq, one_smul]⟩

instance : (FinCoh h).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun E hE => by
    obtain ⟨V, hV, hz⟩ := (finCoh_iff E).1 hE
    refine (finCoh_iff (DGHomotopyCategory.of ℂ (E.obj.shift n))).2 ⟨V, hV, fun z h0 => ?_⟩
    obtain ⟨v, hv, y, hy⟩ := hz z (cyc_shift E.obj n z h0)
    obtain ⟨y', hy'⟩ := bnd_shift E.obj n y
    exact ⟨v, hv, y', by rw [hy]; exact congrArg (v + ·) hy'.symm⟩⟩

instance : (Acyclic h).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun E hE x hx => by
    obtain ⟨y, hy⟩ := hE x (cyc_shift E.obj n x hx)
    obtain ⟨y', hy'⟩ := bnd_shift E.obj n y
    exact ⟨y', hy'.trans hy⟩⟩

theorem cone_fin {M N : Mdl h} (f : Cl M N) (hM : FinCoh h (DGHomotopyCategory.of ℂ M)) (hN : FinCoh h (DGHomotopyCategory.of ℂ N)) : FinCoh h (DGHomotopyCategory.of ℂ (cone f)) := by
  obtain ⟨V, hV, hz⟩ := (fin_iff M).1 hM
  obtain ⟨U, hU, hu⟩ := (fin_iff N).1 hN
  have hVf : Module.Finite ℂ V := Module.Finite.iff_fg.2 hV
  let S : Submodule ℂ (V × N) := LinearMap.ker (((closedHom f).restrictScalars ℂ).comp (V.subtype.comp (LinearMap.fst ℂ V N)) + N.differential.comp (LinearMap.snd ℂ V N))
  let p : S →ₗ[ℂ] V := (LinearMap.fst ℂ V N).comp S.subtype
  obtain ⟨s, hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict p)
  let g : LinearMap.range p →ₗ[ℂ] M × N := (V.subtype.prodMap LinearMap.id).comp (S.subtype.comp s)
  refine (finCoh_iff _).2 ⟨LinearMap.range g ⊔ U.map (LinearMap.inr ℂ M N), (Module.Finite.iff_fg.1 inferInstance).sup (hU.map _), ?_⟩
  rintro ⟨m, n⟩ h0
  have h0' := (cone_differential_apply f (m, n)).symm.trans h0
  have h1 : M.differential m = 0 := by simpa using congrArg Prod.fst h0'
  have h2 : closedHom f m + N.differential n = 0 := congrArg Prod.snd h0'
  obtain ⟨v, hv, m', hm⟩ := hz m h1
  have h3 : closedHom f v + N.differential (n + closedHom f m') = 0 := by
    rw [← h2, hm, map_add, map_add, differential_closedHom]; abel
  let t : S := ⟨(⟨v, hv⟩, n + closedHom f m'), h3⟩
  let r : LinearMap.range p := ⟨⟨v, hv⟩, ⟨t, rfl⟩⟩
  have h4 : p (s r) = ⟨v, hv⟩ := congrArg Subtype.val (LinearMap.congr_fun hs r)
  have h5 : (s r).1.1 = ⟨v, hv⟩ := h4
  have h6 : closedHom f v + N.differential (s r).1.2 = 0 := by
    have := (s r).2
    rw [LinearMap.mem_ker] at this
    rw [← this]
    show _ = closedHom f (V.subtype (s r).1.1) + _
    rw [h5]; rfl
  obtain ⟨u, hu', y, hy⟩ := hu (n + closedHom f m' - (s r).1.2) (by
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel (h3.trans h6.symm))
  have h7 : g r = (v, (s r).1.2) := by
    show (V.subtype (s r).1.1, (s r).1.2) = _
    rw [h5]; rfl
  refine ⟨(v, (s r).1.2) + (0, u), Submodule.add_mem_sup ⟨r, h7⟩ ⟨u, hu', rfl⟩, (-m', y), ?_⟩
  refine Eq.trans ?_ (congrArg (fun q : M × N => (((v, (s r).1.2) + (0, u) : M × N)) + q) (cone_differential_apply f (-m', y)).symm)
  refine Prod.ext ?_ ?_
  · show m = v + 0 + -M.differential (-m')
    rw [hm, map_neg]; abel
  · show n = (s r).1.2 + u + (closedHom f (-m') + N.differential y)
    have : N.differential y = n + closedHom f m' - (s r).1.2 - u := by rw [hy]; abel
    rw [this, map_neg]; abel

instance : (FinCoh h).IsTriangulatedClosed₃ := .mk' fun T hT h1 h2 => by
  obtain ⟨f, hf⟩ := rep (M := T.obj₁.obj) (N := T.obj₂.obj) T.mor₁
  exact (FinCoh h).prop_of_iso (Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (coneTriangle_distinguished f) hT (Iso.refl _) (Iso.refl _) (by
    show (dgClosedToHomotopy ℂ).map f ≫ 𝟙 _ = 𝟙 _ ≫ T.mor₁
    rw [hf]; exact (Category.comp_id _).trans (Category.id_comp _).symm))) (cone_fin f h1 h2)

instance : (FinCoh h).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := Ho h)
    refine ⟨Z, hZ, (finCoh_iff Z).2 ⟨⊥, Submodule.fg_bot, fun z h0 => ⟨0, Submodule.zero_mem _, ?_⟩⟩⟩
    obtain ⟨k, hk⟩ := (isZero_homotopy_iff_exists_contraction Z.obj).1 hZ
    refine ⟨k.1 z, ?_⟩
    have := hk z
    rw [h0, map_zero, add_zero] at this
    rw [this, zero_add]

instance : (FinCoh h).IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

instance : (KProj h).IsTriangulated := inferInstanceAs (Acyclic h).leftOrthogonal.IsTriangulated

instance : (KProj h).IsClosedUnderIsomorphisms := inferInstanceAs (Acyclic h).leftOrthogonal.IsClosedUnderIsomorphisms

end Gen

end VIII10C.DG

namespace VIII10C.DG

open CategoryTheory TauCeti TauCeti.PathAlgebra

section Quiver

variable (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The CY₃ Ginzburg algebra of the quiver `Q` with the potential 0, over `ℂ`: the path algebra of `Q` with the reversed arrows `a*` (degree -1) and a loop `t_i` (degree -2) at each node added, with
`d a = 0`, `d a* = 0`, `d t_i = ∑ a a* - ∑ a* a`. -/
theorem gam : IsDGAlgebra (gradeBy ℂ ginzburgThreeDegree) (ginzburgThreeDifferential (Q := Q) ℂ 0) := isDGAlgebra_ginzburgThreeDifferential ℂ 0

abbrev DQ : Type 1 := D (gam Q)

variable {Q}

/-- `S` is the simple object at the node `i` of the standard heart: its cohomology is one-dimensional, it lies in degree 0, and the idempotent of the node `i` acts on it as the identity. -/
def IsSimpleAt (i : Q) (S : DQ Q) : Prop :=
  ∃ x ∈ S.obj.obj.grading 0, S.obj.obj.differential x = 0 ∧ (∀ y, S.obj.obj.differential y ≠ x) ∧ (∀ z, S.obj.obj.differential z = 0 → ∃ (c : ℂ) (y : S.obj.obj), z = c • x + S.obj.obj.differential y) ∧
    ∃ y, MulOpposite.op (vertexIdempotent ℂ (show GinzburgQuiver Q from i)) • x = x + S.obj.obj.differential y

variable (Q)

/-- The space `Stab(D)` of the stability conditions of `D`. -/
abbrev Stab : Type 1 := CatStab.Cond (DQ Q)

/-- The quotient `Stab(D)/Br(D)` by the group that is generated by the spherical twists in the simple objects of the standard heart. -/
abbrev StabBr : Type 1 := CatStab.Quo (C := DQ Q) fun S => ∃ i : Q, IsSimpleAt i S

end Quiver

end VIII10C.DG

namespace VIII10C.Tree

open CLCHART

section Ht

variable {B : Type} {G : SimpleGraph B}

/-- the sum of `q` along a walk -/
def wsum (q : B → B → ℤ) : ∀ {u v : B}, G.Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => q u w + wsum q p

theorem wsum_append (q : B → B → ℤ) {u v w : B} (p : G.Walk u v) (r : G.Walk v w) : wsum q (p.append r) = wsum q p + wsum q r := by
  induction p with
  | nil => simp [wsum]
  | cons h p ih => simp [wsum, ih, add_assoc]

/-- an orientation of a tree has a height function -/
theorem exists_height (hc : G.Connected) (ha : G.IsAcyclic) (q : B → B → ℤ) (hq : ∀ i j, q i j = -q j i) : ∃ ξ : B → ℤ, ∀ i j, G.Adj i j → q i j = ξ j - ξ i := by
  classical
  obtain ⟨r⟩ := hc.nonempty
  choose p hp using fun v => (hc.preconnected r v).exists_isPath
  refine ⟨fun v => wsum q (p v), fun u v huv => ?_⟩
  have key : ∀ u v, ∀ huv : G.Adj u v, v ∉ (p u).support → q u v = wsum q (p v) - wsum q (p u) := fun u v huv hv => by
    have h1 : ((p u).concat huv).IsPath := (hp u).concat hv huv
    have h2 : p v = (p u).concat huv := congrArg Subtype.val (ha.path_unique ⟨_, hp v⟩ ⟨_, h1⟩)
    rw [h2, SimpleGraph.Walk.concat_eq_append, wsum_append]; simp [wsum]
  by_cases hv : v ∈ (p u).support
  · have h3 : u ∉ (p v).support := fun hu => by
      have h4 : (p u).takeUntil v hv = p v := congrArg Subtype.val (ha.path_unique ⟨_, (hp u).takeUntil hv⟩ ⟨_, hp v⟩)
      have h5 := (p u).length_takeUntil_lt hv huv.ne'
      have h6 : (p v).takeUntil u hu = p u := congrArg Subtype.val (ha.path_unique ⟨_, (hp v).takeUntil hu⟩ ⟨_, hp u⟩)
      have h7 := (p v).length_takeUntil_lt hu huv.ne
      rw [h4] at h5; rw [h6] at h7; omega
    rw [hq, key v u huv.symm h3]; ring
  · exact key u v huv hv

/-- the matrix of a height function -/
noncomputable def hm (G : SimpleGraph B) (ξ : B → ℤ) : Matrix B B ℝ := by
  classical exact fun i j => if G.Adj i j then ((ξ j - ξ i : ℤ) : ℝ) else 0

/-- `ξ` changes by 1 along each edge -/
def Ht (G : SimpleGraph B) (ξ : B → ℤ) : Prop := ∀ i j, G.Adj i j → ξ j - ξ i = 1 ∨ ξ j - ξ i = -1

/-- the mutation at a source reverses the arrows at the source -/
theorem mut_source [DecidableEq B] {ξ : B → ℤ} (k : B) (hk : ∀ j, G.Adj k j → ξ j - ξ k = 1) :
    mutM (hm G ξ) k = hm G (Function.update ξ k (ξ k + 2)) := by
  classical
  have h1 : ∀ j, 0 ≤ hm G ξ k j := fun j => by
    unfold hm; split_ifs with h
    · rw [hk j h]; norm_num
    · exact le_rfl
  have h2 : ∀ i, hm G ξ i k ≤ 0 := fun i => by
    unfold hm; split_ifs with h
    · have := hk i h.symm
      have h3 : ξ k - ξ i = -1 := by omega
      rw [h3]; norm_num
    · exact le_rfl
  funext i j
  unfold mutM
  by_cases hi : i = k
  · subst hi
    rw [if_pos (Or.inl rfl)]
    by_cases hj : j = i
    · subst hj; simp [hm]
    · unfold hm
      split_ifs with h
      · have := hk j h
        rw [Function.update_of_ne hj, Function.update_self]; push_cast
        have : (ξ j : ℝ) - ξ i = 1 := by exact_mod_cast this
        linarith
      · simp
  · by_cases hj : j = k
    · subst hj
      rw [if_pos (Or.inr rfl)]
      unfold hm
      split_ifs with h
      · have := hk i h.symm
        rw [Function.update_of_ne hi, Function.update_self]; push_cast
        have : (ξ i : ℝ) - ξ j = 1 := by exact_mod_cast this
        linarith
      · simp
    · rw [if_neg (by tauto)]
      have h3 : hm G (Function.update ξ k (ξ k + 2)) i j = hm G ξ i j := by unfold hm; rw [Function.update_of_ne hi, Function.update_of_ne hj]
      rw [h3]
      split_ifs with h4 h5
      · rw [le_antisymm (h2 i) h4.1]; ring
      · rw [le_antisymm h5.2 (h1 j)]; ring
      · rfl

/-- the mutations at sources connect two heights with the same parities -/
theorem reach (A : TropAtlas) [Fintype B] {ζ : B → ℤ} (hζ : Ht G ζ) : ∀ (n : ℕ) (ξ : B → ℤ), Ht G ξ → (∀ i, ξ i ≤ ζ i) → (∀ i, (2 : ℤ) ∣ ζ i - ξ i) → ∑ i, (ζ i - ξ i) ≤ n →
    ∀ (s : A.V) (e : B ≃ A.I s), (∀ i j, A.v s (e i) (e j) = hm G ξ i j) → ∃ (t : A.V) (f : B ≃ A.I t), ∀ i j, A.v t (f i) (f j) = hm G ζ i j := by
  classical
  intro n
  induction n with
  | zero =>
    intro ξ _ hle _ hs s e he
    have h0 : ∀ i, ζ i - ξ i = 0 := fun i => le_antisymm ((Finset.single_le_sum (f := fun i => ζ i - ξ i) (fun i _ => sub_nonneg.2 (hle i)) (Finset.mem_univ i)).trans hs) (sub_nonneg.2 (hle i))
    have : ξ = ζ := funext fun i => by have := h0 i; omega
    exact ⟨s, e, this ▸ he⟩
  | succ n ih =>
    intro ξ hξ hle hpar hs s e he
    by_cases hall : ∀ i, ξ i = ζ i
    · exact ⟨s, e, (funext hall : ξ = ζ) ▸ he⟩
    · push_neg at hall
      obtain ⟨k0, hk0⟩ := hall
      obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => ξ i ≠ ζ i) ξ ⟨k0, by simpa using hk0⟩
      have hkne : ξ k ≠ ζ k := (Finset.mem_filter.1 hk).2
      have hk2 : ξ k + 2 ≤ ζ k := by
        obtain ⟨c, hc⟩ := hpar k
        have := hle k
        omega
      have hsrc : ∀ j, G.Adj k j → ξ j - ξ k = 1 := fun j hj => by
        rcases hξ k j hj with h | h
        · exact h
        · exfalso
          have h1 : ξ j = ζ j := by
            by_contra hne
            have := hmin j (by simpa using hne)
            omega
          rcases hζ k j hj with h2 | h2 <;> omega
      let ξ' := Function.update ξ k (ξ k + 2)
      have hself : ξ' k = ξ k + 2 := Function.update_self _ _ _
      have hother : ∀ j, j ≠ k → ξ' j = ξ j := fun j hj => Function.update_of_ne hj _ _
      refine ih ξ' ?_ ?_ ?_ ?_ (A.tgt s (e k)) (e.trans (A.ρ s (e k))) ?_
      · intro i j hij
        by_cases hi : i = k
        · subst hi
          have := hsrc j hij
          rw [hself, hother j hij.ne']; right; omega
        · by_cases hj : j = k
          · subst hj
            have := hsrc i hij.symm
            rw [hself, hother i hi]; left; omega
          · rw [hother i hi, hother j hj]; exact hξ i j hij
      · intro i
        by_cases hi : i = k
        · subst hi; rw [hself]; exact hk2
        · rw [hother i hi]; exact hle i
      · intro i
        by_cases hi : i = k
        · subst hi; rw [hself]
          have := hpar i
          omega
        · rw [hother i hi]; exact hpar i
      · have h1 : ∑ i, (ζ i - ξ' i) = ∑ i, (ζ i - ξ i) - 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ (fun i => ζ i - ξ i) (Finset.mem_univ k), hself,
            Finset.sum_congr rfl fun i hi => by rw [hother i (Finset.ne_of_mem_erase hi)]]
          ring
        rw [h1]; push_cast at hs; omega
      · intro i j
        show A.v _ (A.ρ s (e k) (e i)) (A.ρ s (e k) (e j)) = _
        rw [A.mut_v, ← mut_source k hsrc]
        letI := A.dec s
        unfold mutM
        simp only [he, EmbeddingLike.apply_eq_iff_eq]

/-- every orientation of a finite tree is connected by mutations to each orientation that is given by a height function -/
theorem connect (A : TropAtlas) [Fintype B] (hc : G.Connected) (ha : G.IsAcyclic) (q : B → B → ℤ) (hq : ∀ i j, q i j = -q j i) (h1 : ∀ i j, G.Adj i j → q i j = 1 ∨ q i j = -1) (h0 : ∀ i j, ¬ G.Adj i j → q i j = 0)
    {ζ : B → ℤ} (hζ : Ht G ζ) (s : A.V) (e : B ≃ A.I s) (he : ∀ i j, A.v s (e i) (e j) = q i j) : ∃ (t : A.V) (f : B ≃ A.I t), ∀ i j, A.v t (f i) (f j) = hm G ζ i j := by
  classical
  obtain ⟨ξ, hξ⟩ := exists_height hc ha q hq
  have hH : Ht G ξ := fun i j hij => by rw [← hξ i j hij]; exact h1 i j hij
  obtain ⟨r⟩ := hc.nonempty
  have hpar : ∀ i, (2 : ℤ) ∣ (ζ i - ξ i) - (ζ r - ξ r) := fun i => by
    obtain ⟨p⟩ := hc.preconnected r i
    induction p with
    | nil => simp
    | cons h p ih =>
      have h2 := hH _ _ h; have h3 := hζ _ _ h
      omega
  let m : ℤ := ∑ i, |ζ i - ξ i|
  have hm' : ∀ i, |ζ i - ξ i| ≤ m := fun i => Finset.single_le_sum (f := fun i => |ζ i - ξ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  let c : ℤ := (ζ r - ξ r) - 2 * m
  refine reach A hζ (∑ i, (ζ i - (ξ i + c))).toNat (fun i => ξ i + c) (fun i j hij => ?_) (fun i => ?_) (fun i => ?_) (Int.self_le_toNat _) s e fun i j => ?_
  · have := hH i j hij; dsimp only; omega
  · have h2 := hm' i; have h3 := hm' r
    rw [abs_le] at h2 h3
    show ξ i + ((ζ r - ξ r) - 2 * m) ≤ ζ i
    omega
  · have := hpar i
    show (2 : ℤ) ∣ ζ i - (ξ i + ((ζ r - ξ r) - 2 * m))
    omega
  · rw [he]; unfold hm
    split_ifs with h
    · rw [hξ i j h]; push_cast; ring
    · rw [h0 i j h]; norm_num

end Ht

end VIII10C.Tree

namespace VIII10C

open F1 F16 F74 CLJUMP CLSTAB CLCHART

open FANCHAR (Lists IsWindow)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- the exchange graph `A` belongs to `W`: the matrix at the vertex `s₀` is the matrix `B^O` of the cluster of the negative simple roots, under the bijection `e` -/
def Belongs {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) : Prop := ∀ i j, A.v s₀ (e i) (e j) = v0 χ i j

end Defs

end VIII10C

namespace VIII10C

open F1 F16 F74 CLJUMP CLSTAB CLCHART

open FANCHAR (Lists IsWindow)

section Cor

/-- the underlying graph of the quiver on the nodes is the simply laced diagram of `M`: there is one arrow, in one of the two directions, between `i` and `j` if `m_ij = 3`, and no arrow in all other cases -/
def IsOrient {B : Type} (M : CoxeterMatrix B) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] : Prop :=
  ∀ i j : B, Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) = if M i j = 3 then 1 else 0

def quivM (B : Type) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (i j : B) : ℤ := (Fintype.card (i ⟶ j) : ℤ) - Fintype.card (j ⟶ i)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- the exchange graph of an orientation of the diagram belongs to `W` -/
theorem orient_belongs (hM : IsIrreducible M) (hs : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : IsOrient M) (χ : Bicolouring cs)
    (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (e i) (e j) = quivM B i j) : ∃ (t : A.V) (f : B ≃ A.I t), Belongs χ A t f := by
  classical
  have hadj : ∀ i j, (coxeterGraph M).Adj i j ↔ M i j = 3 := fun i j => by
    unfold coxeterGraph
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨h, h1⟩
      rcases hs i j h with h2 | h2
      · rcases h1 with h1 | h1
        · exact absurd h2 h1
        · exact absurd (M.symmetric j i ▸ h2 : M j i = 2) h1
      · exact h2
    · intro h
      refine ⟨fun hij => ?_, Or.inl (by rw [h]; norm_num)⟩
      subst hij; rw [M.diagonal] at h; norm_num at h
  let ζ : B → ℤ := fun i => if χ.colour i = true then 1 else 0
  have hv : ∀ i j, v0 χ i j = Tree.hm (coxeterGraph M) ζ i j := fun i j => by
    have h1 := v0_simply cs χ hs i j
    unfold Tree.hm
    by_cases h : M i j = 3
    · rw [if_pos ((hadj i j).2 h)]
      rw [if_pos h] at h1
      have h2 : v0 χ i j ≠ 0 := by rw [h1]; split_ifs <;> norm_num
      rw [h1]
      unfold v0 at h2
      show _ = (((if χ.colour j = true then 1 else 0) - (if χ.colour i = true then 1 else 0) : ℤ) : ℝ)
      cases h3 : χ.colour i <;> cases h4 : χ.colour j <;> simp [h3, h4] at h2 ⊢
    · rw [if_neg (fun h' => h ((hadj i j).1 h')), h1, if_neg h]
  have hζ : Tree.Ht (coxeterGraph M) ζ := fun i j hij => by
    have h1 := v0_simply cs χ hs i j
    rw [if_pos ((hadj i j).1 hij), hv] at h1
    unfold Tree.hm at h1
    rw [if_pos hij] at h1
    split_ifs at h1
    · left; exact_mod_cast h1
    · right; exact_mod_cast h1
  have hq : ∀ i j, quivM B i j = -quivM B j i := fun i j => by unfold quivM; ring
  have h1 : ∀ i j, (coxeterGraph M).Adj i j → quivM B i j = 1 ∨ quivM B i j = -1 := fun i j hij => by
    have := hQ i j
    rw [if_pos ((hadj i j).1 hij)] at this
    unfold quivM; omega
  have h0 : ∀ i j, ¬ (coxeterGraph M).Adj i j → quivM B i j = 0 := fun i j hij => by
    have := hQ i j
    rw [if_neg fun h => hij ((hadj i j).2 h)] at this
    unfold quivM; omega
  obtain ⟨t, f, hf⟩ := Tree.connect A hM.2 (F16.Glue.coxeterGraph_isAcyclic cs) (quivM B) hq h1 h0 hζ s₀ e he
  exact ⟨t, f, fun i j => by rw [hf, hv]⟩

omit [Fintype B] in
theorem colouring : Nonempty (Bicolouring cs) := by
  obtain ⟨c, hc⟩ := F16.Glue.exists_bipartition cs
  refine ⟨⟨c, fun i j hij => ?_⟩⟩
  by_cases h : i = j
  · subst j; rfl
  have hs : (cs.simple i * cs.simple j) ^ 2 = 1 := by simpa only [hc i j h hij] using cs.simple_mul_simple_pow i j
  have hinv (k : B) : (cs.simple k)⁻¹ = cs.simple k := inv_eq_of_mul_eq_one_left (by rw [← pow_two, cs.simple_sq])
  have hp : (cs.simple i * cs.simple j)⁻¹ = cs.simple i * cs.simple j := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hs)
  show cs.simple i * cs.simple j = cs.simple j * cs.simple i
  rw [← hp, mul_inv_rev, hinv, hinv]

end Cor

end VIII10C
