/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step26.MainOpt
public import Library.MilnorTools.RankMapField
public import Library.MilnorTools.ShellingOnFlats
public import Library.MilnorTools.BiUnionMapAtomEmb
public import Library.MilnorTools.OneMemOfInjective
public import Library.MilnorTools.PhOneRange
public import Library.MilnorBase.Koszul.Deformation
public import Library.MilnorTools.StSumZeroOfLt
public import Library.MilnorTools.InnerSmulSmul
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorTools.GrpCancelInv
public import Library.MilnorTools.WedgeFromShelling
public import Mathlib
public import Library.MilnorTools.RotToPMul
public import Library.ThirdParty.Extra.AlgebraicTopology.Sphere.BouquetCohomology
public import Library.ThirdParty.AlgebraicTopology.Singular.Contractible
public import Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import Library.ThirdParty.AlgebraicTopology.Singular.ModuleChains.Basic
public import Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Small.Equiv
public import Library.ThirdParty.Analysis.Convex.CoordinateSimplex
public import Library.ThirdParty.Analysis.Normed.Module.BallParts.Homeomorph
public import Library.ThirdParty.Topology.Homotopy.Extension.Ball
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section

/-!
# Definitions for the homology of the part in a flat, and a permutation-space chart

HAND PROOF. Most of the file is definitions: the chain map of a map of vertices, the induced map on homology, a filtration by words, realizations, the quotient spaces Z/L, the smash product with a sphere, and the complexified representation space with its norm. An orthogonal matrix keeps this norm (`nrm_cm`). The file proves these facts.
(1) The realization of a finite complex is compact, because it is a finite union of closed bounded sets (`rea_compact`).
(2) The maps on the quotient spaces are well defined.
(3) Each unitary representation E of a finite group G is an equivariant direct summand of a permutation space (`ex_chart`). Take a basis b_i. Let J(y) have the coordinate i of h⁻¹y at the place (h, i). Let A(x) = |G|⁻¹ Σ_h h Σ_i x(h, i) b_i. Then A J = 1, and both maps are equivariant after a change of the summation index.

FIDELITY. This is a support file. It proves no printed result of a paper. The definition `Corollary_23_2` only writes out the sentence of a corollary; this file does not prove it.
-/

namespace FANEQV
end FANEQV

namespace P3T95H
end P3T95H

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

namespace N3SIG

open F1 F16 P3T95H FANEQV

open scoped TensorProduct

section Push

variable {V : Type} [LinearOrder V]

/-- the matrix of the chain map of a vertex map `f` in dimension `n`: `[s] ↦ isg f s · [f s]` (the matrix of `FANEQV.push`) -/
def pushMx (K : Finset (Finset V)) (n : ℤ) (f : V → V) : Matrix (faces K n) (faces K n) ℤ :=
  fun t s => if (s : Finset V).image f = (t : Finset V) then isg f (s : Finset V) else 0

/-- the map on the complex chains that a vertex map `f` induces -/
noncomputable def pushC (K : Finset (Finset V)) (n : ℤ) (f : V → V) : ChainsK ℂ K n →ₗ[ℂ] ChainsK ℂ K n :=
  ((pushMx K n f).map (Int.cast : ℤ → ℂ)).mulVecLin

/-- `φ` is the map that the vertex map `f` induces on the reduced homology `H~_n(K; ℂ)`: the class of a cycle `z` goes to the class of `f_# z`,
with `f_# [x_0, ..., x_n] = [f x_0, ..., f x_n]` -/
def Induces (K : Finset (Finset V)) (n : ℤ) (f : V → V) (φ : homologyK ℂ K n →ₗ[ℂ] homologyK ℂ K n) : Prop :=
  ∀ z : LinearMap.ker (bdK ℂ K n (n - 1)), ∃ h : pushC K n f z.1 ∈ LinearMap.ker (bdK ℂ K n (n - 1)),
    φ (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨pushC K n f z.1, h⟩

variable {K : Finset (Finset V)} (hK : IsComplex K)

end Push

end N3SIG

namespace N3SIG

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY P3T95H FANEQV N3LAST MvPolynomial

open scoped TensorProduct

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- `ρ` is the reflection representation of `W` in orthonormal coordinates `e` of `V` -/
def Coord {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {n : ℕ} (ρ : W →* Matrix (Fin n) (Fin n) ℝ)
    (e : (B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) : Prop :=
  (∀ x y, e x ⬝ᵥ e y = F16.CoxeterMatrix.geometricForm M x y) ∧ ∀ w x, e (F16.CoxeterSystem.geometricRepresentation cs w x) = (ρ w).mulVec (e x)

/-- **Corollary 23.2.** `W` is a finite irreducible Coxeter group with a two-colouring of its nodes, `h` its Coxeter number (`χ.order`), `m ≥ 1`,
`D = mh + 2`, `Σ = cpfL cs χ m` the full complex and `R` its rotation; `rotT χ m (j, w)` is the vertex map `R^j w`. `V` is the reflection representation in
orthonormal coordinates `e`; such coordinates exist. `f` is a real invariant form of degree `D` with only the origin critical. `A = V^H` is a flat of
dimension `k + 1`, with an orthonormal frame `Bf`, `F` is the restriction of `f` to `A`, `N = N_W(P_A)/P_A`, and `Σ_A` is the part of `Σ` with all points in `A`.
Then `N × μ_D` acts on `H~_k(Σ_A; ℂ)`: the pair of the class of `g` and of `exp(2πi j/D)` acts as the map that the vertex map `R^j g` induces; and there is
a `ℂ`-linear isomorphism `T` onto `𝒥_A = J_A ⊗ (top form)` that carries this action to the action `JRep` of Theorem 23.1. -/
def Corollary_23_2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∃ (ρ : W →* Matrix (Fin (Fintype.card B)) (Fin (Fintype.card B)) ℝ) (e : (B →₀ ℝ) ≃ₗ[ℝ] (Fin (Fintype.card B) → ℝ)), Coord cs ρ e) ∧
      ∀ (n : ℕ) (ρ : W →* Matrix (Fin n) (Fin n) ℝ) (e : (B →₀ ℝ) ≃ₗ[ℝ] (Fin n → ℝ)), Coord cs ρ e →
      ∀ f : Po n, InvPoly ρ f → RealPoly f → f.IsHomogeneous (m * χ.order + 1 + 1) → OnlyZero (grad f) →
      ∀ (H : Subgroup W) (k : ℕ) (Bf : Matrix (Fin n) (Fin (k + 1)) ℝ) (hB : IsFrame (fixSp ρ H) Bf),
      ∃ (h : Orth (flatRep hB)) (hF : InvPoly (flatRep hB) (lsub (cm Bf) f)) (hh : (lsub (cm Bf) f).IsHomogeneous (m * χ.order + 1 + 1))
        (σ : Representation ℂ (ResGrp ρ (fixSp ρ H) × rootsOfUnity (m * χ.order + 1 + 1) ℂ) (homologyK ℂ (cpfmOn cs χ m (fixSet cs (H : Set W))) k))
        (T : homologyK ℂ (cpfmOn cs χ m (fixSet cs (H : Set W))) k ≃ₗ[ℂ] (Po (k + 1) ⧸ jac (lsub (cm Bf) f))),
        (∀ (g : Subgroup.normalizer (ptStab ρ (fixSp ρ H) : Set W)) (j : ℕ) (μ : rootsOfUnity (m * χ.order + 1 + 1) ℂ),
          ((μ : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * j / ((m : ℂ) * χ.order + 2)) →
            Induces (cpfmOn cs χ m (fixSet cs (H : Set W))) k (rotT χ m (j, (g : W))) (σ (QuotientGroup.mk g, μ))) ∧
        ∀ a x, T (σ a x) = JRep h hF hh a (T x)

end N3SIG

namespace N3SIG

open N3LAST MvPolynomial

open scoped DirectSum

section Filt

variable {U : Type} [AddCommGroup U] [Module ℂ U] {G : Type} [Group G] (σ : Representation ℂ G U) {ι : Type} (A : ι → U →ₗ[ℂ] U) (S : Submodule ℂ U)

/-- `Word i w`: `w` is a product of group operators and of `i` of the operators `A` -/
inductive Word : ℕ → (U →ₗ[ℂ] U) → Prop
  | one : Word 0 LinearMap.id
  | act {i : ℕ} {w : U →ₗ[ℂ] U} (g : G) : Word i w → Word i (σ g ∘ₗ w)
  | op {i : ℕ} {w : U →ₗ[ℂ] U} (a : ι) : Word i w → Word (i + 1) (A a ∘ₗ w)

/-- the span of the images of `S` under the words with at most `i` operators `A` and any number of group operators -/
def Fil (i : ℕ) : Submodule ℂ U := Submodule.span ℂ {y | ∃ j ≤ i, ∃ w, Word σ A j w ∧ ∃ v ∈ S, y = w v}

/-- the step before the step `i`; it is zero for `i = 0` -/
def Prev : ℕ → Submodule ℂ U
  | 0 => ⊥
  | i + 1 => Fil σ A S i

/-- the piece `F_i / F_(i-1)` -/
abbrev GrC (i : ℕ) : Type := SQ U (Fil σ A S i) (Prev σ A S i)

def Gr : Type := DirectSum ℕ (GrC σ A S)

instance : AddCommGroup (Gr σ A S) := inferInstanceAs (AddCommGroup (DirectSum ℕ (GrC σ A S)))

instance : Module ℂ (Gr σ A S) := inferInstanceAs (Module ℂ (DirectSum ℕ (GrC σ A S)))

variable {σ A S}

variable (σ A S)

variable {σ A S}

/-- a family of projections on the steps of the filtration -/
structure Proj (σ : Representation ℂ G U) (A : ι → U →ₗ[ℂ] U) (S : Submodule ℂ U) (π : ℕ → U →ₗ[ℂ] U) : Prop where
  mem : ∀ i x, π i x ∈ Fil σ A S i
  self : ∀ i, ∀ x ∈ Fil σ A S i, π i x = x
  tower : ∀ i j, i ≤ j → ∀ x, π i (π j x) = π i x
  comm : ∀ i g x, π i (σ g x) = σ g (π i x)

variable {π : ℕ → U →ₗ[ℂ] U} (hπ : Proj σ A S π) {N : ℕ} (hN : Fil σ A S N = ⊤)

variable (σ A S)

variable {σ A S}

end Filt

end N3SIG

namespace N3SIG

open F1 P1OF P3T95H FANEQV N3LAST MvPolynomial FCKOSZ

open scoped ContDiff

section Rl

variable {V : Type} [LinearOrder V]

/-- the points of the realization of `K`, in barycentric coordinates -/
def Rea (K : Finset (Finset V)) : Set (V → ℝ) := {b | (∀ v, 0 ≤ b v) ∧ ∃ s ∈ K, (∀ v, v ∉ s → b v = 0) ∧ ∑ v ∈ s, b v = 1}

/-- the affine map to the realization with the vertices `o_0, ..., o_k` -/
def ch {k : ℕ} (o : Fin (k + 1) → V) (b : Fin (k + 1) → ℝ) : V → ℝ := fun v => ∑ j, if o j = v then b j else 0

variable {K : Finset (Finset V)} {k : ℕ}

variable {n : ℕ}

/-- `v` is smooth on each closed simplex of `K`, with values in `X` -/
structure PS (K : Finset (Finset V)) (v : (V → ℝ) → (Fin n → ℂ)) (X : Set (Fin n → ℂ)) : Prop where
  smooth : ∀ (k : ℕ) (o : Fin (k + 1) → V) (s : Finset V), s ∈ K → (∀ j, o j ∈ s) → ∃ g : (Fin (k + 1) → ℝ) → (Fin n → ℂ), ContDiff ℝ ∞ g ∧ ∀ b ∈ Smx k, v (ch o b) = g b
  mem : ∀ b ∈ Rea K, v b ∈ X

variable {v : (V → ℝ) → (Fin n → ℂ)} {X : Set (Fin n → ℂ)} (h : PS K v X)

end Rl

end N3SIG

namespace N3SIG

open F1 P1OF P3T95H FANEQV N3LAST MvPolynomial FCKOSZ

open scoped ContDiff

section Cpt

variable {V : Type} [LinearOrder V] {K : Finset (Finset V)}

theorem rea_compact : IsCompact (Rea K) := by
  have h1 : Rea K = ⋃ s ∈ (K : Set (Finset V)), {b : V → ℝ | (∀ v, 0 ≤ b v) ∧ (∀ v, v ∉ s → b v = 0) ∧ ∑ v ∈ s, b v = 1} := by
    ext b
    simp only [Rea, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨h, s, hs, h2, h3⟩; exact ⟨s, hs, h, h2, h3⟩
    · rintro ⟨s, hs, h, h2, h3⟩; exact ⟨h, s, hs, h2, h3⟩
  rw [h1]
  refine K.finite_toSet.isCompact_biUnion fun s _ => ?_
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : V => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
  · change IsClosed ({b : V → ℝ | ∀ v, 0 ≤ b v} ∩ ({b : V → ℝ | ∀ v, v ∉ s → b v = 0} ∩ {b : V → ℝ | ∑ v ∈ s, b v = 1}))
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const
    · exact isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
  · rintro b ⟨h, h2, h3⟩ v -
    refine ⟨h v, ?_⟩
    by_cases hv : v ∈ s
    · rw [← h3]; exact Finset.single_le_sum (fun u _ => h u) hv
    · rw [h2 v hv]; exact zero_le_one

instance : CompactSpace (Rea K) := isCompact_iff_compactSpace.1 rea_compact

end Cpt

section Trial

variable {V : Type} [LinearOrder V] {K : Finset (Finset V)} {n : ℕ}

variable {G : Type} [Group G] [Fintype G] [MulAction G V] (ρ : G →* Matrix (Fin n) (Fin n) ℝ)

/-- the normalisation `x f(x)^{-1/D}`, with the branch that is `1` at `1` -/
noncomputable def nrm (f : Po n) (D : ℕ) (x : Fin n → ℂ) : Fin n → ℂ := (eval x f) ^ (-((D : ℂ)⁻¹)) • x

variable {ρ}

end Trial

end N3SIG

namespace N3SIG

open F1 P3T95H N3LAST CategoryTheory AlgebraicTopology Convexity Simplicial

section Sph

/-- the boundary of the standard simplex with the vertices `0, ..., k` -/
def Bd (k : ℕ) : Set (Fin (k + 1) → ℝ) := {b | b ∈ Smx k ∧ ∃ i, b i = 0}

/-- the barycenter of the face opposite to the vertex `0` -/
noncomputable def pt (k : ℕ) : Fin (k + 1 + 1) → ℝ := Fin.cons 0 fun _ => ((k : ℝ) + 1)⁻¹

end Sph

end N3SIG

namespace N3SIG.E

open Set Filter Topology Function

open scoped unitInterval

section Quot

variable {Z Y : Type}

/-- the equivalence relation that makes the set `A` one point -/
def qS (A : Set Z) : Setoid Z where
  r x y := x = y ∨ (x ∈ A ∧ y ∈ A)
  iseqv := ⟨fun x => Or.inl rfl, by rintro x y (h | h); exacts [Or.inl h.symm, Or.inr ⟨h.2, h.1⟩], by
    rintro x y z (h | h) (h' | h')
    · exact Or.inl (h.trans h')
    · exact Or.inr (h ▸ h')
    · exact Or.inr (h' ▸ h)
    · exact Or.inr ⟨h.1, h'.2⟩⟩

/-- the quotient space `Z/A` -/
abbrev Qt (A : Set Z) : Type := Quotient (qS A)

theorem Qt.sound {A : Set Z} {x y : Z} (hx : x ∈ A) (hy : y ∈ A) : (Quotient.mk (qS A) x) = Quotient.mk (qS A) y := Quotient.sound (Or.inr ⟨hx, hy⟩)

variable [TopologicalSpace Z] [TopologicalSpace Y]

/-- the subset of `Z ⊕ pt` that becomes the base point of `Z/L` -/
def cp (L : Set Z) : Set (Z ⊕ Unit) := {z | ∀ x, z = Sum.inl x → x ∈ L}

/-- `Z/L` with its base point (a separate base point when `L` is empty) -/
abbrev Cl (L : Set Z) : Type := Qt (cp L)

namespace Cl

variable {L : Set Z}

def mk (L : Set Z) (x : Z) : Cl L := Quotient.mk _ (Sum.inl x)

def pt (L : Set Z) : Cl L := Quotient.mk _ (Sum.inr ())

theorem mk_eq {x : Z} (h : x ∈ L) : mk L x = pt L := Qt.sound (fun y hy => by rw [Sum.inl.injEq] at hy; exact hy ▸ h) (fun y hy => by cases hy)

/-- a map out of `Z/L` -/
def lift (F : Z → Y) (hF : Continuous F) (y0 : Y) (h : ∀ x ∈ L, F x = y0) : C(Cl L, Y) where
  toFun := Quotient.lift (Sum.elim F fun _ => y0) (by
    have key : ∀ z ∈ cp L, Sum.elim F (fun _ => y0) z = y0 := by
      rintro (x | u) hz
      · exact h x (hz x rfl)
      · rfl
    rintro x y (h1 | h1)
    · rw [h1]
    · rw [key x h1.1, key y h1.2])
  continuous_toFun := Continuous.quotient_lift (hF.sumElim continuous_const) _

@[simp] theorem lift_mk {F : Z → Y} {hF : Continuous F} {y0 : Y} {h : ∀ x ∈ L, F x = y0} (x : Z) : lift F hF y0 h (mk L x) = F x := rfl

@[simp] theorem lift_pt {F : Z → Y} {hF : Continuous F} {y0 : Y} {h : ∀ x ∈ L, F x = y0} : lift F hF y0 h (pt L) = y0 := rfl

/-- the action on `Z/L` -/
def act {G : Type} (a : G → Z → Z) (ha : ∀ g, ∀ x ∈ L, a g x ∈ L) (g : G) : Cl L → Cl L :=
  Quotient.lift (Sum.elim (fun x => mk L (a g x)) fun _ => pt L) (by
    have key : ∀ z ∈ cp L, Sum.elim (fun x => mk L (a g x)) (fun _ => pt L) z = pt L := by
      rintro (x | u) hz
      · exact mk_eq (ha g x (hz x rfl))
      · rfl
    rintro x y (h1 | h1)
    · rw [h1]
    · rw [key x h1.1, key y h1.2])

variable {G : Type} {a : G → Z → Z} {ha : ∀ g, ∀ x ∈ L, a g x ∈ L}

@[simp] theorem act_mk (g : G) (x : Z) : act a ha g (mk L x) = mk L (a g x) := rfl

@[simp] theorem act_pt (g : G) : act a ha g (pt L) = pt L := rfl

end Cl

end Quot

end N3SIG.E

namespace N3SIG.E

open Set Filter Topology Function

open scoped unitInterval

section Smash

variable {V C : Type} [TopologicalSpace V] [TopologicalSpace C]

/-- the wedge inside the product `S^V × C₊` -/
def wedge (V C : Type) : Set (OnePoint V × (C ⊕ Unit)) := {p | p.1 = OnePoint.infty ∨ p.2 = Sum.inr ()}

/-- the smash product `S^V ∧ C₊` of the one-point compactification of `V` and of `C` with a disjoint base point -/
abbrev Sm (V C : Type) : Type := Qt (wedge V C)

def Sm.mk (v : OnePoint V) (q : C) : Sm V C := Quotient.mk _ (v, Sum.inl q)

/-- the base point of the smash product -/
def Sm.pt (V C : Type) : Sm V C := Quotient.mk _ (OnePoint.infty, Sum.inr ())

/-- the action on the smash product that comes from the actions on `V` and `C` -/
def Sm.act {G : Type} (a : G → V → V) (b : G → C → C) (g : G) : Sm V C → Sm V C :=
  Quotient.map (fun p => (OnePoint.map (a g) p.1, Sum.map (b g) id p.2)) (by
    rintro x y (h | ⟨h, h'⟩)
    · exact Or.inl (by rw [h])
    · refine Or.inr ⟨?_, ?_⟩
      · rcases h with h | h
        · exact Or.inl (by dsimp only; rw [h]; rfl)
        · exact Or.inr (by dsimp only; rw [h]; rfl)
      · rcases h' with h | h
        · exact Or.inl (by dsimp only; rw [h]; rfl)
        · exact Or.inr (by dsimp only; rw [h]; rfl))

variable {G : Type} {a : G → V → V} {b : G → C → C}

@[simp] theorem Sm.act_mk (g : G) (v : V) (q : C) : Sm.act a b g (Sm.mk (v : OnePoint V) q) = Sm.mk ((a g v : V) : OnePoint V) (b g q) := rfl

@[simp] theorem Sm.act_pt (g : G) : Sm.act a b g (Sm.pt V C) = Sm.pt V C := rfl

end Smash

end N3SIG.E

namespace N3SIG.E

open N3LAST Finset Convexity

section Fd

variable {k : ℕ}

instance bd_ne : Nonempty (Bd (k + 1)) := ⟨⟨pt k, by
  have h0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨⟨fun j => ?_, ?_⟩, 0, rfl⟩
  · refine Fin.cases le_rfl (fun j => ?_) j
    exact (inv_pos.2 h0).le
  · unfold pt; rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rw [mul_inv_cancel₀ h0.ne', zero_add]⟩⟩

variable {Y : Type} [TopologicalSpace Y]

end Fd

end N3SIG.E

noncomputable section

noncomputable section

namespace N3SIG.M

open N3CANC N3LAT N3ID Function N3RATL N3LAST N3REC N3SIG.E SkelH N3FERM MvPolynomial

open scoped MonoidAlgebra

section Lev

variable {N W : Type} [Group N] [Finite N] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction N W] [UA N W]

instance lvCont (f : W → ℂ) [Iv N f] : ContinuousConstSMul N (Lv f) := ⟨fun n => by
  have h1 : Continuous fun x : W => n • x := (N3RATL.lin n : W →L[ℂ] W).continuous
  exact Continuous.subtype_mk (h1.comp continuous_subtype_val) _⟩

end Lev

end N3SIG.M

noncomputable section

namespace N3SIG.M

open N3CANC N3LAT N3ID Function N3RATL N3LAST N3REC N3SIG.E SkelH N3FERM MvPolynomial

open scoped MonoidAlgebra

section Space

variable {G : Type} [Group G] {n : ℕ}

/-- the complexified space with the action of `G` by the matrices `ρ g` -/
def Vc (_ρ : G →* Matrix (Fin n) (Fin n) ℝ) : Type := EuclideanSpace ℂ (Fin n)

variable (ρ : G →* Matrix (Fin n) (Fin n) ℝ)

instance : NormedAddCommGroup (Vc ρ) := inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin n)))

instance : InnerProductSpace ℂ (Vc ρ) := inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin n)))

instance : FiniteDimensional ℂ (Vc ρ) := inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ (Fin n)))

/-- the coordinates -/
def vco : Vc ρ ≃ₗ[ℂ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)

theorem vco_norm (x : Vc ρ) : ‖x‖ ^ 2 = ∑ i, ‖vco ρ x i‖ ^ 2 := EuclideanSpace.norm_sq_eq (𝕜 := ℂ) (n := Fin n) x

instance vcAct : DistribMulAction G (Vc ρ) where
  smul g x := (vco ρ).symm ((cm (ρ g)).mulVec (vco ρ x))
  one_smul x := by
    change (vco ρ).symm ((cm (ρ 1)).mulVec (vco ρ x)) = x
    rw [map_one, cm_one, Matrix.one_mulVec, LinearEquiv.symm_apply_apply]
  mul_smul g g' x := by
    change (vco ρ).symm ((cm (ρ (g * g'))).mulVec (vco ρ x)) = (vco ρ).symm ((cm (ρ g)).mulVec (vco ρ ((vco ρ).symm ((cm (ρ g')).mulVec (vco ρ x)))))
    rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, ← cm_mul, ← map_mul]
  smul_zero g := by
    change (vco ρ).symm ((cm (ρ g)).mulVec (vco ρ 0)) = 0
    rw [map_zero, Matrix.mulVec_zero, map_zero]
  smul_add g x y := by
    change (vco ρ).symm ((cm (ρ g)).mulVec (vco ρ (x + y))) = (vco ρ).symm ((cm (ρ g)).mulVec (vco ρ x)) + (vco ρ).symm ((cm (ρ g)).mulVec (vco ρ y))
    rw [map_add, Matrix.mulVec_add, map_add]

theorem vco_smul (g : G) (x : Vc ρ) : vco ρ (g • x) = (cm (ρ g)).mulVec (vco ρ x) := (vco ρ).apply_symm_apply _

theorem nrm_cm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M * M.transpose = 1) (x : Fin n → ℂ) : ∑ i, ‖(cm M).mulVec x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have h1 : ∀ y : Fin n → ℂ, ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := fun y => by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    push_cast
    exact Finset.sum_congr rfl fun i _ => (Complex.conj_mul' (y i)).symm
  have h2 : (cm M).conjTranspose * cm M = 1 := by
    have h3 : (cm M).conjTranspose = cm M.transpose := by
      ext i j
      rw [Matrix.conjTranspose_apply]
      exact Complex.conj_ofReal _
    rw [h3, ← cm_mul, mul_eq_one_comm.1 hM, cm_one]
  apply Complex.ofReal_injective
  rw [h1, h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]

instance vcUA [ho : Fact (Orth ρ)] : UA G (Vc ρ) where
  comm g c x := (vco ρ).injective (by rw [vco_smul, map_smul, map_smul, vco_smul, Matrix.mulVec_smul])
  nrm g x := by
    have h1 : ‖g • x‖ ^ 2 = ‖x‖ ^ 2 := by rw [vco_norm, vco_norm, vco_smul]; exact nrm_cm (ho.out g) _
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

end Space

section Chart

variable {G E : Type} [Group G] [Fintype G] [DecidableEq G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E] [UA G E]

/-- the index set of a regular permutation space -/
def Ixr (G : Type) (m : ℕ) : Type := G × Fin m

instance (m : ℕ) : Fintype (Ixr G m) := inferInstanceAs (Fintype (G × Fin m))

instance (m : ℕ) : DecidableEq (Ixr G m) := inferInstanceAs (DecidableEq (G × Fin m))

instance (m : ℕ) : MulAction G (Ixr G m) where
  smul g p := (g * p.1, p.2)
  one_smul p := Prod.ext (one_mul _) rfl
  mul_smul g g' p := Prod.ext (mul_assoc _ _ _) rfl

/-- **Each unitary representation of a finite group is a summand of a permutation space.** -/
theorem ex_chart : ∃ (A : (Ixr G (Module.finrank ℝ E) → ℝ) →L[ℝ] E) (J : E →L[ℝ] (Ixr G (Module.finrank ℝ E) → ℝ)), Cht G A J := by
  classical
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let b := Module.finBasis ℝ E
  let l : G → (E →ₗ[ℝ] E) := fun g => { toFun := fun x => g • x, map_add' := smul_add g, map_smul' := fun r x => smul_real g r x }
  let J0 : E →ₗ[ℝ] (Ixr G (Module.finrank ℝ E) → ℝ) := LinearMap.pi fun p => (b.coord p.2) ∘ₗ l p.1⁻¹
  let A0 : (Ixr G (Module.finrank ℝ E) → ℝ) →ₗ[ℝ] E := ((Fintype.card G : ℝ)⁻¹) • ∑ h : G, l h ∘ₗ (∑ i, (LinearMap.proj (R := ℝ) (φ := fun _ : Ixr G (Module.finrank ℝ E) => ℝ) ((h, i) : G × Fin (Module.finrank ℝ E))).smulRight (b i))
  have J0v : ∀ y (p : G × Fin (Module.finrank ℝ E)), J0 y p = b.repr (p.1⁻¹ • y) p.2 := fun _ _ => rfl
  have A0v : ∀ x, A0 x = (Fintype.card G : ℝ)⁻¹ • ∑ h : G, h • ∑ i, x ((h, i) : G × Fin (Module.finrank ℝ E)) • b i := fun x => by
    change (Fintype.card G : ℝ)⁻¹ • (∑ h : G, l h ∘ₗ _) x = _
    rw [LinearMap.sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
    exact congrArg (fun v : E => h • v) (LinearMap.sum_apply _ _ _)
  have c0 : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨A0.toContinuousLinearMap, J0.toContinuousLinearMap, ⟨fun y => ?_, fun g x => ?_, fun g y => ?_⟩⟩
  · change A0 (J0 y) = y
    rw [A0v]
    have h1 : ∀ h : G, h • ∑ i, J0 y ((h, i) : G × Fin (Module.finrank ℝ E)) • b i = y := fun h => by
      have h2 : ∑ i, J0 y ((h, i) : G × Fin (Module.finrank ℝ E)) • b i = h⁻¹ • y := b.sum_repr (h⁻¹ • y)
      rw [h2, smul_inv_smul]
    rw [Finset.sum_congr rfl fun h _ => h1 h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ c0, one_smul]
  · change A0 (pa g x) = g • A0 x
    rw [A0v, A0v, smul_real]
    refine congrArg _ ?_
    rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft g)]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [smul_smul]
    refine congrArg (fun t => (g * h) • t) (Finset.sum_congr rfl fun i _ => congrArg (fun r : ℝ => r • b i) ?_)
    change x (g⁻¹ * (g * h), i) = x (h, i)
    rw [inv_mul_cancel_left]
  · funext p
    change b.repr (p.1⁻¹ • g • y) p.2 = b.repr ((g⁻¹ * p.1)⁻¹ • y) p.2
    rw [smul_smul, mul_inv_rev, inv_inv]

end Chart

end N3SIG.M

noncomputable section

noncomputable section

noncomputable section

noncomputable section

noncomputable section

noncomputable section

noncomputable section
