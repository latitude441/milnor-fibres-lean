/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.AlgebraicTopology.Singular.Relative
public import Library.ThirdParty.AlgebraicTopology.Singular.Twisted.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/AlgebraicTopology/Singular/Twisted/Relative.lean). -/

public section

noncomputable section

open CategoryTheory Limits TauCeti

open scoped Simplicial

universe u v w

namespace TopPair

variable {R : Type u} [Ring R] (P : TopPair.{v})
  (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)

/-- The restriction to the subspace of a topological pair of a local coefficient system on its
ambient space, that is, the pullback of the system along the inclusion. -/
abbrev subspaceSystem : LocalCoefficientSystem.{u, v, max v w} R P.snd :=
  (LocalCoefficientSystem.pullback P.map.hom).obj L

/-- The relative twisted singular chain complex of a topological pair `(X, A)` with coefficients
in a local coefficient system `L` on `X`: the quotient of the twisted chains of `X` by the
twisted chains of `A`. -/
def twistedChainComplex : ChainComplex (ModuleCat.{max v w} R) ℕ :=
  cokernel (LocalCoefficientSystem.twistedChainComplexMap P.map L)

/-- The quotient map from the twisted chains of the ambient space onto the relative twisted
chains of the pair. -/
def twistedChainComplexπ :
    L.twistedChainComplex ⟶ P.twistedChainComplex L :=
  cokernel.π _

instance : Epi (P.twistedChainComplexπ L) := coequalizer.π_epi

@[reassoc (attr := simp)]
lemma twistedChainComplexMap_comp_twistedChainComplexπ :
    LocalCoefficientSystem.twistedChainComplexMap P.map L ≫ P.twistedChainComplexπ L = 0 :=
  cokernel.condition _

/-- The cokernel cofork presenting the relative twisted chain complex of a pair as the quotient
of the ambient twisted chains by the twisted chains of the subspace. -/
def cokernelCoforkTwistedChainComplex :
    CokernelCofork (LocalCoefficientSystem.twistedChainComplexMap P.map L) :=
  CokernelCofork.ofπ _ (P.twistedChainComplexMap_comp_twistedChainComplexπ L)

/-- The relative twisted chain complex of a pair is the cokernel of the inclusion of the twisted
chains of its subspace. -/
def isColimitCokernelCoforkTwistedChainComplex :
    IsColimit (P.cokernelCoforkTwistedChainComplex L) :=
  cokernelIsCokernel _

/-- In every degree the subspace inclusion followed by the relative quotient is zero. -/
@[reassoc (attr := simp)]
lemma twistedChainComplex_condition_f (i : ℕ) :
    (LocalCoefficientSystem.twistedChainComplexMap P.map L).f i ≫
      (P.twistedChainComplexπ L).f i = 0 := by
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
    congrArg (fun k ↦ k.f i) (P.twistedChainComplexMap_comp_twistedChainComplexπ L)

/-- The summand of a simplex coming from the subspace vanishes in relative twisted chains. -/
@[reassoc (attr := simp)]
lemma ιTwistedChainComplex_twistedChainComplexπ_f (n : ℕ)
    (σ : (TopCat.toSSet.obj P.snd) _⦋n⦌) :
    LocalCoefficientSystem.ιTwistedChainComplex L n ((TopCat.toSSet.map P.map).app _ σ) ≫
      (P.twistedChainComplexπ L).f n = 0 := by
  have h := congrArg (fun k ↦
    LocalCoefficientSystem.ιTwistedChainComplex (P.subspaceSystem L) n σ ≫ k)
    (P.twistedChainComplex_condition_f L n)
  rw [← Category.assoc,
    LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexMap_f] at h
  exact h.trans (comp_zero)

/-- The relative twisted chains in each degree are the cokernel of the subspace chains. -/
def isColimitCokernelCoforkTwistedChainComplexX (i : ℕ) :
    IsColimit (CokernelCofork.ofπ ((P.twistedChainComplexπ L).f i)
      (P.twistedChainComplex_condition_f L i)) :=
  CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkTwistedChainComplex L)
    (HomologicalComplex.eval _ _ i)

/-- The degree-`i` part `0 ⟶ Cᵢ(A; L|A) ⟶ Cᵢ(X; L) ⟶ Cᵢ(X, A; L) ⟶ 0` of the twisted chain
sequence of a pair is split: it is exact since the relative chains are the cokernel of the
subspace chains, and its first map is a split monomorphism, induced by the injection of the
singular simplices of `A` into those of `X`. -/
def twistedChainComplexXSplitting (i : ℕ) :
    (ShortComplex.mk _ _ (P.twistedChainComplex_condition_f L i)).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction _
    (ShortComplex.exact_of_g_is_cokernel _ (P.isColimitCokernelCoforkTwistedChainComplexX L i))
    (retraction ((LocalCoefficientSystem.twistedChainComplexMap P.map L).f i))
    (IsSplitMono.id _) (epi_of_isColimit_cofork (P.isColimitCokernelCoforkTwistedChainComplexX L i))

/-- The relative twisted chains `Cᵢ(X, A; L)` of a pair are a retract of the ambient twisted
chains `Cᵢ(X; L)`: the degree-`i` twisted chain sequence of the pair is split
(`TopPair.twistedChainComplexXSplitting`), so the quotient map to the relative chains has a
section. -/
def twistedChainComplexXRetract (i : ℕ) :
    Retract ((P.twistedChainComplex L).X i) (L.twistedChainComplex.X i) :=
  ⟨(P.twistedChainComplexXSplitting L i).s, (P.twistedChainComplexπ L).f i,
    (P.twistedChainComplexXSplitting L i).s_g⟩

/-- If every fibre of `L` is projective, then so is every degree of the relative twisted chain
complex of a pair, a retract of the ambient twisted chains. -/
instance projective_twistedChainComplex_X [∀ x, Projective (L.obj x)] (i : ℕ) :
    Projective ((P.twistedChainComplex L).X i) :=
  (P.twistedChainComplexXRetract L i).projective

/-- Descend a map out of the ambient twisted chains to the relative twisted chain complex when it
vanishes on the chains of the subspace. -/
def twistedChainComplexDesc {K : ChainComplex (ModuleCat.{max v w} R) ℕ}
    (k : L.twistedChainComplex ⟶ K)
    (hk : LocalCoefficientSystem.twistedChainComplexMap P.map L ≫ k = 0) :
    P.twistedChainComplex L ⟶ K :=
  cokernel.desc _ k hk

/-- The map descended to relative twisted chains agrees with the original map after the quotient
map from the ambient twisted chains. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexπ_comp_twistedChainComplexDesc
    {K : ChainComplex (ModuleCat.{max v w} R) ℕ} (k : L.twistedChainComplex ⟶ K)
    (hk : LocalCoefficientSystem.twistedChainComplexMap P.map L ≫ k = 0) :
    P.twistedChainComplexπ L ≫ P.twistedChainComplexDesc L k hk = k :=
  cokernel.π_desc _ _ _

/-- Two maps out of a relative twisted chain complex agree if they agree after the quotient map
from ambient twisted chains. -/
@[ext]
lemma twistedChainComplex_hom_ext {K : ChainComplex (ModuleCat.{max v w} R) ℕ}
    {f g : P.twistedChainComplex L ⟶ K}
    (h : P.twistedChainComplexπ L ≫ f = P.twistedChainComplexπ L ≫ g) : f = g :=
  (cancel_epi (P.twistedChainComplexπ L)).1 h

section Coeff

variable {k : ℕ}

/-- Every relative twisted chain is the class of an ambient twisted chain. -/
lemma twistedChainComplexπ_f_surjective :
    Function.Surjective ((P.twistedChainComplexπ L).f k).hom :=
  (ModuleCat.epi_iff_surjective _).1
    (epi_of_isColimit_cofork (P.isColimitCokernelCoforkTwistedChainComplexX L k))

/-- A singular simplex of the ambient space of a pair comes from the subspace exactly when its
image lies in the subspace. -/
lemma mem_range_toSSet_map_app_iff_range_simplexMap_subset
    (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌) :
    σ ∈ Set.range ((TopCat.toSSet.map P.map).app _) ↔
      Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map := by
  rw [P.isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff]
  constructor <;> rintro h _ ⟨p, rfl⟩
  · exact h ⟨p.down, rfl⟩
  · exact h ⟨⟨p⟩, rfl⟩

/-- The summand of a simplex whose image lies in the subspace vanishes in relative twisted
chains. -/
lemma ιTwistedChainComplex_twistedChainComplexπ_f_of_range_subset
    (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌) (hσ : Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map) :
    LocalCoefficientSystem.ιTwistedChainComplex L k σ ≫ (P.twistedChainComplexπ L).f k = 0 := by
  obtain ⟨τ, rfl⟩ := (P.mem_range_toSSet_map_app_iff_range_simplexMap_subset σ).2 hσ
  exact P.ιTwistedChainComplex_twistedChainComplexπ_f L k τ

/-- The coefficient of a relative twisted chain on a singular simplex of the ambient space whose
image does not lie in the subspace: the coefficient on that simplex of any ambient twisted chain
representing it. -/
def twistedChainComplexCoeff (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌)
    (hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map) :
    (P.twistedChainComplex L).X k ⟶ L.obj (LocalCoefficientSystem.initialVertex σ) :=
  (P.isColimitCokernelCoforkTwistedChainComplexX L k).desc
    (CokernelCofork.ofπ (LocalCoefficientSystem.twistedChainComplexCoeff L σ) (by
      refine LocalCoefficientSystem.twistedChainComplex_hom_ext _ fun τ ↦ ?_
      rw [LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexMap_f_assoc, comp_zero]
      exact LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexCoeff_of_ne L
        fun h ↦ hσ ((P.mem_range_toSSet_map_app_iff_range_simplexMap_subset σ).1 ⟨τ, h⟩)))

/-- The coefficient of the class of an ambient twisted chain is its coefficient. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexπ_f_twistedChainComplexCoeff (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌)
    (hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map) :
    (P.twistedChainComplexπ L).f k ≫ P.twistedChainComplexCoeff L σ hσ =
      LocalCoefficientSystem.twistedChainComplexCoeff L σ :=
  (P.isColimitCokernelCoforkTwistedChainComplexX L k).fac _ WalkingParallelPair.one

/-- The coefficient of the class of an ambient twisted chain is its coefficient. -/
@[simp]
lemma twistedChainComplexCoeff_twistedChainComplexπ_f_apply (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌)
    (hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map) (y : L.twistedChainComplex.X k) :
    (P.twistedChainComplexCoeff L σ hσ).hom (((P.twistedChainComplexπ L).f k).hom y) =
      (LocalCoefficientSystem.twistedChainComplexCoeff L σ).hom y :=
  congrArg (fun f ↦ f.hom y) (P.twistedChainComplexπ_f_twistedChainComplexCoeff L σ hσ)

/-- A relative twisted chain is determined by its coefficients on the simplices whose image does
not lie in the subspace. -/
lemma twistedChainComplex_ext_coeff {y y' : (P.twistedChainComplex L).X k}
    (h : ∀ σ hσ, (P.twistedChainComplexCoeff L σ hσ).hom y =
      (P.twistedChainComplexCoeff L σ hσ).hom y') : y = y' := by
  obtain ⟨a, rfl⟩ := P.twistedChainComplexπ_f_surjective L y
  obtain ⟨a', rfl⟩ := P.twistedChainComplexπ_f_surjective L y'
  rw [← sub_eq_zero, ← map_sub]
  have ha (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌)
      (hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map) :
      (LocalCoefficientSystem.twistedChainComplexCoeff L σ).hom (a - a') = 0 := by
    simpa [sub_eq_zero] using h σ hσ
  rw [← LocalCoefficientSystem.sum_ιTwistedChainComplex_twistedChainComplexCoeff L (a - a')
    (s := (LocalCoefficientSystem.finite_support_twistedChainComplexCoeff L
      (a - a')).toFinset) fun ρ hρ ↦ by simpa using hρ, map_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_cases hσ : Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      P.ιTwistedChainComplex_twistedChainComplexπ_f_of_range_subset L σ hσ, ModuleCat.hom_zero,
      LinearMap.zero_apply]
  · rw [ha σ hσ, map_zero, map_zero]

end Coeff

section Coefficients

variable {L K J : LocalCoefficientSystem.{u, v, max v w} R P.fst}

/-- A morphism of local coefficient systems induces a map of relative twisted chain complexes. -/
def twistedChainComplexCoefficientMap (η : L ⟶ K) :
    P.twistedChainComplex L ⟶ P.twistedChainComplex K :=
  P.twistedChainComplexDesc L
    (LocalCoefficientSystem.twistedChainComplexCoefficientMap η ≫
      P.twistedChainComplexπ K)
    (by rw [LocalCoefficientSystem.twistedChainComplexMap_naturality_assoc,
      P.twistedChainComplexMap_comp_twistedChainComplexπ, comp_zero])

/-- The relative coefficient map commutes with the quotient maps from ambient twisted chains. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexπ_comp_twistedChainComplexCoefficientMap (η : L ⟶ K) :
    P.twistedChainComplexπ L ≫ P.twistedChainComplexCoefficientMap η =
      LocalCoefficientSystem.twistedChainComplexCoefficientMap η ≫
        P.twistedChainComplexπ K :=
  P.twistedChainComplexπ_comp_twistedChainComplexDesc _ _ _

/-- The identity of a coefficient system induces the identity on relative twisted chains. -/
@[simp]
lemma twistedChainComplexCoefficientMap_id (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) :
    P.twistedChainComplexCoefficientMap (𝟙 L) = 𝟙 (P.twistedChainComplex L) := by
  apply (cancel_epi (P.twistedChainComplexπ L)).1
  simp

/-- Relative twisted chain maps respect composition of coefficient morphisms. -/
@[simp, reassoc]
lemma twistedChainComplexCoefficientMap_comp (η : L ⟶ K) (θ : K ⟶ J) :
    P.twistedChainComplexCoefficientMap (η ≫ θ) =
      P.twistedChainComplexCoefficientMap η ≫ P.twistedChainComplexCoefficientMap θ := by
  apply (cancel_epi (P.twistedChainComplexπ L)).1
  simp

/-- An isomorphism of coefficient systems induces an isomorphism of relative twisted chain
complexes. -/
def twistedChainComplexCoefficientIso (e : L ≅ K) :
    P.twistedChainComplex L ≅ P.twistedChainComplex K where
  hom := P.twistedChainComplexCoefficientMap e.hom
  inv := P.twistedChainComplexCoefficientMap e.inv
  hom_inv_id := by rw [← twistedChainComplexCoefficientMap_comp, e.hom_inv_id]; simp
  inv_hom_id := by rw [← twistedChainComplexCoefficientMap_comp, e.inv_hom_id]; simp

@[simp]
lemma twistedChainComplexCoefficientIso_hom (e : L ≅ K) :
    (P.twistedChainComplexCoefficientIso e).hom =
      P.twistedChainComplexCoefficientMap e.hom :=
  (rfl)

@[simp]
lemma twistedChainComplexCoefficientIso_inv (e : L ≅ K) :
    (P.twistedChainComplexCoefficientIso e).inv =
      P.twistedChainComplexCoefficientMap e.inv :=
  (rfl)

end Coefficients

/-- The twisted chain sequence of a topological pair: the twisted chains of the subspace, of the
ambient space, and of the pair. -/
abbrev twistedChainComplexShortComplex :
    ShortComplex (ChainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk _ _ (P.twistedChainComplexMap_comp_twistedChainComplexπ L)

/-- A coefficient morphism gives a morphism of the short exact twisted chain sequences of a
pair. -/
def twistedChainComplexShortComplexCoefficientMap
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K) :
    P.twistedChainComplexShortComplex L ⟶ P.twistedChainComplexShortComplex K :=
  ShortComplex.homMk
    (LocalCoefficientSystem.twistedChainComplexCoefficientMap
      ((LocalCoefficientSystem.pullback P.map.hom).map f))
    (LocalCoefficientSystem.twistedChainComplexCoefficientMap f)
    (P.twistedChainComplexCoefficientMap f)
    (LocalCoefficientSystem.twistedChainComplexMap_naturality P.map f).symm
    (P.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap f).symm

@[simp]
lemma twistedChainComplexShortComplexCoefficientMap_τ₁
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K) :
    (P.twistedChainComplexShortComplexCoefficientMap f).τ₁ =
      LocalCoefficientSystem.twistedChainComplexCoefficientMap
        ((LocalCoefficientSystem.pullback P.map.hom).map f) :=
  (rfl)

@[simp]
lemma twistedChainComplexShortComplexCoefficientMap_τ₂
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K) :
    (P.twistedChainComplexShortComplexCoefficientMap f).τ₂ =
      LocalCoefficientSystem.twistedChainComplexCoefficientMap f :=
  (rfl)

@[simp]
lemma twistedChainComplexShortComplexCoefficientMap_τ₃
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K) :
    (P.twistedChainComplexShortComplexCoefficientMap f).τ₃ =
      P.twistedChainComplexCoefficientMap f :=
  (rfl)

/-- The twisted chain sequence of a topological pair is short exact. -/
lemma shortExact_twistedChainComplexShortComplex :
    (P.twistedChainComplexShortComplex L).ShortExact where
  exact :=
    ShortComplex.exact_of_g_is_cokernel _ (P.isColimitCokernelCoforkTwistedChainComplex L)

section Homology

/-- The relative singular homology of a topological pair in degree `k`, with coefficients in a
local coefficient system on the ambient space. -/
abbrev twistedHomology (k : ℕ) : ModuleCat.{max v w} R := (P.twistedChainComplex L).homology k

/-- The map from the twisted homology of the ambient space of a pair to the relative twisted
homology of the pair. -/
abbrev twistedHomologyπ (k : ℕ) : L.twistedHomology k ⟶ P.twistedHomology L k :=
  HomologicalComplex.homologyMap (P.twistedChainComplexπ L) k

/-- A morphism of local coefficient systems induces a map on relative twisted homology. -/
abbrev twistedHomologyCoefficientMap
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K) (k : ℕ) :
    P.twistedHomology L k ⟶ P.twistedHomology K k :=
  HomologicalComplex.homologyMap (P.twistedChainComplexCoefficientMap f) k

/-- The identity coefficient morphism induces the identity on relative twisted homology. -/
@[simp]
lemma twistedHomologyCoefficientMap_id (k : ℕ) :
    P.twistedHomologyCoefficientMap (𝟙 L) k = 𝟙 (P.twistedHomology L k) := by
  rw [← HomologicalComplex.homologyMap_id]
  exact congrArg (fun φ ↦ HomologicalComplex.homologyMap φ k)
    (P.twistedChainComplexCoefficientMap_id L)

/-- Relative twisted homology maps respect composition of coefficient morphisms. -/
@[simp, reassoc]
lemma twistedHomologyCoefficientMap_comp
    {K J : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K) (g : K ⟶ J)
    (k : ℕ) :
    P.twistedHomologyCoefficientMap (f ≫ g) k =
      P.twistedHomologyCoefficientMap f k ≫ P.twistedHomologyCoefficientMap g k :=
  (congrArg (fun φ ↦ HomologicalComplex.homologyMap φ k)
      (P.twistedChainComplexCoefficientMap_comp f g)).trans
    (HomologicalComplex.homologyMap_comp _ _ _)

/-- An isomorphism of local coefficient systems induces isomorphisms on relative twisted
homology. -/
instance isIso_twistedHomologyCoefficientMap {K : LocalCoefficientSystem.{u, v, max v w} R P.fst}
    (f : L ⟶ K) [IsIso f] (k : ℕ) : IsIso (P.twistedHomologyCoefficientMap f k) :=
  ⟨P.twistedHomologyCoefficientMap (inv f) k, by
    rw [← twistedHomologyCoefficientMap_comp, IsIso.hom_inv_id, twistedHomologyCoefficientMap_id],
    by rw [← twistedHomologyCoefficientMap_comp, IsIso.inv_hom_id,
      twistedHomologyCoefficientMap_id]⟩

/-- The map from ambient twisted homology to relative twisted homology is an epimorphism in
degree zero. -/
instance : Epi (P.twistedHomologyπ L 0) :=
  HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ _ (by simp)

end Homology

end TopPair
