/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThirdParty.Extra.AlgebraicTopology.SingularHomology.WedgeSum
public import Library.ThirdParty.AlgebraicTopology.Cohomology.UniversalCoefficientParts.Field
public import Library.ThirdParty.AlgebraicTopology.Singular.Sphere
public import Library.ThirdParty.AlgebraicTopology.Cohomology.HomotopyInvariance

/-! Changed copy of a file of github.com/google-deepmind/formal-papers (PaperLib/AlgebraicTopology/Sphere/BouquetCohomology.lean). -/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Topology Metric Module

open scoped unitInterval

universe w v u

namespace ContinuousMap.HomotopyEquiv

section SingularCohomologyTransfer

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  (e : ContinuousMap.HomotopyEquiv X Y)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **Homotopy equivalence isomorphism on singular cohomology.** A homotopy equivalence
`e : X ≃ₕ Y` induces a canonical isomorphism `H^q(Y; R, M) ≅ H^q(X; R, M)` in `ModuleCat k` in
every degree `q : ℕ`, with forward map `e^*` and inverse `(e⁻¹)^*`. -/
def singularCohomologyIsoBouquetCohomology (q : ℕ) :
    (TopCat.of Y).singularCohomology R k M q ≅ (TopCat.of X).singularCohomology R k M q where
  hom := TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom e.toFun) q
  inv := TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom e.invFun) q
  hom_inv_id := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_id]
    exact TopCat.Homotopy.congr_singularCohomologyMap e.right_inv.some R k M q
  inv_hom_id := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_id]
    exact TopCat.Homotopy.congr_singularCohomologyMap e.left_inv.some R k M q

/-- The forward morphism of `singularCohomologyIsoBouquetCohomology` is pullback along `e.toFun`. -/
@[simp, grind =]
theorem singularCohomologyIso_hom_bouquet_cohomology (q : ℕ) :
    (e.singularCohomologyIsoBouquetCohomology R k M q).hom =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom e.toFun) q :=
  (rfl)

/-- The inverse morphism of `singularCohomologyIsoBouquetCohomology` is pullback along
`e.invFun`. -/
@[simp, grind =]
theorem singularCohomologyIso_inv_bouquet_cohomology (q : ℕ) :
    (e.singularCohomologyIsoBouquetCohomology R k M q).inv =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom e.invFun) q :=
  (rfl)

/-- **Linear equivalence on singular cohomology induced by a homotopy equivalence.** A homotopy
equivalence `e : X ≃ₕ Y` induces a `k`-linear equivalence `H^q(Y; R, M) ≃ₗ[k] H^q(X; R, M)` in
every degree `q : ℕ`. -/
def singularCohomologyLinearEquiv (q : ℕ) :
    (TopCat.of Y).singularCohomology R k M q ≃ₗ[k] (TopCat.of X).singularCohomology R k M q :=
  (e.singularCohomologyIsoBouquetCohomology R k M q).toLinearEquiv

/-- Forward evaluation of `singularCohomologyLinearEquiv` is pullback along `e.toFun`. -/
@[simp, grind =]
theorem singularCohomologyLinearEquiv_apply (q : ℕ)
    (α : (TopCat.of Y).singularCohomology R k M q) :
    e.singularCohomologyLinearEquiv R k M q α =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom e.toFun) q α :=
  (rfl)

/-- Inverse evaluation of `singularCohomologyLinearEquiv` is pullback along `e.invFun`. -/
@[simp, grind =]
theorem singularCohomologyLinearEquiv_symm_apply (q : ℕ)
    (β : (TopCat.of X).singularCohomology R k M q) :
    (e.singularCohomologyLinearEquiv R k M q).symm β =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom e.invFun) q β :=
  (rfl)

end SingularCohomologyTransfer

end ContinuousMap.HomotopyEquiv

namespace TopCat

section GoodBasepoint

/-- The canonical basepoint `e_0 = (1, 0, …, 0)` on `TopCat.sphere.{w} d` (`d : ℕ`). -/
def sphereBasepoint (d : ℕ) : TopCat.sphere.{w} d :=
  ULift.up ⟨EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ), by simp⟩

/-- Explicit definition of `TopCat.sphereBasepoint`. -/
theorem sphereBasepoint_def (d : ℕ) :
    sphereBasepoint.{w} d =
      ULift.up ⟨EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ), by simp⟩ :=
  (rfl)

@[simp, grind =]
theorem sphereBasepoint_down_val (d : ℕ) :
    ((sphereBasepoint.{w} d).down : EuclideanSpace ℝ (Fin (d + 1))) =
      EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) :=
  (rfl)

/-- The singleton `{sphereBasepoint d}` is closed in `TopCat.sphere.{w} d`. -/
theorem isClosed_singleton_sphereBasepoint (d : ℕ) :
    IsClosed ({sphereBasepoint.{w} d} : Set (TopCat.sphere.{w} d)) := by
  have : T2Space (TopCat.sphere.{w} d) := TauCeti.t2Space_diskBoundary (d + 1)
  exact isClosed_singleton

/-- The punctured-antipode open neighborhood `S^d \ {-e_0}` of `TopCat.sphereBasepoint d` in
`TopCat.sphere.{w} d`. For `d = 0`, this set equals the clopen singleton `{sphereBasepoint 0}`. -/
def sphereBasepointNbhd (d : ℕ) : Set (TopCat.sphere.{w} d) :=
  {x | x ≠ ULift.up (-(sphereBasepoint.{w} d).down)}

/-- Membership criterion for `TopCat.sphereBasepointNbhd`. -/
@[simp, grind =]
theorem mem_sphereBasepointNbhd_iff {d : ℕ} {x : TopCat.sphere.{w} d} :
    x ∈ sphereBasepointNbhd.{w} d ↔ x ≠ ULift.up (-(sphereBasepoint.{w} d).down) :=
  Iff.rfl

/-- `TopCat.sphereBasepointNbhd d` is open in `TopCat.sphere.{w} d`. -/
theorem isOpen_sphereBasepointNbhd (d : ℕ) : IsOpen (sphereBasepointNbhd.{w} d) := by
  have : T2Space (TopCat.sphere.{w} d) := TauCeti.t2Space_diskBoundary (d + 1)
  exact isOpen_ne

/-- The basepoint `TopCat.sphereBasepoint d` belongs to `TopCat.sphereBasepointNbhd d`. -/
theorem sphereBasepoint_mem_sphereBasepointNbhd (d : ℕ) :
    sphereBasepoint.{w} d ∈ sphereBasepointNbhd.{w} d := by
  intro h
  exact ne_neg_of_mem_unit_sphere ℝ (sphereBasepoint.{w} d).down (congrArg ULift.down h)

private lemma smul_add_smul_ne_zero_of_ne_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x b : E} (hx : ‖x‖ = 1) (hb : ‖b‖ = 1) (hxb : x ≠ -b) (t : ℝ) :
    (1 - t) • x + t • b ≠ 0 := by
  intro h
  have h' : (1 - t) • x = (-t) • b := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h
  have habs : |1 - t| = |t| := by
    simpa [norm_smul, hx, hb, Real.norm_eq_abs] using congrArg norm h'
  have ht : t = 1 / 2 := by
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) habs
    simp only [sq_abs] at hsq; nlinarith
  have h2 := congrArg (fun v : E ↦ (2 : ℝ) • v) h'
  simp only [smul_smul, ht] at h2; norm_num at h2
  exact hxb h2

private lemma normalize_smul_add_smul_ne_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x b : E} (hx : ‖x‖ = 1) (hb : ‖b‖ = 1) (hxb : x ≠ -b) (t : I) :
    NormedSpace.normalize ((1 - (t : ℝ)) • x + (t : ℝ) • b) ≠ -b := by
  let v : E := (1 - (t : ℝ)) • x + (t : ℝ) • b
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 (smul_add_smul_ne_zero_of_ne_neg hx hb hxb (t : ℝ))
  intro hvb
  have hscale : ‖v‖ • (-b) = v := by rw [← hvb]; exact NormedSpace.norm_smul_normalize v
  have heq : (‖v‖ + (t : ℝ)) • (-b) = (1 - (t : ℝ)) • x := by
    rw [add_smul, hscale]; simp only [v, smul_neg]; abel
  have hleft : 0 < ‖v‖ + (t : ℝ) := add_pos_of_pos_of_nonneg hvpos t.2.1
  have hright : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
  have hcoeff : ‖v‖ + (t : ℝ) = 1 - (t : ℝ) := by
    simpa [norm_smul, norm_neg, hb, hx, Real.norm_eq_abs, abs_of_pos hleft, abs_of_nonneg hright]
      using congrArg norm heq
  have hinv := congrArg (fun y : E ↦ (1 - (t : ℝ))⁻¹ • y) (hcoeff ▸ heq)
  simp only [smul_smul, inv_mul_cancel₀ (hcoeff ▸ hleft).ne', one_smul] at hinv
  exact hxb hinv.symm

/-- **Good basepoint property for spheres.** For every `d : ℕ` (including `d = 0`), the
punctured-antipode open neighborhood `TopCat.sphereBasepointNbhd d` strong deformation retracts
onto `{sphereBasepoint d}` via radial projection of the straight-line homotopy in `ℝ^{d+1}`. -/
theorem nonempty_homotopyRel_sphereBasepointNbhd (d : ℕ) :
    Nonempty ((ContinuousMap.id (sphereBasepointNbhd.{w} d)).HomotopyRel
      (.const (sphereBasepointNbhd.{w} d)
        ⟨sphereBasepoint.{w} d, sphereBasepoint_mem_sphereBasepointNbhd.{w} d⟩)
      {⟨sphereBasepoint.{w} d, sphereBasepoint_mem_sphereBasepointNbhd.{w} d⟩}) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let b : Metric.sphere (0 : E) 1 := (sphereBasepoint.{w} d).down
  have hb : ‖(b : E)‖ = 1 := mem_sphere_zero_iff_norm.1 b.2
  let inc : sphereBasepointNbhd.{w} d → E := fun y ↦ (y.1.down : E)
  have hinc_cont : Continuous inc :=
    continuous_subtype_val.comp (continuous_uliftDown.comp continuous_subtype_val)
  have hne_neg : ∀ y : sphereBasepointNbhd.{w} d, inc y ≠ -(b : E) := fun y h ↦
    y.2 (ULift.ext (Subtype.ext h))
  let raw : I × sphereBasepointNbhd.{w} d → E :=
    fun z ↦ (1 - (z.1 : ℝ)) • inc z.2 + (z.1 : ℝ) • (b : E)
  have hseg : ∀ z, raw z ≠ 0 := fun ⟨t, y⟩ ↦
    smul_add_smul_ne_zero_of_ne_neg (mem_sphere_zero_iff_norm.1 y.1.down.2) hb (hne_neg y) (t : ℝ)
  have hraw_cont : Continuous raw :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hinc_cont.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  let G := TauCeti.normalizeToSphere raw hraw_cont hseg
  have hG_mem : ∀ z, (ULift.up (G z) : TopCat.sphere.{w} d) ∈ sphereBasepointNbhd.{w} d := by
    rintro ⟨t, y⟩ h
    have hval : (G (t, y) : E) = -(b : E) :=
      congrArg (fun s : TopCat.sphere.{w} d ↦ (s.down : E)) h
    rw [TauCeti.coe_normalizeToSphere_apply] at hval
    exact normalize_smul_add_smul_ne_neg (mem_sphere_zero_iff_norm.1 y.1.down.2) hb (hne_neg y) t
      hval
  refine ⟨{
    toFun := fun z ↦ ⟨ULift.up (G z), hG_mem z⟩
    continuous_toFun := (continuous_uliftUp.comp G.continuous).subtype_mk hG_mem
    map_zero_left := fun y ↦ by
      apply Subtype.ext ∘ ULift.ext ∘ Subtype.ext
      simp only [ContinuousMap.id_apply, G, TauCeti.coe_normalizeToSphere_apply, raw,
        Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.1 y.1.down.2)
    map_one_left := fun y ↦ by
      apply Subtype.ext ∘ ULift.ext ∘ Subtype.ext
      simp only [ContinuousMap.const_apply, G, TauCeti.coe_normalizeToSphere_apply, raw,
        Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one hb
    prop' := fun t y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst hy
      apply Subtype.ext ∘ ULift.ext ∘ Subtype.ext
      change (G (t, ⟨sphereBasepoint.{w} d,
        sphereBasepoint_mem_sphereBasepointNbhd.{w} d⟩) : E) = (b : E)
      rw [TauCeti.coe_normalizeToSphere_apply]
      change NormedSpace.normalize ((1 - (t : ℝ)) • (b : E) + (t : ℝ) • (b : E)) = (b : E)
      rw [← add_smul, sub_add_cancel, one_smul]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one hb }⟩

end GoodBasepoint

section SphereWedge

/-- The wedge sum `⋁_{i : J} S^{dim i}` of spheres `TopCat.sphere (dim i)` glued along
`TopCat.sphereBasepoint (dim i)`, as an object of `TopCat.{w}`. -/
@[expose]
def sphereWedge {J : Type w} (dim : J → ℕ) : TopCat.{w} :=
  TopCat.of (TauCeti.WedgeSum (fun i : J ↦ sphereBasepoint.{w} (dim i)))

instance nonempty_sphereWedge {J : Type w} (dim : J → ℕ) : Nonempty (sphereWedge dim) :=
  inferInstanceAs (Nonempty (TauCeti.WedgeSum (fun i : J ↦ sphereBasepoint.{w} (dim i))))

/-- The canonical `i`-th summand inclusion `TopCat.sphere (dim i) ⟶ TopCat.sphereWedge dim`. -/
def sphereWedgeIncl {J : Type w} (dim : J → ℕ) (i : J) :
    TopCat.sphere.{w} (dim i) ⟶ sphereWedge dim :=
  TopCat.ofHom (TauCeti.WedgeSum.incl (fun j : J ↦ sphereBasepoint.{w} (dim j)) i)

/-- Evaluating `TopCat.sphereWedgeIncl dim i` yields `TauCeti.WedgeSum.incl`. -/
@[simp, grind =]
theorem sphereWedgeIncl_apply {J : Type w} (dim : J → ℕ) (i : J)
    (x : TopCat.sphere.{w} (dim i)) :
    sphereWedgeIncl dim i x =
      TauCeti.WedgeSum.incl (fun j : J ↦ sphereBasepoint.{w} (dim j)) i x :=
  (rfl)

/-- **Reduced singular homology additivity for an arbitrary wedge of spheres.** In any abelian
category `C` with `[AB4OfSize.{w} C]`, `H̃_q(⋁_{i : J} S^{dim i}; R) ≅ ∐_i H̃_q(S^{dim i}; R)`. -/
def reducedSingularHomologySphereWedgeIso {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Abelian C] [AB4OfSize.{w} C] (R : C) {J : Type w} (dim : J → ℕ) (q : ℕ) :
    (TauCeti.reducedSingularHomologyFunctor R q).obj (sphereWedge dim) ≅
      ∐ fun i : J ↦ (TauCeti.reducedSingularHomologyFunctor R q).obj (TopCat.sphere.{w} (dim i)) :=
  TauCeti.WedgeSum.reducedSingularHomologyIso (fun i : J ↦ sphereBasepoint.{w} (dim i)) R
    (fun i ↦ isClosed_singleton_sphereBasepoint.{w} (dim i))
    (fun i ↦ sphereBasepointNbhd.{w} (dim i))
    (fun i ↦ isOpen_sphereBasepointNbhd.{w} (dim i))
    (fun i ↦ sphereBasepoint_mem_sphereBasepointNbhd.{w} (dim i))
    (fun i ↦ nonempty_homotopyRel_sphereBasepointNbhd.{w} (dim i)) q

/-- The inverse of `reducedSingularHomologySphereWedgeIso` is the coproduct morphism assembled from
`TopCat.sphereWedgeIncl`. -/
theorem reducedSingularHomologySphereWedgeIso_inv {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Abelian C] [AB4OfSize.{w} C] (R : C) {J : Type w} (dim : J → ℕ)
    (q : ℕ) :
    (reducedSingularHomologySphereWedgeIso R dim q).inv =
      Sigma.desc (fun i : J ↦
        (TauCeti.reducedSingularHomologyFunctor R q).map (sphereWedgeIncl dim i)) :=
  TauCeti.WedgeSum.reducedSingularHomologyIso_inv _ R _ _ _ _ _ q

section CommRingCoeff

variable {K : Type w} [CommRing K]

private def directSumSphereHomologyEquivFinsupp {J : Type w} (dim : J → ℕ) (q : ℕ) :
    DirectSum J (fun i : J ↦
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj
        (TopCat.sphere.{w} (dim i))) ≃ₗ[K]
      ({i : J // dim i = q} →₀ K) := by
  classical
  let eDim : ∀ i : J, dim i = q →
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj
        (TopCat.sphere.{w} (dim i)) ≃ₗ[K] K := fun i h ↦
    h ▸ (TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of K K) (dim i)).toLinearEquiv
  let toFunLin := DirectSum.toModule K J ({i : J // dim i = q} →₀ K) fun i ↦
    if h : dim i = q then (Finsupp.lsingle ⟨i, h⟩).comp (eDim i h).toLinearMap else 0
  let invFunLin := Finsupp.lsum K fun j : {i : J // dim i = q} ↦
    (DirectSum.lof K J
      (fun i ↦ (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj
        (TopCat.sphere.{w} (dim i))) j.1).comp (eDim j.1 j.2).symm.toLinearMap
  refine LinearEquiv.ofLinearMap toFunLin invFunLin ?_ ?_
  · apply Finsupp.lhom_ext'; intro j; apply LinearMap.ext; intro c
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toFunLin, invFunLin,
      Finsupp.lsum_apply, Finsupp.sum_single_index, map_zero, DirectSum.toModule_lof,
      dite_eq_left, j.2, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Finsupp.lsingle_apply]
  · apply DirectSum.linearMap_ext; intro i; apply LinearMap.ext; intro x
    by_cases h : dim i = q
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, toFunLin, invFunLin,
        DirectSum.toModule_lof, dite_eq_left, h, Finsupp.lsingle_apply, Finsupp.lsum_apply,
        Finsupp.sum_single_index, map_zero, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    · have hsub : Subsingleton
          ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj
            (TopCat.sphere.{w} (dim i))) :=
        ModuleCat.isZero_iff_subsingleton.1
          (TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of K K)
            (Ne.symm h))
      rw [hsub.elim x 0]; simp

/-- **Reduced singular homology of an arbitrary wedge of spheres over a commutative ring `K`**:
`H̃_q(⋁_{i : J} S^{dim i}; K) ≃ₗ[K] ({i : J // dim i = q} →₀ K)`. -/
def reducedSingularHomologySphereWedgeLinearEquiv {J : Type w} (dim : J → ℕ) (q : ℕ) :
    (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereWedge dim) ≃ₗ[K]
      ({i : J // dim i = q} →₀ K) := by
  classical
  have hAB4 : AB4OfSize.{w} (ModuleCat.{w} K) := TauCeti.moduleCat_ab4OfSize K
  exact ((reducedSingularHomologySphereWedgeIso (ModuleCat.of K K) dim q ≪≫
    ModuleCat.coprodIsoDirectSum _).toLinearEquiv).trans
    (directSumSphereHomologyEquivFinsupp (K := K) dim q)

instance finite_reducedSingularHomology_sphereWedge {J : Type w} [Finite J] (dim : J → ℕ)
    (q : ℕ) :
    Module.Finite K
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereWedge dim)) :=
  Module.Finite.equiv (reducedSingularHomologySphereWedgeLinearEquiv (K := K) dim q).symm

/-- For finite `J` and `[StrongRankCondition K]`, `dim_K H̃_q(⋁_i S^{dim i}; K) = #{i | dim i = q}`.
-/
theorem finrank_reducedSingularHomology_sphereWedge [StrongRankCondition K] {J : Type w}
    [Fintype J] (dim : J → ℕ) (q : ℕ) :
    Module.finrank K
        ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereWedge dim)) =
      (Finset.univ.filter fun i : J ↦ dim i = q).card := by
  classical
  rw [(reducedSingularHomologySphereWedgeLinearEquiv (K := K) dim q).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_subtype]

/-- If no summand of `⋁_{i : J} S^{dim i}` has dimension `q`, then `H̃_q(⋁_i S^{dim i}; K) = 0`. -/
theorem isZero_reducedSingularHomology_sphereWedge_of_forall_ne {J : Type w} {dim : J → ℕ} {q : ℕ}
    (hq : ∀ i : J, dim i ≠ q) :
    IsZero
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereWedge dim)) := by
  have : IsEmpty {i : J // dim i = q} := ⟨fun ⟨i, hi⟩ ↦ hq i hi⟩
  have : Subsingleton
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereWedge dim)) :=
    (reducedSingularHomologySphereWedgeLinearEquiv (K := K) dim q).toEquiv.subsingleton_congr.2
      inferInstance
  exact ModuleCat.isZero_of_subsingleton _

end CommRingCoeff

section FieldCoeff

variable {K : Type w} [Field K]

/-- For finite `J`, `H_q(⋁_{i : J} S^{dim i}; K)` is finite-dimensional over any field `K`. -/
instance finite_singularHomology_sphereWedge {J : Type w} [Finite J] (dim : J → ℕ) (q : ℕ) :
    Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{w} K) q).obj (ModuleCat.of K K)).obj
        (sphereWedge dim)) :=
  ModuleCat.finite_singularHomology_of_finite_reducedSingularHomology (ModuleCat.of K K) q

/-- For finite `J`, `H^q(⋁_{i : J} S^{dim i}; K)` is finite-dimensional over any field `K`. -/
instance finite_singularCohomology_sphereWedge {J : Type w} [Finite J] (dim : J → ℕ) (q : ℕ) :
    Module.Finite K
      ((sphereWedge dim).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) :=
  ((sphereWedge dim).finite_singularCohomology_iff (k := K) q).2 inferInstance

end FieldCoeff

end SphereWedge

section SphereBouquet

/-- The bouquet `⋁_{i : Fin m} S^d` of `m` copies of the `d`-sphere glued at their canonical
basepoints, as an object of `TopCat.{0}`. For `m = 0`, this is a one-point space. -/
def sphereBouquet (m d : ℕ) : TopCat.{0} := sphereWedge.{0} (fun _ : Fin m ↦ d)

/-- Explicit definition of `TopCat.sphereBouquet`. -/
theorem sphereBouquet_def (m d : ℕ) : sphereBouquet m d = sphereWedge.{0} (fun _ : Fin m ↦ d) :=
  (rfl)

instance nonempty_sphereBouquet (m d : ℕ) : Nonempty (sphereBouquet m d) :=
  nonempty_sphereWedge (fun _ : Fin m ↦ d)

section Homology

variable (K : Type) [Field K]

/-- Reduced singular homology of `TopCat.sphereBouquet m d` is finite-dimensional over `K`. -/
instance finite_reducedSingularHomology_sphereBouquet (m d q : ℕ) :
    Module.Finite K
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereBouquet m d)) :=
  finite_reducedSingularHomology_sphereWedge (K := K) (fun _ : Fin m ↦ d) q

/-- `dim_K H̃_q(⋁_{i : Fin m} S^d; K) = m` when `q = d` and `0` otherwise (all `m, d, q : ℕ`). -/
@[simp]
theorem finrank_reducedSingularHomology_sphereBouquet (m d q : ℕ) :
    Module.finrank K
        ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereBouquet m d)) =
      if q = d then m else 0 := by
  rw [sphereBouquet_def, finrank_reducedSingularHomology_sphereWedge]
  by_cases h : q = d
  · subst h; simp
  · simp [h, Ne.symm h]

end Homology

section Cohomology

variable (K : Type) [Field K]

/-- Ordinary singular cohomology of `TopCat.sphereBouquet m d` is finite-dimensional over `K`. -/
instance finite_singularCohomology_sphereBouquet (m d q : ℕ) :
    Module.Finite K
      ((sphereBouquet m d).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) :=
  finite_singularCohomology_sphereWedge (K := K) (fun _ : Fin m ↦ d) q

end Cohomology

end SphereBouquet

section CircleWedgeSphereBouquet

def circleWedgeSphereBouquetDim (m d : ℕ) : Unit ⊕ Fin m → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ d)

@[simp, grind =]
theorem circleWedgeSphereBouquetDim_inl (m d : ℕ) (u : Unit) :
    circleWedgeSphereBouquetDim m d (Sum.inl u) = 1 := (rfl)

@[simp, grind =]
theorem circleWedgeSphereBouquetDim_inr (m d : ℕ) (i : Fin m) :
    circleWedgeSphereBouquetDim m d (Sum.inr i) = d := (rfl)

def circleWedgeSphereBouquet (m d : ℕ) : TopCat.{0} :=
  sphereWedge.{0} (circleWedgeSphereBouquetDim m d)

instance nonempty_circleWedgeSphereBouquet (m d : ℕ) :
    Nonempty (circleWedgeSphereBouquet m d) :=
  nonempty_sphereWedge (circleWedgeSphereBouquetDim m d)

section Cohomology

variable (K : Type) [Field K]

/-- Ordinary singular cohomology of `S^1 ∨ ⋁_{i : Fin m} S^d` is finite-dimensional over `K`. -/
instance finite_singularCohomology_circleWedgeSphereBouquet (m d q : ℕ) :
    Module.Finite K
      ((circleWedgeSphereBouquet m d).singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) q) :=
  finite_singularCohomology_sphereWedge (K := K) (circleWedgeSphereBouquetDim m d) q

end Cohomology

end CircleWedgeSphereBouquet

end TopCat
