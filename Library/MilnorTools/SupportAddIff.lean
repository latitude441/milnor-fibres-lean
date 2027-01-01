/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BasicPair
public import Library.MilnorTools.TranslateIntoRelInt
public import Library.MilnorTools.SegmentRelIntFace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# An order function on the cells of each chart, from a polytope with the cluster fan as normal fan

HAND PROOF. The hypothesis `ORDERFN` gives a finite set `P` of points such that two vectors `x`, `y` have a common maximiser in `P` exactly if they are in one cone of the fan.
(1) Let `f(x)` be the maximum of finitely many linear forms. `f` is convex and `f(a x) = a f(x)` for `a ≥ 0` (`support_convex`, `support_smul`). `support_add_iff`: `f(x + y) = f(x) + f(y)` exactly if one form has its maximum at both `x` and `y`: a form with the maximum at `x + y` has values at most `f(x)` and `f(y)`, and their sum is `f(x) + f(y)`.
(2) On a chart let `D` be the injective linear map from the coordinates to the root space, and use the forms `(p, D ·)`, `p ∈ P`. So `f(x + y) = f(x) + f(y)` exactly if `D x` and `D y` are in one cone of the fan.
(3) A cell `S` of the chart corresponds to a face `T` stable under the reflection: `D` maps the points of `S` to the mean vectors of the labels of `T` (`cell_image`), and these are in the cone of `T` (`mean_in_cone`). So `f` is additive on `S` (`linear_sum`, by induction on the number of the points).
(4) Let `x`, `y`, `x + y` be interior points of cells `S`, `S'`, `S''` with `f(x + y) = f(x) + f(y)`. By (2) `D x` and `D y` are in the cone of one cluster `R`, so by `FRC_A` the faces `T`, `T'` of the two cells are in `R`. Then `D(x + y)` is an interior point of the cell of `T ∪ T'` (`union_face`). The face of a point is unique, so `T ∪ T' = T''`, and `S ⊆ S''` because `D` is injective.
(5) `order_on_chart`, `TORD.unitProof_TORD`: so `f` is an order function on the cells.

FIDELITY. This is a support file. It states no printed result of the paper. That the cluster fan is the normal fan of a polytope (Hohlweg, Lange and Thomas; Reading and Speyer) is the named hypothesis `ORDERFN`; `FRC_A` and `REA_C` are also hypotheses here, and the proof does not use `REA_C`.
-/

namespace THMT

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The closed cone of the vectors `λ_a`, `a ∈ T`. -/
def LCone (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ) :=
  {x | ∃ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 ≤ t a) ∧ x = ∑ a ∈ T, t a • lam Q a}

/-- **ORDERFN** (cited: C. Hohlweg, C. Lange, H. Thomas, Permutahedra and generalized associahedra, Theorem 3.4 (i), with N. Reading, D. Speyer, Cambrian fans, Theorem 9.1; a
named Prop, never an axiom): the fan of the `λ`-cones of the cluster faces is the normal fan of a polytope. In the form used: there is a finite set `P` of points (the
vertices) such that two vectors `x, y` have a common maximiser `p ∈ P` of `(p, ·)` iff they lie in one cone of the fan. -/
def ORDERFN : Prop :=
  ∀ Q : CoxFactor, ∃ P : Finset (Q.B →₀ ℝ), ∀ x y : Q.B →₀ ℝ,
    (∃ p ∈ P, ∀ p' ∈ P, bf Q p' x ≤ bf Q p x ∧ bf Q p' y ≤ bf Q p y) ↔ ∃ T ∈ gammaC Q.chi, x ∈ LCone Q T ∧ y ∈ LCone Q T

end THMT

namespace TORD

open F1 F16 F18 HXRF THMT

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- On every chart the cited order function gives an order function on the cells: `f(s) = max_(p ∈ P) (p, h⁻¹ Σ s_i r_i)`. -/
def ORD : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 h : Q.G) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)), IsChart Q F q g0 h r →
    ∀ Kc : Finset (Finset (Fin n → ℝ)), (∀ S, S ∈ Kc ↔ ∃ T, IsCell Q F q g0 h r S T) → ∃ f : (Fin n → ℝ) → ℝ, TKINK.IsOrderFn Kc f

def UNIT_TORD : Prop := ORDERFN → FRC.FRC_A → REA.REA_C → ORD

end TORD

namespace HXTORDAux

open F1 F16 F18 HXRF THMT

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Support

variable {E I : Type*} [AddCommGroup E] [Module ℝ E]

variable (P : Finset I) (hP : P.Nonempty) (L : I → E →ₗ[ℝ] ℝ)

private noncomputable def support (x : E) : ℝ :=
  P.sup' hP (fun i => L i x)

private theorem support_ge {p : I} (hp : p ∈ P) (x : E) :
    L p x ≤ support P hP L x :=
  Finset.le_sup' (fun i => L i x) hp

private theorem support_at (x : E) : ∃ p ∈ P, L p x = support P hP L x := by
  obtain ⟨p, hp, hm⟩ := P.exists_max_image (fun i => L i x) hP
  exact ⟨p, hp, le_antisymm (support_ge P hP L hp x) (Finset.sup'_le _ _ hm)⟩

private theorem support_convex : ConvexOn ℝ Set.univ (support P hP L) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  obtain ⟨p, hp, e⟩ := support_at P hP L (a • x + b • y)
  rw [← e, map_add, map_smul, map_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (support_ge P hP L hp x) ha)
    (mul_le_mul_of_nonneg_left (support_ge P hP L hp y) hb)

private theorem support_smul (a : ℝ) (ha : 0 ≤ a) (x : E) :
    support P hP L (a • x) = a * support P hP L x := by
  obtain ⟨p, hp, e⟩ := support_at P hP L (a • x)
  obtain ⟨q, hq, d⟩ := support_at P hP L x
  apply le_antisymm
  · rw [← e, map_smul]
    exact mul_le_mul_of_nonneg_left (support_ge P hP L hp x) ha
  · rw [← d]
    simpa only [map_smul, smul_eq_mul] using support_ge P hP L hq (a • x)

private theorem support_add_iff (x y : E) :
    support P hP L (x + y) = support P hP L x + support P hP L y ↔
      ∃ p ∈ P, ∀ q ∈ P, L q x ≤ L p x ∧ L q y ≤ L p y := by
  obtain ⟨p, hp, e⟩ := support_at P hP L (x+y)
  rw [map_add] at e
  constructor
  · intro h
    have ex := support_ge P hP L hp x
    have ey := support_ge P hP L hp y
    refine ⟨p, hp, fun q hq => ⟨?_, ?_⟩⟩
    · linarith [support_ge P hP L hq x]
    · linarith [support_ge P hP L hq y]
  · rintro ⟨q, hq, hm⟩
    obtain ⟨u, hu, eu⟩ := support_at P hP L x
    obtain ⟨v, hv, ev⟩ := support_at P hP L y
    have hxy := support_ge P hP L hq (x+y)
    rw [map_add] at hxy
    exact le_antisymm (e ▸ add_le_add (support_ge P hP L hp x) (support_ge P hP L hp y))
      (by linarith [(hm u hu).1, (hm v hv).2])

end Support

private noncomputable def chartMap (Q : CoxFactor) (h : Q.G) {n : ℕ}
    (r : Fin n → (Q.B →₀ ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  (grp Q h⁻¹).comp (Fintype.linearCombination ℝ r)

private theorem chartMap_apply (Q : CoxFactor) (h : Q.G) {n : ℕ}
    (r : Fin n → (Q.B →₀ ℝ)) (s : Fin n → ℝ) :
    chartMap Q h r s = grp Q h⁻¹ (comb Q r s) := by
  simp [chartMap, comb, Fintype.linearCombination_apply]

private theorem cone_zero (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) :
    0 ∈ LCone Q T :=
  ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩

private theorem cone_add {Q : CoxFactor} {T : Finset (Q.B →₀ ℝ)} {x y}
    (hx : x ∈ LCone Q T) (hy : y ∈ LCone Q T) : x+y ∈ LCone Q T := by
  obtain ⟨k, hk, rfl⟩ := hx
  obtain ⟨l, hl, rfl⟩ := hy
  exact ⟨fun a => k a + l a, fun a ha => add_nonneg (hk a ha) (hl a ha),
    by simp only [add_smul, Finset.sum_add_distrib]⟩

private theorem cone_smul {Q : CoxFactor} {T : Finset (Q.B →₀ ℝ)} {x} {a : ℝ}
    (ha : 0 ≤ a) (hx : x ∈ LCone Q T) : a • x ∈ LCone Q T := by
  obtain ⟨k, hk, rfl⟩ := hx
  exact ⟨fun b => a * k b, fun b hb => mul_nonneg ha (hk b hb),
    by simp only [Finset.smul_sum, smul_smul]⟩

private theorem cone_ray {Q : CoxFactor} {T : Finset (Q.B →₀ ℝ)} {a} (ha : a ∈ T) :
    lam Q a ∈ LCone Q T := by
  classical
  refine ⟨fun b => if b = a then 1 else 0, fun b _ => by by_cases h : b = a <;> simp [h], ?_⟩
  simp [ite_smul, ha]

private theorem mean_in_cone {Q : CoxFactor} {F : F16.Refl} {T : Finset (Q.B →₀ ℝ)}
    (hT : HXU06.IsOmFace Q F T) {a} (ha : a ∈ T) : Mv Q F a ∈ LCone Q T := by
  have same : HXU06.cK Q F = cK Q F := by cases F <;> rfl
  have hb : cKb Q F a ∈ T := by
    rw [← hT.2.2]
    rw [same]
    exact Finset.mem_image_of_mem (grp Q (cK Q F)) ha
  exact cone_smul (by norm_num : 0 ≤ (1 / 2 : ℝ)) (cone_add (cone_ray ha) (cone_ray hb))

private theorem chart_injective {Q : CoxFactor} (h : Q.G) {n : ℕ}
    {r : Fin n → (Q.B →₀ ℝ)} (hr : LinearIndependent ℝ r) :
    Function.Injective (chartMap Q h r) := by
  intro s t he
  have e := congrArg (grp Q h) he
  simp only [chartMap_apply, grp_inv_apply] at e
  exact funext (Fintype.linearIndependent_iffₛ.mp hr s t e)

private theorem cell_image {Q : CoxFactor} {F : F16.Refl} {q} {g0 h : Q.G} {n : ℕ}
    {r : Fin n → (Q.B →₀ ℝ)} {S T} (hc : IsCell Q F q g0 h r S T) :
    (chartMap Q h r) '' (S : Set _) = Mv Q F '' (T : Set _) := by
  have back {s a} (e : comb Q r s = grp Q h (Mv Q F a)) :
      chartMap Q h r s = Mv Q F a := by
    rw [chartMap_apply, e]
    simpa only [inv_inv] using grp_inv_apply Q h⁻¹ (Mv Q F a)
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨a, ha, e⟩ := hc.2.2 ▸ (show comb Q r s ∈ comb Q r '' (S : Set _) from ⟨s, hs, rfl⟩)
    exact ⟨a, ha, (back e.symm).symm⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨s, hs, e⟩ := hc.2.2.symm ▸ (show grp Q h (Mv Q F a) ∈
      (fun b => grp Q h (Mv Q F b)) '' (T : Set _) from ⟨a, ha, rfl⟩)
    exact ⟨s, hs, back e⟩

private theorem lift_positive {E V A : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V] (D : E →ₗ[ℝ] V) (hd : Function.Injective D)
    (v : A → V) (S : Finset E) (T : Finset A) (he : D '' (S : Set E) = v '' (T : Set A))
    {x : E} (hx : x ∈ BASEPT.RelInt S) :
    ∃ l : A → ℝ, (∀ a ∈ T, 0 < l a) ∧ D x = ∑ a ∈ T, l a • v a := by
  classical
  obtain ⟨k, hk, rfl⟩ := hx
  let g (a : A) := Function.invFun D (v a)
  have coord (a) (ha : a ∈ T) : g a ∈ S ∧ D (g a) = v a := by
    obtain ⟨s, hs, eq⟩ := he.symm ▸ (show v a ∈ v '' (T : Set A) from ⟨a, ha, rfl⟩)
    have hg : g a = s := by
      change Function.invFun D (v a) = s
      rw [← eq, Function.leftInverse_invFun hd s]
    exact ⟨hg ▸ hs, hg ▸ eq⟩
  let fiber (e : E) := T.filter (fun a => g a = e)
  have cardpos (e) (heS : e ∈ S) : 0 < ((fiber e).card : ℝ) := by
    obtain ⟨a, ha, eq⟩ := he ▸ (show D e ∈ D '' (S : Set E) from ⟨e, heS, rfl⟩)
    have ha' : a ∈ fiber e := Finset.mem_filter.mpr ⟨ha, hd ((coord a ha).2.trans eq)⟩
    exact_mod_cast Finset.card_pos.mpr ⟨a, ha'⟩
  let w (e : E) := k e / ((fiber e).card : ℝ)
  refine ⟨fun a => w (g a), fun a ha => div_pos (hk _ (coord a ha).1) (cardpos _ (coord a ha).1), ?_⟩
  rw [map_sum]
  calc
    ∑ e ∈ S, D (k e • e) = ∑ e ∈ S, ∑ _a ∈ fiber e, w e • D e := by
      refine Finset.sum_congr rfl fun e heS => ?_
      rw [map_smul, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      dsimp [w]
      field_simp [ne_of_gt (cardpos e heS)]
    _ = ∑ a ∈ T, w (g a) • D (g a) :=
      Finset.sum_fiberwise_of_maps_to' (fun a ha => (coord a ha).1) (fun e => w e • D e)
    _ = ∑ a ∈ T, w (g a) • v a :=
      Finset.sum_congr rfl fun a ha => by rw [(coord a ha).2]

private theorem point_face (hfr : FRC.FRC_A) {Q : CoxFactor} {F : F16.Refl} {q} {g0 h : Q.G}
    {n : ℕ} {r : Fin n → (Q.B →₀ ℝ)} (hr : LinearIndependent ℝ r) {S T}
    (hc : IsCell Q F q g0 h r S T) {x} (hx : x ∈ BASEPT.RelInt S) :
    chartMap Q h r x ∈ FRC.C0v Q F ∧ FRC.Cell Q F T (chartMap Q h r x) := by
  obtain ⟨l, hl, e⟩ := lift_positive _ (chart_injective h hr) _ S T (cell_image hc) hx
  rw [e]
  exact (hfr Q F).2 T hc.1.2.1 l hl

private theorem padded_sum {A V : Type*} [DecidableEq A] [AddCommGroup V] [Module ℝ V] {S U : Finset A}
    (hs : S ⊆ U) (k : A → ℝ) (v : A → V) :
    ∑ a ∈ U, (if a ∈ S then k a else 0) • v a = ∑ a ∈ S, k a • v a := by
  rw [← Finset.sum_subset hs (fun a _ ha => by simp [ha] :
    ∀ a ∈ U, a ∉ S → (if a ∈ S then k a else 0) • v a = 0)]
  exact Finset.sum_congr rfl fun a ha => by simp [ha]

private theorem union_face {Q : CoxFactor} {F : F16.Refl} {T U R : Finset (Q.B →₀ ℝ)}
    {x y : Q.B →₀ ℝ} (hx : FRC.Cell Q F T x) (hy : FRC.Cell Q F U y)
    (hr : R ∈ gammaC Q.chi) (ht : T ⊆ R) (hu : U ⊆ R) : FRC.Cell Q F (T ∪ U) (x+y) := by
  classical
  obtain ⟨ot, k, hk, rfl⟩ := hx
  obtain ⟨ou, l, hl, rfl⟩ := hy
  refine ⟨⟨(gammaC_isComplex Q.cs Q.chi).2 R hr _ (Finset.union_subset ht hu), ?_, ?_⟩, ?_⟩
  · intro a ha
    exact (Finset.mem_union.mp ha).elim (ot.2.1 a) (ou.2.1 a)
  · rw [Finset.image_union, ot.2.2, ou.2.2]
  refine ⟨fun a => (if a ∈ T then k a else 0) + (if a ∈ U then l a else 0), ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · simp only [ite_eq_left h]
      split <;> rename_i h' <;> first | exact add_pos (hk a h) (hl a h') | simpa using hk a h
    · simp only [ite_eq_left h]
      split <;> rename_i h' <;> first | exact add_pos (hk a h') (hl a h) | simpa using hl a h
  · simp only [add_smul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·)
      (padded_sum (S := T) (U := T ∪ U) Finset.subset_union_left k (lam Q)).symm
      (padded_sum (S := U) (U := T ∪ U) Finset.subset_union_right l (lam Q)).symm

private theorem linear_sum {E I : Type*} [AddCommGroup E] [Module ℝ E]
    {Q : CoxFactor} {T : Finset (Q.B →₀ ℝ)} (D : E →ₗ[ℝ] (Q.B →₀ ℝ))
    (P : Finset I) (hP : P.Nonempty) (L : I → E →ₗ[ℝ] ℝ)
    (additive : ∀ x y, D x ∈ LCone Q T → D y ∈ LCone Q T →
      support P hP L (x+y) = support P hP L x + support P hP L y)
    (S : Finset E) (k : E → ℝ) (hk : ∀ e ∈ S, 0 ≤ k e) (he : ∀ e ∈ S, D e ∈ LCone Q T) :
    D (∑ e ∈ S, k e • e) ∈ LCone Q T ∧
      support P hP L (∑ e ∈ S, k e • e) = ∑ e ∈ S, k e * support P hP L e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨p, _, eq⟩ := support_at P hP L (0 : E)
    simpa using And.intro (cone_zero Q T) (show support P hP L 0 = 0 by rw [← eq, map_zero])
  | @insert e S hn ih =>
    have hk' (i) (hi : i ∈ S) := hk i (Finset.mem_insert_of_mem hi)
    have he' (i) (hi : i ∈ S) := he i (Finset.mem_insert_of_mem hi)
    obtain ⟨hc, eq⟩ := ih hk' he'
    have hke := hk e (Finset.mem_insert_self ..)
    have hde : D (k e • e) ∈ LCone Q T := by
      rw [map_smul]
      exact cone_smul hke (he e (Finset.mem_insert_self ..))
    rw [Finset.sum_insert hn, Finset.sum_insert hn, map_add, additive _ _ hde hc,
      support_smul P hP L _ hke, eq]
    exact ⟨cone_add hde hc, rfl⟩

private theorem order_on_chart : TORD.UNIT_TORD := by
  classical
  intro order faces _ Q F q g0 h n r chart Kc cells
  obtain ⟨P, fan⟩ := order Q
  obtain ⟨p0, hp0, _⟩ := (fan 0 0).2
    ⟨∅, (gammaC_isComplex Q.cs Q.chi).1, cone_zero Q ∅, cone_zero Q ∅⟩
  have hP : P.Nonempty := ⟨p0, hp0⟩
  let D := chartMap Q h r
  let L (p : Q.B →₀ ℝ) := (F16.CoxeterMatrix.geometricForm Q.M p).comp D
  let f := support P hP L
  have iff_cone (x y : Fin n → ℝ) :
      f (x+y) = f x + f y ↔ ∃ R ∈ gammaC Q.chi, D x ∈ LCone Q R ∧ D y ∈ LCone Q R :=
    (support_add_iff P hP L x y).trans (fan (D x) (D y))
  refine ⟨f, support_convex P hP L, ?_, ?_⟩
  · intro S hs k hk
    obtain ⟨T, hc⟩ := (cells S).1 hs
    apply (linear_sum D P hP L (T := T) (fun x y hx hy =>
      (iff_cone x y).2 ⟨T, hc.1.2.1.1, hx, hy⟩) S k hk ?_).2
    intro e he
    obtain ⟨a, ha, eq⟩ := (cell_image hc) ▸ (show D e ∈ D '' (S : Set _) from ⟨e, he, rfl⟩)
    rw [← eq]
    exact mean_in_cone hc.1.2.1 ha
  · intro S hs S' hs' S'' hs'' x hx y hy hxy hadd
    obtain ⟨T, hc⟩ := (cells S).1 hs
    obtain ⟨T', hc'⟩ := (cells S').1 hs'
    obtain ⟨T'', hc''⟩ := (cells S'').1 hs''
    have hr := chart.2.2.2.1
    obtain ⟨cx, tx⟩ := point_face faces hr hc hx
    obtain ⟨cy, ty⟩ := point_face faces hr hc' hy
    obtain ⟨cz, tz⟩ := point_face faces hr hc'' hxy
    obtain ⟨R, hR, xr, yr⟩ := (iff_cone x y).1 hadd
    have ht := ((faces Q F).1 _ cx).2 T tx |>.2 R hR xr
    have ht' := ((faces Q F).1 _ cy).2 T' ty |>.2 R hR yr
    have both : FRC.Cell Q F (T ∪ T') (D (x+y)) := by
      rw [map_add]
      exact union_face tx ty hR ht ht'
    have eq := ((faces Q F).1 _ cz).1.unique both tz
    intro s hsS
    obtain ⟨a, ha, ea⟩ := (cell_image hc) ▸ (show D s ∈ D '' (S : Set _) from ⟨s, hsS, rfl⟩)
    have ha' : a ∈ T'' := eq ▸ Finset.mem_union_left T' ha
    have im : D s ∈ Mv Q F '' (T'' : Set _) := ⟨a, ha', ea⟩
    rw [← cell_image hc''] at im
    obtain ⟨s', hs', es⟩ := im
    exact chart_injective h hr es ▸ hs'

end HXTORDAux

theorem TORD.unitProof_TORD : TORD.UNIT_TORD := by
  exact HXTORDAux.order_on_chart
