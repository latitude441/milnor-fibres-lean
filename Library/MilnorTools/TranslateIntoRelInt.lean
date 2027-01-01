/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.FaceOfCone

@[expose] public section

/-!
# An order function gives a functional with a kink at each wall

HAND PROOF. (1) `linear_on_facet`: the rays of a simplicial cone `F` of full dimension are a basis. So a function `f` that is linear on the cone agrees there with one linear form `m_F`. (2) `convex_Xset`: the set `X` is an intersection of half spaces, so it is convex.
(3) `translate_into_relInt`: write `y = Σ c_e e` over the rays `e` of a cone and put `z = Σ (|c_e| + 1) e`. Then `z` and `y + z` are in the interior of the cone. (4) Take `g_F = -m_F`. The convexity of the order function gives that `-f` is concave on `X`.
Let `m_F = m_F'` for two maximal cones. Take `y` in the interior of the one cone, and `z` in the interior of the other cone with `y + z` in this interior also. Then `f` is additive on `y` and `z`, and the strict inequality of an order function puts the one cone in the other. By symmetry `F = F'`. So different maximal cones have different forms.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace TKINK

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `f` is an ORDER FUNCTION on the cells `K`: convex, linear on the closed cone of every cell, and strict: if `x` is in the relative interior of `S`, `x'` in that of
`S'`, `x + x'` in that of `T`, and `f (x + x') = f x + f x'`, then `S ⊆ T`. -/
def IsOrderFn (K : Finset (Finset E)) (f : E → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧
    (∀ S ∈ K, ∀ k : E → ℝ, (∀ e ∈ S, 0 ≤ k e) → f (∑ e ∈ S, k e • e) = ∑ e ∈ S, k e * f e) ∧
    ∀ S ∈ K, ∀ S' ∈ K, ∀ T ∈ K, ∀ x ∈ BASEPT.RelInt S, ∀ x' ∈ BASEPT.RelInt S', x + x' ∈ BASEPT.RelInt T →
      f (x + x') = f x + f x' → S ⊆ T

def UNIT_TKINK.{u} : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (K : Finset (Finset E)) (Ws Ds Ls : Finset (E →ₗ[ℝ] ℝ)) (f : E → ℝ),
    BASEPT.Setting K Ws Ds Ls → IsOrderFn K f → ∃ gF : Finset E → (E →ₗ[ℝ] ℝ), BASEPT.IsKinked K Ws Ls (fun y => -f y) gF

end TKINK

namespace HXTKINKAux

open BASEPT

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem convex_Xset (Ws Ls : Finset (E →ₗ[ℝ] ℝ)) : Convex ℝ (Xset Ws Ls) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro w hw
    exact (convex_halfSpace_ge w.isLinear 0) (hx.1 w hw) (hy.1 w hw) ha hb hab
  · intro l hl
    exact (convex_halfSpace_gt l.isLinear 0) (hx.2 l hl) (hy.2 l hl) ha hb hab

theorem relInt_subset_cone (S : Finset E) : RelInt S ⊆ Cone S := by
  rintro y ⟨k, hk, hy⟩
  exact ⟨k, fun e he => (hk e he).le, hy⟩

variable [FiniteDimensional ℝ E]
  {K : Finset (Finset E)} {Ws Ls : Finset (E →ₗ[ℝ] ℝ)} {f : E → ℝ}

theorem linear_on_facet {F : Finset E} (hK : IsConeComplex K)
    (hf : TKINK.IsOrderFn K f) (hF : FacetX K Ws Ls F) :
    ∃ m : E →ₗ[ℝ] ℝ, ∀ y ∈ Cone F, f y = m y := by
  classical
  have hi := hK.2.1 F hF.1.1
  have hn : Fintype.card F = Module.finrank ℝ E := by simpa using hF.2
  let b := basisOfLinearIndependentOfCardEqFinrank' (fun i : F => (i : E)) hi hn
  have hb (i : F) : b i = (i : E) :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (fun j : F => (j : E)) hi hn) i
  let m := b.constr ℝ (fun i : F => f i.val)
  have hm (e : E) (he : e ∈ F) : m e = f e := by
    calc
      m e = m (b ⟨e, he⟩) := congrArg m (hb ⟨e, he⟩).symm
      _ = f e := b.constr_basis ℝ (fun i : F => f i.val) ⟨e, he⟩
  refine ⟨m, ?_⟩
  rintro y ⟨k, hk, rfl⟩
  rw [hf.2.1 F hF.1.1 k hk, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun e he => by rw [hm e he]

/-- In a full-dimensional cone, any vector translates some interior point to
another interior point. Shift each coefficient far enough to make both positive. -/
theorem translate_into_relInt {F : Finset E} (hK : IsConeComplex K)
    (hF : FacetX K Ws Ls F) (y : E) : ∃ z ∈ RelInt F, y + z ∈ RelInt F := by
  classical
  have hi := hK.2.1 F hF.1.1
  have hn : Fintype.card F = Module.finrank ℝ E := by simpa using hF.2
  have hspan : Submodule.span ℝ (F : Set E) = ⊤ := by
    rw [← Subtype.range_val (s := (F : Set E))]
    exact hi.span_eq_top_of_card_eq_finrank' hn
  have hy : y ∈ Submodule.span ℝ (F : Set E) := by rw [hspan]; trivial
  obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hy
  let k (e : E) := |c e| + 1
  refine ⟨∑ e ∈ F, k e • e, ⟨k, fun e _ => by dsimp [k]; positivity, rfl⟩, ?_⟩
  refine ⟨fun e => c e + k e, fun e _ => ?_, ?_⟩
  · dsimp [k]
    linarith [neg_abs_le (c e)]
  · rw [← hc]
    simp only [add_smul, Finset.sum_add_distrib]

end HXTKINKAux

theorem TKINK.unitProof_TKINK : TKINK.UNIT_TKINK := by
  classical
  intro E _ _ _ K Ws Ds Ls f h hf
  have forms (F : Finset E) : ∃ m : E →ₗ[ℝ] ℝ, BASEPT.FacetX K Ws Ls F →
      ∀ y ∈ BASEPT.Cone F, f y = m y := by
    by_cases hF : BASEPT.FacetX K Ws Ls F
    · obtain ⟨m, hm⟩ := HXTKINKAux.linear_on_facet h.1 hf hF
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => (hF h').elim⟩
  choose m hm using forms
  refine ⟨fun F => -m F, (hf.1.subset (Set.subset_univ _) (HXTKINKAux.convex_Xset Ws Ls)).neg, ?_, ?_⟩
  · intro F hF y _ hy
    exact congrArg Neg.neg (hm F hF y hy)
  · intro F F' hF hF' hne _ _ heq
    have he : m F = m F' := neg_inj.mp heq
    let y := ∑ e ∈ F, (1 : ℝ) • e
    have hy : y ∈ BASEPT.RelInt F := ⟨fun _ => 1, fun _ _ => zero_lt_one, rfl⟩
    obtain ⟨z, hz, hyz⟩ := HXTKINKAux.translate_into_relInt h.1 hF' y
    have hadd : f (y + z) = f y + f z := by
      rw [hm F' hF' _ (HXTKINKAux.relInt_subset_cone F' hyz),
        hm F hF _ (HXTKINKAux.relInt_subset_cone F hy),
        hm F' hF' _ (HXTKINKAux.relInt_subset_cone F' hz), he, map_add]
    have hsub := hf.2.2 F hF.1.1 F' hF'.1.1 F' hF'.1.1 y hy z hz hyz hadd
    exact hne (Finset.eq_of_subset_of_card_le hsub (hF'.2.trans hF.2.symm).le)
