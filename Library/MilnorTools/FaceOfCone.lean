/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A moved base point for a complex of simplicial cones

HAND PROOF. Let the space be covered by the simplicial cones of a complete complex, with a concave function `g` that is linear on each cone and has a kink at
each wall. Let a chart have linearly independent walls, and let `p₀` be a point of it.

(1) `partZero`: there is a vector `v` with the value 1 on the descent walls and `-1` on the others, as the walls are independent. For small `t` the point `p₀ +
t v` has no wall value 0. A small further change moves it off the finitely many proper spans of cones. Call the result `p`.

(2) `partA`: let `z` be the sum of the rays of a face `S` that is not in a descent wall. For small `t > 0` the point `z - t p` stays in the given component. It
enters a cone `F` that contains `S` (`approach`). `F` has full dimension, because `p` is not in the span of a smaller cone. The coefficients of `p` at the rays
of `F` outside `S` are negative. `F` is unique because the relative interiors of the cones are disjoint.

(3) `partB`: none of the coordinates of `p` is 0. If the rays of `F` with positive coefficient of `p` are in `S`, then each descent wall that is positive at `p`
is positive at some ray in `S`.

(4) `partC`: as `g` is concave, `g ≤ g_F`, where `g_F` is the linear form of the cone `F` (`support_le`). Two different top cones have different linear forms:
else cross a wall of the first in the direction of the second; the linear form of the neighbour would be the same, against the kink (`distinct_forms`). The
values at `z - t p` give the strict inequality.

FIDELITY. Support file: it states no printed result of a paper.
-/

namespace BASEPT

open Finset

section Defs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The relative interior of the simplicial cone on `S`: the combinations of the vectors of `S` with positive coefficients (`{0}` for `S = ∅`). -/
def RelInt (S : Finset E) : Set E :=
  {y | ∃ k : E → ℝ, (∀ e ∈ S, 0 < k e) ∧ y = ∑ e ∈ S, k e • e}

/-- The closed simplicial cone on `S`. -/
def Cone (S : Finset E) : Set E :=
  {y | ∃ k : E → ℝ, (∀ e ∈ S, 0 ≤ k e) ∧ y = ∑ e ∈ S, k e • e}

/-- `X`: the points of the chart `{w ≥ 0 : w ∈ Ws}` with `l > 0` for every `l` in the finite list `Ls`. -/
def Xset (Ws Ls : Finset (E →ₗ[ℝ] ℝ)) : Set E :=
  {y | (∀ w ∈ Ws, 0 ≤ w y) ∧ ∀ l ∈ Ls, 0 < l y}

/-- `K` is a complex of simplicial cones: closed under subsets, every cell linearly independent, the relative interiors disjoint. -/
def IsConeComplex (K : Finset (Finset E)) : Prop :=
  (∀ S ∈ K, ∀ S' ⊆ S, S' ∈ K) ∧ (∀ S ∈ K, LinearIndependent ℝ (fun e : S => (e : E))) ∧
    ∀ S ∈ K, ∀ S' ∈ K, (RelInt S ∩ RelInt S').Nonempty → S = S'

/-- The setting: `K` is a complex of simplicial cones, the cells of `K` whose relative interior meets `X` lie in `X` and cover `X`, and the
descent walls `Ds` are some of the chart walls `Ws`. -/
def Setting (K : Finset (Finset E)) (Ws Ds Ls : Finset (E →ₗ[ℝ] ℝ)) : Prop :=
  IsConeComplex K ∧ Ds ⊆ Ws ∧
    (∀ S ∈ K, (RelInt S ∩ Xset Ws Ls).Nonempty → RelInt S ⊆ Xset Ws Ls) ∧
    ∀ y ∈ Xset Ws Ls, ∃ S ∈ K, y ∈ RelInt S

/-- `S` is a cell of `X`. -/
def CellX (K : Finset (Finset E)) (Ws Ls : Finset (E →ₗ[ℝ] ℝ)) (S : Finset E) : Prop :=
  S ∈ K ∧ RelInt S ⊆ Xset Ws Ls

/-- `F` is a facet of `X`: a cell of `X` of full dimension. -/
def FacetX (K : Finset (Finset E)) (Ws Ls : Finset (E →ₗ[ℝ] ℝ)) (F : Finset E) : Prop :=
  CellX K Ws Ls F ∧ F.card = Module.finrank ℝ E

/-- `S` lies inside a descent wall. -/
def InDescent (Ds : Finset (E →ₗ[ℝ] ℝ)) (S : Finset E) : Prop :=
  ∃ w ∈ Ds, ∀ e ∈ S, w e = 0

/-- `X` meets the wall `w = 0`. -/
def Meets (Ws Ls : Finset (E →ₗ[ℝ] ℝ)) (w : E →ₗ[ℝ] ℝ) : Prop :=
  ∃ y ∈ Xset Ws Ls, w y = 0

/-- `p` is an admissible moved base point: positive on every `l ∈ Ls`, on the positive side of every descent wall, on the negative side of every
other chart wall that `X` meets, and generic: in the span of no cell of `K` of less than full dimension. -/
def IsBase (K : Finset (Finset E)) (Ws Ds Ls : Finset (E →ₗ[ℝ] ℝ)) (p : E) : Prop :=
  (∀ l ∈ Ls, 0 < l p) ∧ (∀ w ∈ Ds, 0 < w p) ∧ (∀ w ∈ Ws, w ∉ Ds → Meets Ws Ls w → w p < 0) ∧
    ∀ S ∈ K, S.card < Module.finrank ℝ E → p ∉ Submodule.span ℝ (S : Set E)

/-- `p = Σ_(e ∈ F) k_e e` with `k_e < 0` for `e ∈ F - S`. -/
def NegOff (p : E) (F S : Finset E) : Prop :=
  ∃ k : E → ℝ, p = ∑ e ∈ F, k e • e ∧ ∀ e ∈ F, e ∉ S → k e < 0

/-- `e ∈ τ(F)`: `e ∈ F` and `p = Σ_(e ∈ F) k_e e` with `k_e > 0`. -/
def InTau (p : E) (F : Finset E) (e : E) : Prop :=
  e ∈ F ∧ ∃ k : E → ℝ, p = ∑ x ∈ F, k x • x ∧ 0 < k e

open Classical in
/-- `g` is concave on `X` and linear on every facet of `X` (`gF F` its linear form there), and two facets of `X` that share a wall lying in `X` have
different linear forms. -/
def IsKinked (K : Finset (Finset E)) (Ws Ls : Finset (E →ₗ[ℝ] ℝ)) (g : E → ℝ) (gF : Finset E → (E →ₗ[ℝ] ℝ)) : Prop :=
  ConcaveOn ℝ (Xset Ws Ls) g ∧
    (∀ F, FacetX K Ws Ls F → ∀ y ∈ Xset Ws Ls, y ∈ Cone F → g y = gF F y) ∧
    ∀ F F', FacetX K Ws Ls F → FacetX K Ws Ls F' → F ≠ F' → CellX K Ws Ls (F.filter (fun e => e ∈ F')) →
      (F.filter (fun e => e ∈ F')).card + 1 = Module.finrank ℝ E → gF F ≠ gF F'

end Defs

/-- (0) if the chart walls are linearly independent and `p0 ∈ X` lies on every chart wall that `X` meets, an admissible `p` exists. -/
def BASEPT_0.{u} : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (K : Finset (Finset E)) (Ws Ds Ls : Finset (E →ₗ[ℝ] ℝ)),
    Setting K Ws Ds Ls → LinearIndependent ℝ (fun w : Ws => (w : E →ₗ[ℝ] ℝ)) →
      ∀ p0 ∈ Xset Ws Ls, (∀ w ∈ Ws, Meets Ws Ls w → w p0 = 0) → ∃ p, IsBase K Ws Ds Ls p

/-- (a) for a cell `S` of `X` not inside a descent wall there is exactly one facet `F` of `X` with `S ⊆ F` and `k_e < 0` for `e ∈ F - S`. -/
def BASEPT_A.{u} : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (K : Finset (Finset E)) (Ws Ds Ls : Finset (E →ₗ[ℝ] ℝ)),
    Setting K Ws Ds Ls → ∀ p, IsBase K Ws Ds Ls p → ∀ S, CellX K Ws Ls S → ¬ InDescent Ds S →
      ∃! F, FacetX K Ws Ls F ∧ S ⊆ F ∧ NegOff p F S

/-- (b) for a facet `F` of `X` and `S ⊆ F`: `S` is a cell of `X` not inside a descent wall with `F_S = F` iff `τ(F) ⊆ S`. -/
def BASEPT_B.{u} : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (K : Finset (Finset E)) (Ws Ds Ls : Finset (E →ₗ[ℝ] ℝ)),
    Setting K Ws Ds Ls → ∀ p, IsBase K Ws Ds Ls p → ∀ F, FacetX K Ws Ls F → ∀ S ⊆ F,
      ((CellX K Ws Ls S ∧ ¬ InDescent Ds S ∧ NegOff p F S) ↔ ∀ e, InTau p F e → e ∈ S)

/-- (c) if `g` is concave on `X`, linear on the facets and kinked at the walls inside `X`, then `g_F(p)` is larger at `F = F_S` than at every other
facet of `X` that contains `S`. -/
def BASEPT_C.{u} : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (K : Finset (Finset E)) (Ws Ds Ls : Finset (E →ₗ[ℝ] ℝ)),
    Setting K Ws Ds Ls → ∀ p, IsBase K Ws Ds Ls p → ∀ g gF, IsKinked K Ws Ls g gF →
      ∀ S, CellX K Ws Ls S → ¬ InDescent Ds S → ∀ F, FacetX K Ws Ls F → S ⊆ F → NegOff p F S →
        ∀ F', FacetX K Ws Ls F' → S ⊆ F' → F' ≠ F → gF F' p < gF F p

def UNIT_BASEPT.{u} : Prop :=
  BASEPT_0.{u} ∧ BASEPT_A.{u} ∧ BASEPT_B.{u} ∧ BASEPT_C.{u}

end BASEPT

namespace HXBASEPTAux

open BASEPT Finset Filter Classical

open scoped Topology

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

variable {K : Finset (Finset E)} {Ws Ds Ls : Finset (E →ₗ[ℝ] ℝ)}

variable {F S : Finset E} {x y v p : E}

abbrev small := 𝓝[>] (0 : ℝ)

private theorem posSmall : ∀ᶠ t : ℝ in small, 0 < t := self_mem_nhdsWithin

private theorem small_lt (a : ℝ) (h : 0 < a) : ∀ᶠ t : ℝ in small, t < a :=
  (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (gt_mem_nhds h)

private theorem line_pos {a : ℝ} (h : 0 < a) (b : ℝ) :
    ∀ᶠ t : ℝ in small, 0 < a + t * b := by
  have ht : Tendsto (fun t : ℝ => a + t * b) small (𝓝 (a + 0 * b)) :=
    tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.mul tendsto_const_nhds)
  exact ht.eventually (lt_mem_nhds (by simpa using h))

private theorem line_nonneg {a b : ℝ} (h : ∃ᶠ t : ℝ in small, 0 ≤ a + t * b) :
    0 ≤ a := by
  by_contra! hn
  obtain ⟨t, ht, ht'⟩ := (h.and_eventually (line_pos (neg_pos.mpr hn) (-b))).exists
  linarith

private theorem line_span (P : Submodule ℝ E) (h : ∃ᶠ t : ℝ in small, x + t • v ∈ P) :
    x ∈ P ∧ v ∈ P := by
  obtain ⟨a, ha, ha0⟩ := (h.and_eventually posSmall).exists
  obtain ⟨b, hb, hba⟩ := (h.and_eventually (small_lt a ha0)).exists
  have hd : (a - b) • v ∈ P := by
    convert P.sub_mem ha hb using 1 <;> module
  have hv : v ∈ P := (P.smul_mem_iff (sub_ne_zero.mpr (ne_of_gt hba))).mp hd
  exact ⟨by simpa using P.sub_mem ha (P.smul_mem a hv), hv⟩

abbrev Indep (F : Finset E) := LinearIndependent ℝ (fun e : F => (e : E))

abbrev Vspan (F : Finset E) := Submodule.span ℝ (F : Set E)

def synth (F : Finset E) := Fintype.linearCombination ℝ (fun e : F => (e : E))

def coord (F : Finset E) (e : E) : E →ₗ[ℝ] ℝ := by
  classical
  exact if h : e ∈ F then (LinearMap.proj (R := ℝ) (φ := fun _ : F => ℝ) ⟨e,h⟩).comp
    (synth F).leftInverse else 0

private theorem coord_sum (hi : Indep F) {e : E} (he : e ∈ F) (a : E → ℝ) :
    coord F e (∑ j ∈ F, a j • j) = a e := by
  classical
  have H := (synth F).leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr hi.fintypeLinearCombination_injective) (fun j : F => a j)
  have hs : synth F (fun j : F => a j) = ∑ j ∈ F, a j • j := by
    exact Finset.sum_coe_sort F (fun j => a j • j)
  rw [hs] at H
  simpa [coord, he] using congrFun H ⟨e,he⟩

private theorem sum_span (a : E → ℝ) : ∑ e ∈ F, a e • e ∈ Vspan F :=
  Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (Submodule.subset_span he)

private theorem expand (hi : Indep F) (hx : x ∈ Vspan F) :
    x = ∑ e ∈ F, coord F e x • e := by
  classical
  have hr : LinearMap.range (synth F) = Vspan F := by
    simp [synth, Fintype.range_linearCombination, Vspan]
  obtain ⟨a,rfl⟩ := (show x ∈ LinearMap.range (synth F) by rwa [hr])
  let c : E → ℝ := fun e => if h : e ∈ F then a ⟨e,h⟩ else 0
  have hs : synth F a = ∑ e ∈ F, c e • e := by
    rw [synth, Fintype.linearCombination_apply, ← Finset.sum_coe_sort F (fun j => c j • j)]
    apply Finset.sum_congr rfl
    intro e _
    simp [c]
  rw [hs]
  exact Finset.sum_congr rfl fun e he => by rw [coord_sum hi he]

private theorem full_span (hi : Indep F) (hd : F.card = Module.finrank ℝ E) :
    Vspan F = ⊤ := by
  simpa [Vspan] using hi.span_eq_top_of_card_eq_finrank' (by simpa using hd)

private theorem rel_span (hx : x ∈ RelInt F) : x ∈ Vspan F := by
  obtain ⟨k,_,rfl⟩ := hx
  exact sum_span k

private theorem rel_coord (hi : Indep F) (hx : x ∈ RelInt F) {e} (he : e ∈ F) :
    0 < coord F e x := by
  obtain ⟨k,hk,rfl⟩ := hx
  simpa only [coord_sum hi he] using hk e he

private theorem rel_cone (hx : x ∈ RelInt F) : x ∈ Cone F := by
  obtain ⟨k,hk,hy⟩ := hx
  exact ⟨k, fun e he => (hk e he).le, hy⟩

private theorem pad_sum (hs : S ⊆ F) (a : E → ℝ) :
    ∑ j ∈ S, a j • j = ∑ j ∈ F, (if j ∈ S then a j else 0) • j := by
  classical
  rw [← Finset.sum_subset hs (f := fun j => (if j ∈ S then a j else 0) • j)]
  · exact Finset.sum_congr rfl fun j hj => by simp [hj]
  · intro j _ hj
    simp [hj]

private theorem coord_face (hi : Indep F) (hs : S ⊆ F) (hx : x ∈ RelInt S)
    {e} (he : e ∈ F) : (if e ∈ S then 0 < coord F e x else coord F e x = 0) := by
  classical
  obtain ⟨a,ha,rfl⟩ := hx
  rw [pad_sum hs a, coord_sum hi he]
  split_ifs with h <;> simp_all

private theorem cone_mono (hs : S ⊆ F) (hx : x ∈ Cone S) : x ∈ Cone F := by
  classical
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨_, fun e he => by split_ifs with h; exact ha e h; exact le_rfl, pad_sum hs a⟩

private theorem center_rel (S : Finset E) : ∑ e ∈ S, e ∈ RelInt S :=
  ⟨fun _ => 1, fun _ _ => one_pos, by simp⟩

private theorem face_of_cone (hx : x ∈ Cone F) : ∃ T ⊆ F, x ∈ RelInt T := by
  classical
  obtain ⟨a,ha,rfl⟩ := hx
  let T := F.filter fun e => 0 < a e
  refine ⟨T, filter_subset _ _, a, fun e he => (mem_filter.mp he).2, ?_⟩
  symm
  apply Finset.sum_subset (filter_subset _ _)
  intro e he hn
  have hz : a e = 0 := le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨he,h⟩)) (ha e he)
  simp [hz]

private theorem persist (hi : Indep F) (hd : F.card = Module.finrank ℝ E)
    (hx : x ∈ RelInt F) (v : E) : ∀ᶠ t : ℝ in small, x + t • v ∈ RelInt F := by
  have h := (eventually_all_finset F).mpr fun e he => line_pos (rel_coord hi hx he) (coord F e v)
  filter_upwards [h] with t ht
  refine ⟨fun e => coord F e (x + t • v), ?_, expand hi (by simp [full_span hi hd])⟩
  simpa using ht

private theorem vertex_nonneg (w : E →ₗ[ℝ] ℝ) (h : ∀ y ∈ RelInt F, 0 ≤ w y)
    {e} (he : e ∈ F) : 0 ≤ w e := by
  classical
  let z := ∑ j ∈ F, j
  apply line_nonneg (b := w z)
  apply Filter.Eventually.frequently
  filter_upwards [posSmall] with t ht
  have hrel : e + t • z ∈ RelInt F := by
    refine ⟨fun j => (if j = e then 1 else 0) + t, fun j _ => by dsimp only; split_ifs <;> linarith, ?_⟩
    simp [add_smul, Finset.sum_add_distrib, ite_smul, Finset.smul_sum, z, he]
  simpa using h _ hrel

private theorem face_subset (hK : IsConeComplex K) (hS : S ∈ K) (hF : F ∈ K)
    (hx : x ∈ RelInt S) (hy : x ∈ Cone F) : S ⊆ F := by
  obtain ⟨T,ht,hx'⟩ := face_of_cone hy
  exact (hK.2.2 S hS T (hK.1 F hF T ht) ⟨x,hx,hx'⟩) ▸ ht

private theorem approach (h : Setting K Ws Ds Ls) (hx : x ∈ RelInt S) (hS : S ∈ K)
    (hy : ∀ᶠ t : ℝ in small, x + t • v ∈ Xset Ws Ls) :
    ∃ F, CellX K Ws Ls F ∧ S ⊆ F ∧ v ∈ Vspan F ∧
      ∃ᶠ t : ℝ in small, x + t • v ∈ RelInt F := by
  classical
  obtain ⟨F,hF,hfreq⟩ := (frequently_exists_finset K).mp
    ((hy.mono fun t ht => h.2.2.2 _ ht).frequently)
  obtain ⟨t,ht,ht'⟩ := (hfreq.and_eventually hy).exists
  have hi := h.1.2.1 F hF
  obtain ⟨hxs,hvs⟩ := line_span (Vspan F) (hfreq.mono fun t ht => rel_span ht)
  have hc : x ∈ Cone F := by
    refine ⟨fun e => coord F e x, fun e he => line_nonneg (b := coord F e v) ?_, expand hi hxs⟩
    exact hfreq.mono fun t ht => by simpa using (rel_coord hi ht he).le
  exact ⟨F,⟨hF,h.2.2.1 _ hF ⟨_,ht,ht'⟩⟩,face_subset h.1 hS hF hx hc,hvs,hfreq⟩

private theorem assign (hw : Indep Ws) (a : Ws → ℝ) :
    ∃ v : E, ∀ w : Ws, (w : E →ₗ[ℝ] ℝ) v = a w := by
  classical
  let L := (Fintype.linearCombination ℝ a).comp (synth Ws).leftInverse
  refine ⟨(Module.evalEquiv ℝ E).symm L, fun w => ?_⟩
  rw [Module.apply_evalEquiv_symm_apply]
  change Fintype.linearCombination ℝ a ((synth Ws).leftInverse w.val) = _
  have he : synth Ws (Pi.single w (1 : ℝ)) = w.val := by
    simp [synth]
  rw [← he, (synth Ws).leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hw.fintypeLinearCombination_injective)]
  simp

private def Signs (Ds Ls Dm : Finset (E →ₗ[ℝ] ℝ)) (q : E) :=
  (∀ w ∈ Ds, 0 < w q) ∧ (∀ w ∈ Ls, 0 < w q) ∧ ∀ w ∈ Dm, w q < 0

private theorem signs_move {Dm : Finset (E →ₗ[ℝ] ℝ)} (h : Signs Ds Ls Dm x) (v : E) :
    ∀ᶠ t : ℝ in small, Signs Ds Ls Dm (x + t • v) := by
  have move (A : Finset (E →ₗ[ℝ] ℝ)) (hA : ∀ w ∈ A, 0 < w x) :
      ∀ᶠ t : ℝ in small, ∀ w ∈ A, 0 < w (x + t • v) := by
    exact (eventually_all_finset A).mpr fun w hw => by simpa using line_pos (hA w hw) (w v)
  have negs : ∀ᶠ t : ℝ in small, ∀ w ∈ Dm, w (x + t • v) < 0 := by
    apply (eventually_all_finset Dm).mpr
    intro w hw
    filter_upwards [line_pos (neg_pos.mpr (h.2.2 w hw)) (-(w v))] with t ht
    simp only [map_add, map_smul, smul_eq_mul]
    linarith
  filter_upwards [move Ds h.1, move Ls h.2.1, negs] with t h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

private theorem partZero : BASEPT_0 := by
  classical
  intro E _ _ _ K Ws Ds Ls h hw p₀ hp₀ hon
  let M := Ws.filter fun w => w ∉ Ds ∧ Meets Ws Ls w
  obtain ⟨v,hv⟩ := assign hw (fun w => if w.val ∈ Ds then 1 else -1)
  have hd : ∀ᶠ t : ℝ in small, ∀ w ∈ Ds, 0 < w (p₀ + t • v) := by
    filter_upwards [posSmall] with t ht w hw
    have hw' := hv ⟨w,h.2.1 hw⟩
    simp [hw] at hw'
    simpa [hw'] using add_pos_of_nonneg_of_pos (hp₀.1 w (h.2.1 hw)) ht
  have hm : ∀ᶠ t : ℝ in small, ∀ w ∈ M, w (p₀ + t • v) < 0 := by
    filter_upwards [posSmall] with t ht w hw
    obtain ⟨hw,hn,hm⟩ := mem_filter.mp hw
    have hw' := hv ⟨w,hw⟩
    simp [hn] at hw'
    simp [hon w hw hm, hw', ht]
  have hl : ∀ᶠ t : ℝ in small, ∀ l ∈ Ls, 0 < l (p₀ + t • v) :=
    (eventually_all_finset Ls).mpr fun l hl => by simpa using line_pos (hp₀.2 l hl) (l v)
  obtain ⟨t,ht⟩ := (hd.and (hl.and hm)).exists
  let q := p₀ + t • v
  let bad := K.filter fun S => S.card < Module.finrank ℝ E
  obtain ⟨u,hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun S : bad => Vspan (S : Finset E)) (fun S =>
      (span_lt_top_of_card_lt_finrank (s := ((S : Finset E) : Set E))
        (by simpa using (mem_filter.mp S.property).2)).ne)
  have hg : ∀ᶠ t : ℝ in small, ∀ S : bad, q + t • u ∉ Vspan (S : Finset E) := by
    apply eventually_all.mpr
    intro S
    exact not_frequently.mp fun hf => hu S (line_span _ hf).2
  obtain ⟨b,hb,hb'⟩ := ((signs_move (show Signs Ds Ls M q from ht) u).and hg).exists
  exact ⟨_, hb.2.1, hb.1, fun w hw hn hm => hb.2.2 w (mem_filter.mpr ⟨hw,hn,hm⟩),
    fun S hS hd => hb' ⟨S,mem_filter.mpr ⟨hS,hd⟩⟩⟩

private theorem move_face (h : Setting K Ws Ds Ls) (hp : IsBase K Ws Ds Ls p)
    (hS : CellX K Ws Ls S) (hn : ¬ InDescent Ds S) :
    ∀ᶠ t : ℝ in small, (∑ e ∈ S, e) + t • (-p) ∈ Xset Ws Ls := by
  let z := ∑ e ∈ S, e
  have hz := hS.2 (center_rel S)
  have hw : ∀ᶠ t : ℝ in small, ∀ w ∈ Ws, 0 ≤ w (z + t • (-p)) := by
    apply (eventually_all_finset Ws).mpr
    intro w hw
    rcases (hz.1 w hw).lt_or_eq with hpos | hzero
    · filter_upwards [line_pos hpos (w (-p))] with t ht
      simpa [z] using ht.le
    · have hz' : w z = 0 := hzero.symm
      have hnot : w ∉ Ds := by
        intro hd
        apply hn
        refine ⟨w,hd,?_⟩
        have hnn : ∀ e ∈ S, 0 ≤ w e := fun e he =>
          vertex_nonneg w (fun y hy => (hS.2 hy).1 w hw) he
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by simpa [z] using hz')
      have hwp := hp.2.2.1 w hw hnot ⟨z,hz,hz'⟩
      filter_upwards [posSmall] with t ht
      simpa [hz'] using (mul_nonneg ht.le (neg_nonneg.mpr hwp.le))
  have hl : ∀ᶠ t : ℝ in small, ∀ l ∈ Ls, 0 < l (z + t • (-p)) :=
    (eventually_all_finset Ls).mpr fun l hl => by simpa [z] using line_pos (hz.2 l hl) (l (-p))
  exact hw.and hl

private theorem enter (hi : Indep F) (hs : S ⊆ F) (hx : x ∈ RelInt S) (hn : NegOff p F S) :
    ∀ᶠ t : ℝ in small, x + t • (-p) ∈ RelInt F := by
  classical
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨k,hp,hk⟩ := hn
  let b := fun e => if e ∈ S then a e else 0
  have hb : ∀ᶠ t : ℝ in small, ∀ e ∈ F, 0 < b e + t * (-k e) := by
    apply (eventually_all_finset F).mpr
    intro e he
    by_cases h : e ∈ S
    · simpa [b,h] using line_pos (ha e h) (-k e)
    · filter_upwards [posSmall] with t ht
      simpa [b,h] using mul_pos ht (neg_pos.mpr (hk e he h))
  filter_upwards [hb] with t ht
  refine ⟨_,ht,?_⟩
  rw [pad_sum hs a,hp]
  simp [b, add_smul, sum_add_distrib, mul_smul, Finset.smul_sum, Finset.sum_neg_distrib]

private theorem partA : BASEPT_A := by
  classical
  intro E _ _ _ K Ws Ds Ls h p hp S hS hn
  let z := ∑ e ∈ S, e
  obtain ⟨F,hF,hs,hv,hfreq⟩ := approach h (center_rel S) hS.1 (move_face h hp hS hn)
  have hi := h.1.2.1 F hF.1
  have hd : F.card = Module.finrank ℝ E := le_antisymm hi.finset_card_le_finrank
    (le_of_not_gt fun hlt => (hp.2.2.2 F hF.1 hlt) (by simpa using hv))
  have hneg : NegOff p F S := by
    refine ⟨fun e => coord F e p, expand hi (by simp [full_span hi hd]), fun e he hn => ?_⟩
    obtain ⟨t,ht,ht'⟩ := (hfreq.and_eventually posSmall).exists
    have hzero := coord_face hi hs (center_rel S) he
    simp [hn] at hzero
    have hpos := rel_coord hi ht he
    simp [hzero] at hpos
    nlinarith
  refine ⟨F,⟨⟨hF,hd⟩,hs,hneg⟩,?_⟩
  rintro T ⟨hT,hst,hnt⟩
  obtain ⟨t,h₁,h₂⟩ := ((enter (h.1.2.1 T hT.1.1) hst (center_rel S) hnt).and
    (enter hi hs (center_rel S) hneg)).exists
  exact h.1.2.2 _ hT.1.1 _ hF.1 ⟨_,h₁,h₂⟩

private theorem coord_ne (h : Setting K Ws Ds Ls) (hp : IsBase K Ws Ds Ls p)
    (hF : FacetX K Ws Ls F) {e : E} (he : e ∈ F) : coord F e p ≠ 0 := by
  classical
  intro hz
  have hi := h.1.2.1 F hF.1.1
  apply hp.2.2.2 (F.erase e) (h.1.1 F hF.1.1 _ (erase_subset _ _))
    (by simpa [← hF.2] using Finset.card_erase_lt_of_mem he)
  have heq : p = ∑ j ∈ F.erase e, coord F j p • j := calc
    p = ∑ j ∈ F, coord F j p • j := expand hi (by simp [full_span hi hF.2])
    _ = _ := by rw [← Finset.sum_erase_add _ _ he, hz, zero_smul, add_zero]
  exact heq ▸ sum_span _

private theorem positive_on_face (hi : Indep F) (hd : F.card = Module.finrank ℝ E)
    (hn : ∀ e ∈ F, e ∉ S → coord F e p < 0) (w : E →ₗ[ℝ] ℝ)
    (hw : ∀ e ∈ F, 0 ≤ w e) (hp : 0 < w p) : ∃ e ∈ S, 0 < w e := by
  by_contra! hf
  have hsum : (∑ e ∈ F, coord F e p * w e) ≤ 0 := by
    apply Finset.sum_nonpos
    intro e he
    by_cases hs : e ∈ S
    · simp [le_antisymm (hf e hs) (hw e he)]
    · exact mul_nonpos_of_nonpos_of_nonneg (hn e he hs).le (hw e he)
  have he := congrArg w (expand (x := p) hi (by simp [full_span hi hd]))
  simp only [map_sum, map_smul, smul_eq_mul] at he
  linarith

private theorem partB : BASEPT_B := by
  classical
  intro E _ _ _ K Ws Ds Ls h p hp F hF S hs
  have hi := h.1.2.1 F hF.1.1
  have hx : p = ∑ e ∈ F, coord F e p • e := expand hi (by simp [full_span hi hF.2])
  constructor
  · rintro ⟨_,_,a,ha,hneg⟩ e ⟨he,b,hb,hpos⟩
    by_contra hn
    have h₁ := congrArg (coord F e) ha
    have h₂ := congrArg (coord F e) hb
    rw [coord_sum hi he] at h₁ h₂
    linarith [hneg e he hn]
  · intro ht
    have hn : ∀ e ∈ F, e ∉ S → coord F e p < 0 := by
      intro e he hns
      exact lt_of_le_of_ne (le_of_not_gt fun hc => hns (ht e ⟨he,_,hx,hc⟩))
        (coord_ne h hp hF he)
    have hw (w) (hw : w ∈ Ws) : ∀ e ∈ F, 0 ≤ w e :=
      fun _ he => vertex_nonneg w (fun _ hy => (hF.1.2 hy).1 w hw) he
    have hl (l) (hl : l ∈ Ls) : ∀ e ∈ F, 0 ≤ l e :=
      fun _ he => vertex_nonneg l (fun _ hy => ((hF.1.2 hy).2 l hl).le) he
    refine ⟨⟨h.1.1 F hF.1.1 S hs, ?_⟩, ?_, _, hx, hn⟩
    · rintro y ⟨a,ha,rfl⟩
      constructor
      · intro w hws
        simp only [map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_nonneg fun e he => mul_nonneg (ha e he).le (hw w hws e (hs he))
      · intro l hls
        obtain ⟨e,he,hpos⟩ := positive_on_face hi hF.2 hn l (hl l hls) (hp.1 l hls)
        simp only [map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_pos' (fun j hj => mul_nonneg (ha j hj).le (hl l hls j (hs hj)))
          ⟨e,he,mul_pos (ha e he) hpos⟩
    · rintro ⟨w,hds,hzero⟩
      obtain ⟨e,he,hpos⟩ := positive_on_face hi hF.2 hn w (hw w (h.2.1 hds)) (hp.2.1 w hds)
      exact (ne_of_gt hpos) (hzero e he)

private theorem rel_scale (hx : x ∈ RelInt F) {c : ℝ} (hc : 0 < c) : c • x ∈ RelInt F := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨fun e => c * a e,fun e he => mul_pos hc (ha e he),by simp [Finset.smul_sum, mul_smul]⟩

variable {g : E → ℝ} {gF : Finset E → E →ₗ[ℝ] ℝ}

private theorem support_le (h : Setting K Ws Ds Ls) (hk : IsKinked K Ws Ls g gF)
    (hF : FacetX K Ws Ls F) (hy : y ∈ Xset Ws Ls) : g y ≤ gF F y := by
  let x := ∑ j ∈ F, j
  have hx : x ∈ RelInt F := center_rel F
  obtain ⟨t,ht,ht₁,ht₂⟩ := ((persist (h.1.2.1 F hF.1.1) hF.2 hx (y - x)).and
    (posSmall.and (small_lt 1 one_pos))).exists
  have he : (1-t) • x + t • y = x + t • (y-x) := by module
  have hh := hk.1.2 (hF.1.2 hx) hy (sub_nonneg.mpr ht₂.le) ht₁.le (sub_add_cancel 1 t)
  rw [he, hk.2.1 F hF _ (hF.1.2 ht) (rel_cone ht),
    hk.2.1 F hF _ (hF.1.2 hx) (rel_cone hx)] at hh
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at hh
  nlinarith

private theorem form_at_contact (h : Setting K Ws Ds Ls) (hk : IsKinked K Ws Ls g gF)
    (hF : FacetX K Ws Ls F) (hx : x ∈ RelInt F) (L : E →ₗ[ℝ] ℝ)
    (hmaj : ∀ y ∈ Xset Ws Ls, g y ≤ L y) (he : g x = L x) : gF F = L := by
  have h0 : gF F x = L x := (hk.2.1 F hF x (hF.1.2 hx) (rel_cone hx)).symm.trans he
  have hle (v : E) : gF F v ≤ L v := by
    obtain ⟨t,ht,ht'⟩ := ((persist (h.1.2.1 F hF.1.1) hF.2 hx v).and posSmall).exists
    have hb := hmaj _ (hF.1.2 ht)
    rw [hk.2.1 F hF _ (hF.1.2 ht) (rel_cone ht)] at hb
    simp only [map_add,map_smul, smul_eq_mul,h0] at hb
    nlinarith
  ext v
  exact le_antisymm (hle v) (by simpa using hle (-v))

private theorem same_form_sum (h : Setting K Ws Ds Ls) (hk : IsKinked K Ws Ls g gF)
    {F' : Finset E} (hF : FacetX K Ws Ls F) (hF' : FacetX K Ws Ls F')
    (he : gF F = gF F') (hx : x ∈ RelInt F) (hy : y ∈ RelInt F') {a : ℝ} (ha : 0 < a) :
    x + a • y ∈ Xset Ws Ls ∧ g (x + a • y) = gF F' (x + a • y) := by
  have h₁ := rel_scale hx (show (0:ℝ) < 2 by norm_num)
  have h₂ := rel_scale hy (show 0 < 2*a by positivity)
  have hp : (1/2 : ℝ) • ((2:ℝ) • x) + (1/2 : ℝ) • ((2*a) • y) = x + a • y := by module
  have ht : (0:ℝ) ≤ 1/2 := by norm_num
  have hs : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hm := hk.1.1 (hF.1.2 h₁) (hF'.1.2 h₂) ht ht hs
  have hc := hk.1.2 (hF.1.2 h₁) (hF'.1.2 h₂) ht ht hs
  rw [hp] at hm hc
  refine ⟨hm, le_antisymm (support_le h hk hF' hm) ?_⟩
  rw [hk.2.1 F hF _ (hF.1.2 h₁) (rel_cone h₁), he,
    hk.2.1 F' hF' _ (hF'.1.2 h₂) (rel_cone h₂)] at hc
  simp only [map_smul, smul_eq_mul] at hc
  simp only [map_add, map_smul, smul_eq_mul]
  linarith

private theorem distinct_forms (h : Setting K Ws Ds Ls) (hk : IsKinked K Ws Ls g gF)
    {F' : Finset E} (hF : FacetX K Ws Ls F) (hF' : FacetX K Ws Ls F') (hne : F' ≠ F) :
    gF F ≠ gF F' := by
  classical
  intro heq
  let y := ∑ j ∈ F', j
  have hy : y ∈ RelInt F' := center_rel F'
  have hi := h.1.2.1 F hF.1.1
  have hex : ∃ e ∈ F, coord F e y < 0 := by
    by_contra! hn
    have hc : y ∈ Cone F := ⟨fun e => coord F e y,hn,expand hi (by simp [full_span hi hF.2])⟩
    have hsub := face_subset h.1 hF'.1.1 hF.1.1 hy hc
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hF.2,hF'.2]))
  obtain ⟨e,he,hey⟩ := hex
  let R := F.erase e
  have hr : R ⊆ F := erase_subset _ _
  have hR : R ∈ K := h.1.1 F hF.1.1 R hr
  let z := ∑ j ∈ R, j
  have hz : z ∈ RelInt R := center_rel R
  have hzero : coord F e z = 0 := by simpa [R] using coord_face hi hr hz he
  have hneg : NegOff y F R := by
    refine ⟨fun j => coord F j y, expand hi (by simp [full_span hi hF.2]), ?_⟩
    intro j hj hn
    have hje : j = e := by simpa [R, hj] using hn
    exact hje ▸ hey
  obtain ⟨a,ha,ha'⟩ := ((enter hi hr hz hneg).and posSmall).exists
  have good (t : ℝ) (ht : 0 ≤ t) :
      z + t • y ∈ Xset Ws Ls ∧ g (z + t • y) = gF F' (z + t • y) := by
    have hsum := same_form_sum h hk hF hF' heq ha hy (add_pos_of_pos_of_nonneg ha' ht)
    have he : z + a • (-y) + (a+t) • y = z + t • y := by module
    rwa [he] at hsum
  have hRX : CellX K Ws Ls R :=
    ⟨hR,h.2.2.1 R hR ⟨z,hz, by simpa using (good 0 le_rfl).1⟩⟩
  obtain ⟨T,hT,hRT,_,hfreq⟩ := approach h hz hR (posSmall.mono fun t ht => (good t ht.le).1)
  obtain ⟨t,ht,ht'⟩ := (hfreq.and_eventually posSmall).exists
  have hnot : z + t • y ∉ Cone F := by
    have hlt : coord F e (z + t • y) < 0 := by simpa [hzero] using mul_neg_of_pos_of_neg ht' hey
    rintro ⟨b,hb,hrepr⟩
    rw [hrepr, coord_sum hi he] at hlt
    exact (not_lt_of_ge (hb e he)) hlt
  have hTF : ¬ T ⊆ F := fun hs => hnot (cone_mono hs (rel_cone ht))
  have hcardR : R.card + 1 = F.card := Finset.card_erase_add_one he
  have hlt : R.card < T.card := lt_of_not_ge fun hn =>
    hTF ((Finset.eq_of_subset_of_card_le hRT hn) ▸ hr)
  have hmax := (h.1.2.1 T hT.1).finset_card_le_finrank
  have hd := hF.2
  have hfacet : FacetX K Ws Ls T := ⟨hT,by omega⟩
  have hFT : F ≠ T := fun hft => hTF (by rw [hft])
  have heT : e ∉ T := by
    intro het
    have hsub : F ⊆ T := by
      intro j hj
      by_cases hj' : j = e
      · simpa [hj'] using het
      · exact hRT (Finset.mem_erase.mpr ⟨hj',hj⟩)
    exact hFT (Finset.eq_of_subset_of_card_le hsub (by rw [hfacet.2,hd]))
  have hinter : F.filter (fun j => j ∈ T) = R := by
    ext j
    constructor
    · intro hj
      obtain ⟨hj,hjt⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_erase.mpr ⟨fun he => heT (he ▸ hjt),hj⟩
    · intro hj
      exact Finset.mem_filter.mpr ⟨hr hj,hRT hj⟩
  have hkink := hk.2.2 F T hF hfacet hFT (hinter ▸ hRX) (by rw [hinter,hcardR,hd])
  have heT' := form_at_contact h hk hfacet ht (gF F') (fun _ hy => support_le h hk hF' hy)
    (good t ht'.le).2
  exact hkink (heq.trans heT'.symm)

private theorem partC : BASEPT_C := by
  classical
  intro E _ _ _ K Ws Ds Ls h p _ g gF hk S hS _ F hF hs hn F' hF' hs' hne
  let z := ∑ e ∈ S, e
  have hz : z ∈ RelInt S := center_rel S
  have hzX := hS.2 hz
  have he : gF F z = gF F' z := (hk.2.1 F hF z hzX (cone_mono hs (rel_cone hz))).symm.trans
    (hk.2.1 F' hF' z hzX (cone_mono hs' (rel_cone hz)))
  obtain ⟨t,ht,ht'⟩ := ((enter (h.1.2.1 F hF.1.1) hs hz hn).and posSmall).exists
  have hX := hF.1.2 ht
  have hmaj := fun (q : E) (hq : q ∈ Xset Ws Ls) => support_le h hk hF' hq
  have hlt : g (z + t • (-p)) < gF F' (z + t • (-p)) :=
    lt_of_le_of_ne (hmaj _ hX) (fun hc => distinct_forms h hk hF hF' hne
      (form_at_contact h hk hF ht _ hmaj hc))
  rw [hk.2.1 F hF _ hX (rel_cone ht)] at hlt
  simp only [map_add,map_smul,map_neg,smul_eq_mul,he] at hlt
  nlinarith

end

end HXBASEPTAux

theorem BASEPT.unitProof_BASEPT : BASEPT.UNIT_BASEPT := by
  exact ⟨HXBASEPTAux.partZero, HXBASEPTAux.partA, HXBASEPTAux.partB, HXBASEPTAux.partC⟩
