/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Facets and generic points of a complete simplicial fan

HAND PROOF. A complete simplicial fan in a finite-dimensional space E is a complex with rays in E such that the rays of each face are independent, two
cones meet exactly in the cone of the common rays, and the cones cover E. The coordinates in a face are unique and linear (`coordIn_spec`,
`coordIn_add`, `coordIn_smul`, `coordIn_sum`).
`ray_lemma`: for y and w in E, one facet cone contains n y + w for infinitely many natural numbers n, because there are finitely many facets.
`card_facet`: each facet c has dim E rays. If not, the span of c is a proper subspace; choose w in E outside it, and let y be the sum of the rays of
c. By the ray lemma a facet cone c' contains n y + w for infinitely many n. Then y and w are in the span of c'. The coordinates of y in c' are
nonnegative, because n y + w has nonnegative coordinates for arbitrarily large n. So y is in both cones, thus in the cone of the common rays. All
coordinates of y in c are 1, so c is contained in c', and c = c' because c is maximal. Then w is in the span of c, a contradiction. As a consequence
the rays of a facet span E (`span_facet`).
`exists_generic`: there is a point of E whose coordinates are nonzero in each facet. For a basis b_0, ..., b_{d-1} of E take the points p(t), the sum
of t^i b_i. Each coordinate of p(t) in a facet is a polynomial in t. It is not the zero polynomial, because the coordinate functional has the value 1
at its own ray. A product of finitely many nonzero real polynomials has a value different from 0.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT6

open F1

section Defs

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- The closed cone over the rays `ρ a`, `a ∈ c`: all nonnegative combinations. `coneOf ρ ∅ = {0}`. -/
def coneOf (ρ : ι → U) (c : Finset ι) : Set U :=
  {x | ∃ l : ι → ℝ, (∀ a ∈ c, 0 ≤ l a) ∧ x = ∑ a ∈ c, l a • ρ a}

def IsCompleteFan (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  IsComplex Φ ∧
    (∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E) ∧
    (∀ c ∈ Φ, LinearIndependent ℝ (fun a : c => ρ (a : ι))) ∧
    (∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c')) ∧
    ∀ x ∈ E, ∃ c ∈ Φ, x ∈ coneOf ρ c

open Classical in
/-- The coordinates of `x` in the rays of `c` (chosen; unique when the rays of `c` are independent), `0` when `x` is
not a combination of them. -/
noncomputable def coordIn (ρ : ι → U) (c : Finset ι) (x : U) : ι → ℝ :=
  if h : ∃ l : ι → ℝ, (∀ a, a ∉ c → l a = 0) ∧ x = ∑ a ∈ c, l a • ρ a then Classical.choose h else 0

/-- `p` is GENERIC: it lies in `E` and has no zero coordinate in any facet. -/
def IsGeneric (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) (p : U) : Prop :=
  p ∈ E ∧ ∀ c ∈ facets Φ, ∀ a ∈ c, coordIn ρ c p a ≠ 0

end Defs

section Core

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

open Classical

omit [LinearOrder ι] in
lemma coeff_unique {ρ : ι → U} {c : Finset ι}
    (hind : LinearIndependent ℝ (fun a : c => ρ (a : ι))) {x : U} {l₁ l₂ : ι → ℝ}
    (h₁ : x = ∑ a ∈ c, l₁ a • ρ a) (h₂ : x = ∑ a ∈ c, l₂ a • ρ a) {a : ι} (ha : a ∈ c) :
    l₁ a = l₂ a := by
  have h0 : ∑ i ∈ c, (l₁ i - l₂ i) • ρ i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [← h₁, ← h₂, sub_self]
  rw [← Finset.sum_coe_sort (f := fun i => (l₁ i - l₂ i) • ρ i) (s := c)] at h0
  exact sub_eq_zero.mp <|
    (Fintype.linearIndependent_iff (v := fun i : c => ρ (i : ι))).mp hind
      (fun i => l₁ i - l₂ i) h0 ⟨a, ha⟩

lemma coneOf_mono {ρ : ι → U} {c c' : Finset ι} (hsub : c ⊆ c') {x : U}
    (hx : x ∈ coneOf ρ c) : x ∈ coneOf ρ c' := by
  obtain ⟨l, hl, rfl⟩ := hx
  let l' : ι → ℝ := fun a => if a ∈ c then l a else 0
  refine ⟨l', ?_, ?_⟩
  · intro a ha
    by_cases hac : a ∈ c
    · simpa [l', hac] using hl a hac
    · simp [l', hac]
  · have hagree : ∑ a ∈ c, l a • ρ a = ∑ a ∈ c, l' a • ρ a := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      simp [l', ha]
    rw [hagree]
    refine Finset.sum_subset hsub ?_
    intro a _ hac
    simp [l', hac]

omit [LinearOrder ι] in
lemma coneOf_subset_span {ρ : ι → U} (c : Finset ι) :
    coneOf ρ c ⊆ Submodule.span ℝ (ρ '' (c : Set ι)) := by
  intro x hx
  obtain ⟨l, _, rfl⟩ := hx
  refine Submodule.sum_mem _ ?_
  intro a ha
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)

lemma exists_facet_superset {Φ : Finset (Finset ι)} {c : Finset ι} (hc : c ∈ Φ) :
    ∃ f ∈ facets Φ, c ⊆ f := by
  let above := Φ.filter (fun t => c ⊆ t)
  have hne : above.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hc, subset_refl _⟩⟩
  obtain ⟨f, hf, hsup⟩ := Finset.exists_mem_eq_sup above hne Finset.card
  have hfΦ : f ∈ Φ := (Finset.mem_filter.mp hf).1
  have hcf : c ⊆ f := (Finset.mem_filter.mp hf).2
  refine ⟨f, ?_, hcf⟩
  rw [facets]
  refine Finset.mem_filter.mpr ⟨hfΦ, ?_⟩
  intro t ht hft
  have ht_above : t ∈ above := Finset.mem_filter.mpr ⟨ht, subset_trans hcf hft⟩
  have hle : t.card ≤ f.card := by
    rw [← hsup]
    exact Finset.le_sup ht_above
  exact Finset.eq_of_subset_of_card_le hft hle

/-- COORDINATES: on a face, `coordIn` gives the (unique) coordinates of every vector of the span. -/
theorem coordIn_spec {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ)
    (c : Finset ι) (hc : c ∈ Φ) (x : U) (hx : x ∈ Submodule.span ℝ (ρ '' (c : Set ι))) :
    x = ∑ a ∈ c, coordIn ρ c x a • ρ a ∧
      ∀ l : ι → ℝ, x = ∑ a ∈ c, l a • ρ a → ∀ a ∈ c, l a = coordIn ρ c x a := by
  obtain ⟨_, _, hind, _, _⟩ := hF
  obtain ⟨l0, hl0⟩ :=
    (Submodule.mem_span_image_finset_iff_exists_fun' (R := ℝ) (v := ρ) (s := c)).mp hx
  let l : ι → ℝ := fun a => if a ∈ c then l0 a else 0
  have hl_out : ∀ a, a ∉ c → l a = 0 := by
    intro a ha
    simp [l, ha]
  have hl_eq : x = ∑ a ∈ c, l a • ρ a := by
    rw [← hl0]
    refine Finset.sum_congr rfl ?_
    intro a ha
    simp [l, ha]
  unfold coordIn
  split_ifs with hex
  · refine ⟨(Classical.choose_spec hex).2, ?_⟩
    intro l' hl' a ha
    exact coeff_unique (hind c hc) hl' (Classical.choose_spec hex).2 ha
  · exfalso
    exact hex ⟨l, hl_out, hl_eq⟩

lemma coordIn_zero {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ Φ) {a : ι} (ha : a ∈ c) :
    coordIn ρ c 0 a = 0 := by
  have h0 : (0 : U) ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := Submodule.zero_mem _
  have hrep : (0 : U) = ∑ i ∈ c, (0 : ℝ) • ρ i := by simp
  have h := (coordIn_spec hF c hc 0 h0).2 (fun _ => 0) hrep a ha
  exact h.symm

lemma coordIn_add {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ Φ) {x y : U}
    (hx : x ∈ Submodule.span ℝ (ρ '' (c : Set ι)))
    (hy : y ∈ Submodule.span ℝ (ρ '' (c : Set ι))) {a : ι} (ha : a ∈ c) :
    coordIn ρ c (x + y) a = coordIn ρ c x a + coordIn ρ c y a := by
  have hxy : x + y ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := Submodule.add_mem _ hx hy
  have hx' := (coordIn_spec hF c hc x hx).1
  have hy' := (coordIn_spec hF c hc y hy).1
  have hsum : x + y = ∑ i ∈ c, (coordIn ρ c x i + coordIn ρ c y i) • ρ i := by
    calc x + y
        = (∑ i ∈ c, coordIn ρ c x i • ρ i) + ∑ i ∈ c, coordIn ρ c y i • ρ i := by
          conv_lhs => rw [hx', hy']
      _ = ∑ i ∈ c, (coordIn ρ c x i • ρ i + coordIn ρ c y i • ρ i) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ i ∈ c, (coordIn ρ c x i + coordIn ρ c y i) • ρ i := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [add_smul]
  exact ((coordIn_spec hF c hc (x + y) hxy).2 _ hsum a ha).symm

lemma coordIn_smul {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ Φ) (r : ℝ) {x : U}
    (hx : x ∈ Submodule.span ℝ (ρ '' (c : Set ι))) {a : ι} (ha : a ∈ c) :
    coordIn ρ c (r • x) a = r * coordIn ρ c x a := by
  have hrx : r • x ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := Submodule.smul_mem _ r hx
  have hx' := (coordIn_spec hF c hc x hx).1
  have hsum : r • x = ∑ i ∈ c, (r * coordIn ρ c x i) • ρ i := by
    calc r • x
        = r • ∑ i ∈ c, coordIn ρ c x i • ρ i := by conv_lhs => rw [hx']
      _ = ∑ i ∈ c, r • (coordIn ρ c x i • ρ i) := Finset.smul_sum
      _ = ∑ i ∈ c, (r * coordIn ρ c x i) • ρ i := by
          refine Finset.sum_congr rfl ?_
          intro i _
          exact (mul_smul r (coordIn ρ c x i) (ρ i)).symm
  exact ((coordIn_spec hF c hc (r • x) hrx).2 _ hsum a ha).symm

lemma coordIn_sum {α : Type*} {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ Φ) {s : Finset α} {r : α → ℝ}
    {z : α → U} (hz : ∀ i ∈ s, z i ∈ Submodule.span ℝ (ρ '' (c : Set ι))) {a : ι} (ha : a ∈ c) :
    coordIn ρ c (∑ i ∈ s, r i • z i) a = ∑ i ∈ s, r i * coordIn ρ c (z i) a := by
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact coordIn_zero (hF := hF) (hc := hc) (ha := ha)
  | @insert j s hj ih =>
      have hjs : z j ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := hz j (Finset.mem_insert_self _ _)
      have hs : ∀ i ∈ s, z i ∈ Submodule.span ℝ (ρ '' (c : Set ι)) :=
        fun i hi => hz i (Finset.mem_insert_of_mem hi)
      have hterm : r j • z j ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := Submodule.smul_mem _ _ hjs
      have hrest : (∑ i ∈ s, r i • z i) ∈ Submodule.span ℝ (ρ '' (c : Set ι)) :=
        Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hs i hi)
      rw [Finset.sum_insert hj,
        coordIn_add (hF := hF) (hc := hc) (hx := hterm) (hy := hrest) (ha := ha),
        coordIn_smul (hF := hF) (hc := hc) (r := r j) (hx := hjs) (ha := ha),
        ih hs, Finset.sum_insert hj]

/-- THE RAY LEMMA: along `n • y + w` one facet is visited infinitely often. -/
theorem ray_lemma {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ)
    (y w : U) (hy : y ∈ E) (hw : w ∈ E) :
    ∃ c ∈ facets Φ, Set.Infinite {n : ℕ | (n : ℝ) • y + w ∈ coneOf ρ c} := by
  obtain ⟨_, _, _, _, hcomp⟩ := hF
  have hxE : ∀ n : ℕ, (n : ℝ) • y + w ∈ E :=
    fun n => Submodule.add_mem _ (Submodule.smul_mem _ (n : ℝ) hy) hw
  choose c hc hmem using fun (n : ℕ) => hcomp ((n : ℝ) • y + w) (hxE n)
  obtain ⟨face, hface⟩ :=
    Finite.exists_infinite_fiber (fun n : ℕ => (⟨c n, hc n⟩ : {s // s ∈ Φ}))
  have hpre : Set.Infinite ((fun n : ℕ => (⟨c n, hc n⟩ : {s // s ∈ Φ})) ⁻¹' {face}) :=
    Set.infinite_coe_iff.mp hface
  have hids : Set.Infinite {n : ℕ | c n = face.1} := by
    refine Set.Infinite.mono ?_ hpre
    intro n hn
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
    exact congrArg Subtype.val hn
  obtain ⟨f, hf, hsub⟩ := exists_facet_superset face.2
  have hcone : {n : ℕ | c n = face.1} ⊆ {n : ℕ | (n : ℝ) • y + w ∈ coneOf ρ f} := by
    intro n hn
    have hn' : c n = face.1 := by simpa only [Set.mem_ofPred_eq] using hn
    have hmemn : (n : ℝ) • y + w ∈ coneOf ρ (c n) := hmem n
    rw [hn'] at hmemn
    exact coneOf_mono hsub hmemn
  exact ⟨f, hf, Set.Infinite.mono hcone hids⟩

/-- PURITY: every facet of a complete simplicial fan in `E` has exactly `dim E` rays. -/
theorem card_facet {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) : ∀ c ∈ facets Φ, c.card = Module.finrank ℝ E := by
  have hFan := hF
  obtain ⟨_, hE, hind, hfan, _⟩ := hFan
  intro c hc
  have hcΦ : c ∈ Φ := (Finset.mem_filter.mp hc).1
  have hcmax : ∀ t ∈ Φ, c ⊆ t → c = t := (Finset.mem_filter.mp hc).2
  let v : c → E := fun a => ⟨ρ (a : ι), hE c hcΦ (a : ι) a.2⟩
  have hvU : Submodule.subtype E ∘ v = fun a : c => ρ (a : ι) := by
    funext a; rfl
  have hcomp_ind : LinearIndependent ℝ (Submodule.subtype E ∘ v) := by
    rw [hvU]
    exact hind c hcΦ
  have hv_ind : LinearIndependent ℝ v :=
    (LinearMap.linearIndependent_iff (v := v) (Submodule.subtype E) (Submodule.ker_subtype E)).mp
      hcomp_ind
  have hle : c.card ≤ Module.finrank ℝ E := by
    rw [← Fintype.card_coe]
    exact hv_ind.fintype_card_le_finrank
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    let S : Submodule ℝ E := Submodule.span ℝ (Set.range v)
    have hfinS : Module.finrank ℝ S = c.card := by
      rw [finrank_span_eq_card hv_ind, Fintype.card_coe]
    have hSlt : S < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      have hfe : c.card = Module.finrank ℝ E := by
        rw [← hfinS, htop, finrank_top]
      exact hlt.ne hfe
    obtain ⟨wE, -, hwE⟩ := IsConcreteLE.exists_of_lt hSlt
    let y : U := ∑ a ∈ c, ρ a
    have hyE : y ∈ E := by
      refine Submodule.sum_mem _ ?_
      intro a ha
      exact hE c hcΦ a ha
    have hy_cone : y ∈ coneOf ρ c := by
      refine ⟨fun _ => (1 : ℝ), fun _ _ => zero_le_one, ?_⟩
      simp [y, one_smul]
    obtain ⟨c', hc', hinf⟩ := ray_lemma hF y (wE : U) hyE wE.property
    have hc'Φ : c' ∈ Φ := (Finset.mem_filter.mp hc').1
    obtain ⟨n, hn⟩ := hinf.nonempty
    obtain ⟨m, hm⟩ := (hinf.sdiff (Set.finite_singleton n)).nonempty
    have hm_pair := (Set.mem_sdiff m).mp hm
    have hmS : (m : ℝ) • y + (wE : U) ∈ coneOf ρ c' := hm_pair.1
    have hmn : m ≠ n := by
      intro h
      exact hm_pair.2 (by simp [h, Set.mem_singleton_iff])
    have hn_span : (n : ℝ) • y + (wE : U) ∈ Submodule.span ℝ (ρ '' (c' : Set ι)) :=
      coneOf_subset_span c' hn
    have hm_span : (m : ℝ) • y + (wE : U) ∈ Submodule.span ℝ (ρ '' (c' : Set ι)) :=
      coneOf_subset_span c' hmS
    have hdiff : ((n : ℝ) • y + (wE : U)) - ((m : ℝ) • y + (wE : U)) =
        ((n : ℝ) - (m : ℝ)) • y := by
      rw [add_sub_add_right_eq_sub, ← sub_smul]
    have hnmR : (n : ℝ) ≠ (m : ℝ) := by exact_mod_cast hmn.symm
    have hsc : (n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr hnmR
    have hy_span : y ∈ Submodule.span ℝ (ρ '' (c' : Set ι)) := by
      have hsubv : y = ((n : ℝ) - (m : ℝ))⁻¹ •
          (((n : ℝ) • y + (wE : U)) - ((m : ℝ) • y + (wE : U))) := by
        rw [hdiff, smul_smul, inv_mul_cancel₀ hsc, one_smul]
      rw [hsubv]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hn_span hm_span)
    have hw_span : (wE : U) ∈ Submodule.span ℝ (ρ '' (c' : Set ι)) := by
      have hwv : (wE : U) = ((n : ℝ) • y + (wE : U)) - (n : ℝ) • y := by
        rw [add_sub_cancel_left]
      rw [hwv]
      exact Submodule.sub_mem _ hn_span (Submodule.smul_mem _ _ hy_span)
    have hy_nn : ∀ a ∈ c', 0 ≤ coordIn ρ c' y a := by
      intro a ha
      by_contra hlt_a
      have hcy : coordIn ρ c' y a < 0 := lt_of_not_ge hlt_a
      let cy := coordIn ρ c' y a
      let cw := coordIn ρ c' (wE : U) a
      obtain ⟨N, hN⟩ := exists_nat_gt ((-cw) / cy)
      have hfin : Set.Finite {k : ℕ | (k : ℝ) • y + (wE : U) ∈ coneOf ρ c'} := by
        refine (Finset.range N).finite_toSet.subset ?_
        intro k hk
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hkN
        have hkN' : N ≤ k := not_lt.mp hkN
        have hneg : coordIn ρ c' ((k : ℝ) • y + (wE : U)) a < 0 := by
          have ht : (k : ℝ) • y ∈ Submodule.span ℝ (ρ '' (c' : Set ι)) :=
            Submodule.smul_mem _ _ hy_span
          rw [coordIn_add (hF := hF) (hc := hc'Φ) (hx := ht) (hy := hw_span) (ha := ha),
            coordIn_smul (hF := hF) (hc := hc'Φ) (r := (k : ℝ)) (hx := hy_span) (ha := ha)]
          have hk' : (-cw) / cy < (k : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hkN')
          have hmul : (k : ℝ) * cy < ((-cw) / cy) * cy := mul_lt_mul_of_neg_right hk' hcy
          rw [div_mul_cancel₀ _ (ne_of_lt hcy)] at hmul
          linarith
        have hnn : 0 ≤ coordIn ρ c' ((k : ℝ) • y + (wE : U)) a := by
          have hkspan := coneOf_subset_span c' hk
          obtain ⟨l, hl, hlsum⟩ := hk
          rw [← (coordIn_spec hF c' hc'Φ _ hkspan).2 l hlsum a ha]
          exact hl a ha
        linarith
      exact hinf hfin
    have hy_repr : y = ∑ a ∈ c', coordIn ρ c' y a • ρ a :=
      (coordIn_spec hF c' hc'Φ y hy_span).1
    have hy_cone' : y ∈ coneOf ρ c' := ⟨fun a => coordIn ρ c' y a, hy_nn, hy_repr⟩
    have hy_inter : y ∈ coneOf ρ (c ∩ c') := by
      have hboth : y ∈ coneOf ρ c ∩ coneOf ρ c' := ⟨hy_cone, hy_cone'⟩
      rwa [hfan c hcΦ c' hc'Φ] at hboth
    obtain ⟨l, _, hlsum⟩ := hy_inter
    let l' : ι → ℝ := fun a => if a ∈ c ∩ c' then l a else 0
    have hy_on_c : y = ∑ a ∈ c, l' a • ρ a := by
      rw [hlsum]
      have hinter : ∑ a ∈ c ∩ c', l a • ρ a = ∑ a ∈ c ∩ c', l' a • ρ a := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        simp only [l', ite_eq_left ha]
      rw [hinter]
      exact Finset.sum_subset Finset.inter_subset_left fun a _ hnot => by
        simp only [l', ite_eq_right hnot, zero_smul]
    have hy_one : y = ∑ a ∈ c, (1 : ℝ) • ρ a := by simp [y, one_smul]
    have hcoeff : ∀ a ∈ c, l' a = 1 := fun a ha => coeff_unique (hind c hcΦ) hy_on_c hy_one ha
    have hsubset : c ⊆ c' := by
      intro a ha
      by_contra hna
      have h0 : l' a = 0 := by
        have hnot : ¬ a ∈ c ∩ c' := fun hmem => hna (Finset.mem_inter.mp hmem).2
        simp only [l', ite_eq_right hnot]
      exact zero_ne_one ((h0.symm.trans (hcoeff a ha)))
    have heq_face : c = c' := hcmax c' hc'Φ hsubset
    have hw_bad : (wE : U) ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := by
      rw [heq_face]
      exact hw_span
    obtain ⟨coeff, hcoeff_w⟩ :=
      (Submodule.mem_span_image_finset_iff_exists_fun (R := ℝ) (v := ρ) (s := c)).mp hw_bad
    let z : E := ∑ i ∈ (Finset.univ : Finset c), coeff i • v i
    have hzU : (z : U) = (wE : U) := by
      rw [← hcoeff_w]
      simp only [z]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Submodule.coe_smul]
    have hzS : z ∈ S := by
      refine Submodule.sum_mem _ ?_
      intro i _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hz : z = wE := Subtype.ext hzU
    exact hwE (hz ▸ hzS)
  · exact heq

/-- The rays of a facet span `E`. -/
theorem span_facet {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) (c : Finset ι) (hc : c ∈ facets Φ) :
    Submodule.span ℝ (ρ '' (c : Set ι)) = E := by
  have hFan := hF
  obtain ⟨_, hE, hind, _, _⟩ := hFan
  have hcΦ : c ∈ Φ := (Finset.mem_filter.mp hc).1
  have hcard := card_facet hF c hc
  let v : c → E := fun a => ⟨ρ (a : ι), hE c hcΦ (a : ι) a.2⟩
  have hvU : Submodule.subtype E ∘ v = fun a : c => ρ (a : ι) := by
    funext a; rfl
  have hv_ind : LinearIndependent ℝ v := by
    have hcomp_ind : LinearIndependent ℝ (Submodule.subtype E ∘ v) := by
      rw [hvU]
      exact hind c hcΦ
    exact (LinearMap.linearIndependent_iff (v := v) (Submodule.subtype E)
      (Submodule.ker_subtype E)).mp hcomp_ind
  have htop : Submodule.span ℝ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hv_ind, Fintype.card_coe, hcard])
  have hmap := Submodule.map_span (Submodule.subtype E) (Set.range v)
  rw [htop, Submodule.map_top, Submodule.range_subtype] at hmap
  have him : Submodule.subtype E '' Set.range v = ρ '' (c : Set ι) := by
    ext x
    constructor
    · rintro ⟨e, ⟨a, rfl⟩, rfl⟩
      exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨v ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  rw [him] at hmap
  exact hmap.symm

/-- Generic points exist. -/
theorem exists_generic {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) : ∃ p : U, IsGeneric E ρ Φ p := by
  have hFan := hF
  obtain ⟨_, hE, _, _, _⟩ := hFan
  let b := Module.finBasis ℝ E
  let pairs := (facets Φ).sigma (fun c => c)
  let q : (Σ _ : Finset ι, ι) → Polynomial ℝ := fun p =>
    ∑ i, Polynomial.C (coordIn ρ p.1 (b i : U) p.2) * Polynomial.X ^ (i : ℕ)
  have hq_ne : ∀ p ∈ pairs, q p ≠ 0 := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hc, ha⟩
    have hcΦ : p.1 ∈ Φ := (Finset.mem_filter.mp hc).1
    have hspan := span_facet hF p.1 hc
    have hcoord_ray : coordIn ρ p.1 (ρ p.2) p.2 = 1 := by
      have hρspan : ρ p.2 ∈ Submodule.span ℝ (ρ '' (p.1 : Set ι)) := by
        rw [hspan]
        exact hE p.1 hcΦ p.2 ha
      have hrep : ρ p.2 = ∑ i ∈ p.1, (if i = p.2 then (1 : ℝ) else 0) • ρ i := by
        rw [Finset.sum_eq_single_of_mem p.2 ha]
        · simp
        · intro i _ hne
          simp [hne]
      simpa using
        ((coordIn_spec hF p.1 hcΦ (ρ p.2) hρspan).2
          (fun i => if i = p.2 then (1 : ℝ) else 0) hrep p.2 ha).symm
    have hex_i : ∃ i, coordIn ρ p.1 (b i : U) p.2 ≠ 0 := by
      by_contra hall
      have hall' : ∀ i, coordIn ρ p.1 (b i : U) p.2 = 0 := by
        intro i
        by_contra hi
        exact hall ⟨i, hi⟩
      have hzero : ∀ x : E, coordIn ρ p.1 (x : U) p.2 = 0 := by
        intro x
        have hxspan : (x : U) ∈ Submodule.span ℝ (ρ '' (p.1 : Set ι)) := by
          rw [hspan]
          exact x.property
        have hcoe : (x : U) = ∑ i ∈ Finset.univ, (b.repr x i) • (b i : U) := by
          have hsum := b.sum_repr x
          have hval := congrArg Subtype.val hsum
          rw [Submodule.coe_sum (s := Finset.univ)] at hval
          simp_rw [Submodule.coe_smul] at hval
          exact hval.symm
        rw [hcoe]
        rw [coordIn_sum (hF := hF) (hc := hcΦ)
          (s := (Finset.univ : Finset (Fin (Module.finrank ℝ E))))
          (r := fun i => b.repr x i) (z := fun i => (b i : U))
          (hz := fun i _ => by rw [hspan]; exact (b i).property) (ha := ha)]
        refine Finset.sum_eq_zero ?_
        intro i _
        rw [hall' i, mul_zero]
      have hrayE : ρ p.2 ∈ E := hE p.1 hcΦ p.2 ha
      have : (1 : ℝ) = 0 := by
        rw [← hcoord_ray]
        simpa using hzero ⟨ρ p.2, hrayE⟩
      exact one_ne_zero this
    obtain ⟨i, hi⟩ := hex_i
    have hcoeff : (q p).coeff (i : ℕ) = coordIn ρ p.1 (b i : U) p.2 := by
      simp only [q]
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_same]
      · intro j _ hji
        rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial,
          ite_eq_right (fun h => hji (Fin.ext h))]
      · intro hni
        exact absurd (Finset.mem_univ i) hni
    intro hzero
    exact hi (by rw [← hcoeff, hzero, Polynomial.coeff_zero])
  let P : Polynomial ℝ := ∏ p ∈ pairs, q p
  have hP : P ≠ 0 := (Finset.prod_ne_zero_iff).mpr hq_ne
  have hdeg : (P.natDegree : Cardinal) < Cardinal.mk ℝ :=
    (Cardinal.natCast_lt_aleph0 (n := P.natDegree)).trans_le (Cardinal.aleph0_le_mk ℝ)
  obtain ⟨t, ht⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card P hP hdeg
  have ht_all : ∀ p ∈ pairs, (q p).eval t ≠ 0 := by
    have ht' : Polynomial.eval t (∏ p ∈ pairs, q p) ≠ 0 := by simpa only [P] using ht
    rw [Polynomial.eval_prod] at ht'
    exact (Finset.prod_ne_zero_iff).mp ht'
  let pU : U := ∑ i : Fin (Module.finrank ℝ E), (t ^ (i : ℕ)) • (b i : U)
  have hpE : pU ∈ E := by
    refine Submodule.sum_mem _ ?_
    intro i _
    exact Submodule.smul_mem _ _ (b i).property
  refine ⟨pU, hpE, ?_⟩
  intro c hc a ha
  have hp : (⟨c, a⟩ : Σ _ : Finset ι, ι) ∈ pairs := Finset.mem_sigma.mpr ⟨hc, ha⟩
  have hcΦ : c ∈ Φ := (Finset.mem_filter.mp hc).1
  have hspan := span_facet hF c hc
  have hcoord : coordIn ρ c pU a =
      ∑ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
        (t ^ (i : ℕ)) * coordIn ρ c (b i : U) a := by
    have hpU : pU = ∑ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
        (t ^ (i : ℕ)) • (b i : U) := by
      simp only [pU]
    rw [hpU]
    exact coordIn_sum (hF := hF) (hc := hcΦ)
      (s := (Finset.univ : Finset (Fin (Module.finrank ℝ E))))
      (r := fun i => t ^ (i : ℕ)) (z := fun i => (b i : U))
      (hz := fun i _ => by rw [hspan]; exact (b i).property) (ha := ha)
  have hqeval : (q ⟨c, a⟩).eval t =
      ∑ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
        (t ^ (i : ℕ)) * coordIn ρ c (b i : U) a := by
    simp only [q]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow, mul_comm]
  rw [hcoord, ← hqeval]
  exact ht_all _ hp

end Core

end HXT6
