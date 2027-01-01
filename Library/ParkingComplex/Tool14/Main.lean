/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step10.Main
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
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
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
# Subdivision of a complete simplicial fan until its facets form a BSP family

HAND PROOF. The main theorem is `exists_cut`. Assume that an edge stellar step keeps a complete simplicial fan complete and simplicial (hypothesis
`EdgeStepKeepsFan`), and that infinitely many unused indices exist. Then a valid finite list of edge stellar steps, which does not move the old rays,
turns a given complete simplicial fan into one whose facets form a BSP family, that is, a family that is split recursively by linear functionals into
single cones.
First, each facet has as many rays as the dimension of the space and spans it (`card_facet`, `span_facet`). This comes from the ray lemma: along n y +
w, with y inside the cone of a facet, one facet is visited infinitely often. Take the coordinate functionals of all original facets (`allCoord`,
`rayFun`).
Work with one functional f. If an edge {a, b} is crossed, f(a) > 0 > f(b), subdivide it with the new ray -f(b) r_a + f(a) r_b, on which f is zero. The
number of crossed edges becomes smaller (`crossed_step_card_lt`). When no crossed edge is left, each face is on one side of f (`no_cross_oneSided`).
Later steps keep this property (`oneSided_step`), so an induction over the list of functionals treats all of them (`cut_one`, `cut_loop`).
During these steps each facet lies in the cone of exactly one original facet (`root_exists_step`, `root_unique`), and the facets in one original cone
form a BSP family (`rootClass_bsp_step`): a step replaces a facet by itself or by its two halves (`facet_step_cases`), a functional separates the
halves (`halves_bsp`), and a BSP family whose members are refined by BSP families is again BSP.
At the end split the facets by the signs of all coordinate functionals. No functional vanishes on a facet (`allCoord_vanish`). Facets with equal signs
lie in one original cone (`signs_leaf`), so they form a BSP family, and thus the full set does (`signs_aux`, `facets_bsp_of_coords`).

FIDELITY. This is a support file. It states no printed result of the paper. The fact that an edge stellar step keeps a complete simplicial fan is an
explicit hypothesis of the theorem.
-/

namespace HXT14

open F1 F10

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

inductive IsBSP (ρ : ι → U) : Finset (Finset ι) → Prop
  | small (C : Finset (Finset ι)) (h : C.card ≤ 1) : IsBSP ρ C
  | split (C Cp Cm : Finset (Finset ι)) (g : U →ₗ[ℝ] ℝ) (hC : C = Cp ∪ Cm)
      (hp : ∀ c ∈ Cp, (∀ x ∈ c, 0 ≤ g (ρ x)) ∧ ∃ x ∈ c, g (ρ x) ≠ 0)
      (hm : ∀ c ∈ Cm, (∀ x ∈ c, g (ρ x) ≤ 0) ∧ ∃ x ∈ c, g (ρ x) ≠ 0)
      (h1 : IsBSP ρ Cp) (h2 : IsBSP ρ Cm) : IsBSP ρ C

end Defs

section StellarDefs

variable {V : Type} [LinearOrder V]

def StellarValid : Finset (Finset V) → List (Finset V × V) → Prop
  | _, [] => True
  | Δ, (τ, n) :: L => τ ∈ Δ ∧ τ.Nonempty ∧ (∀ s ∈ Δ, n ∉ s) ∧ StellarValid (stellar Δ τ n) L

end StellarDefs

section Hyp

/-- CUT-3 (`isCompleteFan_stellar_edge`, its statement word for word, universally quantified): an edge
stellar step at an edge `{a, b}` of a complete simplicial fan, with a fresh index `n` and the new ray
`al • ρ a + be • ρ b`, `al, be > 0`, gives a complete simplicial fan.  This is a theorem of another file. -/
def EdgeStepKeepsFan (U : Type*) [AddCommGroup U] [Module ℝ U] (ι : Type*) [LinearOrder ι] : Prop :=
  ∀ (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)), IsCompleteFan E ρ Φ →
    ∀ (a b n : ι), a ≠ b → ({a, b} : Finset ι) ∈ Φ → (∀ s ∈ Φ, n ∉ s) →
      ∀ (al be : ℝ), 0 < al → 0 < be →
        IsCompleteFan E (Function.update ρ n (al • ρ a + be • ρ b)) (stellar Φ {a, b} n)

end Hyp

section Cut

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι]

/-- REFINING A BSP FAMILY: replacing each member `c` of a BSP family by a BSP family `D c` of sets whose rays lie in
`coneOf ρ c` and span at least the rays of `c` (a functional vanishing on the rays of a member of `D c` vanishes on
the rays of `c`) gives a BSP family. -/
theorem IsBSP.refine {ρ : ι → U} {C : Finset (Finset ι)} (hB : IsBSP ρ C)
    (D : Finset ι → Finset (Finset ι)) (hD : ∀ c ∈ C, IsBSP ρ (D c))
    (hin : ∀ c ∈ C, ∀ d ∈ D c, ∀ x ∈ d, ρ x ∈ coneOf ρ c)
    (hspan : ∀ c ∈ C, ∀ d ∈ D c, ∀ g : U →ₗ[ℝ] ℝ, (∀ x ∈ d, g (ρ x) = 0) → ∀ x ∈ c, g (ρ x) = 0) :
    IsBSP ρ (C.biUnion D) := by
  induction hB with
  | small C hcard =>
    by_cases hE : C = ∅
    · rw [hE, Finset.biUnion_empty]
      exact IsBSP.small ∅ (by simp)
    · have hne : C.Nonempty := Finset.nonempty_of_ne_empty hE
      have hcard1 : C.card = 1 := le_antisymm hcard (Finset.one_le_card.mpr hne)
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
      have hcmem : c ∈ C := by simp [hc]
      have hbu : C.biUnion D = D c := by
        ext d
        simp only [Finset.mem_biUnion, hc, Finset.mem_singleton]
        constructor
        · rintro ⟨c', hc', hd⟩
          exact hc' ▸ hd
        · intro hd
          exact ⟨c, rfl, hd⟩
      rw [hbu]
      exact hD c hcmem
  | split C Cp Cm g hCeq hpC hmC _ _ ihP ihM =>
    have hCp : Cp ⊆ C := by
      rw [hCeq]
      exact Finset.subset_union_left
    have hCm : Cm ⊆ C := by
      rw [hCeq]
      exact Finset.subset_union_right
    have hBP := ihP (fun c hc => hD c (hCp hc)) (fun c hc => hin c (hCp hc))
      (fun c hc => hspan c (hCp hc))
    have hBM := ihM (fun c hc => hD c (hCm hc)) (fun c hc => hin c (hCm hc))
      (fun c hc => hspan c (hCm hc))
    have hunion : C.biUnion D = Cp.biUnion D ∪ Cm.biUnion D := by
      rw [hCeq, Finset.union_biUnion]
    refine IsBSP.split (C.biUnion D) (Cp.biUnion D) (Cm.biUnion D) g hunion ?_ ?_ hBP hBM
    · intro d hd
      obtain ⟨c, hc, hdD⟩ := Finset.mem_biUnion.mp hd
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨l, hl, hsum⟩ := hin c (hCp hc) d hdD x hx
        rw [hsum, map_sum]
        refine Finset.sum_nonneg ?_
        intro a ha
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg (hl a ha) ((hpC c hc).1 a ha)
      · by_contra hzero
        have hall : ∀ x ∈ d, g (ρ x) = 0 := by
          intro x hx
          by_contra hne
          exact hzero ⟨x, hx, hne⟩
        obtain ⟨x, hx, hne⟩ := (hpC c hc).2
        exact hne (hspan c (hCp hc) d hdD g hall x hx)
    · intro d hd
      obtain ⟨c, hc, hdD⟩ := Finset.mem_biUnion.mp hd
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨l, hl, hsum⟩ := hin c (hCm hc) d hdD x hx
        rw [hsum, map_sum]
        refine Finset.sum_nonpos ?_
        intro a ha
        rw [map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (hl a ha) ((hmC c hc).1 a ha)
      · by_contra hzero
        have hall : ∀ x ∈ d, g (ρ x) = 0 := by
          intro x hx
          by_contra hne
          exact hzero ⟨x, hx, hne⟩
        obtain ⟨x, hx, hne⟩ := (hmC c hc).2
        exact hne (hspan c (hCm hc) d hdD g hall x hx)

open Classical in
/-- The coordinates of `x` in the rays of `c` (chosen; unique when the rays of `c` are independent), `0` when `x` is
not a combination of them. -/
noncomputable def coordIn (ρ : ι → U) (c : Finset ι) (x : U) : ι → ℝ :=
  if h : ∃ l : ι → ℝ, (∀ a, a ∉ c → l a = 0) ∧ x = ∑ a ∈ c, l a • ρ a then Classical.choose h else 0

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

theorem IsBSP.mono {ρ : ι → U} {C C' : Finset (Finset ι)} (hB : IsBSP ρ C) (h : C' ⊆ C) : IsBSP ρ C' := by
  induction hB generalizing C' with
  | small C hcard =>
    exact IsBSP.small C' ((Finset.card_le_card h).trans hcard)
  | split C Cp Cm g hCeq hpC hmC _ _ ihP ihM =>
    have hunion : C' = (C' ∩ Cp) ∪ (C' ∩ Cm) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx
        have hxU : x ∈ Cp ∪ Cm := by
          rw [← hCeq]
          exact h hx
        rcases Finset.mem_union.mp hxU with hxp | hxm
        · exact Or.inl ⟨hx, hxp⟩
        · exact Or.inr ⟨hx, hxm⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    refine IsBSP.split C' (C' ∩ Cp) (C' ∩ Cm) g hunion ?_ ?_
      (ihP Finset.inter_subset_right) (ihM Finset.inter_subset_right)
    · intro c hc
      exact hpC c (Finset.mem_inter.mp hc).2
    · intro c hc
      exact hmC c (Finset.mem_inter.mp hc).2

open Classical

/-- `f` sends two rays to opposite strict signs. -/
def Cross (ρ : ι → U) (f : U →ₗ[ℝ] ℝ) (a b : ι) : Prop :=
  (0 < f (ρ a) ∧ f (ρ b) < 0) ∨ (0 < f (ρ b) ∧ f (ρ a) < 0)

/-- Edges of `Φ` that `f` crosses. -/
noncomputable def crossedEdges (ρ : ι → U) (Φ : Finset (Finset ι)) (f : U →ₗ[ℝ] ℝ) :
    Finset (Finset ι) :=
  Φ.filter fun e => e.card = 2 ∧ ∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧ Cross ρ f a b

/-- Every face has its rays on one closed side of `g`. -/
def OneSided (ρ : ι → U) (Φ : Finset (Finset ι)) (g : U →ₗ[ℝ] ℝ) : Prop :=
  ∀ s ∈ Φ, (∀ x ∈ s, 0 ≤ g (ρ x)) ∨ (∀ x ∈ s, g (ρ x) ≤ 0)

lemma stellarSeq_cons (Γ : Finset (Finset ι)) (p : Finset ι × ι) (L : List (Finset ι × ι)) :
    stellarSeq Γ (p :: L) = stellarSeq (stellar Γ p.1 p.2) L := rfl

lemma stellarSeq_nil (Γ : Finset (Finset ι)) : stellarSeq Γ [] = Γ := rfl

lemma stellarSeq_append (Γ : Finset (Finset ι)) (L₁ L₂ : List (Finset ι × ι)) :
    stellarSeq Γ (L₁ ++ L₂) = stellarSeq (stellarSeq Γ L₁) L₂ := by
  induction L₁ generalizing Γ with
  | nil => simp [stellarSeq_nil]
  | cons p L ih =>
    simp only [List.cons_append, stellarSeq_cons]
    exact ih _

lemma stellarValid_cons {Δ : Finset (Finset ι)} {τ : Finset ι} {n : ι} {L : List (Finset ι × ι)} :
    StellarValid Δ ((τ, n) :: L) ↔
      τ ∈ Δ ∧ τ.Nonempty ∧ (∀ s ∈ Δ, n ∉ s) ∧ StellarValid (stellar Δ τ n) L := by
  rfl

lemma stellarValid_append {Δ : Finset (Finset ι)} {L₁ L₂ : List (Finset ι × ι)}
    (h₁ : StellarValid Δ L₁) (h₂ : StellarValid (stellarSeq Δ L₁) L₂) :
    StellarValid Δ (L₁ ++ L₂) := by
  induction L₁ generalizing Δ L₂ with
  | nil => simpa [stellarSeq_nil] using h₂
  | cons p L ih =>
    rw [stellarValid_cons] at h₁
    obtain ⟨hτ, hne, hn, hL⟩ := h₁
    rw [List.cons_append, stellarValid_cons]
    exact ⟨hτ, hne, hn, ih hL (by simpa [stellarSeq_cons] using h₂)⟩

lemma cone_generator {ρ : ι → U} {c : Finset ι} {a : ι} (ha : a ∈ c) : ρ a ∈ coneOf ρ c := by
  refine ⟨fun b => if b = a then 1 else 0, ?_, ?_⟩
  · intro b hb
    by_cases h : b = a
    · simp [h]
    · simp [h]
  · rw [Finset.sum_eq_single a]
    · simp [ha, one_smul]
    · intro b hb hba
      simp [hba]
    · intro hna
      exact absurd ha hna

lemma cone_add {ρ : ι → U} {c : Finset ι} {x y : U}
    (hx : x ∈ coneOf ρ c) (hy : y ∈ coneOf ρ c) : x + y ∈ coneOf ρ c := by
  obtain ⟨lx, hlx, rfl⟩ := hx
  obtain ⟨ly, hly, rfl⟩ := hy
  refine ⟨fun a => lx a + ly a, ?_, ?_⟩
  · intro a ha
    exact add_nonneg (hlx a ha) (hly a ha)
  · simp_rw [add_smul, Finset.sum_add_distrib]

lemma cone_smul_nonneg {ρ : ι → U} {c : Finset ι} {r : ℝ} (hr : 0 ≤ r) {x : U}
    (hx : x ∈ coneOf ρ c) : r • x ∈ coneOf ρ c := by
  obtain ⟨l, hl, rfl⟩ := hx
  refine ⟨fun a => r * l a, ?_, ?_⟩
  · intro a ha
    exact mul_nonneg hr (hl a ha)
  · simp_rw [mul_smul]
    rw [Finset.smul_sum]

lemma IsBSP_of_ray_eq {ρ ρ' : ι → U} {C : Finset (Finset ι)}
    (h : ∀ c ∈ C, ∀ x ∈ c, ρ' x = ρ x) (hB : IsBSP ρ C) : IsBSP ρ' C := by
  induction hB with
  | small C hcard => exact IsBSP.small C hcard
  | split C Cp Cm g hCeq hp hm _ _ ihP ihM =>
    have hCp : Cp ⊆ C := by
      rw [hCeq]
      exact Finset.subset_union_left
    have hCm : Cm ⊆ C := by
      rw [hCeq]
      exact Finset.subset_union_right
    refine IsBSP.split C Cp Cm g hCeq ?_ ?_ (ihP fun c hc => h c (hCp hc))
      (ihM fun c hc => h c (hCm hc))
    · intro c hc
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [h c (hCp hc) x hx]
        exact (hp c hc).1 x hx
      · obtain ⟨x, hx, hne⟩ := (hp c hc).2
        refine ⟨x, hx, ?_⟩
        rw [h c (hCp hc) x hx]
        exact hne
    · intro c hc
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [h c (hCm hc) x hx]
        exact (hm c hc).1 x hx
      · obtain ⟨x, hx, hne⟩ := (hm c hc).2
        refine ⟨x, hx, ?_⟩
        rw [h c (hCm hc) x hx]
        exact hne

lemma card_pair {a b : ι} (hab : a ≠ b) : ({a, b} : Finset ι).card = 2 := by
  rw [Finset.card_insert_of_notMem, Finset.card_singleton]
  simpa [Finset.mem_singleton] using hab

lemma pair_eq_of_two {e : Finset ι} {u v : ι} (hcard : e.card = 2) (hu : u ∈ e) (hv : v ∈ e)
    (hne : u ≠ v) : e = {u, v} := by
  have hsub : ({u, v} : Finset ι) ⊆ e := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hu
    · exact hv
  have hcard' : ({u, v} : Finset ι).card = 2 := card_pair hne
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard'])).symm

lemma not_cross_of_zero {ρ : ι → U} {f : U →ₗ[ℝ] ℝ} {n x : ι} (h : f (ρ n) = 0) :
    ¬ Cross ρ f n x := by
  intro hc
  rcases hc with ⟨hp, _⟩ | ⟨_, hn⟩
  · have : (0 : ℝ) < 0 := by simpa [h] using hp
    exact lt_irrefl _ this
  · have : (0 : ℝ) < 0 := by simpa [h] using hn
    exact lt_irrefl _ this

lemma not_cross_of_zero_right {ρ : ι → U} {f : U →ₗ[ℝ] ℝ} {n x : ι} (h : f (ρ n) = 0) :
    ¬ Cross ρ f x n := by
  intro hc
  rcases hc with ⟨_, hn⟩ | ⟨hp, _⟩
  · have : (0 : ℝ) < 0 := by simpa [h] using hn
    exact lt_irrefl _ this
  · have : (0 : ℝ) < 0 := by simpa [h] using hp
    exact lt_irrefl _ this

lemma exists_oriented {ρ : ι → U} {Φ : Finset (Finset ι)} {f : U →ₗ[ℝ] ℝ} {e : Finset ι}
    (he : e ∈ crossedEdges ρ Φ f) :
    ∃ a b : ι, a ≠ b ∧ e = {a, b} ∧ e ∈ Φ ∧ 0 < f (ρ a) ∧ f (ρ b) < 0 := by
  have hem := Finset.mem_filter.mp he
  rcases hem.2.2 with ⟨a, ha, b, hb, hne, hc⟩
  have heq : e = {a, b} := pair_eq_of_two hem.2.1 ha hb hne
  rcases hc with hp | hm
  · exact ⟨a, b, hne, heq, hem.1, hp.1, hp.2⟩
  · exact ⟨b, a, hne.symm, heq.trans (Finset.pair_comm a b), hem.1, hm.1, hm.2⟩

lemma step_fan (hEdge : EdgeStepKeepsFan U ι) {E : Submodule ℝ U} {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {a b n : ι} (hab : a ≠ b)
    (he : ({a, b} : Finset ι) ∈ Φ) (hn : ∀ s ∈ Φ, n ∉ s) {al be : ℝ} (hal : 0 < al)
    (hbe : 0 < be) :
    IsCompleteFan E (Function.update ρ n (al • ρ a + be • ρ b)) (stellar Φ {a, b} n) :=
  hEdge E ρ Φ hF a b n hab he hn al be hal hbe

lemma update_cross_zero {ρ : ι → U} {f : U →ₗ[ℝ] ℝ} {a b n : ι} {al be : ℝ}
    (hal : al = -f (ρ b)) (hbe : be = f (ρ a)) :
    f (Function.update ρ n (al • ρ a + be • ρ b) n) = 0 := by
  rw [Function.update_self, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hal, hbe]
  rw [mul_comm (f (ρ a)) (f (ρ b)), neg_mul, neg_add_cancel]

lemma oneSided_step {ρ : ι → U} {Φ : Finset (Finset ι)} {g : U →ₗ[ℝ] ℝ}
    (hO : OneSided ρ Φ g) {a b n : ι} (hab : a ≠ b) (hτ : ({a, b} : Finset ι) ∈ Φ)
    (hn : ∀ s ∈ Φ, n ∉ s) {al be : ℝ} (hal : 0 ≤ al) (hbe : 0 ≤ be) :
    OneSided (Function.update ρ n (al • ρ a + be • ρ b)) (stellar Φ {a, b} n) g := by
  intro s hs
  rcases (mem_stellar Φ {a, b} n s).mp hs with ⟨hsΦ, _⟩ | ⟨α, hα, β, hβ, rfl⟩
  · have hn_s : n ∉ s := hn s hsΦ
    have hray : ∀ x ∈ s, Function.update ρ n (al • ρ a + be • ρ b) x = ρ x := by
      intro x hx
      exact Function.update_of_ne (by intro h; exact hn_s (h ▸ hx)) _ _
    rcases hO s hsΦ with hp | hm
    · left
      intro x hx
      rw [hray x hx]
      exact hp x hx
    · right
      intro x hx
      rw [hray x hx]
      exact hm x hx
  · have hface : β ∪ ({a, b} : Finset ι) ∈ Φ := (Finset.mem_filter.mp hβ).2.2
    have hαsub : α ⊆ ({a, b} : Finset ι) := (Finset.ssubset_iff_subset_ne.mp hα).1
    have hsub : α ∪ β ⊆ β ∪ ({a, b} : Finset ι) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact Finset.mem_union_right _ (hαsub hz)
      · exact Finset.mem_union_left _ hz
    rcases hO _ hface with hp | hm
    · left
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [Function.update_self, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact add_nonneg (mul_nonneg hal (hp a (Finset.mem_union_right _ (by simp))))
          (mul_nonneg hbe (hp b (Finset.mem_union_right _ (by simp [hab]))))
      · have hxn : x ≠ n := by
          intro h
          exact hn _ hface (h ▸ hsub hx)
        rw [Function.update_of_ne hxn]
        exact hp x (hsub hx)
    · right
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [Function.update_self, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hal (hm a (Finset.mem_union_right _ (by simp))))
          (mul_nonpos_of_nonneg_of_nonpos hbe (hm b (Finset.mem_union_right _ (by simp [hab]))))
      · have hxn : x ≠ n := by
          intro h
          exact hn _ hface (h ▸ hsub hx)
        rw [Function.update_of_ne hxn]
        exact hm x (hsub hx)

lemma fresh_step {Φ : Finset (Finset ι)} {a b n : ι} (hτ : ({a, b} : Finset ι) ∈ Φ)
    (hn : ∀ s ∈ Φ, n ∉ s) {fresh : ℕ → ι} (hinj : Function.Injective fresh) {k : ℕ}
    (hk : n = fresh k) (hFr : ∀ s ∈ Φ, ∀ j, k ≤ j → fresh j ∉ s) {s : Finset ι}
    (hs : s ∈ stellar Φ {a, b} n) {j : ℕ} (hj : k + 1 ≤ j) : fresh j ∉ s := by
  intro hx
  rcases (mem_stellar Φ {a, b} n s).mp hs with ⟨hsΦ, _⟩ | ⟨α, hα, β, hβ, rfl⟩
  · exact hFr s hsΦ j (le_trans (Nat.le_succ k) hj) hx
  · rcases Finset.mem_insert.mp hx with hx | hx
    · have heq : fresh j = fresh k := by rw [← hk, hx]
      have := hinj heq
      omega
    · have hface : β ∪ ({a, b} : Finset ι) ∈ Φ := (Finset.mem_filter.mp hβ).2.2
      have hαsub : α ⊆ ({a, b} : Finset ι) := (Finset.ssubset_iff_subset_ne.mp hα).1
      have hxface : fresh j ∈ β ∪ ({a, b} : Finset ι) := by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_right _ (hαsub hx)
        · exact Finset.mem_union_left _ hx
      exact hFr _ hface j (le_trans (Nat.le_succ k) hj) hxface

lemma crossed_step_card_lt {ρ : ι → U} {Φ : Finset (Finset ι)} {f : U →ₗ[ℝ] ℝ} {a b n : ι}
    (hab : a ≠ b) (hτ : ({a, b} : Finset ι) ∈ Φ) (hn : ∀ s ∈ Φ, n ∉ s)
    (hpos : 0 < f (ρ a)) (hneg : f (ρ b) < 0) {al be : ℝ} (hal : al = -f (ρ b))
    (hbe : be = f (ρ a)) :
    (crossedEdges (Function.update ρ n (al • ρ a + be • ρ b)) (stellar Φ {a, b} n) f).card <
      (crossedEdges ρ Φ f).card := by
  set ρ' := Function.update ρ n (al • ρ a + be • ρ b)
  set τ : Finset ι := {a, b}
  have hzero : f (ρ' n) = 0 := update_cross_zero hal hbe
  have hmem : τ ∈ crossedEdges ρ Φ f := by
    refine Finset.mem_filter.mpr ⟨hτ, card_pair hab, ?_⟩
    exact ⟨a, by simp [τ], b, by simp [τ, hab], hab, Or.inl ⟨hpos, hneg⟩⟩
  have hsub : crossedEdges ρ' (stellar Φ τ n) f ⊆ (crossedEdges ρ Φ f).erase τ := by
    intro e he
    have hem := Finset.mem_filter.mp he
    rcases hem.2.2 with ⟨u, hu, v, hv, hne, hc⟩
    have heq : e = {u, v} := pair_eq_of_two hem.2.1 hu hv hne
    have hnu : n ∉ e := by
      intro hn_e
      have hnu' : n = u ∨ n = v := by
        have hnmem : n ∈ ({u, v} : Finset ι) := by simpa [heq] using hn_e
        simpa [Finset.mem_insert, Finset.mem_singleton] using hnmem
      rcases hnu' with rfl | rfl
      · exact not_cross_of_zero hzero hc
      · exact not_cross_of_zero_right hzero hc
    have hold : e ∈ Φ ∧ ¬ τ ⊆ e := by
      rcases (mem_stellar Φ τ n e).mp hem.1 with h | ⟨_, _, _, _, rfl⟩
      · exact h
      · exact absurd (Finset.mem_insert_self n _) hnu
    have hray : ∀ x ∈ e, ρ' x = ρ x := by
      intro x hx
      exact Function.update_of_ne (by intro h; exact hnu (h ▸ hx)) _ _
    have hc' : Cross ρ f u v := by
      rcases hc with hp | hm
      · exact Or.inl ⟨by simpa [hray u hu] using hp.1, by simpa [hray v hv] using hp.2⟩
      · exact Or.inr ⟨by simpa [hray v hv] using hm.1, by simpa [hray u hu] using hm.2⟩
    have heold : e ∈ crossedEdges ρ Φ f := by
      refine Finset.mem_filter.mpr ⟨hold.1, hem.2.1, u, hu, v, hv, hne, hc'⟩
    refine Finset.mem_erase.mpr ⟨?_, heold⟩
    intro hτe
    exact hold.2 (by rw [hτe])
  have hcard : ((crossedEdges ρ Φ f).erase τ).card = (crossedEdges ρ Φ f).card - 1 :=
    Finset.card_erase_of_mem hmem
  have hposc : (crossedEdges ρ Φ f).card ≠ 0 := Finset.card_ne_zero_of_mem hmem
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (by rw [hcard]; exact Nat.pred_lt hposc)

lemma half_erase_eq {a b : ι} (hab : a ≠ b) {d : Finset ι} (ha : a ∈ d) (_hb : b ∈ d) :
    ({a} : Finset ι) ∪ (d \ {a, b}) = d.erase b := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · simp only [Finset.mem_singleton] at hz
      subst hz
      exact Finset.mem_erase.mpr ⟨hab, ha⟩
    · have hz1 := (Finset.mem_sdiff.mp hz).1
      have hz2 := (Finset.mem_sdiff.mp hz).2
      have hzb : z ≠ b := by
        intro hzb
        apply hz2
        simp [hzb]
      exact Finset.mem_erase.mpr ⟨hzb, hz1⟩
  · intro hz
    have hzb : z ≠ b := (Finset.mem_erase.mp hz).1
    have hz1 : z ∈ d := (Finset.mem_erase.mp hz).2
    by_cases hza : z = a
    · apply Finset.mem_union_left
      simp [hza]
    · apply Finset.mem_union_right
      refine Finset.mem_sdiff.mpr ⟨hz1, ?_⟩
      intro hzab
      rcases Finset.mem_insert.mp hzab with rfl | hzab
      · exact hza rfl
      · simp only [Finset.mem_singleton] at hzab
        exact hzb hzab

lemma half_face {Φ : Finset (Finset ι)} (hcx : IsComplex Φ) {a b n : ι} (hab : a ≠ b)
    {d : Finset ι} (hd : d ∈ Φ) (hsub : ({a, b} : Finset ι) ⊆ d) (hn : ∀ s ∈ Φ, n ∉ s) :
    insert n (d.erase b) ∈ stellar Φ {a, b} n := by
  have ha : a ∈ d := hsub (by simp)
  have hb : b ∈ d := hsub (by simp [hab])
  let α : Finset ι := {a}
  let β : Finset ι := d \ {a, b}
  have hα : α ⊂ ({a, b} : Finset ι) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨by simp [α], ?_⟩
    intro h
    have hbα : b ∈ α := by simpa [h] using
      (show b ∈ ({a, b} : Finset ι) by simp [hab])
    simp [α] at hbα
    exact hab hbα.symm
  have hβΦ : β ∈ Φ := hcx.2 d hd β Finset.sdiff_subset
  have hβu : β ∪ ({a, b} : Finset ι) = d := by
    rw [Finset.union_comm]
    simpa [β] using Finset.union_sdiff_of_subset hsub
  have hβ : β ∈ link Φ {a, b} := by
    refine Finset.mem_filter.mpr ⟨hβΦ, Finset.disjoint_sdiff.symm, ?_⟩
    rw [hβu]
    exact hd
  have heq : insert n (α ∪ β) = insert n (d.erase b) := by
    rw [show α ∪ β = d.erase b from half_erase_eq hab ha hb]
  have hmem := (mem_stellar Φ {a, b} n (insert n (α ∪ β))).mpr (Or.inr ⟨α, hα, β, hβ, rfl⟩)
  simpa [heq] using hmem

lemma old_facet_of_step {Φ : Finset (Finset ι)} {a b n : ι}
    (hn : ∀ s ∈ Φ, n ∉ s) {d : Finset ι} (hd : d ∈ facets Φ)
    (hnot : ¬ ({a, b} : Finset ι) ⊆ d) :
    d ∈ facets (stellar Φ {a, b} n) := by
  have hdΦ : d ∈ Φ := (Finset.mem_filter.mp hd).1
  have hdmax : ∀ t ∈ Φ, d ⊆ t → d = t := (Finset.mem_filter.mp hd).2
  have hdS : d ∈ stellar Φ {a, b} n := (mem_stellar Φ {a, b} n d).mpr (Or.inl ⟨hdΦ, hnot⟩)
  rw [facets]
  refine Finset.mem_filter.mpr ⟨hdS, ?_⟩
  intro t ht hdt
  rcases (mem_stellar Φ {a, b} n t).mp ht with ⟨htΦ, _⟩ | ⟨α, hα, β, hβ, rfl⟩
  · exact hdmax t htΦ hdt
  · exfalso
    have hn_d : n ∉ d := hn d hdΦ
    have hsub : d ⊆ α ∪ β := by
      intro z hz
      rcases Finset.mem_insert.mp (hdt hz) with rfl | hz'
      · exact absurd hz hn_d
      · exact hz'
    have hface : β ∪ ({a, b} : Finset ι) ∈ Φ := (Finset.mem_filter.mp hβ).2.2
    have hαsub : α ⊆ ({a, b} : Finset ι) := (Finset.ssubset_iff_subset_ne.mp hα).1
    have hdface : d ⊆ β ∪ ({a, b} : Finset ι) := by
      intro z hz
      rcases Finset.mem_union.mp (hsub hz) with hz | hz
      · exact Finset.mem_union_right _ (hαsub hz)
      · exact Finset.mem_union_left _ hz
    have heq : d = β ∪ ({a, b} : Finset ι) := hdmax _ hface hdface
    exact hnot (fun z hz => by simpa [heq] using (Finset.mem_union_right β hz))

lemma half_facet {Φ : Finset (Finset ι)} (hcx : IsComplex Φ) {a b n : ι} (hab : a ≠ b)
    (hn : ∀ s ∈ Φ, n ∉ s) {d : Finset ι} (hd : d ∈ facets Φ)
    (hsub : ({a, b} : Finset ι) ⊆ d) :
    insert n (d.erase b) ∈ facets (stellar Φ {a, b} n) := by
  have hdΦ : d ∈ Φ := (Finset.mem_filter.mp hd).1
  have hdmax : ∀ t ∈ Φ, d ⊆ t → d = t := (Finset.mem_filter.mp hd).2
  have hface := half_face hcx hab hdΦ hsub hn
  have ha : a ∈ d := hsub (by simp)
  have hb : b ∈ d := hsub (by simp [hab])
  rw [facets]
  refine Finset.mem_filter.mpr ⟨hface, ?_⟩
  intro t ht hhalf
  rcases (mem_stellar Φ {a, b} n t).mp ht with ⟨htΦ, _⟩ | ⟨α, hα, β, hβ, rfl⟩
  · exact absurd (hhalf (Finset.mem_insert_self n _)) (hn _ htΦ)
  · have hαsub : α ⊆ ({a, b} : Finset ι) := (Finset.ssubset_iff_subset_ne.mp hα).1
    have hdisj : Disjoint β ({a, b} : Finset ι) := (Finset.mem_filter.mp hβ).2.1
    have hrest : d.erase b ⊆ α ∪ β := by
      intro z hz
      rcases Finset.mem_insert.mp (hhalf (Finset.mem_insert_of_mem hz)) with hzn | hz'
      · rw [hzn] at hz
        exfalso
        exact hn d hdΦ (Finset.mem_of_subset (Finset.erase_subset b d) hz)
      · exact hz'
    have haα : a ∈ α := by
      have ha_u : a ∈ α ∪ β := hrest (Finset.mem_erase.mpr ⟨hab, ha⟩)
      rcases Finset.mem_union.mp ha_u with haα | haβ
      · exact haα
      · have hne : a ≠ a := (Finset.disjoint_iff_ne.mp hdisj) a haβ a (by simp)
        exact absurd rfl hne
    have hb_not_α : b ∉ α := by
      intro hbα
      have hτsub : ({a, b} : Finset ι) ⊆ α := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact haα
        · exact hbα
      exact (Finset.ssubset_iff_subset_ne.mp hα).2 (Finset.Subset.antisymm hαsub hτsub)
    have hαeq : α = {a} := by
      apply Finset.Subset.antisymm
      · intro z hz
        have hz' := hαsub hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl
        · simp
        · exact absurd hz hb_not_α
      · simpa using haα
    have hdiff : d \ {a, b} ⊆ β := by
      intro z hz
      have hz_e : z ∈ d.erase b := by
        have hz1 := (Finset.mem_sdiff.mp hz).1
        have hz2 := (Finset.mem_sdiff.mp hz).2
        have hzb : z ≠ b := by
          intro hzb
          apply hz2
          simp [hzb]
        exact Finset.mem_erase.mpr ⟨hzb, hz1⟩
      have hz_u := hrest hz_e
      rcases Finset.mem_union.mp hz_u with hzα | hzβ
      · rw [hαeq, Finset.mem_singleton] at hzα
        exfalso
        exact (Finset.mem_sdiff.mp hz).2 (by simp [hzα])
      · exact hzβ
    have hfaceβ : β ∪ ({a, b} : Finset ι) ∈ Φ := (Finset.mem_filter.mp hβ).2.2
    have hdsub : d ⊆ β ∪ ({a, b} : Finset ι) := by
      intro z hz
      by_cases hzτ : z ∈ ({a, b} : Finset ι)
      · exact Finset.mem_union_right _ hzτ
      · exact Finset.mem_union_left _ (hdiff (Finset.mem_sdiff.mpr ⟨hz, hzτ⟩))
    have hd_eq : d = β ∪ ({a, b} : Finset ι) := hdmax _ hfaceβ hdsub
    have hβeq : β = d \ {a, b} := by
      ext z
      constructor
      · intro hz
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · have : z ∈ d := by
            rw [hd_eq]
            exact Finset.mem_union_left _ hz
          exact this
        · intro hzτ
          exact (Finset.disjoint_iff_ne.mp hdisj) z hz z hzτ rfl
      · intro hz
        exact hdiff hz
    have hunion : α ∪ β = d.erase b := by
      rw [hαeq, hβeq]
      exact half_erase_eq hab ha hb
    rw [hunion]

lemma no_cross_oneSided {ρ : ι → U} {Φ : Finset (Finset ι)} {f : U →ₗ[ℝ] ℝ}
    (hcx : IsComplex Φ) (h0 : crossedEdges ρ Φ f = ∅) : OneSided ρ Φ f := by
  intro s hs
  by_contra hbad
  push_neg at hbad
  obtain ⟨x, hx, hxlt⟩ := hbad.1
  obtain ⟨y, hy, hygt⟩ := hbad.2
  have hxy : x ≠ y := by
    intro h
    rw [h] at hxlt
    exact lt_irrefl _ (hygt.trans hxlt)
  have hface : ({x, y} : Finset ι) ∈ Φ := by
    refine hcx.2 s hs _ ?_
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hmem : ({x, y} : Finset ι) ∈ crossedEdges ρ Φ f := by
    refine Finset.mem_filter.mpr ⟨hface, card_pair hxy, ?_⟩
    exact ⟨y, by simp, x, by simp [hxy], hxy.symm, Or.inl ⟨hygt, hxlt⟩⟩
  simp [h0] at hmem

lemma card_inter_facet {Φ : Finset (Finset ι)} {c c' : Finset ι}
    (hc : c ∈ facets Φ) (hc' : c' ∈ facets Φ) (hne : c ≠ c') :
    (c ∩ c').card < c.card := by
  have hsub : c ∩ c' ⊆ c := Finset.inter_subset_left
  have hne' : c ∩ c' ≠ c := by
    intro h
    have hsc : c ⊆ c' := by
      intro z hz
      have hz' : z ∈ c ∩ c' := by simpa [h] using hz
      exact (Finset.mem_inter.mp hz').2
    exact hne ((Finset.mem_filter.mp hc).2 c' (Finset.mem_filter.mp hc').1 hsc)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne'⟩)

lemma facet_coe_span {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ facets Φ)
    (v : E) : (v : U) ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := by
  rw [span_facet hF c hc]
  exact v.property

noncomputable def rayOn {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ facets Φ)
    (x : ι) (hx : x ∈ c) : E →ₗ[ℝ] ℝ where
  toFun v := coordIn ρ c (v : U) x
  map_add' v w := by
    exact coordIn_add (hF := hF) (hc := (Finset.mem_filter.mp hc).1)
      (hx := facet_coe_span hF hc v) (hy := facet_coe_span hF hc w) (ha := hx)
  map_smul' r v := by
    rw [Submodule.coe_smul, coordIn_smul (hF := hF) (hc := (Finset.mem_filter.mp hc).1) (r := r)
      (hx := facet_coe_span hF hc v) (ha := hx), RingHom.id_apply, smul_eq_mul]

noncomputable def rayFun {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ facets Φ)
    (x : ι) (hx : x ∈ c) : U →ₗ[ℝ] ℝ :=
  (LinearMap.exists_extend (rayOn hF hc x hx)).choose

lemma rayFun_comp {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ facets Φ)
    (x : ι) (hx : x ∈ c) :
    (rayFun hF hc x hx).comp E.subtype = rayOn hF hc x hx :=
  (LinearMap.exists_extend (rayOn hF hc x hx)).choose_spec

lemma rayFun_coe {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ facets Φ)
    (x : ι) (hx : x ∈ c) (v : E) :
    rayFun hF hc x hx (v : U) = coordIn ρ c (v : U) x := by
  have h := LinearMap.congr_fun (rayFun_comp hF hc x hx) v
  simpa [rayOn] using h

lemma coordIn_ray {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ Φ) {a x : ι} (ha : a ∈ c) (hx : x ∈ c) :
    coordIn ρ c (ρ a) x = if x = a then (1 : ℝ) else 0 := by
  have hspan : ρ a ∈ Submodule.span ℝ (ρ '' (c : Set ι)) :=
    Submodule.subset_span ⟨a, ha, rfl⟩
  have hrep : ρ a = ∑ i ∈ c, (if i = a then (1 : ℝ) else 0) • ρ i := by
    rw [Finset.sum_eq_single a]
    · simp [ha, one_smul]
    · intro i _ hia
      simp [hia]
    · intro hna
      exact absurd ha hna
  have hcoef := (coordIn_spec hF c hc (ρ a) hspan).2
    (fun i => if i = a then (1 : ℝ) else 0) hrep x hx
  exact hcoef.symm

lemma rayFun_ray {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ facets Φ)
    {x a : ι} (hx : x ∈ c) (ha : a ∈ c) :
    rayFun hF hc x hx (ρ a) = if x = a then (1 : ℝ) else 0 := by
  have haE : ρ a ∈ E := hF.2.1 c (Finset.mem_filter.mp hc).1 a ha
  rw [rayFun_coe hF hc x hx ⟨ρ a, haE⟩]
  exact coordIn_ray hF (Finset.mem_filter.mp hc).1 ha hx

lemma rayFun_cone_nonneg {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ facets Φ)
    {x : ι} (hx : x ∈ c) {y : U} (hy : y ∈ coneOf ρ c) :
    0 ≤ rayFun hF hc x hx y := by
  obtain ⟨l, hl, rfl⟩ := hy
  rw [map_sum]
  refine Finset.sum_nonneg ?_
  intro a ha
  rw [map_smul, smul_eq_mul, rayFun_ray hF hc hx ha]
  by_cases hxa : x = a
  · simp [hxa, hl a ha]
  · simp [hxa]

lemma mem_cone_of_rayFun {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ facets Φ)
    {y : U} (hy : y ∈ E) (hnn : ∀ x (hx : x ∈ c), 0 ≤ rayFun hF hc x hx y) :
    y ∈ coneOf ρ c := by
  have hspan : y ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := by
    rw [span_facet hF c hc]
    exact hy
  have hrep := (coordIn_spec hF c (Finset.mem_filter.mp hc).1 y hspan).1
  refine ⟨fun a => coordIn ρ c y a, ?_, hrep⟩
  intro a ha
  have haE : ρ a ∈ E := hF.2.1 c (Finset.mem_filter.mp hc).1 a ha
  have hcoef := rayFun_coe hF hc a ha ⟨y, hy⟩
  have hnn' := hnn a ha
  rw [hcoef] at hnn'
  exact hnn'

lemma root_unique {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ0 ρk : ι → U}
    {Φ0 Φk : Finset (Finset ι)} (h0 : IsCompleteFan E ρ0 Φ0) (hk : IsCompleteFan E ρk Φk)
    {d : Finset ι} (hd : d ∈ facets Φk) {c c' : Finset ι} (hc : c ∈ facets Φ0)
    (hc' : c' ∈ facets Φ0) (hr : ∀ x ∈ d, ρk x ∈ coneOf ρ0 c)
    (hr' : ∀ x ∈ d, ρk x ∈ coneOf ρ0 c') : c = c' := by
  by_contra hne
  have hinter := h0.2.2.2.1 c (Finset.mem_filter.mp hc).1 c' (Finset.mem_filter.mp hc').1
  let s : Finset ι := c ∩ c'
  have hboth : ∀ x ∈ d, ρk x ∈ Submodule.span ℝ (ρ0 '' (s : Set ι)) := by
    intro x hx
    have hmem : ρk x ∈ coneOf ρ0 s := by
      rw [← hinter]
      exact ⟨hr x hx, hr' x hx⟩
    exact coneOf_subset_span s hmem
  have hle : E ≤ Submodule.span ℝ (ρ0 '' (s : Set ι)) := by
    rw [← span_facet hk d hd, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hboth x hx
  have hsΦ : s ⊆ c := Finset.inter_subset_left
  have hinj : Function.Injective (fun a : s => (⟨a.1, hsΦ a.2⟩ : c)) := by
    intro a b hab
    apply Subtype.ext
    change (a : ι) = b
    exact congrArg (fun z : c => (z : ι)) hab
  have hind_s : LinearIndependent ℝ (fun a : s => ρ0 (a : ι)) :=
    (h0.2.2.1 c (Finset.mem_filter.mp hc).1).comp _ hinj
  have hrange : Set.range (fun a : s => ρ0 (a : ι)) = ρ0 '' (s : Set ι) := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have hfin : Module.finrank ℝ (Submodule.span ℝ (ρ0 '' (s : Set ι))) = s.card := by
    rw [← hrange, finrank_span_eq_card hind_s, Fintype.card_coe]
  letI : Module.Finite ℝ (Submodule.span ℝ (ρ0 '' (s : Set ι))) :=
    Module.Finite.span_of_finite ℝ ((Finset.finite_toSet s).image ρ0)
  have hmono := Submodule.finrank_mono hle
  rw [hfin, ← card_facet h0 c hc] at hmono
  exact not_lt_of_ge hmono (card_inter_facet hc hc' hne)

lemma half_facet_swap {Φ : Finset (Finset ι)} (hcx : IsComplex Φ) {a b n : ι} (hab : a ≠ b)
    (hn : ∀ s ∈ Φ, n ∉ s) {d : Finset ι} (hd : d ∈ facets Φ)
    (hsub : ({a, b} : Finset ι) ⊆ d) :
    insert n (d.erase a) ∈ facets (stellar Φ {a, b} n) := by
  have hsub' : ({b, a} : Finset ι) ⊆ d := by
    rw [← Finset.pair_comm a b]
    exact hsub
  have h := half_facet hcx hab.symm hn hd hsub'
  rw [Finset.pair_comm b a] at h
  exact h

lemma link_carrier {a b : ι} {β : Finset ι} (hdisj : Disjoint β ({a, b} : Finset ι)) :
    β = (β ∪ ({a, b} : Finset ι)) \ {a, b} := by
  ext z
  constructor
  · intro hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hz, ?_⟩
    intro hzτ
    exact (Finset.disjoint_iff_ne.mp hdisj) z hz z hzτ rfl
  · intro hz
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hz).1 with hzβ | hzτ
    · exact hzβ
    · exact absurd hzτ (Finset.mem_sdiff.mp hz).2

lemma alpha_cases {a b : ι} (hab : a ≠ b) {α : Finset ι} (hα : α ⊂ ({a, b} : Finset ι)) :
    α = ∅ ∨ α = {a} ∨ α = {b} := by
  have hsub : α ⊆ ({a, b} : Finset ι) := (Finset.ssubset_iff_subset_ne.mp hα).1
  have hne : α ≠ ({a, b} : Finset ι) := (Finset.ssubset_iff_subset_ne.mp hα).2
  by_cases ha : a ∈ α
  · by_cases hb : b ∈ α
    · exfalso
      apply hne
      apply Finset.Subset.antisymm hsub
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb
    · refine Or.inr (Or.inl ?_)
      ext z
      constructor
      · intro hz
        rcases Finset.mem_insert.mp (hsub hz) with rfl | hz'
        · simp
        · exact False.elim (hb ((Finset.mem_singleton.mp hz') ▸ hz))
      · intro hz
        simp only [Finset.mem_singleton] at hz
        subst hz
        exact ha
  · by_cases hb : b ∈ α
    · refine Or.inr (Or.inr ?_)
      ext z
      constructor
      · intro hz
        rcases Finset.mem_insert.mp (hsub hz) with rfl | hz'
        · exact absurd hz ha
        · exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp hz')
      · intro hz
        simp only [Finset.mem_singleton] at hz
        subst hz
        exact hb
    · refine Or.inl ?_
      ext z
      constructor
      · intro hz
        rcases Finset.mem_insert.mp (hsub hz) with rfl | hz'
        · exact absurd hz ha
        · exact False.elim (hb ((Finset.mem_singleton.mp hz') ▸ hz))
      · intro hz
        exact False.elim (Finset.notMem_empty z hz)

/-- A facet of an edge stellar step is an old facet missing that edge, or one half of an old facet
that contained the edge. -/
lemma facet_step_cases {Φ : Finset (Finset ι)} (hcx : IsComplex Φ) {a b n : ι} (hab : a ≠ b)
    (hn : ∀ s ∈ Φ, n ∉ s) {σ : Finset ι} (hσ : σ ∈ facets (stellar Φ {a, b} n)) :
    (σ ∈ facets Φ ∧ ¬ ({a, b} : Finset ι) ⊆ σ) ∨
      ∃ d ∈ facets Φ, ({a, b} : Finset ι) ⊆ d ∧
        (σ = insert n (d.erase b) ∨ σ = insert n (d.erase a)) := by
  classical
  rcases (mem_stellar Φ {a, b} n σ).mp (Finset.mem_filter.mp hσ).1 with ⟨hσΦ, hnot⟩ | ⟨α, hα, β, hβ, rfl⟩
  · refine Or.inl ⟨?_, hnot⟩
    rw [facets]
    refine Finset.mem_filter.mpr ⟨hσΦ, ?_⟩
    intro t ht hσt
    by_cases hτ : ({a, b} : Finset ι) ⊆ t
    · exfalso
      obtain ⟨d, hd, htd⟩ := exists_facet_superset ht
      have hτd : ({a, b} : Finset ι) ⊆ d := fun z hz => htd (hτ hz)
      by_cases hbσ : b ∈ σ
      · have haσ : a ∉ σ := by
          intro haσ
          exact hnot (by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact haσ
            · exact hbσ)
        have hhalf := half_facet_swap hcx hab hn hd hτd
        have hsubσ : σ ⊆ insert n (d.erase a) := by
          intro z hz
          have hzd : z ∈ d := htd (hσt hz)
          have hza : z ≠ a := by
            intro hza
            exact haσ (hza ▸ hz)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hzd⟩)
        have heq := (Finset.mem_filter.mp hσ).2 _ (Finset.mem_filter.mp hhalf).1 hsubσ
        exact hn σ hσΦ (heq.symm ▸ Finset.mem_insert_self n _)
      · have hhalf := half_facet hcx hab hn hd hτd
        have hsubσ : σ ⊆ insert n (d.erase b) := by
          intro z hz
          have hzd : z ∈ d := htd (hσt hz)
          have hzb : z ≠ b := by
            intro hzb
            exact hbσ (hzb ▸ hz)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzb, hzd⟩)
        have heq := (Finset.mem_filter.mp hσ).2 _ (Finset.mem_filter.mp hhalf).1 hsubσ
        exact hn σ hσΦ (heq.symm ▸ Finset.mem_insert_self n _)
    · have htS : t ∈ stellar Φ {a, b} n := (mem_stellar Φ {a, b} n t).mpr (Or.inl ⟨ht, hτ⟩)
      exact (Finset.mem_filter.mp hσ).2 t htS hσt
  · have hdisj : Disjoint β ({a, b} : Finset ι) := (Finset.mem_filter.mp hβ).2.1
    have hface : β ∪ ({a, b} : Finset ι) ∈ Φ := (Finset.mem_filter.mp hβ).2.2
    have hβeq : β = (β ∪ ({a, b} : Finset ι)) \ {a, b} := link_carrier hdisj
    have haF : a ∈ β ∪ ({a, b} : Finset ι) := Finset.mem_union_right _ (by simp)
    have hbF : b ∈ β ∪ ({a, b} : Finset ι) := Finset.mem_union_right _ (by simp [hab])
    rcases alpha_cases hab hα with hαeq | hαeq | hαeq
    · exfalso
      obtain ⟨d, hd, hfd⟩ := exists_facet_superset hface
      have hτd : ({a, b} : Finset ι) ⊆ d := fun z hz => hfd (Finset.mem_union_right _ hz)
      have hhalf := half_facet hcx hab hn hd hτd
      have hβsub : β ⊆ d.erase b := by
        intro z hz
        have hzd : z ∈ d := hfd (Finset.mem_union_left _ hz)
        have hzb : z ≠ b := by
          intro hzb
          have hbτ : b ∈ ({a, b} : Finset ι) := by simp
          exact (Finset.disjoint_iff_ne.mp hdisj) z hz b hbτ hzb
        exact Finset.mem_erase.mpr ⟨hzb, hzd⟩
      have hsubσ : insert n (α ∪ β) ⊆ insert n (d.erase b) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_insert_self _ _
        · rw [hαeq, Finset.empty_union] at hz
          exact Finset.mem_insert_of_mem (hβsub hz)
      have heq := (Finset.mem_filter.mp hσ).2 _ (Finset.mem_filter.mp hhalf).1 hsubσ
      have ha_half : a ∈ insert n (d.erase b) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab, hτd (by simp)⟩)
      have ha_not : a ∉ insert n (α ∪ β) := by
        intro ha
        rcases Finset.mem_insert.mp ha with hna | ha
        · exact hn _ hface (hna ▸ haF)
        · rw [hαeq, Finset.empty_union] at ha
          exact (Finset.disjoint_iff_ne.mp hdisj) a ha a (by simp) rfl
      exact ha_not (heq ▸ ha_half)
    · have hunion : α ∪ β = (β ∪ ({a, b} : Finset ι)).erase b := by
        have hL : ({a} : Finset ι) ∪ β =
            ({a} : Finset ι) ∪ ((β ∪ ({a, b} : Finset ι)) \ {a, b}) :=
          congrArg (fun t => ({a} : Finset ι) ∪ t) hβeq
        rw [hαeq, hL]
        exact half_erase_eq hab haF hbF
      obtain ⟨d, hd, hfd⟩ := exists_facet_superset hface
      have hτd : ({a, b} : Finset ι) ⊆ d := fun z hz => hfd (Finset.mem_union_right _ hz)
      have hhalf := half_facet hcx hab hn hd hτd
      have hsubσ : insert n (α ∪ β) ⊆ insert n (d.erase b) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_insert_self _ _
        · have hzf : z ∈ β ∪ ({a, b} : Finset ι) := by
            rw [hunion] at hz
            exact Finset.mem_of_subset (Finset.erase_subset b _) hz
          have hzd : z ∈ d := hfd hzf
          have hzb : z ≠ b := by
            rw [hunion] at hz
            exact (Finset.mem_erase.mp hz).1
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzb, hzd⟩)
      have heq := (Finset.mem_filter.mp hσ).2 _ (Finset.mem_filter.mp hhalf).1 hsubσ
      have hface_eq : β ∪ ({a, b} : Finset ι) = d := by
        by_contra hne
        have hnotsub : ¬ d ⊆ β ∪ ({a, b} : Finset ι) := by
          intro hsd
          exact hne (Finset.Subset.antisymm hfd hsd)
        have hnonempty : (d \ (β ∪ ({a, b} : Finset ι))).Nonempty := by
          rw [Finset.sdiff_nonempty]
          exact hnotsub
        obtain ⟨z, hz⟩ := hnonempty
        have hzd := (Finset.mem_sdiff.mp hz).1
        have hznot := (Finset.mem_sdiff.mp hz).2
        have hzb : z ≠ b := by
          intro hzb
          exact hznot (hzb ▸ hbF)
        have hz_half : z ∈ insert n (d.erase b) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzb, hzd⟩)
        have hz_not_σ : z ∉ insert n (α ∪ β) := by
          intro hzσ
          rcases Finset.mem_insert.mp hzσ with hzn | hzσ
          · exact hn d (Finset.mem_filter.mp hd).1 (hzn ▸ hzd)
          · rw [hunion] at hzσ
            exact hznot (Finset.mem_of_subset (Finset.erase_subset b _) hzσ)
        exact hz_not_σ (heq ▸ hz_half)
      refine Or.inr ⟨d, hd, hτd, Or.inl ?_⟩
      rw [hunion, hface_eq]
    · have hβb : β = (β ∪ ({a, b} : Finset ι)) \ {b, a} := by
        rw [← Finset.pair_comm a b]
        exact hβeq
      have hunion : α ∪ β = (β ∪ ({a, b} : Finset ι)).erase a := by
        have hL : ({b} : Finset ι) ∪ β =
            ({b} : Finset ι) ∪ ((β ∪ ({a, b} : Finset ι)) \ {b, a}) :=
          congrArg (fun t => ({b} : Finset ι) ∪ t) hβb
        rw [hαeq, hL]
        exact half_erase_eq hab.symm hbF haF
      obtain ⟨d, hd, hfd⟩ := exists_facet_superset hface
      have hτd : ({a, b} : Finset ι) ⊆ d := fun z hz => hfd (Finset.mem_union_right _ hz)
      have hhalf := half_facet_swap hcx hab hn hd hτd
      have hsubσ : insert n (α ∪ β) ⊆ insert n (d.erase a) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_insert_self _ _
        · have hzf : z ∈ β ∪ ({a, b} : Finset ι) := by
            rw [hunion] at hz
            exact Finset.mem_of_subset (Finset.erase_subset a _) hz
          have hzd : z ∈ d := hfd hzf
          have hza : z ≠ a := by
            rw [hunion] at hz
            exact (Finset.mem_erase.mp hz).1
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hzd⟩)
      have heq := (Finset.mem_filter.mp hσ).2 _ (Finset.mem_filter.mp hhalf).1 hsubσ
      have hface_eq : β ∪ ({a, b} : Finset ι) = d := by
        by_contra hne
        have hnotsub : ¬ d ⊆ β ∪ ({a, b} : Finset ι) := by
          intro hsd
          exact hne (Finset.Subset.antisymm hfd hsd)
        have hnonempty : (d \ (β ∪ ({a, b} : Finset ι))).Nonempty := by
          rw [Finset.sdiff_nonempty]
          exact hnotsub
        obtain ⟨z, hz⟩ := hnonempty
        have hzd := (Finset.mem_sdiff.mp hz).1
        have hznot := (Finset.mem_sdiff.mp hz).2
        have hza : z ≠ a := by
          intro hza
          exact hznot (hza ▸ haF)
        have hz_half : z ∈ insert n (d.erase a) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hzd⟩)
        have hz_not_σ : z ∉ insert n (α ∪ β) := by
          intro hzσ
          rcases Finset.mem_insert.mp hzσ with hzn | hzσ
          · exact hn d (Finset.mem_filter.mp hd).1 (hzn ▸ hzd)
          · rw [hunion] at hzσ
            exact hznot (Finset.mem_of_subset (Finset.erase_subset a _) hzσ)
        exact hz_not_σ (heq ▸ hz_half)
      refine Or.inr ⟨d, hd, hτd, Or.inr ?_⟩
      rw [hunion, hface_eq]

/-- Facets of the current fan whose rays lie in the cone of one original facet. -/
noncomputable def rootClass (ρ0 ρk : ι → U) (Φk : Finset (Finset ι)) (c : Finset ι) :
    Finset (Finset ι) :=
  (facets Φk).filter fun d => ∀ x ∈ d, ρk x ∈ coneOf ρ0 c

lemma rootClass_self {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ0 : ι → U}
    {Φ0 : Finset (Finset ι)} (h0 : IsCompleteFan E ρ0 Φ0) {c : Finset ι}
    (hc : c ∈ facets Φ0) : rootClass ρ0 ρ0 Φ0 c = {c} := by
  ext d
  simp only [rootClass, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro hd
    have hself : ∀ x ∈ d, ρ0 x ∈ coneOf ρ0 d := fun x hx => cone_generator hx
    exact (root_unique h0 h0 hd.1 hc hd.1 hd.2 hself).symm
  · intro hd
    subst hd
    exact ⟨hc, fun x hx => cone_generator hx⟩

lemma rootClass_bsp_init {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ0 : ι → U}
    {Φ0 : Finset (Finset ι)} (h0 : IsCompleteFan E ρ0 Φ0) {c : Finset ι}
    (hc : c ∈ facets Φ0) : IsBSP ρ0 (rootClass ρ0 ρ0 Φ0 c) := by
  rw [rootClass_self h0 hc]
  exact IsBSP.small _ (Finset.card_singleton _ ▸ le_rfl)

lemma root_exists_step {ρ0 ρ : ι → U} {Φ0 Φ : Finset (Finset ι)}
    (hEx : ∀ d ∈ facets Φ, ∃ c ∈ facets Φ0, ∀ x ∈ d, ρ x ∈ coneOf ρ0 c)
    {a b n : ι} (_hab : a ≠ b) (he : ({a, b} : Finset ι) ∈ Φ) (hn : ∀ s ∈ Φ, n ∉ s)
    {al be : ℝ} (hal : 0 ≤ al) (hbe : 0 ≤ be) {σ : Finset ι}
    (hσ : σ ∈ facets (stellar Φ {a, b} n)) :
    ∃ c ∈ facets Φ0, ∀ x ∈ σ,
      Function.update ρ n (al • ρ a + be • ρ b) x ∈ coneOf ρ0 c := by
  rcases (mem_stellar Φ {a, b} n σ).mp (Finset.mem_filter.mp hσ).1 with ⟨hσΦ, _⟩ | ⟨α, hα, β, hβ, rfl⟩
  · obtain ⟨d, hd, hsub⟩ := exists_facet_superset hσΦ
    obtain ⟨c, hc, hray⟩ := hEx d hd
    refine ⟨c, hc, ?_⟩
    intro x hx
    have hxn : x ≠ n := by
      intro h
      exact hn σ hσΦ (h ▸ hx)
    rw [Function.update_of_ne hxn]
    exact hray x (hsub hx)
  · have hface : β ∪ ({a, b} : Finset ι) ∈ Φ := (Finset.mem_filter.mp hβ).2.2
    obtain ⟨d, hd, hsub⟩ := exists_facet_superset hface
    obtain ⟨c, hc, hray⟩ := hEx d hd
    refine ⟨c, hc, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [Function.update_self]
      exact cone_add
        (cone_smul_nonneg hal (hray a (hsub (Finset.mem_union_right _ (by simp)))))
        (cone_smul_nonneg hbe (hray b (hsub (Finset.mem_union_right _ (by simp)))))
    · have hαsub : α ⊆ ({a, b} : Finset ι) := (Finset.ssubset_iff_subset_ne.mp hα).1
      have hxface : x ∈ β ∪ ({a, b} : Finset ι) := by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_right _ (hαsub hx)
        · exact Finset.mem_union_left _ hx
      have hxn : x ≠ n := by
        intro h
        exact hn _ hface (h ▸ hxface)
      rw [Function.update_of_ne hxn]
      exact hray x (hsub hxface)

/-- The image of one old facet under a single edge step. -/
def stepImage (a b n : ι) (d : Finset ι) : Finset (Finset ι) :=
  if ({a, b} : Finset ι) ⊆ d then {insert n (d.erase b), insert n (d.erase a)} else {d}

lemma halves_bsp {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {a b n : ι} (hab : a ≠ b)
    (hn : ∀ s ∈ Φ, n ∉ s) {al be : ℝ} (hal : 0 < al) (hbe : 0 < be) {d : Finset ι}
    (hd : d ∈ facets Φ) (hsub : ({a, b} : Finset ι) ⊆ d) :
    IsBSP (Function.update ρ n (al • ρ a + be • ρ b))
      {insert n (d.erase b), insert n (d.erase a)} := by
  set ρ' := Function.update ρ n (al • ρ a + be • ρ b)
  have ha : a ∈ d := hsub (by simp)
  have hb : b ∈ d := hsub (by simp)
  have hdΦ : d ∈ Φ := (Finset.mem_filter.mp hd).1
  have hna : a ≠ n := by
    intro h
    exact hn d hdΦ (h ▸ ha)
  have hnb : b ≠ n := by
    intro h
    exact hn d hdΦ (h ▸ hb)
  let fA : U →ₗ[ℝ] ℝ := rayFun hF hd a ha
  let fB : U →ₗ[ℝ] ℝ := rayFun hF hd b hb
  let g : U →ₗ[ℝ] ℝ := be • fA - al • fB
  have hg (y : U) : g y = be * fA y - al * fB y := by
    rw [show g = be • fA - al • fB from rfl, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  have hlaa : fA (ρ a) = 1 := by rw [rayFun_ray hF hd ha ha]; simp
  have hlab : fA (ρ b) = 0 := by rw [rayFun_ray hF hd ha hb, if_neg hab]
  have hlba : fB (ρ a) = 0 := by rw [rayFun_ray hF hd hb ha, if_neg hab.symm]
  have hlbb : fB (ρ b) = 1 := by rw [rayFun_ray hF hd hb hb]; simp
  have hρ (x : ι) (hx : x ≠ n) : ρ' x = ρ x := Function.update_of_ne hx _ _
  have hga : g (ρ' a) = be := by rw [hg, hρ a hna, hlaa, hlba, mul_one, mul_zero, sub_zero]
  have hgb : g (ρ' b) = -al := by rw [hg, hρ b hnb, hlab, hlbb, mul_zero, mul_one, zero_sub]
  have hgn : g (ρ' n) = 0 := by
    have hρn : ρ' n = al • ρ a + be • ρ b := Function.update_self _ _ _
    rw [hg, hρn]
    rw [map_add (f := fA), map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [map_add (f := fB), map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hlaa, hlab, hlba, hlbb, mul_one, mul_zero, add_zero, mul_zero, zero_add, mul_one,
      mul_comm be al, sub_self]
  have hgx {x : ι} (hx : x ∈ d) (hxa : x ≠ a) (hxb : x ≠ b) (hxn : x ≠ n) : g (ρ' x) = 0 := by
    rw [hg, hρ x hxn, rayFun_ray hF hd ha hx, rayFun_ray hF hd hb hx, if_neg hxa.symm,
      if_neg hxb.symm, mul_zero, mul_zero, sub_zero]
  set halfB : Finset ι := insert n (d.erase b)
  set halfA : Finset ι := insert n (d.erase a)
  have hp : ∀ x ∈ halfB, 0 ≤ g (ρ' x) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [hgn]
    · have hxd : x ∈ d := Finset.mem_of_subset (Finset.erase_subset b d) hx
      have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
      by_cases hxa : x = a
      · rw [hxa, hga]; exact le_of_lt hbe
      · have hxn : x ≠ n := by intro h; exact hn d hdΦ (h ▸ hxd)
        rw [hgx hxd hxa hxb hxn]
  have hpne : ∃ x ∈ halfB, g (ρ' x) ≠ 0 :=
    ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab, ha⟩), by rw [hga]; exact ne_of_gt hbe⟩
  have hm : ∀ x ∈ halfA, g (ρ' x) ≤ 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [hgn]
    · have hxd : x ∈ d := Finset.mem_of_subset (Finset.erase_subset a d) hx
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      by_cases hxb : x = b
      · rw [hxb, hgb]; exact neg_nonpos.mpr (le_of_lt hal)
      · have hxn : x ≠ n := by intro h; exact hn d hdΦ (h ▸ hxd)
        rw [hgx hxd hxa hxb hxn]
  have hmne : ∃ x ∈ halfA, g (ρ' x) ≠ 0 :=
    ⟨b, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      by rw [hgb]; exact ne_of_lt (neg_lt_zero.mpr hal)⟩
  refine IsBSP.split {halfB, halfA} {halfB} {halfA} g ?_ ?_ ?_
    (IsBSP.small _ (Finset.card_singleton _ ▸ le_rfl))
    (IsBSP.small _ (Finset.card_singleton _ ▸ le_rfl))
  · ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
  · intro c hc
    have hc' : c = halfB := Finset.mem_singleton.mp hc
    rw [hc']
    exact ⟨hp, hpne⟩
  · intro c hc
    have hc' : c = halfA := Finset.mem_singleton.mp hc
    rw [hc']
    exact ⟨hm, hmne⟩

lemma update_new_ray {ρ : ι → U} {a b n : ι} {al be : ℝ} (ha : a ≠ n) (hb : b ≠ n) :
    Function.update ρ n (al • ρ a + be • ρ b) n =
      al • Function.update ρ n (al • ρ a + be • ρ b) a +
      be • Function.update ρ n (al • ρ a + be • ρ b) b := by
  rw [Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]

lemma half_rays_cone {ρ : ι → U} {a b n : ι} {al be : ℝ} {d : Finset ι}
    (hna : a ≠ n) (hnb : b ≠ n) (ha : a ∈ d) (hb : b ∈ d) (hal : 0 ≤ al) (hbe : 0 ≤ be)
    {σ : Finset ι} (hσ : ∀ x ∈ σ, x = n ∨ x ∈ d) :
    ∀ x ∈ σ, Function.update ρ n (al • ρ a + be • ρ b) x ∈
      coneOf (Function.update ρ n (al • ρ a + be • ρ b)) d := by
  intro x hx
  rcases hσ x hx with rfl | hx
  · rw [update_new_ray hna hnb]
    exact cone_add (cone_smul_nonneg hal (cone_generator ha))
      (cone_smul_nonneg hbe (cone_generator hb))
  · exact cone_generator hx

lemma rootClass_step_eq {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ0 ρ : ι → U}
    {Φ0 Φ : Finset (Finset ι)} (h0 : IsCompleteFan E ρ0 Φ0) (hF : IsCompleteFan E ρ Φ)
    {a b n : ι} (hab : a ≠ b) (hn : ∀ s ∈ Φ, n ∉ s) {al be : ℝ} (hal : 0 < al) (hbe : 0 < be)
    (hF' : IsCompleteFan E (Function.update ρ n (al • ρ a + be • ρ b)) (stellar Φ {a, b} n))
    (hEx : ∀ d ∈ facets Φ, ∃ c ∈ facets Φ0, ∀ x ∈ d, ρ x ∈ coneOf ρ0 c)
    {c : Finset ι} (hc : c ∈ facets Φ0) :
    rootClass ρ0 (Function.update ρ n (al • ρ a + be • ρ b)) (stellar Φ {a, b} n) c =
      (rootClass ρ0 ρ Φ c).biUnion (stepImage a b n) := by
  set ρ' := Function.update ρ n (al • ρ a + be • ρ b)
  set Φ' := stellar Φ {a, b} n
  have hAt (x : ι) (hx : x ≠ n) : ρ' x = ρ x := by
    simpa [ρ'] using Function.update_of_ne hx (al • ρ a + be • ρ b) ρ
  have hNew : ρ' n = al • ρ a + be • ρ b := by
    simpa [ρ'] using Function.update_self n (al • ρ a + be • ρ b) ρ
  ext σ
  constructor
  · intro hσ
    have hσf : σ ∈ facets Φ' := (Finset.mem_filter.mp hσ).1
    have hσr : ∀ x ∈ σ, ρ' x ∈ coneOf ρ0 c := (Finset.mem_filter.mp hσ).2
    rcases facet_step_cases hF.1 hab hn hσf with ⟨hσold, hnot⟩ | ⟨d, hd, hsub, hhalf⟩
    · have hσR : σ ∈ rootClass ρ0 ρ Φ c := by
        refine Finset.mem_filter.mpr ⟨hσold, ?_⟩
        intro x hx
        have hxn : x ≠ n := by
          intro h
          exact hn σ (Finset.mem_filter.mp hσold).1 (h ▸ hx)
        rw [← hAt x hxn]
        exact hσr x hx
      have hmem : σ ∈ stepImage a b n σ := by
        simp only [stepImage, if_neg hnot, Finset.mem_singleton]
      exact Finset.mem_biUnion.mpr ⟨σ, hσR, hmem⟩
    · obtain ⟨c', hc', hdR⟩ := hEx d hd
      have ha : a ∈ d := hsub (Finset.mem_insert_self _ _)
      have hb : b ∈ d := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hdΦ : d ∈ Φ := (Finset.mem_filter.mp hd).1
      have hna : a ≠ n := by intro h; exact hn d hdΦ (h ▸ ha)
      have hnb : b ≠ n := by intro h; exact hn d hdΦ (h ▸ hb)
      have hcover : ∀ x ∈ σ, x = n ∨ x ∈ d := by
        intro x hx
        rcases hhalf with rfl | rfl
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_of_subset (Finset.erase_subset b d) hx)
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_of_subset (Finset.erase_subset a d) hx)
      have hσc' : ∀ x ∈ σ, ρ' x ∈ coneOf ρ0 c' := by
        intro x hx
        rcases hcover x hx with rfl | hxd
        · rw [hNew]
          exact cone_add (cone_smul_nonneg (le_of_lt hal) (hdR a ha))
            (cone_smul_nonneg (le_of_lt hbe) (hdR b hb))
        · have hxn : x ≠ n := by intro h; exact hn d hdΦ (h ▸ hxd)
          rw [hAt x hxn]
          exact hdR x hxd
      have heqc : c = c' := root_unique h0 hF' hσf hc hc' hσr hσc'
      have hdC : d ∈ rootClass ρ0 ρ Φ c := by
        refine Finset.mem_filter.mpr ⟨hd, ?_⟩
        intro x hx
        exact heqc.symm ▸ hdR x hx
      have hmem : σ ∈ stepImage a b n d := by
        have him : stepImage a b n d =
            {insert n (d.erase b), insert n (d.erase a)} := by
          simp only [stepImage, if_pos hsub]
        rw [him]
        rcases hhalf with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact Finset.mem_biUnion.mpr ⟨d, hdC, hmem⟩
  · intro hσ
    obtain ⟨d, hd, hσd⟩ := Finset.mem_biUnion.mp hσ
    have hdF : d ∈ facets Φ := (Finset.mem_filter.mp hd).1
    have hdR : ∀ x ∈ d, ρ x ∈ coneOf ρ0 c := (Finset.mem_filter.mp hd).2
    have hdΦ : d ∈ Φ := (Finset.mem_filter.mp hdF).1
    by_cases hsub : ({a, b} : Finset ι) ⊆ d
    · have ha : a ∈ d := hsub (Finset.mem_insert_self _ _)
      have hb : b ∈ d := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have him : stepImage a b n d =
          {insert n (d.erase b), insert n (d.erase a)} := by
        simp only [stepImage, if_pos hsub]
      rw [him] at hσd
      rcases Finset.mem_insert.mp hσd with rfl | hσa
      · have hfacet := half_facet hF.1 hab hn hdF hsub
        refine Finset.mem_filter.mpr ⟨hfacet, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [hNew]
          exact cone_add (cone_smul_nonneg (le_of_lt hal) (hdR a ha))
            (cone_smul_nonneg (le_of_lt hbe) (hdR b hb))
        · have hxd := Finset.mem_of_subset (Finset.erase_subset b d) hx
          have hxn : x ≠ n := by intro h; exact hn d hdΦ (h ▸ hxd)
          rw [hAt x hxn]
          exact hdR x hxd
      · have hσeq : σ = insert n (d.erase a) := Finset.mem_singleton.mp hσa
        rw [hσeq]
        have hfacet := half_facet_swap hF.1 hab hn hdF hsub
        refine Finset.mem_filter.mpr ⟨hfacet, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [hNew]
          exact cone_add (cone_smul_nonneg (le_of_lt hal) (hdR a ha))
            (cone_smul_nonneg (le_of_lt hbe) (hdR b hb))
        · have hxd := Finset.mem_of_subset (Finset.erase_subset a d) hx
          have hxn : x ≠ n := by intro h; exact hn d hdΦ (h ▸ hxd)
          rw [hAt x hxn]
          exact hdR x hxd
    · have hσeq : σ = d := by
        have him : stepImage a b n d = {d} := by simp only [stepImage, if_neg hsub]
        rw [him, Finset.mem_singleton] at hσd
        exact hσd
      rw [hσeq]
      have hfacet := old_facet_of_step hn hdF hsub
      refine Finset.mem_filter.mpr ⟨hfacet, ?_⟩
      intro x hx
      have hxn : x ≠ n := by intro h; exact hn d hdΦ (h ▸ hx)
      rw [hAt x hxn]
      exact hdR x hx

lemma bsp_stepImage {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {a b n : ι} (hab : a ≠ b)
    (hn : ∀ s ∈ Φ, n ∉ s) {al be : ℝ} (hal : 0 < al) (hbe : 0 < be) {d : Finset ι}
    (hd : d ∈ facets Φ) :
    IsBSP (Function.update ρ n (al • ρ a + be • ρ b)) (stepImage a b n d) := by
  by_cases hsub : ({a, b} : Finset ι) ⊆ d
  · have him : stepImage a b n d = {insert n (d.erase b), insert n (d.erase a)} := by
      simp only [stepImage, if_pos hsub]
    rw [him]
    exact halves_bsp hF hab hn hal hbe hd hsub
  · have him : stepImage a b n d = {d} := by
      simp only [stepImage, if_neg hsub]
    rw [him]
    exact IsBSP.small _ (Finset.card_singleton _ ▸ le_rfl)

lemma rootClass_bsp_step {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ0 ρ : ι → U}
    {Φ0 Φ : Finset (Finset ι)} (h0 : IsCompleteFan E ρ0 Φ0) (hF : IsCompleteFan E ρ Φ)
    {a b n : ι} (hab : a ≠ b) (hn : ∀ s ∈ Φ, n ∉ s) {al be : ℝ} (hal : 0 < al) (hbe : 0 < be)
    (hF' : IsCompleteFan E (Function.update ρ n (al • ρ a + be • ρ b)) (stellar Φ {a, b} n))
    (hEx : ∀ d ∈ facets Φ, ∃ c ∈ facets Φ0, ∀ x ∈ d, ρ x ∈ coneOf ρ0 c)
    {c0 : Finset ι} (hc0 : c0 ∈ facets Φ0) (hBold : IsBSP ρ (rootClass ρ0 ρ Φ c0)) :
    IsBSP (Function.update ρ n (al • ρ a + be • ρ b))
      (rootClass ρ0 (Function.update ρ n (al • ρ a + be • ρ b)) (stellar Φ {a, b} n) c0) := by
  set ρ' := Function.update ρ n (al • ρ a + be • ρ b)
  set Φ' := stellar Φ {a, b} n
  have heq : rootClass ρ0 ρ' Φ' c0 = (rootClass ρ0 ρ Φ c0).biUnion (stepImage a b n) := by
    simpa [ρ', Φ'] using rootClass_step_eq h0 hF hab hn hal hbe hF' hEx hc0
  rw [heq]
  have hOld : IsBSP ρ' (rootClass ρ0 ρ Φ c0) := by
    refine IsBSP_of_ray_eq ?_ hBold
    intro d hd x hx
    have hdΦ : d ∈ Φ := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    have hxn : x ≠ n := by intro h; exact hn d hdΦ (h ▸ hx)
    simpa [ρ'] using Function.update_of_ne hxn (al • ρ a + be • ρ b) ρ
  refine IsBSP.refine hOld (stepImage a b n) ?_ ?_ ?_
  · intro d hd
    exact bsp_stepImage hF hab hn hal hbe (Finset.mem_filter.mp hd).1
  · intro d hd σ hσ x hx
    by_cases hsub : ({a, b} : Finset ι) ⊆ d
    · have ha : a ∈ d := hsub (Finset.mem_insert_self _ _)
      have hb : b ∈ d := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hdΦ : d ∈ Φ := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
      have hna : a ≠ n := by intro h; exact hn d hdΦ (h ▸ ha)
      have hnb : b ≠ n := by intro h; exact hn d hdΦ (h ▸ hb)
      have hcover : ∀ y ∈ σ, y = n ∨ y ∈ d := by
        have him : stepImage a b n d = {insert n (d.erase b), insert n (d.erase a)} := by
          simp only [stepImage, if_pos hsub]
        rw [him] at hσ
        rcases Finset.mem_insert.mp hσ with rfl | hσa
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_of_subset (Finset.erase_subset b _) hy)
        · have hσeq : σ = insert n (d.erase a) := Finset.mem_singleton.mp hσa
          rw [hσeq]
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_of_subset (Finset.erase_subset a _) hy)
      simpa [ρ'] using half_rays_cone hna hnb ha hb (le_of_lt hal) (le_of_lt hbe) hcover x hx
    · have him : stepImage a b n d = {d} := by simp only [stepImage, if_neg hsub]
      have hσd : σ = d := by
        rw [him, Finset.mem_singleton] at hσ
        exact hσ
      rw [hσd] at hx
      exact cone_generator hx
  · intro d hd σ hσ g hg x hx
    by_cases hsub : ({a, b} : Finset ι) ⊆ d
    · have ha : a ∈ d := hsub (Finset.mem_insert_self _ _)
      have hb : b ∈ d := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hdΦ : d ∈ Φ := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
      have hna : a ≠ n := by intro h; exact hn d hdΦ (h ▸ ha)
      have hnb : b ≠ n := by intro h; exact hn d hdΦ (h ▸ hb)
      have hlin : ρ' n = al • ρ' a + be • ρ' b := by
        simpa [ρ'] using update_new_ray hna hnb
      have hsum : g (ρ' n) = al * g (ρ' a) + be * g (ρ' b) := by
        rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have him : stepImage a b n d = {insert n (d.erase b), insert n (d.erase a)} := by
        simp only [stepImage, if_pos hsub]
      rw [him] at hσ
      rcases Finset.mem_insert.mp hσ with rfl | hσa
      · by_cases hxb : x = b
        · rw [hxb]
          have hga : g (ρ' a) = 0 :=
            hg a (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab, ha⟩))
          have hgn0 : g (ρ' n) = 0 := hg n (Finset.mem_insert_self _ _)
          have hbez : be * g (ρ' b) = 0 := by
            have h := hgn0
            rw [hsum, hga, mul_zero, zero_add] at h
            exact h
          exact (mul_eq_zero.mp hbez).resolve_left (ne_of_gt hbe)
        · exact hg x (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxb, hx⟩))
      · have hσeq : σ = insert n (d.erase a) := Finset.mem_singleton.mp hσa
        rw [hσeq] at hg
        by_cases hxa : x = a
        · rw [hxa]
          have hgb : g (ρ' b) = 0 :=
            hg b (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩))
          have hgn0 : g (ρ' n) = 0 := hg n (Finset.mem_insert_self _ _)
          have halz : al * g (ρ' a) = 0 := by
            have h := hgn0
            rw [hsum, hgb, mul_zero, add_zero] at h
            exact h
          exact (mul_eq_zero.mp halz).resolve_left (ne_of_gt hal)
        · exact hg x (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxa, hx⟩))
    · have him : stepImage a b n d = {d} := by simp only [stepImage, if_neg hsub]
      have hσd : σ = d := by
        rw [him, Finset.mem_singleton] at hσ
        exact hσ
      rw [hσd] at hg
      exact hg x hx

noncomputable def allCoord {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ0 : ι → U}
    {Φ0 : Finset (Finset ι)} (h0 : IsCompleteFan E ρ0 Φ0) : List (U →ₗ[ℝ] ℝ) :=
  (facets Φ0).attach.toList.flatMap fun c =>
    c.1.attach.toList.map fun x => rayFun h0 c.2 x.1 x.2

lemma mem_allCoord {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ0 : ι → U}
    {Φ0 : Finset (Finset ι)} (h0 : IsCompleteFan E ρ0 Φ0) {c : Finset ι}
    (hc : c ∈ facets Φ0) {x : ι} (hx : x ∈ c) :
    rayFun h0 hc x hx ∈ allCoord h0 := by
  refine List.mem_flatMap.mpr ⟨⟨c, hc⟩, Finset.mem_toList.mpr (Finset.mem_attach _ ⟨c, hc⟩), ?_⟩
  refine List.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_toList.mpr (Finset.mem_attach _ ⟨x, hx⟩), rfl⟩

def SameSides (ρ : ι → U) (fs : List (U →ₗ[ℝ] ℝ)) (C : Finset (Finset ι)) : Prop :=
  ∀ g, g ∈ fs → ∀ d ∈ C, ∀ d' ∈ C,
    ((∀ x ∈ d, 0 ≤ g (ρ x)) ↔ (∀ x ∈ d', 0 ≤ g (ρ x)))

lemma coord_not_vanish {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ ρ0 : ι → U}
    {Φ Φ0 : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) (h0 : IsCompleteFan E ρ0 Φ0)
    {c : Finset ι} (hc : c ∈ facets Φ0) {a : ι} (ha : a ∈ c) {d : Finset ι}
    (hd : d ∈ facets Φ) (hall : ∀ x ∈ d, rayFun h0 hc a ha (ρ x) = 0) : False := by
  have hker : Submodule.span ℝ (ρ '' (d : Set ι)) ≤ LinearMap.ker (rayFun h0 hc a ha) := by
    refine Submodule.span_le.mpr ?_
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact LinearMap.mem_ker.mpr (hall x hx)
  have haE : ρ0 a ∈ E := h0.2.1 c (Finset.mem_filter.mp hc).1 a ha
  have hinspan : ρ0 a ∈ Submodule.span ℝ (ρ '' (d : Set ι)) := by
    rw [span_facet hF d hd]
    exact haE
  have hzero : rayFun h0 hc a ha (ρ0 a) = 0 :=
    LinearMap.mem_ker.mp (hker hinspan)
  have hone : rayFun h0 hc a ha (ρ0 a) = 1 := by
    rw [rayFun_ray h0 hc ha ha, if_pos rfl]
  exact zero_ne_one (hzero.symm.trans hone)

lemma allCoord_vanish {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ ρ0 : ι → U}
    {Φ Φ0 : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) (h0 : IsCompleteFan E ρ0 Φ0)
    {g : U →ₗ[ℝ] ℝ} (hg : g ∈ allCoord h0) {d : Finset ι} (hd : d ∈ facets Φ)
    (hall : ∀ x ∈ d, g (ρ x) = 0) : False := by
  obtain ⟨cs, _, hgmem⟩ := List.mem_flatMap.mp hg
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hgmem
  exact coord_not_vanish hF h0 cs.2 x.2 hd hall

lemma signs_leaf {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ ρ0 : ι → U}
    {Φ Φ0 : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) (h0 : IsCompleteFan E ρ0 Φ0)
    (hEx : ∀ d ∈ facets Φ, ∃ c ∈ facets Φ0, ∀ x ∈ d, ρ x ∈ coneOf ρ0 c)
    (hB : ∀ c ∈ facets Φ0, IsBSP ρ (rootClass ρ0 ρ Φ c)) {C : Finset (Finset ι)}
    (hCsub : C ⊆ facets Φ) (hSame : SameSides ρ (allCoord h0) C) : IsBSP ρ C := by
  cases Finset.eq_empty_or_nonempty C with
  | inl hE =>
    rw [hE]
    exact IsBSP.small _ (Finset.card_empty ▸ Nat.zero_le 1)
  | inr hne =>
    obtain ⟨d0, hd0⟩ := hne
    obtain ⟨c, hc, hray0⟩ := hEx d0 (hCsub hd0)
    have hsub : C ⊆ rootClass ρ0 ρ Φ c := by
      intro d hd
      refine Finset.mem_filter.mpr ⟨hCsub hd, ?_⟩
      intro z hz
      have hyE : ρ z ∈ E := hF.2.1 d (Finset.mem_filter.mp (hCsub hd)).1 z hz
      apply mem_cone_of_rayFun h0 hc hyE
      intro x hx
      have hpos0 : ∀ w ∈ d0, 0 ≤ rayFun h0 hc x hx (ρ w) :=
        fun w hw => rayFun_cone_nonneg h0 hc hx (hray0 w hw)
      have hiff := hSame _ (mem_allCoord h0 hc hx) d hd d0 hd0
      exact (hiff.mpr hpos0) z hz
    exact IsBSP.mono (hB c hc) hsub

lemma signs_aux {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ ρ0 : ι → U}
    {Φ Φ0 : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) (h0 : IsCompleteFan E ρ0 Φ0)
    (hEx : ∀ d ∈ facets Φ, ∃ c ∈ facets Φ0, ∀ x ∈ d, ρ x ∈ coneOf ρ0 c)
    (hB : ∀ c ∈ facets Φ0, IsBSP ρ (rootClass ρ0 ρ Φ c)) :
    ∀ (rest past : List (U →ₗ[ℝ] ℝ)),
      (∀ g, g ∈ past ++ rest → OneSided ρ Φ g) →
      (∀ g, g ∈ rest → g ∈ allCoord h0) →
      (∀ g, g ∈ allCoord h0 → g ∈ past ++ rest) →
      ∀ C, C ⊆ facets Φ → SameSides ρ past C → IsBSP ρ C := by
  intro rest
  refine List.rec (motive := fun rest =>
      ∀ past,
        (∀ g, g ∈ past ++ rest → OneSided ρ Φ g) →
        (∀ g, g ∈ rest → g ∈ allCoord h0) →
        (∀ g, g ∈ allCoord h0 → g ∈ past ++ rest) →
        ∀ C, C ⊆ facets Φ → SameSides ρ past C → IsBSP ρ C) ?nil ?cons rest
  · intro past _hOne _hIn hCover C hCsub hSame
    have hSameAll : SameSides ρ (allCoord h0) C := by
      intro g hg d hd d' hd'
      have hg' : g ∈ past := by simpa [List.append_nil] using hCover g hg
      exact hSame g hg' d hd d' hd'
    exact signs_leaf hF h0 hEx hB hCsub hSameAll
  · intro f fs ih past hOne hIn hCover C hCsub hSame
    let Cp := C.filter fun d => ∀ x ∈ d, 0 ≤ f (ρ x)
    let Cm := C.filter fun d => ∀ x ∈ d, f (ρ x) ≤ 0
    have hfmem : f ∈ f :: fs := by exact List.mem_cons_self
    have hfIn : f ∈ allCoord h0 := hIn f hfmem
    have hunion : C = Cp ∪ Cm := by
      ext d
      simp only [Cp, Cm, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        rcases hOne f (List.mem_append_right _ hfmem) d
          ((Finset.mem_filter.mp (hCsub hd)).1) with hp | hm
        · exact Or.inl ⟨hd, hp⟩
        · exact Or.inr ⟨hd, hm⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hnonzero {d : Finset ι} (hd : d ∈ facets Φ) (hall : ∀ x ∈ d, f (ρ x) = 0) : False :=
      allCoord_vanish hF h0 hfIn hd hall
    refine IsBSP.split C Cp Cm f hunion ?_ ?_ ?_ ?_
    · intro d hd
      refine ⟨(Finset.mem_filter.mp hd).2, ?_⟩
      by_contra hzero
      have hall : ∀ x ∈ d, f (ρ x) = 0 := by
        intro x hx
        by_contra hne
        exact hzero ⟨x, hx, hne⟩
      exact hnonzero (hCsub (Finset.mem_filter.mp hd).1) hall
    · intro d hd
      refine ⟨(Finset.mem_filter.mp hd).2, ?_⟩
      by_contra hzero
      have hall : ∀ x ∈ d, f (ρ x) = 0 := by
        intro x hx
        by_contra hne
        exact hzero ⟨x, hx, hne⟩
      exact hnonzero (hCsub (Finset.mem_filter.mp hd).1) hall
    · apply ih (past ++ [f])
      · intro g hg
        apply hOne
        simpa [List.append_assoc, List.singleton_append] using hg
      · intro g hg
        exact hIn g (List.mem_cons_of_mem f hg)
      · intro g hg
        simpa [List.append_assoc, List.singleton_append] using hCover g hg
      · intro d hd
        exact hCsub (Finset.mem_filter.mp hd).1
      · intro g hg d hd d' hd'
        have hdC : d ∈ C := (Finset.mem_filter.mp hd).1
        have hd'C : d' ∈ C := (Finset.mem_filter.mp hd').1
        rcases List.mem_append.mp hg with hg | hg
        · exact hSame g hg d hdC d' hd'C
        · rw [List.mem_singleton.mp hg]
          constructor
          · intro _
            exact (Finset.mem_filter.mp hd').2
          · intro _
            exact (Finset.mem_filter.mp hd).2
    · have hneg (d) (hd : d ∈ Cm) : ¬ ∀ x ∈ d, 0 ≤ f (ρ x) := by
        intro hp
        have hle : ∀ x ∈ d, f (ρ x) ≤ 0 := (Finset.mem_filter.mp hd).2
        have hall : ∀ x ∈ d, f (ρ x) = 0 := fun x hx => le_antisymm (hle x hx) (hp x hx)
        exact hnonzero (hCsub (Finset.mem_filter.mp hd).1) hall
      apply ih (past ++ [f])
      · intro g hg
        apply hOne
        simpa [List.append_assoc, List.singleton_append] using hg
      · intro g hg
        exact hIn g (List.mem_cons_of_mem f hg)
      · intro g hg
        simpa [List.append_assoc, List.singleton_append] using hCover g hg
      · intro d hd
        exact hCsub (Finset.mem_filter.mp hd).1
      · intro g hg d hd d' hd'
        have hdC : d ∈ C := (Finset.mem_filter.mp hd).1
        have hd'C : d' ∈ C := (Finset.mem_filter.mp hd').1
        rcases List.mem_append.mp hg with hg | hg
        · exact hSame g hg d hdC d' hd'C
        · rw [List.mem_singleton.mp hg]
          exact iff_of_false (hneg d hd) (hneg d' hd')

lemma facets_bsp_of_coords {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ0 ρ : ι → U}
    {Φ0 Φ : Finset (Finset ι)} (h0 : IsCompleteFan E ρ0 Φ0) (hF : IsCompleteFan E ρ Φ)
    (hEx : ∀ d ∈ facets Φ, ∃ c ∈ facets Φ0, ∀ x ∈ d, ρ x ∈ coneOf ρ0 c)
    (hB : ∀ c ∈ facets Φ0, IsBSP ρ (rootClass ρ0 ρ Φ c))
    (hOne : ∀ g, g ∈ allCoord h0 → OneSided ρ Φ g) : IsBSP ρ (facets Φ) :=
  signs_aux hF h0 hEx hB (allCoord h0) []
    (by intro g hg; exact hOne g (by simpa using hg))
    (fun _ hg => hg)
    (by intro g hg; simpa using hg)
    (facets Φ) (fun _ hd => hd)
    (by intro g hg; cases hg)

lemma cut_one (hEdge : EdgeStepKeepsFan U ι) {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ0 : ι → U} {Φ0 : Finset (Finset ι)} (h0 : IsCompleteFan E ρ0 Φ0) (fresh : ℕ → ι)
    (hinj : Function.Injective fresh) (hfresh0 : ∀ j, ∀ s ∈ Φ0, fresh j ∉ s) (f : U →ₗ[ℝ] ℝ) :
    ∀ (m k : ℕ) (ρk : ι → U) (Φk : Finset (Finset ι)) (L : List (Finset ι × ι)),
      (crossedEdges ρk Φk f).card = m →
      StellarValid Φ0 L → stellarSeq Φ0 L = Φk →
      (∀ s ∈ Φ0, ∀ x ∈ s, ρk x = ρ0 x) →
      IsCompleteFan E ρk Φk →
      (∀ s ∈ Φk, ∀ j, k ≤ j → fresh j ∉ s) →
      (∀ d ∈ facets Φk, ∃ c ∈ facets Φ0, ∀ x ∈ d, ρk x ∈ coneOf ρ0 c) →
      (∀ c ∈ facets Φ0, IsBSP ρk (rootClass ρ0 ρk Φk c)) →
      ∃ (k' : ℕ) (L' : List (Finset ι × ι)) (ρ' : ι → U),
        k ≤ k' ∧ StellarValid Φ0 L' ∧
        (∀ s ∈ Φ0, ∀ x ∈ s, ρ' x = ρ0 x) ∧
        IsCompleteFan E ρ' (stellarSeq Φ0 L') ∧
        (∀ s ∈ stellarSeq Φ0 L', ∀ j, k' ≤ j → fresh j ∉ s) ∧
        (∀ d ∈ facets (stellarSeq Φ0 L'), ∃ c ∈ facets Φ0, ∀ x ∈ d, ρ' x ∈ coneOf ρ0 c) ∧
        (∀ c ∈ facets Φ0, IsBSP ρ' (rootClass ρ0 ρ' (stellarSeq Φ0 L') c)) ∧
        OneSided ρ' (stellarSeq Φ0 L') f ∧
        (∀ g, OneSided ρk Φk g → OneSided ρ' (stellarSeq Φ0 L') g) := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih k ρk Φk L hm hL hseq hagree hFk hFr hEx hB
  by_cases hne : (crossedEdges ρk Φk f).Nonempty
  · obtain ⟨e, he⟩ := hne
    obtain ⟨a, b, hab, heq, heΦ, hpos, hneg⟩ := exists_oriented he
    let n : ι := fresh k
    let al : ℝ := -f (ρk b)
    let be : ℝ := f (ρk a)
    have hal : 0 < al := neg_pos.mpr hneg
    have hbe : 0 < be := hpos
    have hτ : ({a, b} : Finset ι) ∈ Φk := by
      rw [← heq]
      exact heΦ
    have hn : ∀ s ∈ Φk, n ∉ s := fun s hs => hFr s hs k le_rfl
    let ρ' : ι → U := Function.update ρk n (al • ρk a + be • ρk b)
    let Φ' : Finset (Finset ι) := stellar Φk {a, b} n
    have hlt0 : (crossedEdges ρ' Φ' f).card < (crossedEdges ρk Φk f).card :=
      crossed_step_card_lt hab hτ hn hpos hneg rfl rfl
    have hlt : (crossedEdges ρ' Φ' f).card < m := by
      rw [← hm]
      exact hlt0
    have hOneStep : StellarValid Φk [({a, b}, n)] := by
      rw [stellarValid_cons]
      exact ⟨hτ, ⟨a, Finset.mem_insert_self _ _⟩, hn, trivial⟩
    have hL' : StellarValid Φ0 (L ++ [({a, b}, n)]) :=
      stellarValid_append hL (hseq.symm ▸ hOneStep)
    have hseq' : stellarSeq Φ0 (L ++ [({a, b}, n)]) = Φ' := by
      rw [stellarSeq_append, hseq, stellarSeq_cons, stellarSeq_nil]
    have hagree' : ∀ s ∈ Φ0, ∀ x ∈ s, ρ' x = ρ0 x := by
      intro s hs x hx
      have hxn : x ≠ n := by
        intro hxn
        have hnmem : n ∈ s := by rw [← hxn]; exact hx
        exact hfresh0 k s hs hnmem
      have hρ : ρ' x = ρk x := by
        simpa [ρ'] using Function.update_of_ne hxn (al • ρk a + be • ρk b) ρk
      rw [hρ]
      exact hagree s hs x hx
    have hF' : IsCompleteFan E ρ' Φ' :=
      step_fan hEdge hFk hab hτ hn hal hbe
    have hFr' : ∀ s ∈ Φ', ∀ j, k + 1 ≤ j → fresh j ∉ s :=
      fun s hs j hj => fresh_step hτ hn hinj rfl hFr hs hj
    have hEx' : ∀ σ ∈ facets Φ', ∃ c ∈ facets Φ0, ∀ x ∈ σ, ρ' x ∈ coneOf ρ0 c :=
      fun σ hσ => root_exists_step hEx hab hτ hn (le_of_lt hal) (le_of_lt hbe) hσ
    have hB' : ∀ c ∈ facets Φ0, IsBSP ρ' (rootClass ρ0 ρ' Φ' c) :=
      fun c hc => rootClass_bsp_step h0 hFk hab hn hal hbe
        (step_fan hEdge hFk hab hτ hn hal hbe) hEx hc (hB c hc)
    obtain ⟨k', L', ρN, hle, hLN, hagreeN, hFN, hFrN, hExN, hBN, hOf, hKeep⟩ :=
      ih _ hlt (k + 1) ρ' Φ' (L ++ [({a, b}, n)]) rfl hL' hseq' hagree' hF' hFr' hEx' hB'
    refine ⟨k', L', ρN, le_trans (Nat.le_succ k) hle, hLN, hagreeN, hFN, hFrN, hExN, hBN, hOf, ?_⟩
    intro g hg
    have hOg : OneSided ρ' Φ' g :=
      oneSided_step hg hab hτ hn (le_of_lt hal) (le_of_lt hbe)
    exact hKeep g hOg
  · have hempty : crossedEdges ρk Φk f = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨k, L, ρk, le_rfl, hL, hagree, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hseq]; exact hFk
    · intro s hs j hj
      rw [hseq] at hs
      exact hFr s hs j hj
    · intro d hd
      rw [hseq] at hd
      exact hEx d hd
    · intro c hc
      rw [hseq]
      exact hB c hc
    · rw [hseq]
      exact no_cross_oneSided hFk.1 hempty
    · intro g hg
      rw [hseq]
      exact hg

lemma cut_loop (hEdge : EdgeStepKeepsFan U ι) {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ0 : ι → U} {Φ0 : Finset (Finset ι)} (h0 : IsCompleteFan E ρ0 Φ0) (fresh : ℕ → ι)
    (hinj : Function.Injective fresh) (hfresh0 : ∀ j, ∀ s ∈ Φ0, fresh j ∉ s) :
    ∀ (todo : List (U →ₗ[ℝ] ℝ)) (k : ℕ) (ρk : ι → U) (Φk : Finset (Finset ι))
      (L : List (Finset ι × ι)),
      StellarValid Φ0 L → stellarSeq Φ0 L = Φk →
      (∀ s ∈ Φ0, ∀ x ∈ s, ρk x = ρ0 x) →
      IsCompleteFan E ρk Φk →
      (∀ s ∈ Φk, ∀ j, k ≤ j → fresh j ∉ s) →
      (∀ d ∈ facets Φk, ∃ c ∈ facets Φ0, ∀ x ∈ d, ρk x ∈ coneOf ρ0 c) →
      (∀ c ∈ facets Φ0, IsBSP ρk (rootClass ρ0 ρk Φk c)) →
      ∃ (k' : ℕ) (L' : List (Finset ι × ι)) (ρ' : ι → U),
        k ≤ k' ∧ StellarValid Φ0 L' ∧
        (∀ s ∈ Φ0, ∀ x ∈ s, ρ' x = ρ0 x) ∧
        IsCompleteFan E ρ' (stellarSeq Φ0 L') ∧
        (∀ s ∈ stellarSeq Φ0 L', ∀ j, k' ≤ j → fresh j ∉ s) ∧
        (∀ d ∈ facets (stellarSeq Φ0 L'), ∃ c ∈ facets Φ0, ∀ x ∈ d, ρ' x ∈ coneOf ρ0 c) ∧
        (∀ c ∈ facets Φ0, IsBSP ρ' (rootClass ρ0 ρ' (stellarSeq Φ0 L') c)) ∧
        (∀ g, g ∈ todo → OneSided ρ' (stellarSeq Φ0 L') g) ∧
        (∀ g, OneSided ρk Φk g → OneSided ρ' (stellarSeq Φ0 L') g) := by
  intro todo
  induction todo with
  | nil =>
    intro k ρk Φk L hL hseq hagree hFk hFr hEx hB
    refine ⟨k, L, ρk, le_rfl, hL, hagree, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hseq]; exact hFk
    · intro s hs j hj
      rw [hseq] at hs
      exact hFr s hs j hj
    · intro d hd
      rw [hseq] at hd
      exact hEx d hd
    · intro c hc
      rw [hseq]
      exact hB c hc
    · intro _g hg
      cases hg
    · intro g hg
      rw [hseq]
      exact hg
  | cons f fs ih =>
    intro k ρk Φk L hL hseq hagree hFk hFr hEx hB
    obtain ⟨k1, L1, ρ1, hle1, hL1, hag1, hF1, hFr1, hEx1, hB1, hOf, hKeep⟩ :=
      cut_one hEdge h0 fresh hinj hfresh0 f (crossedEdges ρk Φk f).card k ρk Φk L rfl
        hL hseq hagree hFk hFr hEx hB
    obtain ⟨k2, L2, ρ2, hle2, hL2, hag2, hF2, hFr2, hEx2, hB2, hOfs, hKeep2⟩ :=
      ih k1 ρ1 (stellarSeq Φ0 L1) L1 hL1 rfl hag1 hF1 hFr1 hEx1 hB1
    refine ⟨k2, L2, ρ2, le_trans hle1 hle2, hL2, hag2, hF2, hFr2, hEx2, hB2, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with hgf | hg
      · rw [hgf]
        exact hKeep2 f hOf
      · exact hOfs g hg
    · intro g hg
      exact hKeep2 g (hKeep g hg)

/-- THE CUT (CUT-4): given CUT-3 (`hEdge`) and infinitely many fresh indices, a complete simplicial fan becomes,
after a valid list of edge stellar steps (new rays only at fresh indices), a complete simplicial fan whose facets
form a BSP family. -/
theorem exists_cut {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hEdge : EdgeStepKeepsFan U ι) (hF : IsCompleteFan E ρ Φ) (fresh : ℕ → ι)
    (hinj : Function.Injective fresh) (hfresh : ∀ k, ∀ s ∈ Φ, fresh k ∉ s) :
    ∃ (L : List (Finset ι × ι)) (ρ' : ι → U), StellarValid Φ L ∧
      (∀ s ∈ Φ, ∀ x ∈ s, ρ' x = ρ x) ∧ IsCompleteFan E ρ' (stellarSeq Φ L) ∧
      IsBSP ρ' (facets (stellarSeq Φ L)) := by
  have hEx0 : ∀ d ∈ facets Φ, ∃ c ∈ facets Φ, ∀ x ∈ d, ρ x ∈ coneOf ρ c :=
    fun d hd => ⟨d, hd, fun x hx => cone_generator hx⟩
  have hFr0 : ∀ s ∈ Φ, ∀ j, 0 ≤ j → fresh j ∉ s := fun s hs j _hj => hfresh j s hs
  obtain ⟨_k, L, ρ', _hk, hL, hagree, hFan, _hFr, hEx, hB, hOne, _hKeep⟩ :=
    cut_loop hEdge hF fresh hinj (fun j s hs => hfresh j s hs) (allCoord hF) 0 ρ Φ []
      trivial rfl (fun _ _ _ _ => rfl) hF hFr0 hEx0 (fun c hc => rootClass_bsp_init hF hc)
  refine ⟨L, ρ', hL, hagree, hFan, ?_⟩
  exact facets_bsp_of_coords hF hFan hEx hB hOne

end Cut

end HXT14
