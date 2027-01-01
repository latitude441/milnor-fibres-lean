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
# A binary space partition of a complete simplicial fan gives a sweep order

HAND PROOF. A complete simplicial fan in `E` is a finite complex with a ray for each vertex, such that the rays of a face are independent, two cones
meet in the cone of the common face, and the cones cover `E`.
(1) Purity (`card_facet`, `span_facet`): the rays of a facet `c` are a basis of `E`. Suppose that they do not span, let `y` be the sum of the rays of
`c` and let `w` in `E` be outside their span. One facet `c'` contains `n y + w` for infinitely many `n` (`ray_lemma`), so `y` and `w` are in the span
of `c'`, and the coordinates of `y` on `c'` are not negative. So `y` is in the cones of `c` and `c'`, hence in the cone of `c ∩ c'`; as all
coordinates of `y` on `c` are `1`, `c ⊆ c'` and `c = c'`. Then `w` is in the span of `c`, a contradiction.
(2) `IsBSP` says that the facets are separated step by step by linear forms `g`: `g ≥ 0` on the rays of one part, `g ≤ 0` on those of the other part,
and `g` is not zero on some ray of each facet. Let `p` be generic, and let the restriction set of a facet be the set of its rays with a positive
coordinate of `p`. If a set `s` contains the restriction set of `c₀` and lies in `c₀` and in a facet `c` of the other part, then `g = 0` on `s`, and
the other coordinates of `p` on `c₀` are negative. So `g(p) > 0` if `c₀` is in the negative part, and `g(p) < 0` if it is in the positive part
(`gp_pos_of_cross`, `gp_neg_of_cross`). (3) So the part on the side of `p` can be placed after the other part, and induction on the partition gives a
rank with `rk c₀ < rk c` for all such pairs (`bsp_rank`). `sweepRank_of_bsp` is this rank in the form that the sweep argument uses.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT12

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

/-- The restriction set of a facet `c` for the sweep from `p`: the rays with a positive coordinate. -/
noncomputable def restr (ρ : ι → U) (c : Finset ι) (p : U) : Finset ι :=
  c.filter (fun a => 0 < coordIn ρ c p a)

def IsSweepRank (ρ : ι → U) (Φ : Finset (Finset ι)) (p : U) (rk : Finset ι → ℕ) : Prop :=
  ∀ c ∈ facets Φ, ∀ c' ∈ facets Φ, ∀ G : Finset ι, restr ρ c p ⊆ G → G ⊆ c → ∀ v ∈ restr ρ c p,
    restr ρ c' p ⊆ G.erase v → G.erase v ⊆ c' → rk c' < rk c

inductive IsBSP (ρ : ι → U) : Finset (Finset ι) → Prop
  | small (C : Finset (Finset ι)) (h : C.card ≤ 1) : IsBSP ρ C
  | split (C Cp Cm : Finset (Finset ι)) (g : U →ₗ[ℝ] ℝ) (hC : C = Cp ∪ Cm)
      (hp : ∀ c ∈ Cp, (∀ x ∈ c, 0 ≤ g (ρ x)) ∧ ∃ x ∈ c, g (ρ x) ≠ 0)
      (hm : ∀ c ∈ Cm, (∀ x ∈ c, g (ρ x) ≤ 0) ∧ ∃ x ∈ c, g (ρ x) ≠ 0)
      (h1 : IsBSP ρ Cp) (h2 : IsBSP ρ Cm) : IsBSP ρ C

end Defs

section BSP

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

open Classical

omit [LinearOrder ι] in
lemma gp_zero_on {ρ : ι → U} {g : U →ₗ[ℝ] ℝ} {Cp Cm : Finset (Finset ι)}
    (hp : ∀ c ∈ Cp, (∀ x ∈ c, 0 ≤ g (ρ x)) ∧ ∃ x ∈ c, g (ρ x) ≠ 0)
    (hm : ∀ c ∈ Cm, (∀ x ∈ c, g (ρ x) ≤ 0) ∧ ∃ x ∈ c, g (ρ x) ≠ 0)
    {c0 c : Finset ι} (hc0 : c0 ∈ Cm) (hc : c ∈ Cp) {s : Finset ι}
    (hs0 : s ⊆ c0) (hsc : s ⊆ c) {x : ι} (hx : x ∈ s) : g (ρ x) = 0 := by
  exact le_antisymm ((hm c0 hc0).1 x (hs0 hx)) ((hp c hc).1 x (hsc hx))

omit [LinearOrder ι] in
lemma parts_disjoint {ρ : ι → U} {g : U →ₗ[ℝ] ℝ} {Cp Cm : Finset (Finset ι)}
    (hp : ∀ c ∈ Cp, (∀ x ∈ c, 0 ≤ g (ρ x)) ∧ ∃ x ∈ c, g (ρ x) ≠ 0)
    (hm : ∀ c ∈ Cm, (∀ x ∈ c, g (ρ x) ≤ 0) ∧ ∃ x ∈ c, g (ρ x) ≠ 0) :
    Disjoint Cp Cm := by
  rw [Finset.disjoint_left]
  intro c hcp hcm
  obtain ⟨x, hx, hne⟩ := (hp c hcp).2
  exact hne (le_antisymm ((hm c hcm).1 x hx) ((hp c hcp).1 x hx))

lemma coord_neg_off {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} {p : U}
    (hp : IsGeneric E ρ Φ p) {c0 : Finset ι} (hc0 : c0 ∈ facets Φ) {s : Finset ι}
    (hsr : restr ρ c0 p ⊆ s) {a : ι} (ha : a ∈ c0) (has : a ∉ s) :
    coordIn ρ c0 p a < 0 := by
  have hne0 : coordIn ρ c0 p a ≠ 0 := hp.2 c0 hc0 a ha
  have hnpos : ¬ 0 < coordIn ρ c0 p a := by
    intro hpos
    exact has (hsr (Finset.mem_filter.mpr ⟨ha, hpos⟩))
  exact lt_of_le_of_ne (not_lt.mp hnpos) hne0

lemma gp_as_sum {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) (g : U →ₗ[ℝ] ℝ) {c0 : Finset ι} (hc0 : c0 ∈ facets Φ) {p : U}
    (hpE : p ∈ E) : g p = ∑ a ∈ c0, coordIn ρ c0 p a * g (ρ a) := by
  have hc0Φ : c0 ∈ Φ := Finset.mem_of_subset (Finset.filter_subset _ Φ) hc0
  have hmem : p ∈ Submodule.span ℝ (ρ '' (c0 : Set ι)) := by
    rw [span_facet hF c0 hc0]
    exact hpE
  have hrep : p = ∑ a ∈ c0, coordIn ρ c0 p a • ρ a := (coordIn_spec hF c0 hc0Φ p hmem).1
  calc g p = g (∑ a ∈ c0, coordIn ρ c0 p a • ρ a) := by conv_lhs => rw [hrep]
    _ = ∑ a ∈ c0, g (coordIn ρ c0 p a • ρ a) := by rw [map_sum]
    _ = ∑ a ∈ c0, coordIn ρ c0 p a * g (ρ a) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [map_smul, smul_eq_mul]

lemma gp_pos_of_cross {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {p : U} (hp : IsGeneric E ρ Φ p)
    {Cp Cm : Finset (Finset ι)} {g : U →ₗ[ℝ] ℝ}
    (hpC : ∀ c ∈ Cp, (∀ x ∈ c, 0 ≤ g (ρ x)) ∧ ∃ x ∈ c, g (ρ x) ≠ 0)
    (hmC : ∀ c ∈ Cm, (∀ x ∈ c, g (ρ x) ≤ 0) ∧ ∃ x ∈ c, g (ρ x) ≠ 0)
    {c0 c : Finset ι} (hc0f : c0 ∈ facets Φ) (hc0 : c0 ∈ Cm) (hc : c ∈ Cp) {s : Finset ι}
    (hsr : restr ρ c0 p ⊆ s) (hs0 : s ⊆ c0) (hsc : s ⊆ c) : 0 < g p := by
  have hsum := gp_as_sum hF g hc0f hp.1
  have htail : g p = ∑ a ∈ c0 \ s, coordIn ρ c0 p a * g (ρ a) := by
    rw [hsum]
    symm
    refine Finset.sum_subset Finset.sdiff_subset ?_
    intro a ha hnot
    have has : a ∈ s := by
      by_contra hnas
      exact hnot (Finset.mem_sdiff.mpr ⟨ha, hnas⟩)
    rw [gp_zero_on hpC hmC hc0 hc hs0 hsc has, mul_zero]
  rw [htail]
  refine Finset.sum_pos' ?_ ?_
  · intro a ha
    have ha0 : a ∈ c0 := (Finset.mem_sdiff.mp ha).1
    have has : a ∉ s := (Finset.mem_sdiff.mp ha).2
    exact mul_nonneg_of_nonpos_of_nonpos (coord_neg_off hp hc0f hsr ha0 has).le
      ((hmC c0 hc0).1 a ha0)
  · obtain ⟨x, hx, hne⟩ := (hmC c0 hc0).2
    have hxnot : x ∉ s := by
      intro hxs
      exact hne (gp_zero_on hpC hmC hc0 hc hs0 hsc hxs)
    refine ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxnot⟩, ?_⟩
    exact mul_pos_of_neg_of_neg (coord_neg_off hp hc0f hsr hx hxnot)
      (lt_of_le_of_ne ((hmC c0 hc0).1 x hx) hne)

lemma gp_neg_of_cross {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {p : U} (hp : IsGeneric E ρ Φ p)
    {Cp Cm : Finset (Finset ι)} {g : U →ₗ[ℝ] ℝ}
    (hpC : ∀ c ∈ Cp, (∀ x ∈ c, 0 ≤ g (ρ x)) ∧ ∃ x ∈ c, g (ρ x) ≠ 0)
    (hmC : ∀ c ∈ Cm, (∀ x ∈ c, g (ρ x) ≤ 0) ∧ ∃ x ∈ c, g (ρ x) ≠ 0)
    {c0 c : Finset ι} (hc0f : c0 ∈ facets Φ) (hc0 : c0 ∈ Cp) (hc : c ∈ Cm) {s : Finset ι}
    (hsr : restr ρ c0 p ⊆ s) (hs0 : s ⊆ c0) (hsc : s ⊆ c) : g p < 0 := by
  have hsum := gp_as_sum hF g hc0f hp.1
  have htail : g p = ∑ a ∈ c0 \ s, coordIn ρ c0 p a * g (ρ a) := by
    rw [hsum]
    symm
    refine Finset.sum_subset Finset.sdiff_subset ?_
    intro a ha hnot
    have has : a ∈ s := by
      by_contra hnas
      exact hnot (Finset.mem_sdiff.mpr ⟨ha, hnas⟩)
    rw [gp_zero_on hpC hmC hc hc0 hsc hs0 has, mul_zero]
  rw [htail]
  have hpos : 0 < ∑ a ∈ c0 \ s, -(coordIn ρ c0 p a * g (ρ a)) := by
    refine Finset.sum_pos' ?_ ?_
    · intro a ha
      have ha0 : a ∈ c0 := (Finset.mem_sdiff.mp ha).1
      have has : a ∉ s := (Finset.mem_sdiff.mp ha).2
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (coord_neg_off hp hc0f hsr ha0 has).le
        ((hpC c0 hc0).1 a ha0))
    · obtain ⟨x, hx, hne⟩ := (hpC c0 hc0).2
      have hxnot : x ∉ s := by
        intro hxs
        exact hne (gp_zero_on hpC hmC hc hc0 hsc hs0 hxs)
      refine ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxnot⟩, ?_⟩
      exact neg_pos.mpr (mul_neg_of_neg_of_pos (coord_neg_off hp hc0f hsr hx hxnot)
        (lt_of_le_of_ne ((hpC c0 hc0).1 x hx) hne.symm))
  rw [Finset.sum_neg_distrib] at hpos
  exact neg_pos.mp hpos

lemma bsp_rank {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {C : Finset (Finset ι)} (hCf : C ⊆ facets Φ) (hB : IsBSP ρ C)
    {p : U} (hp : IsGeneric E ρ Φ p) :
    ∃ rk : Finset ι → ℕ, (∀ c ∈ C, rk c < C.card) ∧
      ∀ c0 ∈ C, ∀ c ∈ C, c ≠ c0 → ∀ s : Finset ι,
        restr ρ c0 p ⊆ s → s ⊆ c0 → s ⊆ c → rk c0 < rk c := by
  induction hB with
  | small C hcard =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro c hc
      exact Finset.card_pos.mpr ⟨c, hc⟩
    · intro c0 hc0 c hc hne _ _ _ _
      exact absurd ((Finset.card_le_one.mp hcard) c0 hc0 c hc) hne.symm
  | split C Cp Cm g hCeq hpC hmC _ _ ihP ihM =>
    have hCpSub : Cp ⊆ facets Φ := fun c hc => hCf (hCeq.symm ▸ Finset.mem_union_left Cm hc)
    have hCmSub : Cm ⊆ facets Φ := fun c hc => hCf (hCeq.symm ▸ Finset.mem_union_right Cp hc)
    obtain ⟨rkP, hPcard, hPlt⟩ := ihP hCpSub
    obtain ⟨rkM, hMcard, hMlt⟩ := ihM hCmSub
    have hdis : Disjoint Cp Cm := parts_disjoint hpC hmC
    have hcard : C.card = Cp.card + Cm.card := by
      rw [hCeq]
      exact Finset.card_union_of_disjoint hdis
    by_cases hgp : 0 ≤ g p
    · let rk : Finset ι → ℕ := fun c => if c ∈ Cp then rkP c + Cm.card else rkM c
      refine ⟨rk, ?_, ?_⟩
      · intro c hc
        have hcU : c ∈ Cp ∪ Cm := hCeq ▸ hc
        rcases Finset.mem_union.mp hcU with hcp | hcm
        · rw [show rk c = rkP c + Cm.card from ite_eq_left hcp]
          rw [hcard]
          exact Nat.add_lt_add_right (hPcard c hcp) Cm.card
        · have hnot : c ∉ Cp := Finset.disjoint_right.mp hdis hcm
          rw [show rk c = rkM c from ite_eq_right hnot]
          rw [hcard]
          exact lt_of_lt_of_le (hMcard c hcm) (Nat.le_add_left Cm.card Cp.card)
      · intro c0 hc0 c hc hne s hsr hs0 hsc
        have hc0U : c0 ∈ Cp ∪ Cm := hCeq ▸ hc0
        have hcU : c ∈ Cp ∪ Cm := hCeq ▸ hc
        rcases Finset.mem_union.mp hc0U with hc0p | hc0m
        · rcases Finset.mem_union.mp hcU with hcp | hcm
          · rw [show rk c0 = rkP c0 + Cm.card from ite_eq_left hc0p,
              show rk c = rkP c + Cm.card from ite_eq_left hcp]
            exact Nat.add_lt_add_right (hPlt c0 hc0p c hcp hne s hsr hs0 hsc) Cm.card
          · exact absurd (gp_neg_of_cross hF hp hpC hmC (hCf hc0) hc0p hcm hsr hs0 hsc)
              (not_lt.mpr hgp)
        · have hnot0 : c0 ∉ Cp := Finset.disjoint_right.mp hdis hc0m
          rcases Finset.mem_union.mp hcU with hcp | hcm
          · rw [show rk c0 = rkM c0 from ite_eq_right hnot0,
              show rk c = rkP c + Cm.card from ite_eq_left hcp]
            exact lt_of_lt_of_le (hMcard c0 hc0m) (Nat.le_add_left Cm.card (rkP c))
          · have hnot : c ∉ Cp := Finset.disjoint_right.mp hdis hcm
            rw [show rk c0 = rkM c0 from ite_eq_right hnot0, show rk c = rkM c from ite_eq_right hnot]
            exact hMlt c0 hc0m c hcm hne s hsr hs0 hsc
    · have hgp' : g p < 0 := not_le.mp hgp
      let rk : Finset ι → ℕ := fun c => if c ∈ Cm then rkM c + Cp.card else rkP c
      refine ⟨rk, ?_, ?_⟩
      · intro c hc
        have hcU : c ∈ Cp ∪ Cm := hCeq ▸ hc
        rcases Finset.mem_union.mp hcU with hcp | hcm
        · have hnot : c ∉ Cm := Finset.disjoint_left.mp hdis hcp
          rw [show rk c = rkP c from ite_eq_right hnot]
          rw [hcard]
          exact lt_of_lt_of_le (hPcard c hcp) (Nat.le_add_right Cp.card Cm.card)
        · rw [show rk c = rkM c + Cp.card from ite_eq_left hcm, hcard, Nat.add_comm Cp.card Cm.card]
          exact Nat.add_lt_add_right (hMcard c hcm) Cp.card
      · intro c0 hc0 c hc hne s hsr hs0 hsc
        have hc0U : c0 ∈ Cp ∪ Cm := hCeq ▸ hc0
        have hcU : c ∈ Cp ∪ Cm := hCeq ▸ hc
        rcases Finset.mem_union.mp hc0U with hc0p | hc0m
        · have hnot0 : c0 ∉ Cm := Finset.disjoint_left.mp hdis hc0p
          rcases Finset.mem_union.mp hcU with hcp | hcm
          · have hnot : c ∉ Cm := Finset.disjoint_left.mp hdis hcp
            rw [show rk c0 = rkP c0 from ite_eq_right hnot0, show rk c = rkP c from ite_eq_right hnot]
            exact hPlt c0 hc0p c hcp hne s hsr hs0 hsc
          · rw [show rk c0 = rkP c0 from ite_eq_right hnot0,
              show rk c = rkM c + Cp.card from ite_eq_left hcm]
            exact lt_of_lt_of_le (hPcard c0 hc0p) (Nat.le_add_left Cp.card (rkM c))
        · rcases Finset.mem_union.mp hcU with hcp | hcm
          · exact absurd (gp_pos_of_cross hF hp hpC hmC (hCf hc0) hc0m hcp hsr hs0 hsc)
              (not_lt_of_gt hgp')
          · rw [show rk c0 = rkM c0 + Cp.card from ite_eq_left hc0m,
              show rk c = rkM c + Cp.card from ite_eq_left hcm]
            exact Nat.add_lt_add_right (hMlt c0 hc0m c hcm hne s hsr hs0 hsc) Cp.card

/-- BSP -> SWEEP RANK: if the facets of a complete simplicial fan form a BSP family, every generic point has a
sweep rank. -/
theorem sweepRank_of_bsp {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) (hB : IsBSP ρ (facets Φ)) {p : U} (hp : IsGeneric E ρ Φ p) :
    ∃ rk : Finset ι → ℕ, IsSweepRank ρ Φ p rk := by
  obtain ⟨rk, -, hlt⟩ := bsp_rank hF (Finset.Subset.refl _) hB hp
  refine ⟨rk, ?_⟩
  intro c hc c' hc' G hGc hG v hv hres hsub
  have hne : c ≠ c' := by
    intro heq
    have hv' : v ∈ restr ρ c' p := by simpa [heq] using hv
    exact Finset.notMem_erase v G (hres hv')
  exact hlt c' hc' c hc hne (G.erase v) hres hsub
    (fun x hx => hG (Finset.mem_of_mem_erase hx))

end BSP

end HXT12
