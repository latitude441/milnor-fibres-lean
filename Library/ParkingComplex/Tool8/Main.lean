/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step10.Stellar
public import Library.ParkingComplex.Step11.Iso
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
public import Mathlib.Data.Fintype.Sets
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
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# A generic sweep of a complete simplicial fan gives a homology sphere

HAND PROOF. Let `Φ` be a complete simplicial fan in a space `E` of finite dimension, given by its
rays and by the finite complex of the sets of rays of its cones. A point `p` of `E` is generic if it
has no zero coordinate in the rays of any facet. The restriction set of a facet is the set of its
rays with a positive coordinate of `p`.

(1) `ray_lemma`: for `y, w ∈ E` infinitely many of the points `n y + w` are in the cone of one
facet, because there are finitely many cones and they cover `E`.

(2) `card_facet`, `span_facet`: each facet has `dim E` rays, and they are a basis of `E`. If a facet
`c` had fewer rays, take `w ∈ E` outside its span, let `y` be the sum of its rays, and take the
facet `c'` of (1). The differences of the points show that `y`, and then `w`, is in the span of
`c'`, and for large `n` the coordinates of `n y + w ≥ 0` give that `y` is in the cone of `c'`. Two
cones meet in the cone of the common rays, so by the uniqueness of coordinates `c ⊆ c'`, so `c =
c'`, and `w` is in the span of `c`, a contradiction.

(3) `existsUnique_top`: for a generic `q` and a face `τ` exactly one facet contains `τ` and has
positive coordinates of `q` outside `τ`. For the existence use (1) with `y` the sum of the rays of
`τ` and `w = q`; as in (2) the facet contains `τ`, and outside `τ` the coordinates of `n y + q` are
those of `q`. For the uniqueness take a large `N`: the point `N y + q` has positive coordinates in
both facets, so it is inside both cones, and the facets are equal.

(4) `sweep_cover_unique`: use (3) for `-p`. Each face `σ` is in exactly one interval from the
restriction set of a facet to the facet. With (3) for `p`, exactly one facet above `τ` has all its
rays outside `τ` in its restriction set (`sweep_top_card`).

(5) `shellingPartition_link`, `isHomologySphere_of_shellingPartition`: a partition into intervals
with a rank that decreases when one removes a ray of the restriction set restricts to a partition of
the link of each face. It gives an acyclic matching whose critical faces are the facets that are
equal to their restriction set. In each link there is exactly one, and it has the full size. So the
reduced homology of the link of `τ` is `ℤ` in the degree `dim E - 1 - |τ|` and `0` in the other
degrees. The matching and its homology are results of other files.

(6) `sweepFanSphere`: with a rank function for the sweep (a hypothesis), (4) and (5) show that `Φ`
is a homology sphere of dimension `dim E - 1`. The case of an infinite set of indices is reduced to
the finite set of the rays that occur in `Φ`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT8

open F1 F2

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

/-- Generic points exist. -/
lemma coord_nonneg_of_cone {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ Φ)
    (hspan : Submodule.span ℝ (ρ '' (c : Set ι)) = E) {x : U} (hxE : x ∈ E)
    (hx : x ∈ coneOf ρ c) {a : ι} (ha : a ∈ c) : 0 ≤ coordIn ρ c x a := by
  obtain ⟨l, hl, hlsum⟩ := hx
  have hxspan : x ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := by
    rw [hspan]
    exact hxE
  have h := (coordIn_spec hF c hc x hxspan).2 l hlsum a ha
  rw [← h]
  exact hl a ha

lemma coord_sum_one {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {c τ : Finset ι} (hc : c ∈ Φ) (hsub : τ ⊆ c) {a : ι}
    (ha : a ∈ c) : coordIn ρ c (∑ i ∈ τ, ρ i) a = if a ∈ τ then 1 else 0 := by
  have hy : (∑ i ∈ τ, ρ i) ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := by
    refine Submodule.sum_mem _ ?_
    intro i hi
    exact Submodule.subset_span ⟨i, hsub hi, rfl⟩
  let l : ι → ℝ := fun i => if i ∈ τ then 1 else 0
  have hrepr : ∑ i ∈ τ, ρ i = ∑ i ∈ c, l i • ρ i := by
    have hleft : ∑ i ∈ τ, ρ i = ∑ i ∈ τ, l i • ρ i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp [l, hi, one_smul]
    rw [hleft]
    refine Finset.sum_subset hsub ?_
    intro i _ hnot
    simp [l, hnot, zero_smul]
  have h := (coordIn_spec hF c hc _ hy).2 l hrepr a ha
  simpa [l] using h.symm

lemma coordIn_neg {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ Φ) {x : U}
    (hx : x ∈ Submodule.span ℝ (ρ '' (c : Set ι))) {a : ι} (ha : a ∈ c) :
    coordIn ρ c (-x) a = -coordIn ρ c x a := by
  have h := coordIn_smul (hF := hF) (hc := hc) (r := (-1 : ℝ)) (hx := hx) (ha := ha)
  simpa [neg_one_smul] using h

lemma isGeneric_neg {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {p : U} (hp : IsGeneric E ρ Φ p) :
    IsGeneric E ρ Φ (-p) := by
  refine ⟨Submodule.neg_mem E hp.1, ?_⟩
  intro c hc a ha
  have hcΦ : c ∈ Φ := (Finset.mem_filter.mp hc).1
  have hspan := span_facet hF c hc
  have hp_span : p ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := by
    rw [hspan]
    exact hp.1
  rw [coordIn_neg (hF := hF) (hc := hcΦ) (hx := hp_span) (ha := ha)]
  exact neg_ne_zero.mpr (hp.2 c hc a ha)

/-- THE TOP FACET OF A FACE: for a generic `q` and a face `τ`, exactly one facet above `τ` has all its coordinates
of `q` outside `τ` positive. -/
theorem existsUnique_top {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {q : U} (hq : IsGeneric E ρ Φ q) (τ : Finset ι) (hτ : τ ∈ Φ) :
    ∃! c, c ∈ facets Φ ∧ τ ⊆ c ∧ ∀ b ∈ c, b ∉ τ → 0 < coordIn ρ c q b := by
  have hFan := hF
  obtain ⟨_, hE, hind, hfan, _⟩ := hFan
  let y : U := ∑ a ∈ τ, ρ a
  have hyE : y ∈ E := Submodule.sum_mem _ fun a ha => hE τ hτ a ha
  have hy_cone : y ∈ coneOf ρ τ := by
    refine ⟨fun _ => (1 : ℝ), ?_, ?_⟩
    · intro _ _
      exact zero_le_one
    · simp [y, one_smul]
  obtain ⟨c, hc, hinf⟩ := ray_lemma hF y q hyE hq.1
  have hcΦ : c ∈ Φ := (Finset.mem_filter.mp hc).1
  have hspan := span_facet hF c hc
  have hy_span : y ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := by
    rw [hspan]
    exact hyE
  have hq_span : q ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := by
    rw [hspan]
    exact hq.1
  have hy_ge : ∀ a ∈ c, 0 ≤ coordIn ρ c y a := by
    intro a ha
    by_contra hlt
    have hneg : coordIn ρ c y a < 0 := lt_of_not_ge hlt
    let cy : ℝ := coordIn ρ c y a
    let cq : ℝ := coordIn ρ c q a
    obtain ⟨N, hN⟩ := exists_nat_gt ((-cq) / cy)
    have hsub : {n : ℕ | (n : ℝ) • y + q ∈ coneOf ρ c} ⊆ (Finset.range N : Set ℕ) := by
      intro n hn
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hleN : N ≤ n := not_lt.mp hge
      have hltn : (-cq) / cy < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hleN)
      have hmul : (n : ℝ) * cy < -cq := by
        have := mul_lt_mul_of_neg_right hltn hneg
        rwa [div_mul_cancel₀ _ (ne_of_lt hneg)] at this
      have hnE : (n : ℝ) • y ∈ Submodule.span ℝ (ρ '' (c : Set ι)) :=
        Submodule.smul_mem _ _ hy_span
      have hcoord : coordIn ρ c ((n : ℝ) • y + q) a = (n : ℝ) * cy + cq := by
        rw [coordIn_add (hF := hF) (hc := hcΦ) (hx := hnE) (hy := hq_span) (ha := ha),
          coordIn_smul (hF := hF) (hc := hcΦ) (r := (n : ℝ)) (hx := hy_span) (ha := ha)]
      have hmem : (n : ℝ) • y + q ∈ coneOf ρ c := by simpa using hn
      have hnn := coord_nonneg_of_cone hF hcΦ hspan
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hyE) hq.1) hmem ha
      rw [hcoord] at hnn
      linarith
    exact hinf ((Finset.finite_toSet (Finset.range N)).subset hsub)
  have hy_c : y ∈ coneOf ρ c := by
    refine ⟨coordIn ρ c y, hy_ge, (coordIn_spec hF c hcΦ y hy_span).1⟩
  have hy_inter : y ∈ coneOf ρ (τ ∩ c) := by
    rw [← hfan τ hτ c hcΦ]
    exact ⟨hy_cone, hy_c⟩
  obtain ⟨l, _, hlsum⟩ := hy_inter
  let lτ : ι → ℝ := fun i => if i ∈ τ ∩ c then l i else 0
  have hrepr : y = ∑ i ∈ τ, lτ i • ρ i := by
    have hagree : ∑ i ∈ τ ∩ c, l i • ρ i = ∑ i ∈ τ ∩ c, lτ i • ρ i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp only [lτ, ite_eq_left hi]
    rw [hlsum, hagree]
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro i _ hnot
    simp only [lτ, ite_eq_right hnot, zero_smul]
  have hones : y = ∑ i ∈ τ, (1 : ℝ) • ρ i := by simp [y, one_smul]
  have hτc : τ ⊆ c := by
    intro a ha
    by_contra hna
    have hnotin : ¬ a ∈ τ ∩ c := fun h => hna (Finset.mem_inter.mp h).2
    have hcoef := coeff_unique (hind τ hτ) hones hrepr ha
    have hzero : lτ a = 0 := by simp only [lτ, ite_eq_right hnotin]
    rw [hzero] at hcoef
    exact absurd hcoef one_ne_zero
  have hq_pos : ∀ b ∈ c, b ∉ τ → 0 < coordIn ρ c q b := by
    intro b hb hnb
    obtain ⟨n, hn⟩ := hinf.nonempty
    have hmem : (n : ℝ) • y + q ∈ coneOf ρ c := by simpa using hn
    have hy0 : coordIn ρ c y b = 0 := by
      rw [coord_sum_one hF hcΦ hτc hb, ite_eq_right hnb]
    have hnE : (n : ℝ) • y ∈ Submodule.span ℝ (ρ '' (c : Set ι)) :=
      Submodule.smul_mem _ _ hy_span
    have hnn := coord_nonneg_of_cone hF hcΦ hspan
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hyE) hq.1) hmem hb
    rw [coordIn_add (hF := hF) (hc := hcΦ) (hx := hnE) (hy := hq_span) (ha := hb),
      coordIn_smul (hF := hF) (hc := hcΦ) (r := (n : ℝ)) (hx := hy_span) (ha := hb),
      hy0, mul_zero, zero_add] at hnn
    exact lt_of_le_of_ne hnn (hq.2 c hc b hb).symm
  refine ⟨c, ⟨hc, hτc, hq_pos⟩, ?_⟩
  intro c' ⟨hc', hτc', hq_pos'⟩
  have hc'Φ : c' ∈ Φ := (Finset.mem_filter.mp hc').1
  have hspan' := span_facet hF c' hc'
  have hy_span' : y ∈ Submodule.span ℝ (ρ '' (c' : Set ι)) := by
    rw [hspan']
    exact hyE
  have hq_span' : q ∈ Submodule.span ℝ (ρ '' (c' : Set ι)) := by
    rw [hspan']
    exact hq.1
  let bound : ℝ := (∑ a ∈ τ, |coordIn ρ c q a|) + ∑ a ∈ τ, |coordIn ρ c' q a|
  obtain ⟨N, hN⟩ := exists_nat_gt bound
  let x : U := (N : ℝ) • y + q
  have hxE : x ∈ E := Submodule.add_mem _ (Submodule.smul_mem _ _ hyE) hq.1
  have hbound (c0 : Finset ι) (a : ι) (ha : a ∈ τ)
      (hsum : ∑ i ∈ τ, |coordIn ρ c0 q i| ≤ bound) : |coordIn ρ c0 q a| < (N : ℝ) := by
    have hle := Finset.single_le_sum (f := fun i => |coordIn ρ c0 q i|)
      (fun _ _ => abs_nonneg _) ha
    exact lt_of_le_of_lt (hle.trans hsum) hN
  have hpos_c : ∀ a ∈ c, 0 < coordIn ρ c x a := by
    intro a ha
    have hnE : (N : ℝ) • y ∈ Submodule.span ℝ (ρ '' (c : Set ι)) :=
      Submodule.smul_mem _ _ hy_span
    by_cases hat : a ∈ τ
    · have habs := hbound c a hat
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      have hcy : coordIn ρ c y a = 1 := by
        rw [coord_sum_one hF hcΦ hτc ha, ite_eq_left hat]
      rw [coordIn_add (hF := hF) (hc := hcΦ) (hx := hnE) (hy := hq_span) (ha := ha),
        coordIn_smul (hF := hF) (hc := hcΦ) (r := (N : ℝ)) (hx := hy_span) (ha := ha), hcy,
        mul_one]
      have hneg : -coordIn ρ c q a ≤ |coordIn ρ c q a| := neg_le_abs _
      linarith
    · have hcy : coordIn ρ c y a = 0 := by
        rw [coord_sum_one hF hcΦ hτc ha, ite_eq_right hat]
      rw [coordIn_add (hF := hF) (hc := hcΦ) (hx := hnE) (hy := hq_span) (ha := ha),
        coordIn_smul (hF := hF) (hc := hcΦ) (r := (N : ℝ)) (hx := hy_span) (ha := ha), hcy,
        mul_zero, zero_add]
      exact hq_pos a ha hat
  have hpos_c' : ∀ a ∈ c', 0 < coordIn ρ c' x a := by
    intro a ha
    have hnE : (N : ℝ) • y ∈ Submodule.span ℝ (ρ '' (c' : Set ι)) :=
      Submodule.smul_mem _ _ hy_span'
    by_cases hat : a ∈ τ
    · have habs := hbound c' a hat
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      have hcy : coordIn ρ c' y a = 1 := by
        rw [coord_sum_one hF hc'Φ hτc' ha, ite_eq_left hat]
      rw [coordIn_add (hF := hF) (hc := hc'Φ) (hx := hnE) (hy := hq_span') (ha := ha),
        coordIn_smul (hF := hF) (hc := hc'Φ) (r := (N : ℝ)) (hx := hy_span') (ha := ha), hcy,
        mul_one]
      have hneg : -coordIn ρ c' q a ≤ |coordIn ρ c' q a| := neg_le_abs _
      linarith
    · have hcy : coordIn ρ c' y a = 0 := by
        rw [coord_sum_one hF hc'Φ hτc' ha, ite_eq_right hat]
      rw [coordIn_add (hF := hF) (hc := hc'Φ) (hx := hnE) (hy := hq_span') (ha := ha),
        coordIn_smul (hF := hF) (hc := hc'Φ) (r := (N : ℝ)) (hx := hy_span') (ha := ha), hcy,
        mul_zero, zero_add]
      exact hq_pos' a ha hat
  have hx_span : x ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := by
    rw [hspan]
    exact hxE
  have hx_span' : x ∈ Submodule.span ℝ (ρ '' (c' : Set ι)) := by
    rw [hspan']
    exact hxE
  have hx_c : x ∈ coneOf ρ c :=
    ⟨coordIn ρ c x, fun a ha => le_of_lt (hpos_c a ha), (coordIn_spec hF c hcΦ x hx_span).1⟩
  have hx_c' : x ∈ coneOf ρ c' :=
    ⟨coordIn ρ c' x, fun a ha => le_of_lt (hpos_c' a ha), (coordIn_spec hF c' hc'Φ x hx_span').1⟩
  have hx_inter : x ∈ coneOf ρ (c ∩ c') := by
    rw [← hfan c hcΦ c' hc'Φ]
    exact ⟨hx_c, hx_c'⟩
  obtain ⟨l, _, hlsum⟩ := hx_inter
  have hc_sub : c ⊆ c' := by
    intro a ha
    by_contra hna
    have hnotin : ¬ a ∈ c ∩ c' := fun h => hna (Finset.mem_inter.mp h).2
    let l0 : ι → ℝ := fun i => if i ∈ c ∩ c' then l i else 0
    have hreprx : x = ∑ i ∈ c, l0 i • ρ i := by
      have hagree : ∑ i ∈ c ∩ c', l i • ρ i = ∑ i ∈ c ∩ c', l0 i • ρ i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp only [l0, ite_eq_left hi]
      rw [hlsum, hagree]
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro i _ hnot
      simp only [l0, ite_eq_right hnot, zero_smul]
    have hcoef := (coordIn_spec hF c hcΦ x hx_span).2 l0 hreprx a ha
    have hzero : l0 a = 0 := by simp only [l0, ite_eq_right hnotin]
    rw [hzero] at hcoef
    have hpos := hpos_c a ha
    rw [← hcoef] at hpos
    exact lt_irrefl _ hpos
  have hc'_sub : c' ⊆ c := by
    intro a ha
    by_contra hna
    have hnotin : ¬ a ∈ c' ∩ c := fun h => hna (Finset.mem_inter.mp h).2
    let l0 : ι → ℝ := fun i => if i ∈ c' ∩ c then l i else 0
    have hreprx : x = ∑ i ∈ c', l0 i • ρ i := by
      have hagree : ∑ i ∈ c' ∩ c, l i • ρ i = ∑ i ∈ c' ∩ c, l0 i • ρ i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp only [l0, ite_eq_left hi]
      have hlsum' : x = ∑ i ∈ c' ∩ c, l i • ρ i := by
        simpa [Finset.inter_comm] using hlsum
      rw [hlsum', hagree]
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro i _ hnot
      simp only [l0, ite_eq_right hnot, zero_smul]
    have hcoef := (coordIn_spec hF c' hc'Φ x hx_span').2 l0 hreprx a ha
    have hzero : l0 a = 0 := by simp only [l0, ite_eq_right hnotin]
    rw [hzero] at hcoef
    have hpos := hpos_c' a ha
    rw [← hcoef] at hpos
    exact lt_irrefl _ hpos
  exact (subset_antisymm hc_sub hc'_sub).symm

/-- THE SWEEP PARTITION: for a generic `p`, every face `σ` lies in exactly one interval `[restr ρ c p, c]`. -/
theorem sweep_cover_unique {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {p : U} (hp : IsGeneric E ρ Φ p) (σ : Finset ι) (hs : σ ∈ Φ) :
    ∃! c, c ∈ facets Φ ∧ restr ρ c p ⊆ σ ∧ σ ⊆ c := by
  have hq : IsGeneric E ρ Φ (-p) := isGeneric_neg hF hp
  obtain ⟨c, ⟨hc, hsub, hoff⟩, honly⟩ := existsUnique_top hF hq σ hs
  refine ⟨c, ⟨hc, ?_, hsub⟩, ?_⟩
  · intro a ha
    have ha_c : a ∈ c := (Finset.mem_filter.mp ha).1
    have hpos : 0 < coordIn ρ c p a := (Finset.mem_filter.mp ha).2
    by_contra hna
    have hcΦ : c ∈ Φ := (Finset.mem_filter.mp hc).1
    have hspan := span_facet hF c hc
    have hp_span : p ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := by
      rw [hspan]
      exact hp.1
    have hneg := hoff a ha_c hna
    rw [coordIn_neg (hF := hF) (hc := hcΦ) (hx := hp_span) (ha := ha_c)] at hneg
    linarith
  · intro c' ⟨hc', hrestr, hsub'⟩
    apply honly
    refine ⟨hc', hsub', ?_⟩
    intro b hb hnb
    have hc'Φ : c' ∈ Φ := (Finset.mem_filter.mp hc').1
    have hspan := span_facet hF c' hc'
    have hp_span : p ∈ Submodule.span ℝ (ρ '' (c' : Set ι)) := by
      rw [hspan]
      exact hp.1
    have hnot : ¬ 0 < coordIn ρ c' p b := by
      intro hpos
      exact hnb (hrestr (Finset.mem_filter.mpr ⟨hb, hpos⟩))
    have hlt : coordIn ρ c' p b < 0 := lt_of_le_of_ne (not_lt.mp hnot) (hp.2 c' hc' b hb)
    rw [coordIn_neg (hF := hF) (hc := hc'Φ) (hx := hp_span) (ha := hb)]
    linarith

/-- The top facet of a face, counted: exactly one facet above `τ` has `restr ρ c p \ τ = c \ τ`. -/
theorem sweep_top_card {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {p : U} (hp : IsGeneric E ρ Φ p) (τ : Finset ι) (hτ : τ ∈ Φ) :
    (((facets Φ).filter (fun c => τ ⊆ c)).filter (fun c => restr ρ c p \ τ = c \ τ)).card = 1 := by
  obtain ⟨c, ⟨hc, hsub, hoff⟩, honly⟩ := existsUnique_top hF hp τ hτ
  have hset : ((facets Φ).filter (fun t => τ ⊆ t)).filter
      (fun t => restr ρ t p \ τ = t \ τ) = {c} := by
    ext t
    constructor
    · intro ht
      have ht1 := Finset.mem_filter.mp ht
      have ht0 := Finset.mem_filter.mp ht1.1
      refine Finset.mem_singleton.mpr ?_
      apply honly
      refine ⟨ht0.1, ht0.2, ?_⟩
      intro b hb hnb
      have hb_c : b ∈ t \ τ := Finset.mem_sdiff.mpr ⟨hb, hnb⟩
      have hb_r : b ∈ restr ρ t p \ τ := by
        rw [ht1.2]
        exact hb_c
      have hb_restr : b ∈ restr ρ t p := (Finset.mem_sdiff.mp hb_r).1
      exact (Finset.mem_filter.mp hb_restr).2
    · intro ht
      have ht_eq : t = c := Finset.mem_singleton.mp ht
      rw [ht_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc, hsub⟩, ?_⟩
      refine subset_antisymm ?_ ?_
      · intro b hb
        have hb1 := Finset.mem_sdiff.mp hb
        have hb_c : b ∈ c := (Finset.mem_filter.mp hb1.1).1
        exact Finset.mem_sdiff.mpr ⟨hb_c, hb1.2⟩
      · intro b hb
        have hb1 := Finset.mem_sdiff.mp hb
        have hpos := hoff b hb1.1 hb1.2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hb1.1, hpos⟩, hb1.2⟩
  rw [hset, Finset.card_singleton]

lemma restr_interval_iff {V : Type*} [DecidableEq V] {G τ A B : Finset V} (hτB : τ ⊆ B)
    (hdisj : Disjoint G τ) :
    A \ τ ⊆ G ∧ G ⊆ B \ τ ↔ A ⊆ G ∪ τ ∧ G ∪ τ ⊆ B := by
  constructor
  · intro h
    constructor
    · intro x hxA
      by_cases hxτ : x ∈ τ
      · exact Finset.mem_union_right G hxτ
      · exact Finset.mem_union_left τ (h.1 (Finset.mem_sdiff.mpr ⟨hxA, hxτ⟩))
    · exact Finset.union_subset (fun x hx => (Finset.mem_sdiff.mp (h.2 hx)).1) hτB
  · intro h
    constructor
    · intro x hx
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
      have hxτ : x ∉ τ := (Finset.mem_sdiff.mp hx).2
      rcases Finset.mem_union.mp (h.1 hxA) with hxG | hxτ'
      · exact hxG
      · exact absurd hxτ' hxτ
    · intro x hx
      exact Finset.mem_sdiff.mpr
        ⟨h.2 (Finset.mem_union_left τ hx), Finset.disjoint_left.mp hdisj hx⟩

/-- Erasing a vertex outside `τ` passes through the union with `τ`. -/
lemma erase_union_of_not_mem {V : Type*} [DecidableEq V] {v : V} {G τ : Finset V} (hv : v ∉ τ) :
    (G ∪ τ).erase v = G.erase v ∪ τ := by
  ext x
  constructor
  · intro hx
    have hxne : x ≠ v := (Finset.mem_erase.mp hx).1
    rcases Finset.mem_union.mp (Finset.mem_erase.mp hx).2 with hxG | hxτ
    · exact Finset.mem_union_left τ (Finset.mem_erase.mpr ⟨hxne, hxG⟩)
    · exact Finset.mem_union_right (G.erase v) hxτ
  · intro hx
    rcases Finset.mem_union.mp hx with hxG | hxτ
    · have hxne : x ≠ v := (Finset.mem_erase.mp hxG).1
      exact Finset.mem_erase.mpr
        ⟨hxne, Finset.mem_union_left τ (Finset.mem_erase.mp hxG).2⟩
    · have hxne : x ≠ v := by
        intro h
        exact hv (h ▸ hxτ)
      exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_union_right G hxτ⟩

/-- (a) The restriction of a shelling partition to the link of a face is a shelling partition of the link. -/
theorem shellingPartition_link {V : Type*} [LinearOrder V] {κ : Type*} (Δ : Finset (Finset V))
    (hD : IsComplex Δ) (I : Finset κ) (F Rs : κ → Finset V) (rk : κ → ℕ)
    (hS : F2.ShellingPartition Δ I F Rs rk) (τ : Finset V) (hτ : τ ∈ Δ) :
    F2.ShellingPartition (link Δ τ) (I.filter (fun i => τ ⊆ F i)) (fun i => F i \ τ)
      (fun i => Rs i \ τ) rk := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi x hx
    exact Finset.mem_sdiff.mpr
      ⟨hS.sub i (Finset.mem_filter.mp hi).1 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  · intro i hi G hRG hGF
    have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
    have hτF : τ ⊆ F i := (Finset.mem_filter.mp hi).2
    have hdisj : Disjoint G τ := Finset.disjoint_of_subset_left hGF Finset.sdiff_disjoint
    have hunion := (restr_interval_iff hτF hdisj).mp ⟨hRG, hGF⟩
    have hGτ : G ∪ τ ∈ Δ := hS.mem i hiI (G ∪ τ) hunion.1 hunion.2
    have hGΔ : G ∈ Δ := hD.2 (G ∪ τ) hGτ G (fun x hx => Finset.mem_union_left τ hx)
    unfold link
    exact Finset.mem_filter.mpr ⟨hGΔ, hdisj, hGτ⟩
  · intro G hG
    unfold link at hG
    obtain ⟨hGΔ, hdisj, hGτΔ⟩ := Finset.mem_filter.mp hG
    obtain ⟨i, hi, hR, hF⟩ := hS.cover (G ∪ τ) hGτΔ
    have hτF : τ ⊆ F i := fun x hx => hF (Finset.mem_union_right G hx)
    refine ⟨i, Finset.mem_filter.mpr ⟨hi, hτF⟩, ?_⟩
    exact (restr_interval_iff hτF hdisj).mpr ⟨hR, hF⟩
  · intro i hi j hj G hRi hFi hRj hFj
    have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
    have hjI : j ∈ I := (Finset.mem_filter.mp hj).1
    have hdisj : Disjoint G τ := Finset.disjoint_of_subset_left hFi Finset.sdiff_disjoint
    have hiuv := (restr_interval_iff (Finset.mem_filter.mp hi).2 hdisj).mp ⟨hRi, hFi⟩
    have hjuv := (restr_interval_iff (Finset.mem_filter.mp hj).2 hdisj).mp ⟨hRj, hFj⟩
    exact hS.unique i hiI j hjI (G ∪ τ) hiuv.1 hiuv.2 hjuv.1 hjuv.2
  · intro i hi j hj G hRi hFi v hv hRj hFj
    have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
    have hjI : j ∈ I := (Finset.mem_filter.mp hj).1
    have hvR : v ∈ Rs i := (Finset.mem_sdiff.mp hv).1
    have hvτ : v ∉ τ := (Finset.mem_sdiff.mp hv).2
    have hdisj : Disjoint G τ := Finset.disjoint_of_subset_left hFi Finset.sdiff_disjoint
    have hiuv := (restr_interval_iff (Finset.mem_filter.mp hi).2 hdisj).mp ⟨hRi, hFi⟩
    have hdisjE : Disjoint (G.erase v) τ :=
      Finset.disjoint_of_subset_left (Finset.erase_subset v G) hdisj
    have hjuv := (restr_interval_iff (Finset.mem_filter.mp hj).2 hdisjE).mp ⟨hRj, hFj⟩
    have herase : (G ∪ τ).erase v = G.erase v ∪ τ := erase_union_of_not_mem hvτ
    exact hS.drop i hiI j hjI (G ∪ τ) hiuv.1 hiuv.2 v hvR (herase ▸ hjuv.1) (herase ▸ hjuv.2)

/-- (b) A shelling partition with tops of size `d + 1` and exactly one critical interval in every link makes the
complex a `Z`-homology `d`-sphere. -/
theorem isHomologySphere_of_shellingPartition {V : Type*} [LinearOrder V] [Fintype V] {κ : Type*}
    (Δ : Finset (Finset V)) (d : ℤ) (hD : IsComplex Δ) (I : Finset κ) (F Rs : κ → Finset V) (rk : κ → ℕ)
    (hS : F2.ShellingPartition Δ I F Rs rk) (hcard : ∀ i ∈ I, ((F i).card : ℤ) = d + 1)
    (htop : ∀ τ ∈ Δ,
      ((I.filter (fun i => τ ⊆ F i)).filter (fun i => Rs i \ τ = F i \ τ)).card = 1) :
    IsHomologySphere Δ d := by
  refine ⟨hD, ?_⟩
  intro τ hτ
  have hpart := shellingPartition_link Δ hD I F Rs rk hS τ hτ
  have hcx : IsComplex (link Δ τ) := F1.Sphere.sphereFacts.isComplex_link Δ τ hD hτ
  obtain ⟨Mt, hM, hacyc, hcrit⟩ :=
    F2.MorseComb.shellMatchProp κ (link Δ τ) (I.filter (fun i => τ ⊆ F i)) (fun i => F i \ τ)
      (fun i => Rs i \ τ) rk hcx hpart
  have hcritcard : ∀ s ∈ critical (link Δ τ) Mt, (s.card : ℤ) = (d - (τ.card : ℤ)) + 1 := by
    intro s hs
    rw [hcrit] at hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    have hjI : j ∈ I := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
    have hτF : τ ⊆ F j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    rw [Finset.card_sdiff_of_subset hτF, Nat.cast_sub (Finset.card_le_card hτF), hcard j hjI]
    omega
  obtain ⟨hvan, ⟨e⟩⟩ :=
    F2.MorseAlg.morseProp_of F2.MorseComb.morseLevelProp (link Δ τ) Mt (d - (τ.card : ℤ)) hcx hM
      hacyc hcritcard
  have hc1 : (critical (link Δ τ) Mt).card = 1 := by
    rw [hcrit]
    obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp (htop τ hτ)
    rw [hj0, Finset.image_singleton, Finset.card_singleton]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc1
  have : Unique (critical (link Δ τ) Mt) :=
    { default := ⟨c, by rw [hc]; exact Finset.mem_singleton_self c⟩
      uniq := fun x => by
        obtain ⟨xv, hxv⟩ := x
        apply Subtype.ext
        rw [hc] at hxv
        exact Finset.mem_singleton.mp hxv }
  intro i
  constructor
  · intro hi
    rw [hi]
    exact ⟨e.trans (LinearEquiv.funUnique _ ℤ ℤ)⟩
  · intro hi
    exact hvan i hi

theorem sweep_shellingPartition {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {p : U} (hp : IsGeneric E ρ Φ p) {rk : Finset ι → ℕ}
    (hrk : IsSweepRank ρ Φ p rk) :
    F2.ShellingPartition Φ (facets Φ) id (fun c => restr ρ c p) rk := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    exact Finset.filter_subset _ c
  · intro c hc G _ hG
    exact hF.1.2 c (Finset.mem_filter.mp hc).1 G hG
  · intro G hG
    obtain ⟨c, ⟨hcF, hR, hsub⟩, _⟩ := sweep_cover_unique hF hp G hG
    exact ⟨c, hcF, hR, hsub⟩
  · intro c hc c' hc' G hR hG hR' hG'
    have hGΦ : G ∈ Φ := hF.1.2 c (Finset.mem_filter.mp hc).1 G hG
    obtain ⟨c0, ⟨_, _, _⟩, honly⟩ := sweep_cover_unique hF hp G hGΦ
    exact (honly c ⟨hc, hR, hG⟩).trans (honly c' ⟨hc', hR', hG'⟩).symm
  · intro c hc c' hc' G hR hG v hv hR' hG'
    exact hrk c hc c' hc' G hR hG v hv hR' hG'

/-- SWEEP -> SPHERE, finitely many ray indices. -/
theorem sweepFanSphere_fintype [Fintype ι] {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {p : U} (hp : IsGeneric E ρ Φ p) {rk : Finset ι → ℕ}
    (hrk : IsSweepRank ρ Φ p rk) :
    IsHomologySphere Φ ((Module.finrank ℝ E : ℤ) - 1) := by
  refine isHomologySphere_of_shellingPartition Φ ((Module.finrank ℝ E : ℤ) - 1) hF.1 (facets Φ) id
      (fun c => restr ρ c p) rk (sweep_shellingPartition hF hp hrk) ?_ ?_
  · intro c hc
    have hcard : (id c).card = Module.finrank ℝ E := by
      simpa only [id] using card_facet hF c hc
    rw [hcard]
    exact (sub_add_cancel (Module.finrank ℝ E : ℤ) 1).symm
  · intro τ hτ
    exact sweep_top_card hF hp τ hτ

end Core

section General

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι]

open Classical

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance high] LinearOrder.toDecidableEq

/-- The subtype embedding of a finite set of indices. -/
def vertEmb (S : Finset ι) : S ↪ ι :=
  Function.Embedding.subtype (· ∈ S)

@[simp] lemma coe_vertEmb (S : Finset ι) (a : S) : vertEmb S a = a := rfl

lemma isComplex_res {Φ : Finset (Finset ι)} (hC : IsComplex Φ) : IsComplex (F11.Iso.res Φ) := by
  have hsub := F11.Iso.subset_verts_of_isComplex Φ hC
  refine ⟨?_, ?_⟩
  · rw [F11.Iso.mem_res Φ hsub, Finset.map_empty]
    exact hC.1
  · intro w hw t ht
    rw [F11.Iso.mem_res Φ hsub] at hw ⊢
    exact hC.2 _ hw _ (Finset.map_subset_map.mpr ht)

lemma coneOf_map {S : Finset ι} {ρ : ι → U} {w : Finset S} :
    coneOf (fun a : S => ρ a.1) w = coneOf ρ (w.map (vertEmb S)) := by
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    let l' : ι → ℝ := fun b => if h : b ∈ S then l ⟨b, h⟩ else 0
    refine ⟨l', ?_, ?_⟩
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
      rw [coe_vertEmb]
      have hbS : ↑a ∈ S := a.2
      rw [show l' ↑a = l a by simp only [l', dite_eq_left hbS]]
      exact hl a ha
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [coe_vertEmb]
      have hbS : ↑a ∈ S := a.2
      simp only [l', dite_eq_left hbS]
  · rintro ⟨l, hl, rfl⟩
    refine ⟨fun a => l a.1, ?_, ?_⟩
    · intro a ha
      exact hl a.1 (Finset.mem_map_of_mem (vertEmb S) ha)
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [coe_vertEmb]

omit [LinearOrder ι] in
lemma span_res {S : Finset ι} {ρ : ι → U} {w : Finset S} :
    Submodule.span ℝ (ρ '' ((w.map (vertEmb S) : Finset ι) : Set ι)) =
      Submodule.span ℝ ((fun a : S => ρ a.1) '' (w : Set S)) := by
  have himg :
      ρ '' ((w.map (vertEmb S) : Finset ι) : Set ι) =
        (fun a : S => ρ a.1) '' (w : Set S) := by
    ext y
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.1, Finset.mem_map_of_mem (vertEmb S) ha, rfl⟩
  rw [himg]

omit [LinearOrder ι] in
lemma ind_res {S : Finset ι} {ρ : ι → U} {w : Finset S}
    (hind : LinearIndependent ℝ (fun a : (w.map (vertEmb S)) => ρ (a : ι))) :
    LinearIndependent ℝ (fun a : w => ρ a.1.1) := by
  let e : w → w.map (vertEmb S) := fun a => ⟨vertEmb S a.1, Finset.mem_map_of_mem _ a.2⟩
  have hinj : Function.Injective e := by
    intro a b h
    have h1 : a.1.1 = b.1.1 := by
      simpa [e, vertEmb] using congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h1)
  simpa [e, vertEmb, Function.comp_def] using hind.comp e hinj

lemma mem_facets_res {Φ : Finset (Finset ι)} (hC : IsComplex Φ) {c : Finset (F11.verts Φ)} :
    c ∈ facets (F11.Iso.res Φ) ↔ c.map (vertEmb (F11.verts Φ)) ∈ facets Φ := by
  have hsub := F11.Iso.subset_verts_of_isComplex Φ hC
  let emb := vertEmb (F11.verts Φ)
  constructor
  · intro hc
    have hcF : c ∈ facets (F11.Iso.res Φ) := hc
    rw [facets] at hcF
    obtain ⟨hcres, hcmax⟩ := Finset.mem_filter.mp hcF
    rw [facets]
    refine Finset.mem_filter.mpr ⟨(F11.Iso.mem_res Φ hsub c).1 hcres, ?_⟩
    intro t ht hct
    have htV : t ⊆ F11.verts Φ := hsub t ht
    let t' := t.subtype (· ∈ F11.verts Φ)
    have ht'res : t' ∈ F11.Iso.res Φ := by
      rw [F11.Iso.mem_res Φ hsub, F11.Iso.map_subtype_of_subset htV]
      exact ht
    have hct' : c ⊆ t' := by
      intro a ha
      exact Finset.mem_subtype.mpr (hct (Finset.mem_map_of_mem emb ha))
    rw [hcmax t' ht'res hct']
    exact F11.Iso.map_subtype_of_subset htV
  · intro hc
    have hcF : c.map emb ∈ facets Φ := hc
    rw [facets] at hcF
    obtain ⟨hcΦ, hcmax⟩ := Finset.mem_filter.mp hcF
    rw [facets]
    refine Finset.mem_filter.mpr ⟨(F11.Iso.mem_res Φ hsub c).2 hcΦ, ?_⟩
    intro t ht hct
    have htΦ : t.map emb ∈ Φ := (F11.Iso.mem_res Φ hsub t).1 ht
    exact Finset.map_injective emb (hcmax _ htΦ (Finset.map_subset_map.mpr hct))

lemma fan_res {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) :
    IsCompleteFan E (fun a : F11.verts Φ => ρ a.1) (F11.Iso.res Φ) := by
  have hFan := hF
  obtain ⟨hC, hE, hind, hinter, hcov⟩ := hFan
  have hsub := F11.Iso.subset_verts_of_isComplex Φ hC
  let S := F11.verts Φ
  let emb := vertEmb S
  refine ⟨isComplex_res hC, ?_, ?_, ?_, ?_⟩
  · intro c hc a ha
    have hcΦ : c.map emb ∈ Φ := (F11.Iso.mem_res Φ hsub c).1 hc
    exact hE _ hcΦ _ (Finset.mem_map_of_mem emb ha)
  · intro c hc
    have hcΦ : c.map emb ∈ Φ := (F11.Iso.mem_res Φ hsub c).1 hc
    exact ind_res (hind _ hcΦ)
  · intro c hc c' hc'
    have hcΦ : c.map emb ∈ Φ := (F11.Iso.mem_res Φ hsub c).1 hc
    have hc'Φ : c'.map emb ∈ Φ := (F11.Iso.mem_res Φ hsub c').1 hc'
    rw [coneOf_map (S := S) (w := c), coneOf_map (S := S) (w := c'),
      coneOf_map (S := S) (w := c ∩ c'), hinter _ hcΦ _ hc'Φ, ← Finset.map_inter]
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := hcov x hx
    refine ⟨c.subtype (· ∈ S), ?_, ?_⟩
    · rw [F11.Iso.mem_res Φ hsub, F11.Iso.map_subtype_of_subset (hsub c hc)]
      exact hc
    · have hback : (c.subtype (· ∈ S)).map (vertEmb S) = c := by
        simpa [vertEmb] using F11.Iso.map_subtype_of_subset (hsub c hc)
      rw [coneOf_map (S := S), hback]
      exact hxc

omit [LinearOrder ι] in
lemma coordIn_eq_zero_of_not_span {β : Type*} {ρ : β → U} {c : Finset β} {x : U}
    (hx : x ∉ Submodule.span ℝ (ρ '' (c : Set β))) {a : β} (_ha : a ∈ c) : coordIn ρ c x a = 0 := by
  unfold coordIn
  split_ifs with hex
  · exfalso
    rcases hex with ⟨l, _, hl⟩
    apply hx
    rw [hl]
    refine Submodule.sum_mem _ ?_
    intro b hb
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  · rfl

lemma coordIn_res {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ)
    {w : Finset (F11.verts Φ)} (hw : w.map (vertEmb (F11.verts Φ)) ∈ Φ) {x : U} {a : F11.verts Φ}
    (ha : a ∈ w) :
    coordIn (fun b : F11.verts Φ => ρ b.1) w x a =
      coordIn ρ (w.map (vertEmb (F11.verts Φ))) x a.1 := by
  let S := F11.verts Φ
  let emb := vertEmb S
  let ρW : S → U := fun b => ρ b.1
  let s := w.map emb
  have hs : s ∈ Φ := hw
  have hspan := span_res (S := S) (ρ := ρ) (w := w)
  by_cases hx : x ∈ Submodule.span ℝ (ρ '' (s : Set ι))
  · have hspec := coordIn_spec hF s hs x hx
    have hxW : x ∈ Submodule.span ℝ (ρW '' (w : Set S)) := by
      rw [← hspan]
      exact hx
    have hFW : IsCompleteFan E ρW (F11.Iso.res Φ) := fan_res hF
    have hwres : w ∈ F11.Iso.res Φ :=
      (F11.Iso.mem_res Φ (F11.Iso.subset_verts_of_isComplex Φ hF.1) w).2 hw
    have hspecW := coordIn_spec hFW w hwres x hxW
    let lW : S → ℝ := fun b => if b ∈ w then coordIn ρ s x b.1 else 0
    have hlW : x = ∑ b ∈ w, lW b • ρW b := by
      rw [hspec.1, Finset.sum_map (s := w) (e := emb) (f := fun b => coordIn ρ s x b • ρ b)]
      refine Finset.sum_congr rfl ?_
      intro b hb
      rw [coe_vertEmb]
      simp only [lW, ρW, ite_eq_left hb]
    have hcoef := hspecW.2 lW hlW a ha
    have hlWa : lW a = coordIn ρ s x a.1 := by simp only [lW, ite_eq_left ha]
    rw [← hcoef, hlWa]
  · have hxW : x ∉ Submodule.span ℝ (ρW '' (w : Set S)) := by
      intro h
      exact hx (hspan.symm ▸ h)
    have h0W : coordIn ρW w x a = 0 :=
      coordIn_eq_zero_of_not_span (ρ := ρW) (c := w) hxW ha
    have h0 : coordIn ρ s x a.1 = 0 :=
      coordIn_eq_zero_of_not_span (ρ := ρ) (c := s) hx (Finset.mem_map_of_mem emb ha)
    change coordIn ρW w x a = coordIn ρ s x a.1
    rw [h0W, h0]

lemma isGeneric_res {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {p : U} (hp : IsGeneric E ρ Φ p) :
    IsGeneric E (fun a : F11.verts Φ => ρ a.1) (F11.Iso.res Φ) p := by
  let emb := vertEmb (F11.verts Φ)
  refine ⟨hp.1, ?_⟩
  intro c hc a ha
  have hcΦ : c.map emb ∈ facets Φ := (mem_facets_res hF.1).1 hc
  have hcface : c.map emb ∈ Φ := by
    have hcΦ' := hcΦ
    rw [facets] at hcΦ'
    exact (Finset.mem_filter.mp hcΦ').1
  rw [coordIn_res hF hcface ha]
  exact hp.2 _ hcΦ _ (Finset.mem_map_of_mem emb ha)

lemma restr_map {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ)
    {p : U} {c : Finset (F11.verts Φ)} (hc : c.map (vertEmb (F11.verts Φ)) ∈ Φ) :
    (restr (fun a : F11.verts Φ => ρ a.1) c p).map (vertEmb (F11.verts Φ)) =
      restr ρ (c.map (vertEmb (F11.verts Φ))) p := by
  let emb := vertEmb (F11.verts Φ)
  unfold restr
  ext b
  constructor
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨haC, hpos⟩ := Finset.mem_filter.mp ha
    rw [coordIn_res hF hc haC] at hpos
    exact Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem emb haC, hpos⟩
  · intro hb
    obtain ⟨hbC, hpos⟩ := Finset.mem_filter.mp hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hbC
    have hpos' : 0 < coordIn (fun b : F11.verts Φ => ρ b.1) c p a := by
      rw [coordIn_res hF hc ha]
      exact hpos
    exact Finset.mem_map_of_mem emb (Finset.mem_filter.mpr ⟨ha, hpos'⟩)

lemma isSweepRank_res {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {p : U} {rk : Finset ι → ℕ} (hrk : IsSweepRank ρ Φ p rk) :
    IsSweepRank (fun a : F11.verts Φ => ρ a.1) (F11.Iso.res Φ) p
      (fun c => rk (c.map (vertEmb (F11.verts Φ)))) := by
  let emb := vertEmb (F11.verts Φ)
  intro c hc c' hc' G hRG hGc v hv hRc' hG'
  have hcΦ : c.map emb ∈ facets Φ := (mem_facets_res hF.1).1 hc
  have hc'Φ : c'.map emb ∈ facets Φ := (mem_facets_res hF.1).1 hc'
  have hcface : c.map emb ∈ Φ := by
    have hcΦ' := hcΦ
    rw [facets] at hcΦ'
    exact (Finset.mem_filter.mp hcΦ').1
  have hc'face : c'.map emb ∈ Φ := by
    have hc'Φ' := hc'Φ
    rw [facets] at hc'Φ'
    exact (Finset.mem_filter.mp hc'Φ').1
  apply hrk (c.map emb) hcΦ (c'.map emb) hc'Φ (G.map emb)
  · rw [← restr_map hF hcface]
    exact Finset.map_subset_map.mpr hRG
  · exact Finset.map_subset_map.mpr hGc
  · rw [← restr_map hF hcface]
    exact Finset.mem_map_of_mem emb hv
  · rw [← restr_map hF hc'face, ← Finset.map_erase emb G v]
    exact Finset.map_subset_map.mpr hRc'
  · rw [← Finset.map_erase emb G v]
    exact Finset.map_subset_map.mpr hG'

theorem sweepFanSphere {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {p : U} (hp : IsGeneric E ρ Φ p) {rk : Finset ι → ℕ}
    (hrk : IsSweepRank ρ Φ p rk) :
    IsHomologySphere Φ ((Module.finrank ℝ E : ℤ) - 1) := by
  have hsub := F11.Iso.subset_verts_of_isComplex Φ hF.1
  have hfan := fan_res hF
  have hgen := isGeneric_res hF hp
  have hrk' := isSweepRank_res hF hrk
  have hsphere :=
    sweepFanSphere_fintype (ι := ↥(F11.verts Φ)) (ρ := fun a : F11.verts Φ => ρ a.1)
      (Φ := F11.Iso.res Φ) hfan hgen hrk'
  rw [← F11.Iso.push_res Φ hsub]
  exact (F10.Stellar.push_isHomologySphere_iff
      (OrderEmbedding.subtype (fun x => x ∈ F11.verts Φ)) (F11.Iso.res Φ) _).2 hsphere

end General

end HXT8
