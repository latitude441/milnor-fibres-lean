/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step10.Defs
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step4.Basic
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step1.Sphere

@[expose] public section

/-!
# A Cohen-Macaulay complex is pure

HAND PROOF. Induction on the dimension of `Δ`. If the dimension is at most `0`, all facets have the
same size. Let the dimension be at least `1`.

(1) The link of a vertex is Cohen-Macaulay, because the link of `t` in the link of `s` is the link
of `s ∪ t` (`isCM_link`), and its dimension is smaller. So the links of all vertices are pure.

(2) If `{u, w}` is an edge, then `w` is a vertex of `lk u` and `u` is a vertex of `lk w`. In a pure
complex the link of a vertex has the dimension of the complex minus one. Both links have the link of
`{u, w}` as a vertex link, so `dim lk u = dim lk w` (`dim_link_edge`). So `dim lk v` is constant on
each connected component, and a facet through `v` has `dim lk v + 2` vertices. Each component is
pure (`component_isPure'`).

(3) As the dimension is at least `1`, `H~_0(Δ) = 0`. Let `R` be the vertex set of the component of
`c`, and let `ε_R` be the sum of the coefficients of a `0`-chain over `R`. It is `0` on each
boundary, as an edge has both ends in `R` or none (`epsR_bd`). For a vertex `v` the chain `[v] -
[c]` is a cycle and thus a boundary; so `v ∈ R`. So `Δ` is one component, and it is pure.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F10.PureConn

open F1 F10

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

section Aux

omit [LinearOrder V] in
theorem card_le_dim {K : Finset (Finset V)} {t : Finset V} (ht : t ∈ K) :
    (t.card : ℤ) ≤ dim K + 1 := by
  have := Finset.le_sup (f := Finset.card) ht
  unfold dim
  omega

omit [LinearOrder V] in
theorem exists_card_dim {K : Finset (Finset V)} (hK : K.Nonempty) :
    ∃ t ∈ K, (t.card : ℤ) = dim K + 1 := by
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup K hK Finset.card
  refine ⟨t, ht, ?_⟩
  unfold dim
  rw [he]
  omega

omit [LinearOrder V] in
theorem dim_eq_of {K : Finset (Finset V)} {d : ℤ} {s : Finset V} (hs : s ∈ K)
    (hsd : (s.card : ℤ) = d + 1) (hle : ∀ t ∈ K, (t.card : ℤ) ≤ d + 1) : dim K = d := by
  obtain ⟨t, ht, he⟩ := exists_card_dim ⟨s, hs⟩
  have h1 := card_le_dim hs
  have h2 := hle t ht
  omega

theorem mem_facets' {K : Finset (Finset V)} {s : Finset V} :
    s ∈ facets K ↔ s ∈ K ∧ ∀ t ∈ K, s ⊆ t → s = t := by
  simp only [facets, Finset.mem_filter]

theorem facet_above {K : Finset (Finset V)} {s : Finset V} (hs : s ∈ K) :
    ∃ t ∈ facets K, s ⊆ t := by
  obtain ⟨t, ht, hst, hmax⟩ := Sphere.exists_maximal K s hs
  exact ⟨t, mem_facets'.2 ⟨ht, fun u hu htu => (hmax u hu htu).symm⟩, hst⟩

/-- A face of the link of a vertex, with the vertex put back. -/
theorem insert_of_mem_link {K : Finset (Finset V)} {v : V} {u : Finset V}
    (hu : u ∈ link K {v}) : insert v u ∈ K ∧ v ∉ u := by
  rw [Sphere.mem_link] at hu
  obtain ⟨_, hd, hK⟩ := hu
  refine ⟨?_, Finset.disjoint_singleton_right.1 hd⟩
  rw [Finset.insert_eq, Finset.union_comm]
  exact hK

theorem erase_mem_link {K : Finset (Finset V)} (hK : IsComplex K) {v : V} {t : Finset V}
    (ht : t ∈ K) (hv : v ∈ t) : t.erase v ∈ link K {v} := by
  rw [Sphere.mem_link]
  refine ⟨hK.2 t ht _ (Finset.erase_subset v t), ?_, ?_⟩
  · rw [Finset.disjoint_singleton_right]
    exact Finset.notMem_erase v t
  · rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hv]
    exact ht

theorem card_erase_int {t : Finset V} {v : V} (hv : v ∈ t) :
    ((t.erase v).card : ℤ) + 1 = t.card := by
  exact_mod_cast Finset.card_erase_add_one hv

theorem dim_link_le {K : Finset (Finset V)} (hK : IsComplex K) {v : V} (hv : {v} ∈ K) :
    dim (link K {v}) ≤ dim K - 1 := by
  obtain ⟨u, hu, hc⟩ := exists_card_dim ⟨∅, (Sphere.isComplex_link K {v} hK hv).1⟩
  obtain ⟨h1, h2⟩ := insert_of_mem_link hu
  have h3 := card_le_dim h1
  rw [Finset.card_insert_of_notMem h2] at h3
  push_cast at h3
  omega

/-- (P1) A vertex link of a pure complex of dimension `a` has dimension `a - 1`. -/
theorem dim_link_of_pure {K : Finset (Finset V)} (hK : IsComplex K) (hp : IsPure K) {v : V}
    (hv : {v} ∈ K) : dim (link K {v}) = dim K - 1 := by
  obtain ⟨t, htf, hvt⟩ := facet_above hv
  have htK := (mem_facets'.1 htf).1
  have hct := hp t htf
  have hvt' : v ∈ t := Finset.singleton_subset_iff.1 hvt
  refine dim_eq_of (s := t.erase v) (erase_mem_link hK htK hvt') ?_ ?_
  · have := card_erase_int hvt'
    omega
  · intro u hu
    obtain ⟨h1, h2⟩ := insert_of_mem_link hu
    have h3 := card_le_dim h1
    rw [Finset.card_insert_of_notMem h2] at h3
    push_cast at h3
    omega

end Aux

section Comp

theorem mem_compVerts' {Δ : Finset (Finset V)} {c v : V} :
    v ∈ compVerts Δ c ↔ v ∈ Δ.biUnion id ∧
      Relation.ReflTransGen (fun u w => ({u, w} : Finset V) ∈ Δ) c v := by
  simp only [compVerts, Finset.mem_filter]

theorem mem_component' {Δ : Finset (Finset V)} {c : V} {ρ : Finset V} :
    ρ ∈ component Δ c ↔ ρ ∈ Δ ∧ ρ ⊆ compVerts Δ c := by
  simp only [component, induced, Finset.mem_filter]

theorem self_mem_compVerts {Δ : Finset (Finset V)} {c : V} (hc : {c} ∈ Δ) : c ∈ compVerts Δ c :=
  mem_compVerts'.2 ⟨Finset.mem_biUnion.2 ⟨{c}, hc, Finset.mem_singleton_self c⟩,
    Relation.ReflTransGen.refl⟩

/-- (P3) A face meeting `compVerts Δ c` lies in it. -/
theorem subset_compVerts {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {c u : V} {ρ : Finset V}
    (hρ : ρ ∈ Δ) (hu : u ∈ ρ) (huR : u ∈ compVerts Δ c) : ρ ⊆ compVerts Δ c := by
  intro w hw
  rw [mem_compVerts'] at huR ⊢
  refine ⟨Finset.mem_biUnion.2 ⟨ρ, hρ, hw⟩, huR.2.tail ?_⟩
  exact hΔ.2 ρ hρ _ (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw))

theorem singleton_mem_link_of_edge {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {u w : V}
    (huw : u ≠ w) (he : ({u, w} : Finset V) ∈ Δ) : ({w} : Finset V) ∈ link Δ {u} := by
  rw [Sphere.mem_link]
  refine ⟨hΔ.2 _ he _ (by simp), Finset.disjoint_singleton.2 huw.symm, ?_⟩
  rw [Finset.union_comm, ← Finset.insert_eq]
  exact he

/-- (a, edge step) Along an edge with pure vertex links, the two vertex links have the same
dimension (P1 at both ends and P2). -/
theorem dim_link_edge {Δ : Finset (Finset V)} (hΔ : IsComplex Δ)
    (hlk : ∀ v : V, {v} ∈ Δ → IsPure (link Δ {v})) {u w : V}
    (he : ({u, w} : Finset V) ∈ Δ) : dim (link Δ {u}) = dim (link Δ {w}) := by
  rcases eq_or_ne u w with rfl | huw
  · rfl
  have hu : ({u} : Finset V) ∈ Δ := hΔ.2 _ he _ (by simp)
  have hw : ({w} : Finset V) ∈ Δ := hΔ.2 _ he _ (by simp)
  have he' : ({w, u} : Finset V) ∈ Δ := by rw [Finset.pair_comm]; exact he
  have hwu := singleton_mem_link_of_edge hΔ huw he
  have huw' := singleton_mem_link_of_edge hΔ huw.symm he'
  have h1 := dim_link_of_pure (Sphere.isComplex_link Δ {u} hΔ hu) (hlk u hu) hwu
  have h2 := dim_link_of_pure (Sphere.isComplex_link Δ {w} hΔ hw) (hlk w hw) huw'
  rw [Sphere.link_link Δ {u} {w} hΔ hwu] at h1
  rw [Sphere.link_link Δ {w} {u} hΔ huw', Finset.union_comm] at h2
  omega

theorem dim_link_compVerts {Δ : Finset (Finset V)} (hΔ : IsComplex Δ)
    (hlk : ∀ v : V, {v} ∈ Δ → IsPure (link Δ {v})) {c v : V} (hv : v ∈ compVerts Δ c) :
    dim (link Δ {v}) = dim (link Δ {c}) := by
  have h := (mem_compVerts'.1 hv).2
  clear hv
  induction h with
  | refl => rfl
  | tail _ hbw ih => exact (dim_link_edge hΔ hlk hbw).symm.trans ih

/-- Every facet of a component (with pure vertex links) has `dim lk {c} + 2` vertices. -/
theorem card_facet_component {Δ : Finset (Finset V)} (hΔ : IsComplex Δ)
    (hlk : ∀ v : V, {v} ∈ Δ → IsPure (link Δ {v})) {c : V} (hc : {c} ∈ Δ) {φ : Finset V}
    (hφ : φ ∈ facets (component Δ c)) : (φ.card : ℤ) = dim (link Δ {c}) + 2 := by
  obtain ⟨hφC, hφmax⟩ := mem_facets'.1 hφ
  obtain ⟨hφΔ, hφR⟩ := mem_component'.1 hφC
  have hcC : ({c} : Finset V) ∈ component Δ c :=
    mem_component'.2 ⟨hc, Finset.singleton_subset_iff.2 (self_mem_compVerts hc)⟩
  rcases φ.eq_empty_or_nonempty with h | ⟨v, hv⟩
  · exfalso
    have := hφmax {c} hcC (h ▸ Finset.empty_subset _)
    rw [h] at this
    exact Finset.singleton_ne_empty c this.symm
  have hvR := hφR hv
  have hv1 : ({v} : Finset V) ∈ Δ := hΔ.2 φ hφΔ _ (Finset.singleton_subset_iff.2 hv)
  have hel := erase_mem_link hΔ hφΔ hv
  have hfac : φ.erase v ∈ facets (link Δ {v}) := by
    refine mem_facets'.2 ⟨hel, fun ψ hψ hsub => ?_⟩
    obtain ⟨hins, hvψ⟩ := insert_of_mem_link hψ
    have hinsC : insert v ψ ∈ component Δ c :=
      mem_component'.2 ⟨hins, subset_compVerts hΔ hins (Finset.mem_insert_self v ψ) hvR⟩
    have hφsub : φ ⊆ insert v ψ := by
      rw [← Finset.insert_erase hv]
      exact Finset.insert_subset_insert v hsub
    have := hφmax _ hinsC hφsub
    rw [this, Finset.erase_insert hvψ]
  have h1 := hlk v hv1 _ hfac
  have h2 := card_erase_int hv
  have h3 := dim_link_compVerts hΔ hlk hvR
  omega

end Comp

section Conn

theorem bd_apply_sum' (K : Finset (Finset V)) (m n : ℤ) (c : Chains K m) (t : faces K n) :
    bd K m n c t = ∑ s : faces K m, bdMatrix K m n t s * c s := by
  simp [bd, Matrix.mulVec, dotProduct]

/-- The vertex `x` as a `0`-chain. -/
def pt (Δ : Finset (Finset V)) (x : V) : Chains Δ 0 :=
  fun s => if (s : Finset V) = {x} then 1 else 0

/-- The functional `ε_R(x) = Σ_{u ∈ R} x({u})` on `0`-chains. -/
def epsR (Δ : Finset (Finset V)) (R : Finset V) (x : Chains Δ 0) : ℤ :=
  ∑ s : faces Δ 0, (if (s : Finset V) ⊆ R then (1 : ℤ) else 0) * x s

omit [LinearOrder V] in
theorem singleton_mem_faces {Δ : Finset (Finset V)} {x : V} (hx : {x} ∈ Δ) :
    ({x} : Finset V) ∈ faces Δ 0 := by
  rw [Sphere.mem_faces]
  exact ⟨hx, by simp⟩

theorem sum_pt {Δ : Finset (Finset V)} {x : V} (hx : {x} ∈ Δ) (f : faces Δ 0 → ℤ) :
    ∑ s : faces Δ 0, f s * pt Δ x s = f ⟨{x}, singleton_mem_faces hx⟩ := by
  rw [Finset.sum_eq_single ⟨{x}, singleton_mem_faces hx⟩]
  · simp [pt]
  · intro b _ hb
    have : (b : Finset V) ≠ {x} := fun h => hb (Subtype.ext h)
    simp [pt, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem bd_pt {Δ : Finset (Finset V)} {x : V} (hx : {x} ∈ Δ) (t : faces Δ (0 - 1)) :
    bd Δ 0 (0 - 1) (pt Δ x) t = 1 := by
  have ht : (t : Finset V) = ∅ := by
    have := (Sphere.mem_faces Δ _ _).1 t.2
    rw [← Finset.card_eq_zero]
    omega
  rw [bd_apply_sum', sum_pt hx]
  simp only [bdMatrix, sign, ht, Finset.sum_singleton, Finset.erase_singleton, ite_true]
  rw [Finset.filter_false_of_mem (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact lt_irrefl x)]
  simp

theorem epsR_pt {Δ : Finset (Finset V)} (R : Finset V) {x : V} (hx : {x} ∈ Δ) :
    epsR Δ R (pt Δ x) = if x ∈ R then 1 else 0 := by
  unfold epsR
  rw [sum_pt hx]
  simp

theorem epsR_sub (Δ : Finset (Finset V)) (R : Finset V) (x y : Chains Δ 0) :
    epsR Δ R (x - y) = epsR Δ R x - epsR Δ R y := by
  unfold epsR
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Pi.sub_apply, mul_sub]

theorem sum_sign_pair {e : Finset V} (he : e.card = 2) : ∑ w ∈ e, sign e w = 0 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he
  rw [Finset.sum_pair hab]
  rcases lt_or_gt_of_ne hab with h | h
  · simp [sign, Finset.filter_insert, Finset.filter_singleton, h, not_lt_of_gt h]
  · simp [sign, Finset.filter_insert, Finset.filter_singleton, h, not_lt_of_gt h]

/-- `ε_R` kills every boundary of a `1`-chain when no edge leaves `R`. -/
theorem epsR_bd {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) (R : Finset V)
    (hR : ∀ ρ ∈ Δ, ∀ u ∈ ρ, u ∈ R → ρ ⊆ R) (m : ℤ) (hm : m = 1) (y : Chains Δ m) :
    epsR Δ R (bd Δ m 0 y) = 0 := by
  unfold epsR
  simp_rw [bd_apply_sum', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun e _ => ?_)
  have hrw : ∀ s : faces Δ 0, (if (s : Finset V) ⊆ R then (1 : ℤ) else 0) *
      (bdMatrix Δ m 0 s e * y e) =
      ((if (s : Finset V) ⊆ R then (1 : ℤ) else 0) * bdMatrix Δ m 0 s e) * y e :=
    fun s => by ring
  simp_rw [hrw]
  rw [← Finset.sum_mul]
  suffices hz : ∑ s : faces Δ 0, (if (s : Finset V) ⊆ R then (1 : ℤ) else 0) *
      bdMatrix Δ m 0 s e = 0 by rw [hz, zero_mul]
  obtain ⟨heΔ, hec⟩ := (Sphere.mem_faces Δ _ _).1 e.2
  have hec2 : (e : Finset V).card = 2 := by omega
  have hmem : ∀ w ∈ (e : Finset V), (e : Finset V).erase w ∈ faces Δ 0 := by
    intro w hw
    rw [Sphere.mem_faces]
    refine ⟨hΔ.2 _ heΔ _ (Finset.erase_subset w _), ?_⟩
    have := card_erase_int hw
    omega
  unfold bdMatrix
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ w ∈ (e : Finset V), (∑ s : faces Δ 0,
      (if (s : Finset V) ⊆ R then (1 : ℤ) else 0) *
        (if (e : Finset V).erase w = (s : Finset V) then sign (e : Finset V) w else 0)) =
      (if (e : Finset V).erase w ⊆ R then (1 : ℤ) else 0) * sign (e : Finset V) w := by
    intro w hw
    rw [Finset.sum_eq_single ⟨_, hmem w hw⟩]
    · simp
    · intro b _ hb
      have : (e : Finset V).erase w ≠ (b : Finset V) := fun h => hb (Subtype.ext h.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl hinner]
  by_cases hsub : (e : Finset V) ⊆ R
  · have : ∀ w ∈ (e : Finset V), (if (e : Finset V).erase w ⊆ R then (1 : ℤ) else 0) *
        sign (e : Finset V) w = sign (e : Finset V) w := by
      intro w _
      rw [ite_eq_left ((Finset.erase_subset w _).trans hsub), one_mul]
    rw [Finset.sum_congr rfl this]
    exact sum_sign_pair hec2
  · refine Finset.sum_eq_zero (fun w hw => ?_)
    rw [ite_eq_right, zero_mul]
    intro hsR
    have hne : ((e : Finset V).erase w).Nonempty := by
      rw [← Finset.card_pos]
      have := card_erase_int hw
      omega
    obtain ⟨u, hu⟩ := hne
    exact hsub (hR _ heΔ u (Finset.mem_of_mem_erase hu) (hsR hu))

/-- CONNECTIVITY LEMMA: if `H~_0(Δ) = 0`, every vertex lies in the component of every vertex. -/
theorem mem_compVerts_of_H0 {Δ : Finset (Finset V)} (hΔ : IsComplex Δ)
    (h0 : Subsingleton (homology Δ 0)) {c v : V} (hc : {c} ∈ Δ) (hv : {v} ∈ Δ) :
    v ∈ compVerts Δ c := by
  by_contra hvR
  have hR : ∀ ρ ∈ Δ, ∀ u ∈ ρ, u ∈ compVerts Δ c → ρ ⊆ compVerts Δ c :=
    fun ρ hρ u hu huR => subset_compVerts hΔ hρ hu huR
  have hz : pt Δ v - pt Δ c ∈ LinearMap.ker (bd Δ 0 (0 - 1)) := by
    rw [LinearMap.mem_ker, map_sub]
    funext t
    rw [Pi.sub_apply, bd_pt hv, bd_pt hc]
    rfl
  have h := Subsingleton.elim
    (Submodule.Quotient.mk ⟨pt Δ v - pt Δ c, hz⟩ : homology Δ 0) 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 h
  have := epsR_bd hΔ (compVerts Δ c) hR (0 + 1) (by norm_num) y
  rw [hy] at this
  simp only [Submodule.coe_subtype] at this
  rw [epsR_sub, epsR_pt _ hv, epsR_pt _ hc, ite_eq_right hvR, ite_eq_left (self_mem_compVerts hc)] at this
  norm_num at this

end Conn

theorem component_isPure' (Δ : Finset (Finset V)) (hΔ : IsComplex Δ)
    (hlk : ∀ v : V, {v} ∈ Δ → IsPure (link Δ {v})) (c : V) (hc : {c} ∈ Δ) :
    IsPure (component Δ c) := by
  have hcC : ({c} : Finset V) ∈ component Δ c :=
    mem_component'.2 ⟨hc, Finset.singleton_subset_iff.2 (self_mem_compVerts hc)⟩
  obtain ⟨t, htf, -⟩ := facet_above hcC
  have hdim : dim (component Δ c) = dim (link Δ {c}) + 1 := by
    refine dim_eq_of (mem_facets'.1 htf).1 ?_ ?_
    · rw [card_facet_component hΔ hlk hc htf]; ring
    · intro u hu
      obtain ⟨φ, hφ, huφ⟩ := facet_above hu
      have := card_facet_component hΔ hlk hc hφ
      have := Finset.card_le_card huφ
      omega
  intro φ hφ
  rw [card_facet_component hΔ hlk hc hφ, hdim]
  ring

section CMPure

theorem isCM_link {Δ : Finset (Finset V)} (h : IsCM Δ) {s : Finset V} (hs : s ∈ Δ) :
    IsCM (link Δ s) := by
  refine ⟨Sphere.isComplex_link Δ s h.1 hs, fun t ht i hi => ?_⟩
  have hst : s ∪ t ∈ Δ := by
    rw [Sphere.mem_link] at ht
    rw [Finset.union_comm]
    exact ht.2.2
  rw [Sphere.link_link Δ s t h.1 ht] at hi ⊢
  exact h.2 _ hst i hi

theorem pure_of_dim_le_zero {Δ : Finset (Finset V)} (h : dim Δ ≤ 0) : IsPure Δ := by
  intro s hs
  obtain ⟨hsΔ, hmax⟩ := mem_facets'.1 hs
  have h1 := card_le_dim hsΔ
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · obtain ⟨t, ht, htc⟩ := exists_card_dim ⟨∅, hsΔ⟩
    have := hmax t ht (Finset.empty_subset _)
    subst this
    simp only [Finset.card_empty, Nat.cast_zero] at htc ⊢
    omega
  · have := Finset.card_pos.2 ⟨v, hv⟩
    omega

theorem isPure_of_isCM_aux (n : ℕ) :
    ∀ Δ : Finset (Finset V), IsCM Δ → dim Δ + 1 ≤ n → IsPure Δ := by
  induction n with
  | zero => intro Δ _ hn; exact pure_of_dim_le_zero (by push_cast at hn; omega)
  | succ n ih =>
    intro Δ h hn
    by_cases hd : dim Δ ≤ 0
    · exact pure_of_dim_le_zero hd
    rw [not_le] at hd
    have hlk : ∀ v : V, {v} ∈ Δ → IsPure (link Δ {v}) := fun v hv =>
      ih _ (isCM_link h hv) (by have := dim_link_le h.1 hv; push_cast at hn; omega)
    obtain ⟨t, ht, htc⟩ := exists_card_dim ⟨∅, h.1.1⟩
    have htne : t.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨c, hct⟩ := htne
    have hc : ({c} : Finset V) ∈ Δ := h.1.2 t ht _ (Finset.singleton_subset_iff.2 hct)
    have h0 : Subsingleton (homology Δ 0) := by
      have := h.2 ∅ h.1.1 0 (by rw [Sphere.link_empty]; omega)
      rwa [Sphere.link_empty] at this
    have hcomp : component Δ c = Δ := by
      ext ρ
      rw [mem_component']
      refine ⟨fun hρ => hρ.1, fun hρ => ⟨hρ, fun w hw => ?_⟩⟩
      exact mem_compVerts_of_H0 h.1 h0 hc (h.1.2 ρ hρ _ (Finset.singleton_subset_iff.2 hw))
    have := component_isPure' Δ h.1 hlk c hc
    rwa [hcomp] at this

end CMPure

theorem isPure_of_isCM' (hP : PushFacts)
    (Δ : Finset (Finset V)) (h : IsCM Δ) : IsPure Δ :=
  isPure_of_isCM_aux (dim Δ + 1).toNat Δ h (Int.self_le_toNat _)

end F10.PureConn
