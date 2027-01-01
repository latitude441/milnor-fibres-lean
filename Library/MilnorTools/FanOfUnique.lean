/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FiniteOfFan
public import Library.ParkingComplex.Step1.Sphere

@[expose] public section

/-!
# Complete simplicial fans from unique coordinates, and the fan of a link

HAND PROOF. Let `ρ` give a vector of `E` for each vertex of a finite complex `Φ`. A coordinate
vector `x ≥ 0` is admissible if its support is in a face; its point is `fanPt x = ∑ x_a ρ_a`.

(1) `fan_of_unique`: if each point of `E` has exactly one admissible coordinate vector, then `(ρ,
Φ)` is a complete simplicial fan. Independence on a face `c`: if `∑ f_a ρ_a = ∑ g_a ρ_a` over `c`,
add one large constant to all `f_a` and `g_a`; both vectors become admissible with the same point,
so `f = g`. Two cones meet in the cone of the common face: a point of both has one coordinate
vector, and its support is in both faces. The cones cover `E` by existence. The converse
(`exists_adm`, `adm_inj`) holds for each complete fan.

(2) `exists_big_face`: let `A` be a face, `q` the sum of its vectors and `u ∈ E`. For each `n` take
the coordinates of `n q + u`. There are finitely many faces, so one face `c` serves infinitely many
`n`. On `c` the coordinates are affine in `n`, with a slope `P`, because coordinates over one face
are unique. As they stay `≥ 0` for arbitrarily large `n`, `P ≥ 0`; and `P` has the point `q`. By
uniqueness `P` is `1` on `A` and `0` elsewhere, so `A ⊆ c`.

(3) `linkFan`: the images of the vectors in `E / span(A)` give a complete simplicial fan on the link
of `A`. By (1) existence and uniqueness of admissible coordinates are enough. Existence: apply (2)
to a preimage `u` and drop the coordinates on `A`, which go to `0`. Uniqueness: if two admissible
vectors `x`, `y` on the link have the same image, their points differ by `∑_A m_a ρ_a`; add the
constant `r = ∑ |m_a|` on `A` to `x` and `m_a + r` to `y`. The results are admissible in `Φ` with
the same point, so they are equal, and `x = y` off `A`.

(4) `finrank_link`: the dimension falls by the number of the elements of `A`, by the rank formula
and the independence of the vectors of `A`.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`.
-/

namespace PLSPH

open F1 F74 FANSPHERE P5C511S

section Coord

variable {U ι : Type} [AddCommGroup U] [Module ℝ U]

/-- Nonnegative coordinates with support in a face. -/
def Adm (Φ : Finset (Finset ι)) (x : ι → ℝ) : Prop := (∀ a, 0 ≤ x a) ∧ ∃ c ∈ Φ, ∀ a ∉ c, x a = 0

/-- Extension by zero. -/
noncomputable def ez [DecidableEq ι] (c : Finset ι) (l : ι → ℝ) : ι → ℝ := fun a => if a ∈ c then l a else 0

theorem ez_in [DecidableEq ι] {c : Finset ι} {l : ι → ℝ} {a : ι} (h : a ∈ c) : ez c l a = l a := by unfold ez; simp [h]

theorem ez_out [DecidableEq ι] {c : Finset ι} {l : ι → ℝ} {a : ι} (h : a ∉ c) : ez c l a = 0 := by unfold ez; simp [h]

theorem ez_nonneg [DecidableEq ι] {c : Finset ι} {l : ι → ℝ} (h : ∀ a ∈ c, 0 ≤ l a) (a : ι) : 0 ≤ ez c l a := by
  by_cases ha : a ∈ c
  · rw [ez_in ha]; exact h a ha
  · rw [ez_out ha]

theorem fanPt_ez [DecidableEq ι] (ρ : ι → U) (c : Finset ι) (l : ι → ℝ) : fanPt ρ (ez c l) = ∑ a ∈ c, l a • ρ a := by
  rw [fanPt_eq ρ (s := c) (fun a ha => ez_out ha)]
  exact Finset.sum_congr rfl fun a ha => by rw [ez_in ha]

variable [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}

theorem mem_cone {c : Finset ι} {z : U} : z ∈ coneOf ρ c ↔ ∃ x : ι → ℝ, (∀ a, 0 ≤ x a) ∧ (∀ a ∉ c, x a = 0) ∧ fanPt ρ x = z := by
  constructor
  · rintro ⟨l, h0, rfl⟩
    exact ⟨ez c l, ez_nonneg h0, fun a ha => ez_out ha, fanPt_ez ρ c l⟩
  · rintro ⟨x, h0, h1, rfl⟩
    exact ⟨x, fun a _ => h0 a, fanPt_eq ρ h1⟩

theorem exists_adm (h : IsCompleteFan E ρ Φ) {z : U} (hz : z ∈ E) : ∃ x, Adm Φ x ∧ fanPt ρ x = z := by
  obtain ⟨c, hc, hm⟩ := h.2.2.2.2 z hz
  obtain ⟨x, h0, h1, h2⟩ := mem_cone.1 hm
  exact ⟨x, ⟨h0, c, hc, h1⟩, h2⟩

theorem adm_inj (h : IsCompleteFan E ρ Φ) {x y : ι → ℝ} (hx : Adm Φ x) (hy : Adm Φ y) (he : fanPt ρ x = fanPt ρ y) : x = y := by
  obtain ⟨hx0, c, hc, hxc⟩ := hx
  obtain ⟨hy0, d, hd, hyd⟩ := hy
  exact coord_eq h hc hd hx0 hy0 hxc hyd he

/-- A complex with vectors in `E` such that each point of `E` has exactly one admissible coordinate vector is a complete simplicial fan. -/
theorem fan_of_unique (hΦ : IsComplex Φ) (hE : ∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E) (hex : ∀ z ∈ E, ∃ x, Adm Φ x ∧ fanPt ρ x = z)
    (huniq : ∀ x y, Adm Φ x → Adm Φ y → fanPt ρ x = fanPt ρ y → x = y) : IsCompleteFan E ρ Φ := by
  refine ⟨hΦ, hE, fun c hc => ?_, fun c hc c' hc' => ?_, fun z hz => ?_⟩
  · have key : LinearIndepOn ℝ ρ (c : Set ι) := by
      rw [linearIndepOn_finset_iffₛ]
      intro f g hfg i hi
      let m : ℝ := ∑ j ∈ c, (|f j| + |g j|)
      have hm : ∀ j ∈ c, |f j| + |g j| ≤ m := fun j hj => Finset.single_le_sum (f := fun j => |f j| + |g j|) (fun b _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hj
      have e := huniq (ez c fun j => f j + m) (ez c fun j => g j + m)
        ⟨ez_nonneg fun j hj => by have := hm j hj; have := neg_abs_le (f j); have := abs_nonneg (g j); linarith, c, hc, fun a ha => ez_out ha⟩
        ⟨ez_nonneg fun j hj => by have := hm j hj; have := neg_abs_le (g j); have := abs_nonneg (f j); linarith, c, hc, fun a ha => ez_out ha⟩
        (by rw [fanPt_ez, fanPt_ez]; simp only [add_smul, Finset.sum_add_distrib]; rw [hfg])
      have := congrFun e i
      rw [ez_in hi, ez_in hi] at this
      linarith
    exact key
  · ext z
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx0, hx1, hx2⟩ := mem_cone.1 h1
      obtain ⟨y, hy0, hy1, hy2⟩ := mem_cone.1 h2
      have e := huniq x y ⟨hx0, c, hc, hx1⟩ ⟨hy0, c', hc', hy1⟩ (hx2.trans hy2.symm)
      refine mem_cone.2 ⟨x, hx0, fun a ha => ?_, hx2⟩
      by_cases hac : a ∈ c
      · rw [e]; exact hy1 a fun h => ha (Finset.mem_inter.2 ⟨hac, h⟩)
      · exact hx1 a hac
    · intro h
      obtain ⟨x, hx0, hx1, hx2⟩ := mem_cone.1 h
      exact ⟨mem_cone.2 ⟨x, hx0, fun a ha => hx1 a fun h => ha (Finset.mem_inter.1 h).1, hx2⟩, mem_cone.2 ⟨x, hx0, fun a ha => hx1 a fun h => ha (Finset.mem_inter.1 h).2, hx2⟩⟩
  · obtain ⟨x, ⟨hx0, c, hc, hx1⟩, hx2⟩ := hex z hz
    exact ⟨c, hc, mem_cone.2 ⟨x, hx0, hx1, hx2⟩⟩

end Coord

/-- A cell of the common refinement, given by the set of its nonzero coordinates. -/
@[ext] structure Cell (J : Type) where
  s : Set J

noncomputable instance (J : Type) : LinearOrder (Cell J) := IsWellOrder.linearOrder WellOrderingRel

end PLSPH

namespace PLSPH

open F1 F74 FANSPHERE P5C511S

section Ev

variable {U ι : Type} [AddCommGroup U] [Module ℝ U]

/-- The linear map `x ↦ ∑ a ∈ T, x a • ρ a`. -/
noncomputable def ev (ρ : ι → U) (T : Finset ι) : (ι → ℝ) →ₗ[ℝ] U := ∑ a ∈ T, (LinearMap.proj a : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight (ρ a)

theorem ev_apply (ρ : ι → U) (T : Finset ι) (x : ι → ℝ) : ev ρ T x = ∑ a ∈ T, x a • ρ a := by
  simp [ev, LinearMap.sum_apply]

theorem ev_eq (ρ : ι → U) {T : Finset ι} {x : ι → ℝ} (h : ∀ a ∉ T, x a = 0) : ev ρ T x = fanPt ρ x := by
  rw [ev_apply, fanPt_eq ρ h]

end Ev

end PLSPH

namespace PLSPH

open F1 F74 FANSPHERE P5C511S

section Link

variable {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}

theorem ray_mem_span {A : Finset ι} {a : ι} (ha : a ∈ A) : ρ a ∈ Submodule.span ℝ (ρ '' (A : Set ι)) := Submodule.subset_span ⟨a, ha, rfl⟩

theorem mem_span_exists {A : Finset ι} {z : U} (hz : z ∈ Submodule.span ℝ (ρ '' (A : Set ι))) : ∃ m : ι → ℝ, z = ∑ a ∈ A, m a • ρ a := by
  have h : Submodule.span ℝ (ρ '' (A : Set ι)) ≤ LinearMap.range (ev ρ A) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ A := ha
    exact ⟨ez {a} fun _ => 1, by rw [ev_eq ρ (fun b hb => ez_out fun h => hb (Finset.mem_singleton.1 h ▸ ha')), fanPt_ez]; simp⟩
  obtain ⟨m, hm⟩ := h hz
  exact ⟨m, by rw [← hm, ev_apply]⟩

theorem span_le_of_face (h : IsCompleteFan E ρ Φ) {A : Finset ι} (hA : A ∈ Φ) : Submodule.span ℝ (ρ '' (A : Set ι)) ≤ E := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, ha, rfl⟩
  exact h.2.1 A hA a ha

/-- For each `u` in `E` there are a face `c` that contains `A` and coordinates over `c` of a point `n q + u`, where `q` is the sum of the vectors of `A`. -/
theorem exists_big_face (h : IsCompleteFan E ρ Φ) {A : Finset ι} (hA : A ∈ Φ) {u : U} (hu : u ∈ E) :
    ∃ (n : ℕ) (c : Finset ι) (y : ι → ℝ), c ∈ Φ ∧ A ⊆ c ∧ (∀ a, 0 ≤ y a) ∧ (∀ a ∉ c, y a = 0) ∧ fanPt ρ y = (n : ℝ) • (∑ a ∈ A, ρ a) + u := by
  let q : U := ∑ a ∈ A, ρ a
  have hq : q ∈ E := E.sum_mem fun a ha => h.2.1 A hA a ha
  have h1 : ∀ n : ℕ, ∃ p : (ι → ℝ) × ↥Φ, (∀ a, 0 ≤ p.1 a) ∧ (∀ a ∉ p.2.1, p.1 a = 0) ∧ fanPt ρ p.1 = (n : ℝ) • q + u := fun n => by
    obtain ⟨y, ⟨h0, c, hc, h1⟩, h2⟩ := exists_adm h (E.add_mem (E.smul_mem (n : ℝ) hq) hu)
    exact ⟨(y, ⟨c, hc⟩), h0, h1, h2⟩
  choose p hp0 hp1 hp2 using h1
  obtain ⟨⟨c, hc⟩, hinf⟩ := Finite.exists_infinite_fiber fun n => (p n).2
  have hS : ((fun n => (p n).2) ⁻¹' {(⟨c, hc⟩ : ↥Φ)}).Infinite := Set.infinite_coe_iff.1 hinf
  have hSc : ∀ n ∈ (fun n => (p n).2) ⁻¹' {(⟨c, hc⟩ : ↥Φ)}, ∀ a ∉ c, (p n).1 a = 0 := fun n hn a ha => by
    have e : (p n).2 = ⟨c, hc⟩ := hn
    exact hp1 n a (by rw [e]; exact ha)
  obtain ⟨n0, hn0⟩ := hS.nonempty
  obtain ⟨n1, hn1, h01⟩ := hS.exists_gt n0
  have hpos : (0 : ℝ) < (n1 : ℝ) - n0 := sub_pos.2 (Nat.cast_lt.2 h01)
  let P : ι → ℝ := ((n1 : ℝ) - n0)⁻¹ • ((p n1).1 - (p n0).1)
  have hPc : ∀ a ∉ c, P a = 0 := fun a ha => by simp [P, hSc n1 hn1 a ha, hSc n0 hn0 a ha]
  have hPq : ev ρ c P = q := by
    have : ev ρ c P = ((n1 : ℝ) - n0)⁻¹ • (ev ρ c (p n1).1 - ev ρ c (p n0).1) := by rw [← map_sub, ← map_smul]
    rw [this, ev_eq ρ (hSc n1 hn1), ev_eq ρ (hSc n0 hn0), hp2, hp2]
    have e : (n1 : ℝ) • q + u - ((n0 : ℝ) • q + u) = ((n1 : ℝ) - n0) • q := by rw [sub_smul]; abel
    rw [e, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  have hline : ∀ m ∈ (fun n => (p n).2) ⁻¹' {(⟨c, hc⟩ : ↥Φ)}, ∀ a, (p m).1 a = (p n0).1 a + ((m : ℝ) - n0) * P a := fun m hm a => by
    have hz : ∀ a ∉ c, ((p n0).1 + ((m : ℝ) - n0) • P) a = 0 := fun a ha => by simp [hSc n0 hn0 a ha, hPc a ha]
    have e : (p m).1 = (p n0).1 + ((m : ℝ) - n0) • P := by
      refine coord_unique h hc (hSc m hm) hz ?_
      rw [← ev_eq ρ hz, map_add, map_smul, hPq, ev_eq ρ (hSc n0 hn0), hp2, hp2, sub_smul]
      abel
    have := congrFun e a
    simpa using this
  have hP0 : ∀ a, 0 ≤ P a := fun a => by
    by_contra hn
    push Not at hn
    obtain ⟨k, hk⟩ := exists_nat_gt ((n0 : ℝ) + (p n0).1 a / (-P a))
    obtain ⟨m, hm, hkm⟩ := hS.exists_gt k
    have h2 : (n0 : ℝ) + (p n0).1 a / (-P a) < m := hk.trans (Nat.cast_lt.2 hkm)
    have h3 : (p n0).1 a / (-P a) < (m : ℝ) - n0 := by linarith
    rw [div_lt_iff₀ (neg_pos.2 hn)] at h3
    have h4 := hline m hm a
    have h5 := hp0 m a
    linarith
  have hP1 : P = ez A fun _ => 1 := by
    refine adm_inj h ⟨hP0, c, hc, hPc⟩ ⟨ez_nonneg fun _ _ => zero_le_one, A, hA, fun a ha => ez_out ha⟩ ?_
    rw [← ev_eq ρ hPc, hPq, fanPt_ez]
    simp [q]
  refine ⟨n0, c, (p n0).1, hc, fun a ha => ?_, hp0 n0, hSc n0 hn0, hp2 n0⟩
  by_contra hn
  have e1 := hPc a hn
  rw [hP1, ez_in ha] at e1
  exact one_ne_zero e1

/-- Lemma 4.4: the images of the vectors of the link of `A` in the quotient by the span of the vectors of `A` give a complete simplicial fan on the link of `A`. -/
theorem linkFan (h : IsCompleteFan E ρ Φ) {A : Finset ι} (hA : A ∈ Φ) :
    IsCompleteFan (E.map (Submodule.span ℝ (ρ '' (A : Set ι))).mkQ) (fun v => (Submodule.span ℝ (ρ '' (A : Set ι))).mkQ (ρ v)) (link Φ A) := by
  let N := Submodule.span ℝ (ρ '' (A : Set ι))
  have hmem : ∀ t, t ∈ link Φ A ↔ t ∈ Φ ∧ Disjoint t A ∧ t ∪ A ∈ Φ := fun t => by unfold link; rw [Finset.mem_filter]
  have hN0 : ∀ a ∈ A, N.mkQ (ρ a) = 0 := fun a ha => (Submodule.Quotient.mk_eq_zero N).2 (ray_mem_span ha)
  have hpt : ∀ (B : Finset ι) (x : ι → ℝ), (∀ a ∉ B, x a = 0) → fanPt (fun v => N.mkQ (ρ v)) x = N.mkQ (fanPt ρ x) := fun B x hx => by
    rw [fanPt_eq _ hx, fanPt_eq _ hx, map_sum]
    exact Finset.sum_congr rfl fun a _ => (map_smul _ _ _).symm
  refine fan_of_unique (F1.Sphere.isComplex_link Φ A h.1 hA) (fun c hc a ha => ?_) (fun z hz => ?_) fun x y hx hy he => ?_
  · exact Submodule.mem_map_of_mem (h.2.1 c ((hmem c).1 hc).1 a ha)
  · obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hz
    obtain ⟨n, c, y, hc, hAc, hy0, hy1, hy2⟩ := exists_big_face h hA hu
    refine ⟨ez (c \ A) y, ⟨ez_nonneg fun a _ => hy0 a, c \ A, (hmem _).2 ⟨h.1.2 c hc _ Finset.sdiff_subset, Finset.sdiff_disjoint, ?_⟩, fun a ha => ez_out ha⟩, ?_⟩
    · rw [Finset.sdiff_union_of_subset hAc]; exact hc
    · have e1 : ∑ a ∈ c, y a • N.mkQ (ρ a) = ∑ a ∈ c \ A, y a • N.mkQ (ρ a) := by
        refine (Finset.sum_subset Finset.sdiff_subset fun a ha hn => ?_).symm
        have : a ∈ A := by by_contra h'; exact hn (Finset.mem_sdiff.2 ⟨ha, h'⟩)
        rw [hN0 a this, smul_zero]
      change fanPt (fun v => N.mkQ (ρ v)) _ = N.mkQ u
      rw [fanPt_ez, ← e1, ← fanPt_eq (fun v => N.mkQ (ρ v)) hy1, hpt c y hy1, hy2, map_add, map_smul, map_sum, Finset.sum_eq_zero hN0, smul_zero, zero_add]
  · obtain ⟨hx0, B, hB, hx1⟩ := hx
    obtain ⟨hy0, B', hB', hy1⟩ := hy
    have he' : N.mkQ (fanPt ρ x) = N.mkQ (fanPt ρ y) := by rw [← hpt B x hx1, ← hpt B' y hy1]; exact he
    obtain ⟨m, hm⟩ := mem_span_exists ((Submodule.Quotient.eq N).1 he')
    let r : ℝ := ∑ a ∈ A, |m a|
    have hr : ∀ a ∈ A, |m a| ≤ r := fun a ha => Finset.single_le_sum (f := fun a => |m a|) (fun b _ => abs_nonneg _) ha
    have hr0 : 0 ≤ r := Finset.sum_nonneg fun b _ => abs_nonneg _
    have key : ∀ (D : Finset ι) (w l : ι → ℝ), D ∈ link Φ A → (∀ a, 0 ≤ w a) → (∀ a ∉ D, w a = 0) → (∀ a ∈ A, 0 ≤ l a) →
        Adm Φ (w + ez A l) ∧ fanPt ρ (w + ez A l) = fanPt ρ w + ∑ a ∈ A, l a • ρ a := fun D w l hD hw0 hw1 hl => by
      have z1 : ∀ a ∉ D ∪ A, w a = 0 := fun a ha => hw1 a fun h' => ha (Finset.mem_union_left _ h')
      have z2 : ∀ a ∉ D ∪ A, ez A l a = 0 := fun a ha => ez_out fun h' => ha (Finset.mem_union_right _ h')
      have z3 : ∀ a ∉ D ∪ A, (w + ez A l) a = 0 := fun a ha => by rw [Pi.add_apply, z1 a ha, z2 a ha, add_zero]
      refine ⟨⟨fun a => add_nonneg (hw0 a) (ez_nonneg hl a), D ∪ A, ((hmem D).1 hD).2.2, z3⟩, ?_⟩
      rw [← ev_eq ρ z3, map_add, ev_eq ρ z1, ev_eq ρ z2, fanPt_ez]
    obtain ⟨a1, a2⟩ := key B x (fun _ => r) hB hx0 hx1 fun _ _ => hr0
    obtain ⟨b1, b2⟩ := key B' y (fun a => m a + r) hB' hy0 hy1 fun a ha => by have := hr a ha; have := neg_abs_le (m a); linarith
    have e : x + ez A (fun _ => r) = y + ez A fun a => m a + r := by
      refine adm_inj h a1 b1 ?_
      rw [a2, b2]
      simp only [add_smul, Finset.sum_add_distrib]
      rw [← hm]; abel
    funext a
    by_cases ha : a ∈ A
    · rw [hx1 a fun h' => Finset.disjoint_left.1 ((hmem B).1 hB).2.1 h' ha, hy1 a fun h' => Finset.disjoint_left.1 ((hmem B').1 hB').2.1 h' ha]
    · have := congrFun e a
      rw [Pi.add_apply, Pi.add_apply, ez_out ha, ez_out ha, add_zero, add_zero] at this
      exact this

/-- The dimension of the space of the link fan. -/
theorem finrank_link (h : IsCompleteFan E ρ Φ) {A : Finset ι} (hA : A ∈ Φ) :
    Module.finrank ℝ (E.map (Submodule.span ℝ (ρ '' (A : Set ι))).mkQ) + A.card = Module.finrank ℝ E := by
  have := finite_of_fan h
  let N := Submodule.span ℝ (ρ '' (A : Set ι))
  have h1 := LinearMap.finrank_range_add_finrank_ker (N.mkQ ∘ₗ E.subtype)
  have h2 : LinearMap.range (N.mkQ ∘ₗ E.subtype) = E.map N.mkQ := by rw [LinearMap.range_comp, Submodule.range_subtype]
  have h3 : LinearMap.ker (N.mkQ ∘ₗ E.subtype) = Submodule.comap E.subtype N := by rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h4 : Module.finrank ℝ (Submodule.comap E.subtype N) = A.card := by
    rw [(Submodule.comapSubtypeEquivOfLe (span_le_of_face h hA)).finrank_eq]
    have e : ρ '' (A : Set ι) = Set.range fun a : A => ρ (a : ι) := by ext z; simp
    change Module.finrank ℝ (Submodule.span ℝ (ρ '' (A : Set ι))) = _
    rw [e, finrank_span_eq_card (h.2.2.1 A hA), Fintype.card_coe]
  rw [h2, h3, h4] at h1
  exact h1

end Link

end PLSPH

namespace PLSPH

open F1 F74 FANSPHERE P5C511S

section CellAct

variable {J G : Type} [Group G] [MulAction G J]

/-- The action on cells: the image of the set of coordinates. -/
instance cellAct : MulAction G (Cell J) where
  smul g K := ⟨{j | g⁻¹ • j ∈ K.s}⟩
  one_smul K := Cell.ext (by ext j; change (1 : G)⁻¹ • j ∈ K.s ↔ j ∈ K.s; rw [inv_one, one_smul])
  mul_smul g h K := Cell.ext (by ext j; change (g * h)⁻¹ • j ∈ K.s ↔ h⁻¹ • g⁻¹ • j ∈ K.s; rw [mul_inv_rev, mul_smul])

variable {W : Set (J → ℝ)}

end CellAct

end PLSPH
