/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.Basic
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Coefficients in simplicial cones

HAND PROOF. Let the rays of a face be linearly independent. (1) Two combinations over the face that are equal have the same coefficients. The cone of
a face lies in the cone of each larger face. A combination with a negative coefficient is not in the cone of the face, and a combination with all
coefficients positive is not in the cone of a smaller face. (2) `eps_avoid`: if a point `a` lies outside finitely many cones, each on as many
independent rays as the dimension, then `a + ε d` lies outside all of them for all small `ε > 0`. The rays of one face are a basis. Some coordinate of
`a` is negative, the coordinates of `a + ε d` are affine functions of `ε`, so this coordinate stays negative for small `ε`. Take the least of the
finitely many bounds.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F76.Coord

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Generic

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*}

private theorem exists_eps_of_finset {α : Type*} (s : Finset α) (P : α → ℝ → Prop)
    (hP : ∀ x ∈ s, ∃ e : ℝ, 0 < e ∧ ∀ ε : ℝ, 0 < ε → ε < e → P x ε) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < e₀ → ∀ x ∈ s, P x ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun ε _ _ x hx => absurd hx (by simp)⟩
  | insert a s ha ih =>
    obtain ⟨e, he, hPe⟩ := ih (fun x hx => hP x (Finset.mem_insert_of_mem hx))
    obtain ⟨e', he', hPe'⟩ := hP a (Finset.mem_insert_self a s)
    refine ⟨min e e', lt_min he he', ?_⟩
    intro ε hε hεlt x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hPe' ε hε (lt_of_lt_of_le hεlt (min_le_right _ _))
    · exact hPe ε hε (lt_of_lt_of_le hεlt (min_le_left _ _)) x hx

private theorem exists_basis_of_face [FiniteDimensional ℝ U] {ρ : ι → U} {c : Finset ι}
    (hind : LinearIndependent ℝ (fun x : c => ρ (x : ι))) (hcard : c.card = Module.finrank ℝ U) :
    ∃ b : Module.Basis c ℝ U, ∀ v : c, b v = ρ v :=
  ⟨basisOfLinearIndependentOfCardEqFinrank' (fun x : c => ρ (x : ι)) hind
      (by rw [Fintype.card_coe]; exact hcard),
    fun v => by rw [coe_basisOfLinearIndependentOfCardEqFinrank']⟩

private theorem repr_nonneg_of_mem_coneOf {ρ : ι → U} {c : Finset ι} (b : Module.Basis c ℝ U)
    (hb : ∀ v : c, b v = ρ v) {x : U} (hx : x ∈ coneOf ρ c) (v : c) : 0 ≤ b.repr x v := by
  obtain ⟨l, hl, rfl⟩ := hx
  have e : ∑ a ∈ c, l a • ρ a = ∑ w : c, l w • b w := by
    rw [← Finset.sum_coe_sort c (fun a => l a • ρ a)]
    exact Finset.sum_congr rfl (fun w _ => by rw [hb w])
  rw [e, b.repr_sum_self]
  exact hl v v.2

private theorem exists_repr_neg_of_not_mem {ρ : ι → U} {c : Finset ι} (b : Module.Basis c ℝ U)
    (hb : ∀ v : c, b v = ρ v) {x : U} (hx : x ∉ coneOf ρ c) : ∃ v : c, b.repr x v < 0 := by
  classical
  by_contra hcon
  push Not at hcon
  apply hx
  refine ⟨fun a => if h : a ∈ c then b.repr x ⟨a, h⟩ else 0, fun a ha => by simp [ha, hcon], ?_⟩
  conv_lhs => rw [← b.sum_repr x]
  rw [← Finset.sum_coe_sort c]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp [hb w]

/-- COEFFICIENTS ARE UNIQUE on a face with linearly independent rays: two combinations over `c` that agree have the same
coefficients at every vertex of `c`. -/
theorem coeff_eq_of_sum_eq {ρ : ι → U} {c : Finset ι}
    (hind : LinearIndependent ℝ (fun a : c => ρ (a : ι))) {l l' : ι → ℝ}
    (h : ∑ a ∈ c, l a • ρ a = ∑ a ∈ c, l' a • ρ a) : ∀ a ∈ c, l a = l' a := by
  have hind' : LinearIndepOn ℝ ρ (c : Set ι) := hind
  intro a ha
  have h0 : ∑ i ∈ c, (fun x => l x - l' x) i • ρ i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  exact sub_eq_zero.1 (linearIndepOn_finset_iff.1 hind' (fun x => l x - l' x) h0 a ha)

/-- The cone of a face lies in the cone of every larger face (extend the coefficients by `0`). -/
theorem coneOf_mono {ρ : ι → U} {s c : Finset ι} (h : s ⊆ c) : coneOf ρ s ⊆ coneOf ρ c := by
  classical
  rintro x ⟨l, hl, rfl⟩
  refine ⟨fun a => if a ∈ s then l a else 0, fun a _ => ?_, ?_⟩
  · by_cases has : a ∈ s
    · simp only [ite_eq_left has]; exact hl a has
    · simp only [ite_eq_right has, le_refl]
  · calc ∑ a ∈ s, l a • ρ a = ∑ a ∈ s, (if a ∈ s then l a else 0) • ρ a :=
          Finset.sum_congr rfl (fun a ha => by rw [ite_eq_left ha])
      _ = ∑ a ∈ c, (if a ∈ s then l a else 0) • ρ a :=
          Finset.sum_subset h (fun a _ has => by rw [ite_eq_right has, zero_smul])

/-- A combination over a face with independent rays and one NEGATIVE coefficient is not in the cone of that face. -/
theorem sum_not_mem_coneOf_of_neg {ρ : ι → U} {c : Finset ι}
    (hind : LinearIndependent ℝ (fun a : c => ρ (a : ι))) {l : ι → ℝ} {a : ι} (ha : a ∈ c) (hl : l a < 0) :
    ∑ b ∈ c, l b • ρ b ∉ coneOf ρ c := by
  rintro ⟨l2, hl2, he⟩
  have h2 : l a = l2 a := coeff_eq_of_sum_eq hind he a ha
  linarith [hl2 a ha]

/-- A combination over a face with independent rays and ALL coefficients positive lies in the cone of no proper
subface (FanCert's `p_generic` at that face). -/
theorem sum_not_mem_coneOf_of_ssubset {ρ : ι → U} {c s : Finset ι}
    (hind : LinearIndependent ℝ (fun a : c => ρ (a : ι))) {l : ι → ℝ} (hl : ∀ a ∈ c, 0 < l a) (hs : s ⊂ c) :
    ∑ b ∈ c, l b • ρ b ∉ coneOf ρ s := by
  classical
  rintro ⟨l2, hl2, he⟩
  obtain ⟨b, hbc, hbs⟩ := Finset.exists_of_ssubset hs
  have hsub : s ⊆ c := (Finset.ssubset_iff_subset_ne.1 hs).1
  have hsum : ∑ x ∈ s, l2 x • ρ x = ∑ x ∈ c, (if x ∈ s then l2 x else 0) • ρ x := by
    calc ∑ x ∈ s, l2 x • ρ x = ∑ x ∈ s, (if x ∈ s then l2 x else 0) • ρ x :=
          Finset.sum_congr rfl (fun x hx => by rw [ite_eq_left hx])
      _ = ∑ x ∈ c, (if x ∈ s then l2 x else 0) • ρ x :=
          Finset.sum_subset hsub (fun x _ hx => by rw [ite_eq_right hx, zero_smul])
  have h2 : l b = if b ∈ s then l2 b else 0 := coeff_eq_of_sum_eq hind (he.trans hsum) b hbc
  rw [ite_eq_right hbs] at h2
  linarith [hl b hbc]

/-- THE EPS ARGUMENT (P10 step (4); no topology): a point `a` outside finitely many FULL simplicial cones (independent
rays, as many as the dimension, so a basis each) stays outside all of them after a small push `a + ε d`: in the basis of
a face the coordinates of `a + ε d` are affine in `ε`, and one coordinate of `a` is negative. -/
theorem eps_avoid [FiniteDimensional ℝ U] {ρ : ι → U} {Φ : Finset (Finset ι)} (a d : U)
    (hind : ∀ c ∈ Φ, LinearIndependent ℝ (fun x : c => ρ (x : ι)))
    (hcard : ∀ c ∈ Φ, c.card = Module.finrank ℝ U)
    (ha : ∀ c ∈ Φ, a ∉ coneOf ρ c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ c ∈ Φ, a + ε • d ∉ coneOf ρ c := by
  have key : ∀ c ∈ Φ, ∃ e : ℝ, 0 < e ∧ ∀ ε : ℝ, 0 < ε → ε < e → a + ε • d ∉ coneOf ρ c := by
    intro c hc
    obtain ⟨b, hb⟩ := exists_basis_of_face (hind c hc) (hcard c hc)
    obtain ⟨v, hv⟩ := exists_repr_neg_of_not_mem b hb (ha c hc)
    refine ⟨if b.repr d v ≤ 0 then 1 else -(b.repr a v) / b.repr d v, ?_, ?_⟩
    · split_ifs with hβ
      · exact one_pos
      · exact div_pos (neg_pos.2 hv) (not_le.1 hβ)
    · intro ε hε hεlt hmem
      have h1 := repr_nonneg_of_mem_coneOf b hb hmem v
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
      split_ifs at hεlt with hβ
      · nlinarith [mul_le_mul_of_nonneg_left hβ hε.le]
      · rw [lt_div_iff₀ (not_le.1 hβ)] at hεlt
        linarith
  exact exists_eps_of_finset Φ (fun c ε => a + ε • d ∉ coneOf ρ c) key

end Generic

end F76.Coord
