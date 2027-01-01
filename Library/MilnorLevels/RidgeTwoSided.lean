/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SheetMemFacets

@[expose] public section

/-!
# In a complete simplicial fan each ridge has two facets, on opposite sides

HAND PROOF. Let `F` be a facet with the ridge `F \ {v}`, and let `p` be the sum of the rays of the ridge. Move from `p` a little to the side away from `v`. The fan is complete, so finitely many cones cover these points, and one cone holds points
arbitrarily near to `p`. This cone is closed, so it holds `p`; by the rule for the intersection of cones it has the ridge as a face, and it is not `F` (`closed_of_fan`). For the sides (`twoSided_of_fan`): let two
facets have the ridge in common. Their cones meet only in the cone of the ridge. So a linear function that is `0` on the ridge and positive on the extra ray of one facet is negative on the extra ray of the other (`SIGFAN.sep_of_fan`).

FIDELITY. This is a support file; it states no printed result.
-/

namespace L88E

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Abstract

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- First half of (R): every ridge `c - a` of a facet `c` lies in exactly one other facet. -/
def RidgeClosed (Φ : Finset (Finset ι)) : Prop :=
  ∀ c ∈ facets Φ, ∀ a ∈ c, ∃! c', c' ∈ facets Φ ∧ c' ≠ c ∧ c.erase a ⊆ c'

/-- Second half of (R): the two facets at a ridge lie strictly on opposite sides of it. -/
def RidgeTwoSided (ρ : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  ∀ c ∈ facets Φ, ∀ a ∈ c, ∀ c' ∈ facets Φ, c' ≠ c → c.erase a ⊆ c' →
    ∃ ℓ : U →ₗ[ℝ] ℝ, ℓ (ρ a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (ρ b) = 0) ∧ ∀ b ∈ c', b ∉ c → ℓ (ρ b) < 0

end Abstract

end L88E

namespace L88E

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Converse

variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι]

/-- In a complete simplicial fan in `E` the two facets at a ridge lie strictly on opposite sides. -/
theorem twoSided_of_fan {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (h : IsCompleteFan E ρ Φ) : RidgeTwoSided ρ Φ := by
  classical
  intro c hc a ha c' hc' hne hsub
  have hcF := (Finset.mem_filter.1 hc).1
  have hcF' := (Finset.mem_filter.1 hc').1
  have hcard : c'.card = c.card := (HXT6.card_facet h c' hc').trans (HXT6.card_facet h c hc).symm
  obtain ⟨a', ha'c', ha'c, hins, hnew⟩ := F79.Kit.ridge_new c c' hcard a ha hne hsub
  let g : ι → E := fun b => if hb : ρ b ∈ E then ⟨ρ b, hb⟩ else 0
  have hg : ∀ d ∈ Φ, ∀ b ∈ d, (g b : U) = ρ b := fun d hd b hb => by
    simp only [g, h.2.1 d hd b hb, ↓reduceDIte]
  have hli : ∀ d ∈ Φ, LinearIndependent ℝ (fun x : d => g (x : ι)) := fun d hd => by
    refine LinearIndependent.of_comp E.subtype ?_
    have h1 : (E.subtype ∘ fun x : d => g (x : ι)) = fun x : d => ρ (x : ι) := funext fun x => hg d hd x x.2
    rw [h1]
    exact h.2.2.1 d hd
  have hcone : ∀ d ∈ Φ, ∀ x : E, x ∈ coneOf g d ↔ (x : U) ∈ coneOf ρ d := by
    intro d hd x
    have h2 : ∀ l : ι → ℝ, ((∑ b ∈ d, l b • g b : E) : U) = ∑ b ∈ d, l b • ρ b := fun l => by
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun b hb => by rw [Submodule.coe_smul, hg d hd b hb]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l, hl, h2 l⟩
    · rintro ⟨l, hl, hx⟩
      exact ⟨l, hl, Subtype.ext (hx.trans (h2 l).symm)⟩
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (fun x : c => g (x : ι))) := by
    refine ((hli c hcF).span_eq_top_of_card_eq_finrank' ?_).ge
    rw [Fintype.card_coe, HXT6.card_facet h c hc]
  have hic : c ∩ c' = c.erase a := by
    rw [hins]
    ext x
    rw [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, rfl | h2⟩
      · exact absurd h1 ha'c
      · exact h2
    · exact fun h => ⟨Finset.mem_of_mem_erase h, Or.inr h⟩
  have heF : c.erase a ∈ Φ := h.1.2 c hcF _ (Finset.erase_subset _ _)
  obtain ⟨ℓ, h1, h0, hneg⟩ := SIGFAN.sep_of_fan g c c' a a' ha ha'c hins (hli c hcF) (hli c' hcF') hsp (by
    rintro x ⟨hx, hx'⟩
    rw [hcone _ heF, ← hic, ← h.2.2.2.1 c hcF c' hcF']
    exact ⟨(hcone c hcF x).1 hx, (hcone c' hcF' x).1 hx'⟩)
  obtain ⟨L, hL⟩ := ℓ.exists_extend
  have hLg : ∀ d ∈ Φ, ∀ b ∈ d, L (ρ b) = ℓ (g b) := fun d hd b hb => by
    rw [← hL, LinearMap.comp_apply, Submodule.subtype_apply, hg d hd b hb]
  refine ⟨L, (hLg c hcF a ha).trans h1, fun b hb => (hLg c hcF b (Finset.mem_of_mem_erase hb)).trans (h0 b hb), fun b hb hbc => ?_⟩
  rw [hLg c' hcF' b hb, hnew b hb hbc]
  exact hneg

/-- In a complete simplicial fan in `E` every ridge lies in exactly two facets. -/
theorem closed_of_fan {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (h : IsCompleteFan E ρ Φ) : RidgeClosed Φ := by
  classical
  intro c hc a ha
  have hcF := (Finset.mem_filter.1 hc).1
  set e := c.erase a with he
  have heF : e ∈ Φ := h.1.2 c hcF _ (Finset.erase_subset _ _)
  have hspan : ∀ d ∈ facets Φ, ∀ x ∈ E, x ∈ Submodule.span ℝ (ρ '' (d : Set ι)) := fun d hd x hx => by
    rw [HXT6.span_facet h d hd]; exact hx
  let w : U := ∑ b ∈ e, (1 : ℝ) • ρ b
  have hw : w ∈ E := Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (h.2.1 e heF b hb)
  have haE : ρ a ∈ E := h.2.1 c hcF a ha
  obtain ⟨c', hc', hinf⟩ := HXT6.ray_lemma h w (-ρ a) hw (E.neg_mem haE)
  have hcF' := (Finset.mem_filter.1 hc').1
  have hwc : w ∈ coneOf ρ c' := by
    refine ⟨HXT6.coordIn ρ c' w, fun b hb => ?_, (HXT6.coordIn_spec h c' hcF' w (hspan c' hc' w hw)).1⟩
    by_contra hneg
    push Not at hneg
    obtain ⟨N, hN⟩ := exists_nat_gt (HXT6.coordIn ρ c' (-ρ a) b / (-HXT6.coordIn ρ c' w b))
    obtain ⟨n, hn, hnN⟩ := hinf.exists_gt N
    obtain ⟨l, hl, hle⟩ := hn
    have h1 := (HXT6.coordIn_spec h c' hcF' _ (hspan c' hc' _ (E.add_mem (E.smul_mem (n : ℝ) hw) (E.neg_mem haE)))).2 l hle b hb
    rw [HXT6.coordIn_add h hcF' (hspan c' hc' _ (E.smul_mem _ hw)) (hspan c' hc' _ (E.neg_mem haE)) hb,
      HXT6.coordIn_smul h hcF' _ (hspan c' hc' _ hw) hb] at h1
    have h2 := hl b hb
    have h3 : (0 : ℝ) < -HXT6.coordIn ρ c' w b := neg_pos.2 hneg
    rw [div_lt_iff₀ h3] at hN
    have h4 : (N : ℝ) < n := by exact_mod_cast hnN
    nlinarith
  have hsub : e ⊆ c' := by
    have h1 : w ∈ coneOf ρ (e ∩ c') := by
      rw [← h.2.2.2.1 e heF c' hcF']
      exact ⟨⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩, hwc⟩
    by_contra hns
    have h2 : e ∩ c' ⊂ e := Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun h3 => hns (h3 ▸ Finset.inter_subset_right)⟩
    exact F76.Coord.sum_not_mem_coneOf_of_ssubset (h.2.2.1 e heF) (l := fun _ => 1) (fun _ _ => zero_lt_one) h2 h1
  have hne : c' ≠ c := by
    rintro rfl
    obtain ⟨n, l, hl, hle⟩ := hinf.nonempty
    have h1 : (n : ℝ) • w + -ρ a = ∑ b ∈ c', (if b = a then (-1 : ℝ) else n) • ρ b := by
      rw [← Finset.add_sum_erase c' _ ha, ite_eq_left rfl, neg_one_smul, add_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hb), one_smul]
    have hs := HXT6.coordIn_spec h c' hcF _ (hspan c' hc _ (E.add_mem (E.smul_mem (n : ℝ) hw) (E.neg_mem haE)))
    have h2 := (hs.2 l hle a ha).trans (hs.2 _ h1 a ha).symm
    rw [ite_eq_left rfl] at h2
    have := hl a ha
    linarith
  refine ⟨c', ⟨hc', hne, hsub⟩, ?_⟩
  rintro d ⟨hd, hdne, hdsub⟩
  have hdF := (Finset.mem_filter.1 hd).1
  have key : ∀ d ∈ facets Φ, d ≠ c → e ⊆ d → ∃ a' ∉ c, d = insert a' e ∧ ∃ m : ι → ℝ, ∃ t : ℝ, 0 < t ∧
      t • ρ a' = -ρ a + ∑ b ∈ e, m b • ρ b := by
    intro d hd hdne hdsub
    have hcard : d.card = c.card := (HXT6.card_facet h d hd).trans (HXT6.card_facet h c hc).symm
    obtain ⟨a', ha'd, ha'c, hins, -⟩ := F79.Kit.ridge_new c d hcard a ha hdne hdsub
    obtain ⟨ℓ, h1, h0, hneg⟩ := twoSided_of_fan h c hc a ha d hd hdne hdsub
    have hneg := hneg a' ha'd ha'c
    have hs := (HXT6.coordIn_spec h c hcF _ (hspan c hc _ (h.2.1 d (Finset.mem_filter.1 hd).1 a' ha'd))).1
    set m := HXT6.coordIn ρ c (ρ a')
    have hma : ℓ (ρ a') = m a := by
      conv_lhs => rw [hs]
      rw [map_sum, Finset.sum_eq_single a, map_smul, h1, smul_eq_mul, mul_one]
      · intro b hb hba
        rw [map_smul, h0 b (Finset.mem_erase.2 ⟨hba, hb⟩), smul_zero]
      · exact fun h => absurd ha h
    refine ⟨a', ha'c, hins, fun b => (-m a)⁻¹ * m b, (-m a)⁻¹, inv_pos.2 (by linarith), ?_⟩
    conv_lhs => rw [hs, ← Finset.add_sum_erase c _ ha, smul_add, smul_smul, Finset.smul_sum]
    have h2 : (-m a)⁻¹ * m a = -1 := by
      have h3 : m a ≠ 0 := by linarith
      field_simp
    rw [h2, neg_one_smul]
    congr 1
    exact Finset.sum_congr rfl fun b _ => smul_smul _ _ _
  obtain ⟨a1, ha1, hd1, m1, t1, ht1, hm1⟩ := key c' hc' hne hsub
  obtain ⟨a2, ha2, hd2, m2, t2, ht2, hm2⟩ := key d hd hdne hdsub
  have hae : ∀ x ∉ c, x ∉ e := fun x hx hxe => hx (Finset.mem_of_mem_erase hxe)
  let T : ℝ := ∑ b ∈ e, (|m1 b| + |m2 b|)
  have hT : ∀ b ∈ e, |m1 b| + |m2 b| ≤ T := fun b hb =>
    Finset.single_le_sum (f := fun b => |m1 b| + |m2 b|) (fun b _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hb
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun b _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hz := HXT13.coeff_global_unique h hcF' hdF
    (fun b => if b = a1 then t1 else if b ∈ e then T else 0)
    (fun b => if b = a2 then t2 else if b ∈ e then T + m1 b - m2 b else 0)
    (fun b => by split_ifs <;> linarith)
    (fun b => by
      split_ifs with h1 h2
      · exact ht2.le
      · have := hT b h2
        have h3 := neg_abs_le (m1 b)
        have h4 := le_abs_self (m2 b)
        linarith
      · exact le_rfl)
    (fun b hb => by
      rw [hd1, Finset.mem_insert, not_or] at hb
      rw [ite_eq_right hb.1, ite_eq_right hb.2])
    (fun b hb => by
      rw [hd2, Finset.mem_insert, not_or] at hb
      rw [ite_eq_right hb.1, ite_eq_right hb.2])
    (by
      have e1 : ∑ b ∈ c', (if b = a1 then t1 else if b ∈ e then T else 0) • ρ b = -ρ a + ∑ b ∈ e, (T + m1 b) • ρ b := by
        rw [hd1, Finset.sum_insert (hae a1 ha1), ite_eq_left rfl, hm1, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [ite_eq_right (fun hq : b = a1 => hae a1 ha1 (hq ▸ hb)), ite_eq_left hb, ← add_smul, add_comm]
      have e2 : ∑ b ∈ d, (if b = a2 then t2 else if b ∈ e then T + m1 b - m2 b else 0) • ρ b = -ρ a + ∑ b ∈ e, (T + m1 b) • ρ b := by
        rw [hd2, Finset.sum_insert (hae a2 ha2), ite_eq_left rfl, hm2, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [ite_eq_right (fun hq : b = a2 => hae a2 ha2 (hq ▸ hb)), ite_eq_left hb, ← add_smul]
        congr 1
        ring
      exact e1.trans e2.symm)
  have h1 := congrFun hz a1
  rw [ite_eq_left rfl, ite_eq_right (hae a1 ha1)] at h1
  by_cases h12 : a1 = a2
  · rw [hd2, hd1, h12]
  · rw [ite_eq_right h12] at h1
    exact absurd h1 ht1.ne'

end Converse

end L88E
