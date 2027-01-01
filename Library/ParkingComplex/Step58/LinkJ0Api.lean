/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step58.Basic
public import Library.ParkingComplex.Step58.BaseApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step26.Main
public import Library.ParkingComplex.Step49.Main

@[expose] public section

/-!
# Almost positive roots and compatibility for the nodes outside a set

HAND PROOF. Let `e` be the inclusion of the nodes outside a set `J_0`, with the restricted Coxeter matrix and colours. The theorem `link_restrict_J0`
says that the almost positive roots with coordinate `0` at each node of `J_0` are the images of the almost positive roots of the smaller system, and
that compatibility is the same in both. (1) For a positive root (`descent_J0`) take a counterexample `b` of least height. As `B(b, b) = 1 > 0`, some
`k` has `b_k > 0` and `B(α_k, b) > 0`, and `k ∉ J_0`. Either `b = α_k`, or `s_k b` is a smaller positive root with the same zero coordinates; it comes
from the smaller system, so `b` does. (2) The half rotations agree in the coordinates outside `J_0`, and the sign form in the compatibility degree has
only zero terms at `J_0`; so the degree is the same (`fzDC_restrict_J0`). (3) Compatible means degree `0` and different roots.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F58

namespace LinkJ0Api

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Descent

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- HEIGHT DESCENT over `J0`: a positive root of `W` vanishing on `J0` is `e_*` of a positive root of `W'`. -/
theorem descent_J0 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (J0 : Finset B)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (e : B' → B) (he : Function.Injective e) (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = M (e k) (e l)) :
    ∀ b ∈ positiveRoots cs, (∀ i ∈ J0, b i = 0) →
      ∃ b' ∈ positiveRoots cs', Finsupp.mapDomain e b' = b := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨b0, hb0, hb0i, hb0n⟩ := hcon
  let Bad : Set (B →₀ ℝ) :=
    {b | b ∈ positiveRoots cs ∧ (∀ i ∈ J0, b i = 0) ∧
      ∀ b' ∈ positiveRoots cs', Finsupp.mapDomain e b' ≠ b}
  have hne : Bad.Nonempty := ⟨b0, hb0, hb0i, hb0n⟩
  have hpf : (positiveRoots cs).Finite := F26.Glue.positiveRoots_finite cs
  have hfin : Bad.Finite := hpf.subset (fun x hx => hx.1)
  obtain ⟨b, ⟨hb, hbi, hbn⟩, hmin⟩ := Set.exists_min_image Bad (fun x => ∑ m, x m) hfin hne
  have hns : ∀ k, b ≠ simpleRoot k := by
    intro k hk
    have hki : k ∉ J0 := by
      intro hkJ
      have h0 := hbi k hkJ
      rw [hk] at h0
      simp [F16.Glue.simpleRoot_apply_self] at h0
    obtain ⟨k', hk'⟩ := (hrange k).1 hki
    refine hbn (simpleRoot k') (F26.Glue.simpleRoot_mem_positiveRoots cs' k') ?_
    rw [hk, ← hk']
    unfold simpleRoot
    rw [Finsupp.mapDomain_single]
  have hnn : ∀ m, 0 ≤ b m := hb.2
  have hbb : F16.CoxeterMatrix.geometricForm M b b = 1 := by
    obtain ⟨w, j, hwj⟩ := hb.1
    rw [← hwj]
    exact F16.Glue.geometricForm_root_self cs w j
  have hsum : F16.CoxeterMatrix.geometricForm M b b =
      ∑ k ∈ b.support, b k * F16.CoxeterMatrix.geometricForm M (simpleRoot k) b :=
    F26.Glue.form_eq_sum b b
  obtain ⟨k, hksupp, hkpos⟩ :
      ∃ k ∈ b.support, 0 < b k * F16.CoxeterMatrix.geometricForm M (simpleRoot k) b := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos h
    linarith
  have hbk : 0 < b k := lt_of_le_of_ne (hnn k) (Ne.symm (Finsupp.mem_support_iff.1 hksupp))
  have hBk : 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot k) b := (mul_pos_iff_of_pos_left hbk).1 hkpos
  have hki : k ∉ J0 := by
    intro hkJ
    have h0 := hbi k hkJ
    linarith
  obtain ⟨hcpos, -⟩ := F26.Glue.simple_apply_mem_positiveRoots cs k hb (hns k)
  have hci : ∀ i ∈ J0, (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) b) i = 0 := by
    intro i hi
    have hik : k ≠ i := fun h => hki (by rw [h]; exact hi)
    rw [F16.Glue.geometricRepresentation_simple_apply]
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    unfold simpleRoot
    rw [hbi i hi, Finsupp.single_apply, ite_eq_right hik]
    simp
  have hlt : ∑ m, (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) b) m < ∑ m, b m := by
    rw [F49.ParaApi.height_simple_apply]
    linarith
  have hcnot : (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) b) ∉ Bad := by
    intro hcB
    have := hmin _ hcB
    linarith
  have hex : ∃ β ∈ positiveRoots cs', Finsupp.mapDomain e β =
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) b := by
    by_contra hh
    push Not at hh
    exact hcnot ⟨hcpos, hci, hh⟩
  obtain ⟨β, hβ, hβc⟩ := hex
  obtain ⟨k', hk'⟩ := (hrange k).1 hki
  have hb'b : Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (cs'.simple k') β) = b := by
    have h1 := F49.BaseApi.transport_simple cs cs' e hM k' β
    rw [hk', hβc] at h1
    rw [← h1, ← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
      F16.Glue.geometricRepresentation_one_apply]
  refine hbn _ ⟨F16.Glue.geometricRepresentation_mem_roots cs' _ hβ.1, fun m => ?_⟩ hb'b
  have := Finsupp.mapDomain_apply_of_injective he
    (F16.CoxeterSystem.geometricRepresentation cs' (cs'.simple k') β) m
  rw [hb'b] at this
  rw [← this]
  exact hnn (e m)

end Descent

section FzAux

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `τ_t` along `e` over `J0`: at the coordinates `e k` the two `τ_t` agree (the extra terms are multiples of `α_l`,
`l ∈ J0` outside the range of `e`). -/
theorem tauC_mapDomain_apply_J0 [Fintype B] {B' W' : Type} [Fintype B'] [Group W'] {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (t : Bool) (v : B' →₀ ℝ) (k : B') :
    F49.tauC χ t (Finsupp.mapDomain e v) (e k) = F49.tauC χ' t v k := by
  classical
  have hneg : ∀ j', Finsupp.mapDomain e (-simpleRoot j' : B' →₀ ℝ) = -simpleRoot (e j') := by
    intro j'
    have := (Finsupp.lmapDomain ℝ ℝ e).map_neg (simpleRoot j')
    simp only [Finsupp.lmapDomain_apply] at this
    rw [this]
    unfold simpleRoot
    rw [Finsupp.mapDomain_single]
  by_cases h' : ∃ j', χ'.colour j' ≠ t ∧ v = -simpleRoot j'
  · obtain ⟨j', hj', rfl⟩ := h'
    have h1 : F49.tauC χ' t (-simpleRoot j') = -simpleRoot j' := by
      unfold F49.tauC
      rw [ite_eq_left ⟨j', hj', rfl⟩]
    have h2 : F49.tauC χ t (Finsupp.mapDomain e (-simpleRoot j')) =
        Finsupp.mapDomain e (-simpleRoot j') := by
      unfold F49.tauC
      rw [ite_eq_left]
      refine ⟨e j', ?_, hneg j'⟩
      rw [← hc]
      exact hj'
    rw [h1, h2]
    exact Finsupp.mapDomain_apply_of_injective he _ k
  · have h2 : F49.tauC χ t (Finsupp.mapDomain e v) =
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod t) (Finsupp.mapDomain e v) := by
      unfold F49.tauC
      rw [ite_eq_right]
      rintro ⟨j, hj, hvj⟩
      by_cases hji : j ∈ J0
      · have h0 : (Finsupp.mapDomain e v) j = 0 :=
          Finsupp.mapDomain_of_notMem_range v j (fun ⟨k, hk⟩ => ((hrange j).2 ⟨k, hk⟩) hji)
        rw [hvj] at h0
        simp [simpleRoot] at h0
      · obtain ⟨j', rfl⟩ := (hrange j).1 hji
        rw [← hneg j'] at hvj
        have := Finsupp.mapDomain_injective he hvj
        exact h' ⟨j', by rw [hc]; exact hj, this⟩
    have h1 : F49.tauC χ' t v = F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod t) v := by
      unfold F49.tauC
      rw [ite_eq_right h']
    rw [h1, h2, F49.BaseApi.prod_mapDomain cs χ cs' χ' e he hM hc t v]
    rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapDomain_apply_of_injective he, Finsupp.coe_finsetSum,
      Finset.sum_apply]
    rw [Finset.sum_eq_zero, sub_zero]
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [Finsupp.smul_apply]
    unfold simpleRoot
    rw [Finsupp.single_apply, ite_eq_right (fun h => hl.2 k h.symm), smul_zero]

/-- The sign form along `e` over `J0`, when the two arguments have product `0` on `J0`. -/
theorem epsForm_mapDomain_J0 [Fintype B] {B' : Type} [Fintype B'] (c : B → Bool) (c' : B' → Bool)
    (J0 : Finset B) (e : B' → B) (he : Function.Injective e) (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k)
    (hc : ∀ k, c' k = c (e k)) (u w : B →₀ ℝ) (u' w' : B' →₀ ℝ) (hu : ∀ k, u (e k) = u' k)
    (hw : ∀ k, w (e k) = w' k) (hiu : ∀ i ∈ J0, u i * w i = 0) :
    F26.epsForm c u w = F26.epsForm c' u' w' := by
  classical
  unfold F26.epsForm
  have hsub : ∑ x ∈ Finset.univ.image e, (if c x then (1 : ℝ) else -1) * u x * w x =
      ∑ x, (if c x then (1 : ℝ) else -1) * u x * w x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hxJ : x ∈ J0 := by
      by_contra hxJ
      obtain ⟨k', rfl⟩ := (hrange x).mp hxJ
      exact hx (Finset.mem_image_of_mem e (Finset.mem_univ k'))
    rw [mul_assoc, hiu x hxJ, mul_zero]
  rw [← hsub, Finset.sum_image (fun x _ y _ h => he h)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hu, hw, hc]

end FzAux

section Restrict

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- THE SUPPORT LEMMA over `J0`: the almost positive roots of `W` vanishing on `J0` are exactly the `e_* a'`,
`a' ∈ Φ_{≥-1}(W')` (`descent_J0`; `Finsupp.mapDomain_of_notMem_range` for the converse). -/
theorem aPos_restrict_J0 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (J0 : Finset B)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (e : B' → B) (he : Function.Injective e) (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = M (e k) (e l)) :
    ∀ a ∈ aPos cs, (∀ i ∈ J0, a i = 0) ↔ ∃ a' ∈ aPos cs', Finsupp.mapDomain e a' = a := by
  intro b hb
  constructor
  · intro hbi
    rw [F16.mem_aPos] at hb
    rcases hb with hpos | ⟨k, hk⟩
    · obtain ⟨b', hb', hbb⟩ := descent_J0 cs J0 cs' e he hrange hM b hpos hbi
      exact ⟨b', (F16.mem_aPos cs' b').2 (Or.inl hb'), hbb⟩
    · have hki : k ∉ J0 := by
        intro hkJ
        have h0 := hbi k hkJ
        rw [hk] at h0
        simp [simpleRoot] at h0
      obtain ⟨k', hk'⟩ := (hrange k).1 hki
      refine ⟨-simpleRoot k', (F16.mem_aPos cs' _).2 (Or.inr ⟨k', rfl⟩), ?_⟩
      have := (Finsupp.lmapDomain ℝ ℝ e).map_neg (simpleRoot k')
      simp only [Finsupp.lmapDomain_apply] at this
      rw [hk, this, ← hk']
      unfold simpleRoot
      rw [Finsupp.mapDomain_single]
  · rintro ⟨b', -, rfl⟩ i hi
    exact Finsupp.mapDomain_of_notMem_range b' i (fun ⟨k, hk⟩ => ((hrange i).2 ⟨k, hk⟩) hi)

theorem fzDC_restrict_J0 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ26 : F26.Bicolouring cs)
    (J0 : Finset B) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ26' : F26.Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ26'.colour k = χ26.colour (e k)) :
    ∀ a' ∈ aPos cs', ∀ b' ∈ aPos cs',
      F26.fzDC χ26 (Finsupp.mapDomain e a') (Finsupp.mapDomain e b') = F26.fzDC χ26' a' b' := by
  intro a' _ b' _
  have hz : ∀ (v' : B' →₀ ℝ), ∀ i ∈ J0, (Finsupp.mapDomain e v') i = 0 := fun v' i hi =>
    Finsupp.mapDomain_of_notMem_range v' i (fun ⟨k, hk⟩ => ((hrange i).2 ⟨k, hk⟩) hi)
  have hmd : ∀ (v' : B' →₀ ℝ) k, (Finsupp.mapDomain e v') (e k) = v' k := fun v' k =>
    Finsupp.mapDomain_apply_of_injective he v' k
  have hT : ∀ (v' : B' →₀ ℝ) k, F49.tauC (F26.Glue.toF16 χ26) true (Finsupp.mapDomain e v') (e k) =
      F49.tauC (F26.Glue.toF16 χ26') true v' k := fun v' k =>
    tauC_mapDomain_apply_J0 cs (F26.Glue.toF16 χ26) J0 cs' (F26.Glue.toF16 χ26') e he hrange hM hc true v' k
  have key : ∀ (cs0 : CoxeterSystem M W) (χ0 : F26.Bicolouring cs0) (a b : B →₀ ℝ),
      F26.fzDC χ0 a b = max (max (F26.epsForm χ0.colour a (F49.tauC (F26.Glue.toF16 χ0) true b))
        (F26.epsForm χ0.colour (F49.tauC (F26.Glue.toF16 χ0) true a) b)) 0 := fun _ _ _ _ => rfl
  have key' : ∀ (cs0 : CoxeterSystem M' W') (χ0 : F26.Bicolouring cs0) (a b : B' →₀ ℝ),
      F26.fzDC χ0 a b = max (max (F26.epsForm χ0.colour a (F49.tauC (F26.Glue.toF16 χ0) true b))
        (F26.epsForm χ0.colour (F49.tauC (F26.Glue.toF16 χ0) true a) b)) 0 := fun _ _ _ _ => rfl
  rw [key cs χ26, key' cs' χ26']
  rw [epsForm_mapDomain_J0 χ26.colour χ26'.colour J0 e he hrange hc _ _ a' _ (hmd a')
      (hT b') (fun i hi => by rw [hz a' i hi, zero_mul]),
    epsForm_mapDomain_J0 χ26.colour χ26'.colour J0 e he hrange hc _ _ _ b' (hT a') (hmd b')
      (fun i hi => by rw [hz b' i hi, mul_zero])]

end Restrict

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem link_restrict_J0 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e) (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = M (e k) (e l)) (hc : ∀ k, χ'.colour k = χ.colour (e k)) :
    (∀ a ∈ aPos cs, (∀ i ∈ J0, a i = 0) ↔ ∃ a' ∈ aPos cs', Finsupp.mapDomain e a' = a) ∧
      (∀ a' ∈ aPos cs', Finsupp.mapDomain e a' ∈ aPos cs) ∧
      ∀ a' ∈ aPos cs', ∀ b' ∈ aPos cs',
        Compat χ (Finsupp.mapDomain e a') (Finsupp.mapDomain e b') ↔ Compat χ' a' b' := by
  have h1 := aPos_restrict_J0 cs J0 cs' e he hrange hM
  have h2 := F49.BaseApi.mapDomain_mem_aPos cs cs' e hM
  refine ⟨h1, h2, ?_⟩
  intro a' ha' b' hb'
  have hW := F49.C1Api.compat_iff_fzDC cs χ ⟨χ.colour, χ.comm⟩ rfl
  have hW' := F49.C1Api.compat_iff_fzDC cs' χ' ⟨χ'.colour, χ'.comm⟩ rfl
  have hfz := fzDC_restrict_J0 cs ⟨χ.colour, χ.comm⟩ J0 cs' ⟨χ'.colour, χ'.comm⟩ e he hrange hM hc
    a' ha' b' hb'
  rw [hW _ (h2 a' ha') _ (h2 b' hb'), hW' a' ha' b' hb', hfz, (Finsupp.mapDomain_injective he).ne_iff]

end Exports

end LinkJ0Api

end F58
