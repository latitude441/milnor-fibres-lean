/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step49.Basic
public import Library.ParkingComplex.Step49.BaseApi
public import Library.ParkingComplex.Step26.Main
public import Library.ParkingComplex.Step26.Glue

@[expose] public section

/-!
# Almost positive roots and the compatibility degree for the nodes different from `i`

HAND PROOF. Let `e` be the inclusion of the nodes different from `i`, with the restricted Coxeter matrix and colours. (1) `aPos_restrict_iff`: an
almost positive root `b` has `b_i = 0` exactly when it comes from the smaller system. The main case is a positive root (`descent`). Take a
counterexample `b` of least height, the sum of the coordinates. As `B(b, b) = 1 > 0`, some `k` has `b_k > 0` and `B(α_k, b) > 0`, and `k ≠ i`. If `b =
α_k`, it comes from the smaller system. If not, `s_k b` is a positive root of smaller height with coordinate `0` at `i`, so `s_k b = e_* b'`, and `b =
e_*(s_k b')`. (2) `fzDC_restrict`: the compatibility degree is the same in the two systems. The degree is given by sign forms, sums over the nodes of
products of coordinates of `a`, `b` and their images under the half rotations. The half rotations agree in the coordinates different from `i`
(`tauC_mapDomain_apply`), and in each product one factor has coordinate `0` at `i`. (3) `tauOrbit_eq_of_mem`: the orbits of the two half rotations
divide the almost positive roots, because each half rotation is an involution and so each word has an inverse.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F49

namespace ParaApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A word applied to an almost positive root stays in `Φ_{≥-1}`. -/
theorem foldr_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (l : List Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : l.foldr (tauC χ) a ∈ aPos cs := by
  induction l with
  | nil => exact ha
  | cons x l ih => exact (BaseApi.tau_aPos16 cs χ).1 x _ ih

/-- The reversed word undoes a word (each `τ_e` is an involution on `Φ_{≥-1}`). -/
theorem foldr_reverse_foldr [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (l : List Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    l.reverse.foldr (tauC χ) (l.foldr (tauC χ) a) = a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil, List.foldr_cons]
    rw [(BaseApi.tau_eq16 cs χ).2.2.2 x _ (foldr_mem_aPos cs χ l ha)]
    exact ih

end Internal

section Descent

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The height `∑ m, v m` drops by `2 B(α_k, b)` under `s_k`. -/
theorem height_simple_apply [Fintype B] (cs : CoxeterSystem M W) (k : B) (b : B →₀ ℝ) :
    ∑ m, (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) b) m =
      ∑ m, b m - 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot k) b := by
  rw [F16.Glue.geometricRepresentation_simple_apply]
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold simpleRoot
  simp [Finsupp.single_apply]

/-- HEIGHT DESCENT: a positive root of `W` with `α_i`-coefficient `0` is `e_*` of a positive root of `W'`. -/
theorem descent [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (e : B' → B) (he : Function.Injective e) (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = M (e k) (e l)) :
    ∀ b ∈ positiveRoots cs, b i = 0 → ∃ b' ∈ positiveRoots cs', Finsupp.mapDomain e b' = b := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨b0, hb0, hb0i, hb0n⟩ := hcon
  let Bad : Set (B →₀ ℝ) :=
    {b | b ∈ positiveRoots cs ∧ b i = 0 ∧ ∀ b' ∈ positiveRoots cs', Finsupp.mapDomain e b' ≠ b}
  have hne : Bad.Nonempty := ⟨b0, hb0, hb0i, hb0n⟩
  have hpf : (positiveRoots cs).Finite := F26.Glue.positiveRoots_finite cs
  have hfin : Bad.Finite := hpf.subset (fun x hx => hx.1)
  obtain ⟨b, ⟨hb, hbi, hbn⟩, hmin⟩ := Set.exists_min_image Bad (fun x => ∑ m, x m) hfin hne
  have hns : ∀ k, b ≠ simpleRoot k := by
    intro k hk
    have hki : k ≠ i := by
      rintro rfl
      rw [hk] at hbi
      simp [F16.Glue.simpleRoot_apply_self] at hbi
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
  obtain ⟨k, hksupp, hkpos⟩ : ∃ k ∈ b.support, 0 < b k * F16.CoxeterMatrix.geometricForm M (simpleRoot k) b := by
    by_contra h
    push_neg at h
    have := Finset.sum_nonpos h
    linarith
  have hbk : 0 < b k := lt_of_le_of_ne (hnn k) (Ne.symm (Finsupp.mem_support_iff.1 hksupp))
  have hBk : 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot k) b := (mul_pos_iff_of_pos_left hbk).1 hkpos
  have hki : k ≠ i := by
    rintro rfl
    linarith
  obtain ⟨hcpos, -⟩ := F26.Glue.simple_apply_mem_positiveRoots cs k hb (hns k)
  have hci : (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) b) i = 0 := by
    rw [F16.Glue.geometricRepresentation_simple_apply]
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    unfold simpleRoot
    rw [hbi, Finsupp.single_apply, if_neg hki]
    simp
  have hlt : ∑ m, (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) b) m < ∑ m, b m := by
    rw [height_simple_apply]
    linarith
  have hcnot : (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) b) ∉ Bad := by
    intro hcB
    have := hmin _ hcB
    linarith
  have hex : ∃ β ∈ positiveRoots cs', Finsupp.mapDomain e β =
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) b := by
    by_contra hh
    push_neg at hh
    exact hcnot ⟨hcpos, hci, hh⟩
  obtain ⟨β, hβ, hβc⟩ := hex
  obtain ⟨k', hk'⟩ := (hrange k).1 hki
  have hb'b : Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (cs'.simple k') β) = b := by
    have h1 := BaseApi.transport_simple cs cs' e hM k' β
    rw [hk', hβc] at h1
    rw [← h1, ← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
      F16.Glue.geometricRepresentation_one_apply]
  refine hbn _ ⟨F16.Glue.geometricRepresentation_mem_roots cs' _ hβ.1, fun m => ?_⟩ hb'b
  have := Finsupp.mapDomain_apply_of_injective he (F16.CoxeterSystem.geometricRepresentation cs' (cs'.simple k') β) m
  rw [hb'b] at this
  rw [← this]
  exact hnn (e m)

end Descent

section FzAux

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `τ_t` along `e`: at the coordinates `e k` the two `τ_t` agree (the extra terms are multiples of `α_l`,
`l` outside the range of `e`). -/
theorem tauC_mapDomain_apply [Fintype B] {B' W' : Type} [Fintype B'] [Group W'] {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (t : Bool) (v : B' →₀ ℝ) (k : B') :
    tauC χ t (Finsupp.mapDomain e v) (e k) = tauC χ' t v k := by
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
    have h1 : tauC χ' t (-simpleRoot j') = -simpleRoot j' := by
      unfold tauC
      rw [if_pos ⟨j', hj', rfl⟩]
    have h2 : tauC χ t (Finsupp.mapDomain e (-simpleRoot j')) = Finsupp.mapDomain e (-simpleRoot j') := by
      unfold tauC
      rw [if_pos]
      refine ⟨e j', ?_, hneg j'⟩
      rw [← hc]
      exact hj'
    rw [h1, h2]
    exact Finsupp.mapDomain_apply_of_injective he _ k
  · have h2 : tauC χ t (Finsupp.mapDomain e v) = CoxeterSystem.geometricRepresentation cs (χ.prod t)
        (Finsupp.mapDomain e v) := by
      unfold tauC
      rw [if_neg]
      rintro ⟨j, hj, hvj⟩
      by_cases hji : j = i
      · subst hji
        have h0 : (Finsupp.mapDomain e v) j = 0 :=
          Finsupp.mapDomain_of_notMem_range v j (fun ⟨k, hk⟩ => ((hrange j).2 ⟨k, hk⟩) rfl)
        rw [hvj] at h0
        simp [simpleRoot] at h0
      · obtain ⟨j', rfl⟩ := (hrange j).1 hji
        rw [← hneg j'] at hvj
        have := Finsupp.mapDomain_injective he hvj
        exact h' ⟨j', by rw [hc]; exact hj, this⟩
    have h1 : tauC χ' t v = CoxeterSystem.geometricRepresentation cs' (χ'.prod t) v := by
      unfold tauC
      rw [if_neg h']
    rw [h1, h2, BaseApi.prod_mapDomain cs χ cs' χ' e he hM hc t v]
    rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapDomain_apply_of_injective he, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_zero, sub_zero]
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [Finsupp.smul_apply]
    unfold simpleRoot
    rw [Finsupp.single_apply, if_neg (fun h => hl.2 k h.symm), smul_zero]

/-- The sign form along `e`, when one argument vanishes at `i`. -/
theorem epsForm_mapDomain [Fintype B] {B' : Type} [Fintype B'] (c : B → Bool) (c' : B' → Bool) (i : B)
    (e : B' → B) (he : Function.Injective e) (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k)
    (hc : ∀ k, c' k = c (e k)) (u w : B →₀ ℝ) (u' w' : B' →₀ ℝ) (hu : ∀ k, u (e k) = u' k)
    (hw : ∀ k, w (e k) = w' k) (hiu : u i * w i = 0) :
    F26.epsForm c u w = F26.epsForm c' u' w' := by
  classical
  unfold F26.epsForm
  have himg : (Finset.univ : Finset B).erase i = Finset.univ.image e := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact hrange j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), himg, Finset.sum_image (fun x _ y _ h => he h)]
  have h0 : (if c i then (1 : ℝ) else -1) * u i * w i = 0 := by
    rw [mul_assoc, hiu, mul_zero]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hu, hw, hc]

end FzAux

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tauOrbit_eq_of_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, ∀ b ∈ tauOrbit χ a, tauOrbit χ b = tauOrbit χ a := by
  intro a ha b hb
  obtain ⟨l, rfl⟩ := hb
  ext c
  constructor
  · rintro ⟨l2, rfl⟩
    exact ⟨l2 ++ l, by rw [List.foldr_append]⟩
  · rintro ⟨l3, rfl⟩
    refine ⟨l3 ++ l.reverse, ?_⟩
    rw [List.foldr_append, foldr_reverse_foldr cs χ l ha]

theorem aPos_restrict_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (e : B' → B) (he : Function.Injective e) (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = M (e k) (e l)) :
    ∀ b ∈ aPos cs, b i = 0 ↔ ∃ b' ∈ aPos cs', Finsupp.mapDomain e b' = b := by
  intro b hb
  constructor
  · intro hbi
    rw [F16.mem_aPos] at hb
    rcases hb with hpos | ⟨k, hk⟩
    · obtain ⟨b', hb', hbb⟩ := descent cs i cs' e he hrange hM b hpos hbi
      exact ⟨b', (F16.mem_aPos cs' b').2 (Or.inl hb'), hbb⟩
    · have hki : k ≠ i := by
        rintro rfl
        rw [hk] at hbi
        simp [simpleRoot] at hbi
      obtain ⟨k', hk'⟩ := (hrange k).1 hki
      refine ⟨-simpleRoot k', (F16.mem_aPos cs' _).2 (Or.inr ⟨k', rfl⟩), ?_⟩
      have := (Finsupp.lmapDomain ℝ ℝ e).map_neg (simpleRoot k')
      simp only [Finsupp.lmapDomain_apply] at this
      rw [hk, this, ← hk']
      unfold simpleRoot
      rw [Finsupp.mapDomain_single]
  · rintro ⟨b', -, rfl⟩
    exact Finsupp.mapDomain_of_notMem_range b' i (fun ⟨k, hk⟩ => ((hrange i).2 ⟨k, hk⟩) rfl)

theorem fzDC_restrict [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ26 : F26.Bicolouring cs) (i : B)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ26' : F26.Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ26'.colour k = χ26.colour (e k)) :
    ∀ a' ∈ aPos cs', ∀ b' ∈ aPos cs',
      F26.fzDC χ26 (Finsupp.mapDomain e a') (Finsupp.mapDomain e b') = F26.fzDC χ26' a' b' := by
  intro a' _ b' _
  have hz : ∀ (v' : B' →₀ ℝ), (Finsupp.mapDomain e v') i = 0 := fun v' =>
    Finsupp.mapDomain_of_notMem_range v' i (fun ⟨k, hk⟩ => ((hrange i).2 ⟨k, hk⟩) rfl)
  have hmd : ∀ (v' : B' →₀ ℝ) k, (Finsupp.mapDomain e v') (e k) = v' k := fun v' k =>
    Finsupp.mapDomain_apply_of_injective he v' k
  have hT : ∀ (v' : B' →₀ ℝ) k, tauC (F26.Glue.toF16 χ26) true (Finsupp.mapDomain e v') (e k) =
      tauC (F26.Glue.toF16 χ26') true v' k := fun v' k =>
    tauC_mapDomain_apply cs (F26.Glue.toF16 χ26) i cs' (F26.Glue.toF16 χ26') e he hrange hM hc true v' k
  have key : ∀ (cs0 : CoxeterSystem M W) (χ0 : F26.Bicolouring cs0) (a b : B →₀ ℝ),
      F26.fzDC χ0 a b = max (max (F26.epsForm χ0.colour a (tauC (F26.Glue.toF16 χ0) true b))
        (F26.epsForm χ0.colour (tauC (F26.Glue.toF16 χ0) true a) b)) 0 := fun _ _ _ _ => rfl
  have key' : ∀ (cs0 : CoxeterSystem M' W') (χ0 : F26.Bicolouring cs0) (a b : B' →₀ ℝ),
      F26.fzDC χ0 a b = max (max (F26.epsForm χ0.colour a (tauC (F26.Glue.toF16 χ0) true b))
        (F26.epsForm χ0.colour (tauC (F26.Glue.toF16 χ0) true a) b)) 0 := fun _ _ _ _ => rfl
  rw [key cs χ26, key' cs' χ26']
  rw [epsForm_mapDomain χ26.colour χ26'.colour i e he hrange hc _ _ a' _ (hmd a')
      (hT b') (by rw [hz a', zero_mul]),
    epsForm_mapDomain χ26.colour χ26'.colour i e he hrange hc _ _ _ b' (hT a') (hmd b')
      (by rw [hz b', mul_zero])]

end Exports

end ParaApi

end F49
