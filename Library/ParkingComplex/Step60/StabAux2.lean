/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step60.StabAux

@[expose] public section

/-!
# An order on each face of the cluster complex

HAND PROOF. The theorem `exists_xOrder` says that each face `f` of the cluster complex can be written as a list `a_1, ..., a_k` without repetition
such that `B(x_(a_i), a_j) = 0` for `i < j`. Induction on the rank. (1) Irreducible case: take the order of falling levels. Compatible roots are edges
(`lemma_edge`), and `pairwise_form_of_clique` gives the orthogonality. (2) In the other case take a connected component `K` of the Coxeter graph, not
all of the nodes. Each root of `f` has its coordinates in `K` or in the complement, so `f` is the union of two parts. Each part comes from a system
without some node `i` outside its support (`sub_enum`): the link theorem gives the smaller face, and `x_(e_* a) = e_* x_a` holds for vectors with
coordinates in the closed set (`xv_mapDomain`), so an order for the smaller system gives one for the part. Put the two lists one after the other.
Between them the products are `0`, because `x_a` has its coordinates in the same part as `a`, and the two parts are orthogonal.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F60

namespace StabAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Transport

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

variable {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'}

/-- `e_*` of a single is a multiple of a simple root. -/
theorem single_eq_smul (k : B') (a : ℝ) : (Finsupp.single k a : B' →₀ ℝ) = a • simpleRoot k := by
  simp [simpleRoot]

/-- The form under a diagram map, both arguments. -/
theorem form_mapDomain_full (e : B' → B) (hM : ∀ k l, M' k l = M (e k) (e l)) (u v : B' →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (Finsupp.mapDomain e u) (Finsupp.mapDomain e v) =
      F16.CoxeterMatrix.geometricForm M' u v := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hf, hg]
  | single k a =>
    rw [Finsupp.mapDomain_single, single_eq_smul, single_eq_smul, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply]
    congr 1
    exact F49.BaseApi.form_mapDomain e hM k v

/-- A vector supported in `e⁻¹ K` goes to a vector supported in `K`. -/
theorem mapDomain_supp (e : B' → B) (he : Function.Injective e) {K : Set B} {v : B' →₀ ℝ}
    (hv : ∀ k', e k' ∉ K → v k' = 0) : ∀ j, j ∉ K → (Finsupp.mapDomain e v) j = 0 := by
  intro j hj
  by_cases hr : ∃ k', e k' = j
  · obtain ⟨k', rfl⟩ := hr
    rw [Finsupp.mapDomain_apply_of_injective he]
    exact hv k' hj
  · exact Finsupp.mapDomain_of_notMem_range v j (fun ⟨k', hk'⟩ => hr ⟨k', hk'⟩)

/-- The class product of `W` along `e_*` for a vector supported in `K` (`i ∉ K`, `K` closed, `e(B') = B - {i}`). -/
theorem prod_mapDomain_supp [Fintype B] [Fintype B'] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hM : ∀ k l, M' k l = M (e k) (e l)) (hc : ∀ k, χ'.colour k = χ.colour (e k)) (i : B)
    (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k) {K : Set B} (hK : ∀ k j, k ∈ K → j ∉ K → M k j = 2) (hi : i ∉ K)
    (b : Bool) {v : B' →₀ ℝ} (hv : ∀ j, j ∉ K → (Finsupp.mapDomain e v) j = 0) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (Finsupp.mapDomain e v) =
      Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod b) v) := by
  classical
  rw [F49.BaseApi.prod_mapDomain cs χ cs' χ' e he hM hc b v]
  have h0 : ∀ l ∈ Finset.univ.filter (fun l => χ.colour l = b ∧ ∀ k, e k ≠ l),
      (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot l) (Finsupp.mapDomain e v)) • (simpleRoot l : B →₀ ℝ)
        = 0 := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hli : l = i := by
      by_contra hne
      obtain ⟨k', hk'⟩ := (hrange l).1 hne
      exact hl.2 k' hk'
    subst hli
    have : F16.CoxeterMatrix.geometricForm M (simpleRoot l) (Finsupp.mapDomain e v) = 0 := by
      refine form_eq_zero_of_supp (K := Kᶜ) (cl_compl hK) ?_ hv
      · intro j hj
        have hj' : j ∈ K := by simpa using hj
        have hne : l ≠ j := fun h => hi (h ▸ hj')
        simp [simpleRoot, hne]
    rw [this]; simp
  rw [Finset.sum_eq_zero h0, sub_zero]

/-- `x_{e_* a'} = e_* x'_{a'}` for `a'` with `e_* a'` supported in the closed set `K`. -/
theorem xv_mapDomain [Fintype B] [Fintype B'] [Finite W] [Finite W'] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B)
    (he : Function.Injective e) (hM : ∀ k l, M' k l = M (e k) (e l)) (hc : ∀ k, χ'.colour k = χ.colour (e k))
    (i : B) (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k) {K : Set B} (hK : ∀ k j, k ∈ K → j ∉ K → M k j = 2)
    (hi : i ∉ K) {a' : B' →₀ ℝ} (ha : ∀ j, j ∉ K → (Finsupp.mapDomain e a') j = 0) :
    xv χ (Finsupp.mapDomain e a') = Finsupp.mapDomain e (xv χ' a') := by
  have hK' : ∀ k j, k ∈ e ⁻¹' K → j ∉ e ⁻¹' K → M' k j = 2 := by
    intro k j hk hj
    rw [hM]
    exact hK _ _ hk hj
  have ha' : ∀ k', k' ∉ e ⁻¹' K → a' k' = 0 := by
    intro k' hk'
    have := ha (e k') hk'
    rwa [Finsupp.mapDomain_apply_of_injective he] at this
  have hx' := xv_supp cs' χ' hK' ha'
  have hx : ∀ j, j ∉ K → (Finsupp.mapDomain e (xv χ' a')) j = 0 :=
    mapDomain_supp e he (fun k' hk' => hx' k' hk')
  refine (F48.XApi.xv_eq_iff cs χ _ _).2 ?_
  have hw : ∀ j, j ∉ K → (Finsupp.mapDomain e
      (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (xv χ' a'))) j = 0 :=
    mapDomain_supp e he (fun k' hk' => supp_sigma cs' hK' _ (fun j hj => hx' j hj) k' hk')
  rw [F16.Glue.geometricRepresentation_mul_apply, prod_mapDomain_supp cs χ cs' χ' e he hM hc i hrange hK hi
      false hx, prod_mapDomain_supp cs χ cs' χ' e he hM hc i hrange hK hi true hw,
    ← Finsupp.mapDomain_sub]
  rw [← F16.Glue.geometricRepresentation_mul_apply cs' (χ'.prod true) (χ'.prod false)]
  congr 1
  exact F48.XApi.xv_spec cs' χ' a'

end Transport

section Enum

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A subset of a face is a face. -/
theorem gammaC_subset [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    {f g : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) (hg : g ⊆ f) : g ∈ gammaC χ := by
  rw [F16.CpfApi.mem_gammaC_iff] at hf ⊢
  exact ⟨hg.trans hf.1, fun a ha b hb hab => hf.2 a (hg ha) b (hg hb) hab⟩

/-- `a ∈ Φ_{≥-1}` is not zero. -/
theorem ne_zero_of_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    a ≠ 0 := by
  intro h
  have := F48.RootApi.geometricForm_root_self cs (F48.RootApi.mem_roots_of_mem_aPos cs ha)
  rw [h] at this
  simp at this

open Classical in
/-- STEP (restriction to a closed subset through the maximal parabolic `W_{I-i}`): the faces of `Γ` supported in a
closed `K ∌ i` have an x-ordered enumeration, given the induction hypothesis for all smaller ambients. -/
theorem sub_enum {n : ℕ}
    (IH : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs'), Fintype.card B' < n →
      ∀ f' ∈ gammaC χ', ∃ L : List (B' →₀ ℝ), L.Nodup ∧ L.toFinset = f' ∧
        L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M' (xv χ' a) b = 0))
    [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hn : Fintype.card B = n)
    {K : Set B} (hK : ∀ k j, k ∈ K → j ∉ K → M k j = 2) (i : B) (hi : i ∉ K)
    (g : Finset (B →₀ ℝ)) (hg : g ∈ gammaC χ) (hgK : ∀ a ∈ g, ∀ j, j ∉ K → a j = 0) :
    ∃ L : List (B →₀ ℝ), L.Nodup ∧ L.toFinset = g ∧
      L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0) := by
  refine F60.Rot.exists_link cs χ i _ ?_
  intro B' W' _ _ _ M' cs' χ' e ι he hrange hM hc _ _ hcard
  have hneg : -simpleRoot i ∈ aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)
  have hgmem := (F16.CpfApi.mem_gammaC_iff χ g).1 hg
  have hnegi : ∀ a ∈ g, a i = 0 := fun a ha => hgK a ha i hi
  have hcneg := F49.C1Api.compat_neg_simple cs χ i
  have hsymm := (F49.C1Api.compat_c1 cs χ).1
  have hins : insert (-simpleRoot i) g ∈ gammaC χ ∧ -simpleRoot i ∈ insert (-simpleRoot i) g := by
    refine ⟨?_, Finset.mem_insert_self _ _⟩
    rw [F16.CpfApi.mem_gammaC_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hneg
      · exact hgmem.1 hx
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact (hcneg b (hgmem.1 hb)).2 (hnegi b hb)
      · exact (hsymm _ (hgmem.1 ha) _ hneg).2 ((hcneg a (hgmem.1 ha)).2 (hnegi a ha))
      · exact hgmem.2 a ha b hb hab
  obtain ⟨g', hg', hgeq⟩ := (F49.link_neg cs χ i cs' χ' e he hrange hM hc (insert (-simpleRoot i) g)).1 hins
  have hnotin : ∀ x' : B' →₀ ℝ, (Finsupp.mapDomain e x') i = 0 := by
    intro x'
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k', hk'⟩
    exact ((hrange i).2 ⟨k', hk'⟩) rfl
  have hneg_i : (-simpleRoot i : B →₀ ℝ) i = -1 := by simp [simpleRoot]
  have hgmem' : ∀ x, x ∈ g ↔ ∃ b' ∈ g', Finsupp.mapDomain e b' = x := by
    intro x
    have h := Finset.ext_iff.1 hgeq x
    simp only [Finset.mem_insert, Finset.mem_image] at h
    constructor
    · intro hx
      rcases h.1 (Or.inr hx) with rfl | hx2
      · exfalso
        have := hnegi _ hx
        rw [hneg_i] at this
        norm_num at this
      · exact hx2
    · intro hx
      rcases h.2 (Or.inr hx) with rfl | hx2
      · exfalso
        obtain ⟨y, -, hy⟩ := hx
        have := hnotin y
        rw [hy, hneg_i] at this
        norm_num at this
      · exact hx2
  obtain ⟨L', hnd, hts, hpw⟩ := IH cs' χ' (by omega) g' hg'
  have hmemL : ∀ a, a ∈ L' ↔ a ∈ g' := fun a => by rw [← hts, List.mem_toFinset]
  refine ⟨L'.map (Finsupp.mapDomain e), hnd.map (Finsupp.mapDomain_injective he), ?_, ?_⟩
  · ext x
    rw [List.mem_toFinset, List.mem_map, hgmem' x]
    constructor
    · rintro ⟨a', ha', rfl⟩
      exact ⟨a', (hmemL a').1 ha', rfl⟩
    · rintro ⟨a', ha', rfl⟩
      exact ⟨a', (hmemL a').2 ha', rfl⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hpw
    intro a' b' ha' hb' hab
    have hag : Finsupp.mapDomain e a' ∈ g := (hgmem' _).2 ⟨a', (hmemL a').1 ha', rfl⟩
    rw [xv_mapDomain cs χ cs' χ' e he hM hc i hrange hK hi (hgK _ hag), form_mapDomain_full e hM]
    exact hab

end Enum

section Main

open Classical in
/-- **KEY LEMMA X** (every face of `Γ` has an x-ordered enumeration; every finite Coxeter system). -/
theorem exists_xOrder (n : ℕ) :
    ∀ {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
      (cs : CoxeterSystem M W) (χ : Bicolouring cs), Fintype.card B = n →
      ∀ f ∈ gammaC χ, ∃ L : List (B →₀ ℝ), L.Nodup ∧ L.toFinset = f ∧
        L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro B W _ _ _ M cs χ hn f hf
  have hmem := (F16.CpfApi.mem_gammaC_iff χ f).1 hf
  by_cases hirr : IsIrreducible M
  · have hL : F48.LevelsL1 χ := F44.OptApi.levelsL1_at cs hirr χ
    have hC1 : F48.CompatC1 χ := F49.compat_c1 cs χ
    have hcl : ∀ a ∈ f, ∀ b ∈ f, a ≠ b → F48.exEdge χ a b := fun a ha b hb hab =>
      (F48.lemma_edge cs hirr χ hL hC1 a b (hmem.1 ha) (hmem.1 hb) hab).1 (hmem.2 a ha b hb hab)
    refine ⟨F48.JvList.jvList χ f, F48.JvList.jvList_nodup cs χ hL f, ?_,
      F48.Fc.pairwise_form_of_clique cs χ hL f hmem.1 hcl⟩
    ext a
    rw [List.mem_toFinset, F48.JvList.mem_jvList cs χ hL hmem.1 a]
  · by_cases hfe : f = ∅
    · exact ⟨[], List.nodup_nil, by simp [hfe], List.Pairwise.nil⟩
    obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.2 hfe
    have : Nonempty B := by
      rcases (F16.mem_aPos cs a0).1 (hmem.1 ha0) with h | ⟨i, -⟩
      · obtain ⟨w, i, -⟩ := h.1
        exact ⟨i⟩
      · exact ⟨i⟩
    have hnp : ¬ (coxeterGraph M).Preconnected := fun hp => hirr ⟨‹Nonempty B›, ⟨hp⟩⟩
    have hex : ∃ u v : B, ¬ (coxeterGraph M).Reachable u v := by
      by_contra hcon
      exact hnp fun u v => by_contra fun h => hcon ⟨u, v, h⟩
    obtain ⟨u, v, huv⟩ := hex
    let K : Set B := {x | (coxeterGraph M).Reachable u x}
    have hu : u ∈ K := SimpleGraph.Reachable.refl u
    have hv : v ∉ K := huv
    have hK : ∀ k j, k ∈ K → j ∉ K → M k j = 2 := by
      intro k j hk hj
      by_contra hne
      apply hj
      have hadj : (coxeterGraph M).Adj k j := by
        unfold coxeterGraph
        rw [SimpleGraph.fromRel_adj]
        exact ⟨fun h => hj (h ▸ hk), Or.inl hne⟩
      exact hk.trans hadj.reachable
    let fK := f.filter (fun a => ∀ j, j ∉ K → a j = 0)
    let fC := f.filter (fun a => ∀ j, j ∈ K → a j = 0)
    have hfK : fK ∈ gammaC χ := gammaC_subset hf (Finset.filter_subset _ _)
    have hfC : fC ∈ gammaC χ := gammaC_subset hf (Finset.filter_subset _ _)
    have hcover : f = fK ∪ fC := by
      ext a
      rw [Finset.mem_union]
      constructor
      · intro ha
        rcases aPos_supp cs hK (hmem.1 ha) with h | h
        · exact Or.inl (Finset.mem_filter.2 ⟨ha, h⟩)
        · exact Or.inr (Finset.mem_filter.2 ⟨ha, h⟩)
      · rintro (ha | ha)
        · exact (Finset.mem_filter.1 ha).1
        · exact (Finset.mem_filter.1 ha).1
    have hdisj : ∀ a, a ∈ fK → a ∈ fC → False := by
      intro a haK haC
      have h1 := (Finset.mem_filter.1 haK).2
      have h2 := (Finset.mem_filter.1 haC).2
      refine ne_zero_of_mem_aPos cs (hmem.1 (Finset.mem_filter.1 haK).1) (Finsupp.ext fun j => ?_)
      by_cases hj : j ∈ K
      · exact h2 j hj
      · exact h1 j hj
    have IH' : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
        (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs'), Fintype.card B' < n →
        ∀ f' ∈ gammaC χ', ∃ L : List (B' →₀ ℝ), L.Nodup ∧ L.toFinset = f' ∧
          L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M' (xv χ' a) b = 0) :=
      fun {B' W' _ _ _ M'} cs' χ' hlt f' hf' => IH _ hlt cs' χ' rfl f' hf'
    obtain ⟨L1, h1nd, h1ts, h1pw⟩ := sub_enum IH' cs χ hn hK v hv fK hfK
      (fun a ha => (Finset.mem_filter.1 ha).2)
    obtain ⟨L2, h2nd, h2ts, h2pw⟩ := sub_enum IH' cs χ hn (cl_compl hK) u (fun h => h hu) fC hfC
      (fun a ha j hj => (Finset.mem_filter.1 ha).2 j (by simpa using hj))
    have hm1 : ∀ a, a ∈ L1 ↔ a ∈ fK := fun a => by rw [← h1ts, List.mem_toFinset]
    have hm2 : ∀ a, a ∈ L2 ↔ a ∈ fC := fun a => by rw [← h2ts, List.mem_toFinset]
    refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
    · refine List.nodup_append.2 ⟨h1nd, h2nd, fun a ha b hb hab => ?_⟩
      exact hdisj a ((hm1 a).1 ha) (hab ▸ (hm2 b).1 hb)
    · rw [List.toFinset_append, h1ts, h2ts, ← hcover]
    · refine List.pairwise_append.2 ⟨h1pw, h2pw, fun a ha b hb => ?_⟩
      have haK := (Finset.mem_filter.1 ((hm1 a).1 ha)).2
      have hbC := (Finset.mem_filter.1 ((hm2 b).1 hb)).2
      exact form_eq_zero_of_supp hK (xv_supp cs χ hK haK) hbC

end Main

end StabAux

end F60
