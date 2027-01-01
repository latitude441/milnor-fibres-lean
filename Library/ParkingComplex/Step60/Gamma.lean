/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step60.Rot

@[expose] public section

/-!
# The cluster complex is pure, and each ridge is in two facets

HAND PROOF. Let `Γ` be the complex of the sets of almost positive roots that are compatible in pairs, and `n` the rank. (1) `gamma_pure`: each face
has at most `n` elements and lies in a face with `n` elements. Induction on the rank. The empty face lies in the set of all the `-α_i`. If `a ∈ f`, a
power of the rotation `R` sends `a` to some `-α_i`. `R` keeps faces and sizes. The faces that contain `-α_i` are the sets `{-α_i} ∪ e_*(g)` with `g` a
face for the nodes different from `i` (the link theorem of `Step49`), with `|g| = |f| - 1`. The induction hypothesis for `g` gives a face with `n - 1`
elements, and one goes back with the inverse power of `R`. (2) `gamma_ridge2`: each face `g` with `n - 1` elements lies in exactly two faces with `n`
elements. For rank `1` the almost positive roots are `α` and `-α`, so `∅` lies in the two sets `{α}` and `{-α}`. For higher rank `g` is not empty, and
the same rotation and link give a bijection with the faces above a ridge of a system of rank `n - 1`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F60

namespace Gamma

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

/-- Internal: a face of `Γ` lies in `Φ_{≥-1}`. -/
theorem subset_aPos_of_mem_gammaC {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    {cs : CoxeterSystem M W} {χ : Bicolouring cs} {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) :
    f ⊆ aPos cs :=
  ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).1

/-- Internal: a singleton `{a}`, `a ∈ Φ_{≥-1}`, is a face of `Γ` (no pair of distinct elements). -/
theorem singleton_mem_gammaC {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    ({a} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
  rw [F16.CpfApi.mem_gammaC_iff]
  refine ⟨Finset.singleton_subset_iff.2 ha, ?_⟩
  intro x hx y hy hxy
  rw [Finset.mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

theorem exists_inv_iter {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    ∃ k' : ℕ, ∀ a ∈ aPos cs,
      (Rphi χ)^[k'] ((Rphi χ)^[k] a) = a ∧ (Rphi χ)^[k] ((Rphi χ)^[k'] a) = a := by
  obtain ⟨N, hN, hfix⟩ := F60.Rot.exists_period cs χ
  have hle : k + 1 ≤ N * (k + 1) := Nat.le_mul_of_pos_left _ hN
  refine ⟨N * (k + 1) - k, fun a ha => ?_⟩
  have h1 : N * (k + 1) - k + k = N * (k + 1) := by omega
  have h2 : k + (N * (k + 1) - k) = N * (k + 1) := by omega
  have h3 : (Rphi χ)^[N * (k + 1)] a = a := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed (hfix a ha) _
  constructor
  · rw [← Function.iterate_add_apply, h1]
    exact h3
  · rw [← Function.iterate_add_apply, h2]
    exact h3

open Classical in
/-- Internal: if `R^[k']` undoes `R^[k]` on `Φ_{≥-1}`, then the image of the image of a subset of `Φ_{≥-1}` is the
subset again. -/
theorem image_iter_back {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k k' : ℕ)
    (hk : ∀ a ∈ aPos cs, (Rphi χ)^[k'] ((Rphi χ)^[k] a) = a)
    (f : Finset (B →₀ ℝ)) (hf : f ⊆ aPos cs) :
    (f.image (Rphi χ)^[k]).image (Rphi χ)^[k'] = f := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    rw [hk z (hf hz)]
    exact hz
  · intro hx
    exact ⟨(Rphi χ)^[k] x, ⟨x, hx, rfl⟩, hk x (hf hx)⟩

open Classical in
/-- Internal: `R^[k]` maps a face of `Γ` to a face of the same size. -/
theorem rot_face {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) :
    f.image (Rphi χ)^[k] ∈ gammaC χ ∧ (f.image (Rphi χ)^[k]).card = f.card := by
  have h := F60.Rot.image_iterate_mem_gammaC cs χ k f (subset_aPos_of_mem_gammaC hf)
  exact ⟨h.1.2 hf, h.2⟩

/-- Internal: `-α_i` is not the image of a vector of `V_{I-i}` under `Finsupp.mapDomain e` (its `α_i`-coefficient is
`-1`, the one of the image is `0`: `i` is not in the range of `e`). -/
theorem neg_simple_ne_mapDomain {B B' : Type} (e : B' → B) (i : B)
    (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k) (b' : B' →₀ ℝ) :
    -simpleRoot i ≠ Finsupp.mapDomain e b' := by
  intro h
  have hi : i ∉ Set.range e := by
    rintro ⟨k', hk'⟩
    exact ((hrange i).2 ⟨k', hk'⟩) rfl
  have h0 : Finsupp.mapDomain e b' i = 0 := Finsupp.mapDomain_of_notMem_range _ _ hi
  rw [← h] at h0
  have h1 : (-simpleRoot i : B →₀ ℝ) i = -1 := by
    rw [Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self]
  rw [h1] at h0
  norm_num at h0

/-- Internal: `Finsupp.mapDomain e` is injective on `ℝ`-valued finitely supported functions. -/
theorem mapDomain_inj_real {B B' : Type} (e : B' → B) (he : Function.Injective e) :
    Function.Injective (Finsupp.mapDomain e : (B' →₀ ℝ) → (B →₀ ℝ)) :=
  Finsupp.mapDomain_injective he

open Classical in
/-- Internal: the link face `{-α_i} ∪ e(h)` has `|h| + 1` elements. -/
theorem insert_neg_card {B B' : Type} (e : B' → B) (he : Function.Injective e) (i : B)
    (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k) (h : Finset (B' →₀ ℝ)) :
    (insert (-simpleRoot i) (h.image (Finsupp.mapDomain e))).card = h.card + 1 := by
  have hnot : -simpleRoot i ∉ h.image (Finsupp.mapDomain e) := by
    intro hmem
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hmem
    exact neg_simple_ne_mapDomain e i hrange b hb.symm
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (mapDomain_inj_real e he)]

open Classical in
/-- Internal: `h ↦ {-α_i} ∪ e(h)` is injective. -/
theorem insert_image_inj {B B' : Type} (e : B' → B) (he : Function.Injective e) (i : B)
    (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k) {h1 h2 : Finset (B' →₀ ℝ)}
    (heq : insert (-simpleRoot i) (h1.image (Finsupp.mapDomain e)) =
      insert (-simpleRoot i) (h2.image (Finsupp.mapDomain e))) : h1 = h2 := by
  have hn : ∀ h : Finset (B' →₀ ℝ), -simpleRoot i ∉ h.image (Finsupp.mapDomain e) := by
    intro h hmem
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hmem
    exact neg_simple_ne_mapDomain e i hrange b hb.symm
  have e1 : (insert (-simpleRoot i) (h1.image (Finsupp.mapDomain e))).erase (-simpleRoot i) =
      (insert (-simpleRoot i) (h2.image (Finsupp.mapDomain e))).erase (-simpleRoot i) := by
    rw [heq]
  rw [Finset.erase_insert (hn h1), Finset.erase_insert (hn h2)] at e1
  exact Finset.image_injective (mapDomain_inj_real e he) e1

open Classical in
theorem link_pkg {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (P : Prop)
    (h : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B),
      Function.Injective e → (∀ k, k ≠ i ↔ ∃ k', e k' = k) → Fintype.card B' + 1 = Fintype.card B →
      (∀ f : Finset (B →₀ ℝ), (f ∈ gammaC χ ∧ -simpleRoot i ∈ f) ↔
        ∃ g ∈ gammaC χ', f = insert (-simpleRoot i) (g.image (Finsupp.mapDomain e))) → P) : P :=
  F60.Rot.exists_link cs χ i P (fun cs' χ' e _ι he hrange hM hc _hι _hιs hcard =>
    h cs' χ' e he hrange hcard (fun f => F49.link_neg cs χ i cs' χ' e he hrange hM hc f))

open Classical in
/-- Internal (PURITY, by induction on the rank): every face of `Γ` has at most `n` elements and lies in a face of
exactly `n` elements, `n = |B|`. -/
theorem pure_aux : ∀ (n : ℕ) {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs), Fintype.card B = n →
    ∀ f ∈ gammaC χ, f.card ≤ Fintype.card B ∧ ∃ g ∈ gammaC χ, f ⊆ g ∧ g.card = Fintype.card B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B W _ _ _ M cs χ hn f hf
    rcases f.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · subst h0
      obtain ⟨h1, h2⟩ := F60.Rot.negSimple_mem_gammaC cs χ
      exact ⟨by simp, _, h1, Finset.empty_subset _, h2⟩
    · have hsub : f ⊆ aPos cs := subset_aPos_of_mem_gammaC hf
      obtain ⟨k, i, hki⟩ := (F49.rot_neg cs χ).1 a (hsub ha)
      obtain ⟨hf', hcf'⟩ := rot_face cs χ k hf
      have hmem' : -simpleRoot i ∈ f.image (Rphi χ)^[k] := Finset.mem_image.2 ⟨a, ha, hki⟩
      obtain ⟨k', hk'⟩ := exists_inv_iter cs χ k
      refine link_pkg cs χ i _ ?_
      intro B' W' _ _ _ M' cs' χ' e he hrange hcard hlink
      obtain ⟨g, hg, hfg⟩ := (hlink _).1 ⟨hf', hmem'⟩
      obtain ⟨hgc, h, hh, hgh, hhc⟩ := ih (Fintype.card B') (by omega) cs' χ' rfl g hg
      have hH : insert (-simpleRoot i) (h.image (Finsupp.mapDomain e)) ∈ gammaC χ :=
        ((hlink _).2 ⟨h, hh, rfl⟩).1
      have hHcard : (insert (-simpleRoot i) (h.image (Finsupp.mapDomain e))).card = Fintype.card B := by
        rw [insert_neg_card e he i hrange h, hhc]
        exact hcard
      have hf'H : f.image (Rphi χ)^[k] ⊆ insert (-simpleRoot i) (h.image (Finsupp.mapDomain e)) := by
        rw [hfg]
        exact Finset.insert_subset_insert _ (Finset.image_subset_image hgh)
      have hcard_f : f.card ≤ Fintype.card B := by
        have h1 : f.card = (insert (-simpleRoot i) (g.image (Finsupp.mapDomain e))).card :=
          hcf'.symm.trans (congrArg Finset.card hfg)
        have h2 := Finset.card_insert_le (-simpleRoot i) (g.image (Finsupp.mapDomain e))
        have h3 : (g.image (Finsupp.mapDomain e)).card ≤ g.card := Finset.card_image_le
        omega
      obtain ⟨hH', hcH'⟩ := rot_face cs χ k' hH
      refine ⟨hcard_f, _, hH', ?_, ?_⟩
      · intro x hx
        exact Finset.mem_image.2 ⟨(Rphi χ)^[k] x, hf'H (Finset.mem_image.2 ⟨x, hx, rfl⟩),
          (hk' x (hsub hx)).1⟩
      · rw [hcH', hHcard]

open Classical in
/-- Internal (RIDGE-2, by induction on the rank): every `(n-2)`-face of `Γ` lies in exactly two `n`-faces,
`n = |B|`. -/
theorem ridge_aux : ∀ (n : ℕ) {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs), Fintype.card B = n →
    ∀ g ∈ gammaC χ, g.card + 1 = Fintype.card B →
      ((gammaC χ).filter (fun f => g ⊆ f ∧ f.card = Fintype.card B)).card = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B W _ _ _ M cs χ hn g hg hgc
    by_cases h1 : Fintype.card B = 1
    ·
      have hg0 : g = ∅ := Finset.card_eq_zero.1 (by omega)
      obtain ⟨i⟩ : Nonempty B := Fintype.card_pos_iff.1 (by omega)
      have hu : ∀ j : B, j = i := F16.RkModel.uniq_of_card h1 i
      have hmem : ∀ a, a ∈ aPos cs ↔ a = simpleRoot i ∨ a = -simpleRoot i :=
        F16.RkModel.mem_aPos_iff cs i hu
      have hne : simpleRoot i ≠ -simpleRoot i := F16.RkModel.simpleRoot_ne_neg i
      have hset : (gammaC χ).filter (fun f => g ⊆ f ∧ f.card = Fintype.card B) =
          {({simpleRoot i} : Finset (B →₀ ℝ)), {-simpleRoot i}} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hg0,
          Finset.empty_subset, true_and]
        constructor
        · rintro ⟨hfγ, hfc⟩
          rw [h1] at hfc
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hfc
          have ha : a ∈ aPos cs := subset_aPos_of_mem_gammaC hfγ (Finset.mem_singleton_self a)
          rcases (hmem a).1 ha with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨singleton_mem_gammaC cs χ ((hmem _).2 (Or.inl rfl)), by rw [Finset.card_singleton, h1]⟩
          · exact ⟨singleton_mem_gammaC cs χ ((hmem _).2 (Or.inr rfl)), by rw [Finset.card_singleton, h1]⟩
      rw [hset]
      exact Finset.card_pair (fun h => hne (Finset.singleton_injective h))
    ·
      have hg1 : 0 < g.card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.1 hg1
      have hsub : g ⊆ aPos cs := subset_aPos_of_mem_gammaC hg
      obtain ⟨k, i, hki⟩ := (F49.rot_neg cs χ).1 a (hsub ha)
      obtain ⟨hg', hcg'⟩ := rot_face cs χ k hg
      have hmem' : -simpleRoot i ∈ g.image (Rphi χ)^[k] := Finset.mem_image.2 ⟨a, ha, hki⟩
      obtain ⟨k', hk'⟩ := exists_inv_iter cs χ k
      refine link_pkg cs χ i _ ?_
      intro B' W' _ _ _ M' cs' χ' e he hrange hcard hlink
      obtain ⟨g'', hg'', hgeq⟩ := (hlink _).1 ⟨hg', hmem'⟩
      have hg''c : g''.card + 1 = Fintype.card B' := by
        have h2 : (g.image (Rphi χ)^[k]).card = g''.card + 1 := by
          rw [hgeq]
          exact insert_neg_card e he i hrange g''
        omega
      have hIH := ih (Fintype.card B') (by omega) cs' χ' rfl g'' hg'' hg''c
      have hrot : ((gammaC χ).filter (fun f => g ⊆ f ∧ f.card = Fintype.card B)).card =
          ((gammaC χ).filter
            (fun f => g.image (Rphi χ)^[k] ⊆ f ∧ f.card = Fintype.card B)).card := by
        refine Finset.card_nbij' (fun f : Finset (B →₀ ℝ) => f.image (Rphi χ)^[k])
          (fun f : Finset (B →₀ ℝ) => f.image (Rphi χ)^[k']) ?_ ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter] at hf ⊢
          obtain ⟨hfγ, hgf, hfc⟩ := hf
          obtain ⟨hfγ', hfc'⟩ := rot_face cs χ k hfγ
          exact ⟨hfγ', Finset.image_subset_image hgf, hfc'.trans hfc⟩
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter] at hf ⊢
          obtain ⟨hfγ, hgf, hfc⟩ := hf
          obtain ⟨hfγ', hfc'⟩ := rot_face cs χ k' hfγ
          refine ⟨hfγ', ?_, hfc'.trans hfc⟩
          have hs := Finset.image_subset_image (f := (Rphi χ)^[k']) hgf
          rwa [image_iter_back cs χ k k' (fun a ha => (hk' a ha).1) g hsub] at hs
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter] at hf
          exact image_iter_back cs χ k k' (fun a ha => (hk' a ha).1) f (subset_aPos_of_mem_gammaC hf.1)
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter] at hf
          exact image_iter_back cs χ k' k (fun a ha => (hk' a ha).2) f (subset_aPos_of_mem_gammaC hf.1)
      have hlinkc : ((gammaC χ').filter (fun f => g'' ⊆ f ∧ f.card = Fintype.card B')).card =
          ((gammaC χ).filter
            (fun f => g.image (Rphi χ)^[k] ⊆ f ∧ f.card = Fintype.card B)).card := by
        refine Finset.card_nbij
          (fun h : Finset (B' →₀ ℝ) => insert (-simpleRoot i) (h.image (Finsupp.mapDomain e))) ?_ ?_ ?_
        · intro h hh
          simp only [Finset.mem_coe, Finset.mem_filter] at hh ⊢
          obtain ⟨hhγ, hgh, hhc⟩ := hh
          refine ⟨((hlink _).2 ⟨h, hhγ, rfl⟩).1, ?_, ?_⟩
          · rw [hgeq]
            exact Finset.insert_subset_insert _ (Finset.image_subset_image hgh)
          · rw [insert_neg_card e he i hrange h, hhc]
            exact hcard
        · intro h1' _ h2' _ heq
          exact insert_image_inj e he i hrange (h1 := h1') (h2 := h2') heq
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter] at hf
          obtain ⟨hfγ, hgf, hfc⟩ := hf
          have hnegf : -simpleRoot i ∈ f := hgf hmem'
          obtain ⟨h, hh, hfh⟩ := (hlink f).1 ⟨hfγ, hnegf⟩
          refine (Set.mem_image _ _ _).2 ⟨h, ?_, hfh.symm⟩
          simp only [Finset.mem_coe, Finset.mem_filter]
          refine ⟨hh, ?_, ?_⟩
          · intro y hy
            have hy1 : Finsupp.mapDomain e y ∈ g.image (Rphi χ)^[k] := by
              rw [hgeq]
              exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨y, hy, rfl⟩)
            have hy2 := hgf hy1
            rw [hfh] at hy2
            rcases Finset.mem_insert.1 hy2 with hy3 | hy3
            · exact absurd hy3.symm (neg_simple_ne_mapDomain e i hrange y)
            · obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 hy3
              rw [mapDomain_inj_real e he hzy] at hz
              exact hz
          · have hc := insert_neg_card e he i hrange h
            rw [← hfh, hfc] at hc
            omega
      exact hrot.trans (hlinkc.symm.trans hIH)

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem gamma_pure [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ f ∈ gammaC χ, f.card ≤ Fintype.card B ∧ ∃ g ∈ gammaC χ, f ⊆ g ∧ g.card = Fintype.card B := by
  exact pure_aux _ cs χ rfl

open Classical in
theorem gamma_ridge2 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ g ∈ gammaC χ, g.card + 1 = Fintype.card B →
      ((gammaC χ).filter (fun f => g ⊆ f ∧ f.card = Fintype.card B)).card = 2 := by
  exact ridge_aux _ cs χ rfl

end Exports

end Gamma

end F60
