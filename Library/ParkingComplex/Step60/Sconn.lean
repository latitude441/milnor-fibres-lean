/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step60.Gamma

@[expose] public section

/-!
# The cluster complex is strongly connected

HAND PROOF. Two facets are neighbours if they have `n - 1` common elements. The theorem `gamma_strongConn` says that each two facets are joined by a
chain of neighbours. Induction on the rank `n`. Let `P` be the facet of all negative simple roots. (1) A facet that contains some `-α_i` is joined to
`P` (`reach_of_mem`): the facets with `-α_i` are the facets of the cluster complex for the other nodes with `-α_i` added; `P` is one of them, and a
chain in rank `n - 1` gives a chain in rank `n`. (2) Replace `-α_j` by `α_j` in `P`. This is again a facet, `P_j`, and a neighbour of `P`
(`f0_facet`). As `R` exchanges `α_j` and `-α_j` in the direction that depends on the colour, and `n ≥ 2`, step (1) also joins `P` with its rotated
facets `R^k P`. (3) Let `f` be any facet. A power of `R` sends one of its roots to a negative simple root, so the rotated facet is joined to `P`.
Rotating back joins `f` to a rotated `P`, so to `P`. For rank at most `1` two different facets are already neighbours, because they have no common
element.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F60

namespace Sconn

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- Internal: the adjacency relation of the statement of `gamma_strongConn`. -/
def Adj [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (g g' : Finset (B →₀ ℝ)) : Prop :=
  g ∈ gammaC χ ∧ g' ∈ gammaC χ ∧ g.card = Fintype.card B ∧ g'.card = Fintype.card B ∧
    (g ∩ g').card + 1 = Fintype.card B

open Classical in
/-- Internal: strong connectivity of the facets of `Γ`. -/
def SC [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ f ∈ gammaC χ, ∀ f' ∈ gammaC χ, f.card = Fintype.card B → f'.card = Fintype.card B →
    Relation.ReflTransGen (Adj χ) f f'

theorem rtg_symm {α : Type} {r : α → α → Prop} (hs : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hs _ _ hbc) ih

open Classical in
theorem adj_symm [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {g g' : Finset (B →₀ ℝ)} (h : Adj χ g g') : Adj χ g' g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h2, h1, h4, h3, ?_⟩
  rw [Finset.inter_comm]
  exact h5

open Classical in
theorem adj_image [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ)
    {g g' : Finset (B →₀ ℝ)} (h : Adj χ g g') : Adj χ (g.image (Rphi χ)^[k]) (g'.image (Rphi χ)^[k]) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hg : g ⊆ aPos cs := ((F16.CpfApi.mem_gammaC_iff χ g).1 h1).1
  have hg' : g' ⊆ aPos cs := ((F16.CpfApi.mem_gammaC_iff χ g').1 h2).1
  have hA := Rot.image_iterate_mem_gammaC cs χ k g hg
  have hA' := Rot.image_iterate_mem_gammaC cs χ k g' hg'
  have hinj : Set.InjOn (Rphi χ)^[k] ((g : Set (B →₀ ℝ)) ∪ (g' : Set (B →₀ ℝ))) :=
    (F49.C1Api.iterate_injOn cs χ k).mono
      (Set.union_subset (Finset.coe_subset.2 hg) (Finset.coe_subset.2 hg'))
  refine ⟨hA.1.2 h1, hA'.1.2 h2, hA.2.trans h3, hA'.2.trans h4, ?_⟩
  rw [← Finset.image_inter_of_injOn g g' hinj,
    Finset.card_image_of_injOn (hinj.mono (fun x hx =>
      Or.inl (Finset.mem_coe.2 (Finset.mem_inter.1 (Finset.mem_coe.1 hx)).1)))]
  exact h5

open Classical in
theorem rtg_image [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ)
    {f f' : Finset (B →₀ ℝ)} (h : Relation.ReflTransGen (Adj χ) f f') :
    Relation.ReflTransGen (Adj χ) (f.image (Rphi χ)^[k]) (f'.image (Rphi χ)^[k]) :=
  Relation.ReflTransGen.lift (fun g : Finset (B →₀ ℝ) => g.image (Rphi χ)^[k])
    (fun _ _ hab => adj_image cs χ k hab) _ _ h

theorem md_neg_simple {B' : Type} (e : B' → B) (k : B') :
    Finsupp.mapDomain e (-simpleRoot k : B' →₀ ℝ) = -simpleRoot (e k) := by
  unfold simpleRoot
  rw [← Finsupp.single_neg, Finsupp.mapDomain_single, Finsupp.single_neg]

open Classical in
theorem reach_of_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (IH : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs'),
      Fintype.card B' + 1 = Fintype.card B → SC χ')
    (i : B) (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) (hc : f.card = Fintype.card B)
    (hi : -simpleRoot i ∈ f) :
    Relation.ReflTransGen (Adj χ) f (Finset.univ.image fun j : B => -simpleRoot j) := by
  refine Rot.exists_link cs χ i _ ?_
  intro B' W' _ _ _ M' cs' χ' e ι he hrange hM hcol hι hιs hcard
  have hlink := F49.link_neg cs χ i cs' χ' e he hrange hM hcol
  have hnot : i ∉ Set.range e := by
    rintro ⟨k', hk'⟩
    exact ((hrange i).2 ⟨k', hk'⟩) rfl
  have hnotin : ∀ g : Finset (B' →₀ ℝ),
      -simpleRoot i ∉ g.image (Finsupp.mapDomain e) := by
    intro g hg
    obtain ⟨b', -, hb'⟩ := Finset.mem_image.1 hg
    have h0 := Finsupp.mapDomain_of_notMem_range b' i hnot
    rw [hb'] at h0
    have h1 : (-simpleRoot i : B →₀ ℝ) i = -1 := by
      rw [Finsupp.neg_apply]; unfold simpleRoot; rw [Finsupp.single_eq_same]
    rw [h1] at h0
    norm_num at h0
  have hinjmd : Function.Injective (Finsupp.mapDomain e : (B' →₀ ℝ) → (B →₀ ℝ)) :=
    Finsupp.mapDomain_injective he
  have hcardφ : ∀ g : Finset (B' →₀ ℝ),
      (insert (-simpleRoot i) (g.image (Finsupp.mapDomain e))).card = g.card + 1 := by
    intro g
    rw [Finset.card_insert_of_notMem (hnotin g), Finset.card_image_of_injective _ hinjmd]
  obtain ⟨g, hg, hfg⟩ := (hlink f).1 ⟨hf, hi⟩
  have hgc : g.card = Fintype.card B' := by
    have := hcardφ g
    rw [← hfg, hc] at this
    omega
  have hrt := IH cs' χ' hcard g hg _ (Rot.negSimple_mem_gammaC cs' χ').1 hgc
    (Rot.negSimple_mem_gammaC cs' χ').2
  have hstep : ∀ g1 g2 : Finset (B' →₀ ℝ), Adj χ' g1 g2 →
      Adj χ (insert (-simpleRoot i) (g1.image (Finsupp.mapDomain e)))
        (insert (-simpleRoot i) (g2.image (Finsupp.mapDomain e))) := by
    intro g1 g2 h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨((hlink _).2 ⟨g1, h1, rfl⟩).1, ((hlink _).2 ⟨g2, h2, rfl⟩).1, ?_, ?_, ?_⟩
    · rw [hcardφ, h3]; omega
    · rw [hcardφ, h4]; omega
    · rw [← Finset.insert_inter_distrib, ← Finset.image_inter_of_injOn g1 g2 (hinjmd.injOn),
        Finset.card_insert_of_notMem (hnotin (g1 ∩ g2)),
        Finset.card_image_of_injective _ hinjmd]
      omega
  have hl : Relation.ReflTransGen (Adj χ) (insert (-simpleRoot i) (g.image (Finsupp.mapDomain e)))
      (insert (-simpleRoot i)
        ((Finset.univ.image fun k : B' => -simpleRoot k).image (Finsupp.mapDomain e))) :=
    Relation.ReflTransGen.lift
    (fun g : Finset (B' →₀ ℝ) => insert (-simpleRoot i) (g.image (Finsupp.mapDomain e)))
    (fun _ _ hab => hstep _ _ hab) _ _ hrt
  have hP : insert (-simpleRoot i)
      ((Finset.univ.image fun k : B' => -simpleRoot k).image (Finsupp.mapDomain e)) =
      Finset.univ.image fun j : B => -simpleRoot j := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨_, ⟨k', rfl⟩, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨e k', (md_neg_simple e k').symm⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · exact Or.inl (by rw [hj])
      · obtain ⟨k', hk'⟩ := (hrange j).1 hj
        exact Or.inr ⟨_, ⟨k', rfl⟩, by rw [md_neg_simple, hk']⟩
  rw [hfg]
  rw [hP] at hl
  exact hl

open Classical in
theorem f0_facet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (j : B) :
    (insert (simpleRoot j) ((Finset.univ.image fun i : B => -simpleRoot i).erase (-simpleRoot j)))
      ∈ gammaC χ ∧
    (insert (simpleRoot j) ((Finset.univ.image fun i : B => -simpleRoot i).erase (-simpleRoot j))).card
      = Fintype.card B := by
  have hjmem : -simpleRoot j ∈ (Finset.univ.image fun i : B => -simpleRoot i) :=
    Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  have hnot : simpleRoot j ∉
      (Finset.univ.image fun i : B => -simpleRoot i).erase (-simpleRoot j) := by
    intro h
    obtain ⟨-, h2⟩ := Finset.mem_erase.1 h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h2
    exact F44.Vert.simpleRoot_ne_neg j k hk.symm
  refine ⟨?_, ?_⟩
  · rw [F16.CpfApi.mem_gammaC_iff]
    have hneg : ∀ x ∈ (Finset.univ.image fun i : B => -simpleRoot i).erase (-simpleRoot j),
        ∃ k, k ≠ j ∧ x = -simpleRoot k := by
      intro x hx
      obtain ⟨hne, hx2⟩ := Finset.mem_erase.1 hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx2
      exact ⟨k, fun h => hne (by rw [h]), rfl⟩
    have hcj : ∀ k, k ≠ j → Compat χ (-simpleRoot k) (simpleRoot j) := by
      intro k hk
      refine ⟨0, k, rfl, ?_⟩
      show (simpleRoot j : B →₀ ℝ) k = 0
      unfold simpleRoot
      rw [Finsupp.single_apply]
      simp [Ne.symm hk]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact F44.Vert.simpleRoot_mem_aPos cs j
      · obtain ⟨k, -, rfl⟩ := hneg x hx
        exact F44.Vert.neg_simpleRoot_mem_aPos cs k
    · intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · exact absurd rfl hab
        · obtain ⟨k, hk, rfl⟩ := hneg b hb
          exact ((F49.compat_c1 cs χ).1 _ (F44.Vert.neg_simpleRoot_mem_aPos cs k) _
            (F44.Vert.simpleRoot_mem_aPos cs j)).1 (hcj k hk)
      · obtain ⟨k, hk, rfl⟩ := hneg a ha
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact hcj k hk
        · obtain ⟨l, hl, rfl⟩ := hneg b hb
          refine ⟨0, k, rfl, ?_⟩
          exact F49.C1Api.neg_simpleRoot_ne (fun h => hab (by rw [h]))
  · rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hjmem]
    have hinj : Function.Injective (fun i : B => -simpleRoot i) := by
      intro i k hik
      have h' : (Finsupp.single i (1 : ℝ)) = Finsupp.single k 1 := neg_injective hik
      exact Finsupp.single_left_injective one_ne_zero h'
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have := Fintype.card_pos_iff.2 ⟨j⟩
    omega

open Classical in
theorem sc_of_reach [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hB : 2 ≤ Fintype.card B)
    (hA : ∀ f ∈ gammaC χ, f.card = Fintype.card B → ∀ i : B, -simpleRoot i ∈ f →
      Relation.ReflTransGen (Adj χ) f (Finset.univ.image fun j : B => -simpleRoot j)) : SC χ := by
  have hPf := Rot.negSimple_mem_gammaC cs χ
  have hPsub : (Finset.univ.image fun j : B => -simpleRoot j) ⊆ aPos cs :=
    ((F16.CpfApi.mem_gammaC_iff χ _).1 hPf.1).1
  obtain ⟨N, hN, hper⟩ := Rot.exists_period cs χ
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hperq : ∀ (q : ℕ), ∀ a ∈ aPos cs, (Rphi χ)^[(N' + 1) * q] a = a := by
    intro q a ha
    rw [Function.iterate_mul]
    exact Function.iterate_fixed (hper a ha) q
  have himg_id : ∀ (q : ℕ) (g : Finset (B →₀ ℝ)), g ⊆ aPos cs →
      g.image (Rphi χ)^[(N' + 1) * q] = g := by
    intro q g hg
    rw [Finset.image_congr (g := id) (fun a ha => hperq q a (hg ha)), Finset.image_id]
  have himgimg : ∀ (g : Finset (B →₀ ℝ)) (m k : ℕ),
      (g.image (Rphi χ)^[k]).image (Rphi χ)^[m] = g.image (Rphi χ)^[m + k] := by
    intro g m k
    rw [Finset.image_image, Function.iterate_add]
  have hD0 : Relation.ReflTransGen (Adj χ)
      ((Finset.univ.image fun j : B => -simpleRoot j).image (Rphi χ)^[0])
      (Finset.univ.image fun j : B => -simpleRoot j) := by
    rw [Function.iterate_zero, Finset.image_id]
  have hDadd : ∀ m1 m2 : ℕ,
      Relation.ReflTransGen (Adj χ)
        ((Finset.univ.image fun j : B => -simpleRoot j).image (Rphi χ)^[m1])
        (Finset.univ.image fun j : B => -simpleRoot j) →
      Relation.ReflTransGen (Adj χ)
        ((Finset.univ.image fun j : B => -simpleRoot j).image (Rphi χ)^[m2])
        (Finset.univ.image fun j : B => -simpleRoot j) →
      Relation.ReflTransGen (Adj χ)
        ((Finset.univ.image fun j : B => -simpleRoot j).image (Rphi χ)^[m1 + m2])
        (Finset.univ.image fun j : B => -simpleRoot j) := by
    intro m1 m2 h1 h2
    rw [← himgimg]
    exact (rtg_image cs χ m1 h2).trans h1
  have hDmul : ∀ m : ℕ,
      Relation.ReflTransGen (Adj χ)
        ((Finset.univ.image fun j : B => -simpleRoot j).image (Rphi χ)^[m])
        (Finset.univ.image fun j : B => -simpleRoot j) →
      ∀ t : ℕ, Relation.ReflTransGen (Adj χ)
        ((Finset.univ.image fun j : B => -simpleRoot j).image (Rphi χ)^[m * t])
        (Finset.univ.image fun j : B => -simpleRoot j) := by
    intro m hm t
    induction t with
    | zero => simpa using hD0
    | succ t ih =>
      rw [Nat.mul_succ]
      exact hDadd _ _ ih hm
  obtain ⟨j⟩ : Nonempty B := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨k, hkj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) j
  obtain ⟨hF0, hF0c⟩ := f0_facet cs χ j
  have hF0sub := ((F16.CpfApi.mem_gammaC_iff χ _).1 hF0).1
  have hkF0 : -simpleRoot k ∈
      (insert (simpleRoot j) ((Finset.univ.image fun i : B => -simpleRoot i).erase (-simpleRoot j))) := by
    refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩⟩)
    intro h
    have h' : (Finsupp.single k (1 : ℝ)) = Finsupp.single j 1 := neg_injective h
    exact hkj (Finsupp.single_left_injective one_ne_zero h')
  have hF0P := hA _ hF0 hF0c k hkF0
  have hkey : ∀ m : ℕ, (Rphi χ)^[m] (simpleRoot j) = -simpleRoot j →
      Relation.ReflTransGen (Adj χ)
        ((Finset.univ.image fun j : B => -simpleRoot j).image (Rphi χ)^[m])
        (Finset.univ.image fun j : B => -simpleRoot j) := by
    intro m hm
    have hG := Rot.image_iterate_mem_gammaC cs χ m _ hF0sub
    have hGP := hA _ (hG.1.2 hF0) (hG.2.trans hF0c) j
      (Finset.mem_image.2 ⟨simpleRoot j, Finset.mem_insert_self _ _, hm⟩)
    exact (rtg_symm (fun _ _ => adj_symm χ) (rtg_image cs χ m hF0P)).trans hGP
  have hD1 : Relation.ReflTransGen (Adj χ)
      ((Finset.univ.image fun j : B => -simpleRoot j).image (Rphi χ)^[1])
      (Finset.univ.image fun j : B => -simpleRoot j) := by
    by_cases hw : χ.colour j = false
    · exact hkey 1 (by rw [Function.iterate_one]; exact F49.C1Api.rphi_white χ j hw)
    · have hb : χ.colour j = true := by simpa using hw
      have h1 : (Rphi χ)^[N'] (simpleRoot j) = -simpleRoot j := by
        have hr := F44.Vert.rphi_black χ hb
        have h0 := hper _ (F44.Vert.neg_simpleRoot_mem_aPos cs j)
        rw [Function.iterate_succ_apply, hr] at h0
        exact h0
      have h2 := hDmul N' (hkey N' h1) N'
      have h3 : (Finset.univ.image fun j : B => -simpleRoot j).image (Rphi χ)^[N' * N'] =
          (Finset.univ.image fun j : B => -simpleRoot j).image (Rphi χ)^[1] := by
        rcases Nat.eq_zero_or_pos N' with h0 | hpos
        · subst h0
          have e1 := himg_id 1 _ hPsub
          simpa using e1.symm
        · obtain ⟨L, rfl⟩ : ∃ L, N' = L + 1 := ⟨N' - 1, by omega⟩
          have e1 : (L + 1) * (L + 1) = 1 + (L + 1 + 1) * L := by ring
          rw [e1, ← himgimg, himg_id _ _ hPsub]
      rw [h3] at h2
      exact h2
  have hall : ∀ m : ℕ, Relation.ReflTransGen (Adj χ)
      ((Finset.univ.image fun j : B => -simpleRoot j).image (Rphi χ)^[m])
      (Finset.univ.image fun j : B => -simpleRoot j) := by
    intro m
    simpa using hDmul 1 hD1 m
  have hreach : ∀ f ∈ gammaC χ, f.card = Fintype.card B →
      Relation.ReflTransGen (Adj χ) f (Finset.univ.image fun j : B => -simpleRoot j) := by
    intro f hf hc
    have hfsub := ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).1
    obtain ⟨a, ha⟩ : f.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨k, i, hk⟩ := (F49.rot_neg cs χ).1 a (hfsub ha)
    have hG := Rot.image_iterate_mem_gammaC cs χ k f hfsub
    have hgP := hA _ (hG.1.2 hf) (hG.2.trans hc) i (Finset.mem_image.2 ⟨a, ha, hk⟩)
    have hfe : (f.image (Rphi χ)^[k]).image (Rphi χ)^[N' * k] = f := by
      rw [himgimg, show N' * k + k = (N' + 1) * k by ring]
      exact himg_id k f hfsub
    have := rtg_image cs χ (N' * k) hgP
    rw [hfe] at this
    exact this.trans (hall _)
  intro f hf f' hf' hc hc'
  exact (hreach f hf hc).trans (rtg_symm (fun _ _ => adj_symm χ) (hreach f' hf' hc'))

open Classical in
theorem sc_main : ∀ n : ℕ, ∀ {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs), Fintype.card B = n → SC χ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B W _ _ _ M cs χ hn
    have IH : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
        (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs'),
        Fintype.card B' + 1 = Fintype.card B → SC χ' := by
      intro B' W' _ _ _ M' cs' χ' h
      exact ih (Fintype.card B') (by omega) cs' χ' rfl
    by_cases h2 : 2 ≤ Fintype.card B
    · exact sc_of_reach cs χ h2 (fun f hf hc i hi => reach_of_mem cs χ IH i f hf hc hi)
    · intro f hf f' hf' hc hc'
      by_cases hff : f = f'
      · rw [hff]
      · have hone : Fintype.card B = 1 := by
          rcases Nat.lt_or_ge (Fintype.card B) 1 with h | h
          · exfalso
            have h0 : Fintype.card B = 0 := by omega
            apply hff
            rw [h0] at hc hc'
            rw [Finset.card_eq_zero.1 hc, Finset.card_eq_zero.1 hc']
          · omega
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (hc.trans hone)
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 (hc'.trans hone)
        refine Relation.ReflTransGen.single ⟨hf, hf', hc, hc', ?_⟩
        have hab : a ≠ b := fun h => hff (by rw [h])
        rw [Finset.singleton_inter_of_notMem (by simpa using hab)]
        simp [hone]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
theorem gamma_strongConn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ f ∈ gammaC χ, ∀ f' ∈ gammaC χ, f.card = Fintype.card B → f'.card = Fintype.card B →
      Relation.ReflTransGen (fun g g' : Finset (B →₀ ℝ) => g ∈ gammaC χ ∧ g' ∈ gammaC χ ∧
        g.card = Fintype.card B ∧ g'.card = Fintype.card B ∧ (g ∩ g').card + 1 = Fintype.card B) f f' := by
  exact sc_main (Fintype.card B) cs χ rfl

end Exports

end Sconn

end F60
