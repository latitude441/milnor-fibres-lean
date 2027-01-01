/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step10.Main
public import Library.ParkingComplex.Step1.Sphere

@[expose] public section

/-!
# A complex is a homology sphere if a stellar subdivision of it is one

HAND PROOF. `stellar_reflect`: let `Δ` be a finite complex, `τ` a nonempty face and `n` a vertex not in `Δ`. If the stellar subdivision of `Δ` at `τ`
with the new vertex `n` is a `ℤ`-homology `d`-sphere, then so is `Δ`. (A homology sphere is a complex in which the link of each face has the homology
of the sphere of the right dimension.)
Strong induction on the number of faces of `Δ` (`reflect_card`). The empty face: a complex and its stellar subdivision have the same homology. A face
`s` that contains `τ`: choose `a` in `τ`; then `(s ∖ {a}) ∪ {n}` is a face of the subdivision (`mem_stellar_swap_aux`) with the same link as `s` in
`Δ` (`link_stellar_swap_aux`) and the same number of vertices. A nonempty face `s` that does not contain `τ` is a face of the subdivision also; its
link there is the link of `s` in `Δ` or a stellar subdivision of it, and that link has fewer faces, so the induction applies.
The theorem is first proved for a finite vertex set and then carried over along the embedding of the vertices in use. `stellarSeq_reflect` repeats it
along a list of stellar steps, by induction on the list.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT11

open F1 F10

section Defs

variable {V : Type} [LinearOrder V]

def StellarValid : Finset (Finset V) → List (Finset V × V) → Prop
  | _, [] => True
  | Δ, (τ, n) :: L => τ ∈ Δ ∧ τ.Nonempty ∧ (∀ s ∈ Δ, n ∉ s) ∧ StellarValid (stellar Δ τ n) L

end Defs

section Reflect

variable {V : Type} [LinearOrder V]

attribute [local instance high] Finset.decidableDforallFinset

lemma erase_union_sdiff {W : Type} [DecidableEq W] {s τ : Finset W} {a : W} (hts : τ ⊆ s) (ha : a ∈ τ) :
    τ.erase a ∪ (s \ τ) = s.erase a := by
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
  constructor
  · rintro (⟨hxa, hxτ⟩ | ⟨hxs, hxτ⟩)
    · exact ⟨hxa, hts hxτ⟩
    · exact ⟨fun hxa => hxτ (hxa ▸ ha), hxs⟩
  · rintro ⟨hxa, hxs⟩
    by_cases hxτ : x ∈ τ
    · exact Or.inl ⟨hxa, hxτ⟩
    · exact Or.inr ⟨hxs, hxτ⟩

lemma mem_stellar_swap_aux {W : Type} [LinearOrder W] (Δ : Finset (Finset W)) (τ : Finset W) (n : W)
    (hD : IsComplex Δ) (s : Finset W) (hs : s ∈ Δ) (hts : τ ⊆ s) (a : W) (ha : a ∈ τ) :
    insert n (s.erase a) ∈ stellar Δ τ n := by
  have hτ : τ ∈ Δ := hD.2 s hs τ hts
  have hβ : s \ τ ∈ link Δ τ := by
    rw [F1.Sphere.mem_link]
    refine ⟨hD.2 s hs _ Finset.sdiff_subset, Finset.sdiff_disjoint, ?_⟩
    rw [Finset.union_comm, Finset.union_sdiff_of_subset hts]
    exact hs
  have hunion : τ.erase a ∪ (s \ τ) = s.erase a := erase_union_sdiff hts ha
  apply (F10.mem_stellar Δ τ n (insert n (s.erase a))).2
  refine Or.inr ⟨τ.erase a, Finset.erase_ssubset ha, s \ τ, hβ, ?_⟩
  rw [hunion]

lemma link_stellar_swap_aux {W : Type} [LinearOrder W] (Δ : Finset (Finset W)) (τ : Finset W) (n : W)
    (hD : IsComplex Δ) (hn : ∀ s ∈ Δ, n ∉ s) (s : Finset W) (hs : s ∈ Δ) (hts : τ ⊆ s) (a : W)
    (ha : a ∈ τ) : link (stellar Δ τ n) (insert n (s.erase a)) = link Δ s := by
  have hτ : τ ∈ Δ := hD.2 s hs τ hts
  have hne : τ.Nonempty := ⟨a, ha⟩
  have ha_s : a ∈ s := hts ha
  have hna : n ∉ s := hn s hs
  have hnae : n ∉ s.erase a := fun h => hna (Finset.mem_of_mem_erase h)
  let s' := insert n (s.erase a)
  have hunion0 : τ.erase a ∪ (s \ τ) = s.erase a := erase_union_sdiff hts ha
  ext t
  constructor
  · intro ht
    rw [F1.Sphere.mem_link] at ht
    obtain ⟨_htSt, hdisj, htu⟩ := ht
    have hn_s' : n ∈ s' := Finset.mem_insert_self n _
    have hnt : n ∉ t := Finset.disjoint_right.mp hdisj hn_s'
    have htu_not : t ∪ s' ∉ Δ := fun h => hn _ h (Finset.mem_union_right t hn_s')
    rcases (F10.mem_stellar Δ τ n (t ∪ s')).1 htu with ⟨hΔu, _⟩ | ⟨α, hα, β, hβ, heq⟩
    · exact absurd hΔu htu_not
    have hβmem := (F1.Sphere.mem_link Δ τ β).1 hβ
    have hnαβ : n ∉ α ∪ β := by
      intro hnab
      rcases Finset.mem_union.mp hnab with hnα | hnβ
      · exact hn α (hD.2 τ hτ α (le_of_lt hα)) hnα
      · exact hn β hβmem.1 hnβ
    have htu_eq : t ∪ s' = insert n (t ∪ s.erase a) := by
      simp only [s', Finset.union_insert]
    have hsplit : t ∪ s.erase a = α ∪ β := by
      have herase : (t ∪ s').erase n = t ∪ s.erase a := by
        rw [htu_eq, Finset.erase_insert]
        intro h
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hnt h1
        · exact hnae h2
      rw [← herase, heq, Finset.erase_insert hnαβ]
    have hτa : τ.erase a ⊆ α := by
      intro x hx
      have hxU : x ∈ α ∪ β := by
        rw [← hsplit]
        exact Finset.mem_union_right t
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hts (Finset.mem_erase.mp hx).2⟩)
      rcases Finset.mem_union.mp hxU with hxα | hxβ
      · exact hxα
      · exact absurd hxβ (Finset.disjoint_right.mp hβmem.2.1 (Finset.mem_erase.mp hx).2)
    have haα : a ∉ α := by
      intro haα
      have hτsub : τ ⊆ α := by
        intro x hx
        by_cases hxa : x = a
        · exact hxa ▸ haα
        · exact hτa (Finset.mem_erase.mpr ⟨hxa, hx⟩)
      exact ne_of_lt hα (Finset.Subset.antisymm (le_of_lt hα) hτsub)
    have hαeq : α = τ.erase a := Finset.Subset.antisymm
      (fun x hx => Finset.mem_erase.mpr ⟨fun h => haα (h ▸ hx), le_of_lt hα hx⟩) hτa
    have hat : a ∉ t := by
      intro hat
      have : a ∈ α ∪ β := by
        rw [← hsplit]
        exact Finset.mem_union_left _ hat
      rcases Finset.mem_union.mp this with hαa | hβa
      · exact haα hαa
      · exact Finset.disjoint_left.mp hβmem.2.1 hβa ha
    have hdisS : Disjoint t s := by
      rw [Finset.disjoint_left]
      intro x hx hxs
      by_cases hxa : x = a
      · exact hat (hxa ▸ hx)
      · exact Finset.disjoint_left.mp hdisj hx (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxa, hxs⟩))
    have htsΔ : t ∪ s ∈ Δ := by
      have hcalc : t ∪ s = τ ∪ β := by
        calc t ∪ s = t ∪ insert a (s.erase a) := by rw [Finset.insert_erase ha_s]
          _ = insert a (t ∪ s.erase a) := by rw [Finset.union_insert]
          _ = insert a (α ∪ β) := by rw [hsplit]
          _ = insert a ((τ.erase a) ∪ β) := by rw [hαeq]
          _ = insert a (τ.erase a) ∪ β := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro (rfl | hx)
              · exact Or.inl (Or.inl rfl)
              · rcases hx with hxα | hxβ
                · exact Or.inl (Or.inr hxα)
                · exact Or.inr hxβ
            · rintro (hx | hxβ)
              · rcases hx with rfl | hxα
                · exact Or.inl rfl
                · exact Or.inr (Or.inl hxα)
              · exact Or.inr (Or.inr hxβ)
          _ = τ ∪ β := by rw [Finset.insert_erase ha]
      rw [hcalc, Finset.union_comm]
      exact hβmem.2.2
    rw [F1.Sphere.mem_link]
    exact ⟨hD.2 (t ∪ s) htsΔ t Finset.subset_union_left, hdisS, htsΔ⟩
  · intro ht
    rw [F1.Sphere.mem_link] at ht
    obtain ⟨htΔ, hdis, htuΔ⟩ := ht
    have hnt : n ∉ t := hn t htΔ
    have hat : a ∉ t := Finset.disjoint_right.mp hdis ha_s
    have hτt : ¬ τ ⊆ t := fun hsub => hat (hsub ha)
    have htSt : t ∈ stellar Δ τ n := (F10.mem_stellar Δ τ n t).2 (Or.inl ⟨htΔ, hτt⟩)
    have hdis' : Disjoint t s' := by
      rw [Finset.disjoint_left]
      intro x hx hxs'
      rcases Finset.mem_insert.mp hxs' with rfl | hxe
      · exact hnt hx
      · exact Finset.disjoint_left.mp hdis hx (Finset.mem_of_mem_erase hxe)
    let β := (s \ τ) ∪ t
    have hβτ : β ∪ τ = t ∪ s := by
      calc β ∪ τ = ((s \ τ) ∪ t) ∪ τ := rfl
        _ = (s \ τ) ∪ (t ∪ τ) := by rw [Finset.union_assoc]
        _ = (s \ τ) ∪ (τ ∪ t) := by rw [Finset.union_comm t τ]
        _ = ((s \ τ) ∪ τ) ∪ t := by rw [← Finset.union_assoc]
        _ = (τ ∪ (s \ τ)) ∪ t := by rw [Finset.union_comm (s \ τ) τ]
        _ = s ∪ t := by rw [Finset.union_sdiff_of_subset hts]
        _ = t ∪ s := by rw [Finset.union_comm]
    have hβlink : β ∈ link Δ τ := by
      rw [F1.Sphere.mem_link]
      refine ⟨hD.2 _ (hβτ.symm ▸ htuΔ) _ Finset.subset_union_left, ?_, hβτ.symm ▸ htuΔ⟩
      rw [Finset.disjoint_left]
      intro x hx hxτ
      rcases Finset.mem_union.mp hx with hxs | hxt
      · exact (Finset.mem_sdiff.mp hxs).2 hxτ
      · exact Finset.disjoint_left.mp hdis hxt (hts hxτ)
    have heq : t ∪ s' = insert n (τ.erase a ∪ β) := by
      have h2 : τ.erase a ∪ β = t ∪ s.erase a := by
        calc τ.erase a ∪ β = τ.erase a ∪ ((s \ τ) ∪ t) := rfl
          _ = (τ.erase a ∪ (s \ τ)) ∪ t := by rw [Finset.union_assoc]
          _ = s.erase a ∪ t := by rw [hunion0]
          _ = t ∪ s.erase a := by rw [Finset.union_comm]
      rw [show t ∪ s' = insert n (t ∪ s.erase a) by simp only [s', Finset.union_insert], h2]
    have htuSt : t ∪ s' ∈ stellar Δ τ n := by
      rw [heq]
      exact (F10.mem_stellar Δ τ n _).2
        (Or.inr ⟨τ.erase a, Finset.erase_ssubset ha, β, hβlink, rfl⟩)
    rw [F1.Sphere.mem_link]
    exact ⟨htSt, hdis', htuSt⟩

lemma reflect_card {W : Type} [LinearOrder W] [Fintype W] (k : ℕ) : ∀ Δ : Finset (Finset W),
    Δ.card = k → ∀ d : ℤ, IsComplex Δ → ∀ τ : Finset W, τ ∈ Δ → τ.Nonempty → ∀ n : W,
      (∀ s ∈ Δ, n ∉ s) → IsHomologySphere (stellar Δ τ n) d → IsHomologySphere Δ d := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Δ hk d hD τ hτ hne n hn hS
    refine ⟨hD, ?_⟩
    intro s hs i
    by_cases hse : s = ∅
    · subst hse
      rw [F1.Sphere.link_empty]
      have hempty : (∅ : Finset W) ∈ stellar Δ τ n :=
        (F10.mem_stellar Δ τ n ∅).2
          (Or.inl ⟨hD.1, fun hτe => hne.ne_empty (Finset.subset_empty.mp hτe)⟩)
      obtain ⟨e⟩ := F10.Glueing.stellarHomology_of (fun W _ Γ σ m ρ => F10.mem_stellar Γ σ m ρ)
        W Δ τ n hD hτ hne hn i
      have h0 := hS.2 ∅ hempty i
      rw [F1.Sphere.link_empty] at h0
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · obtain ⟨f⟩ := h0.1 hi
        exact ⟨e.symm.trans f⟩
      · have := h0.2 hi
        exact e.symm.toEquiv.injective.subsingleton
    · by_cases hτs : τ ⊆ s
      · obtain ⟨a, ha⟩ := hne
        have ha_s : a ∈ s := hτs ha
        have hs' : insert n (s.erase a) ∈ stellar Δ τ n :=
          mem_stellar_swap_aux Δ τ n hD s hs hτs a ha
        have hlink := link_stellar_swap_aux Δ τ n hD hn s hs hτs a ha
        have hcard : (insert n (s.erase a)).card = s.card := by
          rw [Finset.card_insert_of_notMem (fun h => hn s hs (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem ha_s]
          exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero_of_mem ha_s))
        have hread := hS.2 _ hs' i
        rw [hlink, hcard] at hread
        exact hread
      · have hsS : s ∈ stellar Δ τ n := (F10.mem_stellar Δ τ n s).2 (Or.inl ⟨hs, hτs⟩)
        have hns : n ∉ s := hn s hs
        obtain ⟨_, _, hno, hyes⟩ := F10.Links.linkOld_of (fun W _ Γ σ m ρ => F10.mem_stellar Γ σ m ρ)
          W Δ τ n hD hτ hne hn s hsS hns
        by_cases hu : s ∪ τ ∈ Δ
        · obtain ⟨hl, hτs', hne', hn'⟩ := hyes hu
          have hsph : IsHomologySphere (link (stellar Δ τ n) s) (d - s.card) :=
            F1.Sphere.sphere_link (stellar Δ τ n) d s hS hsS
          rw [hl] at hsph
          have hlt : (link Δ s).card < k := by
            rw [← hk]
            apply Finset.card_lt_card
            refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ Δ)).2 ⟨s, hs, ?_⟩
            intro hm
            rw [Finset.mem_filter] at hm
            obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hse
            exact Finset.disjoint_left.mp hm.2.1 hx hx
          have hIH := ih (link Δ s).card hlt (link Δ s) rfl (d - s.card)
            (F1.Sphere.isComplex_link Δ s hD hs) (τ \ s) hτs' hne' n hn' hsph
          exact F10.SubHS.at_empty hIH i
        · rw [← hno hu]
          exact hS.2 s hsS i

/-- STELLAR REFLECT: if the stellar subdivision of a complex at a nonempty face with a fresh vertex is a
`ℤ`-homology `d`-sphere, so is the complex. -/
theorem stellar_reflect (Δ : Finset (Finset V)) (d : ℤ) (hD : IsComplex Δ) (τ : Finset V)
    (hτ : τ ∈ Δ) (hne : τ.Nonempty) (n : V) (hn : ∀ s ∈ Δ, n ∉ s)
    (h : IsHomologySphere (stellar Δ τ n) d) : IsHomologySphere Δ d := by
  classical
  set S : Finset V := insert n (Δ.biUnion id)
  have hsub : ∀ s ∈ Δ, s ⊆ S := fun s hs x hx =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨s, hs, hx⟩)
  obtain ⟨K, hK⟩ := F10.Stellar.pushFacts.exists_pull V Δ S hsub
  set ιe : {x // x ∈ S} ↪o V := OrderEmbedding.subtype (fun x => x ∈ S)
  let τ' : Finset {x // x ∈ S} := τ.subtype (fun x => x ∈ S)
  let n' : {x // x ∈ S} := ⟨n, Finset.mem_insert_self n _⟩
  have hτmap : τ'.map ιe.toEmbedding = τ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, τ', ιe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hsub τ hτ hx⟩, hx, rfl⟩
  have hιn : ιe n' = n := rfl
  have hst : stellar Δ τ n = push ιe (stellar K τ' n') := by
    rw [← F10.Stellar.pushFacts.push_stellar, hτmap, hιn, hK]
  have hτ' : τ' ∈ K := by
    have : τ ∈ push ιe K := hK ▸ hτ
    obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp this
    rw [← hτmap] at hteq
    rwa [← Finset.map_inj.mp hteq]
  have hne' : τ'.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hsub τ hτ hx⟩, by simp [τ', hx]⟩
  have hn' : ∀ s ∈ K, n' ∉ s := by
    intro s hs hm
    have hmem : s.map ιe.toEmbedding ∈ Δ := hK ▸ Finset.mem_image_of_mem _ hs
    exact hn _ hmem (Finset.mem_map.mpr ⟨n', hm, rfl⟩)
  have hStell : IsHomologySphere (stellar K τ' n') d := by
    have hpush : IsHomologySphere (push ιe (stellar K τ' n')) d := by rwa [← hst]
    exact (F10.Stellar.pushFacts.push_isHomologySphere _ _ ιe _ d).1 hpush
  have hKC : IsComplex K := (F10.Stellar.pushFacts.push_isComplex _ _ ιe K).1 (hK ▸ hD)
  have hKs : IsHomologySphere K d := reflect_card K.card K rfl d hKC τ' hτ' hne' n' hn' hStell
  rw [← hK]
  exact (F10.Stellar.pushFacts.push_isHomologySphere _ _ ιe K d).2 hKs

/-- STELLAR REFLECT along a valid list of stellar steps. -/
theorem stellarSeq_reflect (Δ : Finset (Finset V)) (d : ℤ) (hD : IsComplex Δ) (L : List (Finset V × V))
    (hL : StellarValid Δ L) (h : IsHomologySphere (stellarSeq Δ L) d) : IsHomologySphere Δ d := by
  induction L generalizing Δ hD with
  | nil =>
    simpa [stellarSeq] using h
  | cons p L ih =>
    obtain ⟨τ, n⟩ := p
    have hv : τ ∈ Δ ∧ τ.Nonempty ∧ (∀ s ∈ Δ, n ∉ s) ∧ StellarValid (stellar Δ τ n) L := by
      simpa [StellarValid] using hL
    obtain ⟨hτ, hne, hn, htail⟩ := hv
    have hseq : stellarSeq Δ ((τ, n) :: L) = stellarSeq (stellar Δ τ n) L := by
      simp [stellarSeq]
    have h' : IsHomologySphere (stellarSeq (stellar Δ τ n) L) d := by
      simpa [hseq] using h
    have hC : IsComplex (stellar Δ τ n) := F10.stellar_isComplex Δ τ n hD hτ hne hn
    exact stellar_reflect Δ d hD τ hτ hne n hn (ih (stellar Δ τ n) hC htail h')

end Reflect

end HXT11
