/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step60.Main
public import Library.ParkingComplex.Step72.Lev

@[expose] public section

/-!
# Each cluster is a facet of the subword complex

HAND PROOF. `clusterIsFacet`: for each maximal compatible set `C` of almost positive roots, the letters of the levels `0, …, h + 1` whose root is not
in `C` form a reduced word of the longest element.
(1) The negative simple roots are pairwise compatible (`negSimple_mem_gammaC`). They are the roots of level `0` and of level `h + 1`, so the kept word
is the word of the `h` blocks of the levels `1, …, h` (`keptWord_negSimple`), which is a reduced word of `w₀` by the hypothesis `SteinbergWord`. (2)
Let `g` and `g'` be compatible sets of `n` roots with `n - 1` common roots, and let the claim hold for `g` (`deltaFacet_step`). The ridge property
gives a root `β'` different from the root of `g ∖ g'` such that the claim holds for `(g ∩ g') ∪ {β'}`; by the hypothesis `FacetCompat` this set is
compatible. Exactly two compatible sets of `n` roots contain `g ∩ g'`, so the new set is `g'`. (3) Each cluster has `n` roots, and two clusters are
joined by a chain of steps as in (2) (purity and strong connectedness of the cluster complex). So the claim goes from the negative simple roots to
`C`.

FIDELITY. This is a support file. It states no printed result of the paper. `SteinbergWord`, `TypeLev`, `FacetCompat` and `RidgeDeltaRoots` are
explicit hypotheses. The group is finite and irreducible.
-/

namespace HXT124

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Pos

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (`colour(k)`, the letters of the block `ρ_k`).  The indices of colour
`decide (k % 2 = 1)`: white (`I+`) for even `k`, black (`I-`) for odd `k`, in a fixed order (`Finset.toList`). -/
noncomputable def blockLetters [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) : List B :=
  (Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))).toList

/-- (`g_k`): `g_0 = t+ = c_w = χ.prod false` and `g_(k+1) = g_k ρ_k`, where `ρ_k = χ.prod (decide (k % 2 = 1))`
(`t+ = c_w` for even `k`, `t- = c_b` for odd `k`; `c = c_b c_w = t- t+`, `t+` acting first). -/
noncomputable def gLev [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ → W
  | 0 => χ.prod false
  | k + 1 => gLev χ k * χ.prod (decide (k % 2 = 1))

/-- (`β(k, t) = g_k α_t`): the root at the position `(k, t)` of the word `Q = ρ_0 ρ_1 ⋯ ρ_(h+1)`. -/
noncomputable def posRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (t : B) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (gLev χ k) (simpleRoot t)

open Classical in
/-- (the KEPT letters of `ρ_k` for a set of roots `C`): the `t` of `blockLetters χ k` with
`posRoot cs χ k t ∉ C` (the positions of `Q` at level `k` that are not in `C`). -/
noncomputable def keptLetters [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (k : ℕ) : List B :=
  (blockLetters χ k).filter (fun t => decide (posRoot cs χ k t ∉ C))

/-- the kept letters of the levels `i, i + 1, …, j - 1`, level by level (`j - i` is natural
subtraction: the empty word when `j ≤ i`). -/
noncomputable def keptWord [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : List B :=
  ((List.range' i (j - i)).map (keptLetters cs χ C)).flatten

/-- the letters of the `m` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+m-1)`. -/
noncomputable def blockWord [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m : ℕ) : List B :=
  ((List.range' i m).map (blockLetters χ)).flatten

end Pos

section NamedInputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def ClusterIsFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C →
    cs.IsReduced (keptWord cs χ C 0 (χ.order + 2)) ∧
      cs.wordProd (keptWord cs χ C 0 (χ.order + 2)) = F16.longest cs Set.univ

def SteinbergWord [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ i : ℕ, cs.IsReduced (blockWord χ i χ.order) ∧ cs.wordProd (blockWord χ i χ.order) = F16.longest cs Set.univ

end NamedInputs

section TaskProps

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def TypeLev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  IsIrreducible M → ∀ p : ℕ, p ≤ χ.order + 1 → ∀ b : B →₀ ℝ,
    (b ∈ lev χ p ↔ ∃ t, χ.colour t = decide (p % 2 = 1) ∧ b = posRoot cs χ p t)

end TaskProps

section N1Props

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def DeltaFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Finset (B →₀ ℝ)) :
    Prop :=
  cs.IsReduced (keptWord cs χ D 0 (χ.order + 2)) ∧
    cs.wordProd (keptWord cs χ D 0 (χ.order + 2)) = F16.longest cs Set.univ

open Classical in
def RidgeDeltaRoots [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (P : Finset (B →₀ ℝ)) (β : B →₀ ℝ), β ∈ aPos cs → β ∉ P → DeltaFacet cs χ (insert β P) →
    ∃ β' ∈ aPos cs, β' ∉ P ∧ β' ≠ β ∧ DeltaFacet cs χ (insert β' P)

def FacetCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ D : Finset (B →₀ ℝ), D ⊆ aPos cs → DeltaFacet cs χ D → D ∈ gammaC χ

end N1Props

section N1End

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
theorem negSimple_mem_gammaC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Finset.univ.image (fun i : B => -simpleRoot i) ∈ gammaC χ ∧
      (Finset.univ.image (fun i : B => -simpleRoot i)).card = Fintype.card B := by
  have hmem : ∀ i : B, -simpleRoot i ∈ aPos cs := fun i =>
    (F44.Bridge.mem_aPos cs _).mpr (Or.inr ⟨i, rfl⟩)
  have hinj : Function.Injective (fun i : B => -simpleRoot i) := by
    intro i j h
    have h' : simpleRoot i = simpleRoot j := neg_inj.mp h
    exact Finsupp.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0) h'
  refine ⟨?_, ?_⟩
  · unfold gammaC
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact hmem i
    · intro a ha b hb hab
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
      rw [F72.Rot.compat_neg_simpleRoot cs χ i (hmem j)]
      have hij : i ≠ j := fun h => hab (by rw [h])
      have hji : j ≠ i := fun h => hij h.symm
      simp [simpleRoot, hij]
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

open Classical in
theorem keptWord_negSimple [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hLev : TypeLev cs χ) :
    keptWord cs χ (Finset.univ.image (fun i : B => -simpleRoot i)) 0 (χ.order + 2) = blockWord χ 1 χ.order := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  have htop := (F44.top_levels cs χ hL).2
  have hposLev : ∀ k, k ≤ χ.order + 1 → ∀ t ∈ blockLetters χ k, posRoot cs χ k t ∈ lev χ k := by
    intro k hk t ht
    have hc : χ.colour t = decide (k % 2 = 1) := by
      unfold blockLetters at ht
      rw [Finset.mem_toList, Finset.mem_filter] at ht
      exact ht.2
    exact (hLev hM k hk _).mpr ⟨t, hc, rfl⟩
  have hin : ∀ j : B, -simpleRoot j ∈ Finset.univ.image (fun i : B => -simpleRoot i) := fun j =>
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hneg0 : ∀ j : B, χ.colour j = false → -simpleRoot j ∈ lev χ 0 := by
    intro j hj
    unfold lev
    rw [if_pos (by norm_num)]
    exact ⟨-simpleRoot j, ⟨j, hj, rfl⟩, rfl⟩
  have h0 : keptLetters cs χ (Finset.univ.image (fun i : B => -simpleRoot i)) 0 = [] := by
    unfold keptLetters
    rw [List.filter_eq_nil_iff]
    intro t ht
    have hl := hposLev 0 (Nat.zero_le _) t ht
    unfold lev at hl
    rw [if_pos (by norm_num)] at hl
    obtain ⟨x, ⟨j, -, rfl⟩, hx⟩ := hl
    have hx' : posRoot cs χ 0 t = -simpleRoot j := by
      rw [← hx]
      rfl
    simp only [decide_eq_true_eq, not_not]
    rw [hx']
    exact hin j
  have htopk : keptLetters cs χ (Finset.univ.image (fun i : B => -simpleRoot i)) (χ.order + 1) = [] := by
    unfold keptLetters
    rw [List.filter_eq_nil_iff]
    intro t ht
    have hl := hposLev (χ.order + 1) le_rfl t ht
    rw [htop] at hl
    obtain ⟨j, -, hj⟩ := hl
    simp only [decide_eq_true_eq, not_not]
    rw [hj]
    exact hin j
  have hmid : ∀ k ∈ List.range' 1 χ.order,
      keptLetters cs χ (Finset.univ.image (fun i : B => -simpleRoot i)) k = blockLetters χ k := by
    intro k hk
    rw [List.mem_range'_1] at hk
    obtain ⟨hk1, hk2⟩ := hk
    unfold keptLetters
    rw [List.filter_eq_self]
    intro t ht
    have hl := hposLev k (by omega) t ht
    simp only [decide_eq_true_eq]
    intro hmemF
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmemF
    rw [← hj] at hl
    cases hcj : χ.colour j with
    | true =>
      have h1 : -simpleRoot j ∈ lev χ (χ.order + 1) := by
        rw [htop]
        exact ⟨j, hcj, rfl⟩
      have := F72.Lev.lev_unique cs hM χ hl h1 (by omega) le_rfl
      omega
    | false =>
      have := F72.Lev.lev_unique cs hM χ hl (hneg0 j hcj) (by omega) (by omega)
      omega
  have hsplit : List.range' 0 (χ.order + 2 - 0) = 0 :: (List.range' 1 χ.order ++ [χ.order + 1]) := by
    rw [Nat.sub_zero, show χ.order + 2 = χ.order + 1 + 1 from rfl, List.range'_succ, List.range'_concat]
    simp only [Nat.zero_add, Nat.one_mul, Nat.add_comm 1 χ.order]
  unfold keptWord
  rw [hsplit]
  simp only [List.map_cons, List.map_append, List.map_nil, List.flatten_cons, List.flatten_append,
    List.flatten_nil, h0, htopk, List.nil_append, List.append_nil]
  unfold blockWord
  rw [List.map_congr_left hmid]

open Classical in
theorem deltaFacet_step [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hFC : FacetCompat cs χ) (hRR : RidgeDeltaRoots cs χ) {g g' : Finset (B →₀ ℝ)} (hg : g ∈ gammaC χ)
    (hg' : g' ∈ gammaC χ) (hcard : g.card = Fintype.card B) (hcard' : g'.card = Fintype.card B)
    (hcap : (g ∩ g').card + 1 = Fintype.card B) (hD : DeltaFacet cs χ g) : DeltaFacet cs χ g' := by
  have hsubA : ∀ {f : Finset (B →₀ ℝ)}, f ∈ gammaC χ → f ⊆ aPos cs := by
    intro f hf
    unfold gammaC at hf
    rw [Finset.mem_filter, Finset.mem_powerset] at hf
    exact hf.1
  have hPg : g ∩ g' ∈ gammaC χ := by
    have hg0 := hg
    unfold gammaC at hg0 ⊢
    rw [Finset.mem_filter, Finset.mem_powerset] at hg0 ⊢
    exact ⟨fun x hx => hg0.1 (Finset.mem_inter.mp hx).1,
      fun a ha b hb hab => hg0.2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hab⟩
  have hsd : (g \ g').card = 1 := by
    have := Finset.card_sdiff_add_card_inter g g'
    omega
  obtain ⟨β, hβ⟩ := Finset.card_eq_one.mp hsd
  have hβmem : β ∈ g \ g' := by
    rw [hβ]
    exact Finset.mem_singleton_self β
  have hβg : β ∈ g := (Finset.mem_sdiff.mp hβmem).1
  have hβg' : β ∉ g' := (Finset.mem_sdiff.mp hβmem).2
  have hgeq : g = insert β (g ∩ g') := by
    ext x
    rw [Finset.mem_insert, Finset.mem_inter]
    constructor
    · intro hx
      by_cases hx' : x ∈ g'
      · exact Or.inr ⟨hx, hx'⟩
      · left
        have : x ∈ g \ g' := Finset.mem_sdiff.mpr ⟨hx, hx'⟩
        rw [hβ] at this
        exact Finset.mem_singleton.mp this
    · rintro (rfl | ⟨hx, -⟩)
      · exact hβg
      · exact hx
  have hβA : β ∈ aPos cs := hsubA hg hβg
  have hβP : β ∉ g ∩ g' := fun h => hβg' (Finset.mem_inter.mp h).2
  have hD1 : DeltaFacet cs χ (insert β (g ∩ g')) := by
    rw [← hgeq]
    exact hD
  obtain ⟨β', hβ'A, hβ'P, hne, hD'⟩ := hRR (g ∩ g') β hβA hβP hD1
  have hg''A : insert β' (g ∩ g') ⊆ aPos cs := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hβ'A
    · exact hsubA hg (Finset.mem_inter.mp hx).1
  have hg''Γ : insert β' (g ∩ g') ∈ gammaC χ := hFC _ hg''A hD'
  have hg''card : (insert β' (g ∩ g')).card = Fintype.card B := by
    rw [Finset.card_insert_of_notMem hβ'P]
    exact hcap
  have hgg' : g ≠ g' := by
    intro h
    rw [← h, Finset.inter_self] at hcap
    omega
  have hg''g : insert β' (g ∩ g') ≠ g := by
    intro h
    have h1 : β' ∈ g := h ▸ Finset.mem_insert_self β' (g ∩ g')
    have h2 : β' ∉ g' := fun h2 => hβ'P (Finset.mem_inter.mpr ⟨h1, h2⟩)
    have h3 : β' ∈ g \ g' := Finset.mem_sdiff.mpr ⟨h1, h2⟩
    rw [hβ] at h3
    exact hne (Finset.mem_singleton.mp h3)
  have h2 := F60.gamma_ridge2 cs χ (g ∩ g') hPg hcap
  have hg''g' : insert β' (g ∩ g') = g' := by
    by_contra hc
    obtain ⟨x, y, -, hS⟩ := Finset.card_eq_two.mp h2
    have m1 : g ∈ ({x, y} : Finset (Finset (B →₀ ℝ))) := by
      rw [← hS]
      exact Finset.mem_filter.mpr ⟨hg, fun z hz => (Finset.mem_inter.mp hz).1, hcard⟩
    have m2 : g' ∈ ({x, y} : Finset (Finset (B →₀ ℝ))) := by
      rw [← hS]
      exact Finset.mem_filter.mpr ⟨hg', fun z hz => (Finset.mem_inter.mp hz).2, hcard'⟩
    have m3 : insert β' (g ∩ g') ∈ ({x, y} : Finset (Finset (B →₀ ℝ))) := by
      rw [← hS]
      exact Finset.mem_filter.mpr ⟨hg''Γ, Finset.subset_insert _ _, hg''card⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3
    rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2 <;> rcases m3 with e3 | e3 <;>
      first
        | exact hgg' (e1.trans e2.symm)
        | exact hg''g (e3.trans e1.symm)
        | exact hc (e3.trans e2.symm)
  rw [← hg''g']
  exact hD'

theorem clusterIsFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hN3 : SteinbergWord cs χ) (hLev : TypeLev cs χ) (hFC : FacetCompat cs χ) (hRR : RidgeDeltaRoots cs χ) :
    ClusterIsFacet cs χ := by
  unfold ClusterIsFacet
  intro C hC
  obtain ⟨hC1, hC2⟩ := hC
  obtain ⟨hF0, hF0card⟩ := negSimple_mem_gammaC cs χ
  have hkw := keptWord_negSimple cs hM χ hLev
  obtain ⟨-, g, hg, hCg, hgcard⟩ := F60.gamma_pure cs χ C hC1
  have hCcard : C.card = Fintype.card B := by
    rw [hC2 g hg hCg]
    exact hgcard
  have hchain := F60.gamma_strongConn cs χ _ hF0 C hC1 hF0card hCcard
  clear hCcard hCg hg hgcard g hC1 hC2
  show DeltaFacet cs χ C
  induction hchain with
  | refl =>
    unfold DeltaFacet
    rw [hkw]
    exact hN3 1
  | tail _ hr ih =>
    first
      | exact deltaFacet_step cs χ hFC hRR hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2 ih
      | exact deltaFacet_step cs χ hFC hRR hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 (by convert hr.2.2.2.2 using 3) ih

end N1End

end HXT124
