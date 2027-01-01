/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FormNonnegOfNonneg

@[expose] public section

/-!
# First clusters over a face, and minimal clusters

HAND PROOF. The labels have an order `ρ`, and the clusters have the lexicographic order of their increasing lists. `D(C)` is the set of the labels `k` of `C` such that an earlier cluster contains `C` without `k`. (1) `lex_insert_lt`: for `x < y` that are not in a finite set
`T` of numbers, `T ∪ {x}` comes before `T ∪ {y}`. The proof is by induction on the number of elements of `T`. If the least element `a` of `T` is less than `x`, both lists start with `a`, and the induction applies to the rest; if not, the list with `x` starts with `x`, and the other list starts with
a larger number. So an exchange of a label for a smaller one gives an earlier cluster (`lexLt_exchange`). (2) `minimal_of_D`: if `D(C) ⊆ f` and an exchange of `k ∈ C ∖ f` for a smaller label gives a cluster, then this cluster is earlier and contains `C ∖ {k}`, so
`k ∈ D(C) ⊆ f`, a contradiction. So `C` is minimal over `f`. (3) `D_of_first`: let `C` be the first cluster that contains `f`, and `k ∈ D(C)` with `k ∉ f`. The earlier cluster of the definition contains `f`, a contradiction, because the order is asymmetric. So `D(C) ⊆ f`.
(4) `unitProof_COR46R`: by (3) and by (2) with the hypothesis `LEM45`, `C` is the first cluster over `f` if and only if `D(C) ⊆ f`. The same hypothesis for `f = D(C)` gives the second part, that the wall roots of `C` at the labels outside `D(C)` are the set `Π(D(C))`.

FIDELITY. A support file: it states no numbered result of the paper. The last theorem is conditional: `LEM45` (a cluster that is minimal over `f` is the first cluster over `f`, and its wall roots outside `f` are `Π(f)`) is a named hypothesis here.
-/

namespace P1F3R

open F1 F16 FUSS P1OF

open Classical in
def COR46 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C →
        (∀ f, f ⊆ C → (IsFirst χ m ρ C f ↔ Dset χ m ρ C ⊆ f)) ∧
        (↑((C \ Dset χ m ρ C).image (wallR cs (lamL χ) C)) : Set (B →₀ ℝ)) = PiF cs χ (Dset χ m ρ C)

open Classical in
/-- `C` is MINIMAL OVER `f` (Lemma 4.5): no exchange of a label `k` of `C \ f` for a smaller label `l` (`ρ l < ρ k`) gives a
cluster `(C \ k) ∪ {l}`. -/
def MinOver {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C f : Finset ((B →₀ ℝ) × ℕ)) : Prop :=
  ∀ k ∈ C, k ∉ f → ∀ l ∈ labelsM cs m, ρ l < ρ k → ¬ IsCl χ m (insert l (C.erase k))

open Classical in
/-- **The key lemma**, a named hypothesis here: let `C` be a cluster and `f ⊆ C`, and suppose that `C`
is minimal over `f`: no exchange of a label `k` of `C \ f` for a smaller label `l` (`ρ l < ρ k`) gives a cluster
`(C \ k) ∪ {l}`. Then `C` is the first cluster that contains `f`, and `{g(C, k) : k ∈ C \ f} = Π(f)`. -/
def LEM45 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ C f : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C → f ⊆ C →
        MinOver χ m ρ C f →
        IsFirst χ m ρ C f ∧ (↑((C \ f).image (wallR cs (lamL χ) C)) : Set (B →₀ ℝ)) = PiF cs χ f

section Proof

/-- LEX on lists of naturals is asymmetric. -/
theorem lex_asymm_nat {l l' : List ℕ} (h : List.Lex (· < ·) l l') : ¬ List.Lex (· < ·) l' l := by
  induction h with
  | nil => intro h'; cases h'
  | cons _ ih =>
    intro h'
    cases h' with
    | cons h' => exact ih h'
    | rel h' => exact lt_irrefl _ h'
  | rel hab =>
    intro h'
    cases h' with
    | cons h' => exact lt_irrefl _ hab
    | rel h' => exact lt_asymm hab h'

/-- Two finite sets of naturals that differ in one element: the one with the smaller element comes first in LEX of
their increasing lists. -/
theorem lex_insert_lt : ∀ (n : ℕ) (T : Finset ℕ), T.card = n → ∀ x y : ℕ, x ∉ T → y ∉ T → x < y →
    List.Lex (· < ·) ((insert x T).sort (· ≤ ·)) ((insert y T).sort (· ≤ ·)) := by
  intro n
  induction n with
  | zero =>
    intro T hT x y _ _ hxy
    rw [Finset.card_eq_zero.mp hT]
    rw [LawfulSingleton.insert_empty_eq, LawfulSingleton.insert_empty_eq, Finset.sort_singleton, Finset.sort_singleton]
    exact List.Lex.rel hxy
  | succ n ih =>
    intro T hT x y hx hy hxy
    have hne : T.Nonempty := by
      rw [← Finset.card_pos, hT]
      omega
    obtain ⟨a, haT, hamin⟩ : ∃ a ∈ T, ∀ b ∈ T, a ≤ b :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun b hb => Finset.min'_le T b hb⟩
    have hmin : ∀ b ∈ T.erase a, a ≤ b := fun b hb => hamin b (Finset.mem_of_mem_erase hb)
    have hcard : (T.erase a).card = n := by
      rw [Finset.card_erase_of_mem haT, hT]
      rfl
    have hxa : x ≠ a := fun h => hx (h ▸ haT)
    have hya : y ≠ a := fun h => hy (h ▸ haT)
    have hsplit : ∀ u, u ≠ a → insert u T = insert a (insert u (T.erase a)) := by
      intro u hu
      ext b
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hb : b = a
      · simp [hb, haT]
      · simp [hb]
    have hlow : ∀ u, u ≠ a → u ∉ T → a < u → ∀ b ∈ insert u (T.erase a), a ≤ b := by
      intro u _ _ hau b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact le_of_lt hau
      · exact hmin b hb'
    have hnot : ∀ u, u ≠ a → a ∉ insert u (T.erase a) := by
      intro u hu h
      rcases Finset.mem_insert.mp h with h | h
      · exact hu h.symm
      · simp at h
    have hbelow : ∀ u, u ∉ T → u < a → ∀ b ∈ T, u ≤ b :=
      fun u _ hua b hb => le_of_lt (lt_of_lt_of_le hua (hamin b hb))
    rcases lt_or_gt_of_ne hxa with hxa' | hxa'
    · rw [Finset.sort_insert (r := (· ≤ ·)) (hbelow x hx hxa') hx]
      rcases lt_or_gt_of_ne hya with hya' | hya'
      · rw [Finset.sort_insert (r := (· ≤ ·)) (hbelow y hy hya') hy]
        exact List.Lex.rel hxy
      · rw [hsplit y hya, Finset.sort_insert (r := (· ≤ ·)) (hlow y hya hy hya') (hnot y hya)]
        exact List.Lex.rel hxa'
    · have hya' : a < y := lt_trans hxa' hxy
      rw [hsplit x hxa, Finset.sort_insert (r := (· ≤ ·)) (hlow x hxa hx hxa') (hnot x hxa),
        hsplit y hya, Finset.sort_insert (r := (· ≤ ·)) (hlow y hya hy hya') (hnot y hya)]
      refine List.Lex.cons (ih (T.erase a) hcard x y ?_ ?_ hxy)
      · intro h; exact hx (Finset.mem_of_mem_erase h)
      · intro h; exact hy (Finset.mem_of_mem_erase h)

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- LEX on clusters: exchanging a label `k` for a label `l` with `ρ l < ρ k` gives an earlier set (`ρ` injective on the
labels involved). -/
theorem lexLt_exchange (ρ : (B →₀ ℝ) × ℕ → ℕ) (S : Finset ((B →₀ ℝ) × ℕ)) (l k : (B →₀ ℝ) × ℕ)
    (hl : l ∉ S) (hk : k ∉ S) (hinj : Set.InjOn ρ ↑(insert l (insert k S))) (hlt : ρ l < ρ k) :
    lexLt ρ (insert l S) (insert k S) := by
  unfold lexLt
  rw [Finset.image_insert, Finset.image_insert]
  have hnot : ∀ u, u ∈ insert l (insert k S) → u ∉ S → ρ u ∉ S.image ρ := by
    intro u hu huS h
    obtain ⟨s, hs, hsu⟩ := Finset.mem_image.mp h
    have hsI : s ∈ insert l (insert k S) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)
    have := hinj hsI hu hsu
    exact huS (this ▸ hs)
  exact lex_insert_lt _ _ rfl _ _ (hnot l (Finset.mem_insert_self l _) hl)
    (hnot k (Finset.mem_insert_of_mem (Finset.mem_insert_self k S)) hk) hlt

open Classical in
/-- A cluster is a set of labels. -/
theorem cl_sub_labels [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) : C ⊆ labelsM cs m := by
  have h := hC.1
  unfold gammaP at h
  rw [Finset.mem_filter, Finset.mem_powerset] at h
  exact h.1

open Classical in
/-- If `D(C) ⊆ f`, then `C` is minimal over `f` (no exchange of a label of `C \ f` for a smaller one gives a cluster). -/
theorem minimal_of_D [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ) (C f : Finset ((B →₀ ℝ) × ℕ)) (hC : IsCl χ m C)
    (hD : Dset χ m ρ C ⊆ f) : MinOver χ m ρ C f := by
  intro k hk hkf l hl hlt hcl
  apply hkf
  apply hD
  have hlS : l ∉ C.erase k := by
    intro h
    have hc := hcl.2
    rw [Finset.insert_eq_of_mem h, Finset.card_erase_of_mem hk] at hc
    have hpos : 0 < C.card := Finset.card_pos.mpr ⟨k, hk⟩
    rw [hC.2] at hpos hc
    omega
  have hkS : k ∉ C.erase k := by simp
  have hCL := cl_sub_labels χ m hC
  have hinj : Set.InjOn ρ ↑(insert l (insert k (C.erase k))) := by
    refine hρ.1.mono (Finset.coe_subset.mpr ?_)
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hl
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hCL hk
    · exact hCL (Finset.mem_of_mem_erase hu)
  have hlex := lexLt_exchange ρ (C.erase k) l k hlS hkS hinj hlt
  rw [Finset.insert_erase hk] at hlex
  unfold Dset
  rw [Finset.mem_filter]
  exact ⟨hk, insert l (C.erase k), hcl, Finset.subset_insert _ _, hlex⟩

open Classical in
/-- The first cluster over `f` is minimal over `f`: `D(C) ⊆ f`. -/
theorem D_of_first [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (C f : Finset ((B →₀ ℝ) × ℕ)) (hf : f ⊆ C) (hF : IsFirst χ m ρ C f) :
    Dset χ m ρ C ⊆ f := by
  intro k hkD
  by_contra hkf
  unfold Dset at hkD
  obtain ⟨hk, C', hC', hsub, hlex⟩ := Finset.mem_filter.mp hkD
  have hfC' : f ⊆ C' := fun a ha => hsub (Finset.mem_erase.mpr ⟨fun h => hkf (h ▸ ha), hf ha⟩)
  have hne : C' ≠ C := by
    rintro rfl
    exact lex_asymm_nat hlex hlex
  exact lex_asymm_nat hlex (hF.2.2 C' hC' hfC' hne)

open Classical in
theorem Dset_sub' [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) : Dset χ m ρ C ⊆ C := by
  intro x hx
  unfold Dset at hx
  exact (Finset.mem_filter.mp hx).1

end Proof

theorem unitProof_COR46R (h45 : LEM45) : COR46 := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ C hC
  refine ⟨fun f hf => ⟨?_, ?_⟩, ?_⟩
  · exact D_of_first χ m ρ C f hf
  · intro hD
    exact (h45 B W M cs hirr χ m hm ρ hρ C f hC hf (minimal_of_D χ m ρ hρ C f hC hD)).1
  · exact (h45 B W M cs hirr χ m hm ρ hρ C (Dset χ m ρ C) hC
      (Dset_sub' χ m ρ C)
      (minimal_of_D χ m ρ hρ C (Dset χ m ρ C) hC (subset_refl _))).2

end P1F3R
