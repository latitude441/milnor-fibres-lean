/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Three Bruhat inequalities for the kept words

HAND PROOF. `ρ_k` is the product of the letters of level `k`, `h` is `χ.order`, and `τ_j ⋯ τ_(k-1)` is the product of the letters of the levels `j, …,
k - 1` whose root is not in a given set. The input is that `h` consecutive blocks form a reduced word of `w₀` (`SteinbergWord`), so each run of at
most `h` blocks is reduced.
(1) `kept_le_tp_rho`: if the root at `(j, t)` is in the set, then `τ_j ⋯ τ_(k-1) ≤ t ρ_j ⋯ ρ_(k-1)`. The letters of one block commute, so `ρ_j`
without `t` has the product `t ρ_j` (`wordProd_erase_block`), the word stays reduced, and the kept word is a subword of it.
(2) `rho_le_kept_facet`: if the kept word of all levels `0, …, h + 1` is a reduced word of `w₀`, then `ρ_(j+2) ⋯ ρ_(k-1) ≤ τ_j ⋯ τ_(k-1)`. Let `ψ` be
the conjugation by `w₀` on letters. The word `ρ_k ⋯ ρ_(h+1)` followed by `ψ(ρ_0 ⋯ ρ_(j-1))` is reduced and has the product `(ρ_(j+2) ⋯ ρ_(k-1))⁻¹ w₀`
(`hx_block_witness`; the blocks have period two and `w₀` shifts the levels). The kept letters of the same levels are a subword, with the product `(τ_j
⋯ τ_(k-1))⁻¹ w₀` (`hx_kept_witness_prod`). The order is kept by inversion and reversed by `w₀`, so the inequality turns round (`hx_bruhat_flip`).
(3) `rho_tq_le_kept`: if also the root at `(k, q)` is in the set, the left side can be multiplied by `q`: in the argument of (2) the letter `q` is
deleted from the block `ρ_k`, as in (1).

FIDELITY. This is a support file. It states no printed result of the paper. The inequalities have `SteinbergWord`, and (2) and (3) also the facts
`BruhatInv` and `BruhatW0` on inversion and on `w₀`, as explicit hypotheses.
-/

namespace HXT122

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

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

/-- (`τ_i ⋯ τ_(j-1)`; `u_D` for the window `[i, j)`). -/
noncomputable def keptProd [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : W :=
  cs.wordProd (keptWord cs χ C i j)

/-- the letters of the `m` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+m-1)`. -/
noncomputable def blockWord [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m : ℕ) : List B :=
  ((List.range' i m).map (blockLetters χ)).flatten

/-- (`M = ρ_i ⋯ ρ_(j-1)`; natural subtraction as in `keptWord`). -/
noncomputable def rhoProd [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i j : ℕ) : W :=
  cs.wordProd (blockWord χ i (j - i))

end Pos

section Bruhat

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def bruhatLE (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ ws ws' : List B, cs.IsReduced ws ∧ cs.wordProd ws = y ∧ ws'.Sublist ws ∧ cs.wordProd ws' = x

end Bruhat

section NamedInputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def BruhatInv (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y → bruhatLE cs x⁻¹ y⁻¹

def BruhatW0 [Finite W] (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y ↔ bruhatLE cs (F16.longest cs Set.univ * y) (F16.longest cs Set.univ * x)

def SteinbergWord [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ i : ℕ, cs.IsReduced (blockWord χ i χ.order) ∧ cs.wordProd (blockWord χ i χ.order) = F16.longest cs Set.univ

end NamedInputs

section N1Props

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def DeltaFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Finset (B →₀ ℝ)) :
    Prop :=
  cs.IsReduced (keptWord cs χ D 0 (χ.order + 2)) ∧
    cs.wordProd (keptWord cs χ D 0 (χ.order + 2)) = F16.longest cs Set.univ

def KeptLeTpRho [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → ∀ (C : Finset (B →₀ ℝ)) (j k : ℕ) (tp : B), j < k → k ≤ j + χ.order →
    χ.colour tp = decide (j % 2 = 1) → posRoot cs χ j tp ∈ C →
      bruhatLE cs (keptProd cs χ C j k) (cs.simple tp * rhoProd cs χ j k)

def RhoLeKeptFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → BruhatInv cs → BruhatW0 cs → ∀ D : Finset (B →₀ ℝ), DeltaFacet cs χ D →
    ∀ j k : ℕ, j + 2 ≤ k → k ≤ j + χ.order → k ≤ χ.order + 2 →
      bruhatLE cs (rhoProd cs χ (j + 2) k) (keptProd cs χ D j k)

def RhoTqLeKept [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → BruhatInv cs → BruhatW0 cs → ∀ D : Finset (B →₀ ℝ), DeltaFacet cs χ D →
    ∀ (j k : ℕ) (tq : B), j + 2 ≤ k → k ≤ j + χ.order → k ≤ χ.order + 1 → χ.colour tq = decide (k % 2 = 1) →
      posRoot cs χ k tq ∈ D → bruhatLE cs (rhoProd cs χ (j + 2) k * cs.simple tq) (keptProd cs χ D j k)

end N1Props

section Bounds

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (stepping stone) THE KEPT WORD SPLITS AT A LEVEL.  Hand proof: `List.range' i (k - i) =
List.range' i (j - i) ++ List.range' j (k - j)` (`List.range'_append`, with `i + (j - i) = j` and
`(j - i) + (k - j) = k - i`, `omega`), then `List.map_append` and `List.flatten_append`. -/
theorem keptWord_append [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    keptWord cs χ C i k = keptWord cs χ C i j ++ keptWord cs χ C j k := by
  have hsum : i + (j - i) = j := Nat.add_sub_of_le hij
  have htot : (j - i) + (k - j) = k - i := by omega
  simp only [keptWord]
  rw [← htot, ← List.range'_append_1, hsum, List.map_append, List.flatten_append]

/-- Helper: a simple reflection commutes with the product of a word whose letters have its colour. -/
private theorem hx_commute_simple_wordProd {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) :
    ∀ l : List B, (∀ x ∈ l, χ.colour x = χ.colour t) → Commute (cs.simple t) (cs.wordProd l)
  | [], _ => by
      rw [cs.wordProd_nil]
      exact Commute.one_right _
  | a :: l, h => by
      rw [cs.wordProd_cons]
      exact Commute.mul_right (χ.comm t a (h a List.mem_cons_self).symm)
        (hx_commute_simple_wordProd χ t l (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- Helper: the first block of a nonempty run of blocks. -/
private theorem hx_blockWord_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i n : ℕ) :
    blockWord χ i (n + 1) = blockLetters χ i ++ blockWord χ (i + 1) n := by
  unfold blockWord
  rw [List.range'_succ, List.map_cons, List.flatten_cons]

/-- Helper: a run of `m + n` blocks splits after `m` blocks. -/
private theorem hx_blockWord_add [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m n : ℕ) :
    blockWord χ i (m + n) = blockWord χ i m ++ blockWord χ (i + m) n := by
  unfold blockWord
  rw [← List.range'_append_1, List.map_append, List.flatten_append]

/-- Helper: the letters of a block depend only on the parity of its level. -/
private theorem hx_blockLetters_add_two [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : ℕ) :
    blockLetters χ (i + 2) = blockLetters χ i := by
  unfold blockLetters
  rw [Nat.add_mod_right]

/-- Helper: shifting a run of blocks by two levels does not change it. -/
private theorem hx_blockWord_add_two [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    ∀ n i : ℕ, blockWord χ (i + 2) n = blockWord χ i n
  | 0, i => by simp [blockWord]
  | n + 1, i => by
      rw [hx_blockWord_succ, hx_blockWord_succ, hx_blockLetters_add_two,
        show i + 2 + 1 = i + 1 + 2 by omega, hx_blockWord_add_two χ n (i + 1)]

/-- Helper: level by level, the kept letters form a sublist of the block letters. -/
private theorem hx_kept_sublist_block [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) : ∀ n s : ℕ,
    (((List.range' s n).map (keptLetters cs χ C)).flatten).Sublist
      (((List.range' s n).map (blockLetters χ)).flatten)
  | 0, s => by simp
  | n + 1, s => by
      rw [List.range'_succ, List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons]
      refine List.Sublist.append ?_ (hx_kept_sublist_block cs χ C n (s + 1))
      rw [keptLetters]
      exact List.filter_sublist

/-- Helper: the kept letters of the levels `0 .. j-1` form a sublist of `ρ_0 ⋯ ρ_(j-1)`. -/
private theorem hx_kept_sublist_zero [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (j : ℕ) : (keptWord cs χ C 0 j).Sublist (blockWord χ 0 j) := by
  have h := hx_kept_sublist_block cs χ C j 0
  unfold keptWord
  rw [Nat.sub_zero]
  exact h

/-- Helper: if the position `(k, t)` is in `C`, the kept letters of level `k` drop `t`. -/
private theorem hx_kept_sublist_erase [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (k : ℕ) {t : B} (hpos : posRoot cs χ k t ∈ C) :
    (keptLetters cs χ C k).Sublist ((blockLetters χ k).erase t) := by
  have hnin : t ∉ keptLetters cs χ C k := by
    intro hin
    rw [keptLetters, List.mem_filter] at hin
    have key : ∀ (p : Prop) (inst : Decidable p), @decide p inst = true → p :=
      fun p inst h => @of_decide_eq_true p inst h
    exact key _ _ hin.2 hpos
  have hsub : (keptLetters cs χ C k).Sublist (blockLetters χ k) := by
    rw [keptLetters]
    exact List.filter_sublist
  have h := hsub.erase t
  rw [List.erase_of_not_mem hnin] at h
  exact h

/-- (stepping stone) DELETING ONE LETTER OF A BLOCK.  For `t` of the colour of level `k`:
`π((blockLetters χ k).erase t) = s_t π(blockLetters χ k)`.  Hand proof: `t ∈ blockLetters χ k`
(`Finset.mem_toList`, `Finset.mem_filter`); write `blockLetters χ k = l₁ ++ t :: l₂` (`List.append_of_mem`); as the
list is `Nodup` (`Finset.nodup_toList`), `t ∉ l₁` and the erase is `l₁ ++ l₂` (`List.erase_append_right`,
`List.erase_cons_head`).  Every letter of `l₁` has the colour of `t`, so `s_t` commutes with `π l₁` (the field
`Bicolouring.comm`, `Commute.list_prod_right` or an induction on `l₁`); then
`s_t π(l₁ ++ t :: l₂) = π l₁ · s_t s_t · π l₂ = π(l₁ ++ l₂)` (`cs.wordProd_append`, `cs.wordProd_cons`,
`cs.simple_mul_simple_self`). -/
theorem wordProd_erase_block [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ)
    {t : B} (ht : χ.colour t = decide (k % 2 = 1)) :
    cs.wordProd ((blockLetters χ k).erase t) = cs.simple t * cs.wordProd (blockLetters χ k) := by
  have htmem : t ∈ blockLetters χ k := by
    rw [blockLetters, Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ t, ht⟩
  have hnodup : (blockLetters χ k).Nodup := by
    rw [blockLetters]
    exact Finset.nodup_toList _
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem htmem
  have hnd : (l₁ ++ t :: l₂).Nodup := by
    rw [← hsplit]
    exact hnodup
  have ht1 : t ∉ l₁ := fun ht1 =>
    (List.nodup_append.mp hnd).2.2 t ht1 t List.mem_cons_self rfl
  have herase : (blockLetters χ k).erase t = l₁ ++ l₂ := by
    rw [hsplit, List.erase_append_right (t :: l₂) ht1, List.erase_cons_head]
  have hcol : ∀ x ∈ l₁, χ.colour x = χ.colour t := by
    intro x hx
    have hxk : x ∈ blockLetters χ k := by
      rw [hsplit]
      exact List.mem_append_left _ hx
    rw [blockLetters, Finset.mem_toList, Finset.mem_filter] at hxk
    rw [hxk.2, ht]
  have hcomm : Commute (cs.simple t) (cs.wordProd l₁) := hx_commute_simple_wordProd χ t l₁ hcol
  rw [herase, hsplit, cs.wordProd_append, cs.wordProd_append, cs.wordProd_cons, ← mul_assoc,
    hcomm.eq, mul_assoc, ← mul_assoc (cs.simple t) (cs.simple t), cs.simple_mul_simple_self, one_mul]

/-- Helper: deleting a letter `t` of the first block of a reduced word `ρ_k ++ R` (t of the colour of `k`)
leaves a reduced word with product `s_t π(ρ_k ++ R)`. -/
private theorem hx_erase_witness [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : ℕ) {t : B} (ht : χ.colour t = decide (k % 2 = 1)) (R : List B)
    (hred : cs.IsReduced (blockLetters χ k ++ R)) :
    cs.IsReduced ((blockLetters χ k).erase t ++ R) ∧
      cs.wordProd ((blockLetters χ k).erase t ++ R) = cs.simple t * cs.wordProd (blockLetters χ k ++ R) := by
  have hmem : t ∈ blockLetters χ k := by
    rw [blockLetters, Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ t, ht⟩
  have hprod : cs.wordProd ((blockLetters χ k).erase t ++ R) =
      cs.simple t * cs.wordProd (blockLetters χ k ++ R) := by
    rw [cs.wordProd_append, cs.wordProd_append, wordProd_erase_block cs χ k ht, mul_assoc]
  refine ⟨?_, hprod⟩
  have hlen : ((blockLetters χ k).erase t ++ R).length + 1 = (blockLetters χ k ++ R).length := by
    have hpos := List.length_pos_of_mem hmem
    rw [List.length_append, List.length_append, List.length_erase_of_mem hmem]
    omega
  have h1 := cs.length_wordProd_le ((blockLetters χ k).erase t ++ R)
  have h2 := cs.length_simple_mul (cs.wordProd ((blockLetters χ k).erase t ++ R)) t
  have h3 : cs.simple t * cs.wordProd ((blockLetters χ k).erase t ++ R) =
      cs.wordProd (blockLetters χ k ++ R) := by
    rw [hprod, cs.simple_mul_simple_cancel_left]
  rw [h3] at h2
  have h4 : cs.length (cs.wordProd (blockLetters χ k ++ R)) = (blockLetters χ k ++ R).length := hred
  unfold CoxeterSystem.IsReduced
  omega

theorem kept_le_tp_rho [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    KeptLeTpRho cs χ := by
  classical
  intro hN3 C j k tp hjk hkh hcol hpos
  have hsplit : blockWord χ j (k - j) = blockLetters χ j ++ blockWord χ (j + 1) (k - (j + 1)) := by
    rw [show k - j = k - (j + 1) + 1 by omega, hx_blockWord_succ]
  have hredBW : cs.IsReduced (blockWord χ j (k - j)) := by
    have happ := hx_blockWord_add χ j (k - j) (χ.order - (k - j))
    rw [show k - j + (χ.order - (k - j)) = χ.order by omega] at happ
    have h := (hN3 j).1.take (blockWord χ j (k - j)).length
    rw [happ, List.take_left] at h
    exact h
  rw [hsplit] at hredBW
  obtain ⟨hred, hprod⟩ := hx_erase_witness cs χ j hcol _ hredBW
  have hkw : keptWord cs χ C j k = keptLetters cs χ C j ++ keptWord cs χ C (j + 1) k := by
    unfold keptWord
    rw [show k - j = k - (j + 1) + 1 by omega, List.range'_succ, List.map_cons, List.flatten_cons]
  refine ⟨_, keptWord cs χ C j k, hred, ?_, ?_, rfl⟩
  · rw [hprod, ← hsplit]
    rfl
  · rw [hkw]
    exact List.Sublist.append (hx_kept_sublist_erase cs χ C j hpos)
      (hx_kept_sublist_block cs χ C (k - (j + 1)) (j + 1))

private theorem hx_w0_mul_self [Finite W] (cs : CoxeterSystem M W) :
    F16.longest cs Set.univ * F16.longest cs Set.univ = 1 :=
  F9.Glue.longest_mul_self cs

private theorem hx_w0_inv [Finite W] (cs : CoxeterSystem M W) :
    (F16.longest cs Set.univ)⁻¹ = F16.longest cs Set.univ :=
  F9.Glue.longest_inv cs

/-- Helper: `w₀ (w₀ x) = x`. -/
private theorem hx_w0_mul_w0_mul [Finite W] (cs : CoxeterSystem M W) (x : W) :
    F16.longest cs Set.univ * (F16.longest cs Set.univ * x) = x := by
  rw [← mul_assoc, hx_w0_mul_self cs, one_mul]

private theorem hx_w0_conj_simple [Finite W] (cs : CoxeterSystem M W) (i : B) :
    F16.longest cs Set.univ * cs.simple i * F16.longest cs Set.univ =
      cs.simple (F16.opp cs Set.univ i) :=
  (F9.Glue.opp_univ_spec cs).2.1 i

/-- Helper: the letterwise opposition `ψ` conjugates a word's product by `w₀`. -/
private theorem hx_wordProd_map_opp [Finite W] (cs : CoxeterSystem M W) :
    ∀ l : List B, cs.wordProd (l.map (F16.opp cs Set.univ)) =
      F16.longest cs Set.univ * cs.wordProd l * F16.longest cs Set.univ
  | [] => by
      rw [List.map_nil, cs.wordProd_nil, mul_one, hx_w0_mul_self cs]
  | a :: l => by
      rw [List.map_cons, cs.wordProd_cons, cs.wordProd_cons, hx_wordProd_map_opp cs l,
        ← hx_w0_conj_simple cs a]
      simp only [mul_assoc, hx_w0_mul_w0_mul cs]

/-- Helper (group algebra): from `a u b = w` and `w w = 1`, `b (w a w) = u⁻¹ w`. -/
private theorem hx_conj_identity {G : Type*} [Group G] (a u b w : G) (hw : w * w = 1)
    (h : a * u * b = w) : b * (w * a * w) = u⁻¹ * w := by
  have hw' : ∀ x : G, w * (w * x) = x := fun x => by rw [← mul_assoc, hw, one_mul]
  have hub : u * b = a⁻¹ * w := by rw [← h, mul_assoc, inv_mul_cancel_left]
  have hb : b = u⁻¹ * (a⁻¹ * w) := by rw [← hub, inv_mul_cancel_left]
  rw [hb]
  simp only [mul_assoc, hw', inv_mul_cancel_left]

/-- Helper: by N3 at `0` and `j`, `w₀ (ρ_0 ⋯ ρ_(j-1)) w₀ = ρ_(h+2) ⋯ ρ_(h+1+j)`, and the two words have the same
length. -/
private theorem hx_block_conj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hN3 : SteinbergWord cs χ) (j : ℕ) :
    F16.longest cs Set.univ * cs.wordProd (blockWord χ 0 j) * F16.longest cs Set.univ =
        cs.wordProd (blockWord χ (χ.order + 2) j) ∧
      (blockWord χ 0 j).length = (blockWord χ (χ.order + 2) j).length := by
  have hsame : blockWord χ 0 j ++ blockWord χ j χ.order =
      blockWord χ 0 χ.order ++ blockWord χ χ.order j := by
    have e1 := hx_blockWord_add χ 0 j χ.order
    have e2 := hx_blockWord_add χ 0 χ.order j
    rw [Nat.zero_add] at e1
    rw [Nat.zero_add] at e2
    rw [← e1, ← e2, Nat.add_comm]
  have hP := congrArg cs.wordProd hsame
  have hL := congrArg List.length hsame
  rw [cs.wordProd_append, cs.wordProd_append, (hN3 j).2, (hN3 0).2] at hP
  rw [List.length_append, List.length_append] at hL
  have r_j : cs.length (cs.wordProd (blockWord χ j χ.order)) = (blockWord χ j χ.order).length :=
    (hN3 j).1
  have r_0 : cs.length (cs.wordProd (blockWord χ 0 χ.order)) = (blockWord χ 0 χ.order).length :=
    (hN3 0).1
  rw [(hN3 j).2] at r_j
  rw [(hN3 0).2] at r_0
  have h2 : blockWord χ (χ.order + 2) j = blockWord χ χ.order j := hx_blockWord_add_two χ j χ.order
  refine ⟨?_, ?_⟩
  · rw [h2, mul_assoc, hP, ← mul_assoc, hx_w0_mul_self cs, one_mul]
  · rw [h2]
    omega

/-- Helper (the witness word of B4): `ρ_k ⋯ ρ_(h+1) ++ ψ(ρ_0 ⋯ ρ_(j-1))` is reduced with product `L⁻¹ w₀`. -/
private theorem hx_block_witness [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hN3 : SteinbergWord cs χ) (j k : ℕ) (hjk : j + 2 ≤ k) (hk2 : k ≤ χ.order + 2) :
    cs.IsReduced (blockWord χ k (χ.order + 2 - k) ++ (blockWord χ 0 j).map (F16.opp cs Set.univ)) ∧
      cs.wordProd (blockWord χ k (χ.order + 2 - k) ++ (blockWord χ 0 j).map (F16.opp cs Set.univ)) =
        (rhoProd cs χ (j + 2) k)⁻¹ * F16.longest cs Set.univ := by
  obtain ⟨hconj, hlen⟩ := hx_block_conj cs χ hN3 j
  have hv : blockWord χ k (χ.order + 2 - k + j) =
      blockWord χ k (χ.order + 2 - k) ++ blockWord χ (χ.order + 2) j := by
    rw [hx_blockWord_add χ k (χ.order + 2 - k) j, show k + (χ.order + 2 - k) = χ.order + 2 by omega]
  have hsplit : blockWord χ (j + 2) χ.order =
      blockWord χ (j + 2) (k - (j + 2)) ++ blockWord χ k (χ.order + 2 - k + j) := by
    have h := hx_blockWord_add χ (j + 2) (k - (j + 2)) (χ.order + 2 - k + j)
    rw [show k - (j + 2) + (χ.order + 2 - k + j) = χ.order by omega,
      show j + 2 + (k - (j + 2)) = k by omega] at h
    exact h
  have hred_v : cs.IsReduced (blockWord χ k (χ.order + 2 - k + j)) := by
    have h := (hN3 (j + 2)).1.drop (blockWord χ (j + 2) (k - (j + 2))).length
    rw [hsplit, List.drop_left] at h
    exact h
  have hprod_v : cs.wordProd (blockWord χ k (χ.order + 2 - k + j)) =
      (rhoProd cs χ (j + 2) k)⁻¹ * F16.longest cs Set.univ := by
    have h := (hN3 (j + 2)).2
    rw [hsplit, cs.wordProd_append] at h
    unfold rhoProd
    exact eq_inv_mul_of_mul_eq h
  have hprod_ws : cs.wordProd (blockWord χ k (χ.order + 2 - k) ++
      (blockWord χ 0 j).map (F16.opp cs Set.univ)) =
        cs.wordProd (blockWord χ k (χ.order + 2 - k + j)) := by
    rw [cs.wordProd_append, hx_wordProd_map_opp cs, hconj, hv, cs.wordProd_append]
  have hlen_ws : (blockWord χ k (χ.order + 2 - k) ++
      (blockWord χ 0 j).map (F16.opp cs Set.univ)).length =
        (blockWord χ k (χ.order + 2 - k + j)).length := by
    rw [List.length_append, List.length_map, hlen, hv, List.length_append]
  refine ⟨?_, hprod_ws.trans hprod_v⟩
  unfold CoxeterSystem.IsReduced
  rw [hprod_ws, hlen_ws]
  exact hred_v

/-- Helper (the kept word of B4): on a facet `D`, `π(kept[k, h+2) ++ ψ(kept[0, j))) = u⁻¹ w₀`. -/
private theorem hx_kept_witness_prod [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (D : Finset (B →₀ ℝ)) (hD : DeltaFacet cs χ D) (j k : ℕ) (hjk : j ≤ k) (hk2 : k ≤ χ.order + 2) :
    cs.wordProd (keptWord cs χ D k (χ.order + 2) ++ (keptWord cs χ D 0 j).map (F16.opp cs Set.univ)) =
      (keptProd cs χ D j k)⁻¹ * F16.longest cs Set.univ := by
  obtain ⟨_, hw⟩ := hD
  rw [keptWord_append cs χ D (Nat.zero_le j) (le_trans hjk hk2), keptWord_append cs χ D hjk hk2,
    cs.wordProd_append, cs.wordProd_append] at hw
  rw [cs.wordProd_append, hx_wordProd_map_opp cs]
  unfold keptProd
  exact hx_conj_identity _ _ _ _ (hx_w0_mul_self cs) (by rw [mul_assoc]; exact hw)

/-- Helper (N2b, then N2c): `x⁻¹ w₀ ≤ y⁻¹ w₀` gives `y ≤ x`. -/
private theorem hx_bruhat_flip [Finite W] (cs : CoxeterSystem M W) (hInv : BruhatInv cs)
    (hW0 : BruhatW0 cs) (x y : W)
    (h : bruhatLE cs (x⁻¹ * F16.longest cs Set.univ) (y⁻¹ * F16.longest cs Set.univ)) :
    bruhatLE cs y x := by
  have h1 := hInv _ _ h
  simp only [mul_inv_rev, inv_inv, hx_w0_inv cs] at h1
  exact (hW0 y x).2 h1

theorem rho_le_kept_facet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    RhoLeKeptFacet cs χ := by
  intro hN3 hInv hW0 D hD j k hjk _hkh hk2
  obtain ⟨hred, hprod⟩ := hx_block_witness cs χ hN3 j k hjk hk2
  have hsub : (keptWord cs χ D k (χ.order + 2) ++
      (keptWord cs χ D 0 j).map (F16.opp cs Set.univ)).Sublist
        (blockWord χ k (χ.order + 2 - k) ++ (blockWord χ 0 j).map (F16.opp cs Set.univ)) :=
    List.Sublist.append (hx_kept_sublist_block cs χ D (χ.order + 2 - k) k)
      ((hx_kept_sublist_zero cs χ D j).map _)
  apply hx_bruhat_flip cs hInv hW0
  exact ⟨_, _, hred, hprod, hsub, hx_kept_witness_prod cs χ D hD j k (by omega) hk2⟩

theorem rho_tq_le_kept [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    RhoTqLeKept cs χ := by
  classical
  intro hN3 hInv hW0 D hD j k tq hjk _hkh hk1 hcol hpos
  obtain ⟨hred, hprod⟩ := hx_block_witness cs χ hN3 j k hjk (by omega)
  have hbw : blockWord χ k (χ.order + 2 - k) =
      blockLetters χ k ++ blockWord χ (k + 1) (χ.order + 1 - k) := by
    rw [show χ.order + 2 - k = χ.order + 1 - k + 1 by omega, hx_blockWord_succ]
  rw [hbw, List.append_assoc] at hred hprod
  obtain ⟨hred2, hprod2⟩ := hx_erase_witness cs χ k hcol _ hred
  have hkw : keptWord cs χ D k (χ.order + 2) =
      keptLetters cs χ D k ++ keptWord cs χ D (k + 1) (χ.order + 2) := by
    unfold keptWord
    rw [show χ.order + 2 - k = χ.order + 2 - (k + 1) + 1 by omega, List.range'_succ, List.map_cons,
      List.flatten_cons]
  have hrest : (keptWord cs χ D (k + 1) (χ.order + 2)).Sublist
      (blockWord χ (k + 1) (χ.order + 1 - k)) := by
    have h := hx_kept_sublist_block cs χ D (χ.order + 1 - k) (k + 1)
    unfold keptWord
    rw [show χ.order + 2 - (k + 1) = χ.order + 1 - k by omega]
    exact h
  have hsub : (keptWord cs χ D k (χ.order + 2) ++
      (keptWord cs χ D 0 j).map (F16.opp cs Set.univ)).Sublist
        ((blockLetters χ k).erase tq ++
          (blockWord χ (k + 1) (χ.order + 1 - k) ++ (blockWord χ 0 j).map (F16.opp cs Set.univ))) := by
    rw [hkw, List.append_assoc]
    exact List.Sublist.append (hx_kept_sublist_erase cs χ D k hpos)
      (List.Sublist.append hrest ((hx_kept_sublist_zero cs χ D j).map _))
  apply hx_bruhat_flip cs hInv hW0
  refine ⟨_, _, hred2, ?_, hsub, hx_kept_witness_prod cs χ D hD j k (by omega) (by omega)⟩
  rw [hprod2, hprod, mul_inv_rev, cs.inv_simple, mul_assoc]

end Bounds

end HXT122
