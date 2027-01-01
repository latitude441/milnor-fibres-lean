/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step48.RootApi
public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Step72.Lev

@[expose] public section

/-!
# The labels and their products in the form of words

HAND PROOF. Notation: `ρ_k` is the product `t_w` of the first colour class for even `k` and the
product `t_b` of the second for odd `k`; `c = t_b t_w`; `g_0 = t_w` and `g_(k+1) = g_k ρ_k`. A
position is a pair `(k, t)` where `t` has the colour of `ρ_k`; its root is `g_k α_t`. For a set `C`
of roots, the kept letters of `ρ_k` are the `t` whose root is not in `C`, and `K(i, j)` is the
product of the kept letters of the levels `i, …, j - 1`.

(1) `g_(k+2) = c g_k`, as `t_w t_w = 1`. `lev_iff_posRoot`: the roots of level `p` are the roots of
the positions `(p, t)`. The levels `0` and `1` are the negative simple roots of the first colour and
the simple roots of the second. The rotation takes level `k` to level `k + 2`, and on the levels
below the last two it is the action of `c`.

(2) `xv_posRoot`: the vector of the root of `(p, t)` is `½ g_p ω_t`. Of the two blocks in `c g_p =
g_p ρ_p ρ_(p+1)`, the second fixes `ω_t` and the first sends it to `ω_t - 2 α_t`; so `½ g_p ω_t`
minus its image under `c` is `g_p α_t`.

(3) `levProd_cancel`: the product of the reflections in the roots of `C` of level `k` is `g_k
(deleted letters of ρ_k) g_k⁻¹`. The letters of a block commute, so its inverse times `g_(k+1)` is
`g_k` times the kept letters. By induction on the levels, `U_C(m)⁻¹ g_(m+1) = g_0 K(0, m + 1)` for
`m ≤ h + 1` (`chainU_inv_mul_gLev`).

(4) `labelY_posRoot`: the label of the root of `(p, t)` is `½ g_0 K(0, min(p + 2, h + 2)) ω_t`, from
(2) and (3); for `p = h + 1` the last block fixes `ω_t`.

(5) `form_labelY_posRoot`: for `q ≤ p` the product of two labels is `¼ Q(ω_f, K(q + 2, min(p + 2, h
+ 2)) ω_e)`, as the common first factor is an isometry. `form_xv_posRoot` and `form_xv_posRoot_root`
are the same computation for the vectors `x_a` and for a vector with a root; there the full blocks
`ρ_q ⋯ ρ_(p-1)` occur.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT84

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

section Chain

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def chainU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))).map (F48.levProd χ C)).prod

noncomputable def chainV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  (chainU χ C θ)⁻¹ * (χ.prod true * χ.prod false)

noncomputable def labelY [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (p : ℕ)
    (b : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (chainV χ C (p + 1)) (xv χ b)

end Chain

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

section TypeForm

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma colour_succ (k : ℕ) : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
  have he : (k + 1) % 2 = 1 ↔ ¬k % 2 = 1 := by omega
  simp only [he, decide_not]

lemma colour_two (k : ℕ) : decide ((k + 2) % 2 = 1) = decide (k % 2 = 1) := by
  rw [show (k + 2) % 2 = k % 2 by omega]

lemma gLev_one [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : gLev χ 1 = 1 := by
  simp [gLev, F44.Bridge.prod_mul_self]

lemma gLev_two [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    gLev χ (k + 2) = (χ.prod true * χ.prod false) * gLev χ k := by
  induction k with
  | zero => simp [gLev, mul_assoc, F44.Bridge.prod_mul_self]
  | succ k ih =>
    change gLev χ (k + 2) * χ.prod (decide ((k + 2) % 2 = 1)) =
      (χ.prod true * χ.prod false) * (gLev χ k * χ.prod (decide (k % 2 = 1)))
    rw [ih, colour_two, mul_assoc]

lemma cox_gLev [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    (χ.prod true * χ.prod false) * gLev χ k =
      gLev χ k * (χ.prod (decide (k % 2 = 1)) * χ.prod (decide ((k + 1) % 2 = 1))) := by
  rw [← gLev_two cs χ k]
  change (gLev χ k * _) * _ = _
  exact mul_assoc _ _ _

lemma posRoot_two [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (t : B) :
    posRoot cs χ (k + 2) t = CoxeterSystem.geometricRepresentation cs
      (χ.prod true * χ.prod false) (posRoot cs χ k t) := by
  rw [posRoot, gLev_two, Glue.geometricRepresentation_mul_apply]
  rfl

lemma R_cox_low [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) {a : B →₀ ℝ} {p : ℕ} (hp : p + 2 ≤ χ.order + 1)
    (ha : a ∈ lev χ p) :
    Rphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  apply F44.Vert.rphi_other χ
  · rintro ⟨i, hi, he⟩
    have hm : a ∈ lev χ χ.order := by rw [(F44.top_levels cs χ hL).1]; exact ⟨i, hi, he⟩
    have := F72.Lev.lev_unique cs hM χ ha hm (by omega) (by omega)
    omega
  · rintro ⟨i, hi, he⟩
    have hm : a ∈ lev χ (χ.order + 1) := by rw [(F44.top_levels cs χ hL).2]; exact ⟨i, hi, he⟩
    have := F72.Lev.lev_unique cs hM χ ha hm (by omega) le_rfl
    omega

theorem lev_iff_posRoot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) {p : ℕ} (hp : p ≤ χ.order + 1) (b : B →₀ ℝ) :
    b ∈ lev χ p ↔ ∃ t, χ.colour t = decide (p % 2 = 1) ∧ b = posRoot cs χ p t := by
  classical
  induction p using Nat.strong_induction_on generalizing b with
  | h p ih =>
    by_cases hp0 : p = 0
    · subst p
      have he : ∀ t, χ.colour t = false → posRoot cs χ 0 t = -simpleRoot t := by
        intro t ht
        exact F72.Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ false (Finset.mem_univ t) ht
      rw [F44.Bridge.mem_lev_zero]
      change (∃ t, χ.colour t = false ∧ b = -simpleRoot t) ↔
        ∃ t, χ.colour t = false ∧ b = posRoot cs χ 0 t
      constructor
      · rintro ⟨t, ht, hb⟩; exact ⟨t, ht, hb.trans (he t ht).symm⟩
      · rintro ⟨t, ht, hb⟩; exact ⟨t, ht, hb.trans (he t ht)⟩
    by_cases hp1 : p = 1
    · subst p
      rw [F44.Bridge.mem_lev_one]
      simp [posRoot, gLev_one, Glue.geometricRepresentation_one_apply]
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    rw [← F44.OptApi.l1_image_lev cs χ k]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨t, ht, he⟩ := (ih k (by omega) (by omega) a).mp ha
      refine ⟨t, by simpa only [colour_two] using ht, ?_⟩
      rw [R_cox_low cs hM χ hp ha, he, posRoot_two]
    · rintro ⟨t, ht, rfl⟩
      have ha : posRoot cs χ k t ∈ lev χ k :=
        (ih k (by omega) (by omega) _).mpr ⟨t, by simpa only [colour_two] using ht, rfl⟩
      exact ⟨posRoot cs χ k t, ha, by rw [R_cox_low cs hM χ hp ha, posRoot_two]⟩

theorem xv_posRoot [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (p : ℕ) {t : B} (ht : χ.colour t = decide (p % 2 = 1)) :
    xv χ (posRoot cs χ p t) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (gLev χ p) (ω t) := by
  have hn : χ.colour t ≠ decide ((p + 1) % 2 = 1) := by rw [colour_succ, ht]; cases decide (p % 2 = 1) <;> decide
  have hf : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      (CoxeterSystem.geometricRepresentation cs (gLev χ p) (ω t)) =
      CoxeterSystem.geometricRepresentation cs (gLev χ p) (ω t - (2 : ℝ) • simpleRoot t) := by
    rw [← Glue.geometricRepresentation_mul_apply, cox_gLev,
      Glue.geometricRepresentation_mul_apply cs (gLev χ p),
      Glue.geometricRepresentation_mul_apply cs (χ.prod (decide (p % 2 = 1))),
      F44.Orth.prod_weight_ne cs χ hω hn, F44.Orth.prod_weight_eq cs χ hω ht]
  apply (F48.XApi.xv_eq_iff cs χ _ _).2
  rw [map_smul, hf, ← smul_sub, ← map_sub,
    show ω t - (ω t - (2 : ℝ) • simpleRoot t) = (2 : ℝ) • simpleRoot t by abel,
    map_smul, smul_smul]
  norm_num [posRoot]

lemma word_partition (cs : CoxeterSystem M W) (l : List B) (P : B → Bool)
    (hc : ∀ a ∈ l, ∀ b ∈ l, Commute (cs.simple a) (cs.simple b)) :
    cs.wordProd (l.filter P) * cs.wordProd (l.filter (fun a => !P a)) = cs.wordProd l := by
  have hp : (l.map cs.simple).Pairwise Commute :=
    List.pairwise_map.mpr (List.pairwise_of_forall_mem_list hc)
  simpa only [CoxeterSystem.wordProd, List.map_append, List.prod_append] using
    (((List.filter_append_perm P l).symm.map cs.simple).prod_eq' hp).symm

lemma mem_blockLetters [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (t : B) :
    t ∈ blockLetters χ k ↔ χ.colour t = decide (k % 2 = 1) := by
  simp [blockLetters]

lemma block_comm [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    ∀ a ∈ blockLetters χ k, ∀ b ∈ blockLetters χ k, Commute (cs.simple a) (cs.simple b) := by
  intro a ha b hb
  exact χ.comm a b (((mem_blockLetters cs χ k a).mp ha).trans ((mem_blockLetters cs χ k b).mp hb).symm)

lemma word_block [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    cs.wordProd (blockLetters χ k) = χ.prod (decide (k % 2 = 1)) := by
  classical
  let S : Finset B := Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))
  have hc : (S.toList.toFinset : Set B).Pairwise (Function.onFun Commute cs.simple) := by
    intro a ha b hb _
    have ha' : χ.colour a = decide (k % 2 = 1) := by simpa [S] using ha
    have hb' : χ.colour b = decide (k % 2 = 1) := by simpa [S] using hb
    exact χ.comm a b (ha'.trans hb'.symm)
  have he := Finset.noncommProd_toFinset S.toList cs.simple hc S.nodup_toList
  simpa only [S, Finset.toList_toFinset, blockLetters, CoxeterSystem.wordProd, Bicolouring.prod] using he.symm

lemma words_succ (cs : CoxeterSystem M W) (f : ℕ → List B) (i n : ℕ) :
    cs.wordProd (((List.range' i (n + 1)).map f).flatten) =
      cs.wordProd (((List.range' i n).map f).flatten) * cs.wordProd (f (i + n)) := by
  rw [← List.range'_append (s := i) (m := n) (n := 1)]
  simp [List.map_append, List.flatten_append, CoxeterSystem.wordProd_append]

lemma words_split (cs : CoxeterSystem M W) (f : ℕ → List B) (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
    cs.wordProd (((List.range' i (k - i)).map f).flatten) =
      cs.wordProd (((List.range' i (j - i)).map f).flatten) *
        cs.wordProd (((List.range' j (k - j)).map f).flatten) := by
  rw [show k - i = (j - i) + (k - j) by omega, ← List.range'_append]
  simp only [Nat.one_mul, show i + (j - i) = j by omega,
    List.map_append, List.flatten_append, CoxeterSystem.wordProd_append]

lemma keptProd_succ [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) (hij : i ≤ j) :
    keptProd cs χ C i (j + 1) = keptProd cs χ C i j * cs.wordProd (keptLetters cs χ C j) := by
  unfold keptProd keptWord
  rw [show j + 1 - i = (j - i) + 1 by omega, words_succ, show i + (j - i) = j by omega]

lemma keptProd_split [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
    keptProd cs χ C i k = keptProd cs χ C i j * keptProd cs χ C j k :=
  words_split cs (keptLetters cs χ C) i j k hij hjk

lemma gLev_blocks [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i n : ℕ) :
    gLev χ (i + n) = gLev χ i * cs.wordProd (blockWord χ i n) := by
  induction n with
  | zero => simp [blockWord, CoxeterSystem.wordProd]
  | succ n ih =>
    change gLev χ (i + n) * χ.prod (decide ((i + n) % 2 = 1)) = _
    rw [ih]
    unfold blockWord
    rw [words_succ, word_block, mul_assoc]

lemma gLev_rho [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {p q : ℕ} (hqp : q ≤ p) :
    gLev χ p = gLev χ q * rhoProd cs χ q p := by
  have h := gLev_blocks cs χ q (p - q)
  simpa only [Nat.add_sub_of_le hqp, rhoProd] using h

lemma root_pos [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (t : B) :
    rootRefl cs (posRoot cs χ k t) = gLev χ k * cs.simple t * (gLev χ k)⁻¹ := by
  rw [posRoot, F48.RootApi.rootRefl_conj cs (Glue.simpleRoot_mem_roots cs t), F48.RootApi.rootRefl_simpleRoot]

lemma posRoot_injective [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    Function.Injective (posRoot cs χ k) :=
  (Glue.geometricRepresentation_apply_injective cs _).comp F44.Vert.simpleRoot_injective

lemma conj_word (cs : CoxeterSystem M W) (g : W) (l : List B) :
    (l.map (fun t => g * cs.simple t * g⁻¹)).prod = g * cs.wordProd l * g⁻¹ := by
  induction l with
  | nil => simp [CoxeterSystem.wordProd]
  | cons t l ih =>
    simp only [List.map_cons, List.prod_cons, CoxeterSystem.wordProd_cons, ih]
    group

lemma levProd_deleted [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (k : ℕ) (hk : k ≤ χ.order + 1) :
    F48.levProd χ C k = gLev χ k *
      cs.wordProd ((blockLetters χ k).filter (fun t => decide (posRoot cs χ k t ∈ C))) * (gLev χ k)⁻¹ := by
  classical
  let l := (blockLetters χ k).filter (fun t => decide (posRoot cs χ k t ∈ C))
  let s := (C.filter (fun a => a ∈ lev χ k)).toList
  have hn : l.Nodup := (Finset.nodup_toList _).filter _
  have hp : s.Perm (l.map (posRoot cs χ k)) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (hn.map (posRoot_injective cs χ k))).mpr
    intro a
    simp only [s, l, Finset.mem_toList, Finset.mem_filter, List.mem_map, List.mem_filter,
      decide_eq_true_eq, mem_blockLetters]
    constructor
    · rintro ⟨haC, ha⟩
      obtain ⟨t, ht, rfl⟩ := (lev_iff_posRoot cs hM χ hk a).mp ha
      exact ⟨t, ⟨ht, haC⟩, rfl⟩
    · rintro ⟨t, ⟨ht, haC⟩, rfl⟩
      exact ⟨haC, (lev_iff_posRoot cs hM χ hk _).mpr ⟨t, ht, rfl⟩⟩
  have hc : (s.map (rootRefl cs)).Pairwise Commute := by
    apply List.pairwise_map.mpr
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    exact (F48.levc cs χ (F72.Rot.levelsL1_of cs hM χ) k hk a b
      (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
      (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2).2
  change (s.map (rootRefl cs)).prod = _
  rw [(hp.map (rootRefl cs)).prod_eq' hc, List.map_map]
  simp only [Function.comp_def, root_pos]
  rw [conj_word]
  apply congrArg (fun d : List B => gLev χ k * cs.wordProd d * (gLev χ k)⁻¹)
  dsimp only [l]
  apply List.filter_congr
  intro t _
  exact decide_eq_decide.mpr Iff.rfl

lemma levProd_cancel [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (k : ℕ) (hk : k ≤ χ.order + 1) :
    (F48.levProd χ C k)⁻¹ * gLev χ (k + 1) = gLev χ k * cs.wordProd (keptLetters cs χ C k) := by
  classical
  let l := (blockLetters χ k).filter (fun t => decide (posRoot cs χ k t ∈ C))
  have hpart : cs.wordProd l * cs.wordProd (keptLetters cs χ C k) = χ.prod (decide (k % 2 = 1)) := by
    have h := word_partition cs (blockLetters χ k) (fun t => decide (posRoot cs χ k t ∈ C)) (block_comm cs χ k)
    simpa only [l, keptLetters, decide_not, word_block] using h
  have hdel : F48.levProd χ C k = gLev χ k * cs.wordProd l * (gLev χ k)⁻¹ := by
    refine (levProd_deleted cs hM χ C k hk).trans ?_
    apply congrArg (fun d : List B => gLev χ k * cs.wordProd d * (gLev χ k)⁻¹)
    dsimp only [l]
    apply List.filter_congr
    intro t _
    exact decide_eq_decide.mpr Iff.rfl
  rw [hdel, gLev]
  rw [← hpart]
  group

lemma filter_range_le (N θ : ℕ) :
    (List.range N).filter (fun i => decide (i ≤ θ)) = List.range (min N (θ + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases hn : N ≤ θ
    · have h0 : min N (θ + 1) = N := Nat.min_eq_left (by omega)
      have h1 : min (N + 1) (θ + 1) = N + 1 := Nat.min_eq_left (by omega)
      simp [hn, h0, h1, List.range_succ]
    · have h0 : min N (θ + 1) = θ + 1 := Nat.min_eq_right (by omega)
      have h1 : min (N + 1) (θ + 1) = θ + 1 := Nat.min_eq_right (by omega)
      simp [hn, h0, h1]

lemma chainU_range [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (θ : ℕ) :
    chainU χ C θ = ((List.range (min (χ.order + 2) (θ + 1))).reverse.map (F48.levProd χ C)).prod := by
  unfold chainU
  rw [List.filter_reverse, filter_range_le]

/-- THE CHAIN STEP: `U_C(θ + 1) = f(θ + 1) U_C(θ)` for `θ + 1 ≤ h + 1` (the product runs by decreasing level). -/
theorem chainU_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ : ℕ)
    (hθ : θ + 1 ≤ χ.order + 1) :
    chainU χ C (θ + 1) = F48.levProd χ C (θ + 1) * chainU χ C θ := by
  rw [chainU_range, chainU_range]
  have h0 : min (χ.order + 2) (θ + 1) = θ + 1 := Nat.min_eq_right (by omega)
  have h1 : min (χ.order + 2) (θ + 1 + 1) = θ + 1 + 1 := Nat.min_eq_right (by omega)
  simp [h0, h1, List.range_succ, List.reverse_append]

/-- THE CHAIN ABOVE THE TOP LEVEL: `U_C(θ) = U_C(h + 1)` for `θ ≥ h + 1`. -/
theorem chainU_top [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ : ℕ)
    (hθ : χ.order + 1 ≤ θ) :
    chainU χ C θ = chainU χ C (χ.order + 1) := by
  rw [chainU_range, chainU_range]
  have h0 : min (χ.order + 2) (θ + 1) = χ.order + 2 := Nat.min_eq_left (by omega)
  have h1 : min (χ.order + 2) (χ.order + 1 + 1) = χ.order + 2 := Nat.min_eq_left (by omega)
  rw [h0, h1]

lemma chainU_zero [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) : chainU χ C 0 = F48.levProd χ C 0 := by
  rw [chainU_range]
  have he : min (χ.order + 2) (0 + 1) = 1 := Nat.min_eq_right (by omega)
  simp [he]

lemma keptProd_single [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (k : ℕ) :
    keptProd cs χ C k (k + 1) = cs.wordProd (keptLetters cs χ C k) := by
  simp [keptProd, keptWord]

theorem chainU_inv_mul_gLev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) {m : ℕ} (hm : m ≤ χ.order + 1) :
    (chainU χ C m)⁻¹ * gLev χ (m + 1) = gLev χ 0 * keptProd cs χ C 0 (m + 1) := by
  induction m with
  | zero =>
    rw [chainU_zero, keptProd_single]
    exact levProd_cancel cs hM χ C 0 hm
  | succ m ih =>
    rw [chainU_succ χ C m hm, mul_inv_rev, mul_assoc,
      levProd_cancel cs hM χ C (m + 1) hm, ← mul_assoc, ih (by omega),
      keptProd_succ cs χ C 0 (m + 1) (by omega), mul_assoc]

theorem labelY_posRoot [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (C : Finset (B →₀ ℝ)) {p : ℕ}
    (hp : p ≤ χ.order + 1) {t : B} (ht : χ.colour t = decide (p % 2 = 1)) :
    labelY cs χ C p (posRoot cs χ p t) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
      (gLev χ 0 * keptProd cs χ C 0 (min (p + 2) (χ.order + 2))) (ω t) := by
  have he : labelY cs χ C p (posRoot cs χ p t) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
        ((chainU χ C (p + 1))⁻¹ * gLev χ (p + 2)) (ω t) := by
    unfold labelY chainV
    rw [xv_posRoot cs χ ω hω p ht, map_smul, ← Glue.geometricRepresentation_mul_apply,
      mul_assoc, ← gLev_two]
  rw [he]
  by_cases hp1 : p + 1 ≤ χ.order + 1
  · rw [chainU_inv_mul_gLev cs hM χ C hp1, Nat.min_eq_left (by omega)]
  · have hp' : p = χ.order + 1 := by omega
    subst p
    have hn : χ.colour t ≠ decide ((χ.order + 1 + 1) % 2 = 1) := by
      rw [colour_succ, ht]
      cases decide ((χ.order + 1) % 2 = 1) <;> decide
    rw [chainU_top χ C (χ.order + 1 + 1) (by omega),
      show χ.order + 1 + 2 = (χ.order + 1 + 1) + 1 by omega,
      show gLev χ ((χ.order + 1 + 1) + 1) = gLev χ (χ.order + 1 + 1) *
        χ.prod (decide ((χ.order + 1 + 1) % 2 = 1)) from rfl, ← mul_assoc,
      chainU_inv_mul_gLev cs hM χ C le_rfl, Glue.geometricRepresentation_mul_apply,
      F44.Orth.prod_weight_ne cs χ hω hn, Nat.min_eq_right (by omega)]

lemma form_transport (cs : CoxeterSystem M W) (g h : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs (g * h) u)
      (CoxeterSystem.geometricRepresentation cs g v) =
      CoxeterMatrix.geometricForm M v (CoxeterSystem.geometricRepresentation cs h u) := by
  rw [Glue.geometricRepresentation_mul_apply, Glue.geometricForm_geometricRepresentation,
    Glue.geometricForm_comm]

lemma keptProd_empty [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) (hji : j ≤ i) : keptProd cs χ C i j = 1 := by
  simp [keptProd, keptWord, Nat.sub_eq_zero_of_le hji, CoxeterSystem.wordProd]

theorem form_labelY_posRoot [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (C : Finset (B →₀ ℝ)) {p q : ℕ} (hqp : q ≤ p) (hp : p ≤ χ.order + 1) {te tf : B}
    (hte : χ.colour te = decide (p % 2 = 1)) (htf : χ.colour tf = decide (q % 2 = 1)) :
    CoxeterMatrix.geometricForm M (labelY cs χ C p (posRoot cs χ p te)) (labelY cs χ C q (posRoot cs χ q tf)) =
      (1 / 4 : ℝ) * CoxeterMatrix.geometricForm M (ω tf)
        (CoxeterSystem.geometricRepresentation cs (keptProd cs χ C (q + 2) (min (p + 2) (χ.order + 2))) (ω te)) := by
  let P := min (p + 2) (χ.order + 2)
  let Q := min (q + 2) (χ.order + 2)
  have hQP : Q ≤ P := by dsimp [P, Q]; omega
  have hs : gLev χ 0 * keptProd cs χ C 0 P =
      (gLev χ 0 * keptProd cs χ C 0 Q) * keptProd cs χ C Q P := by
    rw [keptProd_split cs χ C 0 Q P (by omega) hQP, mul_assoc]
  have hw : keptProd cs χ C Q P = keptProd cs χ C (q + 2) P := by
    by_cases hq : q + 2 ≤ χ.order + 2
    · simp only [Q, Nat.min_eq_left hq]
    · have hq' : q = χ.order + 1 := by omega
      have hp' : p = q := by omega
      have he : P = Q := by simp only [P, Q, hp']
      rw [he, keptProd_empty cs χ C Q Q le_rfl,
        keptProd_empty cs χ C (q + 2) Q (by dsimp [Q]; omega)]
  rw [labelY_posRoot cs hM χ ω hω C hp hte,
    labelY_posRoot cs hM χ ω hω C (by omega) htf]
  change CoxeterMatrix.geometricForm M
    ((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (gLev χ 0 * keptProd cs χ C 0 P) (ω te))
    ((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (gLev χ 0 * keptProd cs χ C 0 Q) (ω tf)) = _
  rw [hs]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [form_transport, hw]
  ring

/-- THE GRAM VALUE OF THE x-LABELS IN TYPE FORM (Step 0).  For `q ≤ p` and the colours of `p`, `q`:
`B(x_e, x_f) = (1/4) B(ω_tf, σ(ρ_q ⋯ ρ_(p-1)) ω_te)`.  Hand proof: `xv_posRoot` twice; `g_p = g_q ρ_q ⋯ ρ_(p-1)`
(`wordProd (blockLetters χ k) = χ.prod (decide (k % 2 = 1))`: `Finset.noncommProd` against the list product). -/
theorem form_xv_posRoot [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) {p q : ℕ} (hqp : q ≤ p) {te tf : B}
    (hte : χ.colour te = decide (p % 2 = 1)) (htf : χ.colour tf = decide (q % 2 = 1)) :
    CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (xv χ (posRoot cs χ q tf)) =
      (1 / 4 : ℝ) * CoxeterMatrix.geometricForm M (ω tf)
        (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω te)) := by
  rw [xv_posRoot cs χ ω hω p hte, xv_posRoot cs χ ω hω q htf, gLev_rho cs χ hqp]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [form_transport]
  ring

theorem form_xv_posRoot_root [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) {p q : ℕ} (hqp : q ≤ p) {te : B}
    (tf : B) (hte : χ.colour te = decide (p % 2 = 1)) :
    CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (posRoot cs χ q tf) =
      (1 / 2 : ℝ) * CoxeterMatrix.geometricForm M (simpleRoot tf)
        (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω te)) := by
  rw [xv_posRoot cs χ ω hω p hte, posRoot, gLev_rho cs χ hqp]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [form_transport]

end TypeForm

end HXT84
