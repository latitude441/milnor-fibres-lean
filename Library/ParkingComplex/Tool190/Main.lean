/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.ParkingComplex.Step26.Main
public import Library.ParkingComplex.Step26.Glue
public import Library.ParkingComplex.Step48.RootApi
public import Library.ParkingComplex.Step48.XApi
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

/-!
# The simple systems along the bipartite gallery

HAND PROOF. Let `c = c_b c_w` be the bipartite Coxeter element and `h` its order. The elements `g_t`, `t ∈ ℤ`, satisfy `g_(t+1) = g_t τ_t`, where
`τ_t` is the product of the simple reflections of the colour of `t` (`gT_succ`), and `g_(t+2) = c g_t` (`gT_add_two`). The frame of time `t` is the
set of the roots `g_t α_i` with `i` of the colour of `t`, and `Φ(t) = g_t(Φ⁺)`.
(1) The roots of one frame are orthogonal (`frameB_orthogonal`), because simple roots of one colour are. (2) `Φ(t+1)` is `Φ(t)` with the frame of time
`t` replaced by its negative (`posSys_succ`): `τ_t` changes the sign of the simple roots of its colour and permutes the other positive roots. For the
same reason the product of the reflections in a subset `S` of the frame maps `Φ(t) ∖ S` into `Φ(t)` and changes the sign of `S` (`reflProd_frame`).
(3) Let `h` consecutive colour blocks form a reduced word of `w₀` (hypothesis `SteinbergWord`). Then `g_(t+h) = g_t w₀`, so the frame of time `t + h`
is the negative of the frame of time `t` (`frameB_add_order`). A prefix of a reduced word sends the next simple root to a positive root, so the frames
of the times `t, …, t + h - 1` lie in `Φ(t)`; a root of `Φ(t)` is not in `Φ(t+h)`, so by (2) it leaves in one of these steps. Hence `Φ(t)` is the
union of these `h` frames (`posSys_eq_frames`), and a root determines its time modulo `2h` (`frameB_time_unique`). Together with `g_(t+2) = c g_t`,
the frame of time `t + h + 2` is `-c` times the frame of time `t` (`frameB_deck`).
(4) For `0 ≤ t ≤ h + 1` the frame of time `t` is the level `t` of the almost positive roots (`lev_eq_frameB`), by induction with step two: the
rotation of the almost positive roots acts as `c` on the levels below `h`. (5) For `b = g_s α_v` with `v` of the colour of `s`, the vector `x_b` with
`x_b - c x_b = b` is `g_s ω_v / 2`, where `ω_v` is the fundamental weight, so `c x_b = g_(s+2) ω_v / 2` (`xv_frame`, `cox_xv_frame`).

FIDELITY. This is a support file. It states no printed result of the paper. `SteinbergWord` is an explicit hypothesis where (3) or (4) uses it.
-/

namespace HXT190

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

/-- the letters of the `m` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+m-1)`. -/
noncomputable def blockWord [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m : ℕ) : List B :=
  ((List.range' i m).map (blockLetters χ)).flatten

end Pos

section NamedInputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def SteinbergWord [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ i : ℕ, cs.IsReduced (blockWord χ i χ.order) ∧ cs.wordProd (blockWord χ i χ.order) = F16.longest cs Set.univ

end NamedInputs

section Gallery

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (`g_t`, `t ∈ ℤ`): `g_(2m+1) = c^m`, `g_(2m+2) = c^m t-` (`c = t- t+ = χ.prod true * χ.prod false`,
`t- = c_b = χ.prod true`, `t+ = c_w = χ.prod false`): `g_1 = 1`, `g_2 = t-`, `g_0 = t+`, `g_(t+1) = g_t τ_t`
(`gT_succ`), `g_(t+2) = c g_t` (`gT_add_two`), and on `ℕ` it is `gLev` (`gT_natCast`).  `/`, `%` on `ℤ` are
Lean's Euclidean ones (`(-1) / 2 = -1`, `(-1) % 2 = 1`). -/
noncomputable def gT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) : W :=
  (χ.prod true * χ.prod false) ^ ((t - 1) / 2) * (if t % 2 = 0 then χ.prod true else 1)

/-- (`B~_t = g_t {α_v : v ∈ I(t)}`; `I(t) = I-` (black, `true`) for odd `t`, `I+` (white, `false`) for even
`t`).  THE FRAME OF TIME `t`: the vectors of the lifted roots of time `t` (for `0 ≤ t ≤ h + 1` the level `t`:
`lev_eq_frameB`; the deck shift `(t, v) ↦ (t + h + 2, -c v)`: `frameB_deck`). -/
noncomputable def frameB [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ) : Set (B →₀ ℝ) :=
  {v | ∃ i, χ.colour i = decide (t % 2 = 1) ∧
    v = CoxeterSystem.geometricRepresentation cs (gT χ t) (simpleRoot i)}

/-- (`Φ(t) = g_t Φ⁺`; `Ψ_s = Φ(s + 1)`, the roots of the `h` times after `s`).  THE POSITIVE SYSTEM OF
TIME `t`. -/
noncomputable def posSys [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ) : Set (B →₀ ℝ) :=
  CoxeterSystem.geometricRepresentation cs (gT χ t) '' positiveRoots cs

noncomputable def reflProd (cs : CoxeterSystem M W) (S : Finset (B →₀ ℝ)) : W :=
  (S.toList.map (rootRefl cs)).prod

end Gallery

section LemmaFR

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def as26 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F26.Bicolouring cs :=
  ⟨χ.colour, χ.comm⟩

lemma colour_prod_sq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    χ.prod e * χ.prod e = 1 :=
  F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) e

lemma colour_prod_inv [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    (χ.prod e)⁻¹ = χ.prod e :=
  ((eq_inv_iff_mul_eq_one).2 (colour_prod_sq cs χ e)).symm

lemma colour_prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (e : Bool) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) x =
      x - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) x) • simpleRoot i :=
  F9.Bic.prod_apply' cs (F16.Glue.toF9 χ) e x

lemma time_colour_succ (t : ℤ) :
    decide ((t + 1) % 2 = 1) = !decide (t % 2 = 1) := by
  rcases Int.emod_two_eq_zero_or_one t with ht | ht
  · have hn : (t + 1) % 2 = 1 := by omega
    simp [ht, hn]
  · have hn : (t + 1) % 2 = 0 := by omega
    simp [ht, hn]

/-- `g_(t+1) = g_t τ_t`, `τ_t = χ.prod (decide (t % 2 = 1))` (`t-` for odd `t`, `t+` for even `t`). -/
theorem gT_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) :
    gT χ (t + 1) = gT χ t * χ.prod (decide (t % 2 = 1)) := by
  rcases Int.emod_two_eq_zero_or_one t with ht | ht
  · have hn : ¬ (t + 1) % 2 = 0 := by omega
    have hq : (t + 1 - 1) / 2 = (t - 1) / 2 + 1 := by omega
    have hd : decide (t % 2 = 1) = false := decide_eq_false (by omega)
    unfold gT
    rw [hq, if_neg hn, if_pos ht, hd, zpow_add_one, mul_one, mul_assoc]
  · have hn : (t + 1) % 2 = 0 := by omega
    have hn' : ¬ t % 2 = 0 := by omega
    have hq : (t + 1 - 1) / 2 = (t - 1) / 2 := by omega
    have hd : decide (t % 2 = 1) = true := decide_eq_true ht
    unfold gT
    rw [hq, if_pos hn, if_neg hn', hd, mul_one]

/-- `g_(t+2) = c g_t`. -/
theorem gT_add_two [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) :
    gT χ (t + 2) = (χ.prod true * χ.prod false) * gT χ t := by
  have hp : (t + 2) % 2 = t % 2 := by omega
  have hq : (t + 2 - 1) / 2 = 1 + (t - 1) / 2 := by omega
  simp only [gT, hp, hq, zpow_one_add, mul_assoc]

lemma colour_natCast (k : ℕ) : decide ((k : ℤ) % 2 = 1) = decide (k % 2 = 1) := by
  rw [decide_eq_decide]
  omega

/-- `gT` on `ℕ` is `gLev` (`g_0 = t+`, `g_(k+1) = g_k ρ_k`). -/
theorem gT_natCast [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) :
    gT χ (k : ℤ) = gLev χ k := by
  induction k with
  | zero =>
      norm_num [gT, gLev, mul_inv_rev, colour_prod_inv, colour_prod_sq, mul_assoc]
  | succ k ih =>
      have hp : decide ((k : ℤ) % 2 = 1) = decide (k % 2 = 1) := colour_natCast k
      rw [Nat.cast_add, Nat.cast_one, gT_succ, ih, hp] <;> rfl

/-- FR (a), second half: the vectors of one time are pairwise orthogonal (`I(t)` has no edges). -/
theorem frameB_orthogonal [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ) {u v : B →₀ ℝ}
    (hu : u ∈ frameB cs χ t) (hv : v ∈ frameB cs χ t) (huv : u ≠ v) :
    F16.CoxeterMatrix.geometricForm M u v = 0 := by
  obtain ⟨i, hi, rfl⟩ := hu
  obtain ⟨j, hj, rfl⟩ := hv
  have hij : i ≠ j := by intro he; subst j; exact huv rfl
  rw [F16.Glue.geometricForm_geometricRepresentation]
  exact F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij (hi.trans hj.symm)

lemma simple_fix_other (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (hc : χ.colour i = χ.colour j) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot j) = simpleRoot j := by
  rw [F16.Glue.geometricRepresentation_simple_apply,
    F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij hc]
  simp

lemma word_fix_other (cs : CoxeterSystem M W) (χ : Bicolouring cs) (l : List B) (j : B)
    (hcol : ∀ i ∈ l, χ.colour i = χ.colour j) (hnot : j ∉ l) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot j) = simpleRoot j := by
  induction l with
  | nil => simp [CoxeterSystem.wordProd_nil, F16.Glue.geometricRepresentation_one_apply]
  | cons i l ih =>
      rw [CoxeterSystem.wordProd_cons, F16.Glue.geometricRepresentation_mul_apply,
        ih (fun k hk => hcol k (by simp [hk])) (fun hj => hnot (by simp [hj]))]
      exact simple_fix_other cs χ (by intro he; subst i; exact hnot (by simp)) (hcol i (by simp))

lemma word_pos_outside (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (l : List B) (hnd : l.Nodup) (hcol : ∀ i ∈ l, χ.colour i = e)
    (v : B →₀ ℝ) (hv : v ∈ positiveRoots cs) (hout : ∀ i ∈ l, v ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd l) v ∈ positiveRoots cs := by
  induction l with
  | nil => simpa [CoxeterSystem.wordProd_nil, F16.Glue.geometricRepresentation_one_apply] using hv
  | cons i l ih =>
      have hnd' := List.nodup_cons.mp hnd
      have hpos := ih hnd'.2 (fun j hj => hcol j (by simp [hj])) (fun j hj => hout j (by simp [hj]))
      have hfix := word_fix_other cs χ l i
        (fun j hj => (hcol j (by simp [hj])).trans (hcol i (by simp)).symm) hnd'.1
      have hne : CoxeterSystem.geometricRepresentation cs (cs.wordProd l) v ≠ simpleRoot i := by
        intro he
        have he' : v = simpleRoot i := (F16.Glue.geometricRepresentation_apply_injective cs
          (cs.wordProd l)) (he.trans hfix.symm)
        exact hout i (by simp) he'
      rw [CoxeterSystem.wordProd_cons, F16.Glue.geometricRepresentation_mul_apply]
      exact (F26.Glue.simple_apply_mem_positiveRoots cs i hpos hne).1

lemma colour_prod_pos_outside [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (e : Bool) (v : B →₀ ℝ) (hv : v ∈ positiveRoots cs)
    (hout : ∀ i, χ.colour i = e → v ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v ∈ positiveRoots cs := by
  change CoxeterSystem.geometricRepresentation cs ((as26 χ).prod e) v ∈ _
  rw [F26.Glue.prod_eq_wordProd_classList]
  apply word_pos_outside cs χ e (F26.classList (as26 χ) e)
    (F26.Glue.nodup_classList (as26 χ) e)
  · intro i hi
    exact (F26.Glue.mem_classList (as26 χ) e i).mp hi
  · exact hv
  · intro i hi
    exact hout i ((F26.Glue.mem_classList (as26 χ) e i).mp hi)

lemma colour_prod_simple [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {e : Bool} {i : B} (hi : χ.colour i = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot i) = -simpleRoot i :=
  F26.Glue.prod_apply_simpleRoot_of_colour_eq cs (as26 χ) hi

lemma not_neg_simple_positive (cs : CoxeterSystem M W) (i : B) :
    -simpleRoot i ∉ positiveRoots cs := by
  intro hi
  have h := hi.2 i
  simp only [Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self] at h
  norm_num at h

lemma colour_action_pos_iff [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (e : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v ∈ positiveRoots cs ↔
      (v ∈ positiveRoots cs ∧ ¬∃ i, χ.colour i = e ∧ v = simpleRoot i) ∨
        ∃ i, χ.colour i = e ∧ -v = simpleRoot i := by
  have hinv (x : B →₀ ℝ) : CoxeterSystem.geometricRepresentation cs (χ.prod e)
      (CoxeterSystem.geometricRepresentation cs (χ.prod e) x) = x := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, colour_prod_sq,
      F16.Glue.geometricRepresentation_one_apply]
  constructor
  · intro hv
    by_cases hs : ∃ i, χ.colour i = e ∧
        CoxeterSystem.geometricRepresentation cs (χ.prod e) v = simpleRoot i
    · obtain ⟨i, hi, he⟩ := hs
      right
      refine ⟨i, hi, ?_⟩
      have he' := congrArg (CoxeterSystem.geometricRepresentation cs (χ.prod e)) he
      rw [hinv, colour_prod_simple cs χ hi] at he'
      rw [he', neg_neg]
    · left
      constructor
      · have hp := colour_prod_pos_outside cs χ e
          (CoxeterSystem.geometricRepresentation cs (χ.prod e) v) hv
          (fun i hi he => hs ⟨i, hi, he⟩)
        rwa [hinv] at hp
      · rintro ⟨i, hi, rfl⟩
        rw [colour_prod_simple cs χ hi] at hv
        exact not_neg_simple_positive cs i hv
  · rintro (⟨hv, hs⟩ | ⟨i, hi, he⟩)
    · exact colour_prod_pos_outside cs χ e v hv (fun i hi he => hs ⟨i, hi, he⟩)
    · have hv : v = -simpleRoot i := by simpa using congrArg Neg.neg he
      rw [hv, map_neg, colour_prod_simple cs χ hi, neg_neg]
      exact F26.Glue.simpleRoot_mem_positiveRoots cs i

lemma mem_posSys_inv [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (t : ℤ) (v : B →₀ ℝ) :
    v ∈ posSys cs χ t ↔
      CoxeterSystem.geometricRepresentation cs (gT χ t)⁻¹ v ∈ positiveRoots cs := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [F16.Glue.geometricRepresentation_inv_apply_apply] using hx
  · intro hv
    refine ⟨CoxeterSystem.geometricRepresentation cs (gT χ t)⁻¹ v, hv, ?_⟩
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel,
      F16.Glue.geometricRepresentation_one_apply]

lemma mem_frameB_inv [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (t : ℤ) (v : B →₀ ℝ) :
    v ∈ frameB cs χ t ↔ ∃ i, χ.colour i = decide (t % 2 = 1) ∧
      CoxeterSystem.geometricRepresentation cs (gT χ t)⁻¹ v = simpleRoot i := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, F16.Glue.geometricRepresentation_inv_apply_apply cs (gT χ t) _⟩
  · rintro ⟨i, hi, he⟩
    refine ⟨i, hi, ?_⟩
    have hh := congrArg (CoxeterSystem.geometricRepresentation cs (gT χ t)) he
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel,
      F16.Glue.geometricRepresentation_one_apply] at hh
    exact hh

/-- (3.1): `Φ(t+1) = (Φ(t) - B~_t) ∪ (-B~_t)`. -/
theorem posSys_succ [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ) (v : B →₀ ℝ) :
    v ∈ posSys cs χ (t + 1) ↔ (v ∈ posSys cs χ t ∧ v ∉ frameB cs χ t) ∨ -v ∈ frameB cs χ t := by
  rw [mem_posSys_inv, gT_succ, mul_inv_rev, colour_prod_inv,
    F16.Glue.geometricRepresentation_mul_apply, colour_action_pos_iff]
  simp only [mem_posSys_inv, mem_frameB_inv, map_neg]

lemma frame_mem_roots [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (t : ℤ) {r : B →₀ ℝ} (hr : r ∈ frameB cs χ t) : r ∈ roots cs := by
  obtain ⟨i, hi, rfl⟩ := hr
  exact F16.Glue.geometricRepresentation_mem_roots cs (gT χ t) (F16.Glue.simpleRoot_mem_roots cs i)

lemma frame_mem_pos [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (t : ℤ) {r : B →₀ ℝ} (hr : r ∈ frameB cs χ t) : r ∈ posSys cs χ t := by
  obtain ⟨i, hi, rfl⟩ := hr
  exact ⟨simpleRoot i, F26.Glue.simpleRoot_mem_positiveRoots cs i, rfl⟩

lemma frame_reflection_fix [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (t : ℤ) {r v : B →₀ ℝ} (hr : r ∈ frameB cs χ t) (hv : v ∈ frameB cs χ t) (hne : r ≠ v) :
    CoxeterSystem.geometricRepresentation cs (rootRefl cs r) v = v := by
  rw [F48.RootApi.rootRefl_apply cs (frame_mem_roots cs χ t hr),
    frameB_orthogonal cs χ t hr hv hne]
  simp

lemma frame_reflection_neg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (t : ℤ) {r : B →₀ ℝ} (hr : r ∈ frameB cs χ t) :
    CoxeterSystem.geometricRepresentation cs (rootRefl cs r) r = -r := by
  have hroot := frame_mem_roots cs χ t hr
  rw [F48.RootApi.rootRefl_apply cs hroot, F48.RootApi.geometricForm_root_self cs hroot, mul_one,
    two_smul]
  abel

lemma frame_reflection_pos [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (t : ℤ) {r v : B →₀ ℝ} (hr : r ∈ frameB cs χ t)
    (hv : v ∈ posSys cs χ t) (hne : v ≠ r) :
    CoxeterSystem.geometricRepresentation cs (rootRefl cs r) v ∈ posSys cs χ t := by
  obtain ⟨i, hi, rfl⟩ := hr
  obtain ⟨x, hx, rfl⟩ := hv
  have hxi : x ≠ simpleRoot i := by intro he; rw [he] at hne; exact hne rfl
  rw [F48.RootApi.rootRefl_conj cs (F16.Glue.simpleRoot_mem_roots cs i),
    F48.RootApi.rootRefl_simpleRoot, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_mul_apply]
  exact ⟨CoxeterSystem.geometricRepresentation cs (cs.simple i) x,
    (F26.Glue.simple_apply_mem_positiveRoots cs i hx hxi).1, rfl⟩

lemma frame_list_fix [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ)
    (l : List (B →₀ ℝ)) (hl : ∀ r ∈ l, r ∈ frameB cs χ t)
    (v : B →₀ ℝ) (hv : v ∈ frameB cs χ t) (hn : v ∉ l) :
    CoxeterSystem.geometricRepresentation cs ((l.map (rootRefl cs)).prod) v = v := by
  induction l with
  | nil => simp [F16.Glue.geometricRepresentation_one_apply]
  | cons r l ih =>
      have htail : v ∉ l := fun h => hn (by simp [h])
      have hrv : r ≠ v := by intro he; subst r; exact hn (by simp)
      simp only [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply]
      rw [ih (fun x hx => hl x (by simp [hx])) htail]
      exact frame_reflection_fix cs χ t (hl r (by simp)) hv hrv

lemma frame_list_neg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ)
    (l : List (B →₀ ℝ)) (hnd : l.Nodup) (hl : ∀ r ∈ l, r ∈ frameB cs χ t)
    (v : B →₀ ℝ) (hv : v ∈ l) :
    CoxeterSystem.geometricRepresentation cs ((l.map (rootRefl cs)).prod) v = -v := by
  induction l with
  | nil => simp at hv
  | cons r l ih =>
      have hnd' := List.nodup_cons.mp hnd
      have htail : ∀ x ∈ l, x ∈ frameB cs χ t := fun x hx => hl x (by simp [hx])
      simp only [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply]
      rcases List.mem_cons.mp hv with he | hv
      · subst v
        rw [frame_list_fix cs χ t l htail r (hl r (by simp)) hnd'.1]
        exact frame_reflection_neg cs χ t (hl r (by simp))
      · rw [ih hnd'.2 htail hv, map_neg]
        have hrv : r ≠ v := by intro he; subst v; exact hnd'.1 hv
        rw [frame_reflection_fix cs χ t (hl r (by simp)) (htail v hv) hrv]

lemma frame_list_pos [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ)
    (l : List (B →₀ ℝ)) (hnd : l.Nodup) (hl : ∀ r ∈ l, r ∈ frameB cs χ t)
    (v : B →₀ ℝ) (hv : v ∈ posSys cs χ t) (hn : v ∉ l) :
    CoxeterSystem.geometricRepresentation cs ((l.map (rootRefl cs)).prod) v ∈ posSys cs χ t := by
  induction l with
  | nil => simpa [F16.Glue.geometricRepresentation_one_apply] using hv
  | cons r l ih =>
      have hnd' := List.nodup_cons.mp hnd
      have htail : ∀ x ∈ l, x ∈ frameB cs χ t := fun x hx => hl x (by simp [hx])
      have hn' : v ∉ l := fun h => hn (by simp [h])
      have hp := ih hnd'.2 htail hn'
      have hf := frame_list_fix cs χ t l htail r (hl r (by simp)) hnd'.1
      have hne : CoxeterSystem.geometricRepresentation cs ((l.map (rootRefl cs)).prod) v ≠ r := by
        intro he
        have he' := (F16.Glue.geometricRepresentation_apply_injective cs
          ((l.map (rootRefl cs)).prod)) (he.trans hf.symm)
        exact hn (by simp [he'])
      simp only [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply]
      exact frame_reflection_pos cs χ t (hl r (by simp)) hp hne

/-- FR (d): for a finite subset `S` of the frame of time `t`, `r_S` maps `Φ(t) - S` into `Φ(t)` and every `β ∈ S` to
`-β`. -/
theorem reflProd_frame [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ)
    (S : Finset (B →₀ ℝ)) (hS : (↑S : Set (B →₀ ℝ)) ⊆ frameB cs χ t) :
    (∀ v ∈ posSys cs χ t, v ∉ S →
        CoxeterSystem.geometricRepresentation cs (reflProd cs S) v ∈ posSys cs χ t) ∧
      ∀ β ∈ S, CoxeterSystem.geometricRepresentation cs (reflProd cs S) β = -β := by
  have hl : ∀ r ∈ S.toList, r ∈ frameB cs χ t := by
    intro r hr
    exact hS (by simpa using hr)
  constructor
  · intro v hv hn
    exact frame_list_pos cs χ t S.toList S.nodup_toList hl v hv (by simpa using hn)
  · intro v hv
    exact frame_list_neg cs χ t S.toList S.nodup_toList hl v (by simpa using hv)

lemma blockWord_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m : ℕ) :
    blockWord χ i (m + 1) = blockLetters χ i ++ blockWord χ (i + 1) m := by
  simp [blockWord, List.range'_succ]

lemma prod_blockLetters [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : ℕ) :
    χ.prod (decide (i % 2 = 1)) = cs.wordProd (blockLetters χ i) :=
  F26.Glue.prod_eq_wordProd_classList (as26 χ) _

lemma gallery_word [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (m : ℕ) (t : ℤ) (i : ℕ) (hp : decide (t % 2 = 1) = decide (i % 2 = 1)) :
    gT χ (t + m) = gT χ t * cs.wordProd (blockWord χ i m) := by
  induction m generalizing t i with
  | zero => simp [blockWord, CoxeterSystem.wordProd_nil]
  | succ m ih =>
      have hp' : decide ((t + 1) % 2 = 1) = decide ((i + 1) % 2 = 1) := by
        rw [time_colour_succ, hp, ← colour_natCast (i + 1)]
        simp only [Nat.cast_add, Nat.cast_one, time_colour_succ, colour_natCast]
      have he : t + ((m + 1 : ℕ) : ℤ) = (t + 1) + m := by omega
      rw [he, ih (t + 1) (i + 1) hp', gT_succ, hp, prod_blockLetters, blockWord_succ,
        CoxeterSystem.wordProd_append, mul_assoc]

lemma gallery_order [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hST : SteinbergWord cs χ) (t : ℤ) :
    gT χ (t + χ.order) = gT χ t * F16.longest cs Set.univ := by
  let i := (t % 2).toNat
  have hp : decide (t % 2 = 1) = decide (i % 2 = 1) := by
    rcases Int.emod_two_eq_zero_or_one t with ht | ht <;> simp [i, ht]
  rw [gallery_word cs χ χ.order t i hp, (hST i).2]

lemma longest_colour_conj [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hST : SteinbergWord cs χ) (t : ℤ) :
    χ.prod (decide (t % 2 = 1)) * F16.longest cs Set.univ =
      F16.longest cs Set.univ * χ.prod (decide ((t + χ.order) % 2 = 1)) := by
  apply mul_left_cancel (a := gT χ t)
  calc
    gT χ t * (χ.prod (decide (t % 2 = 1)) * F16.longest cs Set.univ) =
        gT χ (t + 1 + χ.order) := by rw [gallery_order cs χ hST, gT_succ, mul_assoc]
    _ = gT χ t * (F16.longest cs Set.univ * χ.prod (decide ((t + χ.order) % 2 = 1))) := by
      rw [show t + 1 + χ.order = (t + χ.order) + 1 by omega, gT_succ,
        gallery_order cs χ hST, mul_assoc]

lemma simpleRoot_inj {i j : B} (he : (simpleRoot i : B →₀ ℝ) = simpleRoot j) : i = j := by
  by_contra hn
  have h := congrArg (fun x : B →₀ ℝ => x i) he
  simp [F16.simpleRoot, Finsupp.single_apply, hn, Ne.symm hn] at h

lemma colour_of_neg_simple [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (e : Bool) (j : B)
    (he : CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot j) = -simpleRoot j) :
    χ.colour j = e := by
  by_contra hn
  have hout : ∀ i, χ.colour i = e → (simpleRoot j : B →₀ ℝ) ≠ simpleRoot i := by
    intro i hi heq
    have hij := simpleRoot_inj heq
    subst i
    exact hn hi
  have hp := colour_prod_pos_outside cs χ e (simpleRoot j)
    (F26.Glue.simpleRoot_mem_positiveRoots cs j) hout
  rw [he] at hp
  exact not_neg_simple_positive cs j hp

lemma frame_order_forward [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hST : SteinbergWord cs χ) (t : ℤ) (v : B →₀ ℝ)
    (hv : v ∈ frameB cs χ (t + χ.order)) : -v ∈ frameB cs χ t := by
  obtain ⟨i, hi, rfl⟩ := hv
  obtain ⟨j, hj26⟩ := (F26.Glue.longest_roots_univ cs).2 i
  have hj : CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) =
      -simpleRoot j := hj26
  have hc := longest_colour_conj cs χ hST t
  have ha := congrArg (fun w : W => CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) hc
  simp only [F16.Glue.geometricRepresentation_mul_apply,
    colour_prod_simple cs χ hi, hj, map_neg, neg_neg] at ha
  have hjc : χ.colour j = decide (t % 2 = 1) := by
    apply colour_of_neg_simple cs χ _ j
    have := congrArg Neg.neg ha
    simpa using this
  refine ⟨j, hjc, ?_⟩
  rw [gallery_order cs χ hST, F16.Glue.geometricRepresentation_mul_apply, hj, map_neg, neg_neg]

lemma gallery_two_order [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hST : SteinbergWord cs χ) (t : ℤ) :
    gT χ (t + 2 * (χ.order : ℤ)) = gT χ t := by
  rw [show t + 2 * (χ.order : ℤ) = (t + χ.order) + χ.order by ring,
    gallery_order cs χ hST, gallery_order cs χ hST, mul_assoc]
  have hw : F16.longest cs Set.univ * F16.longest cs Set.univ = 1 :=
    (F9.Glue.longest_univ_spec cs).2.2.1
  rw [hw, mul_one]

lemma frame_two_order [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hST : SteinbergWord cs χ) (t : ℤ) :
    frameB cs χ (t + 2 * (χ.order : ℤ)) = frameB cs χ t := by
  have hp : (t + 2 * (χ.order : ℤ)) % 2 = t % 2 := by omega
  ext v
  simp only [frameB, gallery_two_order cs χ hST, hp]

lemma frame_order_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hST : SteinbergWord cs χ) (t : ℤ) (v : B →₀ ℝ) :
    v ∈ frameB cs χ (t + χ.order) ↔ -v ∈ frameB cs χ t := by
  refine ⟨frame_order_forward cs χ hST t v, ?_⟩
  intro hv
  have hh : -v ∈ frameB cs χ ((t + χ.order) + χ.order) := by
    rw [show (t + (χ.order : ℤ)) + χ.order = t + 2 * χ.order by ring,
      frame_two_order cs χ hST]
    exact hv
  simpa only [neg_neg] using frame_order_forward cs χ hST (t + χ.order) (-v) hh

lemma blockWord_append [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (i m n : ℕ) : blockWord χ i (m + n) = blockWord χ i m ++ blockWord χ (i + m) n := by
  induction m generalizing i with
  | zero => simp [blockWord]
  | succ m ih =>
      rw [show m + 1 + n = (m + n) + 1 by omega, blockWord_succ, blockWord_succ,
        ih (i + 1), List.append_assoc, show i + 1 + m = i + (m + 1) by omega]

lemma reduced_prefix_positive (cs : CoxeterSystem M W) (a b : List B) (i : B)
    (hr : cs.IsReduced (a ++ i :: b)) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd a) (simpleRoot i) ∈ positiveRoots cs := by
  have hj : a.length < (a ++ i :: b).length := by simp
  have hh := (F26.reduced_iff cs (a ++ i :: b)).mp hr a.length hj
  simp at hh
  exact hh

lemma block_root_positive [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hST : SteinbergWord cs χ) (i j : ℕ) (hj : j < χ.order)
    (k : B) (hk : χ.colour k = decide ((i + j) % 2 = 1)) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd (blockWord χ i j)) (simpleRoot k)
      ∈ positiveRoots cs := by
  classical
  have hm : k ∈ blockLetters χ (i + j) := by simp [blockLetters, hk]
  obtain ⟨a, b, hab⟩ := List.mem_iff_append.mp hm
  have hnd : (a ++ k :: b).Nodup := by
    rw [← hab]
    exact Finset.nodup_toList _
  have hnot : k ∉ a := by
    intro hka
    exact (List.nodup_append.mp hnd).2.2 k hka k (by simp) rfl
  have hcol : ∀ x ∈ a, χ.colour x = χ.colour k := by
    intro x hx
    have hmem : x ∈ blockLetters χ (i + j) := by rw [hab]; simp [hx]
    have hc : χ.colour x = decide ((i + j) % 2 = 1) := by simpa [blockLetters] using hmem
    exact hc.trans hk.symm
  have hd : blockWord χ i χ.order =
      (blockWord χ i j ++ a) ++ k :: (b ++ blockWord χ (i + j + 1) (χ.order - j - 1)) := by
    conv_lhs => rw [show χ.order = j + ((χ.order - j - 1) + 1) by omega]
    rw [blockWord_append, blockWord_succ, hab]
    simp only [List.append_assoc, List.cons_append]
  have hr : cs.IsReduced ((blockWord χ i j ++ a) ++ k ::
      (b ++ blockWord χ (i + j + 1) (χ.order - j - 1))) := by
    rw [← hd]
    exact (hST i).1
  have hp := reduced_prefix_positive cs (blockWord χ i j ++ a)
    (b ++ blockWord χ (i + j + 1) (χ.order - j - 1)) k hr
  rw [CoxeterSystem.wordProd_append, F16.Glue.geometricRepresentation_mul_apply,
    word_fix_other cs χ a k hcol hnot] at hp
  exact hp

lemma frame_in_initial_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hST : SteinbergWord cs χ) (t : ℤ) (j : ℕ) (hj : j < χ.order)
    {v : B →₀ ℝ} (hv : v ∈ frameB cs χ (t + j)) : v ∈ posSys cs χ t := by
  obtain ⟨k, hk, rfl⟩ := hv
  let i := (t % 2).toNat
  have hp : decide (t % 2 = 1) = decide (i % 2 = 1) := by
    rcases Int.emod_two_eq_zero_or_one t with ht | ht <;> simp [i, ht]
  have hpk : χ.colour k = decide ((i + j) % 2 = 1) := by
    rw [hk, decide_eq_decide]
    have hi : (i : ℤ) = t % 2 := Int.toNat_of_nonneg (Int.emod_nonneg t (by norm_num))
    omega
  refine ⟨_, block_root_positive cs χ hST i j hj k hpk, ?_⟩
  rw [gallery_word cs χ j t i hp, F16.Glue.geometricRepresentation_mul_apply]

lemma posSys_neg_disjoint [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (t : ℤ) {v : B →₀ ℝ} (hv : v ∈ posSys cs χ t) : -v ∉ posSys cs χ t := by
  rw [mem_posSys_inv] at hv ⊢
  intro hn
  rw [map_neg] at hn
  exact (F26.Glue.root_nonneg_or_nonpos cs _ hv.1).2
    ⟨hv.2, fun i => by have hh := hn.2 i; simpa using hh⟩

lemma posSys_order_disjoint [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hST : SteinbergWord cs χ) (t : ℤ) {v : B →₀ ℝ}
    (hv : v ∈ posSys cs χ t) : v ∉ posSys cs χ (t + χ.order) := by
  intro hn
  obtain ⟨u, hu, he⟩ := hn
  have hw : CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) u ∈
      {x : B →₀ ℝ | x ∈ roots cs ∧ ∀ i, x i ≤ 0} :=
    (Set.ext_iff.mp (F26.Glue.longest_roots_univ cs).1
      (CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) u)).mp ⟨u, hu, rfl⟩
  have hx := (mem_posSys_inv cs χ t v).mp hv
  rw [← he, gallery_order cs χ hST, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_inv_apply_apply] at hx
  exact (F26.Glue.root_nonneg_or_nonpos cs _ hx.1).2 ⟨hx.2, hw.2⟩

/-- FR (b) (Steinberg): `Φ(t) = B~_t ∪ B~_(t+1) ∪ ⋯ ∪ B~_(t+h-1)`. -/
theorem posSys_eq_frames [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hST : SteinbergWord cs χ) (t : ℤ) (v : B →₀ ℝ) :
    v ∈ posSys cs χ t ↔ ∃ j : ℕ, j < χ.order ∧ v ∈ frameB cs χ (t + j) := by
  constructor
  · intro hv
    by_contra hn
    have hstay : ∀ k : ℕ, k ≤ χ.order → v ∈ posSys cs χ (t + k) := by
      intro k
      induction k with
      | zero => simpa using hv
      | succ k ih =>
          intro hk
          have hp := ih (by omega)
          have hout : v ∉ frameB cs χ (t + k) := by
            intro hf
            exact hn ⟨k, by omega, hf⟩
          rw [show t + ((k + 1 : ℕ) : ℤ) = (t + k) + 1 by omega, posSys_succ]
          exact Or.inl ⟨hp, hout⟩
    exact posSys_order_disjoint cs χ hST t hv (hstay χ.order le_rfl)
  · rintro ⟨j, hj, hv⟩
    exact frame_in_initial_pos cs χ hST t j hj hv

/-- FR (b) (Steinberg): `B~_(t+h) = -B~_t`. -/
theorem frameB_add_order [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hST : SteinbergWord cs χ) (t : ℤ) (v : B →₀ ℝ) :
    v ∈ frameB cs χ (t + χ.order) ↔ -v ∈ frameB cs χ t := by
  exact frame_order_iff cs χ hST t v

lemma frame_add_two_inv [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (t : ℤ) (v : B →₀ ℝ) :
    v ∈ frameB cs χ (t + 2) ↔
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) v ∈ frameB cs χ t := by
  have hp : (t + 2) % 2 = t % 2 := by omega
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by simpa only [hp] using hi, ?_⟩
    rw [gT_add_two, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply]
  · rintro ⟨i, hi, he⟩
    refine ⟨i, by simpa only [hp] using hi, ?_⟩
    have hh := congrArg (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) he
    rw [F16.Glue.geometricRepresentation_apply_inv_apply] at hh
    rw [gT_add_two, F16.Glue.geometricRepresentation_mul_apply]
    exact hh

/-- FR (a), THE DECK SHIFT: `B~_(t+h+2) = -c B~_t`, i.e. `v` has time `t + h + 2` iff `-c⁻¹ v` has time `t` (a lifted
root `-c⁻¹ a` of a root `a` of level `k` has time `k - (h + 2)`). -/
theorem frameB_deck [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hST : SteinbergWord cs χ) (t : ℤ) (v : B →₀ ℝ) :
    v ∈ frameB cs χ (t + ((χ.order : ℤ) + 2)) ↔
      -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) v ∈ frameB cs χ t := by
  rw [show t + ((χ.order : ℤ) + 2) = (t + χ.order) + 2 by ring,
    frame_add_two_inv, frameB_add_order cs χ hST]

lemma frame_offset_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hST : SteinbergWord cs χ) (t : ℤ) (d : ℕ)
    (hd : d < 2 * χ.order) {v : B →₀ ℝ}
    (hv : v ∈ frameB cs χ t) (hvd : v ∈ frameB cs χ (t + d)) : d = 0 := by
  by_contra hn
  by_cases hdh : d ≤ χ.order
  · have hneg : -v ∈ frameB cs χ (t + χ.order) :=
      (frameB_add_order cs χ hST t (-v)).2 (by simpa only [neg_neg] using hv)
    have he : t + (χ.order : ℤ) = (t + d) + (χ.order - d : ℕ) := by omega
    rw [he] at hneg
    have hpneg := frame_in_initial_pos cs χ hST (t + d) (χ.order - d) (by omega) hneg
    exact posSys_neg_disjoint cs χ (t + d) (frame_mem_pos cs χ (t + d) hvd) hpneg
  · have he : t + (d : ℤ) = (t + (d - χ.order : ℕ)) + χ.order := by omega
    rw [he, frameB_add_order cs χ hST] at hvd
    have hpneg := frame_in_initial_pos cs χ hST t (d - χ.order) (by omega) hvd
    exact posSys_neg_disjoint cs χ t (frame_mem_pos cs χ t hv) hpneg

/-- FR (b), THE ROOT CLOCK: a vector lies in the frames of two times only if they agree modulo `2h`. -/
theorem frameB_time_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hST : SteinbergWord cs χ) {t t' : ℤ} {v : B →₀ ℝ} (hv : v ∈ frameB cs χ t) (hv' : v ∈ frameB cs χ t') :
    (t - t') % (2 * (χ.order : ℤ)) = 0 := by
  let p : ℤ := 2 * (χ.order : ℤ)
  have hp : 0 < p := by
    have ho : 0 < χ.order := orderOf_pos (χ.prod true * χ.prod false)
    dsimp [p]
    omega
  let d : ℕ := ((t - t') % p).toNat
  have hdcast : (d : ℤ) = (t - t') % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp))
  have hd : d < 2 * χ.order := by
    have hm := Int.emod_lt_of_pos (t - t') hp
    dsimp [p] at hdcast hm
    omega
  have hperiod : Function.Periodic (frameB cs χ) p := frame_two_order cs χ hST
  have he : t = (t' + d) + ((t - t') / p) * p := by
    have hm := Int.emod_add_ediv_mul (t - t') p
    omega
  have hvd : v ∈ frameB cs χ (t' + d) := by
    have h1 : frameB cs χ (t' + d + ((t - t') / p) * p) = frameB cs χ (t' + d) :=
      hperiod.int_mul ((t - t') / p) (t' + d)
    rw [he, h1] at hv
    exact hv
  have hz := frame_offset_unique cs χ hST t' d hd hv' hvd
  dsimp [p] at hdcast
  simpa only [hz, Nat.cast_zero] using hdcast.symm

lemma frame_zero [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    frameB cs χ 0 = {v | ∃ i, χ.colour i = false ∧ v = -simpleRoot i} := by
  have hg : gT χ 0 = χ.prod false := gT_natCast χ 0
  ext v
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hc : χ.colour i = false := by simpa using hi
    exact ⟨i, hc, by rw [hg, colour_prod_simple cs χ hc]⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by simpa using hi, ?_⟩
    rw [hg, colour_prod_simple cs χ hi]

lemma frame_one [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    frameB cs χ 1 = {v | ∃ i, χ.colour i = true ∧ v = simpleRoot i} := by
  have hg : gT χ 1 = 1 := by norm_num [gT]
  ext v
  simp only [frameB, hg, F16.Glue.geometricRepresentation_one_apply]
  norm_num

lemma order_ge_two_of_frame [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hST : SteinbergWord cs χ) (t : ℤ) {v : B →₀ ℝ}
    (hv : v ∈ frameB cs χ t) : 2 ≤ χ.order := by
  have ho : 0 < χ.order := orderOf_pos (χ.prod true * χ.prod false)
  by_contra hn
  have hh : χ.order = 1 := by omega
  have hneg : -v ∈ frameB cs χ (t + 1) := by
    have h := (frameB_add_order cs χ hST t (-v)).2 (by simpa only [neg_neg] using hv)
    simpa only [hh, Nat.cast_one] using h
  obtain ⟨i, hi, rfl⟩ := hv
  obtain ⟨j, hj, he⟩ := hneg
  have he' := congrArg (CoxeterSystem.geometricRepresentation cs (gT χ t)⁻¹) he
  rw [map_neg, F16.Glue.geometricRepresentation_inv_apply_apply, gT_succ,
    F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_inv_apply_apply] at he'
  have he'' := congrArg
    (CoxeterSystem.geometricRepresentation cs (χ.prod (decide (t % 2 = 1)))) he'
  rw [map_neg, colour_prod_simple cs χ hi, neg_neg,
    ← F16.Glue.geometricRepresentation_mul_apply, colour_prod_sq,
    F16.Glue.geometricRepresentation_one_apply] at he''
  have hij := simpleRoot_inj he''
  subst j
  rw [hi, time_colour_succ] at hj
  cases decide (t % 2 = 1) <;> simp at hj

lemma Rphi_on_frame [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hST : SteinbergWord cs χ) (n : ℕ) (hn : n < χ.order)
    {v : B →₀ ℝ} (hv : v ∈ frameB cs χ (n : ℤ)) :
    Rphi χ v = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v := by
  classical
  have ho := order_ge_two_of_frame cs χ hST n hv
  have hexcl (b : ℕ) (hb : n < b) (hbd : b - n < 2 * χ.order)
      (hf : v ∈ frameB cs χ (b : ℤ)) : False := by
    have he := frameB_time_unique cs χ hST hf hv
    have hlo : 0 ≤ (b : ℤ) - n := by omega
    have hhi : (b : ℤ) - n < 2 * (χ.order : ℤ) := by omega
    rw [Int.emod_eq_of_lt hlo hhi] at he
    omega
  have hwhite : ¬∃ i, χ.colour i = false ∧ v = simpleRoot i := by
    rintro ⟨i, hi, rfl⟩
    apply hexcl χ.order hn (by omega)
    have hf : -simpleRoot i ∈ frameB cs χ 0 := by rw [frame_zero]; exact ⟨i, hi, rfl⟩
    simpa only [zero_add] using (frameB_add_order cs χ hST 0 (simpleRoot i)).2 hf
  have hblack : ¬∃ i, χ.colour i = true ∧ v = -simpleRoot i := by
    rintro ⟨i, hi, rfl⟩
    apply hexcl (χ.order + 1) (by omega) (by omega)
    have hf : simpleRoot i ∈ frameB cs χ 1 := by rw [frame_one]; exact ⟨i, hi, rfl⟩
    have hh := (frameB_add_order cs χ hST 1 (-simpleRoot i)).2 (by simpa using hf)
    convert hh using 1 <;> congr 1 <;> omega
  simp only [Rphi, if_neg hwhite, if_neg hblack]

lemma lev_add_two [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (n : ℕ) :
    lev χ (n + 2) = Rphi χ '' lev χ n := by
  have hp : (n + 2) % 2 = n % 2 := by omega
  have hq : (n + 2) / 2 = n / 2 + 1 := by omega
  unfold lev
  rw [hp, hq]
  split_ifs <;> rw [Function.iterate_succ', Set.image_image] <;> rfl

lemma frame_add_two_image [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ) :
    frameB cs χ (t + 2) =
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) '' frameB cs χ t := by
  ext v
  rw [frame_add_two_inv]
  constructor
  · intro hv
    exact ⟨_, hv, F16.Glue.geometricRepresentation_apply_inv_apply cs _ v⟩
  · rintro ⟨x, hx, rfl⟩
    simpa only [F16.Glue.geometricRepresentation_inv_apply_apply] using hx

theorem lev_eq_frameB [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hST : SteinbergWord cs χ) (t : ℕ) (ht : t ≤ χ.order + 1) :
    lev χ t = frameB cs χ (t : ℤ) := by
  induction t using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn0 : n = 0
      · subst n
        rw [Nat.cast_zero, frame_zero]
        simp [lev]
      by_cases hn1 : n = 1
      · subst n
        rw [Nat.cast_one, frame_one]
        simp [lev]
      have hn : n = (n - 2) + 2 := by omega
      rw [hn, lev_add_two, ih (n - 2) (by omega) (by omega)]
      rw [show (((n - 2) + 2 : ℕ) : ℤ) = (n - 2 : ℕ) + (2 : ℤ) by norm_cast,
        frame_add_two_image]
      apply Set.image_congr
      intro v hv
      exact Rphi_on_frame cs χ hST (n - 2) (by omega) hv

lemma colour_prod_weight [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (e : Bool) (v : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω v) =
      ω v - (if χ.colour v = e then (2 : ℝ) • simpleRoot v else 0) := by
  rw [colour_prod_apply]
  congr 1
  simp only [hω, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  simp

theorem xv_frame [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ)
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (s : ℤ) (v : B) (hv : χ.colour v = decide (s % 2 = 1)) :
    xv χ (CoxeterSystem.geometricRepresentation cs (gT χ s) (simpleRoot v)) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (gT χ s) (ω v) := by
  have hconj : (χ.prod true * χ.prod false) * gT χ s =
      gT χ s * χ.prod (decide (s % 2 = 1)) * χ.prod (decide ((s + 1) % 2 = 1)) := by
    rw [← gT_add_two, show s + 2 = (s + 1) + 1 by omega, gT_succ, gT_succ]
  have hother : χ.colour v ≠ decide ((s + 1) % 2 = 1) := by
    rw [hv, time_colour_succ]
    cases decide (s % 2 = 1) <;> decide
  have hfix : CoxeterSystem.geometricRepresentation cs
      (χ.prod (decide ((s + 1) % 2 = 1))) (ω v) = ω v := by
    rw [colour_prod_weight cs χ ω hω, if_neg hother, sub_zero]
  have hmove : CoxeterSystem.geometricRepresentation cs (χ.prod (decide (s % 2 = 1))) (ω v) =
      ω v - (2 : ℝ) • simpleRoot v := by
    rw [colour_prod_weight cs χ ω hω, if_pos hv]
  apply (F48.XApi.xv_eq_iff cs χ _ _).2
  rw [map_smul, ← F16.Glue.geometricRepresentation_mul_apply, hconj]
  rw [F16.Glue.geometricRepresentation_mul_apply, hfix,
    F16.Glue.geometricRepresentation_mul_apply, hmove, map_sub, map_smul]
  rw [smul_sub, smul_smul]
  norm_num <;> abel

/-- FR (c): `c x_b = g_(s+2) ω_v / 2` for `b = g_s α_v`, `v ∈ I(s)`. -/
theorem cox_xv_frame [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ)
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (s : ℤ) (v : B) (hv : χ.colour v = decide (s % 2 = 1)) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (xv χ (CoxeterSystem.geometricRepresentation cs (gT χ s) (simpleRoot v))) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (gT χ (s + 2)) (ω v) := by
  rw [xv_frame cs χ ω hω s v hv, map_smul, gT_add_two,
    ← F16.Glue.geometricRepresentation_mul_apply]

end LemmaFR

end HXT190
