/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step72.Lev
public import Library.ParkingComplex.Step73.RootApi

@[expose] public section

/-!
# The Gram identity of the labels for roots of near levels

HAND PROOF. Notation: `c` is the product of the two colour classes, `x_a - c x_a = a`, `y(C, a)` is
the label of `a` relative to the cluster `C`, and `f_i` is the product of the reflections in the
roots of `C` of level `i` (it is `1` above the last level). The statement is `Q(y(C, e), y(C, f)) =
Q(x_e, x_f)` for compatible `e`, `f` of the levels `p ≥ q`. The hypotheses are orthogonality
statements: `Q(x_a, b) = 0` for different roots of a cluster, for compatible roots, and for
different roots of the same level or of adjacent levels, with the level of `b` at most that of `a`.

(1) `gram_window`: apply `U_C(p + 1)` to both labels. The result is `Q(c x_e, F c x_f)` with `F =
f_(p+1) ⋯ f_(q+2)`.

(2) `block_above`: `f_(p+1)` fixes `c x_e`. `block_self`: `f_p x_e` is `c x_e` if `e ∈ C` and `x_e`
if not. So for `p ≥ q + 2` the value in (1) is `Q(z, f_(p-1) ⋯ f_(q+2) c x_f)`, where `z = x_e` if
`e ∈ C` and `z = c x_e` if not (`gram_top`). Also `Q(x_e, c x_f) = Q(x_e, x_f)`, because `c x_f =
x_f - f` and `Q(x_e, f) = 0`.

(3) `gram_of_gap_le_three`: for `p = q` and `p = q + 1` no factor acts, and `c` is an isometry. For
`p = q + 2` use (2). For `p = q + 3` the only factor is `f_(q+2)`. The root `c f` has the level `q +
2` and `x_(c f) = c x_f`, so `f_(q+2)` multiplies this vector by `c` or fixes it, as `c f` is in `C`
or not. The four cases follow from (2); if `e` and `c f` are both in `C`, they are orthogonal in the
sense of the hypothesis.

(4) `gram_of_mem_left`: if `e ∈ C`, all factors fix `x_e`. `gram_of_mem_right`: if `c f ∈ C`, then
`f_(q+2)` sends `x_(c f)` to `c x_(c f)`, and all factors of higher level fix this vector. In both
cases the value is `Q(x_e, x_f)`.

(5) `gram_gap_four_core`: let `p = q + 4`, `e ∉ C`, `c f ∉ C`. Only `f_(q+3)` acts. Suppose that
each root `a ∈ C` of level `q + 3` has `Q(x_a, f) = 0` or `Q(x_a, e) = 0`. Then its reflection fixes
`c x_f` or `c x_e`. The reflections of one level commute, so one can remove them one by one
(`pair_prod`), and the value is `Q(c x_e, c x_f) = Q(x_e, x_f)`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT91

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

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

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def ClusterPairwise [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a b : B →₀ ℝ, a ∈ C → b ∈ C → a ≠ b → ∀ p q : ℕ,
    p ≤ χ.order + 1 → q ≤ p → a ∈ lev χ p → b ∈ lev χ q → CoxeterMatrix.geometricForm M (xv χ a) b = 0

def FormXvCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ e f : B →₀ ℝ, e ∈ aPos cs → f ∈ aPos cs → Compat χ e f → ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ p →
    e ∈ lev χ p → f ∈ lev χ q → CoxeterMatrix.geometricForm M (xv χ e) f = 0

def BeltVanish [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a b : B →₀ ℝ, ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ p → p ≤ q + 1 → a ∈ lev χ p → b ∈ lev χ q → a ≠ b →
    CoxeterMatrix.geometricForm M (xv χ a) b = 0

end Inputs

section Window

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def block [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (i : ℕ) : W :=
  if i ≤ χ.order + 1 then F48.levProd χ C i else 1

noncomputable def window [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (q n : ℕ) : W :=
  ((List.range n).reverse.map (fun i => block χ C (q + 2 + i))).prod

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

lemma chainU_step [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (θ : ℕ) :
    chainU χ C (θ + 1) = block χ C (θ + 1) * chainU χ C θ := by
  classical
  rw [chainU_range, chainU_range]
  unfold block
  by_cases h : θ + 1 ≤ χ.order + 1
  · have h0 : min (χ.order + 2) (θ + 1) = θ + 1 := Nat.min_eq_right (by omega)
    have h1 : min (χ.order + 2) (θ + 1 + 1) = θ + 1 + 1 := Nat.min_eq_right (by omega)
    simp [h, h0, h1, List.range_succ, List.reverse_append]
  · have h0 : min (χ.order + 2) (θ + 1) = χ.order + 2 := Nat.min_eq_left (by omega)
    have h1 : min (χ.order + 2) (θ + 1 + 1) = χ.order + 2 := Nat.min_eq_left (by omega)
    simp [h, h0, h1]

lemma window_step [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (q n : ℕ) :
    window χ C q (n + 1) = block χ C (q + 2 + n) * window χ C q n := by
  simp [window, List.range_succ, List.reverse_append]

lemma window_bottom [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (q n : ℕ) :
    window χ C q (n + 1) = window χ C (q + 1) n * block χ C (q + 2) := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    rw [window_step, ih, window_step]
    have h : q + 2 + (n + 1) = q + 1 + 2 + n := by omega
    rw [h, mul_assoc]

lemma chainU_split [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (q n : ℕ) :
    chainU χ C (q + n + 1) = window χ C q n * chainU χ C (q + 1) := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    have h : q + (n + 1) + 1 = (q + n + 1) + 1 := by omega
    rw [h, chainU_step, ih, window_step, ← mul_assoc]
    rw [show q + n + 1 + 1 = q + 2 + n by omega]

lemma gram_window [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (q n : ℕ) (e f : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (labelY cs χ C (q + n) e) (labelY cs χ C q f) =
      CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ e))
        (CoxeterSystem.geometricRepresentation cs (window χ C q n)
          (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f))) := by
  have hp : CoxeterSystem.geometricRepresentation cs (chainU χ C (q + n + 1))
      (labelY cs χ C (q + n) e) =
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ e) := by
    unfold labelY chainV
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_apply_inv_apply]
  have hq : CoxeterSystem.geometricRepresentation cs (chainU χ C (q + n + 1))
      (labelY cs χ C q f) =
      CoxeterSystem.geometricRepresentation cs (window χ C q n)
        (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f)) := by
    rw [chainU_split, Glue.geometricRepresentation_mul_apply]
    unfold labelY chainV
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_apply_inv_apply]
  rw [← Glue.geometricForm_geometricRepresentation cs (chainU χ C (q + n + 1))
    (labelY cs χ C (q + n) e) (labelY cs χ C q f), hp, hq]

lemma inv_fix (cs : CoxeterSystem M W) (g : W) (x : B →₀ ℝ)
    (hx : CoxeterSystem.geometricRepresentation cs g x = x) :
    CoxeterSystem.geometricRepresentation cs g⁻¹ x = x := by
  calc
    _ = CoxeterSystem.geometricRepresentation cs g⁻¹
        (CoxeterSystem.geometricRepresentation cs g x) := congrArg _ hx.symm
    _ = x := Glue.geometricRepresentation_inv_apply_apply cs g x

lemma form_move (cs : CoxeterSystem M W) (g : W) (x y : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M x (CoxeterSystem.geometricRepresentation cs g y) =
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs g⁻¹ x) y := by
  rw [← Glue.geometricForm_geometricRepresentation cs g
    (CoxeterSystem.geometricRepresentation cs g⁻¹ x) y,
    Glue.geometricRepresentation_apply_inv_apply]

lemma block_fix [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (hr : ∀ a ∈ C, a ∈ roots cs) (i : ℕ) (x : B →₀ ℝ)
    (hx : ∀ a ∈ C, a ∈ lev χ i → CoxeterMatrix.geometricForm M a x = 0) :
    CoxeterSystem.geometricRepresentation cs (block χ C i) x = x := by
  classical
  unfold block
  split_ifs with hi
  · apply F48.Bw39.prod_fix_of_perp cs
    · intro a ha
      exact hr a (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1
    · intro a ha
      obtain ⟨haC, hai⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp ha)
      exact hx a haC hai
  · exact Glue.geometricRepresentation_one_apply cs x

lemma window_fix [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (q n : ℕ) (x : B →₀ ℝ)
    (hx : ∀ i < n, CoxeterSystem.geometricRepresentation cs (block χ C (q + 2 + i)) x = x) :
    CoxeterSystem.geometricRepresentation cs (window χ C q n) x = x := by
  induction n with
  | zero => simpa [window] using Glue.geometricRepresentation_one_apply cs x
  | succ n ih =>
    rw [window_step, Glue.geometricRepresentation_mul_apply,
      ih (fun i hi => hx i (by omega)), hx n (by omega)]

lemma block_self [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hBV : BeltVanish cs χ) (C : Finset (B →₀ ℝ)) (hr : ∀ a ∈ C, a ∈ roots cs)
    {e : B →₀ ℝ} {p : ℕ} (hp : p ≤ χ.order + 1) (hep : e ∈ lev χ p) :
    CoxeterSystem.geometricRepresentation cs (block χ C p) (xv χ e) =
      if e ∈ C then CoxeterSystem.geometricRepresentation cs
        (χ.prod true * χ.prod false) (xv χ e) else xv χ e := by
  classical
  by_cases heC : e ∈ C
  · rw [ite_eq_left heC, block, ite_eq_left hp]
    apply F48.Bw39.fix_xv cs χ
    · intro a ha
      exact hr a (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1
    · apply List.Pairwise.imp_of_mem _ (Finset.nodup_toList _)
      intro a b ha hb hab
      have ha' := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2
      exact hBV a b p p hp le_rfl (by omega) ha' hb' hab
    · exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨heC, hep⟩)
  · rw [ite_eq_right heC]
    apply block_fix cs χ C hr p
    intro a haC hap
    rw [Glue.geometricForm_comm (M := M)]
    exact hBV e a p p hp le_rfl (by omega) hep hap (fun h => heC (h ▸ haC))

lemma block_inv_cx [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hBV : BeltVanish cs χ) (C : Finset (B →₀ ℝ)) (hr : ∀ a ∈ C, a ∈ roots cs)
    {e : B →₀ ℝ} {p : ℕ} (hp : p ≤ χ.order + 1) (hep : e ∈ lev χ p) :
    CoxeterSystem.geometricRepresentation cs (block χ C p)⁻¹
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ e)) =
      if e ∈ C then xv χ e else
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ e) := by
  classical
  by_cases heC : e ∈ C
  · rw [ite_eq_left heC]
    have h := block_self cs χ hBV C hr hp hep
    rw [ite_eq_left heC] at h
    rw [← h, Glue.geometricRepresentation_inv_apply_apply]
  · rw [ite_eq_right heC]
    apply inv_fix cs
    apply block_fix cs χ C hr p
    intro a haC hap
    rw [F48.XApi.geometricForm_cox_xv,
      hBV a e p p hp le_rfl (by omega) hap hep (fun h => heC (h ▸ haC)), neg_zero]

lemma block_above [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hBV : BeltVanish cs χ) (C : Finset (B →₀ ℝ))
    (hr : ∀ a ∈ C, a ∈ roots cs) {e : B →₀ ℝ} {p : ℕ}
    (hp : p ≤ χ.order + 1) (hep : e ∈ lev χ p) :
    CoxeterSystem.geometricRepresentation cs (block χ C (p + 1))
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ e)) =
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ e) := by
  classical
  by_cases hi : p + 1 ≤ χ.order + 1
  · apply block_fix cs χ C hr (p + 1)
    intro a haC hai
    have hne : a ≠ e := by
      rintro rfl
      have := F72.Lev.lev_unique cs hM χ hai hep hi hp
      omega
    rw [F48.XApi.geometricForm_cox_xv, hBV a e (p + 1) p hi (by omega) le_rfl hai hep hne,
      neg_zero]
  · simp only [block, ite_eq_right hi, Glue.geometricRepresentation_one_apply]

lemma cox_mem_level [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) {f : B →₀ ℝ} {q : ℕ} (hq : q + 2 ≤ χ.order + 1)
    (hf : f ∈ lev χ q) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∈ lev χ (q + 2) := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  have hR : Rphi χ f = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f := by
    apply F44.Vert.rphi_other χ
    · rintro ⟨i, hi, he⟩
      have hm : f ∈ lev χ χ.order := by rw [(F44.top_levels cs χ hL).1]; exact ⟨i, hi, he⟩
      have := F72.Lev.lev_unique cs hM χ hf hm (by omega) (by omega)
      omega
    · rintro ⟨i, hi, he⟩
      have hm : f ∈ lev χ (χ.order + 1) := by rw [(F44.top_levels cs χ hL).2]; exact ⟨i, hi, he⟩
      have := F72.Lev.lev_unique cs hM χ hf hm (by omega) le_rfl
      omega
  have hm : (q + 2) % (χ.order + 2) = q + 2 := Nat.mod_eq_of_lt (by omega)
  rw [← hR, ← hm, ← hL.2.2 q (by omega)]
  exact ⟨f, hf, rfl⟩

lemma cluster_roots [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) : ∀ a ∈ C, a ∈ roots cs := by
  intro a ha
  exact F48.RootApi.mem_roots_of_mem_aPos cs (((CpfApi.mem_gammaC_iff χ C).mp hC.1).1 ha)

lemma form_x_cx [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (e f : B →₀ ℝ) (hz : CoxeterMatrix.geometricForm M (xv χ e) f = 0) :
    CoxeterMatrix.geometricForm M (xv χ e)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f)) =
      CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) := by
  have hc : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f) =
      xv χ f - f := by
    calc
      _ = xv χ f - (xv χ f -
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f)) := by abel
      _ = xv χ f - f := by rw [F48.XApi.xv_spec cs χ f]
  rw [hc, map_sub, hz, sub_zero]

lemma gram_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hBV : BeltVanish cs χ) (C : Finset (B →₀ ℝ))
    (hr : ∀ a ∈ C, a ∈ roots cs) {e f : B →₀ ℝ} {p q n : ℕ}
    (hp : p ≤ χ.order + 1) (hep : e ∈ lev χ p) (hpq : p = q + n + 2) :
    CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
      CoxeterMatrix.geometricForm M
        (if e ∈ C then xv χ e else
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ e))
        (CoxeterSystem.geometricRepresentation cs (window χ C q n)
          (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f))) := by
  classical
  have hw : window χ C q (n + 2) =
      block χ C (p + 1) * (block χ C p * window χ C q n) := by
    rw [window_step, window_step]
    rw [show q + 2 + (n + 1) = p + 1 by omega, show q + 2 + n = p by omega]
  rw [show p = q + (n + 2) by omega, gram_window, hw,
    Glue.geometricRepresentation_mul_apply cs (block χ C (p + 1)) (block χ C p * window χ C q n),
    form_move cs (block χ C (p + 1)),
    inv_fix cs _ _ (block_above cs hM χ hBV C hr hp hep),
    Glue.geometricRepresentation_mul_apply cs (block χ C p) (window χ C q n),
    form_move cs (block χ C p), block_inv_cx cs χ hBV C hr hp hep]

lemma commute_list_prod (g : W) (L : List W) (hc : ∀ a ∈ L, g * a = a * g) :
    g * L.prod = L.prod * g := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons, ← mul_assoc, hc a (by simp), mul_assoc,
      ih (fun b hb => hc b (List.mem_cons_of_mem a hb)), ← mul_assoc]

lemma pair_prod (cs : CoxeterSystem M W) (L : List W) (x y : B →₀ ℝ)
    (hc : ∀ a ∈ L, ∀ b ∈ L, a * b = b * a)
    (hf : ∀ a ∈ L, CoxeterSystem.geometricRepresentation cs a x = x ∨
      CoxeterSystem.geometricRepresentation cs a y = y) :
    CoxeterMatrix.geometricForm M x (CoxeterSystem.geometricRepresentation cs L.prod y) =
      CoxeterMatrix.geometricForm M x y := by
  induction L with
  | nil => simp only [List.prod_nil, Glue.geometricRepresentation_one_apply]
  | cons a L ih =>
    have hh := ih (fun b hb c hc' => hc b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc'))
      (fun b hb => hf b (List.mem_cons_of_mem a hb))
    rw [List.prod_cons]
    rcases hf a (by simp) with hx | hy
    · rw [Glue.geometricRepresentation_mul_apply, form_move, inv_fix cs a x hx]
      exact hh
    · rw [commute_list_prod a L (fun b hb => hc a (by simp) b (List.mem_cons_of_mem a hb)),
        Glue.geometricRepresentation_mul_apply, hy]
      exact hh

lemma block_core [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (hr : ∀ a ∈ C, a ∈ roots cs)
    (i : ℕ) (hi : i ≤ χ.order + 1) (e f : B →₀ ℝ)
    (hz : ∀ a ∈ C, a ∈ lev χ i →
      CoxeterMatrix.geometricForm M (xv χ a) f * CoxeterMatrix.geometricForm M (xv χ a) e = 0) :
    CoxeterMatrix.geometricForm M
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ e))
      (CoxeterSystem.geometricRepresentation cs (block χ C i)
        (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f))) =
    CoxeterMatrix.geometricForm M
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ e))
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f)) := by
  classical
  rw [block, ite_eq_left hi]
  apply pair_prod cs
  · intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have hu' := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
    have hv' := Finset.mem_filter.mp (Finset.mem_toList.mp hv)
    exact (F48.levc cs χ (F72.Rot.levelsL1_of cs hM χ) i hi u v hu'.2 hv'.2).2.eq
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    have hu' := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
    rcases mul_eq_zero.mp (hz u hu'.1 hu'.2) with hf | he
    · right
      rw [F48.RootApi.rootRefl_apply cs (hr u hu'.1), F48.XApi.geometricForm_cox_xv, hf]
      simp
    · left
      rw [F48.RootApi.rootRefl_apply cs (hr u hu'.1), F48.XApi.geometricForm_cox_xv, he]
      simp

theorem gram_of_gap_le_three [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hCP : ClusterPairwise cs χ) (hEC : FormXvCompat cs χ) (hBV : BeltVanish cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs)
    (hef : Compat χ e f) {p q : ℕ} (hp : p ≤ χ.order + 1) (hqp : q ≤ p) (hpq : p ≤ q + 3)
    (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q) :
    CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
      CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) := by
  classical
  have hr := cluster_roots cs χ C hC
  have hz := hEC e f he hf hef p q hp hqp hep hfq
  rcases (show p = q ∨ p = q + 1 ∨ p = q + 2 ∨ p = q + 3 by omega) with h0 | rfl | rfl | rfl
  · subst p
    simpa [window, Glue.geometricForm_geometricRepresentation] using gram_window cs χ C q 0 e f
  · have hw : window χ C q 1 = block χ C (q + 2) := by simp [window]
    have hfix : CoxeterSystem.geometricRepresentation cs (block χ C (q + 2))
        (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ e)) =
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ e) := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using block_above cs hM χ hBV C hr hp hep
    rw [gram_window cs χ C q 1, hw, form_move, inv_fix cs _ _ hfix,
      Glue.geometricForm_geometricRepresentation]
  · rw [gram_top cs hM χ hBV C hr (q := q) (n := 0) hp hep (show q + 2 = q + 0 + 2 by omega)]
    simp only [window, List.range_zero, List.reverse_nil, List.map_nil, List.prod_nil,
      Glue.geometricRepresentation_one_apply]
    split_ifs
    · exact form_x_cx cs χ e f hz
    · exact Glue.geometricForm_geometricRepresentation cs _ _ _
  · let F := CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f
    have hF : F ∈ lev χ (q + 2) := cox_mem_level cs hM χ (by omega) hfq
    have hbot : CoxeterSystem.geometricRepresentation cs (block χ C (q + 2))
        (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f)) =
        if F ∈ C then CoxeterSystem.geometricRepresentation cs
          (χ.prod true * χ.prod false) (xv χ F) else xv χ F := by
      simpa only [F, F48.XApi.xv_cox] using block_self cs χ hBV C hr (by omega) hF
    have hw : window χ C q 1 = block χ C (q + 2) := by simp [window]
    rw [gram_top cs hM χ hBV C hr (q := q) (n := 1) hp hep (show q + 3 = q + 1 + 2 by omega), hw, hbot]
    by_cases heC : e ∈ C <;> by_cases hFC : F ∈ C
    · rw [ite_eq_left heC, ite_eq_left hFC]
      have hne : e ≠ F := by
        rintro rfl
        have := F72.Lev.lev_unique cs hM χ hep hF hp (by omega)
        omega
      have hzero := hCP C hC e F heC hFC hne (q + 3) (q + 2) hp (by omega) hep hF
      rw [form_x_cx cs χ e F hzero, F48.XApi.xv_cox]
      exact form_x_cx cs χ e f hz
    · rw [ite_eq_left heC, ite_eq_right hFC, F48.XApi.xv_cox]
      exact form_x_cx cs χ e f hz
    · rw [ite_eq_right heC, ite_eq_left hFC, Glue.geometricForm_geometricRepresentation,
        F48.XApi.xv_cox]
      exact form_x_cx cs χ e f hz
    · rw [ite_eq_right heC, ite_eq_right hFC, F48.XApi.xv_cox,
        Glue.geometricForm_geometricRepresentation]

theorem gram_of_mem_left [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hCP : ClusterPairwise cs χ) (hEC : FormXvCompat cs χ) (hBV : BeltVanish cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs)
    (hef : Compat χ e f) {p q : ℕ} (hp : p ≤ χ.order + 1) (hqp : q + 2 ≤ p)
    (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q) (heC : e ∈ C) :
    CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
      CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) := by
  classical
  have hr := cluster_roots cs χ C hC
  have hz := hEC e f he hf hef p q hp (by omega) hep hfq
  obtain ⟨n, hn⟩ : ∃ n, p = q + n + 2 := ⟨p - q - 2, by omega⟩
  have ht := gram_top cs hM χ hBV C hr hp hep hn (f := f)
  have hfix : CoxeterSystem.geometricRepresentation cs (window χ C q n) (xv χ e) = xv χ e := by
    apply window_fix cs χ C q n
    intro i hi
    apply block_fix cs χ C hr
    intro a haC hai
    have hne : e ≠ a := by
      rintro rfl
      have := F72.Lev.lev_unique cs hM χ hep hai hp (by omega)
      omega
    rw [Glue.geometricForm_comm (M := M)]
    exact hCP C hC e a heC haC hne p (q + 2 + i) hp (by omega) hep hai
  rw [ht, ite_eq_left heC, form_move, inv_fix cs _ _ hfix]
  exact form_x_cx cs χ e f hz

theorem gram_of_mem_right [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hCP : ClusterPairwise cs χ) (hEC : FormXvCompat cs χ) (hBV : BeltVanish cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs)
    (hef : Compat χ e f) {p q : ℕ} (hp : p ≤ χ.order + 1) (hqp : q + 2 ≤ p)
    (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q)
    (hFC : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∈ C) :
    CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
      CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) := by
  classical
  have hr := cluster_roots cs χ C hC
  have hz := hEC e f he hf hef p q hp (by omega) hep hfq
  let F := CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f
  have hF : F ∈ lev χ (q + 2) := cox_mem_level cs hM χ (by omega) hfq
  obtain ⟨n, hn⟩ : ∃ n, p = q + (n + 1) := ⟨p - q - 1, by omega⟩
  have hbot : CoxeterSystem.geometricRepresentation cs (block χ C (q + 2))
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f)) =
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ F) := by
    have h := block_self cs χ hBV C hr (by omega) hF
    rw [ite_eq_left hFC] at h
    simpa only [F, F48.XApi.xv_cox] using h
  have hfix : CoxeterSystem.geometricRepresentation cs (window χ C (q + 1) n)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ F)) =
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ F) := by
    apply window_fix cs χ C (q + 1) n
    intro i hi
    by_cases hib : q + 1 + 2 + i ≤ χ.order + 1
    · apply block_fix cs χ C hr
      intro a haC hai
      have hne : a ≠ F := by
        rintro rfl
        have := F72.Lev.lev_unique cs hM χ hai hF hib (by omega)
        omega
      rw [F48.XApi.geometricForm_cox_xv,
        hCP C hC a F haC hFC hne (q + 1 + 2 + i) (q + 2) hib (by omega) hai hF,
        neg_zero]
    · simp only [block, ite_eq_right hib, Glue.geometricRepresentation_one_apply]
  rw [hn, gram_window, window_bottom,
    Glue.geometricRepresentation_mul_apply cs (window χ C (q + 1) n) (block χ C (q + 2)), hbot, hfix,
    Glue.geometricForm_geometricRepresentation]
  rw [F48.XApi.xv_cox]
  exact form_x_cx cs χ e f hz

theorem gram_gap_four_core [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hCP : ClusterPairwise cs χ) (hEC : FormXvCompat cs χ) (hBV : BeltVanish cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs)
    (hef : Compat χ e f) {p q : ℕ} (hp : p ≤ χ.order + 1) (hpq : p = q + 4)
    (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q) (heC : e ∉ C)
    (hFC : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∉ C)
    (hcore : ∀ a ∈ C, a ∈ lev χ (q + 3) →
      CoxeterMatrix.geometricForm M (xv χ a) f * CoxeterMatrix.geometricForm M (xv χ a) e = 0) :
    CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
      CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) := by
  classical
  have hr := cluster_roots cs χ C hC
  have ht := gram_top cs hM χ hBV C hr hp hep (show p = q + 2 + 2 by omega) (f := f)
  let F := CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f
  have hF : F ∈ lev χ (q + 2) := cox_mem_level cs hM χ (by omega) hfq
  have hbot : CoxeterSystem.geometricRepresentation cs (block χ C (q + 2))
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f)) =
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f) := by
    have h := block_self cs χ hBV C hr (by omega) hF
    rw [ite_eq_right hFC] at h
    simpa only [F, F48.XApi.xv_cox] using h
  have hw : window χ C q 2 = block χ C (q + 3) * block χ C (q + 2) := by
    simp [window, List.range_succ, List.reverse_append, Nat.add_assoc]
  rw [ht, ite_eq_right heC, hw,
    Glue.geometricRepresentation_mul_apply cs (block χ C (q + 3)) (block χ C (q + 2)), hbot,
    block_core cs hM χ C hr (q + 3) (by omega) e f hcore,
    Glue.geometricForm_geometricRepresentation]

end Window

end HXT91
