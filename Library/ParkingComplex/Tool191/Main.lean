/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step48.MainOpt
public import Library.ParkingComplex.Step48.RootApi
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step60.Main
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The dual roots of a cluster and the coordinates in a window

HAND PROOF. Let `C` be a cluster and let `f(l)` be the product of the reflections in the roots of `C` of level `l`. The roots of one level are
orthogonal, so `f(l)` is an involution, it changes the sign of the roots of `C` of level `l`, and it fixes the vectors orthogonal to them
(`levProd_mul_self`, `levProd_apply_mem`, `levProd_apply_orth`). The product `f(h+1) ⋯ f(0)` is the Coxeter element `c` (`clusterFactor_of_proj`, from
the library).
For a threshold `θ` the window vector `w_a` of `a ∈ C` is `a` if its level is at most `θ`, and `-c⁻¹ a` in the other case. Cut the product at `θ` and
move the upper part to the end by conjugation with `c`: `c` is then the product of the reflections in the window vectors (`jvProd_split`,
`cf0_window`). The dual root `ρ_a` is the image of `w_a` under the reflections that come after it in this product.
`window_expand`: each vector `b` equals `∑_(a ∈ C) -2 (ρ_a, c x_b) w_a`, where `x_b - c x_b = b`. Apply the factors of `c` to `x_b` one level after
the other; each level subtracts multiples of its window vectors, and the coefficients can be moved to the end of the product, where they are the
products with `ρ_a` (`level_diff`, `window_telescope`). So the `n` window vectors span the space; they are independent, and the coefficients of any
expansion are these (`window_coeff_dualRoot`). For `b = w_e` the coefficients are `δ_(ea)`, and `(ρ_a, c x_b) = -(b, x_(ρ_a))`, which gives the
orthogonality relation `2 (w_e, x_(ρ_a)) = δ_(ea)` (`orth_dualRoot`).
The rules for a change of `θ`: a dual root with level different from `θ + 1` is changed by `f(θ+1)` (`dualRoot_step`); if the level is `θ + 1`, then
`ρ_a = a` for both thresholds (`dualRoot_step_top`); and `dualRoot_wrap`, `dualRoot_wrap_top` compare the windows `h + 1` and `0` by `-c`.

FIDELITY. This is a support file. It states no printed result of the paper. `ClusterFactor`, `LevOrth` and `LevPart` (the factorization of `c`, the
orthogonality in a level, the uniqueness of the level) are explicit hypotheses of the window theorems. The steps on lists of levels are by induction
and by cases.
-/

namespace HXT191

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

end Witness

section Chain

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def chainU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))).map (F48.levProd χ C)).prod

end Chain

section Inputs2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- NAMED HYPOTHESIS, CLASSICAL (the cluster complex is pure: Fomin-Zelevinsky, Fomin-Reading): every
cluster has `|B|` elements. -/
def ClusterPure [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → C.card = Fintype.card B

end Inputs2

section Window

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def winLift [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) :
    B →₀ ℝ :=
  if levIdx χ a ≤ θ then a
  else -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) a

end Window

section DualRoot

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def levRange [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun l => decide (i < l ∧ l ≤ j))).map (F48.levProd χ C)).prod

/-- (`ρ_a^(θ) = s_(w_n) ⋯ s_(w_(p+1)) w_p`, level form of 2.2).  THE DUAL ROOT of `a ∈ C` in the window
`θ`: for `k_a ≤ θ` (`a` in the window, time `k_a`) the later lifts are the roots of `C` of levels `k_a < l ≤ θ`:
`ρ = U_> a`; for `k_a > θ` (`a` lifted to `-c⁻¹ a`, time `k_a - (h+2)`) the later lifts are `-c⁻¹ e`, `k_e > k_a`, then
all of `U(θ)`: `ρ = U(θ) c⁻¹ Λ_> c (-c⁻¹ a) = -U(θ) c⁻¹ Λ_> a`. -/
noncomputable def dualRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ : ℕ)
    (a : B →₀ ℝ) : B →₀ ℝ :=
  if levIdx χ a ≤ θ then CoxeterSystem.geometricRepresentation cs (levRange χ C (levIdx χ a) θ) a
  else -CoxeterSystem.geometricRepresentation cs
    (chainU χ C θ * (χ.prod true * χ.prod false)⁻¹ * levRange χ C (levIdx χ a) (χ.order + 1)) a

def LevOrth [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ l : ℕ, l ≤ χ.order + 1 → ∀ e ∈ lev χ l, ∀ f ∈ lev χ l, e ≠ f → F16.CoxeterMatrix.geometricForm M e f = 0

def LevPart [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ {a : B →₀ ℝ} (_ha : a ∈ aPos cs), levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a)) ∧
    ∀ {a : B →₀ ℝ} {p : ℕ} (_hp : p ≤ χ.order + 1) (_ha : a ∈ lev χ p), levIdx χ a = p

def ClusterFactor [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → F48.jvProd χ C = χ.prod true * χ.prod false

end DualRoot

section LemmaWF

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private lemma listProd_append {G : Type} [Group G] (l₁ l₂ : List G) :
    (l₁ ++ l₂).prod = l₁.prod * l₂.prod := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih, mul_assoc]

private lemma range_add_split (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun i => i + a) := by
  induction b with
  | zero => rw [Nat.add_zero, List.range_zero, List.map_nil, List.append_nil]
  | succ b ih =>
    calc
      List.range (a + Nat.succ b) = List.range (Nat.succ (a + b)) := by rw [Nat.add_succ]
      _ = List.range (a + b) ++ [a + b] := List.range_succ
      _ = (List.range a ++ (List.range b).map (fun i => i + a)) ++ [a + b] := by rw [ih]
      _ = List.range a ++ ((List.range b).map (fun i => i + a) ++ [a + b]) := by rw [List.append_assoc]
      _ = List.range a ++ ((List.range b).map (fun i => i + a) ++ [b + a]) := by
        simp [Nat.add_comm a b]
      _ = List.range a ++ ((List.range b ++ [b]).map (fun i => i + a)) := by
        rw [List.map_append, List.map_singleton]
      _ = List.range a ++ (List.range (Nat.succ b)).map (fun i => i + a) := by rw [← List.range_succ]

private lemma not_bool_of_false {b : Bool} (h : b = false) : ¬ b := by
  rw [h]
  exact Bool.false_ne_true

private lemma filter_left_of_part {p : ℕ → Bool} {xs ys : List ℕ}
    (hx : ∀ x ∈ xs, p x = true) (hy : ∀ y ∈ ys, p y = false) :
    (xs ++ ys).filter p = xs := by
  induction xs with
  | nil =>
    rw [List.nil_append]
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.filter_cons_of_neg (not_bool_of_false (hy y (by simp)))]
      exact ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
  | cons x xs ih =>
    rw [List.cons_append, List.filter_cons_of_pos (by simpa using hx x (by simp))]
    congr 1
    exact ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))

private lemma filter_right_of_part {p : ℕ → Bool} {xs ys : List ℕ}
    (hx : ∀ x ∈ xs, p x = false) (hy : ∀ y ∈ ys, p y = true) :
    (xs ++ ys).filter p = ys := by
  induction xs with
  | nil =>
    rw [List.nil_append]
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.filter_cons_of_pos (by simpa using hy y (by simp))]
      congr 1
      exact ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
  | cons x xs ih =>
    rw [List.cons_append, List.filter_cons_of_neg (not_bool_of_false (hx x (by simp)))]
    exact ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))

private lemma revRange_parts (h θ : ℕ) (hθ : θ ≤ h + 1) :
    (List.range (h + 2)).reverse =
        ((List.range ((h + 1) - θ)).map (fun i => i + (θ + 1))).reverse ++
          (List.range (θ + 1)).reverse ∧
      ((List.range (h + 2)).reverse).filter (fun l => decide (θ < l)) =
        ((List.range ((h + 1) - θ)).map (fun i => i + (θ + 1))).reverse ∧
      ((List.range (h + 2)).reverse).filter (fun l => decide (l ≤ θ)) =
        (List.range (θ + 1)).reverse ∧
      ((List.range (h + 2)).reverse).filter (fun l => decide (θ < l ∧ l ≤ h + 1)) =
        ((List.range ((h + 1) - θ)).map (fun i => i + (θ + 1))).reverse := by
  set L := (List.range (h + 2)).reverse
  set hi := ((List.range ((h + 1) - θ)).map (fun i => i + (θ + 1))).reverse
  set lo := (List.range (θ + 1)).reverse
  have hsum : (θ + 1) + ((h + 1) - θ) = h + 2 := by omega
  have hrange : List.range (h + 2) =
      List.range (θ + 1) ++ (List.range ((h + 1) - θ)).map (fun i => i + (θ + 1)) := by
    simpa [hsum] using range_add_split (θ + 1) ((h + 1) - θ)
  have hL : L = hi ++ lo := by
    dsimp [L, hi, lo]
    simpa [List.reverse_append] using congrArg List.reverse hrange
  have hhi_gt : ∀ l ∈ hi, θ < l := by
    intro l hl
    dsimp [hi] at hl
    rw [List.mem_reverse, List.mem_map] at hl
    obtain ⟨i, hiR, rfl⟩ := hl
    rw [List.mem_range] at hiR
    omega
  have hhi_le : ∀ l ∈ hi, l ≤ h + 1 := by
    intro l hl
    dsimp [hi] at hl
    rw [List.mem_reverse, List.mem_map] at hl
    obtain ⟨i, hiR, rfl⟩ := hl
    rw [List.mem_range] at hiR
    omega
  have hlo_le : ∀ l ∈ lo, l ≤ θ := by
    intro l hl
    dsimp [lo] at hl
    rw [List.mem_reverse, List.mem_range] at hl
    omega
  have hhi_pos : ∀ l ∈ hi, decide (θ < l) = true := fun l hl => decide_eq_true (hhi_gt l hl)
  have hlo_neg : ∀ l ∈ lo, decide (θ < l) = false := by
    intro l hl
    exact decide_eq_false (by
      have := hlo_le l hl
      omega)
  have hlo_pos : ∀ l ∈ lo, decide (l ≤ θ) = true := fun l hl => decide_eq_true (hlo_le l hl)
  have hhi_le_neg : ∀ l ∈ hi, decide (l ≤ θ) = false := by
    intro l hl
    exact decide_eq_false (by
      have := hhi_gt l hl
      omega)
  have hhi_and : ∀ l ∈ hi, decide (θ < l ∧ l ≤ h + 1) = true :=
    fun l hl => decide_eq_true ⟨hhi_gt l hl, hhi_le l hl⟩
  have hlo_and : ∀ l ∈ lo, decide (θ < l ∧ l ≤ h + 1) = false := by
    intro l hl
    exact decide_eq_false (by
      have := hlo_le l hl
      omega)
  refine ⟨hL, ?_, ?_, ?_⟩
  · simpa [hL] using filter_left_of_part hhi_pos hlo_neg
  · simpa [hL] using filter_right_of_part hhi_le_neg hlo_pos
  · simpa [hL] using filter_left_of_part hhi_and hlo_and

theorem clusterPure_of_gamma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ClusterPure χ := by
  intro C hC
  obtain ⟨hmem, hmax⟩ := hC
  obtain ⟨_, g, hg, hsub, hcard⟩ := F60.gamma_pure cs χ C hmem
  have hEq : C = g := hmax g hg hsub
  simpa [hEq] using hcard

theorem clusterFactor_of_proj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) : ClusterFactor cs χ := by
  intro C hC
  have hL : F48.LevelsL1 χ := F44.OptApi.levelsL1_at cs hM χ
  have hC1 : F48.CompatC1 χ := by
    simpa [F48.CompatC1] using F49.compat_c1 cs χ
  have hgj : F48.gammaJV χ = gammaC χ := F48.gammaJV_eq cs hM χ hL hC1
  have hmem : C ∈ F48.gammaJV χ := by
    rw [hgj]
    exact hC.1
  have hcard : C.card = Fintype.card B := clusterPure_of_gamma cs χ C hC
  exact ((F48.facet cs χ C hmem).2).mp hcard

/-- JV's product splits at every threshold `θ ≤ h + 1`: `f(h+1) ⋯ f(0) = Λ(θ) U(θ)`. -/
theorem jvProd_split [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ : ℕ)
    (hθ : θ ≤ χ.order + 1) :
    F48.jvProd χ C = levRange χ C θ (χ.order + 1) * chainU χ C θ := by
  unfold F48.jvProd levRange chainU
  obtain ⟨hL, -, hlo, hhi⟩ := revRange_parts χ.order θ hθ
  have hmap : ((List.range (χ.order + 2)).reverse).map (F48.levProd χ C) =
      ((((List.range (χ.order + 2)).reverse).filter (fun l => decide (θ < l ∧ l ≤ χ.order + 1))).map
          (F48.levProd χ C)) ++
        ((((List.range (χ.order + 2)).reverse).filter (fun l => decide (l ≤ θ))).map (F48.levProd χ C)) := by
    rw [hhi, hlo]
    simpa [List.map_append] using congrArg (List.map (F48.levProd χ C)) hL
  rw [hmap, listProd_append]

/-- (CF0) for the window `θ`: `U(θ) (c⁻¹ Λ(θ) c) = c` (the lifted reflections are `c⁻¹ t_e c`). -/
theorem cf0_window [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hCF : ClusterFactor cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ : ℕ) (hθ : θ ≤ χ.order + 1) :
    chainU χ C θ * ((χ.prod true * χ.prod false)⁻¹ * levRange χ C θ (χ.order + 1) *
      (χ.prod true * χ.prod false)) = χ.prod true * χ.prod false := by
  have hc : levRange χ C θ (χ.order + 1) * chainU χ C θ =
      χ.prod true * χ.prod false := by
    rw [← jvProd_split χ C θ hθ]
    exact hCF C hC
  set c := χ.prod true * χ.prod false
  set Λ := levRange χ C θ (χ.order + 1)
  set U := chainU χ C θ
  have hU : U = Λ⁻¹ * c := by
    have hmul : Λ * U = c := hc
    calc
      U = Λ⁻¹ * (Λ * U) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
      _ = Λ⁻¹ * c := by rw [hmul]
  calc
    U * (c⁻¹ * Λ * c) = (Λ⁻¹ * c) * (c⁻¹ * (Λ * c)) := by rw [hU, mul_assoc c⁻¹]
    _ = Λ⁻¹ * (c * (c⁻¹ * (Λ * c))) := by rw [mul_assoc]
    _ = Λ⁻¹ * ((c * c⁻¹) * (Λ * c)) := by
      have hinner : c * (c⁻¹ * (Λ * c)) = (c * c⁻¹) * (Λ * c) := by rw [← mul_assoc]
      rw [hinner]
    _ = Λ⁻¹ * (1 * (Λ * c)) := by rw [mul_inv_cancel]
    _ = Λ⁻¹ * (Λ * c) := by rw [one_mul]
    _ = (Λ⁻¹ * Λ) * c := by rw [← mul_assoc]
    _ = 1 * c := by rw [inv_mul_cancel]
    _ = c := one_mul c

private lemma mem_aPos_of_isCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    {χ : Bicolouring cs} {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a : B →₀ ℝ} (ha : a ∈ C) :
    a ∈ aPos cs := by
  exact ((F16.CpfApi.mem_gammaC_iff χ C).1 hC.1).1 ha

private lemma mul_prod_comm {G : Type} [Group G] (a : G) (t : List G)
    (h : ∀ g ∈ t, a * g = g * a) : a * t.prod = t.prod * a := by
  induction t with
  | nil => simp
  | cons b t ih =>
    rw [List.prod_cons, ← mul_assoc, h b (by simp), mul_assoc, ih (fun g hg => h g (List.mem_cons_of_mem _ hg)),
      ← mul_assoc]

private lemma prod_mul_self_of_comm {G : Type} [Group G] (l : List G)
    (hinv : ∀ g ∈ l, g * g = 1) (hcomm : ∀ g ∈ l, ∀ k ∈ l, g * k = k * g) :
    l.prod * l.prod = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hcom : a * t.prod = t.prod * a :=
      mul_prod_comm a t (fun g hg => hcomm a (by simp) g (List.mem_cons_of_mem _ hg))
    have hstep : (a * t.prod) * (a * t.prod) = (a * a) * (t.prod * t.prod) := by
      calc
        (a * t.prod) * (a * t.prod) = a * ((t.prod * a) * t.prod) := by simp only [mul_assoc]
        _ = a * ((a * t.prod) * t.prod) := by rw [← hcom]
        _ = (a * a) * (t.prod * t.prod) := by simp only [mul_assoc]
    rw [List.prod_cons, hstep, hinv a (by simp), one_mul]
    exact ih (fun g hg => hinv g (List.mem_cons_of_mem _ hg))
      (fun g hg k hk => hcomm g (List.mem_cons_of_mem _ hg) k (List.mem_cons_of_mem _ hk))

private lemma geom_prod_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (l : List (B →₀ ℝ)) (v : B →₀ ℝ)
    (hroot : ∀ e ∈ l, e ∈ roots cs)
    (horth : ∀ e ∈ l, F16.CoxeterMatrix.geometricForm M e v = 0) :
    CoxeterSystem.geometricRepresentation cs ((l.map (rootRefl cs)).prod) v = v := by
  induction l with
  | nil => simp [F16.Glue.geometricRepresentation_one_apply]
  | cons e t ih =>
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply,
      ih (fun f hf => hroot f (List.mem_cons_of_mem _ hf))
        (fun f hf => horth f (List.mem_cons_of_mem _ hf)),
      F48.RootApi.rootRefl_apply cs (hroot e (by simp)), horth e (by simp), mul_zero, zero_smul, sub_zero]

private lemma sub_two_self (a : B →₀ ℝ) : a - ((2 : ℝ) * 1) • a = -a := by
  rw [mul_one, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]

private lemma geom_prod_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (l : List (B →₀ ℝ))
    (a : B →₀ ℝ) (hroot : ∀ e ∈ l, e ∈ roots cs) (ha : a ∈ l) (hnd : l.Nodup)
    (horth : ∀ e ∈ l, e ≠ a → F16.CoxeterMatrix.geometricForm M e a = 0) :
    CoxeterSystem.geometricRepresentation cs ((l.map (rootRefl cs)).prod) a = -a := by
  induction l with
  | nil => cases ha
  | cons e t ih =>
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply]
    have hnd' : e ∉ t ∧ t.Nodup := List.nodup_cons.mp hnd
    by_cases hea : e = a
    · subst hea
      have hfix : CoxeterSystem.geometricRepresentation cs ((t.map (rootRefl cs)).prod) e = e :=
        geom_prod_fix cs t e (fun f hf => hroot f (List.mem_cons_of_mem _ hf))
          (fun f hf => horth f (List.mem_cons_of_mem _ hf) (by
            intro hfa
            exact hnd'.1 (hfa ▸ hf)))
      rw [hfix, F48.RootApi.rootRefl_apply cs (hroot e (by simp)),
        F48.RootApi.geometricForm_root_self cs (hroot e (by simp)), sub_two_self]
    · have hmem : a ∈ t := by
        rcases List.mem_cons.mp ha with h | h
        · exact (hea h.symm).elim
        · exact h
      have htail := ih (fun f hf => hroot f (List.mem_cons_of_mem _ hf)) hmem hnd'.2
        (fun f hf hfa => horth f (List.mem_cons_of_mem _ hf) hfa)
      rw [htail]
      have hneg : CoxeterSystem.geometricRepresentation cs (rootRefl cs e) (-a) =
          -CoxeterSystem.geometricRepresentation cs (rootRefl cs e) a :=
        (LinearMap.map_neg (CoxeterSystem.geometricRepresentation cs (rootRefl cs e)) a)
      rw [hneg, F48.RootApi.rootRefl_apply cs (hroot e (by simp)), horth e (by simp) hea,
        mul_zero, zero_smul, sub_zero]

/-- The level products of a cluster are involutions. -/
theorem levProd_mul_self [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hLO : LevOrth cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (l : ℕ) (hl : l ≤ χ.order + 1) :
    F48.levProd χ C l * F48.levProd χ C l = 1 := by
  classical
  unfold F48.levProd
  apply prod_mul_self_of_comm
  · intro g hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact F48.RootApi.rootRefl_mul_self cs
      (F48.RootApi.mem_roots_of_mem_aPos cs (mem_aPos_of_isCluster hC
        ((Finset.mem_filter.mp (Finset.mem_toList.mp he)).1)))
  · intro g hg k hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hk
    by_cases hef : e = f
    · subst hef
      rfl
    · have heF := Finset.mem_filter.mp (Finset.mem_toList.mp he)
      have hfF := Finset.mem_filter.mp (Finset.mem_toList.mp hf)
      have hform := hLO l hl e heF.2 f hfF.2 hef
      exact (F48.RootApi.commute_rootRefl_of_orthogonal cs
          (F48.RootApi.mem_roots_of_mem_aPos cs (mem_aPos_of_isCluster hC heF.1))
          (F48.RootApi.mem_roots_of_mem_aPos cs (mem_aPos_of_isCluster hC hfF.1)) hform).eq

/-- `f(l)` negates the roots of `C` of level `l`. -/
theorem levProd_apply_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hLO : LevOrth cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (l : ℕ) (hl : l ≤ χ.order + 1)
    (a : B →₀ ℝ) (ha : a ∈ C) (hal : a ∈ lev χ l) :
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) a = -a := by
  classical
  unfold F48.levProd
  apply geom_prod_neg cs _ a
  · intro e he
    have heF := Finset.mem_filter.mp (Finset.mem_toList.mp he)
    exact F48.RootApi.mem_roots_of_mem_aPos cs (mem_aPos_of_isCluster hC heF.1)
  · exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨ha, hal⟩)
  · exact Finset.nodup_toList _
  · intro e he hne
    have heF := Finset.mem_filter.mp (Finset.mem_toList.mp he)
    exact hLO l hl e heF.2 a hal hne

/-- `f(l)` fixes every vector orthogonal to the roots of `C` of level `l`. -/
theorem levProd_apply_orth [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (l : ℕ) (v : B →₀ ℝ)
    (hv : ∀ e ∈ C, e ∈ lev χ l → F16.CoxeterMatrix.geometricForm M e v = 0) :
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) v = v := by
  classical
  unfold F48.levProd
  apply geom_prod_fix cs _ v
  · intro e he
    have heF := Finset.mem_filter.mp (Finset.mem_toList.mp he)
    exact F48.RootApi.mem_roots_of_mem_aPos cs (mem_aPos_of_isCluster hC heF.1)
  · intro e he
    have heF := Finset.mem_filter.mp (Finset.mem_toList.mp he)
    exact hv e heF.1 heF.2

private lemma range_zero_cons (m : ℕ) :
    List.range (m + 1) = 0 :: (List.range m).map (fun i => i + 1) := by
  exact List.range_succ_eq_map

private lemma revMap_last (n a : ℕ) (hn : 0 < n) :
    ((List.range n).map (fun i => i + a)).reverse =
      ((List.range (n - 1)).map (fun i => i + (a + 1))).reverse ++ [a] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hf : ((fun i : ℕ => i + a) ∘ (fun i => i + 1)) = (fun i => i + (a + 1)) := by
    funext i
    simp only [Function.comp_apply]
    omega
  rw [Nat.add_sub_cancel, range_zero_cons m, List.map_cons, List.map_map, hf, List.reverse_cons,
    Nat.zero_add]

private lemma filter_skip_all {p : ℕ → Bool} {xs ys : List ℕ}
    (hxs : ∀ x ∈ xs, p x = false) : (xs ++ ys).filter p = ys.filter p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.filter_cons_of_neg (not_bool_of_false (hxs x (by simp)))]
    exact ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))

private lemma filter_skip_cons {p : ℕ → Bool} {xs ys : List ℕ} {a : ℕ}
    (hxs : ∀ x ∈ xs, p x = false) (ha : p a = true) :
    (xs ++ a :: ys).filter p = a :: ys.filter p := by
  induction xs with
  | nil =>
    rw [List.nil_append, List.filter_cons_of_pos (by simpa using ha)]
  | cons x xs ih =>
    rw [List.cons_append, List.filter_cons_of_neg (not_bool_of_false (hxs x (by simp)))]
    exact ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))

private lemma filter_all_pos {p : ℕ → Bool} {xs : List ℕ} (h : ∀ x ∈ xs, p x = true) :
    xs.filter p = xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons_of_pos (by simpa using h x (by simp))]
    congr 1
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

private lemma filter_false_nil {p : ℕ → Bool} (xs : List ℕ) (h : ∀ x ∈ xs, p x = false) :
    xs.filter p = [] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons_of_neg (not_bool_of_false (h x (by simp)))]
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

private lemma filter_congr {p q : ℕ → Bool} {xs : List ℕ} (h : ∀ x ∈ xs, p x = q x) :
    xs.filter p = xs.filter q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : p x = q x := h x (by simp)
    cases hp : p x
    · have hq : q x = false := by rw [← hx, hp]
      rw [List.filter_cons_of_neg (not_bool_of_false hp),
        List.filter_cons_of_neg (not_bool_of_false hq)]
      exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    · have hq : q x = true := by rw [← hx, hp]
      rw [List.filter_cons_of_pos (by simpa using hp), List.filter_cons_of_pos (by simpa using hq)]
      congr 1
      exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- The reversed level list splits as the levels above `θ + 1`, then `θ + 1`, then the levels `≤ θ`. -/
private lemma window_split (h θ : ℕ) (hθ : θ + 1 ≤ h + 1) :
    (List.range (h + 2)).reverse =
        ((List.range (((h + 1) - θ) - 1)).map (fun i => i + (θ + 2))).reverse ++
          (θ + 1) :: (List.range (θ + 1)).reverse ∧
      (∀ l ∈ ((List.range (((h + 1) - θ) - 1)).map (fun i => i + (θ + 2))).reverse,
        θ + 1 < l ∧ l ≤ h + 1) ∧
      (∀ l ∈ (List.range (θ + 1)).reverse, l ≤ θ) := by
  have hle : θ ≤ h + 1 := by omega
  obtain ⟨hL, -, -, -⟩ := revRange_parts h θ hle
  have hhi := revMap_last ((h + 1) - θ) (θ + 1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · calc
      (List.range (h + 2)).reverse =
          ((List.range ((h + 1) - θ)).map (fun i => i + (θ + 1))).reverse ++
            (List.range (θ + 1)).reverse := hL
      _ = (((List.range (((h + 1) - θ) - 1)).map (fun i => i + (θ + 2))).reverse ++ [θ + 1]) ++
            (List.range (θ + 1)).reverse := by rw [hhi]
      _ = ((List.range (((h + 1) - θ) - 1)).map (fun i => i + (θ + 2))).reverse ++
            (θ + 1) :: (List.range (θ + 1)).reverse := by rw [List.append_assoc, List.singleton_append]
  · intro l hl
    rw [List.mem_reverse, List.mem_map] at hl
    obtain ⟨i, hiR, rfl⟩ := hl
    rw [List.mem_range] at hiR
    exact ⟨by omega, by omega⟩
  · intro l hl
    rw [List.mem_reverse, List.mem_range] at hl
    omega

private lemma chainU_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (θ : ℕ) (hθ : θ + 1 ≤ χ.order + 1) :
    chainU χ C (θ + 1) = F48.levProd χ C (θ + 1) * chainU χ C θ := by
  unfold chainU
  obtain ⟨hL, hfront, hlo⟩ := window_split χ.order θ hθ
  set L := (List.range (χ.order + 2)).reverse
  set front := ((List.range (((χ.order + 1) - θ) - 1)).map (fun i => i + (θ + 2))).reverse
  set lo := (List.range (θ + 1)).reverse
  have hL' : L = front ++ (θ + 1) :: lo := by simpa [L, front, lo] using hL
  have hfront_hi : ∀ l ∈ front, θ + 1 < l := fun l hl => (hfront l (by simpa [front] using hl)).1
  have hlo_le : ∀ l ∈ lo, l ≤ θ := fun l hl => hlo l (by simpa [lo] using hl)
  have hhigh : L.filter (fun l => decide (l ≤ θ + 1)) = (θ + 1) :: lo := by
    rw [hL']
    have hfront_neg : ∀ l ∈ front, decide (l ≤ θ + 1) = false := fun l hl =>
      decide_eq_false (by have := hfront_hi l hl; omega)
    have hlo_pos : ∀ l ∈ lo, decide (l ≤ θ + 1) = true := fun l hl =>
      decide_eq_true (by have := hlo_le l hl; omega)
    rw [filter_skip_cons hfront_neg (decide_eq_true (Nat.le_refl (θ + 1)))]
    congr 1
    exact filter_all_pos hlo_pos
  have hlow : L.filter (fun l => decide (l ≤ θ)) = lo := by
    rw [hL']
    have hfront_neg : ∀ l ∈ front, decide (l ≤ θ) = false := fun l hl =>
      decide_eq_false (by have := hfront_hi l hl; omega)
    rw [filter_skip_all hfront_neg]
    rw [List.filter_cons_of_neg (p := fun l => decide (l ≤ θ))
      (not_bool_of_false (decide_eq_false (by omega : ¬ θ + 1 ≤ θ)))]
    exact filter_all_pos (fun l hl => decide_eq_true (hlo_le l hl))
  rw [hhigh, hlow]
  simp only [List.map_cons, List.prod_cons]

private lemma levRange_succ_left [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (k θ : ℕ) (hk : k ≤ θ) (hθ : θ + 1 ≤ χ.order + 1) :
    levRange χ C k (θ + 1) = F48.levProd χ C (θ + 1) * levRange χ C k θ := by
  unfold levRange
  obtain ⟨hL, hfront, hlo⟩ := window_split χ.order θ hθ
  set L := (List.range (χ.order + 2)).reverse
  set front := ((List.range (((χ.order + 1) - θ) - 1)).map (fun i => i + (θ + 2))).reverse
  set lo := (List.range (θ + 1)).reverse
  have hL' : L = front ++ (θ + 1) :: lo := by simpa [L, front, lo] using hL
  have hfront_hi : ∀ l ∈ front, θ + 1 < l := fun l hl => (hfront l (by simpa [front] using hl)).1
  have hlo_le : ∀ l ∈ lo, l ≤ θ := fun l hl => hlo l (by simpa [lo] using hl)
  have hP : L.filter (fun l => decide (k < l ∧ l ≤ θ + 1)) =
      (θ + 1) :: lo.filter (fun l => decide (k < l ∧ l ≤ θ)) := by
    rw [hL']
    have hfront_neg : ∀ l ∈ front, decide (k < l ∧ l ≤ θ + 1) = false := fun l hl =>
      decide_eq_false (by have := hfront_hi l hl; omega)
    rw [filter_skip_cons hfront_neg (decide_eq_true ⟨by omega, Nat.le_refl (θ + 1)⟩)]
    congr 1
    refine filter_congr ?_
    intro l hl
    by_cases hklt : k < l
    · rw [decide_eq_true ⟨hklt, by have := hlo_le l hl; omega⟩,
        decide_eq_true ⟨hklt, hlo_le l hl⟩]
    · rw [decide_eq_false (by intro h; exact hklt h.1), decide_eq_false (by intro h; exact hklt h.1)]
  have hQ : L.filter (fun l => decide (k < l ∧ l ≤ θ)) =
      lo.filter (fun l => decide (k < l ∧ l ≤ θ)) := by
    rw [hL']
    have hfront_neg : ∀ l ∈ front, decide (k < l ∧ l ≤ θ) = false := fun l hl =>
      decide_eq_false (by have := hfront_hi l hl; omega)
    rw [filter_skip_all hfront_neg,
      List.filter_cons_of_neg (p := fun l => decide (k < l ∧ l ≤ θ))
        (not_bool_of_false (decide_eq_false (by intro h; omega)))]
  rw [hP, hQ]
  simp only [List.map_cons, List.prod_cons]

private lemma levRange_succ_right [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (θ : ℕ) (hθ : θ + 1 ≤ χ.order + 1) :
    levRange χ C θ (χ.order + 1) =
      levRange χ C (θ + 1) (χ.order + 1) * F48.levProd χ C (θ + 1) := by
  unfold levRange
  obtain ⟨hL, hfront, hlo⟩ := window_split χ.order θ hθ
  set L := (List.range (χ.order + 2)).reverse
  set front := ((List.range (((χ.order + 1) - θ) - 1)).map (fun i => i + (θ + 2))).reverse
  set lo := (List.range (θ + 1)).reverse
  have hL' : L = front ++ (θ + 1) :: lo := by simpa [L, front, lo] using hL
  have hfrontB : ∀ l ∈ front, θ + 1 < l ∧ l ≤ χ.order + 1 :=
    fun l hl => hfront l (by simpa [front] using hl)
  have hlo_le : ∀ l ∈ lo, l ≤ θ := fun l hl => hlo l (by simpa [lo] using hl)
  have hhigh : L.filter (fun l => decide (θ + 1 < l ∧ l ≤ χ.order + 1)) = front := by
    rw [hL']
    have hfront_pos : ∀ l ∈ front, decide (θ + 1 < l ∧ l ≤ χ.order + 1) = true := fun l hl =>
      decide_eq_true (hfrontB l hl)
    have hrest_neg : ∀ l ∈ (θ + 1) :: lo, decide (θ + 1 < l ∧ l ≤ χ.order + 1) = false := by
      intro l hl
      rw [List.mem_cons] at hl
      exact decide_eq_false (by
        cases hl with
        | inl he =>
          subst he
          omega
        | inr hloM =>
          have := hlo_le l hloM
          omega)
    simpa using filter_left_of_part hfront_pos hrest_neg
  have hlow : L.filter (fun l => decide (θ < l ∧ l ≤ χ.order + 1)) = front ++ [θ + 1] := by
    have hxs : ∀ x ∈ front ++ [θ + 1], decide (θ < x ∧ x ≤ χ.order + 1) = true := by
      intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      cases hx with
      | inl hf =>
        have hb := hfrontB x hf
        exact decide_eq_true ⟨by omega, hb.2⟩
      | inr he =>
        subst he
        exact decide_eq_true ⟨by omega, hθ⟩
    have hys : ∀ y ∈ lo, decide (θ < y ∧ y ≤ χ.order + 1) = false := fun y hy =>
      decide_eq_false (by have := hlo_le y hy; omega)
    have hassoc : L = (front ++ [θ + 1]) ++ lo := by rw [hL', List.append_assoc, List.singleton_append]
    simpa [hassoc] using filter_left_of_part hxs hys
  rw [hlow, hhigh, List.map_append, listProd_append, List.map_singleton]
  simp [List.prod_cons, List.prod_nil]

private lemma levRange_same [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (i : ℕ) : levRange χ C i i = 1 := by
  unfold levRange
  have hnil : ((List.range (χ.order + 2)).reverse).filter (fun l => decide (i < l ∧ l ≤ i)) = [] :=
    filter_false_nil _ (fun l _ => decide_eq_false (by intro h; omega))
  rw [hnil]
  simp

private lemma chainU_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) : chainU χ C 0 = F48.levProd χ C 0 := by
  unfold chainU
  have hθ : 0 + 1 ≤ χ.order + 1 := by omega
  obtain ⟨hL, hfront, hlo⟩ := window_split χ.order 0 hθ
  set L := (List.range (χ.order + 2)).reverse
  set front := ((List.range (((χ.order + 1) - 0) - 1)).map (fun i => i + 2)).reverse
  set lo := (List.range 1).reverse
  have hL' : L = front ++ 1 :: lo := by simpa [L, front, lo] using hL
  have hfront_hi : ∀ l ∈ front, 1 < l := fun l hl => (hfront l (by simpa [front] using hl)).1
  have hfilt : L.filter (fun l => decide (l ≤ 0)) = lo := by
    rw [hL']
    have hfront_neg : ∀ l ∈ front, decide (l ≤ 0) = false := fun l hl =>
      decide_eq_false (by have := hfront_hi l hl; omega)
    rw [filter_skip_all hfront_neg]
    rw [List.filter_cons_of_neg (p := fun l => decide (l ≤ 0))
      (not_bool_of_false (decide_eq_false (by omega : ¬ 1 ≤ 0)))]
    exact filter_all_pos (fun l hl => decide_eq_true (hlo l (by simpa [lo] using hl)))
  have hlo1 : lo = [0] := by simp [lo, List.range_succ, List.range_zero]
  rw [hfilt, hlo1]
  simp [List.map_cons, List.prod_cons, List.prod_nil]

private lemma mem_lev_of_levIdx_ne_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (a : B →₀ ℝ) (h : levIdx χ a ≠ 0) :
    levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a) := by
  classical
  by_cases hex : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i
  · have hidx : levIdx χ a = Nat.find hex := by
      unfold levIdx
      rw [dif_pos hex]
    rw [hidx]
    exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2⟩
  · have hidx : levIdx χ a = 0 := by
      unfold levIdx
      rw [dif_neg hex]
    exact (h hidx).elim

/-- (STEP), `a` not on top of `W_(θ+1)`: `ρ_a^(θ+1) = f(θ+1) ρ_a^(θ)` (i.e. `ρ_a^(θ) = r_S ρ_a^(θ+1)`, `S` the top
lifts, by `levProd_mul_self`). -/
theorem dualRoot_step [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ : ℕ)
    (hθ : θ + 1 ≤ χ.order + 1) (a : B →₀ ℝ) (ha : levIdx χ a ≠ θ + 1) :
    dualRoot cs χ C (θ + 1) a =
      CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (θ + 1)) (dualRoot cs χ C θ a) := by
  by_cases hk : levIdx χ a ≤ θ
  · have hk' : levIdx χ a ≤ θ + 1 := by omega
    rw [dualRoot, if_pos hk', dualRoot, if_pos hk]
    rw [levRange_succ_left χ C (levIdx χ a) θ hk hθ]
    exact F16.Glue.geometricRepresentation_mul_apply cs _ _ _
  · have hk' : ¬ levIdx χ a ≤ θ + 1 := by
      intro hle
      have hsplit : levIdx χ a ≤ θ ∨ levIdx χ a = θ + 1 := by omega
      cases hsplit with
      | inl hlow => exact hk hlow
      | inr heq => exact ha heq
    rw [dualRoot, if_neg hk', dualRoot, if_neg hk]
    rw [chainU_succ χ C θ hθ]
    have hassoc : F48.levProd χ C (θ + 1) * chainU χ C θ * (χ.prod true * χ.prod false)⁻¹ *
        levRange χ C (levIdx χ a) (χ.order + 1) =
        F48.levProd χ C (θ + 1) * (chainU χ C θ * (χ.prod true * χ.prod false)⁻¹ *
          levRange χ C (levIdx χ a) (χ.order + 1)) := by
      simp only [mul_assoc]
    rw [hassoc, F16.Glue.geometricRepresentation_mul_apply, LinearMap.map_neg]

/-- (STEP), `a` on top of `W_(θ+1)` (`k_a = θ + 1`): `ρ_a^(θ+1) = a = ρ_a^(θ)`. -/
theorem dualRoot_step_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ : ℕ)
    (hθ : θ + 1 ≤ χ.order + 1) (a : B →₀ ℝ) (ha : a ∈ C) (hk : levIdx χ a = θ + 1) :
    dualRoot cs χ C (θ + 1) a = a ∧ dualRoot cs χ C θ a = a := by
  have hne : levIdx χ a ≠ 0 := by
    rw [hk]
    omega
  have haLev : a ∈ lev χ (θ + 1) := by
    simpa [hk] using (mem_lev_of_levIdx_ne_zero χ a hne).2
  have hθle : θ ≤ χ.order + 1 := by omega
  have hff : F48.levProd χ C (θ + 1) * F48.levProd χ C (θ + 1) = 1 :=
    levProd_mul_self cs χ hLO C hC (θ + 1) hθ
  have hΛeq : levRange χ C θ (χ.order + 1) =
      levRange χ C (θ + 1) (χ.order + 1) * F48.levProd χ C (θ + 1) :=
    levRange_succ_right χ C θ hθ
  have hU : chainU χ C θ =
      (levRange χ C θ (χ.order + 1))⁻¹ * (χ.prod true * χ.prod false) := by
    have hmul : levRange χ C θ (χ.order + 1) * chainU χ C θ =
        χ.prod true * χ.prod false := by
      rw [← jvProd_split χ C θ hθle]
      exact hCF C hC
    set Λ := levRange χ C θ (χ.order + 1)
    set U := chainU χ C θ
    set c := χ.prod true * χ.prod false
    calc
      U = Λ⁻¹ * (Λ * U) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
      _ = Λ⁻¹ * c := by rw [hmul]
  have hfa := levProd_apply_mem cs χ hLO C hC (θ + 1) hθ a ha haLev
  constructor
  · rw [dualRoot, hk, if_pos (Nat.le_refl (θ + 1)), levRange_same χ C (θ + 1),
      F16.Glue.geometricRepresentation_one_apply]
  · have hnot : ¬ θ + 1 ≤ θ := by omega
    rw [dualRoot, hk, if_neg hnot]
    set f := F48.levProd χ C (θ + 1)
    set U := chainU χ C θ
    set c := χ.prod true * χ.prod false
    set Λ := levRange χ C θ (χ.order + 1)
    set Λ' := levRange χ C (θ + 1) (χ.order + 1)
    have hΛf : Λ * f = Λ' := by
      rw [hΛeq]
      calc
        (Λ' * f) * f = Λ' * (f * f) := by rw [mul_assoc]
        _ = Λ' * 1 := by rw [hff]
        _ = Λ' := by rw [mul_one]
    have hUc : U * c⁻¹ = Λ⁻¹ := by
      rw [hU]
      calc
        (Λ⁻¹ * c) * c⁻¹ = Λ⁻¹ * (c * c⁻¹) := by rw [mul_assoc]
        _ = Λ⁻¹ * 1 := by rw [mul_inv_cancel]
        _ = Λ⁻¹ := by rw [mul_one]
    have hword : U * c⁻¹ * Λ' = f := by
      rw [hUc]
      calc
        Λ⁻¹ * Λ' = Λ⁻¹ * (Λ * f) := by rw [← hΛf]
        _ = (Λ⁻¹ * Λ) * f := by rw [← mul_assoc]
        _ = 1 * f := by rw [inv_mul_cancel]
        _ = f := by rw [one_mul]
    rw [hword, hfa, neg_neg]

/-- THE DECK SHIFT (`W_(-1) = -c⁻¹ W_(h+1)`, then (STEP) from `W_0`): for `k_a ≠ 0`, `ρ_a^(h+1) = -c f(0) ρ_a^(0)`. -/
theorem dualRoot_wrap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hLO : LevOrth cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C)
    (hk : levIdx χ a ≠ 0) :
    dualRoot cs χ C (χ.order + 1) a =
      -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0) (dualRoot cs χ C 0 a)) := by
  have hkH : levIdx χ a ≤ χ.order + 1 := (mem_lev_of_levIdx_ne_zero χ a hk).1
  have hk0 : ¬ levIdx χ a ≤ 0 := by
    intro hle
    exact hk (by omega)
  rw [dualRoot, if_pos hkH, dualRoot, if_neg hk0, chainU_zero χ C]
  set f := F48.levProd χ C 0
  set Λ := levRange χ C (levIdx χ a) (χ.order + 1)
  set c := χ.prod true * χ.prod false
  have hff : f * f = 1 := levProd_mul_self cs χ hLO C hC 0 (Nat.zero_le _)
  have hneg : CoxeterSystem.geometricRepresentation cs f
      (-CoxeterSystem.geometricRepresentation cs ((f * c⁻¹) * Λ) a) =
      -CoxeterSystem.geometricRepresentation cs f
        (CoxeterSystem.geometricRepresentation cs ((f * c⁻¹) * Λ) a) :=
    LinearMap.map_neg _ _
  rw [hneg, LinearMap.map_neg (CoxeterSystem.geometricRepresentation cs c), neg_neg]
  have hword : c * (f * (f * c⁻¹ * Λ)) = Λ := by
    calc
      c * (f * (f * c⁻¹ * Λ)) = c * (f * f) * c⁻¹ * Λ := by simp only [mul_assoc]
      _ = Λ := by rw [hff, mul_one, mul_inv_cancel, one_mul]
  calc
    CoxeterSystem.geometricRepresentation cs Λ a =
        CoxeterSystem.geometricRepresentation cs (c * (f * (f * c⁻¹ * Λ))) a := by rw [hword]
    _ = CoxeterSystem.geometricRepresentation cs c (CoxeterSystem.geometricRepresentation cs f
          (CoxeterSystem.geometricRepresentation cs (f * c⁻¹ * Λ) a)) := by
      rw [F16.Glue.geometricRepresentation_mul_apply cs c, F16.Glue.geometricRepresentation_mul_apply cs f]

/-- THE DECK SHIFT, `a` of level `0` (on top of `W_0`): `ρ_a^(h+1) = -c a` (and `ρ_a^(0) = a`). -/
theorem dualRoot_wrap_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (a : B →₀ ℝ) (ha : a ∈ C) (hk : a ∈ lev χ 0) :
    dualRoot cs χ C (χ.order + 1) a = -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a ∧
      dualRoot cs χ C 0 a = a := by
  classical
  have hex : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i := ⟨0, Nat.zero_le _, hk⟩
  have hk0 : levIdx χ a = 0 := by
    unfold levIdx
    rw [dif_pos hex]
    exact (Nat.find_eq_zero hex).mpr ⟨Nat.zero_le _, hk⟩
  have hff : F48.levProd χ C 0 * F48.levProd χ C 0 = 1 :=
    levProd_mul_self cs χ hLO C hC 0 (Nat.zero_le _)
  have hsplit : levRange χ C 0 (χ.order + 1) * chainU χ C 0 =
      χ.prod true * χ.prod false := by
    rw [← jvProd_split χ C 0 (Nat.zero_le _)]
    exact hCF C hC
  rw [chainU_zero χ C] at hsplit
  constructor
  · rw [dualRoot, hk0, if_pos (Nat.zero_le _)]
    set Λ := levRange χ C 0 (χ.order + 1)
    set f := F48.levProd χ C 0
    set c := χ.prod true * χ.prod false
    have hΛ : Λ = c * f := by
      calc
        Λ = Λ * 1 := by rw [mul_one]
        _ = Λ * (f * f) := by rw [← hff]
        _ = (Λ * f) * f := by rw [← mul_assoc]
        _ = c * f := by rw [hsplit]
    rw [hΛ, F16.Glue.geometricRepresentation_mul_apply,
      levProd_apply_mem cs χ hLO C hC 0 (Nat.zero_le _) a ha hk, LinearMap.map_neg]
  · rw [dualRoot, hk0, if_pos (Nat.le_refl 0), levRange_same χ C 0,
      F16.Glue.geometricRepresentation_one_apply]

private noncomputable def cox [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : W :=
  χ.prod true * χ.prod false

open Classical in
private noncomputable def levelWord [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ l : ℕ) : W :=
  (((C.filter (fun a => a ∈ lev χ l)).toList).map (fun a => rootRefl cs (winLift χ θ a))).prod

/-- The product of the window blocks strictly later than level `l`. -/
private noncomputable def laterWord [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ l : ℕ) : W :=
  if l ≤ θ then levRange χ C l θ
  else chainU χ C θ * ((cox χ)⁻¹ * levRange χ C l (χ.order + 1) * cox χ)

private noncomputable def winCoeff [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ : ℕ) (x a : B →₀ ℝ) : ℝ :=
  -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ a)
      (CoxeterSystem.geometricRepresentation cs (cox χ) x))

private lemma prod_conj {G : Type} [Group G] (c : G) (l : List G) :
    (l.map (fun t => c⁻¹ * t * c)).prod = c⁻¹ * l.prod * c := by
  induction l with
  | nil => simp
  | cons t rest ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
    simp only [mul_assoc, mul_inv_cancel_left]

private lemma sub_sub_self_vec (v S : B →₀ ℝ) : v - (v - S) = S := by
  exact sub_sub_cancel v S

private lemma nodup_map_of_injOn {α β : Type} [DecidableEq β] (f : α → β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd' (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    obtain ⟨b, hb, hbq⟩ := List.mem_map.mp hmem
    exact ha (hinj a (List.mem_cons_self) b (List.mem_cons_of_mem _ hb) hbq.symm ▸ hb)

private lemma geom_orth_list [Fintype B] [Finite W] (cs : CoxeterSystem M W) (l : List (B →₀ ℝ))
    (v : B →₀ ℝ) (hroot : ∀ e ∈ l, e ∈ roots cs) (hnd : l.Nodup)
    (horth : ∀ e ∈ l, ∀ f ∈ l, e ≠ f → F16.CoxeterMatrix.geometricForm M e f = 0) :
    CoxeterSystem.geometricRepresentation cs ((l.map (rootRefl cs)).prod) v =
      v - ∑ e ∈ l.toFinset, (2 * F16.CoxeterMatrix.geometricForm M e v) • e := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, F16.Glue.geometricRepresentation_one_apply, List.toFinset_nil,
      Finset.sum_empty, sub_zero]
  | cons e t ih =>
    obtain ⟨hent, hndt⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply]
    have ihv := ih (fun f hf => hroot f (List.mem_cons_of_mem _ hf)) hndt
      (fun f hf g hg hfg => horth f (List.mem_cons_of_mem _ hf) g (List.mem_cons_of_mem _ hg) hfg)
    rw [ihv, F48.RootApi.rootRefl_apply cs (hroot e (List.mem_cons_self))]
    set Bf := F16.CoxeterMatrix.geometricForm M
    have hBv : Bf e (v - ∑ f ∈ t.toFinset, (2 * Bf f v) • f) = Bf e v := by
      have hmap : Bf e (∑ f ∈ t.toFinset, (2 * Bf f v) • f) =
          ∑ f ∈ t.toFinset, (2 * Bf f v) • (Bf e f) := by
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro f _
        rw [LinearMap.map_smul]
      rw [LinearMap.map_sub, hmap]
      have h0 : ∑ f ∈ t.toFinset, (2 * Bf f v) • (Bf e f) = 0 := by
        apply Finset.sum_eq_zero
        intro f hf
        have hf' : f ∈ t := List.mem_toFinset.mp hf
        have hne : e ≠ f := by
          intro h
          exact hent (h ▸ hf')
        rw [horth e (List.mem_cons_self) f (List.mem_cons_of_mem _ hf') hne, smul_zero]
      rw [h0, sub_zero]
    rw [hBv, List.toFinset_cons, Finset.sum_insert (by rw [List.mem_toFinset]; exact hent),
      sub_sub, add_comm]

private lemma form_after_block [Fintype B] [Finite W] (cs : CoxeterSystem M W) (l : List (B →₀ ℝ))
    (v e : B →₀ ℝ) (hroot : ∀ x ∈ l, x ∈ roots cs) (hnd : l.Nodup)
    (horth : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → F16.CoxeterMatrix.geometricForm M x y = 0) (he : e ∈ l) :
    F16.CoxeterMatrix.geometricForm M e
        (CoxeterSystem.geometricRepresentation cs ((l.map (rootRefl cs)).prod) v) =
      -F16.CoxeterMatrix.geometricForm M e v := by
  rw [geom_orth_list cs l v hroot hnd horth]
  set Bf := F16.CoxeterMatrix.geometricForm M
  have hmap : Bf e (∑ f ∈ l.toFinset, (2 * Bf f v) • f) =
      ∑ f ∈ l.toFinset, (2 * Bf f v) • (Bf e f) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro f _
    rw [LinearMap.map_smul]
  rw [LinearMap.map_sub, hmap]
  have hsum : ∑ f ∈ l.toFinset, (2 * Bf f v) • (Bf e f) = (2 * Bf e v) • (Bf e e) := by
    apply Finset.sum_eq_single_of_mem e (List.mem_toFinset.mpr he)
    intro f hf hne
    rw [horth e he f (List.mem_toFinset.mp hf) hne.symm, smul_zero]
  rw [hsum, F48.RootApi.geometricForm_root_self cs (hroot e he), smul_eq_mul, mul_one]
  ring

private lemma levIdx_le_order [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hLP : LevPart cs χ) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a : B →₀ ℝ} (ha : a ∈ C) :
    levIdx χ a ≤ χ.order + 1 :=
  (hLP.1 (mem_aPos_of_isCluster hC ha)).1

private lemma levIdx_mem [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hLP : LevPart cs χ) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a : B →₀ ℝ} (ha : a ∈ C) :
    a ∈ lev χ (levIdx χ a) :=
  (hLP.1 (mem_aPos_of_isCluster hC ha)).2

private lemma winLift_mem_roots [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) (θ : ℕ) {a : B →₀ ℝ} (ha : a ∈ C) :
    winLift χ θ a ∈ roots cs := by
  have hroot : a ∈ roots cs :=
    F48.RootApi.mem_roots_of_mem_aPos cs (mem_aPos_of_isCluster hC ha)
  by_cases hle : levIdx χ a ≤ θ
  · rw [winLift, if_pos hle]
    exact hroot
  · rw [winLift, if_neg hle]
    exact (F16.Glue.neg_mem_roots_iff cs _).2
      (F16.Glue.geometricRepresentation_mem_roots cs _ hroot)

private lemma winRefl_lift [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (θ : ℕ) {a : B →₀ ℝ} (hlt : ¬ levIdx χ a ≤ θ) (ha : a ∈ roots cs) :
    rootRefl cs (winLift χ θ a) =
      (cox χ)⁻¹ * rootRefl cs a * cox χ := by
  rw [winLift, if_neg hlt]
  change rootRefl cs (-(CoxeterSystem.geometricRepresentation cs (cox χ)⁻¹ a)) = _
  have hr : CoxeterSystem.geometricRepresentation cs (cox χ)⁻¹ a ∈ roots cs :=
    F16.Glue.geometricRepresentation_mem_roots cs _ ha
  rw [F48.RootApi.rootRefl_neg cs hr, F48.RootApi.rootRefl_conj cs ha (cox χ)⁻¹, inv_inv]

private lemma win_orth [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (θ l : ℕ) (hlh : l ≤ χ.order + 1) {e f : B →₀ ℝ} (he : e ∈ C) (hf : f ∈ C)
    (hel : e ∈ lev χ l) (hfl : f ∈ lev χ l) (hne : e ≠ f) :
    F16.CoxeterMatrix.geometricForm M (winLift χ θ e) (winLift χ θ f) = 0 := by
  have hke : levIdx χ e = l := hLP.2 hlh hel
  have hkf : levIdx χ f = l := hLP.2 hlh hfl
  by_cases hle : l ≤ θ
  · rw [winLift, if_pos (by rw [hke]; exact hle), winLift, if_pos (by rw [hkf]; exact hle)]
    exact hLO l hlh e hel f hfl hne
  · rw [winLift, if_neg (by rw [hke]; exact hle), winLift, if_neg (by rw [hkf]; exact hle)]
    rw [LinearMap.map_neg (F16.CoxeterMatrix.geometricForm M), LinearMap.neg_apply, LinearMap.map_neg,
      neg_neg, F16.Glue.geometricForm_geometricRepresentation]
    exact hLO l hlh e hel f hfl hne

private lemma winLift_inj_on_level [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hLP : LevPart cs χ) (θ l : ℕ) (hlh : l ≤ χ.order + 1)
    {e f : B →₀ ℝ} (hel : e ∈ lev χ l) (hfl : f ∈ lev χ l)
    (hwin : winLift χ θ e = winLift χ θ f) : e = f := by
  have hke : levIdx χ e = l := hLP.2 hlh hel
  have hkf : levIdx χ f = l := hLP.2 hlh hfl
  by_cases hle : l ≤ θ
  · rw [winLift, if_pos (by rw [hke]; exact hle), winLift, if_pos (by rw [hkf]; exact hle)] at hwin
    exact hwin
  · rw [winLift, if_neg (by rw [hke]; exact hle), winLift, if_neg (by rw [hkf]; exact hle)] at hwin
    apply F16.Glue.geometricRepresentation_apply_injective cs (cox χ)⁻¹
    exact neg_injective hwin

private lemma map_level_in [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ)) (θ : ℕ) (hθ : θ ≤ χ.order + 1)
    (ls : List ℕ) (hls : ∀ l ∈ ls, l ≤ θ) :
    ls.map (levelWord cs χ C θ) = ls.map (F48.levProd χ C) := by
  induction ls with
  | nil => simp
  | cons l rest ih =>
    classical
    have hl : l ≤ θ := hls l (List.mem_cons_self)
    have hlh : l ≤ χ.order + 1 := by omega
    rw [List.map_cons, List.map_cons, ih (fun k hk => hls k (List.mem_cons_of_mem _ hk))]
    congr 1
    have key : ∀ t : List (B →₀ ℝ), (∀ a ∈ t, a ∈ C ∧ a ∈ lev χ l) →
        t.map (fun a => rootRefl cs (winLift χ θ a)) = t.map (rootRefl cs) := by
      intro t hmem
      induction t with
      | nil => simp
      | cons a rest' ih' =>
        obtain ⟨haC, haL⟩ := hmem a (List.mem_cons_self)
        have hk : levIdx χ a = l := hLP.2 hlh haL
        rw [List.map_cons, List.map_cons, winLift, hk, if_pos hl]
        exact congrArg (fun s => rootRefl cs a :: s)
          (ih' (fun b hb => hmem b (List.mem_cons_of_mem _ hb)))
    unfold levelWord F48.levProd
    rw [key]
    exact fun a ha => Finset.mem_filter.mp (Finset.mem_toList.mp ha)

private lemma map_level_out [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ : ℕ) (ls : List ℕ)
    (hls : ∀ l ∈ ls, θ < l ∧ l ≤ χ.order + 1) :
    ls.map (levelWord cs χ C θ) =
      (ls.map (F48.levProd χ C)).map (fun t => (cox χ)⁻¹ * t * cox χ) := by
  induction ls with
  | nil => simp
  | cons l rest ih =>
    classical
    obtain ⟨hl, hlh⟩ := hls l (List.mem_cons_self)
    rw [List.map_cons, List.map_cons, List.map_cons,
      ih (fun k hk => hls k (List.mem_cons_of_mem _ hk))]
    congr 1
    have key : ∀ t : List (B →₀ ℝ), (∀ a ∈ t, a ∈ C ∧ a ∈ lev χ l) →
        t.map (fun a => rootRefl cs (winLift χ θ a)) =
          t.map (fun a => (cox χ)⁻¹ * rootRefl cs a * cox χ) := by
      intro t hmem
      induction t with
      | nil => simp
      | cons a rest' ih' =>
        obtain ⟨haC, haL⟩ := hmem a (List.mem_cons_self)
        have hk : levIdx χ a = l := hLP.2 hlh haL
        have hlt : ¬ levIdx χ a ≤ θ := by
          rw [hk]
          omega
        have hroot := F48.RootApi.mem_roots_of_mem_aPos cs (mem_aPos_of_isCluster hC haC)
        rw [List.map_cons, List.map_cons, winRefl_lift cs χ θ hlt hroot]
        exact congrArg (fun s => (cox χ)⁻¹ * rootRefl cs a * cox χ :: s)
          (ih' (fun b hb => hmem b (List.mem_cons_of_mem _ hb)))
    have hcomp : ∀ L : List (B →₀ ℝ), L.map (fun a => (cox χ)⁻¹ * rootRefl cs a * cox χ) =
        (L.map (rootRefl cs)).map (fun t => (cox χ)⁻¹ * t * cox χ) := by
      intro L
      rw [List.map_map]
      try rfl
    unfold levelWord F48.levProd
    rw [key, hcomp, prod_conj]
    exact fun a ha => Finset.mem_filter.mp (Finset.mem_toList.mp ha)

private lemma chainU_lo [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (θ : ℕ) (hθ : θ ≤ χ.order + 1) :
    chainU χ C θ = (((List.range (θ + 1)).reverse).map (F48.levProd χ C)).prod := by
  unfold chainU
  obtain ⟨-, -, hlo, -⟩ := revRange_parts χ.order θ hθ
  rw [hlo]

private lemma levRange_hi [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (l : ℕ) (hl : l ≤ χ.order + 1) :
    levRange χ C l (χ.order + 1) =
      ((((List.range ((χ.order + 1) - l)).map (fun i => i + (l + 1))).reverse).map
        (F48.levProd χ C)).prod := by
  unfold levRange
  obtain ⟨-, -, -, hhi⟩ := revRange_parts χ.order l hl
  rw [hhi]

private lemma levRange_up [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (k θ : ℕ) (hk : k ≤ θ) (hθ : θ ≤ χ.order + 1) :
    levRange χ C k θ =
      ((((List.range (θ - k)).map (fun i => i + (k + 1))).map (F48.levProd χ C)).reverse).prod := by
  suffices ∀ n θ', n + k = θ' → θ' ≤ χ.order + 1 →
      levRange χ C k θ' =
        ((((List.range n).map (fun i => i + (k + 1))).map (F48.levProd χ C)).reverse).prod by
    exact this (θ - k) θ (by omega) hθ
  intro n
  induction n with
  | zero =>
    intro θ' hn hθ'
    have hθk : θ' = k := by omega
    rw [hθk, levRange_same χ C k, List.range_zero, List.map_nil, List.map_nil, List.reverse_nil,
      List.prod_nil]
  | succ n ih =>
    intro θ' hn hθ'
    have hklt : k ≤ θ' - 1 := by omega
    have hθ1 : (θ' - 1) + 1 = θ' := by omega
    have hstep : levRange χ C k θ' =
        F48.levProd χ C θ' * levRange χ C k (θ' - 1) := by
      have hstep0 := levRange_succ_left χ C k (θ' - 1) hklt (by omega)
      rw [hθ1] at hstep0
      exact hstep0
    rw [hstep, ih (θ' - 1) (by omega) (by omega)]
    have hlist : (List.range (n + 1)).map (fun i => i + (k + 1)) =
        (List.range n).map (fun i => i + (k + 1)) ++ [θ'] := by
      rw [List.range_succ, List.map_append, List.map_singleton]
      have : n + (k + 1) = θ' := by omega
      rw [this]
    rw [hlist, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      listProd_append, List.prod_cons, List.prod_nil, mul_one]

private lemma levRange_ge [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (i j : ℕ) (hj : χ.order + 1 ≤ j) :
    levRange χ C i j = levRange χ C i (χ.order + 1) := by
  unfold levRange
  have hfilter : ((List.range (χ.order + 2)).reverse).filter (fun l => decide (i < l ∧ l ≤ j)) =
      ((List.range (χ.order + 2)).reverse).filter (fun l => decide (i < l ∧ l ≤ χ.order + 1)) := by
    refine filter_congr ?_
    intro l hl
    have hl' : l ≤ χ.order + 1 := by
      rw [List.mem_reverse, List.mem_range] at hl
      omega
    by_cases hlt : i < l
    · rw [decide_eq_true ⟨hlt, by omega⟩, decide_eq_true ⟨hlt, hl'⟩]
    · rw [decide_eq_false (by intro h; exact hlt h.1), decide_eq_false (by intro h; exact hlt h.1)]
  rw [hfilter]

private lemma sigma_later [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ l : ℕ)
    (hlh : l ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ C) (hk : levIdx χ a = l) :
    CoxeterSystem.geometricRepresentation cs (laterWord cs χ C θ l) (winLift χ θ a) =
      dualRoot cs χ C θ a := by
  by_cases hle : l ≤ θ
  · rw [laterWord, if_pos hle, winLift, if_pos (by rw [hk]; exact hle), dualRoot,
      if_pos (by rw [hk]; exact hle), hk]
  · have hlt : ¬ levIdx χ a ≤ θ := by
      rw [hk]
      exact hle
    rw [laterWord, if_neg hle, winLift, if_neg hlt, dualRoot, if_neg hlt, hk]
    rw [show χ.prod true * χ.prod false = cox χ from rfl]
    set c := cox χ
    set Λ := levRange χ C l (χ.order + 1)
    set U := chainU χ C θ
    have hneg : CoxeterSystem.geometricRepresentation cs (U * (c⁻¹ * Λ * c))
          (-CoxeterSystem.geometricRepresentation cs c⁻¹ a) =
        -CoxeterSystem.geometricRepresentation cs ((U * (c⁻¹ * Λ * c)) * c⁻¹) a := by
      rw [LinearMap.map_neg, F16.Glue.geometricRepresentation_mul_apply cs (U * (c⁻¹ * Λ * c)) c⁻¹]
    rw [hneg]
    have hword : (U * (c⁻¹ * Λ * c)) * c⁻¹ = U * c⁻¹ * Λ := by
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    rw [hword]

private lemma map_add_zero (l : List ℕ) : l.map (fun i => i + 0) = l := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, Nat.add_zero, ih]

private lemma sum_win_list [Fintype B] (t : List (B →₀ ℝ)) (f : (B →₀ ℝ) → B →₀ ℝ) (g : (B →₀ ℝ) → ℝ)
    (hnd : t.Nodup) (hinj : ∀ a ∈ t, ∀ b ∈ t, f a = f b → a = b) :
    ∑ e ∈ (t.map f).toFinset, g e • e = ∑ a ∈ t.toFinset, g (f a) • f a := by
  induction t with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    have hnin : f a ∉ (rest.map f).toFinset := by
      rw [List.mem_toFinset, List.mem_map]
      intro ⟨b, hb, hbq⟩
      exact ha (hinj a (List.mem_cons_self) b (List.mem_cons_of_mem _ hb) hbq.symm ▸ hb)
    rw [List.map_cons, List.toFinset_cons, Finset.sum_insert hnin, List.toFinset_cons,
      Finset.sum_insert (by rw [List.mem_toFinset]; exact ha)]
    exact congrArg (fun s => g (f a) • f a + s)
      (ih hnd' (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)))

private lemma sum_cut (C : Finset (B →₀ ℝ)) (f : (B →₀ ℝ) → B →₀ ℝ)
    (P Q R : (B →₀ ℝ) → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hiff : ∀ a ∈ C, P a ↔ Q a ∨ R a) (hdis : ∀ a ∈ C, ¬ (Q a ∧ R a)) :
    ∑ a ∈ C, (if P a then f a else 0) =
      ∑ a ∈ C, (if Q a then f a else 0) + ∑ a ∈ C, (if R a then f a else 0) := by
  have hpt : ∀ a ∈ C, (if P a then f a else 0) =
      (if Q a then f a else 0) + (if R a then f a else 0) := by
    intro a ha
    by_cases hq : Q a
    · have hr : ¬ R a := by
        intro hr
        exact hdis a ha ⟨hq, hr⟩
      rw [if_pos ((hiff a ha).2 (Or.inl hq)), if_pos hq, if_neg hr, add_zero]
    · by_cases hr : R a
      · rw [if_pos ((hiff a ha).2 (Or.inr hr)), if_neg hq, if_pos hr, zero_add]
      · have hp : ¬ P a := by
          intro hp
          exact hr (((hiff a ha).1 hp).resolve_left hq)
        rw [if_neg hp, if_neg hq, if_neg hr, add_zero]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]

private lemma later_prod_lo [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ)) (θ k : ℕ) (hk : k ≤ θ) (hθ : θ ≤ χ.order + 1) :
    ((((List.range (θ - k)).map (fun i => i + (k + 1))).map (levelWord cs χ C θ)).reverse).prod =
      levRange χ C k θ := by
  set ls := (List.range (θ - k)).map (fun i => i + (k + 1))
  have hls : ∀ l ∈ ls, l ≤ θ := by
    intro l hl
    dsimp [ls] at hl
    rw [List.mem_map] at hl
    obtain ⟨i, hi, rfl⟩ := hl
    rw [List.mem_range] at hi
    omega
  rw [map_level_in cs χ hLP C θ hθ ls hls]
  exact (levRange_up χ C k θ hk hθ).symm

private lemma later_prod_hi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ l : ℕ) (hl : θ < l)
    (hlh : l ≤ χ.order + 1) (hθ : θ ≤ χ.order + 1) :
    (((((List.range ((χ.order + 1) - l)).map (fun i => i + (l + 1))) ++ List.range (θ + 1)).map
        (levelWord cs χ C θ)).reverse).prod =
      chainU χ C θ * ((cox χ)⁻¹ * levRange χ C l (χ.order + 1) * cox χ) := by
  set hi := (List.range ((χ.order + 1) - l)).map (fun i => i + (l + 1))
  set lo := List.range (θ + 1)
  have hrev : ((hi ++ lo).map (levelWord cs χ C θ)).reverse =
      lo.reverse.map (levelWord cs χ C θ) ++ hi.reverse.map (levelWord cs χ C θ) := by
    rw [← List.map_reverse, List.reverse_append, List.map_append]
  rw [hrev, listProd_append]
  have hlo : (lo.reverse.map (levelWord cs χ C θ)).prod = chainU χ C θ := by
    have hls : ∀ k ∈ lo.reverse, k ≤ θ := by
      intro k hk
      rw [List.mem_reverse, List.mem_range] at hk
      omega
    rw [map_level_in cs χ hLP C θ hθ _ hls, ← chainU_lo χ C θ hθ]
  have hhi : (hi.reverse.map (levelWord cs χ C θ)).prod =
      (cox χ)⁻¹ * levRange χ C l (χ.order + 1) * cox χ := by
    have hls : ∀ k ∈ hi.reverse, θ < k ∧ k ≤ χ.order + 1 := by
      intro k hk
      rw [List.mem_reverse, List.mem_map] at hk
      obtain ⟨i, hiR, rfl⟩ := hk
      rw [List.mem_range] at hiR
      exact ⟨by omega, by omega⟩
    rw [map_level_out cs χ hLP C hC θ _ hls, prod_conj, ← levRange_hi χ C l hlh]
  rw [hlo, hhi]

private lemma window_prod [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hCF : ClusterFactor cs χ) (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (θ : ℕ) (hθ : θ ≤ χ.order + 1) :
    (((((List.range ((χ.order + 1) - θ)).map (fun i => i + (θ + 1))) ++ List.range (θ + 1)).map
        (levelWord cs χ C θ)).reverse).prod = χ.prod true * χ.prod false := by
  set hi := (List.range ((χ.order + 1) - θ)).map (fun i => i + (θ + 1))
  set lo := List.range (θ + 1)
  have hrev : ((hi ++ lo).map (levelWord cs χ C θ)).reverse =
      lo.reverse.map (levelWord cs χ C θ) ++ hi.reverse.map (levelWord cs χ C θ) := by
    rw [← List.map_reverse, List.reverse_append, List.map_append]
  rw [hrev, listProd_append]
  have hlo : (lo.reverse.map (levelWord cs χ C θ)).prod = chainU χ C θ := by
    have hls : ∀ k ∈ lo.reverse, k ≤ θ := by
      intro k hk
      rw [List.mem_reverse, List.mem_range] at hk
      omega
    rw [map_level_in cs χ hLP C θ hθ _ hls, ← chainU_lo χ C θ hθ]
  have hhi : (hi.reverse.map (levelWord cs χ C θ)).prod =
      (χ.prod true * χ.prod false)⁻¹ * levRange χ C θ (χ.order + 1) *
        (χ.prod true * χ.prod false) := by
    have hls : ∀ k ∈ hi.reverse, θ < k ∧ k ≤ χ.order + 1 := by
      intro k hk
      rw [List.mem_reverse, List.mem_map] at hk
      obtain ⟨i, hiR, rfl⟩ := hk
      rw [List.mem_range] at hiR
      exact ⟨by omega, by omega⟩
    rw [map_level_out cs χ hLP C hC θ _ hls, prod_conj, ← levRange_hi χ C θ hθ]
    rfl
  rw [hlo, hhi]
  exact cf0_window cs χ hCF C hC θ hθ

private lemma level_diff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (θ : ℕ) (hθ : θ ≤ χ.order + 1) (l : ℕ) (hlh : l ≤ χ.order + 1) (rest : List ℕ) (p : W)
    (x : B →₀ ℝ)
    (hp : (((l :: rest).map (levelWord cs χ C θ)).reverse).prod * p = cox χ)
    (hlater : ((rest.map (levelWord cs χ C θ)).reverse).prod = laterWord cs χ C θ l) :
    CoxeterSystem.geometricRepresentation cs p x -
        CoxeterSystem.geometricRepresentation cs (levelWord cs χ C θ l * p) x =
      ∑ a ∈ C, if levIdx χ a = l then winCoeff cs χ C θ x a • winLift χ θ a else 0 := by
  obtain ⟨t, hmemt, hndt, hword⟩ : ∃ t : List (B →₀ ℝ), (∀ a, a ∈ t ↔ a ∈ C ∧ a ∈ lev χ l) ∧ t.Nodup ∧
      levelWord cs χ C θ l = ((t.map (winLift χ θ)).map (rootRefl cs)).prod := by
    classical
    refine ⟨(C.filter (fun a => a ∈ lev χ l)).toList, fun a => ?_, Finset.nodup_toList _, ?_⟩
    · rw [Finset.mem_toList, Finset.mem_filter]
    · unfold levelWord
      exact congrArg List.prod (List.map_map (g := rootRefl cs) (f := winLift χ θ)).symm
  have hinj : ∀ a ∈ t, ∀ b ∈ t, winLift χ θ a = winLift χ θ b → a = b := by
    intro a ha b hb hab
    exact winLift_inj_on_level cs χ hLP θ l hlh ((hmemt a).1 ha).2 ((hmemt b).1 hb).2 hab
  have hndw : (t.map (winLift χ θ)).Nodup := nodup_map_of_injOn (winLift χ θ) t hndt hinj
  have hroot : ∀ e ∈ t.map (winLift χ θ), e ∈ roots cs := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact winLift_mem_roots cs χ hC θ ((hmemt a).1 ha).1
  have horth : ∀ e ∈ t.map (winLift χ θ), ∀ f ∈ t.map (winLift χ θ), e ≠ f →
      F16.CoxeterMatrix.geometricForm M e f = 0 := by
    intro e he f hf hne
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
    have hne' : a ≠ b := fun hab => hne (by rw [hab])
    exact win_orth cs χ hLO hLP C hC θ l hlh ((hmemt a).1 ha).1 ((hmemt b).1 hb).1
      ((hmemt a).1 ha).2 ((hmemt b).1 hb).2 hne'
  have hsplitp : (((l :: rest).map (levelWord cs χ C θ)).reverse).prod =
      ((rest.map (levelWord cs χ C θ)).reverse).prod * levelWord cs χ C θ l := by
    rw [List.map_cons, List.reverse_cons, listProd_append, List.prod_cons, List.prod_nil, mul_one]
  have hmul : laterWord cs χ C θ l * (levelWord cs χ C θ l * p) = cox χ := by
    rw [← hlater, ← mul_assoc, ← hsplitp]
    exact hp
  have hcoe : ∀ a ∈ C, a ∈ lev χ l →
      2 * F16.CoxeterMatrix.geometricForm M (winLift χ θ a)
        (CoxeterSystem.geometricRepresentation cs p x) = winCoeff cs χ C θ x a := by
    intro a haC hal
    have hk : levIdx χ a = l := hLP.2 hlh hal
    have ha : a ∈ t := (hmemt a).2 ⟨haC, hal⟩
    have hw : winLift χ θ a ∈ t.map (winLift χ θ) := List.mem_map.mpr ⟨a, ha, rfl⟩
    have hform : F16.CoxeterMatrix.geometricForm M (winLift χ θ a)
        (CoxeterSystem.geometricRepresentation cs (levelWord cs χ C θ l)
          (CoxeterSystem.geometricRepresentation cs p x)) =
        -F16.CoxeterMatrix.geometricForm M (winLift χ θ a) (CoxeterSystem.geometricRepresentation cs p x) := by
      rw [hword]
      exact form_after_block cs _ (CoxeterSystem.geometricRepresentation cs p x) (winLift χ θ a)
        hroot hndw horth hw
    have hσ : CoxeterSystem.geometricRepresentation cs (cox χ) x =
        CoxeterSystem.geometricRepresentation cs (laterWord cs χ C θ l)
          (CoxeterSystem.geometricRepresentation cs (levelWord cs χ C θ l)
            (CoxeterSystem.geometricRepresentation cs p x)) := by
      rw [← hmul, F16.Glue.geometricRepresentation_mul_apply cs (laterWord cs χ C θ l),
        F16.Glue.geometricRepresentation_mul_apply cs (levelWord cs χ C θ l)]
    have hdual : CoxeterSystem.geometricRepresentation cs (laterWord cs χ C θ l) (winLift χ θ a) =
        dualRoot cs χ C θ a :=
      sigma_later cs χ hLP C hC θ l hlh haC hk
    unfold winCoeff
    rw [← hdual, hσ, F16.Glue.geometricForm_geometricRepresentation, hform]
    ring
  have hgeom := geom_orth_list cs (t.map (winLift χ θ)) (CoxeterSystem.geometricRepresentation cs p x)
    hroot hndw horth
  have hdiff : CoxeterSystem.geometricRepresentation cs p x -
      CoxeterSystem.geometricRepresentation cs (levelWord cs χ C θ l * p) x =
      ∑ e ∈ (t.map (winLift χ θ)).toFinset,
        (2 * F16.CoxeterMatrix.geometricForm M e (CoxeterSystem.geometricRepresentation cs p x)) • e := by
    rw [F16.Glue.geometricRepresentation_mul_apply cs (levelWord cs χ C θ l) p, hword, hgeom]
    exact sub_sub_self_vec _ _
  have hre : ∑ e ∈ (t.map (winLift χ θ)).toFinset,
      (2 * F16.CoxeterMatrix.geometricForm M e (CoxeterSystem.geometricRepresentation cs p x)) • e =
      ∑ a ∈ t.toFinset, (2 * F16.CoxeterMatrix.geometricForm M (winLift χ θ a)
        (CoxeterSystem.geometricRepresentation cs p x)) • winLift χ θ a :=
    sum_win_list t (winLift χ θ)
      (fun e => 2 * F16.CoxeterMatrix.geometricForm M e (CoxeterSystem.geometricRepresentation cs p x))
      hndt hinj
  have htC : t.toFinset = C.filter (fun a => levIdx χ a = l) := by
    ext a
    rw [List.mem_toFinset, Finset.mem_filter, hmemt]
    constructor
    · intro h
      exact ⟨h.1, hLP.2 hlh h.2⟩
    · intro h
      exact ⟨h.1, h.2 ▸ levIdx_mem hLP hC h.1⟩
  rw [hdiff, hre, htC, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro a ha
  by_cases hk : levIdx χ a = l
  · rw [if_pos hk]
    try rw [if_pos hk]
    rw [hcoe a ha (hk ▸ levIdx_mem hLP hC ha)]
  · rw [if_neg hk]
    try rw [if_neg hk]

private lemma phase_lo [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ))
    (hC : IsCluster χ C) (θ : ℕ) (hθ : θ ≤ χ.order + 1) (k : ℕ) (hk : k ≤ θ + 1) (p : W)
    (x : B →₀ ℝ)
    (hp : ((((List.range ((θ + 1) - k)).map (fun i => i + k)).map (levelWord cs χ C θ)).reverse).prod *
        p = cox χ) :
    CoxeterSystem.geometricRepresentation cs p x -
        CoxeterSystem.geometricRepresentation cs (cox χ) x =
      ∑ a ∈ C, if k ≤ levIdx χ a ∧ levIdx χ a ≤ θ then
        winCoeff cs χ C θ x a • winLift χ θ a else 0 := by
  suffices ∀ d k p, d + k = θ + 1 →
      ((((List.range d).map (fun i => i + k)).map (levelWord cs χ C θ)).reverse).prod * p = cox χ →
      CoxeterSystem.geometricRepresentation cs p x -
          CoxeterSystem.geometricRepresentation cs (cox χ) x =
        ∑ a ∈ C, if k ≤ levIdx χ a ∧ levIdx χ a ≤ θ then
          winCoeff cs χ C θ x a • winLift χ θ a else 0 by
    exact this ((θ + 1) - k) k p (by omega) hp
  intro d
  induction d with
  | zero =>
    intro k p hksum hp
    rw [List.range_zero, List.map_nil, List.map_nil, List.reverse_nil, List.prod_nil, one_mul] at hp
    rw [hp, sub_self]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    rw [if_neg (by intro h; omega)]
  | succ d ih =>
    intro k p hksum hp
    have hkθ : k ≤ θ := by omega
    have hlist : (List.range (d + 1)).map (fun i => i + k) =
        k :: (List.range d).map (fun i => i + (k + 1)) := by
      have hf : ((fun i : ℕ => i + k) ∘ (fun i => i + 1)) = (fun i => i + (k + 1)) := by
        funext i
        simp only [Function.comp_apply]
        omega
      rw [range_zero_cons d, List.map_cons, Nat.zero_add, List.map_map, hf]
    set tail := (List.range d).map (fun i => i + (k + 1)) with htail
    rw [hlist] at hp
    have hlater : ((tail.map (levelWord cs χ C θ)).reverse).prod = laterWord cs χ C θ k := by
      rw [laterWord, if_pos hkθ]
      have hd : θ - k = d := by omega
      have h0 := later_prod_lo cs χ hLP C θ k hkθ hθ
      rw [hd, ← htail] at h0
      exact h0
    have hlevel := level_diff cs χ hLO hLP C hC θ hθ k (by omega) tail p x hp hlater
    have hassoc : ((tail.map (levelWord cs χ C θ)).reverse).prod *
        (levelWord cs χ C θ k * p) = cox χ := by
      have hprod : ((k :: tail).map (levelWord cs χ C θ)).reverse.prod =
          ((tail.map (levelWord cs χ C θ)).reverse).prod * levelWord cs χ C θ k := by
        rw [List.map_cons, List.reverse_cons, listProd_append, List.prod_cons, List.prod_nil, mul_one]
      have hmul : ((tail.map (levelWord cs χ C θ)).reverse).prod * levelWord cs χ C θ k * p =
          ((tail.map (levelWord cs χ C θ)).reverse).prod * (levelWord cs χ C θ k * p) := by
        rw [mul_assoc]
      rw [← hmul, ← hprod]
      exact hp
    have hih := ih (k + 1) (levelWord cs χ C θ k * p) (by omega) hassoc
    have hsplit : CoxeterSystem.geometricRepresentation cs p x -
          CoxeterSystem.geometricRepresentation cs (cox χ) x =
        (CoxeterSystem.geometricRepresentation cs p x -
            CoxeterSystem.geometricRepresentation cs (levelWord cs χ C θ k * p) x) +
          (CoxeterSystem.geometricRepresentation cs (levelWord cs χ C θ k * p) x -
            CoxeterSystem.geometricRepresentation cs (cox χ) x) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [hsplit, hlevel, hih]
    symm
    refine sum_cut C (fun a => winCoeff cs χ C θ x a • winLift χ θ a)
      (fun a => k ≤ levIdx χ a ∧ levIdx χ a ≤ θ) (fun a => levIdx χ a = k)
      (fun a => k + 1 ≤ levIdx χ a ∧ levIdx χ a ≤ θ) ?_ ?_
    · intro a ha
      omega
    · intro a ha
      omega

private lemma phase_hi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ))
    (hC : IsCluster χ C) (θ : ℕ) (hθ : θ ≤ χ.order + 1) (r i : ℕ) (p : W) (x : B →₀ ℝ)
    (hri : r + i = (χ.order + 1) - θ)
    (hp : (((((List.range r).map (fun j => j + (θ + 1 + i))) ++ List.range (θ + 1)).map
        (levelWord cs χ C θ)).reverse).prod * p = cox χ) :
    CoxeterSystem.geometricRepresentation cs p x -
        CoxeterSystem.geometricRepresentation cs (cox χ) x =
      ∑ a ∈ C, if θ + i < levIdx χ a ∨ levIdx χ a ≤ θ then
        winCoeff cs χ C θ x a • winLift χ θ a else 0 := by
  induction r generalizing i p with
  | zero =>
    rw [List.range_zero, List.map_nil, List.nil_append] at hp
    have hid := map_add_zero (List.range (θ + 1))
    rw [← hid] at hp
    have hlo := phase_lo cs χ hCF hLO hLP C hC θ hθ 0 (by omega) p x (by
      simpa [Nat.sub_zero] using hp)
    rw [hlo]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have hk := levIdx_le_order hLP hC ha
    have hiff : (0 ≤ levIdx χ a ∧ levIdx χ a ≤ θ) ↔ (θ + i < levIdx χ a ∨ levIdx χ a ≤ θ) := by
      constructor <;> intro h <;> omega
    exact if_congr hiff rfl rfl
  | succ r ih =>
    have hlh : θ + 1 + i ≤ χ.order + 1 := by omega
    have hlt : ¬ θ + 1 + i ≤ θ := by omega
    have hlist : (List.range (r + 1)).map (fun j => j + (θ + 1 + i)) =
        (θ + 1 + i) :: (List.range r).map (fun j => j + (θ + 1 + (i + 1))) := by
      have hf : ((fun j : ℕ => j + (θ + 1 + i)) ∘ (fun j => j + 1)) =
          (fun j => j + (θ + 1 + (i + 1))) := by
        funext j
        simp only [Function.comp_apply]
        omega
      rw [range_zero_cons r, List.map_cons, Nat.zero_add, List.map_map, hf]
    rw [hlist, List.cons_append] at hp
    have hlater : (((((List.range r).map (fun j => j + (θ + 1 + (i + 1)))) ++ List.range (θ + 1)).map
        (levelWord cs χ C θ)).reverse).prod = laterWord cs χ C θ (θ + 1 + i) := by
      rw [laterWord, if_neg hlt]
      have hlen : (χ.order + 1) - (θ + 1 + i) = r := by omega
      have h0 := later_prod_hi cs χ hLP C hC θ (θ + 1 + i) (by omega) hlh hθ
      rw [hlen] at h0
      have hfun : (fun j : ℕ => j + (θ + 1 + i + 1)) = (fun j => j + (θ + 1 + (i + 1))) := by
        funext j
        omega
      rw [hfun] at h0
      exact h0
    have hlevel := level_diff cs χ hLO hLP C hC θ hθ (θ + 1 + i) hlh _ p x hp hlater
    have hassoc : (((((List.range r).map (fun j => j + (θ + 1 + (i + 1)))) ++ List.range (θ + 1)).map
        (levelWord cs χ C θ)).reverse).prod * (levelWord cs χ C θ (θ + 1 + i) * p) = cox χ := by
      rw [← mul_assoc, ← hp, List.map_cons, List.reverse_cons, listProd_append, List.prod_cons,
        List.prod_nil, mul_one]
    have hih := ih (i + 1) (levelWord cs χ C θ (θ + 1 + i) * p) (by omega) hassoc
    have hsplit : CoxeterSystem.geometricRepresentation cs p x -
          CoxeterSystem.geometricRepresentation cs (cox χ) x =
        (CoxeterSystem.geometricRepresentation cs p x -
            CoxeterSystem.geometricRepresentation cs (levelWord cs χ C θ (θ + 1 + i) * p) x) +
          (CoxeterSystem.geometricRepresentation cs (levelWord cs χ C θ (θ + 1 + i) * p) x -
            CoxeterSystem.geometricRepresentation cs (cox χ) x) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [hsplit, hlevel, hih]
    symm
    refine sum_cut C (fun a => winCoeff cs χ C θ x a • winLift χ θ a)
      (fun a => θ + i < levIdx χ a ∨ levIdx χ a ≤ θ) (fun a => levIdx χ a = θ + 1 + i)
      (fun a => θ + (i + 1) < levIdx χ a ∨ levIdx χ a ≤ θ) ?_ ?_
    · intro a _
      constructor <;> intro h <;> omega
    · intro a _ h
      omega

private lemma win_cap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hLP : LevPart cs χ) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) (θ : ℕ) {a : B →₀ ℝ}
    (ha : a ∈ C) :
    winLift χ θ a = winLift χ (min θ (χ.order + 1)) a ∧
      dualRoot cs χ C θ a = dualRoot cs χ C (min θ (χ.order + 1)) a := by
  have hk := levIdx_le_order hLP hC ha
  set θ₀ := min θ (χ.order + 1)
  by_cases hle : levIdx χ a ≤ θ
  · have hle0 : levIdx χ a ≤ θ₀ := le_min hle hk
    constructor
    · rw [winLift, if_pos hle, winLift, if_pos hle0]
    · rw [dualRoot, if_pos hle, dualRoot, if_pos hle0]
      by_cases hbig : θ ≤ χ.order + 1
      · rw [show θ₀ = θ from min_eq_left hbig]
      · have hge : χ.order + 1 ≤ θ := by omega
        rw [show θ₀ = χ.order + 1 from min_eq_right hge, levRange_ge χ C (levIdx χ a) θ hge]
  · have hθle : θ ≤ χ.order + 1 := by omega
    rw [show θ₀ = θ from min_eq_left hθle]
    exact ⟨rfl, rfl⟩

private lemma window_telescope [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ))
    (hC : IsCluster χ C) (θ : ℕ) (hθ : θ ≤ χ.order + 1) (x : B →₀ ℝ) :
    x - CoxeterSystem.geometricRepresentation cs (cox χ) x =
      ∑ a ∈ C, winCoeff cs χ C θ x a • winLift χ θ a := by
  have hprod := window_prod cs χ hCF hLP C hC θ hθ
  have hfun : (fun j => j + (θ + 1 + 0)) = (fun j => j + (θ + 1)) := by
    funext j
    rw [Nat.add_zero]
  have hp : (((((List.range ((χ.order + 1) - θ)).map (fun j => j + (θ + 1 + 0))) ++
      List.range (θ + 1)).map (levelWord cs χ C θ)).reverse).prod * 1 = cox χ := by
    unfold cox
    rw [hfun, mul_one]
    exact hprod
  have hphase := phase_hi cs χ hCF hLO hLP C hC θ hθ ((χ.order + 1) - θ) 0 1 x
    (by omega) hp
  rw [F16.Glue.geometricRepresentation_one_apply] at hphase
  refine hphase.trans ?_
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [if_pos (by omega : θ + 0 < levIdx χ a ∨ levIdx χ a ≤ θ)]

private lemma window_sum [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ))
    (hC : IsCluster χ C) (θ : ℕ) (b : B →₀ ℝ) :
    b = ∑ a ∈ C, -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ a)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b))) •
        winLift χ θ a := by
  have hθ₀ : min θ (χ.order + 1) ≤ χ.order + 1 := min_le_right _ _
  have ht := window_telescope cs χ hCF hLO hLP C hC (min θ (χ.order + 1)) hθ₀ (xv χ b)
  have hx := F48.XApi.xv_spec cs χ b
  unfold winCoeff at ht
  unfold cox at ht
  conv_lhs => rw [← hx]
  rw [ht]
  refine Finset.sum_congr rfl ?_
  intro a ha
  obtain ⟨hw, hd⟩ := win_cap cs χ hLP hC θ ha
  rw [← hw, ← hd]

/-- (CF2) / (2.1), THE COORDINATE FORMULA: the window coordinates (T77's) of every vector `b` are
`g a = -⟨c x_b, ρ_a^∨⟩ = -2 B(ρ_a^(θ), c x_b)`. -/
theorem window_coeff_dualRoot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (θ : ℕ) (b : B →₀ ℝ) (g : (B →₀ ℝ) → ℝ) (hb : b = ∑ e ∈ C, g e • winLift χ θ e) (a : B →₀ ℝ) (ha : a ∈ C) :
    g a = -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ a)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b))) := by
  let coeff : (B →₀ ℝ) → ℝ := fun e =>
    -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ e)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)))
  let v : {x // x ∈ C} → (B →₀ ℝ) := fun i => winLift χ θ (i : B →₀ ℝ)
  have hexp : b = ∑ e ∈ C, coeff e • winLift χ θ e := by
    simpa [coeff] using window_sum cs χ hCF hLO hLP C hC θ b
  have hzero : ∑ e ∈ C, (g e - coeff e) • winLift χ θ e = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, ← hb, ← hexp, sub_self]
  have htop : (⊤ : Submodule ℝ (B →₀ ℝ)) ≤ Submodule.span ℝ (Set.range v) := by
    rw [top_le_iff, Submodule.eq_top_iff']
    intro x
    rw [window_sum cs χ hCF hLO hLP C hC θ x]
    refine Submodule.sum_mem _ ?_
    intro e he
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨e, he⟩, rfl⟩
  have hcard : Fintype.card {x // x ∈ C} = Module.finrank ℝ (B →₀ ℝ) := by
    rw [Fintype.card_coe, Module.finrank_finsupp_self]
    exact clusterPure_of_gamma cs χ C hC
  have hind : LinearIndependent ℝ v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard
  have hsum : ∑ i ∈ (Finset.univ : Finset {x // x ∈ C}),
      (g (i : B →₀ ℝ) - coeff (i : B →₀ ℝ)) • v i = 0 := by
    rw [← hzero]
    rw [← Finset.sum_coe_sort C (fun e => (g e - coeff e) • winLift χ θ e)]
  have hga : g a - coeff a = 0 :=
    (linearIndependent_iff'.mp hind) Finset.univ (fun i => g (i : B →₀ ℝ) - coeff (i : B →₀ ℝ))
      hsum ⟨a, ha⟩ (Finset.mem_univ _)
  simpa [coeff] using sub_eq_zero.mp hga

/-- (CF2), THE EXPANSION: every vector `b` is the combination of the window vectors with the coefficients
`-2 B(ρ_a^(θ), c x_b)` (the telescope of `window_coeff_dualRoot`). -/
theorem window_expand [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (θ : ℕ) (b : B →₀ ℝ) :
    b = ∑ a ∈ C, -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ a)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b))) • winLift χ θ a := by
  exact window_sum cs χ hCF hLO hLP C hC θ b

/-- (ORTH): `ω(w_e, ρ_a) = B(w_e, x_(ρ_a)) = δ_(e a) / 2` on the window `θ`. -/
theorem orth_dualRoot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (θ : ℕ) (e a : B →₀ ℝ) (he : e ∈ C) (ha : a ∈ C) :
    2 * F16.CoxeterMatrix.geometricForm M (winLift χ θ e) (xv χ (dualRoot cs χ C θ a)) = if e = a then 1 else 0 := by
  let g : (B →₀ ℝ) → ℝ := fun x => if x = e then 1 else 0
  have hb : winLift χ θ e = ∑ x ∈ C, g x • winLift χ θ x := by
    have hs := Finset.sum_eq_single_of_mem (f := fun x => g x • winLift χ θ x) e he
      (fun x _ hxe => by rw [show g x = 0 from if_neg hxe, zero_smul])
    rw [show g e = 1 from if_pos rfl, one_smul] at hs
    exact hs.symm
  have hcoeff := window_coeff_dualRoot cs χ hCF hLO hLP C hC θ (winLift χ θ e) g hb a ha
  have hcox := F48.XApi.geometricForm_cox_xv cs χ (dualRoot cs χ C θ a) (winLift χ θ e)
  have hcomm := F16.Glue.geometricForm_comm (M := M) (xv χ (dualRoot cs χ C θ a)) (winLift χ θ e)
  have hform : g a =
      2 * F16.CoxeterMatrix.geometricForm M (winLift χ θ e) (xv χ (dualRoot cs χ C θ a)) := by
    rw [hcoeff, hcox, hcomm]
    ring
  have hg : g a = if a = e then 1 else 0 := rfl
  have hswap : (if a = e then (1 : ℝ) else 0) = if e = a then 1 else 0 := by
    by_cases h : a = e
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [← hform, hg, hswap]

/-- The dual roots are roots. -/
theorem dualRoot_mem_roots [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ : ℕ) (a : B →₀ ℝ) (ha : a ∈ C) :
    dualRoot cs χ C θ a ∈ roots cs := by
  have hroot : a ∈ roots cs :=
    F48.RootApi.mem_roots_of_mem_aPos cs (mem_aPos_of_isCluster hC ha)
  by_cases hle : levIdx χ a ≤ θ
  · rw [dualRoot, if_pos hle]
    exact F16.Glue.geometricRepresentation_mem_roots cs _ hroot
  · rw [dualRoot, if_neg hle]
    exact (F16.Glue.neg_mem_roots_iff cs _).2
      (F16.Glue.geometricRepresentation_mem_roots cs _ hroot)

end LemmaWF

end HXT191
