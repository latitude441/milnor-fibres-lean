/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step72.Rot
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-!
# Window coordinates: the positive weights

HAND PROOF. Notation: `h` is the order of the product `c` of the two colour classes, `k_a` is the
level of `a`, and `x_a - c x_a = a`. The window that ends at `θ` replaces a root `a` by `a^ = a` if
`k_a ≤ θ` and by `a^ = -c⁻¹ a` if `k_a > θ`, with the sign `ε(a) = 1` or `-1`. The elapsed time
`E(a)` is `θ - k_a` in the first case and `θ - k_a + h + 2` in the second.

(1) For `θ = p + 1` with `p ≤ h + 1`: `0 ≤ E(a) ≤ h + 2`; `E(a) = 0` exactly if `k_a = p + 1`; `E(a)
= h + 2` exactly if `k_a = 0` and `p = h + 1`. This is integer arithmetic. For `1 ≤ E ≤ h + 1` the
number `sin(π E / (h + 2))` is positive.

(2) `window_zero_low`: let `b` have level `p`, and let `g` be its coordinates in the window `p + 1`
and `g'` those in the window `p`. The label of `b` can be computed with either window (hypothesis
`hSL`), and the vectors `x_a`, `a ∈ C`, are independent because they span and their number is the
dimension. So `ε(a) g_a = ε'(a) g'_a` for each `a`. Subtract the two expansions of `b`: only the
roots of level `p + 1` stay, and `∑ g_a (a - c⁻¹ a) = 0`. As `1 - c` is injective, `∑ g_a a = 0`.
The roots `a = (1 - c) x_a` are independent also, so `g_a = 0` for `k_a = p + 1`.

(3) `window_zero_top`: let `b` have level `h + 1`; then `b = -α_j` with `j` of the second colour.
Let `a = -α_i ∈ C` have level `0`. Each other root of `C` is compatible with `-α_i`, so its
coordinate at `i` is `0`. Compare the coordinates at `i` in `b = ∑ g_d d`: `0 = -g_a`.

(4) `window_support_sine_pos`: by (2) and (3), `g_a ≠ 0` excludes `E(a) = 0` and `E(a) = h + 2`, so
the sine is positive by (1). The facts on levels, labels and window coordinates that the theorems
use are named hypotheses here; other files of the folder prove them.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT65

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

noncomputable def chainV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  (chainU χ C θ)⁻¹ * (χ.prod true * χ.prod false)

noncomputable def labelY [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (p : ℕ)
    (b : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (chainV χ C (p + 1)) (xv χ b)

end Chain

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def ClusterSpans [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) = ⊤

end Inputs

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

noncomputable def winSign [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) : ℝ :=
  if levIdx χ a ≤ θ then 1 else -1

noncomputable def elapsed [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) : ℤ :=
  (θ : ℤ) - (if levIdx χ a ≤ θ then (levIdx χ a : ℤ) else (levIdx χ a : ℤ) - ((χ.order : ℤ) + 2))

end Window

section TheoremW3

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Every level index is at most `h + 1`. -/
theorem levIdx_le [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    levIdx χ a ≤ χ.order + 1 := by
  classical
  unfold levIdx
  split_ifs with h
  · exact (Nat.find_spec h).1
  · omega

/-- The elapsed time of a window ending at `p + 1` lies in `0 .. h + 2`. -/
theorem elapsed_mem [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (p : ℕ) (hp : p ≤ χ.order + 1)
    (a : B →₀ ℝ) :
    0 ≤ elapsed χ (p + 1) a ∧ elapsed χ (p + 1) a ≤ (χ.order : ℤ) + 2 := by
  have hk := levIdx_le χ a
  unfold elapsed
  split_ifs <;> push_cast <;> omega

/-- `E(a) = 0` exactly for the roots of level `p + 1`. -/
theorem elapsed_eq_zero_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (p : ℕ)
    (hp : p ≤ χ.order + 1) (a : B →₀ ℝ) :
    elapsed χ (p + 1) a = 0 ↔ levIdx χ a = p + 1 := by
  have hk := levIdx_le χ a
  unfold elapsed
  split_ifs <;> push_cast <;> omega

/-- `E(a) = h + 2` exactly for a root of level `0` in the window of a root of level `h + 1`. -/
theorem elapsed_eq_top_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (p : ℕ)
    (hp : p ≤ χ.order + 1) (a : B →₀ ℝ) :
    elapsed χ (p + 1) a = (χ.order : ℤ) + 2 ↔ levIdx χ a = 0 ∧ p = χ.order + 1 := by
  have hk := levIdx_le χ a
  unfold elapsed
  split_ifs <;> push_cast <;> omega

/-- The sine weights are positive on `1 .. h + 1`. -/
theorem sin_elapsed_pos [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : ℤ) (he1 : 1 ≤ e)
    (he2 : e ≤ (χ.order : ℤ) + 1) :
    0 < Real.sin (Real.pi * (e : ℝ) / ((χ.order : ℝ) + 2)) := by
  have hh : 0 ≤ (χ.order : ℝ) := Nat.cast_nonneg _
  have he : 0 < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
  have he' : (e : ℝ) ≤ (χ.order : ℝ) + 1 := by exact_mod_cast he2
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos Real.pi_pos he) (by linarith)
  · apply (div_lt_iff₀ (show 0 < (χ.order : ℝ) + 2 by linarith)).2
    nlinarith [Real.pi_pos]

lemma cluster_x_independent [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hCS : ClusterSpans χ) (hPURE : ClusterPure χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) :
    LinearIndependent ℝ (fun a : C => xv χ (a : B →₀ ℝ)) := by
  classical
  have hr : Set.range (fun a : C => xv χ (a : B →₀ ℝ)) = xv χ '' (C : Set (B →₀ ℝ)) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, a.property, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [hr, hCS C hC]
  · simpa only [Fintype.card_coe, Module.finrank_finsupp_self] using hPURE C hC

lemma cluster_root_independent [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hCS : ClusterSpans χ) (hPURE : ClusterPure χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) :
    LinearIndependent ℝ (fun a : C => (a : B →₀ ℝ)) := by
  let f : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := LinearMap.id -
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
  have hi := (cluster_x_independent cs χ hCS hPURE C hC).map' f
    (LinearMap.ker_eq_bot.mpr (F16.one_sub_cox_bijective cs χ).1.1)
  simpa only [Function.comp_def, f, LinearMap.sub_apply, LinearMap.id_apply,
    F48.XApi.xv_spec] using hi

lemma inv_cox_fixed_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (v : B →₀ ℝ)
    (hv : v - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ v = 0) :
    v = 0 := by
  have hf : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v = v := by
    calc
      _ = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
          (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ v) :=
        congrArg _ (sub_eq_zero.mp hv)
      _ = v := Glue.geometricRepresentation_apply_inv_apply cs _ _
  apply (F16.one_sub_cox_bijective cs χ).1.1
  simp only [LinearMap.sub_apply, LinearMap.id_apply, hf, map_zero, sub_self]

/-- (W3), E = 0: the window coordinates of a root `b` of level `p` vanish on the roots of `C` of level `p + 1`. -/
theorem window_zero_low [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hCS : ClusterSpans χ) (hPURE : ClusterPure χ)
    (hSL : ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (b : B →₀ ℝ) (p : ℕ), p ≤ χ.order + 1 → b ∈ lev χ p →
      labelY cs χ C p b = CoxeterSystem.geometricRepresentation cs (chainV χ C p) (xv χ b))
    (hEX : ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (v : B →₀ ℝ),
      ∃ g : (B →₀ ℝ) → ℝ, v = ∑ a ∈ C, g a • winLift χ θ a)
    (hWL : ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (v : B →₀ ℝ) (g : (B →₀ ℝ) → ℝ),
      v = ∑ a ∈ C, g a • winLift χ θ a →
      CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ v) =
        ∑ a ∈ C, (winSign χ θ a * g a) • xv χ a)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (b : B →₀ ℝ) (p : ℕ) (hp : p ≤ χ.order + 1)
    (hbp : b ∈ lev χ p) (g : (B →₀ ℝ) → ℝ) (hb : b = ∑ a ∈ C, g a • winLift χ (p + 1) a) :
    ∀ a ∈ C, levIdx χ a = p + 1 → g a = 0 := by
  classical
  obtain ⟨g', hb'⟩ := hEX C hC p b
  have hi := cluster_x_independent cs χ hCS hPURE C hC
  have heq : (∑ a ∈ C, (winSign χ (p + 1) a * g a) • xv χ a) =
      ∑ a ∈ C, (winSign χ p a * g' a) • xv χ a := by
    rw [← hWL C hC (p + 1) b g hb, ← hWL C hC p b g' hb']
    exact hSL C hC b p hp hbp
  have heq' : (∑ a : C, (winSign χ (p + 1) a * g a) • xv χ a) =
      ∑ a : C, (winSign χ p a * g' a) • xv χ a := by
    rw [Finset.sum_coe_sort C (fun a => (winSign χ (p + 1) a * g a) • xv χ a),
      Finset.sum_coe_sort C (fun a => (winSign χ p a * g' a) • xv χ a)]
    exact heq
  have hc : ∀ a ∈ C, winSign χ (p + 1) a * g a = winSign χ p a * g' a := by
    intro a ha
    exact hi.eq_coords_of_eq heq' ⟨a, ha⟩
  let q : (B →₀ ℝ) → ℝ := fun a => if levIdx χ a = p + 1 then g a else 0
  have hterm : ∀ a ∈ C, q a • (a - CoxeterSystem.geometricRepresentation cs
        (χ.prod true * χ.prod false)⁻¹ a) =
      g a • winLift χ (p + 1) a - g' a • winLift χ p a := by
    intro a ha
    have hh := hc a ha
    by_cases hk : levIdx χ a = p + 1
    · have hn : ¬levIdx χ a ≤ p := by omega
      have hl : levIdx χ a ≤ p + 1 := by omega
      simp only [winSign, if_pos hl, if_neg hn, one_mul, neg_one_mul] at hh
      have hg : g' a = -g a := by linarith
      simp [q, hk, winLift, hn, hg, smul_sub]
    · by_cases hl : levIdx χ a ≤ p
      · have hl' : levIdx χ a ≤ p + 1 := by omega
        simp only [winSign, if_pos hl, if_pos hl', one_mul] at hh
        simp [q, hk, winLift, hl, hl', hh]
      · have hl' : ¬levIdx χ a ≤ p + 1 := by omega
        simp only [winSign, if_neg hl, if_neg hl', neg_one_mul] at hh
        have hg : g a = g' a := by linarith
        simp [q, hk, winLift, hl, hl', hg]
  have hz : (∑ a ∈ C, q a • (a - CoxeterSystem.geometricRepresentation cs
      (χ.prod true * χ.prod false)⁻¹ a)) = 0 := by
    calc
      _ = (∑ a ∈ C, g a • winLift χ (p + 1) a) -
          ∑ a ∈ C, g' a • winLift χ p a := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl hterm
      _ = 0 := by rw [← hb, ← hb']; exact sub_self b
  have hv : (∑ a ∈ C, q a • a) = 0 := by
    apply inv_cox_fixed_zero cs χ
    simpa only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib] using hz
  have hri := cluster_root_independent cs χ hCS hPURE C hC
  have hq : ∀ a : C, q a = 0 :=
    (Fintype.linearIndependent_iff.mp hri) (fun a => q a)
      (by rw [Finset.sum_coe_sort C (fun a => q a • a)]; exact hv)
  intro a ha hk
  simpa only [q, hk, if_true] using hq ⟨a, ha⟩

/-- (W3), E = h + 2: the window coordinates of a root `b` of level `h + 1` vanish on the roots of `C` of level `0`. -/
theorem window_zero_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (b : B →₀ ℝ)
    (hb1 : b ∈ lev χ (χ.order + 1)) (g : (B →₀ ℝ) → ℝ)
    (hb : b = ∑ a ∈ C, g a • winLift χ (χ.order + 2) a) :
    ∀ a ∈ C, a ∈ lev χ 0 → g a = 0 := by
  classical
  have hroot : b = ∑ a ∈ C, g a • a := by
    calc
      b = _ := hb
      _ = _ := Finset.sum_congr rfl fun a _ => by
        rw [winLift, if_pos (show levIdx χ a ≤ χ.order + 2 from le_trans (levIdx_le χ a) (by omega))]
  rw [(F44.top_levels cs χ (F72.Rot.levelsL1_of cs hM χ)).2] at hb1
  obtain ⟨j, hj, rfl⟩ := hb1
  intro a ha ha0
  have ha0' : ∃ i, χ.colour i = false ∧ a = -simpleRoot i := by
    simpa [lev] using ha0
  obtain ⟨i, hi, rfl⟩ := ha0'
  have hji : j ≠ i := by intro h; subst j; rw [hi] at hj; contradiction
  have hgamma := (CpfApi.mem_gammaC_iff χ C).mp hC.1
  have hd : ∀ d ∈ C, d ≠ -simpleRoot i → d i = 0 := by
    intro d hd hne
    exact (F72.Rot.compat_neg_simpleRoot cs χ i (hgamma.1 hd)).mp
      (hgamma.2 _ ha d hd hne.symm)
  have hcoord := congrArg (fun v : B →₀ ℝ => v i) hroot
  have hs : (∑ d ∈ C, g d * d i) = -g (-simpleRoot i) := by
    rw [Finset.sum_eq_single (-simpleRoot i)]
    · simp [simpleRoot]
    · intro d hdC hne
      rw [hd d hdC hne, mul_zero]
    · exact fun hn => (hn ha).elim
  simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul] at hcoord
  rw [hs] at hcoord
  simpa [simpleRoot, hji, Ne.symm hji] using hcoord.symm

/-- THE WEIGHTS ARE POSITIVE ON THE SUPPORT (W3 + W2): `g a ≠ 0` gives `sin(π E(a)/(h+2)) > 0`. -/
theorem window_support_sine_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hCS : ClusterSpans χ) (hPURE : ClusterPure χ)
    (hSL : ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (b : B →₀ ℝ) (p : ℕ), p ≤ χ.order + 1 → b ∈ lev χ p →
      labelY cs χ C p b = CoxeterSystem.geometricRepresentation cs (chainV χ C p) (xv χ b))
    (hEX : ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (v : B →₀ ℝ),
      ∃ g : (B →₀ ℝ) → ℝ, v = ∑ a ∈ C, g a • winLift χ θ a)
    (hWL : ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (v : B →₀ ℝ) (g : (B →₀ ℝ) → ℝ),
      v = ∑ a ∈ C, g a • winLift χ θ a →
      CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ v) =
        ∑ a ∈ C, (winSign χ θ a * g a) • xv χ a)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (b : B →₀ ℝ) (p : ℕ) (hp : p ≤ χ.order + 1)
    (hbp : b ∈ lev χ p) (g : (B →₀ ℝ) → ℝ) (hb : b = ∑ a ∈ C, g a • winLift χ (p + 1) a) :
    ∀ a ∈ C, g a ≠ 0 → 0 < Real.sin (Real.pi * (elapsed χ (p + 1) a : ℝ) / ((χ.order : ℝ) + 2)) := by
  classical
  intro a ha hga
  have he := elapsed_mem χ p hp a
  have h0 : elapsed χ (p + 1) a ≠ 0 := by
    intro he0
    exact hga (window_zero_low cs χ hCS hPURE hSL hEX hWL C hC b p hp hbp g hb a ha
      ((elapsed_eq_zero_iff χ p hp a).mp he0))
  have ht : elapsed χ (p + 1) a ≠ (χ.order : ℤ) + 2 := by
    intro het
    obtain ⟨hk, hpt⟩ := (elapsed_eq_top_iff χ p hp a).mp het
    subst p
    have ha0 := (hSPEC (((CpfApi.mem_gammaC_iff χ C).mp hC.1).1 ha)).2
    rw [hk] at ha0
    exact hga (window_zero_top cs hM χ C hC b hbp g hb a ha ha0)
  exact sin_elapsed_pos χ _ (by omega) (by omega)

end TheoremW3

end HXT65
