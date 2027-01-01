/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OmDSmulLeft
public import Library.MilnorTools.PhiConj
public import Library.MilnorTools.SmallEx
public import Library.MilnorTools.SlopeBound

@[expose] public section

/-!
# Flat fields of the type D connection at real points

HAND PROOF. For a real vector field `w` on a set `S` of real points `z` with `z_j ≠ z_k` and `z_j ≠
-z_k` for `j ≠ k`, the flat equation is `∂_ξ w = σ Ω_z(ξ) w`, where `Ω_z(ξ)` is the sum over the
roots `z_j ± z_k` with the weight `m`. The real form of `Ω` is the restriction of the complex form
(`OmR_eq`).

(1) On an open convex set `S` of regular points there is a flat field with a given value at one
point: take the complex flat field on the convex set of the points with real part in `S` and its
real part (`rf_exists`). (2) `Ω_z(ξ)` is symmetric for the standard pairing. So if `L` is flat for
`-σ` and `w` for `σ`, the derivative of `⟨L, w⟩` along a segment is `0`, and `⟨L, w⟩` is constant on
`S` (`RF.pair`). (3) Two flat fields for `σ` with one common value agree on `S`: pair them with the
flat fields for `-σ` that have the unit vectors as values at the second point (`RF.unique`).

(4) A flat field for `-1` along a segment satisfies the differential equation of the complex form
(`RF.seg`). (5) As `Ω_z(ξ) z = m (n - 1) ξ`, a flat field `w` for `σ = 1` satisfies `∂_ξ ⟨z, w(z)⟩ =
(m (n - 1) + 1) ⟨ξ, w(z)⟩` (`RF.grad`). So up to this constant `w` is the gradient of the function
`⟨z, w(z)⟩`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology ComplexConjugate

namespace DNPOS

variable {n : ℕ}

abbrev RV (n : ℕ) := Fin n → ℝ

/-- the real form of `OmD` -/
noncomputable def OmR (m : ℕ) (z ξ W : RV n) (k : Fin n) : ℝ :=
  ∑ j, if j = k then 0 else (m / 2) * ((ξ k - ξ j) / (z k - z j) * (W k - W j) + (ξ k + ξ j) / (z k + z j) * (W k + W j))

theorem OmR_eq (m : ℕ) (z ξ W : RV n) (k : Fin n) : OmD m (Zc z) (Zc ξ) (Zc W) k = (OmR m z ξ W k : ℂ) := by
  unfold OmD OmR
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [Zc]

theorem OmR_re (m : ℕ) (z ξ : RV n) (W : CV n) (k : Fin n) : (OmD m (Zc z) (Zc ξ) W k).re = OmR m z ξ (fun k => (W k).re) k := by
  unfold OmD OmR
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · have : (m / 2 : ℂ) * ((Zc ξ k - Zc ξ j) / (Zc z k - Zc z j) * (W k - W j) + (Zc ξ k + Zc ξ j) / (Zc z k + Zc z j) * (W k + W j)) =
        ((m / 2 * ((ξ k - ξ j) / (z k - z j)) : ℝ) : ℂ) * (W k - W j) + ((m / 2 * ((ξ k + ξ j) / (z k + z j)) : ℝ) : ℂ) * (W k + W j) := by
      simp only [Zc]; push_cast; ring
    rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; simp; ring

/-- a real flat field -/
def RF (σ : ℝ) (m : ℕ) (w : RV n → RV n) (S : Set (RV n)) : Prop :=
  ∀ x ∈ S, ∀ k, ∃ D : RV n →L[ℝ] ℝ, HasFDerivAt (fun x => w x k) D x ∧ ∀ ξ, D ξ = σ * OmR m x ξ (w x) k

/-- regular real points -/
def RegR (n : ℕ) : Set (RV n) := {z | ∀ j k, j ≠ k → z k - z j ≠ 0 ∧ z k + z j ≠ 0}

noncomputable def ZcL : RV n →L[ℝ] CV n := ContinuousLinearMap.pi fun k => Complex.ofRealCLM.comp (ContinuousLinearMap.proj k)

noncomputable def ReL : CV n →L[ℝ] RV n := ContinuousLinearMap.pi fun k => Complex.reCLM.comp (ContinuousLinearMap.proj k)

theorem rf_exists (σ : ℝ) (m : ℕ) {S : Set (RV n)} (hS : IsOpen S) (hc : Convex ℝ S) (hr : S ⊆ RegR n) {x₀ : RV n} (h0 : x₀ ∈ S) (w₀ : RV n) :
    ∃ w : RV n → RV n, w x₀ = w₀ ∧ RF σ m w S := by
  let U : Set (CV n) := ReL ⁻¹' S
  have hU : IsOpen U := hS.preimage ReL.continuous
  have hUc : Convex ℝ U := hc.is_linear_preimage ReL.toLinearMap.isLinear
  have hUr : U ⊆ RegS n := fun z hz j k hjk => by
    obtain ⟨h1, h2⟩ := hr hz j k hjk
    refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
    · have := congrArg Complex.re h; rw [Complex.sub_re] at this; exact this
    · have := congrArg Complex.re h; rw [Complex.add_re] at this; exact this
  have hmem : ∀ x ∈ S, Zc x ∈ U := fun x hx => by
    show ReL (Zc x) ∈ S; have : ReL (Zc x) = x := by funext k; rfl
    rw [this]; exact hx
  obtain ⟨Φ, h1, h2⟩ := fl_exists (σ : ℂ) m hU hUc hUr (hmem _ h0) (Zc w₀)
  refine ⟨fun x k => (Φ (Zc x) k).re, by funext k; simp only [h1]; rfl, fun x hx k => ?_⟩
  obtain ⟨D, h3, h4⟩ := h2 _ (hmem x hx) k
  refine ⟨Complex.reCLM.comp ((D.restrictScalars ℝ).comp ZcL), ?_, fun ξ => ?_⟩
  · exact Complex.reCLM.hasFDerivAt.comp x ((h3.restrictScalars ℝ).comp x ZcL.hasFDerivAt)
  · show (D (Zc ξ)).re = _
    rw [h4, Complex.re_ofReal_mul, OmR_re]

def bpR (l w : RV n) : ℝ := ∑ k, l k * w k

theorem bpR_eq (l w : RV n) : bp (Zc l) (Zc w) = (bpR l w : ℂ) := by unfold bp bpR; simp [Zc]

theorem OmR_symm (m : ℕ) (z ξ l w : RV n) : bpR (OmR m z ξ l) w = bpR l (OmR m z ξ w) := by
  have h := OmD_symm m (Zc z) (Zc ξ) (Zc l) (Zc w)
  have e1 : OmD m (Zc z) (Zc ξ) (Zc l) = Zc (OmR m z ξ l) := funext fun k => OmR_eq m z ξ l k
  have e2 : OmD m (Zc z) (Zc ξ) (Zc w) = Zc (OmR m z ξ w) := funext fun k => OmR_eq m z ξ w k
  rw [e1, e2, bpR_eq, bpR_eq] at h; exact_mod_cast h

theorem RF.along {σ : ℝ} {m : ℕ} {w : RV n → RV n} {S : Set (RV n)} (H : RF σ m w S) {γ : ℝ → RV n} {t : ℝ} {ξ : RV n} (hz : γ t ∈ S) (hγ : HasDerivAt γ ξ t) (k : Fin n) :
    HasDerivAt (fun t => w (γ t) k) (σ * OmR m (γ t) ξ (w (γ t)) k) t := by
  obtain ⟨D, h, h1⟩ := H (γ t) hz k
  rw [← h1 ξ]; exact h.comp_hasDerivAt t hγ

theorem rline (z z' : RV n) (t : ℝ) : HasDerivAt (fun t : ℝ => z + t • (z' - z)) (z' - z) t := by
  have h := ((hasDerivAt_id t).smul_const (z' - z)).const_add z
  simpa using h

theorem RF.pair {σ : ℝ} {m : ℕ} {L w : RV n → RV n} {S : Set (RV n)} (hc : Convex ℝ S) (hL : RF (-σ) m L S) (hw : RF σ m w S) {z z' : RV n} (hz : z ∈ S) (hz' : z' ∈ S) :
    bpR (L z') (w z') = bpR (L z) (w z) := by
  let γ : ℝ → RV n := fun t => z + t • (z' - z)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht => hc.add_smul_sub_mem hz hz' ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => bpR (L (γ t)) (w (γ t))) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun t => bpR (L (γ t)) (w (γ t))) (∑ k, ((-σ * OmR m (γ t) (z' - z) (L (γ t)) k) * w (γ t) k + L (γ t) k * (σ * OmR m (γ t) (z' - z) (w (γ t)) k))) t :=
      HasDerivAt.fun_sum fun k _ => (hL.along (hγ t ht) (rline z z' t) k).mul (hw.along (hγ t ht) (rline z z' t) k)
    convert h1 using 1
    have h2 := OmR_symm m (γ t) (z' - z) (L (γ t)) (w (γ t))
    unfold bpR at h2
    rw [Finset.sum_add_distrib]
    have e1 : ∑ k, -σ * OmR m (γ t) (z' - z) (L (γ t)) k * w (γ t) k = -σ * ∑ k, OmR m (γ t) (z' - z) (L (γ t)) k * w (γ t) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, L (γ t) k * (σ * OmR m (γ t) (z' - z) (w (γ t)) k) = σ * ∑ k, L (γ t) k * OmR m (γ t) (z' - z) (w (γ t)) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, h2]; ring
  have h3 := constant_of_has_deriv_right_zero (f := fun t => bpR (L (γ t)) (w (γ t))) (a := 0) (b := 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  simpa [γ] using h3

/-- two vectors with the same pairings are equal -/
theorem bpR_ext {a b : RV n} (h : ∀ k, bpR (Pi.single k 1) a = bpR (Pi.single k 1) b) : a = b := by
  funext k; have := h k; simpa [bpR, Pi.single_apply] using this

theorem RF.unique {σ : ℝ} {m : ℕ} {w w' : RV n → RV n} {S : Set (RV n)} (hS : IsOpen S) (hc : Convex ℝ S) (hr : S ⊆ RegR n) (h1 : RF σ m w S) (h2 : RF σ m w' S)
    {z₀ z : RV n} (h0 : z₀ ∈ S) (hz : z ∈ S) (h : w z₀ = w' z₀) : w z = w' z := by
  refine bpR_ext fun k => ?_
  obtain ⟨L, h3, h4⟩ := rf_exists (-σ) m hS hc hr hz (Pi.single k 1)
  have h5 := RF.pair hc h4 h1 h0 hz
  have h6 := RF.pair hc h4 h2 h0 hz
  rw [h3] at h5 h6
  rw [h5, h6, h]

theorem RF.cont {σ : ℝ} {m : ℕ} {w : RV n → RV n} {S : Set (RV n)} (H : RF σ m w S) {z : RV n} (hz : z ∈ S) : ContinuousAt w z :=
  continuousAt_pi.2 fun k => by obtain ⟨D, h, _⟩ := H z hz k; exact h.continuousAt

theorem RF.mono {σ : ℝ} {m : ℕ} {w : RV n → RV n} {S T : Set (RV n)} (H : RF σ m w S) (h : T ⊆ S) : RF σ m w T := fun z hz => H z (h hz)

theorem Zc_RegS {z : RV n} (hz : z ∈ RegR n) : Zc z ∈ RegS n := fun j k hjk => by
  obtain ⟨h1, h2⟩ := hz j k hjk
  simp only [Zc]; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- a real dual flat field on a segment -/
theorem RF.seg {m : ℕ} {L : RV n → RV n} {S : Set (RV n)} (hr : S ⊆ RegR n) (hc : Convex ℝ S) (H : RF (-1) m L S) {z z' : RV n} (hz : z ∈ S) (hz' : z' ∈ S) :
    Seg m (fun t => Zc (z + t • (z' - z))) (fun t => Zc (L (z + t • (z' - z)))) (Zc (z' - z)) := by
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (z' - z) ∈ S := fun t ht => hc.add_smul_sub_mem hz hz' ht
  refine ⟨fun t _ k => ((hasDerivAt_pi.1 (rline z z' t)) k).ofReal_comp, fun t ht k => ?_, fun t ht => Zc_RegS (hr (hγ t ht))⟩
  have h1 := (H.along (hγ t ht) (rline z z' t) k).ofReal_comp
  refine h1.congr_deriv ?_
  rw [OmR_eq]; push_cast; ring

/-- the flat function -/
theorem RF.grad {m : ℕ} {w : RV n → RV n} {S : Set (RV n)} (hr : S ⊆ RegR n) (H : RF 1 m w S) {γ : ℝ → RV n} {t : ℝ} {ξ : RV n} (hz : γ t ∈ S) (hγ : HasDerivAt γ ξ t) :
    HasDerivAt (fun t => bpR (γ t) (w (γ t))) ((m * (n - 1 : ℕ) + 1) * bpR ξ (w (γ t))) t := by
  have h1 : HasDerivAt (fun t => bpR (γ t) (w (γ t))) (∑ k, (ξ k * w (γ t) k + γ t k * (1 * OmR m (γ t) ξ (w (γ t)) k))) t :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 hγ k).mul (H.along hz hγ k)
  convert h1 using 1
  have h2 := OmR_symm m (γ t) ξ (γ t) (w (γ t))
  have h3 : OmR m (γ t) ξ (γ t) = fun k => (m * (n - 1 : ℕ) : ℝ) * ξ k := by
    funext k
    have h4 := OmD_self m (z := Zc (γ t)) (fun j k hjk => Zc_RegS (hr hz) j k hjk) (Zc ξ) k
    rw [OmR_eq] at h4
    simp only [Zc] at h4
    exact_mod_cast h4
  rw [h3] at h2
  rw [Finset.sum_add_distrib]
  simp only [one_mul]
  unfold bpR at h2 ⊢
  rw [← h2, add_mul, one_mul, add_comm, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

end DNPOS
