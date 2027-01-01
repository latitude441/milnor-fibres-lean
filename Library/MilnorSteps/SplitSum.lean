/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.NoSyz

@[expose] public section

/-!
# Degrees, the forms `u_i`, and monomials in the basic invariants

HAND PROOF. Let `d_i = g δ_i` with one `δ_1 = 2` and the least odd `δ_o`. (1) `mo_even`, `mo_odd`: `g n` is a sum of degrees `d_i` if `n` is even, or if `n ≥ δ_o`: use `d_1` alone, or one `d_o` and `d_1`. The statements `al_e`, `al_e2`, `al_o` are this for `D - k`. (2) `u_i` is `p_i` minus a multiple of a comparison form of the same degree: `p_1^(δ_i/2)` for even `δ_i`, `p_o p_1^((δ_i - δ_o)/2)` for odd `δ_i`; for `i = o` compare `p_o²` with `p_1^(δ_o)`. The factor makes `u_i(x) = 0`. (3) `spanU`: the differentials of the `u_i`, `i ∈ J`, and of `p_1` span all differentials if those of the `p_i`, `i ∈ J`, do: solve the
definition of `u_i` for the differential of `p_i`; the differential of `p_o` comes from that of `p_o²`. (4) An element of the ring of degree `n` is a combination of the monomials of degree `n` in the `p_i` (`mono_ind`). So a form that divides a factor of each monomial divides the element (`dvd_mono`). If each monomial has two factors in `J`, then at a common zero of the `p_i`, `i ∈ J`, all partial derivatives of `f` are 0, so the common zero is 0 (`zo_of`). (5) `split_sum`, `count_par`, `count_od`, `count_le`: elementary counts for the number of the odd factors in a monomial: its parity and its bounds by the degree.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open MvPolynomial Matrix

variable {s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → PS s} {d : ι → ℕ}

abbrev Rg (p : ι → PS s) : Subalgebra ℂ (PS s) := Algebra.adjoin ℂ (Set.range p)

abbrev MO (d : ι → ℕ) (n : ℕ) : Prop := n ∈ AddSubmonoid.closure (Set.range d)

theorem pin (i : ι) : p i ∈ Rg p := Algebra.subset_adjoin ⟨i, rfl⟩

section numbers

variable {δ : ι → ℕ} {g N : ℕ} {i1 io : ι} (hδ : ∀ i, d i = g * δ i) (h1 : δ i1 = 2) (ho : δ io % 2 = 1)

include hδ h1 in
theorem mo_even {n : ℕ} (hn : n % 2 = 0) : MO d (g * n) := by
  have : g * n = (n / 2) • d i1 := by
    rw [hδ, h1, smul_eq_mul]
    have : n = 2 * (n / 2) := by omega
    conv_lhs => rw [this]
    ring
  rw [this]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i1)) _

include hδ h1 ho in
theorem mo_odd {n : ℕ} (hn : δ io ≤ n) : MO d (g * n) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact mo_even hδ h1 h
  · have : g * n = d io + g * (n - δ io) := by rw [hδ, ← mul_add]; congr 1; omega
    rw [this]
    exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure ⟨io, rfl⟩) (mo_even hδ h1 (by omega))

include hδ h1 in
theorem al_e {k κ : ℕ} (hg : 0 < g) (hk : k = g * κ) (hp : (N + κ) % 2 = 0) (hle : k ≤ g * N) : Al (MO d) (g * N) k := by
  have h2 : κ ≤ N := Nat.le_of_mul_le_mul_left (hk ▸ hle) hg
  exact ⟨g * (N - κ), mo_even hδ h1 (by omega), by rw [hk, ← mul_add]; congr 1; omega⟩

include hδ h1 in
theorem al_e2 {k κ : ℕ} (hg : 2 ≤ g) (hk : k = g * κ) (hp : (N + κ) % 2 = 0) (hle : k ≤ g * N + 2) : Al (MO d) (g * N) k := by
  refine al_e hδ h1 (by omega) hk hp ?_
  by_contra h
  have h2 : N < κ := by
    by_contra h3
    exact h (by rw [hk]; exact Nat.mul_le_mul_left g (by omega))
  have h3 : g * (N + 2) ≤ g * κ := Nat.mul_le_mul_left g (by omega)
  rw [mul_add] at h3
  omega

include hδ h1 ho in
theorem al_o {k κ : ℕ} (hg : 0 < g) (hk : k = g * κ) (hle : k + d io ≤ g * N) : Al (MO d) (g * N) k := by
  rw [hk, hδ, ← mul_add] at hle
  have h2 : κ + δ io ≤ N := Nat.le_of_mul_le_mul_left hle hg
  exact ⟨g * (N - κ), mo_odd hδ h1 ho (by omega), by rw [hk, ← mul_add]; congr 1; omega⟩

end numbers

section U

variable (p) (δ : ι → ℕ) (i1 io : ι)

def Pn (i : ι) : PS s := if i = io then p io ^ 2 else p i

def Qn (i : ι) : PS s := if i = io then p i1 ^ δ io else if δ i % 2 = 0 then p i1 ^ (δ i / 2) else p io * p i1 ^ ((δ i - δ io) / 2)

def Uu (x : Fin s → ℂ) (i : ι) : PS s := Pn p io i - C (eval x (Pn p io i) / eval x (Qn p δ i1 io i)) * Qn p δ i1 io i

def eu (d : ι → ℕ) (io i : ι) : ℕ := if i = io then 2 * d io else d i

variable {p δ i1 io}

variable {g : ℕ} (hδ : ∀ i, d i = g * δ i) (h1 : δ i1 = 2) (ho : δ io % 2 = 1) (hio : ∀ j, δ j % 2 = 1 → δ io ≤ δ j) (hp : ∀ i, (p i).IsHomogeneous (d i))

include hp in
theorem Pn_h (i : ι) : (Pn p io i).IsHomogeneous (eu d io i) := by
  unfold Pn eu
  split_ifs with h
  · have := (hp io).pow 2; rwa [mul_comm] at this
  · exact hp i

include hδ h1 ho hio hp in
theorem Qn_h (i : ι) : (Qn p δ i1 io i).IsHomogeneous (eu d io i) := by
  unfold Qn eu
  split_ifs with h h'
  · have := (hp i1).pow (δ io)
    rwa [show d i1 * δ io = 2 * d io by rw [hδ, hδ, h1]; ring] at this
  · have := (hp i1).pow (δ i / 2)
    rwa [show d i1 * (δ i / 2) = d i by
      rw [hδ, hδ, h1]
      have : δ i = 2 * (δ i / 2) := by omega
      conv_rhs => rw [this]
      ring] at this
  · have := (hp io).mul ((hp i1).pow ((δ i - δ io) / 2))
    have h2 := hio i (by omega)
    rwa [show d io + d i1 * ((δ i - δ io) / 2) = d i by
      rw [hδ, hδ, hδ, h1]
      have : δ i = δ io + 2 * ((δ i - δ io) / 2) := by omega
      conv_rhs => rw [this]
      ring] at this

include hδ h1 ho hio hp in
theorem Uu_h (x : Fin s → ℂ) (i : ι) : (Uu p δ i1 io x i).IsHomogeneous (eu d io i) := (Pn_h hp i).sub ((Qn_h hδ h1 ho hio hp i).C_mul _)

theorem Pn_mem (i : ι) : Pn p io i ∈ Rg p := by
  unfold Pn; split_ifs
  · exact Subalgebra.pow_mem _ (pin _) _
  · exact pin _

theorem Qn_mem (i : ι) : Qn p δ i1 io i ∈ Rg p := by
  unfold Qn; split_ifs
  · exact Subalgebra.pow_mem _ (pin _) _
  · exact Subalgebra.pow_mem _ (pin _) _
  · exact Subalgebra.mul_mem _ (pin _) (Subalgebra.pow_mem _ (pin _) _)

theorem Uu_mem (x : Fin s → ℂ) (i : ι) : Uu p δ i1 io x i ∈ Rg p := Subalgebra.sub_mem _ (Pn_mem i) (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Qn_mem i))

variable {x : Fin s → ℂ} (hx : ∀ i, eval x (p i) ≠ 0)

include hx in
theorem Qn_ne (i : ι) : eval x (Qn p δ i1 io i) ≠ 0 := by
  unfold Qn; split_ifs
  · rw [map_pow]; exact pow_ne_zero _ (hx _)
  · rw [map_pow]; exact pow_ne_zero _ (hx _)
  · rw [map_mul, map_pow]; exact mul_ne_zero (hx _) (pow_ne_zero _ (hx _))

include hx in
theorem Uu_0 (i : ι) : eval x (Uu p δ i1 io x i) = 0 := by
  rw [Uu, map_sub, map_mul, eval_C, div_mul_cancel₀ _ (Qn_ne hx i), sub_self]

include hx in
/-- **(3.1)** the differentials of the `u_i`, `i ∈ J`, and of `q` span -/
theorem spanU (J : Set ι) (hJ : io ∈ J ∨ ∀ i ∈ J, δ i % 2 = 0) (h : ⊤ ≤ Submodule.span ℂ ((fun i => gr (p i) x) '' J)) :
    ⊤ ≤ Submodule.span ℂ ((fun i => gr (Uu p δ i1 io x i) x) '' J ∪ {gr (p i1) x}) := by
  set W := Submodule.span ℂ ((fun i => gr (Uu p δ i1 io x i) x) '' J ∪ {gr (p i1) x}) with hW
  have hq : gr (p i1) x ∈ W := Submodule.subset_span (Or.inr rfl)
  have hqr : ∀ r, gr (p i1 ^ r) x ∈ W := fun r => by rw [gr_pow]; exact W.smul_mem _ hq
  have hU : ∀ i ∈ J, gr (Uu p δ i1 io x i) x ∈ W := fun i hi => Submodule.subset_span (Or.inl ⟨i, hi, rfl⟩)
  have hP : ∀ i, gr (Pn p io i) x = gr (Uu p δ i1 io x i) x + (eval x (Pn p io i) / eval x (Qn p δ i1 io i)) • gr (Qn p δ i1 io i) x := by
    intro i; rw [Uu, gr_sub, gr_Cmul, sub_add_cancel]
  have hO : io ∈ J → gr (p io) x ∈ W := by
    intro hi
    have h2 := hP io
    rw [show Pn p io io = p io ^ 2 from if_pos rfl, show Qn p δ i1 io io = p i1 ^ δ io from if_pos rfl, gr_pow] at h2
    have h3 : ((2 : ℕ) * eval x (p io) ^ (2 - 1) : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (hx io))
    rw [← W.smul_mem_iff h3, h2]
    exact W.add_mem (hU io hi) (W.smul_mem _ (hqr _))
  refine h.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨i, hi, rfl⟩
  change gr (p i) x ∈ W
  by_cases h2 : i = io
  · rw [h2]; exact hO (h2 ▸ hi)
  have h3 := hP i
  rw [show Pn p io i = p i from if_neg h2] at h3
  rw [h3]
  refine W.add_mem (hU i hi) (W.smul_mem _ ?_)
  unfold Qn
  rw [if_neg h2]
  split_ifs with h4
  · exact hqr _
  · rw [gr_mul]
    refine W.add_mem (W.smul_mem _ (hqr _)) (W.smul_mem _ (hO ?_))
    rcases hJ with hJ | hJ
    · exact hJ
    · exact absurd (hJ i hi) h4

end U

theorem mono_ind {f : PS s} {n : ℕ} (hp : ∀ i, (p i).IsHomogeneous (d i)) (hf : f ∈ Rg p) (hn : f.IsHomogeneous n) (S : Submodule ℂ (PS s))
    (h : ∀ μ : ι →₀ ℕ, ∑ i, μ i * d i = n → ∏ i, p i ^ μ i ∈ S) : f ∈ S := by
  refine (Submodule.span_le.2 ?_) (mono_span hp hf hn)
  rintro _ ⟨μ, hμ, rfl⟩
  exact h μ hμ

/-- if a form divides each monomial, it divides `f` -/
theorem dvd_mono {f A : PS s} {n : ℕ} (hp : ∀ i, (p i).IsHomogeneous (d i)) (hf : f ∈ Rg p) (hn : f.IsHomogeneous n)
    (h : ∀ μ : ι →₀ ℕ, ∑ i, μ i * d i = n → ∃ i, μ i ≠ 0 ∧ A ∣ p i) : A ∣ f := by
  have := mono_ind hp hf hn ((Ideal.span {A}).restrictScalars ℂ) fun μ hμ => by
    obtain ⟨i, h1, h2⟩ := h μ hμ
    exact Ideal.mem_span_singleton.2 (h2.trans ((dvd_pow_self _ h1).trans (Finset.dvd_prod_of_mem (fun i => p i ^ μ i) (Finset.mem_univ i))))
  exact Ideal.mem_span_singleton.1 this

/-- if each monomial has two factors in `J`, then the critical point 0 gives the common zero 0 -/
theorem zo_of {f : PS s} {n : ℕ} (hp : ∀ i, (p i).IsHomogeneous (d i)) (hf : f ∈ Rg p) (hn : f.IsHomogeneous n) (hc : Crit0 f) (J : Finset ι)
    (h : ∀ μ : ι →₀ ℕ, ∑ i, μ i * d i = n → 2 ≤ ∑ i ∈ J, μ i) : ZO p J := by
  intro y hy
  apply hc
  let S : Submodule ℂ (PS s) := { carrier := {P | gr P y = 0}, add_mem' := fun {a b} ha hb => by
                                    change gr (a + b) y = 0
                                    rw [gr_add, show gr a y = 0 from ha, show gr b y = 0 from hb, add_zero]
                                  zero_mem' := by funext l; simp [gr]
                                  smul_mem' := fun c a ha => by
                                    change gr (c • a) y = 0
                                    rw [smul_eq_C_mul, gr_Cmul, show gr a y = 0 from ha, smul_zero] }
  refine mono_ind hp hf hn S fun μ hμ => ?_
  change gr (∏ i, p i ^ μ i) y = 0
  have h2 := h μ hμ
  obtain ⟨i, hi, hi0⟩ : ∃ i ∈ J, μ i ≠ 0 := by
    by_contra h3
    push Not at h3
    rw [Finset.sum_eq_zero h3] at h2
    omega
  have h4 : ∏ j, p j ^ μ j = p i * (p i ^ (μ i - 1) * ∏ j ∈ Finset.univ.erase i, p j ^ μ j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc, ← pow_succ']
    congr 2; omega
  have h5 : eval y (p i ^ (μ i - 1) * ∏ j ∈ Finset.univ.erase i, p j ^ μ j) = 0 := by
    rw [map_mul, map_pow, map_prod]
    by_cases h6 : μ i = 1
    · obtain ⟨j, hj, hj0⟩ : ∃ j ∈ J.erase i, μ j ≠ 0 := by
        by_contra h3
        push Not at h3
        rw [← Finset.add_sum_erase J _ hi, Finset.sum_eq_zero h3] at h2
        omega
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hj, Finset.mem_univ j⟩) (by rw [map_pow, hy j (Finset.mem_of_mem_erase hj), zero_pow hj0]), mul_zero]
    · rw [hy i hi, zero_pow (by omega), zero_mul]
  rw [h4, gr_mul, h5, hy i hi, zero_smul, zero_smul, add_zero]

section count

variable (δ : ι → ℕ)

def Od : Finset ι := Finset.univ.filter fun i => δ i % 2 = 1

def Ev : Finset ι := Finset.univ.filter fun i => δ i % 2 = 0

variable {δ}

theorem mem_Od {i : ι} : i ∈ Od δ ↔ δ i % 2 = 1 := by simp [Od]

theorem mem_Ev {i : ι} : i ∈ Ev δ ↔ δ i % 2 = 0 := by simp [Ev]

theorem split_sum (φ : ι → ℕ) : ∑ i, φ i = ∑ i ∈ Od δ, φ i + ∑ i ∈ Ev δ, φ i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => δ i % 2 = 1)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i; simp [Ev]

theorem count_par (μ : ι → ℕ) : (∑ i, μ i * δ i) % 2 = (∑ i ∈ Od δ, μ i) % 2 := by
  rw [split_sum (δ := δ), Nat.add_mod, Finset.sum_nat_mod (Ev δ)]
  have h1 : ∑ i ∈ Ev δ, μ i * δ i % 2 = 0 := Finset.sum_eq_zero fun i hi => by rw [Nat.mul_mod, mem_Ev.1 hi, mul_zero, Nat.zero_mod]
  rw [h1, Finset.sum_nat_mod (Od δ), Finset.sum_nat_mod (Od δ) 2 μ]
  have h2 : ∑ i ∈ Od δ, μ i * δ i % 2 = ∑ i ∈ Od δ, μ i % 2 := Finset.sum_congr rfl fun i hi => by rw [Nat.mul_mod, mem_Od.1 hi, mul_one, Nat.mod_mod]
  rw [h2]; omega

theorem count_od {io : ι} (hio : ∀ j, δ j % 2 = 1 → d io ≤ d j) (μ : ι → ℕ) : (∑ i ∈ Od δ, μ i) * d io ≤ ∑ i ∈ Od δ, μ i * d i := by
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hio i (mem_Od.1 hi))

theorem count_le {h : ℕ} (hle : ∀ i, d i ≤ h) (S : Finset ι) (μ : ι → ℕ) : ∑ i ∈ S, μ i * d i ≤ (∑ i ∈ S, μ i) * h := by
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hle i)

end count

end PLUF

end
