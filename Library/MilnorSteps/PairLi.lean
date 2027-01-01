/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.SplitSum

@[expose] public section

/-!
# Forms with an `A₃` point: the choice of the coordinates for two degrees

HAND PROOF. `Two` fixes the data: invariants `p_i` of degree `d_i = g δ_i ≤ h`, an index `1` with `δ_1 = 2`, the least odd `δ_o`, and a general point `x`. The forms `u_i` are 0 at `x`. (1) `pick`: from the `u_i` one can choose `s - 1` with independent differentials, which contain a given independent part. (2) `alE`, `alO`: `D - k` is the degree of a monomial that is not 0 at `x` if `k` has the right parity and `k ≤ D`, or if `k + d_o ≤ D`. (3) `odd_ex`: let `D = gN` with `N` odd. If all odd `u_j`, `j ≠ o`, had the differential 0, each odd `p_j` would be a multiple
of `p_o`, so `p_o` would divide each monomial of the irreducible form `f` of degree `D`; the degrees exclude this. (4) `main_j`, `main_o`: with an odd `u_j` among the chosen forms the form `F1` applies; the degrees are checked with `D ≥ 3h + 2`. (5) `m5`: for `D ≥ 5h + 2` all cases have enough room: `N` even or odd, `o` chosen or not. (6) For the form `f'` of degree `h + 2` with 0 as the only critical point: the parity of the number of odd factors in a monomial and the bound `d_i ≤ h` show which monomials occur. So the even invariants (`zoE`), or a set `E₁` together with the
odd ones (`zoU`), have only the common zero 0, and some `u_v`, `v ∈ E₁`, has a differential that is not 0 (`v_ex`), because else `p_1` would divide the irreducible form `f'`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open MvPolynomial Matrix

variable {s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → PS s} {d : ι → ℕ}

theorem pair_li {Λ V : Type} [AddCommGroup V] [Module ℂ V] (v : Λ → V) {a b : Λ} (ha : v a ≠ 0) (hb : v b ∉ Submodule.span ℂ {v a}) : LinearIndepOn ℂ v {a, b} := by
  have hab : a ≠ b := fun h => hb (h ▸ Submodule.mem_span_singleton_self _)
  rw [LinearIndepOn.pair_iff _ hab]
  intro r t h
  have ht : t = 0 := by
    by_contra ht
    apply hb
    rw [Submodule.mem_span_singleton]
    refine ⟨-(t⁻¹ * r), ?_⟩
    have : v b = t⁻¹ • (t • v b) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [this, eq_neg_of_add_eq_zero_right h]
    module
  rw [ht, zero_smul, add_zero] at h
  exact ⟨(smul_eq_zero.1 h).resolve_right ha, ht⟩

theorem one_li {Λ V : Type} [AddCommGroup V] [Module ℂ V] (v : Λ → V) {a : Λ} (ha : v a ≠ 0) : LinearIndepOn ℂ v {a} := by
  rw [linearIndepOn_singleton_iff]; exact ha

/-- the data for `t = 2` at a general point -/
structure Two (p : ι → PS s) (d δ : ι → ℕ) (i1 io : ι) (g h : ℕ) (x : Fin s → ℂ) : Prop where
  hs : 3 ≤ s
  hg : 0 < g
  hδ : ∀ i, d i = g * δ i
  h1 : δ i1 = 2
  h2 : ∀ i, 2 ≤ δ i
  ho : δ io % 2 = 1
  hio : ∀ j, δ j % 2 = 1 → δ io ≤ δ j
  hp : ∀ i, (p i).IsHomogeneous (d i)
  hle : ∀ i, d i ≤ h
  hx : ∀ i, eval x (p i) ≠ 0
  spn : ∀ J : Finset ι, ZO p J → ⊤ ≤ Submodule.span ℂ ((fun i => gr (p i) x) '' (J : Set ι))
  wrn : ∀ i l, eval x (wr (Pn p io i) (Qn p δ i1 io i) l) = 0 → wr (Pn p io i) (Qn p δ i1 io i) l = 0

namespace Two

variable {δ : ι → ℕ} {i1 io : ι} {g h N : ℕ} {x : Fin s → ℂ} (T : Two p d δ i1 io g h x)

include T

theorem dio : ∀ j, δ j % 2 = 1 → d io ≤ d j := fun j hj => by rw [T.hδ, T.hδ]; exact Nat.mul_le_mul_left g (T.hio j hj)

theorem do3 : 3 * g ≤ d io := by
  rw [T.hδ, mul_comm]; exact Nat.mul_le_mul_left g (by have := T.h2 io; have := T.ho; omega)

theorem d1 : d i1 = 2 * g := by rw [T.hδ, T.h1, mul_comm]

theorem mo (n : ℕ) (hn : MO d n) : ∃ A ∈ Rg p, A.IsHomogeneous n ∧ eval x A ≠ 0 := by
  obtain ⟨A, h1, h2, h3⟩ := mo_ex T.hp hn; exact ⟨A, h1, h2, h3 x T.hx⟩

theorem q0 : gr (p i1) x ⬝ᵥ x ≠ 0 := by
  rw [euler (T.hp i1), T.d1]
  exact mul_ne_zero (by exact_mod_cast (show 2 * g ≠ 0 by have := T.hg; omega)) (T.hx i1)

/-- a selection of `k` of the `u_i` -/
theorem pick (J : Finset ι) (hJ : io ∈ J ∨ ∀ i ∈ J, δ i % 2 = 0) (h : ⊤ ≤ Submodule.span ℂ ((fun i => gr (p i) x) '' (J : Set ι))) (A : Set ι) (hA : A ⊆ (J : Set ι))
    (hli : LinearIndepOn ℂ (fun i => gr (Uu p δ i1 io x i) x) A) :
    ∃ τ : Finset ι, A ⊆ (τ : Set ι) ∧ τ ⊆ J ∧ LinearIndepOn ℂ (fun i => gr (Uu p δ i1 io x i) x) (τ : Set ι) ∧ τ.card + 1 = s := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := sel (Uu p δ i1 io x) (J : Set ι) A (fun l _ => by rw [euler (Uu_h T.hδ T.h1 T.ho T.hio T.hp x l), Uu_0 T.hx, mul_zero]) T.q0
    (spanU T.hx _ (by simpa using hJ) h) hA hli
  exact ⟨τ, h1, by exact_mod_cast h2, h3, h4⟩

/-- the same, with the span of the `u_i` as the input -/
theorem pick' (S : Set ι) (h : ⊤ ≤ Submodule.span ℂ ((fun i => gr (Uu p δ i1 io x i) x) '' S ∪ {gr (p i1) x})) (A : Set ι) (hA : A ⊆ S)
    (hli : LinearIndepOn ℂ (fun i => gr (Uu p δ i1 io x i) x) A) :
    ∃ τ : Finset ι, A ⊆ (τ : Set ι) ∧ (τ : Set ι) ⊆ S ∧ LinearIndepOn ℂ (fun i => gr (Uu p δ i1 io x i) x) (τ : Set ι) ∧ τ.card + 1 = s :=
  sel (Uu p δ i1 io x) S A (fun l _ => by rw [euler (Uu_h T.hδ T.h1 T.ho T.hio T.hp x l), Uu_0 T.hx, mul_zero]) T.q0 h hA hli

/-- the form of Lemma 4 -/
theorem f1 {τ : Finset ι} (hli : LinearIndepOn ℂ (fun i => gr (Uu p δ i1 io x i) x) (τ : Set ι)) (hk : τ.card + 1 = s) (a b : ι) (ha : a ∈ τ) (hb : b ∈ τ) (hab : a ≠ b)
    (h0 : Al (MO d) (g * N) (2 * eu d io a)) (h1 : Al (MO d) (g * N) (eu d io a + 2 * eu d io b)) (hc : ∀ l ∈ τ, l ≠ a → l ≠ b → Al (MO d) (g * N) (2 * eu d io l)) : A3Form (Rg p) (g * N) x :=
  F1 (Rg p) (MO d) T.mo (Uu p δ i1 io x) (eu d io) (fun l => Uu_mem x l) (Uu_h T.hδ T.h1 T.ho T.hio T.hp x) (Uu_0 T.hx) hli hk a b ha hb hab h0 h1 hc

theorem alE {k κ : ℕ} (hk : k = g * κ) (hp : (N + κ) % 2 = 0) (hle : k ≤ g * N) : Al (MO d) (g * N) k := al_e T.hδ T.h1 T.hg hk hp hle

theorem alE2 {k κ : ℕ} (hg : 2 ≤ g) (hk : k = g * κ) (hp : (N + κ) % 2 = 0) (hle : k ≤ g * N + 2) : Al (MO d) (g * N) k := al_e2 T.hδ T.h1 hg hk hp hle

theorem alO {k κ : ℕ} (hk : k = g * κ) (hle : k + d io ≤ g * N) : Al (MO d) (g * N) k := al_o T.hδ T.h1 T.ho T.hg hk hle

theorem eu_o : eu d io io = 2 * d io := if_pos rfl

omit T in
theorem eu_n {l : ι} (h : l ≠ io) : eu d io l = d l := if_neg h

theorem e2 (l : ι) : 2 * d l = g * (2 * δ l) := by rw [T.hδ]; ring

theorem e3 (a b : ι) : d a + 2 * d b = g * (δ a + 2 * δ b) := by rw [T.hδ, T.hδ]; ring

theorem prp {i : ι} (h : gr (Uu p δ i1 io x i) x = 0) : ∃ c, Pn p io i = C c * Qn p δ i1 io i :=
  prop_at (Pn_h T.hp i) (Qn_h T.hδ T.h1 T.ho T.hio T.hp i) (Qn_ne T.hx i) (T.wrn i) h

/-- **(3.2)** if `D` is odd, some odd `u_j` has a differential that is not 0 -/
theorem odd_ex (hN : N % 2 = 1) (hD : h < g * N) {f : PS s} (hf : f ∈ Rg p) (hfh : f.IsHomogeneous (g * N)) (hfi : Irreducible f) : ∃ j, δ j % 2 = 1 ∧ j ≠ io ∧ gr (Uu p δ i1 io x j) x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : p io ∣ f := dvd_mono T.hp hf hfh fun μ hμ => by
    have h2 : ∑ i, μ i * δ i = N := by
      have : g * ∑ i, μ i * δ i = g * N := by rw [← hμ, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [T.hδ]; ring
      exact Nat.eq_of_mul_eq_mul_left T.hg this
    have h3 := count_par (δ := δ) μ
    rw [h2, hN] at h3
    obtain ⟨j, hj, hj0⟩ : ∃ j ∈ Od δ, μ j ≠ 0 := by
      by_contra h4
      push Not at h4
      rw [Finset.sum_eq_zero h4] at h3
      omega
    refine ⟨j, hj0, ?_⟩
    by_cases hjo : j = io
    · rw [hjo]
    obtain ⟨c, hc⟩ := T.prp (hcon j (mem_Od.1 hj) hjo)
    rw [show Pn p io j = p j from if_neg hjo, Qn, if_neg hjo, if_neg (by rw [mem_Od.1 hj]; norm_num)] at hc
    rw [hc]
    exact ⟨C c * p i1 ^ ((δ j - δ io) / 2), by ring⟩
  have h2 := dvd_deg hfi hfh (T.hp io) (by have := T.do3; have := T.hg; omega) h1
  have := T.hle io
  omega

/-- **(3.3)** -/
theorem main_j (hN : N % 2 = 1) (hD : 3 * h + 2 ≤ g * N) {τ : Finset ι} (hli : LinearIndepOn ℂ (fun i => gr (Uu p δ i1 io x i) x) (τ : Set ι)) (hk : τ.card + 1 = s) {j : ι} (hj : j ∈ τ) (hjo : δ j % 2 = 1)
    (hio' : io ∉ τ) : A3Form (Rg p) (g * N) x := by
  have hne : ∀ l ∈ τ, l ≠ io := fun l hl e => hio' (e ▸ hl)
  obtain ⟨l, hl, hlj⟩ := Finset.exists_mem_ne (show 1 < τ.card by have := T.hs; omega) j
  have hL := T.hle
  have hb := hL io
  refine T.f1 hli hk j l hj hl hlj.symm ?_ ?_ fun a ha _ _ => ?_
  · rw [eu_n (hne j hj)]; exact T.alO (T.e2 j) (by have := hL j; omega)
  · rw [eu_n (hne j hj), eu_n (hne l hl)]; exact T.alE (T.e3 j l) (by omega) (by have := hL j; have := hL l; omega)
  · rw [eu_n (hne a ha)]; exact T.alO (T.e2 a) (by have := hL a; omega)

/-- `u_o` in the basis, `D` odd: the two forms of 4.2 (i), (ii) and 4.3 -/
theorem main_o (hN : N % 2 = 1) (hD : 3 * h + 2 ≤ g * N) {τ : Finset ι} (hli : LinearIndepOn ℂ (fun i => gr (Uu p δ i1 io x i) x) (τ : Set ι)) (hk : τ.card + 1 = s) {j : ι} (hj : j ∈ τ) (hjo : δ j % 2 = 1) (hjn : j ≠ io)
    (hio' : io ∈ τ) (hA : Al (MO d) (g * N) (d j + 2 * (2 * d io))) (hB : 5 * d io ≤ g * N) : A3Form (Rg p) (g * N) x := by
  have hL := T.hle
  have hb := hL io
  have a4 : Al (MO d) (g * N) (2 * (2 * d io)) := T.alO (κ := 4 * δ io) (by rw [T.hδ]; ring) (by omega)
  have aj : Al (MO d) (g * N) (2 * d j) := T.alO (T.e2 j) (by have := hL j; omega)
  by_cases hl : ∃ l ∈ τ, l ≠ j ∧ l ≠ io
  · obtain ⟨l, hl, hlj, hlo⟩ := hl
    refine T.f1 hli hk j l hj hl hlj.symm ?_ ?_ fun a ha _ _ => ?_
    · rw [eu_n hjn]; exact aj
    · rw [eu_n hjn, eu_n hlo]; exact T.alE (T.e3 j l) (by omega) (by have := hL j; have := hL l; omega)
    · by_cases hao : a = io
      · rw [hao, T.eu_o]; exact a4
      · rw [eu_n hao]; exact T.alO (T.e2 a) (by have := hL a; omega)
  · push Not at hl
    refine T.f1 hli hk j io hj hio' hjn ?_ ?_ fun a ha h1 h2 => absurd (hl a ha h1) h2
    · rw [eu_n hjn]; exact aj
    · rw [eu_n hjn, T.eu_o]; exact hA

/-- **Theorem 3 for `m ≥ 5`** (4.3) -/
theorem m5 (hD : 5 * h + 2 ≤ g * N) (hz : ZO p Finset.univ) {f : PS s} (hf : f ∈ Rg p) (hfh : f.IsHomogeneous (g * N)) (hfi : Irreducible f) : A3Form (Rg p) (g * N) x := by
  have hL := T.hle
  have hb := hL io
  rcases Nat.mod_two_eq_zero_or_one N with hN | hN
  · obtain ⟨τ, -, -, hli, hk⟩ := T.pick Finset.univ (Or.inl (Finset.mem_univ _)) (T.spn _ hz) ∅ (Set.empty_subset _) (linearIndepOn_empty _ _)
    have hc : 1 < τ.card := by have := T.hs; omega
    by_cases ho : io ∈ τ
    · obtain ⟨l, hl, hlo⟩ := Finset.exists_mem_ne hc io
      refine T.f1 hli hk io l ho hl hlo.symm ?_ ?_ fun a ha hao _ => ?_
      · rw [T.eu_o]; exact T.alE (κ := 4 * δ io) (by rw [T.hδ]; ring) (by omega) (by omega)
      · rw [T.eu_o, eu_n hlo]; exact T.alE (κ := 2 * δ io + 2 * δ l) (by rw [T.hδ, T.hδ]; ring) (by omega) (by have := hL l; omega)
      · rw [eu_n hao]; exact T.alE (T.e2 a) (by omega) (by have := hL a; omega)
    · have hne : ∀ l ∈ τ, l ≠ io := fun l hl e => ho (e ▸ hl)
      obtain ⟨a, ha, b, hb', hab⟩ := Finset.one_lt_card.1 hc
      refine T.f1 hli hk a b ha hb' hab ?_ ?_ fun c hc _ _ => ?_
      · rw [eu_n (hne a ha)]; exact T.alO (T.e2 a) (by have := hL a; omega)
      · rw [eu_n (hne a ha), eu_n (hne b hb')]; exact T.alO (T.e3 a b) (by have := hL a; have := hL b; omega)
      · rw [eu_n (hne c hc)]; exact T.alO (T.e2 c) (by have := hL c; omega)
  · obtain ⟨j, hj, hjn, hj0⟩ := T.odd_ex hN (by omega) hf hfh hfi
    obtain ⟨τ, hA, -, hli, hk⟩ := T.pick Finset.univ (Or.inl (Finset.mem_univ _)) (T.spn _ hz) {j} (by simp) (one_li _ hj0)
    have hjt : j ∈ τ := by simpa using hA
    by_cases ho : io ∈ τ
    · refine T.main_o hN (by omega) hli hk hjt hj hjn ho (T.alE (κ := δ j + 4 * δ io) (by rw [T.hδ, T.hδ io]; ring) (by omega) (by have := hL j; omega)) (by omega)
    · exact T.main_j hN (by omega) hli hk hjt hj ho

section lev1

variable {H' : ℕ} (hH : h + 2 = g * H') {f' : PS s} (hf : f' ∈ Rg p) (hfh : f'.IsHomogeneous (h + 2)) (hfc : Crit0 f')

theorem par {μ : ι → ℕ} {n N' : ℕ} (hn : n = g * N') (hμ : ∑ i, μ i * d i = n) : (∑ i ∈ Od δ, μ i) % 2 = N' % 2 := by
  have h2 : ∑ i, μ i * δ i = N' := by
    have : g * ∑ i, μ i * δ i = g * N' := by rw [← hn, ← hμ, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [T.hδ]; ring
    exact Nat.eq_of_mul_eq_mul_left T.hg this
  rw [← count_par μ, h2]

include hH hf hfh hfc in
/-- `h + 2` even and `2 d_o > h + 2`: the even invariants have only the common zero 0 -/
theorem zoE (he : H' % 2 = 0) (h2 : h + 2 < 2 * d io) : ZO p (Ev δ) := by
  refine zo_of T.hp hf hfh hfc _ fun μ hμ => ?_
  have h3 := T.par hH hμ
  have h4 := count_od T.dio μ
  have h5 := split_sum (δ := δ) fun i => μ i * d i
  have h6 := count_le T.hle (Ev δ) μ
  rw [hμ] at h5
  have h7 : ∑ i ∈ Od δ, μ i = 0 := by
    by_contra h8
    have h9 : 2 ≤ ∑ i ∈ Od δ, μ i := by omega
    have := Nat.mul_le_mul_right (d io) h9
    omega
  have h8 : ∑ i ∈ Od δ, μ i * d i = 0 := Finset.sum_eq_zero fun i hi => by rw [Finset.sum_eq_zero_iff.1 h7 i hi, zero_mul]
  by_contra h9
  have h10 := Nat.mul_le_mul_right h (show ∑ i ∈ Ev δ, μ i ≤ 1 by omega)
  omega

/-- the set `E₁` -/
def E1 (d δ : ι → ℕ) (io : ι) (h : ℕ) : Finset ι := Finset.univ.filter fun i => δ i % 2 = 0 ∧ d i + d io ≤ h + 2

omit T in
theorem mem_E1 {i : ι} : i ∈ E1 d δ io h ↔ δ i % 2 = 0 ∧ d i + d io ≤ h + 2 := by simp [E1]

include hH in
/-- `h + 2` odd and `3 d_o > h + 2`: the monomials of the good form of level 1 -/
theorem mon1 (hH1 : H' % 2 = 1) (h3 : h + 2 < 3 * d io) {μ : ι → ℕ} (hμ : ∑ i, μ i * d i = h + 2) : ∑ i ∈ Od δ, μ i = 1 ∧ (∀ i, μ i ≠ 0 → i ∈ E1 d δ io h ∪ Od δ) ∧ ∃ v ∈ E1 d δ io h, μ v ≠ 0 := by
  have h4 := T.par hH hμ
  have h5 := count_od T.dio μ
  have h6 := split_sum (δ := δ) fun i => μ i * d i
  have h7 := count_le T.hle (Od δ) μ
  rw [hμ] at h6
  have h8 : ∑ i ∈ Od δ, μ i = 1 := by
    by_contra h8
    have h9 : 3 ≤ ∑ i ∈ Od δ, μ i := by omega
    have := Nat.mul_le_mul_right (d io) h9
    omega
  rw [h8, one_mul] at h5 h7
  have key : ∀ i, δ i % 2 = 0 → μ i ≠ 0 → i ∈ E1 d δ io h := by
    intro i hi hi0
    refine mem_E1.2 ⟨hi, ?_⟩
    have h9 : μ i * d i ≤ ∑ i ∈ Ev δ, μ i * d i := Finset.single_le_sum (f := fun i => μ i * d i) (fun _ _ => Nat.zero_le _) (mem_Ev.2 hi)
    have h10 : d i ≤ μ i * d i := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨h8, fun i hi => ?_, ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one (δ i) with h9 | h9
    · exact Finset.mem_union_left _ (key i h9 hi)
    · exact Finset.mem_union_right _ (mem_Od.2 h9)
  · by_contra h9
    push Not at h9
    have : ∑ i ∈ Ev δ, μ i * d i = 0 := Finset.sum_eq_zero fun i hi => by
      by_cases h10 : μ i = 0
      · rw [h10, zero_mul]
      · exact absurd (h9 i (key i (mem_Ev.1 hi) h10)) h10
    omega

include hH hf hfh hfc in
theorem zoU (hH1 : H' % 2 = 1) (h3 : h + 2 < 3 * d io) : ZO p (E1 d δ io h ∪ Od δ) := by
  refine zo_of T.hp hf hfh hfc _ fun μ hμ => ?_
  obtain ⟨h4, -, v, hv, hv0⟩ := T.mon1 hH hH1 h3 hμ
  have hd : Disjoint (E1 d δ io h) (Od δ) := Finset.disjoint_left.2 fun i h5 h6 => by
    have := (mem_E1.1 h5).1; have := mem_Od.1 h6; omega
  rw [Finset.sum_union hd, h4]
  have := Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) hv
  have h5 : 1 ≤ μ v := by omega
  omega

include hH hf hfh hfc in
theorem v_ex (hH1 : H' % 2 = 1) (h3 : h + 2 < 3 * d io) : ∃ v ∈ E1 d δ io h, gr (Uu p δ i1 io x v) x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : p i1 ∣ f' := dvd_mono T.hp hf hfh fun μ hμ => by
    obtain ⟨-, -, v, hv, hv0⟩ := T.mon1 hH hH1 h3 hμ
    refine ⟨v, hv0, ?_⟩
    have hv2 := (mem_E1.1 hv).1
    have hvn : v ≠ io := fun e => by rw [e, T.ho] at hv2; omega
    obtain ⟨c, hc⟩ := T.prp (hcon v hv)
    rw [show Pn p io v = p v from if_neg hvn, Qn, if_neg hvn, if_pos hv2] at hc
    rw [hc]
    exact Dvd.dvd.mul_left (dvd_pow_self _ (by have := T.h2 v; omega)) _
  have h2 := dvd_deg (irr T.hs (by omega) hfh hfc) hfh (T.hp i1) (by have := T.d1; have := T.hg; omega) h1
  have := T.hle i1
  omega

end lev1

end Two

end PLUF

end
