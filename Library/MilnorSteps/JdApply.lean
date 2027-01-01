/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.PairLi

@[expose] public section

/-!
# The existence of a form with an `A₃` point: the case `m = 3` in the arithmetic of two degrees

HAND PROOF. The structure `Two` fixes invariants `p_i` of degrees `d_i = g δ_i`, an index `1` with `δ_1 = 2`, an odd `δ_o` that is the least odd one, and a general point `x`. The forms `u_i` are 0 at `x`, and `A3Form` asks for an invariant form of degree `D = gN = 3h + 2` with an `A₃` point at `x`. The forms `F1`, `F2` of the preceding files give such a form when `s - 1` of the `u_i` have independent differentials at `x` and certain
degrees `D - k` are degrees of monomials that are not 0 at `x`; this is a condition of size and parity on `k`. (1) `mono_der`: the logarithmic rule for a derivation on a monomial, by induction. (2) `m3odd`, `N` odd: there is an odd `u_j`, `j ≠ o`, with a differential that is not 0. If `3 d_o ≤ h + 2`, or `H'` is even and `2 d_o ≤ h + 2`, choose the `u_i` with `j` among them and use one of the two forms, according to whether `o` is chosen. If `H'` is even and `2 d_o > h + 2`,
the even invariants have only the common zero 0, so all the chosen `u_i` can have `i ≠ o`. If `H'` is odd and `3 d_o > h + 2`, there is an even `u_v` of small degree with a differential that is not 0. If a pair (odd, even) has independent differentials, `F1` or `F2` applies. (3) Else all these differentials are on one line, and `s = 3`. `no3` excludes this: with the derivation `T ↦ det(dp_1, dp_v, dT)` the hypotheses on the minors give
`p_o D f' = f' D p_o` for the invariant form `f'` of degree `h + 2`. As `f'` is irreducible and does not divide `p_o`, it divides `D f'`, and by `kos` the forms `p_1` and `p_v` have powers that are proportional. Then the differential of `u_v` at `x` is 0, against the choice of `v`. (4) `m3even`, `N` and `H'` even: if `2 d_o > h + 2`, choose all `u_i` even and use `F1`. Else `u_o` has a differential that is not 0, because `p_o²` is not a constant times an odd power of
the irreducible form `p_1` (`odd_pow`), and `F1` applies with `o` as the first index.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open MvPolynomial Matrix

variable {s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → PS s} {d : ι → ℕ}

theorem mn_comb {K : Type} [CommRing K] {s : ℕ} (A B C : Fin s → K) (a b c : Fin s) (P Q R w : Fin s → K) (α β α' β' γ : K) (hB : B = α • w + β • A) (hC : C = α' • w + β' • A + γ • R) :
    mn A B C a b c = γ * mn A B R a b c := by
  subst hB hC
  simp [mn]; ring

/-- the derivation `T ↦` minor of `q, P, T` -/
def Jd (q P : PS s) (a b c : Fin s) : Derivation ℂ (PS s) (PS s) :=
  (pderiv b q * pderiv c P - pderiv c q * pderiv b P) • pderiv a + (pderiv c q * pderiv a P - pderiv a q * pderiv c P) • pderiv b + (pderiv a q * pderiv b P - pderiv b q * pderiv a P) • pderiv c

theorem Jd_apply (q P T : PS s) (a b c : Fin s) : Jd q P a b c T = mn (dP q) (dP P) (dP T) a b c := by
  simp [Jd, mn, dP]; ring

/-- the logarithmic rule for a monomial -/
theorem mono_der (D : Derivation ℂ (PS s) (PS s)) (P0 : PS s) (π μ : ι → ℕ) (h : ∀ i, μ i = 0 ∨ P0 * D (p i) = (π i : PS s) * p i * D P0) (S : Finset ι) :
    P0 * D (∏ i ∈ S, p i ^ μ i) = ((∑ i ∈ S, μ i * π i : ℕ) : PS s) * (∏ i ∈ S, p i ^ μ i) * D P0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 : P0 * D (p a ^ μ a) = ((μ a * π a : ℕ) : PS s) * p a ^ μ a * D P0 := by
      rcases h a with h2 | h2
      · rw [h2]; simp
      · by_cases h3 : μ a = 0
        · rw [h3]; simp
        rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
        have h4 : p a ^ μ a = p a ^ (μ a - 1) * p a := by rw [← pow_succ]; congr 1; omega
        push_cast
        rw [h4]
        linear_combination ((μ a : PS s) * p a ^ (μ a - 1)) * h2
    push_cast at h1 ih ⊢
    linear_combination (p a ^ μ a) * ih + (∏ i ∈ S, p i ^ μ i) * h1

namespace Two

variable {δ : ι → ℕ} {i1 io : ι} {g h N : ℕ} {x : Fin s → ℂ} (T : Two p d δ i1 io g h x)

include T

theorem grU {i : ι} (hi : i ≠ io) : gr (p i) x = gr (Uu p δ i1 io x i) x + (eval x (p i) / eval x (Qn p δ i1 io i)) • gr (Qn p δ i1 io i) x := by
  have : Uu p δ i1 io x i = p i - C (eval x (p i) / eval x (Qn p δ i1 io i)) * Qn p δ i1 io i := by rw [Uu, show Pn p io i = p i from if_neg hi]
  rw [this, gr_sub, gr_Cmul, sub_add_cancel]

/-- 4.2 (iii), the case `dim E = 3` does not occur -/
theorem no3 (hs3 : s = 3) {H' : ℕ} (hH : h + 2 = g * H') {f' : PS s} (hf : f' ∈ Rg p) (hfh : f'.IsHomogeneous (h + 2)) (hfc : Crit0 f') (hH1 : H' % 2 = 1) (h3 : h + 2 < 3 * d io)
    {v : ι} (hv : v ∈ E1 d δ io h) (hv0 : gr (Uu p δ i1 io x v) x ≠ 0) (w : Fin s → ℂ) (hE : ∀ i ∈ E1 d δ io h, gr (Uu p δ i1 io x i) x ∈ Submodule.span ℂ {w})
    (hO : ∀ j, δ j % 2 = 1 → j ≠ io → gr (Uu p δ i1 io x j) x ∈ Submodule.span ℂ {w})
    (tE : ∀ v i a b c, eval x (mn (dP (p i1)) (dP (p v)) (dP (p i)) a b c) = 0 → mn (dP (p i1)) (dP (p v)) (dP (p i)) a b c = 0)
    (tO : ∀ v j a b c, eval x (p io * mn (dP (p i1)) (dP (p v)) (dP (p j)) a b c - p j * mn (dP (p i1)) (dP (p v)) (dP (p io)) a b c) = 0 →
      p io * mn (dP (p i1)) (dP (p v)) (dP (p j)) a b c - p j * mn (dP (p i1)) (dP (p v)) (dP (p io)) a b c = 0) : False := by
  subst hs3
  have hEn : ∀ i ∈ E1 d δ io h, i ≠ io := fun i hi e => by have := (mem_E1.1 hi).1; rw [e, T.ho] at this; omega
  have hEg : ∀ i ∈ E1 d δ io h, ∃ α β : ℂ, gr (p i) x = α • w + β • gr (p i1) x := by
    intro i hi
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 (hE i hi)
    have h4 := T.grU (hEn i hi)
    rw [← hα, Qn, if_neg (hEn i hi), if_pos (mem_E1.1 hi).1, gr_pow, smul_smul] at h4
    exact ⟨α, _, h4⟩
  obtain ⟨α, β, hvg⟩ := hEg v hv
  have mE : ∀ i ∈ E1 d δ io h, mn (dP (p i1)) (dP (p v)) (dP (p i)) 0 1 2 = 0 := by
    intro i hi
    apply tE
    obtain ⟨α', β', hig⟩ := hEg i hi
    rw [ev_mn, mn_comb (gr (p i1) x) (gr (p v) x) (gr (p i) x) 0 1 2 0 0 0 w α β α' β' 0 hvg (by rw [hig]; simp), zero_mul]
  have mO : ∀ j, δ j % 2 = 1 → p io * mn (dP (p i1)) (dP (p v)) (dP (p j)) 0 1 2 = p j * mn (dP (p i1)) (dP (p v)) (dP (p io)) 0 1 2 := by
    intro j hj
    by_cases hjo : j = io
    · rw [hjo]
    refine sub_eq_zero.1 (tO v j 0 1 2 ?_)
    obtain ⟨α', hα'⟩ := Submodule.mem_span_singleton.1 (hO j hj hjo)
    have h4 := T.grU hjo
    rw [← hα', Qn, if_neg hjo, if_neg (by omega), gr_mul, gr_pow] at h4
    set r := (δ j - δ io) / 2
    have h5 := mn_comb (gr (p i1) x) (gr (p v) x) (gr (p j) x) 0 1 2 0 0 (gr (p io) x) w α β α'
      (eval x (p j) / eval x (p io * p i1 ^ r) * (eval x (p io) * (r * eval x (p i1) ^ (r - 1)))) (eval x (p j) / eval x (p io * p i1 ^ r) * eval x (p i1 ^ r)) hvg (by rw [h4]; module)
    rw [map_sub, map_mul, map_mul, ev_mn, ev_mn, h5]
    have e1 := T.hx io
    have e2 : eval x (p i1 ^ r) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ (T.hx i1)
    rw [map_mul]
    field_simp
    ring
  let D := Jd (p i1) (p v) 0 1 2
  have key : p io * D f' = f' * D (p io) := by
    let S : Submodule ℂ (PS 3) := { carrier := {F | p io * D F = F * D (p io)}, add_mem' := fun {a b} ha hb => by
                                      change p io * D (a + b) = (a + b) * D (p io)
                                      rw [map_add, mul_add, add_mul, show p io * D a = _ from ha, show p io * D b = _ from hb]
                                    zero_mem' := by change p io * D 0 = 0 * D (p io); simp
                                    smul_mem' := fun c a ha => by
                                      change p io * D (c • a) = (c • a) * D (p io)
                                      rw [D.map_smul, mul_smul_comm, show p io * D a = _ from ha, smul_mul_assoc] }
    refine mono_ind T.hp hf hfh S fun μ hμ => ?_
    change p io * D _ = _ * D (p io)
    obtain ⟨h4, h5, -⟩ := T.mon1 hH hH1 h3 hμ
    have h6 := mono_der (p := p) D (p io) (fun i => δ i % 2) μ (fun i => by
      by_cases h7 : μ i = 0
      · exact Or.inl h7
      · right
        rcases Finset.mem_union.1 (h5 i h7) with h8 | h8
        · rw [(mem_E1.1 h8).1, Jd_apply, mE i h8]; simp
        · rw [mem_Od.1 h8, Jd_apply, Jd_apply, mO i (mem_Od.1 h8)]; simp) Finset.univ
    have h7 : ∑ i, μ i * (δ i % 2) = 1 := by
      rw [split_sum (δ := δ), ← h4]
      have e1 : ∑ i ∈ Ev δ, μ i * (δ i % 2) = 0 := Finset.sum_eq_zero fun i hi => by rw [mem_Ev.1 hi, mul_zero]
      rw [e1, add_zero]
      exact Finset.sum_congr rfl fun i hi => by rw [mem_Od.1 hi, mul_one]
    rw [h7, Nat.cast_one, one_mul] at h6
    exact h6
  have hirr := irr T.hs (by omega) hfh hfc
  have hdv : f' ∣ D f' := by
    have h4 : f' ∣ p io * D f' := ⟨_, key⟩
    rcases hirr.prime.dvd_or_dvd h4 with h5 | h5
    · exfalso
      obtain ⟨B, hB⟩ := h5
      have hpo : p io ≠ 0 := fun e => T.hx io (by rw [e, map_zero])
      have hB0 : B ≠ 0 := fun e => hpo (by rw [hB, e, mul_zero])
      have h6 := (T.hp io).totalDegree hpo
      rw [hB, totalDegree_mul_of_isDomain hirr.ne_zero hB0, hfh.totalDegree hirr.ne_zero] at h6
      have := T.hle io
      omega
    · exact h5
  rw [Jd_apply] at hdv
  have hvE := mem_E1.1 hv
  have hd1 := T.d1
  have hd3 := T.do3
  have hgp := T.hg
  have hdv0 : 0 < d v := by rw [T.hδ]; exact Nat.mul_pos hgp (by have := T.h2 v; omega)
  have h7 := kos (a := d i1) (b := d v) (n := h + 2) (by omega) hdv0 (by omega) (T.hp i1) (T.hp v) hfh hfc hirr.ne_zero hdv
  apply hv0
  have hvn := hEn v hv
  have hr : δ v = 2 * (δ v / 2) := by omega
  set r := δ v / 2 with hr'
  have hr1 : 1 ≤ r := by have := T.h2 v; omega
  have hdr : d v = r * d i1 := by rw [T.hδ, T.hδ, T.h1, hr]; ring
  have hU : Uu p δ i1 io x v = p v - C (eval x (p v) / eval x (p i1 ^ r)) * p i1 ^ r := by
    rw [Uu, show Pn p io v = p v from if_neg hvn, Qn, if_neg hvn, if_pos hvE.1]
  rw [hU, gr_sub, gr_Cmul, gr_pow]
  funext l
  have h8 := congrArg (eval x) (h7 l)
  rw [hdr] at h8
  simp only [map_mul, map_natCast, Nat.cast_mul] at h8
  have h9 : (d i1 : ℂ) ≠ 0 := by exact_mod_cast (show d i1 ≠ 0 by omega)
  have h10 : eval x (p i1) * eval x (pderiv l (p v)) = r * eval x (p v) * eval x (pderiv l (p i1)) := mul_left_cancel₀ h9 (by linear_combination h8)
  have e1 := T.hx i1
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, gr, map_pow]
  have e2 : eval x (p i1) ^ r = eval x (p i1) ^ (r - 1) * eval x (p i1) := by rw [← pow_succ]; congr 1; omega
  have e3 : eval x (p i1) ^ (r - 1) ≠ 0 := pow_ne_zero _ e1
  rw [e2]
  field_simp
  linear_combination h10

/-- **Theorem 3 for `m = 3`, and Theorem 1 for odd `h`** (4.2) -/
theorem m3odd (hD : g * N = 3 * h + 2) (hN : N % 2 = 1) {H' : ℕ} (hH : h + 2 = g * H') (hg2 : 2 ≤ g ∨ ∀ i, d i = 2 → i = i1) (hz : ZO p Finset.univ)
    {f : PS s} (hf : f ∈ Rg p) (hfh : f.IsHomogeneous (g * N)) (hfi : Irreducible f) {f' : PS s} (hf' : f' ∈ Rg p) (hfh' : f'.IsHomogeneous (h + 2)) (hfc : Crit0 f')
    (tE : ∀ v i a b c, eval x (mn (dP (p i1)) (dP (p v)) (dP (p i)) a b c) = 0 → mn (dP (p i1)) (dP (p v)) (dP (p i)) a b c = 0)
    (tO : ∀ v j a b c, eval x (p io * mn (dP (p i1)) (dP (p v)) (dP (p j)) a b c - p j * mn (dP (p i1)) (dP (p v)) (dP (p io)) a b c) = 0 →
      p io * mn (dP (p i1)) (dP (p v)) (dP (p j)) a b c - p j * mn (dP (p i1)) (dP (p v)) (dP (p io)) a b c = 0) : A3Form (Rg p) (g * N) x := by
  have hL := T.hle
  have hb := hL io
  have hgp := T.hg
  have hd3 := T.do3
  have hd1 := T.d1
  obtain ⟨j, hj, hjn, hj0⟩ := T.odd_ex hN (by omega) hf hfh hfi
  have hg1 : g = 1 → H' % 2 = 1 := by
    intro e; rw [e] at hD hH; omega
  by_cases hsm : 3 * d io ≤ h + 2 ∨ (H' % 2 = 0 ∧ 2 * d io ≤ h + 2)
  · obtain ⟨τ, hA, -, hli, hk⟩ := T.pick Finset.univ (Or.inl (Finset.mem_univ _)) (T.spn _ hz) {j} (by simp) (one_li _ hj0)
    have hjt : j ∈ τ := by simpa using hA
    by_cases ho : io ∈ τ
    · have hjh := hL j
      have hκ : d j + 2 * (2 * d io) = g * (δ j + 4 * δ io) := by rw [T.hδ, T.hδ io]; ring
      have h5 : 5 * d io ≤ g * N := by
        rcases hsm with h4 | ⟨h4, h5⟩
        · omega
        · have : 2 ≤ g := by
            rcases Nat.lt_or_ge g 2 with h6 | h6
            · have := hg1 (by omega); omega
            · exact h6
          omega
      refine T.main_o hN (by omega) hli hk hjt hj hjn ho ?_ h5
      rcases hsm with h4 | ⟨h4, h5⟩
      · exact T.alE hκ (by omega) (by omega)
      · have : 2 ≤ g := by
          rcases Nat.lt_or_ge g 2 with h6 | h6
          · have := hg1 (by omega); omega
          · exact h6
        exact T.alE2 this hκ (by omega) (by omega)
    · exact T.main_j hN (by omega) hli hk hjt hj ho
  push Not at hsm
  obtain ⟨hs1, hs2⟩ := hsm
  rcases Nat.mod_two_eq_zero_or_one H' with he | he
  · have hZ := T.zoE hH hf' hfh' hfc he (hs2 he)
    have hsp := spanU (δ := δ) (i1 := i1) (io := io) T.hx _ (Or.inr fun i hi => mem_Ev.1 (by simpa using hi)) (T.spn _ hZ)
    obtain ⟨τ, hA, hS, hli, hk⟩ := T.pick' {i | i ≠ io} (hsp.trans (Submodule.span_mono (Set.union_subset_union_left _ (Set.image_mono fun i hi (e : i = io) => by
      have h4 := mem_Ev.1 (show i ∈ Ev δ by simpa using hi); rw [e, T.ho] at h4; omega)))) {j} (by simpa using hjn) (one_li _ hj0)
    exact T.main_j hN (by omega) hli hk (by simpa using hA) hj (fun h4 => hS h4 rfl)
  · obtain ⟨v, hv, hv0⟩ := T.v_ex hH hf' hfh' hfc he (by omega)
    have hZ := T.zoU hH hf' hfh' hfc he (by omega)
    have fin : ∀ j' v', δ j' % 2 = 1 → j' ≠ io → v' ∈ E1 d δ io h → gr (Uu p δ i1 io x v') x ≠ 0 → LinearIndepOn ℂ (fun i => gr (Uu p δ i1 io x i) x) {j', v'} → A3Form (Rg p) (g * N) x := by
      intro j' v' hj' hjn' hv' hv0' hli0
      have hvE := mem_E1.1 hv'
      have hvn' : v' ≠ io := fun e => by have := hvE.1; rw [e, T.ho] at this; omega
      obtain ⟨τ, hA, -, hli, hk⟩ := T.pick Finset.univ (Or.inl (Finset.mem_univ _)) (T.spn _ hz) {j', v'} (by simp) hli0
      have hjt : j' ∈ τ := hA (by simp)
      have hvt : v' ∈ τ := hA (by simp)
      by_cases ho : io ∈ τ
      · have hjh := hL j'
        have hp3 : d io ≤ h - 2 ∨ 2 ≤ g := by
          rcases hg2 with h4 | h4
          · exact Or.inr h4
          · rcases Nat.lt_or_ge g 2 with h6 | h6
            · left
              have e1 : g = 1 := by omega
              have hδo := T.hδ io
              have hδv := T.hδ v'
              rw [e1, one_mul] at hδo hδv
              have hho := T.ho
              have hv2 := T.h2 v'
              by_contra h7
              have h8 : d v' = 2 := by
                rw [e1, one_mul] at hH; omega
              have h9 := h4 v' h8
              apply hv0'
              rw [h9, Uu, show Pn p io i1 = p i1 from if_neg (h9 ▸ hvn'), Qn, if_neg (h9 ▸ hvn'), if_pos (by rw [T.h1]), T.h1]
              have e2 := T.hx i1
              have : p i1 - C (eval x (p i1) / eval x (p i1 ^ (2 / 2))) * p i1 ^ (2 / 2) = 0 := by
                simp [div_self e2]
              rw [this]; funext l; simp [gr]
            · exact Or.inr h6
        have hκ : 2 * d io + 2 * d v' = g * (2 * δ io + 2 * δ v') := by rw [T.hδ, T.hδ v']; ring
        have hC : Al (MO d) (g * N) (2 * d io + 2 * d v') := by
          have hκ2 : 2 * d io + 2 * d v' + d io = g * (3 * δ io + 2 * δ v') := by rw [T.hδ, T.hδ v']; ring
          have h10 : 2 * d io + 2 * d v' + d io ≤ g * N := by
            rcases hp3 with h4 | h4
            · omega
            · by_contra h11
              have h12 : N < 3 * δ io + 2 * δ v' := by
                by_contra h13
                exact h11 (by rw [hκ2]; exact Nat.mul_le_mul_left g (by omega))
              have hho := T.ho
              have h14 : g * (N + 2) ≤ g * (3 * δ io + 2 * δ v') := Nat.mul_le_mul_left g (by omega)
              rw [mul_add, ← hκ2] at h14
              omega
          exact T.alO hκ h10
        have hho := T.ho
        refine F2 (Rg p) (MO d) T.mo (Uu p δ i1 io x) (eu d io) (fun l => Uu_mem x l) (Uu_h T.hδ T.h1 T.ho T.hio T.hp x) (Uu_0 T.hx) hli hk j' v' io hjt hvt ho
          (fun e => by rw [e] at hj'; omega) hjn' hvn' ?_ ?_ ?_ fun a ha h4 h5 h6 => ?_
        · rw [eu_n hjn', T.eu_o]; exact T.alE (κ := δ j' + 2 * δ io) (T.e3 j' io) (by omega) (by omega)
        · rw [eu_n hjn', eu_n hvn']; exact T.alE (T.e3 j' v') (by omega) (by omega)
        · rw [T.eu_o, eu_n hvn']; exact hC
        · rw [eu_n h6]; exact T.alO (T.e2 a) (by have := hL a; omega)
      · exact T.main_j hN (by omega) hli hk hjt hj' ho
    by_cases ca : ∃ v' ∈ E1 d δ io h, gr (Uu p δ i1 io x v') x ∉ Submodule.span ℂ {gr (Uu p δ i1 io x j) x}
    · obtain ⟨v', hv', hv0'⟩ := ca
      exact fin j v' hj hjn hv' (fun e => hv0' (by rw [e]; exact zero_mem _)) (pair_li (fun i => gr (Uu p δ i1 io x i) x) hj0 hv0')
    by_cases cb : ∃ j', δ j' % 2 = 1 ∧ j' ≠ io ∧ gr (Uu p δ i1 io x j') x ∉ Submodule.span ℂ {gr (Uu p δ i1 io x v) x}
    · obtain ⟨j', hj', hjn', hj0'⟩ := cb
      exact fin j' v hj' hjn' hv hv0 (by rw [Set.pair_comm]; exact pair_li (fun i => gr (Uu p δ i1 io x i) x) hv0 hj0')
    push Not at ca cb
    exfalso
    have hvw : Submodule.span ℂ {gr (Uu p δ i1 io x v) x} ≤ Submodule.span ℂ {gr (Uu p δ i1 io x j) x} := by
      rw [Submodule.span_singleton_le_iff_mem]; exact ca v hv
    have hs3 : s = 3 := by
      have hsp := spanU (δ := δ) (i1 := i1) (io := io) T.hx _ (Or.inl (by simpa using Finset.mem_union_right (E1 d δ io h) (mem_Od.2 T.ho))) (T.spn _ hZ)
      have h4 : (⊤ : Submodule ℂ (Fin s → ℂ)) ≤ Submodule.span ℂ (({gr (Uu p δ i1 io x j) x, gr (Uu p δ i1 io x io) x, gr (p i1) x} : Finset (Fin s → ℂ)) : Set (Fin s → ℂ)) := by
        refine hsp.trans (Submodule.span_le.2 ?_)
        have hsub : Submodule.span ℂ {gr (Uu p δ i1 io x j) x} ≤ Submodule.span ℂ (({gr (Uu p δ i1 io x j) x, gr (Uu p δ i1 io x io) x, gr (p i1) x} : Finset (Fin s → ℂ)) : Set (Fin s → ℂ)) := Submodule.span_mono (by simp)
        rintro _ (⟨i, hi, rfl⟩ | hi)
        · rcases Finset.mem_union.1 (Finset.mem_coe.1 hi) with h5 | h5
          · exact hsub (ca i h5)
          · by_cases h6 : i = io
            · rw [h6]; exact Submodule.subset_span (by simp)
            · exact hsub (hvw (cb i (mem_Od.1 h5) h6))
        · rw [Set.mem_singleton_iff.1 hi]; exact Submodule.subset_span (by simp)
      have h5 := finrank_span_finset_le_card (R := ℂ) ({gr (Uu p δ i1 io x j) x, gr (Uu p δ i1 io x io) x, gr (p i1) x} : Finset (Fin s → ℂ))
      rw [Set.finrank, top_le_iff.1 h4, finrank_top, Module.finrank_fin_fun] at h5
      have h6 := h5.trans Finset.card_le_three
      have := T.hs
      omega
    exact T.no3 hs3 hH hf' hfh' hfc he (by omega) hv hv0 _ ca (fun j' hj' hjn' => hvw (cb j' hj' hjn')) tE tO

omit T in
/-- an odd power of a prime is not a square up to a constant -/
theorem odd_pow {q : PS s} (hq : Prime q) : ∀ (k : ℕ) (P : PS s) (c : ℂ), P ≠ 0 → P ^ 2 = C c * q ^ (2 * k + 1) → False := by
  intro k
  induction k with
  | zero =>
    intro P c hP h
    obtain ⟨P', hP'⟩ := hq.dvd_of_dvd_pow (show q ∣ P ^ 2 from ⟨C c, by rw [h]; ring⟩)
    have h1 : q * P' ^ 2 = C c := mul_left_cancel₀ hq.ne_zero (by rw [hP'] at h; linear_combination h)
    have hc : c ≠ 0 := by rintro rfl; exact hP (by simpa using h)
    exact hq.not_unit (isUnit_of_dvd_unit ⟨_, h1.symm⟩ ((Ne.isUnit hc).map C))
  | succ k ih =>
    intro P c hP h
    obtain ⟨P', hP'⟩ := hq.dvd_of_dvd_pow (show q ∣ P ^ 2 from ⟨C c * q ^ (2 * k + 2), by rw [h]; ring⟩)
    refine ih P' c (fun e => hP (by rw [hP', e, mul_zero])) (mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero) ?_)
    rw [hP'] at h
    linear_combination h

/-- **Theorem 1 for even `h` and `m = 3`** (Proposition 5) -/
theorem m3even (hD : g * N = 3 * h + 2) (hN : N % 2 = 0) {H' : ℕ} (hH : h + 2 = g * H') (hH0 : H' % 2 = 0) (hz : ZO p Finset.univ) (hq : Irreducible (p i1))
    {f' : PS s} (hf' : f' ∈ Rg p) (hfh' : f'.IsHomogeneous (h + 2)) (hfc : Crit0 f') : A3Form (Rg p) (g * N) x := by
  have hL := T.hle
  have hb := hL io
  have hd3 := T.do3
  have hgp := T.hg
  rcases Nat.lt_or_ge (h + 2) (2 * d io) with h2 | h2
  · have hZ := T.zoE hH hf' hfh' hfc hH0 h2
    obtain ⟨τ, -, hS, hli, hk⟩ := T.pick (Ev δ) (Or.inr fun i hi => mem_Ev.1 hi) (T.spn _ hZ) ∅ (Set.empty_subset _) (linearIndepOn_empty _ _)
    have hc : 1 < τ.card := by have := T.hs; omega
    have hev : ∀ l ∈ τ, δ l % 2 = 0 := fun l hl => mem_Ev.1 (hS hl)
    have hne : ∀ l ∈ τ, l ≠ io := fun l hl e => by have := hev l hl; rw [e, T.ho] at this; omega
    obtain ⟨a, ha, b, hb', hab⟩ := Finset.one_lt_card.1 hc
    refine T.f1 hli hk a b ha hb' hab ?_ ?_ fun c hc _ _ => ?_
    · rw [eu_n (hne a ha)]; exact T.alE (T.e2 a) (by omega) (by have := hL a; omega)
    · rw [eu_n (hne a ha), eu_n (hne b hb')]; exact T.alE (T.e3 a b) (by have := hev a ha; omega) (by have := hL a; have := hL b; omega)
    · rw [eu_n (hne c hc)]; exact T.alE (T.e2 c) (by omega) (by have := hL c; omega)
  · have ho0 : gr (Uu p δ i1 io x io) x ≠ 0 := by
      intro e
      obtain ⟨c, hc⟩ := T.prp e
      rw [show Pn p io io = p io ^ 2 from if_pos rfl, show Qn p δ i1 io io = p i1 ^ δ io from if_pos rfl] at hc
      have hho := T.ho
      rw [show δ io = 2 * (δ io / 2) + 1 by omega] at hc
      exact odd_pow hq.prime _ _ c (fun e => T.hx io (by rw [e, map_zero])) hc
    obtain ⟨τ, hA, -, hli, hk⟩ := T.pick Finset.univ (Or.inl (Finset.mem_univ _)) (T.spn _ hz) {io} (by simp) (one_li _ ho0)
    have ho : io ∈ τ := by simpa using hA
    obtain ⟨l, hl, hlo⟩ := Finset.exists_mem_ne (show 1 < τ.card by have := T.hs; omega) io
    refine T.f1 hli hk io l ho hl hlo.symm ?_ ?_ fun a ha hao _ => ?_
    · rw [T.eu_o]; exact T.alE (κ := 4 * δ io) (by rw [T.hδ]; ring) (by omega) (by omega)
    · rw [T.eu_o, eu_n hlo]; exact T.alE (κ := 2 * δ io + 2 * δ l) (by rw [T.hδ, T.hδ]; ring) (by omega) (by have := hL l; omega)
    · rw [eu_n hao]; exact T.alE (T.e2 a) (by omega) (by have := hL a; omega)

end Two

end PLUF

end
