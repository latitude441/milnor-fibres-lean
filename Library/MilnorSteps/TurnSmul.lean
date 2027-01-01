/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.ChPCont

@[expose] public section

/-!
# The functions `p_l` with one common scale

HAND PROOF. (1) `turn_smul`: a multiple of a half turn is a half turn, because the flat system is linear. (2) `pnorm_ex`: the lemma on the walls gives functions `p_l`, flat on the tube, positive on the chamber, zero on the wall `l`, with the local form `α_j^(m+1) e` at a wall and the rule for the half turns. Each coordinate `x_l` of the chamber cone is a flat function with the same zeros, so `x_l = a_l p_l ∘ u` with the period map `u` and `a_l > 0`. Compare the half turns of the `p_l` with the walls of the fan at a wall `j`: for two neighbours in the diagram the numbers of the walls are not 0, and this gives `a_i = a_k`
(`nb_eq`). The diagram is connected, so all `a_l` are equal to one number `r`. The functions `r p_l` have all the properties.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open SOLM (IsSolm)

open BOUNDM (BVm)

open HREALM (IsTurnm)

open OBEDGE (tube re2c cCh oCh prR pr_re2c)

open ODDPLAN (uS)

open Z3Wall (Tq)

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ')

/-- a multiple of a half turn -/
theorem turn_smul {s : ℝ} {j : B} {f g : (B → ℂ) → ℂ} (h : IsTurnm cs χ m s j f g) (a : ℂ) : IsTurnm cs χ m s j (fun z => a * f z) (fun z => a * g z) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨fun z => a * F z, fun z hz => ?_, fun z hz hz' => congrArg (a * ·) (h2 z hz hz'), fun z hz hz' => congrArg (a * ·) (h3 z hz hz')⟩
  have := (SOLM.isSol_lin cs χ m (h1 z hz) (h1 z hz) a 0).1
  simpa using this

/-- the functions `p_l` of `lem:wall` with the common scale of the fan: `x_l = p_l ∘ Ψ` on `C` -/
structure PNorm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (u : V × V → B → ℂ) (p : B → (B → ℂ) → ℂ) : Prop where
  bv : ∀ l, BVm cs χ m (tube M) (p l)
  pos : ∀ l, ∀ y ∈ oCh M, (p l (re2c y)).im = 0 ∧ 0 < (p l (re2c y)).re
  zero : ∀ l, ∀ z ∈ closure (tube M), pr M (simpleRoot l) z = 0 → p l z = 0
  loc : ∀ j, ∃ (N : Set (B → ℂ)) (e : (B → ℂ) → ℂ), IsOpen N ∧ (∀ x, prR M (simpleRoot j) x = 0 → (∀ k, k ≠ j → 0 < prR M (simpleRoot k) x) → re2c x ∈ N) ∧ AnalyticOnNhd ℂ e N ∧ (∀ z ∈ N, e z ≠ 0) ∧
        ∀ z ∈ N ∩ tube M, p j z = pr M (simpleRoot j) z ^ (m + 1) * e z
  turn : ∀ j k, IsTurnm cs χ m 1 j (fun z => uS χ m k * p k z) (Tq χ m (fun k z => uS χ m k * p k z) j k)
  val : ∀ z, Cham M z → ∀ l, (Xc M l z : ℂ) = p l (u z)

include hM hst hm2 hH in
/-- **one scale for all `p_l`** -/
theorem pnorm_ex : ∃ p, PNorm cs χ m (uM Φ') p := by
  classical
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨p, p1, p2, p3, -, -, p6, p7, -, p9⟩ := Z3Wall.lem_wall (m := m) hM χ (by omega) hω
  choose a a1 a2 using fun l => coord_wall hM χ hm2 hst hH l (p := p l) (p2 l) fun f hf hw => (p7 l f hf).1 hw
  have key : ∀ k i, χ.colour k = true → χ.colour i = false → Gam M i k ≠ 0 → a i = a k := fun k i hk hi hG => by
    obtain ⟨N, e, n1, n2, n3, n4, n5⟩ := p6 k
    exact nb_eq hM χ hm2 hst hH (fun l => (p1 l).1) p2 a1 a2 hk hi hG (p9 k i) n1 n2 n3 n4 n5
  have hnb : ∀ i l, i ≠ l → M i l ≠ 2 → a i = a l := fun i l hil h2 => by
    have hc : χ.colour i ≠ χ.colour l := fun h => h2 (F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hil h)
    have hG : Gam M i l ≠ 0 := by
      have h1 : M i l ≠ 1 := fun h => hil ((M.off_diagonal i l).mtr h)
      have h0 : M i l ≠ 0 := F16.Glue.coxeterMatrix_ne_zero cs i l
      have h3 : (3 : ℝ) ≤ M i l := by exact_mod_cast (by omega : 3 ≤ M i l)
      rw [gam_cos]
      refine (mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)).ne'
      · have : 0 ≤ Real.pi / M i l := by positivity
        linarith [Real.pi_pos]
      · rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
    cases hi : χ.colour i <;> cases hl : χ.colour l
    · exact absurd (hi.trans hl.symm) hc
    · exact key l i hl hi hG
    · exact (key i l hi hl (by rw [gam_cos, M.symmetric, ← gam_cos]; exact hG)).symm
    · exact absurd (hi.trans hl.symm) hc
  have hall : ∀ i l, a i = a l := fun i l => by
    obtain ⟨w⟩ := hM.2.preconnected i l
    induction w with
    | nil => rfl
    | cons e _ ih => obtain ⟨n1, n2⟩ := FUSSLINK.adj_iff.1 e; rw [hnb _ _ n1 n2, ih]
  obtain ⟨i0⟩ : Nonempty B := hM.1
  set r : ℝ := a i0
  have hr : 0 < r := a1 i0
  have e1 : ∀ k : B, (fun z => uS χ m k * ((r : ℂ) * p k z)) = fun z => (r : ℂ) * (uS χ m k * p k z) := fun k => funext fun z => by ring
  refine ⟨fun l z => r * p l z, ⟨fun l => ?_, fun l y hy => ?_, fun l z hz h => by rw [p3 l z hz h, mul_zero], fun j => ?_, fun j k => ?_, fun z hz l => ?_⟩⟩
  · have := (p1 l).lin (cs := cs) (χ := χ) (m := m) (p1 l) (r : ℂ) 0; simpa using this
  · obtain ⟨h1, h2⟩ := p2 l y hy
    rw [Complex.im_ofReal_mul, Complex.re_ofReal_mul, h1, mul_zero]; exact ⟨rfl, mul_pos hr h2⟩
  · obtain ⟨N, e, n1, n2, n3, n4, n5⟩ := p6 j
    exact ⟨N, fun z => r * e z, n1, n2, fun z hz => analyticAt_const.mul (n3 z hz), fun z hz => mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (n4 z hz), fun z hz => by rw [n5 z hz]; ring⟩
  · have := turn_smul χ (p9 j k) (r : ℂ)
    have e2 : Tq χ m (fun k z => uS χ m k * ((r : ℂ) * p k z)) j k = fun z => (r : ℂ) * Tq χ m (fun k z => uS χ m k * p k z) j k z := funext fun z => by
      unfold Tq; split_ifs <;> ring
    rw [e2, e1 k]; exact this
  · rw [a2 l z hz, hall l i0]

end A

end PLZ5
