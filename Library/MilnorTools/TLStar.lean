/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.QfFlip

@[expose] public section

/-!
# The normal form of an edge basis near one mirror

HAND PROOF. `m` is odd. `TL l` is the set of the points at which each positive root but the simple root `α_l` has a positive real part, and the star of a colour is the same set with all simple roots of this colour free. So `TL l` is in the star of the colour of `l` (`TL_Star`), and there each `α_k`, `k ≠ l`, has a positive real part (`TL_al`).
Take the normal form of an edge basis on the star (`ENDSM.nf_ex`): `q_k = α_k^(m+1) u_k` for the nodes `k` of the colour of `l`, and `q_i = H_i + ∑_k (d_ki/π) α_k^(m+1) u_k log α_k` for the other nodes `i`. The functions `u_k` and `H_i` are holomorphic and invariant under the simple reflections of this colour.
`u_ne0`: on the mirror `α_l = 0` the function `u_l` is not 0. If it were 0, the row `l` of the Jacobian matrix of the normal form would be 0, but this matrix is invertible (`ENDSM.jac`).
`unitProof_CNT`: take `v = u_l`. For a node `i ≠ l` of the colour of `l` the function `q_i` is holomorphic on `TL l` and invariant under `s_l`, and the coefficient `d_li` is 0. For a node `i` of the other colour put the terms with `k ≠ l` into the holomorphic part. They are holomorphic on `TL l`, because `α_k` has a positive real part there and the logarithm is holomorphic. They are invariant under `s_l`, because `s_l` keeps `α_k` for each `k ≠ l` of the same colour. The one term that is left is `(d_li/π) q_l log α_l`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/


set_option maxHeartbeats 1000000

open Topology Filter

namespace CNTU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open OBEDGE (tube)

open CLHREAL (PR mem_PR wC simple_PR re_pos wa_eq)

open CLENDS (Kc al mem_Kc al_sj mem_Star)

open HREALM (EBm)

open ORTHM (IsEdgeBasism)

open ENDSM (NFm TDo Lmm)

open VTX (ac)

open WALLN (TL)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem sr_ne {k l : B} (h : k ≠ l) : (simpleRoot k : B →₀ ℝ) ≠ simpleRoot l := fun e => h (Finsupp.single_left_injective one_ne_zero e)

theorem TL_Star (χ : Bicolouring cs) (l : B) : TL cs l ⊆ CLENDS.Star cs χ (χ.colour l) := fun z hz => (mem_Star cs χ _).2 fun b hb h => hz b ((mem_PR cs).1 hb) (h l ((mem_Kc cs χ _).2 rfl))

theorem TL_al {l k : B} (h : k ≠ l) {z : B → ℂ} (hz : z ∈ TL cs l) : 0 < (al M k z).re := hz _ ((mem_PR cs).1 (simple_PR cs k)) (sr_ne h)

theorem u_ne0 {c : Bool} {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ} (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (N : NFm cs χ m c p d u H)
    {l : B} (hl : l ∈ Kc χ c) {z : B → ℂ} (hz : z ∈ CLENDS.Star cs χ c) (h0 : al M l z = 0) : u l z ≠ 0 := fun h =>
  ENDSM.jac cs χ c hm hM hω E N hz (Matrix.det_eq_zero_of_row_eq_zero l fun r => by
    simp only [Lmm, Matrix.of_apply, ite_eq_left hl]; rw [h, h0]; ring)

theorem unitProof_CNT : WALLN.UNIT_CNT := by
  intro B W _ _ M _ _ cs hM χ m ho ω hω p hp d D l
  have hm : 1 ≤ m := ho.pos
  obtain ⟨q, E⟩ := HREALM.ex_model' cs hm hM hω hp
  obtain ⟨u, H, N⟩ := ENDSM.nf_ex cs χ (χ.colour l) ho hM hω E D
  have hl : l ∈ Kc χ (χ.colour l) := (mem_Kc cs χ _).2 rfl
  have hS := TL_Star χ l
  have ha : ∀ z, ac cs (cs.simple l) z = wC cs (cs.simple l) z := fun z => wa_eq cs _ z
  refine ⟨u l, fun z hz => N.ua l hl z (hS hz), fun z hz => by rw [ha]; exact N.ui l hl l hl z (hS hz), fun z hz h0 => u_ne0 hm hM hω E N hl (hS hz) h0, N.pk l hl, fun i hi => ?_⟩
  by_cases hiK : i ∈ Kc χ (χ.colour l)
  · refine ⟨fun z => al M i z ^ (m + 1) * u i z, fun z hz => (((al M i).analyticAt z).pow _).mul (N.ua i hiK z (hS hz)), fun z hz => ?_, fun z hz => ?_⟩
    · show al M i (ac cs (cs.simple l) z) ^ (m + 1) * u i (ac cs (cs.simple l) z) = _
      rw [ha, al_sj cs χ _ hl hiK hi, N.ui i hiK l hl z (hS hz)]
    · rw [N.pk i hiK z hz, D.col l i ((mem_Kc cs χ _).1 hiK).symm, zero_div, Complex.ofReal_zero, zero_mul, add_zero]
  · have hT : ∀ k ∈ (Kc χ (χ.colour l)).erase l, k ∈ Kc χ (χ.colour l) ∧ k ≠ l := fun k hk => ⟨Finset.mem_of_mem_erase hk, Finset.ne_of_mem_erase hk⟩
    refine ⟨fun z => H i z + ∑ k ∈ (Kc χ (χ.colour l)).erase l, ((d k i / Real.pi : ℝ) : ℂ) * (al M k z ^ (m + 1) * u k z * Complex.log (al M k z)),
      fun z hz => (N.ha i hiK z (hS hz)).add (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul (((((al M k).analyticAt z).pow _).mul (N.ua k (hT k hk).1 z (hS hz))).mul (((al M k).analyticAt z).clog (Or.inl (TL_al (hT k hk).2 hz))))), fun z hz => ?_, fun z hz => ?_⟩
    · show H i (ac cs (cs.simple l) z) + ∑ k ∈ (Kc χ (χ.colour l)).erase l, ((d k i / Real.pi : ℝ) : ℂ) * (al M k (ac cs (cs.simple l) z) ^ (m + 1) * u k (ac cs (cs.simple l) z) * Complex.log (al M k (ac cs (cs.simple l) z))) = _
      rw [ha, N.hi i hiK l hl z (hS hz)]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [al_sj cs χ _ hl (hT k hk).1 (hT k hk).2, N.ui k (hT k hk).1 l hl z (hS hz)]
    · rw [N.pi i hiK z hz, ← Finset.add_sum_erase _ _ hl, add_comm (((d l i / Real.pi : ℝ) : ℂ) * _), ← add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [N.pk k (hT k hk).1 z hz]

end CNTU
