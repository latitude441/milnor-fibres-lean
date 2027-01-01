/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.LemSigclosed
public import Library.MilnorTools.PlanQmap
public import Library.MilnorTools.LocClosed
public import Library.MilnorTools.LcESBridge
public import Library.MilnorTools.BeltFull
public import Library.MilnorTools.RootSign
public import Library.MilnorTools.CellsLin
public import Library.MilnorTools.TLStar

@[expose] public section

/-!
# The wall functions and their half turns (Lemma 3.2)

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Lemma 3.2. For each `j` the flat functions on `C` that vanish on the wall `α_j = 0` form a line with a generator `p_j` that is real and positive on `C`. Near the open wall `p_j` is `α_j^(m+1)` times a holomorphic function without zeros, `p_j(ω_l) = 0` for `l ≠ j`, `p_j(ω_j) > 0`, the `p_j` are a basis, and after a positive scaling the functions `q_i = p_i` (`i ∈ I_0`), `q_k = i^m p_k` (`k ∈ I_1`) satisfy the formulas (3.3) for the half turns.

HAND PROOF of `lem_wall`.
1. The basis. The flat functions on the tube `C + iV` extend continuously to the closure (Lemma 3.1). There is a basis `p_j` with `p_j(ω_l) = δ_jl` that is real on the closed chamber, positive off the wall `α_j = 0` and `0` on this wall, and a flat function that vanishes on this wall is `f(ω_j) p_j`. This is the edge basis (`BOUNDM.unitProof_BOUNDM`). It gives the line, the signs, the values at the weights and the basis. The coefficients of a flat function are its values at the `ω_i`.
2. The local form (`loc_form`). For even `m` the coordinates of the equivariant polynomial map `q` of Proposition 6.1 are flat functions, so `p_j` is a polynomial. It is `α_j^(m+1) e` with a polynomial `e`. The determinant of `dq` is a nonzero constant times the product of all `b^m`. If `e` were `0` at a point of the wall that is on no other mirror, this determinant would be zero there to a larger order. So `e ≠ 0` there. For odd `m` the solutions across one mirror are `α_j^(m+1) v`, and `H + c α_j^(m+1) v log α_j`, with `v` holomorphic and not `0` on the mirror. The function `p_j` is the first one.
3. The half turns, `m` even (`turn_even`). Let `P_j = ⟨α_j, q⟩`. As `q` is equivariant, `P_k(s_j z) = P_k(z) + Γ_jk P_j(z)` for `k ≠ j` and `P_j(s_j z) = -P_j(z)`. So `P_j` is `0` on the wall, and by step 1 it is a multiple of `p_j`. By the signs of `q` on the chamber it is `i^m c_j p_j` for `j ∈ I_1` and `c_j p_j` for `j ∈ I_0`, with `c_j > 0`. These are the formulas (3.3) for the functions `c_j p_j`, because `(-1)^m = 1`.
4. The half turns, `m` odd (`turn_odd`). By step 2 the half turn of `p_k` at the wall of `α_j` is `p_k + i d_jk p_j` with a real number `d_jk`, which is `0` for two nodes of one colour, and `T_j p_j = p_j`. The numbers in rank two and the fact that the diagram is a tree give `c_j > 0` with `c_k ε d_jk = Γ_jk c_j`, where `ε = ±1` is given by `i^m = ε i`. For the functions `c_j p_j` this is (3.3).

FIDELITY STATEMENT. `W` is finite and irreducible, `χ` any two-colouring and `m ≥ 1` (the print has `m ≥ 2`). The flat functions on `C` are given on the tube `C + iV` (`tube M`), which is convex and has no mirror point. `BVm`: a flat function on the tube with a continuous extension to the closure. `IsSolm`: flat of level `m` near the point. `re2c x` is the real point `x`, `oCh` and `cCh` are the open and the closed chamber, `cv (ω l)` is `ω_l`. "`f` vanishes on the wall" is: `f` tends to `0` at each point of the closed wall. `uS χ m k` is `i^m` for `k ∈ I_1` and `1` for `k ∈ I_0`.
`IsTurnm cs χ m 1 j f g` says `T_j f = g`: a flat function on the convex set `{Re b > 0 for the positive roots b ≠ α_j, Im α_j > 0}` is `f` on its part in the tube, and at `s_j z` it is `g(z)`. `Tq` is the right side of (3.3), and `Gam M j k` is `Γ_jk`.
Differences: `m = 1` is allowed. There is no other difference. The hand proof above is the proof of this file. A second proof, nearer to the printed one, is in `MilnorFibres.WallFunctions.wall_functions`, with the same statement.
READER VERDICTS. No separate reader has a line for `lem_wall`.
-/

set_option autoImplicit false


noncomputable section

namespace Z3Wall

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open BOUNDM (BVm)

open ORTHM (IsEdgeBasism)

open HREALM (IsTurnm)

open CLHREAL (Dj wa wa_eq wC)

open OBEDGE (tube re2c cCh oCh prR)

open ODDPLAN (uS)

open Z3Flat

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem pr_ad (u v : B →₀ ℝ) (z : B → ℂ) : pr M (u + v) z = pr M u z + pr M v z := by
  simp only [pr_apply, map_add, LinearMap.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

theorem pr_sm (r : ℝ) (u : B →₀ ℝ) (z : B → ℂ) : pr M (r • u) z = (r : ℂ) * pr M u z := by
  simp only [pr_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

/-- `Γ_jk = -(α_j, α_k)`, for the roots with square 2 -/
def Gam (M : CoxeterMatrix B) (j k : B) : ℝ := 2 * Real.cos (Real.pi / M j k)

/-- the half turn only sees the functions on the tube -/
theorem turn_congr {s : ℝ} {j : B} {f g f' g' : (B → ℂ) → ℂ} (h : IsTurnm cs χ m s j f g) (hf : EqOn f f' (tube M)) (hg : EqOn g g' (tube M)) : IsTurnm cs χ m s j f' g' := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, h1, fun z hz hz' => (h2 z hz hz').trans (hf hz), fun z hz hz' => (hg hz).symm.trans (h3 z hz hz')⟩

theorem turn_smul (c : ℂ) {s : ℝ} {j : B} {f g : (B → ℂ) → ℂ} (h : IsTurnm cs χ m s j f g) : IsTurnm cs χ m s j (fun z => c * f z) (fun z => c * g z) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨fun z => c * F z, fun z hz => ?_, fun z hz hz' => congrArg (c * ·) (h2 z hz hz'), fun z hz hz' => congrArg (c * ·) (h3 z hz hz')⟩
  have := (SOLM.isSol_lin cs χ m (h1 z hz) (h1 z hz) c 0).1
  exact SOLM.isSol_congr cs χ m (Eventually.of_forall fun y => by ring) this

/-- the half turn of `q_k` through the wall of `α_j`, in the form of the lemma -/
def Tq (χ : Bicolouring cs) (m : ℕ) (q : B → (B → ℂ) → ℂ) (j k : B) (z : B → ℂ) : ℂ :=
  if k = j then (-1) ^ (m + 1) * q j z else q k z + (if χ.colour j = true then 1 else (-1) ^ m) * (Gam M j k : ℂ) * q j z

/-- the half turns at an even level -/
theorem turn_even (hM : IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ}
    (hpos : ∀ j, ∀ x ∈ cCh M, prR M (simpleRoot j) x ≠ 0 → 0 < (p j (re2c x)).re) (hre : ∀ j, ∀ x ∈ cCh M, (p j (re2c x)).im = 0)
    (hline : ∀ j F, BVm cs χ m (tube M) F → (∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → F (re2c x) = 0) → ∀ z ∈ closure (tube M), F z = F (cv (ω j)) * p j z) :
    ∃ c : B → ℝ, (∀ j, 0 < c j) ∧ ∀ j k, IsTurnm cs χ m 1 j (fun z => uS χ m k * ((c k : ℂ) * p k z)) (Tq χ m (fun k z => uS χ m k * ((c k : ℂ) * p k z)) j k) := by
  obtain ⟨Q, hQ⟩ := EV6Q.unitProof_QMAP B W M cs hM χ m hm he
  let P : B → (B → ℂ) → ℂ := fun j z => pr M (simpleRoot j) (Q z)
  have hsol : ∀ j, ∀ z, (∀ b ∈ roots cs, pr M b z ≠ 0) → IsSolm cs χ m (P j) z := fun j z hz => by
    refine (hQ.sol z (fun u hu => hz _ (LINEZ.pos_root cs hu)) _).2 ⟨fun i => ((F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i) : ℝ) : ℂ), Eventually.of_forall fun y => ?_⟩
    exact pr_apply _ _
  have hPc : ∀ j, Continuous (P j) := fun j => (pr M (simpleRoot j)).continuous.comp (continuous_iff_continuousAt.2 fun z => (hQ.ana z).continuousAt)
  have hb : ∀ j, BVm cs χ m (tube M) (P j) := fun j => ⟨fun z hz => hsol j z (nm_iff.1 (OBEDGE.noMirror_tube cs) z hz), (hPc j).continuousOn⟩
  have hPs : ∀ j k z, P k (wC cs (cs.simple j) z) = if k = j then -P j z else P k z + (Gam M j k : ℂ) * P j z := fun j k z => by
    have h1 : P k (wC cs (cs.simple j) z) = pr M (simpleRoot k) (wC cs (cs.simple j) (Q z)) := by
      show pr M _ (Q _) = _
      rw [← GLU.wC_eq, hQ.equi, GLU.wC_eq]
    rw [h1]
    split_ifs with h
    · rw [h, CLHREAL.pr_sj_self]
    · rw [CLHREAL.pr_sj]
      rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot, sub_eq_add_neg, ← neg_smul, pr_ad, pr_sm]
      unfold Gam; push_cast; show pr M _ (Q z) + _ * pr M _ (Q z) = pr M _ (Q z) + _ * pr M _ (Q z); ring
  have hwall : ∀ j, ∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → P j (re2c x) = 0 := fun j x hx h0 => by
    have h2 : pr M (simpleRoot j) (re2c x) = 0 := by rw [OBEDGE.pr_re2c, h0, Complex.ofReal_zero]
    have h1 : wC cs (cs.simple j) (re2c x) = re2c x := by
      have h3 : ∀ u, pr M u (wC cs (cs.simple j) (re2c x)) = pr M u (re2c x) := fun u => by
        rw [CLHREAL.pr_sj, F16.Glue.geometricRepresentation_simple_apply, sub_eq_add_neg, ← neg_smul, pr_ad, pr_sm, h2, mul_zero, add_zero]
      exact EV6Q.pr_ext (c := fun _ => (1 : ℝ)) (fun _ => one_ne_zero) hω fun i => h3 _
    have h3 := hPs j j (re2c x)
    rw [h1, ite_eq_left rfl] at h3
    linear_combination (1 / 2 : ℂ) * h3
  have hu : ∀ j, uS χ m j = (EVEN.ep χ m j : ℂ) := fun j => by
    obtain ⟨k, rfl⟩ := he
    unfold uS EVEN.ep
    split_ifs
    · rw [show (k + k) / 2 = k by omega, pow_add, ← mul_pow, Complex.I_mul_I]; push_cast; rfl
    · simp
  have hu2 : ∀ j, uS χ m j * uS χ m j = 1 := fun j => by
    rw [hu]; unfold EVEN.ep; split_ifs
    · push_cast; rw [← mul_pow]; norm_num
    · simp
  obtain ⟨x₀, hx₀⟩ := (show ∃ x : B → ℝ, x ∈ oCh M from by
    obtain ⟨z, hz⟩ := CLENDS.tube_ne cs
    refine ⟨fun i => (z i).re, fun j => ?_⟩
    have := hz j
    rw [pr_apply, Complex.re_sum] at this
    rw [OBEDGE.prR_apply]
    refine this.trans_eq (Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul]))
  have hx₀c : x₀ ∈ cCh M := fun j => (hx₀ j).le
  let c : B → ℝ := fun j => EVEN.ep χ m j * (P j (cv (ω j))).re
  have hreal : ∀ j, (P j (cv (ω j))).im = 0 := fun j => by
    have h1 := hQ.real (cv (ω j))
    have h2 : (fun i => (starRingEnd ℂ) (cv (ω j) i)) = cv (ω j) := by funext i; simp [cv]
    rw [h2] at h1
    have h3 : (starRingEnd ℂ) (P j (cv (ω j))) = P j (cv (ω j)) := by
      show (starRingEnd ℂ) (pr M _ (Q _)) = pr M _ (Q _)
      rw [pr_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← congrFun h1 i]
    exact Complex.conj_eq_iff_im.1 h3
  have hPp : ∀ j, ∀ z ∈ closure (tube M), P j z = uS χ m j * ((c j : ℂ) * p j z) := fun j z hz => by
    rw [hline j (P j) (hb j) (hwall j) z hz]
    have h1 : P j (cv (ω j)) = ((P j (cv (ω j))).re : ℂ) := Complex.ext rfl (by simp [hreal j])
    have h2 : (c j : ℂ) = uS χ m j * ((P j (cv (ω j))).re : ℂ) := by rw [hu]; exact Complex.ofReal_mul _ _
    rw [h2, ← h1]
    linear_combination (-(P j (cv (ω j)) * p j z)) * hu2 j
  refine ⟨c, fun j => ?_, fun j k => ?_⟩
  · have h1 := hQ.chm (re2c x₀) ⟨x₀, rfl, fun j => by have := hx₀ j; show 0 < (pr M (simpleRoot j) (re2c x₀)).re; rw [OBEDGE.pr_re2c, Complex.ofReal_re]; exact this⟩ j
    have h2 := hPp j (re2c x₀) (CLBOUND.re2c_cl cs χ hM hx₀c)
    have h3 : EVEN.ep χ m j * (P j (re2c x₀)).re = c j * (p j (re2c x₀)).re := by
      have h4 : (EVEN.ep χ m j : ℂ) * P j (re2c x₀) = (c j : ℂ) * p j (re2c x₀) := by
        rw [h2, ← hu]; linear_combination ((c j : ℂ) * p j (re2c x₀)) * hu2 j
      have := congrArg Complex.re h4
      rwa [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at this
    have h5 : 0 < c j * (p j (re2c x₀)).re := h3 ▸ h1
    exact pos_of_mul_pos_left h5 (hpos j x₀ hx₀c (hx₀ j).ne').le
  · have h1 : IsTurnm cs χ m 1 j (P k) (Tq χ m P j k) := by
      refine ⟨P k, fun z hz => hsol k z (nm_iff.1 (CLHREAL.noM_Dj cs 1 j) z hz), fun z _ _ => rfl, fun z _ _ => ?_⟩
      rw [wa_eq, hPs]
      unfold Tq
      rw [he.neg_one_pow, pow_succ, he.neg_one_pow]
      split_ifs <;> ring
    refine turn_congr h1 (fun z hz => hPp k z (subset_closure hz)) fun z hz => ?_
    unfold Tq
    rw [hPp k z (subset_closure hz), hPp j z (subset_closure hz)]

/-- the half turns at an odd level -/
theorem turn_odd (hM : IsIrreducible M) (hm : 1 ≤ m) (ho : Odd m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p) :
    ∃ c : B → ℝ, (∀ j, 0 < c j) ∧ ∀ j k, IsTurnm cs χ m 1 j (fun z => uS χ m k * ((c k : ℂ) * p k z)) (Tq χ m (fun k z => uS χ m k * ((c k : ℂ) * p k z)) j k) := by
  obtain ⟨q, d, E, D⟩ := ENDSM.half_o cs χ hm ho hM hω hp
  obtain ⟨c, hc, h1⟩ : ∃ c : B → ℝ, (∀ j, 0 < c j) ∧ ∀ j k, j ≠ k → c k * (NUMM.ep m * d j k) = Gam M j k * c j := by
    by_cases h2 : 2 ≤ Fintype.card B
    · exact NUMM.num_scale cs hm ho hM h2 hω E D
    · refine ⟨fun _ => 1, fun _ => one_pos, fun j k h => absurd (Fintype.card_le_one_iff.1 (by omega) j k) h⟩
  refine ⟨c, hc, fun j k => ?_⟩
  refine turn_congr (turn_smul (uS χ m k * (c k : ℂ)) (D.turn 1 (Or.inl rfl) j k)) (fun z _ => by ring) fun z _ => ?_
  unfold Tq
  have hI := NUMM.I_pow ho
  have hI2 : (Complex.I ^ m : ℂ) * Complex.I ^ m = -1 := by rw [← mul_pow, Complex.I_mul_I, ho.neg_one_pow]
  have he2 : (NUMM.ep m : ℂ) * NUMM.ep m = 1 := by exact_mod_cast NUMM.ep_sq m
  split_ifs with h hj
  · subst h
    rw [D.col _ _ rfl, (ho.add_one).neg_one_pow]; push_cast; ring
  all_goals
    have h3 : (c k : ℂ) * (NUMM.ep m * d j k) = Gam M j k * c j := by exact_mod_cast h1 j k (Ne.symm h)
    have h4 : uS χ m k * Complex.I * ((c k : ℂ) * d j k) = (if χ.colour j = true then 1 else (-1 : ℂ) ^ m) * uS χ m j * (Gam M j k * c j) := by
      rw [← h3]
      by_cases hk : χ.colour j = χ.colour k
      · rw [D.col j k hk]; simp
      · unfold uS
        cases hj' : χ.colour j <;> cases hk' : χ.colour k <;> simp [hj', hk'] at hk ⊢ <;> try rw [ho.neg_one_pow]
        all_goals rw [hI]
        all_goals first
          | linear_combination (((c k : ℂ) * d j k * NUMM.ep m)) * Complex.I_mul_I
          | linear_combination (-(Complex.I * (c k : ℂ) * d j k)) * he2
    first
      | rw [ite_eq_left hj] at h4
      | rw [ite_eq_right hj] at h4
    push_cast
    linear_combination (p j z) * h4

open WALLN (TL)

/-- the points of the open wall `H_j ∩ {α_k > 0, k ≠ j}` are in the region `TL cs j` -/
theorem wall_TL (j : B) {x : B → ℝ} (h0 : prR M (simpleRoot j) x = 0) (h : ∀ k, k ≠ j → 0 < prR M (simpleRoot k) x) : re2c x ∈ TL cs j := by
  intro b hb hbj
  have hbP := (CLHREAL.mem_PR cs).2 hb
  rw [CLHREAL.pr_sum, Complex.re_sum]
  have hn : ∀ i, 0 ≤ b i := ((CLHREAL.mem_PR cs).1 hbP).2
  have ht : ∀ i, ((b i : ℂ) * pr M (simpleRoot i) (re2c x)).re = b i * prR M (simpleRoot i) x := fun i => by
    rw [OBEDGE.pr_re2c, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hge : ∀ i ∈ (Finset.univ : Finset B), 0 ≤ ((b i : ℂ) * pr M (simpleRoot i) (re2c x)).re := fun i _ => by
    rw [ht]
    by_cases hi : i = j
    · rw [hi, h0, mul_zero]
    · exact mul_nonneg (hn i) (h i hi).le
  refine lt_of_le_of_ne (Finset.sum_nonneg hge) fun h1 => hbj ?_
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg hge).1 h1.symm
  have h3 : ∀ i, i ≠ j → b i = 0 := fun i hi => by
    have := h2 i (Finset.mem_univ i)
    rw [ht] at this
    exact (mul_eq_zero.1 this).resolve_right (h i hi).ne'
  have h4 : b = b j • simpleRoot j := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [F16.Glue.simpleRoot_apply_self]
    · rw [h3 i hi, Finsupp.smul_apply, smul_eq_mul, show (simpleRoot j : B →₀ ℝ) i = 0 from Finsupp.single_eq_of_ne hi, mul_zero]
  have h5 := NFORM.one_PR cs hbP
  have h6 := NFORM.one_PR cs (CLHREAL.simple_PR cs j)
  rw [h4] at h5
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h6, mul_one] at h5
  have h7 : b j = 1 := by nlinarith [hn j]
  rw [h4, h7, one_smul]

/-- the local form at the wall, even level -/
theorem loc_even (hM : IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p)
    (hline : ∀ j F, BVm cs χ m (tube M) F → (∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → F (re2c x) = 0) → ∀ z ∈ closure (tube M), F z = F (cv (ω j)) * p j z) (j : B) :
    ∃ e : (B → ℂ) → ℂ, (∀ z, AnalyticAt ℂ e z) ∧ (∀ z ∈ TL cs j, pr M (simpleRoot j) z = 0 → e z ≠ 0) ∧ ∀ z ∈ tube M, p j z = pr M (simpleRoot j) z ^ (m + 1) * e z := by
  classical
  obtain ⟨P, a, D⟩ := TUBEM.PD.ex cs hm he hM hω hp
  obtain ⟨Q, hQ⟩ := EV6Q.unitProof_QMAP B W M cs hM χ m hm he
  obtain ⟨z₀, hz₀⟩ := CLENDS.tube_ne cs
  have hreg : z₀ ∈ EVEN.Rg cs := fun u hu => nm_iff.1 (OBEDGE.noMirror_tube cs) z₀ hz₀ _ (LINEZ.pos_root cs hu)
  obtain ⟨A, L, -, hA⟩ := CEL.isq_lin D hm hM hω hp hQ hreg
  let q : B → MvPolynomial B ℂ := fun i => ∑ k, MvPolynomial.C (A (Pi.single k 1) i) * P k
  have hq : ∀ z i, MvPolynomial.eval z (q i) = Q z i := fun z i => by
    rw [hA]
    have h1 : TUBEM.Fm P z = ∑ k, TUBEM.Fm P z k • (Pi.single k (1 : ℂ) : B → ℂ) := by
      funext l; simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, MvPolynomial.eval_C, mul_comm]; rfl
  have hQ' : EVEN.IsQ cs χ m fun z i => MvPolynomial.eval z (q i) := by
    have : (fun z i => MvPolynomial.eval z (q i)) = Q := funext fun z => funext fun i => hq z i
    rw [this]; exact hQ
  obtain ⟨v, hv⟩ := EVFREE.dvd_q hM hm he hQ' (CLHREAL.simple_PR cs j)
  have hF : ∀ z, pr M (simpleRoot j) (Q z) = pr M (simpleRoot j) z ^ (m + 1) * MvPolynomial.eval z v := fun z => by
    have h1 := congrArg (MvPolynomial.eval z) hv
    rw [map_mul, map_pow, NFEXP.eval_lf, map_sum] at h1
    rw [← h1, NFEXP.clm_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, MvPolynomial.eval_C, hq]
  let F : (B → ℂ) → ℂ := fun z => pr M (simpleRoot j) (Q z)
  have hsol : ∀ z, (∀ b ∈ roots cs, pr M b z ≠ 0) → IsSolm cs χ m F z := fun z hz =>
    (hQ.sol z (fun u hu => hz _ (LINEZ.pos_root cs hu)) _).2 ⟨fun i => ((F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i) : ℝ) : ℂ), Eventually.of_forall fun y => pr_apply _ _⟩
  have hb : BVm cs χ m (tube M) F := ⟨fun z hz => hsol z (nm_iff.1 (OBEDGE.noMirror_tube cs) z hz), ((pr M (simpleRoot j)).continuous.comp (continuous_iff_continuousAt.2 fun z => (hQ.ana z).continuousAt)).continuousOn⟩
  have hl := hline j F hb fun x _ h0 => by
    show pr M _ (Q _) = 0
    rw [hF, OBEDGE.pr_re2c, h0, Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero m), zero_mul]
  have hk : F (cv (ω j)) ≠ 0 := fun h0 => by
    let x₀ : B → ℝ := fun i => (z₀ i).re
    have hx₀ : ∀ k, 0 < (pr M (simpleRoot k) (re2c x₀)).re := fun k => by
      have := hz₀ k
      rw [pr_apply, Complex.re_sum] at this
      rw [OBEDGE.pr_re2c, Complex.ofReal_re, OBEDGE.prR_apply]
      refine this.trans_eq (Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul])
    have h1 := hQ.chm (re2c x₀) ⟨x₀, rfl, hx₀⟩ j
    have h2 := hl (re2c x₀) (subset_closure hx₀)
    rw [h0, zero_mul] at h2
    have h3 : pr M (simpleRoot j) (Q (re2c x₀)) = 0 := h2
    rw [h3, Complex.zero_re, mul_zero] at h1
    exact lt_irrefl _ h1
  let e : (B → ℂ) → ℂ := fun z => (F (cv (ω j)))⁻¹ * MvPolynomial.eval z v
  have hea : ∀ z, AnalyticAt ℂ e z := fun z => analyticAt_const.mul (AnalyticOnNhd.eval_mvPolynomial v z (mem_univ z))
  have hPa : ∀ k z, AnalyticAt ℂ (fun z => MvPolynomial.eval z (P k)) z := fun k z => AnalyticOnNhd.eval_mvPolynomial (P k) z (mem_univ z)
  have hpe : ∀ z ∈ closure (tube M), p j z = pr M (simpleRoot j) z ^ (m + 1) * e z := fun z hz => by
    have h1 := hl z hz
    have h2 : F z = _ := hF z
    rw [h2] at h1
    show _ = _ * ((F (cv (ω j)))⁻¹ * _)
    field_simp
    linear_combination -h1
  have hPe : ∀ z, MvPolynomial.eval z (P j) = pr M (simpleRoot j) z ^ (m + 1) * e z :=
    CEL.ent_ext (hPa j) (fun z => (((pr M (simpleRoot j)).analyticAt z).pow _).mul (hea z)) (z₀ := z₀) (by
      filter_upwards [OBEDGE.isOpen_tube.mem_nhds hz₀] with z hz
      rw [D.cl j z (subset_closure hz), hpe z (subset_closure hz)])
  refine ⟨e, hea, fun z hz h0 hez => ?_, fun z hz => hpe z (subset_closure hz)⟩
  obtain ⟨c, hc, hJ⟩ := D.jac
  let r : (B → ℂ) → B → ℂ := fun y k => ((m : ℂ) + 1) * pr M (simpleRoot j) (Pi.single k 1) * e y + pr M (simpleRoot j) y * fderiv ℂ e y (Pi.single k 1)
  let J : (B → ℂ) → Matrix B B ℂ := CLSOL.Jm (fun i z => MvPolynomial.eval z (P i))
  let R : (B → ℂ) → ℂ := fun y => ∏ b ∈ (CLHREAL.PR cs).erase (simpleRoot j), pr M b y
  have hprod : ∀ y, CLSOL.prodF cs y = pr M (simpleRoot j) y * R y := fun y => by
    have h1 : CLSOL.prodF cs y = ∏ b ∈ CLHREAL.PR cs, pr M b y := CLENDS.prod_PR cs fun b => pr M b y
    rw [h1, ← Finset.mul_prod_erase _ _ (CLHREAL.simple_PR cs j)]
  have hrow : ∀ y, J y = (J y).updateRow j (pr M (simpleRoot j) y ^ m • r y) := fun y => by
    refine (Matrix.updateRow_eq_self (J y) j).symm.trans ?_
    congr 1
    funext k
    show fderiv ℂ (fun z => MvPolynomial.eval z (P j)) y (Pi.single k 1) = _
    have h1 : (fun z => MvPolynomial.eval z (P j)) = fun z => pr M (simpleRoot j) z ^ (m + 1) * e z := funext hPe
    have h2 := ((hasDerivAt_pow (m + 1) (pr M (simpleRoot j) y)).comp_hasFDerivAt y (pr M (simpleRoot j)).hasFDerivAt).mul (hea y).differentiableAt.hasFDerivAt
    rw [h1]
    refine (congrArg (fun l : (B → ℂ) →L[ℂ] ℂ => l (Pi.single k 1)) h2.fderiv).trans ?_
    simp only [r, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.smul_apply, Nat.add_sub_cancel, Function.comp]
    push_cast; ring
  have hdet : ∀ y, pr M (simpleRoot j) y ≠ 0 → ((J y).updateRow j (r y)).det = c * R y ^ m := fun y hy => by
    have h1 : (J y).det = c * CLSOL.prodF cs y ^ m := hJ y
    rw [hrow y, Matrix.det_updateRow_smul, hprod, mul_pow] at h1
    exact mul_left_cancel₀ (pow_ne_zero m hy) (by rw [h1]; ring)
  have hfc : ∀ {f : (B → ℂ) → ℂ}, (∀ z, AnalyticAt ℂ f z) → ∀ k : B, Continuous fun y => fderiv ℂ f y (Pi.single k 1) := fun {f} hf k =>
    continuous_iff_continuousAt.2 fun y => ((hf y).fderiv.continuousAt).clm_apply continuousAt_const
  have hc1 : Continuous fun y => ((J y).updateRow j (r y)).det := by
    refine Continuous.matrix_det (continuous_matrix fun i k => ?_)
    by_cases hi : i = j
    · subst hi
      simp only [Matrix.updateRow_self]
      exact (continuous_const.mul (continuous_iff_continuousAt.2 fun y => (hea y).continuousAt)).add ((pr M (simpleRoot i)).continuous.mul (hfc hea k))
    · simp only [Matrix.updateRow_ne hi]
      exact hfc (hPa i) k
  have hc2 : Continuous fun y => c * R y ^ m := continuous_const.mul ((continuous_finsetProd _ fun b _ => (pr M b).continuous).pow m)
  have hne : pr M (simpleRoot j) ≠ 0 := fun h => by
    have h1 := NFORM.one_PR cs (CLHREAL.simple_PR cs j)
    have h2 : pr M (simpleRoot j) (cv (simpleRoot j)) = 0 := by rw [h]; rfl
    rw [CLHREAL.pr_cv, h1] at h2
    simp at h2
  have hD : Dense {y | pr M (simpleRoot j) y ≠ 0} := (dense_compl_singleton (0 : ℂ)).preimage ((pr M (simpleRoot j)).isOpenMap_of_ne_zero hne)
  have h1 := congrFun (hc1.ext_on hD hc2 fun y hy => hdet y hy) z
  have h2 : r z = 0 := funext fun k => by simp [r, hez, h0]
  rw [h2, Matrix.det_eq_zero_of_row_eq_zero j fun k => by simp] at h1
  refine mul_ne_zero hc (pow_ne_zero m (Finset.prod_ne_zero_iff.2 fun b hb => ?_)) h1.symm
  have h3 := hz b ((CLHREAL.mem_PR cs).1 (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb)
  intro h4; rw [h4] at h3; exact lt_irrefl _ h3

/-- the local form at the wall, each level -/
theorem loc_form (hM : IsIrreducible M) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p)
    (hline : ∀ j F, BVm cs χ m (tube M) F → (∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → F (re2c x) = 0) → ∀ z ∈ closure (tube M), F z = F (cv (ω j)) * p j z) (j : B) :
    ∃ e : (B → ℂ) → ℂ, AnalyticOnNhd ℂ e (TL cs j) ∧ (∀ z ∈ TL cs j, pr M (simpleRoot j) z = 0 → e z ≠ 0) ∧ ∀ z ∈ tube M, p j z = pr M (simpleRoot j) z ^ (m + 1) * e z := by
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨e, h1, h2, h3⟩ := loc_even hM hm he hω hp hline j
    exact ⟨e, fun z _ => h1 z, h2, h3⟩
  · obtain ⟨q, d, E, D⟩ := ENDSM.half_o cs χ hm ho hM hω hp
    obtain ⟨v, h1, -, h2, h3, -⟩ := CNTU.unitProof_CNT B W M cs hM χ m ho ω hω p hp d D j
    exact ⟨v, h1, h2, h3⟩

theorem TL_open (j : B) : IsOpen (TL cs j) := by
  have h : TL cs j = ⋂ b ∈ (CLHREAL.PR cs).erase (simpleRoot j), {z | 0 < (pr M b z).re} := by
    ext z
    simp only [mem_iInter, mem_setOf_eq, Finset.mem_erase]
    exact ⟨fun h b hb => h b ((CLHREAL.mem_PR cs).1 hb.2) hb.1, fun h b hb hj => h b ⟨hj, (CLHREAL.mem_PR cs).2 hb⟩⟩
  rw [h]
  exact isOpen_biInter_finset fun b _ => isOpen_lt continuous_const (Complex.continuous_re.comp (pr M b).continuous)

/-- **lem:wall**: source, hand proof and fidelity statement are in the head of the file. -/
theorem lem_wall (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) :
    ∃ p : B → (B → ℂ) → ℂ,
      (∀ j, BVm cs χ m (tube M) (p j)) ∧
      (∀ j, ∀ x ∈ oCh M, (p j (re2c x)).im = 0 ∧ 0 < (p j (re2c x)).re) ∧
      (∀ j, ∀ z ∈ closure (tube M), pr M (simpleRoot j) z = 0 → p j z = 0) ∧
      (∀ j l, l ≠ j → p j (cv (ω l)) = 0) ∧ (∀ j, (p j (cv (ω j))).im = 0 ∧ 0 < (p j (cv (ω j))).re) ∧
      (∀ j, ∃ (N : Set (B → ℂ)) (e : (B → ℂ) → ℂ), IsOpen N ∧ (∀ x, prR M (simpleRoot j) x = 0 → (∀ k, k ≠ j → 0 < prR M (simpleRoot k) x) → re2c x ∈ N) ∧ AnalyticOnNhd ℂ e N ∧ (∀ z ∈ N, e z ≠ 0) ∧
        ∀ z ∈ N ∩ tube M, p j z = pr M (simpleRoot j) z ^ (m + 1) * e z) ∧
      (∀ j f, (∀ z ∈ tube M, IsSolm cs χ m f z) → ((∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → Tendsto f (𝓝[tube M] re2c x) (𝓝 0)) ↔ ∃ a : ℂ, ∀ z ∈ tube M, f z = a * p j z)) ∧
      (∀ f, (∀ z ∈ tube M, IsSolm cs χ m f z) → ∃! a : B → ℂ, ∀ z ∈ tube M, f z = ∑ i, a i * p i z) ∧
      ∀ j k, IsTurnm cs χ m 1 j (fun z => uS χ m k * p k z) (Tq χ m (fun k z => uS χ m k * p k z) j k) := by
  obtain ⟨p, hb, hd, hex, hinv, hconj, hpos, hz, hline⟩ := (BOUNDM.unitProof_BOUNDM B W M cs hM χ m hm).2.2.2.2.2 ω hω
  have hre : ∀ j, ∀ x ∈ cCh M, (p j (re2c x)).im = 0 := fun j x hx => by
    have h1 := hconj j (re2c x) (CLBOUND.re2c_cl cs χ hM hx)
    have h2 : (fun i => (starRingEnd ℂ) (re2c x i)) = re2c x := by funext i; simp [re2c]
    rw [h2] at h1
    exact Complex.conj_eq_iff_im.1 h1.symm
  obtain ⟨c, hc, ht⟩ : ∃ c : B → ℝ, (∀ j, 0 < c j) ∧ ∀ j k, IsTurnm cs χ m 1 j (fun z => uS χ m k * ((c k : ℂ) * p k z)) (Tq χ m (fun k z => uS χ m k * ((c k : ℂ) * p k z)) j k) :=
    (Nat.even_or_odd m).elim (fun he => turn_even hM hm he hω hpos hre hline) fun ho => turn_odd hM hm ho hω ⟨hb, hd⟩
  have hc' : ∀ j, (c j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hc j).ne'
  have hωc : ∀ j, cv (ω j) ∈ closure (tube M) := fun j => by rw [CLBOUND.cv_re2c]; exact CLBOUND.re2c_cl cs χ hM (CLBOUND.wt_cl hω j)
  have hcl : ∀ f, (∀ z ∈ tube M, IsSolm cs χ m f z) → ∃ F, BVm cs χ m (tube M) F ∧ EqOn F f (tube M) := fun f hf => BOUNDM.BVm.ex cs χ m (BOUNDM.good_tube cs χ m hM) hf
  have hlim : ∀ {F f : (B → ℂ) → ℂ}, BVm cs χ m (tube M) F → EqOn F f (tube M) → ∀ z ∈ closure (tube M), Tendsto f (𝓝[tube M] z) (𝓝 (F z)) := fun {F f} hF h z hz' =>
    (((hF.2 z hz').mono subset_closure).tendsto).congr' (by filter_upwards [self_mem_nhdsWithin] with y hy using h hy)
  refine ⟨fun j z => (c j : ℂ) * p j z, fun j => ?_, fun j x hx => ?_, fun j z h1 h2 => by dsimp only; rw [hz j z h1 h2, mul_zero], fun j l h => by dsimp only; rw [hd, ite_eq_right h, mul_zero], fun j => ?_, fun j => ?_, fun j f hf => ?_, fun f hf => ?_, ht⟩
  · have := BOUNDM.BVm.lin cs χ m (hb j) (hb j) (c j : ℂ) 0
    simpa using this
  · have hx' : x ∈ cCh M := fun j => (hx j).le
    dsimp only
    refine ⟨by rw [Complex.im_ofReal_mul, hre j x hx', mul_zero], ?_⟩
    rw [Complex.re_ofReal_mul]; exact mul_pos (hc j) (hpos j x hx' (hx j).ne')
  · dsimp only; rw [hd, ite_eq_left rfl, mul_one]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact hc j⟩
  · obtain ⟨e, h1, h2, h3⟩ := loc_form hM hm hω ⟨hb, hd⟩ hline j
    refine ⟨TL cs j ∩ e ⁻¹' {0}ᶜ, fun z => (c j : ℂ) * e z, h1.continuousOn.isOpen_inter_preimage (TL_open j) isOpen_compl_singleton, fun x h4 h5 => ?_, fun z hz => analyticAt_const.mul (h1 z hz.1),
      fun z hz => mul_ne_zero (hc' j) hz.2, fun z hz => by dsimp only; rw [h3 z hz.2]; ring⟩
    have h6 := wall_TL (cs := cs) j h4 h5
    exact ⟨h6, h2 _ h6 (by rw [OBEDGE.pr_re2c, h4, Complex.ofReal_zero])⟩
  · obtain ⟨F, hF, hFf⟩ := hcl f hf
    constructor
    · intro h
      refine ⟨F (cv (ω j)) * (c j : ℂ)⁻¹, fun z hz' => ?_⟩
      have h1 := hline j F hF (fun x hx hx0 => by
        have h2 := CLBOUND.re2c_cl cs χ hM hx
        haveI : (𝓝[tube M] (re2c x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
        exact tendsto_nhds_unique (hlim hF hFf _ h2) (h x hx hx0)) z (subset_closure hz')
      rw [← hFf hz', h1]; field_simp [hc' j]
    · rintro ⟨a, ha⟩ x hx hx0
      have h2 := CLBOUND.re2c_cl cs χ hM hx
      have h3 := (hlim (hb j) (fun z _ => rfl) (re2c x) h2).const_mul (a * c j)
      rw [hz j _ h2 (by rw [OBEDGE.pr_re2c, hx0, Complex.ofReal_zero]), mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz'
      rw [ha z hz']; ring
  · obtain ⟨F, hF, hFf⟩ := hcl f hf
    refine ⟨fun i => F (cv (ω i)) * (c i : ℂ)⁻¹, fun z hz' => ?_, fun a ha => funext fun i => ?_⟩
    · rw [← hFf hz', hex F hF z (subset_closure hz')]
      exact Finset.sum_congr rfl fun i _ => by field_simp [hc' i]
    · have h1 := hlim hF hFf (cv (ω i)) (hωc i)
      have h2 : Tendsto f (𝓝[tube M] cv (ω i)) (𝓝 (∑ k, a k * ((c k : ℂ) * p k (cv (ω i))))) := by
        have h3 : Tendsto (fun z => ∑ k, a k * ((c k : ℂ) * p k z)) (𝓝[tube M] cv (ω i)) (𝓝 (∑ k, a k * ((c k : ℂ) * p k (cv (ω i))))) :=
          tendsto_finsetSum _ fun k _ => ((hlim (hb k) (fun z _ => rfl) _ (hωc i)).const_mul _).const_mul _
        exact h3.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz' using (ha z hz').symm)
      haveI : (𝓝[tube M] cv (ω i)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hωc i)
      have h4 := tendsto_nhds_unique h1 h2
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [hd, ite_eq_right (Ne.symm hk)]; simp) (fun h => absurd (Finset.mem_univ i) h), hd, ite_eq_left rfl] at h4
      rw [h4]; field_simp [hc' i]

end Z3Wall

end
