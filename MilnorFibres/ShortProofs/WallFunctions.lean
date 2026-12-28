/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.WallNumbers
import MilnorFibres.ShortProofs.WallLocalForm
import Library.MilnorSteps.TurnCongr

/-!
# Lemma 3.2: the wall functions and their half turns

HAND PROOF. (1) The wall functions `p_j` (edge basis). By Lemma 3.1 the flat functions on `C` extend continuously to the closed chamber, and those that vanish on `H_j = {α_j = 0}` form a line; conjugation gives a real generator `p_j`. At a critical point `x` of `p_j` on an open spherical face with span `Y` the gradient on `Y` is `κ p_j(x) x`,
and for `v ∈ Y` orthogonal to `x` the restricted system gives `D_v grad = κ(κ - 1) p_j(x) v`; so the spherical Hessian is `κ(κ - 2) p_j(x)`, and `κ > 2`. So positive maxima and negative minima on the compact spherical chamber are vertices. As `p_j = 0` on `H_j`, only the ray of `ω_j` can carry one. Choose the sign with `p_j(ω_j) > 0`; then `p_j ≥ 0`.
A zero off `H_j` in an open face gives gradient `0` there, so `p_j = 0` on this face and, by continuity, on the ray of `ω_j`, a contradiction. The matrix `(p_j(ω_i))` is diagonal and invertible, so the `p_j` are a basis.
(2) The line. If `f = ∑ b_i p_i` tends to `0` on `H_j`, then at `ω_i ∈ H_j`, `i ≠ j`, we get `b_i = 0`. So `f = b_j p_j`; the converse is clear.
(3) The local form `p_j = α_j^(m+1) e` near the open wall: Lemma A.1 in rank one (file WallLocalForm).
(4) The half turns. `T_j p_k = p_k + a_jk p_j`, `T_j p_j = (-1)^(m+1) p_j`. For `j ≠ k` Lemma A.1 at a point of the common face reduces `a_jk` to rank two (files WallCompare, WallTurns), and there `a = i^m Γ_jk` by evaluation at an isotropic point (file WallRankTwo). So `a_jk = i^m Γ_jk β`, `a_kj = i^m Γ_jk / β`, `β > 0`.
The diagram is a tree, so positive factors `c_j` make both numbers `i^m Γ_jk` (file WallNumbers). Replace `p_j` by `c_j p_j`.
(5) Put `q_j = p_j` for `j ∈ I_0` and `q_j = i^m p_j` for `j ∈ I_1`. For `j`, `k` of different colour `i^m · i^m = (-1)^m` gives the stated coefficient `1` or `(-1)^m`; for one colour `Γ_jk = 0`. QED

FIDELITY STATEMENT. The statement is for each finite irreducible `W`, each two-colouring and `m ≥ 1` (as in the print), and it is word for word the statement `Z3Wall.lem_wall` of the library (last lines of the file). The flat functions on `C` are represented on the tube `C + iV`, which is convex and has no mirror point.
`IsSolm`: flat of level `m` near the point. `BVm`: with continuous extension to the closure. `re2c x` is the real point `x`, `oCh`, `cCh` the open and the closed chamber, `cv (ω l)` the point `ω_l`. "`f` vanishes on the wall" is: `f` tends to `0` at each point of the closed wall. `uS χ m k` is `i^m` for `k ∈ I_1` and `1` for `k ∈ I_0`.
`IsTurnm cs χ m 1 j f g` says `T_j f = g`: a flat function `F` on the convex set `{Re b > 0 for the positive roots b ≠ α_j, Im α_j > 0}` is `f` on its part in the tube, and `g(z) = F(s_j z)`. `Tq` is the right side of (3.3): `(-1)^(m+1) q_j` for `k = j`, `q_k + Γ_jk q_j` for `j ∈ I_1`, `q_k + (-1)^m Γ_jk q_j` for `j ∈ I_0`.
From the library file with this statement only the two definitions `Tq` and `Gam` are used, no theorem. Quoted from the general library: the edge basis with its positivity (the maximum principle of step (1)), the form of the half turns (`HREALM.numbers`), the scaling lemma on trees. Lemma A.1 is used in its proved form. No published theorem is a hypothesis.
REMARK ON THE PRINT. In step (4) the rank-two number is computed at the level `m` itself. The print does the same.
-/
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
namespace MilnorFibres.WallFunctions
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open SOLM (IsSolm)
open BOUNDM (BVm)
open HREALM (IsTurnm EBm)
open OBEDGE (tube re2c cCh oCh prR)
open ODDPLAN (uS)
open Z3Flat
open Z3Wall (Tq Gam)
open MilnorFibres.WallNumbers

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- `i^m` times the factor of `q_k` is `1` or `(-1)^m` times the factor of `q_j` -/
theorem factor {j k : B} (h : χ.colour j ≠ χ.colour k) : uS χ m k * Complex.I ^ m = (if χ.colour j = true then 1 else (-1 : ℂ) ^ m) * uS χ m j := by
  have hI : Complex.I ^ m * Complex.I ^ m = (-1 : ℂ) ^ m := by rw [← mul_pow, Complex.I_mul_I]
  unfold uS
  cases hj : χ.colour j <;> cases hk : χ.colour k <;> simp_all

/-- **Lemma: the wall functions and their half turns.** -/
theorem wall_functions (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) :
    ∃ p : B → (B → ℂ) → ℂ,
      -- the `p_j` are flat functions on the tube `C + iV`, continuous on the closure
      (∀ j, BVm cs χ m (tube M) (p j)) ∧
      -- real and positive on `C`, zero on the wall `H_j`, zero at `ω_l`, `l ≠ j`, positive at `ω_j`
      (∀ j, ∀ x ∈ oCh M, (p j (re2c x)).im = 0 ∧ 0 < (p j (re2c x)).re) ∧
      (∀ j, ∀ z ∈ closure (tube M), pr M (simpleRoot j) z = 0 → p j z = 0) ∧
      (∀ j l, l ≠ j → p j (cv (ω l)) = 0) ∧ (∀ j, (p j (cv (ω j))).im = 0 ∧ 0 < (p j (cv (ω j))).re) ∧
      -- near the open wall `p_j` is `α_j^(m+1)` times a holomorphic function without zeros
      (∀ j, ∃ (N : Set (B → ℂ)) (e : (B → ℂ) → ℂ), IsOpen N ∧ (∀ x, prR M (simpleRoot j) x = 0 → (∀ k, k ≠ j → 0 < prR M (simpleRoot k) x) → re2c x ∈ N) ∧ AnalyticOnNhd ℂ e N ∧ (∀ z ∈ N, e z ≠ 0) ∧
        ∀ z ∈ N ∩ tube M, p j z = pr M (simpleRoot j) z ^ (m + 1) * e z) ∧
      -- the flat functions that vanish on the wall `H_j` form the line of `p_j`
      (∀ j f, (∀ z ∈ tube M, IsSolm cs χ m f z) → ((∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → Tendsto f (𝓝[tube M] re2c x) (𝓝 0)) ↔ ∃ a : ℂ, ∀ z ∈ tube M, f z = a * p j z)) ∧
      -- the `p_j` form a basis of the flat functions
      (∀ f, (∀ z ∈ tube M, IsSolm cs χ m f z) → ∃! a : B → ℂ, ∀ z ∈ tube M, f z = ∑ i, a i * p i z) ∧
      -- the half turns of `q_i = p_i` (`i ∈ I_0`), `q_k = i^m p_k` (`k ∈ I_1`)
      ∀ j k, IsTurnm cs χ m 1 j (fun z => uS χ m k * p k z) (Tq χ m (fun k z => uS χ m k * p k z) j k) := by
  classical
  obtain ⟨p, q, E⟩ := EBm.ex cs hm hM χ hω
  obtain ⟨a, ha, -, hd, -⟩ := HREALM.numbers cs hm hM hω E
  obtain ⟨c, hc, hca⟩ := scale hM hm hω E ha
  have hc' : ∀ j, (c j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hc j).ne'
  have hωc : ∀ j, cv (ω j) ∈ closure (tube M) := fun j => by rw [CLBOUND.cv_re2c]; exact CLBOUND.re2c_cl cs χ hM (CLBOUND.wt_cl hω j)
  have hed := E.edge cs hω
  have hlim : ∀ (b : B → ℂ), ∀ z ∈ closure (tube M), Tendsto (fun z => ∑ i, b i * p i z) (𝓝[tube M] z) (𝓝 (∑ i, b i * p i z)) := fun b z hz =>
    ((MilnorFibres.WallCompare.lc_cont E b z hz).mono subset_closure).tendsto
  have hne : ∀ z ∈ closure (tube M), (𝓝[tube M] z).NeBot := fun z hz => mem_closure_iff_nhdsWithin_neBot.1 hz
  have hval : ∀ (b : B → ℂ) i, ∑ k, b k * p k (cv (ω i)) = b i := fun b i => by
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [hed, ite_eq_right (Ne.symm hk), mul_zero]) (fun h => absurd (Finset.mem_univ i) h), hed, ite_eq_left rfl, mul_one]
  have hz := fun j z h1 h2 => MilnorFibres.WallCompare.p_wall hM hω E j (z := z) h1 h2
  have hexp : ∀ f, (∀ z ∈ tube M, IsSolm cs χ m f z) → ∃ b : B → ℂ, ∀ z ∈ tube M, f z = ∑ i, b i * p i z := fun f hf => HREALM.lc_ex cs hm hM hω E hf
  refine ⟨fun j z => (c j : ℂ) * p j z, fun j => ?_, fun j x hx => ?_, fun j z h1 h2 => by dsimp only; rw [hz j z h1 h2, mul_zero], fun j l h => by dsimp only; rw [hed, ite_eq_right h, mul_zero], fun j => ?_, fun j => ?_, fun j f hf => ?_, fun f hf => ?_, fun j k => ?_⟩
  · have := BOUNDM.BVm.lin cs χ m (E.bv j) (E.bv j) (c j : ℂ) 0
    simpa using this
  · have hx' : x ∈ cCh M := fun j => (hx j).le
    dsimp only
    rw [E.re j x hx', ← Complex.ofReal_mul]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact mul_pos (hc j) (E.pos j x hx' (hx j).ne')⟩
  · dsimp only; rw [hed, ite_eq_left rfl, mul_one]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact hc j⟩
  · obtain ⟨N, e, h1, h2, h3, h4, h5⟩ := MilnorFibres.WallLocalForm.form hM hm hω E j
    exact ⟨N, fun z => (c j : ℂ) * e z, h1, h2, fun z hz => analyticAt_const.mul (h3 z hz), fun z hz => mul_ne_zero (hc' j) (h4 z hz), fun z hz => by dsimp only; rw [h5 z hz]; ring⟩
  · obtain ⟨b, hb⟩ := hexp f hf
    constructor
    · intro h
      have hb0 : ∀ i, i ≠ j → b i = 0 := fun i hi => by
        have h1 := h (fun k => ω i k) (CLBOUND.wt_cl hω i) (by rw [OBEDGE.prR_coe, CLBOUND.wt_val hω, ite_eq_right (Ne.symm hi)])
        rw [← CLBOUND.cv_re2c] at h1
        have h2 := (hlim b _ (hωc i)).congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (hb z hz).symm)
        haveI := hne _ (hωc i)
        rw [← hval b i]; exact tendsto_nhds_unique h2 h1
      refine ⟨b j * (c j : ℂ)⁻¹, fun z hz => ?_⟩
      rw [hb z hz, Finset.sum_eq_single j (fun i _ hi => by rw [hb0 i hi, zero_mul]) fun h => absurd (Finset.mem_univ j) h]
      have := hc' j; field_simp
    · rintro ⟨b', hb'⟩ x hx hx0
      have h2 := CLBOUND.re2c_cl cs χ hM hx
      have h3 := ((((E.bv j).2 _ h2).mono subset_closure).tendsto).const_mul (b' * c j)
      rw [hz j _ h2 (by rw [OBEDGE.pr_re2c, hx0, Complex.ofReal_zero]), mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz'
      rw [hb' z hz']; ring
  · obtain ⟨b, hb⟩ := hexp f hf
    refine ⟨fun i => b i * (c i : ℂ)⁻¹, fun z hz => ?_, fun b' hb' => funext fun i => ?_⟩
    · rw [hb z hz]; exact Finset.sum_congr rfl fun i _ => by have := hc' i; field_simp
    · have h1 : ∀ z ∈ tube M, CLHREAL.lc p b z = CLHREAL.lc p (fun i => b' i * c i) z := fun z hz => by
        show ∑ i, _ = ∑ i, _
        rw [← hb z hz, hb' z hz]; exact Finset.sum_congr rfl fun i _ => by ring
      have h2 := congrFun (HREALM.lc_inj cs hM hω E h1) i
      have := hc' i
      rw [h2]; field_simp
  · have h1 := HREALM.turn_sum cs χ m (Finset.univ : Finset Unit) (f := fun _ => p k) (g := fun _ z => p k z + a j k * p j z) (fun _ => ha j k) fun _ => uS χ m k * (c k : ℂ)
    refine HREALM.turn_congr cs χ m h1 (fun z _ => by simp; ring) fun z _ => ?_
    unfold Tq
    simp only [Finset.univ_unique, Finset.sum_singleton]
    by_cases h : k = j
    · subst h; rw [ite_eq_left rfl, ← hd k]; ring
    · rw [ite_eq_right h]
      by_cases h2 : χ.colour j = χ.colour k
      · have h3 := two_of_col (Ne.symm h) h2
        have h4 := hca j k (Ne.symm h)
        rw [Ga_two h3, zero_mul, Complex.ofReal_zero, mul_zero] at h4
        have h5 : (Gam M j k : ℂ) = 0 := by have := Ga_two h3; exact_mod_cast this
        rw [h5, (mul_eq_zero.1 h4).resolve_left (hc' k)]; ring
      · have h4 := hca j k (Ne.symm h)
        have h5 := factor (m := m) h2
        have h6 : (Gam M j k : ℂ) = Ga M j k := rfl
        rw [h6]; push_cast at h4
        linear_combination -(uS χ m k * p j z) * h4 - (Ga M j k * c j * p j z) * h5
end MilnorFibres.WallFunctions

/-- the statement is word for word that of the first proof in `Library/` -/
theorem same_wall_functions : type_of% @Z3Wall.lem_wall := @MilnorFibres.WallFunctions.wall_functions
#print axioms MilnorFibres.WallFunctions.wall_functions
