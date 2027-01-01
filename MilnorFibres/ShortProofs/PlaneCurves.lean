/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.PuncturedSurface
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.AlgebraicTopology.SingularHomology.Basic

@[expose] public section

/-!
# Examples 1.3 and 10.4: the closure of the Milnor fibre in the projective plane

HAND PROOF. Let `P` be a form of degree `D` in two variables and let `C` be the plane curve `P(x_0, x_1) = x_2^D`.
1. (`aff_emb`, `image_fibre`) The chart `z ↦ [z_0 : z_1 : 1]` is an open embedding of `ℂ²` in the projective plane. It takes `{P = 1}` onto the points of `C` with `x_2 ≠ 0`: if `P(v_0, v_1) = v_2^D` and `v_2 ≠ 0`, then `P(v_0/v_2, v_1/v_2) = 1`.
2. (`closure_fibre`) The closure of the image is `C`. `C` is closed. Let `[v_0 : v_1 : 0]` be a point of `C`, so `P(v_0, v_1) = 0`. As `P ≠ 0`, the zeros of `P` have no interior point (identity theorem), so there are `w_n → (v_0, v_1)` with `P(w_n) ≠ 0`. Let `t_n` be a `D`-th root of `P(w_n)`. Then `t_n → 0` and `t_n ≠ 0`, and the points `[w_n : t_n]` are in the image and tend to `[v_0 : v_1 : 0]`.
3. (`infinity_card`) The points of `C` with `x_2 = 0` are the points `[v_0 : v_1 : 0]` with `P(v_0, v_1) = 0`.

FIDELITY STATEMENT. Lemmas for `GenusOfSurface.genus_twentyone`, and the definitions `Plane`, `planeCurve`, `infinity`, `H1` and `HasGenus` of its statement. `HasGenus T g`: the first singular homology of `T` with integral coefficients (Mathlib) is free of the rank `2g`. For a closed connected orientable surface this is the genus (Hatcher, Algebraic Topology, Example 2.36: `H_1(M_g) = ℤ^(2g)`). No cited theorem.
-/

set_option autoImplicit false
noncomputable section
namespace MilnorFibres.GenusOfSurface
open MvPolynomial (eval pderiv X C rename)
open RankTwoForm (V2 curve zeros form_and_types ev_curve curve_smooth)
open PuncturedSurface (nd surface)
open Projectivization Topology Filter
open scoped ContinuousMap LinearAlgebra.Projectivization

/-- the complex projective plane, with the quotient topology -/
abbrev Plane : Type := ℙ ℂ (Fin 3 → ℂ)
/-- the zero set of the form `F` in the complex projective plane -/
def planeCurve (F : MvPolynomial (Fin 3) ℂ) : Set Plane := {p | eval p.rep F = 0}
/-- the line at infinity `x_2 = 0` -/
def infinity : Set Plane := {p | p.rep 2 = 0}
/-- the first singular homology with integral coefficients -/
abbrev H1 (T : Type) [TopologicalSpace T] : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of T)
/-- the genus read off from the homology: `H_1` is free of the rank `2g` (Hatcher, Algebraic Topology, Example 2.36) -/
def HasGenus (T : Type) [TopologicalSpace T] (g : ℕ) : Prop := Module.Free ℤ (H1 T) ∧ Module.finrank ℤ (H1 T) = 2 * g

theorem rep_zero {n D : ℕ} {F : MvPolynomial (Fin n) ℂ} (hF : F.IsHomogeneous D) (v : Fin n → ℂ) (hv : v ≠ 0) : eval (mk ℂ v hv).rep F = 0 ↔ eval v F = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ v hv
  rw [← ha, show (a • v : Fin n → ℂ) = (a : ℂ) • v from rfl, MILROT.ev_smul hF]
  simp

theorem mem_curve {D : ℕ} {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous D) (v : Fin 3 → ℂ) (hv : v ≠ 0) : mk ℂ v hv ∈ planeCurve F ↔ eval v F = 0 := rep_zero hF v hv

theorem mem_inf (v : Fin 3 → ℂ) (hv : v ≠ 0) : mk ℂ v hv ∈ infinity ↔ v 2 = 0 := by
  have := rep_zero (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)) v hv
  simpa [infinity] using this

theorem curve_closed {D : ℕ} {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous D) : IsClosed (planeCurve F) := by
  rw [← isQuotientMap_mk'.isClosed_preimage]
  have : (mk' ℂ : {v : Fin 3 → ℂ // v ≠ 0} → Plane) ⁻¹' planeCurve F = {v | eval v.1 F = 0} := Set.ext fun v => mem_curve hF v.1 v.2
  rw [this]
  exact isClosed_eq ((MvPolynomial.continuous_eval F).comp continuous_subtype_val) continuous_const

theorem plane_compact : CompactSpace Plane := by
  have hs : IsCompact (Metric.sphere (0 : Fin 3 → ℂ) 1) := isCompact_sphere _ _
  haveI := isCompact_iff_compactSpace.1 hs
  have h0 : ∀ v : Metric.sphere (0 : Fin 3 → ℂ) 1, v.1 ≠ 0 := fun v h => by
    have := v.2; rw [mem_sphere_zero_iff_norm, h, norm_zero] at this; exact zero_ne_one this
  have hc : Continuous fun v : Metric.sphere (0 : Fin 3 → ℂ) 1 => mk ℂ v.1 (h0 v) := continuous_mk continuous_subtype_val h0
  refine ⟨?_⟩
  have : Set.range (fun v : Metric.sphere (0 : Fin 3 → ℂ) 1 => mk ℂ v.1 (h0 v)) = Set.univ := Set.eq_univ_of_forall fun p => by
    induction p using Projectivization.ind with
    | h v hv =>
      have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
      refine ⟨⟨(‖v‖ : ℂ)⁻¹ • v, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      · exact (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(‖v‖ : ℂ)⁻¹, rfl⟩
  rw [← this]
  exact isCompact_range hc

theorem aff_ne (z : V2) : (![z 0, z 1, 1] : Fin 3 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 2)
/-- the affine chart `z ↦ [z_0 : z_1 : 1]` -/
def aff (z : V2) : Plane := mk ℂ ![z 0, z 1, 1] (aff_ne z)

theorem aff_emb : IsOpenEmbedding aff := by
  have key : ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0) (z : V2), aff z = mk ℂ v hv ↔ v 2 ≠ 0 ∧ z = ![v 0 / v 2, v 1 / v 2] := fun v hv z => by
    unfold aff
    rw [mk_eq_mk_iff']
    constructor
    · rintro ⟨a, ha⟩
      have h0 : a * v 0 = z 0 := by simpa using congrFun ha 0
      have h1 : a * v 1 = z 1 := by simpa using congrFun ha 1
      have h2 : a * v 2 = 1 := by simpa using congrFun ha 2
      have h3 : v 2 ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact zero_ne_one h2
      have h4 : a = (v 2)⁻¹ := eq_inv_of_mul_eq_one_left h2
      refine ⟨h3, funext fun i => ?_⟩
      fin_cases i
      · simp [← h0, h4, div_eq_inv_mul]
      · simp [← h1, h4, div_eq_inv_mul]
    · rintro ⟨h3, rfl⟩
      refine ⟨(v 2)⁻¹, funext fun i => ?_⟩
      fin_cases i <;> simp [div_eq_inv_mul, h3]
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · refine continuous_mk ?_ aff_ne
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const
  · intro z w h
    have := (key _ (aff_ne w) z).1 h
    rw [this.2]; funext i; fin_cases i <;> simp
  · intro U hU
    rw [← isQuotientMap_mk'.isOpen_preimage]
    have e : (mk' ℂ : {v : Fin 3 → ℂ // v ≠ 0} → Plane) ⁻¹' (aff '' U) = {v | v.1 2 ≠ 0} ∩ (fun v : {v : Fin 3 → ℂ // v ≠ 0} => (![v.1 0 / v.1 2, v.1 1 / v.1 2] : V2)) ⁻¹' U := by
      ext v
      constructor
      · rintro ⟨z, hz, h⟩
        have := (key v.1 v.2 z).1 h
        exact ⟨this.1, by rw [Set.mem_preimage, ← this.2]; exact hz⟩
      · rintro ⟨h, hz⟩
        exact ⟨_, hz, (key v.1 v.2 _).2 ⟨h, rfl⟩⟩
    rw [e]
    have c : ∀ i : Fin 3, Continuous fun v : {v : Fin 3 → ℂ // v ≠ 0} => v.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun (c 2) continuous_const) hU
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact (c 0).continuousOn.div (c 2).continuousOn fun v hv => hv
    · exact (c 1).continuousOn.div (c 2).continuousOn fun v hv => hv

section Form
variable {D : ℕ} (hD : 1 ≤ D) {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsHomogeneous D)

include hP in
theorem curve_hom : (curve D P).IsHomogeneous D := (hP.rename_isHomogeneous).sub (by simpa using (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow D)

include hD hP in
/-- the affine part of the curve is the fibre -/
theorem image_fibre : aff '' {z | eval z P = 1} = planeCurve (curve D P) \ infinity := by
  ext p
  induction p using Projectivization.ind with
  | h v hv =>
    rw [Set.mem_diff, mem_curve (curve_hom hP), mem_inf, ev_curve]
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).1 h.symm
      have h0 : a * z 0 = v 0 := by simpa using congrFun ha 0
      have h1 : a * z 1 = v 1 := by simpa using congrFun ha 1
      have h2 : a = v 2 := by simpa using congrFun ha 2
      have e : (![v 0, v 1] : V2) = a • z := funext fun i => by fin_cases i <;> simp [h0, h1]
      have hz : eval z P = 1 := hz
      refine ⟨by rw [e, MILROT.ev_smul hP, hz, h2, mul_one, sub_self], fun h3 => hv ?_⟩
      rw [← h2] at h3
      rw [← ha, h3, zero_smul]
    · rintro ⟨h, h2⟩
      refine ⟨(v 2)⁻¹ • ![v 0, v 1], ?_, ?_⟩
      · show eval _ P = 1
        rw [MILROT.ev_smul hP, sub_eq_zero.1 h, ← mul_pow, inv_mul_cancel₀ h2, one_pow]
      · refine (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(v 2)⁻¹, funext fun i => ?_⟩
        fin_cases i <;> simp [h2]

/-- the zeros of a form that is not `0` have no interior point -/
theorem dense_ne (h0 : P ≠ 0) : Dense {z : V2 | eval z P ≠ 0} := by
  intro v
  rw [mem_closure_iff_frequently]
  intro h
  refine h0 (MvPolynomial.funext fun x => ?_)
  have h1 : AnalyticOnNhd ℂ (fun z : V2 => eval z P) Set.univ := AnalyticOnNhd.eval_mvPolynomial P
  have h2 : (fun z : V2 => eval z P) =ᶠ[𝓝 v] 0 := h.mono fun z hz => not_not.1 hz
  have := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ v) h2 (Set.mem_univ x)
  simpa using this

include hD hP in
/-- **the closure of the fibre in the projective plane is the curve `P(x_0, x_1) = x_2^D`** -/
theorem closure_fibre (h0 : P ≠ 0) : closure (aff '' {z | eval z P = 1}) = planeCurve (curve D P) := by
  refine Set.Subset.antisymm (closure_minimal (by rw [image_fibre hD hP]; exact Set.diff_subset) (curve_closed (curve_hom hP))) fun p hp => ?_
  by_cases hi : p ∈ infinity
  swap
  · exact subset_closure (by rw [image_fibre hD hP]; exact ⟨hp, hi⟩)
  induction p using Projectivization.ind with
  | h v hv =>
    rw [mem_inf] at hi
    rw [mem_curve (curve_hom hP), ev_curve, hi, zero_pow (by omega), sub_zero] at hp
    obtain ⟨w, hw, hl⟩ := mem_closure_iff_seq_limit.1 (dense_ne h0 ![v 0, v 1])
    let t : ℕ → ℂ := fun n => (eval (w n) P) ^ ((D : ℂ)⁻¹)
    have ht : ∀ n, t n ^ D = eval (w n) P := fun n => Complex.cpow_nat_inv_pow _ (by omega)
    have ht0 : ∀ n, t n ≠ 0 := fun n h => hw n (by rw [← ht, h, zero_pow (by omega)])
    have hl2 : Tendsto (fun n => eval (w n) P) atTop (𝓝 0) := by
      have := ((MvPolynomial.continuous_eval P).tendsto (![v 0, v 1] : V2)).comp hl
      rw [hp] at this; exact this
    have htl : Tendsto t atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ‖t n‖ ^ D) atTop (𝓝 0) := by
        have := hl2.norm; rw [norm_zero] at this
        refine this.congr fun n => ?_
        rw [← ht, norm_pow]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h2 := (Real.continuous_rpow_const (q := (D : ℝ)⁻¹) (by positivity)).tendsto 0 |>.comp h1
      rw [Real.zero_rpow (by have : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
                             exact inv_ne_zero this)] at h2
      refine h2.congr fun n => ?_
      exact Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)
    have hne : ∀ n, (![w n 0, w n 1, t n] : Fin 3 → ℂ) ≠ 0 := fun n h => ht0 n (congrFun h 2)
    refine mem_closure_of_tendsto (f := fun n => mk ℂ _ (hne n)) (b := atTop) ?_ (Eventually.of_forall fun n => ?_)
    · have h1 : Tendsto (fun n => (⟨_, hne n⟩ : {v : Fin 3 → ℂ // v ≠ 0})) atTop (𝓝 ⟨v, hv⟩) := by
        rw [tendsto_subtype_rng]
        refine tendsto_pi_nhds.2 fun i => ?_
        have a := tendsto_pi_nhds.1 hl
        fin_cases i
        · simpa using a 0
        · simpa using a 1
        · simpa [hi] using htl
      exact (continuous_mk'.tendsto _).comp h1
    · rw [image_fibre hD hP]
      refine ⟨(mem_curve (curve_hom hP) _ _).2 ?_, fun h => ht0 n (by simpa using (mem_inf _ _).1 h)⟩
      rw [ev_curve]
      have e : (![w n 0, w n 1] : V2) = w n := funext fun i => by fin_cases i <;> rfl
      simp [e, ht]

include hD hP in
/-- the points of the curve on the line at infinity are the zeros of `P` on the projective line -/
theorem infinity_card : (planeCurve (curve D P) ∩ infinity).ncard = (zeros P).ncard := by
  let f : V2 →ₗ[ℂ] (Fin 3 → ℂ) := { toFun := fun z => ![z 0, z 1, 0], map_add' := fun x y => by funext i; fin_cases i <;> simp, map_smul' := fun c x => by funext i; fin_cases i <;> simp }
  have hf : Function.Injective f := fun x y h => funext fun i => by
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  have hm : planeCurve (curve D P) ∩ infinity = Projectivization.map f hf '' zeros P := by
    ext p
    induction p using Projectivization.ind with
    | h v hv =>
      rw [Set.mem_inter_iff, mem_curve (curve_hom hP), mem_inf, ev_curve]
      constructor
      · rintro ⟨h1, h2⟩
        rw [h2, zero_pow (by omega), sub_zero] at h1
        have hz : (![v 0, v 1] : V2) ≠ 0 := fun h => hv (funext fun i => by
          fin_cases i
          · exact congrFun h 0
          · exact congrFun h 1
          · exact h2)
        refine ⟨mk ℂ _ hz, (rep_zero hP _ hz).2 h1, ?_⟩
        rw [Projectivization.map_mk]
        congr 1
        funext i; fin_cases i
        · rfl
        · rfl
        · exact h2.symm
      · rintro ⟨q, hq, h⟩
        induction q using Projectivization.ind with
        | h z hz =>
          have hq : eval z P = 0 := (rep_zero hP z hz).1 hq
          rw [Projectivization.map_mk] at h
          obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).1 h.symm
          have h0 : a * z 0 = v 0 := by simpa [f] using congrFun ha 0
          have h1 : a * z 1 = v 1 := by simpa [f] using congrFun ha 1
          have h2 : v 2 = 0 := by simpa [f] using (congrFun ha 2).symm
          have e : (![v 0, v 1] : V2) = a • z := funext fun i => by fin_cases i <;> simp [h0, h1]
          exact ⟨by rw [e, MILROT.ev_smul hP, hq, h2, zero_pow (by omega), mul_zero, sub_zero], h2⟩
  rw [hm, Set.ncard_image_of_injective _ (Projectivization.map_injective f hf)]
end Form

end MilnorFibres.GenusOfSurface
end
