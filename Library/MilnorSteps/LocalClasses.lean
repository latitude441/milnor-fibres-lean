/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorSteps.YyCont
public import Library.MilnorSteps.OddLevelOfTarget

@[expose] public section

set_option linter.unusedSectionVars false

namespace PLTOP

open Topology OnePoint Set Filter Complex N3LAT N3RATL N3REC N3CANC

open scoped MonoidAlgebra

section chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- the coordinates of an A₃ point give a chart of the complement of the line -/
theorem chart {F : V → ℂ} {x0 : V} {m : ℕ} (z : Fin (m + 1) → V → ℂ) (j : Fin (m + 1)) (hk : m + 1 + 1 = Module.finrank ℂ V)
    (hz : ∀ i, AnalyticAt ℂ (z i) x0 ∧ z i x0 = 0 ∧ fderiv ℂ (z i) x0 x0 = 0) (hli : LinearIndependent ℂ fun i => fderiv ℂ (z i) x0)
    (hF : ∀ᶠ y in 𝓝 x0, F y = z j y ^ 4 + ∑ i ∈ Finset.univ.erase j, z i y ^ 2) {lm : V →L[ℂ] ℂ} (hx : lm x0 = 1) :
    ∃ φ : OpenPartialHomeomorph (Tk lm) (ℂ × (Fin m → ℂ)), (0 : Tk lm) ∈ φ.source ∧ φ 0 = 0 ∧ ∀ y ∈ φ.source, F (x0 + (y : V)) = (φ y).1 ^ 4 + ∑ i, (φ y).2 i ^ 2 := by
  let ι : Tk lm →L[ℂ] V := (LinearMap.ker (lm : V →ₗ[ℂ] ℂ)).subtypeL
  let Z : Tk lm → ℂ × (Fin m → ℂ) := fun y => (z j (x0 + (y : V)), fun i => z (j.succAbove i) (x0 + (y : V)))
  let A : Tk lm →L[ℂ] ℂ × (Fin m → ℂ) := ((fderiv ℂ (z j) x0).comp ι).prod (ContinuousLinearMap.pi fun i => (fderiv ℂ (z (j.succAbove i)) x0).comp ι)
  have h0 : x0 + ((0 : Tk lm) : V) = x0 := by simp
  have hd : ∀ i, HasStrictFDerivAt (fun y : Tk lm => z i (x0 + (y : V))) ((fderiv ℂ (z i) x0).comp ι) 0 := fun i => by
    have h1 : HasStrictFDerivAt (z i) (fderiv ℂ (z i) x0) (x0 + ((0 : Tk lm) : V)) := by rw [h0]; exact (hz i).1.hasStrictFDerivAt
    exact h1.comp (0 : Tk lm) (ι.hasStrictFDerivAt.const_add x0)
  have hA : HasStrictFDerivAt Z A 0 := (hd j).prodMk (hasStrictFDerivAt_pi.2 fun i => hd (j.succAbove i))
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : ∀ i, fderiv ℂ (z i) x0 (v : V) = 0 := fun i => by
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i', rfl⟩
      · exact congrArg Prod.fst hv
      · exact congrFun (congrArg Prod.snd hv) i'
    by_contra hv0
    have hv1 : (v : V) ≠ 0 := fun h => hv0 (Subtype.ext h)
    have hv2 : lm (v : V) = 0 := v.2
    let P : Submodule ℂ V := Submodule.span ℂ (Set.range ![x0, (v : V)])
    have hP : LinearIndependent ℂ ![x0, (v : V)] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h2 := congrArg lm hab
      rw [map_add, _root_.map_smul, _root_.map_smul, hx, hv2, map_zero, smul_zero, add_zero, smul_eq_mul, mul_one] at h2
      subst h2
      rw [zero_smul, zero_add] at hab
      exact ⟨rfl, (smul_eq_zero.1 hab).resolve_right hv1⟩
    have hP2 : Module.finrank ℂ P = 2 := by rw [finrank_span_eq_card hP]; simp
    have hc : LinearIndependent ℂ fun i => (ContinuousLinearMap.coeLM ℂ (fderiv ℂ (z i) x0) : V →ₗ[ℂ] ℂ) :=
      hli.map' (ContinuousLinearMap.coeLM ℂ) (LinearMap.ker_eq_bot.2 ContinuousLinearMap.coe_injective)
    have hmem : ∀ i, (ContinuousLinearMap.coeLM ℂ (fderiv ℂ (z i) x0) : V →ₗ[ℂ] ℂ) ∈ P.dualAnnihilator := fun i => by
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      refine Submodule.span_induction (p := fun w _ => (fderiv ℂ (z i) x0) w = 0) ?_ (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero]) (fun a b _ hb => by rw [_root_.map_smul, hb, smul_zero]) hw
      rintro _ ⟨l, rfl⟩
      fin_cases l
      · exact (hz i).2.2
      · exact h1 i
    have h3 : LinearIndependent ℂ fun i => (⟨_, hmem i⟩ : P.dualAnnihilator) := LinearIndependent.of_comp P.dualAnnihilator.subtype hc
    have h4 := h3.fintype_card_le_finrank
    have h5 := Subspace.finrank_add_finrank_dualAnnihilator_eq P
    rw [Fintype.card_fin] at h4
    omega
  have hker : Module.finrank ℂ (Tk lm) = m + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (lm : V →ₗ[ℂ] ℂ)
    have h2 : LinearMap.range (lm : V →ₗ[ℂ] ℂ) = ⊤ := LinearMap.range_eq_top.2 fun c => ⟨c • x0, by change lm (c • x0) = c; rw [_root_.map_smul, hx, smul_eq_mul, mul_one]⟩
    rw [h2, finrank_top, Module.finrank_self] at h1
    change Module.finrank ℂ (LinearMap.ker (lm : V →ₗ[ℂ] ℂ)) = m + 1
    omega
  let e0 : Tk lm ≃ₗ[ℂ] ℂ × (Fin m → ℂ) := LinearMap.linearEquivOfInjective (A : Tk lm →ₗ[ℂ] ℂ × (Fin m → ℂ)) hinj (by rw [hker]; simp [add_comm])
  let e : Tk lm ≃L[ℂ] ℂ × (Fin m → ℂ) := e0.toContinuousLinearEquiv
  have hA' : HasStrictFDerivAt Z (e : Tk lm →L[ℂ] ℂ × (Fin m → ℂ)) 0 := by
    have : (e : Tk lm →L[ℂ] ℂ × (Fin m → ℂ)) = A := ContinuousLinearMap.ext fun v => rfl
    rw [this]; exact hA
  let φ := hA'.toOpenPartialHomeomorph Z
  have hφ : ∀ y, φ y = Z y := fun y => rfl
  have h6 : ∀ᶠ y : Tk lm in 𝓝 0, F (x0 + (y : V)) = z j (x0 + (y : V)) ^ 4 + ∑ i ∈ Finset.univ.erase j, z i (x0 + (y : V)) ^ 2 := by
    have h7 : Tendsto (fun y : Tk lm => x0 + (y : V)) (𝓝 0) (𝓝 x0) := by
      have : Continuous fun y : Tk lm => x0 + (y : V) := continuous_const.add continuous_subtype_val
      have h8 := this.tendsto 0
      rwa [h0] at h8
    exact h7.eventually hF
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1 h6
  refine ⟨φ.restrOpen U hUo, ⟨hA'.mem_toOpenPartialHomeomorph_source, hU0⟩, ?_, fun y hy => ?_⟩
  · change Z 0 = 0
    refine Prod.ext ?_ (funext fun i => ?_)
    · change z j (x0 + ((0 : Tk lm) : V)) = 0; rw [h0]; exact (hz j).2.1
    · change z (j.succAbove i) (x0 + ((0 : Tk lm) : V)) = 0; rw [h0]; exact (hz _).2.1
  · rw [hU y hy.2]
    change _ = z j (x0 + (y : V)) ^ 4 + ∑ i, z (j.succAbove i) (x0 + (y : V)) ^ 2
    congr 1
    have h9 := Fin.sum_univ_succAbove (fun i => z i (x0 + (y : V)) ^ 2) j
    have h10 := Finset.add_sum_erase Finset.univ (fun i => z i (x0 + (y : V)) ^ 2) (Finset.mem_univ j)
    exact add_left_cancel (h10.trans h9)

end chart

section good

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem pol_add {D : ℕ} {f g : V → ℂ} (hf : PolF D f) (hg : PolF D g) (c : ℂ) : PolF D fun x => f x + c * g x := by
  obtain ⟨p, hp, h⟩ := hf
  obtain ⟨q, hq, h'⟩ := hg
  exact ⟨p + MvPolynomial.C c * q, hp.add (by simpa using (MvPolynomial.isHomogeneous_C _ c).mul hq), fun x => by change f x + c * g x = _; rw [h, h']; simp⟩

/-- in a pencil with one nondegenerate member all but finitely many members are nondegenerate -/
theorem good_fin {t : ℕ} {f g : V → ℂ} (hf : PolF (t + 1) f) (hg : PolF (t + 1) g) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) :
    {c : ℂ | ¬ ∀ x, x ≠ 0 → fderiv ℂ (fun x => f x + c * g x) x ≠ 0}.Finite := by
  obtain ⟨p, hp, h⟩ := hf
  obtain ⟨q, hq, h'⟩ := hg
  refine (bad_fin hp hq ((nd_iff h).1 nd)).subset fun c hc h0 => hc ((nd_iff (p := p + MvPolynomial.C c * q) fun x => ?_).2 h0)
  rw [h, h']; simp

theorem nd_mul {D : ℕ} {f : V → ℂ} (hf : PolF D f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) {c : ℂ} (hc : c ≠ 0) : ∀ x, x ≠ 0 → fderiv ℂ (fun x => c * f x) x ≠ 0 := fun x hx h => by
  rw [fderiv_const_mul (hf.isF.cd.differentiable one_ne_zero x)] at h
  exact nd x hx ((smul_eq_zero.1 h).resolve_left hc)

end good

section stage

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {G : Type} [Group G] [Finite G] [DistribMulAction G E] [UA G E]

theorem local_classes (H : Subgroup G) {f : E → ℂ} [Iv G f] {t : ℕ} (hf : PolF (t + 1) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    (faith : ∀ g : Nq H, (∀ p : EH E H, g • p = p) → g = 1)
    {F : EH E H → ℂ} (iF : ∀ (g : Nq H) p, F (g • p) = F p) (hF : PolF (t + 1) F) {x0 : EH E H}
    (free : ∀ (g : Nq H) (c : ℂ), g • x0 = c • x0 → ∃ c' : ℂ, ∀ p : EH E H, g • p = c' • p)
    (hA3 : ∃ (k : ℕ) (z : Fin k → EH E H → ℂ) (j : Fin k), 2 ≤ k ∧ k + 1 = Module.finrank ℂ (EH E H) ∧ (∀ i, AnalyticAt ℂ (z i) x0 ∧ z i x0 = 0 ∧ fderiv ℂ (z i) x0 x0 = 0) ∧
      LinearIndependent ℂ (fun i => fderiv ℂ (z i) x0) ∧ ∀ᶠ y in 𝓝 x0, F y = z j y ^ 4 + ∑ i ∈ Finset.univ.erase j, z i y ^ 2)
    {p : EH E H → ℂ} (ip : ∀ (g : Nq H) y, p (g • y) = p y) (hp : PolF (t + 1) p) (hp0 : p x0 ≠ 0) :
    ∃ (C : Subgroup (Nq H)) (w : Fin 2 → KTw (1 : Nq H →* ℤˣ) (Module.finrank ℂ (EH E H) - 1) (Fx H (Lv f)))
      (T : Fin 2 → (KTw (1 : Nq H →* ℤˣ) (Module.finrank ℂ (EH E H) - 1) (Fx H (Lv f)) →+ ℤ)),
      (∀ ν ∉ C, ∀ i j, T i ((MonoidAlgebra.single ν 1 : ℤ[Nq H]) • w j) = 0) ∧
      (∃ r ∈ C, (T 0 ((MonoidAlgebra.single r 1 : ℤ[Nq H]) • w 0) = 1 ∨ T 0 ((MonoidAlgebra.single r 1 : ℤ[Nq H]) • w 0) = -1) ∧
        ∀ r' ∈ C, r' ≠ r → T 0 ((MonoidAlgebra.single r' 1 : ℤ[Nq H]) • w 0) = 0) ∧
      (∃ r ∈ C, (T 1 ((MonoidAlgebra.single r 1 : ℤ[Nq H]) • w 1) = 1 ∨ T 1 ((MonoidAlgebra.single r 1 : ℤ[Nq H]) • w 1) = -1) ∧
        ∀ r' ∈ C, r' ≠ r → T 1 ((MonoidAlgebra.single r' 1 : ℤ[Nq H]) • w 1) = 0) ∧
      ∀ r ∈ C, T 1 ((MonoidAlgebra.single r 1 : ℤ[Nq H]) • w 0) = 0 := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (Nq H)
  obtain ⟨k, z, j, hk2, hk, hz, hli, hFz⟩ := hA3
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨g, ig, hg, ng, hg0⟩ : ∃ g : EH E H → ℂ, (∀ (a : Nq H) y, g (a • y) = g y) ∧ PolF (t + 1) g ∧ (∀ x, x ≠ 0 → fderiv ℂ g x ≠ 0) ∧ g x0 ≠ 0 := by
    have r1 := rs_pol H hf
    have r2 := rs_nd H hf.isF nd
    have h1 := (good_fin r1 hp r2).union (Set.finite_singleton (-(rs H f x0) / p x0))
    obtain ⟨c, hc⟩ := h1.exists_notMem
    rw [mem_union, not_or] at hc
    refine ⟨fun y => rs H f y + c * p y, fun a y => by change rs H f (a • y) + c * p (a • y) = _; rw [iv_eq (rs H f) a y, ip], pol_add r1 hp c, not_not.1 hc.1, fun h => hc.2 ?_⟩
    rw [mem_singleton_iff, eq_div_iff hp0]; linear_combination h
  have hx0 : x0 ≠ 0 := fun h => hg0 (by rw [h, ← zero_smul ℂ (0 : EH E H), hg.isF.hom]; simp)
  obtain ⟨lm, hx⟩ : ∃ lm : EH E H →L[ℂ] ℂ, lm x0 = 1 := by
    have h1 : (inner ℂ x0 x0 : ℂ) ≠ 0 := inner_self_ne_zero.2 hx0
    exact ⟨(inner ℂ x0 x0 : ℂ)⁻¹ • innerSL ℂ x0, inv_mul_cancel₀ h1⟩
  obtain ⟨φ, f0, f00, hφ⟩ := chart z j hk hz hli hFz hx
  let C : Subgroup (Nq H) :=
    { carrier := {a | ∃ c : ℂ, ∀ q : EH E H, a • q = c • q}
      one_mem' := ⟨1, fun q => by rw [one_smul, one_smul]⟩
      mul_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨c * d, fun q => by rw [mul_smul, hd, hc, smul_smul]⟩
      inv_mem' := by
        rintro a ⟨c, hc⟩
        have hc0 : c ≠ 0 := by
          rintro rfl
          have := hc x0
          rw [zero_smul] at this
          exact hx0 ((smul_eq_zero_iff_eq a).1 this)
        exact ⟨c⁻¹, fun q => by rw [inv_smul_eq_iff, hc, smul_inv_smul₀ hc0]⟩ }
  obtain ⟨ε, hε, main⟩ := glob (D := t + 1) (m := m) (Nat.succ_ne_zero t) (by simp [add_comm]) hx (F := F) (f := g) hg.isF.cd.continuous hF.isF.hom hg.isF.hom hg0 φ f0 f00 hφ
    ig C (fun r hr => by
      obtain ⟨c, hc⟩ := hr
      exact ⟨c, hc, fun h => faith r fun q => by rw [hc, h, one_smul]⟩) fun ν hν c h => hν (free ν c h)
  obtain ⟨s, hs, hs2⟩ : ∃ s ∈ Ioo (0 : ℝ) ε, (-(s : ℂ) ^ 4 / g x0)⁻¹ ∉ {c : ℂ | ¬ ∀ x, x ≠ 0 → fderiv ℂ (fun x => g x + c * F x) x ≠ 0} := by
    have h1 : InjOn (fun s : ℝ => (-(s : ℂ) ^ 4 / g x0)⁻¹) (Ioo 0 ε) := fun a ha b hb hab => by
      have h2 : -(a : ℂ) ^ 4 / g x0 = -(b : ℂ) ^ 4 / g x0 := inv_injective hab
      rw [div_left_inj' hg0, neg_inj] at h2
      have h3 : a ^ 4 = b ^ 4 := by exact_mod_cast h2
      exact (pow_left_inj₀ ha.1.le hb.1.le (by norm_num)).1 h3
    by_contra h2
    have h3 : ∀ s ∈ Ioo (0 : ℝ) ε, (-(s : ℂ) ^ 4 / g x0)⁻¹ ∈ {c : ℂ | ¬ ∀ x, x ≠ 0 → fderiv ℂ (fun x => g x + c * F x) x ≠ 0} := fun s hs => by_contra fun h => h2 ⟨s, hs, h⟩
    exact (Ioo_infinite hε) (Set.Finite.of_finite_image ((good_fin hg hF ng).subset (image_subset_iff.2 h3)) h1)
  set u := -(s : ℂ) ^ 4 / g x0 with hu
  have hu0 : u ≠ 0 := div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hs.1.ne'))) hg0
  let Φ : EH E H → ℂ := fun q => F q + u * g q
  haveI iΦ : Iv (Nq H) Φ := ⟨fun a q => by change F (a • q) + u * g (a • q) = _; rw [iF, ig]⟩
  have hΦ : PolF (t + 1) Φ := pol_add hF hg u
  have nΦ : ∀ x, x ≠ 0 → fderiv ℂ Φ x ≠ 0 := by
    have h1 := nd_mul (pol_add hg hF u⁻¹) (not_not.1 hs2) hu0
    have h2 : Φ = fun x => u * (g x + u⁻¹ * F x) := funext fun x => by change F x + u * g x = _; field_simp; ring
    rw [h2]; exact h1
  let ac : Nq H → C(Lv Φ, Lv Φ) := fun a => ⟨fun q => a • q, continuous_const_smul a⟩
  obtain ⟨w, T, t1, t2, t3⟩ := main s hs.1 hs.2 Φ (fun _ => rfl) ac fun _ _ => rfl
  have hn : Module.finrank ℂ (EH E H) - 1 = m + 1 := by omega
  rw [hn]
  obtain ⟨L⟩ : Nonempty (KTw (1 : Nq H →* ℤˣ) (m + 1) (Fx H (Lv f)) ≃ₗ[ℤ[Nq H]] KTw (1 : Nq H →* ℤˣ) (m + 1) (Lv Φ)) := by
    obtain ⟨a, b, ha, -, ⟨h3, -⟩, ⟨h4, -⟩⟩ := fx_lv H hf nd Φ hΦ nΦ
    exact ktw_he 1 (m + 1) ⟨a, b, ⟨h3⟩, ⟨h4⟩⟩ ha
  have sm : ∀ (a : Nq H) (y : KTw (1 : Nq H →* ℤˣ) (m + 1) (Lv Φ)), L ((MonoidAlgebra.single a 1 : ℤ[Nq H]) • L.symm y) = hh (m + 1) (ac a) y := fun a y => by
    rw [L.map_smul, L.apply_symm_apply]
    have h1 : ((MonoidAlgebra.single a 1 : ℤ[Nq H]) • y : KTw (1 : Nq H →* ℤˣ) (m + 1) (Lv Φ)) = (((((1 : Nq H →* ℤˣ) a : ℤˣ) : ℤ)) • hh (m + 1) (ac a) y : Hh (m + 1) (Lv Φ)) :=
      (repMod_single (hrepT 1 (m + 1) (Lv Φ)) a 1 y).trans (one_smul ℤ _)
    exact h1.trans (one_smul ℤ _)
  refine ⟨C, fun i => L.symm (w i), fun i => (T i).comp L.toLinearMap.toAddMonoidHom, fun ν hν i j => ?_, ⟨1, C.one_mem, ?_, fun r hr hr1 => ?_⟩, ⟨1, C.one_mem, ?_, fun r hr hr1 => ?_⟩, fun r hr => ?_⟩
  · exact (congrArg (T i) (sm ν (w j))).trans (t1 ν hν i j)
  · have h1 : T 0 (L ((MonoidAlgebra.single 1 1 : ℤ[Nq H]) • L.symm (w 0))) = T 0 (hh (m + 1) (ac 1) (w 0)) := congrArg (T 0) (sm 1 (w 0))
    exact h1.symm ▸ (t2 0).1
  · exact (congrArg (T 0) (sm r (w 0))).trans ((t2 0).2 r hr hr1)
  · have h1 : T 1 (L ((MonoidAlgebra.single 1 1 : ℤ[Nq H]) • L.symm (w 1))) = T 1 (hh (m + 1) (ac 1) (w 1)) := congrArg (T 1) (sm 1 (w 1))
    exact h1.symm ▸ (t2 1).1
  · exact (congrArg (T 1) (sm r (w 1))).trans ((t2 1).2 r hr hr1)
  · exact (congrArg (T 1) (sm r (w 0))).trans (t3 r hr)

/-- an element that fixes the fixed space of `H` is in `H`, if each larger subgroup has a smaller fixed space -/
theorem fix_mem (H : Subgroup G) (hcl : ∀ J, H < J → Module.finrank ℂ (EH E J) < Module.finrank ℂ (EH E H)) (a : G) (ha : ∀ x ∈ EH E H, a • x = x) : a ∈ H := by
  by_contra h2
  have h3 : H < H ⊔ Subgroup.zpowers a := lt_of_le_of_ne le_sup_left fun h => h2 (by rw [h]; exact (le_sup_right : Subgroup.zpowers a ≤ _) (Subgroup.mem_zpowers a))
  have h4 : EH E H ≤ EH E (H ⊔ Subgroup.zpowers a) := fun x hx => by
    have h5 : H ⊔ Subgroup.zpowers a ≤ MulAction.stabilizer G x := sup_le (fun b hb => hx b hb) (by rw [Subgroup.zpowers_le]; exact ha x hx)
    exact fun b hb => h5 hb
  exact absurd (Submodule.finrank_mono h4) (not_le.2 (hcl _ h3))

/-- then `N(H)/H` acts faithfully on the fixed space -/
theorem faithful (H : Subgroup G) (hcl : ∀ J, H < J → Module.finrank ℂ (EH E J) < Module.finrank ℂ (EH E H)) (g : Nq H) (hg : ∀ p : EH E H, g • p = p) : g = 1 := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective g
  exact (QuotientGroup.eq_one_iff n).2 (Subgroup.mem_subgroupOf.2 (fix_mem H hcl n.1 fun x hx => congrArg Subtype.val (hg ⟨x, hx⟩)))

end stage

section paper

open PLZ4 F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor Fr1G3 PLUNI

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

variable (A : GD χ m →* Equiv.Perm (Vx cs χ m)) [GInv (GD χ m) (KA A)] {L : ROTHOM.VC B ≃ₗ[ℂ] E}

/-- **Lemma 2 of line-3.** Let `H ≤ G = W × μ_D` be closed, `f` a good form, `F` a `Γ`-invariant form of degree `D = mh + 2` on `E_H` with an `A_3` point on a free line `ℂx0`, and `p` an invariant form of degree `D` with `p(x0) ≠ 0`. Then
`H_{s-1}(Y_E; ℤ)` has a direct summand isomorphic to `(ℤΓ)²`.
HAND PROOF. `Γ` acts faithfully on `E_H`: an element of `N(H)` that fixes `E_H` is in `H`, because each larger subgroup has a smaller fixed space. So `local_classes` applies, and `PLUNI.twoFree_of_local` gives the summand. QED
FIDELITY. `Cl H` is "closed", `KY f H` is `H_{s-1}(Y_E; ℤ)`, `TwoFree` is the summand as in `UCancel`. The one difference to Lemma 2 is the hypothesis on `p`. Here `h = χ.order`. -/
theorem summand_of_a3 (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    (H : Subgroup (GD χ m)) (hH : Cl H) {F : EH E H → ℂ} (iF : ∀ (g : Nq H) p, F (g • p) = F p) (hF : PolF (m * χ.order + 2) F) {x0 : EH E H}
    (free : ∀ (g : Nq H) (c : ℂ), g • x0 = c • x0 → ∃ c' : ℂ, ∀ p : EH E H, g • p = c' • p)
    (hA3 : ∃ (k : ℕ) (z : Fin k → EH E H → ℂ) (j : Fin k), 2 ≤ k ∧ k + 1 = Module.finrank ℂ (EH E H) ∧ (∀ i, AnalyticAt ℂ (z i) x0 ∧ z i x0 = 0 ∧ fderiv ℂ (z i) x0 x0 = 0) ∧
      LinearIndependent ℂ (fun i => fderiv ℂ (z i) x0) ∧ ∀ᶠ y in 𝓝 x0, F y = z j y ^ 4 + ∑ i ∈ Finset.univ.erase j, z i y ^ 2)
    {p : EH E H → ℂ} (ip : ∀ (g : Nq H) y, p (g • y) = p y) (hp : PolF (m * χ.order + 2) p) (hp0 : p x0 ≠ 0) : TwoFree ℤ[Nq H] (KY f H) := by
  classical
  have := Fintype.ofFinite (GD χ m)
  have e : ∀ H : Subgroup (GD χ m), dm E H = ds H := dm_eq hL
  have h1 := local_classes (G := GD χ m) H (t := m * χ.order + 1) hf nd (faithful H fun J hJ => by have := hH J hJ; rw [← e, ← e] at this; exact this) iF hF free hA3 ip hp hp0
  have h2 : Module.finrank ℂ (EH E H) = ds H := e H
  rw [h2] at h1
  obtain ⟨C, w, T, t1, t2, t3, t4⟩ := h1
  exact twoFree_of_local C w T t1 t2 t3 t4

end paper

end PLTOP
