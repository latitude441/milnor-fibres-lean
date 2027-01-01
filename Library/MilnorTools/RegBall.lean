/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.InAApply
public import Library.MilnorTools.PcMClosed

@[expose] public section

/-!
# One constant on the regular part of a ball

Setting. `u` is a point near `0` in the space of a product of smaller reflection groups, `k` is a function on the regular points that is given by the flat coordinate at a vertex, and `T` is a comparison function. `QQ u K` says that, for a facet at `u`, the function `k` plus `i` times a coordinate of the fan is `T` with the constant `K` near `u`.

HAND PROOF.
1. (`qq_uniq`, `cov`, `qq_ex`) Each point has a facet. If two facets and two constants are possible at one regular point, both formulas hold on an open set, and the comparison gives the same constant. So there is exactly one `K` at each regular point of the ball.
2. (`qq_loc`) There are finitely many facets, and a facet at a near point is a facet at the point. So `K` is locally constant.
3. (`reg_ball`, `qq_all`) The regular part of the ball is the ball without finitely many complex hyperplanes. So it is connected, and `K` is one number on the ball.
4. (`unitProof_SC`) Along the scaling `u_s` of a point towards `0`, the function satisfies a linear differential equation with the error term `c (D(u_s) - D(0))`. `D` is Lipschitz at `0`, and `u_s` is exponentially small. The estimate for this equation bounds the distance of `k(u) - c D(0)` from its scaled value by a constant times a power of the scale.
5. (`unitProof_EXT`) By this estimate `k` extends to the mirrors in the ball. This last step is the theorem `unitProof_EXT_of_SC` of another file.

FIDELITY. This is a support file. It states no printed result.
-/


set_option maxHeartbeats 4000000

open Topology Filter Set

namespace SCAL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (RR mem_RR)

open FUSSLINK (pcs pchi Comps em)

open FUSSPL (Fw)

open VIII11M FLATCHARTS

open HREALM (IsRealFormm)

open TAU VTX LINKM TAUG

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

local notation "ka" => EXTENDM.ka

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρρ" => F16.CoxeterSystem.geometricRepresentation

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ODDPLAN.IsSt cs χ st)

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

variable (hP : Comps M {i} P) (hs : ∀ c, ODDPLAN.IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c))

variable (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

/-- `K` is the number of a facet germ at `u` -/
def QQ (R : Reg cs → Set ((B → ℂ) → ℂ)) (p : ∀ c, (B → ℂ) → P c → ℂ) (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (ξ : US P → B → ℂ) (k : US P → ℂ) (T : (B → ℂ) → ℂ) (u : US P) (K : ℂ) : Prop :=
  ∃ A ∈ (MP hM χ hm2 hst).F, vt χ st m i 1 ∈ A ∧ AtL χ hm2 hP hs κ τ A (fp cs Φ u) ∧ ∃ x : Reg cs, vc cs x.1 = ξ u ∧ ∃ g ∈ R x, Gm hM χ hm2 hst hP hs κ τ Φ ξ k u A g ∧ Eqq p ξ T g K u

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ} {k : US P → ℂ} {T : (B → ℂ) → ℂ} {D : US P → ℂ} {O : Set (B → ℂ)} {ρ : ℝ}

theorem ph_tt (hS : Small cs χ m st s' R' Φ) {u : US P} (hur : URg cs u) {A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} (hA : AtL χ hm2 hP hs κ τ A (fp cs Φ u)) (s : ℝ) :
    AtL χ hm2 hP hs κ τ A (fp cs Φ (pw χ m P u s)) ∧ TAUG.ph hM χ hm2 hst hP hs κ τ Φ k A u s = k (pw χ m P u s) + Complex.I * ((Real.exp s * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u) : ℝ) : ℂ) := by
  have h := sclA hM χ hm2 hst hP hs κ τ A _ (Real.exp_pos s) hA
  rw [← pwF hP hm2 hs hS hur s] at h
  exact ⟨h.1, by unfold TAUG.ph; rw [h.2]⟩

/-- **ONE NUMBER AT ONE POINT** -/
theorem qq_uniq (X : PD hM χ hm2 hst hP hs κ τ R p Φ ξ k T D O ρ) (hS : Small cs χ m st s' R' Φ) {u : US P} (hu : u ∈ Metric.ball (0 : US P) ρ) (hur : URg cs u) {K K' : ℂ}
    (h : QQ hM χ hm2 hst hP hs κ τ R p Φ ξ k T u K) (h' : QQ hM χ hm2 hst hP hs κ τ R p Φ ξ k T u K') : K = K' := by
  obtain ⟨A, -, -, a1, x, a2, g, a3, a4, a5⟩ := h
  obtain ⟨A', -, -, b1, x', b2, g', b3, b4, b5⟩ := h'
  have hκ : ((ka χ m : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (EXTENDM.ka_pos χ m).ne')
  have d1 := (X.de u hur A a1 0 (by rw [pw0]; exact hu) x (by rw [pw0]; exact a2) g a3 (by rw [pw0]; exact a4) K (by rw [pw0]; exact a5)).self_of_nhds
  have d2 := (X.de u hur A' b1 0 (by rw [pw0]; exact hu) x' (by rw [pw0]; exact b2) g' b3 (by rw [pw0]; exact b4) K' (by rw [pw0]; exact b5)).self_of_nhds
  set c : ℝ := tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u) - tt hM χ hm2 hst hP hs κ τ A' (fp cs Φ u) with hc
  have e1 : ∀ s, TAUG.ph hM χ hm2 hst hP hs κ τ Φ k A u s - TAUG.ph hM χ hm2 hst hP hs κ τ Φ k A' u s = Complex.I * ((Real.exp s * c : ℝ) : ℂ) := fun s => by
    rw [(ph_tt hM χ hm2 hst hP hs κ τ hS hur a1 s).2, (ph_tt hM χ hm2 hst hP hs κ τ hS hur b1 s).2, hc]; push_cast; ring
  have d3 := d1.sub d2
  have d4 : HasDerivAt (fun s : ℝ => Complex.I * ((Real.exp s * c : ℝ) : ℂ)) (Complex.I * ((Real.exp 0 * c : ℝ) : ℂ)) 0 := (((Real.hasDerivAt_exp 0).mul_const c).ofReal_comp).const_mul _
  have d5 := d3.unique (d4.congr_of_eventuallyEq (Eventually.of_forall e1))
  have e0 := e1 0
  rw [pw0] at d5
  have h1 : (K' - K) * (((ka χ m : ℝ) : ℂ)⁻¹ * D u) = 0 := by linear_combination d5 - e0
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact (sub_eq_zero.1 h2).symm
  · exact absurd h2 (mul_ne_zero hκ (X.dn u hu))

/-- each point has a facet of the star -/
theorem cov (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) (u : US P) : ∃ A ∈ (MP hM χ hm2 hst).F, vt χ st m i 1 ∈ A ∧ AtL χ hm2 hP hs κ τ A (fp cs Φ u) := by
  obtain ⟨A, hA⟩ := PcM_cov hM χ hm2 hst κ τ hP hs hF hW (PhiM cs Φ u)
  exact ⟨A.1, A.2.1, A.2.2, by rw [← eE_Phi]; exact hA⟩

theorem qq_ex (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) (X : PD hM χ hm2 hst hP hs κ τ R p Φ ξ k T D O ρ) {u : US P} (hu : u ∈ Metric.ball (0 : US P) ρ) (hur : URg cs u) :
    ∃ K, QQ hM χ hm2 hst hP hs κ τ R p Φ ξ k T u K := by
  obtain ⟨A, a1, a2, a3⟩ := cov hM χ hm2 hst hP hs κ τ (Φ := Φ) hF hW u
  obtain ⟨x, b1, b2⟩ := X.ev u hu hur
  obtain ⟨g, b3, b4⟩ := b2 A a1 a2 a3
  obtain ⟨K, c1, -⟩ := X.ks u hu x b1 g b3
  exact ⟨K, A, a1, a2, a3, x, b1, g, b3, b4, c1⟩

/-- **THE NUMBER IS LOCALLY CONSTANT** -/
theorem qq_loc (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) (X : PD hM χ hm2 hst hP hs κ τ R p Φ ξ k T D O ρ) (hS : Small cs χ m st s' R' Φ) {u₀ : US P} (hu : u₀ ∈ Metric.ball (0 : US P) ρ) (hur : URg cs u₀) {K₀ : ℂ}
    (h : QQ hM χ hm2 hst hP hs κ τ R p Φ ξ k T u₀ K₀) : ∀ᶠ u in 𝓝 u₀, URg cs u → QQ hM χ hm2 hst hP hs κ τ R p Φ ξ k T u K₀ := by
  haveI fin : Finite (KM hM χ hm2 hst i) := Set.Finite.to_subtype (s := {A | A ∈ (MP hM χ hm2 hst).F ∧ vt χ st m i 1 ∈ A}) ((Finset.finite_toSet (MP hM χ hm2 hst).F).subset fun A h => h.1)
  have h1 : ∀ᶠ u in 𝓝 u₀, ∀ A : KM hM χ hm2 hst i, AtL χ hm2 hP hs κ τ A.1 (fp cs Φ u) → AtL χ hm2 hP hs κ τ A.1 (fp cs Φ u₀) := eventually_all.2 fun A => by
    by_cases h2 : AtL χ hm2 hP hs κ τ A.1 (fp cs Φ u₀)
    · exact Eventually.of_forall fun _ _ => h2
    · have h3 : PhiM cs Φ u₀ ∈ (PcM χ hm2 κ τ hP hs A.1)ᶜ := fun h4 => h2 (by rw [← eE_Phi]; exact h4)
      filter_upwards [(PhiM cs Φ).continuous.continuousAt.eventually ((PcM_closed χ hm2 κ τ hP hs A.1).isOpen_compl.mem_nhds h3)] with u h4 h5
      exact absurd (show PhiM cs Φ u ∈ PcM χ hm2 κ τ hP hs A.1 by show AtL χ hm2 hP hs κ τ A.1 (eE P (PhiM cs Φ u)); rw [eE_Phi]; exact h5) h4
  obtain ⟨x, b1, b2⟩ := X.ev u₀ hu hur
  have h2 : ∀ᶠ u in 𝓝 u₀, ∀ A : KM hM χ hm2 hst i, AtL χ hm2 hP hs κ τ A.1 (fp cs Φ u₀) → ∃ g, (∀ x' : Reg cs, vc cs x'.1 = ξ u → g ∈ R x') ∧ Gm hM χ hm2 hst hP hs κ τ Φ ξ k u A.1 g ∧ Eqq p ξ T g K₀ u := eventually_all.2 fun A => by
    by_cases h2 : AtL χ hm2 hP hs κ τ A.1 (fp cs Φ u₀)
    · obtain ⟨g, b3, b4⟩ := b2 A.1 A.2.1 A.2.2 h2
      obtain ⟨K, c1, -⟩ := X.ks u₀ hu x b1 g b3
      have hK : K = K₀ := qq_uniq hM χ hm2 hst hP hs κ τ X hS hu hur ⟨A.1, A.2.1, A.2.2, h2, x, b1, g, b3, b4, c1⟩ h
      rw [hK] at c1
      filter_upwards [X.op u₀ hu x b1 g b3, b4.eventually_nhds, (X.xc u₀ hu).eventually c1.eventually_nhds] with u d1 d2 d3 _
      exact ⟨g, d1, d2, d3⟩
    · exact Eventually.of_forall fun _ h3 => absurd h3 h2
  filter_upwards [h1, h2, Metric.isOpen_ball.mem_nhds hu] with u a1 a2 a3 a4
  obtain ⟨A, e1, e2, e3⟩ := cov hM χ hm2 hst hP hs κ τ (Φ := Φ) hF hW u
  obtain ⟨x', f1, -⟩ := X.ev u a3 a4
  obtain ⟨g, g1, g2, g3⟩ := a2 ⟨A, e1, e2⟩ (a1 ⟨A, e1, e2⟩ e3)
  exact ⟨A, e1, e2, e3, x', f1, g, g1 x' f1, g2, g3⟩

/-- the regular part of the ball is connected -/
theorem reg_ball (ρ : ℝ) : IsPreconnected (Metric.ball (0 : US P) ρ ∩ {u | URg cs u}) := by
  let J := Σ c, {b // b ∈ RR (pcs cs (P c))}
  let α : J → US P →L[ℂ] ℂ := fun j => (LinearMap.toContinuousLinearMap (pr (F13.restrictMatrix M (P j.1)) j.2.1 : (P j.1 → ℂ) →ₗ[ℂ] ℂ)).comp (ContinuousLinearMap.proj j.1)
  have h := conn α (U := Metric.ball (0 : US P) ρ) Metric.isOpen_ball (convex_ball _ _)
  have e : {u : US P | URg cs u} = {x | ∀ j, α j x ≠ 0} := Set.ext fun u => ⟨fun h j => h j.1 j.2.1 j.2.2, fun h c b hb => h ⟨c, b, hb⟩⟩
  rw [e]; exact h

/-- **ONE NUMBER ON THE BALL** -/
theorem qq_all (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) (X : PD hM χ hm2 hst hP hs κ τ R p Φ ξ k T D O ρ) (hS : Small cs χ m st s' R' Φ) :
    ∃ K, ∀ u ∈ Metric.ball (0 : US P) ρ, URg cs u → QQ hM χ hm2 hst hP hs κ τ R p Φ ξ k T u K := by
  by_cases h : ∃ u₁ ∈ Metric.ball (0 : US P) ρ, URg cs u₁
  · obtain ⟨u₁, h1, h2⟩ := h
    obtain ⟨K, hK⟩ := qq_ex hM χ hm2 hst hP hs κ τ hF hW X h1 h2
    refine ⟨K, fun u h3 h4 => ?_⟩
    refine (reg_ball (cs := cs) (P := P) ρ).induction₂' (fun x y => ∀ K, QQ hM χ hm2 hst hP hs κ τ R p Φ ξ k T x K → QQ hM χ hm2 hst hP hs κ τ R p Φ ξ k T y K) (fun x hx => ?_) (fun a b c _ _ _ h1 h2 K h3 => h2 K (h1 K h3)) ⟨h1, h2⟩ ⟨h3, h4⟩ K hK
    obtain ⟨K₀, hK₀⟩ := qq_ex hM χ hm2 hst hP hs κ τ hF hW X hx.1 hx.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (qq_loc hM χ hm2 hst hP hs κ τ hF hW X hS hx.1 hx.2 hK₀), self_mem_nhdsWithin] with y a1 a2
    refine ⟨fun K' h5 => ?_, fun K' h5 => ?_⟩
    · rw [qq_uniq hM χ hm2 hst hP hs κ τ X hS hx.1 hx.2 h5 hK₀]; exact a1 a2.2
    · rw [qq_uniq hM χ hm2 hst hP hs κ τ X hS a2.1 a2.2 h5 (a1 a2.2)]; exact hK₀
  · exact ⟨0, fun u h1 h2 => absurd ⟨u, h1, h2⟩ h⟩

end Main

theorem unitProof_SC : UNIT_SC := by
  intro B W _ _ M _ _ cs hM χ m hm2 st hst R hR i r P hP s' hs κ τ hF hW R' Φ z t p hS hL ξ hξ k hk
  obtain ⟨T, D, O, ρ, -, -, -, -, X⟩ := pd_ex hM χ hm2 hst hR hP hs κ τ hS hL hξ hk
  obtain ⟨K, hK⟩ := qq_all hM χ hm2 hst hP hs κ τ hF hW X hS
  obtain ⟨L₀, hL₀⟩ := X.dd.hasFDerivAt.isBigO_sub.bound
  obtain ⟨ρ', ρ0, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hL₀.and (Metric.ball_mem_nhds (0 : US P) X.rp))
  let L := max L₀ 0
  have L0 : 0 ≤ L := le_max_right _ _
  have hD : ∀ v ∈ Metric.ball (0 : US P) ρ', ‖D v - D 0‖ ≤ L * ‖v‖ := fun v hv => by
    have := (hb v hv).1
    rw [sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let c : ℂ := K * ((ka χ m : ℝ) : ℂ)⁻¹
  let S : ℝ := 2 + ∑ c, kc χ m P c
  have k1 : ∀ c, 1 ≤ kc χ m P c := kc_one χ m
  have hS2 : 2 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun c _ => zero_le_one.trans (k1 c))
  have hSc : ∀ c, kc χ m P c ≤ S := fun c => by
    have := Finset.single_le_sum (f := kc χ m P) (fun c _ => zero_le_one.trans (k1 c)) (Finset.mem_univ c)
    show _ ≤ 2 + ∑ c, kc χ m P c
    linarith
  have S0 : 0 < S := by linarith
  have α0 : 0 < S⁻¹ := inv_pos.2 S0
  have α1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let C₁ : ℝ := ‖c‖ * (L * ρ')
  have C0 : 0 ≤ C₁ := by positivity
  refine ⟨c * D 0, Metric.ball 0 ρ', Metric.ball_mem_nhds _ ρ0, C₁ / (1 - S⁻¹), S⁻¹, α0, fun u hu hur l l0 l1 u' hu' => ?_⟩
  have hs0 : Real.log l ≤ 0 := Real.log_nonpos l0.le l1
  have hw : ∀ s ≤ 0, ‖pw χ m P u s‖ ≤ Real.exp (S⁻¹ * s) * ‖u‖ := fun s hs' => pwN (Real.exp_pos _).le fun c => Real.exp_le_exp.2 (by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonpos_right ((inv_le_inv₀ S0 (zero_lt_one.trans_le (k1 c))).2 (hSc c)) hs')
  have hun : ‖u‖ < ρ' := mem_ball_zero_iff.1 hu
  have hwb : ∀ s ≤ 0, pw χ m P u s ∈ Metric.ball (0 : US P) ρ' := fun s hs' => mem_ball_zero_iff.2 (by
    have h1 : Real.exp (S⁻¹ * s) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos α0.le hs')
    have := hw s hs'
    nlinarith [norm_nonneg u])
  obtain ⟨A, a1, a2, a3⟩ := cov hM χ hm2 hst hP hs κ τ (Φ := Φ) hF hW u
  have key := est (φ := TAUG.ph hM χ hm2 hst hP hs κ τ Φ k A u) (D := fun s => D (pw χ m P u s)) (c := c) (d := D 0) (α := S⁻¹) (C₁ := C₁) α1 C0 (fun s hs' => by
    have wρ := (hb _ (hwb s hs')).2
    have wr := pwR (χ := χ) (m := m) hur s
    have hAw := (ph_tt (k := k) hM χ hm2 hst hP hs κ τ hS hur a3 s).1
    obtain ⟨x', b1, b2⟩ := X.ev _ wρ wr
    obtain ⟨g', b4, b5⟩ := b2 A a1 a2 hAw
    obtain ⟨K', b6, -⟩ := X.ks _ wρ x' b1 g' b4
    have hKK : K' = K := qq_uniq hM χ hm2 hst hP hs κ τ X hS wρ wr ⟨A, a1, a2, hAw, x', b1, g', b4, b5, b6⟩ (hK _ wρ wr)
    rw [hKK] at b6
    exact (X.de u hur A a3 s wρ x' b1 g' b4 b5 K b6).self_of_nhds) (fun s hs' => by
    show ‖c * (D (pw χ m P u s) - D 0)‖ ≤ ‖c‖ * (L * ρ') * _
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hD _ (hwb s hs')).trans ?_) (norm_nonneg _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hw s hs').trans ?_) L0
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hun.le (Real.exp_pos _).le) (Real.log l) hs0
  have hu2 : u' = pw χ m P u (Real.log l) := fp_inj (cs := cs) (Φ := Φ) (by rw [hu', pwF hP hm2 hs hS hur, Real.exp_log l0])
  rw [(ph_tt hM χ hm2 hst hP hs κ τ hS hur a3 _).2, (ph_tt hM χ hm2 hst hP hs κ τ hS hur a3 0).2, pw0, Real.exp_zero, Real.exp_log l0, ← hu2] at key
  rw [Real.rpow_def_of_pos l0, mul_comm (Real.log l)]
  refine le_trans (le_of_eq (congrArg _ ?_)) key
  push_cast; ring

theorem unitProof_EXT : UNIT_EXT := unitProof_EXT_of_SC unitProof_SC

end SCAL
