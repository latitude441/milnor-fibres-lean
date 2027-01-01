/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.InvOfInj
public import Library.MilnorTools.CvSmul
public import Library.MilnorTools.ShWinInj
public import Library.MilnorTools.NormalFormGoal

@[expose] public section

/-!
# The normal form of the flat map at a vertex of the chamber

HAND PROOF. `Q` is the flat map of `W` for an even `m`, `ω_i` a fundamental weight, and `P_c` the components of the diagram without the node `i`. The theorem `nfv_one` gives near a multiple of `ω_i` a chart `(λ, (u_c))` with `Q = λ ω_i + ∑ Q_c(u_c)`, where `Q_c` is the flat map of the component `P_c`.
(1) `near_root`. The general normal form gives a local chart `Θ` that commutes with the stabiliser of the point `z₀`. Let `b` be a root of a component with `(b, z₀) = 0`. The reflection in `b` commutes with `Θ`, so `(b, Θ z) = 0` where `(b, z) = 0`. The derivative of `f(z) = (b, Θ z) - λ_c (b, z)` in the direction `b` is `0` at `z₀`, so it is small near `z₀`. Integration along the segment in the direction `b`
from the mirror to `z` gives `|f(z)| ≤ (Re λ_c / 2) |(b, z)|`.
(2) `(α_k, ω_j)` is `1/2` for `k = j` and `0` in the other cases. So `V` is the direct sum of the line of `ω_i` and of the spans of the components, and the projections to these spans kill `ω_i` (`proj_om`, `split`). The stabiliser of `ω_i` fixes `ω_i` and acts on each span by its component (`par_om`, `pts_proj`).
(3) `nfv_one`: `Q(ω_i)` is a real multiple `κ ω_i` (`q_om`) whose sign `ε` depends on the colour of `i`. Scale `ω_i` by a real `s > 0` such that `Q(s ω_i) = ε ω_i`, and turn by a root of unity `φ` with `φ^D = ε`. Then the chart is the composition of the turn, of `Θ` and of the splitting in (2). The clauses follow from the normal form: the formula for `Q`; by (1), a root form of a component
vanishes at `z` exactly when it vanishes at the chart; the chart commutes with the stabiliser; and the chart is real, so by (1) with `Re λ_c > 0` it carries points of the turned chamber to points of the turned chambers of the components.

FIDELITY. This is a support file. It states no printed result of the paper.
-/


set_option maxHeartbeats 1000000

section

open Topology Filter

namespace NFORM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open POLYM (Rg)

open CLHREAL (wC wC_mul wC_one wC_inv wC_inv' wC_ptt wC_cv PR mem_PR simple_PR pr_cv pr_wC cv_add cv_smul ptt ptt_surj pr_ptt ptt_re ptt_im gf_sum rho_ex ptt_tube pr_neg cv_neg pr_sum ne_PR cv_simple)

open FUSSLINK (pcs pchi Comps em)

attribute [local instance] FUSSLINK.setFin

section E

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

variable {N : Finset B} {r : ℕ} {P : Fin r → Set B}

variable {π : ∀ j, (B → ℂ) →L[ℂ] (P j → ℂ)} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ} {Q' : ∀ j, (P j → ℂ) → P j → ℂ} {z₀ : B → ℂ} {lam : Fin r → ℂ}

/-- the reflection of a root of a component is in the group of the point -/
theorem refl_par (hP : Comps M N P) {j : Fin r} {b : B →₀ ℝ} (hb : b ∈ JJ cs (P j)) : ∃ g ∈ F13.parabolic cs {i | i ∉ N}, ∀ z, wC cs g z = z - (2 * pr M b z) • cv b := by
  obtain ⟨x, hx, rfl⟩ := mem_JJ.1 hb
  obtain ⟨w, i, hw⟩ := ((mem_PR _).1 hx).1
  have hsub : F13.parabolic cs (P j) ≤ F13.parabolic cs {i | i ∉ N} := Subgroup.closure_mono (Set.image_mono fun i hi => (hP.cover i).2 ⟨j, hi⟩)
  have hi : cs.simple i.1 ∈ F13.parabolic cs {i | i ∉ N} := Subgroup.subset_closure ⟨i.1, (hP.cover i.1).2 ⟨j, i.2⟩, rfl⟩
  have hw' : σ w.1 (simpleRoot i.1) = em (P j) x := by rw [← FUSSLINK.em_simple i, FUSSLINK.rep_em, hw]
  refine ⟨w.1 * cs.simple i.1 * w.1⁻¹, mul_mem (mul_mem (hsub w.2) hi) (inv_mem (hsub w.2)), fun z => ?_⟩
  have h : ∀ v, σ (w.1 * cs.simple i.1 * w.1⁻¹) v = v - (2 * gf (em (P j) x) v) • em (P j) x := fun v => by
    rw [F16.Glue.geometricRepresentation_conj_apply, hw']
  obtain ⟨u, v, rfl⟩ := ptt_surj z
  rw [wC_ptt, h, h, pr_ptt]
  funext k
  simp only [ptt, cv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sub_apply, Finsupp.smul_apply]
  push_cast; ring

/-- **near the point the root forms of `Θ` are those of the point, up to a factor near `lam`** -/
theorem near_root (hP : Comps M N P) {Θ : (B → ℂ) → B → ℂ} (h : IsNF cs Q N P π Q' z₀ Θ lam) {j : Fin r} (hl : 0 < (lam j).re) {b : B →₀ ℝ} (hb : b ∈ JJ cs (P j)) (hb0 : pr M b z₀ = 0) :
    ∀ᶠ z in 𝓝 z₀, ‖pr M b (Θ z) - lam j * pr M b z‖ ≤ (lam j).re / 2 * ‖pr M b z‖ := by
  have hb1 : pr M b (cv b) = 1 := by rw [pr_cv, one_PR cs (mem_JJ'.1 hb).1]; simp
  let f : (B → ℂ) → ℂ := fun z => pr M b (Θ z) - lam j * pr M b z
  have hfa : AnalyticAt ℂ f z₀ := ((pr M b).analyticAt _ |>.comp h.ana).sub (analyticAt_const.mul ((pr M b).analyticAt _))
  have hfd : fderiv ℂ f z₀ (cv b) = 0 := by
    have h1 : HasFDerivAt f ((pr M b).comp (fderiv ℂ Θ z₀) - lam j • pr M b) z₀ := ((pr M b).hasFDerivAt.comp z₀ h.ana.differentiableAt.hasFDerivAt).sub ((pr M b).hasFDerivAt.const_mul (lam j))
    rw [h1.fderiv]
    show pr M b (fderiv ℂ Θ z₀ (cv b)) - lam j * pr M b (cv b) = 0
    obtain ⟨x, hx, rfl⟩ := mem_JJ.1 hb
    rw [← inc_cv, (h.der j).2, map_smul, smul_eq_mul, sub_self]
  have hdc : ContinuousAt (fun z => fderiv ℂ f z (cv b)) z₀ := hfa.fderiv.continuousAt.clm_apply continuousAt_const
  have hsmall : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℂ f z (cv b)‖ < (lam j).re / 2 := by
    have := hdc.norm
    refine this.eventually_lt continuousAt_const ?_
    simp only [hfd, norm_zero]; linarith
  obtain ⟨g, hg, hgr⟩ := refl_par (cs := cs) hP hb
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hfa.eventually_analyticAt.and hsmall).and (h.equi g hg))
  have hc : Continuous fun z : B → ℂ => z - pr M b z • cv b := continuous_id.sub ((pr M b).continuous.smul continuous_const)
  have hc0 : Tendsto (fun z : B → ℂ => z - pr M b z • cv b) (𝓝 z₀) (𝓝 z₀) := by have := hc.tendsto z₀; simp only [hb0, zero_smul, sub_zero] at this; exact this
  filter_upwards [Metric.ball_mem_nhds z₀ hρ, hc0 (Metric.ball_mem_nhds z₀ hρ)] with z hz hz'
  set y := z - pr M b z • cv b with hy
  have hyb : pr M b y = 0 := by rw [hy, map_sub, map_smul, hb1, smul_eq_mul, mul_one, sub_self]
  have hfy : f y = 0 := by
    have h1 := (hball y hz').2
    rw [hgr, hgr, hyb, mul_zero, zero_smul, sub_zero] at h1
    have h2 := congrArg (pr M b) h1
    rw [map_sub, map_smul, hb1, smul_eq_mul, mul_one] at h2
    show pr M b (Θ y) - lam j * pr M b y = 0
    rw [hyb, mul_zero, sub_zero]
    linear_combination (1 / 2 : ℂ) * h2
  let γ : ℝ → B → ℂ := fun t => y + (t : ℂ) • (pr M b z • cv b)
  have hγ1 : γ 1 = z := by simp [γ, hy]
  have hγ0 : γ 0 = y := by simp [γ]
  have hγb : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball z₀ ρ := by
    intro t ht
    have := (convex_ball z₀ ρ) hz' hz (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    convert this using 1
    funext k
    simp only [γ, hy, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => f (γ t)) (fderiv ℂ f (γ t) (pr M b z • cv b)) (Set.Icc 0 1) t := by
    intro t ht
    have h1 : HasDerivAt γ (pr M b z • cv b) t := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 := (h0.smul_const (pr M b z • cv b)).const_add y
      rw [one_smul] at h2; exact h2
    exact (((hball _ (hγb t ht)).1.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1).hasDerivWithinAt
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := (lam j).re / 2 * ‖pr M b z‖) hder fun t ht => by
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hball _ (hγb t ⟨ht.1, ht.2.le⟩)).1.2).le (norm_nonneg _)
  simp only [hγ1, hγ0, hfy, sub_zero] at h3
  exact h3

end E

section V

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "ω" => TWM.fundW M

theorem wC_eq (g : W) (z : B → ℂ) : EVEN.wC cs g z = wC cs g z := by
  unfold EVEN.wC CLHREAL.wC
  rw [ContinuousLinearMap.sum_apply]; rfl

theorem cham_iff {z : B → ℂ} : z ∈ EVEN.Cham M ↔ z ∈ Cham M := by
  constructor
  · rintro ⟨v, rfl, h⟩; exact ⟨v, rfl, h⟩
  · rintro ⟨v, rfl, h⟩; exact ⟨v, rfl, h⟩

theorem isq_of {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ} (h : EVEN.IsQ cs χ m Q) : IsQ cs χ m Q :=
  ⟨h.ana, h.hom, h.grow, fun g z => by rw [← wC_eq, ← wC_eq]; exact h.equi g z, h.real, h.inv, h.sol, fun z hz j => h.chm z (cham_iff.2 hz) j⟩

/-- the phase to the power of the degree is the sign -/
theorem fz_pow (χ : Bicolouring cs) {m : ℕ} (he : Even m) (e : Bool) : EVEN.fz χ m e ^ deg χ m = if e then (-1) ^ (m / 2) else 1 := by
  unfold EVEN.fz
  split_ifs with h
  · obtain ⟨k, rfl⟩ := he
    rw [← Complex.exp_nat_mul, show (k + k) / 2 = k by omega]
    have h1 : ((deg χ (k + k) : ℕ) : ℂ) * ((((-(Real.pi * ((k + k : ℕ) : ℝ) / (((k + k : ℕ) : ℝ) * (χ.order : ℝ) + 2)) : ℝ) : ℂ)) * Complex.I) = (k : ℕ) * (-(Real.pi * Complex.I)) := by
      have h2 : ((k : ℂ) * (χ.order : ℂ) + 1) ≠ 0 := by
        have : ((k * χ.order + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
        push_cast at this; exact this
      have h3 : ((k : ℂ) + k) * (χ.order : ℂ) + 2 ≠ 0 := by
        rw [show ((k : ℂ) + k) * (χ.order : ℂ) + 2 = 2 * ((k : ℂ) * (χ.order : ℂ) + 1) by ring]; exact mul_ne_zero two_ne_zero h2
      unfold deg
      rw [show (k + k) / 2 = k by omega]
      push_cast
      rw [show ((k : ℂ) + k) * (χ.order : ℂ) + 2 = 2 * ((k : ℂ) * (χ.order : ℂ) + 1) by ring]
      field_simp
      ring
    rw [h1, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  · rw [one_pow]

theorem fz_ne (χ : Bicolouring cs) (m : ℕ) (e : Bool) : EVEN.fz χ m e ≠ 0 := by
  unfold EVEN.fz; split_ifs
  · exact Complex.exp_ne_zero _
  · exact one_ne_zero

theorem emC_eq (K : Set B) (z : K → ℂ) : EVEN.emC K z = inc K z := by
  unfold EVEN.emC
  funext i
  rw [Finset.sum_apply]
  by_cases h : i ∈ K
  · rw [Finset.sum_eq_single (⟨i, h⟩ : K) (fun k _ hk => ?_) (fun h' => absurd (Finset.mem_univ _) h')]
    · rw [Pi.smul_apply, cv_simple, Pi.single_eq_same, smul_eq_mul, mul_one]; exact (inc_at z ⟨i, h⟩).symm
    · rw [Pi.smul_apply, cv_simple, Pi.single_eq_of_ne (fun h' => hk (Subtype.ext h'.symm)), smul_zero]
  · rw [inc_off z h]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Pi.smul_apply, cv_simple, Pi.single_eq_of_ne (fun h' => h (by rw [h']; exact k.2)), smul_zero]

variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P)

variable {π : ∀ j, (B → ℂ) →L[ℂ] (P j → ℂ)} (hπ : ∀ j, IsProj M (P j) (π j))

include cs in
theorem gf_om (k j : B) : gf (simpleRoot k) (ω j) = if k = j then 1 / 2 else 0 := EVEN.gf_om (cs := cs) k j

include cs in
theorem om_pos : 0 < gf (ω i) (ω i) := F16.Glue.geometricForm_pos cs _ (EVEN.om_ne (cs := cs) i)

include cs in
/-- a vector orthogonal to the other simple roots is a multiple of `ω_i` -/
theorem perp_om {u : B →₀ ℝ} (hu : ∀ k, k ∉ ({i} : Finset B) → gf (simpleRoot k) u = 0) : u = (2 * gf (simpleRoot i) u) • ω i := by
  rw [← sub_eq_zero]
  refine EVEN.nondeg (cs := cs) fun k => ?_
  rw [map_sub, map_smul, gf_om (cs := cs)]
  split_ifs with h
  · subst h; simp only [smul_eq_mul]; ring
  · rw [hu k (by simpa using h)]; simp

include cs hP hπ in
theorem proj_om (c : Fin r) : π c (cv (ω i)) = 0 := by
  refine nondeg (pcs cs (P c)) fun k => ?_
  have hk : k.1 ≠ i := fun h => hP.off (Finset.mem_singleton_self i) (h ▸ k.2)
  rw [hπ c, pr_cv, gf_om (cs := cs), if_neg hk]; simp

include cs hP hπ in
/-- the splitting `V = ℂ ω_i + ∑ V_c`, with the factors `ε` and `f c` -/
theorem split (ε : ℂ) (hε : ε * ε = 1) (f : Fin r → ℂ) (hf : ∀ c, f c ≠ 0) : ∃ E : (B → ℂ) ≃L[ℂ] (ℂ × (∀ c, P c → ℂ)),
    (∀ x, E x = (ε * (pr M (ω i) x * ((gf (ω i) (ω i) : ℝ) : ℂ)⁻¹), fun c => f c • π c x)) ∧ ∀ x, x = (pr M (ω i) x * ((gf (ω i) (ω i) : ℝ) : ℂ)⁻¹) • cv (ω i) + ∑ c, inc (P c) (π c x) := by
  classical
  have hn : ((gf (ω i) (ω i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (om_pos (cs := cs)).ne'
  have hinc : ∀ c (v : P c → ℂ), pr M (ω i) (inc (P c) v) = 0 := fun c v => perp_inc hP (fun k hk => by
    rw [gf_om (cs := cs), if_neg (by simpa using hk)]) c v
  have hzero : ∀ x, pr M (ω i) x = 0 → (∀ c, π c x = 0) → x = 0 := fun x h1 h2 =>
    ext_flat (cs := cs) hP hπ h2 fun u hu => by rw [perp_om (cs := cs) hu, prU_smul, h1, mul_zero]
  have hsplit : ∀ x, x = (pr M (ω i) x * ((gf (ω i) (ω i) : ℝ) : ℂ)⁻¹) • cv (ω i) + ∑ c, inc (P c) (π c x) := by
    intro x
    refine sub_eq_zero.1 (hzero _ ?_ fun c => ?_)
    · rw [map_sub, map_add, map_smul, map_sum, Finset.sum_eq_zero fun c _ => hinc c _, add_zero, pr_cv, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hn, mul_one, sub_self]
    · rw [map_sub, map_add, map_smul, proj_om (cs := cs) hP hπ, smul_zero, zero_add, map_sum, Finset.sum_eq_single c (fun k _ hk => proj_off (cs := cs) hP hπ (Ne.symm hk) _) (fun h => absurd (Finset.mem_univ _) h), proj_inc (cs := cs) (hπ c), sub_self]
  let L : (B → ℂ) →ₗ[ℂ] (ℂ × (∀ c, P c → ℂ)) :=
    { toFun := fun x => (ε * (pr M (ω i) x * ((gf (ω i) (ω i) : ℝ) : ℂ)⁻¹), fun c => f c • π c x)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun a x => by ext <;> simp <;> ring }
  have hε0 : ε ≠ 0 := fun h => by rw [h, zero_mul] at hε; exact zero_ne_one hε
  have hbij : Function.Bijective L := by
    constructor
    · refine (injective_iff_map_eq_zero L).2 fun x hx => hzero x ?_ fun c => ?_
      · have h1 : ε * (pr M (ω i) x * ((gf (ω i) (ω i) : ℝ) : ℂ)⁻¹) = 0 := congrArg Prod.fst hx
        exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hε0)).resolve_right (inv_ne_zero hn)
      · have h1 : f c • π c x = 0 := congrFun (congrArg Prod.snd hx) c
        exact (smul_eq_zero.1 h1).resolve_left (hf c)
    · rintro ⟨l, u⟩
      refine ⟨(ε * l) • cv (ω i) + ∑ c, inc (P c) ((f c)⁻¹ • u c), Prod.ext ?_ (funext fun c => ?_)⟩
      · show ε * (pr M (ω i) _ * _) = l
        rw [map_add, map_smul, map_sum, Finset.sum_eq_zero fun c _ => hinc c _, add_zero, pr_cv, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hn, mul_one, ← mul_assoc, hε, one_mul]
      · show f c • π c _ = u c
        rw [map_add, map_smul, proj_om (cs := cs) hP hπ, smul_zero, zero_add, map_sum, Finset.sum_eq_single c (fun k _ hk => proj_off (cs := cs) hP hπ (Ne.symm hk) _) (fun h => absurd (Finset.mem_univ _) h), proj_inc (cs := cs) (hπ c), smul_smul, mul_inv_cancel₀ (hf c), one_smul]
  exact ⟨(LinearEquiv.ofBijective L hbij).toContinuousLinearEquiv, fun x => rfl, hsplit⟩

/-- the group of the point fixes `ω_i` -/
theorem par_om {g : W} (hg : g ∈ F13.parabolic cs {j | j ∉ ({i} : Finset B)}) : wC cs g (cv (ω i)) = cv (ω i) := by
  refine Subgroup.closure_induction (p := fun g _ => wC cs g (cv (ω i)) = cv (ω i)) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨k, hk, rfl⟩
    rw [wC_sj_eq, pr_cv, gf_om (cs := cs), if_neg (by simpa using hk)]; simp
  · exact wC_one cs _
  · rintro a b _ _ ha hb; rw [wC_mul, hb, ha]
  · rintro a _ ha
    have h := wC_inv cs a (cv (ω i))
    rwa [ha] at h

include hπ in
/-- the action on a component -/
theorem pts_proj {w : W} {u : ∀ c, F13.parabolic cs (P c)} (h : LINKM.Pts cs w u) (c : Fin r) (x : B → ℂ) : π c (wC cs w x) = wC (pcs cs (P c)) (u c) (π c x) := by
  refine sub_eq_zero.1 (nondeg (pcs cs (P c)) fun k => ?_)
  rw [map_sub, proj_pr (hπ c), pr_wC, pr_wC, proj_pr (hπ c), sub_eq_zero]
  congr 2
  have h1 := h c (F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (u c)⁻¹ (simpleRoot k))
  have h2 : F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (u c) (F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (u c)⁻¹ (simpleRoot k)) = simpleRoot k := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [h2] at h1
  rw [← h1, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- **THE NORMAL FORM AT A VERTEX** -/
theorem nfv_one (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (he : Even m) {Q : (B → ℂ) → B → ℂ} (hQe : EVEN.IsQ cs χ m Q) (hP : Comps M {i} P) {Qc : ∀ c, (P c → ℂ) → P c → ℂ} (hQce : ∀ c, EVEN.IsQ (pcs cs (P c)) (pchi χ (P c)) m (Qc c)) :
    EVEN.NFV cs χ m Q i P Qc := by
  classical
  have hQ := isq_of hQe
  have hQc := fun c => isq_of (hQce c)
  obtain ⟨π, hπ⟩ : ∃ π : ∀ j, (B → ℂ) →L[ℂ] (P j → ℂ), ∀ j, IsProj M (P j) (π j) := by
    choose π hπ using fun j => proj_ex (cs := cs) (P j); exact ⟨π, hπ⟩
  obtain ⟨κ, hκ, hQom⟩ := EVEN.q_om (cs := cs) χ hQe i
  let e : ℝ := EVEN.ep χ m i
  have hee : e * e = 1 := by show EVEN.ep χ m i * EVEN.ep χ m i = 1; unfold EVEN.ep; split_ifs <;> [rw [← mul_pow]; skip] <;> norm_num
  have hκe : 0 < e * κ := hκ
  let ε : ℂ := (e : ℂ)
  have hεε : ε * ε = 1 := by show ((e : ℝ) : ℂ) * ((e : ℝ) : ℂ) = 1; rw [← Complex.ofReal_mul, hee, Complex.ofReal_one]
  have hκ' : 0 < (e * κ)⁻¹ := inv_pos.2 hκ
  let s : ℝ := ((e * κ)⁻¹) ^ (((deg χ m : ℕ) : ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos hκ' _
  have hsd : s ^ deg χ m = (e * κ)⁻¹ := Real.rpow_inv_natCast_pow hκ'.le (Nat.succ_ne_zero _)
  let φ : ℂ := EVEN.fz χ m (χ.colour i)
  have hφ0 : φ ≠ 0 := fz_ne _ _ _
  have hφ : φ ^ deg χ m = ε := by
    rw [fz_pow χ he]; show _ = ((EVEN.ep χ m i : ℝ) : ℂ); unfold EVEN.ep; split_ifs <;> push_cast <;> rfl
  let φc : Fin r → ℂ := fun c => EVEN.fz (pchi χ (P c)) m (χ.colour i)
  have hφc0 : ∀ c, φc c ≠ 0 := fun c => fz_ne _ _ _
  have hφc : ∀ c, φc c ^ deg (pchi χ (P c)) m = ε := fun c => by
    show EVEN.fz _ _ _ ^ _ = _
    rw [fz_pow _ he]; show _ = ((EVEN.ep χ m i : ℝ) : ℂ); unfold EVEN.ep; split_ifs <;> push_cast <;> rfl
  let z₀ : B → ℂ := (s : ℂ) • cv (ω i)
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hprb : ∀ b : B →₀ ℝ, pr M b z₀ = ((s * (b i / 2) : ℝ) : ℂ) := fun b => by
    show pr M b ((s : ℂ) • _) = _
    rw [map_smul, pr_cv, gf_sum, Finset.sum_eq_single i (fun k _ hk => by rw [gf_om (cs := cs), if_neg hk, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), gf_om (cs := cs), if_pos rfl, smul_eq_mul]
    push_cast; ring
  have hz : ∀ b ∈ PR cs, pr M b z₀ = 0 ↔ ∀ k ∈ ({i} : Finset B), b k = 0 := fun b _ => by
    rw [hprb]
    simp only [Finset.mem_singleton, forall_eq]
    constructor
    · intro h
      have h1 : s * (b i / 2) = 0 := by exact_mod_cast h
      linarith [(mul_eq_zero.1 h1).resolve_left hs.ne']
    · intro h; rw [h]; simp
  have hQz : Q z₀ = ε • cv (ω i) := by
    show Q ((s : ℂ) • _) = _
    rw [hQ.hom, hQom, smul_smul]
    congr 1
    rw [← Complex.ofReal_pow, hsd, ← Complex.ofReal_mul]
    show _ = ((e : ℝ) : ℂ)
    congr 1
    have h1 : e ≠ 0 := fun h => by rw [h, zero_mul] at hκe; exact lt_irrefl _ hκe
    have h2 : κ ≠ 0 := fun h => by rw [h, mul_zero] at hκe; exact lt_irrefl _ hκe
    field_simp; nlinarith
  obtain ⟨Θ, lam, hN, hR, hl⟩ := ((unitProof_NFORM B W M cs hM χ m hm he Q hQ {i} r P hP).2 π hπ Qc hQc z₀ hz).2.1
    (fun k => by show (((s : ℂ) • cv (ω i)) k).im = 0; simp [cv]) (fun k => by
      rw [hprb, Complex.ofReal_re]
      have : 0 ≤ (simpleRoot k : B →₀ ℝ) i := by unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num
      positivity)
  obtain ⟨E, hE, hsplit⟩ := split (cs := cs) hP hπ ε hεε φc hφc0
  obtain ⟨eL, heL⟩ := hN.inv
  have hst : HasStrictFDerivAt Θ (eL : (B → ℂ) →L[ℂ] (B → ℂ)) z₀ := by rw [heL]; exact hN.ana.hasStrictFDerivAt
  let e0 := hst.toOpenPartialHomeomorph Θ
  let h1 := (Homeomorph.smulOfNeZero φ⁻¹ (inv_ne_zero hφ0) : (B → ℂ) ≃ₜ (B → ℂ))
  let e1 := h1.toOpenPartialHomeomorph.trans (e0.trans E.toHomeomorph.toOpenPartialHomeomorph)
  have he1 : ∀ z, e1 z = E (Θ (φ⁻¹ • z)) := fun z => rfl
  have hsrc : ∀ z, φ⁻¹ • z ∈ e0.source → z ∈ e1.source := fun z hz => by
    simp only [e1, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter, Set.preimage_univ, Set.inter_univ, Homeomorph.toOpenPartialHomeomorph_apply]
    exact hz
  let par : Set W := {g | g ∈ F13.parabolic cs {j | j ∉ ({i} : Finset B)}}
  let good : (B → ℂ) → Prop := fun w => w ∈ e0.source ∧ (∀ c, π c (Q w) = Qc c (π c (Θ w))) ∧ pr M (ω i) (Q w) = pr M (ω i) (Θ w) ∧ (∀ g ∈ par, Θ (wC cs g w) = wC cs g (Θ w)) ∧
    (∀ c, ∀ b ∈ JJ cs (P c), ‖pr M b (Θ w) - lam c * pr M b w‖ ≤ (lam c).re / 2 * ‖pr M b w‖) ∧ (∀ b ∈ PR cs, pr M b w = 0 → pr M b z₀ = 0) ∧ Θ (fun k => (starRingEnd ℂ) (w k)) = fun k => (starRingEnd ℂ) (Θ w k)
  have hgood : ∀ᶠ w in 𝓝 z₀, good w := by
    have a0 : ∀ᶠ w in 𝓝 z₀, w ∈ e0.source := e0.open_source.mem_nhds hst.mem_toOpenPartialHomeomorph_source
    refine a0.and ((eventually_all.2 hN.comp).and ((hN.flat.mono fun w h => h (ω i) fun k hk => ?_).and (Filter.Eventually.and ?_ (Filter.Eventually.and (eventually_all.2 fun c => (Finset.eventually_all _).2 fun b hb => ?_) (Filter.Eventually.and ((Finset.eventually_all _).2 fun b hb => ?_) hR)))))
    · rw [gf_om (cs := cs), if_neg (by simpa using hk)]
    · refine (Set.toFinite par).eventually_all.2 fun g hg => hN.equi g hg
    · refine near_root hP hN (hl c).1 hb ?_
      obtain ⟨k1, k2⟩ := mem_JJ'.1 hb
      exact (hz b k1).2 fun k hk => k2 k (hP.off hk)
    · by_cases h : pr M b z₀ = 0
      · exact Eventually.of_forall fun _ _ => h
      · filter_upwards [(pr M b).continuous.continuousAt.eventually_ne h] with w hw h2 using absurd h2 hw
  obtain ⟨O, hO1, hO2, hO3⟩ := mem_nhds_iff.1 hgood
  let S : Set (B → ℂ) := ⋂ g : W, {z | g ∈ par → φ⁻¹ • wC cs g z ∈ O}
  have hSo : IsOpen S := by
    refine isOpen_iInter_of_finite fun g => ?_
    by_cases hg : g ∈ par
    · simp only [hg, true_imp_iff]
      exact hO2.preimage (by fun_prop : Continuous fun z => φ⁻¹ • wC cs g z)
    · simp only [hg, false_imp_iff, Set.setOf_true, isOpen_univ]
  have hS1 : ∀ z ∈ S, φ⁻¹ • z ∈ O := fun z hz => by
    have := Set.mem_iInter.1 hz 1 (Subgroup.one_mem (F13.parabolic cs {j | j ∉ ({i} : Finset B)})); rwa [wC_one] at this
  have hSg : ∀ z ∈ S, ∀ g ∈ par, wC cs g z ∈ S := fun z hz g hg => Set.mem_iInter.2 fun g' hg' => by
    rw [← wC_mul]; exact Set.mem_iInter.1 hz (g' * g) (Subgroup.mul_mem (F13.parabolic cs {j | j ∉ ({i} : Finset B)}) hg' hg)
  let T := e1.restrOpen S hSo
  have hTsrc : ∀ z, z ∈ T.source ↔ z ∈ S := fun z => by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨fun h => h.2, fun h => ⟨hsrc z (hO1 (hS1 z h)).1, h⟩⟩
  have hTv : ∀ z, T z = E (Θ (φ⁻¹ • z)) := fun z => rfl
  have hz1 : φ⁻¹ • (((s : ℂ) * φ) • cv (ω i)) = z₀ := by
    show _ = (s : ℂ) • _
    rw [smul_smul]; congr 1; field_simp
  have hzS : ((s : ℂ) * φ) • cv (ω i) ∈ S := Set.mem_iInter.2 fun g hg => by
    show φ⁻¹ • wC cs g (((s : ℂ) * φ) • cv (ω i)) ∈ O
    rw [map_smul, par_om hg, hz1]; exact hO3
  have hback : ∀ z : B → ℂ, z = φ • φ⁻¹ • z := fun z => by rw [smul_smul, mul_inv_cancel₀ hφ0, one_smul]
  refine ⟨s, T, hs, (hTsrc _).2 hzS, ?_, fun z hzT => ?_, fun z hzT => ?_, fun w u hw hu z hzT => ?_, fun z hzT hzC c => ?_⟩
  · show T (((s : ℂ) * φ) • cv (ω i)) = (1, 0)
    rw [hTv, hz1, hN.val, hQz, hE]
    have hn : ((gf (ω i) (ω i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (om_pos (cs := cs)).ne'
    refine Prod.ext ?_ (funext fun c => ?_)
    · show ε * (pr M (ω i) (ε • cv (ω i)) * _) = 1
      rw [map_smul, pr_cv, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hn, mul_one, hεε]
    · show φc c • π c (ε • cv (ω i)) = 0
      rw [map_smul, proj_om (cs := cs) hP hπ, smul_zero, smul_zero]
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hO1 (hS1 z ((hTsrc z).1 hzT))
    set v := φ⁻¹ • z with hv
    have hzv : z = φ • v := hback z
    rw [hTv, ← hv, hE]
    show Q z = (ε * (pr M (ω i) (Θ v) * _)) • cv (ω i) + ∑ c, EVEN.emC (P c) (Qc c (φc c • π c (Θ v)))
    rw [hzv, hQ.hom, hφ]
    conv_lhs => rw [hsplit (Q v)]
    rw [smul_add, smul_smul, g3, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [emC_eq, (hQc c).hom, hφc, inc_smul, g2]
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hO1 (hS1 z ((hTsrc z).1 hzT))
    set v := φ⁻¹ • z with hv
    have hzv : z = φ • v := hback z
    have key : ∀ c, ∀ b ∈ JJ cs (P c), (pr M b (Θ v) = 0 ↔ pr M b v = 0) := by
      intro c b hb
      have h1 := g5 c b hb
      have hlc : lam c = ((lam c).re : ℂ) := Complex.ext rfl (hl c).2
      constructor
      · intro h0
        rw [h0, zero_sub, norm_neg, norm_mul] at h1
        have h2 : ‖lam c‖ = (lam c).re := by rw [hlc, Complex.norm_real, Real.norm_of_nonneg (hl c).1.le]; simp
        rw [h2] at h1
        have h3 : ‖pr M b v‖ = 0 := by nlinarith [(hl c).1, norm_nonneg (pr M b v), mul_nonneg (hl c).1.le (norm_nonneg (pr M b v))]
        exact norm_eq_zero.1 h3
      · intro h0
        rw [h0, norm_zero, mul_zero, mul_zero, sub_zero] at h1
        exact norm_le_zero_iff.1 h1
    have hu : ∀ c, (T z).2 c = φc c • π c (Θ v) := fun c => by rw [hTv, ← hv, hE]
    have a1 : (z ∈ EVEN.Rg cs) ↔ ∀ b ∈ PR cs, pr M b z ≠ 0 := POLYM.Rg_iff cs
    have a2 : ∀ c, ((T z).2 c ∈ EVEN.Rg (pcs cs (P c))) ↔ ∀ x ∈ PR (pcs cs (P c)), pr _ x ((T z).2 c) ≠ 0 := fun c => POLYM.Rg_iff _
    rw [a1]
    constructor
    · intro h c
      refine (a2 c).2 fun x hx => ?_
      have hb : em (P c) x ∈ JJ cs (P c) := mem_JJ.2 ⟨x, hx, rfl⟩
      rw [hu, map_smul, proj_pr (hπ c), smul_eq_mul]
      refine mul_ne_zero (hφc0 c) fun h0 => h _ (mem_JJ'.1 hb).1 ?_
      rw [hzv, map_smul, (key c _ hb).1 h0, smul_zero]
    · intro h b hb h0
      rw [hzv, map_smul, smul_eq_mul] at h0
      have h1 := (mul_eq_zero.1 h0).resolve_left hφ0
      obtain ⟨c, hc⟩ := hP.one_comp ((mem_PR cs).1 hb).1 ((hz b hb).1 (g6 b hb h1))
      have hbJ : b ∈ JJ cs (P c) := mem_JJ'.2 ⟨hb, hc⟩
      obtain ⟨x, hx, rfl⟩ := mem_JJ.1 hbJ
      refine (a2 c).1 (h c) x hx ?_
      rw [hu, map_smul, proj_pr (hπ c), (key c _ hbJ).2 h1, smul_zero]
  · have hw' : w ∈ par := by
      have : ({j | j ∉ ({i} : Finset B)} : Set B) = {j | j ≠ i} := by ext j; simp
      show w ∈ F13.parabolic cs _
      rw [this]; exact hw
    have hzS := (hTsrc z).1 hzT
    have g4 := (hO1 (hS1 z hzS)).2.2.2.1 w hw'
    rw [wC_eq]
    refine ⟨(hTsrc _).2 (hSg z hzS w hw'), ?_, fun c => ?_⟩
    · rw [hTv, hTv, ← map_smul, g4, hE, hE]
      show ε * (pr M (ω i) (wC cs w _) * _) = ε * (pr M (ω i) _ * _)
      have h2 : σ w⁻¹ (ω i) = ω i := by
        have h3 := par_om (cs := cs) (i := i) (g := w⁻¹) (inv_mem hw')
        rw [wC_cv] at h3
        ext k; have := congrFun h3 k; simp only [cv] at this; exact_mod_cast this
      rw [pr_wC, h2]
    · rw [hTv, hTv, ← map_smul, g4, hE, hE, wC_eq]
      show φc c • π c (wC cs w _) = wC _ (u c) (φc c • π c _)
      rw [pts_proj hπ hu, map_smul]
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hO1 (hS1 z ((hTsrc z).1 hzT))
    obtain ⟨v', hv', hvz⟩ := hzC
    have hv : φ⁻¹ • z = v' := by rw [← hvz]; show φ⁻¹ • φ • v' = v'; rw [smul_smul, inv_mul_cancel₀ hφ0, one_smul]
    rw [hv] at g5 g7
    obtain ⟨a, rfl, ha⟩ := hv'
    have hcj : cj B (EVEN.rc a) = EVEN.rc a := by rw [cj_apply]; funext k; exact Complex.conj_ofReal _
    rw [← cj_apply, ← cj_apply, hcj] at g7
    have hx : cj (P c) (π c (Θ (EVEN.rc a))) = π c (Θ (EVEN.rc a)) := by rw [← proj_cj hπ cs, ← g7]
    have hx' : π c (Θ (EVEN.rc a)) = EVEN.rc fun k => (π c (Θ (EVEN.rc a)) k).re := by
      funext k; have := congrFun hx k; rw [cj_apply] at this; exact (Complex.conj_eq_iff_re.1 this).symm
    refine ⟨π c (Θ (EVEN.rc a)), ⟨_, hx', fun k => ?_⟩, ?_⟩
    · rw [← hx', hπ c]
      have hb : (simpleRoot k.1 : B →₀ ℝ) ∈ JJ cs (P c) := mem_JJ.2 ⟨_, simple_PR _ k, FUSSLINK.em_simple k⟩
      have h1 := g5 c _ hb
      have h2 : pr M (simpleRoot k.1) (EVEN.rc a) = (((pr M (simpleRoot k.1) (EVEN.rc a)).re : ℝ) : ℂ) := by
        have := pr_cj (M := M) (simpleRoot k.1) (EVEN.rc a)
        rw [hcj] at this; exact (Complex.conj_eq_iff_re.1 this.symm).symm
      have h3 := ha k.1
      set A := (pr M (simpleRoot k.1) (EVEN.rc a)).re
      rw [h2, Complex.norm_real, Real.norm_of_nonneg h3.le] at h1
      have h4 := (Complex.abs_re_le_norm _).trans h1
      rw [Complex.sub_re, Complex.re_mul_ofReal] at h4
      have h5 := (abs_le.1 h4).1
      have h6 := mul_pos (hl c).1 h3
      nlinarith
    · rw [hTv, hv, hE]

theorem unitProof_NFV : EVEN.UNIT_NFV := by
  intro B W _ _ M _ _ cs hM χ m hm he _ Q hQ i r P hP Qc hQc
  exact nfv_one hM χ hm he hQ hP hQc

end V

end NFORM

end
