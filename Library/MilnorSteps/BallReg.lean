/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.ScaleConst
import Library.MilnorSteps.FibEx
import Library.MilnorSteps.FullLoops

/-!
# The admissible coordinate at a vertex is the projection of the star

HAND PROOF. Let `Ψ` be the period map of `W`, `Ψ_c` those of the components of the diagram without the node `i`, and `P̃` the projection of the star of the vertex `v_i`. Let `z_v = e ω_i`, with `e = 1` or `ζ^(-m)` by the colour of `i`, and `C^j = e C`. (1) `uM_chS`: `Ψ` commutes with
`ζ`, so `Ψ(e C) = e C`. The points of `e C` are in one star, and the coordinate at `v_i` is the coordinate `x_i` (`chS_st`). By a limit from the open chamber, `Ψ^(-1)(z_v)` is on the ray of `v_i` (`zv_symm`). (2) `val_C`: on `C^j` near `z_v` the admissible coordinate
`P` and `P̃ ∘ Ψ^(-1)` have the same values, because both have the same functions `q_l = q'_l ∘ P`, and these give the point. (3) `glue0`: near a regular point the flat coordinates of both maps are solutions of the system of `W`. If the flat coordinates agree as germs, the maps
agree. Two solutions that agree at the real points agree (`real_id`), so the maps agree near one point of `C^j`. (4) The regular points of a ball are connected (`ball_reg`), so by `glue0` the equality holds at all regular points of a ball round `z_v`. These points are dense and both maps
are continuous, so `P = P̃ ∘ Ψ^(-1)` on the ball (`idK`).

FIDELITY. This is a support file; it states no printed result by itself. The structure `IsPc` writes out the properties of the coordinate `P` that the appendix of the paper on parking complexes and Milnor fibres uses at a vertex.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option linter.all false

open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS FANVM EXTENDM HOMEON CONFN ENDN

open TUBE (WallF Vx)

open LINKM (Star ph FACETS LABELS WALLS Pts lv0 lv1 lv_it up_it sh_m1 cl_up)

open FUSSLINK (em pcs pchi Comps)

open Set (Icc)

open SOLM (IsSolm)

open CLSOL (RR)

open VROT (IsLocC)

open OBEDGE (tube re2c cCh oCh prR pr_re2c)

attribute [local instance] FUSSLINK.setFin

section Cham

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ')

theorem zq_ne (σ : Bool) : zq χ m σ ≠ 0 := by unfold zq; split_ifs; exacts [Complex.exp_ne_zero _, one_ne_zero]

include hM hst hm2 hH in
/-- `Ψ` on the chamber `C^j` -/
theorem uM_chS (σ : Bool) (x : B → ℝ) : uM Φ' (chS χ m σ x) = zq χ m σ • uM Φ' (chP M x) := by
  cases σ with
  | false => unfold chS zq; simp
  | true =>
    unfold chS zq; rw [ite_eq_left rfl, ite_eq_left rfl]
    set θ := Real.pi / ((m : ℝ) * χ.order + 2) with hθ
    have hκ : ((m : ℝ) * χ.order + 2) ≠ 0 := by positivity
    have hze : ∀ z, uM Φ' (ROTCM.rotL B θ z) = Complex.exp ((θ : ℂ) * Complex.I) • uM Φ' z := fun z => by
      have := uM_ze hM χ hm2 hst hH z
      rw [show ROTCM.rotL B θ z = ze χ m z from rfl, this]
      congr 2
      rw [hθ]; unfold ka; push_cast
      have : ((m : ℂ) * χ.order + 2) ≠ 0 := by exact_mod_cast hκ
      field_simp
    have it : ∀ n : ℕ, ∀ z, uM Φ' (ROTCM.rotL B (n * θ) z) = Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) • uM Φ' z := by
      intro n
      induction n with
      | zero => intro z; have : ∀ z, ROTCM.rotL B (((0 : ℕ) : ℝ) * θ) z = z := fun z => by rw [ROTCM.rotL_apply]; simp
                rw [this]; simp
      | succ n ih =>
        intro z
        have : (((n + 1 : ℕ) : ℝ)) * θ = θ + n * θ := by push_cast; ring
        rw [this, ROTCM.rotL_add, hze, ih, smul_smul, ← Complex.exp_add]
        congr 2; push_cast; ring
    have h1 : (m : ℝ) * θ = Real.pi * m / ((m : ℝ) * χ.order + 2) := by rw [hθ]; ring
    have r0 : ∀ z, ROTCM.rotL B 0 z = z := fun z => by rw [ROTCM.rotL_apply]; simp
    have h2 : ROTCM.rotL B (m * θ) (chZ χ m x) = chP M x := by unfold chZ; rw [h1, ← ROTCM.rotL_add, add_neg_cancel, r0]
    rw [← h2, it, smul_smul, ← Complex.exp_add, h1]
    rw [show ((-(Real.pi * m / ((m : ℝ) * χ.order + 2)) : ℝ) : ℂ) * Complex.I + ((Real.pi * m / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero, one_smul]

include hM hst hm2 in
/-- the points of `C^j` (closed chamber) are in one star `St(A₀)` with `Q_v = x_j` -/
theorem chS_st (i : B) : ∃ D : B → Cl, Function.Injective D ∧ D i = vO cs χ st m i ∧ ∀ x : B → ℝ, (∀ l, 0 ≤ x l) → chS χ m (χ.colour i) x ∈ Stc χ st m (vs D) ∧ QU χ st m (vs D) (chS χ m (χ.colour i) x) (vO cs χ st m i) = x i ∧ (0 < x i → chS χ m (χ.colour i) x ∈ StV cs χ st m i) := by
  classical
  have hm : 1 ≤ m := by omega
  have n1 : (if χ.colour i = true then (m + 1) / 2 else 0) ≤ if χ.colour i = true then m else (m + 1) / 2 := by split_ifs <;> omega
  have n2 : (if χ.colour i = true then m else (m + 1) / 2) ≤ m := by split_ifs <;> omega
  have n3 : if χ.colour i = true then (if χ.colour i = true then m else (m + 1) / 2) = m else (if χ.colour i = true then (m + 1) / 2 else 0) = 0 := by split_ifs <;> rfl
  obtain ⟨A, hA, hmem⟩ := vp_F hM χ hm2 hst _ _ n1 n2
  have hi := vp_inj hM χ hm2 hst _ _ n1 n2
  have e : A = vs (Vp χ st m (if χ.colour i = true then (m + 1) / 2 else 0) (if χ.colour i = true then m else (m + 1) / 2)) := by
    ext v; rw [hmem]
    constructor
    · rintro ⟨l, rfl⟩; exact mem_vs _ l
    · intro h; obtain ⟨l, rfl⟩ := vs_mem h; exact ⟨l, rfl⟩
  subst e
  have hv := (vt_vp hM χ hm2 hst n3).symm
  refine ⟨_, hi, hv, fun x hx => ?_⟩
  have pA : ∀ l, 0 ≤ cA χ m (χ.colour i) x l := fun l => by unfold cA; split_ifs; exacts [le_rfl, hx l]
  have pB : ∀ l, 0 ≤ cB χ m (χ.colour i) x l := fun l => by unfold cB; split_ifs; exacts [hx l, le_rfl]
  have pi : cA χ m (χ.colour i) x i = x i := by unfold cA; simp
  have qi : cB χ m (χ.colour i) x i = 0 := by unfold cB; simp
  have e0 : chS χ m (χ.colour i) x = _ := (chS_phv χ m (χ.colour i) x).trans (ray_sum hM χ hm hst (χ.colour i) x)
  obtain ⟨d1, d2, d3⟩ := diag hA hi hmem _ _ pA pB
  have h3 : chS χ m (χ.colour i) x = ∑ l, cA χ m (χ.colour i) x l • (MP hM χ hm2 hst).r1 (Vp χ st m (if χ.colour i = true then (m + 1) / 2 else 0) (if χ.colour i = true then m else (m + 1) / 2) l) + ∑ l, cB χ m (χ.colour i) x l • (MP hM χ hm2 hst).r2 (Vp χ st m (if χ.colour i = true then (m + 1) / 2 else 0) (if χ.colour i = true then m else (m + 1) / 2) l) := e0
  rw [← h3] at d1 d2 d3
  have d2i := d2 i
  have d3i := d3 i
  rw [pi] at d2i
  rw [qi] at d3i
  refine ⟨by rw [Stc_eq hM χ hm2 hst]; exact ⟨_, d1⟩, ?_, fun h => ?_⟩
  · show QU χ st m _ _ (LINKM.vt χ st m i 1) = _
    rw [← hv, QU_eq hM χ hm2 hst]; unfold PM.QA; rw [d2i, d3i]; simp
  · show 0 < psiV χ st m _ (LINKM.vt χ st m i 1)
    rw [← hv]; exact h.trans_eq d2i.symm

/-- the regular points of a ball are connected -/
theorem ball_reg (cs : CoxeterSystem M W) (x : B → ℂ) (r : ℝ) : IsPreconnected (Metric.ball x r ∩ {z | ∀ b ∈ RR cs, pr M b z ≠ 0}) := by
  have L1 : ∀ a b : VC cs, vc cs (a + b) = vc cs a + vc cs b := fun a b => funext fun i => by
    show ((a.1 i + b.1 i : ℝ) : ℂ) + ((a.2 i + b.2 i : ℝ) : ℂ) * Complex.I = (a.1 i + a.2 i * Complex.I) + (b.1 i + b.2 i * Complex.I)
    push_cast; ring
  have L2 : ∀ (a : ℝ) (b : VC cs), vc cs (a • b) = a • vc cs b := fun a b => funext fun i => by
    show ((a * b.1 i : ℝ) : ℂ) + ((a * b.2 i : ℝ) : ℂ) * Complex.I = (a : ℂ) * (b.1 i + b.2 i * Complex.I)
    push_cast; ring
  let L : VC cs →ₗ[ℝ] (B → ℂ) := { toFun := fun e => vc cs e, map_add' := L1, map_smul' := L2 }
  have h1 : IsPreconnected ((vcH cs) ⁻¹' Metric.ball x r ∩ Reg cs) := GEN.reg_loc cs (Metric.isOpen_ball.preimage (vcH cs).continuous) ((convex_ball x r).linear_preimage L)
  have h2 : Metric.ball x r ∩ {z | ∀ b ∈ RR cs, pr M b z ≠ 0} = (vcH cs) '' ((vcH cs) ⁻¹' Metric.ball x r ∩ Reg cs) := by
    ext z
    constructor
    · rintro ⟨a, b⟩
      have e : vcH cs ((vcH cs).symm z) = z := (vcH cs).apply_symm_apply z
      exact ⟨(vcH cs).symm z, ⟨Set.mem_preimage.2 (by rw [e]; exact a), (VTX.reg_pr _).2 fun b' hb' => by rw [show vc cs ((vcH cs).symm z) = z from e]; exact b b' hb'⟩, e⟩
    · rintro ⟨e, ⟨a, b⟩, rfl⟩
      exact ⟨a, fun b' hb' => (VTX.reg_pr _).1 b b' hb'⟩
  rw [h2]; exact h1.image _ (vcH cs).continuous.continuousOn

end Cham

/-- **`P` is the coordinate of the print at `z_v`** (paragraph before (eq:qPj)): admissible at `z_v`, it maps `C^j` near `z_v` into `C'^j`, and `q_l = q'_l ∘ P` there; `C^j = e C`, `C'^j = e' C'` with `e = 1` or `ζ^(-m)` -/
structure IsPc {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B) (p : B → (B → ℂ) → ℂ) (p' : ∀ c, P c → (P c → ℂ) → ℂ)
    (t : Fin r → ℂ) (P0 : ∀ c, (B → ℂ) → P c → ℂ) : Prop where
  loc : ∀ c, IsLocC cs χ m (P c) (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)) (t c) (P0 c)
  val : ∀ᶠ x in 𝓝 (TWM.fundW M i : B → ℝ), x ∈ oCh M → ∀ c, ∃ x' ∈ oCh (F13.restrictMatrix M (P c)), P0 c (zq χ m (χ.colour i) • re2c x) = zq (pchi χ (P c)) m (χ.colour i) • re2c x' ∧ ∀ l : P c, p l.1 (re2c x) = p' c l (re2c x')

section Pts

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ') {p : B → (B → ℂ) → ℂ} (hp : PNorm cs χ m (uM Φ') p)

include hM hst hm2 hH hp in
/-- the points of `e C` in the fan -/
theorem pt_symm (σ : Bool) {x : B → ℝ} (hx : x ∈ oCh M) : ∃ ξ : B → ℝ, (∀ l, 0 < ξ l) ∧ (uM Φ').symm (zq χ m σ • re2c x) = chS χ m σ ξ ∧ ∀ l, (ξ l : ℂ) = p l (re2c x) := by
  have e1 : uM Φ' ((uM Φ').symm (re2c x)) = re2c x := Homeomorph.apply_symm_apply _ _
  have h1 : Cham M ((uM Φ').symm (re2c x)) := (cham_re hM χ hm2 hst hH _).2 ⟨x, hx, e1⟩
  refine ⟨fun l => Xc M l ((uM Φ').symm (re2c x)), h1.2, ?_, fun l => by rw [hp.val _ h1 l, e1]⟩
  rw [Homeomorph.symm_apply_eq, uM_chS hM χ hm2 hst hH, ← cham_chP hM χ h1, e1]

include hM hst hm2 hH hp in
theorem pt_uM (σ : Bool) {ξ : B → ℝ} (hξ : ∀ l, 0 < ξ l) : ∃ x ∈ oCh M, uM Φ' (chS χ m σ ξ) = zq χ m σ • re2c x ∧ ∀ l, (ξ l : ℂ) = p l (re2c x) := by
  have hX : ∀ l, Xc M l (chP M ξ) = ξ l := fun l => by
    show ip M (simpleRoot l) (∑ k, ξ k • TWM.fundW M k) = ξ l
    rw [map_sum, Finset.sum_eq_single l (fun k _ hk => by rw [map_smul, LINKM.ip_om hM χ k l, ite_eq_right hk.symm, smul_zero]) fun h => absurd (Finset.mem_univ l) h, map_smul, LINKM.ip_om hM χ l l, ite_eq_left rfl]; simp
  have h1 : Cham M (chP M ξ) := ⟨rfl, fun l => (hξ l).trans_eq (hX l).symm⟩
  obtain ⟨x, hx, e⟩ := (cham_re hM χ hm2 hst hH _).1 h1
  exact ⟨x, hx, by rw [uM_chS hM χ hm2 hst hH, e], fun l => by rw [← e, ← hp.val _ h1 l, hX]⟩

theorem fw_pr (hM : IsIrreducible M) (χ : Bicolouring cs) (i l : B) : prR M (simpleRoot l) (TWM.fundW M i : B → ℝ) = if l = i then 1 / 2 else 0 := by
  have h : (prR M (simpleRoot l) (TWM.fundW M i : B → ℝ) : ℂ) = ((F16.CoxeterMatrix.geometricForm M (simpleRoot l) (TWM.fundW M i) : ℝ) : ℂ) := by
    rw [← pr_re2c, ← cv_re2c, CLHREAL.pr_cv]
  have h' : prR M (simpleRoot l) (TWM.fundW M i : B → ℝ) = F16.CoxeterMatrix.geometricForm M (simpleRoot l) (TWM.fundW M i) := by exact_mod_cast h
  have k : ip M (simpleRoot l) (TWM.fundW M i) = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot l) (TWM.fundW M i) := rfl
  rw [LINKM.ip_om hM χ] at k
  rw [h']
  split_ifs at k ⊢ <;> linarith

include hM hst hm2 hH hp in
/-- `Ψ⁻¹(z_v)` is on the ray of `v` -/
theorem zv_symm (i : B) (σ : Bool) : ∃ ξ : B → ℝ, (∀ l, l ≠ i → ξ l = 0) ∧ 0 < ξ i ∧ (uM Φ').symm (zq χ m σ • re2c (TWM.fundW M i : B → ℝ)) = chS χ m σ ξ := by
  obtain ⟨y1, hy1⟩ := och_ne cs hM
  set wi : B → ℝ := (TWM.fundW M i : B → ℝ) with hwi
  have rc : Continuous (re2c : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hw0 : ∀ l, 0 ≤ prR M (simpleRoot l) wi := fun l => by rw [hwi, fw_pr hM χ]; split_ifs <;> norm_num
  have c1 : Tendsto (fun s : ℝ => wi + s • y1) (𝓝[>] 0) (𝓝 wi) := by
    have : Continuous fun s : ℝ => wi + s • y1 := by fun_prop
    have := this.tendsto 0; rw [zero_smul, add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have c2 : ∀ᶠ s : ℝ in 𝓝[>] 0, wi + s • y1 ∈ oCh M := by
    filter_upwards [self_mem_nhdsWithin] with s hs j
    rw [map_add, map_smul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hw0 j) (mul_pos hs (hy1 j))
  set z0 := (uM Φ').symm (re2c wi) with hz0
  have c3 : Tendsto (fun s : ℝ => (uM Φ').symm (re2c (wi + s • y1))) (𝓝[>] 0) (𝓝 z0) := (((uM Φ').symm.continuous.comp rc).tendsto wi).comp c1
  have ch : ∀ᶠ s : ℝ in 𝓝[>] 0, Cham M ((uM Φ').symm (re2c (wi + s • y1))) := c2.mono fun s hs => (cham_re hM χ hm2 hst hH _).2 ⟨_, hs, Homeomorph.apply_symm_apply _ _⟩
  have x0 : ∀ l, 0 ≤ Xc M l z0 := fun l => ge_of_tendsto (((Xc_cont l).tendsto z0).comp c3) (ch.mono fun s hs => (hs.2 l).le)
  have z2 : z0.2 = 0 := by
    have := ((continuous_snd.tendsto z0).comp c3)
    exact tendsto_nhds_unique (this.congr' (ch.mono fun s hs => hs.1)) tendsto_const_nhds
  have e0 : z0 = chP M fun l => Xc M l z0 := Prod.ext (FUSSORBAux.expand cs z0.1) z2
  have k0 : ∀ l, l ≠ i → Xc M l z0 = 0 := fun l hl => by
    have cl : re2c wi ∈ closure (tube M) := CLBOUND.re2c_cl cs χ hM hw0
    have a1 : Tendsto (fun s : ℝ => p l (re2c (wi + s • y1))) (𝓝[>] 0) (𝓝 (p l (re2c wi))) :=
      ((hp.bv l).2 _ cl).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(rc.tendsto wi).comp c1, c2.mono fun s hs => subset_closure (OBEDGE.re2c_tube.2 hs)⟩)
    rw [hp.zero l _ cl (by rw [pr_re2c, hwi, fw_pr hM χ, ite_eq_right hl, Complex.ofReal_zero])] at a1
    have a2 : Tendsto (fun s : ℝ => (Xc M l ((uM Φ').symm (re2c (wi + s • y1))) : ℂ)) (𝓝[>] 0) (𝓝 (Xc M l z0 : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp (((Xc_cont l).tendsto z0).comp c3)
    have := tendsto_nhds_unique (a2.congr' (ch.mono fun s hs => by rw [hp.val _ hs l, Homeomorph.apply_symm_apply])) a1
    exact_mod_cast this
  have ki : 0 < Xc M i z0 := by
    refine lt_of_le_of_ne (x0 i) fun h => ?_
    have h1 : z0 = 0 := by
      rw [e0]; refine Prod.ext ?_ rfl
      show ∑ l, Xc M l z0 • TWM.fundW M l = 0
      exact Finset.sum_eq_zero fun l _ => by
        by_cases hl : l = i
        · rw [hl, ← h, zero_smul]
        · rw [k0 l hl, zero_smul]
    have h2 : re2c wi = 0 := by
      have : uM Φ' z0 = re2c wi := Homeomorph.apply_symm_apply _ _
      rw [← this, h1, uM_zero χ hH]
    have h3 := pr_re2c (M := M) (simpleRoot i) wi
    rw [h2, map_zero, hwi, fw_pr hM χ, ite_eq_left rfl] at h3
    norm_num at h3
  refine ⟨_, k0, ki, ?_⟩
  rw [Homeomorph.symm_apply_eq, uM_chS hM χ hm2 hst hH, ← e0, hz0, Homeomorph.apply_symm_apply]

end Pts

section Id

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

variable (hL : LABELS cs χ st m i P s' κ τ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ') {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} (hΦ : ∀ c, IsHolForm (pcs cs (P c)) (pchi χ (P c)) (s' c) m (Φ c))

local notation "pzz" => pz hM χ hm2 hst hP hs hF hW 1

include hL in
theorem pzz_chS {x : B → ℝ} (hx : ∀ l, 0 ≤ x l) (hi : 0 < x i) (c : Fin r) : pzz c (chS χ m (χ.colour i) x) = chS (pchi χ (P c)) m (χ.colour i) fun l : P c => x l.1 := by
  have hm : 1 ≤ m := by omega
  have n1 : (if χ.colour i = true then (m + 1) / 2 else 0) ≤ if χ.colour i = true then m else (m + 1) / 2 := by split_ifs <;> omega
  have n2 : (if χ.colour i = true then m else (m + 1) / 2) ≤ m := by split_ifs <;> omega
  have n3 : if χ.colour i = true then (if χ.colour i = true then m else (m + 1) / 2) = m else (if χ.colour i = true then (m + 1) / 2 else 0) = 0 := by split_ifs <;> rfl
  have pA : ∀ l, 0 ≤ cA χ m (χ.colour i) x l := fun l => by unfold cA; split_ifs; exacts [le_rfl, hx l]
  have pB : ∀ l, 0 ≤ cB χ m (χ.colour i) x l := fun l => by unfold cB; split_ifs; exacts [hx l, le_rfl]
  have pi : 0 < cA χ m (χ.colour i) x i := by unfold cA; simp [hi]
  have e0 : chS χ m (χ.colour i) x = _ := (chS_phv χ m (χ.colour i) x).trans (ray_sum hM χ hm hst (χ.colour i) x)
  rw [e0, (pz_vp hM χ hm2 hst hP hs hL hF hW n1 n2 n3 _ _ pA pB pi c).2, (chS_phv (pchi χ (P c)) m (χ.colour i) _).trans (ray_sum (hP.irr c) (pchi χ (P c)) hm (hs c) (χ.colour i) _)]
  rfl

/-- the projection in the coordinates of the period maps: `P̃_v ∘ Ψ⁻¹` -/
noncomputable def Gp (Φ' : VC cs ≃ₜ VC cs) (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (c : Fin r) (x : B → ℂ) : P c → ℂ := uM (Φ c) (pzz c ((uM Φ').symm x))

theorem Gp_cont {x : B → ℂ} (hx : (uM Φ').symm x ∈ StV cs χ st m i) (c : Fin r) : ContinuousAt (Gp hM χ hm2 hst hP hs hF hW Φ' Φ c) x := by
  have h1 : ContinuousAt (pzz c) ((uM Φ').symm x) := (pz_cont hM χ hm2 hst hP hs hF hW 1 c).continuousAt (pos_near hM χ hm2 hst hx)
  exact (uM (Φ c)).continuous.continuousAt.comp (ContinuousAt.comp (g := pzz c) h1 (uM Φ').symm.continuous.continuousAt)

include hH hΦ in
/-- near a regular point `x` a map `Q` with `Q x = P̃_v Ψ⁻¹ x` is equal to `P̃_v Ψ⁻¹` if the flat coordinates of both are equal; these flat coordinates are solutions of `W` -/
theorem glue0 (c : Fin r) {x : B → ℂ} (hr : ∀ b ∈ RR cs, pr M b x ≠ 0) (hx : (uM Φ').symm x ∈ StV cs χ st m i) {Q : (B → ℂ) → P c → ℂ} (hQ : ContinuousAt Q x) (e0 : Q x = Gp hM χ hm2 hst hP hs hF hW Φ' Φ c x)
    (hs' : ∀ f, IsSolm (pcs cs (P c)) (pchi χ (P c)) m f (Q x) → IsSolm cs χ m (fun y => f (Q y)) x) :
    ∃ f : P c → (P c → ℂ) → ℂ, (∀ k, IsSolm cs χ m (fun y => f k (Q y)) x) ∧ (∀ k, IsSolm cs χ m (fun y => f k (Gp hM χ hm2 hst hP hs hF hW Φ' Φ c y)) x) ∧
      ((∀ k, (fun y => f k (Q y)) =ᶠ[𝓝 x] fun y => f k (Gp hM χ hm2 hst hP hs hF hW Φ' Φ c y)) → Q =ᶠ[𝓝 x] Gp hM χ hm2 hst hP hs hF hW Φ' Φ c) := by
  set z := (uM Φ').symm x with hz
  have zr : ¬ OnMir cs z := (off_reg hM χ hm2 hst hH x).2 fun b => hr b.1 b.2
  have qr : ¬ OnMir (pcs cs (P c)) (pzz c z) := fun h => zr ((mir_pz hM χ hm2 hst hP hs hF hW hx).2 ⟨c, h⟩)
  obtain ⟨c', hc', -⟩ := ch_ex (hP.irr c) (pchi χ (P c)) hm2 (hs c) qr
  have fl : ∀ k, Fl (pchi χ (P c)) (s' c) m (pzz c z) fun z => c' z k := fun k => fl_congr (ch_fl hc' hc'.src (Pi.single k 1)) (Eventually.of_forall fun z => by
    show c' z k = ∑ i, (((Pi.single k 1 : P c → ℝ) i : ℝ) : ℂ) * c' z i
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) fun h => absurd (Finset.mem_univ k) h, Pi.single_eq_same]; simp)
  have ezx : uM Φ' z = x := Homeomorph.apply_symm_apply _ _
  refine ⟨fun k w => c' ((uM (Φ c)).symm w) k, fun k => hs' (fun w => c' ((uM (Φ c)).symm w) k) ?_, fun k => ?_, fun h => ?_⟩
  · rw [e0]; exact fl_sol (hP.irr c) (pchi χ (P c)) hm2 (hs c) (hΦ c) qr (fl k)
  · have := fl_sol hM χ hm2 hst hH zr (fl_pull hM χ hm2 hst hP hs hF hW hx c (fl k))
    rw [ezx] at this
    refine SOLM.isSol_congr cs χ m (Eventually.of_forall fun y => ?_) this
    show c' (pzz c ((uM Φ').symm y)) k = c' ((uM (Φ c)).symm (uM (Φ c) (pzz c ((uM Φ').symm y)))) k
    rw [Homeomorph.symm_apply_apply]
  · have cG := Gp_cont hM χ hm2 hst hP hs hF hW (Φ' := Φ') (Φ := Φ) hx c
    have cs' : ContinuousAt (uM (Φ c)).symm (Gp hM χ hm2 hst hP hs hF hW Φ' Φ c x) := (uM (Φ c)).symm.continuous.continuousAt
    have eG : (uM (Φ c)).symm (Gp hM χ hm2 hst hP hs hF hW Φ' Φ c x) = pzz c z := Homeomorph.symm_apply_apply _ _
    have hsrc : c'.source ∈ 𝓝 ((uM (Φ c)).symm (Gp hM χ hm2 hst hP hs hF hW Φ' Φ c x)) := by rw [eG]; exact c'.open_source.mem_nhds hc'.src
    have n1 := cG.eventually (cs'.eventually hsrc)
    have n2 := hQ.eventually (by rw [e0]; exact cs'.eventually hsrc)
    filter_upwards [n1, n2, eventually_all.2 h] with y a b d
    exact (uM (Φ c)).symm.injective (c'.injOn b a (funext d))

include hL hH hΦ in
/-- on `C^j` near `z_v`: `P = P̃_v Ψ⁻¹` -/
theorem val_C {p : B → (B → ℂ) → ℂ} (hp : PNorm cs χ m (uM Φ') p) {p' : ∀ c, P c → (P c → ℂ) → ℂ} (hp' : ∀ c, PNorm (pcs cs (P c)) (pchi χ (P c)) m (uM (Φ c)) (p' c)) {x : B → ℝ} (hx : x ∈ oCh M) (c : Fin r) {x' : P c → ℝ} (hx' : x' ∈ oCh (F13.restrictMatrix M (P c)))
    (e : ∀ l : P c, p l.1 (re2c x) = p' c l (re2c x')) : Gp hM χ hm2 hst hP hs hF hW Φ' Φ c (zq χ m (χ.colour i) • re2c x) = zq (pchi χ (P c)) m (χ.colour i) • re2c x' := by
  obtain ⟨ξ, h1, h2, h3⟩ := pt_symm hM χ hm2 hst hH hp (χ.colour i) hx
  obtain ⟨ξ', k1, k2, k3⟩ := pt_symm (hP.irr c) (pchi χ (P c)) hm2 (hs c) (hΦ c) (hp' c) (χ.colour i) hx'
  have e2 : (fun l : P c => ξ l.1) = ξ' := funext fun l => by
    have : (ξ l.1 : ℂ) = ξ' l := by rw [h3, k3, e]
    exact_mod_cast this
  unfold Gp
  rw [h2, pzz_chS hM χ hm2 hst hP hs hL hF hW (fun l => (h1 l).le) (h1 i) c, e2, ← k2, Homeomorph.apply_symm_apply]

include hL hH hΦ in
/-- **`P = P̃_v ∘ Ψ⁻¹` near `z_v`** -/
theorem idK {p : B → (B → ℂ) → ℂ} (hp : PNorm cs χ m (uM Φ') p) {p' : ∀ c, P c → (P c → ℂ) → ℂ} (hp' : ∀ c, PNorm (pcs cs (P c)) (pchi χ (P c)) m (uM (Φ c)) (p' c)) {t : Fin r → ℂ} {P0 : ∀ c, (B → ℂ) → P c → ℂ} (hQ : IsPc cs χ m i P p p' t P0) :
    ∀ᶠ x in 𝓝 (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)), (uM Φ').symm x ∈ StV cs χ st m i ∧ ∀ c, P0 c x = Gp hM χ hm2 hst hP hs hF hW Φ' Φ c x := by
  classical
  set e := zq χ m (χ.colour i) with he
  have he0 : e ≠ 0 := zq_ne χ _
  set wi : B → ℝ := (TWM.fundW M i : B → ℝ) with hwi
  have rc : Continuous (re2c : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hstar : ∀ᶠ x in 𝓝 (e • re2c wi), (uM Φ').symm x ∈ StV cs χ st m i := by
    obtain ⟨ξ, k0, ki, hz⟩ := zv_symm hM χ hm2 hst hH hp i (χ.colour i)
    obtain ⟨D, -, -, hD⟩ := chS_st hM χ hm2 hst i
    have h1 := (hD ξ fun l => by by_cases h : l = i; exacts [h ▸ ki.le, (k0 l h).ge]).2.2 ki
    rw [← hz] at h1
    exact (uM Φ').symm.continuous.continuousAt.eventually ((isOpen_lt continuous_const ((crd_all hM χ hm2 hst).1 _)).mem_nhds h1)
  suffices H : ∀ c, ∀ᶠ x in 𝓝 (e • re2c wi), P0 c x = Gp hM χ hm2 hst hP hs hF hW Φ' Φ c x by
    filter_upwards [hstar, eventually_all.2 H] with x a b using ⟨a, b⟩
  intro c
  obtain ⟨r0, hr0, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hstar.and ((hQ.loc c).an.eventually_analyticAt.and (hQ.loc c).sol))
  have cG : ∀ x ∈ Metric.ball (e • re2c wi) r0, ContinuousAt (Gp hM χ hm2 hst hP hs hF hW Φ' Φ c) x := fun x hx => Gp_cont hM χ hm2 hst hP hs hF hW (hb x hx).1 c
  have cQ : ∀ x ∈ Metric.ball (e • re2c wi) r0, ContinuousAt (P0 c) x := fun x hx => (hb x hx).2.1.continuousAt
  have gt := BOUNDM.good_tube cs χ m hM
  have hreg : ∀ x ∈ tube M, ∀ b ∈ RR cs, pr M b (e • x) ≠ 0 := fun x hx b hb' => by
    rw [map_smul, smul_eq_mul]; exact mul_ne_zero he0 (Z3Flat.nm_iff.1 gt.2.2.1 x hx b ((CLSOL.mem_RR cs).1 hb'))
  obtain ⟨x1, ⟨⟨a1, a2⟩, a3⟩⟩ : ∃ x1 : B → ℝ, (x1 ∈ oCh M ∧ e • re2c x1 ∈ Metric.ball (e • re2c wi) r0) ∧ ∀ᶠ x in 𝓝 x1, x ∈ oCh M → P0 c (e • re2c x) = Gp hM χ hm2 hst hP hs hF hW Φ' Φ c (e • re2c x) := by
    obtain ⟨y1, hy1⟩ := och_ne cs hM
    have hw0 : ∀ l, 0 ≤ prR M (simpleRoot l) wi := fun l => by rw [hwi, fw_pr hM χ]; split_ifs <;> norm_num
    have c1 : Tendsto (fun s : ℝ => wi + s • y1) (𝓝[>] 0) (𝓝 wi) := by
      have : Continuous fun s : ℝ => wi + s • y1 := by fun_prop
      have := this.tendsto 0; rw [zero_smul, add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have c2 : ∀ᶠ s : ℝ in 𝓝[>] 0, wi + s • y1 ∈ oCh M := by
      filter_upwards [self_mem_nhdsWithin] with s hs j
      rw [map_add, map_smul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (hw0 j) (mul_pos hs (hy1 j))
    have c3 : ∀ᶠ x in 𝓝 wi, e • re2c x ∈ Metric.ball (e • re2c wi) r0 := ((rc.const_smul e).continuousAt (x := wi)).eventually (Metric.ball_mem_nhds _ hr0)
    have c4 : ∀ᶠ x in 𝓝 wi, x ∈ oCh M → P0 c (e • re2c x) = Gp hM χ hm2 hst hP hs hF hW Φ' Φ c (e • re2c x) := by
      filter_upwards [hQ.val] with x h hx
      obtain ⟨x', h1, h2, h3⟩ := h hx c
      rw [h2, val_C hM χ hm2 hst hP hs hL hF hW hH hΦ hp hp' hx c h1 h3]
    obtain ⟨s, ⟨s1, s2⟩, s3⟩ := ((c2.and (c1.eventually c3)).and (c1.eventually c4.eventually_nhds)).exists
    exact ⟨_, ⟨s1, s2⟩, s3⟩
  have hoO : IsOpen (oCh M) := by
    have : oCh M = re2c ⁻¹' tube M := by ext y; exact OBEDGE.re2c_tube.symm
    rw [this]; exact gt.1.preimage rc
  have t1 := OBEDGE.re2c_tube.2 a1
  have start : P0 c =ᶠ[𝓝 (e • re2c x1)] Gp hM χ hm2 hst hP hs hF hW Φ' Φ c := by
    obtain ⟨f, f1, f2, f3⟩ := glue0 hM χ hm2 hst hP hs hF hW hH hΦ c (hreg _ t1) (hb _ a2).1 (cQ _ a2) (a3.self_of_nhds a1) ((hb _ a2).2.2 (hreg _ t1))
    refine f3 fun k => ?_
    have h1 := real_id χ (ENDSM.sol_scale (cs := cs) (χ := χ) (m := m) e (f1 k)) (ENDSM.sol_scale (cs := cs) (χ := χ) (m := m) e (f2 k)) (fun b hb' => Z3Flat.nm_iff.1 gt.2.2.1 _ t1 b hb') (by
      filter_upwards [a3, hoO.mem_nhds a1] with x b1 b2; rw [b1 b2])
    have h2 : Tendsto (fun x : B → ℂ => e⁻¹ • x) (𝓝 (e • re2c x1)) (𝓝 (re2c x1)) := by
      have : Continuous fun x : B → ℂ => e⁻¹ • x := continuous_const_smul _
      have := this.tendsto (e • re2c x1); rwa [smul_smul, inv_mul_cancel₀ he0, one_smul] at this
    filter_upwards [h2.eventually h1] with x hx
    rwa [smul_smul, mul_inv_cancel₀ he0, one_smul] at hx
  have all := RAYM.const_on (ball_reg cs (e • re2c wi) r0) (p := fun x => P0 c =ᶠ[𝓝 x] Gp hM χ hm2 hst hP hs hF hW Φ' Φ c) (fun x hx => ?_) ⟨a2, hreg _ t1⟩ start
  · have hd : Dense {v : B → ℂ | ∀ b ∈ RR cs, pr M b v ≠ 0} := NFEXP.dense_reg (RR cs) (fun b => pr M b) fun b hb' h => by
      have := CLSOL.one_RR cs hb'
      have h2 : pr M b (cv b) = 1 := by rw [CLHREAL.pr_cv, this, Complex.ofReal_one]
      rw [h] at h2; exact zero_ne_one h2
    filter_upwards [Metric.ball_mem_nhds _ hr0] with x hx
    by_contra hne
    have h1 : ∀ᶠ y in 𝓝 x, P0 c y ≠ Gp hM χ hm2 hst hP hs hF hW Φ' Φ c y := ((cQ x hx).ne_iff_eventually_ne (cG x hx)).1 hne
    obtain ⟨y, ⟨y1, y2⟩, y3⟩ := mem_closure_iff_nhds.1 (hd x) _ (inter_mem h1 (Metric.isOpen_ball.mem_nhds hx))
    exact y1 (all y ⟨y2, y3⟩).self_of_nhds
  · obtain ⟨hx1, hx2⟩ := hx
    refine mem_nhdsWithin_of_mem_nhds ?_
    by_cases hpx : P0 c =ᶠ[𝓝 x] Gp hM χ hm2 hst hP hs hF hW Φ' Φ c
    · filter_upwards [hpx.eventually_nhds] with y hy
      exact ⟨fun _ => hpx, fun _ => hy⟩
    by_cases h0 : P0 c x = Gp hM χ hm2 hst hP hs hF hW Φ' Φ c x
    · obtain ⟨f, f1, f2, f3⟩ := glue0 hM χ hm2 hst hP hs hF hW hH hΦ c hx2 (hb _ hx1).1 (cQ _ hx1) h0 ((hb _ hx1).2.2 hx2)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun k => (f1 k).1.eventually_analyticAt.and (f2 k).1.eventually_analyticAt)
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
      exact ⟨fun h => f3 fun k => (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (fun z hz => (hball z hz k).1) (fun z hz => (hball z hz k).2) (convex_ball _ _).isPreconnected hy (h.mono fun z hz => congrArg (f k) hz)).eventuallyEq_of_mem (Metric.ball_mem_nhds x hδ), fun h => absurd h hpx⟩
    · filter_upwards [((cQ x hx1).ne_iff_eventually_ne (cG x hx1)).1 h0] with y hy
      exact ⟨fun h => absurd h.self_of_nhds hy, fun h => absurd h.self_of_nhds h0⟩

end Id

end PLZ5
