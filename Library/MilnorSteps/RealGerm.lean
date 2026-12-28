/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.BallReg

/-!
# Real flat germs near the chamber, and the coefficient 1 at a vertex

HAND PROOF. (1) `near_wi`: there are points of the open chamber arbitrarily near the ray of `ω_i`: add a small multiple of an interior point. (2) `tube_of`: near `z_v`, if the projection of `x` to the components is in the chamber `C'^j`, then `x` is in the tube `e (C + iV)`. For the root `α_i` this holds by continuity. For another simple root the coordinate of the projection is the value of the root times an analytic factor near a real number, and the sign carries over. (3) `fl1_one`: a real flat germ that is equal to `Q_v^A` on one star has the coefficient 1 at `Q_v`: move the point along the fibre of the projection; only `Q_v` changes. (4) In the
coordinate `e⁻¹ uM` a real flat germ is a solution of the system, and germs on the fan are equal exactly if they are so in this coordinate (`fl_solE`, `germ_eq`). (5) `real_germ`: two such germs with the same values on the chamber are equal: the chamber is an open part of the real points, and an analytic function that is 0 there is 0. (6) `germ_C`: at a point of `C^j` there is a flat chart whose coordinate `i` is `Q_v` on the stars near the point; it has the values `ξ_i` on `C^j` and the coefficient 1. (7) `fl1_prop`: for an analytic `f` the property to be flat with coefficient 1 is the same at a point and at all near points: write `f` in one flat chart,
and use the identity theorem.

FIDELITY. This file is a support file. It states no printed result of the paper.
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

section Tube

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem re2c_cont : Continuous (re2c : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

/-- the points of the chamber near the ray `ω_i` -/
theorem near_wi (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (i : B) {U : Set (B → ℝ)} (hU : U ∈ 𝓝 (TWM.fundW M i : B → ℝ)) : ∃ᶠ x in 𝓝 (TWM.fundW M i : B → ℝ), x ∈ oCh M ∧ x ∈ U := by
  obtain ⟨y1, hy1⟩ := och_ne cs hM
  set wi : B → ℝ := (TWM.fundW M i : B → ℝ) with hwi
  have hw0 : ∀ l, 0 ≤ prR M (simpleRoot l) wi := fun l => by rw [hwi, fw_pr hM χ]; split_ifs <;> norm_num
  have c1 : Tendsto (fun s : ℝ => wi + s • y1) (𝓝[>] 0) (𝓝 wi) := by
    have : Continuous fun s : ℝ => wi + s • y1 := by fun_prop
    have := this.tendsto 0; rw [zero_smul, add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have c2 : ∀ᶠ s : ℝ in 𝓝[>] 0, wi + s • y1 ∈ oCh M := by
    filter_upwards [self_mem_nhdsWithin] with s hs j
    rw [map_add, map_smul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hw0 j) (mul_pos hs (hy1 j))
  exact c1.frequently (c2.and (c1.eventually hU)).frequently

/-- the points near `z_v` that `P` maps into `C'^j` are in the tube `e (C + iV)` -/
theorem tube_of (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {p : B → (B → ℂ) → ℂ} {p' : ∀ c, P c → (P c → ℂ) → ℂ} {t : Fin r → ℂ} {P0 : ∀ c, (B → ℂ) → P c → ℂ} (hQ : IsPc cs χ m i P p p' t P0) :
    ∀ᶠ x in 𝓝 (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)), (∀ c, ∃ x' ∈ oCh (F13.restrictMatrix M (P c)), P0 c x = zq (pchi χ (P c)) m (χ.colour i) • re2c x') → (zq χ m (χ.colour i))⁻¹ • x ∈ tube M := by
  classical
  set e := zq χ m (χ.colour i) with he
  have he0 : e ≠ 0 := zq_ne χ _
  set wi : B → ℝ := (TWM.fundW M i : B → ℝ) with hwi
  have hl : ∀ l : B, ∀ᶠ x in 𝓝 (e • re2c wi), (∀ c, ∃ x' ∈ oCh (F13.restrictMatrix M (P c)), P0 c x = zq (pchi χ (P c)) m (χ.colour i) • re2c x') → 0 < (pr M (simpleRoot l) (e⁻¹ • x)).re := by
    intro l
    by_cases hli : l = i
    · subst hli
      have h1 : Continuous fun x : B → ℂ => (pr M (simpleRoot l) (e⁻¹ • x)).re := Complex.continuous_re.comp ((pr M (simpleRoot l)).continuous.comp (continuous_const_smul _))
      have h2 : 0 < (pr M (simpleRoot l) (e⁻¹ • e • re2c wi)).re := by
        rw [smul_smul, inv_mul_cancel₀ he0, one_smul, pr_re2c, Complex.ofReal_re, hwi, fw_pr hM χ, ite_eq_left rfl]; norm_num
      exact (h1.continuousAt.eventually (lt_mem_nhds h2)).mono fun x hx _ => hx
    · obtain ⟨c, hc⟩ := (hP.cover l).1 (by simpa using hli)
      set k : P c := ⟨l, hc⟩ with hk
      set f := zq (pchi χ (P c)) m (χ.colour i) with hf
      have hf0 : f ≠ 0 := zq_ne _ _
      have hb : simpleRoot k ∈ RR (pcs cs (P c)) := CLSOL.simple_RR (pcs cs (P c)) k
      have ee : em (P c) (simpleRoot k) = simpleRoot l := FUSSLINK.em_simple k
      have L := hQ.loc c
      have h1 : pr M (simpleRoot l) (cv (simpleRoot l)) = 1 := by rw [CLHREAL.pr_cv, CLSOL.one_RR cs (CLSOL.simple_RR cs l), Complex.ofReal_one]
      have hz0 : pr M (simpleRoot l) (e • re2c wi) = 0 := by rw [map_smul, pr_re2c, hwi, fw_pr hM χ, ite_eq_right hli]; simp
      obtain ⟨u, u1, u2, u3⟩ := div_lin (g := fun x => pr (F13.restrictMatrix M (P c)) (simpleRoot k) (P0 c x)) (l := pr M (simpleRoot l)) (v := cv (simpleRoot l))
        (((pr (F13.restrictMatrix M (P c)) (simpleRoot k)).analyticAt _).comp L.an) h1 hz0 (L.mir.mono fun x hx h => (hx _ hb).2 (by rw [ee]; exact h))
      have u4 : u (e • re2c wi) = t c := by
        rw [u2, show fderiv ℂ (fun x => pr (F13.restrictMatrix M (P c)) (simpleRoot k) (P0 c x)) (e • re2c wi) = (pr (F13.restrictMatrix M (P c)) (simpleRoot k)).comp (t c • CXV.prL cs (P c)) from ((pr (F13.restrictMatrix M (P c)) (simpleRoot k)).hasFDerivAt.comp _ L.der).fderiv]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul, CXV.prL_spec cs (P c) k, h1, smul_eq_mul, mul_one]
      set v : (B → ℂ) → ℂ := fun x => u x * e / f with hv
      have vc' : ContinuousAt v (e • re2c wi) := (u1.continuousAt.mul continuousAt_const).div_const _
      have key : ∀ᶠ x in 𝓝 wi, x ∈ oCh M → ∃ a : ℝ, 0 < a ∧ v (e • re2c x) = a := by
        have c0 : Tendsto (fun x : B → ℝ => e • re2c x) (𝓝 wi) (𝓝 (e • re2c wi)) := ((re2c_cont.const_smul e).tendsto wi)
        filter_upwards [hQ.val, c0.eventually u3] with x a1 a2 hx
        obtain ⟨x', b1, b2, -⟩ := a1 hx c
        refine ⟨prR _ (simpleRoot k) x' / prR M (simpleRoot l) x, div_pos (b1 k) (hx l), ?_⟩
        rw [b2, map_smul, map_smul, pr_re2c, pr_re2c, smul_eq_mul, smul_eq_mul] at a2
        have h5 : (prR M (simpleRoot l) x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hx l).ne'
        rw [hv]; push_cast
        rw [div_eq_div_iff hf0 h5]
        linear_combination -a2
      have vz : ∃ a : ℝ, 0 < a ∧ v (e • re2c wi) = a := by
        have c0 : ContinuousAt (fun x : B → ℝ => v (e • re2c x)) wi := ContinuousAt.comp (f := fun x : B → ℝ => e • re2c x) vc' (re2c_cont.const_smul e).continuousAt
        have cl : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_eq Complex.continuous_im continuous_const)
        have h6 : v (e • re2c wi) ∈ {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by
          by_contra hn
          obtain ⟨x, h7, h8⟩ := ((near_wi cs hM χ i key).and_eventually (c0.eventually (cl.isOpen_compl.mem_nhds hn))).exists
          obtain ⟨a, a1, a2⟩ := h7.2 h7.1
          exact h8 (by show v (e • re2c x) ∈ _; rw [a2]; exact ⟨a1.le, rfl⟩)
        have h9 : v (e • re2c wi) ≠ 0 := by
          rw [hv]; dsimp only; rw [u4]; exact div_ne_zero (mul_ne_zero L.ne he0) hf0
        refine ⟨(v (e • re2c wi)).re, lt_of_le_of_ne h6.1 fun h => h9 (Complex.ext h.symm h6.2), Complex.ext rfl (by rw [h6.2]; simp)⟩
      obtain ⟨a, a1, a2⟩ := vz
      have h10 : ∀ᶠ x in 𝓝 (e • re2c wi), 0 < (v x).re := (Complex.continuous_re.continuousAt.comp vc').eventually (lt_mem_nhds (by show 0 < (v _).re; rw [a2]; exact a1))
      filter_upwards [h10, u3] with x h11 h12 h13
      obtain ⟨x', b1, b2⟩ := h13 c
      have hvx : v x ≠ 0 := fun h => by rw [h] at h11; simp at h11
      rw [b2, map_smul, pr_re2c, smul_eq_mul] at h12
      have h14 : pr M (simpleRoot l) (e⁻¹ • x) = (prR (F13.restrictMatrix M (P c)) (simpleRoot k) x' : ℂ) * (v x)⁻¹ := by
        rw [map_smul, smul_eq_mul, eq_mul_inv_iff_mul_eq₀ hvx]
        have : e⁻¹ * pr M (simpleRoot l) x * (u x * e / f) = (pr M (simpleRoot l) x * u x) / f := by field_simp
        rw [hv]; dsimp only; rw [this, ← h12, ← hf]; field_simp
      rw [h14, Complex.re_ofReal_mul, Complex.inv_re]
      exact mul_pos (b1 k) (div_pos h11 (Complex.normSq_pos.2 hvx))
  filter_upwards [eventually_all.2 hl] with x hx h l using hx l h

end Tube

section Germ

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

variable {y : (B →₀ ℝ) × (B →₀ ℝ) → ℂ} {S : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ → (B →₀ ℝ) × (B →₀ ℝ)}

variable {ta : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) → ℝ}

theorem chS_cont (σ : Bool) : Continuous fun ξ : B → ℝ => chS χ m σ ξ := by
  have h1 : Continuous fun ξ : B → ℝ => (chP M ξ).1 := continuous_fst.comp chP_cont
  have h2 : Continuous fun ξ : B → ℝ => (chP M ξ).2 := continuous_snd.comp chP_cont
  cases σ with
  | false => exact chP_cont
  | true =>
    show Continuous fun ξ : B → ℝ => ROTCM.rotL B (-(Real.pi * m / ((m : ℝ) * χ.order + 2))) (chP M ξ)
    simp only [ROTCM.rotL_apply]
    set θ := -(Real.pi * m / ((m : ℝ) * χ.order + 2))
    exact ((continuous_const (y := Real.cos θ)).smul h1 |>.sub ((continuous_const (y := Real.sin θ)).smul h2)).prodMk (((continuous_const (y := Real.sin θ)).smul h1).add ((continuous_const (y := Real.cos θ)).smul h2))

include hP hs hF hW in
/-- a real flat germ that is `Q^A_v` on one star `St(A)` at `z₀` has the coefficient 1 -/
theorem fl1_one (D : FibD cs χ st m i (fun z c => pzz c z) y S ta) {z₀ g A} (hz : z₀ ∈ StV cs χ st m i) (hr : ¬ OnMir cs z₀) (hg : Fl χ st m z₀ g) (hA : z₀ ∈ Stc χ st m A) (h : ∀ᶠ z in 𝓝 z₀, z ∈ Stc χ st m A → g z = QU χ st m A z (vO cs χ st m i)) : Fl1 χ st m (fun z c => pzz c z) y z₀ g := by
  obtain ⟨T, hT⟩ := hg
  obtain ⟨T4, hT4, e, e0, e1, -⟩ := (flat4 hM χ hm2 hst hr).2 A hA
  have h1 : T A (vO cs χ st m i) = 1 := by
    obtain ⟨z', a1, a2, a3, a4⟩ := (D.oth hz (inter_mem h hT)).self_of_nhds
    have hA' := (D.sh z₀ hz z' a2 a3.symm A hA).1
    have k := D.dif hz a2 a3.symm hA (T A)
    rw [← hT.self_of_nhds A hA, ← a1.2 A hA', h.self_of_nhds hA, a1.1 hA', (D.yq z₀ hz A hA).2, (D.yq z' a2 A hA').2, a3] at k
    have k3 : ((T A (vO cs χ st m i) : ℂ) - 1) * (y z₀ - y z') = 0 := by linear_combination -k
    have := (mul_eq_zero.1 k3).resolve_right (sub_ne_zero.2 a4.symm)
    exact_mod_cast sub_eq_zero.1 this
  refine D.of_rep hz hT ?_ (stc_ex hM χ hm2 hst)
  filter_upwards [e.open_source.mem_nhds e0] with z hz' A' hA'
  rw [coef hM χ hm2 hst hP hs hF hW hz hT hT ((e1 z hz').2 A' hA') hA, h1]

theorem reg_tube (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {e : ℂ} (he0 : e ≠ 0) {x : B → ℂ} (hx : x ∈ tube M) : ∀ b ∈ RR cs, pr M b (e • x) ≠ 0 := fun b hb' => by
  rw [map_smul, smul_eq_mul]; exact mul_ne_zero he0 (Z3Flat.nm_iff.1 (BOUNDM.good_tube cs χ m hM).2.2.1 x hx b ((CLSOL.mem_RR cs).1 hb'))

theorem sm_tend {e : ℂ} (he0 : e ≠ 0) (x : B → ℂ) : Tendsto (fun x : B → ℂ => e⁻¹ • x) (𝓝 (e • x)) (𝓝 x) := by
  have : Continuous fun x : B → ℂ => e⁻¹ • x := continuous_const_smul _
  have := this.tendsto (e • x); rwa [smul_smul, inv_mul_cancel₀ he0, one_smul] at this

include hM hst hm2 hH in
/-- a real flat germ in the coordinate `e⁻¹ Ψ` is a solution -/
theorem fl_solE {e : ℂ} (he0 : e ≠ 0) {x : B → ℂ} (hx : x ∈ tube M) {g} (h : Fl χ st m ((uM Φ').symm (e • x)) g) : IsSolm cs χ m (fun w => g ((uM Φ').symm (e • w))) x := by
  have hr : ¬ OnMir cs ((uM Φ').symm (e • x)) := (off_reg hM χ hm2 hst hH _).2 fun b => reg_tube hM χ m he0 hx b.1 b.2
  have := fl_sol hM χ hm2 hst hH hr h
  rw [Homeomorph.apply_symm_apply] at this
  exact ENDSM.sol_scale (cs := cs) (χ := χ) (m := m) e this

include hM hst hm2 hH in
/-- two germs on the fan are equal if they are equal in the coordinate `e⁻¹ Ψ` -/
theorem germ_eq {e : ℂ} (he0 : e ≠ 0) {x : B → ℂ} {g g' : (B →₀ ℝ) × (B →₀ ℝ) → ℂ} (h : (fun w => g ((uM Φ').symm (e • w))) =ᶠ[𝓝 x] fun w => g' ((uM Φ').symm (e • w))) : g =ᶠ[𝓝 ((uM Φ').symm (e • x))] g' := by
  have h1 : Tendsto (fun z => e⁻¹ • uM Φ' z) (𝓝 ((uM Φ').symm (e • x))) (𝓝 x) := by
    have := (uM Φ').continuous.tendsto ((uM Φ').symm (e • x))
    rw [Homeomorph.apply_symm_apply] at this
    exact (sm_tend he0 x).comp this
  filter_upwards [h1.eventually h] with z hz
  rwa [smul_smul, mul_inv_cancel₀ he0, one_smul, Homeomorph.symm_apply_apply] at hz

include hM hst hm2 hH in
/-- two real flat germs at a point of `C^j` with equal values on `C^j` are equal -/
theorem real_germ {p : B → (B → ℂ) → ℂ} (hp : PNorm cs χ m (uM Φ') p) (σ : Bool) {ξ : B → ℝ} (hξ : ∀ l, 0 < ξ l) {g g' : (B →₀ ℝ) × (B →₀ ℝ) → ℂ}
    (h : ∀ x ∈ oCh M, uM Φ' (chS χ m σ ξ) = zq χ m σ • re2c x → IsSolm cs χ m (fun w => g ((uM Φ').symm (zq χ m σ • w))) (re2c x) ∧ IsSolm cs χ m (fun w => g' ((uM Φ').symm (zq χ m σ • w))) (re2c x))
    (hv : ∀ᶠ ξ' in 𝓝 ξ, (∀ l, 0 < ξ' l) → g (chS χ m σ ξ') = g' (chS χ m σ ξ')) : g =ᶠ[𝓝 (chS χ m σ ξ)] g' := by
  obtain ⟨x, hx, e1, e2⟩ := pt_uM hM χ hm2 hst hH hp σ hξ
  have e3 : chS χ m σ ξ = (uM Φ').symm (zq χ m σ • re2c x) := by rw [← e1, Homeomorph.symm_apply_apply]
  obtain ⟨h1, h2⟩ := h x hx e1
  have hoO : IsOpen (oCh M) := by
    have : oCh M = re2c ⁻¹' tube M := by ext y; exact OBEDGE.re2c_tube.symm
    rw [this]; exact (BOUNDM.good_tube cs χ m hM).1.preimage re2c_cont
  have ct : Tendsto (fun x' : B → ℝ => fun l => Xc M l ((uM Φ').symm (re2c x'))) (𝓝 x) (𝓝 ξ) := by
    have a : Continuous fun x' : B → ℝ => fun l => Xc M l ((uM Φ').symm (re2c x')) := continuous_pi fun l => (Xc_cont l).comp ((uM Φ').symm.continuous.comp re2c_cont)
    have b := a.tendsto x
    have c : (fun l => Xc M l ((uM Φ').symm (re2c x))) = ξ := funext fun l => by
      have k1 : Cham M ((uM Φ').symm (re2c x)) := (cham_re hM χ hm2 hst hH _).2 ⟨x, hx, Homeomorph.apply_symm_apply _ _⟩
      have k2 := hp.val _ k1 l
      rw [Homeomorph.apply_symm_apply, ← e2 l] at k2
      exact_mod_cast k2
    rwa [c] at b
  rw [e3]
  refine germ_eq hM χ hm2 hst hH (zq_ne χ σ) (real_id χ h1 h2 (fun b hb => Z3Flat.nm_iff.1 (BOUNDM.good_tube cs χ m hM).2.2.1 _ (OBEDGE.re2c_tube.2 hx) b hb) ?_)
  filter_upwards [hoO.mem_nhds hx, ct.eventually hv] with x' a b
  have k1 : Cham M ((uM Φ').symm (re2c x')) := (cham_re hM χ hm2 hst hH _).2 ⟨x', a, Homeomorph.apply_symm_apply _ _⟩
  have k3 : (uM Φ').symm (zq χ m σ • re2c x') = chS χ m σ fun l => Xc M l ((uM Φ').symm (re2c x')) := by
    rw [Homeomorph.symm_apply_eq, uM_chS hM χ hm2 hst hH, ← cham_chP hM χ k1, Homeomorph.apply_symm_apply]
  rw [k3]; exact b k1.2

include hP hs hL hF hW hH in
/-- **the branch of `Q_j` on `C^j`**: a real flat germ with the values `x_j` on `C^j` has the coefficient 1 at `Q_v` -/
theorem germ_C {p : B → (B → ℂ) → ℂ} (hp : PNorm cs χ m (uM Φ') p) (D : FibD cs χ st m i (fun z c => pzz c z) y S ta) {ξ : B → ℝ} (hξ : ∀ l, 0 < ξ l) : ∃ g, Fl1 χ st m (fun z c => pzz c z) y (chS χ m (χ.colour i) ξ) g ∧ (∀ᶠ ξ' in 𝓝 ξ, (∀ l, 0 < ξ' l) → g (chS χ m (χ.colour i) ξ') = ξ' i) ∧ ∀ᶠ z in 𝓝 (chS χ m (χ.colour i) ξ), ∀ ξ' : B → ℝ, (∀ l, 0 < ξ' l) → z = chS χ m (χ.colour i) ξ' → g z = ξ' i := by
  obtain ⟨D', d1, d2, d3⟩ := chS_st hM χ hm2 hst i
  obtain ⟨x, hx, e1, e2⟩ := pt_uM hM χ hm2 hst hH hp (χ.colour i) hξ
  have e3 : chS χ m (χ.colour i) ξ = (uM Φ').symm (zq χ m (χ.colour i) • re2c x) := by rw [← e1, Homeomorph.symm_apply_apply]
  have hr : ¬ OnMir cs (chS χ m (χ.colour i) ξ) := by
    rw [e3]; exact (off_reg hM χ hm2 hst hH _).2 fun b => reg_tube hM χ m (zq_ne χ _) (OBEDGE.re2c_tube.2 hx) b.1 b.2
  obtain ⟨k1, k2, k3⟩ := d3 ξ fun l => (hξ l).le
  obtain ⟨c, c1, c2, -⟩ := ch_exD hM χ hm2 hst hr d1 k1
  have fl : Fl χ st m (chS χ m (χ.colour i) ξ) fun z => c z i := fl_congr (ch_fl c1 c1.src (Pi.single i 1)) (Eventually.of_forall fun z => by
    show c z i = ∑ j, (((Pi.single i 1 : B → ℝ) j : ℝ) : ℂ) * c z j
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same]; simp)
  refine ⟨_, fl1_one hM χ hm2 hst hP hs hF hW D (k3 (hξ i)) hr fl k1 ?_, ?_, ?_⟩
  · filter_upwards [c.open_source.mem_nhds c1.src] with z hz hA
    rw [c2 z hz hA, d2]
  · have ct : Tendsto (fun ξ' : B → ℝ => chS χ m (χ.colour i) ξ') (𝓝 ξ) (𝓝 (chS χ m (χ.colour i) ξ)) := (chS_cont χ _).tendsto ξ
    filter_upwards [ct.eventually (c.open_source.mem_nhds c1.src)] with ξ' a b
    obtain ⟨q1, q2, -⟩ := d3 ξ' fun l => (b l).le
    show c _ i = _
    rw [c2 _ a q1, d2, q2]
  · filter_upwards [c.open_source.mem_nhds c1.src] with z a ξ' b e
    subst e
    obtain ⟨q1, q2, -⟩ := d3 ξ' fun l => (b l).le
    show c _ i = _
    rw [c2 _ a q1, d2, q2]

include hP hs hF hW hH in
/-- the coefficient 1 and flatness go from near regular points to a point `e w`, for a function that is analytic in the coordinate `e⁻¹ Ψ` -/
theorem fl1_prop (D : FibD cs χ st m i (fun z c => pzz c z) y S ta) {e : ℂ} (he0 : e ≠ 0) {w : B → ℂ} (hw : w ∈ tube M) (hz : (uM Φ').symm (e • w) ∈ StV cs χ st m i) {f : (B → ℂ) → ℂ} (hf : AnalyticAt ℂ f w) :
    ∀ᶠ w' in 𝓝 w, (Fl1 χ st m (fun z c => pzz c z) y ((uM Φ').symm (e • w')) (fun z => f (e⁻¹ • uM Φ' z)) ↔ Fl1 χ st m (fun z c => pzz c z) y ((uM Φ').symm (e • w)) (fun z => f (e⁻¹ • uM Φ' z))) := by
  set z := (uM Φ').symm (e • w) with hzd
  have hr : ¬ OnMir cs z := (off_reg hM χ hm2 hst hH _).2 fun b => reg_tube hM χ m he0 hw b.1 b.2
  have ct : Tendsto (fun w' : B → ℂ => (uM Φ').symm (e • w')) (𝓝 w) (𝓝 z) := ((uM Φ').symm.continuous.comp (continuous_const_smul e)).tendsto w
  have fe : ∀ w', f (e⁻¹ • uM Φ' ((uM Φ').symm (e • w'))) = f w' := fun w' => by rw [Homeomorph.apply_symm_apply, smul_smul, inv_mul_cancel₀ he0, one_smul]
  by_cases h : Fl χ st m z fun z => f (e⁻¹ • uM Φ' z)
  · exact ct.eventually (fl1_back hM χ hm2 hst hP hs hF hW D hz hr h)
  obtain ⟨c, hc, -⟩ := ch_ex hM χ hm2 hst hr
  have an : ∀ k, AnalyticAt ℂ (fun w' => c ((uM Φ').symm (e • w')) k) w := fun k => by
    have fl : Fl χ st m z fun z => c z k := fl_congr (ch_fl hc hc.src (Pi.single k 1)) (Eventually.of_forall fun z => by
      show c z k = ∑ j, (((Pi.single k 1 : B → ℝ) j : ℝ) : ℂ) * c z j
      rw [Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) fun h => absurd (Finset.mem_univ k) h, Pi.single_eq_same]; simp)
    exact (fl_solE hM χ hm2 hst hH he0 hw fl).1
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually_analyticAt.and (eventually_all.2 fun k => (an k).eventually_analyticAt))
  filter_upwards [Metric.ball_mem_nhds w hδ, ct.eventually (c.open_source.mem_nhds hc.src), ct.eventually ((off_open (cs := cs)).mem_nhds hr)] with w' h1 h2 h3
  refine ⟨fun h4 => absurd ?_ h, fun h4 => absurd h4.1 h⟩
  obtain ⟨L, hLL⟩ := fl_lin hM χ hm2 hst h3 (c := c) ⟨h2, hc.dn, hc.up⟩ h4.1
  have ct' : Tendsto (fun w' : B → ℂ => (uM Φ').symm (e • w')) (𝓝 w') (𝓝 ((uM Φ').symm (e • w'))) := ((uM Φ').symm.continuous.comp (continuous_const_smul e)).tendsto w'
  have h5 : f =ᶠ[𝓝 w'] fun w => ∑ k, (L k : ℂ) * c ((uM Φ').symm (e • w)) k := by
    filter_upwards [ct'.eventually hLL] with v hv; rw [← hv]; exact (fe v).symm
  have h6 := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (f := f) (g := fun w => ∑ k, (L k : ℂ) * c ((uM Φ').symm (e • w)) k) (fun v hv => (hb v hv).1) (fun v hv => Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul ((hb v hv).2 k)) (convex_ball w δ).isPreconnected h1 h5
  refine fl_congr (ch_fl hc hc.src L) (germ_eq hM χ hm2 hst hH he0 ?_)
  filter_upwards [Metric.ball_mem_nhds w hδ] with v hv
  rw [fe]; exact h6 hv

end Germ

end PLZ5
