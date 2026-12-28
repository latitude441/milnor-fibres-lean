/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.RealGerm

/-!
# The function `q_j` and the flat coordinate at a vertex of the chamber facet

HAND PROOF. `pj` is the basis function `p_i` of the flat functions, in the coordinate `e⁻¹ uM(z)` with the scalar `e` that belongs to the colour of `i`. (1) `pj_chS`: at the point of the chamber `C^j` with the coordinates `ξ` its value is `ξ_i`, by the normalization of `p_i`. (2) `pj_fl1`: near the vertex point `z_v` and inside the tube, `pj` is a real flat function with the coefficient 1 at `Q_v`. This holds at points of `C^j` near `z_v`, because there the real flat germ with the same values has this property (`germ_C`) and two real flat germs that agree
on `C^j` are equal. The property is open and closed along the tube (`fl1_prop`), and the part of the tube in a small ball is convex, so it holds on all of this part. (3) `fib_id`: on the part of the star over the chamber `C'^j` of the link, `pj` and `Q_v^A = y + i t_A` have the same coefficient at `Q_v`; so their difference depends only on the projections to the components. On `C^j` it is 0 by (1). The points of the part near `z_v` that project to the same point of `C'^j` are in the tube, so the difference is 0 there also.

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

section Fib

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

variable {p : B → (B → ℂ) → ℂ} (hp : PNorm cs χ m (uM Φ') p) {p' : ∀ c, P c → (P c → ℂ) → ℂ} (hp' : ∀ c, PNorm (pcs cs (P c)) (pchi χ (P c)) m (uM (Φ c)) (p' c))

/-- the function `q_j` with its branch on the tube of `C^j`, on the fan: `p_j (e⁻¹ Ψ z)` -/
noncomputable def pj (χ : Bicolouring cs) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) (p : B → (B → ℂ) → ℂ) (i : B) (z : (B →₀ ℝ) × (B →₀ ℝ)) : ℂ := p i ((zq χ m (χ.colour i))⁻¹ • uM Φ' z)

include hM hst hm2 hH hp in
theorem pj_chS {ξ : B → ℝ} (hξ : ∀ l, 0 < ξ l) : pj χ m Φ' p i (chS χ m (χ.colour i) ξ) = ξ i := by
  obtain ⟨x, hx, e1, e2⟩ := pt_uM hM χ hm2 hst hH hp (χ.colour i) hξ
  unfold pj; rw [e1, smul_smul, inv_mul_cancel₀ (zq_ne χ _), one_smul, e2]

include hP hs hL hF hW hH hp in
/-- the branch of `q_j` near `z_v` in the tube of `C^j` is a real flat function with the coefficient 1 at `Q_v` -/
theorem pj_fl1 (D : FibD cs χ st m i (fun z c => pzz c z) y S ta) : ∀ᶠ x in 𝓝 (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)), (zq χ m (χ.colour i))⁻¹ • x ∈ tube M → (uM Φ').symm x ∈ StV cs χ st m i ∧ Fl1 χ st m (fun z c => pzz c z) y ((uM Φ').symm x) (pj χ m Φ' p i) := by
  set e := zq χ m (χ.colour i) with he
  have he0 : e ≠ 0 := zq_ne χ _
  set wi : B → ℝ := (TWM.fundW M i : B → ℝ) with hwi
  have hstar : ∀ᶠ x in 𝓝 (e • re2c wi), (uM Φ').symm x ∈ StV cs χ st m i := by
    obtain ⟨ξ, k0, ki, hz⟩ := zv_symm hM χ hm2 hst hH hp i (χ.colour i)
    obtain ⟨D', -, -, hD⟩ := chS_st hM χ hm2 hst i
    have h1 := (hD ξ fun l => by by_cases h : l = i; exacts [h ▸ ki.le, (k0 l h).ge]).2.2 ki
    rw [← hz] at h1
    exact (uM Φ').symm.continuous.continuousAt.eventually (D.op.mem_nhds h1)
  have hstar' : ∀ᶠ w in 𝓝 (re2c wi), (uM Φ').symm (e • w) ∈ StV cs χ st m i := ((continuous_const_smul e).tendsto (re2c wi)).eventually hstar
  obtain ⟨r0, hr0, hb⟩ := Metric.eventually_nhds_iff_ball.1 hstar'
  have gt := BOUNDM.good_tube cs χ m hM
  obtain ⟨x1, a1, a2⟩ := (near_wi cs hM χ i (re2c_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (re2c wi) hr0))).exists
  have start : Fl1 χ st m (fun z c => pzz c z) y ((uM Φ').symm (e • re2c x1)) (pj χ m Φ' p i) := by
    obtain ⟨ξ, h1, h2, h3⟩ := pt_symm hM χ hm2 hst hH hp (χ.colour i) a1
    obtain ⟨g, g1, g2, -⟩ := germ_C hM χ hm2 hst hP hs hL hF hW hH hp D h1
    rw [h2]
    refine fl1_congr g1 (real_germ hM χ hm2 hst hH hp (χ.colour i) h1 (fun x hx e1 => ⟨?_, ?_⟩) ?_)
    · refine SOLM.isSol_congr cs χ m (Eventually.of_forall fun w => ?_) ((hp.bv i).1 _ (OBEDGE.re2c_tube.2 hx))
      show p i w = p i (e⁻¹ • uM Φ' ((uM Φ').symm (e • w)))
      rw [Homeomorph.apply_symm_apply, smul_smul, inv_mul_cancel₀ he0, one_smul]
    · refine fl_solE hM χ hm2 hst hH he0 (OBEDGE.re2c_tube.2 hx) ?_
      rw [← e1, Homeomorph.symm_apply_apply]; exact g1.1
    · filter_upwards [g2] with ξ' b1 b2
      rw [b1 b2, pj_chS hM χ hm2 hst hH hp b2]
  have all := RAYM.const_on (S := tube M ∩ Metric.ball (re2c wi) r0) (gt.2.1.inter (convex_ball _ _)).isPreconnected (p := fun w => Fl1 χ st m (fun z c => pzz c z) y ((uM Φ').symm (e • w)) (pj χ m Φ' p i))
    (fun w hw => mem_nhdsWithin_of_mem_nhds (fl1_prop hM χ hm2 hst hP hs hF hW hH D he0 hw.1 (hb w hw.2) ((hp.bv i).1 w hw.1).1)) ⟨OBEDGE.re2c_tube.2 a1, a2⟩ start
  have h5 : ∀ᶠ x in 𝓝 (e • re2c wi), e⁻¹ • x ∈ Metric.ball (re2c wi) r0 := (sm_tend he0 (re2c wi)).eventually (Metric.ball_mem_nhds _ hr0)
  filter_upwards [hstar, h5] with x c1 c2 c3
  refine ⟨c1, ?_⟩
  have := all _ ⟨c3, c2⟩
  rwa [smul_smul, mul_inv_cancel₀ he0, one_smul] at this

include hP hs hL hF hW hH hΦ hp hp' in
/-- **`q_j = Q^A_v` on the part of the star over `C'^j`**, near `z_v`; `A` is the facet of `C^j` -/
theorem fib_id (D : FibD cs χ st m i (fun z c => pzz c z) y S ta) {t : Fin r → ℂ} {P0 : ∀ c, (B → ℂ) → P c → ℂ} (hQ : IsPc cs χ m i P p p' t P0) :
    ∃ A, (∀ ξ : B → ℝ, (∀ l, 0 < ξ l) → chS χ m (χ.colour i) ξ ∈ StV cs χ st m i ∧ y (chS χ m (χ.colour i) ξ) + Complex.I * ta A (fun c => pzz c (chS χ m (χ.colour i) ξ)) = ξ i) ∧
    ∀ᶠ x in 𝓝 (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)), (∀ c, ∃ x' ∈ oCh (F13.restrictMatrix M (P c)), P0 c x = zq (pchi χ (P c)) m (χ.colour i) • re2c x') →
      (zq χ m (χ.colour i))⁻¹ • x ∈ tube M ∧ pj χ m Φ' p i ((uM Φ').symm x) = y ((uM Φ').symm x) + Complex.I * ta A (fun c => pzz c ((uM Φ').symm x)) := by
  classical
  have hF1 := pj_fl1 hM χ hm2 hst hP hs hL hF hW hH hp D
  have hK := idK hM χ hm2 hst hP hs hL hF hW hH hΦ hp hp' hQ
  have hT := tube_of hM χ hP hQ
  obtain ⟨ξv, k0, ki, hz⟩ := zv_symm hM χ hm2 hst hH hp i (χ.colour i)
  obtain ⟨D', d1, d2, d3⟩ := chS_st hM χ hm2 hst i
  set e := zq χ m (χ.colour i) with he
  have he0 : e ≠ 0 := zq_ne χ _
  set wi : B → ℝ := (TWM.fundW M i : B → ℝ) with hwi
  set zv := (uM Φ').symm (e • re2c wi) with hzv
  have ev : uM Φ' zv = e • re2c wi := Homeomorph.apply_symm_apply _ _
  have hyA : ∀ ξ : B → ℝ, (∀ l, 0 ≤ ξ l) → 0 < ξ i → chS χ m (χ.colour i) ξ ∈ StV cs χ st m i ∧ y (chS χ m (χ.colour i) ξ) + Complex.I * ta (vs D') (fun c => pzz c (chS χ m (χ.colour i) ξ)) = ξ i := fun ξ h1 h2 => by
    obtain ⟨q1, q2, q3⟩ := d3 ξ h1
    exact ⟨q3 h2, by rw [← q2, (D.yq _ (q3 h2) _ q1).2]⟩
  refine ⟨vs D', fun ξ h => hyA ξ (fun l => (h l).le) (h i), ?_⟩
  obtain ⟨v1, v2⟩ := hyA ξv (fun l => by by_cases h : l = i; exacts [h ▸ ki.le, (k0 l h).ge]) ki
  rw [← hz] at v1 v2
  have good : ∀ᶠ z in 𝓝 zv, (((e⁻¹ • uM Φ' z ∈ tube M → z ∈ StV cs χ st m i ∧ Fl1 χ st m (fun z c => pzz c z) y z (pj χ m Φ' p i)) ∧ (z ∈ StV cs χ st m i ∧ ∀ c, P0 c (uM Φ' z) = uM (Φ c) (pzz c z))) ∧
      ((∀ c, ∃ x' ∈ oCh (F13.restrictMatrix M (P c)), P0 c (uM Φ' z) = zq (pchi χ (P c)) m (χ.colour i) • re2c x') → e⁻¹ • uM Φ' z ∈ tube M)) := by
    have c0 : Tendsto (uM Φ') (𝓝 zv) (𝓝 (e • re2c wi)) := by have := (uM Φ').continuous.tendsto zv; rwa [ev] at this
    filter_upwards [c0.eventually ((hF1.and hK).and hT)] with z hz'
    have ez : (uM Φ').symm (uM Φ' z) = z := Homeomorph.symm_apply_apply _ _
    obtain ⟨⟨a, b⟩, d⟩ := hz'
    rw [ez] at a b
    refine ⟨⟨a, b.1, fun c => ?_⟩, d⟩
    rw [b.2 c]; unfold Gp; rw [ez]
  have ho : IsOpen {q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ | 0 < q.2.re} := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  set q0 : ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ) := fun c => pzz c zv with hq0
  have hq2 : ((q0, y zv) : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ) ∈ {q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ | 0 < q.2.re} := D.yre zv v1
  have hS : Tendsto S (𝓝 (q0, y zv)) (𝓝 zv) := by
    have := (D.Sc.continuousAt (ho.mem_nhds hq2)).tendsto
    rwa [D.Si zv v1] at this
  have h1 := (hS.eventually good).and (ho.mem_nhds hq2)
  rw [nhds_prod_eq] at h1
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hb
  have cp : Tendsto (fun z => fun c => pzz c z) (𝓝 zv) (𝓝 q0) := (D.pc.continuousAt (D.ne v1)).tendsto
  have cy : Tendsto y (𝓝 zv) (𝓝 (y zv)) := (D.yc.continuousAt (D.ne v1)).tendsto
  have ct : Tendsto (fun q => (ξv i : ℂ) - Complex.I * ta (vs D') q) (𝓝 q0) (𝓝 (y zv)) := by
    have a : Continuous fun q => (ξv i : ℂ) - Complex.I * ta (vs D') q := continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp (D.tc _)))
    have b := a.tendsto q0
    rwa [show (ξv i : ℂ) - Complex.I * ta (vs D') q0 = y zv by rw [← v2]; ring] at b
  have fin : ∀ᶠ z in 𝓝 zv, (∀ c, ∃ x' ∈ oCh (F13.restrictMatrix M (P c)), P0 c (uM Φ' z) = zq (pchi χ (P c)) m (χ.colour i) • re2c x') →
      e⁻¹ • uM Φ' z ∈ tube M ∧ pj χ m Φ' p i z = y z + Complex.I * ta (vs D') (fun c => pzz c z) := by
    filter_upwards [good, cp.eventually ha, cy.eventually (Metric.ball_mem_nhds _ hδ), cp.eventually (ct.eventually (Metric.ball_mem_nhds _ hδ))] with z b1 b2 b3 b4 hz'
    refine ⟨b1.2 hz', ?_⟩
    set q : ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ) := fun c => pzz c z with hq
    have fb : ∀ b ∈ Metric.ball (y zv) δ, S (q, b) ∈ StV cs χ st m i ∧ (fun c => pzz c (S (q, b))) = q ∧ y (S (q, b)) = b ∧ Fl1 χ st m (fun z c => pzz c z) y (S (q, b)) (pj χ m Φ' p i) := fun b hb' => by
      obtain ⟨g1, g2⟩ := hab b2 (hball b hb')
      obtain ⟨s1, s2, s3⟩ := D.Ss (q, b) g2
      refine ⟨s1, s2, s3, (g1.1.1 (g1.2 fun c => ?_)).2⟩
      obtain ⟨x', c1, c2⟩ := hz' c
      refine ⟨x', c1, ?_⟩
      rw [g1.1.2.2 c, show pzz c (S (q, b)) = pzz c z from congrFun s2 c, ← b1.1.2.2 c, c2]
    have cst := RAYM.const_on (S := Metric.ball (y zv) δ) (convex_ball _ _).isPreconnected (p := fun b => pj χ m Φ' p i (S (q, b)) - b = pj χ m Φ' p i (S (q, y z)) - y z) (fun b hb' => ?_) b3 rfl
    ·
      have hq' : ∀ c, ∃ ξ' : P c → ℝ, (∀ l, 0 < ξ' l) ∧ q c = chS (pchi χ (P c)) m (χ.colour i) ξ' := fun c => by
        obtain ⟨x', c1, c2⟩ := hz' c
        obtain ⟨ξ', e1, e2, -⟩ := pt_symm (hP.irr c) (pchi χ (P c)) hm2 (hs c) (hΦ c) (hp' c) (χ.colour i) c1
        refine ⟨ξ', e1, ?_⟩
        rw [← e2, ← c2, b1.1.2.2 c, Homeomorph.symm_apply_apply]
      choose ξ' x1 x2 using hq'
      let ξ2 : B → ℝ := fun l => if h : ∃ c, l ∈ P c then ξ' h.choose ⟨l, h.choose_spec⟩ else ξv i
      have y1 : ∀ c (l : P c), ξ2 l.1 = ξ' c l := fun c l => by
        have h : ∃ c, l.1 ∈ P c := ⟨c, l.2⟩
        have h2 : h.choose = c := by
          by_contra hne
          exact Set.disjoint_left.1 (hP.disj _ _ hne) h.choose_spec l.2
        have h3 : ∀ c' (hc' : l.1 ∈ P c'), c' = c → ξ' c' ⟨l.1, hc'⟩ = ξ' c l := by rintro c' hc' rfl; rfl
        show (if h : ∃ c, l.1 ∈ P c then ξ' h.choose ⟨l.1, h.choose_spec⟩ else ξv i) = _
        rw [dif_pos h]; exact h3 _ _ h2
      have y2 : ξ2 i = ξv i := dif_neg fun ⟨c, hc⟩ => (hP.cover i).2 ⟨c, hc⟩ (Finset.mem_singleton_self i)
      have y3 : ∀ l, 0 < ξ2 l := fun l => by
        by_cases h : ∃ c, l ∈ P c
        · obtain ⟨c, hc⟩ := h; rw [y1 c ⟨l, hc⟩]; exact x1 _ _
        · rw [show ξ2 l = ξv i from dif_neg h]; exact ki
      obtain ⟨w1, w2⟩ := hyA ξ2 (fun l => (y3 l).le) (y3 i)
      have w3 : (fun c => pzz c (chS χ m (χ.colour i) ξ2)) = q := funext fun c => by
        rw [pzz_chS hM χ hm2 hst hP hs hL hF hW (fun l => (y3 l).le) (y3 i) c, x2 c]
        congr 1; exact funext fun l => y1 c l
      rw [w3, y2] at w2
      have w4 := D.Si _ w1
      rw [w3, show y (chS χ m (χ.colour i) ξ2) = (ξv i : ℂ) - Complex.I * ta (vs D') q by rw [← w2]; ring] at w4
      have w5 := cst _ b4
      rw [w4, pj_chS hM χ hm2 hst hH hp y3, y2, D.Si z b1.1.2.1] at w5
      linear_combination -w5
    · obtain ⟨s1, s2, s3, -, U, hU, s4⟩ := fb b hb'
      have hb2 : 0 < b.re := (hab b2 (hball b hb')).2
      have c1 : ContinuousAt (fun b => S (q, b)) b := ContinuousAt.comp (f := fun b : ℂ => (q, b)) (D.Sc.continuousAt (ho.mem_nhds hb2)) (continuous_const.prodMk continuous_id).continuousAt
      refine mem_nhdsWithin_of_mem_nhds ?_
      filter_upwards [c1.preimage_mem_nhds hU, Metric.isOpen_ball.mem_nhds hb'] with b' h2 h3
      obtain ⟨-, s2', s3', -⟩ := fb b' h3
      have h4 := s4 _ h2 _ (mem_of_mem_nhds hU) (s2'.trans s2.symm)
      rw [s3, s3'] at h4
      show _ = _ ↔ _ = _
      rw [h4]
  have c1 : Tendsto (uM Φ').symm (𝓝 (e • re2c wi)) (𝓝 zv) := (uM Φ').symm.continuous.tendsto _
  filter_upwards [c1.eventually fin] with x hx h
  rw [Homeomorph.apply_symm_apply] at hx
  exact hx h

end Fib

end PLZ5
