/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.TotReal

/-!
# Lemma A.15

PRINTED TEXT. Lemma A.15 of "Cluster parking complexes and Milnor fibres" and the text before it: `v = [v_j; ω_j]`, `W' = W_(I - j)`, `P̃_v = Ψ' ∘ P_v`, an admissible coordinate `P` of `W` at the point `z_v` of the ray, its section `s` on a small ball `B'`, `g = q_j ∘ s`. The lemma: on `N_v = {z ∈ St(v) : P̃_v(z) ∈ B'}` the function `h = Q_j - g ∘ P̃_v`, with the branches given on `C^j`, is one-valued and `W'`-invariant on `N_v°` and extends continuously to `N_v`.

HAND PROOF. This is another proof than the print; it needs no induction and no loops. (1) Near `z_v`, `P = P̃_v ∘ Ψ⁻¹` (`idK`), so for `u ∈ N` the point `z_u = Ψ⁻¹(s u)` is in `St(v)` and `P̃_v z_u = u`. (2) Put `h z = y(z) - y(z_u)`, `u = P̃_v z`, with the continuous coordinate `y` of the star, `Q^A_v = y + i t_A(P_v)`. So `h` is continuous on `N_v`, the mirrors included. (3) `y` is `W'`-invariant, `P̃_v` and `s` are equivariant, so `h` is `W'`-invariant. (4) On `C^j`: `Q^A_v(z) - Q^A_v(z_u) = h z`, and `Q^A_v(z_u) = q_j(s u)` by `fib_id`. (5) Along a path `γ` in `N_v°` the continuation `G_t` of `Q_j` keeps the coefficient 1 at `Q_v`. Its transport to `z_u` along the fibre is a flat germ `G'_t`; `H_t = G'_t ∘ Ψ⁻¹ ∘ s` is analytic at `P̃_v(γ t)`, the germs `H_t` are locally constant in `t`, and `h = G_t - H_t ∘ P̃_v`. At `t = 0` `H_0` and `g` are equal at the points of `C'^j`, so they are equal (`tot_real`). A continuation is unique (`act_uniq`).

FIDELITY STATEMENT. `lem_h`, for each finite irreducible `W`, each two-colouring, `m ≥ 2`, each vertex `j = i`, each list `P` of the components of `I - j`. `Pv` has all properties of Lemma A.14 (`ProjSt`). `Ψ = uM Φ'` and `Ψ' = (uM (Φ c))_c` are the maps of Proposition A.13 (any period maps; they exist), `p`, `p'` the functions of Lemma 3.2 with its monodromy formula and `Q_l = q_l ∘ Ψ` on `C` (`PNorm`; they exist). `z_v = e ω_j`, `e = 1` for `j ∈ I_0`, `e = ζ^(-m)` for `j ∈ I_1` (`zq`); `chS` is the point `e ∑ x_l ω_l` of `C^j`. `IsPc` is the admissible coordinate `P` with the printed formula for `q_j`; it exists. `s` is each `W'`-equivariant holomorphic section with `s(0) = z_v` (`IsSec`); it exists; the print also asks for values in `z_v + V'_ℂ`, so the statement here is for more sections. `N` is an open `W'`-invariant neighbourhood of 0 in place of the small ball `B'`: all clauses pass to each smaller invariant neighbourhood, so to each small ball. The clauses of `IsLemH`: `h` is continuous on `N_v` with the mirrors (`ext`), `W'`-invariant (`inv`), on `C^j` it is `Q_j - g ∘ P̃_v` with the branches of the print (`ch`; `q_j(e x) = p_j(x)`), and it is one-valued (`one`): along each path in `N_v°` from `C^j` the two branches have continuations `G`, `H`, and `h(γ t) = G_t(γ t) - H_t(P̃_v(γ t))` for each pair of continuations. No cited hypothesis, no computation. The monodromy formula of `g`, which the print proves on the way, is not used and not stated here.

READER VERDICTS

None, because no numbered statement of the paper is in this file.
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

open VTX (US IsSec)

open OBEDGE (tube re2c cCh oCh prR pr_re2c)

attribute [local instance] FUSSLINK.setFin

/-- `H t`, `0 ≤ t ≤ 1`, is an analytic continuation along `δ`: each `H t` is analytic at `δ t`, and `H t' = H t` near `δ t'` for `t'` near `t` -/
def ACt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (δ : ℝ → E) (H : ℝ → E → ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (H t) (δ t) ∧ ∀ᶠ t' in 𝓝[Icc 0 1] t, H t' =ᶠ[𝓝 (δ t')] H t

theorem act_uniq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {δ : ℝ → E} (hδ : ContinuousOn δ (Icc 0 1)) {H H' : ℝ → E → ℂ} (h : ACt δ H) (h' : ACt δ H') (h0 : H 0 =ᶠ[𝓝 (δ 0)] H' 0) : ∀ t ∈ Icc (0 : ℝ) 1, H t =ᶠ[𝓝 (δ t)] H' t := by
  refine RAYM.const_on isPreconnected_Icc (p := fun t => H t =ᶠ[𝓝 (δ t)] H' t) (fun t ht => ?_) (Set.left_mem_Icc.2 zero_le_one) h0
  obtain ⟨a1, a2⟩ := h t ht
  obtain ⟨b1, b2⟩ := h' t ht
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (a1.eventually_analyticAt.and b1.eventually_analyticAt)
  filter_upwards [a2, b2, (hδ t ht).eventually (Metric.ball_mem_nhds _ hε)] with t' c1 c2 c3
  have key : ∀ x ∈ Metric.ball (δ t) ε, H t =ᶠ[𝓝 x] H' t → ∀ x' ∈ Metric.ball (δ t) ε, H t =ᶠ[𝓝 x'] H' t := fun x hx e x' hx' =>
    (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2) (convex_ball _ _).isPreconnected hx e).eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx')
  exact ⟨fun e => key _ c3 (c1.symm.trans (e.trans c2)) _ (Metric.mem_ball_self hε), fun e => c1.trans ((key _ (Metric.mem_ball_self hε) e _ c3).trans c2.symm)⟩

section H

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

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

/-- the map `P̃_v = Ψ' ∘ P_v` of the print, `Pv = P_v` -/
noncomputable def Ptv (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) (z : (B →₀ ℝ) × (B →₀ ℝ)) : US P := fun c => uM (Φ c) (Pv z c)

/-- the inverse of `Ψ'` -/
noncomputable def Qv (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (u : US P) : ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ) := fun c => (uM (Φ c)).symm (u c)

theorem Qv_Ptv (Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) (z) : Qv Φ (Ptv Φ Pv z) = Pv z := funext fun c => Homeomorph.symm_apply_apply _ _

theorem Qv_cont : Continuous (Qv (cs := cs) Φ) := continuous_pi fun c => (uM (Φ c)).symm.continuous.comp (continuous_apply c)

theorem wC_gC' {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (z : B → ℂ) : CLHREAL.wC cs w z = LINEZ.gC cs w z := by simp [LINEZ.gC, CLHREAL.wC]

/-- the action of `W' = ∏ W_c` on `V'_ℂ` -/
noncomputable def aU (v : ∀ c, F13.parabolic cs (P c)) (u : US P) : US P := fun c => CLHREAL.wC (pcs cs (P c)) (v c) (u c)

theorem aU_cont (v : ∀ c, F13.parabolic cs (P c)) : Continuous (aU (cs := cs) v) := continuous_pi fun c => (CLHREAL.wC (pcs cs (P c)) (v c)).continuous.comp (continuous_apply c)

/-- the points `chS ξ` over a point of the chamber of `W'` -/
theorem glue_xi (hP : Comps M {i} P) (ξ' : ∀ c, P c → ℝ) (h : ∀ c l, 0 < ξ' c l) {a : ℝ} (ha : 0 < a) : ∃ ξ : B → ℝ, (∀ l, 0 < ξ l) ∧ ξ i = a ∧ ∀ c, (fun l : P c => ξ l.1) = ξ' c := by
  classical
  let ξ2 : B → ℝ := fun l => if h : ∃ c, l ∈ P c then ξ' h.choose ⟨l, h.choose_spec⟩ else a
  have y1 : ∀ c (l : P c), ξ2 l.1 = ξ' c l := fun c l => by
    have h : ∃ c, l.1 ∈ P c := ⟨c, l.2⟩
    have h2 : h.choose = c := by
      by_contra hne
      exact Set.disjoint_left.1 (hP.disj _ _ hne) h.choose_spec l.2
    have h3 : ∀ c' (hc' : l.1 ∈ P c'), c' = c → ξ' c' ⟨l.1, hc'⟩ = ξ' c l := by rintro c' hc' rfl; rfl
    show (if h : ∃ c, l.1 ∈ P c then ξ' h.choose ⟨l.1, h.choose_spec⟩ else a) = _
    rw [dif_pos h]; exact h3 _ _ h2
  refine ⟨ξ2, fun l => ?_, dif_neg fun ⟨c, hc⟩ => (hP.cover i).2 ⟨c, hc⟩ (Finset.mem_singleton_self i), fun c => funext fun l => y1 c l⟩
  by_cases h' : ∃ c, l ∈ P c
  · obtain ⟨c, hc⟩ := h'; rw [y1 c ⟨l, hc⟩]; exact h _ _
  · rw [show ξ2 l = a from dif_neg h']; exact ha

/-- the conditions on a point `u` near `0` of `V'_ℂ` -/
structure Cnd (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) (Φ' : VC cs ≃ₜ VC cs) (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) (y : (B →₀ ℝ) × (B →₀ ℝ) → ℂ)
    (ta : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) → ℝ) (p : B → (B → ℂ) → ℂ) (P0 : ∀ c, (B → ℂ) → P c → ℂ) (s : US P → B → ℂ) (u : US P) : Prop where
  an : AnalyticAt ℂ s u
  sec : ∀ c, P0 c (s u) = u c
  st : (uM Φ').symm (s u) ∈ StV cs χ st m i
  pt : Ptv Φ Pv ((uM Φ').symm (s u)) = u
  eqv : ∀ (w : W) (v : ∀ c, F13.parabolic cs (P c)), w ∈ F16.parabolic cs {j | j ≠ i} → Pts cs w v → s (aU v u) = CLHREAL.wC cs w (s u)
  ch : (∀ c, ∃ x' ∈ oCh (F13.restrictMatrix M (P c)), u c = zq (pchi χ (P c)) m (χ.colour i) • re2c x') →
    (zq χ m (χ.colour i))⁻¹ • s u ∈ tube M ∧ p i ((zq χ m (χ.colour i))⁻¹ • s u) = y ((uM Φ').symm (s u)) + Complex.I * ta (Pv ((uM Φ').symm (s u)))

include hP hs hL hF hW hH hΦ hp hp' in
/-- the conditions hold near `0` -/
theorem cnd_ev {tA : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) → ℝ} {t : Fin r → ℂ} {P0 : ∀ c, (B → ℂ) → P c → ℂ} (hQ : IsPc cs χ m i P p p' t P0)
    (hA : ∀ᶠ x in 𝓝 (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)), (∀ c, ∃ x' ∈ oCh (F13.restrictMatrix M (P c)), P0 c x = zq (pchi χ (P c)) m (χ.colour i) • re2c x') →
      (zq χ m (χ.colour i))⁻¹ • x ∈ tube M ∧ pj χ m Φ' p i ((uM Φ').symm x) = y ((uM Φ').symm x) + Complex.I * tA (fun c => pzz c ((uM Φ').symm x)))
    {s : US P → B → ℂ} (hξ : IsSec cs (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)) P0 s) : ∀ᶠ u in 𝓝 (0 : US P), Cnd cs χ st m i Φ' Φ (fun z c => pzz c z) y tA p P0 s u := by
  have hK := idK hM χ hm2 hst hP hs hL hF hW hH hΦ hp hp' hQ
  set e := zq χ m (χ.colour i) with he
  set zv := e • re2c (TWM.fundW M i : B → ℝ) with hzv
  have cs0 : Tendsto s (𝓝 0) (𝓝 zv) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have pG : ∀ x, (∀ c, P0 c x = Gp hM χ hm2 hst hP hs hF hW Φ' Φ c x) → (fun c => P0 c x) = Ptv Φ (fun z c => pzz c z) ((uM Φ').symm x) := fun x h => funext h
  have E : ∀ w : W, ∀ᶠ u in 𝓝 (0 : US P), ∀ v : ∀ c, F13.parabolic cs (P c), w ∈ F16.parabolic cs {j | j ≠ i} → Pts cs w v → s (aU v u) = CLHREAL.wC cs w (s u) := fun w => by
    by_cases hw : w ∈ F16.parabolic cs {j | j ≠ i}
    · have hfix := (LINKM.fix_om hM χ i w).2 hw
      have hz : VTX.ac cs w zv = zv := by
        rw [VTX.ac_eq, hzv, map_smul, ← cv_re2c, CLHREAL.wC_cv, hfix]
      have c1 : Tendsto (fun u => CLHREAL.wC cs w (s u)) (𝓝 0) (𝓝 zv) := by
        have a := ((CLHREAL.wC cs w).continuous.tendsto zv).comp cs0
        rwa [← VTX.ac_eq, hz] at a
      filter_upwards [hξ.eqv w hz, hξ.sec, cs0.eventually hK, c1.eventually hK] with u a1 a2 a3 a4 v _ hv
      rw [VTX.ac_eq] at a1
      rw [← a1]; congr 1
      rw [pG _ a4.2]
      have h1 : (uM Φ').symm (CLHREAL.wC cs w (s u)) = FUSSRAY.wL cs w ((uM Φ').symm (s u)) := by
        rw [Homeomorph.symm_apply_eq, uM_W χ hH, Homeomorph.apply_symm_apply, wC_gC']
      have e1 : (1 : W) * w * 1⁻¹ = w := by group
      have h2 := (pz_n hM χ hm2 hst hP hs hF hW hfix hv 1 a3.1).2
      rw [e1] at h2
      funext c
      show CLHREAL.wC (pcs cs (P c)) (v c) (u c) = uM (Φ c) (pzz c _)
      rw [h1, h2 c, uM_W (pchi χ (P c)) (hΦ c), ← wC_gC']
      congr 1
      rw [← a2 c]; exact a3.2 c
    · exact Eventually.of_forall fun u v h => absurd h hw
  filter_upwards [hξ.an.eventually_analyticAt, hξ.sec, cs0.eventually hK, eventually_all.2 E, cs0.eventually hA] with u a1 a2 a3 a4 a5
  refine ⟨a1, a2, a3.1, ?_, fun w v => a4 w v, fun h => ?_⟩
  · rw [← pG _ a3.2]; exact funext a2
  · obtain ⟨b1, b2⟩ := a5 fun c => by obtain ⟨x', c1, c2⟩ := h c; exact ⟨x', c1, by rw [a2, c2]⟩
    refine ⟨b1, ?_⟩
    rw [← b2]; unfold pj; rw [Homeomorph.apply_symm_apply]

/-- **the statement of Lemma A.15** for the function `h` on `N_v = {z ∈ St(v) : P̃_v(z) ∈ N}` -/
structure IsLemH (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ))
    (p : B → (B → ℂ) → ℂ) (P0 : ∀ c, (B → ℂ) → P c → ℂ) (s : US P → B → ℂ) (N : Set (US P)) (h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ) : Prop where
  /-- `N` is an open neighbourhood of `0` in `V'_ℂ`, invariant under `W'` -/
  nb : IsOpen N ∧ (0 : US P) ∈ N ∧ ∀ v, ∀ u ∈ N, aU (cs := cs) v u ∈ N
  /-- `s` is a holomorphic section of `P` on `N` -/
  sec : ∀ u ∈ N, AnalyticAt ℂ s u ∧ ∀ c, P0 c (s u) = u c
  /-- `h` is continuous on all of `N_v`, the mirrors included -/
  ext : ContinuousOn h {z | z ∈ StV cs χ st m i ∧ Ptv Φ Pv z ∈ N}
  /-- `N_v` and `h` are invariant under `W' = W_(I - j)` -/
  inv : ∀ w ∈ F16.parabolic cs {j | j ≠ i}, ∀ z ∈ StV cs χ st m i, Ptv Φ Pv z ∈ N → FUSSRAY.wL cs w z ∈ StV cs χ st m i ∧ Ptv Φ Pv (FUSSRAY.wL cs w z) ∈ N ∧ h (FUSSRAY.wL cs w z) = h z
  /-- on `C^j`: `h = Q_j - g ∘ P̃_v` with the branches given on `C^j`: `Q_j` as in Proposition A.13, and `g = q_j ∘ s` with `q_j (e x) = p_j (x)` -/
  ch : ∀ ξ : B → ℝ, (∀ l, 0 < ξ l) → Ptv Φ Pv (chS χ m (χ.colour i) ξ) ∈ N → chS χ m (χ.colour i) ξ ∈ StV cs χ st m i ∧ (zq χ m (χ.colour i))⁻¹ • s (Ptv Φ Pv (chS χ m (χ.colour i) ξ)) ∈ tube M ∧
    h (chS χ m (χ.colour i) ξ) = QC χ m (χ.colour i) (chS χ m (χ.colour i) ξ) i - p i ((zq χ m (χ.colour i))⁻¹ • s (Ptv Φ Pv (chS χ m (χ.colour i) ξ)))
  /-- `h` is one-valued on `N_v°`: along each path in `N_v°` that starts in `C^j` both branches have continuations, and `h` is the difference of the continuations at each time -/
  one : ∀ γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ), ContinuousOn γ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ StV cs χ st m i ∧ Ptv Φ Pv (γ t) ∈ N ∧ ¬ OnMir cs (γ t)) → ∀ ξ : B → ℝ, (∀ l, 0 < ξ l) → γ 0 = chS χ m (χ.colour i) ξ →
    (∃ G, FCt χ st m γ G ∧ ∀ᶠ ξ' in 𝓝 ξ, (∀ l, 0 < ξ' l) → G 0 (chS χ m (χ.colour i) ξ') = QC χ m (χ.colour i) (chS χ m (χ.colour i) ξ') i) ∧
    (∃ H, ACt (fun t => Ptv Φ Pv (γ t)) H ∧ H 0 =ᶠ[𝓝 (Ptv Φ Pv (γ 0))] fun u => p i ((zq χ m (χ.colour i))⁻¹ • s u)) ∧
    ∀ G, FCt χ st m γ G → (∀ᶠ ξ' in 𝓝 ξ, (∀ l, 0 < ξ' l) → G 0 (chS χ m (χ.colour i) ξ') = QC χ m (χ.colour i) (chS χ m (χ.colour i) ξ') i) →
      ∀ H, ACt (fun t => Ptv Φ Pv (γ t)) H → H 0 =ᶠ[𝓝 (Ptv Φ Pv (γ 0))] (fun u => p i ((zq χ m (χ.colour i))⁻¹ • s u)) → ∀ t ∈ Icc (0 : ℝ) 1, h (γ t) = G t (γ t) - H t (Ptv Φ Pv (γ t))

theorem QC_i (ξ : B → ℝ) (hM : IsIrreducible M) : QC χ m (χ.colour i) (chS χ m (χ.colour i) ξ) i = ξ i := by
  rw [QC_chS hM]; unfold QCc; simp

include hP hs hL hF hW hH hΦ hp hp' in
/-- the germs along a path -/
theorem path_h (D : FibD cs χ st m i (fun z c => pzz c z) y S ta) {A} (hAy : ∀ ξ : B → ℝ, (∀ l, 0 < ξ l) → chS χ m (χ.colour i) ξ ∈ StV cs χ st m i ∧ y (chS χ m (χ.colour i) ξ) + Complex.I * ta A (fun c => pzz c (chS χ m (χ.colour i) ξ)) = ξ i)
    {P0 : ∀ c, (B → ℂ) → P c → ℂ} {s : US P → B → ℂ} {N : Set (US P)} (hN : IsOpen N) (hc : ∀ u ∈ N, Cnd cs χ st m i Φ' Φ (fun z c => pzz c z) y (ta A) p P0 s u)
    {γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)} (hγ : ContinuousOn γ (Icc 0 1)) (hr : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ StV cs χ st m i ∧ Ptv Φ (fun z c => pzz c z) (γ t) ∈ N ∧ ¬ OnMir cs (γ t)) {ξ : B → ℝ} (hξ : ∀ l, 0 < ξ l) (h0 : γ 0 = chS χ m (χ.colour i) ξ)
    {G} (hG : FCt χ st m γ G) (hG0 : ∀ᶠ ξ' in 𝓝 ξ, (∀ l, 0 < ξ' l) → G 0 (chS χ m (χ.colour i) ξ') = ξ' i) :
    ∃ H, ACt (fun t => Ptv Φ (fun z c => pzz c z) (γ t)) H ∧ H 0 =ᶠ[𝓝 (Ptv Φ (fun z c => pzz c z) (γ 0))] (fun u => p i ((zq χ m (χ.colour i))⁻¹ • s u)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, y (γ t) - y ((uM Φ').symm (s (Ptv Φ (fun z c => pzz c z) (γ t)))) = G t (γ t) - H t (Ptv Φ (fun z c => pzz c z) (γ t)) := by
  classical
  set Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ) := fun z c => pzz c z with hPv
  have hex := stc_ex hM χ hm2 hst
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have ho : IsOpen {q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ | 0 < q.2.re} := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  obtain ⟨g, g1, g2, g3⟩ := germ_C hM χ hm2 hst hP hs hL hF hW hH hp D hξ
  have hG0g : G 0 =ᶠ[𝓝 (chS χ m (χ.colour i) ξ)] g := by
    have hfl := (hG 0 h01).1
    rw [h0] at hfl
    refine real_germ hM χ hm2 hst hH hp (χ.colour i) hξ (fun x hx e1 => ⟨?_, ?_⟩) ?_
    · refine fl_solE hM χ hm2 hst hH (zq_ne χ _) (OBEDGE.re2c_tube.2 hx) ?_
      rw [← e1, Homeomorph.symm_apply_apply]; exact hfl
    · refine fl_solE hM χ hm2 hst hH (zq_ne χ _) (OBEDGE.re2c_tube.2 hx) ?_
      rw [← e1, Homeomorph.symm_apply_apply]; exact g1.1
    · filter_upwards [hG0, g2] with ξ' a b c; rw [a c, b c]
  have F1 : ∀ t ∈ Icc (0 : ℝ) 1, Fl1 χ st m Pv y (γ t) (G t) := by
    refine RAYM.const_on isPreconnected_Icc (p := fun t => Fl1 χ st m Pv y (γ t) (G t)) (fun t ht => ?_) h01 (by rw [h0]; exact fl1_congr g1 hG0g)
    have b := fl1_back hM χ hm2 hst hP hs hF hW D (hr t ht).1 (hr t ht).2.2 (hG t ht).1
    filter_upwards [(hG t ht).2, (hγ t ht).eventually b] with t' c1 c2
    exact ⟨fun h => c2.1 (fl1_congr h c1.symm), fun h => fl1_congr (c2.2 h) c1⟩
  have zs : ∀ u ∈ N, Pv ((uM Φ').symm (s u)) = Qv Φ u := fun u hu => by
    have := (hc u hu).pt
    rw [← Qv_Ptv (Φ := Φ) Pv ((uM Φ').symm (s u)), this]
  have zt : ∀ t ∈ Icc (0 : ℝ) 1, Pv ((uM Φ').symm (s (Ptv Φ Pv (γ t)))) = Pv (γ t) := fun t ht => by rw [zs _ (hr t ht).2.1, Qv_Ptv]
  have dc : ContinuousOn (fun t => Ptv Φ Pv (γ t)) (Icc 0 1) := continuousOn_pi.2 fun c => (uM (Φ c)).continuous.comp_continuousOn ((continuousOn_pi.1 (D.pc.comp hγ fun t ht => (hr t ht).1)) c)
  let H : ℝ → US P → ℂ := fun t u => G t (S (Pv ((uM Φ').symm (s u)), y (γ t))) + y ((uM Φ').symm (s u)) - y (γ t)
  have hAn : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (H t) (Ptv Φ Pv (γ t)) := fun t ht => by
    obtain ⟨r1, r2, r3⟩ := hr t ht
    have d := (D.desc hex r1 (hc _ r2).st (zt t ht).symm (F1 t ht)).1
    have r4 : ¬ OnMir cs ((uM Φ').symm (s (Ptv Φ Pv (γ t)))) := fun h => by
      obtain ⟨c, hc'⟩ := (mir_pz hM χ hm2 hst hP hs hF hW (hc _ r2).st).1 h
      exact r3 ((mir_pz hM χ hm2 hst hP hs hF hW r1).2 ⟨c, by rw [← show pzz c _ = pzz c (γ t) from congrFun (zt t ht) c]; exact hc'⟩)
    have e := (fl_sol hM χ hm2 hst hH r4 d.1).1
    rw [Homeomorph.apply_symm_apply] at e
    exact AnalyticAt.comp (g := fun x => G t (S (Pv ((uM Φ').symm x), y (γ t))) + y ((uM Φ').symm x) - y (γ t)) e (hc _ r2).an
  refine ⟨H, fun t ht => ⟨hAn t ht, ?_⟩, ?_, fun t ht => ?_⟩
  ·
    obtain ⟨r1, r2, r3⟩ := hr t ht
    obtain ⟨-, U, hU, hUU⟩ := F1 t ht
    have q1 : ((Pv (γ t), y (γ t)) : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ) ∈ {q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ | 0 < q.2.re} := D.yre _ r1
    have cS : Tendsto S (𝓝 (Pv (γ t), y (γ t))) (𝓝 (γ t)) := by
      have := (D.Sc.continuousAt (ho.mem_nhds q1)).tendsto; rwa [D.Si _ r1] at this
    have h1 := (cS.eventually hU).and (ho.mem_nhds q1)
    rw [nhds_prod_eq] at h1
    obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h1
    have cy : ContinuousWithinAt (fun t => y (γ t)) (Icc 0 1) t := (D.yc.continuousAt (D.ne r1)).comp_continuousWithinAt (hγ t ht)
    have cq : ContinuousWithinAt (fun t => Pv (γ t)) (Icc 0 1) t := (D.pc.continuousAt (D.ne r1)).comp_continuousWithinAt (hγ t ht)
    filter_upwards [(hG t ht).2, cy.eventually hb, cq.eventually ha.eventually_nhds, self_mem_nhdsWithin] with t' a1 a2 a3 a4
    obtain ⟨r1', r2', r3'⟩ := hr t' a4
    have cQ : Tendsto (Qv Φ) (𝓝 (Ptv Φ Pv (γ t'))) (𝓝 (Pv (γ t'))) := by have := (Qv_cont (cs := cs) (Φ := Φ)).tendsto (Ptv Φ Pv (γ t')); rwa [Qv_Ptv] at this
    have q1' : ((Pv (γ t'), y (γ t')) : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ) ∈ {q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ | 0 < q.2.re} := D.yre _ r1'
    have cS' : Tendsto (fun u => S (Qv Φ u, y (γ t'))) (𝓝 (Ptv Φ Pv (γ t'))) (𝓝 (γ t')) := by
      have k := (D.Sc.continuousAt (ho.mem_nhds q1')).tendsto
      rw [D.Si _ r1'] at k
      exact k.comp (cQ.prodMk_nhds tendsto_const_nhds)
    filter_upwards [hN.mem_nhds r2', cQ.eventually a3, cS'.eventually a1] with u b1 b2 b3
    obtain ⟨u1, u2⟩ := hab b2 a2
    obtain ⟨v1, v2⟩ := hab b2 hb.self_of_nhds
    obtain ⟨m1, m2, m3⟩ := D.Ss _ u2
    obtain ⟨n1, n2, n3⟩ := D.Ss _ v2
    have k := hUU _ u1 _ v1 (m2.trans n2.symm)
    rw [m3, n3] at k
    show G t' (S (Pv ((uM Φ').symm (s u)), y (γ t'))) + y ((uM Φ').symm (s u)) - y (γ t') = G t (S (Pv ((uM Φ').symm (s u)), y (γ t))) + y ((uM Φ').symm (s u)) - y (γ t)
    rw [zs u b1, b3]
    linear_combination k
  ·
    rw [h0]
    have hr0 := hr 0 h01
    rw [h0] at hr0
    obtain ⟨r1, r2, r3⟩ := hr0
    set z0 := chS χ m (χ.colour i) ξ with hz0
    set δ0 := Ptv Φ Pv z0 with hδ0
    have hd0 : ∀ c, ∃ x0 ∈ oCh (F13.restrictMatrix M (P c)), δ0 c = zq (pchi χ (P c)) m (χ.colour i) • re2c x0 := fun c => by
      obtain ⟨x0, k1, k2, -⟩ := pt_uM (hP.irr c) (pchi χ (P c)) hm2 (hs c) (hΦ c) (hp' c) (χ.colour i) (ξ := fun l : P c => ξ l.1) fun l => hξ _
      refine ⟨x0, k1, ?_⟩
      show uM (Φ c) (pzz c (chS χ m (χ.colour i) ξ)) = _
      rw [pzz_chS hM χ hm2 hst hP hs hL hF hW (fun l => (hξ l).le) (hξ i) c, k2]
    have hAn0 := hAn 0 h01
    rw [h0] at hAn0
    have hpa : AnalyticAt ℂ (fun u => p i ((zq χ m (χ.colour i))⁻¹ • s u)) δ0 :=
      AnalyticAt.comp (g := p i) ((hp.bv i).1 _ ((hc _ r2).ch hd0).1).1 (((((zq χ m (χ.colour i))⁻¹ • ContinuousLinearMap.id ℂ (B → ℂ)).analyticAt _).comp (hc _ r2).an : AnalyticAt ℂ (fun u => (zq χ m (χ.colour i))⁻¹ • s u) δ0))
    have key : ∀ᶠ u in 𝓝 δ0, (∀ c, ∃ x' ∈ oCh (F13.restrictMatrix M (P c)), u c = zq (pchi χ (P c)) m (χ.colour i) • re2c x') → H 0 u - p i ((zq χ m (χ.colour i))⁻¹ • s u) = 0 := by
      obtain ⟨-, U, hU, hUU⟩ := F1 0 h01
      rw [h0] at hU
      have q1 : ((Pv z0, y z0) : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ) ∈ {q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ | 0 < q.2.re} := D.yre _ r1
      have cS : Tendsto S (𝓝 (Pv z0, y z0)) (𝓝 z0) := by
        have := (D.Sc.continuousAt (ho.mem_nhds q1)).tendsto; rwa [D.Si _ r1] at this
      have cQ : Tendsto (Qv Φ) (𝓝 δ0) (𝓝 (Pv z0)) := by have := (Qv_cont (cs := cs) (Φ := Φ)).tendsto δ0; rwa [hδ0, Qv_Ptv] at this
      have c1 : Tendsto (fun u => S (Qv Φ u, y z0)) (𝓝 δ0) (𝓝 z0) := cS.comp (cQ.prodMk_nhds tendsto_const_nhds)
      have c2 : Tendsto (fun u => S (Qv Φ u, (ξ i : ℂ) - Complex.I * ta A (Qv Φ u))) (𝓝 δ0) (𝓝 z0) := by
        refine cS.comp (cQ.prodMk_nhds ?_)
        have a : Continuous fun q => (ξ i : ℂ) - Complex.I * ta A q := continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp (D.tc _)))
        have b := (a.tendsto (Pv z0)).comp cQ
        rwa [show (ξ i : ℂ) - Complex.I * ta A (Pv z0) = y z0 by rw [← (hAy ξ hξ).2]; ring] at b
      filter_upwards [hN.mem_nhds r2, c1.eventually hU, c2.eventually hU, c2.eventually (hG0g.and g3)] with u b1 b2 b3 b4 hu
      obtain ⟨-, e2⟩ := (hc u b1).ch hu
      have hq' : ∀ c, ∃ ξ' : P c → ℝ, (∀ l, 0 < ξ' l) ∧ Qv Φ u c = chS (pchi χ (P c)) m (χ.colour i) ξ' := fun c => by
        obtain ⟨x', c1, c2⟩ := hu c
        obtain ⟨ξ', e1, e2, -⟩ := pt_symm (hP.irr c) (pchi χ (P c)) hm2 (hs c) (hΦ c) (hp' c) (χ.colour i) c1
        exact ⟨ξ', e1, by rw [← e2, ← c2]; rfl⟩
      choose ξ' x1 x2 using hq'
      obtain ⟨ξ2, y3, y2, y1⟩ := glue_xi hP ξ' x1 (hξ i)
      obtain ⟨w1, w2⟩ := hAy ξ2 y3
      have w3 : Pv (chS χ m (χ.colour i) ξ2) = Qv Φ u := funext fun c => by
        rw [x2 c, ← y1 c]; exact pzz_chS hM χ hm2 hst hP hs hL hF hW (fun l => (y3 l).le) (y3 i) c
      rw [show (fun c => pzz c (chS χ m (χ.colour i) ξ2)) = Qv Φ u from w3, y2] at w2
      have w4 : y (chS χ m (χ.colour i) ξ2) = (ξ i : ℂ) - Complex.I * ta A (Qv Φ u) := by rw [← w2]; ring
      have w5 : S (Qv Φ u, (ξ i : ℂ) - Complex.I * ta A (Qv Φ u)) = chS χ m (χ.colour i) ξ2 := by rw [← w4, ← w3]; exact D.Si _ w1
      rw [w5] at b3 b4
      obtain ⟨n1, n2, n3⟩ := D.Ss (Qv Φ u, y z0) q1
      have k := hUU _ b2 _ b3 (n2.trans w3.symm)
      rw [n3, w4, b4.1, b4.2 ξ2 y3 rfl, y2] at k
      show G 0 (S (Pv ((uM Φ').symm (s u)), y (γ 0))) + y ((uM Φ').symm (s u)) - y (γ 0) - _ = 0
      rw [e2, zs u b1, h0]
      linear_combination k
    have hf0 : ∀ c, zq (pchi χ (P c)) m (χ.colour i) ≠ 0 := fun c => zq_ne (cs := pcs cs (P c)) (pchi χ (P c)) (m := m) (χ.colour i)
    have nf : ∀ c, ‖zq (pchi χ (P c)) m (χ.colour i)‖ = 1 := fun c => by
      unfold zq; split_ifs
      · exact Complex.norm_exp_ofReal_mul_I _
      · simp
    choose x0 x01 x02 using hd0
    have fin := tot_real (hAn0.sub hpa) (R := {a : US P | ∀ c, ∃ r : P c → ℝ, a c = zq (pchi χ (P c)) m (χ.colour i) • re2c r}) 1 (fun u => ?_) (fun a ha b hb t c => ?_) ?_
    · filter_upwards [fin] with u hu; exact sub_eq_zero.1 hu
    · have nn : ∀ (g : ℂ → ℝ), (∀ w, |g w| ≤ ‖w‖) → ‖(fun c => zq (pchi χ (P c)) m (χ.colour i) • re2c fun l => g ((zq (pchi χ (P c)) m (χ.colour i))⁻¹ * u c l) : US P)‖ ≤ 1 * ‖u‖ := fun g hg => by
        rw [one_mul]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_
        show ‖zq (pchi χ (P c)) m (χ.colour i) * ((g _ : ℝ) : ℂ)‖ ≤ _
        rw [norm_mul, nf, one_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (hg _).trans ?_
        rw [norm_mul, norm_inv, nf, inv_one, one_mul]
        exact (norm_le_pi_norm (u c) l).trans (norm_le_pi_norm u c)
      refine ⟨_, fun c => ⟨_, rfl⟩, _, fun c => ⟨_, rfl⟩, ?_, nn Complex.re Complex.abs_re_le_norm, nn Complex.im Complex.abs_im_le_norm⟩
      funext c l
      show u c l = zq (pchi χ (P c)) m (χ.colour i) * ((Complex.re ((zq (pchi χ (P c)) m (χ.colour i))⁻¹ * u c l) : ℝ) : ℂ) + Complex.I * (zq (pchi χ (P c)) m (χ.colour i) * ((Complex.im ((zq (pchi χ (P c)) m (χ.colour i))⁻¹ * u c l) : ℝ) : ℂ))
      calc u c l = zq (pchi χ (P c)) m (χ.colour i) * ((zq (pchi χ (P c)) m (χ.colour i))⁻¹ * u c l) := by rw [mul_inv_cancel_left₀ (hf0 c)]
        _ = zq (pchi χ (P c)) m (χ.colour i) * (((Complex.re ((zq (pchi χ (P c)) m (χ.colour i))⁻¹ * u c l) : ℝ) : ℂ) + ((Complex.im ((zq (pchi χ (P c)) m (χ.colour i))⁻¹ * u c l) : ℝ) : ℂ) * Complex.I) := by rw [Complex.re_add_im]
        _ = _ := by ring
    · obtain ⟨r1, e1⟩ := ha c
      obtain ⟨r2, e2⟩ := hb c
      refine ⟨r1 + t • r2, ?_⟩
      show a c + (t : ℂ) • b c = _
      rw [e1, e2]; funext l; unfold re2c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    · have c0 : Tendsto (fun a : US P => δ0 + a) (𝓝 0) (𝓝 δ0) := by
        have k : Continuous fun a : US P => δ0 + a := continuous_const.add continuous_id
        have := k.tendsto 0; rwa [add_zero] at this
      have c1 : ∀ c, ∀ᶠ a in 𝓝 (0 : US P), (zq (pchi χ (P c)) m (χ.colour i))⁻¹ • (δ0 + a) c ∈ tube (F13.restrictMatrix M (P c)) := fun c => by
        have k : Continuous fun a : US P => (zq (pchi χ (P c)) m (χ.colour i))⁻¹ • (δ0 + a) c := by
          have k1 : Continuous fun a : US P => δ0 c + a c := continuous_const.add (continuous_apply c)
          exact (continuous_const_smul ((zq (pchi χ (P c)) m (χ.colour i))⁻¹)).comp k1
        refine k.continuousAt.eventually (OBEDGE.isOpen_tube.mem_nhds ?_)
        dsimp only
        rw [add_zero, x02, smul_smul, inv_mul_cancel₀ (hf0 c), one_smul]; exact OBEDGE.re2c_tube.2 (x01 c)
      filter_upwards [c0.eventually key, eventually_all.2 c1] with a a1 a2 ha
      refine a1 fun c => ?_
      obtain ⟨r', e'⟩ := ha c
      have e2 : (δ0 + a) c = zq (pchi χ (P c)) m (χ.colour i) • re2c (x0 c + r') := by
        show δ0 c + a c = _
        rw [x02, e']; funext l; unfold re2c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
      have a3 := a2 c
      rw [e2, smul_smul, inv_mul_cancel₀ (hf0 c), one_smul] at a3
      exact ⟨_, OBEDGE.re2c_tube.1 a3, e2⟩
  · obtain ⟨r1, r2, r3⟩ := hr t ht
    have d := (D.desc hex r1 (hc _ r2).st (zt t ht).symm (F1 t ht)).2.self_of_nhds
    show _ = G t (γ t) - (G t (S (Pv ((uM Φ').symm (s (Ptv Φ Pv (γ t)))), y (γ t))) + y ((uM Φ').symm (s (Ptv Φ Pv (γ t)))) - y (γ t))
    rw [zt t ht]; linear_combination -d

include hP hs hL hF hW hH hΦ hp hp' in
/-- Lemma A.15 for the projection of the library -/
theorem lem_h_pz {t : Fin r → ℂ} {P0 : ∀ c, (B → ℂ) → P c → ℂ} (hQ : IsPc cs χ m i P p p' t P0) {s : US P → B → ℂ} (hξ : IsSec cs (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)) P0 s) :
    ∃ (N : Set (US P)) (h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ), IsLemH cs χ st m i Φ (fun z c => pzz c z) p P0 s N h := by
  classical
  obtain ⟨y, S, ta, D⟩ := fib_ex hM χ hm2 hst hP hs hF hW
  obtain ⟨A, hAy, hA⟩ := fib_id hM χ hm2 hst hP hs hL hF hW hH hΦ hp hp' D hQ
  have hev := cnd_ev hM χ hm2 hst hP hs hL hF hW hH hΦ hp hp' hQ hA hξ
  set Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ) := fun z c => pzz c z with hPv
  let N0 : Set (US P) := {u | ∀ᶠ u' in 𝓝 u, Cnd cs χ st m i Φ' Φ Pv y (ta A) p P0 s u'}
  have N0o : IsOpen N0 := isOpen_iff_mem_nhds.2 fun u hu => eventually_eventually_nhds.2 hu
  let N : Set (US P) := {u | ∀ v : ∀ c, F13.parabolic cs (P c), aU (cs := cs) v u ∈ N0}
  have No : IsOpen N := by
    have : N = ⋂ v : ∀ c, F13.parabolic cs (P c), aU (cs := cs) v ⁻¹' N0 := by ext; simp [N]
    rw [this]; exact isOpen_iInter_of_finite fun v => N0o.preimage (aU_cont v)
  have a1 : ∀ u : US P, aU (cs := cs) 1 u = u := fun u => funext fun c => CLHREAL.wC_one (pcs cs (P c)) (u c)
  have am : ∀ (v v' : ∀ c, F13.parabolic cs (P c)) (u : US P), aU (cs := cs) v (aU (cs := cs) v' u) = aU (cs := cs) (v * v') u := fun v v' u => funext fun c => (CLHREAL.wC_mul (pcs cs (P c)) (v c) (v' c) (u c)).symm
  have a0 : ∀ v : ∀ c, F13.parabolic cs (P c), aU (cs := cs) v (0 : US P) = 0 := fun v => funext fun c => map_zero _
  have Ni : ∀ v, ∀ u ∈ N, aU (cs := cs) v u ∈ N := fun v u hu v' => by rw [am]; exact hu _
  have hc : ∀ u ∈ N, Cnd cs χ st m i Φ' Φ Pv y (ta A) p P0 s u := fun u hu => by
    have := (hu 1).self_of_nhds; rwa [a1] at this
  let h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ := fun z => y z - y ((uM Φ').symm (s (Ptv Φ Pv z)))
  have ch : ∀ ξ : B → ℝ, (∀ l, 0 < ξ l) → ∀ c, ∃ x' ∈ oCh (F13.restrictMatrix M (P c)), Ptv Φ Pv (chS χ m (χ.colour i) ξ) c = zq (pchi χ (P c)) m (χ.colour i) • re2c x' := fun ξ h1 c => by
    obtain ⟨x0, k1, k2, -⟩ := pt_uM (hP.irr c) (pchi χ (P c)) hm2 (hs c) (hΦ c) (hp' c) (χ.colour i) (ξ := fun l : P c => ξ l.1) fun l => h1 _
    refine ⟨x0, k1, ?_⟩
    show uM (Φ c) (pzz c (chS χ m (χ.colour i) ξ)) = _
    rw [pzz_chS hM χ hm2 hst hP hs hL hF hW (fun l => (h1 l).le) (h1 i) c, k2]
  have zs : ∀ z, Ptv Φ Pv z ∈ N → Pv ((uM Φ').symm (s (Ptv Φ Pv z))) = Pv z := fun z hz => by
    rw [← Qv_Ptv (Φ := Φ) Pv ((uM Φ').symm (s _)), (hc _ hz).pt, Qv_Ptv]
  refine ⟨N, h, ⟨No, fun v => by rw [a0]; exact hev, Ni⟩, fun u hu => ⟨(hc u hu).an, (hc u hu).sec⟩, ?_, ?_, ?_, ?_⟩
  ·
    have sb : {z | z ∈ StV cs χ st m i ∧ Ptv Φ Pv z ∈ N} ⊆ StV cs χ st m i := fun z hz => hz.1
    have c0 : ContinuousOn (Ptv Φ Pv) {z | z ∈ StV cs χ st m i ∧ Ptv Φ Pv z ∈ N} := continuousOn_pi.2 fun c => (uM (Φ c)).continuous.comp_continuousOn ((continuousOn_pi.1 (D.pc.mono sb)) c)
    refine (D.yc.mono sb).sub (D.yc.comp ((uM Φ').symm.continuous.comp_continuousOn (ContinuousOn.comp (g := s) (t := N) (fun u hu => (hc u hu).an.continuousAt.continuousWithinAt) c0 fun z (hz : z ∈ StV cs χ st m i ∧ Ptv Φ Pv z ∈ N) => hz.2)) fun z (hz : z ∈ StV cs χ st m i ∧ Ptv Φ Pv z ∈ N) => (hc _ hz.2).st)
  ·
    intro w hw z hz hzN
    obtain ⟨v, hv⟩ := LINKM.split_ex' (cs := cs) hP hw
    have hfix := (LINKM.fix_om hM χ i w).2 hw
    have e1 : (1 : W) * w * 1⁻¹ = w := by group
    have h2 := (pz_n hM χ hm2 hst hP hs hF hW hfix hv 1 hz).2
    rw [e1] at h2
    have h3 : Ptv Φ Pv (FUSSRAY.wL cs w z) = aU (cs := cs) v (Ptv Φ Pv z) := funext fun c => by
      show uM (Φ c) (pzz c _) = CLHREAL.wC (pcs cs (P c)) (v c) (uM (Φ c) (pzz c z))
      rw [h2 c, uM_W (pchi χ (P c)) (hΦ c), wC_gC']
    obtain ⟨b1, b2⟩ := D.yn w hw z hz
    refine ⟨b1, by rw [h3]; exact Ni v _ hzN, ?_⟩
    have h4 : (uM Φ').symm (CLHREAL.wC cs w (s (Ptv Φ Pv z))) = FUSSRAY.wL cs w ((uM Φ').symm (s (Ptv Φ Pv z))) := by
      rw [Homeomorph.symm_apply_eq, uM_W χ hH, Homeomorph.apply_symm_apply, wC_gC']
    show y _ - y ((uM Φ').symm (s (Ptv Φ Pv (FUSSRAY.wL cs w z)))) = y z - _
    rw [b2, h3, (hc _ hzN).eqv w v hw hv, h4, (D.yn w hw _ (hc _ hzN).st).2]
  ·
    intro ξ h1 hzN
    obtain ⟨b1, b2⟩ := hAy ξ h1
    obtain ⟨d1, d2⟩ := (hc _ hzN).ch (ch ξ h1)
    refine ⟨b1, d1, ?_⟩
    rw [QC_i χ ξ hM, d2, zs _ hzN]
    show y _ - y _ = _
    rw [← b2]; ring
  ·
    intro γ hγ hr ξ h1 h0
    have fG : ∀ {G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ}, (∀ᶠ ξ' in 𝓝 ξ, (∀ l, 0 < ξ' l) → G 0 (chS χ m (χ.colour i) ξ') = QC χ m (χ.colour i) (chS χ m (χ.colour i) ξ') i) → ∀ᶠ ξ' in 𝓝 ξ, (∀ l, 0 < ξ' l) → G 0 (chS χ m (χ.colour i) ξ') = ξ' i := fun h => h.mono fun ξ' h h' => by rw [h h', QC_i χ ξ' hM]
    have main := fun G hG hG0 => path_h hM χ hm2 hst hP hs hL hF hW hH hΦ hp hp' D hAy No hc hγ hr h1 h0 (G := G) hG hG0
    obtain ⟨g, g1, g2, -⟩ := germ_C hM χ hm2 hst hP hs hL hF hW hH hp D h1
    obtain ⟨G, hG, hG0⟩ := fct_ex hM χ hm2 hst hγ (fun t ht => (hr t ht).2.2) (by rw [h0]; exact g1.1)
    obtain ⟨H, H1, H2, -⟩ := main G hG (by rw [hG0]; exact g2)
    refine ⟨⟨G, hG, by rw [hG0]; exact g2.mono fun ξ' h h' => by rw [h h', QC_i χ ξ' hM]⟩, ⟨H, H1, H2⟩, fun G' hG' hG0' H' H1' H2' t ht => ?_⟩
    obtain ⟨H'', k1, k2, k3⟩ := main G' hG' (fG hG0')
    have dc : ContinuousOn (fun t => Ptv Φ Pv (γ t)) (Icc 0 1) := continuousOn_pi.2 fun c => (uM (Φ c)).continuous.comp_continuousOn ((continuousOn_pi.1 (D.pc.comp hγ fun t ht => (hr t ht).1)) c)
    have k4 := (act_uniq dc H1' k1 (H2'.trans k2.symm) t ht).self_of_nhds
    rw [k4]; exact k3 t ht

end H

section Final

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- **Lemma A.15**, all `m ≥ 2`, `g = q_j ∘ s`. Hand proof and fidelity: head of the file. -/
theorem lem_h {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c)
    (hs : ∀ c j, F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j)) :
    ∃ (e : ∀ c, Vx (P c) → Vx B) (Lk : ∀ c, Finset (Vx B) → Finset (Vx (P c))) (Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)), ProjSt cs hM χ m hm2 st hst i r P hP s' hs e Lk Pv ∧
      (∃ Φ', IsHolForm cs χ st m Φ') ∧ (∀ c, ∃ Φ, IsHolForm (pcs cs (P c)) (pchi χ (P c)) (s' c) m Φ) ∧
      ∀ (Φ' : VC cs ≃ₜ VC cs) (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))), IsHolForm cs χ st m Φ' → (∀ c, IsHolForm (pcs cs (P c)) (pchi χ (P c)) (s' c) m (Φ c)) →
        (∃ p, PNorm cs χ m (uM Φ') p) ∧ (∀ c, ∃ p', PNorm (pcs cs (P c)) (pchi χ (P c)) m (uM (Φ c)) p') ∧
        ∀ p p', PNorm cs χ m (uM Φ') p → (∀ c, PNorm (pcs cs (P c)) (pchi χ (P c)) m (uM (Φ c)) (p' c)) →
          (∃ t P0, IsPc cs χ m i P p p' t P0) ∧ ∀ t P0, IsPc cs χ m i P p p' t P0 →
            (∃ s, IsSec cs (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)) P0 s) ∧
            ∀ s, IsSec cs (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)) P0 s → ∃ (N : Set (US P)) (h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ), IsLemH cs χ st m i Φ Pv p P0 s N h := by
  have hm : 1 ≤ m := by omega
  obtain ⟨-, h⟩ := LINKM.unitProof_LINKM B W M cs hM χ m hm st hst
  obtain ⟨κ, τ, hL, -, hF, hW⟩ := h i r P hP s' hs
  refine ⟨_, _, _, projW cs hM χ m hm2 st hst i r P hP s' hs κ τ hL hF hW, MPO.period B W M cs hM χ m hm2 st hst, fun c => MPO.period _ _ _ (pcs cs (P c)) (hP.irr c) (pchi χ (P c)) m hm2 (s' c) (hs c), fun Φ' Φ hH hΦ =>
    ⟨pnorm_ex hM χ hm2 hst hH, fun c => pnorm_ex (hP.irr c) (pchi χ (P c)) hm2 (hs c) (hΦ c), fun p p' hp hp' => ⟨pc_ex hM χ hm hP hp.wf fun c => (hp' c).wf, fun t P0 hQ => ⟨ps_ex hM χ hP hQ, fun s hξ => ?_⟩⟩⟩⟩
  exact lem_h_pz hM χ hm2 hst hP hs hL hF hW hH hΦ hp hp' hQ hξ

end Final

end PLZ5
