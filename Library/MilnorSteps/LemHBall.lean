/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.LemHPz

/-!
# Lemma A.15 for each small ball `B'`

PRINTED TEXT. Lemma A.15 of "Cluster parking complexes and Milnor fibres" and the text before it: `v = [v_j; ω_j]`, `W' = W_(I - j)`, `P̃_v = Ψ' ∘ P_v`, an admissible coordinate `P` of `W` at the point `z_v` of the ray, its section `s` on a small ball `B'`, `g = q_j ∘ s`. The lemma: on `N_v = {z ∈ St(v) : P̃_v(z) ∈ B'}` the function `h = Q_j - g ∘ P̃_v`, with the branches given on `C^j`, is one-valued and `W'`-invariant on `N_v°` and extends continuously to `N_v`.

HAND PROOF. `lem_h` (the module `LemHPz`) gives `N` and `h` for a neighbourhood `N` of 0; its hand proof is in the head of that file. (1) `mono_h`: all clauses pass to each smaller `W'`-invariant open `B'`, because `P̃_v(w z) = w' P̃_v(z)`. (2) `conv_path`: in a convex open set of a complex space two points off finitely many complex hyperplanes are joined by a path off them: on the complex line through the two points take `τ = t + i s t(1 - t)`; for small `s` the path is in the set, and each hyperplane is met for at most one `s`. (3) `reach`: `P̃_v` and the coordinate `y` identify the star with `V'_ℂ × {Re y > 0}` (`FibD`), and a point is on a mirror if and only if its image under `P̃_v` is. So a path from (2) in `B'` and a segment in the half plane join a point of `C^j` with small `x_l`, `l ≠ j`, to a given point of `N_v°`. (4) `bl_ex`: the intersection of the images of a small ball under the finite group `W'` is convex, open and invariant.

FIDELITY STATEMENT. `lem_h_ball` is the lemma for each finite irreducible `W`, each two-colouring, `m ≥ 2` and each vertex `j = i`; the data are those of `lem_h` and are explained there. There are `B0` and one function `h` such that for each convex open `W'`-invariant neighbourhood `B' ⊆ B0` of 0 (`IsBl`; each small ball of an invariant norm is of this kind) `h` has all properties of `IsLemH` on `N_v = {z ∈ St(v) : P̃_v(z) ∈ B'}`, and each point of `N_v°` is the end of a path in `N_v°` that starts in `C^j` (`Reach`). So `h(z)` is the value of the continuation of `Q_j - g ∘ P̃_v` along each such path, and there is such a path: the function is one-valued on `N_v°`, `W'`-invariant, and `h` is its continuous extension to `N_v`. No cited hypothesis, no computation.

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

open CLSOL (RR)

open VTX (US IsSec)

open OBEDGE (tube re2c cCh oCh prR pr_re2c)

attribute [local instance] FUSSLINK.setFin

/-- in a convex open set of a complex space two points off finitely many complex hyperplanes are joined by a path off them -/
theorem conv_path {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Finite ι] {N : Set E} (hN : IsOpen N) (hc : ∀ x ∈ N, ∀ y ∈ N, ∀ t ∈ Icc (0 : ℝ) 1, x + (t : ℂ) • (y - x) ∈ N) (f : ι → E →ₗ[ℂ] ℂ) {u0 u1 : E} (h0 : u0 ∈ N) (h1 : u1 ∈ N)
    (g0 : ∀ k, f k u0 ≠ 0) (g1 : ∀ k, f k u1 ≠ 0) : ∃ δ : ℝ → E, Continuous δ ∧ δ 0 = u0 ∧ δ 1 = u1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ N ∧ ∀ k, f k (δ t) ≠ 0 := by
  let τ : ℝ → ℝ → ℂ := fun s t => (t : ℂ) + Complex.I * ((s * (t * (1 - t)) : ℝ) : ℂ)
  let Δ : ℝ → ℝ → E := fun s t => u0 + τ s t • (u1 - u0)
  have cτ : Continuous fun q : ℝ × ℝ => τ q.1 q.2 := by
    show Continuous fun q : ℝ × ℝ => (q.2 : ℂ) + Complex.I * ((q.1 * (q.2 * (1 - q.2)) : ℝ) : ℂ)
    fun_prop
  have cΔ : Continuous fun q : ℝ × ℝ => Δ q.1 q.2 := continuous_const.add (cτ.smul continuous_const)
  have e1 : ∀ᶠ s : ℝ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, Δ s t ∈ N := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    refine (cΔ.continuousAt (x := ((0 : ℝ), t))).eventually (hN.mem_nhds ?_)
    have : Δ 0 t = u0 + (t : ℂ) • (u1 - u0) := by simp [Δ, τ]
    show Δ 0 t ∈ N
    rw [this]; exact hc _ h0 _ h1 t ht
  have e2 : ∀ k, ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ t ∈ Icc (0 : ℝ) 1, f k (Δ s t) ≠ 0 := fun k => by
    have hv : ∀ s t, f k (Δ s t) = f k u0 + τ s t * (f k u1 - f k u0) := fun s t => by simp [Δ, map_add, map_smul, map_sub]
    by_cases hex : ∃ s0 : ℝ, ∃ t0 ∈ Icc (0 : ℝ) 1, f k (Δ s0 t0) = 0
    · obtain ⟨s0, t0, ht0, hz⟩ := hex
      have hd : f k u1 - f k u0 ≠ 0 := fun h => by rw [hv, h, mul_zero, add_zero] at hz; exact g0 k hz
      have hs : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ s0 := by
        by_cases h : s0 = 0
        · rw [h]; exact self_mem_nhdsWithin
        · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (Ne.symm h))
      filter_upwards [hs] with s hs t ht h
      rw [hv] at h hz
      have e : τ s t = τ s0 t0 := mul_right_cancel₀ hd (by linear_combination h - hz)
      have er : t = t0 := by have := congrArg Complex.re e; simpa [τ] using this
      have ei : s * (t * (1 - t)) = s0 * (t0 * (1 - t0)) := by have := congrArg Complex.im e; simpa [τ] using this
      subst er
      have hp : t * (1 - t) ≠ 0 := fun hp => by
        have h2 : τ s t = t := by show (t : ℂ) + Complex.I * ((s * (t * (1 - t)) : ℝ) : ℂ) = t; rw [hp]; simp
        rw [h2] at h
        rcases mul_eq_zero.1 hp with h3 | h3
        · rw [h3] at h; exact g0 k (by simpa using h)
        · have h4 : t = 1 := by linarith
          rw [h4] at h; exact g1 k (by simpa using h)
      exact hs (mul_right_cancel₀ hp ei)
    · push_neg at hex
      exact Eventually.of_forall fun s t ht => hex s t ht
  obtain ⟨s, s1, s2⟩ := ((e1.filter_mono nhdsWithin_le_nhds).and (eventually_all.2 e2)).exists
  exact ⟨Δ s, cΔ.comp (continuous_const.prodMk continuous_id), by simp [Δ, τ], by simp [Δ, τ], fun t ht => ⟨s1 t ht, fun k => s2 k t ht⟩⟩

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

variable {p' : ∀ c, P c → (P c → ℂ) → ℂ} (hp' : ∀ c, PNorm (pcs cs (P c)) (pchi χ (P c)) m (uM (Φ c)) (p' c))

/-- each point of `N_v°` is the end of a path in `N_v°` that starts in `C^j` -/
def Reach (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) (N : Set (US P)) : Prop :=
  ∀ z ∈ StV cs χ st m i, Ptv Φ Pv z ∈ N → ¬ OnMir cs z → ∃ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)) (ξ : B → ℝ), ContinuousOn γ (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ StV cs χ st m i ∧ Ptv Φ Pv (γ t) ∈ N ∧ ¬ OnMir cs (γ t)) ∧
    (∀ l, 0 < ξ l) ∧ γ 0 = chS χ m (χ.colour i) ξ ∧ γ 1 = z

/-- a small convex neighbourhood of `0` that is invariant under `W'`, for example a small ball for an invariant norm -/
structure IsBl (cs : CoxeterSystem M W) (N : Set (US P)) : Prop where
  op : IsOpen N
  zero : (0 : US P) ∈ N
  conv : Convex ℝ N
  inv : ∀ v, ∀ u ∈ N, aU (cs := cs) v u ∈ N

include hW hΦ in
theorem mono_h {p : B → (B → ℂ) → ℂ} {P0 : ∀ c, (B → ℂ) → P c → ℂ} {s : US P → B → ℂ} {N : Set (US P)} {h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ} (H : IsLemH cs χ st m i Φ (fun z c => pzz c z) p P0 s N h) {N' : Set (US P)} (hN' : IsBl cs N') (hs' : N' ⊆ N) :
    IsLemH cs χ st m i Φ (fun z c => pzz c z) p P0 s N' h where
  nb := ⟨hN'.op, hN'.zero, hN'.inv⟩
  sec u hu := H.sec u (hs' hu)
  ext := H.ext.mono fun z hz => ⟨hz.1, hs' hz.2⟩
  inv w hw z hz hzN := by
    obtain ⟨v, hv⟩ := LINKM.split_ex' (cs := cs) hP hw
    have hfix := (LINKM.fix_om hM χ i w).2 hw
    have e1 : (1 : W) * w * 1⁻¹ = w := by group
    have h2 := (pz_n hM χ hm2 hst hP hs hF hW hfix hv 1 hz).2
    rw [e1] at h2
    have h3 : Ptv Φ (fun z c => pzz c z) (FUSSRAY.wL cs w z) = aU (cs := cs) v (Ptv Φ (fun z c => pzz c z) z) := funext fun c => by
      show uM (Φ c) (pzz c _) = CLHREAL.wC (pcs cs (P c)) (v c) (uM (Φ c) (pzz c z))
      rw [h2 c, uM_W (pchi χ (P c)) (hΦ c), wC_gC']
    obtain ⟨a, b, c⟩ := H.inv w hw z hz (hs' hzN)
    exact ⟨a, by rw [h3]; exact hN'.inv v _ hzN, c⟩
  ch ξ hξ hN := H.ch ξ hξ (hs' hN)
  one γ hγ hr := H.one γ hγ fun t ht => ⟨(hr t ht).1, hs' (hr t ht).2.1, (hr t ht).2.2⟩

include hL hF hW hΦ hp' in
theorem reach {N : Set (US P)} (hN : IsBl cs N) : Reach cs χ st m i Φ (fun z c => pzz c z) N := by
  classical
  intro z hz hzN hzr
  obtain ⟨y, S, ta, D⟩ := fib_ex hM χ hm2 hst hP hs hF hW
  set Pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ) := fun z c => pzz c z with hPv
  let ξt : ℝ → B → ℝ := fun a l => if l = i then 1 else a
  have hPt : ∀ a : ℝ, 0 ≤ a → Ptv Φ Pv (chS χ m (χ.colour i) (ξt a)) = fun c => uM (Φ c) (chS (pchi χ (P c)) m (χ.colour i) fun _ => a) := fun a ha => funext fun c => by
    show uM (Φ c) (pzz c _) = _
    rw [pzz_chS hM χ hm2 hst hP hs hL hF hW (fun l => by show 0 ≤ ξt a l; simp only [ξt]; split_ifs; exacts [zero_le_one, ha]) (by simp [ξt]) c]
    congr 2; funext l
    exact if_neg fun (h : l.1 = i) => (hP.cover i).2 ⟨c, h ▸ l.2⟩ (Finset.mem_singleton_self i)
  have hz0 : ∀ c, uM (Φ c) (chS (pchi χ (P c)) m (χ.colour i) fun _ => 0) = 0 := fun c => by
    have : chS (pchi χ (P c)) m (χ.colour i) (fun _ => (0 : ℝ)) = 0 := by
      have h0 : (0 : (P c →₀ ℝ) × (P c →₀ ℝ)) = (0, 0) := rfl
      unfold chS chZ chP; split_ifs
      · simp only [Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]; rw [← h0]; simp
      · simp
    rw [this]; exact uM_zero (pchi χ (P c)) (hΦ c)
  have cP : Continuous fun a : ℝ => (fun c => uM (Φ c) (chS (pchi χ (P c)) m (χ.colour i) fun _ => a) : US P) :=
    continuous_pi fun c => (uM (Φ c)).continuous.comp ((chS_cont (pchi χ (P c)) _).comp (continuous_pi fun _ => continuous_id))
  have hev : ∀ᶠ a : ℝ in 𝓝 0, (fun c => uM (Φ c) (chS (pchi χ (P c)) m (χ.colour i) fun _ => a) : US P) ∈ N :=
    cP.continuousAt.eventually (hN.op.mem_nhds (by have := hN.zero; rwa [← show (fun c => uM (Φ c) (chS (pchi χ (P c)) m (χ.colour i) fun _ => (0 : ℝ)) : US P) = 0 from funext hz0] at this))
  obtain ⟨a, a1, a2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hξ : ∀ l, 0 < ξt a l := fun l => by simp only [ξt]; split_ifs; exacts [one_pos, a2]
  set z0 := chS χ m (χ.colour i) (ξt a) with hz0'
  have z0S : z0 ∈ StV cs χ st m i := by
    obtain ⟨D', -, -, h⟩ := chS_st hM χ hm2 hst i
    exact (h (ξt a) fun l => (hξ l).le).2.2 (hξ i)
  have z0N : Ptv Φ Pv z0 ∈ N := by rw [hz0', hPt a (le_of_lt a2)]; exact a1
  have reg : ∀ {w}, w ∈ StV cs χ st m i → (¬ OnMir cs w ↔ ∀ k : Σ c, {b // b ∈ RR (pcs cs (P c))}, pr (F13.restrictMatrix M (P k.1)) k.2.1 (Ptv Φ Pv w k.1) ≠ 0) := fun {w} hw => by
    rw [mir_pz hM χ hm2 hst hP hs hF hW hw, not_exists]
    have h c := off_reg (hP.irr c) (pchi χ (P c)) hm2 (hs c) (hΦ c) (Ptv Φ Pv w c)
    constructor
    · intro h1 k
      have h2 := (h k.1).1 (by show ¬ OnMir _ ((uM (Φ k.1)).symm (uM (Φ k.1) (pzz k.1 w))); rw [Homeomorph.symm_apply_apply]; exact h1 k.1)
      exact h2 k.2
    · intro h1 c
      have h2 := (h c).2 fun b => h1 ⟨c, b⟩
      have h3 : (uM (Φ c)).symm (Ptv Φ Pv w c) = pzz c w := Homeomorph.symm_apply_apply _ _
      rwa [h3] at h2
  have z0r : ¬ OnMir cs z0 := (reg z0S).2 fun k => by
    obtain ⟨x0, k1, k2, -⟩ := pt_uM (hP.irr k.1) (pchi χ (P k.1)) hm2 (hs k.1) (hΦ k.1) (hp' k.1) (χ.colour i) (ξ := fun _ : P k.1 => a) fun _ => a2
    rw [hz0', hPt a (le_of_lt a2)]
    show pr _ _ (uM (Φ k.1) (chS (pchi χ (P k.1)) m (χ.colour i) fun _ => a)) ≠ 0
    rw [k2]
    exact reg_tube (hP.irr k.1) (pchi χ (P k.1)) m (zq_ne _ _) (OBEDGE.re2c_tube.2 k1) k.2.1 k.2.2
  let f : (Σ c, {b // b ∈ RR (pcs cs (P c))}) → US P →ₗ[ℂ] ℂ := fun k => (pr (F13.restrictMatrix M (P k.1)) k.2.1).toLinearMap.comp (LinearMap.proj k.1)
  obtain ⟨δ, d1, d2, d3, d4⟩ := conv_path hN.op (fun x hx y hy t ht => by
    have := hN.conv.add_smul_sub_mem hx hy ht
    rwa [← Complex.coe_smul] at this) f z0N hzN ((reg z0S).1 z0r) ((reg hz).1 hzr)
  have ho : IsOpen {q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ | 0 < q.2.re} := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  let yy : ℝ → ℂ := fun t => (1 - t : ℝ) * y z0 + (t : ℝ) * y z
  have hyy : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (yy t).re := fun t ht => by
    have h1 := D.yre z0 z0S
    have h2 := D.yre z hz
    show 0 < (((1 - t : ℝ) : ℂ) * y z0 + ((t : ℝ) : ℂ) * y z).re
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; simpa using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) h1.le) (mul_pos h h2)
  have cy : Continuous yy := by
    show Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ) * y z0 + ((t : ℝ) : ℂ) * y z
    fun_prop
  refine ⟨fun t => S (Qv Φ (δ t), yy t), ξt a, D.Sc.comp ((Qv_cont.comp d1).prodMk cy).continuousOn fun t ht => hyy t ht, fun t ht => ?_, hξ, ?_, ?_⟩
  · obtain ⟨m1, m2, m3⟩ := D.Ss (Qv Φ (δ t), yy t) (hyy t ht)
    have e : Ptv Φ Pv (S (Qv Φ (δ t), yy t)) = δ t := funext fun c => by
      show uM (Φ c) (Pv _ c) = _
      rw [m2]; exact Homeomorph.apply_symm_apply _ _
    exact ⟨m1, by rw [e]; exact (d4 t ht).1, (reg m1).2 fun k => by rw [e]; exact (d4 t ht).2 k⟩
  · show S (Qv Φ (δ 0), yy 0) = z0
    rw [d2, Qv_Ptv, show yy 0 = y z0 by simp [yy]]; exact D.Si _ z0S
  · show S (Qv Φ (δ 1), yy 1) = z
    rw [d3, Qv_Ptv, show yy 1 = y z by simp [yy]]; exact D.Si _ hz

/-- each neighbourhood of `0` contains a convex one that is invariant under `W'` -/
theorem bl_ex {N : Set (US P)} (hN : IsOpen N) (h0 : (0 : US P) ∈ N) : ∃ N', IsBl cs N' ∧ N' ⊆ N := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hN 0 h0
  have a1 : ∀ u : US P, aU (cs := cs) 1 u = u := fun u => funext fun c => CLHREAL.wC_one (pcs cs (P c)) (u c)
  have am : ∀ (v v' : ∀ c, F13.parabolic cs (P c)) (u : US P), aU (cs := cs) v (aU (cs := cs) v' u) = aU (cs := cs) (v * v') u := fun v v' u => funext fun c => (CLHREAL.wC_mul (pcs cs (P c)) (v c) (v' c) (u c)).symm
  have a0 : ∀ v : ∀ c, F13.parabolic cs (P c), aU (cs := cs) v (0 : US P) = 0 := fun v => funext fun c => map_zero _
  let Lv : (∀ c, F13.parabolic cs (P c)) → US P →ₗ[ℝ] US P := fun v => LinearMap.pi fun c => ((CLHREAL.wC (pcs cs (P c)) (v c)).toLinearMap.restrictScalars ℝ).comp (LinearMap.proj c)
  refine ⟨⋂ v : ∀ c, F13.parabolic cs (P c), aU (cs := cs) v ⁻¹' Metric.ball 0 ε, ⟨isOpen_iInter_of_finite fun v => Metric.isOpen_ball.preimage (aU_cont v), Set.mem_iInter.2 fun v => ?_, convex_iInter fun v => (convex_ball (0 : US P) ε).linear_preimage (Lv v), fun v u hu => Set.mem_iInter.2 fun v' => ?_⟩, fun u hu => hb ?_⟩
  · have h1 : aU (cs := cs) v (0 : US P) ∈ Metric.ball (0 : US P) ε := by rw [a0 v]; exact Metric.mem_ball_self hε
    exact h1
  · have h1 : aU (cs := cs) (v' * v) u ∈ Metric.ball (0 : US P) ε := Set.mem_iInter.1 hu (v' * v)
    rw [← am] at h1; exact h1
  · have h1 : aU (cs := cs) 1 u ∈ Metric.ball (0 : US P) ε := Set.mem_iInter.1 hu 1
    rwa [a1] at h1

end H

section Final

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- **Lemma A.15** for each small ball `B'`, all `m ≥ 2`, `g = q_j ∘ s`. Hand proof and fidelity: head of the file. -/
theorem lem_h_ball {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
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
            ∀ s, IsSec cs (zq χ m (χ.colour i) • re2c (TWM.fundW M i : B → ℝ)) P0 s → ∃ (B0 : Set (US P)) (h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ), IsBl cs B0 ∧
              ∀ B' ⊆ B0, IsBl cs B' → IsLemH cs χ st m i Φ Pv p P0 s B' h ∧ Reach cs χ st m i Φ Pv B' := by
  have hm : 1 ≤ m := by omega
  obtain ⟨-, h⟩ := LINKM.unitProof_LINKM B W M cs hM χ m hm st hst
  obtain ⟨κ, τ, hL, -, hF, hW⟩ := h i r P hP s' hs
  refine ⟨_, _, _, projW cs hM χ m hm2 st hst i r P hP s' hs κ τ hL hF hW, MPO.period B W M cs hM χ m hm2 st hst, fun c => MPO.period _ _ _ (pcs cs (P c)) (hP.irr c) (pchi χ (P c)) m hm2 (s' c) (hs c), fun Φ' Φ hH hΦ =>
    ⟨pnorm_ex hM χ hm2 hst hH, fun c => pnorm_ex (hP.irr c) (pchi χ (P c)) hm2 (hs c) (hΦ c), fun p p' hp hp' => ⟨pc_ex hM χ hm hP hp.wf fun c => (hp' c).wf, fun t P0 hQ => ⟨ps_ex hM χ hP hQ, fun s hξ => ?_⟩⟩⟩⟩
  obtain ⟨N, h, H⟩ := lem_h_pz hM χ hm2 hst hP hs hL hF hW hH hΦ hp hp' hQ hξ
  obtain ⟨B0, hB, hBN⟩ := bl_ex (cs := cs) H.nb.1 H.nb.2.1
  exact ⟨B0, h, hB, fun B' h1 h2 => ⟨mono_h hM χ hm2 hst hP hs hF hW hΦ H h2 (h1.trans hBN), reach hM χ hm2 hst hP hs hL hF hW hΦ hp' h2⟩⟩

end Final

end PLZ5
