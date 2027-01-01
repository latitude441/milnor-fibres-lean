/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SmulRealNorm
public import Library.MilnorTools.AlPowSj
public import Library.MilnorTools.CommZero
public import Library.MilnorTools.FrameNhds
public import Library.MilnorTools.SignConst
public import Library.MilnorTools.LiftOfFlat

@[expose] public section

/-!
# The solutions near a vertex of the chamber and the solutions of the parabolic subgroups

HAND PROOF. `ω_j` is the vertex of the chamber at the node `j`, the sets `P_c` are the components of the diagram without `j`, and `p_c` is a local form at `ω_j`: a holomorphic map to the space of `W_c` whose derivative at `ω_j` is `t_c > 0` times the orthogonal projection, that carries mirrors to mirrors and pulls solutions back to solutions (`IsLoc`). `q_l` and `q'_l` are the edge bases for
`W` and for `W_c`.
(1) `IsLoc.ratio`: near `ω_j` a root of `W_c` at `p_c(x)` is `t_c` times the same root at `x`, up to a small relative error. So `p_c` carries a sector near `ω_j` into the tube of `W_c` (`IsLoc.sec`).
(2) `One.comb`: `q'_l ∘ p_c` is a combination of the edge functions `q_i`. By the values at the walls only `q_l` occurs (`One.coef`). The factor is a positive number: compare both sides at `ω_j + s ρ` for `s → 0`, with the homogeneity of the solutions (`One.lim`, `One.pos`). So `q_l = ρ_l (q'_l ∘ p_c)` on each sector, `ρ_l > 0` (`One.mult`).
(3) `One.num`: `p_c` commutes with the simple reflections, so the half turns of the two sides agree, and their numbers satisfy `ρ_i a = ρ_l a'`. This gives `unitProof_S3`. For odd `m` and bases with the same normal numbers the ratios are constant along the bonds, so they are constant on the connected component (`con_const`), and a new factor of `p_c` makes them `1`
(`unitProof_S3ONE`).
(4) Real forms: a sum of pull backs of solutions `f_c` is in the real form of `W` exactly if each `f_c` is in the real form of `W_c`. This holds at a point of the tube by (2) (`Dat.q1_base`). It is locally constant on the regular points (`q1_nb`), and the regular points of a ball are connected (`reg_conn`, `propag`), so it holds at all regular points near `ω_j` (`Dat.q1`).
(5) A solution near `x` tends to `0` at `ω_j` along the segment exactly if it is a sum of pull backs. The pull backs tend to `0` (`IsLoc.seg`, `Dat.ins`). Modulo them the solutions are the multiples of one solution (`Dat.p2`), and some solution does not tend to `0`, because `q_j` has the limit `1` (`cl_not`, `ex_not`). So `Dat.q3`, and with (4) `unitProof_S4`.
(6) `unitProof_DAT`: such data exist for each node, with all `t_c = 1`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/


open Topology Filter

namespace VEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR)

open FUSSLINK (pcs pchi Comps em)

open ORTHM (IsEdgeBasism)

open HREALM (IsTurnm IsRealFormm)

open OBEDGE (tube)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `P` is a LOCAL FORM at the point `z` for the set `K` of nodes, with the factor `t > 0`: `P` is holomorphic near `z`, `P(z) = 0`, `dP(z)` is `t` times the orthogonal projection on `V_K`; mirrors of `W_K` go to mirrors and only they;
`f ∘ P` is a solution of level `m` for `W` for each solution `f` of level `m` for `W_K`; `P` commutes with the symmetries that fix `z`. For `t = 1` this is `LF.LForm`, the conclusion of `CXV.form_ex`; `s • P` has the factor `s t`. -/
structure IsLoc (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (K : Set B) (z : B → ℂ) (t : ℝ) (P : (B → ℂ) → K → ℂ) : Prop where
  pos : 0 < t
  an : AnalyticAt ℂ P z
  zero : P z = 0
  der : HasFDerivAt P ((t : ℂ) • CXV.prL cs K) z
  mir : ∀ᶠ x in 𝓝 z, ∀ b ∈ RR (pcs cs K), pr (F13.restrictMatrix M K) b (P x) = 0 ↔ pr M (em K b) x = 0
  sol : ∀ᶠ x in 𝓝 z, (∀ b ∈ RR cs, pr M b x ≠ 0) → ∀ f, IsSolm (pcs cs K) (pchi χ K) m f (P x) → IsSolm cs χ m (fun y => f (P y)) x
  eqv : ∀ g g' σ, LF.Eqv (CXV.aF cs m) (CXV.vF cs m) (CXV.incL K) (CXV.prL cs K) z g g' σ → ∀ᶠ x in 𝓝 z, P (g x) = g' (P x)

/-- the sector `|Im α_i| ≤ k Re α_i`, `Re α_i > 0`, for all simple roots `α_i`, `i` not `j`. It contains the real points with `α_i > 0`, `i` not `j`. -/
def Sec (M : CoxeterMatrix B) (j : B) (k : ℝ) : Set (B → ℂ) := {x | ∀ i, i ≠ j → 0 < (pr M (simpleRoot i) x).re ∧ |(pr M (simpleRoot i) x).im| ≤ k * (pr M (simpleRoot i) x).re}

/-- the solution `f` near `x` TENDS TO 0 AT `z`: the continuation `F` of `f` along the segment from `x` to `z` (without `z`) tends to `0` at `z` -/
def Tends0 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (z : B → ℂ) (f : (B → ℂ) → ℂ) (x : B → ℂ) : Prop :=
  ∃ F : (B → ℂ) → ℂ, (∀ s : ℝ, 0 < s → s ≤ 1 → IsSolm cs χ m F (z + (s : ℂ) • (x - z))) ∧ F =ᶠ[𝓝 x] f ∧ Tendsto (fun s : ℝ => F (z + (s : ℂ) • (x - z))) (𝓝[>] 0) (𝓝 0)

/-- THE DATA at the vertex: the node `j`, the point `z = ω_j`, the components `P c` of the diagram without `j`, the edge bases `q` of `W` and `q' c` of `W_c`, local forms `p c` with the factors `t c` -/
structure Dat (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (j : B) {r : ℕ} (P : Fin r → Set B) (ω : B → B →₀ ℝ) (q : B → (B → ℂ) → ℂ) (ω' : ∀ c, P c → P c →₀ ℝ) (q' : ∀ c, P c → (P c → ℂ) → ℂ)
    (t : Fin r → ℝ) (p : ∀ c, (B → ℂ) → P c → ℂ) : Prop where
  irr : IsIrreducible M
  hm : 1 ≤ m
  comps : Comps M {j} P
  wt : F8.IsFundamentalWeights M ω
  edge : IsEdgeBasism cs χ m ω q
  wt' : ∀ c, F8.IsFundamentalWeights (F13.restrictMatrix M (P c)) (ω' c)
  edge' : ∀ c, IsEdgeBasism (pcs cs (P c)) (pchi χ (P c)) m (ω' c) (q' c)
  loc : ∀ c, IsLoc cs χ m (P c) (cv (ω j)) (t c) (p c)

end Def

/-- **(S3) THE EDGE FUNCTIONS NEAR THE VERTEX.** There are numbers `ρ_l > 0`, `l` not `j`, such that `q_l = ρ_l · (q'_l ∘ P_c)` on each sector near `z = ω_j`, `l` a node of the component `c`; there `P_c(x)` is in the tube of `W_c`.
The numbers of the half turns: if `a`, `a'` are the numbers of the half turn at the wall `i` of `q_l` and of `q'_l`, then `ρ_i a = ρ_l a'`. -/
def UNIT_S3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (j : B) (r : ℕ) (P : Fin r → Set B) ω q ω' q' t p, Dat cs χ m j P ω q ω' q' t p →
    ∃ ρ : ∀ c, P c → ℝ, (∀ c l, 0 < ρ c l) ∧
      (∀ k : ℝ, ∀ᶠ x in 𝓝 (cv (ω j)), x ∈ Sec M j k → x ∈ tube M ∧ ∀ c, p c x ∈ tube (F13.restrictMatrix M (P c)) ∧ ∀ l : P c, q l.1 x = (ρ c l : ℂ) * q' c l (p c x)) ∧
      ∀ c (i l : P c) (a a' : ℂ), IsTurnm cs χ m 1 i.1 (q l.1) (fun z => q l.1 z + a * q i.1 z) → IsTurnm (pcs cs (P c)) (pchi χ (P c)) m 1 i (q' c l) (fun z => q' c l z + a' * q' c i z) → (ρ c i : ℂ) * a = ρ c l * a'

/-- **(S3) ONE FACTOR FOR EACH COMPONENT**, odd `m`: if `s_l q_l` and `s'_l q'_l` (`s, s' > 0`) have the bond numbers `2 cos(π/m_il)` as numbers of the half turns, then there are local forms `P_c`, with new factors, such that `s_l q_l = s'_l (q'_l ∘ P_c)` near `ω_j` on each sector, for all `l` not `j`. -/
def UNIT_S3ONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (j : B) (r : ℕ) (P : Fin r → Set B) ω q ω' q' t p, Dat cs χ m j P ω q ω' q' t p →
    ∀ (d : B → B → ℝ) (d' : ∀ c, P c → P c → ℝ), ENDSM.TDo cs χ m q d → (∀ c, ENDSM.TDo (pcs cs (P c)) (pchi χ (P c)) m (q' c) (d' c)) →
    ∀ (s : B → ℝ) (s' : ∀ c, P c → ℝ) (e : ℝ), e ≠ 0 → (∀ l, 0 < s l) → (∀ c l, 0 < s' c l) → (∀ i l, i ≠ l → s l * (e * d i l) = 2 * Real.cos (Real.pi / M i l) * s i) → (∀ c (i l : P c), i ≠ l → s' c l * (e * d' c i l) = 2 * Real.cos (Real.pi / M i.1 l.1) * s' c i) →
    ∃ θ : Fin r → ℝ, (∀ c, 0 < θ c) ∧ (∀ c, IsLoc cs χ m (P c) (cv (ω j)) (θ c * t c) fun x => (θ c : ℂ) • p c x) ∧
      ∀ k : ℝ, ∀ᶠ x in 𝓝 (cv (ω j)), x ∈ Sec M j k → ∀ c, (θ c : ℂ) • p c x ∈ tube (F13.restrictMatrix M (P c)) ∧ ∀ l : P c, (s l.1 : ℂ) * q l.1 x = (s' c l : ℂ) * q' c l ((θ c : ℂ) • p c x)

/-- **(S4) THE REAL FORM NEAR THE VERTEX.** `R`, `R'_c` real forms of the solutions for `W`, `W_c` that are on the tubes over the chambers the real spans of `u_l q_l`, `u_l q'_l`. Then for each regular point `x` near `z = ω_j` each `P_c(x)` is regular, and
(1) for solutions `f_c` near `P_c(x)`: `Σ_c f_c ∘ P_c ∈ R(x)` if and only if `f_c ∈ R'_c(P_c(x))` for all `c`;
(2) the pull back `f ∘ P_c` of `f ∈ R'_c(P_c(x))` is in `R(x)`;
(3) a solution `f` near `x` tends to `0` at `z` if and only if it is `Σ_c f_c ∘ P_c` with solutions `f_c`;
(4) `f ∈ R(x)` tends to `0` at `z` if and only if it is `Σ_c f_c ∘ P_c` with `f_c ∈ R'_c(P_c(x))`. -/
def UNIT_S4 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (j : B) (r : ℕ) (P : Fin r → Set B) ω q ω' q' t p, Dat cs χ m j P ω q ω' q' t p →
    ∀ (u : B → ℂ), (∀ i, u i ≠ 0) → ∀ R, IsRealFormm cs χ m R → FLOWM.SpanOn cs u q R →
    ∀ R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ), (∀ c, IsRealFormm (pcs cs (P c)) (pchi χ (P c)) m (R' c)) → (∀ c, FLOWM.SpanOn (pcs cs (P c)) (fun l : P c => u l.1) (q' c) (R' c)) →
    ∀ᶠ x in 𝓝 (cv (ω j)), ∀ e : Reg cs, vc cs e.1 = x → ∃ e' : ∀ c, Reg (pcs cs (P c)), (∀ c, vc (pcs cs (P c)) (e' c).1 = p c x) ∧
      (∀ f : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f c) (p c x)) → ((fun y => ∑ c, f c (p c y)) ∈ R e ↔ ∀ c, f c ∈ R' c (e' c))) ∧
      (∀ c, ∀ f ∈ R' c (e' c), (fun y => f (p c y)) ∈ R e) ∧
      (∀ f, IsSolm cs χ m f x → (Tends0 cs χ m (cv (ω j)) f x ↔ ∃ g : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (g c) (p c x)) ∧ ∀ᶠ y in 𝓝 x, f y = ∑ c, g c (p c y))) ∧
      ∀ f ∈ R e, (Tends0 cs χ m (cv (ω j)) f x ↔ ∃ g : ∀ c, (P c → ℂ) → ℂ, (∀ c, g c ∈ R' c (e' c)) ∧ ∀ᶠ y in 𝓝 x, f y = ∑ c, g c (p c y))

end VEDGE

namespace VEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR mem_RR one_RR simple_RR)

open CLHREAL (pr_cv)

open FUSSLINK (pcs pchi Comps em)

open ORTHM (IsEdgeBasism)

open HREALM (IsTurnm IsRealFormm)

open OBEDGE (tube)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {K : Set B} {z : B → ℂ} {t : ℝ} {P : (B → ℂ) → K → ℂ}

theorem of_form (hm : 1 ≤ m) (L : LF.LForm (CXV.aF cs m) (CXV.vF cs m) ((m : ℝ) * χ.order) (CXV.aF (pcs cs K) m) (CXV.vF (pcs cs K) m) ((m : ℝ) * (pchi χ K).order) (CXV.jF cs m K) (CXV.incL K) (CXV.prL cs K) z P) : IsLoc cs χ m K z 1 P where
  pos := one_pos
  an := L.an
  zero := L.zero
  der := by rw [Complex.ofReal_one, one_smul]; exact L.der
  mir := by
    filter_upwards [L.mir] with x hx b hb
    exact hx (⟨b, hb⟩, ⟨0, hm⟩)
  sol := by
    filter_upwards [L.sol] with x hx hr f hf
    exact (CXV.sm_iff cs m χ _ _).2 (hx (fun i => hr _ i.1.2) f ((CXV.sm_iff (pcs cs K) m (pchi χ K) f _).1 hf))
  eqv := L.eqv

/-- a positive factor -/
theorem IsLoc.smul (L : IsLoc cs χ m K z t P) {s : ℝ} (hs : 0 < s) : IsLoc cs χ m K z (s * t) fun x => (s : ℂ) • P x where
  pos := mul_pos hs L.pos
  an := L.an.const_smul (c := (s : ℂ))
  zero := by rw [L.zero, smul_zero]
  der := by rw [Complex.ofReal_mul, mul_smul]; exact L.der.const_smul (s : ℂ)
  mir := by
    filter_upwards [L.mir] with x hx b hb
    rw [map_smul, smul_eq_zero, ← hx b hb]
    exact ⟨fun h => h.resolve_left (by exact_mod_cast hs.ne'), Or.inr⟩
  sol := by
    filter_upwards [L.sol] with x hx hr f hf
    exact hx hr _ (ENDSM.sol_scale (s : ℂ) hf)
  eqv := fun g g' σ Q => by
    filter_upwards [L.eqv g g' σ Q] with x hx
    rw [hx, map_smul]

theorem IsLoc.pz (L : IsLoc cs χ m K z t P) {b : K →₀ ℝ} (hb : b ∈ RR (pcs cs K)) : pr M (em K b) z = 0 := (L.mir.self_of_nhds b hb).1 (by rw [L.zero, map_zero])

/-- **RATIO**: `a'_b(P x) = t a_b(x) (1 + small)` near `z`, for all roots of `W_K` -/
theorem IsLoc.ratio (L : IsLoc cs χ m K z t P) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in 𝓝 z, ∀ b ∈ RR (pcs cs K), ‖pr (F13.restrictMatrix M K) b (P x) - t * pr M (em K b) x‖ ≤ ε * ‖pr M (em K b) x‖ := by
  refine (Filter.eventually_all_finset _).2 fun b hb => ?_
  set v : B → ℂ := cv (em K b) with hv
  have h1 : pr M (em K b) v = 1 := by rw [hv, pr_cv, one_RR cs (CXV.em_RR cs hb), Complex.ofReal_one]
  let g : (B → ℂ) → ℂ := fun x => pr (F13.restrictMatrix M K) b (P x) - t * pr M (em K b) x
  have hP : HasStrictFDerivAt P ((t : ℂ) • CXV.prL cs K) z := by have := L.an.hasStrictFDerivAt; rwa [L.der.fderiv] at this
  have hg : HasStrictFDerivAt g (0 : (B → ℂ) →L[ℂ] ℂ) z := by
    have h2 := ((pr (F13.restrictMatrix M K) b).hasStrictFDerivAt.comp z hP).sub (((pr M (em K b)).hasStrictFDerivAt (x := z)).const_mul (t : ℂ))
    refine h2.congr_fderiv ?_
    ext x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul, CXV.proj_pr (CXV.prL_spec cs K), sub_self, ContinuousLinearMap.zero_apply]
  have hn : 0 < ‖v‖ + 1 := by positivity
  have h3 := hg.isLittleO.def (div_pos hε hn)
  have hy : Continuous fun x : B → ℂ => x - pr M (em K b) x • v := by fun_prop
  have hyz : z - pr M (em K b) z • v = z := by rw [L.pz hb, zero_smul, sub_zero]
  have hy1 : Tendsto (fun x : B → ℂ => (x, x - pr M (em K b) x • v)) (𝓝 z) (𝓝 (z, z)) := by
    have := (continuous_id.prodMk hy).tendsto z; rwa [id, hyz] at this
  have hy2 : Tendsto (fun x : B → ℂ => x - pr M (em K b) x • v) (𝓝 z) (𝓝 z) := by have := hy.tendsto z; rwa [hyz] at this
  filter_upwards [hy1.eventually h3, hy2.eventually L.mir] with x hx hx2
  have h4 : pr M (em K b) (x - pr M (em K b) x • v) = 0 := by rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self]
  have h5 : g (x - pr M (em K b) x • v) = 0 := by show _ - _ * _ = _; rw [(hx2 b hb).2 h4, h4, mul_zero, sub_zero]
  simp only [ContinuousLinearMap.zero_apply, sub_zero] at hx
  rw [h5, sub_zero, sub_sub_cancel, norm_smul] at hx
  refine hx.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  nlinarith [mul_nonneg hε.le (norm_nonneg (pr M (em K b) x)), norm_nonneg v]

/-- the simple root `i` of `W_K` -/
theorem IsLoc.ratio' (L : IsLoc cs χ m K z t P) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in 𝓝 z, ∀ i : K, ‖pr (F13.restrictMatrix M K) (simpleRoot i) (P x) - t * pr M (simpleRoot i.1) x‖ ≤ ε * ‖pr M (simpleRoot i.1) x‖ := by
  filter_upwards [L.ratio hε] with x hx i
  have := hx _ (simple_RR (pcs cs K) i)
  rwa [FUSSLINK.em_simple] at this

/-- a sector goes to the tube of `W_K` -/
theorem IsLoc.sec (L : IsLoc cs χ m K z t P) (k : ℝ) : ∀ᶠ x in 𝓝 z, (∀ i : K, 0 < (pr M (simpleRoot i.1) x).re ∧ |(pr M (simpleRoot i.1) x).im| ≤ k * (pr M (simpleRoot i.1) x).re) → P x ∈ tube (F13.restrictMatrix M K) := by
  have ht := L.pos
  have hk : 0 < 2 * (1 + |k|) := by positivity
  filter_upwards [L.ratio' (div_pos ht hk)] with x hx h i
  obtain ⟨h1, h2⟩ := h i
  set a := pr M (simpleRoot i.1) x
  have h3 : ‖a‖ ≤ (1 + |k|) * a.re := by
    refine (Complex.norm_le_abs_re_add_abs_im a).trans ?_
    rw [abs_of_pos h1]
    nlinarith [le_abs_self k]
  have h4 := (Complex.abs_re_le_norm _).trans (hx i)
  rw [Complex.sub_re, Complex.re_ofReal_mul] at h4
  have h5 : t / (2 * (1 + |k|)) * ‖a‖ ≤ t / 2 * a.re := by
    refine (mul_le_mul_of_nonneg_left h3 (div_pos ht hk).le).trans (le_of_eq ?_)
    have : (1 + |k|) ≠ 0 := by positivity
    field_simp
  have h6 := (abs_le.1 (h4.trans h5)).1
  nlinarith [mul_pos ht h1]

end A

end VEDGE

namespace VEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR mem_RR one_RR simple_RR)

open CLHREAL (pr_cv cv_add cv_smul om_cCh lc)

open FUSSLINK (pcs pchi Comps em)

open ORTHM (IsEdgeBasism)

open HREALM (IsTurnm IsRealFormm EBm)

open OBEDGE (tube oCh cCh re2c prR pr_re2c prR_coe re2c_tube isOpen_tube convex_tube)

open CLBOUND (closure_tube re2c_cl cv_re2c)

open CLORTH (PP)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section Pt

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {j : B} {ω : B → B →₀ ℝ}

/-- the vector with `(α_i, ·) = 1` for all `i` -/
noncomputable def rh (ω : B → B →₀ ℝ) : B →₀ ℝ := ∑ i, ω i

theorem rh_val (hω : F8.IsFundamentalWeights M ω) (i : B) : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (rh ω) = 1 := by
  unfold rh
  have h : ∀ k, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (ω k) = if i = k then 1 else 0 := fun k => hω k i
  rw [map_sum, Finset.sum_congr rfl fun k _ => h k, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]

theorem om_val (hω : F8.IsFundamentalWeights M ω) (i : B) : pr M (simpleRoot i) (cv (ω j)) = if i = j then 1 else 0 := by
  have h : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (ω j) = if i = j then 1 else 0 := hω j i
  rw [pr_cv, h]; split_ifs <;> simp

/-- the point `y + s ρ`, `y` real -/
noncomputable def xx (ω : B → B →₀ ℝ) (y : B → ℝ) (s : ℝ) : B → ℂ := re2c y + (s : ℂ) • cv (rh ω)

theorem xx_val (hω : F8.IsFundamentalWeights M ω) (y : B → ℝ) (s : ℝ) (i : B) : pr M (simpleRoot i) (xx ω y s) = ((prR M (simpleRoot i) y + s : ℝ) : ℂ) := by
  unfold xx
  rw [map_add, map_smul, pr_re2c, pr_cv, rh_val hω]; simp

theorem xx_zero (y : B → ℝ) : xx ω y 0 = re2c y := by simp [xx]

theorem xx_cont (y : B → ℝ) : Continuous (xx ω y) := by unfold xx; fun_prop

/-- the open sector -/
def SecO (M : CoxeterMatrix B) (j : B) (k : ℝ) : Set (B → ℂ) := {x | ∀ i, i ≠ j → 0 < (pr M (simpleRoot i) x).re ∧ |(pr M (simpleRoot i) x).im| < k * (pr M (simpleRoot i) x).re}

theorem secO_open (k : ℝ) : IsOpen (SecO M j k) := by
  have : SecO M j k = ⋂ i, {x | i ≠ j → 0 < (pr M (simpleRoot i) x).re ∧ |(pr M (simpleRoot i) x).im| < k * (pr M (simpleRoot i) x).re} := by ext; simp [SecO]
  rw [this]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases h : i = j
  · have : {x : B → ℂ | i ≠ j → 0 < (pr M (simpleRoot i) x).re ∧ |(pr M (simpleRoot i) x).im| < k * (pr M (simpleRoot i) x).re} = Set.univ := by ext; simp [h]
    rw [this]; exact isOpen_univ
  · have : {x : B → ℂ | i ≠ j → 0 < (pr M (simpleRoot i) x).re ∧ |(pr M (simpleRoot i) x).im| < k * (pr M (simpleRoot i) x).re} = {x | 0 < (pr M (simpleRoot i) x).re} ∩ {x | |(pr M (simpleRoot i) x).im| < k * (pr M (simpleRoot i) x).re} := by ext; simp [h]
    rw [this]
    exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

theorem secO_convex (k : ℝ) : Convex ℝ (SecO M j k) := by
  intro x hx y hy a b ha hb hab i hi
  obtain ⟨h1, h2⟩ := hx i hi
  obtain ⟨h3, h4⟩ := hy i hi
  have e : pr M (simpleRoot i) (a • x + b • y) = (a : ℂ) * pr M (simpleRoot i) x + (b : ℂ) * pr M (simpleRoot i) y := by
    rw [show a • x + b • y = (a : ℂ) • x + (b : ℂ) • y by ext; simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [e, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  have h5 := abs_add_le (a * (pr M (simpleRoot i) x).im) (b * (pr M (simpleRoot i) y).im)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h5
  rcases ha.eq_or_lt with h | h
  · have hb1 : b = 1 := by linarith
    subst hb1; rw [← h] at h5 ⊢; constructor
    · linarith
    · linarith
  · refine ⟨by nlinarith [mul_pos h h1, mul_nonneg hb h3.le], h5.trans_lt ?_⟩
    nlinarith [mul_lt_mul_of_pos_left h2 h, mul_le_mul_of_nonneg_left h4.le hb]

theorem sec_le {k : ℝ} {x : B → ℂ} (h : x ∈ Sec M j k) : x ∈ SecO M j (|k| + 1) := fun i hi => by
  obtain ⟨h1, h2⟩ := h i hi
  exact ⟨h1, h2.trans_lt (by nlinarith [le_abs_self k])⟩

theorem secO_sec {k : ℝ} {x : B → ℂ} (h : x ∈ SecO M j k) : x ∈ Sec M j k := fun i hi => ⟨(h i hi).1, (h i hi).2.le⟩

theorem xx_sec (hω : F8.IsFundamentalWeights M ω) {y : B → ℝ} (hy : ∀ i, 0 ≤ prR M (simpleRoot i) y) {s k : ℝ} (hs : 0 < s) (hk : 0 < k) : xx ω y s ∈ SecO M j k := fun i _ => by
  have := hy i
  rw [xx_val hω, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
  exact ⟨by linarith, by positivity⟩

/-- near `ω_j` a sector is in the tube -/
theorem near_tube (hω : F8.IsFundamentalWeights M ω) (k : ℝ) : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), x ∈ SecO M j k → x ∈ tube M := by
  have h1 : Continuous fun x : B → ℂ => (pr M (simpleRoot j) x).re := by fun_prop
  have h2 : 0 < (pr M (simpleRoot j) (cv (ω j))).re := by rw [om_val hω, ite_eq_left rfl]; exact one_pos
  filter_upwards [h1.continuousAt.eventually (lt_mem_nhds h2)] with x hx h i
  by_cases hi : i = j
  · rw [hi]; exact hx
  · exact (h i hi).1

theorem rr_ne {x : B → ℂ} (hx : x ∈ LINEZ.RegC cs) : ∀ b ∈ RR cs, pr M b x ≠ 0 := fun b hb => by
  rcases CLBOUND.PR_or cs ((mem_RR cs).1 hb) with h | h
  · obtain ⟨u, rfl, hu⟩ := CLBOUND.PR_lbl cs h
    exact hx u hu
  · obtain ⟨u, e, hu⟩ := CLBOUND.PR_lbl cs h
    have := hx u hu
    rw [e, CLHREAL.pr_neg] at this
    exact neg_ne_zero.1 this

end Pt

end VEDGE

namespace VEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR mem_RR one_RR simple_RR)

open CLHREAL (pr_cv cv_add cv_smul om_cCh lc)

open FUSSLINK (pcs pchi Comps em)

open ORTHM (IsEdgeBasism)

open HREALM (IsTurnm IsRealFormm EBm)

open OBEDGE (tube oCh cCh re2c prR pr_re2c prR_coe re2c_tube isOpen_tube convex_tube)

open CLBOUND (closure_tube re2c_cl cv_re2c)

open CLORTH (PP)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section C

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {j : B} {K : Set B} {t : ℝ} {P : (B → ℂ) → K → ℂ}

variable {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {ω' : K → K →₀ ℝ} {q' : K → (K → ℂ) → ℂ}

/-- the data for one component `K` -/
structure One (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (j : B) (K : Set B) (t : ℝ) (P : (B → ℂ) → K → ℂ) (ω : B → B →₀ ℝ) (q : B → (B → ℂ) → ℂ) (ω' : K → K →₀ ℝ) (q' : K → (K → ℂ) → ℂ) : Prop where
  hM : IsIrreducible M
  hm : 1 ≤ m
  hω : F8.IsFundamentalWeights M ω
  hq : IsEdgeBasism cs χ m ω q
  hK : ∀ i ∈ K, i ≠ j
  hM' : IsIrreducible (F13.restrictMatrix M K)
  hω' : F8.IsFundamentalWeights (F13.restrictMatrix M K) ω'
  hq' : IsEdgeBasism (pcs cs K) (pchi χ K) m ω' q'
  L : IsLoc cs χ m K (cv (ω j)) t P

variable (O : One cs χ m j K t P ω q ω' q')

include O

/-- a good ball for the sector `k` -/
theorem One.good (k : ℝ) : ∃ δ > 0, ∀ x ∈ Metric.ball (cv (ω j) : B → ℂ) δ, (x ∈ SecO M j k → x ∈ tube M ∧ P x ∈ tube (F13.restrictMatrix M K) ∧ ∀ l, IsSolm cs χ m (fun y => q' l (P y)) x) ∧ ContinuousAt P x ∧
    ∀ i : K, pr (F13.restrictMatrix M K) (simpleRoot i) (P x) = 0 ↔ pr M (simpleRoot i.1) x = 0 := by
  have h : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), (x ∈ SecO M j k → x ∈ tube M ∧ P x ∈ tube (F13.restrictMatrix M K) ∧ ∀ l, IsSolm cs χ m (fun y => q' l (P y)) x) ∧ ContinuousAt P x ∧
      ∀ i : K, pr (F13.restrictMatrix M K) (simpleRoot i) (P x) = 0 ↔ pr M (simpleRoot i.1) x = 0 := by
    filter_upwards [near_tube O.hω k, O.L.sec k, O.L.sol, O.L.an.eventually_analyticAt, O.L.mir] with x h1 h2 h3 h4 h5
    refine ⟨fun hx => ?_, h4.continuousAt, fun i => ?_⟩
    · have a1 := h1 hx
      have a2 := h2 fun i => secO_sec hx i.1 (O.hK _ i.2)
      exact ⟨a1, a2, fun l => h3 (rr_ne (CLORTH.tube_reg cs O.hM χ a1)) _ ((O.hq'.1 l).1 _ a2)⟩
    · have := h5 _ (simple_RR (pcs cs K) i)
      rwa [FUSSLINK.em_simple] at this
  obtain ⟨δ, h1, h2⟩ := Metric.eventually_nhds_iff_ball.1 h
  exact ⟨δ, h1, h2⟩

/-- the point `ω_j + s ρ` is near `ω_j` -/
theorem One.xx_near {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ s : ℝ in 𝓝[>] 0, xx ω (ω j : B → ℝ) s ∈ Metric.ball (cv (ω j) : B → ℂ) δ := by
  have h1 := (xx_cont (ω := ω) (ω j : B → ℝ)).tendsto 0
  rw [xx_zero, ← cv_re2c] at h1
  exact (h1.eventually (Metric.ball_mem_nhds _ hδ)).filter_mono nhdsWithin_le_nhds

/-- on the sector `1` the pull back is a combination of the edge functions -/
theorem One.comb (l : K) : ∃ c : B → ℂ, ∃ δ > 0, ∀ x ∈ Metric.ball (cv (ω j) : B → ℂ) δ, x ∈ SecO M j 1 → q' l (P x) = ∑ i, c i * q i x := by
  obtain ⟨δ, hδ, h⟩ := O.good 1
  obtain ⟨q₀, E⟩ := HREALM.ex_model' cs O.hm O.hM O.hω O.hq
  obtain ⟨g1, g2, g3, -⟩ := BOUNDM.good_tube cs χ m O.hM
  obtain ⟨s, hs, hs0⟩ := ((O.xx_near hδ).and self_mem_nhdsWithin).exists
  have hxs : xx ω (ω j : B → ℝ) s ∈ SecO M j 1 := xx_sec O.hω (om_cCh O.hω j) hs0 one_pos
  obtain ⟨F, F1, F2⟩ := HREALM.sol_ext cs χ m O.hM g1 g2 g3 ((secO_open (j := j) 1).inter Metric.isOpen_ball) ((secO_convex 1).inter (convex_ball _ _)) (((h _ hs).1 hxs).1) (⟨hxs, hs⟩ : _ ∈ SecO M j 1 ∩ Metric.ball (cv (ω j)) δ)
    (f := fun y => q' l (P y)) fun x hx => ((h x hx.2).1 hx.1).2.2 l
  obtain ⟨c, hc⟩ := HREALM.lc_ex cs O.hm O.hM O.hω E F1
  exact ⟨c, δ, hδ, fun x hx hx' => by rw [← F2 x ⟨hx', hx⟩ ((h x hx).1 hx').1, hc x ((h x hx).1 hx').1]; rfl⟩

/-- only the function of the node `l` occurs -/
theorem One.coef {l : K} {c : B → ℂ} {δ : ℝ} (hδ : 0 < δ) (h : ∀ x ∈ Metric.ball (cv (ω j) : B → ℂ) δ, x ∈ SecO M j 1 → q' l (P x) = ∑ i, c i * q i x) : ∀ i, i ≠ l.1 → c i = 0 := by
  obtain ⟨q₀, E'⟩ := HREALM.ex_model' (pcs cs K) O.hm O.hM' O.hω' O.hq'
  obtain ⟨H, hH⟩ := ORTHM.PP_homeo cs O.hm O.hM O.hω O.hq
  obtain ⟨δ', hδ', g⟩ := O.good 1
  have hlj : l.1 ≠ j := O.hK _ l.2
  have key : ∀ i₀, i₀ ≠ l.1 → ∀ᶠ s : ℝ in 𝓝 0, (∑ i, c i * ((if i = j then 1 else 0 : ℝ) + |s| * (if i = i₀ then 1 else 0 : ℝ) : ℝ) : ℂ) = 0 := fun i₀ hi₀ => by
    let Y : ℝ → {y : B → ℝ // ∀ j, 0 ≤ y j} := fun s => ⟨fun i => (if i = j then 1 else 0) + |s| * (if i = i₀ then 1 else 0), fun i => by positivity⟩
    have hY : Continuous Y := Continuous.subtype_mk (continuous_pi fun i => by fun_prop) _
    let y : ℝ → B → ℝ := fun s => (H.symm (Y s)).1
    have hy : Continuous y := continuous_subtype_val.comp (H.symm.continuous.comp hY)
    have hyC : ∀ s, y s ∈ cCh M := fun s => (H.symm (Y s)).2
    have hyP : ∀ s i, PP q (y s) i = (if i = j then 1 else 0) + |s| * (if i = i₀ then 1 else 0) := fun s i => by
      have := hH (H.symm (Y s)); rw [H.apply_symm_apply] at this; exact (congrFun this i).symm
    have hy0 : y 0 = (ω j : B → ℝ) := by
      refine ORTHM.PP_inj cs O.hm O.hM O.hω O.hq (hyC 0) (om_cCh O.hω j) (funext fun i => ?_)
      rw [hyP]
      show _ = (q i (re2c (ω j : B → ℝ))).re
      rw [← cv_re2c, O.hq.2]
      by_cases hi : j = i
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    have hR : Continuous fun s => re2c (y s) := by unfold re2c; fun_prop
    have hR0 : Tendsto (fun s => re2c (y s)) (𝓝 0) (𝓝 (cv (ω j) : B → ℂ)) := by have := hR.tendsto 0; rwa [hy0, ← cv_re2c] at this
    filter_upwards [hR0.eventually (Metric.ball_mem_nhds _ hδ), hR0.eventually (Metric.ball_mem_nhds _ hδ')] with s h1 h2
    have t0 : Tendsto (xx ω (y s)) (𝓝[>] 0) (𝓝 (re2c (y s))) := by have := (xx_cont (ω := ω) (y s)).tendsto 0; rw [xx_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have e1 : ∀ᶠ τ : ℝ in 𝓝[>] 0, xx ω (y s) τ ∈ Metric.ball (cv (ω j) : B → ℂ) δ := t0.eventually (Metric.isOpen_ball.mem_nhds h1)
    have e2 : ∀ᶠ τ : ℝ in 𝓝[>] 0, xx ω (y s) τ ∈ Metric.ball (cv (ω j) : B → ℂ) δ' := t0.eventually (Metric.isOpen_ball.mem_nhds h2)
    have e3 : ∀ᶠ τ : ℝ in 𝓝[>] 0, xx ω (y s) τ ∈ SecO M j 1 := by filter_upwards [self_mem_nhdsWithin] with τ hτ using xx_sec O.hω (hyC s) hτ one_pos
    have hcl : re2c (y s) ∈ closure (tube M) := re2c_cl cs χ O.hM (hyC s)
    have r1 : Tendsto (fun τ => ∑ i, c i * q i (xx ω (y s) τ)) (𝓝[>] 0) (𝓝 (∑ i, c i * q i (re2c (y s)))) := by
      refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
      refine ((O.hq.1 i).2 _ hcl).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t0, ?_⟩)
      filter_upwards [e2, e3] with τ a1 a2 using subset_closure ((g _ a1).1 a2).1
    have t1 : Tendsto (fun τ => P (xx ω (y s) τ)) (𝓝[>] 0) (𝓝 (P (re2c (y s)))) := (g _ h2).2.1.tendsto.comp t0
    have e4 : ∀ᶠ τ : ℝ in 𝓝[>] 0, P (xx ω (y s) τ) ∈ tube (F13.restrictMatrix M K) := by filter_upwards [e2, e3] with τ a1 a2 using ((g _ a1).1 a2).2.1
    have hcl' : P (re2c (y s)) ∈ closure (tube (F13.restrictMatrix M K)) := mem_closure_of_tendsto t1 e4
    have r2 : Tendsto (fun τ => q' l (P (xx ω (y s) τ))) (𝓝[>] 0) (𝓝 (q' l (P (re2c (y s))))) :=
      ((O.hq'.1 l).2 _ hcl').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t1, e4.mono fun τ a => subset_closure a⟩)
    have hz0 : q' l (P (re2c (y s))) = 0 := by
      refine ODDREAL.p_wall (pcs cs K) O.hM' O.hω' E' l _ hcl' (((g _ h2).2.2 l).2 ?_)
      rw [pr_re2c, (ORTHM.PP_sign cs O.hm O.hM O.hω O.hq (hyC s) l.1).2.1 (by rw [hyP]; simp [hlj, Ne.symm hi₀]), Complex.ofReal_zero]
    have r3 : Tendsto (fun τ => q' l (P (xx ω (y s) τ))) (𝓝[>] 0) (𝓝 (∑ i, c i * q i (re2c (y s)))) :=
      r1.congr' (by filter_upwards [e1, e3] with τ a1 a2 using (h _ a1 a2).symm)
    have r4 := tendsto_nhds_unique r3 r2
    rw [hz0] at r4
    rw [← r4]
    exact Finset.sum_congr rfl fun i _ => by rw [ORTHM.edge_real cs O.hm O.hM O.hω O.hq (hyC s) i, hyP]
  have hcj : c j = 0 := by
    have := (key j hlj.symm).self_of_nhds
    simp only [abs_zero, zero_mul, add_zero] at this
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ j) h)] at this
    simpa using this
  intro i hi
  by_cases hij : i = j
  · rw [hij]; exact hcj
  obtain ⟨s, h1, h2⟩ := (((key i hi).filter_mono nhdsWithin_le_nhds : ∀ᶠ s : ℝ in 𝓝[≠] 0, _).and self_mem_nhdsWithin).exists
  have h3 : (∑ k, c k * ((if k = j then 1 else 0 : ℝ) + |s| * (if k = i then 1 else 0 : ℝ) : ℝ) : ℂ) = c j + c i * |s| := by
    simp only [Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ j) h)]; simp
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ i) h)]; simp
  rw [h3, hcj, zero_add] at h1
  exact (mul_eq_zero.1 h1).resolve_right (by exact_mod_cast abs_ne_zero.2 h2)

end C

end VEDGE

namespace VEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR mem_RR one_RR simple_RR)

open CLHREAL (pr_cv cv_add cv_smul om_cCh lc)

open FUSSLINK (pcs pchi Comps em)

open ORTHM (IsEdgeBasism)

open HREALM (IsTurnm IsRealFormm EBm)

open OBEDGE (tube oCh cCh re2c prR pr_re2c prR_coe re2c_tube isOpen_tube convex_tube)

open CLBOUND (closure_tube re2c_cl cv_re2c)

open CLORTH (PP)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section Hom

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- homogeneity for positive real factors -/
theorem hom_real {f : (B → ℂ) → ℂ} {w : B → ℂ} (hw : ∀ r : ℝ, 0 < r → IsSolm cs χ m f ((r : ℂ) • w)) {s : ℝ} (hs : 0 < s) :
    f ((s : ℂ) • w) = ((Real.exp ((((m : ℝ) * χ.order + 2) / 2) * Real.log s) : ℝ) : ℂ) * f w := by
  have h := RK2M.hom_path (cs := cs) (χ := χ) (m := m) (f := f) (z := w) (s := ((Real.log s : ℝ) : ℂ)) fun τ _ => by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]; exact hw _ (Real.exp_pos _)
  rw [← Complex.ofReal_exp, Real.exp_log hs] at h
  rw [h]; congr 1
  unfold RK2M.km; push_cast; rfl

theorem tube_smul {w : B → ℂ} (hw : w ∈ tube M) {r : ℝ} (hr : 0 < r) : (r : ℂ) • w ∈ tube M := fun i => by
  rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos hr (hw i)

end Hom

section D

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {j : B} {K : Set B} {t : ℝ} {P : (B → ℂ) → K → ℂ}

variable {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {ω' : K → K →₀ ℝ} {q' : K → (K → ℂ) → ℂ}

theorem xx_real (y : B → ℝ) (s : ℝ) : xx ω y s = re2c fun i => y i + s * rh ω i := by
  funext i; simp [xx, re2c, cv]

variable (O : One cs χ m j K t P ω q ω' q')

include O

/-- `P(ω_j + s ρ) / s` tends to `t ρ'` -/
theorem One.lim : Tendsto (fun s : ℝ => ((s⁻¹ : ℝ) : ℂ) • P (xx ω (ω j : B → ℝ) s)) (𝓝[>] 0) (𝓝 (cv (t • rh ω'))) := by
  have hx : HasDerivAt (xx ω (ω j : B → ℝ)) (cv (rh ω) : B → ℂ) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 := (h1.smul_const (cv (rh ω) : B → ℂ)).const_add (re2c (ω j : B → ℝ))
    rwa [one_smul] at h2
  have h0 : xx ω (ω j : B → ℝ) 0 = cv (ω j) := by rw [xx_zero]; rfl
  have h3 : HasDerivAt (fun s : ℝ => P (xx ω (ω j : B → ℝ) s)) (((t : ℂ) • CXV.prL cs K) (cv (rh ω))) 0 := by
    have h4 : HasFDerivAt P (((t : ℂ) • CXV.prL cs K).restrictScalars ℝ) (xx ω (ω j : B → ℝ) 0) := by rw [h0]; exact O.L.der.restrictScalars ℝ
    exact h4.comp_hasDerivAt 0 hx
  have h5 : ((t : ℂ) • CXV.prL cs K) (cv (rh ω)) = cv (t • rh ω') := by
    refine sub_eq_zero.1 (CXV.nondeg (pcs cs K) fun i => ?_)
    have e1 : F16.CoxeterMatrix.geometricForm (F13.restrictMatrix M K) (simpleRoot i) (rh ω') = 1 := rh_val O.hω' i
    rw [map_sub, ContinuousLinearMap.smul_apply, map_smul, CXV.prL_spec cs K i, pr_cv, rh_val O.hω, pr_cv, map_smul, e1]
    simp
  rw [h5] at h3
  have h6 := (hasDerivAt_iff_tendsto_slope_zero.1 h3).mono_left (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s (hs : 0 < s) => hs.ne'))
  refine h6.congr fun s => ?_
  rw [zero_add, h0, O.L.zero, sub_zero]
  exact (Complex.coe_smul _ _).symm

/-- **the factor is a positive number** -/
theorem One.pos {l : K} {c : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : ∀ x ∈ Metric.ball (cv (ω j) : B → ℂ) δ, x ∈ SecO M j 1 → q' l (P x) = c * q l.1 x) : ∃ ρ : ℝ, 0 < ρ ∧ c = ρ := by
  have hd : ((t • rh ω' : K →₀ ℝ) : K → ℝ) ∈ oCh (F13.restrictMatrix M K) := fun i => by
    have e1 : F16.CoxeterMatrix.geometricForm (F13.restrictMatrix M K) (simpleRoot i) (rh ω') = 1 := rh_val O.hω' i
    rw [prR_coe, map_smul, e1, smul_eq_mul, mul_one]; exact O.L.pos
  have hdc : ((t • rh ω' : K →₀ ℝ) : K → ℝ) ∈ cCh (F13.restrictMatrix M K) := fun i => (hd i).le
  set w₀ : ℝ := PP q' ((t • rh ω' : K →₀ ℝ) : K → ℝ) l with hw₀
  have hw0 : 0 < w₀ := (ORTHM.PP_open (pcs cs K) O.hm O.hM' O.hω' O.hq' hdc).1 hd l
  have hv : q' l (cv (t • rh ω')) = (w₀ : ℂ) := ORTHM.edge_real (pcs cs K) O.hm O.hM' O.hω' O.hq' hdc l
  have hT : (cv (t • rh ω') : K → ℂ) ∈ tube (F13.restrictMatrix M K) := re2c_tube.2 hd
  let w : ℝ → ℂ := fun s => q' l (((s⁻¹ : ℝ) : ℂ) • P (xx ω (ω j : B → ℝ) s))
  have hw : Tendsto w (𝓝[>] 0) (𝓝 (w₀ : ℂ)) := by
    rw [← hv]; exact ((O.hq'.1 l).1 _ hT).1.continuousAt.tendsto.comp O.lim
  obtain ⟨δ', hδ', g⟩ := O.good 1
  have key : ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ A Q : ℝ, 0 < A ∧ 0 < Q ∧ c * Q = A * w s := by
    filter_upwards [O.xx_near hδ, O.xx_near hδ', self_mem_nhdsWithin] with s h1 h2 hs
    have hs' : (0 : ℝ) < s := hs
    have hS : xx ω (ω j : B → ℝ) s ∈ SecO M j 1 := xx_sec O.hω (om_cCh O.hω j) hs' one_pos
    obtain ⟨a1, a2, -⟩ := (g _ h2).1 hS
    have a3 : ((s⁻¹ : ℝ) : ℂ) • P (xx ω (ω j : B → ℝ) s) ∈ tube (F13.restrictMatrix M K) := tube_smul a2 (inv_pos.2 hs')
    have e1 := hom_real (cs := pcs cs K) (χ := pchi χ K) (m := m) (f := q' l) (fun r hr => (O.hq'.1 l).1 _ (tube_smul a3 hr)) hs'
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs'.ne', Complex.ofReal_one, one_smul, h _ h1 hS] at e1
    have hy : (fun i => (ω j : B → ℝ) i + s * rh ω i) ∈ oCh M := re2c_tube.1 (by rw [← xx_real]; exact a1)
    refine ⟨Real.exp ((((m : ℝ) * (pchi χ K).order + 2) / 2) * Real.log s), _, Real.exp_pos _, (ORTHM.PP_open cs O.hm O.hM O.hω O.hq (fun i => (hy i).le)).1 hy l.1, ?_⟩
    rw [← ORTHM.edge_real cs O.hm O.hM O.hω O.hq (fun i => (hy i).le), ← xx_real]
    exact e1
  have him : ∀ᶠ s : ℝ in 𝓝[>] 0, c.im * (w s).re = c.re * (w s).im := by
    filter_upwards [key] with s ⟨A, Q, hA, hQ, e⟩
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    rw [Complex.re_mul_ofReal, Complex.re_ofReal_mul] at e1
    rw [Complex.im_mul_ofReal, Complex.im_ofReal_mul] at e2
    have : (c.im * (w s).re - c.re * (w s).im) * Q = 0 := by linear_combination (w s).re * e2 - (w s).im * e1
    linarith [(mul_eq_zero.1 this).resolve_right hQ.ne']
  have l1 : Tendsto (fun s => c.im * (w s).re) (𝓝[>] 0) (𝓝 (c.im * w₀)) := ((Complex.continuous_re.tendsto _).comp hw).const_mul _
  have l2 : Tendsto (fun s => c.re * (w s).im) (𝓝[>] 0) (𝓝 (c.re * 0)) := by
    have := ((Complex.continuous_im.tendsto _).comp hw).const_mul c.re; rwa [Complex.ofReal_im] at this
  have h0 : c.im = 0 := by
    have := tendsto_nhds_unique (l1.congr' him) l2
    rw [mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hw0.ne'
  have l3 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < (w s).re := ((Complex.continuous_re.tendsto _).comp hw).eventually (lt_mem_nhds hw0)
  obtain ⟨s, ⟨A, Q, hA, hQ, e⟩, h3⟩ := (key.and l3).exists
  have e1 := congrArg Complex.re e
  rw [Complex.re_mul_ofReal, Complex.re_ofReal_mul] at e1
  refine ⟨c.re, ?_, Complex.ext rfl (by rw [h0, Complex.ofReal_im])⟩
  by_contra hn
  have := mul_pos hA h3
  nlinarith

/-- **(S3) for one component**: `q_l = ρ (q'_l ∘ P)` near `ω_j` on each sector, `ρ > 0` -/
theorem One.mult (l : K) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ k : ℝ, ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), x ∈ Sec M j k → x ∈ tube M ∧ P x ∈ tube (F13.restrictMatrix M K) ∧ q l.1 x = (ρ : ℂ) * q' l (P x) := by
  obtain ⟨c, δ, hδ, h⟩ := O.comb l
  have hc := O.coef hδ h
  have h1 : ∀ x ∈ Metric.ball (cv (ω j) : B → ℂ) δ, x ∈ SecO M j 1 → q' l (P x) = c l.1 * q l.1 x := fun x hx hx' => by
    rw [h x hx hx']
    exact Finset.sum_eq_single l.1 (fun i _ hi => by rw [hc i hi, zero_mul]) (fun h => absurd (Finset.mem_univ l.1) h)
  obtain ⟨ρ, hρ, e⟩ := O.pos hδ h1
  refine ⟨ρ⁻¹, inv_pos.2 hρ, fun k => ?_⟩
  obtain ⟨δ', hδ', g⟩ := O.good (|k| + 1)
  have hk : 0 < |k| + 1 := by positivity
  obtain ⟨s, ⟨s1, s2⟩, s3⟩ := (((O.xx_near hδ).and (O.xx_near hδ')).and self_mem_nhdsWithin).exists
  have hS1 : xx ω (ω j : B → ℝ) s ∈ SecO M j 1 := xx_sec O.hω (om_cCh O.hω j) s3 one_pos
  have hS2 : xx ω (ω j : B → ℝ) s ∈ SecO M j (|k| + 1) := xx_sec O.hω (om_cCh O.hω j) s3 hk
  have h2 : Set.EqOn (fun y => q' l (P y)) (fun y => (ρ : ℂ) * q l.1 y + 0 * q l.1 y) (SecO M j (|k| + 1) ∩ Metric.ball (cv (ω j)) δ') :=
    HREALM.sol_eqOn cs χ m ((secO_convex _).inter (convex_ball _ _)) (fun x hx => ((g x hx.2).1 hx.1).2.2 l) (fun x hx => (SOLM.isSol_lin cs χ m ((O.hq.1 l.1).1 x ((g x hx.2).1 hx.1).1) ((O.hq.1 l.1).1 x ((g x hx.2).1 hx.1).1) (ρ : ℂ) 0).1)
      ((secO_open (j := j) 1).inter Metric.isOpen_ball) ⟨hS2, s2⟩ ⟨hS1, s1⟩ (fun x hx _ => by rw [h1 x hx.2 hx.1, e]; ring) ((secO_open _).inter Metric.isOpen_ball)
  filter_upwards [Metric.ball_mem_nhds _ hδ'] with x hx hx'
  obtain ⟨a1, a2, -⟩ := (g x hx).1 (sec_le hx')
  refine ⟨a1, a2, ?_⟩
  have h3 : q' l (P x) = (ρ : ℂ) * q l.1 x + 0 * q l.1 x := h2 ⟨sec_le hx', hx⟩
  rw [h3, zero_mul, add_zero, Complex.ofReal_inv, inv_mul_cancel_left₀ (by exact_mod_cast hρ.ne')]

end D

end VEDGE

namespace VEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR mem_RR one_RR simple_RR)

open CLHREAL (PR mem_PR pr_cv cv_add cv_smul om_cCh lc wC wa_eq zt IsWall Dj mem_Dj pr_zt pr_zt_self zt_refl wall_pos isOpen_Dj convex_Dj noM_Dj pr_sj)

open FUSSLINK (pcs pchi Comps em)

open ORTHM (IsEdgeBasism)

open HREALM (IsTurnm IsRealFormm EBm wC_simple)

open OBEDGE (tube oCh cCh re2c prR pr_re2c prR_coe re2c_tube isOpen_tube convex_tube)

open CLBOUND (closure_tube re2c_cl cv_re2c)

open CLORTH (PP)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section EE

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {j : B} {K : Set B} {t : ℝ} {P : (B → ℂ) → K → ℂ}

theorem em_PR {b : K →₀ ℝ} (hb : b ∈ CLHREAL.PR (pcs cs K)) : em K b ∈ CLHREAL.PR cs := by
  obtain ⟨h1, h2⟩ := (CLHREAL.mem_PR _).1 hb
  refine (CLHREAL.mem_PR cs).2 ⟨(mem_RR cs).1 (CXV.em_RR cs ((mem_RR _).2 h1)), fun i => ?_⟩
  by_cases hi : i ∈ K
  · have := FUSSLINK.em_at b ⟨i, hi⟩; rw [this]; exact h2 _
  · rw [FUSSLINK.em_off b hi]

variable {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {ω' : K → K →₀ ℝ} {q' : K → (K → ℂ) → ℂ}

/-- the simple reflection commutes with the local form -/
theorem loc_sj (L : IsLoc cs χ m K (cv (ω j)) t P) (hm : 1 ≤ m) (hω : F8.IsFundamentalWeights M ω) (i : K) (hi : i.1 ≠ j) :
    ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), P (wC cs (cs.simple i.1) x) = wC (pcs cs K) ((pcs cs K).simple i) (P x) := by
  let i₀ : CXV.Ix cs m := (⟨simpleRoot i.1, simple_RR cs i.1⟩, ⟨0, hm⟩)
  have hs : ∀ k : CXV.Ix cs m, (CXV.sF cs m i₀ k).1.1 = F16.CoxeterSystem.geometricRepresentation cs (cs.simple i.1) k.1.1 := fun k => by
    rw [F16.Glue.geometricRepresentation_simple_apply]; rfl
  have hinv : ∀ k, CXV.sF cs m i₀ (CXV.sF cs m i₀ k) = k := fun k => Prod.ext (Subtype.ext (by
    rw [hs, hs, ← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply])) rfl
  refine L.eqv _ _ (CXV.sF cs m i₀) ⟨(Function.LeftInverse.injective hinv).bijective_of_finite, fun k x => ?_, fun k => ?_, ?_, fun x => ?_, fun e => ?_⟩
  · show pr M (CXV.sF cs m i₀ k).1.1 _ = pr M k.1.1 x
    rw [hs, pr_sj, ← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply]
  · show cv (CXV.sF cs m i₀ k).1.1 = wC cs _ (cv k.1.1)
    rw [hs, CLHREAL.wC_cv]
  · rw [wC_simple, om_val hω, ite_eq_right hi]; simp
  · refine sub_eq_zero.1 (CXV.nondeg (pcs cs K) fun k => ?_)
    have e1 : pr (F13.restrictMatrix M K) (simpleRoot k) (cv (simpleRoot i)) = pr M (simpleRoot k.1) (cv (simpleRoot i.1)) := by
      rw [pr_cv, pr_cv, ← FUSSLINK.em_simple k, ← FUSSLINK.em_simple i, FUSSLINK.em_form]
    rw [map_sub, CXV.prL_spec cs K k, wC_simple, wC_simple, map_sub, map_sub, map_smul, map_smul, CXV.prL_spec cs K k, CXV.prL_spec cs K i, e1, sub_self]
  · rw [wC_simple, wC_simple, map_sub, map_smul]
    have e1 : pr M (simpleRoot i.1) (CXV.incL K e) = pr (F13.restrictMatrix M K) (simpleRoot i) e := by rw [← FUSSLINK.em_simple i]; exact CXV.pr_inc _ _
    have e2 : CXV.incL K (cv (simpleRoot i)) = cv (simpleRoot i.1) := by rw [CXV.incL_apply, CXV.inc_cv, FUSSLINK.em_simple]
    rw [e1, e2]

/-- a point of the open wall `i` near `ω_j` -/
theorem wallpt (hω : F8.IsFundamentalWeights M ω) {i : B} (hi : i ≠ j) {δ : ℝ} (hδ : 0 < δ) : ∃ x₀ : B →₀ ℝ, IsWall M x₀ i ∧ (cv x₀ : B → ℂ) ∈ Metric.ball (cv (ω j)) δ := by
  have h1 : Continuous fun s : ℝ => (cv (ω j + s • (rh ω - ω i)) : B → ℂ) := by simp only [cv_add, cv_smul]; fun_prop
  have h2 := h1.tendsto 0
  simp only [zero_smul, add_zero] at h2
  obtain ⟨s, h3, h4⟩ := (((h2.eventually (Metric.ball_mem_nhds _ hδ)).filter_mono nhdsWithin_le_nhds : ∀ᶠ s : ℝ in 𝓝[>] 0, _).and self_mem_nhdsWithin).exists
  have h5 : ∀ k l, F16.CoxeterMatrix.geometricForm M (simpleRoot k) (ω l) = if k = l then 1 else 0 := fun k l => hω l k
  refine ⟨_, ⟨?_, fun k hk => ?_⟩, h3⟩
  · rw [map_add, map_smul, map_sub, rh_val hω, h5, h5, ite_eq_right hi, ite_eq_left rfl]; simp
  · rw [map_add, map_smul, map_sub, rh_val hω, h5, h5, ite_eq_right hk, sub_zero, smul_eq_mul, mul_one]
    have : (0 : ℝ) < s := h4
    split_ifs <;> linarith

/-- the points `x₀ + η c α_i`, `η → 0+` -/
theorem zt_near (x₀ : B →₀ ℝ) (i : B) (c : ℂ) {U : Set (B → ℂ)} (hU : U ∈ 𝓝 (cv x₀ : B → ℂ)) : ∀ᶠ η : ℝ in 𝓝[>] 0, zt x₀ i ((η : ℂ) * c) ∈ U := by
  have h1 : Continuous fun η : ℝ => zt x₀ i ((η : ℂ) * c) := by unfold zt; fun_prop
  have h2 := h1.tendsto 0
  have h3 : zt x₀ i (((0 : ℝ) : ℂ) * c) = cv x₀ := by simp [zt]
  rw [h3] at h2
  exact (h2.eventually hU).filter_mono nhdsWithin_le_nhds

/-- **the numbers of the half turns**: `ρ_i a = ρ_l a'` -/
theorem One.num (O : One cs χ m j K t P ω q ω' q') (i l : K) {ρi ρl : ℝ} (hρ : 0 < ρi)
    (hi : ∀ k : ℝ, ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), x ∈ Sec M j k → x ∈ tube M ∧ P x ∈ tube (F13.restrictMatrix M K) ∧ q i.1 x = (ρi : ℂ) * q' i (P x))
    (hl : ∀ k : ℝ, ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), x ∈ Sec M j k → x ∈ tube M ∧ P x ∈ tube (F13.restrictMatrix M K) ∧ q l.1 x = (ρl : ℂ) * q' l (P x))
    {a a' : ℂ} (h : IsTurnm cs χ m 1 i.1 (q l.1) (fun z => q l.1 z + a * q i.1 z)) (h' : IsTurnm (pcs cs K) (pchi χ K) m 1 i (q' l) (fun z => q' l z + a' * q' i z)) : (ρi : ℂ) * a = ρl * a' := by
  have hij : i.1 ≠ j := O.hK _ i.2
  obtain ⟨F, F1, F2, F3⟩ := h
  obtain ⟨F', G1, G2, G3⟩ := h'
  obtain ⟨δ, hδ, hN⟩ := Metric.eventually_nhds_iff_ball.1 ((((hi 3).and (hl 3)).and (O.L.ratio (show (0 : ℝ) < t / 4 by linarith [O.L.pos]))).and (O.L.sol.and (loc_sj O.L O.hm O.hω i hij)))
  obtain ⟨x₀, hw, hx₀⟩ := wallpt O.hω hij hδ
  have ht := O.L.pos
  have hN' : ∀ᶠ x in 𝓝 (cv x₀ : B → ℂ), x ∈ Metric.ball (cv (ω j) : B → ℂ) δ ∧ ∀ b ∈ PR cs, b ≠ simpleRoot i.1 → |(pr M b x).im| < (pr M b x).re := by
    refine (Metric.isOpen_ball.eventually_mem hx₀).and ?_
    rw [Filter.eventually_all_finset]
    intro b hb
    by_cases hne : b = simpleRoot i.1
    · exact Eventually.of_forall fun _ h => absurd hne h
    · have c1 : Continuous fun x : B → ℂ => (pr M b x).re - |(pr M b x).im| := by fun_prop
      have c2 : 0 < (pr M b (cv x₀)).re - |(pr M b (cv x₀)).im| := by rw [pr_cv, Complex.ofReal_re, Complex.ofReal_im, abs_zero, sub_zero]; exact wall_pos cs hw hb hne
      filter_upwards [c1.continuousAt.eventually (lt_mem_nhds c2)] with x hx _
      linarith
  obtain ⟨δ', hδ', hU⟩ := Metric.eventually_nhds_iff_ball.1 hN'
  set U := Metric.ball (cv x₀ : B → ℂ) δ' with hUd
  let D : Set (B → ℂ) := U ∩ ({x | 0 < (pr M (simpleRoot i.1) x).im - (pr M (simpleRoot i.1) x).re} ∩ {x | 0 < (pr M (simpleRoot i.1) x).im + (pr M (simpleRoot i.1) x).re})
  have Do : IsOpen D := Metric.isOpen_ball.inter ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop)))
  have lin : ∀ (x y : B → ℂ) (a b : ℝ), pr M (simpleRoot i.1) (a • x + b • y) = (a : ℂ) * pr M (simpleRoot i.1) x + (b : ℂ) * pr M (simpleRoot i.1) y := fun x y a b => by
    rw [show a • x + b • y = (a : ℂ) • x + (b : ℂ) • y by ext; simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have Dc : Convex ℝ D := by
    refine (convex_ball _ _).inter (Convex.inter ?_ ?_)
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq, lin, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hx hy ⊢
      rcases ha.eq_or_lt with h | h
      · have hb1 : b = 1 := by linarith
        subst hb1; rw [← h]; linarith
      · nlinarith [mul_pos h hx, mul_nonneg hb hy.le]
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq, lin, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hx hy ⊢
      rcases ha.eq_or_lt with h | h
      · have hb1 : b = 1 := by linarith
        subst hb1; rw [← h]; linarith
      · nlinarith [mul_pos h hx, mul_nonneg hb hy.le]
  have D1 : ∀ x ∈ D, x ∈ Dj cs 1 i.1 := fun x hx => (mem_Dj cs).2 ⟨fun b hb hne => (abs_nonneg _).trans_lt ((hU x hx.1).2 b hb hne), by
    have h1 := hx.2.1; have h2 := hx.2.2; simp only [Set.mem_setOf_eq] at h1 h2; linarith⟩
  have D2 : ∀ x ∈ D, P x ∈ Dj (pcs cs K) 1 i := fun x hx => by
    have hr := (hN x (hU x hx.1).1).1.2
    refine (mem_Dj (pcs cs K)).2 ⟨fun b hb hne => ?_, ?_⟩
    · have hb' := em_PR (cs := cs) hb
      have hne' : em K b ≠ simpleRoot i.1 := fun h => hne (FUSSLINK.em_inj K (by rw [h, FUSSLINK.em_simple]))
      have h1 := (hU x hx.1).2 _ hb' hne'
      have h2 := hr b ((mem_RR _).2 ((mem_PR _).1 hb).1)
      set u := pr M (em K b) x
      have h3 := (Complex.abs_re_le_norm _).trans h2
      rw [Complex.sub_re, Complex.re_ofReal_mul] at h3
      have h4 := Complex.norm_le_abs_re_add_abs_im u
      have h5 : 0 < u.re := (abs_nonneg _).trans_lt h1
      rw [abs_of_pos h5] at h4
      have h6 := (abs_le.1 h3).1
      nlinarith [mul_pos ht h5, mul_lt_mul_of_pos_left h1 ht]
    · have h1 := hx.2.1; have h2 := hx.2.2; simp only [Set.mem_setOf_eq] at h1 h2
      have h3 := hr _ (simple_RR (pcs cs K) i)
      rw [FUSSLINK.em_simple] at h3
      set u := pr M (simpleRoot i.1) x
      have h4 := (Complex.abs_im_le_norm _).trans h3
      rw [Complex.sub_im, Complex.im_ofReal_mul] at h4
      have h5 := Complex.norm_le_abs_re_add_abs_im u
      have h6 : 0 < u.im := by linarith
      have h7 : |u.re| < u.im := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [abs_of_pos h6] at h5
      have h8 := (abs_le.1 h4).1
      rw [one_mul]
      nlinarith [mul_pos ht h6, mul_lt_mul_of_pos_left h7 ht]
  have reg : ∀ x ∈ D, ∀ b ∈ RR cs, pr M b x ≠ 0 := fun x hx => rr_ne (cs := cs) (noM_Dj cs 1 i.1 x (D1 x hx))
  have S1 : ∀ x ∈ D, IsSolm cs χ m (fun y => F' (P y)) x := fun x hx => (hN x (hU x hx.1).1).2.1 (reg x hx) _ (G1 _ (D2 x hx))
  have sec : ∀ x ∈ U, 0 < (pr M (simpleRoot i.1) x).re → |(pr M (simpleRoot i.1) x).im| < 3 * (pr M (simpleRoot i.1) x).re → x ∈ Sec M j 3 := fun x hx h1 h2 k hk => by
    by_cases hki : k = i.1
    · rw [hki]; exact ⟨h1, h2.le⟩
    · have h3 := (hU x hx).2 _ (CLHREAL.simple_PR cs k) (CLSHEET.simple_ne hki)
      have h4 := (abs_nonneg _).trans_lt h3
      exact ⟨h4, by linarith⟩
  have αc : Continuous fun x : B → ℂ => pr M (simpleRoot i.1) x := by fun_prop
  have E1 : Set.EqOn F (fun x => (ρl : ℂ) * F' (P x) + 0 * F' (P x)) D := by
    obtain ⟨η, h1, h2⟩ := ((zt_near x₀ i.1 (1 + 2 * Complex.I) (Metric.ball_mem_nhds _ hδ')).and self_mem_nhdsWithin).exists
    have h2' : (0 : ℝ) < η := h2
    have h3 : pr M (simpleRoot i.1) (zt x₀ i.1 ((η : ℂ) * (1 + 2 * Complex.I))) = (η : ℂ) * (1 + 2 * Complex.I) := pr_zt_self hw _
    have h4 : (pr M (simpleRoot i.1) (zt x₀ i.1 ((η : ℂ) * (1 + 2 * Complex.I)))).re = η := by rw [h3]; simp
    have h5 : (pr M (simpleRoot i.1) (zt x₀ i.1 ((η : ℂ) * (1 + 2 * Complex.I)))).im = η * 2 := by rw [h3]; simp
    refine HREALM.sol_eqOn cs χ m Dc (fun x hx => F1 x (D1 x hx)) (fun x hx => (SOLM.isSol_lin cs χ m (S1 x hx) (S1 x hx) (ρl : ℂ) 0).1)
      (V := {x | 0 < (pr M (simpleRoot i.1) x).re} ∩ {x | |(pr M (simpleRoot i.1) x).im| < 3 * (pr M (simpleRoot i.1) x).re}) ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
      (z₀ := zt x₀ i.1 ((η : ℂ) * (1 + 2 * Complex.I))) ⟨h1, ?_, ?_⟩ ⟨?_, ?_⟩ (fun x hx hxD => ?_) Do
    · simp only [Set.mem_setOf_eq]; rw [h4, h5]; linarith
    · simp only [Set.mem_setOf_eq]; rw [h4, h5]; linarith
    · simp only [Set.mem_setOf_eq]; rw [h4]; exact h2'
    · simp only [Set.mem_setOf_eq]; rw [h4, h5, abs_of_pos (by linarith)]; linarith
    · obtain ⟨a1, a2, a3⟩ := (hN x (hU x hxD.1).1).1.1.2 (sec x hxD.1 hx.1 hx.2)
      show F x = (ρl : ℂ) * F' (P x) + 0 * F' (P x)
      rw [F2 x a1 (D1 x hxD), a3, G2 _ a2 (D2 x hxD)]; ring
  let s := wC cs (cs.simple i.1)
  let V : Set (B → ℂ) := U ∩ s ⁻¹' D ∩ ({x | 0 < (pr M (simpleRoot i.1) x).re} ∩ {x | |(pr M (simpleRoot i.1) x).im| < 3 * (pr M (simpleRoot i.1) x).re})
  have Vo : IsOpen V := (Metric.isOpen_ball.inter (Do.preimage s.continuous)).inter ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
  have E2 : ∀ x ∈ V, x ∈ tube M ∧ ((ρi : ℂ) * a - ρl * a') * q i.1 x = 0 := fun x hx => by
    have b1 := hN x (hU x hx.1.1).1
    have b2 := sec x hx.1.1 hx.2.1 hx.2.2
    obtain ⟨a1, a2, a3⟩ := b1.1.1.2 b2
    obtain ⟨-, -, a4⟩ := b1.1.1.1 b2
    have hsD : s x ∈ D := hx.1.2
    have c1 := F3 x a1 (by rw [wa_eq]; exact D1 _ hsD)
    have c2 := G3 _ a2 (by rw [wa_eq, ← b1.2.2]; exact D2 _ hsD)
    rw [wa_eq] at c1 c2
    rw [← b1.2.2] at c2
    have c3 : F (s x) = (ρl : ℂ) * F' (P (s x)) + 0 * F' (P (s x)) := E1 hsD
    have c4 : q l.1 x + a * q i.1 x = (ρl : ℂ) * (q' l (P x) + a' * q' i (P x)) := by
      rw [show q l.1 x + a * q i.1 x = F (s x) from c1, c3, show q' l (P x) + a' * q' i (P x) = F' (P (s x)) from c2]; ring
    rw [a3] at c4
    refine ⟨a1, ?_⟩
    have c5 : a * q i.1 x = (ρl : ℂ) * a' * q' i (P x) := by linear_combination c4
    rw [sub_mul, mul_assoc, c5, a4]; ring
  obtain ⟨q₀, E⟩ := HREALM.ex_model' cs O.hm O.hM O.hω O.hq
  have hsm : Tendsto s (𝓝 (cv x₀)) (𝓝 (cv x₀)) := by
    have h1 := s.continuous.tendsto (cv x₀)
    rwa [show s (cv x₀) = cv x₀ from HREALM.wall_fix cs (by rw [pr_cv, hw.zero, Complex.ofReal_zero])] at h1
  obtain ⟨η, ⟨h1, h1'⟩, h2⟩ := (((zt_near x₀ i.1 (1 - 2 * Complex.I) (Metric.ball_mem_nhds _ hδ')).and (zt_near x₀ i.1 (1 - 2 * Complex.I) (hsm (Metric.ball_mem_nhds _ hδ')))).and self_mem_nhdsWithin).exists
  have h2' : (0 : ℝ) < η := h2
  have h3 : pr M (simpleRoot i.1) (zt x₀ i.1 ((η : ℂ) * (1 - 2 * Complex.I))) = (η : ℂ) * (1 - 2 * Complex.I) := pr_zt_self hw _
  have h4 : (pr M (simpleRoot i.1) (zt x₀ i.1 ((η : ℂ) * (1 - 2 * Complex.I)))).re = η := by rw [h3]; simp
  have h5 : (pr M (simpleRoot i.1) (zt x₀ i.1 ((η : ℂ) * (1 - 2 * Complex.I)))).im = -(η * 2) := by rw [h3]; simp
  have h6 : pr M (simpleRoot i.1) (s (zt x₀ i.1 ((η : ℂ) * (1 - 2 * Complex.I)))) = -((η : ℂ) * (1 - 2 * Complex.I)) := by
    rw [show s (zt x₀ i.1 _) = zt x₀ i.1 (-((η : ℂ) * (1 - 2 * Complex.I))) from zt_refl cs hw _]; exact pr_zt_self hw _
  have hxV : zt x₀ i.1 ((η : ℂ) * (1 - 2 * Complex.I)) ∈ V := by
    refine ⟨⟨h1, h1', ?_, ?_⟩, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq]; rw [h6]; simp; linarith
    · simp only [Set.mem_setOf_eq]; rw [h6]; simp; linarith
    · simp only [Set.mem_setOf_eq]; rw [h4]; exact h2'
    · simp only [Set.mem_setOf_eq]; rw [h4, h5, abs_neg, abs_of_pos (by linarith)]; linarith
  have h7 : Set.EqOn (fun x => ((ρi : ℂ) * a - ρl * a') * q i.1 x + 0 * q i.1 x) (fun _ => 0) (tube M) :=
    HREALM.sol_eqOn cs χ m convex_tube (fun x hx => (SOLM.isSol_lin cs χ m ((O.hq.1 i.1).1 x hx) ((O.hq.1 i.1).1 x hx) _ 0).1) (fun x _ => SOLM.isSol_zero cs χ m x) Vo (E2 _ hxV).1 hxV
      (fun x hx _ => by rw [(E2 x hx).2]; ring) isOpen_tube
  exact sub_eq_zero.1 (HREALM.EBm.ne cs E O.hM O.hω (j := i.1) fun x hx => by have := h7 hx; simpa using this)

end EE

end VEDGE

namespace VEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR mem_RR one_RR simple_RR)

open FUSSLINK (pcs pchi Comps em)

open ORTHM (IsEdgeBasism)

open HREALM (IsTurnm IsRealFormm EBm)

open OBEDGE (tube)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section FF

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {j : B} {r : ℕ} {P : Fin r → Set B}

variable {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {ω' : ∀ c, P c → P c →₀ ℝ} {q' : ∀ c, P c → (P c → ℂ) → ℂ} {t : Fin r → ℝ} {p : ∀ c, (B → ℂ) → P c → ℂ}

theorem Dat.one (H : Dat cs χ m j P ω q ω' q' t p) (c : Fin r) : One cs χ m j (P c) (t c) (p c) ω q (ω' c) (q' c) :=
  ⟨H.irr, H.hm, H.wt, H.edge, fun i hi h => (H.comps.cover i).2 ⟨c, hi⟩ (Finset.mem_singleton.2 h), H.comps.irr c, H.wt' c, H.edge' c, H.loc c⟩

omit [DecidableEq B] in
/-- a function that is constant along the bonds is constant on a connected diagram -/
theorem con_const (hM : IsIrreducible M) {X : Type} (f : B → X) (h : ∀ i l, i ≠ l → M i l ≠ 2 → f i = f l) (i l : B) : f i = f l := by
  obtain ⟨w⟩ := hM.2.preconnected i l
  induction w with
  | nil => rfl
  | cons e _ ih => obtain ⟨n1, n2⟩ := FUSSLINK.adj_iff.1 e; rw [h _ _ n1 n2, ih]

end FF

theorem unitProof_S3 : UNIT_S3 := by
  intro B W _ _ M _ _ cs χ m j r P ω q ω' q' t p H
  choose ρ h1 h2 using fun c (l : P c) => (H.one c).mult l
  refine ⟨ρ, h1, fun k => ?_, fun c i l a a' h h' => (H.one c).num i l (h1 c i) (h2 c i) (h2 c l) h h'⟩
  have h3 : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), ∀ c, ∀ l : P c, x ∈ Sec M j k → x ∈ tube M ∧ p c x ∈ tube (F13.restrictMatrix M (P c)) ∧ q l.1 x = (ρ c l : ℂ) * q' c l (p c x) :=
    eventually_all.2 fun c => eventually_all.2 fun l => h2 c l k
  filter_upwards [h3, near_tube H.wt (|k| + 1)] with x a1 a2 hx
  refine ⟨a2 (sec_le hx), fun c => ⟨?_, fun l => (a1 c l hx).2.2⟩⟩
  obtain ⟨l⟩ := (H.comps.irr c).1
  exact (a1 c l hx).2.1

theorem unitProof_S3ONE : UNIT_S3ONE := by
  intro B W _ _ M _ _ cs χ m j r P ω q ω' q' t p H d d' hd hd' s s' e he hs hs' hb hb'
  obtain ⟨ρ, h1, h2, h3⟩ := unitProof_S3 B W M cs χ m j r P ω q ω' q' t p H
  have num : ∀ c (i l : P c), ρ c i * d i.1 l.1 = ρ c l * d' c i l := fun c i l => by
    have h4 := h3 c i l _ _ (hd.turn 1 (Or.inl rfl) i.1 l.1) ((hd' c).turn 1 (Or.inl rfl) i l)
    have h5 : Complex.I * ((ρ c i * d i.1 l.1 : ℝ) : ℂ) = Complex.I * ((ρ c l * d' c i l : ℝ) : ℂ) := by
      push_cast at h4 ⊢; linear_combination h4
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h5
  have all : ∀ c (i l : P c), s i.1 * ρ c i / s' c i = s l.1 * ρ c l / s' c l := fun c => by
    refine con_const (H.comps.irr c) (fun i : P c => s i.1 * ρ c i / s' c i) fun i l n1 n2 => ?_
    have n1' : i.1 ≠ l.1 := fun h => n1 (Subtype.ext h)
    have b1 := hb i.1 l.1 n1'
    have b2 := hb' c i l n1
    have b3 := num c i l
    have hc : Real.cos (Real.pi / M i.1 l.1) ≠ 0 := by
      have := CXV.gf_adj cs n1' n2
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot] at this
      exact neg_ne_zero.1 this
    rw [div_eq_div_iff (hs' c i).ne' (hs' c l).ne']
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hc) ?_
    linear_combination (-(ρ c i * s' c l)) * b1 + (s l.1 * ρ c l) * b2 + (s l.1 * e * s' c l) * b3
  let κ : Fin r → ℝ := fun c => ((m : ℝ) * (pchi χ (P c)).order + 2) / 2
  have hκ : ∀ c, 0 < κ c := fun c => by show 0 < ((m : ℝ) * (pchi χ (P c)).order + 2) / 2; positivity
  let l₀ : ∀ c, P c := fun c => (H.comps.irr c).1.some
  let lam : Fin r → ℝ := fun c => s (l₀ c).1 * ρ c (l₀ c) / s' c (l₀ c)
  have hlam : ∀ c, 0 < lam c := fun c => div_pos (mul_pos (hs _) (h1 _ _)) (hs' _ _)
  refine ⟨fun c => Real.exp (Real.log (lam c) / κ c), fun c => Real.exp_pos _, fun c => (H.loc c).smul (Real.exp_pos _), fun k => ?_⟩
  filter_upwards [h2 k] with x hx hS c
  obtain ⟨a1, a2⟩ := hx hS
  obtain ⟨b1, b2⟩ := a2 c
  refine ⟨tube_smul b1 (Real.exp_pos _), fun l => ?_⟩
  have h5 := hom_real (cs := pcs cs (P c)) (χ := pchi χ (P c)) (m := m) (f := q' c l) (w := p c x) (fun r hr => ((H.edge' c).1 l).1 _ (tube_smul b1 hr)) (Real.exp_pos (Real.log (lam c) / κ c))
  have h6 : ((m : ℝ) * (pchi χ (P c)).order + 2) / 2 * (Real.log (lam c) / κ c) = Real.log (lam c) := mul_div_cancel₀ _ (hκ c).ne'
  rw [Real.log_exp, h6, Real.exp_log (hlam c)] at h5
  rw [h5, b2 l]
  have h7 : s l.1 * ρ c l = s' c l * lam c := by
    rw [show lam c = s l.1 * ρ c l / s' c l from all c _ _]; field_simp [(hs' c l).ne']
  have h8 : (s l.1 : ℂ) * ρ c l = s' c l * (lam c : ℂ) := by exact_mod_cast h7
  rw [← mul_assoc, ← mul_assoc, h8]

end VEDGE

namespace VEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR mem_RR one_RR simple_RR)

open CLHREAL (pr_cv wC wC_cv wC_ptt ptt ptt_surj pr_ptt)

open FUSSLINK (pcs pchi Comps em)

open OBEDGE (tube)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section GG

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- the regular points -/
def Rgl (cs : CoxeterSystem M W) : Set (B → ℂ) := {x | ∀ b ∈ RR cs, pr M b x ≠ 0}

theorem noM_of {U : Set (B → ℂ)} (h : U ⊆ Rgl cs) : CLSOL.NoMirror cs U := (CLHREAL.noM_iff cs).2 fun z hz b hb => h hz b ((mem_RR cs).2 ((CLHREAL.mem_PR cs).1 hb).1)

theorem rgl_of {U : Set (B → ℂ)} (h : CLSOL.NoMirror cs U) : U ⊆ Rgl cs := fun z hz => rr_ne (cs := cs) (h z hz)

/-- the cone of the points `y` with `Re b(y)/b(a) > 0` for all roots `b` -/
def Cn (cs : CoxeterSystem M W) (a : B → ℂ) : Set (B → ℂ) := {y | ∀ b ∈ RR cs, 0 < (pr M b y / pr M b a).re}

theorem cn_open (a : B → ℂ) : IsOpen (Cn cs a) := by
  have : Cn cs a = ⋂ b : RR cs, {y | 0 < (pr M b.1 y / pr M b.1 a).re} := by ext; simp [Cn]
  rw [this]
  exact isOpen_iInter_of_finite fun b => isOpen_lt continuous_const (by fun_prop)

theorem cn_convex (a : B → ℂ) : Convex ℝ (Cn cs a) := by
  intro x hx y hy s t hs ht hst b hb
  have e : pr M b (s • x + t • y) / pr M b a = (s : ℂ) * (pr M b x / pr M b a) + (t : ℂ) * (pr M b y / pr M b a) := by
    rw [show s • x + t • y = (s : ℂ) • x + (t : ℂ) • y by ext; simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rcases hs.eq_or_lt with h | h
  · have : t = 1 := by linarith
    rw [← h, this]; linarith [hy b hb]
  · nlinarith [mul_pos h (hx b hb), mul_nonneg ht (hy b hb).le]

theorem cn_self {a : B → ℂ} (ha : a ∈ Rgl cs) : a ∈ Cn cs a := fun b hb => by rw [div_self (ha b hb)]; exact one_pos

theorem cn_reg (a : B → ℂ) : Cn cs a ⊆ Rgl cs := fun y hy b hb h => by have := hy b hb; rw [h, zero_div] at this; exact lt_irrefl _ this

theorem cn_smul {a y : B → ℂ} (hy : y ∈ Cn cs a) {r : ℝ} (hr : 0 < r) : (r : ℂ) • y ∈ Cn cs a := fun b hb => by
  rw [map_smul, smul_eq_mul, mul_div_assoc, Complex.re_ofReal_mul]; exact mul_pos hr (hy b hb)

theorem rgl_nhds {a : B → ℂ} (ha : a ∈ Rgl cs) : Cn cs a ∈ 𝓝 a := (cn_open cs a).mem_nhds (cn_self cs ha)

/-- the regular points of an open convex set are connected -/
theorem reg_conn {U : Set (B → ℂ)} (hU : IsOpen U) (hc : Convex ℝ U) : IsPreconnected (U ∩ Rgl cs) := by
  refine isPreconnected_of_forall_pair fun u hu v hv => ?_
  let f : ℂ → B → ℂ := fun z => u + z • (v - u)
  have hf : Continuous f := by fun_prop
  have f0 : f 0 = u := by simp [f]
  have f1 : f 1 = v := by simp [f]
  let bad : Set ℂ := ⋃ b : RR cs, {z | pr M b.1 (f z) = 0}
  have hbad : bad.Finite := Set.finite_iUnion fun b => Set.Subsingleton.finite fun z hz w hw => by
    have h1 : pr M b.1 u + z * pr M b.1 (v - u) = 0 := by have : pr M b.1 (f z) = 0 := hz; rwa [map_add, map_smul, smul_eq_mul] at this
    have h2 : pr M b.1 u + w * pr M b.1 (v - u) = 0 := by have : pr M b.1 (f w) = 0 := hw; rwa [map_add, map_smul, smul_eq_mul] at this
    have h3 : (z - w) * pr M b.1 (v - u) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 h
    · rw [h, mul_zero, add_zero] at h1; exact absurd h1 (hu.2 b.1 b.2)
  have hg : ∀ z, z ∉ bad ↔ f z ∈ Rgl cs := fun z => by
    simp only [bad, Set.mem_iUnion, not_exists]
    exact ⟨fun h b hb => h ⟨b, hb⟩, fun h b => h b.1 b.2⟩
  let pt : ℝ → ℝ → ℂ := fun η t => ⟨t, η * (t * (1 - t))⟩
  have cpt : Continuous fun v : ℝ × ℝ => pt v.1 v.2 := by
    have : (fun v : ℝ × ℝ => pt v.1 v.2) = fun v => Complex.equivRealProdCLM.symm (v.2, v.1 * (v.2 * (1 - v.2))) := by funext v; apply Complex.ext <;> simp [pt]
    rw [this]; fun_prop
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, f (pt η t) ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    refine (hf.comp cpt).continuousAt.eventually (hU.mem_nhds ?_)
    show f (pt 0 t) ∈ U
    have h2 := hc hu.1 hv.1 (sub_nonneg.2 ht.2) ht.1 (by ring)
    have h3 : f (pt 0 t) = (1 - t) • u + t • v := by
      have : pt 0 t = (t : ℂ) := by apply Complex.ext <;> simp [pt]
      rw [this]; ext i; simp [f]; ring
    rw [h3]; exact h2
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨η, ⟨e1, e2⟩, e3⟩ := ((Set.Ioo_infinite hδ).diff (hbad.image fun b : ℂ => b.im / (b.re * (1 - b.re)))).nonempty
  have h3 := h2 (y := η) (by rw [Real.dist_eq, sub_zero, abs_of_pos e1]; exact e2)
  refine ⟨(fun t => f (pt η t)) '' Set.Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, isPreconnected_Icc.image _ (hf.comp (cpt.comp (by fun_prop : Continuous fun t : ℝ => (η, t)))).continuousOn⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨h3 t ht, (hg _).1 fun hb => ?_⟩
    rcases ht.1.eq_or_lt with h | h
    · have : pt η t = 0 := by rw [← h]; apply Complex.ext <;> simp [pt]
      rw [this] at hb; exact (hg 0).2 (by rw [f0]; exact hu.2) hb
    rcases ht.2.eq_or_lt with h' | h'
    · have : pt η t = 1 := by rw [h']; apply Complex.ext <;> simp [pt]
      rw [this] at hb; exact (hg 1).2 (by rw [f1]; exact hv.2) hb
    · refine e3 ⟨_, hb, ?_⟩
      show η * (t * (1 - t)) / (t * (1 - t)) = η
      have : t * (1 - t) ≠ 0 := (mul_pos h (by linarith)).ne'
      field_simp
  · show f (pt η 0) = u
    have : pt η 0 = 0 := by apply Complex.ext <;> simp [pt]
    rw [this, f0]
  · show f (pt η 1) = v
    have : pt η 1 = 1 := by apply Complex.ext <;> simp [pt]
    rw [this, f1]

/-- a property that is locally constant on the regular part of an open convex set is constant there -/
theorem propag {U : Set (B → ℂ)} (hU : IsOpen U) (hc : Convex ℝ U) {Q : (B → ℂ) → Prop} (h : ∀ x₀ ∈ U, x₀ ∈ Rgl cs → ∃ N ∈ 𝓝 x₀, ∀ x ∈ N, ∀ y ∈ N, Q x → Q y)
    {x y : B → ℂ} (hx : x ∈ U) (hx' : x ∈ Rgl cs) (hy : y ∈ U) (hy' : y ∈ Rgl cs) (hQ : Q x) : Q y := by
  refine (reg_conn cs hU hc).induction₂' (fun x y => Q x → Q y) (fun x hx => ?_) (fun a b c _ _ _ h1 h2 h3 => h2 (h1 h3)) ⟨hx, hx'⟩ ⟨hy, hy'⟩ hQ
  obtain ⟨N, hN, h1⟩ := h x hx.1 hx.2
  filter_upwards [mem_nhdsWithin_of_mem_nhds hN] with y hy
  exact ⟨h1 _ (mem_of_mem_nhds hN) _ hy, h1 _ hy _ (mem_of_mem_nhds hN)⟩

/-- each point has a translate over the closed chamber -/
theorem ex_cl (x : B → ℂ) : ∃ g : W, ∀ i, 0 ≤ (pr M (simpleRoot i) (wC cs g x)).re := by
  obtain ⟨a, b, rfl⟩ := ptt_surj x
  obtain ⟨w, hw⟩ := F9.Glue.exists_mem_closedChamber cs a
  refine ⟨w, fun i => ?_⟩
  have h : 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs w a) := hw i
  rw [wC_ptt, pr_ptt]; simpa using h

/-- near a point `v` of the closed chamber only elements that fix `v` lead to the closed chamber -/
theorem fix_near {v : B →₀ ℝ} (hv : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) :
    ∀ᶠ x in 𝓝 (cv v : B → ℂ), ∀ g : W, (∀ i, 0 ≤ (pr M (simpleRoot i) (wC cs g x)).re) → wC cs g (cv v) = cv v := by
  refine eventually_all.2 fun g => ?_
  by_cases h : wC cs g (cv v) = cv v
  · exact Eventually.of_forall fun _ _ => h
  · have h1 : ∃ i, (pr M (simpleRoot i) (wC cs g (cv v))).re < 0 := by
      by_contra hc
      push Not at hc
      refine h ?_
      rw [wC_cv]
      have h2 : F16.CoxeterSystem.geometricRepresentation cs g v = v := F9.Glue.eq_of_mem_closedChamber cs (x := v) (w := g) hv fun i => by
        have := hc i; rw [wC_cv, pr_cv, Complex.ofReal_re] at this; exact this
      rw [h2]
    obtain ⟨i, hi⟩ := h1
    have hc : Continuous fun x => (pr M (simpleRoot i) (wC cs g x)).re := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hi)] with x hx hg
    exact absurd (hg i) (not_le.2 hx)

end GG

section NB

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {j : B} {r : ℕ} {P : Fin r → Set B}

variable {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {ω' : ∀ c, P c → P c →₀ ℝ} {q' : ∀ c, P c → (P c → ℂ) → ℂ} {t : Fin r → ℝ} {p : ∀ c, (B → ℂ) → P c → ℂ}

/-- good neighbourhoods of a regular point `x₀` and of its images -/
structure IsNb (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) {r : ℕ} (P : Fin r → Set B) (p : ∀ c, (B → ℂ) → P c → ℂ) (x₀ : B → ℂ) (N : Set (B → ℂ)) (N' : ∀ c, Set (P c → ℂ)) : Prop where
  o : IsOpen N
  c : Convex ℝ N
  r : N ⊆ Rgl cs
  mem : x₀ ∈ N
  o' : ∀ c, IsOpen (N' c)
  c' : ∀ c, Convex ℝ (N' c)
  r' : ∀ c, N' c ⊆ Rgl (pcs cs (P c))
  maps : ∀ y ∈ N, ∀ c, p c y ∈ N' c
  cont : ∀ y ∈ N, ∀ c, ContinuousAt (p c) y
  sol : ∀ y ∈ N, ∀ c, ∀ f, IsSolm (pcs cs (P c)) (pchi χ (P c)) m f (p c y) → IsSolm cs χ m (fun y => f (p c y)) y

theorem Dat.nb (H : Dat cs χ m j P ω q ω' q' t p) : ∀ᶠ x₀ in 𝓝 (cv (ω j) : B → ℂ), x₀ ∈ Rgl cs → ∃ N N', IsNb cs χ m P p x₀ N N' := by
  have h1 : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), ∀ c, (∀ b ∈ RR (pcs cs (P c)), pr (F13.restrictMatrix M (P c)) b (p c x) = 0 ↔ pr M (em (P c) b) x = 0) ∧
      ((∀ b ∈ RR cs, pr M b x ≠ 0) → ∀ f, IsSolm (pcs cs (P c)) (pchi χ (P c)) m f (p c x) → IsSolm cs χ m (fun y => f (p c y)) x) ∧ ContinuousAt (p c) x :=
    eventually_all.2 fun c => (H.loc c).mir.and ((H.loc c).sol.and ((H.loc c).an.eventually_analyticAt.mono fun x hx => hx.continuousAt))
  filter_upwards [eventually_eventually_nhds.2 h1] with x₀ h2 hx₀
  have h3 := h2.self_of_nhds
  have h4 : ∀ c, p c x₀ ∈ Rgl (pcs cs (P c)) := fun c b hb h => hx₀ _ (CXV.em_RR cs hb) (((h3 c).1 b hb).1 h)
  have h5 : ∀ᶠ x in 𝓝 x₀, ∀ c, p c x ∈ Cn (pcs cs (P c)) (p c x₀) := eventually_all.2 fun c => (h3 c).2.2.eventually (rgl_nhds _ (h4 c))
  have h7 : ∀ᶠ x in 𝓝 x₀, x ∈ Cn cs x₀ := rgl_nhds cs hx₀
  obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff_ball.1 ((h7.and h5).and h2)
  exact ⟨Metric.ball x₀ δ, fun c => Cn (pcs cs (P c)) (p c x₀), Metric.isOpen_ball, convex_ball _ _, fun x hx => cn_reg cs _ (h6 x hx).1.1, Metric.mem_ball_self hδ, fun c => cn_open _ _, fun c => cn_convex _ _, fun c => cn_reg _ _,
    fun y hy => (h6 y hy).1.2, fun y hy c => ((h6 y hy).2 c).2.2, fun y hy c => ((h6 y hy).2 c).2.1 (cn_reg cs _ (h6 y hy).1.1)⟩

end NB

end VEDGE

namespace VEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR mem_RR one_RR simple_RR)

open CLHREAL (pr_cv lc)

open FUSSLINK (pcs pchi Comps em)

open ORTHM (IsEdgeBasism)

open HREALM (IsTurnm IsRealFormm EBm)

open OBEDGE (tube isOpen_tube convex_tube)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section Ex

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ}

/-- a solution near a point of the tube is a combination of the edge functions -/
theorem exp_ex (hM : IsIrreducible M) (hm : 1 ≤ m) (hω : F8.IsFundamentalWeights M ω) (hq : IsEdgeBasism cs χ m ω q) {x₀ : B → ℂ} (hx₀ : x₀ ∈ tube M) {f : (B → ℂ) → ℂ} (hf : IsSolm cs χ m f x₀) :
    ∃ c : B → ℂ, ∀ᶠ y in 𝓝 x₀, f y = ∑ i, c i * q i y := by
  obtain ⟨q₀, E⟩ := HREALM.ex_model' cs hm hM hω hq
  obtain ⟨g1, g2, g3, -⟩ := BOUNDM.good_tube cs χ m hM
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := SOLM.germ_ex cs χ m hM g1 g2 g3 hx₀ hf
  obtain ⟨c, hc⟩ := HREALM.lc_ex cs hm hM hω E h1.1
  refine ⟨c, ?_⟩
  filter_upwards [h2, g1.mem_nhds hx₀] with y a1 a2
  rw [← a1, hc y a2]; rfl

/-- the coefficients are unique -/
theorem exp_inj (hM : IsIrreducible M) (hm : 1 ≤ m) (hω : F8.IsFundamentalWeights M ω) (hq : IsEdgeBasism cs χ m ω q) {x₀ : B → ℂ} (hx₀ : x₀ ∈ tube M) {c c' : B → ℂ}
    (h : ∀ᶠ y in 𝓝 x₀, ∑ i, c i * q i y = ∑ i, c' i * q i y) : c = c' := by
  obtain ⟨q₀, E⟩ := HREALM.ex_model' cs hm hM hω hq
  obtain ⟨V, h1, h2, h3⟩ := eventually_nhds_iff.1 h
  refine HREALM.lc_inj cs hM hω E fun z hz => ?_
  exact HREALM.sol_eqOn cs χ m convex_tube (fun x hx => HREALM.sol_sum cs χ m Finset.univ (fun i => (hq.1 i).1 x hx) c) (fun x hx => HREALM.sol_sum cs χ m Finset.univ (fun i => (hq.1 i).1 x hx) c') h2 hx₀ h3 (fun x hx _ => h1 x hx) isOpen_tube hz

end Ex

section Sm

variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {j : B} {r : ℕ} {P : Fin r → Set B}

/-- the nodes are `j` and the nodes of the components -/
theorem comps_equiv (hP : Comps M {j} P) : ∃ e : Option (Σ c, P c) ≃ B, e none = j ∧ ∀ c (l : P c), e (some ⟨c, l⟩) = l.1 := by
  have hj : ∀ c, ∀ i ∈ P c, i ≠ j := fun c i hi h => (hP.cover i).2 ⟨c, hi⟩ (Finset.mem_singleton.2 h)
  let E : Option (Σ c, P c) → B := fun x => x.elim j fun y => y.2.1
  have hE : Function.Bijective E := by
    constructor
    · rintro (_ | ⟨c, l⟩) (_ | ⟨c', l'⟩) h
      · rfl
      · exact absurd (show l'.1 = j from h.symm) (hj c' _ l'.2)
      · exact absurd (show l.1 = j from h) (hj c _ l.2)
      · have h1 : l.1 = l'.1 := h
        have hc : c = c' := by
          by_contra hne
          exact Set.disjoint_left.1 (hP.disj c c' hne) l.2 (h1 ▸ l'.2)
        subst hc
        rw [Subtype.ext h1]
    · intro i
      by_cases hi : i = j
      · exact ⟨none, hi.symm⟩
      · obtain ⟨c, hc⟩ := (hP.cover i).1 (by simpa using hi)
        exact ⟨some ⟨c, ⟨i, hc⟩⟩, rfl⟩
  exact ⟨Equiv.ofBijective E hE, rfl, fun _ _ => rfl⟩

theorem sum_B (hP : Comps M {j} P) (φ : B → ℂ) : ∑ i, φ i = φ j + ∑ c, ∑ l : P c, φ l.1 := by
  obtain ⟨e, h1, h2⟩ := comps_equiv hP
  rw [← e.sum_comp φ, Fintype.sum_option, Fintype.sum_sigma, h1]
  simp only [h2]

theorem ext_B (hP : Comps M {j} P) {X : Type} (b₀ : X) (b : ∀ c, P c → X) : ∃ a : B → X, a j = b₀ ∧ ∀ c (l : P c), a l.1 = b c l := by
  obtain ⟨e, h1, h2⟩ := comps_equiv hP
  refine ⟨fun i => (e.symm i).elim b₀ fun y => b y.1 y.2, ?_, fun c l => ?_⟩
  · show (e.symm j).elim b₀ _ = b₀
    rw [← h1, e.symm_apply_apply]; rfl
  · show (e.symm l.1).elim b₀ _ = b c l
    rw [← h2, e.symm_apply_apply]; rfl

end Sm

section HH

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {j : B} {r : ℕ} {P : Fin r → Set B}

variable {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {ω' : ∀ c, P c → P c →₀ ℝ} {q' : ∀ c, P c → (P c → ℂ) → ℂ} {t : Fin r → ℝ} {p : ∀ c, (B → ℂ) → P c → ℂ}

variable {x₀ : B → ℂ} {N : Set (B → ℂ)} {N' : ∀ c, Set (P c → ℂ)}

theorem IsNb.ext (Nb : IsNb cs χ m P p x₀ N N') (hP : Comps M {j} P) {y : B → ℂ} (hy : y ∈ N) {f : ∀ c, (P c → ℂ) → ℂ} (hf : ∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f c) (p c y)) :
    ∃ F : ∀ c, (P c → ℂ) → ℂ, (∀ c, ∀ w ∈ N' c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (F c) w) ∧ ∀ c, F c =ᶠ[𝓝 (p c y)] f c := by
  have h : ∀ c, ∃ F : (P c → ℂ) → ℂ, (∀ w ∈ N' c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m F w) ∧ F =ᶠ[𝓝 (p c y)] f c := fun c => by
    obtain ⟨F, ⟨h1, h2⟩, -⟩ := SOLM.germ_ex (pcs cs (P c)) (pchi χ (P c)) m (hP.irr c) (Nb.o' c) (Nb.c' c) (noM_of _ (Nb.r' c)) (Nb.maps y hy c) (hf c)
    exact ⟨F, h1.1, h2⟩
  choose F h1 h2 using h
  exact ⟨F, h1, h2⟩

theorem IsNb.sum_sol (Nb : IsNb cs χ m P p x₀ N N') {F : ∀ c, (P c → ℂ) → ℂ} {y : B → ℂ} (hy : y ∈ N) (hF : ∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (F c) (p c y)) : IsSolm cs χ m (fun y => ∑ c, F c (p c y)) y := by
  have h := HREALM.sol_sum cs χ m Finset.univ (fun c => Nb.sol y hy c _ (hF c)) fun _ => 1
  simpa only [one_mul] using h

theorem sum_ev {y : B → ℂ} (hc : ∀ c, ContinuousAt (p c) y) {F f : ∀ c, (P c → ℂ) → ℂ} (h : ∀ c, F c =ᶠ[𝓝 (p c y)] f c) : (fun y => ∑ c, F c (p c y)) =ᶠ[𝓝 y] fun y => ∑ c, f c (p c y) := by
  have h1 : ∀ᶠ y' in 𝓝 y, ∀ c, F c (p c y') = f c (p c y') := eventually_all.2 fun c => (hc c).eventually (h c)
  exact h1.mono fun y' h2 => Finset.sum_congr rfl fun c _ => h2 c

variable (cs χ m p)

/-- the statement (1) at the point `x` -/
def Q1 (R : Reg cs → Set ((B → ℂ) → ℂ)) (R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)) (x : B → ℂ) : Prop :=
  ∀ e : Reg cs, vc cs e.1 = x → ∀ e' : ∀ c, Reg (pcs cs (P c)), (∀ c, vc (pcs cs (P c)) (e' c).1 = p c x) →
    ∀ f : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f c) (p c x)) → ((fun y => ∑ c, f c (p c y)) ∈ R e ↔ ∀ c, f c ∈ R' c (e' c))

variable {cs χ m p}

theorem reg_ex {z : B → ℂ} (h : z ∈ Rgl cs) : ∃ e : Reg cs, vc cs e.1 = z := CLRFUNIQ.reg_of cs fun b hb => h b ((mem_RR cs).2 ((CLHREAL.mem_PR cs).1 hb).1)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)}

theorem q1_nb (Nb : IsNb cs χ m P p x₀ N N') (hP : Comps M {j} P) (hR : IsRealFormm cs χ m R) (hR' : ∀ c, IsRealFormm (pcs cs (P c)) (pchi χ (P c)) m (R' c)) {x y : B → ℂ} (hx : x ∈ N) (hy : y ∈ N)
    (h : Q1 cs χ m p R R' x) : Q1 cs χ m p R R' y := by
  intro e he e' he' f hf
  obtain ⟨F, h1, h2⟩ := Nb.ext hP hy hf
  obtain ⟨a, ha⟩ := reg_ex (Nb.r hx)
  choose a' ha' using fun c => reg_ex (Nb.r' c (Nb.maps x hx c))
  have h3 := h a ha a' ha' F fun c => h1 c _ (Nb.maps x hx c)
  have hS : ∀ z ∈ N, IsSolm cs χ m (fun y => ∑ c, F c (p c y)) z := fun z hz => Nb.sum_sol hz fun c => h1 c _ (Nb.maps z hz c)
  have ax : vc cs a.1 ∈ N := by rw [ha]; exact hx
  have ey : vc cs e.1 ∈ N := by rw [he]; exact hy
  have ax' : ∀ c, vc (pcs cs (P c)) (a' c).1 ∈ N' c := fun c => by rw [ha']; exact Nb.maps x hx c
  have ey' : ∀ c, vc (pcs cs (P c)) (e' c).1 ∈ N' c := fun c => by rw [he']; exact Nb.maps y hy c
  have h4 := sum_ev (Nb.cont y hy) h2
  have b1 : (fun y => ∑ c, f c (p c y)) ∈ R e ↔ (fun y => ∑ c, F c (p c y)) ∈ R a :=
    ⟨fun hh => RFJOINM.along cs hR Nb.o Nb.c (noM_of cs Nb.r) hS ey ax (RFJOINM.mem_congr cs hR (by rw [he]; exact h4.symm) hh),
      fun hh => RFJOINM.mem_congr cs hR (by rw [he]; exact h4) (RFJOINM.along cs hR Nb.o Nb.c (noM_of cs Nb.r) hS ax ey hh)⟩
  have b2 : ∀ c, f c ∈ R' c (e' c) ↔ F c ∈ R' c (a' c) := fun c =>
    ⟨fun hh => RFJOINM.along _ (hR' c) (Nb.o' c) (Nb.c' c) (noM_of _ (Nb.r' c)) (h1 c) (ey' c) (ax' c) (RFJOINM.mem_congr _ (hR' c) (by rw [he']; exact (h2 c).symm) hh),
      fun hh => RFJOINM.mem_congr _ (hR' c) (by rw [he']; exact h2 c) (RFJOINM.along _ (hR' c) (Nb.o' c) (Nb.c' c) (noM_of _ (Nb.r' c)) (h1 c) (ax' c) (ey' c) hh)⟩
  rw [b1, h3]
  exact forall_congr' fun c => (b2 c).symm

/-- the statement (1) at a point of the tube near `ω_j` -/
theorem Dat.q1_base (H : Dat cs χ m j P ω q ω' q' t p) {u : B → ℂ} (hu : ∀ i, u i ≠ 0) (hS : FLOWM.SpanOn cs u q R) (hS' : ∀ c, FLOWM.SpanOn (pcs cs (P c)) (fun l : P c => u l.1) (q' c) (R' c))
    {ρ : ∀ c, P c → ℝ} (hρ : ∀ c l, 0 < ρ c l) (hx : x₀ ∈ tube M) (hx' : ∀ c, p c x₀ ∈ tube (F13.restrictMatrix M (P c))) (hc : ∀ c, ContinuousAt (p c) x₀)
    (h : ∀ᶠ y in 𝓝 x₀, ∀ c (l : P c), q l.1 y = (ρ c l : ℂ) * q' c l (p c y)) : Q1 cs χ m p R R' x₀ := by
  have hρ' : ∀ c l, (ρ c l : ℂ) ≠ 0 := fun c l => by exact_mod_cast (hρ c l).ne'
  intro e he e' he' f hf
  rw [hS e (by rw [he]; exact hx), he]
  have h1 : ∀ c, f c ∈ R' c (e' c) ↔ ∃ a : P c → ℝ, ∀ᶠ w in 𝓝 (p c x₀), f c w = ∑ l, (a l : ℂ) * (u l.1 * q' c l w) := fun c => by
    rw [hS' c (e' c) (by rw [he']; exact hx' c), he']
  constructor
  · rintro ⟨a, ha⟩ c
    choose b hb using fun c => exp_ex (H.comps.irr c) H.hm (H.wt' c) (H.edge' c) (hx' c) (hf c)
    obtain ⟨β, β0, β1⟩ := ext_B H.comps (0 : ℂ) fun c l => b c l / ρ c l
    have hb' : ∀ᶠ y in 𝓝 x₀, ∀ c, f c (p c y) = ∑ l, b c l * q' c l (p c y) := eventually_all.2 fun c => (hc c).eventually (hb c)
    have h2 : β = fun i => (a i : ℂ) * u i := by
      refine exp_inj H.irr H.hm H.wt H.edge hx ?_
      filter_upwards [ha, hb', h] with y a1 a2 a3
      rw [sum_B H.comps (fun i => β i * q i y), β0, zero_mul, zero_add]
      simp only [mul_assoc]
      rw [← a1]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [a2 c]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [β1, a3 c l, ← mul_assoc, div_mul_cancel₀ _ (hρ' c l)]
    refine (h1 c).2 ⟨fun l => a l.1 * ρ c l, (hb c).mono fun w hw => ?_⟩
    rw [hw]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 := congrFun h2 l.1
    rw [β1, div_eq_iff (hρ' c l)] at h3
    rw [h3]; push_cast; ring
  · intro hh
    choose a' ha' using fun c => (h1 c).1 (hh c)
    obtain ⟨a, a0, a1⟩ := ext_B H.comps (0 : ℝ) fun c l => a' c l / ρ c l
    refine ⟨a, ?_⟩
    have hb' : ∀ᶠ y in 𝓝 x₀, ∀ c, f c (p c y) = ∑ l, (a' c l : ℂ) * (u l.1 * q' c l (p c y)) := eventually_all.2 fun c => (hc c).eventually (ha' c)
    filter_upwards [hb', h] with y a2 a3
    rw [sum_B H.comps (fun i => (a i : ℂ) * (u i * q i y)), a0, Complex.ofReal_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [a2 c]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [a1, a3 c l, Complex.ofReal_div]
    field_simp [hρ' c l]

/-- a real point of the chamber near `ω_j` -/
theorem base_pt (hω : F8.IsFundamentalWeights M ω) {δ : ℝ} (hδ : 0 < δ) : ∃ x₀ ∈ Metric.ball (cv (ω j) : B → ℂ) δ, x₀ ∈ SecO M j 1 ∧ x₀ ∈ tube M := by
  have h1 := (xx_cont (ω := ω) (ω j : B → ℝ)).tendsto 0
  rw [xx_zero, ← CLBOUND.cv_re2c] at h1
  obtain ⟨s, s1, s2⟩ := (((h1.eventually (Metric.ball_mem_nhds _ hδ)).filter_mono nhdsWithin_le_nhds : ∀ᶠ s : ℝ in 𝓝[>] 0, _).and self_mem_nhdsWithin).exists
  have s3 : (0 : ℝ) < s := s2
  refine ⟨_, s1, xx_sec hω (CLHREAL.om_cCh hω j) s3 one_pos, fun i => ?_⟩
  have := CLHREAL.om_cCh hω j i
  rw [xx_val hω, Complex.ofReal_re]; linarith

/-- the data at one ball around `ω_j` -/
theorem Dat.start (H : Dat cs χ m j P ω q ω' q' t p) : ∃ ρ : ∀ c, P c → ℝ, (∀ c l, 0 < ρ c l) ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, (∀ x ∈ Metric.ball (cv (ω j) : B → ℂ) δ, (x ∈ Rgl cs → ∃ N N', IsNb cs χ m P p x N N') ∧ ∀ c, ContinuousAt (p c) x) ∧
    ∃ x₀ ∈ Metric.ball (cv (ω j) : B → ℂ) δ, x₀ ∈ tube M ∧ (∀ c, p c x₀ ∈ tube (F13.restrictMatrix M (P c))) ∧ ∀ᶠ y in 𝓝 x₀, ∀ c (l : P c), q l.1 y = (ρ c l : ℂ) * q' c l (p c y) := by
  obtain ⟨ρ, h1, h2, -⟩ := unitProof_S3 B W M cs χ m j r P ω q ω' q' t p H
  have hcont : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), ∀ c, ContinuousAt (p c) x := eventually_all.2 fun c => (H.loc c).an.eventually_analyticAt.mono fun x hx => hx.continuousAt
  obtain ⟨δ₀, hδ₀, h3⟩ := Metric.eventually_nhds_iff_ball.1 ((H.nb.and (h2 1)).and hcont)
  refine ⟨ρ, h1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ge_mem_nhds hδ₀)] with δ hδ hδ'
  have hsub := Metric.ball_subset_ball (x := (cv (ω j) : B → ℂ)) hδ'
  refine ⟨fun x hx => ⟨(h3 x (hsub hx)).1.1, (h3 x (hsub hx)).2⟩, ?_⟩
  obtain ⟨x₀, a1, a2, a3⟩ := base_pt (j := j) H.wt (show (0 : ℝ) < δ from hδ)
  refine ⟨x₀, a1, a3, fun c => (((h3 x₀ (hsub a1)).1.2 (secO_sec a2)).2 c).1, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds a1, (secO_open 1).mem_nhds a2] with y b1 b2 c l
  exact (((h3 y (hsub b1)).1.2 (secO_sec b2)).2 c).2 l

/-- **(S4) (1)** at all regular points near `ω_j` -/
theorem Dat.q1 (H : Dat cs χ m j P ω q ω' q' t p) {u : B → ℂ} (hu : ∀ i, u i ≠ 0) (hR : IsRealFormm cs χ m R) (hS : FLOWM.SpanOn cs u q R) (hR' : ∀ c, IsRealFormm (pcs cs (P c)) (pchi χ (P c)) m (R' c))
    (hS' : ∀ c, FLOWM.SpanOn (pcs cs (P c)) (fun l : P c => u l.1) (q' c) (R' c)) : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), x ∈ Rgl cs → Q1 cs χ m p R R' x := by
  obtain ⟨ρ, h1, h2⟩ := H.start
  obtain ⟨δ, ⟨h3, x₀, a1, a2, a3, a4⟩, hδ⟩ := (h2.and self_mem_nhdsWithin).exists
  have hb := H.q1_base hu hS hS' h1 a2 a3 (h3 x₀ a1).2 a4
  filter_upwards [Metric.ball_mem_nhds _ hδ] with x hx hx'
  refine propag cs Metric.isOpen_ball (convex_ball _ _) (fun y hy hy' => ?_) a1 (rgl_of cs (OBEDGE.noMirror_tube cs) a2) hx hx' hb
  obtain ⟨N, N', Nb⟩ := (h3 y hy).1 hy'
  exact ⟨N, Nb.o.mem_nhds Nb.mem, fun a ha b hb h => q1_nb Nb H.comps hR hR' ha hb h⟩

/-- **(S4) (2)**: the pull back of one function -/
theorem q2_of (hR' : ∀ c, IsRealFormm (pcs cs (P c)) (pchi χ (P c)) m (R' c)) {x : B → ℂ} (h : Q1 cs χ m p R R' x) {e : Reg cs} (he : vc cs e.1 = x) {e' : ∀ c, Reg (pcs cs (P c))} (he' : ∀ c, vc (pcs cs (P c)) (e' c).1 = p c x)
    (c : Fin r) {f : (P c → ℂ) → ℂ} (hf : f ∈ R' c (e' c)) : (fun y => f (p c y)) ∈ R e := by
  let g : ∀ c, (P c → ℂ) → ℂ := Function.update (fun c _ => 0) c f
  have g0 : ∀ c, (fun _ => 0 : (P c → ℂ) → ℂ) ∈ R' c (e' c) := fun c => by
    obtain ⟨Q, -, hQ⟩ := (hR' c).1 (e' c)
    exact (hQ.self_of_nhds _).2 ⟨0, Eventually.of_forall fun z => by simp⟩
  have g1 : ∀ c, g c ∈ R' c (e' c) := fun c' => by
    by_cases hc : c' = c
    · subst hc; simp only [g, Function.update_self]; exact hf
    · simp only [g, Function.update_of_ne hc]; exact g0 c'
  have h1 := (h e he e' he' g fun c => by have := RFJOINM.mem_sol _ (hR' c) (g1 c); rwa [he'] at this).2 g1
  have h2 : (fun y => ∑ c, g c (p c y)) = fun y => f (p c y) := by
    funext y
    rw [Finset.sum_eq_single c (fun c' _ hc => by simp only [g, Function.update_of_ne hc]) fun h => absurd (Finset.mem_univ c) h]
    simp only [g, Function.update_self]
  rwa [h2] at h1

end HH

end VEDGE

namespace VEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR mem_RR one_RR simple_RR)

open CLHREAL (pr_cv lc wC wC_inv wC_inv')

open FUSSLINK (pcs pchi Comps em)

open ORTHM (IsEdgeBasism)

open HREALM (IsTurnm IsRealFormm EBm)

open OBEDGE (tube isOpen_tube convex_tube)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section T0

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {z x : B → ℂ} {f f' g : (B → ℂ) → ℂ}

theorem path_cont (z v : B → ℂ) : Continuous fun s : ℝ => z + (s : ℂ) • v := by fun_prop

theorem path_one (z x : B → ℂ) : z + ((1 : ℝ) : ℂ) • (x - z) = x := by simp

theorem Tends0.congr (h : Tends0 cs χ m z f x) (e : f =ᶠ[𝓝 x] f') : Tends0 cs χ m z f' x := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, h1, h2.trans e, h3⟩

theorem Tends0.lin (h : Tends0 cs χ m z f x) (h' : Tends0 cs χ m z g x) (a b : ℂ) : Tends0 cs χ m z (fun y => a * f y + b * g y) x := by
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨G, g1, g2, g3⟩ := h'
  refine ⟨fun y => a * F y + b * G y, fun s hs hs' => (SOLM.isSol_lin cs χ m (h1 s hs hs') (g1 s hs hs') a b).1, ?_, ?_⟩
  · filter_upwards [h2, g2] with y a1 a2; rw [a1, a2]
  · have := (h3.const_mul a).add (g3.const_mul b); simpa using this

/-- two continuations along the segment are equal on it -/
theorem path_eq {F G : (B → ℂ) → ℂ} (hF : ∀ s : ℝ, 0 < s → s ≤ 1 → IsSolm cs χ m F (z + (s : ℂ) • (x - z))) (hG : ∀ s : ℝ, 0 < s → s ≤ 1 → IsSolm cs χ m G (z + (s : ℂ) • (x - z))) (h : F =ᶠ[𝓝 x] G) :
    ∀ s : ℝ, 0 < s → s ≤ 1 → F (z + (s : ℂ) • (x - z)) = G (z + (s : ℂ) • (x - z)) := by
  let γ : ℂ → B → ℂ := fun s => z + s • (x - z)
  have hγ : ∀ s, AnalyticAt ℂ γ s := fun s => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  let S : Set ℂ := (fun s : ℝ => (s : ℂ)) '' Set.Ioc 0 1
  have hS : IsPreconnected S := isPreconnected_Ioc.image _ Complex.continuous_ofReal.continuousOn
  have aF : AnalyticOnNhd ℂ (fun s => F (γ s)) S := by
    rintro _ ⟨s, hs, rfl⟩
    exact AnalyticAt.comp (g := F) (f := γ) (hF s hs.1 hs.2).1 (hγ _)
  have aG : AnalyticOnNhd ℂ (fun s => G (γ s)) S := by
    rintro _ ⟨s, hs, rfl⟩
    exact AnalyticAt.comp (g := G) (f := γ) (hG s hs.1 hs.2).1 (hγ _)
  have h1 : γ ((1 : ℝ) : ℂ) = x := path_one z x
  have h2 : (fun s => F (γ s)) =ᶠ[𝓝 ((1 : ℝ) : ℂ)] fun s => G (γ s) := by
    have h3 := (hγ ((1 : ℝ) : ℂ)).continuousAt.tendsto
    rw [h1] at h3
    exact h3.eventually h
  intro s hs hs'
  exact aF.eqOn_of_preconnected_of_eventuallyEq aG hS ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩ h2 ⟨s, ⟨hs, hs'⟩, rfl⟩

theorem Tends0.lim (h : Tends0 cs χ m z f x) {G : (B → ℂ) → ℂ} (hG : ∀ s : ℝ, 0 < s → s ≤ 1 → IsSolm cs χ m G (z + (s : ℂ) • (x - z))) (e : G =ᶠ[𝓝 x] f) : Tendsto (fun s : ℝ => G (z + (s : ℂ) • (x - z))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ge_mem_nhds one_pos)] with s hs hs'
  exact path_eq h1 hG (h2.trans e.symm) s hs hs'

/-- transport by an element of `W` that fixes `z` -/
theorem Tends0.act (w : W) (hw : wC cs w z = z) (h : Tends0 cs χ m z (fun y => f (wC cs w y)) x) : Tends0 cs χ m z f (wC cs w x) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  have e : ∀ s : ℝ, wC cs w⁻¹ (z + (s : ℂ) • (wC cs w x - z)) = z + (s : ℂ) • (x - z) := fun s => by
    have hw' : wC cs w⁻¹ z = z := by conv_lhs => rw [← hw]; exact wC_inv cs w z
    rw [map_add, map_smul, map_sub, wC_inv, hw']
  refine ⟨fun y => F (wC cs w⁻¹ y), fun s hs hs' => HREALM.sol_act cs χ m w⁻¹ (by rw [e]; exact h1 s hs hs'), ?_, ?_⟩
  · have h4 : Tendsto (wC cs w⁻¹) (𝓝 (wC cs w x)) (𝓝 x) := by
      have := (wC cs w⁻¹).continuous.tendsto (wC cs w x); rwa [wC_inv] at this
    filter_upwards [h4.eventually h2] with y hy
    rw [hy, wC_inv']
  · simp only [e]; exact h3

/-- near `z` the segment to `z` stays in the cone of its end -/
theorem seg_cn (cs : CoxeterSystem M W) (z : B → ℂ) : ∀ᶠ x in 𝓝 z, x ∈ Rgl cs → ∀ s : ℝ, 0 < s → s ≤ 1 → z + (s : ℂ) • (x - z) ∈ Cn cs x := by
  have h : ∀ᶠ x in 𝓝 z, ∀ b ∈ RR cs, 0 ≤ (pr M b z / pr M b x).re := by
    refine (Filter.eventually_all_finset _).2 fun b _ => ?_
    by_cases hb : pr M b z = 0
    · exact Eventually.of_forall fun x => by rw [hb]; simp
    · have h1 : ContinuousAt (fun x => (pr M b z / pr M b x).re) z := Complex.continuous_re.continuousAt.comp (continuousAt_const.div (pr M b).continuous.continuousAt hb)
      have h2 : 0 < (pr M b z / pr M b z).re := by rw [div_self hb]; exact one_pos
      exact (h1.eventually (lt_mem_nhds h2)).mono fun x hx => hx.le
  filter_upwards [h] with x h1 hx s hs hs' b hb
  have e : pr M b (z + (s : ℂ) • (x - z)) / pr M b x = ((1 - s : ℝ) : ℂ) * (pr M b z / pr M b x) + (s : ℂ) := by
    rw [map_add, map_smul, map_sub, smul_eq_mul]; field_simp [hx b hb]; push_cast; ring
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  nlinarith [mul_nonneg (sub_nonneg.2 hs') (h1 b hb)]

end T0

section Lc

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {K : Set B} {z : B → ℂ} {t : ℝ} {P : (B → ℂ) → K → ℂ}

theorem IsLoc.prz (L : IsLoc cs χ m K z t P) : CXV.prL cs K z = 0 := CXV.nondeg (pcs cs K) fun i => by
  have h := L.pz (simple_RR (pcs cs K) i)
  rw [FUSSLINK.em_simple] at h
  rw [CXV.prL_spec cs K i, h]

/-- the continuation of one pull back along the segment, and its limit `0` -/
theorem IsLoc.seg (L : IsLoc cs χ m K z t P) (hM' : IsIrreducible (F13.restrictMatrix M K)) : ∀ᶠ x in 𝓝 z, x ∈ Rgl cs → ∀ g, IsSolm (pcs cs K) (pchi χ K) m g (P x) →
    ∃ G, G =ᶠ[𝓝 (P x)] g ∧ (∀ s : ℝ, 0 < s → s ≤ 1 → IsSolm (pcs cs K) (pchi χ K) m G (P (z + (s : ℂ) • (x - z)))) ∧ Tendsto (fun s : ℝ => G (P (z + (s : ℂ) • (x - z)))) (𝓝[>] 0) (𝓝 0) := by
  have ht := L.pos
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (L.ratio (show 0 < t / 2 by linarith))
  filter_upwards [Metric.ball_mem_nhds z hδ] with x hx hxr g hg
  set w₀ : K → ℂ := (t : ℂ) • CXV.prL cs K x with hw₀
  have hb0 : ∀ b ∈ RR (pcs cs K), pr (F13.restrictMatrix M K) b w₀ = t * pr M (em K b) x := fun b _ => by rw [hw₀, map_smul, smul_eq_mul, CXV.proj_pr (CXV.prL_spec cs K)]
  have hne : ∀ b ∈ RR (pcs cs K), pr M (em K b) x ≠ 0 := fun b hb => hxr _ (CXV.em_RR cs hb)
  have hw : w₀ ∈ Rgl (pcs cs K) := fun b hb => by rw [hb0 b hb]; exact mul_ne_zero (by exact_mod_cast ht.ne') (hne b hb)
  have hp : ∀ s : ℝ, 0 < s → s ≤ 1 → P (z + (s : ℂ) • (x - z)) ∈ Cn (pcs cs K) w₀ := fun s hs hs' b hb => by
    have h1 : z + (s : ℂ) • (x - z) ∈ Metric.ball z δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      rw [Metric.mem_ball, dist_eq_norm] at hx
      exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans_lt hx
    have h2 := h _ h1 b hb
    have h3 : pr M (em K b) (z + (s : ℂ) • (x - z)) = (s : ℂ) * pr M (em K b) x := by rw [map_add, map_smul, map_sub, L.pz hb]; simp
    rw [h3] at h2
    rw [hb0 b hb]
    set y := pr (F13.restrictMatrix M K) b (P (z + (s : ℂ) • (x - z)))
    set v := pr M (em K b) x
    have hv : v ≠ 0 := hne b hb
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have h4 : ‖y / (t * v) - s‖ ≤ s / 2 := by
      have e1 : y / (t * v) - s = (y - t * (s * v)) / (t * v) := by field_simp
      rw [e1, norm_div, div_le_iff₀ (norm_pos_iff.2 (mul_ne_zero ht' hv))]
      refine h2.trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos ht]; ring
    have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h4)).1
    rw [Complex.sub_re, Complex.ofReal_re] at h5
    linarith
  have hx1 : P x ∈ Cn (pcs cs K) w₀ := by have := hp 1 one_pos le_rfl; rwa [path_one] at this
  obtain ⟨G, ⟨g1, g2⟩, -⟩ := SOLM.germ_ex (pcs cs K) (pchi χ K) m hM' (cn_open _ w₀) (cn_convex _ w₀) (noM_of _ (cn_reg _ w₀)) hx1 hg
  refine ⟨G, g2, fun s hs hs' => g1.1 _ (hp s hs hs'), ?_⟩
  have hd : Tendsto (fun s : ℝ => ((s⁻¹ : ℝ) : ℂ) • P (z + (s : ℂ) • (x - z))) (𝓝[>] 0) (𝓝 w₀) := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 := (h1.smul_const (x - z)).const_add z
    rw [one_smul] at h2
    have h0 : z + ((0 : ℝ) : ℂ) • (x - z) = z := by simp
    have h3 : HasDerivAt (fun s : ℝ => P (z + (s : ℂ) • (x - z))) (((t : ℂ) • CXV.prL cs K) (x - z)) 0 := by
      have h4 : HasFDerivAt P (((t : ℂ) • CXV.prL cs K).restrictScalars ℝ) (z + ((0 : ℝ) : ℂ) • (x - z)) := by rw [h0]; exact L.der.restrictScalars ℝ
      exact h4.comp_hasDerivAt 0 h2
    have h5 : ((t : ℂ) • CXV.prL cs K) (x - z) = w₀ := by rw [ContinuousLinearMap.smul_apply, map_sub, L.prz, sub_zero]
    rw [h5] at h3
    have h6 := (hasDerivAt_iff_tendsto_slope_zero.1 h3).mono_left (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s (hs : 0 < s) => hs.ne'))
    refine h6.congr fun s => ?_
    rw [zero_add, h0, L.zero, sub_zero]
    exact (Complex.coe_smul _ _).symm
  have hG : Tendsto (fun s : ℝ => G (((s⁻¹ : ℝ) : ℂ) • P (z + (s : ℂ) • (x - z)))) (𝓝[>] 0) (𝓝 (G w₀)) := (g1.1 _ (cn_self _ hw)).1.continuousAt.tendsto.comp hd
  set κ : ℝ := ((m : ℝ) * (pchi χ K).order + 2) / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have he : Tendsto (fun s : ℝ => ((Real.exp (κ * Real.log s) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (κ * Real.log s)) (𝓝[>] 0) (𝓝 0) := Real.tendsto_exp_atBot.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hκ0)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    rwa [Complex.ofReal_zero] at h2
  have h7 := he.mul hG
  rw [zero_mul] at h7
  refine h7.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ge_mem_nhds one_pos)] with s hs hs'
  have hs0 : (0 : ℝ) < s := hs
  have h8 := hom_real (cs := pcs cs K) (χ := pchi χ K) (m := m) (f := G) (w := ((s⁻¹ : ℝ) : ℂ) • P (z + (s : ℂ) • (x - z))) (fun r hr => g1.1 _ (cn_smul _ (cn_smul _ (hp s hs0 hs') (inv_pos.2 hs0)) hr)) hs0
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0.ne', Complex.ofReal_one, one_smul] at h8
  exact h8.symm

end Lc

end VEDGE

namespace VEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open CLSOL (RR mem_RR one_RR simple_RR)

open CLHREAL (pr_cv lc wC wC_inv wC_inv' pr_wC)

open FUSSLINK (pcs pchi Comps em)

open ORTHM (IsEdgeBasism)

open HREALM (IsTurnm IsRealFormm EBm)

open OBEDGE (tube isOpen_tube convex_tube)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section Not

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {j : B}

variable {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ}

theorem rgl_wC (g : W) {x : B → ℂ} (hx : x ∈ Rgl cs) : wC cs g x ∈ Rgl cs := fun b hb => by
  obtain ⟨w, i, rfl⟩ := (mem_RR cs).1 hb
  rw [pr_wC]
  exact hx _ ((mem_RR cs).2 ⟨g⁻¹ * w, i, by rw [F16.Glue.geometricRepresentation_mul_apply]⟩)

/-- over the closed chamber the continuation of `q_j` has the limit `1` at `ω_j` -/
theorem cl_not (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (hq : IsEdgeBasism cs χ m ω q) {y : B → ℂ} (hy : ∀ i, 0 ≤ (pr M (simpleRoot i) y).re) (hyr : y ∈ Rgl cs)
    (hseg : ∀ s : ℝ, 0 < s → s ≤ 1 → (cv (ω j) : B → ℂ) + (s : ℂ) • (y - cv (ω j)) ∈ Cn cs y) : ∃ F, IsSolm cs χ m F y ∧ ¬ Tends0 cs χ m (cv (ω j)) F y := by
  have hcl := CLBOUND.closure_tube cs χ hM
  have hy1 : y ∈ closure (tube M) := by rw [hcl]; exact hy
  obtain ⟨a₀, a1, a2⟩ := mem_closure_iff_nhds.1 hy1 _ (rgl_nhds cs hyr)
  obtain ⟨F, F1, F2⟩ := HREALM.sol_ext cs χ m hM (cn_open cs y) (cn_convex cs y) (noM_of cs (cn_reg cs y)) isOpen_tube convex_tube a1 a2 (f := q j) fun x hx => (hq.1 j).1 x hx
  have hF : ∀ w ∈ Cn cs y, w ∈ closure (tube M) → F w = q j w := fun w hw hw' => by
    have h1 : w ∈ closure (Cn cs y ∩ tube M) := (cn_open cs y).inter_closure ⟨hw, hw'⟩
    have nb : (𝓝[Cn cs y ∩ tube M] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1
    have t1 : Tendsto F (𝓝[Cn cs y ∩ tube M] w) (𝓝 (F w)) := (F1 w hw).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (q j) (𝓝[Cn cs y ∩ tube M] w) (𝓝 (q j w)) := ((hq.1 j).2 w hw').tendsto.mono_left (nhdsWithin_mono _ (Set.inter_subset_right.trans subset_closure))
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with v hv using (F2 v hv.2 hv.1).symm
  refine ⟨F, F1 y (cn_self cs hyr), fun hT => ?_⟩
  have h1 := hT.lim (G := F) (fun s hs hs' => F1 _ (hseg s hs hs')) EventuallyEq.rfl
  have hzr : ∀ i, 0 ≤ (pr M (simpleRoot i) (cv (ω j) : B → ℂ)).re := fun i => by rw [om_val hω]; split_ifs <;> simp
  have hp : ∀ s : ℝ, 0 < s → s ≤ 1 → (cv (ω j) : B → ℂ) + (s : ℂ) • (y - cv (ω j)) ∈ closure (tube M) := fun s hs hs' => by
    rw [hcl]; intro i
    have e : pr M (simpleRoot i) ((cv (ω j) : B → ℂ) + (s : ℂ) • (y - cv (ω j))) = ((1 - s : ℝ) : ℂ) * pr M (simpleRoot i) (cv (ω j)) + (s : ℂ) * pr M (simpleRoot i) y := by
      rw [map_add, map_smul, map_sub, smul_eq_mul]; push_cast; ring
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hs') (hzr i)) (mul_nonneg hs.le (hy i))
  have hz : (cv (ω j) : B → ℂ) ∈ closure (tube M) := by rw [hcl]; exact hzr
  have ev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ge_mem_nhds one_pos)] with s hs hs' using ⟨hs, hs'⟩
  have h2 : Tendsto (fun s : ℝ => q j ((cv (ω j) : B → ℂ) + (s : ℂ) • (y - cv (ω j)))) (𝓝[>] 0) (𝓝 (q j (cv (ω j)))) := by
    refine ((hq.1 j).2 _ hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ev.mono fun s hs => hp s hs.1 hs.2⟩)
    have h3 := (path_cont (cv (ω j) : B → ℂ) (y - cv (ω j))).tendsto 0
    rw [Complex.ofReal_zero, zero_smul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h4 := tendsto_nhds_unique (h1.congr' (ev.mono fun s hs => hF _ (hseg s hs.1 hs.2) (hp s hs.1 hs.2))) h2
  rw [hq.2, ite_eq_left rfl] at h4
  exact zero_ne_one h4

/-- near `ω_j`, at each regular point there is a solution that does not tend to `0` at `ω_j` -/
theorem ex_not (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (hq : IsEdgeBasism cs χ m ω q) : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), x ∈ Rgl cs → ∃ h, IsSolm cs χ m h x ∧ ¬ Tends0 cs χ m (cv (ω j)) h x := by
  have h1 : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), ∀ g : W, wC cs g (cv (ω j)) = cv (ω j) → wC cs g x ∈ Rgl cs → ∀ s : ℝ, 0 < s → s ≤ 1 → (cv (ω j) : B → ℂ) + (s : ℂ) • (wC cs g x - cv (ω j)) ∈ Cn cs (wC cs g x) := by
    refine eventually_all.2 fun g => ?_
    by_cases hg : wC cs g (cv (ω j)) = cv (ω j)
    · have h2 := (wC cs g).continuous.tendsto (cv (ω j)); rw [hg] at h2
      exact (h2.eventually (seg_cn cs _)).mono fun x hx _ => hx
    · exact Eventually.of_forall fun x h => absurd h hg
  filter_upwards [h1, fix_near cs (v := ω j) fun i => by have := CLHREAL.om_cCh hω j i; rwa [OBEDGE.prR_coe] at this] with x h2 h3 hx
  obtain ⟨g, hg⟩ := ex_cl cs x
  have hgz := h3 g hg
  have hgr := rgl_wC g hx
  obtain ⟨F, a1, a2⟩ := cl_not (χ := χ) hM hω hq hg hgr (h2 g hgz hgr)
  exact ⟨fun y => F (wC cs g y), HREALM.sol_act cs χ m g a1, fun h => a2 (Tends0.act g hgz h)⟩

end Not

section JJ

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {j : B} {r : ℕ} {P : Fin r → Set B}

variable {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {ω' : ∀ c, P c → P c →₀ ℝ} {q' : ∀ c, P c → (P c → ℂ) → ℂ} {t : Fin r → ℝ} {p : ∀ c, (B → ℂ) → P c → ℂ}

variable {x₀ : B → ℂ} {N : Set (B → ℂ)} {N' : ∀ c, Set (P c → ℂ)}

variable (cs χ m p)

/-- `f` is near `x` a sum of pull backs of solutions -/
def InS (x : B → ℂ) (f : (B → ℂ) → ℂ) : Prop := ∃ g : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (g c) (p c x)) ∧ ∀ᶠ y in 𝓝 x, f y = ∑ c, g c (p c y)

/-- modulo the sums of pull backs the solutions near `x` are the multiples of one solution -/
def P2 (x : B → ℂ) : Prop := ∃ h, IsSolm cs χ m h x ∧ ∀ f, IsSolm cs χ m f x → ∃ (a : ℂ) (g : ∀ c, (P c → ℂ) → ℂ), (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (g c) (p c x)) ∧ ∀ᶠ y in 𝓝 x, f y = a * h y + ∑ c, g c (p c y)

variable {cs χ m p}

theorem p2_nb (Nb : IsNb cs χ m P p x₀ N N') (hM : IsIrreducible M) (hP : Comps M {j} P) {x y : B → ℂ} (hx : x ∈ N) (hy : y ∈ N) (h : P2 cs χ m p x) : P2 cs χ m p y := by
  obtain ⟨h₀, h1, h2⟩ := h
  have ext1 : ∀ {f : (B → ℂ) → ℂ} {z : B → ℂ}, z ∈ N → IsSolm cs χ m f z → ∃ F, (∀ w ∈ N, IsSolm cs χ m F w) ∧ F =ᶠ[𝓝 z] f := fun {f z} hz hf => by
    obtain ⟨F, ⟨a1, a2⟩, -⟩ := SOLM.germ_ex cs χ m hM Nb.o Nb.c (noM_of cs Nb.r) hz hf
    exact ⟨F, a1.1, a2⟩
  obtain ⟨H, H1, H2⟩ := ext1 hx h1
  refine ⟨H, H1 y hy, fun f hf => ?_⟩
  obtain ⟨F, F1, F2⟩ := ext1 hy hf
  obtain ⟨a, g, g1, g2⟩ := h2 F (F1 x hx)
  obtain ⟨G, G1, G2⟩ := Nb.ext hP hx g1
  have hS : ∀ z ∈ N, IsSolm cs χ m (fun y => ∑ c, G c (p c y)) z := fun z hz => Nb.sum_sol hz fun c => G1 c _ (Nb.maps z hz c)
  have h3 : ∀ᶠ y in 𝓝 x, F y = a * H y + 1 * ∑ c, G c (p c y) := by
    filter_upwards [g2, H2, sum_ev (Nb.cont x hx) G2] with y b1 b2 b3
    rw [b1, b2, one_mul]
    exact congrArg _ b3.symm
  obtain ⟨V, v1, v2, v3⟩ := eventually_nhds_iff.1 h3
  have h4 : Set.EqOn F (fun y => a * H y + 1 * ∑ c, G c (p c y)) N := HREALM.sol_eqOn cs χ m Nb.c F1 (fun z hz => (SOLM.isSol_lin cs χ m (H1 z hz) (hS z hz) a 1).1) v2 hx v3 (fun z hz _ => v1 z hz) Nb.o
  refine ⟨a, G, fun c => G1 c _ (Nb.maps y hy c), ?_⟩
  filter_upwards [F2, Nb.o.mem_nhds hy] with z b1 b2
  rw [← b1, h4 b2]
  show a * H z + 1 * _ = _
  rw [one_mul]

theorem Dat.p2_base (H : Dat cs χ m j P ω q ω' q' t p) {ρ : ∀ c, P c → ℝ} (hx : x₀ ∈ tube M) (hx' : ∀ c, p c x₀ ∈ tube (F13.restrictMatrix M (P c)))
    (h : ∀ᶠ y in 𝓝 x₀, ∀ c (l : P c), q l.1 y = (ρ c l : ℂ) * q' c l (p c y)) : P2 cs χ m p x₀ := by
  refine ⟨q j, (H.edge.1 j).1 _ hx, fun f hf => ?_⟩
  obtain ⟨b, hb⟩ := exp_ex H.irr H.hm H.wt H.edge hx hf
  refine ⟨b j, fun c w => ∑ l : P c, (b l.1 * ρ c l) * q' c l w, fun c => HREALM.sol_sum _ _ m Finset.univ (fun l => ((H.edge' c).1 l).1 _ (hx' c)) _, ?_⟩
  filter_upwards [hb, h] with y a1 a2
  rw [a1, sum_B H.comps (fun i => b i * q i y)]
  congr 1
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
  rw [a2 c l, mul_assoc]

theorem Dat.p2 (H : Dat cs χ m j P ω q ω' q' t p) : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), x ∈ Rgl cs → P2 cs χ m p x := by
  obtain ⟨ρ, h1, h2⟩ := H.start
  obtain ⟨δ, ⟨h3, x₀, a1, a2, a3, a4⟩, hδ⟩ := (h2.and self_mem_nhdsWithin).exists
  filter_upwards [Metric.ball_mem_nhds _ hδ] with x hx hx'
  refine propag cs Metric.isOpen_ball (convex_ball _ _) (fun y hy hy' => ?_) a1 (rgl_of cs (OBEDGE.noMirror_tube cs) a2) hx hx' (H.p2_base a2 a3 a4)
  obtain ⟨N, N', Nb⟩ := (h3 y hy).1 hy'
  exact ⟨N, Nb.o.mem_nhds Nb.mem, fun a ha b hb h => p2_nb Nb H.irr H.comps ha hb h⟩

/-- the sums of pull backs tend to `0` at `ω_j` -/
theorem Dat.ins (H : Dat cs χ m j P ω q ω' q' t p) : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), x ∈ Rgl cs → ∀ f, InS cs χ m p x f → Tends0 cs χ m (cv (ω j)) f x := by
  have hs : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), ∀ c, ((∀ b ∈ RR cs, pr M b x ≠ 0) → ∀ f, IsSolm (pcs cs (P c)) (pchi χ (P c)) m f (p c x) → IsSolm cs χ m (fun y => f (p c y)) x) ∧ ContinuousAt (p c) x :=
    eventually_all.2 fun c => (H.loc c).sol.and ((H.loc c).an.eventually_analyticAt.mono fun x hx => hx.continuousAt)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 hs
  have hg : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), ∀ c, x ∈ Rgl cs → ∀ g, IsSolm (pcs cs (P c)) (pchi χ (P c)) m g (p c x) → ∃ G, G =ᶠ[𝓝 (p c x)] g ∧ (∀ s : ℝ, 0 < s → s ≤ 1 → IsSolm (pcs cs (P c)) (pchi χ (P c)) m G (p c ((cv (ω j) : B → ℂ) + (s : ℂ) • (x - cv (ω j))))) ∧
      Tendsto (fun s : ℝ => G (p c ((cv (ω j) : B → ℂ) + (s : ℂ) • (x - cv (ω j))))) (𝓝[>] 0) (𝓝 0) := eventually_all.2 fun c => (H.loc c).seg (H.comps.irr c)
  filter_upwards [Metric.ball_mem_nhds _ hδ, hg, seg_cn cs (cv (ω j))] with x hx h1 h2 hxr f ⟨g, g1, g2⟩
  choose G G1 G2 G3 using fun c => h1 c hxr (g c) (g1 c)
  have hb : ∀ s : ℝ, 0 < s → s ≤ 1 → (cv (ω j) : B → ℂ) + (s : ℂ) • (x - cv (ω j)) ∈ Metric.ball (cv (ω j) : B → ℂ) δ := fun s hs hs' => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans_lt hx
  refine ⟨fun y => ∑ c, G c (p c y), fun s hs hs' => ?_, ?_, ?_⟩
  · have h3 := HREALM.sol_sum cs χ m Finset.univ (fun c => (h _ (hb s hs hs') c).1 (cn_reg cs x (h2 hxr s hs hs')) _ (G2 c s hs hs')) fun _ => 1
    simpa only [one_mul] using h3
  · refine (sum_ev (fun c => (h x hx c).2) G1).trans ?_
    filter_upwards [g2] with y hy using hy.symm
  · have h3 := tendsto_finsetSum Finset.univ fun c _ => G3 c
    rwa [Finset.sum_const_zero] at h3

/-- **(S4) (3)** at all regular points near `ω_j` -/
theorem Dat.q3 (H : Dat cs χ m j P ω q ω' q' t p) : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), x ∈ Rgl cs → ∀ f, IsSolm cs χ m f x → (Tends0 cs χ m (cv (ω j)) f x ↔ InS cs χ m p x f) := by
  filter_upwards [H.p2, H.ins, ex_not (χ := χ) (j := j) H.irr H.wt H.edge] with x h1 h2 h3 hx f hf
  refine ⟨fun hT => ?_, h2 hx f⟩
  obtain ⟨h₀, a1, a2⟩ := h1 hx
  obtain ⟨h₁, b1, b2⟩ := h3 hx
  obtain ⟨a, g, g1, g2⟩ := a2 f hf
  obtain ⟨a', g', g1', g2'⟩ := a2 h₁ b1
  have s1 : InS cs χ m p x (fun y => ∑ c, g c (p c y)) := ⟨g, g1, Eventually.of_forall fun _ => rfl⟩
  have s2 : InS cs χ m p x (fun y => ∑ c, g' c (p c y)) := ⟨g', g1', Eventually.of_forall fun _ => rfl⟩
  have ha' : a' ≠ 0 := fun h0 => b2 (h2 hx h₁ ⟨g', g1', by filter_upwards [g2'] with y hy; rw [hy, h0, zero_mul, zero_add]⟩)
  by_cases ha : a = 0
  · exact ⟨g, g1, by filter_upwards [g2] with y hy; rw [hy, ha, zero_mul, zero_add]⟩
  · refine absurd ?_ b2
    have t1 := (hT.lin (h2 hx _ s1) (a' / a) (-(a' / a))).lin (h2 hx _ s2) 1 1
    refine t1.congr ?_
    filter_upwards [g2, g2'] with y e e'
    rw [e, e']; field_simp; ring

end JJ

theorem unitProof_S4 : UNIT_S4 := by
  intro B W _ _ M _ _ cs χ m j r P ω q ω' q' t p H u hu R hR hS R' hR' hS'
  have hreg : ∀ᶠ x in 𝓝 (cv (ω j) : B → ℂ), x ∈ Rgl cs → ∀ c, p c x ∈ Rgl (pcs cs (P c)) := by
    filter_upwards [H.nb] with x h1 hx c
    obtain ⟨N, N', Nb⟩ := h1 hx
    exact Nb.r' c (Nb.maps x Nb.mem c)
  filter_upwards [hreg, H.q1 hu hR hS hR' hS', H.q3] with x h1 h2 h3 e he
  have hx : x ∈ Rgl cs := by rw [← he]; exact rr_ne (cs := cs) ((LINEZ.regC_iff cs e.1).2 e.2)
  choose e' he' using fun c => reg_ex (h1 hx c)
  refine ⟨e', he', fun f hf => h2 hx e he e' he' f hf, fun c f hf => q2_of hR' (h2 hx) he he' c hf, fun f hf => h3 hx f hf, fun f hf => ?_⟩
  have hfs : IsSolm cs χ m f x := by have := RFJOINM.mem_sol cs hR hf; rwa [he] at this
  rw [h3 hx f hfs]
  constructor
  · rintro ⟨g, g1, g2⟩
    refine ⟨g, (h2 hx e he e' he' g g1).1 (RFJOINM.mem_congr cs hR ?_ hf), g2⟩
    rw [he]; exact g2
  · rintro ⟨g, g1, g2⟩
    exact ⟨g, fun c => by have := RFJOINM.mem_sol _ (hR' c) (g1 c); rwa [he' c] at this, g2⟩

end VEDGE

namespace VEDGE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (RR)

open FUSSLINK (pcs pchi Comps em)

open ORTHM (IsEdgeBasism)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

/-- **THE DATA EXIST.** For each irreducible `W`, each two-colouring, each `m ≥ 1` and each node `j` there are data `Dat` with the factors `t_c = 1`; and for each choice of the components, of the weights and of the edge bases there are local forms `P_c`. So the statements below are not empty. -/
def UNIT_DAT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (j : B), IsIrreducible M → 1 ≤ m →
    (∃ (r : ℕ) (P : Fin r → Set B) (ω : B → B →₀ ℝ) (q : B → (B → ℂ) → ℂ) (ω' : ∀ c, P c → P c →₀ ℝ) (q' : ∀ c, P c → (P c → ℂ) → ℂ) (p : ∀ c, (B → ℂ) → P c → ℂ), Dat cs χ m j P ω q ω' q' (fun _ => 1) p) ∧
    ∀ (r : ℕ) (P : Fin r → Set B) ω q ω' q', Comps M {j} P → F8.IsFundamentalWeights M ω → IsEdgeBasism cs χ m ω q → (∀ c, F8.IsFundamentalWeights (F13.restrictMatrix M (P c)) (ω' c)) →
      (∀ c, IsEdgeBasism (pcs cs (P c)) (pchi χ (P c)) m (ω' c) (q' c)) → ∃ p, Dat cs χ m j P ω q ω' q' (fun _ => 1) p

theorem unitProof_DAT : UNIT_DAT := by
  intro B W _ _ M _ _ cs χ m j hM hm
  have key : ∀ (r : ℕ) (P : Fin r → Set B) ω q ω' q', Comps M {j} P → F8.IsFundamentalWeights M ω → IsEdgeBasism cs χ m ω q → (∀ c, F8.IsFundamentalWeights (F13.restrictMatrix M (P c)) (ω' c)) →
      (∀ c, IsEdgeBasism (pcs cs (P c)) (pchi χ (P c)) m (ω' c) (q' c)) → ∃ p, Dat cs χ m j P ω q ω' q' (fun _ => 1) p := by
    intro r P ω q ω' q' hP hω hq hω' hq'
    have hz : ∀ b ∈ RR cs, pr M b (cv (ω j)) = 0 ↔ ∀ i ∈ ({j} : Finset B), b i = 0 := fun b _ => by
      have h1 : F16.CoxeterMatrix.geometricForm M b (ω j) = b j := by
        rw [CLHREAL.gf_sum, Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h]
        · have : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω j) = if j = j then 1 else 0 := hω j j
          rw [this, ite_eq_left rfl, mul_one]
        · have : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (ω j) = if i = j then 1 else 0 := hω j i
          rw [this, ite_eq_right hi, mul_zero]
      rw [CLHREAL.pr_cv, h1, Complex.ofReal_eq_zero]; simp
    obtain ⟨p, hp⟩ := CXV.form_ex cs m hM χ hm hP hz
    exact ⟨p, hM, hm, hP, hω, hq, hω', hq', fun c => of_form hm (hp c)⟩
  refine ⟨?_, key⟩
  obtain ⟨r, P, hP⟩ := FUSSLINK.comps_exist M {j}
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
  obtain ⟨q, hq⟩ := (ORTHM.unitProof_ORTHM B W M cs hM χ m hm ω hω).1
  choose ω' hω' using fun c => F8.exists_isFundamentalWeights (pcs cs (P c))
  choose q' hq' using fun c => (ORTHM.unitProof_ORTHM _ _ _ (pcs cs (P c)) (hP.irr c) (pchi χ (P c)) m hm (ω' c) (hω' c)).1
  obtain ⟨p, H⟩ := key r P ω q ω' q' hP hω hq hω' hq'
  exact ⟨r, P, ω, q, ω', q', p, H⟩

end VEDGE
