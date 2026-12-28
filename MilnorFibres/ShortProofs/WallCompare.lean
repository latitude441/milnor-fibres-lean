/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.WallLocal

/-!
# Lemma 3.2, step: the wall functions near a point of a face

HAND PROOF. Let `N` be a set of nodes, `z = ∑_{k ∈ N} ω_k`, `K` a component of the diagram without `N`, `l ∈ K`. Claim (`loc`): there is `A > 0` with `p_l = A · p'_l ∘ π_K` near each real point of `C` close to `z`, where `p'_l` is the wall function of `W_K`.
The part of the tube in a small ball at `z` is a sector (`tube_sector`). The function `p_l` vanishes on `H_l`, so on the flat of `z`. By Lemma A.1 `p_l = ∑_d f'_d ∘ π_d` near a point of the sector, with flat functions `f'_d` of the components. Each `f'_d` is a combination `∑_i A_{d,i} p'_i`.
Take `v = ω_i`, `i ∈ d`, and real points `z + rω_i`, `r → 0+`. By the differential and the homogeneity, `r^{-κ_d} p'_k(π_d(z + r ω_i)) → p'_k(pr_d ω_i)`, and `pr_d ω_i` is the weight `ω'_i`; so this limit is `1` for `k = i` and `0` for the others.
For `i ≠ l` the point `z + rω_i` is on `H_l`, so `p_l = 0` there, and `A_{d,i} = 0`. For `i = l` the value `p_l` is real and positive; so `A = A_{K,l}` is real and positive. By analytic continuation along real segments the formula holds at each real point of `C` near `z`. QED

FIDELITY STATEMENT. A support file of Lemma 3.2. `EBm` is the family of the wall functions: flat on `C + iV`, continuous on the closure, `p_j(ω_i) = δ_ij`, real on the closed chamber, `0` on `H_j`, positive off `H_j`. Its existence is the general result of the library on the edge basis; its proof is the one of the print:
at a positive maximum of `p` on the part of a sphere in an open face the gradient is `κ p(x) x/|x|²`, the second derivative of `p` along each great circle through `x` is `κ(κ - 2) p(x) > 0`, a contradiction; and a zero in an open face gives gradient `0`, so `p = 0` on the face.
`St` collects the data at `z`; `st_ex` says that they exist. No published theorem is a hypothesis.
-/
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
namespace MilnorFibres.WallCompare
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSLINK (em pcs pchi Comps)
open SOLM (IsSolm)
open CLSOL (RR mem_RR)
open CLHREAL (wC PR mem_PR Dj lc)
open HREALM (EBm IsTurnm)
open OBEDGE (tube re2c cCh oCh prR pr_re2c)
open Z3Flat
open Z3Sec (YC Zr Nr)
open LINKM (Pts)
open MilnorFibres.WallLocal
attribute [local instance] FUSSLINK.setFin
local notation "gf" => F16.CoxeterMatrix.geometricForm

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- the point `z + r v` for the point `z = ∑_{k ∈ N} ω_k` -/
def X (ω : B → B →₀ ℝ) (N : Finset B) (v : B →₀ ℝ) (r : ℝ) : B → ℝ := fun i => (∑ k ∈ N, ω k) i + r * v i

theorem prR_X {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) (N : Finset B) (v : B →₀ ℝ) (r : ℝ) (k : B) : prR M (simpleRoot k) (X ω N v r) = (if k ∈ N then 1 else 0) + r * gf M (simpleRoot k) v := by
  have h1 : X ω N v r = (((∑ k ∈ N, ω k) + r • v : B →₀ ℝ) : B → ℝ) := by funext i; simp [X]
  rw [h1, OBEDGE.prR_coe, map_add, map_smul, map_sum, smul_eq_mul]
  congr 1
  rw [Finset.sum_congr rfl fun i _ => CLBOUND.wt_val hω k i, Finset.sum_ite_eq]

theorem re_X (ω : B → B →₀ ℝ) (N : Finset B) (v : B →₀ ℝ) (r : ℝ) : re2c (X ω N v r) = cv (∑ k ∈ N, ω k) + (r : ℂ) • cv v := by
  funext i; simp [X, re2c, cv]

theorem X_lim (ω : B → B →₀ ℝ) (N : Finset B) (v : B →₀ ℝ) : Tendsto (fun r : ℝ => re2c (X ω N v r)) (𝓝[>] 0) (𝓝 (cv (∑ k ∈ N, ω k))) := by
  have h : Continuous fun r : ℝ => cv (∑ k ∈ N, ω k) + (r : ℂ) • cv v := by fun_prop
  have h2 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at h2
  exact h2.congr fun r => (re_X ω N v r).symm

theorem X_oCh {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) (N : Finset B) {v : B →₀ ℝ} (hv : ∀ k, gf M (simpleRoot k) v = 1) {r : ℝ} (hr : 0 < r) : X ω N v r ∈ oCh M := fun k => by
  rw [prR_X hω, hv, mul_one]; split_ifs <;> linarith

/-- the mirrors through `z` -/
theorem z_mir {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) (N : Finset B) : ∀ b ∈ RR cs, pr M b (cv (∑ k ∈ N, ω k)) = 0 ↔ ∀ i ∈ N, b i = 0 := fun b hb => by
  have h1 : ∀ k, pr M (simpleRoot k) (cv (∑ k ∈ N, ω k)) = ((if k ∈ N then 1 else 0 : ℝ) : ℂ) := fun k => by
    rw [CLHREAL.pr_cv, map_sum, Finset.sum_congr rfl fun i _ => CLBOUND.wt_val hω k i, Finset.sum_ite_eq]
  rw [Z3Sec.root_sum ((mem_RR cs).1 hb) fun j => by rw [h1]; split_ifs <;> simp]
  refine forall_congr' fun i => ?_
  rw [h1]
  split_ifs with h <;> simp [h]

/-- the part of the tube near `z` is a sector -/
theorem tube_sector (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) (N : Finset B) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, IsSector cs (cv (∑ k ∈ N, ω k)) {x | x ∈ Metric.ball (cv (∑ k ∈ N, ω k)) ρ ∧ x ∈ tube M} := by
  obtain ⟨v, hv⟩ := CLHREAL.rho_ex cs
  set z : B → ℂ := cv (∑ k ∈ N, ω k) with hzd
  have h1 : ∀ᶠ x in 𝓝 z, ∀ b ∈ RR cs, pr M b z ≠ 0 → pr M b x ≠ 0 := (RR cs).eventually_all.2 fun b _ => by
    by_cases h : pr M b z = 0
    · exact Eventually.of_forall fun x h' => absurd h h'
    · exact ((pr M b).continuous.continuousAt.eventually_ne h).mono fun x hx _ => hx
  have h2 : ∀ᶠ x in 𝓝 z, ∀ k ∈ N, 0 < (pr M (simpleRoot k) x).re := N.eventually_all.2 fun k hk => by
    refine (Complex.continuous_re.comp (pr M (simpleRoot k)).continuous).continuousAt.eventually_const_lt ?_
    show 0 < (pr M (simpleRoot k) z).re
    rw [hzd, CLHREAL.pr_cv, map_sum, Finset.sum_congr rfl fun i _ => CLBOUND.wt_val hω k i, Finset.sum_ite_eq, ite_eq_left hk]; simp
  obtain ⟨ρ₀, hρ₀, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ hρ
  obtain ⟨r, hr, hr0⟩ := (((X_lim ω N v).eventually (Metric.ball_mem_nhds z hρ.1)).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  have hx₀ : re2c (X ω N v r) ∈ tube M := OBEDGE.re2c_tube.2 (X_oCh hω N hv hr0)
  have hsub : ∀ x ∈ Metric.ball z ρ, x ∈ Metric.ball z ρ₀ := fun x hx => Metric.ball_subset_ball hρ.2.le hx
  have hpos : ∀ b ∈ roots cs, ∀ x ∈ tube M, ∀ y ∈ tube M, 0 < (1 * pr M b x).re * (1 * pr M b y).re := fun b hb x hx y hy => by
    rw [one_mul, one_mul]
    rcases (F73.Bridge.root_nonneg_or_nonpos cs hb).1 with h | h
    · have hb' := (mem_PR cs).2 ⟨hb, h⟩
      exact mul_pos (CLHREAL.re_pos cs hb' hx) (CLHREAL.re_pos cs hb' hy)
    · have hb' : -b ∈ PR cs := (mem_PR cs).2 ⟨(mem_RR cs).1 (CLSOL.neg_RR cs ((mem_RR cs).2 hb)), fun i => by have := h i; simpa using this⟩
      have h4 := CLHREAL.re_pos cs hb' hx
      have h5 := CLHREAL.re_pos cs hb' hy
      rw [CLSOL.pr_neg, Complex.neg_re] at h4 h5
      nlinarith
  have h0 : re2c (X ω N v r) ∈ {x | x ∈ Metric.ball z ρ ∧ ∀ b ∈ roots cs, pr M b z = 0 → (1 * pr M b x).re ≠ 0} := ⟨hr, fun b hb _ h => by
    have := hpos b hb _ hx₀ _ hx₀
    rw [h, mul_zero] at this; exact lt_irrefl _ this⟩
  refine ⟨1, ρ, re2c (X ω N v r), norm_one, hρ.1, fun x hx b hb h => (h3 x (hsub x hx)).1 b ((mem_RR cs).2 hb) h, h0, ?_⟩
  rw [comp_eq cs h0]
  ext x
  refine and_congr_right fun hx => ⟨fun h b hb _ => hpos b hb _ hx₀ _ h, fun h k => ?_⟩
  by_cases hk : k ∈ N
  · exact (h3 x (hsub x hx)).2 k hk
  · have h6 : pr M (simpleRoot k) z = 0 := by
      rw [hzd, CLHREAL.pr_cv, map_sum, Finset.sum_congr rfl fun i _ => CLBOUND.wt_val hω k i, Finset.sum_ite_eq, ite_eq_right hk]; simp
    have h7 := h (simpleRoot k) (F16.Glue.simpleRoot_mem_roots cs k) h6
    rw [one_mul, one_mul] at h7
    exact (pos_iff_pos_of_mul_pos h7).1 (hx₀ k)

/-- a combination of the edge basis is continuous on the closed tube -/
theorem lc_cont {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q) (A : B → ℂ) : ContinuousOn (lc p A) (closure (tube M)) :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (E.bv i).2

/-- the wall function vanishes on its wall, on the closed tube -/
theorem p_wall (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q) (j : B) {z : B → ℂ} (hz : z ∈ closure (tube M)) (h : pr M (simpleRoot j) z = 0) : p j z = 0 :=
  BOUNDM.wall_zero cs χ m hM hω (E.bv j) (fun x hx h0 => by rw [E.re j x hx, E.wall j x hx h0, Complex.ofReal_zero]) z hz h

theorem ext_simple {x y : B → ℂ} (cs : CoxeterSystem M W) (h : ∀ i, pr M (simpleRoot i) x = pr M (simpleRoot i) y) : x = y := by
  rw [← sub_eq_zero]
  exact CXV.nondeg cs fun i => by rw [map_sub, h, sub_self]

/-- **near `z` the wall function `p_l` is a positive multiple of the wall function of the component of `l`** -/
theorem loc (hM : IsIrreducible M) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q)
    {N : Finset B} {n : ℕ} {P : Fin n → Set B} (hP : Comps M N P) {π : ∀ c, (B → ℂ) → P c → ℂ} (D : ∀ c, Red cs χ m (P c) (cv (∑ k ∈ N, ω k)) (π c))
    {R : ℝ} (hR : 0 < R) (honto : ∀ S, IsSector cs (cv (∑ k ∈ N, ω k)) S → ∀ x ∈ S, x ∈ Metric.ball (cv (∑ k ∈ N, ω k)) R → ∀ F, (∀ x ∈ S, IsSolm cs χ m F x) → Zr cs (cv (∑ k ∈ N, ω k)) S F →
        ∃ f' : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f' c) (π c x)) ∧ F =ᶠ[𝓝 x] fun y => ∑ c, f' c (π c y))
    {ω' : ∀ c, P c → P c →₀ ℝ} (hω' : ∀ c, F8.IsFundamentalWeights (F13.restrictMatrix M (P c)) (ω' c)) {p' : ∀ c, P c → (P c → ℂ) → ℂ} {q' : ∀ c, P c → (P c → ℝ) → ℝ} (E' : ∀ c, EBm (pcs cs (P c)) (pchi χ (P c)) m (ω' c) (p' c) (q' c))
    (c : Fin n) (l : P c) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x in 𝓝 (cv (∑ k ∈ N, ω k) : B → ℂ), ∀ x' : B → ℝ, x = re2c x' → x' ∈ oCh M → p l.1 =ᶠ[𝓝 x] fun y => (A : ℂ) * p' c l (π c y) := by
  classical
  obtain ⟨v, hv⟩ := CLHREAL.rho_ex cs
  set z : B → ℂ := cv (∑ k ∈ N, ω k) with hzd
  have hlN : ∀ d (i : P d), i.1 ∉ N := fun d i => (hP.cover i.1).2 ⟨d, i.2⟩
  have hreg : ∀ x ∈ tube M, ∀ b ∈ roots cs, pr M b x ≠ 0 := nm_iff.1 (OBEDGE.noMirror_tube cs)
  have hzl : ∀ i, i ∉ N → pr M (simpleRoot i) z = 0 := fun i hi => by
    rw [hzd, CLHREAL.pr_cv, map_sum, Finset.sum_congr rfl fun k _ => CLBOUND.wt_val hω i k, Finset.sum_ite_eq, ite_eq_right hi]; simp
  -- a good ball
  have hall := (eventually_all.2 fun d => (D d).cont).and ((eventually_all.2 fun d => (D d).real (hP.irr d)).and ((eventually_all.2 fun d => (D d).pull)))
  obtain ⟨ρ₀, hρ₀, hb⟩ := Metric.eventually_nhds_iff_ball.1 hall
  obtain ⟨ρ, hsec, hρ⟩ := ((tube_sector (cs := cs) hM hω N).and (Ioo_mem_nhdsGT (lt_min hρ₀ hR))).exists
  have hρ' : ∀ x ∈ Metric.ball z ρ, x ∈ Metric.ball z ρ₀ ∧ x ∈ Metric.ball z R := fun x hx => ⟨Metric.ball_subset_ball (hρ.2.le.trans (min_le_left _ _)) hx, Metric.ball_subset_ball (hρ.2.le.trans (min_le_right _ _)) hx⟩
  let G : Set (B → ℂ) := {x | x ∈ Metric.ball z ρ ∧ x ∈ tube M ∧ ∀ d, π d x ∈ tube (F13.restrictMatrix M (P d))}
  have hGo : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx.1, OBEDGE.isOpen_tube.mem_nhds hx.2.1, eventually_all.2 fun d => ((hb x (hρ' x hx.1).1).1 d).eventually (OBEDGE.isOpen_tube.mem_nhds (hx.2.2 d))] with y a1 a2 a3 using ⟨a1, a2, a3⟩
  have hGr : ∀ x' : B → ℝ, x' ∈ oCh M → re2c x' ∈ Metric.ball z ρ → re2c x' ∈ G := fun x' h1 h2 => ⟨h2, OBEDGE.re2c_tube.2 h1, fun d => ((hb _ (hρ' _ h2).1).2.1 d x' rfl).1 h1⟩
  -- the start point
  obtain ⟨r₁, hr₁b, hr₁⟩ := (((X_lim ω N v).eventually (Metric.ball_mem_nhds z hρ.1)).and self_mem_nhdsWithin).exists
  have hr₁ : 0 < r₁ := hr₁
  have hx₁ := X_oCh hω N hv hr₁
  set x₁ := re2c (X ω N v r₁) with hx₁d
  have hx₁G : x₁ ∈ G := hGr _ hx₁ hr₁b
  -- the local form at the start point
  have hZr : Zr cs z {x | x ∈ Metric.ball z ρ ∧ x ∈ tube M} (p l.1) := by
    filter_upwards [(Nr.of_sector hsec).near] with y hy hyY
    have h1 : y ∈ closure (tube M) := closure_mono (show {x | x ∈ Metric.ball z ρ ∧ x ∈ tube M} ⊆ tube M from fun x hx => hx.2) (hy hyY)
    have h2 := p_wall hM hω E l.1 h1 (hyY _ (F16.Glue.simpleRoot_mem_roots cs l.1) (hzl _ (hlN c l)))
    have h3 := (((E.bv l.1).2 y h1).mono (fun x (hx : x ∈ {x | x ∈ Metric.ball z ρ ∧ x ∈ tube M}) => subset_closure hx.2)).tendsto
    rwa [h2] at h3
  obtain ⟨f', hf', hfe⟩ := honto _ hsec x₁ ⟨hx₁G.1, hx₁G.2.1⟩ (hρ' _ hx₁G.1).2 (p l.1) (fun x hx => (E.bv l.1).1 x hx.2) hZr
  have hF : ∀ d, ∃ A : P d → ℂ, lc (p' d) A =ᶠ[𝓝 (π d x₁)] f' d := fun d => by
    obtain ⟨F, ⟨h1, h2⟩, -⟩ := SOLM.germ_ex (pcs cs (P d)) (pchi χ (P d)) m (hP.irr d) OBEDGE.isOpen_tube OBEDGE.convex_tube (OBEDGE.noMirror_tube (pcs cs (P d))) (hx₁G.2.2 d) (hf' d)
    obtain ⟨A, hA⟩ := HREALM.lc_ex (pcs cs (P d)) hm (hP.irr d) (hω' d) (E' d) h1.1
    refine ⟨A, ?_⟩
    filter_upwards [h2, OBEDGE.isOpen_tube.mem_nhds (hx₁G.2.2 d)] with y a1 a2
    rw [← a1, hA y a2]
  choose A hA using hF
  let g : (B → ℂ) → ℂ := fun y => ∑ d, lc (p' d) (A d) (π d y)
  have hgS : ∀ x ∈ G, ∀ d, IsSolm cs χ m (fun y => lc (p' d) (A d) (π d y)) x := fun x hx d =>
    (hb x (hρ' x hx.1).1).2.2 d (hreg x hx.2.1) _ (HREALM.lc_sol (pcs cs (P d)) (E' d) (A d) _ (hx.2.2 d))
  have hga : ∀ x ∈ G, AnalyticAt ℂ g x := fun x hx => Finset.analyticAt_fun_sum _ fun d _ => (hgS x hx d).1
  have hpa : ∀ x ∈ G, AnalyticAt ℂ (p l.1) x := fun x hx => ((E.bv l.1).1 x hx.2.1).1
  have h1 : p l.1 =ᶠ[𝓝 x₁] g := by
    filter_upwards [hfe, eventually_all.2 fun d => ((hb x₁ (hρ' _ hx₁G.1).1).1 d).eventually (hA d)] with y a1 a2
    rw [a1]; exact Finset.sum_congr rfl fun d _ => (a2 d).symm
  have hR1 : ∀ x' : B → ℝ, x' ∈ oCh M → re2c x' ∈ Metric.ball z ρ → p l.1 =ᶠ[𝓝 (re2c x')] g := fun x' h2 h3 => by
    refine seg_eq hGo hpa hga (fun y hy => ?_) h1
    rw [segment_eq_image'] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    have e : x₁ + t • (re2c x' - x₁) = re2c (fun i => (1 - t) * X ω N v r₁ i + t * x' i) := by
      funext i; simp only [hx₁d, re2c, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Complex.real_smul]; push_cast; ring
    show x₁ + t • (re2c x' - x₁) ∈ G
    have hcv : x₁ + t • (re2c x' - x₁) ∈ Metric.ball z ρ := (convex_ball z ρ).add_smul_sub_mem hx₁G.1 h3 ht
    rw [e] at hcv ⊢
    refine hGr _ (fun k => ?_) hcv
    have h4 : prR M (simpleRoot k) (fun i => (1 - t) * X ω N v r₁ i + t * x' i) = (1 - t) * prR M (simpleRoot k) (X ω N v r₁) + t * prR M (simpleRoot k) x' := by
      rw [OBEDGE.prR_apply, OBEDGE.prR_apply, OBEDGE.prR_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h4]
    have a := hx₁ k; have b := h2 k
    rcases ht.1.eq_or_lt with h5 | h5
    · rw [← h5]; simpa using a
    · nlinarith [mul_pos h5 b, mul_nonneg (sub_nonneg.2 ht.2) a.le]
  -- the other coefficients vanish
  have hA0 : ∀ d (i : P d), i.1 ≠ l.1 → A d i = 0 := fun d i hil => by
    have hprl : CXV.prL cs (P d) (cv (ω i.1)) = cv (ω' d i) := ext_simple (pcs cs (P d)) fun k => by
      rw [prL_simple, CLHREAL.pr_cv, CLHREAL.pr_cv, CLBOUND.wt_val hω, CLBOUND.wt_val (hω' d)]
      by_cases h : k = i
      · rw [h, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (Subtype.ext h')]
    have hXc : ∀ r, 0 < r → X ω N (ω i.1) r ∈ cCh M := fun r hr k => by
      rw [prR_X hω, CLBOUND.wt_val hω]; split_ifs <;> simp <;> linarith
    have t1 := into_lim (D d).der (D d).zero (cv (ω i.1))
    rw [hprl] at t1
    have t2 : ∀ᶠ r : ℝ in 𝓝[>] 0, re2c (X ω N (ω i.1) r) ∈ Metric.ball z ρ := (X_lim ω N (ω i.1)).eventually (Metric.ball_mem_nhds z hρ.1)
    have hωc : cv (ω' d i) ∈ closure (tube (F13.restrictMatrix M (P d))) := by
      rw [CLBOUND.cv_re2c]; exact CLBOUND.re2c_cl (pcs cs (P d)) (pchi χ (P d)) (hP.irr d) (CLBOUND.wt_cl (hω' d) i)
    have hsc : ∀ r : ℝ, 0 < r → ∀ y ∈ closure (tube (F13.restrictMatrix M (P d))), ((r : ℂ))⁻¹ • y ∈ closure (tube (F13.restrictMatrix M (P d))) := fun r hr y hy => by
      rw [CLBOUND.closure_tube (pcs cs (P d)) (pchi χ (P d)) (hP.irr d)] at hy ⊢
      intro k
      rw [map_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]; exact mul_nonneg (inv_nonneg.2 hr.le) (hy k)
    have t3 : ∀ᶠ r : ℝ in 𝓝[>] 0, π d (re2c (X ω N (ω i.1) r)) ∈ closure (tube (F13.restrictMatrix M (P d))) := by
      filter_upwards [t2, self_mem_nhdsWithin] with r a1 a2 using ((hb _ (hρ' _ a1).1).2.1 d _ rfl).2.1 (hXc r a2)
    have t4 : Tendsto (fun r : ℝ => p' d i (((r : ℂ))⁻¹ • π d (z + (r : ℂ) • cv (ω i.1)))) (𝓝[>] 0) (𝓝 1) := by
      have h2 : p' d i (cv (ω' d i)) = 1 := by rw [HREALM.EBm.edge (pcs cs (P d)) (E' d) (hω' d), ite_eq_left rfl]
      rw [← h2]
      refine (((E' d).bv i).2 _ hωc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t1, ?_⟩)
      filter_upwards [t3, self_mem_nhdsWithin] with r a1 a2
      rw [re_X] at a1; exact hsc r a2 _ a1
    obtain ⟨r, ⟨a1, a2⟩, a3, a4⟩ := ((t2.and t3).and ((t4.eventually_ne one_ne_zero).and self_mem_nhdsWithin)).exists
    have a4 : 0 < r := a4
    set xs := re2c (X ω N (ω i.1) r) with hxs
    have hne : p' d i (π d xs) ≠ 0 := by
      have e : π d xs = (r : ℂ) • (((r : ℂ))⁻¹ • π d (z + (r : ℂ) • cv (ω i.1))) := by rw [smul_inv_smul₀ (by exact_mod_cast a4.ne'), hxs, re_X]
      rw [e, hom_cl ((E' d).bv i) (hP.irr d) a4 (by have := hsc r a4 _ a2; rwa [hxs, re_X] at this)]
      exact mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') a3
    -- the limit from the chamber
    have hclall : ∀ e, π e xs ∈ closure (tube (F13.restrictMatrix M (P e))) := fun e => ((hb _ (hρ' _ a1).1).2.1 e _ rfl).2.1 (hXc r a4)
    have happ : ∀ s : ℝ, 0 < s → X ω N (ω i.1 + s • v) r ∈ oCh M := fun s hs k => by
      rw [prR_X hω, map_add, map_smul, hv, CLBOUND.wt_val hω, smul_eq_mul, mul_one]
      have := mul_pos a4 hs
      split_ifs <;> nlinarith
    have u1 : Tendsto (fun s : ℝ => re2c (X ω N (ω i.1 + s • v) r)) (𝓝[>] 0) (𝓝 xs) := by
      have h0 : ∀ s : ℝ, re2c (X ω N (ω i.1 + s • v) r) = z + (r : ℂ) • (cv (ω i.1) + (s : ℂ) • cv v) := fun s => by
        rw [re_X]
        show z + _ = z + _
        congr 2
        funext k; simp [cv]
      have h : Continuous fun s : ℝ => re2c (X ω N (ω i.1 + s • v) r) := by
        simp only [h0]; fun_prop
      have h2 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h2
    have u2 : ∀ᶠ s : ℝ in 𝓝[>] 0, p l.1 (re2c (X ω N (ω i.1 + s • v) r)) = g (re2c (X ω N (ω i.1 + s • v) r)) := by
      filter_upwards [u1.eventually (Metric.isOpen_ball.mem_nhds a1), self_mem_nhdsWithin] with s b1 b2 using (hR1 _ (happ s b2) b1).self_of_nhds
    have u3 : Tendsto (fun s : ℝ => p l.1 (re2c (X ω N (ω i.1 + s • v) r))) (𝓝[>] 0) (𝓝 (p l.1 xs)) :=
      ((E.bv l.1).2 xs (CLBOUND.re2c_cl cs χ hM (hXc r a4))).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨u1, by filter_upwards [self_mem_nhdsWithin] with s b2 using subset_closure (OBEDGE.re2c_tube.2 (happ s b2))⟩)
    have u4 : Tendsto (fun s : ℝ => g (re2c (X ω N (ω i.1 + s • v) r))) (𝓝[>] 0) (𝓝 (g xs)) := by
      refine tendsto_finsetSum _ fun e _ => ?_
      refine (lc_cont (E' e) (A e) _ (hclall e)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((hb _ (hρ' _ a1).1).1 e).tendsto.comp u1, ?_⟩)
      filter_upwards [u1.eventually (Metric.isOpen_ball.mem_nhds a1), self_mem_nhdsWithin] with s b1 b2 using subset_closure ((hGr _ (happ s b2) b1).2.2 e)
    have u5 : p l.1 xs = g xs := tendsto_nhds_unique (u3.congr' u2) u4
    have u6 : ∀ k, k ∉ N → k ≠ i.1 → pr M (simpleRoot k) xs = 0 := fun k hk hki => by
      rw [hxs, pr_re2c, prR_X hω, CLBOUND.wt_val hω, ite_eq_right hk, ite_eq_right hki]; simp
    have u7 : p l.1 xs = 0 := p_wall hM hω E l.1 (CLBOUND.re2c_cl cs χ hM (hXc r a4)) (u6 _ (hlN c l) (Ne.symm hil))
    have u8 : ∀ e (k : P e), k.1 ≠ i.1 → p' e k (π e xs) = 0 := fun e k hk =>
      p_wall (hP.irr e) (hω' e) (E' e) k (hclall e) (((hb _ (hρ' _ a1).1).2.1 e _ rfl).2.2 k (u6 _ (hlN e k) hk))
    have u9 : g xs = A d i * p' d i (π d xs) := by
      show ∑ e, ∑ k, A e k * p' e k (π e xs) = _
      rw [Finset.sum_eq_single d, Finset.sum_eq_single i]
      · intro k _ hk; rw [u8 d k fun h => hk (Subtype.ext h), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
      · intro e _ he
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [u8 e k fun h => Set.disjoint_left.1 (hP.disj e d he) k.2 (h ▸ i.2), mul_zero]
      · intro h; exact absurd (Finset.mem_univ d) h
    rw [← u5, u7] at u9
    exact (mul_eq_zero.1 u9.symm).resolve_right hne
  have hg : ∀ y, g y = A c l * p' c l (π c y) := fun y => by
    show ∑ e, ∑ k, A e k * p' e k (π e y) = _
    rw [Finset.sum_eq_single c, Finset.sum_eq_single l]
    · intro k _ hk; rw [hA0 c k fun h => hk (Subtype.ext h), zero_mul]
    · intro h; exact absurd (Finset.mem_univ l) h
    · intro e _ he
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hA0 e k fun h => Set.disjoint_left.1 (hP.disj e c he) k.2 (h ▸ l.2), zero_mul]
    · intro h; exact absurd (Finset.mem_univ c) h
  -- the coefficient of `p'_l` is positive
  obtain ⟨v', hv'⟩ := CLHREAL.rho_ex (pcs cs (P c))
  have hpv : CXV.prL cs (P c) (cv v) = cv v' := ext_simple (pcs cs (P c)) fun k => by
    rw [prL_simple, CLHREAL.pr_cv, CLHREAL.pr_cv, hv, hv']
  have hv'o : (v' : P c → ℝ) ∈ oCh (F13.restrictMatrix M (P c)) := fun k => by rw [OBEDGE.prR_coe, hv']; exact one_pos
  have w1 := into_lim (D c).der (D c).zero (cv v)
  rw [hpv] at w1
  have hv't : cv v' ∈ tube (F13.restrictMatrix M (P c)) := OBEDGE.re2c_tube.2 hv'o
  have w2 : Tendsto (fun r : ℝ => A c l * p' c l (((r : ℂ))⁻¹ • π c (z + (r : ℂ) • cv v))) (𝓝[>] 0) (𝓝 (A c l * p' c l (cv v'))) :=
    ((((E' c).bv l).1 _ hv't).1.continuousAt.tendsto.comp w1).const_mul _
  have w3 : ∀ᶠ r : ℝ in 𝓝[>] 0, A c l * p' c l (((r : ℂ))⁻¹ • π c (z + (r : ℂ) • cv v)) ∈ {x : ℂ | x.im = 0 ∧ 0 ≤ x.re} := by
    filter_upwards [(X_lim ω N v).eventually (Metric.ball_mem_nhds z hρ.1), self_mem_nhdsWithin] with r a1 a2
    have a2 : 0 < r := a2
    have a3 := X_oCh hω N hv a2
    have a4 := hR1 _ a3 a1
    have a5 := a4.self_of_nhds
    rw [hg, E.re l.1 _ fun k => (a3 k).le] at a5
    have a6 : 0 < q l.1 (X ω N v r) := E.pos l.1 _ (fun k => (a3 k).le) (a3 l.1).ne'
    have a7 := (hGr _ a3 a1).2.2 c
    rw [re_X] at a5 a7
    have e : π c (z + (r : ℂ) • cv v) = (r : ℂ) • (((r : ℂ))⁻¹ • π c (z + (r : ℂ) • cv v)) := by rw [smul_inv_smul₀ (by exact_mod_cast a2.ne')]
    have a8 : ((r : ℂ))⁻¹ • π c (z + (r : ℂ) • cv v) ∈ closure (tube (F13.restrictMatrix M (P c))) := subset_closure fun k => by
      rw [map_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]; exact mul_pos (inv_pos.2 a2) (a7 k)
    rw [e, hom_cl ((E' c).bv l) (hP.irr c) a2 a8] at a5
    set T := Real.exp (((m : ℝ) * (pchi χ (P c)).order + 2) / 2 * Real.log r) with hT
    have hT0 : 0 < T := Real.exp_pos _
    have a9 : A c l * p' c l (((r : ℂ))⁻¹ • π c (z + (r : ℂ) • cv v)) = ((q l.1 (X ω N v r) / T : ℝ) : ℂ) := by
      push_cast
      rw [eq_div_iff (by exact_mod_cast hT0.ne'), a5]; ring
    rw [a9]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  have hcl : IsClosed {x : ℂ | x.im = 0 ∧ 0 ≤ x.re} := (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)
  have w4 := hcl.mem_of_tendsto w2 w3
  have w5 : p' c l (cv v') = ((q' c l v' : ℝ) : ℂ) := (E' c).re l _ fun k => (hv'o k).le
  have w6 : 0 < q' c l v' := (E' c).pos l _ (fun k => (hv'o k).le) (hv'o l).ne'
  rw [w5] at w4
  have w7 : A c l = (((A c l).re : ℝ) : ℂ) := Complex.ext rfl (by
    have := w4.1
    rw [Complex.im_mul_ofReal] at this
    simpa using (mul_eq_zero.1 this).resolve_right w6.ne')
  have w8 : 0 ≤ (A c l).re := by
    have := w4.2
    rw [Complex.re_mul_ofReal] at this
    exact nonneg_of_mul_nonneg_left this w6
  have w9 : (A c l).re ≠ 0 := fun h => by
    have a5 := (hR1 _ hx₁ hr₁b).self_of_nhds
    rw [hg, w7, h, Complex.ofReal_zero, zero_mul, E.re l.1 _ fun k => (hx₁ k).le] at a5
    exact (E.pos l.1 _ (fun k => (hx₁ k).le) (hx₁ l.1).ne').ne' (by exact_mod_cast a5)
  refine ⟨(A c l).re, lt_of_le_of_ne w8 (Ne.symm w9), ?_⟩
  filter_upwards [Metric.ball_mem_nhds z hρ.1] with x hx x' he hx'
  subst he
  refine (hR1 x' hx' hx).trans (Eventually.of_forall fun y => ?_)
  rw [hg, ← w7]

/-- **the setting**: the point `z = ∑_{k ∈ N} ω_k`, the components `P` of its group, the maps `π` of Lemma A.1, the edge bases of `W` and of the components, and the positive factors -/
structure St (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (q : B → (B → ℝ) → ℝ) (N : Finset B) {n : ℕ} (P : Fin n → Set B) (π : ∀ c, (B → ℂ) → P c → ℂ)
    (ω' : ∀ c, P c → P c →₀ ℝ) (p' : ∀ c, P c → (P c → ℂ) → ℂ) (q' : ∀ c, P c → (P c → ℝ) → ℝ) : Prop where
  hM : IsIrreducible M
  hm : 1 ≤ m
  hω : F8.IsFundamentalWeights M ω
  E : EBm cs χ m ω p q
  hP : Comps M N P
  D : ∀ c, Red cs χ m (P c) (cv (∑ k ∈ N, ω k)) (π c)
  hω' : ∀ c, F8.IsFundamentalWeights (F13.restrictMatrix M (P c)) (ω' c)
  E' : ∀ c, EBm (pcs cs (P c)) (pchi χ (P c)) m (ω' c) (p' c) (q' c)
  eqv : ∀ (w : W) (u : ∀ c, F13.parabolic cs (P c)), wC cs w (cv (∑ k ∈ N, ω k)) = cv (∑ k ∈ N, ω k) → Pts cs w u → ∀ᶠ x in 𝓝 (cv (∑ k ∈ N, ω k)), ∀ c, π c (wC cs w x) = wC (pcs cs (P c)) (u c) (π c x)
  loc : ∀ c (l : P c), ∃ A : ℝ, 0 < A ∧ ∀ᶠ x in 𝓝 (cv (∑ k ∈ N, ω k) : B → ℂ), ∀ x' : B → ℝ, x = re2c x' → x' ∈ oCh M → p l.1 =ᶠ[𝓝 x] fun y => (A : ℂ) * p' c l (π c y)

theorem st_ex (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q) (N : Finset B) :
    ∃ (n : ℕ) (P : Fin n → Set B) (π : ∀ c, (B → ℂ) → P c → ℂ) (ω' : ∀ c, P c → P c →₀ ℝ) (p' : ∀ c, P c → (P c → ℂ) → ℂ) (q' : ∀ c, P c → (P c → ℝ) → ℝ), St cs χ m ω p q N P π ω' p' q' := by
  obtain ⟨n, P, hP⟩ := FUSSLINK.comps_exist M N
  obtain ⟨π, D, eqv, R, hR, honto⟩ := red_ex hM χ hm hP (z_mir (cs := cs) hω N)
  have h1 : ∀ c, ∃ ω' : P c → P c →₀ ℝ, F8.IsFundamentalWeights (F13.restrictMatrix M (P c)) ω' := fun c => F9.Glue.exists_isFundamentalWeights (pcs cs (P c))
  choose ω' hω' using h1
  have h2 := fun c => EBm.ex (m := m) (pcs cs (P c)) hm (hP.irr c) (pchi χ (P c)) (hω' c)
  choose p' q' E' using h2
  exact ⟨n, P, π, ω', p', q', hM, hm, hω, E, hP, D, hω', E', eqv, fun c l => loc hM hm hω E hP D hR honto hω' E' c l⟩
end MilnorFibres.WallCompare
#print axioms MilnorFibres.WallCompare.loc
#print axioms MilnorFibres.WallCompare.st_ex
