/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ScalOfComm
public import Library.MilnorTools.PPAnBridge

@[expose] public section

/-!
# Half turns of solutions and the invariant real form

HAND PROOF. Let `T` be the tube `C + iV` over the open chamber `C`. (1) The equations are invariant under `W` and under conjugation (`sol_act`). (2) `turn_ex`: a solution on `T` continues through a convex set without mirrors on one side of the wall `j` and back to `T`. The result is unique by the identity theorem (`turn_uniq`).
(3) `turn_num`: the difference of a solution and its half turn is 0 on the wall `j`, so it is a multiple of the `j`-th member of the edge basis. So the half turn at `j` sends `p_k` to `p_k + a_jk p_j`. (4) The half turns through the two sides of the wall are inverse to each other, and conjugation exchanges them (`turn_inv`, `turn_conj`).
(5) The Jacobian determinant of a basis is a constant times the `m`-th power of the product of the root forms, and this product changes its sign under `s_j`. So `1 + a_jj = (-1)^(m+1)` (`turn_det`). From (4) and (5), the conjugate of `a_jk` is `(-1)^m a_jk` (`numbers`).
(6) Real form: multiply `p_i` by numbers `u_i` such that the numbers of the half turns are real for `q_i = u_i p_i`. Then the half turns keep the real span of the `q_i` (`turn_real`). The continuation from `T` to `w T` is a product of half turns along a reduced word (`via_step`, induction on the length), so it keeps the real span.
So the real span on each tube `w T` gives one real form at all regular points. It is locally constant and invariant under `W` (`real_form`).

FIDELITY. This is a support file. It states no printed result of the paper. The formula for the numbers of the half turns (`numbers`) is an input of proofs of the paper, which names it as a general fact.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace HREALM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsFramem IsEdgeBasism)

open CLHREAL (Dj wa)

open OBEDGE (tube)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `g` is the half turn of `f` through `D_j^±`: the function `f` on the tube `C + iV` has the continuation `F` through `D_j^±` to the tube `s_j(C + iV)`, and `g(z) = F(s_j z)`. -/
def IsTurnm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (s : ℝ) (j : B) (f g : (B → ℂ) → ℂ) : Prop :=
  ∃ F : (B → ℂ) → ℂ, (∀ z ∈ Dj cs s j, IsSolm cs χ m F z) ∧ (∀ z ∈ tube M, z ∈ Dj cs s j → F z = f z) ∧ ∀ z ∈ tube M, wa cs (cs.simple j) z ∈ Dj cs s j → g z = F (wa cs (cs.simple j) z)

/-- A real form `R` of the solutions of level `m`: `R e` is a set of functions near the regular point `e`. (i) Near each regular point `e` there is one frame `q` such that `R e'` is the real span of `q`, for all `e'` near `e`;
(ii) `R` is invariant under `W`: if `f ∈ R(w e)` and `f'(z) = f(w z)` near `e`, then `f' ∈ R(e)`. (`CLMAXI.IsRealForm` with the level `m`.) -/
def IsRealFormm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) : Prop :=
  (∀ e, ∃ q, IsFramem cs χ m q e ∧ ∀ᶠ e' : Reg cs in 𝓝 e, ∀ f, f ∈ R e' ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e'.1), f z = ∑ i, (c i : ℂ) * q z i) ∧
  ∀ (w : W) (e : Reg cs) (f f' : (B → ℂ) → ℂ), f ∈ R (w • e) → (∀ᶠ e' : VC cs in 𝓝 e.1, f' (vc cs e') = f (vc cs (w • e'))) → f' ∈ R e

end Def

/-- **THE HALF TURNS AT THE LEVEL `m ≥ 1`, AND THE REAL FORM FOR EVEN `m`.** `W` finite irreducible, each rank; `C` the open chamber, `tube M = C + iV`, `p` the edge basis of level `m`: `p_j(ω_i) = δ_ij`. There are complex numbers `a_jk` with:
(a) the half turn of `p_k` through `D_j^+` is `p_k + a_jk p_j`, and through `D_j^-` it is `p_k + conj(a_jk) p_j`; there is no other half turn;
(b) `1 + a_jj = (-1)^(m+1)`: so `p_j` goes to `p_j` for odd `m` and to `-p_j` for even `m`;
(c) `conj(a_jk) = (-1)^m a_jk`: the numbers are real for even `m` and imaginary for odd `m`;
(d) for even `m` there is a real form `R` of the solutions at all regular points, invariant under `W` and locally constant (`IsRealFormm`), that is the real span of the `p_j` at the points of the tube. -/
def UNIT_HREALM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ ω : B → B →₀ ℝ, F8.IsFundamentalWeights M ω → ∀ p, IsEdgeBasism cs χ m ω p → ∃ a : B → B → ℂ,
      (∀ j k, IsTurnm cs χ m 1 j (p k) (fun z => p k z + a j k * p j z) ∧ IsTurnm cs χ m (-1) j (p k) (fun z => p k z + (starRingEnd ℂ) (a j k) * p j z) ∧
        ∀ g, (IsTurnm cs χ m 1 j (p k) g → ∀ z ∈ tube M, wa cs (cs.simple j) z ∈ Dj cs 1 j → g z = p k z + a j k * p j z) ∧
          (IsTurnm cs χ m (-1) j (p k) g → ∀ z ∈ tube M, wa cs (cs.simple j) z ∈ Dj cs (-1) j → g z = p k z + (starRingEnd ℂ) (a j k) * p j z)) ∧
      (∀ j, 1 + a j j = (-1) ^ (m + 1)) ∧
      (∀ j k, (starRingEnd ℂ) (a j k) = (-1) ^ m * a j k) ∧
      (Even m → ∃ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealFormm cs χ m R ∧
        ∀ e : Reg cs, vc cs e.1 ∈ tube M → ∀ f, f ∈ R e ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * p i z)

end HREALM

open Topology Filter

namespace HREALM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open EDGEM (IsRSolm)

open EDGEM hiding UNIT_EDGEM

open BOUNDM hiding UNIT_BOUNDM hh2

open ORTHM (IsFramem)

open OBEDGE hiding IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

open CLBOUND (closure_tube re2c_cl cv_re2c CJ CJ_CJ CJ_tube pr_conj)

open CLHREAL (Dj wa wa_eq wC wC_cv wC_ptt wC_vc wC_mul wC_one wC_inv wC_inv' wC_sj PR mem_PR sum_PR simple_PR pb pb_or pb_mem sum_act sj_PR gf_sum pr_neg pr_cv cv_neg cv_add cv_smul cv_simple ptt pr_ptt ptt_re ptt_im ptt_surj gf_pos gf_act pr_wC pr_sj pr_sj_self
  Up isOpen_Up convex_Up mem_Dj isOpen_Dj convex_Dj noM_iff noM_Up noM_Dj rho_ex pre isOpen_pre convex_pre noM_pre ss_pos pt_tube pt_Dj pt_pre om_cCh ptt_tube ptt_Up lc gen ptt_tube_iff ptt_Up_iff Bx isOpen_Bx convex_Bx box_Bx mem_Bx ex_Bx ex_g reg_nhds)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Turn

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

theorem isSol_iff {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} : IsSolm cs χ m f z₀ ↔ AnalyticAt ℂ f z₀ ∧ ∀ᶠ z in 𝓝 z₀,
    (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) z ξ = ∑ b ∈ PR cs, (m : ℂ) * (pr M b ξ * pr M b η / pr M b z * fderiv ℂ f z (cv b))) ∧
    fderiv ℂ f z z = (((m : ℂ) * (χ.order : ℂ) + 2) / 2) * f z := by
  have h : ∀ z ξ η, (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (m : ℂ) * (pr M u.1 ξ * pr M u.1 η / pr M u.1 z * fderiv ℂ f z (cv u.1)) else 0) =
      ∑ b ∈ PR cs, (m : ℂ) * (pr M b ξ * pr M b η / pr M b z * fderiv ℂ f z (cv b)) := fun z ξ η => sum_PR cs (fun b => (m : ℂ) * (pr M b ξ * pr M b η / pr M b z * fderiv ℂ f z (cv b)))
  unfold IsSolm
  simp only [h]

/-- **`f ∘ g` is a solution if `f` is a solution, `g ∈ W`** -/
theorem sol_act (g : W) {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hf : IsSolm cs χ m f (wC cs g z₀)) : IsSolm cs χ m (fun z => f (wC cs g z)) z₀ := by
  rw [isSol_iff] at hf ⊢
  set L := wC cs g with hLd
  have hL : Tendsto L (𝓝 z₀) (𝓝 (L z₀)) := L.continuous.tendsto _
  refine ⟨hf.1.comp (L.analyticAt z₀), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f (L z)) z = (fderiv ℂ f (L z)).comp L := by
    filter_upwards [hL.eventually hf.1.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  filter_upwards [h1.eventually_nhds, hL.eventually hf.1.eventually_analyticAt, hL.eventually hf.2] with z h2 h3 h4
  constructor
  · intro ξ η
    have h5 : (fun w => fderiv ℂ (fun z => f (L z)) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f (L w) (L η) := by
      filter_upwards [h2] with w hw
      rw [hw]; rfl
    have h6 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (L η)) (L z) := (h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    have h7 : fderiv ℂ (fun w => fderiv ℂ f (L w) (L η)) z = (fderiv ℂ (fun w => fderiv ℂ f w (L η)) (L z)).comp L := (h6.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    rw [h5.fderiv_eq, h7, ContinuousLinearMap.comp_apply, h4.1, h2.self_of_nhds]
    simp only [ContinuousLinearMap.comp_apply]
    have h8 := sum_act cs (fun b => (m : ℂ) * (pr M b ξ * pr M b η / pr M b z * fderiv ℂ f (L z) (L (cv b))))
      (fun b => by simp only [pr_neg, cv_neg, map_neg]; rw [neg_mul_neg, div_neg, neg_mul_neg]) g⁻¹
    rw [← h8]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hLd, pr_wC, pr_wC, pr_wC, wC_cv, F16.Glue.geometricRepresentation_apply_inv_apply]
  · rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2]

theorem sol_sum {ι : Type} (s : Finset ι) {G : ι → (B → ℂ) → ℂ} {z₀ : B → ℂ} (hG : ∀ i, IsSolm cs χ m (G i) z₀) (c : ι → ℂ) : IsSolm cs χ m (fun z => ∑ i ∈ s, c i * G i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SOLM.isSol_zero cs χ m z₀
  | insert a s ha ih =>
    refine SOLM.isSol_congr cs χ m (Eventually.of_forall fun z => ?_) (SOLM.isSol_lin cs χ m (hG a) ih (c a) 1).1
    show c a * G a z + 1 * ∑ i ∈ s, c i * G i z = ∑ i ∈ insert a s, c i * G i z
    rw [Finset.sum_insert ha, one_mul]

variable {U : Set (B → ℂ)}

/-- two solutions on a convex set that agree on an open set around one point agree -/
theorem sol_eqOn (hc : Convex ℝ U) {f g : (B → ℂ) → ℂ} (hf : ∀ z ∈ U, IsSolm cs χ m f z) (hg : ∀ z ∈ U, IsSolm cs χ m g z) {V : Set (B → ℂ)} (hV : IsOpen V) {z₀ : B → ℂ} (h0 : z₀ ∈ U) (h1 : z₀ ∈ V)
    (h : ∀ z ∈ V, z ∈ U → f z = g z) (hU : IsOpen U) : Set.EqOn f g U := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (hf z hz).1) (fun z hz => (hg z hz).1) hc.isPreconnected h0 ?_
  filter_upwards [hV.mem_nhds h1, hU.mem_nhds h0] with z h2 h3 using h z h2 h3

/-- a solution on an open convex set `V` continues to a convex set `U` without mirror points that meets `V` -/
theorem sol_ext (hM : IsIrreducible M) (hU : IsOpen U) (hc : Convex ℝ U) (hN : CLSOL.NoMirror cs U) {V : Set (B → ℂ)} (hV : IsOpen V) (hcV : Convex ℝ V) {z₀ : B → ℂ} (h0 : z₀ ∈ U) (h1 : z₀ ∈ V)
    {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ V, IsSolm cs χ m f z) : ∃ F, (∀ z ∈ U, IsSolm cs χ m F z) ∧ ∀ z ∈ V, z ∈ U → F z = f z := by
  obtain ⟨F, ⟨h2, h3⟩, -⟩ := SOLM.germ_ex cs χ m hM hU hc hN h0 (hf z₀ h1)
  refine ⟨F, h2.1, fun z hz hz' => ?_⟩
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := V ∩ U) (fun z hz => (h2.1 z hz.2).1) (fun z hz => (hf z hz.1).1) (hcV.inter hc).isPreconnected ⟨h1, h0⟩ h3 ⟨hz, hz'⟩

theorem sol_pre (g : W) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ U, IsSolm cs χ m f z) : ∀ z ∈ pre cs g U, IsSolm cs χ m (fun z => f (wC cs g z)) z := fun z hz => sol_act cs χ m g (hf _ hz)

variable {s : ℝ} (hs : s = 1 ∨ s = -1) {j : B}

include hs

include cs in
/-- **the half turn exists** -/
theorem turn_ex (hM : IsIrreducible M) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ Tb, IsSolm cs χ m f z) : ∃ g, (∀ z ∈ Tb, IsSolm cs χ m g z) ∧ IsTurnm cs χ m s j f g := by
  obtain ⟨r, hr⟩ := rho_ex cs
  obtain ⟨F, h1, h2⟩ := sol_ext cs χ m hM (isOpen_Dj cs s j) (convex_Dj cs s j) (noM_Dj cs s j) OBEDGE.isOpen_tube OBEDGE.convex_tube (pt_Dj cs hs hr) (pt_tube hs hr _) hf
  obtain ⟨g, h3, h4⟩ := sol_ext cs χ m hM OBEDGE.isOpen_tube OBEDGE.convex_tube (OBEDGE.noMirror_tube cs) (isOpen_pre cs (cs.simple j) (isOpen_Dj cs s j)) (convex_pre cs (cs.simple j) (convex_Dj cs s j))
    (pt_tube hs hr _) (pt_pre cs hs hr) (sol_pre cs χ m (cs.simple j) h1)
  refine ⟨g, h3, F, h1, fun z hz hz' => h2 z hz hz', fun z hz hz' => ?_⟩
  rw [wa_eq] at hz' ⊢
  exact h4 z hz' hz

/-- the half turn is unique -/
theorem turn_uniq {f g g' : (B → ℂ) → ℂ} (h : IsTurnm cs χ m s j f g) (h' : IsTurnm cs χ m s j f g') : ∀ z ∈ Tb, wa cs (cs.simple j) z ∈ Dj cs s j → g z = g' z := by
  obtain ⟨r, hr⟩ := rho_ex cs
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨F', h1', h2', h3'⟩ := h'
  intro z hz hz'
  rw [h3 z hz hz', h3' z hz hz']
  exact sol_eqOn cs χ m (convex_Dj cs s j) h1 h1' OBEDGE.isOpen_tube (pt_Dj cs hs hr) (pt_tube hs hr _) (fun w hw hw' => by rw [h2 w hw hw', h2' w hw hw']) (isOpen_Dj cs s j) hz'

/-- two half turns that are solutions on the tube agree on the tube -/
theorem turn_uniq' {f g g' : (B → ℂ) → ℂ} (hg : ∀ z ∈ Tb, IsSolm cs χ m g z) (hg' : ∀ z ∈ Tb, IsSolm cs χ m g' z) (h : IsTurnm cs χ m s j f g) (h' : IsTurnm cs χ m s j f g') : ∀ z ∈ Tb, g z = g' z := by
  obtain ⟨r, hr⟩ := rho_ex cs
  refine sol_eqOn cs χ m OBEDGE.convex_tube hg hg' (isOpen_pre cs (cs.simple j) (isOpen_Dj cs s j)) (pt_tube hs hr _) (pt_pre cs hs hr) (fun z hz hz' => ?_) OBEDGE.isOpen_tube
  exact turn_uniq cs χ m hs h h' z hz' (by rw [wa_eq]; exact hz)

omit hs

/-- half turns and linear combinations -/
theorem turn_sum {ι : Type} (J : Finset ι) {f g : ι → (B → ℂ) → ℂ} (h : ∀ i, IsTurnm cs χ m s j (f i) (g i)) (c : ι → ℂ) : IsTurnm cs χ m s j (fun z => ∑ i ∈ J, c i * f i z) (fun z => ∑ i ∈ J, c i * g i z) := by
  choose F h1 h2 h3 using h
  exact ⟨fun z => ∑ i ∈ J, c i * F i z, fun z hz => sol_sum cs χ m J (fun i => h1 i z hz) c, fun z hz hz' => Finset.sum_congr rfl fun i _ => by rw [h2 i z hz hz'],
    fun z hz hz' => Finset.sum_congr rfl fun i _ => by rw [h3 i z hz hz']⟩

theorem turn_congr {f f' g g' : (B → ℂ) → ℂ} (h : IsTurnm cs χ m s j f g) (hf : ∀ z ∈ Tb, f' z = f z) (hg : ∀ z ∈ Tb, g' z = g z) : IsTurnm cs χ m s j f' g' := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, h1, fun z hz hz' => by rw [h2 z hz hz', hf z hz], fun z hz hz' => by rw [hg z hz, h3 z hz hz']⟩

end Turn

section Num

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

/-- the edge basis with its real values on the closed chamber -/
structure EBm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (q : B → (B → ℝ) → ℝ) : Prop where
  bv : ∀ j, BVm cs χ m (OBEDGE.tube M) (p j)
  rs : ∀ j, IsRSolm cs χ m (q j)
  val : ∀ i j, q j (ω i) = if i = j then 1 else 0
  re : ∀ j, ∀ x ∈ cCh M, p j (re2c x) = ((q j x : ℝ) : ℂ)
  wall : ∀ j, ∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → q j x = 0
  pos : ∀ j, ∀ x ∈ cCh M, prR M (simpleRoot j) x ≠ 0 → 0 < q j x

theorem EBm.ex (hm : 1 ≤ m) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) : ∃ p q, EBm cs χ m ω p q := by
  obtain ⟨p, h1, h2⟩ := basis_ex cs χ m hm hM hω
  choose q h3 h4 h5 using h2
  obtain ⟨φ, hφ⟩ := ex_model cs
  exact ⟨p, q, h1, h3, fun i j => h4 j i, h5, fun j => (three_c cs hm hφ hM hω (h3 j) (h4 j)).1, fun j => (three_c cs hm hφ hM hω (h3 j) (h4 j)).2.1⟩

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

theorem EBm.edge (E : EBm cs χ m ω p q) (hω : IsFundamentalWeights M ω) (i j : B) : p j (cv (ω i)) = if i = j then 1 else 0 := by
  have h := E.re j _ (om_cCh hω i)
  rw [E.val] at h
  refine Eq.trans h ?_
  split_ifs <;> simp

theorem wC_simple (j : B) (z : B → ℂ) : wC cs (cs.simple j) z = z - (2 * pr M (simpleRoot j) z) • cv (simpleRoot j) := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  rw [wC_ptt, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, pr_ptt]
  funext i
  simp only [ptt, cv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sub_apply, Finsupp.smul_apply]
  push_cast
  ring

theorem wall_fix {j : B} {z : B → ℂ} (h : pr M (simpleRoot j) z = 0) : wC cs (cs.simple j) z = z := by rw [wC_simple, h]; simp

theorem sj_ne {j : B} {b : B →₀ ℝ} (hb : b ∈ PR cs) : σ (cs.simple j) b ≠ simpleRoot j := fun h => by
  have h1 : b = -simpleRoot j := by
    have h2 := congrArg (σ (cs.simple j)) h
    rw [← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_simple_simpleRoot] at h2
    exact h2
  have h3 := ((mem_PR cs).1 hb).2 j
  rw [h1] at h3
  simp [simpleRoot] at h3
  linarith

theorem Dj_flip {s : ℝ} {j : B} {z : B → ℂ} (h : z ∈ Dj cs (-s) j) : wC cs (cs.simple j) z ∈ Dj cs s j := by
  rw [mem_Dj] at h ⊢
  refine ⟨fun b hb hne => ?_, ?_⟩
  · rw [pr_sj]; exact h.1 _ (sj_PR cs j hb hne) (sj_ne cs hb)
  · rw [pr_sj_self, Complex.neg_im]; linarith [h.2]

/-- **the half turn adds a multiple of `p_j`** -/
theorem turn_num (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {s : ℝ} (hs : s = 1 ∨ s = -1) {j : B} {f g : (B → ℂ) → ℂ} (hf : ∀ z ∈ Tb, IsSolm cs χ m f z)
    (hg : ∀ z ∈ Tb, IsSolm cs χ m g z) (h : IsTurnm cs χ m s j f g) : ∃ c : ℂ, ∀ z ∈ Tb, g z = f z + c * p j z := by
  obtain ⟨F, hF, hFe, hFg⟩ := h
  obtain ⟨F₁, h1, e1⟩ := BVm.ex cs χ m (good_tube cs χ m hM) hf
  obtain ⟨Fg, h2, e2⟩ := BVm.ex cs χ m (good_tube cs χ m hM) hg
  obtain ⟨G, h3, e3⟩ := BVm.ex cs χ m (good_Dj cs χ m hM j hs) hF
  have hC : ∀ z, z ∈ CLBOUND.Cj cs j ↔ wC cs (cs.simple j) z ∈ Tb := fun z => by
    show (∀ i, 0 < (pr M (simpleRoot i) (LINEZ.gC cs (cs.simple j) z)).re) ↔ ∀ i, 0 < (pr M (simpleRoot i) (wC cs (cs.simple j) z)).re
    simp only [pr_sj, CLBOUND.pr_sj]
  have h4 : BVm cs χ m (CLBOUND.Cj cs j) (fun z => Fg (wC cs (cs.simple j) z)) :=
    ⟨fun z hz => sol_act cs χ m _ (h2.1 _ ((hC z).1 hz)), h2.2.comp (wC cs (cs.simple j)).continuous.continuousOn fun z hz => map_mem_closure (wC cs (cs.simple j)).continuous hz fun z hz => (hC z).1 hz⟩
  have key : ∀ i, i ≠ j → F₁ (cv (ω i)) = Fg (cv (ω i)) := fun i hi => by
    have h0 : pr M (simpleRoot j) (cv (ω i)) = 0 := by rw [pr_cv, hω i j, ite_eq_right (Ne.symm hi), Complex.ofReal_zero]
    obtain ⟨-, -, -, k1, k2⟩ := wall cs χ m hM j hs h1 h4 h3 (fun z hz => by rw [e3 hz.1, hFe z hz.2 hz.1, e1 hz.2]) (fun z hz => by
      have hz' := (hC z).1 hz.2
      have h5 := hFg _ hz' (by rw [wa_eq, wC_sj]; exact hz.1)
      rw [wa_eq, wC_sj] at h5
      rw [e3 hz.1]
      show F z = Fg (wC cs (cs.simple j) z)
      rw [e2 hz', h5]) h0 (fun k => by rw [pr_cv, hω i k, Complex.ofReal_re]; split_ifs <;> norm_num)
    have k3 : Fg (wC cs (cs.simple j) (cv (ω i))) = G (cv (ω i)) := k2
    rw [wall_fix cs h0] at k3
    rw [k1, k3]
  refine ⟨Fg (cv (ω j)) - F₁ (cv (ω j)), fun z hz => ?_⟩
  have h6 := expand cs χ m hm hM hω E.bv (E.edge cs hω) (BVm.lin cs χ m h2 h1 1 (-1)) z (subset_closure hz)
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [key i hi]; ring) (fun h => absurd (Finset.mem_univ j) h), e1 hz, e2 hz] at h6
  linear_combination h6

/-- **the half turn through `D_j^-` is the inverse of the half turn through `D_j^+`** -/
theorem turn_inv {s : ℝ} {j : B} {f g : (B → ℂ) → ℂ} (h : IsTurnm cs χ m s j f g) : IsTurnm cs χ m (-s) j g f := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨fun z => F (wC cs (cs.simple j) z), fun z hz => sol_act cs χ m _ (h1 _ (Dj_flip cs hz)), fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · have := h3 z hz (by rw [wa_eq]; exact Dj_flip cs hz')
    rw [wa_eq] at this; exact this.symm
  · rw [wa_eq] at hz' ⊢
    have h4 := Dj_flip cs hz'
    rw [wC_sj] at h4
    show f z = F (wC cs (cs.simple j) (wC cs (cs.simple j) z))
    rw [wC_sj, h2 z hz h4]

/-- the complex conjugate of a solution -/
theorem sol_conj (hM : IsIrreducible M) {U : Set (B → ℂ)} (hO : IsOpen U) (hN : CLSOL.NoMirror cs U) {F : (B → ℂ) → ℂ} (h : ∀ z ∈ U, IsSolm cs χ m F z) :
    ∀ z, CJ B z ∈ U → IsSolm cs χ m (fun z => (starRingEnd ℂ) (F (CJ B z))) z := by
  obtain ⟨w, hw, hg⟩ := grad_ex cs χ m hO h
  have h2 := (to_flat cs χ m hO fun z hz => ⟨h z hz, hg z hz⟩).2
  have hO' : IsOpen (CJ B ⁻¹' U) := hO.preimage (CJ B).continuous
  have hN' : CLSOL.NoMirror cs (CJ B ⁻¹' U) := fun z hz u hu h0 => hN _ hz u hu (by rw [pr_conj, h0, map_zero])
  refine fun z hz => (of_flat cs χ m hM hO' hN' (w := fun z => CJ B (w (CJ B z))) (fun z hz => ?_) (fun z hz => ?_) z hz).1
  · obtain ⟨a1, a2⟩ := hw _ hz
    have a3 := CLBOUND.conj_deriv a1.hasFDerivAt
    refine ⟨a3.differentiableAt, fun ξ => ?_⟩
    rw [a3.fderiv]
    show CJ B (fderiv ℂ w (CJ B z) (CJ B ξ)) = _
    rw [a2, ← Omm_conj, CJ_CJ, CJ_CJ]
  · rw [h2 _ hz, map_mul, ← CLBOUND.bil_conj, CJ_CJ]
    congr 1
    have h3 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
    simp only [map_div₀, map_add, map_mul, map_natCast, h3]

theorem CJ_wC (g : W) (z : B → ℂ) : CJ B (wC cs g z) = wC cs g (CJ B z) := by
  have hc : ∀ x y : B →₀ ℝ, CJ B (ptt x y) = ptt x (-y) := fun x y => by
    funext i
    show (starRingEnd ℂ) ((x i : ℂ) + Complex.I * (y i : ℂ)) = (x i : ℂ) + Complex.I * (((-y) i : ℝ) : ℂ)
    simp
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  rw [wC_ptt, hc, hc, wC_ptt, map_neg]

theorem CJ_Dj {s : ℝ} {j : B} {z : B → ℂ} (h : z ∈ Dj cs (-s) j) : CJ B z ∈ Dj cs s j := by
  rw [mem_Dj] at h ⊢
  refine ⟨fun b hb hne => by rw [pr_conj, Complex.conj_re]; exact h.1 b hb hne, ?_⟩
  rw [pr_conj, Complex.conj_im]; linarith [h.2]

/-- **complex conjugation exchanges the two half turns** -/
theorem turn_conj (hM : IsIrreducible M) {s : ℝ} (hs : s = 1 ∨ s = -1) {j : B} {f g : (B → ℂ) → ℂ} (h : IsTurnm cs χ m s j f g) :
    IsTurnm cs χ m (-s) j (fun z => (starRingEnd ℂ) (f (CJ B z))) (fun z => (starRingEnd ℂ) (g (CJ B z))) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨fun z => (starRingEnd ℂ) (F (CJ B z)), fun z hz => sol_conj cs hM (isOpen_Dj cs s j) (noM_Dj cs s j) h1 z (CJ_Dj cs hz), fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · show (starRingEnd ℂ) (F (CJ B z)) = _
    rw [h2 _ (CJ_tube hz) (CJ_Dj cs hz')]
  · rw [wa_eq] at hz' ⊢
    show (starRingEnd ℂ) (g (CJ B z)) = (starRingEnd ℂ) (F (CJ B (wC cs (cs.simple j) z)))
    have h4 := h3 (CJ B z) (CJ_tube hz) (by rw [wa_eq, ← CJ_wC]; exact CJ_Dj cs hz')
    rw [wa_eq] at h4
    rw [h4, CJ_wC]

theorem EBm.conj (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (j : B) : ∀ z ∈ Tb, (starRingEnd ℂ) (p j (CJ B z)) = p j z := fun z hz => by
  have h1 := expand cs χ m hm hM hω E.bv (E.edge cs hω) (BVm.conj cs χ m hM (E.bv j)) z (subset_closure hz)
  have h2 : ∀ i, CJ B (cv (ω i)) = cv (ω i) := fun i => funext fun k => Complex.conj_ofReal _
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [h2, E.edge cs hω, ite_eq_right hi]; simp) (fun h => absurd (Finset.mem_univ j) h), h2, E.edge cs hω, ite_eq_left rfl] at h1
  simpa using h1

theorem EBm.ne (E : EBm cs χ m ω p q) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) {j : B} {c : ℂ} (h : ∀ z ∈ Tb, c * p j z = 0) : c = 0 := by
  have h1 := CLBOUND.eq_cl ((E.bv j).2.const_smul c) (continuousOn_const (c := (0 : ℂ))) (fun z hz => h z hz) (re2c_cl cs χ hM (om_cCh hω j))
  have h2 : c * p j (cv (ω j)) = 0 := h1
  rwa [E.edge cs hω, ite_eq_left rfl, mul_one] at h2

/-- the product of the root forms changes the sign under a simple reflection -/
theorem prodF_sj (j : B) (z : B → ℂ) : CLSOL.prodF cs (wC cs (cs.simple j) z) = -CLSOL.prodF cs z := by
  have h1 : ∀ z, CLSOL.prodF cs z = ∏ b ∈ PR cs, pr M b z := fun z => by
    have h2 := sum_PR cs (X := Additive ℂ) fun b => Additive.ofMul (pr M b z)
    have h3 := congrArg Additive.toMul h2
    rw [toMul_sum] at h3
    refine Eq.trans ?_ h3
    unfold CLSOL.prodF
    exact Finset.prod_congr rfl fun u _ => by split_ifs <;> rfl
  rw [h1, h1, ← Finset.mul_prod_erase _ _ (simple_PR cs j), ← Finset.mul_prod_erase _ (fun b => pr M b z) (simple_PR cs j), pr_sj_self, neg_mul]
  congr 2
  have h4 : ∀ b, σ (cs.simple j) (σ (cs.simple j) b) = b := fun b => by rw [← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply]
  have h5 : ∀ b ∈ (PR cs).erase (simpleRoot j), σ (cs.simple j) b ∈ (PR cs).erase (simpleRoot j) := fun b hb =>
    Finset.mem_erase.2 ⟨sj_ne cs (Finset.mem_of_mem_erase hb), sj_PR cs j (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)⟩
  exact Finset.prod_nbij' (σ (cs.simple j)) (σ (cs.simple j)) h5 h5 (fun b _ => h4 b) (fun b _ => h4 b) fun b _ => pr_sj cs j b z

theorem Jm_ne (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {z : B → ℂ} (hz : z ∈ Tb) : (CLSOL.Jm p z).det ≠ 0 := fun h0 => by
  obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨e, he⟩ := frame_tube cs χ m hM E.bv (fun F hF => ⟨fun i => F (cv (ω i)), expand cs χ m hm hM hω E.bv (E.edge cs hω) hF⟩) hz
  refine hv (e.injective ?_)
  rw [map_zero]
  have h2 : e v = fderiv ℂ (fun y i => p i y) z v := by rw [← he]; rfl
  rw [h2]
  funext i
  rw [fd_coord (G := fun y i => p i y) (fun i => ((E.bv i).1 z hz).1.differentiableAt) v i]
  have h3 : v = ∑ k, v k • (Pi.single k 1 : B → ℂ) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
  have h4 := congrFun h1 i
  rw [Matrix.mulVec, dotProduct] at h4
  rw [h3, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h4
  rw [map_smul, smul_eq_mul, mul_comm]; rfl

/-- **the eigenvalue of the half turn**: `p_j` goes to `(-1)^(m+1) p_j` -/
theorem turn_det (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {s : ℝ} (hs : s = 1 ∨ s = -1) {j : B} {c : B → ℂ}
    (h : ∀ i, IsTurnm cs χ m s j (p i) (fun z => p i z + c i * p j z)) : 1 + c j = (-1) ^ (m + 1) := by
  obtain ⟨r, hr⟩ := rho_ex cs
  choose F hF hFe hFg using h
  obtain ⟨c0, k0⟩ := SOLM.det_const cs χ m isOpen_tube convex_tube (noMirror_tube cs) (p := p) fun i z hz => (E.bv i).1 z hz
  obtain ⟨c2, k2⟩ := SOLM.det_const cs χ m (isOpen_Dj cs s j) (convex_Dj cs s j) (noM_Dj cs s j) (p := F) fun i z hz => hF i z hz
  have hz1 := pt_tube hs hr (s • r) (M := M)
  have hz1' := pt_Dj cs hs hr (j := j)
  have e0 : c2 = c0 := by
    have h1 : CLSOL.Jm F (ptt r (s • r)) = CLSOL.Jm p (ptt r (s • r)) := by
      ext i k
      show fderiv ℂ (F i) _ _ = fderiv ℂ (p i) _ _
      have : F i =ᶠ[𝓝 (ptt r (s • r))] p i := by
        filter_upwards [(isOpen_tube (M := M)).mem_nhds hz1, (isOpen_Dj cs s j).mem_nhds hz1'] with z h1 h2 using hFe i z h1 h2
      rw [this.fderiv_eq]
    have h2 := k2 _ hz1'
    rw [h1, k0 _ hz1] at h2
    exact (mul_right_cancel₀ (pow_ne_zero m (CLSOL.prodF_ne cs fun u hu => noMirror_tube cs _ hz1 u hu)) h2).symm
  set z := ptt r (s • σ (cs.simple j) r) with hzd
  have hz2 : z ∈ Tb := pt_tube hs hr _
  have hz2' : wC cs (cs.simple j) z ∈ Dj cs s j := pt_pre cs hs hr
  have hP : CLSOL.prodF cs z ≠ 0 := CLSOL.prodF_ne cs fun u hu => noMirror_tube cs _ hz2 u hu
  have h3 : (1 + Matrix.replicateCol Unit c * Matrix.replicateRow Unit (Pi.single j 1 : B → ℂ)) * CLSOL.Jm p z =
      CLSOL.Jm F (wC cs (cs.simple j) z) * (1 + Matrix.replicateCol Unit (Pi.single j (-2) : B → ℂ) * Matrix.replicateRow Unit (fun k => pr M (simpleRoot j) (Pi.single k 1))) := by
    ext i k
    have h4 : (fun z => p i z + c i * p j z) =ᶠ[𝓝 z] fun z => F i (wC cs (cs.simple j) z) := by
      filter_upwards [(isOpen_tube (M := M)).mem_nhds hz2, (isOpen_pre cs (cs.simple j) (isOpen_Dj cs s j)).mem_nhds hz2'] with y h1 h2
      have := hFg i y h1 (by rw [wa_eq]; exact h2)
      rwa [wa_eq] at this
    have d1 : ∀ i, DifferentiableAt ℂ (p i) z := fun i => ((E.bv i).1 z hz2).1.differentiableAt
    have h5 : fderiv ℂ (fun z => p i z + c i * p j z) z (Pi.single k 1) = fderiv ℂ (p i) z (Pi.single k 1) + c i * fderiv ℂ (p j) z (Pi.single k 1) := by
      have h5' : HasFDerivAt (fun z => p i z + c i * p j z) (fderiv ℂ (p i) z + c i • fderiv ℂ (p j) z) z := (d1 i).hasFDerivAt.add ((d1 j).hasFDerivAt.const_mul (c i))
      rw [h5'.fderiv]; rfl
    have h6 : fderiv ℂ (fun z => F i (wC cs (cs.simple j) z)) z (Pi.single k 1) = fderiv ℂ (F i) (wC cs (cs.simple j) z) (wC cs (cs.simple j) (Pi.single k 1)) := by
      have h6' : HasFDerivAt (fun z => F i (wC cs (cs.simple j) z)) ((fderiv ℂ (F i) (wC cs (cs.simple j) z)).comp (wC cs (cs.simple j))) z := (hF i _ hz2').1.differentiableAt.hasFDerivAt.comp z (wC cs (cs.simple j)).hasFDerivAt
      rw [h6'.fderiv]; rfl
    have h7 : fderiv ℂ (F i) (wC cs (cs.simple j) z) (wC cs (cs.simple j) (Pi.single k 1)) =
        fderiv ℂ (F i) (wC cs (cs.simple j) z) (Pi.single k 1) + fderiv ℂ (F i) (wC cs (cs.simple j) z) (Pi.single j 1) * (-2 * pr M (simpleRoot j) (Pi.single k 1)) := by
      rw [wC_simple cs j (Pi.single k 1), map_sub, map_smul, cv_simple, smul_eq_mul]; ring
    have h8 := (h5.symm.trans (congrArg (fun L : (B → ℂ) →L[ℂ] ℂ => L (Pi.single k 1)) h4.fderiv_eq)).trans (h6.trans h7)
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.add_apply, Matrix.mul_assoc, Matrix.mul_apply, ← Matrix.mul_assoc, Matrix.mul_apply (M := CLSOL.Jm F _ * _)]
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.mul_apply, Pi.single_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    show fderiv ℂ (p i) z (Pi.single k 1) + c i * fderiv ℂ (p j) z (Pi.single k 1) = fderiv ℂ (F i) _ (Pi.single k 1) + fderiv ℂ (F i) _ (Pi.single j 1) * -2 * _
    rw [h8, mul_assoc]
  have h9 := congrArg Matrix.det h3
  have h10 : pr M (simpleRoot j) (Pi.single j 1) = 1 := by rw [← cv_simple, pr_cv, F16.Glue.geometricForm_simpleRoot_self, Complex.ofReal_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow, Matrix.det_one_add_replicateCol_mul_replicateRow, k0 z hz2, k2 _ hz2', prodF_sj, e0] at h9
  simp only [dotProduct, Pi.single_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h10] at h9
  have h11 : c0 ≠ 0 := fun h => Jm_ne cs hm hM hω E hz2 (by rw [k0 z hz2, h, zero_mul])
  have h12 : (-CLSOL.prodF cs z) ^ m = (-1) ^ m * CLSOL.prodF cs z ^ m := by rw [← mul_pow, neg_one_mul]
  rw [h12] at h9
  refine mul_right_cancel₀ (mul_ne_zero h11 (pow_ne_zero m hP)) ?_
  rw [h9, pow_succ]; ring

/-- **THE NUMBERS OF THE HALF TURNS** -/
theorem numbers (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) : ∃ a : B → B → ℂ,
    (∀ j k, IsTurnm cs χ m 1 j (p k) (fun z => p k z + a j k * p j z)) ∧ (∀ j k, IsTurnm cs χ m (-1) j (p k) (fun z => p k z + (starRingEnd ℂ) (a j k) * p j z)) ∧
    (∀ j, 1 + a j j = (-1) ^ (m + 1)) ∧ ∀ j k, (starRingEnd ℂ) (a j k) = (-1) ^ m * a j k := by
  have h1 : ∀ j k, ∃ c : ℂ, IsTurnm cs χ m 1 j (p k) (fun z => p k z + c * p j z) := fun j k => by
    obtain ⟨g, hg, ht⟩ := turn_ex cs χ m (s := 1) (j := j) (Or.inl rfl) hM (E.bv k).1
    obtain ⟨c, hc⟩ := turn_num cs hm hM hω E (Or.inl rfl) (E.bv k).1 hg ht
    exact ⟨c, turn_congr cs χ m ht (fun z _ => rfl) fun z hz => (hc z hz).symm⟩
  choose a ha using h1
  have h2 : ∀ j k, IsTurnm cs χ m (-1) j (p k) (fun z => p k z + (starRingEnd ℂ) (a j k) * p j z) := fun j k => by
    refine turn_congr cs χ m (turn_conj cs hM (Or.inl rfl) (ha j k)) (fun z hz => (E.conj cs hm hM hω k z hz).symm) fun z hz => ?_
    show _ = (starRingEnd ℂ) (p k (CJ B z) + a j k * p j (CJ B z))
    rw [map_add, map_mul, E.conj cs hm hM hω k z hz, E.conj cs hm hM hω j z hz]
  have h3 : ∀ j, 1 + a j j = (-1) ^ (m + 1) := fun j => turn_det cs hm hM hω E (Or.inl rfl) (ha j)
  have hcs : ∀ j k (c : ℂ), ∀ z ∈ Tb, IsSolm cs χ m (fun z => p k z + c * p j z) z := fun j k c z hz => by
    have := (SOLM.isSol_lin cs χ m ((E.bv k).1 z hz) ((E.bv j).1 z hz) 1 c).1
    simpa only [one_mul] using this
  refine ⟨a, ha, h2, h3, fun j k => ?_⟩
  have h4 := turn_inv cs (ha j k)
  have h5 : IsTurnm cs χ m (-1) j (fun z => p k z + a j k * p j z) (fun z => (p k z + (starRingEnd ℂ) (a j k) * p j z) + a j k * (p j z + (starRingEnd ℂ) (a j j) * p j z)) := by
    refine turn_congr cs χ m (turn_sum cs χ m (Finset.univ : Finset Bool) (f := fun b => if b then p k else p j) (g := fun b => if b then (fun z => p k z + (starRingEnd ℂ) (a j k) * p j z) else fun z => p j z + (starRingEnd ℂ) (a j j) * p j z)
      (fun b => by cases b; exacts [h2 j j, h2 j k]) (fun b => if b then 1 else a j k)) (fun z _ => ?_) fun z _ => ?_
    · simp [Fintype.sum_bool]
    · simp [Fintype.sum_bool]
  have h6 := turn_uniq' cs χ m (Or.inr rfl) (fun z hz => (E.bv k).1 z hz) (fun z hz => SOLM.isSol_congr cs χ m (Eventually.of_forall fun y => ?_) (hcs j k ((starRingEnd ℂ) (a j k) + a j k * (1 + (starRingEnd ℂ) (a j j))) z hz)) h4 h5
  · have h7 : (starRingEnd ℂ) (a j k) + a j k * (1 + (starRingEnd ℂ) (a j j)) = 0 := E.ne cs hM hω (j := j) fun z hz => by linear_combination -(h6 z hz)
    have h8 : 1 + (starRingEnd ℂ) (a j j) = (-1) ^ (m + 1) := by
      have := congrArg (starRingEnd ℂ) (h3 j)
      simpa using this
    rw [h8, pow_succ] at h7
    linear_combination h7
  · show p k y + ((starRingEnd ℂ) (a j k) + a j k * (1 + (starRingEnd ℂ) (a j j))) * p j y = _
    ring

end Num

section Bra

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

/-- `g` is the continuation of `f` from the tube `C + iV` through `V + iC` to the tube `w(C + iV)`, moved back by `w` -/
def Viam (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (w : W) (f g : (B → ℂ) → ℂ) : Prop :=
  ∃ F : (B → ℂ) → ℂ, (∀ z ∈ Up M, IsSolm cs χ m F z) ∧ (∀ z ∈ OBEDGE.tube M, z ∈ Up M → F z = f z) ∧ ∀ z ∈ OBEDGE.tube M, wC cs w z ∈ Up M → g z = F (wC cs w z)

variable {f g g' : (B → ℂ) → ℂ}

theorem via_ex (hM : IsIrreducible M) (w : W) (hf : ∀ z ∈ Tb, IsSolm cs χ m f z) : ∃ g, (∀ z ∈ Tb, IsSolm cs χ m g z) ∧ Viam cs χ m w f g := by
  obtain ⟨r, hr⟩ := rho_ex cs
  have h0 : ptt r r ∈ Up M := by
    have := ptt_Up cs hr 1 r
    rwa [inv_one, F16.Glue.geometricRepresentation_one_apply, wC_one] at this
  obtain ⟨F, h1, h2⟩ := sol_ext cs χ m hM isOpen_Up convex_Up (noM_Up cs) isOpen_tube convex_tube h0 (ptt_tube hr r) hf
  obtain ⟨g, h3, h4⟩ := sol_ext cs χ m hM isOpen_tube convex_tube (noMirror_tube cs) (isOpen_pre cs w isOpen_Up) (convex_pre cs w convex_Up) (ptt_tube hr (σ w⁻¹ r)) (ptt_Up cs hr w r) (sol_pre cs χ m w h1)
  exact ⟨g, h3, F, h1, h2, fun z hz hz' => h4 z hz' hz⟩

theorem via_uniq {w : W} (hg : ∀ z ∈ Tb, IsSolm cs χ m g z) (hg' : ∀ z ∈ Tb, IsSolm cs χ m g' z) (h : Viam cs χ m w f g) (h' : Viam cs χ m w f g') : ∀ z ∈ Tb, g z = g' z := by
  obtain ⟨r, hr⟩ := rho_ex cs
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨F', h1', h2', h3'⟩ := h'
  have h0 : ptt r r ∈ Up M := by
    have := ptt_Up cs hr 1 r
    rwa [inv_one, F16.Glue.geometricRepresentation_one_apply, wC_one] at this
  have h4 := sol_eqOn cs χ m convex_Up h1 h1' isOpen_tube h0 (ptt_tube hr r) (fun z hz hz' => by rw [h2 z hz hz', h2' z hz hz']) isOpen_Up
  exact sol_eqOn cs χ m convex_tube hg hg' (isOpen_pre cs w isOpen_Up) (ptt_tube hr (σ w⁻¹ r)) (ptt_Up cs hr w r) (fun z hz hz' => by rw [h3 z hz' hz, h3' z hz' hz, h4 hz]) isOpen_tube

theorem via_one (hM : IsIrreducible M) (hf : ∀ z ∈ Tb, IsSolm cs χ m f z) : Viam cs χ m 1 f f := by
  obtain ⟨g, hg, F, h1, h2, h3⟩ := via_ex cs hM 1 hf
  exact ⟨F, h1, h2, fun z hz hz' => by rw [wC_one] at hz' ⊢; exact (h2 z hz hz').symm⟩

/-- **one step**: if `w α_k` is a positive root, the continuation to `w s_k (C + iV)` is the continuation to `w(C + iV)` followed by the half turn through `D_k^+` -/
theorem via_step {w : W} {k : B} (hpos : σ w (simpleRoot k) ∈ PR cs) (hg : ∀ z ∈ Tb, IsSolm cs χ m g z) (hg' : ∀ z ∈ Tb, IsSolm cs χ m g' z) (h : Viam cs χ m w f g) (h' : IsTurnm cs χ m 1 k g g') :
    Viam cs χ m (w * cs.simple k) f g' := by
  obtain ⟨r, hr⟩ := rho_ex cs
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨G, h4, h5, h6⟩ := h'
  have him : 0 < (1 : ℝ) * (gf (simpleRoot k) (σ w⁻¹ r)) := by
    rw [one_mul, gf_act, inv_inv]; exact gf_pos cs hpos fun i => by rw [hr]; exact one_pos
  have p1 : ptt r (σ w⁻¹ r) ∈ Dj cs 1 k := by
    rw [mem_Dj, ptt_im]
    exact ⟨fun b hb _ => by rw [ptt_re]; exact gf_pos cs hb fun i => by rw [hr]; exact one_pos, him⟩
  have e1 : Set.EqOn G (fun z => F (wC cs w z)) (Dj cs 1 k ∩ pre cs w (Up M)) :=
    sol_eqOn cs χ m ((convex_Dj cs 1 k).inter (convex_pre cs w convex_Up)) (fun z hz => h4 z hz.1) (fun z hz => sol_pre cs χ m w h1 z hz.2) isOpen_tube ⟨p1, ptt_Up cs hr w r⟩ (ptt_tube hr _)
      (fun z hz hz' => by rw [h5 z hz hz'.1]; exact h3 z hz hz'.2) ((isOpen_Dj cs 1 k).inter (isOpen_pre cs w isOpen_Up))
  have hinv : σ (cs.simple k) (σ (w * cs.simple k)⁻¹ r) = σ w⁻¹ r := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have p2 : ptt r (σ (w * cs.simple k)⁻¹ r) ∈ pre cs (cs.simple k) (Dj cs 1 k) := by
    show wC cs (cs.simple k) _ ∈ Dj cs 1 k
    rw [wC_ptt, hinv, mem_Dj, ptt_im]
    refine ⟨fun b hb hne => ?_, him⟩
    rw [ptt_re, gf_act, cs.inv_simple]; exact gf_pos cs (sj_PR cs k hb hne) fun i => by rw [hr]; exact one_pos
  refine ⟨F, h1, h2, ?_⟩
  have e2 := sol_eqOn cs χ m (U := Tb ∩ pre cs (w * cs.simple k) (Up M)) (f := g') (g := fun z => F (wC cs (w * cs.simple k) z)) (convex_tube.inter (convex_pre cs _ convex_Up)) (fun z hz => hg' z hz.1)
    (fun z hz => sol_pre cs χ m _ h1 z hz.2) (isOpen_pre cs (cs.simple k) (isOpen_Dj cs 1 k)) ⟨ptt_tube hr _, ptt_Up cs hr _ r⟩ p2 (fun z hz hz' => by
      have h7 : wC cs (w * cs.simple k) z = wC cs w (wC cs (cs.simple k) z) := wC_mul cs _ _ _
      have h8 := h6 z hz'.1 (by rw [wa_eq]; exact hz)
      rw [wa_eq] at h8
      have h9 : wC cs (cs.simple k) z ∈ pre cs w (Up M) := by
        show wC cs w (wC cs (cs.simple k) z) ∈ Up M
        rw [← h7]; exact hz'.2
      rw [h8, h7]; exact e1 ⟨hz, h9⟩) (isOpen_tube.inter (isOpen_pre cs _ isOpen_Up))
  exact fun z hz hz' => e2 ⟨hz, hz'⟩

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

theorem lc_sol (E : EBm cs χ m ω p q) (c : B → ℂ) : ∀ z ∈ Tb, IsSolm cs χ m (lc p c) z := (BVm.sum cs χ m E.bv c Finset.univ).1

theorem lc_inj (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {c c' : B → ℂ} (h : ∀ z ∈ Tb, lc p c z = lc p c' z) : c = c' := by
  have h1 := CLBOUND.eq_cl (BVm.sum cs χ m E.bv c Finset.univ).2 (BVm.sum cs χ m E.bv c' Finset.univ).2 h
  have h2 : ∀ (c : B → ℂ) i, ∑ k, c k * p k (cv (ω i)) = c i := fun c i => by
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [E.edge cs hω, ite_eq_right (Ne.symm hk), mul_zero]) (fun h => absurd (Finset.mem_univ i) h), E.edge cs hω, ite_eq_left rfl, mul_one]
  funext i
  have h3 := h1 (CLBOUND.re2c_cl cs χ hM (om_cCh hω i))
  exact (h2 c i).symm.trans (h3.trans (h2 c' i))

end Bra

section Rea

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

/-- the function `q_i = u_i p_i` -/
noncomputable def qq (u : B → ℂ) (p : B → (B → ℂ) → ℂ) (i : B) (z : B → ℂ) : ℂ := u i * p i z

/-- the real combination of the `q_i` -/
noncomputable def rc (u : B → ℂ) (p : B → (B → ℂ) → ℂ) (c : B → ℝ) (z : B → ℂ) : ℂ := ∑ i, (c i : ℂ) * qq u p i z

variable {u : B → ℂ}

theorem rc_lc (c : B → ℝ) (z : B → ℂ) : rc u p c z = lc p (fun i => c i * u i) z :=
  Finset.sum_congr rfl fun i _ => by
    show (c i : ℂ) * (u i * p i z) = (c i * u i) * p i z
    ring

theorem rc_sol (E : EBm cs χ m ω p q) (c : B → ℝ) : ∀ z ∈ Tb, IsSolm cs χ m (rc u p c) z := fun z hz =>
  SOLM.isSol_congr cs χ m (Eventually.of_forall fun y => (rc_lc c y).symm) (lc_sol cs E _ z hz)

/-- `f` is a real combination of the `q_i` on the tube -/
def RSm (M : CoxeterMatrix B) (u : B → ℂ) (p : B → (B → ℂ) → ℂ) (f : (B → ℂ) → ℂ) : Prop := ∃ c : B → ℝ, ∀ z ∈ OBEDGE.tube M, f z = rc u p c z

/-- `f` is real on the part of `O` in the tube of `g` -/
def PrOm (cs : CoxeterSystem M W) (u : B → ℂ) (p : B → (B → ℂ) → ℂ) (f : (B → ℂ) → ℂ) (O : Set (B → ℂ)) (g : W) : Prop :=
  ∃ c : B → ℝ, ∀ z ∈ O, wC cs g z ∈ OBEDGE.tube M → f z = rc u p c (wC cs g z)

theorem lc_ex (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ Tb, IsSolm cs χ m f z) : ∃ c, ∀ z ∈ Tb, f z = lc p c z := by
  obtain ⟨F, hF, hFe⟩ := BVm.ex cs χ m (good_tube cs χ m hM) hf
  exact ⟨fun i => F (cv (ω i)), fun z hz => by rw [← hFe hz]; exact expand cs χ m hm hM hω E.bv (E.edge cs hω) hF z (subset_closure hz)⟩

/-- the data of the half turns: in the basis `q_i = u_i p_i` they are real matrices `1 + e_j rr_j`, invertible -/
structure TDm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (u : B → ℂ) (p : B → (B → ℂ) → ℂ) (a : B → B → ℂ) (rr : B → B → ℝ) : Prop where
  turn : ∀ j k, IsTurnm cs χ m 1 j (p k) (fun z => p k z + a j k * p j z)
  ne : ∀ i, u i ≠ 0
  real : ∀ k l, a k l * u l = (rr k l : ℂ) * u k
  inv : ∀ k, 1 + rr k k ≠ 0

variable {a : B → B → ℂ} {rr : B → B → ℝ}

theorem lc_turn (ht : ∀ j k, IsTurnm cs χ m 1 j (p k) (fun z => p k z + a j k * p j z)) (j : B) (c : B → ℂ) :
    IsTurnm cs χ m 1 j (lc p c) (lc p (CLHREAL.Alg.Tr a j c)) := by
  refine turn_congr cs χ m (turn_sum cs χ m Finset.univ (fun i => ht j i) c) (fun z _ => rfl) fun z _ => ?_
  show ∑ i, (c i + (∑ k, a j k * c k) * (Pi.single j 1 : B → ℂ) i) * p i z = _
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero, zero_mul]) (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem sum_ph (D : TDm cs χ m u p a rr) (k : B) (c : B → ℝ) : ∑ l, a k l * (c l * u l) = ((∑ l, rr k l * c l : ℝ) : ℂ) * u k := by
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := D.real k l
  rw [Complex.ofReal_mul]
  linear_combination (c l : ℂ) * h

/-- **a half turn keeps the real form** -/
theorem turn_real (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (D : TDm cs χ m u p a rr) {k : B} {f g : (B → ℂ) → ℂ} (hf : ∀ z ∈ Tb, IsSolm cs χ m f z) (hg : ∀ z ∈ Tb, IsSolm cs χ m g z)
    (h : IsTurnm cs χ m 1 k f g) : RSm M u p f ↔ RSm M u p g := by
  obtain ⟨c0, hc0⟩ := lc_ex cs hm hM hω E hf
  have h1 := lc_turn cs D.turn k c0
  have h2 := turn_uniq' cs χ m (Or.inl rfl) hg (lc_sol cs E _) h (turn_congr cs χ m h1 hc0 fun z _ => rfl)
  constructor
  · rintro ⟨c, hc⟩
    have h3 : c0 = fun i => (c i : ℂ) * u i := lc_inj cs hM hω E fun z hz => by rw [← hc0 z hz, hc z hz, rc_lc]
    refine ⟨fun i => c i + if i = k then ∑ l, rr k l * c l else 0, fun z hz => ?_⟩
    rw [h2 z hz, rc_lc, h3]
    congr 1
    funext i
    rw [CLHREAL.Alg.Tr_apply, sum_ph cs D]
    by_cases hi : i = k
    · subst hi; simp; ring
    · simp [hi]
  · rintro ⟨c, hc⟩
    have h3 : CLHREAL.Alg.Tr a k c0 = fun i => (c i : ℂ) * u i := lc_inj cs hM hω E fun z hz => by rw [← h2 z hz, hc z hz, rc_lc]
    have h4 : ∀ i, i ≠ k → c0 i = c i * u i := fun i hi => by rw [← CLHREAL.Alg.Tr_ne a hi c0, h3]
    have h5 : ∑ l, a k l * c0 l = ∑ l, a k l * (c l * u l) + a k k * (c0 k - c k * u k) := by
      have h6 : ∑ l, (a k l * c0 l - a k l * (c l * u l)) = a k k * c0 k - a k k * (c k * u k) :=
        Finset.sum_eq_single k (fun l _ hl => by rw [h4 l hl, sub_self]) (fun h => absurd (Finset.mem_univ k) h)
      rw [Finset.sum_sub_distrib] at h6
      linear_combination h6
    have h7 : a k k = rr k k := mul_right_cancel₀ (D.ne k) (D.real k k)
    have h8 : (1 + (rr k k : ℂ)) ≠ 0 := by exact_mod_cast D.inv k
    refine ⟨fun i => c i - if i = k then (∑ l, rr k l * c l) / (1 + rr k k) else 0, fun z hz => ?_⟩
    rw [hc0 z hz, rc_lc]
    congr 1
    funext i
    by_cases hi : i = k
    · subst hi
      have h6 := congrFun h3 i
      rw [CLHREAL.Alg.Tr_self, h5, sum_ph cs D, h7] at h6
      simp only [if_true]
      rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
      field_simp
      linear_combination h6
    · rw [h4 i hi]; simp [hi]

theorem RSm.congr {f g : (B → ℂ) → ℂ} (h : ∀ z ∈ Tb, f z = g z) : RSm M u p f ↔ RSm M u p g :=
  exists_congr fun c => forall₂_congr fun z hz => by rw [h z hz]

/-- **the continuation through `V + iC` keeps the real form** -/
theorem via_real (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (D : TDm cs χ m u p a rr) (n : ℕ) : ∀ {w : W}, cs.length w = n → ∀ {f g : (B → ℂ) → ℂ}, (∀ z ∈ Tb, IsSolm cs χ m f z) → (∀ z ∈ Tb, IsSolm cs χ m g z) →
    Viam cs χ m w f g → (RSm M u p f ↔ RSm M u p g) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw f g hf hg h
    by_cases h1 : w = 1
    · subst h1
      exact RSm.congr (via_uniq cs hf hg (via_one cs hM hf) h)
    · obtain ⟨k, hk⟩ := cs.exists_rightDescent_of_ne_one h1
      have hw' : w = (w * cs.simple k) * cs.simple k := by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
      have hlt : cs.length (w * cs.simple k) < cs.length ((w * cs.simple k) * cs.simple k) := by rw [← hw']; exact hk
      have hpos : σ (w * cs.simple k) (simpleRoot k) ∈ PR cs :=
        (mem_PR cs).2 ⟨F16.Glue.geometricRepresentation_mem_roots cs _ (F16.Glue.simpleRoot_mem_roots cs k), F16.Glue.nonneg_of_length_lt cs _ k hlt⟩
      obtain ⟨g₁, hg1, hv1⟩ := via_ex cs hM (w * cs.simple k) hf
      obtain ⟨g₂, hg2, ht2⟩ := turn_ex cs χ m (s := 1) (j := k) (Or.inl rfl) hM hg1
      have h3 := via_step cs hpos hg1 hg2 hv1 ht2
      rw [← hw'] at h3
      rw [ih _ (by rw [← hw]; exact hk) rfl hf hg1 hv1, turn_real cs hm hM hω E D hg1 hg2 ht2]
      exact RSm.congr (via_uniq cs hg2 hg h3 h)

/-- for a solution `G` on `V + iC` the condition "real on the cell of `w`" does not depend on `w` -/
theorem RU_iff (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (D : TDm cs χ m u p a rr) {G : (B → ℂ) → ℂ} (hG : ∀ z ∈ Up M, IsSolm cs χ m G z) (w w' : W)
    (h : ∃ c : B → ℝ, ∀ y ∈ Tb, wC cs w y ∈ Up M → G (wC cs w y) = rc u p c y) : ∃ c : B → ℝ, ∀ y ∈ Tb, wC cs w' y ∈ Up M → G (wC cs w' y) = rc u p c y := by
  obtain ⟨r, hr⟩ := rho_ex cs
  have h0 : ptt r r ∈ Up M := by
    have := ptt_Up cs hr 1 r
    rwa [inv_one, F16.Glue.geometricRepresentation_one_apply, wC_one] at this
  obtain ⟨f, hf, hfe⟩ := sol_ext cs χ m hM isOpen_tube convex_tube (noMirror_tube cs) isOpen_Up convex_Up (ptt_tube hr r) h0 hG
  have hv : ∀ w, ∃ g, (∀ z ∈ Tb, IsSolm cs χ m g z) ∧ Viam cs χ m w f g ∧ ∀ y ∈ Tb, wC cs w y ∈ Up M → g y = G (wC cs w y) := fun w => by
    obtain ⟨g, h3, h4⟩ := sol_ext cs χ m hM isOpen_tube convex_tube (noMirror_tube cs) (isOpen_pre cs w isOpen_Up) (convex_pre cs w convex_Up) (ptt_tube hr (σ w⁻¹ r)) (ptt_Up cs hr w r) (sol_pre cs χ m w hG)
    exact ⟨g, h3, ⟨G, hG, fun z hz hz' => (hfe z hz' hz).symm, fun z hz hz' => h4 z hz' hz⟩, fun z hz hz' => h4 z hz' hz⟩
  obtain ⟨g, hg, hgv, hge⟩ := hv w
  obtain ⟨g', hg', hgv', hge'⟩ := hv w'
  obtain ⟨c, hc⟩ := h
  have h5 : RSm M u p g := ⟨c, sol_eqOn cs χ m convex_tube hg (rc_sol cs E c) (isOpen_pre cs w isOpen_Up) (ptt_tube hr (σ w⁻¹ r)) (ptt_Up cs hr w r) (fun z hz hz' => by rw [hge z hz' hz, hc z hz' hz]) isOpen_tube⟩
  obtain ⟨c', hc'⟩ := (via_real cs hm hM hω E D _ rfl hf hg' hgv').1 ((via_real cs hm hM hω E D _ rfl hf hg hgv).2 h5)
  exact ⟨c', fun y hy hy' => by rw [← hge' y hy hy', hc' y hy]⟩

/-- **the real form does not depend on the tube**, on an open convex set `O` that is a product -/
theorem loc (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (D : TDm cs χ m u p a rr) {O : Set (B → ℂ)} (hO : IsOpen O) (hOc : Convex ℝ O)
    (hbox : ∀ x y x' y', ptt x y ∈ O → ptt x' y' ∈ O → ptt x y' ∈ O) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ O, IsSolm cs χ m f z) {g g' : W} {z₀ z₁ : B → ℂ} (h0 : z₀ ∈ O) (h0' : wC cs g z₀ ∈ Tb) (h1 : z₁ ∈ O) (h1' : wC cs g' z₁ ∈ Tb)
    (h : PrOm cs u p f O g) : PrOm cs u p f O g' := by
  obtain ⟨r, hr⟩ := rho_ex cs
  obtain ⟨x0, y0, rfl⟩ := ptt_surj z₀
  obtain ⟨x1, y1, rfl⟩ := ptt_surj z₁
  obtain ⟨ys, hys, k, hk⟩ : ∃ ys, ptt x0 ys ∈ O ∧ ∃ k : W, ∀ i, 0 < gf (simpleRoot i) (σ k ys) := by
    have t1 : Tendsto (fun t : ℝ => ptt x0 (y0 + t • r)) (𝓝[>] 0) (𝓝 (ptt x0 y0)) := by
      have h3 : Continuous fun t : ℝ => (ptt x0 y0 + (Complex.I * t) • cv r : B → ℂ) := by fun_prop
      have h4 := h3.tendsto 0
      simp only [Complex.ofReal_zero, mul_zero, zero_smul, add_zero] at h4
      refine (h4.mono_left nhdsWithin_le_nhds).congr fun t => ?_
      rw [ptt, ptt, cv_add, cv_smul, smul_add, smul_smul, add_assoc]
    obtain ⟨t, h3, h4⟩ := ((t1.eventually (hO.mem_nhds h0)).and (gen cs hr y0)).exists
    exact ⟨_, h3, h4⟩
  have p0 : ptt x0 ys ∈ O := hys
  have p1 : ptt x1 ys ∈ O := hbox _ _ _ _ h1 hys
  have u0 : ptt x0 ys ∈ pre cs k (Up M) := (ptt_Up_iff cs k _ _).2 hk
  have u1 : ptt x1 ys ∈ pre cs k (Up M) := (ptt_Up_iff cs k _ _).2 hk
  have q0 : wC cs g (ptt x0 ys) ∈ Tb := (ptt_tube_iff cs g _ _).2 ((ptt_tube_iff cs g _ _).1 h0')
  have q1 : wC cs g' (ptt x1 ys) ∈ Tb := (ptt_tube_iff cs g' _ _).2 ((ptt_tube_iff cs g' _ _).1 h1')
  have oU := isOpen_pre cs k (isOpen_Up (M := M))
  have cU := convex_pre cs k (convex_Up (M := M))
  obtain ⟨F, hF, hFe⟩ := sol_ext cs χ m hM oU cU (noM_pre cs k (noM_Up cs)) hO hOc u0 p0 hf
  have hG : ∀ z ∈ Up M, IsSolm cs χ m (fun z => F (wC cs k⁻¹ z)) z := fun z hz => sol_act cs χ m k⁻¹ (hF _ (by show wC cs k _ ∈ Up M; rw [wC_inv']; exact hz))
  have hkg : ∀ (l : W) (z : B → ℂ), wC cs (k * l⁻¹) (wC cs l z) = wC cs k z := fun l z => by rw [← wC_mul, inv_mul_cancel_right]
  have hkg' : ∀ (l : W) (y : B → ℂ), wC cs k⁻¹ (wC cs (k * l⁻¹) y) = wC cs l⁻¹ y := fun l y => by rw [← wC_mul, inv_mul_cancel_left]
  obtain ⟨c, hc⟩ := h
  have hop : ∀ l : W, IsOpen (pre cs l Tb) := fun l => isOpen_pre cs l isOpen_tube
  have hcp : ∀ l : W, Convex ℝ (pre cs l Tb) := fun l => convex_pre cs l convex_tube
  have e1 : Set.EqOn F (fun z => rc u p c (wC cs g z)) (pre cs k (Up M) ∩ pre cs g Tb) :=
    sol_eqOn cs χ m (cU.inter (hcp g)) (fun z hz => hF z hz.1) (fun z hz => sol_pre cs χ m g (rc_sol cs E c) z hz.2) hO ⟨u0, q0⟩ p0 (fun z hz hz' => by rw [hFe z hz hz'.1, hc z hz hz'.2]) (oU.inter (hop g))
  obtain ⟨c', hc'⟩ := RU_iff cs hm hM hω E D hG (k * g⁻¹) (k * g'⁻¹) ⟨c, fun y hy hy' => by
    have h3 : wC cs g⁻¹ y ∈ pre cs k (Up M) := by show wC cs k (wC cs g⁻¹ y) ∈ Up M; rw [← wC_mul]; exact hy'
    have h4 := e1 ⟨h3, by show wC cs g (wC cs g⁻¹ y) ∈ Tb; rw [wC_inv']; exact hy⟩
    simp only [wC_inv'] at h4
    show F (wC cs k⁻¹ (wC cs (k * g⁻¹) y)) = _
    rw [hkg', h4]⟩
  refine ⟨c', fun z hz hz' => ?_⟩
  refine sol_eqOn cs χ m (U := O ∩ pre cs g' Tb) (f := f) (g := fun z => rc u p c' (wC cs g' z)) (hOc.inter (hcp g')) (fun z hz => hf z hz.1) (fun z hz => sol_pre cs χ m g' (rc_sol cs E c') z hz.2) oU ⟨p1, q1⟩ u1
    (fun z hz hz' => ?_) (hO.inter (hop g')) ⟨hz, hz'⟩
  have h5 := hc' (wC cs g' z) hz'.2 (by rw [hkg]; exact hz)
  simp only [hkg, wC_inv] at h5
  rw [← hFe z hz'.1 hz, h5]

/-- the real form at the regular point `e`: the solutions `f` near `e` that are, on the part near `e` of one tube `g⁻¹(C + iV)` that comes near `e`, a real combination of the `q_i ∘ g` -/
def RFm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (u : B → ℂ) (p : B → (B → ℂ) → ℂ) (e : Reg cs) : Set ((B → ℂ) → ℂ) :=
  {f | IsSolm cs χ m f (vc cs e.1) ∧ ∃ g : W, (∃ᶠ z in 𝓝 (vc cs e.1), wC cs g z ∈ OBEDGE.tube M) ∧ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), wC cs g z ∈ OBEDGE.tube M → f z = rc u p c (wC cs g z)}

variable (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (D : TDm cs χ m u p a rr)

include hm hM hω E D

/-- from the germ to the box -/
theorem RF_out {O : Set (B → ℂ)} (hO : IsOpen O) (hOc : Convex ℝ O) (hbox : ∀ x y x' y', ptt x y ∈ O → ptt x' y' ∈ O → ptt x y' ∈ O) {F : (B → ℂ) → ℂ} (hF : ∀ z ∈ O, IsSolm cs χ m F z) {g₀ : W} {z₀ : B → ℂ} (h0 : z₀ ∈ O)
    (h0' : wC cs g₀ z₀ ∈ Tb) {e : Reg cs} (he : vc cs e.1 ∈ O) {f : (B → ℂ) → ℂ} (hf : f ∈ RFm cs χ m u p e) (hFf : F =ᶠ[𝓝 (vc cs e.1)] f) : PrOm cs u p F O g₀ := by
  obtain ⟨-, g, hg, c, hc⟩ := hf
  obtain ⟨V, hV, hVo, hVe⟩ := eventually_nhds_iff.1 (hFf.and hc)
  obtain ⟨z₁, h1, h2, h3⟩ := (hg.and_eventually ((hVo.eventually_mem hVe).and (hO.eventually_mem he))).exists
  refine loc cs hm hM hω E D hO hOc hbox hF h3 h1 h0 h0' ⟨c, fun z hz hz' => ?_⟩
  exact sol_eqOn cs χ m (U := O ∩ pre cs g Tb) (g := fun z => rc u p c (wC cs g z)) (hOc.inter (convex_pre cs g convex_tube)) (fun z hz => hF z hz.1) (fun z hz => sol_pre cs χ m g (rc_sol cs E c) z hz.2) hVo ⟨h3, h1⟩ h2
    (fun z hz hz' => by rw [(hV z hz).1]; exact (hV z hz).2 hz'.2) (hO.inter (isOpen_pre cs g isOpen_tube)) ⟨hz, hz'⟩

/-- from the box to the germ -/
theorem RF_in {O : Set (B → ℂ)} (hO : IsOpen O) (hOc : Convex ℝ O) (hbox : ∀ x y x' y', ptt x y ∈ O → ptt x' y' ∈ O → ptt x y' ∈ O) {F : (B → ℂ) → ℂ} (hF : ∀ z ∈ O, IsSolm cs χ m F z) {g₀ : W} {z₀ : B → ℂ} (h0 : z₀ ∈ O)
    (h0' : wC cs g₀ z₀ ∈ Tb) {e : Reg cs} (he : vc cs e.1 ∈ O) {f : (B → ℂ) → ℂ} (h : PrOm cs u p F O g₀) (hFf : F =ᶠ[𝓝 (vc cs e.1)] f) : f ∈ RFm cs χ m u p e := by
  obtain ⟨g, hg⟩ := ex_g cs (vc cs e.1)
  obtain ⟨z₁, h1, h2⟩ := (hg.and_eventually (hO.eventually_mem he)).exists
  obtain ⟨c, hc⟩ := loc cs hm hM hω E D hO hOc hbox hF h0 h0' h2 h1 h
  refine ⟨SOLM.isSol_congr cs χ m hFf (hF _ he), g, hg, c, ?_⟩
  filter_upwards [hFf, hO.mem_nhds he] with z h3 h4 h5
  rw [← h3]; exact hc z h4 h5

/-- the frame on a box -/
theorem box_frame {O : Set (B → ℂ)} (hO : IsOpen O) (hOc : Convex ℝ O) (hN : CLSOL.NoMirror cs O) {g₀ : W} {z₀ : B → ℂ} (h0 : z₀ ∈ O) (h0' : wC cs g₀ z₀ ∈ Tb) : ∃ Q : (B → ℂ) → B → ℂ, (∀ i, ∀ z ∈ O, IsSolm cs χ m (fun z => Q z i) z) ∧
    (∀ c : B → ℝ, ∀ z ∈ O, wC cs g₀ z ∈ Tb → ∑ i, (c i : ℂ) * Q z i = rc u p c (wC cs g₀ z)) ∧ ∀ e ∈ O, (fderiv ℂ Q e).IsInvertible := by
  have oT := isOpen_pre cs g₀ (isOpen_tube (M := M))
  have cT := convex_pre cs g₀ (convex_tube (M := M))
  have hone : ∀ i z, rc u p (Pi.single i 1) z = qq u p i z := fun i z => by
    unfold rc
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]; simp
  choose Q hQ hQe using fun i => sol_ext cs χ m hM hO hOc hN oT cT h0 h0' (sol_pre cs χ m g₀ (rc_sol cs E (Pi.single i 1)))
  have hsum : ∀ c : B → ℂ, ∀ z ∈ O, wC cs g₀ z ∈ Tb → ∑ i, c i * Q i z = ∑ i, c i * qq u p i (wC cs g₀ z) := fun c z hz hz' => Finset.sum_congr rfl fun i _ => by rw [hQe i z hz' hz, hone]
  have hspan : ∀ f : (B → ℂ) → ℂ, (∀ z ∈ O, IsSolm cs χ m f z) → ∃ c : B → ℂ, ∀ z ∈ O, f z = ∑ i, c i * Q i z := fun f hf => by
    have k1 : wC cs g₀ z₀ ∈ pre cs g₀⁻¹ O := by show wC cs g₀⁻¹ (wC cs g₀ z₀) ∈ O; rw [wC_inv]; exact h0
    obtain ⟨h, h1, h2⟩ := sol_ext cs χ m hM isOpen_tube convex_tube (noMirror_tube cs) (isOpen_pre cs g₀⁻¹ hO) (convex_pre cs g₀⁻¹ hOc) h0' k1 (sol_pre cs χ m g₀⁻¹ hf)
    obtain ⟨c0, hc0⟩ := lc_ex cs hm hM hω E h1
    refine ⟨fun i => c0 i / u i, ?_⟩
    refine sol_eqOn cs χ m hOc hf (fun z hz => sol_sum cs χ m Finset.univ (fun i => hQ i z hz) _) oT h0 h0' (fun z hz hz' => ?_) hO
    have h3 := h2 (wC cs g₀ z) (by show wC cs g₀⁻¹ (wC cs g₀ z) ∈ O; rw [wC_inv]; exact hz') hz
    simp only [wC_inv] at h3
    rw [hsum _ z hz' hz, ← h3, hc0 _ hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 := D.ne i
    show c0 i * p i _ = c0 i / u i * (u i * p i _)
    field_simp
  refine ⟨fun z i => Q i z, hQ, fun c z hz hz' => hsum (fun i => c i) z hz hz', fun e he => ?_⟩
  have h1 : Function.Injective (fderiv ℂ (fun z i => Q i z) e) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h2 : ∀ i, fderiv ℂ (Q i) e w = 0 := fun i => by
      rw [← fd_coord (G := fun z i => Q i z) (fun i => (hQ i e he).1.differentiableAt) w i, hw]; rfl
    funext i
    obtain ⟨f, hf, hfd⟩ := SOLM.exist_sol cs χ m hM hO hOc hN he (ContinuousLinearMap.proj i)
    obtain ⟨c, hc⟩ := hspan f hf
    have h3 : f =ᶠ[𝓝 e] fun z => ∑ i, c i * Q i z := by filter_upwards [hO.mem_nhds he] with z hz using hc z hz
    have h4 : HasFDerivAt (fun z => ∑ i, c i * Q i z) (∑ i, c i • fderiv ℂ (Q i) e) e := HasFDerivAt.fun_sum fun i _ => (hQ i e he).1.differentiableAt.hasFDerivAt.const_mul (c i)
    have h5 : fderiv ℂ f e w = 0 := by
      rw [h3.fderiv_eq, h4.fderiv, sum_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_apply, h2, smul_zero]
    rw [hfd] at h5; exact h5
  let eq := (LinearEquiv.ofInjectiveEndo (fderiv ℂ (fun z i => Q i z) e).toLinearMap h1).toContinuousLinearEquiv
  exact ⟨eq, ContinuousLinearMap.ext fun w => rfl⟩

/-- **HALF (e)** -/
theorem real_form : IsRealFormm cs χ m (RFm cs χ m u p) ∧
    ∀ e : Reg cs, vc cs e.1 ∈ Tb → ∀ f, f ∈ RFm cs χ m u p e ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * qq u p i z := by
  refine ⟨⟨fun e => ?_, fun w e f f' hf hff' => ?_⟩, fun e he f => ?_⟩
  · obtain ⟨r, hr, hrs⟩ := ex_Bx (reg_nhds cs e)
    set O := Bx (vc cs e.1) r with hOd
    have hO := isOpen_Bx (vc cs e.1) r
    have hOc := convex_Bx (vc cs e.1) r
    have hN : CLSOL.NoMirror cs O := (noM_iff cs).2 fun z hz => hrs hz
    have heO : vc cs e.1 ∈ O := mem_Bx _ hr
    obtain ⟨g₀, hg₀⟩ := ex_g cs (vc cs e.1)
    obtain ⟨z₀, h0', h0⟩ := (hg₀.and_eventually (hO.eventually_mem heO)).exists
    obtain ⟨Q, hQ, hQs, hQi⟩ := box_frame cs hm hM hω E D hO hOc hN h0 h0'
    refine ⟨Q, ⟨fun i => hQ i _ heO, hQi _ heO⟩, ?_⟩
    have hc : Continuous fun e' : Reg cs => vc cs e'.1 := (vcH cs).continuous.comp continuous_subtype_val
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hO.mem_nhds heO)] with e' he' f
    have he'' : vc cs e'.1 ∈ O := he'
    constructor
    · intro hf
      obtain ⟨F, ⟨hF, hFf⟩, -⟩ := SOLM.germ_ex cs χ m hM hO hOc hN he'' hf.1
      obtain ⟨c, hc⟩ := RF_out cs hm hM hω E D hO hOc (box_Bx _ _) hF.1 h0 h0' he'' hf hFf
      have h1 := sol_eqOn cs χ m hOc hF.1 (fun z hz => sol_sum cs χ m Finset.univ (fun i => hQ i z hz) fun i => (c i : ℂ)) (isOpen_pre cs g₀ isOpen_tube) h0 h0' (fun z hz hz' => by rw [hc z hz' hz, hQs c z hz' hz]) hO
      refine ⟨c, ?_⟩
      filter_upwards [hFf, hO.mem_nhds he''] with z h2 h3
      rw [← h2]; exact h1 h3
    · rintro ⟨c, hc⟩
      exact RF_in cs hm hM hω E D hO hOc (box_Bx _ _) (F := fun z => ∑ i, (c i : ℂ) * Q z i) (fun z hz => sol_sum cs χ m Finset.univ (fun i => hQ i z hz) fun i => (c i : ℂ)) h0 h0' he'' ⟨c, hQs c⟩ (by
        filter_upwards [hc] with z hz using hz.symm)
  · obtain ⟨h1, g, hg, c, hc⟩ := hf
    have hve : vc cs (w • e : Reg cs).1 = wC cs w (vc cs e.1) := (wC_vc cs w e.1).symm
    rw [hve] at h1 hg hc
    have t1 : Tendsto (wC cs w) (𝓝 (vc cs e.1)) (𝓝 (wC cs w (vc cs e.1))) := (wC cs w).continuous.tendsto _
    have t2 : Tendsto (wC cs w⁻¹) (𝓝 (wC cs w (vc cs e.1))) (𝓝 (vc cs e.1)) := by
      have := (wC cs w⁻¹).continuous.tendsto (wC cs w (vc cs e.1))
      rwa [wC_inv] at this
    have h2 : ∀ᶠ z in 𝓝 (vc cs e.1), f' z = f (wC cs w z) := by
      have t3 : Tendsto (vcH cs).symm (𝓝 (vc cs e.1)) (𝓝 e.1) := by
        have := (vcH cs).symm.continuous.tendsto (vcH cs e.1)
        rwa [Homeomorph.symm_apply_apply] at this
      filter_upwards [t3.eventually hff'] with z hz
      have h3 : vc cs ((vcH cs).symm z) = z := (vcH cs).apply_symm_apply z
      rw [← wC_vc, h3] at hz; exact hz
    refine ⟨SOLM.isSol_congr cs χ m (h2.mono fun z hz => hz.symm) (sol_act cs χ m w h1), g * w, ?_, c, ?_⟩
    · refine t2.frequently (hg.mono fun z hz => ?_)
      rwa [← wC_mul, mul_assoc, mul_inv_cancel, mul_one]
    · filter_upwards [h2, t1.eventually hc] with z h3 h4 h5
      rw [wC_mul] at h5 ⊢
      rw [h3]; exact h4 h5
  · obtain ⟨r, hr, hrs⟩ := ex_Bx (isOpen_tube.mem_nhds he)
    set O := Bx (vc cs e.1) r with hOd
    have hO := isOpen_Bx (vc cs e.1) r
    have hOc := convex_Bx (vc cs e.1) r
    have hN : CLSOL.NoMirror cs O := fun z hz => noMirror_tube cs z (hrs hz)
    have heO : vc cs e.1 ∈ O := mem_Bx _ hr
    have h1 : wC cs 1 (vc cs e.1) ∈ Tb := by rw [wC_one]; exact he
    constructor
    · intro hf
      obtain ⟨F, ⟨hF, hFf⟩, -⟩ := SOLM.germ_ex cs χ m hM hO hOc hN heO hf.1
      obtain ⟨c, hc⟩ := RF_out cs hm hM hω E D hO hOc (box_Bx _ _) hF.1 heO h1 heO hf hFf
      refine ⟨c, ?_⟩
      filter_upwards [hFf, hO.mem_nhds heO] with z h2 h3
      have h4 := hc z h3 (by rw [wC_one]; exact hrs h3)
      rw [wC_one] at h4
      rw [← h2]; exact h4
    · rintro ⟨c, hc⟩
      exact RF_in cs hm hM hω E D hO hOc (box_Bx _ _) (F := rc u p c) (fun z hz => rc_sol cs E c z (hrs hz)) heO h1 heO ⟨c, fun z _ _ => by rw [wC_one]⟩ (by
        filter_upwards [hc] with z hz using hz.symm)

end Rea

theorem ex_model' {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) (hM : IsIrreducible M)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : ORTHM.IsEdgeBasism cs χ m ω p) : ∃ q, EBm cs χ m ω p q := by
  obtain ⟨p', q, E⟩ := EBm.ex cs hm hM χ hω
  have h1 : ∀ j, ∀ z ∈ closure (OBEDGE.tube M), p j z = p' j z := fun j z hz => by
    have h2 := expand cs χ m hm hM hω E.bv (E.edge cs hω) (hp.1 j) z hz
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [hp.2, ite_eq_right hi, zero_mul]) (fun h => absurd (Finset.mem_univ j) h), hp.2, ite_eq_left rfl, one_mul] at h2
    exact h2
  exact ⟨q, ⟨hp.1, E.rs, E.val, fun j x hx => by rw [h1 j _ (re2c_cl cs χ hM hx)]; exact E.re j x hx, E.wall, E.pos⟩⟩

end HREALM
