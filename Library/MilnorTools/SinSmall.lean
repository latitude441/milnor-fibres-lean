/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PlanOddOfOne
public import Library.MilnorTools.PerOfHol
public import Library.MilnorTools.CritChain

@[expose] public section

/-!
# The star at a vertex, from a vertex chart

HAND PROOF. A vertex chart `Θ` is a local homeomorphism near the ray of a vertex `v` in which the coordinates of the period map are flat. The file makes from it one map for each cluster `D` that contains `v` (`star_v`), and shows that these maps agree at the walls.
(1) Stars. `SU P A a z w` says that `z` is in the star of the facet `A` and has the complex coordinates `w` in the list `a` of the vertices. Such a `z` is unique, and there is a continuous inverse `J` on the set of all `w` with `Re w ≥ 0` (`J_ex`, `SU_uniq`). The turned star is the star of the dual system; `tn` exchanges the real and the imaginary part.
(2) Key lemma (`key0`, `key`). Let `(A, B)` be linked with the matrix `σ N`, `σ = ±1`, and let `w = N u`. If `Re w ≥ 0` and `σ Im u ≥ 0`, one point `z` has the coordinates `w` at `A` and `u` at the turned star of `B`. The point is `∑ Re(w_i) ρ_1(a_i) + ∑ σ Im(u_j) ρ_2(b_j)`; the two relations `G H = 1` and `H G = 1` give the other parts.
(3) Frames (`fr_star`, `fr_dual`). Near a point of a star the coordinates are a frame at the image under `Θ`, with members in the real structure. So the value of the chart is a flat map in the coordinates of a star and in those of a turned star (`flm_star`, `flm_dual`).
(4) Linked pairs of a wall. For a flip of labels, all at one time and to labels at most `h` later, the two facets are linked with the matrix of the flip (`FL_flip`). A wall between two clusters and a change of joints are such flips (`wall_FL`, `joint_FL`). By (2) the coordinates before and after the flip belong to one point (`rel_next`, `rel_prev`).
(5) Independence. Two facets over `D` with the vertex `v` differ by an element of `W` that fixes the vertex ray (`FA_ind`). The coordinates do not see `W` (`tr_W`) and the chart is invariant (`Th_inv`), so the value `Va`, `Vb` depends only on the cluster and the coordinates.
(6) `star_v`: there is one radius for all facets (`rad_abs`, `radA`, `radB`), because there are finitely many. In the three small sectors at the ray (near 1, and near the two sides of it after a small rotation, `re_ro`, `im_ro`) the map `Γ D` is the value of the chart. By (4) and (5) the maps agree at the walls and at the joints.
`unitProof_STAR` uses this at each vertex, for each level `m ≥ 2`; `star_odd` is the case of odd `m`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HOLM
end HOLM

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

section

namespace STARM

open FLATCHARTS Topology Filter

section Abs

variable {X E I : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} [Fintype I] [DecidableEq I]

/-- a list of the members of `A` -/
def Lst (A : Finset X) (a : I → X) : Prop := Function.Injective a ∧ ∀ v, v ∈ A ↔ ∃ i, a i = v

theorem Lst.mem {A : Finset X} {a : I → X} (h : Lst A a) (i : I) : a i ∈ A := (h.2 _).2 ⟨i, rfl⟩

theorem Lst.sum {A : Finset X} {a : I → X} (h : Lst A a) {N : Type} [AddCommMonoid N] (f : X → N) : ∑ v ∈ A, f v = ∑ i, f (a i) := by
  classical
  have e : A = Finset.univ.image a := by ext v; rw [h.2 v]; simp
  rw [e, Finset.sum_image fun i _ j _ e => h.1 e]

/-- `z` is in the star of `A`, with the coordinates `w` in the list `a` -/
def SU (P : PM X E) (A : Finset X) (a : I → X) (z : E) (w : I → ℂ) : Prop := (∃ B, P.At z A B) ∧ ∀ i, P.psi z (a i) = (w i).re ∧ P.im A z (a i) = (w i).im

/-- the coordinates of the turned star -/
def tn (σ : ℝ) (u : I → ℂ) : I → ℂ := fun i => ⟨σ * (u i).im, σ * (u i).re⟩

theorem tn_cont (σ : ℝ) : Continuous (tn σ : (I → ℂ) → I → ℂ) := by
  have h : (tn σ : (I → ℂ) → I → ℂ) = fun u i => ((σ * (u i).im : ℝ) : ℂ) + ((σ * (u i).re : ℝ) : ℂ) * Complex.I := by
    funext u i; apply Complex.ext <;> simp [tn]
  rw [h]; fun_prop

/-- the value of the list `a` on a function that is given by the list -/
noncomputable def ex (a : I → X) (p : I → ℝ) (v : X) : ℝ := ∑ i, if a i = v then p i else 0

theorem ex_at {a : I → X} (h : Function.Injective a) (p : I → ℝ) (i : I) : ex a p (a i) = p i := by
  unfold ex; rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun e => hj (h e)) (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl]

theorem ex_off {A : Finset X} {a : I → X} (h : Lst A a) (p : I → ℝ) {v : X} (hv : v ∉ A) : ex a p v = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hv ((h.2 v).2 ⟨i, e⟩)

theorem ex_nn (a : I → X) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (v : X) : 0 ≤ ex a p v := Finset.sum_nonneg fun i _ => by split_ifs; exacts [hp i, le_rfl]

/-- the point with given coordinates in the cone of a linked pair -/
theorem pt_ex {A B : Finset X} {a b : I → X} (h : P.lk A B) (ha : Lst A a) (hb : Lst B b) {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ∃ z, P.At z A B ∧ (∀ i, P.psi z (a i) = p i) ∧ ∀ i, P.phi z (b i) = q i := by
  obtain ⟨h1, h2⟩ := P.uni h (ex a p) (ex b q) (ex_nn a hp) (ex_nn b hq) (fun v hv => ex_off ha p hv) (fun v hv => ex_off hb q hv) _ rfl
  refine ⟨∑ v ∈ A, ex a p v • P.r1 v + ∑ v ∈ B, ex b q v • P.r2 v, ⟨h, fun v hv => ?_, fun v hv => ?_⟩, fun i => ?_, fun i => ?_⟩
  · rw [h1]; exact ex_off ha p hv
  · rw [h2]; exact ex_off hb q hv
  · rw [h1]; exact ex_at ha.1 p i
  · rw [h2]; exact ex_at hb.1 q i

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

include c1 c2 in
/-- the inverse of the chart of the star -/
theorem J_ex {A : Finset X} (hA : A ∈ P.F) {a : I → X} (ha : Lst A a) :
    ∃ J : (I → ℂ) → E, Continuous J ∧ (∀ w, (∀ i, 0 ≤ (w i).re) → SU P A a (J w) w) ∧ ∀ z w, SU P A a z w → J w = z := by
  classical
  obtain ⟨j, κ, j1, -, j2, j3⟩ := COVA.jexc (P := P) c1 c2 hA
  have hi : ∀ v : A, ∃ i, a i = v := fun v => (ha.2 v).1 v.2
  choose ix hix using hi
  have hix' : ∀ i, ix ⟨a i, ha.mem i⟩ = i := fun i => ha.1 (hix _)
  refine ⟨fun w => j (fun v => (w (ix v)).re, fun v => (w (ix v)).im), ?_, fun w hw => ?_, fun z w h => ?_⟩
  · refine j1.comp (.prodMk ?_ ?_)
    · exact continuous_pi fun v => Complex.continuous_re.comp (continuous_apply _)
    · exact continuous_pi fun v => Complex.continuous_im.comp (continuous_apply _)
  · obtain ⟨h1, h2, -⟩ := j2 (fun v => (w (ix v)).re, fun v => (w (ix v)).im) fun v => hw _
    refine ⟨h1, fun i => ⟨?_, ?_⟩⟩
    · have := congrFun (congrArg Prod.fst h2) ⟨a i, ha.mem i⟩
      simpa [COVA.Q, hix'] using this
    · have := congrFun (congrArg Prod.snd h2) ⟨a i, ha.mem i⟩
      simpa [COVA.Q, hix'] using this
  · obtain ⟨⟨B, hB⟩, h⟩ := h
    have e : COVA.Q P A z = (fun v => (w (ix v)).re, fun v => (w (ix v)).im) := by
      refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
      · show P.psi z v = (w (ix v)).re; rw [← (h (ix v)).1, hix]
      · show P.im A z v = (w (ix v)).im; rw [← (h (ix v)).2, hix]
    show j _ = z
    rw [← e]; exact j3 z B hB

include c1 c2 in
theorem SU_uniq {A : Finset X} (hA : A ∈ P.F) {a : I → X} (ha : Lst A a) {z z' : E} {w : I → ℂ} (h : SU P A a z w) (h' : SU P A a z' w) : z = z' := by
  obtain ⟨J, -, -, h3⟩ := J_ex c1 c2 hA ha
  rw [← h3 z w h, h3 z' w h']

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
/-- for a linked pair `(A, B)` with the matrix `g A a_i b_j = σ N_ij`: the coordinates `w = N u` at `A` and `u` at the turned star of `B` -/
theorem key0 {A B : Finset X} {a b : I → X} (h : P.lk A B) (ha : Lst A a) (hb : Lst B b) {σ : ℝ} (hσ : σ * σ = 1) {N : I → I → ℝ} (hN : ∀ i j, P.g A (a i) (b j) = σ * N i j)
    {w u : I → ℂ} (hw : ∀ i, w i = ∑ j, (N i j : ℂ) * u j) (h1 : ∀ i, 0 ≤ (w i).re) (h2 : ∀ i, 0 ≤ σ * (u i).im) : ∃ z, P.At z A B ∧ SU P A a z w ∧ SU P.dual B b z (tn σ u) := by
  obtain ⟨z, hz, z1, z2⟩ := pt_ex (P := P) h ha hb h1 h2
  have wr : ∀ i, (w i).re = ∑ j, N i j * (u j).re := fun i => by rw [hw]; simp
  have wi : ∀ i, (w i).im = ∑ j, N i j * (u j).im := fun i => by rw [hw]; simp
  refine ⟨z, hz, ⟨⟨B, hz⟩, fun i => ⟨z1 i, ?_⟩⟩, ⟨⟨A, (PM.At_dual P).2 hz⟩, fun j => ⟨z2 j, ?_⟩⟩⟩
  · rw [PM.im_eq hz, hb.sum, wi]
    exact Finset.sum_congr rfl fun j _ => by rw [hN, z2, show σ * N i j * (σ * (u j).im) = σ * σ * (N i j * (u j).im) by ring, hσ, one_mul]
  · show P.dual.im B z (b j) = σ * (u j).re
    rw [PM.re_dual, PM.re_eq hz, ha.sum]
    have e : ∀ i, P.h B (b j) (a i) * P.psi z (a i) = ∑ k, σ * (P.h B (b j) (a i) * P.g A (a i) (b k)) * (u k).re := fun i => by
      rw [z1, wr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hN, show σ * (P.h B (b j) (a i) * (σ * N i k)) * (u k).re = σ * σ * (P.h B (b j) (a i) * (N i k * (u k).re)) by ring, hσ, one_mul]
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
    have e2 : ∀ k, ∑ i, σ * (P.h B (b j) (a i) * P.g A (a i) (b k)) * (u k).re = if j = k then σ * (u k).re else 0 := fun k => by
      have := P.HG h (b j) (hb.mem j) (b k) (hb.mem k)
      rw [ha.sum] at this
      rw [← Finset.sum_mul, ← Finset.mul_sum, this]
      by_cases hjk : j = k
      · simp [hjk]
      · rw [ite_eq_right fun e => hjk (hb.1 e), ite_eq_right hjk]; ring
    rw [Finset.sum_congr rfl fun k _ => e2 k]; simp

include c1 c2 in
/-- **KEY LEMMA** -/
theorem key {A B : Finset X} {a b : I → X} (h : P.lk A B) (ha : Lst A a) (hb : Lst B b) {σ : ℝ} (hσ : σ * σ = 1) {N : I → I → ℝ} (hN : ∀ i j, P.g A (a i) (b j) = σ * N i j)
    {w u : I → ℂ} (hw : ∀ i, w i = ∑ j, (N i j : ℂ) * u j) (h2 : ∀ i, 0 ≤ σ * (u i).im) {z : E} (hz : SU P A a z w) : SU P.dual B b z (tn σ u) := by
  obtain ⟨z', -, h3, h4⟩ := key0 h ha hb hσ hN hw (fun i => by rw [← (hz.2 i).1]; exact P.psi0 z _) h2
  rw [SU_uniq c1 c2 (P.lkF h).1 ha hz h3]; exact h4

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
/-- from a point along a ray of the second copy -/
theorem ray2 {A B : Finset X} {z : E} (h : P.At z A B) {b : X} (hb : b ∈ B) {t : ℝ} (ht : 0 ≤ t) :
    P.At (z + t • P.r2 b) A B ∧ (∀ v, P.psi (z + t • P.r2 b) v = P.psi z v) ∧ ∀ C v, P.im C (z + t • P.r2 b) v = P.im C z v + t * P.g C v b := by
  classical
  let q : X → ℝ := fun v => P.phi z v + if v = b then t else 0
  have hq : ∀ v, 0 ≤ q v := fun v => add_nonneg (P.phi0 z v) (by split_ifs; exacts [ht, le_rfl])
  have hq0 : ∀ v, v ∉ B → q v = 0 := fun v hv => by simp only [q]; rw [h.2.2 v hv, ite_eq_right (fun e : v = b => hv (by rw [e]; exact hb)), add_zero]
  have e : z + t • P.r2 b = ∑ v ∈ A, P.psi z v • P.r1 v + ∑ v ∈ B, q v • P.r2 v := by
    conv_lhs => rw [h.eq]
    simp only [q, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', hb, ite_true]
    abel
  obtain ⟨h1, h2⟩ := P.uni h.1 (P.psi z) q (P.psi0 z) hq h.2.1 hq0 _ e
  have hA : P.At (z + t • P.r2 b) A B := ⟨h.1, fun v hv => by rw [h1]; exact h.2.1 v hv, fun v hv => by rw [h2]; exact hq0 v hv⟩
  refine ⟨hA, fun v => by rw [h1], fun C v => ?_⟩
  rw [PM.im_eq hA, PM.im_eq h, h2]
  simp only [q, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', hb, ite_true]
  ring

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
theorem lkg {A B : Finset X} {a b : I → X} (h : P.lk A B) (ha : Lst A a) (hb : Lst B b) (i k : I) : ∑ j, P.g A (a i) (b j) * P.h B (b j) (a k) = if i = k then 1 else 0 := by
  have := P.GH h (a i) (ha.mem i) (a k) (ha.mem k)
  rw [hb.sum] at this; rw [this]; by_cases hik : i = k
  · simp [hik]
  · rw [ite_eq_right fun e => hik (ha.1 e), ite_eq_right hik]

end Abs

end STARM

end

section

namespace STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open ORTHM (IsFramem TFramem)

open HREALM (IsRealFormm)

open CLMAXI (rv_emb ev_iff)

open COVERM (TV TV_ap reg_off sm_TV)

open ODDPLAN (VChart vray)

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- a frame with members in `R` spans `R` over the reals -/
theorem span_R (hR : IsRealFormm cs χ m R) {e : Reg cs} {g : (B → ℂ) → B → ℂ} (hg : IsFramem cs χ m g e) (hr : ∀ i, (fun z => g z i) ∈ R e) {φ : (B → ℂ) → ℂ} (hφ : φ ∈ R e) :
    ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), φ z = ∑ i, (c i : ℂ) * g z i := by
  obtain ⟨q, -, hqn⟩ := FLOWM.frame_nhds cs hR e
  obtain ⟨-, -, h3⟩ := hqn.self_of_nhds
  choose D hD using fun i => (h3 _).1 (hr i)
  have hu : IsUnit (Matrix.of D) := by
    refine COVERM.frame_unit χ (q := q) hg ?_
    filter_upwards [eventually_all.2 hD] with z hz
    funext i; rw [hz i]; simp [Matrix.mulVec, dotProduct]
  obtain ⟨d, hd⟩ := (h3 φ).1 hφ
  obtain ⟨D', hD'⟩ := hu.exists_left_inv
  refine ⟨Matrix.vecMul d D', ?_⟩
  filter_upwards [hd, eventually_all.2 hD] with z h1 h2
  have e1 : Matrix.vecMul (Matrix.vecMul d D') (Matrix.of D) = d := by rw [Matrix.vecMul_vecMul, hD', Matrix.vecMul_one]
  rw [h1]
  conv_lhs => rw [← e1]
  simp only [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.vecMul (Matrix.vecMul d D') (Matrix.of D) j = ∑ i, Matrix.vecMul d D' i * D i j from rfl, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

variable (hM : IsIrreducible M) (χ) (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

include hM hst hm2 in
/-- a point of the star of `A` has the flat coordinates of `A` (the converse of `HOLREGM.flat_qt`) -/
theorem flatCo {A : Finset Cl} {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B} (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x)
    {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : z ∈ Stc χ st m A) : FlatCo cs χ st m C y (A : Set Cl) x (toVC cs z) fun i => QU χ st m A z (cl χ st m (x i) (y (x i))) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A', hl, hzt⟩ := hz
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst hl.2.1
  obtain ⟨x', hx'⟩ := enu_ex hM χ hm hst hB.clu
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  have h2 := flat2 hM χ hm2 hst
  obtain ⟨-, -, p3, p4, -⟩ := h2.2.2.1 A A' hl z hzt
  obtain ⟨A1, A1', -, q1, q2, -⟩ := (h2.1 z).1
  refine ⟨D, y', f', A', x', G, fun i => psiV χ st m z (cl χ st m (x i) (y (x i))), fun j => phiV χ st m z (cl χ st m (x' j) (y' (x' j))), hB, hl.2.2, hx', hG, fun _ => q1 _, fun _ => q2 _, ?_, ?_⟩
  · rw [LinearEquiv.symm_apply_apply]
    refine p3.trans ?_
    rw [sum_A hM χ hst hA hx, sum_A hM χ hst hB hx']
    rfl
  · funext i
    have hi : cl χ st m (x i) (y (x i)) ∈ A := by
      have h3 := vert_rng hM χ hst hA hx
      exact Finset.mem_coe.1 (h3 ▸ Set.mem_range_self i)
    have hD : ∀ b ∈ D, FUSSPL.IsPl χ b := hB.clu.1.pl
    refine (p4 _ hi).trans ?_
    rw [sum_A hM χ hst hB hx']
    show _ = ((_ : ℝ) : ℂ) + ((_ : ℝ) : ℂ) * Complex.I
    rw [mul_comm Complex.I, Matrix.mulVec, dotProduct, Complex.ofReal_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gV_lif hM χ hm hst hA hG hD (hx.1 i) (hx'.1 j) (y' (x' j)), Complex.ofReal_mul]
    rfl

/-- the list of the vertices of a facet -/
def vt (χ : Bicolouring cs) (st : B → B) (m : ℕ) (x : B → ℤ × B) (y : ℤ × B → B →₀ ℝ) (i : B) : Cl := cl χ st m (x i) (y (x i))

include hM hst in
theorem lst_vt {A : Finset Cl} {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B} (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x) : Lst A (vt χ st m x y) :=
  ⟨vert_inj hM χ hst hA hx, fun v => by rw [← Finset.mem_coe, vert_rng hM χ hst hA hx]; rfl⟩

variable {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)}

include hM hst hm2 in
/-- the coordinates of a facet near a point of its star are a frame at the image -/
theorem fr_star (hV : VChart cs χ st m R Hb v Θ) {A : Finset Cl} {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B} (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x)
    {z₀ : (B →₀ ℝ) × (B →₀ ℝ)} (hz : toVC cs z₀ ∈ Θ.source) (h : Θ (toVC cs z₀) ∈ Reg cs) {A' : Finset Cl} (hat : (PP).At z₀ A A') :
    ∃ g, IsFramem cs χ m g ⟨_, h⟩ ∧ (∀ i, (fun z => g z i) ∈ R ⟨_, h⟩) ∧ ∀ᶠ z in 𝓝 z₀, ∀ A'', (PP).At z A A'' → ∀ i, (((PP).psi z (vt χ st m x y i) : ℝ) : ℂ) + Complex.I * ((PP).im A z (vt χ st m x y i) : ℝ) = g (vc cs (Θ (toVC cs z))) i := by
  have hS : ∀ z A'', (PP).At z A A'' → z ∈ Stc χ st m A := fun z A'' h => by rw [Stc_eq hM χ hm2 hst]; exact ⟨A'', h⟩
  obtain ⟨g, g1, g2, g3⟩ := hV.flat _ hz h C y f A x hA hx ⟨_, flatCo χ hM hm2 hst hA hx (hS _ _ hat)⟩
  refine ⟨g, g1, g2, ?_⟩
  have ht : Tendsto (toVC cs) (𝓝 z₀) (𝓝 (toVC cs z₀)) := (TV cs).continuous.tendsto z₀
  filter_upwards [ht.eventually g3] with z h3 A'' h4 i
  have := congrFun (h3 _ (flatCo χ hM hm2 hst hA hx (hS _ _ h4))) i
  rw [← this]
  show _ = QU χ st m A z (vt χ st m x y i)
  rw [QU_eq hM χ hm2 hst]; rfl

end Conc

end STARM

end

section

namespace STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open ORTHM (IsFramem TFramem)

open HREALM (IsRealFormm)

open CLMAXI (rv_emb ev_iff)

open COVERM (TV TV_ap reg_off sm_TV)

open ODDPLAN (VChart vray)

theorem lkh {X E I : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} [Fintype I] [DecidableEq I] {A B : Finset X} {a b : I → X} (h : P.lk A B) (ha : Lst A a) (hb : Lst B b) (j l : I) :
    ∑ i, P.h B (b j) (a i) * P.g A (a i) (b l) = if j = l then 1 else 0 := lkg (P := P.dual) h hb ha j l

theorem vcC {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} : Continuous (vc cs) := by
  unfold vc CLHALF.cx; fun_prop

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}

variable (hM : IsIrreducible M) (χ) (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)}

include hM hst hm2 in
/-- the coordinates of the turned star of `B₀` near an interior point are a frame at the image -/
theorem fr_dual (hR : IsRealFormm cs χ m R) (hV : VChart cs χ st m R Hb v Θ) {B₀ : Finset Cl} (hB : B₀ ∈ (PP).F) {b : B → Cl} (hb : Lst B₀ b)
    {z₀ : (B →₀ ℝ) × (B →₀ ℝ)} (hz : toVC cs z₀ ∈ Θ.source) (h : Θ (toVC cs z₀) ∈ Reg cs) (hp : ∀ i, 0 < (PP).phi z₀ (b i)) :
    ∃ k, IsFramem cs χ m k ⟨_, h⟩ ∧ (∀ i, (fun z => k z i) ∈ R ⟨_, h⟩) ∧ ∀ᶠ z in 𝓝 z₀, ∀ i, (((PP).re B₀ z (b i) : ℝ) : ℂ) + Complex.I * ((PP).phi z (b i) : ℝ) = k (vc cs (Θ (toVC cs z))) i := by
  have hm : 1 ≤ m := by omega
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  have hO : (PP).Off z₀ := (reg_off hM χ hm2 hst z₀).1 ((hV.reg _ hz).1 h)
  have posB : ∀ z, (∀ i, 0 < (PP).phi z (b i)) → ∃ A, (PP).At z A B₀ := fun z hz => by
    obtain ⟨A, hA⟩ := COVA.at_pos (P := (PP).dual) hB (z := z) fun a ha => by obtain ⟨i, rfl⟩ := (hb.2 a).1 ha; exact hz i
    exact ⟨A, (PM.At_dual _).1 hA⟩
  obtain ⟨A₀, hA₀⟩ := posB z₀ hp
  have facet : ∀ A, A ∈ (PP).F → ∃ C y f x, Fct χ st m C y f (A : Set Cl) ∧ Enu χ st m C x := fun A hA => by
    obtain ⟨C, y, f, h1⟩ := fcs_ex hM χ hm hst ((mem_Fs hM χ hm hst).1 hA)
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst h1.clu
    exact ⟨C, y, f, x, h1, hx⟩
  obtain ⟨C, y, f, x, fA, ex⟩ := facet A₀ ((PP).lkF hA₀.1).1
  set a := vt χ st m x y with ha'
  have ha : Lst A₀ a := lst_vt χ hM hst fA ex
  obtain ⟨g, g1, g2, g3⟩ := fr_star χ hM hm2 hst hV fA ex hz h hA₀
  have ct : ContinuousAt (fun z => vc cs (Θ (toVC cs z))) z₀ := by
    have h1 : ContinuousAt Θ (toVC cs z₀) := Θ.continuousAt hz
    have h2 : ContinuousAt (fun z => toVC cs z) z₀ := (TV cs).continuous.continuousAt
    exact ((vcC (cs := cs)).continuousAt.comp (f := fun z => Θ (toVC cs z)) (h1.comp h2))
  have main : ∀ A₁, (PP).At z₀ A₁ B₀ → ∀ᶠ z in 𝓝 z₀, (PP).At z A₁ B₀ → ∀ i, ((∑ l, (PP).g A₀ (a i) (b l) * (PP).re B₀ z (b l) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ) = g (vc cs (Θ (toVC cs z))) i := by
    intro A₁ hA₁
    obtain ⟨C1, y1, f1, x1, fA1, ex1⟩ := facet A₁ ((PP).lkF hA₁.1).1
    set a1 := vt χ st m x1 y1 with ha1'
    have ha1 : Lst A₁ a1 := lst_vt χ hM hst fA1 ex1
    obtain ⟨q, q1, q2, q3⟩ := fr_star χ hM hm2 hst hV fA1 ex1 hz h hA₁
    let T : B → B → ℝ := fun i j => ∑ b' ∈ B₀, (PP).g A₀ (a i) b' * (PP).h B₀ b' (a1 j)
    have gl : ∀ z, (PP).At z A₁ B₀ → ∀ i, ((∑ l, (PP).g A₀ (a i) (b l) * (PP).re B₀ z (b l) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ) =
        ∑ j, (T i j : ℂ) * ((((PP).psi z (a1 j) : ℝ) : ℂ) + Complex.I * ((PP).im A₁ z (a1 j) : ℝ)) := fun z hz i => by
      have h1 := PM.glue hO hA₀ hA₁ hz ⟨a i, ha.mem i⟩
      rw [← hb.sum (fun b' => (PP).g A₀ (a i) b' * (PP).re B₀ z b')]
      refine h1.trans ?_
      show ∑ v : A₁, ((∑ b' ∈ B₀, (PP).g A₀ (a i) b' * (PP).h B₀ b' v : ℝ) : ℂ) * (PP).QA A₁ z v = _
      rw [Finset.sum_coe_sort A₁ (fun v => ((∑ b' ∈ B₀, (PP).g A₀ (a i) b' * (PP).h B₀ b' v : ℝ) : ℂ) * (PP).QA A₁ z v), ha1.sum]
      rfl
    have hφ : ∀ i, (fun z => ∑ j, (T i j : ℂ) * q z j) ∈ R ⟨_, h⟩ := fun i => ODDEND.real_sum hR (g := fun j z => q z j) q2 (T i)
    choose c hc using fun i => span_R hR g1 g2 (hφ i)
    have ev : ∀ᶠ z in 𝓝 z₀, (∀ A'', (PP).At z A₀ A'' → ∀ i, (((PP).psi z (a i) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ) = g (vc cs (Θ (toVC cs z))) i) ∧
        (∀ A'', (PP).At z A₁ A'' → ∀ i, (((PP).psi z (a1 i) : ℝ) : ℂ) + Complex.I * ((PP).im A₁ z (a1 i) : ℝ) = q (vc cs (Θ (toVC cs z))) i) ∧
        ∀ i, ∑ j, (T i j : ℂ) * q (vc cs (Θ (toVC cs z))) j = ∑ k, (c i k : ℂ) * g (vc cs (Θ (toVC cs z))) k :=
      g3.and (q3.and (ct.eventually (eventually_all.2 hc)))
    have e1 : ∀ z, ((∀ A'', (PP).At z A₀ A'' → ∀ i, (((PP).psi z (a i) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ) = g (vc cs (Θ (toVC cs z))) i) ∧
        (∀ A'', (PP).At z A₁ A'' → ∀ i, (((PP).psi z (a1 i) : ℝ) : ℂ) + Complex.I * ((PP).im A₁ z (a1 i) : ℝ) = q (vc cs (Θ (toVC cs z))) i) ∧
        ∀ i, ∑ j, (T i j : ℂ) * q (vc cs (Θ (toVC cs z))) j = ∑ k, (c i k : ℂ) * g (vc cs (Θ (toVC cs z))) k) → (PP).At z A₁ B₀ → (PP).At z A₀ B₀ →
        ∀ i, (PP).im A₀ z (a i) = ∑ k, c i k * (PP).im A₀ z (a k) := by
      rintro z ⟨u1, u2, u3⟩ h1 h0 i
      have h2 := gl z h1 i
      simp only [u2 _ h1] at h2
      rw [u3 i] at h2
      simp only [← u1 _ h0] at h2
      have h3 := congrArg Complex.im h2
      simpa using h3
    have cI : ∀ i k, c i k = if i = k then 1 else 0 := by
      have e2 : ∀ i l, (PP).g A₀ (a i) (b l) = ∑ k, c i k * (PP).g A₀ (a k) (b l) := fun i l => by
        have ht : Tendsto (fun t : ℝ => z₀ + t • (PP).r2 (b l)) (𝓝[>] 0) (𝓝 z₀) := by
          have : Continuous fun t : ℝ => z₀ + t • (PP).r2 (b l) := by fun_prop
          have h1 := this.tendsto 0
          rw [zero_smul, add_zero] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        obtain ⟨t, h1, h2⟩ := ((ht.eventually ev).and self_mem_nhdsWithin).exists
        have h2 : (0 : ℝ) < t := h2
        obtain ⟨r1, -, r2⟩ := ray2 hA₀ (hb.mem l) h2.le
        obtain ⟨r3, -, -⟩ := ray2 hA₁ (hb.mem l) h2.le
        have s1 := e1 _ h1 r3 r1 i
        have s0 := e1 _ ev.self_of_nhds hA₁ hA₀ i
        simp only [r2, mul_add, Finset.sum_add_distrib] at s1
        rw [← s0, add_right_inj] at s1
        have s2 : t * (PP).g A₀ (a i) (b l) = t * ∑ k, c i k * (PP).g A₀ (a k) (b l) := by
          rw [s1, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        exact mul_left_cancel₀ h2.ne' s2
      intro i k
      rw [← lkg hA₀.1 ha hb i k]
      simp only [e2 i, Finset.sum_mul]
      rw [Finset.sum_comm]
      have e3 : ∀ j, ∑ l, c i j * (PP).g A₀ (a j) (b l) * (PP).h B₀ (b l) (a k) = c i j * if j = k then 1 else 0 := fun j => by
        rw [← lkg hA₀.1 ha hb j k, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [Finset.sum_congr rfl fun j _ => e3 j]; simp
    filter_upwards [ev] with z ⟨u1, u2, u3⟩ hz1 i
    rw [gl z hz1 i]
    simp only [u2 _ hz1]
    rw [u3 i]
    simp [cI, apply_ite Complex.ofReal, ite_mul]
  have all : ∀ᶠ z in 𝓝 z₀, ∀ i, ((∑ l, (PP).g A₀ (a i) (b l) * (PP).re B₀ z (b l) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ) = g (vc cs (Θ (toVC cs z))) i ∧ (PP).im A₀ z (a i) = ∑ l, (PP).g A₀ (a i) (b l) * (PP).phi z (b l) := by
    have h1 : ∀ᶠ z in 𝓝 z₀, ∀ A₁ ∈ (PP).F, (PP).At z₀ A₁ B₀ → (PP).At z A₁ B₀ → ∀ i, ((∑ l, (PP).g A₀ (a i) (b l) * (PP).re B₀ z (b l) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ) = g (vc cs (Θ (toVC cs z))) i := by
      refine (Filter.eventually_all_finset _).2 fun A₁ _ => ?_
      by_cases h2 : (PP).At z₀ A₁ B₀
      · filter_upwards [main A₁ h2] with z hz _ h3 using hz h3
      · exact Eventually.of_forall fun z h3 => absurd h3 h2
    have h2 : ∀ᶠ z in 𝓝 z₀, ∀ i, 0 < (PP).phi z (b i) := eventually_all.2 fun i => ((c2 (b i)).tendsto z₀).eventually (lt_mem_nhds (hp i))
    filter_upwards [h1, h2, PM.near (P := PP) c1 c2 z₀] with z u1 u2 u3 i
    obtain ⟨A₁, hA₁⟩ := posB z u2
    exact ⟨u1 A₁ ((PP).lkF hA₁.1).1 (u3 _ _ hA₁) hA₁ i, by rw [PM.im_eq hA₁, hb.sum]⟩
  let k : (B → ℂ) → B → ℂ := fun z j => ∑ i, (((PP).h B₀ (b j) (a i) : ℝ) : ℂ) * g z i
  have hk : ∀ j, (fun z => k z j) ∈ R ⟨_, h⟩ := fun j => ODDEND.real_sum hR (g := fun i z => g z i) g2 fun i => (PP).h B₀ (b j) (a i)
  refine ⟨k, FLOW1M.frame_of_indep hR hk fun c hc => ?_, hk, ?_⟩
  · have h1 : ∀ᶠ z in 𝓝 (vc cs (Θ (toVC cs z₀))), ∑ i, ((∑ j, c j * (PP).h B₀ (b j) (a i) : ℝ) : ℂ) * g z i = 0 := by
      filter_upwards [hc] with z hz
      rw [← hz]
      simp only [k, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by push_cast; ring
    have h2 := FLOW1M.frame_uniq g1 h1
    funext l
    have h3 : ∑ i, (∑ j, c j * (PP).h B₀ (b j) (a i)) * (PP).g A₀ (a i) (b l) = 0 := Finset.sum_eq_zero fun i _ => by
      have := congrFun h2 i
      rw [show (∑ j, c j * (PP).h B₀ (b j) (a i)) = 0 from Complex.ofReal_eq_zero.1 this, zero_mul]
    simp only [Finset.sum_mul] at h3
    rw [Finset.sum_comm] at h3
    have e3 : ∀ j, ∑ i, c j * (PP).h B₀ (b j) (a i) * (PP).g A₀ (a i) (b l) = c j * if j = l then 1 else 0 := fun j => by
      rw [← lkh hA₀.1 ha hb j l, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl fun j _ => e3 j] at h3
    simpa using h3
  · filter_upwards [all] with z hz j
    show _ = ∑ i, (((PP).h B₀ (b j) (a i) : ℝ) : ℂ) * g (vc cs (Θ (toVC cs z))) i
    simp only [← (hz _).1]
    have e1 : ∀ i, (((PP).h B₀ (b j) (a i) : ℝ) : ℂ) * (((∑ l, (PP).g A₀ (a i) (b l) * (PP).re B₀ z (b l) : ℝ) : ℂ) + Complex.I * ((PP).im A₀ z (a i) : ℝ)) =
        ∑ l, (((PP).h B₀ (b j) (a i) * (PP).g A₀ (a i) (b l) : ℝ) : ℂ) * (((PP).re B₀ z (b l) : ℝ) + Complex.I * ((PP).phi z (b l) : ℝ)) := fun i => by
      rw [(hz i).2, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by push_cast; ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_comm]
    have e2 : ∀ l, ∑ i, (((PP).h B₀ (b j) (a i) * (PP).g A₀ (a i) (b l) : ℝ) : ℂ) * (((PP).re B₀ z (b l) : ℝ) + Complex.I * ((PP).phi z (b l) : ℝ)) =
        if j = l then (((PP).re B₀ z (b l) : ℝ) + Complex.I * ((PP).phi z (b l) : ℝ) : ℂ) else 0 := fun l => by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, lkh hA₀.1 ha hb j l]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun l _ => e2 l]; simp

end Conc

end STARM

end

section

namespace STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open ORTHM (IsFramem TFramem)

open HREALM (IsRealFormm)

open CLMAXI (rv_emb ev_iff)

open COVERM (TV TV_ap reg_off sm_TV)

open ODDPLAN (VChart vray)

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- the chart as a map to the orbits; its value outside the source has no meaning -/
noncomputable def Th (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) (u₀ : Orb cs) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Orb cs := by
  classical exact if h : toVC cs z ∈ Θ.source ∧ Θ (toVC cs z) ∈ Reg cs then oc cs ⟨Θ (toVC cs z), h.2⟩ else u₀

variable {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {st : B → B} {u₀ : Orb cs}

theorem Th_of {z : (B →₀ ℝ) × (B →₀ ℝ)} (h : toVC cs z ∈ Θ.source) (h2 : Θ (toVC cs z) ∈ Reg cs) : Th Θ u₀ z = oc cs ⟨_, h2⟩ := by
  unfold Th; exact dite_eq_left (⟨h, h2⟩ : toVC cs z ∈ Θ.source ∧ Θ (toVC cs z) ∈ Reg cs)

theorem Th_inv (hV : VChart cs χ st m R Hb v Θ) {w : W} (hw : w • vray cs χ st m v = vray cs χ st m v) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Th Θ u₀ (FUSSRAY.wL cs w z) = Th Θ u₀ z := by
  classical
  have hw' : w⁻¹ • vray cs χ st m v = vray cs χ st m v := by conv_lhs => rw [← hw]
                                                             exact inv_smul_smul _ _
  by_cases h : toVC cs z ∈ Θ.source ∧ Θ (toVC cs z) ∈ Reg cs
  · obtain ⟨h1, h2⟩ := hV.inv w hw _ h.1
    rw [sm_TV] at h1 h2
    have h3 : Θ (toVC cs (FUSSRAY.wL cs w z)) ∈ Reg cs := by rw [h2]; exact reg_smul cs w h.2
    rw [Th_of h.1 h.2, Th_of h1 h3]
    exact (oc_eq cs).2 ⟨w, h2.symm⟩
  · have h' : ¬ (toVC cs (FUSSRAY.wL cs w z) ∈ Θ.source ∧ Θ (toVC cs (FUSSRAY.wL cs w z)) ∈ Reg cs) := fun h1 => h (by
      obtain ⟨h2, h3⟩ := hV.inv w⁻¹ hw' _ h1.1
      rw [← sm_TV, inv_smul_smul] at h2 h3
      refine ⟨h2, ?_⟩
      rw [h3]; exact reg_smul cs w⁻¹ (by rw [sm_TV]; exact h1.2))
    unfold Th; rw [dite_eq_right h, dite_eq_right h']

/-- a flat map from local frames -/
theorem flm_of (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {N : Set (B → ℂ)} (hN : IsOpen N) {J : (B → ℂ) → VC cs} (hJ : Continuous J) {Γ : (B → ℂ) → Orb cs}
    (h : ∀ w ∈ N, J w ∈ Θ.source ∧ ∃ h : Θ (J w) ∈ Reg cs, ∃ g, IsFramem cs χ m g ⟨_, h⟩ ∧ (∀ i, (fun z => g z i) ∈ R ⟨_, h⟩) ∧ ∀ᶠ w' in 𝓝 w, g (vc cs (Θ (J w'))) = w')
    (hΓ : ∀ w ∈ N, ∀ h : Θ (J w) ∈ Reg cs, Γ w = oc cs ⟨_, h⟩) : ∀ w ∈ N, RAYM.Flm cs χ m R Γ w := by
  classical
  have key : ∀ w ∈ N, ∀ h : Θ (J w) ∈ Reg cs, ∃ G : (B → ℂ) → Reg cs, G w = ⟨_, h⟩ ∧ ContinuousAt G w ∧ ∀ᶠ w' in 𝓝 w, Γ w' = oc cs (G w') ∧ (G w').1 = Θ (J w') := fun w hw h0 => by
    refine ⟨fun w' => if h' : Θ (J w') ∈ Reg cs then ⟨_, h'⟩ else ⟨_, h0⟩, dite_eq_left h0, ?_, ?_⟩
    · have hc : ContinuousAt (fun w' => Θ (J w')) w := (Θ.continuousAt (h w hw).1).comp hJ.continuousAt
      refine IsInducing.subtypeVal.continuousAt_iff.2 (hc.congr ?_)
      filter_upwards [hN.mem_nhds hw] with w' hw'
      obtain ⟨-, h', -⟩ := h w' hw'
      show Θ (J w') = (dite _ _ _ : Reg cs).1
      rw [dite_eq_left h']
    · filter_upwards [hN.mem_nhds hw] with w' hw'
      obtain ⟨-, h', -⟩ := h w' hw'
      rw [dite_eq_left h']; exact ⟨hΓ w' hw' h', rfl⟩
  intro w hw
  refine ⟨N, hN, hw, fun w hw => ?_, fun w hw e he => ?_⟩
  · obtain ⟨-, h0, -⟩ := h w hw
    obtain ⟨G, G1, G2, G3⟩ := key w hw h0
    exact (((oc_cont cs).continuousAt.comp G2).congr (G3.mono fun _ h => h.1.symm)).continuousWithinAt
  · obtain ⟨-, h0, g, g1, g2, g3⟩ := h w hw
    obtain ⟨G, G1, G2, G3⟩ := key w hw h0
    refine RAYM.frame_lift (e := ⟨_, h0⟩) (g := g) hR ⟨hΓ w hw h0, g1, ?_⟩ g2 ((hΓ w hw h0).symm.trans he)
    obtain ⟨U, hU, hi⟩ := CLCOVER.oc_inj hM χ (⟨_, h0⟩ : Reg cs)
    have h1 : ∀ᶠ p : (B → ℂ) × Reg cs in 𝓝 (w, ⟨_, h0⟩), G p.1 ∈ U := (continuous_fst.tendsto (w, (⟨_, h0⟩ : Reg cs))).eventually (G2.eventually (by rw [G1]; exact hU))
    have h2 : ∀ᶠ p : (B → ℂ) × Reg cs in 𝓝 (w, ⟨_, h0⟩), p.2 ∈ U := (continuous_snd.tendsto (w, (⟨_, h0⟩ : Reg cs))).eventually hU
    filter_upwards [h1, h2, (continuous_fst.tendsto (w, (⟨_, h0⟩ : Reg cs))).eventually (G3.and g3)] with p p1 p2 ⟨⟨p3, p4⟩, p5⟩ p6
    have h5 : G p.1 = p.2 := hi p1 p2 (by rw [← p3, p6])
    rw [← h5, p4]; exact p5

variable (hM : IsIrreducible M) (χ) (hm2 : 2 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

include hM hst hm2 in
/-- **the chart is flat in the coordinates of a star** -/
theorem flm_star (hR : IsRealFormm cs χ m R) (hV : VChart cs χ st m R Hb v Θ) {A : Finset Cl} {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B} (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x)
    {J : (B → ℂ) → (B →₀ ℝ) × (B →₀ ℝ)} (hJ : Continuous J) (hJ2 : ∀ w, (∀ i, 0 ≤ (w i).re) → SU PP A (vt χ st m x y) (J w) w)
    {N : Set (B → ℂ)} (hN : IsOpen N) (h1 : ∀ w ∈ N, ∀ i, 0 < (w i).re) (h2 : ∀ w ∈ N, toVC cs (J w) ∈ Θ.source) : ∀ w ∈ N, RAYM.Flm cs χ m R (fun w => Th Θ u₀ (J w)) w := by
  have hm : 1 ≤ m := by omega
  have ha := lst_vt χ hM hst hA hx
  have hF : A ∈ (PP).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst hA)
  refine flm_of (Θ := Θ) (J := fun w => toVC cs (J w)) hM hR hN ((TV cs).continuous.comp hJ) (fun w hw => ⟨h2 w hw, ?_⟩) fun w hw h => Th_of (h2 w hw) h
  have hw0 := hJ2 w fun i => (h1 w hw i).le
  have hO : (PP).Off (J w) := COVA.off_pos hF fun a ha' => by obtain ⟨i, rfl⟩ := (ha.2 a).1 ha'; rw [(hw0.2 i).1]; exact h1 w hw i
  have h : Θ (toVC cs (J w)) ∈ Reg cs := (hV.reg _ (h2 w hw)).2 ((reg_off hM χ hm2 hst _).2 hO)
  obtain ⟨⟨A', hA'⟩, -⟩ := hw0
  obtain ⟨g, g1, g2, g3⟩ := fr_star χ hM hm2 hst hV hA hx (h2 w hw) h hA'
  refine ⟨h, g, g1, g2, ?_⟩
  filter_upwards [(hJ.tendsto w).eventually g3, hN.mem_nhds hw] with w' h3 h4
  obtain ⟨⟨A'', hA''⟩, h5⟩ := hJ2 w' fun i => (h1 w' h4 i).le
  funext i
  rw [← h3 A'' hA'' i, (h5 i).1, (h5 i).2]
  apply Complex.ext <;> simp

include hM hst hm2 in
/-- **the chart is flat in the coordinates of a turned star** -/
theorem flm_dual (hR : IsRealFormm cs χ m R) (hV : VChart cs χ st m R Hb v Θ) {B₀ : Finset Cl} (hB : B₀ ∈ (PP).F) {b : B → Cl} (hb : Lst B₀ b)
    {J : (B → ℂ) → (B →₀ ℝ) × (B →₀ ℝ)} (hJ : Continuous J) (hJ2 : ∀ w, (∀ i, 0 ≤ (w i).re) → SU (PP).dual B₀ b (J w) w) {σ : ℝ} (hσ : σ * σ = 1)
    {N : Set (B → ℂ)} (hN : IsOpen N) (h1 : ∀ w ∈ N, ∀ i, 0 < σ * (w i).im) (h2 : ∀ w ∈ N, toVC cs (J (tn σ w)) ∈ Θ.source) : ∀ w ∈ N, RAYM.Flm cs χ m R (fun w => Th Θ u₀ (J (tn σ w))) w := by
  have hm : 1 ≤ m := by omega
  let N' : Set (B → ℂ) := (fun w : B → ℂ => fun i => (σ : ℂ) * w i) ⁻¹' N
  have hss : ∀ w : B → ℂ, (fun i => (σ : ℂ) * ((σ : ℂ) * w i)) = w := fun w => by
    funext i; rw [← mul_assoc, ← Complex.ofReal_mul, hσ]; simp
  have htn : ∀ w : B → ℂ, tn 1 w = tn σ fun i => (σ : ℂ) * w i := fun w => by
    funext i
    apply Complex.ext
    · simp only [tn, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; rw [← mul_assoc, hσ]
    · simp only [tn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rw [← mul_assoc, hσ]
  have hN' : IsOpen N' := hN.preimage (by fun_prop)
  have pos : ∀ w ∈ N', ∀ i, 0 < (w i).im := fun w hw i => by
    have := h1 _ hw i
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← mul_assoc, hσ, one_mul] at this; exact this
  have src : ∀ w ∈ N', toVC cs (J (tn 1 w)) ∈ Θ.source := fun w hw => by rw [htn]; exact h2 _ hw
  have hJt : Continuous fun w => J (tn 1 w) := hJ.comp (tn_cont 1)
  have hS : ∀ w ∈ N', SU (PP).dual B₀ b (J (tn 1 w)) (tn 1 w) := fun w hw => hJ2 _ fun i => by simp only [tn, one_mul]; exact (pos w hw i).le
  have main : ∀ w ∈ N', RAYM.Flm cs χ m R (fun w => Th Θ u₀ (J (tn 1 w))) w := by
    refine flm_of (Θ := Θ) (J := fun w => toVC cs (J (tn 1 w))) hM hR hN' ((TV cs).continuous.comp hJt) (fun w hw => ⟨src w hw, ?_⟩) fun w hw h => Th_of (src w hw) h
    have hw0 := hS w hw
    have hp : ∀ i, 0 < (PP).phi (J (tn 1 w)) (b i) := fun i => by
      have : (PP).phi (J (tn 1 w)) (b i) = 1 * (w i).im := (hw0.2 i).1
      rw [this, one_mul]; exact pos w hw i
    have hO : (PP).Off (J (tn 1 w)) := COVA.off_dual (P := (PP).dual) (COVA.off_pos (P := (PP).dual) hB fun a ha' => by obtain ⟨i, rfl⟩ := (hb.2 a).1 ha'; exact hp i)
    have h : Θ (toVC cs (J (tn 1 w))) ∈ Reg cs := (hV.reg _ (src w hw)).2 ((reg_off hM χ hm2 hst _).2 hO)
    obtain ⟨g, g1, g2, g3⟩ := fr_dual χ hM hm2 hst hR hV hB hb (src w hw) h hp
    refine ⟨h, g, g1, g2, ?_⟩
    filter_upwards [(hJt.tendsto w).eventually g3, hN'.mem_nhds hw] with w' h3 h4
    have h5 := hS w' h4
    funext i
    rw [← h3 i]
    have e1 : (PP).phi (J (tn 1 w')) (b i) = 1 * (w' i).im := (h5.2 i).1
    have e2 : (PP).re B₀ (J (tn 1 w')) (b i) = 1 * (w' i).re := (h5.2 i).2
    rw [e1, e2]
    apply Complex.ext <;> simp
  intro w hw
  have hT : (Matrix.diagonal fun _ : B => σ) * (Matrix.diagonal fun _ : B => σ) = 1 := by rw [Matrix.diagonal_mul_diagonal, hσ]; exact Matrix.diagonal_one
  have ed : ∀ w : B → ℂ, (fun i => ∑ j, ((Matrix.diagonal (fun _ : B => σ) i j : ℝ) : ℂ) * w j) = fun i => (σ : ℂ) * w i := fun w => by
    funext i; simp [Matrix.diagonal_apply, apply_ite Complex.ofReal, ite_mul]
  have h5 := ODDEND.lin_sys hR _ _ hT (fun w => Th Θ u₀ (J (tn 1 w))) w (by rw [ed]; exact main _ (by show (fun i => (σ : ℂ) * ((σ : ℂ) * w i)) ∈ N; rw [hss]; exact hw))
  refine h5.congr (Eventually.of_forall fun w' => ?_)
  show Th Θ u₀ (J (tn 1 fun i => ∑ j, ((Matrix.diagonal (fun _ : B => σ) i j : ℝ) : ℂ) * w' j)) = Th Θ u₀ (J (tn σ w'))
  rw [ed, htn, hss]

end Conc

end STARM

end

section

namespace STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open ODDEND (flS flM)

open ODDPLAN (VChart vray)

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

/-- `A` is a facet over the cluster `D` with the vertex `[v; l_v]`, `a` the list of its vertices for the list `x` of the labels -/
def FA (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v : ℤ × B) (D : Set (ℤ × B)) (x : B → ℤ × B) (A : Finset Cl) (a : B → Cl) : Prop :=
  ∃ y f, Fct χ st m D y f (A : Set Cl) ∧ Enu χ st m D x ∧ y v = lv χ v ∧ a = vt χ st m x y

/-- a linked pair of facets over `D` and `D'` with the matrix `N` -/
def FL (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v : ℤ × B) (D D' : Set (ℤ × B)) (x x' : B → ℤ × B) (N : B → B → ℝ) : Prop :=
  ∃ A A' a a', FA χ st m v D x A a ∧ FA χ st m v D' x' A' a' ∧ LK χ st m A A' ∧ ∀ i k, gV χ st m (A : Set Cl) (a i) (a' k) = N i k

include hM hst in
theorem FA.lst {v : ℤ × B} {D : Set (ℤ × B)} {x : B → ℤ × B} {A : Finset Cl} {a : B → Cl} (h : FA χ st m v D x A a) : Lst A a := by
  obtain ⟨y, f, h1, h2, -, rfl⟩ := h; exact lst_vt χ hM hst h1 h2

include hM hst hm2 in
theorem FA.memF {v : ℤ × B} {D : Set (ℤ × B)} {x : B → ℤ × B} {A : Finset Cl} {a : B → Cl} (h : FA χ st m v D x A a) : A ∈ (PP).F := by
  obtain ⟨y, f, h1, -, -, -⟩ := h; exact (mem_Fs hM χ (by omega) hst).2 (fct_mem χ hM (by omega) hst h1)

include hM hst hm2 in
/-- two clusters with the common label `v` have facets with the vertex `[v; l_v]` that come from one element of `W` at the time `s` -/
theorem two_ex {D D' : Set (ℤ × B)} (hD : IsCl χ st m D) (hD' : IsCl χ st m D') {v : ℤ × B} (hv : v ∈ D) (hv' : v ∈ D') (s : ℤ) :
    ∃ (g : W) (y y' : ℤ × B → B →₀ ℝ) (f f' : ℤ → W) (A A' : Finset Cl), Fct χ st m D y f (A : Set Cl) ∧ Fct χ st m D' y' f' (A' : Set Cl) ∧ y v = lv χ v ∧ y' v = lv χ v ∧
      (∀ e ∈ Wn χ m D s, y e = ρ cs g (lv χ e)) ∧ ∀ e ∈ Wn χ m D' s, y' e = ρ cs g (lv χ e) := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨y, f, h1, h2⟩ := fct_ex hM χ hm hst hD 1 s
  obtain ⟨y', f', h1', h2'⟩ := fct_ex hM χ hm hst hD' 1 s
  have e1 : ∀ e ∈ Wn χ m D s, y e = lv χ e := fun e he => by rw [h1.el s e he, h2]; simp
  have e1' : ∀ e ∈ Wn χ m D' s, y' e = lv χ e := fun e he => by rw [h1'.el s e he, h2']; simp
  have hvv : y v = y' v := by
    obtain ⟨k, hk1, hk2⟩ := win_ex hM χ (m := m) (st := st) s v
    have h3 := e1 _ ((mem_Wn χ).2 ⟨hD.1.sh v hv k, hk1, hk2⟩)
    have h3' := e1' _ ((mem_Wn χ).2 ⟨hD'.1.sh v hv' k, hk1, hk2⟩)
    rw [tw_all hM χ hst hD.1 h1.tw hv k] at h3
    rw [tw_all hM χ hst hD'.1 h1'.tw hv' k, ← h3] at h3'
    have := congrArg (sgv (↑m * k : ℤ)) h3'
    rw [sgv_sgv, sgv_sgv] at this; exact this.symm
  have hv0 : y v = ρ cs (f v.1) (lv χ v) := h1.el v.1 v ((mem_Wn χ).2 ⟨hv, le_rfl, by have := two_h hM χ hm2; omega⟩)
  have fA := fct_W χ (f v.1)⁻¹ h1
  have fA' := fct_W χ (f v.1)⁻¹ h1'
  refine ⟨(f v.1)⁻¹, _, _, _, _, (A_fin hM χ hst fA).toFinset, (A_fin hM χ hst fA').toFinset, by rw [Set.Finite.coe_toFinset]; exact fA, by rw [Set.Finite.coe_toFinset]; exact fA', ?_, ?_, fun e he => ?_, fun e he => ?_⟩
  · show ρ cs (f v.1)⁻¹ (y v) = _
    rw [hv0, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  · show ρ cs (f v.1)⁻¹ (y' v) = _
    rw [← hvv, hv0, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  · show ρ cs (f v.1)⁻¹ (y e) = _; rw [e1 e he]
  · show ρ cs (f v.1)⁻¹ (y' e) = _; rw [e1' e he]

include hM hst hm2 in
/-- a facet over `D`, linked with itself -/
theorem FL_self {D : Set (ℤ × B)} (hD : IsCl χ st m D) {v : ℤ × B} (hv : v ∈ D) {x : B → ℤ × B} (hx : Enu χ st m D x) : FL χ st m v D D x x fun i k => if i = k then 1 else 0 := by
  have hm : 1 ≤ m := by omega
  obtain ⟨g, y, -, f, -, A, -, h1, -, h2, -⟩ := two_ex hM χ hm2 hst hD hD hv hv 0
  have ha := lst_vt χ hM hst h1 hx
  have hF : A ∈ (PP).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst h1)
  refine ⟨A, A, _, _, ⟨y, f, h1, hx, h2, rfl⟩, ⟨y, f, h1, hx, h2, rfl⟩, (PP).self hF, fun i k => ?_⟩
  refine ((PP).gs hF _ (ha.mem i) _ (ha.mem k)).trans ?_
  show _ = if i = k then (1 : ℝ) else 0
  by_cases h : i = k
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right fun e => h (ha.1 e)]

include hM hst hm2 in
/-- **THE LINKED PAIR OF A FLIP**: the labels `x k`, `k ∈ F`, all at the time `s`, are replaced by later labels `x' k`, at most `h` later, with `d(x' k) = - d(x k) + ∑ c_ik d(x i)`: the facets are linked, with the matrix of the flip -/
theorem FL_flip {D D' : Set (ℤ × B)} (hD : IsCl χ st m D) (hD' : IsCl χ st m D') {v : ℤ × B} (hv : v ∈ D) (hv' : v ∈ D') {x x' : B → ℤ × B} (hx : Enu χ st m D x) (hx' : Enu χ st m D' x')
    (F : Finset B) (c : B → B → ℝ) (s : ℤ) (w1 : ∀ i, x i ∈ Wn χ m D s) (w1' : ∀ i, x' i ∈ Wn χ m D' s) (e : ∀ i, i ∉ F → x' i = x i) (t : ∀ i ∈ F, (x i).1 = s ∧ (x' i).1 ≤ s + χ.order)
    (r : ∀ k ∈ F, dv χ (x' k) = -dv χ (x k) + ∑ i ∈ Finset.univ.filter (· ∉ F), c i k • dv χ (x i)) (r' : ∀ k ∈ F, ∀ i, i ∉ F → c i k ≠ 0 → (x i).1 ≤ (x' k).1) :
    FL χ st m v D D' x x' (flM F c) := by
  classical
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  obtain ⟨g, y, y', f, f', A, A', h1, h1', h2, h2', h3, h3'⟩ := two_ex hM χ hm2 hst hD hD' hv hv' s
  have ha := lst_vt χ hM hst h1 hx
  have ha' := lst_vt χ hM hst h1' hx'
  have hF : A ∈ (PP).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst h1)
  have hF' : A' ∈ (PP).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst h1')
  have em : ∀ i, i ∉ F → vt χ st m x' y' i = vt χ st m x y i := fun i hi => by
    unfold vt; rw [h3' _ (w1' i), h3 _ (w1 i), e i hi]
  have lk : LK χ st m A A' := by
    refine ⟨fct_mem χ hM hm hst h1, fct_mem χ hM hm hst h1', fun u hu u' hu' => ?_⟩
    obtain ⟨i, rfl⟩ := (ha.2 u).1 hu
    obtain ⟨j, rfl⟩ := (ha'.2 u').1 hu'
    by_cases hi : i ∈ F
    · by_cases hj : j ∈ F
      · refine ⟨x i, x' j, g, hD.1.pl _ (hx.1 i), hD'.1.pl _ (hx'.1 j), ?_, ?_, ?_, ?_, Or.inl ?_⟩
        · have := ((mem_Wn χ).1 (w1' j)).2.1; have := (t i hi).1; omega
        · have := ((mem_Wn χ).1 (w1' j)).2.2; have := (t i hi).1; omega
        · unfold vt; rw [h3 _ (w1 i)]
        · unfold vt; rw [h3' _ (w1' j)]
        · have := (t j hj).2; have := (t i hi).1; omega
      · exact lk_self hM χ hm hst h1 _ (ha.mem i) _ (by rw [em j hj]; exact ha.mem j)
    · exact lk_self hM χ hm hst h1' _ (by rw [← em i hi]; exact ha'.mem i) _ (ha'.mem j)
  refine ⟨A, A', _, _, ⟨y, f, h1, hx, h2, rfl⟩, ⟨y', f', h1', hx', h2', rfl⟩, lk, fun i k => ?_⟩
  by_cases hk : k ∈ F
  · set z := x' k with hz
    have hz1 : s ≤ z.1 := ((mem_Wn χ).1 (w1' k)).2.1
    have hz2 : z.1 ≤ s + χ.order := (t k hk).2
    have hz3 : (x k).1 = s := (t k hk).1
    have hz4 : ∀ i, s ≤ (x i).1 := fun i => ((mem_Wn χ).1 (w1 i)).2.1
    set X : B → ℤ × B := fun i => lif χ st m (z.1 + (1 - Lp χ m)) (x i) with hX
    have hXe : Enu χ st m D X := enu_lif hM χ hst hD.1 hx _
    have hXi : Function.Injective X := enu_inj hM χ hst hD.1 hx _
    have ek : ∀ i, z.1 + (1 - Lp χ m) ≤ (x i).1 → (x i).1 ≤ z.1 → X i = x i := fun i h4 h5 => lif_eq hM χ hst (SL_refl χ _) ⟨h4, by omega⟩
    have hXk : X k = x k := ek k (by omega) (by omega)
    have hXc : ∀ i, i ∉ F → c i k ≠ 0 → X i = x i := fun i hi hc => ek i (by have := hz4 i; omega) (r' k hk i hi hc)
    let G : ℤ × B → ℝ := fun u => ∑ j, if X j = u then flM F c j k else 0
    have hG : ∀ j, G (X j) = flM F c j k := fun j => by
      show ∑ l, (if X l = X j then flM F c l k else 0) = _
      rw [Finset.sum_eq_single j (fun l _ hl => ite_eq_right fun h => hl (hXi h)) (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl]
    have hsum : dv χ z = ∑ u ∈ Wn χ m D (z.1 + (1 - Lp χ m)), G u • dv χ u := by
      rw [sum_Wn hM χ hst hD.1 hx, r k hk]
      show _ = ∑ j, G (X j) • dv χ (X j)
      simp only [hG]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ F)]
      congr 1
      · rw [Finset.sum_eq_single k (fun j hj hjk => ?_) (fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) h)]
        · rw [hXk]; simp [flM, hk]
        · have : j ∈ F := (Finset.mem_filter.1 hj).2
          have h' : ¬ k = j := fun h => hjk h.symm
          simp [flM, this, h']
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj : j ∉ F := (Finset.mem_filter.1 hj).2
        have hkj : k ≠ j := fun h => hj (h ▸ hk)
        have : flM F c j k = c j k := by simp [flM, hj, hk, hkj]
        rw [this]
        by_cases hc : c j k = 0
        · simp [hc]
        · rw [hXc j hj hc]
    have hw := lif_win hM χ (m := m) (st := st) (z.1 + (1 - Lp χ m)) (x i)
    have h5 := cf_eq hM χ hm hst (δ := 1 - Lp χ m) h1 (x := X i) (z := z) (hXe.1 i) (hD'.1.pl _ (hx'.1 k)) hw.1 hw.2 hsum (y' z)
    rw [hG] at h5
    refine Eq.trans ?_ h5
    show cf χ st m (1 - Lp χ m) _ _ _ = _
    congr 1
    exact (FIVEFLIPS.vtx_lift hM χ hst h1 (hx.1 i) _).symm
  · rw [em k hk]
    refine ((PP).gs hF _ (ha.mem i) _ (ha.mem k)).trans ?_
    by_cases h : i = k
    · subst h; simp [flM, hk]
    · rw [ite_eq_right fun e => h (ha.1 e)]
      have h' : ¬ k = i := fun e => h e.symm
      by_cases hi : i ∈ F
      · simp [flM, hi, h']
      · simp [flM, hi, hk, h']

end Conc

end STARM

end

section

namespace STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open ODDEND (flS flM Fl0 BC)

open ODDPLAN (VChart vray)

open PERC (Joint jp)

open TUBE (WallC Lab)

open FIVEFLIPS (Rem)

open COVERM (sm_TV)

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

include hM hst hm2 in
/-- the linked pair of a wall -/
theorem wall_FL {D D' : Set (ℤ × B)} {b b' : ℤ × B} {c : ℤ × B → ℝ} (h : WallC χ st m D D' b b' c) {v : ℤ × B} (hv : v ∈ D) (hv' : v ∈ D') :
    ∃ x i, Enu χ st m D x ∧ x i = b ∧ Enu χ st m D' (Function.update x i b') ∧ FL χ st m v D D' x (Function.update x i b') (flM {i} fun j _ => c (x j)) := by
  classical
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  obtain ⟨x0, hx0⟩ := enu_ex hM χ hm hst h.clu
  set x : B → ℤ × B := fun i => lif χ st m b.1 (x0 i) with hxd
  have hx : Enu χ st m D x := enu_lif hM χ hst h.clu.1 hx0 _
  have hw : ∀ i, x i ∈ Wn χ m D b.1 := fun i => lif_mem hM χ h.clu.1 _ (hx0.1 i)
  obtain ⟨i, hi, -⟩ := hx.2 b h.mem
  have hwi := (mem_Wn χ).1 (hw i)
  have hib : x i = b := SL_win hM χ hi (by omega) (by omega)
  have hx' := ODDEND.enu_flip hM χ hm hst h hx hib
  have hD' := (TUBE.wc_facts hM χ hm hst h).1
  have hrem : ∀ j, j ≠ i → x j ∈ Rem χ st m D b := fun j hj => ⟨hx.1 j, fun h6 => hj ((hx.2 _ (hx.1 j)).unique (SL_refl χ _) (hib ▸ h6))⟩
  have hinj : ∀ j l, x j = x l → j = l := fun j l e => (hx.2 _ (hx.1 l)).unique (e ▸ SL_refl χ _) (SL_refl χ _)
  have hwn : Wn χ m (Rem χ st m D b) b.1 = (Finset.univ.filter (· ∉ ({i} : Finset B))).image x := by
    ext u
    rw [mem_Wn χ, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨j, hj, -⟩ := hx.2 u h1.1
      have hwj := (mem_Wn χ).1 (hw j)
      have hju : x j = u := SL_win hM χ hj (by omega) (by omega)
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h4 => h1.2 ?_⟩, hju⟩
      rw [Finset.mem_singleton] at h4; subst h4; rw [← hju, hib]; exact SL_refl χ _
    · rintro ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun h4 => (Finset.mem_filter.1 hj).2 (Finset.mem_singleton.2 h4)
      exact ⟨hrem j hji, ((mem_Wn χ).1 (hw j)).2⟩
  have upd : ∀ j, j ≠ i → Function.update x i b' j = x j := fun j hj => Function.update_of_ne hj _ _
  have lo := h.nx.lo
  have hi2 := h.nx.hi
  refine ⟨x, i, hx, hib, hx', FL_flip hM χ hm2 hst h.clu hD' hv hv' hx hx' {i} _ b.1 hw (fun j => (mem_Wn χ).2 ⟨hx'.1 j, ?_⟩) (fun j hj => upd j fun h4 => hj (Finset.mem_singleton.2 h4)) (fun j hj => ?_) (fun k hk => ?_) fun k hk j hj hc => ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]; omega
    · rw [upd j hj]; exact ((mem_Wn χ).1 (hw j)).2
  · rw [Finset.mem_singleton] at hj; subst hj; rw [Function.update_self, hib]; exact ⟨rfl, hi2⟩
  · rw [Finset.mem_singleton] at hk; subst hk
    rw [Function.update_self, hib]
    have := h.dr
    rw [hwn, Finset.sum_image fun j _ l _ e => hinj j l e] at this
    rw [← this]; abel
  · rw [Finset.mem_singleton] at hk; subst hk
    rw [Function.update_self]
    have hjk : j ≠ k := fun h4 => hj (Finset.mem_singleton.2 h4)
    exact (h.bt _ ((mem_Wn χ).2 ⟨hrem j hjk, ((mem_Wn χ).1 (hw j)).2⟩) hc).2.le

theorem pl_two {s : ℤ} {i : B} (h : IsPl χ (s, i)) (h' : IsPl χ (s + 1, i)) : False := by
  unfold IsPl at h h'
  have := h.symm.trans h'
  simp only [decide_eq_decide] at this
  omega

include hM hst hm2 in
/-- the linked pair of two joints -/
theorem joint_FL (h2 : 2 ≤ χ.order) {s : ℤ} {S S' : Set B} {c : B → B → ℝ} (hS : S ⊆ S') (hc : BC χ s c) {v : ℤ × B} (hv : v ∈ Joint χ st m s S) (hv' : v ∈ Joint χ st m s S') :
    FL χ st m v (Joint χ st m s S) (Joint χ st m s S') (jp χ s S) (jp χ s S') (flM (Fl0 χ s S S') c) := by
  classical
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have win : ∀ (T : Set B) i, jp χ s T i ∈ Wn χ m (Joint χ st m s T) s := fun T i => by
    refine (mem_Wn χ).2 ⟨(ODDEND.jp_enu hM χ hm hst s T).1 i, ?_⟩
    rcases ODDEND.jp_time χ (s := s) (S := T) i with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> constructor <;> simp only <;> omega
  have hF : ∀ k ∈ Fl0 χ s S S', jp χ s S k = (s, k) ∧ jp χ s S' k = (s + 2, k) := fun k hk => by
    obtain ⟨k1, k2, k3⟩ := (ODDEND.fl0_mem χ).1 hk
    constructor
    · rcases ODDEND.jp_time χ (s := s) (S := S) k with ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, -, e⟩
      · exact (pl_two χ k1 e).elim
      · exact e
      · exact absurd e k3
    · rcases ODDEND.jp_time χ (s := s) (S := S') k with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨e, -⟩
      · exact (pl_two χ k1 e).elim
      · exact absurd k2 e
      · exact e
  have h1 : ∀ e, IsPl χ (s + 1, e) → jp χ s S e = (s + 1, e) := fun e he => by
    rcases ODDEND.jp_time χ (s := s) (S := S) e with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact h
    · exact (pl_two χ h he).elim
    · exact (pl_two χ h he).elim
  refine FL_flip hM χ hm2 hst (PERC.joint_cl hM χ hm hst s S) (PERC.joint_cl hM χ hm hst s S') hv hv' (ODDEND.jp_enu hM χ hm hst s S) (ODDEND.jp_enu hM χ hm hst s S') _ c s (win S) (win S')
    (fun i hi => ODDEND.jp_off χ hS hi) (fun i hi => ?_) (fun k hk => ?_) fun k hk i hi hci => ?_
  · rw [(hF i hi).1, (hF i hi).2]; exact ⟨rfl, by simp only; omega⟩
  · rw [(hF k hk).1, (hF k hk).2]
    have e1 := hc.2 k ((ODDEND.fl0_mem χ).1 hk).1
    have e2 : ∑ i ∈ Finset.univ.filter (· ∉ Fl0 χ s S S'), c i k • dv χ (jp χ s S i) = ∑ e, c e k • dv χ (s + 1, e) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : IsPl χ (s + 1, e)
      · rw [h1 e he, ite_eq_left fun h => pl_two χ ((ODDEND.fl0_mem χ).1 h).1 he]
      · rw [hc.1 e k he]; simp
    rw [e2, ← e1]; abel
  · have he : IsPl χ (s + 1, i) := by by_contra he; exact hci (hc.1 i k he)
    rw [h1 i he, (hF k hk).2]; simp only; omega

include hM hst hm2 in
/-- the coordinates do not see `W` -/
theorem tr_W (w : W) {z : (B →₀ ℝ) × (B →₀ ℝ)} {A C : Finset Cl} (h : (PP).At z A C) : (PP).At (FUSSRAY.wL cs w z) (WF cs w A) (WF cs w C) ∧
    (∀ a ∈ A, (PP).psi (FUSSRAY.wL cs w z) (Wa cs w a) = (PP).psi z a ∧ (PP).im (WF cs w A) (FUSSRAY.wL cs w z) (Wa cs w a) = (PP).im A z a) ∧
    ∀ b ∈ C, (PP).phi (FUSSRAY.wL cs w z) (Wa cs w b) = (PP).phi z b ∧ (PP).re (WF cs w C) (FUSSRAY.wL cs w z) (Wa cs w b) = (PP).re C z b := by
  have hl : LK χ st m (A.image (Wa cs w)) (C.image (Wa cs w)) := lk_WF hM χ hm2 hst w h.1
  obtain ⟨u1, u2⟩ := push1 hM χ hm2 hst h hl (φ := FUSSRAY.wL cs w) (fun a ha => W_rv χ w false (fcs_vtx χ h.1.1 ha)) (fun a ha => W_rv χ w true (fcs_vtx χ h.1.2.1 ha))
  have inj : ∀ D : Finset Cl, ∀ a ∈ D, ∀ b ∈ D, Wa cs w a = Wa cs w b → a = b := fun D a _ b _ e => Wa_inj w e
  have p1 : ∀ a ∈ A, (PP).psi (FUSSRAY.wL cs w z) (Wa cs w a) = (PP).psi z a := fun a ha => (congrFun u1 _).trans (pf_at _ _ _ (inj A) ha)
  have p2 : ∀ a ∈ C, (PP).phi (FUSSRAY.wL cs w z) (Wa cs w a) = (PP).phi z a := fun a ha => (congrFun u2 _).trans (pf_at _ _ _ (inj C) ha)
  have hat : (PP).At (FUSSRAY.wL cs w z) (WF cs w A) (WF cs w C) := ⟨hl, fun i hi => (congrFun u1 _).trans (pf_off _ _ _ _ hi), fun i hi => (congrFun u2 _).trans (pf_off _ _ _ _ hi)⟩
  have hg : ∀ a ∈ A, ∀ b ∈ C, (PP).g (WF cs w A) (Wa cs w a) (Wa cs w b) = (PP).g A a b := fun a ha b hb => by
    have := gV_W hM χ hm2 hst w h.1 ha hb
    refine Eq.trans ?_ this; show gV χ st m ((A.image (Wa cs w) : Finset Cl) : Set Cl) _ _ = _; rw [Finset.coe_image]
  refine ⟨hat, fun a ha => ⟨p1 a ha, ?_⟩, fun b hb => ⟨p2 b hb, ?_⟩⟩
  · rw [PM.im_eq hat, PM.im_eq h]
    refine (Finset.sum_image (inj C)).trans (Finset.sum_congr rfl fun b hb => ?_)
    rw [hg a ha b hb, p2 b hb]
  · have e1 : ∀ a ∈ A, (PP).psi z a = ∑ b' ∈ C, (PP).g A a b' * (PP).re (WF cs w C) (FUSSRAY.wL cs w z) (Wa cs w b') := fun a ha => by
      rw [← p1 a ha, PM.psi_re hat (Finset.mem_image_of_mem _ ha)]
      refine (Finset.sum_image (inj C)).trans (Finset.sum_congr rfl fun b hb => ?_)
      rw [hg a ha b hb]
    rw [PM.re_eq h C b, Finset.sum_congr rfl fun a ha => by rw [e1 a ha, Finset.mul_sum]]
    rw [Finset.sum_comm]
    have e2 : ∀ b' ∈ C, ∑ a ∈ A, (PP).h C b a * ((PP).g A a b' * (PP).re (WF cs w C) (FUSSRAY.wL cs w z) (Wa cs w b')) = if b = b' then (PP).re (WF cs w C) (FUSSRAY.wL cs w z) (Wa cs w b') else 0 := fun b' hb' => by
      simp only [← mul_assoc]; rw [← Finset.sum_mul, (PP).HG h.1 b hb b' hb']; split_ifs <;> simp
    rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq, ite_eq_left hb]

end Conc

end STARM

end

section

namespace STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open ODDEND (flS flM Fl0 BC flS_flS flM_ap flM_sq)

open ODDPLAN (VChart vray)

open TUBE (WallC Lab)

open COVERM (sm_TV)

section Abs2

variable {X E I : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} [Fintype I] [DecidableEq I]

theorem SU_re {A : Finset X} {a a' : I → X} {z : E} {q q' : I → ℂ} (h : SU P A a z q) (he : ∀ i, ∃ j, a j = a' i ∧ q j = q' i) : SU P A a' z q' :=
  ⟨h.1, fun i => by obtain ⟨j, h1, h2⟩ := he i; rw [← h1, ← h2]; exact h.2 j⟩

end Abs2

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

theorem Lst_W (w : W) {A : Finset Cl} {a : B → Cl} (h : Lst A a) : Lst (WF cs w A) fun i => Wa cs w (a i) := by
  refine ⟨fun i j e => h.1 (Wa_inj w e), fun u => ?_⟩
  unfold WF; rw [Finset.mem_image]
  constructor
  · rintro ⟨u0, h1, rfl⟩; obtain ⟨i, rfl⟩ := (h.2 _).1 h1; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨a i, h.mem i, rfl⟩

include hM hst hm2 in
theorem SU_tr (w : W) {A : Finset Cl} {a : B → Cl} (ha : Lst A a) {z : (B →₀ ℝ) × (B →₀ ℝ)} {q : B → ℂ} (h : SU PP A a z q) : SU PP (WF cs w A) (fun i => Wa cs w (a i)) (FUSSRAY.wL cs w z) q := by
  obtain ⟨⟨C, hC⟩, h1⟩ := h
  obtain ⟨t1, t2, -⟩ := tr_W hM χ hm2 hst w hC
  exact ⟨⟨_, t1⟩, fun i => by rw [(t2 _ (ha.mem i)).1, (t2 _ (ha.mem i)).2]; exact h1 i⟩

include hM hst hm2 in
theorem SU_trd (w : W) {A : Finset Cl} {a : B → Cl} (ha : Lst A a) {z : (B →₀ ℝ) × (B →₀ ℝ)} {q : B → ℂ} (h : SU (PP).dual A a z q) : SU (PP).dual (WF cs w A) (fun i => Wa cs w (a i)) (FUSSRAY.wL cs w z) q := by
  obtain ⟨⟨C, hC⟩, h1⟩ := h
  obtain ⟨t1, -, t2⟩ := tr_W hM χ hm2 hst w ((PM.At_dual _).1 hC)
  refine ⟨⟨_, (PM.At_dual _).2 t1⟩, fun i => ⟨(t2 _ (ha.mem i)).1.trans (h1 i).1, (t2 _ (ha.mem i)).2.trans (h1 i).2⟩⟩

include hM hst hm2 in
/-- two facets over `D` with the vertex `[v; l_v]` differ by an element of `W` that fixes the vertex ray -/
theorem FA_ind {v : ℤ × B} {D : Set (ℤ × B)} (hv : v ∈ D) {x x' : B → ℤ × B} {A A' : Finset Cl} {a a' : B → Cl} (h : FA χ st m v D x A a) (h' : FA χ st m v D x' A' a') :
    ∃ w : W, w • vray cs χ st m v = vray cs χ st m v ∧ A' = WF cs w A ∧ ∀ i, ∃ j, SL χ st m (x i) (x' j) ∧ a' j = Wa cs w (a i) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨y, f, h1, h2, h3, rfl⟩ := h
  obtain ⟨y', f', h1', h2', h3', rfl⟩ := h'
  obtain ⟨w, e1, e2⟩ := TUBE.two_fct hM χ hm hst h1 h1'
  refine ⟨w, ?_, Finset.coe_injective (e1.trans (Finset.coe_image).symm), fun i => ?_⟩
  · unfold vray
    have hmem : cl χ st m v (lv χ v) ∈ Vtx χ st m := fcs_vtx χ (fct_mem χ hM hm hst h1) ((h1.vec _).2 ⟨v, hv, by rw [h3]⟩)
    rw [sm_TV, W_rv χ w false hmem, Wa_cl]
    rw [show ρ cs w (lv χ v) = lv χ v by rw [← h3, ← e2 v hv, h3', h3]]
  · obtain ⟨j, hj, -⟩ := h2'.2 _ (h2.1 i)
    refine ⟨j, SL_symm hM χ hst hj, ?_⟩
    obtain ⟨k, hk⟩ := hj
    have := FIVEFLIPS.vtx_lift hM χ hst h1' (h2'.1 j) k
    unfold vt
    rw [← this, ← hk, Wa_cl, e2 _ (h2.1 i)]

/-- the facet `C` of the turned star: `C = A` for `σ = 1`, `R C = A` for `σ = -1` -/
def Tu (χ : Bicolouring cs) (st : B → B) (m : ℕ) (σ : ℝ) (A : Finset Cl) (a : B → Cl) (C : Finset Cl) (b : B → Cl) : Prop :=
  (σ = 1 ∧ C = A ∧ b = a) ∨ (σ = -1 ∧ (C : Set Cl) ∈ Fcs χ st m ∧ RF χ st C = A ∧ ∀ i, b i ∈ C ∧ Rm χ st (b i) = a i)

include hM hst in
theorem Tu.lst {σ : ℝ} {A C : Finset Cl} {a b : B → Cl} (h : Tu χ st m σ A a C b) (ha : Lst A a) : Lst C b := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, h1, h2, h3⟩
  · exact ha
  · refine ⟨fun i j e => ha.1 (by rw [← (h3 i).2, ← (h3 j).2, e]), fun u => ⟨fun hu => ?_, ?_⟩⟩
    · have : Rm χ st u ∈ A := by rw [← h2]; exact Finset.mem_image_of_mem _ hu
      obtain ⟨i, hi⟩ := (ha.2 _).1 this
      exact ⟨i, Rm_inj hM χ hst (fcs_vtx χ h1 (h3 i).1) (fcs_vtx χ h1 hu) ((h3 i).2.trans hi)⟩
    · rintro ⟨i, rfl⟩; exact (h3 i).1

include hM hst hm2 in
theorem Tu.memF {σ : ℝ} {A C : Finset Cl} {a b : B → Cl} (h : Tu χ st m σ A a C b) (hA : A ∈ (PP).F) : C ∈ (PP).F := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, h1, -, -⟩
  · exact hA
  · exact (mem_Fs hM χ (by omega) hst).2 h1

include hM hst hm2 in
theorem Tu_ex {A : Finset Cl} {a : B → Cl} (hA : A ∈ (PP).F) (ha : Lst A a) : ∃ C b, Tu χ st m (-1) A a C b := by
  classical
  have hm : 1 ≤ m := by omega
  have hmem : ∀ C : Finset Cl, C ∈ Fs χ st m ↔ (C : Set Cl) ∈ Fcs χ st m := fun C => mem_Fs hM χ hm hst
  have h1 : Set.MapsTo (RF χ st) (Fs χ st m : Set (Finset Cl)) (Fs χ st m : Set (Finset Cl)) := fun C hC => by
    have h2 := (hmem C).1 (Finset.mem_coe.1 hC)
    refine Finset.mem_coe.2 ((hmem _).2 ?_)
    unfold RF; rw [Finset.coe_image]; exact fcs_R hM χ hm hst h2
  have h2 : Set.InjOn (RF χ st) (Fs χ st m : Set (Finset Cl)) := by
    have aux : ∀ C C' : Finset Cl, (C : Set Cl) ∈ Fcs χ st m → (C' : Set Cl) ∈ Fcs χ st m → RF χ st C = RF χ st C' → C ⊆ C' := fun C C' hC hC' e u hu => by
      have h3 : Rm χ st u ∈ RF χ st C' := by rw [← e]; exact Finset.mem_image_of_mem _ hu
      obtain ⟨u', hu', e'⟩ := Finset.mem_image.1 h3
      rw [← Rm_inj hM χ hst (fcs_vtx χ hC' hu') (fcs_vtx χ hC hu) e']; exact hu'
    intro C hC C' hC' e
    have h3 := (hmem C).1 (Finset.mem_coe.1 hC); have h4 := (hmem C').1 (Finset.mem_coe.1 hC')
    exact Finset.Subset.antisymm (aux C C' h3 h4 e) (aux C' C h4 h3 e.symm)
  obtain ⟨C, hC, hCA⟩ := Finset.surjOn_of_injOn_of_card_le _ h1 h2 le_rfl (Finset.mem_coe.2 hA)
  have h3 : ∀ i, ∃ b, b ∈ C ∧ Rm χ st b = a i := fun i => by
    have := ha.mem i; rw [← hCA] at this
    exact Finset.mem_image.1 this
  choose b hb using h3
  exact ⟨C, b, Or.inr ⟨rfl, (hmem C).1 (Finset.mem_coe.1 hC), hCA, hb⟩⟩

include hM hst hm2 in
theorem Tu_ind {σ : ℝ} {w : W} {A A' C C' : Finset Cl} {a a' b b' : B → Cl} (ha : Lst A a) (ha' : Lst A' a') (hA' : A' = WF cs w A) (hl : ∀ i, ∃ j, a' j = Wa cs w (a i))
    (h : Tu χ st m σ A a C b) (h' : Tu χ st m σ A' a' C' b') : C' = WF cs w C ∧ ∀ i j, a' j = Wa cs w (a i) → b' j = Wa cs w (b i) := by
  have hbl := h.lst hM χ hst ha
  have hbl' := h'.lst hM χ hst ha'
  rcases h with ⟨s1, rfl, rfl⟩ | ⟨s1, h1, h2, h3⟩
  · rcases h' with ⟨-, rfl, rfl⟩ | ⟨s2, -⟩
    · exact ⟨hA', fun i j e => e⟩
    · rw [s1] at s2; norm_num at s2
  · rcases h' with ⟨s2, -⟩ | ⟨-, h1', h2', h3'⟩
    · rw [s1] at s2; norm_num at s2
    · have hWC : ((WF cs w C : Finset Cl) : Set Cl) ∈ Fcs χ st m := (lk_WF hM χ hm2 hst w ((PP).self ((mem_Fs hM χ (by omega) hst).2 h1))).1
      have key : ∀ i j, a' j = Wa cs w (a i) → b' j = Wa cs w (b i) := fun i j e =>
        Rm_inj hM χ hst (fcs_vtx χ h1' (h3' j).1) (fcs_vtx χ hWC (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h3 i).1))) (by rw [(h3' j).2, ← Wa_Rm, (h3 i).2, e])
      refine ⟨?_, key⟩
      ext u
      rw [hbl'.2, (Lst_W w hbl).2]
      constructor
      · rintro ⟨j, rfl⟩
        have := ha'.mem j; rw [hA', (Lst_W w ha).2] at this
        obtain ⟨i, hi⟩ := this
        exact ⟨i, (key i j hi.symm).symm⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hl i
        exact ⟨j, key i j hj⟩

/-- `z` is in the star of a facet over `D` with the vertex `[v; l_v]`, with the coordinates `p` -/
def RelA (v : ℤ × B) (D : Set (ℤ × B)) (p : ℤ × B → ℂ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Prop := ∃ x A a, FA χ st m v D x A a ∧ SU PP A a z fun i => p (x i)

/-- `z` is in the turned star of a facet over `D` with the vertex `[v; l_v]`, with the coordinates `p` -/
def RelB (σ : ℝ) (v : ℤ × B) (D : Set (ℤ × B)) (p : ℤ × B → ℂ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Prop := ∃ x A a C b, FA χ st m v D x A a ∧ Tu χ st m σ A a C b ∧ SU (PP).dual C b z (tn σ fun i => p (x i))

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {u₀ : Orb cs}

include hM hst hm2 in
theorem RelA_ind (hV : VChart cs χ st m R Hb v Θ) {D : Set (ℤ × B)} (hD : IsCl χ st m D) (hv : v ∈ D) {p : ℤ × B → ℂ} (hp : Lab χ st m D p) {z z' : (B →₀ ℝ) × (B →₀ ℝ)}
    (h : RelA hM χ hm2 hst v D p z) (h' : RelA hM χ hm2 hst v D p z') : Th Θ u₀ z' = Th Θ u₀ z := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨x, A, a, h1, h2⟩ := h
  obtain ⟨x', A', a', h1', h2'⟩ := h'
  obtain ⟨w, w1, rfl, w3⟩ := FA_ind hM χ hm2 hst hv h1 h1'
  have ha := h1.lst hM χ hst
  have e : z' = FUSSRAY.wL cs w z := by
    refine SU_uniq (P := PP) c1 c2 (h1'.memF hM χ hm2 hst) (Lst_W w ha) (SU_re h2' fun i => ?_) (SU_tr hM χ hm2 hst w ha h2)
    obtain ⟨j, j1, j2⟩ := w3 i
    obtain ⟨y, f, u1, u2, -, -⟩ := h1
    exact ⟨j, j2, TUBE.lab_SL hM χ hst hD.1 hp (u2.1 i) j1⟩
  rw [e, Th_inv hV w1]

include hM hst hm2 in
theorem RelB_ind (hV : VChart cs χ st m R Hb v Θ) {σ : ℝ} {D : Set (ℤ × B)} (hD : IsCl χ st m D) (hv : v ∈ D) {p : ℤ × B → ℂ} (hp : Lab χ st m D p) {z z' : (B →₀ ℝ) × (B →₀ ℝ)}
    (h : RelB hM χ hm2 hst σ v D p z) (h' : RelB hM χ hm2 hst σ v D p z') : Th Θ u₀ z' = Th Θ u₀ z := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨x, A, a, C, b, h1, t1, h2⟩ := h
  obtain ⟨x', A', a', C', b', h1', t1', h2'⟩ := h'
  obtain ⟨w, w1, w2, w3⟩ := FA_ind hM χ hm2 hst hv h1 h1'
  have ha := h1.lst hM χ hst
  have hb := t1.lst hM χ hst ha
  obtain ⟨rfl, k2⟩ := Tu_ind hM χ hm2 hst ha (h1'.lst hM χ hst) w2 (fun i => (w3 i).imp fun _ h => h.2) t1 t1'
  have e : z' = FUSSRAY.wL cs w z := by
    refine SU_uniq (P := (PP).dual) c2 c1 (t1'.memF hM χ hm2 hst (h1'.memF hM χ hm2 hst)) (Lst_W w hb) (SU_re h2' fun i => ?_) (SU_trd hM χ hm2 hst w hb h2)
    obtain ⟨j, j1, j2⟩ := w3 i
    obtain ⟨y, f, u1, u2, -, -⟩ := h1
    refine ⟨j, k2 i j j2, ?_⟩
    show tn σ (fun i => p (x' i)) j = tn σ (fun i => p (x i)) i
    unfold tn; simp only [TUBE.lab_SL hM χ hst hD.1 hp (u2.1 i) j1]
  rw [e, Th_inv hV w1]

include hM hst hm2 in
/-- **THE OVERLAP BEFORE A FLIP** -/
theorem rel_next {D D' : Set (ℤ × B)} {x x' : B → ℤ × B} {F : Finset B} {c : B → B → ℝ} (h : FL χ st m v D D' x x' (flM F c)) {p p' : ℤ × B → ℂ}
    (hq : (fun i => p' (x' i)) = flS F c fun i => p (x i)) (h1 : ∀ i, 0 ≤ (p (x i)).re) (h2 : ∀ i, 0 ≤ (p' (x' i)).im) : ∃ z, RelA hM χ hm2 hst v D p z ∧ RelB hM χ hm2 hst 1 v D' p' z := by
  obtain ⟨A, A', a, a', f1, f2, lk, hN⟩ := h
  have hw : (fun i => p (x i)) = flS F c fun i => p' (x' i) := by rw [hq, flS_flS]
  obtain ⟨z, -, z1, z2⟩ := key0 (P := PP) (w := fun i => p (x i)) (u := fun i => p' (x' i)) lk (f1.lst hM χ hst) (f2.lst hM χ hst) (σ := 1) (one_mul 1) (N := flM F c) (fun i j => (hN i j).trans (one_mul _).symm)
    (fun i => by rw [← flM_ap] at hw; exact congrFun hw i) h1 (fun i => by rw [one_mul]; exact h2 i)
  exact ⟨z, ⟨x, A, a, f1, z1⟩, ⟨x', A', a', A', a', f2, Or.inl ⟨rfl, rfl, rfl⟩, z2⟩⟩

include hM hst hm2 in
/-- **THE OVERLAP AFTER A FLIP** -/
theorem rel_prev {D D' : Set (ℤ × B)} {x x' : B → ℤ × B} {F : Finset B} {c : B → B → ℝ} (h : FL χ st m v D D' x x' (flM F c)) {p p' : ℤ × B → ℂ}
    (hq : (fun i => p' (x' i)) = flS F c fun i => p (x i)) (h1 : ∀ i, 0 ≤ (p' (x' i)).re) (h2 : ∀ i, 0 ≤ -(p (x i)).im) : ∃ z, RelA hM χ hm2 hst v D' p' z ∧ RelB hM χ hm2 hst (-1) v D p z := by
  obtain ⟨A, A', a, a', f1, f2, lk, hN⟩ := h
  have ha := f1.lst hM χ hst
  have ha' := f2.lst hM χ hst
  obtain ⟨C, b, t⟩ := Tu_ex hM χ hm2 hst (f1.memF hM χ hm2 hst) ha
  have hb := t.lst hM χ hst ha
  have t0 := t
  rcases t with ⟨s, -⟩ | ⟨-, t1, t2, t3⟩
  · norm_num at s
  have lk2 : LK χ st m A' C := (lk_RF hM χ hm2 hst lk.2.1 t1).1 (by rw [t2]; exact lk)
  have hH : ∀ i k, hV χ st m (A' : Set Cl) (a' i) (a k) = flM F c i k := fun i k => by
    let H : Matrix B B ℝ := fun i k => hV χ st m (A' : Set Cl) (a' i) (a k)
    have e1 : flM F c * H = 1 := by
      ext i k
      rw [Matrix.mul_apply, Matrix.one_apply, ← lkg (P := PP) lk ha ha' i k]
      exact Finset.sum_congr rfl fun j _ => by rw [← hN]; rfl
    have e2 : H = flM F c := by
      calc H = (flM F c * flM F c) * H := by rw [flM_sq, one_mul]
        _ = flM F c := by rw [mul_assoc, e1, mul_one]
    exact congrFun (congrFun e2 i) k
  have hg : ∀ i k, gV χ st m (A' : Set Cl) (a' i) (b k) = -1 * flM F c i k := fun i k => by
    have h3 := (rot12 hM χ hm2 hst lk2 (ha'.mem i) (t3 k).1).2
    rw [(t3 k).2, hH] at h3
    linarith
  obtain ⟨z, -, z1, z2⟩ := key0 (P := PP) (w := fun i => p' (x' i)) (u := fun i => p (x i)) lk2 ha' hb (σ := -1) (by norm_num) (N := flM F c) hg
    (fun i => by have := hq; rw [← flM_ap] at this; exact congrFun this i) h1 (fun i => by rw [neg_one_mul]; exact h2 i)
  exact ⟨z, ⟨x', A', a', f2, z1⟩, ⟨x, A, a, C, b, f1, t0, z2⟩⟩

end Conc

end STARM

end

section

namespace STARM

open Topology Filter

open FLATCHARTS (PM)

open ODDEND (roA NA NB)

section Rad

variable {X E I : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} [Fintype I] [DecidableEq I]

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

def ek (k : I) : I → ℂ := fun i => if i = k then 1 else 0

include c1 c2 in
/-- one radius for all lists of all facets -/
theorem rad_abs {U : Set E} (hU : IsOpen U) {z₀ : E} (h0 : z₀ ∈ U) {T : (I → ℂ) → I → ℂ} (hT : Continuous T) (Q : Finset X → (I → X) → I → Prop)
    (hQ : ∀ A a k, Q A a k → A ∈ P.F ∧ Lst A a ∧ SU P A a z₀ (T (ek k))) : ∃ r > 0, ∀ A a k, Q A a k → ∀ z w, ‖w - ek k‖ < r → SU P A a z (T w) → z ∈ U := by
  classical
  have h1 : ∀ t : (I → P.V) × I, ∃ r > 0, ∀ A, Q A (fun i => (t.1 i : X)) t.2 → ∀ z w, ‖w - ek t.2‖ < r → SU P A (fun i => (t.1 i : X)) z (T w) → z ∈ U := fun ⟨a, k⟩ => by
    by_cases h : ∃ A, Q A (fun i => (a i : X)) k
    · obtain ⟨A, hA⟩ := h
      obtain ⟨u1, u2, u3⟩ := hQ _ _ _ hA
      obtain ⟨J, j1, -, j3⟩ := J_ex c1 c2 u1 u2
      have hc : Tendsto (fun w => J (T w)) (𝓝 (ek k)) (𝓝 z₀) := by
        have := (j1.comp hT).tendsto (ek k)
        rwa [show (J ∘ T) (ek k) = z₀ from j3 _ _ u3] at this
      obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (hU.mem_nhds h0))
      refine ⟨r, hr, fun A' hA' z w hw hz => ?_⟩
      have e : A' = A := by ext u; rw [(hQ _ _ _ hA').2.1.2 u, u2.2 u]
      subst e
      rw [← j3 z _ hz]; exact hb (by rw [dist_eq_norm]; exact hw)
    · exact ⟨1, one_pos, fun A hA => absurd ⟨A, hA⟩ h⟩
  choose r r0 hr using h1
  obtain ⟨s, s1, s2⟩ : ∃ s : ℝ, 0 < s ∧ ∀ t, s < r t := by
    have : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ ∀ t, s < r t :=
      Eventually.and self_mem_nhdsWithin (eventually_all.2 fun t => (gt_mem_nhds (r0 t) : ∀ᶠ s in 𝓝 (0 : ℝ), s < r t).filter_mono nhdsWithin_le_nhds)
    exact this.exists
  refine ⟨s, s1, fun A a k h z w hw hz => ?_⟩
  obtain ⟨u1, u2, -⟩ := hQ _ _ _ h
  exact hr (fun i => ⟨a i, PM.sub_V u1 (u2.mem i)⟩, k) A h z w (hw.trans (s2 _)) hz

end Rad

section Rot

variable {I : Type} [Fintype I] [DecidableEq I]

theorem ro_ap (t : ℝ) (w : I → ℂ) (j : I) : (roA t w j).re = Real.cos t * (w j).re - Real.sin t * (w j).im ∧ (roA t w j).im = Real.cos t * (w j).im + Real.sin t * (w j).re := by
  have e : roA t w j = (((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I) * w j := by
    show Complex.exp (t * Complex.I) * w j = _
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [e]
  generalize Real.cos t = a
  generalize Real.sin t = b
  constructor <;> simp

theorem cos_big {t : ℝ} (h : |t| ≤ 1 / 4) : 31 / 32 ≤ Real.cos t := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
  have h2 : t ^ 2 ≤ (1 / 4) ^ 2 := sq_le_sq' (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
  nlinarith

theorem sin_small {t : ℝ} (h : |t| ≤ 1 / 4) : |Real.sin t| ≤ 1 / 4 := (Real.abs_sin_le_abs (x := t)).trans h

theorem near_v {k : I} {w : I → ℂ} {d : ℝ} (h1 : ‖w k - 1‖ < d) (h2 : ∀ j, j ≠ k → ‖w j‖ < d) (hd : d ≤ 1) {t e : ℝ} (ht : |t| ≤ e) : ‖roA t w - ek k‖ < 2 * e + d := by
  have hd0 : 0 < d := (norm_nonneg _).trans_lt h1
  have he0 : 0 ≤ e := (abs_nonneg t).trans ht
  refine (pi_norm_lt_iff (by linarith)).2 fun j => ?_
  have hw : ‖w j‖ ≤ 2 ∧ ‖w j - ek k j‖ < d := by
    by_cases hj : j = k
    · subst hj
      have : ek j j = 1 := by simp [ek]
      rw [this]
      refine ⟨?_, h1⟩
      calc ‖w j‖ = ‖(w j - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖w j - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    · have : ek k j = 0 := by simp [ek, hj]
      rw [this, sub_zero]; exact ⟨by linarith [h2 j hj], h2 j hj⟩
  have e1 : (roA t w - ek k) j = (Complex.exp (Complex.I * t) - 1) * w j + (w j - ek k j) := by
    show Complex.exp (t * Complex.I) * w j - ek k j = _
    rw [mul_comm (t : ℂ)]; ring
  rw [e1]
  have h3 : ‖Complex.exp (Complex.I * t) - 1‖ ≤ |t| := Real.norm_exp_I_mul_ofReal_sub_one_le
  calc _ ≤ ‖(Complex.exp (Complex.I * t) - 1) * w j‖ + ‖w j - ek k j‖ := norm_add_le _ _
    _ < e * 2 + d := by
      rw [norm_mul]
      exact add_lt_add_of_le_of_lt (mul_le_mul (h3.trans ht) hw.1 (norm_nonneg _) he0) hw.2
    _ = 2 * e + d := by ring

/-- in the sector round the positive reals a small rotation keeps the real parts positive -/
theorem re_ro {k : I} {w : I → ℂ} {d t : ℝ} (h : w ∈ NA k d) (hd : d ≤ 1 / 4) (ht : |t| ≤ 1 / 4) (j : I) : 0 < (roA t w j).re := by
  have hs : |(w j).im| < 2 * (w j).re := by
    by_cases hj : j = k
    · subst hj
      have h1 := (Complex.abs_re_le_norm (w j - 1)).trans_lt h.1
      have h2 := (Complex.abs_im_le_norm (w j - 1)).trans_lt h.1
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h1 h2
      have := (abs_lt.1 h1).1
      linarith
    · exact (h.2 j hj).2
  rw [(ro_ap t w j).1]
  have hc := cos_big ht
  have h1 : Real.sin t * (w j).im ≤ 1 / 4 * (2 * (w j).re) := by
    calc _ ≤ |Real.sin t * (w j).im| := le_abs_self _
      _ = |Real.sin t| * |(w j).im| := abs_mul _ _
      _ ≤ _ := mul_le_mul (sin_small ht) hs.le (abs_nonneg _) (by norm_num)
  have h2 : 0 < (w j).re := by linarith [abs_nonneg (w j).im]
  nlinarith

/-- in the sector round `σ i` the rotation by the small angle `σ e` makes all `σ Im` positive -/
theorem im_ro {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {k : I} {w : I → ℂ} {d e : ℝ} (h : w ∈ NB σ k d) (he : 0 < e) (he1 : e ≤ 1 / 4) (hd : d ≤ e / 4) (j : I) : 0 < σ * (roA (σ * e) w j).im := by
  have hss : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs : σ * Real.sin (σ * e) = Real.sin e := by rcases hσ with rfl | rfl <;> simp
  have hc : Real.cos (σ * e) = Real.cos e := by rcases hσ with rfl | rfl <;> simp
  rw [(ro_ap _ w j).2, mul_add, ← mul_assoc, ← mul_assoc, hs, hc, mul_comm σ, mul_assoc]
  have hae : |e| ≤ 1 / 4 := by rw [abs_of_pos he]; exact he1
  have c0 := cos_big hae
  have c1 := Real.cos_le_one e
  have s0 := (abs_le.1 (sin_small hae)).2
  have s1 : e * (63 / 64) ≤ Real.sin e := by
    have h1 := Real.sin_gt_sub_cube he
    have h2 : e ^ 3 ≤ e * (1 / 16) := by
      have : e ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ he.le he1 2
      nlinarith
    linarith
  by_cases hj : j = k
  · subst hj
    have h1 := (Complex.abs_re_le_norm (w j - 1)).trans_lt h.1
    have h2 := (Complex.abs_im_le_norm (w j - 1)).trans_lt h.1
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h1 h2
    have h3 : |σ * (w j).im| < d := by rw [abs_mul]; rcases hσ with rfl | rfl <;> simpa using h2
    have h4 := (abs_lt.1 h1).1
    have h5 := (abs_lt.1 h3).1
    have h6 : -d ≤ Real.cos e * (σ * (w j).im) := by
      have : |Real.cos e * (σ * (w j).im)| ≤ 1 * d := by
        rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, c1⟩) h3.le (abs_nonneg _) (by norm_num)
      linarith [(abs_le.1 this).1]
    have h7 : 0 < Real.sin e := by linarith
    nlinarith
  · obtain ⟨-, h1⟩ := h.2 j hj
    have h2 : 0 < σ * (w j).im := by linarith [abs_nonneg (w j).re]
    have h3 : -(1 / 4 * (2 * (σ * (w j).im))) ≤ Real.sin e * (w j).re := by
      have : |Real.sin e * (w j).re| ≤ 1 / 4 * (2 * (σ * (w j).im)) := by
        rw [abs_mul]; exact mul_le_mul (sin_small hae) h1.le (abs_nonneg _) (by norm_num)
      linarith [(abs_le.1 this).1]
    nlinarith

end Rot

end STARM

end

section

namespace STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open HREALM (IsRealFormm)

open ODDEND (flS flM Fl0 BC flS_flS flM_ap flM_sq roA NA NB NrA NrB)

open ODDPLAN (VChart vray)

open TUBE (WallC Lab)

open COVERM (sm_TV TV)

open PERC (Joint jp)

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {u₀ : Orb cs}

/-- the point `ρ_1` on the vertex ray, in the coordinates of the fan -/
noncomputable def zv (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v : ℤ × B) : (B →₀ ℝ) × (B →₀ ℝ) := rv χ m false (cl χ st m v (lv χ v))

include hM hst hm2 in
theorem ek_pt {D : Set (ℤ × B)} {x : B → ℤ × B} {A : Finset Cl} {a : B → Cl} {k : B} (h : FA χ st m v D x A a) (hk : SL χ st m (x k) v) : SU PP A a (zv χ st m v) (ek k) := by
  have ha := h.lst hM χ hst
  have hF := h.memF hM χ hm2 hst
  obtain ⟨z, h1, h2, h3⟩ := pt_ex (P := PP) ((PP).self hF) ha ha (p := fun i => if i = k then 1 else 0) (q := fun _ => 0) (fun i => by split_ifs <;> norm_num) fun _ => le_rfl
  have e : z = zv χ st m v := by
    have e1 := h1.eq
    rw [ha.sum, ha.sum] at e1
    simp only [h2, h3, zero_smul, Finset.sum_const_zero, add_zero, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e1
    rw [e1]
    obtain ⟨y, f, u1, u2, u3, rfl⟩ := h
    obtain ⟨κ, hκ⟩ := hk
    have := FIVEFLIPS.vtx_lift hM χ hst u1 (u2.1 k) κ
    rw [← hκ, u3] at this
    show rv χ m false (vt χ st m x y k) = _
    unfold zv vt; rw [this]
  rw [← e]
  refine ⟨⟨A, h1⟩, fun i => ⟨?_, ?_⟩⟩
  · rw [h2]; unfold ek; split_ifs <;> simp
  · rw [PM.im_eq h1, ha.sum]
    simp only [h3, mul_zero, Finset.sum_const_zero]; unfold ek; split_ifs <;> simp

include hM hst hm2 in
theorem tu_mat {σ : ℝ} {A C : Finset Cl} {a b : B → Cl} (hA : A ∈ (PP).F) (ha : Lst A a) (t : Tu χ st m σ A a C b) : (PP).lk A C ∧ ∀ i k, (PP).g A (a i) (b k) = σ * if i = k then 1 else 0 := by
  have e : ∀ i k, (a i = a k) = (i = k) := fun i k => propext ⟨fun h => ha.1 h, fun h => by rw [h]⟩
  rcases t with ⟨rfl, rfl, rfl⟩ | ⟨rfl, t1, t2, t3⟩
  · refine ⟨(PP).self hA, fun i k => ((PP).gs hA _ (ha.mem i) _ (ha.mem k)).trans ?_⟩
    simp only [e, one_mul]
  · have lk : LK χ st m A A := (PP).self hA
    have lk2 : LK χ st m A C := (lk_RF hM χ hm2 hst lk.1 t1).1 (by rw [t2]; exact lk)
    refine ⟨lk2, fun i k => ?_⟩
    have h3 := (rot12 hM χ hm2 hst lk2 (ha.mem i) (t3 k).1).2
    have h4 : hV χ st m (A : Set Cl) (a i) (a k) = if a i = a k then 1 else 0 := (PP).hs hA _ (ha.mem i) _ (ha.mem k)
    rw [(t3 k).2, h4] at h3
    show gV χ st m (A : Set Cl) (a i) (b k) = _
    simp only [e] at h3
    linarith

include hM hst hm2 in
theorem radA (hV : VChart cs χ st m R Hb v Θ) : ∃ r > 0, ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨r, r0, hr⟩ := rad_abs (P := PP) c1 c2 (U := toVC cs ⁻¹' Θ.source) (Θ.open_source.preimage (TV cs).continuous) (z₀ := zv χ st m v) hV.src (T := id) continuous_id
    (fun A a k => ∃ D x, FA χ st m v D x A a ∧ SL χ st m (x k) v) fun A a k ⟨D, x, h1, h2⟩ => ⟨h1.memF hM χ hm2 hst, h1.lst hM χ hst, ek_pt hM χ hm2 hst h1 h2⟩
  exact ⟨r, r0, fun D x A a k h1 h2 z w h3 h4 => hr A a k ⟨D, x, h1, h2⟩ z w h3 h4⟩

include hM hst hm2 in
theorem radB (hV : VChart cs χ st m R Hb v Θ) {σ : ℝ} (hσ : σ * σ = 1) :
    ∃ r > 0, ∀ D x A a C b k, FA χ st m v D x A a → Tu χ st m σ A a C b → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU (PP).dual C b z (tn σ w) → toVC cs z ∈ Θ.source := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨r, r0, hr⟩ := rad_abs (P := (PP).dual) c2 c1 (U := toVC cs ⁻¹' Θ.source) (Θ.open_source.preimage (TV cs).continuous) (z₀ := zv χ st m v) hV.src (T := tn σ) (tn_cont σ)
    (fun C b k => ∃ D x A a, FA χ st m v D x A a ∧ Tu χ st m σ A a C b ∧ SL χ st m (x k) v) fun C b k ⟨D, x, A, a, h1, t, h2⟩ => by
      have hA := h1.memF hM χ hm2 hst
      have ha := h1.lst hM χ hst
      obtain ⟨u1, u2⟩ := tu_mat hM χ hm2 hst hA ha t
      refine ⟨t.memF hM χ hm2 hst hA, t.lst hM χ hst ha, ?_⟩
      refine key (P := PP) c1 c2 u1 ha (t.lst hM χ hst ha) hσ (N := fun i k => if i = k then 1 else 0) u2 (w := ek k) (fun i => ?_) (fun i => ?_) (ek_pt hM χ hm2 hst h1 h2)
      · simp [apply_ite Complex.ofReal, ite_mul]
      · unfold ek; split_ifs <;> simp
  exact ⟨r, r0, fun D x A a C b k h1 t h2 z w h3 h4 => hr C b k ⟨D, x, A, a, h1, t, h2⟩ z w h3 h4⟩

/-- the value of the chart in the coordinates of the cluster `D`, on the closed star -/
noncomputable def Va (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) (u₀ : Orb cs) (v : ℤ × B) (D : Set (ℤ × B)) (p : ℤ × B → ℂ) : Orb cs := by
  classical exact if h : ∃ z, RelA hM χ hm2 hst v D p z then Th Θ u₀ h.choose else u₀

/-- the same on the closed turned star -/
noncomputable def Vb (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) (u₀ : Orb cs) (σ : ℝ) (v : ℤ × B) (D : Set (ℤ × B)) (p : ℤ × B → ℂ) : Orb cs := by
  classical exact if h : ∃ z, RelB hM χ hm2 hst σ v D p z then Th Θ u₀ h.choose else u₀

theorem Va_eq (hV : VChart cs χ st m R Hb v Θ) {D : Set (ℤ × B)} (hD : IsCl χ st m D) (hv : v ∈ D) {p : ℤ × B → ℂ} (hp : Lab χ st m D p) {z : (B →₀ ℝ) × (B →₀ ℝ)}
    (h : RelA hM χ hm2 hst v D p z) : Va hM χ hm2 hst Θ u₀ v D p = Th Θ u₀ z := by
  have h' : ∃ z, RelA hM χ hm2 hst v D p z := ⟨z, h⟩
  unfold Va; rw [dite_eq_left h']; exact RelA_ind hM χ hm2 hst hV hD hv hp h h'.choose_spec

theorem Vb_eq (hV : VChart cs χ st m R Hb v Θ) {σ : ℝ} {D : Set (ℤ × B)} (hD : IsCl χ st m D) (hv : v ∈ D) {p : ℤ × B → ℂ} (hp : Lab χ st m D p) {z : (B →₀ ℝ) × (B →₀ ℝ)}
    (h : RelB hM χ hm2 hst σ v D p z) : Vb hM χ hm2 hst Θ u₀ σ v D p = Th Θ u₀ z := by
  have h' : ∃ z, RelB hM χ hm2 hst σ v D p z := ⟨z, h⟩
  unfold Vb; rw [dite_eq_left h']; exact RelB_ind hM χ hm2 hst hV hD hv hp h h'.choose_spec

/-- the rotation of the coordinates on the labels -/
noncomputable def ro (t : ℝ) (p : ℤ × B → ℂ) : ℤ × B → ℂ := fun e => Complex.exp (t * Complex.I) * p e

theorem ro_x (t : ℝ) (p : ℤ × B → ℂ) (x : B → ℤ × B) : (fun i => ro t p (x i)) = roA t fun i => p (x i) := rfl

theorem ro_lab {D : Set (ℤ × B)} {p : ℤ × B → ℂ} (hp : Lab χ st m D p) (t : ℝ) : Lab χ st m D (ro t p) := fun a ha => by unfold ro; rw [hp a ha]

theorem two_le_of (h : 2 ≤ Fintype.card B) (k : B) : ∃ j, j ≠ k := by
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.1 h
  exact exists_ne k

include hM hst hm2 in
/-- **THE STAR AT `v`** from a vertex chart -/
theorem star_v (hB : 2 ≤ Fintype.card B) (hR : IsRealFormm cs χ m R) (hv : IsPl χ v) (hV : VChart cs χ st m R Hb v Θ) {Q : ℝ → Orb cs → Orb cs} (hQ : RAY.ActSys (RAYM.Flm cs χ m R) roA Q) (u₀ : Orb cs) :
    ∃ (d : ℝ) (Γ : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs), ODDEND.Star χ st m (RAYM.Flm cs χ m R) v d Γ ∧ ODDEND.StarJ χ st m v d Γ ∧
      ∀ p, Lab χ st m (Joint χ st m v.1 ∅) p → NrA χ st m v d (Joint χ st m v.1 ∅) p → Hb (Joint χ st m v.1 ∅) p = Γ (Joint χ st m v.1 ∅) p := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨r1, r10, hr1⟩ := radA hM χ hm2 hst hV
  obtain ⟨r2, r20, hr2⟩ := radB hM χ hm2 hst hV (σ := 1) (by norm_num)
  obtain ⟨r3, r30, hr3⟩ := radB hM χ hm2 hst hV (σ := -1) (by norm_num)
  obtain ⟨e, e0, e1, e2, e3, e4⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 4 ∧ 2 * e + e / 4 ≤ r1 ∧ 2 * e + e / 4 ≤ r2 ∧ 2 * e + e / 4 ≤ r3 := by
    refine ⟨min (1 / 4) (min (r1 / 4) (min (r2 / 4) (r3 / 4))), by positivity, min_le_left _ _, ?_, ?_, ?_⟩
    · have := (min_le_right (1 / 4 : ℝ) (min (r1 / 4) (min (r2 / 4) (r3 / 4)))).trans (min_le_left _ _); linarith
    · have := ((min_le_right (1 / 4 : ℝ) (min (r1 / 4) (min (r2 / 4) (r3 / 4)))).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
    · have := ((min_le_right (1 / 4 : ℝ) (min (r1 / 4) (min (r2 / 4) (r3 / 4)))).trans (min_le_right _ _)).trans (min_le_right _ _); linarith
  set d : ℝ := e / 4 with hd
  have d0 : 0 < d := by positivity
  have d1 : d ≤ 1 / 4 := by linarith
  have ae : |e| ≤ 1 / 4 := by rw [abs_of_pos e0]; exact e1
  have fa : ∀ D, IsCl χ st m D → v ∈ D → ∀ x, Enu χ st m D x → ∀ k, SL χ st m (x k) v → ∃ Fa : (B → ℂ) → Orb cs,
      (∀ w, (∀ i, 0 < (w i).re) → ‖w - ek k‖ < r1 → RAYM.Flm cs χ m R Fa w) ∧ ∀ p, Lab χ st m D p → (∀ i, 0 ≤ (p (x i)).re) → Va hM χ hm2 hst Θ u₀ v D p = Fa fun i => p (x i) := by
    intro D hD hvD x hx k hk
    obtain ⟨A, -, a, -, h1, -⟩ := FL_self hM χ hm2 hst hD hvD hx
    obtain ⟨J, j1, j2, -⟩ := J_ex (P := PP) c1 c2 (h1.memF hM χ hm2 hst) (h1.lst hM χ hst)
    refine ⟨fun w => Th Θ u₀ (J w), fun w hw hwr => ?_, fun p hp hp0 => Va_eq hM χ hm2 hst hV hD hvD hp ⟨x, A, a, h1, j2 _ hp0⟩⟩
    have h1' := h1
    obtain ⟨y, f, u1, u2, u3, rfl⟩ := h1
    have hN : IsOpen {w : B → ℂ | (∀ i, 0 < (w i).re) ∧ ‖w - ek k‖ < r1} := by
      have o1 : IsOpen {w : B → ℂ | ‖w - ek k‖ < r1} := isOpen_lt (by fun_prop) continuous_const
      have o2 : IsOpen {w : B → ℂ | ∀ i, 0 < (w i).re} := by
        rw [show {w : B → ℂ | ∀ i, 0 < (w i).re} = ⋂ i, {w | 0 < (w i).re} by ext; simp]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
      exact o2.inter o1
    exact flm_star χ hM hm2 hst hR hV u1 u2 j1 j2 hN (fun w hw => hw.1) (fun w hw => hr1 D x A _ k h1' hk _ w hw.2 (j2 w fun i => (hw.1 i).le)) w ⟨hw, hwr⟩
  have fb : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ D, IsCl χ st m D → v ∈ D → ∀ x, Enu χ st m D x → ∀ k, SL χ st m (x k) v → ∃ Fb : (B → ℂ) → Orb cs,
      (∀ w, (∀ i, 0 < σ * (w i).im) → ‖w - ek k‖ < 2 * e + d → RAYM.Flm cs χ m R Fb w) ∧ ∀ p, Lab χ st m D p → (∀ i, 0 ≤ σ * (p (x i)).im) → Vb hM χ hm2 hst Θ u₀ σ v D p = Fb fun i => p (x i) := by
    intro σ hσ D hD hvD x hx k hk
    have hss : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨A, -, a, -, h1, -⟩ := FL_self hM χ hm2 hst hD hvD hx
    have hF := h1.memF hM χ hm2 hst
    have ha := h1.lst hM χ hst
    obtain ⟨C, b, t⟩ : ∃ C b, Tu χ st m σ A a C b := by
      rcases hσ with rfl | rfl
      · exact ⟨A, a, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · exact Tu_ex hM χ hm2 hst hF ha
    obtain ⟨J, j1, j2, -⟩ := J_ex (P := (PP).dual) c2 c1 (t.memF hM χ hm2 hst hF) (t.lst hM χ hst ha)
    refine ⟨fun w => Th Θ u₀ (J (tn σ w)), fun w hw hwr => ?_, fun p hp hp0 => Vb_eq hM χ hm2 hst hV hD hvD hp ⟨x, A, a, C, b, h1, t, j2 _ hp0⟩⟩
    have hN : IsOpen {w : B → ℂ | (∀ i, 0 < σ * (w i).im) ∧ ‖w - ek k‖ < 2 * e + d} := by
      have o1 : IsOpen {w : B → ℂ | ‖w - ek k‖ < 2 * e + d} := isOpen_lt (by fun_prop) continuous_const
      have o2 : IsOpen {w : B → ℂ | ∀ i, 0 < σ * (w i).im} := by
        rw [show {w : B → ℂ | ∀ i, 0 < σ * (w i).im} = ⋂ i, {w | 0 < σ * (w i).im} by ext; simp]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
      exact o2.inter o1
    refine flm_dual χ hM hm2 hst hR hV (t.memF hM χ hm2 hst hF) (t.lst hM χ hst ha) j1 j2 hss hN (fun w hw => hw.1) (fun w hw => ?_) w ⟨hw, hwr⟩
    have h5 := j2 (tn σ w) fun i => (hw.1 i).le
    rcases hσ with rfl | rfl
    · exact hr2 D x A a C b k h1 t hk _ w (hw.2.trans_le e3) h5
    · exact hr3 D x A a C b k h1 t hk _ w (hw.2.trans_le e4) h5
  have ex_k : ∀ D, v ∈ D → ∀ x, Enu χ st m D x → ∃ k, SL χ st m (x k) v := fun D hvD x hx => (hx.2 v hvD).exists
  have nv : ∀ {k : B} {w : B → ℂ}, (‖w k - 1‖ < d ∧ ∀ j, j ≠ k → ‖w j‖ < d) → ∀ t : ℝ, |t| ≤ e → ‖roA t w - ek k‖ < 2 * e + d := fun h t ht => near_v h.1 h.2 (by linarith) ht
  have rotA : ∀ D, IsCl χ st m D → v ∈ D → ∀ p, Lab χ st m D p → NrA χ st m v d D p → ∀ t : ℝ, |t| ≤ e → Va hM χ hm2 hst Θ u₀ v D p = Q (-t) (Va hM χ hm2 hst Θ u₀ v D (ro t p)) := by
    intro D hD hvD p hp hn t ht
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hD
    obtain ⟨k, hk⟩ := ex_k D hvD x hx
    obtain ⟨Fa, a1, a2⟩ := fa D hD hvD x hx k hk
    have hw := (ODDEND.nrA_iff hM χ hst hD.1 hx hvD hk hp).1 hn
    have pos : ∀ s : ℝ, |s| ≤ e → ∀ i, 0 < (roA s (fun i => p (x i)) i).re := fun s hs i => re_ro hw d1 (hs.trans e1) i
    have p0 : ∀ i, 0 ≤ (p (x i)).re := fun i => by
      have := pos 0 (by simpa using e0.le) i
      rw [hQ.A0] at this; exact this.le
    rw [a2 p hp p0, a2 (ro t p) (ro_lab χ hp t) fun i => (pos t ht i).le, ro_x]
    have h5 := hQ.along (f := Fa) (w := fun i => p (x i)) (t := -t) fun s hs => by
      have hs' : |-s| ≤ e := by
        rw [abs_neg]
        have := Set.abs_sub_left_of_mem_uIcc hs
        rw [sub_zero, sub_zero, abs_neg] at this; exact this.trans ht
      exact a1 _ (pos _ hs') ((nv ⟨hw.1, fun j hj => (hw.2 j hj).1⟩ _ hs').trans_le e2)
    rw [neg_neg] at h5
    exact h5.symm
  have posB : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ D, IsCl χ st m D → v ∈ D → ∀ p, Lab χ st m D p → NrB χ st m σ v d D p → ∀ x, Enu χ st m D x → ∀ i, 0 < σ * (ro (σ * e) p (x i)).im := by
    intro σ hσ D hD hvD p hp hn x hx i
    obtain ⟨k, hk⟩ := ex_k D hvD x hx
    have hw := (ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1 hn
    exact im_ro hσ hw e0 e1 le_rfl i
  have posA : ∀ D, IsCl χ st m D → v ∈ D → ∀ p, Lab χ st m D p → NrA χ st m v d D p → ∀ t : ℝ, |t| ≤ e → ∀ x, Enu χ st m D x → ∀ i, 0 < (ro t p (x i)).re := by
    intro D hD hvD p hp hn t ht x hx i
    obtain ⟨k, hk⟩ := ex_k D hvD x hx
    exact re_ro ((ODDEND.nrA_iff hM χ hst hD.1 hx hvD hk hp).1 hn) d1 (ht.trans e1) i
  have ae1 : |e| ≤ e := (abs_of_pos e0).le
  have ae2 : |(-e)| ≤ e := by rw [abs_neg]; exact ae1
  have fro : ∀ (F : Finset B) (c : B → B → ℝ) (x x' : B → ℤ × B) (p p' : ℤ × B → ℂ), ((fun i => p' (x' i)) = flS F c fun i => p (x i)) → ∀ t : ℝ, (fun i => ro t p' (x' i)) = flS F c fun i => ro t p (x i) := fun F c x x' p p' h t => by
    rw [ro_x, ro_x, h]; exact (ODDEND.flS_smul F c _ _).symm
  have over1 : ∀ D D', IsCl χ st m D → IsCl χ st m D' → v ∈ D → v ∈ D' → ∀ x x' F c, Enu χ st m D x → Enu χ st m D' x' → FL χ st m v D D' x x' (flM F c) → ∀ p p', Lab χ st m D p → Lab χ st m D' p' →
      ((fun i => p' (x' i)) = flS F c fun i => p (x i)) → NrA χ st m v d D p → NrB χ st m 1 v d D' p' → Va hM χ hm2 hst Θ u₀ v D p = Q (-e) (Vb hM χ hm2 hst Θ u₀ 1 v D' (ro e p')) := by
    intro D D' hD hD' hvD hvD' x x' F c hx hx' hFL p p' hp hp' hq hn hn'
    have hb := posB 1 (Or.inl rfl) D' hD' hvD' p' hp' hn' x' hx'
    simp only [one_mul] at hb
    obtain ⟨z, z1, z2⟩ := rel_next hM χ hm2 hst hFL (fro F c x x' p p' hq e) (fun i => (posA D hD hvD p hp hn e ae1 x hx i).le) fun i => (hb i).le
    rw [rotA D hD hvD p hp hn e ae1, Va_eq hM χ hm2 hst hV hD hvD (ro_lab χ hp e) z1, Vb_eq hM χ hm2 hst hV hD' hvD' (ro_lab χ hp' e) z2]
  have over2 : ∀ D D', IsCl χ st m D → IsCl χ st m D' → v ∈ D → v ∈ D' → ∀ x x' F c, Enu χ st m D x → Enu χ st m D' x' → FL χ st m v D D' x x' (flM F c) → ∀ p p', Lab χ st m D p → Lab χ st m D' p' →
      ((fun i => p' (x' i)) = flS F c fun i => p (x i)) → NrB χ st m (-1) v d D p → NrA χ st m v d D' p' → Va hM χ hm2 hst Θ u₀ v D' p' = Q e (Vb hM χ hm2 hst Θ u₀ (-1) v D (ro (-e) p)) := by
    intro D D' hD hD' hvD hvD' x x' F c hx hx' hFL p p' hp hp' hq hn hn'
    have hb := posB (-1) (Or.inr rfl) D hD hvD p hp hn x hx
    simp only [neg_one_mul] at hb
    obtain ⟨z, z1, z2⟩ := rel_prev hM χ hm2 hst hFL (fro F c x x' p p' hq (-e)) (fun i => (posA D' hD' hvD' p' hp' hn' (-e) ae2 x' hx' i).le) fun i => (hb i).le
    rw [rotA D' hD' hvD' p' hp' hn' (-e) ae2, Va_eq hM χ hm2 hst hV hD' hvD' (ro_lab χ hp' (-e)) z1, Vb_eq hM χ hm2 hst hV hD hvD (ro_lab χ hp (-e)) z2, neg_neg]
  have triv : ∀ D, IsCl χ st m D → v ∈ D → ∀ x, Enu χ st m D x → FL χ st m v D D x x (flM ∅ fun _ _ => 0) := fun D hD hvD x hx => by
    have := FL_self hM χ hm2 hst hD hvD hx
    rwa [show (fun i k : B => if i = k then (1 : ℝ) else 0) = flM ∅ (fun _ _ => 0) by funext i k; simp [flM, eq_comm]] at this
  have triv2 : ∀ w : B → ℂ, w = flS ∅ (fun _ _ => 0) w := fun w => by funext i; simp [flS]
  let Γ : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs := fun D p => if NrA χ st m v d D p then Va hM χ hm2 hst Θ u₀ v D p else
    if NrB χ st m 1 v d D p then Q (-e) (Vb hM χ hm2 hst Θ u₀ 1 v D (ro e p)) else Q e (Vb hM χ hm2 hst Θ u₀ (-1) v D (ro (-e) p))
  have g1 : ∀ D p, NrA χ st m v d D p → Γ D p = Va hM χ hm2 hst Θ u₀ v D p := fun D p h => ite_eq_left h
  have g2 : ∀ D, IsCl χ st m D → v ∈ D → ∀ p, Lab χ st m D p → NrB χ st m 1 v d D p → Γ D p = Q (-e) (Vb hM χ hm2 hst Θ u₀ 1 v D (ro e p)) := fun D hD hvD p hp h => by
    by_cases h1 : NrA χ st m v d D p
    · obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hD
      rw [g1 D p h1]; exact over1 D D hD hD hvD hvD x x _ _ hx hx (triv D hD hvD x hx) p p hp hp (triv2 _) h1 h
    · exact (ite_eq_right h1).trans (ite_eq_left h)
  have g3 : ∀ D, IsCl χ st m D → v ∈ D → ∀ p, Lab χ st m D p → NrB χ st m (-1) v d D p → Γ D p = Q e (Vb hM χ hm2 hst Θ u₀ (-1) v D (ro (-e) p)) := fun D hD hvD p hp h => by
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hD
    by_cases h1 : NrA χ st m v d D p
    · rw [g1 D p h1]; exact over2 D D hD hD hvD hvD x x _ _ hx hx (triv D hD hvD x hx) p p hp hp (triv2 _) h h1
    · refine (ite_eq_right h1).trans (ite_eq_right fun h2 => ?_)
      obtain ⟨k, hk⟩ := ex_k D hvD x hx
      obtain ⟨j, hj⟩ := two_le_of hB k
      have h3 := (((ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1 h).2 j hj).2
      have h4 := (((ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1 h2).2 j hj).2
      have h5 := abs_nonneg (p (x j)).re
      simp only at h3 h4
      linarith
  refine ⟨d, Γ, ⟨d0, by linarith, fun D hD hvD x hx => ?_, fun D D' b b' c hW hvD hvD' p p' hp hp' q1 q2 hn hn' => ?_, fun D D' b b' c hW hvD hvD' p p' hp hp' q1 q2 hn hn' => ?_⟩,
    fun s S S' c hS hc hvD hvD' p p' hp hp' hq => ⟨fun hn hn' => ?_, fun hn hn' => ?_⟩, fun p hp hn => ?_⟩
  ·
    obtain ⟨k, hk⟩ := ex_k D hvD x hx
    obtain ⟨Fa, a1, a2⟩ := fa D hD hvD x hx k hk
    obtain ⟨F1, b1, b2⟩ := fb 1 (Or.inl rfl) D hD hvD x hx k hk
    obtain ⟨F2, k1, k2⟩ := fb (-1) (Or.inr rfl) D hD hvD x hx k hk
    let G : (B → ℂ) → Orb cs := fun w => Γ D (ODDEND.ex χ st m x w)
    have exl : ∀ w, Lab χ st m D (ODDEND.ex χ st m x w) := fun w => ODDEND.ex_lab hM χ hst hD.1 hx w
    have exx : ∀ w, (fun i => ODDEND.ex χ st m x w (x i)) = w := fun w => ODDEND.ex_x hM χ hst hx w
    have G1 : ∀ w ∈ NA k d, G w = Fa w := fun w hw => by
      have hn : NrA χ st m v d D (ODDEND.ex χ st m x w) := (ODDEND.nrA_iff hM χ hst hD.1 hx hvD hk (exl w)).2 (by rw [exx]; exact hw)
      show Γ D _ = _
      rw [g1 D _ hn, a2 _ (exl w) fun i => ?_, exx]
      have := posA D hD hvD _ (exl w) hn 0 (by simpa using e0.le) x hx i
      have h0 : ro 0 (ODDEND.ex χ st m x w) (x i) = ODDEND.ex χ st m x w (x i) := by simp [ro]
      rw [h0] at this; exact this.le
    have G2 : ∀ w ∈ NB 1 k d, G w = Q (-e) (F1 (roA e w)) := fun w hw => by
      have hn : NrB χ st m 1 v d D (ODDEND.ex χ st m x w) := (ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk (exl w)).2 (by rw [exx]; exact hw)
      show Γ D _ = _
      have hb := posB 1 (Or.inl rfl) D hD hvD _ (exl w) hn x hx
      rw [one_mul] at hb
      rw [g2 D hD hvD _ (exl w) hn, b2 _ (ro_lab χ (exl w) e) fun i => (hb i).le, ro_x, exx]
    have G3 : ∀ w ∈ NB (-1) k d, G w = Q e (F2 (roA (-e) w)) := fun w hw => by
      have hn : NrB χ st m (-1) v d D (ODDEND.ex χ st m x w) := (ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk (exl w)).2 (by rw [exx]; exact hw)
      show Γ D _ = _
      have hb := posB (-1) (Or.inr rfl) D hD hvD _ (exl w) hn x hx
      rw [neg_one_mul] at hb
      rw [g3 D hD hvD _ (exl w) hn, k2 _ (ro_lab χ (exl w) (-e)) fun i => (hb i).le, ro_x, exx]
    have GF : ∀ w, w ∈ NA k d ∨ w ∈ NB 1 k d ∨ w ∈ NB (-1) k d → RAYM.Flm cs χ m R G w := by
      rintro w (hw | hw | hw)
      · have h1 : RAYM.Flm cs χ m R Fa w := by
          have h2 := re_ro hw d1 (t := 0) (by norm_num)
          have h3 := nv ⟨hw.1, fun j hj => (hw.2 j hj).1⟩ 0 (by simpa using e0.le)
          rw [hQ.A0] at h2 h3
          exact a1 w h2 (h3.trans_le e2)
        exact h1.congr (by filter_upwards [(ODDEND.NA_open k d).mem_nhds hw] with w' hw' using (G1 w' hw').symm)
      · have h2 := im_ro (Or.inl rfl) hw e0 e1 le_rfl
        have h3 := nv ⟨hw.1, fun j hj => (hw.2 j hj).1⟩ e ae1
        rw [one_mul] at h2
        have h1 := hQ.move F1 w (-e) (by rw [neg_neg]; exact b1 _ h2 h3)
        rw [neg_neg] at h1
        exact h1.congr (by filter_upwards [(ODDEND.NB_open 1 k d).mem_nhds hw] with w' hw' using (G2 w' hw').symm)
      · have h2 := im_ro (Or.inr rfl) hw e0 e1 le_rfl
        have h3 := nv ⟨hw.1, fun j hj => (hw.2 j hj).1⟩ (-e) ae2
        rw [neg_one_mul] at h2
        have h1 := hQ.move F2 w e (k1 _ h2 h3)
        exact h1.congr (by filter_upwards [(ODDEND.NB_open (-1) k d).mem_nhds hw] with w' hw' using (G3 w' hw').symm)
    refine ⟨G, fun p hp hn => ⟨GF _ ?_, ?_⟩⟩
    · exact hn.imp (ODDEND.nrA_iff hM χ hst hD.1 hx hvD hk hp).1 (Or.imp (ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1 (ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1)
    · rcases hn with hn | hn | hn
      · have h0 : ∀ i, 0 ≤ (p (x i)).re := fun i => by
          have := posA D hD hvD p hp hn 0 (by simpa using e0.le) x hx i
          have h0 : ro 0 p (x i) = p (x i) := by simp [ro]
          rw [h0] at this; exact this.le
        rw [g1 D p hn, a2 p hp h0, G1 _ ((ODDEND.nrA_iff hM χ hst hD.1 hx hvD hk hp).1 hn)]
      · have hb := posB 1 (Or.inl rfl) D hD hvD p hp hn x hx
        rw [one_mul] at hb
        rw [g2 D hD hvD p hp hn, b2 _ (ro_lab χ hp e) fun i => (hb i).le, ro_x, G2 _ ((ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1 hn)]
      · have hb := posB (-1) (Or.inr rfl) D hD hvD p hp hn x hx
        rw [neg_one_mul] at hb
        rw [g3 D hD hvD p hp hn, k2 _ (ro_lab χ hp (-e)) fun i => (hb i).le, ro_x, G3 _ ((ODDEND.nrB_iff hM χ hst hD.1 hx hvD hk hp).1 hn)]
  ·
    obtain ⟨x, i, hx, hi, hx', hFL⟩ := wall_FL hM χ hm2 hst hW hvD hvD'
    have hD' := (TUBE.wc_facts hM χ hm hst hW).1
    rw [g1 D p hn, g2 D' hD' hvD' p' hp' hn']
    exact over1 D D' hW.clu hD' hvD hvD' _ _ _ _ hx hx' hFL p p' hp hp' ((ODDEND.flp_iff hM χ hm hst hW hx hi hp hp').1 ⟨q1, q2⟩) hn hn'
  ·
    obtain ⟨x, i, hx, hi, hx', hFL⟩ := wall_FL hM χ hm2 hst hW hvD hvD'
    have hD' := (TUBE.wc_facts hM χ hm hst hW).1
    rw [g1 D' p' hn', g3 D hW.clu hvD p hp hn]
    exact (over2 D D' hW.clu hD' hvD hvD' _ _ _ _ hx hx' hFL p p' hp hp' ((ODDEND.flp_iff hM χ hm hst hW hx hi hp hp').1 ⟨q1, q2⟩) hn hn').symm
  ·
    have h3 := CLSLICE.three_le cs χ hM hB
    rw [g1 _ p hn, g2 _ (PERC.joint_cl hM χ hm hst s S') hvD' p' hp' hn']
    exact over1 _ _ (PERC.joint_cl hM χ hm hst s S) (PERC.joint_cl hM χ hm hst s S') hvD hvD' _ _ _ _ (ODDEND.jp_enu hM χ hm hst s S) (ODDEND.jp_enu hM χ hm hst s S') (joint_FL hM χ hm2 hst (by omega) hS hc hvD hvD') p p' hp hp' hq hn hn'
  ·
    have h3 := CLSLICE.three_le cs χ hM hB
    rw [g1 _ p' hn', g3 _ (PERC.joint_cl hM χ hm hst s S) hvD p hp hn]
    exact (over2 _ _ (PERC.joint_cl hM χ hm hst s S) (PERC.joint_cl hM χ hm hst s S') hvD hvD' _ _ _ _ (ODDEND.jp_enu hM χ hm hst s S) (ODDEND.jp_enu hM χ hm hst s S') (joint_FL hM χ hm2 hst (by omega) hS hc hvD hvD') p p' hp hp' hq hn hn').symm
  ·
    have hD := PERC.joint_cl hM χ hm hst v.1 ∅
    have hx := ODDEND.jp_enu hM χ hm hst v.1 ∅
    have hvD : v ∈ Joint χ st m v.1 ∅ := by
      have h1 := (PERC.jp_iff χ v.1 ∅ v).1 ⟨hv, Or.inr (Or.inl ⟨rfl, id⟩)⟩
      have h2 := hx.1 v.2
      rwa [← h1] at h2
    obtain ⟨k, hk⟩ := ex_k _ hvD _ hx
    obtain ⟨A, -, a, -, h1, -⟩ := FL_self hM χ hm2 hst hD hvD hx
    have hw := (ODDEND.nrA_iff hM χ hst hD.1 hx hvD hk hp).1 hn
    have pos : ∀ i, 0 < (p (jp χ v.1 ∅ i)).re := fun i => by
      have := posA _ hD hvD p hp hn 0 (by simpa using e0.le) _ hx i
      have h0 : ro 0 p (jp χ v.1 ∅ i) = p (jp χ v.1 ∅ i) := by simp [ro]
      rw [h0] at this; exact this
    have ha := h1.lst hM χ hst
    have hF := h1.memF hM χ hm2 hst
    obtain ⟨J, -, j2, -⟩ := J_ex (P := PP) c1 c2 hF ha
    have hz := j2 (fun i => p (jp χ v.1 ∅ i)) fun i => (pos i).le
    set z := J fun i => p (jp χ v.1 ∅ i)
    have hsrc : toVC cs z ∈ Θ.source := by
      refine hr1 _ _ A a k h1 hk z _ ?_ hz
      have h3 := nv ⟨hw.1, fun j hj => (hw.2 j hj).1⟩ 0 (by simpa using e0.le)
      rw [hQ.A0] at h3; exact h3.trans_le e2
    have hO : (PP).Off z := COVA.off_pos hF fun u hu => by obtain ⟨i, rfl⟩ := (ha.2 u).1 hu; rw [(hz.2 i).1]; exact pos i
    have hreg : Θ (toVC cs z) ∈ Reg cs := (hV.reg _ hsrc).2 ((COVERM.reg_off hM χ hm2 hst _).2 hO)
    rw [g1 _ p hn, Va_eq hM χ hm2 hst hV hD hvD hp ⟨_, A, a, h1, hz⟩, Th_of hsrc hreg]
    obtain ⟨y, f, u1, u2, u3, rfl⟩ := h1
    have hS : z ∈ Stc χ st m A := by rw [Stc_eq hM χ hm2 hst]; exact hz.1
    have hco : ∀ i, p (jp χ v.1 ∅ i) = QU χ st m A z (cl χ st m (jp χ v.1 ∅ i) (y (jp χ v.1 ∅ i))) := fun i => by
      rw [QU_eq hM χ hm2 hst]
      show _ = (((PP).psi z (vt χ st m (jp χ v.1 ∅) y i) : ℝ) : ℂ) + Complex.I * ((PP).im A z (vt χ st m (jp χ v.1 ∅) y i) : ℝ)
      rw [(hz.2 i).1, (hz.2 i).2]
      apply Complex.ext <;> simp
    exact hV.belt v.1 (Or.inl rfl) y f A _ u1 hx u3 _ hsrc hreg _ (flatCo χ hM hm2 hst u1 hx hS) (fun i => by rw [← hco]; exact pos i) p hp hco

end Conc

open ODDPLAN in
/-- **UNIT_STAR** at all levels `m ≥ 2`, uniform in `W`, from the vertex charts and the fan alone -/
theorem unitProof_STAR (E : ℕ → Prop) (hE : ∀ m, E m → 2 ≤ m) : UNIT_STAR E := by
  classical
  intro B W _ _ M _ _ cs hM h3 χ m hm st hst _ R Hb hb hv
  have hm2 := hE m hm
  have hR := hb.real
  obtain ⟨ω, p, c, x, hω, hp, -, hS, -, -, -⟩ := hb.anch
  obtain ⟨X, Φ, -, -, hΦ, hmv⟩ := FLOWM.unitProof_FLOWM B W M cs hM χ m (by omega) ω hω p hp (uS χ m) (fun j => by unfold uS; split_ifs <;> simp) R hR hS
  obtain ⟨Q, hQ, -⟩ := ODDEND.act_rot hR hΦ hmv
  obtain ⟨-, -, ⟨e⟩⟩ := COVERM.orb_top hM χ
  have h : ∀ v, ∃ (d : ℝ) (Γ : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs), IsPl χ v → ODDEND.Star χ st m (RAYM.Flm cs χ m R) v d Γ ∧ ODDEND.StarJ χ st m v d Γ ∧
      ∀ p, Lab χ st m (Joint χ st m v.1 ∅) p → NrA χ st m v d (Joint χ st m v.1 ∅) p → Hb (Joint χ st m v.1 ∅) p = Γ (Joint χ st m v.1 ∅) p := fun v => by
    by_cases hpv : IsPl χ v
    · obtain ⟨Θ, hΘ⟩ := hv v hpv
      obtain ⟨d, Γ, h⟩ := star_v hM χ hm2 hst (by omega) hR hpv hΘ hQ (oc cs e)
      exact ⟨d, Γ, fun _ => h⟩
    · exact ⟨0, fun _ _ => oc cs e, fun h => absurd h hpv⟩
  choose d Γ h using h
  exact ⟨d, Γ, fun v hv => ⟨(h v hv).1, (h v hv).2.1⟩, fun v hv p h1 h2 => (h v hv).2.2 p h1 h2⟩

end STARM

end

section

/-- **STAR FOR ALL LEVELS `m ≥ 2`**: the statement of the plan, for each set of levels without `m ≤ 1` -/
def UNIT_STARGE2 : Prop := ∀ E : ℕ → Prop, (∀ m, E m → 2 ≤ m) → ODDPLAN.UNIT_STAR E

theorem unitProof_STARGE2 : UNIT_STARGE2 := STARM.unitProof_STAR

/-- the form that `ODDPLAN.plan_odd_of_one` needs -/
theorem star_odd : ODDPLAN.UNIT_STAR fun m => Odd m ∧ 2 ≤ m := unitProof_STARGE2 _ fun _ h => h.2

end
