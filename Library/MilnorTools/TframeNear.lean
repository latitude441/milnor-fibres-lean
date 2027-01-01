/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ExpSmulSmul
public import Library.MilnorTools.FrameOfIndep
public import Library.MilnorTools.EquiSimple
public import Library.MilnorTools.FrameSmul

@[expose] public section

/-!
# A flat map on the full tube from two half-turn starts

HAND PROOF. (1) Belt of clusters. Start with the simple roots and the negative simple roots of the two colours, and apply the rotation `R`. Each label lies in some cluster `E_(2m)` of the belt (`EE_cover`), and the charts of two neighbours differ by a piecewise linear change (`EE_chg`, `EE_inv`).
(2) `hull0`: 0 is in the convex hull of finitely many cones of the belt. If not, a linear functional is positive on these cones. By (1) it is `≥ 0` on the column of each label. The nonnegative combinations of these columns are the full space, so the functional is `≥ 0` everywhere, and this is impossible.
(3) `spread`, `spread_re`: a flat map is homogeneous under the scaling flow. So a flat map with a real frame on an open set that meets each scaling line in an interval extends along these lines.
(4) `part_chain`: given the links between consecutive maps of the belt, (2) and the disc statement of the library (`Disc`) give one flat map near each purely imaginary point, and it agrees with each map of the belt. `part_full`: these local maps are glued, and the flow of (3) extends the result to the full tube.
(5) `link_ex`: the link of two neighbours comes from a joint at a face where the mirrors of one colour meet. There the coordinates are given by logarithmic parameters. Two branches of the logarithm agree if their angles differ by at most `π` (`branch`), and a shift by `2πi` does not change the point of the orbit space (`shift_eq`).
The numbers of the half turns are normalised to `2 cos(π/m_jk)`. (6) `bridge_of`, `bridge`: the parts together give the flat map for each edge basis, and all inputs are theorems of the library. So the bridge and the holomorphic form of the period statement hold for each irreducible finite `W` of rank at least 2, without a hypothesis.
The steps of (5) (`start_loc`, `full_loc`, `joint_U`, `link_ex`) are by long estimates of angles and sizes, which are in the code only.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

open REDUCE (HP)

open CLMAXI (IsFrame IsRealForm)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- **BASE**, for one colouring, with the scaling `s = 1`: a flat map on the full tube of the first cluster with the start value of ORTH. It is used for `χ` and for `QGFan.op χ`. -/
def BaseEx (p : B → (B → ℂ) → ℂ) : Prop := ∃ Γ₀, Base cs χ p (fun _ => 1) Γ₀

def Flow1 : Prop := ∀ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealForm cs χ R → ∃ Ψ : ℝ → Reg cs → Reg cs,
  (Continuous fun q : ℝ × Reg cs => Ψ q.1 q.2) ∧ (∀ e, Ψ 0 e = e) ∧ (∀ s t e, Ψ (s + t) e = Ψ s (Ψ t e)) ∧ (∀ (g : W) t e, Ψ t (g • e) = g • Ψ t e) ∧
    ∀ t₀ e, ∀ f ∈ R e, ∃ f' ∈ R (Ψ t₀ e), ∀ᶠ q : ℝ × Reg cs in 𝓝 (t₀, e), f' (vc cs (Ψ q.1 q.2).1) = ((f (vc cs q.2.1)).re : ℂ) + Complex.I * Real.exp (-q.1) * ((f (vc cs q.2.1)).im : ℂ)

/-- the numbers of the half turns (`CLHREAL.numbers`): the half turn of `p_k` through `D_j^±` is `p_k ± i d_jk p_j` -/
def HalfNum (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) : Prop :=
  (∀ j, d j j = 0) ∧ ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, CLHREAL.IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z)

/-- **NUM**: after one scaling `P_j = s_j p_j`, `s_j > 0`, the half turns are those of the diagram: the half turn of `P_k` through `D_j^±` is `P_k ± 2i cos(π / m_jk) P_j`. (For `m_jk = 2` this says `d_jk = 0`; for a bond it gives `d_jk d_kj = 4 cos²(π / m_jk)`.) -/
def Num (d : B → B → ℝ) : Prop := ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∀ j k, j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / M j k) * s j

/-- the values that belong to the parameter `t`: `e^(t_k)` at the nodes `k` of the colour `c`, `t_i` at the other nodes -/
noncomputable def Vt {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (t : B → ℂ) : B → ℂ := fun j => if χ.colour j = c then Complex.exp (t j) else t j

/-- the parameters near a face: `Re t_k < m` and `|Im t_k| < A` at the nodes of the colour `c`, `t_i` near the real number `v_i` at the other nodes -/
def JDom {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (v : B → ℝ) (m A δ : ℝ) : Set (B → ℂ) := {t | ∀ j, if χ.colour j = c then (t j).re < m ∧ |(t j).im| < A else ‖t j - v j‖ < δ}

/-- **JOINT** at the open face of the chamber where the mirrors of the nodes of the colour `c` meet. For all positive values `v_i` of the other nodes and each bound `A` of the arguments there is a continuous lift `X` on `JDom`, with a frame near each parameter, such that
(b) at a real parameter `t` the lift is the point `x` of the open chamber with `p(x) = V(t)`, and `p(X(t')) = V(t')` for all complex `t'` near `t`;
(d) if one `t_k`, `k` of the colour `c`, grows by `2πi` and at the same time each other `t_i` grows by `i d_ki e^(t_k)`, the point of `Orb` does not change. -/
def Joint (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) : Prop :=
  ∀ (c : Bool) (v : B → ℝ), (∀ j, 0 < v j) → ∀ A : ℝ, 0 < A → ∃ (m δ : ℝ) (X : (B → ℂ) → Reg cs), 0 < δ ∧ ContinuousOn X (JDom χ c v m A δ) ∧
    (∀ t ∈ JDom χ c v m A δ, ∃ g, IsFrame cs χ g (X t) ∧ ∀ᶠ t' in 𝓝 t, g (vc cs (X t').1) = Vt χ c t') ∧
    (∀ t ∈ JDom χ c v m A δ, (∀ j, (t j).im = 0) → (∃ x ∈ oCh M, vc cs (X t).1 = re2c x) ∧ ∀ᶠ t' in 𝓝 t, ∀ j, p j (vc cs (X t').1) = Vt χ c t' j) ∧
    ∀ t ∈ JDom χ c v m A δ, ∀ k, χ.colour k = c →
      (fun j => if j = k then t k + 2 * Real.pi * Complex.I else if χ.colour j = c then t j else t j + Complex.I * d k j * Complex.exp (t k)) ∈ JDom χ c v m A δ →
      oc cs (X fun j => if j = k then t k + 2 * Real.pi * Complex.I else if χ.colour j = c then t j else t j + Complex.I * d k j * Complex.exp (t k)) = oc cs (X t)

/-- the points `r + iλy` with `r` near `r₀`, `y` near `y₀` and `λ > 0` small -/
noncomputable def Nr (r₀ y₀ : B → ℝ) : Filter (B → ℂ) := Filter.map (fun q : (B → ℝ) × (B → ℝ) × ℝ => cx q.1 (q.2.2 • q.2.1)) (𝓝 r₀ ×ˢ (𝓝 y₀ ×ˢ 𝓝[>] (0 : ℝ)))

/-- **DISC**, in the form of a chain. `K_0, …, K_m` are open convex sets of directions; `f_i` is a flat map on an open set `D_i` that contains all `r + iλy`, `r` near `r₀`, `y` near a direction of `K_i`, `λ > 0` small; `K_i` and `K_(i+1)` have a common direction near which `f_i = f_(i+1)`;
and 0 is in the convex hull of all directions. Then there is a flat map near the real point `r₀` that agrees with each `f_i` near each direction of `K_i`. (The sets `K_i` may meet again later with other values of the maps: no single-valued map on the union is asked.) -/
def Disc : Prop := ∀ (r₀ : B → ℝ) (m : ℕ) (K : ℕ → Set (B → ℝ)) (D : ℕ → Set (B → ℂ)) (f : ℕ → (B → ℂ) → Orb cs),
  (∀ i ≤ m, IsOpen (K i) ∧ Convex ℝ (K i) ∧ IsOpen (D i) ∧ FlatOn cs χ (f i) (D i) ∧ ∀ y ∈ K i, ∀ᶠ w in Nr r₀ y, w ∈ D i) →
  (∀ i < m, ∃ y ∈ K i ∩ K (i + 1), ∀ᶠ w in Nr r₀ y, f i w = f (i + 1) w) →
  (0 : B → ℝ) ∈ convexHull ℝ (⋃ i ∈ Set.Iic m, K i) →
  ∃ (N : Set (B → ℂ)) (F : (B → ℂ) → Orb cs), IsOpen N ∧ cx r₀ 0 ∈ N ∧ FlatOn cs χ F N ∧ ∀ i ≤ m, ∀ y ∈ K i, ∀ᶠ w in Nr r₀ y, F w = f i w

end Def

def UNIT_CLBELT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ p, IsEdgeBasis cs χ ω p → ∀ d, HalfNum cs χ p d →
    BaseEx cs χ p → BaseEx cs (QGFan.op χ) p → Flow1 cs χ → Joint cs χ p d → Num (M := M) d → Disc cs χ →
    (∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∃ Γ₀, Base cs χ p s Γ₀ ∧ Bridge χ Γ₀) ∧ HolForm cs χ

end CLBELT

end

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists mem_ap)

open HXT41 (levIdx)

section Comb

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the shifted list `R ∘ a` -/
noncomputable def RR (χ : Bicolouring cs) (a : B → B →₀ ℝ) : B → B →₀ ℝ := fun j => Rphi χ (a j)

theorem up_val (b : Lbl cs) : (up χ b).1 = Rphi χ b.1 := rfl

/-- the shift as a permutation of the labels -/
noncomputable def upE (χ : Bicolouring cs) : Equiv.Perm (Lbl cs) := Equiv.ofBijective (up χ) (up_bij cs χ)

variable (hM : IsIrreducible M)

include hM

theorem RR_list {a : B → B →₀ ℝ} (ha : Lists χ a) : Lists χ (RR χ a) := FANDET.lists_R cs χ hM ha

theorem iter_list {a : B → B →₀ ℝ} (ha : Lists χ a) (n : ℕ) : Lists χ fun j => ((upE χ ^ n) (lab ha j)).1 := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    have h := RR_list hM ih
    refine (show (RR χ fun j => ((upE χ ^ n) (lab ha j)).1) = fun j => ((upE χ ^ (n + 1)) (lab ha j)).1 from funext fun j => ?_) ▸ h
    rw [pow_succ', Equiv.Perm.mul_apply]; rfl

/-- each list is the shift of a list -/
theorem pre_list {a : B → B →₀ ℝ} (ha : Lists χ a) : ∃ a', Lists χ a' ∧ RR χ a' = a := by
  refine ⟨_, iter_list hM ha (orderOf (upE χ) - 1), funext fun j => ?_⟩
  show (upE χ ((upE χ ^ (orderOf (upE χ) - 1)) (lab ha j))).1 = a j
  rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]; rfl

theorem Tf_cone {a : B → B →₀ ℝ} (ha : Lists χ a) {φ : TT χ} (hφ : φ.1 ∈ TTD χ (RR χ a)) : (TH cs χ hM φ).1 ∈ TTD χ a ∧ q χ a (TH cs χ hM φ).1 = q χ (RR χ a) φ.1 := by
  have h1 : (TH cs χ hM φ).1 ∈ TTD χ a := ⟨(TH cs χ hM φ).2, fun b hb => by
    obtain ⟨j, hj⟩ := hφ.2 (up χ b) hb
    exact ⟨j, congrArg Subtype.val (up_inj cs χ (a₁ := lab ha j) (a₂ := b) (Subtype.ext hj))⟩⟩
  refine ⟨h1, ?_⟩
  rw [q_own cs χ hM ha h1, q_own cs χ hM (RR_list hM ha) hφ]
  rfl

theorem Gm_sh {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) : Gm cs χ d a = -(Gm cs χ (RR χ a) d)⁻¹ := by
  refine mat_ext (r := fun _ => 1) ?_
  filter_upwards [pos_near hM fun _ => one_pos] with u hu
  obtain ⟨φ, h1, h2⟩ := pt_cone cs χ hM (RR_list hM ha) hu
  obtain ⟨h3, h4⟩ := Tf_cone hM ha h1
  rw [Matrix.neg_mulVec, ← h2, ← q_shift' hM (RR_list hM ha) hd h1, ← h4]
  exact (q_on hM ha h3).symm

theorem Gm_RR {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) : Gm cs χ (RR χ b) (RR χ a) = Gm cs χ b a := by
  have h1 := Gm_sh hM hb (RR_list hM ha)
  have h2 := Gm_sh hM ha hb
  have h3 := Gm_l hM (RR_list hM hb) (RR_list hM ha)
  rw [h2, h1]
  exact (inv_neg_eq h3)
where
  inv_neg_eq {A : Matrix B B ℝ} (h : A⁻¹ * A = 1) : A = -(-A⁻¹)⁻¹ := by
    rw [Matrix.inv_eq_right_inv (show -A⁻¹ * -A = 1 by rw [neg_mul_neg, h]), neg_neg]

/-- the chart of the shifted list is the chart of the list after the shift -/
theorem q_RR {a : B → B →₀ ℝ} (ha : Lists χ a) (φ : TT χ) : q χ (RR χ a) φ.1 = q χ a (TH cs χ hM φ).1 := by
  obtain ⟨d, hd, h1⟩ := TT_list cs χ φ.2
  obtain ⟨d', hd', rfl⟩ := pre_list hM hd
  obtain ⟨h3, h4⟩ := Tf_cone hM hd' h1
  rw [q_on hM hd h1, q_on hM hd' h3, h4, Gm_RR hM hd' ha]

/-- the piecewise linear chart change at the nodes of the colour `c` -/
noncomputable def chg (χ : Bicolouring cs) (c : Bool) (u : B → ℝ) : B → ℝ := fun i =>
  if χ.colour i = c then -u i else u i + ∑ l, if χ.colour l = c then 2 * Real.cos (Real.pi / M i l) * min 0 (u l) else 0

omit hM in
theorem chg_eq {c : Bool} (u : B → ℝ) {i : B} (hi : χ.colour i = c) : chg χ c u i = -u i := by unfold chg; rw [ite_eq_left hi]

omit hM in
theorem chg_ne {c : Bool} (u : B → ℝ) {i : B} (hi : χ.colour i ≠ c) : chg χ c u i = u i + ∑ l, if χ.colour l = c then 2 * Real.cos (Real.pi / M i l) * min 0 (u l) else 0 := by unfold chg; rw [ite_eq_right hi]

theorem col_bt {y : B →₀ ℝ} (i : B) : col cs χ (bt cs χ) y i = if χ.colour i = false then -y i else y i := by
  refine (congrFun (col_unique cs χ hM (lists_bt cs χ hM) (y := y) (g := fun i => if χ.colour i = false then -y i else y i) ?_) i).symm
  have h : ∀ i, (if χ.colour i = false then -y i else y i) • F79.winLift χ (levIdx χ y + 1) (bt cs χ i) = y i • (simpleRoot i : B →₀ ℝ) := fun i => by
    have hw : F79.winLift χ (levIdx χ y + 1) (bt cs χ i) = bt cs χ i := by
      unfold F79.winLift
      rw [ite_eq_left (by have := lev_bt cs χ hM i; omega)]
    rw [hw]; unfold bt
    split_ifs
    · rw [neg_smul_neg]
    · rfl
  simp only [h]
  conv_lhs => rw [← Finsupp.univ_sum_single y]
  exact Finset.sum_congr rfl fun i _ => by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]

omit hM in
theorem chg_v0 (u : B → ℝ) {i : B} (hi : χ.colour i = false) : chg χ true u i = u i + ∑ l, v0 χ i l * min 0 (u l) := by
  unfold chg
  rw [ite_eq_right (by simp [hi])]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold v0
  cases hl : χ.colour l <;> simp [hi, hl]

/-- the chart change from the first cluster `(-α_j)` to `(-α_i, α_j)` -/
theorem q_bt (φ : TT χ) : q χ (bt cs χ) φ.1 = chg χ true (q χ O φ.1) := by
  obtain ⟨d, hd, h1⟩ := TT_list cs χ φ.2
  let s : B → ℝ := fun k => ∑ b : Lbl cs, b.1 k * φ.1 b
  have hq : ∀ (a : B → B →₀ ℝ) i, q χ a φ.1 i = ∑ b : Lbl cs, col cs χ a b.1 i * φ.1 b := fun a i => rfl
  have swap : ∀ (i : B) (f : Lbl cs → B → ℝ) (ψ : Lbl cs → ℝ), ∑ b, (∑ l, v0 χ i l * max 0 (f b l)) * ψ b = ∑ l, v0 χ i l * ∑ b, max 0 (f b l) * ψ b := fun i f ψ => by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => by ring
  have uB : ∀ i, χ.colour i = true → q χ O φ.1 i = -s i := fun i hi => by
    rw [hq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [((col_O cs χ hM b.2 i).1 hi).1, neg_mul]
  have sgB : ∀ l, χ.colour l = true → ∑ b : Lbl cs, max 0 (b.1 l) * φ.1 b = max 0 (s l) := fun l hl => by
    refine max_sum φ.2.1 ?_
    rcases row_supp cs χ hM (lists_O cs χ) hd h1 l with h | h
    · right; intro b hb
      have h3 : 0 ≤ col cs χ O b.1 l := h b hb
      rw [((col_O cs χ hM b.2 l).1 hl).1] at h3; linarith
    · left; intro b hb
      have h3 : col cs χ O b.1 l ≤ 0 := h b hb
      rw [((col_O cs χ hM b.2 l).1 hl).1] at h3; linarith
  have uW : ∀ i, χ.colour i = false → q χ O φ.1 i = -s i + ∑ l, v0 χ i l * max 0 (s l) := fun i hi => by
    have e1 : q χ O φ.1 i = ∑ b : Lbl cs, (-(b.1 i * φ.1 b) + (∑ l, v0 χ i l * max 0 (b.1 l)) * φ.1 b) := by
      rw [hq]
      exact Finset.sum_congr rfl fun b _ => by rw [((col_O cs χ hM b.2 i).2 hi).1]; ring
    rw [e1, Finset.sum_add_distrib, Finset.sum_neg_distrib, swap]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : χ.colour l = true
    · rw [sgB l hl]
    · rw [v0_white cs χ hi hl, zero_mul, zero_mul]
  funext i
  cases hi : χ.colour i
  · have h2 : q χ (bt cs χ) φ.1 i = -s i := by
      rw [hq, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [col_bt hM, ite_eq_left hi, neg_mul]
    rw [h2, chg_v0 _ hi, uW i hi, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
    intro l _
    by_cases hl : χ.colour l = true
    · rw [uB l hl, ← mul_add]
      rcases le_total 0 (s l) with h | h
      · rw [max_eq_right h, min_eq_right (by linarith)]; ring
      · rw [max_eq_left h, min_eq_left (by linarith)]; ring
    · rw [v0_white cs χ hi hl, zero_mul, zero_mul, add_zero]
  · have h2 : q χ (bt cs χ) φ.1 i = s i := by
      rw [hq]
      exact Finset.sum_congr rfl fun b _ => by rw [col_bt hM, ite_eq_right (by simp [hi])]
    rw [h2]; unfold chg
    rw [ite_eq_left hi, uB i hi, neg_neg]

omit hM in
theorem RR_tl : RR χ (tl cs χ) = bt cs χ := by
  funext i
  unfold RR tl bt
  cases hi : χ.colour i
  · rw [ite_eq_right (by simp), ite_eq_left rfl]
    unfold Rphi
    rw [ite_eq_left ⟨i, hi, rfl⟩]
  · rw [ite_eq_left rfl, ite_eq_right (by simp)]
    unfold Rphi
    rw [ite_eq_right, ite_eq_left ⟨i, hi, rfl⟩, neg_neg]
    rintro ⟨j, -, hj⟩
    have h := congrArg (fun f : B →₀ ℝ => f i) hj
    simp only [Finsupp.neg_apply, simpleRoot, Finsupp.single_apply] at h
    split_ifs at h <;> norm_num at h

/-- the chart change from `(α_i, -α_j)` to the first cluster -/
theorem q_tl (φ : TT χ) : q χ O φ.1 = chg χ false (q χ (tl cs χ) φ.1) := by
  obtain ⟨ψ, rfl⟩ := (TH cs χ hM).surjective φ
  have h1 : q χ (tl cs χ) (TH cs χ hM ψ).1 = q χ (bt cs χ) ψ.1 := by rw [← q_RR hM (lists_tl cs χ hM), RR_tl]
  have h2 : q χ O (TH cs χ hM ψ).1 = That χ (q χ O ψ.1) := q_That cs χ hM ψ.2
  rw [h1, h2, q_bt hM]
  set u := q χ O ψ.1
  have hW : ∀ i, χ.colour i = false → ThatW χ u i = -chg χ true u i := fun i hi => by
    rw [chg_v0 _ hi]; unfold ThatW
    rw [neg_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases le_total 0 (u l) with h | h
    · rw [max_eq_left (by linarith), min_eq_left h]; ring
    · rw [max_eq_right (by linarith), min_eq_right h]; ring
  funext i
  unfold That
  cases hi : χ.colour i
  · rw [ite_eq_left rfl, hW i hi, chg_eq (c := false) _ hi]
  · rw [ite_eq_right (by simp), chg_ne (c := false) _ (by simp [hi]), chg_eq (c := true) _ hi]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    cases hl : χ.colour l
    · rw [hW l hl, ite_eq_left rfl]
      unfold v0
      rw [ite_eq_right (by simp [hi]), ite_eq_left ⟨hi, hl⟩]
      rcases le_total 0 (chg χ true u l) with h | h
      · rw [max_eq_left (by linarith), min_eq_left h]; ring
      · rw [max_eq_right (by linarith), min_eq_right h]; ring
    · rw [v0_black cs χ hi (by simp [hl]), zero_mul, ite_eq_right (by simp)]

/-- the belt: `E 0 = R⁻¹ (-α)`, `E 1 = (α_i, -α_j)`, `E 2 = (-α)`, `E 3 = (-α_i, α_j)`, `E (m+2) = R ∘ E m` -/
noncomputable def EE (χ : Bicolouring cs) (P : B → B →₀ ℝ) : ℕ → B → B →₀ ℝ
  | 0 => P
  | 1 => tl cs χ
  | m + 2 => RR χ (EE χ P m)

omit hM in
/-- the colour of the change from `E m` to `E (m + 1)` -/
def cm (m : ℕ) : Bool := decide (m % 2 = 0)

theorem EE_list {P : B → B →₀ ℝ} (hP : Lists χ P) : ∀ m, Lists χ (EE χ P m)
  | 0 => hP
  | 1 => lists_tl cs χ hM
  | m + 2 => RR_list hM (EE_list hP m)

theorem EE_chg {P : B → B →₀ ℝ} (hP : Lists χ P) (hO : RR χ P = O) : ∀ (m : ℕ) (φ : TT χ), q χ (EE χ P (m + 1)) φ.1 = chg χ (cm m) (q χ (EE χ P m) φ.1)
  | 0, φ => by
    obtain ⟨ψ, rfl⟩ := (TH cs χ hM).surjective φ
    show q χ (tl cs χ) _ = chg χ true (q χ P _)
    rw [← q_RR hM (lists_tl cs χ hM), ← q_RR hM hP, RR_tl, hO, q_bt hM]
  | 1, φ => by
    show q χ (RR χ P) _ = chg χ false (q χ (tl cs χ) _)
    rw [hO, q_tl hM]
  | m + 2, φ => by
    have h := EE_chg hP hO m (TH cs χ hM φ)
    show q χ (RR χ (EE χ P (m + 1))) _ = chg χ (cm (m + 2)) (q χ (RR χ (EE χ P m)) _)
    rw [q_RR hM (EE_list hM hP _), q_RR hM (EE_list hM hP _), h]
    unfold cm; rw [Nat.add_mod_right]

/-- each label is in the orbit of a negative simple root -/
theorem to_neg (y : Lbl cs) : ∃ (k : ℕ) (i : B), ((upE χ ^ k) y).1 = O i := by
  suffices h : ∀ n (y : Lbl cs), χ.order - levIdx χ y.1 ≤ n → ∃ (k : ℕ) (i : B), ((upE χ ^ k) y).1 = O i from h _ y le_rfl
  have hend : ∀ y : Lbl cs, Rphi χ y.1 = -y.1 → ∃ (k : ℕ) (i : B), ((upE χ ^ k) y).1 = O i := fun y hy => by
    rcases (F16.CpfApi.mem_aPos cs y.1).1 y.2 with h | ⟨i, h⟩
    · rcases (F16.CpfApi.mem_aPos cs _).1 (up χ y).2 with h' | ⟨i, h'⟩
      · exfalso
        have h0 : y.1 = 0 := Finsupp.ext fun k => le_antisymm (by have := h'.2 k; rw [up_val, hy, Finsupp.neg_apply] at this; simpa using this) (h.2 k)
        exact F16.Glue.root_ne_zero cs h.1 h0
      · exact ⟨1, i, by rw [pow_one]; exact h'⟩
    · exact ⟨0, i, h⟩
  intro n
  induction n with
  | zero =>
    intro y hy
    obtain ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ := FANDET.lev_R cs χ hM y.2
    · omega
    · exact hend y h4
  | succ n ih =>
    intro y hy
    obtain ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ := FANDET.lev_R cs χ hM y.2
    · obtain ⟨k, i, h5⟩ := ih (up χ y) (by rw [up_val, h3]; omega)
      exact ⟨k + 1, i, by rw [pow_succ, Equiv.Perm.mul_apply]; exact h5⟩
    · exact hend y h4

/-- each row of `G(c, d)⁻¹` has one strict sign on the open orthant -/
theorem row_const {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) (k : B) :
    (∀ v : B → ℝ, (∀ i, 0 < v i) → (Gm cs χ c d)⁻¹.mulVec v k < 0) ∨ ∀ v : B → ℝ, (∀ i, 0 < v i) → 0 < (Gm cs χ c d)⁻¹.mulVec v k := by
  obtain ⟨c', hc', rfl⟩ := pre_list hM hc
  obtain ⟨d', hf⟩ := flip_exists cs χ hM hd k
  have h1 : (Gm cs χ (RR χ c') d)⁻¹ = -Gm cs χ d c' := by rw [Gm_sh hM hc' hd, neg_neg]
  have h2 : (∀ j, 0 ≤ Gm cs χ d c' k j) ∨ ∀ j, Gm cs χ d c' k j ≤ 0 := by
    have h3 := row_sign cs χ hM hf hc'
    have h4 : ep χ (d k) (d' k) = 1 ∨ ep χ (d k) (d' k) = -1 := by unfold ep; split_ifs <;> simp
    rcases h4 with h4 | h4 <;> simp only [h4, one_mul, neg_mul] at h3
    · exact h3
    · exact h3.symm.imp (fun h j => by have := h j; show 0 ≤ col cs χ d (c' j) k; linarith) fun h j => by have := h j; show col cs χ d (c' j) k ≤ 0; linarith
  have h5 : ∃ j, Gm cs χ d c' k j ≠ 0 := by
    by_contra h; push Not at h; exact row_ne cs χ hM hd hc' k h
  obtain ⟨j₀, h6⟩ := h5
  rw [h1]
  refine h2.imp (fun h v hv => ?_) fun h v hv => ?_
  · rw [Matrix.neg_mulVec, Pi.neg_apply, neg_lt_zero]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (h j) (hv j).le) ⟨j₀, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (h j₀) h6.symm) (hv j₀)⟩
  · rw [Matrix.neg_mulVec, Pi.neg_apply, neg_pos]
    exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonpos_of_nonneg (h j) (hv j).le) ⟨j₀, Finset.mem_univ _, mul_neg_of_neg_of_pos (lt_of_le_of_ne (h j₀) h6) (hv j₀)⟩

/-- the chart change of two neighbours of the belt, seen from the shifted cone of `c` -/
theorem EE_inv {P : B → B →₀ ℝ} (hP : Lists χ P) (hO : RR χ P = O) {c : B → B →₀ ℝ} (hc : Lists χ c) (m : ℕ) {v : B → ℝ} (hv : ∀ i, 0 ≤ v i) :
    -(Gm cs χ c (EE χ P (m + 1)))⁻¹.mulVec v = chg χ (cm m) (-(Gm cs χ c (EE χ P m))⁻¹.mulVec v) := by
  obtain ⟨φ, h1, rfl⟩ := pt_cone cs χ hM hc hv
  rw [← q_shift' hM hc (EE_list hM hP _) h1, ← q_shift' hM hc (EE_list hM hP _) h1, EE_chg hM hP hO]

theorem EE_even {P : B → B →₀ ℝ} (hP : Lists χ P) (j : B) : ∀ m, EE χ P (2 * m) j = ((upE χ ^ m) (lab hP j)).1
  | 0 => rfl
  | m + 1 => by
    show Rphi χ (EE χ P (2 * m) j) = _
    rw [EE_even hP j m, pow_succ', Equiv.Perm.mul_apply]; rfl

/-- each label is in one of the lists `E (2m)` -/
theorem EE_cover {P : B → B →₀ ℝ} (hP : Lists χ P) (hO : RR χ P = O) (y : Lbl cs) : ∃ m j, EE χ P (2 * m) j = y.1 := by
  obtain ⟨k, i, h⟩ := to_neg hM y
  have h1 : (upE χ ^ k) y = upE χ (lab hP i) := Subtype.ext (h.trans (congrFun hO i).symm)
  have h0 : k ≤ orderOf (upE χ) * k + 1 := le_trans (Nat.le_mul_of_pos_left k (orderOf_pos _)) (Nat.le_succ _)
  refine ⟨orderOf (upE χ) * k + 1 - k, i, ?_⟩
  rw [EE_even hM hP]
  refine congrArg Subtype.val ((upE χ ^ k).injective ?_)
  rw [h1, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h0, pow_succ, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]

/-- the directions `y` with `-y` in the open cone of `d`, in the chart of `c` -/
def Kn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c d : B → B →₀ ℝ) : Set (B → ℝ) := {y | ∀ i, 0 < (Gm cs χ c d)⁻¹.mulVec (-y) i}

omit hM in
theorem Kn_open (c d : B → B →₀ ℝ) : IsOpen (Kn cs χ c d) := by
  have : Kn cs χ c d = ⋂ i, {y | 0 < (Gm cs χ c d)⁻¹.mulVec (-y) i} := by ext y; simp [Kn]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_neg))

theorem Kn_mem {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) {x : B → ℝ} (hx : ∀ i, 0 < x i) : -(Gm cs χ c d).mulVec x ∈ Kn cs χ c d := fun i => by
  rw [neg_neg, Matrix.mulVec_mulVec, Gm_l hM hc hd, Matrix.one_mulVec]; exact hx i

/-- **THE HULL**: 0 is in the convex hull of the cones of the belt, for each chart -/
theorem hull0 {P : B → B →₀ ℝ} (hP : Lists χ P) (hO : RR χ P = O) {c : B → B →₀ ℝ} (hc : Lists χ c) : ∃ N, (0 : B → ℝ) ∈ convexHull ℝ (⋃ m ∈ Set.Iic N, Kn cs χ c (EE χ P (2 * m))) := by
  choose f g hfg using EE_cover hM hP hO
  refine ⟨Finset.univ.sup f, ?_⟩
  by_contra h
  have hop : IsOpen (convexHull ℝ (⋃ m ∈ Set.Iic (Finset.univ.sup f), Kn cs χ c (EE χ P (2 * m)))) := (isOpen_biUnion fun m _ => Kn_open _ _).convexHull
  obtain ⟨F, hF⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ _) hop h
  have h1 : ∀ m ≤ Finset.univ.sup f, ∀ x : B → ℝ, (∀ i, 0 < x i) → 0 < F ((Gm cs χ c (EE χ P (2 * m))).mulVec x) := fun m hm x hx => by
    have := hF _ (subset_convexHull ℝ _ (Set.mem_biUnion (Set.mem_Iic.2 hm) (Kn_mem hM hc (EE_list hM hP (2 * m)) hx)))
    rw [map_neg, map_zero] at this; linarith
  have h2 : ∀ y : Lbl cs, 0 ≤ F fun i => GG cs χ c i y := fun y => by
    have h3 : ContinuousWithinAt (fun ε : ℝ => F ((Gm cs χ c (EE χ P (2 * f y))).mulVec (Pi.single (g y) 1 + ε • fun _ => 1))) (Set.Ioi 0) 0 := by
      refine Continuous.continuousWithinAt (F.continuous.comp (Continuous.matrix_mulVec continuous_const ?_)); fun_prop
    have h4 : (Gm cs χ c (EE χ P (2 * f y))).mulVec (Pi.single (g y) 1 + (0 : ℝ) • fun _ => 1) = fun i => GG cs χ c i y := by
      rw [zero_smul, add_zero, Matrix.mulVec_single_one]
      funext i
      show col cs χ c (EE χ P (2 * f y) (g y)) i = _
      rw [hfg]; rfl
    rw [← h4]
    refine ge_of_tendsto h3 (eventually_mem_nhdsWithin.mono fun ε hε => (h1 _ (Finset.le_sup (Finset.mem_univ y)) _ fun i => ?_).le)
    have hε' : 0 < ε := hε
    have : 0 ≤ (Pi.single (g y) (1 : ℝ) : B → ℝ) i := by by_cases hi : i = g y <;> simp [hi, Pi.single_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]; linarith
  have h3 : ∀ u : B → ℝ, 0 ≤ F u := fun u => by
    obtain ⟨φ, rfl⟩ := (hq cs χ hM hc).surjective u
    have h4 : hq cs χ hM hc φ = ∑ y, φ.1 y • fun i => GG cs χ c i y := by
      funext i
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [h4, map_sum]
    exact Finset.sum_nonneg fun y _ => by rw [map_smul, smul_eq_mul]; exact mul_nonneg (φ.2.1 y) (h2 y)
  have h4 := h1 0 (Nat.zero_le _) (fun _ => 1) fun _ => one_pos
  have h5 := h3 (-(Gm cs χ c (EE χ P (2 * 0))).mulVec fun _ => 1)
  rw [map_neg] at h5
  linarith

end Comb

end CLBELT

end

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists mem_ap)

open HXT41 (levIdx)

section RealFlat

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Γ Γ' : (B → ℂ) → Orb cs} {N N' : Set (B → ℂ)} {w : B → ℂ} {e e' : Reg cs} {g g' : (B → ℂ) → B → ℂ}

/-- a flat map on `N` whose frames are real for `R` -/
def FR (cs : CoxeterSystem M W) (χ : Bicolouring cs) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → ℂ) → Orb cs) (N : Set (B → ℂ)) : Prop :=
  FlatOn cs χ Γ N ∧ ∀ w ∈ N, ∀ e g, TFrame cs χ Γ w e g → ∀ i, (fun z => g z i) ∈ R e

/-- two frames at one point, for two lifts -/
theorem tframe_act (h : TFrame cs χ Γ w e g) (h' : TFrame cs χ Γ w e' g') (hc : ContinuousAt Γ w) {a : W} (ha : a • e' = e) : ∀ᶠ e'' in 𝓝 e', g' (rv cs e'') = g (rv cs (a • e'')) := by
  obtain ⟨h0, h1⟩ := near_right h hc
  have h2 : Tendsto (fun e'' : Reg cs => a • e'') (𝓝 e') (𝓝 e) := by
    have := (continuous_const_smul a).tendsto e'
    rwa [ha] at this
  have h3 : Tendsto (fun e'' : Reg cs => g (rv cs (a • e''))) (𝓝 e') (𝓝 w) := by
    have h4 : Tendsto g (𝓝 (rv cs e)) (𝓝 w) := by
      have := (frame_an h.2.1).continuousAt.tendsto
      rwa [show g (vc cs e.1) = w from h0] at this
    exact h4.comp ((rv_emb.continuous.tendsto e).comp h2)
  have h5 : Tendsto (fun e'' : Reg cs => (g (rv cs (a • e'')), e'')) (𝓝 e') (𝓝 (w, e')) := h3.prodMk_nhds tendsto_id
  filter_upwards [h5.eventually h'.2.2, h2.eventually h1] with e'' h6 h7
  exact h6 (h7.trans ((oc_eq cs).2 ⟨a, rfl⟩))

theorem real_tr (hR : IsRealForm cs χ R) (h : TFrame cs χ Γ w e g) (hr : ∀ i, (fun z => g z i) ∈ R e) (h' : TFrame cs χ Γ w e' g') (hc : ContinuousAt Γ w) : ∀ i, (fun z => g' z i) ∈ R e' := fun i => by
  obtain ⟨a, ha⟩ := (oc_eq cs).1 (h.1.symm.trans h'.1)
  have hwe : a • e' = e := Subtype.ext ha
  have h1 := tframe_act h h' hc hwe
  have h2 : ∀ᶠ v : VC cs in 𝓝 e'.1, g' (vc cs v) = g (vc cs (a • v)) := by
    rw [← (isOpen_reg cs).isOpenEmbedding_subtypeVal.map_nhds_eq e', eventually_map]; exact h1
  refine hR.2 a e' (fun z => g z i) _ ?_ (h2.mono fun v hv => congrFun hv i)
  rw [hwe]; exact hr i

theorem tframe_near (h : TFrame cs χ Γ w e g) (hc : ContinuousAt Γ w) {P : Reg cs → Prop} (hP : ∀ᶠ e' in 𝓝 e, P e') : ∀ᶠ v in 𝓝 w, ∃ e', P e' ∧ TFrame cs χ Γ v e' g := by
  have h0 := h.2.2.eventually_nhds
  rw [nhds_prod_eq, eventually_prod_iff] at h0
  obtain ⟨p1, hp1, p2, hp2, hpp⟩ := h0
  filter_upwards [near_lift h hc (hP.and (hp2.and (CLMAXI.frame_ev h.2.1))), hp1] with v ⟨e', ⟨h1, h2, h3⟩, h4, h5⟩ h6
  exact ⟨e', h1, h4.symm, h3, hpp h6 h2⟩

/-- **the frames of a flat map on a connected open set are real if one of them is real** -/
theorem FR.of_one (hR : IsRealForm cs χ R) (hN : IsOpen N) (hc : IsPreconnected N) (h : FlatOn cs χ Γ N) (h0 : ∃ w ∈ N, ∃ e g, TFrame cs χ Γ w e g ∧ ∀ i, (fun z => g z i) ∈ R e) : FR cs χ R Γ N := by
  refine ⟨h, ?_⟩
  let T : Set (B → ℂ) := {w | w ∈ N ∧ ∃ e g, TFrame cs χ Γ w e g ∧ ∀ i, (fun z => g z i) ∈ R e}
  let T' : Set (B → ℂ) := {w | w ∈ N ∧ ¬∃ e g, TFrame cs χ Γ w e g ∧ ∀ i, (fun z => g z i) ∈ R e}
  have hT1 : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hw, e, g, hF, hr⟩
    obtain ⟨q, hq⟩ := CLMAXI.rf_near hR e
    obtain ⟨A, hA⟩ := CLMAXI.real_mat (q := q) fun i => (hq.self_of_nhds.2 _).1 (hr i)
    have h2 : ∀ᶠ e' in 𝓝 e, CLMAXI.RF cs χ R q e' ∧ ∀ᶠ z in 𝓝 (rv cs e'), g z = (A.map ((↑) : ℝ → ℂ)).mulVec (q z) := hq.and (ev_iff.2 hA.eventually_nhds)
    filter_upwards [tframe_near hF (h.at hN hw) h2, hN.mem_nhds hw] with v ⟨e', ⟨h3, h4⟩, h5⟩ h6
    exact ⟨h6, e', g, h5, fun i => (h3.2 _).2 ⟨A i, h4.mono fun z hz => by rw [hz]; rfl⟩⟩
  have hT2 : IsOpen T' := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hw, hn⟩
    obtain ⟨e, he⟩ := oc_surj cs (Γ w)
    obtain ⟨g, hF⟩ := h.2 w hw e he.symm
    obtain ⟨q, hq⟩ := CLMAXI.rf_near hR e
    have h2 : ∀ i, ∃ c : B → ℂ, ∀ᶠ z in 𝓝 (vc cs e.1), g z i = ∑ j, c j * q z j := fun i =>
      sol_span cs χ (CLMAXI.reg_ne e) (hF.2.1.1 i) hq.self_of_nhds.1.1 hq.self_of_nhds.1.2
    choose D hD using h2
    have h3 : ∀ᶠ e' in 𝓝 e, CLMAXI.RF cs χ R q e' ∧ ∀ᶠ z in 𝓝 (rv cs e'), ∀ i, g z i = ∑ j, D i j * q z j := hq.and (ev_iff.2 (eventually_all.2 hD).eventually_nhds)
    filter_upwards [tframe_near hF (h.at hN hw) h3, hN.mem_nhds hw] with v ⟨e', ⟨h4, h5⟩, h6⟩ h7
    refine ⟨h7, ?_⟩
    rintro ⟨e2, g2, h8, h9⟩
    have h10 := real_tr hR h8 h9 h6 (h.at hN h7)
    refine hn ⟨e, g, hF, fun i => ?_⟩
    obtain ⟨c, hc⟩ := (h4.2 _).1 (h10 i)
    have h11 : (fun j => (c j : ℂ)) = D i := CLMAXI.frame_uniq h4.1 (by
      filter_upwards [hc, h5] with z h12 h13
      rw [← h12, h13 i])
    refine (hq.self_of_nhds.2 _).2 ⟨c, (hD i).mono fun z hz => ?_⟩
    rw [hz, ← h11]
  have hsub : N ⊆ T := by
    refine hc.subset_left_of_subset_union hT1 hT2 (Set.disjoint_left.2 fun w h1 h2 => h2.2 h1.2) (fun w hw => ?_) ?_
    · by_cases h1 : ∃ e g, TFrame cs χ Γ w e g ∧ ∀ i, (fun z => g z i) ∈ R e
      · exact Or.inl ⟨hw, h1⟩
      · exact Or.inr ⟨hw, h1⟩
    · obtain ⟨w, hw, h1⟩ := h0
      exact ⟨w, hw, hw, h1⟩
  intro w hw e g hF
  obtain ⟨-, e2, g2, h7, h8⟩ := hsub hw
  exact real_tr hR h7 h8 hF (h.at hN hw)

theorem FR.mono (h : FR cs χ R Γ N) (hN : N' ⊆ N) : FR cs χ R Γ N' := ⟨h.1.mono hN, fun w hw => h.2 w (hN hw)⟩

theorem TFrame.congr' (h : TFrame cs χ Γ w e g) (hE : Γ =ᶠ[𝓝 w] Γ') : TFrame cs χ Γ' w e g := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hE.self_of_nhds ▸ h1, h2, ?_⟩
  filter_upwards [h3, (continuous_fst.tendsto (w, e)).eventually hE] with q h4 h5 h6
  exact h4 (h5.trans h6)

/-- a map that is near each point a flat map with real frames is one -/
theorem FR.local (h : ∀ w ∈ N, ∃ (U : Set (B → ℂ)) (Δ : (B → ℂ) → Orb cs), IsOpen U ∧ w ∈ U ∧ FR cs χ R Δ U ∧ Set.EqOn Γ Δ U) : FR cs χ R Γ N := by
  refine ⟨flat_local fun w hw => ?_, fun w hw e g hF => ?_⟩
  · obtain ⟨U, Δ, h1, h2, h3, h4⟩ := h w hw
    exact ⟨U, Δ, h1, h2, h3.1, h4⟩
  · obtain ⟨U, Δ, h1, h2, h3, h4⟩ := h w hw
    exact h3.2 w h2 e g (TFrame.congr' hF (by filter_upwards [h1.mem_nhds h2] with v hv using h4 hv))

/-- gluing -/
theorem glueR {ι : Type} {U : ι → Set (B → ℂ)} {Δ : ι → (B → ℂ) → Orb cs} (hU : ∀ i, IsOpen (U i)) (h : ∀ i, FR cs χ R (Δ i) (U i)) (hc : ∀ i j, ∀ w ∈ U i ∩ U j, Δ i w = Δ j w) (d : Orb cs) :
    ∃ Γ : (B → ℂ) → Orb cs, FR cs χ R Γ (⋃ i, U i) ∧ ∀ i, Set.EqOn Γ (Δ i) (U i) := by
  classical
  let Γ : (B → ℂ) → Orb cs := fun w => if h : ∃ i, w ∈ U i then Δ h.choose w else d
  have h1 : ∀ i, Set.EqOn Γ (Δ i) (U i) := fun i w hw => by
    have h2 : ∃ i, w ∈ U i := ⟨i, hw⟩
    show (if h : ∃ i, w ∈ U i then Δ h.choose w else d) = _
    rw [dite_eq_left h2]
    exact hc _ _ w ⟨h2.choose_spec, hw⟩
  refine ⟨Γ, FR.local fun w hw => ?_, h1⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
  exact ⟨U i, Δ i, hU i, hi, h i, h1 i⟩

/-- `u + iv ↦ u + i e^(-t) v` -/
noncomputable def Sc (t : ℝ) (w : B → ℂ) : B → ℂ := fun i => ((w i).re : ℂ) + Complex.I * Real.exp (-t) * ((w i).im : ℂ)

theorem Sc_re (t : ℝ) (w : B → ℂ) (i : B) : (Sc t w i).re = (w i).re := by simp [Sc, Complex.exp_ofReal_re, Complex.exp_ofReal_im, ← Complex.ofReal_neg]

theorem Sc_im (t : ℝ) (w : B → ℂ) (i : B) : (Sc t w i).im = Real.exp (-t) * (w i).im := by simp [Sc, Complex.exp_ofReal_re, Complex.exp_ofReal_im, ← Complex.ofReal_neg]

theorem Sc_add (s t : ℝ) (w : B → ℂ) : Sc (s + t) w = Sc s (Sc t w) := by
  funext i
  apply Complex.ext
  · rw [Sc_re, Sc_re, Sc_re]
  · rw [Sc_im, Sc_im, Sc_im, neg_add, Real.exp_add, mul_assoc]

theorem Sc_zero (w : B → ℂ) : Sc 0 w = w := by
  funext i
  apply Complex.ext
  · rw [Sc_re]
  · rw [Sc_im, neg_zero, Real.exp_zero, one_mul]

theorem Sc_cont : Continuous fun q : ℝ × (B → ℂ) => Sc q.1 q.2 := by unfold Sc; fun_prop

/-- the flow on `V_ℂ^reg / W` -/
theorem flow_orb (hF : Flow1 cs χ) (hR : IsRealForm cs χ R) : ∃ (Ψ : ℝ → Reg cs → Reg cs) (ψ : ℝ → Orb cs → Orb cs), (∀ t e, ψ t (oc cs e) = oc cs (Ψ t e)) ∧ (∀ t, Continuous (ψ t)) ∧ (∀ t, Continuous (Ψ t)) ∧ (∀ e, Continuous fun t => Ψ t e) ∧
    (∀ u, ψ 0 u = u) ∧ (∀ s t u, ψ (s + t) u = ψ s (ψ t u)) ∧ (∀ e, Ψ 0 e = e) ∧ (∀ s t e, Ψ (s + t) e = Ψ s (Ψ t e)) ∧
    ∀ t₀ e, ∀ f ∈ R e, ∃ f' ∈ R (Ψ t₀ e), ∀ᶠ q : ℝ × Reg cs in 𝓝 (t₀, e), f' (rv cs (Ψ q.1 q.2)) = ((f (rv cs q.2)).re : ℂ) + Complex.I * Real.exp (-q.1) * ((f (rv cs q.2)).im : ℂ) := by
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := hF R hR
  choose σ hσ using oc_surj cs
  have h6 : ∀ t e, oc cs (Ψ t (σ (oc cs e))) = oc cs (Ψ t e) := fun t e => by
    obtain ⟨a, ha⟩ := (oc_eq cs).1 (hσ (oc cs e))
    have hwe : a • e = σ (oc cs e) := Subtype.ext ha
    rw [← hwe, h4]; exact (oc_eq cs).2 ⟨a, rfl⟩
  have h7 : ∀ t, Continuous (Ψ t) := fun t => h1.comp (continuous_const.prodMk continuous_id)
  refine ⟨Ψ, fun t u => oc cs (Ψ t (σ u)), h6, fun t => ?_, h7, fun e => h1.comp (continuous_id.prodMk continuous_const), fun u => ?_, fun s t u => ?_, h2, h3, h5⟩
  · rw [(oc_quot cs).isQuotientMap.continuous_iff]
    exact ((oc_cont cs).comp (h7 t)).congr fun e => (h6 t e).symm
  · show oc cs (Ψ 0 (σ u)) = u
    rw [h2, hσ]
  · show oc cs (Ψ (s + t) (σ u)) = oc cs (Ψ s (σ (oc cs (Ψ t (σ u)))))
    rw [h6, h3]

/-- one step of the flow after a flat map with real frames -/
theorem FR.flow (hR : IsRealForm cs χ R) {Ψ : ℝ → Reg cs → Reg cs} {ψ : ℝ → Orb cs → Orb cs} (a1 : ∀ t e, ψ t (oc cs e) = oc cs (Ψ t e)) (a2 : ∀ t, Continuous (ψ t)) (a3 : ∀ t, Continuous (Ψ t))
    (a4 : ∀ u, ψ 0 u = u) (a5 : ∀ s t u, ψ (s + t) u = ψ s (ψ t u)) (a6 : ∀ e, Ψ 0 e = e) (a7 : ∀ s t e, Ψ (s + t) e = Ψ s (Ψ t e))
    (a8 : ∀ t₀ e, ∀ f ∈ R e, ∃ f' ∈ R (Ψ t₀ e), ∀ᶠ q : ℝ × Reg cs in 𝓝 (t₀, e), f' (rv cs (Ψ q.1 q.2)) = ((f (rv cs q.2)).re : ℂ) + Complex.I * Real.exp (-q.1) * ((f (rv cs q.2)).im : ℂ))
    (hN : IsOpen N) (h : FR cs χ R Γ N) (t : ℝ) : FR cs χ R (fun w => ψ (-t) (Γ (Sc t w))) {w | Sc t w ∈ N} := by
  have hS : Continuous (Sc t : (B → ℂ) → B → ℂ) := Sc_cont.comp (continuous_const.prodMk continuous_id)
  have hcont : ContinuousOn (fun w => ψ (-t) (Γ (Sc t w))) {w | Sc t w ∈ N} := (a2 _).comp_continuousOn (h.1.1.comp hS.continuousOn fun w hw => hw)
  have hop : IsOpen {w : B → ℂ | Sc t w ∈ N} := hN.preimage hS
  have main : ∀ w, Sc t w ∈ N → ∀ e, ψ (-t) (Γ (Sc t w)) = oc cs e → ∃ g, TFrame cs χ (fun w => ψ (-t) (Γ (Sc t w))) w e g ∧ ∀ i, (fun z => g z i) ∈ R e := by
    intro w hw e he
    have b1 : ∀ {v : B → ℂ} {e' : Reg cs}, ψ (-t) (Γ (Sc t v)) = oc cs e' → Γ (Sc t v) = oc cs (Ψ t e') := fun {v e'} hv => by
      rw [← a1, ← hv, ← a5, add_neg_cancel, a4]
    obtain ⟨g₁, h1⟩ := h.1.2 _ hw _ (b1 he)
    have h2 := h.2 _ hw _ _ h1
    have b2 : Ψ (-t) (Ψ t e) = e := by rw [← a7, neg_add_cancel, a6]
    have h3 : ∀ i, ∃ f' ∈ R e, ∀ᶠ e' in 𝓝 (Ψ t e), f' (rv cs (Ψ (-t) e')) = ((g₁ (rv cs e') i).re : ℂ) + Complex.I * Real.exp (- -t) * ((g₁ (rv cs e') i).im : ℂ) := fun i => by
      obtain ⟨f', h4, h5⟩ := a8 (-t) (Ψ t e) _ (h2 i)
      rw [b2] at h4
      refine ⟨f', h4, ?_⟩
      have h6 : Tendsto (fun e' : Reg cs => (-t, e')) (𝓝 (Ψ t e)) (𝓝 (-t, Ψ t e)) := tendsto_const_nhds.prodMk_nhds tendsto_id
      exact h6.eventually h5
    choose f' h4 h5 using h3
    obtain ⟨q, hq⟩ := CLMAXI.rf_near hR e
    obtain ⟨A, hA⟩ := CLMAXI.real_mat (g := fun z i => f' i z) (q := q) fun i => (hq.self_of_nhds.2 _).1 (h4 i)
    have hq0 := hq.self_of_nhds
    have c1 : Tendsto (Ψ t) (𝓝 e) (𝓝 (Ψ t e)) := (a3 t).tendsto e
    have c2 : Tendsto (Ψ (-t)) (𝓝 (Ψ t e)) (𝓝 e) := by have := (a3 (-t)).tendsto (Ψ t e); rwa [b2] at this
    have hA' : ∀ᶠ e' in 𝓝 e, (fun i => f' i (rv cs e')) = (A.map ((↑) : ℝ → ℂ)).mulVec (q (rv cs e')) := ev_iff.2 hA
    have hdet : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro h0
      obtain ⟨v, hv, hvA⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
      apply hv
      have d1 : ∀ᶠ e' in 𝓝 (Ψ t e), ∑ i, (v i : ℂ) * g₁ (rv cs e') i = 0 := by
        filter_upwards [c2.eventually hA', eventually_all.2 h5] with e' d2 d3
        have d4 : ∑ i, (v i : ℂ) * f' i (rv cs (Ψ (-t) e')) = 0 := by
          have d5 : ∑ i, (v i : ℂ) * f' i (rv cs (Ψ (-t) e')) = ∑ j, ((Matrix.vecMul v A j : ℝ) : ℂ) * q (rv cs (Ψ (-t) e')) j := by
            have : ∀ i, f' i (rv cs (Ψ (-t) e')) = (A.map ((↑) : ℝ → ℂ)).mulVec (q (rv cs (Ψ (-t) e'))) i := fun i => congrFun d2 i
            simp only [this]
            simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          rw [d5, hvA]; simp
        simp only [d3] at d4
        have d6 : ∑ i, v i * (g₁ (rv cs e') i).re = 0 := by
          have := congrArg Complex.re d4
          simpa [Complex.re_sum, Complex.exp_ofReal_re, Complex.exp_ofReal_im] using this
        have d7 : Real.exp t * ∑ i, v i * (g₁ (rv cs e') i).im = 0 := by
          have := congrArg Complex.im d4
          rw [Finset.mul_sum]
          simp only [Complex.im_sum, neg_neg] at this
          rw [Complex.zero_im] at this
          rw [← this]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Complex.exp_ofReal_re, Complex.exp_ofReal_im]; ring
        have d8 : ∑ i, v i * (g₁ (rv cs e') i).im = 0 := (mul_eq_zero.1 d7).resolve_left (Real.exp_pos t).ne'
        apply Complex.ext
        · simpa [Complex.re_sum] using d6
        · simpa [Complex.im_sum] using d8
      have d2 : (fun i => (v i : ℂ)) = 0 := CLMAXI.frame_uniq h1.2.1 ((ev_iff (p := fun z => ∑ i, (v i : ℂ) * g₁ z i = 0).1 d1).mono fun z hz => by simpa using hz)
      funext i
      have := congrFun d2 i
      simpa using this
    have hAc : (A.map ((↑) : ℝ → ℂ)) * (A⁻¹.map ((↑) : ℝ → ℂ)) = 1 := by rw [← map_mulc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hdet), map_onec]
    have hAc' : (A⁻¹.map ((↑) : ℝ → ℂ)) * (A.map ((↑) : ℝ → ℂ)) = 1 := by rw [← map_mulc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hdet), map_onec]
    let L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.ofLinearMap (A.map ((↑) : ℝ → ℂ)).mulVecLin (A⁻¹.map ((↑) : ℝ → ℂ)).mulVecLin
      (LinearMap.ext fun v => by simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAc, Matrix.one_mulVec, LinearMap.id_apply])
      (LinearMap.ext fun v => by simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAc', Matrix.one_mulVec, LinearMap.id_apply])
    have hfr : IsFrame cs χ (fun z => (A.map ((↑) : ℝ → ℂ)).mulVec (q z)) e := by
      have := frame_scale (e := e) (e₁ := e) (s := 0) (by rw [Complex.exp_zero, one_smul]) hq0.1 L
      simp only [Complex.exp_zero, one_smul] at this
      exact this
    refine ⟨_, ⟨he, hfr, ?_⟩, fun i => (hq0.2 _).2 ⟨A i, Eventually.of_forall fun z => rfl⟩⟩
    have k1 : Tendsto (fun p : (B → ℂ) × Reg cs => (Sc t p.1, Ψ t p.2)) (𝓝 (w, e)) (𝓝 (Sc t w, Ψ t e)) := ((hS.comp continuous_fst).prodMk ((a3 t).comp continuous_snd)).tendsto _
    filter_upwards [k1.eventually h1.2.2, (continuous_snd.tendsto (w, e)).eventually hA', (continuous_snd.tendsto (w, e)).eventually (c1.eventually (eventually_all.2 h5))] with p k2 k3 k4 k5
    have k6 := k2 (b1 k5)
    have k7 : Ψ (-t) (Ψ t p.2) = p.2 := by rw [← a7, neg_add_cancel, a6]
    show (A.map ((↑) : ℝ → ℂ)).mulVec (q (rv cs p.2)) = p.1
    rw [← k3]
    funext i
    have k8 := k4 i
    rw [k7] at k8
    rw [k8, show g₁ (rv cs (Ψ t p.2)) = Sc t p.1 from k6]
    have k9 := congrFun (Sc_add (-t) t p.1) i
    rw [neg_add_cancel, Sc_zero] at k9
    exact k9.symm
  refine ⟨⟨hcont, fun w hw e he => ?_⟩, fun w hw e g hg => ?_⟩
  · obtain ⟨g, hg, -⟩ := main w hw e he; exact ⟨g, hg⟩
  · obtain ⟨g', hg', hr⟩ := main w hw e hg.1
    exact real_tr hR hg' hr hg (hcont.continuousAt (hop.mem_nhds hw))

/-- **THE SPREADING LEMMA**: a flat map with real frames on an open set `N` that meets each line `t ↦ Sc t w` in an interval extends to all these lines -/
theorem spread (hF : Flow1 cs χ) (hR : IsRealForm cs χ R) (hN : IsOpen N) (h : FR cs χ R Γ N) (hc : ∀ w, IsPreconnected {t : ℝ | Sc t w ∈ N}) :
    ∃ Γ' : (B → ℂ) → Orb cs, FR cs χ R Γ' {w | ∃ t, Sc t w ∈ N} ∧ Set.EqOn Γ' Γ N := by
  classical
  obtain ⟨Ψ, ψ, a1, a2, a3, a3', a4, a5, a6, a7, a8⟩ := flow_orb hF hR
  have hS : ∀ w : B → ℂ, Continuous fun t => Sc t w := fun w => Sc_cont.comp (continuous_id.prodMk continuous_const)
  have key : ∀ w ∈ N, ∀ᶠ t in 𝓝 (0 : ℝ), Γ (Sc t w) = ψ t (Γ w) := fun w hw => by
    obtain ⟨e, he⟩ := oc_surj cs (Γ w)
    obtain ⟨g, hg⟩ := h.1.2 w hw e he.symm
    have hr := h.2 w hw e g hg
    obtain ⟨h0, h1⟩ := near_right hg (h.1.at hN hw)
    have hΨ : Tendsto (fun t => Ψ t e) (𝓝 0) (𝓝 e) := by
      have := (a3' e).tendsto 0
      rwa [a6] at this
    have h2 : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), g (rv cs (Ψ t e)) i = Sc t w i := fun i => by
      obtain ⟨f', h3, h4⟩ := a8 0 e _ (hr i)
      have h5 : Tendsto (fun e' : Reg cs => ((0 : ℝ), e')) (𝓝 e) (𝓝 (0, e)) := tendsto_const_nhds.prodMk_nhds tendsto_id
      have h6 : ∀ᶠ e' in 𝓝 e, f' (rv cs e') = g (rv cs e') i := by
        filter_upwards [h5.eventually h4] with e' h7
        simp only [a6, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one] at h7
        rw [h7, mul_comm]; exact Complex.re_add_im _
      have h8 : Tendsto (fun t : ℝ => (t, e)) (𝓝 0) (𝓝 (0, e)) := tendsto_id.prodMk_nhds tendsto_const_nhds
      filter_upwards [hΨ.eventually h6, h8.eventually h4] with t h9 h10
      rw [← h9, h10]
      show _ = ((w i).re : ℂ) + Complex.I * Real.exp (-t) * ((w i).im : ℂ)
      simp only [h0]
    filter_upwards [eventually_all.2 h2, hΨ.eventually h1] with t h3 h4
    rw [← funext h3, h4, ← he, a1]
  have cst : ∀ w s t, Sc s w ∈ N → Sc t w ∈ N → ψ (-s) (Γ (Sc s w)) = ψ (-t) (Γ (Sc t w)) := fun w s t hs ht => by
    have : PreconnectedSpace {t : ℝ | Sc t w ∈ N} := isPreconnected_iff_preconnectedSpace.1 (hc w)
    have hl : IsLocallyConstant fun t : {t : ℝ | Sc t w ∈ N} => ψ (-t.1) (Γ (Sc t.1 w)) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      rintro ⟨t, ht⟩
      have h1 := key _ ht
      have h2 : Tendsto (fun s : {t : ℝ | Sc t w ∈ N} => s.1 - t) (𝓝 ⟨t, ht⟩) (𝓝 0) := by
        have : Continuous fun s : {t : ℝ | Sc t w ∈ N} => s.1 - t := by fun_prop
        have := this.tendsto ⟨t, ht⟩
        rwa [sub_self] at this
      filter_upwards [h2.eventually h1] with s hs
      rw [← Sc_add, sub_add_cancel] at hs
      rw [hs, ← a5]
      congr 1; ring
    exact hl.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩
  by_cases hne : N.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨Γ, ⟨⟨fun w hw => by simp at hw, fun w hw => by simp at hw⟩, fun w hw => by simp at hw⟩, fun w hw => by simp at hw⟩
  obtain ⟨w₁, -⟩ := hne
  obtain ⟨Γ', h1, h2⟩ := glueR (U := fun t : ℝ => {w | Sc t w ∈ N}) (Δ := fun t w => ψ (-t) (Γ (Sc t w))) (fun t => hN.preimage (Sc_cont.comp (continuous_const.prodMk continuous_id)))
    (fun t => FR.flow hR a1 a2 a3 a4 a5 a6 a7 a8 hN h t) (fun s t w hw => cst w s t hw.1 hw.2) (Γ w₁)
  refine ⟨Γ', ?_, fun w hw => ?_⟩
  · convert h1 using 1
    ext w; simp
  · rw [h2 0 (show Sc 0 w ∈ N by rwa [Sc_zero])]
    show ψ (-0) (Γ (Sc 0 w)) = _
    rw [neg_zero, a4, Sc_zero]

end RealFlat

end CLBELT

end

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists mem_ap)

open HXT41 (levIdx)

section Parts

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the open cone `L u > 0` -/
def Pc (L : Matrix B B ℝ) : Set (B → ℝ) := {u | ∀ i, 0 < L.mulVec u i}

/-- the real part of `w`, as a vector -/
def rp (w : B → ℂ) : B → ℝ := fun i => (w i).re

/-- **A LINK** of the maps `F` (on `L Re w > 0`) and `F'` (on `L' Re w > 0`), for imaginary parts between 0 and `ϱ`: one flat map `f` over the cone on an open convex set `C` of real parts that meets both cones; `f` agrees with `F` and with `F'`. -/
def LinkP (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ϱ : ℝ) (L L' : Matrix B B ℝ) (F F' : (B → ℂ) → Orb cs) : Prop :=
  ∃ (C : Set (B → ℝ)) (f : (B → ℂ) → Orb cs), IsOpen C ∧ Convex ℝ C ∧ (C ∩ Pc L).Nonempty ∧ (C ∩ Pc L').Nonempty ∧
    FlatOn cs χ f {w | (∀ i, 0 < (w i).im ∧ (w i).im < ϱ) ∧ ∃ t : ℝ, 0 < t ∧ t • rp w ∈ C} ∧
    ∀ w : B → ℂ, (∀ i, 0 < (w i).im ∧ (w i).im < ϱ) → (∃ t : ℝ, 0 < t ∧ t • rp w ∈ C) → (rp w ∈ Pc L → f w = F w) ∧ (rp w ∈ Pc L' → f w = F' w)

/-- **PART CHAIN**: from the links along a chain of cones with 0 in the convex hull, and `Disc`, to a flat map near each point `i r₀` with small `r₀`, that agrees with each `F m` -/
def PART_CHAIN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, Disc cs χ →
    ∀ (n : ℕ) (ϱ : ℝ) (L : ℕ → Matrix B B ℝ) (F : ℕ → (B → ℂ) → Orb cs), 0 < ϱ → (∀ m ≤ n, FlatOn cs χ (F m) {w | rp w ∈ Pc (L m)}) →
    (∀ m < n, LinkP cs χ ϱ (L m) (L (m + 1)) (F m) (F (m + 1))) → (0 : B → ℝ) ∈ convexHull ℝ (⋃ m ∈ Set.Iic n, {y | -y ∈ Pc (L m)}) →
    ∀ r₀ : B → ℝ, (∀ i, 0 < r₀ i ∧ r₀ i < ϱ) → ∃ (N : Set (B → ℂ)) (Δ : (B → ℂ) → Orb cs), IsOpen N ∧ cx 0 r₀ ∈ N ∧ FlatOn cs χ Δ N ∧
      ∀ m ≤ n, ∀ u ∈ Pc (L m), ∀ᶠ t in 𝓝[>] (0 : ℝ), Δ =ᶠ[𝓝 (cx (t • u) r₀)] F m

/-- **PART FULL**: from flat maps near the points `i r₀` with small `r₀` to a flat map on the full tube, by gluing and by the flow for the real part and for the imaginary part -/
def PART_FULL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, Flow1 cs χ → ∀ R, IsRealForm cs χ R →
    ∀ (ϱ : ℝ) (L L' : Matrix B B ℝ) (F F' : (B → ℂ) → Orb cs), 0 < ϱ → (Pc L).Nonempty → (Pc L').Nonempty → FR cs χ R F {w | rp w ∈ Pc L} → FlatOn cs χ F' {w | rp w ∈ Pc L'} →
    (∀ r₀ : B → ℝ, (∀ i, 0 < r₀ i ∧ r₀ i < ϱ) → ∃ (N : Set (B → ℂ)) (Δ : (B → ℂ) → Orb cs), IsOpen N ∧ cx 0 r₀ ∈ N ∧ FlatOn cs χ Δ N ∧
      (∀ u ∈ Pc L, ∀ᶠ t in 𝓝[>] (0 : ℝ), Δ =ᶠ[𝓝 (cx (t • u) r₀)] F) ∧ ∀ u ∈ Pc L', ∀ᶠ t in 𝓝[>] (0 : ℝ), Δ =ᶠ[𝓝 (cx (t • u) r₀)] F') →
    ∃ Γ, FlatOn cs χ Γ (HP B) ∧ (∀ w ∈ HP B, rp w ∈ Pc L → Γ w = F w) ∧ ∀ w ∈ HP B, rp w ∈ Pc L' → Γ w = F' w

end Parts

end CLBELT

end

section

open Topology Filter

namespace CLPCHAIN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLBELT

section Lemmas

variable {B : Type} [Fintype B] [DecidableEq B]

/-- the imaginary part of a complex vector -/
def ip (w : B → ℂ) : B → ℝ := fun i => (w i).im

theorem rp_cont : Continuous (rp : (B → ℂ) → B → ℝ) := by unfold rp; fun_prop

theorem ip_cont : Continuous (ip : (B → ℂ) → B → ℝ) := by unfold ip; fun_prop

theorem rp_cx (u v : B → ℝ) : rp (cx u v) = u := funext fun i => cx_re u v i

theorem ip_cx (u v : B → ℝ) : ip (cx u v) = v := funext fun i => cx_im u v i

theorem cx_ri (z : B → ℂ) : cx (rp z) (ip z) = z := by
  funext i; apply Complex.ext
  · rw [cx_re]; rfl
  · rw [cx_im]; rfl

theorem rp_I (z : B → ℂ) : rp (Complex.I • z) = -ip z := by funext i; simp [rp, ip]

theorem ip_I (z : B → ℂ) : ip (Complex.I • z) = rp z := by funext i; simp [rp, ip]

/-- `-i (u + i v) = v - i u` -/
theorem negI_cx (u v : B → ℝ) : (-Complex.I) • cx u v = cx v (-u) := by
  rw [← cx_ri ((-Complex.I) • cx u v), ← cx_ri (cx v (-u)), rp_cx, ip_cx]
  congr 1 <;> funext i <;> simp [rp, ip, cx_re, cx_im]

theorem Pc_open (L : Matrix B B ℝ) : IsOpen (Pc L) := by
  have h : Pc L = ⋂ i, {u : B → ℝ | 0 < L.mulVec u i} := by ext u; simp [Pc]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id))

theorem Pc_convex (L : Matrix B B ℝ) : Convex ℝ (Pc L) := fun u hu v hv a b ha hb hab i => by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  show 0 < a * L.mulVec u i + b * L.mulVec v i
  rcases ha.eq_or_lt with h | h
  · have : b = 1 := by linarith
    rw [← h, this, zero_mul, zero_add, one_mul]; exact hv i
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hu i)) (mul_nonneg hb (hv i).le)

theorem Pc_cone (L : Matrix B B ℝ) {t : ℝ} (ht : 0 < t) {u : B → ℝ} (hu : u ∈ Pc L) : t • u ∈ Pc L := fun i => by
  rw [Matrix.mulVec_smul]; exact mul_pos ht (hu i)

/-- a property of all `r + iλy'`, `r` near `r₀`, `y'` near `y`, `λ > 0`, holds eventually for `Nr r₀ y` -/
theorem nr_of {r₀ y : B → ℝ} {P : (B → ℂ) → Prop} {p q : (B → ℝ) → Prop} (hp : ∀ᶠ r in 𝓝 r₀, p r) (hq : ∀ᶠ y' in 𝓝 y, q y') (h : ∀ r y' (t : ℝ), p r → q y' → 0 < t → P (cx r (t • y'))) : ∀ᶠ z in Nr r₀ y, P z := by
  rw [Nr, eventually_map]
  filter_upwards [tendsto_fst.eventually hp, tendsto_snd.eventually ((tendsto_fst.eventually hq).and (tendsto_snd.eventually self_mem_nhdsWithin))] with x h1 h2
  exact h _ _ _ h1 h2.1 h2.2

/-- what holds eventually for `Nr r₀ y` holds near each point `r₀ + i t y` with small `t > 0` -/
theorem nr_near {r₀ y : B → ℝ} {P : (B → ℂ) → Prop} (h : ∀ᶠ z in Nr r₀ y, P z) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 (cx r₀ (t • y)), P z := by
  rw [Nr, eventually_map, eventually_prod_iff] at h
  obtain ⟨pa, ha, pb, hb, h1⟩ := h
  rw [eventually_prod_iff] at hb
  obtain ⟨pc, hc, pe, he, h2⟩ := hb
  filter_upwards [he, self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  have c1 : Tendsto (rp : (B → ℂ) → B → ℝ) (𝓝 (cx r₀ (t • y))) (𝓝 r₀) := by
    have := rp_cont.tendsto (cx r₀ (t • y)); rwa [rp_cx] at this
  have c2 : Tendsto (fun z : B → ℂ => t⁻¹ • ip z) (𝓝 (cx r₀ (t • y))) (𝓝 y) := by
    exact (ip_cont.const_smul t⁻¹).tendsto' _ _ (by show t⁻¹ • ip (cx r₀ (t • y)) = y; rw [ip_cx, smul_smul, inv_mul_cancel₀ ht0'.ne', one_smul])
  filter_upwards [c1.eventually ha, c2.eventually hc] with z h3 h4
  have h5 := h1 h3 (y := (t⁻¹ • ip z, t)) (h2 h4 ht)
  simp only [smul_smul, mul_inv_cancel₀ ht0'.ne', one_smul, cx_ri] at h5
  exact h5

end Lemmas

/-- multiplication by a complex number `c ≠ 0` -/
noncomputable def ml (B : Type) (c : ℂ) (hc : c ≠ 0) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.smulOfNeZero ℂ (B → ℂ) c hc

end CLPCHAIN

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLPCHAIN

theorem part_chain : PART_CHAIN := by
  intro B W _ _ M _ _ cs hM χ hD n ϱ L F hϱ hF hl h0 r₀ hr₀
  classical
  have : Nonempty ((B → ℂ) → Orb cs) := ⟨F 0⟩
  choose! C f hCo hCc hC1 hC2 hf hfF using hl
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  let K : ℕ → Set (B → ℝ) := fun i => if i % 2 = 0 then {y | -y ∈ Pc (L (i / 2))} else {y | -y ∈ C (i / 2)}
  let D : ℕ → Set (B → ℂ) := fun i => if i % 2 = 0 then {z | -ip z ∈ Pc (L (i / 2))} else {z | (∀ j, 0 < rp z j ∧ rp z j < ϱ) ∧ ∃ t : ℝ, 0 < t ∧ t • -ip z ∈ C (i / 2)}
  let g : ℕ → (B → ℂ) → Orb cs := fun i z => if i % 2 = 0 then F (i / 2) (Complex.I • z) else f (i / 2) (Complex.I • z)
  have e1 : ∀ k, 2 * k % 2 = 0 := fun k => by omega
  have e2 : ∀ k, 2 * k / 2 = k := fun k => by omega
  have e3 : ∀ k, ¬(2 * k + 1) % 2 = 0 := fun k => by omega
  have e4 : ∀ k, (2 * k + 1) / 2 = k := fun k => by omega
  have hK0 : ∀ k, K (2 * k) = {y | -y ∈ Pc (L k)} := fun k => by simp only [K]; rw [ite_eq_left (e1 k), e2]
  have hK1 : ∀ k, K (2 * k + 1) = {y | -y ∈ C k} := fun k => by simp only [K]; rw [ite_eq_right (e3 k), e4]
  have hD0 : ∀ k, D (2 * k) = {z | -ip z ∈ Pc (L k)} := fun k => by simp only [D]; rw [ite_eq_left (e1 k), e2]
  have hD1 : ∀ k, D (2 * k + 1) = {z | (∀ j, 0 < rp z j ∧ rp z j < ϱ) ∧ ∃ t : ℝ, 0 < t ∧ t • -ip z ∈ C k} := fun k => by simp only [D]; rw [ite_eq_right (e3 k), e4]
  have hg0 : ∀ k, g (2 * k) = fun z => F k (Complex.I • z) := fun k => by funext z; simp only [g]; rw [ite_eq_left (e1 k), e2]
  have hg1 : ∀ k, g (2 * k + 1) = fun z => f k (Complex.I • z) := fun k => by funext z; simp only [g]; rw [ite_eq_right (e3 k), e4]
  have hr : ∀ᶠ r in 𝓝 r₀, ∀ j, 0 < r j ∧ r j < ϱ := by
    rw [eventually_all]
    intro j
    exact ((continuous_apply j).tendsto r₀).eventually ((eventually_gt_nhds (hr₀ j).1).and (eventually_lt_nhds (hr₀ j).2))
  have hng : ∀ {S : Set (B → ℝ)}, IsOpen S → ∀ {y : B → ℝ}, -y ∈ S → ∀ᶠ y' in 𝓝 y, -y' ∈ S := fun hS y hy => (hS.preimage continuous_neg).mem_nhds hy
  have hconv : ∀ {S : Set (B → ℝ)}, Convex ℝ S → Convex ℝ {y : B → ℝ | -y ∈ S} := fun hS => hS.neg
  have hmem : ∀ {S : Set (B → ℝ)} {y' : B → ℝ} {t : ℝ}, 0 < t → -y' ∈ S → t⁻¹ • -(t • y') ∈ S := fun ht hy => by
    rwa [← smul_neg, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hagr : ∀ k < n, ∀ m, (∀ w : B → ℂ, (∀ i, 0 < (w i).im ∧ (w i).im < ϱ) → (∃ t : ℝ, 0 < t ∧ t • rp w ∈ C k) → rp w ∈ Pc (L m) → f k w = F m w) → ∀ u ∈ C k ∩ Pc (L m),
      ∀ᶠ z in Nr r₀ (-u), f k (Complex.I • z) = F m (Complex.I • z) := fun k hk m h u hu => by
    have h1 : - -u ∈ C k := by rw [neg_neg]; exact hu.1
    have h2 : - -u ∈ Pc (L m) := by rw [neg_neg]; exact hu.2
    refine nr_of hr ((hng (hCo k hk) h1).and (hng (Pc_open _) h2)) fun r y' t h3 h4 ht => h _ (fun i => ?_) ⟨t⁻¹, inv_pos.2 ht, ?_⟩ ?_
    · have : ((Complex.I • cx r (t • y')) i).im = r i := by
        have := congrFun (ip_I (cx r (t • y'))) i
        rw [rp_cx] at this; exact this
      rw [this]; exact h3 i
    · rw [rp_I, ip_cx]; exact hmem ht h4.1
    · rw [rp_I, ip_cx, ← smul_neg]; exact Pc_cone _ ht h4.2
  have hP : ∀ i ≤ 2 * n, IsOpen (K i) ∧ Convex ℝ (K i) ∧ IsOpen (D i) ∧ FlatOn cs χ (g i) (D i) ∧ ∀ y ∈ K i, ∀ᶠ w in Nr r₀ y, w ∈ D i := by
    intro i hi
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
    · have hk : k ≤ n := by omega
      rw [hK0, hD0, hg0]
      refine ⟨(Pc_open _).preimage continuous_neg, hconv (Pc_convex _), (Pc_open _).preimage ip_cont.neg, ?_, fun y hy => ?_⟩
      · refine (lin_flat (hF k hk) (ml B _ hI)).mono fun z hz => ?_
        show rp (Complex.I • z) ∈ Pc (L k)
        rw [rp_I]; exact hz
      · refine nr_of (p := fun _ => True) (Eventually.of_forall fun _ => trivial) (hng (Pc_open _) hy) fun r y' t _ h1 ht => ?_
        show -ip (cx r (t • y')) ∈ Pc (L k)
        rw [ip_cx, ← smul_neg]; exact Pc_cone _ ht h1
    · have hk : k < n := by omega
      rw [hK1, hD1, hg1]
      refine ⟨(hCo k hk).preimage continuous_neg, hconv (hCc k hk), ?_, ?_, fun y hy => ?_⟩
      · have h1 : {z : B → ℂ | (∀ j, 0 < rp z j ∧ rp z j < ϱ) ∧ ∃ t : ℝ, 0 < t ∧ t • -ip z ∈ C k} = (⋂ j, {z : B → ℂ | 0 < rp z j ∧ rp z j < ϱ}) ∩ ⋃ t ∈ Set.Ioi (0 : ℝ), {z : B → ℂ | t • -ip z ∈ C k} := by
          ext z; simp
        rw [h1]
        refine (isOpen_iInter_of_finite fun j => ?_).inter (isOpen_biUnion fun t _ => (hCo k hk).preimage (ip_cont.neg.const_smul t))
        exact (isOpen_lt continuous_const ((continuous_apply j).comp rp_cont)).inter (isOpen_lt ((continuous_apply j).comp rp_cont) continuous_const)
      · refine (lin_flat (hf k hk) (ml B _ hI)).mono fun z hz => ?_
        show (∀ i, 0 < ip (Complex.I • z) i ∧ ip (Complex.I • z) i < ϱ) ∧ ∃ t : ℝ, 0 < t ∧ t • rp (Complex.I • z) ∈ C k
        rw [ip_I, rp_I]; exact hz
      · refine nr_of hr (hng (hCo k hk) hy) fun r y' t h1 h2 ht => ?_
        show (∀ j, 0 < rp (cx r (t • y')) j ∧ rp (cx r (t • y')) j < ϱ) ∧ ∃ s : ℝ, 0 < s ∧ s • -ip (cx r (t • y')) ∈ C k
        rw [rp_cx, ip_cx]; exact ⟨h1, t⁻¹, inv_pos.2 ht, hmem ht h2⟩
  have hQ : ∀ i < 2 * n, ∃ y ∈ K i ∩ K (i + 1), ∀ᶠ w in Nr r₀ y, g i w = g (i + 1) w := by
    intro i hi
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
    · have hk : k < n := by omega
      obtain ⟨u, hu⟩ := hC1 k hk
      refine ⟨-u, ⟨?_, ?_⟩, ?_⟩
      · rw [hK0]; show - -u ∈ Pc (L k); rw [neg_neg]; exact hu.2
      · rw [hK1]; show - -u ∈ C k; rw [neg_neg]; exact hu.1
      · rw [hg0, hg1]
        exact (hagr k hk k (fun w h1 h2 h3 => (hfF k hk w h1 h2).1 h3) u hu).mono fun z h => h.symm
    · have hk : k < n := by omega
      obtain ⟨u, hu⟩ := hC2 k hk
      have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      refine ⟨-u, ⟨?_, ?_⟩, ?_⟩
      · rw [hK1]; show - -u ∈ C k; rw [neg_neg]; exact hu.1
      · rw [h1, hK0]; show - -u ∈ Pc (L (k + 1)); rw [neg_neg]; exact hu.2
      · rw [h1, hg0, hg1]
        exact hagr k hk (k + 1) (fun w h1 h2 h3 => (hfF k hk w h1 h2).2 h3) u hu
  have hH : (0 : B → ℝ) ∈ convexHull ℝ (⋃ i ∈ Set.Iic (2 * n), K i) := by
    refine convexHull_mono (Set.iUnion₂_subset fun m hm y hy => ?_) h0
    have hm' : m ≤ n := hm
    refine Set.mem_iUnion₂.2 ⟨2 * m, ?_, ?_⟩
    · show 2 * m ≤ 2 * n; omega
    · rw [hK0]; exact hy
  obtain ⟨N, G, hN, hrN, hG, hGg⟩ := hD r₀ (2 * n) K D g hP hQ hH
  have hI' : -Complex.I ≠ 0 := neg_ne_zero.2 hI
  refine ⟨{w | (-Complex.I) • w ∈ N}, fun w => G ((-Complex.I) • w), hN.preimage (continuous_const_smul _), ?_, lin_flat hG (ml B _ hI'), fun m hm u hu => ?_⟩
  · show (-Complex.I) • cx 0 r₀ ∈ N
    rw [negI_cx, neg_zero]; exact hrN
  · have h1 := hGg (2 * m) (by omega) (-u) (by rw [hK0]; show - -u ∈ Pc (L m); rw [neg_neg]; exact hu)
    filter_upwards [nr_near h1] with t h2
    have h3 : Tendsto (fun w : B → ℂ => (-Complex.I) • w) (𝓝 (cx (t • u) r₀)) (𝓝 (cx r₀ (t • -u))) := by
      have := (continuous_const_smul (-Complex.I)).tendsto (cx (t • u) r₀)
      rwa [negI_cx, ← smul_neg] at this
    filter_upwards [h3.eventually h2] with w h4
    rw [h4, hg0]
    show F m (Complex.I • (-Complex.I) • w) = F m w
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

end CLBELT

end

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an mat_ext)

section Mult

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Γ Γ' : (B → ℂ) → Orb cs} {N N' : Set (B → ℂ)}

/-- the functions `f` with `c f ∈ R` -/
def mR (c : ℂ) (R : Reg cs → Set ((B → ℂ) → ℂ)) : Reg cs → Set ((B → ℂ) → ℂ) := fun e => {f | (fun z => c * f z) ∈ R e}

theorem mR_inv (R : Reg cs → Set ((B → ℂ) → ℂ)) : mR Complex.I (mR (-Complex.I) R) = R := by
  funext e; ext f
  show (fun z => -Complex.I * (Complex.I * f z)) ∈ R e ↔ f ∈ R e
  have : (fun z => -Complex.I * (Complex.I * f z)) = f := by funext z; rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [this]

theorem frame_smul {q : (B → ℂ) → B → ℂ} {e : Reg cs} {c : ℂ} (hc : c ≠ 0) (h : IsFrame cs χ q e) : IsFrame cs χ (fun z => c • q z) e := by
  have := frame_scale (e := e) (e₁ := e) (s := 0) (by rw [Complex.exp_zero, one_smul]) h (LinearEquiv.smulOfNeZero ℂ (B → ℂ) c hc)
  simp only [Complex.exp_zero, one_smul] at this
  exact this

/-- `c⁻¹ R` is a real form -/
theorem mR_real (hR : IsRealForm cs χ R) {c : ℂ} (hc : c ≠ 0) : IsRealForm cs χ (mR c R) := by
  refine ⟨fun e => ?_, fun w e f f' hf h => ?_⟩
  · obtain ⟨q, h1, h2⟩ := hR.1 e
    refine ⟨fun z => c⁻¹ • q z, frame_smul (inv_ne_zero hc) h1, h2.mono fun e' h3 f => ?_⟩
    show (fun z => c * f z) ∈ R e' ↔ _
    rw [h3]
    refine exists_congr fun a => eventually_congr (Eventually.of_forall fun z => ?_)
    have h4 : ∑ i, (a i : ℂ) * (c⁻¹ • q z) i = c⁻¹ * ∑ i, (a i : ℂ) * q z i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [h4, eq_inv_mul_iff_mul_eq₀ hc]
  · exact hR.2 w e (fun z => c * f z) _ hf (h.mono fun v hv => by rw [hv])

/-- a flat map after the multiplication by `c` -/
theorem FR.smul (h : FR cs χ R Γ N) {c : ℂ} (hc : c ≠ 0) : FR cs χ (mR c R) (fun w => Γ (c • w)) {w | c • w ∈ N} := by
  refine ⟨lin_flat h.1 (LinearEquiv.smulOfNeZero ℂ (B → ℂ) c hc), fun w hw e g hg i => ?_⟩
  have h1 : TFrame cs χ Γ (c • w) e (fun z => c • g z) := by
    refine ⟨hg.1, frame_smul hc hg.2.1, ?_⟩
    have h2 : Tendsto (fun p : (B → ℂ) × Reg cs => (c⁻¹ • p.1, p.2)) (𝓝 (c • w, e)) (𝓝 (w, e)) := by
      have h3 : Continuous fun p : (B → ℂ) × Reg cs => (c⁻¹ • p.1, p.2) := by fun_prop
      have := h3.tendsto (c • w, e)
      simpa only [inv_smul_smul₀ hc] using this
    filter_upwards [h2.eventually hg.2.2] with p h4 h5
    have h6 := h4 (by show Γ (c • c⁻¹ • p.1) = _; rw [smul_inv_smul₀ hc]; exact h5)
    show c • g (vc cs p.2.1) = p.1
    rw [h6, smul_inv_smul₀ hc]
  exact h.2 _ hw e _ h1 i

/-- `a + ib ↦ e^(-t) a + ib` -/
noncomputable def Sr (t : ℝ) (w : B → ℂ) : B → ℂ := fun i => ((Real.exp (-t) * (w i).re : ℝ) : ℂ) + Complex.I * ((w i).im : ℂ)

theorem Sr_re (t : ℝ) (w : B → ℂ) (i : B) : (Sr t w i).re = Real.exp (-t) * (w i).re := by
  simp only [Sr, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, mul_zero]

theorem Sr_im (t : ℝ) (w : B → ℂ) (i : B) : (Sr t w i).im = (w i).im := by
  simp only [Sr, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, zero_add]

theorem nI_Sc (t : ℝ) (w : B → ℂ) : -Complex.I • Sc t w = Sr t (-Complex.I • w) := by
  funext i
  apply Complex.ext
  · rw [Sr_re, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; simp [Sc_re, Sc_im]
  · rw [Sr_im, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; simp [Sc_re, Sc_im]

theorem nI_I (w : B → ℂ) : -Complex.I • Complex.I • w = w := by rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- **THE SPREADING LEMMA for the real part** -/
theorem spread_re (hF : Flow1 cs χ) (hR : IsRealForm cs χ R) (hN : IsOpen N) (h : FR cs χ R Γ N) (hc : ∀ w, IsPreconnected {t : ℝ | Sr t w ∈ N}) :
    ∃ Γ' : (B → ℂ) → Orb cs, FR cs χ R Γ' {w | ∃ t, Sr t w ∈ N} ∧ Set.EqOn Γ' Γ N := by
  have hI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have h1 := h.smul hI
  have hop : IsOpen {w : B → ℂ | -Complex.I • w ∈ N} := hN.preimage (continuous_const_smul _)
  obtain ⟨Δ, h2, h3⟩ := spread hF (mR_real hR hI) hop h1 fun w => by
    have h4 : {t : ℝ | Sc t w ∈ {w : B → ℂ | -Complex.I • w ∈ N}} = {t | Sr t (-Complex.I • w) ∈ N} := by
      ext t; show -Complex.I • Sc t w ∈ N ↔ _; rw [nI_Sc]; rfl
    rw [h4]; exact hc _
  have h5 := h2.smul Complex.I_ne_zero
  rw [mR_inv] at h5
  refine ⟨fun w => Δ (Complex.I • w), ?_, fun w hw => ?_⟩
  · convert h5 using 1
    ext w
    show (∃ t, Sr t w ∈ N) ↔ ∃ t, -Complex.I • Sc t (Complex.I • w) ∈ N
    refine exists_congr fun t => ?_
    rw [nI_Sc, nI_I]
  · have h6 : Complex.I • w ∈ {w : B → ℂ | -Complex.I • w ∈ N} := by show -Complex.I • Complex.I • w ∈ N; rw [nI_I]; exact hw
    show Δ (Complex.I • w) = Γ w
    rw [h3 h6]
    show Γ (-Complex.I • Complex.I • w) = Γ w
    rw [nI_I]

end Mult

section Sets

variable {B : Type} [Fintype B] [DecidableEq B]

theorem cx_cont (u r : B → ℝ) : Continuous fun t : ℝ => cx (t • u) r := by
  unfold cx; fun_prop

theorem rp_cx (u r : B → ℝ) : rp (cx u r) = u := funext fun i => cx_re u r i

theorem conv_pos {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : 0 < x) (hy : 0 < y) : 0 < a * x + b * y := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_add] at hab; rw [← h, hab]; simpa using hy
  · have := mul_pos h hx; have := mul_nonneg hb hy.le; linarith

theorem tb_open (L : Matrix B B ℝ) : IsOpen {w : B → ℂ | rp w ∈ Pc L} := by
  have h1 : {w : B → ℂ | rp w ∈ Pc L} = ⋂ i, {w | 0 < L.mulVec (rp w) i} := by ext w; simp [Pc]
  rw [h1]
  refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
  simp only [Matrix.mulVec, dotProduct, rp]
  fun_prop

theorem tb_convex (L : Matrix B B ℝ) : Convex ℝ {w : B → ℂ | rp w ∈ Pc L} := fun x hx y hy a b ha hb hab i => by
  have h1 : rp (a • x + b • y) = a • rp x + b • rp y := by funext j; simp [rp]
  rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  exact conv_pos ha hb hab (hx i) (hy i)

theorem pc_smul {L : Matrix B B ℝ} {u : B → ℝ} (hu : u ∈ Pc L) {t : ℝ} (ht : 0 < t) : t • u ∈ Pc L := fun i => by
  rw [Matrix.mulVec_smul]; exact mul_pos ht (hu i)

/-- the points `t u + i r`, `t > 0` small, are in a neighbourhood of `i r` and over the cone -/
theorem ev_t {L : Matrix B B ℝ} {u r : B → ℝ} (hu : u ∈ Pc L) {V : Set (B → ℂ)} (hV : IsOpen V) (hr : cx 0 r ∈ V) : ∀ᶠ t in 𝓝[>] (0 : ℝ), cx (t • u) r ∈ V ∩ {w | rp w ∈ Pc L} := by
  have h1 : Tendsto (fun t : ℝ => cx (t • u) r) (𝓝[>] 0) (𝓝 (cx 0 r)) := by
    have := ((cx_cont u r).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [zero_smul] at this
  filter_upwards [h1.eventually (hV.mem_nhds hr), self_mem_nhdsWithin] with t h2 h3
  exact ⟨h2, by show rp (cx (t • u) r) ∈ Pc L; rw [rp_cx]; exact pc_smul hu h3⟩

theorem cmp {z z' : ℂ} (h1 : |z'.re| ≤ |z.re|) (h2 : |z'.im| ≤ |z.im|) : ‖z'‖ ≤ ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [Complex.normSq_apply, Complex.normSq_apply, ← abs_mul_abs_self z'.re, ← abs_mul_abs_self z'.im, ← abs_mul_abs_self z.re, ← abs_mul_abs_self z.im]
  exact add_le_add (mul_self_le_mul_self (abs_nonneg _) h1) (mul_self_le_mul_self (abs_nonneg _) h2)

/-- a smaller real part makes the distance to `i r` smaller -/
theorem dist_down {w w' : B → ℂ} (h1 : ∀ i, |(w' i).re| ≤ |(w i).re|) (h2 : ∀ i, (w' i).im = (w i).im) (r : B → ℝ) : dist w' (cx 0 r) ≤ dist w (cx 0 r) := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => le_trans ?_ (dist_le_pi_dist w (cx 0 r) i)
  rw [dist_eq_norm, dist_eq_norm]
  refine cmp ?_ ?_
  · rw [Complex.sub_re, Complex.sub_re, cx_re, Pi.zero_apply, sub_zero, sub_zero]; exact h1 i
  · rw [Complex.sub_im, Complex.sub_im, h2 i]

/-- the slab `0 < Im w_i < ϱ` -/
def Slab (B : Type) (ϱ : ℝ) : Set (B → ℂ) := {w | ∀ i, 0 < (w i).im ∧ (w i).im < ϱ}

theorem slab_open (ϱ : ℝ) : IsOpen (Slab B ϱ) := by
  have h1 : Slab B ϱ = ⋂ i, {w | 0 < (w i).im} ∩ {w | (w i).im < ϱ} := by ext w; simp [Slab]
  rw [h1]
  exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply i))).inter (isOpen_lt (Complex.continuous_im.comp (continuous_apply i)) continuous_const)

end Sets

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- a flat map near `i r` that agrees with `F` near the points `t u + i r` agrees with `F` over the cone -/
theorem agree (hM : IsIrreducible M) {L : Matrix B B ℝ} {F Δ : (B → ℂ) → Orb cs} (hF : FlatOn cs χ F {w | rp w ∈ Pc L}) {V : Set (B → ℂ)} (hV : IsOpen V) (hVc : Convex ℝ V) (hΔ : FlatOn cs χ Δ V)
    {u r : B → ℝ} (hu : u ∈ Pc L) (hr : cx 0 r ∈ V) (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), Δ =ᶠ[𝓝 (cx (t • u) r)] F) : Set.EqOn Δ F (V ∩ {w | rp w ∈ Pc L}) := by
  obtain ⟨t, h1, h2⟩ := ((ev_t hu hV hr).and h).exists
  exact FlatOn.uniq hM (hV.inter (tb_open L)) (hVc.inter (tb_convex L)).isPreconnected (hΔ.mono Set.inter_subset_left) (hF.mono Set.inter_subset_right) h1 h2

theorem part_full : PART_FULL := by
  intro B W _ _ M _ _ cs hM χ hFl R hR ϱ L L' F F' hϱ hL hL' h h' hD
  classical
  let J := {r : B → ℝ // ∀ i, 0 < r i ∧ r i < ϱ}
  choose N Δ hNo hNr hfl hΔ hΔ' using fun r : J => hD r.1 r.2
  choose ε hε hεN using fun r : J => Metric.isOpen_iff.1 (hNo r) _ (hNr r)
  let U : J → Set (B → ℂ) := fun r => Metric.ball (cx 0 r.1) (ε r)
  have hUo : ∀ r, IsOpen (U r) := fun r => Metric.isOpen_ball
  have hUc : ∀ r, Convex ℝ (U r) := fun r => convex_ball _ _
  have hUr : ∀ r, cx 0 r.1 ∈ U r := fun r => Metric.mem_ball_self (hε r)
  have hUf : ∀ r, FlatOn cs χ (Δ r) (U r) := fun r => (hfl r).mono (hεN r)
  obtain ⟨u, hu⟩ := id hL
  obtain ⟨u', hu'⟩ := id hL'
  have a1 : ∀ r, Set.EqOn (Δ r) F (U r ∩ {w | rp w ∈ Pc L}) := fun r => agree hM h.1 (hUo r) (hUc r) (hUf r) hu (hUr r) (hΔ r u hu)
  have a2 : ∀ r, Set.EqOn (Δ r) F' (U r ∩ {w | rp w ∈ Pc L'}) := fun r => agree hM h' (hUo r) (hUc r) (hUf r) hu' (hUr r) (hΔ' r u' hu')
  have a3 : ∀ r, FR cs χ R (Δ r) (U r) := fun r => by
    obtain ⟨t, h1⟩ := (ev_t hu (hUo r) (hUr r)).exists
    refine FR.of_one hR (hUo r) (hUc r).isPreconnected (hUf r) ⟨_, h1.1, ?_⟩
    obtain ⟨e, he⟩ := oc_surj cs (F (cx (t • u) r.1))
    obtain ⟨g, hg⟩ := h.1.2 _ h1.2 e he.symm
    refine ⟨e, g, TFrame.congr' hg ?_, h.2 _ h1.2 e g hg⟩
    filter_upwards [((hUo r).inter (tb_open L)).mem_nhds h1] with v hv using (a1 r hv).symm
  have a4 : ∀ r s, ∀ w ∈ U r ∩ U s, Δ r w = Δ s w := fun r s w hw => by
    have h1 : ∀ r, w ∈ U r → cx 0 (fun i => (w i).im) ∈ U r := fun r hr => lt_of_le_of_lt (dist_down (w := w) (w' := cx 0 fun i => (w i).im) (fun i => by rw [cx_re, Pi.zero_apply, abs_zero]; exact abs_nonneg _) (fun i => cx_im _ _ i) r.1) hr
    have h2 : IsOpen (U r ∩ U s) := (hUo r).inter (hUo s)
    obtain ⟨t, h3⟩ := (ev_t hu h2 ⟨h1 r hw.1, h1 s hw.2⟩).exists
    refine FlatOn.uniq hM h2 ((hUc r).inter (hUc s)).isPreconnected ((hUf r).mono Set.inter_subset_left) ((hUf s).mono Set.inter_subset_right) h3.1 ?_ hw
    filter_upwards [(h2.inter (tb_open L)).mem_nhds h3] with v hv
    rw [a1 r ⟨hv.1.1, hv.2⟩, a1 s ⟨hv.1.2, hv.2⟩]
  obtain ⟨Γ₁, b1, b2⟩ := glueR hUo a3 a4 (F 0)
  have hU : IsOpen (⋃ r, U r) := isOpen_iUnion hUo
  obtain ⟨Γ₂, c1, c2⟩ := spread_re hFl hR hU b1 fun w => by
    have h1 : IsUpperSet {t : ℝ | Sr t w ∈ ⋃ r, U r} := fun s t hst hs => by
      obtain ⟨r, hr⟩ := Set.mem_iUnion.1 hs
      refine Set.mem_iUnion.2 ⟨r, lt_of_le_of_lt (dist_down (fun i => ?_) (fun i => by rw [Sr_im, Sr_im]) r.1) hr⟩
      rw [Sr_re, Sr_re, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hst)) (abs_nonneg _)
    exact h1.ordConnected.isPreconnected
  have c3 : Slab B ϱ ⊆ {w | ∃ t, Sr t w ∈ ⋃ r, U r} := fun w hw => by
    let r : J := ⟨fun i => (w i).im, hw⟩
    have h1 : Continuous fun s : ℝ => (fun i => ((s * (w i).re : ℝ) : ℂ) + Complex.I * ((w i).im : ℂ) : B → ℂ) := by fun_prop
    have h2 : (fun i => (((0 : ℝ) * (w i).re : ℝ) : ℂ) + Complex.I * ((w i).im : ℂ) : B → ℂ) = cx 0 r.1 := by
      funext i; apply Complex.ext
      · rw [cx_re]; simp
      · rw [cx_im]; simp [r]
    have h3 : Tendsto (fun t : ℝ => Sr t w) atTop (𝓝 (cx 0 r.1)) := by
      rw [← h2]; exact (h1.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
    obtain ⟨t, h4⟩ := (h3.eventually (hU.mem_nhds (Set.mem_iUnion.2 ⟨r, hUr r⟩))).exists
    exact ⟨t, h4⟩
  obtain ⟨Γ₃, d1, d2⟩ := spread hFl hR (slab_open ϱ) (c1.mono c3) fun w => by
    have h1 : Set.OrdConnected {t : ℝ | Sc t w ∈ Slab B ϱ} := ⟨fun s hs t ht x hx i => by
      have h2 := hs i
      rw [Sc_im] at h2 ⊢
      have h3 : 0 < (w i).im := (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 h2.1
      exact ⟨mul_pos (Real.exp_pos _) h3, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hx.1)) h3.le) h2.2⟩⟩
    exact h1.isPreconnected
  have d3 : HP B ⊆ {w | ∃ t, Sc t w ∈ Slab B ϱ} := fun w hw => by
    have h1 : ∀ i, ∀ᶠ t : ℝ in atTop, Real.exp (-t) * (w i).im < ϱ := fun i => by
      have h2 : Tendsto (fun t : ℝ => Real.exp (-t) * (w i).im) atTop (𝓝 (0 * (w i).im)) := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const _
      rw [zero_mul] at h2
      exact h2.eventually_lt_const hϱ
    obtain ⟨t, h2⟩ := (eventually_all.2 h1).exists
    exact ⟨t, fun i => by rw [Sc_im]; exact ⟨mul_pos (Real.exp_pos _) (hw i), h2 i⟩⟩
  have fin : ∀ (L : Matrix B B ℝ) (F : (B → ℂ) → Orb cs), FlatOn cs χ F {w | rp w ∈ Pc L} → (Pc L).Nonempty → (∀ r, Set.EqOn (Δ r) F (U r ∩ {w | rp w ∈ Pc L})) → ∀ w ∈ HP B, rp w ∈ Pc L → Γ₃ w = F w := by
    intro L F hF ⟨u, hu⟩ hΔF w hw hwL
    let r : J := ⟨fun _ => ϱ / 2, fun _ => ⟨by linarith, by linarith⟩⟩
    have hrS : cx 0 r.1 ∈ Slab B ϱ := fun i => by rw [cx_im]; exact r.2 i
    have hO : IsOpen (U r ∩ Slab B ϱ) := (hUo r).inter (slab_open ϱ)
    obtain ⟨t, h1⟩ := (ev_t hu hO ⟨hUr r, hrS⟩).exists
    refine FlatOn.uniq hM (HP_open.inter (tb_open L)) (HP_convex.inter (tb_convex L)).isPreconnected (d1.1.mono fun v hv => d3 hv.1) (hF.mono Set.inter_subset_right) (w₀ := cx (t • u) r.1) ⟨fun i => (h1.1.2 i).1, h1.2⟩ ?_ ⟨hw, hwL⟩
    filter_upwards [(hO.inter (tb_open L)).mem_nhds h1] with v hv
    rw [d2 hv.1.2, c2 (Set.mem_iUnion.2 ⟨r, hv.1.1⟩), b2 r hv.1.1, hΔF r ⟨hv.1.1, hv.2⟩]
  exact ⟨Γ₃, d1.1.mono d3, fin L F h.1 hL a1, fin L' F' h' hL' a2⟩

end Main

end CLBELT

end

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists mem_ap)

open HXT41 (levIdx)

section Op

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem isSol_op : IsSol cs (QGFan.op χ) = IsSol cs χ := by
  funext f z; unfold IsSol; rw [QGFan.op_order]

theorem tn_op : tn cs (QGFan.op χ) = tn cs χ := by
  funext t; unfold tn REDUCE.lam; rw [QGFan.op_order]

theorem frame_op : IsFrame cs (QGFan.op χ) = IsFrame cs χ := by
  funext g e; unfold IsFrame; rw [isSol_op]

theorem tframe_op : TFrame cs (QGFan.op χ) = TFrame cs χ := by
  funext Γ w e g; unfold TFrame; rw [frame_op]

theorem flat_op : FlatOn cs (QGFan.op χ) = FlatOn cs χ := by
  funext Γ N; unfold FlatOn; rw [tframe_op]

theorem edge_op {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} : IsEdgeBasis cs (QGFan.op χ) ω p ↔ IsEdgeBasis cs χ ω p := by
  unfold IsEdgeBasis CLBOUND.BV; rw [isSol_op]

/-- the colouring in which the nodes of the colour `c` are the black nodes -/
def ch (χ : Bicolouring cs) (c : Bool) : Bicolouring cs := if c then χ else QGFan.op χ

theorem ch_colour (c : Bool) (j : B) : (ch χ c).colour j = true ↔ χ.colour j = c := by
  cases c
  · show (!χ.colour j) = true ↔ _
    simp
  · exact Iff.rfl

theorem ch_tn (c : Bool) : tn cs (ch χ c) = tn cs χ := by cases c; exacts [tn_op, rfl]

theorem ch_flat (c : Bool) : FlatOn cs (ch χ c) = FlatOn cs χ := by cases c; exacts [flat_op, rfl]

theorem ch_edge (c : Bool) {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} : IsEdgeBasis cs (ch χ c) ω p ↔ IsEdgeBasis cs χ ω p := by cases c; exacts [edge_op, Iff.rfl]

/-- the factor of the node `j`: `s_j` at the colour `c`, `i s_j` at the other colour -/
noncomputable def ks (χ : Bicolouring cs) (c : Bool) (s : B → ℝ) (j : B) : ℂ := if χ.colour j = c then (s j : ℂ) else Complex.I * s j

theorem QQ_ch (c : Bool) (s : B → ℝ) (p : B → (B → ℂ) → ℂ) (z : B → ℂ) (j : B) : QQ (ch χ c) s p z j = ks χ c s j * p j z := by
  unfold QQ kc ks
  by_cases h : χ.colour j = c
  · rw [ite_eq_left ((ch_colour c j).2 h), ite_eq_left h, one_mul]
  · rw [ite_eq_right (fun h' => h ((ch_colour c j).1 h')), ite_eq_right h, mul_assoc]

theorem ks_ne {c : Bool} {s : B → ℝ} (hs : ∀ j, 0 < s j) (j : B) : ks χ c s j ≠ 0 := by
  have h : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs j).ne'
  unfold ks; split_ifs
  · exact h
  · exact mul_ne_zero Complex.I_ne_zero h

/-- a diagonal change of the coordinates -/
noncomputable def dgE (a : B → ℂ) (ha : ∀ j, a j ≠ 0) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfNeZero ℂ ℂ (a j) (ha j)

theorem dgE_apply (a : B → ℂ) (ha : ∀ j, a j ≠ 0) (w : B → ℂ) (j : B) : dgE a ha w j = a j * w j := rfl

/-- a continuous map to the regular points with a frame near each point gives a flat map -/
theorem flat_of_lift (hM : IsIrreducible M) {Y : (B → ℂ) → Reg cs} {N : Set (B → ℂ)} (hN : IsOpen N) (hY : ContinuousOn Y N)
    (h : ∀ w ∈ N, ∃ g, IsFrame cs χ g (Y w) ∧ ∀ᶠ w' in 𝓝 w, g (vc cs (Y w').1) = w') : FlatOn cs χ (fun w => oc cs (Y w)) N := by
  refine ⟨(oc_cont cs).comp_continuousOn hY, fun w hw e he => ?_⟩
  obtain ⟨g, h1, h2⟩ := h w hw
  obtain ⟨U, hU, hi⟩ := CLCOVER.oc_inj hM χ (Y w)
  have hT : TFrame cs χ (fun w => oc cs (Y w)) w (Y w) g := ⟨rfl, h1, ?_⟩
  · exact frame_lift cs hT he
  have h3 : ∀ᶠ w' in 𝓝 w, Y w' ∈ U := (hY.continuousAt (hN.mem_nhds hw)).eventually hU
  filter_upwards [(continuous_fst.tendsto (w, Y w)).eventually h3, (continuous_fst.tendsto (w, Y w)).eventually h2, (continuous_snd.tendsto (w, Y w)).eventually hU] with q h4 h5 h6 h7
  rw [← hi h4 h6 h7]; exact h5

/-- the parameters of the point `U`: `t_j = log (U_j / s_j)`, with the branch near the argument `a_j`, at the colour `c`, and `t_j = U_j / (i s_j)` at the other colour -/
noncomputable def tt (χ : Bicolouring cs) (c : Bool) (s a : B → ℝ) (U : B → ℂ) : B → ℂ := fun j =>
  if χ.colour j = c then Complex.log (U j / s j * Complex.exp (-(a j : ℂ) * Complex.I)) + a j * Complex.I else U j / (Complex.I * s j)

theorem exp_tt {c : Bool} {s a : B → ℝ} (hs : ∀ j, 0 < s j) {U : B → ℂ} {j : B} (hj : χ.colour j = c) (h : U j ≠ 0) : Complex.exp (tt χ c s a U j) = U j / s j := by
  unfold tt
  rw [ite_eq_left hj, Complex.exp_add, Complex.exp_log (mul_ne_zero (div_ne_zero h (Complex.ofReal_ne_zero.2 (hs j).ne')) (Complex.exp_ne_zero _)), mul_assoc, ← Complex.exp_add]
  rw [show -(a j : ℂ) * Complex.I + a j * Complex.I = 0 by ring, Complex.exp_zero, mul_one]

theorem ks_tt {c : Bool} {s a : B → ℝ} (hs : ∀ j, 0 < s j) {U : B → ℂ} (h : ∀ j, χ.colour j = c → U j ≠ 0) (j : B) : ks χ c s j * Vt χ c (tt χ c s a U) j = U j := by
  have h0 : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs j).ne'
  unfold ks Vt
  by_cases hj : χ.colour j = c
  · rw [ite_eq_left hj, ite_eq_left hj, exp_tt hs hj (h j hj)]; field_simp
  · rw [ite_eq_right hj, ite_eq_right hj]
    unfold tt
    rw [ite_eq_right hj]
    have := Complex.I_ne_zero
    field_simp

/-- two branches agree on the common part of their half planes -/
theorem branch {z : ℂ} {a b : ℝ} (ha : 0 < (z * Complex.exp (-(a : ℂ) * Complex.I)).re) (hb : 0 < (z * Complex.exp (-(b : ℂ) * Complex.I)).re) (hab : |a - b| ≤ Real.pi) :
    Complex.log (z * Complex.exp (-(a : ℂ) * Complex.I)) + a * Complex.I = Complex.log (z * Complex.exp (-(b : ℂ) * Complex.I)) + b * Complex.I := by
  have hz : z ≠ 0 := by rintro rfl; simp at ha
  have h1 : ∀ r : ℝ, Complex.exp (Complex.log (z * Complex.exp (-(r : ℂ) * Complex.I)) + r * Complex.I) = z := fun r => by
    rw [Complex.exp_add, Complex.exp_log (mul_ne_zero hz (Complex.exp_ne_zero _)), mul_assoc, ← Complex.exp_add, show -(r : ℂ) * Complex.I + r * Complex.I = 0 by ring, Complex.exp_zero, mul_one]
  have ha' := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
  have hb' := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hb)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((h1 a).trans (h1 b).symm)
  have h2 := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re] at h2
  simp only [mul_one, mul_zero, add_zero, sub_zero, zero_mul, zero_add] at h2
  have pi0 := Real.pi_pos
  rw [abs_lt] at ha' hb'
  rw [abs_le] at hab
  have h3 : (n : ℝ) < 1 := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith [ha'.1, ha'.2, hb'.1, hb'.2, hab.1, hab.2]
  have h4 : -1 < (n : ℝ) := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith [ha'.1, ha'.2, hb'.1, hb'.2, hab.1, hab.2]
  have h5 : n = 0 := by
    have h6 : n < 1 := by exact_mod_cast h3
    have h7 : -1 < n := by exact_mod_cast h4
    omega
  rw [h5] at hn
  simpa using hn

end Op

end CLBELT

end

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists mem_ap)

open HXT41 (levIdx)

section Joint

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the start of the two tube maps near a real point of the chamber -/
theorem start_loc (hM : IsIrreducible M) {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) {s : B → ℝ} (hs : ∀ j, 0 < s j)
    {Γ : Bool → (B → ℂ) → Orb cs} (hB : ∀ c, Base cs (ch χ c) p s (Γ c)) (c : Bool) {Y : (B → ℂ) → Reg cs} {U₀ : B → ℂ} (hY : ContinuousAt Y U₀) {x : B → ℝ} (hx : x ∈ oCh M) (h0 : vc cs (Y U₀).1 = re2c x)
    (hU : ∀ᶠ U in 𝓝 U₀, ∀ j, ks χ c s j * p j (vc cs (Y U).1) = U j) (h1 : ∀ j, χ.colour j = c → (U₀ j).im = 0 ∧ 0 < (U₀ j).re) (h2 : ∀ j, χ.colour j ≠ c → 0 < (U₀ j).im ∧ (U₀ j).re = 0) :
    (∀ᶠ U in 𝓝 U₀, U ∈ HP B → Γ c U = oc cs (Y U)) ∧
    ∀ᶠ U in 𝓝 U₀, (∀ j, χ.colour j = c → (U j).im < 0) → tn cs χ (-(Real.pi / 2)) (Γ (!c) fun j => if χ.colour j = c then -U j else U j) = oc cs (Y U) := by
  have pi0 := Real.pi_pos
  have hz : Tendsto (fun U => rv cs (Y U)) (𝓝 U₀) (𝓝 (re2c x)) := by
    have : Tendsto (fun U => rv cs (Y U)) (𝓝 U₀) (𝓝 (rv cs (Y U₀))) := (rv_emb.continuous.tendsto _).comp hY
    rwa [show rv cs (Y U₀) = re2c x from h0] at this
  have hq : ∀ {z : ℂ}, (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * z).im = √2 / 2 * (z.im + z.re) := fun {z} => by
    rw [im_exp_mul, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have r2 : (0 : ℝ) < √2 / 2 := by positivity
  have hb : ∀ c', ∀ᶠ U in 𝓝 U₀, rt cs χ (Real.pi / 4) (Γ c') (QQ (ch χ c') s p (rv cs (Y U))) = oc cs (Y U) := fun c' => by
    have h3 := base_real (cs := cs) (χ := ch χ c') (d := oc cs (Y U₀)) hM hω ((ch_edge c').2 hp) hs (hB c') hx
    filter_upwards [hz.eventually h3] with U h4
    rw [oz_rv] at h4
    rw [← h4]; unfold rt; rw [ch_tn]
  have hF : ∀ c', FlatOn cs χ (Γ c') (HP B) := fun c' => by have := (hB c').1; rwa [ch_flat] at this
  have ev : ∀ᶠ U in 𝓝 U₀, ∀ j, 0 < (U j).im + (U j).re := eventually_all.2 fun j => by
    have hc : Continuous fun U : B → ℂ => (U j).im + (U j).re := by fun_prop
    refine (hc.tendsto U₀).eventually (lt_mem_nhds ?_)
    by_cases hj : χ.colour j = c
    · rw [(h1 j hj).1, zero_add]; exact (h1 j hj).2
    · rw [(h2 j hj).2, add_zero]; exact (h2 j hj).1
  have ev' : ∀ᶠ U in 𝓝 U₀, ∀ j, χ.colour j ≠ c → 0 < (U j).im - (U j).re ∧ 0 < (U j).im := eventually_all.2 fun j => by
    by_cases hj : χ.colour j = c
    · exact Eventually.of_forall fun U h => absurd hj h
    · have hc : Continuous fun U : B → ℂ => (U j).im - (U j).re := by fun_prop
      have hc' : Continuous fun U : B → ℂ => (U j).im := by fun_prop
      filter_upwards [(hc.tendsto U₀).eventually (lt_mem_nhds (by rw [(h2 j hj).2, sub_zero]; exact (h2 j hj).1)), (hc'.tendsto U₀).eventually (lt_mem_nhds (h2 j hj).1)] with U a b _ using ⟨a, b⟩
  have ev'' : ∀ᶠ U in 𝓝 U₀, ∀ j, χ.colour j = c → 0 < (U j).re - (U j).im := eventually_all.2 fun j => by
    by_cases hj : χ.colour j = c
    · have hc : Continuous fun U : B → ℂ => (U j).re - (U j).im := by fun_prop
      filter_upwards [(hc.tendsto U₀).eventually (lt_mem_nhds (by rw [(h1 j hj).1, sub_zero]; exact (h1 j hj).2))] with U a _ using a
    · exact Eventually.of_forall fun U h => absurd h hj
  constructor
  · filter_upwards [hb c, hU, ev] with U h3 h4 h5 h6
    have h7 : QQ (ch χ c) s p (rv cs (Y U)) = U := funext fun j => by rw [QQ_ch]; exact h4 j
    rw [h7] at h3
    rw [← h3, rt_eq hM (hF c) (by rw [abs_of_pos (by linarith)]; linarith) h6 fun j => ?_]
    rw [Pi.smul_apply, smul_eq_mul, hq]; exact mul_pos r2 (h5 j)
  · filter_upwards [hb (!c), hU, ev', ev''] with U h3 h4 h5 h6 h7
    set Q := QQ (ch χ (!c)) s p (rv cs (Y U)) with hQ
    have hne : ∀ j, χ.colour j = (!c) ↔ χ.colour j ≠ c := fun j => by cases χ.colour j <;> cases c <;> simp
    have k1 : (fun j => if χ.colour j = c then -U j else U j) = Complex.I • Q := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, hQ, QQ_ch]
      have h8 := h4 j
      unfold ks at h8 ⊢
      by_cases hj : χ.colour j = c
      · rw [ite_eq_left hj] at h8 ⊢
        rw [ite_eq_right (by rw [hne]; exact not_not.2 hj), ← h8]
        show -(_ * p j (rv cs (Y U))) = _
        linear_combination (-(s j : ℂ) * p j (rv cs (Y U))) * Complex.I_mul_I
      · rw [ite_eq_right hj] at h8 ⊢
        rw [ite_eq_left ((hne j).2 hj), ← h8]
        show Complex.I * _ * p j (rv cs (Y U)) = _
        ring
    have k0 : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • Q = Complex.I • Q := by
      rw [exp_smul_smul, show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring]
      congr 1; push_cast; exact Complex.exp_pi_div_two_mul_I
    have k2 : Complex.I • Q ∈ HP B := fun j => by
      rw [← k1]
      by_cases hj : χ.colour j = c
      · show 0 < (if χ.colour j = c then -U j else U j).im
        rw [ite_eq_left hj, Complex.neg_im]; linarith [h7 j hj]
      · show 0 < (if χ.colour j = c then -U j else U j).im
        rw [ite_eq_right hj]; exact (h5 j hj).2
    have k3 : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • Q ∈ HP B := fun j => by
      have k4 : Q j = -Complex.I * (if χ.colour j = c then -U j else U j) := by
        have := congrFun k1 j
        rw [Pi.smul_apply, smul_eq_mul] at this
        rw [this, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      rw [Pi.smul_apply, smul_eq_mul, hq]
      refine mul_pos r2 ?_
      rw [k4]
      by_cases hj : χ.colour j = c
      · rw [ite_eq_left hj]; have := h6 j hj; simp; linarith
      · rw [ite_eq_right hj]; have := (h5 j hj).1; simp; linarith
    have k5 := (hF (!c)).rot hM k3 (θ := Real.pi / 4) (by rw [abs_of_pos (by linarith)]; linarith) (by rw [k0]; exact k2)
    rw [k0] at k5
    rw [k1, k5, ← h3, ← tn_add]
    unfold rt; congr 1; ring

end Joint

end CLBELT

end

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists mem_ap)

open HXT41 (levIdx)

section Region

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {c : Bool} {s a : B → ℝ} {m δ : ℝ} {X : (B → ℂ) → Reg cs} {p : B → (B → ℂ) → ℂ} {d : B → B → ℝ}

/-- the region near the face: `U_k` small at the colour `c`, `U_i / (i s_i)` near 1 at the other colour -/
def Rg (χ : Bicolouring cs) (c : Bool) (s : B → ℝ) (m δ : ℝ) : Set (B → ℂ) := {U | ∀ j, if χ.colour j = c then ‖U j‖ < s j * Real.exp m else ‖U j / (Complex.I * s j) - 1‖ < δ}

/-- the half planes of the branches -/
def Hf (χ : Bicolouring cs) (c : Bool) (s a : B → ℝ) : Set (B → ℂ) := {U | ∀ j, χ.colour j = c → 0 < (U j / s j * Complex.exp (-(a j : ℂ) * Complex.I)).re}

theorem Rg_open : IsOpen (Rg χ c s m δ) := by
  have : Rg χ c s m δ = ⋂ j, {U | if χ.colour j = c then ‖U j‖ < s j * Real.exp m else ‖U j / (Complex.I * s j) - 1‖ < δ} := by ext U; simp [Rg]
  rw [this]
  refine isOpen_iInter_of_finite fun j => ?_
  by_cases hj : χ.colour j = c
  · simp only [hj, ite_true]; exact isOpen_lt (by fun_prop) continuous_const
  · simp only [hj, ite_false]; exact isOpen_lt (by fun_prop) continuous_const

theorem Hf_open : IsOpen (Hf χ c s a) := by
  have : Hf χ c s a = ⋂ j, {U | χ.colour j = c → 0 < (U j / s j * Complex.exp (-(a j : ℂ) * Complex.I)).re} := by ext U; simp [Hf]
  rw [this]
  refine isOpen_iInter_of_finite fun j => ?_
  by_cases hj : χ.colour j = c
  · simp only [hj, forall_true_left]; exact isOpen_lt continuous_const (Complex.continuous_re.comp (by fun_prop))
  · simp only [hj, false_imp_iff, Set.setOf_true]; exact isOpen_univ

theorem Rg_convex : Convex ℝ (Rg χ c s m δ) := fun U hU V hV x y hx hy hxy j => by
  have h1 := hU j
  have h2 := hV j
  have key : ∀ {A C r : ℝ}, A < r → C < r → x * A + y * C < r := fun {A C r} h3 h4 => by
    rcases hx.eq_or_lt with rfl | hx
    · have : y = 1 := by linarith
      subst this; linarith
    · have h5 := mul_lt_mul_of_pos_left h3 hx
      have h6 := mul_le_mul_of_nonneg_left h4.le hy
      calc x * A + y * C < x * r + y * r := by linarith
        _ = r := by rw [← add_mul, hxy, one_mul]
  by_cases hj : χ.colour j = c
  · rw [ite_eq_left hj] at h1 h2 ⊢
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    show ‖(x : ℝ) • U j‖ + ‖(y : ℝ) • V j‖ < _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hx, Real.norm_of_nonneg hy]
    exact key h1 h2
  · rw [ite_eq_right hj] at h1 h2 ⊢
    have h3 : (x • U + y • V) j / (Complex.I * s j) - 1 = (x : ℂ) * (U j / (Complex.I * s j) - 1) + (y : ℂ) * (V j / (Complex.I * s j) - 1) := by
      have h4 : (x : ℂ) + y = 1 := by exact_mod_cast hxy
      show ((x : ℝ) • U j + (y : ℝ) • V j) / _ - 1 = _
      rw [Complex.real_smul, Complex.real_smul]
      linear_combination h4
    rw [h3]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx, Real.norm_of_nonneg hy]
    exact key h1 h2

theorem Hf_ne {U : B → ℂ} (h : U ∈ Hf χ c s a) (j : B) (hj : χ.colour j = c) : U j ≠ 0 := by
  intro h0
  have := h j hj
  rw [h0, zero_div, zero_mul] at this
  simp at this

theorem tt_arg {U : B → ℂ} (h : U ∈ Hf χ c s a) {j : B} (hj : χ.colour j = c) : |(tt χ c s a U j).im - a j| < Real.pi / 2 := by
  have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (h j hj))
  unfold tt
  rw [ite_eq_left hj, Complex.add_im, Complex.log_im]
  simpa using h1

theorem tt_re (hs : ∀ j, 0 < s j) {U : B → ℂ} (h : U ∈ Hf χ c s a) (hU : U ∈ Rg χ c s m δ) {j : B} (hj : χ.colour j = c) : (tt χ c s a U j).re < m := by
  have h1 := hU j
  rw [ite_eq_left hj] at h1
  have h0 := Hf_ne h j hj
  have e1 : ‖Complex.exp (-(a j : ℂ) * Complex.I)‖ = 1 := by rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _
  have h2 : ‖U j / s j * Complex.exp (-(a j : ℂ) * Complex.I)‖ = ‖U j‖ / s j := by
    rw [norm_mul, e1, mul_one, norm_div, Complex.norm_real, Real.norm_of_nonneg (hs j).le]
  unfold tt
  rw [ite_eq_left hj, Complex.add_re, Complex.log_re, h2]
  have h3 : ((a j : ℂ) * Complex.I).re = 0 := by simp
  rw [h3, add_zero, Real.log_lt_iff_lt_exp (div_pos (norm_pos_iff.2 h0) (hs j)), div_lt_iff₀ (hs j), mul_comm]
  exact h1

theorem tt_mem (hs : ∀ j, 0 < s j) (ha : ∀ j, |a j| ≤ Real.pi) {U : B → ℂ} (h : U ∈ Hf χ c s a) (hU : U ∈ Rg χ c s m δ) : tt χ c s a U ∈ JDom χ c (fun _ => 1) m (2 * Real.pi) δ := fun j => by
  by_cases hj : χ.colour j = c
  · rw [ite_eq_left hj]
    refine ⟨tt_re hs h hU hj, ?_⟩
    have h1 := tt_arg h hj
    have h2 := ha j
    have := Real.pi_pos
    rw [abs_lt] at h1 ⊢; rw [abs_le] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := hU j
    rw [ite_eq_right hj] at h1 ⊢
    unfold tt
    rw [ite_eq_right hj, Complex.ofReal_one]; exact h1

theorem JDom_open (v : B → ℝ) (A : ℝ) : IsOpen (JDom χ c v m A δ) := by
  have : JDom χ c v m A δ = ⋂ j, {t : B → ℂ | if χ.colour j = c then (t j).re < m ∧ |(t j).im| < A else ‖t j - v j‖ < δ} := by ext U; simp [JDom]
  rw [this]
  refine isOpen_iInter_of_finite fun j => ?_
  by_cases hj : χ.colour j = c
  · simp only [hj, ite_true]
    have h1 : Continuous fun t : B → ℂ => (t j).re := Complex.continuous_re.comp (continuous_apply j)
    have h2 : Continuous fun t : B → ℂ => |(t j).im| := (Complex.continuous_im.comp (continuous_apply j)).abs
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  · simp only [hj, ite_false]; exact isOpen_lt (by fun_prop) continuous_const

theorem tt_contAt {U : B → ℂ} (h : ∀ j, χ.colour j = c → U j / s j * Complex.exp (-(a j : ℂ) * Complex.I) ∈ Complex.slitPlane) : ContinuousAt (tt χ c s a) U := by
  refine continuousAt_pi.2 fun j => ?_
  unfold tt
  by_cases hj : χ.colour j = c
  · simp only [hj, ite_true]
    have h1 : ContinuousAt (fun V : B → ℂ => V j / s j * Complex.exp (-(a j : ℂ) * Complex.I)) U := (((continuous_apply j).div_const _).mul_const _).continuousAt
    exact (h1.clog (h j hj)).add continuousAt_const
  · simp only [hj, ite_false]; exact ((continuous_apply j).div_const _).continuousAt

/-- the lift of JOINT, in the coordinates `U`, is flat -/
theorem flatX (hM : IsIrreducible M) (hs : ∀ j, 0 < s j) (ha : ∀ j, |a j| ≤ Real.pi) (hX : ContinuousOn X (JDom χ c (fun _ => 1) m (2 * Real.pi) δ))
    (hg : ∀ t ∈ JDom χ c (fun _ => 1) m (2 * Real.pi) δ, ∃ g, IsFrame cs χ g (X t) ∧ ∀ᶠ t' in 𝓝 t, g (vc cs (X t').1) = Vt χ c t') :
    FlatOn cs χ (fun U => oc cs (X (tt χ c s a U))) (Rg χ c s m δ ∩ Hf χ c s a) := by
  have hc : ∀ U ∈ Rg χ c s m δ ∩ Hf χ c s a, ContinuousAt (tt χ c s a) U := fun U hU => tt_contAt fun j hj => Or.inl (hU.2 j hj)
  refine flat_of_lift hM (Rg_open.inter Hf_open) (fun U hU => ?_) fun U hU => ?_
  · exact (ContinuousAt.comp (g := X) (f := tt χ c s a) (hX.continuousAt ((JDom_open _ _).mem_nhds (tt_mem hs ha hU.2 hU.1))) (hc U hU)).continuousWithinAt
  · obtain ⟨g, h1, h2⟩ := hg _ (tt_mem hs ha hU.2 hU.1)
    refine ⟨fun z => dgE (ks χ c s) (ks_ne hs) (g z), ?_, ?_⟩
    · have := frame_scale (e := X (tt χ c s a U)) (e₁ := X (tt χ c s a U)) (s := 0) (by rw [Complex.exp_zero, one_smul]) h1 (dgE (ks χ c s) (ks_ne hs))
      simpa only [Complex.exp_zero, one_smul] using this
    · filter_upwards [(hc U hU).eventually h2, (Rg_open.inter Hf_open).mem_nhds hU] with V h3 h4
      funext j
      rw [dgE_apply, h3]
      exact ks_tt hs (Hf_ne h4.2) j

/-- the chart change of the joint: `U_i ↦ U_i + ∑_(k ∈ S) (s_i d_ki / s_k) U_k` at the other colour -/
noncomputable def ES (χ : Bicolouring cs) (c : Bool) (s : B → ℝ) (d : B → B → ℝ) (S : Finset B) (U : B → ℂ) : B → ℂ := fun j =>
  if χ.colour j = c then U j else U j + ∑ k ∈ S, ((s j * d k j / s k : ℝ) : ℂ) * U k

theorem ES_eq {S : Finset B} (U : B → ℂ) {j : B} (hj : χ.colour j = c) : ES χ c s d S U j = U j := by unfold ES; rw [ite_eq_left hj]

theorem ES_ne {S : Finset B} (U : B → ℂ) {j : B} (hj : χ.colour j ≠ c) : ES χ c s d S U j = U j + ∑ k ∈ S, ((s j * d k j / s k : ℝ) : ℂ) * U k := by unfold ES; rw [ite_eq_right hj]

/-- the shift of the parameters by `-2πi` at the nodes of `S` -/
noncomputable def sh (χ : Bicolouring cs) (c : Bool) (d : B → B → ℝ) (S : Finset B) (t : B → ℂ) : B → ℂ := fun j =>
  if χ.colour j = c then (if j ∈ S then t j - 2 * Real.pi * Complex.I else t j) else t j - Complex.I * ∑ k ∈ S, (d k j : ℂ) * Complex.exp (t k)

/-- **the shift does not change the point of the orbit space** -/
theorem shift_eq (hs : ∀ j, 0 < s j) {S : Finset B} (hS : ∀ k ∈ S, χ.colour k = c)
    (hX : ∀ t ∈ JDom χ c (fun _ => 1) m (2 * Real.pi) δ, ∀ k, χ.colour k = c →
      (fun j => if j = k then t k + 2 * Real.pi * Complex.I else if χ.colour j = c then t j else t j + Complex.I * d k j * Complex.exp (t k)) ∈ JDom χ c (fun _ => 1) m (2 * Real.pi) δ →
      oc cs (X fun j => if j = k then t k + 2 * Real.pi * Complex.I else if χ.colour j = c then t j else t j + Complex.I * d k j * Complex.exp (t k)) = oc cs (X t))
    {U : B → ℂ} (hU : U ∈ Rg χ c s m δ) (hH : U ∈ Hf χ c s fun j => if j ∈ S then Real.pi else 0)
    (hsm : ∀ j, χ.colour j ≠ c → ‖U j / (Complex.I * s j) - 1‖ + ∑ k ∈ S, |d k j| * (‖U k‖ / s k) < δ) :
    oc cs (X (tt χ c s (fun j => if j ∈ S then Real.pi else 0) U)) = oc cs (X (tt χ c s (fun j => if j ∈ S then -Real.pi else 0) (ES χ c s d S U))) := by
  have pi0 := Real.pi_pos
  set a₁ : B → ℝ := fun j => if j ∈ S then Real.pi else 0 with ha₁
  have ha : ∀ j, |a₁ j| ≤ Real.pi := fun j => by
    rw [ha₁]; dsimp only; split_ifs
    · rw [abs_of_pos pi0]
    · rw [abs_zero]; exact pi0.le
  set t := tt χ c s a₁ U with ht
  have h0 := tt_mem hs ha hH hU
  have hex : ∀ k ∈ S, Complex.exp (t k) = U k / s k := fun k hk => exp_tt hs (hS k hk) (Hf_ne hH k (hS k hk))
  have hmem : ∀ S' ⊆ S, sh χ c d S' t ∈ JDom χ c (fun _ => 1) m (2 * Real.pi) δ := fun S' hS' j => by
    unfold sh
    have h1 := h0 j
    by_cases hj : χ.colour j = c
    · rw [ite_eq_left hj] at h1
      rw [ite_eq_left hj, ite_eq_left hj]
      by_cases hk : j ∈ S'
      · rw [ite_eq_left hk]
        have h2 := tt_arg hH hj
        have h3 : a₁ j = Real.pi := by rw [ha₁]; exact ite_eq_left (hS' hk)
        rw [h3, abs_lt] at h2
        have e1 : (t j - 2 * Real.pi * Complex.I).re = (t j).re := by simp
        have e2 : (t j - 2 * Real.pi * Complex.I).im = (t j).im - 2 * Real.pi := by simp
        rw [e1, e2]
        refine ⟨h1.1, abs_lt.2 ⟨?_, ?_⟩⟩ <;> linarith [h2.1, h2.2]
      · rw [ite_eq_right hk]; exact h1
    · rw [ite_eq_right hj, ite_eq_right hj]
      have h2 := hsm j hj
      have h3 : t j = U j / (Complex.I * s j) := by rw [ht]; unfold tt; rw [ite_eq_right hj]
      rw [h3, Complex.ofReal_one, show U j / (Complex.I * s j) - Complex.I * ∑ k ∈ S', (d k j : ℂ) * Complex.exp (t k) - 1 = (U j / (Complex.I * s j) - 1) - Complex.I * ∑ k ∈ S', (d k j : ℂ) * Complex.exp (t k) by ring]
      refine lt_of_le_of_lt (norm_sub_le _ _) (lt_of_le_of_lt (add_le_add_right ?_ _) h2)
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hS' fun k _ _ => mul_nonneg (abs_nonneg _) (div_nonneg (norm_nonneg _) (hs k).le)))
      rw [hex k (hS' hk), norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hs k).le, Real.norm_eq_abs]
  have hind : ∀ S' ⊆ S, oc cs (X (sh χ c d S' t)) = oc cs (X t) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty =>
      intro _
      congr 2; funext j; unfold sh; simp
    | insert k S' hk ih =>
      intro hS'
      have hkS : k ∈ S := hS' (Finset.mem_insert_self _ _)
      have hsub : S' ⊆ S := fun x hx => hS' (Finset.mem_insert_of_mem hx)
      have h2 : (fun j => if j = k then sh χ c d (insert k S') t k + 2 * Real.pi * Complex.I else if χ.colour j = c then sh χ c d (insert k S') t j else sh χ c d (insert k S') t j + Complex.I * d k j * Complex.exp (sh χ c d (insert k S') t k)) = sh χ c d S' t := by
        funext j
        have h3 : sh χ c d (insert k S') t k = t k - 2 * Real.pi * Complex.I := by
          unfold sh; rw [ite_eq_left (hS k hkS), ite_eq_left (Finset.mem_insert_self _ _)]
        have h4 : Complex.exp (t k - 2 * Real.pi * Complex.I) = Complex.exp (t k) := by rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
        rw [h3, h4]
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left rfl, sub_add_cancel]
          unfold sh; rw [ite_eq_left (hS j hkS), ite_eq_right hk]
        · rw [ite_eq_right hjk]
          unfold sh
          by_cases hj : χ.colour j = c
          · simp only [hj, ite_true, Finset.mem_insert, hjk, false_or]
          · simp only [hj, ite_false, Finset.sum_insert hk]; ring
      have h5 := hX _ (hmem _ hS') k (hS k hkS) (by rw [h2]; exact hmem _ hsub)
      rw [h2] at h5
      rw [← h5, ih hsub]
  rw [← hind S subset_rfl]
  congr 2
  funext j
  unfold sh
  by_cases hj : χ.colour j = c
  · rw [ite_eq_left hj, ht]; unfold tt
    rw [ite_eq_left hj, ite_eq_left hj, ES_eq _ hj]
    dsimp only
    by_cases hk : j ∈ S
    · have h3 : a₁ j = Real.pi := by rw [ha₁]; exact ite_eq_left hk
      rw [ite_eq_left hk, h3]
      simp only [hk, ite_true]
      have h4 : Complex.exp (-(Real.pi : ℂ) * Complex.I) = Complex.exp (-((-Real.pi : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_neg, neg_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      rw [h4]; push_cast; ring
    · have h3 : a₁ j = 0 := by rw [ha₁]; exact ite_eq_right hk
      rw [ite_eq_right hk, h3]
      simp only [hk, ite_false]
  · rw [ite_eq_right hj, ht]
    have h6 : ∑ k ∈ S, (d k j : ℂ) * Complex.exp (tt χ c s a₁ U k) = ∑ k ∈ S, (d k j : ℂ) * (U k / s k) := Finset.sum_congr rfl fun k hk => by rw [← hex k hk]
    rw [h6]; unfold tt
    rw [ite_eq_right hj, ite_eq_right hj, ES_ne _ hj]
    have hsj : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs j).ne'
    have hI := Complex.I_ne_zero
    rw [add_div, Finset.sum_div, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hsk : (s k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs k).ne'
    push_cast
    field_simp
    linear_combination (-(d k j : ℂ) * U k) * Complex.I_sq

end Region

end CLBELT

end

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists mem_ap)

open HXT41 (levIdx)

section JointU

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {c : Bool} {s a b : B → ℝ} {m δ δ' : ℝ} {X : (B → ℂ) → Reg cs} {p : B → (B → ℂ) → ℂ} {d : B → B → ℝ} {U : B → ℂ}

theorem JDom_mono {v : B → ℝ} {A : ℝ} (h : δ ≤ δ') : JDom χ c v m A δ ⊆ JDom χ c v m A δ' := fun t ht j => by
  have := ht j
  by_cases hj : χ.colour j = c
  · rw [ite_eq_left hj] at this ⊢; exact this
  · rw [ite_eq_right hj] at this ⊢; exact this.trans_le h

theorem tt_congr (h1 : U ∈ Hf χ c s a) (h2 : U ∈ Hf χ c s b) (hab : ∀ j, |a j - b j| ≤ Real.pi) : tt χ c s a U = tt χ c s b U := funext fun j => by
  unfold tt
  by_cases hj : χ.colour j = c
  · rw [ite_eq_left hj, ite_eq_left hj]; exact branch (h1 j hj) (h2 j hj) (hab j)
  · rw [ite_eq_right hj, ite_eq_right hj]

theorem re_half (r : ℝ) (z : ℂ) : (z * Complex.exp (-(r : ℂ) * Complex.I)).re = Real.cos r * z.re + Real.sin r * z.im := by
  rw [← Complex.ofReal_neg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]; ring

theorem Hf_iff : U ∈ Hf χ c s a ↔ ∀ j, χ.colour j = c → 0 < (Real.cos (a j) * (U j).re + Real.sin (a j) * (U j).im) / s j := by
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [re_half, Complex.div_ofReal_re, Complex.div_ofReal_im]
  rw [show Real.cos (a j) * ((U j).re / s j) + Real.sin (a j) * ((U j).im / s j) = (Real.cos (a j) * (U j).re + Real.sin (a j) * (U j).im) / s j by ring]

/-- a number near `i s` is in the upper half plane -/
theorem im_near {z : ℂ} {r : ℝ} (hr : 0 < r) (h : ‖z / (Complex.I * r) - 1‖ < 1) : 0 < z.im := by
  have h1 : z = Complex.I * r * (1 + (z / (Complex.I * r) - 1)) := by
    have := Complex.I_ne_zero
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    field_simp; ring
  have h2 := (abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm _) h)).1
  have h3 : z.im = r * (1 + (z / (Complex.I * r) - 1).re) := by
    conv_lhs => rw [h1]
    generalize z / (Complex.I * r) - 1 = e
    simp [Complex.mul_im, Complex.mul_re]
  rw [h3]; exact mul_pos hr (by linarith)

/-- **the two tube maps near the open face of the colour `c`**, for the full regions of the coordinates `U` -/
theorem full_loc (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j)
    {Γ : Bool → (B → ℂ) → Orb cs} (hB : ∀ c, Base cs (ch χ c) p s (Γ c)) (hδ : 0 < δ)
    (hX : ContinuousOn X (JDom χ c (fun _ => 1) m (2 * Real.pi) δ))
    (hg : ∀ t ∈ JDom χ c (fun _ => 1) m (2 * Real.pi) δ, ∃ g, IsFrame cs χ g (X t) ∧ ∀ᶠ t' in 𝓝 t, g (vc cs (X t').1) = Vt χ c t')
    (hr : ∀ t ∈ JDom χ c (fun _ => 1) m (2 * Real.pi) δ, (∀ j, (t j).im = 0) → (∃ x ∈ oCh M, vc cs (X t).1 = re2c x) ∧ ∀ᶠ t' in 𝓝 t, ∀ j, p j (vc cs (X t').1) = Vt χ c t' j) :
    (∀ U ∈ HP B ∩ Rg χ c s m δ, Γ c U = oc cs (X (tt χ c s (fun _ => Real.pi / 2) U))) ∧
    ∀ U ∈ {U : B → ℂ | ∀ j, if χ.colour j = c then (U j).im < 0 else 0 < (U j).im} ∩ Rg χ c s m δ,
      tn cs χ (-(Real.pi / 2)) (Γ (!c) fun j => if χ.colour j = c then -U j else U j) = oc cs (X (tt χ c s (fun _ => -(Real.pi / 2)) U)) := by
  have pi0 := Real.pi_pos
  have hI := Complex.I_ne_zero
  have hsc : ∀ j, (s j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hs j).ne'
  have hF : ∀ c', FlatOn cs χ (Γ c') (HP B) := fun c' => by have := (hB c').1; rwa [ch_flat] at this
  let U₀ : B → ℂ := fun j => if χ.colour j = c then ((s j * Real.exp (m - 1) : ℝ) : ℂ) else Complex.I * s j
  let t₀ : B → ℂ := fun j => if χ.colour j = c then ((m - 1 : ℝ) : ℂ) else 1
  have u1 : ∀ j, χ.colour j = c → U₀ j = ((s j * Real.exp (m - 1) : ℝ) : ℂ) := fun j hj => ite_eq_left hj
  have u2 : ∀ j, χ.colour j ≠ c → U₀ j = Complex.I * s j := fun j hj => ite_eq_right hj
  have hU₀ : U₀ ∈ Rg χ c s m δ := fun j => by
    by_cases hj : χ.colour j = c
    · rw [ite_eq_left hj, u1 j hj, Complex.norm_real, Real.norm_of_nonneg (mul_pos (hs j) (Real.exp_pos _)).le]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (hs j)
    · rw [ite_eq_right hj, u2 j hj, div_self (mul_ne_zero hI (hsc j)), sub_self, norm_zero]; exact hδ
  have ht₀ : t₀ ∈ JDom χ c (fun _ => 1) m (2 * Real.pi) δ := fun j => by
    by_cases hj : χ.colour j = c
    · rw [ite_eq_left hj, show t₀ j = ((m - 1 : ℝ) : ℂ) from ite_eq_left hj, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hj, show t₀ j = 1 from ite_eq_right hj, Complex.ofReal_one, sub_self, norm_zero]; exact hδ
  have him : ∀ j, (t₀ j).im = 0 := fun j => by
    by_cases hj : χ.colour j = c
    · rw [show t₀ j = ((m - 1 : ℝ) : ℂ) from ite_eq_left hj, Complex.ofReal_im]
    · rw [show t₀ j = 1 from ite_eq_right hj, Complex.one_im]
  obtain ⟨⟨x, hx, hxv⟩, hpx⟩ := hr t₀ ht₀ him
  have loc : ∀ r : ℝ, r = Real.pi / 2 ∨ r = -(Real.pi / 2) → ContinuousAt (fun U => X (tt χ c s (fun _ => r) U)) U₀ ∧ tt χ c s (fun _ => r) U₀ = t₀ ∧
      ∀ᶠ U in 𝓝 U₀, ∀ j, ks χ c s j * p j (vc cs (X (tt χ c s (fun _ => r) U)).1) = U j := fun r hr' => by
    have hsr : Real.sin r ≠ 0 := by rcases hr' with rfl | rfl <;> simp
    have hrpi : |r| ≤ Real.pi / 2 := by
      rcases hr' with rfl | rfl
      · rw [abs_of_pos (by linarith)]
      · rw [abs_neg, abs_of_pos (by linarith)]
    have e0 : ∀ j, χ.colour j = c → U₀ j / s j = ((Real.exp (m - 1) : ℝ) : ℂ) := fun j hj => by
      rw [u1 j hj]; push_cast; field_simp [hsc j]
    have h1 : ContinuousAt (tt χ c s fun _ => r) U₀ := tt_contAt fun j hj => by
      right
      rw [e0 j hj, Complex.im_ofReal_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      exact mul_ne_zero (Real.exp_pos _).ne' (neg_ne_zero.2 hsr)
    have h2 : tt χ c s (fun _ => r) U₀ = t₀ := funext fun j => by
      unfold tt
      by_cases hj : χ.colour j = c
      · rw [ite_eq_left hj, e0 j hj, show t₀ j = ((m - 1 : ℝ) : ℂ) from ite_eq_left hj]
        have e1 : ((Real.exp (m - 1) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * Complex.I) = Complex.exp (((m - 1 : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg]
        have e2 : (((m - 1 : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * Complex.I).im = -r := by simp
        rw [abs_le] at hrpi
        rw [e1, Complex.log_exp (by rw [e2]; linarith [hrpi.2]) (by rw [e2]; linarith [hrpi.1])]
        push_cast; ring
      · rw [ite_eq_right hj, u2 j hj, show t₀ j = 1 from ite_eq_right hj, div_self (mul_ne_zero hI (hsc j))]
    have h3 : Tendsto (tt χ c s fun _ => r) (𝓝 U₀) (𝓝 t₀) := by have := h1.tendsto; rwa [h2] at this
    refine ⟨ContinuousAt.comp (g := X) (f := tt χ c s fun _ => r) (by rw [h2]; exact hX.continuousAt ((JDom_open _ _).mem_nhds ht₀)) h1, h2, ?_⟩
    have h4 : ∀ᶠ U in 𝓝 U₀, ∀ j, χ.colour j = c → U j ≠ 0 := eventually_all.2 fun j => by
      by_cases hj : χ.colour j = c
      · have := (continuous_apply j).tendsto U₀
        filter_upwards [this.eventually (isOpen_ne.mem_nhds (show U₀ j ≠ 0 by rw [u1 j hj]; exact Complex.ofReal_ne_zero.2 (mul_pos (hs j) (Real.exp_pos _)).ne'))] with U h _ using h
      · exact Eventually.of_forall fun U h => absurd h hj
    filter_upwards [h3.eventually hpx, h4] with U h5 h6 j
    rw [h5 j]; exact ks_tt hs h6 j
  have v1 : ∀ j, χ.colour j = c → (U₀ j).im = 0 ∧ 0 < (U₀ j).re := fun j hj => by
    rw [u1 j hj, Complex.ofReal_im, Complex.ofReal_re]; exact ⟨rfl, mul_pos (hs j) (Real.exp_pos _)⟩
  have v2 : ∀ j, χ.colour j ≠ c → 0 < (U₀ j).im ∧ (U₀ j).re = 0 := fun j hj => by
    rw [u2 j hj]; simp [hs j]
  have side : ∀ (σ : ℝ), σ ≠ 0 → ∀ P : (B → ℂ) → Prop, (∀ᶠ U in 𝓝 U₀, P U) → ∃ U₁ : B → ℂ, P U₁ ∧ U₁ ∈ Rg χ c s m δ ∧ ∃ ε > 0, ∀ j, (U₁ j).im = if χ.colour j = c then σ * ε else s j := fun σ hσ P hP => by
    let L : ℝ → B → ℂ := fun ε j => U₀ j + if χ.colour j = c then ((σ * ε : ℝ) : ℂ) * Complex.I else 0
    have hL : Continuous L := continuous_pi fun j => by
      by_cases hj : χ.colour j = c
      · simp only [L, hj, ite_true]; fun_prop
      · simp only [L, hj, ite_false]; fun_prop
    have hL0 : L 0 = U₀ := funext fun j => by simp [L]
    have h1 : Tendsto L (𝓝[>] 0) (𝓝 U₀) := by have := hL.tendsto 0; rw [hL0] at this; exact this.mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
    obtain ⟨ε, h3, h4, h5⟩ := ((h1.eventually hP).and ((h1.eventually (Rg_open.mem_nhds hU₀)).and h2)).exists
    refine ⟨L ε, h3, h4, ε, h5, fun j => ?_⟩
    by_cases hj : χ.colour j = c
    · rw [ite_eq_left hj]; simp [L, hj, (v1 j hj).1]
    · rw [ite_eq_right hj]; simp [L, hj, u2 j hj]
  constructor
  · obtain ⟨l1, l2, l3⟩ := loc _ (Or.inl rfl)
    have h1 := (start_loc hM hω hp hs hB c l1 hx (by rw [l2]; exact hxv) l3 v1 v2).1
    have hopen : IsOpen (HP B ∩ Rg χ c s m δ) := HP_open.inter Rg_open
    have hsub : HP B ∩ Rg χ c s m δ ⊆ Rg χ c s m δ ∩ Hf χ c s fun _ => Real.pi / 2 := fun U hU => ⟨hU.2, Hf_iff.2 fun j _ => by
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, one_mul]; exact div_pos (hU.1 j) (hs j)⟩
    obtain ⟨U₁, h2, h3, ε, h4, h5⟩ := side 1 one_ne_zero _ h1.eventually_nhds
    have h6 : U₁ ∈ HP B := fun j => by
      rw [h5 j]; split_ifs
      · rw [one_mul]; exact h4
      · exact hs j
    refine FlatOn.uniq hM hopen (HP_convex.inter Rg_convex).isPreconnected ((hF c).mono Set.inter_subset_left)
      ((flatX hM hs (fun j => by rw [abs_of_pos (by linarith)]; linarith) hX hg).mono hsub) ⟨h6, h3⟩ ?_
    filter_upwards [h2, HP_open.mem_nhds h6] with U h7 h8 using h7 h8
  · obtain ⟨l1, l2, l3⟩ := loc _ (Or.inr rfl)
    have h1 := (start_loc hM hω hp hs hB c l1 hx (by rw [l2]; exact hxv) l3 v1 v2).2
    have hσ : ∀ j, (if χ.colour j = c then (-1 : ℂ) else 1) ≠ 0 := fun j => by split_ifs <;> simp
    let L := dgE (fun j => if χ.colour j = c then (-1 : ℂ) else 1) hσ
    have hL : ∀ U : B → ℂ, L U = fun j => if χ.colour j = c then -U j else U j := fun U => funext fun j => by
      show (if χ.colour j = c then (-1 : ℂ) else 1) * U j = _
      split_ifs <;> ring
    have hset : {U : B → ℂ | ∀ j, if χ.colour j = c then (U j).im < 0 else 0 < (U j).im} = L ⁻¹' HP B := by
      ext U
      rw [Set.mem_preimage, hL]
      refine forall_congr' fun j => ?_
      dsimp only
      split_ifs
      · rw [Complex.neg_im, neg_pos]
      · exact Iff.rfl
    have hflat := (hF (!c)).lin (-(Real.pi / 2)) L
    rw [← hset] at hflat
    simp only [hL] at hflat
    have hopen : IsOpen ({U : B → ℂ | ∀ j, if χ.colour j = c then (U j).im < 0 else 0 < (U j).im} ∩ Rg χ c s m δ) := by
      rw [hset]; exact (pre_open HP_open L).inter Rg_open
    have hconv : Convex ℝ ({U : B → ℂ | ∀ j, if χ.colour j = c then (U j).im < 0 else 0 < (U j).im} ∩ Rg χ c s m δ) := by
      rw [hset]; exact (pre_convex HP_convex L).inter Rg_convex
    have hsub : {U : B → ℂ | ∀ j, if χ.colour j = c then (U j).im < 0 else 0 < (U j).im} ∩ Rg χ c s m δ ⊆ Rg χ c s m δ ∩ Hf χ c s fun _ => -(Real.pi / 2) := fun U hU => ⟨hU.2, Hf_iff.2 fun j hj => by
      have h9 := hU.1 j
      rw [ite_eq_left hj] at h9
      rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, neg_one_mul]; exact div_pos (neg_pos.2 h9) (hs j)⟩
    obtain ⟨U₁, h2, h3, ε, h4, h5⟩ := side (-1) (by norm_num) _ h1.eventually_nhds
    have h6 : U₁ ∈ {U : B → ℂ | ∀ j, if χ.colour j = c then (U j).im < 0 else 0 < (U j).im} := fun j => by
      rw [h5 j]; split_ifs
      · linarith
      · exact hs j
    refine FlatOn.uniq hM hopen hconv.isPreconnected (hflat.mono Set.inter_subset_left)
      ((flatX hM hs (fun j => by rw [abs_neg, abs_of_pos (by linarith)]; linarith) hX hg).mono hsub) ⟨h6, h3⟩ ?_
    filter_upwards [h2, hopen.mem_nhds ⟨h6, h3⟩] with U h7 h8
    exact h7 fun j hj => by have := h8.1 j; rwa [ite_eq_left hj] at this

/-- the coordinates of the neighbour: `-U_k` at the colour `c`, `U_i + ∑_(k ∈ S) 2 cos(π / m_ki) U_k` at the other colour -/
noncomputable def nb (χ : Bicolouring cs) (c : Bool) (S : Finset B) (U : B → ℂ) : B → ℂ := fun j =>
  if χ.colour j = c then -U j else U j + ∑ k ∈ S, ((2 * Real.cos (Real.pi / M k j) : ℝ) : ℂ) * U k

/-- **THE JOINT in the coordinates `U`**, for one sign pattern of the real parts at the colour `c` -/
theorem joint_U (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j)
    {Γ : Bool → (B → ℂ) → Orb cs} (hB : ∀ c, Base cs (ch χ c) p s (Γ c)) (hJ : Joint cs χ p d) (hN : ∀ j k, j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / M j k) * s j)
    (c : Bool) {S : Finset B} (hS : ∀ k ∈ S, χ.colour k = c) :
    ∃ η > 0, ∃ f : (B → ℂ) → Orb cs,
      FlatOn cs χ f (Metric.ball (fun j => if χ.colour j = c then 0 else Complex.I * s j) η ∩ {U | ∀ j, χ.colour j = c → if j ∈ S then (U j).re < 0 else 0 < (U j).re}) ∧
      ∀ U ∈ Metric.ball (fun j => if χ.colour j = c then 0 else Complex.I * s j) η ∩ {U : B → ℂ | ∀ j, χ.colour j = c → if j ∈ S then (U j).re < 0 else 0 < (U j).re},
        ((∀ j, χ.colour j = c → 0 < (U j).im) → f U = Γ c U) ∧ ((∀ j, χ.colour j = c → (U j).im < 0) → f U = tn cs χ (-(Real.pi / 2)) (Γ (!c) (nb χ c S U))) := by
  have pi0 := Real.pi_pos
  have hI := Complex.I_ne_zero
  have hsc : ∀ j, (s j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hs j).ne'
  obtain ⟨m, δ₀, X, hδ₀, hX₀, hg₀, hr₀, hd₀⟩ := hJ c (fun _ => 1) (fun _ => one_pos) (2 * Real.pi) (by positivity)
  set δ := min δ₀ 1 with hδd
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hsub : JDom χ c (fun _ => 1) m (2 * Real.pi) δ ⊆ JDom χ c (fun _ => 1) m (2 * Real.pi) δ₀ := JDom_mono (min_le_left _ _)
  have hX := hX₀.mono hsub
  have hg := fun t ht => hg₀ t (hsub ht)
  obtain ⟨g1, g2⟩ := full_loc hM hω hp hs hB hδ hX hg fun t ht => hr₀ t (hsub ht)
  set Us : B → ℂ := fun j => if χ.colour j = c then 0 else Complex.I * s j with hUs
  let Q : Set (B → ℂ) := {U | ∀ j, χ.colour j ≠ c → ‖U j / (Complex.I * s j) - 1‖ + ∑ k ∈ S, |d k j| * (‖U k‖ / s k) < δ}
  have hQ : ∀ᶠ U in 𝓝 Us, U ∈ Rg χ c s m δ ∧ U ∈ Q := by
    have hUsR : Us ∈ Rg χ c s m δ := fun j => by
      by_cases hj : χ.colour j = c
      · rw [ite_eq_left hj, show Us j = 0 from ite_eq_left hj, norm_zero]; exact mul_pos (hs j) (Real.exp_pos _)
      · rw [ite_eq_right hj, show Us j = Complex.I * s j from ite_eq_right hj, div_self (mul_ne_zero hI (hsc j)), sub_self, norm_zero]; exact hδ
    refine (show ∀ᶠ U in 𝓝 Us, U ∈ Rg χ c s m δ from Rg_open.mem_nhds hUsR).and (eventually_all.2 fun j => ?_)
    · by_cases hj : χ.colour j = c
      · exact Eventually.of_forall fun U h => absurd hj h
      · have hc : Continuous fun U : B → ℂ => ‖U j / (Complex.I * s j) - 1‖ + ∑ k ∈ S, |d k j| * (‖U k‖ / s k) := by
          refine (((continuous_apply j).div_const _).sub continuous_const).norm.add (continuous_finsetSum _ fun k _ => ?_)
          exact continuous_const.mul ((continuous_apply k).norm.div_const _)
        have h0 : ‖Us j / (Complex.I * s j) - 1‖ + ∑ k ∈ S, |d k j| * (‖Us k‖ / s k) < δ := by
          rw [show Us j = Complex.I * s j from ite_eq_right hj, div_self (mul_ne_zero hI (hsc j)), sub_self, norm_zero, zero_add, Finset.sum_eq_zero]
          · exact hδ
          · intro k hk; rw [show Us k = 0 from ite_eq_left (hS k hk), norm_zero, zero_div, mul_zero]
        filter_upwards [(hc.tendsto Us).eventually (gt_mem_nhds h0)] with U h _ using h
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  set a₁ : B → ℝ := fun j => if j ∈ S then Real.pi else 0 with ha₁
  have ha : ∀ j, |a₁ j| ≤ Real.pi := fun j => by
    rw [ha₁]; dsimp only; split_ifs
    · rw [abs_of_pos pi0]
    · rw [abs_zero]; exact pi0.le
  have hH : ∀ {U : B → ℂ}, (∀ j, χ.colour j = c → if j ∈ S then (U j).re < 0 else 0 < (U j).re) → U ∈ Hf χ c s a₁ := fun {U} hU => Hf_iff.2 fun j hj => by
    have h1 := hU j hj
    by_cases hk : j ∈ S
    · rw [ite_eq_left hk] at h1
      rw [show a₁ j = Real.pi from ite_eq_left hk, Real.cos_pi, Real.sin_pi, zero_mul, add_zero, neg_one_mul]; exact div_pos (neg_pos.2 h1) (hs j)
    · rw [ite_eq_right hk] at h1
      rw [show a₁ j = 0 from ite_eq_right hk, Real.cos_zero, Real.sin_zero, zero_mul, add_zero, one_mul]; exact div_pos h1 (hs j)
  refine ⟨η, hη, fun U => oc cs (X (tt χ c s a₁ U)), (flatX hM hs ha hX hg).mono fun U hU => ⟨(hball U hU.1).1, hH hU.2⟩, fun U hU => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hball U hU.1
    have h3 : U ∈ HP B := fun j => by
      by_cases hj : χ.colour j = c
      · exact h j hj
      · have h4 := h1 j
        rw [ite_eq_right hj] at h4
        exact im_near (hs j) (h4.trans_le (min_le_right _ _))
    rw [g1 U ⟨h3, h1⟩]
    refine congrArg (fun t => oc cs (X t)) (tt_congr (hH hU.2) (Hf_iff.2 fun j hj => ?_) fun j => ?_)
    · rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, one_mul]; exact div_pos (h3 j) (hs j)
    · rw [ha₁]; dsimp only; split_ifs
      · rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, abs_of_pos (by linarith)]; linarith
      · rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith
  · obtain ⟨h1, h2⟩ := hball U hU.1
    have h3 := shift_eq (X := X) (d := d) hs hS (fun t ht k hk h' => hd₀ t (hsub ht) k hk (hsub h')) h1 (hH hU.2) h2
    have h4 : ES χ c s d S U ∈ Rg χ c s m δ := fun j => by
      by_cases hj : χ.colour j = c
      · have := h1 j; rw [ite_eq_left hj] at this ⊢; rwa [ES_eq _ hj]
      · rw [ite_eq_right hj, ES_ne _ hj, add_div, add_sub_right_comm]
        refine lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt (add_le_add_right ?_ _) (h2 j hj))
        rw [Finset.sum_div]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => le_of_eq ?_)
        rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hs j).le, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hs j), abs_of_pos (hs k)]
        have := (hs j).ne'; have := (hs k).ne'
        field_simp
    have h5 : ∀ j, if χ.colour j = c then (ES χ c s d S U j).im < 0 else 0 < (ES χ c s d S U j).im := fun j => by
      by_cases hj : χ.colour j = c
      · rw [ite_eq_left hj, ES_eq _ hj]; exact h j hj
      · rw [ite_eq_right hj]
        have h6 := h4 j
        rw [ite_eq_right hj] at h6
        exact im_near (hs j) (h6.trans_le (min_le_right _ _))
    show oc cs (X (tt χ c s a₁ U)) = _
    rw [h3]
    have h7 : (fun j => if χ.colour j = c then -ES χ c s d S U j else ES χ c s d S U j) = nb χ c S U := funext fun j => by
      unfold nb
      by_cases hj : χ.colour j = c
      · rw [ite_eq_left hj, ite_eq_left hj, ES_eq _ hj]
      · rw [ite_eq_right hj, ite_eq_right hj, ES_ne _ hj]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≠ j := fun e => hj (e ▸ hS k hk)
        rw [hN k j hkj, mul_div_assoc, div_self (hs k).ne', mul_one]
    rw [← h7, g2 _ ⟨h5, h4⟩]
    refine congrArg (fun t => oc cs (X t)) (tt_congr (Hf_iff.2 fun j hj => ?_) (Hf_iff.2 fun j hj => ?_) fun j => ?_)
    · rw [ES_eq _ hj]
      have h8 := hU.2 j hj
      by_cases hk : j ∈ S
      · rw [ite_eq_left hk] at h8
        rw [ite_eq_left hk, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi, neg_zero, zero_mul, add_zero, neg_one_mul]; exact div_pos (neg_pos.2 h8) (hs j)
      · rw [ite_eq_right hk] at h8
        rw [ite_eq_right hk, Real.cos_zero, Real.sin_zero, zero_mul, add_zero, one_mul]; exact div_pos h8 (hs j)
    · rw [ES_eq _ hj, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, neg_one_mul]; exact div_pos (neg_pos.2 (h j hj)) (hs j)
    · split_ifs
      · rw [show -Real.pi - -(Real.pi / 2) = -(Real.pi / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
      · rw [zero_sub, neg_neg, abs_of_pos (by linarith)]; linarith

end JointU

end CLBELT

end

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists mem_ap)

open HXT41 (levIdx)

section Link

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Γ Γ' : (B → ℂ) → Orb cs} {N N' : Set (B → ℂ)} {w : B → ℂ} {e : Reg cs} {g : (B → ℂ) → B → ℂ}

/-- the real form `i R` -/
def iRf (R : Reg cs → Set ((B → ℂ) → ℂ)) (e : Reg cs) : Set ((B → ℂ) → ℂ) := {f | (fun z => -Complex.I * f z) ∈ R e}

theorem frame_smulL {ζ : ℂ} (hζ : ζ ≠ 0) (h : IsFrame cs χ g e) : IsFrame cs χ (fun z => ζ • g z) e := by
  have := frame_scale (e := e) (e₁ := e) (s := 0) (by rw [Complex.exp_zero, one_smul]) h (LinearEquiv.smulOfNeZero ℂ (B → ℂ) ζ hζ)
  simp only [Complex.exp_zero, one_smul] at this
  exact this

theorem iR_form (hR : IsRealForm cs χ R) : IsRealForm cs χ (iRf R) := by
  refine ⟨fun e => ?_, fun w e f f' hf h => ?_⟩
  · obtain ⟨q, h1, h2⟩ := hR.1 e
    refine ⟨fun z => Complex.I • q z, frame_smulL Complex.I_ne_zero h1, h2.mono fun e' h3 f => (h3 _).trans (exists_congr fun c => eventually_congr (Eventually.of_forall fun z => ?_))⟩
    have h4 : ∑ i, (c i : ℂ) * (Complex.I • q z) i = Complex.I * ∑ i, (c i : ℂ) * q z i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [h4]
    constructor
    · intro h5; rw [← h5]; linear_combination (f z) * Complex.I_mul_I
    · intro h5; rw [h5]; linear_combination (-∑ i, (c i : ℂ) * q z i) * Complex.I_mul_I
  · exact hR.2 w e (fun z => -Complex.I * f z) _ hf (h.mono fun v hv => by rw [hv])

theorem tframe_smul {ζ : ℂ} (hζ : ζ ≠ 0) (h : TFrame cs χ (fun w => Γ (ζ • w)) w e g) : TFrame cs χ Γ (ζ • w) e fun z => ζ • g z := by
  refine ⟨h.1, frame_smulL hζ h.2.1, ?_⟩
  have h0 : Continuous fun q : (B → ℂ) × Reg cs => ζ⁻¹ • q.1 := continuous_fst.const_smul ζ⁻¹
  have h1 : Continuous fun q : (B → ℂ) × Reg cs => (ζ⁻¹ • q.1, q.2) := h0.prodMk continuous_snd
  have h2 := h1.tendsto (ζ • w, e)
  simp only [inv_smul_smul₀ hζ] at h2
  filter_upwards [h2.eventually h.2.2] with q h3 h4
  have h5 := h3 (by show Γ (ζ • ζ⁻¹ • q.1) = _; rw [smul_inv_smul₀ hζ]; exact h4)
  show ζ • g (vc cs q.2.1) = q.1
  rw [h5, smul_inv_smul₀ hζ]

theorem FR.smulL {R' : Reg cs → Set ((B → ℂ) → ℂ)} {ζ : ℂ} (hζ : ζ ≠ 0) (hRR : ∀ e f, (fun z => ζ * f z) ∈ R e → f ∈ R' e) (h : FR cs χ R Γ N) : FR cs χ R' (fun w => Γ (ζ • w)) {w | ζ • w ∈ N} := by
  refine ⟨lin_flat h.1 (LinearEquiv.smulOfNeZero ℂ (B → ℂ) ζ hζ), fun w hw e g hg i => hRR e _ ?_⟩
  exact h.2 _ hw e _ (tframe_smul hζ hg) i

/-- `u + iv ↦ e^(-t) u + iv` -/
noncomputable def Srl (t : ℝ) (w : B → ℂ) : B → ℂ := -Complex.I • Sc t (Complex.I • w)

theorem Srl_re (t : ℝ) (w : B → ℂ) (i : B) : (Srl t w i).re = Real.exp (-t) * (w i).re := by
  unfold Srl; rw [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Sc_re, Sc_im]; simp

theorem Srl_im (t : ℝ) (w : B → ℂ) (i : B) : (Srl t w i).im = (w i).im := by
  unfold Srl; rw [Pi.smul_apply, smul_eq_mul, Complex.mul_im, Sc_re, Sc_im]; simp

theorem spreadR (hF : Flow1 cs χ) (hR : IsRealForm cs χ R) (hN : IsOpen N) (h : FR cs χ R Γ N) (hc : ∀ w, IsPreconnected {t : ℝ | Srl t w ∈ N}) :
    ∃ Γ' : (B → ℂ) → Orb cs, FR cs χ R Γ' {w | ∃ t, Srl t w ∈ N} ∧ Set.EqOn Γ' Γ N := by
  have hI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have e1 : ∀ w : B → ℂ, Complex.I • -Complex.I • w = w := fun w => by rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have e2 : ∀ w : B → ℂ, -Complex.I • Complex.I • w = w := fun w => by rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have h1 : FR cs χ (iRf R) (fun w => Γ (-Complex.I • w)) {w | -Complex.I • w ∈ N} := h.smulL hI fun e f hf => hf
  have hc0 : Continuous fun w : B → ℂ => -Complex.I • w := continuous_id.const_smul (-Complex.I)
  have hNo : IsOpen {w : B → ℂ | -Complex.I • w ∈ N} := hN.preimage hc0
  obtain ⟨Δ, h2, h3⟩ := spread hF (iR_form hR) hNo h1 fun w => by
    have := hc (-Complex.I • w)
    unfold Srl at this
    simp only [e1] at this
    exact this
  refine ⟨fun w => Δ (Complex.I • w), (FR.smulL Complex.I_ne_zero (fun e f hf => ?_) h2).mono fun w hw => hw, fun w hw => ?_⟩
  · have hf' : (fun z => -Complex.I * (Complex.I * f z)) ∈ R e := hf
    refine (congrArg (· ∈ R e) (funext fun z => ?_)).mp hf'
    linear_combination (-f z) * Complex.I_mul_I
  · show Δ (Complex.I • w) = Γ w
    rw [h3 (show -Complex.I • Complex.I • w ∈ N by rwa [e2])]
    exact congrArg Γ (e2 w)

/-- real frames pass from one flat map to another one that is equal to it near one point -/
theorem FR.pass (hR : IsRealForm cs χ R) (h : FR cs χ R Γ N) (hN' : IsOpen N') (hc : IsPreconnected N') (h' : FlatOn cs χ Γ' N') (hw : w ∈ N) (hw' : w ∈ N') (hE : Γ =ᶠ[𝓝 w] Γ') : FR cs χ R Γ' N' := by
  obtain ⟨e, he⟩ := oc_surj cs (Γ w)
  obtain ⟨g, hg⟩ := h.1.2 w hw e he.symm
  exact FR.of_one hR hN' hc h' ⟨w, hw', e, g, TFrame.congr' hg hE, h.2 w hw e g hg⟩

/-- the points with the imaginary parts in `(0, ϱ)` and the real part in `C` -/
def Zs (ϱ : ℝ) (C : Set (B → ℝ)) : Set (B → ℂ) := {w | (∀ i, 0 < (w i).im ∧ (w i).im < ϱ) ∧ rp w ∈ C}

/-- the cone on `C` -/
def cn (C : Set (B → ℝ)) : Set (B → ℝ) := {u | ∃ t : ℝ, 0 < t ∧ t • u ∈ C}

theorem rp_cont : Continuous (rp : (B → ℂ) → B → ℝ) := continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)

theorem Zs_open {ϱ : ℝ} {C : Set (B → ℝ)} (hC : IsOpen C) : IsOpen (Zs ϱ C) := by
  have : Zs ϱ C = (⋂ i, {w : B → ℂ | 0 < (w i).im ∧ (w i).im < ϱ}) ∩ rp ⁻¹' C := by ext w; simp [Zs]
  rw [this]
  refine (isOpen_iInter_of_finite fun i => ?_).inter (hC.preimage rp_cont)
  have h1 : Continuous fun w : B → ℂ => (w i).im := Complex.continuous_im.comp (continuous_apply i)
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)

theorem rp_comb (a b : ℝ) (w w' : B → ℂ) : rp (a • w + b • w') = a • rp w + b • rp w' := funext fun i => by simp [rp]

theorem Zs_convex {ϱ : ℝ} {C : Set (B → ℝ)} (hC : Convex ℝ C) : Convex ℝ (Zs ϱ C) := fun w hw w' hw' a b ha hb hab => by
  refine ⟨fun i => ?_, ?_⟩
  · have h := convex_Ioo (0 : ℝ) ϱ (hw.1 i) (hw'.1 i) ha hb hab
    have e1 : ((a • w + b • w') i).im = a • (w i).im + b • (w' i).im := by simp
    rw [e1]; exact h
  · rw [rp_comb]; exact hC hw.2 hw'.2 ha hb hab

theorem cn_open {C : Set (B → ℝ)} (hC : IsOpen C) : IsOpen (cn C) := by
  have : cn C = ⋃ t ∈ Set.Ioi (0 : ℝ), (fun u : B → ℝ => t • u) ⁻¹' C := by ext u; simp [cn]
  rw [this]
  exact isOpen_biUnion fun t _ => hC.preimage (continuous_const_smul t)

theorem cn_convex {C : Set (B → ℝ)} (hC : Convex ℝ C) : Convex ℝ (cn C) := by
  rintro u ⟨t, ht, hu⟩ u' ⟨t', ht', hu'⟩ a b ha hb hab
  have h1 : 0 < a / t + b / t' := by
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; rw [zero_div, zero_add]; positivity
    · have := div_pos ha ht
      have := div_nonneg hb ht'.le
      linarith
  refine ⟨(a / t + b / t')⁻¹, inv_pos.2 h1, ?_⟩
  have h2 := hC hu hu' (a := (a / t + b / t')⁻¹ * (a / t)) (b := (a / t + b / t')⁻¹ * (b / t')) (by positivity) (by positivity) (by rw [← mul_add, inv_mul_cancel₀ h1.ne'])
  convert h2 using 1
  rw [smul_smul, smul_smul, smul_add, smul_smul, smul_smul, mul_assoc, mul_assoc, div_mul_cancel₀ _ ht.ne', div_mul_cancel₀ _ ht'.ne']

theorem cn_sub {C : Set (B → ℝ)} : C ⊆ cn C := fun u hu => ⟨1, one_pos, by rwa [one_smul]⟩

theorem Pc_open (L : Matrix B B ℝ) : IsOpen (Pc L) := by
  have : Pc L = ⋂ i, {u | 0 < L.mulVec u i} := by ext u; simp [Pc]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id))

theorem Pc_convex (L : Matrix B B ℝ) : Convex ℝ (Pc L) := fun u hu u' hu' a b ha hb hab i => by
  have h := convex_Ioi (0 : ℝ) (hu i) (hu' i) ha hb hab
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; exact h

theorem line_conn {ϱ : ℝ} {C : Set (B → ℝ)} (hC : Convex ℝ C) (w : B → ℂ) : IsPreconnected {t : ℝ | Srl t w ∈ Zs ϱ C} := by
  have e1 : ∀ t, rp (Srl t w) = Real.exp (-t) • rp w := fun t => funext fun i => Srl_re t w i
  by_cases h : ∀ i, 0 < (w i).im ∧ (w i).im < ϱ
  · have h1 : {t : ℝ | Srl t w ∈ Zs ϱ C} = (fun t : ℝ => Real.exp (-t)) ⁻¹' ((fun a : ℝ => a • rp w) ⁻¹' C) := by
      ext t
      show ((∀ i, 0 < (Srl t w i).im ∧ (Srl t w i).im < ϱ) ∧ rp (Srl t w) ∈ C) ↔ Real.exp (-t) • rp w ∈ C
      simp only [Srl_im, e1]; exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
    rw [h1]
    have h2 : Convex ℝ ((fun a : ℝ => a • rp w) ⁻¹' C) := hC.linear_preimage (LinearMap.toSpanSingleton ℝ (B → ℝ) (rp w))
    exact (h2.ordConnected.preimage_anti fun a b hab => Real.exp_le_exp.2 (neg_le_neg hab)).isPreconnected
  · have h1 : {t : ℝ | Srl t w ∈ Zs ϱ C} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h'
      exact h fun i => by have := h'.1 i; rwa [Srl_im] at this
    rw [h1]; exact isPreconnected_empty

/-- the map `w ↦ T_θ Γ(i L w)` -/
noncomputable def Fm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Γ : (B → ℂ) → Orb cs) (θ : ℝ) (L : Matrix B B ℝ) (w : B → ℂ) : Orb cs := tn cs χ θ (Γ (Complex.I • rm L w))

theorem Irm_im (L : Matrix B B ℝ) (w : B → ℂ) (i : B) : ((Complex.I • rm L w) i).im = L.mulVec (rp w) i := by
  rw [Pi.smul_apply, smul_eq_mul, Complex.I_mul_im, rm_re]; rfl

theorem Irm_re (L : Matrix B B ℝ) (w : B → ℂ) (i : B) : ((Complex.I • rm L w) i).re = -L.mulVec (fun j => (w j).im) i := by
  rw [Pi.smul_apply, smul_eq_mul, Complex.I_mul_re, rm_im]

theorem Fm_flat (h : FlatOn cs χ Γ (HP B)) (θ : ℝ) {L A : Matrix B B ℝ} (h1 : L * A = 1) (h2 : A * L = 1) : FlatOn cs χ (Fm cs χ Γ θ L) {w | rp w ∈ Pc L} := by
  refine (h.lin θ (zE Complex.I Complex.I_ne_zero h1 h2)).mono fun w hw i => ?_
  rw [zE_apply, Irm_im]; exact hw i

theorem dom_open (L : Matrix B B ℝ) : IsOpen {w : B → ℂ | rp w ∈ Pc L} := (Pc_open L).preimage rp_cont

theorem dom_convex (L : Matrix B B ℝ) : Convex ℝ {w : B → ℂ | rp w ∈ Pc L} := fun w hw w' hw' a b ha hb hab => by
  show rp (a • w + b • w') ∈ Pc L
  rw [rp_comb]; exact Pc_convex L hw hw' ha hb hab

theorem LinkP.mono {ϱ ϱ' : ℝ} (hϱ : ϱ' ≤ ϱ) {L L' : Matrix B B ℝ} {F F' : (B → ℂ) → Orb cs} (h : LinkP cs χ ϱ L L' F F') : LinkP cs χ ϱ' L L' F F' := by
  obtain ⟨C, f, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨C, f, h1, h2, h3, h4, h5.mono fun w hw => ⟨fun i => ⟨(hw.1 i).1, (hw.1 i).2.trans_le hϱ⟩, hw.2⟩, fun w hw => h6 w fun i => ⟨(hw i).1, (hw i).2.trans_le hϱ⟩⟩

end Link

end CLBELT

end

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists mem_ap)

open HXT41 (levIdx)

section LinkEx

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem cx_rp (u v : B → ℝ) : rp (cx u v) = u := funext fun i => cx_re u v i

/-- **THE LINK of two neighbours of the belt**, from JOINT, NUM and BASE for both colourings; the real frames pass to the neighbour -/
theorem link_ex (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p) {s : B → ℝ} (hs : ∀ j, 0 < s j)
    {Γ : Bool → (B → ℂ) → Orb cs} (hB : ∀ c, Base cs (ch χ c) p s (Γ c)) {d : B → B → ℝ} (hJ : Joint cs χ p d) (hN : ∀ j k, j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / M j k) * s j)
    (hF : Flow1 cs χ) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealForm cs χ R) (c : Bool) {L L' A A' : Matrix B B ℝ} (h1 : L * A = 1) (h2 : A * L = 1) (h1' : L' * A' = 1) (h2' : A' * L' = 1)
    (hsg : ∀ k, χ.colour k = c → (∀ v : B → ℝ, (∀ i, 0 < v i) → L.mulVec v k < 0) ∨ ∀ v : B → ℝ, (∀ i, 0 < v i) → 0 < L.mulVec v k)
    (hLL : ∀ v : B → ℝ, (∀ i, 0 ≤ v i) → -L'.mulVec v = chg χ c (-L.mulVec v)) (θ : ℝ) (hr : FR cs χ R (Fm cs χ (Γ c) θ L) {w | rp w ∈ Pc L}) :
    ∃ ϱ > 0, LinkP cs χ ϱ L L' (Fm cs χ (Γ c) θ L) (Fm cs χ (Γ (!c)) (θ - Real.pi / 2) L') ∧ FR cs χ R (Fm cs χ (Γ (!c)) (θ - Real.pi / 2) L') {w | rp w ∈ Pc L'} := by
  have hΓ : ∀ c', FlatOn cs χ (Γ c') (HP B) := fun c' => by have := (hB c').1; rwa [ch_flat] at this
  let S : Finset B := Finset.univ.filter fun k => χ.colour k = c ∧ 0 < L.mulVec (fun _ => 1) k
  have hS : ∀ k ∈ S, χ.colour k = c := fun k hk => (Finset.mem_filter.1 hk).2.1
  have sg1 : ∀ k ∈ S, ∀ v : B → ℝ, (∀ i, 0 < v i) → 0 < L.mulVec v k := fun k hk v hv => by
    rcases hsg k (hS k hk) with h | h
    · exact absurd (h (fun _ => 1) fun _ => one_pos) (not_lt.2 (Finset.mem_filter.1 hk).2.2.le)
    · exact h v hv
  have sg2 : ∀ k, χ.colour k = c → k ∉ S → ∀ v : B → ℝ, (∀ i, 0 < v i) → L.mulVec v k < 0 := fun k hk hkS v hv => by
    rcases hsg k hk with h | h
    · exact h v hv
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk, h (fun _ => 1) fun _ => one_pos⟩) hkS
  let E : Matrix B B ℝ := Matrix.of fun j k => if χ.colour j = c then (if k = j then -1 else 0) else (if k = j then 1 else 0) + if k ∈ S then 2 * Real.cos (Real.pi / M k j) else 0
  have hE : ∀ (x : B → ℝ) j, E.mulVec x j = if χ.colour j = c then -x j else x j + ∑ k ∈ S, 2 * Real.cos (Real.pi / M k j) * x k := fun x j => by
    show ∑ k, (if χ.colour j = c then (if k = j then (-1 : ℝ) else 0) else (if k = j then 1 else 0) + if k ∈ S then 2 * Real.cos (Real.pi / M k j) else 0) * x k = _
    by_cases hj : χ.colour j = c
    · simp only [hj, ite_true, ite_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hj, ite_false, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_mem, Finset.univ_inter]
  have hEL : L' = E * L := by
    refine mat_ext (r := fun _ => 1) ?_
    have : ∀ᶠ v : B → ℝ in 𝓝 fun _ => 1, ∀ i, 0 < v i := eventually_all.2 fun i => ((continuous_apply i).tendsto (fun _ : B => (1 : ℝ))).eventually (lt_mem_nhds one_pos)
    filter_upwards [this] with v hv
    rw [← Matrix.mulVec_mulVec]
    funext j
    rw [hE]
    have h3 := congrFun (hLL v fun i => (hv i).le) j
    rw [Pi.neg_apply] at h3
    by_cases hj : χ.colour j = c
    · rw [ite_eq_left hj]
      rw [chg_eq _ hj, Pi.neg_apply] at h3; linarith
    · rw [ite_eq_right hj]
      rw [chg_ne _ hj, Pi.neg_apply] at h3
      have h4 : ∑ k ∈ S, 2 * Real.cos (Real.pi / M k j) * L.mulVec v k = -∑ l, if χ.colour l = c then 2 * Real.cos (Real.pi / M j l) * min 0 ((-L.mulVec v) l) else 0 := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have h5 := sg1 k hk v hv
          rw [ite_eq_left (hS k hk), Pi.neg_apply, min_eq_right (by linarith), M.symmetric j k]; ring
        · intro l _ hl
          by_cases hlc : χ.colour l = c
          · have h5 := sg2 l hlc hl v hv
            rw [ite_eq_left hlc, Pi.neg_apply, min_eq_left (by linarith), mul_zero, neg_zero]
          · rw [ite_eq_right hlc, neg_zero]
      rw [h4]; linarith
  have hE' : ∀ (x : B → ℝ) j, L'.mulVec x j = if χ.colour j = c then -L.mulVec x j else L.mulVec x j + ∑ k ∈ S, 2 * Real.cos (Real.pi / M k j) * L.mulVec x k := fun x j => by
    rw [hEL, ← Matrix.mulVec_mulVec, hE]
  have hnb : ∀ w : B → ℂ, nb χ c S (Complex.I • rm L w) = Complex.I • rm L' w := fun w => funext fun j => by
    unfold nb
    by_cases hj : χ.colour j = c
    · rw [ite_eq_left hj]
      apply Complex.ext
      · rw [Complex.neg_re, Irm_re, Irm_re, hE', ite_eq_left hj]
      · rw [Complex.neg_im, Irm_im, Irm_im, hE', ite_eq_left hj]
    · rw [ite_eq_right hj]
      apply Complex.ext
      · rw [Complex.add_re, Complex.re_sum, Irm_re, Irm_re, hE', ite_eq_right hj, neg_add, ← Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul, Irm_re]; ring
      · rw [Complex.add_im, Complex.im_sum, Irm_im, Irm_im, hE', ite_eq_right hj]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [Complex.im_ofReal_mul, Irm_im]
  obtain ⟨η, hη, f₀, k1, k2⟩ := joint_U hM hω hp hs hB hJ hN c hS
  let xs : ℝ → B → ℝ := fun ε j => if χ.colour j = c then ε else s j
  have hxs : Continuous fun ε => A.mulVec (xs ε) := Continuous.matrix_mulVec continuous_const (continuous_pi fun j => by
    by_cases hj : χ.colour j = c
    · simp only [xs, hj, ite_true]; exact continuous_id
    · simp only [xs, hj, ite_false]; exact continuous_const)
  have hLA : ∀ x : B → ℝ, L.mulVec (A.mulVec x) = x := fun x => by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  set us := A.mulVec (xs 0) with hus
  have hws : Complex.I • rm L (cx us 0) = fun j => if χ.colour j = c then 0 else Complex.I * s j := funext fun j => by
    have e1 : (fun i => (cx us 0 i).im) = (0 : B → ℝ) := funext fun i => cx_im us 0 i
    apply Complex.ext
    · rw [Irm_re, e1, Matrix.mulVec_zero, Pi.zero_apply, neg_zero]; split_ifs <;> simp
    · rw [Irm_im, cx_rp, hus, hLA]; simp only [xs]; split_ifs <;> simp
  have hcU : Continuous fun w : B → ℂ => Complex.I • rm L w := (rm_cont L).const_smul Complex.I
  have hnear : ∀ᶠ w in 𝓝 (cx us 0), Complex.I • rm L w ∈ Metric.ball (fun j => if χ.colour j = c then 0 else Complex.I * (s j : ℂ)) η := by
    have := hcU.tendsto (cx us 0)
    rw [hws] at this
    exact this.eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set r := r₀ / 2 with hrd
  have hr0 : 0 < r := by rw [hrd]; linarith
  set C : Set (B → ℝ) := Metric.ball us r with hC
  have hCo : IsOpen C := Metric.isOpen_ball
  have hCc : Convex ℝ C := convex_ball _ _
  have hZ : ∀ w ∈ Zs r C, Complex.I • rm L w ∈ Metric.ball (fun j => if χ.colour j = c then 0 else Complex.I * (s j : ℂ)) η ∩ {U : B → ℂ | ∀ j, χ.colour j = c → if j ∈ S then (U j).re < 0 else 0 < (U j).re} := fun w hw => by
    refine ⟨hball w ?_, fun j hj => ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hr₀]
      intro i
      have e1 := (dist_pi_lt_iff hr0).1 (Metric.mem_ball.1 hw.2) i
      rw [Real.dist_eq] at e1
      have e2 := hw.1 i
      rw [Complex.dist_eq]
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      rw [Complex.sub_re, Complex.sub_im, cx_re, cx_im, Pi.zero_apply, sub_zero, abs_of_pos e2.1]
      have e3 : |(w i).re - us i| < r := e1
      linarith [e2.2]
    · have hv : ∀ i, 0 < (fun i => (w i).im) i := fun i => (hw.1 i).1
      rw [Irm_re]
      by_cases hk : j ∈ S
      · rw [ite_eq_left hk]; linarith [sg1 j hk _ hv]
      · rw [ite_eq_right hk]; linarith [sg2 j hj hk _ hv]
  let f₁ : (B → ℂ) → Orb cs := fun w => tn cs χ θ (f₀ (Complex.I • rm L w))
  have hf₁ : FlatOn cs χ f₁ (Zs r C) := (k1.lin θ (zE Complex.I Complex.I_ne_zero h1 h2)).mono hZ
  have a1 : ∀ w ∈ Zs r C, rp w ∈ Pc L → f₁ w = Fm cs χ (Γ c) θ L w := fun w hw hw' =>
    congrArg (tn cs χ θ) ((k2 _ (hZ w hw)).1 fun j _ => by rw [Irm_im]; exact hw' j)
  have a2 : ∀ w ∈ Zs r C, rp w ∈ Pc L' → f₁ w = Fm cs χ (Γ (!c)) (θ - Real.pi / 2) L' w := fun w hw hw' => by
    have h3 := (k2 _ (hZ w hw)).2 fun j hj => by
      have := hw' j
      rw [hE', ite_eq_left hj] at this
      rw [Irm_im]; linarith
    show tn cs χ θ (f₀ (Complex.I • rm L w)) = tn cs χ (θ - Real.pi / 2) (Γ (!c) (Complex.I • rm L' w))
    rw [h3, hnb, ← tn_add, sub_eq_add_neg]
  have hyC : ∀ᶠ ε in 𝓝 (0 : ℝ), A.mulVec (xs ε) ∈ C := (hxs.tendsto 0).eventually (hCo.mem_nhds (Metric.mem_ball_self hr0))
  obtain ⟨u₁, b1, b2⟩ : (C ∩ Pc L).Nonempty := by
    obtain ⟨ε, h3, h4⟩ := ((hyC.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioi 0)).exists
    refine ⟨_, h3, fun j => ?_⟩
    rw [hLA]; simp only [xs]; split_ifs
    · exact h4
    · exact hs j
  obtain ⟨u₂, b3, b4⟩ : (C ∩ Pc L').Nonempty := by
    have h5 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ j, χ.colour j ≠ c → 0 < L'.mulVec (A.mulVec (xs ε)) j := eventually_all.2 fun j => by
      by_cases hj : χ.colour j = c
      · exact Eventually.of_forall fun ε h => absurd hj h
      · have h6 : Continuous fun ε => L'.mulVec (A.mulVec (xs ε)) j := (continuous_apply j).comp (Continuous.matrix_mulVec continuous_const hxs)
        have h7 : 0 < L'.mulVec (A.mulVec (xs 0)) j := by
          rw [hE', ite_eq_right hj, hLA, Finset.sum_eq_zero fun k hk => by simp only [xs, hS k hk, ite_true, mul_zero], add_zero]
          simp only [xs, hj, ite_false]; exact hs j
        filter_upwards [(h6.tendsto 0).eventually (lt_mem_nhds h7)] with ε h _ using h
    obtain ⟨ε, ⟨h3, h4⟩, h6⟩ := (((hyC.and h5).filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[<] 0, ε ∈ Set.Iio 0)).exists
    refine ⟨_, h3, fun j => ?_⟩
    by_cases hj : χ.colour j = c
    · rw [hE', ite_eq_left hj, hLA]
      simp only [xs, hj, ite_true]
      have : ε < 0 := h6
      linarith
    · exact h4 j hj
  have pt : ∀ u : B → ℝ, ∀ D : Set (B → ℝ), u ∈ D → cx u (fun _ => r / 2) ∈ Zs r D := fun u D hu => ⟨fun i => by rw [cx_im]; constructor <;> linarith, by rw [cx_rp]; exact hu⟩
  have ev : ∀ {f g : (B → ℂ) → Orb cs} {D : Set (B → ℝ)}, IsOpen D → ∀ {u}, u ∈ D → (∀ w ∈ Zs r D, f w = g w) → f =ᶠ[𝓝 (cx u fun _ => r / 2)] g := fun {f g D} hD {u} hu h => by
    filter_upwards [(Zs_open hD).mem_nhds (pt u D hu)] with w hw using h w hw
  have oL := hCo.inter (Pc_open L)
  have oL' := hCo.inter (Pc_open L')
  have hf₁R : FR cs χ R f₁ (Zs r C) := hr.pass hR (Zs_open hCo) (Zs_convex hCc).isPreconnected hf₁ (w := cx u₁ fun _ => r / 2) (show rp _ ∈ Pc L by rw [cx_rp]; exact b2) (pt _ _ b1)
    (ev oL ⟨b1, b2⟩ fun w hw => (a1 w ⟨hw.1, hw.2.1⟩ hw.2.2).symm)
  obtain ⟨f, hf, hff⟩ := spreadR hF hR (Zs_open hCo) hf₁R (line_conn hCc)
  have hf' : FR cs χ R f (Zs r (cn C)) := hf.mono fun w hw => by
    obtain ⟨h3, t, ht, h4⟩ := hw
    refine ⟨-Real.log t, fun i => by rw [Srl_im]; exact h3 i, ?_⟩
    have : rp (Srl (-Real.log t) w) = t • rp w := funext fun i => by
      show (Srl _ w i).re = _
      rw [Srl_re, neg_neg, Real.exp_log ht]; rfl
    rw [this]; exact h4
  have agree : ∀ (F : (B → ℂ) → Orb cs) (K : Matrix B B ℝ), FlatOn cs χ F {w | rp w ∈ Pc K} → (∀ w ∈ Zs r C, rp w ∈ Pc K → f₁ w = F w) → ∀ u, u ∈ C ∩ Pc K → ∀ w ∈ Zs r (cn C ∩ Pc K), f w = F w := fun F K hFl h u hu =>
    FlatOn.uniq hM (Zs_open ((cn_open hCo).inter (Pc_open K))) (Zs_convex ((cn_convex hCc).inter (Pc_convex K))).isPreconnected (hf'.1.mono fun w hw => ⟨hw.1, hw.2.1⟩) (hFl.mono fun w hw => hw.2.2)
      (pt u _ ⟨cn_sub hu.1, hu.2⟩) (ev (hCo.inter (Pc_open K)) hu fun w hw => (hff ⟨hw.1, hw.2.1⟩).trans (h w ⟨hw.1, hw.2.1⟩ hw.2.2))
  have hF1 := Fm_flat (hΓ c) θ h1 h2
  have hF2 := Fm_flat (hΓ (!c)) (θ - Real.pi / 2) h1' h2'
  refine ⟨r, hr0, ⟨C, f, hCo, hCc, ⟨u₁, b1, b2⟩, ⟨u₂, b3, b4⟩, hf'.1, fun w h3 h4 => ⟨fun h5 => ?_, fun h5 => ?_⟩⟩, ?_⟩
  · exact agree _ L hF1 a1 u₁ ⟨b1, b2⟩ w ⟨h3, h4, h5⟩
  · exact agree _ L' hF2 a2 u₂ ⟨b3, b4⟩ w ⟨h3, h4, h5⟩
  · exact hf₁R.pass hR (dom_open L') (dom_convex L').isPreconnected hF2 (w := cx u₂ fun _ => r / 2) (pt _ _ b3) (show rp _ ∈ Pc L' by rw [cx_rp]; exact b4) (ev oL' ⟨b3, b4⟩ fun w hw => a2 w ⟨hw.1, hw.2.1⟩ hw.2.2)

end LinkEx

end CLBELT

end

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists mem_ap)

open HXT41 (levIdx)

section Assembly

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {N : Set (B → ℂ)}

/-- BASE does not depend on the scaling -/
theorem base_scale {p : B → (B → ℂ) → ℂ} {Γ₁ : (B → ℂ) → Orb cs} (h : Base cs χ p (fun _ => 1) Γ₁) {s : B → ℝ} (hs : ∀ j, 0 < s j) : ∃ Γ₀, Base cs χ p s Γ₀ := by
  have hsc : ∀ j, ((s j)⁻¹ : ℂ) ≠ 0 := fun j => inv_ne_zero (Complex.ofReal_ne_zero.2 (hs j).ne')
  have hsd : ∀ j, (s j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hs j).ne'
  let D := dgE (fun j => ((s j)⁻¹ : ℂ)) hsc
  obtain ⟨hF, t, ht, x, hx, e, he, h1, h2, h3⟩ := h
  have hQ : ∀ z, D (QQ χ s p z) = QQ χ (fun _ => 1) p z := fun z => funext fun j => by
    show ((s j)⁻¹ : ℂ) * (kc χ j * ((s j : ℂ) * p j z)) = kc χ j * (((1 : ℝ) : ℂ) * p j z)
    have := hsd j
    push_cast; field_simp
  have hpre : D ⁻¹' HP B = HP B := by
    ext w
    refine forall_congr' fun j => ?_
    show 0 < (((s j)⁻¹ : ℂ) * w j).im ↔ _
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
    exact ⟨fun h => (pos_iff_pos_of_mul_pos h).1 (inv_pos.2 (hs j)), fun h => mul_pos (inv_pos.2 (hs j)) h⟩
  refine ⟨fun w => Γ₁ (D w), ?_, t, ht, x, hx, e, he, ?_, ?_, ?_⟩
  · have := lin_flat hF D; rwa [hpre] at this
  · show Γ₁ (D _) = _; rw [hQ]; exact h1
  · have h4 := frame_scale (e := e) (e₁ := e) (s := 0) (by rw [Complex.exp_zero, one_smul]) h2 (dgE (fun j => (s j : ℂ)) hsd)
    simp only [Complex.exp_zero, one_smul] at h4
    refine (congrArg (fun g => IsFrame cs χ g e) (funext fun z => funext fun j => ?_)).mp h4
    show (s j : ℂ) * (kc χ j * (((1 : ℝ) : ℂ) * p j z)) = kc χ j * ((s j : ℂ) * p j z)
    push_cast; ring
  · have h4 : Continuous fun q : (B → ℂ) × Reg cs => (D q.1, q.2) := ((lin_cont D).comp continuous_fst).prodMk continuous_snd
    have h5 := h4.tendsto (QQ χ s p (vc cs e.1), e)
    simp only [hQ] at h5
    filter_upwards [h5.eventually h3] with q h6 h7
    have h8 := h6 h7
    rw [← hQ] at h8
    exact D.injective h8

/-- the maps of the belt stay real after a real matrix -/
theorem FR.mat (hR : IsRealForm cs χ R) {Γ : (B → ℂ) → Orb cs} (h : FR cs χ R Γ N) {K K' : Matrix B B ℝ} (h1 : K * K' = 1) (h2 : K' * K = 1) : FR cs χ R (fun w => Γ (rm K w)) {w | rm K w ∈ N} := by
  let E := zE (B := B) 1 one_ne_zero h1 h2
  have hE : ∀ w, E w = rm K w := fun w => by show zE 1 one_ne_zero h1 h2 w = _; rw [zE_apply, one_smul]
  have hf := lin_flat h.1 E
  refine ⟨?_, fun w hw e g hg i => ?_⟩
  · have e1 : (fun w => Γ (E w)) = fun w => Γ (rm K w) := funext fun w => by rw [hE]
    have e2 : (E ⁻¹' N : Set (B → ℂ)) = {w | rm K w ∈ N} := by ext w; show E w ∈ N ↔ _; rw [hE]; rfl
    rw [e1, e2] at hf; exact hf
  ·
    have hfr := frame_scale (e := e) (e₁ := e) (s := 0) (by rw [Complex.exp_zero, one_smul]) hg.2.1 E
    simp only [Complex.exp_zero, one_smul, hE] at hfr
    have h3 : TFrame cs χ Γ (rm K w) e fun z => rm K (g z) := by
      refine ⟨hg.1, hfr, ?_⟩
      have h4 : Continuous fun q : (B → ℂ) × Reg cs => (rm K' q.1, q.2) := ((rm_cont K').comp continuous_fst).prodMk continuous_snd
      have h5 := h4.tendsto (rm K w, e)
      simp only [← rm_mul, h2, rm_one] at h5
      filter_upwards [h5.eventually hg.2.2] with q h6 h7
      have h8 := h6 (by show Γ (rm K (rm K' q.1)) = _; rw [← rm_mul, h1, rm_one]; exact h7)
      show rm K (g (vc cs q.2.1)) = q.1
      rw [h8, ← rm_mul, h1, rm_one]
    have h4 := CLMAXI.rf_comb hR (h.2 _ hw e _ h3) K' i
    refine (congrArg (· ∈ R e) (funext fun z => ?_)).mp h4
    show rm K' (rm K (g z)) i = g z i
    rw [← rm_mul, h2, rm_one]

theorem rm_neg (K : Matrix B B ℝ) (w : B → ℂ) : rm (-K) w = -rm K w := by
  funext i
  apply Complex.ext
  · rw [rm_re, Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, Complex.neg_re, rm_re]
  · rw [rm_im, Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, Complex.neg_im, rm_im]

/-- the first map of the belt has real frames -/
theorem start_real (hM : IsIrreducible M) (hR : IsRealForm cs χ R) {Γ : (B → ℂ) → Orb cs} (h : FR cs χ R Γ (HP B)) {L A : Matrix B B ℝ} (h1 : L * A = 1) (h2 : A * L = 1) :
    FR cs χ R (Fm cs χ Γ (Real.pi / 2) L) {w | rp w ∈ Pc L} := by
  have pi0 := Real.pi_pos
  have hm := h.mat hR (K := -L) (K' := -A) (by rw [neg_mul_neg, h1]) (by rw [neg_mul_neg, h2])
  have hI : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by push_cast; exact Complex.exp_pi_div_two_mul_I
  have he : ∀ w, rp w ∈ Pc L → rm (-L) w ∈ HP B → Γ (rm (-L) w) = Fm cs χ Γ (Real.pi / 2) L w := fun w h3 h4 => by
    have h5 : Complex.I • rm L w ∈ HP B := fun i => by rw [Irm_im]; exact h3 i
    have h6 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • Complex.I • rm L w = rm (-L) w := by rw [hI, smul_smul, Complex.I_mul_I, neg_one_smul, rm_neg]
    have h7 := h.1.rot hM h5 (θ := Real.pi / 2) (by rw [abs_of_pos (by linarith)]; linarith) (by rw [h6]; exact h4)
    rw [h6] at h7; exact h7
  let u : B → ℝ := A.mulVec fun _ => 1
  have hu : L.mulVec u = fun _ => 1 := by show L.mulVec (A.mulVec _) = _; rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have w1 : rp (cx u (-u)) ∈ Pc L := fun i => by
    have : rp (cx u (-u)) = u := funext fun i => cx_re u (-u) i
    rw [this, hu]; exact one_pos
  have w2 : rm (-L) (cx u (-u)) ∈ HP B := fun i => by
    have : (fun j => (cx u (-u) j).im) = -u := funext fun i => cx_im u (-u) i
    rw [rm_im, this, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, hu]; exact one_pos
  have o2 : IsOpen {w : B → ℂ | rm (-L) w ∈ HP B} := HP_open.preimage (rm_cont _)
  refine hm.pass hR (dom_open L) (dom_convex L).isPreconnected (Fm_flat h.1 _ h1 h2) (w := cx u (-u)) w2 w1 ?_
  filter_upwards [(dom_open L).mem_nhds w1, o2.mem_nhds w2] with w h3 h4 using he w h3 h4

theorem cm_succ (m : ℕ) : cm (m + 1) = !cm m := by
  unfold cm; rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [Nat.add_mod, h]

/-- one bound below finitely many positive bounds -/
theorem min_bound {f : ℕ → ℝ} (h : ∀ m, 0 < f m) : ∀ n : ℕ, ∃ ϱ > 0, ∀ m < n, ϱ ≤ f m
  | 0 => ⟨1, one_pos, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | n + 1 => by
    obtain ⟨ϱ, h1, h2⟩ := min_bound h n
    refine ⟨min ϱ (f n), lt_min h1 (h n), fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h3 | rfl
    · exact (min_le_left _ _).trans (h2 m h3)
    · exact min_le_right _ _

end Assembly

end CLBELT

end

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists mem_ap)

open HXT41 (levIdx)

section Assembly2

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- **BRIDGE from BASE for both colourings**, given the two parts CHAIN and FULL -/
theorem bridge_of (hC : PART_CHAIN) (hFu : PART_FULL) (hM : IsIrreducible M) (hc2 : 2 ≤ Fintype.card B) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p) {s : B → ℝ} (hs : ∀ j, 0 < s j)
    {Γ : Bool → (B → ℂ) → Orb cs} (hB : ∀ c, Base cs (ch χ c) p s (Γ c)) {d : B → B → ℝ} (hJ : Joint cs χ p d) (hN : ∀ j k, j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / M j k) * s j)
    (hF : Flow1 cs χ) (hD : Disc cs χ) : Bridge χ (Γ true) := by
  intro a ha
  obtain ⟨q, E⟩ := eb_of hM hω hp
  choose dd d1 d2 d3 using CLHREAL.numbers cs hM hc2 hω E
  have D : CLHREAL.TD cs χ p dd := ⟨fun s hs j k => d3 j s hs k, d1, (CLHREAL.half_bc cs hM hc2 hω E d1 (fun j k => d2 j k) fun s hs j k => d3 j s hs k).1⟩
  obtain ⟨hR, hRe⟩ := CLHREAL.real_form cs hM hω E D
  have hG : FR cs χ (CLHREAL.RF cs χ p) (Γ true) (HP B) := by
    obtain ⟨hF₀, t₁, ht₁, x₁, hx₁, e, he, hTF⟩ := (show Base cs χ p s (Γ true) from hB true)
    have he' : vc cs e.1 = tp cs χ t₁ x₁ := he
    have hw : QQ χ s p (vc cs e.1) ∈ HP B := by rw [he']; exact QQ_ray hM hω hp hs hx₁ ht₁
    have het : vc cs e.1 ∈ OBEDGE.tube M := by rw [he']; exact tp_tube cs hM ⟨by linarith [ht₁.1, Real.pi_pos], by linarith [ht₁.2, Real.pi_pos]⟩ hx₁
    refine FR.of_one hR HP_open HP_convex.isPreconnected hF₀ ⟨_, hw, e, _, hTF, fun i => (hRe e het _).2 ⟨Pi.single i (s i), Eventually.of_forall fun z => ?_⟩⟩
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
    show kc χ i * ((s i : ℂ) * p i z) = (s i : ℂ) * ((if χ.colour i then 1 else Complex.I) * p i z)
    unfold kc; ring
  obtain ⟨P, hP, hPO⟩ := pre_list hM (lists_O cs χ)
  let L : ℕ → Matrix B B ℝ := fun m => (Gm cs χ a (EE χ P m))⁻¹
  let A : ℕ → Matrix B B ℝ := fun m => Gm cs χ a (EE χ P m)
  have l1 : ∀ m, L m * A m = 1 := fun m => Gm_l hM ha (EE_list hM hP m)
  have l2 : ∀ m, A m * L m = 1 := fun m => Gm_r hM ha (EE_list hM hP m)
  let F : ℕ → (B → ℂ) → Orb cs := fun m => Fm cs χ (Γ (cm m)) (Real.pi / 2 - m * (Real.pi / 2)) (L m)
  have step : ∀ m, FR cs χ (CLHREAL.RF cs χ p) (F m) {w | rp w ∈ Pc (L m)} → ∃ ϱ > 0, LinkP cs χ ϱ (L m) (L (m + 1)) (F m) (F (m + 1)) ∧ FR cs χ (CLHREAL.RF cs χ p) (F (m + 1)) {w | rp w ∈ Pc (L (m + 1))} := fun m hm => by
    have h := link_ex hM hω hp hs hB hJ hN hF hR (cm m) (l1 m) (l2 m) (l1 (m + 1)) (l2 (m + 1)) (fun k _ => row_const hM ha (EE_list hM hP m) k) (fun v hv => EE_inv hM hP hPO ha m hv) _ hm
    have e1 : F (m + 1) = Fm cs χ (Γ (!cm m)) (Real.pi / 2 - m * (Real.pi / 2) - Real.pi / 2) (L (m + 1)) := by
      show Fm cs χ (Γ (cm (m + 1))) _ _ = _
      rw [cm_succ]; congr 1; push_cast; ring
    rw [e1]; exact h
  have real : ∀ m, FR cs χ (CLHREAL.RF cs χ p) (F m) {w | rp w ∈ Pc (L m)} := fun m => by
    induction m with
    | zero =>
      have := start_real hM hR hG (l1 0) (l2 0)
      show FR cs χ _ (Fm cs χ (Γ (cm 0)) (Real.pi / 2 - ((0 : ℕ) : ℝ) * (Real.pi / 2)) (L 0)) _
      rw [Nat.cast_zero, zero_mul, sub_zero]; exact this
    | succ m ih => obtain ⟨-, -, -, h⟩ := step m ih; exact h
  choose ϱ b1 b2 b3 using fun m => step m (real m)
  obtain ⟨n₀, hn₀⟩ := hull0 hM hP hPO ha
  obtain ⟨r, hr, hrm⟩ := min_bound b1 (2 * n₀ + 2)
  have h0 : (0 : B → ℝ) ∈ convexHull ℝ (⋃ m ∈ Set.Iic (2 * n₀ + 2), {y | -y ∈ Pc (L m)}) := by
    refine convexHull_mono (Set.iUnion₂_subset fun m hm y hy => ?_) hn₀
    exact Set.mem_biUnion (show 2 * m ∈ Set.Iic (2 * n₀ + 2) by have : m ≤ n₀ := hm; show 2 * m ≤ 2 * n₀ + 2; omega) hy
  have chain := hC B W M cs hM χ hD (2 * n₀ + 2) r L F hr (fun m _ => (real m).1) (fun m hm => (b2 m).mono (hrm m hm)) h0
  have ne : ∀ m, (Pc (L m)).Nonempty := fun m => ⟨(A m).mulVec fun _ => 1, fun i => by rw [Matrix.mulVec_mulVec, l1, Matrix.one_mulVec]; exact one_pos⟩
  obtain ⟨Δ, c1, c2, c3⟩ := hFu B W M cs hM χ hF _ hR r (L 0) (L 2) (F 0) (F 2) hr (ne 0) (ne 2) (real 0) (real 2).1 fun r₀ hr₀ => by
    obtain ⟨N, Δ, h1, h2, h3, h4⟩ := chain r₀ hr₀
    exact ⟨N, Δ, h1, h2, h3, h4 0 (Nat.zero_le _), h4 2 (by omega)⟩
  refine ⟨Δ, c1, fun w hw h => ?_, fun w hw h => ?_⟩
  ·
    have e2 : L 2 = (Gm cs χ a O)⁻¹ := by show (Gm cs χ a (RR χ P))⁻¹ = _; rw [hPO]
    have h1 : rp w ∈ Pc (L 2) := fun i => by rw [← Irm_im, e2]; exact h i
    rw [c3 w hw h1]
    show tn cs χ (Real.pi / 2 - ((2 : ℕ) : ℝ) * (Real.pi / 2)) (Γ (cm 2) (Complex.I • rm (L 2) w)) = _
    rw [e2, show Real.pi / 2 - ((2 : ℕ) : ℝ) * (Real.pi / 2) = -(Real.pi / 2) by push_cast; ring]; rfl
  ·
    have e0 : L 0 = -Gm cs χ O a := by
      show (Gm cs χ a P)⁻¹ = _
      rw [Gm_sh hM hP ha, hPO]
      exact Matrix.inv_eq_right_inv (by rw [neg_mul_neg]; exact Gm_l hM (lists_O cs χ) ha)
    have e1 : Complex.I • rm (L 0) w = -Complex.I • rm (Gm cs χ O a) w := by rw [e0, rm_neg, smul_neg, neg_smul]
    have h1 : rp w ∈ Pc (L 0) := fun i => by rw [← Irm_im, e1]; exact h i
    rw [c2 w hw h1]
    show tn cs χ (Real.pi / 2 - ((0 : ℕ) : ℝ) * (Real.pi / 2)) (Γ (cm 0) (Complex.I • rm (L 0) w)) = _
    rw [e1, Nat.cast_zero, zero_mul, sub_zero]; rfl

theorem unit_of (hC : PART_CHAIN) (hFu : PART_FULL) : UNIT_CLBELT := by
  intro B W _ _ M _ _ cs hM hc2 χ ω hω p hp d hd h1 h2 hF hJ hN hD
  obtain ⟨s, hs, hsd⟩ := hN
  obtain ⟨Γ₁, h3⟩ := h1
  obtain ⟨Γ₂, h4⟩ := h2
  obtain ⟨Γ₁', h5⟩ := base_scale h3 hs
  obtain ⟨Γ₂', h6⟩ := base_scale h4 hs
  have hBr := bridge_of hC hFu hM hc2 hω hp hs (Γ := fun c => if c then Γ₁' else Γ₂') (fun c => by cases c; exacts [h6, h5]) hJ hsd hF hD
  exact ⟨⟨s, hs, Γ₁', h5, hBr⟩, hol_of_base hM hc2 hω hp hs h5 hBr⟩

end Assembly2

end CLBELT

end

section

open Topology Filter

namespace CLBELT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS

theorem unitProof_CLBELT : UNIT_CLBELT := unit_of part_chain part_full

section Close

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem halfNum_ex (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p) : ∃ d, HalfNum cs χ p d := by
  obtain ⟨q, E⟩ := eb_of hM hω hp
  choose d d1 d2 d3 using CLHREAL.numbers cs hM h2 hω E
  exact ⟨d, d1, fun s hs j k => d3 j s hs k⟩

/-- **BRIDGE for each edge basis, with no hypothesis**; `HolForm` with it -/
theorem bridge (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p) :
    (∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∃ Γ₀, Base cs χ p s Γ₀ ∧ Bridge χ Γ₀) ∧ HolForm cs χ := by
  obtain ⟨d, hd⟩ := halfNum_ex hM h2 χ hω hp
  exact unitProof_CLBELT B W M cs hM h2 χ ω hω p hp d hd (CLBASE.baseEx hM h2 χ hω hp) (CLBASE.baseEx_op hM h2 χ hω hp) (CLFLOW.flow1 cs χ hM h2)
    ((CLENDS.unitProof_CLENDS B W M cs hM h2 χ ω hω p hp).2.2.2 d hd).1 (CLNUM.num_all hM h2 hω hp hd) (CLDISC.disc_all hM χ)

end Close

theorem bridge_all : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    ∀ u : B → B →₀ ℝ, F8.IsFundamentalWeights M u → ∀ p, CLORTH.IsEdgeBasis cs χ u p →
      (∃ Γ₀, CLCROSS.Base cs χ p (fun _ => 1) Γ₀) → (∃ Γ₀, CLCROSS.Base cs (QGFan.op χ) p (fun _ => 1) Γ₀) →
      ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∃ Γ₀, CLCROSS.Base cs χ p s Γ₀ ∧ CLCROSS.Bridge χ Γ₀ :=
  fun _ _ _ _ _ _ _ _ hM h2 χ _ hu _ hp _ _ => (bridge hM h2 χ hu hp).1

end CLBELT

end
