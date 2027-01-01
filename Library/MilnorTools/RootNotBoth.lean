/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LateNonpos
public import Library.MilnorTools.DetOneSubSmul
public import Library.MilnorTools.MapMemFacesPush
public import Library.ParkingComplex.Step74.Main
public import Library.MilnorTools.NumberEqAbs
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step60.Rot
public import Library.ParkingComplex.Step61.RankApi
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.Tactic
public import Mathlib
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step9.Bic
public import Library.ParkingComplex.Step81.MainOpt
public import Library.ParkingComplex.Step60.Gamma
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step39.Shared
public import Library.ParkingComplex.Step39.SxSign
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Tool90.Main
public import Library.MilnorTools.DualExtCobOnFace
public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.BasisFromLinkCycles
public import Library.MilnorTools.TauImageLabels
public import Library.MilnorTools.ExtendPartnerOfFolds
public import Library.MilnorTools.ZeroPairingForCompat
public import Library.MilnorTools.UniqueClusterOfCardEq
public import Library.MilnorTools.ActVertexInjective
public import Library.MilnorTools.IncidenceInOrder
public import Library.ParkingComplex.Step49.ProdApi
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Library.ParkingComplex.Step4.TopUct
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step4.RelChain
public import Library.ParkingComplex.Step44.JvS
public import Library.ParkingComplex.Step44.JvSR
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step44.RLift
public import Library.ParkingComplex.Step44.OptApi
public import Library.MilnorTools.RankOfShelling
public import Library.MilnorTools.TransUnique
public import Library.MilnorTools.CompatProps

@[expose] public section

/-!
# The gallery of a cluster

Setting. A place `x = (t, i)` has a root `d_x` and a weight `l_x`. `F_t` is the product of the first `t` colour reflections. `C` is a set of `n` compatible places in the window of the times `s, …, s + h + 1`.

HAND PROOF.
1. (`root_dich`, `simple_flip`, `ps_step`) A root is positive or negative at each chamber, not both. If a chamber `w` changes to `w s_i`, only the sign of the root `w α_i` changes.
2. (`Rr`, `Re`, `dd_orth`) The roots `d_x` of one time are orthogonal. So the product of the reflections of the places at one time is an element of `W` with a simple formula.
3. (`mm_fix`, `mm_late`, `mm_early`) Let `m_k` be the product of the reflections of the places of `C` at the times `s, …, s + k - 1`. As the places are compatible, `m_k` fixes the weights `l_c` of the later places `c`, and it sends the weight of the place two units after an earlier `c` to `l_c`.
4. (`uu_zero`, `uu_insert`, `uu_next`) The chambers `u(k, Q) = m_k (∏_(i ∈ Q) s_(d_(s+k, i))) F_(s+k)`, with `Q` a set of places at the time `s + k` that are not in `C`, are a walk: one more element in `Q` is a step through one wall, and the full `Q` at `k` is the empty `Q` at `k + 1`.
5. (`span_ll`, `ext_ll`, `uu_end`) The weights `l_c`, `c ∈ C`, are a basis. By step 3 `m_(h+2)` is the inverse of the Coxeter element on this basis. So the walk goes from `F_s` to `F_s w₀`. The induction backwards along this walk is `walk_ind`.
6. (`bc_dual`, `exp_ll`, `exp_bc`) The roots `β_c = m_k d_c`, `k = t_c - s`, are dual to the basis `l_c`, by step 3. So each vector is `∑ (β_c, v) l_c` and also `∑ (v, l_c) β_c`.
7. (`ps_w0`) A root that is positive at `w` is negative at `w w₀`.
8. (`place_lab`, `labels`) Each place is a lift of one label. Compatible places in the window are lifts of compatible labels, and a label has one lift in the window. So `C` is the set of the lifts of the labels of a cluster.

FIDELITY. This is a support file. It states no printed result.
-/


namespace LASTLETTER

open F1 F16 F74

open FANPLACE (ip Fs Pl dd ll Fam)

open FANCHAR (Lists lft time IsWindow)

open FANCONE (Lif)

open FANTWO (yG)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- A LETTER for the set `A` (= `A₀`) in the window `[s, s+h+1]`: a place `x` of the window that is not in `A` and is compatible with every place of `A`. -/
def Letter (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℤ) (A : Finset (ℤ × B)) (x : ℤ × B) : Prop :=
  Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1 ∧ x ∉ A ∧
    ∀ a ∈ A, (x.1 ≤ a.1 → ip M (dd χ x) (ll χ ω a) = 0) ∧ (a.1 ≤ x.1 → ip M (dd χ a) (ll χ ω x) = 0)

end Defs

end LASTLETTER

namespace LASTLETTER

open F1 F16 F74 FANPLACE FANCONE FANWEIGHT

open FANCHAR (Lists lft time IsWindow num)

open FANTWO (yG)

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

theorem vexp (v : B →₀ ℝ) : v = ∑ j, v j • (simpleRoot j : B →₀ ℝ) := by
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  exact Finset.sum_congr rfl fun j _ => by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem gf_exp (v w : B →₀ ℝ) : gf v w = ∑ j, v j * gf (simpleRoot j) w := by
  conv_lhs => rw [vexp v]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem inv_ap (g : W) (v : B →₀ ℝ) : ρ g⁻¹ (ρ g v) = v := F16.Glue.geometricRepresentation_inv_apply_apply cs g v

theorem ap_inv (g : W) (v : B →₀ ℝ) : ρ g (ρ g⁻¹ v) = v := F16.Glue.geometricRepresentation_apply_inv_apply cs g v

theorem ip_adj (g : W) (u v : B →₀ ℝ) : ip M (ρ g⁻¹ u) v = ip M u (ρ g v) := by
  rw [← ip_rep cs g, ap_inv]

theorem ip_add' (u v v' : B →₀ ℝ) : ip M u (v + v') = ip M u v + ip M u v' := by rw [ip_symm, ip_add, ip_symm, ip_symm v']

theorem ip_sub' (u v v' : B →₀ ℝ) : ip M u (v - v') = ip M u v - ip M u v' := by rw [ip_symm, ip_sub, ip_symm, ip_symm v']

theorem ip_smul_r (r : ℝ) (u v : B →₀ ℝ) : ip M u (r • v) = r * ip M u v := by rw [ip_symm, ip_smul, ip_symm]

theorem ip_sum' {ι : Type*} (S : Finset ι) (f : ι → B →₀ ℝ) (u : B →₀ ℝ) : ip M u (∑ i ∈ S, f i) = ∑ i ∈ S, ip M u (f i) := by
  rw [ip_symm, ip_sum]; exact Finset.sum_congr rfl fun i _ => ip_symm _ _

theorem ip_zero (u : B →₀ ℝ) : ip M u 0 = 0 := by unfold ip; simp

theorem ip_zero' (u : B →₀ ℝ) : ip M 0 u = 0 := by unfold ip; simp

include cs in
theorem ip_self {v : B →₀ ℝ} (h : ip M v v = 0) : v = 0 := by
  by_contra hne
  have := F16.Glue.geometricForm_pos cs v hne
  unfold ip at h; linarith

include hω in
/-- the coordinates in the simple roots -/
theorem ip_om (v : B →₀ ℝ) (i : B) : ip M v ((1 / 2 : ℝ) • ω i) = v i := by
  unfold ip
  rw [map_smul, smul_eq_mul, gf_exp, Finset.sum_congr rfl fun j _ => by rw [hω i j]]
  simp

theorem ip_root {β : B →₀ ℝ} (h : β ∈ roots cs) : ip M β β = 2 := by
  obtain ⟨w, i, rfl⟩ := h
  rw [ip_rep]; unfold ip; rw [F16.Glue.geometricForm_simpleRoot_self]; norm_num

include cs in
theorem ip_al (i : B) : ip M (simpleRoot i) (simpleRoot i) = 2 := ip_root cs (F16.Glue.simpleRoot_mem_roots cs i)

theorem root_dich {β : B →₀ ℝ} (h : β ∈ roots cs) : IsNonneg β ∨ IsNonneg (-β) := by
  rcases (F9.Glue.root_nonneg_or_nonpos cs β h).1 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr fun i => by have := h1 i; rw [Finsupp.neg_apply]; linarith

theorem root_not_both {β : B →₀ ℝ} (h : β ∈ roots cs) (h1 : IsNonneg β) (h2 : IsNonneg (-β)) : False := by
  refine F16.Glue.root_ne_zero cs h (Finsupp.ext fun i => ?_)
  have a := h1 i; have b := h2 i
  rw [Finsupp.neg_apply] at b
  rw [Finsupp.zero_apply]; linarith

theorem neg_root {β : B →₀ ℝ} (h : β ∈ roots cs) : -β ∈ roots cs := (F16.Glue.neg_mem_roots_iff cs β).2 h

/-- a nonnegative root that is a multiple of a simple root is the simple root -/
theorem root_simple {β : B →₀ ℝ} (h : β ∈ roots cs) (h1 : IsNonneg β) {i : B} (h2 : ∀ j, j ≠ i → β j = 0) : β = simpleRoot i := by
  have e : β = β i • (simpleRoot i : B →₀ ℝ) := by
    conv_lhs => rw [vexp β]
    exact Finset.sum_eq_single i (fun j _ hj => by rw [h2 j hj, zero_smul]) (fun h => absurd (Finset.mem_univ i) h)
  have h3 := ip_root cs h
  rw [e, ip_smul, ip_smul_r, ip_al cs] at h3
  have h4 : β i = 1 := by nlinarith [h1 i]
  rw [e, h4, one_smul]

theorem simple_ap (i : B) (v : B →₀ ℝ) : ρ (cs.simple i) v = v - ip M (simpleRoot i) v • simpleRoot i := by
  rw [F16.Glue.geometricRepresentation_simple_apply]; rfl

/-- a simple reflection permutes the other positive roots -/
theorem simple_flip {β : B →₀ ℝ} (h : β ∈ roots cs) (h1 : IsNonneg β) {i : B} (h2 : β ≠ simpleRoot i) : IsNonneg (ρ (cs.simple i) β) := by
  rcases root_dich cs (F16.Glue.geometricRepresentation_mem_roots cs (cs.simple i) h) with h3 | h3
  · exact h3
  · exfalso
    refine h2 (root_simple cs h h1 fun j hj => ?_)
    have h4 := h3 j
    rw [simple_ap, Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.smul_apply] at h4
    have h5 : (simpleRoot i : B →₀ ℝ) j = 0 := by unfold simpleRoot; exact Finsupp.single_eq_of_ne hj
    rw [h5, smul_zero, sub_zero] at h4
    linarith [h1 j]

/-- the vector `β` is positive at the chamber of `w` -/
def Ps (w : W) (β : B →₀ ℝ) : Prop := IsNonneg (ρ w⁻¹ β)

theorem ps_not_both (w : W) {β : B →₀ ℝ} (h : β ∈ roots cs) (h1 : Ps cs w β) (h2 : Ps cs w (-β)) : False := by
  unfold Ps at h1 h2; rw [map_neg] at h2
  exact root_not_both cs (F16.Glue.geometricRepresentation_mem_roots cs w⁻¹ h) h1 h2

theorem inv_step (w : W) (i : B) (v : B →₀ ℝ) : ρ (w * cs.simple i)⁻¹ v = ρ (cs.simple i) (ρ w⁻¹ v) := by
  rw [mul_inv_rev, cs.inv_simple, mulA]

theorem ps_step {w : W} {i : B} {β : B →₀ ℝ} (h : β ∈ roots cs) (h1 : Ps cs w β) (h2 : β ≠ ρ w (simpleRoot i)) : Ps cs (w * cs.simple i) β := by
  unfold Ps; rw [inv_step]
  exact simple_flip cs (F16.Glue.geometricRepresentation_mem_roots cs w⁻¹ h) h1 fun e => h2 (by rw [← e, ap_inv])

theorem refl_ap (w : W) (i : B) (v : B →₀ ℝ) : ρ (w * cs.simple i * w⁻¹) v = v - ip M (ρ w (simpleRoot i)) v • ρ w (simpleRoot i) :=
  F16.Glue.geometricRepresentation_conj_apply cs w i v

end Gen

section Core

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-- a letter that is compatible with all later letters -/
def Late (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℤ) (A : Finset (ℤ × B)) (x : ℤ × B) : Prop :=
  Letter χ ω s A x ∧ ∀ y, Letter χ ω s A y → x.1 < y.1 → ip M (dd χ x) (ll χ ω y) = 0

end Core

section Walk

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-- the product of the reflections in the roots `d_(r,i)`, `i ∈ Q`, as a map -/
noncomputable def Rr (r : ℤ) (Q : Finset B) (v : B →₀ ℝ) : B →₀ ℝ := v - ∑ i ∈ Q, ip M (dd χ (r, i)) v • dd χ (r, i)

theorem dd_orth {r : ℤ} {i j : B} (hi : Pl χ (r, i)) (hj : Pl χ (r, j)) : ip M (dd χ (r, i)) (dd χ (r, j)) = if i = j then 2 else 0 := by
  unfold dd; simp only
  rw [ip_rep]
  split_ifs with h
  · rw [h]; exact ip_al cs j
  · unfold ip; rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h (hi.trans hj.symm), mul_zero]

theorem ip_Rr {r : ℤ} {Q : Finset B} (hQ : ∀ i ∈ Q, Pl χ (r, i)) {j : B} (hj : Pl χ (r, j)) (v : B →₀ ℝ) :
    ip M (dd χ (r, j)) (Rr cs χ r Q v) = if j ∈ Q then -ip M (dd χ (r, j)) v else ip M (dd χ (r, j)) v := by
  unfold Rr
  rw [ip_sub', ip_sum']
  have h : ∀ i ∈ Q, ip M (dd χ (r, j)) (ip M (dd χ (r, i)) v • dd χ (r, i)) = if i = j then 2 * ip M (dd χ (r, j)) v else 0 := fun i hi => by
    rw [ip_smul_r, dd_orth cs χ hj (hQ i hi)]
    by_cases h : i = j
    · subst h; simp; ring
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs <;> ring

theorem Rr_comp {r : ℤ} {Q Q' : Finset B} (h : Q ⊆ Q') (hQ : ∀ i ∈ Q', Pl χ (r, i)) (v : B →₀ ℝ) : Rr cs χ r Q (Rr cs χ r Q' v) = Rr cs χ r (Q' \ Q) v := by
  have h1 : ∑ i ∈ Q, ip M (dd χ (r, i)) (Rr cs χ r Q' v) • dd χ (r, i) = -∑ i ∈ Q, ip M (dd χ (r, i)) v • dd χ (r, i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [ip_Rr cs χ hQ (hQ i (h hi)), ite_eq_left (h hi), neg_smul]
  conv_lhs => unfold Rr
  rw [show (∑ i ∈ Q, ip M (dd χ (r, i)) (v - ∑ i ∈ Q', ip M (dd χ (r, i)) v • dd χ (r, i)) • dd χ (r, i)) = _ from h1]
  unfold Rr
  rw [← Finset.sum_sdiff h]; abel

theorem Rr_empty (r : ℤ) (v : B →₀ ℝ) : Rr cs χ r ∅ v = v := by unfold Rr; simp

theorem Rr_insert {r : ℤ} {Q : Finset B} {i : B} (hi : i ∉ Q) (hQ : ∀ j ∈ insert i Q, Pl χ (r, j)) (v : B →₀ ℝ) :
    Rr cs χ r Q (v - ip M (dd χ (r, i)) v • dd χ (r, i)) = Rr cs χ r (insert i Q) v := by
  unfold Rr
  rw [Finset.sum_insert hi, sub_add_eq_sub_sub]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ip_sub', ip_smul_r, dd_orth cs χ (hQ j (Finset.mem_insert_of_mem hj)) (hQ i (Finset.mem_insert_self _ _)), ite_eq_right (by rintro rfl; exact hi hj), mul_zero, sub_zero]

/-- the element of `W` that acts as `Rr` -/
theorem Rr_W (r : ℤ) (Q : Finset B) : (∀ i ∈ Q, Pl χ (r, i)) → ∃ g : W, ∀ v, ρ g v = Rr cs χ r Q v := by
  induction Q using Finset.induction_on with
  | empty => exact fun _ => ⟨1, fun v => by rw [F16.Glue.geometricRepresentation_one_apply, Rr_empty]⟩
  | insert i Q hi ih =>
    intro hQ
    obtain ⟨g, hg⟩ := ih fun j hj => hQ j (Finset.mem_insert_of_mem hj)
    exact ⟨g * (Fs χ r * cs.simple i * (Fs χ r)⁻¹), fun v => by rw [mulA, refl_ap, hg]; exact Rr_insert cs χ hi hQ v⟩

/-- the product of the reflections, as an element of `W` -/
noncomputable def Re (r : ℤ) (Q : Finset B) : W := Classical.epsilon fun g : W => ∀ v, ρ g v = Rr cs χ r Q v

theorem Re_ap {r : ℤ} {Q : Finset B} (hQ : ∀ i ∈ Q, Pl χ (r, i)) (v : B →₀ ℝ) : ρ (Re cs χ r Q) v = Rr cs χ r Q v :=
  Classical.epsilon_spec (Rr_W cs χ r Q hQ) v

variable {s : ℤ} {C : Finset (ℤ × B)}

/-- the nodes of the places of `C` at the time `r` -/
def Cn (C : Finset (ℤ × B)) (r : ℤ) : Finset B := Finset.univ.filter fun i => (r, i) ∈ C

/-- the nodes of the places at the time `r` that are not in `C` -/
noncomputable def Qa (χ : Bicolouring cs) (C : Finset (ℤ × B)) (r : ℤ) : Finset B :=
  @Finset.filter B (fun i => Pl χ (r, i) ∧ (r, i) ∉ C) (Classical.decPred _) Finset.univ

/-- `m_k = C_s C_(s+1) ⋯ C_(s+k-1)` -/
noncomputable def mm (s : ℤ) (C : Finset (ℤ × B)) : ℕ → W
  | 0 => 1
  | k + 1 => mm s C k * Re cs χ (s + k) (Cn C (s + k))

/-- the chamber `m_k (∏ s_(d_(r,i)), i ∈ Q) F_r`, `r = s + k` -/
noncomputable def uu (s : ℤ) (C : Finset (ℤ × B)) (k : ℕ) (Q : Finset B) : W := mm cs χ s C k * Re cs χ (s + k) Q * Fs χ (s + k)

variable (hC : Fam χ ω s C)

include hC in
theorem Cn_pl (r : ℤ) : ∀ i ∈ Cn C r, Pl χ (r, i) := fun i hi => (hC.1 _ (Finset.mem_filter.1 hi).2).1

theorem mem_Qa {r : ℤ} {i : B} : i ∈ Qa cs χ C r ↔ Pl χ (r, i) ∧ (r, i) ∉ C :=
  (@Finset.mem_filter B (fun i => Pl χ (r, i) ∧ (r, i) ∉ C) (Classical.decPred _) Finset.univ i).trans (and_iff_right (Finset.mem_univ i))

theorem Qa_pl (r : ℤ) : ∀ i ∈ Qa cs χ C r, Pl χ (r, i) := fun i hi => ((mem_Qa cs χ).1 hi).1

include hC in
/-- (W2) -/
theorem mm_fix {x : ℤ × B} : ∀ k : ℕ, (∀ c ∈ C, c.1 < s + k → ip M (dd χ c) (ll χ ω x) = 0) → ρ (mm cs χ s C k) (ll χ ω x) = ll χ ω x := by
  intro k
  induction k with
  | zero => intro _; exact F16.Glue.geometricRepresentation_one_apply cs _
  | succ k ih =>
    intro h
    have h1 : Rr cs χ (s + k) (Cn C (s + k)) (ll χ ω x) = ll χ ω x := by
      unfold Rr
      rw [Finset.sum_eq_zero, sub_zero]
      intro i hi
      rw [h _ (Finset.mem_filter.1 hi).2 (by push_cast; omega), zero_smul]
    show ρ (mm cs χ s C k * _) _ = _
    rw [mulA, Re_ap cs χ (Cn_pl cs χ hC _), h1]
    exact ih fun c hc hlt => h c hc (by push_cast; omega)

include hC in
theorem mm_late {c : ℤ × B} (hc : c ∈ C) {k : ℕ} (hk : s + k ≤ c.1) : ρ (mm cs χ s C k) (ll χ ω c) = ll χ ω c :=
  mm_fix cs χ hC k fun c' hc' hlt => hC.2 c hc c' hc' (by rintro rfl; omega) (by omega)

include hM hω hC in
/-- (W1), the second part -/
theorem mm_early {c : ℤ × B} (hc : c ∈ C) : ∀ k : ℕ, c.1 < s + k → ρ (mm cs χ s C k) (ll χ ω (c.1 + 2, c.2)) = ll χ ω c := by
  intro k
  have hcP := (hC.1 c hc).1
  induction k with
  | zero => intro h; have := (hC.1 c hc).2.1; simp at h; omega
  | succ k ih =>
    intro h
    have hj : ∀ i ∈ Cn C (s + k), ip M (dd χ (s + k, i)) (ll χ ω (c.1 + 2, c.2)) = -ip M (dd χ c) (ll χ ω (s + k, i)) := fun i hi =>
      n4b cs χ hM hω (Cn_pl cs χ hC _ i hi) hcP
    show ρ (mm cs χ s C k * _) _ = _
    rw [mulA, Re_ap cs χ (Cn_pl cs χ hC _)]
    rcases eq_or_lt_of_le (show c.1 ≤ s + k by push_cast at h; omega) with h1 | h1
    · have hcm : c.2 ∈ Cn C (s + k) := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← h1]; exact hc⟩
      have h2 : Rr cs χ (s + k) (Cn C (s + k)) (ll χ ω (c.1 + 2, c.2)) = ll χ ω c := by
        unfold Rr
        rw [Finset.sum_eq_single c.2]
        · have e : ((s + k : ℤ), c.2) = c := by rw [← h1]
          rw [hj _ hcm, e, n1e cs χ hM hω hcP hcP rfl, ite_eq_left rfl, neg_smul, one_smul, n4a cs χ hM hω hcP, ll_2]; abel
        · intro i hi hne
          rw [hj i hi, n1e cs χ hM hω hcP (Cn_pl cs χ hC _ i hi) h1, ite_eq_right (by rintro e; exact hne (by rw [e])), neg_zero, zero_smul]
        · exact fun h => absurd hcm h
      rw [h2]; exact mm_late cs χ hC hc h1.ge
    · have h2 : Rr cs χ (s + k) (Cn C (s + k)) (ll χ ω (c.1 + 2, c.2)) = ll χ ω (c.1 + 2, c.2) := by
        unfold Rr
        rw [Finset.sum_eq_zero, sub_zero]
        intro i hi
        rw [hj i hi, hC.2 _ (Finset.mem_filter.1 hi).2 c hc (by rintro e; rw [← e] at h1; simp at h1) h1.le, neg_zero, zero_smul]
      rw [h2]; exact ih h1

theorem Fs_next (r : ℤ) (v : B →₀ ℝ) : ρ (Fs χ (r + 1)) v = Rr cs χ r (Finset.univ.filter fun i => χ.colour i = decide (r % 2 = 1)) (ρ (Fs χ r) v) := by
  rw [Fs_succ, mulA, F44.Bridge.prod_apply, map_sub, map_sum]
  unfold Rr
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  unfold dd; simp only
  rw [ip_rep]; rfl

theorem uu_insert (k : ℕ) {Q : Finset B} {i : B} (hi : i ∉ Q) (hQ : ∀ j ∈ insert i Q, Pl χ (s + k, j)) : uu cs χ s C k (insert i Q) = uu cs χ s C k Q * cs.simple i := by
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
  unfold uu
  rw [mulA, mulA, mulA, mulA, mulA, Re_ap cs χ hQ, Re_ap cs χ fun j hj => hQ j (Finset.mem_insert_of_mem hj), simple_ap, map_sub, map_smul, ← Rr_insert cs χ hi hQ]
  congr 4
  unfold dd; simp only
  rw [ip_rep]

include hC in
theorem uu_next (k : ℕ) : uu cs χ s C k (Qa cs χ C (s + k)) = uu cs χ s C (k + 1) ∅ := by
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
  unfold uu
  have h : (s + ((k + 1 : ℕ) : ℤ)) = s + k + 1 := by push_cast; ring
  show _ = ρ (mm cs χ s C k * Re cs χ (s + k) (Cn C (s + k)) * _ * _) v
  rw [mulA, mulA, mulA, mulA, mulA, h, Re_ap cs χ (Qa_pl cs χ _), Re_ap cs χ (Cn_pl cs χ hC _), Re_ap cs χ (by simp), Rr_empty, Fs_next, Rr_comp cs χ]
  · congr 2
    ext i
    simp only [mem_Qa, Cn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; rfl
  · exact fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, Cn_pl cs χ hC _ i hi⟩
  · exact fun i hi => (Finset.mem_filter.1 hi).2

theorem uu_zero : uu cs χ s C 0 ∅ = Fs χ s := by
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
  unfold uu
  show ρ (1 * _ * _) v = _
  rw [one_mul, mulA, Re_ap cs χ (by simp), Rr_empty]; simp

variable (hn : C.card = Fintype.card B)

include hM hω hC hn in
theorem span_ll : Submodule.span ℝ (ll χ ω '' (C : Set (ℤ × B))) = ⊤ := by
  have hli := (FANPLACE.unitProof_FANPLACE.2.2.2.2.1 B W M cs hM χ ω hω s C hC).2.2
  have h1 : (Set.range fun z : C => ll χ ω (z : ℤ × B)) = ll χ ω '' (C : Set (ℤ × B)) := by ext v; simp
  rw [← h1]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_span_eq_card hli, Fintype.card_coe, hn, Module.finrank_finsupp_self]

include hM hω hC hn in
theorem ext_ll {u v : B →₀ ℝ} (h : ∀ c ∈ C, ip M u (ll χ ω c) = ip M v (ll χ ω c)) : u = v := by
  have h1 : ∀ w, ip M (u - v) w = 0 := fun w => by
    have hw : w ∈ Submodule.span ℝ (ll χ ω '' (C : Set (ℤ × B))) := by rw [span_ll cs χ hM hω hC hn]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun w _ => ip M (u - v) w = 0) ?_ (ip_zero _) (fun a b _ _ ha hb => by rw [ip_add', ha, hb, add_zero]) (fun r a _ ha => by rw [ip_smul_r, ha, mul_zero]) hw
    rintro _ ⟨c, hc, rfl⟩
    rw [ip_sub, h c hc, sub_self]
  exact sub_eq_zero.1 (ip_self cs (h1 _))

include hM hω hC hn in
theorem uu_end : uu cs χ s C (χ.order + 2) ∅ = Fs χ s * F16.longest cs Set.univ := by
  have h1 : ∀ v, ρ (mm cs χ s C (χ.order + 2)) (ρ (gam χ) v) = v := fun v => by
    have hw : v ∈ Submodule.span ℝ (ll χ ω '' (C : Set (ℤ × B))) := by rw [span_ll cs χ hM hω hC hn]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun v _ => ρ (mm cs χ s C (χ.order + 2)) (ρ (gam χ) v) = v) ?_ (by simp) (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb]) (fun r a _ ha => by rw [map_smul, map_smul, ha]) hw
    rintro _ ⟨c, hc, rfl⟩
    rw [← ll_2]
    exact mm_early cs χ hM hω hC hc _ (by have := (hC.1 c hc).2.2; push_cast; omega)
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
  unfold uu
  have h2 : (s + ((χ.order + 2 : ℕ) : ℤ)) = s + χ.order + 2 := by push_cast; ring
  rw [mulA, mulA, Re_ap cs χ (by simp), Rr_empty, h2, Fs_two, mulA, h1, Fs_h cs χ hM]

include hM hω hC hn in
/-- the backward induction along the walk -/
theorem walk_ind {P : ℕ → W → Prop} (h0 : P (χ.order + 2) (Fs χ s * F16.longest cs Set.univ)) (h1 : ∀ k u, k ≤ χ.order + 1 → P (k + 1) u → P k u)
    (h2 : ∀ k Q i, k ≤ χ.order + 1 → Q ⊆ Qa cs χ C (s + k) → i ∈ Qa cs χ C (s + k) → i ∉ Q → P k (uu cs χ s C k Q * cs.simple i) → P k (uu cs χ s C k Q)) :
    ∀ k, k ≤ χ.order + 2 → P k (uu cs χ s C k ∅) ∧ (k ≤ χ.order + 1 → ∀ Q ⊆ Qa cs χ C (s + k), P k (uu cs χ s C k Q)) := by
  have key : ∀ k, k ≤ χ.order + 1 → P (k + 1) (uu cs χ s C (k + 1) ∅) → ∀ Q ⊆ Qa cs χ C (s + k), P k (uu cs χ s C k Q) := by
    intro k hk hP
    have h3 : ∀ T : Finset B, T ⊆ Qa cs χ C (s + k) → P k (uu cs χ s C k (Qa cs χ C (s + k) \ T)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; rw [Finset.sdiff_empty, uu_next cs χ hC]; exact h1 k _ hk hP
      | insert i T hi ih =>
        intro hT
        have hiQ : i ∈ Qa cs χ C (s + k) := hT (Finset.mem_insert_self _ _)
        have h4 := ih fun j hj => hT (Finset.mem_insert_of_mem hj)
        have h5 : Qa cs χ C (s + k) \ T = insert i (Qa cs χ C (s + k) \ insert i T) := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
          constructor
          · rintro ⟨a, b⟩
            by_cases hj : j = i
            · exact Or.inl hj
            · exact Or.inr ⟨a, hj, b⟩
          · rintro (rfl | ⟨a, _, b⟩)
            · exact ⟨hiQ, hi⟩
            · exact ⟨a, b⟩
        have h6 : i ∉ Qa cs χ C (s + k) \ insert i T := by simp
        rw [h5, uu_insert cs χ k h6 (by rw [← h5]; exact fun j hj => Qa_pl cs χ _ j (Finset.mem_sdiff.1 hj).1)] at h4
        exact h2 k _ i hk Finset.sdiff_subset hiQ h6 h4
    intro Q hQ
    have := h3 (Qa cs χ C (s + k) \ Q) Finset.sdiff_subset
    rwa [Finset.sdiff_sdiff_eq_self hQ] at this
  have key2 : ∀ d k, k + d = χ.order + 2 → P k (uu cs χ s C k ∅) := by
    intro d
    induction d with
    | zero => intro k hk; rw [show k = χ.order + 2 by omega, uu_end cs χ hM hω hC hn]; exact h0
    | succ d ih => intro k hk; exact key k (by omega) (ih (k + 1) (by omega)) ∅ (Finset.empty_subset _)
  exact fun k hk => ⟨key2 (χ.order + 2 - k) k (by omega), fun hk' => key k hk' (key2 (χ.order + 1 - k) (k + 1) (by omega))⟩

end Walk

section State

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

omit [Fintype B] [DecidableEq B] in
theorem sum_ap {ι : Type*} (S : Finset ι) (f : ι → B →₀ ℝ) (j : B) : (∑ i ∈ S, f i) j = ∑ i ∈ S, f i j := map_sum (Finsupp.applyAddHom j) f S

theorem dd_root (x : ℤ × B) : dd χ x ∈ roots cs := ⟨Fs χ x.1, x.2, rfl⟩

variable {s : ℤ}

/-- the roots `β_c = m_k d_c`, `k = t_c - s` -/
noncomputable def bc (s : ℤ) (C : Finset (ℤ × B)) (c : ℤ × B) : B →₀ ℝ := ρ (mm cs χ s C (c.1 - s).toNat) (dd χ c)

theorem bc_root (C : Finset (ℤ × B)) (c : ℤ × B) : bc cs χ s C c ∈ roots cs := F16.Glue.geometricRepresentation_mem_roots cs _ (dd_root cs χ c)

include hM hω in
theorem bc_dual {C : Finset (ℤ × B)} (hC : Fam χ ω s C) {c c' : ℤ × B} (hc : c ∈ C) (hc' : c' ∈ C) : ip M (bc cs χ s C c) (ll χ ω c') = if c = c' then 1 else 0 := by
  have hk : (s + ((c.1 - s).toNat : ℤ)) = c.1 := by have := (hC.1 c hc).2.1; omega
  unfold bc
  rcases le_or_gt c.1 c'.1 with h | h
  · conv_lhs => rw [← mm_late cs χ hC hc' (k := (c.1 - s).toNat) (by omega), ip_rep]
    split_ifs with e
    · subst e; rw [n1e cs χ hM hω (hC.1 c hc).1 (hC.1 c hc).1 rfl, ite_eq_left rfl]
    · exact hC.2 c' hc' c hc (Ne.symm e) h
  · conv_lhs => rw [← mm_early cs χ hM hω hC hc' (c.1 - s).toNat (by omega), ip_rep, n4b cs χ hM hω (hC.1 c hc).1 (hC.1 c' hc').1]
    rw [ite_eq_right (by rintro rfl; omega), hC.2 c hc c' hc' (by rintro rfl; omega) h.le, neg_zero]

include hM hω in
theorem exp_ll {C : Finset (ℤ × B)} (hC : Fam χ ω s C) (hn : C.card = Fintype.card B) (v : B →₀ ℝ) : v = ∑ c ∈ C, ip M (bc cs χ s C c) v • ll χ ω c := by
  have hw : v ∈ Submodule.span ℝ (ll χ ω '' (C : Set (ℤ × B))) := by rw [span_ll cs χ hM hω hC hn]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun v _ => v = ∑ c ∈ C, ip M (bc cs χ s C c) v • ll χ ω c) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨c, hc, rfl⟩
    rw [Finset.sum_eq_single c]
    · rw [bc_dual cs χ hM hω hC hc hc, ite_eq_left rfl, one_smul]
    · intro c' hc' hne; rw [bc_dual cs χ hM hω hC hc' hc, ite_eq_right hne, zero_smul]
    · exact fun h => absurd hc h
  · rw [Finset.sum_eq_zero]; intro c _; rw [ip_zero, zero_smul]
  · intro a b _ _ ha hb
    conv_lhs => rw [ha, hb]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by rw [ip_add', add_smul]
  · intro r a _ ha
    conv_lhs => rw [ha]
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [ip_smul_r, smul_smul]

include hM hω in
theorem exp_bc {C : Finset (ℤ × B)} (hC : Fam χ ω s C) (hn : C.card = Fintype.card B) (v : B →₀ ℝ) : v = ∑ c ∈ C, ip M v (ll χ ω c) • bc cs χ s C c := by
  refine ext_ll cs χ hM hω hC hn fun c hc => ?_
  rw [ip_sum, Finset.sum_eq_single c]
  · rw [ip_smul, bc_dual cs χ hM hω hC hc hc, ite_eq_left rfl, mul_one]
  · intro c' hc' hne; rw [ip_smul, bc_dual cs χ hM hω hC hc' hc, ite_eq_right hne, mul_zero]
  · exact fun h => absurd hc h

section Late

variable {A C : Finset (ℤ × B)} (hA : Fam χ ω s A) (hCm : ∀ x, x ∈ C ↔ x ∈ A ∨ Late cs χ ω s A x) (hC : Fam χ ω s C) (hn : C.card = Fintype.card B)

theorem ps_w0 {w : W} {β : B →₀ ℝ} (h : Ps cs w β) : Ps cs (w * F16.longest cs Set.univ) (-β) := by
  obtain ⟨st, hst⟩ := ex_st cs
  unfold Ps at h ⊢
  have e : (w * F16.longest cs Set.univ)⁻¹ = F16.longest cs Set.univ * w⁻¹ := by
    rw [mul_inv_rev]; congr 1; exact inv_eq_of_mul_eq_one_left (w0sq cs)
  rw [e, mulA, map_neg, map_neg, vexp (ρ w⁻¹ β), map_sum, ← Finset.sum_neg_distrib]
  intro j
  rw [sum_ap]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_smul, hst, smul_neg, neg_neg, Finsupp.smul_apply, smul_eq_mul]
  refine mul_nonneg (h i) ?_
  unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num

end Late

end State

section Bridge

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

include hM in
theorem bt_shf {st : B → B} (hst : FANJOIN.IsStar cs st) (x : ℤ × B) (m : ℤ) : FANJOIN.bt χ (FANJOIN.shf χ st m x) = lft χ m (FANJOIN.bt χ x) := by
  have hT : ∀ y, FANJOIN.bt χ (FANJOIN.T cs χ st y) = lft χ 1 (FANJOIN.bt χ y) := fun y => by
    unfold FANJOIN.bt
    rw [FANJOIN.dd_T cs χ hM hst, show (1 : ℤ) = 0 + 1 by norm_num, FANFLIP.lft_succ, FANFLIP.lft_zero, map_neg]
    show -ρ (χ.prod false) (ρ (χ.prod false * χ.prod true) (dd χ y)) = _
    rw [mulA, mulA, c0c0, c0c0]
  induction m using Int.induction_on with
  | zero => rw [FANJOIN.shf_zero, FANFLIP.lft_zero]
  | succ n ih => rw [FANJOIN.shf_succ cs χ hst, hT, ih, ← FANTWO.lft_add, add_comm]
  | pred n ih =>
    have h := hT (FANJOIN.shf χ st (-n - 1) x)
    rw [← FANJOIN.shf_succ cs χ hst, sub_add_cancel, ih] at h
    have h2 := congrArg (lft χ (-1)) h
    rw [← FANTWO.lft_add, ← FANTWO.lft_add, show (-1 : ℤ) + 1 = 0 by norm_num, FANFLIP.lft_zero] at h2
    rw [← h2]; congr 1; ring

include hM hω in
/-- a place is a lift of its label -/
theorem place_lab {st : B → B} (hst : FANJOIN.IsStar cs st) {x : ℤ × B} (hx : Pl χ x) :
    FANJOIN.lab χ st x ∈ aPos cs ∧ x.1 = time χ (FANJOIN.lab χ st x) (FANJOIN.num χ x) ∧
      dd χ x = ρ (χ.prod false) (lft χ (FANJOIN.num χ x) (FANJOIN.lab χ st x)) := by
  have hr := FANJOIN.rep_range cs χ (st := st) x
  have h1 := ((FANPLACE.roots B W M cs hM χ ω hω st hst (FANJOIN.bt χ) (fun _ => rfl)).2.1 _ (FANJOIN.pl_shf cs χ hM hst hx (-FANJOIN.num χ x)) hr.1 hr.2).1
  refine ⟨FANJOIN.lab_mem cs χ hM hω hst hx, ?_, ?_⟩
  · unfold time FANJOIN.lab
    rw [h1]; unfold FANJOIN.shf; simp only; ring
  · unfold FANJOIN.lab
    rw [bt_shf cs χ hM hst, ← FANTWO.lft_add, add_neg_cancel, FANFLIP.lft_zero]
    unfold FANJOIN.bt; rw [c0c0]

variable {s : ℤ} {A C : Finset (ℤ × B)}

include hM hω in
/-- a set of `n` compatible places is the set of the lifts in the window of the labels of a cluster -/
theorem labels (hC : Fam χ ω s C) (hn : C.card = Fintype.card B) : ∃ a, Lists χ a ∧ ∀ x, x ∈ C ↔ (Lif χ a x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1) := by
  classical
  obtain ⟨st, hst⟩ := ex_st cs
  have hm : ∀ x ∈ C, FANJOIN.lab χ st x ∈ aPos cs := fun x hx => FANJOIN.lab_mem cs χ hM hω hst (hC.1 x hx).1
  have key : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → y.1 ≤ x.1 → FANJOIN.lab χ st x ≠ FANJOIN.lab χ st y ∧ Compat χ (FANJOIN.lab χ st x) (FANJOIN.lab χ st y) := fun x hx y hy hne hle => by
    have h := FANJOIN.compat_lab cs χ hM hω hst (hC.1 x hx).1 (hC.1 y hy).1 hne (by omega) (by have h1 := (hC.1 x hx).2.2; have h2 := (hC.1 y hy).2.1; omega)
    exact ⟨h.1, h.2.2 (hC.2 x hx y hy hne hle)⟩
  have hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → FANJOIN.lab χ st x ≠ FANJOIN.lab χ st y ∧ Compat χ (FANJOIN.lab χ st x) (FANJOIN.lab χ st y) := fun x hx y hy hne => by
    rcases le_total y.1 x.1 with h | h
    · exact key x hx y hy hne h
    · obtain ⟨h1, h2⟩ := key y hy x hx hne.symm h
      exact ⟨h1.symm, ((FANJOIN.compat_props cs χ hM).2 _ (hm y hy) _ (hm x hx)).1 h2⟩
  have hinj : Set.InjOn (FANJOIN.lab χ st) (C : Set (ℤ × B)) := fun x hx y hy e => by by_contra hne; exact (hcl x hx y hy hne).1 e
  have hD : IsCluster χ (C.image (FANJOIN.lab χ st)) := by
    refine (F76.OneSheet.isCluster_iff cs χ _).2 ⟨(F44.Bridge.mem_gammaC_iff χ _).2 ⟨fun v hv => ?_, fun v hv w hw hne => ?_⟩, by rw [Finset.card_image_of_injOn hinj, hn]⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv; exact hm x hx
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
      exact (hcl x hx y hy fun e => hne (by rw [e])).2
  obtain ⟨a, ha, hi⟩ := FANCHAR.exists_list cs χ hD
  refine ⟨a, ha, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨p1, p2, p3⟩ := place_lab cs χ hM hω hst (hC.1 x hx).1
    have h1 : FANJOIN.lab χ st x ∈ Finset.univ.image a := by rw [hi]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨i, -, e⟩ := Finset.mem_image.1 h1
    exact ⟨⟨(hC.1 x hx).1, i, FANJOIN.num χ x, by rw [e]; exact p2, by rw [e]; exact p3⟩, (hC.1 x hx).2.1, (hC.1 x hx).2.2⟩
  · rintro ⟨⟨hp, i, m, h1, h2⟩, h3, h4⟩
    have h5 : a i ∈ C.image (FANJOIN.lab χ st) := by rw [← hi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h5
    obtain ⟨p1, p2, p3⟩ := place_lab cs χ hM hω hst (hC.1 y hy).1
    rw [e] at p2 p3
    have hmy : m = FANJOIN.num χ y := FANTWO.time_inj cs χ (v := a i) (s := s) (by rw [← h1]; exact h3) (by rw [← h1]; exact h4)
      (by rw [← p2]; exact (hC.1 y hy).2.1) (by rw [← p2]; exact (hC.1 y hy).2.2)
    have hxy : x = y := by
      refine place_eq cs χ (by rw [h1, p2, hmy]) ?_
      have h6 : dd χ x = dd χ y := by rw [h2, p3, hmy]
      rw [dd_rt, dd_rt] at h6
      exact F16.Glue.geometricRepresentation_apply_injective cs _ h6
    rw [hxy]; exact hy

end Bridge

end LASTLETTER
