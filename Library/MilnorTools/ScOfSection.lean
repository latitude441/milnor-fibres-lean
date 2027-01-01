/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.IsCoord
public import Library.MilnorTools.RegSmulIff
public import Mathlib

@[expose] public section

/-!
# A criterion for simple connectedness, and a space of stability conditions

HAND PROOF. (1) `Ch.uniq`: in an ordered set with elementary steps and a transport in a groupoid along each step, assume that two steps from one element can be completed to chains with the same transport. Then two chains with the same ends have the same transport, by induction on the size of the finite interval between the ends. `one_family`: so all transports
come from one family `c(U, V)`.
(2) `sc_of_section`: let each point `x` of a path connected space have a class `c_x` of paths from a base point to `x`, and let the classes near `x` differ from `c_x` by short paths only. Along a path the classes are then the ones that the path carries, because the interval is connected. For a loop this says that the loop is
trivial, so the space is simply connected. `sc_of_sys` gets such classes from (1).
(3) For stability conditions the charts belong to the hearts, and a chart is a section over a convex set of charges (`sect`, `sect_cont`, `seg_ex`). Each chart has a base point, the condition with all charges `1` (`corner`). The transport of a step is a path that crosses from one chart to the chart of the tilt (`cross`, `TT`, `TT_step`). `key` says which charts
contain a given condition. `stab_sc` puts this into `sc_of_sys`.

FIDELITY. This is a support file. It states no printed result of the paper. `stab_sc` and `stabSC` are conditional: the facts on hearts, tilts and charts that the argument needs are named hypotheses of the statements (`S1`, `S4b`, `S5` and the others in the signatures), and this file does not prove them.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace SIMPLY

open CategoryTheory Topology Set

universe u v w

section Conf

/-- An ordered set `N` with elementary steps `cov U A` (down) and, for `A` in "the interval of `U`" (`itv U A`), a transport `T U A : ob U ⟶ ob A` in a groupoid. -/
structure Sys (N : Type u) [PartialOrder N] (G : Type v) [Groupoid.{w} G] where
  ob : N → G
  cov : N → N → Prop
  itv : N → N → Prop
  T : ∀ U A, itv U A → (ob U ⟶ ob A)
  cov_lt : ∀ {U A}, cov U A → A < U
  cov_itv : ∀ {U A}, cov U A → itv U A
  itv_le : ∀ {U A}, itv U A → A ≤ U
  itv_refl : ∀ U, itv U U
  itv_mid : ∀ {U V A}, itv U A → A ≤ V → V ≤ U → itv U V
  T_refl : ∀ U, T U U (itv_refl U) = 𝟙 _
  /-- the transports agree on a step inside an interval -/
  T_step : ∀ {U A A'} (h : itv U A) (h' : itv U A') (c : cov A A'), T U A' h' = T U A h ≫ T A A' (cov_itv c)
  chain : ∀ {U A}, A ≤ U → Relation.ReflTransGen cov U A
  /-- two steps from `U` have a greatest lower bound, and it is in the interval of `U` -/
  meet : ∀ {U V W}, cov U V → cov U W → ∃ Z, itv U Z ∧ Z ≤ V ∧ Z ≤ W ∧ ∀ m, m ≤ V → m ≤ W → m ≤ Z
  dir : ∀ U V : N, ∃ m, m ≤ U ∧ m ≤ V
  fin : ∀ m U : N, {V | m ≤ V ∧ V ≤ U}.Finite

namespace Sys

variable {N : Type u} [PartialOrder N] {G : Type v} [Groupoid.{w} G] (S : Sys N G)

/-- the transports along the chains of steps -/
inductive Ch : ∀ U A : N, (S.ob U ⟶ S.ob A) → Prop
  | refl (U) : Ch U U (𝟙 _)
  | step {U V A t} (h : S.cov U V) : Ch V A t → Ch U A (S.T U V (S.cov_itv h) ≫ t)

variable {S}

theorem Ch.le {U A t} (h : S.Ch U A t) : A ≤ U := by
  induction h with
  | refl => exact le_rfl
  | step h _ ih => exact ih.trans (S.cov_lt h).le

theorem Ch.trans {U V A s t} (h : S.Ch U V s) (h' : S.Ch V A t) : S.Ch U A (s ≫ t) := by
  induction h with
  | refl => simpa using h'
  | step h _ ih => simpa using Ch.step h (ih h')

theorem Ch.ex {U A : N} (h : A ≤ U) : ∃ t, S.Ch U A t := by
  have h1 := S.chain h
  clear h
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_, .refl _⟩
  | head h' h'' ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨_, .step h' ht⟩

/-- inside the interval of `U` a chain gives the transport of the interval -/
theorem Ch.itv {V A t} (h : S.Ch V A t) : ∀ {U} (hV : S.itv U V) (hA : S.itv U A), S.T U A hA = S.T U V hV ≫ t := by
  induction h with
  | refl => intro U hV hA; simp
  | step h h' ih =>
    intro U hV hA
    have h1 := S.itv_mid hA h'.le ((S.cov_lt h).le.trans (S.itv_le hV))
    rw [ih h1 hA, S.T_step hV h1 h, Category.assoc]

/-- **the confluence argument**: all chains from `U` to `m` have one transport -/
theorem Ch.uniq (m : N) {U : N} {s t : S.ob U ⟶ S.ob m} (hs : S.Ch U m s) (ht : S.Ch U m t) : s = t := by
  have key : ∀ n : ℕ, ∀ U, (S.fin m U).toFinset.card ≤ n → ∀ s t : S.ob U ⟶ S.ob m, S.Ch U m s → S.Ch U m t → s = t := by
    intro n
    induction n with
    | zero =>
      intro U hU s t hs ht
      have h1 : m ∈ (S.fin m U).toFinset := by simp [hs.le]
      simp only [Nat.le_zero, Finset.card_eq_zero] at hU
      simp [hU] at h1
    | succ n ih =>
      intro U hU s t hs ht
      have sm : ∀ {V}, S.cov U V → m ≤ V → (S.fin m V).toFinset.card ≤ n := by
        intro V hV hm
        have h1 : (S.fin m V).toFinset ⊂ (S.fin m U).toFinset := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨U, by simpa using hm.trans (S.cov_lt hV).le, ?_⟩
            simpa using fun _ => (S.cov_lt hV).not_ge
          · intro W hW
            simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hW ⊢
            exact ⟨hW.1, hW.2.trans (S.cov_lt hV).le⟩
        have := Finset.card_lt_card h1
        omega
      cases hs with
      | refl =>
        cases ht with
        | refl => rfl
        | step h h' => exact absurd (S.cov_lt h) h'.le.not_gt
      | step h1 h1' =>
        rename_i V s
        cases ht with
        | refl => exact absurd (S.cov_lt h1) h1'.le.not_gt
        | step h2 h2' =>
          rename_i W t
          obtain ⟨Z, hZ, hZV, hZW, hZm⟩ := S.meet h1 h2
          obtain ⟨r, hr⟩ := Ch.ex (S := S) (hZm m h1'.le h2'.le)
          obtain ⟨a, ha⟩ := Ch.ex (S := S) hZV
          obtain ⟨b, hb⟩ := Ch.ex (S := S) hZW
          rw [ih V (sm h1 h1'.le) _ _ h1' (ha.trans hr), ih W (sm h2 h2'.le) _ _ h2' (hb.trans hr), ← Category.assoc, ← Category.assoc,
            ← ha.itv (S.cov_itv h1) hZ, ← hb.itv (S.cov_itv h2) hZ]
  exact key _ U le_rfl s t hs ht

/-- the transport from `U` down to `m` -/
noncomputable def tr {U m : N} (h : m ≤ U) : S.ob U ⟶ S.ob m := (Ch.ex (S := S) h).choose

theorem tr_ch {U m : N} (h : m ≤ U) : S.Ch U m (tr (S := S) h) := (Ch.ex h).choose_spec

theorem tr_trans {U V m : N} (h : V ≤ U) (h' : m ≤ V) : tr (S := S) (h'.trans h) = tr h ≫ tr h' :=
  Ch.uniq m (tr_ch _) ((tr_ch h).trans (tr_ch h'))

/-- **THEOREM (one family).** The transports come from one family of maps `c U V`. -/
theorem one_family : ∃ c : ∀ U V : N, S.ob U ⟶ S.ob V, (∀ U V W, c U V ≫ c V W = c U W) ∧ ∀ U A (h : S.itv U A), c U A = S.T U A h := by
  classical
  let c : ∀ U V : N, S.ob U ⟶ S.ob V := fun U V => tr (S.dir U V).choose_spec.1 ≫ inv (tr (S.dir U V).choose_spec.2)
  have hc : ∀ U V m (h : m ≤ U) (h' : m ≤ V), c U V = tr (S := S) h ≫ inv (tr h') := by
    intro U V m h h'
    obtain ⟨l, h1, h2⟩ := S.dir m (S.dir U V).choose
    have e1 := tr_trans (S := S) h h1
    have e2 := tr_trans (S := S) h' h1
    have e3 := tr_trans (S := S) (S.dir U V).choose_spec.1 h2
    have e4 := tr_trans (S := S) (S.dir U V).choose_spec.2 h2
    have e5 : tr (S := S) (S.dir U V).choose_spec.1 = tr (h1.trans h) ≫ inv (tr h2) := by rw [eq_comm, IsIso.comp_inv_eq]; exact e3
    have e6 : tr (S := S) (S.dir U V).choose_spec.2 = tr (h1.trans h') ≫ inv (tr h2) := by rw [eq_comm, IsIso.comp_inv_eq]; exact e4
    simp only [c]
    rw [e5, e6, e1, e2]
    simp
  refine ⟨c, fun U V W => ?_, fun U A h => ?_⟩
  · obtain ⟨m, h1, h2⟩ := S.dir U V
    obtain ⟨l, h3, h4⟩ := S.dir m W
    rw [hc U V l (h3.trans h1) (h3.trans h2), hc V W l (h3.trans h2) h4, hc U W l (h3.trans h1) h4]
    simp
  · have h1 : tr (S := S) (le_refl A) = 𝟙 _ := Ch.uniq A (tr_ch _) (.refl A)
    rw [hc U A A (S.itv_le h) le_rfl, h1, (tr_ch (S := S) (S.itv_le h)).itv (S.itv_refl U) h, S.T_refl]
    simp

end Sys

end Conf

section Top

variable {X : Type u} [TopologicalSpace X]

/-- the classes of the paths from `x` to `y` up to homotopy with fixed ends: a map of the fundamental groupoid -/
abbrev PQ (x y : X) : Type u := FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y

/-- the class of a path -/
def pc {x y : X} (p : Path x y) : PQ x y := Path.Homotopic.Quotient.mk p

theorem pc_eq {x y : X} {p q : Path x y} : pc p = pc q ↔ p.Homotopic q := Path.Homotopic.Quotient.eq

theorem pc_trans {x y z : X} (p : Path x y) (q : Path y z) : pc (p.trans q) = pc p ≫ pc q := rfl

theorem pc_surj {x y : X} (c : PQ x y) : ∃ p : Path x y, pc p = c := Path.Homotopic.Quotient.mk_surjective c

/-- **THEOREM (section lemma).** Let `c x` be a class of paths from `x₀` to `x`, for each `x`. If each `x` has a neighbourhood `V` such that `c y = c x · [p]` for each path `p` in `V` from `x` to a point `y`,
then `X` is simply connected. -/
theorem sc_of_section (x₀ : X) (c : ∀ x, PQ x₀ x) (h : ∀ x, ∃ V ∈ 𝓝 x, ∀ y, ∀ p : Path x y, range p ⊆ V → c y = c x ≫ pc p) : SimplyConnectedSpace X := by
  have key : ∀ {x y : X} (γ : Path x y), c y = c x ≫ pc γ := by
    intro x y γ
    let f : unitInterval → PQ x₀ (γ 0) := fun t => c (γ t) ≫ inv (pc (γ.subpath 0 t))
    have hloc : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      obtain ⟨V, hV, hc⟩ := h (γ t)
      have h1 : ∀ᶠ s in 𝓝 t, ∀ r ∈ uIcc t s, γ r ∈ V := by
        have h2 : γ ⁻¹' V ∈ 𝓝 t := γ.continuous.continuousAt hV
        obtain ⟨δ, hδ, hJ⟩ := Metric.mem_nhds_iff.1 h2
        filter_upwards [Metric.ball_mem_nhds t hδ] with s hs r hr
        refine hJ ?_
        have h3 : (r : ℝ) ∈ uIcc (t : ℝ) s := by
          rcases le_total t s with e | e
          · rw [uIcc_of_le e] at hr; rw [uIcc_of_le (by exact_mod_cast e)]; exact ⟨hr.1, hr.2⟩
          · rw [uIcc_of_ge e] at hr; rw [uIcc_of_ge (by exact_mod_cast e)]; exact ⟨hr.1, hr.2⟩
        have h4 := Real.dist_left_le_of_mem_uIcc h3
        rw [Metric.mem_ball, dist_comm] at hs ⊢
        exact lt_of_le_of_lt h4 hs
      filter_upwards [h1] with s hs
      have h3 : pc (γ.subpath 0 s) = pc (γ.subpath 0 t) ≫ pc (γ.subpath t s) := by
        rw [← pc_trans, pc_eq]
        exact ⟨(Path.Homotopy.subpathTransSubpath γ 0 t s).symm⟩
      have h4 := hc (γ s) (γ.subpath t s) (by rw [Path.range_subpath]; rintro _ ⟨r, hr, rfl⟩; exact hs r hr)
      simp only [f]
      rw [h3, h4]
      simp
    have h1 : f 0 = f 1 := hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
    have h2 : c (γ 1) = c (γ 0) ≫ pc (γ.subpath 0 1) := by
      have h3 : pc (γ.subpath 0 0) = 𝟙 _ := by rw [Path.subpath_self]; rfl
      simp only [f, h3] at h1
      rw [← cancel_mono (inv (pc (γ.subpath 0 1)))]
      rw [← h1]
      simp
    have h4 : ∀ (x' y' : X) (hx : x' = x) (hy : y' = y) (q : Path x' y'), (∀ t, q t = γ t) → c y' = c x' ≫ pc q → c y = c x ≫ pc γ := by
      rintro x' y' rfl rfl q hq e
      have : q = γ := by ext t; exact hq t
      rwa [this] at e
    refine h4 _ _ γ.source γ.target (γ.subpath 0 1) (fun t => ?_) h2
    rw [Path.subpath_zero_one]; rfl
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨⟨⟨x₀⟩, fun x y => ?_⟩, fun {x y} p q => ?_⟩
  · obtain ⟨p, -⟩ := pc_surj (c x)
    obtain ⟨q, -⟩ := pc_surj (c y)
    exact ⟨p.symm.trans q⟩
  · rw [← pc_eq, ← cancel_epi (c x), ← key p, ← key q]

end Top

section Both

variable {X : Type u} [TopologicalSpace X] {N : Type v} [PartialOrder N]

/-- **THEOREM (Part 1).** `X` has pieces, labelled by `lab : X → N`, with base points `pt U`; `g x` is a class of paths from the base point of the piece of `x` to `x`. The transports of `S` are classes of paths between the base points.
If near each `x` a path `p` from `x` to `y` moves `g x` to the transport of the interval followed by `g y`, then `X` is simply connected. -/
theorem sc_of_sys (S : Sys N (FundamentalGroupoid X)) (lab : X → N) (g : ∀ x, S.ob (lab x) ⟶ FundamentalGroupoid.mk x) [Nonempty X]
    (h : ∀ x, ∃ V ∈ 𝓝 x, ∀ y, ∀ p : Path x y, range p ⊆ V → ∃ hi : S.itv (lab x) (lab y), g x ≫ pc p = S.T _ _ hi ≫ g y) : SimplyConnectedSpace X := by
  obtain ⟨c, h1, h2⟩ := S.one_family
  obtain ⟨z⟩ := ‹Nonempty X›
  refine sc_of_section (S.ob (lab z)).as (fun x => c (lab z) (lab x) ≫ g x) fun x => ?_
  obtain ⟨V, hV, h3⟩ := h x
  refine ⟨V, hV, fun y p hp => ?_⟩
  obtain ⟨hi, e⟩ := h3 y p hp
  have e' : (c (lab z) (lab x) ≫ g x) ≫ pc p = c (lab z) (lab y) ≫ g y := by
    rw [Category.assoc, e, ← h2 _ _ hi, ← Category.assoc, h1]
  exact e'.symm

end Both

end SIMPLY

namespace SIMPLY

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated VIII10C.CatStab SMCD

open CLCHART (Hhalf)

open scoped ZeroObject

theorem mem_H {z : ℂ} : z ∈ Hhalf ↔ 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re) := by
  unfold CLCHART.Hhalf
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    rw [Complex.arg_nonneg_iff] at h1
    rcases h1.lt_or_eq with h | h
    · exact .inl h
    · refine .inr ⟨h.symm, ?_⟩
      by_contra h3
      rcases (not_lt.1 h3).lt_or_eq with h4 | h4
      · exact h2.ne (Complex.arg_eq_pi_iff.2 ⟨h4, h.symm⟩)
      · exact h0 (Complex.ext h4 h.symm)
  · rintro (h | ⟨h1, h2⟩)
    · refine ⟨fun e => by simp [e] at h, Complex.arg_nonneg_iff.2 h.le, lt_of_le_of_ne (Complex.arg_le_pi z) fun e => ?_⟩
      exact h.ne' (Complex.arg_eq_pi_iff.1 e).2
    · refine ⟨fun e => by simp [e] at h2, Complex.arg_nonneg_iff.2 h1.ge, lt_of_le_of_ne (Complex.arg_le_pi z) fun e => ?_⟩
      exact absurd (Complex.arg_eq_pi_iff.1 e).1 h2.not_gt

theorem H_add {z w : ℂ} (hz : z ∈ Hhalf) (hw : w ∈ Hhalf) : z + w ∈ Hhalf := by
  rw [mem_H] at *
  simp only [Complex.add_im, Complex.add_re]
  rcases hz with h | ⟨h, h'⟩ <;> rcases hw with g | ⟨g, g'⟩
  · exact .inl (by linarith)
  · exact .inl (by linarith)
  · exact .inl (by linarith)
  · exact .inr ⟨by linarith, by linarith⟩

theorem H_smul {z : ℂ} (hz : z ∈ Hhalf) {r : ℝ} (hr : 0 < r) : (r : ℂ) * z ∈ Hhalf := by
  rw [mem_H] at *
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  rcases hz with h | ⟨h, h'⟩
  · exact .inl (by positivity)
  · exact .inr ⟨by rw [h, mul_zero], by positivity⟩

theorem H_neg {z : ℂ} (hz : z ∈ Hhalf) (hz' : -z ∈ Hhalf) : False := by
  rw [mem_H] at *
  simp only [Complex.neg_im, Complex.neg_re] at hz'
  rcases hz with h | ⟨h, h'⟩ <;> rcases hz' with g | ⟨g, g'⟩ <;> linarith

/-- the half-open sector of the arguments in `[-πα, π(1-α))` -/
def Sec (α : ℝ) : Set ℂ := {z | Complex.exp (Real.pi * α * Complex.I) * z ∈ Hhalf}

theorem Sec_zero : Sec 0 = Hhalf := by ext z; simp [Sec]

theorem Sec_add {α : ℝ} {z w : ℂ} (hz : z ∈ Sec α) (hw : w ∈ Sec α) : z + w ∈ Sec α := by
  show _ * (z + w) ∈ Hhalf; rw [mul_add]; exact H_add hz hw

theorem Sec_smul {α : ℝ} {z : ℂ} (hz : z ∈ Sec α) {r : ℝ} (hr : 0 < r) : (r : ℂ) * z ∈ Sec α := by
  show _ * (_ * z) ∈ Hhalf; rw [mul_left_comm]; exact H_smul hz hr

theorem Sec_neg {α : ℝ} {z : ℂ} (hz : z ∈ Sec α) (hz' : -z ∈ Sec α) : False := by
  refine H_neg hz ?_
  have : _ * (-z) ∈ Hhalf := hz'
  rwa [mul_neg] at this

theorem Sec_polar {α φ m : ℝ} (hm : 0 < m) (h1 : -α ≤ φ) (h2 : φ < 1 - α) : (m : ℂ) * Complex.exp (Real.pi * φ * Complex.I) ∈ Sec α := by
  show _ * _ ∈ Hhalf
  rw [mul_left_comm, ← Complex.exp_add]
  refine H_smul ?_ hm
  have e : (Real.pi : ℂ) * α * Complex.I + Real.pi * φ * Complex.I = ((Real.pi * (φ + α) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, mem_H, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  rcases (show 0 ≤ φ + α by linarith).lt_or_eq with h | h
  · exact .inl (Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) (by nlinarith [Real.pi_pos]))
  · rw [← h]; simp

theorem Sec_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {r : ℝ} (hr : 0 < r) : (r : ℂ) ∈ Sec α := by
  have := Sec_polar (α := α) (φ := 0) hr (by linarith) (by linarith)
  simpa using this

universe v u w

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type w} {σ τ : Cond C}

/-- `σ` is in the chart of the collection `X` of width `α`: `Up X 0` is the class of the phases `≥ -α`. For `α = 0`: `U_σ = Up X 0`. -/
def Chart (X : B → C) (α : ℝ) (σ : Cond C) : Prop := ∀ E, Up X 0 E ↔ Ph σ (Set.Ici (-α)) E

theorem chart_uc {X : B → C} : Chart X 0 σ ↔ ∀ E, Uc σ E ↔ Up X 0 E := by
  unfold Chart
  simp only [neg_zero, uc_iff]
  exact ⟨fun h E => (h E).symm, fun h E => (h E).symm⟩

theorem ph_shift_iff {s t : ℝ} (n : ℤ) (h : s + n = t) {E : C} : Ph σ (Set.Ici t) (E⟦n⟧) ↔ Ph σ (Set.Ici s) E := by
  constructor
  · intro hE
    have h1 := Ph.shift (J := Set.Ici s) (-n) (fun a ha => by have := Set.mem_Ici.1 ha; rw [Set.mem_Ici]; push_cast; linarith) hE
    exact ExtCl.iso h1 ((sh0 E).symm ≪≫ (shc E (by ring)).symm)
  · exact Ph.shift n fun a ha => by have := Set.mem_Ici.1 ha; rw [Set.mem_Ici]; linarith

theorem Chart.up {X : B → C} {α : ℝ} (h : Chart X α σ) (n : ℤ) (E : C) : Up X n E ↔ Ph σ (Set.Ici (n - α)) E := by
  have h1 : Up X 0 (E⟦-n⟧) ↔ Up X n E := up_shift (-n) (by ring)
  have h2 : Ph σ (Set.Ici (-α)) (E⟦-n⟧) ↔ Ph σ (Set.Ici (n - α)) E := ph_shift_iff (-n) (by push_cast; ring)
  rw [← h1, h, h2]

theorem ph_ge {s t s' : ℝ} {E : C} (h : Ph σ (Set.Ico s t) E) (hs : s' ≤ s) : Ph σ (Set.Ici s') E := Ph.mono (I := Set.Ico s t) (J := Set.Ici s') (fun _ ha => hs.trans ha.1) h

theorem ph_lt {s t t' : ℝ} {E : C} (h : Ph σ (Set.Ico s t) E) (ht : t ≤ t') : Ph σ (Set.Iio t') E := Ph.mono (I := Set.Ico s t) (J := Set.Iio t') (fun _ ha => lt_of_lt_of_le ha.2 ht) h

theorem ph_hz {s : ℝ} {E F : C} (h : Ph σ (Set.Ici s) E) (h' : Ph σ (Set.Iio s) F) : HZ E F := Ph.hz (fun a ha b hb => lt_of_lt_of_le hb ha) h h'

/-- phases `≥ s` and `< t` -/
theorem ph_Ico {s t : ℝ} {E : C} (h1 : Ph σ (Set.Ici s) E) (h2 : ∀ F, Ph σ (Set.Ici t) F → HZ F E) : Ph σ (Set.Ico s t) E := by
  obtain ⟨l, hl⟩ := σ.hn E
  exact hn_ph hl fun p hp => ⟨hn_ge hl s (fun F hF => Ph.hz (fun a ha b hb => lt_of_lt_of_le hb ha) h1 hF) p hp, hn_lt hl t h2 p hp⟩

theorem ph_Ico' {s t : ℝ} {E : C} (h1 : Ph σ (Set.Ici s) E) (h2 : Ph σ (Set.Iio t) E) : Ph σ (Set.Ico s t) E :=
  ph_Ico h1 fun F hF => Ph.hz (fun a ha b hb => lt_of_lt_of_le hb ha) hF h2

/-- the charge of an object with phases in `[-α, 1-α)` -/
theorem ph_sec {α : ℝ} {E : C} (h : Ph σ (Set.Ico (-α) (1 - α)) E) : IsZero E ∨ σ.Z E ∈ Sec α := by
  refine ExtCl.ind (R := fun E => IsZero E ∨ σ.Z E ∈ Sec α) (fun _ => .inl) ?_ ?_ h
  · rintro E ⟨φ, hφ, hE⟩
    by_cases h0 : IsZero E
    · exact .inl h0
    · obtain ⟨m, hm, e⟩ := σ.charge hE h0
      exact .inr (by rw [e]; exact Sec_polar hm hφ.1 hφ.2)
  · rintro A E D t (hA | hA) (hD | hD)
    · obtain ⟨e⟩ := t.iso₁₂ hD
      exact .inl (hA.of_iso e.symm)
    · exact .inr (by rw [Addv.tri σ.add t, Addv.zero σ.add hA, zero_add]; exact hD)
    · exact .inr (by rw [Addv.tri σ.add t, Addv.zero σ.add hD, add_zero]; exact hA)
    · exact .inr (by rw [Addv.tri σ.add t]; exact Sec_add hA hD)

theorem hrt_sec {X : B → C} {α : ℝ} (hz : ∀ i, σ.Z (X i) ∈ Sec α) {E : C} (h : Hrt X E) : IsZero E ∨ σ.Z E ∈ Sec α := by
  refine ExtCl.ind (R := fun E => IsZero E ∨ σ.Z E ∈ Sec α) (fun _ => .inl) ?_ ?_ h
  · rintro E ⟨i, ⟨e⟩⟩
    exact .inr (by rw [Addv.iso σ.add e]; exact hz i)
  · rintro A E D t (hA | hA) (hD | hD)
    · obtain ⟨e⟩ := t.iso₁₂ hD
      exact .inl (hA.of_iso e.symm)
    · exact .inr (by rw [Addv.tri σ.add t, Addv.zero σ.add hA, zero_add]; exact hD)
    · exact .inr (by rw [Addv.tri σ.add t, Addv.zero σ.add hD, add_zero]; exact hA)
    · exact .inr (by rw [Addv.tri σ.add t]; exact Sec_add hA hD)

/-- the truncation of an object at the phase `s` -/
theorem ph_dec [IsTriangulated C] (s : ℝ) (E : C) : ∃ P Q, Tri P E Q ∧ Ph σ (Set.Ici s) P ∧ Ph σ (Set.Iio s) Q := by
  obtain ⟨l, hl⟩ := σ.hn E
  induction hl with
  | nil h => exact ⟨0, 0, tri_zero_right ((isZero_zero C).iso h) (isZero_zero C), .zero (isZero_zero C), .zero (isZero_zero C)⟩
  | @snoc E' E A l φ f g h h1 H hA hA0 hl ih =>
    have t : Tri E' E A := ⟨f, g, h, H⟩
    by_cases hφ : s ≤ φ
    · exact ⟨E, 0, tri_zero_right (Iso.refl _) (isZero_zero C), .tri t (hn_ph h1 fun p hp => hφ.trans (hl p hp).le) (.base ⟨φ, hφ, hA⟩), .zero (isZero_zero C)⟩
    · obtain ⟨P, Q, t1, hP, hQ⟩ := ih
      obtain ⟨F, t2, t3⟩ := t.assocR t1
      exact ⟨P, F, t2, hP, .tri t3 hQ (.base ⟨φ, not_le.1 hφ, hA⟩)⟩

section Lin

variable [Linear ℂ C] [IsTriangulated C] {X Y A : B → C} {α β : ℝ}

theorem Chart.hrt (hX : SMC X) (h : Chart X α σ) (E : C) : Hrt X E ↔ Ph σ (Set.Ico (-α) (1 - α)) E := by
  rw [hX.hrt_iff']
  constructor
  · rintro ⟨h1, h2⟩
    refine ph_Ico ((h E).1 h1) fun F hF => ?_
    have h3 := (h.up 1 F).2 (by push_cast; exact hF)
    exact hX.hzUL le_rfl h3 h2
  · intro h1
    refine ⟨(h E).2 (ph_ge h1 le_rfl), (hX.m1b' 1 E).2 fun i n hn => ?_⟩
    have h2 : Ph σ (Set.Ici (1 - α)) ((X i)⟦n⟧) := by
      have h3 : Up X 1 ((X i)⟦n⟧) := up_iff.2 (Wn.gen i (Set.mem_Ici.2 hn))
      have := (h.up 1 _).1 h3
      push_cast at this; exact this
    exact ph_hz h2 (ph_lt h1 le_rfl)

theorem Chart.sec (hX : SMC X) (h : Chart X α σ) (i : B) : σ.Z (X i) ∈ Sec α :=
  (ph_sec ((h.hrt hX _).1 (hrt_gen X i))).resolve_left (hX.nz i)

/-- a member of a simple-minded collection has no proper subobject in the heart -/
theorem simple (hX : SMC X) {i : B} {P Q : C} (t : Tri P (X i) Q) (hP : Hrt X P) (hQ : Hrt X Q) : IsZero P ∨ IsZero Q := by
  obtain ⟨f, g, h, H⟩ := t
  rw [hX.hrt_iff'] at hP hQ
  by_cases hf : f = 0
  · left
    have H1 := rot_of_distTriang _ H
    have t1 : Tri (P⟦(1:ℤ)⟧) Q (X i) := tri_swap H1 (by simp [hf])
    have h1 : Up X 1 (P⟦(1:ℤ)⟧) := (up_shift 1 (by norm_num)).2 hP.1
    have h2 : Up X 2 (P⟦(1:ℤ)⟧⟦(1:ℤ)⟧) := (up_shift 1 (by norm_num)).2 h1
    exact (isZero_shift 1).1 (t1.zero₁ (hX.hzUL le_rfl h1 hQ.2) (hX.hzUL (by norm_num) h2 (lo_gen X i)))
  · right
    obtain ⟨L, a, b, H1⟩ := tri_cocone f
    have h1 := hX.cocone_up i hP.1 f hf H1
    have H2 := rot_of_distTriang _ H1
    have e := isoTriangleOfIso₁₂ _ _ H H2 (Iso.refl _) (Iso.refl _) ((Category.comp_id f).trans (Category.id_comp f).symm)
    have h2 : Up X 1 (L⟦(1:ℤ)⟧) := (up_shift 1 (by norm_num)).2 h1
    exact hX.zeroUL le_rfl (h2.iso (Triangle.π₃.mapIso e)) hQ.2

/-- the member `X i` lies on one side of each phase `s` -/
theorem side (hX : SMC X) (h : Chart X α σ) (i : B) (s : ℝ) (h1 : -α ≤ s) (h2 : s ≤ 1 - α) : Ph σ (Set.Ici s) (X i) ∨ Ph σ (Set.Iio s) (X i) := by
  obtain ⟨P, Q, t, hP, hQ⟩ := ph_dec (σ := σ) s (X i)
  have hi := (h.hrt hX _).1 (hrt_gen X i)
  have hP' : Ph σ (Set.Ico (-α) (1 - α)) P := ph_Ico (hP.mono (Set.Ici_subset_Ici.2 h1)) fun F hF => t.inv.hzR
    (Ph.hz (J := Set.Iio (s - 1)) (fun a ha b hb => by have := Set.mem_Ici.1 ha; have := Set.mem_Iio.1 hb; linarith) hF
      (Ph.shift (-1) (fun a ha => by have := Set.mem_Iio.1 ha; rw [Set.mem_Iio]; push_cast; linarith) hQ))
    (ph_hz hF (ph_lt hi le_rfl))
  have hQ' : Ph σ (Set.Ico (-α) (1 - α)) Q := ph_Ico' (.tri t.rot (ph_ge hi le_rfl)
    (Ph.shift 1 (fun a ha => by have := Set.mem_Ici.1 ha; rw [Set.mem_Ici]; push_cast; linarith) hP)) (hQ.mono (Set.Iio_subset_Iio h2))
  rcases simple hX t ((h.hrt hX _).2 hP') ((h.hrt hX _).2 hQ') with h0 | h0
  · obtain ⟨e⟩ := t.iso₂₃ h0
    exact .inr (ExtCl.iso hQ e)
  · obtain ⟨e⟩ := t.iso₁₂ h0
    exact .inl (ExtCl.iso hP e.symm)

/-- **change of the width**: if the charges are in the sector of `β`, the chart of width `α` is a chart of width `β` at `σ` -/
theorem Chart.width (hX : SMC X) (h : Chart X α σ) (ha : 0 ≤ α) (ha' : α < 1) (hb : 0 ≤ β) (hb' : β < 1) (hz : ∀ i, σ.Z (X i) ∈ Sec β) : Chart X β σ := by
  have hi := fun i => (h.hrt hX _).1 (hrt_gen X i)
  have k1 : ∀ i, Ph σ (Set.Ici (-β)) (X i) := fun i => by
    rcases le_total β α with hab | hab
    · rcases side hX h i (-β) (by linarith) (by linarith) with h1 | h1
      · exact h1
      · exfalso
        have h2 : Ph σ (Set.Ico (-β) (1 - β)) ((X i)⟦(1:ℤ)⟧) := Ph.shift (I := Set.Ico (-α) (-β)) 1 (fun a ha => by
          have := ha.1; have := ha.2; constructor <;> push_cast <;> linarith) (ph_Ico' (ph_ge (hi i) le_rfl) h1)
        rcases ph_sec h2 with h3 | h3
        · exact hX.nz i ((isZero_shift 1).1 h3)
        · rw [Addv.sh σ.add] at h3; exact Sec_neg (hz i) h3
    · exact ph_ge (hi i) (by linarith)
  have k2 : ∀ i, Ph σ (Set.Iio (1 - β)) (X i) := fun i => by
    rcases le_total β α with hab | hab
    · exact ph_lt (hi i) (by linarith)
    · rcases side hX h i (1 - β) (by linarith) (by linarith) with h1 | h1
      · exfalso
        have h2 : Ph σ (Set.Ico (-β) (1 - β)) ((X i)⟦(-1:ℤ)⟧) := Ph.shift (I := Set.Ico (1 - β) (1 - α)) (-1) (fun a ha => by
          have := ha.1; have := ha.2; constructor <;> push_cast <;> linarith) (ph_Ico' h1 (ph_lt (hi i) le_rfl))
        rcases ph_sec h2 with h3 | h3
        · exact hX.nz i ((isZero_shift (-1)).1 h3)
        · have e := Addv.sh σ.add ((X i)⟦(-1:ℤ)⟧)
          rw [Addv.iso σ.add (shc (X i) (by norm_num : (-1:ℤ) + 1 = 0) ≪≫ sh0 (X i))] at e
          exact Sec_neg h3 (by rw [← e]; exact hz i)
      · exact h1
  intro E
  constructor
  · refine IsExtCl.up_le (isExtCl_extCl _) fun i n hn => Ph.shift n (fun a ha => ?_) (k1 i)
    have h6 : (0:ℝ) ≤ n := by exact_mod_cast hn
    have := Set.mem_Ici.1 ha
    rw [Set.mem_Ici]; linarith
  · intro hE
    refine (hX.m1b 0 E).2 fun i n hn => Ph.hz (I := Set.Ici (-β)) (J := Set.Iio (-β)) (fun a ha b hb => lt_of_lt_of_le hb ha) hE (Ph.shift n (fun a ha => ?_) (k2 i))
    have h6 : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have := Set.mem_Iio.1 ha
    rw [Set.mem_Iio]; linarith

/-- **KEY LEMMA.** Let `A` be a collection in the interval of `Y`, and let `σ` be in a chart of `Y`. If all charges `Z(A i)` are in the half plane `Hhalf`, then `U_σ = Up A 0`. -/
theorem key (hY : SMC Y) (hA : SMC A) (hI : Itv Y A) (h : Chart Y α σ) (ha : 0 ≤ α) (ha' : α < 1) (hz : ∀ i, σ.Z (A i) ∈ Hhalf) : Chart A 0 σ := by
  have hz' : ∀ i, σ.Z (A i) ∈ Sec 0 := by rw [Sec_zero]; exact hz
  have u1 : ∀ {n : ℤ} {E : C}, Up A n E → Up Y n E := fun {n E} hE => by
    have h1 : Up A 0 (E⟦-n⟧) := (up_shift (-n) (by ring)).2 hE
    exact (up_shift (-n) (by ring)).1 (hI.2 _ h1)
  have k1 : ∀ i, Ph σ (Set.Ici 0) (A i) := fun i => by
    rcases m5a (C := C) (B := B) Y A hY hA hI i with hp | ⟨F, hF, ⟨e⟩⟩
    · obtain ⟨P, Q, t, hP, hQ⟩ := ph_dec (σ := σ) 0 (A i)
      have hP1 : Up Y 1 (P⟦(1:ℤ)⟧) := (up_shift 1 (by norm_num)).2 ((h _).2 (hP.mono (Set.Ici_subset_Ici.2 (by linarith))))
      have hQ1 : Ph σ (Set.Ici (-α)) Q := .tri t.rot (ph_ge ((h.hrt hY _).1 hp) le_rfl) ((h _).1 (Up.mono (by norm_num) hP1))
      have hQ2 : Hrt Y Q := (h.hrt hY _).2 (ph_Ico' hQ1 (hQ.mono (Set.Iio_subset_Iio (by linarith))))
      have hQ3 : Hrt A Q := by
        rw [hA.hrt_iff']
        refine ⟨.tri t.rot (up_gen A i) (hI.1 _ hP1), (hA.m1b' 1 Q).2 fun j n hn => ?_⟩
        exact hY.hzUL le_rfl (u1 (up_iff.2 (Wn.gen j (Set.mem_Ici.2 hn)))) (hY.hrt_iff'.1 hQ2).2
      have hQ0 : IsZero Q := by
        by_contra h0
        have h1 := (hrt_sec hz' hQ3).resolve_left h0
        have h2 : Ph σ (Set.Ico (-0) (1 - 0)) (Q⟦(1:ℤ)⟧) := Ph.shift (I := Set.Ico (-α) 0) 1 (fun a ha => by
          have := ha.1; have := ha.2; constructor <;> push_cast <;> linarith) (ph_Ico' hQ1 hQ)
        have h3 := (ph_sec h2).resolve_left fun h => h0 ((isZero_shift 1).1 h)
        rw [Addv.sh σ.add] at h3
        exact Sec_neg h1 h3
      obtain ⟨e⟩ := t.iso₁₂ hQ0
      exact ExtCl.iso hP e.symm
    · refine ExtCl.iso (Ph.shift 1 (fun a ha => ?_) ((h.hrt hY _).1 hF)) e
      have := ha.1
      rw [Set.mem_Ici]; push_cast; linarith
  have k2 : ∀ i, Ph σ (Set.Iio 1) (A i) := fun i => by
    rcases m5a (C := C) (B := B) Y A hY hA hI i with hp | ⟨F, hF, ⟨e⟩⟩
    · exact ph_lt ((h.hrt hY _).1 hp) (by linarith)
    · obtain ⟨P, Q, t, hP, hQ⟩ := ph_dec (σ := σ) 0 F
      have hF1 := (h.hrt hY _).1 hF
      have hP0 : Up Y 0 P := (h _).2 (hP.mono (Set.Ici_subset_Ici.2 (by linarith)))
      have hP1 : Up Y 1 (P⟦(1:ℤ)⟧) := (up_shift 1 (by norm_num)).2 hP0
      have hQ1 : Ph σ (Set.Ici (-α)) Q := .tri t.rot (ph_ge hF1 le_rfl) ((h _).1 (Up.mono (by norm_num) hP1))
      have hQ2 : Hrt Y Q := (h.hrt hY _).2 (ph_Ico' hQ1 (hQ.mono (Set.Iio_subset_Iio (by linarith))))
      have hP2 : Ph σ (Set.Ico 0 (1 - α)) P := ph_Ico hP fun G hG => t.inv.hzR
        (Ph.hz (J := Set.Iio (-1)) (fun a ha b hb => by have := Set.mem_Ici.1 ha; have := Set.mem_Iio.1 hb; linarith) hG
          (Ph.shift (-1) (fun a ha => by have := Set.mem_Iio.1 ha; rw [Set.mem_Iio]; push_cast; linarith) hQ))
        (ph_hz hG (ph_lt hF1 le_rfl))
      have hP3 : Hrt A (P⟦(1:ℤ)⟧) := by
        rw [hA.hrt_iff']
        refine ⟨hI.1 _ hP1, (hA.m1b' 1 _).2 fun j n hn => ?_⟩
        have hU : Up A 1 ((A j)⟦n⟧) := up_iff.2 (Wn.gen j (Set.mem_Ici.2 hn))
        have t1 := t.inv.shift 1
        refine t1.hzR ?_ ((hA.hzUL le_rfl hU (lo_gen A i)).isoR e.symm)
        exact hY.hzUL le_rfl (u1 hU) ((lo_shift 1 (by norm_num)).2 ((lo_shift (b := 0) (-1) (by norm_num)).2 (hY.hrt_iff'.1 hQ2).2))
      have hP4 : IsZero P := by
        by_contra h0
        have h1 := (hrt_sec hz' hP3).resolve_left fun h => h0 ((isZero_shift 1).1 h)
        rw [Addv.sh σ.add] at h1
        exact Sec_neg ((ph_sec (α := 0) (Ph.mono (J := Set.Ico (-0) (1 - 0)) (fun a ha => ⟨by have := ha.1; linarith, by have := ha.2; linarith⟩) hP2)).resolve_left h0) h1
      obtain ⟨e1⟩ := t.iso₂₃ hP4
      refine ExtCl.iso (Ph.shift 1 (fun a ha => ?_) (ExtCl.iso hQ e1)) e
      have := Set.mem_Iio.1 ha
      rw [Set.mem_Iio]; push_cast; linarith
  intro E
  rw [neg_zero]
  constructor
  · refine IsExtCl.up_le (isExtCl_extCl _) fun i n hn => Ph.shift n (fun a ha => ?_) (k1 i)
    have h6 : (0:ℝ) ≤ n := by exact_mod_cast hn
    have := Set.mem_Ici.1 ha
    rw [Set.mem_Ici]; linarith
  · intro hE
    refine (hA.m1b 0 E).2 fun i n hn => Ph.hz (I := Set.Ici 0) (J := Set.Iio 0) (fun a ha b hb => lt_of_lt_of_le hb ha) hE (Ph.shift n (fun a ha => ?_) (k2 i))
    have h6 : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have := Set.mem_Iio.1 ha
    rw [Set.mem_Iio]; linarith

end Lin

end Gen

end SIMPLY

namespace SIMPLY

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated VIII10C.CatStab SMCD Topology

open CLCHART (Hhalf)

open scoped ZeroObject

universe v u w

section Pth

variable {X : Type u} [TopologicalSpace X]

/-- homotopy of two paths may be tested on paths with the same values -/
theorem pc_of_vals {a b x y : X} {p p' : Path a b} {q q' : Path x y} (h : p.Homotopic p') (hq : ∀ t, q t = p t) (hq' : ∀ t, q' t = p' t) : pc q = pc q' := by
  have h0 : x = a := by have := hq 0; simpa using this
  have h1 : y = b := by have := hq 1; simpa using this
  subst h0 h1
  rw [show q = p from Path.ext (funext hq), show q' = p' from Path.ext (funext hq'), pc_eq]
  exact h

/-- a function that is continuous along two paths is continuous along the path made from them -/
theorem cont_trans {x y z : X} (p : Path x y) (q : Path y z) (f : X → ℂ) (hp : Continuous fun t => f (p t)) (hq : Continuous fun t => f (q t)) : Continuous fun t => f ((p.trans q) t) := by
  let P : Path (f x) (f y) := ⟨⟨_, hp⟩, by simp, by simp⟩
  let Q : Path (f y) (f z) := ⟨⟨_, hq⟩, by simp, by simp⟩
  have : (fun t => f ((p.trans q) t)) = P.trans Q := by
    funext t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  rw [this]; exact (P.trans Q).continuous

end Pth

theorem Sec_seg {α : ℝ} {z w : ℂ} (hz : z ∈ Sec α) (hw : w ∈ Sec α) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 - t : ℂ) * z + t * w ∈ Sec α := by
  rcases h0.lt_or_eq with h | h
  · rcases h1.lt_or_eq with h' | h'
    · have := Sec_add (Sec_smul hz (sub_pos.2 h')) (Sec_smul hw h)
      push_cast at this; exact this
    · subst h'; simpa using hw
  · subst h; simpa using hz

/-- the charges `z` in the sector of `α` -/
def KK (B : Type w) (α : ℝ) : Set (B → ℂ) := {z | ∀ i, z i ∈ Sec α}

theorem KK_convex (B : Type w) (α : ℝ) : Convex ℝ (KK B α) := by
  intro x hx y hy a b ha hb hab i
  have e : (a • x + b • y) i = (1 - b : ℂ) * x i + b * y i := by
    have : a = 1 - b := by linarith
    subst this
    simp [Complex.real_smul]
  rw [e]
  exact Sec_seg (hx i) (hy i) hb (by linarith)

theorem KK_one (B : Type w) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) : (fun _ : B => (1 : ℂ)) ∈ KK B α := fun _ => by
  simpa using Sec_one h0 h1 one_pos

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type w} {σ τ : Cond C}

theorem rot_ph (α s : ℝ) (E : C) : Ph (rotC α σ) (Set.Ici s) E ↔ Ph σ (Set.Ici (s + α)) E := by
  constructor
  · exact ExtCl.bind fun F ⟨φ, h1, h2⟩ => .base ⟨φ + α, by have := Set.mem_Ici.1 h1; rw [Set.mem_Ici]; linarith, h2⟩
  · exact ExtCl.bind fun F ⟨φ, h1, h2⟩ => .base ⟨φ - α, by have := Set.mem_Ici.1 h1; rw [Set.mem_Ici]; linarith, by
      show σ.P (φ - α + α) F; rw [sub_add_cancel]; exact h2⟩

theorem cond_ext (hZ : ∀ E, σ.Z E = τ.Z E) (hP : ∀ φ E, σ.P φ E ↔ τ.P φ E) : σ = τ := by
  cases σ; cases τ
  have h1 := funext hZ
  have h2 := funext fun φ => funext fun E => propext (hP φ E)
  dsimp only at h1 h2
  subst h1 h2; rfl

theorem rotC_inj (α : ℝ) (h : rotC α σ = rotC α τ) : σ = τ := by
  refine cond_ext (fun E => ?_) fun φ E => ?_
  · have h1 : (rotC α σ).Z E = (rotC α τ).Z E := by rw [h]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h1
  · have h1 : (rotC α σ).P (φ - α) E ↔ (rotC α τ).P (φ - α) E := by rw [h]
    have h2 : σ.P (φ - α + α) E ↔ τ.P (φ - α + α) E := h1
    rwa [sub_add_cancel] at h2

theorem hw_iff {a : ℝ} {E : C} : SKEL.Hw σ a E ↔ Ph σ (Set.Ico a (a + 1)) E := by
  constructor
  · rintro ⟨l, hl, h⟩
    exact hn_ph hl h
  · intro h
    obtain ⟨l, hl⟩ := σ.hn E
    exact ⟨l, hl, fun p hp => ⟨hn_ge hl a (fun F hF => ph_hz (ph_ge h le_rfl) hF) p hp, hn_lt hl (a + 1) (fun F hF => ph_hz hF (ph_lt h le_rfl)) p hp⟩⟩

variable [Linear ℂ C] [IsTriangulated C] [Finite B] {X Y A : B → C} {α β : ℝ}

theorem chart_iff_hw (hX : SMC X) : Chart X α σ ↔ ∀ E, Hrt X E ↔ SKEL.Hw σ (-α) E := by
  have e : Set.Ico (-α) (-α + 1) = Set.Ico (-α) (1 - α) := by rw [show -α + 1 = 1 - α by ring]
  simp only [hw_iff, e]
  refine ⟨fun h => h.hrt hX, fun h E => ?_⟩
  have hi := fun i => (h _).1 (hrt_gen X i)
  constructor
  · refine IsExtCl.up_le (isExtCl_extCl _) fun i n hn => Ph.shift n (fun a ha => ?_) (ph_ge (hi i) le_rfl)
    have h6 : (0:ℝ) ≤ n := by exact_mod_cast hn
    have := Set.mem_Ici.1 ha
    rw [Set.mem_Ici]; linarith
  · intro hE
    refine (hX.m1b 0 E).2 fun i n hn => ph_hz hE (Ph.shift n (fun a ha => ?_) (ph_lt (hi i) le_rfl))
    have h6 : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have := Set.mem_Iio.1 ha
    rw [Set.mem_Iio]; linarith

/-- the coefficients of the class of `E` in the classes of the members of `X` -/
theorem coef (b : Module.Basis B ℤ (K0 C)) (hX : SMC X) : ∃ n : C → B → ℤ, (∀ {G : Type} [AddCommGroup G] (ξ : C → G), Addv ξ → ∀ E, ∀ [Fintype B], ξ E = ∑ i, n E i • ξ (X i)) ∧
    ∀ i, Addv fun E => n E i := by
  obtain ⟨b', hb'⟩ := m1d (C := C) (B := B) b X hX
  refine ⟨fun E => b'.repr (cls E), fun {G} _ ξ hξ E _ => ?_, fun i T hT => ?_⟩
  · let L : K0 C →+ G := QuotientAddGroup.lift (SMCD.Rel C) (FreeAbelianGroup.lift ξ) (by
      unfold SMCD.Rel
      rw [AddSubgroup.closure_le]
      rintro _ ⟨t, ht, rfl⟩
      simp [hξ t ht])
    have hL : ∀ F, L (cls F) = ξ F := fun F => by
      show QuotientAddGroup.lift _ _ _ (QuotientAddGroup.mk _) = _
      rw [QuotientAddGroup.lift_mk]; simp
    rw [← hL E]
    conv_lhs => rw [← b'.sum_repr (cls E)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hb', hL]
  · have h := cls_add T hT
    simp only [h, map_add, Finsupp.add_apply]

/-- an additive real function with given values on the members of `X` -/
theorem addv_ex (b : Module.Basis B ℤ (K0 C)) (hX : SMC X) (r : B → ℝ) : ∃ ξ : C → ℝ, Addv ξ ∧ ∀ i, ξ (X i) = r i := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨b', hb'⟩ := m1d (C := C) (B := B) b X hX
  refine ⟨fun E => ∑ j, (b'.repr (cls E) j : ℝ) * r j, fun T hT => ?_, fun i => ?_⟩
  · simp only [cls_add T hT, map_add, Finsupp.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  · show ∑ j, (b'.repr (cls (X i)) j : ℝ) * r j = r i
    rw [← hb' i]
    simp [Finsupp.single_apply]

/-- two additive functions with the same values on `X` are equal -/
theorem addv_eq (b : Module.Basis B ℤ (K0 C)) (hX : SMC X) {G : Type} [AddCommGroup G] {ξ ζ : C → G} (h1 : Addv ξ) (h2 : Addv ζ) (h : ∀ i, ξ (X i) = ζ (X i)) (E : C) : ξ E = ζ E := by
  have := Fintype.ofFinite B
  obtain ⟨n, hn, -⟩ := coef b hX
  rw [hn ξ h1 E, hn ζ h2 E]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

variable (b : Module.Basis B ℤ (K0 C)) (h1 : SKEL.S1 C B)

include b h1

theorem sec_ex (hX : SMC X) {z : B → ℂ} (hz : z ∈ KK B α) : ∃ σ : Cond C, Chart X α σ ∧ ∀ i, σ.Z (X i) = z i := by
  obtain ⟨σ₀, ⟨h2, h3⟩, -⟩ := h1 b X hX (fun i => Complex.exp (Real.pi * α * Complex.I) * z i) hz
  refine ⟨rotC α σ₀, fun E => ?_, fun i => ?_⟩
  · rw [rot_ph, neg_add_cancel, ← uc_iff, h3]
  · show Complex.exp _ * σ₀.Z (X i) = z i
    rw [h2, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

theorem chart_uniq (hX : SMC X) (hσ : Chart X α σ) (hτ : Chart X α τ) (h : ∀ i, σ.Z (X i) = τ.Z (X i)) : σ = τ := by
  refine rotC_inj (-α) ((h1 b X hX (fun i => Complex.exp (Real.pi * α * Complex.I) * σ.Z (X i)) fun i => hσ.sec hX i).unique ?_ ?_)
  · refine ⟨fun i => ?_, fun E => ?_⟩
    · show Complex.exp _ * _ = _
      push_cast; congr 2; ring
    · rw [uc_iff, rot_ph, zero_add, hσ]
  · refine ⟨fun i => ?_, fun E => ?_⟩
    · show Complex.exp _ * _ = _
      rw [h]; push_cast; congr 2; ring
    · rw [uc_iff, rot_ph, zero_add, hτ]

/-- the section of the chart: the stability condition with given charges -/
noncomputable def sect (hX : SMC X) (α : ℝ) (z : KK B α) : Cond C := (sec_ex b h1 hX z.2).choose

theorem sect_chart (hX : SMC X) (z : KK B α) : Chart X α (sect b h1 hX α z) := (sec_ex b h1 hX z.2).choose_spec.1

theorem sect_Z (hX : SMC X) (z : KK B α) (i : B) : (sect b h1 hX α z).Z (X i) = z.1 i := (sec_ex b h1 hX z.2).choose_spec.2 i

theorem sect_eq (hX : SMC X) (hσ : Chart X α σ) (z : KK B α) (h : ∀ i, z.1 i = σ.Z (X i)) : sect b h1 hX α z = σ :=
  chart_uniq b h1 hX (sect_chart b h1 hX z) hσ fun i => by rw [sect_Z, h]

variable (h4 : SKEL.S4b C B)

include h4

theorem sect_cont (hX : SMC X) : Continuous (sect b h1 hX α) := by
  have := Fintype.ofFinite B
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨ε, hε, h5⟩ := hU _ hz
  obtain ⟨δ, hδ, h6⟩ := h4 X hX (-α) _ ((chart_iff_hw hX).1 (sect_chart b h1 hX z)) ε hε
  filter_upwards [Metric.ball_mem_nhds z hδ] with y hy
  refine h5 _ (h6 _ ((chart_iff_hw hX).1 (sect_chart b h1 hX y)) fun i => ?_)
  rw [sect_Z, sect_Z, ← dist_eq_norm]
  exact lt_of_le_of_lt (dist_le_pi_dist y.1 z.1 i) hy

/-- a path in the chart of `X` of width `α` along which the charges of `X` are continuous -/
structure InCh (X : B → C) (α : ℝ) {x y : Cond C} (q : Path x y) : Prop where
  chart : ∀ t, Chart X α (q t)
  cont : ∀ i, Continuous fun t => (q t).Z (X i)

omit [Finite B] [Linear ℂ C] [IsTriangulated C] b h1 h4 in
theorem InCh.trans {x y z : Cond C} {p : Path x y} {q : Path y z} (hp : InCh X α p) (hq : InCh X α q) : InCh X α (p.trans q) where
  chart t := by rw [Path.trans_apply]; split_ifs; exacts [hp.chart _, hq.chart _]
  cont i := cont_trans p q (fun s => s.Z (X i)) (hp.cont i) (hq.cont i)

/-- two paths in one chart with the same ends are homotopic -/
theorem hom_eq (hX : SMC X) {x y : Cond C} {p q : Path x y} (hp : InCh X α p) (hq : InCh X α q) : pc p = pc q := by
  let K : Set (B → ℂ) := KK B α
  have hx : (fun i => x.Z (X i)) ∈ K := fun i => by have := (hp.chart 0).sec hX i; simpa using this
  have hy : (fun i => y.Z (X i)) ∈ K := fun i => by have := (hp.chart 1).sec hX i; simpa using this
  have : ContractibleSpace K := (KK_convex B α).contractibleSpace ⟨_, hx⟩
  let lift : ∀ r : Path x y, InCh X α r → Path (⟨_, hx⟩ : K) ⟨_, hy⟩ := fun r hr =>
    { toFun := fun t => ⟨fun i => (r t).Z (X i), fun i => (hr.chart t).sec hX i⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi hr.cont) _
      source' := by simp
      target' := by simp }
  have hh := (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map ⟨sect b h1 hX α, sect_cont b h1 h4 hX⟩
  exact pc_of_vals hh (fun t => (sect_eq b h1 hX (hp.chart t) _ fun i => rfl).symm) fun t => (sect_eq b h1 hX (hq.chart t) _ fun i => rfl).symm

/-- a continuous curve of charges gives a path in the chart -/
theorem path_ex (hX : SMC X) {x y : Cond C} (hx : Chart X α x) (hy : Chart X α y) (ζ : unitInterval → B → ℂ) (hζ : Continuous ζ) (hK : ∀ t, ζ t ∈ KK B α)
    (h0 : ∀ i, ζ 0 i = x.Z (X i)) (h2 : ∀ i, ζ 1 i = y.Z (X i)) : ∃ q : Path x y, InCh X α q ∧ ∀ t i, (q t).Z (X i) = ζ t i := by
  refine ⟨⟨⟨fun t => sect b h1 hX α ⟨ζ t, hK t⟩, (sect_cont b h1 h4 hX).comp (hζ.subtype_mk _)⟩, sect_eq b h1 hX hx _ h0, sect_eq b h1 hX hy _ h2⟩, ⟨fun t => sect_chart b h1 hX _, fun i => ?_⟩, fun t i => sect_Z b h1 hX _ i⟩
  exact ((continuous_apply i).comp hζ).congr fun t => (sect_Z b h1 hX ⟨ζ t, hK t⟩ i).symm

/-- the segment between two points of a chart; ALL charges are affine along it -/
theorem seg_ex (hX : SMC X) {x y : Cond C} (hx : Chart X α x) (hy : Chart X α y) :
    ∃ q : Path x y, InCh X α q ∧ ∀ (t : unitInterval) E, (q t).Z E = (1 - (t : ℝ) : ℂ) * x.Z E + ((t : ℝ) : ℂ) * y.Z E := by
  obtain ⟨q, hq, h⟩ := path_ex b h1 h4 hX hx hy (fun t i => (1 - (t : ℝ) : ℂ) * x.Z (X i) + ((t : ℝ) : ℂ) * y.Z (X i)) (by fun_prop)
    (fun t i => Sec_seg (hx.sec hX i) (hy.sec hX i) t.2.1 t.2.2) (by simp) (by simp)
  refine ⟨q, hq, fun t => addv_eq b hX (q t).add (fun T hT => ?_) (h t)⟩
  rw [x.add T hT, y.add T hT]; ring

/-- the charges of all objects are continuous along a path in a chart -/
theorem InCh.all (hX : SMC X) {x y : Cond C} {q : Path x y} (hq : InCh X α q) (E : C) : Continuous fun t => (q t).Z E := by
  have := Fintype.ofFinite B
  obtain ⟨n, hn, -⟩ := coef b hX
  have e : (fun t => (q t).Z E) = fun t => ∑ i, n E i • (q t).Z (X i) := funext fun t => hn _ (q t).add E
  rw [e]
  exact continuous_finsetSum _ fun i _ => (hq.cont i).const_smul _

end Gen

end SIMPLY

namespace SIMPLY

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated VIII10C.CatStab SMCD Topology

open CLCHART (Hhalf)

open scoped ZeroObject

universe v u w

theorem Sec_near {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : Sec α ∈ 𝓝 (1 : ℂ) := by
  have hc : Continuous fun z : ℂ => (Complex.exp (Real.pi * α * Complex.I) * z).im := by fun_prop
  have h2 : 0 < (Complex.exp (Real.pi * α * Complex.I) * 1).im := by
    rw [mul_one, show (Real.pi : ℂ) * α * Complex.I = ((Real.pi * α : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) (by nlinarith [Real.pi_pos])
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h2)] with z hz
  exact mem_H.2 (.inl hz)

theorem Sec_half {z : ℂ} (h : 0 < z.re) : z ∈ Sec (1 / 2) := by
  show _ * z ∈ Hhalf
  have e : (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I := by push_cast; ring
  rw [e, Complex.exp_pi_div_two_mul_I, mem_H]
  left; simpa using h

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type w} [Linear ℂ C] [IsTriangulated C] [Finite B] {X Y A A' : B → C} {α β : ℝ}

variable (b : Module.Basis B ℤ (K0 C)) (h1 : SKEL.S1 C B)

include b in
/-- a charge that is `c + iξ` on `Y` is `c + iξ` on all objects -/
theorem charge_of (hY : SMC Y) {c ξ : C → ℝ} (hc : Addv c) (hξ : Addv ξ) {σ : Cond C} (h : ∀ i, σ.Z (Y i) = (c (Y i) : ℂ) + ξ (Y i) * Complex.I) (E : C) : σ.Z E = (c E : ℂ) + ξ E * Complex.I :=
  addv_eq b hY σ.add (ζ := fun E => (c E : ℂ) + ξ E * Complex.I) (fun T hT => by show (_ : ℂ) = _; dsimp only; rw [hc T hT, hξ T hT]; push_cast; ring) h E

omit [IsTriangulated C] [Finite B] in
theorem Chart.congr (h : ∀ E, Up X 0 E ↔ Up Y 0 E) {σ : Cond C} : Chart X α σ ↔ Chart Y α σ := forall_congr' fun E => by rw [h E]

include b h1

theorem corner_ex (hX : SMC X) : ∃ σ : Cond C, Chart X 0 σ ∧ ∀ i, σ.Z (X i) = 1 := sec_ex b h1 hX (KK_one B le_rfl one_pos)

/-- the base point of the piece of `X`: all charges are 1 -/
noncomputable def corner (hX : SMC X) : Cond C := (corner_ex b h1 hX).choose

theorem corner_Z (hX : SMC X) (i : B) : (corner b h1 hX).Z (X i) = 1 := (corner_ex b h1 hX).choose_spec.2 i

theorem corner_chart (hX : SMC X) (h0 : 0 ≤ α) (h2 : α < 1) : Chart X α (corner b h1 hX) :=
  (corner_ex b h1 hX).choose_spec.1.width hX le_rfl one_pos h0 h2 fun i => by
    have e : (corner b h1 hX).Z (X i) = 1 := corner_Z b h1 hX i
    rw [e]; exact KK_one B h0 h2 i

variable (h4 : SKEL.S4b C B)

include h4

theorem g_ex (hX : SMC X) {x : Cond C} (h : ∃ α, 0 ≤ α ∧ α < 1 ∧ Chart X α x) :
    ∃ c : PQ (corner b h1 hX) x, ∀ β, 0 ≤ β → β < 1 → Chart X β x → ∃ q : Path (corner b h1 hX) x, InCh X β q ∧ pc q = c := by
  obtain ⟨α, h0, h2, h3⟩ := h
  obtain ⟨q, hq, h5⟩ := seg_ex b h1 h4 hX (corner_chart b h1 hX h0 h2) h3
  refine ⟨pc q, fun β hb hb' h6 => ⟨q, ⟨fun t => (hq.chart t).width hX h0 h2 hb hb' fun i => ?_, hq.cont⟩, rfl⟩⟩
  rw [h5]
  exact Sec_seg ((corner_chart b h1 hX hb hb').sec hX i) (h6.sec hX i) t.2.1 t.2.2

/-- the class of the paths from the base point of `X` to `x` inside a chart of `X` (any width) -/
noncomputable def gc (hX : SMC X) (x : Cond C) (h : ∃ α, 0 ≤ α ∧ α < 1 ∧ Chart X α x) : PQ (corner b h1 hX) x := (g_ex b h1 h4 hX h).choose

theorem gc_path (hX : SMC X) {x y : Cond C} (hx : ∃ α, 0 ≤ α ∧ α < 1 ∧ Chart X α x) (hy : ∃ α, 0 ≤ α ∧ α < 1 ∧ Chart X α y) (h0 : 0 ≤ α) (h2 : α < 1) {p : Path x y} (hp : InCh X α p) :
    gc b h1 h4 hX x hx ≫ pc p = gc b h1 h4 hX y hy := by
  obtain ⟨q, hq, e⟩ := (g_ex b h1 h4 hX hx).choose_spec α h0 h2 (by simpa using hp.chart 0)
  obtain ⟨r, hr, e'⟩ := (g_ex b h1 h4 hX hy).choose_spec α h0 h2 (by simpa using hp.chart 1)
  unfold gc
  rw [← e, ← e', ← pc_trans]
  exact hom_eq b h1 h4 hX (hq.trans hp) hr

/-- the transport through the point `x` -/
theorem tr_same (hY : SMC Y) (hA : SMC A) (hI : Itv Y A) (h0 : 0 ≤ α) (h2 : α < 1) {x y : Cond C} (hx : Chart Y α x) (hx' : Chart A 0 x) (hy : Chart Y α y) (hy' : Chart A 0 y) :
    gc b h1 h4 hY x ⟨α, h0, h2, hx⟩ ≫ inv (gc b h1 h4 hA x ⟨0, le_rfl, one_pos, hx'⟩) = gc b h1 h4 hY y ⟨α, h0, h2, hy⟩ ≫ inv (gc b h1 h4 hA y ⟨0, le_rfl, one_pos, hy'⟩) := by
  obtain ⟨q, hq, h5⟩ := seg_ex b h1 h4 hY hx hy
  have hq' : InCh A 0 q := ⟨fun t => key hY hA hI (hq.chart t) h0 h2 fun i => ?_, fun i => hq.all b h1 h4 hY (A i)⟩
  · rw [← gc_path b h1 h4 hY ⟨α, h0, h2, hx⟩ ⟨α, h0, h2, hy⟩ h0 h2 hq, ← gc_path b h1 h4 hA ⟨0, le_rfl, one_pos, hx'⟩ ⟨0, le_rfl, one_pos, hy'⟩ le_rfl one_pos hq']
    simp
  · rw [h5, ← Sec_zero]
    exact Sec_seg (hx'.sec hA i) (hy'.sec hA i) t.2.1 t.2.2

omit h4 in
/-- a point of the piece of `A` in two charts of `Y` -/
theorem pt_ex (hY : SMC Y) (hA : SMC A) (hI : Itv Y A) (h0 : 0 < α) (h2 : α < 1) (h0' : 0 < β) (h2' : β < 1) : ∃ y : Cond C, Chart Y α y ∧ Chart Y β y ∧ Chart A 0 y := by
  obtain ⟨c, hc, hc1⟩ := addv_ex b hY fun _ => 1
  obtain ⟨ξ, hξ, hξ1⟩ := addv_ex b hA fun _ => 1
  have near : ∀ {γ : ℝ}, 0 < γ → γ < 1 → ∀ᶠ δ : ℝ in 𝓝 0, ∀ i, (1 : ℂ) + ((δ * ξ (Y i) : ℝ) : ℂ) * Complex.I ∈ Sec γ := fun {γ} hg hg' => by
    rw [Filter.eventually_all]
    intro i
    have hcont : Continuous fun δ : ℝ => (1 : ℂ) + ((δ * ξ (Y i) : ℝ) : ℂ) * Complex.I := by fun_prop
    exact hcont.continuousAt.eventually_mem (by simpa using Sec_near hg hg')
  obtain ⟨δ, ⟨ha, hb⟩, hδ⟩ := (((near h0 h2).and (near h0' h2')).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))).exists
  obtain ⟨y, hy, hyZ⟩ := sec_ex b h1 hY (α := α) (z := fun i => (1 : ℂ) + ((δ * ξ (Y i) : ℝ) : ℂ) * Complex.I) ha
  refine ⟨y, hy, hy.width hY h0.le h2 h0'.le h2' fun i => by rw [hyZ]; exact hb i, key hY hA hI hy h0.le h2 fun i => ?_⟩
  have e := charge_of b hY hc (ξ := fun E => δ * ξ E) (fun T hT => by dsimp only; rw [hξ T hT]; ring) (σ := y) (fun i => by rw [hyZ, hc1]; simp) (A i)
  rw [e, mem_H]
  left
  simp [hξ1]
  exact hδ

theorem TT_ex (hY : SMC Y) (hA : SMC A) (hI : Itv Y A) : ∃ c : PQ (corner b h1 hY) (corner b h1 hA), ∀ (α : ℝ) (h0 : 0 < α) (h2 : α < 1) (x : Cond C) (hx : Chart Y α x) (hx' : Chart A 0 x),
    c = gc b h1 h4 hY x ⟨α, h0.le, h2, hx⟩ ≫ inv (gc b h1 h4 hA x ⟨0, le_rfl, one_pos, hx'⟩) := by
  obtain ⟨z, hz, -, hz'⟩ := pt_ex b h1 hY hA hI (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨gc b h1 h4 hY z ⟨1 / 2, by norm_num, by norm_num, hz⟩ ≫ inv (gc b h1 h4 hA z ⟨0, le_rfl, one_pos, hz'⟩), fun α h0 h2 x hx hx' => ?_⟩
  obtain ⟨y, hy, hy', hy''⟩ := pt_ex b h1 hY hA hI h0 h2 (β := 1 / 2) (by norm_num) (by norm_num)
  rw [tr_same b h1 h4 hY hA hI h0.le h2 hx hx' hy hy'']
  exact tr_same b h1 h4 hY hA hI (α := 1 / 2) (by norm_num) (by norm_num) hz hz' hy' hy''

/-- **the transport from `Y` to a collection `A` in the interval of `Y`** -/
noncomputable def TT (hY : SMC Y) (hA : SMC A) (hI : Itv Y A) : PQ (corner b h1 hY) (corner b h1 hA) := (TT_ex b h1 h4 hY hA hI).choose

/-- the transport can be read at each point of the piece of `A` in each chart of `Y` of positive width -/
theorem TT_eq (hY : SMC Y) (hA : SMC A) (hI : Itv Y A) (h0 : 0 < α) (h2 : α < 1) {x : Cond C} (hx : Chart Y α x) (hx' : Chart A 0 x) :
    TT b h1 h4 hY hA hI = gc b h1 h4 hY x ⟨α, h0.le, h2, hx⟩ ≫ inv (gc b h1 h4 hA x ⟨0, le_rfl, one_pos, hx'⟩) := (TT_ex b h1 h4 hY hA hI).choose_spec α h0 h2 x hx hx'

theorem TT_self (hY : SMC Y) (hI : Itv Y Y) : TT b h1 h4 hY hY hI = 𝟙 _ := by
  rw [TT_eq b h1 h4 hY hY hI (α := 1 / 2) (by norm_num) (by norm_num) (corner_chart b h1 hY (by norm_num) (by norm_num)) (corner_chart b h1 hY le_rfl one_pos)]
  simp

variable (h5 : SKEL.S5 C B)

include h5

omit h4 in
/-- near a point of the piece of `X` all points are in a chart of `X` of one positive width, and the charges are continuous -/
theorem near (hX : SMC X) {x : Cond C} (hx : Chart X 0 x) : ∃ ε, 0 < ε ∧ ε < 1 ∧ ∃ V : Set (Cond C), IsOpen V ∧ x ∈ V ∧ (∀ y ∈ V, Chart X ε y) ∧ ∀ i, ContinuousOn (fun y : Cond C => y.Z (X i)) V := by
  obtain ⟨ε, e, he, he', hs, hZ, hc⟩ := h5 b X hX x (chart_uc.1 hx)
  refine ⟨ε, he, he', e.source, e.open_source, hs, fun y hy => (chart_iff_hw hX).2 (hc y hy), fun i => ?_⟩
  exact ((continuous_apply i).comp_continuousOn e.continuousOn).congr fun y hy => (hZ y hy i).symm

/-- **the crossing path**: `A'` is a forward tilt of `A` at `k`, both in the interval of `Y`. There is a path in a chart of `Y` and in a chart of `A` from the piece of `A` to the piece of `A'`. -/
theorem cross {k : B} (hY : SMC Y) (hA : SMC A) (hA' : SMC A') (hI : Itv Y A) (hI' : Itv Y A') (hF : Fwd A k A') :
    ∃ (x y : Cond C) (p : Path x y) (ε : ℝ), 0 < ε ∧ ε < 1 ∧ InCh Y (1 / 2) p ∧ InCh A ε p ∧ Chart A 0 x ∧ Chart A' 0 y := by
  classical
  obtain ⟨c, hc, hc1⟩ := addv_ex b hY fun _ => 1
  obtain ⟨ξ, hξ, hξ1⟩ := addv_ex b hA fun i => if i = k then 0 else 1
  obtain ⟨κ, hκ, hκ1⟩ := addv_ex b hA fun i => if i = k then 1 else 0
  have hck : 0 < c (A k) := (hc.pos (fun i => by rw [hc1]; exact one_pos) (m5c Y A A' hY hA hI k hF hI')).resolve_left (hA.nz k)
  let ζ : ℝ → B → ℂ := fun θ i => (1 : ℂ) + ((ξ (Y i) - θ * κ (Y i) : ℝ) : ℂ) * Complex.I
  have hζ : ∀ θ, ζ θ ∈ KK B (1 / 2) := fun θ i => Sec_half (by simp [ζ])
  have hζc : Continuous ζ := by
    refine continuous_pi fun i => ?_
    show Continuous fun θ : ℝ => (1 : ℂ) + ((ξ (Y i) - θ * κ (Y i) : ℝ) : ℂ) * Complex.I
    fun_prop
  let lam : ℝ → Cond C := fun θ => sect b h1 hY (1 / 2) ⟨ζ θ, hζ θ⟩
  have hlam : Continuous lam := (sect_cont b h1 h4 hY).comp (hζc.subtype_mk _)
  have hZ : ∀ θ E, (lam θ).Z E = (c E : ℂ) + ((ξ E - θ * κ E : ℝ) : ℂ) * Complex.I := fun θ E =>
    charge_of b hY hc (ξ := fun E => ξ E - θ * κ E) (fun T hT => by dsimp only; rw [hξ T hT, hκ T hT]; ring) (fun i => by rw [sect_Z, hc1]; simp [ζ]) E
  have hch : ∀ θ, Chart Y (1 / 2) (lam θ) := fun θ => sect_chart b h1 hY _
  have hx : Chart A 0 (lam 0) := key hY hA hI (hch 0) (by norm_num) (by norm_num) fun i => by
    rw [hZ, mem_H]
    by_cases hi : i = k
    · subst hi; right; simp [hξ1, hck]
    · left; simp [hξ1, hi]
  obtain ⟨ε, he, he', V, hV, hxV, hVc, -⟩ := near b h1 h5 hA hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hV.preimage hlam) 0 hxV
  let θ : ℝ := min (δ / 2) (1 / 2)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hθ2 : θ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let p : Path (lam 0) (lam θ) := ⟨⟨fun t => lam ((t : ℝ) * θ), by fun_prop⟩, by simp, by simp⟩
  have hp : InCh Y (1 / 2) p := ⟨fun t => hch _, fun i => by
    show Continuous fun t : unitInterval => (lam ((t : ℝ) * θ)).Z (Y i)
    simp only [hZ]; fun_prop⟩
  refine ⟨_, _, p, ε, he, he', hp, ⟨fun t => hVc _ (hball ?_), fun i => hp.all b h1 h4 hY (A i)⟩, hx, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg t.2.1 hθ.le)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hθ.le t.2.2) hθ2
  · refine key hY hA' hI' (hch θ) (by norm_num) (by norm_num) fun i => ?_
    rw [hZ, mem_H]
    left
    have him : ∀ r s : ℝ, ((r : ℂ) + (s : ℂ) * Complex.I).im = s := fun r s => by simp
    rw [him]
    by_cases hi : i = k
    · subst hi
      obtain ⟨e⟩ := hF.1
      rw [hξ.iso e, hκ.iso e, hξ.sh, hκ.sh, hξ1, hκ1]
      simpa using hθ
    · rcases Fwd.tri hA hF hi with ⟨⟨e⟩⟩ | t
      · rw [hξ.iso e, hκ.iso e, hξ1, hκ1]; simp [hi]
      · rw [hξ.tri t, hκ.tri t, hξ1, hκ1, hξ1, hκ1]; simp [hi, hθ1]

/-- **the step inside an interval**: `T(Y,A') = T(Y,A) T(A,A')` -/
theorem TT_step {k : B} {A₁ A₁' : B → C} (hY : SMC Y) (hA : SMC A) (hA' : SMC A') (hA₁ : SMC A₁) (hA₁' : SMC A₁') (e : ∀ E, Up A 0 E ↔ Up A₁ 0 E) (e' : ∀ E, Up A' 0 E ↔ Up A₁' 0 E)
    (hI : Itv Y A) (hI' : Itv Y A') (hJ : Itv A A') (hF : Fwd A₁ k A₁') : TT b h1 h4 hY hA' hI' = TT b h1 h4 hY hA hI ≫ TT b h1 h4 hA hA' hJ := by
  obtain ⟨x, y, p, ε, h0, h2, hp, hp', hx, hy⟩ := cross b h1 h4 h5 hY hA₁ hA₁' ⟨fun E h => (e E).1 (hI.1 E h), fun E h => hI.2 E ((e E).2 h)⟩ ⟨fun E h => (e' E).1 (hI'.1 E h), fun E h => hI'.2 E ((e' E).2 h)⟩ hF
  have hpA : InCh A ε p := ⟨fun t => (Chart.congr e).2 (hp'.chart t), fun i => hp.all b h1 h4 hY (A i)⟩
  replace hx := (Chart.congr e).2 hx
  replace hy := (Chart.congr e').2 hy
  have hYx : Chart Y (1 / 2) x := by simpa using hp.chart 0
  have hYy : Chart Y (1 / 2) y := by simpa using hp.chart 1
  have hAy : Chart A ε y := by simpa using hpA.chart 1
  rw [TT_eq b h1 h4 hY hA' hI' (α := 1 / 2) (by norm_num) (by norm_num) hYy hy, TT_eq b h1 h4 hY hA hI (α := 1 / 2) (by norm_num) (by norm_num) hYx hx, TT_eq b h1 h4 hA hA' hJ h0 h2 hAy hy,
    ← gc_path b h1 h4 hY ⟨1 / 2, by norm_num, by norm_num, hYx⟩ ⟨1 / 2, by norm_num, by norm_num, hYy⟩ (by norm_num) (by norm_num) hp,
    ← gc_path b h1 h4 hA ⟨0, le_rfl, one_pos, hx⟩ ⟨ε, h0.le, h2, hAy⟩ h0.le h2 hpA]
  simp

end Gen

end SIMPLY

namespace SIMPLY

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated VIII10C.CatStab SMCD Topology

open CLCHART (Hhalf)

open scoped ZeroObject

universe v u w

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type w} [Linear ℂ C] [IsTriangulated C] [Finite B] {X Y Y' : B → C}

/-- the bounds: some shift of the class of `X` is in the class of `Y` -/
theorem bound (hX : SMC X) (hY : SMC Y) : ∃ m : ℤ, 0 ≤ m ∧ ∀ E, Up X m E → Up Y 0 E := by
  choose n hn using fun i => hY.gen (X i)
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => -n i).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun E => IsExtCl.up_le (isExtCl_up Y 0) fun i r hr => ?_⟩
  have h1 : -n i ≤ M := hM ⟨i, rfl⟩
  have h2 := (le_max_left M 0).trans hr
  exact Up.mono (by omega) ((up_shift r rfl).2 (hn i))

omit [IsTriangulated C] [Finite B] in
theorem fwd_le {k : B} (hX : SMC X) (h : Fwd X k Y) (E : C) (hE : Up Y 0 E) : Up X 0 E := (Fwd.up_sub hX h hE).1

omit [IsTriangulated C] [Finite B] in
theorem fwd_not_le {k : B} (hX : SMC X) (h : Fwd X k Y) : ¬ Up Y 0 (X k) := fun hE => hX.nz k (Fwd.up_sub hX h hE).2.self

omit [IsTriangulated C] [Finite B] in
theorem fwd_itv {k : B} (hX : SMC X) (h : Fwd X k Y) : Itv X Y :=
  ⟨fun E => IsExtCl.up_le (isExtCl_up Y 0) fun i r hr => Up.mono (by omega) ((up_shift r rfl).2 (Fwd.up_X hX h i)), fun E => fwd_le hX h E⟩

/-- a chain of forward tilts -/
abbrev Tlt : (B → C) → (B → C) → Prop := Relation.ReflTransGen fun Y Y' => ∃ k, Fwd Y k Y'

omit [IsTriangulated C] [Finite B] in
theorem tlt_rch {S : B → C} (h : Tlt X Y) (hX : Rch S X) : Rch S Y := by
  induction h with
  | refl => exact hX
  | tail _ h ih => obtain ⟨k, hk⟩ := h; exact .fwd ih hk

/-- the classes `Up Y 0` of the reachable collections -/
abbrev Cls (S : B → C) : Type u := {U : C → Prop // ∃ Y : B → C, Rch S Y ∧ U = Up Y 0}

/-- a collection of the class `U` -/
noncomputable def rp {S : B → C} (U : Cls S) : B → C := U.2.choose

omit [IsTriangulated C] [Finite B] in
theorem rp_rch {S : B → C} (U : Cls S) : Rch S (rp U) := U.2.choose_spec.1

omit [IsTriangulated C] [Finite B] in
theorem rp_up {S : B → C} (U : Cls S) : U.1 = Up (rp U) 0 := U.2.choose_spec.2

omit [IsTriangulated C] [Finite B] in
theorem rp_iff {S : B → C} (U : Cls S) (E : C) : U.1 E ↔ Up (rp U) 0 E := by rw [← rp_up]

/-- **GENERAL THEOREM.** `C` is a `ℂ`-linear triangulated category, `K_0(C)` is free on the finite set of labels `B`; the nodes S1, S4 (b), S5 hold. `S` is a collection such that
(`g2`) each reachable collection is simple-minded, (`g5a`) each extension class that is closed under the shift and lies between `Up Y m` and `Up Y 0` is reached from `Y` by forward tilts, (`g5b`) each stability condition has a reachable class,
(`g5c`) between two shifts of `S` there are finitely many reachable classes. Then the space of the stability conditions of `C` is simply connected. -/
theorem stab_sc (b : Module.Basis B ℤ (K0 C)) (h1 : SKEL.S1 C B) (h4 : SKEL.S4b C B) (h5 : SKEL.S5 C B) (S : B → C) (g2 : ∀ Y, Rch S Y → SMC Y)
    (g5a : ∀ Y, Rch S Y → ∀ m : ℤ, 0 ≤ m → ∀ U : C → Prop, IsExtCl U → (∀ E, U E → U (E⟦(1:ℤ)⟧)) → (∀ E, Up Y m E → U E) → (∀ E, U E → Up Y 0 E) → ∃ Z, Tlt Y Z ∧ ∀ E, U E ↔ Up Z 0 E)
    (g5b : ∀ σ : Cond C, ∃ Y, Rch S Y ∧ ∀ E, Uc σ E ↔ Up Y 0 E)
    (g5c : ∀ N : ℤ, {U : C → Prop | ∃ Y : B → C, Rch S Y ∧ U = Up Y 0 ∧ (∀ E, Up S N E → Up Y 0 E) ∧ ∀ E, Up Y 0 E → Up S (-N) E}.Finite) : SimplyConnectedSpace (Cond C) := by
  have hS : Rch S S := .base fun i => ⟨Iso.refl _⟩
  have sm : ∀ U : Cls S, SMC (rp U) := fun U => g2 _ (rp_rch U)
  have shc1 : ∀ (Y : B → C) (E : C), Up Y 0 E → Up Y 0 (E⟦(1:ℤ)⟧) := fun Y E h => Up.mono (by norm_num) ((up_shift 1 (zero_add 1)).2 h)
  let cov : Cls S → Cls S → Prop := fun U V => ∃ (Y Y' : B → C) (k : B), Rch S Y ∧ Fwd Y k Y' ∧ U.1 = Up Y 0 ∧ V.1 = Up Y' 0
  have chn : ∀ {Y Z : B → C} (h : Tlt Y Z) (U A : Cls S), Rch S Y → U.1 = Up Y 0 → A.1 = Up Z 0 → Relation.ReflTransGen cov U A := by
    intro Y Z h U
    induction h with
    | refl => intro A _ e e'; rw [show U = A from Subtype.ext (e.trans e'.symm)]
    | @tail Z Z' h h' ih =>
      intro A hY e e'
      obtain ⟨k, hk⟩ := h'
      have hZ := tlt_rch h hY
      exact (ih ⟨Up Z 0, Z, hZ, rfl⟩ hY e rfl).tail ⟨Z, Z', k, hZ, hk, rfl, e'⟩
  have glb : ∀ U V : Cls S, ∃ Z : Cls S, ∀ E, Z.1 E ↔ U.1 E ∧ V.1 E := by
    intro U V
    obtain ⟨m, hm, hb⟩ := bound (sm U) (sm V)
    obtain ⟨Z, hZ, e⟩ := g5a _ (rp_rch U) m hm (fun E => Up (rp U) 0 E ∧ Up (rp V) 0 E)
      (IsExtCl.of (fun E h => ⟨.zero h, .zero h⟩) fun A E D t h h' => ⟨.tri t h.1 h'.1, .tri t h.2 h'.2⟩)
      (fun E h => ⟨shc1 _ E h.1, shc1 _ E h.2⟩) (fun E h => ⟨Up.mono hm h, hb E h⟩) (fun E h => h.1)
    exact ⟨⟨Up Z 0, Z, tlt_rch hZ (rp_rch U), rfl⟩, fun E => by rw [rp_iff U, rp_iff V]; exact (e E).symm⟩
  have cl : ∀ {U V : Cls S}, cov U V → V < U := by
    rintro U V ⟨Y, Y', k, hY, hk, e, e'⟩
    refine lt_of_le_not_ge (fun E h => ?_) fun h => fwd_not_le (g2 Y hY) hk ?_
    · rw [e]; rw [e'] at h; exact fwd_le (g2 Y hY) hk E h
    · rw [← e']; exact h _ (by rw [e]; exact up_gen Y k)
  have ci : ∀ {U V : Cls S}, cov U V → Itv (rp U) (rp V) := by
    rintro U V ⟨Y, Y', k, hY, hk, e, e'⟩
    have hi := fwd_itv (g2 Y hY) hk
    refine ⟨fun E h => ?_, fun E h => ?_⟩
    · rw [← rp_iff V, e']
      refine hi.1 E ((up_shift (-1) (by norm_num)).1 (?_ : Up Y 0 (E⟦(-1:ℤ)⟧)))
      rw [← e, rp_iff]; exact (up_shift (-1) (by norm_num)).2 h
    · rw [← rp_iff U, e]; rw [← rp_iff V, e'] at h; exact hi.2 E h
  let Sy : Sys (Cls S) (FundamentalGroupoid (Cond C)) :=
    { ob := fun U => .mk (corner b h1 (sm U))
      cov := cov
      itv := fun U A => Itv (rp U) (rp A)
      T := fun U A h => TT b h1 h4 (sm U) (sm A) h
      cov_lt := cl
      cov_itv := ci
      itv_le := fun {U A} h E hE => (rp_iff U E).2 (h.2 E ((rp_iff A E).1 hE))
      itv_refl := fun U => ⟨fun E h => Up.mono (by norm_num) h, fun E h => h⟩
      itv_mid := fun {U V A} h hA hV => ⟨fun E hE => (rp_iff V E).1 (hA E ((rp_iff A E).2 (h.1 E hE))), fun E hE => (rp_iff U E).1 (hV E ((rp_iff V E).2 hE))⟩
      T_refl := fun U => TT_self b h1 h4 (sm U) _
      T_step := fun {U A A'} h h' c => by
        obtain ⟨Y, Y', k, hY, hk, e, e'⟩ := id c
        exact TT_step b h1 h4 h5 (sm U) (sm A) (sm A') (g2 Y hY) (g2 Y' (.fwd hY hk)) (fun E => by rw [← rp_iff, e]) (fun E => by rw [← rp_iff, e']) h h' _ hk
      chain := fun {U A} h => by
        obtain ⟨m, hm, hb⟩ := bound (sm U) (sm A)
        obtain ⟨Z, hZ, e⟩ := g5a _ (rp_rch U) m hm (Up (rp A) 0) (isExtCl_up _ _) (shc1 _) hb fun E hE => (rp_iff U E).1 (h E ((rp_iff A E).2 hE))
        exact chn hZ U A (rp_rch U) (rp_up U) ((rp_up A).trans (funext fun E => propext (e E)))
      meet := fun {U V W} hV hW => by
        obtain ⟨Z, hZ⟩ := glb V W
        refine ⟨Z, ⟨fun E hE => ?_, fun E hE => ?_⟩, fun E hE => ((hZ E).1 hE).1, fun E hE => ((hZ E).1 hE).2, fun m h h' E hE => (hZ E).2 ⟨h E hE, h' E hE⟩⟩
        · exact (rp_iff Z E).1 ((hZ E).2 ⟨(rp_iff V E).2 ((ci hV).1 E hE), (rp_iff W E).2 ((ci hW).1 E hE)⟩)
        · exact (rp_iff U E).1 ((cl hV).le E ((hZ E).1 ((rp_iff Z E).2 hE)).1)
      dir := fun U V => by
        obtain ⟨Z, hZ⟩ := glb U V
        exact ⟨Z, fun E hE => ((hZ E).1 hE).1, fun E hE => ((hZ E).1 hE).2⟩
      fin := fun m U => by
        obtain ⟨p, hp, hb⟩ := bound (g2 S hS) (sm m)
        obtain ⟨q, hq, hb'⟩ := bound (sm U) (g2 S hS)
        refine Set.Finite.of_finite_image (f := Subtype.val) ((g5c (max p q)).subset ?_) Subtype.val_injective.injOn
        rintro _ ⟨V, ⟨h, h'⟩, rfl⟩
        refine ⟨rp V, rp_rch V, rp_up V, fun E hE => (rp_iff V E).1 (h E ((rp_iff m E).2 (hb E (Up.mono (le_max_left _ _) hE)))), fun E hE => ?_⟩
        have h2 : Up (rp U) q (E⟦q⟧) := (up_shift q (zero_add q)).2 ((rp_iff U E).1 (h' E ((rp_iff V E).2 hE)))
        exact Up.mono (neg_le_neg (le_max_right p q)) ((up_shift q (by ring)).1 (hb' _ h2)) }
  let lab : Cond C → Cls S := fun σ => ⟨Uc σ, (g5b σ).choose, (g5b σ).choose_spec.1, funext fun E => propext ((g5b σ).choose_spec.2 E)⟩
  have lc : ∀ σ, Chart (rp (lab σ)) 0 σ := fun σ => chart_uc.2 fun E => rp_iff (lab σ) E
  have : Nonempty (Cond C) := ⟨corner b h1 (g2 S hS)⟩
  refine sc_of_sys Sy lab (fun x => gc b h1 h4 (sm (lab x)) x ⟨0, le_rfl, one_pos, lc x⟩) fun x => ?_
  obtain ⟨ε, he, he', V, hV, hxV, hc, hcont⟩ := near b h1 h5 (sm (lab x)) (lc x)
  refine ⟨V, hV.mem_nhds hxV, fun y p hp => ?_⟩
  have hpV : ∀ t, p t ∈ V := fun t => hp ⟨t, rfl⟩
  have hy : Chart (rp (lab x)) ε y := by have := hc _ (hpV 1); simpa using this
  have hpc : InCh (rp (lab x)) ε p := ⟨fun t => hc _ (hpV t), fun i => (hcont i).comp_continuous p.continuous hpV⟩
  have hI : Itv (rp (lab x)) (rp (lab y)) := by
    refine ⟨fun E hE => ?_, fun E hE => (hy E).2 ?_⟩
    · rw [← rp_iff]
      refine (uc_iff E).2 (Ph.mono (Set.Ici_subset_Ici.2 ?_) ((hy.up 1 E).1 hE))
      push_cast; linarith
    · exact Ph.mono (Set.Ici_subset_Ici.2 (by linarith)) ((uc_iff E).1 ((rp_iff (lab y) E).2 hE))
  refine ⟨hI, ?_⟩
  show gc b h1 h4 (sm (lab x)) x _ ≫ pc p = TT b h1 h4 (sm (lab x)) (sm (lab y)) hI ≫ gc b h1 h4 (sm (lab y)) y _
  rw [gc_path b h1 h4 (sm (lab x)) _ ⟨ε, he.le, he', hy⟩ he.le he' hpc, TT_eq b h1 h4 (sm (lab x)) (sm (lab y)) hI he he' hy (lc y)]
  simp

end Gen

section Quiv

open VIII10C.DG (DQ IsSimpleAt Stab)

variable (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

variable {B} in
theorem chn_tlt {P : (B → DQ B) → Prop} {Y Z : B → DQ B} {φ} (h : SKEL.Chn P Y Z φ) : Tlt Y Z := by
  induction h with
  | refl => exact .refl
  | step _ h _ ih => exact ih.tail ⟨_, h⟩

/-- **THEOREM.** From the nodes K2, S1, S4 (b), S5, G2 (a), G5 (a), (b), (c) of the plan: `Stab(D)` is simply connected (this is `STABUC.StabSC B`, by definition). -/
theorem stabSC (k2 : SKEL.K2 B) (h1 : SKEL.S1 (DQ B) B) (h4 : SKEL.S4b (DQ B) B) (h5 : SKEL.S5 (DQ B) B) (g2 : SKEL.G2a B) (g5a : SKEL.G5a B) (g5b : SKEL.G5b B) (g5c : SKEL.G5c B) : SimplyConnectedSpace (Stab B) := by
  obtain ⟨⟨S, hS⟩, h⟩ := k2
  obtain ⟨-, ⟨b, -⟩, -⟩ := h S hS
  refine stab_sc b h1 h4 h5 S (fun Y hY => (g2 S hS Y hY).1.1) (fun Y hY m hm U a1 a2 a3 a4 => ?_) (g5b S hS) (g5c S hS)
  obtain ⟨Z, φ, hc, e⟩ := g5a S hS Y hY m hm U a1 a2 a3 a4
  exact ⟨Z, chn_tlt hc, e⟩

end Quiv

end SIMPLY
