/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# The roots of a continuous family of monic polynomials over a convex region

SETTING. `P x` is a monic polynomial of degree `m` whose coefficients are continuous functions of `x ∈ ℂ` (`Fam m P`).

STATEMENT (`sections`). Let `A ⊆ ℂ` be open, convex and not empty, and let `P x` be separable for each `x ∈ A`. Then there are functions `y_1, ..., y_m`, continuous on the closure of `A`,
with `P x = ∏ (X - y_s x)` for each `x` in the closure of `A`.

HAND PROOF. Let `Z = {(x, z) | P x (z) = 0}` and `p : Z → ℂ` the projection. `p` is proper, because the roots are bounded by the Cauchy bound, so `p` is closed. `p` is open: if `z0` is a root of `P x0`, then
`|P x (z0)| = ∏ |z0 - ρ|` over the roots `ρ` of `P x` is small for `x` near `x0`, so a root of `P x` is near `z0`. At a simple root `p` is injective near the point, by the mean value inequality for
`z ↦ P x (z) - a z` with `a = P x0' (z0)`. So `p` is a covering over `A`. `A` is simply connected, so each root over a base point extends to a section over `A`; two different sections do not meet; so there are `m`
sections, and they give all the roots. Let `x0` be in the closure of `A`. Take disjoint balls of radius `ε` around the roots of `P x0`. For a small ball `B` around `x0` all the roots over `B` are in these balls, because `p` is closed.
The set `A ∩ B` is convex, so a section maps it into one of the balls. So the section has a limit at `x0`. The formula `P x (z) = ∏ (z - y_s x)` goes to the closure by continuity.
-/

noncomputable section
open Set Topology Polynomial Filter

namespace WLevel

/-- a continuous family of monic polynomials of degree `m` -/
structure Fam (m : ℕ) (P : ℂ → ℂ[X]) : Prop where
  mon : ∀ x, (P x).Monic
  deg : ∀ x, (P x).natDegree = m
  cont : ∀ i, Continuous fun x => (P x).coeff i

variable {m : ℕ} {P : ℂ → ℂ[X]}

theorem Fam.ev (h : Fam m P) : Continuous fun q : ℂ × ℂ => (P q.1).eval q.2 := by
  have e : (fun q : ℂ × ℂ => (P q.1).eval q.2) = fun q => ∑ i ∈ Finset.range (m + 1), (P q.1).coeff i * q.2 ^ i :=
    funext fun q => by rw [eval_eq_sum_range, h.deg]
  rw [e]
  exact continuous_finsetSum _ fun i _ => ((h.cont i).comp continuous_fst).mul (continuous_snd.pow i)

theorem Fam.dev (h : Fam m P) : Continuous fun q : ℂ × ℂ => (P q.1).derivative.eval q.2 := by
  have e : (fun q : ℂ × ℂ => (P q.1).derivative.eval q.2) = fun q => ∑ i ∈ Finset.range (m + 1), (P q.1).coeff (i + 1) * (i + 1) * q.2 ^ i :=
    funext fun q => by
      rw [eval_eq_sum_range' (n := m + 1) ((natDegree_derivative_le _).trans_lt (by rw [h.deg]; omega))]
      exact Finset.sum_congr rfl fun i _ => by rw [coeff_derivative]
  rw [e]
  exact continuous_finsetSum _ fun i _ => (((h.cont (i + 1)).comp continuous_fst).mul continuous_const).mul (continuous_snd.pow i)

/-- the zero set -/
abbrev ZZ (P : ℂ → ℂ[X]) : Type := {q : ℂ × ℂ // (P q.1).eval q.2 = 0}

theorem eval_prod (h : Fam m P) (x z : ℂ) : (P x).eval z = ((P x).roots.map fun r => z - r).prod := by
  have h1 := (IsAlgClosed.splits (P x)).eq_prod_roots_of_monic (h.mon x)
  conv_lhs => rw [h1]
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

theorem card_roots (h : Fam m P) (x : ℂ) : (P x).roots.card = m := by
  rw [← h.deg x]; exact (IsAlgClosed.splits (P x)).natDegree_eq_card_roots.symm

/-- a root near `z0` -/
theorem near (h : Fam m P) {x0 z0 : ℂ} (h0 : (P x0).eval z0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x0, ∃ z, (P x).eval z = 0 ∧ dist z z0 < ε := by
  have hc : Continuous fun x => ‖(P x).eval z0‖ := (h.ev.comp (continuous_id.prodMk continuous_const)).norm
  have h1 : ∀ᶠ x in 𝓝 x0, ‖(P x).eval z0‖ < ε ^ m := hc.continuousAt.eventually_lt_const (by simp only [h0, norm_zero]; positivity)
  filter_upwards [h1] with x hx
  by_contra hne
  push Not at hne
  have h2 : ∀ r ∈ (P x).roots, ε ≤ ‖z0 - r‖ := fun r hr => by
    have := hne r (isRoot_of_mem_roots hr)
    rwa [dist_comm, dist_eq_norm] at this
  have h3 : ∀ s : Multiset ℂ, (∀ r ∈ s, ε ≤ ‖z0 - r‖) → ε ^ s.card ≤ ‖(s.map fun r => z0 - r).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul (hs a (Multiset.mem_cons_self a s)) (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)) (by positivity) (norm_nonneg _)
  have h4 := h3 _ h2
  rw [card_roots h, ← eval_prod h] at h4
  linarith

/-- the projection -/
def pr (P : ℂ → ℂ[X]) : ZZ P → ℂ := fun q => q.1.1

theorem pr_cont : Continuous (pr P) := continuous_fst.comp continuous_subtype_val

theorem pr_open (h : Fam m P) : IsOpenMap (pr P) := by
  rw [isOpenMap_iff_nhds_le]
  rintro ⟨⟨x0, z0⟩, h0⟩ S hS
  rw [Filter.mem_map, nhds_subtype_eq_comap, Filter.mem_comap] at hS
  obtain ⟨T, hT, hTS⟩ := hS
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hT
  show S ∈ 𝓝 x0
  filter_upwards [near h h0 hε, Metric.ball_mem_nhds x0 hε] with x ⟨z, h1, h2⟩ h3
  exact hTS (show (⟨(x, z), h1⟩ : ZZ P) ∈ Subtype.val ⁻¹' T from hb (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt h3 h2))

theorem pr_closed (h : Fam m P) : IsClosedMap (pr P) := by
  have hp : IsProperMap (pr P) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨pr_cont, fun {K} hK => ?_⟩
    have hb : Continuous fun x => ∑ i ∈ Finset.range m, ‖(P x).coeff i‖ := continuous_finsetSum _ fun i _ => (h.cont i).norm
    obtain ⟨M, hM⟩ := (hK.image hb).bddAbove
    have hr : ∀ x ∈ K, ∀ z, (P x).eval z = 0 → ‖z‖ ≤ M + 1 := fun x hx z hz => by
      have h1 : ‖z‖₊ < (P x).cauchyBound := IsRoot.norm_lt_cauchyBound (h.mon x).ne_zero hz
      have h2 : ((P x).cauchyBound : ℝ) ≤ M + 1 := by
        have h3 : Finset.sup (Finset.range m) (fun i => ‖(P x).coeff i‖₊) ≤ ∑ i ∈ Finset.range m, ‖(P x).coeff i‖₊ :=
          Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖(P x).coeff i‖₊) (fun _ _ => zero_le) hi
        have h4 := hM (mem_image_of_mem _ hx)
        unfold cauchyBound
        rw [(h.mon x).leadingCoeff, h.deg, nnnorm_one, div_one]
        have h5 : ((Finset.sup (Finset.range m) (fun i => ‖(P x).coeff i‖₊) : NNReal) : ℝ) ≤ ∑ i ∈ Finset.range m, ‖(P x).coeff i‖ := by
          have h7 := NNReal.coe_le_coe.2 h3
          simpa using h7
        push_cast at h5 ⊢
        linarith
      have h6 : ‖z‖ < ((P x).cauchyBound : ℝ) := by exact_mod_cast h1
      linarith
    rw [Subtype.isCompact_iff]
    have hcl : IsClosed (Subtype.val '' (pr P ⁻¹' K)) := by
      have e : Subtype.val '' (pr P ⁻¹' K) = {q : ℂ × ℂ | (P q.1).eval q.2 = 0} ∩ Prod.fst ⁻¹' K := by
        ext q
        constructor
        · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨q, h1⟩, h2, rfl⟩
      rw [e]
      exact (isClosed_eq h.ev continuous_const).inter (hK.isClosed.preimage continuous_fst)
    refine (hK.prod (isCompact_closedBall (0 : ℂ) (M + 1))).of_isClosed_subset hcl ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨hw, by rw [mem_closedBall_zero_iff]; exact hr _ hw _ w.2⟩
  exact hp.isClosedMap

/-- near a simple root the projection is injective -/
theorem pr_inj (h : Fam m P) (q : ZZ P) (hq : (P q.1.1).derivative.eval q.1.2 ≠ 0) : ∃ U, IsOpen U ∧ q ∈ U ∧ InjOn (pr P) U := by
  obtain ⟨⟨x0, z0⟩, h0⟩ := q
  set a := (P x0).derivative.eval z0 with ha
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 hq
  have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (x0, z0), ‖(P q.1).derivative.eval q.2 - a‖ < ‖a‖ / 2 :=
    (h.dev.sub continuous_const).norm.continuousAt.eventually_lt_const (by show ‖(P x0).derivative.eval z0 - a‖ < _; rw [← ha, sub_self, norm_zero]; linarith)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨Subtype.val ⁻¹' Metric.ball (x0, z0) ε, Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hε, ?_⟩
  rintro ⟨⟨x, z⟩, hz⟩ h2 ⟨⟨x', z'⟩, hz'⟩ h3 (e : x = x')
  subst e
  have h2' : dist x x0 < ε ∧ dist z z0 < ε := by simpa [Prod.dist_eq] using h2
  have h3' : dist x x0 < ε ∧ dist z' z0 < ε := by simpa [Prod.dist_eq] using h3
  have hd : ∀ w ∈ Metric.ball z0 ε, HasDerivWithinAt (fun w => (P x).eval w - a * w) ((P x).derivative.eval w - a) (Metric.ball z0 ε) w := fun w _ => by
    have h5 := ((P x).hasDerivAt w).sub ((hasDerivAt_id w).const_mul a)
    rw [mul_one] at h5
    exact h5.hasDerivWithinAt
  have h4 := (convex_ball z0 ε).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖a‖ / 2) hd
    (fun w hw => (hb (x, w) (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt h2'.1 hw)).le) h2'.2 h3'.2
  have hz1 : (P x).eval z = 0 := hz
  have hz2 : (P x).eval z' = 0 := hz'
  simp only [hz1, hz2] at h4
  rw [show (0 - a * z' - (0 - a * z) : ℂ) = -(a * (z' - z)) by ring, norm_neg, norm_mul] at h4
  have h6 : ‖z' - z‖ = 0 := by nlinarith [norm_nonneg (z' - z)]
  have h7 : z = z' := (sub_eq_zero.1 (norm_eq_zero.1 h6)).symm
  subst h7; rfl

theorem sep_ne {p : ℂ[X]} (hp : p.Separable) {z : ℂ} (hz : p.eval z = 0) : p.derivative.eval z ≠ 0 := fun h => by
  obtain ⟨a, b, hab⟩ := hp
  have := congrArg (eval z) hab
  simp [hz, h] at this

theorem pr_cov (h : Fam m P) {A : Set ℂ} (hs : ∀ x ∈ A, (P x).Separable) : IsCoveringMapOn (pr P) A := by
  refine (pr_closed h).isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => ?_) fun q hq => ?_
  · have hf : Finite (pr P ⁻¹' {x}) := by
      have h1 : Finite {z // z ∈ (P x).roots.toFinset} := inferInstance
      refine Finite.of_injective (fun q : pr P ⁻¹' {x} => (⟨q.1.1.2, ?_⟩ : {z // z ∈ (P x).roots.toFinset})) ?_
      · have h2 : q.1.1.1 = x := q.2
        have h3 := q.1.2
        rw [h2] at h3
        rw [Multiset.mem_toFinset, mem_roots (h.mon x).ne_zero]; exact h3
      · intro q q' e
        have h2 : q.1.1.1 = x := q.2
        have h3 : q'.1.1.1 = x := q'.2
        exact Subtype.ext (Subtype.ext (Prod.ext (h2.trans h3.symm) (Subtype.mk.inj e)))
    exact Set.toFinite _
  · obtain ⟨U, hU, hqU, hi⟩ := pr_inj h q (sep_ne (hs _ hq) q.2)
    exact (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict {q}).2 (fun w (hw : w = q) => ⟨U, hw ▸ hU.mem_nhds hqU,
      IsOpenEmbedding.of_continuous_injective_isOpenMap (pr_cont.comp continuous_subtype_val) (injOn_iff_injective.1 hi) ((pr_open h).comp hU.isOpenMap_subtype_val)⟩) q rfl

/-- the sections over `A` -/
theorem secA (h : Fam m P) {A : Set ℂ} (hA : IsOpen A) (hc : Convex ℝ A) (hne : A.Nonempty) (hs : ∀ x ∈ A, (P x).Separable) :
    ∃ y : Fin m → ℂ → ℂ, (∀ s, ContinuousOn (y s) A) ∧ ∀ x ∈ A, P x = ∏ s, (X - C (y s x)) := by
  classical
  have cov := pr_cov h hs
  obtain ⟨a, ha⟩ := hne
  have : ContractibleSpace A := hc.contractibleSpace ⟨a, ha⟩
  have : LocallyPathConnectedSpace A := hA.locallyPathConnectedSpace
  have hcard : (P a).roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (hs a ha)), card_roots h]
  let e : Fin m ≃ (P a).roots.toFinset := ((P a).roots.toFinset.equivFinOfCardEq hcard).symm
  have hroot : ∀ s, (P a).eval (e s : ℂ) = 0 := fun s => by
    have := (e s).2
    rw [Multiset.mem_toFinset] at this
    exact isRoot_of_mem_roots this
  have hex := fun s => cov.existsUnique_continuousMap_lifts (⟨Subtype.val, continuous_subtype_val⟩ : C(A, ℂ)) (a₀ := ⟨a, ha⟩) (e₀ := ⟨(a, e s), hroot s⟩) rfl fun x => x.2
  choose F hF _ using hex
  have hF1 : ∀ s (x : A), (F s x).1.1 = x := fun s x => congrFun (hF s).2 x
  have hinj : ∀ s s' (x : A), (F s x).1.2 = (F s' x).1.2 → s = s' := fun s s' x hx => by
    have h1 : F s x = F s' x := Subtype.ext (Prod.ext ((hF1 s x).trans (hF1 s' x).symm) hx)
    obtain ⟨G, -, hG⟩ := cov.existsUnique_continuousMap_lifts (⟨Subtype.val, continuous_subtype_val⟩ : C(A, ℂ)) (a₀ := x) (e₀ := F s x) (hF1 s x) fun x => x.2
    have h2 : F s = F s' := (hG _ ⟨rfl, (hF s).2⟩).trans (hG _ ⟨h1.symm, (hF s').2⟩).symm
    have h3 : F s ⟨a, ha⟩ = F s' ⟨a, ha⟩ := by rw [h2]
    rw [(hF s).1, (hF s').1] at h3
    exact e.injective (Subtype.ext (congrArg (fun q : ZZ P => q.1.2) h3))
  refine ⟨fun s x => if hx : x ∈ A then (F s ⟨x, hx⟩).1.2 else 0, fun s => ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun x : A => (F s x).1.2 := by fun_prop
    refine this.congr fun x => ?_
    show _ = if hx : x.1 ∈ A then (F s ⟨x.1, hx⟩).1.2 else 0
    rw [dite_eq_left x.2]
  · simp only [hx, dite_true]
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun s _ => monic_X_sub_C _) (h.mon x) ?_ ?_
    · refine Finset.prod_dvd_of_coprime (fun s _ s' _ hss => ?_) fun s _ => ?_
      · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun h2 => hss (hinj s s' ⟨x, hx⟩ h2)).isUnit
      · rw [dvd_iff_isRoot]
        have h1 := (F s ⟨x, hx⟩).2
        rw [hF1] at h1; exact h1
    · rw [h.deg, natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C _]; simp

/-- **Sections over the closure** -/
theorem sections (h : Fam m P) {A : Set ℂ} (hA : IsOpen A) (hc : Convex ℝ A) (hne : A.Nonempty) (hs : ∀ x ∈ A, (P x).Separable) :
    ∃ y : Fin m → ℂ → ℂ, (∀ s, ContinuousOn (y s) (closure A)) ∧ ∀ x ∈ closure A, ∀ z, (P x).eval z = ∏ s, (z - y s x) := by
  classical
  obtain ⟨y, hy, hP⟩ := secA h hA hc hne hs
  have hev : ∀ x ∈ A, ∀ z, (P x).eval z = ∏ s, (z - y s x) := fun x hx z => by rw [hP x hx, Polynomial.eval_prod]; simp
  have hrt : ∀ x ∈ A, ∀ s, (P x).eval (y s x) = 0 := fun x hx s => by
    rw [hev x hx]; exact Finset.prod_eq_zero (Finset.mem_univ s) (sub_self _)
  have lim : ∀ s, ∀ x0 ∈ closure A, ∃ t, Tendsto (y s) (𝓝[A] x0) (𝓝 t) := by
    intro s x0 hx0
    set T := (P x0).roots.toFinset with hT
    have hTr : ∀ z, (P x0).eval z = 0 → z ∈ T := fun z hz => by rw [hT, Multiset.mem_toFinset, mem_roots (h.mon x0).ne_zero]; exact hz
    obtain ⟨η, hη, hsep⟩ : ∃ η > 0, ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → η ≤ dist t t' := by
      rcases T.offDiag.eq_empty_or_nonempty with h1 | h1
      · refine ⟨1, one_pos, fun t ht t' ht' hne => ?_⟩
        have : (t, t') ∈ T.offDiag := Finset.mem_offDiag.2 ⟨ht, ht', hne⟩
        rw [h1] at this; exact absurd this (Finset.notMem_empty _)
      · obtain ⟨⟨u, v⟩, huv, hmin⟩ := T.offDiag.exists_min_image (fun q => dist q.1 q.2) h1
        exact ⟨dist u v, dist_pos.2 (Finset.mem_offDiag.1 huv).2.2, fun t ht t' ht' hne => hmin (t, t') (Finset.mem_offDiag.2 ⟨ht, ht', hne⟩)⟩
    have key : ∀ ε, 0 < ε → ε ≤ η / 2 → ∃ δ > 0, ∃ t ∈ T, ∀ x ∈ A ∩ Metric.ball x0 δ, y s x ∈ Metric.ball t ε := by
      intro ε hε hεη
      let Bad : Set (ZZ P) := {q | ∀ t ∈ T, ε ≤ dist q.1.2 t}
      have hBc : IsClosed Bad := by
        have : Bad = ⋂ t ∈ T, {q : ZZ P | ε ≤ dist q.1.2 t} := by ext q; simp [Bad]
        rw [this]
        exact isClosed_biInter fun t _ => isClosed_le continuous_const (by fun_prop)
      have hx0B : x0 ∉ pr P '' Bad := by
        rintro ⟨⟨⟨x, z⟩, hz⟩, hq, (rfl : x = x0)⟩
        have := hq z (hTr z hz)
        rw [dist_self] at this; linarith
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (pr_closed h _ hBc).isOpen_compl x0 hx0B
      have hin : ∀ x ∈ A ∩ Metric.ball x0 δ, ∃ t ∈ T, y s x ∈ Metric.ball t ε := fun x hx => by
        by_contra hcon
        push Not at hcon
        exact hball hx.2 ⟨⟨(x, y s x), hrt x hx.1 s⟩, fun t ht => by have := hcon t ht; rwa [Metric.mem_ball, not_lt] at this, rfl⟩
      obtain ⟨x1, hx1, hx1'⟩ := Metric.mem_closure_iff.1 hx0 δ hδ
      have hx1m : x1 ∈ A ∩ Metric.ball x0 δ := ⟨hx1, by rwa [Metric.mem_ball, dist_comm]⟩
      obtain ⟨t, ht, ht1⟩ := hin x1 hx1m
      refine ⟨δ, hδ, t, ht, ?_⟩
      have hpre : IsPreconnected (y s '' (A ∩ Metric.ball x0 δ)) := (hc.inter (convex_ball x0 δ)).isPreconnected.image _ ((hy s).mono inter_subset_left)
      have hsub := hpre.subset_left_of_subset_union (u := Metric.ball t ε) (v := ⋃ t' ∈ T.erase t, Metric.ball t' ε) Metric.isOpen_ball
        (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
        (by
          rw [Set.disjoint_iUnion₂_right]
          intro t' ht'
          obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ht'
          exact Metric.ball_disjoint_ball (by linarith [hsep t ht t' h2 h1.symm]))
        (by
          rintro _ ⟨x, hx, rfl⟩
          obtain ⟨t', ht', h1⟩ := hin x hx
          by_cases h2 : t' = t
          · exact Or.inl (h2 ▸ h1)
          · exact Or.inr (mem_iUnion₂.2 ⟨t', Finset.mem_erase.2 ⟨h2, ht'⟩, h1⟩))
        ⟨y s x1, mem_image_of_mem _ hx1m, ht1⟩
      exact fun x hx => hsub (mem_image_of_mem _ hx)
    obtain ⟨δ0, hδ0, t0, ht0, h0⟩ := key (η / 2) (by linarith) le_rfl
    refine ⟨t0, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    obtain ⟨δ, hδ, t, ht, h1⟩ := key (min ε (η / 2)) (lt_min hε (by linarith)) (min_le_right _ _)
    have htt : t = t0 := by
      by_contra hne
      obtain ⟨x1, hx1, hx1'⟩ := Metric.mem_closure_iff.1 hx0 (min δ0 δ) (lt_min hδ0 hδ)
      rw [dist_comm] at hx1'
      have a1 := h0 x1 ⟨hx1, lt_of_lt_of_le hx1' (min_le_left _ _)⟩
      have a2 := h1 x1 ⟨hx1, lt_of_lt_of_le hx1' (min_le_right _ _)⟩
      have a3 := hsep t ht t0 ht0 hne
      have a4 := dist_triangle_left t t0 (y s x1)
      have a5 := min_le_right ε (η / 2)
      rw [Metric.mem_ball] at a1 a2
      linarith
    filter_upwards [inter_mem_nhdsWithin A (Metric.ball_mem_nhds x0 hδ)] with x hx
    rw [← htt]
    exact lt_of_lt_of_le (h1 x hx) (min_le_left _ _)
  have hY := fun s => continuousOn_extendFrom (A := A) (f := y s) (subset_refl (closure A)) (lim s)
  refine ⟨fun s => extendFrom A (y s), hY, fun x0 hx0 z => ?_⟩
  have hnb : (𝓝[A] x0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx0
  have l1 : Tendsto (fun x => (P x).eval z) (𝓝[A] x0) (𝓝 ((P x0).eval z)) :=
    ((h.ev.comp (continuous_id.prodMk continuous_const)).tendsto x0).mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun x => ∏ s, (z - y s x)) (𝓝[A] x0) (𝓝 (∏ s, (z - extendFrom A (y s) x0))) :=
    tendsto_finsetProd _ fun s _ => tendsto_const_nhds.sub (tendsto_extendFrom (lim s x0 hx0))
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hev x hx z).symm

end WLevel
end
end
