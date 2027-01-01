/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.ProdInvOm

@[expose] public section

/-!
# The linear form of a real flat function in a star, and its change at a wall

HAND PROOF. (1) `J_exC`: the coordinates of a star have a continuous inverse on the vectors with real parts `≥ 0`. (2) `ch_rp`: at a regular point of a star there is a chart that extends the coordinates of this star, and a real flat function is a real linear form in the chart. Its form is determined by its values on the star: in the star one can add a small `ε > 0` to each coordinate, so two linear forms that agree on the star near the point have the same coefficients. (3) `rp_star`: along a path of regular points in one star the form of a continuation does not change: by (2) the set of the parameters with the form `T` is open and closed. (4) `wall_val`: at a point where the coordinate at `a_j` is purely imaginary with imaginary part `≥ 0`, the point is also in the star on the other side of the wall. There the coordinate at the new vertex is `-Q_j`, and the other coordinates are `Q_l + c_l Q_j`, by the numbers `c` of the flip. (5) `rp_wall`: put these values into the form of a real flat function at the point and at near points of the first star. The coefficients at `l ≠ j` are the same, and the new coefficient at the moving vertex is `∑ T_e c_e - T_j`, because `Q_j ≠ 0` at the wall point.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open TUBE (WallC WallF)

open STARM (Lst SU J_ex SU_uniq)

open Set (Icc)

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

/-- `z` is in `St(A)` and has the coordinates `w` in the list `a` of the vertices -/
def AtC (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset Cl) (a : B → Cl) (z : V × V) (w : B → ℂ) : Prop := z ∈ Stc χ st m A ∧ ∀ l, QU χ st m A z (a l) = w l

include hM hst hm2 in
theorem su_iff {A : Finset Cl} {a : B → Cl} {z : V × V} {w : B → ℂ} : SU PP A a z w ↔ AtC χ st m A a z w := by
  unfold SU AtC
  rw [Stc_eq hM χ hm2 hst]
  refine and_congr Iff.rfl (forall_congr' fun l => ?_)
  rw [QU_eq hM χ hm2 hst]
  unfold PM.QA
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]; apply Complex.ext <;> simp
  · intro h; rw [← h]; constructor <;> simp

include hM hst hm2 in
/-- the inverse of the chart of a star -/
theorem J_exC {A : Finset Cl} (hA : A ∈ (PP).F) {a : B → Cl} (ha : Lst A a) :
    ∃ J : (B → ℂ) → V × V, Continuous J ∧ (∀ w, (∀ i, 0 ≤ (w i).re) → AtC χ st m A a (J w) w) ∧ ∀ z w, AtC χ st m A a z w → J w = z := by
  obtain ⟨k1, k2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨J, h1, h2, h3⟩ := J_ex (P := PP) k1 k2 hA ha
  exact ⟨J, h1, fun w hw => (su_iff hM χ hm2 hst).1 (h2 w hw), fun z w h => h3 z w ((su_iff hM χ hm2 hst).2 h)⟩

/-- `g` is the real linear form `T` of the chart of `A` near `z` -/
def RpC (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset Cl) (a : B → Cl) (T : B → ℝ) (z : V × V) (g : V × V → ℂ) : Prop := ∀ᶠ z' in 𝓝 z, z' ∈ Stc χ st m A → g z' = ∑ l, (T l : ℂ) * QU χ st m A z' (a l)

theorem lst_vs {A : Finset Cl} {a : B → Cl} (ha : Lst A a) : A = vs a := by
  ext v; rw [ha.2 v]; constructor
  · rintro ⟨l, rfl⟩; exact mem_vs a l
  · intro h; obtain ⟨l, rfl⟩ := vs_mem h; exact ⟨l, rfl⟩

include hM hst hm2 in
/-- a chart with the coordinates of `A` at a point of `St(A)`; the form of a real flat function in it is unique -/
theorem ch_rp {A : Finset Cl} (hA : A ∈ (PP).F) {a : B → Cl} (ha : Lst A a) {z : V × V} (hz : ¬ OnMir cs z) (hzA : z ∈ Stc χ st m A) :
    ∃ c : OpenPartialHomeomorph (V × V) (B → ℂ), z ∈ c.source ∧ (∀ z' ∈ c.source, z' ∈ Stc χ st m A → ∀ l, c z' l = QU χ st m A z' (a l)) ∧
      (∀ g, Fl χ st m z g → ∃ L : B → ℝ, ∀ᶠ z' in 𝓝 z, g z' = ∑ l, (L l : ℂ) * c z' l) ∧
      ∀ T g, Fl χ st m z g → RpC χ st m A a T z g → ∀ᶠ z' in 𝓝 z, g z' = ∑ l, (T l : ℂ) * c z' l := by
  obtain rfl := lst_vs ha
  obtain ⟨c, hc, h1, -⟩ := ch_exD hM χ hm2 hst hz ha.1 hzA
  refine ⟨c, hc.src, h1, fun g hg => fl_lin hM χ hm2 hst hz hc hg, fun T g hg hT => ?_⟩
  obtain ⟨L, hL⟩ := fl_lin hM χ hm2 hst hz hc hg
  suffices L = T by rw [← this]; exact hL
  obtain ⟨J, j1, j2, j3⟩ := J_exC hM χ hm2 hst hA ha
  let w : B → ℂ := fun l => QU χ st m (vs a) z (a l)
  have hw : ∀ i, 0 ≤ (w i).re := fun i => by show 0 ≤ (QU χ st m _ z _).re; rw [QU_re']; exact (PP).psi0 z _
  have hJ : J w = z := j3 z w ⟨hzA, fun _ => rfl⟩
  funext i
  have e1 : Tendsto (fun ε : ℝ => J (w + (ε : ℂ) • Pi.single i 1)) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun ε : ℝ => J (w + (ε : ℂ) • Pi.single i 1) := j1.comp (by fun_prop)
    have := this.tendsto 0; rw [Complex.ofReal_zero, zero_smul, add_zero, hJ] at this
    exact this.mono_left nhdsWithin_le_nhds
  have key : ∀ᶠ z' in 𝓝 z, z' ∈ Stc χ st m (vs a) → ∑ l, ((L l - T l : ℝ) : ℂ) * QU χ st m (vs a) z' (a l) = 0 := by
    filter_upwards [hL, hT, c.open_source.mem_nhds hc.src] with z' b1 b2 b3 hz'
    have := (b1.symm.trans (b2 hz'))
    simp only [h1 z' b3 hz'] at this
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    rw [← this]; exact Finset.sum_congr rfl fun l _ => by push_cast; ring
  obtain ⟨ε, h2, h3⟩ := ((e1.eventually key).and self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := h3
  have h4 := j2 (w + (ε : ℂ) • Pi.single i 1) fun l => by
    by_cases h : l = i
    · subst h; simp; linarith [hw l]
    · simp [Pi.single_eq_of_ne h, hw l]
  have h5 := h2 h4.1
  have h6 := key.self_of_nhds hzA
  simp only [h4.2] at h5
  have h7 : ∑ l, ((L l - T l : ℝ) : ℂ) * ((ε : ℂ) • (Pi.single i 1 : B → ℂ)) l = 0 := by
    have : ∑ l, ((L l - T l : ℝ) : ℂ) * (w + (ε : ℂ) • (Pi.single i 1 : B → ℂ)) l - ∑ l, ((L l - T l : ℝ) : ℂ) * w l = 0 := by rw [h5]; rw [show ∑ l, ((L l - T l : ℝ) : ℂ) * w l = 0 from h6, sub_zero]
    rw [← this, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by simp only [Pi.add_apply]; ring
  rw [Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) fun h => absurd (Finset.mem_univ i) h] at h7
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, mul_eq_zero, Complex.ofReal_eq_zero] at h7
  rcases h7 with h7 | h7
  · linarith
  · exact absurd h7 hε.ne'

include hM hst hm2 in
/-- the form of a continuation does not change along a path in one star -/
theorem rp_star {A : Finset Cl} (hA : A ∈ (PP).F) {a : B → Cl} (ha : Lst A a) {γ : ℝ → V × V} (hγ : ContinuousOn γ (Icc 0 1)) (hr : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (γ t)) {G : ℝ → V × V → ℂ} (hG : FCt χ st m γ G) {T : B → ℝ}
    {s e : ℝ} (hs : 0 ≤ s) (he : e ≤ 1) (hse : s ≤ e) (hS : ∀ t ∈ Icc s e, γ t ∈ Stc χ st m A) (h0 : RpC χ st m A a T (γ s) (G s)) : ∀ t ∈ Icc s e, RpC χ st m A a T (γ t) (G t) := by
  have sub : ∀ {t}, t ∈ Icc s e → t ∈ Icc (0 : ℝ) 1 := fun h => ⟨hs.trans h.1, h.2.trans he⟩
  refine RAYM.const_on isPreconnected_Icc (p := fun t => RpC χ st m A a T (γ t) (G t)) (fun t ht => ?_) (Set.left_mem_Icc.2 hse) h0
  obtain ⟨c, c1, c2, c3, c4⟩ := ch_rp hM χ hm2 hst hA ha (hr t (sub ht)) (hS t ht)
  obtain ⟨L, hL⟩ := c3 _ (hG t (sub ht)).1
  have n1 : 𝓝[Icc s e] t ≤ 𝓝[Icc 0 1] t := nhdsWithin_mono _ fun u hu => sub hu
  have t1 : Tendsto γ (𝓝[Icc s e] t) (𝓝 (γ t)) := (hγ t (sub ht)).mono_left n1
  by_cases hT : ∀ᶠ z' in 𝓝 (γ t), G t z' = ∑ l, (T l : ℂ) * c z' l
  · have hp : RpC χ st m A a T (γ t) (G t) := by
      unfold RpC; filter_upwards [hT, c.open_source.mem_nhds c1] with z' b1 b2 b3; rw [b1]; exact Finset.sum_congr rfl fun l _ => by rw [c2 z' b2 b3]
    filter_upwards [n1 (hG t (sub ht)).2, t1.eventually (Filter.Eventually.eventually_nhds hp)] with t' b1 b2
    exact ⟨fun _ => hp, fun _ => by unfold RpC; filter_upwards [b1, b2] with z' d1 d2 d3; rw [d1, d2 d3]⟩
  · have hn : ¬ RpC χ st m A a T (γ t) (G t) := fun h => hT (c4 T _ (hG t (sub ht)).1 h)
    filter_upwards [n1 (hG t (sub ht)).2, t1.eventually hL.eventually_nhds, t1.eventually (c.open_source.mem_nhds c1), self_mem_nhdsWithin] with t' b1 b2 b3 b4
    refine ⟨fun h => ?_, fun h => absurd h hn⟩
    exfalso
    obtain ⟨c', k1, k2, k3, k4⟩ := ch_rp hM χ hm2 hst hA ha (hr t' (sub b4)) (hS t' b4)
    have e1 := k4 T _ (hG t' (sub b4)).1 h
    have e2 := k4 L _ (hG t' (sub b4)).1 (by
      unfold RpC; filter_upwards [b1, b2, c.open_source.mem_nhds b3] with z' d1 d2 d3 d4; rw [d1, d2]; exact Finset.sum_congr rfl fun l _ => by rw [c2 z' d3 d4])
    have e3 : L = T := by
      have hop := c'.continuousAt_symm (c'.map_source k1)
      have hzero : ∀ᶠ y in 𝓝 (c' (γ t')), ∑ l, ((L l - T l : ℝ) : ℂ) * y l = 0 := by
        filter_upwards [hop.eventually (by rw [c'.left_inv k1]; exact e1.and e2), c'.open_target.mem_nhds (c'.map_source k1)] with y f1 f2
        have := f1.2.symm.trans f1.1
        rw [c'.right_inv f2, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        rw [← this]; exact Finset.sum_congr rfl fun l _ => by push_cast; ring
      funext i
      have q1 : Tendsto (fun ε : ℝ => c' (γ t') + (ε : ℂ) • (Pi.single i 1 : B → ℂ)) (𝓝[>] 0) (𝓝 (c' (γ t'))) := by
        have : Continuous fun ε : ℝ => c' (γ t') + (ε : ℂ) • (Pi.single i 1 : B → ℂ) := by fun_prop
        have := this.tendsto 0; rw [Complex.ofReal_zero, zero_smul, add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨ε, h2, h3⟩ := ((q1.eventually hzero).and self_mem_nhdsWithin).exists
      have hε : (0 : ℝ) < ε := h3
      have h7 : ∑ l, ((L l - T l : ℝ) : ℂ) * ((ε : ℂ) • (Pi.single i 1 : B → ℂ)) l = 0 := by
        have h6 := hzero.self_of_nhds
        have : ∑ l, ((L l - T l : ℝ) : ℂ) * (c' (γ t') + (ε : ℂ) • (Pi.single i 1 : B → ℂ)) l - ∑ l, ((L l - T l : ℝ) : ℂ) * c' (γ t') l = 0 := by rw [h2, h6, sub_zero]
        rw [← this, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by simp only [Pi.add_apply]; ring
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) fun h => absurd (Finset.mem_univ i) h] at h7
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, mul_eq_zero, Complex.ofReal_eq_zero] at h7
      rcases h7 with h7 | h7
      · linarith
      · exact absurd h7 hε.ne'
    exact hT (by rw [← e3]; exact hL)

include hM hst hm2 in
/-- the coordinates on the two sides of a wall -/
theorem wall_val {A A' : Finset Cl} {a a' : B → Cl} (ha : Lst A a) {j : B} (he : ∀ l, l ≠ j → a' l = a l) {c : Cl → ℝ} (hf : FANVM.Flp PP true A (a j) (a' j) A' c)
    {z : V × V} (hzA : z ∈ Stc χ st m A) (h0 : psiV χ st m z (a j) = 0) (h1 : 0 ≤ (QU χ st m A z (a j)).im) :
    z ∈ Stc χ st m A' ∧ QU χ st m A' z (a' j) = - QU χ st m A z (a j) ∧ ∀ l, l ≠ j → QU χ st m A' z (a' l) = QU χ st m A z (a l) + (c (a l) : ℂ) * QU χ st m A z (a j) := by
  have ime : ∀ A v, (PP).im A z v = (QU χ st m A z v).im := fun A v => by rw [QU_eq hM χ hm2 hst]; unfold PM.QA; simp
  have ree : ∀ A v, QU χ st m A z v = (psiV χ st m z v : ℂ) + Complex.I * ((PP).im A z v : ℝ) := fun A v => by rw [QU_eq hM χ hm2 hst]; rfl
  rw [Stc_eq hM χ hm2 hst] at hzA
  obtain ⟨B, hB⟩ := hzA
  obtain ⟨B', k1, k2, k3, k4⟩ := hf.at hB (ha.mem j) h0 (by rw [ime]; simpa [bsg] using h1)
  have k2' : psiV χ st m z (a' j) = 0 := k2
  refine ⟨by rw [Stc_eq hM χ hm2 hst]; exact ⟨B', k1⟩, ?_, fun l hl => ?_⟩
  · rw [ree, ree, k3, h0, k2']; push_cast; ring
  · rw [he l hl, ree A', ree A (a l), ree A (a j), k4 (a l) (Finset.mem_erase.2 ⟨fun e => hl (ha.1 e), ha.mem l⟩), h0]; push_cast; ring

include hM hst hm2 in
/-- the form of a real flat function changes at a wall by the numbers of the wall -/
theorem rp_wall {A A' : Finset Cl} (hA : A ∈ (PP).F) (hA' : A' ∈ (PP).F) {a a' : B → Cl} (ha : Lst A a) (ha' : Lst A' a') {j : B} (he : ∀ l, l ≠ j → a' l = a l) {c : Cl → ℝ} (hf : FANVM.Flp PP true A (a j) (a' j) A' c)
    {z : V × V} (hz : ¬ OnMir cs z) (hzA : z ∈ Stc χ st m A) (h0 : psiV χ st m z (a j) = 0) (h1 : 0 < (QU χ st m A z (a j)).im) {g : V × V → ℂ} (hg : Fl χ st m z g) {T : B → ℝ} (hT : RpC χ st m A a T z g) :
    RpC χ st m A' a' (fun l => if l = j then ∑ e ∈ Finset.univ.erase j, T e * c (a e) - T j else T l) z g := by
  obtain ⟨hz', w1, w2⟩ := wall_val hM χ hm2 hst ha he hf hzA h0 h1.le
  obtain ⟨c', k1, k2, k3, -⟩ := ch_rp hM χ hm2 hst hA' ha' hz hz'
  obtain ⟨L, hL⟩ := k3 g hg
  have hL' : RpC χ st m A' a' L z g := by unfold RpC; filter_upwards [hL, c'.open_source.mem_nhds k1] with z' b1 b2 b3; rw [b1]; exact Finset.sum_congr rfl fun l _ => by rw [k2 z' b2 b3]
  obtain ⟨J, j1, j2, j3⟩ := J_exC hM χ hm2 hst hA ha
  let w : B → ℂ := fun l => QU χ st m A z (a l)
  have hw : ∀ i, 0 ≤ (w i).re := fun i => by show 0 ≤ (QU χ st m _ z _).re; rw [QU_re']; exact (PP).psi0 z _
  have hwj : (w j).re = 0 := by show (QU χ st m _ z _).re = 0; rw [QU_re', h0]
  have hJ : J w = z := j3 z w ⟨hzA, fun _ => rfl⟩
  have main : ∀ u : B → ℂ, (∀ l, 0 ≤ (u l).re) → (u j).re = 0 → 0 ≤ (u j).im → ∑ l, (T l : ℂ) * u l = ∑ l, (L l : ℂ) * (if l = j then - u j else u l + (c (a l) : ℂ) * u j) := by
    intro u u1 u2 u3
    have e1 : Tendsto (fun ε : ℝ => J (w + (ε : ℂ) • u)) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun ε : ℝ => J (w + (ε : ℂ) • u) := j1.comp (by fun_prop)
      have := this.tendsto 0; rw [Complex.ofReal_zero, zero_smul, add_zero, hJ] at this
      exact this.mono_left nhdsWithin_le_nhds
    have key : ∀ᶠ z' in 𝓝 z, z' ∈ Stc χ st m A → psiV χ st m z' (a j) = 0 → 0 ≤ (QU χ st m A z' (a j)).im → ∑ l, (T l : ℂ) * QU χ st m A z' (a l) - ∑ l, (L l : ℂ) * (if l = j then - QU χ st m A z' (a j) else QU χ st m A z' (a l) + (c (a l) : ℂ) * QU χ st m A z' (a j)) = 0 := by
      filter_upwards [hT, hL'] with z' b1 b2 b3 b4 b5
      obtain ⟨d1, d2, d3⟩ := wall_val hM χ hm2 hst ha he hf b3 b4 b5
      rw [← b1 b3, b2 d1, sub_eq_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with h
      · rw [h, d2]
      · rw [d3 l h]
    obtain ⟨ε, h2, h3⟩ := ((e1.eventually key).and self_mem_nhdsWithin).exists
    have hε : (0 : ℝ) < ε := h3
    have h4 := j2 (w + (ε : ℂ) • u) fun l => by
      have := mul_nonneg hε.le (u1 l); simp; linarith [hw l]
    have h5 := h2 h4.1 (by rw [← QU_re' χ st m A, h4.2]; simp [hwj, u2]) (by rw [h4.2]; have := mul_nonneg hε.le u3; simp; linarith [show 0 < (w j).im from h1])
    have h6 := key.self_of_nhds hzA h0 h1.le
    simp only [h4.2] at h5
    have h7 : (ε : ℂ) * (∑ l, (T l : ℂ) * u l - ∑ l, (L l : ℂ) * (if l = j then - u j else u l + (c (a l) : ℂ) * u j)) = 0 := by
      rw [← sub_eq_zero.2 (h5.trans h6.symm), mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      show _ = (_ * (w l + ε * u l) - _ * (if l = j then _ else _)) - (_ * w l - _ * (if l = j then - w j else w l + _ * w j))
      split_ifs
      · show _ = (_ * (w l + ε * u l) - _ * (-(w j + ε * u j))) - _; ring
      · show _ = (_ * (w l + ε * u l) - _ * (w l + ε * u l + _ * (w j + ε * u j))) - _; ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left (by exact_mod_cast hε.ne'))
  have q1 : ∀ i, i ≠ j → L i = T i := fun i hi => by
    have := main (Pi.single i 1) (fun l => by by_cases h : l = i <;> [subst h; skip] <;> simp [Pi.single_apply, *]) (by simp [Pi.single_apply, hi.symm]) (by simp [Pi.single_apply, hi.symm])
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) fun h => absurd (Finset.mem_univ i) h, Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_apply, hl, hi.symm]) fun h => absurd (Finset.mem_univ i) h] at this
    simp [hi, hi.symm, Pi.single_apply] at this
    exact_mod_cast this.symm
  have q2 : L j = ∑ e ∈ Finset.univ.erase j, T e * c (a e) - T j := by
    have := main (Complex.I • Pi.single j 1) (fun l => by by_cases h : l = j <;> [subst h; skip] <;> simp [Pi.single_apply, *]) (by simp) (by simp)
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) fun h => absurd (Finset.mem_univ j) h, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_eq_left rfl] at this
    have e2 : ∑ l ∈ Finset.univ.erase j, (L l : ℂ) * (if l = j then - (Complex.I • (Pi.single j 1 : B → ℂ)) j else (Complex.I • (Pi.single j 1 : B → ℂ)) l + (c (a l) : ℂ) * (Complex.I • (Pi.single j 1 : B → ℂ)) j) = Complex.I * ((∑ e ∈ Finset.univ.erase j, T e * c (a e) : ℝ) : ℂ) := by
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := (Finset.mem_erase.1 hl).1
      rw [ite_eq_right hl', q1 l hl']; simp [Pi.single_apply, hl']; ring
    rw [e2] at this
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
    have h3 : Complex.I * ((T j : ℂ) + L j - ((∑ e ∈ Finset.univ.erase j, T e * c (a e) : ℝ) : ℂ)) = 0 := by linear_combination this
    have h4 := (mul_eq_zero.1 h3).resolve_left Complex.I_ne_zero
    have h5 : T j + L j - ∑ e ∈ Finset.univ.erase j, T e * c (a e) = 0 := by exact_mod_cast h4
    linarith
  have : (fun l => if l = j then ∑ e ∈ Finset.univ.erase j, T e * c (a e) - T j else T l) = L := funext fun l => by
    split_ifs with h
    · rw [h, q2]
    · rw [q1 l h]
  rw [this]; exact hL'

end A

end PLZ5
