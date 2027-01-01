/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import all Library.ThirdParty.Extra.AlgebraicTopology.Sphere.BouquetCohomology
import all Library.ThirdParty.Topology.WedgeSum
public import Library.MilnorTools.HeqOfHomotopic
public import Library.MilnorTools.PathConnOfNull
public import Library.MilnorTools.ConeDense
public import Library.MilnorTools.SphereNotContr
public import Library.MilnorTools.CRootInj
public import Library.MilnorTools.EvalSmul
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroup.WedgeSum
public import Library.MilnorTools.InnerSmulSmul

@[expose] public section

/-!
# The arc of the period map and the rotations of the period cone (Section 4.1)

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Section 4.1, equations (4.1) and (4.2). (4.1): for `z ∈ C_1` and `0 ≤ t ≤ π/2`, `e^(it/κ) Ψ(z) = Ψ(cos t · z + sin t · ζz)`. (4.2): if `x` and `ux` are in the period cone and `|u| = 1`, then `u^D = 1`.

HAND PROOF of `arc`.
1. Let `x` be a regular point with `z = Ψ⁻¹(x) = ∑ λ_a ρ_1(a)`, `a` in a facet `A` (`EXTENDM.arc_reg`). As `ζ ρ_1(a) = ρ_2(a)`, the points `r(t) = cos t · z + sin t · ζz` are in the cone of the pair `(A, A)` with coordinates at least `0`. The flat coordinates of `r(t)` are `e^(it)` times those of `z`. The flat functions have degree `κ`, so on the path `e^(it/κ) x` the flat coordinates are also `e^(it)` times the first values. The set of the `t` with `Ψ⁻¹(e^(it/κ) x) = r(t)` is closed and contains `0`. The flat coordinates are local coordinates, so with each `t < π/2` it contains the points to the right of `t`. So it is `[0, π/2]`.
2. Both sides are continuous in `x`, and the regular points are dense in the period cone. So the formula holds on the whole cone.

HAND PROOF of `circ`.
1. (`circ0`) Let `x` and `e^(ib) x` be in the period cone, `0 ≤ b ≤ π/D`. As `κ π/D = π/2`, (4.1) with `t = κb` gives `Ψ⁻¹(e^(ib) x) = cos(κb) z + sin(κb) ζz`. A point of `C_1` has no part in the second copy of the fan. So `sin(κb) ζz = 0`. As `z ≠ 0`, `sin(κb) = 0` and `b = 0`.
2. The period cone is stable under the `D`-th roots of unity. Put `d = 2π/D`, and write `u = e^(ijd) e^(ib)` with an integer `j` and `0 ≤ b < d`. Then `e^(ib) x` is in the cone. If `b ≤ π/D`, then `b = 0` by step 1. If `b > π/D`, the points `e^(ib) x` and `e^(i(d-b)) e^(ib) x = e^(id) x` are both in the cone and `0 < d - b < π/D`, which contradicts step 1. So `b = 0` and `u^D = 1`.

FIDELITY STATEMENT. `W` is finite and irreducible, `m ≥ 2`, and `Φ'` is any map with `IsHolForm`; Theorem 3.5 gives such a map, the inverse of `Ψ`. `SETCMP.KC cs χ st m Φ'` is the period cone `Ψ(C_1)` without `0`. `(kap cs).symm (Ps Φ' z)` is `Ψ⁻¹(z)` as a pair of real vectors, `ze χ m` is the multiplication by `ζ`, `EXTENDM.ka χ m` is `κ`, `m * χ.order + 2` is `D`.
Differences: (4.1) is read through the inverse of `Ψ`, and the point `z = 0`, where it is trivial, is not included. (4.2) has no difference.
The readers' verdicts are in CORRESPONDENCE.md at Section 4.1.
-/


set_option autoImplicit false

noncomputable section

namespace MILROT

open Set Topology Function Metric ContinuousMap N3REC N3LAT HXP3T95HT

section Dom

variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [DistribMulAction G Z] [SMulCommClass G ℝ Z] [ContinuousConstSMul G Z]

instance subCCS (U : SubMulAction G Z) : ContinuousConstSMul G U := ⟨fun g => Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _⟩

/-- an invariant gauge: the sum of the norms of the translates -/
def gau (G : Type) [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [DistribMulAction G Z] (z : Z) : ℝ := letI := Fintype.ofFinite G; ∑ g : G, ‖g • z‖

omit [NormedSpace ℝ Z] [SMulCommClass G ℝ Z] in
theorem gau_cont : Continuous (gau G : Z → ℝ) := by
  letI := Fintype.ofFinite G
  exact continuous_finsetSum _ fun g _ => (continuous_const_smul g).norm

omit [NormedSpace ℝ Z] [SMulCommClass G ℝ Z] [ContinuousConstSMul G Z] in
theorem gau_ge (z : Z) : ‖z‖ ≤ gau G z := by
  letI := Fintype.ofFinite G
  have h := Finset.single_le_sum (f := fun g : G => ‖g • z‖) (fun g _ => norm_nonneg _) (Finset.mem_univ (1 : G))
  rw [one_smul] at h; exact h

omit [NormedSpace ℝ Z] [SMulCommClass G ℝ Z] [ContinuousConstSMul G Z] in
theorem gau_smul (h : G) (z : Z) : gau G (h • z) = gau G z := by
  letI := Fintype.ofFinite G
  unfold gau
  simp only [← mul_smul]
  exact Equiv.sum_comp (Equiv.mulRight h) fun g => ‖g • z‖

omit [NormedSpace ℝ Z] [SMulCommClass G ℝ Z] [ContinuousConstSMul G Z] in
theorem gau_zero : gau G (0 : Z) = 0 := by unfold gau; simp

/-- the inclusion of invariant sets -/
def inc {Q U : SubMulAction G Z} (h : ∀ x ∈ Q, x ∈ U) : C(Q, U) := ⟨fun x => ⟨x.1, h x.1 x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- **DOMINATION.** `U` is an open invariant set of a linear representation and `Q ⊆ U` a compact invariant set. The inclusion of `Q` in `U` factors, up to a `G`-homotopy, through the realization of a finite complex with an action of `G`. -/
theorem domin (U Q : SubMulAction G Z) (hU : IsOpen (U : Set Z)) (hQ : IsCompact (Q : Set Z)) (hQU : ∀ x ∈ Q, x ∈ U) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : MulAction G V) (K : Finset (Finset V)) (_ : GInv G K), F1.IsComplex K ∧
      ∃ (p : C(R K, U)) (i : C(Q, R K)), Eqv G p ∧ Eqv G i ∧ GHo G (p.comp i) (inc hQU) := by
  classical
  obtain ⟨ε, hε, hεU⟩ := hQ.exists_thickening_subset_open hU hQU
  have hb : ∀ x ∈ Q, ball x ε ⊆ (U : Set Z) := fun x hx => (ball_subset_thickening hx ε).trans hεU
  obtain ⟨t, htQ, ht⟩ := hQ.elim_nhds_subcover (fun c => {x : Z | gau G (x - c) < ε}) fun c hc =>
    (isOpen_lt (gau_cont.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds (by simp [gau_zero, hε])
  let T : SubMulAction G Z := ⟨{z | ∃ g : G, ∃ c ∈ t, z = g • c}, fun h z ⟨g, c, hc, hz⟩ => ⟨h * g, c, hc, by rw [hz, mul_smul]⟩⟩
  have hTf : (T : Set Z).Finite := by
    have : (T : Set Z) = ⋃ g : G, (fun c => g • c) '' (t : Set Z) := by
      ext z; constructor
      · rintro ⟨g, c, hc, rfl⟩; exact mem_iUnion.2 ⟨g, c, hc, rfl⟩
      · intro h; obtain ⟨g, c, hc, rfl⟩ := mem_iUnion.1 h; exact ⟨g, c, hc, rfl⟩
    rw [this]; exact Set.finite_iUnion fun g => t.finite_toSet.image _
  have : Finite T := hTf
  letI : Fintype T := Fintype.ofFinite T
  let K : Finset (Finset T) := Finset.univ.filter fun s => convexHull ℝ (Subtype.val '' (s : Set T)) ⊆ (U : Set Z)
  have hK : ∀ s : Finset T, s ∈ K ↔ convexHull ℝ (Subtype.val '' (s : Set T)) ⊆ (U : Set Z) := fun s => by simp [K]
  have hinv : GInv G K := ⟨fun g s hs => (hK _).2 (by
    have e : (Subtype.val '' ((s.image (g • ·) : Finset T) : Set T) : Set Z) = (DistribSMul.toLinearMap ℝ Z g) '' (Subtype.val '' (s : Set T)) := by
      ext z; constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
        exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨g • w, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hw), rfl⟩
    rw [e, ← LinearMap.image_convexHull]
    rintro _ ⟨z, hz, rfl⟩
    exact U.smul_mem g ((hK s).1 hs hz))⟩
  have hcx : F1.IsComplex K := ⟨(hK _).2 (by simp), fun s hs u hu => (hK _).2 ((convexHull_mono (image_mono (Finset.coe_subset.2 hu))).trans ((hK s).1 hs))⟩
  let p0 : R K → Z := fun x => ∑ v : T, x.1 v • (v : Z)
  have p0c : Continuous p0 := continuous_finsetSum _ fun v _ => ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  have p0U : ∀ x : R K, p0 x ∈ (U : Set Z) := fun x => by
    obtain ⟨h0, h1, s, hs, h2⟩ := mem_co.1 x.2
    refine (hK s).1 hs ?_
    have e : p0 x = ∑ v ∈ s, x.1 v • (v : Z) := (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [h2 v hv, zero_smul]).symm
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun v _ => h0 v) ?_ fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    rw [← h1]; exact Finset.sum_subset (Finset.subset_univ s) fun v _ hv => h2 v hv
  have p0g : ∀ (g : G) (x : R K), p0 (g • x) = g • p0 x := fun g x => by
    change ∑ v : T, x.1 (g⁻¹ • v) • (v : Z) = g • ∑ v : T, x.1 v • (v : Z)
    rw [Finset.smul_sum, ← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm T)]
    refine Finset.sum_congr rfl fun v _ => ?_
    change x.1 (g⁻¹ • g • v) • ((g • v : T) : Z) = _
    rw [inv_smul_smul, smul_comm]; rfl
  let w : Q → T → ℝ := fun x v => max 0 (ε - gau G (x.1 - v.1))
  have w0 : ∀ x v, 0 ≤ w x v := fun x v => le_max_left _ _
  have wc : ∀ v, Continuous fun x => w x v := fun v => continuous_const.max (continuous_const.sub (gau_cont.comp (continuous_subtype_val.sub continuous_const)))
  have wne : ∀ x v, w x v ≠ 0 → gau G (x.1 - v.1) < ε := fun x v h => by
    by_contra h'
    exact h (max_eq_left (by linarith [not_lt.1 h']))
  have wpos : ∀ x, 0 < ∑ v, w x v := fun x => by
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 (ht x.2)
    have h1 : gau G (x.1 - c) < ε := hx
    have h2 : 0 < w x ⟨c, 1, c, hc, (one_smul G c).symm⟩ := lt_max_of_lt_right (sub_pos.2 h1)
    exact h2.trans_le (Finset.single_le_sum (fun v _ => w0 x v) (Finset.mem_univ _))
  have wg : ∀ (g : G) x v, w (g • x) (g • v) = w x v := fun g x v => by
    change max 0 (ε - gau G (g • x.1 - g • v.1)) = _
    rw [← smul_sub, gau_smul]
  have i0m : ∀ x : Q, (fun v => w x v / ∑ v, w x v) ∈ HXP3T95HW.Coord K := fun x => by
    refine mem_co.2 ⟨fun v => div_nonneg (w0 x v) (wpos x).le, by rw [← Finset.sum_div, div_self (wpos x).ne'], Finset.univ.filter fun v => w x v ≠ 0, (hK _).2 ?_, fun v hv => ?_⟩
    · refine (convexHull_min ?_ (convex_ball x.1 ε)).trans (hb x.1 x.2)
      rintro _ ⟨v, hv, rfl⟩
      have h1 := wne x v (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
      rw [mem_ball, dist_comm, dist_eq_norm]
      exact (gau_ge _).trans_lt h1
    · have : w x v = 0 := by simpa using hv
      rw [this, zero_div]
  let i : C(Q, R K) := ⟨fun x => ⟨_, i0m x⟩, Continuous.subtype_mk (continuous_pi fun v => (wc v).div (continuous_finsetSum _ fun v _ => wc v) fun x => (wpos x).ne') _⟩
  have sg : ∀ (g : G) x, ∑ v, w (g • x) v = ∑ v, w x v := fun g x => by
    rw [← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm T)]
    exact Finset.sum_congr rfl fun v _ => wg g x v
  have ig : Eqv G i := fun g x => Subtype.ext (funext fun v => by
    change w (g • x) v / ∑ v, w (g • x) v = w x (g⁻¹ • v) / ∑ v, w x v
    rw [sg, ← wg g x (g⁻¹ • v), smul_inv_smul])
  have near : ∀ x : Q, p0 (i x) ∈ ball x.1 ε := fun x => by
    have e : p0 (i x) = ∑ v ∈ Finset.univ.filter fun v => w x v ≠ 0, (i x).1 v • (v : Z) := (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
      have : w x v = 0 := by simpa using hv
      change (w x v / ∑ v, w x v) • (v : Z) = 0
      rw [this, zero_div, zero_smul]).symm
    rw [e]
    refine (convex_ball x.1 ε).sum_mem (fun v _ => div_nonneg (w0 x v) (wpos x).le) ?_ fun v hv => ?_
    · have h1 : ∑ v, w x v / ∑ v, w x v = 1 := by rw [← Finset.sum_div, div_self (wpos x).ne']
      rw [← h1]
      exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
        have : w x v = 0 := by simpa using hv
        change w x v / ∑ v, w x v = 0
        rw [this, zero_div]
    · have h1 := wne x v (Finset.mem_filter.1 hv).2
      rw [mem_ball, dist_comm, dist_eq_norm]
      exact (gau_ge _).trans_lt h1
  let p : C(R K, U) := ⟨fun x => ⟨p0 x, p0U x⟩, p0c.subtype_mk _⟩
  refine ⟨T, inferInstance, inferInstance, inferInstance, K, hinv, hcx, p, i, fun g x => Subtype.ext (p0g g x), ig, ⟨⟨⟨fun q => ⟨(1 - q.1.1) • p0 (i q.2) + q.1.1 • q.2.1, ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩, fun g s x => ?_⟩⟩
  · exact hb q.2.1 q.2.2 ((convex_ball q.2.1 ε) (near q.2) (mem_ball_self hε) (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring))
  · refine Continuous.subtype_mk ?_ _
    have := p0c.comp i.continuous
    fun_prop
  · exact Subtype.ext (by change (1 - (0 : ℝ)) • p0 (i x) + (0 : ℝ) • x.1 = p0 (i x); simp)
  · exact Subtype.ext (by change (1 - (1 : ℝ)) • p0 (i x) + (1 : ℝ) • x.1 = x.1; simp)
  · refine Subtype.ext ?_
    change (1 - s.1) • p0 (i (g • x)) + s.1 • (g • x.1) = g • ((1 - s.1) • p0 (i x) + s.1 • x.1)
    rw [ig, p0g, smul_add, smul_comm g, smul_comm g]

end Dom

end MILROT

end

noncomputable section

namespace MILROT

open Set Topology Function Metric ContinuousMap N3REC N3LAT HXP3T95HT TauCeti Topology.RelCWComplex

section Inv

variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [DistribMulAction G Z] [SMulCommClass G ℝ Z] [ContinuousConstSMul G Z]

/-- the realization of the chains of a finite complex has no cells of high dimension -/
theorem chc_dim {V : Type} [Fintype V] [DecidableEq V] (K : Finset (Finset V)) :
    ∀ n ≥ Fintype.card (Fc K), IsEmpty (@cell _ _ (univ : Set (AbstractSimplicialComplex.Realization (ChC K))) ∅ (@Topology.CWComplex.instRelCWComplex _ _ _ (AbstractSimplicialComplex.realizationCWComplex (ChC K))) n) := fun n hn => ⟨fun e => by
  let c : AbstractSimplicialComplex.RealizationCell (ChC K) n := e
  have h1 := c.2
  have h2 := Finset.card_le_univ c.1.1
  omega⟩

theorem GHo.refl {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B] (f : C(A, B)) (hf : Eqv G f) : GHo G f f :=
  ⟨ContinuousMap.Homotopy.refl f, fun g t x => hf g x⟩

/-- **THE RIGHT INVERSE.** `X` is any space with an action of `G`, `U` an open invariant set of a linear representation that is `G`-homotopic into a compact invariant part `Q`.
A `G`-map `f : X → U` that is a weak homotopy equivalence on each fixed set and has a left `G`-homotopy inverse `r` is a `G`-homotopy equivalence with the inverse `r`. -/
theorem right_inv {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] (U Q : SubMulAction G Z) (hU : IsOpen (U : Set Z)) (hQ : IsCompact (Q : Set Z)) (hQU : ∀ x ∈ Q, x ∈ U)
    (h : C(U, Q)) (hh : Eqv G h) (hi : GHo G ((inc hQU).comp h) (ContinuousMap.id U)) (f : C(X, U)) (hf : Eqv G f) (hw : ∀ H : Subgroup G, (fxm f hf H).IsWeakHomotopyEquivalence)
    (r : C(U, X)) (hr : Eqv G r) (hrf : GHo G (r.comp f) (ContinuousMap.id X)) : GHo G (f.comp r) (ContinuousMap.id U) := by
  obtain ⟨V, _, _, _, K, _, hK, p, i, hp, hie, hpi⟩ := domin U Q hU hQ hQU
  obtain ⟨s, s', hs, hs', -, hss⟩ := subdiv (G := G) hK
  letI := AbstractSimplicialComplex.realizationCWComplex (ChC K)
  have hM := sub_skel (C := (univ : Set (AbstractSimplicialComplex.Realization (ChC K)))) _ (chc_dim K)
  have hps : Eqv G (p.comp s) := fun g x => by change p (s (g • x)) = g • p (s x); rw [hs, hp]
  obtain ⟨k', hk', hfk⟩ := helpG (ncwO (G := G) (ChC K)).eca f hf hw _ hM rfl (p.comp s) hps
  let u : C(U, X) := k'.comp (s'.comp (i.comp h))
  have hih : Eqv G (i.comp h) := fun g x => by change i (h (g • x)) = g • i (h x); rw [hh, hie]
  have hsih : Eqv G (s'.comp (i.comp h)) := fun g x => by change s' ((i.comp h) (g • x)) = g • s' ((i.comp h) x); rw [hih, hs']
  have hu : Eqv G u := fun g x => by change k' ((s'.comp (i.comp h)) (g • x)) = g • k' ((s'.comp (i.comp h)) x); rw [hsih, hk']
  have e1 : GHo G (f.comp u) (ContinuousMap.id U) := by
    have a1 : GHo G ((f.comp k').comp (s'.comp (i.comp h))) ((p.comp s).comp (s'.comp (i.comp h))) := hfk.right _ hsih
    have a2 : GHo G (p.comp ((s.comp s').comp (i.comp h))) (p.comp ((ContinuousMap.id _).comp (i.comp h))) := (hss.right _ hih).left p hp
    have a3 : GHo G ((p.comp i).comp h) ((inc hQU).comp h) := hpi.right h hh
    exact a1.trans (a2.trans (a3.trans hi))
  have e2 : GHo G u r := by
    have b1 : GHo G ((r.comp f).comp u) ((ContinuousMap.id X).comp u) := hrf.right u hu
    have b2 : GHo G (r.comp (f.comp u)) (r.comp (ContinuousMap.id U)) := e1.left r hr
    exact b1.symm.trans b2
  exact (e2.left f hf).symm.trans e1

end Inv

end MILROT

end

noncomputable section

namespace MILROT

open Set Topology Function Metric ContinuousMap N3REC

section Push

variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
  [DistribMulAction G Z] [SMulCommClass G ℝ Z] [SMulCommClass G ℂ Z] [ContinuousConstSMul G Z]

/-- **A good form** as a function: homogeneous of degree `D ≠ 0`, invariant, continuously differentiable, and `0` is its only critical point. -/
structure GoodF (G : Type) [Group G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [DistribMulAction G Z] (D : ℕ) (F : Z → ℂ) : Prop where
  hD : D ≠ 0
  hom : ∀ (c : ℂ) z, F (c • z) = c ^ D * F z
  inv : ∀ (g : G) z, F (g • z) = F z
  dif : ContDiff ℂ 1 F
  crit : ∀ z, fderiv ℂ F z = 0 → z = 0

variable {D : ℕ} {F : Z → ℂ} (hF : GoodF G D F)

theorem GoodF.zero {G : Type} [Group G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [DistribMulAction G Z] {D : ℕ} {F : Z → ℂ} (hF : GoodF G D F) : F 0 = 0 := by
  have := hF.hom 0 0
  rwa [zero_smul, zero_pow hF.hD, zero_mul] at this

include hF in
theorem GoodF.homR (r : ℝ) (z : Z) : F (r • z) = ((r ^ D : ℝ) : ℂ) * F z := by
  have h := hF.hom (r : ℂ) z
  rw [show (r : ℂ) • z = r • z from algebraMap_smul ℂ r z] at h
  rw [h]; push_cast; rfl

theorem gau_real (r : ℝ) (hr : 0 ≤ r) (z : Z) : gau G (r • z) = r * gau G z := by
  letI := Fintype.ofFinite G
  unfold gau
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [smul_comm, norm_smul, Real.norm_of_nonneg hr]

theorem gau_pos {z : Z} (hz : z ≠ 0) : 0 < gau G z := (norm_pos_iff.2 hz).trans_le (gau_ge z)

/-- the open set `Re F > 0` -/
def GoodF.U : SubMulAction G Z := ⟨{z | 0 < (F z).re}, fun g z hz => by change 0 < (F (g • z)).re; rw [hF.inv]; exact hz⟩

theorem GoodF.U_open : IsOpen (hF.U : Set Z) := isOpen_lt continuous_const (Complex.continuous_re.comp hF.dif.continuous)

theorem GoodF.U_ne {z : Z} (hz : z ∈ hF.U) : z ≠ 0 := fun h => by
  have : 0 < (F z).re := hz
  rw [h, hF.zero] at this; simp at this

include hF in
theorem GoodF.re_real (r : ℝ) (z : Z) : (F (r • z)).re = r ^ D * (F z).re := by rw [hF.homR, Complex.re_ofReal_mul]

theorem GoodF.U_scale {r : ℝ} (hr : 0 < r) {z : Z} (hz : z ∈ hF.U) : r • z ∈ hF.U := by
  change 0 < (F (r • z)).re
  rw [hF.re_real]; exact mul_pos (pow_pos hr D) hz

include hF in
theorem GoodF.fd (g : G) (z y : Z) : fderiv ℂ F z (g⁻¹ • y) = fderiv ℂ F (g • z) y := by
  let L : Z →L[ℂ] Z := ⟨DistribSMul.toLinearMap ℂ Z g, continuous_const_smul g⟩
  have h1 : HasFDerivAt F (fderiv ℂ F (L z)) (L z) := (hF.dif.differentiable one_ne_zero _).hasFDerivAt
  have h2 : HasFDerivAt (F ∘ L) ((fderiv ℂ F (L z)).comp L) z := h1.comp z L.hasFDerivAt
  have h3 : F ∘ L = F := funext fun z => hF.inv g z
  rw [h3] at h2
  rw [h2.fderiv]
  change fderiv ℂ F (L z) (g • g⁻¹ • y) = _
  rw [smul_inv_smul]; rfl

/-- the field along the conjugate gradient -/
def v0 (F : Z → ℂ) (z : Z) : Z := ∑ i, (starRingEnd ℂ) (fderiv ℂ F z (Module.finBasis ℂ Z i)) • Module.finBasis ℂ Z i

/-- its average over the group -/
def vf (G : Type) [Group G] [Finite G] [DistribMulAction G Z] (F : Z → ℂ) (z : Z) : Z := letI := Fintype.ofFinite G; ∑ g : G, g⁻¹ • v0 F (g • z)

include hF in
theorem GoodF.v0c : Continuous (v0 F) := by
  have h : Continuous fun z => fderiv ℂ F z := hF.dif.continuous_fderiv one_ne_zero
  exact continuous_finsetSum _ fun i _ => (Complex.continuous_conj.comp (h.clm_apply continuous_const)).smul continuous_const

include hF in
theorem GoodF.vfc : Continuous (vf G F) := by
  letI := Fintype.ofFinite G
  exact continuous_finsetSum _ fun g _ => (continuous_const_smul g⁻¹).comp (hF.v0c.comp (continuous_const_smul g))

theorem vf_smul (h : G) (z : Z) : vf G F (h • z) = h • vf G F z := by
  letI := Fintype.ofFinite G
  unfold vf
  rw [Finset.smul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) (Equiv.sum_comp (Equiv.mulRight h) fun g => h • g⁻¹ • v0 F (g • z))
  change g⁻¹ • v0 F (g • h • z) = h • (g * h)⁻¹ • v0 F ((g * h) • z)
  rw [mul_inv_rev, mul_smul h⁻¹, smul_inv_smul, mul_smul]

include hF in
theorem GoodF.v0pos {z : Z} (hz : z ≠ 0) : 0 < (fderiv ℂ F z (v0 F z)).re := by
  have e : fderiv ℂ F z (v0 F z) = ((∑ i, Complex.normSq (fderiv ℂ F z (Module.finBasis ℂ Z i)) : ℝ) : ℂ) := by
    unfold v0
    rw [map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm, Complex.mul_conj]
  rw [e, Complex.ofReal_re]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) fun h0 => hz (hF.crit z ?_)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).1 h0.symm
  refine ContinuousLinearMap.coe_injective ((Module.finBasis ℂ Z).ext fun i => ?_)
  exact Complex.normSq_eq_zero.1 (h1 i (Finset.mem_univ i))

include hF in
theorem GoodF.vpos {z : Z} (hz : z ≠ 0) : 0 < (fderiv ℂ F z (vf G F z)).re := by
  letI := Fintype.ofFinite G
  unfold vf
  rw [map_sum, Complex.re_sum]
  refine Finset.sum_pos (fun g _ => ?_) ⟨1, Finset.mem_univ _⟩
  rw [hF.fd]
  exact hF.v0pos fun h => hz ((smul_eq_zero_iff_eq g).1 h)

/-- the compact part of the gauge sphere where `Re F ≥ 0` -/
def GoodF.C (hF : GoodF G D F) : Set Z := {z | gau G z = 1 ∧ 0 ≤ (F z).re}

theorem GoodF.C_ne {z : Z} (hz : z ∈ hF.C) : z ≠ 0 := fun h => by
  have := hz.1; rw [h, gau_zero] at this; exact zero_ne_one this

theorem GoodF.C_compact : IsCompact hF.C := by
  have : ProperSpace Z := FiniteDimensional.proper ℂ Z
  refine (isCompact_closedBall (0 : Z) 1).of_isClosed_subset ((isClosed_eq gau_cont continuous_const).inter (isClosed_le continuous_const (Complex.continuous_re.comp hF.dif.continuous))) fun z hz => ?_
  rw [mem_closedBall, dist_zero_right, ← hz.1]; exact gau_ge z

/-- **THE PUSH**: for a small `t > 0` the field moves the compact part into `Re F > 0`. -/
theorem GoodF.push : ∃ t0 : ℝ, 0 < t0 ∧ ∀ z ∈ hF.C, ∀ t, 0 < t → t ≤ t0 → 0 < (F (z + t • vf G F z)).re := by
  have hc : Continuous fun q : ℝ × Z => (fderiv ℂ F (q.2 + q.1 • vf G F q.2) (vf G F q.2)).re := by
    have h : Continuous fun z => fderiv ℂ F z := hF.dif.continuous_fderiv one_ne_zero
    have h1 := hF.vfc
    exact Complex.continuous_re.comp ((h.comp (continuous_snd.add (continuous_fst.smul (h1.comp continuous_snd)))).clm_apply (h1.comp continuous_snd))
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ hF.C, 0 < (fderiv ℂ F (z + t • vf G F z) (vf G F z)).re := by
    refine hF.C_compact.eventually_forall_of_forall_eventually fun z hz => ?_
    have h2 : 0 < (fderiv ℂ F (z + (0 : ℝ) • vf G F z) (vf G F z)).re := by rw [zero_smul, add_zero]; exact hF.vpos (hF.C_ne hz)
    exact hc.continuousAt.eventually (lt_mem_nhds h2)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ / 2, half_pos hδ, fun z hz t ht ht' => ?_⟩
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (F (z + s • vf G F z)).re) (fderiv ℂ F (z + s • vf G F z) (vf G F z)).re s := fun s => by
    have a1 : HasFDerivAt F (fderiv ℂ F (z + s • vf G F z)) (z + s • vf G F z) := (hF.dif.differentiable one_ne_zero _).hasFDerivAt
    have a2 : HasDerivAt (fun s : ℝ => z + s • vf G F z) (vf G F z) s := by
      simpa using ((hasDerivAt_id s).smul_const (vf G F z)).const_add z
    have a3 := (a1.restrictScalars ℝ).comp_hasDerivAt s a2
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s a3
  have hm : StrictMonoOn (fun s : ℝ => (F (z + s • vf G F z)).re) (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s).deriv]
    refine h2 ?_ z hz
    rw [dist_zero_right, Real.norm_of_nonneg hs.1.le]; linarith [hs.2]
  have h3 := hm (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht
  have h4 : 0 ≤ (F z).re := hz.2
  simp only [zero_smul, add_zero] at h3
  exact h4.trans_lt h3

/-- **THE COMPACT PART.** `{Re F > 0}` is `G`-homotopic, inside itself, into a compact invariant part. -/
theorem GoodF.compact_part : ∃ (Q : SubMulAction G Z) (hQU : ∀ x ∈ Q, x ∈ hF.U), IsCompact (Q : Set Z) ∧ ∃ h : C(hF.U, Q), Eqv G h ∧ GHo G ((inc hQU).comp h) (ContinuousMap.id hF.U) := by
  haveI : SMulCommClass ℝ G Z := SMulCommClass.symm G ℝ Z
  obtain ⟨t0, ht0, hp⟩ := hF.push
  let T : Z → Z := fun z => z + t0 • vf G F z
  have Tc : Continuous T := continuous_id.add (hF.vfc.const_smul t0)
  have Tg : ∀ (g : G) z, T (g • z) = g • T z := fun g z => by
    change g • z + t0 • vf G F (g • z) = g • (z + t0 • vf G F z)
    rw [vf_smul, smul_add, smul_comm g t0]
  have Cg : ∀ (g : G) z, z ∈ hF.C → g • z ∈ hF.C := fun g z hz => ⟨by rw [gau_smul]; exact hz.1, by rw [hF.inv]; exact hz.2⟩
  let Q : SubMulAction G Z := ⟨T '' hF.C, fun g z ⟨y, hy, hyz⟩ => ⟨g • y, Cg g y hy, by rw [Tg, hyz]⟩⟩
  have hQU : ∀ x ∈ Q, x ∈ hF.U := fun x ⟨y, hy, hyx⟩ => by rw [← hyx]; exact hp y hy t0 ht0 le_rfl
  let nz : Z → Z := fun z => (gau G z)⁻¹ • z
  have nzg : ∀ (g : G) z, nz (g • z) = g • nz z := fun g z => by change (gau G (g • z))⁻¹ • g • z = g • (gau G z)⁻¹ • z; rw [gau_smul, smul_comm g]
  have gp : ∀ z : hF.U, 0 < gau G z.1 := fun z => gau_pos (hF.U_ne z.2)
  have nzU : ∀ z : hF.U, nz z.1 ∈ hF.U := fun z => hF.U_scale (inv_pos.2 (gp z)) z.2
  have nzC : ∀ z : hF.U, nz z.1 ∈ hF.C := fun z => ⟨by change gau G ((gau G z.1)⁻¹ • z.1) = 1; rw [gau_real _ (inv_nonneg.2 (gp z).le), inv_mul_cancel₀ (gp z).ne'], (nzU z).le⟩
  have nzc : Continuous fun z : hF.U => nz z.1 := ((gau_cont.comp continuous_subtype_val).inv₀ fun z => (gp z).ne').smul continuous_subtype_val
  let h : C(hF.U, Q) := ⟨fun z => ⟨T (nz z.1), nz z.1, nzC z, rfl⟩, (Tc.comp nzc).subtype_mk _⟩
  have hh : Eqv G h := fun g z => Subtype.ext (by change T (nz (g • z.1)) = g • T (nz z.1); rw [nzg, Tg])
  let n1 : C(hF.U, hF.U) := ⟨fun z => ⟨nz z.1, nzU z⟩, nzc.subtype_mk _⟩
  refine ⟨Q, hQU, hF.C_compact.image Tc, h, hh, GHo.trans (f' := n1) ?_ ?_⟩
  · refine ⟨⟨⟨fun q => ⟨nz q.2.1 + ((1 - q.1.1) * t0) • vf G F (nz q.2.1), ?_⟩, ?_⟩, fun z => ?_, fun z => ?_⟩, fun g s z => ?_⟩
    · rcases (sub_nonneg.2 q.1.2.2 : (0 : ℝ) ≤ 1 - q.1.1).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_smul, add_zero]; exact nzU q.2
      · exact hp _ (nzC q.2) _ (mul_pos h0 ht0) (by nlinarith [q.1.2.1])
    · refine Continuous.subtype_mk ?_ _
      have a1 : Continuous fun q : unitInterval × hF.U => nz q.2.1 := nzc.comp continuous_snd
      exact a1.add (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).smul (hF.vfc.comp a1))
    · exact Subtype.ext (by change nz z.1 + ((1 - (0 : ℝ)) * t0) • vf G F (nz z.1) = nz z.1 + t0 • vf G F (nz z.1); rw [sub_zero, one_mul])
    · exact Subtype.ext (by change nz z.1 + ((1 - (1 : ℝ)) * t0) • vf G F (nz z.1) = nz z.1; rw [sub_self, zero_mul, zero_smul, add_zero])
    · refine Subtype.ext ?_
      change nz (g • z.1) + ((1 - s.1) * t0) • vf G F (nz (g • z.1)) = g • (nz z.1 + ((1 - s.1) * t0) • vf G F (nz z.1))
      rw [nzg, vf_smul, smul_add, smul_comm g ((1 - s.1) * t0)]
  · have hr : ∀ (s : unitInterval) (z : hF.U), 0 < (1 - s.1) * (gau G z.1)⁻¹ + s.1 := fun s z => by
      rcases (s.2.1).eq_or_lt with h0 | h0
      · rw [← h0]; simpa using gp z
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) (inv_nonneg.2 (gp z).le)) h0
    refine ⟨⟨⟨fun q => ⟨((1 - q.1.1) * (gau G q.2.1)⁻¹ + q.1.1) • q.2.1, hF.U_scale (hr q.1 q.2) q.2.2⟩, ?_⟩, fun z => ?_, fun z => ?_⟩, fun g s z => ?_⟩
    · refine Continuous.subtype_mk ?_ _
      have a1 : Continuous fun q : unitInterval × hF.U => (gau G q.2.1)⁻¹ := (gau_cont.comp (continuous_subtype_val.comp continuous_snd)).inv₀ fun q => (gp q.2).ne'
      have a2 : Continuous fun q : unitInterval × hF.U => q.1.1 := continuous_subtype_val.comp continuous_fst
      exact (((continuous_const.sub a2).mul a1).add a2).smul (continuous_subtype_val.comp continuous_snd)
    · exact Subtype.ext (by change ((1 - (0 : ℝ)) * (gau G z.1)⁻¹ + 0) • z.1 = (gau G z.1)⁻¹ • z.1; rw [sub_zero, one_mul, add_zero])
    · exact Subtype.ext (by change ((1 - (1 : ℝ)) * (gau G z.1)⁻¹ + 1) • z.1 = z.1; rw [sub_self, zero_mul, zero_add, one_smul])
    · refine Subtype.ext ?_
      change ((1 - s.1) * (gau G (g • z.1))⁻¹ + s.1) • g • z.1 = g • ((1 - s.1) * (gau G z.1)⁻¹ + s.1) • z.1
      rw [gau_smul, smul_comm g]

end Push

end MILROT

end

noncomputable section

namespace MILROT

open Set Topology Function Metric ContinuousMap N3REC

/-- the factor `w ^ (-(1-s)/D)` -/
def ex (D : ℕ) (s : ℝ) (w : ℂ) : ℂ := w ^ (((-(1 - s) / D : ℝ)) : ℂ)

theorem ex_pow {D : ℕ} (hD : D ≠ 0) {w : ℂ} (h0 : w ≠ 0) (s : ℝ) : ex D s w ^ D * w = w ^ (s : ℂ) := by
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
  unfold ex
  rw [← Complex.cpow_nat_mul]
  have e : (D : ℂ) * (((-(1 - s) / D : ℝ)) : ℂ) = (s : ℂ) - 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_div_cancel₀ _ hD']; push_cast; ring
  rw [e, Complex.cpow_sub _ _ h0, Complex.cpow_one, div_mul_cancel₀ _ h0]

theorem re_pow {w : ℂ} (hw : 0 < w.re) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 < (w ^ (s : ℂ)).re := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have ha := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have e : (Complex.log w * (s : ℂ)).im = s * Complex.arg w := by rw [mul_comm, Complex.im_ofReal_mul, Complex.log_im]
  rw [e]
  constructor <;> nlinarith [ha.1, ha.2]

theorem ex_one (D : ℕ) (w : ℂ) : ex D 1 w = 1 := by unfold ex; simp

theorem ex_w1 (D : ℕ) (s : ℝ) : ex D s 1 = 1 := by unfold ex; exact Complex.one_cpow _

theorem ex_cont (D : ℕ) {T : Type} [TopologicalSpace T] {s : T → ℝ} {w : T → ℂ} (hs : Continuous s) (hw : Continuous w) (h : ∀ t, 0 < (w t).re) : Continuous fun t => ex D (s t) (w t) := by
  unfold ex
  exact hw.cpow (Complex.continuous_ofReal.comp ((continuous_const.sub hs).neg.div_const _)) fun t => Complex.mem_slitPlane_iff.2 (Or.inl (h t))

section Lev

variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
  [DistribMulAction G Z] [SMulCommClass G ℝ Z] [SMulCommClass G ℂ Z] [ContinuousConstSMul G Z] {D : ℕ} {F : Z → ℂ} (hF : GoodF G D F)

/-- the level `F = 1` -/
def GoodF.M : SubMulAction G Z := ⟨{z | F z = 1}, fun g z hz => by change F (g • z) = 1; rw [hF.inv]; exact hz⟩

theorem GoodF.M_U : ∀ z ∈ hF.M, z ∈ hF.U := fun z hz => by
  change 0 < (F z).re
  rw [show F z = 1 from hz]; simp

theorem GoodF.lam_mem {z : Z} (hz : z ∈ hF.U) : ex D 0 (F z) • z ∈ hF.M := by
  have h : 0 < (F z).re := hz
  change F (ex D 0 (F z) • z) = 1
  rw [hF.hom, ex_pow hF.hD (fun h0 => by rw [h0] at h; simp at h)]; simp

theorem GoodF.lam_c : Continuous fun z : hF.U => ex D 0 (F z.1) • z.1 :=
  (ex_cont D continuous_const (hF.dif.continuous.comp continuous_subtype_val) fun z => z.2).smul continuous_subtype_val

/-- the map `z ↦ F(z)^(-1/D) z` of `Re F > 0` onto the level -/
def GoodF.lam : C(hF.U, hF.M) := ⟨fun z => ⟨ex D 0 (F z.1) • z.1, hF.lam_mem z.2⟩, hF.lam_c.subtype_mk _⟩

theorem GoodF.lam_eqv : Eqv G hF.lam := fun g z => Subtype.ext (by
  change ex D 0 (F (g • z.1)) • g • z.1 = g • ex D 0 (F z.1) • z.1
  rw [hF.inv, smul_comm g])

/-- the inclusion of the level in `Re F > 0` is a `G`-homotopy equivalence with the inverse `lam` -/
theorem GoodF.lam_inc : hF.lam.comp (inc hF.M_U) = ContinuousMap.id hF.M := ContinuousMap.ext fun z => Subtype.ext (by
  change ex D 0 (F z.1) • z.1 = z.1
  rw [show F z.1 = 1 from z.2, ex_w1, one_smul])

theorem GoodF.inc_lam : GHo G ((inc hF.M_U).comp hF.lam) (ContinuousMap.id hF.U) := by
  refine ⟨⟨⟨fun q => ⟨ex D q.1.1 (F q.2.1) • q.2.1, ?_⟩, ?_⟩, fun z => ?_, fun z => ?_⟩, fun g s z => ?_⟩
  · have h : 0 < (F q.2.1).re := q.2.2
    change 0 < (F (ex D q.1.1 (F q.2.1) • q.2.1)).re
    rw [hF.hom, ex_pow hF.hD (fun h0 => by rw [h0] at h; simp at h)]
    exact re_pow h q.1.2.1 q.1.2.2
  · exact Continuous.subtype_mk ((ex_cont D (continuous_subtype_val.comp continuous_fst) (hF.dif.continuous.comp (continuous_subtype_val.comp continuous_snd)) fun q => q.2.2).smul (continuous_subtype_val.comp continuous_snd)) _
  · rfl
  · exact Subtype.ext (by change ex D 1 (F z.1) • z.1 = z.1; rw [ex_one, one_smul])
  · refine Subtype.ext ?_
    change ex D s.1 (F (g • z.1)) • g • z.1 = g • ex D s.1 (F z.1) • z.1
    rw [hF.inv, smul_comm g]

theorem GoodF.U_M : GEquiv G hF.U hF.M :=
  ⟨hF.lam, inc hF.M_U, hF.lam_eqv, fun _ _ => rfl, hF.inc_lam, by rw [hF.lam_inc]; exact ⟨ContinuousMap.Homotopy.refl _, fun _ _ _ => rfl⟩⟩

/-- **THE CORE.** `K` is an invariant set with `Re F > 0` on it, and a `G`-retract of `{Re F > 0}`. If the inclusion of `K` in `{Re F > 0}` is a weak homotopy equivalence on each fixed set,
then `z ↦ F(z)^(-1/D) z` is a `G`-homotopy equivalence of `K` with the level `F = 1`. -/
theorem GoodF.core (K : SubMulAction G Z) (hK : ∀ z ∈ K, z ∈ hF.U) (r : C(hF.U, K)) (hr : Eqv G r) (hrK : ∀ z : K, r ⟨z.1, hK z.1 z.2⟩ = z)
    (hw : ∀ H : Subgroup G, (fxm (inc hK) (fun _ _ => rfl) H).IsWeakHomotopyEquivalence) :
    ∃ f' : C(hF.M, K), Eqv G f' ∧ GHo G (f'.comp (hF.lam.comp (inc hK))) (ContinuousMap.id K) ∧ GHo G ((hF.lam.comp (inc hK)).comp f') (ContinuousMap.id hF.M) := by
  obtain ⟨Q, hQU, hQ, h, hh, hi⟩ := hF.compact_part
  have e0 : r.comp (inc hK) = ContinuousMap.id K := ContinuousMap.ext hrK
  have h1 : GHo G ((inc hK).comp r) (ContinuousMap.id hF.U) := right_inv hF.U Q hF.U_open hQ hQU h hh hi (inc hK) (fun _ _ => rfl) hw r hr (by rw [e0]; exact ⟨ContinuousMap.Homotopy.refl _, fun _ _ _ => rfl⟩)
  have hi1 : Eqv G (inc hF.M_U) := fun _ _ => rfl
  have hiK : Eqv G (inc hK) := fun _ _ => rfl
  have hrM : Eqv G (r.comp (inc hF.M_U)) := fun g x => hr g (inc hF.M_U x)
  refine ⟨r.comp (inc hF.M_U), hrM, ?_, ?_⟩
  · have a1 : GHo G (r.comp (((inc hF.M_U).comp hF.lam).comp (inc hK))) (r.comp ((ContinuousMap.id _).comp (inc hK))) := (hF.inc_lam.right _ hiK).left r hr
    have a2 : r.comp ((ContinuousMap.id _).comp (inc hK)) = ContinuousMap.id K := e0
    rw [a2] at a1; exact a1
  · have a1 : GHo G (hF.lam.comp (((inc hK).comp r).comp (inc hF.M_U))) (hF.lam.comp ((ContinuousMap.id _).comp (inc hF.M_U))) := (h1.right _ hi1).left _ hF.lam_eqv
    have a2 : hF.lam.comp ((ContinuousMap.id _).comp (inc hF.M_U)) = ContinuousMap.id _ := hF.lam_inc
    rw [a2] at a1; exact a1

end Lev

end MILROT

end

noncomputable section

namespace MILROT

open Set Topology Function ContinuousMap N3REC N3LAT TauCeti

open scoped ContinuousMap

/-- the wedge has the property: a self-map with a left homotopy inverse is a homotopy equivalence -/
def HopfW (N k : ℕ) : Prop := ∀ a b : C(Wdg N k, Wdg N k), (b.comp a).Homotopic (ContinuousMap.id _) → ∃ e : Wdg N k ≃ₕ Wdg N k, e.toFun = a

/-- **THE RETRACT LEMMA**, relative to `HopfW`: two spaces of the homotopy type of one finite wedge, a map with a left homotopy inverse -/
theorem ret_he {N k : ℕ} (hW : HopfW N k) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (hX : Nonempty (X ≃ₕ Wdg N k)) (hY : Nonempty (Y ≃ₕ Wdg N k)) (f : C(X, Y)) (r : C(Y, X))
    (h : (r.comp f).Homotopic (ContinuousMap.id X)) : ∃ e : X ≃ₕ Y, e.toFun = f := by
  obtain ⟨u⟩ := hX
  obtain ⟨v⟩ := hY
  have rf : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (g : C(A, B)), g.Homotopic g := fun g => ContinuousMap.Homotopic.refl g
  have h1 : ((u.toFun.comp (r.comp v.invFun)).comp (v.toFun.comp (f.comp u.invFun))).Homotopic (ContinuousMap.id _) := by
    have a1 : ((u.toFun.comp r).comp ((v.invFun.comp v.toFun).comp (f.comp u.invFun))).Homotopic ((u.toFun.comp r).comp ((ContinuousMap.id Y).comp (f.comp u.invFun))) :=
      (rf _).comp (v.left_inv.comp (rf _))
    have a2 : (u.toFun.comp ((r.comp f).comp u.invFun)).Homotopic (u.toFun.comp ((ContinuousMap.id X).comp u.invFun)) := (rf _).comp (h.comp (rf _))
    exact (a1.trans a2).trans u.right_inv
  obtain ⟨e, he⟩ := hW _ _ h1
  refine heq_of_homotopic ((u.trans e).trans v.symm) f ?_
  change f.Homotopic (v.invFun.comp (e.toFun.comp u.toFun))
  rw [he]
  have b1 : ((v.invFun.comp v.toFun).comp (f.comp (u.invFun.comp u.toFun))).Homotopic ((ContinuousMap.id Y).comp (f.comp (ContinuousMap.id X))) := v.left_inv.comp ((rf f).comp u.left_inv)
  exact b1.symm

/-- dimension at least two: homology and the theorem of Whitehead -/
theorem hopf_ge_two (N k : ℕ) (hk : 2 ≤ k) : HopfW N k := by
  intro a b hab
  have : SimplyConnectedSpace (Wdg N k) := TopCat.simplyConnectedSpace_sphereWedge_const _ hk
  have : CWType (Wdg N k) := TopCat.cwType_sphereWedge _
  refine exists_homotopyEquiv_of_singularHomologyMap_int a fun j hj => ?_
  have hw := wf_of_equiv N k hk (Wdg N k) ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  have h1 : ∀ x : Hh j (Wdg N k), hh j b (hh j a x) = x := fun x => by
    rw [← hh_comp]
    have h2 : hh j (b.comp a) = hh j (ContinuousMap.id (Wdg N k)) := by
      unfold hh; rw [ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ j hab]
    rw [h2, hh_id]
  change Bijective (hh j a)
  by_cases hjk : j = k
  · subst hjk
    obtain ⟨e⟩ := hw.top
    have hf : Module.Finite ℤ (Hh j (Wdg N j)) := Module.Finite.equiv e.symm.toIntLinearEquiv
    have h3 : Injective (hh j b) := OrzechProperty.injective_of_surjective_endomorphism (hh j b).toIntLinearMap fun x => ⟨_, h1 x⟩
    exact ⟨fun x y h => by rw [← h1 x, h, h1], fun y => ⟨hh j b y, h3 (h1 _)⟩⟩
  · have hz := hw.zero j (by omega) hjk
    exact ⟨fun x y _ => by rw [hz x, hz y], fun y => ⟨0, by rw [map_zero, hz y]⟩⟩

/-- dimension zero: finite discrete spaces -/
theorem hopf_zero (N : ℕ) : HopfW N 0 := by
  intro a b hab
  have hT : T2Space (Wdg N 0) := TopCat.t2Space_sphereWedge _
  have hF : Finite (Wdg N 0) := by
    let x : ∀ i : Fin N, TopCat.sphere.{0} 0 := fun i => TopCat.sphereBasepoint.{0} 0
    have h0 : Finite (TopCat.sphere.{0} 0) := by
      have h1 : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1).Finite := by
        refine Set.Finite.subset (Set.toFinite {EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (-1 : ℝ)}) fun v hv => ?_
        have h2 : |v 0| = 1 := by
          rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs] at hv
          exact hv
        rcases (abs_eq zero_le_one).1 h2 with h | h
        · left; ext i; rw [show i = 0 from Fin.ext (by omega), h]; simp
        · right; ext i; rw [show i = 0 from Fin.ext (by omega), h]; simp
      have : Finite (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) := h1
      exact inferInstanceAs (Finite (ULift _))
    refine Finite.of_surjective (fun o : Option (Fin N × TopCat.sphere.{0} 0) => (o.elim (WedgeSum.base x) fun p => WedgeSum.incl x p.1 p.2 : WedgeSum x)) fun w => ?_
    exact WedgeSum.ind (x := x) (p := fun w => ∃ o : Option (Fin N × TopCat.sphere.{0} 0), (o.elim (WedgeSum.base x) fun p => WedgeSum.incl x p.1 p.2) = w) ⟨none, rfl⟩ (fun i y => ⟨some (i, y), rfl⟩) w
  have hD : DiscreteTopology (Wdg N 0) := inferInstance
  have key : ∀ z, b (a z) = z := fun z => by
    obtain ⟨H⟩ := hab
    have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval) (f := fun t => H (t, z)) (by fun_prop) (x := 0) (y := 1)
    simpa using h
  have hinj : Injective a := fun x y h => by rw [← key x, h, key]
  have hb := Finite.injective_iff_bijective.1 hinj
  let e := Equiv.ofBijective a hb
  exact ⟨(Homeomorph.mk e (continuous_of_discreteTopology) (continuous_of_discreteTopology)).toHomotopyEquiv, rfl⟩

end MILROT

end

noncomputable section

namespace MILROT

open Metric Module Set F1 F74 FANSPHERE P5C511S ROTHTY ROTCM F16

open scoped ContinuousMap

section Half

variable {U ι V : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [LinearOrder V] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}

/-- the cone over the faces inside `A0`, without 0, in linear coordinates `L` -/
def Kc (ρ : ι → U) (Φ : Finset (Finset ι)) (A0 : Finset ι) {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] (L : E ≃ₗ[ℝ] N) : Set N :=
  {x | x ≠ 0 ∧ ∃ c ∈ Φ, c ⊆ A0 ∧ ((L.symm x : E) : U) ∈ coneOf ρ c}

theorem cone_pos {c : Finset ι} {x : U} (hx : x ∈ coneOf ρ c) {r : ℝ} (hr : 0 ≤ r) : r • x ∈ coneOf ρ c := by
  obtain ⟨l, h, rfl⟩ := hx
  exact ⟨fun a => r * l a, fun a ha => mul_nonneg hr (h a ha), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [mul_smul]⟩

theorem Kc_pos {A0 : Finset ι} {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] {L : E ≃ₗ[ℝ] N} {x : N} (hx : x ∈ Kc ρ Φ A0 L) {r : ℝ} (hr : 0 < r) : r • x ∈ Kc ρ Φ A0 L := by
  obtain ⟨h, c, hc, h1, h2⟩ := hx
  exact ⟨smul_ne_zero hr.ne' h, c, hc, h1, by rw [map_smul, Submodule.coe_smul]; exact cone_pos h2 hr.le⟩

theorem half_real (h : IsCompleteFan E ρ Φ) {K : Finset (Finset V)} (hK : IsComplex K) (f : V ↪ ι) {A0 : Finset ι} (e0 : induced Φ A0 = K.image (Finset.map f))
    {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] (L : E ≃ₗ[ℝ] N) : Nonempty (P7C55S.Realization K ≃ₕ ↥(Kc ρ Φ A0 L)) := by
  classical
  obtain ⟨g0⟩ := real_map f hK
  rw [← e0] at g0
  let g1 := (S9Top.realHomeo (induced_cx h.1 A0)).toHomotopyEquiv
  obtain ⟨e, -, hec⟩ := radial h L
  have hsub : ∀ t, t ∈ P5C511S.Realization (induced Φ A0) → t ∈ P5C511S.Realization Φ := fun t ⟨a, c, hc, b⟩ => ⟨a, c, (Finset.mem_filter.1 hc).1, b⟩
  let inc : S9Top.R (induced Φ A0) → ↥(P5C511S.Realization Φ) := fun t => ⟨t.1, hsub _ t.2⟩
  have hinc : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
  have hF : ∀ t, (e (inc t) : N) ∈ Kc ρ Φ A0 L := fun t => by
    obtain ⟨-, c, hc, hz, -⟩ := t.2
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    obtain ⟨z, h1, h2⟩ := (hec c hc1 (inc t)).1 hz
    refine ⟨fun h0 => ?_, c, hc1, hc2, by rw [h2, L.symm_apply_apply]; exact h1⟩
    have := (e (inc t)).2
    rw [h0] at this; simp at this
  let F : C(S9Top.R (induced Φ A0), ↥(Kc ρ Φ A0 L)) := ⟨fun t => ⟨e (inc t), hF t⟩, (continuous_subtype_val.comp (e.continuous.comp hinc)).subtype_mk _⟩
  have hs : ∀ x : ↥(Kc ρ Φ A0 L), ‖x.1‖⁻¹ • x.1 ∈ sphere (0 : N) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 x.2.1)]
  let τ : ↥(Kc ρ Φ A0 L) → ↥(P5C511S.Realization Φ) := fun x => e.symm ⟨‖x.1‖⁻¹ • x.1, hs x⟩
  have hτ : Continuous τ := e.symm.continuous.comp (Continuous.subtype_mk ((continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.2 x.2.1).smul continuous_subtype_val) _)
  have het : ∀ x, (e (τ x) : N) = ‖x.1‖⁻¹ • x.1 := fun x => by simp only [τ, e.apply_symm_apply]
  have hG : ∀ x, (τ x).1 ∈ P5C511S.Realization (induced Φ A0) := fun x => by
    obtain ⟨hx0, c, hc, h1, h2⟩ := x.2
    have hz : ∀ a ∉ c, (τ x).1 a = 0 := (hec c hc (τ x)).2 ⟨L.symm (‖x.1‖⁻¹ • x.1), by rw [map_smul, Submodule.coe_smul]; exact cone_pos h2 (inv_nonneg.2 (norm_nonneg _)), by rw [het, L.apply_symm_apply]⟩
    obtain ⟨t0, d, hd, hzd, hsum⟩ := (τ x).2
    refine ⟨t0, c, Finset.mem_filter.2 ⟨hc, h1⟩, hz, ?_⟩
    rw [← hsum, ← Finset.sum_subset (Finset.inter_subset_left : c ∩ d ⊆ c) fun a h3 h4 => hzd a fun h5 => h4 (Finset.mem_inter.2 ⟨h3, h5⟩),
      ← Finset.sum_subset (Finset.inter_subset_right : c ∩ d ⊆ d) fun a h3 h4 => hz a fun h5 => h4 (Finset.mem_inter.2 ⟨h5, h3⟩)]
  let G : C(↥(Kc ρ Φ A0 L), S9Top.R (induced Φ A0)) := ⟨fun x => ⟨(τ x).1, hG x⟩, (continuous_subtype_val.comp hτ).subtype_mk _⟩
  have hGF : G.comp F = ContinuousMap.id _ := ContinuousMap.ext fun t => Subtype.ext (by
    change (e.symm ⟨‖(e (inc t) : N)‖⁻¹ • (e (inc t) : N), _⟩).1 = t.1
    have h1 : (⟨‖(e (inc t) : N)‖⁻¹ • (e (inc t) : N), hs ⟨e (inc t), hF t⟩⟩ : sphere (0 : N) 1) = e (inc t) := Subtype.ext (by
      change ‖(e (inc t) : N)‖⁻¹ • (e (inc t) : N) = _
      rw [mem_sphere_zero_iff_norm.1 (e (inc t)).2, inv_one, one_smul])
    rw [h1, e.symm_apply_apply])
  have hFG : (F.comp G).Homotopic (ContinuousMap.id _) := line_homotopic _ _ fun x s hs' => by
    have h1 : ((F.comp G) x : N) = ‖x.1‖⁻¹ • x.1 := by
      change (e (inc ⟨(τ x).1, hG x⟩) : N) = _
      rw [← het]
    have h2 : (1 - s) • ((F.comp G) x : N) + s • ((ContinuousMap.id ↥(Kc ρ Φ A0 L)) x : N) = ((1 - s) * ‖x.1‖⁻¹ + s) • x.1 := by
      rw [h1, add_smul, mul_smul]; rfl
    rw [h2]
    refine Kc_pos x.2 ?_
    have h3 : 0 < ‖x.1‖⁻¹ := inv_pos.2 (norm_pos_iff.2 x.2.1)
    rcases hs'.1.eq_or_lt with h4 | h4
    · rw [← h4]; simpa using h3
    · have := mul_nonneg (sub_nonneg.2 hs'.2) h3.le
      linarith
  exact ⟨g0.trans (g1.trans ⟨F, G, by rw [hGF], hFG⟩)⟩

end Half

section Orb

open FUSSRED

variable {U κ V : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder V] {ρ : Cop Bool V → U} {Φ : Finset (Finset (Cop Bool V))}

attribute [local instance] FUSSRED.Cop.linearOrder F16.AtomOf.linearOrder

/-- a point of the space of the orbit fan lies in the cone over the first copy if and only if it lies in the cone of a face with atoms of the first copy -/
theorem orb_cone (h : IsCompleteFan ⊤ ρ Φ) (𝒯 : Set (Bool → V → V)) {E' : Submodule ℝ U} (hT : IsCompleteFan E' (orbitSum ρ) (orbitS Φ (lft '' 𝒯))) {z : U} (hz : z ∈ E') :
    (∃ c ∈ orbitS Φ (lft '' 𝒯), c ⊆ hf Φ 𝒯 false ∧ z ∈ coneOf (orbitSum ρ) c) ↔ ∃ s : Finset V, s.image (Cop.mk false) ∈ Φ ∧ z ∈ coneOf ρ (s.image (Cop.mk false)) := by
  classical
  have hd : ∀ c ∈ orbitS Φ (lft '' 𝒯), Set.PairwiseDisjoint (c : Set (AtomOf (Cop Bool V))) AtomOf.val := fun c hc => ROTCM.disj h.1 (mem_orbitS.1 hc).1
  constructor
  · rintro ⟨c, hc, h1, l, hl, rfl⟩
    have hu := (mem_orbitS.1 hc).2
    have e1 : ((c.biUnion AtomOf.val).image Cop.vx).image (Cop.mk false) = c.biUnion AtomOf.val := by
      rw [Finset.image_image]
      refine (Finset.image_congr (g := id) fun a ha => ?_).trans Finset.image_id
      obtain ⟨A, hA, hA'⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 ha)
      have := (mem_hf0.1 (h1 hA)).2 a hA'
      obtain ⟨b, v⟩ := a
      change b = false at this
      subst this; rfl
    refine ⟨(c.biUnion AtomOf.val).image Cop.vx, by rw [e1]; exact hu, ?_⟩
    rw [e1, sum_cf (hd c hc)]
    refine ⟨cf c l, fun a _ => Finset.sum_nonneg fun A hA => ?_, rfl⟩
    split_ifs
    exacts [hl A hA, le_rfl]
  · rintro ⟨s, hs, hz1⟩
    obtain ⟨c, hc, l, hl, hzl⟩ := hT.2.2.2.2 z hz
    let c' := c.filter fun A => 0 < l A
    have hc' : c' ∈ orbitS Φ (lft '' 𝒯) := hT.1.2 c hc _ (Finset.filter_subset _ _)
    have hzl' : z = ∑ A ∈ c', l A • orbitSum ρ A := by
      rw [hzl]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun A hA h2 => ?_).symm
      have : l A = 0 := le_antisymm (not_lt.1 fun h3 => h2 (Finset.mem_filter.2 ⟨hA, h3⟩)) (hl A hA)
      rw [this, zero_smul]
    have hu := (mem_orbitS.1 hc').2
    have h2 := hzl'
    rw [sum_cf (hd c' hc')] at h2
    have hz2 : z ∈ coneOf ρ (c'.biUnion AtomOf.val) := ⟨cf c' l, fun a _ => Finset.sum_nonneg fun A hA => by
      split_ifs
      exacts [(Finset.mem_filter.1 hA).2.le, le_rfl], h2⟩
    have hz3 : z ∈ coneOf ρ (c'.biUnion AtomOf.val ∩ s.image (Cop.mk false)) := by
      rw [← h.2.2.2.1 _ hu _ hs]; exact ⟨hz2, hz1⟩
    obtain ⟨m, -, hm⟩ := hz3
    have h3 : ∑ a ∈ c'.biUnion AtomOf.val, cf c' l a • ρ a = ∑ a ∈ c'.biUnion AtomOf.val, (if a ∈ s.image (Cop.mk false) then m a else 0) • ρ a := by
      rw [← h2, hm]
      refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left (fun a ha => ?_) fun a ha => ?_
      · rw [ite_eq_right fun h4 => (Finset.mem_sdiff.1 ha).2 (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 ha).1, h4⟩), zero_smul]
      · rw [ite_eq_left (Finset.mem_inter.1 ha).2]
    refine ⟨c', hc', fun A hA => ?_, l, fun A hA => (Finset.mem_filter.1 hA).2.le, hzl'⟩
    refine mem_hf0.2 ⟨(ROTHOM.mem_verts_iff hT.1).2 (hT.1.2 _ hc' _ (Finset.singleton_subset_iff.2 hA)), fun a ha => ?_⟩
    have ha' := Finset.mem_biUnion.2 ⟨A, hA, ha⟩
    have h4 := eq_of (h.2.2.1 _ hu) h3 ha'
    rw [cf_eq (hd c' hc') l hA ha] at h4
    by_contra h5
    rw [ite_eq_right] at h4
    · exact absurd h4 (Finset.mem_filter.1 hA).2.ne'
    · intro h6
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h6
      exact h5 rfl

end Orb

end MILROT

end

noncomputable section

namespace MILROT

open Module F1 F16 F74 F18 FUSS P1OF ROTCM FUSSRAY ROTHTY

open scoped ContinuousMap

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem cone_image {U V : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder V] (ρ : FUSSRED.Cop Bool V → U) (b : Bool) (s : Finset V) (z : U) :
    z ∈ coneOf ρ (s.image (FUSSRED.Cop.mk b)) ↔ z ∈ coneOf (fun v => ρ ⟨b, v⟩) s := by
  classical
  have hi : Set.InjOn (FUSSRED.Cop.mk b) (s : Set V) := fun x _ y _ h => congrArg FUSSRED.Cop.vx h
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨fun v => l ⟨b, v⟩, fun v hv => hl _ (Finset.mem_image_of_mem _ hv), by rw [Finset.sum_image hi]⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨fun a => l a.vx, fun a ha => ?_, by rw [Finset.sum_image hi]⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    exact hl v hv

section Parts

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ}

include hχ in
/-- the fixed part of the cone over the first copy, without 0, has the homotopy type of the complex of the rotation rows -/
theorem real_rowsM (hm : 2 ≤ m) (D : Set Q.G) (H : Set (ℕ × Q.G)) {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] (L : eigS χ m (fixSet Q.cs D) H ≃ₗ[ℝ] N) :
    Nonempty (P7C55S.Realization (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) ≃ₕ
      ↥{x : N | x ≠ 0 ∧ ∃ s ∈ P1OF.cpfL Q.cs χ m, ((L.symm x : eigS χ m (fixSet Q.cs D) H) : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) ∈ coneOf (fun v => ray χ m false v) s}) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨Φ, hF, -⟩ := FUSSFAN.p_fan Q.B Q.G Q.M Q.cs Q.irr χ m hm
  let H' : Set (ℕ × Q.G) := ((fun g => ((0 : ℕ), g)) '' D) ∪ H
  have hD : (fun g => R3EVEN.fuAct Q.cs g) '' D ∪ rotT χ m '' H = rotT χ m '' H' := by
    rw [Set.image_union, Set.image_image]; rfl
  have hK : orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H) = orbitS (P1OF.cpfL Q.cs χ m) (rotT χ m '' H') := by
    rw [FUSSRED.orbitS_part (FUSSRED.mem_on Q hχ hm1 D), hD]
  let ℋ : Set ((FUSSRED.Cop Bool (FussVtx Q.B) → FUSSRED.Cop Bool (FussVtx Q.B)) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))) :=
    (fun p => (FUSSRED.lft fun _ => rotT χ m p, FUSSRED.lin Q (-FUSSRED.ang Q χ m p.1) p.2)) '' H'
  have hT := traceS hF.1 ℋ
    (by
      rintro _ ⟨p, _, rfl⟩ c hc ⟨b, v⟩ ha
      exact FUSSRED.ray_row' Q hχ hm1 b p (FUSSRED.fan_vert Q hχ hm1 hF hc ha))
    (by
      rintro _ ⟨p, _, rfl⟩ c hc
      exact FUSSRED.fan_rot Q hF p hc)
  have e1 : Prod.fst '' ℋ = FUSSRED.lft '' ((fun T => fun _ : Bool => T) '' (rotT χ m '' H')) := by simp only [ℋ, Set.image_image]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ℋ, LinearMap.ker (σ - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) = eigS χ m (fixSet Q.cs D) H := by
    ext z
    rw [fix_iff, mem_eigS, FUSSRED.mem_YC]
    constructor
    · intro h
      have h' : ∀ p ∈ H', FUSSRED.lin Q (-FUSSRED.ang Q χ m p.1) p.2 z = z := fun p hp => h.2 _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨fun g hg => ?_, fun p hp => (FUSSRED.lin_fix Q _ _ z).1 (h' p (Or.inr hp))⟩
      have := (FUSSRED.lin_fix Q _ _ z).1 (h' (0, g) (Or.inl ⟨g, hg, rfl⟩))
      rw [this]; unfold FUSSRED.ang; rw [rotL_apply]; simp
    · rintro ⟨h1, h2⟩
      refine ⟨Submodule.mem_top, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine (FUSSRED.lin_fix Q _ _ z).2 ?_
      rcases hp with ⟨g, hg, rfl⟩ | hp
      · rw [h1 g hg]; unfold FUSSRED.ang; rw [rotL_apply]; simp
      · exact h2 p hp
  rw [e1, e2] at hT
  have hcx := cpf_cx Q hχ hm1
  have i0 := half_eqM (𝒯 := (fun T => fun _ : Bool => T) '' (rotT χ m '' H')) hF.1.1 hF.2.1 false
  rw [FUSSRED.at_const, ← hK] at i0
  have hKc : IsComplex (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) := hK ▸ orbitS_isComplex hcx
  obtain ⟨e⟩ := half_real hT hKc (FUSSRED.atomEmb false) i0 L
  have e3 : Kc (orbitSum fun a : FUSSRED.Cop Bool (FussVtx Q.B) => ray χ m a.cp a.vx) (orbitS Φ (FUSSRED.lft '' ((fun T => fun _ : Bool => T) '' (rotT χ m '' H'))))
      (FUSSRED.hf Φ ((fun T => fun _ : Bool => T) '' (rotT χ m '' H')) false) L =
      {x : N | x ≠ 0 ∧ ∃ s ∈ P1OF.cpfL Q.cs χ m, ((L.symm x : eigS χ m (fixSet Q.cs D) H) : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) ∈ coneOf (fun v => ray χ m false v) s} := by
    ext x
    refine and_congr Iff.rfl ?_
    refine (orb_cone hF.1 _ hT (L.symm x).2).trans (exists_congr fun s => and_congr (hF.2.1 false s) ?_)
    exact cone_image (fun a : FUSSRED.Cop Bool (FussVtx Q.B) => ray χ m a.cp a.vx) false s _
  rw [e3] at e
  exact ⟨e⟩

end Parts

end MILROT

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open ODDPLAN (IsPkg IsSt)

open scoped ContinuousMap

theorem cone_sum {U ι α : Type} [AddCommGroup U] [Module ℝ U] (ρ : ι → U) (c : Finset ι) (t : Finset α) (g : α → ι) (hg : ∀ a ∈ t, g a ∈ c) (l : α → ℝ) (hl : ∀ a ∈ t, 0 ≤ l a) :
    ∑ a ∈ t, l a • ρ (g a) ∈ coneOf ρ c := by
  classical
  refine ⟨fun i => ∑ a ∈ t with g a = i, l a, fun i _ => Finset.sum_nonneg fun a ha => hl a (Finset.mem_filter.1 ha).1, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

section Cone

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- the cone over the first copy, with the vertices of `CPF^(m)(W)` as pairs (label, vector) -/
theorem cone1_iff (z : V × V) : toVC cs z ∈ SETCMP.Cone1 cs χ st m ↔ ∃ s ∈ P1OF.cpfL cs χ m, z ∈ coneOf (fun v => FUSSRAY.ray χ m false v) s := by
  classical
  have hm : 1 ≤ m := by omega
  have hω := VIII11J.om_fw (cs := cs)
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm
  have hray : ∀ v, VIII11C.IsV cs χ (VIII11J.om M) st m v → rv χ m false v = FUSSRAY.ray χ m false (VIII11C.Ps cs χ vt v) := fun v hv => by
    have h1 := VIII11C.rv_Ps cs χ hM hω hst' hV hv false
    rwa [VIII11J.rv_rv χ false v] at h1
  constructor
  · intro hz
    have h0 := (SETCMP.cone_iff hM χ hm2 hst _).1 hz
    rw [LinearEquiv.symm_apply_apply] at h0
    obtain ⟨A, A', hAt⟩ := (MP hM χ hm2 hst).at_ex z
    have h1 : LK χ st m A A' := hAt.1
    obtain ⟨C, D, h2⟩ := (VIII11J.lkp_iff hM χ hst hm (A : Set Cl) (A' : Set Cl)).2 h1
    obtain ⟨A0, A0', hP, k1, -⟩ := VIII11C.lkp_pr cs χ hM hω hst' hm2 hV h2
    refine ⟨A0, (FUSSFAN.halves cs χ hM hV hm false A0).1 ((FUSSFAN.mem_Xi cs χ).2 ⟨A0, A0', hP, fun i hi => ?_⟩), ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      exact FUSSFAN.mem_cc.2 (Or.inl ⟨rfl, hv⟩)
    · have h3 := hAt.eq
      have h4 : z = ∑ a ∈ A, psiV χ st m z a • FUSSRAY.ray χ m false (VIII11C.Ps cs χ vt a) := by
        refine h3.trans ?_
        rw [Finset.sum_eq_zero (s := A') fun b _ => by rw [show (MP hM χ hm2 hst).phi z b = 0 from h0 b, zero_smul], add_zero]
        exact Finset.sum_congr rfl fun a ha => by rw [← hray a (k1.1 a ha)]; rfl
      rw [h4]
      exact cone_sum (fun v => FUSSRAY.ray χ m false v) A0 A (VIII11C.Ps cs χ vt) (fun a ha => (k1.2 _).2 ⟨a, ha, rfl⟩) _ fun a _ => (MP hM χ hm2 hst).psi0 z a
  · rintro ⟨s, hs, l, hl, rfl⟩
    obtain ⟨A0, A0', hP, hsub⟩ := (FUSSFAN.mem_Xi cs χ).1 ((FUSSFAN.halves cs χ hM hV hm false s).2 hs)
    obtain ⟨C, D, A, A', h1, k1, -⟩ := VIII11C.pr_lkp cs χ hM hω hst' hm2 hV hP
    have h2 := (VIII11J.lkp_iff hM χ hst hm A A').1 ⟨C, D, h1⟩
    obtain ⟨C1, y1, f1, g1⟩ := fcs_ex hM χ hm hst h2.1
    have n1 := A_fin hM χ hst g1
    have h3 : ∀ v ∈ s, ∃ a ∈ A, VIII11C.Ps cs χ vt a = v := fun v hv => by
      rcases FUSSFAN.mem_cc.1 (hsub (Finset.mem_image_of_mem _ hv)) with ⟨-, h⟩ | ⟨h, -⟩
      · exact (k1.2 v).1 h
      · exact absurd h (by simp)
    choose! g hg1 hg2 using h3
    obtain ⟨l', hl', e⟩ := cone_sum (fun v => rv χ m false v) n1.toFinset s g (fun v hv => n1.mem_toFinset.2 (hg1 v hv)) l hl
    refine ⟨n1.toFinset, by rw [n1.coe_toFinset]; exact h2.1, fun a => max (l' a) 0, fun a => le_max_right _ _, ?_⟩
    congr 1
    refine Eq.trans ?_ (e.trans (Finset.sum_congr rfl fun a ha => by dsimp only; rw [max_eq_left (hl' a ha)]))
    exact Finset.sum_congr rfl fun v hv => by rw [hray _ (k1.1 _ (hg1 v hv)), hg2 v hv]

end Cone

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open ODDPLAN (IsPkg IsSt)

section Retr

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

open Classical in
/-- **the retraction**: `∑ ψ_a ρ_1(a) + ∑ φ_b ρ_2(b) ↦ ∑ ψ_a ρ_1(a)` -/
def rt (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z : V × V) : V × V := ∑ a ∈ (Fs χ st m).biUnion id, psiV χ st m z a • VIII11M.rv χ m false a

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
theorem rt_cont : Continuous (rt χ st m) := by
  unfold rt
  exact continuous_finsetSum _ fun a _ => ((crd_all hM χ hm2 hst).1 a).smul continuous_const

include hM hst hm2 in
theorem rt_sum {A A' : Finset Cl} (h : LK χ st m A A') (p q : Cl → ℝ) (hp : ∀ a ∈ A, 0 ≤ p a) (hq : ∀ a ∈ A', 0 ≤ q a) :
    rt χ st m (∑ a ∈ A, p a • VIII11M.rv χ m false a + ∑ b ∈ A', q b • VIII11M.rv χ m true b) = ∑ a ∈ A, p a • VIII11M.rv χ m false a := by
  classical
  have hm : 1 ≤ m := by omega
  have h1 := ((crd_all hM χ hm2 hst).2.2.2.1 h (fun a => if a ∈ A then p a else 0) (fun a => if a ∈ A' then q a else 0) (fun i => by split_ifs with h; exacts [hp i h, le_rfl])
    (fun i => by split_ifs with h; exacts [hq i h, le_rfl]) (fun i hi => ite_eq_right hi) (fun i hi => ite_eq_right hi)
    (∑ a ∈ A, p a • VIII11M.rv χ m false a + ∑ b ∈ A', q b • VIII11M.rv χ m true b) (by
      congr 1
      · exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]
      · exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha])).1
  unfold rt
  rw [h1]
  have hA : A ⊆ (Fs χ st m).biUnion id := fun a ha => Finset.mem_biUnion.2 ⟨A, (mem_Fs hM χ hm hst).2 h.1, ha⟩
  rw [← Finset.sum_subset hA fun a _ ha => by dsimp only; rw [ite_eq_right ha, zero_smul]]
  exact Finset.sum_congr rfl fun a ha => by dsimp only; rw [ite_eq_left ha]

include hM hst hm2 in
theorem at_z (z : V × V) : ∃ A A' : Finset Cl, LK χ st m A A' ∧ ∃ p q : Cl → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
    z = ∑ a ∈ A, p a • VIII11M.rv χ m false a + ∑ b ∈ A', q b • VIII11M.rv χ m true b := by
  obtain ⟨A, A', h, h1, h2, -, -, h3⟩ := (crd_all hM χ hm2 hst).2.2.1 z
  exact ⟨A, A', h, _, _, h1, h2, h3⟩

include hM hst hm2 in
theorem rt_mem (z : V × V) : toVC cs (rt χ st m z) ∈ SETCMP.Cone1 cs χ st m := by
  obtain ⟨A, A', h, p, q, hp, hq, rfl⟩ := at_z hM χ hm2 hst z
  rw [rt_sum hM χ hm2 hst h p q (fun a _ => hp a) fun a _ => hq a]
  exact ⟨A, h.1, p, hp, rfl⟩

include hM hst hm2 in
theorem rt_id {z : V × V} (hz : toVC cs z ∈ SETCMP.Cone1 cs χ st m) : rt χ st m z = z := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A, hA, lam, hl, h⟩ := hz
  obtain rfl := (toVC cs).injective h
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  have h1 := rt_sum hM χ hm2 hst ((MP hM χ hm2 hst).self hAF : LK χ st m A A) lam (fun _ => 0) (fun a _ => hl a) fun _ _ => le_rfl
  simpa using h1

include hM hst hm2 in
theorem rt_W (w : W) (z : V × V) : rt χ st m (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (rt χ st m z) := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨A, A', h, p, q, hp, hq, rfl⟩ := at_z hM χ hm2 hst z
  rw [rt_sum hM χ hm2 hst h p q (fun a _ => hp a) fun a _ => hq a]
  have hL : LK χ st m (A.image (Wa cs w)) (A'.image (Wa cs w)) := by
    refine ⟨by rw [Finset.coe_image]; exact fcs_W χ w h.1, by rw [Finset.coe_image]; exact fcs_W χ w h.2.1, ?_⟩
    intro v hv v' hv'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv')
    exact lk_W hM χ hm hst w (h.2.2 a ha a' ha')
  have key : ∀ (S : Finset Cl) (hS : (S : Set Cl) ∈ Fcs χ st m) (b : Bool) (p : Cl → ℝ), FUSSRAY.wL cs w (∑ a ∈ S, p a • VIII11M.rv χ m b a) = ∑ a ∈ S.image (Wa cs w), p (Wa cs w⁻¹ a) • VIII11M.rv χ m b a := fun S hS b p => by
    rw [map_sum, Finset.sum_image fun a _ a' _ e => CONFN.Wa_inj w e]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, W_rv χ w b (fcs_vtx χ hS ha), Wa_inv' w a]
  rw [map_add, key A h.1, key A' h.2.1, rt_sum hM χ hm2 hst hL _ _ (fun a _ => hp _) fun a _ => hq _]

include hM hst hm2 in
theorem rt_ze (z : V × V) : rt χ st m (ze χ m (ze χ m z)) = ze χ m (ze χ m (rt χ st m z)) := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨A, A', h, p, q, hp, hq, rfl⟩ := at_z hM χ hm2 hst z
  rw [rt_sum hM χ hm2 hst h p q (fun a _ => hp a) fun a _ => hq a]
  have hR : ∀ {S : Finset Cl}, (S : Set Cl) ∈ Fcs χ st m → ((S.image (Rm χ st) : Finset Cl) : Set Cl) ∈ Fcs χ st m := fun hS => by
    rw [Finset.coe_image]; exact fcs_R hM χ hm hst hS
  have hL : LK χ st m (A.image (Rm χ st)) (A'.image (Rm χ st)) := by
    refine ⟨hR h.1, hR h.2.1, ?_⟩
    intro v hv v' hv'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv')
    exact lk_R hM χ hm hst (lk_R hM χ hm hst (h.2.2 a ha a' ha'))
  have key : ∀ (S : Finset Cl) (hS : (S : Set Cl) ∈ Fcs χ st m) (b : Bool) (p : Cl → ℝ), ze χ m (ze χ m (∑ a ∈ S, p a • VIII11M.rv χ m b a)) = ∑ a ∈ S.image (Rm χ st), p (Ri χ st a) • VIII11M.rv χ m b a := fun S hS b p => by
    have hv : ∀ a ∈ S, a ∈ Vtx χ st m := fun a ha => fcs_vtx χ hS ha
    rw [map_sum, map_sum, Finset.sum_image fun a ha a' ha' e => by rw [← Ri_R hM χ hst (hv a ha), ← Ri_R hM χ hst (hv a' ha'), e]]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, map_smul, Ri_R hM χ hst (hv a ha)]
    cases b
    · rw [ze_1 χ (hv a ha), ze_2 hM χ hst (hv a ha)]
    · rw [ze_2 hM χ hst (hv a ha), ze_1 χ (vR hM χ hst (hv a ha))]
  rw [map_add, map_add, key A h.1, key A' h.2.1, rt_sum hM χ hm2 hst hL _ _ (fun a _ => hp _) fun a _ => hq _]

include hM hst hm2 in
/-- the retraction is 0 only on the cone over the second copy -/
theorem rt_zero {z : V × V} (hz : rt χ st m z = 0) : ∃ y : V × V, toVC cs y ∈ SETCMP.Cone1 cs χ st m ∧ z = ze χ m y := by
  classical
  obtain ⟨A, A', h, p, q, hp, hq, rfl⟩ := at_z hM χ hm2 hst z
  rw [rt_sum hM χ hm2 hst h p q (fun a _ => hp a) fun a _ => hq a] at hz
  refine ⟨∑ b ∈ A', q b • VIII11M.rv χ m false b, ⟨A', h.2.1, q, hq, rfl⟩, ?_⟩
  rw [hz, zero_add, map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ze_1 χ (fcs_vtx χ h.2.1 ha)]

end Retr

end MILROT

end

noncomputable section

namespace MILROT

open Set Topology Function N3REC

open scoped ContinuousMap

theorem wdg7 (N q : ℕ) : Nonempty (P7C55S.SphereWedge (q : ℤ) N ≃ₕ Wdg N q) := by
  have h2 : P7C55S.sphereWedgeTop (q : ℤ) N = TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin N) => q) := by
    unfold P7C55S.sphereWedgeTop
    rw [ite_eq_right (by omega), Int.toNat_natCast]
  have h3 : Nonempty ((P7C55S.sphereWedgeTop (q : ℤ) N) ≃ₕ Wdg N q) := by
    rw [h2]; exact ⟨(TopCat.sphereWedgeIndexHomeomorph Equiv.ulift q).toHomotopyEquiv⟩
  exact h3

section Cmp

variable (k N : ℕ)

/-- a point of the sphere of the cited theorems as a point of the sphere of the library -/
def sph (x : PaperIV.UnitSphere k) : P7R3.Sph (k + 1) := ⟨WithLp.toLp 2 x.1, by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  have := x.2
  simp only [Real.norm_eq_abs, sq_abs]
  rw [this, Real.sqrt_one]⟩

theorem sph_cont : Continuous (sph k) := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp continuous_subtype_val) _

theorem sph_inj : Injective (sph k) := fun x y h => Subtype.ext (by
  have h1 := congrArg Subtype.val h
  exact (WithLp.toLp_injective 2) h1)

def hps (y : P7R3.Sph (k + 1)) : PaperIV.UnitSphere k := ⟨y.1.ofLp, by
  have h := mem_sphere_zero_iff_norm.1 y.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h⟩

def sphH : PaperIV.UnitSphere k ≃ₜ P7R3.Sph (k + 1) where
  toFun := sph k
  invFun := hps k
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := sph_cont k
  continuous_invFun := Continuous.subtype_mk ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val) _

theorem sph_surj : Surjective (sph k) := (sphH k).surjective

theorem sph_np : sph k (PaperIV.northPole k) = P7R3.bpt k := Subtype.ext (by
  ext i
  change (if i = 0 then (1 : ℝ) else 0) = (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) i
  by_cases h : i = 0
  · subst h; simp
  · rw [ite_eq_right h]; simp [h])

open Classical in
/-- the wedge of the cited theorems is homeomorphic to the wedge in the product -/
theorem wedge4 : Nonempty (PaperIV.SphereWedge k N ≃ₜ P7R3.Wedge N k) := by
  let g0 : (Fin N × PaperIV.UnitSphere k) ⊕ Unit → Fin N → P7R3.Sph (k + 1) := Sum.elim (fun p j => if j = p.1 then sph k p.2 else P7R3.bpt k) fun _ _ => P7R3.bpt k
  have hg0 : ∀ p, ∀ i j, i ≠ j → g0 p i = P7R3.bpt k ∨ g0 p j = P7R3.bpt k := by
    rintro (⟨l, x⟩ | u) i j h
    · by_cases hi : i = l
      · exact Or.inr (ite_eq_right fun hj => h (hi.trans hj.symm))
      · exact Or.inl (ite_eq_right hi)
    · exact Or.inl rfl
  have hw : ∀ p, PaperIV.isWedgePoint p → g0 p = fun _ => P7R3.bpt k := by
    rintro (⟨l, x⟩ | u) h
    · funext j
      have h' : x = PaperIV.northPole k := h
      subst h'
      change (if j = l then sph k _ else P7R3.bpt k) = _
      rw [sph_np, ite_self]
    · rfl
  let G : PaperIV.SphereWedge k N → P7R3.Wedge N k := Quotient.lift (fun p => ⟨g0 p, hg0 p⟩) (by
    rintro p q (rfl | ⟨h1, h2⟩)
    · rfl
    · exact Subtype.ext ((hw p h1).trans (hw q h2).symm))
  have hGc : Continuous G := by
    refine Continuous.quotient_lift (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
    refine continuous_sum_dom.2 ⟨?_, continuous_const⟩
    refine continuous_prod_of_discrete_left.2 fun l => ?_
    by_cases h : j = l
    · have : ((fun x => g0 x j) ∘ Sum.inl) ∘ (fun x => (l, x)) = sph k := by funext x; exact ite_eq_left h
      change Continuous (((fun x => g0 x j) ∘ Sum.inl) ∘ (fun x => (l, x)))
      rw [this]; exact sph_cont k
    · have : ((fun x => g0 x j) ∘ Sum.inl) ∘ (fun x => (l, x)) = fun _ => P7R3.bpt k := by funext x; exact ite_eq_right h
      change Continuous (((fun x => g0 x j) ∘ Sum.inl) ∘ (fun x => (l, x)))
      rw [this]; exact continuous_const
  have hGb : Bijective G := by
    constructor
    · rintro ⟨p⟩ ⟨q⟩ h
      have h' : g0 p = g0 q := congrArg Subtype.val h
      refine Quotient.sound ?_
      have key : ∀ p, (g0 p = fun _ => P7R3.bpt k) → PaperIV.isWedgePoint p := by
        rintro (⟨l, x⟩ | u) h
        · have h1 := congrFun h l
          change (if l = l then sph k x else P7R3.bpt k) = _ at h1
          rw [ite_eq_left rfl, ← sph_np] at h1
          exact sph_inj k h1
        · trivial
      by_cases h0 : g0 p = fun _ => P7R3.bpt k
      · exact Or.inr ⟨key p h0, key q (h' ▸ h0)⟩
      · left
        rcases p with ⟨l, x⟩ | u
        · rcases q with ⟨l', x'⟩ | u'
          · have h2 : l = l' := by
              by_contra hne
              refine h0 (funext fun j => ?_)
              by_cases hj : j = l
              · rw [h']; exact ite_eq_right fun h3 => hne (hj.symm.trans h3)
              · exact ite_eq_right hj
            subst h2
            have h1 := congrFun h' l
            change (if l = l then sph k x else P7R3.bpt k) = (if l = l then sph k x' else P7R3.bpt k) at h1
            rw [ite_eq_left rfl, ite_eq_left rfl] at h1
            rw [sph_inj k h1]
          · exact absurd h' h0
        · exact absurd rfl h0
    · rintro ⟨x, hx⟩
      by_cases h : ∃ i, x i ≠ P7R3.bpt k
      · obtain ⟨i, hi⟩ := h
        obtain ⟨y, hy⟩ := sph_surj k (x i)
        refine ⟨Quotient.mk _ (Sum.inl (i, y)), Subtype.ext (funext fun j => ?_)⟩
        change (if j = i then sph k y else P7R3.bpt k) = x j
        split_ifs with hj
        · rw [hj, hy]
        · exact ((hx i j (Ne.symm hj)).resolve_left hi).symm
      · push Not at h
        exact ⟨Quotient.mk _ (Sum.inr ()), Subtype.ext (funext fun j => (h j).symm)⟩
  have : CompactSpace (PaperIV.UnitSphere k) := (sphH k).symm.compactSpace
  have : CompactSpace (PaperIV.SphereWedge k N) := Quotient.compactSpace
  have : T2Space (P7R3.Wedge N k) := inferInstanceAs (T2Space {x : Fin N → P7R3.Sph (k + 1) // _})
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hGb) hGc⟩

theorem wdg4 : Nonempty (PaperIV.SphereWedge k N ≃ₕ Wdg N k) := by
  obtain ⟨a⟩ := wedge4 k N
  obtain ⟨b⟩ := P7R3.wedgeR N k
  obtain ⟨c⟩ := wdg7 N k
  exact ⟨(a.trans b.symm).toHomotopyEquiv.trans c⟩

end Cmp

end MILROT

end

noncomputable section

namespace MILROT

open Set Topology Function N3REC MvPolynomial

open scoped ContinuousMap

section Abs

variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
  [DistribMulAction G Z] [SMulCommClass G ℝ Z] [SMulCommClass G ℂ Z] [ContinuousConstSMul G Z] {D : ℕ} {F : Z → ℂ} (hF : GoodF G D F)

/-- two spaces are empty, or have the homotopy type of the same wedge of `N` spheres of dimension `k` -/
def SameW (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  (IsEmpty X ∧ IsEmpty Y) ∨ ∃ N k : ℕ, Nonempty (X ≃ₕ Wdg N k) ∧ Nonempty (Y ≃ₕ Wdg N k)

theorem GoodF.core2 (hW : ∀ N k, HopfW N k) (K : SubMulAction G Z) (hK : ∀ z ∈ K, z ∈ hF.U) (r : C(hF.U, K)) (hr : Eqv G r) (hrK : ∀ z : K, r ⟨z.1, hK z.1 z.2⟩ = z)
    (hc : ∀ H : Subgroup G, SameW (Fx H K) (Fx H hF.M)) :
    ∃ f' : C(hF.M, K), Eqv G f' ∧ GHo G (f'.comp (hF.lam.comp (inc hK))) (ContinuousMap.id K) ∧ GHo G ((hF.lam.comp (inc hK)).comp f') (ContinuousMap.id hF.M) := by
  refine hF.core K hK r hr hrK fun H => ?_
  obtain ⟨u⟩ := hF.U_M.fxe H
  rcases hc H with ⟨h1, h2⟩ | ⟨N, k, h1, ⟨h2⟩⟩
  · have h3 : IsEmpty (Fx H hF.U) := ⟨fun x => h2.false (u.toFun x)⟩
    let e : Fx H K ≃ₜ Fx H hF.U := Homeomorph.empty
    have : fxm (inc hK) (fun _ _ => rfl) H = e.toHomotopyEquiv.toFun := ContinuousMap.ext fun x => (h1.false x).elim
    rw [this]; exact e.toHomotopyEquiv.isWeakHomotopyEquivalence
  · obtain ⟨e, he⟩ := ret_he (hW N k) h1 ⟨u.trans h2⟩ (fxm (inc hK) (fun _ _ => rfl) H) (fxm r hr H) (by
      have : (fxm r hr H).comp (fxm (inc hK) (fun _ _ => rfl) H) = ContinuousMap.id _ := ContinuousMap.ext fun x => Subtype.ext (hrK x.1)
      rw [this])
    rw [← he]; exact e.isWeakHomotopyEquivalence

/-- the fixed space of a subgroup, as a complex subspace -/
def fxS (H : Subgroup G) : Submodule ℂ Z where
  carrier := {z | ∀ g ∈ H, g • z = z}
  add_mem' ha hb g hg := by rw [smul_add, ha g hg, hb g hg]
  zero_mem' g _ := smul_zero g
  smul_mem' c z hz g hg := by rw [smul_comm, hz g hg]

end Abs

section Lvl

variable {B : Type} [Fintype B] {G : Type} [Group G] [Finite G]
  [DistribMulAction G (B → ℂ)] [SMulCommClass G ℝ (B → ℂ)] [SMulCommClass G ℂ (B → ℂ)] [ContinuousConstSMul G (B → ℂ)]

theorem ev_smooth (P : MvPolynomial B ℂ) : ContDiff ℂ 1 fun z : B → ℂ => eval z P := by
  simp only [eval_eq]
  fun_prop

theorem fd_grad (P : MvPolynomial B ℂ) (x y : B → ℂ) : fderiv ℂ (fun z => eval z P) x y = ∑ i, y i * eval x (pderiv i P) := by
  classical
  have hd : ∀ Q : MvPolynomial B ℂ, DifferentiableAt ℂ (fun z : B → ℂ => eval z Q) x := fun Q => (ev_smooth Q).differentiable one_ne_zero x
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    rw [fderiv_fun_add (hd p) (hd q), ContinuousLinearMap.add_apply, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  | mul_X p j hp =>
    have h2 : HasFDerivAt (fun z : B → ℂ => z j) (ContinuousLinearMap.proj j : (B → ℂ) →L[ℂ] ℂ) x := (ContinuousLinearMap.proj j : (B → ℂ) →L[ℂ] ℂ).hasFDerivAt
    simp only [map_mul, eval_X]
    rw [fderiv_fun_mul (hd p) h2.differentiableAt, h2.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hp, ContinuousLinearMap.proj_apply]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp; ring
      · intro b _ hb; rw [ite_eq_right (by first | exact hb | exact Ne.symm hb)]; simp
      · simp
    · exact Finset.sum_congr rfl fun i _ => by ring

theorem ev_smul {P : MvPolynomial B ℂ} {D : ℕ} (hP : P.IsHomogeneous D) (c : ℂ) (z : B → ℂ) : MvPolynomial.eval (c • z) P = c ^ D * MvPolynomial.eval z P := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i ∈ d.support, d i = D := by
    have := hP (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply] at this
    simpa [Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

/-- a good form as a polynomial -/
theorem goodF_poly {D : ℕ} (hD : D ≠ 0) {P : MvPolynomial B ℂ} (h1 : P.IsHomogeneous D) (h2 : ∀ (g : G) z, eval (g • z) P = eval z P) (h3 : ∀ x : B → ℂ, (∀ i, eval x (pderiv i P) = 0) → x = 0) :
    GoodF G D fun z => eval z P where
  hD := hD
  hom c z := ev_smul h1 c z
  inv := h2
  dif := ev_smooth P
  crit z hz := h3 z fun i => by
    classical
    have h4 := fd_grad P z (Pi.single i 1)
    rw [hz] at h4
    simpa [Pi.single_apply] using h4.symm

end Lvl

end MILROT

end

noncomputable section

namespace MILROT

open Set Topology Function N3REC MvPolynomial Module

open scoped ContinuousMap

section Lvl

variable {B : Type} [Fintype B] {G : Type} [Group G] [Finite G]
  [DistribMulAction G (B → ℂ)] [SMulCommClass G ℝ (B → ℂ)] [SMulCommClass G ℂ (B → ℂ)] [ContinuousConstSMul G (B → ℂ)]

theorem vf_fix {F : (B → ℂ) → ℂ} {H : Subgroup G} {z : B → ℂ} (hz : z ∈ fxS H) : vf G F z ∈ fxS H := fun g hg => by
  rw [← vf_smul, hz g hg]

end Lvl

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open ODDPLAN (IsPkg IsSt)

open scoped ContinuousMap

section Grp

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the group `W × μ_D` -/
def GG (cs : CoxeterSystem M W) (D : ℕ) : Type := W × rootsOfUnity D ℂ

variable (cs : CoxeterSystem M W) (D : ℕ)

instance : Group (GG cs D) := inferInstanceAs (Group (W × rootsOfUnity D ℂ))

instance [NeZero D] : Finite (GG cs D) := inferInstanceAs (Finite (W × rootsOfUnity D ℂ))

/-- `(w, ζ) z = ζ · w z` on `V_ℂ` -/
instance : DistribMulAction (GG cs D) (B → ℂ) where
  smul g z := ((g.2 : ℂˣ) : ℂ) • LINEZ.gC cs g.1 z
  one_smul z := by
    show (((1 : rootsOfUnity D ℂ) : ℂˣ) : ℂ) • LINEZ.gC cs 1 z = z
    rw [LINEZ.gC_one]; simp
  mul_smul g g' z := by
    show (((g.2 * g'.2 : rootsOfUnity D ℂ) : ℂˣ) : ℂ) • LINEZ.gC cs (g.1 * g'.1) z = ((g.2 : ℂˣ) : ℂ) • LINEZ.gC cs g.1 (((g'.2 : ℂˣ) : ℂ) • LINEZ.gC cs g'.1 z)
    rw [LINEZ.gC_mul, map_smul, smul_smul]; simp
  smul_zero g := by
    show ((g.2 : ℂˣ) : ℂ) • LINEZ.gC cs g.1 0 = 0
    rw [map_zero, smul_zero]
  smul_add g x y := by
    show ((g.2 : ℂˣ) : ℂ) • LINEZ.gC cs g.1 (x + y) = ((g.2 : ℂˣ) : ℂ) • LINEZ.gC cs g.1 x + ((g.2 : ℂˣ) : ℂ) • LINEZ.gC cs g.1 y
    rw [map_add, smul_add]

theorem gg_smul (g : GG cs D) (z : B → ℂ) : g • z = ((g.2 : ℂˣ) : ℂ) • LINEZ.gC cs g.1 z := rfl

instance : SMulCommClass (GG cs D) ℂ (B → ℂ) := ⟨fun g c z => by rw [gg_smul, gg_smul, map_smul, smul_comm]⟩

instance : SMulCommClass (GG cs D) ℝ (B → ℂ) := ⟨fun g c z => by
  have h : ∀ z : B → ℂ, c • z = (c : ℂ) • z := fun z => (algebraMap_smul ℂ c z).symm
  rw [h, h, smul_comm]⟩

instance : ContinuousConstSMul (GG cs D) (B → ℂ) := ⟨fun g => (LINEZ.gC cs g.1).continuous.const_smul _⟩

end Grp

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the real linear coordinates `V × V = V_ℂ` -/
def kap (cs : CoxeterSystem M W) : (V × V) ≃ₗ[ℝ] (B → ℂ) :=
  LinearEquiv.ofBijective { toFun := fun v => vc cs (toVC cs v), map_add' := fun x y => by
                              funext i
                              have h1 : ∀ z : V × V, vc cs (toVC cs z) i = (z.1 i : ℂ) + (z.2 i : ℂ) * Complex.I := fun z => rfl
                              rw [Pi.add_apply, h1, h1, h1, Prod.fst_add, Prod.snd_add, Finsupp.add_apply, Finsupp.add_apply]; push_cast; ring
                            map_smul' := fun r x => EXTENDM.vc_smul r x } ((vcH cs).bijective.comp (toVC cs).bijective)

theorem kap_apply (v : V × V) : kap cs v = vc cs (toVC cs v) := rfl

theorem kap_W (w : W) (v : V × V) : kap cs (FUSSRAY.wL cs w v) = LINEZ.gC cs w (kap cs v) := by
  rw [kap_apply, kap_apply, LINEZ.gC_vc]
  exact congrArg (vc cs) ((toVC cs).symm.injective (by rw [LinearEquiv.symm_apply_apply, tv_smul, LinearEquiv.symm_apply_apply]))

theorem kap_rot (θ : ℝ) (v : V × V) : kap cs (ROTCM.rotL B θ v) = Complex.exp (θ * Complex.I) • kap cs v := EXTENDM.rot_vc θ v

variable (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}

/-- the period map in complex coordinates -/
def Ps (Φ' : VC cs ≃ₜ VC cs) : (B → ℂ) ≃ₜ (B → ℂ) := (vcH cs).symm.trans (Φ'.trans (vcH cs))

theorem Ps_vc (e : VC cs) : Ps Φ' (vc cs e) = vc cs (Φ' e) := by
  change vcH cs (Φ' ((vcH cs).symm (vcH cs e))) = _
  rw [Homeomorph.symm_apply_apply]; rfl

section H

variable (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hH

theorem Ps_W (w : W) (z : B → ℂ) : Ps Φ' (LINEZ.gC cs w z) = LINEZ.gC cs w (Ps Φ' z) := by
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  rw [vcH_apply, LINEZ.gC_vc, Ps_vc, Ps_vc, hH.2.1, LINEZ.gC_vc]

theorem Ps_eta (z : B → ℂ) : Ps Φ' (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • z) = Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • Ps Φ' z := by
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  rw [vcH_apply, ← vc_mv, ← EXTENDM.zc_mv, Ps_vc, hH.2.2.2.1, EXTENDM.zc_mv, vc_mv, Ps_vc]

theorem Ps_zero : Ps Φ' 0 = 0 := by
  have h0 : vc cs (toVC cs 0) = 0 := (kap cs).map_zero
  have h := Ps_vc (Φ' := Φ') (toVC cs 0)
  rwa [hH.1, h0] at h

theorem Ps_ne {z : B → ℂ} : Ps Φ' z ≠ 0 ↔ z ≠ 0 := by
  rw [Ne, Ne, not_iff_not]
  exact ⟨fun h => (Ps Φ').injective (h.trans (Ps_zero χ hH).symm), fun h => by rw [h, Ps_zero χ hH]⟩

/-- the root of unity `exp(2πij/D)`, `D = mh + 2` -/
theorem Ps_rot (j : ℕ) (z : B → ℂ) : Ps Φ' (Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • z) = Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • Ps Φ' z := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : Complex.exp (((2 * Real.pi * ((j + 1 : ℕ) : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) * (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) * Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [e, mul_smul, mul_smul, Ps_eta χ hH, Ps_eta χ hH, ih, mul_smul, mul_smul]

end H

/-- each root of unity is `exp(2πij/D)` -/
theorem root_ex (z : rootsOfUnity (m * χ.order + 2) ℂ) : ∃ j : ℕ, ((z : ℂˣ) : ℂ) = Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) := by
  have h1 : ((z : ℂˣ) : ℂ) ^ (m * χ.order + 2) = 1 := by
    have := z.2
    rw [mem_rootsOfUnity] at this
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  obtain ⟨j, -, h2⟩ := (Complex.isPrimitiveRoot_exp (m * χ.order + 2) (by omega)).eq_pow_of_pow_eq_one h1
  refine ⟨j, h2.symm.trans ?_⟩
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem Ps_G (hH : EXTENDM.IsHolForm cs χ st m Φ') (g : GG cs (m * χ.order + 2)) (z : B → ℂ) : Ps Φ' (g • z) = g • Ps Φ' z := by
  rw [gg_smul, gg_smul]
  obtain ⟨j, hj⟩ := root_ex χ g.2
  rw [hj, Ps_rot χ hH, Ps_W χ hH]

/-- a point of `K_1 - 0` in complex coordinates -/
theorem mem_KC (hH : EXTENDM.IsHolForm cs χ st m Φ') (z : B → ℂ) : z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ toVC cs ((kap cs).symm (Ps Φ' z)) ∈ SETCMP.Cone1 cs χ st m := by
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  have h1 : toVC cs ((kap cs).symm (Ps Φ' (vc cs e))) = Φ' e := by
    rw [Ps_vc, ← LinearEquiv.eq_symm_apply, LinearEquiv.symm_apply_eq, kap_apply, LinearEquiv.apply_symm_apply]
  rw [vcH_apply, h1]
  constructor
  · rintro ⟨h0, e', he', h⟩
    obtain rfl := (vcH cs).injective h
    exact ⟨h0, he'⟩
  · rintro ⟨h0, h⟩; exact ⟨h0, e, h, rfl⟩

end Per

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open ODDPLAN (IsPkg IsSt)

open N3REC Module

open scoped ContinuousMap

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

theorem kap_ze (v : V × V) : kap cs (ze χ m v) = Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • kap cs v := kap_rot _ v

/-- the retraction in complex coordinates -/
def rr (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) (z : B → ℂ) : B → ℂ := (Ps Φ').symm (kap cs (rt χ st m ((kap cs).symm (Ps Φ' z))))

include hM hst hm2 in
theorem rr_cont : Continuous (rr χ st m Φ') := by
  have h1 : Continuous fun v : V × V => kap cs v := (vcH cs).continuous.comp (tv cs).continuous
  have h2 : Continuous fun z : B → ℂ => (kap cs).symm z := by
    have h3 : (fun z : B → ℂ => (kap cs).symm z) = fun z => (tv cs).symm ((vcH cs).symm z) := by
      funext z
      rw [LinearEquiv.symm_apply_eq]
      change z = vcH cs (tv cs ((tv cs).symm ((vcH cs).symm z)))
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    rw [h3]; exact (tv cs).symm.continuous.comp (vcH cs).symm.continuous
  exact (Ps Φ').symm.continuous.comp (h1.comp ((rt_cont hM χ hm2 hst).comp (h2.comp (Ps Φ').continuous)))

theorem ks_W (w : W) (z : B → ℂ) : (kap cs).symm (LINEZ.gC cs w z) = FUSSRAY.wL cs w ((kap cs).symm z) := by
  rw [LinearEquiv.symm_apply_eq, kap_W, LinearEquiv.apply_symm_apply]

theorem ks_ze (z : B → ℂ) : (kap cs).symm (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • z) = ze χ m ((kap cs).symm z) := by
  rw [LinearEquiv.symm_apply_eq, kap_ze, LinearEquiv.apply_symm_apply]

include hM hst hm2 hH in
theorem rr_W (w : W) (z : B → ℂ) : rr χ st m Φ' (LINEZ.gC cs w z) = LINEZ.gC cs w (rr χ st m Φ' z) := by
  unfold rr
  rw [Homeomorph.symm_apply_eq, Ps_W χ hH, Ps_W χ hH, Homeomorph.apply_symm_apply, ks_W, rt_W hM χ hm2 hst, kap_W]

include hM hst hm2 hH in
theorem rr_ze2 (z : B → ℂ) : rr χ st m Φ' (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • z) =
    Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • rr χ st m Φ' z := by
  unfold rr
  rw [Homeomorph.symm_apply_eq, Ps_eta χ hH, Ps_eta χ hH, Ps_eta χ hH, Ps_eta χ hH, Homeomorph.apply_symm_apply, ks_ze, ks_ze, rt_ze hM χ hm2 hst, kap_ze, kap_ze]

include hM hst hm2 hH in
theorem rr_G (g : GG cs (m * χ.order + 2)) (z : B → ℂ) : rr χ st m Φ' (g • z) = g • rr χ st m Φ' z := by
  rw [gg_smul, gg_smul]
  obtain ⟨j, hj⟩ := root_ex χ g.2
  rw [hj]
  rw [← rr_W hM χ hm2 hst hH]
  generalize LINEZ.gC cs g.1 z = y
  clear hj
  induction j with
  | zero => simp
  | succ j ih =>
    have e : Complex.exp (((2 * Real.pi * ((j + 1 : ℕ) : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) * (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) * Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [e, mul_smul, mul_smul, rr_ze2 hM χ hm2 hst hH, ih, mul_smul, mul_smul]

include hM hst hm2 hH in
theorem rr_id {z : B → ℂ} (hz : z ∈ SETCMP.KC cs χ st m Φ') : rr χ st m Φ' z = z := by
  unfold rr
  rw [rt_id hM χ hm2 hst ((mem_KC χ hH z).1 hz).2, LinearEquiv.apply_symm_apply, Homeomorph.symm_apply_apply]

include hM hst hm2 hH in
theorem rr_mem {z : B → ℂ} (hz : rr χ st m Φ' z ≠ 0) : rr χ st m Φ' z ∈ SETCMP.KC cs χ st m Φ' := by
  refine (mem_KC χ hH _).2 ⟨hz, ?_⟩
  unfold rr
  rw [Homeomorph.apply_symm_apply, LinearEquiv.symm_apply_apply]
  exact rt_mem hM χ hm2 hst _

include hM hst hm2 hH in
/-- the retraction is 0 only on the second copy of the cone -/
theorem rr_zero {z : B → ℂ} (h0 : z ≠ 0) (hz : rr χ st m Φ' z = 0) : ∃ y ∈ SETCMP.KC cs χ st m Φ', z = Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • y := by
  have h1 : rt χ st m ((kap cs).symm (Ps Φ' z)) = 0 := by
    have h2 := congrArg (Ps Φ') hz
    unfold rr at h2
    rw [Homeomorph.apply_symm_apply, Ps_zero χ hH] at h2
    exact (kap cs).map_eq_zero_iff.1 h2
  obtain ⟨y, hy, e⟩ := rt_zero hM χ hm2 hst h1
  have e2 : z = Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • (Ps Φ').symm (kap cs y) := by
    apply (Ps Φ').injective
    rw [Ps_eta χ hH, Homeomorph.apply_symm_apply, ← kap_ze, ← e, LinearEquiv.apply_symm_apply]
  refine ⟨_, (mem_KC χ hH _).2 ⟨fun h => h0 (by rw [e2, h, smul_zero]), ?_⟩, e2⟩
  rw [Homeomorph.apply_symm_apply, LinearEquiv.symm_apply_apply]; exact hy

include hM hst hm2 hH in
theorem KC_G (g : GG cs (m * χ.order + 2)) {z : B → ℂ} (hz : z ∈ SETCMP.KC cs χ st m Φ') : g • z ∈ SETCMP.KC cs χ st m Φ' := by
  have h1 := rr_G hM χ hm2 hst hH g z
  rw [rr_id hM χ hm2 hst hH hz] at h1
  rw [← h1]
  refine rr_mem hM χ hm2 hst hH ?_
  rw [h1]
  exact fun h => ((mem_KC χ hH z).1 hz).1 ((smul_eq_zero_iff_eq g).1 h)

/-- the period cone without 0, as an invariant set -/
def KK : SubMulAction (GG cs (m * χ.order + 2)) (B → ℂ) := ⟨SETCMP.KC cs χ st m Φ', fun g _ hz => KC_G hM χ hm2 hst hH g hz⟩

end Per

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open ODDPLAN (IsPkg IsSt)

open N3REC Module

open scoped ContinuousMap

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

/-- the pairs `(j, w)` for which `(w, exp(-2πij/D))` is in `H` -/
def prs (H : Subgroup (GG cs (m * χ.order + 2))) : Set (ℕ × W) :=
  {p | ∃ g ∈ H, g.1 = p.2 ∧ ((g.2 : ℂˣ) : ℂ)⁻¹ = Complex.exp (((2 * Real.pi * (p.1 : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)}

include hM in
theorem eig_iff (H : Subgroup (GG cs (m * χ.order + 2))) (v : V × V) : v ∈ FUSSRAY.eigS χ m (ROTCM.fixSet cs ∅) (prs χ H) ↔ kap cs v ∈ fxS (Z := B → ℂ) H := by
  have h0 := FUSSRAY.mem_eigS (Q := CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) (m := m) (ROTCM.fixSet cs ∅) (prs χ H) v
  refine h0.trans ?_
  have h1 : ∀ x : V, x ∈ ROTCM.fixSet cs ∅ := fun x => by unfold ROTCM.fixSet; simp
  constructor
  · rintro ⟨-, h⟩ g hg
    obtain ⟨j, hj⟩ := root_ex χ g.2⁻¹
    have h2 : ((g.2 : ℂˣ) : ℂ)⁻¹ = Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) := by rw [← hj]; simp
    have h3 : FUSSRAY.wL cs g.1 v = ROTCM.rotL B (2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2)) v := h (j, g.1) ⟨g, hg, rfl, h2⟩
    rw [gg_smul, ← kap_W, h3, kap_rot, ← h2, smul_smul, mul_inv_cancel₀ (Units.ne_zero _), one_smul]
  · intro h
    refine ⟨⟨h1 _, h1 _⟩, ?_⟩
    rintro ⟨j, w⟩ ⟨g, hg, rfl, h2⟩
    apply (kap cs).injective
    have h3 := h g hg
    rw [gg_smul] at h3
    change kap cs (FUSSRAY.wL cs g.1 v) = kap cs (ROTCM.rotL B (2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2)) v)
    rw [kap_W, kap_rot, ← h2]
    conv_rhs => rw [← h3]
    rw [smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]

include hM in
/-- the linear coordinates on the fixed space -/
theorem lin_eig (H : Subgroup (GG cs (m * χ.order + 2))) :
    ∃ L : FUSSRAY.eigS χ m (ROTCM.fixSet cs ∅) (prs χ H) ≃ₗ[ℝ] ((fxS (Z := B → ℂ) H).restrictScalars ℝ), ∀ x, kap cs ((L.symm x : FUSSRAY.eigS χ m (ROTCM.fixSet cs ∅) (prs χ H)) : V × V) = (x : B → ℂ) := by
  have h : (FUSSRAY.eigS χ m (ROTCM.fixSet cs ∅) (prs χ H)).map (kap cs).toLinearMap = (fxS (Z := B → ℂ) H).restrictScalars ℝ := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (eig_iff hM χ H v).1 hv
    · intro hz
      refine ⟨(kap cs).symm z, (eig_iff hM χ H _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hz), LinearEquiv.apply_symm_apply _ _⟩
  refine ⟨(kap cs).ofSubmodules _ _ h, fun x => ?_⟩
  have h1 := ((kap cs).ofSubmodules _ _ h).apply_symm_apply x
  exact congrArg Subtype.val h1

include hM hm2 in
theorem fin_eig (H : Subgroup (GG cs (m * χ.order + 2))) : finrank ℂ (ROTLEV.EM cs χ m ∅ (prs χ H)) = finrank ℂ (fxS (Z := B → ℂ) H) := by
  obtain ⟨L, -⟩ := lin_eig hM χ H
  have h1 := ROTLEV.finrank_EM cs χ m ∅ (prs χ H)
  have h2 : finrank ℝ ((fxS (Z := B → ℂ) H).restrictScalars ℝ) = 2 * finrank ℂ (fxS (Z := B → ℂ) H) := finrank_real_of_complex (fxS (Z := B → ℂ) H)
  have h3 := L.finrank_eq
  omega

include hM hst hm2 hH in
theorem KK_wedge (H : Subgroup (GG cs (m * χ.order + 2))) :
    Nonempty (Fx H (KK hM χ hm2 hst hH) ≃ₕ P7C55S.SphereWedge ((finrank ℂ (fxS (Z := B → ℂ) H) : ℤ) - 1) ((m * χ.order + 1) ^ finrank ℂ (fxS (Z := B → ℂ) H))) := by
  obtain ⟨L, hL⟩ := lin_eig hM χ H
  have h1 := (ROTHTY.unitProof_ROTHTY.2.2.1 B W M cs hM χ m hm2 ∅ (prs χ H)).1
  rw [fin_eig hM χ hm2 H] at h1
  obtain ⟨u⟩ := h1
  obtain ⟨v⟩ := real_rowsM (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm2 ∅ (prs χ H) L
  have hfix : ∀ z : B → ℂ, z ∈ fxS (Z := B → ℂ) H ↔ Ps Φ' z ∈ fxS (Z := B → ℂ) H := fun z => by
    constructor
    · intro h g hg; rw [← Ps_G χ hH, h g hg]
    · intro h g hg; exact (Ps Φ').injective (by rw [Ps_G χ hH, h g hg])
  have hsym : ∀ x, ((L.symm x : FUSSRAY.eigS χ m (ROTCM.fixSet cs ∅) (prs χ H)) : V × V) = (kap cs).symm (x : B → ℂ) := fun x => by
    rw [← hL x, LinearEquiv.symm_apply_apply]
  have hT1 : ∀ x : Fx H (KK hM χ hm2 hst hH), Ps Φ' x.1.1 ∈ (fxS (Z := B → ℂ) H).restrictScalars ℝ := fun x => (hfix _).1 fun g hg => congrArg Subtype.val (x.2 g hg)
  let T : Set ((fxS (Z := B → ℂ) H).restrictScalars ℝ) := {x | x ≠ 0 ∧ ∃ s ∈ P1OF.cpfL cs χ m, ((L.symm x : FUSSRAY.eigS χ m (ROTCM.fixSet cs ∅) (prs χ H)) : V × V) ∈ F74.coneOf (fun v => FUSSRAY.ray χ m false v) s}
  have hT : ∀ x, x ∈ T ↔ (x : B → ℂ) ≠ 0 ∧ toVC cs ((kap cs).symm (x : B → ℂ)) ∈ SETCMP.Cone1 cs χ st m := fun x => by
    refine and_congr (not_congr Subtype.ext_iff) ?_
    rw [cone1_iff hM χ hm2 hst, hsym]
  have hT2 : ∀ x : Fx H (KK hM χ hm2 hst hH), (⟨Ps Φ' x.1.1, hT1 x⟩ : (fxS (Z := B → ℂ) H).restrictScalars ℝ) ∈ T := fun x => by
    have h2 := (mem_KC χ hH x.1.1).1 x.1.2
    exact (hT _).2 ⟨(Ps_ne χ hH).2 h2.1, h2.2⟩
  have hT3 : ∀ y : T, (Ps Φ').symm y.1.1 ∈ KK hM χ hm2 hst hH := fun y => by
    have h2 := (hT y.1).1 y.2
    refine (mem_KC χ hH _).2 ⟨fun h => h2.1 ?_, by rw [Homeomorph.apply_symm_apply]; exact h2.2⟩
    have := congrArg (Ps Φ') h
    rwa [Homeomorph.apply_symm_apply, Ps_zero χ hH] at this
  have hT4 : ∀ y : T, (⟨(Ps Φ').symm y.1.1, hT3 y⟩ : KK hM χ hm2 hst hH) ∈ Fx H (KK hM χ hm2 hst hH) := fun y g hg => Subtype.ext ((hfix _).2 (by rw [Homeomorph.apply_symm_apply]; exact y.1.2) g hg)
  have c1 : Continuous fun x : Fx H (KK hM χ hm2 hst hH) => (⟨Ps Φ' x.1.1, hT1 x⟩ : (fxS (Z := B → ℂ) H).restrictScalars ℝ) := ((Ps Φ').continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hT1
  have c2 : Continuous fun y : T => (⟨(Ps Φ').symm y.1.1, hT3 y⟩ : KK hM χ hm2 hst hH) := ((Ps Φ').symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hT3
  let E : Fx H (KK hM χ hm2 hst hH) ≃ₜ T :=
    { toFun := fun x => ⟨⟨Ps Φ' x.1.1, hT1 x⟩, hT2 x⟩
      invFun := fun y => ⟨⟨(Ps Φ').symm y.1.1, hT3 y⟩, hT4 y⟩
      left_inv := fun x => Subtype.ext (Subtype.ext ((Ps Φ').symm_apply_apply _))
      right_inv := fun y => Subtype.ext (Subtype.ext ((Ps Φ').apply_symm_apply _))
      continuous_toFun := c1.subtype_mk hT2
      continuous_invFun := c2.subtype_mk hT4 }
  exact ⟨E.toHomotopyEquiv.trans (v.symm.trans u)⟩

end Per

end MILROT

end

noncomputable section

namespace MILROT

open Function

/-- a nontrivial element of a free group has a nontrivial image under a homomorphism to the permutations of a finite set -/
theorem free_resid {α : Type} (w : FreeGroup α) (hw : w ≠ 1) : ∃ (S : Type) (_ : Finite S) (h : FreeGroup α →* Equiv.Perm S), h w ≠ 1 := by
  classical
  let S : Set (FreeGroup α) := {x | ∃ L ∈ w.toWord.tails, FreeGroup.mk L = x}
  have fS : S.Finite := by
    refine (((w.toWord.tails.map FreeGroup.mk).toFinset : Finset (FreeGroup α)).finite_toSet).subset ?_
    rintro x ⟨L, hL, rfl⟩; simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map]; exact ⟨L, hL, rfl⟩
  have : Finite S := fS
  have := Fintype.ofFinite S
  let e : ∀ a : α, {x : S // FreeGroup.of a * (x : FreeGroup α) ∈ S} ≃ {y : S // (FreeGroup.of a)⁻¹ * (y : FreeGroup α) ∈ S} := fun a =>
    ⟨fun x => ⟨⟨FreeGroup.of a * x.1, x.2⟩, by simp⟩, fun y => ⟨⟨(FreeGroup.of a)⁻¹ * y.1, y.2⟩, by simp⟩, fun x => by ext; simp, fun y => by ext; simp⟩
  let σ : α → Equiv.Perm S := fun a => (e a).extendSubtype
  have h1 : ∀ a (x : S) (h : FreeGroup.of a * (x : FreeGroup α) ∈ S), σ a x = ⟨FreeGroup.of a * x, h⟩ := fun a x h => Equiv.extendSubtype_apply_of_mem (e a) x h
  have h2 : ∀ a (x : S) (h : (FreeGroup.of a)⁻¹ * (x : FreeGroup α) ∈ S), (σ a)⁻¹ x = ⟨(FreeGroup.of a)⁻¹ * x, h⟩ := fun a x h => by
    rw [Equiv.Perm.inv_eq_iff_eq, h1 a _ (by simp)]; ext; simp
  have o : (1 : FreeGroup α) ∈ S := ⟨[], by simp, rfl⟩
  have key : ∀ L, L <:+ w.toWord → ((FreeGroup.lift σ (FreeGroup.mk L) ⟨1, o⟩ : S) : FreeGroup α) = FreeGroup.mk L := by
    intro L
    induction L with
    | nil => intro _; simp [← FreeGroup.one_eq_mk]
    | cons c L ih =>
      intro hL
      have h : FreeGroup.mk (c :: L) ∈ S := ⟨_, (List.mem_tails _ _).2 hL, rfl⟩
      have e2 := ih ((List.suffix_cons c L).trans hL)
      obtain ⟨a, b⟩ := c
      have e1 : (FreeGroup.mk ((a, b) :: L)) = FreeGroup.mk [(a, b)] * FreeGroup.mk L := by rw [FreeGroup.mul_mk]; rfl
      cases b with
      | true =>
        have e3 : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl
        rw [e3] at e1
        rw [e1, ← e2] at h
        rw [e1, map_mul, Equiv.Perm.mul_apply, FreeGroup.lift_apply_of, h1 a _ h]
        exact congrArg _ e2
      | false =>
        have e3 : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
        rw [e3] at e1
        rw [e1, ← e2] at h
        rw [e1, map_mul, Equiv.Perm.mul_apply, map_inv, FreeGroup.lift_apply_of, h2 a _ h]
        exact congrArg _ e2
  refine ⟨S, inferInstance, FreeGroup.lift σ, fun h => hw ?_⟩
  have h4 := key _ (List.suffix_refl _)
  rw [FreeGroup.mk_toWord, h, Equiv.Perm.one_apply] at h4
  exact h4.symm

/-- **A surjective endomorphism of a finitely generated free group is injective** (Malcev). -/
theorem free_hopf {α : Type} [Finite α] (φ : FreeGroup α →* FreeGroup α) (hφ : Surjective φ) : Injective φ := by
  refine (injective_iff_map_eq_one φ).2 fun w h1 => by_contra fun hw => ?_
  obtain ⟨S, fS, h, h2⟩ := free_resid w hw
  have : Finite (FreeGroup α →* Equiv.Perm S) := Finite.of_equiv _ (FreeGroup.lift (α := α) (β := Equiv.Perm S))
  have i1 : Injective fun g : FreeGroup α →* Equiv.Perm S => g.comp φ := fun g g' e => MonoidHom.ext fun x => by
    obtain ⟨y, rfl⟩ := hφ x; exact DFunLike.congr_fun e y
  obtain ⟨g, hg⟩ := Finite.surjective_of_injective i1 h
  exact h2 (by rw [← hg]; change g (φ w) = 1; rw [h1, map_one])

end MILROT

end

noncomputable section

namespace MILROT

open Function CategoryTheory Set Topology

open scoped unitInterval ContinuousMap

section grpd

variable {Z : Type} [TopologicalSpace Z]

/-- the image of a class of paths -/
def pp {Y : Type} [TopologicalSpace Y] (f : C(Z, Y)) {x y : Z} (g : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) : FundamentalGroupoid.mk (f x) ⟶ FundamentalGroupoid.mk (f y) :=
  (FundamentalGroupoid.map f).map g

section

variable {Y : Type} [TopologicalSpace Y] (f : C(Z, Y))

theorem pp_id (x : Z) : pp f (𝟙 (FundamentalGroupoid.mk x)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _

theorem pp_comp {x y z : Z} (g : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) (h : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z) : pp f (g ≫ h) = pp f g ≫ pp f h := Functor.map_comp _ _ _

theorem pp_inv {x y : Z} (g : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) : pp f (inv g) = inv (pp f g) := Functor.map_inv _ _

end

theorem pp_pp {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W] (a : C(Z, Y)) (b : C(Y, W)) {x y : Z} (f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) : pp b (pp a f) = pp (b.comp a) f := by
  induction f using Path.Homotopic.Quotient.ind with | mk p => rfl

theorem pp_one {x y : Z} (f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) : pp (ContinuousMap.id Z) f = f := by
  induction f using Path.Homotopic.Quotient.ind with | mk p => rfl

/-- the track of a homotopy -/
def trk {Y : Type} [TopologicalSpace Y] {f g : C(Z, Y)} (H : f.Homotopy g) (x : Z) : FundamentalGroupoid.mk (f x) ⟶ FundamentalGroupoid.mk (g x) :=
  (FundamentalGroupoidFunctor.homotopicMapsNatIso H).app (FundamentalGroupoid.mk x)

theorem trk_nat {Y : Type} [TopologicalSpace Y] {f g : C(Z, Y)} (H : f.Homotopy g) {x y : Z} (u : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) : pp f u ≫ trk H y = trk H x ≫ pp g u :=
  (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality u

/-- a map with a right homotopy inverse is full on classes of paths -/
theorem pp_full [PathConnectedSpace Z] (a b : C(Z, Z)) (h : (b.comp a).Homotopic (ContinuousMap.id Z)) (x y : Z) :
    Surjective fun f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y => pp b f := by
  intro φ
  obtain ⟨H⟩ := h
  let u : FundamentalGroupoid.mk (a x) ⟶ FundamentalGroupoid.mk x := FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath _ _⟧
  let v : FundamentalGroupoid.mk (a x) ⟶ FundamentalGroupoid.mk y := FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath _ _⟧
  let e : FundamentalGroupoid.mk (b (a x)) ⟶ FundamentalGroupoid.mk x := trk H x
  let ψ : FundamentalGroupoid.mk (b (a x)) ⟶ FundamentalGroupoid.mk (b (a x)) := pp b u ≫ φ ≫ inv (pp b v)
  let θ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := inv e ≫ ψ ≫ e
  have h1 : pp (b.comp a) θ ≫ e = e ≫ θ := by
    have := trk_nat H θ
    rw [pp_one] at this
    exact this
  have h2 : pp (b.comp a) θ = ψ := by
    have h3 : pp (b.comp a) θ ≫ e = ψ ≫ e := by rw [h1]; simp [θ]
    exact (cancel_mono e).1 h3
  refine ⟨inv u ≫ pp a θ ≫ v, ?_⟩
  dsimp only
  rw [pp_comp, pp_comp, pp_inv, pp_pp, h2]
  simp [ψ]

/-- a full functor of this kind is faithful when the fundamental group is free of finite rank -/
theorem pp_faithful [PathConnectedSpace Z] {α : Type} [Finite α] (z : Z) (E : FundamentalGroup Z z ≃* FreeGroup α) (b : C(Z, Z))
    (h : ∀ x y : Z, Surjective fun f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y => pp b f) (x y : Z) :
    Injective fun f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y => pp b f := by
  let E' : ∀ x, FundamentalGroup Z x ≃* FreeGroup α := fun x => (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x z)).trans E
  have i1 : Injective (FundamentalGroup.map b x) := by
    let φ : FreeGroup α →* FreeGroup α := (E' (b x)).toMonoidHom.comp ((FundamentalGroup.map b x).comp (E' x).symm.toMonoidHom)
    have s0 : Surjective (FundamentalGroup.map b x) := fun g => by
      obtain ⟨f, hf⟩ := h x x g.asHom
      exact ⟨End.of f, End.ext hf⟩
    have s1 : Surjective φ := (E' (b x)).surjective.comp (s0.comp (E' x).symm.surjective)
    have := free_hopf φ s1
    intro g g' hg
    have h2 : φ (E' x g) = φ (E' x g') := by simp [φ, hg]
    exact (E' x).injective (this h2)
  intro f f' hf
  dsimp only at hf
  have h3 : FundamentalGroup.map b x (End.of (f ≫ inv f')) = FundamentalGroup.map b x (End.of (𝟙 _)) := End.ext (by
    change pp b (f ≫ inv f') = pp b (𝟙 _)
    rw [pp_comp, pp_inv, pp_id, IsIso.comp_inv_eq, Category.id_comp]; exact hf)
  have h4 : f ≫ inv f' = 𝟙 _ := congrArg End.asHom (i1 h3)
  rwa [IsIso.comp_inv_eq, Category.id_comp] at h4

end grpd

/-- a wedge of circles -/
abbrev Rose (α : Type) : Type := TauCeti.WedgeSum fun _ : α => (1 : Circle)

/-- the loop of a circle -/
def lpr {α : Type} (i : α) : Path (TauCeti.WedgeSum.base fun _ : α => (1 : Circle)) (TauCeti.WedgeSum.base fun _ : α => (1 : Circle)) :=
  (Circle.expLoop.map (TauCeti.WedgeSum.incl (fun _ : α => (1 : Circle)) i).continuous).cast (by simp) (by simp)

theorem lp_surj (z : Circle) : ∃ s : I, Circle.expLoop s = z := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨⟨Int.fract ((z : ℂ).arg / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  rw [Circle.expLoop_apply]
  conv_rhs => rw [← Circle.exp_arg z]
  rw [Circle.exp_eq_exp]
  refine ⟨-⌊(z : ℂ).arg / (2 * Real.pi)⌋, ?_⟩
  change 2 * Real.pi * Int.fract _ = _
  rw [Int.fract]; push_cast; field_simp; ring

theorem lp_fib (s s' : I) (h : Circle.expLoop s = Circle.expLoop s') : s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) := by
  rw [Circle.expLoop_apply, Circle.expLoop_apply, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have hp : (0:ℝ) < 2 * Real.pi := by positivity
  have h1 : (s : ℝ) = s' + m := by
    have : 2 * Real.pi * (s : ℝ) = 2 * Real.pi * (s' + m) := by rw [hm]; ring
    exact mul_left_cancel₀ hp.ne' this
  have a0 := s.2.1; have a1 := s.2.2; have b0 := s'.2.1; have b1 := s'.2.2
  have h2 : (-1 : ℝ) ≤ m := by linarith
  have h3 : (m : ℝ) ≤ 1 := by linarith
  have h4 : -1 ≤ m := by exact_mod_cast h2
  have h5 : m ≤ 1 := by exact_mod_cast h3
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · right; left; push_cast at h1; exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith), Subtype.ext (show (s' : ℝ) = 1 by linarith)⟩
  · left; exact Subtype.ext (by simpa using h1)
  · right; right; push_cast at h1; exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith), Subtype.ext (show (s' : ℝ) = 0 by linarith)⟩

/-- **two maps out of a wedge of circles are homotopic when their loops correspond along a path** -/
theorem rose_hom {α Z : Type} [TopologicalSpace Z] (u v : C(Rose α, Z)) (γ : Path (u (TauCeti.WedgeSum.base _)) (v (TauCeti.WedgeSum.base _)))
    (h : ∀ i, (((lpr i).map u.continuous).trans γ).Homotopic (γ.trans ((lpr i).map v.continuous))) : u.Homotopic v := by
  choose K k0 k1 k2 k3 using fun i => N3REC.fill _ _ _ _ (h i)
  let L : C(I × I, I × Circle) := ⟨fun p => (p.1, Circle.expLoop p.2), by fun_prop⟩
  have hL : Surjective L := by
    rintro ⟨t, z⟩
    obtain ⟨s, rfl⟩ := lp_surj z
    exact ⟨(t, s), rfl⟩
  have qL : IsQuotientMap L := IsQuotientMap.of_surjective_continuous hL L.continuous
  have hF : ∀ i, ∃ F : C(I × Circle, Z), ∀ t s, F (t, Circle.expLoop s) = K i (t, s) := fun i => by
    have ff : FactorsThrough (K i) L := by
      rintro ⟨t, s⟩ ⟨t', s'⟩ e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain rfl : t = t' := e1
      obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := lp_fib s s' e2
      · rfl
      · exact (k2 i t).trans (k3 i t).symm
      · exact (k3 i t).trans (k2 i t).symm
    exact ⟨qL.lift (K i) ff, fun t s => DFunLike.congr_fun (qL.lift_comp (K i) ff) (t, s)⟩
  choose F hF using hF
  let G : C(I × Rose α, Z) := TauCeti.WedgeSum.liftProd F ⟨N3REC.tk γ, (N3REC.tk γ).continuous⟩ fun i t => by
    have := hF i t 0
    rw [k2, Path.source] at this; exact this
  refine ⟨⟨G, fun w => ?_, fun w => ?_⟩⟩
  · induction w using TauCeti.WedgeSum.ind with
    | base => simp [G, ContinuousMap.toFun_eq_coe]
    | incl i z =>
      obtain ⟨⟨t, s⟩, e⟩ := hL (0, z)
      obtain rfl : Circle.expLoop s = z := (Prod.ext_iff.1 e).2
      exact (hF i 0 s).trans (k0 i s)
  · induction w using TauCeti.WedgeSum.ind with
    | base => simp [G, ContinuousMap.toFun_eq_coe]
    | incl i z =>
      obtain ⟨⟨t, s⟩, e⟩ := hL (0, z)
      obtain rfl : Circle.expLoop s = z := (Prod.ext_iff.1 e).2
      exact (hF i 1 s).trans (k1 i s)

end MILROT

end

noncomputable section

namespace MILROT

open Function CategoryTheory Set Topology N3REC

open scoped unitInterval ContinuousMap

/-- the circle as the sphere of dimension one -/
def cir : TopCat.sphere.{0} 1 ≃ₜ Circle where
  toFun x := ⟨Complex.orthonormalBasisOneI.repr.symm x.down.1, mem_sphere_zero_iff_norm.2 (by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 x.down.2)⟩
  invFun z := ⟨⟨Complex.orthonormalBasisOneI.repr (z : ℂ), mem_sphere_zero_iff_norm.2 (by rw [LinearIsometryEquiv.norm_map]; exact z.norm_coe)⟩⟩
  left_inv x := by apply ULift.ext; apply Subtype.ext; exact LinearIsometryEquiv.apply_symm_apply _ _
  right_inv z := by apply Subtype.ext; exact LinearIsometryEquiv.symm_apply_apply _ _
  continuous_toFun := Continuous.subtype_mk ((LinearIsometryEquiv.continuous _).comp (continuous_subtype_val.comp continuous_uliftDown)) _
  continuous_invFun := continuous_uliftUp.comp (Continuous.subtype_mk ((LinearIsometryEquiv.continuous _).comp continuous_subtype_val) _)

/-- the same with the base point at one -/
def cib : TopCat.sphere.{0} 1 ≃ₜ Circle := cir.trans (Homeomorph.mulLeft (cir (TopCat.sphereBasepoint 1))⁻¹)

theorem cib_b : cib (TopCat.sphereBasepoint 1) = 1 := by simp [cib]

theorem cib_s : cib.symm 1 = TopCat.sphereBasepoint 1 := by rw [Homeomorph.symm_apply_eq, cib_b]

/-- the wedge of circles in the two models -/
theorem wdg_rose (N : ℕ) : Nonempty (Rose (Fin N) ≃ₕ Wdg N 1) := by
  let f : C(Wdg N 1, Rose (Fin N)) := TauCeti.WedgeSum.lift (fun i => (TauCeti.WedgeSum.incl _ i).comp ⟨cib, cib.continuous⟩) (TauCeti.WedgeSum.base _) fun i => by
    change TauCeti.WedgeSum.incl (fun _ : Fin N => (1 : Circle)) i (cib (TopCat.sphereBasepoint 1)) = _
    rw [cib_b]; exact TauCeti.WedgeSum.incl_apply_self _
  let g : C(Rose (Fin N), Wdg N 1) := TauCeti.WedgeSum.lift (fun i => (TauCeti.WedgeSum.incl (fun _ : Fin N => TopCat.sphereBasepoint 1) i).comp ⟨cib.symm, cib.symm.continuous⟩) (TauCeti.WedgeSum.base _) fun i => by
    change TauCeti.WedgeSum.incl (fun _ : Fin N => TopCat.sphereBasepoint 1) i (cib.symm 1) = _
    rw [cib_s]; exact TauCeti.WedgeSum.incl_apply_self _
  have h1 : f.comp g = ContinuousMap.id _ := ContinuousMap.ext fun w => by
    induction w using TauCeti.WedgeSum.ind with
    | base => rfl
    | incl i z => exact congrArg (TauCeti.WedgeSum.incl _ i) (cib.apply_symm_apply z)
  have h2 : g.comp f = ContinuousMap.id _ := ContinuousMap.ext fun w => by
    induction w using TauCeti.WedgeSum.ind with
    | base => rfl
    | incl i z => exact congrArg (TauCeti.WedgeSum.incl _ i) (cib.symm_apply_apply z)
  exact ⟨⟨g, f, by rw [h1], by rw [h2]⟩⟩

/-- **a left homotopy inverse of a self map of a finite wedge of circles is a two-sided one** -/
theorem hopf_one (N : ℕ) : HopfW N 1 := by
  intro a b h
  obtain ⟨E⟩ := wdg_rose N
  have : PathConnectedSpace (Wdg N 1) := preconn_of_wedge le_rfl ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  let iE : FundamentalGroup (Wdg N 1) (E.toFun (TauCeti.WedgeSum.base _)) ≃* FreeGroup (Fin N) :=
    (E.fundamentalGroupMulEquiv (TauCeti.WedgeSum.base _)).symm.trans (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv (Fin N))
  have fu := pp_full a b h
  have fa := pp_faithful _ iE b fu
  have key : ∀ u v : C(Rose (Fin N), Wdg N 1), (b.comp u).Homotopic (b.comp v) → u.Homotopic v := by
    rintro u v ⟨H⟩
    obtain ⟨g, hg⟩ := fu _ _ (trk H (TauCeti.WedgeSum.base _))
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    refine rose_hom u v γ fun i => ?_
    have h1 := trk_nat H (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (lpr i)))
    rw [← pp_pp, ← pp_pp, ← hg] at h1
    dsimp only at h1
    have h2 := (pp_comp b _ _).trans (h1.trans (pp_comp b _ _).symm)
    have h3 := fa _ _ h2
    exact Path.Homotopic.Quotient.eq.1 h3
  have h4 : ((a.comp b).comp E.toFun).Homotopic ((ContinuousMap.id _).comp E.toFun) := key _ _ (by
    have := ContinuousMap.Homotopic.comp h (ContinuousMap.Homotopic.refl (b.comp E.toFun))
    exact this)
  have h5 : (a.comp b).Homotopic (ContinuousMap.id _) := by
    have h6 := ContinuousMap.Homotopic.comp h4 (ContinuousMap.Homotopic.refl E.invFun)
    have h7 := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (a.comp b)) E.right_inv
    have h8 := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (ContinuousMap.id (Wdg N 1))) E.right_inv
    exact (h7.symm.trans h6).trans h8
  exact ⟨⟨a, b, h, h5⟩, rfl⟩

/-- **a left homotopy inverse of a self map of a finite wedge of spheres of one dimension is a two-sided one** -/
theorem hopf_all (N k : ℕ) : HopfW N k := by
  obtain _ | _ | k := k
  · exact hopf_zero N
  · exact hopf_one N
  · exact hopf_ge_two N _ (by omega)

end MILROT

end

noncomputable section

open Topology Filter

namespace EXTENDM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

section Sym

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ)

include hM hst hm2 hP in
/-- the arc: on the cone of `ρ_1(A)` the period map carries `e^(iθ/κ) e` to `cos θ z + sin θ ζz`, `0 ≤ θ ≤ π/2` (the inner step of `EXTENDM.rot_slice`) -/
theorem arc_reg {A : Finset Cl} (hA : A ∈ (MP hM χ hm2 hst).F) (e : Reg cs) (h1 : ∀ i, i ∉ A → psiV χ st m (TT Φ 1 e) i = 0) (h2 : phiV χ st m (TT Φ 1 e) = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    TT Φ 1 (ex (((t / ka χ m : ℝ) : ℂ) * Complex.I) e) = Real.cos t • TT Φ 1 e + Real.sin t • ze χ m (TT Φ 1 e) := by
  have hTc := (TT_emb (cs := cs) Φ 1).continuous
  have hk := (ka_pos χ m).ne'
  have hkc : (ka χ m : ℂ) ≠ 0 := by exact_mod_cast hk
  set z := TT Φ 1 e with hz
  let q : ℝ → ℂ := fun θ => ((θ / ka χ m : ℝ) : ℂ) * Complex.I
  have hq : Continuous q := by fun_prop
  let r : ℝ → V × V := fun θ => Real.cos θ • z + Real.sin θ • ze χ m z
  have hr : Continuous r := (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  let S : Set ℝ := {θ | TT Φ 1 (ex (q θ) e) = r θ}
  have hC : IsClosed S := isClosed_eq (hTc.comp ((ex_cont1 e).comp hq)) hr
  have h0 : (0 : ℝ) ∈ S := by
    show TT Φ 1 (ex (((0 / ka χ m : ℝ) : ℂ) * Complex.I) e) = Real.cos 0 • z + Real.sin 0 • ze χ m z
    rw [zero_div, Complex.ofReal_zero, zero_mul, ex_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  have hI : Set.Icc 0 (Real.pi / 2) ⊆ S := (hC.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0 fun θ₀ ⟨hθ, hθ0, hθ1⟩ => by
    have hθ' : TT Φ 1 (ex (q θ₀) e) = r θ₀ := hθ
    obtain ⟨c, g1, g2⟩ := loc_hom χ hM hm2 hst hP (ex (q θ₀) e)
    have k1 : Tendsto (fun θ : ℝ => q (θ - θ₀)) (𝓝 θ₀) (𝓝 0) := by
      have : Continuous fun θ : ℝ => q (θ - θ₀) := by fun_prop
      have := this.tendsto θ₀; simpa [q] using this
    have k2 : ∀ᶠ θ in 𝓝 θ₀, r θ ∈ c.source := hr.continuousAt.eventually (c.open_source.mem_nhds (by rw [← hθ']; exact g1.src))
    have k3 : ∀ᶠ θ in 𝓝[>] θ₀, θ ∈ Set.Ioo θ₀ (Real.pi / 2) := Ioo_mem_nhdsGT hθ1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (k1.eventually g2), mem_nhdsWithin_of_mem_nhds k2, k3] with θ ⟨k4, k5⟩ k6 k7
    have e1 : ex (q (θ - θ₀)) (ex (q θ₀) e) = ex (q θ) e := by rw [← ex_add]; congr 1; simp only [q]; push_cast; ring
    rw [e1] at k4 k5
    show TT Φ 1 (ex (q θ) e) = r θ
    refine c.injOn k4 k6 (k5.trans ?_)
    obtain ⟨T, hT⟩ := g1.dn
    have hf : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), r θ ∈ c.source → ∀ i, c (r θ) i = Complex.exp (θ * Complex.I) * ∑ a ∈ A, (T A i a : ℂ) * psiV χ st m z a := fun θ hθ hs i => by
      obtain ⟨-, j1, j2⟩ := rot_z χ hM hm2 hst hA h1 h2 (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
      rw [hT _ hs A j1 i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [j2 a ha, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    funext i
    rw [hθ', Pi.smul_apply, hf θ₀ ⟨hθ0, hθ1.le⟩ (by rw [← hθ']; exact g1.src) i, hf θ ⟨hθ0.trans k7.1.le, k7.2.le⟩ k6 i, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [q]; push_cast; field_simp; ring
  exact hI ht

end Sym

end EXTENDM

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open ODDPLAN (IsPkg IsSt)

open N3REC Module

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hM hst hm2 hH in
/-- **the arc formula on the whole cone** -/
theorem arc {z : B → ℂ} (hz : z ∈ SETCMP.KC cs χ st m Φ') {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    (kap cs).symm (Ps Φ' (Complex.exp (((t / EXTENDM.ka χ m : ℝ) : ℂ) * Complex.I) • z)) =
      Real.cos t • (kap cs).symm (Ps Φ' z) + Real.sin t • ze χ m ((kap cs).symm (Ps Φ' z)) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨Φ, hP, hPer, -, -⟩ := EXTENDM.restr hH
  have hTT : ∀ e : Reg cs, TT Φ 1 e = (toVC cs).symm (Φ' e.1) := fun e => by
    rw [hP]; unfold ENDN.TT; rw [one_smul]; rfl
  have hks : ∀ e : VC cs, (kap cs).symm (Ps Φ' (vc cs e)) = (toVC cs).symm (Φ' e) := fun e => by
    rw [LinearEquiv.symm_apply_eq, kap_apply, LinearEquiv.apply_symm_apply, Ps_vc]
  have c0 : Continuous fun z : B → ℂ => (kap cs).symm z := by
    have h3 : (fun z : B → ℂ => (kap cs).symm z) = fun z => (tv cs).symm ((vcH cs).symm z) := by
      funext z
      rw [LinearEquiv.symm_apply_eq]
      change z = vcH cs (tv cs ((tv cs).symm ((vcH cs).symm z)))
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    rw [h3]; exact (tv cs).symm.continuous.comp (vcH cs).symm.continuous
  have c1 : Continuous fun z : B → ℂ => (kap cs).symm (Ps Φ' z) := c0.comp (Ps Φ').continuous
  have c2 : Continuous fun z : B → ℂ => ze χ m ((kap cs).symm (Ps Φ' z)) := by
    have h : (fun z : B → ℂ => ze χ m ((kap cs).symm (Ps Φ' z))) = fun z => (kap cs).symm (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • Ps Φ' z) := funext fun z => (ks_ze χ _).symm
    rw [h]; exact c0.comp ((continuous_const_smul _).comp (Ps Φ').continuous)
  have hcl : IsClosed {z : B → ℂ | (kap cs).symm (Ps Φ' (Complex.exp (((t / EXTENDM.ka χ m : ℝ) : ℂ) * Complex.I) • z)) =
      Real.cos t • (kap cs).symm (Ps Φ' z) + Real.sin t • ze χ m ((kap cs).symm (Ps Φ' z))} :=
    isClosed_eq (c1.comp (continuous_const_smul _)) ((c1.const_smul (Real.cos t)).add (c2.const_smul (Real.sin t)))
  obtain ⟨-, e, he, rfl⟩ := hz
  have h1 := SETCMP.cone_dense hM χ hm2 hst hP (e := e) he
  refine (hcl.closure_subset_iff.2 ?_) h1
  rintro _ ⟨e', rfl, A, hA, lam, hl, h⟩
  change (kap cs).symm (Ps Φ' _) = _
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  have hz1 : TT Φ 1 e' = ∑ a ∈ A, lam a • VIII11M.rv χ m false a := by rw [hTT, h, LinearEquiv.symm_apply_apply]
  have h3 : phiV χ st m (TT Φ 1 e') = 0 := by
    have := (SETCMP.cone_iff hM χ hm2 hst (Φ' e'.1)).1 ⟨A, hA, lam, hl, h⟩
    rw [hTT]; exact funext this
  have h4 : ∀ i, i ∉ A → psiV χ st m (TT Φ 1 e') i = 0 := by
    classical
    have h5 := ((crd_all hM χ hm2 hst).2.2.2.1 ((MP hM χ hm2 hst).self hAF) (fun a => if a ∈ A then lam a else 0) (fun _ => 0) (fun i => by split_ifs; exacts [hl i, le_rfl]) (fun _ => le_rfl)
      (fun i hi => ite_eq_right hi) (fun _ _ => rfl) (TT Φ 1 e') (by
        rw [hz1]; simp only [zero_smul, Finset.sum_const_zero, add_zero]
        exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha])).1
    intro i hi
    rw [h5]; exact ite_eq_right hi
  have h6 := EXTENDM.arc_reg hM χ hm2 hst hPer hAF e' h4 h3 ht
  rw [hTT, hTT] at h6
  have h7 : Complex.exp (((t / EXTENDM.ka χ m : ℝ) : ℂ) * Complex.I) • vc cs e'.1 = vc cs (EXTENDM.ex (((t / EXTENDM.ka χ m : ℝ) : ℂ) * Complex.I) e').1 := (vc_mv cs _ _).symm
  rw [h7, hks, hks]; exact h6

include hM hst hm2 hH in
/-- a rotation by an angle from `0` to `π/D` that keeps a point of the cone in the cone is trivial -/
theorem circ0 {z : B → ℂ} (hz : z ∈ SETCMP.KC cs χ st m Φ') {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ Real.pi / ((m : ℝ) * χ.order + 2)) (h : Complex.exp ((b : ℂ) * Complex.I) • z ∈ SETCMP.KC cs χ st m Φ') : b = 0 := by
  have hm : 1 ≤ m := by omega
  have hk := EXTENDM.ka_pos χ m
  have hD : (0 : ℝ) < (m : ℝ) * χ.order + 2 := by positivity
  have ht : EXTENDM.ka χ m * b ∈ Set.Icc 0 (Real.pi / 2) := by
    refine ⟨mul_nonneg hk.le h0, ?_⟩
    calc EXTENDM.ka χ m * b ≤ EXTENDM.ka χ m * (Real.pi / ((m : ℝ) * χ.order + 2)) := mul_le_mul_of_nonneg_left h1 hk.le
      _ = Real.pi / 2 := by unfold EXTENDM.ka; field_simp
  have e1 := arc hM χ hm2 hst hH hz ht
  rw [mul_div_cancel_left₀ _ hk.ne'] at e1
  obtain ⟨z0, A, hA, lam, hl, h2⟩ := (mem_KC χ hH z).1 hz
  have h2 := (toVC cs).injective h2
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  have e2 := rt_id hM χ hm2 hst ((mem_KC χ hH _).1 h).2
  rw [e1, h2] at e2
  have e3 : Real.cos (EXTENDM.ka χ m * b) • ∑ a ∈ A, lam a • VIII11M.rv χ m false a + Real.sin (EXTENDM.ka χ m * b) • ze χ m (∑ a ∈ A, lam a • VIII11M.rv χ m false a) =
      ∑ a ∈ A, (Real.cos (EXTENDM.ka χ m * b) * lam a) • VIII11M.rv χ m false a + ∑ a ∈ A, (Real.sin (EXTENDM.ka χ m * b) * lam a) • VIII11M.rv χ m true a := by
    congr 1
    · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _
    · rw [map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ze_1 χ (fcs_vtx χ hA ha), smul_smul]
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  rw [e3, rt_sum hM χ hm2 hst ((MP hM χ hm2 hst).self hAF : LK χ st m A A) _ _ (fun a _ => mul_nonneg hc (hl a)) (fun a _ => mul_nonneg hs (hl a)), ← e3] at e2
  have e4 : Real.sin (EXTENDM.ka χ m * b) • ze χ m (∑ a ∈ A, lam a • VIII11M.rv χ m false a) = 0 := by
    have e5 : ∑ a ∈ A, (Real.cos (EXTENDM.ka χ m * b) * lam a) • VIII11M.rv χ m false a = Real.cos (EXTENDM.ka χ m * b) • ∑ a ∈ A, lam a • VIII11M.rv χ m false a := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => (smul_smul _ _ _).symm
    rw [e5] at e2
    exact left_eq_add.1 e2
  have e4' : Real.sin (EXTENDM.ka χ m * b) = 0 ∨ ze χ m (∑ a ∈ A, lam a • VIII11M.rv χ m false a) = 0 := by
    by_cases h0 : Real.sin (EXTENDM.ka χ m * b) = 0
    · exact Or.inl h0
    · right; rw [← inv_smul_smul₀ h0 (ze χ m (∑ a ∈ A, lam a • VIII11M.rv χ m false a)), e4, smul_zero]
  rcases e4' with e5 | e5
  · by_contra hb
    have hb' : 0 < b := lt_of_le_of_ne h0 (Ne.symm hb)
    have := Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hb') (by linarith [ht.2, Real.pi_pos])
    linarith
  · exfalso
    rw [← h2] at e5
    have e6 : kap cs (ze χ m ((kap cs).symm (Ps Φ' z))) = 0 := by rw [e5, map_zero]
    rw [kap_ze, LinearEquiv.apply_symm_apply] at e6
    exact (Ps_ne χ hH).2 z0 ((smul_eq_zero.1 e6).resolve_left (Complex.exp_ne_zero _))

include hM hst hm2 hH in
theorem KC_root {c : ℂ} (hc : c ^ (m * χ.order + 2) = 1) {z : B → ℂ} (hz : z ∈ SETCMP.KC cs χ st m Φ') : c • z ∈ SETCMP.KC cs χ st m Φ' := by
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  have h := KC_G hM χ hm2 hst hH ((1, rootsOfUnity.mkOfPowEq c hc) : GG cs (m * χ.order + 2)) hz
  have h' : c • LINEZ.gC cs 1 z ∈ SETCMP.KC cs χ st m Φ' := h
  rw [LINEZ.gC_one] at h'
  exact h'

include hM hst hm2 hH in
/-- **LEMMA 3.1**: `x` and `u x`, `|u| = 1`, are in the period cone without `0` only if `u ^ D = 1` -/
theorem circ {z : B → ℂ} (hz : z ∈ SETCMP.KC cs χ st m Φ') {u : ℂ} (hu : ‖u‖ = 1) (h : u • z ∈ SETCMP.KC cs χ st m Φ') : u ^ (m * χ.order + 2) = 1 := by
  have hDn : ((m : ℂ) * (χ.order : ℕ) + 2) ≠ 0 := by exact_mod_cast (by omega : m * χ.order + 2 ≠ 0)
  have hD : (0 : ℝ) < (m : ℝ) * χ.order + 2 := by positivity
  set d : ℝ := 2 * (Real.pi / ((m : ℝ) * χ.order + 2)) with hd
  have hd0 : 0 < d := by have := Real.pi_pos; positivity
  have rt1 : ∀ j : ℤ, Complex.exp (((j * d : ℝ) : ℂ) * Complex.I) ^ (m * χ.order + 2) = 1 := fun j => by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨j, ?_⟩
    rw [hd]; push_cast; field_simp
  have hu' : u = Complex.exp ((u.arg : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at this; exact this.symm
  set j : ℤ := ⌊u.arg / d⌋
  let b : ℝ := u.arg - j * d
  have b0 : 0 ≤ b := by
    have := Int.floor_le (u.arg / d)
    rw [le_div_iff₀ hd0] at this; exact sub_nonneg.2 this
  have b1 : b < d := by
    have := Int.lt_floor_add_one (u.arg / d)
    rw [div_lt_iff₀ hd0] at this
    change u.arg - j * d < d; linarith
  have eu : u = Complex.exp (((j * d : ℝ) : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; conv_lhs => rw [hu']
    congr 1; simp only [b]; push_cast; ring
  have hb : Complex.exp ((b : ℂ) * Complex.I) • z ∈ SETCMP.KC cs χ st m Φ' := by
    have h1 := KC_root hM χ hm2 hst hH (rt1 (-j)) h
    rw [smul_smul] at h1
    convert h1 using 2
    rw [eu, ← mul_assoc, ← Complex.exp_add]
    have : ((((-j : ℤ) : ℝ) * d : ℝ) : ℂ) * Complex.I + (((j : ℝ) * d : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, one_mul]
  have hb0 : b = 0 := by
    rcases le_or_gt b (Real.pi / ((m : ℝ) * χ.order + 2)) with h2 | h2
    · exact circ0 hM χ hm2 hst hH hz b0 h2 hb
    · exfalso
      have h3 := KC_root hM χ hm2 hst hH (rt1 (-1)) hb
      have h4 := circ0 hM χ hm2 hst hH h3 (b := d - b) (by linarith) (by rw [hd]; linarith) (by
        rw [smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
        have : ((d - b : ℝ) : ℂ) * Complex.I + ((((-1 : ℤ) : ℝ) * d : ℝ) : ℂ) * Complex.I + (b : ℂ) * Complex.I = 0 := by push_cast; ring
        rw [this, Complex.exp_zero, one_smul]; exact hz)
      linarith
  rw [eu, hb0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  exact rt1 j

end Per

end MILROT

end

noncomputable section

namespace MILROT

open Set Topology Function N3REC

open scoped ContinuousMap

section Ext

variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [DistribMulAction G Z] [SMulCommClass G ℂ Z] [ContinuousConstSMul G Z]

/-- the multiplication by a complex number of absolute value one, off the origin -/
def cE (u : Circle) (z : {z : Z // z ≠ 0}) : {z : Z // z ≠ 0} := ⟨(u : ℂ) • z.1, smul_ne_zero (Circle.coe_ne_zero u) z.2⟩

/-- the action of the group off the origin -/
def gE (g : G) (z : {z : Z // z ≠ 0}) : {z : Z // z ≠ 0} := ⟨g • z.1, fun h => z.2 ((smul_eq_zero_iff_eq g).1 h)⟩

theorem cE_cont : Continuous fun p : Circle × {z : Z // z ≠ 0} => cE p.1 p.2 :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)) _

theorem gE_cont (g : G) : Continuous (gE (Z := Z) g) := Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _

theorem cE_mul (u v : Circle) (z : {z : Z // z ≠ 0}) : cE u (cE v z) = cE (u * v) z := Subtype.ext (by change (u : ℂ) • (v : ℂ) • z.1 = ((u * v : Circle) : ℂ) • z.1; rw [smul_smul, Circle.coe_mul])

theorem gE_mul (g h : G) (z : {z : Z // z ≠ 0}) : gE g (gE h z) = gE (g * h) z := Subtype.ext (mul_smul g h z.1).symm

theorem gE_cE (g : G) (u : Circle) (z : {z : Z // z ≠ 0}) : gE g (cE u z) = cE u (gE g z) := Subtype.ext (smul_comm g (u : ℂ) z.1)

/-- **THE EXTENSION.** `K` is an invariant set without `0`, closed off the origin; `th` is a continuous invariant function on `K` with the same value at `x` and `u x`, `|u| = 1`, when both are in `K`. Then `th` extends to a continuous function off the origin
that is invariant under the group and under all `u`, `|u| = 1`. -/
theorem ang_ext (K : SubMulAction G Z) (h0 : ∀ z ∈ K, z ≠ 0) (hK : IsClosed (insert 0 (K : Set Z))) (th : C(K, ℝ)) (hG : ∀ (g : G) x, th (g • x) = th x)
    (hc : ∀ (x : K) (u : ℂ), ‖u‖ = 1 → ∀ h : u • x.1 ∈ K, th ⟨u • x.1, h⟩ = th x) :
    ∃ θ : C({z : Z // z ≠ 0}, ℝ), (∀ x : K, θ ⟨x.1, h0 _ x.2⟩ = th x) ∧ (∀ u z, θ (cE u z) = θ z) ∧ ∀ (g : G) z, θ (gE g z) = θ z := by
  classical
  let E := {z : Z // z ≠ 0}
  let j : K → E := fun x => ⟨x.1, h0 _ x.2⟩
  have jc : Continuous j := continuous_subtype_val.subtype_mk _
  have jcl : IsClosedMap j := by
    have h1 : IsClosedEmbedding j := by
      refine ⟨⟨?_, fun x y h => Subtype.ext (congrArg (fun e : E => e.1) h)⟩, ?_⟩
      · refine IsInducing.of_comp jc continuous_subtype_val ?_
        exact IsInducing.subtypeVal
      · have : range j = Subtype.val ⁻¹' (insert 0 (K : Set Z)) := by
          ext z; constructor
          · rintro ⟨x, rfl⟩; exact Or.inr x.2
          · rintro (h | h)
            · exact (z.2 h).elim
            · exact ⟨⟨z.1, h⟩, rfl⟩
        rw [this]; exact hK.preimage continuous_subtype_val
    exact h1.isClosedMap
  let b : (Circle × E) ≃ₜ (Circle × E) :=
    { toFun := fun p => (p.1, cE p.1 p.2), invFun := fun p => (p.1, cE p.1⁻¹ p.2)
      left_inv := fun p => Prod.ext rfl (by change cE p.1⁻¹ (cE p.1 p.2) = p.2; rw [cE_mul, inv_mul_cancel]; exact Subtype.ext (by change ((1 : Circle) : ℂ) • p.2.1 = p.2.1; simp))
      right_inv := fun p => Prod.ext rfl (by change cE p.1 (cE p.1⁻¹ p.2) = p.2; rw [cE_mul, mul_inv_cancel]; exact Subtype.ext (by change ((1 : Circle) : ℂ) • p.2.1 = p.2.1; simp))
      continuous_toFun := continuous_fst.prodMk cE_cont
      continuous_invFun := continuous_fst.prodMk (cE_cont.comp (continuous_fst.inv.prodMk continuous_snd)) }
  let q : Circle × K → E := fun p => cE p.1 (j p.2)
  have qcl : IsClosedMap q := by
    have h1 : IsClosedMap (Prod.map id j : Circle × K → Circle × E) := by
      have h2 : IsClosedEmbedding j := .of_continuous_injective_isClosedMap jc (fun x y h => Subtype.ext (congrArg (fun e : E => e.1) h)) jcl
      exact (IsClosedEmbedding.id.prodMap h2).isClosedMap
    exact (isClosedMap_snd_of_compactSpace (X := Circle) (Y := E)).comp (b.isClosedMap.comp h1)
  have qth : ∀ p p', q p = q p' → th p.2 = th p'.2 := by
    rintro ⟨u, x⟩ ⟨u', x'⟩ h
    have h1 : (u : ℂ) • x.1 = (u' : ℂ) • x'.1 := congrArg (fun e : E => e.1) h
    have h2 : x'.1 = ((u' : ℂ)⁻¹ * u) • x.1 := by rw [mul_smul, h1, inv_smul_smul₀ (Circle.coe_ne_zero u')]
    have h3 : ((u' : ℂ)⁻¹ * u) • x.1 ∈ K := h2 ▸ x'.2
    have h4 := hc x _ (by rw [norm_mul, norm_inv, Circle.norm_coe, Circle.norm_coe]; simp) h3
    dsimp only
    rw [← h4]; exact congrArg th (Subtype.ext h2.symm)
  let t0 : E → ℝ := fun y => if h : ∃ p, q p = y then th h.choose.2 else 0
  have t0q : ∀ p, t0 (q p) = th p.2 := fun p => by
    have h : ∃ p', q p' = q p := ⟨p, rfl⟩
    change (if h : ∃ p', q p' = q p then th h.choose.2 else 0) = _
    rw [dite_eq_left h]; exact qth _ _ h.choose_spec
  have hT : IsClosed (range q) := qcl.isClosed_range
  have ct : ContinuousOn t0 (range q) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨q '' ((fun p => th p.2) ⁻¹' C), qcl _ (hC.preimage (th.continuous.comp continuous_snd)), ?_⟩
    ext y; constructor
    · rintro ⟨h1, p, rfl⟩
      exact ⟨⟨p, by change th p.2 ∈ C; rw [← t0q]; exact h1, rfl⟩, p, rfl⟩
    · rintro ⟨⟨p, h1, rfl⟩, -⟩
      exact ⟨by change t0 (q p) ∈ C; rw [t0q]; exact h1, p, rfl⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hT ⟨(range q).restrict t0, continuousOn_iff_continuous_restrict.1 ct⟩
  have gq : ∀ p, g (q p) = th p.2 := fun p => by
    have := DFunLike.congr_fun hg ⟨q p, p, rfl⟩
    exact this.trans (t0q p)
  let θ1 : E → ℝ := fun z => sSup ((fun u : Circle => g (cE u z)) '' univ)
  have c1 : Continuous θ1 := by
    refine IsCompact.continuous_sSup (f := fun (z : E) (u : Circle) => g (cE u z)) isCompact_univ ?_
    exact g.continuous.comp (cE_cont.comp (continuous_snd.prodMk continuous_fst))
  have a1 : ∀ x : K, θ1 (j x) = th x := fun x => by
    have : (fun u : Circle => g (cE u (j x))) = fun _ => th x := funext fun u => gq (u, x)
    change sSup ((fun u : Circle => g (cE u (j x))) '' univ) = _
    rw [this, image_univ, range_const, csSup_singleton]
  have b1 : ∀ u z, θ1 (cE u z) = θ1 z := fun u z => by
    change sSup ((fun v : Circle => g (cE v (cE u z))) '' univ) = sSup ((fun v : Circle => g (cE v z)) '' univ)
    congr 1; ext y; constructor
    · rintro ⟨v, -, rfl⟩; exact ⟨v * u, trivial, by dsimp only; rw [cE_mul]⟩
    · rintro ⟨v, -, rfl⟩; exact ⟨v * u⁻¹, trivial, by dsimp only; rw [cE_mul, inv_mul_cancel_right]⟩
  letI := Fintype.ofFinite G
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨⟨fun z => (∑ g : G, θ1 (gE g z)) / Fintype.card G, (continuous_finsetSum _ fun g _ => c1.comp (gE_cont g)).div_const _⟩, fun x => ?_, fun u z => ?_, fun g z => ?_⟩
  · change (∑ g : G, θ1 (gE g (j x))) / Fintype.card G = _
    have : ∀ g : G, θ1 (gE g (j x)) = th x := fun g => (a1 (g • x)).trans (hG g x)
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · change (∑ g : G, θ1 (gE g (cE u z))) / Fintype.card G = (∑ g : G, θ1 (gE g z)) / Fintype.card G
    congr 1; exact Finset.sum_congr rfl fun g _ => by rw [gE_cE, b1]
  · change (∑ h : G, θ1 (gE h (gE g z))) / Fintype.card G = (∑ h : G, θ1 (gE h z)) / Fintype.card G
    congr 1
    simp only [gE_mul]
    exact Equiv.sum_comp (Equiv.mulRight g) fun h => θ1 (gE h z)

end Ext

end MILROT

end

noncomputable section

namespace MILROT

open Set Topology Function N3REC

open scoped ContinuousMap

section Abs

variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
  [DistribMulAction G Z] [SMulCommClass G ℝ Z] [SMulCommClass G ℂ Z] [ContinuousConstSMul G Z] {D : ℕ} {F : Z → ℂ} (hF : GoodF G D F)

/-- **THE CORE, for a map.** `K` is an invariant set, `f` an equivariant map of `K` to `{Re F > 0}` with an equivariant left inverse `r`; the fixed sets of `K` and of the level `F = 1` are wedges of the same number of spheres of the same dimension.
Then `f` followed by `z ↦ F(z)^(-1/D) z` is a `G`-homotopy equivalence of `K` with the level `F = 1`. -/
theorem GoodF.core3 (K : SubMulAction G Z) (f : C(K, hF.U)) (hf : Eqv G f) (r : C(hF.U, K)) (hr : Eqv G r) (hrK : ∀ z : K, r (f z) = z)
    (hc : ∀ H : Subgroup G, SameW (Fx H K) (Fx H hF.M)) :
    ∃ f' : C(hF.M, K), Eqv G f' ∧ GHo G (f'.comp (hF.lam.comp f)) (ContinuousMap.id K) ∧ GHo G ((hF.lam.comp f).comp f') (ContinuousMap.id hF.M) := by
  have hw : ∀ H : Subgroup G, (fxm f hf H).IsWeakHomotopyEquivalence := fun H => by
    obtain ⟨u⟩ := hF.U_M.fxe H
    rcases hc H with ⟨h1, h2⟩ | ⟨N, k, h1, ⟨h2⟩⟩
    · have h3 : IsEmpty (Fx H hF.U) := ⟨fun x => h2.false (u.toFun x)⟩
      let e : Fx H K ≃ₜ Fx H hF.U := Homeomorph.empty
      have : fxm f hf H = e.toHomotopyEquiv.toFun := ContinuousMap.ext fun x => (h1.false x).elim
      rw [this]; exact e.toHomotopyEquiv.isWeakHomotopyEquivalence
    · obtain ⟨e, he⟩ := ret_he (hopf_all N k) h1 ⟨u.trans h2⟩ (fxm f hf H) (fxm r hr H) (by
        have : (fxm r hr H).comp (fxm f hf H) = ContinuousMap.id _ := ContinuousMap.ext fun x => Subtype.ext (hrK x.1)
        rw [this])
      rw [← he]; exact e.isWeakHomotopyEquivalence
  obtain ⟨Q, hQU, hQ, h, hh, hi⟩ := hF.compact_part
  have e0 : r.comp f = ContinuousMap.id K := ContinuousMap.ext hrK
  have h1 : GHo G (f.comp r) (ContinuousMap.id hF.U) := right_inv hF.U Q hF.U_open hQ hQU h hh hi f hf hw r hr (by rw [e0]; exact ⟨ContinuousMap.Homotopy.refl _, fun _ _ _ => rfl⟩)
  have hi1 : Eqv G (inc hF.M_U) := fun _ _ => rfl
  have hrM : Eqv G (r.comp (inc hF.M_U)) := fun g x => hr g (inc hF.M_U x)
  refine ⟨r.comp (inc hF.M_U), hrM, ?_, ?_⟩
  · have a1 : GHo G (r.comp (((inc hF.M_U).comp hF.lam).comp f)) (r.comp ((ContinuousMap.id _).comp f)) := (hF.inc_lam.right _ hf).left r hr
    have a2 : r.comp ((ContinuousMap.id _).comp f) = ContinuousMap.id K := e0
    rw [a2] at a1; exact a1
  · have a1 : GHo G (hF.lam.comp ((f.comp r).comp (inc hF.M_U))) (hF.lam.comp ((ContinuousMap.id _).comp (inc hF.M_U))) := (h1.right _ hi1).left _ hF.lam_eqv
    have a2 : hF.lam.comp ((ContinuousMap.id _).comp (inc hF.M_U)) = ContinuousMap.id _ := hF.lam_inc
    rw [a2] at a1; exact a1

/-- the constants of an angle function: on a connected space with the action of a finite group, a real function that changes by multiples of `2π` is invariant -/
theorem ang_inv {X : Type} [TopologicalSpace X] [PreconnectedSpace X] [MulAction G X] [ContinuousConstSMul G X] (th : C(X, ℝ)) (h : ∀ (g : G) x, ∃ k : ℤ, th (g • x) = th x + k * (2 * Real.pi)) (g : G) (x : X) : th (g • x) = th x := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  choose k hk using h
  have hkc : ∀ g, Continuous (k g) := fun g => by
    refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    have : ((↑) : ℤ → ℝ) ∘ k g = fun x => (th (g • x) - th x) / (2 * Real.pi) := funext fun x => by
      change (k g x : ℝ) = _; rw [hk]; field_simp; ring
    rw [this]
    exact ((th.continuous.comp (continuous_const_smul g)).sub th.continuous).div_const _
  have hcst : ∀ g x y, k g x = k g y := fun g x y => PreconnectedSpace.constant inferInstance (hkc g)
  have hpow : ∀ n : ℕ, th (g ^ n • x) = th x + n * (k g x * (2 * Real.pi)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, hk, ih, hcst g (g ^ n • x) x]; push_cast; ring
  have h1 := hpow (Nat.card G)
  rw [pow_card_eq_one', one_smul] at h1
  have h2 : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h3 : (k g x : ℝ) * (2 * Real.pi) = 0 := by
    have : (Nat.card G : ℝ) * ((k g x : ℝ) * (2 * Real.pi)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h2
  rw [hk, h3, add_zero]

end Abs

end MILROT

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open ODDPLAN (IsPkg IsSt)

open N3REC Module

open scoped ContinuousMap

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hM hst hm2 hH in
/-- the period cone is closed -/
theorem KC_closed : IsClosed (insert 0 (SETCMP.KC cs χ st m Φ')) := by
  have c0 : Continuous fun z : B → ℂ => toVC cs ((kap cs).symm z) := by
    have h3 : (fun z : B → ℂ => toVC cs ((kap cs).symm z)) = fun z => (vcH cs).symm z := by
      funext z
      rw [Homeomorph.eq_symm_apply]
      exact (kap cs).apply_symm_apply z
    rw [h3]; exact (vcH cs).symm.continuous
  have h : insert 0 (SETCMP.KC cs χ st m Φ') = (fun z => toVC cs ((kap cs).symm (Ps Φ' z))) ⁻¹' SETCMP.Cone1 cs χ st m := by
    ext z
    constructor
    · rintro (rfl | h)
      · change toVC cs ((kap cs).symm (Ps Φ' 0)) ∈ SETCMP.Cone1 cs χ st m
        rw [Ps_zero χ hH, map_zero, map_zero]; exact SETCMP.cone_zero hM χ hm2 hst
      · exact ((mem_KC χ hH z).1 h).2
    · intro h
      by_cases h0 : z = 0
      · exact Or.inl h0
      · exact Or.inr ((mem_KC χ hH z).2 ⟨h0, h⟩)
  rw [h]; exact (SETCMP.cone_closed hM χ hm2 hst).preimage (c0.comp (Ps Φ').continuous)

include hM hst hm2 hH in
/-- the cone without `0` is a wedge of spheres of dimension `n - 1` -/
theorem KK_whole : Nonempty (KK hM χ hm2 hst hH ≃ₕ Wdg ((m * χ.order + 1) ^ Fintype.card B) (Fintype.card B - 1)) := by
  obtain ⟨u⟩ := KK_wedge hM χ hm2 hst hH ⊥
  have h1 : fxS (Z := B → ℂ) (⊥ : Subgroup (GG cs (m * χ.order + 2))) = ⊤ := eq_top_iff.2 fun z _ g hg => by rw [Subgroup.mem_bot.1 hg, one_smul]
  have h2 : finrank ℂ (fxS (Z := B → ℂ) (⊥ : Subgroup (GG cs (m * χ.order + 2)))) = Fintype.card B := by rw [h1, finrank_top, finrank_fintype_fun_eq_card]
  rw [h2] at u
  have hB : 0 < Fintype.card B := by
    haveI : Nonempty B := hM.1
    exact Fintype.card_pos
  have h5 : (Fintype.card B : ℤ) - 1 = ((Fintype.card B - 1 : ℕ) : ℤ) := by omega
  rw [h5] at u
  obtain ⟨w⟩ := wdg7 ((m * χ.order + 1) ^ Fintype.card B) (Fintype.card B - 1)
  let E : KK hM χ hm2 hst hH ≃ₜ Fx (⊥ : Subgroup (GG cs (m * χ.order + 2))) (KK hM χ hm2 hst hH) :=
    { toFun := fun x => ⟨x, fun g hg => by rw [Subgroup.mem_bot.1 hg, one_smul]⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact ⟨E.toHomotopyEquiv.trans (u.trans w)⟩

/-- a root of unity as an element of the group -/
def rg (cs : CoxeterSystem M W) {D : ℕ} [NeZero D] (u : ℂ) (h : u ^ D = 1) : GG cs D := (1, rootsOfUnity.mkOfPowEq u h)

theorem rg_smul {D : ℕ} [NeZero D] (u : ℂ) (h : u ^ D = 1) (z : B → ℂ) : rg cs u h • z = u • z := by
  change u • LINEZ.gC cs 1 z = u • z
  rw [LINEZ.gC_one]

/-- the turn by the angle `t / D` -/
def tw (D : ℕ) (t : ℝ) : ℂ := Complex.exp (((t / D : ℝ) : ℂ) * Complex.I)

theorem tw_cont (D : ℕ) : Continuous (tw D) := by unfold tw; fun_prop

theorem tw_norm (D : ℕ) (t : ℝ) : ‖tw D t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem tw_ne (D : ℕ) (t : ℝ) : tw D t ≠ 0 := Complex.exp_ne_zero _

theorem tw_neg (D : ℕ) (t : ℝ) : tw D t * tw D (-t) = 1 := by
  unfold tw; rw [← Complex.exp_add]
  have : ((t / D : ℝ) : ℂ) * Complex.I + ((-t / D : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [this, Complex.exp_zero]

theorem tw_pow {D : ℕ} (hD : D ≠ 0) (t : ℝ) : tw D t ^ D = Complex.exp ((t : ℂ) * Complex.I) := by
  unfold tw; rw [← Complex.exp_nat_mul]; congr 1
  have : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hD
  push_cast; field_simp

end Per

end MILROT

end

noncomputable section

namespace MILROT

open Set Topology Function N3REC

open scoped ContinuousMap unitInterval

theorem sph_sc {k : ℕ} (hk : 2 ≤ k) : SimplyConnectedSpace (TopCat.sphere.{0} k) := by
  let f : C(Wdg 1 k, TopCat.sphere.{0} k) := TauCeti.WedgeSum.proj (fun _ : Fin 1 => TopCat.sphereBasepoint k) 0
  let g : C(TopCat.sphere.{0} k, Wdg 1 k) := TauCeti.WedgeSum.incl (fun _ : Fin 1 => TopCat.sphereBasepoint k) 0
  have h1 : f.comp g = ContinuousMap.id _ := ContinuousMap.ext fun z => TauCeti.WedgeSum.proj_incl_self (x := fun _ : Fin 1 => TopCat.sphereBasepoint k) 0 z
  have h2 : g.comp f = ContinuousMap.id _ := ContinuousMap.ext fun w => by
    induction w using TauCeti.WedgeSum.ind with
    | base => exact TauCeti.WedgeSum.incl_apply_self _
    | incl i z =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact congrArg (TauCeti.WedgeSum.incl (fun _ : Fin 1 => TopCat.sphereBasepoint k) 0) (TauCeti.WedgeSum.proj_incl_self (x := fun _ : Fin 1 => TopCat.sphereBasepoint k) 0 z)
  let E : TopCat.sphere.{0} k ≃ₕ Wdg 1 k := ⟨g, f, by rw [h1], by rw [h2]⟩
  have h : TopologicalSpace.IsNConnected 1 (TopCat.sphere.{0} k) := by
    have h3 := (ContinuousMap.HomotopyEquiv.isNConnected_space_iff E).2 (TopCat.isNConnected_sphereWedge_const (Fin 1) (by omega : 1 ≤ k))
    exact h3.mono (by omega)
  exact TopologicalSpace.isNConnected_one_iff_simplyConnectedSpace.1 h

theorem sph_lp (k : ℕ) : LocallyPathConnectedSpace (TopCat.sphere.{0} k) := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩
  haveI := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin k)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
  exact (Homeomorph.ulift (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).symm.locallyPathConnectedSpace

/-- a map of a wedge of spheres of dimension at least two to the circle has a lift to the line -/
theorem wdg_lift {N k : ℕ} (hk : 2 ≤ k) (φ : C(Wdg N k, Circle)) : ∃ h : C(Wdg N k, ℝ), ∀ w, Circle.exp (h w) = φ w := by
  haveI := sph_sc hk
  haveI := sph_lp k
  let b : Wdg N k := TauCeti.WedgeSum.base _
  obtain ⟨t0, ht0⟩ : ∃ t : ℝ, Circle.exp t = φ b := ⟨_, Circle.exp_arg _⟩
  have h1 : ∀ i : Fin N, ∃ F : C(TopCat.sphere.{0} k, ℝ), F (TopCat.sphereBasepoint k) = t0 ∧ Circle.exp ∘ F = φ.comp (TauCeti.WedgeSum.incl (fun _ : Fin N => TopCat.sphereBasepoint k) i) := fun i =>
    (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts (φ.comp (TauCeti.WedgeSum.incl (fun _ : Fin N => TopCat.sphereBasepoint k) i)) (TopCat.sphereBasepoint k) t0 (by
      rw [ht0]; exact congrArg φ (TauCeti.WedgeSum.incl_apply_self i).symm)).exists
  choose F f0 f1 using h1
  refine ⟨TauCeti.WedgeSum.lift F t0 f0, fun w => ?_⟩
  induction w using TauCeti.WedgeSum.ind with
  | base => exact ht0
  | incl i z => exact congrFun (f1 i) z

/-- the same for a space with the homotopy type of such a wedge -/
theorem he_lift {X : Type} [TopologicalSpace X] {N k : ℕ} (hk : 2 ≤ k) (hX : Nonempty (X ≃ₕ Wdg N k)) (φ : C(X, Circle)) : ∃ h : C(X, ℝ), ∀ x, Circle.exp (h x) = φ x := by
  obtain ⟨E⟩ := hX
  obtain ⟨h, hh⟩ := wdg_lift hk (φ.comp E.invFun)
  obtain ⟨H⟩ : (φ.comp (E.invFun.comp E.toFun)).Homotopic (φ.comp (ContinuousMap.id X)) := (ContinuousMap.Homotopic.refl φ).comp E.left_inv
  have h0 : ∀ a, H.toContinuousMap (0, a) = Circle.exp (h.comp E.toFun a) := fun a => (H.map_zero_left a).trans (hh (E.toFun a)).symm
  refine ⟨(Circle.isCoveringMap_exp.liftHomotopy H.toContinuousMap (h.comp E.toFun) h0).comp ⟨fun x => (1, x), by fun_prop⟩, fun x => ?_⟩
  have h1 := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H.toContinuousMap (h.comp E.toFun) h0) (1, x)
  exact h1.trans (H.map_one_left x)

/-- **(i) gives (ii)**: a continuous complex function without zero on a space with the homotopy type of a wedge of spheres of one dimension at least two has a continuous angle -/
theorem ang_ex {X : Type} [TopologicalSpace X] {N k : ℕ} (hk : 2 ≤ k) (hX : Nonempty (X ≃ₕ Wdg N k)) (F : C(X, ℂ)) (h0 : ∀ x, F x ≠ 0) :
    ∃ th : C(X, ℝ), ∀ x, F x = (‖F x‖ : ℂ) * Complex.exp ((th x : ℂ) * Complex.I) := by
  have hn : ∀ x, ‖(‖F x‖ : ℂ)⁻¹ * F x‖ = 1 := fun x => by
    rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 x))]
  let φ : C(X, Circle) := ⟨fun x => ⟨(‖F x‖ : ℂ)⁻¹ * F x, mem_sphere_zero_iff_norm.2 (hn x)⟩,
    (((Complex.continuous_ofReal.comp F.continuous.norm).inv₀ fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))).mul F.continuous).subtype_mk _⟩
  obtain ⟨th, hth⟩ := he_lift hk hX φ
  refine ⟨th, fun x => ?_⟩
  have h1 : Complex.exp ((th x : ℂ) * Complex.I) = (‖F x‖ : ℂ)⁻¹ * F x := (Circle.coe_exp (th x)).symm.trans (congrArg (fun c : Circle => (c : ℂ)) (hth x))
  rw [h1, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x)))]

end MILROT

end

noncomputable section

namespace MILROT

open Set Topology Function MvPolynomial

open scoped ComplexConjugate

section Eu

variable (G : Type) [Group G] (B : Type)

/-- the space `B → ℂ` with an invariant inner product -/
def Eu (_G : Type) (B : Type) : Type := B → ℂ

instance : AddCommGroup (Eu G B) := inferInstanceAs (AddCommGroup (B → ℂ))

instance : Module ℂ (Eu G B) := inferInstanceAs (Module ℂ (B → ℂ))

variable {G B} [Finite G] [Fintype B] [DistribMulAction G (B → ℂ)] [SMulCommClass G ℂ (B → ℂ)]

instance : DistribMulAction G (Eu G B) := inferInstanceAs (DistribMulAction G (B → ℂ))

instance : SMulCommClass G ℂ (Eu G B) := inferInstanceAs (SMulCommClass G ℂ (B → ℂ))

/-- the invariant inner product -/
def inG (x y : B → ℂ) : ℂ := letI := Fintype.ofFinite G; ∑ g : G, ∑ i, conj ((g • x) i) * (g • y) i

theorem inG_add (x y z : B → ℂ) : inG (G := G) (x + y) z = inG (G := G) x z + inG (G := G) y z := by
  letI := Fintype.ofFinite G
  unfold inG
  simp only [← Finset.sum_add_distrib, smul_add, Pi.add_apply, map_add, add_mul]

theorem inG_mul (x y : B → ℂ) (r : ℂ) : inG (G := G) (r • x) y = conj r * inG (G := G) x y := by
  letI := Fintype.ofFinite G
  unfold inG
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm g r, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

instance euCore : InnerProductSpace.Core ℂ (Eu G B) where
  inner x y := inG (G := G) x y
  conj_inner_symm x y := by
    letI := Fintype.ofFinite G
    change conj (∑ g : G, ∑ i, conj ((g • (y : B → ℂ)) i) * (g • (x : B → ℂ)) i) = ∑ g : G, ∑ i, conj ((g • (x : B → ℂ)) i) * (g • (y : B → ℂ)) i
    rw [map_sum]; refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  re_inner_nonneg x := by
    letI := Fintype.ofFinite G
    change 0 ≤ (∑ g : G, ∑ i, conj ((g • (x : B → ℂ)) i) * (g • (x : B → ℂ)) i).re
    rw [Complex.re_sum]; refine Finset.sum_nonneg fun g _ => ?_
    rw [Complex.re_sum]; refine Finset.sum_nonneg fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
  add_left x y z := inG_add (G := G) (x : B → ℂ) (y : B → ℂ) (z : B → ℂ)
  smul_left x y r := inG_mul (G := G) (x : B → ℂ) (y : B → ℂ) r
  definite x h := by
    letI := Fintype.ofFinite G
    have h1 : (∑ g : G, ∑ i, conj ((g • (x : B → ℂ)) i) * (g • (x : B → ℂ)) i) = 0 := h
    have h2 : (∑ g : G, ∑ i, Complex.normSq ((g • (x : B → ℂ)) i)) = 0 := by
      have h3 : ((∑ g : G, ∑ i, Complex.normSq ((g • (x : B → ℂ)) i) : ℝ) : ℂ) = 0 := by
        rw [← h1]; push_cast
        exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj]
      exact_mod_cast h3
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _).1 h2 1 (Finset.mem_univ _)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).1 h4
    refine funext fun i => ?_
    have := Complex.normSq_eq_zero.1 (h5 i (Finset.mem_univ i))
    rwa [one_smul] at this

instance euN : NormedAddCommGroup (Eu G B) := (euCore (G := G) (B := B)).toNormedAddCommGroup

instance euI : InnerProductSpace ℂ (Eu G B) := InnerProductSpace.ofCore (euCore (G := G) (B := B)).toCore

instance : FiniteDimensional ℂ (Eu G B) := inferInstanceAs (FiniteDimensional ℂ (B → ℂ))

theorem euN_sq (x : Eu G B) : ‖x‖ = Real.sqrt (RCLike.re (inG (G := G) (x : B → ℂ) (x : B → ℂ))) := rfl

instance euU : N3RATL.UA G (Eu G B) where
  comm g c x := smul_comm g c x
  nrm g x := by
    rw [euN_sq, euN_sq]
    congr 2
    letI := Fintype.ofFinite G
    change ∑ h : G, ∑ i, conj ((h • g • (x : B → ℂ)) i) * (h • g • (x : B → ℂ)) i = ∑ h : G, ∑ i, conj ((h • (x : B → ℂ)) i) * (h • (x : B → ℂ)) i
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulRight g) fun h => ∑ i, conj ((h • (x : B → ℂ)) i) * (h • (x : B → ℂ)) i

/-- the identity as a linear map -/
def euL : Eu G B →ₗ[ℂ] (B → ℂ) := LinearMap.id

def euL' : (B → ℂ) →ₗ[ℂ] Eu G B := LinearMap.id

theorem euL_c : Continuous (euL (G := G) (B := B)) := LinearMap.continuous_of_finiteDimensional _

theorem euL'_c : Continuous (euL' (G := G) (B := B)) := LinearMap.continuous_of_finiteDimensional _

end Eu

section Pc

variable {G : Type} [Group G] [Finite G] {B : Type} [Fintype B] [DistribMulAction G (B → ℂ)] [SMulCommClass G ℝ (B → ℂ)] [SMulCommClass G ℂ (B → ℂ)] [ContinuousConstSMul G (B → ℂ)]

/-- a polynomial as a function on the inner product space -/
def evE (G : Type) {B : Type} (P : MvPolynomial B ℂ) (x : Eu G B) : ℂ := eval (x : B → ℂ) P

theorem lv_eq {D : ℕ} {P : MvPolynomial B ℂ} (hF : GoodF G D fun z => eval z P) [N3RATL.Iv G (evE G P)] : N3REC.GEquiv G hF.M (N3RATL.Lv (evE G P)) := by
  let e : hF.M ≃ₜ N3RATL.Lv (evE G P) :=
    { toFun := fun x => ⟨euL' x.1, x.2⟩
      invFun := fun x => ⟨euL (G := G) x.1, x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := (euL'_c.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (euL_c.comp continuous_subtype_val).subtype_mk _ }
  exact N3RATL.GEq.of_homeo e fun g x => rfl

theorem polF {D : ℕ} {P : MvPolynomial B ℂ} (h1 : P.IsHomogeneous D) : N3RATL.PolF D (evE G P) := by
  let σ : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  have h2 : (rename σ P).IsHomogeneous D := h1.rename_isHomogeneous
  have h3 := N3RATL.PolF.mk' (E := Eu G B) h2 ((LinearMap.funLeft ℂ ℂ σ.symm).comp euL)
  have h4 : (fun x : Eu G B => eval (((LinearMap.funLeft ℂ ℂ σ.symm).comp euL) x) (rename σ P)) = evE G P := funext fun x => by
    rw [eval_rename]
    unfold evE
    congr 2
    funext i
    change (x : B → ℂ) (σ.symm (σ i)) = _
    rw [Equiv.symm_apply_apply]
  rwa [h4] at h3

theorem fdE {D : ℕ} {P : MvPolynomial B ℂ} (hF : GoodF G D fun z => eval z P) (x : Eu G B) (hx : x ≠ 0) : fderiv ℂ (evE G P) x ≠ 0 := fun h => hx (by
  let L : Eu G B →L[ℂ] (B → ℂ) := ⟨euL, euL_c⟩
  refine hF.crit (L x) (ContinuousLinearMap.ext fun y => ?_)
  have h1 : evE G P = (fun z => eval z P) ∘ L := rfl
  rw [h1, fderiv_comp x ((ev_smooth P).differentiable one_ne_zero _) L.differentiableAt, L.fderiv] at h
  exact DFunLike.congr_fun h (euL' y))

/-- **THE PENCIL**: the levels of two good forms of one degree are `G`-homotopy equivalent -/
theorem pencil {t : ℕ} {P Q : MvPolynomial B ℂ} (hP : P.IsHomogeneous (t + 1)) (hQ : Q.IsHomogeneous (t + 1)) (hF : GoodF G (t + 1) fun z => eval z P) (hF' : GoodF G (t + 1) fun z => eval z Q) :
    N3REC.GEquiv G hF.M hF'.M := by
  haveI i1 : N3RATL.Iv G (evE G P) := ⟨fun g x => hF.inv g x⟩
  haveI i2 : N3RATL.Iv G (evE G Q) := ⟨fun g x => hF'.inv g x⟩
  have pP := polF (G := G) hP
  have pQ := polF (G := G) hQ
  exact (lv_eq hF).trans ((N3RATL.lv_om pP.isF (by omega)).trans ((N3RATL.om_same pP pQ (fdE hF) (fdE hF')).trans ((N3RATL.lv_om pQ.isF (by omega)).symm.trans (lv_eq hF').symm)))

end Pc

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open MvPolynomial (eval pderiv)

open N3REC (Eqv GHo GEquiv)

section St

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- a GOOD form of degree `D`: homogeneous, `W`-invariant, only `0` is critical -/
structure IsGood (cs : CoxeterSystem M W) (D : ℕ) (P : MvPolynomial B ℂ) : Prop where
  hom : P.IsHomogeneous D
  inv : ∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P
  crit : ∀ x : B → ℂ, (∀ i, eval x (pderiv i P) = 0) → x = 0

theorem IsGood.inv' {cs : CoxeterSystem M W} {D : ℕ} {P : MvPolynomial B ℂ} (h : IsGood cs D P) (g : GG cs D) (z : B → ℂ) : eval (g • z) P = eval z P := by
  rw [gg_smul, ev_smul h.hom, h.inv, show ((g.2 : ℂˣ) : ℂ) ^ D = 1 from (mem_rootsOfUnity' D _).1 g.2.2, one_mul]

/-- the level `P = 1` with the action of `W × μ_D` -/
def IsGood.Lev {cs : CoxeterSystem M W} {D : ℕ} {P : MvPolynomial B ℂ} (h : IsGood cs D P) : SubMulAction (GG cs D) (B → ℂ) := ⟨{z | eval z P = 1}, fun g z hz => (h.inv' g z).trans hz⟩

theorem IsGood.goodF {cs : CoxeterSystem M W} {D : ℕ} (hD : D ≠ 0) {P : MvPolynomial B ℂ} (h : IsGood cs D P) : GoodF (GG cs D) D fun z => eval z P :=
  haveI : NeZero D := ⟨hD⟩
  goodF_poly hD h.hom h.inv' h.crit

/-- `f` is a `G`-homotopy equivalence -/
def IsGHE (G : Type) [Group G] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] (f : C(X, Y)) : Prop :=
  Eqv G f ∧ ∃ f' : C(Y, X), Eqv G f' ∧ GHo G (f'.comp f) (ContinuousMap.id X) ∧ GHo G (f.comp f') (ContinuousMap.id Y)

theorem IsGHE.gequiv {G : Type} [Group G] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {f : C(X, Y)} (h : IsGHE G f) : GEquiv G X Y := by
  obtain ⟨a, f', b, c, d⟩ := h; exact ⟨f, f', a, b, c, d⟩

/-- `th` is an angle function of `P` on `X` -/
def IsAng {X : Type} (F : X → ℂ) (th : X → ℝ) : Prop := ∀ x, F x = (‖F x‖ : ℂ) * Complex.exp ((th x : ℂ) * Complex.I)

variable {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

variable (hMB : CRGFIB.MilnorBouquet) (hMO : CRGFIB.MilnorOrlik) {P : MvPolynomial B ℂ} (hP : IsGood cs (m * χ.order + 2) P)

/-- **(i) gives (ii) in rank at least three** -/
theorem red_i (h3 : 3 ≤ Fintype.card B) (P : MvPolynomial B ℂ) (h0 : ∀ z ∈ SETCMP.KC cs χ st m Φ', eval z P ≠ 0) :
    ∃ th : C(KK hM χ hm2 hst hH, ℝ), IsAng (fun x : KK hM χ hm2 hst hH => eval x.1 P) th :=
  ang_ex (by omega : 2 ≤ Fintype.card B - 1) (KK_whole hM χ hm2 hst hH) ⟨fun x => eval x.1 P, (ev_smooth P).continuous.comp continuous_subtype_val⟩ fun x => h0 x.1 x.2

/-- the levels of two good forms of the same degree -/
theorem lev_same {D : ℕ} (hD : D ≠ 0) {P Q : MvPolynomial B ℂ} (hP : IsGood cs D P) (hQ : IsGood cs D Q) : GEquiv (GG cs D) hP.Lev hQ.Lev := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD
  haveI : NeZero (t + 1) := ⟨by omega⟩
  exact pencil hP.hom hQ.hom (hP.goodF hD) (hQ.goodF hD)

end St

end MILROT

end

noncomputable section

namespace MILROT

open Set Topology Function N3REC HXP3T95HT

open N3LAT

section Abs

variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [DistribMulAction G Z] [SMulCommClass G ℝ Z] [ContinuousConstSMul G Z]

variable {V : Type} [Fintype V] [DecidableEq V] [MulAction G V] {L : Finset (Finset V)} [GInv G L]

theorem co_compact : CompactSpace (R L) := by
  have h1 : (HXP3T95HW.Coord L : Set (V → ℝ)) = ⋃ s ∈ (L : Set (Finset V)), {t : V → ℝ | (∀ a, 0 ≤ t a) ∧ ∑ a, t a = 1 ∧ ∀ a, a ∉ s → t a = 0} := by
    ext t
    simp only [mem_iUnion]
    constructor
    · intro h; obtain ⟨a, b, s, hs, c⟩ := mem_co.1 h; exact ⟨s, hs, a, b, c⟩
    · rintro ⟨s, hs, a, b, c⟩; exact mem_co.2 ⟨a, b, s, hs, c⟩
  refine isCompact_iff_compactSpace.1 ?_
  rw [h1]
  refine L.finite_toSet.isCompact_biUnion fun s _ => ?_
  refine (isCompact_univ_pi fun _ : V => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ fun t ht a _ => ⟨ht.1 a, ?_⟩
  · refine IsClosed.inter (s₁ := {t : V → ℝ | ∀ a, 0 ≤ t a}) (s₂ := {t : V → ℝ | ∑ a, t a = 1 ∧ ∀ a, a ∉ s → t a = 0}) ?_ (IsClosed.inter (s₁ := {t : V → ℝ | ∑ a, t a = 1}) (s₂ := {t : V → ℝ | ∀ a, a ∉ s → t a = 0}) ?_ ?_)
    · simp only [setOf_forall]; exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    · exact isClosed_eq (f := fun t : V → ℝ => ∑ a, t a) (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const
    · simp only [setOf_forall]; exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (continuous_apply a) continuous_const
  · rw [← ht.2.1]; exact Finset.single_le_sum (fun b _ => ht.1 b) (Finset.mem_univ a)

omit [SMulCommClass G ℝ Z] [ContinuousConstSMul G Z] [NormedSpace ℝ Z] in
theorem gaP {z : Z} (h : z ≠ 0) : 0 < gau G z := (norm_pos_iff.2 h).trans_le (gau_ge z)

omit [ContinuousConstSMul G Z] in
theorem gaR {r : ℝ} (hr : 0 ≤ r) (z : Z) : gau G (r • z) = r * gau G z := by
  letI := Fintype.ofFinite G
  unfold gau
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [smul_comm, norm_smul, Real.norm_of_nonneg hr]

/-- **THE CONE OVER A COMPLEX.** `ρ` gives an equivariant family of vectors on the vertices such that the coefficients of a point in the cones of the faces are unique. Then the realization and the cone without `0` are `G`-homotopy equivalent, by the linear map. -/
theorem cplx_he (ρ : V → Z) (hρ : ∀ (g : G) v, ρ (g • v) = g • ρ v) (h0 : ∅ ∈ L)
    (uq : ∀ s ∈ L, ∀ t ∈ L, ∀ a b : V → ℝ, (∀ v, 0 ≤ a v) → (∀ v, 0 ≤ b v) → (∀ v, v ∉ s → a v = 0) → (∀ v, v ∉ t → b v = 0) → ∑ v, a v • ρ v = ∑ v, b v • ρ v → a = b)
    (C : SubMulAction G Z) (hC : ∀ z, z ∈ C ↔ z ≠ 0 ∧ ∃ s ∈ L, z ∈ F74.coneOf ρ s) :
    ∃ F : C(R L, C), (∀ x, (F x).1 = ∑ v, x.1 v • ρ v) ∧ IsGHE G F := by
  haveI := co_compact (L := L)
  let F0 : R L → Z := fun x => ∑ v, x.1 v • ρ v
  have F0c : Continuous F0 := continuous_finsetSum _ fun v _ => ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  have F0ne : ∀ x, F0 x ≠ 0 := fun x h => by
    obtain ⟨a, b, s, hs, c⟩ := mem_co.1 x.2
    have h1 := uq s hs ∅ h0 x.1 (fun _ => 0) a (fun _ => le_rfl) c (fun _ _ => rfl) (h.trans (by simp))
    rw [h1] at b; simp at b
  have F0C : ∀ x, F0 x ∈ C := fun x => by
    obtain ⟨a, b, s, hs, c⟩ := mem_co.1 x.2
    refine (hC _).2 ⟨F0ne x, s, hs, x.1, fun v _ => a v, ?_⟩
    exact (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [c v hv, zero_smul]).symm
  have F0g : ∀ (g : G) x, F0 (g • x) = g • F0 x := fun g x => by
    change ∑ v, x.1 (g⁻¹ • v) • ρ v = g • ∑ v, x.1 v • ρ v
    rw [Finset.smul_sum, ← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm V)]
    refine Finset.sum_congr rfl fun v _ => ?_
    change x.1 (g⁻¹ • g • v) • ρ (g • v) = _
    rw [inv_smul_smul, hρ, ← smul_comm g]
  have Cp : ∀ z ∈ C, ∀ r : ℝ, 0 < r → r • z ∈ C := fun z hz r hr => by
    obtain ⟨h1, s, hs, l, hl, e⟩ := (hC z).1 hz
    exact (hC _).2 ⟨smul_ne_zero hr.ne' h1, s, hs, fun v => r * l v, fun v hv => mul_nonneg hr.le (hl v hv), by rw [e, Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [mul_smul]⟩
  let S : Type := {z : Z // z ∈ C ∧ gau G z = 1}
  have gp : ∀ x, 0 < gau G (F0 x) := fun x => gaP (F0ne x)
  have sg : ∀ z : Z, z ≠ 0 → gau G ((gau G z)⁻¹ • z) = 1 := fun z hz => by rw [gaR (inv_nonneg.2 (gaP hz).le), inv_mul_cancel₀ (gaP hz).ne']
  let q : R L → S := fun x => ⟨(gau G (F0 x))⁻¹ • F0 x, Cp _ (F0C x) _ (inv_pos.2 (gp x)), sg _ (F0ne x)⟩
  have qc : Continuous q := (((gau_cont.comp F0c).inv₀ fun x => (gp x).ne').smul F0c).subtype_mk _
  have qi : Injective q := fun x y h => by
    have h1 : (gau G (F0 x))⁻¹ • F0 x = (gau G (F0 y))⁻¹ • F0 y := congrArg Subtype.val h
    obtain ⟨a, b, s, hs, c⟩ := mem_co.1 x.2
    obtain ⟨a', b', s', hs', c'⟩ := mem_co.1 y.2
    have px := inv_pos.2 (gp x)
    have py := inv_pos.2 (gp y)
    have h2 := uq s hs s' hs' (fun v => (gau G (F0 x))⁻¹ * x.1 v) (fun v => (gau G (F0 y))⁻¹ * y.1 v) (fun v => mul_nonneg px.le (a v)) (fun v => mul_nonneg py.le (a' v))
      (fun v hv => by change _ * _ = _; rw [c v hv, mul_zero]) (fun v hv => by change _ * _ = _; rw [c' v hv, mul_zero]) (by
        have e : ∀ (r : ℝ) (x : V → ℝ), ∑ v, (r * x v) • ρ v = r • ∑ v, x v • ρ v := fun r x => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [mul_smul]
        rw [e, e]; exact h1)
    have h3 : (gau G (F0 x))⁻¹ = (gau G (F0 y))⁻¹ := by
      have := congrArg (fun a : V → ℝ => ∑ v, a v) h2
      simp only [← Finset.mul_sum] at this
      rw [b, b', mul_one, mul_one] at this; exact this
    refine Subtype.ext (funext fun v => ?_)
    have h4 := congrFun h2 v
    change (gau G (F0 x))⁻¹ * x.1 v = (gau G (F0 y))⁻¹ * y.1 v at h4
    rw [h3] at h4
    exact mul_left_cancel₀ py.ne' h4
  have qs : Surjective q := fun z => by
    obtain ⟨h1, s, hs, l, hl, e⟩ := (hC z.1).1 z.2.1
    let l' : V → ℝ := fun v => if v ∈ s then l v else 0
    have l0 : ∀ v, 0 ≤ l' v := fun v => by change 0 ≤ if v ∈ s then l v else 0; split_ifs with h; exacts [hl v h, le_rfl]
    have l1 : ∀ v, v ∉ s → l' v = 0 := fun v hv => if_neg hv
    have e' : z.1 = ∑ v, l' v • ρ v := by
      rw [e]
      refine (Finset.sum_congr rfl fun v hv => ?_).trans (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [l1 v hv, zero_smul])
      change _ = (if v ∈ s then l v else 0) • ρ v
      rw [if_pos hv]
    have lp : 0 < ∑ v, l' v := by
      refine (Finset.sum_nonneg fun v _ => l0 v).lt_of_ne fun h => h1 ?_
      rw [e']
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun v _ => l0 v).1 h.symm v hv, zero_smul]
    let x : R L := ⟨fun v => (∑ v, l' v)⁻¹ * l' v, mem_co.2 ⟨fun v => mul_nonneg (inv_nonneg.2 lp.le) (l0 v), by rw [← Finset.mul_sum, inv_mul_cancel₀ lp.ne'], s, hs, fun v hv => by rw [l1 v hv, mul_zero]⟩⟩
    have e2 : F0 x = (∑ v, l' v)⁻¹ • z.1 := by
      rw [e', Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ => by change (_ * _) • _ = _; rw [mul_smul]
    refine ⟨x, Subtype.ext ?_⟩
    change (gau G (F0 x))⁻¹ • F0 x = z.1
    rw [e2, gaR (inv_nonneg.2 lp.le), z.2.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ lp.ne', one_smul]
  let h : R L ≃ₜ S := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q ⟨qi, qs⟩) qc
  have hq : ∀ x, h x = q x := fun x => rfl
  have Cne : ∀ z : C, z.1 ≠ 0 := fun z => ((hC z.1).1 z.2).1
  let n : C → S := fun z => ⟨(gau G z.1)⁻¹ • z.1, Cp _ z.2 _ (inv_pos.2 (gaP (Cne z))), sg _ (Cne z)⟩
  have nc : Continuous n := (((gau_cont.comp continuous_subtype_val).inv₀ fun z => (gaP (Cne z)).ne').smul continuous_subtype_val).subtype_mk _
  let F : C(R L, C) := ⟨fun x => ⟨F0 x, F0C x⟩, F0c.subtype_mk _⟩
  let F' : C(C, R L) := ⟨fun z => h.symm (n z), h.symm.continuous.comp nc⟩
  have FF : F'.comp F = ContinuousMap.id _ := ContinuousMap.ext fun x => h.symm_apply_apply x
  have kF : ∀ z : C, (gau G (F0 (F' z)))⁻¹ • F0 (F' z) = (gau G z.1)⁻¹ • z.1 := fun z => congrArg Subtype.val (h.apply_symm_apply (n z))
  have kF' : ∀ z : C, ∃ r : ℝ, 0 < r ∧ F0 (F' z) = r • z.1 := fun z => by
    refine ⟨gau G (F0 (F' z)) * (gau G z.1)⁻¹, mul_pos (gp _) (inv_pos.2 (gaP (Cne z))), ?_⟩
    rw [mul_smul, ← kF, smul_smul, mul_inv_cancel₀ (gp _).ne', one_smul]
  have F'g : Eqv G F' := fun g z => h.injective (by
    change h (h.symm (n (g • z))) = h (g • h.symm (n z))
    rw [h.apply_symm_apply]
    refine Subtype.ext ?_
    change (gau G (g • z.1))⁻¹ • g • z.1 = (gau G (F0 (g • F' z)))⁻¹ • F0 (g • F' z)
    rw [F0g, gau_smul, gau_smul, ← smul_comm g, ← smul_comm g, kF])
  refine ⟨F, fun x => rfl, fun g x => Subtype.ext (F0g g x), F', F'g, by rw [FF]; exact ⟨ContinuousMap.Homotopy.refl _, fun g t x => rfl⟩, ⟨⟨⟨fun p => ⟨(1 - p.1.1) • F0 (F' p.2) + p.1.1 • p.2.1, ?_⟩, ?_⟩, fun z => ?_, fun z => ?_⟩, fun g t z => ?_⟩⟩
  · obtain ⟨r, hr, e⟩ := kF' p.2
    rw [e, smul_smul, ← add_smul]
    refine Cp _ p.2.2 _ ?_
    have h1 := mul_nonneg (sub_nonneg.2 p.1.2.2) hr.le
    rcases p.1.2.1.eq_or_lt with h4 | h4
    · rw [← h4]; simpa using hr
    · linarith
  · refine Continuous.subtype_mk ?_ _
    have := F0c.comp F'.continuous
    fun_prop
  · exact Subtype.ext (by change (1 - (0 : ℝ)) • F0 (F' z) + (0 : ℝ) • z.1 = F0 (F' z); simp)
  · exact Subtype.ext (by change (1 - (1 : ℝ)) • F0 (F' z) + (1 : ℝ) • z.1 = z.1; simp)
  · refine Subtype.ext ?_
    change (1 - t.1) • F0 (F' (g • z)) + t.1 • (g • z.1) = g • ((1 - t.1) • F0 (F' z) + t.1 • z.1)
    rw [F'g, F0g, smul_add, smul_comm g, smul_comm g]

end Abs

/-- the coefficients in the cones of a complete fan are unique -/
theorem fan_uq {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (h : F74.IsCompleteFan E ρ Φ) {s t : Finset ι} (hs : s ∈ Φ) (ht : t ∈ Φ)
    {a b : ι → ℝ} (a0 : ∀ v, 0 ≤ a v) (b0 : ∀ v, 0 ≤ b v) (a1 : ∀ v, v ∉ s → a v = 0) (b1 : ∀ v, v ∉ t → b v = 0) (e : ∑ v ∈ s, a v • ρ v = ∑ v ∈ t, b v • ρ v) : a = b := by
  classical
  have h1 : ∑ v ∈ s, a v • ρ v ∈ F74.coneOf ρ (s ∩ t) := by
    rw [← h.2.2.2.1 s hs t ht]
    exact ⟨⟨a, fun v _ => a0 v, rfl⟩, ⟨b, fun v _ => b0 v, e⟩⟩
  obtain ⟨m, hm, e1⟩ := h1
  have k : ∀ u : Finset ι, u ∈ Φ → s ∩ t ⊆ u → ∀ c : ι → ℝ, ∑ v ∈ u, c v • ρ v = ∑ v ∈ s ∩ t, m v • ρ v → ∀ v ∈ u, c v = if v ∈ s ∩ t then m v else 0 := fun u hu hsu c hc v hv => by
    refine ROTCM.eq_of (h.2.2.1 u hu) (g := fun v => if v ∈ s ∩ t then m v else 0) (hc.trans ?_) hv
    refine (Finset.sum_congr rfl fun v hv => ?_).trans (Finset.sum_subset hsu fun v _ hv => ?_)
    · rw [if_pos hv]
    · rw [if_neg hv, zero_smul]
  have ka := k s hs Finset.inter_subset_left a e1
  have kb := k t ht Finset.inter_subset_right b (e.symm.trans e1)
  funext v
  by_cases hvs : v ∈ s
  · by_cases hvt : v ∈ t
    · rw [ka v hvs, kb v hvt]
    · rw [ka v hvs, if_neg fun h => hvt (Finset.mem_inter.1 h).2, b1 v hvt]
  · by_cases hvt : v ∈ t
    · rw [a1 v hvs, kb v hvt, if_neg fun h => hvs (Finset.mem_inter.1 h).1]
    · rw [a1 v hvs, b1 v hvt]

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- the vertices of `CPF^(m)(W)` -/
def VT (χ : Bicolouring cs) (m : ℕ) : Type := {v : FUSS.FussVtx B // v ∈ verts (P1OF.cpfL cs χ m)}

instance (χ : Bicolouring cs) (m : ℕ) : Fintype (VT χ m) := inferInstanceAs (Fintype {v : FUSS.FussVtx B // v ∈ verts (P1OF.cpfL cs χ m)})

instance (χ : Bicolouring cs) (m : ℕ) : DecidableEq (VT χ m) := inferInstanceAs (DecidableEq {v : FUSS.FussVtx B // v ∈ verts (P1OF.cpfL cs χ m)})

/-- a vertex as a triple (root, colour, point) -/
def vv {χ : Bicolouring cs} {m : ℕ} (v : VT χ m) : FUSS.FussVtx B := v.1

theorem vv_inj {χ : Bicolouring cs} {m : ℕ} : Function.Injective (vv (χ := χ) (m := m)) := Subtype.val_injective

theorem vv_mem {χ : Bicolouring cs} {m : ℕ} (v : VT χ m) : vv v ∈ verts (P1OF.cpfL cs χ m) := v.2

/-- the complex `CPF^(m)(W)` as a family of sets of its vertices -/
def Kx (χ : Bicolouring cs) (m : ℕ) : Finset (Finset (VT χ m)) := by
  classical exact Finset.univ.filter fun s => s.image vv ∈ P1OF.cpfL cs χ m

theorem mem_Kx {χ : Bicolouring cs} {m : ℕ} {s : Finset (VT χ m)} : s ∈ Kx χ m ↔ s.image vv ∈ P1OF.cpfL cs χ m := by unfold Kx; simp

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)

/-- the vector of a vertex in complex coordinates -/
def rc (v : FUSS.FussVtx B) : B → ℂ := kap cs (FUSSRAY.ray χ m false v)

include hM hm2 in
theorem rc_inj {v v' : FUSS.FussVtx B} (hv : v ∈ verts (P1OF.cpfL cs χ m)) (hv' : v' ∈ verts (P1OF.cpfL cs χ m)) (h : rc χ (m := m) v = rc χ (m := m) v') : v = v' :=
  FUSSRAY.ray_inj' (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl (by omega : 1 ≤ m) hv hv' ((kap cs).injective h)

include hM hm2 in
theorem rc_row (j : ℕ) (g : GG cs (m * χ.order + 2)) (hg : ((g.2 : ℂˣ) : ℂ)⁻¹ = Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)) {v : FUSS.FussVtx B} (hv : v ∈ verts (P1OF.cpfL cs χ m)) :
    rc χ (m := m) (FUSSRAY.rotT χ m (j, g.1) v) = g • rc χ (m := m) v := by
  have h1 := FUSSRAY.ray_row (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl (by omega : 1 ≤ m) (j, g.1) hv
  have h2 := congrArg (kap cs) h1
  have h3 : Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • rc χ (m := m) (FUSSRAY.rotT χ m (j, g.1) v) = LINEZ.gC cs g.1 (rc χ (m := m) v) :=
    (kap_rot _ _).symm.trans (h2.trans (kap_W _ _))
  rw [← hg] at h3
  rw [gg_smul, ← h3, smul_smul, mul_inv_cancel₀ (Units.ne_zero _), one_smul]

include hM hm2 in
theorem rot_vert (p : ℕ × W) {v : FUSS.FussVtx B} (hv : v ∈ verts (P1OF.cpfL cs χ m)) : FUSSRAY.rotT χ m p v ∈ verts (P1OF.cpfL cs χ m) :=
  (FUSSRAY.Rit (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl (by omega : 1 ≤ m) p.1 (FUSSRAY.W_vert (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl (by omega : 1 ≤ m) p.2 hv)).1

/-- the number of rotation steps of a root of unity -/
def stpn (g : GG cs (m * χ.order + 2)) : ℕ := (root_ex χ (g.2)⁻¹).choose

theorem stpn_spec (g : GG cs (m * χ.order + 2)) : ((g.2 : ℂˣ) : ℂ)⁻¹ = Complex.exp (((2 * Real.pi * ((stpn χ g : ℕ) : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) := by
  refine Eq.trans ?_ (root_ex χ (g.2)⁻¹).choose_spec
  simp

/-- the vertex `R^j (w v)` for `ζ^(-1) = exp(2πij/D)` -/
def mvx (g : GG cs (m * χ.order + 2)) (v : VT χ m) : VT χ m := ⟨FUSSRAY.rotT χ m (stpn χ g, g.1) (vv v), rot_vert hM χ hm2 _ (vv_mem v)⟩

theorem mvx_rc (g : GG cs (m * χ.order + 2)) (v : VT χ m) : rc χ (m := m) (vv (mvx hM χ hm2 g v)) = g • rc χ (m := m) (vv v) := rc_row hM χ hm2 _ g (stpn_spec χ g) (vv_mem v)

include hM hm2 in
theorem vt_ext {v v' : VT χ m} (h : rc χ (m := m) (vv v) = rc χ (m := m) (vv v')) : v = v' := vv_inj (rc_inj hM χ hm2 (vv_mem v) (vv_mem v') h)

/-- the action of `W × μ_D` on the vertices: `(w, ζ) v = R^j (w v)` for `ζ^(-1) = exp(2πij/D)` -/
@[reducible] def vtA : MulAction (GG cs (m * χ.order + 2)) (VT χ m) where
  smul g v := mvx hM χ hm2 g v
  one_smul v := vt_ext hM χ hm2 ((mvx_rc hM χ hm2 1 v).trans (one_smul _ _))
  mul_smul g g' v := vt_ext hM χ hm2 (by
    refine (mvx_rc hM χ hm2 (g * g') v).trans ?_
    rw [mul_smul, ← mvx_rc hM χ hm2 g' v, ← mvx_rc hM χ hm2 g (mvx hM χ hm2 g' v)]
    rfl)

include hM hm2 in
theorem kx_fan : ∃ Φ, FUSSRED.IsFussFan cs χ m Φ := by
  obtain ⟨Φ, hF, -⟩ := FUSSFAN.p_fan B W M cs hM χ m hm2
  exact ⟨Φ, hF⟩

theorem mvx_kx (g : GG cs (m * χ.order + 2)) {s : Finset (VT χ m)} (hs : s ∈ Kx χ m) : s.image (mvx hM χ hm2 g) ∈ Kx χ m := by
  obtain ⟨Φ, hF⟩ := kx_fan hM χ hm2
  have h1 := (hF.2.1 false _).2 (mem_Kx.1 hs)
  have h2 := FUSSRED.fan_rot (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) hF (stpn χ g, g.1) h1
  refine mem_Kx.2 ((hF.2.1 false _).1 ?_)
  convert h2 using 1
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩

include hM hm2 in
theorem kx_empty : ∅ ∈ Kx χ m := mem_Kx.2 (by
  rw [Finset.image_empty]
  exact (FUSSRAY.cpf_cx (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl (by omega : 1 ≤ m)).1)

include hM hm2 in
theorem kx_uq {s t : Finset (VT χ m)} (hs : s ∈ Kx χ m) (ht : t ∈ Kx χ m) {a b : VT χ m → ℝ} (a0 : ∀ v, 0 ≤ a v) (b0 : ∀ v, 0 ≤ b v) (a1 : ∀ v, v ∉ s → a v = 0) (b1 : ∀ v, v ∉ t → b v = 0)
    (e : ∑ v, a v • rc χ (m := m) (vv v) = ∑ v, b v • rc χ (m := m) (vv v)) : a = b := by
  classical
  obtain ⟨Φ, hF⟩ := kx_fan hM χ hm2
  let ι : VT χ m → FUSSRED.Cop Bool (FUSS.FussVtx B) := fun v => ⟨false, vv v⟩
  have ιi : Function.Injective ι := fun x y h => vv_inj (congrArg FUSSRED.Cop.vx h)
  have im : ∀ u : Finset (VT χ m), u ∈ Kx χ m → u.image ι ∈ Φ := fun u hu => by
    have h1 := (hF.2.1 false _).2 (mem_Kx.1 hu)
    convert h1 using 1
    ext c; simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
  let ex : (VT χ m → ℝ) → FUSSRED.Cop Bool (FUSS.FussVtx B) → ℝ := fun c x => if h : ∃ v, ι v = x then c h.choose else 0
  have ex1 : ∀ c v, ex c (ι v) = c v := fun c v => by
    have h : ∃ v', ι v' = ι v := ⟨v, rfl⟩
    change (if h : ∃ v', ι v' = ι v then c h.choose else 0) = _
    rw [dif_pos h, ιi h.choose_spec]
  have ex0 : ∀ c, (∀ v, 0 ≤ c v) → ∀ x, 0 ≤ ex c x := fun c hc x => by
    change 0 ≤ (if h : ∃ v', ι v' = x then c h.choose else 0)
    split_ifs with h; exacts [hc _, le_rfl]
  have ex2 : ∀ c (u : Finset (VT χ m)), (∀ v, v ∉ u → c v = 0) → ∀ x, x ∉ u.image ι → ex c x = 0 := fun c u hc x hx => by
    change (if h : ∃ v', ι v' = x then c h.choose else 0) = 0
    split_ifs with h
    · refine hc _ fun h' => hx ?_
      rw [← h.choose_spec]; exact Finset.mem_image_of_mem _ h'
    · rfl
  have ex3 : ∀ c (u : Finset (VT χ m)), (∀ v, v ∉ u → c v = 0) → ∑ v, c v • rc χ (m := m) (vv v) = kap cs (∑ x ∈ u.image ι, ex c x • FUSSRAY.ray χ m x.cp x.vx) := fun c u hc => by
    rw [Finset.sum_image ιi.injOn, map_sum]
    refine (Finset.sum_subset (Finset.subset_univ u) fun v _ hv => by rw [hc v hv, zero_smul]).symm.trans (Finset.sum_congr rfl fun v _ => ?_)
    rw [ex1, map_smul]; rfl
  rw [ex3 a s a1, ex3 b t b1] at e
  have h := fan_uq hF.1 (im s hs) (im t ht) (ex0 a a0) (ex0 b b0) (ex2 a s a1) (ex2 b t b1) ((kap cs).injective e)
  funext v
  rw [← ex1 a v, h, ex1]

end Per

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

theorem Psi_G (hH : EXTENDM.IsHolForm cs χ st m Φ') (g : GG cs (m * χ.order + 2)) (z : B → ℂ) : (Ps Φ').symm (g • z) = g • (Ps Φ').symm z :=
  (Ps Φ').injective (by rw [Homeomorph.apply_symm_apply, Ps_G χ hH, Homeomorph.apply_symm_apply])

/-- the image of the period cone under the period map: the cone over the complex -/
def CC : SubMulAction (GG cs (m * χ.order + 2)) (B → ℂ) :=
  ⟨{z | (Ps Φ').symm z ∈ KK hM χ hm2 hst hH}, fun g z hz => by
    change (Ps Φ').symm (g • z) ∈ KK hM χ hm2 hst hH
    rw [Psi_G χ hH]; exact (KK hM χ hm2 hst hH).smul_mem g hz⟩

theorem CC_iff (z : B → ℂ) : z ∈ CC hM χ hm2 hst hH ↔ z ≠ 0 ∧ ∃ s ∈ Kx χ m, z ∈ F74.coneOf (fun v => rc χ (m := m) (vv v)) s := by
  classical
  refine (mem_KC χ hH _).trans ?_
  rw [Homeomorph.apply_symm_apply, cone1_iff hM χ hm2 hst]
  have h1 : (Ps Φ').symm z ≠ 0 ↔ z ≠ 0 := by
    rw [← Ps_ne χ hH, Homeomorph.apply_symm_apply]
  refine and_congr h1 ?_
  constructor
  · rintro ⟨s, hs, l, hl, e⟩
    have hv : ∀ v ∈ s, v ∈ verts (P1OF.cpfL cs χ m) := fun v hv => FUSSRAY.face_vert (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl (by omega : 1 ≤ m) hs hv
    let s' : Finset (VT χ m) := Finset.univ.filter fun v => vv v ∈ s
    have hs' : s'.image vv = s := by
      ext v; simp only [Finset.mem_image, s', Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨v, h, rfl⟩; exact h, fun h => ⟨⟨v, hv v h⟩, h, rfl⟩⟩
    refine ⟨s', mem_Kx.2 (by rw [hs']; exact hs), fun v => l (vv v), fun v hv => hl _ (by rw [← hs']; exact Finset.mem_image_of_mem _ hv), ?_⟩
    have e' := congrArg (kap cs) e
    rw [LinearEquiv.apply_symm_apply] at e'
    rw [e', ← hs', Finset.sum_image vv_inj.injOn, map_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul]; rfl
  · rintro ⟨s, hs, l, hl, e⟩
    let l' : FUSS.FussVtx B → ℝ := fun x => if h : ∃ v : VT χ m, vv v = x then l h.choose else 0
    have hl' : ∀ v : VT χ m, l' (vv v) = l v := fun v => by
      have h : ∃ v' : VT χ m, vv v' = vv v := ⟨v, rfl⟩
      change (if h : ∃ v' : VT χ m, vv v' = vv v then l h.choose else 0) = _
      rw [dif_pos h, vv_inj h.choose_spec]
    refine ⟨s.image vv, mem_Kx.1 hs, l', fun x hx => ?_, (kap cs).injective ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      rw [hl']; exact hl v hv
    · rw [LinearEquiv.apply_symm_apply, e, Finset.sum_image vv_inj.injOn, map_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [hl', map_smul]; rfl

/-- **THE COMPLEX AND THE PERIOD CONE.** `|CPF^(m)(W)|` and `K_1 - 0` are `(W × μ_D)`-homotopy equivalent; `exp(2πi/D)` acts on the complex as `R^(-1)`. -/
theorem cpf_cone : letI := vtA hM χ hm2; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨fun g _ hs => mvx_kx hM χ hm2 g hs⟩
    GEquiv (GG cs (m * χ.order + 2)) (R (Kx χ m)) (KK hM χ hm2 hst hH) := by
  letI := vtA hM χ hm2
  haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨fun g _ hs => mvx_kx hM χ hm2 g hs⟩
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  obtain ⟨F, -, hF⟩ := cplx_he (G := GG cs (m * χ.order + 2)) (L := Kx χ m) (fun v => rc χ (m := m) (vv v)) (fun g v => mvx_rc hM χ hm2 g v) (kx_empty hM χ hm2)
    (fun s hs t ht a b a0 b0 a1 b1 e => kx_uq hM χ hm2 hs ht a0 b0 a1 b1 e) (CC hM χ hm2 hst hH) (CC_iff hM χ hm2 hst hH)
  have he : ∀ z : KK hM χ hm2 hst hH, Ps Φ' z.1 ∈ CC hM χ hm2 hst hH := fun z => by
    change (Ps Φ').symm (Ps Φ' z.1) ∈ KK hM χ hm2 hst hH; rw [Homeomorph.symm_apply_apply]; exact z.2
  let e : CC hM χ hm2 hst hH ≃ₜ KK hM χ hm2 hst hH :=
    { toFun := fun z => ⟨(Ps Φ').symm z.1, z.2⟩
      invFun := fun z => ⟨Ps Φ' z.1, he z⟩
      left_inv := fun z => Subtype.ext ((Ps Φ').apply_symm_apply _)
      right_inv := fun z => Subtype.ext ((Ps Φ').symm_apply_apply _)
      continuous_toFun := ((Ps Φ').symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((Ps Φ').continuous.comp continuous_subtype_val).subtype_mk he }
  exact hF.gequiv.trans (N3RATL.GEq.of_homeo e fun g z => Subtype.ext (Psi_G χ hH g z.1))

end Per

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT

open MvPolynomial (eval pderiv)

open scoped ComplexConjugate

section Cj

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- conjugation of the coordinates -/
def cjv (z : B → ℂ) : B → ℂ := fun i => conj (z i)

theorem cjv_cjv (z : B → ℂ) : cjv (cjv z) = z := funext fun i => Complex.conj_conj _

theorem cjv_c : Continuous (cjv : (B → ℂ) → B → ℂ) := continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)

theorem cjv_smul (c : ℂ) (z : B → ℂ) : cjv (c • z) = conj c • cjv z := funext fun i => map_mul _ _ _

theorem cjv_kap (v : (B →₀ ℝ) × (B →₀ ℝ)) : cjv (kap cs v) = kap cs (v.1, -v.2) := funext fun i => by
  have h1 : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), kap cs z i = (z.1 i : ℂ) + (z.2 i : ℂ) * Complex.I := fun z => rfl
  change conj (kap cs v i) = _
  rw [h1, h1]
  simp

theorem cjv_W (w : W) (z : B → ℂ) : cjv (LINEZ.gC cs w z) = LINEZ.gC cs w (cjv z) := by
  obtain ⟨v, rfl⟩ := (kap cs).surjective z
  rw [← kap_W, cjv_kap, cjv_kap, ← kap_W]
  congr 1
  unfold FUSSRAY.wL
  rw [LinearMap.prodMap_apply, LinearMap.prodMap_apply, map_neg]

/-- the conjugate form -/
def cjP (Q : MvPolynomial B ℂ) : MvPolynomial B ℂ := MvPolynomial.map (starRingEnd ℂ) Q

theorem cjP_ev (Q : MvPolynomial B ℂ) (z : B → ℂ) : eval z (cjP Q) = conj (eval (cjv z) Q) := by
  have h : (starRingEnd ℂ) (eval (cjv z) Q) = eval ((starRingEnd ℂ) ∘ cjv z) (MvPolynomial.map (starRingEnd ℂ) Q) := (MvPolynomial.map_eval (starRingEnd ℂ) (cjv z) Q)
  rw [h]
  congr 2
  exact (cjv_cjv z).symm

theorem IsGood.cj {D : ℕ} {Q : MvPolynomial B ℂ} (h : IsGood cs D Q) : IsGood cs D (cjP Q) where
  hom := h.hom.map _
  inv w z := by rw [cjP_ev, cjP_ev, cjv_W, h.inv]
  crit x hx := by
    have h1 : cjv x = 0 := h.crit _ fun i => by
      have h2 := hx i
      have h3 : pderiv i (cjP Q) = cjP (pderiv i Q) := MvPolynomial.pderiv_map
      rw [h3, cjP_ev] at h2
      exact (map_eq_zero _).1 h2
    rw [← cjv_cjv x, h1]
    exact funext fun i => map_zero _

/-- `(w, ζ) ↦ (w, ζ^(-1))` -/
def twg (cs : CoxeterSystem M W) (D : ℕ) : GG cs D →* GG cs D where
  toFun g := (g.1, g.2⁻¹)
  map_one' := Prod.ext rfl inv_one
  map_mul' g g' := Prod.ext rfl (mul_inv g.2 g'.2)

theorem twg_cj {D : ℕ} (hD : D ≠ 0) (g : GG cs D) (z : B → ℂ) : cjv (twg cs D g • z) = g • cjv z := by
  rw [gg_smul, gg_smul, cjv_smul, ← cjv_W]
  congr 1
  have h1 : ((g.2 : ℂˣ) : ℂ) ^ D = 1 := (mem_rootsOfUnity' D _).1 g.2.2
  have h2 := Complex.norm_eq_one_of_pow_eq_one h1 hD
  change conj (((g.2⁻¹ : rootsOfUnity D ℂ) : ℂˣ) : ℂ) = _
  rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, Complex.inv_def, Complex.normSq_eq_norm_sq, h2]
  simp

end Cj

section Tw

variable {G : Type} [Group G] {A Y Y' : Type} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace Y'] [MulAction G Y] [MulAction G Y']

/-- a twist of the group on the source and a twisted homeomorphism of the target -/
theorem ge_twist (a1 a2 : MulAction G A) (τ : G → G) (h : ∀ g x, a2.smul g x = a1.smul (τ g) x) (e : Y ≃ₜ Y') (he : ∀ g y, e (τ g • y) = g • e y) (hG : @GEquiv G _ A Y _ _ a1 _) : @GEquiv G _ A Y' _ _ a2 _ := by
  obtain ⟨f, f', h1, h2, ⟨H, h3⟩, ⟨H', h4⟩⟩ := hG
  have e' : ∀ g y, e.symm (g • y) = τ g • e.symm y := fun g y => e.injective (by rw [he, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])
  refine ⟨(⟨e, e.continuous⟩ : C(Y, Y')).comp f, f'.comp ⟨e.symm, e.symm.continuous⟩, fun g x => ?_, fun g y => ?_, ⟨⟨⟨fun p => H p, H.continuous⟩, fun x => ?_, fun x => ?_⟩, fun g t x => ?_⟩, ⟨⟨⟨fun p => e (H' (p.1, e.symm p.2)), ?_⟩, fun y => ?_, fun y => ?_⟩, fun g t y => ?_⟩⟩
  · change e (f (a2.smul g x)) = _
    rw [h]; exact (congrArg e (h1 (τ g) x)).trans (he g _)
  · change f' (e.symm (g • y)) = a2.smul g (f' (e.symm y))
    rw [h, e']; exact h2 (τ g) _
  · change H (0, x) = f' (e.symm (e (f x)))
    rw [e.symm_apply_apply]; exact H.map_zero_left x
  · exact H.map_one_left x
  · change H (t, a2.smul g x) = a2.smul g (H (t, x))
    rw [h, h]; exact h3 (τ g) t x
  · exact e.continuous.comp (H'.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  · change e (H' (0, e.symm y)) = e (f (f' (e.symm y)))
    exact congrArg e (H'.map_zero_left _)
  · change e (H' (1, e.symm y)) = y
    exact (congrArg e (H'.map_one_left _)).trans (e.apply_symm_apply y)
  · change e (H' (t, e.symm (g • y))) = g • e (H' (t, e.symm y))
    rw [e', h4, he]

end Tw

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)

/-- the second action: `(w, ζ)` acts as `(w, ζ^(-1))` in the first one -/
@[reducible] def vtB : MulAction (GG cs (m * χ.order + 2)) (VT χ m) := letI := vtA hM χ hm2; MulAction.compHom _ (twg cs (m * χ.order + 2))

theorem vtA_inv : letI := vtA hM χ hm2; GInv (GG cs (m * χ.order + 2)) (Kx χ m) := letI := vtA hM χ hm2; ⟨fun g _ hs => mvx_kx hM χ hm2 g hs⟩

theorem vtB_inv : letI := vtB hM χ hm2; GInv (GG cs (m * χ.order + 2)) (Kx χ m) := letI := vtB hM χ hm2; ⟨fun g _ hs => mvx_kx hM χ hm2 (twg cs _ g) hs⟩

theorem levC1 {D : ℕ} {Q : MvPolynomial B ℂ} (hQ : IsGood cs D Q) (z : hQ.cj.Lev) : cjv z.1 ∈ hQ.Lev := by
  have h : eval z.1 (cjP Q) = 1 := z.2
  rw [cjP_ev] at h
  change eval (cjv z.1) Q = 1
  rw [← Complex.conj_conj (eval (cjv z.1) Q), h, map_one]

theorem levC2 {D : ℕ} {Q : MvPolynomial B ℂ} (hQ : IsGood cs D Q) (z : hQ.Lev) : cjv z.1 ∈ hQ.cj.Lev := by
  have h : eval z.1 Q = 1 := z.2
  change eval (cjv z.1) (cjP Q) = 1
  rw [cjP_ev, cjv_cjv, h, map_one]

/-- conjugation of the levels -/
def levC {D : ℕ} {Q : MvPolynomial B ℂ} (hQ : IsGood cs D Q) : hQ.cj.Lev ≃ₜ hQ.Lev where
  toFun z := ⟨cjv z.1, levC1 hQ z⟩
  invFun z := ⟨cjv z.1, levC2 hQ z⟩
  left_inv z := Subtype.ext (cjv_cjv _)
  right_inv z := Subtype.ext (cjv_cjv _)
  continuous_toFun := (cjv_c.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (cjv_c.comp continuous_subtype_val).subtype_mk _

theorem sign_two {Q : MvPolynomial B ℂ} (hQ : IsGood cs (m * χ.order + 2) Q)
    (h : letI := vtA hM χ hm2; haveI := vtA_inv hM χ hm2; GEquiv (GG cs (m * χ.order + 2)) (R (Kx χ m)) hQ.cj.Lev) :
    letI := vtB hM χ hm2; haveI := vtB_inv hM χ hm2; GEquiv (GG cs (m * χ.order + 2)) (R (Kx χ m)) hQ.Lev := by
  refine ge_twist _ _ (twg cs (m * χ.order + 2)) (fun g x => Subtype.ext (funext fun v => ?_)) (levC hQ) (fun g y => Subtype.ext (twg_cj (by omega) g y.1)) h
  rfl

end Per

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open MvPolynomial (eval pderiv)

section Near

variable {B : Type} [Fintype B]

/-- a form that has no zero on a closed cone bounds each form of the same degree -/
theorem near_small {P : MvPolynomial B ℂ} {D : ℕ} (hP : P.IsHomogeneous D) {K : Set (B → ℂ)} (hK : IsClosed (insert 0 K)) (hs : ∀ r : ℝ, 0 < r → ∀ z ∈ K, (r : ℂ) • z ∈ K) (h0 : ∀ z ∈ K, z ≠ 0)
    (h : ∀ z ∈ K, eval z P ≠ 0) (Q : MvPolynomial B ℂ) (hQ : Q.IsHomogeneous D) : ∃ ε > 0, ∀ t : ℂ, ‖t‖ < ε → ∀ z ∈ K, ‖t * eval z Q‖ < ‖eval z P‖ := by
  let S : Set (B → ℂ) := insert 0 K ∩ Metric.sphere 0 1
  have hS : IsCompact S := (isCompact_sphere _ _).inter_left hK
  have hSK : ∀ z ∈ S, z ∈ K := fun z hz => by
    rcases hz.1 with h1 | h1
    · have := hz.2; rw [h1] at this; simp at this
    · exact h1
  have hc : ContinuousOn (fun z : B → ℂ => eval z Q / eval z P) S := (MvPolynomial.continuous_eval Q).continuousOn.div (MvPolynomial.continuous_eval P).continuousOn fun z hz => h z (hSK z hz)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc
  refine ⟨(|C| + 1)⁻¹, by positivity, fun t ht z hz => ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (h0 z hz)
  let y : B → ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hyK : y ∈ K := hs _ (inv_pos.2 hz0) z hz
  have hyS : y ∈ S := ⟨Or.inr hyK, by rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne']⟩
  have h1 := hC y hyS
  have h2 : eval y Q / eval y P = eval z Q / eval z P := by
    have e : ((‖z‖⁻¹ : ℝ) : ℂ) ^ D ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (inv_pos.2 hz0).ne')
    change eval (_ • z) Q / eval (_ • z) P = _
    rw [ev_smul hQ, ev_smul hP, mul_div_mul_left _ _ e]
  rw [h2, norm_div] at h1
  have hp : 0 < ‖eval z P‖ := norm_pos_iff.2 (h z hz)
  rw [div_le_iff₀ hp] at h1
  rw [norm_mul]
  have hCp : 0 < |C| + 1 := by positivity
  have h3 : ‖t‖ * (|C| + 1) < 1 := (mul_lt_mul_of_pos_right ht hCp).trans_eq (inv_mul_cancel₀ hCp.ne')
  calc ‖t‖ * ‖eval z Q‖ ≤ ‖t‖ * ((|C| + 1) * ‖eval z P‖) := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) hp.le)) (norm_nonneg t)
    _ = (‖t‖ * (|C| + 1)) * ‖eval z P‖ := (mul_assoc _ _ _).symm
    _ < 1 * ‖eval z P‖ := mul_lt_mul_of_pos_right h3 hp
    _ = ‖eval z P‖ := one_mul _

end Near

section Good

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem ev_lin {A : Type} (P Q : MvPolynomial A ℂ) (t : ℂ) (z : A → ℂ) : eval z (P + MvPolynomial.C t * Q) = eval z P + t * eval z Q := by rw [map_add, map_mul, MvPolynomial.eval_C]

/-- the critical points in the coordinates of the inner product space -/
theorem crit_of (G : Type) [Group G] [Finite G] [DistribMulAction G (B → ℂ)] [SMulCommClass G ℂ (B → ℂ)] (P : MvPolynomial B ℂ) (h : ∀ x : Eu G B, x ≠ 0 → fderiv ℂ (evE G P) x ≠ 0) (x : B → ℂ) (hx : ∀ i, eval x (pderiv i P) = 0) : x = 0 := by
  by_contra h0
  refine h (euL' x) h0 ?_
  let L : Eu G B →L[ℂ] (B → ℂ) := ⟨euL, euL_c⟩
  have h1 : evE G P = (fun z => eval z P) ∘ L := rfl
  rw [h1, fderiv_comp (euL' (G := G) x) ((ev_smooth P).differentiable one_ne_zero _) L.differentiableAt]
  have h2 : fderiv ℂ (fun z : B → ℂ => eval z P) (L (euL' x)) = 0 := ContinuousLinearMap.ext fun y => by
    rw [fd_grad]
    exact Finset.sum_eq_zero fun i _ => by
      have : eval (L (euL' (G := G) x)) (pderiv i P) = 0 := hx i
      rw [this, mul_zero]
  rw [h2, ContinuousLinearMap.zero_comp]

/-- **a good form near a given form**: `P` homogeneous and invariant, `Q` good; for each `ε > 0` there is `t`, `|t| < ε`, with `P + tQ` good -/
theorem near_good {D : ℕ} (hD : D ≠ 0) {P Q : MvPolynomial B ℂ} (h1 : P.IsHomogeneous D) (h2 : ∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P) (hQ : IsGood cs D Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℂ, ‖t‖ < ε ∧ IsGood cs D (P + MvPolynomial.C t * Q) := by
  haveI : NeZero D := ⟨hD⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD
  obtain ⟨p, hp, ep⟩ := polF (G := GG cs (k + 1)) h1
  obtain ⟨q, hq, eq⟩ := polF (G := GG cs (k + 1)) hQ.hom
  have hbad := N3RATL.bad_fin hq hp ((N3RATL.nd_iff eq).1 (fdE (hQ.goodF hD)))
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℂ, t ≠ 0 ∧ ‖t‖ < ε ∧ N3LAST.OnlyZero (N3LAST.grad (q + MvPolynomial.C t⁻¹ * p)) := by
    have h1 : {t : ℂ | t⁻¹ ∈ {z : ℂ | ¬ N3LAST.OnlyZero (N3LAST.grad (q + MvPolynomial.C z * p))}}.Finite := hbad.preimage inv_injective.injOn
    have h2 : (Metric.ball (0 : ℂ) ε \ {0}).Infinite := by
      have h3 : (Metric.ball (0 : ℂ) ε).Infinite := infinite_of_mem_nhds 0 (Metric.ball_mem_nhds 0 hε)
      exact h3.diff (Set.finite_singleton 0)
    obtain ⟨t, h3, h4⟩ := (h2.diff h1).nonempty
    exact ⟨t, h3.2, by simpa using h3.1, not_not.1 h4⟩
  have e1 : ∀ x : Eu (GG cs (k + 1)) B, evE (GG cs (k + 1)) (Q + MvPolynomial.C t⁻¹ * P) x = eval (N3RATL.crd _ x) (q + MvPolynomial.C t⁻¹ * p) := fun x => by
    have a3 : evE (GG cs (k + 1)) (Q + MvPolynomial.C t⁻¹ * P) x = evE (GG cs (k + 1)) Q x + t⁻¹ * evE (GG cs (k + 1)) P x := ev_lin Q P t⁻¹ (euL x)
    rw [a3, ep, eq, ev_lin]
  have h5 := crit_of (GG cs (k + 1)) _ ((N3RATL.nd_iff e1).2 ht2)
  refine ⟨t, ht1, h1.add (by simpa using (MvPolynomial.isHomogeneous_C B t).mul hQ.hom), fun w z => by simp only [map_add, map_mul, h2, hQ.inv, MvPolynomial.eval_C], fun x hx => h5 x fun i => ?_⟩
  have h6 := hx i
  have h7 : P + MvPolynomial.C t * Q = MvPolynomial.C t * (Q + MvPolynomial.C t⁻¹ * P) := by
    rw [mul_add, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ ht0, MvPolynomial.C_1, one_mul, add_comm]
  rw [h7, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C] at h6
  exact (mul_eq_zero.1 h6).resolve_left ht0

end Good

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hM hm2 hst hH in
theorem KC_real {r : ℝ} (hr : 0 < r) {z : B → ℂ} (hz : z ∈ SETCMP.KC cs χ st m Φ') : (r : ℂ) • z ∈ SETCMP.KC cs χ st m Φ' := by
  obtain ⟨Φ, hP, hper, -, -⟩ := EXTENDM.restr hH
  obtain ⟨h0, e, he, rfl⟩ := hz
  refine ⟨smul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h0, mv cs ((Real.log r : ℝ) : ℂ) e, SETCMP.K1_scale hM χ hm2 hst hper hP _ he, ?_⟩
  rw [vc_mv, ← Complex.ofReal_exp, Real.exp_log hr]

end Per

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- `a` is the action of `W × μ_D` on the vertices of `CPF^(m)(W)` in which `W` acts by its action on the points and `exp(2πi/D)` acts as the rotation `R` (`s = true`) or as `R^(-1)` (`s = false`). -/
structure IsRot (χ : Bicolouring cs) (m : ℕ) (s : Bool) (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) : Prop where
  W : ∀ (g : GG cs (m * χ.order + 2)) v, g.2 = 1 → vv (a.smul g v) = R3EVEN.fuAct cs g.1 (vv v)
  R : ∀ (g : GG cs (m * χ.order + 2)) v, g.1 = 1 → ((g.2 : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ)) →
    if s then vv (a.smul g v) = R3EVEN.fuR χ m (vv v) else R3EVEN.fuR χ m (vv (a.smul g v)) = vv v
  inv : ∀ (g : GG cs (m * χ.order + 2)), ∀ t ∈ Kx χ m, t.image (a.smul g) ∈ Kx χ m

/-- the complex `CPF^(m)(W)` with the action `a` is `G`-homotopy equivalent to `Y` -/
def CpfEquiv (χ : Bicolouring cs) (m : ℕ) (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (h : ∀ (g : GG cs (m * χ.order + 2)), ∀ t ∈ Kx χ m, t.image (a.smul g) ∈ Kx χ m)
    (Y : Type) [TopologicalSpace Y] [MulAction (GG cs (m * χ.order + 2)) Y] : Prop :=
  letI := a; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨h⟩; GEquiv (GG cs (m * χ.order + 2)) (HXP3T95HT.R (Kx χ m)) Y

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)

theorem act_one (v : FUSS.FussVtx B) : R3EVEN.fuAct cs 1 v = v := by unfold R3EVEN.fuAct; rw [map_one]; rfl

theorem mvx_W (g : GG cs (m * χ.order + 2)) (v : VT χ m) (h : g.2 = 1) : vv (mvx hM χ hm2 g v) = R3EVEN.fuAct cs g.1 (vv v) :=
  rc_inj hM χ hm2 (vv_mem _) (rot_vert hM χ hm2 (0, g.1) (vv_mem v)) ((mvx_rc hM χ hm2 g v).trans (rc_row hM χ hm2 0 g (by rw [h]; simp) (vv_mem v)).symm)

theorem mvx_R (g : GG cs (m * χ.order + 2)) (v : VT χ m) (h : g.1 = 1) (h2 : ((g.2 : ℂˣ) : ℂ)⁻¹ = Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ))) : vv (mvx hM χ hm2 g v) = R3EVEN.fuR χ m (vv v) := by
  have h3 : FUSSRAY.rotT χ m (1, g.1) (vv v) = R3EVEN.fuR χ m (vv v) := by
    rw [h]; change R3EVEN.fuR χ m (R3EVEN.fuAct cs 1 (vv v)) = _; rw [act_one]
  rw [← h3]
  refine rc_inj hM χ hm2 (vv_mem _) (rot_vert hM χ hm2 (1, g.1) (vv_mem v)) ((mvx_rc hM χ hm2 g v).trans (rc_row hM χ hm2 1 g ?_ (vv_mem v)).symm)
  rw [h2]; congr 1; push_cast; ring

theorem vtA_rot : IsRot χ m false (vtA hM χ hm2) where
  W g v h := mvx_W hM χ hm2 g v h
  R g v h h2 := by
    change (R3EVEN.fuR χ m (vv (mvx hM χ hm2 g v)) = vv v)
    letI := vtA hM χ hm2
    have h4 : (g⁻¹ : GG cs (m * χ.order + 2)).1 = 1 := by change g.1⁻¹ = 1; rw [h, inv_one]
    have h5 : (((g⁻¹ : GG cs (m * χ.order + 2)).2 : ℂˣ) : ℂ)⁻¹ = Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ)) := by
      rw [← h2]; change (((g.2⁻¹ : rootsOfUnity _ ℂ) : ℂˣ) : ℂ)⁻¹ = _
      rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, inv_inv]
    rw [← mvx_R hM χ hm2 g⁻¹ (mvx hM χ hm2 g v) h4 h5]
    exact congrArg vv (inv_smul_smul g v)
  inv g t ht := mvx_kx hM χ hm2 g ht

theorem vtB_rot : IsRot χ m true (vtB hM χ hm2) where
  W g v h := mvx_W hM χ hm2 (twg cs _ g) v (by change g.2⁻¹ = 1; rw [h, inv_one])
  R g v h h2 := by
    change vv (mvx hM χ hm2 (twg cs _ g) v) = R3EVEN.fuR χ m (vv v)
    refine mvx_R hM χ hm2 (twg cs _ g) v h ?_
    rw [← h2]; change (((g.2⁻¹ : rootsOfUnity _ ℂ) : ℂˣ) : ℂ)⁻¹ = _
    rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, inv_inv]
  inv g t ht := mvx_kx hM χ hm2 (twg cs _ g) ht

end Per

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

theorem act_pow {G Y : Type} [Group G] (a a' : MulAction G Y) (x : G) (h : ∀ v, a.smul x v = a'.smul x v) : ∀ (k : ℕ) v, a.smul (x ^ k) v = a'.smul (x ^ k) v := fun k => by
  induction k with
  | zero => intro v; rw [pow_zero]; exact (a.one_smul v).trans (a'.one_smul v).symm
  | succ k ih =>
    intro v; rw [pow_succ]
    exact (a.mul_smul _ _ v).trans ((congrArg (a.smul _) (h v)).trans ((ih _).trans (a'.mul_smul _ _ v).symm))

/-- the clauses of `IsRot` fix the action -/
theorem IsRot.unique (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {s : Bool} {a a' : MulAction (GG cs (m * χ.order + 2)) (VT χ m)} (h : IsRot χ m s a) (h' : IsRot χ m s a') (g : GG cs (m * χ.order + 2)) (v : VT χ m) :
    a.smul g v = a'.smul g v := by
  have hD : m * χ.order + 2 ≠ 0 := by omega
  haveI : NeZero (m * χ.order + 2) := ⟨hD⟩
  have hp := Complex.isPrimitiveRoot_exp (m * χ.order + 2) hD
  let z0 : rootsOfUnity (m * χ.order + 2) ℂ := hp.toRootsOfUnity
  have hz0 : ((z0 : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ)) := rfl
  let g0 : GG cs (m * χ.order + 2) := ((1 : W), z0⁻¹)
  have hR0 : ∀ v : VT χ m, vv (mvx hM χ hm2 g0 v) = R3EVEN.fuR χ m (vv v) := fun v => mvx_R hM χ hm2 g0 v rfl (by
    change (((z0⁻¹ : rootsOfUnity _ ℂ) : ℂˣ) : ℂ)⁻¹ = _
    rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, inv_inv, hz0])
  have hR : ∀ v v' : VT χ m, R3EVEN.fuR χ m (vv v) = R3EVEN.fuR χ m (vv v') → v = v' := fun v v' e => by
    letI := vtA hM χ hm2
    have h1 : mvx hM χ hm2 g0 v = mvx hM χ hm2 g0 v' := vv_inj (by rw [hR0, hR0, e])
    exact MulAction.injective (α := GG cs (m * χ.order + 2)) (β := VT χ m) g0 h1
  let z1 : GG cs (m * χ.order + 2) := ((1 : W), z0)
  have k1 : ∀ v, a.smul z1 v = a'.smul z1 v := fun v => by
    have h1 := h.R z1 v rfl hz0
    have h2 := h'.R z1 v rfl hz0
    cases s with
    | true => exact vv_inj ((if_pos rfl ▸ h1).trans (if_pos rfl ▸ h2).symm)
    | false => exact hR _ _ (h1.trans h2.symm)
  have k2 := act_pow a a' z1 k1
  obtain ⟨k, -, hk⟩ := hp.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).1 g.2.2)
  have hz : ∀ k : ℕ, z1 ^ k = ((1 : W), z0 ^ k) := fun k => by
    induction k with
    | zero => exact (pow_zero z1).trans (Prod.ext rfl (pow_zero z0).symm)
    | succ k ih => rw [pow_succ, pow_succ, ih]; exact Prod.ext (one_mul _) rfl
  let g1 : GG cs (m * χ.order + 2) := (g.1, 1)
  have hg : g = g1 * z1 ^ k := by
    rw [hz]
    refine Prod.ext (mul_one _).symm ?_
    refine Eq.trans ?_ (one_mul (z0 ^ k)).symm
    refine Subtype.ext (Units.ext ?_)
    rw [← hk]; rfl
  rw [hg]
  refine (a.mul_smul _ _ v).trans (Eq.trans ?_ (a'.mul_smul _ _ v).symm)
  refine (congrArg (a.smul _) (k2 k v)).trans ?_
  exact vv_inj ((h.W _ _ rfl).trans (h'.W _ _ rfl).symm)

end Per

end MILROT

end
