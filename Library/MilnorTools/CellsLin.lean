/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.KKFrontier
public import Library.MilnorTools.PlanCloses

@[expose] public section

/-!
# The cells of an equivariant flat map at an even level

HAND PROOF. `Q` is an equivariant homogeneous map of `V_ℂ` whose components are a basis of the solutions of the flat system at the even level `m`. A cell `Z` is a component of the set of the regular points with real values. `CELLS` says: `Q` maps `Z` bijectively to an open convex cone `K`; `Q` has an
analytic section `G` over the tube `K + iV`, continuous on the closed tube; and `G` leaves the regular set at each frontier point of `K`. (1) `fib_fin`: let `f_j` be homogeneous polynomials of degree `d ≥ 1` with the only common zero 0. By the Nullstellensatz a power `x_i^(N_i)` is in the ideal of the `f_j`. So
a homogeneous polynomial `p` of degree larger than a bound `D` is `∑ g_j f_j`, with `g_j` homogeneous of smaller degree. On the fibre `f = w` we have `p = ∑ w_j g_j`, so by induction on the degree the restrictions of all polynomials to the fibre are in the finite span of the monomials of degree at
most `D`. So each coordinate satisfies a polynomial equation on the fibre, and the fibre is finite. (2) `lim_ex`: let `F` be proper, `G` a continuous section of `F` over a convex set `T`, and `w` a point of the closure of `T` with a finite fibre. `G` has a cluster point `z` in the fibre. For small `ε` choose a
radius `r < ε` such that no point of the fibre is at the distance `r` from `z`. Then the values of `G` near `w` do not meet the sphere of radius `r` round `z`. They are a connected set, and some of them are inside, so all are inside. So `G` has the limit `z`. (3) `cells_Fm`: for the polynomial map of an edge
basis the section over the tube exists by continuation (`KK_open`, `KK_convex`, `KK_cone`, `sectO`, `KK_comp`). The map is proper with finite fibres (`Fm_proper`, `Fm_fin`), so by (2) the section extends continuously to the closed tube. If it had a regular value at a frontier point `v`, then the lift along a
segment from the base point to `v` could be continued, and `v` would be in `K` (`ext_end`). (4) `cells_lin`: a complex linear change `A` of the values that comes from a real linear map keeps the regular points with real values, and carries `K`, the tube, its closure and the section to the new ones. (5) `isq_lin`:
near a regular point the components of `Q` are combinations of those of the polynomial map, and by analytic continuation this holds everywhere. The coefficients are real, because they are the values at the fundamental weights. The matrix is invertible, because the derivative of `Q` is. (6) `cells`: (3), (4) and (5).

FIDELITY. This is a support file. It states no printed result of the paper.
-/


namespace CEL

open MvPolynomial

variable {B : Type} [Fintype B] [DecidableEq B]

theorem hc_mul {f : MvPolynomial B ℂ} {d n : ℕ} (hf : f.IsHomogeneous d) (hd : d ≤ n) (g : MvPolynomial B ℂ) : homogeneousComponent n (g * f) = homogeneousComponent (n - d) g * f := by
  conv_lhs => rw [← sum_homogeneousComponent g, Finset.sum_mul, map_sum]
  have h1 : ∀ i, homogeneousComponent n (homogeneousComponent i g * f) = if i = n - d then homogeneousComponent (n - d) g * f else 0 := fun i => by
    have h2 : homogeneousComponent i g * f ∈ homogeneousSubmodule B ℂ (i + d) := (homogeneousComponent_isHomogeneous i g).mul hf
    rw [homogeneousComponent_of_mem h2]
    by_cases h : i = n - d
    · rw [if_pos (by omega), if_pos h, h]
    · rw [if_neg (by omega), if_neg h]
  simp only [h1]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by have := h; simp at this; omega), zero_mul]

/-- **finite fibres** -/
theorem fib_fin {f : B → MvPolynomial B ℂ} {d : ℕ} (hd : 1 ≤ d) (hf : ∀ j, (f j).IsHomogeneous d) (h0 : ∀ z : B → ℂ, (∀ j, eval z (f j) = 0) → z = 0) (w : B → ℂ) :
    {z : B → ℂ | ∀ j, eval z (f j) = w j}.Finite := by
  classical
  set I : Ideal (MvPolynomial B ℂ) := Ideal.span (Set.range f) with hI
  have hX : ∀ i, ∃ N : ℕ, (X i : MvPolynomial B ℂ) ^ N ∈ I := fun i => by
    have h1 : (X i : MvPolynomial B ℂ) ∈ I.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
      intro z hz
      have h2 : z = 0 := h0 z fun j => by
        have := (mem_zeroLocus_iff.1 hz) (f j) (Ideal.subset_span ⟨j, rfl⟩)
        simpa using this
      rw [h2]; simp
    exact h1
  choose N hN using hX
  set D := ∑ i, N i + d + 1 with hD
  set F := {z : B → ℂ | ∀ j, eval z (f j) = w j} with hF
  let ev : MvPolynomial B ℂ →ₗ[ℂ] (F → ℂ) := { toFun := fun p z => eval z.1 p, map_add' := fun p q => by funext z; simp, map_smul' := fun c p => by funext z; simp [smul_eval] }
  let V : Submodule ℂ (F → ℂ) := Submodule.span ℂ ((fun s : B →₀ ℕ => ev (monomial s 1)) '' {s | s.degree ≤ D})
  have hVf : ({s : B →₀ ℕ | s.degree ≤ D}).Finite := Finsupp.finite_of_degree_le D
  have hmon : ∀ (s : B →₀ ℕ) (c : ℂ), s.degree ≤ D → ev (monomial s c) ∈ V := fun s c hs => by
    have : (monomial s c : MvPolynomial B ℂ) = c • monomial s 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul]; exact V.smul_mem _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  have key : ∀ (n : ℕ) (p : MvPolynomial B ℂ), p.IsHomogeneous n → ev p ∈ V := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp
      have hdeg : ∀ s ∈ p.support, s.degree = n := fun s hs => by
        have := hp (mem_support_iff.1 hs)
        rwa [Finsupp.degree_eq_weight_one]
      by_cases hn : n ≤ D
      · rw [p.as_sum, map_sum]
        exact V.sum_mem fun s hs => hmon s _ (by rw [hdeg s hs]; exact hn)
      · have hpI : p ∈ I := by
          rw [p.as_sum]
          refine I.sum_mem fun s hs => ?_
          obtain ⟨i, hi⟩ : ∃ i, N i ≤ s i := by
            by_contra h
            push Not at h
            have h1 : s.degree ≤ ∑ i, N i := by
              rw [Finsupp.degree_eq_sum]; exact Finset.sum_le_sum fun i _ => (h i).le
            rw [hdeg s hs] at h1; omega
          have h2 : (monomial s (p.coeff s) : MvPolynomial B ℂ) = monomial (s - Finsupp.single i (N i)) (p.coeff s) * X i ^ N i := by
            rw [X_pow_eq_monomial, monomial_mul, mul_one, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi)]
          rw [h2]; exact I.mul_mem_left _ (hN i)
        obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hpI
        have h3 : p = ∑ j, homogeneousComponent (n - d) (g j) * f j := by
          have h4 := homogeneousComponent_of_mem (m := n) (show p ∈ homogeneousSubmodule B ℂ n from hp)
          rw [if_pos rfl] at h4
          rw [← h4, ← hg, map_sum]
          exact Finset.sum_congr rfl fun j _ => hc_mul (hf j) (by omega) _
        have h5 : ev p = ∑ j, w j • ev (homogeneousComponent (n - d) (g j)) := by
          funext z
          conv_lhs => rw [h3]
          rw [map_sum, Finset.sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          show eval z.1 _ = w j * eval z.1 _
          rw [map_mul, z.2 j, mul_comm]
        rw [h5]
        exact V.sum_mem fun j _ => V.smul_mem _ (ih (n - d) (by omega) _ (homogeneousComponent_isHomogeneous _ _))
  have hVd : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (hVf.image _)
  have hco : ∀ i, ∃ q : Polynomial ℂ, q ≠ 0 ∧ ∀ z ∈ F, q.eval (z i) = 0 := fun i => by
    let L : Polynomial ℂ →ₗ[ℂ] (F → ℂ) := (Polynomial.aeval (fun z : F => z.1 i)).toLinearMap
    have hLe : ∀ q z, L q z = q.eval (z.1 i) := fun q z => by
      show (Polynomial.aeval (fun z : F => z.1 i) q) z = _
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by simp [Algebra.algebraMap_eq_smul_one]
    have hLV : ∀ q, L q ∈ V := fun q => by
      have : L q = ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k • ev (X i ^ k) := by
        funext z
        rw [hLe, Polynomial.eval_eq_sum_range, Finset.sum_apply]
        exact Finset.sum_congr rfl fun k _ => by simp [ev]
      rw [this]
      exact V.sum_mem fun k _ => V.smul_mem _ (key k _ (by simpa using (isHomogeneous_X ℂ i).pow k))
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective (L.codRestrict V hLV) := by
      refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
      by_contra h
      obtain ⟨z, hz, h1⟩ := hcon q h
      apply h1
      rw [← hLe q ⟨z, hz⟩]
      exact congrFun (congrArg Subtype.val hq) ⟨z, hz⟩
    have := Module.Finite.of_injective _ hinj
    exact Polynomial.not_finite this
  choose q hq0 hq using hco
  refine (Set.Finite.pi (t := fun i => {x : ℂ | (q i).IsRoot x}) fun i => Polynomial.finite_setOf_isRoot (hq0 i)).subset fun z hz i _ => hq i z hz

end CEL

namespace CEL

open Topology Filter Set

section Lim

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [ProperSpace X]

/-- **a section of a proper map over a convex set has a limit at each point of the closure over which the fibre is finite** -/
theorem lim_ex {F : E → X} (hF : IsProperMap F) {T : Set X} (hT : Convex ℝ T) {G : X → E} (hG : ContinuousOn G T) (hFG : ∀ x ∈ T, F (G x) = x) {w : X} (hw : w ∈ closure T) (hfin : {z | F z = w}.Finite) :
    ∃ z, F z = w ∧ Tendsto G (𝓝[T] w) (𝓝 z) := by
  haveI hne : NeBot (𝓝[T] w) := mem_closure_iff_nhdsWithin_neBot.1 hw
  have h1 : IsCompact (F ⁻¹' Metric.closedBall w 1) := hF.isCompact_preimage (isCompact_closedBall _ _)
  have hev : ∀ᶠ x : X in 𝓝[T] w, G x ∈ F ⁻¹' Metric.closedBall w 1 := by
    have k0 : T ∩ Metric.closedBall w 1 ∈ 𝓝[T] w := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds w one_pos))
    filter_upwards [k0] with x k
    obtain ⟨k1, k2⟩ := k
    show F (G x) ∈ Metric.closedBall w 1
    rw [hFG x k1]; exact k2
  set U : Ultrafilter X := Ultrafilter.of (𝓝[T] w) with hU
  have hUF : (U : Filter X) ≤ 𝓝[T] w := Ultrafilter.of_le _
  obtain ⟨z, -, hz⟩ := h1.ultrafilter_le_nhds (U.map G) (le_principal_iff.2 (hUF hev))
  have h5 : Tendsto G U (𝓝 z) := hz
  have h6 : Tendsto (fun x => F (G x)) U (𝓝 (F z)) := (hF.continuous.tendsto z).comp h5
  have h7 : Tendsto (fun x => F (G x)) U (𝓝 w) := (tendsto_id.mono_left (hUF.trans nhdsWithin_le_nhds)).congr' (hUF (by filter_upwards [(self_mem_nhdsWithin : T ∈ 𝓝[T] w)] with x hx using (hFG x hx).symm))
  have hzw : F z = w := tendsto_nhds_unique h6 h7
  refine ⟨z, hzw, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨r, hr, hrε, hr'⟩ : ∃ r > 0, r < ε ∧ ∀ y, dist y z = r → F y ≠ w := by
    have h2 : ((fun y => dist y z) '' {z | F z = w}).Finite := hfin.image _
    obtain ⟨r, k1, k2⟩ := ((Set.Ioo_infinite hε).diff h2).nonempty
    exact ⟨r, k1.1, k1.2, fun y hy hy' => k2 ⟨y, hy', hy⟩⟩
  have hcs : IsCompact (F '' Metric.sphere z r) := (isCompact_sphere z r).image hF.continuous
  have hwn : w ∉ F '' Metric.sphere z r := by rintro ⟨y, hy, h⟩; exact hr' y hy h
  obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 hcs.isClosed.isOpen_compl w hwn
  have hS : IsPreconnected (G '' (T ∩ Metric.ball w η)) := (hT.inter (convex_ball w η)).isPreconnected.image _ (hG.mono inter_subset_left)
  have hav : ∀ x ∈ T ∩ Metric.ball w η, dist (G x) z ≠ r := fun x hx h => hb hx.2 ⟨G x, h, hFG x hx.1⟩
  have hB : ∀ᶠ x in 𝓝[T] w, x ∈ T ∩ Metric.ball w η := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hη))
  have hB' : ∀ᶠ x in (U : Filter X), x ∈ T ∩ Metric.ball w η := hB.filter_mono hUF
  obtain ⟨x₀, k1, k2⟩ := (hB'.and (h5.eventually (Metric.ball_mem_nhds z hr))).exists
  filter_upwards [hB] with x hx
  refine lt_trans ?_ hrε
  by_contra hcon
  have hd : ContinuousOn (fun y => dist y z) (G '' (T ∩ Metric.ball w η)) := (continuous_id.dist continuous_const).continuousOn
  obtain ⟨y, ⟨x', hx', rfl⟩, h8⟩ := hS.intermediate_value ⟨x₀, k1, rfl⟩ ⟨x, hx, rfl⟩ hd ⟨le_of_lt k2, not_lt.1 hcon⟩
  exact hav x' hx' h8

end Lim

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism)

open OBEDGE (tube re2c)

open HREALM POLYM TUBEM TUBEK CELLM

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

variable {p : B → (B → ℂ) → ℂ} {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ} {ω : B → B →₀ ℝ}

/-- the fibres of the polynomial map are finite -/
theorem Fm_fin (P : PD cs χ m p Q a) (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) (w : B → ℂ) : {z | Fm Q z = w}.Finite := by
  obtain ⟨δ, hδ, h1⟩ := lower cs P hm hM hω hp
  refine (fib_fin (Nat.succ_le_succ (Nat.zero_le _)) P.hom (fun z hz => ?_) w).subset fun z hz j => congrFun hz j
  have h2 := h1 z
  have h3 : Fm Q z = 0 := funext hz
  rw [show (‖Fm Q z‖ : ℝ) = 0 by rw [h3, norm_zero]] at h2
  by_contra h
  have := mul_pos hδ (pow_pos (norm_pos_iff.2 h) (m / 2 * χ.order + 1))
  linarith

/-- **CELLS for the polynomial map** -/
theorem cells_Fm (P : PD cs χ m p Q a) (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) : EVEN.CELLS cs (Fm Q) := by
  rintro Z ⟨z₀, hz₀, rfl⟩
  have hz : z₀ ∈ Rg cs := hz₀.1
  set y₀ : B → ℝ := fun j => (Fm Q z₀ j).re with hy
  have hz0 : Fm Q z₀ = re2c y₀ := RL_re cs (Q := Q) ⟨hz, hz₀.2⟩
  have hKo : IsOpen (KK cs Q y₀ z₀) := KK_open cs
  have hbase : y₀ ∈ KK cs Q y₀ z₀ := KK_base cs P hm hz hz0
  have hKc := KK_convex cs P hm hM hω hp hz hz0
  have hcone : ∀ r : ℝ, 0 < r → ∀ v ∈ KK cs Q y₀ z₀, r • v ∈ KK cs Q y₀ z₀ := fun r hr v hv => KK_cone cs P hm hM hω hp hz hz0 hr hv
  obtain ⟨ψ, hψ, hψ0⟩ := KK_sec cs P hm (y₀ := y₀) (z₀ := z₀)
  obtain ⟨G, hG1, hG2⟩ := sectO cs P hm hM hω hp hKo (ψ := ψ) (fun v hv => (hψ v hv).2) fun v hv => (hψ v hv).1
  have hC : G '' (re2c '' KK cs Q y₀ z₀) = connectedComponentIn (EVEN.Xr cs (Fm Q)) z₀ := KK_comp cs P hm hM hω hp hz hz0 hG1 (by rw [hG2 _ hbase, hψ0 hbase])
  set K := KK cs Q y₀ z₀ with hK
  have hKK : EVEN.Kc (Fm Q) (connectedComponentIn (EVEN.Xr cs (Fm Q)) z₀) = K := by
    rw [← hC]
    ext v
    constructor
    · rintro ⟨_, ⟨_, ⟨v', hv', rfl⟩, rfl⟩, h⟩
      rw [(hG1 _ (re_tk hv')).2.2] at h
      have : v' = v := r2c_inj h
      rwa [← this]
    · intro hv
      exact ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, (hG1 _ (re_tk hv)).2.2⟩
  rw [hKK]
  have hTo : IsOpen (TK K) := tk_open hKo
  have hGc : ContinuousOn G (TK K) := fun w hw => (hG1 w hw).1.continuousAt.continuousWithinAt
  have hlim : ∀ w ∈ closure (TK K), ∃ z, Fm Q z = w ∧ Tendsto G (𝓝[TK K] w) (𝓝 z) := fun w hw =>
    lim_ex (Fm_proper cs P hm hM hω hp) (tk_convex hKc) hGc (fun x hx => (hG1 x hx).2.2) hw (Fm_fin cs P hm hM hω hp w)
  have hE : ∀ w ∈ TK K, extendFrom (TK K) G w = G w := fun w hw => extendFrom_eq (subset_closure hw) (hGc w hw)
  refine ⟨hKo, hKc, ⟨y₀, hbase⟩, hcone, ?_, extendFrom (TK K) G, ?_, fun w hw => ?_, ?_, fun v hv hreg => ?_⟩
  · rw [← hC]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ _ ⟨_, ⟨v', hv', rfl⟩, rfl⟩ h
    rw [(hG1 _ (re_tk hv)).2.2, (hG1 _ (re_tk hv')).2.2] at h
    rw [h]
  · exact continuousOn_extendFrom subset_rfl fun w hw => (hlim w hw).imp fun z h => h.2
  · refine ⟨(hG1 w hw).1.congr ?_, ?_⟩
    · filter_upwards [hTo.mem_nhds hw] with x hx using (hE x hx).symm
    · rw [hE w hw]; exact (hG1 w hw).2
  · rw [← hC]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [(hG1 _ (re_tk hv)).2.2]; exact hE _ (re_tk hv)
  ·
    rw [hKo.frontier_eq] at hv
    have hwc : re2c v ∈ closure (TK K) := map_mem_closure r2c_cont hv.1 fun x hx => re_tk hx
    obtain ⟨z, hFz, hlz⟩ := hlim _ hwc
    have hzz : extendFrom (TK K) G (EVEN.rc v) = z := extendFrom_eq hwc hlz
    rw [hzz] at hreg
    have h4 : Tendsto re2c (𝓝[K] v) (𝓝[TK K] (re2c v)) :=
      tendsto_nhdsWithin_iff.2 ⟨(r2c_cont.tendsto v).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with x hx using re_tk hx⟩
    have h5 : Tendsto (fun v => G (re2c v)) (𝓝[K] v) (𝓝 z) := hlz.comp h4
    have hψ' : Sec cs Q K fun v => G (re2c v) := fun v hv => ⟨ContinuousAt.comp (g := G) (f := re2c) (hG1 _ (re_tk hv)).1.continuousAt r2c_cont.continuousAt, (hG1 _ (re_tk hv)).2⟩
    have hseg : ∀ t : ℝ, 0 ≤ t → t < 1 → y₀ + t • (v - y₀) ∈ K := fun t h0 h1 => by
      have h2 := hKc.combo_interior_closure_mem_interior (by rw [hKo.interior_eq]; exact hbase) hv.1 (sub_pos.2 h1) h0 (by ring)
      rw [hKo.interior_eq] at h2
      convert h2 using 1
      funext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    set H := (fun r : ℝ => y₀ + r • (v - y₀)) '' Set.Ico 0 1 with hH
    have hHK : H ⊆ K := by rintro _ ⟨r, hr, rfl⟩; exact hseg r hr.1 hr.2
    have hcl : v ∈ closure H := by
      refine image_closure_subset_closure_image (ln_cont y₀ v) ⟨1, ?_, by simp⟩
      rw [closure_Ico (zero_ne_one' ℝ)]; exact ⟨zero_le_one, le_rfl⟩
    have : NeBot (𝓝[H] v) := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact hv.2 (ext_end cs P hm hψ' (by rw [hG2 _ hbase, hψ0 hbase]) hbase hseg hreg hFz (h5.mono_left (nhdsWithin_mono v hHK)).mapClusterPt)

end CEL

namespace CEL

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism)

open OBEDGE (tube)

open HREALM POLYM TUBEM

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem rc_inj {u v : B → ℝ} (h : EVEN.rc u = EVEN.rc v) : u = v := funext fun j => Complex.ofReal_injective (congrFun h j)

/-- **CELLS does not change under a real linear change of the values** -/
theorem cells_lin {F Q : (B → ℂ) → B → ℂ} (A : (B → ℂ) ≃L[ℂ] (B → ℂ)) (L : (B → ℝ) ≃L[ℝ] (B → ℝ)) (hAL : ∀ v, A (EVEN.rc v) = EVEN.rc (L v)) (hQ : ∀ z, Q z = A (F z)) (h : EVEN.CELLS cs F) : EVEN.CELLS cs Q := by
  have hdec : ∀ w : B → ℂ, w = EVEN.rc (fun j => (w j).re) + Complex.I • EVEN.rc fun j => (w j).im := fun w => funext fun j => by
    show w j = ((w j).re : ℂ) + Complex.I * ((w j).im : ℂ)
    rw [mul_comm]; exact (Complex.re_add_im (w j)).symm
  have hA : ∀ w : B → ℂ, A w = EVEN.rc (L fun j => (w j).re) + Complex.I • EVEN.rc (L fun j => (w j).im) := fun w => by
    conv_lhs => rw [hdec w]
    rw [map_add, map_smul, hAL, hAL]
  have hre : ∀ w : B → ℂ, (fun j => (A w j).re) = L fun j => (w j).re := fun w => funext fun j => by rw [hA]; simp [EVEN.rc]
  have him : ∀ w : B → ℂ, (fun j => (A w j).im) = L fun j => (w j).im := fun w => funext fun j => by rw [hA]; simp [EVEN.rc]
  have hX : EVEN.Xr cs Q = EVEN.Xr cs F := by
    ext z
    refine and_congr_right fun _ => ?_
    have h1 := him (F z)
    constructor
    · intro h2
      have h3 : L (fun j => (F z j).im) = L 0 := by rw [← h1, map_zero]; funext j; rw [← hQ]; exact h2 j
      exact fun i => congrFun (L.injective h3) i
    · intro h2
      have h3 : (fun j => (F z j).im) = 0 := funext h2
      rw [h3, map_zero] at h1
      intro i; rw [hQ]; exact congrFun h1 i
  rintro Z ⟨z₀, hz₀, rfl⟩
  rw [hX] at hz₀ ⊢
  set Z := connectedComponentIn (EVEN.Xr cs F) z₀ with hZ
  obtain ⟨h1, h2, h3, h4, h5, G, h6, h7, h8, h9⟩ := h Z ⟨z₀, hz₀, rfl⟩
  have hK : EVEN.Kc Q Z = L.symm ⁻¹' EVEN.Kc F Z := by
    ext v
    constructor
    · rintro ⟨z, hz, h⟩
      refine ⟨z, hz, A.injective ?_⟩
      rw [← hQ, h, hAL, L.apply_symm_apply]
    · rintro ⟨z, hz, h⟩
      exact ⟨z, hz, by rw [hQ, h, hAL, L.apply_symm_apply]⟩
  have hT : EVEN.TK (EVEN.Kc Q Z) = A.symm ⁻¹' EVEN.TK (EVEN.Kc F Z) := by
    ext w
    show (fun j => (w j).re) ∈ EVEN.Kc Q Z ↔ (fun j => (A.symm w j).re) ∈ EVEN.Kc F Z
    have h := hre (A.symm w)
    rw [A.apply_symm_apply] at h
    rw [hK, mem_preimage, h, L.symm_apply_apply]
  have hTc : closure (EVEN.TK (EVEN.Kc Q Z)) = A.symm ⁻¹' closure (EVEN.TK (EVEN.Kc F Z)) := by
    rw [hT]; exact (A.symm.toHomeomorph.preimage_closure _).symm
  have hFr : frontier (EVEN.Kc Q Z) = L.symm ⁻¹' frontier (EVEN.Kc F Z) := by
    rw [hK]; exact (L.symm.toHomeomorph.preimage_frontier _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, fun w => G (A.symm w), ?_, fun w hw => ?_, fun z hz => ?_, fun v hv => ?_⟩
  · rw [hK]; exact h1.preimage L.symm.continuous
  · rw [hK]; exact h2.linear_preimage (L.symm : (B → ℝ) →ₗ[ℝ] (B → ℝ))
  · obtain ⟨v, hv⟩ := h3
    exact ⟨L v, by rw [hK, mem_preimage, L.symm_apply_apply]; exact hv⟩
  · intro r hr v hv
    rw [hK, mem_preimage] at hv ⊢
    rw [map_smul]; exact h4 r hr _ hv
  · intro z hz z' hz' h
    rw [hQ, hQ] at h; exact h5 hz hz' (A.injective h)
  · rw [hTc]; exact h6.comp A.symm.continuous.continuousOn fun w hw => hw
  · rw [hT] at hw
    obtain ⟨k1, k2, k3⟩ := h7 _ hw
    refine ⟨?_, k2, by rw [hQ, k3, A.apply_symm_apply]⟩
    exact AnalyticAt.comp (g := G) (f := fun w => A.symm w) k1 ((A.symm : (B → ℂ) →L[ℂ] (B → ℂ)).analyticAt w)
  · show G (A.symm (Q z)) = z
    rw [hQ, A.symm_apply_apply]; exact h8 z hz
  · rw [hFr] at hv
    show G (A.symm (EVEN.rc v)) ∉ _
    have : A.symm (EVEN.rc v) = EVEN.rc (L.symm v) := by rw [A.symm_apply_eq, hAL, L.apply_symm_apply]
    rw [this]; exact h9 _ hv

theorem ent_ext {f g : (B → ℂ) → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z) {z₀ : B → ℂ} (h : ∀ᶠ z in 𝓝 z₀, f z = g z) (z : B → ℂ) : f z = g z :=
  congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf z) (fun z _ => hg z) h) z

/-- **two flat maps differ by a real linear map**: each `Q` with `IsQ` is the polynomial map of the edge basis, followed by an invertible real linear map -/
theorem isq_lin {p : B → (B → ℂ) → ℂ} {P : B → MvPolynomial B ℂ} {a : B → B → ℝ} {ω : B → B →₀ ℝ} (D : PD cs χ m p P a) (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p)
    {Q : (B → ℂ) → B → ℂ} (hQ : EVEN.IsQ cs χ m Q) {z₀ : B → ℂ} (hz₀ : z₀ ∈ EVEN.Rg cs) :
    ∃ (A : (B → ℂ) ≃L[ℂ] (B → ℂ)) (L : (B → ℝ) ≃L[ℝ] (B → ℝ)), (∀ v, A (EVEN.rc v) = EVEN.rc (L v)) ∧ ∀ z, Q z = A (Fm P z) := by
  have h1 : (CLSOL.Jm (fun i z => MvPolynomial.eval z (P i)) z₀).det ≠ 0 := by
    obtain ⟨c, hc, h1⟩ := D.jac
    rw [h1]; exact mul_ne_zero hc (pow_ne_zero m (CLSOL.prodF_ne cs hz₀))
  have hsol : ∀ i, IsSolm cs χ m (fun z => Q z i) z₀ := fun i =>
    (hQ.sol z₀ hz₀ _).2 ⟨Pi.single i 1, Eventually.of_forall fun z => by simp [Pi.single_apply]⟩
  choose b hb using fun i => (POLYM.span_uniq cs hz₀ (fun j => D.sol j z₀ hz₀) h1 (hsol i)).exists
  have hQi : ∀ z i, Q z i = ∑ j, b i j * Fm P z j := fun z i =>
    ent_ext (f := fun z => Q z i) (g := fun z => ∑ j, b i j * Fm P z j) (fun z => analyticAt_pi_iff.1 (hQ.ana z) i)
      (fun z => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.1 (Fm_an P z) j)) (hb i) z
  have hedge : ∀ i k, Fm P (cv (ω i)) k = if i = k then 1 else 0 := fun i k => by
    have h1 : cv (ω i) ∈ closure (tube M) := by
      rw [CLBOUND.closure_tube cs χ hM]
      intro j
      have h2 : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω i j
      rw [CLSOL.pr_cv, Complex.ofReal_re, h2]; split_ifs <;> norm_num
    show MvPolynomial.eval _ (P k) = _
    rw [D.cl k _ h1, hp.2]
  have hbr : ∀ i j, b i j = ((b i j).re : ℂ) := fun i j => by
    have h2 : Q (cv (ω j)) i = b i j := by
      rw [hQi, Finset.sum_eq_single j (fun k _ hk => by rw [hedge, if_neg hk.symm, mul_zero]) (fun h => absurd (Finset.mem_univ j) h), hedge, if_pos rfl, mul_one]
    have h3 := congrFun (hQ.real (cv (ω j))) i
    have h4 : (fun i => (starRingEnd ℂ) (cv (ω j) i)) = cv (ω j) := funext fun i => Complex.conj_ofReal _
    rw [h4, h2] at h3
    exact (Complex.conj_eq_iff_re.1 h3.symm).symm
  let A₀ : (B → ℂ) →ₗ[ℂ] (B → ℂ) := Matrix.toLin' (Matrix.of b)
  have hA₀ : ∀ y i, A₀ y i = ∑ j, b i j * y j := fun y i => by simp [A₀, Matrix.mulVec, dotProduct]
  have hQA : ∀ z, Q z = A₀ (Fm P z) := fun z => funext fun i => by rw [hQi, hA₀]
  have hsur : Function.Surjective A₀ := by
    have h2 : fderiv ℂ Q z₀ = (LinearMap.toContinuousLinearMap A₀).comp (fderiv ℂ (Fm P) z₀) := by
      have : Q = fun z => LinearMap.toContinuousLinearMap A₀ (Fm P z) := funext hQA
      rw [this]
      exact ((LinearMap.toContinuousLinearMap A₀).hasFDerivAt.comp z₀ (Fm_an P z₀).differentiableAt.hasFDerivAt).fderiv
    intro y
    obtain ⟨u, hu⟩ := ((hQ.inv z₀).2 hz₀).surjective y
    rw [h2] at hu
    exact ⟨_, hu⟩
  have hinj : Function.Injective A₀ := LinearMap.injective_iff_surjective.2 hsur
  let L₀ : (B → ℝ) →ₗ[ℝ] (B → ℝ) := Matrix.toLin' (Matrix.of fun i j => (b i j).re)
  have hL₀ : ∀ v, A₀ (EVEN.rc v) = EVEN.rc (L₀ v) := fun v => funext fun i => by
    rw [hA₀]
    have : L₀ v i = ∑ j, (b i j).re * v j := by simp [L₀, Matrix.mulVec, dotProduct]
    show _ = ((L₀ v i : ℝ) : ℂ)
    rw [this]; push_cast
    exact Finset.sum_congr rfl fun j _ => by rw [hbr i j]; simp [EVEN.rc]
  have hLinj : Function.Injective L₀ := fun u v h => rc_inj (hinj (by rw [hL₀, hL₀, h]))
  refine ⟨(LinearEquiv.ofBijective A₀ ⟨hinj, hsur⟩).toContinuousLinearEquiv, (LinearEquiv.ofBijective L₀ ⟨hLinj, LinearMap.injective_iff_surjective.1 hLinj⟩).toContinuousLinearEquiv, fun v => hL₀ v, fun z => hQA z⟩

/-- **E1: CELLS for each equivariant flat map of an even level** -/
theorem cells (hM : IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {Q : (B → ℂ) → B → ℂ} (hQ : EVEN.IsQ cs χ m Q) : EVEN.CELLS cs Q := by
  intro Z hZ
  obtain ⟨z₀, hz₀, -⟩ := id hZ
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
  obtain ⟨p, q, E⟩ := EBm.ex (cs := cs) hm hM χ hω
  have hp : IsEdgeBasism cs χ m ω p := ⟨E.bv, E.edge _ hω⟩
  obtain ⟨P, a, D⟩ := PD.ex cs hm he hM hω hp
  obtain ⟨A, L, h1, h2⟩ := isq_lin D hm hM hω hp hQ hz₀.1
  exact cells_lin A L h1 h2 (cells_Fm cs D hm hM hω hp) Z hZ

end CEL

/-- the statement: the CELLS half of the second hypothesis of `EVEN.even_rest` -/
theorem CEL.unitProof_CELLS : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : F16.Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
    ∀ Q, EVEN.IsQ cs χ m Q → EVEN.CELLS cs Q := fun B W _ _ M _ _ cs hM χ m hm he Q hQ => CEL.cells hM hm he hQ
