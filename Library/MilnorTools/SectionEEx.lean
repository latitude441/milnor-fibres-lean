/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SmulAddVc
public import Library.MilnorTools.PlanOddOfOne
public import Library.MilnorTools.CritChain
public import Library.MilnorTools.PerOfHol
public import Library.MilnorTools.PlanOddRest

@[expose] public section

/-!
# The flat covering is the orbit map after a period map, for the levels `m ≥ 2`

HAND PROOF. `G` is a flat covering from the regular points to the orbit space that is given over the belt clusters. The theorem gives a homeomorphism `Φ` of the regular points with `G ∘ Φ` = orbit map.
(1) `sectionE_ex`: let `p` be a covering of the orbit space with an action of `W`, and `σ` a lift of the orbit map on the tube over the chamber. If the continuation of `σ` through each wall `i` is the translate of `σ` by `s_i` (`HLe`), then the translates of `σ` fit together to a continuous equivariant lift on all regular points. Near a point this uses only the
walls that contain it (`adjE`, `chainE`, `chE_ex`), and two such charts agree (`chE_uniq`).
(2) The facets `(p, q)` with `p + q ≤ m`, over clusters with places at two times, form two chains from the first facet `(0, 0)`, one to `(0, m)` and one to `(m, 0)`. Neighbours are linked (`pf_link`), the matrix of a link is diagonal with entries `±1` (`pf_Gm`), and this gives the flat coordinates on each piece of an explicit path in the fan (`pf_flat`, `piece_flat`).
(3) `loc_agree`, `path_agree`: near a point `G` and the orbit map have flat coordinates that are linear in one frame on each of finitely many cones. A continuous map that is at each point one of finitely many linear maps, and the identity at a general point, is the identity (`pw_id`). So agreement at the start of a path in one star goes on along the path.
(4) `start_val`, `walk`: `G` is known at the start points, so by (3) it is known on the two paths along the two chains. The orbit map has a lift `S` through `G` on the tube over the chamber, which is convex; choose it so that its value over the chamber is the end of the first path.
(5) `square`: lift the square of all points of the first path, turned by complex scalars; it shows that the value of `S` at the chamber, turned by the full angle, is the end of the second path. `chart_eq`: near the vertex ray of a node `i` of the first facet `G` is the orbit of the vertex chart, by `eq_closed` and connectedness. For a wall `j` take a
node `i ≠ j`. By the colour of `i` one of the two ends goes near its vertex ray, and the chart commutes with `s_j`. So the continuation of `S` through the wall `j` is the translate by `s_j` (`wall`). This is `sect`.
(6) `lift_core`: (1) gives an equivariant map `Φ` over the orbit space. It is injective, because `W` acts freely on the regular points. It is a local homeomorphism, because `G` and the orbit map are. It is onto: lift the image of a path. So it is a homeomorphism, and it has the values of the belts. `unitProof_LIFTM` and `unitProof_LIFTM_odd` are this statement.

FIDELITY. This is a support file. It states no printed result of the paper. The rank is at least `2` and the level is `m ≥ 2`. The belts, the vertex charts and the covering `G` are data of the statement.
-/

namespace HOLM
end HOLM

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

section

open Topology Filter

namespace LIFTM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI CLSHEET

section Sect

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {d : Orb cs}

variable {E : Type} [TopologicalSpace E] [MulAction W E] {p : E → Orb cs} {x : B →₀ ℝ} {σ₀ : VC cs → E}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "β" => F16.CoxeterMatrix.geometricForm M

variable (hcE : ∀ w : W, Continuous fun e : E => w • e) (hpE : ∀ (w : W) e, p (w • e) = p e)

include hcE hpE in
/-- the translate of a lift is a lift -/
theorem trE {U : Set (VC cs)} {τ : VC cs → E} (h : Lft d p U τ) (w : W) : Lft d p {y | w • y ∈ U} fun y => w⁻¹ • τ (w • y) :=
  ⟨(hcE w⁻¹).comp_continuousOn (h.1.comp (cont_smul cs w).continuousOn fun y hy => hy), fun y hy => by rw [hpE, h.2 _ hy, ocx_smul]⟩

include hcE hpE

/-- **one wall**: a lift on a convex set that is `σ₀` on the chamber is `σ₀ ∘ s_i` on the other side of a wall `i` of the point `z` -/
theorem adjE (hp : IsCoveringMap p) (hx : IsCh M x) {σ₀ : VC cs → E} {i : B} {θ : VC cs → E} (t1 : Lft d p (Om cs i) θ) (t2 : ∀ y ∈ CT cs, θ y = σ₀ y) (t3 : ∀ y, cs.simple i • y ∈ CT cs → θ y = (cs.simple i)⁻¹ • σ₀ (cs.simple i • y))
    (h0 : Lft d p (CT cs) σ₀) {U : Set (VC cs)} (hUo : IsOpen U) (hU : Convex ℝ U) (hUR : U ⊆ Reg cs) {z : VC cs} (hz : z ∈ U) (hz0 : ∀ j, 0 ≤ ro cs (simpleRoot j) z) (hzi : ro cs (simpleRoot i) z = 0)
    {τ : VC cs → E} (hτ : Lft d p U τ) (h : ∀ y ∈ U, y ∈ CT cs → τ y = σ₀ y) : ∀ y ∈ U, cs.simple i • y ∈ CT cs → τ y = (cs.simple i)⁻¹ • σ₀ (cs.simple i • y) := by
  have hs : ∀ y : VC cs, cs.simple i • cs.simple i • y = y := fun y => by rw [← mul_smul, cs.simple_mul_simple_self, one_smul]
  let v : VC cs := toVC cs (x - (1 * β (simpleRoot i) x) • simpleRoot i, 0)
  have v1 : ∀ u ∈ positiveRoots cs, u ≠ simpleRoot i → 0 < ro cs u v := fun u hu hne => by rw [ro_to]; exact wallpt cs hx hu hne zero_le_one one_le_two
  have v2 : ro cs (simpleRoot i) v = 0 := by rw [ro_to, map_sub, map_smul, form_self]; simp
  have v3 : io cs (simpleRoot i) v = 0 := by rw [io_to]; simp
  obtain ⟨t, h1, ht⟩ := ((push (v := v) (hUo.mem_nhds hz)).and self_mem_nhdsWithin).exists
  have ht' : (0 : ℝ) < t := ht
  set z1 := z + t • v
  have w1 : ro cs (simpleRoot i) z1 = 0 := by rw [map_add, map_smul, v2, hzi]; simp
  have w2 : io cs (simpleRoot i) z1 ≠ 0 := by rw [map_add, map_smul, v3]; simpa using io_ne cs (hUR hz) hzi
  have hz0' : ∀ u ∈ positiveRoots cs, 0 ≤ ro cs u z := fun u hu => by
    rw [ro_expand]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hu.2 j) (hz0 j)
  have w3 : ∀ u ∈ positiveRoots cs, u ≠ simpleRoot i → 0 < ro cs u z1 := fun u hu hne => by
    rw [map_add, map_smul, smul_eq_mul]; have := mul_pos ht' (v1 u hu hne); linarith [hz0' u hu]
  obtain ⟨V, Θ, hVo, hz1V, k1, k2, k3⟩ : ∃ (V : Set (VC cs)) (Θ : VC cs → E), IsOpen V ∧ z1 ∈ V ∧ Lft d p V Θ ∧ (∀ y ∈ CT cs, Θ y = σ₀ y) ∧ ∀ y, cs.simple i • y ∈ CT cs → Θ y = (cs.simple i)⁻¹ • σ₀ (cs.simple i • y) := by
    rcases lt_or_gt_of_ne w2 with h2 | h2
    · refine ⟨{y | cs.simple i • y ∈ Om cs i}, fun y => (cs.simple i)⁻¹ • θ (cs.simple i • y), (Om_open cs i).preimage (cont_smul cs _), ⟨fun u hu hne => ?_, Or.inr ?_⟩, trE hcE hpE t1 _, fun y hy => ?_, fun y hy => congrArg _ (t2 _ hy)⟩
      · rw [wall_fix cs w1]; exact w3 u hu hne
      · rw [io_smul, simple_inv, simple_neg]
        have : io cs (-(simpleRoot i : B →₀ ℝ)) z1 = -io cs (simpleRoot i) z1 := by unfold io; simp
        rw [this]; linarith
      · have := t3 (cs.simple i • y) (by rw [hs]; exact hy)
        rw [hs] at this
        show (cs.simple i)⁻¹ • θ (cs.simple i • y) = σ₀ y
        rw [this, cs.inv_simple, ← mul_smul, cs.simple_mul_simple_self, one_smul]
    · exact ⟨Om cs i, θ, Om_open cs i, ⟨w3, Or.inr h2⟩, t1, t2, t3⟩
  obtain ⟨N, hNo, hNc, hzN, hN⟩ := cnv (Filter.Eventually.and (hUo.mem_nhds h1) (hVo.mem_nhds hz1V))
  have hN1 : N ⊆ U := fun y hy => (hN y hy).1
  have hN2 : N ⊆ V := fun y hy => (hN y hy).2
  have w4 : ∀ j, 0 ≤ ro cs (simpleRoot j) z1 := fun j => by
    by_cases hj : j = i
    · rw [hj, w1]
    · exact (w3 _ (simple_pos cs j) (simple_ne hj)).le
  obtain ⟨r, r1, hr⟩ := ((push (v := toVC cs (x, 0)) (hNo.mem_nhds hzN)).and self_mem_nhdsWithin).exists
  have r2 := push_CT w4 (base_CT (cs := cs) hx) hr
  have m1 := (hτ.mono hN1).uniq hp hNc.isPreconnected (k1.mono hN2) r1 (by rw [h _ (hN1 r1) r2, k2 _ r2])
  have r3 : cs.simple i • z1 ∈ {y : VC cs | cs.simple i • y ∈ N} := by show cs.simple i • cs.simple i • z1 ∈ N; rw [hs]; exact hzN
  obtain ⟨q, q1, hq⟩ := ((push (v := toVC cs (x, 0)) ((hNo.preimage (cont_smul cs (cs.simple i))).mem_nhds r3)).and self_mem_nhdsWithin).exists
  have q2 : cs.simple i • z1 + q • toVC cs (x, 0) ∈ CT cs := push_CT (fun j => by rw [wall_fix cs w1]; exact w4 j) (base_CT (cs := cs) hx) hq
  set y2 := cs.simple i • (cs.simple i • z1 + q • toVC cs (x, 0))
  have q3 : cs.simple i • y2 ∈ CT cs := by show cs.simple i • cs.simple i • (cs.simple i • z1 + q • toVC cs (x, 0)) ∈ CT cs; rw [hs]; exact q2
  have q4 : y2 ∈ N := q1
  have m2 := ((hτ.mono Set.inter_subset_left).uniq hp (hU.inter (CT_tr_convex (cs.simple i))).isPreconnected ((trE hcE hpE h0 (cs.simple i)).mono Set.inter_subset_right) (y := y2) ⟨hN1 q4, q3⟩ (by rw [m1 _ q4, k3 _ q3]))
  exact fun y hy hy' => m2 y ⟨hy, hy'⟩

/-- the lifts on the regions of the half turns -/
def HLe (cs : CoxeterSystem M W) (d : Orb cs) (p : E → Orb cs) (σ₀ : VC cs → E) : Prop :=
  ∀ i, ∃ θ, Lft d p (Om cs i) θ ∧ (∀ y ∈ CT cs, θ y = σ₀ y) ∧ ∀ y, cs.simple i • y ∈ CT cs → θ y = (cs.simple i)⁻¹ • σ₀ (cs.simple i • y)

/-- **the walls of one point**: products of reflections in the walls of `z` -/
theorem chainE (hp : IsCoveringMap p) (hx : IsCh M x) (h0 : Lft d p (CT cs) σ₀) (hL : HLe cs d p σ₀) {U : Set (VC cs)} (hUo : IsOpen U) (hU : Convex ℝ U) (hUR : U ⊆ Reg cs) {z : VC cs} (hz : z ∈ U)
    (hz0 : ∀ j, 0 ≤ ro cs (simpleRoot j) z) {τ : VC cs → E} (hτ : Lft d p U τ) (h : ∀ y ∈ U, y ∈ CT cs → τ y = σ₀ y) :
    ∀ (l : List B), (∀ i ∈ l, ro cs (simpleRoot i) z = 0) → ∀ y ∈ U, cs.wordProd l • y ∈ CT cs → τ y = (cs.wordProd l)⁻¹ • σ₀ (cs.wordProd l • y)
  | [], _, y, hy, hy' => by rw [cs.wordProd_nil, one_smul] at hy' ⊢; rw [inv_one, one_smul]; exact h y hy hy'
  | i :: l, hl, y, hy, hy' => by
    have hl' : ∀ j ∈ l, ro cs (simpleRoot j) z = 0 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have ih := chainE hp hx h0 hL hUo hU hUR hz hz0 hτ h l hl'
    set v := cs.wordProd l with hv
    have hf := word_fix l hl'
    obtain ⟨θ, t1, t2, t3⟩ := hL i
    have hvv : ∀ y : VC cs, v⁻¹ • v • y = y := fun y => inv_smul_smul v y
    have key := adjE (cs := cs) hcE hpE hp hx t1 t2 t3 h0 (U := {y | v⁻¹ • y ∈ U}) (hUo.preimage (cont_smul cs _)) (hU.linear_preimage (rho cs v⁻¹)) (fun y hy => (reg_smul_iff cs v⁻¹ y).1 (hUR hy)) (z := v • z)
      (by show v⁻¹ • v • z ∈ U; rw [hvv]; exact hz) (fun j => by rw [hf]; exact hz0 j) (by rw [hf]; exact hl i List.mem_cons_self) (trE hcE hpE hτ v⁻¹) (fun y hy hy' => by
        have := ih (v⁻¹ • y) hy (by rw [smul_inv_smul]; exact hy')
        rw [smul_inv_smul] at this
        show v⁻¹⁻¹ • τ (v⁻¹ • y) = σ₀ y
        rw [this, inv_inv, smul_inv_smul]) (v • y) (by show v⁻¹ • v • y ∈ U; rw [hvv]; exact hy) (by rw [← mul_smul, ← cs.wordProd_cons]; exact hy')
    have key' : v⁻¹⁻¹ • τ (v⁻¹ • v • y) = (cs.simple i)⁻¹ • σ₀ (cs.simple i • v • y) := key
    rw [hvv, inv_inv, ← mul_smul (cs.simple i) v y, ← cs.wordProd_cons] at key'
    rw [← inv_smul_smul v (τ y), key', ← mul_smul, ← mul_inv_rev, ← cs.wordProd_cons]

/-- `(U, τ)` is a chart of the section near `z`: `U` is a convex open set of regular points, `τ` a lift on `U`, and `τ` is the translate of `σ₀` on each chamber that meets `U` -/
def ChE (d : Orb cs) (p : E → Orb cs) (σ₀ : VC cs → E) (z : VC cs) (U : Set (VC cs)) (τ : VC cs → E) : Prop :=
  IsOpen U ∧ Convex ℝ U ∧ z ∈ U ∧ U ⊆ Reg cs ∧ Lft d p U τ ∧ ∀ (w : W), ∀ y ∈ U, w • y ∈ CT cs → τ y = w⁻¹ • σ₀ (w • y)

theorem chE_ex (hp : IsCoveringMap p) (hx : IsCh M x) (h0 : Lft d p (CT cs) σ₀) (hL : HLe cs d p σ₀) {z : VC cs} (hz : z ∈ Reg cs) : ∃ U τ, ChE d p σ₀ z U τ := by
  have h1 : ∀ᶠ y in 𝓝 z, y ∈ Reg cs ∧ ∀ w : W, w • y ∈ CT cs → ∀ i, 0 ≤ ro cs (simpleRoot i) (w • z) := by
    refine Filter.Eventually.and ((isOpen_reg cs).mem_nhds hz) (eventually_all.2 fun w => ?_)
    by_cases h : ∀ i, 0 ≤ ro cs (simpleRoot i) (w • z)
    · exact Filter.Eventually.of_forall fun y _ => h
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hc : Continuous fun y : VC cs => ro cs (simpleRoot i) (w • y) := (ro_cont cs _).comp (cont_smul cs w)
      filter_upwards [(hc.tendsto z).eventually (gt_mem_nhds hi)] with y hy h
      exact absurd (h i) (not_lt.2 hy.le)
  obtain ⟨U, hUo, hU, hzU, h2⟩ := cnv h1
  have hUR : U ⊆ Reg cs := fun y hy => (h2 y hy).1
  obtain ⟨w₁, hw₁, y₁, hy₁, hy₁'⟩ := near_ch hx z (hUo.mem_nhds hzU)
  obtain ⟨τ, hτ, e1⟩ := Lft.ex hp hUo (hU.starConvex hzU) hUR hy₁ (s := w₁⁻¹ • σ₀ (w₁ • y₁)) (by rw [hpE, h0.2 _ hy₁', ocx_smul])
  refine ⟨U, τ, hUo, hU, hzU, hUR, hτ, fun w y hy hwy => ?_⟩
  have b1 : Lft d p {y : VC cs | w₁⁻¹ • y ∈ U} fun y => w₁⁻¹⁻¹ • τ (w₁⁻¹ • y) := trE hcE hpE hτ w₁⁻¹
  have b2 : Convex ℝ {y : VC cs | w₁⁻¹ • y ∈ U} := hU.linear_preimage (rho cs w₁⁻¹)
  have b3 : ∀ y ∈ {y : VC cs | w₁⁻¹ • y ∈ U}, y ∈ CT cs → w₁⁻¹⁻¹ • τ (w₁⁻¹ • y) = σ₀ y := fun y hy hy' =>
    (b1.mono Set.inter_subset_left).uniq hp (b2.inter (CT_convex cs)).isPreconnected (h0.mono Set.inter_subset_right) (y := w₁ • y₁) ⟨by show w₁⁻¹ • w₁ • y₁ ∈ U; rw [inv_smul_smul]; exact hy₁, hy₁'⟩
      (by show w₁⁻¹⁻¹ • τ (w₁⁻¹ • w₁ • y₁) = σ₀ (w₁ • y₁); rw [inv_smul_smul, e1, inv_inv, smul_inv_smul]) y ⟨hy, hy'⟩
  have b4 : (w * w₁⁻¹) • w₁ • z = w • z := by rw [mul_smul, inv_smul_smul]
  obtain ⟨l, l1, l2⟩ := closed_word cs (e := w₁ • z) (w := w * w₁⁻¹) hw₁ (by rw [b4]; exact (h2 y hy).2 w hwy)
  have b5 : (w * w₁⁻¹) • w₁ • y = w • y := by rw [mul_smul, inv_smul_smul]
  have key := chainE hcE hpE hp hx h0 hL (hUo.preimage (cont_smul cs w₁⁻¹)) b2 (fun y hy => (reg_smul_iff cs w₁⁻¹ y).1 (hUR hy)) (z := w₁ • z) (by show w₁⁻¹ • w₁ • z ∈ U; rw [inv_smul_smul]; exact hzU) hw₁ b1 b3 l l1 (w₁ • y)
    (by show w₁⁻¹ • w₁ • y ∈ U; rw [inv_smul_smul]; exact hy) (by rw [l2, b5]; exact hwy)
  have key' : w₁⁻¹⁻¹ • τ (w₁⁻¹ • w₁ • y) = (cs.wordProd l)⁻¹ • σ₀ (cs.wordProd l • w₁ • y) := key
  rw [l2, b5, inv_smul_smul, inv_inv] at key'
  rw [← inv_smul_smul w₁ (τ y), key', ← mul_smul, ← mul_inv_rev, inv_mul_cancel_right]

omit hcE hpE in
/-- two charts agree -/
theorem chE_uniq (hp : IsCoveringMap p) (hx : IsCh M x) {z z' : VC cs} {U U' : Set (VC cs)} {τ τ' : VC cs → E} (h : ChE d p σ₀ z U τ) (h' : ChE d p σ₀ z' U' τ') {y : VC cs} (hy : y ∈ U) (hy' : y ∈ U') : τ y = τ' y := by
  obtain ⟨a1, a2, -, -, a5, a6⟩ := h
  obtain ⟨b1, b2, -, -, b5, b6⟩ := h'
  obtain ⟨w, -, y1, hy1, hw⟩ := near_ch hx y ((a1.inter b1).mem_nhds ⟨hy, hy'⟩)
  exact (a5.mono Set.inter_subset_left).uniq hp (a2.inter b2).isPreconnected (b5.mono Set.inter_subset_right) hy1 (by rw [a6 w y1 hy1.1 hw, b6 w y1 hy1.2 hw]) y ⟨hy, hy'⟩

/-- **the equivariant lift**: if each half turn is `s_i` in `E`, there is a continuous map `Φ` of the regular points into `E` over the orbit space that commutes with `W` -/
theorem sectionE_ex (hp : IsCoveringMap p) (hx : IsCh M x) (h0 : Lft d p (CT cs) σ₀) (hL : HLe cs d p σ₀) :
    ∃ f : Reg cs → E, Continuous f ∧ (∀ e, p (f e) = oc cs e) ∧ (∀ (w : W) e, f (w • e) = w • f e) ∧ ∀ e : Reg cs, e.1 ∈ CT cs → f e = σ₀ e.1 := by
  choose U τ hC using fun z : Reg cs => chE_ex hcE hpE hp hx h0 hL z.2
  let f : Reg cs → E := fun z => τ z z.1
  have hf : ∀ z z' : Reg cs, z'.1 ∈ U z → f z' = τ z z'.1 := fun z z' h => chE_uniq hp hx (hC z') (hC z) (hC z').2.2.1 h
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z => by
    have h1 : ContinuousAt (fun z' : Reg cs => τ z z'.1) z := ((hC z).2.2.2.2.1.1.continuousAt ((hC z).1.mem_nhds (hC z).2.2.1)).comp continuous_subtype_val.continuousAt
    refine h1.congr ?_
    filter_upwards [(continuous_subtype_val.tendsto z).eventually ((hC z).1.mem_nhds (hC z).2.2.1)] with z' h2
    exact (hf z z' h2).symm
  refine ⟨f, hfc, fun e => ?_, fun w z => ?_, fun e he => ?_⟩
  · show p (τ e e.1) = _
    rw [(hC e).2.2.2.2.1.2 _ (hC e).2.2.1, ocx_eq e.2]
  · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hC z
    have h1 : ChE d p σ₀ (w • z.1) {y | w⁻¹ • y ∈ U z} fun y => w⁻¹⁻¹ • τ z (w⁻¹ • y) :=
      ⟨c1.preimage (cont_smul cs _), c2.linear_preimage (rho cs w⁻¹), by show w⁻¹ • w • z.1 ∈ U z; rw [inv_smul_smul]; exact c3, fun y hy => (reg_smul_iff cs w⁻¹ y).1 (c4 hy), trE hcE hpE c5 w⁻¹, fun w' y hy hw' => by
        have := c6 (w' * w) (w⁻¹ • y) hy (by rw [mul_smul, smul_inv_smul]; exact hw')
        rw [mul_smul, smul_inv_smul] at this
        show w⁻¹⁻¹ • τ z (w⁻¹ • y) = w'⁻¹ • σ₀ (w' • y)
        rw [this, inv_inv, mul_inv_rev, mul_smul, smul_inv_smul]⟩
    have h2 := chE_uniq hp hx (hC (w • z)) h1 (hC (w • z)).2.2.1 h1.2.2.1
    show τ (w • z) (w • z).1 = w • τ z z.1
    refine h2.trans ?_
    show w⁻¹⁻¹ • τ z (w⁻¹ • w • z.1) = _
    rw [inv_smul_smul, inv_inv]
  · have h1 := (hC e).2.2.2.2.2 1 e.1 (hC e).2.2.1 (by rw [one_smul]; exact he)
    show τ e e.1 = _
    rw [h1, one_smul, inv_one, one_smul]

end Sect

end LIFTM

end

section

namespace LIFTM

open F1 F16 FUSSPL VIII11M

section Fac

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "ω" => TWM.fundW M

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the place of the node `j` in the facet number `(p, q)`: `(-p h, st^p j)` for the colour FALSE and `(1 + q h, st^q j)` for the colour TRUE -/
noncomputable def pf (χ : Bicolouring cs) (st : B → B) (p q : ℕ) (j : B) : ℤ × B := if χ.colour j = true then (up χ st)^[q] (1, j) else (dn χ st)^[p] (0, j)

theorem upi_fst (q : ℕ) (x : ℤ × B) : ((up χ st)^[q] x).1 = x.1 + q * χ.order := by
  induction q with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; show ((up χ st)^[n] x).1 + χ.order = _; rw [ih]; push_cast; ring

theorem dni_fst (q : ℕ) (x : ℤ × B) : ((dn χ st)^[q] x).1 = x.1 - q * χ.order := by
  induction q with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; show ((dn χ st)^[n] x).1 - χ.order = _; rw [ih]; push_cast; ring

include hM hst in
theorem upi_lv (q : ℕ) (x : ℤ × B) : lv χ ((up χ st)^[q] x) = (-1 : ℝ) ^ q • lv χ x ∧ dv χ ((up χ st)^[q] x) = (-1 : ℝ) ^ q • dv χ x := by
  induction q with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', lv_up hM χ hst, dv_up hM χ hst, ih.1, ih.2, pow_succ]; constructor <;> module

include hM hst in
theorem dni_lv (q : ℕ) (x : ℤ × B) : lv χ ((dn χ st)^[q] x) = (-1 : ℝ) ^ q • lv χ x ∧ dv χ ((dn χ st)^[q] x) = (-1 : ℝ) ^ q • dv χ x := by
  induction q with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', lv_dn hM χ hst, dv_dn hM χ hst, ih.1, ih.2, pow_succ]; constructor <;> module

include hM hst in
theorem upi_pl (q : ℕ) {x : ℤ × B} (h : IsPl χ x) : IsPl χ ((up χ st)^[q] x) := by
  induction q with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact up_pl' hM χ hst ih

include hM hst in
theorem dni_pl (q : ℕ) {x : ℤ × B} (h : IsPl χ x) : IsPl χ ((dn χ st)^[q] x) := by
  induction q with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact dn_pl hM χ hst ih

/-- the number of steps of the node `j` -/
def nst (χ : Bicolouring cs) (p q : ℕ) (j : B) : ℕ := if χ.colour j = true then q else p

/-- the root of the node `j` at the start: `α_j` or `F_1 α_j` -/
noncomputable def d0 (χ : Bicolouring cs) (j : B) : V := if χ.colour j = true then dv χ (1, j) else simpleRoot j

include cs in
theorem ip_omm (v : V) (j : B) : ip M v (ω j) = v j := by
  have h := HXE1Aux.weight_pair cs j v
  unfold E1.formP at h
  rw [ip_symm, ip_gf]; linarith

theorem om_nx {s : ℤ} {j : B} (h : ¬ IsPl χ (s, j)) : IsPl χ (s + 1, j) ∧ ρ cs (Fw χ s) (ω j) = lv χ (s + 1, j) := by
  have h1 : IsPl χ (s + 1, j) := (FANPLACE.par cs χ s j).resolve_left h
  have h2 := FANPLACE.Fw cs χ (VIII11J.om_fw (cs := cs)) (s := s) (j := j) h1
  rw [VIII11J.ll_lv, VIII11J.Fs_Fw, VIII11J.om_half] at h2
  exact ⟨h1, h2⟩

theorem pf_fst (p q : ℕ) (j : B) : (pf χ st p q j).1 = if χ.colour j = true then 1 + (q : ℤ) * χ.order else -((p : ℤ) * χ.order) := by
  unfold pf; split_ifs
  · rw [upi_fst]
  · rw [dni_fst]; simp

theorem lv0 {j : B} (h : χ.colour j ≠ true) : lv χ (0, j) = ω j := by unfold lv; rw [show Fw χ 0 = 1 by unfold Fw; simp]; simp

theorem dv0 (j : B) : dv χ (0, j) = simpleRoot j := by unfold dv; rw [show Fw χ 0 = 1 by unfold Fw; simp]; simp

theorem pl0 {j : B} (h : χ.colour j ≠ true) : IsPl χ (0, j) := by unfold IsPl; simpa using h

theorem pl1 {j : B} (h : χ.colour j = true) : IsPl χ (1, j) := by unfold IsPl; simpa using h

theorem lv1 {j : B} (h : χ.colour j = true) : lv χ (1, j) = ω j := by
  have h1 : ¬ IsPl χ (0, j) := by unfold IsPl; simp [h]
  have h2 := (om_nx (cs := cs) χ h1).2
  rw [zero_add] at h2; rw [← h2, show Fw χ 0 = 1 by unfold Fw; simp]; simp

include hM hst in
theorem pf_lv (p q : ℕ) (j : B) : lv χ (pf χ st p q j) = (-1 : ℝ) ^ nst χ p q j • ω j := by
  unfold pf nst; split_ifs with h
  · rw [(upi_lv hM χ hst q _).1, lv1 χ h]
  · rw [(dni_lv hM χ hst p _).1, lv0 χ h]

include hM hst in
theorem pf_dv (p q : ℕ) (j : B) : dv χ (pf χ st p q j) = (-1 : ℝ) ^ nst χ p q j • d0 χ j := by
  unfold pf nst d0; split_ifs with h
  · rw [(upi_lv hM χ hst q _).2]
  · rw [(dni_lv hM χ hst p _).2, dv0]

include hM hst in
theorem pf_pl (p q : ℕ) (j : B) : IsPl χ (pf χ st p q j) := by
  unfold pf; split_ifs with h
  · exact upi_pl hM χ hst q (pl1 χ h)
  · exact dni_pl hM χ hst p (pl0 χ h)

/-- `⟨α_i, ω_j⟩ = δ_ij` for the first roots, if `i` is not later than `j` -/
theorem d0_om {i j : B} (h : χ.colour i = true → χ.colour j = true) : ip M (d0 χ i) (ω j) = if i = j then 1 else 0 := by
  have h0 : ∀ i j : B, ip M (simpleRoot i) (ω j) = if i = j then 1 else 0 := fun i j => by
    rw [ip_omm (cs := cs)]; unfold simpleRoot; rw [Finsupp.single_apply]
  unfold d0; split_ifs with h1 h2 h2
  · subst h2; rw [← lv1 χ h1]; unfold dv lv; rw [ip_rho]; rw [h0]; simp
  · rw [← lv1 χ (h h1)]; unfold dv lv; rw [ip_rho]; rw [h0, ite_eq_right h2]
  · rw [h0, ite_eq_left h2]
  · rw [h0, ite_eq_right h2]

include hM hst in
/-- the bracket of two places of the facets -/
theorem pf_bk {p q p' q' : ℕ} {i j : B} (hij : i ≠ j) (h : χ.colour i = true → χ.colour j = true) : bk χ (pf χ st p q i) (pf χ st p' q' j) = 0 := by
  unfold bk; rw [pf_dv hM χ hst, pf_lv hM χ hst, map_smul, map_smul, LinearMap.smul_apply, d0_om χ h, ite_eq_right hij]; simp

variable {p q : ℕ} (hpq : p + q ≤ m)

include hpq in
theorem pf_win (j : B) : -((p : ℤ) * χ.order) ≤ (pf χ st p q j).1 ∧ (pf χ st p q j).1 ≤ -((p : ℤ) * χ.order) + LL - 1 := by
  have h1 : (p + q : ℤ) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast hpq) (by positivity)
  have h2 : 0 ≤ (q : ℤ) * χ.order := by positivity
  have h3 : 0 ≤ (p : ℤ) * χ.order := by positivity
  rw [pf_fst]; unfold Lp; split_ifs <;> constructor <;> nlinarith

include hM hst in
theorem pf_inj : Function.Injective (pf χ st p q) := fun i j e => by
  by_contra hij
  have h1 : ∀ i j : B, i ≠ j → pf χ st p q i = pf χ st p q j → (χ.colour i = true → χ.colour j = true) → False := fun i j hij e h => by
    have h2 := pf_bk hM χ hst (p := p) (q := q) (p' := p) (q' := q) hij h
    rw [← e] at h2
    unfold bk at h2; rw [pf_dv hM χ hst, pf_lv hM χ hst, map_smul, map_smul, LinearMap.smul_apply, d0_om χ (fun h => h), ite_eq_left rfl] at h2
    simp at h2
  by_cases h : χ.colour i = true → χ.colour j = true
  · exact h1 i j hij e h
  · push Not at h; exact h1 j i (Ne.symm hij) e.symm fun h' => h.1

/-- the places of one facet, and their cluster -/
noncomputable def pZ (χ : Bicolouring cs) (st : B → B) (p q : ℕ) : Finset (ℤ × B) := Finset.univ.image (pf χ st p q)

noncomputable def pC (χ : Bicolouring cs) (st : B → B) (m p q : ℕ) : Set (ℤ × B) := orb χ st m (pZ χ st p q)

include hM hst hpq in
theorem pZ_cmp : Cmp χ m (-((p : ℤ) * χ.order)) (pZ χ st p q) := by
  refine (Cmp_def χ).2 ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact ⟨pf_pl hM χ hst p q j, pf_win χ hpq j⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    refine pf_bk hM χ hst (fun e => hne (by rw [e])) fun hi => ?_
    by_contra hj
    rw [pf_fst, pf_fst, ite_eq_left hi, ite_eq_right hj] at hle
    have h2 : 0 ≤ (q : ℤ) * χ.order := by positivity
    have h3 : 0 ≤ (p : ℤ) * χ.order := by positivity
    linarith

include hM hm hst hpq in
theorem pC_cl : IsCl χ st m (pC χ st m p q) := by
  have h := pZ_cmp hM χ hst hpq
  refine cl_of_card hM χ hm hst (orb_PC hM χ hm hst h) (-((p : ℤ) * χ.order)) ?_
  unfold pC; rw [Wn_orb hM χ hm hst h, pZ, Finset.card_image_of_injective _ (pf_inj hM χ hst), Finset.card_univ]

include hM hst hpq in
theorem pf_enu : Enu χ st m (pC χ st m p q) (pf χ st p q) := by
  refine ⟨fun i => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), SL_refl χ _⟩, fun a ⟨z, hz, h⟩ => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
  exact ⟨i, h, fun j hj => pf_inj hM χ hst (win_ne hM χ (pf_win χ hpq j) (pf_win χ hpq i) (SL_trans hM χ hst hj (SL_symm hM χ hst h)))⟩

theorem pC_joint : pC χ st m 0 0 = PERC.Joint χ st m 0 ∅ := by
  rw [PERC.joint_orb]; unfold pC pZ
  congr 1; refine Finset.image_congr fun i _ => ?_
  unfold pf PERC.jp; by_cases h : χ.colour i = true <;> simp [h]

include hM hm hst hpq in
/-- **the facet number `(p, q)`** -/
theorem pF_ex : ∃ y f, Fct χ st m (pC χ st m p q) y f (fac χ st m (pC χ st m p q) 1 (-((p : ℤ) * χ.order))) ∧ ∀ j, y (pf χ st p q j) = lv χ (pf χ st p q j) := by
  obtain ⟨y, f, h1, h2⟩ := fct_ex hM χ hm hst (pC_cl hM χ hm hst hpq) 1 (-((p : ℤ) * χ.order))
  refine ⟨y, f, h1, fun j => ?_⟩
  have h3 := h1.el (-((p : ℤ) * χ.order)) (pf χ st p q j) ((mem_Wn χ).2 ⟨(pf_enu hM χ hst hpq).1 j, pf_win χ hpq j⟩)
  rw [h3, h2, map_one]; rfl

theorem Fw_one : Fw χ 1 = χ.prod false := by unfold Fw; simp

include hM in
theorem cK_om {j : B} (h : χ.colour j = true) : ρ cs (χ.prod false) (ω j) = ω j := by
  have h1 := lv1 χ h
  unfold lv at h1; dsimp only at h1; rwa [Fw_one] at h1

theorem prod_sq (b : Bool) : χ.prod b * χ.prod b = 1 := HXP1L41Aux.prod_mul_self χ b

include hM in
theorem cJ_om {j : B} (h : χ.colour j ≠ true) : ρ cs (χ.prod true) (ω j) = ω j := by
  have h1 : ¬ IsPl χ (-1, j) := by unfold IsPl; simpa using h
  have h2 := (om_nx (cs := cs) χ h1).2
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, lv0 χ h] at h2
  have h3 : Fw χ (-1) = χ.prod true := by
    unfold Fw
    rw [show (-1 : ℤ) / 2 = -1 by norm_num, ite_eq_right (by norm_num), zpow_neg_one, mul_inv_rev]
    rw [inv_eq_of_mul_eq_one_left (prod_sq χ true), inv_eq_of_mul_eq_one_left (prod_sq χ false), mul_assoc, prod_sq, mul_one]
  rwa [h3] at h2

theorem rho_sgv (k : ℤ) (w : W) (v : V) : ρ cs w (sgv k v) = sgv k (ρ cs w v) := by unfold sgv; split_ifs <;> simp

variable {p' q' : ℕ} (hpq' : p' + q' ≤ m) (h1 : p' = p ∨ p = p' + 1) (h2 : q' = q ∨ q' = q + 1) (h3 : p + q' ≤ m)

include hpq h1 h2 h3 in
/-- the time from the place of `i` to the place of `j` in the next facet -/
theorem pf_time (i j : B) (h : χ.colour i = true → χ.colour j = true) : 0 ≤ (pf χ st p' q' j).1 - (pf χ st p q i).1 ∧ (pf χ st p' q' j).1 - (pf χ st p q i).1 ≤ LL - 1 ∧ (i = j → (pf χ st p' q' j).1 - (pf χ st p q i).1 ≤ χ.order) := by
  have a0 : 0 ≤ (χ.order : ℤ) := by positivity
  have a1 : (p' : ℤ) * χ.order = p * χ.order ∨ (p : ℤ) * χ.order = p' * χ.order + χ.order := h1.imp (fun e => by rw [e]) fun e => by rw [e]; push_cast; ring
  have a2 : (q' : ℤ) * χ.order = q * χ.order ∨ (q' : ℤ) * χ.order = q * χ.order + χ.order := h2.imp (fun e => by rw [e]) fun e => by rw [e]; push_cast; ring
  have a3 : (p : ℤ) * χ.order + q' * χ.order ≤ m * χ.order := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h3) a0
  have a4 : (p : ℤ) * χ.order + q * χ.order ≤ m * χ.order := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpq) a0
  have b1 : 0 ≤ (p : ℤ) * χ.order := by positivity
  have b2 : 0 ≤ (q : ℤ) * χ.order := by positivity
  have b3 : 0 ≤ (p' : ℤ) * χ.order := by positivity
  have b4 : 0 ≤ (q' : ℤ) * χ.order := by positivity
  rw [pf_fst, pf_fst]; unfold Lp
  by_cases hi : χ.colour i = true
  · rw [ite_eq_left hi, ite_eq_left (h hi)]; refine ⟨?_, ?_, fun _ => ?_⟩ <;> omega
  · by_cases hj : χ.colour j = true
    · rw [ite_eq_right hi, ite_eq_left hj]; refine ⟨by omega, by omega, fun e => absurd (e ▸ hj) hi⟩
    · rw [ite_eq_right hi, ite_eq_right hj]; refine ⟨?_, ?_, fun _ => ?_⟩ <;> omega

variable {y y' : ℤ × B → (B →₀ ℝ)} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))}

include hM hm hst hpq hpq' h1 h2 h3 in
/-- **the links**: `(p, q) → (p', q')` with `p' = p` or `p - 1`, `q' = q` or `q + 1` -/
theorem pf_link (hA : Fct χ st m (pC χ st m p q) y f A) (hy : ∀ j, y (pf χ st p q j) = lv χ (pf χ st p q j)) (hA' : Fct χ st m (pC χ st m p' q') y' f' A') (hy' : ∀ j, y' (pf χ st p' q' j) = lv χ (pf χ st p' q' j)) :
    Linked χ st m A A' := by
  intro v hv v' hv'
  rw [vert_rng hM χ hst hA (pf_enu hM χ hst hpq)] at hv
  rw [vert_rng hM χ hst hA' (pf_enu hM χ hst hpq')] at hv'
  obtain ⟨i, rfl⟩ := hv
  obtain ⟨j, rfl⟩ := hv'
  dsimp only
  rw [hy, hy']
  by_cases h : χ.colour i = true → χ.colour j = true
  · obtain ⟨a1, a2, a3⟩ := pf_time (m := m) (st := st) χ hpq h1 h2 h3 i j h
    refine ⟨_, _, 1, pf_pl hM χ hst p q i, pf_pl hM χ hst p' q' j, a1, a2, by rw [map_one]; rfl, by rw [map_one]; rfl, ?_⟩
    by_cases hij : i = j
    · exact Or.inl (a3 hij)
    · exact Or.inr (pf_bk hM χ hst hij h)
  · push Not at h
    obtain ⟨hi, hj⟩ := h
    have hij : j ≠ i := fun e => hj (e ▸ hi)
    have b1 := pf_win (m := m) (st := st) χ hpq i
    have b2 := pf_fst (st := st) χ p' q' j
    have b3 := pf_fst (st := st) χ p q i
    rw [ite_eq_right hj] at b2
    rw [ite_eq_left hi] at b3
    have a0 : 0 ≤ (χ.order : ℤ) := by positivity
    have a1 : (p' : ℤ) * χ.order ≤ p * χ.order := mul_le_mul_of_nonneg_right (by rcases h1 with h | h <;> omega) a0
    have a4 : (p : ℤ) * χ.order + q * χ.order ≤ m * χ.order := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpq) a0
    have c1 : 0 ≤ (q : ℤ) * χ.order := by positivity
    have c2 : 0 ≤ (p' : ℤ) * χ.order := by positivity
    have e1 : (shk χ st m 1 (pf χ st p' q' j)).1 = (pf χ st p' q' j).1 + LL := by unfold shk Lp; dsimp only; ring
    refine ⟨pf χ st p q i, shk χ st m 1 (pf χ st p' q' j), χ.prod false, pf_pl hM χ hst p q i, sh_pl' hM χ hst (pf_pl hM χ hst p' q' j) 1, ?_, ?_, ?_, ?_, Or.inr ?_⟩
    · rw [e1, b2, b3]; unfold Lp; omega
    · rw [e1, b2, b3]; unfold Lp; omega
    · rw [pf_lv hM χ hst, map_smul, cK_om hM χ hi]
    · have e2 : ρ cs (χ.prod false) (lv χ (shk χ st m 1 (pf χ st p' q' j))) = sgv ((m : ℤ) * 1) (lv χ (pf χ st p' q' j)) := by
        rw [lv_sh hM χ hm hst, rho_sgv, zpow_one, pf_lv hM χ hst, map_smul, map_smul]
        congr 2
        rw [map_mul, Module.End.mul_apply, cJ_om hM χ hj, ← Module.End.mul_apply, ← map_mul, prod_sq, map_one]; rfl
      rw [e2, cl_sh hM χ hst]
    · exact (e4' hM χ hm hst (pf_pl hM χ hst p q i) (pf_pl hM χ hst p' q' j)).2 (pf_bk hM χ hst hij fun h => absurd h hj)

/-- `ζ^a = e^(iπ a/(m h + 2))` -/
noncomputable def zz (χ : Bicolouring cs) (m : ℕ) (a : ℝ) : ℂ := Complex.exp (((Real.pi * a / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)

/-- the point `∑ c_j ω_j` of the fan, `c_j ∈ ℂ` -/
noncomputable def fp (cs : CoxeterSystem M W) (c : B → ℂ) : CLCHART.VC cs := CLCHART.toVC cs (∑ j, (c j).re • TWM.fundW M j, ∑ j, (c j).im • TWM.fundW M j)

/-- the exponent of the ray of the node `j` in the facet `(p, q)` -/
noncomputable def ea (χ : Bicolouring cs) (m p q : ℕ) (j : B) : ℝ := if χ.colour j = true then (m : ℝ) - 2 * q else 2 * p

theorem zz_re (a : ℝ) : (zz χ m a).re = Real.cos (Real.pi * a / ((m : ℝ) * χ.order + 2)) := by unfold zz; exact Complex.exp_ofReal_mul_I_re _

theorem zz_im (a : ℝ) : (zz χ m a).im = Real.sin (Real.pi * a / ((m : ℝ) * χ.order + 2)) := by unfold zz; exact Complex.exp_ofReal_mul_I_im _

include hM hst in
/-- the rays of the facet `(p, q)` -/
theorem pf_rv (p q : ℕ) (b : Bool) (j : B) : rv χ m b (cl χ st m (pf χ st p q j) (lv χ (pf χ st p q j))) =
    ((zz χ m (ea χ m p q j + if b = true then 1 else 0)).re • ω j, (zz χ m (ea χ m p q j + if b = true then 1 else 0)).im • ω j) := by
  have hL : ((m : ℝ) * χ.order + 2) ≠ 0 := by positivity
  rw [rv_cl]; unfold rr
  rw [ROTCM.rotL_apply, pf_lv hM χ hst, zz_re, zz_im, pf_fst]
  unfold ea nst
  dsimp only
  by_cases h : χ.colour j = true
  · simp only [h, ite_true]
    have e : Real.pi * ((m : ℝ) * ((1 + (q : ℤ) * (χ.order : ℤ) : ℤ) : ℝ) + if b = true then 1 else 0) / ((m : ℝ) * χ.order + 2) = Real.pi * ((m : ℝ) - 2 * q + if b = true then 1 else 0) / ((m : ℝ) * χ.order + 2) + q * Real.pi := by
      push_cast; field_simp; ring
    rw [e, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
    have e2 : ((-1 : ℝ) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [smul_zero, sub_zero, smul_smul]; congr 1; linear_combination (Real.cos (Real.pi * ((m : ℝ) - 2 * q + if b = true then 1 else 0) / ((m : ℝ) * χ.order + 2))) * e2
    · rw [smul_zero, add_zero, smul_smul]; congr 1; linear_combination (Real.sin (Real.pi * ((m : ℝ) - 2 * q + if b = true then 1 else 0) / ((m : ℝ) * χ.order + 2))) * e2
  · simp only [h, ite_false]
    have e : Real.pi * ((m : ℝ) * ((-((p : ℤ) * (χ.order : ℤ)) : ℤ) : ℝ) + if b = true then 1 else 0) / ((m : ℝ) * χ.order + 2) = Real.pi * (2 * (p : ℝ) + if b = true then 1 else 0) / ((m : ℝ) * χ.order + 2) - p * Real.pi := by
      push_cast; field_simp; ring
    simp only [Bool.false_eq_true, ite_false]
    rw [e, Real.cos_sub_nat_mul_pi, Real.sin_sub_nat_mul_pi]
    have e2 : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [smul_zero, sub_zero, smul_smul]; congr 1; linear_combination (Real.cos (Real.pi * (2 * (p : ℝ) + if b = true then 1 else 0) / ((m : ℝ) * χ.order + 2))) * e2
    · rw [smul_zero, add_zero, smul_smul]; congr 1; linear_combination (Real.sin (Real.pi * (2 * (p : ℝ) + if b = true then 1 else 0) / ((m : ℝ) * χ.order + 2))) * e2

variable {G : ℤ × B → ℤ × B → ℝ}

include hM hm hst hpq hpq' h1 h2 h3 in
/-- the matrix of the link is diagonal, with the signs `-1` at the moved labels -/
theorem pf_Gm (hG : IsG χ m (pC χ st m p q) (pC χ st m p' q') G) (i j : B) : Gm χ st m G (pf χ st p q) (pf χ st p' q') i j = if i = j then (-1 : ℝ) ^ (nst χ p' q' j + nst χ p q j) else 0 := by
  have hC := pC_cl hM χ hm hst hpq
  have hx := pf_enu hM χ hst hpq
  set b := pf χ st p' q' j
  set s := b.1 - LL + 1 with hs
  have g1 := hG b ((pf_enu hM χ hst hpq').1 j)
  rw [← hs, sum_Wn hM χ hst hC.1 hx s fun a => G a b • dv χ a] at g1
  obtain ⟨t1, t2, -⟩ := pf_time (m := m) (st := st) χ hpq h1 h2 h3 j j (fun h => h)
  change 0 ≤ b.1 - _ at t1
  change b.1 - _ ≤ _ at t2
  have g2 : lif χ st m s (pf χ st p q j) = pf χ st p q j := lif_eq hM χ hst (SL_refl χ _) ⟨by omega, by omega⟩
  have g3 : LinearIndependent ℝ fun i => dv χ (lif χ st m s (pf χ st p q i)) := by
    have := (d_li hM χ (Wn_Cmp hM χ hC.1 s)).comp (fun i : B => (⟨lif χ st m s (pf χ st p q i), lif_mem hM χ hC.1 s (hx.1 i)⟩ : Wn χ m (pC χ st m p q) s)) fun i i' e => enu_inj hM χ hst hC.1 hx s (congrArg Subtype.val e)
    exact this
  have g4 : dv χ b = ∑ i, (if i = j then (-1 : ℝ) ^ (nst χ p' q' j + nst χ p q j) else 0) • dv χ (lif χ st m s (pf χ st p q i)) := by
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [ite_eq_right hi, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, g2, pf_dv hM χ hst, pf_dv hM χ hst, smul_smul, pow_add, mul_assoc, ← mul_pow]
    simp
  have g5 := Fintype.linearIndependent_iff.1 g3 (fun i => G (lif χ st m s (pf χ st p q i)) b - if i = j then (-1 : ℝ) ^ (nst χ p' q' j + nst χ p q j) else 0) (by
    simp only [sub_smul, Finset.sum_sub_distrib]; rw [← g1, ← g4, sub_self]) i
  exact sub_eq_zero.1 g5

include hM hm hst hpq hpq' h1 h2 h3 in
/-- **the flat coordinates on a cell of the path** -/
theorem pf_flat (hA : Fct χ st m (pC χ st m p q) y f A) (hy : ∀ j, y (pf χ st p q j) = lv χ (pf χ st p q j)) {lam mu : B → ℝ} (hl : ∀ j, 0 ≤ lam j) (hmu : ∀ j, 0 ≤ mu j) :
    HOLM.FlatCo cs χ st m (pC χ st m p q) y A (pf χ st p q) (fp cs fun j => lam j * zz χ m (ea χ m p q j) + mu j * zz χ m (ea χ m p' q' j + 1)) (CLHALF.cx lam fun j => (-1 : ℝ) ^ (nst χ p' q' j + nst χ p q j) * mu j) := by
  obtain ⟨y', f', hA', hy'⟩ := pF_ex hM χ hm hst hpq'
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst (pC_cl hM χ hm hst hpq) (pC χ st m p' q')
  refine ⟨_, y', f', _, pf χ st p' q', G, lam, mu, hA', pf_link hM χ hm hst hpq hpq' h1 h2 h3 hA hy hA' hy', pf_enu hM χ hst hpq', hG, hl, hmu, ?_, ?_⟩
  · unfold fp; rw [LinearEquiv.symm_apply_apply]
    unfold VIII11M.rf
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    simp only [hy, hy', pf_rv hM χ hst]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      simp [smul_smul, add_smul]
    · rw [Prod.snd_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      simp [smul_smul, add_smul]
  · congr 1; funext i
    unfold Matrix.mulVec dotProduct
    symm
    refine (Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_ <;> dsimp only
    · rw [pf_Gm hM χ hm hst hpq hpq' h1 h2 h3 hG, ite_eq_right (Ne.symm hj), zero_mul]
    · rw [pf_Gm hM χ hm hst hpq hpq' h1 h2 h3 hG, ite_eq_left rfl]

end Fac

end LIFTM

end

section

open Topology Filter Set

namespace LIFTM

section Lin

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **an open convex set without finitely many proper complex subspaces is connected** -/
theorem sub_conn {U : Set V} (hU : IsOpen U) (hc : Convex ℝ U) (T : Finset (Submodule ℂ V)) : IsPreconnected (U ∩ {u | ∀ K ∈ T, u ∉ K}) := by
  refine isPreconnected_of_forall_pair fun u hu v hv => ?_
  let f : ℂ → V := fun z => u + z • (v - u)
  have hf : Continuous f := by fun_prop
  have f0 : f 0 = u := by simp [f]
  have f1 : f 1 = v := by simp [f]
  let bad : Set ℂ := ⋃ K ∈ T, {z | f z ∈ K}
  have hbad : bad.Finite := T.finite_toSet.biUnion fun K hK => by
    refine Set.Subsingleton.finite fun z hz z' hz' => ?_
    by_contra hne
    have h1 : (z - z') • (v - u) ∈ K := by
      have := K.sub_mem hz hz'
      have e : f z - f z' = (z - z') • (v - u) := by simp only [f]; module
      rwa [e] at this
    have h2 : v - u ∈ K := (K.smul_mem_iff (sub_ne_zero.2 hne)).1 h1
    have h3 : u ∈ K := by
      have := K.sub_mem hz (K.smul_mem z h2)
      have e : f z - z • (v - u) = u := by simp only [f]; module
      rwa [e] at this
    exact hu.2 K hK h3
  have hg : ∀ z, z ∉ bad ↔ f z ∈ {u | ∀ K ∈ T, u ∉ K} := fun z => by simp [bad]
  let pt : ℝ → ℝ → ℂ := fun η t => ⟨t, η * (t * (1 - t))⟩
  have cpt : Continuous fun v : ℝ × ℝ => pt v.1 v.2 := by
    have : (fun v : ℝ × ℝ => pt v.1 v.2) = fun v => Complex.equivRealProdCLM.symm (v.2, v.1 * (v.2 * (1 - v.2))) := by funext v; apply Complex.ext <;> simp [pt]
    rw [this]; fun_prop
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, f (pt η t) ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    refine (hf.comp cpt).continuousAt.eventually (hU.mem_nhds ?_)
    show f (pt 0 t) ∈ U
    have h2 := hc hu.1 hv.1 (sub_nonneg.2 ht.2) ht.1 (by ring)
    have h3 : f (pt 0 t) = (1 - t) • u + t • v := by
      have e : pt 0 t = (t : ℂ) := by apply Complex.ext <;> simp [pt]
      rw [e]; simp only [f]; rw [← Complex.coe_smul t v, ← Complex.coe_smul (1 - t) u]; push_cast; module
    rw [h3]; exact h2
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨η, ⟨e1, e2⟩, e3⟩ := ((Ioo_infinite hδ).diff (hbad.image fun b : ℂ => b.im / (b.re * (1 - b.re)))).nonempty
  have h3 := h2 (y := η) (by rw [Real.dist_eq, sub_zero, abs_of_pos e1]; exact e2)
  refine ⟨(fun t => f (pt η t)) '' Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, isPreconnected_Icc.image _ (hf.comp (cpt.comp (by fun_prop : Continuous fun t : ℝ => (η, t)))).continuousOn⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨h3 t ht, (hg _).1 fun hb => ?_⟩
    rcases ht.1.eq_or_lt with h | h
    · have : pt η t = 0 := by rw [← h]; apply Complex.ext <;> simp [pt]
      rw [this] at hb; exact (hg 0).2 (by rw [f0]; exact hu.2) hb
    rcases ht.2.eq_or_lt with h' | h'
    · have : pt η t = 1 := by rw [h']; apply Complex.ext <;> simp [pt]
      rw [this] at hb; exact (hg 1).2 (by rw [f1]; exact hv.2) hb
    · refine e3 ⟨_, hb, ?_⟩
      show η * (t * (1 - t)) / (t * (1 - t)) = η
      have : t * (1 - t) ≠ 0 := (mul_pos h (by linarith)).ne'
      field_simp
  · show f (pt η 0) = u
    have : pt η 0 = 0 := by apply Complex.ext <;> simp [pt]
    rw [this, f0]
  · show f (pt η 1) = v
    have : pt η 1 = 1 := by apply Complex.ext <;> simp [pt]
    rw [this, f1]

/-- the points off finitely many proper subspaces are dense -/
theorem sub_dense (T : Finset (Submodule ℂ V)) (hT : ∀ K ∈ T, K ≠ ⊤) : Dense {u : V | ∀ K ∈ T, u ∉ K} := by
  have h1 : {u : V | ∀ K ∈ T, u ∉ K} = ⋂ K ∈ T, ((K : Set V))ᶜ := by ext u; simp
  rw [h1]
  refine dense_biInter_of_isOpen (fun K _ => (K.closed_of_finiteDimensional).isOpen_compl) T.countable_toSet fun K hK => ?_
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra h
  exact hT K hK (Submodule.eq_top_of_nonempty_interior' K (Set.nonempty_iff_ne_empty.2 h))

/-- **a continuous map that is at each point one of finitely many linear maps, and the identity at a point off their fixed spaces, is the identity** -/
theorem pw_id {U : Set V} (hU : IsOpen U) (hc : Convex ℝ U) {δ : V → V} (hδ : ContinuousOn δ U) (S : Finset (V →ₗ[ℂ] V)) (h1 : ∀ p ∈ U, ∃ L ∈ S, δ p = L p)
    (h2 : ∃ p ∈ U, δ p = p ∧ ∀ L ∈ S, L p = p → L = LinearMap.id) : ∀ p ∈ U, δ p = p := by
  classical
  let T : Finset (Submodule ℂ V) := (S.filter fun L => L ≠ LinearMap.id).image fun L => LinearMap.ker (L - LinearMap.id)
  have hT : ∀ K ∈ T, K ≠ ⊤ := fun K hK => by
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hK
    intro h; exact (Finset.mem_filter.1 hL).2 (sub_eq_zero.1 (LinearMap.ker_eq_top.1 h))
  have hTm : ∀ {p : V}, (∀ K ∈ T, p ∉ K) ↔ ∀ L ∈ S, L p = p → L = LinearMap.id := fun {p} => by
    constructor
    · intro h L hL e; by_contra hne
      exact h _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hL, hne⟩)) (by simp [LinearMap.mem_ker, e])
    · intro h K hK hp
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hK
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hL
      exact b (h L a (by simpa [LinearMap.mem_ker, sub_eq_zero] using hp))
  set N := U ∩ {u | ∀ K ∈ T, u ∉ K} with hN
  have hNc : IsPreconnected N := sub_conn hU hc T
  have hδN : ContinuousOn δ N := hδ.mono inter_subset_left
  obtain ⟨p₀, a1, a2, a3⟩ := h2
  have key : ∀ p ∈ N, δ p = p := by
    let c1 : Set N := {p | δ p.1 = p.1}
    let c2 : Set N := ⋃ L ∈ S.filter (fun L => L ≠ LinearMap.id), {p | δ p.1 = L p.1}
    have hd : Continuous fun p : N => δ p.1 := hδN.domRestrict
    have k1 : IsClosed c1 := isClosed_eq hd continuous_subtype_val
    have k2 : IsClosed c2 := (S.filter _).finite_toSet.isClosed_biUnion fun L _ => isClosed_eq hd ((LinearMap.continuous_of_finiteDimensional L).comp continuous_subtype_val)
    have k3 : c1 = c2ᶜ := by
      ext p
      simp only [c1, c2, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      constructor
      · intro h L hL (h' : δ p.1 = L p.1)
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hL
        exact b (hTm.1 p.2.2 L a (h'.symm.trans h))
      · intro h
        obtain ⟨L, hL, e⟩ := h1 p.1 p.2.1
        by_cases hid : L = LinearMap.id
        · show δ p.1 = p.1; rw [e, hid]; rfl
        · exact absurd e (h L (Finset.mem_filter.2 ⟨hL, hid⟩))
    have k4 : IsClopen c1 := ⟨k1, by rw [k3]; exact k2.isOpen_compl⟩
    haveI : PreconnectedSpace N := isPreconnected_iff_preconnectedSpace.1 hNc
    have k5 : c1 = Set.univ := k4.eq_univ ⟨⟨p₀, a1, hTm.2 a3⟩, a2⟩
    intro p hp
    have : (⟨p, hp⟩ : N) ∈ c1 := by rw [k5]; trivial
    exact this
  intro p hp
  have hcl : p ∈ closure N := by rw [hN]; exact (sub_dense T hT).open_subset_closure_inter hU hp
  have h3 : Tendsto δ (𝓝[N] p) (𝓝 (δ p)) := ((hδ p hp).mono inter_subset_left)
  have h4 : Tendsto δ (𝓝[N] p) (𝓝 p) := (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun q hq => (key q hq).symm)
  haveI := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact tendsto_nhds_unique h3 h4

end Lin

end LIFTM

end

section

open Topology Filter Set

namespace LIFTM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS

open HOLM (FlatCo)

open ORTHM (IsFramem)

section Fr

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- two frames at one point differ by a linear map -/
theorem frame_lin {g g' : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFramem cs χ m g e) (h' : IsFramem cs χ m g' e) : ∃ L : (B → ℂ) →ₗ[ℂ] (B → ℂ), ∀ᶠ e' in 𝓝 e, g (vc cs e'.1) = L (g' (vc cs e'.1)) := by
  have h1 := fun i => SOLM.sol_span cs χ m (CLMAXI.reg_ne e) (h.1 i) h'.1 h'.2
  choose c hc using h1
  refine ⟨(Matrix.of c).mulVecLin, ?_⟩
  refine (CLMAXI.ev_iff (cs := cs) (e := e) (p := fun z => g z = (Matrix.of c).mulVecLin (g' z))).2 ?_
  filter_upwards [eventually_all.2 hc] with z hz
  funext i; rw [hz i]; rfl

/-- a frame is a chart of the regular points -/
theorem frame_chart {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFramem cs χ m g e) : ∃ E : OpenPartialHomeomorph (Reg cs) (B → ℂ), e ∈ E.source ∧ ∀ e', E e' = g (vc cs e'.1) := by
  obtain ⟨E0, h1, h2, -⟩ := CLORTH.loc_inv (ORTHM.frame_an h) h.2
  have : Nonempty (Reg cs) := ⟨e⟩
  let R := (CLMAXI.rv_emb (cs := cs)).toOpenPartialHomeomorph (CLMAXI.rv cs)
  exact ⟨R.trans E0, by
    rw [OpenPartialHomeomorph.trans_source]; exact ⟨by simp [R], h2⟩, fun e' => h1 _⟩

/-- **the local agreement**: `G ∘ ζ` and the orbit map have flat coordinates that are linear in one frame on each of finitely many pieces; if they agree at points off each finite union of proper subspaces, they agree near `e₀` -/
theorem loc_agree (hM : IsIrreducible M) {G : Reg cs → Orb cs} (hG : Continuous G) {ζ : Reg cs → Reg cs} {e₀ : Reg cs} (hζ : ∀ᶠ y in 𝓝 e₀, ContinuousAt ζ y) (h0 : G (ζ e₀) = oc cs e₀)
    {g₀ : (B → ℂ) → B → ℂ} (hg₀ : IsFramem cs χ m g₀ e₀) {I : Type} [Fintype I] (K : I → Reg cs → Prop)
    (h1 : ∀ᶠ y in 𝓝 e₀, ∃ i, K i (ζ y))
    (h2 : ∀ i, ∃ g g' : (B → ℂ) → B → ℂ, IsFramem cs χ m g e₀ ∧ IsFramem cs χ m g' e₀ ∧ ∀ᶠ q : Reg cs × Reg cs in 𝓝 (e₀, e₀), G (ζ q.1) = oc cs q.2 → K i (ζ q.1) → g (vc cs q.2.1) = g' (vc cs q.1.1))
    (h3 : ∀ T : Finset (Submodule ℂ (B → ℂ)), (∀ N ∈ T, N ≠ ⊤) → ∃ᶠ y in 𝓝 e₀, G (ζ y) = oc cs y ∧ ∀ N ∈ T, g₀ (vc cs y.1) ∉ N) : ∀ᶠ y in 𝓝 e₀, G (ζ y) = oc cs y := by
  classical
  obtain ⟨O, hO, hOe⟩ := (HOLREGM.oc_lho hM χ) e₀
  obtain ⟨E, hE, hEg⟩ := frame_chart hg₀
  have hOe : ∀ y, oc cs y = O y := fun y => congrFun hOe y
  have hGζ : ∀ᶠ y in 𝓝 e₀, ContinuousAt (fun y => G (ζ y)) y := hζ.mono fun y hy => hG.continuousAt.comp hy
  let κ : Reg cs → Reg cs := fun y => O.symm (G (ζ y))
  have hT : ∀ᶠ y in 𝓝 e₀, G (ζ y) ∈ O.target := hGζ.self_of_nhds.eventually (O.open_target.mem_nhds (by show G (ζ e₀) ∈ O.target; rw [h0, hOe]; exact O.map_source hO))
  have hκc : ∀ᶠ y in 𝓝 e₀, ContinuousAt κ y := (hGζ.and hT).mono fun y hy => (O.symm.continuousAt (by exact hy.2)).comp hy.1
  have hκ0 : κ e₀ = e₀ := by show O.symm (G (ζ e₀)) = e₀; rw [h0, hOe, O.left_inv hO]
  have hκo : ∀ᶠ y in 𝓝 e₀, oc cs (κ y) = G (ζ y) := hT.mono fun y hy => by rw [hOe]; exact O.right_inv hy
  have hκt : Tendsto κ (𝓝 e₀) (𝓝 e₀) := by have := hκc.self_of_nhds.tendsto; rwa [hκ0] at this
  have k1 : ∀ i, ∃ L : (B → ℂ) →ₗ[ℂ] (B → ℂ), ∀ᶠ y in 𝓝 e₀, K i (ζ y) → g₀ (vc cs (κ y).1) = L (g₀ (vc cs y.1)) := fun i => by
    obtain ⟨g, g', a1, a2, a3⟩ := h2 i
    obtain ⟨L1, b1⟩ := frame_lin hg₀ a1
    obtain ⟨L2, b2⟩ := frame_lin a2 hg₀
    refine ⟨L1 ∘ₗ L2, ?_⟩
    have a4 : Tendsto (fun y => (y, κ y)) (𝓝 e₀) (𝓝 (e₀, e₀)) := by rw [nhds_prod_eq]; exact tendsto_id.prodMk hκt
    filter_upwards [a4.eventually a3, hκt.eventually b1, b2, hκo] with y c1 c2 c3 c4 c5
    rw [c2, c1 c4.symm c5, c3]; rfl
  choose L hL using k1
  let S : Finset ((B → ℂ) →ₗ[ℂ] (B → ℂ)) := Finset.univ.image L
  have k2 : ∀ᶠ y in 𝓝 e₀, ∃ N ∈ S, g₀ (vc cs (κ y).1) = N (g₀ (vc cs y.1)) := by
    filter_upwards [h1, eventually_all.2 hL] with y ⟨i, hi⟩ c
    exact ⟨L i, Finset.mem_image_of_mem _ (Finset.mem_univ i), c i hi⟩
  have k3 : ∀ᶠ y in 𝓝 e₀, (∃ N ∈ S, g₀ (vc cs (κ y).1) = N (g₀ (vc cs y.1))) ∧ ContinuousAt κ y ∧ κ y ∈ E.source ∧ y ∈ O.source ∧ oc cs (κ y) = G (ζ y) :=
    k2.and (hκc.and ((hκt.eventually (E.open_source.mem_nhds hE)).and (Filter.Eventually.and (O.open_source.mem_nhds hO) hκo)))
  have k4 : ∀ᶠ p in 𝓝 (E e₀), p ∈ E.target ∧ ((∃ N ∈ S, g₀ (vc cs (κ (E.symm p)).1) = N (g₀ (vc cs (E.symm p).1))) ∧ ContinuousAt κ (E.symm p) ∧ κ (E.symm p) ∈ E.source ∧ E.symm p ∈ O.source ∧ oc cs (κ (E.symm p)) = G (ζ (E.symm p))) := by
    refine Filter.Eventually.and (E.open_target.mem_nhds (E.map_source hE)) ?_
    have := E.symm.continuousAt (x := E e₀) (by exact E.map_source hE)
    have h := this.tendsto
    rw [E.left_inv hE] at h
    exact h.eventually k3
  obtain ⟨r, hr, k5⟩ := Metric.eventually_nhds_iff_ball.1 k4
  let δ : (B → ℂ) → B → ℂ := fun p => E (κ (E.symm p))
  have d1 : ContinuousOn δ (Metric.ball (E e₀) r) := fun p hp => by
    obtain ⟨a1, -, a3, a4, -⟩ := k5 p hp
    have b1 : ContinuousAt E.symm p := E.symm.continuousAt (by exact a1)
    have b2 : ContinuousAt (fun p => κ (E.symm p)) p := ContinuousAt.comp (g := κ) a3 b1
    exact (ContinuousAt.comp (f := fun p => κ (E.symm p)) (g := E) (x := p) (E.continuousAt a4) b2).continuousWithinAt
  have d2 : ∀ p ∈ Metric.ball (E e₀) r, ∃ N ∈ S, δ p = N p := fun p hp => by
    obtain ⟨a1, ⟨N, hN, a2⟩, -⟩ := k5 p hp
    refine ⟨N, hN, ?_⟩
    show E (κ (E.symm p)) = N p
    rw [hEg, a2, ← hEg, E.right_inv a1]
  have d3 : ∃ p ∈ Metric.ball (E e₀) r, δ p = p ∧ ∀ N ∈ S, N p = p → N = LinearMap.id := by
    let T : Finset (Submodule ℂ (B → ℂ)) := (S.filter fun N => N ≠ LinearMap.id).image fun N => LinearMap.ker (N - LinearMap.id)
    have hT : ∀ N ∈ T, N ≠ ⊤ := fun N hN => by
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hN
      intro h; exact (Finset.mem_filter.1 hL).2 (sub_eq_zero.1 (LinearMap.ker_eq_top.1 h))
    obtain ⟨y, ⟨c1, c2⟩, c3, c4⟩ := ((h3 T hT).and_eventually (Filter.Eventually.and (E.open_source.mem_nhds hE) ((E.continuousAt hE).eventually (Metric.ball_mem_nhds (E e₀) hr)))).exists
    refine ⟨E y, c4, ?_, fun N hN e => ?_⟩
    · obtain ⟨-, -, -, -, c5, -⟩ := k5 (E y) c4
      show E (κ (E.symm (E y))) = E y
      rw [E.left_inv c3] at c5 ⊢
      show E (O.symm (G (ζ y))) = E y
      rw [c1, hOe, O.left_inv c5]
    · by_contra hne
      refine c2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hN, hne⟩)) ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, ← hEg, e]; simp
  have d4 := pw_id Metric.isOpen_ball (convex_ball _ _) d1 S d2 d3
  filter_upwards [E.open_source.mem_nhds hE, (E.continuousAt hE).eventually (Metric.ball_mem_nhds (E e₀) hr)] with y c1 c2
  obtain ⟨-, -, -, a4, -, a6⟩ := k5 (E y) c2
  have h := d4 (E y) c2
  have h' : E (κ (E.symm (E y))) = E y := h
  rw [E.left_inv c1] at h' a4 a6
  rw [← a6, E.injOn a4 c1 h']

end Fr

section At

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- a point of the cone of `(A, A')` has flat coordinates at `A` -/
theorem flat_at {z : VC cs} {A A' : Finset Cl} (h : (MP hM χ hm2 hst).At ((toVC cs).symm z) A A') {C : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} (hA : Fct χ st m C y f (A : Set Cl)) {x : B → ℤ × B} (hx : Enu χ st m C x) :
    ∃ w, FlatCo cs χ st m C y (A : Set Cl) x z w := by
  have hm : 1 ≤ m := by omega
  obtain ⟨D, y', f', hA'⟩ := fcs_ex hM χ hm hst (h.1.2.1 : (A' : Set Cl) ∈ Fcs χ st m)
  obtain ⟨x', hx'⟩ := enu_ex hM χ hm hst hA'.clu
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  set z' := (toVC cs).symm z with hz'
  refine ⟨_, D, y', f', _, x', G, fun i => psiV χ st m z' (cl χ st m (x i) (y (x i))), fun j => phiV χ st m z' (cl χ st m (x' j) (y' (x' j))), hA', h.1.2.2, hx', hG, fun i => (MP hM χ hm2 hst).psi0 z' _, fun i => (MP hM χ hm2 hst).phi0 z' _, ?_, rfl⟩
  refine h.eq.trans ?_
  congr 1
  · exact (sum_A hM χ hst hA hx (fun a => psiV χ st m z' a • rv χ m false a))
  · exact (sum_A hM χ hst hA' hx' (fun a => phiV χ st m z' a • rv χ m true a))

include hM hst hm2 in
/-- near a point only the cones that contain it occur -/
theorem at_near (z : VC cs) : ∀ᶠ z' in 𝓝 z, ∀ A A' : Finset Cl, (MP hM χ hm2 hst).At ((toVC cs).symm z') A A' → (MP hM χ hm2 hst).At ((toVC cs).symm z) A A' := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  have hc := GLUEM.symm_cont (cs := cs)
  have key : ∀ p : {p : Finset Cl × Finset Cl // p ∈ (MP hM χ hm2 hst).F ×ˢ (MP hM χ hm2 hst).F}, ∀ᶠ z' in 𝓝 z, (MP hM χ hm2 hst).At ((toVC cs).symm z') p.1.1 p.1.2 → (MP hM χ hm2 hst).At ((toVC cs).symm z) p.1.1 p.1.2 := fun p => by
    have h1 : IsClosed {z' : VC cs | (∀ i, i ∉ p.1.1 → psiV χ st m ((toVC cs).symm z') i = 0) ∧ ∀ i, i ∉ p.1.2 → phiV χ st m ((toVC cs).symm z') i = 0} := by
      have a1 : ∀ i, IsClosed {z' : VC cs | psiV χ st m ((toVC cs).symm z') i = 0} := fun i => isClosed_eq ((c1 i).comp hc) continuous_const
      have a2 : ∀ i, IsClosed {z' : VC cs | phiV χ st m ((toVC cs).symm z') i = 0} := fun i => isClosed_eq ((c2 i).comp hc) continuous_const
      have a3 : {z' : VC cs | (∀ i, i ∉ p.1.1 → psiV χ st m ((toVC cs).symm z') i = 0) ∧ ∀ i, i ∉ p.1.2 → phiV χ st m ((toVC cs).symm z') i = 0} =
          (⋂ i, ⋂ (_ : i ∉ p.1.1), {z' : VC cs | psiV χ st m ((toVC cs).symm z') i = 0}) ∩ ⋂ i, ⋂ (_ : i ∉ p.1.2), {z' : VC cs | phiV χ st m ((toVC cs).symm z') i = 0} := by ext z'; simp
      rw [a3]
      exact (isClosed_iInter fun i => isClosed_iInter fun _ => a1 i).inter (isClosed_iInter fun i => isClosed_iInter fun _ => a2 i)
    by_cases h : (MP hM χ hm2 hst).At ((toVC cs).symm z) p.1.1 p.1.2
    · exact Eventually.of_forall fun _ _ => h
    · by_cases hl : (MP hM χ hm2 hst).lk p.1.1 p.1.2
      · filter_upwards [h1.isOpen_compl.mem_nhds (show z ∈ _ from fun h' => h ⟨hl, h'.1, h'.2⟩)] with z' a b
        exact absurd ⟨b.2.1, b.2.2⟩ a
      · exact Eventually.of_forall fun _ h' => absurd h'.1 hl
  filter_upwards [eventually_all.2 key] with z' h A A' hz'
  exact h ⟨(A, A'), Finset.mem_product.2 ((MP hM χ hm2 hst).lkF hz'.1)⟩ hz'

end At

end LIFTM

end

section

open Topology Filter Set

namespace LIFTM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M

open HOLM (FlatCo)

open ORTHM (IsFramem)

/-- the open upper half plane and the positive real axis -/
def Hp (c : ℂ) : Prop := 0 < c.im ∨ (c.im = 0 ∧ 0 < c.re)

section Reg

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "β" => F16.CoxeterMatrix.geometricForm M

include cs in
theorem form_fp (u : B →₀ ℝ) (a : B → ℝ) : β u (∑ j, a j • TWM.fundW M j) = (∑ j, a j * u j) / 2 := by
  rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := ip_omm (cs := cs) u j
  rw [ip_gf] at h
  rw [map_smul, smul_eq_mul]; linear_combination (a j / 2) * h

/-- the point `∑ c_j ω_j` is regular if each `c_j` is in the upper half plane or on the positive axis -/
theorem fp_reg {c : B → ℂ} (h : ∀ j, Hp (c j)) : fp cs c ∈ Reg cs := by
  refine CLSHEET.isreg cs fun u hu => ?_
  unfold fp
  rw [CLSHEET.ro_to, CLSHEET.io_to]
  dsimp only
  rw [form_fp cs, form_fp cs]
  have h0 : ∀ j, 0 ≤ u j := hu.2
  have him : ∀ j, 0 ≤ (c j).im := fun j => by rcases h j with h | h; exacts [h.le, h.1.ge]
  obtain ⟨i, hi⟩ := CLSHEET.root_nz cs hu.1
  have hi' : 0 < u i := lt_of_le_of_ne (h0 i) (Ne.symm hi)
  by_cases h1 : ∃ j, 0 < u j ∧ 0 < (c j).im
  · obtain ⟨j, h2, h3⟩ := h1
    right
    have : 0 < ∑ j, (c j).im * u j := Finset.sum_pos' (fun j _ => mul_nonneg (him j) (h0 j)) ⟨j, Finset.mem_univ j, mul_pos h3 h2⟩
    exact (div_pos this two_pos).ne'
  · push Not at h1
    left
    have h2 : ∀ j, 0 < u j → 0 < (c j).re := fun j hj => by
      rcases h j with h | h
      · exact absurd h (not_lt.2 (h1 j hj))
      · exact h.2
    have : 0 < ∑ j, (c j).re * u j := Finset.sum_pos' (fun j _ => by
      rcases (h0 j).eq_or_lt with h | h
      · rw [← h, mul_zero]
      · exact (mul_pos (h2 j h) h).le) ⟨i, Finset.mem_univ i, mul_pos (h2 i hi') hi'⟩
    exact (div_pos this two_pos).ne'

theorem fp_cont : Continuous (fp cs) := by
  let F : (B → ℂ) →ₗ[ℝ] VC cs := (toVC cs).toLinearMap ∘ₗ LinearMap.prod (∑ j, (Complex.reLm.comp (LinearMap.proj j)).smulRight (TWM.fundW M j)) (∑ j, (Complex.imLm.comp (LinearMap.proj j)).smulRight (TWM.fundW M j))
  have h : fp cs = F := by
    funext c; unfold fp
    show toVC cs _ = toVC cs _
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [LinearMap.sum_apply]
  rw [h]; exact LinearMap.continuous_of_finiteDimensional F

theorem Hp_comb {a b : ℂ} (ha : Hp a) (hb : Hp b) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : 0 < r ∨ 0 < s) : Hp (r * a + s * b) := by
  have e1 : ((r : ℂ) * a + s * b).im = r * a.im + s * b.im := by simp
  have e2 : ((r : ℂ) * a + s * b).re = r * a.re + s * b.re := by simp
  unfold Hp at *
  rw [e1, e2]
  have ha0 : 0 ≤ a.im := by rcases ha with h | h; exacts [h.le, h.1.ge]
  have hb0 : 0 ≤ b.im := by rcases hb with h | h; exacts [h.le, h.1.ge]
  by_cases hp : 0 < r * a.im + s * b.im
  · exact Or.inl hp
  · have h1 : r * a.im = 0 := le_antisymm (by nlinarith [mul_nonneg hr ha0, mul_nonneg hs hb0]) (mul_nonneg hr ha0)
    have h2 : s * b.im = 0 := le_antisymm (by nlinarith [mul_nonneg hr ha0, mul_nonneg hs hb0]) (mul_nonneg hs hb0)
    refine Or.inr ⟨by rw [h1, h2, add_zero], ?_⟩
    have h3 : 0 < r → 0 < r * a.re := fun hr' => by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hr'.ne'
      · rcases ha with h' | h'
        · exact absurd h h'.ne'
        · exact mul_pos hr' h'.2
    have h4 : 0 < s → 0 < s * b.re := fun hr' => by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hr'.ne'
      · rcases hb with h' | h'
        · exact absurd h h'.ne'
        · exact mul_pos hr' h'.2
    rcases hr.eq_or_lt with h5 | h5 <;> rcases hs.eq_or_lt with h6 | h6
    · subst h5 h6; simp at h
    · subst h5; simpa using h4 h6
    · subst h6; simpa using h3 h5
    · exact add_pos (h3 h5) (h4 h6)

theorem zz_Hp (χ : Bicolouring cs) {m : ℕ} {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ m) (hh : 1 ≤ χ.order) : Hp (zz χ m a) := by
  have hh' : (1 : ℝ) ≤ χ.order := by exact_mod_cast hh
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hL : (0 : ℝ) < (m : ℝ) * χ.order + 2 := by positivity
  have h2 : Real.pi * a / ((m : ℝ) * χ.order + 2) < Real.pi := by
    rw [div_lt_iff₀ hL]; exact mul_lt_mul_of_pos_left (by nlinarith) Real.pi_pos
  unfold Hp; rw [zz_re, zz_im]
  rcases h0.eq_or_lt with h | h
  · right; rw [← h]; simp
  · left; exact Real.sin_pos_of_pos_of_lt_pi (by positivity) h2

end Reg

section Path

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {st : B → B} {m : ℕ}

/-- **agreement along a path in one star** (Lemma 1 of the hand proof): `a` runs in the fan with flat coordinates `D (φ(t) v)` at one facet, `b` in the space with the system with the frame values `φ(t) v`; both agree at the start for all `v > 0` -/
theorem path_agree (hM : IsIrreducible M) {G : Reg cs → Orb cs} (hGc : Continuous G) {α γ : ℝ} (hα : α ≤ γ)
    {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {x : B → ℤ × B}
    (hG : ∀ z e : Reg cs, G z = oc cs e → (∃ w, FlatCo cs χ st m C y A x z.1 w) → ∃ g, IsFramem cs χ m g e ∧ ∀ᶠ q : Reg cs × Reg cs in 𝓝 (z, e), G q.1 = oc cs q.2 → ∀ w, FlatCo cs χ st m C y A x q.1.1 w → w = g (vc cs q.2.1))
    {a b : ℝ × (B → ℝ) → Reg cs} (ha : ContinuousOn a (Icc α γ ×ˢ {v | ∀ j, 0 < v j})) (hb : ContinuousOn b (Icc α γ ×ˢ {v | ∀ j, 0 < v j})) (φ : ℝ → B → ℂ) (hφ : ∀ t j, φ t j ≠ 0) (D : (B → ℂ) →ₗ[ℂ] (B → ℂ))
    (h1 : ∀ p ∈ Icc α γ ×ˢ {v : B → ℝ | ∀ j, 0 < v j}, FlatCo cs χ st m C y A x (a p).1 (D fun j => (p.2 j : ℂ) * φ p.1 j))
    (h2 : ∀ p ∈ Icc α γ ×ˢ {v : B → ℝ | ∀ j, 0 < v j}, ∃ g, IsFramem cs χ m g (b p) ∧ ∀ᶠ p' in 𝓝[Icc α γ ×ˢ {v | ∀ j, 0 < v j}] p, g (vc cs (b p').1) = fun j => (p'.2 j : ℂ) * φ p'.1 j)
    (h0 : ∀ v : B → ℝ, (∀ j, 0 < v j) → G (a (α, v)) = oc cs (b (α, v))) : ∀ t ∈ Icc α γ, ∀ v : B → ℝ, (∀ j, 0 < v j) → G (a (t, v)) = oc cs (b (t, v)) := by
  classical
  have hOo : IsOpen {v : B → ℝ | ∀ j, 0 < v j} := by simp only [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have hOc : Convex ℝ {v : B → ℝ | ∀ j, 0 < v j} := fun u hu v hv r s hr hs hrs j => by
    show 0 < r * u j + s * v j
    rcases hr.eq_or_lt with h | h
    · subst h; rw [zero_add] at hrs; subst hrs; simpa using hv j
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hu j)) (mul_nonneg hs (hv j).le)
  set P : Set (ℝ × (B → ℝ)) := Icc α γ ×ˢ {v | ∀ j, 0 < v j} with hP
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  let S : Set P := {p | ∀ᶠ v in 𝓝 p.1.2, G (a (p.1.1, v)) = oc cs (b (p.1.1, v))}
  have hSeq : ∀ p ∈ S, G (a p.1) = oc cs (b p.1) := fun p hp => Eventually.self_of_nhds (p := fun v => G (a (p.1.1, v)) = oc cs (b (p.1.1, v))) hp
  have hEc : IsClosed {p : P | G (a p.1) = oc cs (b p.1)} := isClosed_eq (hGc.comp ha.domRestrict) ((oc_cont cs).comp hb.domRestrict)
  have key : ∀ p₀ : P, p₀ ∈ closure S → S ∈ 𝓝 p₀ := fun p₀ hp₀ => by
    have e0 : G (a p₀.1) = oc cs (b p₀.1) := closure_minimal (show S ⊆ {p : P | G (a p.1) = oc cs (b p.1)} from fun p hp => hSeq p hp) hEc hp₀
    obtain ⟨g, a1, a2⟩ := hG _ _ e0 ⟨_, h1 p₀.1 p₀.2⟩
    obtain ⟨g', a3, a4⟩ := h2 p₀.1 p₀.2
    obtain ⟨L, a5⟩ := frame_lin a1 a3
    obtain ⟨O, hO, hOe⟩ := (HOLREGM.oc_lho hM χ) (b p₀.1)
    have hOe : ∀ y, oc cs y = O y := fun y => congrFun hOe y
    obtain ⟨E, hE, hEg⟩ := frame_chart a1
    have ta : Tendsto a (𝓝[P] p₀.1) (𝓝 (a p₀.1)) := ha p₀.1 p₀.2
    have tb : Tendsto b (𝓝[P] p₀.1) (𝓝 (b p₀.1)) := hb p₀.1 p₀.2
    have tG : Tendsto (fun p => G (a p)) (𝓝[P] p₀.1) (𝓝 (O (b p₀.1))) := by rw [← hOe, ← e0]; exact (hGc.tendsto _).comp ta
    have tk : Tendsto (fun p => O.symm (G (a p))) (𝓝[P] p₀.1) (𝓝 (b p₀.1)) := by
      have := (O.symm.continuousAt (x := O (b p₀.1)) (by exact O.map_source hO)).tendsto
      rw [O.left_inv hO] at this
      exact this.comp tG
    have ev : ∀ᶠ p in 𝓝[P] p₀.1, p ∈ P ∧ g' (vc cs (b p).1) = (fun j => (p.2 j : ℂ) * φ p.1 j) ∧ g (vc cs (b p).1) = L (g' (vc cs (b p).1)) ∧ (G (a p) = oc cs (b p) → D (fun j => (p.2 j : ℂ) * φ p.1 j) = g (vc cs (b p).1)) ∧
        (oc cs (O.symm (G (a p))) = G (a p) ∧ D (fun j => (p.2 j : ℂ) * φ p.1 j) = g (vc cs (O.symm (G (a p))).1)) ∧ b p ∈ E.source ∧ O.symm (G (a p)) ∈ E.source := by
      have t1 : Tendsto (fun p => (a p, b p)) (𝓝[P] p₀.1) (𝓝 (a p₀.1, b p₀.1)) := by rw [nhds_prod_eq]; exact ta.prodMk tb
      have t2 : Tendsto (fun p => (a p, O.symm (G (a p)))) (𝓝[P] p₀.1) (𝓝 (a p₀.1, b p₀.1)) := by rw [nhds_prod_eq]; exact ta.prodMk tk
      filter_upwards [self_mem_nhdsWithin, a4, tb.eventually a5, t1.eventually a2, t2.eventually a2, tG.eventually (O.open_target.mem_nhds (O.map_source hO)), tb.eventually (E.open_source.mem_nhds hE), tk.eventually (E.open_source.mem_nhds hE)] with p b0 b1 b2 b3 b4 b5 b6 b7
      have b8 : oc cs (O.symm (G (a p))) = G (a p) := by rw [hOe]; exact O.right_inv b5
      exact ⟨b0, b1, b2, fun h => b3 h _ (h1 p b0), ⟨b8, b4 b8.symm _ (h1 p b0)⟩, b6, b7⟩
    have hDL : D = L := by
      obtain ⟨N, hN1, hN2, hN3⟩ := mem_nhdsWithin.1 ev
      obtain ⟨p₁, c1, c2⟩ := mem_closure_iff_nhds.1 hp₀ (Subtype.val ⁻¹' N) ((hN1.preimage continuous_subtype_val).mem_nhds hN2)
      have c3 : ∀ᶠ v in 𝓝 p₁.1.2, D (fun j => (v j : ℂ) * φ p₁.1.1 j) = L (fun j => (v j : ℂ) * φ p₁.1.1 j) := by
        have c4 : Tendsto (fun v => (p₁.1.1, v)) (𝓝 p₁.1.2) (𝓝 p₁.1) := by
          have : Continuous fun v : B → ℝ => (p₁.1.1, v) := by fun_prop
          exact this.tendsto p₁.1.2
        filter_upwards [c2, c4.eventually (hN1.mem_nhds c1), hOo.mem_nhds p₁.2.2] with v d1 d2 d3
        obtain ⟨-, d4, d5, d6, -⟩ := hN3 ⟨d2, p₁.2.1, d3⟩
        rw [d6 d1, d5, d4]
      refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
      let N : (B → ℝ) →ₗ[ℝ] (B → ℂ) := (((D - L).restrictScalars ℝ) ∘ₗ LinearMap.pi fun i => (Complex.ofRealCLM.toLinearMap.smulRight (φ p₁.1.1 i)) ∘ₗ LinearMap.proj i)
      have hN : ∀ v, N v = D (fun j => (v j : ℂ) * φ p₁.1.1 j) - L (fun j => (v j : ℂ) * φ p₁.1.1 j) := fun v => rfl
      have hN0 : N = 0 := by
        refine LinearMap.ker_eq_top.1 (Submodule.eq_top_of_nonempty_interior' _ ⟨p₁.1.2, mem_interior_iff_mem_nhds.2 ?_⟩)
        filter_upwards [c3] with v hv
        show N v = 0
        rw [hN, hv, sub_self]
      have c5 := LinearMap.congr_fun hN0 (Pi.single j 1)
      rw [hN] at c5
      have c6 : (fun i => ((Pi.single j (1 : ℝ) : B → ℝ) i : ℂ) * φ p₁.1.1 i) = φ p₁.1.1 j • (Pi.single j (1 : ℂ) : B → ℂ) := by
        funext i; by_cases h : i = j
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      rw [c6, map_smul, map_smul, ← smul_sub] at c5
      exact sub_eq_zero.1 ((smul_eq_zero.1 c5).resolve_left (hφ _ j))
    have fin : ∀ᶠ p in 𝓝[P] p₀.1, G (a p) = oc cs (b p) := by
      filter_upwards [ev] with p ⟨_, d1, d2, _, ⟨d3, d4⟩, d5, d6⟩
      have : O.symm (G (a p)) = b p := E.injOn d6 d5 (by rw [hEg, hEg, ← d4, d2, d1, hDL])
      rw [← d3, this]
    obtain ⟨N, hN1, hN2, hN3⟩ := mem_nhdsWithin.1 fin
    refine mem_of_superset ((hN1.preimage continuous_subtype_val).mem_nhds (show p₀ ∈ _ from hN2)) fun p hp => ?_
    have c4 : Tendsto (fun v => (p.1.1, v)) (𝓝 p.1.2) (𝓝 p.1) := by
      have : Continuous fun v : B → ℝ => (p.1.1, v) := by fun_prop
      exact this.tendsto p.1.2
    show ∀ᶠ v in 𝓝 p.1.2, _
    filter_upwards [c4.eventually (hN1.mem_nhds hp), hOo.mem_nhds p.2.2] with v d1 d2
    exact hN3 ⟨d1, p.2.1, d2⟩
  have hclopen : IsClopen S := by
    refine ⟨?_, isOpen_iff_mem_nhds.2 fun p hp => key p (subset_closure hp)⟩
    exact isClosed_of_closure_subset fun p hp => mem_of_mem_nhds (key p hp)
  have hPc : IsPreconnected P := ((convex_Icc α γ).prod hOc).isPreconnected
  have : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.1 hPc
  intro t ht v hv
  have h3 : S = Set.univ := hclopen.eq_univ ⟨⟨(α, v), ⟨le_rfl, hα⟩, hv⟩, by
    show ∀ᶠ v' in 𝓝 v, _
    filter_upwards [hOo.mem_nhds hv] with v' hv'; exact h0 v' hv'⟩
  exact hSeq ⟨(t, v), ht, hv⟩ (by rw [h3]; trivial)

end Path

end LIFTM

end

section

open Topology Filter Set

namespace LIFTM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M

open HOLM (FlatCo)

open ORTHM (IsFramem)

section Pc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the exponent of the moving rays: from `ζ^m` down (the nodes of colour TRUE move) or from `1` up (the nodes of colour FALSE move) -/
def ex (m : ℕ) (c : Bool) (k : ℕ) : ℝ := if c = true then (m : ℝ) - k else k

/-- the coefficients of the point of the path number `c` in the quarter piece number `k` -/
noncomputable def cz (χ : Bicolouring cs) (m : ℕ) (c : Bool) (k : ℕ) (t : ℝ) (v : B → ℝ) (j : B) : ℂ :=
  if χ.colour j = c then ((v j * Real.cos t : ℝ) : ℂ) * zz χ m (ex m c k) + ((v j * Real.sin t : ℝ) : ℂ) * zz χ m (ex m c (k + 1)) else (v j : ℂ) * zz χ m (if c = true then 0 else m)

/-- `σ_m = iπm/2` -/
noncomputable def sc (m : ℕ) : ℂ := ((((m : ℝ) * Real.pi / 2 : ℝ)) : ℂ) * Complex.I

/-- the factors of the frame values on the path number `c`, turned by the flat angle `u` -/
noncomputable def ph (χ : Bicolouring cs) (m : ℕ) (c : Bool) (u : ℝ) (j : B) : ℂ :=
  if χ.colour j = true then (if c = true then Complex.exp (sc m - (u : ℂ) * Complex.I) else Complex.exp (sc m)) else (if c = true then 1 else Complex.exp ((u : ℂ) * Complex.I))

theorem ph_ne (c : Bool) (u : ℝ) (j : B) : ph χ m c u j ≠ 0 := by unfold ph; split_ifs <;> first | exact Complex.exp_ne_zero _ | exact one_ne_zero

/-- a diagonal map -/
noncomputable def dg (d : B → ℂ) : (B → ℂ) →ₗ[ℂ] (B → ℂ) := LinearMap.pi fun j => d j • LinearMap.proj j

theorem dg_ap (d w : B → ℂ) (j : B) : dg d w j = d j * w j := rfl

theorem ex_cos (t : ℝ) (v : ℝ) : ((v * Real.cos t : ℝ) : ℂ) + ((v * Real.sin t : ℝ) : ℂ) * Complex.I = v * Complex.exp ((t : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]; push_cast; ring

include hM hm hst in
/-- **the flat coordinates on a quarter piece**: one facet, one diagonal map -/
theorem piece_flat (c : Bool) {k : ℕ} (hk : k < m) : ∃ C y f A x, Fct χ st m C y f A ∧ Enu χ st m C x ∧ ∃ D : (B → ℂ) →ₗ[ℂ] (B → ℂ), ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ v : B → ℝ, (∀ j, 0 < v j) →
    FlatCo cs χ st m C y A x (fp cs (cz χ m c k t v)) (D fun j => (v j : ℂ) * ph χ m c (Real.pi * k / 2 + t) j) := by
  have hcs : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ Real.cos t ∧ 0 ≤ Real.sin t := fun t ht => ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩, Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩⟩
  have main : ∀ (p q p' q' : ℕ) (hpq : p + q ≤ m) (hpq' : p' + q' ≤ m) (h1 : p' = p ∨ p = p' + 1) (h2 : q' = q ∨ q' = q + 1) (h3 : p + q' ≤ m) (d : B → ℂ) (lam mu : ℝ → (B → ℝ) → B → ℝ),
      (∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ v : B → ℝ, (∀ j, 0 < v j) → (∀ j, 0 ≤ lam t v j) ∧ (∀ j, 0 ≤ mu t v j) ∧
        (∀ j, cz χ m c k t v j = lam t v j * zz χ m (ea χ m p q j) + mu t v j * zz χ m (ea χ m p' q' j + 1)) ∧
        ∀ j, (lam t v j : ℂ) + (((-1 : ℝ) ^ (nst χ p' q' j + nst χ p q j) * mu t v j : ℝ) : ℂ) * Complex.I = d j * ((v j : ℂ) * ph χ m c (Real.pi * k / 2 + t) j)) →
      ∃ C y f A x, Fct χ st m C y f A ∧ Enu χ st m C x ∧ ∃ D : (B → ℂ) →ₗ[ℂ] (B → ℂ), ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ v : B → ℝ, (∀ j, 0 < v j) →
        FlatCo cs χ st m C y A x (fp cs (cz χ m c k t v)) (D fun j => (v j : ℂ) * ph χ m c (Real.pi * k / 2 + t) j) := by
    intro p q p' q' hpq hpq' h1 h2 h3 d lam mu H
    obtain ⟨y, f, hA, hy⟩ := pF_ex hM χ hm hst hpq
    refine ⟨_, y, f, _, _, hA, pf_enu hM χ hst hpq, dg d, fun t ht v hv => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := H t ht v hv
    have h := pf_flat hM χ hm hst hpq hpq' h1 h2 h3 hA hy a1 a2
    rw [show cz χ m c k t v = fun j => (lam t v j : ℂ) * zz χ m (ea χ m p q j) + mu t v j * zz χ m (ea χ m p' q' j + 1) from funext a3]
    rw [show dg d (fun j => (v j : ℂ) * ph χ m c (Real.pi * k / 2 + t) j) = CLHALF.cx (lam t v) fun j => (-1 : ℝ) ^ (nst χ p' q' j + nst χ p q j) * mu t v j from funext fun j => by
      rw [dg_ap, ← a4 j]; rfl]
    exact h
  have sgn1 : ∀ n : ℕ, (-1 : ℝ) ^ (n + n) = 1 := fun n => Even.neg_one_pow ⟨n, rfl⟩
  have sgn2 : ∀ n : ℕ, (-1 : ℝ) ^ (n + 1 + n) = -1 := fun n => Odd.neg_one_pow ⟨n, by ring⟩
  have sgn3 : ∀ n : ℕ, (-1 : ℝ) ^ (n + (n + 1)) = -1 := fun n => Odd.neg_one_pow ⟨n, by ring⟩
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩ <;> cases c
  ·
    refine main q 0 q 0 (by omega) (by omega) (Or.inl rfl) (Or.inl rfl) (by omega) (fun j => if χ.colour j = true then Complex.exp (-sc m) else Complex.exp (-((Real.pi * q : ℝ) : ℂ) * Complex.I))
      (fun t v j => if χ.colour j = true then v j else v j * Real.cos t) (fun t v j => if χ.colour j = true then 0 else v j * Real.sin t) fun t ht v hv => ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · split_ifs; exacts [(hv j).le, mul_nonneg (hv j).le (hcs t ht).1]
    · split_ifs; exacts [le_rfl, mul_nonneg (hv j).le (hcs t ht).2]
    · unfold cz ea ex; by_cases h : χ.colour j = true
      · simp [h]
      · have h' : χ.colour j = false := by simpa using h
        simp [h']
    · unfold ph nst; by_cases h : χ.colour j = true
      · simp only [h, ite_true, Bool.false_eq_true, ite_false]
        rw [mul_left_comm, ← Complex.exp_add]; simp
      · simp only [h, Bool.false_eq_true, ite_false]
        rw [sgn1, one_mul, ex_cos, mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
  ·
    refine main 0 q 0 (q + 1) (by omega) (by omega) (Or.inl rfl) (Or.inr rfl) (by omega) (fun j => if χ.colour j = true then Complex.exp (((Real.pi * q : ℝ) : ℂ) * Complex.I - sc m) else 1)
      (fun t v j => if χ.colour j = true then v j * Real.cos t else v j) (fun t v j => if χ.colour j = true then v j * Real.sin t else 0) fun t ht v hv => ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · split_ifs; exacts [mul_nonneg (hv j).le (hcs t ht).1, (hv j).le]
    · split_ifs; exacts [mul_nonneg (hv j).le (hcs t ht).2, le_rfl]
    · unfold cz ea ex; by_cases h : χ.colour j = true
      · simp only [h, ite_true]; congr 3 <;> push_cast <;> ring
      · have h' : χ.colour j = false := by simpa using h
        simp [h']
    · unfold ph nst; by_cases h : χ.colour j = true
      · simp only [h, ite_true]
        rw [sgn2, show ((v j * Real.cos t : ℝ) : ℂ) + ((-1 * (v j * Real.sin t) : ℝ) : ℂ) * Complex.I = ((v j * Real.cos (-t) : ℝ) : ℂ) + ((v j * Real.sin (-t) : ℝ) : ℂ) * Complex.I by rw [Real.cos_neg, Real.sin_neg]; push_cast; ring]
        rw [ex_cos, mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
      · simp only [h, Bool.false_eq_true, ite_false, ite_true]; simp
  ·
    refine main (q + 1) 0 q 0 (by omega) (by omega) (Or.inr rfl) (Or.inl rfl) (by omega) (fun j => if χ.colour j = true then Complex.exp (-sc m) else Complex.exp (-((Real.pi * (q + 1) : ℝ) : ℂ) * Complex.I))
      (fun t v j => if χ.colour j = true then v j else v j * Real.sin t) (fun t v j => if χ.colour j = true then 0 else v j * Real.cos t) fun t ht v hv => ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · split_ifs; exacts [(hv j).le, mul_nonneg (hv j).le (hcs t ht).2]
    · split_ifs; exacts [le_rfl, mul_nonneg (hv j).le (hcs t ht).1]
    · unfold cz ea ex; by_cases h : χ.colour j = true
      · simp [h]
      · have h' : χ.colour j = false := by simpa using h
        simp only [h', Bool.false_eq_true, ite_false, ite_true]
        rw [add_comm]; congr 3 <;> push_cast <;> ring
    · unfold ph nst; by_cases h : χ.colour j = true
      · simp only [h, ite_true, Bool.false_eq_true, ite_false]
        rw [mul_left_comm, ← Complex.exp_add]; simp
      · simp only [h, Bool.false_eq_true, ite_false]
        rw [sgn3, show ((v j * Real.sin t : ℝ) : ℂ) + ((-1 * (v j * Real.cos t) : ℝ) : ℂ) * Complex.I = ((v j * Real.cos (t - Real.pi / 2) : ℝ) : ℂ) + ((v j * Real.sin (t - Real.pi / 2) : ℝ) : ℂ) * Complex.I by rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; push_cast; ring]
        rw [ex_cos, mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
  ·
    refine main 0 (q + 1) 0 (q + 1) (by omega) (by omega) (Or.inl rfl) (Or.inl rfl) (by omega) (fun j => if χ.colour j = true then Complex.exp (((Real.pi * (q + 1) : ℝ) : ℂ) * Complex.I - sc m) else 1)
      (fun t v j => if χ.colour j = true then v j * Real.sin t else v j) (fun t v j => if χ.colour j = true then v j * Real.cos t else 0) fun t ht v hv => ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · split_ifs; exacts [mul_nonneg (hv j).le (hcs t ht).2, (hv j).le]
    · split_ifs; exacts [mul_nonneg (hv j).le (hcs t ht).1, le_rfl]
    · unfold cz ea ex; by_cases h : χ.colour j = true
      · simp only [h, ite_true]; rw [add_comm]; congr 3 <;> push_cast <;> ring
      · have h' : χ.colour j = false := by simpa using h
        simp [h']
    · unfold ph nst; by_cases h : χ.colour j = true
      · simp only [h, ite_true]
        rw [sgn1, one_mul, show ((v j * Real.sin t : ℝ) : ℂ) + ((v j * Real.cos t : ℝ) : ℂ) * Complex.I = ((v j * Real.cos (Real.pi / 2 - t) : ℝ) : ℂ) + ((v j * Real.sin (Real.pi / 2 - t) : ℝ) : ℂ) * Complex.I by rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]]
        rw [ex_cos, mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
      · simp only [h, Bool.false_eq_true, ite_false, ite_true]; simp

include hM in
/-- the points of the path are regular -/
theorem cz_reg (hh : 1 ≤ χ.order) (c : Bool) {k : ℕ} (hk : k < m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (Real.pi / 2)) {v : B → ℝ} (hv : ∀ j, 0 < v j) : fp cs (cz χ m c k t v) ∈ Reg cs := by
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have h2 : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
  have h3 : 0 < Real.cos t ∨ 0 < Real.sin t := by
    by_contra h; push Not at h
    have a := le_antisymm h.1 h1
    have b := le_antisymm h.2 h2
    have := Real.sin_sq_add_cos_sq t
    rw [a, b] at this; norm_num at this
  refine fp_reg cs fun j => ?_
  unfold cz; split_ifs with h h'
  · refine Hp_comb (zz_Hp cs χ ?_ ?_ hh) (zz_Hp cs χ ?_ ?_ hh) (mul_nonneg (hv j).le h1) (mul_nonneg (hv j).le h2) (h3.imp (mul_pos (hv j)) (mul_pos (hv j))) <;> unfold ex <;> split_ifs <;> push_cast <;> linarith
  · have := Hp_comb (zz_Hp cs χ (m := m) (a := 0) le_rfl (Nat.cast_nonneg m) hh) (zz_Hp cs χ (m := m) (a := 0) le_rfl (Nat.cast_nonneg m) hh) (hv j).le le_rfl (Or.inl (hv j))
    simpa using this
  · have := Hp_comb (zz_Hp cs χ (m := m) (a := m) (Nat.cast_nonneg m) le_rfl hh) (zz_Hp cs χ (m := m) (a := m) (Nat.cast_nonneg m) le_rfl hh) (hv j).le le_rfl (Or.inl (hv j))
    simpa using this

theorem cz_cont (c : Bool) (k : ℕ) : Continuous fun p : ℝ × (B → ℝ) => cz χ m c k p.1 p.2 := by
  refine continuous_pi fun j => ?_
  unfold cz; split_ifs <;> fun_prop

/-- the pieces fit -/
theorem cz_next (c : Bool) (k : ℕ) (v : B → ℝ) : cz χ m c k (Real.pi / 2) v = cz χ m c (k + 1) 0 v := by
  funext j; unfold cz; split_ifs <;> simp

/-- the start: the point with the flat coordinates `v` in the star of the first facet -/
theorem cz_start (v : B → ℝ) (j : B) (c : Bool) : cz χ m c 0 0 v j = (v j : ℂ) * zz χ m (if χ.colour j = true then m else 0) := by
  unfold cz ex; cases c <;> cases h : χ.colour j <;> simp

theorem zz_zero : zz χ m 0 = 1 := by unfold zz; simp

/-- the end -/
theorem cz_end (v : B → ℝ) (j : B) (c : Bool) : cz χ m c m 0 v j = (v j : ℂ) * zz χ m (if c = true then 0 else m) := by
  unfold cz ex; cases c <;> cases h : χ.colour j <;> simp

end Pc

end LIFTM

end

section

open Topology Filter Set

namespace LIFTM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M

open HOLM (FlatCo)

open ORTHM (IsFramem)

open ODDPLAN (IsLiftOn FamS Orth Strip IsCov centre)

open GLUEM (mr lamm)

section Wk

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open Classical in
/-- the point `∑ c_j ω_j` of the fan as a regular point (with a dummy value `r₀` on the mirrors) -/
noncomputable def fpr (cs : CoxeterSystem M W) (r₀ : Reg cs) (c : B → ℂ) : Reg cs := if h : fp cs c ∈ Reg cs then ⟨fp cs c, h⟩ else r₀

theorem fpr_val {r₀ : Reg cs} {c : B → ℂ} (h : fp cs c ∈ Reg cs) : (fpr cs r₀ c).1 = fp cs c := by unfold fpr; rw [dite_eq_left h]

theorem fpr_cont {r₀ : Reg cs} : ContinuousOn (fpr cs r₀) {c | fp cs c ∈ Reg cs} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_induced_rng.2 ?_
  exact ((fp_cont cs).comp continuous_subtype_val).congr fun c => (fpr_val c.2).symm

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the path in the space with the system: `x(v, σ_m - iu)`, for the path FALSE turned by the scalar that keeps the values at the nodes of colour TRUE -/
noncomputable def bb (χ : Bicolouring cs) (m : ℕ) (x : (B → ℝ) × ℂ → Reg cs) (c : Bool) (p : ℝ × (B → ℝ)) : Reg cs :=
  if c = true then x (p.2, sc m - (p.1 : ℂ) * Complex.I) else mr cs (lamm χ m * ((p.1 : ℂ) * Complex.I)) (x (p.2, sc m - (p.1 : ℂ) * Complex.I))

theorem centre_sc : centre m m = sc m := by unfold centre sc; congr 2; ring

theorem in_strip {u : ℝ} (h : u ∈ Icc (0 : ℝ) (m * Real.pi / 2)) : sc m - (u : ℂ) * Complex.I ∈ Strip m := by
  unfold Strip sc
  rw [Set.mem_ofPred_eq]
  have e : (((((m : ℝ) * Real.pi / 2 : ℝ)) : ℂ) * Complex.I - (u : ℂ) * Complex.I).im = (m : ℝ) * Real.pi / 2 - u := by simp
  rw [e, abs_lt]
  constructor <;> nlinarith [h.1, h.2, Real.pi_pos]

variable {x : (B → ℝ) × ℂ → Reg cs} (hx : IsLiftOn cs χ m (FamS χ) (Orth B ×ˢ Strip m) x)

theorem orth_open : IsOpen (Orth B) := by
  unfold Orth; simp only [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)

theorem strip_open : IsOpen (Strip m) := isOpen_lt (Complex.continuous_im.abs) continuous_const

include hx in
theorem x_at {v : B → ℝ} {s : ℂ} (hv : v ∈ Orth B) (hs : s ∈ Strip m) : ContinuousAt x (v, s) := hx.1.continuousAt ((orth_open.prod strip_open).mem_nhds ⟨hv, hs⟩)

include hx in
theorem bb_cont (c : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (m * Real.pi / 2)) {v : B → ℝ} (hv : v ∈ Orth B) : ContinuousAt (bb χ m x c) (u, v) := by
  have h1 : ContinuousAt (fun p : ℝ × (B → ℝ) => x (p.2, sc m - (p.1 : ℂ) * Complex.I)) (u, v) :=
    ContinuousAt.comp (f := fun p : ℝ × (B → ℝ) => (p.2, sc m - (p.1 : ℂ) * Complex.I)) (g := x) (x_at χ hx hv (in_strip hu)) (by fun_prop)
  unfold bb
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    have h2 : ContinuousAt (fun p : ℝ × (B → ℝ) => ((lamm χ m * ((p.1 : ℂ) * Complex.I) : ℂ), x (p.2, sc m - (p.1 : ℂ) * Complex.I))) (u, v) := ContinuousAt.prodMk (by fun_prop) h1
    exact ContinuousAt.comp (g := fun q : ℂ × Reg cs => mr cs q.1 q.2) (GLUEM.mr_cont).continuousAt h2
  · simpa using h1

include hx in
/-- the frames along the path -/
theorem bb_fr (c : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (m * Real.pi / 2)) {v : B → ℝ} (hv : v ∈ Orth B) :
    ∃ g, IsFramem cs χ m g (bb χ m x c (u, v)) ∧ ∀ᶠ p in 𝓝 (u, v), g (vc cs (bb χ m x c p).1) = fun j => (p.2 j : ℂ) * ph χ m c p.1 j := by
  obtain ⟨g, h1, h2⟩ := hx.2 (v, sc m - (u : ℂ) * Complex.I) ⟨hv, in_strip hu⟩
  have t1 : Tendsto (fun p : ℝ × (B → ℝ) => (p.2, sc m - (p.1 : ℂ) * Complex.I)) (𝓝 (u, v)) (𝓝 (v, sc m - (u : ℂ) * Complex.I)) := by
    have : Continuous fun p : ℝ × (B → ℝ) => (p.2, sc m - (p.1 : ℂ) * Complex.I) := by fun_prop
    exact this.tendsto (u, v)
  have h3 := t1.eventually h2
  cases c
  ·
    let L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp ((u : ℂ) * Complex.I)) (Complex.exp_ne_zero _)
    have e1 : vc cs (x (v, sc m - (u : ℂ) * Complex.I)).1 = Complex.exp (-(lamm χ m * ((u : ℂ) * Complex.I))) • vc cs (bb χ m x false (u, v)).1 := by
      show _ = _ • vc cs (mr cs _ _).1
      rw [GLUEM.vc_mr, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
    refine ⟨_, GLUEM.frame_scale e1 h1 L, ?_⟩
    have t2 : Tendsto (fun p : ℝ × (B → ℝ) => (p.1 - u, vc cs (x (p.2, sc m - (p.1 : ℂ) * Complex.I)).1)) (𝓝 (u, v)) (𝓝 ((0 : ℝ), vc cs (x (v, sc m - (u : ℂ) * Complex.I)).1)) := by
      rw [nhds_prod_eq (x := (0 : ℝ))]
      refine Tendsto.prodMk ?_ ?_
      · have : Continuous fun p : ℝ × (B → ℝ) => p.1 - u := by fun_prop
        have h := this.tendsto (u, v)
        simpa using h
      · have h4 : ContinuousAt x (v, sc m - (u : ℂ) * Complex.I) := x_at χ hx hv (in_strip hu)
        exact ((CLMAXI.rv_emb (cs := cs)).continuous.tendsto _).comp (h4.tendsto.comp t1)
    filter_upwards [h3, t2.eventually (GLUEM.eulerU h1.1)] with p c1 c2
    show Complex.exp ((u : ℂ) * Complex.I) • g (Complex.exp (-(lamm χ m * ((u : ℂ) * Complex.I))) • vc cs (mr cs (lamm χ m * ((p.1 : ℂ) * Complex.I)) (x (p.2, sc m - (p.1 : ℂ) * Complex.I))).1) = _
    rw [GLUEM.vc_mr, smul_smul, ← Complex.exp_add]
    have e2 : -(lamm χ m * ((u : ℂ) * Complex.I)) + lamm χ m * ((p.1 : ℂ) * Complex.I) = lamm χ m * (((p.1 - u : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [e2]
    rw [c2, c1, smul_smul, ← Complex.exp_add]
    funext j
    show _ * FamS χ _ j = _
    unfold FamS ph
    have e3 : (u : ℂ) * Complex.I + ((p.1 - u : ℝ) : ℂ) * Complex.I = (p.1 : ℂ) * Complex.I := by push_cast; ring
    rw [e3]
    by_cases h : χ.colour j = true
    · simp only [h, ite_true, Bool.false_eq_true, ite_false]
      rw [← mul_assoc, ← Complex.exp_add]
      rw [show (p.1 : ℂ) * Complex.I + (sc m - (p.1 : ℂ) * Complex.I) = sc m by ring, mul_comm]
    · simp only [h, Bool.false_eq_true, ite_false]; rw [mul_comm]
  · refine ⟨g, by simpa [bb] using h1, ?_⟩
    filter_upwards [h3] with p c1
    show g (vc cs (x (p.2, sc m - (p.1 : ℂ) * Complex.I)).1) = _
    rw [c1]; funext j
    unfold FamS ph
    by_cases h : χ.colour j = true
    · simp only [h, ite_true]; rw [mul_comm]
    · simp only [h, Bool.false_eq_true, ite_false, ite_true, mul_one]

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {T : Set (TUBE.Vx B) → (TUBE.Vx B → ℂ) → Orb cs} {G : Reg cs → Orb cs}

include hM hm hst hx in
/-- **`G` on the two paths** (step 3 of the hand proof) -/
theorem walk (hG : IsCov cs χ st m R T G) (hh : 1 ≤ χ.order) (r₀ : Reg cs) (c : Bool) (h0 : ∀ v ∈ Orth B, G (fpr cs r₀ (cz χ m c 0 0 v)) = oc cs (bb χ m x c (0, v))) :
    ∀ k < m, ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ v ∈ Orth B, G (fpr cs r₀ (cz χ m c k t v)) = oc cs (bb χ m x c (Real.pi * k / 2 + t, v)) := by
  have hpi := Real.pi_pos
  have step : ∀ k < m, (∀ v ∈ Orth B, G (fpr cs r₀ (cz χ m c k 0 v)) = oc cs (bb χ m x c (Real.pi * k / 2, v))) →
      ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ v ∈ Orth B, G (fpr cs r₀ (cz χ m c k t v)) = oc cs (bb χ m x c (Real.pi * k / 2 + t, v)) := by
    intro k hk hs
    obtain ⟨C, y, f, A, l, hA, hl, D, hD⟩ := piece_flat hM χ hm hst c hk
    have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hin : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), Real.pi * k / 2 + t ∈ Icc (0 : ℝ) (m * Real.pi / 2) := fun t ht => ⟨by have := ht.1; positivity, by nlinarith [ht.2]⟩
    have hsh : ∀ p : ℝ × (B → ℝ), Tendsto (fun p : ℝ × (B → ℝ) => (Real.pi * k / 2 + p.1, p.2)) (𝓝 p) (𝓝 (Real.pi * k / 2 + p.1, p.2)) := fun p => by
      have : Continuous fun p : ℝ × (B → ℝ) => (Real.pi * k / 2 + p.1, p.2) := by fun_prop
      exact this.tendsto p
    exact path_agree (χ := χ) (st := st) (m := m) hM hG.cov.continuous (α := 0) (γ := Real.pi / 2) (by positivity) (C := C) (y := y) (A := A) (x := l)
      (fun z e he hw => by
        obtain ⟨g, a1, -, a3⟩ := hG.flat z e he C y f A l hA hl hw
        exact ⟨g, a1, a3⟩)
      (a := fun p => fpr cs r₀ (cz χ m c k p.1 p.2)) (b := fun p => bb χ m x c (Real.pi * k / 2 + p.1, p.2))
      (fpr_cont.comp (cz_cont χ c k).continuousOn fun p hp => cz_reg hM χ hh c hk hp.1 hp.2)
      (fun p hp => (ContinuousAt.comp (g := bb χ m x c) (f := fun p : ℝ × (B → ℝ) => (Real.pi * k / 2 + p.1, p.2)) (bb_cont χ hx c (hin p.1 hp.1) hp.2) (hsh p)).continuousWithinAt)
      (fun t => ph χ m c (Real.pi * k / 2 + t)) (fun t j => ph_ne χ c _ j) D
      (fun p hp => by rw [fpr_val (cz_reg hM χ hh c hk hp.1 hp.2)]; exact hD p.1 hp.1 p.2 hp.2)
      (fun p hp => by
        obtain ⟨g, a1, a2⟩ := bb_fr χ hx c (hin p.1 hp.1) hp.2
        exact ⟨g, a1, ((hsh p).eventually a2).filter_mono nhdsWithin_le_nhds⟩)
      (fun v hv => by dsimp only; rw [add_zero]; exact hs v hv)
  have all : ∀ k < m, ∀ v ∈ Orth B, G (fpr cs r₀ (cz χ m c k 0 v)) = oc cs (bb χ m x c (Real.pi * k / 2, v)) := by
    intro k
    induction k with
    | zero => intro _ v hv; rw [h0 v hv]; simp
    | succ n ih =>
      intro hn v hv
      have h := step n (by omega) (ih (by omega)) (Real.pi / 2) ⟨by positivity, le_rfl⟩ v hv
      rw [cz_next] at h; rw [h]; congr 3; push_cast; ring
  exact fun k hk => step k hk (all k hk)

end Wk

end LIFTM

end

section

open Topology Filter Set

namespace LIFTM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS

open HOLM (FlatCo)

open ORTHM (IsFramem)

open TUBE (Vx Lab Same)

open PERC (Joint)

open ODDPLAN (IsBelts VChart IsCov vray)

section Lb

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
/-- values at a list of the labels extend to a function of the labels -/
theorem lab_of {C : Set (ℤ × B)} (hC : IsCl χ st m C) {x : B → ℤ × B} (hx : Enu χ st m C x) (w : B → ℂ) : ∃ p, Lab χ st m C p ∧ (∀ i, p (x i) = w i) ∧ ∀ a ∈ C, ∃ i, p a = w i := by
  classical
  let p : ℤ × B → ℂ := fun a => if h : ∃ i, SL χ st m (x i) a then w h.choose else 0
  have key : ∀ a ∈ C, ∀ i, SL χ st m (x i) a → p a = w i := fun a ha i hi => by
    have h : ∃ i, SL χ st m (x i) a := ⟨i, hi⟩
    show (if h : ∃ i, SL χ st m (x i) a then w h.choose else 0) = _
    rw [dite_eq_left h]
    exact congrArg w ((hx.2 a ha).unique h.choose_spec hi)
  refine ⟨p, fun a ha => ?_, fun i => key _ (hx.1 i) i (SL_refl χ _), fun a ha => ?_⟩
  · obtain ⟨i, hi, -⟩ := hx.2 a ha
    rw [key a ha i hi, key _ (hC.1.sh a ha 1) i (SL_trans hM χ hst hi ⟨1, rfl⟩)]
  · obtain ⟨i, hi, -⟩ := hx.2 a ha; exact ⟨i, key a ha i hi⟩

variable (hm2 : 2 ≤ m)

include hM hst hm2 in
/-- the open star is open -/
theorem star_near {C : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} {A0 : Set Cl} {x : B → ℤ × B} (hA : Fct χ st m C y f A0) (hx : Enu χ st m C x) {z : VC cs} {w : B → ℂ} (h : FlatCo cs χ st m C y A0 x z w) (hw : ∀ i, 0 < (w i).re) :
    ∀ᶠ z' in 𝓝 z, ∃ w', FlatCo cs χ st m C y A0 x z' w' ∧ ∀ i, 0 < (w' i).re := by
  classical
  obtain ⟨A, rfl⟩ : ∃ A : Finset Cl, (A : Set Cl) = A0 := ⟨(A_fin hM χ hst hA).toFinset, by simp⟩
  obtain ⟨a1, -, a3, -⟩ := ODDJOIN.cov_tube hM χ hm2 hst hA hx h hw
  obtain ⟨c1, -⟩ := crd_all hM χ hm2 hst
  have hm : 1 ≤ m := by omega
  have h1 : ∀ᶠ z' in 𝓝 z, ∀ a : A, 0 < psiV χ st m ((toVC cs).symm z') a := eventually_all.2 fun a =>
    ((c1 a).comp (GLUEM.symm_cont (cs := cs))).continuousAt.eventually (lt_mem_nhds (a3 a a.2))
  filter_upwards [at_near hM χ hm2 hst z, h1] with z' b1 b2
  obtain ⟨A1, A1', b3⟩ := (MP hM χ hm2 hst).at_ex ((toVC cs).symm z')
  have b4 := b1 A1 A1' b3
  have e : A = A1 := by
    obtain ⟨C1, y1, f1, hA1⟩ := fcs_ex hM χ hm hst (b3.1.1 : (A1 : Set Cl) ∈ Fcs χ st m)
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [A_card hM χ hm hst hA, A_card hM χ hm hst hA1])
    by_contra hn
    exact (a3 a ha).ne' (b4.2.1 a hn)
  subst e
  obtain ⟨w', hw'⟩ := flat_at hM χ hm2 hst b3 hA hx
  refine ⟨w', hw', fun i => ?_⟩
  obtain ⟨A2, c2, c3⟩ := HOLREGM.flat_qt hM χ hm2 hst hA hx hw'
  have hi : cl χ st m (x i) (y (x i)) ∈ A := Finset.mem_coe.1 ((hA.vec _).2 ⟨x i, hx.1 i, rfl⟩)
  rw [c3 i, show (QU χ st m A ((toVC cs).symm z') (cl χ st m (x i) (y (x i)))).re = _ from COVERTUBEM.QT_re hM χ hm2 hst A _ ⟨_, hi⟩]
  exact b2 ⟨_, hi⟩

end Lb

section Vc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {T : Set (Vx B) → (Vx B → ℂ) → Orb cs} {G : Reg cs → Orb cs}

/-- `G = [Θ]` at `e` -/
def EqAt (G : Reg cs → Orb cs) (Θ : VC cs → VC cs) (e : VC cs) : Prop := ∀ (h : e ∈ Reg cs) (h' : Θ e ∈ Reg cs), G ⟨e, h⟩ = oc cs ⟨Θ e, h'⟩

/-- a property of the regular points near `e` as a property of the points near `e` -/
theorem ev_reg {e : Reg cs} {P : Reg cs → Prop} (h : ∀ᶠ y in 𝓝 e, P y) : ∀ᶠ a in 𝓝 e.1, ∀ ha : a ∈ Reg cs, P ⟨a, ha⟩ := by
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  exact h.mono fun a ha h' => ha ⟨a, h'⟩ rfl

include hM hst hm2 in
/-- **equality of `G` and `[Θ]` is closed** (step 2 of the hand proof, the part at points where stars meet) -/
theorem eq_closed {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} (hΘ : VChart cs χ st m R Hb v Θ) (hG : IsCov cs χ st m R T G) {z₀ : VC cs} (hz : z₀ ∈ Θ.source) (hr : z₀ ∈ Reg cs)
    (hcl : ∃ᶠ e in 𝓝 z₀, ∀ᶠ e' in 𝓝 e, EqAt G Θ e') : ∀ᶠ e in 𝓝 z₀, EqAt G Θ e := by
  classical
  have hm : 1 ≤ m := by omega
  have hRo : IsOpen (Reg cs) := CLFOLDOPP.isOpen_reg cs
  have hr' : Θ z₀ ∈ Reg cs := (hΘ.reg _ hz).2 hr
  let e₀ : Reg cs := ⟨Θ z₀, hr'⟩
  let ζ : Reg cs → Reg cs := fun y => if h : Θ.symm y.1 ∈ Reg cs then ⟨Θ.symm y.1, h⟩ else y
  have z1 : ∀ y : Reg cs, y.1 ∈ Θ.target → (ζ y).1 = Θ.symm y.1 := fun y hy => by
    have h1 : Θ.symm y.1 ∈ Reg cs := (hΘ.reg _ (Θ.map_target hy)).1 (by rw [Θ.right_inv hy]; exact y.2)
    show (if h : Θ.symm y.1 ∈ Reg cs then (⟨Θ.symm y.1, h⟩ : Reg cs) else y).1 = _
    rw [dite_eq_left h1]
  have z2 : ζ e₀ = ⟨z₀, hr⟩ := Subtype.ext (by rw [z1 e₀ (Θ.map_source hz)]; exact Θ.left_inv hz)
  have hTo : ∀ᶠ y : Reg cs in 𝓝 e₀, y.1 ∈ Θ.target := continuous_subtype_val.continuousAt.eventually (Θ.open_target.mem_nhds (Θ.map_source hz))
  have hζ : ∀ᶠ y in 𝓝 e₀, ContinuousAt ζ y := by
    filter_upwards [hTo.eventually_nhds] with y hy
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have h1 : ContinuousAt (fun y : Reg cs => Θ.symm y.1) y := ContinuousAt.comp (g := Θ.symm) (Θ.symm.continuousAt hy.self_of_nhds) continuous_subtype_val.continuousAt
    exact h1.congr (hy.mono fun y' hy' => (z1 y' hy').symm)
  have hζt : Tendsto ζ (𝓝 e₀) (𝓝 (⟨z₀, hr⟩ : Reg cs)) := by have := hζ.self_of_nhds.tendsto; rwa [z2] at this
  have fr : ∀ O ∈ 𝓝 e₀, ∃ y ∈ O, ∀ᶠ y' in 𝓝 y, G (ζ y') = oc cs y' := fun O hO => by
    have a1 : ∀ᶠ a in 𝓝 z₀, ∀ ha : Θ a ∈ Reg cs, (⟨Θ a, ha⟩ : Reg cs) ∈ O := (Θ.continuousAt hz).eventually (ev_reg hO)
    obtain ⟨a, b1, b2, b3, b4⟩ := (hcl.and_eventually (a1.and (Filter.Eventually.and (Θ.open_source.mem_nhds hz) (hRo.mem_nhds hr)))).exists
    have b5 : Θ a ∈ Reg cs := (hΘ.reg _ b3).2 b4
    refine ⟨⟨Θ a, b5⟩, b2 b5, ?_⟩
    have b6 : Tendsto (fun y : Reg cs => Θ.symm y.1) (𝓝 ⟨Θ a, b5⟩) (𝓝 a) := by
      have := (Θ.symm.continuousAt (x := Θ a) (Θ.map_source b3)).tendsto
      rw [Θ.left_inv b3] at this
      exact this.comp continuous_subtype_val.continuousAt
    filter_upwards [b6.eventually b1, continuous_subtype_val.continuousAt.eventually (Θ.open_target.mem_nhds (Θ.map_source b3))] with y c1 c2
    have c3 := z1 y c2
    have c4 : Θ (Θ.symm y.1) = y.1 := Θ.right_inv c2
    have c5 := c1 (c3 ▸ (ζ y).2) (by rw [c4]; exact y.2)
    rw [show ζ y = ⟨Θ.symm y.1, c3 ▸ (ζ y).2⟩ from Subtype.ext c3, c5]
    congr 1; exact Subtype.ext c4
  have hGc := hG.cov.continuous
  have h0 : G (ζ e₀) = oc cs e₀ := by
    have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
    refine tendsto_nhds_unique_of_frequently_eq (hGc.continuousAt.comp hζ.self_of_nhds).tendsto (oc_cont cs).continuousAt.tendsto ?_
    refine frequently_iff.2 fun {O} hO => ?_
    obtain ⟨y, b1, b2⟩ := fr O hO
    exact ⟨y, b1, b2.self_of_nhds⟩
  let I := {p : Finset (Set ((ℤ × B) × (B →₀ ℝ))) × Finset (Set ((ℤ × B) × (B →₀ ℝ))) // p ∈ (MP hM χ hm2 hst).F ×ˢ (MP hM χ hm2 hst).F ∧ (MP hM χ hm2 hst).At ((toVC cs).symm z₀) p.1 p.2}
  have : Finite I := (((MP hM χ hm2 hst).F ×ˢ (MP hM χ hm2 hst).F).finite_toSet.subset (fun p (hp : p ∈ {p | p ∈ (MP hM χ hm2 hst).F ×ˢ (MP hM χ hm2 hst).F ∧ (MP hM χ hm2 hst).At ((toVC cs).symm z₀) p.1 p.2}) => hp.1)).to_subtype
  have : Fintype I := Fintype.ofFinite I
  have fl : ∀ i : I, ∃ C y f x, Fct χ st m C y f (i.1.1 : Set _) ∧ Enu χ st m C x := fun i => by
    obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst (i.2.2.1.1 : (i.1.1 : Set _) ∈ Fcs χ st m)
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hA.clu
    exact ⟨C, y, f, x, hA, hx⟩
  have hG0 : G ⟨z₀, hr⟩ = oc cs e₀ := by rw [← z2]; exact h0
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, IsFramem cs χ m g₀ e₀ := by
    obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex ((toVC cs).symm z₀)
    obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst (h.1.1 : (A : Set _) ∈ Fcs χ st m)
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hA.clu
    obtain ⟨g, h1, -⟩ := hΘ.flat z₀ hz hr' C y f _ x hA hx (flat_at hM χ hm2 hst h hA hx)
    exact ⟨g, h1⟩
  have fin := loc_agree (χ := χ) (m := m) hM hGc hζ h0 hg₀ (I := I) (fun i y => (MP hM χ hm2 hst).At ((toVC cs).symm y.1) i.1.1 i.1.2)
    (by
      filter_upwards [hζt.eventually (continuous_subtype_val.continuousAt.eventually (at_near hM χ hm2 hst z₀))] with y hy
      obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex ((toVC cs).symm (ζ y).1)
      exact ⟨⟨(A, A'), Finset.mem_product.2 ((MP hM χ hm2 hst).lkF h.1), hy A A' h⟩, h⟩)
    (fun i => by
      obtain ⟨C, y, f, x, hA, hx⟩ := fl i
      have hw := flat_at hM χ hm2 hst i.2.2 hA hx
      obtain ⟨g, a1, -, a3⟩ := hG.flat ⟨z₀, hr⟩ e₀ hG0 C y f _ x hA hx hw
      obtain ⟨g', b1, -, b3⟩ := hΘ.flat z₀ hz hr' C y f _ x hA hx hw
      refine ⟨g, g', a1, b1, ?_⟩
      have t1 : Tendsto (fun q : Reg cs × Reg cs => (ζ q.1, q.2)) (𝓝 (e₀, e₀)) (𝓝 (⟨z₀, hr⟩, e₀)) := by
        rw [nhds_prod_eq, nhds_prod_eq]; exact (hζt.comp tendsto_fst).prodMk tendsto_snd
      have t2 : Tendsto (fun q : Reg cs × Reg cs => q.1) (𝓝 (e₀, e₀)) (𝓝 e₀) := continuous_fst.tendsto _
      filter_upwards [t1.eventually a3, (hζt.comp t2).eventually (continuous_subtype_val.continuousAt.eventually b3), t2.eventually hTo] with q c1 c2 c3 c4 c5
      obtain ⟨w, hw'⟩ := flat_at hM χ hm2 hst c5 hA hx
      have c6 : Θ (ζ q.1).1 = q.1.1 := by rw [z1 _ c3]; exact Θ.right_inv c3
      have c7 := c2 w hw'
      rw [← c1 c4 w hw', c7]
      show g' (vc cs (Θ (ζ q.1).1)) = _
      rw [c6])
    (fun N hN => by
      obtain ⟨E, hE, hEg⟩ := frame_chart hg₀
      refine frequently_iff.2 fun {O} hO => ?_
      obtain ⟨O', hO1, hO2, hO3⟩ := mem_nhds_iff.1 (Filter.inter_mem hO (E.open_source.mem_nhds hE))
      obtain ⟨y, b1, b2⟩ := fr O' (hO2.mem_nhds hO3)
      obtain ⟨P, hP1, hP2, hP3⟩ := mem_nhds_iff.1 b2
      have hop : IsOpen (E '' (O' ∩ P)) := E.isOpen_image_of_subset_source (hO2.inter hP2) fun q hq => (hO1 hq.1).2
      obtain ⟨p, ⟨q, hq, rfl⟩, hp⟩ := (sub_dense N hN).inter_open_nonempty _ hop ⟨_, y, ⟨b1, hP3⟩, rfl⟩
      refine ⟨q, (hO1 hq.1).1, hP1 hq.2, fun L hL => ?_⟩
      rw [← hEg]
      exact hp L hL)
  have back := (Θ.continuousAt hz).eventually (ev_reg fin)
  filter_upwards [back, Θ.open_source.mem_nhds hz] with e c1 c2 h h'
  have c3 := c1 h'
  have c4 : ζ ⟨Θ e, h'⟩ = ⟨e, h⟩ := Subtype.ext (by rw [z1 _ (Θ.map_source c2)]; exact Θ.left_inv c2)
  rw [← c4]; exact c3

end Vc

end LIFTM

end

section

open Topology Filter Set

namespace LIFTM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS

open HOLM (FlatCo)

open ORTHM (IsFramem)

open TUBE (Vx Lab Same)

open PERC (Joint)

open ODDPLAN (IsBelts VChart IsCov vray Orth centre)

open CLAVERAGE (reg_loc)

section St

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {T : Set (Vx B) → (Vx B → ℂ) → Orb cs} {G : Reg cs → Orb cs}

include hM hst hm2 in
/-- on the open star of a facet over a belt cluster `G` is the belt tube -/
theorem belt_val (hG : IsCov cs χ st m R T G) (hS : Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb T) {s : ℤ} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set (Vx B)} {x : B → ℤ × B}
    (hA : Fct χ st m (Joint χ st m s ∅) y f A) (hx : Enu χ st m (Joint χ st m s ∅) x) {z : Reg cs} {w : B → ℂ} (h : FlatCo cs χ st m (Joint χ st m s ∅) y A x z.1 w) (hw : ∀ i, 0 < (w i).re)
    {p : ℤ × B → ℂ} (hp : Lab χ st m (Joint χ st m s ∅) p) (hpw : ∀ i, p (x i) = w i) : G z = Hb (Joint χ st m s ∅) p := by
  obtain ⟨q, hq⟩ := TUBE.qex hM χ (by omega) hst hA hp
  have h1 : ∀ a ∈ Joint χ st m s ∅, 0 < (p a).re := fun a ha => by
    obtain ⟨i, hi, -⟩ := hx.2 a ha
    rw [TUBE.lab_SL hM χ hst hA.clu.1 hp (hx.1 i) hi, hpw]; exact hw i
  rw [hS _ ⟨s, rfl⟩ A y f hA p q h1 hq]
  exact hG.tube _ y f A x hA hx z w h hw q fun i => by rw [hq _ (hx.1 i), hpw]

/-- the point with the flat coordinates `v` in the star of the first facet -/
noncomputable def stp (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (v : B → ℝ) (j : B) : ℂ := (v j : ℂ) * zz χ m (ea χ m 0 0 j)

theorem ea_rng (j : B) : 0 ≤ ea χ m 0 0 j ∧ ea χ m 0 0 j ≤ m := by
  unfold ea; split_ifs <;> simp

theorem stp_cz (v : B → ℝ) (c : Bool) : cz χ m c 0 0 v = stp cs χ m v := by
  funext j; rw [cz_start]; unfold stp ea; congr 2; split_ifs <;> simp

theorem stp_reg (hh : 1 ≤ χ.order) {v : B → ℝ} (hv : ∀ j, 0 < v j) : fp cs (stp cs χ m v) ∈ Reg cs := fp_reg cs fun j => by
  have h := zz_Hp cs χ (m := m) (ea_rng (χ := χ) (m := m) j).1 (ea_rng (χ := χ) (m := m) j).2 hh
  have := Hp_comb h h (hv j).le le_rfl (Or.inl (hv j))
  simpa [stp] using this

include hM hst hm2 in
/-- the first facet: the vectors `l_v` at the places `(0, j)`, `(1, j)`, and the flat coordinates of the start points -/
theorem start_facet : ∃ y f A, Fct χ st m (Joint χ st m 0 ∅) y f A ∧ Enu χ st m (Joint χ st m 0 ∅) (pf χ st 0 0) ∧ (∀ j, y (pf χ st 0 0 j) = lv χ (pf χ st 0 0 j)) ∧
    ∀ v : B → ℝ, (∀ j, 0 ≤ v j) → FlatCo cs χ st m (Joint χ st m 0 ∅) y A (pf χ st 0 0) (fp cs (stp cs χ m v)) fun j => (v j : ℂ) := by
  have hm : 1 ≤ m := by omega
  have h0 : 0 + 0 ≤ m := by omega
  obtain ⟨y, f, hA, hy⟩ := pF_ex hM χ hm hst h0
  have hx := pf_enu hM χ hst h0
  have hf := fun v : B → ℝ => pf_flat hM χ hm hst h0 h0 (Or.inl rfl) (Or.inl rfl) h0 hA hy (lam := v) (mu := fun _ => 0)
  have e : pC χ st m 0 0 = Joint χ st m 0 ∅ := pC_joint χ
  rw [e] at hA hx hf
  refine ⟨y, f, _, hA, hx, hy, fun v hv => ?_⟩
  have h := hf v hv fun _ => le_rfl
  have e1 : (fun j => (v j : ℂ) * zz χ m (ea χ m 0 0 j) + ((0 : ℝ) : ℂ) * zz χ m (ea χ m 0 0 j + 1)) = stp cs χ m v := by funext j; unfold stp; simp
  have e2 : (CLHALF.cx v fun j => (-1 : ℝ) ^ (nst χ 0 0 j + nst χ 0 0 j) * (0 : ℝ)) = fun j => (v j : ℂ) := by funext j; simp [CLHALF.cx]
  rw [e1, e2] at h; exact h

include hM hst hm2 in
/-- **the start value** (the anchor) -/
theorem start_val (hh : 1 ≤ χ.order) (hG : IsCov cs χ st m R T G) (hS : Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb T) {x : (B → ℝ) × ℂ → Reg cs}
    (hx : ∀ v ∈ Orth B, ∀ q, Lab χ st m (Joint χ st m 0 ∅) q → (∀ j, χ.colour j = false → q (0, j) = v j) → (∀ j, χ.colour j = true → q (1, j) = v j) → Hb (Joint χ st m 0 ∅) q = oc cs (x (v, centre m m)))
    (r₀ : Reg cs) (c : Bool) {v : B → ℝ} (hv : v ∈ Orth B) : G (fpr cs r₀ (cz χ m c 0 0 v)) = oc cs (bb χ m x c (0, v)) := by
  obtain ⟨y, f, A, hA, hE, -, hF⟩ := start_facet hM hm2 hst (χ := χ) (m := m)
  obtain ⟨p, h1, h2, -⟩ := lab_of hM χ hst hA.clu hE fun j => (v j : ℂ)
  have e1 : bb χ m x c (0, v) = x (v, centre m m) := by
    unfold bb; rw [centre_sc]; cases c
    · simp only [Bool.false_eq_true, ite_false, Complex.ofReal_zero, zero_mul, mul_zero, sub_zero]
      refine Subtype.ext ?_
      have h : vc cs (GLUEM.mr cs 0 (x (v, sc m))).1 = vc cs (x (v, sc m)).1 := by rw [GLUEM.vc_mr, Complex.exp_zero, one_smul]
      exact congrArg Subtype.val ((CLMAXI.rv_emb (cs := cs)).injective (a₁ := GLUEM.mr cs 0 (x (v, sc m))) (a₂ := x (v, sc m)) h)
    · simp
  rw [e1, stp_cz, belt_val hM hm2 hst hG hS hA hE (by rw [fpr_val (stp_reg hh hv)]; exact hF v fun j => (hv j).le) (fun i => by simpa using hv i) h1 h2]
  refine hx v hv p h1 (fun j hj => ?_) fun j hj => ?_
  · have := h2 j; simpa [pf, hj] using this
  · have := h2 j; simpa [pf, hj] using this

include hM hst in
/-- the vertex ray of the place of the node `i` in the first facet -/
theorem vray_pf (i : B) : vray cs χ st m (pf χ st 0 0 i) = fp cs (Pi.single i (zz χ m (ea χ m 0 0 i))) := by
  unfold vray fp
  rw [pf_rv hM χ hst 0 0 false i]
  congr 1
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
  · dsimp only
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp

include hM hst hm2 in
/-- **near the vertex ray `G` is the orbit of the vertex chart** (step 2 of the hand proof) -/
theorem chart_eq (hh : 1 ≤ χ.order) (hG : IsCov cs χ st m R T G) (hS : Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb T) (i : B) {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} (hΘ : VChart cs χ st m R Hb (pf χ st 0 0 i) Θ) :
    ∃ U : Set (VC cs), IsOpen U ∧ Convex ℝ U ∧ vray cs χ st m (pf χ st 0 0 i) ∈ U ∧ U ⊆ Θ.source ∧ ∀ e ∈ U, EqAt G Θ e := by
  classical
  obtain ⟨U, hUo, hUc, hUv, hU⟩ := CLSHEET.cnv (Θ.open_source.mem_nhds hΘ.src)
  refine ⟨U, hUo, hUc, hUv, hU, ?_⟩
  let S : Set (VC cs) := {e | ∀ᶠ e' in 𝓝 e, EqAt G Θ e'}
  have hSo : IsOpen S := isOpen_setOfPred_eventually_nhds
  suffices h : U ∩ Reg cs ⊆ S from fun e he h1 h2 => (h ⟨he, h1⟩ : ∀ᶠ e' in 𝓝 e, EqAt G Θ e').self_of_nhds h1 h2
  refine (reg_loc cs hUo hUc).subset_of_closure_inter_subset hSo ?_ fun e he => ?_
  ·
    let F : ℝ → VC cs := fun ε => fp cs (stp cs χ m fun j => if j = i then 1 else ε)
    have hF : Continuous F := (fp_cont cs).comp (continuous_pi fun j => by
      show Continuous fun ε : ℝ => (((if j = i then (1 : ℝ) else ε) : ℝ) : ℂ) * zz χ m (ea χ m 0 0 j)
      split_ifs <;> fun_prop)
    have hF0 : F 0 = vray cs χ st m (pf χ st 0 0 i) := by
      rw [vray_pf hM hst]; show fp cs _ = _
      congr 1; funext j; unfold stp
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε ∈ U := (hF.continuousAt.eventually (hUo.mem_nhds (by rw [hF0]; exact hUv))).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    have hv : ∀ j, 0 < (if j = i then (1 : ℝ) else ε) := fun j => by split_ifs; exacts [one_pos, h3]
    refine ⟨F ε, ⟨h2, stp_reg hh hv⟩, ?_⟩
    obtain ⟨y, f, A, hA, hE, hy, hFl⟩ := start_facet hM hm2 hst (χ := χ) (m := m)
    have h4 := star_near hM χ hst hm2 hA hE (hFl _ fun j => (hv j).le) fun j => by simpa using hv j
    show ∀ᶠ e' in 𝓝 (F ε), EqAt G Θ e'
    filter_upwards [h4, hUo.mem_nhds h2] with e' ⟨w, h5, h6⟩ h7 h8 h9
    obtain ⟨p, k1, k2, -⟩ := lab_of hM χ hst hA.clu hE w
    rw [belt_val hM hm2 hst hG hS hA hE (z := ⟨e', h8⟩) h5 h6 k1 k2]
    refine hΘ.belt 0 ?_ y f A _ hA hE (hy i) e' (hU _ h7) h9 w h5 h6 p k1 k2
    unfold pf; split_ifs <;> simp
  · obtain ⟨he1, he2, he3⟩ := he
    exact eq_closed hM hm2 hst hΘ hG (hU _ he2) he3 (mem_closure_iff_frequently.1 he1)

end St

end LIFTM

end

section

open Topology Filter Set

namespace LIFTM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI CLSHEET

section Wa

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {d : Orb cs}

local notation "β" => F16.CoxeterMatrix.geometricForm M

/-- the two sides of the wall `j` near a point `z₀` of this wall only, with a slit: a connected set -/
theorem slit_conn {N : Set (VC cs)} (hNo : IsOpen N) (hNc : Convex ℝ N) {z₀ : VC cs} (hz : z₀ ∈ N) {j : B} (h1 : ∀ u ∈ positiveRoots cs, u ≠ simpleRoot j → 0 < ro cs u z₀) (h2 : ro cs (simpleRoot j) z₀ = 0) (h3 : io cs (simpleRoot j) z₀ = 0) :
    IsPreconnected (N ∩ Om cs j) := by
  let e : VC cs := toVC cs (0, simpleRoot j)
  have e1 : ∀ u, ro cs u e = 0 := fun u => by rw [ro_to]; simp
  have e2 : io cs (simpleRoot j) e = 1 := by rw [io_to]; exact form_self j
  obtain ⟨t, a1, a2⟩ := ((push (v := e) (hNo.mem_nhds hz)).and self_mem_nhdsWithin).exists
  have a2 : (0 : ℝ) < t := a2
  obtain ⟨c, hc⟩ : ∃ c, c = z₀ + t • e := ⟨_, rfl⟩
  rw [← hc] at a1
  have c1 : ∀ u, ro cs u c = ro cs u z₀ := fun u => by rw [hc, map_add, map_smul, e1]; simp
  have c2 : io cs (simpleRoot j) c = t := by rw [hc, map_add, map_smul, e2, h3]; simp
  have hs : StarConvex ℝ c (N ∩ Om cs j) := by
   intro y hy a b ha hb hab
   refine ⟨hNc a1 hy.1 ha hb hab, fun u hu h => ?_, ?_⟩
   · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, c1]
     have h4 := h1 u hu h
     have h5 := hy.2.1 u hu h
     rcases ha.eq_or_lt with h6 | h6
     · have : b = 1 := by linarith
       rw [← h6, this]; linarith
     · have := mul_pos h6 h4
       have := mul_nonneg hb h5.le
       linarith
   · rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, c1, c2, h2]
     simp only [smul_eq_mul, mul_zero, zero_add]
     rcases hb.eq_or_lt with h4 | h4
     · right; rw [← h4]; have : a = 1 := by linarith
       rw [this]; linarith
     · rcases hy.2.2 with h5 | h5
       · left; exact mul_ne_zero h4.ne' h5
       · right; have := mul_pos h4 h5; have := mul_nonneg ha a2.le; linarith
  have hcm : c ∈ N ∩ Om cs j := ⟨a1, fun u hu h => by rw [c1]; exact h1 u hu h, Or.inr (by rw [c2]; exact a2)⟩
  exact (hs.isPathConnected hcm).isConnected.isPreconnected

variable {G : Reg cs → Orb cs} {S : VC cs → Reg cs}

/-- **the wall `j`** (step 5 of the hand proof): a chart `Θ` that commutes with `s_j`, near points that go to a point of the wall `j` only -/
theorem wall {xb : B →₀ ℝ} (hxb : IsCh M xb) (hG : IsCoveringMap G) (hW : ∀ (g : W) (z : Reg cs), G (g • z) = G z) (hS : Lft d G (CT cs) S) (j : B)
    {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} (hΘr : ∀ e ∈ Θ.source, (Θ e ∈ Reg cs ↔ e ∈ Reg cs)) (hΘs : ∀ e ∈ Θ.source, cs.simple j • e ∈ Θ.source ∧ Θ (cs.simple j • e) = cs.simple j • Θ e)
    {U : Set (VC cs)} (hUo : IsOpen U) (hU : U ⊆ Θ.source) (hE : ∀ e ∈ U, EqAt G Θ e)
    {a z : ℝ → VC cs} {a₀ z₀ : VC cs} (ha : Tendsto a (𝓝[>] 0) (𝓝 a₀)) (ha₀ : a₀ ∈ U) (has : cs.simple j • a₀ = a₀)
    (hz : Tendsto z (𝓝[>] 0) (𝓝 z₀)) (h1 : ∀ u ∈ positiveRoots cs, u ≠ simpleRoot j → 0 < ro cs u z₀) (h2 : ro cs (simpleRoot j) z₀ = 0) (h3 : io cs (simpleRoot j) z₀ = 0) (hzs : ∀ w : W, w • z₀ = z₀ → w = 1 ∨ w = cs.simple j) (hzj : cs.simple j • z₀ = z₀)
    (hzC : ∀ t > 0, z t ∈ CT cs) (hSz : ∀ t > 0, (S (z t)).1 = a t) :
    ∃ θ, Lft d G (Om cs j) θ ∧ (∀ y ∈ CT cs, θ y = S y) ∧ ∀ y, cs.simple j • y ∈ CT cs → θ y = (cs.simple j)⁻¹ • S (cs.simple j • y) := by
  classical
  have ss : ∀ y : VC cs, cs.simple j • cs.simple j • y = y := fun y => by rw [← mul_smul, cs.simple_mul_simple_self, one_smul]
  have hsc : ∀ w : W, Continuous fun y : VC cs => w • y := cont_smul cs
  have hRW : ∀ (w : W) (y : VC cs), y ∈ Reg cs → w • y ∈ Reg cs := fun w y hy => (w • (⟨y, hy⟩ : Reg cs)).2
  have hoW : ∀ (w : W) (y : Reg cs), oc cs (w • y) = oc cs y := fun w y => by
    have := ocx_smul (cs := cs) (d := oc cs y) w y.1
    rwa [ocx_eq y.2, ocx_eq (hRW w _ y.2)] at this
  have hb : toVC cs (xb, 0) ∈ CT cs := base_CT hxb
  obtain ⟨c, hc, hcs⟩ := Om_star cs hxb j
  obtain ⟨θ, t1, t2⟩ := Lft.ex (d := d) hG (Om_open cs j) hcs (Om_reg cs j) (CT_Om cs j hb) (hS.2 _ hb)
  have t3 : ∀ y ∈ CT cs, θ y = S y := Lft.uniq hG (CT_convex cs).isPreconnected (t1.mono (CT_Om cs j)) hS hb t2
  refine ⟨θ, t1, t3, ?_⟩
  have evp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have g1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ g : W, Θ (a t) = g • z t := by
    filter_upwards [evp, ha.eventually (hUo.mem_nhds ha₀)] with t ht hat
    have r1 : a t ∈ Reg cs := by rw [← hSz t ht]; exact (S (z t)).2
    have r2 : Θ (a t) ∈ Reg cs := (hΘr _ (hU hat)).2 r1
    have r3 := hE _ hat r1 r2
    have r4 := hS.2 _ (hzC t ht)
    rw [ocx_eq (CT_reg cs (hzC t ht)), show S (z t) = ⟨a t, r1⟩ from Subtype.ext (hSz t ht), r3] at r4
    obtain ⟨g, hg⟩ := (oc_eq cs).1 r4
    exact ⟨g, hg.symm⟩
  obtain ⟨g, hg⟩ : ∃ g : W, ∃ᶠ t in 𝓝[>] (0 : ℝ), Θ (a t) = g • z t := by
    by_contra hn
    have hn : ∀ g : W, ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬ Θ (a t) = g • z t := fun g => not_frequently.1 fun h => hn ⟨g, h⟩
    obtain ⟨t, ⟨g, h4⟩, h5⟩ := (g1.and (eventually_all.2 hn)).exists
    exact h5 g h4
  have g2 : Θ a₀ = g • z₀ := by
    have h4 : Tendsto (fun t => Θ (a t)) (𝓝[>] 0) (𝓝 (Θ a₀)) := (Θ.continuousAt (hU ha₀)).tendsto.comp ha
    have h5 : Tendsto (fun t => g • z t) (𝓝[>] 0) (𝓝 (g • z₀)) := ((hsc g).tendsto _).comp hz
    exact tendsto_nhds_unique_of_frequently_eq h4 h5 hg
  have g3 : g * cs.simple j = cs.simple j * g := by
    have h4 : cs.simple j • g • z₀ = g • z₀ := by rw [← g2, ← (hΘs _ (hU ha₀)).2, has]
    have h5 : (g⁻¹ * cs.simple j * g) • z₀ = z₀ := by rw [mul_smul, mul_smul, h4, inv_smul_smul]
    rcases hzs _ h5 with h6 | h6
    · exfalso
      have h7 : cs.simple j = 1 := by
        have := congrArg (fun w => g * w * g⁻¹) h6
        simpa [mul_assoc] using this
      have h8 := CLSHEET.simple_neg cs j
      rw [h7, map_one] at h8
      have h9 := DFunLike.congr_fun h8 j
      simp [simpleRoot] at h9
      linarith
    · have := congrArg (fun w => g * w) h6
      simpa [mul_assoc] using this.symm
  have n1 : ∀ᶠ y in 𝓝 z₀, g • y ∈ Θ.target ∧ Θ.symm (g • y) ∈ U := by
    have h4 : g • z₀ ∈ Θ.target := by rw [← g2]; exact Θ.map_source (hU ha₀)
    have h5 : Tendsto (fun y => Θ.symm (g • y)) (𝓝 z₀) (𝓝 a₀) := by
      have := (Θ.symm.continuousAt (x := g • z₀) h4).tendsto
      rw [show Θ.symm (g • z₀) = a₀ by rw [← g2]; exact Θ.left_inv (hU ha₀)] at this
      exact this.comp ((hsc g).tendsto _)
    exact Filter.Eventually.and ((hsc g).continuousAt.eventually (Θ.open_target.mem_nhds h4)) (h5.eventually (hUo.mem_nhds ha₀))
  obtain ⟨N, hNo, hNc, hzN, hN⟩ := cnv n1
  let X : VC cs → Reg cs := fun y => if h : Θ.symm (g • y) ∈ Reg cs then ⟨Θ.symm (g • y), h⟩ else S y
  have x0 : ∀ y ∈ N, y ∈ Reg cs → Θ.symm (g • y) ∈ Reg cs := fun y hy hr => (hΘr _ (hU (hN y hy).2)).1 (by rw [Θ.right_inv (hN y hy).1]; exact hRW g y hr)
  have x1 : ∀ y ∈ N, y ∈ Reg cs → (X y).1 = Θ.symm (g • y) := fun y hy hr => by
    show (if h : Θ.symm (g • y) ∈ Reg cs then (⟨Θ.symm (g • y), h⟩ : Reg cs) else S y).1 = _
    rw [dite_eq_left (x0 y hy hr)]
  have hX : Lft d G (N ∩ Om cs j) X := by
    refine ⟨?_, fun y hy => ?_⟩
    · refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
      have h4 : ContinuousOn (fun y => Θ.symm (g • y)) (N ∩ Om cs j) := Θ.symm.continuousOn.comp (hsc g).continuousOn fun y hy => (hN y hy.1).1
      exact h4.congr fun y hy => x1 y hy.1 (Om_reg cs j hy.2)
    · have hr := Om_reg cs j hy.2
      have h4 := x0 y hy.1 hr
      have h5 : Θ (Θ.symm (g • y)) = g • y := Θ.right_inv (hN y hy.1).1
      have h6 := hE _ (hN y hy.1).2 h4 (by rw [h5]; exact hRW g y hr)
      rw [show X y = ⟨Θ.symm (g • y), h4⟩ from Subtype.ext (x1 y hy.1 hr), h6, ocx_eq hr, ← hoW g ⟨y, hr⟩]
      congr 1; exact Subtype.ext h5
  have q1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ N ∧ cs.simple j • z t ∈ N ∧ a t ∈ U ∧ 0 < t := by
    have h4 : Tendsto (fun t => cs.simple j • z t) (𝓝[>] 0) (𝓝 z₀) := by have := ((hsc (cs.simple j)).tendsto _).comp hz; rwa [hzj] at this
    filter_upwards [hz.eventually (hNo.mem_nhds hzN), h4.eventually (hNo.mem_nhds hzN), ha.eventually (hUo.mem_nhds ha₀), evp] with t b1 b2 b3 b4
    exact ⟨b1, b2, b3, b4⟩
  obtain ⟨t, h4, h5, h6, h7, h8⟩ := (hg.and_eventually q1).exists
  have z1 := hzC t h8
  have z2 := CT_reg cs z1
  have z3 : X (z t) = S (z t) := Subtype.ext (by rw [x1 _ h5 z2, ← h4, hSz t h8]; exact Θ.left_inv (hU h7))
  have z4 : ∀ y ∈ N ∩ Om cs j, θ y = X y := Lft.uniq hG (slit_conn hNo hNc hzN h1 h2 h3) (t1.mono Set.inter_subset_right) hX ⟨h5, CT_Om cs j z1⟩ (by rw [t3 _ z1, z3])
  have p1 : cs.simple j • cs.simple j • z t ∈ CT cs := by rw [ss]; exact z1
  have p2 := (side_Om cs p1).1
  have p3 : θ (cs.simple j • z t) = (cs.simple j)⁻¹ • S (cs.simple j • cs.simple j • z t) := by
    rw [z4 _ ⟨h6, p2⟩, ss, ← z3, cs.inv_simple]
    refine Subtype.ext ?_
    rw [x1 _ h6 (Om_reg cs j p2)]
    show _ = cs.simple j • (X (z t)).1
    rw [x1 _ h5 z2, ← mul_smul, g3, mul_smul]
    have q2 := hΘs _ (hU (hN _ h5).2)
    rw [Θ.right_inv (hN _ h5).1] at q2
    rw [← q2.2]; exact Θ.left_inv q2.1
  have tr : Lft d G {y | cs.simple j • y ∈ CT cs} fun y => (cs.simple j)⁻¹ • S (cs.simple j • y) := trE (fun w => continuous_const_smul w) hW hS _
  exact fun y hy => Lft.uniq hG (CT_tr_convex (cs := cs) (cs.simple j)).isPreconnected (t1.mono fun y hy => (side_Om cs hy).1) tr (y := cs.simple j • z t) p1 p3 y hy

end Wa

end LIFTM

end

section

open Topology Filter Set

namespace LIFTM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLSHEET

open ORTHM (IsFramem IsEdgeBasism)

open ODDPLAN (Orth FamS)

open CLORTH (PP)

open OBEDGE (cCh oCh prR re2c)

section Cm

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "β" => F16.CoxeterMatrix.geometricForm M

theorem pr_ro (u : B →₀ ℝ) (e : VC cs) : pr M u (vc cs e) = ((ro cs u e : ℝ) : ℂ) + ((io cs u e : ℝ) : ℂ) * Complex.I := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [pr_vc, ro_to, io_to]

theorem pr_real (u : B →₀ ℝ) (x : B → ℝ) : pr M u (re2c x) = ((prR M u x : ℝ) : ℂ) := by
  rw [pr_apply]; unfold prR re2c
  rw [_root_.sum_apply]; push_cast; refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- the simple root forms separate the points -/
theorem ro_ext {e e' : VC cs} (h : ∀ j, ro cs (simpleRoot j) e = ro cs (simpleRoot j) e') (h' : ∀ j, io cs (simpleRoot j) e = io cs (simpleRoot j) e') : e = e' := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  obtain ⟨w, rfl⟩ := (toVC cs).surjective e'
  have key : ∀ a b : B →₀ ℝ, (∀ j, β (simpleRoot j) a = β (simpleRoot j) b) → a = b := fun a b hab => by
    by_contra hne
    have h1 := F16.Glue.geometricForm_pos cs (a - b) (sub_ne_zero.2 hne)
    have h2 : ∀ u : B →₀ ℝ, β u (a - b) = 0 := fun u => by
      rw [root_sum u, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, LinearMap.smul_apply, map_sub, hab j, sub_self, smul_zero]
    rw [h2] at h1; exact lt_irrefl _ h1
  congr 1
  refine Prod.ext (key _ _ fun j => ?_) (key _ _ fun j => ?_)
  · have := h j; rwa [ro_to, ro_to] at this
  · have := h' j; rwa [io_to, io_to] at this

theorem ro_fp (u : B →₀ ℝ) (c : B → ℂ) : ro cs u (fp cs c) = (∑ j, (c j).re * u j) / 2 := by unfold fp; rw [ro_to]; exact form_fp cs u _

theorem io_fp (u : B →₀ ℝ) (c : B → ℂ) : io cs u (fp cs c) = (∑ j, (c j).im * u j) / 2 := by unfold fp; rw [io_to]; exact form_fp cs u _

theorem ro_fps (j : B) (c : B → ℂ) : ro cs (simpleRoot j) (fp cs c) = (c j).re / 2 := by
  rw [ro_fp]; congr 1; rw [Finset.sum_eq_single j (fun i _ hi => by simp [simpleRoot, Ne.symm hi]) (by simp)]; simp [simpleRoot]

theorem io_fps (j : B) (c : B → ℂ) : io cs (simpleRoot j) (fp cs c) = (c j).im / 2 := by
  rw [io_fp]; congr 1; rw [Finset.sum_eq_single j (fun i _ hi => by simp [simpleRoot, Ne.symm hi]) (by simp)]; simp [simpleRoot]

/-- the root forms after a complex scalar -/
theorem ro_mv (s : ℂ) (u : B →₀ ℝ) (e : VC cs) : ro cs u (mv cs s e) = (Complex.exp s).re * ro cs u e - (Complex.exp s).im * io cs u e ∧ io cs u (mv cs s e) = (Complex.exp s).re * io cs u e + (Complex.exp s).im * ro cs u e := by
  have h : pr M u (vc cs (mv cs s e)) = Complex.exp s * pr M u (vc cs e) := by rw [vc_mv, map_smul, smul_eq_mul]
  rw [pr_ro, pr_ro] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- a point of the open chamber: real, all simple roots positive -/
def InC (e : VC cs) : Prop := e.2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs e)).re

theorem inC_iff (e : VC cs) : InC cs e ↔ (∀ j, io cs (simpleRoot j) e = 0) ∧ ∀ j, 0 < ro cs (simpleRoot j) e := by
  have h1 : ∀ j, (pr M (simpleRoot j) (vc cs e)).re = ro cs (simpleRoot j) e := fun j => by rw [pr_ro]; simp
  unfold InC
  simp only [h1]
  refine and_congr_left fun _ => ⟨fun h j => ?_, fun h => ?_⟩
  · obtain ⟨v, rfl⟩ := (toVC cs).surjective e
    have : v.2 = 0 := by ext i; exact congrFun h i
    rw [io_to, this, map_zero]
  · have h2 : e = toVC cs (((toVC cs).symm e).1, 0) := ro_ext cs (fun j => by rw [ro_to]; conv_lhs => rw [← (toVC cs).apply_symm_apply e]
                                                                              rw [ro_to]) fun j => by rw [h j, io_to, map_zero]
    rw [h2]; funext i; rfl

/-- the chamber of the fan in the weights -/
theorem inC_fp (e : VC cs) : InC cs e ↔ ∃ v ∈ Orth B, e = fp cs fun j => (v j : ℂ) := by
  rw [inC_iff]
  constructor
  · intro h
    refine ⟨fun j => 2 * ro cs (simpleRoot j) e, fun j => mul_pos two_pos (h.2 j), ro_ext cs (fun j => ?_) fun j => ?_⟩
    · rw [ro_fps, Complex.ofReal_re]; ring
    · rw [io_fps, Complex.ofReal_im, h.1 j]; simp
  · rintro ⟨v, hv, rfl⟩
    exact ⟨fun j => by rw [io_fps, Complex.ofReal_im]; simp, fun j => by rw [ro_fps, Complex.ofReal_re]; exact half_pos (hv j)⟩

variable {cs} {χ : Bicolouring cs} {m : ℕ}

/-- **the closed chamber in the coordinates of the anchor** (from ORTHM, (1a) and (1b)) -/
theorem chamber (hM : IsIrreducible M) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p) {c : B → ℝ} (hc : ∀ j, 0 < c j)
    {x : (B → ℝ) × ℂ → Reg cs} (hx : ∀ v ∈ Orth B, ∀ s : ℝ, ∃ y ∈ oCh M, vc cs (x (v, (s : ℂ))).1 = re2c y ∧ ∀ j, (c j : ℂ) * p j (re2c y) = FamS χ (v, (s : ℂ)) j) :
    ∃ Y : (B → ℝ) → VC cs, ContinuousOn Y {v | ∀ j, 0 ≤ v j} ∧ (∀ v ∈ Orth B, (x (v, 0)).1 = Y v) ∧
      (∀ v, (∀ j, 0 ≤ v j) → ∀ j, io cs (simpleRoot j) (Y v) = 0 ∧ 0 ≤ ro cs (simpleRoot j) (Y v) ∧ (ro cs (simpleRoot j) (Y v) = 0 ↔ v j = 0)) ∧ ∀ e, InC cs e → ∃ v ∈ Orth B, e = Y v := by
  classical
  obtain ⟨H, hH⟩ := ORTHM.PP_homeo cs hm hM hω hp
  have hF := ORTHM.PP_faces cs hm hM hω hp
  let q : (B → ℝ) → {y : B → ℝ // ∀ j, 0 ≤ y j} := fun v => ⟨fun j => max (v j) 0 / c j, fun j => div_nonneg (le_max_right _ _) (hc j).le⟩
  have hq : Continuous q := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    exact ((continuous_apply j).max continuous_const).div_const _
  let g : (B → ℝ) → B → ℝ := fun v => (H.symm (q v)).1
  have hg : Continuous g := continuous_subtype_val.comp (H.symm.continuous.comp hq)
  have g1 : ∀ v, g v ∈ cCh M := fun v => (H.symm (q v)).2
  have g2 : ∀ v, PP p (g v) = (q v).1 := fun v => by rw [← hH (H.symm (q v)), H.apply_symm_apply]
  have g3 : ∀ v y, y ∈ cCh M → PP p y = (q v).1 → g v = y := fun v y hy h => by
    have : H ⟨y, hy⟩ = q v := Subtype.ext (by rw [hH]; exact h)
    show (H.symm (q v)).1 = y
    rw [← this, H.symm_apply_apply]
  have hrc : Continuous (re2c : (B → ℝ) → B → ℂ) := continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  let Y : (B → ℝ) → VC cs := fun v => (vcH cs).symm (re2c (g v))
  have y1 : ∀ v, vc cs (Y v) = re2c (g v) := fun v => (vcH cs).apply_symm_apply _
  have y2 : ∀ v u, ro cs u (Y v) = prR M u (g v) ∧ io cs u (Y v) = 0 := fun v u => by
    have h := pr_ro cs u (Y v)
    rw [y1, pr_real] at h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  have coc : ∀ y ∈ oCh M, y ∈ cCh M := fun y hy j => (hy j).le
  have wall0 : ∀ y ∈ cCh M, ∀ j, prR M (simpleRoot j) y = 0 ↔ PP p y j = 0 := fun y hy j => by
    have h := hF {j | prR M (simpleRoot j) y = 0}
    have h1 : PP p y ∈ PP p '' {x | x ∈ cCh M ∧ ∀ i, prR M (simpleRoot i) x = 0 ↔ i ∈ {j | prR M (simpleRoot j) y = 0}} := ⟨y, ⟨hy, fun i => Iff.rfl⟩, rfl⟩
    rw [h] at h1
    exact (h1.2 j).symm
  have h0 : ∀ v : B → ℝ, (∀ j, 0 ≤ v j) → ∀ j, (q v).1 j = v j / c j := fun v hv j => by show max (v j) 0 / c j = _; rw [max_eq_left (hv j)]
  refine ⟨Y, ((vcH cs).symm.continuous.comp (hrc.comp hg)).continuousOn, fun v hv => ?_, fun v hv j => ⟨(y2 v _).2, ?_, ?_⟩, fun e he => ?_⟩
  · obtain ⟨y, h1, h2, h3⟩ := hx v hv 0
    have h2' : vc cs (x (v, 0)).1 = re2c y := by simpa using h2
    refine vc_inj cs ?_
    rw [y1, h2', g3 v y (coc y h1)]
    funext j
    rw [h0 v (fun j => (hv j).le), eq_div_iff (hc j).ne', mul_comm]
    have h4 := h3 j
    rw [ORTHM.edge_real cs hm hM hω hp (coc y h1) j] at h4
    unfold FamS at h4
    simp only [Complex.ofReal_zero, Complex.exp_zero, one_mul, ite_self] at h4
    exact_mod_cast h4
  · rw [(y2 v _).1]; exact g1 v j
  · rw [(y2 v _).1, wall0 _ (g1 v), g2, h0 v hv, div_eq_zero_iff, or_iff_left (hc j).ne']
  · rw [inC_iff] at he
    let y : B → ℝ := e.1
    have e2 : e = (vcH cs).symm (re2c y) := by
      refine ro_ext cs (fun j => ?_) fun j => ?_
      all_goals
        have h1 := pr_ro cs (simpleRoot j) ((vcH cs).symm (re2c y))
        rw [show vc cs ((vcH cs).symm (re2c y)) = re2c y from (vcH cs).apply_symm_apply _, pr_real] at h1
        have h2 := congrArg Complex.re h1
        have h3 := congrArg Complex.im h1
        simp at h2 h3
      · rw [← h2]
        have h4 := pr_ro cs (simpleRoot j) e
        have h5 := congrArg Complex.re h4
        rw [pr_apply] at h5
        simp at h5
        rw [← h5]; unfold prR
        rw [_root_.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [vc, CLHALF.cx, y]
      · rw [he.1 j, ← h3]
    have hy : y ∈ oCh M := fun j => by
      have h1 := pr_ro cs (simpleRoot j) e
      rw [e2, show vc cs ((vcH cs).symm (re2c y)) = re2c y from (vcH cs).apply_symm_apply _, pr_real, ← e2] at h1
      have h2 := congrArg Complex.re h1
      simp at h2
      rw [h2]; exact he.2 j
    have hP : ∀ j, 0 ≤ PP p y j := fun j => by rw [← hH ⟨y, coc y hy⟩]; exact (H ⟨y, coc y hy⟩).2 j
    have hP' : ∀ j, 0 < PP p y j := fun j => lt_of_le_of_ne (hP j) fun h => (hy j).ne' ((wall0 y (coc y hy) j).2 h.symm)
    have hv : ∀ j, 0 < c j * PP p y j := fun j => mul_pos (hc j) (hP' j)
    refine ⟨fun j => c j * PP p y j, hv, ?_⟩
    rw [e2]; show _ = (vcH cs).symm (re2c (g _))
    rw [g3 _ y (coc y hy)]
    funext j; rw [h0 _ (fun j => (hv j).le), mul_div_cancel_left₀ _ (hc j).ne']

end Cm

end LIFTM

end

section

open Topology Filter Set

namespace LIFTM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLSHEET

open FUSSPL VIII11M

open ORTHM (IsFramem)

open ODDPLAN (IsLiftOn FamS Orth Strip IsCov VChart vray centre)

open GLUEM (mr lamm)

section Sq

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {d : Orb cs} {χ : Bicolouring cs} {m : ℕ}

variable {G : Reg cs → Orb cs} {x : (B → ℝ) × ℂ → Reg cs} {r₀ : Reg cs}

/-- the end of the angles -/
noncomputable def uM (m : ℕ) : ℝ := m * Real.pi / 2

theorem uM_nn : 0 ≤ uM m := by unfold uM; positivity

/-- a lift of the path number `c` that starts at the start point ends at the end point -/
theorem ends (hM : IsIrreducible M) (hh : 1 ≤ χ.order) (hG : IsCoveringMap G) (hx : IsLiftOn cs χ m (FamS χ) (Orth B ×ˢ Strip m) x) {c : Bool} {v : B → ℝ} (hv : v ∈ Orth B)
    (hw : ∀ k < m, ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), G (fpr cs r₀ (cz χ m c k t v)) = oc cs (bb χ m x c (Real.pi * k / 2 + t, v)))
    {L : ℝ → Reg cs} (hL : ContinuousOn L (Icc 0 (uM m))) (h1 : ∀ u ∈ Icc 0 (uM m), G (L u) = oc cs (bb χ m x c (u, v))) (h0 : L 0 = fpr cs r₀ (cz χ m c 0 0 v)) : L (uM m) = fpr cs r₀ (cz χ m c m 0 v) := by
  have hpi := Real.pi_pos
  have key : ∀ k ≤ m, L (Real.pi * k / 2) = fpr cs r₀ (cz χ m c k 0 v) := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro hn
      have hn' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hn
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hin : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), Real.pi * n / 2 + t ∈ Icc (0 : ℝ) (uM m) := fun t ht => ⟨by have := ht.1; positivity, by unfold uM; nlinarith [ht.2]⟩
      have c1 : ContinuousOn (fun t : ℝ => L (Real.pi * n / 2 + t)) (Icc 0 (Real.pi / 2)) := hL.comp (by fun_prop) hin
      have c2 : ContinuousOn (fun t : ℝ => fpr cs r₀ (cz χ m c n t v)) (Icc 0 (Real.pi / 2)) :=
        fpr_cont.comp ((cz_cont χ c n).comp (by fun_prop : Continuous fun t : ℝ => (t, v))).continuousOn fun t ht => cz_reg hM χ hh c (by omega) ht hv
      have h := hG.eqOn_of_comp_eqOn isPreconnected_Icc c1 c2 (fun t ht => (h1 _ (hin t ht)).trans (hw n (by omega) t ht).symm) (⟨le_rfl, by positivity⟩ : (0 : ℝ) ∈ Icc 0 (Real.pi / 2)) (by rw [add_zero]; exact ih (by omega))
      have h2 := h (⟨by positivity, le_rfl⟩ : Real.pi / 2 ∈ Icc (0 : ℝ) (Real.pi / 2))
      dsimp only at h2
      rw [cz_next] at h2
      rw [← h2]; congr 1; push_cast; ring
  have := key m le_rfl
  rw [← this]; congr 1; unfold uM; ring

/-- **the square** (step 4 of the hand proof) -/
theorem square (hM : IsIrreducible M) (hh : 1 ≤ χ.order) (hG : IsCoveringMap G) (hx : IsLiftOn cs χ m (FamS χ) (Orth B ×ˢ Strip m) x) {v : B → ℝ} (hv : v ∈ Orth B)
    (hw : ∀ c : Bool, ∀ k < m, ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), G (fpr cs r₀ (cz χ m c k t v)) = oc cs (bb χ m x c (Real.pi * k / 2 + t, v))) (h0 : ∀ c, G (fpr cs r₀ (cz χ m c 0 0 v)) = oc cs (bb χ m x c (0, v)))
    {S : VC cs → Reg cs} (hS : Lft d G (CT cs) S) (hC : ∀ r ∈ Icc 0 (uM m), (mr cs (lamm χ m * ((r : ℂ) * Complex.I)) (x (v, 0))).1 ∈ CT cs) (hSx : S (x (v, 0)).1 = fpr cs r₀ (cz χ m true m 0 v)) :
    S (mr cs (lamm χ m * ((uM m : ℂ) * Complex.I)) (x (v, 0))).1 = fpr cs r₀ (cz χ m false m 0 v) := by
  let cl : ℝ → ℝ := fun u => max 0 (min u (uM m))
  have cl1 : Continuous cl := by fun_prop
  have cl2 : ∀ u, cl u ∈ Icc 0 (uM m) := fun u => ⟨le_max_left _ _, max_le uM_nn (min_le_right _ _)⟩
  have cl3 : ∀ u ∈ Icc 0 (uM m), cl u = u := fun u hu => by show max 0 (min u (uM m)) = u; rw [min_eq_left hu.2, max_eq_right hu.1]
  have h00 : (0 : ℝ) ∈ Icc 0 (uM m) := ⟨le_rfl, uM_nn⟩
  have hMM : uM m ∈ Icc 0 (uM m) := ⟨uM_nn, le_rfl⟩
  let D : ℝ × ℝ → Reg cs := fun p => mr cs (lamm χ m * ((cl p.2 : ℂ) * Complex.I)) (x (v, sc m - (cl p.1 : ℂ) * Complex.I))
  have hD : Continuous D := by
    have k1 : Continuous fun p : ℝ × ℝ => x (v, sc m - (cl p.1 : ℂ) * Complex.I) := by
      refine continuous_iff_continuousAt.2 fun p => ?_
      have k2 : ContinuousAt x (v, sc m - (cl p.1 : ℂ) * Complex.I) := x_at χ hx hv (in_strip (cl2 p.1))
      exact ContinuousAt.comp (f := fun p : ℝ × ℝ => (v, sc m - (cl p.1 : ℂ) * Complex.I)) (g := x) k2 (by fun_prop)
    exact (GLUEM.mr_cont).comp ((by fun_prop : Continuous fun p : ℝ × ℝ => (lamm χ m * ((cl p.2 : ℂ) * Complex.I) : ℂ)).prodMk k1)
  let f : C(ℝ × ℝ, Orb cs) := ⟨fun p => oc cs (D p), (oc_cont cs).comp hD⟩
  have hs : G (fpr cs r₀ (cz χ m true 0 0 v)) = f (0, 0) := by
    rw [h0 true]; show _ = oc cs (D (0, 0))
    show oc cs _ = oc cs (mr cs (lamm χ m * ((cl 0 : ℂ) * Complex.I)) (x (v, sc m - (cl 0 : ℂ) * Complex.I)))
    rw [cl3 0 h00]
    simp [bb, GLUEM.mr_zero]
  obtain ⟨F, ⟨F1, F2⟩, -⟩ := hG.existsUnique_continuousMap_lifts f (0, 0) (fpr cs r₀ (cz χ m true 0 0 v)) hs
  have F3 : ∀ p, G (F p) = oc cs (D p) := fun p => congrFun F2 p
  have s0 : cz χ m false 0 0 v = cz χ m true 0 0 v := by rw [stp_cz, stp_cz]
  have L1 : F (uM m, 0) = fpr cs r₀ (cz χ m true m 0 v) :=
    ends hM hh hG hx hv (hw true) (L := fun u => F (u, 0)) (F.continuous.comp (by fun_prop)).continuousOn (fun u hu => by
      rw [F3]
      show oc cs (mr cs (lamm χ m * ((cl 0 : ℂ) * Complex.I)) (x (v, sc m - (cl u : ℂ) * Complex.I))) = _
      rw [cl3 0 h00, cl3 u hu]; simp [bb, GLUEM.mr_zero]) F1
  have L2 : F (uM m, uM m) = fpr cs r₀ (cz χ m false m 0 v) :=
    ends hM hh hG hx hv (hw false) (L := fun u => F (u, u)) (F.continuous.comp (by fun_prop)).continuousOn (fun u hu => by
      rw [F3]
      show oc cs (mr cs (lamm χ m * ((cl u : ℂ) * Complex.I)) (x (v, sc m - (cl u : ℂ) * Complex.I))) = _
      rw [cl3 u hu]; simp [bb]) (by rw [F1, s0])
  have e1 : sc m - (uM m : ℂ) * Complex.I = 0 := by unfold sc uM; ring
  have hR : Continuous fun r : ℝ => mr cs (lamm χ m * ((r : ℂ) * Complex.I)) (x (v, 0)) := (GLUEM.mr_cont).comp ((by fun_prop : Continuous fun r : ℝ => (lamm χ m * ((r : ℂ) * Complex.I) : ℂ)).prodMk continuous_const)
  have L3 := hG.eqOn_of_comp_eqOn (s := Icc 0 (uM m)) isPreconnected_Icc (g₁ := fun r => F (uM m, r)) (g₂ := fun r => S (mr cs (lamm χ m * ((r : ℂ) * Complex.I)) (x (v, 0))).1)
    (F.continuous.comp (by fun_prop)).continuousOn (hS.1.comp (continuous_subtype_val.comp hR).continuousOn fun r hr => hC r hr)
    (fun r hr => by
      show G (F (uM m, r)) = G (S _)
      rw [F3, hS.2 _ (hC r hr), ocx_eq (CT_reg cs (hC r hr))]
      show oc cs (mr cs (lamm χ m * ((cl r : ℂ) * Complex.I)) (x (v, sc m - (cl (uM m) : ℂ) * Complex.I))) = _
      rw [cl3 r hr, cl3 _ hMM, e1])
    h00 (by rw [L1, ← hSx]; simp [GLUEM.mr_zero])
  have := L3 hMM
  dsimp only at this
  rw [← this, L2]

end Sq

section Fx

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "β" => F16.CoxeterMatrix.geometricForm M

/-- a point of the mirror of `s_j` -/
theorem fix_of {j : B} {e : VC cs} (h : ro cs (simpleRoot j) e = 0) (h' : io cs (simpleRoot j) e = 0) : cs.simple j • e = e := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [ro_to] at h; rw [io_to] at h'
  rw [smul_toVC]; congr 1
  refine Prod.ext ?_ ?_
  · show F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) v.1 = _
    rw [simple_app, h]; simp
  · show F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) v.2 = _
    rw [simple_app, h']; simp

/-- a positive root that is not `α_j` has another node in its support -/
theorem supp_ne {j : B} {u : B →₀ ℝ} (hu : u ∈ positiveRoots cs) (h : u ≠ simpleRoot j) : ∃ k, k ≠ j ∧ u k ≠ 0 := by
  by_contra hn
  push Not at hn
  have h1 : u = u j • (simpleRoot j : B →₀ ℝ) := by
    ext k; by_cases hk : k = j
    · subst hk; simp [simpleRoot]
    · rw [hn k hk]; simp [simpleRoot, Ne.symm hk]
  have h2 := (perm_pos cs hu h).2 j
  rw [h1, map_smul, simple_neg] at h2
  have h3 : u j ≤ 0 := by simpa [simpleRoot] using h2
  obtain ⟨k, hk⟩ := root_nz cs hu.1
  have h4 : u j = 0 := le_antisymm h3 (hu.2 j)
  by_cases e : k = j
  · subst e; exact hk h4
  · exact hk (hn k e)

/-- the stabilizer of a point of the closed chamber on the wall `j` only -/
theorem stab_wall {j : B} {e : VC cs} (h : ∀ i, 0 ≤ ro cs (simpleRoot i) e) (h' : ∀ i, ro cs (simpleRoot i) e = 0 → i = j) (w : W) (hw : w • e = e) : w = 1 ∨ w = cs.simple j := by
  obtain ⟨l, h1, rfl⟩ := closed_word cs h (by rw [hw]; exact h)
  have h2 : ∀ i ∈ l, i = j := fun i hi => h' i (h1 i hi)
  clear hw h1
  induction l with
  | nil => left; simp
  | cons a l ih =>
    have e1 := h2 a (by simp); subst e1
    rw [cs.wordProd_cons]
    rcases ih fun i hi => h2 i (by simp [hi]) with e2 | e2
    · right; rw [e2, mul_one]
    · left; rw [e2, cs.simple_mul_simple_self]

end Fx

end LIFTM

end

section

open Topology Filter Set

namespace LIFTM

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLSHEET

open FUSSPL VIII11M

open HOLM (FlatCo)

open ORTHM (IsFramem)

open TUBE (Vx Lab Same)

open PERC (Joint)

open ODDPLAN (IsLiftOn FamS Orth Strip IsCov VChart vray centre IsBelts IsPerReg SeesBelts)

open GLUEM (mr lamm)

section Fn

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- `W` acts freely on the regular points -/
theorem reg_free (hM : IsIrreducible M) (χ : Bicolouring cs) {g : W} {e : Reg cs} (h : g • e = e) : g = 1 := by
  obtain ⟨ω, k, p, hω, hk, hp⟩ := CLHALF.ex_forget cs χ hM
  exact (preimage_S cs χ hM hω hk hp e.1).2.1 e.2 g (congrArg Subtype.val h)

/-- the angle of the turn is less than a quarter turn -/
theorem turn_cos (hh : 2 ≤ χ.order) {r : ℝ} (hr : r ∈ Icc 0 (uM m)) : 0 < (Complex.exp (lamm χ m * ((r : ℂ) * Complex.I))).re := by
  have hh' : (2 : ℝ) ≤ χ.order := by exact_mod_cast hh
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hL : (0 : ℝ) < (m : ℝ) * χ.order + 2 := by positivity
  have e : lamm χ m * ((r : ℂ) * Complex.I) = ((2 * r / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I := by unfold lamm; push_cast; ring
  rw [e, Complex.exp_ofReal_mul_I_re]
  have hr2 := hr.2
  unfold uM at hr2
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have : 0 ≤ 2 * r / ((m : ℝ) * χ.order + 2) := div_nonneg (by linarith [hr.1]) hL.le
    linarith [Real.pi_pos]
  · rw [div_lt_iff₀ hL]
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (mul_nonneg hm (sub_nonneg.2 hh'))]

variable {st : B → B} {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {T : Set (Vx B) → (Vx B → ℂ) → Orb cs} {G : Reg cs → Orb cs}

/-- **the section of `G` over the tube `C + iV` and its walls** (steps 3 to 5 of the hand proof) -/
theorem sect (hM : IsIrreducible M) (hB : 2 ≤ Fintype.card B) (hm2 : 2 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hb : IsBelts cs χ st m R Hb)
    (hv : ∀ v, IsPl χ v → ∃ Θ, VChart cs χ st m R Hb v Θ) (hG : IsCov cs χ st m R T G) (hS : Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb T) :
    ∃ (d : Orb cs) (S : VC cs → Reg cs) (Y : (B → ℝ) → VC cs), Lft d G (CT cs) S ∧ HLe cs d G S ∧ (∀ v ∈ Orth B, Y v ∈ CT cs ∧ (S (Y v)).1 = fp cs fun j => (v j : ℂ)) ∧ (∀ v ∈ Orth B, InC cs (Y v)) ∧ ∀ e, InC cs e → ∃ v ∈ Orth B, e = Y v := by
  classical
  have hm : 1 ≤ m := by omega
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have hh : 1 ≤ χ.order := by omega
  obtain ⟨ω, p, c, x, hω, hp, hc, -, hx, hx2, hx3⟩ := hb.anch
  obtain ⟨Y, y1, y2, y3, y4⟩ := chamber (cs := cs) hM hm hω hp hc hx2
  let r₀ : Reg cs := x (fun _ => 1, 0)
  have hO : ∀ v ∈ Orth B, ∀ j, 0 ≤ v j := fun v hv j => (hv j).le
  have hYC : ∀ v ∈ Orth B, Y v ∈ CT cs := fun v hv j => lt_of_le_of_ne (y3 v (hO v hv) j).2.1 fun h => (hv j).ne' ((y3 v (hO v hv) j).2.2.1 h.symm)
  have w0 : ∀ v ∈ Orth B, ∀ c, G (fpr cs r₀ (cz χ m c 0 0 v)) = oc cs (bb χ m x c (0, v)) := fun v hv c => start_val hM hm2 hst hh hG hS hx3 r₀ c hv
  have w1 : ∀ v ∈ Orth B, ∀ c : Bool, ∀ k < m, ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), G (fpr cs r₀ (cz χ m c k t v)) = oc cs (bb χ m x c (Real.pi * k / 2 + t, v)) :=
    fun v hv c k hk t ht => walk hM χ hm hst hx hG hh r₀ c (fun v hv => w0 v hv c) k hk t ht v hv
  have hreg : ∀ a : ℝ, 0 ≤ a → a ≤ m → ∀ v ∈ Orth B, fp cs (fun j => (v j : ℂ) * zz χ m a) ∈ Reg cs := fun a h0 h1 v hv => fp_reg cs fun j => by
    have h := zz_Hp cs χ (m := m) h0 h1 hh
    have := Hp_comb h h (hv j).le le_rfl (Or.inl (hv j))
    simpa using this
  have ce : ∀ c v, cz χ m c m 0 v = fun j => (v j : ℂ) * zz χ m (if c = true then 0 else m) := fun c v => funext fun j => cz_end χ v j c
  have w2 : ∀ v ∈ Orth B, G (fpr cs r₀ (cz χ m true m 0 v)) = oc cs (x (v, 0)) := fun v hv => by
    have h := w1 v hv true (m - 1) (by omega) (Real.pi / 2) ⟨by positivity, le_rfl⟩
    rw [cz_next, show m - 1 + 1 = m by omega] at h
    rw [h]; unfold bb; simp only [ite_true]
    congr 3
    have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by push_cast [Nat.cast_sub hm]; ring
    rw [this]; unfold sc; push_cast; ring
  let v₁ : B → ℝ := fun _ => 1
  have hv₁ : v₁ ∈ Orth B := fun _ => one_pos
  let d : Orb cs := oc cs r₀
  have hYv : ∀ v ∈ Orth B, ocx cs d (Y v) = oc cs (x (v, 0)) := fun v hv => by rw [← y2 v hv]; exact ocx_eq (x (v, 0)).2
  obtain ⟨S, hS1, hS2⟩ := Lft.ex (d := d) hG.cov (CT_open cs) ((CT_convex cs).starConvex (hYC v₁ hv₁)) (CT_reg cs) (hYC v₁ hv₁) (s := fpr cs r₀ (cz χ m true m 0 v₁)) (by rw [w2 v₁ hv₁, hYv v₁ hv₁])
  have hOc : IsPreconnected (Orth B) := by
    have : Convex ℝ (Orth B) := fun u hu v hv r s hr hs hrs j => by
      show 0 < r * u j + s * v j
      rcases hr.eq_or_lt with h | h
      · subst h; rw [zero_add] at hrs; subst hrs; simpa using hv j
      · exact add_pos_of_pos_of_nonneg (mul_pos h (hu j)) (mul_nonneg hs (hv j).le)
    exact this.isPreconnected
  have hS3 : ∀ v ∈ Orth B, S (Y v) = fpr cs r₀ (cz χ m true m 0 v) := by
    have c1 : ContinuousOn (fun v => S (Y v)) (Orth B) := hS1.1.comp (y1.mono hO) hYC
    have c2 : ContinuousOn (fun v => fpr cs r₀ (cz χ m true m 0 v)) (Orth B) := by
      refine fpr_cont.comp ((cz_cont χ true m).comp (by fun_prop : Continuous fun v : B → ℝ => ((0 : ℝ), v))).continuousOn fun v hv => ?_
      show fp cs (cz χ m true m 0 v) ∈ Reg cs
      rw [ce]; simpa using hreg 0 le_rfl (Nat.cast_nonneg m) v hv
    exact hG.cov.eqOn_of_comp_eqOn hOc c1 c2 (fun v hv => by
      show G _ = G _
      rw [hS1.2 _ (hYC v hv), w2 v hv, hYv v hv]) hv₁ hS2
  have hS4 : ∀ v ∈ Orth B, (S (Y v)).1 = fp cs fun j => (v j : ℂ) * zz χ m 0 := fun v hv => by
    have h : fp cs (cz χ m true m 0 v) ∈ Reg cs := by rw [ce]; simpa using hreg 0 le_rfl (Nat.cast_nonneg m) v hv
    rw [hS3 v hv, fpr_val h, ce]; simp
  have hC : ∀ v ∈ Orth B, ∀ r ∈ Icc 0 (uM m), mv cs (lamm χ m * ((r : ℂ) * Complex.I)) (Y v) ∈ CT cs := fun v hv r hr j => by
    rw [(ro_mv cs _ _ _).1, (y3 v (hO v hv) j).1, mul_zero, sub_zero]
    exact mul_pos (turn_cos h2 hr) (hYC v hv j)
  have hS5 : ∀ v ∈ Orth B, (S (mv cs (lamm χ m * ((uM m : ℂ) * Complex.I)) (Y v))).1 = fp cs fun j => (v j : ℂ) * zz χ m m := fun v hv => by
    have h := square hM hh hG.cov hx hv (w1 v hv) (w0 v hv) hS1 (fun r hr => by show mv cs _ (x (v, 0)).1 ∈ _; rw [y2 v hv]; exact hC v hv r hr) (by rw [y2 v hv]; exact hS3 v hv)
    have h' : fp cs (cz χ m false m 0 v) ∈ Reg cs := by rw [ce]; simpa using hreg m (Nat.cast_nonneg m) le_rfl v hv
    rw [← y2 v hv]
    show (S (mr cs _ (x (v, 0))).1).1 = _
    rw [h, fpr_val h', ce]; simp
  refine ⟨d, S, Y, hS1, fun j => ?_, fun v hv => ⟨hYC v hv, by rw [hS4 v hv]; simp [zz_zero]⟩, fun v hv => (inC_iff cs _).2 ⟨fun j => (y3 v (hO v hv) j).1, fun j => hYC v hv j⟩, y4⟩
  obtain ⟨i, hij⟩ : ∃ i, i ≠ j := Fintype.exists_ne_of_one_lt_card (by omega) j
  obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s : ℂ, 0 < (Complex.exp s).re ∧ (∀ v ∈ Orth B, mv cs s (Y v) ∈ CT cs) ∧ ∀ v ∈ Orth B, (S (mv cs s (Y v))).1 = fp cs fun j => (v j : ℂ) * zz χ m (ea χ m 0 0 i) := by
    by_cases hi : χ.colour i = true
    · have e : ea χ m 0 0 i = m := by unfold ea; simp [hi]
      rw [e]
      exact ⟨_, turn_cos h2 ⟨uM_nn, le_rfl⟩, fun v hv => hC v hv _ ⟨uM_nn, le_rfl⟩, hS5⟩
    · have e : ea χ m 0 0 i = 0 := by unfold ea; simp [hi]
      have e1 : ∀ e : VC cs, mv cs 0 e = e := CLFOLDOPP.mv_zero cs
      rw [e]
      exact ⟨0, by simp, fun v hv => by rw [e1]; exact hYC v hv, fun v hv => by rw [e1]; exact hS4 v hv⟩
  obtain ⟨Θ, hΘ⟩ := hv _ (pf_pl hM χ hst 0 0 i)
  obtain ⟨U, hUo, -, hUv, hU, hE⟩ := chart_eq hM hm2 hst hh hG hS i hΘ
  set z := zz χ m (ea χ m 0 0 i) with hz
  rw [vray_pf hM hst, ← hz] at hUv
  obtain ⟨ε, he1, he2⟩ : ∃ ε : ℝ, 0 < ε ∧ fp cs (fun k => ((if k = i then 1 else if k = j then 0 else ε : ℝ) : ℂ) * z) ∈ U := by
    have hF : Continuous fun ε : ℝ => fp cs (fun k => ((if k = i then 1 else if k = j then 0 else ε : ℝ) : ℂ) * z) := (fp_cont cs).comp (continuous_pi fun k => by split_ifs <;> fun_prop)
    have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), fp cs (fun k => ((if k = i then 1 else if k = j then 0 else ε : ℝ) : ℂ) * z) ∈ U := by
      refine (hF.continuousAt.eventually (hUo.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      convert hUv using 2
      funext k; by_cases h : k = i
      · subst h; simp
      · simp [h]
    obtain ⟨ε, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨ε, h5, h4⟩
  let b : ℝ → B → ℝ := fun t k => if k = i then 1 else if k = j then t else ε
  have hb : Continuous b := continuous_pi fun k => by show Continuous fun t : ℝ => if k = i then (1 : ℝ) else if k = j then t else ε; split_ifs <;> fun_prop
  have b0 : ∀ t : ℝ, 0 ≤ t → ∀ k, 0 ≤ b t k := fun t ht k => by show 0 ≤ if k = i then (1 : ℝ) else if k = j then t else ε; split_ifs; exacts [zero_le_one, ht, he1.le]
  have b1 : ∀ t : ℝ, 0 < t → b t ∈ Orth B := fun t ht k => by show 0 < if k = i then (1 : ℝ) else if k = j then t else ε; split_ifs; exacts [one_pos, ht, he1]
  have b2 : b 0 j = 0 := by show (if j = i then (1 : ℝ) else if j = j then 0 else ε) = 0; simp [hij.symm]
  have b3 : ∀ k, b 0 k = 0 → k = j := fun k hk => by
    by_contra h
    have : b 0 k = if k = i then 1 else ε := by show (if k = i then (1 : ℝ) else if k = j then 0 else ε) = _; simp [h]
    rw [this] at hk; split_ifs at hk; exacts [one_ne_zero hk, he1.ne' hk]
  let a : ℝ → VC cs := fun t => fp cs fun k => (b t k : ℂ) * z
  have ha : Continuous a := (fp_cont cs).comp (continuous_pi fun k => (Complex.continuous_ofReal.comp ((continuous_apply k).comp hb)).mul continuous_const)
  let z₀ := mv cs s (Y (b 0))
  have q0 := y3 (b 0) (b0 0 le_rfl)
  have r1 : ∀ k, ro cs (simpleRoot k) z₀ = (Complex.exp s).re * ro cs (simpleRoot k) (Y (b 0)) := fun k => by rw [(ro_mv cs _ _ _).1, (q0 k).1, mul_zero, sub_zero]
  have r2 : ∀ k, 0 ≤ ro cs (simpleRoot k) z₀ := fun k => by rw [r1]; exact mul_nonneg hs1.le (q0 k).2.1
  have r3 : ∀ k, ro cs (simpleRoot k) z₀ = 0 → k = j := fun k hk => by
    rw [r1] at hk; exact b3 k ((q0 k).2.2.1 ((mul_eq_zero.1 hk).resolve_left hs1.ne'))
  have r4 : ro cs (simpleRoot j) (Y (b 0)) = 0 := (q0 j).2.2.2 b2
  have r5 : ro cs (simpleRoot j) z₀ = 0 := by rw [r1, r4, mul_zero]
  have r6 : io cs (simpleRoot j) z₀ = 0 := by rw [(ro_mv cs _ _ _).2, (q0 j).1, r4]; simp
  have hsj : cs.simple j • vray cs χ st m (pf χ st 0 0 i) = vray cs χ st m (pf χ st 0 0 i) := by
    rw [vray_pf hM hst]; exact fix_of cs (by rw [ro_fps, Pi.single_eq_of_ne hij.symm]; simp) (by rw [io_fps, Pi.single_eq_of_ne hij.symm]; simp)
  obtain ⟨xb, hxb⟩ : ∃ xb : B →₀ ℝ, IsCh M xb := by
    refine ⟨∑ k, (1 : ℝ) • TWM.fundW M k, fun k => ?_⟩
    rw [form_fp cs, Finset.sum_eq_single k (fun l _ hl => by simp [simpleRoot, Ne.symm hl]) (by simp)]; simp [simpleRoot]
  have ev : ∀ {f : ℝ → VC cs} {l : VC cs}, Tendsto f (𝓝[Ici 0] 0) (𝓝 l) → Tendsto f (𝓝[>] 0) (𝓝 l) := fun h => h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine wall (a := a) (z := fun t => mv cs s (Y (b t))) (a₀ := a 0) (z₀ := z₀) hxb hG.cov hG.winv hS1 j hΘ.reg (hΘ.inv _ hsj) hUo hU hE ((ha.tendsto 0).mono_left nhdsWithin_le_nhds) he2
    (fix_of cs (by rw [ro_fps, b2]; simp) (by rw [io_fps, b2]; simp)) (ev ?_) (fun u hu hne => ?_) r5 r6 (fun w hw => stab_wall cs r2 r3 w hw) (fix_of cs r5 r6) (fun t ht => hs2 _ (b1 t ht)) fun t ht => hs3 _ (b1 t ht)
  · have h1 : ContinuousOn (fun t => Y (b t)) (Ici 0) := y1.comp hb.continuousOn fun t ht => b0 t ht
    have h2 : Continuous fun e : VC cs => mv cs s e := (mv_cont cs).comp (continuous_const.prodMk continuous_id)
    exact (h2.tendsto _).comp (h1 0 (mem_Ici.2 le_rfl))
  · obtain ⟨k, h3, h4⟩ := supp_ne cs hu hne
    exact pos_of cs hu r2 h4 (lt_of_le_of_ne (r2 k) fun h => h3 (r3 k h.symm))

/-- **LIFT** for the levels `m ≥ 2` -/
theorem lift_core (hM : IsIrreducible M) (hB : 2 ≤ Fintype.card B) (hm2 : 2 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hb : IsBelts cs χ st m R Hb)
    (hv : ∀ v, IsPl χ v → ∃ Θ, VChart cs χ st m R Hb v Θ) (hG : IsCov cs χ st m R T G) (hS : Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb T) :
    ∃ Φ : Reg cs ≃ₜ Reg cs, IsPerReg cs χ st m Φ ∧ (∀ e, G (Φ e) = oc cs e) ∧ SeesBelts cs χ st m Hb Φ := by
  classical
  obtain ⟨d, S, Y, s1, s2, s3, s5, s4⟩ := sect hM hB hm2 hst hb hv hG hS
  obtain ⟨xb, hxb⟩ : ∃ xb : B →₀ ℝ, IsCh M xb := by
    refine ⟨∑ k, (1 : ℝ) • TWM.fundW M k, fun k => ?_⟩
    rw [form_fp cs, Finset.sum_eq_single k (fun l _ hl => by simp [simpleRoot, Ne.symm hl]) (by simp)]; simp [simpleRoot]
  obtain ⟨f, f1, f2, f3, f4⟩ := sectionE_ex (fun w => continuous_const_smul w) hG.winv hG.cov hxb s1 s2
  have inj : Function.Injective f := fun e e' h => by
    obtain ⟨g, hg⟩ := (oc_eq cs).1 ((f2 e).symm.trans ((congrArg G h).trans (f2 e')))
    have h1 : e = g • e' := Subtype.ext hg.symm
    have h2 : g • f e' = f e' := by rw [← f3, ← h1, h]
    rw [h1, reg_free hM χ h2, one_smul]
  have lh : IsLocalHomeomorph f := IsLocalHomeomorph.of_comp (g := G) (f := f) (by rw [show G ∘ f = oc cs from funext f2]; exact HOLREGM.oc_lho hM χ) hG.cov.isLocalHomeomorph f1
  have sur : Function.Surjective f := fun z => by
    let e₁ : Reg cs := S (toVC cs (xb, 0))
    have hc : IsConnected (Reg cs) := ⟨⟨e₁.1, e₁.2⟩, by have := CLAVERAGE.reg_loc cs isOpen_univ convex_univ; rwa [Set.univ_inter] at this⟩
    have hpc := (CLFOLDOPP.isOpen_reg cs).isConnected_iff_isPathConnected.1 hc
    have : PathConnectedSpace (Reg cs) := isPathConnected_iff_pathConnectedSpace.1 hpc
    let γ : Path (f e₁) z := PathConnectedSpace.somePath _ _
    let q : C(ℝ, Orb cs) := ⟨fun t => G (γ.extend t), hG.cov.continuous.comp γ.continuous_extend⟩
    obtain ⟨F, ⟨F1, F2⟩, -⟩ := (CLDISC.oc_cov hM χ).existsUnique_continuousMap_lifts q 0 e₁ (by show oc cs e₁ = G (γ.extend 0); rw [γ.extend_zero, f2])
    have h := hG.cov.eq_of_comp_eq (g₁ := fun t => f (F t)) (g₂ := fun t => γ.extend t) (f1.comp F.continuous) γ.continuous_extend (funext fun t => (f2 _).trans (congrFun F2 t)) 0 (by rw [F1, γ.extend_zero])
    exact ⟨F 1, by have := congrFun h 1; rwa [γ.extend_one] at this⟩
  let Φ : Reg cs ≃ₜ Reg cs := (Equiv.ofBijective f ⟨inj, sur⟩).toHomeomorphOfContinuousOpen f1 lh.isOpenMap
  have hΦ : ∀ e, Φ e = f e := fun e => rfl
  have hc1 : ∀ v (hv : v ∈ Orth B), (f ⟨Y v, CT_reg cs (s3 v hv).1⟩).1 = fp cs fun j => (v j : ℂ) := fun v hv => by rw [f4 _ (s3 v hv).1]; exact (s3 v hv).2
  refine ⟨Φ, ⟨f3, fun e C y g A x hA hx hw => ?_, fun e => ?_⟩, f2, fun s y g A x hA hx e w hw hp p hpl hpw => ?_⟩
  · obtain ⟨g, h1, -, h2⟩ := hG.flat (Φ e) e (f2 e) C y g A x hA hx hw
    refine ⟨g, ?_, h1.1, h1.2, fun k hk => SOLM.sol_span cs χ m (CLMAXI.reg_ne e) hk h1.1 h1.2⟩
    have t : Tendsto (fun e' => (Φ e', e')) (𝓝 e) (𝓝 (Φ e, e)) := (Φ.continuous.prodMk continuous_id).tendsto e
    filter_upwards [t.eventually h2] with e' h3
    exact h3 (f2 e')
  · show InC cs e.1 ↔ InC cs (Φ e).1
    constructor
    · intro he
      obtain ⟨v, hv, h⟩ := s4 _ he
      rw [inC_fp]; refine ⟨v, hv, ?_⟩
      rw [← hc1 v hv, hΦ]; congr 2; exact Subtype.ext h
    · intro he
      obtain ⟨v, hv, h⟩ := (inC_fp cs _).1 he
      have h1 : e = ⟨Y v, CT_reg cs (s3 v hv).1⟩ := inj (Subtype.ext (by rw [hc1 v hv, ← h, hΦ]))
      rw [h1]; exact s5 v hv
  · rw [← belt_val hM hm2 hst hG hS hA hx hw hp hpl hpw]; exact f2 e

/-- **UNIT_LIFT holds for the levels `m ≥ 2`** -/
theorem unitProof_LIFTM : ODDPLAN.UNIT_LIFT fun m => 2 ≤ m := by
  intro B W _ _ M _ _ cs hM hB χ m hm2 st hst R Hb hb hv T G hG hS
  exact lift_core hM hB hm2 hst hb hv hG hS

/-- the form that the plan uses -/
theorem unitProof_LIFTM_odd : ODDPLAN.UNIT_LIFT fun m => Odd m ∧ 2 ≤ m := by
  intro B W _ _ M _ _ cs hM hB χ m hm
  exact unitProof_LIFTM B W M cs hM hB χ m hm.2

end Fn

end LIFTM

end
