/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.AtPosEq

@[expose] public section

/-!
# Sections of a flat map over a box

Setting. `P` is a pair of linked fans on a real space `E` (`FLATCHARTS.PM`): each point has coordinates `ψ` and `φ` on a linked pair `(A, B)` of facets. `K` is an open convex set of pairs (real part, imaginary part), `β` an injective continuous map on `K`, and `G` a map on `E` that near each point off the mirrors is `β` of a real linear image of the flat chart (`Dat`). `GA A f` says that `G = β ∘ (chart at A read in the frame f)` on the whole open tube of `A`, where the values are in `K`.

HAND PROOF.
1. (`push`, `push_tend`) If `z` is in the cone of `(A, B)`, add `ε` times the sum of all rays of the cone. The new point has all coordinates positive and tends to `z` for `ε → 0`.
2. (`GA.tr`, `GA.move`) At such a point near `z` the chart at `A` and the chart at `B` agree up to the exchange of the two parts and the change of the frame by the matrix `G`. The tube lemma extends the formula to the tube of `B`. Two such steps lead from `A` to a neighbour `A'` with the same `B`, and the value of the chart at `z` does not change.
3. (`GA.cl`, `GA.uniq`) By continuity along `z + εv` the formula for `G` holds on the walls too, off the mirrors. Two frames for the same facet agree near an inner point, because `β` is injective, so they are equal.
4. (`start`, `locinj`, `lifts`) The local form of `G` gives a frame at each point of an open tube. The flat chart is a local homeomorphism off the mirrors, so `G` is injective near such a point. So the set where two lifts of one map agree is open and closed, and two lifts on a connected set that agree at one point are equal.
5. (`sec0`) Let `z₀` have all `φ` positive on `B₀`, and `G z₀ = β w₀`. Keep the second part `w₀.2` and move the first part: the inverse chart at `B₀` gives a path of points `X'(r)`, `r ∈ K₁`. Then for each `r` keep `r` and move the second part in `K₂` with the inverse chart at a facet `A` at `X'(r)`. Condition `Mir` keeps all these points off the mirrors. By step 4 and the convexity of `K₂`, the results for different `A` agree, so they give one continuous section `F` over `K₁ × K₂` with `G ∘ F = β` and `F w₀ = z₀`.
6. (`sec`) For a general `z₀` off the mirrors move by step 1 to a near point with positive coordinates, take the section of step 5 there, and use the local injectivity to see that it passes through `z₀`.

FIDELITY. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace COVA

open FLATCHARTS FLATCHARTS.PM

section Top

variable {X E T U : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

variable [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] [TopologicalSpace U] [T2Space U]

variable {P : PM X E} {K : Set (T × T)} {β : T × T → U} {G : E → U}

/-- move into the open cone of a pair -/
theorem push {z : E} {A B : Finset X} (h : P.At z A B) : ∃ v : E, ∀ ε : ℝ, 0 < ε → P.At (z + ε • v) A B ∧ (∀ a ∈ A, 0 < P.psi (z + ε • v) a) ∧ ∀ b ∈ B, 0 < P.phi (z + ε • v) b := by
  classical
  refine ⟨∑ a ∈ A, P.r1 a + ∑ b ∈ B, P.r2 b, fun ε hε => ?_⟩
  have h1 := P.uni h.1 (fun i => P.psi z i + if i ∈ A then ε else 0) (fun i => P.phi z i + if i ∈ B then ε else 0)
    (fun i => add_nonneg (P.psi0 z i) (by split_ifs; exacts [hε.le, le_rfl])) (fun i => add_nonneg (P.phi0 z i) (by split_ifs; exacts [hε.le, le_rfl]))
    (fun i hi => by simp only [if_neg hi, add_zero]; exact h.2.1 i hi) (fun i hi => by simp only [if_neg hi, add_zero]; exact h.2.2 i hi) (z + ε • (∑ a ∈ A, P.r1 a + ∑ b ∈ B, P.r2 b)) (by
      have k1 : ∑ a ∈ A, (P.psi z a + if a ∈ A then ε else 0) • P.r1 a = ∑ a ∈ A, P.psi z a • P.r1 a + ε • ∑ a ∈ A, P.r1 a := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha, add_smul]
      have k2 : ∑ a ∈ B, (P.phi z a + if a ∈ B then ε else 0) • P.r2 a = ∑ a ∈ B, P.phi z a • P.r2 a + ε • ∑ a ∈ B, P.r2 a := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha, add_smul]
      rw [k1, k2, smul_add]
      nth_rewrite 1 [h.eq]
      abel)
  refine ⟨⟨h.1, fun i hi => ?_, fun i hi => ?_⟩, fun a ha => ?_, fun b hb => ?_⟩
  · rw [h1.1]; simp only [if_neg hi, add_zero]; exact h.2.1 i hi
  · rw [h1.2]; simp only [if_neg hi, add_zero]; exact h.2.2 i hi
  · rw [h1.1]; simp only [if_pos ha]; exact add_pos_of_nonneg_of_pos (P.psi0 z a) hε
  · rw [h1.2]; simp only [if_pos hb]; exact add_pos_of_nonneg_of_pos (P.phi0 z b) hε

omit [T2Space E] in
theorem push_tend (z v : E) : Tendsto (fun ε : ℝ => z + ε • v) (𝓝[>] 0) (𝓝 z) := by
  have : Continuous fun t : ℝ => z + t • v := by fun_prop
  have h2 := this.tendsto 0
  rw [zero_smul, add_zero] at h2
  exact h2.mono_left nhdsWithin_le_nhds

theorem GA.tr (D : Dat P K β G) {A B : Finset X} {f : X → T} {z : E} (h : GA P K β G A f) (hz : P.At z A B) (hK : cA P A f z ∈ K) :
    GA P.dual (Prod.swap ⁻¹' K) (β ∘ Prod.swap) G B (tr P A f) := by
  obtain ⟨v, hv⟩ := push hz
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), cA P A f (z + ε • v) ∈ K := (((cA_cont D A f).tendsto z).comp (push_tend z v)).eventually_mem (D.Ko.mem_nhds hK)
  obtain ⟨ε, h2, hε⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨h3, h4, h5⟩ := hv ε hε
  refine tube (P := P.dual) D.dual (P.lkF hz.1).2 (Bj_tr hz.1 h.bj) (z₁ := z + ε • v) h5 (by rw [cA_tr h3]; exact h2) ?_
  have e1 : ∀ᶠ z' in 𝓝 (z + ε • v), ∀ a ∈ A, 0 < P.psi z' a := (Filter.eventually_all_finset _).2 fun a ha => (D.c1 a).continuousAt.eventually_const_lt (h4 a ha)
  have e2 : ∀ᶠ z' in 𝓝 (z + ε • v), ∀ b ∈ B, 0 < P.phi z' b := (Filter.eventually_all_finset _).2 fun b hb => (D.c2 b).continuousAt.eventually_const_lt (h5 b hb)
  filter_upwards [e1, e2, (cA_cont D A f).continuousAt.eventually_mem (D.Ko.mem_nhds h2)] with z' a1 a2 a3
  obtain ⟨B', hB'⟩ := at_pos h.mem a1
  have e3 : B' = B := at_pos_eq (P := P.dual) (P.lkF hz.1).2 a2 ((At_dual P).2 hB')
  subst e3
  rw [cA_tr hB', h.eq z' a1 a3]; rfl

/-- the frame goes from a facet at `z` to a neighbour with the same second member -/
theorem GA.move (D : Dat P K β G) {A A' B : Finset X} {f : X → T} {z : E} (h : GA P K β G A f) (hz : P.At z A B) (hz' : P.At z A' B) (hK : cA P A f z ∈ K) :
    GA P K β G A' (COVA.tr P.dual B (COVA.tr P A f)) ∧ cA P A' (COVA.tr P.dual B (COVA.tr P A f)) z = cA P A f z := by
  have e1 := cA_tr hz f
  have h1 := h.tr D hz hK
  have h2 := h1.tr (P := P.dual) D.dual (A := B) (B := A') (z := z) ((At_dual P).2 hz') (by rw [e1]; exact hK)
  refine ⟨h2, ?_⟩
  have e2 := cA_tr (P := P.dual) (A := B) (B := A') ((At_dual P).2 hz') (COVA.tr P A f)
  exact e2.trans (by rw [e1, Prod.swap_swap])

/-- the formula holds also on the walls, off the mirrors -/
theorem GA.cl (D : Dat P K β G) {A B : Finset X} {f : X → T} {z : E} (h : GA P K β G A f) (hz : P.At z A B) (hK : cA P A f z ∈ K) (hO : P.Off z) : G z = β (cA P A f z) := by
  obtain ⟨v, hv⟩ := push hz
  have t0 := push_tend z v
  have t1 := (D.gc z hO).tendsto.comp t0
  have t2 := (((D.bc.continuousAt (D.Ko.mem_nhds hK)).tendsto).comp ((cA_cont D A f).tendsto z)).comp t0
  refine tendsto_nhds_unique_of_eventuallyEq t1 t2 ?_
  filter_upwards [self_mem_nhdsWithin, (((cA_cont D A f).tendsto z).comp t0).eventually_mem (D.Ko.mem_nhds hK)] with ε a1 a2
  exact h.eq _ (hv ε a1).2.1 a2

theorem GA.uniq (D : Dat P K β G) {A B : Finset X} {f f' : X → T} {z : E} (h : GA P K β G A f) (h' : GA P K β G A f') (hz : P.At z A B) (hK : cA P A f z ∈ K) (hK' : cA P A f' z ∈ K) : ∀ a ∈ A, f a = f' a := by
  obtain ⟨v, hv⟩ := push hz
  have t0 := push_tend z v
  obtain ⟨ε, a1, a2, a3⟩ := (((((cA_cont D A f).tendsto z).comp t0).eventually_mem (D.Ko.mem_nhds hK)).and
    ((((cA_cont D A f').tendsto z).comp t0).eventually_mem (D.Ko.mem_nhds hK') |>.and self_mem_nhdsWithin)).exists
  obtain ⟨b1, b2, -⟩ := hv ε a3
  obtain ⟨j, κ, j1, -, j2, j3⟩ := jex D h.mem
  set z₁ := z + ε • v
  have hpos : ∀ᶠ q : (A → ℝ) × (A → ℝ) in 𝓝 (Q P A z₁), ∀ a, 0 < q.1 a :=
    eventually_all.2 fun a => ((continuous_apply a).comp continuous_fst).continuousAt.eventually_const_lt (b2 a a.2)
  have h1 : MM A f = MM A f' := lin_eq (q := Q P A z₁) (by
    have m1 := (MM_cont A f).continuousAt.eventually_mem (D.Ko.mem_nhds (show MM A f (Q P A z₁) ∈ K by rw [← cA_Q]; exact a1))
    have m2 := (MM_cont A f').continuousAt.eventually_mem (D.Ko.mem_nhds (show MM A f' (Q P A z₁) ∈ K by rw [← cA_Q]; exact a2))
    filter_upwards [hpos, m1, m2] with q c1 c2 c3
    have h5 := (j2 q fun a => (c1 a).le).2.1
    have h6 : ∀ a ∈ A, 0 < P.psi (j q) a := fun a ha => (c1 ⟨a, ha⟩).trans_eq (congrFun (congrArg Prod.fst h5) ⟨a, ha⟩).symm
    have e1 := h.eq (j q) h6 (by rw [cA_Q, h5]; exact c2)
    have e2 := h'.eq (j q) h6 (by rw [cA_Q, h5]; exact c3)
    rw [cA_Q, h5] at e1 e2
    exact D.inj c2 c3 (e1.symm.trans e2))
  intro a ha
  have h2 := congrArg Prod.fst (LinearMap.congr_fun h1 (Pi.single ⟨a, ha⟩ 1, 0))
  have h3 : ∀ f : X → T, (MM A f (Pi.single ⟨a, ha⟩ 1, 0)).1 = f a := fun f => by
    show NL A f (Pi.single ⟨a, ha⟩ 1) = f a
    rw [NL_ap, Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, one_smul]
  rwa [h3, h3] at h2

/-- a frame at a point of the open tube -/
theorem start (D : Dat P K β G) {A : Finset X} (hA : A ∈ P.F) {z : E} (hz : ∀ a ∈ A, 0 < P.psi z a) {w : T × T} (hw : w ∈ K) (e : G z = β w) : ∃ f, GA P K β G A f ∧ cA P A f z = w := by
  obtain ⟨B, hB⟩ := at_pos hA hz
  obtain ⟨f, h1, h2, h3⟩ := D.loc z (off_pos hA hz) w hw e A B hB
  have key : ∀ z', (∀ a ∈ A, 0 < P.psi z' a) → ((∑ a ∈ A, (∑ b ∈ B, P.g A a b * P.re B z' b) • f a, ∑ a ∈ A, P.im A z' a • f a) : T × T) = cA P A f z' := fun z' hz' => by
    obtain ⟨B', hB'⟩ := at_pos hA hz'
    exact Prod.ext (Finset.sum_congr rfl fun a ha => by rw [← psi_re' hB.1 hB'.2.1 ha]) rfl
  rw [key z hz] at h2
  refine ⟨f, tube D hA h1 hz (by rw [h2]; exact hw) ?_, h2⟩
  filter_upwards [h3, (Filter.eventually_all_finset A).2 fun a ha => (D.c1 a).continuousAt.eventually_const_lt (hz a ha)] with z' a1 a2
  rw [a1, key z' a2]

/-- `G` is injective near each point off the mirrors -/
theorem locinj (D : Dat P K β G) {z : E} (hO : P.Off z) {w : T × T} (hw : w ∈ K) (e : G z = β w) : ∃ N ∈ 𝓝 z, Set.InjOn G N := by
  obtain ⟨A, B, hz⟩ := P.at_ex z
  obtain ⟨f, h1, h2, h3⟩ := D.loc z hO w hw e A B hz
  obtain ⟨H, k1, k2, -⟩ := flat_homeo hO D.c1 D.c2 hz
  let ω : E → T × T := fun z' => (∑ a ∈ A, (∑ b ∈ B, P.g A a b * P.re B z' b) • f a, ∑ a ∈ A, P.im A z' a • f a)
  have hc : Continuous ω := by
    have r1 : ∀ b, Continuous fun z => P.re B z b := fun b => by unfold PM.re; exact continuous_finsetSum _ fun a _ => continuous_const.mul (D.c1 a)
    have r2 : ∀ a, Continuous fun z => P.im A z a := fun a => by unfold PM.im; exact continuous_finsetSum _ fun b _ => continuous_const.mul (D.c2 b)
    exact (continuous_finsetSum _ fun a _ => (continuous_finsetSum _ fun b _ => continuous_const.mul (r1 b)).smul continuous_const).prodMk (continuous_finsetSum _ fun a _ => (r2 a).smul continuous_const)
  have h4 : ∀ᶠ z' in 𝓝 z, ω z' ∈ K := hc.continuousAt.eventually_mem (D.Ko.mem_nhds (by show ω z ∈ K; rw [show ω z = w from h2]; exact hw))
  refine ⟨_, (h3.and (h4.and (H.open_source.mem_nhds k1))), ?_⟩
  rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ hxy
  have h5 : ω x = ω y := D.inj x2 y2 (x1.symm.trans (hxy.trans y1))
  refine H.injOn x3 y3 ?_
  rw [k2, k2]
  have h6 : (fun a : A => ∑ b ∈ B, P.g A a b * P.re B x b) = fun a : A => ∑ b ∈ B, P.g A a b * P.re B y b := h1.1 (by
    rw [NL_ap, NL_ap, Finset.sum_coe_sort A fun a => (∑ b ∈ B, P.g A a b * P.re B x b) • f a, Finset.sum_coe_sort A fun a => (∑ b ∈ B, P.g A a b * P.re B y b) • f a]
    exact congrArg Prod.fst h5)
  have h7 : (fun a : A => P.im A x a) = fun a : A => P.im A y a := h1.1 (by
    rw [NL_ap, NL_ap, Finset.sum_coe_sort A fun a => P.im A x a • f a, Finset.sum_coe_sort A fun a => P.im A y a • f a]
    exact congrArg Prod.snd h5)
  funext a
  unfold QF
  rw [congrFun h6 a, congrFun h7 a]

/-- two lifts of one map that agree at one point are equal -/
theorem lifts (D : Dat P K β G) {Y : Type} [TopologicalSpace Y] {S : Set Y} (hS : IsPreconnected S) {a b : Y → E} (ha : ContinuousOn a S) (hb : ContinuousOn b S) (ho : ∀ t ∈ S, P.Off (a t))
    (he : ∀ t ∈ S, G (a t) = G (b t)) (hK : ∀ t ∈ S, ∃ w ∈ K, G (a t) = β w) {t₀ : Y} (h0 : t₀ ∈ S) (h1 : a t₀ = b t₀) : ∀ t ∈ S, a t = b t := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have ca := continuousOn_iff_continuous_restrict.1 ha
  have cb := continuousOn_iff_continuous_restrict.1 hb
  have hcl : IsClopen {t : S | S.restrict a t = S.restrict b t} := by
    refine ⟨isClosed_eq ca cb, isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
    have ht : a t = b t := ht
    obtain ⟨w, hw, e⟩ := hK t t.2
    obtain ⟨N, hN, hi⟩ := locinj D (ho t t.2) hw e
    filter_upwards [ca.continuousAt.eventually_mem hN, cb.continuousAt.eventually_mem (show N ∈ 𝓝 (b t) by rw [← ht]; exact hN)] with t' a1 a2
    exact hi a1 a2 (he t' t'.2)
  have h2 := hcl.eq_univ ⟨⟨t₀, h0⟩, h1⟩
  intro t ht
  have : (⟨t, ht⟩ : S) ∈ {t : S | S.restrict a t = S.restrict b t} := h2 ▸ Set.mem_univ _
  exact this

/-- the condition at the mirrors: a frame formula never reaches a point on a mirror -/
def Mir (P : PM X E) (K : Set (T × T)) (β : T × T → U) (G : E → U) : Prop := ∀ A f z B, GA P K β G A f → P.At z A B → cA P A f z ∈ K → P.Off z

variable {K₁ K₂ : Set T}

/-- **the section over the box**, from a point in an open cone of the second family -/
theorem sec0 (D : Dat P (K₁ ×ˢ K₂) β G) (hK₂ : Convex ℝ K₂) (hM : Mir P (K₁ ×ˢ K₂) β G) {z₀ : E} {A₀ B₀ : Finset X} (hz : P.At z₀ A₀ B₀) (hφ : ∀ b ∈ B₀, 0 < P.phi z₀ b) {w₀ : T × T} (hw : w₀ ∈ K₁ ×ˢ K₂)
    (e : G z₀ = β w₀) : ∃ F : T × T → E, ContinuousOn F (K₁ ×ˢ K₂) ∧ F w₀ = z₀ ∧ ∀ w ∈ K₁ ×ˢ K₂, P.Off (F w) ∧ G (F w) = β w := by
  classical
  have hB₀ := (P.lkF hz.1).2
  obtain ⟨g, hg, hgv⟩ := start (P := P.dual) D.dual (A := B₀) hB₀ (z := z₀) hφ (w := w₀.swap) hw e
  obtain ⟨j, κ, j1, -, j2, j3⟩ := jex (P := P.dual) D.dual (A := B₀) hB₀
  let N : (B₀ → ℝ) ≃L[ℝ] T := (LinearEquiv.ofBijective (NL B₀ g) hg.bj).toContinuousLinearEquiv
  have hN : ∀ q, N q = NL B₀ g q := fun q => rfl
  let q₀ := Q P.dual B₀ z₀
  have v1 : NL B₀ g q₀.1 = w₀.2 := by have := congrArg Prod.fst hgv; rw [cA_Q] at this; exact this
  have v2 : NL B₀ g q₀.2 = w₀.1 := by have := congrArg Prod.snd hgv; rw [cA_Q] at this; exact this
  let X' : T → E := fun r => j (q₀.1, N.symm r)
  have hXc : Continuous X' := j1.comp (continuous_const.prodMk N.symm.continuous)
  have hX : ∀ r, (∃ A, P.At (X' r) A B₀) ∧ cA P.dual B₀ g (X' r) = (w₀.2, r) := fun r => by
    obtain ⟨⟨A, hA⟩, h2, -⟩ := j2 (q₀.1, N.symm r) fun b => (hφ b b.2).le
    refine ⟨⟨A, (At_dual P).1 hA⟩, ?_⟩
    rw [cA_Q, h2]
    refine Prod.ext v1 ?_
    show NL B₀ g (N.symm r) = r
    rw [← hN]; exact N.apply_symm_apply r
  have hX0 : X' w₀.1 = z₀ := by
    have h2 : N.symm w₀.1 = q₀.2 := by rw [← v2, ← hN]; exact N.symm_apply_apply _
    show j (q₀.1, N.symm w₀.1) = z₀
    rw [h2]; exact j3 z₀ A₀ ((At_dual P).2 hz)
  let f : X → T := tr P.dual B₀ g
  have hGA : ∀ r ∈ K₁, ∀ A, P.At (X' r) A B₀ → GA P (K₁ ×ˢ K₂) β G A f ∧ cA P A f (X' r) = (r, w₀.2) := fun r hr A hA => by
    have h2 := hg.tr (P := P.dual) D.dual (A := B₀) (B := A) (z := X' r) ((At_dual P).2 hA) (by rw [(hX r).2]; exact ⟨hr, hw.2⟩)
    refine ⟨h2, ?_⟩
    have e2 := cA_tr (P := P.dual) (A := B₀) (B := A) ((At_dual P).2 hA) g
    exact e2.trans (by rw [(hX r).2]; rfl)
  have hζ : ∀ A : Finset X, ∃ ζ : T × T → E, Continuous ζ ∧ ∀ r ∈ K₁, P.At (X' r) A B₀ → (∀ s, (∃ B, P.At (ζ (r, s)) A B) ∧ cA P A f (ζ (r, s)) = (r, s)) ∧ ζ (r, w₀.2) = X' r := fun A => by
    by_cases hA : ∃ r ∈ K₁, P.At (X' r) A B₀
    · obtain ⟨r₁, hr₁, hA₁⟩ := hA
      obtain ⟨hf, -⟩ := hGA r₁ hr₁ A hA₁
      obtain ⟨i, κ', i1, -, i2, i3⟩ := jex D hf.mem
      let L : (A → ℝ) ≃L[ℝ] T := (LinearEquiv.ofBijective (NL A f) hf.bj).toContinuousLinearEquiv
      have q1 : Continuous fun w : T × T => fun a : A => P.psi (X' w.1) a := continuous_pi fun a => (D.c1 a).comp (hXc.comp continuous_fst)
      have q2 : Continuous fun w : T × T => L.symm w.2 := L.symm.continuous.comp continuous_snd
      refine ⟨fun w => i (fun a => P.psi (X' w.1) a, L.symm w.2), i1.comp (q1.prodMk q2), fun r hr hA => ?_⟩
      have e0 := (hGA r hr A hA).2
      rw [cA_Q] at e0
      have e1 : NL A f (fun a => P.psi (X' r) a) = r := congrArg Prod.fst e0
      have e2 : NL A f (fun a => P.im A (X' r) a) = w₀.2 := congrArg Prod.snd e0
      refine ⟨fun s => ?_, ?_⟩
      · obtain ⟨h2, h3, -⟩ := i2 (fun a => P.psi (X' r) a, L.symm s) fun a => P.psi0 _ _
        refine ⟨h2, ?_⟩
        rw [cA_Q, h3]
        exact Prod.ext e1 (L.apply_symm_apply s)
      · have h4 : L.symm w₀.2 = fun a : A => P.im A (X' r) a := by rw [← e2]; exact L.symm_apply_apply _
        show i (fun a => P.psi (X' r) a, L.symm w₀.2) = X' r
        rw [h4]; exact i3 _ B₀ hA
    · exact ⟨fun _ => z₀, continuous_const, fun r hr h => absurd ⟨r, hr, h⟩ hA⟩
  choose ζ ζ1 ζ2 using hζ
  have hgood : ∀ r ∈ K₁, ∀ A, P.At (X' r) A B₀ → ∀ s ∈ K₂, P.Off (ζ A (r, s)) ∧ G (ζ A (r, s)) = β (r, s) := fun r hr A hA s hs => by
    obtain ⟨⟨B, h2⟩, h3⟩ := (ζ2 A r hr hA).1 s
    have h4 := (hGA r hr A hA).1
    have h5 : cA P A f (ζ A (r, s)) ∈ K₁ ×ˢ K₂ := by rw [h3]; exact ⟨hr, hs⟩
    have h6 := hM A f _ B h4 h2 h5
    exact ⟨h6, by rw [h4.cl D h2 h5 h6, h3]⟩
  have hsame : ∀ r ∈ K₁, ∀ A A', P.At (X' r) A B₀ → P.At (X' r) A' B₀ → ∀ s ∈ K₂, ζ A (r, s) = ζ A' (r, s) := fun r hr A A' hA hA' =>
    lifts D hK₂.isPreconnected ((ζ1 A).comp (Continuous.prodMk_right r)).continuousOn ((ζ1 A').comp (Continuous.prodMk_right r)).continuousOn (fun s hs => (hgood r hr A hA s hs).1)
      (fun s hs => (hgood r hr A hA s hs).2.trans (hgood r hr A' hA' s hs).2.symm) (fun s hs => ⟨(r, s), ⟨hr, hs⟩, (hgood r hr A hA s hs).2⟩) hw.2 (((ζ2 A r hr hA).2).trans ((ζ2 A' r hr hA').2).symm)
  choose α hα using fun r => (hX r).1
  refine ⟨fun w => ζ (α w.1) w, ?_, ?_, fun w hw' => hgood w.1 hw'.1 _ (hα w.1) w.2 hw'.2⟩
  · intro w hw'
    refine ContinuousAt.continuousWithinAt ?_
    intro O hO
    have h2 : ∀ᶠ w' in 𝓝 w, ∀ A ∈ P.F, P.At (X' w.1) A B₀ → ζ A w' ∈ O := (Filter.eventually_all_finset _).2 fun A _ => by
      by_cases hA : P.At (X' w.1) A B₀
      · have h3 := (ζ1 A).continuousAt.eventually_mem (x := w) (s := O) (by rw [show ζ A w = ζ (α w.1) w from hsame w.1 hw'.1 A _ hA (hα w.1) w.2 hw'.2]; exact hO)
        exact h3.mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hA
    have h3 : ∀ᶠ w' : T × T in 𝓝 w, ∀ A B, P.At (X' w'.1) A B → P.At (X' w.1) A B := ((hXc.comp continuous_fst).tendsto w).eventually (near D.c1 D.c2 (X' w.1))
    have h4 : ∀ᶠ w' in 𝓝 w, ζ (α w'.1) w' ∈ O := by
      filter_upwards [h2, h3] with w' a1 a2
      exact a1 _ (P.lkF (hα w'.1).1).1 (a2 _ _ (hα w'.1))
    exact h4
  · show ζ (α w₀.1) (w₀.1, w₀.2) = z₀
    rw [(ζ2 _ w₀.1 hw.1 (hα w₀.1)).2, hX0]

/-- **the section over the box** through each point -/
theorem sec (D : Dat P (K₁ ×ˢ K₂) β G) (hK₂ : Convex ℝ K₂) (hM : Mir P (K₁ ×ˢ K₂) β G) {z₀ : E} (hO : P.Off z₀) {w₀ : T × T} (hw : w₀ ∈ K₁ ×ˢ K₂) (e : G z₀ = β w₀) :
    ∃ F : T × T → E, ContinuousOn F (K₁ ×ˢ K₂) ∧ F w₀ = z₀ ∧ ∀ w ∈ K₁ ×ˢ K₂, P.Off (F w) ∧ G (F w) = β w := by
  obtain ⟨A, B, hz⟩ := P.at_ex z₀
  obtain ⟨f, h1, h2, h3⟩ := D.loc z₀ hO w₀ hw e A B hz
  let ω : E → T × T := fun z' => (∑ a ∈ A, (∑ b ∈ B, P.g A a b * P.re B z' b) • f a, ∑ a ∈ A, P.im A z' a • f a)
  have hc : Continuous ω := by
    have r1 : ∀ b, Continuous fun z => P.re B z b := fun b => by unfold PM.re; exact continuous_finsetSum _ fun a _ => continuous_const.mul (D.c1 a)
    have r2 : ∀ a, Continuous fun z => P.im A z a := fun a => by unfold PM.im; exact continuous_finsetSum _ fun b _ => continuous_const.mul (D.c2 b)
    exact (continuous_finsetSum _ fun a _ => (continuous_finsetSum _ fun b _ => continuous_const.mul (r1 b)).smul continuous_const).prodMk (continuous_finsetSum _ fun a _ => (r2 a).smul continuous_const)
  have hω : ω z₀ = w₀ := h2
  have h4 : ∀ᶠ z' in 𝓝 z₀, ω z' ∈ K₁ ×ˢ K₂ := hc.continuousAt.eventually_mem (D.Ko.mem_nhds (by rw [hω]; exact hw))
  obtain ⟨v, hv⟩ := push hz
  have hl : Continuous fun ε : ℝ => z₀ + ε • v := by fun_prop
  have h5 : ∀ᶠ ε : ℝ in 𝓝 0, G (z₀ + ε • v) = β (ω (z₀ + ε • v)) ∧ ω (z₀ + ε • v) ∈ K₁ ×ˢ K₂ := by
    have := hl.tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.eventually (h3.and h4)
  obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff.1 h5
  have h7 : ∀ ε ∈ Set.Icc (0 : ℝ) (δ / 2), G (z₀ + ε • v) = β (ω (z₀ + ε • v)) ∧ ω (z₀ + ε • v) ∈ K₁ ×ˢ K₂ := fun ε hε => h6 (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hε.1]; linarith [hε.2])
  have hδ2 : (0 : ℝ) < δ / 2 := by linarith
  obtain ⟨k1, -, k3⟩ := hv (δ / 2) hδ2
  obtain ⟨F, F1, F2, F3⟩ := sec0 D hK₂ hM k1 k3 (h7 _ ⟨hδ2.le, le_rfl⟩).2 (h7 _ ⟨hδ2.le, le_rfl⟩).1
  have h8 := lifts D (isPreconnected_Icc (a := (0 : ℝ)) (b := δ / 2)) (a := fun ε => F (ω (z₀ + ε • v))) (b := fun ε => z₀ + ε • v)
    (F1.comp (hc.comp hl).continuousOn fun ε hε => (h7 ε hε).2) hl.continuousOn (fun ε hε => (F3 _ (h7 ε hε).2).1) (fun ε hε => (F3 _ (h7 ε hε).2).2.trans (h7 ε hε).1.symm)
    (fun ε hε => ⟨_, (h7 ε hε).2, (F3 _ (h7 ε hε).2).2⟩) (t₀ := δ / 2) ⟨hδ2.le, le_rfl⟩ F2 0 ⟨le_rfl, hδ2.le⟩
  simp only [zero_smul, add_zero, hω] at h8
  exact ⟨F, F1, h8, F3⟩

end Top

end COVA
