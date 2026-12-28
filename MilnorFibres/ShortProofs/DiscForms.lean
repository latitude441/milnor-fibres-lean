/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.DiscTopology
import MilnorFibres.ShortProofs.DiscArcs

/-!
# Two binary forms and the faces in the sphere

Lemmas for `EvenDiscFaces.lean`. `faces`: the general statement for a map `G` with binary forms as coordinates; nothing here is a sentence of the paper.

HAND PROOF. `V` is a complex plane, `ℙ(V)` its projective line, a sphere. A form of degree `κ` is an
analytic function `g` with `g(c x) = c^κ g(x)` that is a polynomial of degree at most `κ` on each
line `s x + y`.

(1) `BF.zeros`: a form with `g(x) ≠ 0` has at most `κ` zero lines. All zero lines are lines of
vectors `s x + y`, for a fixed `y` that is independent of `x`, and `s` is a root of the polynomial
`g(s x + y)`. This polynomial is not `0`: else `g(x)`, the limit of `g(x + r y) = r^κ g(r⁻¹ x + y)`
for `r → 0`, would be `0`. `BF.ex_zero`: if this polynomial is a constant and `κ ≥ 1`, the same
limit is `0`, so `g(x) = 0`; else it has a root.

(2) `Pr.half`: let `P`, `Q` be two forms of degree `κ` without a common zero, such that `P ≠ v Q`
for `|v| ≤ 1`. Put `A = {|P| < |Q|}` and `C = {|P| ≤ |Q|}` in the sphere. The quotient `P/Q` is
continuous from `C` to the closed disc. Each fibre over `v` is in the set of the zero lines of `P -
v Q`, so it has at most `κ` points. By the open mapping theorem for analytic functions the quotient
is open: if it were constant near a point, then `P - v Q` would be `0` near this point and so
everywhere (`Pr.opn`). So a point with `|P| = |Q|` is a limit of points of `A` (`Pr.near`).

(3) `pair_ex`: let `G` be a map with forms of degree `κ ≥ 1` as coordinates and with `G(x) = 0` only
for `x = 0`. Let `α` be a coordinate that is not `0`; it has finitely many zero lines. At each of
them the real linear combinations of the coordinates that are `0` are a proper subspace. A real
vector space is not a finite union of proper subspaces, so some real combination `β` has no common
zero with `α`. Put `P = α + iβ` and `Q = α - iβ`. If `P = v Q`, then at a zero of `α` one gets `v =
-1`, and then `α = 0`, which is false. So `P`, `Q` and `Q`, `P` are as in (2). Where all coordinates
of `G` are real, `P` is the conjugate of `Q`, so `|P| = |Q|`.

(4) `faces`: let `X` be a closed graph with `2κ` faces on which `G` has real values. Then `X` is in
`{|P| = |Q|}`. By the counting argument (`count`) `X` is equal to this set, each face is in `{|P| <
|Q|}` or in `{|Q| < |P|}`, and `P/Q` or `Q/P` is injective on it.

(5) `disc_walk`: for such a face the inverse of the quotient extends to a continuous map of the
closed disc onto the closure of the face (`disc_ext`). On the boundary circle the quotient is a left
inverse, so the boundary curve is an injective loop, and its points are in the graph `X`. It meets a
vertex (`Gr.vertex`). Rotate the disc such that the loop starts at this vertex; then the loop is a
closed walk in the graph (`Gr.walk`).

(6) `sphere_loc`, `sphere_compact`, `sphere_t2`: `ℙ(V)` is a quotient of `V` without `0`, so it is
locally connected; it is an image of the unit sphere, so it is compact. Two different lines, of `x`
and of `y`, are separated by the continuous function `|⟨x, z⟩|/|z|`, by the case of equality in the
inequality of Cauchy and Schwarz.

FIDELITY. This is a support file for the disc faces of Section 7.2. It states no printed result.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace DISCTOP
open Topology Set Metric Filter Projectivization
open scoped LinearAlgebra.Projectivization

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- a form of degree `κ` on `V` -/
structure BF (κ : ℕ) (g : V → ℂ) : Prop where
  of ::
  hom : ∀ (c : ℂ) x, g (c • x) = c ^ κ * g x
  ana : ∀ x, AnalyticAt ℂ g x
  pol : ∀ x y, ∃ f : Polynomial ℂ, f.natDegree ≤ κ ∧ ∀ s, f.eval s = g (s • x + y)

theorem BF.zero (κ : ℕ) : BF κ (fun _ : V => 0) := ⟨fun c x => by simp, fun x => analyticAt_const, fun x y => ⟨0, by simp, by simp⟩⟩

theorem BF.comb {κ : ℕ} {g g' : V → ℂ} (h : BF κ g) (h' : BF κ g') (c : ℂ) : BF κ fun x => g x + c * g' x := by
  refine ⟨fun d x => by rw [h.hom, h'.hom]; ring, fun x => (h.ana x).add (analyticAt_const.mul (h'.ana x)), fun x y => ?_⟩
  obtain ⟨f, h1, h2⟩ := h.pol x y
  obtain ⟨f', h1', h2'⟩ := h'.pol x y
  refine ⟨f + Polynomial.C c * f', (Polynomial.natDegree_add_le _ _).trans (max_le h1 ((Polynomial.natDegree_C_mul_le _ _).trans h1')), fun s => ?_⟩
  simp [h2, h2']

theorem BF.sum {κ : ℕ} {ι : Type} (S : Finset ι) (c : ι → ℂ) {G : V → ι → ℂ} (h : ∀ i, BF κ fun x => G x i) : BF κ fun x => ∑ i ∈ S, c i * G x i := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using BF.zero κ
  | insert i S hi ih =>
    have := ih.comb (h i) (c i)
    refine cast (congrArg (BF κ) (funext fun x => ?_)) this
    rw [Finset.sum_insert hi, add_comm]

theorem BF.cont {κ : ℕ} {g : V → ℂ} (h : BF κ g) : Continuous g := continuous_iff_continuousAt.2 fun x => (h.ana x).continuousAt

theorem split (h2 : Module.finrank ℂ V = 2) {z : V} (hz : z ≠ 0) : ∃ (l : V →ₗ[ℂ] ℂ) (y : V), l y = 1 ∧ l z = 0 ∧ ∀ x, l x = 0 → ∃ c : ℂ, x = c • z := by
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℂ {z})
  rw [h2, finrank_span_singleton hz] at h1
  let e : (V ⧸ Submodule.span ℂ {z}) ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self]; omega)
  have hk : LinearMap.ker (e.toLinearMap ∘ₗ Submodule.mkQ _) = Submodule.span ℂ {z} := by rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (e.symm 1)
  refine ⟨e.toLinearMap ∘ₗ Submodule.mkQ _, y, by simp only [LinearMap.comp_apply, hy]; simp, ?_, fun x hx => ?_⟩
  · have : z ∈ LinearMap.ker (e.toLinearMap ∘ₗ Submodule.mkQ (Submodule.span ℂ {z})) := by rw [hk]; exact Submodule.mem_span_singleton_self z
    exact this
  · have : x ∈ LinearMap.ker (e.toLinearMap ∘ₗ Submodule.mkQ (Submodule.span ℂ {z})) := hx
    rw [hk] at this
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨c, hc.symm⟩

theorem BF.lim {κ : ℕ} {g : V → ℂ} (h : BF κ g) (x y : V) : Tendsto (fun r : ℝ => g (x + (r : ℂ) • y)) (𝓝[≠] 0) (𝓝 (g x)) := by
  have : Continuous fun r : ℝ => g (x + (r : ℂ) • y) := h.cont.comp (by fun_prop)
  have h1 := this.tendsto 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at h1
  exact h1.mono_left nhdsWithin_le_nhds

theorem BF.flip {κ : ℕ} {g : V → ℂ} (h : BF κ g) (x y : V) {r : ℝ} (hr : r ≠ 0) : g (x + (r : ℂ) • y) = (r : ℂ) ^ κ * g ((r : ℂ)⁻¹ • x + y) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  rw [← h.hom, smul_add, smul_smul, mul_inv_cancel₀ hr', one_smul]

/-- a form that is not zero has at most `κ` zero lines -/
theorem BF.zeros (h2 : Module.finrank ℂ V = 2) {κ : ℕ} (hκ : 1 ≤ κ) {g : V → ℂ} (h : BF κ g) (h0 : ∃ x, g x ≠ 0) :
    {l : ℙ ℂ V | g l.rep = 0}.Finite ∧ {l : ℙ ℂ V | g l.rep = 0}.ncard ≤ κ := by
  classical
  obtain ⟨x, hx⟩ := h0
  have x0 : x ≠ 0 := fun e => hx (by rw [e, ← zero_smul ℂ (0 : V), h.hom, zero_pow (by omega), zero_mul])
  obtain ⟨l, y, h3, h4, h5⟩ := split h2 x0
  obtain ⟨f, f1, f2⟩ := h.pol x y
  have f0 : f ≠ 0 := fun e => hx (by
    refine tendsto_nhds_unique (h.lim x y) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [h.flip x y hr, ← f2, e]; simp)
  have ne : ∀ s : ℂ, s • x + y ≠ 0 := fun s e => by
    have := congrArg l e; rw [map_add, map_smul, h3, h4] at this; simp at this
  have sub : {l : ℙ ℂ V | g l.rep = 0} ⊆ (fun s : ℂ => mk ℂ (s • x + y) (ne s)) '' (f.roots.toFinset : Set ℂ) := by
    intro p hp
    have hp : g p.rep = 0 := hp
    have hl : l p.rep ≠ 0 := fun e => by
      obtain ⟨c, hc⟩ := h5 _ e
      have c0 : c ≠ 0 := fun e => p.rep_nonzero (by rw [hc, e, zero_smul])
      rw [hc, h.hom] at hp
      exact (mul_ne_zero (pow_ne_zero _ c0) hx) hp
    obtain ⟨s, hs⟩ := h5 ((l p.rep)⁻¹ • p.rep - y) (by rw [map_sub, map_smul, h3, smul_eq_mul, inv_mul_cancel₀ hl, sub_self])
    have hs' : s • x + y = (l p.rep)⁻¹ • p.rep := by rw [← hs]; abel
    refine ⟨s, ?_, ?_⟩
    · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots f0, Polynomial.IsRoot, f2, hs', h.hom, hp, mul_zero]
    · conv_rhs => rw [← p.mk_rep]
      exact (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨_, hs'.symm⟩
  have fi := (f.roots.toFinset.finite_toSet).image (fun s : ℂ => mk ℂ (s • x + y) (ne s))
  refine ⟨fi.subset sub, (Set.ncard_le_ncard sub fi).trans ((Set.ncard_image_le (Finset.finite_toSet _)).trans ?_)⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans f1)

/-- a form of positive degree on a plane has a zero line -/
theorem BF.ex_zero (h2 : Module.finrank ℂ V = 2) {κ : ℕ} (hκ : 1 ≤ κ) {g : V → ℂ} (h : BF κ g) : ∃ x, x ≠ 0 ∧ g x = 0 := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨x, x0⟩ := exists_ne (0 : V)
  by_cases hx : g x = 0
  · exact ⟨x, x0, hx⟩
  obtain ⟨l, y, h3, h4, h5⟩ := split h2 x0
  obtain ⟨f, f1, f2⟩ := h.pol x y
  have ne : ∀ s : ℂ, s • x + y ≠ 0 := fun s e => by
    have := congrArg l e; rw [map_add, map_smul, h3, h4] at this; simp at this
  by_cases hd : f.degree = 0
  · refine absurd ?_ hx
    refine tendsto_nhds_unique (h.lim x y) ?_
    have e := Polynomial.eq_C_of_degree_eq_zero hd
    have t : Tendsto (fun r : ℝ => (r : ℂ) ^ κ * f.coeff 0) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => (r : ℂ) ^ κ * f.coeff 0 := by fun_prop
      have h1 := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_pow (by omega : κ ≠ 0), zero_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [h.flip x y hr, ← f2, e]; simp
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_root f hd
    exact ⟨_, ne s, by rw [← f2]; exact hs⟩

/-- two forms without a common zero, and `P` is not `vQ` for `|v| ≤ 1` -/
structure Pr (κ : ℕ) (P Q : V → ℂ) : Prop where
  of ::
  p : BF κ P
  q : BF κ Q
  no : ∀ x, x ≠ 0 → P x = 0 → Q x ≠ 0
  nc : ∀ v : ℂ, ‖v‖ ≤ 1 → ∃ x, P x ≠ v * Q x

def As (P Q : V → ℂ) : Set (ℙ ℂ V) := {l | ‖P l.rep‖ < ‖Q l.rep‖}
def Cs (P Q : V → ℂ) : Set (ℙ ℂ V) := {l | ‖P l.rep‖ ≤ ‖Q l.rep‖}
def Rs (P Q : V → ℂ) : Set (ℙ ℂ V) := {l | ‖P l.rep‖ = ‖Q l.rep‖}
def qu (P Q : V → ℂ) (l : ℙ ℂ V) : ℂ := P l.rep / Q l.rep

section Pair
variable {κ : ℕ} {P Q : V → ℂ}

theorem rep_ex {x : V} (hx : x ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ (mk ℂ x hx).rep = c • x := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ x hx
  exact ⟨a.1, a.ne_zero, ha.symm⟩

theorem Pr.mA (h : Pr κ P Q) {x : V} (hx : x ≠ 0) : mk ℂ x hx ∈ As P Q ↔ ‖P x‖ < ‖Q x‖ := by
  obtain ⟨c, c0, e⟩ := rep_ex hx
  show ‖P _‖ < ‖Q _‖ ↔ _
  rw [e, h.p.hom, h.q.hom, norm_mul, norm_mul]
  exact mul_lt_mul_iff_right₀ (norm_pos_iff.2 (pow_ne_zero _ c0))

theorem Pr.mC (h : Pr κ P Q) {x : V} (hx : x ≠ 0) : mk ℂ x hx ∈ Cs P Q ↔ ‖P x‖ ≤ ‖Q x‖ := by
  obtain ⟨c, c0, e⟩ := rep_ex hx
  show ‖P _‖ ≤ ‖Q _‖ ↔ _
  rw [e, h.p.hom, h.q.hom, norm_mul, norm_mul]
  exact mul_le_mul_iff_right₀ (norm_pos_iff.2 (pow_ne_zero _ c0))

theorem Pr.mq (h : Pr κ P Q) {x : V} (hx : x ≠ 0) : qu P Q (mk ℂ x hx) = P x / Q x := by
  obtain ⟨c, c0, e⟩ := rep_ex hx
  show P _ / Q _ = _
  rw [e, h.p.hom, h.q.hom, mul_div_mul_left _ _ (pow_ne_zero _ c0)]

theorem Pr.q0 (h : Pr κ P Q) {l : ℙ ℂ V} (hl : l ∈ Cs P Q) : Q l.rep ≠ 0 := fun e => by
  have hl : ‖P l.rep‖ ≤ ‖Q l.rep‖ := hl
  rw [e, norm_zero] at hl
  exact h.no _ l.rep_nonzero (norm_le_zero_iff.1 hl) e

/-- the quotient is an open map at each point where it has a value in the closed disc -/
theorem Pr.opn (h : Pr κ P Q) {x : V} (hx : x ≠ 0) (hC : ‖P x‖ ≤ ‖Q x‖) {U : Set (ℙ ℂ V)} (hU : IsOpen U) (hxU : mk ℂ x hx ∈ U) :
    {v | ∃ y, ∃ hy : y ≠ 0, mk ℂ y hy ∈ U ∧ Q y ≠ 0 ∧ P y / Q y = v} ∈ 𝓝 (P x / Q x) := by
  have q0 : Q x ≠ 0 := fun e => by
    rw [e, norm_zero] at hC; exact h.no x hx (norm_le_zero_iff.1 hC) e
  have an : AnalyticAt ℂ (fun y => P y / Q y) x := (h.p.ana x).div (h.q.ana x) q0
  have nQ : ∀ᶠ y in 𝓝 x, Q y ≠ 0 := h.q.cont.continuousAt.eventually_ne q0
  rcases an.eventually_constant_or_nhds_le_map_nhds with h1 | h1
  · exfalso
    set v := P x / Q x with hv
    have hv1 : ‖v‖ ≤ 1 := by rw [hv, norm_div]; exact div_le_one_of_le₀ hC (norm_nonneg _)
    obtain ⟨y, hy⟩ := h.nc v hv1
    have bf := h.p.comb h.q (-v)
    have e0 : (fun x => P x + -v * Q x) =ᶠ[𝓝 x] 0 := by
      filter_upwards [h1, nQ] with z hz hz'
      have : P z = v * Q z := (div_eq_iff hz').1 hz
      show P z + -v * Q z = 0
      rw [this]; ring
    have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := univ) (fun z _ => bf.ana z) isPreconnected_univ (mem_univ x) e0 (mem_univ y)
    exact hy (by have h3 : P y + -v * Q y = 0 := this; linear_combination h3)
  · refine h1 (Filter.mem_map.2 ?_)
    have oU : IsOpen (((↑) : {v : V // v ≠ 0} → V) '' (mk' ℂ ⁻¹' U)) := (isOpen_ne (x := (0 : V))).isOpenMap_subtype_val _ (hU.preimage continuous_mk')
    filter_upwards [oU.mem_nhds ⟨⟨x, hx⟩, hxU, rfl⟩, nQ] with y hy hy'
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z.1, z.2, hz, hy', rfl⟩

theorem Pr.half (h2 : Module.finrank ℂ V = 2) (hκ : 1 ≤ κ) (h : Pr κ P Q) : Half κ (As P Q) (Cs P Q) (qu P Q) := by
  have pr : ∀ v : ℂ, ‖v‖ ≤ 1 → {l | l ∈ Cs P Q ∧ qu P Q l = v} ⊆ {l : ℙ ℂ V | P l.rep + -v * Q l.rep = 0} := fun v hv l hl => by
    have : P l.rep = v * Q l.rep := (div_eq_iff (h.q0 hl.1)).1 hl.2
    show _ = (0 : ℂ)
    rw [this]; ring
  have zz : ∀ v : ℂ, ‖v‖ ≤ 1 → _ := fun v hv => (h.p.comb h.q (-v)).zeros h2 hκ (by
    obtain ⟨x, hx⟩ := h.nc v hv
    exact ⟨x, fun e => hx (by linear_combination e)⟩)
  have sm : ∀ l : ℙ ℂ V, l ∈ Cs P Q → (0 : ℝ) < ‖Q l.rep‖ := fun l hl => norm_pos_iff.2 (h.q0 hl)
  refine ⟨?_, ?_, fun l hl => le_of_lt (show ‖P l.rep‖ < ‖Q l.rep‖ from hl), ?_, fun l hl => ?_, fun l hl => ?_, fun U hU hUA => ?_, fun v hv => (zz v hv).1.subset (pr v hv), fun v hv => (Set.ncard_le_ncard (pr v hv) (zz v hv).1).trans (zz v hv).2⟩
  · rw [← isQuotientMap_mk'.isOpen_preimage]
    have : (mk' ℂ ⁻¹' As P Q : Set {v : V // v ≠ 0}) = {x | ‖P x.1‖ < ‖Q x.1‖} := by ext x; exact h.mA x.2
    rw [this]
    exact isOpen_lt (h.p.cont.comp continuous_subtype_val).norm (h.q.cont.comp continuous_subtype_val).norm
  · rw [← isQuotientMap_mk'.isClosed_preimage]
    have : (mk' ℂ ⁻¹' Cs P Q : Set {v : V // v ≠ 0}) = {x | ‖P x.1‖ ≤ ‖Q x.1‖} := by ext x; exact h.mC x.2
    rw [this]
    exact isClosed_le (h.p.cont.comp continuous_subtype_val).norm (h.q.cont.comp continuous_subtype_val).norm
  · intro l hl
    refine ContinuousAt.continuousWithinAt ?_
    induction l using Projectivization.ind with
    | h x hx =>
      have q0 : Q x ≠ 0 := fun e => by
        have := (h.mC hx).1 hl
        rw [e, norm_zero] at this; exact h.no x hx (norm_le_zero_iff.1 this) e
      have h3 : ContinuousAt (qu P Q ∘ (mk' ℂ : {v : V // v ≠ 0} → ℙ ℂ V)) ⟨x, hx⟩ := by
        have e : (qu P Q ∘ (mk' ℂ : {v : V // v ≠ 0} → ℙ ℂ V)) = fun x => P x.1 / Q x.1 := funext fun x => h.mq x.2
        rw [e]
        exact ((h.p.cont.comp continuous_subtype_val).continuousAt).div ((h.q.cont.comp continuous_subtype_val).continuousAt) q0
      exact (isOpenQuotientMap_mk'.continuousAt_comp_iff).1 h3
  · show ‖P l.rep / Q l.rep‖ ≤ 1
    rw [norm_div]; exact div_le_one_of_le₀ hl (norm_nonneg _)
  · show ‖P l.rep‖ < ‖Q l.rep‖ ↔ ‖P l.rep / Q l.rep‖ < 1
    rw [norm_div, div_lt_one (sm l hl)]
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨l, hl, rfl⟩
    induction l using Projectivization.ind with
    | h x hx =>
      rw [h.mq hx]
      filter_upwards [h.opn hx ((h.mA hx).1 (hUA hl)).le hU hl] with v hv
      obtain ⟨y, hy, h3, -, h4⟩ := hv
      exact ⟨_, h3, by rw [h.mq hy, h4]⟩

theorem Pr.near (h : Pr κ P Q) {l : ℙ ℂ V} (hl : l ∈ Rs P Q) {U : Set (ℙ ℂ V)} (hU : IsOpen U) (hlU : l ∈ U) : (U ∩ As P Q).Nonempty := by
  have hl' : ‖P l.rep‖ = ‖Q l.rep‖ := hl
  have hlU' : mk ℂ l.rep l.rep_nonzero ∈ U := by rw [l.mk_rep]; exact hlU
  have h3 := h.opn l.rep_nonzero hl'.le hU hlU'
  have h4 : P l.rep / Q l.rep ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_div]; exact div_le_one_of_le₀ hl'.le (norm_nonneg _)
  obtain ⟨v, ⟨y, hy, h5, h6, h7⟩, hv⟩ := mem_closure_iff_nhds.1 h4 _ h3
  refine ⟨_, h5, (h.mA hy).2 ?_⟩
  rw [mem_ball_zero_iff, ← h7, norm_div, div_lt_one (norm_pos_iff.2 h6)] at hv
  exact hv
end Pair

/-- two real combinations of the coordinates of `G` without a common zero -/
theorem pair_ex (h2 : Module.finrank ℂ V = 2) {κ : ℕ} (hκ : 1 ≤ κ) {ι : Type} [Fintype ι] {G : V → ι → ℂ} (hG : ∀ i, BF κ fun x => G x i) (h0 : ∀ x, G x = 0 → x = 0) :
    ∃ P Q : V → ℂ, Pr κ P Q ∧ Pr κ Q P ∧ ∀ x, (∀ i, (G x i).im = 0) → ‖P x‖ = ‖Q x‖ := by
  classical
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨x0, hx0⟩ := exists_ne (0 : V)
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 fun e => hx0 (h0 x0 e)
  set α : V → ℂ := fun x => G x i0 with hα
  have bα : BF κ α := hG i0
  obtain ⟨fz, -⟩ := bα.zeros h2 hκ ⟨x0, hi0⟩
  let L : ℙ ℂ V → ((ι → ℝ) →ₗ[ℝ] ℂ) := fun l =>
    { toFun := fun c => ∑ i, (c i : ℂ) * G l.rep i
      map_add' := fun c d => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.mul_sum, mul_assoc] }
  have hL : (⊤ : Submodule ℝ (ι → ℝ)) ∉ fz.toFinset.image fun l => LinearMap.ker (L l) := by
    intro h
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 h
    refine l.rep_nonzero (h0 _ (funext fun i => ?_))
    have h3 : Pi.single i (1 : ℝ) ∈ LinearMap.ker (L l) := by rw [e]; trivial
    have h4 : ∑ j, ((Pi.single i (1 : ℝ) : ι → ℝ) j : ℂ) * G l.rep j = 0 := h3
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)] at h4
    simpa using h4
  obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem hL)
  set β : V → ℂ := fun x => ∑ i, (c i : ℂ) * G x i with hβ
  have bβ : BF κ β := BF.sum Finset.univ (fun i => (c i : ℂ)) hG
  have no : ∀ x, x ≠ 0 → α x = 0 → β x ≠ 0 := fun x hx e e' => hc (by
    obtain ⟨d, d0, hd⟩ := rep_ex hx
    refine mem_iUnion₂.2 ⟨LinearMap.ker (L (mk ℂ x hx)), Finset.mem_image.2 ⟨mk ℂ x hx, fz.mem_toFinset.2 ?_, rfl⟩, ?_⟩
    · show α _ = 0
      rw [hd, bα.hom, e, mul_zero]
    · show β _ = 0
      rw [hd, bβ.hom, e', mul_zero])
  obtain ⟨z, z0, hz⟩ := bα.ex_zero h2 hκ
  have hzb := no z z0 hz
  have II := Complex.I_ne_zero
  have key : ∀ ε : ℂ, ε ≠ 0 → Pr κ (fun x => α x + ε * β x) (fun x => α x + (-ε) * β x) := fun ε hε => by
    refine ⟨bα.comb bβ _, bα.comb bβ _, fun x hx e1 e2 => ?_, fun v hv => ?_⟩
    · have a0 : α x = 0 := by linear_combination (e1 + e2) / 2
      have b0 : ε * β x = 0 := by linear_combination (e1 - e2) / 2
      exact no x hx a0 ((mul_eq_zero.1 b0).resolve_left hε)
    · by_contra hno
      push Not at hno
      have e1 := hno z
      rw [hz] at e1
      have v1 : v = -1 := by
        have : (1 + v) * (ε * β z) = 0 := by linear_combination e1
        have := (mul_eq_zero.1 this).resolve_right (mul_ne_zero hε hzb)
        linear_combination this
      have e2 := hno x0
      rw [v1] at e2
      exact hi0 (show α x0 = 0 by linear_combination e2 / 2)
  refine ⟨_, _, key Complex.I II, ?_, fun x hx => ?_⟩
  · have := key (-Complex.I) (neg_ne_zero.2 II)
    rwa [neg_neg] at this
  · have ra : (starRingEnd ℂ) (α x) = α x := Complex.conj_eq_iff_im.2 (hx i0)
    have rb : (starRingEnd ℂ) (β x) = β x := by
      simp only [hβ, map_sum, map_mul, Complex.conj_ofReal]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.conj_eq_iff_im.2 (hx i)]
    rw [← Complex.norm_conj]
    simp only [map_add, map_mul, ra, rb, Complex.conj_I]

theorem Half.rot {T : Type} [TopologicalSpace T] {κ : ℕ} {A C : Set T} {u : T → ℂ} (h : Half κ A C u) {ω : ℂ} (hω : ‖ω‖ = 1) : Half κ A C fun x => ω * u x := by
  have w0 : ω ≠ 0 := norm_pos_iff.1 (by rw [hω]; exact one_pos)
  have e : ∀ v : ℂ, {x | x ∈ C ∧ ω * u x = v} = {x | x ∈ C ∧ u x = ω⁻¹ * v} := fun v => by
    ext x; exact and_congr_right fun _ => (eq_inv_mul_iff_mul_eq₀ w0).symm
  have n : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖ω⁻¹ * v‖ ≤ 1 := fun v hv => by rw [norm_mul, norm_inv, hω, inv_one, one_mul]; exact hv
  refine ⟨h.oA, h.cC, h.sub, continuousOn_const.mul h.cont, fun x hx => ?_, fun x hx => ?_, fun U hU hUA => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [norm_mul, hω, one_mul]; exact h.le x hx
  · rw [norm_mul, hω, one_mul]; exact h.lt x hx
  · have := (Homeomorph.mulLeft₀ ω w0).isOpenMap _ (h.opn U hU hUA)
    rw [image_image] at this; exact this
  · rw [e]; exact h.fin _ (n v hv)
  · rw [e]; exact h.card _ (n v hv)

theorem exp_inj {s s' : ℝ} (hs : s ∈ Ico 0 (2 * Real.pi)) (hs' : s' ∈ Ico 0 (2 * Real.pi)) (h : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((s' : ℂ) * Complex.I)) : s = s' := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : (s : ℂ) = ((s' + n * (2 * Real.pi) : ℝ) : ℂ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero ?_
    rw [hn]; push_cast; ring
  have h2 : s = s' + n * (2 * Real.pi) := by exact_mod_cast h1
  have hp := Real.pi_pos
  have n0 : n = 0 := by
    have a1 : (n : ℝ) < 1 := by by_contra h'; push Not at h'; nlinarith [hs.2, hs'.1]
    have a2 : (-1 : ℝ) < n := by by_contra h'; push Not at h'; nlinarith [hs.1, hs'.2]
    have a1' : n < 1 := by exact_mod_cast a1
    have a2' : -1 < n := by exact_mod_cast a2
    omega
  rw [h2, n0]; simp

/-- the disc and its boundary walk, for a face on which the map is injective -/
theorem disc_walk {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [LocallyConnectedSpace T] {κ : ℕ} {A C X F : Set T} {u : T → ℂ} (h : Half κ A C u) (hX : IsClosed X) (hAX : A ⊆ Xᶜ) (hCX : ∀ x ∈ C, x ∉ A → x ∈ X)
    (hF : F ∈ Comps X) (hFA : F ⊆ A) (hu : InjOn u F) {v e : ℕ} {a : Fin v → T} {b : Fin e → ℝ → T} (hg : Gr X a b) :
    ∃ f : ℂ → T, ContinuousOn f (closedBall 0 1) ∧ f '' closedBall 0 1 = closure F ∧ f '' ball 0 1 = F ∧ IsEmbedding (fun z : ball (0 : ℂ) 1 => f z.1) ∧
      ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 2 * Real.pi ∧ ∀ k < n, t k < t (k + 1) ∧
        ∃ (j : Fin e) (φ : ℝ → ℝ), ContinuousOn φ (Icc (t k) (t (k + 1))) ∧ BijOn φ (Icc (t k) (t (k + 1))) (Icc (-1) 1) ∧
          ∀ s ∈ Icc (t k) (t (k + 1)), f (Complex.exp ((s : ℂ) * Complex.I)) = b j (φ s) := by
  have tp : (0 : ℝ) < 2 * Real.pi := by have := Real.pi_pos; linarith
  have nE : ∀ s : ℝ, ‖Complex.exp ((s : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have mE : ∀ s : ℝ, Complex.exp ((s : ℂ) * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s => by rw [mem_closedBall_zero_iff, nE]
  have e0 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  have e2 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by push_cast; exact Complex.exp_two_pi_mul_I
  have loop : ∀ (u : T → ℂ) (g : ℂ → T), Half κ A C u → ContinuousOn g (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ C ∧ u (g z) = z) →
      ContinuousOn (fun s : ℝ => g (Complex.exp ((s : ℂ) * Complex.I))) (Icc 0 (2 * Real.pi)) ∧ InjOn (fun s : ℝ => g (Complex.exp ((s : ℂ) * Complex.I))) (Ico 0 (2 * Real.pi)) ∧
        (fun s : ℝ => g (Complex.exp ((s : ℂ) * Complex.I))) 0 = (fun s : ℝ => g (Complex.exp ((s : ℂ) * Complex.I))) (2 * Real.pi) ∧ ∀ s ∈ Icc 0 (2 * Real.pi), (fun s : ℝ => g (Complex.exp ((s : ℂ) * Complex.I))) s ∈ X := by
    intro u g h cg hg
    refine ⟨cg.comp (by fun_prop) fun s _ => mE s, fun s hs s' hs' he => exp_inj hs hs' ?_, ?_, fun s _ => ?_⟩
    · have he : g _ = g _ := he
      rw [← (hg _ (mE s)).2, he, (hg _ (mE s')).2]
    · show g _ = g _
      rw [e0, e2]
    · have h1 := hg _ (mE s)
      refine hCX _ h1.1 fun h' => ?_
      have := (h.lt _ h1.1).1 h'
      rw [h1.2, nE] at this
      exact lt_irrefl _ this
  obtain ⟨g, g1, g2, -, -, g5⟩ := disc_ext h hX hAX hF hFA hu
  obtain ⟨c1, c2, c3, c4⟩ := loop u g h g1 g5
  obtain ⟨s0, hs0, hv⟩ := hg.vertex tp c1 c2 c3 c4
  set z0 := Complex.exp ((s0 : ℂ) * Complex.I) with hz0
  have z00 : z0 ≠ 0 := Complex.exp_ne_zero _
  have h' := h.rot (ω := z0⁻¹) (by rw [norm_inv, nE, inv_one])
  have hu' : InjOn (fun x => z0⁻¹ * u x) F := fun x hx y hy he => hu hx hy (mul_left_cancel₀ (inv_ne_zero z00) he)
  obtain ⟨g', p1, p2, p3, p4, p5⟩ := disc_ext h' hX hAX hF hFA hu'
  obtain ⟨d1, d2, d3, d4⟩ := loop _ g' h' p1 p5
  have o1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have eq1 : g' 1 = g z0 := by
    have : g' 1 ∈ g '' closedBall 0 1 := by rw [g2, ← p2]; exact ⟨1, o1, rfl⟩
    obtain ⟨z, hz, e⟩ := this
    have h1 := (p5 1 o1).2
    rw [← e] at h1
    have h1 : z0⁻¹ * u (g z) = 1 := h1
    rw [(g5 z hz).2] at h1
    have : z = z0 := by field_simp at h1; exact h1
    rw [← e, this]
  refine ⟨g', p1, p2, p3, p4, ?_⟩
  exact hg.walk tp d1 d2 d3 (by show g' _ ∈ _; rw [e0, eq1]; exact hv) d4

/-- **the faces**: `X` a closed graph in the sphere `ℙ(V)` with `2κ` faces, on whose lines the map `G` with forms of degree `κ` as coordinates takes real values -/
theorem faces [CompactSpace (ℙ ℂ V)] [T2Space (ℙ ℂ V)] [LocallyConnectedSpace (ℙ ℂ V)] (h2 : Module.finrank ℂ V = 2) {κ : ℕ} (hκ : 1 ≤ κ) {ι : Type} [Fintype ι] {G : V → ι → ℂ} (hG : ∀ i, BF κ fun x => G x i) (h0 : ∀ x, G x = 0 → x = 0)
    {X : Set (ℙ ℂ V)} (hX : IsClosed X) (hXG : ∀ l ∈ X, ∃ (x : V) (hx : x ≠ 0), l = mk ℂ x hx ∧ ∀ i, (G x i).im = 0) (hc : (Comps X).ncard = 2 * κ) {v e : ℕ} {a : Fin v → ℙ ℂ V} {b : Fin e → ℝ → ℙ ℂ V} (hg : Gr X a b) :
    ∀ F ∈ Comps X, ∃ f : ℂ → ℙ ℂ V, ContinuousOn f (closedBall 0 1) ∧ f '' closedBall 0 1 = closure F ∧ f '' ball 0 1 = F ∧ IsEmbedding (fun z : ball (0 : ℂ) 1 => f z.1) ∧
      ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 2 * Real.pi ∧ ∀ k < n, t k < t (k + 1) ∧
        ∃ (j : Fin e) (φ : ℝ → ℝ), ContinuousOn φ (Icc (t k) (t (k + 1))) ∧ BijOn φ (Icc (t k) (t (k + 1))) (Icc (-1) 1) ∧
          ∀ s ∈ Icc (t k) (t (k + 1)), f (Complex.exp ((s : ℂ) * Complex.I)) = b j (φ s) := by
  obtain ⟨P, Q, h, h', hre⟩ := pair_ex h2 hκ hG h0
  have H := h.half h2 hκ
  have H' := h'.half h2 hκ
  have XR : X ⊆ Rs P Q := fun l hl => by
    obtain ⟨x, hx, rfl, hr⟩ := hXG l hl
    exact le_antisymm ((h.mC hx).2 (hre x hr).le) ((h'.mC hx).2 (hre x hr).ge)
  have dA : Disjoint (Rs P Q) (As P Q) := Set.disjoint_left.2 fun l h1 h2 => (ne_of_lt (show ‖P l.rep‖ < ‖Q l.rep‖ from h2)) h1
  have dA' : Disjoint (Rs P Q) (As Q P) := Set.disjoint_left.2 fun l h1 h2 => (ne_of_lt (show ‖Q l.rep‖ < ‖P l.rep‖ from h2)) (Eq.symm h1)
  obtain ⟨eX, hF⟩ := count hκ H H' (Set.disjoint_left.2 fun l h1 h2 => lt_asymm (show ‖P l.rep‖ < ‖Q l.rep‖ from h1) h2)
    (fun l => by
      rcases lt_trichotomy ‖P l.rep‖ ‖Q l.rep‖ with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h1)) dA dA' hX XR (fun l hl U hU hlU => ⟨h.near hl hU hlU, h'.near (show ‖Q l.rep‖ = ‖P l.rep‖ from Eq.symm hl) hU hlU⟩) hc
  intro F hF'
  rcases hF F hF' with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · exact disc_walk H hX (fun l hl hl' => Set.disjoint_left.1 dA (XR hl') hl) (fun l h1 h3 => by rw [eX]; exact le_antisymm h1 (not_lt.1 h3)) hF' s1 s2 hg
  · exact disc_walk H' hX (fun l hl hl' => Set.disjoint_left.1 dA' (XR hl') hl) (fun l h1 h3 => by rw [eX]; exact le_antisymm (not_lt.1 h3) h1) hF' s1 s2 hg

/-! ### the sphere `ℙ(V)` -/

theorem sphere_loc : LocallyConnectedSpace (ℙ ℂ V) := by
  haveI : LocallyConnectedSpace {x : V // x ≠ 0} := (isOpen_ne (x := (0 : V))).locallyConnectedSpace
  exact (isQuotientMap_mk' (K := ℂ) (V := V)).isCoinducing.locallyConnectedSpace

theorem sphere_compact : CompactSpace (ℙ ℂ V) := by
  haveI := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : V) 1)
  have h0 : ∀ v : Metric.sphere (0 : V) 1, v.1 ≠ 0 := fun v h => by
    have := v.2; rw [mem_sphere_zero_iff_norm, h, norm_zero] at this; exact zero_ne_one this
  have hc : Continuous fun v : Metric.sphere (0 : V) 1 => Projectivization.mk ℂ v.1 (h0 v) := continuous_mk continuous_subtype_val h0
  refine ⟨?_⟩
  have : (univ : Set (ℙ ℂ V)) = range fun v : Metric.sphere (0 : V) 1 => Projectivization.mk ℂ v.1 (h0 v) := by
    refine (Set.eq_univ_of_forall fun l => ?_).symm
    induction l using Projectivization.ind with
    | h x hx =>
      have n0 : ((‖x‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
      refine ⟨⟨(‖x‖ : ℂ)⁻¹ • x, ?_⟩, (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(‖x‖ : ℂ)⁻¹, rfl⟩⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  rw [this]; exact isCompact_range hc

theorem sphere_t2 : T2Space (ℙ ℂ V) := by
  refine ⟨fun p q hpq => ?_⟩
  induction p using Projectivization.ind with
  | h x hx =>
  induction q using Projectivization.ind with
  | h y hy =>
  let F : ℙ ℂ V → ℝ := fun l => ‖inner ℂ x l.rep‖ / ‖l.rep‖
  have eF : ∀ (z : V) (hz : z ≠ 0), F (Projectivization.mk ℂ z hz) = ‖inner ℂ x z‖ / ‖z‖ := fun z hz => by
    obtain ⟨c, c0, e⟩ := rep_ex hz
    show ‖inner ℂ x _‖ / ‖_‖ = _
    rw [e, inner_smul_right, norm_mul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 c0)]
  have cF : Continuous F := by
    refine continuous_iff.2 ?_
    have : F ∘ (mk' ℂ : {v : V // v ≠ 0} → ℙ ℂ V) = fun z => ‖inner ℂ x z.1‖ / ‖z.1‖ := funext fun z => eF z.1 z.2
    rw [this]
    exact ((continuous_const.inner continuous_subtype_val).norm).div continuous_subtype_val.norm fun z => norm_ne_zero_iff.2 z.2
  refine separated_by_continuous cF fun e => hpq ?_
  rw [eF, eF] at e
  have h1 : ‖inner ℂ x x‖ = ‖x‖ * ‖x‖ := by rw [inner_self_eq_norm_sq_to_K]; simp [pow_two]
  rw [h1, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hx), eq_div_iff (norm_ne_zero_iff.2 hy)] at e
  obtain ⟨r, r0, hr⟩ := (norm_inner_eq_norm_iff hx hy).1 e.symm
  exact ((mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨r, hr.symm⟩).symm
end DISCTOP
end
#print axioms DISCTOP.faces
#print axioms DISCTOP.sphere_t2
#print axioms DISCTOP.sphere_compact
#print axioms DISCTOP.sphere_loc
