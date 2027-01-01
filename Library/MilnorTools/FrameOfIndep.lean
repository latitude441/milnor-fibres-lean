/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LiftEqOfPreconnected
public import Library.MilnorTools.ExpSmulSmul
public import Library.MilnorTools.OvSimpleIff
public import Library.MilnorTools.BoxCompact
public import Library.MilnorTools.AlRfOut

@[expose] public section

/-!
# The base lift over the half planes, from lifts over the chamber and near the two ends

HAND PROOF. Let `p_j` be the edge basis. For `v > 0` and a number `λ` let `Qb(v, λ)` have the
entries `v_j` at the nodes of one colour and `λ v_j` at the others. A lift is a continuous choice of
regular points at which a local frame of solutions has the values of a given family. (1) Tools. The
families used here span near each point, so the frame of a lift is unique there (`fr_uniq`). Two
lifts that share a frame at one point agree on a connected open set (`LO.uniq`). Lifts that agree on
overlaps glue (`glue_open`). A frame that is real at one point is real along the lift (`real_prop`).
(2) The upper half plane. The flow of the real form moves a lift with real frames by `v ↦ exp(α + β
conj) v`, thus by `v ↦ Re v + μ Im v` for `Im μ > 0` (`flow2`). The chamber points have the values
`Qb(v, i)`; apply the flow with `μ = λ` to them: this gives a lift `X₊(v, λ)` for `Im λ > 0`
(`Xp_lo`). (3) The lower half plane. Near `λ = 0` and near `λ = ∞` local lifts over the region `Re λ
> 0` or `Im λ > 0` are given. They agree with `X₊` above. Two of them agree on common parts, so each
end gives one lift over the lower half plane (`low_lift`). The lift over one slice, at a fixed `v`,
goes from one end to the other, so the two lifts are equal. (4) The real axis. By (3) there is a
lift off the positive real axis and near both of its ends, and the slice gives it at one `v` across
the whole axis. The continuity theorem extends it to all `v > 0`, `Re λ > 0` (`joined`). (5) The
tube. The joined lift has real frames. For `w` with positive real parts use the segment `Re w + i s
Im w`, `0 ≤ s ≤ 1`: start at the lift at `Re w`, and move by the flow for `s > 0`. The flow fixes
the points over real values (`fix`), so the pieces fit (`segs`) and glue to one lift `F` of the
identity over `{Re w_j > 0}` that extends the joined lift (`tube_lift`). (6) The base map. Let `Q`
be the map of the edge basis. Near a chamber point `F` inverts `Q` wherever the value of `Q` is in
the tube (`near_ch`). So it inverts `Q` at the chamber points turned by a small negative angle `θ`
(`angle`). The multiplication by `-i` takes the half planes `Im > 0` to `Re > 0`; so `F(-i w)`,
turned back by a right angle, is a flat map on the product of the upper half planes, and at the
angle `π/2 + θ` it has the frame `Q` (`base_one`). A diagonal substitution gives all positive
scalings (`base_all`). The flow, the slice and the lifts at the two ends are supplied by other
files, so `base` has none of them as a hypothesis.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. The hypotheses of `base` are that `W` is finite and irreducible of rank at least 2,
with a two-colouring and an edge basis.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace CLBASE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open CLMAXI (IsRealForm IsFrame)

open CLJOIN (Qb IsRLift)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- The three quarter plane `-π/2 < arg λ < π`. -/
def TQ : Set ℂ := {l | 0 < l.re ∨ 0 < l.im}

/-- The real linear map `v ↦ α v + β conj v` of `ℂ` (the text of `CLFLOW.gl`). -/
noncomputable def gl (a : ℂ × ℂ) : ℂ →L[ℝ] ℂ := a.1 • ContinuousLinearMap.id ℝ ℂ + a.2 • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- `Ψ` moves the solutions by the matrices `A` (the text of `CLFLOW.Moves`): for each `f ∈ R(e)` and each `a₀` there is ONE function `f' ∈ R(Ψ(a₀, e))` such that `f'(Ψ(a, e')) = A(a) f(e')` for all `a` near `a₀` and all `e'` near `e`. -/
def Moves (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : ℂ × ℂ → Reg cs → Reg cs) (A : ℂ × ℂ → ℂ →L[ℝ] ℂ) : Prop :=
  ∀ a₀ e, ∀ f ∈ R e, ∃ f' ∈ R (Ψ a₀ e), ∀ᶠ q : (ℂ × ℂ) × Reg cs in 𝓝 (a₀, e), f' (vc cs (Ψ q.1 q.2).1) = A q.1 (f (vc cs q.2.1))

def Flow : Prop := ∀ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealForm cs χ R → ∃ Φ : ℂ × ℂ → Reg cs → Reg cs,
  (Continuous fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2) ∧ (∀ e, Φ 0 e = e) ∧ Moves cs R Φ (fun a => NormedSpace.exp (gl a))

/-- `x` is a flat lift of the family `Qb` over the OPEN set `S` of pairs `(v, λ)`: continuous on `S`, and near each point of `S` there is one frame `g` with `g(x(v, λ)) = Qb χ (v, λ)`. -/
def LiftOn (S : Set ((B → ℝ) × ℂ)) (x : (B → ℝ) × ℂ → Reg cs) : Prop :=
  ContinuousOn x S ∧ ∀ q ∈ S, ∃ g, IsFrame cs χ g (x q) ∧ ∀ᶠ q' in 𝓝 q, g (vc cs (x q').1) = Qb χ q'

/-- `e` is the point of the open real chamber with the values `p_j = v_j` (black) and `p_j = σ v_j` (white). -/
def AtCh (p : B → (B → ℂ) → ℂ) (v : B → ℝ) (σ : ℝ) (e : Reg cs) : Prop :=
  ∃ y ∈ oCh M, vc cs e.1 = re2c y ∧ ∀ j, PP p y j = if χ.colour j = true then v j else σ * v j

def End0 (p : B → (B → ℂ) → ℂ) : Prop :=
  ∀ v₁ : B → ℝ, (∀ j, 0 < v₁ j) → ∃ V : Set (B → ℝ), IsOpen V ∧ v₁ ∈ V ∧ ∃ a : ℝ, 0 < a ∧ ∃ x : (B → ℝ) × ℂ → Reg cs,
    LiftOn cs χ (V ×ˢ {l | l ∈ TQ ∧ ‖l‖ < a}) x ∧ ∀ v ∈ V, ∀ σ : ℝ, 0 < σ → σ < a → AtCh cs χ p v σ (x (v, (σ : ℂ) * Complex.I))

def EndInf (p : B → (B → ℂ) → ℂ) : Prop :=
  ∀ v₁ : B → ℝ, (∀ j, 0 < v₁ j) → ∃ V : Set (B → ℝ), IsOpen V ∧ v₁ ∈ V ∧ ∃ b : ℝ, 0 < b ∧ ∃ x : (B → ℝ) × ℂ → Reg cs,
    LiftOn cs χ (V ×ˢ {l | l ∈ TQ ∧ b < ‖l‖}) x ∧ ∀ v ∈ V, ∀ σ : ℝ, b < σ → AtCh cs χ p v σ (x (v, (σ : ℂ) * Complex.I))

def Slice (p : B → (B → ℂ) → ℂ) : Prop :=
  ∃ (v : B → ℝ) (x : ℂ → Reg cs) (N : ℂ → (B → ℂ) →L[ℂ] (B → ℂ)), (∀ j, 0 < v j) ∧ IsRLift cs χ (fun l => Qb χ (v, l)) TQ x N ∧
    AtCh cs χ p v 1 (x Complex.I) ∧ N Complex.I = fderiv ℂ (QQ χ (fun _ => 1) p) (vc cs (x Complex.I).1)

end Def

end CLBASE

open Topology Filter

open Topology Filter

section

open Topology Filter Set

namespace CLBASE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLMAXI (IsFrame IsRealForm rv rv_emb ev_iff frame_inv frame_an frame_ev RF rf_near)

open CLJOIN (Qb IsRLift)

section G

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

variable {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]

/-- `g` is a frame of `x` for the map `q` near the point `p` -/
def Fr1 (q : P → B → ℂ) (x : P → Reg cs) (g : (B → ℂ) → B → ℂ) (p : P) : Prop := IsFrame cs χ g (x p) ∧ ∀ᶠ p' in 𝓝 p, g (vc cs (x p').1) = q p'

/-- `x` is a flat lift of `q` over the open set `S` (for `q = Qb χ` this is `LiftOn`) -/
def LO (q : P → B → ℂ) (S : Set P) (x : P → Reg cs) : Prop := ContinuousOn x S ∧ ∀ p ∈ S, ∃ g, Fr1 cs χ q x g p

/-- `q` spans near `p`: a linear map that fixes the values of `q` near `p` is the identity -/
def Sp (q : P → B → ℂ) (p : P) : Prop := ∀ T : (B → ℂ) →L[ℂ] (B → ℂ), (∀ᶠ p' in 𝓝 p, T (q p') = q p') → ∀ w, T w = w

/-- `x` and `x'` share a frame at `p` -/
def Sh (q : P → B → ℂ) (x x' : P → Reg cs) (p : P) : Prop := x p = x' p ∧ ∃ g, Fr1 cs χ q x g p ∧ ∀ᶠ p' in 𝓝 p, g (vc cs (x' p').1) = q p'

variable {cs χ}

variable {q : P → B → ℂ} {S S' : Set P} {x x' : P → Reg cs} {g g' : (B → ℂ) → B → ℂ} {p : P}

theorem rv_cont (hx : ContinuousAt x p) : ContinuousAt (fun p' => vc cs (x p').1) p := (rv_emb (cs := cs)).continuous.continuousAt.comp hx

/-- (L1) two frames at one point are equal near the point -/
theorem fr_uniq (hM : IsIrreducible M) (hx : ContinuousAt x p) (hs : Sp q p) (h : Fr1 cs χ q x g p) (h' : Fr1 cs χ q x g' p) : g =ᶠ[𝓝 (vc cs (x p).1)] g' := by
  obtain ⟨g₀, h0⟩ := (CLJOIN.flatW cs χ hM).2 (vc cs (x p).1) ((CLJOIN.prodF_reg cs _).2 (x p).2)
  obtain ⟨-, -, -, h1⟩ := h0.self_of_nhds
  obtain ⟨T, hT⟩ := (h1 g).1 ((CLJOIN.frW_iff cs χ _ g).2 h.1)
  obtain ⟨T', hT'⟩ := (h1 g').1 ((CLJOIN.frW_iff cs χ _ g').2 h'.1)
  let R : (B → ℂ) →L[ℂ] (B → ℂ) := (T.symm.trans T' : (B → ℂ) ≃L[ℂ] (B → ℂ))
  have h2 : ∀ᶠ p' in 𝓝 p, R (q p') = q p' := by
    filter_upwards [h.2, h'.2, (rv_cont hx).eventually hT, (rv_cont hx).eventually hT'] with q a b c d
    show T' (T.symm _) = _
    rw [← a, c, T.symm_apply_apply, ← d, b, ← a, c]
  have h3 := hs R h2
  filter_upwards [hT, hT'] with w a b
  rw [a, b]
  have h4 : T' (T.symm (T (g₀ w))) = T (g₀ w) := h3 _
  rw [T.symm_apply_apply] at h4
  exact h4.symm

theorem fr_near (hx : ContinuousAt x p) (h : Fr1 cs χ q x g p) : ∀ᶠ p' in 𝓝 p, Fr1 cs χ q x g p' :=
  (hx.eventually (frame_ev h.1)).and (eventually_eventually_nhds.2 h.2)

/-- a frame is one to one near its point -/
theorem fr_inj {e : Reg cs} (h : IsFrame cs χ g e) : ∃ N ∈ 𝓝 e, ∀ a ∈ N, ∀ b ∈ N, g (vc cs a.1) = g (vc cs b.1) → a = b := by
  obtain ⟨H, h1, h2⟩ := frame_inv h
  refine ⟨{e' | rv cs e' ∈ H.source}, ev_iff.2 (H.open_source.mem_nhds h1), fun a ha b hb hab => ?_⟩
  exact rv_emb.injective (H.injOn ha hb (by rw [h2, h2]; exact hab))

theorem sh_eq (hx : ContinuousAt x p) (hx' : ContinuousAt x' p) (h : Sh cs χ q x x' p) : ∀ᶠ p' in 𝓝 p, x p' = x' p' := by
  obtain ⟨h0, g, h1, h2⟩ := h
  obtain ⟨N, hN, hi⟩ := fr_inj h1.1
  filter_upwards [hx.eventually hN, hx'.eventually (by rw [← h0]; exact hN), h1.2, h2] with p' a b c d
  exact hi _ a _ b (c.trans d.symm)

theorem eq_sh (h : Fr1 cs χ q x g p) (he : ∀ᶠ p' in 𝓝 p, x p' = x' p') : Sh cs χ q x x' p :=
  ⟨he.self_of_nhds, g, h, by filter_upwards [h.2, he] with p' a b; rw [← b]; exact a⟩

/-- (L3) sharing from a subfamily -/
theorem sh_sub (hM : IsIrreducible M) {f : Z → P} {z : Z} (hf : ContinuousAt f z) (hx : ContinuousAt x (f z)) (hx' : ContinuousAt x' (f z)) (hs : Sp (q ∘ f) z)
    (h : Fr1 cs χ q x g (f z)) (h' : Fr1 cs χ q x' g' (f z)) (he : ∀ᶠ z' in 𝓝 z, x (f z') = x' (f z')) : Sh cs χ q x x' (f z) := by
  have h0 : x (f z) = x' (f z) := he.self_of_nhds
  have h1 : Fr1 cs χ (q ∘ f) (x ∘ f) g z := ⟨h.1, hf.eventually h.2⟩
  have h2 : Fr1 cs χ (q ∘ f) (x ∘ f) g' z := ⟨by show IsFrame cs χ g' (x (f z)); rw [h0]; exact h'.1, by
    filter_upwards [hf.eventually h'.2, he] with z' a b
    show g' (vc cs (x (f z')).1) = _; rw [b]; exact a⟩
  have h3 : g =ᶠ[𝓝 (vc cs (x (f z)).1)] g' := fr_uniq (x := x ∘ f) (q := q ∘ f) (p := z) hM (ContinuousAt.comp (g := x) (f := f) hx hf) hs h1 h2
  rw [h0] at h3
  refine ⟨h0, g, h, ?_⟩
  filter_upwards [h'.2, (rv_cont hx').eventually h3] with p' a b
  exact b.trans a

theorem LO.at (h : LO cs χ q S x) (hS : IsOpen S) (hp : p ∈ S) : ContinuousAt x p := h.1.continuousAt (hS.mem_nhds hp)

theorem LO.mono (h : LO cs χ q S x) (hS : S' ⊆ S) : LO cs χ q S' x := ⟨h.1.mono hS, fun p hp => h.2 p (hS hp)⟩

theorem LO.congr (h : LO cs χ q S x) (hS : IsOpen S) (he : ∀ p ∈ S, x p = x' p) : LO cs χ q S x' :=
  ⟨h.1.congr fun p hp => (he p hp).symm, fun p hp => by
    obtain ⟨g, h1, h2⟩ := h.2 p hp
    refine ⟨g, by rw [← he p hp]; exact h1, ?_⟩
    filter_upwards [h2, hS.mem_nhds hp] with p' a b
    rw [← he p' b]; exact a⟩

theorem LO.comp (h : LO cs χ q S x) (hS : IsOpen S) {T : Set Z} (hT : IsOpen T) {f : Z → P} (hf : ContinuousOn f T) (hm : MapsTo f T S) : LO cs χ (q ∘ f) T (x ∘ f) :=
  ⟨h.1.comp hf hm, fun z hz => by
    obtain ⟨g, h1, h2⟩ := h.2 (f z) (hm hz)
    exact ⟨g, h1, (hf.continuousAt (hT.mem_nhds hz)).eventually h2⟩⟩

theorem LO.sub (hM : IsIrreducible M) (hS : IsOpen S) (hS' : IsOpen S') (h : LO cs χ q S x) (h' : LO cs χ q S' x') {f : Z → P} {z : Z} (hf : ContinuousAt f z) (hp : f z ∈ S) (hp' : f z ∈ S') (hs : Sp (q ∘ f) z)
    (he : ∀ᶠ z' in 𝓝 z, x (f z') = x' (f z')) : Sh cs χ q x x' (f z) := by
  obtain ⟨g, hg⟩ := h.2 _ hp
  obtain ⟨g', hg'⟩ := h'.2 _ hp'
  exact sh_sub hM hf (h.at hS hp) (h'.at hS' hp') hs hg hg' he

/-- (L2) uniqueness -/
theorem LO.uniq (hM : IsIrreducible M) (hS : IsOpen S) (hc : IsPreconnected S) (hs : ∀ p ∈ S, Sp q p) (h : LO cs χ q S x) (h' : LO cs χ q S x') (hp : p ∈ S) (h0 : Sh cs χ q x x' p) : ∀ p' ∈ S, x p' = x' p' := by
  let U : Set P := {p | ∀ᶠ p' in 𝓝 p, x p' = x' p'}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  have h1 : S ⊆ U := by
    refine hc.subset_of_closure_inter_subset hU ⟨p, hp, sh_eq (h.at hS hp) (h'.at hS hp) h0⟩ fun a ⟨ha, haS⟩ => ?_
    have c := h.at hS haS
    have c' := h'.at hS haS
    obtain ⟨g, hg⟩ := h.2 a haS
    obtain ⟨g', hg'⟩ := h'.2 a haS
    have hfr : ∃ᶠ b in 𝓝 a, b ∈ U := mem_closure_iff_frequently.1 ha
    have e0 : x a = x' a := tendsto_nhds_unique_of_frequently_eq c c' (hfr.mono fun b hb => hb.self_of_nhds)
    obtain ⟨g₀, k0⟩ := (CLJOIN.flatW cs χ hM).2 (vc cs (x a).1) ((CLJOIN.prodF_reg cs _).2 (x a).2)
    obtain ⟨-, -, -, k1⟩ := k0.self_of_nhds
    obtain ⟨T, hT⟩ := (k1 g).1 ((CLJOIN.frW_iff cs χ _ g).2 hg.1)
    obtain ⟨T', hT'⟩ := (k1 g').1 ((CLJOIN.frW_iff cs χ _ g').2 (by rw [e0]; exact hg'.1))
    have h2 : ∀ᶠ b in 𝓝 a, (g =ᶠ[𝓝 (vc cs (x b).1)] fun w => T (g₀ w)) ∧ (g' =ᶠ[𝓝 (vc cs (x b).1)] fun w => T' (g₀ w)) :=
      ((rv_cont c).eventually (eventually_eventually_nhds.2 hT)).and ((rv_cont c).eventually (eventually_eventually_nhds.2 hT'))
    obtain ⟨b, hbU, hbS, hb1, hb2, hb3, hb4⟩ := (hfr.and_eventually ((show ∀ᶠ b in 𝓝 a, b ∈ S from hS.eventually_mem haS).and ((fr_near c hg).and ((fr_near c' hg').and h2)))).exists
    have k2 : Fr1 cs χ q x g' b := ⟨by rw [show x b = x' b from hbU.self_of_nhds]; exact hb2.1, by
      filter_upwards [hb2.2, hbU] with b' a1 a2; rw [a2]; exact a1⟩
    have k3 := fr_uniq hM (h.at hS hbS) (hs b hbS) hb1 k2
    have k4 : ∀ᶠ w in 𝓝 (vc cs (x b).1), T (g₀ w) = T' (g₀ w) := by filter_upwards [hb3, hb4, k3] with w a1 a2 a3; rw [← a1, ← a2, a3]
    have k5 : ∀ᶠ b' in 𝓝 b, (T.symm.trans T' : (B → ℂ) ≃L[ℂ] (B → ℂ)) (q b') = q b' := by
      filter_upwards [(rv_cont (h.at hS hbS)).eventually k4, (rv_cont (h.at hS hbS)).eventually hb3, hb1.2] with b' a1 a2 a3
      show T' (T.symm _) = _
      rw [← a3, a2, T.symm_apply_apply, a1]
    have k6 := hs b hbS (T.symm.trans T' : (B → ℂ) ≃L[ℂ] (B → ℂ)) k5
    have k7 : g =ᶠ[𝓝 (vc cs (x a).1)] g' := by
      filter_upwards [hT, hT'] with w a1 a2
      have := k6 (T (g₀ w))
      rw [a1, a2]
      have h4 : T' (T.symm (T (g₀ w))) = T (g₀ w) := this
      rw [T.symm_apply_apply] at h4
      exact h4.symm
    refine sh_eq c c' ⟨e0, g, hg, ?_⟩
    rw [e0] at k7
    filter_upwards [hg'.2, (rv_cont c').eventually k7] with p' a1 a2
    exact a2.trans a1
  exact fun p' hp' => (h1 hp').self_of_nhds

/-- (L5) gluing -/
theorem glue_open {ι : Type*} (e₀ : Reg cs) (O : ι → Set P) (y : ι → P → Reg cs) (hO : ∀ i, IsOpen (O i)) (h : ∀ i, LO cs χ q (O i) (y i)) (hc : ∀ i j p, p ∈ O i → p ∈ O j → y i p = y j p) :
    ∃ X, LO cs χ q (⋃ i, O i) X ∧ ∀ i, ∀ p ∈ O i, X p = y i p := by
  classical
  let X : P → Reg cs := fun p => if hp : ∃ i, p ∈ O i then y hp.choose p else e₀
  have hX : ∀ i, ∀ p ∈ O i, X p = y i p := fun i p hp => by
    have h1 : ∃ i, p ∈ O i := ⟨i, hp⟩
    show dite _ _ _ = _
    rw [dite_eq_left h1]
    exact hc _ _ p h1.choose_spec hp
  have h2 : ∀ i, LO cs χ q (O i) X := fun i => (h i).congr (hO i) fun p hp => (hX i p hp).symm
  refine ⟨X, ⟨fun p hp => ?_, fun p hp => ?_⟩, hX⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact ((h2 i).at (hO i) hi).continuousWithinAt
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact (h2 i).2 p hi

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem r_congr (hR : IsRealForm cs χ R) {e : Reg cs} {f f' : (B → ℂ) → ℂ} (hf : f ∈ R e) (h : f =ᶠ[𝓝 (vc cs e.1)] f') : f' ∈ R e := by
  obtain ⟨q, hq⟩ := rf_near hR e
  obtain ⟨c, hc⟩ := (hq.self_of_nhds.2 f).1 hf
  exact (hq.self_of_nhds.2 f').2 ⟨c, by filter_upwards [h, hc] with z a b; rw [← a, b]⟩

theorem r_near (hR : IsRealForm cs χ R) {e : Reg cs} {f : (B → ℂ) → ℂ} (hf : f ∈ R e) : ∀ᶠ e' in 𝓝 e, f ∈ R e' := by
  obtain ⟨q, hq⟩ := rf_near hR e
  obtain ⟨c, hc⟩ := (hq.self_of_nhds.2 f).1 hf
  filter_upwards [hq, ev_iff.2 (eventually_eventually_nhds.2 hc)] with e' a b
  exact (a.2 f).2 ⟨c, b⟩

/-- `x` has a real frame at `p` -/
def RFr (R : Reg cs → Set ((B → ℂ) → ℂ)) (q : P → B → ℂ) (x : P → Reg cs) (p : P) : Prop := ∃ g, Fr1 cs χ q x g p ∧ ∀ i, (fun z => g z i) ∈ R (x p)

theorem rfr_near (hR : IsRealForm cs χ R) (hx : ContinuousAt x p) (h : RFr (χ := χ) R q x p) : ∀ᶠ p' in 𝓝 p, RFr (χ := χ) R q x p' := by
  obtain ⟨g, h1, h2⟩ := h
  filter_upwards [fr_near hx h1, eventually_all.2 fun i => hx.eventually (r_near hR (h2 i))] with p' a b
  exact ⟨g, a, b⟩

theorem real_back (hM : IsIrreducible M) (hR : IsRealForm cs χ R) {e : Reg cs} (hg : IsFrame cs χ g e) : ∀ᶠ e' in 𝓝 e, (∀ i, (fun z => g z i) ∈ R e') → ∀ i, (fun z => g z i) ∈ R e := by
  obtain ⟨q₀, hq⟩ := rf_near hR e
  obtain ⟨g₀, k0⟩ := (CLJOIN.flatW cs χ hM).2 (vc cs e.1) ((CLJOIN.prodF_reg cs _).2 e.2)
  obtain ⟨-, -, -, k1⟩ := k0.self_of_nhds
  obtain ⟨T, hT⟩ := (k1 g).1 ((CLJOIN.frW_iff cs χ _ g).2 hg)
  obtain ⟨T₀, hT₀⟩ := (k1 q₀).1 ((CLJOIN.frW_iff cs χ _ q₀).2 hq.self_of_nhds.1)
  filter_upwards [hq, ev_iff.2 (eventually_eventually_nhds.2 hT), ev_iff.2 (eventually_eventually_nhds.2 hT₀), ev_iff.2 k0] with e' a b c d h
  obtain ⟨C, hC⟩ := CLMAXI.real_mat (g := g) (q := q₀) fun i => (a.2 _).1 (h i)
  obtain ⟨-, d1, d2, -⟩ := d
  let L : (B → ℂ) →L[ℂ] (B → ℂ) := (Matrix.mulVecLin (C.map ((↑) : ℝ → ℂ))).toContinuousLinearMap
  have h1 : (fun z => (T : (B → ℂ) →L[ℂ] (B → ℂ)) (g₀ z)) =ᶠ[𝓝 (rv cs e')] fun z => (L ∘L (T₀ : (B → ℂ) →L[ℂ] (B → ℂ))) (g₀ z) := by
    filter_upwards [b, c, hC] with z a1 a2 a3
    show T (g₀ z) = (C.map ((↑) : ℝ → ℂ)).mulVec (T₀ (g₀ z))
    rw [← a1, ← a2, a3]
  have h2 := h1.fderiv_eq (𝕜 := ℂ)
  have d3 := d1.differentiableAt.hasFDerivAt
  have e1 : fderiv ℂ (fun z => (T : (B → ℂ) →L[ℂ] (B → ℂ)) (g₀ z)) (rv cs e') = (T : (B → ℂ) →L[ℂ] (B → ℂ)) ∘L fderiv ℂ g₀ (rv cs e') := ((T : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt.comp _ d3).fderiv
  have e2 : fderiv ℂ (fun z => (L ∘L (T₀ : (B → ℂ) →L[ℂ] (B → ℂ))) (g₀ z)) (rv cs e') = (L ∘L (T₀ : (B → ℂ) →L[ℂ] (B → ℂ))) ∘L fderiv ℂ g₀ (rv cs e') := ((L ∘L (T₀ : (B → ℂ) →L[ℂ] (B → ℂ))).hasFDerivAt.comp _ d3).fderiv
  rw [e1, e2] at h2
  have h3 := CLJOIN.equiv_ext d2 h2
  have h4 : ∀ᶠ z in 𝓝 (vc cs e.1), g z = (C.map ((↑) : ℝ → ℂ)).mulVec (q₀ z) := by
    filter_upwards [hT, hT₀] with z a1 a2
    rw [a1, a2]
    exact congrArg (fun A : (B → ℂ) →L[ℂ] (B → ℂ) => A (g₀ z)) h3
  exact fun i => (hq.self_of_nhds.2 _).2 ⟨fun j => C i j, h4.mono fun z hz => by simp only [hz]; rfl⟩

/-- (L4) real frames go along connected sets -/
theorem real_prop (hM : IsIrreducible M) (hR : IsRealForm cs χ R) (hS : IsOpen S) (hc : IsPreconnected S) (hs : ∀ p ∈ S, Sp q p) (h : LO cs χ q S x) (hp : p ∈ S) (h0 : RFr (χ := χ) R q x p) : ∀ p' ∈ S, RFr (χ := χ) R q x p' := by
  let U : Set P := {p | ∀ᶠ p' in 𝓝 p, RFr (χ := χ) R q x p'}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  have h1 : S ⊆ U := by
    refine hc.subset_of_closure_inter_subset hU ⟨p, hp, rfr_near hR (h.at hS hp) h0⟩ fun a ⟨ha, haS⟩ => ?_
    have c := h.at hS haS
    obtain ⟨g, hg⟩ := h.2 a haS
    have hfr : ∃ᶠ b in 𝓝 a, b ∈ U := mem_closure_iff_frequently.1 ha
    have hSn : ∀ᶠ b in 𝓝 a, b ∈ S := hS.eventually_mem haS
    obtain ⟨b, hbU, hbS, hb1, hb2⟩ := (hfr.and_eventually (hSn.and ((fr_near c hg).and (c.eventually (real_back hM hR hg.1))))).exists
    obtain ⟨g', hg', hr⟩ := hbU.self_of_nhds
    have k3 := fr_uniq hM (h.at hS hbS) (hs b hbS) hg' hb1
    exact rfr_near hR c ⟨g, hg, hb2 fun i => r_congr hR (hr i) (k3.mono fun z hz => by simp only [hz])⟩
  exact fun p' hp' => (h1 hp').self_of_nhds

open Classical in
/-- the derivative of the frame of `x` at `p` -/
noncomputable def nf (cs : CoxeterSystem M W) (χ : Bicolouring cs) (q : P → B → ℂ) (x : P → Reg cs) (p : P) : (B → ℂ) →L[ℂ] (B → ℂ) := if h : ∃ g, Fr1 cs χ q x g p then fderiv ℂ h.choose (vc cs (x p).1) else 0

theorem nf_eq (hM : IsIrreducible M) (hx : ContinuousAt x p) (hs : Sp q p) (h : Fr1 cs χ q x g p) : nf cs χ q x p = fderiv ℂ g (vc cs (x p).1) := by
  have h1 : ∃ g, Fr1 cs χ q x g p := ⟨g, h⟩
  unfold nf
  rw [dite_eq_left h1]
  exact (fr_uniq hM hx hs h1.choose_spec h).fderiv_eq

theorem LO.rl (hM : IsIrreducible M) (hS : IsOpen S) (hs : ∀ p ∈ S, Sp q p) (h : LO cs χ q S x) {T : Set Z} {f : Z → P} (hf : ContinuousOn f T) (hm : MapsTo f T S) :
    IsRLift cs χ (fun z => q (f z)) T (fun z => x (f z)) (fun z => nf cs χ q x (f z)) := fun z hz => by
  obtain ⟨g, hg⟩ := h.2 (f z) (hm hz)
  have c := h.at hS (hm hz)
  have hf' : Tendsto f (𝓝[T] z) (𝓝 (f z)) := hf z hz
  refine ⟨ContinuousAt.comp_continuousWithinAt (f := f) (g := x) c (hf z hz), g, hg.1, ?_⟩
  have hSn : ∀ᶠ b in 𝓝 (f z), b ∈ S := hS.eventually_mem (hm hz)
  filter_upwards [hf'.eventually (hg.2.and ((fr_near c hg).and hSn))] with z' ⟨a1, a2, a3⟩
  exact ⟨a1, (nf_eq hM (h.at hS a3) (hs _ a3) a2).symm⟩

/-- equal values and equal derivatives of the frames: a shared frame -/
theorem sh_of_nf (hM : IsIrreducible M) (hx : ContinuousAt x p) (hx' : ContinuousAt x' p) (hs : Sp q p) (h : Fr1 cs χ q x g p) (h' : Fr1 cs χ q x' g' p) (h0 : x p = x' p) (h1 : nf cs χ q x p = nf cs χ q x' p) : Sh cs χ q x x' p := by
  rw [nf_eq hM hx hs h, nf_eq hM hx' hs h', ← h0] at h1
  obtain ⟨g₀, k0⟩ := (CLJOIN.flatW cs χ hM).2 (vc cs (x p).1) ((CLJOIN.prodF_reg cs _).2 (x p).2)
  obtain ⟨-, d1, d2, k1⟩ := k0.self_of_nhds
  obtain ⟨T, hT⟩ := (k1 g).1 ((CLJOIN.frW_iff cs χ _ g).2 h.1)
  obtain ⟨T', hT'⟩ := (k1 g').1 ((CLJOIN.frW_iff cs χ _ g').2 (by rw [h0]; exact h'.1))
  have d3 := d1.differentiableAt.hasFDerivAt
  rw [hT.fderiv_eq, hT'.fderiv_eq] at h1
  have e1 : fderiv ℂ (fun w => T (g₀ w)) (vc cs (x p).1) = (T : (B → ℂ) →L[ℂ] (B → ℂ)) ∘L fderiv ℂ g₀ (vc cs (x p).1) := ((T : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt.comp _ d3).fderiv
  have e2 : fderiv ℂ (fun w => T' (g₀ w)) (vc cs (x p).1) = (T' : (B → ℂ) →L[ℂ] (B → ℂ)) ∘L fderiv ℂ g₀ (vc cs (x p).1) := ((T' : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt.comp _ d3).fderiv
  rw [e1, e2] at h1
  have h3 := CLJOIN.equiv_ext d2 h1
  refine ⟨h0, g, h, ?_⟩
  have k7 : g =ᶠ[𝓝 (vc cs (x' p).1)] g' := by
    rw [← h0]
    filter_upwards [hT, hT'] with w a1 a2
    rw [a1, a2]
    exact congrArg (fun A : (B → ℂ) →L[ℂ] (B → ℂ) => A (g₀ w)) h3
  filter_upwards [h'.2, (rv_cont hx').eventually k7] with p' a1 a2
  exact a2.trans a1

/-- equal lifts near `p` have equal frames -/
theorem nf_congr (hM : IsIrreducible M) (hx : ContinuousAt x p) (hx' : ContinuousAt x' p) (hs : Sp q p) (h : Sh cs χ q x x' p) : nf cs χ q x p = nf cs χ q x' p := by
  obtain ⟨h0, g, h1, h2⟩ := h
  have h3 : Fr1 cs χ q x' g p := ⟨by rw [← h0]; exact h1.1, h2⟩
  rw [nf_eq hM hx hs h1, nf_eq hM hx' hs h3, h0]

end G

end CLBASE

end

section

open Topology Filter Set

namespace CLBASE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLMAXI (IsFrame IsRealForm rv rv_emb ev_iff frame_inv frame_an frame_ev RF rf_near)

open CLJOIN (Qb IsRLift)

theorem gl_apply (a : ℂ × ℂ) (v : ℂ) : gl a v = a.1 * v + a.2 * starRingEnd ℂ v := by
  simp [gl]

/-- `v ↦ Re v + μ Im v` -/
noncomputable def Mm (μ : ℂ) (v : ℂ) : ℂ := (v.re : ℂ) + μ * (v.im : ℂ)

/-- the parameters of the two steps -/
noncomputable def aD (μ : ℂ) : ℂ × ℂ := (((Real.log μ.im : ℝ) : ℂ) / 2, -((Real.log μ.im : ℝ) : ℂ) / 2)

noncomputable def aN (μ : ℂ) : ℂ × ℂ := (-(Complex.I * ((μ.re / μ.im : ℝ) : ℂ)) / 2, Complex.I * ((μ.re / μ.im : ℝ) : ℂ) / 2)

theorem gl_D (c : ℝ) (v : ℂ) : gl ((c : ℂ) / 2, -(c : ℂ) / 2) v = (c : ℂ) * (Complex.I * (v.im : ℂ)) := by
  rw [gl_apply]
  apply Complex.ext <;> simp <;> ring

theorem gl_N (t : ℝ) (v : ℂ) : gl (-(Complex.I * (t : ℂ)) / 2, Complex.I * (t : ℂ) / 2) v = (t : ℂ) * (v.im : ℂ) := by
  rw [gl_apply]
  apply Complex.ext <;> simp <;> ring

theorem exp_D {s : ℝ} (hs : 0 < s) (v : ℂ) : NormedSpace.exp (gl (((Real.log s : ℝ) : ℂ) / 2, -((Real.log s : ℝ) : ℂ) / 2)) v = (v.re : ℂ) + (s : ℂ) * Complex.I * (v.im : ℂ) := by
  set c := Real.log s with hc
  set J : ℂ →L[ℝ] ℂ := gl (1 / 2, -1 / 2) with hJ
  have hJ1 : ∀ v, J v = Complex.I * (v.im : ℂ) := fun v => by have := gl_D 1 v; push_cast at this; rw [one_mul] at this; exact this
  have hcJ : gl ((c : ℂ) / 2, -(c : ℂ) / 2) = c • J := by
    ext1 v
    rw [gl_D, smul_apply, hJ1, Complex.real_smul]
  have hJJ : J * J = J := by
    ext1 v
    show J (J v) = J v
    rw [hJ1 (J v), hJ1 v]; simp
  have hcn : ∀ n : ℕ, (c • J) ^ (n + 1) = c ^ (n + 1) • J := fun n => by
    induction n with
    | zero => rw [zero_add, pow_one, pow_one]
    | succ n ih =>
      rw [pow_succ, ih]
      ext1 v
      show c ^ (n + 1) • J (c • J v) = c ^ (n + 1 + 1) • J v
      rw [map_smul, show J (J v) = J v from congrArg (fun A : ℂ →L[ℝ] ℂ => A v) hJJ, smul_smul, ← pow_succ]
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (c • J) ^ n) (NormedSpace.exp (c • J)) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c • J)
  have h2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • c ^ n) (Real.exp c) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c
  have h3 : HasSum (fun n : ℕ => (((n.factorial : ℝ)⁻¹) • c ^ n) • J + if n = 0 then (1 - J) else 0) (Real.exp c • J + (1 - J)) := (h2.smul_const J).add (hasSum_ite_eq 0 _)
  have h4 : (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (c • J) ^ n) = fun n : ℕ => (((n.factorial : ℝ)⁻¹) • c ^ n) • J + if n = 0 then (1 - J) else 0 := by
    funext n
    rcases n with _ | n
    · simp
    · rw [hcn, ite_eq_right (Nat.succ_ne_zero n), add_zero]
      ext1 v
      show ((n + 1).factorial : ℝ)⁻¹ • (c ^ (n + 1) • J v) = (((n + 1).factorial : ℝ)⁻¹ • c ^ (n + 1)) • J v
      rw [smul_assoc]
  rw [h4] at h1
  rw [hcJ, h1.unique h3, hc, Real.exp_log hs]
  show s • J v + (v - J v) = _
  rw [hJ1, Complex.real_smul]
  apply Complex.ext <;> simp

theorem exp_N (t : ℝ) (v : ℂ) : NormedSpace.exp (gl (-(Complex.I * (t : ℂ)) / 2, Complex.I * (t : ℂ) / 2)) v = v + (t : ℂ) * (v.im : ℂ) := by
  set N : ℂ →L[ℝ] ℂ := gl (-(Complex.I * (t : ℂ)) / 2, Complex.I * (t : ℂ) / 2) with hN
  have hN1 : ∀ v, N v = (t : ℂ) * (v.im : ℂ) := gl_N t
  have hNN : ∀ n : ℕ, N ^ (n + 2) = 0 := fun n => by
    have h0 : N ^ 2 = 0 := by
      rw [pow_two]; ext1 v
      show N (N v) = 0
      rw [hN1 (N v), hN1 v]; simp
    rw [pow_add, h0, mul_zero]
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • N ^ n) (NormedSpace.exp N) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) N
  have h2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • N ^ n) (∑ n ∈ Finset.range 2, ((n.factorial : ℝ)⁻¹) • N ^ n) := hasSum_sum_of_ne_finset_zero fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by have := Finset.mem_range.not.1 hn; omega⟩
    rw [hNN]; ext1 v; show ((k + 2).factorial : ℝ)⁻¹ • (0 : ℂ) = 0; exact smul_zero _
  rw [h1.unique h2]
  simp [Finset.sum_range_succ, hN1]

theorem exp_two {μ : ℂ} (hμ : 0 < μ.im) (v : ℂ) : NormedSpace.exp (gl (aN μ)) (NormedSpace.exp (gl (aD μ)) v) = Mm μ v := by
  unfold aN aD Mm
  rw [exp_D hμ, exp_N]
  have h1 : (μ.im : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have h2 : (((v.re : ℂ) + (μ.im : ℂ) * Complex.I * (v.im : ℂ)).im : ℂ) = (μ.im : ℂ) * (v.im : ℂ) := by simp
  rw [h2]
  push_cast
  conv_rhs => rw [← Complex.re_add_im μ]
  field_simp
  ring

theorem exp_inj (X : ℂ →L[ℝ] ℂ) {v : ℂ} (h : NormedSpace.exp X v = 0) : v = 0 := by
  let +nondep : NormedAlgebra ℚ (ℂ →L[ℝ] ℂ) := NormedAlgebra.restrictScalars ℚ ℝ (ℂ →L[ℝ] ℂ)
  have h1 : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl X)), neg_add_cancel, NormedSpace.exp_zero]
  have h2 := congrArg (fun A : ℂ →L[ℝ] ℂ => A v) h1
  have h3 : NormedSpace.exp (-X) (NormedSpace.exp X v) = v := h2
  rw [← h3, h, map_zero]

section F

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {P : Type*} [TopologicalSpace P] {q : P → B → ℂ} {x : P → Reg cs} {p : P} {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- `n` elements of a real form that are independent over the reals are a frame -/
theorem frame_of_indep (hM : IsIrreducible M) (hR : IsRealForm cs χ R) {e : Reg cs} {g : (B → ℂ) → B → ℂ} (hg : ∀ i, (fun z => g z i) ∈ R e)
    (hi : ∀ c : B → ℝ, (∀ᶠ z in 𝓝 (vc cs e.1), ∑ i, (c i : ℂ) * g z i = 0) → c = 0) : IsFrame cs χ g e := by
  obtain ⟨q, hq⟩ := rf_near hR e
  have hq := hq.self_of_nhds
  obtain ⟨C, hC⟩ := CLMAXI.real_mat (g := g) (q := q) fun i => (hq.2 _).1 (hg i)
  have h0 : IsUnit C := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hvN⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hv (hi v (hC.mono fun z hz => ?_))
    have h2 : ∑ i, (v i : ℂ) * g z i = ∑ j, ((Matrix.vecMul v C j : ℝ) : ℂ) * q z j := by
      rw [hz]
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h2, hvN]; simp
  obtain ⟨u, rfl⟩ := h0
  have m1 : ∀ w, ((u : Matrix B B ℝ).map ((↑) : ℝ → ℂ)).mulVec ((((u⁻¹ : (Matrix B B ℝ)ˣ) : Matrix B B ℝ).map ((↑) : ℝ → ℂ)).mulVec w) = w := fun w => by
    have h1 : (u : Matrix B B ℝ).map ((↑) : ℝ → ℂ) * ((u⁻¹ : (Matrix B B ℝ)ˣ) : Matrix B B ℝ).map ((↑) : ℝ → ℂ) = 1 := by
      have := (Matrix.map_mul (L := (u : Matrix B B ℝ)) (M := ((u⁻¹ : (Matrix B B ℝ)ˣ) : Matrix B B ℝ)) (f := Complex.ofRealHom)).symm
      rw [Units.mul_inv] at this
      refine this.trans ?_
      ext i j; simp [Matrix.one_apply, apply_ite]
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have m2 : ∀ w, (((u⁻¹ : (Matrix B B ℝ)ˣ) : Matrix B B ℝ).map ((↑) : ℝ → ℂ)).mulVec (((u : Matrix B B ℝ).map ((↑) : ℝ → ℂ)).mulVec w) = w := fun w => by
    have h1 : ((u⁻¹ : (Matrix B B ℝ)ˣ) : Matrix B B ℝ).map ((↑) : ℝ → ℂ) * (u : Matrix B B ℝ).map ((↑) : ℝ → ℂ) = 1 := by
      have := (Matrix.map_mul (M := (u : Matrix B B ℝ)) (L := ((u⁻¹ : (Matrix B B ℝ)ˣ) : Matrix B B ℝ)) (f := Complex.ofRealHom)).symm
      rw [Units.inv_mul] at this
      refine this.trans ?_
      ext i j; simp [Matrix.one_apply, apply_ite]
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  let L : (B → ℂ) ≃L[ℂ] (B → ℂ) := ContinuousLinearEquiv.equivOfInverse (Matrix.mulVecLin ((u : Matrix B B ℝ).map ((↑) : ℝ → ℂ))).toContinuousLinearMap
    (Matrix.mulVecLin (((u⁻¹ : (Matrix B B ℝ)ˣ) : Matrix B B ℝ).map ((↑) : ℝ → ℂ))).toContinuousLinearMap m2 m1
  obtain ⟨g₀, k0⟩ := (CLJOIN.flatW cs χ hM).2 (vc cs e.1) ((CLJOIN.prodF_reg cs _).2 e.2)
  obtain ⟨-, -, -, k1⟩ := k0.self_of_nhds
  obtain ⟨T, hT⟩ := (k1 q).1 ((CLJOIN.frW_iff cs χ _ q).2 hq.1)
  refine (CLJOIN.frW_iff cs χ e g).1 ((k1 g).2 ⟨T.trans L, ?_⟩)
  filter_upwards [hC, hT] with z a b
  rw [a, b]; rfl

theorem frame_indep {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : IsFrame cs χ g e) {c : B → ℝ} (hc : ∀ᶠ z in 𝓝 (vc cs e.1), ∑ i, (c i : ℂ) * g z i = 0) : c = 0 := by
  have h1 : (fun i => (c i : ℂ)) = 0 := CLMAXI.frame_uniq h (hc.mono fun z hz => by rw [hz]; simp)
  funext i
  exact Complex.ofReal_eq_zero.1 (congrFun h1 i)

/-- one step of the flow -/
theorem flow1 (hM : IsIrreducible M) (hR : IsRealForm cs χ R) {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : Continuous fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2) (hm : Moves cs R Φ (fun a => NormedSpace.exp (gl a)))
    (hx : ContinuousAt x p) (h : RFr (χ := χ) R q x p) {a : P → ℂ × ℂ} (ha : ContinuousAt a p) :
    ContinuousAt (fun p => Φ (a p) (x p)) p ∧ RFr (χ := χ) R (fun p i => NormedSpace.exp (gl (a p)) (q p i)) (fun p => Φ (a p) (x p)) p := by
  obtain ⟨g, ⟨hg1, hg2⟩, hg3⟩ := h
  have c1 : ContinuousAt (fun p => ((a p, x p) : (ℂ × ℂ) × Reg cs)) p := ha.prodMk hx
  refine ⟨ContinuousAt.comp (g := fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2) (f := fun p => (a p, x p)) hΦ.continuousAt c1, ?_⟩
  choose f hfR hf using fun i => hm (a p) (x p) (fun z => g z i) (hg3 i)
  have hfr : IsFrame cs χ (fun z i => f i z) (Φ (a p) (x p)) := by
    refine frame_of_indep hM hR hfR fun c hc => frame_indep hg1 ?_
    have c2 : Continuous fun e' : Reg cs => ((a p, e') : (ℂ × ℂ) × Reg cs) := Continuous.prodMk_right _
    have h1 : ∀ᶠ e' in 𝓝 (x p), ∑ i, (c i : ℂ) * f i (vc cs (Φ (a p) e').1) = 0 :=
      ((hΦ.comp c2).tendsto (x p)).eventually (ev_iff.2 hc)
    refine ev_iff.1 ?_
    filter_upwards [h1, (c2.tendsto (x p)).eventually (eventually_all.2 hf)] with e' b1 b2
    refine exp_inj (gl (a p)) ?_
    rw [← b1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [b2 i, ← Complex.real_smul, map_smul, Complex.real_smul]; rfl
  refine ⟨fun z i => f i z, ⟨hfr, ?_⟩, hfR⟩
  filter_upwards [c1.eventually (eventually_all.2 hf), hg2] with p' b1 b2
  funext i
  show f i _ = _
  rw [b1 i]
  show NormedSpace.exp (gl (a p')) (g (vc cs (x p').1) i) = _
  rw [b2]

theorem RFr.congr {q' : P → B → ℂ} (h : RFr (χ := χ) R q x p) (he : ∀ᶠ p' in 𝓝 p, q p' = q' p') : RFr (χ := χ) R q' x p := by
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨g, ⟨h1, by filter_upwards [h2, he] with p' a b; rw [a, b]⟩, h3⟩

/-- the two steps of the flow -/
noncomputable def fl (Φ : ℂ × ℂ → Reg cs → Reg cs) (μ : ℂ) (e : Reg cs) : Reg cs := Φ (aN μ) (Φ (aD μ) e)

theorem fl_I {Φ : ℂ × ℂ → Reg cs → Reg cs} (h0 : ∀ e, Φ 0 e = e) (e : Reg cs) : fl Φ Complex.I e = e := by
  have h1 : aD Complex.I = 0 := by unfold aD; simp
  have h2 : aN Complex.I = 0 := by unfold aN; simp
  unfold fl; rw [h1, h2, h0, h0]

/-- **(L6)** the flow moves a lift with real frames to a lift with real frames, with the matrix `v ↦ Re v + μ Im v` -/
theorem flow2 (hM : IsIrreducible M) (hR : IsRealForm cs χ R) {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : Continuous fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2) (hm : Moves cs R Φ (fun a => NormedSpace.exp (gl a)))
    (hx : ContinuousAt x p) (h : RFr (χ := χ) R q x p) {μ : P → ℂ} (hc : ContinuousAt μ p) (h0 : 0 < (μ p).im) :
    ContinuousAt (fun p => fl Φ (μ p) (x p)) p ∧ RFr (χ := χ) R (fun p i => Mm (μ p) (q p i)) (fun p => fl Φ (μ p) (x p)) p := by
  have c1 : ContinuousAt (fun p => (μ p).im) p := Complex.continuous_im.continuousAt.comp hc
  have c2 : ContinuousAt (fun p => (μ p).re) p := Complex.continuous_re.continuousAt.comp hc
  have a1 : ContinuousAt (fun p => aD (μ p)) p := by
    have := (Complex.continuous_ofReal.continuousAt.comp (c1.log h0.ne')).div_const 2
    exact this.prodMk ((Complex.continuous_ofReal.continuousAt.comp (c1.log h0.ne')).neg.div_const 2)
  have a2 : ContinuousAt (fun p => aN (μ p)) p := by
    have h1 : ContinuousAt (fun p => Complex.I * (((μ p).re / (μ p).im : ℝ) : ℂ)) p := continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (c2.div c1 h0.ne'))
    exact (h1.neg.div_const 2).prodMk (h1.div_const 2)
  obtain ⟨b1, b2⟩ := flow1 hM hR hΦ hm hx h a1
  obtain ⟨b3, b4⟩ := flow1 hM hR hΦ hm b1 b2 a2
  refine ⟨b3, b4.congr ?_⟩
  filter_upwards [c1.eventually (lt_mem_nhds h0)] with p' hp'
  funext i
  exact exp_two hp' _

end F

end CLBASE

end

section

open Topology Filter Set

namespace CLBASE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open CLMAXI (IsFrame IsRealForm rv rv_emb ev_iff frame_inv frame_an frame_ev RF rf_near)

open CLJOIN (Qb IsRLift Qb_cont)

section Plane

theorem polar_conn {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected) {A : Set ℂ} (h1 : ∀ l ∈ A, 0 < ‖l‖ ∧ ‖l‖ ∈ I ∧ l.arg ∈ J)
    (h2 : ∀ r θ : ℝ, 0 < r → r ∈ I → θ ∈ J → (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ A) : IsPreconnected A := by
  have e : A = (fun x : ℝ × ℝ => (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)) '' ((I ∩ Ioi 0) ×ˢ J) := by
    ext l
    constructor
    · intro hl
      obtain ⟨a, b, c⟩ := h1 l hl
      exact ⟨(‖l‖, l.arg), ⟨⟨b, a⟩, c⟩, Complex.norm_mul_exp_arg_mul_I l⟩
    · rintro ⟨⟨r, θ⟩, ⟨⟨a, b⟩, c⟩, rfl⟩
      exact h2 r θ b a c
  rw [e]
  exact ((hI.inter ordConnected_Ioi).isPreconnected.prod hJ.isPreconnected).image _ (by fun_prop)

theorem pol_norm {r θ : ℝ} (hr : 0 < r) : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]

theorem pol_re (r θ : ℝ) : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem pol_im (r θ : ℝ) : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- the part of the region `TQ` with radii in `I` -/
def An (I : Set ℝ) : Set ℂ := {l | l ∈ TQ ∧ ‖l‖ ∈ I}

def AnU (I : Set ℝ) : Set ℂ := {l | 0 < l.im ∧ ‖l‖ ∈ I}

def AnL (I : Set ℝ) : Set ℂ := {l | (0 < l.re ∧ l.im < 0) ∧ ‖l‖ ∈ I}

theorem TQ_open : IsOpen TQ := (isOpen_lt continuous_const Complex.continuous_re).union (isOpen_lt continuous_const Complex.continuous_im)

theorem TQ_ne {l : ℂ} (h : l ∈ TQ) : l ≠ 0 := by rintro rfl; rcases h with h | h <;> simp at h

theorem An_open {I : Set ℝ} (hI : IsOpen I) : IsOpen (An I) := TQ_open.inter (hI.preimage continuous_norm)

theorem AnU_open {I : Set ℝ} (hI : IsOpen I) : IsOpen (AnU I) := (isOpen_lt continuous_const Complex.continuous_im).inter (hI.preimage continuous_norm)

theorem AnL_open {I : Set ℝ} (hI : IsOpen I) : IsOpen (AnL I) := ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)).inter (hI.preimage continuous_norm)

theorem AnU_sub {I : Set ℝ} : AnU I ⊆ An I := fun l h => ⟨Or.inr h.1, h.2⟩

theorem AnL_sub {I : Set ℝ} : AnL I ⊆ An I := fun l h => ⟨Or.inl h.1.1, h.2⟩

theorem An_conn {I : Set ℝ} (hI : I.OrdConnected) : IsPreconnected (An I) := by
  have pi0 := Real.pi_pos
  refine polar_conn hI (ordConnected_Ioo (a := -(Real.pi / 2)) (b := Real.pi)) (fun l hl => ⟨norm_pos_iff.2 (TQ_ne hl.1), hl.2, ?_, ?_⟩) fun r θ hr hrI hθ => ⟨?_, by rw [pol_norm hr]; exact hrI⟩
  · rcases hl.1 with h | h
    · exact (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h))).1
    · have := Complex.arg_nonneg_iff.2 (show 0 ≤ l.im from le_of_lt h); linarith
  · rcases hl.1 with h | h
    · exact Complex.arg_lt_pi_iff.2 (Or.inl (le_of_lt h))
    · exact Complex.arg_lt_pi_iff.2 (Or.inr (ne_of_gt h))
  · rcases lt_or_ge θ (Real.pi / 2) with h | h
    · refine Or.inl ?_
      rw [pol_re]; exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨hθ.1, h⟩)
    · refine Or.inr ?_
      rw [pol_im]; exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by linarith) hθ.2)

theorem AnU_conn {I : Set ℝ} (hI : I.OrdConnected) : IsPreconnected (AnU I) := by
  have pi0 := Real.pi_pos
  refine polar_conn hI (ordConnected_Ioo (a := 0) (b := Real.pi)) (fun l hl => ⟨norm_pos_iff.2 (by rintro rfl; simpa using hl.1), hl.2, ?_, ?_⟩) fun r θ hr hrI hθ => ⟨?_, by rw [pol_norm hr]; exact hrI⟩
  · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hl.1.le) fun h => ?_
    have := (Complex.arg_eq_zero_iff.1 h.symm).2; exact hl.1.ne' this
  · exact Complex.arg_lt_pi_iff.2 (Or.inr hl.1.ne')
  · rw [pol_im]; exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

theorem AnL_conn {I : Set ℝ} (hI : I.OrdConnected) : IsPreconnected (AnL I) := by
  have pi0 := Real.pi_pos
  refine polar_conn hI (ordConnected_Ioo (a := -(Real.pi / 2)) (b := 0)) (fun l hl => ⟨norm_pos_iff.2 (by rintro rfl; simpa using hl.1.1), hl.2, ?_, ?_⟩) fun r θ hr hrI hθ => ⟨⟨?_, ?_⟩, by rw [pol_norm hr]; exact hrI⟩
  · exact (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hl.1.1))).1
  · exact Complex.arg_neg_iff.2 hl.1.2
  · rw [pol_re]; exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2]⟩)
  · rw [pol_im]; exact mul_neg_of_pos_of_neg hr (Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 (by linarith [hθ.1]))

/-- the point of `An I` with radius `r` below the real axis -/
noncomputable def lp (r : ℝ) : ℂ := (r : ℂ) * (3 / 5 - 4 / 5 * Complex.I)

theorem lp_re (r : ℝ) : (lp r).re = 3 / 5 * r := by unfold lp; rw [Complex.re_ofReal_mul]; simp; ring

theorem lp_im (r : ℝ) : (lp r).im = -(4 / 5 * r) := by unfold lp; rw [Complex.im_ofReal_mul]; simp; ring

theorem lp_norm {r : ℝ} (hr : 0 < r) : ‖lp r‖ = r := by
  have h : ‖lp r‖ ^ 2 = r ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, lp_re, lp_im]; ring
  exact (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 h

theorem lp_mem {I : Set ℝ} {r : ℝ} (hr : 0 < r) (hI : r ∈ I) : lp r ∈ AnL I := ⟨⟨by rw [lp_re]; positivity, by rw [lp_im]; linarith⟩, by rw [lp_norm hr]; exact hI⟩

theorem ip_mem {I : Set ℝ} {r : ℝ} (hr : 0 < r) (hI : r ∈ I) : (r : ℂ) * Complex.I ∈ AnU I :=
  ⟨by simpa using hr, by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]; exact hI⟩

end Plane

section Span

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] {q : P → B → ℂ} {p : P}

theorem sp_of_lines (h : ∀ j, ∃ (κ : ℂ) (f : ℝ → P), κ ≠ 0 ∧ ContinuousAt f 0 ∧ f 0 = p ∧ ∀ t : ℝ, q (f t) = q p + ((t : ℂ) * κ) • Pi.single j 1) : Sp q p := by
  intro T hT
  have h0 := hT.self_of_nhds
  have h1 : ∀ j, T (Pi.single j 1) = Pi.single j 1 := fun j => by
    obtain ⟨κ, f, hκ, hf, hf0, h⟩ := h j
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), T (q (f t)) = q (f t) := hf.eventually (by rw [hf0]; exact hT)
    obtain ⟨t, ht, ht0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
    rw [h t, map_add, h0, map_smul] at ht
    have h3 : (t : ℂ) * κ ≠ 0 := mul_ne_zero (by exact_mod_cast ht0) hκ
    exact smul_right_injective _ h3 (add_left_cancel ht)
  intro w
  have h4 : w = ∑ j, w j • (Pi.single j 1 : B → ℂ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h4]
  conv_rhs => rw [h4]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h1]

theorem Sp.of_comp {f : Z → P} {z : Z} (hf : ContinuousAt f z) (h : Sp (q ∘ f) z) : Sp q (f z) := fun T hT => h T (hf.eventually hT)

theorem Qb_add (v : B → ℝ) (l : ℂ) (j : B) (t : ℝ) : Qb χ (v + t • Pi.single j 1, l) = Qb χ (v, l) + ((t : ℂ) * (if χ.colour j = true then 1 else l)) • Pi.single j 1 := by
  funext i
  rcases eq_or_ne i j with rfl | hi
  · by_cases hc : χ.colour i = true <;> simp [Qb, hc] <;> ring
  · have h1 : (((t : ℂ) * (if χ.colour j = true then 1 else l)) • (Pi.single j 1 : B → ℂ)) i = 0 := by
      rw [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero]
    rw [Pi.add_apply, h1, add_zero]
    by_cases hc : χ.colour i = true <;> simp [Qb, hc, Pi.single_eq_of_ne hi]

theorem sp_v {l : ℂ} (hl : l ≠ 0) (v : B → ℝ) : Sp (fun v : B → ℝ => Qb χ (v, l)) v :=
  sp_of_lines fun j => ⟨if χ.colour j = true then 1 else l, fun t => v + t • Pi.single j 1, by split_ifs; exacts [one_ne_zero, hl], by fun_prop, by simp, fun t => Qb_add v l j t⟩

theorem sp_Qb {a : (B → ℝ) × ℂ} (hl : a.2 ≠ 0) : Sp (Qb χ) a :=
  Sp.of_comp (f := fun v : B → ℝ => (v, a.2)) (z := a.1) (by fun_prop) (sp_v hl a.1)

end Span

end CLBASE

end

section

open Topology Filter Set

namespace CLBASE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open CLMAXI (IsFrame IsRealForm rv rv_emb ev_iff frame_inv frame_an frame_ev RF rf_near)

open CLJOIN (Qb IsRLift Qb_cont)

section E

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the scalings `s = 1` -/
def one (B : Type) : B → ℝ := fun _ => 1

/-- the open orthant -/
def Po (B : Type) : Set (B → ℝ) := {v | ∀ j, 0 < v j}

/-- the data of the proof: the real form `R` with the real frame `Q` on the tube, the inverse `ψ` of the edge map on the chamber, the flow `Φ` -/
structure Ctx (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (ψ : (B → ℝ) → B → ℝ) (Φ : ℂ × ℂ → Reg cs → Reg cs) : Prop where
  hM : IsIrreducible M
  hω : IsFundamentalWeights M ω
  hp : IsEdgeBasis cs χ ω p
  hR : IsRealForm cs χ R
  hQ : ∀ e : Reg cs, vc cs e.1 ∈ tube M → ∀ i, (fun z => QQ χ (one B) p z i) ∈ R e
  hψ : ∀ v ∈ Po B, ψ v ∈ oCh M ∧ PP p (ψ v) = v
  hψc : ∀ v ∈ Po B, ContinuousAt ψ v
  hΦ : Continuous fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2
  h0 : ∀ e, Φ 0 e = e
  hm : Moves cs R Φ (fun a => NormedSpace.exp (gl a))

theorem ctx_ex (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p) (hF : Flow cs χ) :
    ∃ R ψ Φ, Ctx cs χ ω p R ψ Φ := by
  obtain ⟨q, E⟩ := CLCROSS.eb_of hM hω hp
  choose dd d1 d2 d3 using CLHREAL.numbers cs hM h2 hω E
  have D : CLHREAL.TD cs χ p dd := ⟨fun s hs j k => d3 j s hs k, d1, (CLHREAL.half_bc cs hM h2 hω E d1 (fun j k => d2 j k) fun s hs j k => d3 j s hs k).1⟩
  obtain ⟨hR, hRe⟩ := CLHREAL.real_form cs hM hω E D
  obtain ⟨Φ, a1, a2, a3⟩ := hF _ hR
  obtain ⟨ψ, b1, b2, b3, b4⟩ := PP_symm cs hM hω hp
  refine ⟨_, ψ, Φ, hM, hω, hp, hR, fun e het i => (hRe e het _).2 ⟨Pi.single i 1, Eventually.of_forall fun z => ?_⟩, fun v hv => ⟨b3 v hv, (b1 v fun j => (hv j).le).2⟩, fun v hv => (b4 v hv).continuousAt, a1, a2, a3⟩
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  show kc χ i * (((1 : ℝ) : ℂ) * p i z) = ((1 : ℝ) : ℂ) * ((if χ.colour i then 1 else Complex.I) * p i z)
  unfold kc; ring

theorem Po_open : IsOpen (Po B) := by
  have : Po B = ⋂ j, {v | 0 < v j} := by ext v; simp [Po]
  rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)

theorem Po_convex : Convex ℝ (Po B) := CLORTH.orth_convex

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

/-- the chamber point with the values `v` -/
noncomputable def ch (cs : CoxeterSystem M W) (e₀ : Reg cs) (ψ : (B → ℝ) → B → ℝ) (v : B → ℝ) : Reg cs := lif cs e₀ (re2c (ψ v))

theorem re2c_cont : Continuous (re2c : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

theorem ch_tube (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {x : B → ℝ} (hx : x ∈ oCh M) : re2c x ∈ tube M := by
  rw [show re2c x = tp cs χ 0 x by unfold tp; simp]; exact tp_tube cs hM ⟨by linarith [Real.pi_pos], Real.pi_pos⟩ hx

theorem QQ_ch (C : Ctx cs χ ω p R ψ Φ) {x : B → ℝ} (hx : x ∈ oCh M) : QQ χ (one B) p (re2c x) = Qb χ (PP p x, Complex.I) := by
  funext j
  rw [CLCROSS.QQ_real (s := one B) C.hM C.hω C.hp (fun _ => one_pos) (fun i => (hx i).le) j]
  unfold kc Qb one
  by_cases hc : χ.colour j = true <;> simp [hc]

theorem ch_vc (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {v : B → ℝ} (hv : v ∈ Po B) : vc cs (ch cs e₀ ψ v).1 = re2c (ψ v) :=
  lif_vc cs e₀ (tube_reg cs C.hM χ (ch_tube cs C.hM χ (C.hψ v hv).1))

theorem ch_cont (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {v : B → ℝ} (hv : v ∈ Po B) : ContinuousAt (ch cs e₀ ψ) v :=
  ContinuousAt.comp (g := lif cs e₀) (f := fun v => re2c (ψ v)) (lif_cont cs C.hM χ e₀ (ch_tube cs C.hM χ (C.hψ v hv).1)) (re2c_cont.continuousAt.comp (C.hψc v hv))

theorem Q_frame (C : Ctx cs χ ω p R ψ Φ) {e : Reg cs} (he : vc cs e.1 ∈ tube M) : IsFrame cs χ (QQ χ (one B) p) e := QQ_frame cs C.hM C.hω C.hp (fun _ => one_pos) he

theorem ch_rfr (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {v : B → ℝ} (hv : v ∈ Po B) : Fr1 cs χ (fun v => Qb χ (v, Complex.I)) (ch cs e₀ ψ) (QQ χ (one B) p) v ∧ RFr (χ := χ) R (fun v => Qb χ (v, Complex.I)) (ch cs e₀ ψ) v := by
  have ht : vc cs (ch cs e₀ ψ v).1 ∈ tube M := by rw [ch_vc C e₀ hv]; exact ch_tube cs C.hM χ (C.hψ v hv).1
  have h1 : Fr1 cs χ (fun v => Qb χ (v, Complex.I)) (ch cs e₀ ψ) (QQ χ (one B) p) v := by
    refine ⟨Q_frame C ht, ?_⟩
    have hP : ∀ᶠ v in 𝓝 v, v ∈ Po B := Po_open.eventually_mem hv
    filter_upwards [hP] with v' hv'
    rw [ch_vc C e₀ hv', QQ_ch C (C.hψ v' hv').1, (C.hψ v' hv').2]
  exact ⟨h1, _, h1, C.hQ _ ht⟩

theorem atch_uniq (C : Ctx cs χ ω p R ψ Φ) {v : B → ℝ} {σ : ℝ} {e e' : Reg cs} (h : AtCh cs χ p v σ e) (h' : AtCh cs χ p v σ e') : e = e' := by
  obtain ⟨y, h1, h2, h3⟩ := h
  obtain ⟨y', h1', h2', h3'⟩ := h'
  have h4 : y = y' := PP_inj cs C.hM C.hω C.hp (fun i => (h1 i).le) (fun i => (h1' i).le) (funext fun j => by rw [h3, h3'])
  exact CLJOIN.vc_inj cs (by rw [h2, h2', h4])

/-- `X₊`: the lift over `{v > 0} × {Im λ > 0}` -/
noncomputable def Xp (cs : CoxeterSystem M W) (e₀ : Reg cs) (ψ : (B → ℝ) → B → ℝ) (Φ : ℂ × ℂ → Reg cs → Reg cs) (a : (B → ℝ) × ℂ) : Reg cs := fl Φ a.2 (ch cs e₀ ψ a.1)

def UH : Set ℂ := {l | 0 < l.im}

def LH : Set ℂ := {l | l.im < 0}

theorem UH_open : IsOpen UH := isOpen_lt continuous_const Complex.continuous_im

theorem LH_open : IsOpen LH := isOpen_lt Complex.continuous_im continuous_const

theorem UH_convex : Convex ℝ UH := convex_halfSpace_im_gt 0

theorem LH_convex : Convex ℝ LH := convex_halfSpace_im_lt 0

theorem UH_ne {l : ℂ} (h : l ∈ UH) : l ≠ 0 := by rintro rfl; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from h)

theorem LH_ne {l : ℂ} (h : l ∈ LH) : l ≠ 0 := by rintro rfl; exact lt_irrefl _ (show (0 : ℂ).im < (0 : ℝ) from h)

theorem Mm_Qb {μ l l' : ℂ} (h : Mm μ l = l') (v : B → ℝ) (i : B) : Mm μ (Qb χ (v, l) i) = Qb χ (v, l') i := by
  unfold Qb
  by_cases hc : χ.colour i = true
  · simp [hc, Mm]
  · simp only [hc, ← h, Mm]
    simp; ring

theorem Mm_I (μ : ℂ) : Mm μ Complex.I = μ := by simp [Mm]

theorem lo_of_rfr {P : Type*} [TopologicalSpace P] {q : P → B → ℂ} {S : Set P} {x : P → Reg cs} (h : ∀ p ∈ S, ContinuousAt x p ∧ RFr (χ := χ) R q x p) : LO cs χ q S x :=
  ⟨fun p hp => (h p hp).1.continuousWithinAt, fun p hp => by obtain ⟨-, g, hg, -⟩ := h p hp; exact ⟨g, hg⟩⟩

theorem RFr.comp {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] {q : P → B → ℂ} {x : P → Reg cs} {f : Z → P} {z : Z} (h : RFr (χ := χ) R q x (f z)) (hf : ContinuousAt f z) : RFr (χ := χ) R (q ∘ f) (x ∘ f) z := by
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨g, ⟨h1, hf.eventually h2⟩, h3⟩

theorem RFr.of_eq {P : Type*} [TopologicalSpace P] {q : P → B → ℂ} {x x' : P → Reg cs} {a : P} (h : RFr (χ := χ) R q x a) (he : ∀ᶠ a' in 𝓝 a, x a' = x' a') : RFr (χ := χ) R q x' a := by
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := h
  have h0 := he.self_of_nhds
  exact ⟨g, ⟨by rw [← h0]; exact h1, by filter_upwards [h2, he] with a' b c; rw [← c]; exact b⟩, by rw [← h0]; exact h3⟩

theorem Xp_rfr (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {a : (B → ℝ) × ℂ} (ha : a ∈ Po B ×ˢ UH) : ContinuousAt (Xp cs e₀ ψ Φ) a ∧ RFr (χ := χ) R (Qb χ) (Xp cs e₀ ψ Φ) a := by
  have c1 : ContinuousAt (fun a : (B → ℝ) × ℂ => ch cs e₀ ψ a.1) a := ContinuousAt.comp (g := ch cs e₀ ψ) (f := Prod.fst) (ch_cont C e₀ ha.1) continuousAt_fst
  have c2 : RFr (χ := χ) R (fun a : (B → ℝ) × ℂ => Qb χ (a.1, Complex.I)) (fun a : (B → ℝ) × ℂ => ch cs e₀ ψ a.1) a := RFr.comp (f := Prod.fst) (z := a) (ch_rfr C e₀ ha.1).2 continuousAt_fst
  obtain ⟨h1, h2⟩ := flow2 C.hM C.hR C.hΦ C.hm c1 c2 (μ := Prod.snd) continuousAt_snd ha.2
  exact ⟨h1, h2.congr (Eventually.of_forall fun a' => funext fun i => Mm_Qb (Mm_I _) _ _)⟩

theorem Xp_lo (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) : LO cs χ (Qb χ) (Po B ×ˢ UH) (Xp cs e₀ ψ Φ) := lo_of_rfr fun a ha => Xp_rfr C e₀ ha

/-- the white entries times `σ` -/
def sc (χ : Bicolouring cs) (a : (B → ℝ) × ℝ) : B → ℝ := fun j => if χ.colour j = true then a.1 j else a.2 * a.1 j

theorem sc_cont : Continuous (sc χ) := continuous_pi fun j => by
  unfold sc
  split_ifs <;> fun_prop

theorem sc_mem {a : (B → ℝ) × ℝ} (ha : a ∈ Po B ×ˢ Ioi (0 : ℝ)) : sc χ a ∈ Po B := fun j => by
  unfold sc
  split_ifs
  exacts [ha.1 j, mul_pos ha.2 (ha.1 j)]

theorem sc_one (v : B → ℝ) : sc χ (v, 1) = v := by funext j; simp [sc]

/-- the family over the start points `λ = iσ` -/
noncomputable def Qi (χ : Bicolouring cs) (a : (B → ℝ) × ℝ) : B → ℂ := Qb χ (a.1, (a.2 : ℂ) * Complex.I)

theorem Qi_sc (a : (B → ℝ) × ℝ) : Qb χ (sc χ a, Complex.I) = Qi χ a := by
  funext j
  unfold Qi Qb sc
  by_cases hc : χ.colour j = true
  · simp [hc]
  · simp [hc]; ring

theorem Xi_lo (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) : LO cs χ (Qi χ) (Po B ×ˢ Ioi (0 : ℝ)) (fun a => Xp cs e₀ ψ Φ (a.1, (a.2 : ℂ) * Complex.I)) := by
  have hσI : Continuous fun a : (B → ℝ) × ℝ => ((a.1, (a.2 : ℂ) * Complex.I) : (B → ℝ) × ℂ) := by fun_prop
  exact LO.comp (f := fun a : (B → ℝ) × ℝ => ((a.1, (a.2 : ℂ) * Complex.I) : (B → ℝ) × ℂ)) (Xp_lo C e₀) (Po_open.prod UH_open) (Po_open.prod isOpen_Ioi) hσI.continuousOn fun a ha =>
    ⟨ha.1, show 0 < ((a.2 : ℂ) * Complex.I).im by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact ha.2⟩

theorem ci_lo (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) : LO cs χ (Qi χ) (Po B ×ˢ Ioi (0 : ℝ)) (fun a => ch cs e₀ ψ (sc χ a)) := by
  have l3 : LO cs χ (fun v => Qb χ (v, Complex.I)) (Po B) (ch cs e₀ ψ) := lo_of_rfr fun v hv => ⟨ch_cont C e₀ hv, (ch_rfr C e₀ hv).2⟩
  have l4 := LO.comp (f := sc χ) l3 Po_open (Po_open.prod isOpen_Ioi) sc_cont.continuousOn fun a ha => sc_mem ha
  have e : ((fun v => Qb χ (v, Complex.I)) ∘ sc χ) = Qi χ := funext Qi_sc
  rw [e] at l4; exact l4

theorem sp_Qi {a : (B → ℝ) × ℝ} (ha : a.2 ≠ 0) : Sp (Qi χ) a := by
  have h : Sp (Qi χ ∘ fun v : B → ℝ => (v, a.2)) a.1 := sp_v (l := (a.2 : ℂ) * Complex.I) (mul_ne_zero (Complex.ofReal_ne_zero.2 ha) Complex.I_ne_zero) a.1
  exact Sp.of_comp (f := fun v : B → ℝ => (v, a.2)) (z := a.1) (by fun_prop) h

/-- `X₊(v, iσ)` is the chamber point with the values `v_j` (black), `σ v_j` (white) -/
theorem Xp_ch (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {v : B → ℝ} (hv : v ∈ Po B) {σ : ℝ} (hσ : 0 < σ) : AtCh cs χ p v σ (Xp cs e₀ ψ Φ (v, (σ : ℂ) * Complex.I)) := by
  have hSo : IsOpen (Po B ×ˢ Ioi (0 : ℝ)) := Po_open.prod isOpen_Ioi
  have hSc : IsPreconnected (Po B ×ˢ Ioi (0 : ℝ)) := (Po_convex.prod (convex_Ioi 0)).isPreconnected
  have h1 : (v, (1 : ℝ)) ∈ Po B ×ˢ Ioi (0 : ℝ) := ⟨hv, show (0 : ℝ) < 1 from one_pos⟩
  have hs : Sh cs χ (Qi χ) (fun a => Xp cs e₀ ψ Φ (a.1, (a.2 : ℂ) * Complex.I)) (fun a => ch cs e₀ ψ (sc χ a)) (v, 1) := by
    refine LO.sub (f := fun v : B → ℝ => (v, (1 : ℝ))) (z := v) C.hM hSo hSo (Xi_lo C e₀) (ci_lo C e₀) (by fun_prop) h1 h1 ?_ (Eventually.of_forall fun v' => ?_)
    · exact sp_v (l := ((1 : ℝ) : ℂ) * Complex.I) (mul_ne_zero (by simp) Complex.I_ne_zero) v
    · show fl Φ (((1 : ℝ) : ℂ) * Complex.I) (ch cs e₀ ψ v') = ch cs e₀ ψ (sc χ (v', 1))
      rw [Complex.ofReal_one, one_mul, fl_I C.h0, sc_one]
  have h := (Xi_lo C e₀).uniq C.hM hSo hSc (fun a ha => sp_Qi (ne_of_gt ha.2)) (ci_lo C e₀) h1 hs (v, σ) ⟨hv, hσ⟩
  have hv' : sc χ (v, σ) ∈ Po B := sc_mem ⟨hv, hσ⟩
  refine ⟨ψ (sc χ (v, σ)), (C.hψ _ hv').1, ?_, fun j => by rw [(C.hψ _ hv').2]; rfl⟩
  rw [show Xp cs e₀ ψ Φ (v, (σ : ℂ) * Complex.I) = ch cs e₀ ψ (sc χ (v, σ)) from h, ch_vc C e₀ hv']

end E

end CLBASE

end

section

open Topology Filter Set

namespace CLBASE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open CLMAXI (IsFrame IsRealForm rv rv_emb ev_iff frame_inv frame_an frame_ev RF rf_near)

open CLJOIN (Qb IsRLift Qb_cont)

section E

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

/-- two lifts of the family over `V × A` that agree over `V × {l₀}` are equal -/
theorem uniq_v (hM : IsIrreducible M) {V : Set (B → ℝ)} {A : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) (hA : IsOpen A) (hAc : IsPreconnected A) (h0 : ∀ l ∈ A, l ≠ 0) {x x' : (B → ℝ) × ℂ → Reg cs}
    (h : LO cs χ (Qb χ) (V ×ˢ A) x) (h' : LO cs χ (Qb χ) (V ×ˢ A) x') {v₀ : B → ℝ} {l₀ : ℂ} (hv : v₀ ∈ V) (hl : l₀ ∈ A) (he : ∀ᶠ v in 𝓝 v₀, x (v, l₀) = x' (v, l₀)) : ∀ a ∈ V ×ˢ A, x a = x' a := by
  have hS := hV.prod hA
  have h1 : (v₀, l₀) ∈ V ×ˢ A := ⟨hv, hl⟩
  exact h.uniq hM hS (hVc.prod hAc) (fun a ha => sp_Qb (h0 _ ha.2)) h' h1
    (LO.sub (f := fun v : B → ℝ => (v, l₀)) (z := v₀) hM hS hS h h' (by fun_prop) h1 h1 (sp_v (h0 _ hl) v₀) he)

/-- the parameter of the flow from `λ₀ = lp r` to `λ` -/
noncomputable def mu (r : ℝ) (l : ℂ) : ℂ := (((3 / 5 * r : ℝ) : ℂ) - l) / ((4 / 5 * r : ℝ) : ℂ)

theorem mu_im (r : ℝ) (l : ℂ) : (mu r l).im = -l.im / (4 / 5 * r) := by unfold mu; rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, zero_sub]

theorem mu_re (r : ℝ) (l : ℂ) : (mu r l).re = (3 / 5 * r - l.re) / (4 / 5 * r) := by unfold mu; rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]

theorem mu_lp {r : ℝ} (hr : 0 < r) : mu r (lp r) = Complex.I := by
  apply Complex.ext
  · rw [mu_re, lp_re]; simp
  · rw [mu_im, lp_im]; field_simp; simp

theorem Mm_mu {r : ℝ} (hr : 0 < r) (l : ℂ) : Mm (mu r l) (lp r) = l := by
  unfold Mm
  apply Complex.ext
  · rw [Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal, mu_re, lp_re, lp_im]; field_simp; ring
  · rw [Complex.add_im, Complex.ofReal_im, Complex.im_mul_ofReal, mu_im, lp_im]; field_simp; ring

theorem pack (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {v₁ : B → ℝ} (hv₁ : v₁ ∈ Po B) {V : Set (B → ℝ)} (hV : IsOpen V) (hvV : v₁ ∈ V) {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) {r : ℝ} (hr : 0 < r) (hrI : r ∈ I)
    {x : (B → ℝ) × ℂ → Reg cs} (hx : LO cs χ (Qb χ) (V ×ˢ An I) x) (hch : ∀ v ∈ V, ∀ σ : ℝ, 0 < σ → σ ∈ I → AtCh cs χ p v σ (x (v, (σ : ℂ) * Complex.I))) :
    ∃ ε > 0, Metric.ball v₁ ε ⊆ V ∧ Metric.ball v₁ ε ⊆ Po B ∧ (∀ v ∈ Metric.ball v₁ ε, ∀ l ∈ AnU I, x (v, l) = Xp cs e₀ ψ Φ (v, l)) ∧
      ∃ F : (B → ℝ) × ℂ → Reg cs, LO cs χ (Qb χ) (Metric.ball v₁ ε ×ˢ LH) F ∧ ∀ v ∈ Metric.ball v₁ ε, ∀ l ∈ AnL I, x (v, l) = F (v, l) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hV.inter Po_open) v₁ ⟨hvV, hv₁⟩
  have hb1 : Metric.ball v₁ ε ⊆ V := fun v hv => (hb hv).1
  have hb2 : Metric.ball v₁ ε ⊆ Po B := fun v hv => (hb hv).2
  have ho : IsOpen (Metric.ball v₁ ε) := Metric.isOpen_ball
  have hc : IsPreconnected (Metric.ball v₁ ε) := (convex_ball v₁ ε).isPreconnected
  have hm : v₁ ∈ Metric.ball v₁ ε := Metric.mem_ball_self hε
  have hev : ∀ᶠ v in 𝓝 v₁, v ∈ Metric.ball v₁ ε := ho.eventually_mem hm
  have hU0 : ∀ l ∈ AnU I, l ≠ 0 := fun l hl => UH_ne hl.1
  have hU := uniq_v C.hM ho hc (AnU_open hI) (AnU_conn hIc) hU0 (hx.mono (prod_mono hb1 AnU_sub)) ((Xp_lo C e₀).mono (prod_mono hb2 fun l hl => hl.1)) hm (ip_mem hr hrI)
    (hev.mono fun v hv => atch_uniq C (hch v (hb1 hv) r hr hrI) (Xp_ch C e₀ (hb2 hv) hr))
  have hSo : IsOpen (Metric.ball v₁ ε ×ˢ An I) := ho.prod (An_open hI)
  have hx' : LO cs χ (Qb χ) (Metric.ball v₁ ε ×ˢ An I) x := hx.mono (prod_mono hb1 subset_rfl)
  have hreal := real_prop C.hM C.hR hSo (hc.prod (An_conn hIc)) (fun a ha => sp_Qb (TQ_ne ha.2.1)) hx' (p := (v₁, (r : ℂ) * Complex.I)) ⟨hm, AnU_sub (ip_mem hr hrI)⟩ (by
    refine RFr.of_eq (Xp_rfr C e₀ (a := (v₁, (r : ℂ) * Complex.I)) ⟨hv₁, (ip_mem hr hrI).1⟩).2 ?_
    have h1 : ∀ᶠ a in 𝓝 (v₁, (r : ℂ) * Complex.I), a ∈ Metric.ball v₁ ε ×ˢ AnU I := (ho.prod (AnU_open hI)).eventually_mem ⟨hm, ip_mem hr hrI⟩
    exact h1.mono fun a ha => (hU a ha).symm)
  have hl0 : lp r ∈ AnL I := lp_mem hr hrI
  let F : (B → ℝ) × ℂ → Reg cs := fun a => fl Φ (mu r a.2) (x (a.1, lp r))
  have hF : LO cs χ (Qb χ) (Metric.ball v₁ ε ×ˢ LH) F := by
    refine lo_of_rfr (R := R) fun a ha => ?_
    have hf : Continuous fun a : (B → ℝ) × ℂ => ((a.1, lp r) : (B → ℝ) × ℂ) := by fun_prop
    have ha' : (a.1, lp r) ∈ Metric.ball v₁ ε ×ˢ An I := ⟨ha.1, AnL_sub hl0⟩
    have c1 : ContinuousAt (fun a : (B → ℝ) × ℂ => x (a.1, lp r)) a := ContinuousAt.comp (g := x) (f := fun a : (B → ℝ) × ℂ => ((a.1, lp r) : (B → ℝ) × ℂ)) (hx'.at hSo ha') hf.continuousAt
    have c2 : RFr (χ := χ) R (fun a : (B → ℝ) × ℂ => Qb χ (a.1, lp r)) (fun a : (B → ℝ) × ℂ => x (a.1, lp r)) a := RFr.comp (f := fun a : (B → ℝ) × ℂ => ((a.1, lp r) : (B → ℝ) × ℂ)) (z := a) (hreal _ ha') hf.continuousAt
    have hmc : Continuous fun a : (B → ℝ) × ℂ => mu r a.2 := by unfold mu; fun_prop
    obtain ⟨h1, h2⟩ := flow2 C.hM C.hR C.hΦ C.hm c1 c2 hmc.continuousAt (by
      rw [mu_im]; exact div_pos (neg_pos.2 ha.2) (by positivity))
    exact ⟨h1, h2.congr (Eventually.of_forall fun a' => funext fun i => Mm_Qb (Mm_mu hr _) _ _)⟩
  refine ⟨ε, hε, hb1, hb2, fun v hv l hl => hU (v, l) ⟨hv, hl⟩, F, hF, fun v hv l hl => ?_⟩
  refine uniq_v C.hM ho hc (AnL_open hI) (AnL_conn hIc) (fun l hl => LH_ne hl.1.2) (hx.mono (prod_mono hb1 AnL_sub)) (hF.mono (prod_mono subset_rfl fun l hl => hl.1.2)) hm hl0
    (Eventually.of_forall fun v => ?_) (v, l) ⟨hv, hl⟩
  show x (v, lp r) = fl Φ (mu r (lp r)) (x (v, lp r))
  rw [mu_lp hr, fl_I C.h0]

/-- two data of one end agree over the common part -/
theorem agree (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {V V' : Set (B → ℝ)} (hV : IsOpen V) (hV' : IsOpen V') (hVc : Convex ℝ V) (hVc' : Convex ℝ V') {I I' : Set ℝ} (hI : IsOpen I ∧ I.OrdConnected) (hI' : IsOpen I' ∧ I'.OrdConnected)
    {r : ℝ} (hr : 0 < r) (hr1 : r ∈ I) (hr2 : r ∈ I') {x x' F F' : (B → ℝ) × ℂ → Reg cs} (hx : LO cs χ (Qb χ) (V ×ˢ An I) x) (hx' : LO cs χ (Qb χ) (V' ×ˢ An I') x')
    (hF : LO cs χ (Qb χ) (V ×ˢ LH) F) (hF' : LO cs χ (Qb χ) (V' ×ˢ LH) F') (hU : ∀ v ∈ V, ∀ l ∈ AnU I, x (v, l) = Xp cs e₀ ψ Φ (v, l)) (hU' : ∀ v ∈ V', ∀ l ∈ AnU I', x' (v, l) = Xp cs e₀ ψ Φ (v, l))
    (hL : ∀ v ∈ V, ∀ l ∈ AnL I, x (v, l) = F (v, l)) (hL' : ∀ v ∈ V', ∀ l ∈ AnL I', x' (v, l) = F' (v, l)) {v₀ : B → ℝ} (h₀ : v₀ ∈ V ∩ V') : ∀ a ∈ (V ∩ V') ×ˢ LH, F a = F' a := by
  have ho : IsOpen (V ∩ V') := hV.inter hV'
  have hc : IsPreconnected (V ∩ V') := (hVc.inter hVc').isPreconnected
  have hev : ∀ᶠ v in 𝓝 v₀, v ∈ V ∩ V' := ho.eventually_mem h₀
  have hIo : IsOpen (I ∩ I') := hI.1.inter hI'.1
  have hIc : (I ∩ I').OrdConnected := hI.2.inter hI'.2
  have s1 : (V ∩ V') ×ˢ An (I ∩ I') ⊆ V ×ˢ An I := fun a ha => ⟨ha.1.1, ha.2.1, ha.2.2.1⟩
  have s2 : (V ∩ V') ×ˢ An (I ∩ I') ⊆ V' ×ˢ An I' := fun a ha => ⟨ha.1.2, ha.2.1, ha.2.2.2⟩
  have s3 : (V ∩ V') ×ˢ LH ⊆ V ×ˢ LH := fun a ha => ⟨ha.1.1, ha.2⟩
  have s4 : (V ∩ V') ×ˢ LH ⊆ V' ×ˢ LH := fun a ha => ⟨ha.1.2, ha.2⟩
  have e1 : ∀ a ∈ (V ∩ V') ×ˢ An (I ∩ I'), x a = x' a := uniq_v C.hM ho hc (An_open hIo) (An_conn hIc) (fun l hl => TQ_ne hl.1) (hx.mono s1) (hx'.mono s2) h₀
    (AnU_sub (ip_mem hr ⟨hr1, hr2⟩)) (hev.mono fun v hv => (hU v hv.1 _ (ip_mem hr hr1)).trans (hU' v hv.2 _ (ip_mem hr hr2)).symm)
  refine uniq_v C.hM ho hc LH_open LH_convex.isPreconnected (fun l hl => LH_ne hl) (hF.mono s3) (hF'.mono s4) h₀ (l₀ := lp r) (lp_mem hr hr1).1.2 (hev.mono fun v hv => ?_)
  rw [← hL v hv.1 _ (lp_mem hr hr1), ← hL' v hv.2 _ (lp_mem hr hr2)]
  exact e1 (v, lp r) ⟨hv, AnL_sub (lp_mem hr ⟨hr1, hr2⟩)⟩

/-- the data of one end over the set `V` -/
def Dat (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e₀ : Reg cs) (ψ : (B → ℝ) → B → ℝ) (Φ : ℂ × ℂ → Reg cs → Reg cs) (𝓘 : Set (Set ℝ)) (V : Set (B → ℝ)) (F : (B → ℝ) × ℂ → Reg cs) : Prop :=
  ∃ I ∈ 𝓘, ∃ x, LO cs χ (Qb χ) (V ×ˢ An I) x ∧ (∀ v ∈ V, ∀ l ∈ AnU I, x (v, l) = Xp cs e₀ ψ Φ (v, l)) ∧ ∀ v ∈ V, ∀ l ∈ AnL I, x (v, l) = F (v, l)

theorem dat_agree (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) (𝓘 : Set (Set ℝ)) (hI : ∀ I ∈ 𝓘, IsOpen I ∧ I.OrdConnected) (hII : ∀ I ∈ 𝓘, ∀ I' ∈ 𝓘, ∃ r : ℝ, 0 < r ∧ r ∈ I ∧ r ∈ I')
    {V V' : Set (B → ℝ)} (hV : IsOpen V) (hV' : IsOpen V') (hVc : Convex ℝ V) (hVc' : Convex ℝ V') {F F' : (B → ℝ) × ℂ → Reg cs} (hF : LO cs χ (Qb χ) (V ×ˢ LH) F) (hF' : LO cs χ (Qb χ) (V' ×ˢ LH) F')
    (h : Dat cs χ e₀ ψ Φ 𝓘 V F) (h' : Dat cs χ e₀ ψ Φ 𝓘 V' F') : ∀ a, a ∈ V ×ˢ LH → a ∈ V' ×ˢ LH → F a = F' a := by
  intro a ha ha'
  obtain ⟨I, a1, x, a2, a3, a4⟩ := h
  obtain ⟨I', b1, x', b2, b3, b4⟩ := h'
  obtain ⟨r, hr, hr1, hr2⟩ := hII I a1 I' b1
  exact agree C e₀ hV hV' hVc hVc' (hI I a1) (hI I' b1) hr hr1 hr2 a2 b2 hF hF' a3 b3 a4 b4 ⟨ha.1, ha'.1⟩ a ⟨⟨ha.1, ha'.1⟩, ha.2⟩

/-- **one end** gives one lift `F` over the lower half plane -/
theorem low_lift (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) (𝓘 : Set (Set ℝ)) (hI : ∀ I ∈ 𝓘, IsOpen I ∧ I.OrdConnected) (hII : ∀ I ∈ 𝓘, ∀ I' ∈ 𝓘, ∃ r : ℝ, 0 < r ∧ r ∈ I ∧ r ∈ I')
    (hE : ∀ v₁ ∈ Po B, ∃ V : Set (B → ℝ), IsOpen V ∧ v₁ ∈ V ∧ ∃ I ∈ 𝓘, ∃ x, LO cs χ (Qb χ) (V ×ˢ An I) x ∧ ∀ v ∈ V, ∀ σ : ℝ, 0 < σ → σ ∈ I → AtCh cs χ p v σ (x (v, (σ : ℂ) * Complex.I))) :
    ∃ F, LO cs χ (Qb χ) (Po B ×ˢ LH) F ∧ ∀ v₁ ∈ Po B, ∃ ε > 0, Metric.ball v₁ ε ⊆ Po B ∧ Dat cs χ e₀ ψ Φ 𝓘 (Metric.ball v₁ ε) F := by
  have h1 : ∀ v₁ : Po B, ∃ (ε : ℝ) (F : (B → ℝ) × ℂ → Reg cs), 0 < ε ∧ Metric.ball v₁.1 ε ⊆ Po B ∧ LO cs χ (Qb χ) (Metric.ball v₁.1 ε ×ˢ LH) F ∧ Dat cs χ e₀ ψ Φ 𝓘 (Metric.ball v₁.1 ε) F := fun v₁ => by
    obtain ⟨V, a1, a2, I, a3, x, a4, a5⟩ := hE v₁.1 v₁.2
    obtain ⟨r, hr, hrI, -⟩ := hII I a3 I a3
    obtain ⟨ε, b1, b2, b3, b4, F, b5, b6⟩ := pack C e₀ v₁.2 a1 a2 (hI I a3).1 (hI I a3).2 hr hrI a4 a5
    have s1 : Metric.ball v₁.1 ε ×ˢ An I ⊆ V ×ˢ An I := fun a ha => ⟨b2 ha.1, ha.2⟩
    exact ⟨ε, F, b1, b3, b5, I, a3, x, a4.mono s1, b4, b6⟩
  choose ε F hε hb hF hD using h1
  obtain ⟨G, hG, hGe⟩ := glue_open (cs := cs) (χ := χ) (q := Qb χ) e₀ (fun v₁ : Po B => Metric.ball v₁.1 (ε v₁) ×ˢ LH) F (fun v₁ => Metric.isOpen_ball.prod LH_open) hF fun i j a hi hj =>
    dat_agree C e₀ 𝓘 hI hII Metric.isOpen_ball Metric.isOpen_ball (convex_ball _ _) (convex_ball _ _) (hF i) (hF j) (hD i) (hD j) a hi hj
  refine ⟨G, hG.mono fun a ha => mem_iUnion.2 ⟨⟨a.1, ha.1⟩, Metric.mem_ball_self (hε _), ha.2⟩, fun v₁ hv₁ => ⟨ε ⟨v₁, hv₁⟩, hε _, hb ⟨v₁, hv₁⟩, ?_⟩⟩
  obtain ⟨I, a1, x, a2, a3, a4⟩ := hD ⟨v₁, hv₁⟩
  exact ⟨I, a1, x, a2, a3, fun v hv l hl => (a4 v hv l hl).trans (hGe ⟨v₁, hv₁⟩ (v, l) ⟨hv, hl.1.2⟩).symm⟩

end E

end CLBASE

end

section

open Topology Filter Set

namespace CLBASE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open CLMAXI (IsFrame IsRealForm rv rv_emb ev_iff frame_inv frame_an frame_ev RF rf_near)

open CLJOIN (Qb IsRLift Qb_cont)

section E

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

theorem rl_mono {P : Type*} [TopologicalSpace P] {q : P → B → ℂ} {S S' : Set P} {x : P → Reg cs} {N : P → (B → ℂ) →L[ℂ] (B → ℂ)} (h : IsRLift cs χ q S x N) (hS : S' ⊆ S) : IsRLift cs χ q S' x N := fun a ha => by
  obtain ⟨h1, g, h2, h3⟩ := h a (hS ha)
  exact ⟨h1.mono hS, g, h2, h3.filter_mono (nhdsWithin_mono _ hS)⟩

/-- the frame of `X₊` at `λ = i` is `Q` -/
theorem Xp_Q (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {v : B → ℝ} (hv : v ∈ Po B) : Fr1 cs χ (Qb χ) (Xp cs e₀ ψ Φ) (QQ χ (one B) p) (v, Complex.I) := by
  have ha : (v, Complex.I) ∈ Po B ×ˢ UH := ⟨hv, show 0 < Complex.I.im by simp⟩
  obtain ⟨c, g, hg, -⟩ := Xp_rfr C e₀ ha
  have hf : ContinuousAt (fun v : B → ℝ => (v, Complex.I)) v := by fun_prop
  have e : (Xp cs e₀ ψ Φ ∘ fun v : B → ℝ => (v, Complex.I)) = ch cs e₀ ψ := funext fun v' => fl_I C.h0 _
  have h1 : Fr1 cs χ (fun v => Qb χ (v, Complex.I)) (ch cs e₀ ψ) g v := by
    rw [← e]; exact ⟨hg.1, hf.eventually hg.2⟩
  have e1 : Xp cs e₀ ψ Φ (v, Complex.I) = ch cs e₀ ψ v := fl_I C.h0 _
  have h2 := fr_uniq C.hM (ch_cont C e₀ hv) (sp_v Complex.I_ne_zero v) h1 (ch_rfr C e₀ hv).1
  rw [← e1] at h2
  refine ⟨by rw [e1]; exact (ch_rfr C e₀ hv).1.1, ?_⟩
  filter_upwards [hg.2, (rv_cont c).eventually h2] with a a1 a2
  rw [← a2]; exact a1

theorem nf_ev {P : Type*} [TopologicalSpace P] {q : P → B → ℂ} {S : Set P} {x x' : P → Reg cs} {a : P} (hM : IsIrreducible M) (hS : IsOpen S) (h : LO cs χ q S x) (ha : a ∈ S) (hs : Sp q a) (he : ∀ᶠ a' in 𝓝 a, x a' = x' a') :
    nf cs χ q x a = nf cs χ q x' a := by
  obtain ⟨g, hg⟩ := h.2 a ha
  exact nf_congr hM (h.at hS ha) ((h.at hS ha).congr he) hs (eq_sh hg he)

/-- the quarter plane `Re λ > 0`, `Im λ < 0` -/
def LQ : Set ℂ := {l | 0 < l.re ∧ l.im < 0}

theorem LQ_conn : IsPreconnected LQ := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected

/-- the slice is `X₊` on the fibre over the upper half plane, with its frames -/
theorem fib_up (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {v : B → ℝ} (hv : v ∈ Po B) {X : ℂ → Reg cs} {N : ℂ → (B → ℂ) →L[ℂ] (B → ℂ)} (h : IsRLift cs χ (fun l => Qb χ (v, l)) TQ X N)
    (h1 : AtCh cs χ p v 1 (X Complex.I)) (h2 : N Complex.I = fderiv ℂ (QQ χ (one B) p) (vc cs (X Complex.I).1)) : ∀ l ∈ UH, Xp cs e₀ ψ Φ (v, l) = X l ∧ nf cs χ (Qb χ) (Xp cs e₀ ψ Φ) (v, l) = N l := by
  have hI : Complex.I ∈ UH := show 0 < Complex.I.im by simp
  have hf : Continuous fun l : ℂ => (v, l) := by fun_prop
  have r1 := LO.rl C.hM (Po_open.prod UH_open) (fun a ha => sp_Qb (UH_ne ha.2)) (Xp_lo C e₀) (T := UH) (f := fun l : ℂ => (v, l)) hf.continuousOn fun l hl => ⟨hv, hl⟩
  have e1 : Xp cs e₀ ψ Φ (v, Complex.I) = X Complex.I := by
    have := Xp_ch C e₀ hv one_pos
    rw [Complex.ofReal_one, one_mul] at this
    exact atch_uniq C this h1
  refine CLJOIN.rlift_eq cs χ C.hM UH_convex.isPreconnected r1 (rl_mono h fun l hl => Or.inr hl) hI e1 ?_
  show nf cs χ (Qb χ) (Xp cs e₀ ψ Φ) (v, Complex.I) = _
  rw [nf_eq C.hM ((Xp_lo C e₀).at (Po_open.prod UH_open) ⟨hv, hI⟩) (sp_Qb Complex.I_ne_zero) (Xp_Q C e₀ hv), h2, e1]

/-- the slice is the lift `F` of each end on the fibre over the lower quarter plane, with its frames -/
theorem fib_low (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {v : B → ℝ} (hv : v ∈ Po B) {X : ℂ → Reg cs} {N : ℂ → (B → ℂ) →L[ℂ] (B → ℂ)} (h : IsRLift cs χ (fun l => Qb χ (v, l)) TQ X N)
    (h1 : ∀ l ∈ UH, Xp cs e₀ ψ Φ (v, l) = X l ∧ nf cs χ (Qb χ) (Xp cs e₀ ψ Φ) (v, l) = N l) {𝓘 : Set (Set ℝ)} (hI : ∀ I ∈ 𝓘, IsOpen I ∧ I.OrdConnected) (hII : ∀ I ∈ 𝓘, ∀ I' ∈ 𝓘, ∃ r : ℝ, 0 < r ∧ r ∈ I ∧ r ∈ I')
    {F : (B → ℝ) × ℂ → Reg cs} (hF : LO cs χ (Qb χ) (Po B ×ˢ LH) F) {V : Set (B → ℝ)} (hV : IsOpen V) (hvV : v ∈ V) (hVP : V ⊆ Po B) (hD : Dat cs χ e₀ ψ Φ 𝓘 V F) :
    ∀ l ∈ LQ, F (v, l) = X l ∧ nf cs χ (Qb χ) F (v, l) = N l := by
  obtain ⟨I, a1, x, a2, a3, a4⟩ := hD
  obtain ⟨r, hr, hrI, -⟩ := hII I a1 I a1
  have hIo := (hI I a1).1
  have hf : Continuous fun l : ℂ => (v, l) := by fun_prop
  have hSo : IsOpen (V ×ˢ An I) := hV.prod (An_open hIo)
  have r1 := LO.rl C.hM hSo (fun a ha => sp_Qb (TQ_ne ha.2.1)) a2 (T := An I) (f := fun l : ℂ => (v, l)) hf.continuousOn fun l hl => ⟨hvV, hl⟩
  have m1 := ip_mem hr hrI
  have m2 := lp_mem hr hrI
  have k1 : ∀ᶠ a in 𝓝 (v, (r : ℂ) * Complex.I), a ∈ V ×ˢ AnU I := (hV.prod (AnU_open hIo)).eventually_mem ⟨hvV, m1⟩
  have k2 : ∀ᶠ a in 𝓝 (v, lp r), a ∈ V ×ˢ AnL I := (hV.prod (AnL_open hIo)).eventually_mem ⟨hvV, m2⟩
  have n1 : nf cs χ (Qb χ) x (v, (r : ℂ) * Complex.I) = nf cs χ (Qb χ) (Xp cs e₀ ψ Φ) (v, (r : ℂ) * Complex.I) :=
    nf_ev C.hM hSo a2 ⟨hvV, AnU_sub m1⟩ (sp_Qb (UH_ne m1.1)) (k1.mono fun a ha => a3 a.1 ha.1 a.2 ha.2)
  have n2 : nf cs χ (Qb χ) x (v, lp r) = nf cs χ (Qb χ) F (v, lp r) :=
    nf_ev C.hM hSo a2 ⟨hvV, AnL_sub m2⟩ (sp_Qb (LH_ne m2.1.2)) (k2.mono fun a ha => a4 a.1 ha.1 a.2 ha.2)
  have r2 := CLJOIN.rlift_eq cs χ C.hM (An_conn (hI I a1).2) r1 (rl_mono h fun l hl => hl.1) (AnU_sub m1) ((a3 v hvV _ m1).trans (h1 _ m1.1).1) (n1.trans (h1 _ m1.1).2) (lp r) (AnL_sub m2)
  have r3 := LO.rl C.hM (Po_open.prod LH_open) (fun a ha => sp_Qb (LH_ne ha.2)) hF (T := LQ) (f := fun l : ℂ => (v, l)) hf.continuousOn fun l hl => ⟨hVP hvV, hl.2⟩
  exact CLJOIN.rlift_eq cs χ C.hM LQ_conn r3 (rl_mono h fun l hl => Or.inl hl.1) (p := lp r) m2.1 ((a4 v hvV _ m2).symm.trans r2.1) (n2.symm.trans r2.2)

/-- a piece: a lift over an open set that is `X₊` above and `F` below the real axis -/
def Pc (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Y F : (B → ℝ) × ℂ → Reg cs) (O : Set ((B → ℝ) × ℂ)) (x : (B → ℝ) × ℂ → Reg cs) : Prop :=
  IsOpen O ∧ LO cs χ (Qb χ) O x ∧ (∀ a ∈ O, 0 < a.2.im → x a = Y a) ∧ ∀ a ∈ O, a.2.im < 0 → x a = F a

theorem pc_agree {Y F : (B → ℝ) × ℂ → Reg cs} {O O' : Set ((B → ℝ) × ℂ)} {x x' : (B → ℝ) × ℂ → Reg cs} (h : Pc cs χ Y F O x) (h' : Pc cs χ Y F O' x') {a : (B → ℝ) × ℂ} (ha : a ∈ O) (ha' : a ∈ O') : x a = x' a := by
  rcases lt_trichotomy a.2.im 0 with h0 | h0 | h0
  · rw [h.2.2.2 a ha h0, h'.2.2.2 a ha' h0]
  · have hc : Tendsto (fun t : ℝ => ((a.1, a.2 + (t : ℂ) * Complex.I) : (B → ℝ) × ℂ)) (𝓝[>] 0) (𝓝 a) := by
      have h1 : Continuous fun t : ℝ => ((a.1, a.2 + (t : ℂ) * Complex.I) : (B → ℝ) × ℂ) := by fun_prop
      have h2 := h1.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have c := (h.2.1.at h.1 ha).tendsto.comp hc
    have c' := (h'.2.1.at h'.1 ha').tendsto.comp hc
    refine tendsto_nhds_unique_of_eventuallyEq c c' ?_
    filter_upwards [hc.eventually (h.1.eventually_mem ha), hc.eventually (h'.1.eventually_mem ha'), self_mem_nhdsWithin] with t t1 t2 t3
    have t4 : 0 < (a.2 + (t : ℂ) * Complex.I).im := by
      rw [Complex.add_im, h0, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact t3
    exact (h.2.2.1 _ t1 t4).trans (h'.2.2.1 _ t2 t4).symm
  · rw [h.2.2.1 a ha h0, h'.2.2.1 a ha' h0]

theorem dat_pc {e₀ : Reg cs} {𝓘 : Set (Set ℝ)} (hI : ∀ I ∈ 𝓘, IsOpen I) {F : (B → ℝ) × ℂ → Reg cs} {V : Set (B → ℝ)} (hV : IsOpen V) (hD : Dat cs χ e₀ ψ Φ 𝓘 V F) : ∃ I ∈ 𝓘, ∃ x, Pc cs χ (Xp cs e₀ ψ Φ) F (V ×ˢ An I) x := by
  obtain ⟨I, a1, x, a2, a3, a4⟩ := hD
  refine ⟨I, a1, x, hV.prod (An_open (hI I a1)), a2, fun a ha h => a3 a.1 ha.1 a.2 ⟨h, ha.2.2⟩, fun a ha h => a4 a.1 ha.1 a.2 ⟨⟨?_, h⟩, ha.2.2⟩⟩
  rcases ha.2.1 with h1 | h1
  · exact h1
  · exact absurd h1 (not_lt.2 h.le)

/-- the two kinds of ends -/
def E0 : Set (Set ℝ) := {I | ∃ a : ℝ, 0 < a ∧ I = Iio a}

def E1 : Set (Set ℝ) := {I | ∃ b : ℝ, 0 < b ∧ I = Ioi b}

theorem E0_ok : (∀ I ∈ E0, IsOpen I ∧ I.OrdConnected) ∧ ∀ I ∈ E0, ∀ I' ∈ E0, ∃ r : ℝ, 0 < r ∧ r ∈ I ∧ r ∈ I' := by
  refine ⟨?_, ?_⟩
  · rintro I ⟨a, ha, rfl⟩; exact ⟨isOpen_Iio, ordConnected_Iio⟩
  · rintro I ⟨a, ha, rfl⟩ I' ⟨a', ha', rfl⟩
    obtain ⟨r, h1, h2⟩ := exists_between (lt_min ha ha')
    exact ⟨r, h1, (lt_min_iff.1 h2).1, (lt_min_iff.1 h2).2⟩

theorem E1_ok : (∀ I ∈ E1, IsOpen I ∧ I.OrdConnected) ∧ ∀ I ∈ E1, ∀ I' ∈ E1, ∃ r : ℝ, 0 < r ∧ r ∈ I ∧ r ∈ I' := by
  refine ⟨?_, ?_⟩
  · rintro I ⟨a, ha, rfl⟩; exact ⟨isOpen_Ioi, ordConnected_Ioi⟩
  · rintro I ⟨a, ha, rfl⟩ I' ⟨a', ha', rfl⟩
    obtain ⟨r, h1⟩ := exists_gt (max a a')
    exact ⟨r, ha.trans ((le_max_left _ _).trans_lt h1), (le_max_left _ _).trans_lt h1, (le_max_right _ _).trans_lt h1⟩

/-- **the joined lift**: one lift over `{v > 0} × {Re λ > 0}` that is `X₊` for `Im λ > 0` -/
theorem joined (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) (h0 : End0 cs χ p) (h1 : EndInf cs χ p) (hs : Slice cs χ p) :
    ∃ X, LO cs χ (Qb χ) (Po B ×ˢ {l : ℂ | 0 < l.re}) X ∧ ∀ v ∈ Po B, ∀ l : ℂ, 0 < l.re → 0 < l.im → X (v, l) = Xp cs e₀ ψ Φ (v, l) := by
  obtain ⟨F, hF, hFd⟩ := low_lift C e₀ E0 E0_ok.1 E0_ok.2 fun v₁ hv₁ => by
    obtain ⟨V, a1, a2, a, a3, x, a4, a5⟩ := h0 v₁ hv₁
    exact ⟨V, a1, a2, Iio a, ⟨a, a3, rfl⟩, x, a4, fun v hv σ h1 h2 => a5 v hv σ h1 h2⟩
  obtain ⟨G, hG, hGd⟩ := low_lift C e₀ E1 E1_ok.1 E1_ok.2 fun v₁ hv₁ => by
    obtain ⟨V, a1, a2, b, a3, x, a4, a5⟩ := h1 v₁ hv₁
    exact ⟨V, a1, a2, Ioi b, ⟨b, a3, rfl⟩, x, a4, fun v hv σ h1 h2 => a5 v hv σ h2⟩
  obtain ⟨vs, X, N, hvs, hX, hXi, hNi⟩ := hs
  have hu := fib_up C e₀ hvs hX hXi hNi
  have hLo : IsOpen (Po B ×ˢ LH) := Po_open.prod LH_open
  have hFG : ∀ a ∈ Po B ×ˢ LH, F a = G a := by
    obtain ⟨ε, a1, a2, a3⟩ := hFd vs hvs
    obtain ⟨ε', b1, b2, b3⟩ := hGd vs hvs
    have hl : lp 1 ∈ LQ := (lp_mem (I := univ) one_pos (mem_univ _)).1
    have c1 := fib_low C e₀ hvs hX hu E0_ok.1 E0_ok.2 hF Metric.isOpen_ball (Metric.mem_ball_self a1) a2 a3 _ hl
    have c2 := fib_low C e₀ hvs hX hu E1_ok.1 E1_ok.2 hG Metric.isOpen_ball (Metric.mem_ball_self b1) b2 b3 _ hl
    have m : (vs, lp 1) ∈ Po B ×ˢ LH := ⟨hvs, hl.2⟩
    obtain ⟨g, hg⟩ := hF.2 _ m
    obtain ⟨g', hg'⟩ := hG.2 _ m
    exact hF.uniq C.hM hLo (Po_convex.prod LH_convex).isPreconnected (fun a ha => sp_Qb (LH_ne ha.2)) hG m
      (sh_of_nf C.hM (hF.at hLo m) (hG.at hLo m) (sp_Qb (LH_ne hl.2)) hg hg' (c1.1.trans c2.1.symm) (c1.2.trans c2.2.symm))
  let ι : Type := {Ox : Set ((B → ℝ) × ℂ) × ((B → ℝ) × ℂ → Reg cs) // Pc cs χ (Xp cs e₀ ψ Φ) F Ox.1 Ox.2}
  obtain ⟨x, hx, hxe⟩ := glue_open (cs := cs) (χ := χ) (q := Qb χ) e₀ (fun i : ι => i.1.1) (fun i => i.1.2) (fun i => i.2.1) (fun i => i.2.2.1) fun i j a hi hj => pc_agree i.2 j.2 hi hj
  have pU : Pc cs χ (Xp cs e₀ ψ Φ) F (Po B ×ˢ UH) (Xp cs e₀ ψ Φ) := ⟨Po_open.prod UH_open, Xp_lo C e₀, fun a ha h => rfl, fun a ha h => absurd ha.2 (not_lt.2 h.le)⟩
  have pL : Pc cs χ (Xp cs e₀ ψ Φ) F (Po B ×ˢ LH) F := ⟨hLo, hF, fun a ha h => absurd ha.2 (not_lt.2 h.le), fun a ha h => rfl⟩
  have pS : ∀ {O x'}, Pc cs χ (Xp cs e₀ ψ Φ) F O x' → O ⊆ ⋃ i : ι, i.1.1 := fun {O x'} h a ha => mem_iUnion.2 ⟨⟨(O, x'), h⟩, ha⟩
  have hSo : IsOpen (⋃ i : ι, i.1.1) := isOpen_iUnion fun i => i.2.1
  have hro : IsOpen (Po B ×ˢ {l : ℂ | 0 < l.re}) := Po_open.prod (isOpen_lt continuous_const Complex.continuous_re)
  have hx' : LO cs χ (Qb χ) ((⋃ i : ι, i.1.1) ∩ Po B ×ˢ {l : ℂ | 0 < l.re}) x := hx.mono inter_subset_left
  have hxU : ∀ a ∈ Po B ×ˢ UH, x a = Xp cs e₀ ψ Φ a := fun a ha => hxe ⟨(_, _), pU⟩ a ha
  have hl1 : (0 : ℝ) < (1 + Complex.I).re ∧ (0 : ℝ) < (1 + Complex.I).im := by simp
  have m1 : (vs, 1 + Complex.I) ∈ Po B ×ˢ UH := ⟨hvs, hl1.2⟩
  have m2 : (vs, 1 + Complex.I) ∈ (⋃ i : ι, i.1.1) ∩ Po B ×ˢ {l : ℂ | 0 < l.re} := ⟨pS pU m1, hvs, hl1.1⟩
  have e1 : x (vs, 1 + Complex.I) = X (1 + Complex.I) := (hxU _ m1).trans (hu _ m1.2).1
  obtain ⟨X₁, N₁, hX₁, hXx⟩ := CLJOIN.join4 cs χ C.hM (S := (⋃ i : ι, i.1.1) ∩ Po B ×ˢ {l : ℂ | 0 < l.re}) (x := x) (hSo.inter hro) inter_subset_right
    (fun v l hv hl h => ⟨by
      rcases lt_or_gt_of_ne h with h | h
      · exact pS pL ⟨hv, h⟩
      · exact pS pU ⟨hv, h⟩, hv, hl⟩)
    (fun v₁ hv₁ => by
      obtain ⟨ε, a1, a2, a3⟩ := hFd v₁ hv₁
      obtain ⟨ε', b1, b2, b3⟩ := hGd v₁ hv₁
      obtain ⟨-, ⟨a, ha, rfl⟩, y, hy⟩ := dat_pc (fun I hI => (E0_ok.1 I hI).1) Metric.isOpen_ball a3
      obtain ⟨-, ⟨b, hb, rfl⟩, z, hz⟩ := dat_pc (fun I hI => (E1_ok.1 I hI).1) Metric.isOpen_ball b3
      have hz' : Pc cs χ (Xp cs e₀ ψ Φ) F (Metric.ball v₁ ε' ×ˢ An (Ioi b)) z := ⟨hz.1, hz.2.1, hz.2.2.1, fun a ha h => (hz.2.2.2 a ha h).trans (hFG a ⟨b2 ha.1, h⟩).symm⟩
      refine ⟨a, b, ha, ?_⟩
      filter_upwards [Metric.ball_mem_nhds v₁ a1, Metric.ball_mem_nhds v₁ b1] with v hv hv' l hl h
      refine ⟨?_, a2 hv, hl⟩
      rcases h with h | h
      · exact pS hy ⟨hv, Or.inl hl, h⟩
      · exact pS hz' ⟨hv', Or.inl hl, h⟩)
    hx'.1 (fun a ha => hx'.2 a ha) (v₀ := vs) (l₀ := 1 + Complex.I) (x₀ := X) (N₀ := N) (rl_mono hX fun l hl => Or.inl hl) m2 e1.symm (by
      obtain ⟨g, hg⟩ := hx'.2 _ m2
      refine ⟨g, hg.1, hg.2, ?_⟩
      have c := hx'.at (hSo.inter hro) m2
      rw [← nf_eq C.hM c (sp_Qb (UH_ne m1.2)) hg, ← (hu _ m1.2).2]
      refine (nf_ev C.hM (Po_open.prod UH_open) (Xp_lo C e₀) m1 (sp_Qb (UH_ne m1.2)) ?_)
      have k1 : ∀ᶠ a in 𝓝 (vs, 1 + Complex.I), a ∈ Po B ×ˢ UH := (Po_open.prod UH_open).eventually_mem m1
      exact k1.mono fun a ha => (hxU a ha).symm)
  refine ⟨X₁, ⟨fun a ha => (hX₁ a ha).1, fun a ha => ?_⟩, fun v hv l hl hl' => (hXx (v, l) ⟨pS pU ⟨hv, hl'⟩, hv, hl⟩).trans (hxU _ ⟨hv, hl'⟩)⟩
  obtain ⟨-, g, hg, h⟩ := hX₁ a ha
  have h2 : ∀ᶠ a' in 𝓝[Po B ×ˢ {l : ℂ | 0 < l.re}] a, g (vc cs (X₁ a').1) = Qb χ a' := h.mono fun a' h => h.1
  rw [hro.nhdsWithin_eq ha] at h2
  exact ⟨g, hg, h2⟩

end E

end CLBASE

end

section

open Topology Filter Set

namespace CLBASE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open CLMAXI (IsFrame IsRealForm rv rv_emb ev_iff frame_inv frame_an frame_ev RF rf_near)

open CLJOIN (Qb IsRLift Qb_cont)

section E

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

/-- the half plane `Re λ > 0` and the tube `Re w_j > 0` -/
def RH : Set ℂ := {l : ℂ | 0 < l.re}

def TO (B : Type) : Set (B → ℂ) := {w | ∀ j, 0 < (w j).re}

theorem RH_open : IsOpen RH := isOpen_lt continuous_const Complex.continuous_re

theorem RH_convex : Convex ℝ RH := convex_halfSpace_re_gt 0

theorem RH_ne {l : ℂ} (h : l ∈ RH) : l ≠ 0 := by rintro rfl; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).re from h)

theorem TO_open : IsOpen (TO B) := by
  have : TO B = ⋂ j, {w | 0 < (w j).re} := by ext v; simp [TO]
  rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))

theorem TO_convex : Convex ℝ (TO B) := fun x hx y hy a b ha hb hab j => by
  have h1 := convex_halfSpace_re_gt (0 : ℝ) (show (x j) ∈ {z : ℂ | (0 : ℝ) < z.re} from hx j) (show (y j) ∈ {z : ℂ | (0 : ℝ) < z.re} from hy j) ha hb hab
  exact h1

theorem Qb_one (v : B → ℝ) : Qb χ (v, 1) = re2c v := by
  funext j; unfold Qb re2c; split_ifs <;> simp

theorem re2c_dist (v u : B → ℝ) : dist (re2c v) (re2c u) = dist v u := by
  rw [dist_pi_def, dist_pi_def]
  congr 2
  funext j
  apply NNReal.eq
  show dist ((v j : ℝ) : ℂ) ((u j : ℝ) : ℂ) = dist (v j) (u j)
  exact Complex.isometry_ofReal.dist_eq _ _

/-- real parts -/
def rp (w : B → ℂ) : B → ℝ := fun j => (w j).re

/-- the joined lift has real frames -/
theorem joined_real (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {X : (B → ℝ) × ℂ → Reg cs} (hX : LO cs χ (Qb χ) (Po B ×ˢ RH) X) (hXp : ∀ v ∈ Po B, ∀ l : ℂ, 0 < l.re → 0 < l.im → X (v, l) = Xp cs e₀ ψ Φ (v, l)) :
    ∀ a ∈ Po B ×ˢ RH, RFr (χ := χ) R (Qb χ) X a := by
  have hl1 : (0 : ℝ) < (1 + Complex.I).re ∧ (0 : ℝ) < (1 + Complex.I).im := by simp
  have h1 : one B ∈ Po B := fun j => one_pos
  have m1 : (one B, 1 + Complex.I) ∈ Po B ×ˢ (UH ∩ RH) := ⟨h1, hl1.2, hl1.1⟩
  have k1 : ∀ᶠ a in 𝓝 (one B, 1 + Complex.I), a ∈ Po B ×ˢ (UH ∩ RH) := (Po_open.prod (UH_open.inter RH_open)).eventually_mem m1
  exact real_prop C.hM C.hR (Po_open.prod RH_open) (Po_convex.prod RH_convex).isPreconnected (fun a ha => sp_Qb (RH_ne ha.2)) hX (p := (one B, 1 + Complex.I)) ⟨h1, hl1.1⟩
    (RFr.of_eq (Xp_rfr C e₀ (a := (one B, 1 + Complex.I)) ⟨h1, hl1.2⟩).2 (k1.mono fun a ha => (hXp a.1 ha.1 a.2 ha.2.2 ha.2.1).symm))

/-- a local lift over a ball about a real point -/
theorem loc (C : Ctx cs χ ω p R ψ Φ) {X : (B → ℝ) × ℂ → Reg cs} (hX : LO cs χ (Qb χ) (Po B ×ˢ RH) X) (hr : ∀ a ∈ Po B ×ˢ RH, RFr (χ := χ) R (Qb χ) X a) {u₀ : B → ℝ} (hu : u₀ ∈ Po B) :
    ∃ r > 0, ∃ L : (B → ℂ) → Reg cs, (∀ w ∈ Metric.ball (re2c u₀) r, ContinuousAt L w ∧ RFr (χ := χ) R (fun w => w) L w) ∧ ∀ v : B → ℝ, re2c v ∈ Metric.ball (re2c u₀) r → v ∈ Po B ∧ L (re2c v) = X (v, 1) := by
  have hm : (u₀, (1 : ℂ)) ∈ Po B ×ˢ RH := ⟨hu, show (0 : ℝ) < (1 : ℂ).re by simp⟩
  obtain ⟨g, ⟨hg1, hg2⟩, hg3⟩ := hr _ hm
  have hc := hX.at (Po_open.prod RH_open) hm
  obtain ⟨H, hH1, hH2⟩ := frame_inv hg1
  have hw0 : H (vc cs (X (u₀, 1)).1) = re2c u₀ := by rw [hH2, hg2.self_of_nhds, Qb_one]
  have ht : re2c u₀ ∈ H.target := by rw [← hw0]; exact H.map_source hH1
  have hs0 : H.symm (re2c u₀) = vc cs (X (u₀, 1)).1 := by rw [← hw0]; exact H.left_inv hH1
  have hsc : ∀ w ∈ H.target, ContinuousAt H.symm w := fun w hw => H.symm.continuousAt hw
  have h1 : ∀ᶠ e' in 𝓝 (X (u₀, 1)), ∃ e'' : Reg cs, rv cs e'' = rv cs e' ∧ IsFrame cs χ g e'' ∧ ∀ i, (fun z => g z i) ∈ R e'' := by
    filter_upwards [frame_ev hg1, eventually_all.2 fun i => r_near C.hR (hg3 i)] with e' a b
    exact ⟨e', rfl, a, b⟩
  have h2 : ∀ᶠ w in 𝓝 (re2c u₀), ∃ e'' : Reg cs, rv cs e'' = H.symm w ∧ IsFrame cs χ g e'' ∧ ∀ i, (fun z => g z i) ∈ R e'' := by
    have h3 := (hsc _ ht).tendsto
    rw [hs0] at h3
    exact h3.eventually ((ev_iff (e := X (u₀, 1)) (p := fun z => ∃ e'' : Reg cs, rv cs e'' = z ∧ IsFrame cs χ g e'' ∧ ∀ i, (fun z => g z i) ∈ R e'')).1 h1)
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (H.open_target.eventually_mem ht))
  have hf : Continuous fun v : B → ℝ => (v, (1 : ℂ)) := by fun_prop
  have h4 : ∀ᶠ v in 𝓝 u₀, v ∈ Po B ∧ g (vc cs (X (v, 1)).1) = re2c v ∧ rv cs (X (v, 1)) ∈ H.source := by
    have a1 : ∀ᶠ v in 𝓝 u₀, v ∈ Po B := Po_open.eventually_mem hu
    have a2 : ∀ᶠ v in 𝓝 u₀, g (vc cs (X (v, 1)).1) = Qb χ (v, 1) := (hf.tendsto u₀).eventually hg2
    have a3 : ∀ᶠ e' in 𝓝 (X (u₀, 1)), rv cs e' ∈ H.source := ev_iff.2 (H.open_source.mem_nhds hH1)
    have a4 : ∀ᶠ v in 𝓝 u₀, rv cs (X (v, 1)) ∈ H.source := (hf.tendsto u₀).eventually (hc.eventually a3)
    filter_upwards [a1, a2, a4] with v b1 b2 b3
    exact ⟨b1, by rw [b2, Qb_one], b3⟩
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff_ball.1 h4
  classical
  let L : (B → ℂ) → Reg cs := fun w => if h : ∃ e'' : Reg cs, rv cs e'' = H.symm w then h.choose else X (u₀, 1)
  have hL : ∀ w ∈ Metric.ball (re2c u₀) r₁, rv cs (L w) = H.symm w := fun w hw => by
    obtain ⟨e'', h5, -⟩ := (hb₁ w hw).1
    have h6 : ∃ e'' : Reg cs, rv cs e'' = H.symm w := ⟨e'', h5⟩
    show rv cs (dite _ _ _) = _
    rw [dite_eq_left h6]; exact h6.choose_spec
  have hbo : ∀ w ∈ Metric.ball (re2c u₀) r₁, ∀ᶠ w' in 𝓝 w, w' ∈ Metric.ball (re2c u₀) r₁ := fun w hw => Metric.isOpen_ball.eventually_mem hw
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, L, fun w hw => ?_, fun v hv => ?_⟩
  · have hw : w ∈ Metric.ball (re2c u₀) r₁ := Metric.ball_subset_ball (min_le_left _ _) hw
    refine ⟨?_, g, ⟨?_, ?_⟩, ?_⟩
    · rw [rv_emb.isInducing.continuousAt_iff]
      exact (hsc w (hb₁ w hw).2).congr ((hbo w hw).mono fun w' hw' => (hL w' hw').symm)
    · obtain ⟨e'', h5, h6, -⟩ := (hb₁ w hw).1
      rw [show L w = e'' from rv_emb.injective ((hL w hw).trans h5.symm)]; exact h6
    · exact (hbo w hw).mono fun w' hw' => by
        show g (rv cs (L w')) = w'
        rw [hL w' hw', ← hH2]; exact H.right_inv (hb₁ w' hw').2
    · obtain ⟨e'', h5, -, h6⟩ := (hb₁ w hw).1
      rw [show L w = e'' from rv_emb.injective ((hL w hw).trans h5.symm)]; exact h6
  · have hv1 : re2c v ∈ Metric.ball (re2c u₀) r₁ := Metric.ball_subset_ball (min_le_left _ _) hv
    have hv2 : v ∈ Metric.ball u₀ r₂ := by
      have := Metric.ball_subset_ball (min_le_right r₁ r₂) hv
      rw [Metric.mem_ball, re2c_dist] at this; exact this
    obtain ⟨b1, b2, b3⟩ := hb₂ v hv2
    refine ⟨b1, rv_emb.injective ?_⟩
    rw [hL _ hv1, ← b2]
    show H.symm (g (rv cs (X (v, 1)))) = _
    rw [← hH2]; exact H.left_inv b3

/-- the flow fixes the points over real values -/
theorem fix (C : Ctx cs χ ω p R ψ Φ) {X : (B → ℝ) × ℂ → Reg cs} (hX : LO cs χ (Qb χ) (Po B ×ˢ RH) X) (hr : ∀ a ∈ Po B ×ˢ RH, RFr (χ := χ) R (Qb χ) X a) {v : B → ℝ} (hv : v ∈ Po B) {s : ℝ} (hs : 0 < s) :
    fl Φ ((s : ℂ) * Complex.I) (X (v, 1)) = X (v, 1) := by
  have h1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have hSo : IsOpen (Po B ×ˢ Ioi (0 : ℝ)) := Po_open.prod isOpen_Ioi
  have hf : Continuous fun a : (B → ℝ) × ℝ => (a.1, (1 : ℂ)) := by fun_prop
  have k : ∀ a ∈ Po B ×ˢ Ioi (0 : ℝ), ContinuousAt (fun a : (B → ℝ) × ℝ => X (a.1, 1)) a ∧ RFr (χ := χ) R (fun a : (B → ℝ) × ℝ => Qb χ (a.1, 1)) (fun a : (B → ℝ) × ℝ => X (a.1, 1)) a := fun a ha =>
    ⟨ContinuousAt.comp (g := X) (f := fun a : (B → ℝ) × ℝ => (a.1, (1 : ℂ))) (hX.at (Po_open.prod RH_open) ⟨ha.1, h1⟩) hf.continuousAt, RFr.comp (f := fun a : (B → ℝ) × ℝ => (a.1, (1 : ℂ))) (hr _ ⟨ha.1, h1⟩) hf.continuousAt⟩
  have l1 : LO cs χ (fun a : (B → ℝ) × ℝ => Qb χ (a.1, 1)) (Po B ×ˢ Ioi (0 : ℝ)) (fun a => X (a.1, 1)) := lo_of_rfr k
  have l2 : LO cs χ (fun a : (B → ℝ) × ℝ => Qb χ (a.1, 1)) (Po B ×ˢ Ioi (0 : ℝ)) (fun a => fl Φ ((a.2 : ℂ) * Complex.I) (X (a.1, 1))) := by
    refine lo_of_rfr (R := R) fun a ha => ?_
    have hm : Continuous fun a : (B → ℝ) × ℝ => (a.2 : ℂ) * Complex.I := by fun_prop
    obtain ⟨b1, b2⟩ := flow2 C.hM C.hR C.hΦ C.hm (k a ha).1 (k a ha).2 hm.continuousAt (by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact ha.2)
    refine ⟨b1, b2.congr (Eventually.of_forall fun a' => funext fun i => Mm_Qb ?_ _ _)⟩
    unfold Mm; simp
  have m : (v, (1 : ℝ)) ∈ Po B ×ˢ Ioi (0 : ℝ) := ⟨hv, show (0 : ℝ) < 1 from one_pos⟩
  have hsp : ∀ a : (B → ℝ) × ℝ, Sp (fun a : (B → ℝ) × ℝ => Qb χ (a.1, 1)) a := fun a => Sp.of_comp (f := fun v : B → ℝ => (v, a.2)) (z := a.1) (by fun_prop) (sp_v (χ := χ) one_ne_zero a.1)
  exact l2.uniq C.hM hSo (Po_convex.prod (convex_Ioi 0)).isPreconnected (fun a ha => hsp a) l1 m
    (LO.sub (f := fun v : B → ℝ => (v, (1 : ℝ))) (z := v) C.hM hSo hSo l2 l1 (by fun_prop) m m (sp_v (χ := χ) one_ne_zero v) (Eventually.of_forall fun v' => by
      show fl Φ (((1 : ℝ) : ℂ) * Complex.I) (X (v', 1)) = X (v', 1)
      rw [Complex.ofReal_one, one_mul, fl_I C.h0])) (v, s) ⟨hv, hs⟩

/-- the segment family `Re w + i s Im w` -/
def qs (a : (B → ℂ) × ℝ) : B → ℂ := fun j => ((a.1 j).re : ℂ) + (a.2 : ℂ) * (Complex.I * ((a.1 j).im : ℂ))

theorem qs_cont : Continuous (qs (B := B)) := by
  refine continuous_pi fun j => ?_
  have h1 : Continuous fun a : (B → ℂ) × ℝ => a.1 j := (continuous_apply j).comp continuous_fst
  exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp h1)).add ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp h1))))

theorem qs_one (w : B → ℂ) : qs (w, 1) = w := by
  funext j; unfold qs; apply Complex.ext <;> simp

theorem qs_zero (w : B → ℂ) : qs (w, 0) = re2c (rp w) := by
  funext j; unfold qs re2c rp; simp

theorem qs_real (v : B → ℝ) (s : ℝ) : qs (re2c v, s) = re2c v := by
  funext j; unfold qs re2c; simp

theorem sp_qs' (w : B → ℂ) (s : ℝ) : Sp (fun w : B → ℂ => qs (w, s)) w := sp_of_lines fun j => ⟨1, fun t => w + (t : ℂ) • (Pi.single j 1 : B → ℂ), one_ne_zero, by fun_prop, by simp, fun t => by
  funext i
  rcases eq_or_ne i j with rfl | hi
  · unfold qs; simp; ring
  · unfold qs; simp [Pi.single_eq_of_ne hi]⟩

theorem sp_qs (a : (B → ℂ) × ℝ) : Sp (qs (B := B)) a := Sp.of_comp (f := fun w : B → ℂ => (w, a.2)) (z := a.1) (by fun_prop) (sp_qs' a.1 a.2)

/-- the lift over the segments from the real points to the points near `w₀` -/
theorem segs (C : Ctx cs χ ω p R ψ Φ) {X : (B → ℝ) × ℂ → Reg cs} (hX : LO cs χ (Qb χ) (Po B ×ˢ RH) X) (hr : ∀ a ∈ Po B ×ˢ RH, RFr (χ := χ) R (Qb χ) X a) {w₀ : B → ℂ} (hw : w₀ ∈ TO B) :
    ∃ δ > 0, ∃ K : (B → ℂ) × ℝ → Reg cs, LO cs χ qs (Metric.ball w₀ δ ×ˢ Ioo (-1 : ℝ) 2) K ∧ (∀ w ∈ Metric.ball w₀ δ, K (w, 0) = X (rp w, 1)) ∧ ∀ v : B → ℝ, re2c v ∈ Metric.ball w₀ δ → K (re2c v, 1) = X (v, 1) := by
  obtain ⟨r, hr0, L, hL, hLr⟩ := loc C hX hr (u₀ := rp w₀) hw
  set κ : ℝ := r / (4 * (‖w₀‖ + 1)) with hκ
  have hn : 0 < ‖w₀‖ + 1 := by positivity
  have hκ0 : 0 < κ := by positivity
  have hκ1 : 2 * κ * (‖w₀‖ + 1) = r / 2 := by rw [hκ]; field_simp; ring
  set δ : ℝ := min (r / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  let h : (B → ℂ) × ℝ → B → ℂ := fun a => qs (a.1, κ * a.2)
  have hhc : Continuous h := qs_cont.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  have hhm : ∀ a ∈ Metric.ball w₀ δ ×ˢ Ioo (-1 : ℝ) 2, h a ∈ Metric.ball (re2c (rp w₀)) r := by
    rintro ⟨w, s⟩ ⟨hw1, hs1, hs2⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr0]
    intro j
    have a1 : ‖w - w₀‖ < δ := by rw [← dist_eq_norm]; exact hw1
    have a2 : |(w j).re - (w₀ j).re| < r / 2 := by
      have : |((w - w₀) j).re| ≤ ‖w - w₀‖ := (Complex.abs_re_le_norm _).trans (norm_le_pi_norm (w - w₀) j)
      rw [Pi.sub_apply, Complex.sub_re] at this
      exact this.trans_lt (a1.trans_le (min_le_left _ _))
    have a3 : |(w j).im| ≤ ‖w₀‖ + 1 := by
      have b1 : |(w j).im| ≤ ‖w‖ := (Complex.abs_im_le_norm _).trans (norm_le_pi_norm w j)
      have b2 : ‖w‖ ≤ ‖w₀‖ + ‖w - w₀‖ := by have := norm_add_le w₀ (w - w₀); rwa [add_sub_cancel] at this
      have b3 := a1.trans_le (min_le_right (r / 2) 1)
      linarith
    have a4 : |κ * s| ≤ 2 * κ := by
      rw [abs_mul, abs_of_pos hκ0]
      have : |s| ≤ 2 := abs_le.2 ⟨by linarith, hs2.le⟩
      nlinarith
    have e : h (w, s) j - re2c (rp w₀) j = (((w j).re - (w₀ j).re : ℝ) : ℂ) + ((κ * s * (w j).im : ℝ) : ℂ) * Complex.I := by
      show ((w j).re : ℂ) + ((κ * s : ℝ) : ℂ) * (Complex.I * ((w j).im : ℂ)) - (((w₀ j).re : ℝ) : ℂ) = _
      push_cast; ring
    rw [dist_eq_norm, e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have a5 : |κ * s| * |(w j).im| ≤ 2 * κ * (‖w₀‖ + 1) := mul_le_mul a4 a3 (abs_nonneg _) (by positivity)
    rw [hκ1] at a5
    linarith
  have hμ : (0 : ℝ) < (((κ⁻¹ : ℝ) : ℂ) * Complex.I).im := by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity
  refine ⟨δ, hδ0, fun a => fl Φ (((κ⁻¹ : ℝ) : ℂ) * Complex.I) (L (h a)), lo_of_rfr (R := R) fun a ha => ?_, fun w hw1 => ?_, fun v hv => ?_⟩
  · obtain ⟨b1, b2⟩ := hL _ (hhm a ha)
    obtain ⟨b3, b4⟩ := flow2 C.hM C.hR C.hΦ C.hm (ContinuousAt.comp (g := L) (f := h) b1 hhc.continuousAt) (RFr.comp (f := h) b2 hhc.continuousAt) (μ := fun _ => ((κ⁻¹ : ℝ) : ℂ) * Complex.I) continuousAt_const hμ
    refine ⟨b3, b4.congr (Eventually.of_forall fun a' => funext fun i => ?_)⟩
    show Mm _ (((a'.1 i).re : ℂ) + ((κ * a'.2 : ℝ) : ℂ) * (Complex.I * ((a'.1 i).im : ℂ))) = ((a'.1 i).re : ℂ) + (a'.2 : ℂ) * (Complex.I * ((a'.1 i).im : ℂ))
    have e1 : (((a'.1 i).re : ℂ) + ((κ * a'.2 : ℝ) : ℂ) * (Complex.I * ((a'.1 i).im : ℂ))).re = (a'.1 i).re := by simp
    have e2 : (((a'.1 i).re : ℂ) + ((κ * a'.2 : ℝ) : ℂ) * (Complex.I * ((a'.1 i).im : ℂ))).im = κ * a'.2 * (a'.1 i).im := by simp
    unfold Mm
    rw [e1, e2]
    have e3 : ((κ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ0.ne'
    push_cast
    field_simp
  · have e : h (w, 0) = re2c (rp w) := by show qs (w, κ * 0) = _; rw [mul_zero, qs_zero]
    have h2 := hhm (w, 0) ⟨hw1, by norm_num⟩
    rw [e] at h2
    obtain ⟨b1, b2⟩ := hLr _ h2
    show fl Φ _ (L (h (w, 0))) = _
    rw [e, b2]; exact fix C hX hr b1 (inv_pos.2 hκ0)
  · have e : h (re2c v, 1) = re2c v := qs_real _ _
    have h2 := hhm (re2c v, 1) ⟨hv, by norm_num⟩
    rw [e] at h2
    obtain ⟨b1, b2⟩ := hLr _ h2
    show fl Φ _ (L (h (re2c v, 1))) = _
    rw [e, b2]; exact fix C hX hr b1 (inv_pos.2 hκ0)

/-- **the full tube**: a lift `F` of the identity over `{Re w_j > 0}` that is the joined lift on the family -/
theorem tube_lift (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {X : (B → ℝ) × ℂ → Reg cs} (hX : LO cs χ (Qb χ) (Po B ×ˢ RH) X) (hr : ∀ a ∈ Po B ×ˢ RH, RFr (χ := χ) R (Qb χ) X a) :
    ∃ F : (B → ℂ) → Reg cs, LO cs χ (fun w => w) (TO B) F ∧ ∀ a ∈ Po B ×ˢ RH, F (Qb χ a) = X a := by
  have h1 : ∀ w₀ : TO B, ∃ (δ : ℝ) (K : (B → ℂ) × ℝ → Reg cs), 0 < δ ∧ LO cs χ qs (Metric.ball w₀.1 δ ×ˢ Ioo (-1 : ℝ) 2) K ∧ (∀ w ∈ Metric.ball w₀.1 δ, K (w, 0) = X (rp w, 1)) ∧ ∀ v : B → ℝ, re2c v ∈ Metric.ball w₀.1 δ → K (re2c v, 1) = X (v, 1) := fun w₀ => by
    obtain ⟨δ, a1, K, a2, a3, a4⟩ := segs C hX hr w₀.2
    exact ⟨δ, K, a1, a2, a3, a4⟩
  choose δ K hδ hK hK0 hKr using h1
  have hj : Continuous fun w : B → ℂ => (w, (1 : ℝ)) := by fun_prop
  have hK1 : ∀ i, LO cs χ (fun w => w) (Metric.ball i.1 (δ i)) (fun w => K i (w, 1)) := fun i => by
    have := LO.comp (f := fun w : B → ℂ => (w, (1 : ℝ))) (T := Metric.ball i.1 (δ i)) (hK i) (Metric.isOpen_ball.prod isOpen_Ioo) Metric.isOpen_ball hj.continuousOn fun w hw => ⟨hw, by norm_num⟩
    rw [show (qs (B := B) ∘ fun w : B → ℂ => (w, (1 : ℝ))) = fun w => w from funext qs_one] at this
    exact this
  obtain ⟨F, hF, hFe⟩ := glue_open (cs := cs) (χ := χ) (q := fun w : B → ℂ => w) e₀ (fun i : TO B => Metric.ball i.1 (δ i)) (fun i w => K i (w, 1)) (fun i => Metric.isOpen_ball) hK1 fun i j w hi hj' => by
    have ho : IsOpen (Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j)) := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hSo : IsOpen ((Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j)) ×ˢ Ioo (-1 : ℝ) 2) := ho.prod isOpen_Ioo
    have hSc : IsPreconnected ((Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j)) ×ˢ Ioo (-1 : ℝ) 2) := (((convex_ball _ _).inter (convex_ball _ _)).prod (convex_Ioo _ _)).isPreconnected
    have l1 := (hK i).mono (S' := (Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j)) ×ˢ Ioo (-1 : ℝ) 2) fun a ha => ⟨ha.1.1, ha.2⟩
    have l2 := (hK j).mono (S' := (Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j)) ×ˢ Ioo (-1 : ℝ) 2) fun a ha => ⟨ha.1.2, ha.2⟩
    have m : (w, (0 : ℝ)) ∈ (Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j)) ×ˢ Ioo (-1 : ℝ) 2 := ⟨⟨hi, hj'⟩, by norm_num⟩
    have hev : ∀ᶠ w' in 𝓝 w, w' ∈ Metric.ball i.1 (δ i) ∩ Metric.ball j.1 (δ j) := ho.eventually_mem ⟨hi, hj'⟩
    exact l1.uniq C.hM hSo hSc (fun a ha => sp_qs a) l2 m (LO.sub (f := fun w : B → ℂ => (w, (0 : ℝ))) (z := w) C.hM hSo hSo l1 l2 (by fun_prop) m m (sp_qs' w 0) (hev.mono fun w' hw' => (hK0 i w' hw'.1).trans (hK0 j w' hw'.2).symm))
      (w, 1) ⟨⟨hi, hj'⟩, by norm_num⟩
  have hF' : LO cs χ (fun w => w) (TO B) F := hF.mono fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, Metric.mem_ball_self (hδ _)⟩
  have hreal : ∀ v ∈ Po B, F (re2c v) = X (v, 1) := fun v hv => by
    have hm : re2c v ∈ TO B := hv
    have hb : re2c v ∈ Metric.ball (re2c v) (δ ⟨re2c v, hm⟩) := Metric.mem_ball_self (hδ _)
    exact (hFe ⟨re2c v, hm⟩ (re2c v) hb).trans (hKr ⟨re2c v, hm⟩ v hb)
  refine ⟨F, hF', ?_⟩
  have hSo : IsOpen (Po B ×ˢ RH) := Po_open.prod RH_open
  have hmp : MapsTo (Qb χ) (Po B ×ˢ RH) (TO B) := fun a ha j => by
    unfold Qb
    split_ifs
    · exact ha.1 j
    · rw [Complex.re_mul_ofReal]; exact mul_pos ha.2 (ha.1 j)
  have l1 : LO cs χ (Qb χ) (Po B ×ˢ RH) (fun a => F (Qb χ a)) := LO.comp (f := Qb χ) hF' TO_open hSo (Qb_cont cs χ).continuousOn hmp
  have h1 : one B ∈ Po B := fun j => one_pos
  have m : (one B, (1 : ℂ)) ∈ Po B ×ˢ RH := ⟨h1, show (0 : ℝ) < (1 : ℂ).re by simp⟩
  have hev : ∀ᶠ v in 𝓝 (one B), v ∈ Po B := Po_open.eventually_mem h1
  exact l1.uniq C.hM hSo (Po_convex.prod RH_convex).isPreconnected (fun a ha => sp_Qb (RH_ne ha.2)) hX m
    (LO.sub (f := fun v : B → ℝ => (v, (1 : ℂ))) (z := one B) C.hM hSo hSo l1 hX (by fun_prop) m m (sp_v one_ne_zero _) (hev.mono fun v hv => by
      show F (Qb χ (v, 1)) = _
      rw [Qb_one]; exact hreal v hv))

end E

end CLBASE

end

section

open Topology Filter Set

namespace CLBASE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open CLMAXI (IsFrame IsRealForm rv rv_emb ev_iff frame_inv frame_an frame_ev RF rf_near)

open CLJOIN (Qb IsRLift Qb_cont)

open REDUCE (HP TFrame)

open CLCROSS (FlatOn tn Base)

section E

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

/-- the local inverse of a frame, as a lift of the identity -/
theorem inv_lift {g : (B → ℂ) → B → ℂ} {e : Reg cs} (hg : IsFrame cs χ g e) : ∃ r > 0, ∃ L : (B → ℂ) → Reg cs, LO cs χ (fun w => w) (Metric.ball (g (vc cs e.1)) r) L ∧ ∀ᶠ e' in 𝓝 e, L (g (vc cs e'.1)) = e' := by
  obtain ⟨H, hH1, hH2⟩ := frame_inv hg
  have ht : g (vc cs e.1) ∈ H.target := by rw [← hH2]; exact H.map_source hH1
  have hs0 : H.symm (g (vc cs e.1)) = vc cs e.1 := by rw [← hH2]; exact H.left_inv hH1
  have h1 : ∀ᶠ e' in 𝓝 e, ∃ e'' : Reg cs, rv cs e'' = rv cs e' ∧ IsFrame cs χ g e'' := (frame_ev hg).mono fun e' a => ⟨e', rfl, a⟩
  have h2 : ∀ᶠ w in 𝓝 (g (vc cs e.1)), ∃ e'' : Reg cs, rv cs e'' = H.symm w ∧ IsFrame cs χ g e'' := by
    have h3 := (H.symm.continuousAt (x := g (vc cs e.1)) ht).tendsto
    rw [hs0] at h3
    exact h3.eventually ((ev_iff (e := e) (p := fun z => ∃ e'' : Reg cs, rv cs e'' = z ∧ IsFrame cs χ g e'')).1 h1)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (H.open_target.eventually_mem ht))
  classical
  let L : (B → ℂ) → Reg cs := fun w => if h : ∃ e'' : Reg cs, rv cs e'' = H.symm w then h.choose else e
  have hL : ∀ w ∈ Metric.ball (g (vc cs e.1)) r, rv cs (L w) = H.symm w := fun w hw => by
    obtain ⟨e'', h5, -⟩ := (hb w hw).1
    have h6 : ∃ e'' : Reg cs, rv cs e'' = H.symm w := ⟨e'', h5⟩
    show rv cs (dite _ _ _) = _
    rw [dite_eq_left h6]; exact h6.choose_spec
  have hbo : ∀ w ∈ Metric.ball (g (vc cs e.1)) r, ∀ᶠ w' in 𝓝 w, w' ∈ Metric.ball (g (vc cs e.1)) r := fun w hw => Metric.isOpen_ball.eventually_mem hw
  refine ⟨r, hr, L, ⟨fun w hw => ContinuousAt.continuousWithinAt ?_, fun w hw => ⟨g, ?_, ?_⟩⟩, ?_⟩
  · rw [rv_emb.isInducing.continuousAt_iff]
    exact (H.symm.continuousAt (x := w) (hb w hw).2).congr ((hbo w hw).mono fun w' hw' => (hL w' hw').symm)
  · obtain ⟨e'', h5, h6⟩ := (hb w hw).1
    rw [show L w = e'' from rv_emb.injective ((hL w hw).trans h5.symm)]; exact h6
  · exact (hbo w hw).mono fun w' hw' => by
      show g (rv cs (L w')) = w'
      rw [hL w' hw', ← hH2]; exact H.right_inv (hb w' hw').2
  · have c : ContinuousAt (fun e' : Reg cs => g (vc cs e'.1)) e := ContinuousAt.comp (g := g) (f := rv cs) (frame_an hg).continuousAt rv_emb.continuous.continuousAt
    have hbe : ∀ᶠ w in 𝓝 (g (vc cs e.1)), w ∈ Metric.ball (g (vc cs e.1)) r := hbo _ (Metric.mem_ball_self hr)
    filter_upwards [c.eventually hbe, ev_iff.2 (H.open_source.mem_nhds hH1)] with e' a b
    refine rv_emb.injective ?_
    rw [hL _ a]
    show H.symm (g (rv cs e')) = _
    rw [← hH2]; exact H.left_inv b

/-- the turn of a regular point -/
noncomputable def mt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : ℝ) (e : Reg cs) : Reg cs := ⟨mv cs (REDUCE.lam χ * ((θ : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩

theorem mt_oc (θ : ℝ) (e : Reg cs) : tn cs χ θ (oc cs e) = oc cs (mt cs χ θ e) := rfl

theorem mt_vc (θ : ℝ) (e : Reg cs) : vc cs (mt cs χ θ e).1 = Complex.exp (REDUCE.lam χ * ((θ : ℂ) * Complex.I)) • vc cs e.1 := vc_mv cs _ _

theorem mt_zero (e : Reg cs) : mt cs χ 0 e = e := Subtype.ext (by show mv cs _ e.1 = _; rw [Complex.ofReal_zero, zero_mul, mul_zero, mv_zero])

theorem mt_add (s t : ℝ) (e : Reg cs) : mt cs χ s (mt cs χ t e) = mt cs χ (s + t) e := CLJOIN.vc_inj cs (by
  rw [mt_vc, mt_vc, mt_vc, smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring)

theorem mt_cont : Continuous fun a : ℝ × Reg cs => mt cs χ a.1 a.2 := by
  have h : Continuous fun a : ℝ × Reg cs => ((REDUCE.lam χ * ((a.1 : ℂ) * Complex.I), a.2.1) : ℂ × VC cs) := (by fun_prop : Continuous fun a : ℝ × Reg cs => REDUCE.lam χ * ((a.1 : ℂ) * Complex.I)).prodMk (continuous_subtype_val.comp continuous_snd)
  exact ((mv_cont cs).comp h).subtype_mk _

theorem mt_ch (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {v : B → ℝ} (hv : v ∈ Po B) (θ : ℝ) : vc cs (mt cs χ θ (ch cs e₀ ψ v)).1 = tp cs χ θ (ψ v) := by
  rw [mt_vc, ch_vc C e₀ hv]; rfl

theorem Q_mt (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {v : B → ℝ} (hv : v ∈ Po B) {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) : QQ χ (one B) p (vc cs (mt cs χ θ (ch cs e₀ ψ v)).1) = ray χ θ v := by
  rw [mt_ch C e₀ hv, QQ_tp (s := one B) cs C.hM C.hω C.hp (fun _ => one_pos) (C.hψ v hv).1 hθ, (C.hψ v hv).2]
  congr 1; funext j; exact one_mul _

theorem ray_TO {v : B → ℝ} (hv : v ∈ Po B) {φ : ℝ} (h0 : 0 < φ) (h1 : φ < Real.pi / 2) : ray χ (-φ) v ∈ TO B := fun j => by
  unfold ray kc
  have s1 := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have s2 := Real.cos_pos_of_mem_Ioo (x := φ) ⟨by linarith, h1⟩
  split_ifs
  · rw [one_mul, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; exact mul_pos s2 (hv j)
  · rw [← mul_assoc, Complex.re_mul_ofReal, Complex.mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]; exact mul_pos s1 (hv j)

theorem ray_I (t : ℝ) (r : B → ℝ) : (-Complex.I) • ray χ t r = ray χ (t - Real.pi / 2) r := by
  funext j
  show -Complex.I * (Complex.exp ((t : ℂ) * Complex.I) * _) = Complex.exp (((t - Real.pi / 2 : ℝ) : ℂ) * Complex.I) * _
  have h : Complex.exp (((t - Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I * Complex.exp ((t : ℂ) * Complex.I) := by
    rw [show (((t - Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -((Real.pi : ℂ) / 2 * Complex.I) + (t : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [h]; ring

/-- a ray spans in its absolute values -/
theorem sp_ray (t : ℝ) (v : B → ℝ) : Sp (fun v : B → ℝ => ray χ t v) v := sp_of_lines fun j => ⟨Complex.exp ((t : ℂ) * Complex.I) * kc χ j, fun s => v + s • Pi.single j 1, mul_ne_zero (Complex.exp_ne_zero _) (kc_ne χ j), by fun_prop, by simp, fun s => by
  funext i
  rcases eq_or_ne i j with rfl | hi
  · unfold ray; simp; ring
  · have h1 : ((((s : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * kc χ j)) • (Pi.single j 1 : B → ℂ))) i = 0 := by rw [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero]
    rw [Pi.add_apply, h1, add_zero]
    unfold ray; simp [Pi.single_eq_of_ne hi]⟩

/-- the tube lift is the inverse of `Q` near the chamber -/
theorem near_ch (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {X : (B → ℝ) × ℂ → Reg cs} (hXp : ∀ v ∈ Po B, ∀ l : ℂ, 0 < l.re → 0 < l.im → X (v, l) = Xp cs e₀ ψ Φ (v, l))
    {F : (B → ℂ) → Reg cs} (hF : LO cs χ (fun w => w) (TO B) F) (hFX : ∀ a ∈ Po B ×ˢ RH, F (Qb χ a) = X a) {v₀ : B → ℝ} (hv : v₀ ∈ Po B) :
    ∀ᶠ e' in 𝓝 (ch cs e₀ ψ v₀), QQ χ (one B) p (vc cs e'.1) ∈ TO B → F (QQ χ (one B) p (vc cs e'.1)) = e' := by
  have hQ : IsFrame cs χ (QQ χ (one B) p) (ch cs e₀ ψ v₀) := (ch_rfr C e₀ hv).1.1
  have hQ0 : QQ χ (one B) p (vc cs (ch cs e₀ ψ v₀).1) = Qb χ (v₀, Complex.I) := (ch_rfr C e₀ hv).1.2.self_of_nhds
  obtain ⟨r, hr, L, hL, hLe⟩ := inv_lift hQ
  have hm : (v₀, Complex.I) ∈ Po B ×ˢ UH := ⟨hv, show 0 < Complex.I.im by simp⟩
  have e1 : Xp cs e₀ ψ Φ (v₀, Complex.I) = ch cs e₀ ψ v₀ := fl_I C.h0 _
  have cX : Tendsto (Xp cs e₀ ψ Φ) (𝓝 (v₀, Complex.I)) (𝓝 (ch cs e₀ ψ v₀)) := by have := (Xp_rfr C e₀ hm).1.tendsto; rwa [e1] at this
  have k1 : ∀ᶠ a in 𝓝 (v₀, Complex.I), L (Qb χ a) = Xp cs e₀ ψ Φ a := by
    filter_upwards [cX.eventually hLe, (Xp_Q C e₀ hv).2] with a a1 a2
    rw [← a2]; exact a1
  have k2 : ∀ᶠ a in 𝓝 (v₀, Complex.I), Qb χ a ∈ Metric.ball (QQ χ (one B) p (vc cs (ch cs e₀ ψ v₀).1)) r := by
    have h1 := (Qb_cont cs χ).tendsto (v₀, Complex.I)
    rw [← hQ0] at h1
    have h2 : ∀ᶠ w in 𝓝 (QQ χ (one B) p (vc cs (ch cs e₀ ψ v₀).1)), w ∈ Metric.ball (QQ χ (one B) p (vc cs (ch cs e₀ ψ v₀).1)) r := Metric.ball_mem_nhds _ hr
    exact h1.eventually h2
  have hc : Tendsto (fun t : ℝ => ((v₀, Complex.I + (t : ℂ)) : (B → ℝ) × ℂ)) (𝓝[>] 0) (𝓝 (v₀, Complex.I)) := by
    have h1 : Continuous fun t : ℝ => ((v₀, Complex.I + (t : ℂ)) : (B → ℝ) × ℂ) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [Complex.ofReal_zero, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := ((hc.eventually ((eventually_eventually_nhds.2 k1).and k2)).and self_mem_nhdsWithin).exists
  have t4 : (0 : ℝ) < (Complex.I + (t : ℂ)).re ∧ (0 : ℝ) < (Complex.I + (t : ℂ)).im := by
    refine ⟨?_, ?_⟩
    · simp; exact t3
    · simp
  set a₀ : (B → ℝ) × ℂ := (v₀, Complex.I + (t : ℂ)) with ha₀
  have hTO : ∀ a ∈ Po B ×ˢ RH, Qb χ a ∈ TO B := fun a ha j => by
    unfold Qb
    split_ifs
    · exact ha.1 j
    · rw [Complex.re_mul_ofReal]; exact mul_pos ha.2 (ha.1 j)
  have m3 : Qb χ a₀ ∈ Metric.ball (QQ χ (one B) p (vc cs (ch cs e₀ ψ v₀).1)) r ∩ TO B := ⟨t2, hTO _ ⟨hv, t4.1⟩⟩
  have hSo : IsOpen (Metric.ball (QQ χ (one B) p (vc cs (ch cs e₀ ψ v₀).1)) r ∩ TO B) := Metric.isOpen_ball.inter TO_open
  have k3 : ∀ᶠ a in 𝓝 a₀, a ∈ Po B ×ˢ (RH ∩ UH) := (Po_open.prod (RH_open.inter UH_open)).eventually_mem ⟨hv, t4.1, t4.2⟩
  have hsw : ∀ w : B → ℂ, Sp (fun w : B → ℂ => w) w := fun w => sp_of_lines fun j => ⟨1, fun t => w + (t : ℂ) • (Pi.single j 1 : B → ℂ), one_ne_zero, by fun_prop, by simp, fun t => by rw [mul_one]⟩
  have hu := (hF.mono (S' := Metric.ball (QQ χ (one B) p (vc cs (ch cs e₀ ψ v₀).1)) r ∩ TO B) inter_subset_right).uniq C.hM hSo ((convex_ball _ _).inter TO_convex).isPreconnected (fun w hw => hsw w) (hL.mono inter_subset_left) m3
    (LO.sub (f := Qb χ) (z := a₀) C.hM TO_open Metric.isOpen_ball hF hL (Qb_cont cs χ).continuousAt m3.2 m3.1 (sp_Qb (RH_ne t4.1)) (by
      filter_upwards [t1, k3] with a a1 a2
      rw [hFX a ⟨a2.1, a2.2.1⟩, hXp a.1 a2.1 a.2 a2.2.1 a2.2.2, a1]))
  have cQ : ContinuousAt (fun e' : Reg cs => QQ χ (one B) p (vc cs e'.1)) (ch cs e₀ ψ v₀) := ContinuousAt.comp (g := QQ χ (one B) p) (f := rv cs) (frame_an hQ).continuousAt rv_emb.continuous.continuousAt
  have hbe : ∀ᶠ w in 𝓝 (QQ χ (one B) p (vc cs (ch cs e₀ ψ v₀).1)), w ∈ Metric.ball (QQ χ (one B) p (vc cs (ch cs e₀ ψ v₀).1)) r := Metric.ball_mem_nhds _ hr
  filter_upwards [cQ.eventually hbe, hLe] with e' a1 a2 a3
  exact (hu _ ⟨a1, a3⟩).trans a2

/-- the lift `F` over the tube gives a flat map -/
theorem flat_of (hM : IsIrreducible M) {F : (B → ℂ) → Reg cs} (hF : LO cs χ (fun w => w) (TO B) F) : FlatOn cs χ (fun w => oc cs (F w)) (TO B) := by
  refine ⟨(oc_cont cs).comp_continuousOn hF.1, fun w hw e he => ?_⟩
  obtain ⟨g, hg1, hg2⟩ := hF.2 w hw
  have c := hF.at TO_open hw
  suffices h : TFrame cs χ (fun w => oc cs (F w)) w (F w) g from CLORTH.frame_lift cs h he
  refine And.intro (Eq.refl _) (And.intro hg1 ?_)
  obtain ⟨U, hU, hi⟩ := CLCOVER.oc_inj hM χ (F w)
  rw [nhds_prod_eq]
  have k1 : ∀ᶠ w' in 𝓝 w, F w' ∈ U ∧ g (vc cs (F w').1) = w' := (c.eventually hU).and hg2
  filter_upwards [k1.prod_mk (show ∀ᶠ e' in 𝓝 (F w), e' ∈ U from hU)] with a ⟨⟨a1, a2⟩, a3⟩ a4
  rw [← hi a1 a3 a4]; exact a2

/-- the multiplication by `-i` -/
noncomputable def mI (B : Type) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.smulOfNeZero ℂ (B → ℂ) (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero)

theorem mI_ap (w : B → ℂ) : mI B w = (-Complex.I) • w := rfl

theorem mI_pre : (mI B) ⁻¹' (TO B) = HP B := by
  ext w
  show (∀ j, 0 < (-Complex.I * w j).re) ↔ ∀ j, 0 < (w j).im
  have h : ∀ j, (-Complex.I * w j).re = (w j).im := fun j => by simp
  simp only [h]

/-- the turned chamber lift -/
noncomputable def Ef (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e₀ : Reg cs) (ψ : (B → ℝ) → B → ℝ) (t : ℝ) (v : B → ℝ) : Reg cs := mt cs χ t (ch cs e₀ ψ v)

theorem Ef_cont (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {v : B → ℝ} (hv : v ∈ Po B) (t : ℝ) : ContinuousAt (fun a : ℝ × (B → ℝ) => Ef cs χ e₀ ψ a.1 a.2) (t, v) :=
  ContinuousAt.comp (g := fun a : ℝ × Reg cs => mt cs χ a.1 a.2) (f := fun a : ℝ × (B → ℝ) => (a.1, ch cs e₀ ψ a.2)) mt_cont.continuousAt
    (continuousAt_fst.prodMk (ContinuousAt.comp (g := ch cs e₀ ψ) (f := Prod.snd) (ch_cont C e₀ hv) continuousAt_snd))

theorem Ef_cont' (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {v : B → ℝ} (hv : v ∈ Po B) (t : ℝ) : ContinuousAt (Ef cs χ e₀ ψ t) v :=
  ContinuousAt.comp (g := fun a : ℝ × (B → ℝ) => Ef cs χ e₀ ψ a.1 a.2) (f := fun v => (t, v)) (Ef_cont C e₀ hv t) (Continuous.prodMk_right t).continuousAt

/-- the inverse of `Q` at the points `Ef θ v` -/
def Inv (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e₀ : Reg cs) (ψ : (B → ℝ) → B → ℝ) (p : B → (B → ℂ) → ℂ) (F : (B → ℂ) → Reg cs) (θ : ℝ) (v : B → ℝ) : Prop :=
  QQ χ (one B) p (vc cs (Ef cs χ e₀ ψ θ v).1) ∈ TO B → F (QQ χ (one B) p (vc cs (Ef cs χ e₀ ψ θ v).1)) = Ef cs χ e₀ ψ θ v

theorem angle (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {F : (B → ℂ) → Reg cs} {v₀ : B → ℝ} (hv : v₀ ∈ Po B)
    (h : ∀ᶠ e' in 𝓝 (ch cs e₀ ψ v₀), QQ χ (one B) p (vc cs e'.1) ∈ TO B → F (QQ χ (one B) p (vc cs e'.1)) = e') : ∃ θ : ℝ, -(Real.pi / 2) < θ ∧ θ < 0 ∧ ∀ᶠ v in 𝓝 v₀, v ∈ Po B ∧ Inv cs χ e₀ ψ p F θ v := by
  have pi0 := Real.pi_pos
  have c2 := (Ef_cont C e₀ hv 0).tendsto
  have e : Ef cs χ e₀ ψ 0 v₀ = ch cs e₀ ψ v₀ := mt_zero _
  simp only [e] at c2
  have hP : ∀ᶠ a : ℝ × (B → ℝ) in 𝓝 ((0 : ℝ), v₀), a.2 ∈ Po B := continuousAt_snd.eventually (Po_open.eventually_mem hv)
  have k1 : ∀ᶠ a : ℝ × (B → ℝ) in 𝓝 0 ×ˢ 𝓝 v₀, a.2 ∈ Po B ∧ Inv cs χ e₀ ψ p F a.1 a.2 := by
    rw [← nhds_prod_eq]; exact hP.and (c2.eventually h)
  have k2 := k1.curry
  have k3 : ∀ᶠ θ in 𝓝 (0 : ℝ), -(Real.pi / 2) < θ := lt_mem_nhds (by linarith)
  obtain ⟨θ, ⟨h1, h2⟩, h3⟩ := (((k2.and k3).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  exact ⟨θ, h2, h3, h1⟩

theorem value (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) {F : (B → ℂ) → Reg cs} {θ : ℝ} (h1 : -(Real.pi / 2) < θ) (h2 : θ < 0) {v : B → ℝ} (hv : v ∈ Po B) (h : Inv cs χ e₀ ψ p F θ v) :
    tn cs χ (Real.pi / 2) (oc cs (F (mI B (ray χ (Real.pi / 2 + θ) v)))) = oc cs (Ef cs χ e₀ ψ (Real.pi / 2 + θ) v) := by
  have pi0 := Real.pi_pos
  have q : QQ χ (one B) p (vc cs (Ef cs χ e₀ ψ θ v).1) = ray χ θ v := Q_mt C e₀ hv ⟨by linarith, by linarith⟩
  have e1 : mI B (ray χ (Real.pi / 2 + θ) v) = ray χ θ v := by rw [mI_ap, ray_I, add_sub_cancel_left]
  have e2 : ray χ θ v ∈ TO B := by
    have := ray_TO (cs := cs) (χ := χ) hv (φ := -θ) (by linarith) (by linarith)
    rwa [neg_neg] at this
  unfold Inv at h
  rw [q] at h
  rw [e1, h e2, mt_oc]
  exact congrArg (oc cs) (mt_add _ _ _)

/-- **BASE for the scalings `1`** -/
theorem base_one (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) (h0 : End0 cs χ p) (h1 : EndInf cs χ p) (hs : Slice cs χ p) : ∃ Γ₀ : (B → ℂ) → Orb cs, Base cs χ p (one B) Γ₀ := by
  obtain ⟨X, hX, hXp⟩ := joined C e₀ h0 h1 hs
  obtain ⟨F, hF, hFX⟩ := tube_lift C e₀ hX (joined_real C e₀ hX hXp)
  have pi0 := Real.pi_pos
  have hv : one B ∈ Po B := fun j => one_pos
  have hfl : FlatOn cs χ (fun w => tn cs χ (Real.pi / 2) (oc cs (F (mI B w)))) (HP B) := by
    have := FlatOn.lin (flat_of C.hM hF) (Real.pi / 2) (mI B)
    rw [mI_pre] at this; exact this
  obtain ⟨θ, a1, a2, a3⟩ := angle C e₀ (F := F) hv (near_ch C e₀ hXp hF hFX hv)
  have hval := a3.mono fun v h => value C e₀ a1 a2 h.1 h.2
  set t : ℝ := Real.pi / 2 + θ with ht
  have htI : t ∈ Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have htp : t ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [htI.1], by linarith [htI.2]⟩
  have hE : vc cs (Ef cs χ e₀ ψ t (one B)).1 = tp cs χ t (ψ (one B)) := mt_ch C e₀ hv t
  have hEQ : ∀ v ∈ Po B, QQ χ (one B) p (vc cs (Ef cs χ e₀ ψ t v).1) = ray χ t v := fun v hv => Q_mt C e₀ hv htp
  have hEc := Ef_cont' C e₀ hv t
  have hP : ∀ᶠ v in 𝓝 (one B), v ∈ Po B := Po_open.eventually_mem hv
  have hw : ray χ t (one B) ∈ HP B := rays_HP (cs := cs) χ ⟨t, htI, _, hv, rfl⟩
  have htub : vc cs (Ef cs χ e₀ ψ t (one B)).1 ∈ tube M := by rw [hE]; exact tp_tube cs C.hM htp (C.hψ _ hv).1
  obtain ⟨g, hg1, hg2, hg3⟩ := hfl.2 _ hw (Ef cs χ e₀ ψ t (one B)) hval.self_of_nhds
  have hrc : Continuous fun v : B → ℝ => ray χ t v := (ray_cont χ).comp (Continuous.prodMk_right t)
  have f1 : Fr1 cs χ (fun v => ray χ t v) (Ef cs χ e₀ ψ t) g (one B) := by
    refine ⟨hg2, ?_⟩
    have h2 : Tendsto (fun v : B → ℝ => (ray χ t v, Ef cs χ e₀ ψ t v)) (𝓝 (one B)) (𝓝 (ray χ t (one B), Ef cs χ e₀ ψ t (one B))) := hrc.continuousAt.prodMk hEc
    filter_upwards [h2.eventually hg3, hval] with v a1 a2
    exact a1 a2
  have f2 : Fr1 cs χ (fun v => ray χ t v) (Ef cs χ e₀ ψ t) (QQ χ (one B) p) (one B) := ⟨Q_frame C htub, hP.mono fun v hv => hEQ v hv⟩
  have f3 := fr_uniq C.hM hEc (sp_ray t _) f1 f2
  refine ⟨_, hfl, t, htI, ψ (one B), (C.hψ _ hv).1, Ef cs χ e₀ ψ t (one B), hE, ?_⟩
  rw [hEQ _ hv]
  refine ⟨hg1, f2.1, ?_⟩
  have h3 : Tendsto (fun a : (B → ℂ) × Reg cs => vc cs a.2.1) (𝓝 (ray χ t (one B), Ef cs χ e₀ ψ t (one B))) (𝓝 (vc cs (Ef cs χ e₀ ψ t (one B)).1)) := (rv_emb.continuous.comp continuous_snd).continuousAt
  filter_upwards [hg3, h3.eventually f3] with a a1 a2 a3
  rw [← a2]; exact a1 a3

/-- the diagonal matrix of the scalings -/
noncomputable def dg (s : B → ℝ) (hs : ∀ j, 0 < s j) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfNeZero ℂ ℂ ((s j : ℂ)⁻¹) (inv_ne_zero (Complex.ofReal_ne_zero.2 (hs j).ne'))

theorem dg_ap {s : B → ℝ} (hs : ∀ j, 0 < s j) (w : B → ℂ) (j : B) : dg s hs w j = (s j : ℂ)⁻¹ * w j := rfl

theorem dg_pre {s : B → ℝ} (hs : ∀ j, 0 < s j) : (dg s hs) ⁻¹' (HP B) = HP B := by
  ext w
  show (∀ j, 0 < ((s j : ℂ)⁻¹ * w j).im) ↔ ∀ j, 0 < (w j).im
  refine forall_congr' fun j => ?_
  rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
  exact mul_pos_iff_of_pos_left (inv_pos.2 (hs j))

theorem dg_QQ {s : B → ℝ} (hs : ∀ j, 0 < s j) (z : B → ℂ) : dg s hs (QQ χ s p z) = QQ χ (one B) p z := by
  funext j
  rw [dg_ap]
  unfold QQ one
  have : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs j).ne'
  push_cast
  field_simp

/-- **BASE for all positive scalings** -/
theorem base_all (C : Ctx cs χ ω p R ψ Φ) (e₀ : Reg cs) (h0 : End0 cs χ p) (h1 : EndInf cs χ p) (hs : Slice cs χ p) {s : B → ℝ} (hsp : ∀ j, 0 < s j) : ∃ Γ₀ : (B → ℂ) → Orb cs, Base cs χ p s Γ₀ := by
  obtain ⟨Γ, hf, t, ht, x, hx, e, he, a1, a2, a3⟩ := base_one C e₀ h0 h1 hs
  have hf' := CLCROSS.lin_flat hf (dg s hsp)
  rw [dg_pre] at hf'
  have htub : vc cs e.1 ∈ tube M := by rw [he]; exact tp_tube cs C.hM ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩ hx
  refine ⟨_, hf', t, ht, x, hx, e, he, ?_, QQ_frame cs C.hM C.hω C.hp hsp htub, ?_⟩
  · show Γ (dg s hsp _) = _
    rw [dg_QQ]; exact a1
  · have hL : Continuous (dg s hsp) := (dg s hsp).toLinearMap.continuous_of_finiteDimensional
    have h3 : Tendsto (fun a : (B → ℂ) × Reg cs => (dg s hsp a.1, a.2)) (𝓝 (QQ χ s p (vc cs e.1), e)) (𝓝 (QQ χ (one B) p (vc cs e.1), e)) := by
      have := ((hL.comp continuous_fst).prodMk continuous_snd).tendsto ((QQ χ s p (vc cs e.1), e) : (B → ℂ) × Reg cs)
      simp only [Function.comp, dg_QQ] at this
      exact this
    filter_upwards [h3.eventually a3] with a b1 b2
    refine (dg s hsp).injective ?_
    rw [dg_QQ]; exact b1 b2

end E

open F16 in
/-- the hypothesis form -/
theorem from_props {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p) (hF : Flow cs χ) (h0 : End0 cs χ p) (h1 : EndInf cs χ p) (hs : Slice cs χ p) {s : B → ℝ} (hsp : ∀ j, 0 < s j) :
    ∃ Γ₀ : (B → ℂ) → Orb cs, Base cs χ p s Γ₀ := by
  obtain ⟨R, ψ, Φ, C⟩ := ctx_ex cs χ hM h2 hω hp hF
  have hs' := hs
  obtain ⟨v, x, -⟩ := hs'
  exact base_all C (x 0) h0 h1 hs hsp

end CLBASE

end

section

open Topology Filter

namespace CLBASE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open CLCROSS (Base)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ}

theorem isSol_op {f : (B → ℂ) → ℂ} {z : B → ℂ} : IsSol cs (QGFan.op χ) f z ↔ IsSol cs χ f z := by
  unfold IsSol; rw [QGFan.op_order]

/-- the edge basis is the same for the two colourings -/
theorem eb_op (hp : IsEdgeBasis cs χ ω p) : IsEdgeBasis cs (QGFan.op χ) ω p :=
  ⟨fun j => ⟨fun z hz => isSol_op.2 ((hp.1 j).1 z hz), (hp.1 j).2⟩, hp.2⟩

theorem flow_all (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) : Flow cs χ := CLFLOW.flow cs χ hM h2

theorem slice_all (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) : Slice cs χ p := CLSLICE.slice_all hM h2 χ hω hp

theorem end0_all (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) : End0 cs χ p := CLENDS.end0 cs χ hM h2 hω hp

theorem endInf_all (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) : EndInf cs χ p := CLENDS.endInf cs χ hM h2 hω hp

/-- **BASE for each positive scaling, with no hypothesis** -/
theorem base (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) {s : B → ℝ} (hs : ∀ j, 0 < s j) : ∃ Γ₀, Base cs χ p s Γ₀ :=
  from_props cs hM h2 χ hω hp (flow_all hM h2 χ) (end0_all hM h2 χ hω hp) (endInf_all hM h2 χ hω hp) (slice_all hM h2 χ hω hp) hs

/-- **the form `CLBELT.BaseEx cs χ p`** (all scalings `1`) -/
theorem baseEx (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) : ∃ Γ₀, Base cs χ p (fun _ => 1) Γ₀ :=
  base hM h2 χ hω hp fun _ => one_pos

/-- **the form `CLBELT.BaseEx cs (QGFan.op χ) p`**: the opposite colouring, with the SAME edge basis `p` of `χ` -/
theorem baseEx_op (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) : ∃ Γ₀, Base cs (QGFan.op χ) p (fun _ => 1) Γ₀ :=
  base hM h2 (QGFan.op χ) hω (eb_op hp) fun _ => one_pos

end CLBASE

end
