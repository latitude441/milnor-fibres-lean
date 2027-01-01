/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.AlPowSj
public import Library.MilnorTools.FrameNhds
public import Library.MilnorTools.FrameOfIndep

@[expose] public section

/-!
# Frames of level `m` solutions: joining and moving lifts

HAND PROOF. `V^reg` is the set of the points off the mirrors. A frame is a set of `n` solutions of level `m` with an invertible derivative; a lift of a map `q` is a continuous map `x` to `V^reg` such that `q` is a frame of values along `x`.
(1) `flatWm`: the frames form a flat structure. On a ball without mirrors the solutions have dimension `n`, so two frames differ by an invertible linear map, which is constant.
(2) `join3m`: the theorem on joining solutions along a parameter in a flat structure (`CLJOIN.join2`), applied to (1).
(3) `fr_uniq`, `fr_inj`, `sh_eq`: if the values of `q` near a point span the space, the frame of a lift is determined, and two lifts with one frame and one value agree near the point. `LO.uniq`: two lifts on a preconnected set that share a frame at one point are equal, because this is an open and closed condition. `glue_open`, `glue_two`: so lifts that agree on the
overlap of open sets fit together.
(4) `real_back`, `real_prop`: whether the frame of a lift is in a given real form is locally constant, so it is constant on a preconnected set.
(5) `nf` is the derivative of the frame of a lift. `sh_of_nf`: two lifts with the same value and the same `nf` at a point share a frame. `frame_of_indep`: `n` solutions of a real form that are linearly independent over `ℝ` are a frame, because they come from a frame of the real form by an invertible real matrix.
(6) `flow1`, `flow2`: a flow on `V^reg` that acts on the frames by exponentials of matrices moves a lift with a real frame to a lift with the moved frame. The matrix that takes `v` to `Re v + μ Im v` is a product of two such steps.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter Set

namespace JOINM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsFramem frame_an frame_inv)

open HREALM (IsRealFormm)

open FLOWM (frame_ev)

open CLMAXI (rv rv_emb ev_iff)

open CLJOIN (IsFlatStr IsLift At At.congr prodF_iff prodF_diff prodF_reg vc_emb vc_inj)

open CLBASE (Sp gl Mm aD aN exp_inj exp_two fl fl_I Moves)

section Cox

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

local notation "V" => (B → ℂ)

def FrWm (z : V) (g : V → V) : Prop := CLSOL.prodF cs z ≠ 0 ∧ (∀ i, IsSolm cs χ m (fun w => g w i) z) ∧ (fderiv ℂ g z).IsInvertible

theorem frW_iffm (e : Reg cs) (g : V → V) : FrWm cs χ m (vc cs e.1) g ↔ IsFramem cs χ m g e := ⟨fun h => h.2, fun h => ⟨(prodF_reg cs e.1).2 e.2, h⟩⟩

theorem flatWm (hM : IsIrreducible M) : IsFlatStr {z : V | CLSOL.prodF cs z ≠ 0} (FrWm cs χ m) := by
  refine ⟨fun z g h => h.1, fun z₀ hz₀ => ?_⟩
  have hUo : IsOpen {z : V | CLSOL.prodF cs z ≠ 0} := isOpen_ne_fun (prodF_diff cs).continuous continuous_const
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo z₀ hz₀
  set N := Metric.ball z₀ r with hN
  have hNo : IsOpen N := Metric.isOpen_ball
  have hNc : Convex ℝ N := convex_ball _ _
  have hNm : CLSOL.NoMirror cs N := fun z hz => (prodF_iff cs z).1 (hrU hz)
  have h0 : z₀ ∈ N := Metric.mem_ball_self hr
  let p : Module.Basis B ℂ (SOLM.Sol cs χ m N) := ((Pi.basisFun ℂ B).dualBasis.map (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := V) (F' := ℂ))).map (SOLM.gradE cs χ m hM hNo hNc hNm h0).symm
  let g₀ : V → V := fun y i => (p i).1 y
  have hg₀ : ∀ z ∈ N, AnalyticAt ℂ g₀ z := fun z hz => AnalyticAt.pi fun i => ((p i).2.1 z hz).1
  have hinv : ∀ z ∈ N, (fderiv ℂ g₀ z).IsInvertible := fun z hz => SOLM.frame_inv cs χ m hM hNo hNc hNm p hz
  refine ⟨g₀, ?_⟩
  filter_upwards [hNo.mem_nhds h0] with z hz
  refine ⟨hrU hz, hg₀ z hz, hinv z hz, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨-, h1, a, ha⟩
    have h2 : ∀ i, ∃ c : B → ℂ, (fun w => g w i) =ᶠ[𝓝 z] fun w => ∑ k, c k * g₀ w k := fun i => by
      obtain ⟨F, ⟨hF, hFe⟩, -⟩ := SOLM.germ_ex cs χ m hM hNo hNc hNm hz (h1 i)
      refine ⟨fun k => p.repr ⟨F, hF⟩ k, hFe.symm.trans (Eventually.of_forall fun w => ?_)⟩
      have h3 := congrArg (fun f : SOLM.Sol cs χ m N => f.1 w) (p.sum_repr ⟨F, hF⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
      exact h3.symm
    choose c hc using h2
    let L : V →L[ℂ] V := (Matrix.toLin' (Matrix.of c)).toContinuousLinearMap
    have hL : g =ᶠ[𝓝 z] fun w => L (g₀ w) := by
      filter_upwards [eventually_all.2 hc] with w hw
      funext i
      rw [hw i]
      show _ = (Matrix.toLin' (Matrix.of c)) (g₀ w) i
      rw [Matrix.toLin'_apply]; rfl
    have hD : fderiv ℂ g z = L ∘L fderiv ℂ g₀ z := by
      rw [hL.fderiv_eq]
      exact (L.hasFDerivAt.comp z (hg₀ z hz).differentiableAt.hasFDerivAt).fderiv
    obtain ⟨b, hb⟩ := hinv z hz
    have hT : ((b.symm.trans a : V ≃L[ℂ] V) : V →L[ℂ] V) = L := by
      ext w : 1
      show a (b.symm w) = L w
      have h3 := congrArg (fun D : V →L[ℂ] V => D (b.symm w)) hD
      rw [← ha, ← hb] at h3
      simpa using h3
    exact ⟨b.symm.trans a, hL.trans (Eventually.of_forall fun w => (congrArg (fun D : V →L[ℂ] V => D (g₀ w)) hT).symm)⟩
  · rintro ⟨T, hT⟩
    refine ⟨hrU hz, fun i => ?_, ?_⟩
    · let F : SOLM.Sol cs χ m N := ∑ k, T (Pi.single k 1) i • p k
      refine SOLM.isSol_congr cs χ m (f := F.1) ?_ (F.2.1 z hz)
      filter_upwards [hT] with w hw
      rw [hw]
      have h3 : F.1 w = ∑ k, T (Pi.single k 1) i * g₀ w k := by
        simp only [F, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl
      rw [h3]
      conv_rhs => rw [← Finset.univ_sum_single (g₀ w), map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h4 : (Pi.single k (g₀ w k) : V) = g₀ w k • Pi.single k 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h4, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    · obtain ⟨b, hb⟩ := hinv z hz
      refine ⟨b.trans T, ?_⟩
      rw [hT.fderiv_eq]
      have h3 : HasFDerivAt (fun w => T (g₀ w)) ((T : V →L[ℂ] V) ∘L fderiv ℂ g₀ z) z := (T : V →L[ℂ] V).hasFDerivAt.comp z (hg₀ z hz).differentiableAt.hasFDerivAt
      rw [h3.fderiv, ← hb]; rfl

/-- `(x, N)` is a flat lift of `Q : P → ℂ^n` on `S` for the solutions of the level `m` (`CLJOIN.IsRLift` with the level `m`) -/
def IsRLiftm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) {P : Type*} [TopologicalSpace P] (Q : P → B → ℂ) (S : Set P) (x : P → Reg cs) (N : P → (B → ℂ) →L[ℂ] (B → ℂ)) : Prop :=
  ∀ p ∈ S, ContinuousWithinAt x S p ∧ ∃ g, IsFramem cs χ m g (x p) ∧ ∀ᶠ p' in 𝓝[S] p, g (vc cs (x p').1) = Q p' ∧ fderiv ℂ g (vc cs (x p').1) = N p'

theorem rlift_iffm {P : Type*} [TopologicalSpace P] {Q : P → V} {S : Set P} {x : P → Reg cs} {N : P → V →L[ℂ] V} : IsRLiftm cs χ m Q S x N ↔ IsLift (FrWm cs χ m) Q S (fun p => vc cs (x p).1) N := by
  refine forall₂_congr fun p hp => and_congr ?_ (exists_congr fun g => and_congr (frW_iffm cs χ m (x p) g).symm Iff.rfl)
  exact (vc_emb cs).continuousWithinAt_iff

/-- a lift in `ℂ^n` is a lift in the regular points -/
theorem rlift_ofm {P : Type*} [TopologicalSpace P] {Q : P → V} {S : Set P} {x : P → V} {N : P → V →L[ℂ] V} (h : IsLift (FrWm cs χ m) Q S x N) (e₀ : Reg cs) : ∃ X : P → Reg cs, (∀ p ∈ S, vc cs (X p).1 = x p) ∧ IsRLiftm cs χ m Q S X N := by
  classical
  have h1 : ∀ p ∈ S, (vcH cs).symm (x p) ∈ Reg cs := fun p hp => by
    obtain ⟨-, g, hg, -⟩ := h p hp
    rw [← prodF_reg, ← vcH_apply, Homeomorph.apply_symm_apply]; exact hg.1
  let X : P → Reg cs := fun p => if hp : p ∈ S then ⟨_, h1 p hp⟩ else e₀
  have h2 : ∀ p ∈ S, vc cs (X p).1 = x p := fun p hp => by
    show vc cs (dite _ _ _ : Reg cs).1 = _
    rw [dite_eq_left hp, ← vcH_apply]; exact (vcH cs).apply_symm_apply _
  refine ⟨X, h2, (rlift_iffm cs χ m).2 fun p hp => At.congr (h p hp) hp (eventually_nhdsWithin_of_forall fun p' hp' => ⟨(h2 p' hp').symm, rfl⟩)⟩

/-- **statement (3)** -/
theorem join3m (hM : IsIrreducible M) {Λ Y : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ] [Nontrivial Λ] [ProperSpace Λ] [TopologicalSpace Y] [PreconnectedSpace Y]
    {T : Set Λ} {Q : Y × Λ → V} {S : Set (Y × Λ)} {x : Y × Λ → Reg cs} {N : Y × Λ → V →L[ℂ] V} (hT : IsOpen T) (hQ : ContinuousOn Q (univ ×ˢ T)) (hQ' : ∀ v, DifferentiableOn ℂ (fun l => Q (v, l)) T)
    (hS : S ⊆ univ ×ˢ T) (hSc : ∀ v, IsPreconnected {l | (v, l) ∈ S}) (hSz : ∀ v₁, ∃ Z ⊆ T, IsCompact Z ∧ ∀ᶠ v in 𝓝 v₁, ∀ l ∈ T \ Z, (v, l) ∈ S) (hb : IsRLiftm cs χ m Q S x N)
    {v₀ : Y} {l₀ : Λ} {x₀ : Λ → Reg cs} {N₀ : Λ → V →L[ℂ] V} (h₀ : IsRLiftm cs χ m (fun l => Q (v₀, l)) T x₀ N₀) (h0S : (v₀, l₀) ∈ S) (hx₀ : x₀ l₀ = x (v₀, l₀)) (hN₀ : N₀ l₀ = N (v₀, l₀)) :
    ∃ X N', IsRLiftm cs χ m Q (univ ×ˢ T) X N' ∧ ∀ p ∈ S, X p = x p ∧ N' p = N p := by
  obtain ⟨X, N', h1, h2⟩ := CLJOIN.join2 (prodF_diff cs) (flatWm cs χ m hM) hT hQ hQ' hS hSc hSz ((rlift_iffm cs χ m).1 hb) ((rlift_iffm cs χ m).1 h₀) h0S (by simp only [hx₀]) hN₀
  obtain ⟨X', h3, h4⟩ := rlift_ofm cs χ m h1 (x (v₀, l₀))
  exact ⟨X', N', h4, fun p hp => ⟨vc_inj cs ((h3 p (hS hp)).trans (h2 p hp).1), (h2 p hp).2⟩⟩

end Cox

section G

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

variable {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]

/-- `g` is a frame of `x` for the map `q` near the point `p` -/
def Fr1 (m : ℕ) (q : P → B → ℂ) (x : P → Reg cs) (g : (B → ℂ) → B → ℂ) (p : P) : Prop := IsFramem cs χ m g (x p) ∧ ∀ᶠ p' in 𝓝 p, g (vc cs (x p').1) = q p'

/-- `x` is a flat lift of `q` over the open set `S` (for `q = Qb χ` this is `LiftOn`) -/
def LO (m : ℕ) (q : P → B → ℂ) (S : Set P) (x : P → Reg cs) : Prop := ContinuousOn x S ∧ ∀ p ∈ S, ∃ g, Fr1 cs χ m q x g p

open CLBASE (Sp rv_cont)

/-- `x` and `x'` share a frame at `p` -/
def Sh (m : ℕ) (q : P → B → ℂ) (x x' : P → Reg cs) (p : P) : Prop := x p = x' p ∧ ∃ g, Fr1 cs χ m q x g p ∧ ∀ᶠ p' in 𝓝 p, g (vc cs (x' p').1) = q p'

variable {cs χ}

variable {m : ℕ} {q : P → B → ℂ} {S S' : Set P} {x x' : P → Reg cs} {g g' : (B → ℂ) → B → ℂ} {p : P}

/-- the coefficients of a combination of a frame are unique -/
theorem frame_uniq {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFramem cs χ m g e) {c d : B → ℂ} (hcd : ∀ᶠ z in 𝓝 (vc cs e.1), ∑ i, c i * g z i = ∑ i, d i * g z i) : c = d := by
  obtain ⟨E, hE⟩ := h.2
  have h1 : ∀ c : B → ℂ, ∀ w, fderiv ℂ (fun z => ∑ i, c i * g z i) (vc cs e.1) w = ∑ i, c i * E w i := fun c w => by
    have h2 : HasFDerivAt (fun z => ∑ i, c i * g z i) (∑ i, c i • fderiv ℂ (fun z => g z i) (vc cs e.1)) (vc cs e.1) :=
      HasFDerivAt.fun_sum fun i _ => (h.1 i).1.differentiableAt.hasFDerivAt.const_mul (c i)
    rw [h2.fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.smul_apply, smul_eq_mul, ← fd_coord (fun i => (h.1 i).1.differentiableAt) w i, ← hE]; rfl
  funext j
  have h3 := h1 c (E.symm (Pi.single j 1))
  have hcd' : (fun z => ∑ i, c i * g z i) =ᶠ[𝓝 (vc cs e.1)] fun z => ∑ i, d i * g z i := hcd
  rw [hcd'.fderiv_eq, h1 d, ContinuousLinearEquiv.apply_symm_apply] at h3
  simpa [Pi.single_apply] using h3.symm

/-- `q` is a real frame at `e`: a frame, and `R e` is its real span -/
def RF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (q : (B → ℂ) → B → ℂ) (e : Reg cs) : Prop :=
  IsFramem cs χ m q e ∧ ∀ f, f ∈ R e ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * q z i

theorem rf_near {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealFormm cs χ m R) (e : Reg cs) : ∃ q, ∀ᶠ e' in 𝓝 e, RF cs χ m R q e' := by
  obtain ⟨q, h1, h2⟩ := hR.1 e
  exact ⟨q, (frame_ev h1).and h2⟩

/-- (L1) two frames at one point are equal near the point -/
theorem fr_uniq (hM : IsIrreducible M) (hx : ContinuousAt x p) (hs : Sp q p) (h : Fr1 cs χ m q x g p) (h' : Fr1 cs χ m q x g' p) : g =ᶠ[𝓝 (vc cs (x p).1)] g' := by
  obtain ⟨g₀, h0⟩ := (flatWm cs χ m hM).2 (vc cs (x p).1) ((CLJOIN.prodF_reg cs _).2 (x p).2)
  obtain ⟨-, -, -, h1⟩ := h0.self_of_nhds
  obtain ⟨T, hT⟩ := (h1 g).1 ((frW_iffm cs χ m _ g).2 h.1)
  obtain ⟨T', hT'⟩ := (h1 g').1 ((frW_iffm cs χ m _ g').2 h'.1)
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

theorem fr_near (hx : ContinuousAt x p) (h : Fr1 cs χ m q x g p) : ∀ᶠ p' in 𝓝 p, Fr1 cs χ m q x g p' :=
  (hx.eventually (frame_ev h.1)).and (eventually_eventually_nhds.2 h.2)

/-- a frame is one to one near its point -/
theorem fr_inj {e : Reg cs} (h : IsFramem cs χ m g e) : ∃ N ∈ 𝓝 e, ∀ a ∈ N, ∀ b ∈ N, g (vc cs a.1) = g (vc cs b.1) → a = b := by
  obtain ⟨H, h1, h2⟩ := frame_inv h
  refine ⟨{e' | rv cs e' ∈ H.source}, ev_iff.2 (H.open_source.mem_nhds h1), fun a ha b hb hab => ?_⟩
  exact rv_emb.injective (H.injOn ha hb (by rw [h2, h2]; exact hab))

theorem sh_eq (hx : ContinuousAt x p) (hx' : ContinuousAt x' p) (h : Sh cs χ m q x x' p) : ∀ᶠ p' in 𝓝 p, x p' = x' p' := by
  obtain ⟨h0, g, h1, h2⟩ := h
  obtain ⟨N, hN, hi⟩ := fr_inj h1.1
  filter_upwards [hx.eventually hN, hx'.eventually (by rw [← h0]; exact hN), h1.2, h2] with p' a b c d
  exact hi _ a _ b (c.trans d.symm)

theorem eq_sh (h : Fr1 cs χ m q x g p) (he : ∀ᶠ p' in 𝓝 p, x p' = x' p') : Sh cs χ m q x x' p :=
  ⟨he.self_of_nhds, g, h, by filter_upwards [h.2, he] with p' a b; rw [← b]; exact a⟩

/-- (L3) sharing from a subfamily -/
theorem sh_sub (hM : IsIrreducible M) {f : Z → P} {z : Z} (hf : ContinuousAt f z) (hx : ContinuousAt x (f z)) (hx' : ContinuousAt x' (f z)) (hs : Sp (q ∘ f) z)
    (h : Fr1 cs χ m q x g (f z)) (h' : Fr1 cs χ m q x' g' (f z)) (he : ∀ᶠ z' in 𝓝 z, x (f z') = x' (f z')) : Sh cs χ m q x x' (f z) := by
  have h0 : x (f z) = x' (f z) := he.self_of_nhds
  have h1 : Fr1 cs χ m (q ∘ f) (x ∘ f) g z := ⟨h.1, hf.eventually h.2⟩
  have h2 : Fr1 cs χ m (q ∘ f) (x ∘ f) g' z := ⟨by show IsFramem cs χ m g' (x (f z)); rw [h0]; exact h'.1, by
    filter_upwards [hf.eventually h'.2, he] with z' a b
    show g' (vc cs (x (f z')).1) = _; rw [b]; exact a⟩
  have h3 : g =ᶠ[𝓝 (vc cs (x (f z)).1)] g' := fr_uniq (x := x ∘ f) (q := q ∘ f) (p := z) hM (ContinuousAt.comp (g := x) (f := f) hx hf) hs h1 h2
  rw [h0] at h3
  refine ⟨h0, g, h, ?_⟩
  filter_upwards [h'.2, (rv_cont hx').eventually h3] with p' a b
  exact b.trans a

theorem LO.at (h : LO cs χ m q S x) (hS : IsOpen S) (hp : p ∈ S) : ContinuousAt x p := h.1.continuousAt (hS.mem_nhds hp)

theorem LO.mono (h : LO cs χ m q S x) (hS : S' ⊆ S) : LO cs χ m q S' x := ⟨h.1.mono hS, fun p hp => h.2 p (hS hp)⟩

theorem LO.congr (h : LO cs χ m q S x) (hS : IsOpen S) (he : ∀ p ∈ S, x p = x' p) : LO cs χ m q S x' :=
  ⟨h.1.congr fun p hp => (he p hp).symm, fun p hp => by
    obtain ⟨g, h1, h2⟩ := h.2 p hp
    refine ⟨g, by rw [← he p hp]; exact h1, ?_⟩
    filter_upwards [h2, hS.mem_nhds hp] with p' a b
    rw [← he p' b]; exact a⟩

theorem LO.comp (h : LO cs χ m q S x) (hS : IsOpen S) {T : Set Z} (hT : IsOpen T) {f : Z → P} (hf : ContinuousOn f T) (hm : MapsTo f T S) : LO cs χ m (q ∘ f) T (x ∘ f) :=
  ⟨h.1.comp hf hm, fun z hz => by
    obtain ⟨g, h1, h2⟩ := h.2 (f z) (hm hz)
    exact ⟨g, h1, (hf.continuousAt (hT.mem_nhds hz)).eventually h2⟩⟩

theorem LO.sub (hM : IsIrreducible M) (hS : IsOpen S) (hS' : IsOpen S') (h : LO cs χ m q S x) (h' : LO cs χ m q S' x') {f : Z → P} {z : Z} (hf : ContinuousAt f z) (hp : f z ∈ S) (hp' : f z ∈ S') (hs : Sp (q ∘ f) z)
    (he : ∀ᶠ z' in 𝓝 z, x (f z') = x' (f z')) : Sh cs χ m q x x' (f z) := by
  obtain ⟨g, hg⟩ := h.2 _ hp
  obtain ⟨g', hg'⟩ := h'.2 _ hp'
  exact sh_sub hM hf (h.at hS hp) (h'.at hS' hp') hs hg hg' he

/-- (L2) uniqueness -/
theorem LO.uniq (hM : IsIrreducible M) (hS : IsOpen S) (hc : IsPreconnected S) (hs : ∀ p ∈ S, Sp q p) (h : LO cs χ m q S x) (h' : LO cs χ m q S x') (hp : p ∈ S) (h0 : Sh cs χ m q x x' p) : ∀ p' ∈ S, x p' = x' p' := by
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
    obtain ⟨g₀, k0⟩ := (flatWm cs χ m hM).2 (vc cs (x a).1) ((CLJOIN.prodF_reg cs _).2 (x a).2)
    obtain ⟨-, -, -, k1⟩ := k0.self_of_nhds
    obtain ⟨T, hT⟩ := (k1 g).1 ((frW_iffm cs χ m _ g).2 hg.1)
    obtain ⟨T', hT'⟩ := (k1 g').1 ((frW_iffm cs χ m _ g').2 (by rw [e0]; exact hg'.1))
    have h2 : ∀ᶠ b in 𝓝 a, (g =ᶠ[𝓝 (vc cs (x b).1)] fun w => T (g₀ w)) ∧ (g' =ᶠ[𝓝 (vc cs (x b).1)] fun w => T' (g₀ w)) :=
      ((rv_cont c).eventually (eventually_eventually_nhds.2 hT)).and ((rv_cont c).eventually (eventually_eventually_nhds.2 hT'))
    obtain ⟨b, hbU, hbS, hb1, hb2, hb3, hb4⟩ := (hfr.and_eventually ((show ∀ᶠ b in 𝓝 a, b ∈ S from hS.eventually_mem haS).and ((fr_near c hg).and ((fr_near c' hg').and h2)))).exists
    have k2 : Fr1 cs χ m q x g' b := ⟨by rw [show x b = x' b from hbU.self_of_nhds]; exact hb2.1, by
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
theorem glue_open {ι : Type*} (e₀ : Reg cs) (O : ι → Set P) (y : ι → P → Reg cs) (hO : ∀ i, IsOpen (O i)) (h : ∀ i, LO cs χ m q (O i) (y i)) (hc : ∀ i j p, p ∈ O i → p ∈ O j → y i p = y j p) :
    ∃ X, LO cs χ m q (⋃ i, O i) X ∧ ∀ i, ∀ p ∈ O i, X p = y i p := by
  classical
  let X : P → Reg cs := fun p => if hp : ∃ i, p ∈ O i then y hp.choose p else e₀
  have hX : ∀ i, ∀ p ∈ O i, X p = y i p := fun i p hp => by
    have h1 : ∃ i, p ∈ O i := ⟨i, hp⟩
    show dite _ _ _ = _
    rw [dite_eq_left h1]
    exact hc _ _ p h1.choose_spec hp
  have h2 : ∀ i, LO cs χ m q (O i) X := fun i => (h i).congr (hO i) fun p hp => (hX i p hp).symm
  refine ⟨X, ⟨fun p hp => ?_, fun p hp => ?_⟩, hX⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact ((h2 i).at (hO i) hi).continuousWithinAt
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact (h2 i).2 p hi

/-- gluing of two lifts -/
theorem glue_two (e₀ : Reg cs) (hS : IsOpen S) (hS' : IsOpen S') (h : LO cs χ m q S x) (h' : LO cs χ m q S' x') (hc : ∀ p ∈ S, p ∈ S' → x p = x' p) :
    ∃ X, LO cs χ m q (S ∪ S') X ∧ (∀ p ∈ S, X p = x p) ∧ ∀ p ∈ S', X p = x' p := by
  obtain ⟨X, h1, h2⟩ := glue_open (cs := cs) (χ := χ) (m := m) (q := q) e₀ (fun b : Bool => cond b S S') (fun b => cond b x x') (fun b => by cases b; exacts [hS', hS]) (fun b => by cases b; exacts [h', h])
    (fun i j p hi hj => by
      cases i <;> cases j
      · rfl
      · exact (hc p hj hi).symm
      · exact hc p hi hj
      · rfl)
  refine ⟨X, h1.mono fun p hp => mem_iUnion.2 ?_, fun p hp => h2 true p hp, fun p hp => h2 false p hp⟩
  rcases hp with hp | hp
  exacts [⟨true, hp⟩, ⟨false, hp⟩]

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem r_congr (hR : IsRealFormm cs χ m R) {e : Reg cs} {f f' : (B → ℂ) → ℂ} (hf : f ∈ R e) (h : f =ᶠ[𝓝 (vc cs e.1)] f') : f' ∈ R e := by
  obtain ⟨q, hq⟩ := rf_near hR e
  obtain ⟨c, hc⟩ := (hq.self_of_nhds.2 f).1 hf
  exact (hq.self_of_nhds.2 f').2 ⟨c, by filter_upwards [h, hc] with z a b; rw [← a, b]⟩

theorem r_near (hR : IsRealFormm cs χ m R) {e : Reg cs} {f : (B → ℂ) → ℂ} (hf : f ∈ R e) : ∀ᶠ e' in 𝓝 e, f ∈ R e' := by
  obtain ⟨q, hq⟩ := rf_near hR e
  obtain ⟨c, hc⟩ := (hq.self_of_nhds.2 f).1 hf
  filter_upwards [hq, ev_iff.2 (eventually_eventually_nhds.2 hc)] with e' a b
  exact (a.2 f).2 ⟨c, b⟩

/-- `x` has a real frame at `p` -/
def RFr (R : Reg cs → Set ((B → ℂ) → ℂ)) (q : P → B → ℂ) (x : P → Reg cs) (p : P) : Prop := ∃ g, Fr1 cs χ m q x g p ∧ ∀ i, (fun z => g z i) ∈ R (x p)

theorem rfr_near (hR : IsRealFormm cs χ m R) (hx : ContinuousAt x p) (h : RFr (χ := χ) (m := m) R q x p) : ∀ᶠ p' in 𝓝 p, RFr (χ := χ) (m := m) R q x p' := by
  obtain ⟨g, h1, h2⟩ := h
  filter_upwards [fr_near hx h1, eventually_all.2 fun i => hx.eventually (r_near hR (h2 i))] with p' a b
  exact ⟨g, a, b⟩

theorem real_back (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {e : Reg cs} (hg : IsFramem cs χ m g e) : ∀ᶠ e' in 𝓝 e, (∀ i, (fun z => g z i) ∈ R e') → ∀ i, (fun z => g z i) ∈ R e := by
  obtain ⟨q₀, hq⟩ := rf_near hR e
  obtain ⟨g₀, k0⟩ := (flatWm cs χ m hM).2 (vc cs e.1) ((CLJOIN.prodF_reg cs _).2 e.2)
  obtain ⟨-, -, -, k1⟩ := k0.self_of_nhds
  obtain ⟨T, hT⟩ := (k1 g).1 ((frW_iffm cs χ m _ g).2 hg)
  obtain ⟨T₀, hT₀⟩ := (k1 q₀).1 ((frW_iffm cs χ m _ q₀).2 hq.self_of_nhds.1)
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
theorem real_prop (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) (hS : IsOpen S) (hc : IsPreconnected S) (hs : ∀ p ∈ S, Sp q p) (h : LO cs χ m q S x) (hp : p ∈ S) (h0 : RFr (χ := χ) (m := m) R q x p) : ∀ p' ∈ S, RFr (χ := χ) (m := m) R q x p' := by
  let U : Set P := {p | ∀ᶠ p' in 𝓝 p, RFr (χ := χ) (m := m) R q x p'}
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
noncomputable def nf (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (q : P → B → ℂ) (x : P → Reg cs) (p : P) : (B → ℂ) →L[ℂ] (B → ℂ) := if h : ∃ g, Fr1 cs χ m q x g p then fderiv ℂ h.choose (vc cs (x p).1) else 0

theorem nf_eq (hM : IsIrreducible M) (hx : ContinuousAt x p) (hs : Sp q p) (h : Fr1 cs χ m q x g p) : nf cs χ m q x p = fderiv ℂ g (vc cs (x p).1) := by
  have h1 : ∃ g, Fr1 cs χ m q x g p := ⟨g, h⟩
  unfold nf
  rw [dite_eq_left h1]
  exact (fr_uniq hM hx hs h1.choose_spec h).fderiv_eq

theorem LO.rl (hM : IsIrreducible M) (hS : IsOpen S) (hs : ∀ p ∈ S, Sp q p) (h : LO cs χ m q S x) {T : Set Z} {f : Z → P} (hf : ContinuousOn f T) (hm : MapsTo f T S) :
    IsRLiftm cs χ m (fun z => q (f z)) T (fun z => x (f z)) (fun z => nf cs χ m q x (f z)) := fun z hz => by
  obtain ⟨g, hg⟩ := h.2 (f z) (hm hz)
  have c := h.at hS (hm hz)
  have hf' : Tendsto f (𝓝[T] z) (𝓝 (f z)) := hf z hz
  refine ⟨ContinuousAt.comp_continuousWithinAt (f := f) (g := x) c (hf z hz), g, hg.1, ?_⟩
  have hSn : ∀ᶠ b in 𝓝 (f z), b ∈ S := hS.eventually_mem (hm hz)
  filter_upwards [hf'.eventually (hg.2.and ((fr_near c hg).and hSn))] with z' ⟨a1, a2, a3⟩
  exact ⟨a1, (nf_eq hM (h.at hS a3) (hs _ a3) a2).symm⟩

/-- equal values and equal derivatives of the frames: a shared frame -/
theorem sh_of_nf (hM : IsIrreducible M) (hx : ContinuousAt x p) (hx' : ContinuousAt x' p) (hs : Sp q p) (h : Fr1 cs χ m q x g p) (h' : Fr1 cs χ m q x' g' p) (h0 : x p = x' p) (h1 : nf cs χ m q x p = nf cs χ m q x' p) : Sh cs χ m q x x' p := by
  rw [nf_eq hM hx hs h, nf_eq hM hx' hs h', ← h0] at h1
  obtain ⟨g₀, k0⟩ := (flatWm cs χ m hM).2 (vc cs (x p).1) ((CLJOIN.prodF_reg cs _).2 (x p).2)
  obtain ⟨-, d1, d2, k1⟩ := k0.self_of_nhds
  obtain ⟨T, hT⟩ := (k1 g).1 ((frW_iffm cs χ m _ g).2 h.1)
  obtain ⟨T', hT'⟩ := (k1 g').1 ((frW_iffm cs χ m _ g').2 (by rw [h0]; exact h'.1))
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
theorem nf_congr (hM : IsIrreducible M) (hx : ContinuousAt x p) (hx' : ContinuousAt x' p) (hs : Sp q p) (h : Sh cs χ m q x x' p) : nf cs χ m q x p = nf cs χ m q x' p := by
  obtain ⟨h0, g, h1, h2⟩ := h
  have h3 : Fr1 cs χ m q x' g p := ⟨by rw [← h0]; exact h1.1, h2⟩
  rw [nf_eq hM hx hs h1, nf_eq hM hx' hs h3, h0]

end G

section F

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {P : Type*} [TopologicalSpace P] {q : P → B → ℂ} {x : P → Reg cs} {p : P} {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- `n` elements of a real form that are independent over the reals are a frame -/
theorem frame_of_indep (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {e : Reg cs} {g : (B → ℂ) → B → ℂ} (hg : ∀ i, (fun z => g z i) ∈ R e)
    (hi : ∀ c : B → ℝ, (∀ᶠ z in 𝓝 (vc cs e.1), ∑ i, (c i : ℂ) * g z i = 0) → c = 0) : IsFramem cs χ m g e := by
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
  obtain ⟨g₀, k0⟩ := (flatWm cs χ m hM).2 (vc cs e.1) ((CLJOIN.prodF_reg cs _).2 e.2)
  obtain ⟨-, -, -, k1⟩ := k0.self_of_nhds
  obtain ⟨T, hT⟩ := (k1 q).1 ((frW_iffm cs χ m _ q).2 hq.1)
  refine (frW_iffm cs χ m e g).1 ((k1 g).2 ⟨T.trans L, ?_⟩)
  filter_upwards [hC, hT] with z a b
  rw [a, b]; rfl

theorem frame_indep {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : IsFramem cs χ m g e) {c : B → ℝ} (hc : ∀ᶠ z in 𝓝 (vc cs e.1), ∑ i, (c i : ℂ) * g z i = 0) : c = 0 := by
  have h1 : (fun i => (c i : ℂ)) = 0 := frame_uniq h (hc.mono fun z hz => by rw [hz]; simp)
  funext i
  exact Complex.ofReal_eq_zero.1 (congrFun h1 i)

/-- one step of the flow -/
theorem flow1 (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : Continuous fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2) (hm : Moves cs R Φ (fun a => NormedSpace.exp (gl a)))
    (hx : ContinuousAt x p) (h : RFr (χ := χ) (m := m) R q x p) {a : P → ℂ × ℂ} (ha : ContinuousAt a p) :
    ContinuousAt (fun p => Φ (a p) (x p)) p ∧ RFr (χ := χ) (m := m) R (fun p i => NormedSpace.exp (gl (a p)) (q p i)) (fun p => Φ (a p) (x p)) p := by
  obtain ⟨g, ⟨hg1, hg2⟩, hg3⟩ := h
  have c1 : ContinuousAt (fun p => ((a p, x p) : (ℂ × ℂ) × Reg cs)) p := ha.prodMk hx
  refine ⟨ContinuousAt.comp (g := fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2) (f := fun p => (a p, x p)) hΦ.continuousAt c1, ?_⟩
  choose f hfR hf using fun i => hm (a p) (x p) (fun z => g z i) (hg3 i)
  have hfr : IsFramem cs χ m (fun z i => f i z) (Φ (a p) (x p)) := by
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

theorem RFr.congr {q' : P → B → ℂ} (h : RFr (χ := χ) (m := m) R q x p) (he : ∀ᶠ p' in 𝓝 p, q p' = q' p') : RFr (χ := χ) (m := m) R q' x p := by
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨g, ⟨h1, by filter_upwards [h2, he] with p' a b; rw [a, b]⟩, h3⟩

/-- **(L6)** the flow moves a lift with real frames to a lift with real frames, with the matrix `v ↦ Re v + μ Im v` -/
theorem flow2 (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : Continuous fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2) (hm : Moves cs R Φ (fun a => NormedSpace.exp (gl a)))
    (hx : ContinuousAt x p) (h : RFr (χ := χ) (m := m) R q x p) {μ : P → ℂ} (hc : ContinuousAt μ p) (h0 : 0 < (μ p).im) :
    ContinuousAt (fun p => fl Φ (μ p) (x p)) p ∧ RFr (χ := χ) (m := m) R (fun p i => Mm (μ p) (q p i)) (fun p => fl Φ (μ p) (x p)) p := by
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

end JOINM
