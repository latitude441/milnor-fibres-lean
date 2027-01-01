/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.LocalClasses
public import Library.MilnorTools.SpringerEigen
public import Library.MilnorSteps.FixedPlanes
public import MilnorFibres.ShortProofs.InvariantForms

@[expose] public section

/-!
# Propositions 7.10 and 7.11: two free summands and the condition of Lemma 7.2

HAND PROOF

**Notation.** `H` is a closed subgroup of `G = W × μ_D` with fixed space `E = E_H` of dimension `s ≥ 3`, `Γ = N_G(H)/H`, `X_E` and `Y_E` are the fixed sets of `H` in the parking complex and in `{f = 1}`.

**Proposition 7.10.** Let `m ≥ 2`. If the `ℤΓ`-module `H_{s-1}(Y_E; ℤ)` has a direct summand isomorphic to `(ℤΓ)²`, then the condition of Lemma 7.2 holds for `H`.

*Proof.* Let a `Γ`-map be given on the points of `X_E` with a nontrivial stabiliser in `Γ`, as in Lemma 7.2. Let `1 ≠ K ≤ Γ`, let `J₀` be its preimage in `N_G(H)`, and let `J` be the largest subgroup with the fixed space of `J₀`. Then `J` is closed,
and it is one of the subgroups of Lemma 7.2. The fixed sets of `J` and `J₀` in `{f = 1}` are equal. The fixed sets in the complex are both wedges of spheres of the same dimension, and the inclusion is a homotopy equivalence.
So the given map is a homotopy equivalence on the fixed sets of each `K ≠ 1` (`stp_of_stok`). Now extend the map over the free cells, which have dimension at most `s - 1`. By the gluing lemma it is a homotopy equivalence on the points with a nontrivial
stabiliser. After free orbits of `(s-1)`-spheres are attached it is onto on `H_{s-1}`, and the kernel is stably free. Lemma 7.9 changes the map on the free `(s-1)`-cells such that it is an isomorphism on `H_{s-1}`. Both spaces are simply connected
and have no other reduced homology, so the new map is a homotopy equivalence.

**Proposition 7.11.** Let `m ≥ 2`, and let `f` be a good form. Let `F` be a `Γ`-invariant form on `E` of degree `D` and `x ∈ E` a point with `f(x) ≠ 0` such that only the scalars in `Γ` preserve the line `ℂx`, and let `F` have an `A₃` point at `x`.
Then the `ℤΓ`-module `H_{s-1}(Y_E; ℤ)` has a direct summand isomorphic to `(ℤΓ)²`.

*Proof.* Let `ℓ` be the linear form on `E` that is `1` at `x` and `0` on the complement `T`, and write `y = ℓ(y)(x + w(y))` with `w(y) ∈ T` for `y` near `x`. Then `F(y) = ℓ(y)^D F(x + w(y))`. With the roots `ℓ^(D/4)` and `ℓ^(D/2)` as factors, the
coordinates of `T` become functions near `x` in `E` with `F = z_1⁴ + z_2² + ⋯`. Their differentials at `x` are `0` on `x` and linearly independent (`a3_near`). For small `t ≠ 0` the space `{F + t f = 1}` is `Γ`-diffeomorphic to `Y_E`. Near the line
`ℂx` it is `{(z, l) : l^D (c(z_1) + z_2² + ⋯) = 1}` with a polynomial `c` of degree `4` with four different roots. Two spheres and two closed submanifolds over neighbouring intervals between the roots have intersection numbers with a triangular matrix
that has units on the diagonal. The translates by the other elements of `Γ` are disjoint. So `H_{s-1}(Y_E; ℤ)` has a surjection to `(ℤΓ)²`, which splits.

FIDELITY STATEMENT

**The Lean statements and the text.**
* `V_ℂ` is a finite-dimensional complex inner product space `E` with a unitary action of `G`, and `IsVC L` says that `L` identifies it with the complex reflection representation, where `μ_D` acts by scalars. `EH E H` is the fixed space, `dm E H` its
  dimension, `Closed E H` says that each larger subgroup has a smaller fixed space, and `Nq H = N_G(H)/H`.
* `Xc A` is the parking complex with the action `A` of `G`, and `Lv f = {f = 1}`. A good form is a homogeneous polynomial of degree `D = mh + 2` (`PolF`) that is `G`-invariant (`Iv`) and has no critical point except `0`.
* `StP` is the condition of Lemma 7.2 in the words of the text: it is about the closed subgroups `J > H` that have the fixed space of a subgroup of `N_G(H)`.
* `KY f H` is the reduced cellular homology `H_{s-1}(Y_E; ℤ)` as a module over `ℤ[N_G(H)/H]`, and `TwoFree` says that it is the direct sum of two submodules, of which one is free of rank `2`.
* In `local_summand` the hypothesis `s ≥ 3` is a part of `A3Point`, because `dim T = s - 1 ≥ 2`. "The line is free" is: an element of `Γ` that maps `x` to a multiple of `x` is a scalar on `E`.
* `a3_near` needs only that `F` is homogeneous.

READER VERDICTS

* `high_stage` (Proposition 7.10)
  AI reader verdict: SAME as the printed Proposition 7.10: the two free summands are the printed hypothesis, and the conclusion is the condition of 7.2 for H; the generator acts by the inverse rotation on both sides, which is the printed action after k -> -k. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `local_summand` (Proposition 7.11)
  AI reader verdict: STRONGER than the printed Proposition 7.11: all printed hypotheses and the printed conclusion; it also allows m = 0, 1 and reducible W; s >= 3 comes from the A_3 point. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
noncomputable section
namespace MilnorFibres.HighStages
open N3REC N3CANC Fr1G3 N3RATL Fr1Q Fr1M Z3Stage Z3Planes Topology Set N3LAT
open scoped ContinuousMap MonoidAlgebra
open SingularPoints (A3Point)

section stage
variable {G : Type} [Group G] [Finite G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E] [UA G E]
  {X : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]

/-- the largest subgroup with the same fixed space -/
def clo (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E] [UA G E] (J : Subgroup G) : Subgroup G := ⨅ y : EH E J, MulAction.stabilizer G (y : E)

omit [Finite G] [FiniteDimensional ℂ E] in
theorem mem_clo {J : Subgroup G} {g : G} : g ∈ clo E J ↔ ∀ y ∈ EH E J, g • y = y := by
  simp only [clo, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff, Subtype.forall]

/-- the condition of Lemma 7.2 follows from the same condition for the action of `N_G(H)/H` on the fixed sets, in which the given map is a homotopy equivalence on the fixed sets of all nontrivial subgroups of `N_G(H)/H` -/
theorem stp_of_stok {c : NCW G X} {b : ℕ → ℕ} (R : RecD c (dm E) b) {H : Subgroup G} {D : ℕ} {f : E → ℂ} [Iv G f] (hf : IsF D f) (hD : 1 ≤ D)
    (hs : StOK (Fx H X) (Fx H (Lv f)) (⊥ : Subgroup (Nq H))) : StP E X (Lv f) H := by
  classical
  intro g cg eg hg
  have mk_iff : ∀ x : Fx H X, x ∈ Sg (⊥ : Subgroup (Nq H)) (Fx H X) ↔ Mk (N := Nq H) x := fun x => by
    change (⊥ : Subgroup (Nq H)) < MulAction.stabilizer (Nq H) x ↔ _
    rw [bot_lt_iff_ne_bot, Subgroup.ne_bot_iff_exists_ne_one]
    exact ⟨fun ⟨n, hn⟩ => ⟨n.1, fun h => hn (Subtype.ext h), n.2⟩, fun ⟨n, hn, h⟩ => ⟨⟨n, h⟩, fun e => hn (congrArg Subtype.val e)⟩⟩
  have key : ∀ K : Subgroup (Nq H), ⊥ < K → HE g (Fx K (Fx H X)) (Fx K (Fx H (Lv f))) := fun K hK => by
    have hK' : K ≠ ⊥ := hK.ne'
    set J0 := ovr H K with hJ0
    have h0 : H < J0 := ovr_lt H hK'
    set J := clo E J0 with hJ
    have j1 : J0 ≤ J := fun k hk => mem_clo.2 fun y hy => hy k hk
    have j2 : EH E J = EH E J0 := le_antisymm (fun y hy k hk => hy k (j1 hk)) fun y hy k hk => mem_clo.1 hk y hy
    have j3 : Closed E J := (closed_iff J).2 fun k hk => mem_clo.2 fun y hy => hk y (by rw [j2]; exact hy)
    have j4 : Gen E H J := ⟨J0, h0.le, fun k hk => by obtain ⟨u, -, rfl⟩ := hk; exact u.2, j1, j2⟩
    -- the fixed sets of `K` are the fixed sets of `J₀`
    have sX : ∀ x : Fx H X, x ∈ Fx K (Fx H X) ↔ x.1 ∈ Fx J0 X := fun x => ⟨fun h => (fxq H X hK' ⟨x, h⟩).2, fun h => ((fxq H X hK').symm ⟨x.1, h⟩).2⟩
    have sY : ∀ y : Fx H (Lv f), y ∈ Fx K (Fx H (Lv f)) ↔ y.1 ∈ Fx J (Lv f) := fun y => by
      have h1 : y ∈ Fx K (Fx H (Lv f)) ↔ y.1 ∈ Fx J0 (Lv f) := ⟨fun h => (fxq H (Lv f) hK' ⟨y, h⟩).2, fun h => ((fxq H (Lv f) hK').symm ⟨y.1, h⟩).2⟩
      rw [h1]
      refine ⟨fun h k hk => Subtype.ext (mem_clo.1 hk y.1.1 fun l hl => congrArg Subtype.val (h l hl)), fun h k hk => h k (j1 hk)⟩
    have hKM : ∀ x ∈ Fx K (Fx H X), Mk (N := Nq H) x := fun x hx => by
      obtain ⟨n, hn⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hK'
      exact ⟨n.1, fun h => hn (Subtype.ext h), hx n.1 n.2⟩
    obtain ⟨e, he⟩ := hg J (h0.trans_le j1) j3 j4
    have mapsTo : ∀ x ∈ Fx K (Fx H X), g x ∈ Fx K (Fx H (Lv f)) := fun x hx n hn => by rw [← eg n x (hKM x hx), hx n hn]
    let G0 : C(Fx K (Fx H X), Fx K (Fx H (Lv f))) := ⟨fun x => ⟨g x.1, mapsTo x.1 x.2⟩, (cg.comp_continuous continuous_subtype_val fun x => hKM x.1 x.2).subtype_mk _⟩
    let tY : {y : Fx H (Lv f) | y.1 ∈ Fx J (Lv f)} ≃ₜ Fx K (Fx H (Lv f)) := Homeomorph.setCongr (Set.ext fun y => (sY y).symm)
    -- the inclusion of the fixed set of `J` is a homotopy equivalence
    have inc : ∃ i : {x : Fx H X | x.1 ∈ Fx J X} ≃ₕ Fx K (Fx H X), ∀ x, (i.toFun x : Fx H X) = x := by
      rcases Nat.eq_zero_or_pos (dm E J0) with hz | hz
      · have e0 : Fx J0 X = ∅ := R.emp hz
        have a1 : IsEmpty {x : Fx H X | x.1 ∈ Fx J X} := ⟨fun x => by have : x.1.1 ∈ Fx J0 X := fun k hk => x.2 k (j1 hk); rw [e0] at this; exact this⟩
        have a2 : IsEmpty (Fx K (Fx H X)) := ⟨fun x => by have := (sX x.1).1 x.2; rw [e0] at this; exact this⟩
        exact ⟨(⟨Equiv.equivOfIsEmpty _ _, continuous_iff_continuousAt.2 fun x => a1.elim x, continuous_iff_continuousAt.2 fun x => a2.elim x⟩ : {x : Fx H X | x.1 ∈ Fx J X} ≃ₜ Fx K (Fx H X)).toHomotopyEquiv, fun x => a1.elim x⟩
      · obtain ⟨i, hi⟩ := R.incl j1 (show dm E J = dm E J0 by change Module.finrank ℂ (EH E J) = _; rw [j2]) hz
        refine ⟨((fxJh (X := X) (h0.trans_le j1).le).symm.toHomotopyEquiv.trans i).trans (fxq H X hK').symm.toHomotopyEquiv, fun x => Subtype.ext ?_⟩
        exact hi ((fxJh (X := X) (h0.trans_le j1).le).symm x)
    obtain ⟨i, hi⟩ := inc
    obtain ⟨e', he'⟩ := heq_right i G0 (e.trans tY.toHomotopyEquiv) (ContinuousMap.ext fun x => Subtype.ext (by
      change (e.toFun x : Fx H (Lv f)) = g (i.toFun x).1
      rw [he, hi]))
    exact ⟨e', fun x => by rw [he']; rfl⟩
  obtain ⟨F, F1, F2, e, he⟩ := hs g (cg.mono fun x hx => (mk_iff x).1 hx) (fun n _ x hx => eg n x ((mk_iff x).1 hx)) key
  have top : ∀ x : Fx H X, x ∈ Fx (⊥ : Subgroup (Nq H)) (Fx H X) := fun x n hn => by rw [Subgroup.mem_bot.1 hn, one_smul]
  have topY : ∀ x : Fx H (Lv f), x ∈ Fx (⊥ : Subgroup (Nq H)) (Fx H (Lv f)) := fun x n hn => by rw [Subgroup.mem_bot.1 hn, one_smul]
  let uX : Fx H X ≃ₜ Fx (⊥ : Subgroup (Nq H)) (Fx H X) := (Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (Set.eq_univ_of_forall top).symm)
  let uY : Fx (⊥ : Subgroup (Nq H)) (Fx H (Lv f)) ≃ₜ Fx H (Lv f) := (Homeomorph.setCongr (Set.eq_univ_of_forall topY)).trans (Homeomorph.Set.univ _)
  let e' : Fx H X ≃ₕ Fx H (Lv f) := (uX.toHomotopyEquiv.trans e).trans uY.toHomotopyEquiv
  have hF : ∀ x, e'.toFun x = F x := fun x => he (uX x)
  refine ⟨e'.toFun, fun n x => ?_, fun x hx => by rw [hF]; exact F2 x ((mk_iff x).2 hx), e', rfl⟩
  rw [hF, hF]
  exact F1 n (by rw [Subgroup.mem_normalizer_iff]; intro h; simp [Subgroup.mem_bot]) x (top x)
end stage

section local_form
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- for a homogeneous function the coordinates of a complement of the line extend to functions near `x` whose differentials vanish on the line -/
theorem a3_near {F : V → ℂ} {x : V} (hx : x ≠ 0) {D : ℕ} (hF : ∀ (c : ℂ) y, F (c • y) = c ^ D * F y) {T : Submodule ℂ V} (hT : IsCompl (ℂ ∙ x) T) (h : A3Point T F x) : PLUF.IsA3At F x := by
  obtain ⟨k, z, j, hk, hkT, hz, hli, hz4⟩ := h
  -- the projections
  let π : V →L[ℂ] T := LinearMap.toContinuousLinearMap (Submodule.projectionOnto T (ℂ ∙ x) hT.symm)
  obtain ⟨ℓ, hℓ1, hℓ⟩ : ∃ ℓ : V →L[ℂ] ℂ, ℓ x = 1 ∧ ∀ y, y = ℓ y • x + (π y : V) := by
    let p : V →ₗ[ℂ] (ℂ ∙ x) := Submodule.projectionOnto (ℂ ∙ x) T hT
    let q : (ℂ ∙ x) ≃ₗ[ℂ] ℂ := (LinearEquiv.toSpanNonzeroSingleton ℂ V x hx).symm
    have hq : ∀ u : (ℂ ∙ x), (u : V) = q u • x := fun u => by
      have h1 := (LinearEquiv.toSpanNonzeroSingleton ℂ V x hx).apply_symm_apply u
      exact (congrArg Subtype.val h1).symm
    refine ⟨LinearMap.toContinuousLinearMap (q.toLinearMap.comp p), ?_, fun y => ?_⟩
    · have h1 : p x = ⟨x, Submodule.mem_span_singleton_self x⟩ := Submodule.projectionOnto_apply_left hT ⟨x, Submodule.mem_span_singleton_self x⟩
      change q (p x) = 1
      rw [h1]
      have h2 := hq ⟨x, Submodule.mem_span_singleton_self x⟩
      have h3 : (1 : ℂ) • x = q ⟨x, Submodule.mem_span_singleton_self x⟩ • x := by rw [one_smul]; exact h2
      exact (smul_left_injective ℂ hx h3).symm
    · change y = q (p y) • x + _
      rw [← hq]
      exact (LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id hT) y).symm
  have hπx : π x = 0 := by
    have h1 := hℓ x
    rw [hℓ1, one_smul] at h1
    exact Subtype.ext (by simpa using h1.symm)
  let w : V → T := fun y => (ℓ y)⁻¹ • π y
  have hwx : w x = 0 := by simp [w, hπx]
  have hℓx : ℓ x ≠ 0 := by rw [hℓ1]; exact one_ne_zero
  have aℓ : AnalyticAt ℂ (fun y => ℓ y) x := ℓ.analyticAt x
  have aw : AnalyticAt ℂ w x := (aℓ.inv hℓx).smul (π.analyticAt x)
  have dw : HasFDerivAt w π x := by
    have h1 := (aℓ.inv hℓx).differentiableAt.hasFDerivAt.smul (π.hasFDerivAt (x := x))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hπx, hℓ1]
  -- the powers of `ℓ`
  let r : Fin k → ℂ := fun i => if i = j then D / 4 else D / 2
  let ex : ℂ → V → ℂ := fun s y => Complex.exp (s * Complex.log (ℓ y))
  have aex : ∀ s, AnalyticAt ℂ (ex s) x := fun s => (analyticAt_const.mul (aℓ.clog (by rw [hℓ1]; exact Complex.one_mem_slitPlane))).cexp
  have ex1 : ∀ s, ex s x = 1 := fun s => by simp [ex, hℓ1]
  have expow : ∀ (n : ℕ) (s : ℂ), n * s = D → ∀ y, ℓ y ≠ 0 → ex s y ^ n = ℓ y ^ D := fun n s h y hy => by
    simp only [ex]
    rw [← Complex.exp_nat_mul, ← mul_assoc, h, Complex.exp_nat_mul, Complex.exp_log hy]
  have ca : ∀ i, AnalyticAt ℂ (fun y => z i (w y)) x := fun i => AnalyticAt.comp (g := z i) (f := w) (by rw [hwx]; exact (hz i).1) aw
  have cd : ∀ i, HasFDerivAt (fun y => z i (w y)) ((fderiv ℂ (z i) 0).comp π) x := fun i =>
    HasFDerivAt.comp (g := z i) (f := w) x (by rw [hwx]; exact (hz i).1.differentiableAt.hasFDerivAt) dw
  have dz : ∀ i, HasFDerivAt (fun y => ex (r i) y * z i (w y)) ((fderiv ℂ (z i) 0).comp π) x := fun i => by
    refine ((aex (r i)).differentiableAt.hasFDerivAt.mul (cd i)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [ex1, hwx, (hz i).2]
  refine ⟨k, fun i y => ex (r i) y * z i (w y), j, hk, ?_, fun i => ⟨(aex _).mul (ca i), by simp [hwx, (hz i).2], ?_⟩, ?_, ?_⟩
  · have h1 := Submodule.finrank_add_eq_of_isCompl hT
    rw [finrank_span_singleton hx] at h1
    omega
  · rw [(dz i).fderiv]; simp [hπx]
  · have e : (fun i => fderiv ℂ (fun y => ex (r i) y * z i (w y)) x) = fun i => (fderiv ℂ (z i) 0).comp π := funext fun i => (dz i).fderiv
    rw [e]
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro a ha
    refine hli a (ContinuousLinearMap.ext fun t => ?_)
    have h1 := ContinuousLinearMap.ext_iff.1 ha (t : V)
    have h2 : π (t : V) = t := Submodule.projectionOnto_apply_left hT.symm t
    simpa [h2] using h1
  · have h1 : ∀ᶠ y in 𝓝 x, F (x + (w y : V)) = z j (w y) ^ 4 + ∑ i ∈ Finset.univ.erase j, z i (w y) ^ 2 := by
      have h2 : Filter.Tendsto w (𝓝 x) (𝓝 0) := by have := aw.continuousAt.tendsto; rwa [hwx] at this
      exact h2.eventually hz4
    filter_upwards [h1, aℓ.continuousAt.eventually_ne hℓx] with y h2 h3
    have h4 : y = ℓ y • (x + (w y : V)) := by
      conv_lhs => rw [hℓ y]
      rw [smul_add]
      simp only [w, Submodule.coe_smul]
      rw [smul_smul, mul_inv_cancel₀ h3, one_smul]
    conv_lhs => rw [h4]
    rw [hF, h2, mul_add, Finset.mul_sum]
    congr 1
    · rw [mul_pow, expow 4 (r j) (by simp only [r, if_true]; push_cast; ring) y h3]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_pow, expow 2 (r i) (by simp only [r, if_neg (Finset.ne_of_mem_erase hi)]; push_cast; ring) y h3]
end local_form

section main
open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor AbstractSimplicialComplex
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
variable (A : GD χ m →* Equiv.Perm (Vx cs χ m)) [GInv (GD χ m) (KA A)] {L : ROTHOM.VC B ≃ₗ[ℂ] E}

theorem cl_of (hL : IsVC (χ := χ) (m := m) L) {H : Subgroup (GD χ m)} (cl : Closed E H) : Cl H := fun J hJ => by
  have := cl J hJ
  rwa [dm_eq hL J, dm_eq hL H] at this

/-- **Proposition 7.10.** -/
theorem high_stage (hA : IsFull A) (hI : IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f)
    (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) {H : Subgroup (GD χ m)} (cl : Closed E H) (hs : 3 ≤ dm E H) (h2 : PLZ4.TwoFree ℤ[Nq H] (PLUNI.KY f H)) : StP E (Xc A) (Lv f) H :=
  stp_of_stok (cpf_recD hL A hA hI hm) hf.isF (by omega) (PLUNI.prop_highstage_target A hA hI hm hL hf nd H (cl_of hL cl) (hs.trans (dm_eq hL H).le) h2)

/-- **Proposition 7.11.** -/
theorem local_summand (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    {H : Subgroup (GD χ m)} (cl : Closed E H) {F : EH E H → ℂ} (iF : ∀ (g : Nq H) p, F (g • p) = F p) (hF : PolF (m * χ.order + 2) F) {x : EH E H} (hx : f x ≠ 0)
    (free : ∀ (g : Nq H) (c : ℂ), g • x = c • x → ∃ c' : ℂ, ∀ p : EH E H, g • p = c' • p) (T : Submodule ℂ (EH E H)) (hT : IsCompl (Submodule.span ℂ {x}) T) (hA3 : A3Point T F x) :
    PLZ4.TwoFree ℤ[Nq H] (PLUNI.KY f H) := by
  have x0 : x ≠ 0 := fun h => hx (by rw [h]; exact hf.isF.zero (by omega))
  refine PLTOP.summand_of_a3 hL hf nd H (cl_of hL cl) iF hF free (a3_near x0 hF.isF.hom hT hA3) (p := rs H f) (fun g y => Iv.inv g y) (rs_pol H hf) hx
end main

end MilnorFibres.HighStages
end
