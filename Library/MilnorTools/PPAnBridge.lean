/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OrthConvex
public import Library.MilnorTools.OmmNonneg

@[expose] public section

/-!
# The edge basis on the chamber and the continuation of its inverse

HAND PROOF of `unitProof_ORTHM`. The level is `m`, and `P = (p_1, …, p_n)`.
1. The edge basis exists by `unitProof_BOUNDM`. It is real on the closed chamber (`edge_real`).
2. `eb` puts its real parts into the general theorem on edge bases (`EB`). So `p_j ≥ 0`, with zero exactly on the wall `j`, and `P` is injective, maps onto the closed orthant, is proper, and is homogeneous of degree `(mh + 2)/2`. So `P` is a homeomorphism of the closed chamber onto the closed orthant (`PP_homeo`) that carries faces to faces. Inside it is analytic with an invertible derivative, so its inverse is analytic there (`PP_symm`).
3. `sol_turn`. A solution `f` at the point `e^(2it/(mh+2)) x` is `e^(it) f(x)`, because by the Euler equation the derivative in `t` of `e^(-it) f` is `0`. So the scaled basis `Q` carries the turned chamber points to the turned rays (`QQ_tp`), and has a local holomorphic inverse near them (`QQ_inv`).
4. `near_lift`, `near_right`, `eq_near`, `uniq_cont`. A map to the orbit space with local frames is determined near a point by its frame. Two such maps on a connected open set that agree near one point agree everywhere: the set of agreement is open and closed, because the orbit space is Hausdorff. By `frame_lift` a frame at one lift gives a frame at each other lift.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace ORTHM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP SOLM BOUNDM

open OBEDGE (prR oCh cCh re2c tube)

open CLORTH (PP)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `p` is the EDGE BASIS of level `m`: solutions `p_j` on the tube `C + iV`, continuous on its closure, with `p_j(ω_i) = δ_ij`. -/
def IsEdgeBasism (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) : Prop :=
  (∀ j, BVm cs χ m (tube M) (p j)) ∧ ∀ i j, p j (cv (ω i)) = if i = j then 1 else 0

/-- The complex coordinates `Q_j = κ_j s_j p_j` on the tube `C + iV`, for the factors `κ_j` of absolute value 1 and positive scalings `s_j`. -/
noncomputable def QQ (k : B → ℂ) (s : B → ℝ) (p : B → (B → ℂ) → ℂ) (z : B → ℂ) : B → ℂ := fun j => k j * ((s j : ℂ) * p j z)

/-- The point with the arguments `t + arg κ_j` and the absolute values `r_j`: `w_j = e^(it) κ_j r_j`. -/
noncomputable def ray (k : B → ℂ) (t : ℝ) (r : B → ℝ) : B → ℂ := fun j => Complex.exp ((t : ℂ) * Complex.I) * (k j * (r j : ℂ))

/-- The set of the points `w` with `arg w_j = t + arg κ_j` for all `j`, `t ∈ I`. -/
def Rays (k : B → ℂ) (I : Set ℝ) : Set (B → ℂ) := {w | ∃ t ∈ I, ∃ r : B → ℝ, (∀ j, 0 < r j) ∧ w = ray k t r}

/-- `g` is a frame of level `m` at the regular point `e`: `n` solutions near `e` with independent gradients. -/
def IsFramem (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (g : (B → ℂ) → B → ℂ) (e : Reg cs) : Prop :=
  (∀ i, IsSolm cs χ m (fun z => g z i) (vc cs e.1)) ∧ (fderiv ℂ g (vc cs e.1)).IsInvertible

/-- `g` is a frame of the map `Γ` to `V_ℂ^reg / W` at the point `w`, for the lift `e` of `Γ(w)`: `g(e') = w'` for all `w'` near `w` and all lifts `e'` near `e` of `Γ(w')`. -/
def TFramem (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Γ : (B → ℂ) → Orb cs) (w : B → ℂ) (e : Reg cs) (g : (B → ℂ) → B → ℂ) : Prop :=
  Γ w = oc cs e ∧ IsFramem cs χ m g e ∧ ∀ᶠ p : (B → ℂ) × Reg cs in 𝓝 (w, e), Γ p.1 = oc cs p.2 → g (vc cs p.2.1) = p.1

end Def

/-- **THE START VALUE AT THE LEVEL `m ≥ 1`.** `W` finite irreducible, `h` its Coxeter number, `C` the open chamber, `ω_i` its edges, `H_j` the wall of the simple root `α_j`. -/
def UNIT_ORTHM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
  ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → (∃ p, IsEdgeBasism cs χ m ω p) ∧ ∀ p, IsEdgeBasism cs χ m ω p →
  ((∀ x ∈ cCh M, ∀ j, p j (re2c x) = ((PP p x j : ℝ) : ℂ)) ∧ (∀ x ∈ cCh M, ∀ t : ℝ, 0 < t → PP p (t • x) = t ^ (((m : ℝ) * (χ.order : ℝ) + 2) / 2) • PP p x) ∧
    (∃ H : cCh M ≃ₜ {y : B → ℝ // ∀ j, 0 ≤ y j}, ∀ x, (H x).1 = PP p x.1) ∧
    (∀ I : Set B, PP p '' {x | x ∈ cCh M ∧ ∀ j, prR M (simpleRoot j) x = 0 ↔ j ∈ I} = {y | (∀ j, 0 ≤ y j) ∧ ∀ j, y j = 0 ↔ j ∈ I}) ∧
    ∃ ψ : (B → ℝ) → B → ℝ, AnalyticOnNhd ℝ (PP p) (oCh M) ∧ (∀ x ∈ oCh M, (fderiv ℝ (PP p) x).IsInvertible) ∧ AnalyticOnNhd ℝ ψ {y | ∀ j, 0 < y j} ∧
      (∀ x ∈ oCh M, (∀ j, 0 < PP p x j) ∧ ψ (PP p x) = x) ∧ ∀ y, (∀ j, 0 < y j) → ψ y ∈ oCh M ∧ PP p (ψ y) = y) ∧
  ∀ k : B → ℂ, (∀ j, ‖k j‖ = 1) → ∀ s : B → ℝ, (∀ j, 0 < s j) → ∃ (U : Set (B → ℂ)) (ψ : (B → ℂ) → B → ℂ) (Γ : (B → ℂ) → Orb cs),
    IsOpen U ∧ Rays k (Set.Ioo (-Real.pi) Real.pi) ⊆ U ∧ AnalyticOnNhd ℂ ψ U ∧ (∀ w ∈ U, ψ w ∈ tube M ∧ QQ k s p (ψ w) = w) ∧
    (∀ x ∈ oCh M, ∀ t ∈ Set.Ioo (-Real.pi) Real.pi, ray k t (fun j => s j * PP p x j) ∈ U ∧
      ψ (ray k t (fun j => s j * PP p x j)) = Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ((t : ℂ) * Complex.I)) • re2c x) ∧
    (∀ w ∈ U, ∃ e : Reg cs, vc cs e.1 = ψ w ∧ TFramem cs χ m Γ w e (QQ k s p)) ∧
    ContinuousOn Γ U ∧ (∀ w ∈ U, ∀ e, Γ w = oc cs e → ∃ g, TFramem cs χ m Γ w e g) ∧ Set.InjOn Γ U ∧
    ∀ I : Set ℝ, Convex ℝ I → I ⊆ Set.Ioo (-Real.pi) Real.pi → ∀ O : Set (B → ℂ), IsOpen O → Rays k I ⊆ O → ∃ N : Set (B → ℂ), IsOpen N ∧ IsPreconnected N ∧ N ⊆ O ∩ U ∧ Rays k I ⊆ N ∧
      ∀ Γ' : (B → ℂ) → Orb cs, ContinuousOn Γ' N → (∀ w ∈ N, ∀ e, Γ' w = oc cs e → ∃ g, TFramem cs χ m Γ' w e g) →
        (∃ w₀ ∈ N, ∃ e₀ : Reg cs, vc cs e₀.1 = ψ w₀ ∧ TFramem cs χ m Γ' w₀ e₀ (QQ k s p)) → Set.EqOn Γ' Γ N

end ORTHM

open Topology Filter

open scoped RealInnerProductSpace

namespace ORTHM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open EDGEM (IsRSolm SolExm two_c kpos hT)

open BOUNDM (BVm Goodm)

open BOUNDM hiding UNIT_BOUNDM hh2

open OBEDGE hiding IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

open CLORTH (PP fm EB flat_hom loc_inv glue_inv balls_conn inv_uniq orth_convex tube_reg lif lif_vc lif_cont oc_tube gE)

open CLBOUND (closure_tube re2c_cl cv_re2c)

open CLMAXI (rv rv_emb ev_iff)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section W1

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m)

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p)

include hm hM hω hp

theorem edge_real {x : B → ℝ} (hx : x ∈ cCh M) (j : B) : p j (re2c x) = ((PP p x j : ℝ) : ℂ) := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h := two_c cs hm hφ hM hω (bv_im cs χ m hM (hp.1 j)) (IsRSolm.zero cs) (fun i => by rw [← cv_re2c, hp.2]; split_ifs <;> simp) x hx
  exact Complex.ext (by rw [Complex.ofReal_re]; rfl) (by rw [Complex.ofReal_im]; exact h)

theorem eb {φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B} (hφ : ∀ x y, ⟪φ x, φ y⟫ = F16.CoxeterMatrix.geometricForm M x y) :
    EB (fun j => φ (simpleRoot j)) (fun j => φ (ω j)) (fun u : PL cs => φ u.1.1) (m : ℝ) (1 + (m : ℝ) * ((χ.order : ℝ) / 2)) (fun j y => PP p ((Psi φ).symm y) j) (fun j => gr φ fun x => PP p x j) where
  flat j := (bv_re cs χ m hM (hp.1 j)).flat cs hφ
  val j k := by
    show (p j (re2c ((Psi φ).symm (φ (ω k))))).re = _
    rw [Psi_symm, ← cv_re2c, hp.2]; split_ifs <;> simp

theorem PP_sign {x : B → ℝ} (hx : x ∈ cCh M) (j : B) : 0 ≤ PP p x j ∧ (PP p x j = 0 ↔ prR M (simpleRoot j) x = 0) := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h := (eb cs hm hM hω hp hφ).sign (Nat.cast_pos.2 hm) rfl (kpos cs (m := m) hm hφ hM hω) (hT cs hm hφ hM hω) (frame cs hφ hM χ hω) j ((mem_cCh hφ).1 hx)
  simpa only [ContinuousLinearEquiv.symm_apply_apply, inner_Psi hφ] using h

theorem PP_open {x : B → ℝ} (hx : x ∈ cCh M) : x ∈ oCh M ↔ ∀ j, 0 < PP p x j :=
  ⟨fun h j => lt_of_le_of_ne (PP_sign cs hm hM hω hp hx j).1 fun h0 => (h j).ne' ((PP_sign cs hm hM hω hp hx j).2.1 h0.symm),
    fun h j => lt_of_le_of_ne (hx j) fun h0 => (h j).ne' ((PP_sign cs hm hM hω hp hx j).2.2 h0.symm)⟩

theorem PP_inj : Set.InjOn (PP p) (cCh M) := fun x hx y hy h => by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h1 := EB.inj (Nat.cast_pos.2 hm) rfl (kpos cs (m := m) hm hφ hM hω) _ _ _ _ _ _ _ _ rfl (frame cs hφ hM χ hω) (eb cs hm hM hω hp hφ) (hT cs hm hφ hM hω)
  exact (Psi φ).injective (h1 ((mem_cCh hφ).1 hx) ((mem_cCh hφ).1 hy) (by
    show PP p ((Psi φ).symm (Psi φ x)) = PP p ((Psi φ).symm (Psi φ y))
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, h]))

theorem PP_onto {y : B → ℝ} (hy : ∀ j, 0 ≤ y j) : ∃ x ∈ cCh M, PP p x = y := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h1 := (eb cs hm hM hω hp hφ).onto (Nat.cast_pos.2 hm) rfl (kpos cs (m := m) hm hφ hM hω) (hT cs hm hφ hM hω) (frame cs hφ hM χ hω)
  obtain ⟨x, hx, h2⟩ := (Set.ext_iff.1 h1 y).2 hy
  exact ⟨(Psi φ).symm x, (mem_cCh' hφ).2 hx, h2⟩

theorem PP_cont : ContinuousOn (PP p) (cCh M) := continuousOn_pi.2 fun j => (bv_re cs χ m hM (hp.1 j)).cont

theorem PP_compact {K : Set (B → ℝ)} (hK : IsCompact K) : IsCompact (cCh M ∩ PP p ⁻¹' K) := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h1 := ((eb cs hm hM hω hp hφ).compact (Nat.cast_pos.2 hm) rfl (kpos cs (m := m) hm hφ hM hω) (hT cs hm hφ hM hω) (frame cs hφ hM χ hω) hK).image (Psi φ).symm.continuous
  have h2 : cCh M ∩ PP p ⁻¹' K = (Psi φ).symm '' (Abs.Cl (fun j => φ (simpleRoot j)) ∩ fm (fun j y => PP p ((Psi φ).symm y) j) ⁻¹' K) := by
    ext x
    constructor
    · rintro ⟨hx, hxK⟩
      refine ⟨Psi φ x, ⟨(mem_cCh hφ).1 hx, ?_⟩, ContinuousLinearEquiv.symm_apply_apply _ _⟩
      show PP p ((Psi φ).symm (Psi φ x)) ∈ K
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact hxK
    · rintro ⟨y, ⟨hy, hyK⟩, rfl⟩
      exact ⟨(mem_cCh' hφ).2 hy, hyK⟩
  rw [h2]; exact h1

theorem PP_hom {x : B → ℝ} (hx : x ∈ cCh M) {t : ℝ} (ht : 0 < t) : PP p (t • x) = t ^ (((m : ℝ) * (χ.order : ℝ) + 2) / 2) • PP p x := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  funext j
  have h1 := flat_hom (frame cs hφ hM χ hω) ((eb cs hm hM hω hp hφ).flat j) rfl (kpos cs (m := m) hm hφ hM hω).ne' ((mem_cCh hφ).1 hx) ht
  rw [← map_smul, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
  rw [h1, Pi.smul_apply, smul_eq_mul]
  congr 2; ring

/-- **the homeomorphism of the closed chamber onto the closed orthant** -/
theorem PP_homeo : ∃ H : cCh M ≃ₜ {y : B → ℝ // ∀ j, 0 ≤ y j}, ∀ x, (H x).1 = PP p x.1 := by
  let f : cCh M → {y : B → ℝ // ∀ j, 0 ≤ y j} := fun x => ⟨PP p x.1, fun j => (PP_sign cs hm hM hω hp x.2 j).1⟩
  have hfc : Continuous f := ((PP_cont cs hm hM hω hp).domRestrict).subtype_mk _
  have hcl : IsClosed {y : B → ℝ | ∀ j, 0 ≤ y j} := by
    have : {y : B → ℝ | ∀ j, 0 ≤ y j} = ⋂ j, {y | 0 ≤ y j} := by ext; simp
    rw [this]; exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have : LocallyCompactSpace {y : B → ℝ // ∀ j, 0 ≤ y j} := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hpr : IsProperMap f := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hfc, fun {K} hK => ?_⟩
    have h1 := PP_compact cs hm hM hω hp (hK.image continuous_subtype_val)
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have h2 : Subtype.val '' (f ⁻¹' K) = cCh M ∩ PP p ⁻¹' (Subtype.val '' K) := by
      ext x
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, f x, hx, rfl⟩
      · rintro ⟨hx, y, hy, hyx⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        have : f ⟨x, hx⟩ = y := Subtype.ext hyx.symm
        rw [Set.mem_preimage, this]; exact hy
    rw [h2]; exact h1
  have hb : Function.Bijective f := ⟨fun x y h => Subtype.ext (PP_inj cs hm hM hω hp x.2 y.2 (congrArg Subtype.val h)), fun y => by
    obtain ⟨x, hx, h⟩ := PP_onto cs hm hM hω hp y.2
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
  exact ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hfc hpr.isClosedMap, fun x => rfl⟩

theorem PP_faces (I : Set B) : PP p '' {x | x ∈ cCh M ∧ ∀ j, prR M (simpleRoot j) x = 0 ↔ j ∈ I} = {y | (∀ j, 0 ≤ y j) ∧ ∀ j, y j = 0 ↔ j ∈ I} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    exact ⟨fun j => (PP_sign cs hm hM hω hp hx j).1, fun j => (PP_sign cs hm hM hω hp hx j).2.trans (h j)⟩
  · rintro ⟨hy, h⟩
    obtain ⟨x, hx, rfl⟩ := PP_onto cs hm hM hω hp hy
    exact ⟨x, ⟨hx, fun j => (PP_sign cs hm hM hω hp hx j).2.symm.trans (h j)⟩, rfl⟩

theorem PP_an {x : B → ℝ} (hx : x ∈ oCh M) : AnalyticAt ℝ (PP p) x := by
  refine AnalyticAt.pi fun j => ?_
  have h1 : AnalyticAt ℝ (p j) (RC B x) := ((hp.1 j).1 _ (re2c_tube.2 hx)).1.restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (h1.comp ((RC B).analyticAt x))

theorem PP_inv {x : B → ℝ} (hx : x ∈ oCh M) : (fderiv ℝ (PP p) x).IsInvertible := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have H := eb cs hm hM hω hp hφ
  have hx' := (mem_oCh hφ).1 hx
  obtain ⟨e, he⟩ := H.inv (frame cs hφ hM χ hω) (Nat.cast_nonneg m) (kpos cs (m := m) hm hφ hM hω) hx'
  have h1 := H.deriv hx'
  rw [← he] at h1
  have h2 := h1.comp x (Psi φ : (B → ℝ) →L[ℝ] EV B).hasFDerivAt
  have h3 : (fm (fun j y => PP p ((Psi φ).symm y) j) ∘ (Psi φ)) = PP p := funext fun x => by
    show PP p ((Psi φ).symm (Psi φ x)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have h4 : HasFDerivAt (PP p) ((e : EV B →L[ℝ] (B → ℝ)).comp (Psi φ : (B → ℝ) →L[ℝ] EV B)) x := by
    rw [← h3]; exact h2
  exact ⟨(Psi φ).trans e, by rw [h4.fderiv]; rfl⟩

/-- the inverse of `P` -/
theorem PP_symm : ∃ ψ : (B → ℝ) → B → ℝ, (∀ y, (∀ j, 0 ≤ y j) → ψ y ∈ cCh M ∧ PP p (ψ y) = y) ∧ (∀ x ∈ cCh M, ψ (PP p x) = x) ∧ (∀ y, (∀ j, 0 < y j) → ψ y ∈ oCh M) ∧
    AnalyticOnNhd ℝ ψ {y | ∀ j, 0 < y j} := by
  classical
  choose! ψ hψ1 hψ2 using fun (y : B → ℝ) (hy : ∀ j, 0 ≤ y j) => PP_onto cs hm hM hω hp hy
  have h3 : ∀ x ∈ cCh M, ψ (PP p x) = x := fun x hx => PP_inj cs hm hM hω hp (hψ1 _ fun j => (PP_sign cs hm hM hω hp hx j).1) hx (hψ2 _ fun j => (PP_sign cs hm hM hω hp hx j).1)
  have h4 : ∀ y, (∀ j, 0 < y j) → ψ y ∈ oCh M := fun y hy => (PP_open cs hm hM hω hp (hψ1 y fun j => (hy j).le)).2 (by rw [hψ2 y fun j => (hy j).le]; exact hy)
  refine ⟨ψ, fun y hy => ⟨hψ1 y hy, hψ2 y hy⟩, h3, h4, fun y hy => ?_⟩
  have hx := h4 y hy
  have hxy := hψ2 y fun j => (hy j).le
  obtain ⟨e, he, hs, ha⟩ := loc_inv (PP_an cs hm hM hω hp hx) (PP_inv cs hm hM hω hp hx)
  rw [hxy] at ha
  obtain ⟨φ, hφ⟩ := ex_model cs
  have hyt : y ∈ e.target := by rw [← hxy, ← he]; exact e.map_source hs
  have hey : e.symm y = ψ y := by conv_lhs => rw [← hxy, ← he, e.left_inv hs]
  refine ha.congr ?_
  have h5 : ∀ᶠ y' in 𝓝 y, e.symm y' ∈ oCh M := by
    have h6 := e.continuousAt_symm hyt
    exact h6.eventually (by rw [hey]; exact (isOpen_oCh hφ).mem_nhds hx)
  filter_upwards [h5, e.open_target.mem_nhds hyt] with y' h7 h8
  have h9 : PP p (e.symm y') = y' := by rw [← he, e.right_inv h8]
  conv_rhs => rw [← h9]
  exact (h3 _ fun j => (h7 j).le).symm

end W1

section Ray

variable {B : Type} [Fintype B] [DecidableEq B] {k : B → ℂ}

section

variable (hk : ∀ j, ‖k j‖ = 1)

include hk

theorem kc_ne (j : B) : k j ≠ 0 := fun h => by have := hk j; rw [h, norm_zero] at this; exact zero_ne_one this

theorem kc_norm (j : B) : ‖k j‖ = 1 := hk j

theorem ray_norm (t : ℝ) {r : B → ℝ} (hr : ∀ j, 0 < r j) (j : B) : ‖ray k t r j‖ = r j := by
  unfold ray
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, kc_norm hk, one_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg (hr j).le]

theorem ray_div (t : ℝ) (r : B → ℝ) (j : B) : ray k t r j / k j = (r j : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  unfold ray; field_simp [kc_ne hk j]

theorem ray_arg {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) {r : B → ℝ} (hr : ∀ j, 0 < r j) (j : B) : Complex.arg (ray k t r j / k j) = t := by
  rw [ray_div hk, Complex.arg_real_mul _ (hr j), Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨ht.1, by linarith [ht.2]⟩

theorem ray_cont : Continuous fun x : ℝ × (B → ℝ) => ray k x.1 x.2 := by unfold ray; fun_prop

theorem rays_eq (I : Set ℝ) : Rays k I = (fun x : ℝ × (B → ℝ) => ray k x.1 x.2) '' (I ×ˢ {r | ∀ j, 0 < r j}) := by
  ext w
  constructor
  · rintro ⟨t, ht, r, hr, rfl⟩; exact ⟨(t, r), ⟨ht, hr⟩, rfl⟩
  · rintro ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩; exact ⟨t, ht, r, hr, rfl⟩

theorem rays_conn {I : Set ℝ} (hI : Convex ℝ I) : IsPreconnected (Rays k I) := by
  rw [rays_eq hk]
  exact (hI.prod orth_convex).isPreconnected.image _ (ray_cont hk).continuousOn

end

end Ray

section W2

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

/-- the turned point `e^(2it/(h+2)) x` -/
noncomputable def tp (χ : Bicolouring cs) (m : ℕ) (t : ℝ) (x : B → ℝ) : B → ℂ := Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ((t : ℂ) * Complex.I)) • re2c x

/-- the turned points are in the tube for `|t| < π` -/
theorem tp_tube (m : ℕ) (hm : 1 ≤ m) (hM : IsIrreducible M) {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) {x : B → ℝ} (hx : x ∈ oCh M) : tp cs χ m t x ∈ tube M := fun j => by
  have h2 : (2 : ℝ) ≤ (m : ℝ) * χ.order := by
    have h7 := CLORTH.two_le cs hM χ
    have h8 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have e1 : (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ((t : ℂ) * Complex.I)) = ((2 / ((m : ℝ) * (χ.order : ℝ) + 2) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h3 : pr M (simpleRoot j) (tp cs χ m t x) = Complex.exp (((2 / ((m : ℝ) * (χ.order : ℝ) + 2) * t : ℝ) : ℂ) * Complex.I) * ((prR M (simpleRoot j) x : ℝ) : ℂ) := by
    unfold tp; rw [map_smul, e1, pr_re2c, smul_eq_mul]
  rw [h3, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  refine mul_pos (Real.cos_pos_of_mem_Ioo ?_) (hx j)
  have hpi := Real.pi_pos
  have h4 : 2 / ((m : ℝ) * (χ.order : ℝ) + 2) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  have h5 : 0 < 2 / ((m : ℝ) * (χ.order : ℝ) + 2) := by positivity
  constructor
  · nlinarith [ht.1, ht.2]
  · nlinarith [ht.1, ht.2]

/-- a solution on the tube along the turned points: `f(e^(2it/(h+2)) x) = e^(it) f(x)` -/
theorem sol_turn (m : ℕ) (hm : 1 ≤ m) (hM : IsIrreducible M) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ tube M, IsSolm cs χ m f z) {x : B → ℝ} (hx : x ∈ oCh M) {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) :
    f (tp cs χ m t x) = Complex.exp ((t : ℂ) * Complex.I) * f (re2c x) := by
  have hd : ∀ t ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I)) * f (tp cs χ m t x)) 0 t := by
    intro t ht
    have hs := hf _ (tp_tube cs m hm hM ht hx (χ := χ))
    have a1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      have := ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
      simpa using this
    have a2 : HasDerivAt (fun t : ℝ => tp cs χ m t x) ((2 / ((m : ℂ) * (χ.order : ℂ) + 2) * Complex.I) • tp cs χ m t x) t := by
      have : HasDerivAt (fun t : ℝ => tp cs χ m t x) _ t := (a1.const_mul (2 / ((m : ℂ) * (χ.order : ℂ) + 2))).cexp.smul_const (re2c x)
      convert this using 1
      show _ • (_ • _) = _
      rw [smul_smul, mul_comm]
    have a4 : HasDerivAt (fun t : ℝ => f (tp cs χ m t x)) (Complex.I * f (tp cs χ m t x)) t := by
      have b1 : HasFDerivAt (𝕜 := ℝ) f ((fderiv ℂ f (tp cs χ m t x)).restrictScalars ℝ) (tp cs χ m t x) := hs.1.differentiableAt.hasFDerivAt.restrictScalars ℝ
      have b2 : HasDerivAt (fun t : ℝ => f (tp cs χ m t x)) _ t := b1.comp_hasDerivAt t a2
      convert b2 using 1
      show _ = fderiv ℂ f (tp cs χ m t x) ((2 / ((m : ℂ) * (χ.order : ℂ) + 2) * Complex.I) • tp cs χ m t x)
      rw [map_smul, hs.2.self_of_nhds.2, smul_eq_mul]
      have := BOUNDM.hh2 cs χ m
      field_simp
    have a5 : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I))) (Complex.exp (-((t : ℂ) * Complex.I)) * -Complex.I) t := a1.neg.cexp
    have a6 := a5.mul a4
    convert a6 using 1
    ring
  have h0 : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have h5 := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-Real.pi) Real.pi).isPreconnected (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv) ht h0
  have h6 : tp cs χ m 0 x = re2c x := by unfold tp; simp
  simp only [h6, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at h5
  rw [← h5, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

variable {m : ℕ} (hm : 1 ≤ m) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p) {s : B → ℝ} (hs : ∀ j, 0 < s j)

variable {k : B → ℂ} (hk : ∀ j, ‖k j‖ = 1)

include hm hM hω hp hs hk

/-- `Q(e^(2it/(h+2)) x) = e^(it) Q(x)`: the turned point goes to the turned ray -/
theorem QQ_tp {x : B → ℝ} (hx : x ∈ oCh M) {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) : QQ k s p (tp cs χ m t x) = ray k t (fun j => s j * PP p x j) := by
  funext j
  unfold QQ ray
  rw [sol_turn cs m hm hM (hp.1 j).1 hx ht, edge_real cs hm hM hω hp (fun j => (hx j).le)]
  push_cast; ring

/-- `Q` is a frame at each point of the tube -/
theorem QQ_frame {z : B → ℂ} (hz : z ∈ tube M) : (∀ j, IsSolm cs χ m (fun z => QQ k s p z j) z) ∧ (fderiv ℂ (QQ k s p) z).IsInvertible := by
  have h1 : ∀ j, IsSolm cs χ m (fun z => QQ k s p z j) z := fun j => by
    refine SOLM.isSol_congr cs χ m (Eventually.of_forall fun y => ?_) (SOLM.isSol_lin cs χ m ((hp.1 j).1 z hz) (SOLM.isSol_zero cs χ m z) (k j * (s j : ℂ)) 0).1
    show k j * (s j : ℂ) * p j y + 0 * 0 = k j * ((s j : ℂ) * p j y)
    ring
  refine ⟨h1, ?_⟩
  obtain ⟨E, hE⟩ := frame_tube cs χ m hM hp.1 (fun F hF => ⟨_, expand cs χ m hm hM hω hp.1 hp.2 hF⟩) hz
  have hne : ∀ j, k j * (s j : ℂ) ≠ 0 := fun j => mul_ne_zero (kc_ne hk j) (by exact_mod_cast (hs j).ne')
  let D : (B → ℂ) ≃L[ℂ] (B → ℂ) := ContinuousLinearEquiv.piCongrRight fun j => ContinuousLinearEquiv.smulLeft (Units.mk0 _ (hne j))
  have h2 : HasFDerivAt (fun y i => p i y) (E : (B → ℂ) →L[ℂ] (B → ℂ)) z := by
    rw [hE]; exact (differentiableAt_pi.2 fun i => ((hp.1 i).1 z hz).1.differentiableAt).hasFDerivAt
  have h3 := (D : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt.comp z h2
  have h4 : ((D : (B → ℂ) →L[ℂ] (B → ℂ)) ∘ fun y i => p i y) = QQ k s p := by
    funext y j
    show (k j * (s j : ℂ)) * p j y = k j * ((s j : ℂ) * p j y)
    ring
  rw [h4] at h3
  exact ⟨E.trans D, by rw [h3.fderiv]; rfl⟩

/-- **clause (2), with the balls**: the inverse of `Q` near the turned rays -/
theorem QQ_inv {O : (B → ℂ) → Set (B → ℂ)} (hO : ∀ y ∈ Rays k (Set.Ioo (-Real.pi) Real.pi), O y ∈ 𝓝 y) :
    ∃ (ρ : (B → ℂ) → ℝ) (ψ : (B → ℂ) → B → ℂ), (∀ y ∈ Rays k (Set.Ioo (-Real.pi) Real.pi), 0 < ρ y ∧ Metric.ball y (ρ y) ⊆ O y) ∧
      (∀ x ∈ oCh M, ∀ t ∈ Set.Ioo (-Real.pi) Real.pi, ψ (ray k t (fun j => s j * PP p x j)) = tp cs χ m t x) ∧
      ∀ y ∈ Rays k (Set.Ioo (-Real.pi) Real.pi), ∀ u ∈ Metric.ball y (ρ y), AnalyticAt ℂ ψ u ∧ ψ u ∈ tube M ∧ QQ k s p (ψ u) = u := by
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := PP_symm cs hm hM hω hp
  obtain ⟨⟨i₀⟩, -⟩ := id hM
  let σ : (B → ℂ) → B → ℂ := fun w => tp cs χ m (Complex.arg (w i₀ / k i₀)) (g fun j => ‖w j‖ / s j)
  have hσ : ∀ t ∈ Set.Ioo (-Real.pi) Real.pi, ∀ r : B → ℝ, (∀ j, 0 < r j) → σ (ray k t r) = tp cs χ m t (g fun j => r j / s j) := fun t ht r hr => by
    show tp cs χ m (Complex.arg (ray k t r i₀ / k i₀)) (g fun j => ‖ray k t r j‖ / s j) = _
    rw [ray_arg hk ht hr]
    simp only [ray_norm hk t hr]
  have hgo : ∀ r : B → ℝ, (∀ j, 0 < r j) → g (fun j => r j / s j) ∈ oCh M := fun r hr => hg3 _ fun j => div_pos (hr j) (hs j)
  have hσQ : ∀ y ∈ Rays k (Set.Ioo (-Real.pi) Real.pi), QQ k s p (σ y) = y := by
    rintro _ ⟨t, ht, r, hr, rfl⟩
    rw [hσ t ht r hr, QQ_tp cs hm hM hω hp hs hk (hgo r hr) ht, (hg1 (fun j => r j / s j) fun j => (div_pos (hr j) (hs j)).le).2]
    congr 1; funext j
    exact mul_div_cancel₀ _ (hs j).ne'
  have hσc : ContinuousOn σ (Rays k (Set.Ioo (-Real.pi) Real.pi)) := by
    rintro _ ⟨t, ht, r, hr, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have c1 : ContinuousAt (fun w : B → ℂ => Complex.arg (w i₀ / k i₀)) (ray k t r) := by
      have h1 : ray k t r i₀ / k i₀ ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff_arg, ray_arg hk ht hr]
        refine ⟨ht.2.ne, div_ne_zero (fun h => ?_) (kc_ne hk i₀)⟩
        have := ray_norm hk t hr i₀
        rw [h, norm_zero] at this; exact (hr i₀).ne this
      exact ContinuousAt.comp (g := Complex.arg) (f := fun w : B → ℂ => w i₀ / k i₀) (Complex.continuousAt_arg h1) ((continuous_apply i₀).div_const _).continuousAt
    have c2 : ContinuousAt (fun w : B → ℂ => g fun j => ‖w j‖ / s j) (ray k t r) := by
      have h2 : ContinuousAt g (fun j => ‖ray k t r j‖ / s j) := (hg4 _ fun j => by rw [ray_norm hk t hr]; exact div_pos (hr j) (hs j)).continuousAt
      have h3 : Continuous fun w : B → ℂ => fun j => ‖w j‖ / s j := by fun_prop
      exact ContinuousAt.comp (g := g) (f := fun w : B → ℂ => fun j => ‖w j‖ / s j) h2 h3.continuousAt
    have c3 : Continuous fun x : ℝ × (B → ℝ) => tp cs χ m x.1 x.2 := by
      have : Continuous fun x : ℝ × (B → ℝ) => re2c x.2 := (RC B).continuous.comp continuous_snd
      unfold tp; fun_prop
    exact ContinuousAt.comp (g := fun x : ℝ × (B → ℝ) => tp cs χ m x.1 x.2) (f := fun w : B → ℂ => (Complex.arg (w i₀ / k i₀), g fun j => ‖w j‖ / s j)) c3.continuousAt (c1.prodMk c2)
  have hR := good_tube cs χ m hM
  obtain ⟨ρ, ψ, h1, h2, h3⟩ := glue_inv (f := QQ k s p) hR.1 (fun x hx => by
    obtain ⟨a1, a2⟩ := QQ_frame cs hm hM hω hp hs hk hx
    exact loc_inv (AnalyticAt.pi fun j => (a1 j).1) a2) hσc (by
      rintro _ ⟨t, ht, r, hr, rfl⟩
      rw [hσ t ht r hr]; exact tp_tube cs m hm hM ht (hgo r hr)) hσQ hO
  refine ⟨ρ, ψ, h1, fun x hx t ht => ?_, h3⟩
  have hP : ∀ j, 0 < s j * PP p x j := fun j => mul_pos (hs j) ((PP_open cs hm hM hω hp fun j => (hx j).le).1 hx j)
  rw [h2 _ ⟨t, ht, _, hP, rfl⟩, hσ t ht _ hP]
  congr 1
  have : (fun j => s j * PP p x j / s j) = PP p x := funext fun j => by rw [mul_comm, mul_div_assoc, div_self (hs j).ne', mul_one]
  rw [this, hg2 x fun j => (hx j).le]

end W2

section Lift

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} (m : ℕ)

/-- the solutions are invariant under `W` -/
theorem sol_gC (g : W) {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hf : IsSolm cs χ m f (LINEZ.gC cs g z₀)) : IsSolm cs χ m (fun z => f (LINEZ.gC cs g z)) z₀ := by
  classical
  let σ' := F16.CoxeterSystem.geometricRepresentation cs
  set L := LINEZ.gC cs g with hLd
  have hsum : ∀ F : (B →₀ ℝ) → ℂ, (∀ u, F (-u) = F u) → (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then F u.1 else 0) = (1 / 2 : ℂ) * ∑ b ∈ CLSOL.RR cs, F b := fun F hF => by
    have h := CLSOL.pos_sum cs F hF
    first
      | (rw [h]; done)
      | (rw [h, smul_eq_mul])
  have hre : ∀ F : (B →₀ ℝ) → ℂ, ∑ b ∈ CLSOL.RR cs, F (σ' g b) = ∑ b ∈ CLSOL.RR cs, F b := fun F => by
    refine Finset.sum_bij (fun b _ => σ' g b) (fun b hb => (CLSOL.mem_RR cs).2 (F16.Glue.geometricRepresentation_mem_roots cs g ((CLSOL.mem_RR cs).1 hb)))
      (fun b _ b' _ h => F16.Glue.geometricRepresentation_apply_injective cs g h) (fun b hb => ?_) fun b _ => rfl
    exact ⟨σ' g⁻¹ b, (CLSOL.mem_RR cs).2 (F16.Glue.geometricRepresentation_mem_roots cs g⁻¹ ((CLSOL.mem_RR cs).1 hb)), F16.Glue.geometricRepresentation_apply_inv_apply cs g b⟩
  have hL : Tendsto L (𝓝 z₀) (𝓝 (L z₀)) := L.continuous.tendsto _
  refine ⟨AnalyticAt.comp (g := f) (f := L) hf.1 (L.analyticAt z₀), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f (L z)) z = (fderiv ℂ f (L z)).comp L := by
    filter_upwards [hL.eventually hf.1.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  filter_upwards [h1.eventually_nhds, hL.eventually hf.1.eventually_analyticAt, hL.eventually hf.2] with z h2 h3 h4
  constructor
  · intro ξ η
    have h5 : (fun w => fderiv ℂ (fun z => f (L z)) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f (L w) (L η) := by
      filter_upwards [h2] with w hw
      rw [hw]; rfl
    have h6 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (L η)) (L z) := (h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    have h7 : fderiv ℂ (fun w => fderiv ℂ f (L w) (L η)) z = (fderiv ℂ (fun w => fderiv ℂ f w (L η)) (L z)).comp L := (h6.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    rw [h5.fderiv_eq, h7, ContinuousLinearMap.comp_apply, h4.1, h2.self_of_nhds]
    have hev : ∀ (ψ : (B → ℂ) →L[ℂ] ℂ) (x y w : B → ℂ), ∀ u : B →₀ ℝ, pr M (-u) x * pr M (-u) y / pr M (-u) w * ψ (cv (-u)) = pr M u x * pr M u y / pr M u w * ψ (cv u) := fun ψ x y w u => by
      rw [CLSOL.pr_neg, CLSOL.pr_neg, CLSOL.pr_neg, CLSOL.cv_neg, map_neg, neg_mul_neg, div_neg, neg_mul_neg]
    rw [hsum (fun u => (m : ℂ) * (pr M u (L ξ) * pr M u (L η) / pr M u (L z) * fderiv ℂ f (L z) (cv u))) (fun u => congrArg ((m : ℂ) * ·) (hev _ _ _ _ u)),
      hsum (fun u => (m : ℂ) * (pr M u ξ * pr M u η / pr M u z * ((fderiv ℂ f (L z)).comp L) (cv u))) (fun u => congrArg ((m : ℂ) * ·) (hev _ _ _ _ u)), ← hre]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    show (m : ℂ) * (pr M (σ' g b) (L ξ) * pr M (σ' g b) (L η) / pr M (σ' g b) (L z) * fderiv ℂ f (L z) (cv (σ' g b))) = (m : ℂ) * (pr M b ξ * pr M b η / pr M b z * fderiv ℂ f (L z) (L (cv b)))
    rw [hLd, LINEZ.pr_gC, LINEZ.pr_gC, LINEZ.pr_gC, LINEZ.gC_cv]
  · rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2]

/-- a frame at one lift gives a frame at each other lift -/
theorem frame_lift {Γ : (B → ℂ) → Orb cs} {w : B → ℂ} {e e' : Reg cs} {g : (B → ℂ) → B → ℂ} (h : TFramem cs χ m Γ w e g) (he : oc cs e = oc cs e') : ∃ g', TFramem cs χ m Γ w e' g' := by
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  obtain ⟨a, ha⟩ := (oc_eq cs).1 he
  have hv : LINEZ.gC cs a (vc cs e'.1) = vc cs e.1 := by rw [LINEZ.gC_vc, ha]
  refine ⟨fun z => g (LINEZ.gC cs a z), h1.trans he, ⟨fun i => ?_, ?_⟩, ?_⟩
  · exact sol_gC cs m a (f := fun z => g z i) (by rw [hv]; exact h2 i)
  · obtain ⟨E, hE⟩ := h3
    refine ⟨(gE cs a).trans E, ?_⟩
    have h5 : HasFDerivAt g (E : (B → ℂ) →L[ℂ] (B → ℂ)) (LINEZ.gC cs a (vc cs e'.1)) := by
      rw [hv, hE]; exact (differentiableAt_pi.2 fun i => (h2 i).1.differentiableAt).hasFDerivAt
    exact (h5.comp (vc cs e'.1) (LINEZ.gC cs a).hasFDerivAt).fderiv.symm
  · have h6 : Continuous fun p : (B → ℂ) × Reg cs => (p.1, a • p.2) := continuous_fst.prodMk ((continuous_const_smul a).comp continuous_snd)
    have h7 : a • e' = e := Subtype.ext ha
    have h8 := h6.tendsto (w, e')
    simp only [h7] at h8
    filter_upwards [h8.eventually h4] with p h9 h10
    have h11 : oc cs (a • p.2) = oc cs p.2 := (oc_eq cs).2 ⟨a, rfl⟩
    have h12 := h9 (h10.trans h11.symm)
    show g (LINEZ.gC cs a (vc cs p.2.1)) = p.1
    rw [LINEZ.gC_vc]; exact h12

end Lift

section Uniq

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem frame_an {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFramem cs χ m g e) : AnalyticAt ℂ g (vc cs e.1) := AnalyticAt.pi fun i => (h.1 i).1

theorem frame_inv {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFramem cs χ m g e) : ∃ H : OpenPartialHomeomorph (B → ℂ) (B → ℂ), vc cs e.1 ∈ H.source ∧ ∀ z, H z = g z := by
  obtain ⟨E, hE⟩ := h.2
  have h1 : HasStrictFDerivAt g (E : (B → ℂ) →L[ℂ] (B → ℂ)) (vc cs e.1) := by
    rw [hE]; exact (frame_an h).hasStrictFDerivAt
  exact ⟨h1.toOpenPartialHomeomorph g, h1.mem_toOpenPartialHomeomorph_source, fun z => rfl⟩

/-- near a point with a frame, `Γ(w')` is the orbit of a point `e'` near `e` with `g(e') = w'` -/
theorem near_lift {Γ : (B → ℂ) → Orb cs} {w : B → ℂ} {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : TFramem cs χ m Γ w e g) (hc : ContinuousAt Γ w) {P : Reg cs → Prop} (hP : ∀ᶠ e' in 𝓝 e, P e') :
    ∀ᶠ w' in 𝓝 w, ∃ e', P e' ∧ oc cs e' = Γ w' ∧ g (rv cs e') = w' := by
  obtain ⟨h1, -, h3⟩ := h
  rw [nhds_prod_eq, eventually_prod_iff] at h3
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := h3
  have h4 : ∀ᶠ u in 𝓝 (oc cs e), ∃ e', (P e' ∧ p2 e') ∧ oc cs e' = u := (oc_quot cs).isOpenMap.image_mem_nhds (hP.and hp2)
  rw [← h1] at h4
  filter_upwards [hc.eventually h4, hp1] with w' ⟨e', ⟨h5, h6⟩, h7⟩ h8
  exact ⟨e', h5, h7, hp h8 h6 h7.symm⟩

/-- `Γ ∘ g` is the orbit map near `e` -/
theorem near_right {Γ : (B → ℂ) → Orb cs} {w : B → ℂ} {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : TFramem cs χ m Γ w e g) (hc : ContinuousAt Γ w) : g (rv cs e) = w ∧ ∀ᶠ e' in 𝓝 e, Γ (g (rv cs e')) = oc cs e' := by
  have h0 : g (rv cs e) = w := h.2.2.self_of_nhds h.1
  obtain ⟨H, hH1, hH2⟩ := frame_inv h.2.1
  have hS : ∀ᶠ e' in 𝓝 e, rv cs e' ∈ H.source := ev_iff.2 (H.open_source.mem_nhds hH1)
  have h1 := near_lift h hc hS
  have h2 : ContinuousAt (fun e' => g (rv cs e')) e := ContinuousAt.comp (g := g) (f := rv cs) (frame_an h.2.1).continuousAt rv_emb.continuous.continuousAt
  have h3 : ∀ᶠ e' in 𝓝 e, ∃ e'', rv cs e'' ∈ H.source ∧ oc cs e'' = Γ (g (rv cs e')) ∧ g (rv cs e'') = g (rv cs e') := by
    have h4 := h2.tendsto
    simp only [h0] at h4
    exact h4.eventually h1
  refine ⟨h0, ?_⟩
  filter_upwards [h3, hS] with e' ⟨e'', a1, a2, a3⟩ a4
  have : e'' = e' := rv_emb.injective (H.injOn a1 a4 (by rw [hH2, hH2, a3]))
  rw [← a2, this]

/-- two maps with the same frame at one lift are equal near the point -/
theorem eq_near {Γ₁ Γ₂ : (B → ℂ) → Orb cs} {w : B → ℂ} {e : Reg cs} {g₁ g₂ : (B → ℂ) → B → ℂ} (h₁ : TFramem cs χ m Γ₁ w e g₁) (h₂ : TFramem cs χ m Γ₂ w e g₂) (c₁ : ContinuousAt Γ₁ w)
    (c₂ : ContinuousAt Γ₂ w) (hg : ∀ᶠ z in 𝓝 (rv cs e), g₁ z = g₂ z) : Γ₁ =ᶠ[𝓝 w] Γ₂ := by
  obtain ⟨H, hH1, hH2⟩ := frame_inv h₂.2.1
  have hS : ∀ᶠ e' in 𝓝 e, rv cs e' ∈ H.source ∧ g₁ (rv cs e') = g₂ (rv cs e') := (ev_iff.2 (H.open_source.mem_nhds hH1)).and (ev_iff.2 hg)
  filter_upwards [near_lift h₁ c₁ hS, near_lift h₂ c₂ hS] with w' ⟨e', ⟨a1, a2⟩, a3, a4⟩ ⟨e'', ⟨b1, b2⟩, b3, b4⟩
  have : e' = e'' := rv_emb.injective (H.injOn a1 b1 (by rw [hH2, hH2, ← a2, a4, b4]))
  rw [← a3, ← b3, this]

/-- **uniqueness of the continuation**: two maps with (T1) on a preconnected open set that are equal near one point are equal -/
theorem uniq_cont (hM : IsIrreducible M) {Γ₁ Γ₂ : (B → ℂ) → Orb cs} {N : Set (B → ℂ)} (hN : IsOpen N) (hNc : IsPreconnected N) (c₁ : ContinuousOn Γ₁ N) (c₂ : ContinuousOn Γ₂ N)
    (f₁ : ∀ w ∈ N, ∀ e, Γ₁ w = oc cs e → ∃ g, TFramem cs χ m Γ₁ w e g) (f₂ : ∀ w ∈ N, ∀ e, Γ₂ w = oc cs e → ∃ g, TFramem cs χ m Γ₂ w e g) {w₀ : B → ℂ} (h0 : w₀ ∈ N) (h : Γ₁ =ᶠ[𝓝 w₀] Γ₂) :
    Set.EqOn Γ₁ Γ₂ N := by
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  let u : Set (B → ℂ) := {w | Γ₁ =ᶠ[𝓝 w] Γ₂}
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hsub : N ⊆ u := by
    refine hNc.subset_of_closure_inter_subset hu ⟨w₀, h0, h⟩ fun w ⟨hw, hwN⟩ => ?_
    have a₁ : ContinuousAt Γ₁ w := c₁.continuousAt (hN.mem_nhds hwN)
    have a₂ : ContinuousAt Γ₂ w := c₂.continuousAt (hN.mem_nhds hwN)
    have hne : (𝓝[u] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hw
    have e0 : Γ₁ w = Γ₂ w := by
      refine tendsto_nhds_unique (a₁.tendsto.mono_left (nhdsWithin_le_nhds (s := u))) ((a₂.tendsto.mono_left (nhdsWithin_le_nhds (s := u))).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with v (hv : Γ₁ =ᶠ[𝓝 v] Γ₂) using hv.self_of_nhds.symm
    obtain ⟨e, he⟩ := oc_surj cs (Γ₁ w)
    obtain ⟨g₁, k₁⟩ := f₁ w hwN e he.symm
    obtain ⟨g₂, k₂⟩ := f₂ w hwN e (by rw [← e0, he])
    obtain ⟨b0, b1⟩ := near_right k₁ a₁
    have b2 : ContinuousAt (fun e' => (g₁ (rv cs e'), e')) e := (ContinuousAt.comp (g := g₁) (f := rv cs) (frame_an k₁.2.1).continuousAt rv_emb.continuous.continuousAt).prodMk continuousAt_id
    have b3 : ∀ᶠ e' in 𝓝 e, Γ₂ (g₁ (rv cs e')) = oc cs e' → g₂ (rv cs e') = g₁ (rv cs e') := by
      have b4 := b2.tendsto
      simp only [b0] at b4
      exact b4.eventually k₂.2.2
    have hcov : ∀ {p : (B → ℂ) → Prop}, (∀ᶠ e' in 𝓝 e, p (rv cs e')) → ∀ᶠ z in 𝓝 (rv cs e), p z := fun h => ev_iff.1 h
    have b4 : ∀ᶠ e' in 𝓝 e, (Γ₁ (g₁ (rv cs e')) = oc cs e' ∧ (Γ₂ (g₁ (rv cs e')) = oc cs e' → g₂ (rv cs e') = g₁ (rv cs e'))) ∧ AnalyticAt ℂ g₁ (rv cs e') ∧ AnalyticAt ℂ g₂ (rv cs e') :=
      (b1.and b3).and ((ev_iff.2 (frame_an k₁.2.1).eventually_analyticAt).and (ev_iff.2 (frame_an k₂.2.1).eventually_analyticAt))
    have b5 : ∀ᶠ z in 𝓝 (rv cs e), ∃ e' : Reg cs, rv cs e' = z ∧ (Γ₁ (g₁ (rv cs e')) = oc cs e' ∧ (Γ₂ (g₁ (rv cs e')) = oc cs e' → g₂ (rv cs e') = g₁ (rv cs e'))) ∧ AnalyticAt ℂ g₁ (rv cs e') ∧ AnalyticAt ℂ g₂ (rv cs e') :=
      hcov (p := fun z => ∃ e' : Reg cs, rv cs e' = z ∧ (Γ₁ (g₁ (rv cs e')) = oc cs e' ∧ (Γ₂ (g₁ (rv cs e')) = oc cs e' → g₂ (rv cs e') = g₁ (rv cs e'))) ∧ AnalyticAt ℂ g₁ (rv cs e') ∧ AnalyticAt ℂ g₂ (rv cs e'))
        (b4.mono fun e' h => ⟨e', rfl, h⟩)
    obtain ⟨r, hr, b6⟩ := Metric.eventually_nhds_iff_ball.1 b5
    have b7 : ∀ᶠ w' in 𝓝 w, ∃ e', rv cs e' ∈ Metric.ball (rv cs e) r ∧ oc cs e' = Γ₁ w' ∧ g₁ (rv cs e') = w' := near_lift k₁ a₁ (ev_iff.2 (Metric.ball_mem_nhds _ hr))
    obtain ⟨w', hw'u, e', c1, c2, c3⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := u) (a := w)) (b7.filter_mono nhdsWithin_le_nhds)).exists
    have c4 : g₁ =ᶠ[𝓝 (rv cs e')] g₂ := by
      have d1 : ContinuousAt g₁ (rv cs e') := by obtain ⟨e₂, d2, -, d3, -⟩ := b6 _ c1; rw [d2] at d3; exact d3.continuousAt
      have d4 : ∀ᶠ z in 𝓝 (rv cs e'), g₁ z ∈ u := d1.eventually (by rw [c3]; exact hu.mem_nhds hw'u)
      filter_upwards [d4, Metric.isOpen_ball.mem_nhds c1] with z d5 d6
      obtain ⟨e₂, d7, ⟨d8, d9⟩, -⟩ := b6 z d6
      rw [d7] at d8 d9
      have d10 : Γ₁ (g₁ z) = Γ₂ (g₁ z) := Filter.EventuallyEq.eq_of_nhds (d5 : Γ₁ =ᶠ[𝓝 (g₁ z)] Γ₂)
      exact (d9 (by rw [← d10, d8])).symm
    have an₁ : AnalyticOnNhd ℂ g₁ (Metric.ball (rv cs e) r) := fun z hz => by obtain ⟨e₂, d2, -, d3, -⟩ := b6 z hz; rw [d2] at d3; exact d3
    have an₂ : AnalyticOnNhd ℂ g₂ (Metric.ball (rv cs e) r) := fun z hz => by obtain ⟨e₂, d2, -, -, d3⟩ := b6 z hz; rw [d2] at d3; exact d3
    have c5 := an₁.eqOn_of_preconnected_of_eventuallyEq an₂ (convex_ball _ _).isPreconnected c1 c4
    exact eq_near k₁ k₂ a₁ a₂ (by filter_upwards [Metric.ball_mem_nhds _ hr] with z hz using c5 hz)
  exact fun w hw => Filter.EventuallyEq.eq_of_nhds (hsub hw)

end Uniq

theorem unitProof_ORTHM : UNIT_ORTHM := by
  intro B W _ _ M _ _ cs hM χ m hm ω hω
  refine ⟨?_, fun p hp => ⟨?_, fun k hk s hs => ?_⟩⟩
  · obtain ⟨-, -, -, -, -, h⟩ := unitProof_BOUNDM B W M cs hM χ m hm
    obtain ⟨p, h1, h2, -⟩ := h ω hω
    exact ⟨p, h1, h2⟩
  · obtain ⟨g, hg1, hg2, hg3, hg4⟩ := PP_symm cs hm hM hω hp
    refine ⟨fun x hx j => edge_real cs hm hM hω hp hx j, fun x hx t ht => PP_hom cs hm hM hω hp hx ht, PP_homeo cs hm hM hω hp, PP_faces cs hm hM hω hp, g, fun x hx => PP_an cs hm hM hω hp hx,
      fun x hx => PP_inv cs hm hM hω hp hx, hg4, fun x hx => ⟨(PP_open cs hm hM hω hp fun j => (hx j).le).1 hx, hg2 x fun j => (hx j).le⟩, fun y hy => ⟨hg3 y hy, (hg1 y fun j => (hy j).le).2⟩⟩
  · classical
    obtain ⟨ρ, ψ, h1, h2, h3⟩ := QQ_inv cs hm hM hω hp hs hk (O := fun _ => Set.univ) (fun y _ => Filter.univ_mem)
    set S := Rays k (Set.Ioo (-Real.pi) Real.pi) with hS
    let U : Set (B → ℂ) := ⋃ y ∈ S, Metric.ball y (ρ y)
    have hUo : IsOpen U := isOpen_biUnion fun y _ => Metric.isOpen_ball
    have hSU : S ⊆ U := fun y hy => Set.mem_biUnion hy (Metric.mem_ball_self (h1 y hy).1)
    have hU : ∀ w ∈ U, AnalyticAt ℂ ψ w ∧ ψ w ∈ tube M ∧ QQ k s p (ψ w) = w := fun w hw => by
      obtain ⟨y, hy, hw⟩ := Set.mem_iUnion₂.1 hw
      exact h3 y hy w hw
    have hP : ∀ x ∈ oCh M, ∀ j, 0 < s j * PP p x j := fun x hx j => mul_pos (hs j) ((PP_open cs hm hM hω hp fun j => (hx j).le).1 hx j)
    obtain ⟨g, -, -, hg3, -⟩ := PP_symm cs hm hM hω hp
    have hx0 : g (fun _ => 1) ∈ oCh M := hg3 _ fun _ => one_pos
    have hr0 : re2c (g fun _ => 1) ∈ LINEZ.RegC cs := tube_reg cs hM χ (re2c_tube.2 hx0)
    have h00 : vc cs ((vcH cs).symm (re2c (g fun _ => 1))) = re2c (g fun _ => 1) := (vcH cs).apply_symm_apply _
    let e₀ : Reg cs := ⟨(vcH cs).symm (re2c (g fun _ => 1)), (LINEZ.regC_iff cs _).1 (by rw [h00]; exact hr0)⟩
    let E : (B → ℂ) → Reg cs := fun w => lif cs e₀ (ψ w)
    have hE : ∀ w ∈ U, vc cs (E w).1 = ψ w := fun w hw => lif_vc cs e₀ (tube_reg cs hM χ (hU w hw).2.1)
    let Γ : (B → ℂ) → Orb cs := fun w => oc cs (E w)
    have hfr : ∀ w ∈ U, TFramem cs χ m Γ w (E w) (QQ k s p) := fun w hw => by
      have ht : vc cs (E w).1 ∈ tube M := by rw [hE w hw]; exact (hU w hw).2.1
      refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
      · exact (QQ_frame cs hm hM hω hp hs hk ht).1
      · exact (QQ_frame cs hm hM hω hp hs hk ht).2
      · have k1 : ∀ᶠ e' : Reg cs in 𝓝 (E w), rv cs e' ∈ tube M := ev_iff.2 ((good_tube cs χ m hM).1.mem_nhds ht)
        filter_upwards [(continuous_fst.tendsto (w, E w)).eventually (hUo.mem_nhds hw), (continuous_snd.tendsto (w, E w)).eventually k1] with q k2 k3 k4
        have k5 : E q.1 = q.2 := oc_tube cs (by rw [hE _ k2]; exact (hU _ k2).2.1) k3 k4
        rw [← k5, hE _ k2]; exact (hU _ k2).2.2
    have hΓc : ContinuousOn Γ U := fun w hw => by
      have k1 : ContinuousAt E w := ContinuousAt.comp (g := lif cs e₀) (f := ψ) (lif_cont cs hM χ e₀ (hU w hw).2.1) (hU w hw).1.continuousAt
      exact (ContinuousAt.comp (g := oc cs) (f := E) (oc_cont cs).continuousAt k1).continuousWithinAt
    have hT1 : ∀ w ∈ U, ∀ e, Γ w = oc cs e → ∃ g, TFramem cs χ m Γ w e g := fun w hw e he => frame_lift cs m (hfr w hw) he
    have hinj : Set.InjOn Γ U := fun w hw w' hw' h => by
      have k1 : E w = E w' := oc_tube cs (by rw [hE w hw]; exact (hU w hw).2.1) (by rw [hE w' hw']; exact (hU w' hw').2.1) h
      rw [← (hU w hw).2.2, ← (hU w' hw').2.2, ← hE w hw, ← hE w' hw', k1]
    refine ⟨U, ψ, Γ, hUo, hSU, fun w hw => (hU w hw).1, fun w hw => (hU w hw).2, fun x hx t ht => ⟨hSU ⟨t, ht, _, hP x hx, rfl⟩, h2 x hx t ht⟩, fun w hw => ⟨E w, hE w hw, hfr w hw⟩, hΓc, hT1, hinj, fun I hI hIs O hO hRO => ?_⟩
    have hsub : Rays k I ⊆ S := by
      rintro _ ⟨t, ht, r, hr, rfl⟩
      exact ⟨t, hIs ht, r, hr, rfl⟩
    have hex : ∀ y ∈ Rays k I, ∃ r : ℝ, 0 < r ∧ Metric.ball y r ⊆ O ∩ U := fun y hy => Metric.isOpen_iff.1 (hO.inter hUo) y ⟨hRO hy, hSU (hsub hy)⟩
    choose! ρ' hρ1 hρ2 using hex
    let N : Set (B → ℂ) := ⋃ y ∈ Rays k I, Metric.ball y (ρ' y)
    have hNO : N ⊆ O ∩ U := Set.iUnion₂_subset fun y hy => hρ2 y hy
    have hNU : N ⊆ U := fun w hw => (hNO hw).2
    have hNo : IsOpen N := isOpen_biUnion fun y _ => Metric.isOpen_ball
    have hNc : IsPreconnected N := balls_conn (rays_conn hk hI) hρ1
    refine ⟨N, hNo, hNc, hNO, fun y hy => Set.mem_biUnion hy (Metric.mem_ball_self (hρ1 y hy)), fun Γ' c' f' ⟨w₀, hw₀, e₁, he₁, hf₁⟩ => ?_⟩
    have k1 : e₁ = E w₀ := Subtype.ext (vc_inj cs (by rw [he₁, hE w₀ (hNU hw₀)]))
    rw [k1] at hf₁
    refine uniq_cont hM hNo hNc c' (hΓc.mono hNU) f' (fun w hw => hT1 w (hNU hw)) hw₀ ?_
    exact eq_near hf₁ (hfr w₀ (hNU hw₀)) (c'.continuousAt (hNo.mem_nhds hw₀)) ((hΓc.mono hNU).continuousAt (hNo.mem_nhds hw₀)) (Eventually.of_forall fun _ => rfl)

end ORTHM
