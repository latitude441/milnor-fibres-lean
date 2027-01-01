/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.LemSigclosed
public import Library.MilnorTools.PlanQmap
public import Library.MilnorTools.SectionEEx
public import Library.MilnorTools.LocClosed
public import Library.MilnorTools.ConeDense

@[expose] public section

/-!
# The period map (Theorem 3.5)

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Theorem 3.5. For `m ≥ 2` there is a homeomorphism `Ψ` of `V_ℂ` such that (1) `Ψ(0) = 0`, `Ψ(C) = C`, `Ψ` commutes with `W`, with the complex conjugation and with `ζ = e^(πi/D)`, and `Ψ(r^κ z) = r Ψ(z)` for `r > 0`; (2) for each facet `A` the set `Ψ(C_1(A)°)` consists of regular points and near it there is a basis `u_a` of the real flat functions with `u_a(Ψ(∑ ψ_b ρ_1(b))) = ψ_a`; (3) a regular point at which all real flat functions are real is in `Ψ(C_1)`.

HAND PROOF of `thm_period`.
1. Existence (`per_ex`). For even `m` the real flat functions are the real combinations of the coordinates of the equivariant polynomial map of Proposition 6.1 (`per_even`). For odd `m` the map is constructed by induction on the rank (`per_odd`). The result is a homeomorphism `Φ'` of `V_ℂ`, from the space with the flat functions to the space with the fan, that commutes with the symmetries and carries the chamber to the chamber, and a real structure `R`, with this property: near each regular point `e`, for each facet `A` whose open star contains `Φ'(e)`, the flat coordinates of `Φ'` at `A` are a frame of flat functions that belong to `R`. Put `Ψ = Φ'⁻¹`.
2. Part (1). The symmetries, `0` and the chamber pass from `Φ'` to its inverse. For the radial law, the flat coordinates are flat functions, so they have degree `κ`. So `Φ'(e^t x) = e^(κt) Φ'(x)` at the regular points, and then at all points by continuity. This is `Ψ(r^κ z) = r Ψ(z)` (`radial'`).
3. Part (2) (`facet_basis`). Let `S` be the set of the regular points `e` for which `Φ'(e)` is in the star of `A` with coordinates of positive real part. The set `S` is open, and the flat coordinates at `A` are functions `u_a` on it. By step 1 they are near each point a frame that belongs to `R`, and each element of `R` is a real combination of them. A point `z = ∑ ψ_a ρ_1(a)` with all `ψ_a > 0` is on no mirror, so `Ψ(z)` is regular. The flat coordinates of `z` at `A` are the numbers `ψ_a` (`cone_flat`). So `Ψ(z) ∈ S` and `u_a(Ψ(z)) = ψ_a`.
4. Part (3) (`real_cone`). Let all elements of `R` be real at the regular point `e`. The fan is complete, so `Φ'(e)` is in the star of a facet `A`. Its flat coordinates at `A` are values of elements of `R`, so they are real. Their imaginary parts are the coordinates of `Φ'(e)` on the second copy, so these are `0`. So `Φ'(e) ∈ C_1`.

FIDELITY STATEMENT. The theorem is for each finite irreducible `W`, each two-colouring and each `m ≥ 2`. `VC cs` is `V_ℂ`, `Reg cs` the regular points, `Ch cs` the chamber `C`, `cj` the complex conjugation, `zc cs t` the multiplication by `e^(it)`, `Cl` the vertices, `Fcs χ st m` the facets of `Δ`, `rv χ m false a` is `ρ_1(a)`, `C1o cs χ m A` is `C_1(A)°`, `SETCMP.Cone1` is `C_1`, `IsRl cs χ m R` says that `R` is the real structure of Section 3.3, and `IsFramem` says that `n` flat functions have an invertible derivative.
Differences: none in the clauses (1), (2), (3). The basis is indexed by the nodes through a bijection onto `A`. The theorem also names `st`, that is `i ↦ i*`, and it says also `IsPR`, that is the property of step 1 at the points of each star.
READER VERDICTS. No separate reader has a line for `thm_period`. The same clauses are in `MilnorFibres.PeriodExistence.period_map`, which was read; see CORRESPONDENCE.md at Theorem 3.5.
-/

namespace HOLM
end HOLM

set_option autoImplicit false


noncomputable section

namespace Z3Per

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open SOLM (IsSolm)

open HREALM (IsRealFormm)

open ORTHM (IsFramem)

open HOLM (FlatCo)

open ODDPLAN (uS)

open Z3Flat

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem real_lin (hR : IsRealFormm cs χ m R) {e : Reg cs} {ι : Type} [Fintype ι] {f : ι → (B → ℂ) → ℂ} (hf : ∀ k, f k ∈ R e) (c : ι → ℝ) : (fun z => ∑ k, (c k : ℂ) * f k z) ∈ R e := by
  obtain ⟨q, -, hq⟩ := hR.1 e
  choose d hd using fun k => (hq.self_of_nhds (f k)).1 (hf k)
  refine (hq.self_of_nhds _).2 ⟨fun i => ∑ k, c k * d k i, ?_⟩
  filter_upwards [eventually_all.2 hd] with z hz
  simp only [hz, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by push_cast; ring

/-- a frame of members of `R` is a basis of the real flat functions -/
theorem real_span (hR : IsRealFormm cs χ m R) {e : Reg cs} {g : (B → ℂ) → B → ℂ} (hg : IsFramem cs χ m g e) (hgR : ∀ i, (fun z => g z i) ∈ R e) {f : (B → ℂ) → ℂ} (hf : f ∈ R e) : ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * g z i := by
  obtain ⟨q, hq, hq2⟩ := hR.1 e
  have hq3 := hq2.self_of_nhds
  obtain ⟨N, hN⟩ := CLMAXI.real_mat (q := q) fun i => (hq3 _).1 (hgR i)
  have hU := GLUEM.frame_unit hg hq hN
  obtain ⟨d, hd⟩ := (hq3 f).1 hf
  refine ⟨fun i => ∑ l, d l * N⁻¹ l i, ?_⟩
  filter_upwards [hN, hd] with z h1 h2
  have h3 : q z = (N⁻¹.map ((↑) : ℝ → ℂ)).mulVec (g z) := by
    have h1' : g z = (N.map ((↑) : ℝ → ℂ)).mulVec (q z) := h1
    rw [h1', Matrix.mulVec_mulVec]
    have : N⁻¹.map ((↑) : ℝ → ℂ) * N.map ((↑) : ℝ → ℂ) = 1 := by
      have h4 := congrArg (fun A : Matrix B B ℝ => A.map (Complex.ofRealHom)) (Matrix.nonsing_inv_mul N ((Matrix.isUnit_iff_isUnit_det N).1 hU))
      simp only [Matrix.map_mul] at h4
      refine h4.trans ?_
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [this, Matrix.one_mulVec]
  rw [h2]
  have h5 : ∀ l, q z l = ∑ i, ((N⁻¹ l i : ℝ) : ℂ) * g z i := fun l => congrFun h3 l
  simp only [h5, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by push_cast; ring

/-- `Φ'` (the inverse of the map `Ψ` of the paper) is a period map, and near each regular point the flat coordinates of the fan are a frame of REAL flat functions -/
structure IsPR (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Φ' : VC cs ≃ₜ VC cs) : Prop where
  hol : EXTENDM.IsHolForm cs χ st m Φ'
  real : IsRl cs χ m R
  perR : ∀ (e : Reg cs) C y f A x, Fct χ st m C y f A → Enu χ st m C x → (∃ w, FlatCo cs χ st m C y A x (Φ' e.1) w) →
    ∃ g, IsFramem cs χ m g e ∧ (∀ i, (fun z => g z i) ∈ R e) ∧ ∀ᶠ e' : Reg cs in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x (Φ' e'.1) w → w = g (vc cs e'.1)

theorem per_odd (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 2 ≤ m) (ho : Odd m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : ∃ R Φ', IsPR cs χ st m R Φ' := by
  obtain ⟨R, Hb, Φ, hk⟩ := L101ODD.pkg_odd (Fintype.card B + 1) m ⟨ho, hm2⟩ B W M cs hM (Nat.lt_succ_self _) χ st hst
  obtain ⟨Φ', hP, hH⟩ := hk.ext
  obtain ⟨ω, p, c, x, h1, h2, -, h3, -⟩ := hk.belts.anch
  refine ⟨R, Φ', hH, ⟨hk.belts.real, ω, p, h1, h2, h3⟩, fun e C y f A x hA hx hw => ?_⟩
  simp only [hP] at hw ⊢
  exact hk.perR e C y f A x hA hx hw

/-- the real span of the coordinates of `Q` -/
def RQ (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) (e : Reg cs) : Set ((B → ℂ) → ℂ) := {f | ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * Q z i}

theorem q_frame {Q : (B → ℂ) → B → ℂ} (hQ : EVEN.IsQ cs χ m Q) (e : Reg cs) : IsFramem cs χ m Q e := by
  have hz : vc cs e.1 ∈ EVEN.Rg cs := (GLU.Rg_iff e.1).2 e.2
  refine ⟨fun i => (hQ.sol _ hz _).2 ⟨fun k => if k = i then 1 else 0, Eventually.of_forall fun z => ?_⟩, (hQ.inv _).2 hz⟩
  simp

theorem rq_form {Q : (B → ℂ) → B → ℂ} (hQ : EVEN.IsQ cs χ m Q) : IsRealFormm cs χ m (RQ cs Q) := by
  refine ⟨fun e => ⟨Q, q_frame hQ e, Eventually.of_forall fun e' f => Iff.rfl⟩, ?_⟩
  rintro w e f f' ⟨c, hc⟩ hf
  refine ⟨fun k => ∑ i, c i * (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot k)) i, ?_⟩
  have h1 : ∀ᶠ e' : VC cs in 𝓝 e.1, f (vc cs (w • e')) = ∑ i, (c i : ℂ) * Q (vc cs (w • e')) i := by
    have h2 : Tendsto (fun e' : VC cs => vc cs (w • e')) (𝓝 e.1) (𝓝 (vc cs (w • e.1))) := by
      have : (fun e' : VC cs => vc cs (w • e')) = fun e' => CLHREAL.wC cs w (vcH cs e') := by funext e'; exact (CLHREAL.wC_vc cs w e').symm
      rw [this, ← CLHREAL.wC_vc cs w e.1]
      exact ((CLHREAL.wC cs w).continuous.comp (vcH cs).continuous).tendsto e.1
    exact h2.eventually hc
  have h3 : ∀ᶠ e' : VC cs in 𝓝 e.1, f' (vcH cs e') = ∑ k, ((∑ i, c i * (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot k)) i : ℝ) : ℂ) * Q (vcH cs e') k := by
    filter_upwards [hf, h1] with e' a1 a2
    refine a1.trans (a2.trans ?_)
    have a3 : ∀ i, Q (vc cs (w • e')) i = ∑ k, Q (vc cs e') k * (((F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot k)) i : ℝ) : ℂ) := fun i => by
      rw [← CLHREAL.wC_vc cs w e', ← GLU.wC_eq, hQ.equi]
      simp [EVEN.wC, cv]
    simp only [a3, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by push_cast; show _ = _ * Q (vc cs e') i; ring
  rw [← eventually_map (m := vcH cs) (P := fun z => f' z = ∑ k, ((∑ i, c i * (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot k)) i : ℝ) : ℂ) * Q z k), (vcH cs).map_nhds_eq] at h3
  exact h3

/-- for even `m` the coordinates of the equivariant flat map are real flat functions -/
theorem q_real (hM : IsIrreducible M) (hm : 1 ≤ m) (he : Even m) (hR : IsRl cs χ m R) {Q : (B → ℂ) → B → ℂ} (hQ : EVEN.IsQ cs χ m Q) (e : Reg cs) (i : B) : (fun z => Q z i) ∈ R e := by
  obtain ⟨hF, ω, p, hω, hp, hs⟩ := hR
  have hb : ∀ i, BOUNDM.BVm cs χ m (OBEDGE.tube M) fun z => Q z i := fun i => by
    refine ⟨fun z hz => ?_, (continuous_apply i).comp_continuousOn fun z _ => (hQ.ana z).continuousAt.continuousWithinAt⟩
    obtain ⟨e', rfl⟩ := reg_of (OBEDGE.noMirror_tube cs) hz
    exact (q_frame hQ e').1 i
  have hre : ∀ l i, (Q (cv (ω l)) i).im = 0 := fun l i => by
    have h1 := congrFun (hQ.real (cv (ω l))) i
    have h2 : (fun i => (starRingEnd ℂ) (cv (ω l) i)) = cv (ω l) := by funext i; simp [cv]
    rw [h2] at h1
    exact Complex.conj_eq_iff_im.1 h1.symm
  have hu : ∀ l, ∃ s : ℝ, (s : ℂ) * uS χ m l = 1 := fun l => by
    obtain ⟨k, rfl⟩ := he
    unfold uS
    split_ifs
    · refine ⟨(-1) ^ k, ?_⟩
      rw [pow_add, ← mul_pow, Complex.I_mul_I]; push_cast; rw [← mul_pow]; norm_num
    · exact ⟨1, by simp⟩
  choose s hs' using hu
  have ht : ∀ e : Reg cs, vc cs e.1 ∈ OBEDGE.tube M → RQ cs Q e ⊆ R e := fun e he' f hf => by
    obtain ⟨c, hc⟩ := hf
    refine RAYM.real_germ hF (real_lin hF (f := fun i z => Q z i) (fun i => ?_) c) (hc.mono fun z hz => hz.symm)
    refine (hs e he' _).2 ⟨fun l => (Q (cv (ω l)) i).re * s l, ?_⟩
    filter_upwards [OBEDGE.isOpen_tube.mem_nhds he'] with z hz
    refine (BOUNDM.expand cs χ m hm hM hω hp.1 hp.2 (hb i) z (subset_closure hz)).trans (Finset.sum_congr rfl fun l _ => ?_)
    have h1 : Q (cv (ω l)) i = ((Q (cv (ω l)) i).re : ℂ) := Complex.ext rfl (by simp [hre])
    rw [h1, Complex.ofReal_mul, Complex.ofReal_re]
    linear_combination (-(((Q (cv (ω l)) i).re : ℂ) * p l z)) * hs' l
  exact form_le hM (rq_form hQ) hF ht e ⟨fun k => if k = i then 1 else 0, Eventually.of_forall fun z => by
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ i) h)]; simp⟩

theorem per_even (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 2 ≤ m) (he : Even m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : ∃ R Φ', IsPR cs χ st m R Φ' := by
  have hm : 1 ≤ m := by omega
  obtain ⟨R, hR⟩ := real_ex hM χ hm
  obtain ⟨Q, hQ⟩ := EV6Q.unitProof_QMAP B W M cs hM χ m hm he
  obtain ⟨Φ', hH, hΦ⟩ := EVMIL.glue cs hM χ m hm2 he st hst Q hQ
  refine ⟨R, Φ', hH, hR, fun e₁ C y f A x hA hx _ => ?_⟩
  have fin : ∀ {C : Set (ℤ × B)} {y f} {A : Set Cl}, Fct χ st m C y f A → ∃ A' : Finset Cl, (A' : Set Cl) = A := fun {C y f A} h => ⟨(FLATCHARTS.A_fin hM χ hst h).toFinset, by simp⟩
  obtain ⟨A, rfl⟩ := fin hA
  have fA : (A : Set Cl) ∈ Fcs χ st m := by rw [fct_fac hM χ hm hst hA 0]; exact fac_mem hM χ hm hst hA.clu _ _
  obtain ⟨Y, hY⟩ := GLU.yv_basis hM χ hm2 hst he fA
  obtain ⟨e, -, a2, -⟩ := GLU.cone_eq hM χ hst he hY hA hx
  let Y₁ : Module.Basis B ℝ (B → ℝ) := Y.reindex e.symm
  have hY₁ : ∀ i, Y₁ i = (y (x i) : B → ℝ) := fun i => by rw [Module.Basis.reindex_apply, Equiv.symm_symm, a2]
  let L := GLU.cL Y₁
  have hz : vc cs e₁.1 ∈ EVEN.Rg cs := (GLU.Rg_iff e₁.1).2 e₁.2
  refine ⟨fun z => L (Q z), ⟨fun i => ?_, ?_⟩, fun i => ?_, Eventually.of_forall fun e' w => ?_⟩
  · refine (hQ.sol _ hz _).2 ⟨fun k => L (fun j => if k = j then 1 else 0) i, Eventually.of_forall fun z => ?_⟩
    have := congrFun (LinearMap.pi_apply_eq_sum_univ L.toLinearEquiv.toLinearMap (Q z)) i
    refine this.trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  · obtain ⟨g, hg⟩ := (hQ.inv _).2 hz
    refine ⟨g.trans L, ?_⟩
    have := L.comp_fderiv (f := Q) (x := vc cs e₁.1)
    refine Eq.trans ?_ this.symm
    rw [← hg]; rfl
  · refine RAYM.real_germ hR.form (real_lin hR.form (f := fun i z => Q z i) (q_real hM hm he hR hQ e₁) fun k => Y₁.equivFun (fun j => if k = j then 1 else 0) i) (Eventually.of_forall fun z => ?_)
    have := congrFun (LinearMap.pi_apply_eq_sum_univ L.toLinearEquiv.toLinearMap (Q z)) i
    refine Eq.trans ?_ this.symm
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    refine Eq.trans ?_ (GLU.cL_apply Y₁ (fun j => if k = j then 1 else 0) i).symm
    have h1 : GLU.Rp (fun j => if k = j then (1 : ℂ) else 0) = fun j => if k = j then (1 : ℝ) else 0 := by funext j; simp only [GLU.Rp]; split_ifs <;> simp
    have h2 : GLU.Ip (fun j => if k = j then (1 : ℂ) else 0) = 0 := by funext j; simp only [GLU.Ip]; split_ifs <;> simp
    rw [h1, h2, map_zero]; simp
  · rintro ⟨D, y', f', A', x', G, lam, mu, g1, g2, g3, g4, g5, g6, g7, rfl⟩
    obtain ⟨A', rfl⟩ := fin g1
    obtain ⟨k1, k2⟩ := GLU.flat_D hM χ hm2 hst he hA g1 g2 hx g3 g4 g5 g6 g7
    simp only [← hY₁] at k1 k2
    show _ = L (Q (vc cs e'.1))
    rw [hΦ]
    funext i
    rw [GLU.cL_apply, k1, k2, GLU.eqF, GLU.eqF, mul_comm]; rfl

/-- **the period map with its real structure exists for each `m ≥ 2`** -/
theorem per_ex (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 2 ≤ m) : ∃ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧ ∃ R Φ', IsPR cs χ st m R Φ' := by
  letI : Quiver.{0} B := ⟨fun _ _ => Empty⟩
  haveI : (i j : B) → Fintype (i ⟶ j) := fun _ _ => (inferInstance : Fintype Empty)
  obtain ⟨st, hst⟩ := ENDN.st_ex (cs := cs) hM χ
  exact ⟨st, hst, (Nat.even_or_odd m).elim (fun h => per_even hM χ hm2 h hst) fun h => per_odd hM χ hm2 h hst⟩

section Cone

variable (hM : IsIrreducible M) (χ) (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- the flat coordinates of a point of the cone over the facet `A` -/
theorem cone_flat {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) {lam : Cl → ℝ} (hl : ∀ a, 0 ≤ lam a) {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} (hF : Fct χ st m C y f (A : Set Cl)) {x : B → ℤ × B} (hx : Enu χ st m C x) :
    FlatCo cs χ st m C y (A : Set Cl) x (toVC cs (∑ a ∈ A, lam a • rv χ m false a)) fun i => (lam (cl χ st m (x i) (y (x i))) : ℂ) := by
  have hm : 1 ≤ m := by omega
  set z : V × V := ∑ a ∈ A, lam a • rv χ m false a with hz
  obtain ⟨h1, h2⟩ := SETCMP.cone_crd hM χ hm2 hst hA hl
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  have hzS : z ∈ Stc χ st m A := by
    rw [Stc_eq hM χ hm2 hst]
    refine ⟨A, (MP hM χ hm2 hst).self hAF, fun i hi => ?_, fun i _ => congrFun h1 i⟩
    have h := (MP hM χ hm2 hst).uni ((MP hM χ hm2 hst).self hAF) (fun i => if i ∈ A then lam i else 0) (fun _ => 0) (fun i => by split_ifs; exacts [hl i, le_rfl]) (fun _ => le_rfl)
      (fun i hi => ite_eq_right hi) (fun _ _ => rfl) z (by
        rw [Finset.sum_eq_zero (s := A) (f := fun b => (0 : ℝ) • (MP hM χ hm2 hst).r2 b) fun b _ => zero_smul _ _, add_zero]
        exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]; rfl)
    exact (congrFun h.1 i).trans (ite_eq_right hi)
  have hfl := ENDC.flatCo hM χ hm2 hst hF hx hzS
  convert hfl using 1
  funext i
  have hi : cl χ st m (x i) (y (x i)) ∈ A := Finset.mem_coe.1 ((hF.vec _).2 ⟨x i, hx.1 i, rfl⟩)
  have h3 := h2 _ hi
  unfold QU
  rw [h1, ← hz] at *
  rw [h3]
  simp

include hM hst hm2 in
/-- clause (3): real values of all real flat functions only on the cone -/
theorem real_cone {Φ' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') (e : Reg cs) (h : ∀ f ∈ R e, (f (vc cs e.1)).im = 0) : Φ' e.1 ∈ SETCMP.Cone1 cs χ st m := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A, hA, hz⟩ := GLU.Stc_cover hM χ hm2 hst ((toVC cs).symm (Φ' e.1))
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hF.clu
  have hfl := ENDC.flatCo hM χ hm2 hst hF hx hz
  rw [LinearEquiv.apply_symm_apply] at hfl
  obtain ⟨g, hg, hgR, hgv⟩ := hP.perR e C y f (A : Set Cl) x hF hx ⟨_, hfl⟩
  have hv := hgv.self_of_nhds _ hfl
  have h1 := EXTENDM.phi_zero χ hM hm2 hst hz fun a ha => by
    have ha' : a ∈ (A : Set Cl) := ha
    rw [vert_rng hM χ hst hF hx] at ha'
    obtain ⟨i, rfl⟩ := ha'
    rw [show QU χ st m A _ (cl χ st m (x i) (y (x i))) = g (vc cs e.1) i from congrFun hv i]
    exact h _ (hgR i)
  exact (SETCMP.cone_iff hM χ hm2 hst _).2 fun b => congrFun h1 b

include hM hst hm2 in
/-- at a regular point of the cone all real flat functions are real -/
theorem cone_real {Φ' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') (e : Reg cs) (h : Φ' e.1 ∈ SETCMP.Cone1 cs χ st m) : ∀ f ∈ R e, (f (vc cs e.1)).im = 0 := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A, hA, lam, hl, h⟩ := h
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hF.clu
  have hfl := cone_flat χ hM hm2 hst hA hl hF hx
  rw [← h] at hfl
  obtain ⟨g, hg, hgR, hgv⟩ := hP.perR e C y f (A : Set Cl) x hF hx ⟨_, hfl⟩
  have hv := hgv.self_of_nhds _ hfl
  intro φ hφ
  obtain ⟨c, hc⟩ := real_span hP.real.form hg hgR hφ
  rw [hc.self_of_nhds, ← hv, Complex.im_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [← Complex.ofReal_mul, Complex.ofReal_im]

include hM hst hm2 in
/-- the radial law -/
theorem radial {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') (t : ℝ) (e : VC cs) : Φ' (mv cs (t : ℂ) e) = Real.exp (EXTENDM.ka χ m * t) • Φ' e := by
  obtain ⟨Φ, hP, hPer, -, -⟩ := EXTENDM.restr hH
  have hD : Dense (Reg cs) := by
    have h := (EXTENDM.off_dense hM χ).preimage (tv cs).symm.isOpenMap
    have h2 : (tv cs).symm ⁻¹' {z : V × V | ¬ OnMir cs z} = Reg cs := Set.ext fun e => reg_mir e
    rwa [h2] at h
  have hc : IsClosed {e : VC cs | Φ' (mv cs (t : ℂ) e) = Real.exp (EXTENDM.ka χ m * t) • Φ' e} :=
    isClosed_eq (Φ'.continuous.comp (EXTENDM.mvH cs (t : ℂ)).continuous) ((continuous_const_smul (Real.exp (EXTENDM.ka χ m * t))).comp Φ'.continuous)
  have h2 : Reg cs ⊆ {e : VC cs | Φ' (mv cs (t : ℂ) e) = Real.exp (EXTENDM.ka χ m * t) • Φ' e} := fun e he => by
    have h3 := EXTENDM.dil χ hM hm2 hst hPer ⟨e, he⟩ t
    have h4 : ∀ e : Reg cs, TT Φ 1 e = (toVC cs).symm (Φ' e.1) := fun e => by
      rw [hP]; unfold ENDN.TT; rw [one_smul]; rfl
    rw [h4, h4, ← map_smul] at h3
    exact (toVC cs).symm.injective h3
  exact (hc.closure_subset_iff.2 h2) (hD e)

theorem vc_rsmul (cs : CoxeterSystem M W) (r : ℝ) (e : VC cs) : vc cs (r • e) = (r : ℂ) • vc cs e := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [← map_smul, EXTENDM.vc_smul]; ext i; simp

theorem mv_real (cs : CoxeterSystem M W) (t : ℝ) (e : VC cs) : mv cs (t : ℂ) e = Real.exp t • e := vc_inj cs (by rw [vc_mv, vc_rsmul, Complex.ofReal_exp])

include hM hst hm2 in
theorem radial' {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') {r : ℝ} (hr : 0 < r) (e : VC cs) : Φ'.symm ((r ^ (((m : ℝ) * χ.order + 2) / 2)) • e) = r • Φ'.symm e := by
  rw [Homeomorph.symm_apply_eq]
  have h := radial χ hM hm2 hst hH (Real.log r) (Φ'.symm e)
  rw [mv_real, Real.exp_log hr, Φ'.apply_symm_apply] at h
  rw [h, Real.rpow_def_of_pos hr, mul_comm]; rfl

include hM hst hm2 in
/-- **clause (2)**: near `Ψ(C_1(A)°)` one basis of the real flat functions with the coordinates of the cone as values -/
theorem facet_basis {Φ' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) :
    ∃ (a : B ≃ A) (O : Set (B → ℂ)) (u : (B → ℂ) → B → ℂ), IsOpen O ∧ (∀ z ∈ O, ∃ e : Reg cs, vc cs e.1 = z) ∧
      (∀ ψ : B → ℝ, (∀ i, 0 < ψ i) → vc cs (Φ'.symm (toVC cs (∑ i, ψ i • rv χ m false (a i).1))) ∈ O ∧ u (vc cs (Φ'.symm (toVC cs (∑ i, ψ i • rv χ m false (a i).1)))) = fun i => (ψ i : ℂ)) ∧
      ∀ e : Reg cs, vc cs e.1 ∈ O → IsFramem cs χ m u e ∧ (∀ i, (fun z => u z i) ∈ R e) ∧ ∀ f ∈ R e, ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * u z i := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hF.clu
  have hr := vert_rng hM χ hst hF hx
  have hi := vert_inj hM χ hst hF hx
  let a : B ≃ A := Equiv.ofBijective (fun i => ⟨cl χ st m (x i) (y (x i)), Finset.mem_coe.1 (by rw [hr]; exact ⟨i, rfl⟩)⟩)
    ⟨fun i j h => hi (congrArg Subtype.val h), fun a => by
      have := Finset.mem_coe.2 a.2
      rw [hr] at this
      obtain ⟨i, h⟩ := this; exact ⟨i, Subtype.ext h⟩⟩
  have ha : ∀ i, (a i).1 = cl χ st m (x i) (y (x i)) := fun i => rfl
  let S : Set (VC cs) := {e | e ∈ Reg cs ∧ ∃ w, FlatCo cs χ st m C y (A : Set Cl) x (Φ' e) w ∧ ∀ i, 0 < (w i).re}
  let u : (B → ℂ) → B → ℂ := fun z => if h : ∃ w, FlatCo cs χ st m C y (A : Set Cl) x (Φ' ((vcH cs).symm z)) w then h.choose else 0
  have hu : ∀ e : Reg cs, ∀ w, FlatCo cs χ st m C y (A : Set Cl) x (Φ' e.1) w → u (vc cs e.1) = w := fun e w hw => by
    have h1 : ∃ w, FlatCo cs χ st m C y (A : Set Cl) x (Φ' ((vcH cs).symm (vc cs e.1))) w := ⟨w, by rw [show (vcH cs).symm (vc cs e.1) = e.1 from (vcH cs).symm_apply_apply e.1]; exact hw⟩
    have h2 : u (vc cs e.1) = h1.choose := dite_eq_left h1
    have h3 : FlatCo cs χ st m C y (A : Set Cl) x (Φ' e.1) h1.choose :=
      (congrArg (fun t => FlatCo cs χ st m C y (A : Set Cl) x (Φ' t) h1.choose) (show (vcH cs).symm (vc cs e.1) = e.1 from (vcH cs).symm_apply_apply e.1)).mp h1.choose_spec
    obtain ⟨g, -, -, hg⟩ := hP.perR e C y f _ x hF hx ⟨w, hw⟩
    rw [h2]
    exact (hg.self_of_nhds _ h3).trans (hg.self_of_nhds _ hw).symm
  have hSo : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun e he => ?_
    obtain ⟨h1, w, hw, hw0⟩ := he
    filter_upwards [(CLFOLDOPP.isOpen_reg (cs := cs)).mem_nhds h1, Φ'.continuous.continuousAt.eventually (LIFTM.star_near hM χ hst hm2 hF hx hw hw0)] with e' h2 h3 using ⟨h2, h3⟩
  have hmem : ∀ e, vc cs e ∈ vcH cs '' S ↔ e ∈ S := fun e => ⟨by rintro ⟨e', h, h'⟩; rwa [← vc_inj cs h'], fun h => ⟨e, h, rfl⟩⟩
  refine ⟨a, vcH cs '' S, u, (vcH cs).isOpenMap _ hSo, ?_, fun ψ hψ => ?_, fun e he => ?_⟩
  · rintro _ ⟨e, he, rfl⟩; exact ⟨⟨e, he.1⟩, rfl⟩
  · let lam : Cl → ℝ := fun b => if h : b ∈ A then ψ (a.symm ⟨b, h⟩) else 0
    have hlam : ∀ i, lam (a i).1 = ψ i := fun i => by
      show (if h : (a i).1 ∈ A then ψ (a.symm ⟨(a i).1, h⟩) else 0) = _
      rw [dite_eq_left (a i).2]; simp
    have hl : ∀ b, 0 ≤ lam b := fun b => by
      show 0 ≤ if h : b ∈ A then ψ (a.symm ⟨b, h⟩) else 0
      split_ifs; exacts [(hψ _).le, le_rfl]
    have hsum : ∑ i, ψ i • rv χ m false (a i).1 = ∑ b ∈ A, lam b • rv χ m false b := by
      rw [← Finset.sum_coe_sort A, ← a.sum_comp]
      exact Finset.sum_congr rfl fun i _ => by rw [hlam]
    rw [hsum]
    set e := Φ'.symm (toVC cs (∑ b ∈ A, lam b • rv χ m false b)) with hed
    have h1 : Φ' e = toVC cs (∑ b ∈ A, lam b • rv χ m false b) := Φ'.apply_symm_apply _
    have h2 := cone_flat χ hM hm2 hst hA hl hF hx
    rw [← h1] at h2
    have hreg : e ∈ Reg cs := by
      obtain ⟨Φ, hΦ, -, -, -⟩ := EXTENDM.restr hP.hol
      have h3 : Φ' e ∈ Reg cs := by
        rw [h1, ← ENDN.reg_mir, LinearEquiv.symm_apply_apply]
        refine off_int hM χ hm2 hst hA fun b hb => ?_
        rw [(SETCMP.cone_crd hM χ hm2 hst hA hl).2 b hb]
        show 0 < if h : b ∈ A then ψ (a.symm ⟨b, h⟩) else 0
        rw [dite_eq_left hb]; exact hψ _
      have h4 : e = (Φ.symm ⟨Φ' e, h3⟩).1 := Φ'.injective ((congrArg Subtype.val (Φ.apply_symm_apply ⟨Φ' e, h3⟩)).symm.trans (hΦ _).symm)
      rw [h4]; exact (Φ.symm _).2
    refine ⟨(hmem e).2 ⟨hreg, _, h2, fun i => ?_⟩, ?_⟩
    · rw [← ha, hlam, Complex.ofReal_re]; exact hψ i
    · rw [hu ⟨e, hreg⟩ _ h2]; funext i; rw [← ha, hlam]
  · have heS := (hmem e.1).1 he
    obtain ⟨-, w, hw, hw0⟩ := heS
    obtain ⟨g, hg, hgR, hgv⟩ := hP.perR e C y f _ x hF hx ⟨w, hw⟩
    have h1 : ∀ᶠ e' : VC cs in 𝓝 e.1, g (vcH cs e') = u (vcH cs e') := by
      have h2 : ∀ᶠ e' : Reg cs in 𝓝 e, g (vc cs e'.1) = u (vc cs e'.1) := by
        filter_upwards [hgv, continuous_subtype_val.continuousAt.eventually (hSo.mem_nhds ((hmem e.1).1 he))] with e' a1 a2
        obtain ⟨-, w', hw', -⟩ := a2
        rw [hu e' w' hw', ← a1 w' hw']
      exact (eventually_nhds_subtype_iff (Reg cs) e fun e' => g (vc cs e') = u (vc cs e')).1 h2 |>.filter_mono (by rw [(CLFOLDOPP.isOpen_reg (cs := cs)).nhdsWithin_eq e.2])
    have h2 : g =ᶠ[𝓝 (vc cs e.1)] u := by
      rw [← eventually_map (m := vcH cs) (P := fun z => g z = u z), (vcH cs).map_nhds_eq] at h1
      exact h1
    have h3 : IsFramem cs χ m u e := ⟨fun i => SOLM.isSol_congr cs χ m (h2.mono fun z hz => congrFun hz i) (hg.1 i), by rw [← h2.fderiv_eq]; exact hg.2⟩
    have h4 : ∀ i, (fun z => u z i) ∈ R e := fun i => RAYM.real_germ hP.real.form (hgR i) (h2.mono fun z hz => congrFun hz i)
    exact ⟨h3, h4, fun f hf => real_span hP.real.form h3 h4 hf⟩

end Cone

section Main

/-- the open chamber `C`, as a set of points of `V_ℂ` -/
def Ch (cs : CoxeterSystem M W) : Set (VC cs) := {e | e.2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs e)).re}

/-- the open cone `C_1(A)°` over the facet `A` of the first copy -/
def C1o (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (A : Finset Cl) : Set (VC cs) := {z | ∃ ψ : Cl → ℝ, (∀ a ∈ A, 0 < ψ a) ∧ z = toVC cs (∑ a ∈ A, ψ a • rv χ m false a)}

/-- **thm:period** -/
theorem thm_period (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 2 ≤ m) :
    ∃ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsRl cs χ m R ∧ IsPR cs χ st m R Ψ.symm ∧
      (Ψ (toVC cs 0) = toVC cs 0 ∧ Ψ '' Ch cs = Ch cs ∧ (∀ (w : W) z, Ψ (w • z) = w • Ψ z) ∧ (∀ z, Ψ (cj cs z) = cj cs (Ψ z)) ∧
        (∀ z, Ψ (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) z) = zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (Ψ z)) ∧
        ∀ r : ℝ, 0 < r → ∀ z, Ψ ((r ^ (((m : ℝ) * χ.order + 2) / 2)) • z) = r • Ψ z) ∧
      (∀ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → (∀ z ∈ C1o cs χ m A, Ψ z ∈ Reg cs) ∧
        ∃ (a : B ≃ A) (O : Set (B → ℂ)) (u : (B → ℂ) → B → ℂ), IsOpen O ∧ (∀ z ∈ C1o cs χ m A, vc cs (Ψ z) ∈ O) ∧ (∀ z ∈ O, ∃ e : Reg cs, vc cs e.1 = z) ∧
          (∀ e : Reg cs, vc cs e.1 ∈ O → IsFramem cs χ m u e ∧ (∀ i, (fun z => u z i) ∈ R e) ∧ ∀ f ∈ R e, ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * u z i) ∧
          ∀ ψ : Cl → ℝ, (∀ a ∈ A, 0 < ψ a) → ∀ i, u (vc cs (Ψ (toVC cs (∑ a ∈ A, ψ a • rv χ m false a)))) i = ψ (a i).1) ∧
      ∀ e : Reg cs, (∀ f ∈ R e, (f (vc cs e.1)).im = 0) → e.1 ∈ Ψ '' SETCMP.Cone1 cs χ st m := by
  obtain ⟨st, hst, R, Φ', hP⟩ := per_ex (m := m) hM χ hm2
  have hP' := hP.hol
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := hP'
  refine ⟨st, hst, R, Φ'.symm, hP.real, hP, ⟨?_, ?_, fun w z => ?_, fun z => ?_, fun z => ?_, fun r hr z => radial' χ hM hm2 hst hP.hol hr z⟩, fun A hA => ?_, fun e he => ?_⟩
  · rw [Homeomorph.symm_apply_eq, h0]
  · ext e
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine (h4 _).2 ?_
      rw [Homeomorph.apply_symm_apply]; exact hz
    · intro he; exact ⟨Φ' e, (h4 e).1 he, Φ'.symm_apply_apply e⟩
  · rw [Homeomorph.symm_apply_eq, h1, Homeomorph.apply_symm_apply]
  · rw [Homeomorph.symm_apply_eq, h2, Homeomorph.apply_symm_apply]
  · rw [Homeomorph.symm_apply_eq, h3, Homeomorph.apply_symm_apply]
  · obtain ⟨a, O, u, c1, c2, c3, c4⟩ := facet_basis χ hM hm2 hst hP hA
    have key : ∀ ψ : Cl → ℝ, (∀ a ∈ A, 0 < ψ a) → vc cs (Φ'.symm (toVC cs (∑ a ∈ A, ψ a • rv χ m false a))) ∈ O ∧ ∀ i, u (vc cs (Φ'.symm (toVC cs (∑ a ∈ A, ψ a • rv χ m false a)))) i = ψ (a i).1 := fun ψ hψ => by
      have h5 := c3 (fun i => ψ (a i).1) fun i => hψ _ (a i).2
      have h6 : ∑ i, ψ (a i).1 • rv χ m false (a i).1 = ∑ b ∈ A, ψ b • rv χ m false b := by
        rw [← Finset.sum_coe_sort A, ← a.sum_comp]
      rw [h6] at h5
      exact ⟨h5.1, fun i => congrFun h5.2 i⟩
    refine ⟨?_, a, O, u, c1, ?_, c2, c4, fun ψ hψ => (key ψ hψ).2⟩
    · rintro _ ⟨ψ, hψ, rfl⟩
      obtain ⟨e, he⟩ := c2 _ (key ψ hψ).1
      rw [← vc_inj cs he]; exact e.2
    · rintro _ ⟨ψ, hψ, rfl⟩; exact (key ψ hψ).1
  · exact ⟨Φ' e.1, real_cone χ hM hm2 hst hP e he, Φ'.symm_apply_apply _⟩

end Main

end Z3Per

end
