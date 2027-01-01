/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.OddLevels

@[expose] public section

/-!
# The period theorem at every level `m ≥ 1` (Theorem 3.5)

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Theorem 3.5, with `m ≥ 1` in the place of `m ≥ 2`. WORDS. Let `W` be a finite irreducible reflection group of rank `n ≥ 1` with a two-colouring, let `m ≥ 1`, `D = mh + 2`, `κ = D/2` and `ζ = e^(πi/D)`. There is a homeomorphism `Ψ` of `V_ℂ` such that (1) `Ψ(0) = 0`, `Ψ(C) = C`, `Ψ` commutes with `W`, with complex conjugation and with `ζ`, and `Ψ(r^κ z) = r Ψ(z)` for `r > 0`; (2) for each facet `A` the set `Ψ(C_1(A)°)` consists of regular points, and near it there is a basis `u_a`, `a ∈ A`, of the real flat functions with `u_a(Ψ(∑ ψ_b ρ_1(b))) = ψ_a`; (3) a regular point at which all real flat functions are real is in `Ψ(C_1)`.

HAND PROOF of `K1.Z3Per.thm_period`.
0. The levels. For even `m` (so `m ≥ 2`) the pair `(R, Φ')` of step 1 is that of the library (`Z3Per.per_even`). For odd `m ≥ 1` it comes from `K1.L101ODD.pkg_odd`: an induction on the rank `n`, with the statement for all irreducible groups of smaller rank at the same level. The induction builds charts from the fan (its cones are the cones of the linked pairs of facets), computes the monodromy of these charts, compares the charts at a vertex of the complex with those of a parabolic subgroup, and shows that the space of the fan without `0` is `V_ℂ` without `0`. It uses of the level only the facts (F1) to (F4) on the fan and `D ≥ h + 2`.
   At `m = 1` these facts are the following (module `Library.MilnorTools.CopiesBridge` and the modules that it imports, names with `K1`).
   (F2) Let `w` be a combination of lifts of the places of one cluster with times in `2D` consecutive integers, and let its value be `0` on the roots `d_p` and on the vectors `y_p`. Then `w = 0`: with `sh` the shift by `D` times, `y_(sh p) = -y_p` and `d_(sh p) = -γ d_p`, so the vectors give `w_(sh p) = w_p`, and then the roots give `(1 - γ) ∑ w_p d_p = 0` over one window; `1 - γ` is injective and the `d_p` of a window are independent. The products `HG` and `GH` expand in at most `2h + 1 < 2D` consecutive times, so they are `1`.
   (F2), signs: each row of `H` has one sign. This is the sign law of the doubled cluster fan.
   (F3): the two complements of `n - 1` compatible labels and the relation `d_b + d_(b1) = ∑ c_e d_e`, `c_e ≥ 0`.
   (F4): exactly one facet `B'` other than `B` contains the vertices of `B` without `b` and is linked with `A`; its new vertex is the next complement of `b` with the vector `∑ c_e y_e - y_b` if the row `b` of `H` is `≥ 0`, and the previous complement if the row is `≤ 0`.
1. Existence (`per_ex`). The result of step 0 is a homeomorphism `Φ'` of `V_ℂ`, from the space with the flat functions to the space with the fan, that commutes with the symmetries and carries the chamber to the chamber, and a real structure `R`, with this property: near each regular point `e`, for each facet `A` whose open star contains `Φ'(e)`, the flat coordinates of `Φ'` at `A` are a frame of flat functions that belong to `R`. Put `Ψ = Φ'⁻¹`.
2. Part (1). The symmetries, `0` and the chamber pass from `Φ'` to its inverse. The flat coordinates are flat functions, so they have degree `κ`. So `Φ'(e^t x) = e^(κt) Φ'(x)` at the regular points, and then at all points by continuity. This is `Ψ(r^κ z) = r Ψ(z)` (`radial'`).
3. Part (2) (`facet_basis`). Let `S` be the set of the regular points `e` for which `Φ'(e)` is in the star of `A` with coordinates of positive real part. The set `S` is open, and the flat coordinates at `A` are functions `u_a` on it. By step 1 they are near each point a frame that belongs to `R`, and each element of `R` is a real combination of them. A point `z = ∑ ψ_a ρ_1(a)` with all `ψ_a > 0` is on no mirror, so `Ψ(z)` is regular. The flat coordinates of `z` at `A` are the numbers `ψ_a` (`cone_flat`). So `Ψ(z) ∈ S` and `u_a(Ψ(z)) = ψ_a`.
4. Part (3) (`real_cone`). Let all elements of `R` be real at the regular point `e`. The fan is complete, so `Φ'(e)` is in the star of a facet `A`. Its flat coordinates at `A` are values of elements of `R`, so they are real. Their imaginary parts are combinations of the coordinates of `Φ'(e)` on the second copy with an invertible matrix, so these coordinates are `0`. So `Φ'(e) ∈ C_1`.

FIDELITY STATEMENT. The theorem is for each finite irreducible `W`, each two-colouring and each `m ≥ 1`; there is no other hypothesis and no cited theorem. `VC cs` is `V_ℂ`, `Reg cs` the regular points, `Ch cs` the chamber `C`, `cj` the complex conjugation, `zc cs t` the multiplication by `e^(it)`, `Cl` the vertices, `Fcs χ st m` the facets of `Δ`, `rv χ m false a` is `ρ_1(a)`, `C1o cs χ m A` is `C_1(A)°`, `SETCMP.Cone1` is `C_1`, `IsRl cs χ m R` says that `R` is the real structure of Section 3.3, and `IsFramem` says that `n` flat functions have an invertible derivative.
Differences from the print: none in the clauses (1), (2), (3). (a) The basis in (2) is indexed by the nodes through a bijection onto `A`. (b) The theorem also names `st`, that is `i ↦ i*`. (c) It says also `IsPR`, that is the property of step 1 at the points of each star; this is more than the print. The statement is that of `Z3Per.thm_period` (`m ≥ 2`) with `1 ≤ m` in the place of `2 ≤ m`, and no other change.
Reader. A separate AI reader compared each Lean statement, without its proof, with the printed text; SAME, STRONGER, WEAKER are the words of the result.
`K1.Z3Per.thm_period`: STRONGER than Theorem 3.5: each clause has the printed meaning; that `R` exists and has the properties of the real structure, and `IsPR`, are more than the print.
-/

set_option autoImplicit false

noncomputable section

namespace K1

namespace L101ODD
open K1.ODDPLAN _root_.ODDPLAN
theorem vertexP : UNIT_VERTEXP IsStd fun m => Odd m ∧ 1 ≤ m :=
  K1.VTX.vertexP_of_units VTX.unitProof_SEC (K1.LASTJ.regk_start K1.MPO.start) K1.LASTJ.ext_closed K1.LASTJ.unit_asm K1.MOVEU.unitProof_MOVE

/-- the package of the period theorem at every odd level `m ≥ 1`, in every rank -/
theorem pkg_odd : ∀ n m : ℕ, Odd m ∧ 1 ≤ m → PTP IsStd m n :=
  K1.ODDPLAN.plan_pkg IsStd _ (fun m h => h.2) K1.ODDPLAN.unit_one_std K1.star_odd K1.LIFTM.unitProof_LIFTM_odd (pair_of K1.ODDPLAN.beltsP_std vertexP K1.ODDPLAN.rank2P_std)
end L101ODD

namespace SETCMP
open _root_.SETCMP hiding cone_crd cone_dense cone_iff cone_zero cone_closed cone_W cone_rot
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL CONFN
open _root_.HOMEON hiding at_W psi_W symW
open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int pf push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS K1.HOMEON K1.ENDN
open SOLM (IsSolm)
open HREALM (IsRealFormm)

section Cone
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
theorem cone_crd {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) {lam : Cl → ℝ} (hl : ∀ a, 0 ≤ lam a) :
    phiV χ st m (∑ a ∈ A, lam a • VIII11M.rv χ m false a) = (fun _ => 0) ∧ ∀ a ∈ A, psiV χ st m (∑ a ∈ A, lam a • VIII11M.rv χ m false a) a = lam a := by
  have hm : 1 ≤ m := by omega
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  have h := (MP hM χ hm2 hst).uni ((MP hM χ hm2 hst).self hAF) (fun i => if i ∈ A then lam i else 0) (fun _ => 0) (fun i => by split_ifs; exacts [hl i, le_rfl]) (fun _ => le_rfl)
    (fun i hi => ite_eq_right hi) (fun _ _ => rfl) (∑ a ∈ A, lam a • VIII11M.rv χ m false a) (by
      rw [Finset.sum_eq_zero (s := A) (f := fun b => (0 : ℝ) • (MP hM χ hm2 hst).r2 b) fun b _ => zero_smul _ _, add_zero]
      exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]; rfl)
  refine ⟨h.2, fun a ha => ?_⟩
  have := congrFun h.1 a
  exact this.trans (ite_eq_left ha)

include hM hst hm2 in
/-- the regular points of `K_1` are dense in `K_1` -/
theorem cone_dense {Φ : Reg cs ≃ₜ Reg cs} {Φ' : VC cs ≃ₜ VC cs} (hP : ∀ e : Reg cs, Φ' e.1 = (Φ e).1) {e : VC cs} (he : e ∈ K1 cs χ st m Φ') :
    vc cs e ∈ closure {z | ∃ e' : Reg cs, vc cs e'.1 = z ∧ e'.1 ∈ K1 cs χ st m Φ'} := by
  obtain ⟨A, hA, lam, hl, h⟩ := he
  let g : ℝ → VC cs := fun ε => toVC cs (∑ a ∈ A, lam a • VIII11M.rv χ m false a) + ε • toVC cs (∑ a ∈ A, VIII11M.rv χ m false a)
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have g0 : g 0 = Φ' e := by simp only [g, zero_smul, add_zero]; exact h.symm
  have g1 : ∀ ε, g ε = toVC cs (∑ a ∈ A, (lam a + ε) • VIII11M.rv χ m false a) := fun ε => by
    simp only [g]
    rw [← map_smul, ← map_add, Finset.smul_sum, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun a _ => (add_smul _ _ _).symm
  let k : ℝ → B → ℂ := fun ε => vc cs (Φ'.symm (g ε))
  have hk : Continuous k := (vcH cs).continuous.comp (Φ'.symm.continuous.comp hg)
  have k0 : k 0 = vc cs e := by simp only [k, g0, Homeomorph.symm_apply_apply]
  rw [← k0]
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (hk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  have hl' : ∀ a, 0 ≤ lam a + ε := fun a => by linarith [hl a]
  have hr : g ε ∈ Reg cs := by
    rw [← ENDN.reg_mir (g ε), g1, LinearEquiv.symm_apply_apply]
    exact off_int hM χ hm2 hst hA fun a ha => by rw [(cone_crd hM χ hm2 hst hA hl').2 a ha]; linarith [hl a]
  have h1 : Φ'.symm (g ε) = (Φ.symm ⟨g ε, hr⟩).1 := by
    rw [Homeomorph.symm_apply_eq, hP, Homeomorph.apply_symm_apply]
  refine ⟨Φ.symm ⟨g ε, hr⟩, by simp only [k]; rw [h1], ⟨A, hA, fun a => lam a + ε, hl', ?_⟩⟩
  rw [hP, Homeomorph.apply_symm_apply]; exact g1 ε

include hM hst hm2 in
/-- the cone over the first copy is the zero set of the second coordinate vector `φ` of the fan -/
theorem cone_iff (z : VC cs) : z ∈ Cone1 cs χ st m ↔ ∀ b, phiV χ st m ((toVC cs).symm z) b = 0 := by
  have hm : 1 ≤ m := by omega
  constructor
  · rintro ⟨A, hA, lam, hl, rfl⟩ b
    rw [LinearEquiv.symm_apply_apply, (cone_crd hM χ hm2 hst hA hl).1]
  · intro h
    obtain ⟨A, A', hz⟩ := (MP hM χ hm2 hst).at_ex ((toVC cs).symm z)
    refine ⟨A, hz.1.1, psiV χ st m ((toVC cs).symm z), (MP hM χ hm2 hst).psi0 _, ?_⟩
    rw [← LinearEquiv.symm_apply_eq]
    have h1 := hz.eq
    rw [Finset.sum_eq_zero (s := A') (f := fun b => (MP hM χ hm2 hst).phi ((toVC cs).symm z) b • (MP hM χ hm2 hst).r2 b) fun b _ => by rw [show (MP hM χ hm2 hst).phi ((toVC cs).symm z) b = 0 from h b, zero_smul], add_zero] at h1
    exact h1

include hM hst hm2 in
theorem cone_zero : (0 : VC cs) ∈ Cone1 cs χ st m := by
  obtain ⟨A, A', hz⟩ := (MP hM χ hm2 hst).at_ex 0
  exact ⟨A, hz.1.1, fun _ => 0, fun _ => le_rfl, by simp⟩

include hM hst hm2 in
theorem cone_closed : IsClosed (Cone1 cs χ st m) := by
  have h : Cone1 cs χ st m = ⋂ b, {z : VC cs | phiV χ st m ((toVC cs).symm z) b = 0} := by
    ext z; rw [cone_iff hM χ hm2 hst, mem_iInter]; rfl
  rw [h]
  refine isClosed_iInter fun b => isClosed_eq ?_ continuous_const
  exact ((crd_all hM χ hm2 hst).2.1 b).comp (tv cs).symm.continuous

include hM hst hm2 in
theorem cone_W (w : W) {z : VC cs} (hz : z ∈ Cone1 cs χ st m) : w • z ∈ Cone1 cs χ st m := by
  classical
  obtain ⟨A, hA, lam, hl, rfl⟩ := hz
  refine ⟨A.image (Wa cs w), by rw [Finset.coe_image]; exact fcs_W χ w hA, fun a => lam (Wa cs w⁻¹ a), fun a => hl _, ?_⟩
  rw [← LinearEquiv.symm_apply_eq, tv_smul, LinearEquiv.symm_apply_apply, map_sum, Finset.sum_image fun a _ a' _ e => CONFN.Wa_inj w e]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_smul, W_rv χ w false (fcs_vtx χ hA ha)]
  congr 2
  have := FLATCHARTS.Wa_inv (cs := cs) w⁻¹ a
  rw [inv_inv] at this; exact this.symm

include hM hst hm2 in
theorem cone_rot {z : VC cs} (hz : z ∈ Cone1 cs χ st m) : zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) z) ∈ Cone1 cs χ st m := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨A, hA, lam, hl, rfl⟩ := hz
  refine ⟨A.image (Rm χ st), by rw [Finset.coe_image]; exact fcs_R hM χ hm hst hA, fun a => lam (Ri χ st a), fun a => hl _, ?_⟩
  have e : ∀ v : V × V, zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (toVC cs v) = toVC cs (ze χ m v) := fun v => by
    unfold zc; rw [LinearEquiv.symm_apply_apply]; rfl
  have hv : ∀ a ∈ A, a ∈ Vtx χ st m := fun a ha => fcs_vtx χ hA ha
  rw [e, e, map_sum, map_sum, Finset.sum_image fun a ha a' ha' h => by rw [← Ri_R hM χ hst (hv a ha), ← Ri_R hM χ hst (hv a' ha'), h]]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_smul, map_smul, ze_1 χ (hv a ha), ze_2 hM χ hst (hv a ha)]
  show _ = lam (Ri χ st (Rm χ st a)) • _
  rw [Ri_R hM χ hst (hv a ha)]

end Cone
end SETCMP

namespace Z3Per
open _root_.Z3Per hiding per_odd per_ex cone_flat real_cone cone_real radial radial' facet_basis thm_period
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL CONFN
open _root_.HOMEON hiding at_W psi_W symW
open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int pf push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS K1.HOMEON K1.ENDN
open SOLM (IsSolm)
open HREALM (IsRealFormm)

open _root_.ORTHM (IsFramem)
open _root_.HOLM (FlatCo)
open _root_.ODDPLAN (uS)
open Z3Flat
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

variable {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem per_odd (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 1 ≤ m) (ho : Odd m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : ∃ R Φ', IsPR cs χ st m R Φ' := by
  obtain ⟨R, Hb, Φ, hk⟩ := K1.L101ODD.pkg_odd (Fintype.card B + 1) m ⟨ho, hm2⟩ B W M cs hM (Nat.lt_succ_self _) χ st hst
  obtain ⟨Φ', hP, hH⟩ := hk.ext
  obtain ⟨ω, p, c, x, h1, h2, -, h3, -⟩ := hk.belts.anch
  refine ⟨R, Φ', hH, ⟨hk.belts.real, ω, p, h1, h2, h3⟩, fun e C y f A x hA hx hw => ?_⟩
  simp only [hP] at hw ⊢
  exact hk.perR e C y f A x hA hx hw

/-- the period map with its real structure exists for each `m ≥ 1` -/
theorem per_ex (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 1 ≤ m) : ∃ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧ ∃ R Φ', IsPR cs χ st m R Φ' := by
  letI : Quiver.{0} B := ⟨fun _ _ => Empty⟩
  haveI : (i j : B) → Fintype (i ⟶ j) := fun _ _ => (inferInstance : Fintype Empty)
  obtain ⟨st, hst⟩ := _root_.ENDN.st_ex (cs := cs) hM χ
  refine ⟨st, hst, (Nat.even_or_odd m).elim (fun h => ?_) fun h => per_odd hM χ hm2 h hst⟩
  obtain ⟨k, hk⟩ := h
  exact _root_.Z3Per.per_even hM χ (by omega) ⟨k, hk⟩ hst

theorem Stc_cover1 (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 1 ≤ m) {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (z : V × V) : ∃ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m ∧ z ∈ Stc χ st m A := by
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
  exact ⟨A, h.1.1, by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h⟩⟩

section Cone

variable (hM : IsIrreducible M) (χ) (hm2 : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- the flat coordinates of a point of the cone over the facet `A` -/
theorem cone_flat {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) {lam : Cl → ℝ} (hl : ∀ a, 0 ≤ lam a) {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} (hF : Fct χ st m C y f (A : Set Cl)) {x : B → ℤ × B} (hx : Enu χ st m C x) :
    FlatCo cs χ st m C y (A : Set Cl) x (toVC cs (∑ a ∈ A, lam a • rv χ m false a)) fun i => (lam (cl χ st m (x i) (y (x i))) : ℂ) := by
  have hm : 1 ≤ m := by omega
  set z : V × V := ∑ a ∈ A, lam a • rv χ m false a with hz
  obtain ⟨h1, h2⟩ := K1.SETCMP.cone_crd hM χ hm2 hst hA hl
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  have hzS : z ∈ Stc χ st m A := by
    rw [Stc_eq hM χ hm2 hst]
    refine ⟨A, (MP hM χ hm2 hst).self hAF, fun i hi => ?_, fun i _ => congrFun h1 i⟩
    have h := (MP hM χ hm2 hst).uni ((MP hM χ hm2 hst).self hAF) (fun i => if i ∈ A then lam i else 0) (fun _ => 0) (fun i => by split_ifs; exacts [hl i, le_rfl]) (fun _ => le_rfl)
      (fun i hi => ite_eq_right hi) (fun _ _ => rfl) z (by
        rw [Finset.sum_eq_zero (s := A) (f := fun b => (0 : ℝ) • (MP hM χ hm2 hst).r2 b) fun b _ => zero_smul _ _, add_zero]
        exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]; rfl)
    exact (congrFun h.1 i).trans (ite_eq_right hi)
  have hfl := K1.ENDC.flatCo hM χ hm2 hst hF hx hzS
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
  obtain ⟨A, hA, hz⟩ := Stc_cover1 hM χ hm2 hst ((toVC cs).symm (Φ' e.1))
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hF.clu
  have hfl := K1.ENDC.flatCo hM χ hm2 hst hF hx hz
  rw [LinearEquiv.apply_symm_apply] at hfl
  obtain ⟨g, hg, hgR, hgv⟩ := hP.perR e C y f (A : Set Cl) x hF hx ⟨_, hfl⟩
  have hv := hgv.self_of_nhds _ hfl
  have h1 := K1.EXTENDM.phi_zero χ hM hm2 hst hz fun a ha => by
    have ha' : a ∈ (A : Set Cl) := ha
    rw [vert_rng hM χ hst hF hx] at ha'
    obtain ⟨i, rfl⟩ := ha'
    rw [show QU χ st m A _ (cl χ st m (x i) (y (x i))) = g (vc cs e.1) i from congrFun hv i]
    exact h _ (hgR i)
  exact (K1.SETCMP.cone_iff hM χ hm2 hst _).2 fun b => congrFun h1 b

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
    have h3 := K1.EXTENDM.dil χ hM hm2 hst hPer ⟨e, he⟩ t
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
    filter_upwards [(CLFOLDOPP.isOpen_reg (cs := cs)).mem_nhds h1, Φ'.continuous.continuousAt.eventually (K1.LIFTM.star_near hM χ hst hm2 hF hx hw hw0)] with e' h2 h3 using ⟨h2, h3⟩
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
        rw [(K1.SETCMP.cone_crd hM χ hm2 hst hA hl).2 b hb]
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

/-- **Theorem 3.5 (the period theorem), for every `m ≥ 1`.** Words, hand proof and fidelity: the head of the file. -/
theorem thm_period (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 1 ≤ m) :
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

end Z3Per
end K1

end
