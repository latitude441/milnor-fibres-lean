/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.PeriodAllLevels

@[expose] public section

/-!
# The level one for the types `A`, `B`, `D`, `H₃` and `I₂`

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Theorem 8.1 at `m = 1` and Theorem 1.1 at `m = 1`. WORDS. Let `W` be of type `A_n` (`n ≥ 1`), `B_n` (`n ≥ 2`), `D_n` (`n ≥ 4`), `H_3` or `I_2(k)` (`k ≥ 3`), with any two-colouring, let `h` be its Coxeter number and `G = W × μ_(h+2)`.
(1) There is a homogeneous `W`-invariant polynomial `P_0` of degree `h + 2` with `Re P_0(x) > 0` for all `x ∈ Σ(W)`, `x ≠ 0`, where `Σ(W)` is the set of Definition 3.3 for `m = 1`.
(2) There is a good form of degree `h + 2`, and for each good form `Q` of degree `h + 2`, and for `e^(2πi/(h+2))` acting on `CPF^(1)(W)` as `R` or as `R⁻¹`, the complex `|CPF^(1)(W)|` is `G`-homotopy equivalent to `{Q = 1}`.

HAND PROOF of `K1.LevelOneForms.level_one_types`.
1. The real structure `R` of level one exists by the period theorem at `m = 1` (`K1.Z3Per.per_ex`), and it is unique (`Z3Flat.real_uniq`).
2. Part (1) (`form_ex`). Take a Euclidean model `E` of the reflection representation with simple roots `a_i` of square length `2`; its Gram matrix is that of the Coxeter matrix, so it has the type in the statement. Theorem 8.1 in the model holds for each odd `m`, and so for `m = 1` (`PLZ1S.oddpos_sig`): there is an invariant form `f` of degree `h + 2` on `E_ℂ` with positive real part at the points of `Σ(W)` other than `0`. In the coordinates of the simple roots `f` is a homogeneous polynomial `P` of the same degree (`SETCMP.poly_ex`). An element `w` of `W` acts on these coordinates as an element of the reflection group of the model (`SETCMP.act_ex`), so `P` is `W`-invariant.
3. The period cone is contained in `Σ(W)` (`cone_sig`). Let `Ψ` be the period map of level one and `x = Ψ(z)` with `z ∈ C_1`. The point `x` is a limit of regular points `x_k = Ψ(z_k)` with `z_k ∈ C_1` (`K1.SETCMP.cone_dense`). By the flat coordinates all functions of `R` are real at the points `x_k` (`K1.Z3Per.cone_real`), so `x_k ∈ Σ(W)`. The set `Σ(W)` is closed, so `x ∈ Σ(W)`.
4. The two descriptions of `C_1` agree (`cone1_iff`, `cone_both`): the facets of the complex as sets of classes of pairs (place, vector), and as faces with `n` vertices of the complex of coloured roots. The bijection of the vertices keeps the relation "linked" and the vectors `ρ_1(v)`. A face is contained in a facet, and `(A, A)` is linked for each facet `A`.
5. Part (2). The map `Ψ` is a homeomorphism that commutes with `W` and with `e^(πi/(h+2))`. By `Ψ(r^κ z) = r Ψ(z)` (`Ps_scale`) it carries each open ray from `0` onto an open ray. By 2, 3 and 4 the form `P` has positive real part on `Ψ(C_1)` without `0`. These are the hypotheses of Remark 9.3 (`MilnorFibres.LevelOneFree.level_one`), and its conclusion is part (2), together with the existence of a good form.

FIDELITY STATEMENT. `OddType B (gramOf M)` is the list of the types of Theorem 8.1: the Gram matrix `2 ⟨α_i, α_j⟩`, with roots of square length `1`, is that of `A_n`, `n ≥ 1`, `B_n`, `n ≥ 2`, `D_n`, `n ≥ 4`, `H_3` or `I_2(k)`, `k ≥ 3`, with the nodes `Fin n`. `IsRl cs χ 1 R` says that `R` is the real structure of Section 3.3 at the level one, and `Sig cs χ 1 R` is the set `Σ(W)` of Definition 3.3. `LINEZ.gC cs w` is the action of `w` on `V_ℂ = (B → ℂ)` in the coordinates of the simple roots. `Main χ` says: there is a good form of degree `h + 2`, and for each good form `Q` of this degree and both signs of the rotation there is an action of `W × μ_(h+2)` on the vertices of `CPF^(1)(W)`, with `e^(2πi/(h+2))` acting as `R` or as `R⁻¹`, for which the complex is equivariantly homotopy equivalent to `{Q = 1}`.
Differences from the print: (a) the statement says also that the real structure exists and is unique, because `Σ(W)` depends on it; (b) the degree is written `1 · h + 2`; (c) `W` is assumed irreducible, and this is so for all types in the list; (d) other names of the nodes than `Fin n` are not in the list. There is no other hypothesis and no cited theorem. That the complex is an equivariant deformation retract of the Milnor fibre is not stated here.
Reader. A separate AI reader compared each Lean statement, without its proof, with the printed text; SAME, STRONGER, WEAKER are the words of the result.
`cone_sig` (Proposition 3.7 (3), every `m ≥ 1`), `form_ex` (Theorem 8.1, every odd `m ≥ 1`) and `level_one_types` (Theorem 8.1 at `m = 1` and the theorem on level one): SAME.
-/

set_option autoImplicit false

noncomputable section

namespace K1.LevelOneForms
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


open MILROT (kap kap_apply cone_sum)
open MILROT hiding cone1_iff
open _root_.SETCMP (IsGram TC)
open MilnorFibres.RealLocus
open MvPolynomial (eval)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Cone
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- the cone over the first copy, with the vertices of `CPF^(m)(W)` as pairs (label, vector), for every `m ≥ 1` -/
theorem cone1_iff (z : V × V) : toVC cs z ∈ _root_.SETCMP.Cone1 cs χ st m ↔ ∃ s ∈ P1OF.cpfL cs χ m, z ∈ coneOf (fun v => FUSSRAY.ray χ m false v) s := by
  classical
  have hm : 1 ≤ m := by omega
  have hω := VIII11J.om_fw (cs := cs)
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm
  have hray : ∀ v, VIII11C.IsV cs χ (VIII11J.om M) st m v → rv χ m false v = FUSSRAY.ray χ m false (VIII11C.Ps cs χ vt v) := fun v hv => by
    have h1 := VIII11C.rv_Ps cs χ hM hω hst' hV hv false
    rwa [VIII11J.rv_rv χ false v] at h1
  constructor
  · intro hz
    have h0 := (_root_.K1.SETCMP.cone_iff hM χ hm2 hst _).1 hz
    rw [LinearEquiv.symm_apply_apply] at h0
    obtain ⟨A, A', hAt⟩ := (MP hM χ hm2 hst).at_ex z
    have h1 : LK χ st m A A' := hAt.1
    obtain ⟨C, D, h2⟩ := (VIII11J.lkp_iff hM χ hst hm (A : Set Cl) (A' : Set Cl)).2 h1
    obtain ⟨A0, A0', hP, k1, -⟩ := FUSSLEVONE.lkp_pr cs χ hM hω hst' hm hV h2
    refine ⟨A0, (FUSSFAN.halves cs χ hM hV hm false A0).1 ((FUSSFAN.mem_Xi cs χ).2 ⟨A0, A0', hP, fun i hi => ?_⟩), ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      exact FUSSFAN.mem_cc.2 (Or.inl ⟨rfl, hv⟩)
    · have h3 := hAt.eq
      have h4 : z = ∑ a ∈ A, psiV χ st m z a • FUSSRAY.ray χ m false (VIII11C.Ps cs χ vt a) := by
        refine h3.trans ?_
        rw [Finset.sum_eq_zero (s := A') fun b _ => by rw [show (MP hM χ hm2 hst).phi z b = 0 from h0 b, zero_smul], add_zero]
        exact Finset.sum_congr rfl fun a ha => by rw [← hray a (k1.1 a ha)]; rfl
      rw [h4]
      exact cone_sum (fun v => FUSSRAY.ray χ m false v) A0 A (VIII11C.Ps cs χ vt) (fun a ha => (k1.2 _).2 ⟨a, ha, rfl⟩) _ fun a _ => (MP hM χ hm2 hst).psi0 z a
  · rintro ⟨s, hs, l, hl, rfl⟩
    obtain ⟨A0, A0', hP, hsub⟩ := (FUSSFAN.mem_Xi cs χ).1 ((FUSSFAN.halves cs χ hM hV hm false s).2 hs)
    obtain ⟨C, D, A, A', h1, k1, -⟩ := FUSSLEVONE.pr_lkp cs χ hM hω hst' hm hV hP
    have h2 := (VIII11J.lkp_iff hM χ hst hm A A').1 ⟨C, D, h1⟩
    obtain ⟨C1, y1, f1, g1⟩ := fcs_ex hM χ hm hst h2.1
    have n1 := A_fin hM χ hst g1
    have h3 : ∀ v ∈ s, ∃ a ∈ A, VIII11C.Ps cs χ vt a = v := fun v hv => by
      rcases FUSSFAN.mem_cc.1 (hsub (Finset.mem_image_of_mem _ hv)) with ⟨-, h⟩ | ⟨h, -⟩
      · exact (k1.2 v).1 h
      · exact absurd h (by simp)
    choose! g hg1 hg2 using h3
    obtain ⟨l', hl', e⟩ := cone_sum (fun v => rv χ m false v) n1.toFinset s g (fun v hv => n1.mem_toFinset.2 (hg1 v hv)) l hl
    refine ⟨n1.toFinset, by rw [n1.coe_toFinset]; exact h2.1, fun a => max (l' a) 0, fun a => le_max_right _ _, ?_⟩
    congr 1
    refine Eq.trans ?_ (e.trans (Finset.sum_congr rfl fun a ha => by dsimp only; rw [max_eq_left (hl' a ha)]))
    exact Finset.sum_congr rfl fun v hv => by rw [hray _ (k1.1 _ (hg1 v hv)), hg2 v hv]

include hM hst hm2 in
/-- the two descriptions of the cone over the first copy agree, for every `m ≥ 1` -/
theorem cone_both (y : B → ℂ) : y ∈ LEVONE.Cone χ m ↔ toVC cs ((kap cs).symm y) ∈ _root_.SETCMP.Cone1 cs χ st m := by
  rw [cone1_iff hM χ hm2 hst]
  refine exists_congr fun s => and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, hl, (kap cs).injective ?_⟩
    rw [LinearEquiv.apply_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul]; rfl
  · rintro ⟨l, hl, h⟩
    refine ⟨l, hl, ?_⟩
    rw [← (kap cs).apply_symm_apply y, h, map_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul]; rfl

include hM hst hm2 in
/-- the period cone lies in `Σ(W)`, for every `m ≥ 1` -/
theorem cone_sig {R : Reg cs → Set ((B → ℂ) → ℂ)} {Φ' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') :
    _root_.SETCMP.KC cs χ st m Φ' ⊆ Sig cs χ m R := by
  rintro z ⟨-, e, he, rfl⟩
  obtain ⟨Φ, hΦ, -, -, -⟩ := EXTENDM.restr hP.hol
  have h1 := _root_.K1.SETCMP.cone_dense hM χ hm2 hst hΦ (show e ∈ _root_.SETCMP.K1 cs χ st m Φ' from he)
  refine (sig_closed hM hP.real.form).closure_subset_iff.2 ?_ h1
  rintro _ ⟨e', rfl, he'⟩
  obtain ⟨r, hr, h2⟩ := small_ex cs (vc cs e'.1)
  have hN : Nice cs (Metric.ball (vc cs e'.1) r) := ⟨Metric.isOpen_ball, convex_ball _ _, nm_iff.2 fun z hz b hb => h2 z hz b hb (pr_ne cs hb e'.2)⟩
  have h3 := Metric.mem_ball_self (x := vc cs e'.1) hr
  refine (sig_iff hM hP.real.form hN (subset_closure h3)).2 fun f hf => ⟨(f (vc cs e'.1)).re, ?_⟩
  have h4 := _root_.K1.Z3Per.cone_real χ hM hm2 hst hP e' he' f (hf.2 e' h3)
  rw [show ((f (vc cs e'.1)).re : ℂ) = f (vc cs e'.1) from Complex.ext rfl (by simp [h4])]
  exact ((hf.1 _ h3).1.continuousAt.tendsto).mono_left nhdsWithin_le_nhds

include hM hst hm2 in
/-- the inverse period map multiplies a ray by a power, for every `m ≥ 1` -/
theorem Ps_scale {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') {r : ℝ} (hr : 0 < r) (z : B → ℂ) :
    (Ps Φ').symm ((r ^ (((m : ℝ) * χ.order + 2) / 2)) • z) = r • (Ps Φ').symm z := by
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  have h1 : ∀ e, (Ps Φ').symm (vc cs e) = vc cs (Φ'.symm e) := fun e => by rw [Homeomorph.symm_apply_eq, Ps_vc, Homeomorph.apply_symm_apply]
  have h2 : ∀ (r : ℝ) (e : VC cs), r • vc cs e = vc cs (r • e) := fun r e => by rw [_root_.Z3Per.vc_rsmul]; ext i; simp
  change (Ps Φ').symm (_ • vc cs e) = _ • (Ps Φ').symm (vc cs e)
  rw [h2, h1, h1, h2, ← _root_.K1.Z3Per.radial' χ hM hm2 hst hH hr]
end Cone

/-- a form of Theorem 8.1 as an invariant polynomial in the coordinates of the simple roots, for every odd `m ≥ 1` -/
theorem form_ex [Nonempty B] (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : Odd m) (hT : PLZ1S.OddType B (THMRED.gramOf M))
    {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRl cs χ m R) :
    ∃ P : MvPolynomial B ℂ, P.IsHomogeneous (m * χ.order + 2) ∧ (∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P) ∧
      ∀ x ∈ Sig cs χ m R, x ≠ 0 → 0 < (eval x P).re := by
  obtain ⟨a, Ψ, hE⟩ := MILROT.model_ex cs hM
  have hG : IsGram M a := fun i j => (hE.gram i j).trans (MILROT.gram_two i j)
  have hT' : PLZ1S.OddType B (fun i j => inner ℝ (a i) (a j)) := by
    rw [show (fun i j => inner ℝ (a i) (a j)) = THMRED.gramOf M from funext fun i => funext fun j => hE.gram i j]; exact hT
  obtain ⟨f, hf, hfW, hfp⟩ := PLZ1S.oddpos_sig B W M cs hM χ m hm R hR _ Ψ a hG hE.root hE.simple hE.irred hT'
  obtain ⟨P, hP, hPf⟩ := _root_.SETCMP.poly_ex hf a
  refine ⟨P, hP, fun w z => ?_, fun x hx h0 => by rw [hPf]; exact hfp x hx h0⟩
  obtain ⟨v, rfl⟩ := LINEZ.vc_surj cs z
  obtain ⟨g, hg, h⟩ := _root_.SETCMP.act_ex (cs := cs) hG hE.root hE.simple w
  rw [LINEZ.gC_vc', hPf, hPf, _root_.SETCMP.TC_vc, _root_.SETCMP.TC_vc, ← hfW g hg (_root_.SETCMP.Tr a v.1, _root_.SETCMP.Tr a v.2)]
  simp only [h]; rfl

/-- **The level one for the types `A`, `B`, `D`, `H₃`, `I₂`.** Hand proof and fidelity: the head of the file. -/
theorem level_one_types (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (hT : PLZ1S.OddType B (THMRED.gramOf M)) :
    (∃ R, IsRl cs χ 1 R ∧ (∀ R', IsRl cs χ 1 R' → R' = R) ∧
      ∃ P : MvPolynomial B ℂ, P.IsHomogeneous (1 * χ.order + 2) ∧ (∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P) ∧
        ∀ x ∈ Sig cs χ 1 R, x ≠ 0 → 0 < (eval x P).re) ∧
    MilnorFibres.LevelOneFree.Main χ := by
  haveI : Nonempty B := hM.1
  obtain ⟨st, hst, R, Φ', hP⟩ := _root_.K1.Z3Per.per_ex (m := 1) hM χ le_rfl
  obtain ⟨P, h1, h2, h3⟩ := form_ex hM χ odd_one hT hP.real
  refine ⟨⟨R, hP.real, fun R' h => _root_.Z3Flat.real_uniq hM le_rfl h hP.real, P, h1, h2, h3⟩, ?_⟩
  have hk : (0 : ℝ) < (((1 : ℕ) : ℝ) * χ.order + 2) / 2 := by positivity
  refine (MilnorFibres.LevelOneFree.level_one hM χ).1 (Ps Φ').symm (fun w z => ?_) (fun z => ?_) (fun z => ?_) P h1 h2 ?_
  · rw [Homeomorph.symm_apply_eq, Ps_W χ hP.hol, Homeomorph.apply_symm_apply]
  · rw [Homeomorph.symm_apply_eq]
    refine Eq.trans ?_ (Ps_eta χ hP.hol _).symm
    rw [Homeomorph.apply_symm_apply]; rfl
  · ext y
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      refine ⟨r ^ (((( 1 : ℕ) : ℝ) * χ.order + 2) / 2)⁻¹, Real.rpow_pos_of_pos hr _, ?_⟩
      rw [← Ps_scale hM χ le_rfl hst hP.hol (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le, inv_mul_cancel₀ hk.ne', Real.rpow_one]
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, ⟨_, Real.rpow_pos_of_pos hr _, rfl⟩, Ps_scale hM χ le_rfl hst hP.hol hr z⟩
  · rintro _ ⟨c, hc, rfl⟩ h0
    refine h3 _ (cone_sig hM χ le_rfl hst hP ((mem_KC χ hP.hol _).2 ⟨h0, ?_⟩)) h0
    rw [Homeomorph.apply_symm_apply]
    exact (cone_both hM χ le_rfl hst c).1 hc

end K1.LevelOneForms
end
