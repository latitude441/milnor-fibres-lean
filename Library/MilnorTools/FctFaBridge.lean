/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DehnSommerville
public import Mathlib
public import Library.MilnorTools.ConjZp
public import Library.MilnorTools.BiUnionMapAtomEmb
public import Library.MilnorTools.ColOmOther
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step53.Shared
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step16.MainOpt
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.MilnorTools.ProvedCorollaries
public import Library.MilnorTools.MemGammaM
public import Library.ParkingComplex.Tool84.Main
public import Library.ParkingComplex.Tool41.Main
public import Library.MilnorTools.ZtZtNe
public import Library.MilnorTools.AbsSinAddPi
public import Library.MilnorTools.PolyEqOfDeriv
public import Library.MilnorTools.NonnegIff
public import Library.MilnorTools.FanPerron
public import Library.MilnorTools.DistinctWordFixedIff
public import Library.ParkingComplex.Step73.Bridge
public import Library.MilnorTools.MulAp
public import Library.MilnorTools.FacesOne

@[expose] public section

/-!
# The complex of the linked pairs is a complete simplicial fan, for every `m ≥ 1`

HAND PROOF. A facet has two descriptions: a set of classes of pairs (place, vector) (`Fct`), and a
face with `n` vertices of the complex of coloured roots (`Fa`), in a model `vt` of its vertices.

(1) `fct_fa` and `fa_fct`: the two descriptions agree. A periodic set of places that is a maximal
cluster is given by `n` places, one for each node. In a window of one period each of them has
exactly one lift, and different places give different vertices; this gives a face with `n` vertices,
and each face with `n` vertices is so obtained. `lkp_pr` and `pr_lkp` give the same for linked pairs
of facets, vertex by vertex.

(2) `m = 1`. A vertex of `CPF(W)` is an almost positive root `a` with a point of the orbit of its
weight; `bp` puts it at its place in the window `0 ≤ t ≤ h + 1`. `lk_iff` shows that the link
relation of the doubled cluster fan is the link relation of the places: the time difference is in
`[0, h + 1]`, and the two extreme cases need orthogonality, which holds for neighbouring times
(`orth_succ`) and, by the Euler relation, for the difference `h + 1` (`orth_top`). With `fac_card`
(a face is a facet if and only if it has `n` vertices) the two complexes are equal (`xi_one`).

(3) `fan_all`. For `m ≥ 2` the library has a certificate of a complete fan for the complex of the
linked pairs (`FUSSFAN.cert`), and a complex with a certificate is a complete simplicial fan
(`fanCertSound_core`). For `m = 1` the complex is by (2) the doubled cluster fan, which is complete
by `FANONE.ph_fan`.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. `W` is any finite irreducible Coxeter group with a two-colouring; there is no other
hypothesis.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedFintypeInType false

set_option linter.unusedDecidableInType false

set_option linter.unusedVariables false

set_option linter.style.longLine false

namespace FUSSLEVONE

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE VIII11C

section Pairs

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 1 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "SH" => FUSSPL.shk χ st m

local notation "LL" => per χ m

local notation "sg" => FUSSPL.sgv

local notation "c0" => χ.prod false

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "Vx" => FUSS.FussVtx B

variable {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt)

include hV hM hω hst hm in
theorem fct_fa {C : Set (ℤ × B)} (hC : MCl χ ω st m C) (g : W) (s : ℤ) : ∃ A0, FUSSFAN.Fa cs χ m A0 ∧ Co cs χ ω st m vt (Fct χ ω st m C g s) A0 := by
  obtain ⟨z, hz, rfl⟩ := mcl_lst cs χ hM hω hst (by omega) hC
  have hp := per_pos (m := m) cs χ
  choose x hx hxz using of_list cs χ hM hz
  choose k k1 k2 using fun i => shk_win (st := st) (m := m) cs χ s (x i)
  have hu : ∀ i, SH (k i) (x i) ∈ Of cs χ hM m z := fun i => (hC.1.1 _ (hx i)).2 _
  have hpl : ∀ i, Pl χ (SH (k i) (x i)) := fun i => (hC.1.1 _ (hu i)).1
  have hfa := FUSSFAN.win_fa cs χ hV (z := fun i => pr cs χ (SH (k i) (x i))) (s := s) (g := g * c0) (fun i => ⟨pr_pl cs χ (hpl i), k1 i, k2 i⟩) fun i j hne hle => by
    have := hC.1.2 _ (hu j) _ (hu i) (fun e => hne (by rw [e])) (by have : (SH (k i) (x i)).1 ≤ (SH (k j) (x j)).1 := hle; omega) (by have := k1 i; have := k2 j; omega)
    rw [pr_gf cs χ hM hω (hpl j)] at this
    linarith
  have hinj : Function.Injective fun i => vt (pr cs χ (SH (k i) (x i))) (ρ (g * c0) (FUSSP1.lw χ (pr cs χ (SH (k i) (x i))))) := fun i j h => by
    obtain ⟨n, h1, -⟩ := (hV.eqv _ _ (pr_pl cs χ (hpl i)) (pr_pl cs χ (hpl j)) _ _).1 h
    dsimp only at h1
    rw [← pr_shk cs χ hM hω hst, shk_shk cs χ hst] at h1
    have h2 := congrArg (SH (-k j)) (pr_inj cs χ h1)
    rw [shk_shk cs χ hst, shk_shk cs χ hst, neg_add_cancel, shk_zero] at h2
    have h3 := congrArg (pr cs χ) h2
    rw [pr_shk cs χ hM hω hst, hxz, hxz] at h3
    exact (hz.inj (FUSSP1.same_lbl cs χ m (hz.lbl i) (hz.lbl j) h3).2).symm
  refine ⟨_, ⟨hfa, by rw [Finset.card_image_of_injective _ hinj]; rfl⟩, fct_isV cs χ hC g s, fun w => ?_⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨_, ⟨_, hu i, k1 i, by have := k2 i; omega, rfl⟩, by rw [Ps_cls cs χ hM hω hst hV (hpl i), ll_lw cs χ hω (hpl i)]⟩
  · rintro ⟨_, ⟨a, ha, a1, a2, rfl⟩, rfl⟩
    obtain ⟨n, n1, n2⟩ := shk_win (st := st) (m := m) cs χ 0 a
    obtain ⟨i, hi⟩ := of_win cs χ hM hz ((hC.1.1 _ ha).2 n) n1 (by linarith)
    have e1 : x i = SH n a := pr_inj cs χ ((hxz i).trans hi.symm)
    have e2 : SH (k i) (x i) = SH (k i + n) a := by rw [e1, shk_shk cs χ hst]
    have e3 : k i + n = 0 := by
      have b1 := k1 i; have b2 := k2 i
      rw [e2, shk_fst] at b1 b2
      have b3 : (k i + n) * LL < 1 * LL := by omega
      have b4 : -1 * LL < (k i + n) * LL := by omega
      have := lt_of_mul_lt_mul_right b3 hp.le
      have := lt_of_mul_lt_mul_right b4 hp.le
      omega
    rw [e3, shk_zero] at e2
    refine ⟨i, Finset.mem_univ _, ?_⟩
    have hap := (hC.1.1 _ ha).1
    rw [Ps_cls cs χ hM hω hst hV hap, ll_lw cs χ hω hap, e2]

include hV hM hω hst hm in
theorem fa_fct {A0 : Finset Vx} (h : FUSSFAN.Fa cs χ m A0) : ∃ C g, MCl χ ω st m C ∧ Co cs χ ω st m vt (Fct χ ω st m C g 0) A0 := by
  obtain ⟨z, u, hz, rfl⟩ := (hV.full A0).1 h
  have hC := of_mcl cs χ hM hω hst hz
  have e : ∀ {x : ℤ × B}, Pl χ x → ρ u (FUSSP1.lw χ (pr cs χ x)) = ρ (u * c0) (ll χ ω x) := fun hx => by
    rw [ll_lw cs χ hω hx, mul_assoc, HXT190.colour_prod_sq, mul_one]
  refine ⟨_, u * c0, hC, fct_isV cs χ hC _ 0, fun w => ?_⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    obtain ⟨x, hx, hxz⟩ := of_list cs χ hM hz i
    have h1 := (hz.lbl i).2
    rw [← hxz] at h1 ⊢
    have h2 : x.1 < per χ m := h1.2
    exact ⟨_, ⟨x, hx, h1.1, by omega, rfl⟩, by rw [Ps_cls cs χ hM hω hst hV hx.1, e hx.1]⟩
  · rintro ⟨_, ⟨a, ha, a1, a2, rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := of_win cs χ hM hz ha a1 (by omega)
    exact ⟨i, Finset.mem_univ _, by rw [Ps_cls cs χ hM hω hst hV ha.1, ← e ha.1, hi]⟩

include hV hM hω hst hm in
theorem lkp_pr {C D : Set (ℤ × B)} {A A' : Set Cl} (h : LkP χ ω st m C D A A') : ∃ A0 A0', FUSSFAN.Pr cs χ m vt A0 A0' ∧ Co cs χ ω st m vt A A0 ∧ Co cs χ ω st m vt A' A0' := by
  obtain ⟨hC, hD, ⟨g, s, rfl⟩, ⟨g', s', rfl⟩, hl⟩ := h
  obtain ⟨A0, h1, h2⟩ := fct_fa cs χ hM hω hst hm hV hC g s
  obtain ⟨A0', h3, h4⟩ := fct_fa cs χ hM hω hst hm hV hD g' s'
  refine ⟨A0, A0', ⟨h1, h3, fun v hv v' hv' => ?_⟩, h2, h4⟩
  obtain ⟨a, ha, rfl⟩ := (h2.2 v).1 hv
  obtain ⟨a', ha', rfl⟩ := (h4.2 v').1 hv'
  exact (lkd_iff cs χ hM hω hst hV (h2.1 a ha) (h4.1 a' ha')).1 (hl a ha a' ha')

include hV hM hω hst hm in
theorem pr_lkp {A0 A0' : Finset Vx} (h : FUSSFAN.Pr cs χ m vt A0 A0') : ∃ C D A A', LkP χ ω st m C D A A' ∧ Co cs χ ω st m vt A A0 ∧ Co cs χ ω st m vt A' A0' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨C, g, hC, c1⟩ := fa_fct cs χ hM hω hst hm hV h1
  obtain ⟨D, g', hD, c2⟩ := fa_fct cs χ hM hω hst hm hV h2
  refine ⟨C, D, _, _, ⟨hC, hD, ⟨g, 0, rfl⟩, ⟨g', 0, rfl⟩, fun v hv v' hv' => ?_⟩, c1, c2⟩
  exact (lkd_iff cs χ hM hω hst hV (c1.1 v hv) (c2.1 v' hv')).2 (h3 _ ((c1.2 _).2 ⟨v, hv, rfl⟩) _ ((c2.2 _).2 ⟨v', hv', rfl⟩))

end Pairs

end FUSSLEVONE

namespace FUSSLEVONE

open F1 F16 F74 FUSSPL

open HXT41 (levIdx)

open FUSSP1 (lw sh per IsPl IsLbl SameV)

open FUSSRED (Cop)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder F16.CPFVtx.linearOrder F74.XiVtx.linearOrder

section One

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "V" => (B →₀ ℝ)

local notation "Vx" => FUSS.FussVtx B

local notation "J" => N3Mixed.jv (B := B)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "gg" => SGINST.cox cs χ

/-- the place of an almost positive root, in the window `0 ≤ t ≤ h + 1` -/
noncomputable def bp (a : V) : ℤ × V := ((levIdx χ a : ℤ), a)

theorem per_one : per χ 1 = (χ.order : ℤ) + 2 := by unfold per; push_cast; ring

include hM in
theorem bp_pl {a : V} (ha : a ∈ aPos cs) : IsPl cs χ (bp cs χ a) := by
  have h := F79.Base.spec cs hM χ ha
  refine (SGINST.mem_Frm cs χ).1 ((SGINST.mem_Frm_iff cs χ).2 ?_)
  change a ∈ HXT190.frameB cs χ (levIdx χ a : ℤ)
  rw [← HXT190.lev_eq_frameB cs χ (F84.Plugs.hST cs hM χ) _ h.1]
  exact h.2

include hM in
theorem bp_lbl {a : V} (ha : a ∈ aPos cs) : IsLbl cs χ 1 (bp cs χ a) := by
  have h := (F79.Base.spec cs hM χ ha).1
  refine ⟨bp_pl cs χ hM ha, Int.natCast_nonneg _, ?_⟩
  rw [per_one]; change (levIdx χ a : ℤ) < _; omega

theorem time_sh (a : V) (n : ℤ) : (sh cs χ 1 n (bp cs χ a)).1 = FANLINK.time χ a n := by
  change (levIdx χ a : ℤ) + n * per χ 1 = _
  rw [per_one]; rfl

include hM in
theorem lft_sh (a : V) (n : ℤ) : lw χ (sh cs χ 1 n (bp cs χ a)) = FANLINK.lft χ n (xv χ a) := by
  rw [FUSSFAN.lw_sh cs χ hM, pow_one]; rfl

omit [DecidableEq B] in
/-- a vertex of `CPF(W)` is a pair of an almost positive root `a` and a point of the orbit of `l_a` -/
theorem vtx_spec {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : v.root ∈ aPos cs ∧ ∃ g : W, v.pt = ρ cs g (xv χ v.root) := by
  classical
  have h := (FANUNIQ.vert_iff _ v).1 hv
  unfold cpf at h
  obtain ⟨⟨C, g⟩, hC, e⟩ := Finset.mem_image.1 h
  have h1 := ((F16.CpfApi.mem_gammaC_iff χ C).1 (Finset.mem_product.1 hC).1).1
  have h2 : v ∈ C.image fun a => (⟨a, ρ cs g (xv χ a)⟩ : CPFVtx B) := by
    dsimp only at e; rw [e]; exact Finset.mem_singleton_self v
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h2
  exact ⟨h1 ha, g, rfl⟩

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

variable {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ 1 vt)

include hM hk hV in
theorem vt_J {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (g : W) (hg : v.pt = ρ cs g (xv χ v.root)) : vt (bp cs χ v.root) (ρ cs g (lw χ (bp cs χ v.root))) = J v := by
  have ha := (vtx_spec cs χ hv).1
  have h1 := FANONE.vert_one cs χ hM hv
  have h2 : vt (bp cs χ v.root) (ρ cs g (lw χ (bp cs χ v.root))) ∈ verts (P1OF.cpfL cs χ 1) := (hV.vert _).2 ⟨_, g, bp_lbl cs χ hM ha, rfl⟩
  have h3 := FANONE.ray_one cs χ hM hk ⟨false, v⟩ hv
  have h4 := hV.ray _ (bp_pl cs χ hM ha) g false
  have hkv : (k v.root).val = levIdx χ v.root := by
    have hn := (F79.Base.spec cs hM χ ha).1
    rw [HXT41.eq_kDec_of_isDecoration cs hM χ hk _ ha]
    unfold HXT41.kDec
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine (Cop.mk.inj (FANONE.ray_inj cs χ hM le_rfl (a := ⟨false, vt (bp cs χ v.root) (ρ cs g (lw χ (bp cs χ v.root)))⟩) (a' := ⟨false, J v⟩) h2 h1 ?_)).2
  dsimp only
  rw [h4]
  refine Eq.trans ?_ h3.symm
  have e : lw χ (bp cs χ v.root) = xv χ v.root := rfl
  rw [e, ← hg, ROTCM.rotL_apply]
  unfold xiRay xiAngle
  dsimp only
  rw [hkv]
  have e2 : Real.pi * (((1 : ℕ) : ℝ) * ((bp cs χ v.root).1 : ℝ) + if (false : Bool) = true then 1 else 0) / (((1 : ℕ) : ℝ) * (χ.order : ℝ) + 2) =
      Real.pi * ((levIdx χ v.root : ℝ) + if (false : Bool) = true then 1 else 0) / ((χ.order : ℝ) + 2) := by
    unfold bp; push_cast; simp
  rw [e2]
  simp

include hM in
/-- places at neighbouring times are orthogonal -/
theorem orth_succ {z x : ℤ × V} (hz : IsPl cs χ z) (hx : IsPl cs χ x) (h : x.1 = z.1 + 1) : M.geometricForm z.2 (lw χ x) = 0 := by
  have hω : IsFundamentalWeights M (VIII11J.om M) := VIII11J.om_fw (cs := cs)
  obtain ⟨t, d⟩ := z
  obtain ⟨t', d'⟩ := x
  dsimp only at h
  subst h
  obtain ⟨i, hi, e⟩ := hz
  obtain ⟨j, hj, e'⟩ := hx
  dsimp only at hi e hj e'
  have hij : i ≠ j := by
    rintro rfl
    rw [SGINST.tc_succ, hi] at hj
    cases hh : SGINST.tc t <;> rw [hh] at hj <;> exact absurd hj (by decide)
  have h1 : d = -ρ cs (HXT190.gT χ (t + 1)) (simpleRoot i) := by
    have := SGINST.rt_succ cs χ t hi
    unfold SGINST.rt at this e
    rw [this, neg_neg, e]
  have h2 := SGINST.X_rt cs χ (ω := VIII11J.om M) hω (t := t + 1) (i := j) hj (simpleRoot i)
  have h3 : (simpleRoot i : V) j = 0 := by unfold simpleRoot; rw [Finsupp.single_apply, if_neg hij]
  rw [h3, SGINST.B2_apply] at h2
  change 2 * M.geometricForm (xv χ (SGINST.rt cs χ (t + 1) j)) _ = 0 at h2
  change M.geometricForm d (xv χ d') = 0
  rw [h1, e', map_neg, LinearMap.neg_apply, F16.Glue.geometricForm_comm]
  linarith

include hM in
/-- places at the time difference `h + 1` are orthogonal (`m = 1`) -/
theorem orth_top {x x' : ℤ × V} (hx : IsPl cs χ x) (hx' : IsPl cs χ x') (h : x'.1 = x.1 + χ.order + 1) : M.geometricForm x.2 (lw χ x') = 0 := by
  have hz : IsPl cs χ (sh cs χ 1 (-1) x') := FUSSFAN.sh_pl cs χ hM hx' (-1)
  have h1 : (sh cs χ 1 (-1) x').1 + 1 = x.1 := by
    change x'.1 + -1 * per χ 1 + 1 = _
    rw [per_one]; omega
  have h2 := orth_succ cs χ hM hz hx h1.symm
  have h3 := FUSSFAN.f_eu cs χ hM x.2 (sh cs χ 1 (-1) x').2
  have h4 := FUSSFAN.lw_sh cs χ hM (m := 1) (-1) x'
  change M.geometricForm x.2 (ρ cs gg (lw χ (sh cs χ 1 (-1) x'))) = -M.geometricForm (sh cs χ 1 (-1) x').2 (lw χ x) at h3
  rw [h2, h4, map_smul, map_smul, ← FANLINK.mul_ap, zpow_neg_one gg, mul_inv_cancel, map_one, Module.End.one_apply, neg_zero, pow_one, zpow_neg_one, smul_eq_mul] at h3
  have : (-1 : ℝ)⁻¹ ≠ 0 := by norm_num
  exact (mul_eq_zero.1 h3).resolve_left this

include hM hω hk hV in
/-- **the two link relations agree at `m = 1`** -/
theorem lk_iff {v v' : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hv' : v' ∈ verts (cpf cs χ)) : mixedAdj cs χ ω k v v' ↔ FUSSFAN.LK cs χ 1 vt (J v) (J v') := by
  obtain ⟨ha, g, hg⟩ := vtx_spec cs χ hv
  obtain ⟨hb, g', hg'⟩ := vtx_spec cs χ hv'
  have hJ := vt_J cs χ hM hk hV hv g hg
  have hJ' := vt_J cs χ hM hk hV hv' g' hg'
  obtain ⟨F1, F2⟩ := FANLINK.unitProof_FANLINK B W M cs hM χ ω hω k hk v.root ha v'.root hb
  have F3 := F2 v.pt v'.pt ⟨g, hg⟩ ⟨g', hg'⟩
  have hvt : ∀ {w : CPFVtx B} (n : ℤ) (u q : W), w.root ∈ aPos cs → w.pt = ρ cs q (xv χ w.root) → ρ cs u (FANLINK.lft χ n (xv χ w.root)) = ((-1 : ℝ) ^ n) • w.pt →
      vt (sh cs χ 1 n (bp cs χ w.root)) (ρ cs u (lw χ (sh cs χ 1 n (bp cs χ w.root)))) = vt (bp cs χ w.root) (ρ cs q (lw χ (bp cs χ w.root))) := by
    intro w n u q hw h1 h2
    refine (FUSSFAN.vt_sh cs χ hM hV (bp_pl cs χ hM hw) q u n ?_).symm
    unfold FANLINK.lft at h2
    rw [map_smul] at h2
    have h3 := smul_right_injective _ (zpow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)) h2
    change ρ cs u (ρ cs (gg ^ n) (xv χ w.root)) = ρ cs q (xv χ w.root)
    rw [← h1]; exact h3
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ : ∃ n : ℤ, 0 ≤ FANLINK.time χ v'.root n - FANLINK.time χ v.root 0 ∧ FANLINK.time χ v'.root n - FANLINK.time χ v.root 0 ≤ χ.order + 1 := by
      obtain ⟨n, h1, h2⟩ := F1 0
      rcases h1.lt_or_eq with h3 | h3
      · exact ⟨n, by omega, h2⟩
      · have : FANLINK.time χ v'.root (n + 1) = FANLINK.time χ v'.root n + (χ.order + 2) := by unfold FANLINK.time; ring
        exact ⟨n + 1, by omega, by omega⟩
    obtain ⟨u, h3, h4⟩ := (F3 0 n (by omega) h2).1 h
    rw [← time_sh, ← time_sh] at h1 h2
    have p1 := FUSSFAN.sh_pl cs χ hM (m := 1) (bp_pl cs χ hM ha) 0
    have p2 := FUSSFAN.sh_pl cs χ hM (m := 1) (bp_pl cs χ hM hb) n
    refine ⟨_, _, u, p1, p2, h1, by rw [per_one]; omega, ?_, ?_, ?_⟩
    · rcases h2.lt_or_eq with h5 | h5
      · left; omega
      · right; exact orth_top cs χ hM p1 p2 (by omega)
    · rw [hvt 0 u g ha hg h3, hJ]
    · rw [hvt n u g' hb hg' h4, hJ']
  · rintro ⟨x, x', w, p1, p2, h1, h2, -, h4, h5⟩
    rw [← hJ] at h4
    rw [← hJ'] at h5
    obtain ⟨m, e1, e2⟩ := (hV.eqv _ _ (bp_pl cs χ hM ha) p1 _ _).1 h4
    obtain ⟨n, e3, e4⟩ := (hV.eqv _ _ (bp_pl cs χ hM hb) p2 _ _).1 h5
    dsimp only at e1 e2 e3 e4
    subst e1 e3
    rw [per_one] at h2
    rw [time_sh, time_sh] at h1 h2
    refine (F3 m n (by omega) (by omega)).2 ⟨w, ?_, ?_⟩
    · rw [← lft_sh cs χ hM, e2, pow_one, hg]; rfl
    · rw [← lft_sh cs χ hM, e4, pow_one, hg']; rfl

include hM hV in
/-- a face of `CPF(W)` is a facet if and only if it has `n` vertices -/
theorem fac_card (s : Finset (CPFVtx B)) : s ∈ facets (cpf cs χ) ↔ FUSSFAN.Fa cs χ 1 (s.image J) := by
  have hc : ∀ s : Finset (CPFVtx B), (s.image J).card = s.card := fun s => Finset.card_image_of_injective _ N3Mixed.jv_inj
  have hp : ∀ s ∈ cpf cs χ, ∃ s' ∈ cpf cs χ, s ⊆ s' ∧ s'.card = Fintype.card B := by
    intro s hs
    obtain ⟨f, h1, h2, h3⟩ := hV.pure _ ((FANONE.face_one cs χ hM s).1 hs)
    obtain ⟨s', h4, rfl⟩ := (FANONE.faces_one cs χ hM f).1 h1
    exact ⟨s', h4, (Finset.image_subset_image_iff N3Mixed.jv_inj).1 h2, by rw [← hc, h3]⟩
  rw [F1.Glue.mem_facets_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s', h3, h4, h5⟩ := hp s h1
    exact ⟨(FANONE.face_one cs χ hM s).1 h1, by rw [hc, h2 s' h3 h4, h5]⟩
  · rintro ⟨h1, h2⟩
    have h3 := (FANONE.face_one cs χ hM s).2 h1
    refine ⟨h3, fun t ht hst => ?_⟩
    obtain ⟨s', h4, h5, h6⟩ := hp t ht
    exact Finset.eq_of_subset_of_card_le hst (by rw [← hc s, h2, ← h6]; exact Finset.card_le_card h5)

include hM hω hk hV in
/-- **the complex of the linked pairs at `m = 1` is the doubled cluster fan** -/
theorem xi_one : FUSSFAN.Xi cs χ 1 vt = FANONE.Ph cs χ ω k := by
  classical
  have hcc : ∀ s s' : Finset (CPFVtx B), (s.image (XiVtx.mk false) ∪ s'.image (XiVtx.mk true)).image FANONE.one = FUSSFAN.cc (s.image J) (s'.image J) := fun s s' => by
    unfold FUSSFAN.cc
    rw [Finset.image_union, Finset.image_image, Finset.image_image, Finset.image_image, Finset.image_image]; rfl
  have hver : ∀ {s : Finset (CPFVtx B)}, s ∈ facets (cpf cs χ) → ∀ v ∈ s, v ∈ verts (cpf cs χ) := fun {s} hs v hv => by
    have h1 := (F1.Glue.mem_facets_iff.1 hs).1
    exact (FANUNIQ.vert_iff _ v).2 ((F16.CpfApi.cpf_isComplex cs χ).2 _ h1 _ (Finset.singleton_subset_iff.2 hv))
  have hpr : ∀ s s' : Finset (CPFVtx B), (s ∈ facets (cpf cs χ) ∧ s' ∈ facets (cpf cs χ) ∧ ∀ v ∈ s, ∀ w ∈ s', mixedAdj cs χ ω k v w) ↔ FUSSFAN.Pr cs χ 1 vt (s.image J) (s'.image J) := by
    intro s s'
    unfold FUSSFAN.Pr
    rw [← fac_card cs χ hM hV, ← fac_card cs χ hM hV]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    constructor
    · intro h x hx x' hx'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hx'
      exact (lk_iff cs χ hM hω hk hV (hver h1 v hv) (hver h2 v' hv')).1 (h v hv v' hv')
    · intro h v hv v' hv'
      exact (lk_iff cs χ hM hω hk hV (hver h1 v hv) (hver h2 v' hv')).2 (h _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hv'))
  have hX : ∀ d : Finset (XiVtx B), d ∈ F74.Xi cs χ ω k ↔ ∃ s s' : Finset (CPFVtx B), FUSSFAN.Pr cs χ 1 vt (s.image J) (s'.image J) ∧ d ⊆ s.image (XiVtx.mk false) ∪ s'.image (XiVtx.mk true) := by
    intro d
    unfold F74.Xi xiFacets
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨f, hf, hd⟩
      obtain ⟨⟨s, s'⟩, h, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
      exact ⟨s, s', (hpr s s').1 ⟨h3, h4, h2⟩, Finset.mem_powerset.1 hd⟩
    · rintro ⟨s, s', h, hd⟩
      obtain ⟨h3, h4, h2⟩ := (hpr s s').2 h
      exact ⟨_, Finset.mem_image.2 ⟨(s, s'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h3, h4⟩, h2⟩, rfl⟩, Finset.mem_powerset.2 hd⟩
  ext c
  rw [FUSSFAN.mem_Xi, FANONE.Ph, Finset.mem_image]
  constructor
  · rintro ⟨A, A', hP, hc⟩
    obtain ⟨s, -, rfl⟩ := (FANONE.faces_one cs χ hM A).1 hP.1.1
    obtain ⟨s', -, rfl⟩ := (FANONE.faces_one cs χ hM A').1 hP.2.1.1
    rw [← hcc] at hc
    obtain ⟨d, h1, rfl⟩ := Finset.subset_image_iff.1 hc
    exact ⟨d, (hX d).2 ⟨s, s', hP, Finset.coe_subset.1 h1⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨s, s', hP, h⟩ := (hX d).1 hd
    exact ⟨_, _, hP, by rw [← hcc]; exact Finset.image_subset_image h⟩

end One

end FUSSLEVONE

namespace FUSSLEVONE

open F1 F16 F74 FUSSPL VIII11M SMALLROWS

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder F16.CPFVtx.linearOrder F74.XiVtx.linearOrder

section Fan1

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM in
theorem wk_ex : ∃ ω k, IsFundamentalWeights M ω ∧ IsDecoration cs χ k := (FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).1

include hM in
/-- the complex of the linked pairs is a complete simplicial fan, for every `m ≥ 1` -/
theorem fan_all {m : ℕ} (hm : 1 ≤ m) {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) :
    F75.IsCompleteFan ⊤ (fun a : FUSSRED.Cop Bool (FUSS.FussVtx B) => FUSSRAY.ray χ m a.cp a.vx) (FUSSFAN.Xi cs χ m vt) := by
  rcases hm.lt_or_eq with h | rfl
  · obtain ⟨hcert⟩ := FUSSFAN.cert cs χ hM hV h
    exact F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ hcert
  · obtain ⟨ω, k, hω, hk⟩ := wk_ex hM χ
    rw [xi_one cs χ hM hω hk hV]
    exact (FANONE.ph_fan cs χ hM hω hk).1

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

end Fan1

end FUSSLEVONE
