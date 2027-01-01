/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FrameSymm
public import Library.MilnorTools.CopiesBridge
public import Library.MilnorTools.StarPos
public import Library.MilnorTools.FlipBEx
public import Library.MilnorTools.StcEq
public import Library.MilnorTools.FixIff
public import Library.MilnorTools.OffInt
public import Library.MilnorTools.FctS
public import Library.MilnorTools.PsiW

@[expose] public section

/-!
# The period map extends to a homeomorphism of the whole space

HAND PROOF. The file proves `unitProof_EXTENDM`. Let W be finite and irreducible with Coxeter number h, let m ≥ 1 and ζ = e^{πi/(mh+2)}. Let Φ be a period map of level m on the regular points that carries the chamber into the chamber and has germs at the fundamental weights. Then Φ extends to exactly one homeomorphism Φ' of the complex space V. Φ' fixes 0 and commutes with W, with complex conjugation and with multiplication by ζ. It keeps the chamber in both directions.
(1) Near a regular point there is a flat chart in which Φ is a frame of solutions (`ch_exD`, `ch_ex`). A translation along a ray of the cones at z and multiplication by ζ are affine in flat charts (`aff_tr`, `aff_ze`). Conjugation is affine after a complex conjugation. The translation keeps the mirrors (`tr_mir`).
(2) The solutions are homogeneous. So Φ(e^t e) = e^{κt} Φ(e) for real t, with one constant κ (`loc_hom`, `dil`).
(3) On the cone over the first rays of a facet, multiplication by e^{iθ} is followed through one cone of the fan. This gives Φ(ζe) = ζΦ(e) there (`rot_z`, `rot_slice`). Both sides are holomorphic in a chart and agree on a real slice, so they agree near it. The regular part is connected, so they agree on all of it (`ze_comm`). The same argument from the real points of the chamber gives the rule for conjugation (`cj_comm`).
(4) Call a point z good if the inverse of Φ extends near z: there is an open chart T of the target with T(Φ(e)) = e. The points on the first rays are good, by the germs at the weights, W, the powers of ζ and the dilations (`ray_good`).
(5) Let r be a ray at z₀, let the coordinate of z₀ at r be positive, and let z₀ + Xr be good for some X > 0. Then z₀ is good (`cont_good`). The maps "subtract yr, then apply the inverse of Φ" are holomorphic on regular points (`sh_an`). A Cauchy integral continues them in y over the mirrors (`cont_g`). A relation between the determinant of the derivative and the m-th powers of the products of the roots at the point and at its image shows that the derivative at the centre is invertible (`sh_det`). The inverse function theorem gives the chart at z₀.
(6) If a first coordinate of z is positive, then a large translation, a dilation, (4) and (5) show that z is good (`good_psi`). If all first coordinates are 0 and z ≠ 0, multiply by ζ. This moves second coordinates to first coordinates (`good_ne`).
(7) So Φ extends over all points other than 0. By the dilations it extends to 0 with value 0 and is a homeomorphism (`ext_ex`). The regular points are dense and all maps are continuous, so uniqueness and the other clauses follow.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.ambiguousOpen false

namespace K1

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

section

open Topology Filter

namespace EXTENDM

open _root_.EXTENDM hiding FCh.dil Good.smul QL_lin UNIT_EXTENDM aff_tr aff_ze ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex good_ne good_psi lab_ex loc_hom phi_zero ray_good rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP HOLM

open _root_.CLHALF hiding Good

/-- **EXTEND at the level `m ≥ 2`**, both parities. `W` is a finite irreducible Coxeter group, `χ` a two-colouring, `st` the permutation `i ↦ i*`. Let `Φ` be a period map of level `m` on the regular part `V_ℂ^reg` that carries the chamber into the chamber and has the germs (J) at the `n` fundamental weights.
Then `Φ` extends to exactly one homeomorphism `Φ'` of `V_ℂ`, and `Φ'` has all the clauses of the period theorem `HOLM.HolFormm`: it fixes 0, it commutes with `W`, with the complex conjugation and with the multiplication by `ζ = e^(πi/(mh+2))`, a point is in the chamber if and only if its image is, and it is a period map. -/
def UNIT_EXTENDM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i)) →
    ∀ Φ : Reg cs ≃ₜ Reg cs, IsPerReg cs χ st m Φ → (∀ e : Reg cs, InCh cs e.1 → InCh cs (Φ e).1) → Germ cs Φ →
      ∃! Φ' : VC cs ≃ₜ VC cs, (∀ e : Reg cs, Φ' e.1 = (Φ e).1) ∧ IsHolForm cs χ st m Φ'

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open _root_.EXTENDM hiding FCh.dil Good.smul QL_lin UNIT_EXTENDM aff_tr aff_ze ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex good_ne good_psi lab_ex loc_hom phi_zero ray_good rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP

open _root_.CLHALF hiding Good

open FUSSPL CONFN

open _root_.VIII11M hiding GK_one G_inv K_inv K_row lab_ex p114 sign_law tb_basis transp two_h

open K1.VIII11M

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open K1.FLATCHARTS

open _root_.HOMEON hiding at_W cm off_iff psi_W symW

open K1.HOMEON

open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac

open K1.ENDN

open _root_.CLMAXI (rv_emb ev_iff)

section Ch

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- a labelled facet at each point -/
theorem lab_ex {A : Finset Cl} {z : V × V} (hz : z ∈ Stc χ st m A) : ∃ D : B → Cl, Function.Injective D ∧ vs D = A := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst (stc_fac hM χ hm2 hst hz)
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hF.clu
  exact ⟨fun i => VIII11M.cl χ st m (x i) (y (x i)), vert_inj hM χ hst hF hx, Finset.coe_injective ((vs_coe _).trans (vert_rng hM χ hst hF hx).symm)⟩

include hM hst hm2 in
theorem stc_ex (z : V × V) : ∃ A, z ∈ Stc χ st m A := by
  obtain ⟨A, B', h⟩ := (MP hM χ hm2 hst).at_ex z
  exact ⟨A, by rw [Stc_eq hM χ hm2 hst]; exact ⟨B', h⟩⟩

include hM hst hm2 in
/-- **the flat chart at a point off the mirrors**, and the period map in this chart is a frame of solutions -/
theorem ch_exD {z₀ : V × V} (hz : ¬ OnMir cs z₀) {D : B → Cl} (hD : Function.Injective D) (hA₀ : z₀ ∈ Stc χ st m (vs D)) : ∃ c, FCh χ st m z₀ c ∧ (∀ z ∈ c.source, z ∈ Stc χ st m (vs D) → ∀ i, c z i = QU χ st m (vs D) z (D i)) ∧ ∀ Φ : Reg cs ≃ₜ Reg cs, IsPerReg cs χ st m Φ → ∀ e, TT Φ 1 e = z₀ → ∃ G, IsFramem cs χ m G (vc cs e.1) ∧ ∀ᶠ e' in 𝓝 e, c (TT Φ 1 e') = G (vc cs e'.1) := by
  classical
  obtain ⟨T, hT, e, e0, e1, e2, e3, -⟩ := (flat4 hM χ hm2 hst hz).2 _ hA₀
  let E : B ≃ vs D := Equiv.ofBijective (fun i => ⟨D i, mem_vs D i⟩) ⟨fun i j h => hD (congrArg Subtype.val h), fun ⟨a, ha⟩ => by obtain ⟨i, rfl⟩ := vs_mem ha; exact ⟨i, rfl⟩⟩
  let H : (vs D → ℂ) ≃ₜ (B → ℂ) := (Homeomorph.piCongrLeft (Y := fun _ => ℂ) E).symm
  have hH : ∀ q i, H q i = q (E i) := fun q i => rfl
  have hsum : ∀ F : Cl → ℂ, ∑ a ∈ vs D, F a = ∑ i, F (D i) := vs_sum hD
  refine ⟨e.transHomeomorph H, ⟨e0, ⟨fun A i a => T A (D i) a, fun z h A hA i => ?_⟩, ?_⟩, fun z h hzD i => e2 z h hzD ⟨D i, mem_vs D i⟩, ?_⟩
  · exact e3 A ((e1 z h).2 A hA) z h hA ⟨D i, mem_vs D i⟩
  · have h1 : ∀ A : Finset Cl, ∃ S : Cl → B → ℝ, ∀ z ∈ e.source, z ∈ Stc χ st m A → ∀ a ∈ A, QU χ st m A z a = ∑ i, (S a i : ℂ) * (e.transHomeomorph H) z i := fun A => by
      by_cases hA : z₀ ∈ Stc χ st m A
      · obtain ⟨-, S, -, -, s1, s2⟩ := hT A hA
        refine ⟨fun a i => S a (D i), fun z h hzA a ha => ?_⟩
        have h2 : ∀ i, (e.transHomeomorph H) z i = ∑ a ∈ A, (T A (D i) a : ℂ) * QU χ st m A z a := fun i => e3 A hA z h hzA ⟨D i, mem_vs D i⟩
        simp only [h2, Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_eq_single a]
        · have h3 := s1 a ha
          have h4 := congrArg (fun r : ℝ => (r : ℂ)) h3
          simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one] at h4
          rw [hsum] at h4
          calc _ = (∑ i, (S a (D i) : ℂ) * (T A (D i) a : ℂ)) * QU χ st m A z a := by rw [h4, one_mul]
            _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        · intro a₁ ha₁ hne
          have h3 := s2 a ha a₁ ha₁ (Ne.symm hne)
          have h4 := congrArg (fun r : ℝ => (r : ℂ)) h3
          simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] at h4
          rw [hsum] at h4
          calc _ = (∑ i, (S a (D i) : ℂ) * (T A (D i) a₁ : ℂ)) * QU χ st m A z a₁ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
            _ = 0 := by rw [h4, zero_mul]
        · exact fun h => absurd ha h
      · exact ⟨0, fun z h hzA => absurd ((e1 z h).2 A hzA) hA⟩
    choose S hS using h1
    exact ⟨S, fun z h A hA a ha => hS A z h hA a ha⟩
  · rintro Φ hP e₁ rfl
    obtain ⟨G, g1, g2⟩ := key hM χ hm2 hst hP.2 e₁ 1 hD hA₀ (ch := e) ⟨e0, e2, fun A hA => ⟨T A, fun z h h' => e3 A hA z h h'⟩⟩ e1
    exact ⟨G, g1, g2.mono fun e' h => funext fun i => h.2 i⟩

include hM hst hm2 in
theorem ch_ex {z₀ : V × V} (hz : ¬ OnMir cs z₀) : ∃ c, FCh χ st m z₀ c ∧ ∀ Φ : Reg cs ≃ₜ Reg cs, IsPerReg cs χ st m Φ → ∀ e, TT Φ 1 e = z₀ → ∃ G, IsFramem cs χ m G (vc cs e.1) ∧ ∀ᶠ e' in 𝓝 e, c (TT Φ 1 e') = G (vc cs e'.1) := by
  obtain ⟨A₀, hA₀⟩ := stc_ex hM χ hm2 hst z₀
  obtain ⟨D, hD, rfl⟩ := lab_ex hM χ hm2 hst hA₀
  obtain ⟨c, h1, -, h2⟩ := ch_exD hM χ hm2 hst hz hD hA₀
  exact ⟨c, h1, h2⟩

include hM hst hm2 in
theorem tr_at {z : V × V} {v : Cl} {y : ℝ} (h0 : 0 < psiV χ st m z v) (hy : 0 < psiV χ st m z v + y) {A A' : Finset Cl} (h : (MP hM χ hm2 hst).At z A A') :
    psiV χ st m (z + y • VIII11M.rv χ m false v) = (fun i => psiV χ st m z i + if i = v then y else 0) ∧ phiV χ st m (z + y • VIII11M.rv χ m false v) = phiV χ st m z ∧ (MP hM χ hm2 hst).At (z + y • VIII11M.rv χ m false v) A A' := by
  have hv : v ∈ A := by by_contra hv; exact h0.ne' (h.2.1 v hv)
  have h1 : psiV χ st m (z + y • VIII11M.rv χ m false v) = (fun i => psiV χ st m z i + if i = v then y else 0) ∧ phiV χ st m (z + y • VIII11M.rv χ m false v) = phiV χ st m z := by
    refine (MP hM χ hm2 hst).uni h.1 _ _ (fun i => ?_) ((MP hM χ hm2 hst).phi0 z) (fun i hi => ?_) h.2.2 _ ?_
    · split_ifs with hi
      · rw [hi]; exact hy.le
      · rw [add_zero]; exact (MP hM χ hm2 hst).psi0 z i
    · rw [show psiV χ st m z i = 0 from h.2.1 i hi, ite_eq_right fun e : i = v => hi (e ▸ hv), add_zero]
    · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', ite_eq_left hv]
      conv_lhs => rw [h.eq]
      exact add_right_comm _ _ _
  refine ⟨h1.1, h1.2, h.1, fun i hi => ?_, fun i hi => ?_⟩
  · show psiV χ st m _ i = 0
    rw [h1.1]; show psiV χ st m z i + _ = 0
    rw [show psiV χ st m z i = 0 from h.2.1 i hi, ite_eq_right fun e : i = v => hi (e ▸ hv), add_zero]
  · show phiV χ st m _ i = 0
    rw [h1.2]; exact h.2.2 i hi

include hM hst hm2 in
theorem tr_psi {z : V × V} {v : Cl} {y : ℝ} (h0 : 0 < psiV χ st m z v) (hy : 0 < psiV χ st m z v + y) :
    psiV χ st m (z + y • VIII11M.rv χ m false v) = (fun i => psiV χ st m z i + if i = v then y else 0) ∧ phiV χ st m (z + y • VIII11M.rv χ m false v) = phiV χ st m z := by
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
  exact ⟨(tr_at hM χ hm2 hst h0 hy h).1, (tr_at hM χ hm2 hst h0 hy h).2.1⟩

include hM hst hm2 in
theorem tr_stc {z : V × V} {v : Cl} {y : ℝ} (h0 : 0 < psiV χ st m z v) (hy : 0 < psiV χ st m z v + y) {A : Finset Cl} (h : z ∈ Stc χ st m A) :
    z + y • VIII11M.rv χ m false v ∈ Stc χ st m A ∧ ∀ a, QU χ st m A (z + y • VIII11M.rv χ m false v) a = QU χ st m A z a + if a = v then (y : ℂ) else 0 := by
  obtain ⟨p1, p2⟩ := tr_psi hM χ hm2 hst h0 hy
  constructor
  · rw [Stc_eq hM χ hm2 hst] at h ⊢
    obtain ⟨A', h⟩ := h
    exact ⟨A', (tr_at hM χ hm2 hst h0 hy h).2.2⟩
  · intro a
    unfold QU
    rw [p1, p2]
    by_cases h : a = v
    · simp only [ite_eq_left h]; push_cast; ring
    · simp only [ite_eq_right h, add_zero]

include hM hst hm2 in
theorem tr_mir1 {z : V × V} {v : Cl} {y : ℝ} (h0 : 0 < psiV χ st m z v) (hy : 0 < psiV χ st m z v + y) (h : OnMir cs z) : OnMir cs (z + y • VIII11M.rv χ m false v) := by
  have h5 := (flat3 hM χ hm2 hst).2.2.2.2.1
  obtain ⟨A, hA, a, ha, h1, h2⟩ := (h5 z).1 h
  have hav : a ≠ v := fun e => h0.ne' (e ▸ h1)
  obtain ⟨g1, g2⟩ := tr_stc hM χ hm2 hst h0 hy hA
  refine (h5 _).2 ⟨A, g1, a, ha, ?_, ?_⟩
  · rw [(tr_psi hM χ hm2 hst h0 hy).1]; show psiV χ st m z a + _ = 0; rw [h1, ite_eq_right hav, add_zero]
  · rw [g2, ite_eq_right hav, add_zero, h2]

include hM hst hm2 in
/-- a translation along a ray of the cones at `z` keeps the mirrors -/
theorem tr_mir {z : V × V} {v : Cl} {y : ℝ} (h0 : 0 < psiV χ st m z v) (hy : 0 < psiV χ st m z v + y) : OnMir cs (z + y • VIII11M.rv χ m false v) ↔ OnMir cs z := by
  refine ⟨fun h => ?_, tr_mir1 hM χ hm2 hst h0 hy⟩
  have h1 : psiV χ st m (z + y • VIII11M.rv χ m false v) v = psiV χ st m z v + y := by rw [(tr_psi hM χ hm2 hst h0 hy).1]; simp
  have := tr_mir1 hM χ hm2 hst (y := -y) (by rw [h1]; exact hy) (by rw [h1]; linarith) h
  rwa [tr_back] at this

include hM hst hm2 in
theorem aff_tr {z : V × V} {v : Cl} {y : ℝ} (h0 : 0 < psiV χ st m z v) (hy : 0 < psiV χ st m z v + y) : Aff χ st m (fun z => z + y • VIII11M.rv χ m false v) z := by
  classical
  have hm : 1 ≤ m := by omega
  refine ⟨Fs χ st m, inferInstance, fun p => p.1, fun p => p.1, fun _ a₁ a => if a₁ = a then 1 else 0, fun _ a₁ => if a₁ = v then (y : ℂ) else 0, ?_⟩
  have hc := ((flat2 hM χ hm2 hst).2.1 v).1
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h0), (hc.add continuous_const).continuousAt.eventually (lt_mem_nhds hy)] with z' g1 g2
  obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z'
  obtain ⟨g3, g4⟩ := tr_stc hM χ hm2 hst g1 g2 hA
  refine ⟨⟨A, (mem_Fs hM χ hm hst).2 (stc_fac hM χ hm2 hst hA)⟩, hA, g3, fun a₁ ha₁ => ?_⟩
  show QU χ st m A _ a₁ = _
  rw [g4]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left ha₁]

include hM hst hm2 in
/-- the second chart is linear in the first chart on each cone -/
theorem QL_lin {z : V × V} {A A' : Finset Cl} (h : (MP hM χ hm2 hst).At z A A') {b : Cl} (hb : b ∈ A') : QL χ st m A' z b = ∑ a ∈ A, (hV χ st m (A' : Set Cl) b a : ℂ) * QU χ st m A z a := by
  have h1 := ((flat2 hM χ hm2 hst).2.2.1 A A' h.1 z ((tau_iff hM χ hm2 hst h.1 z).2 h)).2.2.2.2.2
  rw [Finset.sum_congr rfl fun a ha => by rw [h1 a ha, Finset.mul_sum], Finset.sum_comm, Finset.sum_eq_single b]
  · have h2 := (MP hM χ hm2 hst).HG h.1 b hb b hb
    rw [ite_eq_left rfl] at h2
    have h3 := congrArg (fun r : ℝ => (r : ℂ)) h2
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one] at h3
    calc _ = (∑ a ∈ A, (hV χ st m (A' : Set Cl) b a : ℂ) * (gV χ st m (A : Set Cl) a b : ℂ)) * QL χ st m A' z b := by
          rw [show (∑ a ∈ A, (hV χ st m (A' : Set Cl) b a : ℂ) * (gV χ st m (A : Set Cl) a b : ℂ)) = 1 from h3, one_mul]
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  · intro b' hb' hne
    have h2 := (MP hM χ hm2 hst).HG h.1 b hb b' hb'
    rw [ite_eq_right (Ne.symm hne)] at h2
    have h3 := congrArg (fun r : ℝ => (r : ℂ)) h2
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] at h3
    calc _ = (∑ a ∈ A, (hV χ st m (A' : Set Cl) b a : ℂ) * (gV χ st m (A : Set Cl) a b' : ℂ)) * QL χ st m A' z b' := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [show (∑ a ∈ A, (hV χ st m (A' : Set Cl) b a : ℂ) * (gV χ st m (A : Set Cl) a b' : ℂ)) = 0 from h3, zero_mul]
  · exact fun h => absurd hb h

include hM hst hm2 in
theorem aff_ze (z : V × V) : Aff χ st m (ze χ m) z := by
  classical
  have hm : 1 ≤ m := by omega
  refine ⟨Fs χ st m × Fs χ st m, inferInstance, fun p => p.1.1, fun p => img (Rm χ st) p.2.1, fun p a₁ a => if h : ∃ b ∈ p.2.1, Rm χ st b = a₁ then -Complex.I * (hV χ st m (p.2.1 : Set Cl) h.choose a : ℂ) else 0, fun _ _ => 0, Eventually.of_forall fun z' => ?_⟩
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z'
  have h1 : z' ∈ Stc χ st m A := by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h⟩
  have h2 : z' ∈ Std χ st m A' := ⟨A, h.1, (tau_iff hM χ hm2 hst h.1 z').2 h⟩
  obtain ⟨g3, g4⟩ := (flat5 hM χ hm2 hst).2.2.1 z' A' h2
  refine ⟨⟨⟨A, (mem_Fs hM χ hm hst).2 h.1.1⟩, ⟨A', (mem_Fs hM χ hm hst).2 h.1.2.1⟩⟩, h1, g3, fun a₁ ha₁ => ?_⟩
  have h3 : ∃ b ∈ A', Rm χ st b = a₁ := by
    have ha₁' : a₁ ∈ img (Rm χ st) A' := ha₁
    rw [img_eq] at ha₁'; exact Finset.mem_image.1 ha₁'
  show QU χ st m (img (Rm χ st) A') (ze χ m z') a₁ = ∑ a ∈ A, (if h : ∃ b ∈ A', Rm χ st b = a₁ then -Complex.I * (hV χ st m (A' : Set Cl) h.choose a : ℂ) else 0) * QU χ st m A z' a + 0
  rw [Finset.sum_congr rfl fun a _ => by rw [dite_eq_left h3]]
  obtain ⟨k1, k2⟩ := h3.choose_spec
  conv_lhs => rw [← k2]
  rw [g4 _ k1, QL_lin hM χ hm2 hst h k1, Finset.mul_sum, add_zero]
  exact Finset.sum_congr rfl fun a _ => by ring

end Ch

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open _root_.EXTENDM hiding FCh.dil Good.smul QL_lin UNIT_EXTENDM aff_tr aff_ze ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex good_ne good_psi lab_ex loc_hom phi_zero ray_good rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP

open _root_.CLHALF hiding Good

open FUSSPL CONFN

open _root_.VIII11M hiding GK_one G_inv K_inv K_row lab_ex p114 sign_law tb_basis transp two_h

open K1.VIII11M

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open K1.FLATCHARTS

open _root_.HOMEON hiding at_W cm off_iff psi_W symW

open K1.HOMEON

open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac

open K1.ENDN

open _root_.CLMAXI (rv_emb ev_iff)

section Sym

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable {χ : Bicolouring cs} {m : ℕ}

variable (hM : F16.IsIrreducible M) (χ) (hm2 : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ)

include hM hst hm2 hP in
/-- near each regular point the period map carries the multiplication by `e^τ` to the multiplication by `e^(κτ)` in the flat chart -/
theorem loc_hom (e : Reg cs) : ∃ c, FCh χ st m (TT Φ 1 e) c ∧ ∀ᶠ τ in 𝓝 (0 : ℂ), TT Φ 1 (ex τ e) ∈ c.source ∧ c (TT Φ 1 (ex τ e)) = Complex.exp (ka χ m * τ) • c (TT Φ 1 e) := by
  obtain ⟨c, h1, h2⟩ := ch_ex hM χ hm2 hst (TT_off Φ e)
  obtain ⟨G, g1, g2⟩ := h2 Φ hP e rfl
  refine ⟨c, h1, ?_⟩
  have ht : Tendsto (fun τ : ℂ => ex τ e) (𝓝 0) (𝓝 e) := by
    have := (ex_cont1 e).tendsto 0; rwa [ex_zero] at this
  have hs := ((TT_emb (cs := cs) Φ 1).continuous.continuousAt (x := e)).eventually (c.open_source.mem_nhds h1.src)
  filter_upwards [ht.eventually g2, ht.eventually hs, eventually_all.2 fun i => hom_c (g1.1 i)] with τ k1 k2 k3
  refine ⟨k2, k1.trans ?_⟩
  rw [show vc cs (ex τ e).1 = Complex.exp τ • vc cs e.1 from vc_mv cs τ e.1, g2.self_of_nhds]
  exact funext fun i => k3 i

include hM hst hm2 in
theorem _root_.EXTENDM.FCh.dil_k1 {z₀ : V × V} {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (h : FCh χ st m z₀ c) {z : V × V} (hz : z ∈ c.source) {s : ℝ} (hs : 0 ≤ s) (hz' : s • z ∈ c.source) : c (s • z) = (s : ℂ) • c z := by
  obtain ⟨T, hT⟩ := h.dn
  obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z
  obtain ⟨g3, g4⟩ := (flat5 hM χ hm2 hst).2.1 s hs z A hA
  funext i
  rw [hT _ hz' A g3 i, Pi.smul_apply, hT _ hz A hA i, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [g4 a ha]; ring

include hM hst hm2 hP in
/-- **DILATION**: `Φ(e^t e) = e^(κt) Φ(e)` for real `t` -/
theorem dil (e : Reg cs) (t : ℝ) : TT Φ 1 (ex t e) = Real.exp (ka χ m * t) • TT Φ 1 e := by
  have hTc := (TT_emb (cs := cs) Φ 1).continuous
  let S : Set ℝ := {t | TT Φ 1 (ex t e) = Real.exp (ka χ m * t) • TT Φ 1 e}
  have hR : Continuous fun t : ℝ => Real.exp (ka χ m * t) • TT Φ 1 e := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
  have hC : IsClosed S := isClosed_eq (hTc.comp ((ex_cont1 e).comp Complex.continuous_ofReal)) hR
  have hO : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    obtain ⟨c, h1, h2⟩ := loc_hom χ hM hm2 hst hP (ex t₀ e)
    have k1 : Tendsto (fun t : ℝ => ((t - t₀ : ℝ) : ℂ)) (𝓝 t₀) (𝓝 0) := by
      have : Continuous fun t : ℝ => ((t - t₀ : ℝ) : ℂ) := by fun_prop
      have := this.tendsto t₀; simpa using this
    have k2 : ∀ᶠ t in 𝓝 t₀, Real.exp (ka χ m * t) • TT Φ 1 e ∈ c.source := hR.continuousAt.eventually (c.open_source.mem_nhds (by
      have : Real.exp (ka χ m * t₀) • TT Φ 1 e = TT Φ 1 (ex t₀ e) := ht₀.symm
      show Real.exp (ka χ m * t₀) • TT Φ 1 e ∈ c.source
      rw [this]; exact h1.src))
    filter_upwards [k1.eventually h2, k2] with t ⟨k3, k4⟩ k5
    have k6 : ex ((t - t₀ : ℝ) : ℂ) (ex t₀ e) = ex t e := by rw [← ex_add]; congr 1; push_cast; ring
    have k7 : Real.exp (ka χ m * t) • TT Φ 1 e = Real.exp (ka χ m * (t - t₀)) • TT Φ 1 (ex t₀ e) := by
      have : TT Φ 1 (ex t₀ e) = Real.exp (ka χ m * t₀) • TT Φ 1 e := ht₀
      rw [this, smul_smul, ← Real.exp_add]; congr 2; ring
    rw [k6] at k3 k4
    rw [k7] at k5
    show TT Φ 1 (ex t e) = _
    rw [k7]
    refine c.injOn k3 k5 (k4.trans ?_)
    rw [h1.dil_k1 χ hM hm2 hst h1.src (Real.exp_pos _).le k5]
    congr 1; push_cast; rfl
  have h : S = Set.univ := IsClopen.eq_univ ⟨hC, hO⟩ ⟨0, by show TT Φ 1 (ex ((0 : ℝ) : ℂ) e) = _; rw [Complex.ofReal_zero, ex_zero, mul_zero, Real.exp_zero, one_smul]⟩
  exact (h ▸ Set.mem_univ t : t ∈ S)

include hM hst hm2 in
/-- the points of the cone of `ρ_1(A)`: the rotation goes through `cone(A, A)` to `ζ z` -/
theorem rot_z {A : Finset Cl} (hA : A ∈ (MP hM χ hm2 hst).F) {z : V × V} (h1 : ∀ i, i ∉ A → psiV χ st m z i = 0) (h2 : phiV χ st m z = 0) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    psiV χ st m (c • z + s • ze χ m z) = (fun i => c * psiV χ st m z i) ∧ c • z + s • ze χ m z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (c • z + s • ze χ m z) a = (c + s * Complex.I) * psiV χ st m z a := by
  have hl := (MP hM χ hm2 hst).self hA
  have hVx : ∀ a ∈ A, a ∈ Vtx χ st m := fun a ha => fcs_vtx χ hl.1 (Finset.mem_coe.2 ha)
  have hz : (MP hM χ hm2 hst).At z A A := ⟨hl, h1, fun i _ => congrFun h2 i⟩
  have he : z = ∑ a ∈ A, psiV χ st m z a • VIII11M.rv χ m false a := by
    have := hz.eq
    rw [Finset.sum_eq_zero (s := A) (f := fun b => (MP hM χ hm2 hst).phi z b • (MP hM χ hm2 hst).r2 b) fun b _ => by rw [show (MP hM χ hm2 hst).phi z b = 0 from congrFun h2 b, zero_smul], add_zero] at this
    exact this
  have hze : ze χ m z = ∑ a ∈ A, psiV χ st m z a • VIII11M.rv χ m true a := by
    conv_lhs => rw [he]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul]; congr 1; exact ze_1 χ (hVx a ha)
  have hu := (MP hM χ hm2 hst).uni hl (fun i => c * psiV χ st m z i) (fun i => s * psiV χ st m z i) (fun i => mul_nonneg hc ((MP hM χ hm2 hst).psi0 z i)) (fun i => mul_nonneg hs ((MP hM χ hm2 hst).psi0 z i))
    (fun i hi => by rw [h1 i hi, mul_zero]) (fun i hi => by rw [h1 i hi, mul_zero]) (c • z + s • ze χ m z) (by
      have e1 : c • z = ∑ a ∈ A, (c * psiV χ st m z a) • VIII11M.rv χ m false a := by
        conv_lhs => rw [he]
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _
      have e2 : s • ze χ m z = ∑ a ∈ A, (s * psiV χ st m z a) • VIII11M.rv χ m true a := by
        rw [hze, Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _
      rw [e1, e2]; rfl)
  have hat : (MP hM χ hm2 hst).At (c • z + s • ze χ m z) A A := ⟨hl, fun i hi => by rw [hu.1]; show c * psiV χ st m z i = 0; rw [h1 i hi, mul_zero], fun i hi => by rw [hu.2]; show s * psiV χ st m z i = 0; rw [h1 i hi, mul_zero]⟩
  refine ⟨hu.1, by rw [Stc_eq hM χ hm2 hst]; exact ⟨A, hat⟩, fun a ha => ?_⟩
  rw [QU_eq hM χ hm2 hst, PM.QA, PM.im_eq hat, hu.1, hu.2, Finset.sum_congr rfl fun b hb => by rw [(MP hM χ hm2 hst).gs hA a ha b hb]]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left ha]
  push_cast; ring

include hM hst hm2 hP in
/-- on the cone of `ρ_1(A)` the period map carries the multiplication by `ζ` to the multiplication by `ζ` -/
theorem rot_slice {A : Finset Cl} (hA : A ∈ (MP hM χ hm2 hst).F) (e : Reg cs) (h1 : ∀ i, i ∉ A → psiV χ st m (TT Φ 1 e) i = 0) (h2 : phiV χ st m (TT Φ 1 e) = 0) :
    TT Φ 1 (ex (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) e) = ze χ m (TT Φ 1 e) := by
  have hTc := (TT_emb (cs := cs) Φ 1).continuous
  have hk := (ka_pos χ m).ne'
  have hkc : (ka χ m : ℂ) ≠ 0 := by exact_mod_cast hk
  set z := TT Φ 1 e with hz
  let q : ℝ → ℂ := fun θ => ((θ / ka χ m : ℝ) : ℂ) * Complex.I
  have hq : Continuous q := by fun_prop
  let r : ℝ → V × V := fun θ => Real.cos θ • z + Real.sin θ • ze χ m z
  have hr : Continuous r := (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  let S : Set ℝ := {θ | TT Φ 1 (ex (q θ) e) = r θ}
  have hC : IsClosed S := isClosed_eq (hTc.comp ((ex_cont1 e).comp hq)) hr
  have h0 : (0 : ℝ) ∈ S := by
    show TT Φ 1 (ex (((0 / ka χ m : ℝ) : ℂ) * Complex.I) e) = Real.cos 0 • z + Real.sin 0 • ze χ m z
    rw [zero_div, Complex.ofReal_zero, zero_mul, ex_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  have hI : Set.Icc 0 (Real.pi / 2) ⊆ S := (hC.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0 fun θ₀ ⟨hθ, hθ0, hθ1⟩ => by
    have hθ' : TT Φ 1 (ex (q θ₀) e) = r θ₀ := hθ
    obtain ⟨c, g1, g2⟩ := loc_hom χ hM hm2 hst hP (ex (q θ₀) e)
    have k1 : Tendsto (fun θ : ℝ => q (θ - θ₀)) (𝓝 θ₀) (𝓝 0) := by
      have : Continuous fun θ : ℝ => q (θ - θ₀) := by fun_prop
      have := this.tendsto θ₀; simpa [q] using this
    have k2 : ∀ᶠ θ in 𝓝 θ₀, r θ ∈ c.source := hr.continuousAt.eventually (c.open_source.mem_nhds (by rw [← hθ']; exact g1.src))
    have k3 : ∀ᶠ θ in 𝓝[>] θ₀, θ ∈ Set.Ioo θ₀ (Real.pi / 2) := Ioo_mem_nhdsGT hθ1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (k1.eventually g2), mem_nhdsWithin_of_mem_nhds k2, k3] with θ ⟨k4, k5⟩ k6 k7
    have e1 : ex (q (θ - θ₀)) (ex (q θ₀) e) = ex (q θ) e := by rw [← ex_add]; congr 1; simp only [q]; push_cast; ring
    rw [e1] at k4 k5
    show TT Φ 1 (ex (q θ) e) = r θ
    refine c.injOn k4 k6 (k5.trans ?_)
    obtain ⟨T, hT⟩ := g1.dn
    have hf : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), r θ ∈ c.source → ∀ i, c (r θ) i = Complex.exp (θ * Complex.I) * ∑ a ∈ A, (T A i a : ℂ) * psiV χ st m z a := fun θ hθ hs i => by
      obtain ⟨-, j1, j2⟩ := rot_z χ hM hm2 hst hA h1 h2 (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
      rw [hT _ hs A j1 i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [j2 a ha, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    funext i
    rw [hθ', Pi.smul_apply, hf θ₀ ⟨hθ0, hθ1.le⟩ (by rw [← hθ']; exact g1.src) i, hf θ ⟨hθ0.trans k7.1.le, k7.2.le⟩ k6 i, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [q]; push_cast; field_simp; ring
  have h3 : TT Φ 1 (ex (q (Real.pi / 2)) e) = r (Real.pi / 2) := hI ⟨by positivity, le_rfl⟩
  have h4 : q (Real.pi / 2) = ((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I := by
    simp only [q]; congr 2; unfold ka; field_simp
  rw [h4] at h3
  rw [h3]
  show Real.cos (Real.pi / 2) • z + Real.sin (Real.pi / 2) • ze χ m z = _
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]

include hM hst hm2 in
/-- a point of `St(A)` with real coordinates `Q^A` is in the cone of `ρ_1(A)` -/
theorem phi_zero {A : Finset Cl} {z : V × V} (hz : z ∈ Stc χ st m A) (h : ∀ a ∈ A, (QU χ st m A z a).im = 0) : phiV χ st m z = 0 := by
  rw [Stc_eq hM χ hm2 hst] at hz
  obtain ⟨A', hz⟩ := hz
  funext b
  by_cases hb : b ∈ A'
  · have h1 : ∀ a ∈ A, ∑ b ∈ A', (MP hM χ hm2 hst).g A a b * (MP hM χ hm2 hst).phi z b = 0 := fun a ha => by
      rw [← PM.im_eq hz]
      have := h a ha
      rwa [QU_im hM χ hm2 hst] at this
    have h2 : ∑ a ∈ A, (MP hM χ hm2 hst).h A' b a * ∑ b' ∈ A', (MP hM χ hm2 hst).g A a b' * (MP hM χ hm2 hst).phi z b' = 0 := Finset.sum_eq_zero fun a ha => by rw [h1 a ha, mul_zero]
    simp only [Finset.mul_sum] at h2
    rw [Finset.sum_comm] at h2
    have h3 : ∀ b' ∈ A', ∑ a ∈ A, (MP hM χ hm2 hst).h A' b a * ((MP hM χ hm2 hst).g A a b' * (MP hM χ hm2 hst).phi z b') = if b = b' then (MP hM χ hm2 hst).phi z b' else 0 := fun b' hb' => by
      rw [show (if b = b' then (MP hM χ hm2 hst).phi z b' else 0) = (if b = b' then 1 else 0) * (MP hM χ hm2 hst).phi z b' by split_ifs <;> simp, ← (MP hM χ hm2 hst).HG hz.1 b hb b' hb', Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq, ite_eq_left hb] at h2
    exact h2
  · exact hz.2.2 b hb

include hM hst hm2 hP in
/-- **THE MULTIPLICATION BY `ζ`**: `Φ(ζ e) = ζ Φ(e)` on `V_ℂ^reg` -/
theorem ze_comm (e : Reg cs) : TT Φ 1 (ex (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) e) = ze χ m (TT Φ 1 e) := by
  set q : ℂ := ((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I with hq
  have hTc := (TT_emb (cs := cs) Φ 1).continuous
  have c1 : Continuous fun e => TT Φ 1 (ex q e) := hTc.comp (ex_cont2 q)
  have c2 : Continuous fun e => ze χ m (TT Φ 1 e) := (ze_cont χ).comp hTc
  have dat : ∀ e, TT Φ 1 (ex q e) = ze χ m (TT Φ 1 e) → ∃ (c : OpenPartialHomeomorph (V × V) (B → ℂ)) (G₁ G₂ : (B → ℂ) → B → ℂ), TT Φ 1 (ex q e) ∈ c.source ∧ AnalyticAt ℂ G₁ (vc cs e.1) ∧ AnalyticAt ℂ G₂ (vc cs e.1) ∧
      (∀ᶠ e' in 𝓝 e, c (TT Φ 1 (ex q e')) = G₁ (vc cs e'.1)) ∧ ∀ᶠ e' in 𝓝 e, c (ze χ m (TT Φ 1 e')) = G₂ (vc cs e'.1) := fun e he => by
    obtain ⟨c, h1, h2⟩ := ch_ex hM χ hm2 hst (TT_off Φ (ex q e))
    obtain ⟨G, g1, g2⟩ := h2 Φ hP _ rfl
    obtain ⟨c', h1', h2'⟩ := ch_ex hM χ hm2 hst (TT_off Φ e)
    obtain ⟨G', g1', g2'⟩ := h2' Φ hP _ rfl
    obtain ⟨L, b, hL⟩ := aff_ch χ (ze_cont χ) (aff_ze hM χ hm2 hst _) (by rw [← he]; exact h1) h1' (frame_an g1') g2'
    refine ⟨c, fun v => G (Complex.exp q • v), fun v => L.mulVec (G' v) + b, h1.src, ?_, ?_, ?_, hL⟩
    · refine AnalyticAt.comp (g := G) (f := fun v : B → ℂ => Complex.exp q • v) ?_ (AnalyticAt.pi fun i => analyticAt_const.mul (analyticAt_pi_iff.1 analyticAt_id i))
      show AnalyticAt ℂ G (Complex.exp q • vc cs e.1)
      rw [← vc_mv]; exact frame_an g1
    · refine AnalyticAt.add ?_ analyticAt_const
      exact AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.1 (frame_an g1') j)
    · filter_upwards [(ex_cont2 q).continuousAt.eventually g2] with e' h
      rw [h, show vc cs (ex q e').1 = Complex.exp q • vc cs e'.1 from vc_mv cs q e'.1]
  obtain ⟨A, A', hA, -⟩ := (MP hM χ hm2 hst).at_ex 0
  have hAF := ((MP hM χ hm2 hst).lkF hA).1
  have hl := (MP hM χ hm2 hst).self hAF
  set z₀ : V × V := ∑ a ∈ A, (1 : ℝ) • VIII11M.rv χ m false a with hz₀
  have hu := (MP hM χ hm2 hst).uni hl (fun i => if i ∈ A then 1 else 0) (fun _ => 0) (fun i => by split_ifs <;> norm_num) (fun _ => le_rfl) (fun i hi => ite_eq_right hi) (fun _ _ => rfl) z₀ (by
    rw [Finset.sum_eq_zero (s := A) (f := fun b => (0 : ℝ) • (MP hM χ hm2 hst).r2 b) fun b _ => zero_smul _ _, add_zero, hz₀]
    exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]; rfl)
  have u1 : psiV χ st m z₀ = fun i => if i ∈ A then 1 else 0 := hu.1
  have u2 : phiV χ st m z₀ = fun _ => 0 := hu.2
  have hpos : ∀ a ∈ A, 0 < psiV χ st m z₀ a := fun a ha => by rw [u1]; simp [ha]
  have hoff : ¬ OnMir cs z₀ := off_int hM χ hm2 hst hl.1 hpos
  have hat : (MP hM χ hm2 hst).At z₀ A A := ⟨hl, fun i hi => by rw [hu.1]; exact ite_eq_right hi, fun i _ => by rw [hu.2]⟩
  have hst0 : z₀ ∈ Stc χ st m A := by rw [Stc_eq hM χ hm2 hst]; exact ⟨A, hat⟩
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ Stc χ st m A := by
    filter_upwards [PM.near (P := MP hM χ hm2 hst) (fun i => ((flat2 hM χ hm2 hst).2.1 i).1) (fun i => ((flat2 hM χ hm2 hst).2.1 i).2) z₀] with z hz
    obtain ⟨A₁, B₁, h1⟩ := (MP hM χ hm2 hst).at_ex z
    have h2 := hz A₁ B₁ h1
    have h3 : A ⊆ A₁ := fun a ha => by by_contra h; exact (hpos a ha).ne' (h2.2.1 a h)
    have h4 : A = A₁ := Finset.eq_of_subset_of_card_le h3 (by rw [(MP hM χ hm2 hst).cd hAF, (MP hM χ hm2 hst).cd ((MP hM χ hm2 hst).lkF h1.1).1])
    rw [Stc_eq hM χ hm2 hst, h4]; exact ⟨B₁, h1⟩
  obtain ⟨D, hD, hDA⟩ := lab_ex hM χ hm2 hst hst0
  obtain ⟨c, h1, h2, h3⟩ := ch_exD hM χ hm2 hst hoff hD (by rw [hDA]; exact hst0)
  obtain ⟨e₀, he₀⟩ := TT_surj (Φ := Φ) hoff
  obtain ⟨G, g1, g2⟩ := h3 Φ hP e₀ he₀
  obtain ⟨H, k1, k2, k3⟩ := frame_symm χ g1
  have hTe : Tendsto (TT Φ 1) (𝓝 e₀) (𝓝 z₀) := by rw [← he₀]; exact hTc.continuousAt
  have hsl : ∀ᶠ e' in 𝓝 e₀, (∃ y, H (vc cs e'.1) = rc y) → TT Φ 1 (ex q e') = ze χ m (TT Φ 1 e') := by
    filter_upwards [g2, hTe.eventually hnear, hTe.eventually (c.open_source.mem_nhds h1.src)] with e' j1 j2 j3 ⟨y, hy⟩
    rw [k2, ← j1] at hy
    refine rot_slice χ hM hm2 hst hP hAF e' (fun i hi => ?_) (phi_zero χ hM hm2 hst j2 fun a ha => ?_)
    · obtain ⟨A₁, h5, h6⟩ := j2
      exact ((flat2 hM χ hm2 hst).2.2.1 A A₁ h5 _ h6).1 i hi
    · rw [← hDA] at ha
      obtain ⟨i, rfl⟩ := vs_mem ha
      have := congrFun hy i
      rw [h2 _ j3 (by rw [hDA]; exact j2) i, hDA] at this
      rw [this]; exact Complex.ofReal_im _
  have hx : H (vc cs e₀.1) = rc fun _ => 1 := by
    rw [k2, ← g2.self_of_nhds, he₀]
    funext i
    have hDi : D i ∈ A := by rw [← hDA]; exact mem_vs D i
    rw [h2 _ h1.src (by rw [hDA]; exact hst0) i, hDA, QU_eq hM χ hm2 hst, PM.QA, PM.im_eq hat, hu.1, hu.2]
    simp [hDi, rc]
  have hsd := seed_w c1 c2 k1 (by have : (H : (B → ℂ) → B → ℂ) = G := funext k2; rw [this]; exact frame_an g1) (by rw [k2]; exact k3) hx hsl (dat e₀ (hsl.self_of_nhds ⟨_, hx⟩))
  exact ident c1 c2 dat hsd e

include hM hst hm2 hP in
/-- **THE COMPLEX CONJUGATION**: if `Φ` carries the chamber into the chamber, `Φ(conj e) = conj Φ(e)` on `V_ℂ^reg`; here `h0` gives one real point near which `Φ` is real -/
theorem cj_comm {e₀ : Reg cs} (h0 : ∀ᶠ e in 𝓝 e₀, cjR e = e → cjL B (TT Φ 1 e) = TT Φ 1 e) (h00 : e₀.1.2 = 0) (e : Reg cs) : TT Φ 1 e = cjL B (TT Φ 1 (cjR e)) := by
  classical
  have hm : 1 ≤ m := by omega
  have hTc := (TT_emb (cs := cs) Φ 1).continuous
  have c2 : Continuous fun e => cjL B (TT Φ 1 (cjR e)) := cjL_cont.comp (hTc.comp cjR_cont)
  have dat : ∀ e, TT Φ 1 e = cjL B (TT Φ 1 (cjR e)) → ∃ (c : OpenPartialHomeomorph (V × V) (B → ℂ)) (G₁ G₂ : (B → ℂ) → B → ℂ), TT Φ 1 e ∈ c.source ∧ AnalyticAt ℂ G₁ (vc cs e.1) ∧ AnalyticAt ℂ G₂ (vc cs e.1) ∧
      (∀ᶠ e' in 𝓝 e, c (TT Φ 1 e') = G₁ (vc cs e'.1)) ∧ ∀ᶠ e' in 𝓝 e, c (cjL B (TT Φ 1 (cjR e'))) = G₂ (vc cs e'.1) := fun e he => by
    obtain ⟨c, h1, h2⟩ := ch_ex hM χ hm2 hst (TT_off Φ e)
    obtain ⟨G, g1, g2⟩ := h2 Φ hP _ rfl
    obtain ⟨c', h1', h2'⟩ := ch_ex hM χ hm2 hst (TT_off Φ (cjR e))
    obtain ⟨G', g1', g2'⟩ := h2' Φ hP _ rfl
    obtain ⟨T, hT⟩ := h1.dn
    obtain ⟨S, hS⟩ := h1'.up
    let nb : Finset Cl → Cl → Cl := fun A a₁ => if h : ∃ a ∈ A, S1 a = a₁ then h.choose else a₁
    let L : Fs χ st m → B → B → ℂ := fun p i j => ∑ a₁ ∈ img S1 p.1, (T (img S1 p.1) i a₁ : ℂ) * (S p.1 (nb p.1 a₁) j : ℂ)
    let f : Fs χ st m → (B → ℂ) → B → ℂ := fun p v i => ∑ j, L p i j * (starRingEnd ℂ) (G' (CLBOUND.CJ B v) j)
    have hc := h1.src
    have hs' : ∀ᶠ e' in 𝓝 e, TT Φ 1 (cjR e') ∈ c'.source := (hTc.comp cjR_cont).continuousAt.eventually (c'.open_source.mem_nhds h1'.src)
    have hs : ∀ᶠ e' in 𝓝 e, cjL B (TT Φ 1 (cjR e')) ∈ c.source := c2.continuousAt.eventually (c.open_source.mem_nhds (by show cjL B (TT Φ 1 (cjR e)) ∈ c.source; rw [← he]; exact h1.src))
    have hf : ∀ p, AnalyticAt ℂ (f p) (vc cs e.1) := fun p => AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (conj_an (f := fun v => G' v j) (by
      rw [← cjR_vc]; exact analyticAt_pi_iff.1 (frame_an g1') j))
    obtain ⟨k, hk⟩ := glr (cs := cs) (F := fun e' => cjL B (TT Φ 1 (cjR e'))) c2 (c := c) (by show cjL B (TT Φ 1 (cjR e)) ∈ _; rw [← he]; exact h1.src) hf (by
      filter_upwards [hs, hs', (cjR_cont (cs := cs)).continuousAt.eventually g2'] with e' j1 j2 j3
      obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst (TT Φ 1 (cjR e'))
      obtain ⟨j4, j5⟩ := (flat5 hM χ hm2 hst).2.2.2 _ A hA
      refine ⟨⟨A, (mem_Fs hM χ hm hst).2 (stc_fac hM χ hm2 hst hA)⟩, funext fun i => ?_⟩
      rw [hT _ j1 _ j4 i]
      show _ = ∑ j, (∑ a₁ ∈ img S1 A, (T (img S1 A) i a₁ : ℂ) * (S A (nb A a₁) j : ℂ)) * (starRingEnd ℂ) (G' (CLBOUND.CJ B (vc cs e'.1)) j)
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
      have h3 : ∃ a ∈ A, S1 a = a₁ := by rw [img_eq] at ha₁; exact Finset.mem_image.1 ha₁
      have h4 : nb A a₁ = h3.choose := dite_eq_left h3
      obtain ⟨q1, q2⟩ := h3.choose_spec
      rw [h4]
      conv_lhs => rw [← q2]
      rw [j5 _ q1, hS _ j2 A hA _ q1, map_sum, q2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal, j3, cjR_vc, mul_assoc])
    refine ⟨c, G, fun v i => f (k i) v i, h1.src, frame_an g1, AnalyticAt.pi fun i => analyticAt_pi_iff.1 (hf (k i)) i, g2, hk.mono fun e' h => funext fun i => h i⟩
  have hR : ∀ e : Reg cs, e.1.2 = 0 → cjR e = e := fun e he => Subtype.ext (vc_inj cs (by
    rw [cjR_vc]; funext i
    show (starRingEnd ℂ) (vc cs e.1 i) = vc cs e.1 i
    rw [show vc cs e.1 = rc e.1.1 by funext i; unfold vc cx rc; rw [he]; simp]
    exact Complex.conj_ofReal _))
  have h3 : ∀ᶠ e in 𝓝 e₀, e.1.2 = 0 → TT Φ 1 e = cjL B (TT Φ 1 (cjR e)) := h0.mono fun e h he => by rw [hR e he, h (hR e he)]
  exact ident hTc c2 dat (seed hTc c2 h00 h3 (dat e₀ (h3.self_of_nhds h00))) e

end Sym

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open _root_.EXTENDM hiding FCh.dil Good.smul QL_lin UNIT_EXTENDM aff_tr aff_ze ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex good_ne good_psi lab_ex loc_hom phi_zero ray_good rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP

open _root_.CLHALF hiding Good

open FUSSPL CONFN

open _root_.VIII11M hiding GK_one G_inv K_inv K_row lab_ex p114 sign_law tb_basis transp two_h

open K1.VIII11M

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open K1.FLATCHARTS

open _root_.HOMEON hiding at_W cm off_iff psi_W symW

open K1.HOMEON

open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac

open K1.ENDN

open _root_.CLMAXI (rv_emb ev_iff)

section Gd

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs)

variable {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ)

include hM hst hm2 hP in
theorem ze_pow (n : ℤ) (e : Reg cs) : TT Φ 1 (ex ((n : ℂ) * (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)) e) = ROTCM.rotL B (n * (Real.pi / ((m : ℝ) * χ.order + 2))) (TT Φ 1 e) := by
  have hz := ze_comm χ hM hm2 hst hP
  set q : ℂ := ((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I with hq
  set θ := Real.pi / ((m : ℝ) * χ.order + 2) with hθ
  have hz' : ∀ e, TT Φ 1 (ex q e) = ROTCM.rotL B θ (TT Φ 1 e) := hz
  induction n using Int.induction_on generalizing e with
  | zero => simp only [Int.cast_zero, zero_mul, ex_zero, rotL_zero]
  | succ n ih =>
    have h1 : (((n : ℤ) + 1 : ℤ) : ℂ) * q = q + ((n : ℤ) : ℂ) * q := by push_cast; ring
    have h2 : (((n : ℤ) + 1 : ℤ) : ℝ) * θ = θ + ((n : ℤ) : ℝ) * θ := by push_cast; ring
    rw [h1, ex_add, hz', ih, h2, ROTCM.rotL_add]
  | pred n ih =>
    have h1 : ((-(n : ℤ) : ℤ) : ℂ) * q = q + ((-(n : ℤ) - 1 : ℤ) : ℂ) * q := by push_cast; ring
    have h2 : ((-(n : ℤ) - 1 : ℤ) : ℝ) * θ = -θ + ((-(n : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
    have h3 := ih e
    rw [h1, ex_add, hz'] at h3
    rw [h2, ROTCM.rotL_add, ← h3, ← ROTCM.rotL_add, neg_add_cancel, rotL_zero]

include hM hst hm2 hP in
/-- **the germs at every ray of the first family** -/
theorem ray_good (hG : Germ cs Φ) {v : Cl} (hv : v ∈ Vtx χ st m) {x : ℝ} (hx : 0 < x) : Good Φ (x • VIII11M.rv χ m false v) := by
  obtain ⟨a, g, -, rfl⟩ := hv
  have h0 : Good Φ (TWM.fundW M a.2, 0) := by
    obtain ⟨T, h1, h2⟩ := hG a.2
    refine ⟨(tv cs).toOpenPartialHomeomorph.trans T, ?_, fun e he => ?_⟩
    · exact ⟨trivial, h1⟩
    · have h3 : tv cs (TT Φ 1 e) = (Φ e).1 := by
        rw [TT_eq, rm_val]
        have : ∀ z : V × V, FUSSRAY.wL cs (1 : W) z = z := fun z => by
          rw [← wLH_apply]; show (tv cs).symm ((1 : W) • tv cs z) = z; rw [one_smul, Homeomorph.symm_apply_apply]
        rw [this]; exact (toVC cs).apply_symm_apply _
      simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter, Homeomorph.toOpenPartialHomeomorph_apply, Set.mem_preimage] at he
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, Homeomorph.toOpenPartialHomeomorph_apply]
      rw [h3] at he ⊢
      exact h2 e he
  have h1 : Good Φ (FUSSRAY.wL cs (g * Fw χ a.1) (TWM.fundW M a.2, 0)) := by
    rw [← wLH_apply]
    exact h0.tr (wLH cs _) (Homeomorph.smul (g * Fw χ a.1)) (fun e => (g * Fw χ a.1) • e) (MulAction.surjective _) (fun _ => rfl) fun e => by rw [TT_W χ hP, wLH_apply]
  have h2 := h1.tr (roH B (((m : ℤ) * a.1 : ℤ) * (Real.pi / ((m : ℝ) * χ.order + 2)))) (mvH cs ((((m : ℤ) * a.1 : ℤ) : ℂ) * (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I))) (ex _) (ex_surj _) (fun _ => rfl) fun e => ze_pow hM χ hm2 hst hP _ e
  have h3 := h2.tr (Homeomorph.smulOfNeZero x hx.ne') (mvH cs ((Real.log x / ka χ m : ℝ) : ℂ)) (ex _) (ex_surj _) (fun _ => rfl) fun e => by
    rw [dil χ hM hm2 hst hP, mul_div_cancel₀ _ (ka_pos χ m).ne', Real.exp_log hx]; rfl
  have h4 : VIII11M.rv χ m false (cl χ st m a (ρ cs g (lv χ a))) = ROTCM.rotL B (((m : ℤ) * a.1 : ℤ) * (Real.pi / ((m : ℝ) * χ.order + 2))) (FUSSRAY.wL cs (g * Fw χ a.1) (TWM.fundW M a.2, 0)) := by
    rw [((p114 χ hM hm2 hst).2.2.2.2.1 a _).1]
    have h5 : ((ρ cs g (lv χ a), 0) : V × V) = FUSSRAY.wL cs (g * Fw χ a.1) (TWM.fundW M a.2, 0) := by
      refine Prod.ext ?_ ?_
      · show ρ cs g (ρ cs (Fw χ a.1) (TWM.fundW M a.2)) = ρ cs (g * Fw χ a.1) (TWM.fundW M a.2)
        rw [F16.Glue.geometricRepresentation_mul_apply]
      · show (0 : V) = ρ cs (g * Fw χ a.1) 0
        rw [map_zero]
    rw [h5]
    congr 2
    push_cast; ring
  rw [h4]; exact h3

end Gd

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open _root_.EXTENDM hiding FCh.dil Good.smul QL_lin UNIT_EXTENDM aff_tr aff_ze ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex good_ne good_psi lab_ex loc_hom phi_zero ray_good rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP

open _root_.CLHALF hiding Good

open FUSSPL CONFN

open _root_.VIII11M hiding GK_one G_inv K_inv K_row lab_ex p114 sign_law tb_basis transp two_h

open K1.VIII11M

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open K1.FLATCHARTS

open _root_.HOMEON hiding at_W cm off_iff psi_W symW

open K1.HOMEON

open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac

open K1.ENDN

open _root_.CLMAXI (rv_emb ev_iff)

open _root_.CLSOL (prodF prodF_ne prodF_deriv NoMirror)

section Sh

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable {χ : Bicolouring cs} {m : ℕ} {Φ : Reg cs ≃ₜ Reg cs}

variable (hM : F16.IsIrreducible M) (χ) (hm2 : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable (hP : IsPerReg cs χ st m Φ)

include hM hst hm2 hP in
/-- **the translations are holomorphic**, and in frames they are affine -/
theorem sh_an {v : Cl} {y : ℝ} {e : Reg cs} (h0 : 0 < psiV χ st m (TT Φ 1 e) v) (hy : 0 < psiV χ st m (TT Φ 1 e) v + y) :
    ∃ e₁, TT Φ 1 e₁ = TT Φ 1 e + y • VIII11M.rv χ m false v ∧ AnalyticAt ℂ (sh Φ χ m v y) (vc cs e.1) ∧ ∃ (G₁ G₂ : (B → ℂ) → B → ℂ) (L : Matrix B B ℂ) (b : B → ℂ), IsFramem cs χ m G₁ (vc cs e₁.1) ∧ IsFramem cs χ m G₂ (vc cs e.1) ∧
      ∀ᶠ w in 𝓝 (vc cs e.1), G₁ (sh Φ χ m v y w) = L.mulVec (G₂ w) + b := by
  let σ : V × V → V × V := fun z => z + y • VIII11M.rv χ m false v
  have hσ : Continuous σ := continuous_id.add continuous_const
  have hoff : ¬ OnMir cs (σ (TT Φ 1 e)) := fun h => TT_off Φ e ((tr_mir hM χ hm2 hst h0 hy).1 h)
  obtain ⟨e₁, he₁⟩ := TT_surj (Φ := Φ) hoff
  obtain ⟨c₁, h1, h2⟩ := ch_ex hM χ hm2 hst hoff
  obtain ⟨G₁, g1, g2⟩ := h2 Φ hP e₁ he₁
  obtain ⟨c₂, h1', h2'⟩ := ch_ex hM χ hm2 hst (TT_off Φ e)
  obtain ⟨G₂, g1', g2'⟩ := h2' Φ hP e rfl
  obtain ⟨L, b, hL⟩ := aff_ch χ hσ (aff_tr hM χ hm2 hst h0 hy) h1 h1' (frame_an g1') g2'
  obtain ⟨H, k1, k2, k3⟩ := frame_symm χ g1
  have hTe := TT_emb (cs := cs) Φ 1
  have n1 : ∀ᶠ z in 𝓝 (σ (TT Φ 1 e)), ∃ e' : Reg cs, TT Φ 1 e' = z ∧ c₁ (TT Φ 1 e') = G₁ (vc cs e'.1) ∧ vc cs e'.1 ∈ H.source := by
    rw [← he₁]
    filter_upwards [hTe.isOpenMap.image_mem_nhds (g2.and ((rv_emb (cs := cs)).continuous.continuousAt.eventually (H.open_source.mem_nhds k1)))] with z ⟨e', h, hz⟩ using ⟨e', hz, h⟩
  have n2 : ∀ᶠ e' in 𝓝 e, G₁ (sh Φ χ m v y (vc cs e'.1)) = L.mulVec (G₂ (vc cs e'.1)) + b ∧ sh Φ χ m v y (vc cs e'.1) ∈ H.source := by
    filter_upwards [hL, (hσ.comp hTe.continuous).continuousAt.eventually n1] with e' j1 ⟨e₂, j2, j3, j4⟩
    have j5 : sh Φ χ m v y (vc cs e'.1) = vc cs e₂.1 := sh_val j2
    rw [j5]
    exact ⟨by rw [← j3, j2]; exact j1, j4⟩
  have n3 : ∀ᶠ w in 𝓝 (vc cs e.1), G₁ (sh Φ χ m v y w) = L.mulVec (G₂ w) + b ∧ sh Φ χ m v y w ∈ H.source := (ev_iff (p := fun w => G₁ (sh Φ χ m v y w) = L.mulVec (G₂ w) + b ∧ sh Φ χ m v y w ∈ H.source)).1 n2
  refine ⟨e₁, he₁, ?_, G₁, G₂, L, b, g1, g1', n3.mono fun w h => h.1⟩
  have hval : L.mulVec (G₂ (vc cs e.1)) + b = G₁ (vc cs e₁.1) := by rw [← n3.self_of_nhds.1, sh_val he₁]
  have h3 : AnalyticAt ℂ (fun w => H.symm (L.mulVec (G₂ w) + b)) (vc cs e.1) := by
    refine AnalyticAt.comp (g := H.symm) (by show AnalyticAt ℂ H.symm (L.mulVec (G₂ (vc cs e.1)) + b); rw [hval]; exact k3) ?_
    refine AnalyticAt.add ?_ analyticAt_const
    exact AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.1 (frame_an g1') j)
  refine h3.congr ?_
  filter_upwards [n3] with w ⟨j1, j2⟩
  rw [← j1, ← k2, H.left_inv j2]

include hM hst hm2 hP in
/-- the determinant of a translation, near a regular point -/
theorem sh_det {v : Cl} {y : ℝ} {e : Reg cs} (h0 : 0 < psiV χ st m (TT Φ 1 e) v) (hy : 0 < psiV χ st m (TT Φ 1 e) v + y) :
    (∃ c : ℂ, ∀ᶠ w in 𝓝 (vc cs e.1), (fderiv ℂ (sh Φ χ m v y) w).det * prodF cs (sh Φ χ m v y w) ^ m = c * prodF cs w ^ m) ∧ (fderiv ℂ (sh Φ χ m v y) (vc cs e.1)).det ≠ 0 ∧ sh Φ χ m v y (vc cs e.1) ∈ Rr (al cs) := by
  obtain ⟨e₁, he₁, han, G₁, G₂, L, b, g1, g2, h1⟩ := sh_an χ hM hm2 hst hP h0 hy
  have hv := sh_val (χ := χ) he₁
  refine ⟨?_, ?_, by rw [hv]; exact reg_Rr.2 ⟨e₁, rfl⟩⟩
  · obtain ⟨c₁, k1, k2⟩ := frame_det χ g1
    obtain ⟨c₂, k3, k4⟩ := frame_det χ g2
    have hc : ContinuousAt (sh Φ χ m v y) (vc cs e.1) := han.continuousAt
    refine ⟨L.det * c₂ / c₁, ?_⟩
    have k5 : ∀ᶠ w in 𝓝 (vc cs e.1), (fderiv ℂ G₁ (sh Φ χ m v y w)).det = c₁ * prodF cs (sh Φ χ m v y w) ^ m ∧ AnalyticAt ℂ G₁ (sh Φ χ m v y w) := by
      have : ∀ᶠ w in 𝓝 (sh Φ χ m v y (vc cs e.1)), (fderiv ℂ G₁ w).det = c₁ * prodF cs w ^ m ∧ AnalyticAt ℂ G₁ w := by rw [hv]; exact k2.and (frame_an g1).eventually_analyticAt
      exact hc.eventually this
    filter_upwards [k4, k5, eventually_eventually_nhds.2 h1, han.eventually_analyticAt, (frame_an g2).eventually_analyticAt] with w j1 ⟨j2, j3⟩ j4 j5 j6
    have a1 : fderiv ℂ (fun w => G₁ (sh Φ χ m v y w)) w = (fderiv ℂ G₁ (sh Φ χ m v y w)).comp (fderiv ℂ (sh Φ χ m v y) w) := fderiv_comp w j3.differentiableAt j5.differentiableAt
    have a2 : HasFDerivAt (fun w => L.mulVec (G₂ w) + b) ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)).comp (fderiv ℂ G₂ w)) w :=
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)).hasFDerivAt.comp w j6.differentiableAt.hasFDerivAt).add_const b
    have a3 : fderiv ℂ (fun w => G₁ (sh Φ χ m v y w)) w = fderiv ℂ (fun w => L.mulVec (G₂ w) + b) w := Filter.EventuallyEq.fderiv_eq j4
    rw [a1, a2.fderiv] at a3
    have a4 := congrArg ContinuousLinearMap.det a3
    have a5 : ∀ A C : (B → ℂ) →L[ℂ] (B → ℂ), (A.comp C).det = A.det * C.det := fun A C => LinearMap.det_comp _ _
    have a6 : (LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)).det = L.det := by
      show LinearMap.det (Matrix.mulVecLin L) = _
      rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
    rw [a5, a5, a6, j1, j2] at a4
    field_simp
    linear_combination a4
  · have h2 : 0 < psiV χ st m (TT Φ 1 e₁) v := by rw [he₁, (tr_psi hM χ hm2 hst h0 hy).1]; simpa using hy
    have h3 : 0 < psiV χ st m (TT Φ 1 e₁) v + -y := by rw [he₁, (tr_psi hM χ hm2 hst h0 hy).1]; simpa using h0
    obtain ⟨e₂, he₂, han', -⟩ := sh_an χ hM hm2 hst hP h2 h3
    have h4 : ∀ᶠ w in 𝓝 (vc cs e.1), sh Φ χ m v (-y) (sh Φ χ m v y w) = w := by
      refine (ev_iff (p := fun w => sh Φ χ m v (-y) (sh Φ χ m v y w) = w)).1 ?_
      have hc := ((flat2 hM χ hm2 hst).2.1 v).1.comp (TT_emb (cs := cs) Φ 1).continuous
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h0), (hc.add continuous_const).continuousAt.eventually (lt_mem_nhds hy)] with e' j1 j2
      have hoff : ¬ OnMir cs (TT Φ 1 e' + y • VIII11M.rv χ m false v) := fun h => TT_off Φ e' ((tr_mir hM χ hm2 hst j1 j2).1 h)
      obtain ⟨e₃, h5⟩ := TT_surj (Φ := Φ) hoff
      show sh Φ χ m v (-y) (sh Φ χ m v y (vc cs e'.1)) = vc cs e'.1
      rw [sh_val h5]
      exact sh_val (by rw [h5, tr_back])
    have h5 : HasFDerivAt (fun w => sh Φ χ m v (-y) (sh Φ χ m v y w)) ((fderiv ℂ (sh Φ χ m v (-y)) (sh Φ χ m v y (vc cs e.1))).comp (fderiv ℂ (sh Φ χ m v y) (vc cs e.1))) (vc cs e.1) :=
      HasFDerivAt.comp (g := sh Φ χ m v (-y)) (f := sh Φ χ m v y) (vc cs e.1) (by rw [hv]; exact han'.differentiableAt.hasFDerivAt) han.differentiableAt.hasFDerivAt
    have h6 : HasFDerivAt (fun w : B → ℂ => w) ((fderiv ℂ (sh Φ χ m v (-y)) (sh Φ χ m v y (vc cs e.1))).comp (fderiv ℂ (sh Φ χ m v y) (vc cs e.1))) (vc cs e.1) := h5.congr_of_eventuallyEq (h4.mono fun w h => h.symm)
    have h7 := h6.unique (hasFDerivAt_id _)
    intro h8
    have h9 := congrArg ContinuousLinearMap.det h7
    rw [show ∀ A C : (B → ℂ) →L[ℂ] (B → ℂ), (A.comp C).det = A.det * C.det from fun A C => LinearMap.det_comp _ _, h8, mul_zero] at h9
    have h10 : (ContinuousLinearMap.id ℂ (B → ℂ)).det = 1 := LinearMap.det_id
    rw [h10] at h9
    exact zero_ne_one h9

end Sh

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open _root_.EXTENDM hiding FCh.dil Good.smul QL_lin UNIT_EXTENDM aff_tr aff_ze ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex good_ne good_psi lab_ex loc_hom phi_zero ray_good rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP

open _root_.CLHALF hiding Good

open FUSSPL CONFN

open _root_.VIII11M hiding GK_one G_inv K_inv K_row lab_ex p114 sign_law tb_basis transp two_h

open K1.VIII11M

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open K1.FLATCHARTS

open _root_.HOMEON hiding at_W cm off_iff psi_W symW

open K1.HOMEON

open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac

open K1.ENDN

open _root_.CLMAXI (rv_emb ev_iff)

open _root_.CLSOL (prodF prodF_ne prodF_deriv NoMirror)

section Ct

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ)

include hM hst hm2 hP in
/-- **the Cauchy continuation of the germs** from `b = z₀ + X r` to `z₀`, `r = ρ_1(v)`: near `c₀ = T(b)` the map `T(z) ↦ Φ⁻¹(z - X r)` is holomorphic, mirrors included -/
theorem cont_g {v : Cl} {X : ℝ} (hX : 0 ≤ X) {T : OpenPartialHomeomorph (V × V) (B → ℂ)} (hT : ∀ e : Reg cs, TT Φ 1 e ∈ T.source → T (TT Φ 1 e) = vc cs e.1) {b : V × V} (hb : b ∈ T.source) (hv : X < psiV χ st m b v) :
    ∃ N g, IsOpen N ∧ T b ∈ N ∧ N ⊆ T.target ∧ (∀ o ∈ N, X < psiV χ st m (T.symm o) v) ∧ ContDiffOn ℂ 1 g N ∧ ∀ o ∈ N ∩ Rr (al cs), g o = pv Φ (T.symm o + (-X) • VIII11M.rv χ m false v) := by
  set r := VIII11M.rv χ m false v with hr
  have hψ := ((flat2 hM χ hm2 hst).2.1 v).1
  let O : Set (B → ℂ) := T.target ∩ T.symm ⁻¹' {z | X < psiV χ st m z v}
  have hO : IsOpen O := T.symm.isOpen_inter_preimage (isOpen_lt continuous_const hψ)
  have hcO : T b ∈ O := ⟨T.map_source hb, by show X < psiV χ st m (T.symm (T b)) v; rw [T.left_inv hb]; exact hv⟩
  have reg : ∀ o ∈ O ∩ Rr (al cs), ∃ e : Reg cs, TT Φ 1 e = T.symm o ∧ o = vc cs e.1 := fun o ho => by
    obtain ⟨e, h1, h2⟩ := germ_reg hM χ hT (T.map_target ho.1.1) (by rw [T.right_inv ho.1.1]; exact ho.2)
    exact ⟨e, h1, by rw [← h2, T.right_inv ho.1.1]⟩
  have pos : ∀ o ∈ O, ∀ y ≤ X, 0 < psiV χ st m (T.symm o) v ∧ 0 < psiV χ st m (T.symm o) v + -y := fun o ho y hy => by
    have h1 : X < psiV χ st m (T.symm o) v := ho.2
    exact ⟨hX.trans_lt h1, by linarith⟩
  have sub : ∀ o ∈ O ∩ Rr (al cs), ∀ y ≤ X, ∃ e₁ : Reg cs, TT Φ 1 e₁ = T.symm o + (-y) • r := fun o ho y hy => by
    obtain ⟨e, h1, -⟩ := reg o ho
    obtain ⟨p1, p2⟩ := pos o ho.1 y hy
    refine TT_surj fun h => TT_off Φ e ?_
    rw [h1]; exact (tr_mir hM χ hm2 hst p1 p2).1 h
  obtain ⟨e₀, -⟩ := ch_ne hM χ
  have hd : vc cs e₀.1 ∈ Rr (al cs) := reg_Rr.2 ⟨e₀, rfl⟩
  have cT : ∀ o ∈ T.target, ContinuousAt T.symm o := fun o ho => T.continuousAt_symm ho
  let S : Set (ℝ × (B → ℂ)) := (Set.univ ×ˢ T.target) ∩ (fun p : ℝ × (B → ℂ) => T.symm p.2 + (-p.1) • r) ⁻¹' T.source
  have cS : ContinuousOn (fun p : ℝ × (B → ℂ) => T.symm p.2 + (-p.1) • r) (Set.univ ×ˢ T.target) := fun p hp =>
    ContinuousAt.continuousWithinAt (((cT p.2 hp.2).comp continuousAt_snd).add ((continuous_fst.neg.smul continuous_const).continuousAt))
  suffices hE : ∃ N g, IsOpen N ∧ T b ∈ N ∧ N ⊆ O ∧ ContDiffOn ℂ 1 g N ∧ ∀ o ∈ N ∩ Rr (al cs), g o = pv Φ (T.symm o + (-X) • r) by
    obtain ⟨N, g, n1, n2, n3, n4, n5⟩ := hE
    exact ⟨N, g, n1, n2, fun o ho => (n3 ho).1, fun o ho => (n3 ho).2, n4, n5⟩
  refine engine (al cs) hd hO hcO hX (D := fun y o => pv Φ (T.symm o + (-y) • r)) ?_ ?_ ?_ (φ := fun t o => T (T.symm o + (-t) • r)) (S := S) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y, o⟩ ⟨hy, ho⟩
    obtain ⟨e₁, he₁⟩ := sub o ho y hy.2
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (g := pv Φ) (f := fun p : ℝ × (B → ℂ) => T.symm p.2 + (-p.1) • r) ?_ ?_
    · show ContinuousAt (pv Φ) (T.symm o + (-y) • r)
      rw [← he₁]; exact pv_cont Φ e₁
    · exact (cS (y, o) ⟨trivial, ho.1.1⟩).continuousAt ((isOpen_univ.prod T.open_target).mem_nhds ⟨trivial, ho.1.1⟩)
  · intro y hy o ho
    obtain ⟨e, h1, rfl⟩ := reg o ho
    obtain ⟨p1, p2⟩ := pos _ ho.1 y hy.2
    rw [← h1] at p1 p2
    obtain ⟨-, -, han, -⟩ := sh_an χ hM hm2 hst hP p1 p2
    refine ContDiffAt.contDiffWithinAt ?_
    refine (han.contDiffAt (n := 1)).congr_of_eventuallyEq ?_
    filter_upwards [(hO.inter (Rr_open (al cs))).mem_nhds ho] with w hw
    obtain ⟨e', h2, rfl⟩ := reg w hw
    show pv Φ (T.symm (vc cs e'.1) + (-y) • r) = pv Φ (tp Φ (vc cs e'.1) + (-y) • r)
    rw [tp_vc, h2]
  · intro o ho
    obtain ⟨e, h1, h2⟩ := reg o ho
    show pv Φ (T.symm o + (-0 : ℝ) • r) = o
    have h3 : T.symm o + (-0 : ℝ) • r = TT Φ 1 e := by rw [h1, neg_zero]; ext <;> simp
    rw [h3, pv_TT, ← h2]
  · exact cS.isOpen_inter_preimage (isOpen_univ.prod T.open_target) T.open_source
  · intro o ho
    refine ⟨⟨trivial, ho.1⟩, ?_⟩
    show T.symm o + (-0 : ℝ) • r ∈ T.source
    have h3 : T.symm o + (-0 : ℝ) • r = T.symm o := by rw [neg_zero]; ext <;> simp
    rw [h3]; exact T.map_target ho.1
  · intro p hp
    exact ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := T) (f := fun p : ℝ × (B → ℂ) => T.symm p.2 + (-p.1) • r) (T.continuousAt hp.2) ((cS p hp.1).continuousAt ((isOpen_univ.prod T.open_target).mem_nhds hp.1)))
  · intro o ho
    show T (T.symm o + (-0 : ℝ) • r) = o
    have h3 : T.symm o + (-0 : ℝ) • r = T.symm o := by rw [neg_zero]; ext <;> simp
    rw [h3]; exact T.right_inv ho.1
  · intro y hy t hyt o ho hS hφ
    have hs : T.symm o + (-t) • r ∈ T.source := hS.2
    obtain ⟨e₁, he₁⟩ := sub o ho t (by have := hyt.2; linarith [hy.1])
    have h1 : T (T.symm o + (-t) • r) = vc cs e₁.1 := by rw [← he₁]; exact hT e₁ (by rw [he₁]; exact hs)
    refine ⟨by show T (T.symm o + (-t) • r) ∈ _; rw [h1]; exact reg_Rr.2 ⟨e₁, rfl⟩, ?_⟩
    show pv Φ (T.symm o + (-(y + t)) • r) = pv Φ (T.symm (T (T.symm o + (-t) • r)) + (-y) • r)
    rw [T.left_inv hs]
    congr 1
    have : ∀ a c : V × V, a + (-(y + t)) • c = a + (-t) • c + (-y) • c := fun a c => by ext <;> simp <;> ring
    exact this _ _

end Ct

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open _root_.EXTENDM hiding FCh.dil Good.smul QL_lin UNIT_EXTENDM aff_tr aff_ze ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex good_ne good_psi lab_ex loc_hom phi_zero ray_good rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP

open _root_.CLHALF hiding Good

open FUSSPL CONFN

open _root_.VIII11M hiding GK_one G_inv K_inv K_row lab_ex p114 sign_law tb_basis transp two_h

open K1.VIII11M

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open K1.FLATCHARTS

open _root_.HOMEON hiding at_W cm off_iff psi_W symW

open K1.HOMEON

open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac

open K1.ENDN

open _root_.CLMAXI (rv_emb ev_iff)

open _root_.CLSOL (prodF prodF_ne prodF_deriv NoMirror)

section Dt

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ)

include hM hst hm2 hP in
/-- **the continuation of the good points**: if `z₀ + X r` is good, `r = ρ_1(v)` a ray of the cones at `z₀`, then `z₀` is good -/
theorem cont_good {v : Cl} {X : ℝ} (hX : 0 < X) {z₀ : V × V} (h0 : 0 < psiV χ st m z₀ v) (hG : Good Φ (z₀ + X • VIII11M.rv χ m false v)) : Good Φ z₀ := by
  obtain ⟨T', hb', hT'⟩ := hG
  set r := VIII11M.rv χ m false v with hr
  set b := z₀ + X • r with hbdef
  let T : OpenPartialHomeomorph (V × V) (B → ℂ) := T'.transHomeomorph (vcH cs)
  have hb : b ∈ T.source := hb'
  have hT : ∀ e : Reg cs, TT Φ 1 e ∈ T.source → T (TT Φ 1 e) = vc cs e.1 := fun e he => by
    show vc cs (T' (TT Φ 1 e)) = _; rw [hT' e he]
  obtain ⟨q1, q2⟩ := tr_psi hM χ hm2 hst h0 (y := X) (by linarith)
  have hbv : psiV χ st m b v = psiV χ st m z₀ v + X := by rw [hbdef, q1]; simp
  obtain ⟨N, g, n1, n2, n3, n4, n5, n6⟩ := cont_g hM χ hm2 hst hP hX.le hT hb (by rw [hbv]; linarith)
  have hoffd := off_dense (cs := cs) hM χ
  have fr : ∀ e : Reg cs, TT Φ 1 e + X • r ∈ T.source → T (TT Φ 1 e + X • r) ∈ N → g (T (TT Φ 1 e + X • r)) = vc cs e.1 ∧ T (TT Φ 1 e + X • r) ∈ Rr (al cs) := fun e he hN => by
    have h1 := n4 _ hN
    rw [T.left_inv he] at h1
    have h2 : ¬ OnMir cs (TT Φ 1 e + X • r) := fun h => by
      have h3 := (tr_mir hM χ hm2 hst (z := TT Φ 1 e + X • r) (v := v) (y := -X) (hX.trans h1) (by linarith)).2 h
      rw [tr_back] at h3; exact TT_off Φ e h3
    obtain ⟨e₂, he₂⟩ := TT_surj (Φ := Φ) h2
    have h4 : T (TT Φ 1 e + X • r) ∈ Rr (al cs) := by rw [← he₂, hT e₂ (by rw [he₂]; exact he)]; exact reg_Rr.2 ⟨e₂, rfl⟩
    refine ⟨?_, h4⟩
    rw [n6 _ ⟨hN, h4⟩, T.left_inv he, tr_back, pv_TT]
  have cT : ContinuousAt (fun z : V × V => T (z + X • r)) z₀ := ContinuousAt.comp (g := T) (f := fun z : V × V => z + X • r) (T.continuousAt hb) (continuous_id.add continuous_const).continuousAt
  have hgc : ContDiffAt ℂ 1 g (T b) := n5.contDiffAt (n1.mem_nhds n2)
  have nb : ∀ᶠ z in 𝓝 z₀, z + X • r ∈ T.source ∧ T (z + X • r) ∈ N := by
    refine Filter.Eventually.and ?_ (cT.eventually (n1.mem_nhds n2))
    exact (continuous_id.add continuous_const : Continuous fun z : V × V => z + X • r).continuousAt.eventually (T.open_source.mem_nhds hb)
  have hmir : ∀ u, al cs u (T b) = 0 → al cs u (g (T b)) = 0 := fun u hu => by
    obtain ⟨t, ht⟩ := mirr u
    have hx : t • T' b = T' b := (ht (T' b)).2 hu
    have nebb : (𝓝[{z : V × V | ¬ OnMir cs z}] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hoffd b)
    have neb0 : (𝓝[{z : V × V | ¬ OnMir cs z}] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hoffd z₀)
    have hbt : wLH cs t b = b := by
      have c1 : ContinuousAt (fun z => t • T' z) b := (smulW_cont t).continuousAt.comp (T'.continuousAt hb')
      have c1' : Tendsto (fun z => t • T' z) (𝓝 b) (𝓝 (T' b)) := by have := c1.tendsto; rwa [hx] at this
      have l1 : Tendsto (fun z => T'.symm (t • T' z)) (𝓝[{z : V × V | ¬ OnMir cs z}] b) (𝓝 b) := by
        have h1 : Tendsto T'.symm (𝓝 (T' b)) (𝓝 b) := by have := (T'.continuousAt_symm (T'.map_source hb')).tendsto; rwa [T'.left_inv hb'] at this
        exact (h1.comp c1').mono_left nhdsWithin_le_nhds
      have l2 : Tendsto (wLH cs t) (𝓝[{z : V × V | ¬ OnMir cs z}] b) (𝓝 (wLH cs t b)) := (wLH cs t).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique (l2.congr' ?_) l1
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (T'.open_source.mem_nhds hb'), mem_nhdsWithin_of_mem_nhds (c1'.eventually (T'.open_target.mem_nhds (T'.map_source hb')))] with z h1 h2 h3
      obtain ⟨e, rfl⟩ := TT_surj (Φ := Φ) h1
      rw [hT' e h2] at h3 ⊢
      have h4 : T (T'.symm (t • e.1)) = vc cs (t • e).1 := by show vc cs (T' (T'.symm (t • e.1))) = _; rw [T'.right_inv h3]; rfl
      obtain ⟨e₂, h5, h6⟩ := germ_reg hM χ hT (z := T'.symm (t • e.1)) (T'.map_target h3) (by rw [h4]; exact reg_Rr.2 ⟨_, rfl⟩)
      have h7 : e₂ = t • e := (rv_emb (cs := cs)).injective (h6.symm.trans h4)
      rw [← h5, h7, TT_W χ hP, wLH_apply]
    have hzt : wLH cs t z₀ = z₀ := by
      rw [wLH_apply] at hbt ⊢
      have h1 := (fix_iff' hM χ hm2 hst t b).1 hbt
      refine (fix_iff' hM χ hm2 hst t z₀).2 fun x hx => h1 x ?_
      rw [hbdef, q1, q2]
      rcases hx with h2 | h2
      · by_cases hxv : x = v
        · left; subst hxv; simp only [ite_true]; linarith
        · left; simp only [ite_eq_right hxv, add_zero]; exact h2
      · right; exact h2
    let F : V × V → VC cs := fun z => (vcH cs).symm (g (T (z + X • r)))
    have cF : ContinuousAt F z₀ := (vcH cs).symm.continuous.continuousAt.comp (ContinuousAt.comp (g := g) (f := fun z : V × V => T (z + X • r)) hgc.continuousAt cT)
    have hF : ∀ e : Reg cs, TT Φ 1 e + X • r ∈ T.source → T (TT Φ 1 e + X • r) ∈ N → F (TT Φ 1 e) = e.1 := fun e h1 h2 => by
      show (vcH cs).symm (g (T (TT Φ 1 e + X • r))) = _
      rw [(fr e h1 h2).1]; exact (vcH cs).symm_apply_apply e.1
    have cw : Tendsto (wLH cs t) (𝓝 z₀) (𝓝 z₀) := by have := (wLH cs t).continuous.tendsto z₀; rwa [hzt] at this
    have l1 : Tendsto (fun z => F (wLH cs t z)) (𝓝[{z : V × V | ¬ OnMir cs z}] z₀) (𝓝 (F z₀)) := (cF.tendsto.comp cw).mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun z => t • F z) (𝓝[{z : V × V | ¬ OnMir cs z}] z₀) (𝓝 (t • F z₀)) := ((smulW_cont t).continuousAt.tendsto.comp cF.tendsto).mono_left nhdsWithin_le_nhds
    have h8 : t • F z₀ = F z₀ := by
      refine tendsto_nhds_unique (l2.congr' ?_) l1
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds nb, mem_nhdsWithin_of_mem_nhds (cw.eventually nb)] with z h1 h2 h3
      obtain ⟨e, rfl⟩ := TT_surj (Φ := Φ) h1
      rw [wLH_apply, ← TT_W χ hP] at h3 ⊢
      rw [hF e h2.1 h2.2, hF _ h3.1 h3.2]; rfl
    have h9 := (ht _).1 h8
    have h10 : vc cs (F z₀) = g (T b) := (vcH cs).apply_symm_apply _
    rwa [h10] at h9
  obtain ⟨e₀, -⟩ := ch_ne hM χ
  have hdet : (fderiv ℂ g (T b)).det ≠ 0 := by
    refine det_mir (m := m) n1 n2 n5 (reg_Rr.2 ⟨e₀, rfl⟩) (fun w hw => ?_) hmir
    have hw2 : ∀ w ∈ N ∩ Rr (al cs), ∃ e : Reg cs, TT Φ 1 e = T.symm w ∧ w = vc cs e.1 := fun w hw => by
      obtain ⟨e, h1, h2⟩ := germ_reg hM χ hT (T.map_target (n3 hw.1)) (by rw [T.right_inv (n3 hw.1)]; exact hw.2)
      exact ⟨e, h1, by rw [← h2, T.right_inv (n3 hw.1)]⟩
    have hgs : ∀ w ∈ N ∩ Rr (al cs), g w = sh Φ χ m v (-X) w := fun w hw => by
      obtain ⟨e, h1, h2⟩ := hw2 w hw
      rw [n6 w hw]; unfold sh; rw [← h1]
      conv_rhs => rw [h2, tp_vc]
    obtain ⟨e, h1, h2⟩ := hw2 w hw
    have h3 := n4 w hw.1
    rw [← h1] at h3
    obtain ⟨⟨k, h4⟩, h5, h6⟩ := sh_det χ hM hm2 hst hP (v := v) (y := -X) (e := e) (hX.trans h3) (by linarith)
    have h7 : ∀ᶠ w' in 𝓝 w, g =ᶠ[𝓝 w'] sh Φ χ m v (-X) := by
      have : ∀ᶠ w' in 𝓝 w, g w' = sh Φ χ m v (-X) w' := eventually_of_mem ((n1.inter (Rr_open (al cs))).mem_nhds hw) hgs
      exact eventually_eventually_nhds.2 this
    rw [← h2] at h4 h5 h6
    refine ⟨⟨k, ?_⟩, ?_, ?_⟩
    · filter_upwards [h4, h7] with w' j1 j2
      rw [j2.fderiv_eq, j2.self_of_nhds]; exact j1
    · rw [h7.self_of_nhds.fderiv_eq]; exact h5
    · rw [hgs w hw]; exact h6
  have hs : HasStrictFDerivAt g ((ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero (fderiv ℂ g (T b)) hdet : (B → ℂ) ≃L[ℂ] (B → ℂ)) : (B → ℂ) →L[ℂ] (B → ℂ)) (T b) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hgc.hasStrictFDerivAt one_ne_zero
  let H := hs.toOpenPartialHomeomorph g
  have hHg : ∀ w, H w = g w := fun w => rfl
  have hHs : T b ∈ H.source := hs.mem_toOpenPartialHomeomorph_source
  let τ : (V × V) ≃ₜ (V × V) := Homeomorph.addRight (X • r)
  let T5 := τ.transOpenPartialHomeomorph (T.trans ((H.restrOpen N n1).transHomeomorph (vcH cs).symm))
  have h5s : ∀ z, z ∈ T5.source ↔ z + X • r ∈ T.source ∧ T (z + X • r) ∈ H.source ∧ T (z + X • r) ∈ N := fun z => Iff.rfl
  refine ⟨T5, (h5s z₀).2 ⟨hb, hHs, n2⟩, fun e he => ?_⟩
  obtain ⟨j1, j2, j3⟩ := (h5s _).1 he
  show (vcH cs).symm (g (T (TT Φ 1 e + X • r))) = e.1
  rw [(fr e j1 j3).1]; exact (vcH cs).symm_apply_apply e.1

end Dt

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open _root_.EXTENDM hiding FCh.dil Good.smul QL_lin UNIT_EXTENDM aff_tr aff_ze ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex good_ne good_psi lab_ex loc_hom phi_zero ray_good rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP

open _root_.CLHALF hiding Good

open FUSSPL CONFN

open _root_.VIII11M hiding GK_one G_inv K_inv K_row lab_ex p114 sign_law tb_basis transp two_h

open K1.VIII11M

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open K1.FLATCHARTS

open _root_.HOMEON hiding at_W cm off_iff psi_W symW

open K1.HOMEON

open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac

open K1.ENDN

open _root_.CLMAXI (rv_emb ev_iff)

section As

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ)

include hM hst hm2 hP in
theorem _root_.EXTENDM.Good.smul_k1 {z : V × V} (h : Good Φ z) {x : ℝ} (hx : 0 < x) : Good Φ (x • z) :=
  h.tr (Homeomorph.smulOfNeZero x hx.ne') (mvH cs ((Real.log x / ka χ m : ℝ) : ℂ)) (ex _) (ex_surj _) (fun _ => rfl) fun e => by
    rw [dil χ hM hm2 hst hP, mul_div_cancel₀ _ (ka_pos χ m).ne', Real.exp_log hx]; rfl

include hM hst hm2 hP in
theorem good_psi (hG : Germ cs Φ) {z : V × V} {v : Cl} (hv : 0 < psiV χ st m z v) : Good Φ z := by
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
  have hvA : v ∈ A := by by_contra h1; exact hv.ne' (h.2.1 v h1)
  have hV : v ∈ Vtx χ st m := fcs_vtx χ h.1.1 (Finset.mem_coe.2 hvA)
  have h1 := (ray_good hM χ hm2 hst hP hG hV one_pos).near
  have h2 : Tendsto (fun s : ℝ => (1 : ℝ) • VIII11M.rv χ m false v + s • z) (𝓝[>] 0) (𝓝 ((1 : ℝ) • VIII11M.rv χ m false v)) := by
    have h3 : Continuous fun s : ℝ => (1 : ℝ) • VIII11M.rv χ m false v + s • z := continuous_const.add (continuous_id.smul continuous_const)
    have h4 := h3.tendsto 0
    have h5 : (1 : ℝ) • VIII11M.rv χ m false v + (0 : ℝ) • z = (1 : ℝ) • VIII11M.rv χ m false v := by ext <;> simp
    simp only [h5] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨s, h3, h4⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
  have h4 : 0 < s := h4
  have h5 := h3.smul_k1 hM χ hm2 hst hP (inv_pos.2 h4)
  refine cont_good hM χ hm2 hst hP (inv_pos.2 h4) hv ?_
  have h6 : s⁻¹ • ((1 : ℝ) • VIII11M.rv χ m false v + s • z) = z + s⁻¹ • VIII11M.rv χ m false v := by
    have h7 := h4.ne'
    ext <;> simp <;> field_simp <;> ring
  rwa [h6] at h5

include hM hst hm2 hP in
/-- **every point other than 0 is good** -/
theorem good_ne (hG : Germ cs Φ) {z : V × V} (hz : z ≠ 0) : Good Φ z := by
  by_cases h : ∃ v, 0 < psiV χ st m z v
  · obtain ⟨v, hv⟩ := h; exact good_psi hM χ hm2 hst hP hG hv
  push Not at h
  obtain ⟨A, A', hat⟩ := (MP hM χ hm2 hst).at_ex z
  have h0 : ∀ v, psiV χ st m z v = 0 := fun v => le_antisymm (h v) ((MP hM χ hm2 hst).psi0 z v)
  have h1 : ∃ b ∈ A', 0 < phiV χ st m z b := by
    by_contra h2
    push Not at h2
    refine hz ?_
    have h3 : ∀ b ∈ A', phiV χ st m z b = 0 := fun b hb => le_antisymm (h2 b hb) ((MP hM χ hm2 hst).phi0 z b)
    have h4 := hat.eq
    rw [h4]
    have e1 : ∀ a ∈ A, (MP hM χ hm2 hst).psi z a • (MP hM χ hm2 hst).r1 a = 0 := fun a _ => by
      have : (MP hM χ hm2 hst).psi z a = 0 := h0 a
      rw [this]; ext <;> simp
    have e2 : ∀ b ∈ A', (MP hM χ hm2 hst).phi z b • (MP hM χ hm2 hst).r2 b = 0 := fun b hb => by
      have : (MP hM χ hm2 hst).phi z b = 0 := h3 b hb
      rw [this]; ext <;> simp
    rw [Finset.sum_eq_zero e1, Finset.sum_eq_zero e2, add_zero]
  obtain ⟨b, hb, h2⟩ := h1
  have hl : LK χ st m (A'.image (Rm χ st)) (A.image id) := by rw [Finset.image_id]; exact (lk_RF hM χ hm2 hst hat.1.1 hat.1.2.1).2 hat.1
  obtain ⟨u1, -⟩ := push2 hM χ hm2 hst hat hl (φ := ze χ m) (fun a ha => ze_1 χ (fcs_vtx χ hat.1.1 ha)) (fun a ha => ze_2 hM χ hst (fcs_vtx χ hat.1.2.1 ha))
  have h3 : 0 < psiV χ st m (ze χ m z) (Rm χ st b) := by
    rw [u1, pf_at _ _ _ (fun a ha b hb e => Rm_inj hM χ hst (fcs_vtx χ hat.1.2.1 ha) (fcs_vtx χ hat.1.2.1 hb) e) hb]; exact h2
  have h4 := good_psi hM χ hm2 hst hP hG h3
  have h5 := h4.tr (roH B (((-1 : ℤ) : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)))) (mvH cs (((-1 : ℤ) : ℂ) * (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I))) (ex _) (ex_surj _) (fun _ => rfl) fun e => ze_pow hM χ hm2 hst hP _ e
  have h6 : roH B (((-1 : ℤ) : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2))) (ze χ m z) = z := by
    show ROTCM.rotL B _ (ROTCM.rotL B _ z) = z
    rw [← ROTCM.rotL_add]
    have : ((-1 : ℤ) : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)) + Real.pi / ((m : ℝ) * χ.order + 2) = 0 := by push_cast; ring
    rw [this, rotL_zero]
  rwa [h6] at h5

include hM hst hm2 hP in
/-- **the homeomorphism of `V_ℂ`** -/
theorem ext_ex (hG : Germ cs Φ) : ∃ Φ' : VC cs ≃ₜ VC cs, Φ' (toVC cs 0) = toVC cs 0 ∧ ∀ e : Reg cs, Φ' e.1 = (Φ e).1 := by
  have v0 : vc cs (toVC cs 0) = 0 := by have := vc_smul (cs := cs) 0 0; simpa using this
  have s1 : IsOpenEmbedding (crv cs) := rv_emb (cs := cs)
  have s2 : IsOpenEmbedding fun e : Reg cs => vc cs (Φ e).1 := s1.comp Φ.isOpenEmbedding
  have r1 : Set.range (crv cs) = Rr (al cs) := Set.ext fun w => reg_Rr.symm
  have r2 : (Set.range fun e : Reg cs => vc cs (Φ e).1) = Rr (al cs) := by
    rw [← r1]; exact Φ.surjective.range_comp (crv cs)
  have hoff : ∀ e : Reg cs, vc cs e.1 ≠ 0 := fun e h => by
    have h1 : vc cs e.1 ∈ Rr (al cs) := reg_Rr.2 ⟨e, rfl⟩
    rw [h] at h1
    obtain ⟨i⟩ : Nonempty B := hM.1
    exact h1 ⟨simpleRoot i, (F16.CpfApi.mem_aPos cs _).2 (Or.inl ⟨⟨1, i, by rw [map_one]; rfl⟩, fun j => by unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num⟩)⟩ (map_zero _)
  suffices hE : ∃ F : (B → ℂ) ≃ₜ (B → ℂ), F 0 = 0 ∧ ∀ e : Reg cs, F (vc cs (Φ e).1) = crv cs e by
    obtain ⟨F, h0, h1⟩ := hE
    refine ⟨(vcH cs).trans (F.symm.trans (vcH cs).symm), ?_, fun e => ?_⟩
    · show (vcH cs).symm (F.symm (vc cs (toVC cs 0))) = _
      rw [v0, ← h0, F.symm_apply_apply, ← v0]; exact (vcH cs).symm_apply_apply _
    · show (vcH cs).symm (F.symm (vc cs e.1)) = _
      have := h1 e
      rw [show vc cs e.1 = F (vc cs (Φ e).1) from this.symm, F.symm_apply_apply]; exact (vcH cs).symm_apply_apply _
  refine ext_h s1 s2 (by rw [r1]; exact Rr_dense hM χ) (by rw [r2]; exact Rr_dense hM χ) (fun e => hoff (Φ e)) (ka_pos χ m) (fun w hw => ?_) fun τ e => ?_
  · have hz : (mc cs).symm w ≠ 0 := fun h => hw (by rw [← (mc cs).apply_symm_apply w, h, mc_apply, v0])
    obtain ⟨T, k1, k2⟩ := good_ne hM χ hm2 hst hP hG hz
    refine ⟨(mc cs).symm.transOpenPartialHomeomorph (T.transHomeomorph (vcH cs)), k1, fun e he => ?_⟩
    have he' : (mc cs).symm (vc cs (Φ e).1) ∈ T.source := he
    show vcH cs (T ((mc cs).symm (vc cs (Φ e).1))) = vc cs e.1
    rw [← mc_TT, Homeomorph.symm_apply_apply] at he' ⊢
    rw [k2 e he']; rfl
  · refine ⟨ex τ e, ?_, ?_⟩
    · show vc cs (Φ (ex τ e)).1 = _ • vc cs (Φ e).1
      rw [← mc_TT, ← mc_TT, dil χ hM hm2 hst hP, mc_apply, vc_smul]; rfl
    · rw [ex_rv]; funext i
      show _ = ((Real.exp τ : ℝ) : ℂ) * _
      rw [Complex.ofReal_exp]; rfl

end As

end EXTENDM

end

section

open Topology Filter

namespace EXTENDM

open _root_.EXTENDM hiding FCh.dil Good.smul QL_lin UNIT_EXTENDM aff_tr aff_ze ch_ex ch_exD cj_comm cj_reg_comm cont_g cont_good dil ext_ex good_ne good_psi lab_ex loc_hom phi_zero ray_good rot_slice rot_z sh_an sh_det stc_ex tr_at tr_mir tr_mir1 tr_psi tr_stc unitProof_EXTENDM ze_comm ze_pow

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP

open _root_.CLHALF hiding Good

open FUSSPL CONFN

open _root_.VIII11M hiding GK_one G_inv K_inv K_row lab_ex p114 sign_law tb_basis transp two_h

open K1.VIII11M

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open K1.FLATCHARTS

open _root_.HOMEON hiding at_W cm off_iff psi_W symW

open K1.HOMEON

open _root_.ENDN hiding fac_one key star_pos stc_W stc_fac

open K1.ENDN

open _root_.CLMAXI (rv_emb ev_iff)

section Fi

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "crv" => CLMAXI.rv

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ : Reg cs ≃ₜ Reg cs} (hP : IsPerReg cs χ st m Φ)

include hM hst hm2 hP in
/-- the conjugation, on the regular part -/
theorem cj_reg_comm (hC : ∀ e : Reg cs, InCh cs e.1 → InCh cs (Φ e).1) (e : Reg cs) : (Φ (cjR e)).1 = cj cs (Φ e).1 := by
  obtain ⟨e₀, h0⟩ := ch_ne hM χ
  have hv : ∀ e : Reg cs, TT Φ 1 e = (toVC cs).symm (Φ e).1 := fun e => by
    have := mc_TT (Φ := Φ) e
    rw [mc_apply] at this
    rw [← vc_inj cs this, LinearEquiv.symm_apply_apply]
  have h1 := cj_comm χ hM hm2 hst hP (e₀ := e₀) ?_ h0.1 (cjR e)
  · rw [cjR_cjR, hv, hv] at h1
    rw [cjH, ← h1, LinearEquiv.apply_symm_apply]
  · have h2 : ∀ᶠ e : Reg cs in 𝓝 e₀, ∀ j, 0 < (pr M (simpleRoot j) (vc cs e.1)).re := eventually_all.2 fun j => by
      have h3 : Continuous fun e : Reg cs => (pr M (simpleRoot j) (vc cs e.1)).re := Complex.continuous_re.comp ((pr M (simpleRoot j)).continuous.comp (rv_emb (cs := cs)).continuous)
      exact h3.continuousAt.eventually (lt_mem_nhds (h0.2 j))
    filter_upwards [h2] with e h3 h4
    have h5 : cj cs e.1 = e.1 := congrArg Subtype.val h4
    have h6 := hC e ⟨cj_re.1 h5, h3⟩
    have h7 := cj_re.2 h6.1
    rw [cjH] at h7
    rw [hv]
    have := congrArg (toVC cs).symm h7
    rwa [LinearEquiv.symm_apply_apply] at this

/-- **EXTEND at the level `m ≥ 2`** -/
theorem unitProof_EXTENDM : UNIT_EXTENDM := by
  intro B W _ _ M _ _ cs hM χ m hm2 st hst Φ hP hC hG
  have := vc_t2 (cs := cs)
  obtain ⟨Φ', h0, h1⟩ := ext_ex hM χ hm2 hst hP hG
  have dn := reg_dense (cs := cs) hM χ
  have dn' : ∀ {F G : VC cs → VC cs}, Continuous F → Continuous G → (∀ e : Reg cs, F e.1 = G e.1) → ∀ e, F e = G e := fun hF hG h => congrFun (Continuous.ext_on dn hF hG fun e he => h ⟨e, he⟩)
  have hcj : ∀ e, Φ' (cj cs e) = cj cs (Φ' e) := dn' (Φ'.continuous.comp cj_contV) (cj_contV.comp Φ'.continuous) fun e => by
    rw [h1 e, ← cj_reg_comm hM χ hm2 hst hP hC e]; exact h1 (cjR e)
  have hre : ∀ e, e.2 = 0 ↔ (Φ' e).2 = 0 := fun e => by
    rw [← cj_re, ← cj_re, ← hcj]; exact Φ'.injective.eq_iff.symm
  have hch : ∀ e, InCh cs e ↔ InCh cs (Φ' e) := by
    have fwd : ∀ e, InCh cs e → InCh cs (Φ' e) := fun e he => by
      have := h1 ⟨e, inCh_reg he⟩
      rw [show Φ' e = _ from this]; exact hC ⟨e, inCh_reg he⟩ he
    refine fun e => ⟨fwd e, fun he => ?_⟩
    obtain ⟨e₀, k0⟩ := ch_ne hM χ
    refine ⟨(hre e).2 he.1, fun j => ?_⟩
    let F : VC cs → ℝ := fun e' => (pr M (simpleRoot j) (vc cs (Φ'.symm e'))).re
    have hF : Continuous F := Complex.continuous_re.comp ((pr M (simpleRoot j)).continuous.comp ((vcH cs).continuous.comp Φ'.symm.continuous))
    have hne : ∀ e' ∈ {e : VC cs | InCh cs e}, F e' ≠ 0 := fun e' he' h => by
      obtain ⟨e₁, k1⟩ := Φ.surjective ⟨e', inCh_reg he'⟩
      have k2 : Φ'.symm e' = e₁.1 := by rw [Homeomorph.symm_apply_eq, h1, k1]
      have k3 : e₁.1.2 = 0 := (hre _).2 (by rw [h1, k1]; exact he'.1)
      have k4 : (pr M (simpleRoot j) (vc cs e₁.1)).re = 0 := by rw [← k2]; exact h
      have k5 := CLBOUND.pr_conj (M := M) (simpleRoot j) (vc cs e₁.1)
      rw [← cj_vc, cj_re.2 k3] at k5
      have k6 := Complex.conj_eq_iff_re.1 k5.symm
      rw [k4, Complex.ofReal_zero] at k6
      exact (CLFLOW.Rg_iff cs).2 ⟨e₁, rfl⟩ _ (sr_PR j) k6.symm
    have k7 : 0 < F (Φ' e₀.1) := by show 0 < (pr M (simpleRoot j) (vc cs (Φ'.symm (Φ' e₀.1)))).re; rw [Φ'.symm_apply_apply]; exact k0.2 j
    have k8 : 0 < F (Φ' e) := by
      by_contra h
      obtain ⟨e', k9, k10⟩ := ch_conn.intermediate_value he (fwd _ k0) hF.continuousOn ⟨not_lt.1 h, k7.le⟩
      exact hne e' k9 k10
    have k9 : F (Φ' e) = (pr M (simpleRoot j) (vc cs e)).re := by show (pr M (simpleRoot j) (vc cs (Φ'.symm (Φ' e)))).re = _; rw [Φ'.symm_apply_apply]
    rwa [k9] at k8
  refine ⟨Φ', ⟨h1, h0, fun g => ?_, hcj, ?_, hch, ?_⟩, ?_⟩
  · refine dn' (Φ'.continuous.comp (smulW_cont g)) ((smulW_cont g).comp Φ'.continuous) fun e => ?_
    rw [h1 e]
    have := h1 (g • e)
    rw [hP.1] at this; exact this
  · have hz : (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) : VC cs → VC cs) = mvH cs (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) := funext fun e => zc_mv _ e
    have hzc : Continuous (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) : VC cs → VC cs) := by rw [hz]; exact Homeomorph.continuous _
    refine dn' (Φ'.continuous.comp hzc) (hzc.comp Φ'.continuous) fun e => ?_
    rw [h1 e]
    have h2 : zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) e.1 = (ex (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) e).1 := zc_mv _ _
    rw [h2, h1]
    refine vc_inj cs ?_
    rw [← mc_TT, ze_comm χ hM hm2 hst hP]
    show vc cs (toVC cs (ROTCM.rotL B _ (TT Φ 1 e))) = vc cs (toVC cs (ROTCM.rotL B _ ((toVC cs).symm (Φ e).1)))
    rw [rot_vc, rot_vc, ← mc_apply, mc_TT, LinearEquiv.apply_symm_apply]
  · intro e he C y f A x h2 h3 h4
    rw [show Φ' e = _ from h1 ⟨e, he⟩] at h4
    obtain ⟨G, h5, h6⟩ := hP.2 ⟨e, he⟩ C y f A x h2 h3 h4
    refine ⟨G, ?_, h6⟩
    have h7 : ∀ᶠ e' in 𝓝 e, ∀ h : e' ∈ Reg cs, ∀ w, HOLM.FlatCo cs χ st m C y A x (Φ ⟨e', h⟩).1 w → w = G (vc cs e') := by
      rw [nhds_subtype_eq_comap, eventually_comap] at h5
      filter_upwards [h5] with e' h8 h using h8 ⟨e', h⟩ rfl
    filter_upwards [h7, (isOpen_reg cs).mem_nhds he] with e' h8 h9 w h10
    exact h8 h9 w (by rw [show Φ' e' = _ from h1 ⟨e', h9⟩] at h10; exact h10)
  · rintro Φ₂ ⟨k1, -⟩
    exact Homeomorph.ext (dn' Φ₂.continuous Φ'.continuous fun e => by rw [k1, h1])

end Fi

end EXTENDM

end

end K1
