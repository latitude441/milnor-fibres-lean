/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TbSupp
public import Library.MilnorTools.LiftCases
public import Library.MilnorTools.FctFaBridge

@[expose] public section

/-!
# The transition matrix of two clusters at level one

HAND PROOF. The file proves `K_zD`: for two clusters of level one, the entries K(b, a) of the transition matrix are the numbers `zD` of their two windows. It uses that a window of a cluster is a cluster in the other description (`wn_cl`), and that the moved lift of a root is the vector d of the shifted place (`conj_pow`, `lft_dv`).
(1) The dictionary between the two descriptions lists the two windows by clusters p, q of roots, with places x, y.
(2) The matrix K₀ with p_i = Σ_j K₀(j, i) · lift(q_j) has the entries `zD`. This is an earlier theorem.
(3) Apply the first half of the Coxeter element. This writes d at the place x_i with the same coefficients K₀ in the vectors d of the window that starts one step before x_i.
(4) The relation that defines K writes the same vector with the coefficients K. The entries of K outside the common part of the two windows are 0 (`K_rng`).
(5) The vectors d of a window are independent, so the coefficients agree.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedVariables false

set_option linter.deprecated false

set_option linter.unusedSectionVars false

set_option linter.unusedFintypeInType false

namespace LVONEM

open F1 F16 FUSSPL VIII11M FIVEFLIPS

open FANCHAR (Lists lft time IsWindow num)

open FANTWO (IsBack)

open DSHSIGN (Plc zD xC InMs IsR)

open HXT41 (levIdx)

section

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "OM" => VIII11J.om M

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {G K : ℤ × B → ℤ × B → ℝ}

include hM hst in
theorem wn_cl (hC : IsCl χ st 1 C) : DSHGAL.IsCl χ OM (Wn χ 1 C 0) := by
  have hL := L1 χ
  have h := (Cmp_def χ).1 (Wn_Cmp hM χ hC.1 0)
  refine ⟨⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.1, by have := (h.1 x hx).2.2; omega⟩, fun x hx y hy hne hle => ?_⟩, cl_card hM χ le_rfl hst hC 0⟩
  have := h.2 y hy x hx hne.symm hle
  unfold bk at this
  rw [VIII11J.dd_dv, VIII11J.ll_lv]; exact this

theorem conj_pow (n : ℤ) (v : V) : ρ cs (χ.prod false) (ρ cs ((χ.prod true * χ.prod false) ^ n) v) = ρ cs (gg ^ n) (ρ cs (χ.prod false) v) := by
  have e : (χ.prod true * χ.prod false) = (χ.prod false)⁻¹ * gg * ((χ.prod false)⁻¹)⁻¹ := by group
  rw [e, conj_zpow, ← rho_mul, ← rho_mul]; congr 2; group

include hM hst in
/-- the root of a lift of a place, from the label -/
theorem lft_dv {a : B → V} {x : B → ℤ × B} (hx : Plc χ a x) (i : B) (n : ℤ) : ρ cs (χ.prod false) (lft χ n (a i)) = dv χ (shk χ st 1 n (x i)) := by
  have h1 : dv χ (x i) = ρ cs (χ.prod false) (a i) := by rw [← VIII11J.dd_dv]; exact (hx i).2.2.2
  rw [dv_sh hM χ hst, h1, ← conj_pow]
  unfold lft
  rw [map_smul, sgv_sg]
  congr 1
  unfold sg
  push_cast
  rw [one_mul]
  split_ifs with h
  · exact h.neg_one_zpow
  · exact (Int.not_even_iff_odd.1 h).neg_one_zpow

include hM hst in
theorem K_zD (hC : IsCl χ st 1 C) (hD : IsCl χ st 1 D) (hK : IsK χ 1 C D K) {a : ℤ × B} (ha : a ∈ Wn χ 1 C 0) {b : ℤ × B} (hb : b ∈ Wn χ 1 D a.1) (hb1 : b.1 ≤ a.1 + χ.order) :
    K b a = zD χ OM (Wn χ 1 D 0) a (lif χ st 1 0 b) := by
  have hL := L1 χ
  have hh := ord_pos hM χ
  have hω := VIII11J.om_fw (cs := cs)
  have hdict := (DSHSIGN.dict B W M cs hM χ OM hω).2.2
  obtain ⟨p, x, hp, hx, ex⟩ := hdict _ (wn_cl hM χ hst hC)
  obtain ⟨q, y, hq, hy, ey⟩ := hdict _ (wn_cl hM χ hst hD)
  obtain ⟨G0, hG0, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 p q hp hq).1
  have hT := FANTWO.unitProof_FANTWO B W M cs hM χ p q G0 hp hq hG0
  obtain ⟨r, hr, -⟩ := hT.1 0
  obtain ⟨K0, hK0, -⟩ := hT.2.2.2.2.2.1
  have h3 := (DSHSIGN.unitProof_DSHSIGN.2.1 B W M cs hM χ OM hω p q x y hp hq hx hy G0 K0 r hG0 hK0 hr).2.2.1
  rw [ey] at h3
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (show a ∈ Finset.univ.image x by rw [ex]; exact ha)
  obtain ⟨b1, b2, b3⟩ := (mem_Wn χ).1 hb
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (show lif χ st 1 0 b ∈ Finset.univ.image y by rw [ey]; exact lif_mem hM χ hD.1 0 b1)
  have hyD : ∀ j, y j ∈ D := fun j => ((mem_Wn χ).1 (show y j ∈ Wn χ 1 D 0 by rw [← ey]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  have yinj := DSHSIGN.inj cs χ hM hω hq hy
  have hyE : Enu χ st 1 D y := by
    refine ⟨hyD, fun c hc => ?_⟩
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (show lif χ st 1 0 c ∈ Finset.univ.image y by rw [ey]; exact lif_mem hM χ hD.1 0 hc)
    refine ⟨k, by dsimp only; rw [hk]; exact SL_symm hM χ hst (lif_SL χ 0 c), fun k' hk' => yinj ?_⟩
    rw [hk]
    exact (lif_eq hM χ hst (SL_symm hM χ hst hk') ⟨(hy k').2.1, by have := (hy k').2.2.1; omega⟩).symm
  rw [← hj, ← hi, ← h3 i j]
  subst hi
  set s := (x i).1 - 1 with hs
  have haC := ((mem_Wn χ).1 ha).1
  have lev1 := DSHSIGN.levI cs χ hM hω hx i
  have wj : ∀ j, lif χ st 1 s (y j) = shk χ st 1 (-num χ (p i) (q j)) (y j) := fun j => by
    refine lif_eq hM χ hst ⟨_, rfl⟩ ?_
    have lev2 := DSHSIGN.levI cs χ hM hω hy j
    have c1 := hx i; have c2 := hy j
    have c3 := c1.2.1; have c4 := c1.2.2.1; have c5 := c2.2.1; have c6 := c2.2.2.1
    rw [sh_fst']
    unfold num; rw [lev1, lev2]
    split_ifs <;> constructor <;> omega
  have E1 : dv χ (x i) = ∑ j, K0 j i • dv χ (lif χ st 1 s (y j)) := by
    have h := congrArg (ρ cs (χ.prod false)) (hK0 i)
    rw [map_sum] at h
    have h1 : dv χ (x i) = ρ cs (χ.prod false) (p i) := by rw [← VIII11J.dd_dv]; exact (hx i).2.2.2
    rw [h1, h]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, lft_dv hM χ hst hy, wj]
  have h1 : Ml1 χ 1 C D := fun c hc e he h0 h5 => le_antisymm (bk_np hM χ (hC.1.pl c hc) (hD.1.pl e he) (by omega) (by omega)) (bk_nn hM χ hst (hC.1.pl c hc) (hD.1.pl e he) (by omega) (by omega))
  have E2 : dv χ (x i) = ∑ j, (if (x i).1 ≤ (lif χ st 1 s (y j)).1 then K (lif χ st 1 s (y j)) (x i) else 0) • dv χ (lif χ st 1 s (y j)) := by
    rw [← sum_Wn hM χ hst hD.1 hyE s fun w => (if (x i).1 ≤ w.1 then K w (x i) else 0) • dv χ w]
    conv_lhs => rw [hK _ haC]
    have q1 : ∑ w ∈ Wn χ 1 D (x i).1 ∩ Wn χ 1 D s, K w (x i) • dv χ w = ∑ w ∈ Wn χ 1 D (x i).1, K w (x i) • dv χ w :=
      Finset.sum_subset Finset.inter_subset_left fun w hw hn => by
        by_cases h0 : K w (x i) = 0
        · rw [h0, zero_smul]
        · have := K_rng hM χ hD.1 h1 hK haC hw h0
          exact absurd (Finset.mem_inter.2 ⟨hw, (mem_Wn χ).2 ⟨((mem_Wn χ).1 hw).1, by omega, by omega⟩⟩) hn
    have q2 : ∑ w ∈ Wn χ 1 D (x i).1 ∩ Wn χ 1 D s, (if (x i).1 ≤ w.1 then K w (x i) else 0) • dv χ w = ∑ w ∈ Wn χ 1 D s, (if (x i).1 ≤ w.1 then K w (x i) else 0) • dv χ w :=
      Finset.sum_subset Finset.inter_subset_right fun w hw hn => by
        by_cases h0 : (x i).1 ≤ w.1
        · obtain ⟨w1, w2, w3⟩ := (mem_Wn χ).1 hw
          exact absurd (Finset.mem_inter.2 ⟨(mem_Wn χ).2 ⟨w1, h0, by omega⟩, hw⟩) hn
        · rw [if_neg h0, zero_smul]
    rw [← q1, ← q2]
    exact Finset.sum_congr rfl fun w hw => by rw [if_pos ((mem_Wn χ).1 (Finset.mem_inter.1 hw).1).2.1]
  have li : LinearIndependent ℝ (fun j => dv χ (lif χ st 1 s (y j))) :=
    (d_li hM χ (Wn_Cmp hM χ hD.1 s)).comp (fun j => ⟨lif χ st 1 s (y j), lif_mem hM χ hD.1 s (hyD j)⟩) fun j k e => enu_inj hM χ hst hD.1 hyE s (Subtype.ext_iff.1 e)
  have E3 := Fintype.linearIndependent_iff.1 li (fun j => (if (x i).1 ≤ (lif χ st 1 s (y j)).1 then K (lif χ st 1 s (y j)) (x i) else 0) - K0 j i)
    (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [← E1, ← E2, sub_self]) j
  have e4 : lif χ st 1 s (y j) = b := by
    refine lif_eq hM χ hst (by rw [hj]; exact SL_symm hM χ hst (lif_SL χ 0 b)) ⟨by omega, by omega⟩
  rw [e4, if_pos b2] at E3
  linarith

end

end LVONEM
