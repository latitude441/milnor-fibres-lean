/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.FamilyOfClusters

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1

section

namespace RKTWO
open _root_.RKTWO hiding clusters walls2
open F1 F16
open _root_.FUSSPL hiding sh_pt
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Wa lab_ex mem_cone p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding Ex flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE hiding percf unitProof_TUBE walls
open K1.TUBE

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
variable {χ : Bicolouring cs} {m : ℕ} {st : B → B} {f e : B}
local notation "LL" => Lp χ m
variable (hf : χ.colour f = false) (he : χ.colour e = true) (hB : ∀ i : B, i = f ∨ i = e)
variable (hM : IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hf he hB hM hm hst in
/-- **all clusters of rank two** -/
theorem clusters {C : Set (ℤ × B)} (hC : IsCl χ st m C) : ∃ (x : ℤ) (k : ℕ), k ≤ m ∧ C = Far χ m f e x k := by
  have hL := L_pos hM χ (m := m)
  have h2 := PERC.two_h hM χ
  have hLd : LL = m * χ.order + 2 := rfl
  refine percs_all hM χ hm hst {C | ∃ (x : ℤ) (k : ℕ), k ≤ m ∧ C = Far χ m f e x k} (fun s J => ?_) (fun C hC a ha b hb a' b' hab h3 h4 hw hna hnb h5 h6 h7 h8 => ?_) C hC
  · -- a joint is a belt cluster
    have hj : ∃ t, Joint χ st m s J = Cl2 f e LL (t + 1) t := by
      have hs1 : ∀ i, IsPl χ (s, i) → ((s, i) : ℤ × B) = pt f e s := fun i hi => pl_pt hf he hB hi
      by_cases hJ : (pt f e s).2 ∈ J
      · refine ⟨s + 1, ?_⟩
        ext z; constructor
        · rintro ⟨y, hy, h, hz⟩
          have hyp := pl_pt hf he hB hy
          rw [hyp, sl_pt hf he hB hM hst] at hz
          obtain ⟨k, hk⟩ := hz
          rcases h with h | ⟨h, h'⟩ | ⟨h, -⟩
          · exact ⟨k, Or.inr (by rw [hk, h])⟩
          · exact absurd (by rw [hyp, h]; exact hJ) h'
          · exact ⟨k, Or.inl (by rw [hk, h]; congr 1; ring)⟩
        · rintro ⟨k, h | h⟩
          · refine ⟨pt f e (s + 2), pt_pl hf he _, Or.inr (Or.inr ⟨rfl, ?_⟩), (sl_pt hf he hB hM hst _ _).2 ⟨k, by rw [h]; congr 1; ring⟩⟩
            have : (pt f e (s + 2)).2 = (pt f e s).2 := by unfold pt; dsimp only; rw [show (s + 2) % 2 = s % 2 by omega]
            rw [this]; exact hJ
          · exact ⟨pt f e (s + 1), pt_pl hf he _, Or.inl rfl, (sl_pt hf he hB hM hst _ _).2 ⟨k, h⟩⟩
      · refine ⟨s, ?_⟩
        ext z; constructor
        · rintro ⟨y, hy, h, hz⟩
          have hyp := pl_pt hf he hB hy
          rw [hyp, sl_pt hf he hB hM hst] at hz
          obtain ⟨k, hk⟩ := hz
          rcases h with h | ⟨h, -⟩ | ⟨h, h'⟩
          · exact ⟨k, Or.inl (by rw [hk, h])⟩
          · exact ⟨k, Or.inr (by rw [hk, h])⟩
          · refine absurd h' ?_
            have : y.2 = (pt f e s).2 := by rw [hyp, h]; unfold pt; dsimp only; rw [show (s + 2) % 2 = s % 2 by omega]
            rw [this]; exact hJ
        · rintro ⟨k, h | h⟩
          · exact ⟨pt f e (s + 1), pt_pl hf he _, Or.inl rfl, (sl_pt hf he hB hM hst _ _).2 ⟨k, h⟩⟩
          · exact ⟨pt f e s, pt_pl hf he _, Or.inr (Or.inl ⟨rfl, hJ⟩), (sl_pt hf he hB hM hst _ _).2 ⟨k, h⟩⟩
    obtain ⟨t, ht⟩ := hj
    exact ⟨t + 1, 0, Nat.zero_le _, by rw [ht]; unfold Far; congr 1; push_cast; ring⟩
  · obtain ⟨o, o1, o2, o3, o4⟩ := other hf he hB hM hm hst hC ha
    rcases next2 hf he hB hM hm hst hC ha hna o1 o2 o4 with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · obtain ⟨x, k, hk, hx⟩ := h7
      have hadd : Add χ st m (Rem χ st m C a) a' = Cl2 f e LL o (a.1 + χ.order) := by
        rw [g1]; ext x; constructor
        · rintro (hx | hx)
          · obtain ⟨k, hk⟩ := (o4 x).1 hx; exact ⟨k, Or.inl hk⟩
          · obtain ⟨k, hk⟩ := (sl_pt hf he hB hM hst _ _).1 hx; exact ⟨k, Or.inr hk⟩
        · rintro ⟨k, hk | hk⟩
          · exact Or.inl ((o4 x).2 ⟨k, hk⟩)
          · exact Or.inr ((sl_pt hf he hB hM hst _ _).2 ⟨k, hk⟩)
      rw [hadd] at hx
      have hbad : ¬ ∃ j : ℤ, o = a.1 + χ.order - 1 + j * LL := by
        rintro ⟨j, hj⟩
        have c1 : j * LL < 1 * LL := by omega
        have c2 : 0 * LL < j * LL := by omega
        have := lt_of_mul_lt_mul_right c1 hL.le
        have := lt_of_mul_lt_mul_right c2 hL.le
        omega
      have hne : ¬ ∃ j : ℤ, a.1 + χ.order = o + j * LL := by
        rintro ⟨j, hj⟩
        have hnn := nin hM χ hst hC.1 ha hna.cl'
        exact hnn ((o4 _).2 ⟨j, by rw [g1, hj]⟩)
      show ∃ (x : ℤ) (k : ℕ), k ≤ m ∧ C = Far χ m f e x k
      rcases cl2_eq hx hne with ⟨⟨i, hi⟩, j, hj⟩ | ⟨⟨i, hi⟩, j, hj⟩
      · rcases Nat.lt_or_ge k m with hkm | hkm
        · refine ⟨o, k + 1, hkm, ?_⟩
          rw [o3, cl2_symm]; unfold Far
          refine (cl2_sh ⟨0, by ring⟩ ⟨j - i, ?_⟩).symm
          push_cast; linear_combination hj - hi
        · obtain rfl : k = m := le_antisymm hk hkm
          exact absurd ⟨j - i + 1, by rw [hLd] at hi hj ⊢; linear_combination hj - hi⟩ hbad
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact absurd ⟨i - j, by push_cast at hj; linear_combination hi - hj⟩ hbad
        · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          refine ⟨a.1, k, by omega, ?_⟩
          rw [o3]; unfold Far
          refine (cl2_sh ⟨0, by ring⟩ ⟨j - i, ?_⟩).symm
          push_cast at hj ⊢; linear_combination hj - hi
    · refine ⟨a.1 + 1, 0, Nat.zero_le _, ?_⟩
      rw [o3, g2, cl2_symm]; unfold Far; congr 1; push_cast; ring

include hf he hB hM hm hst in
/-- **all walls of rank two**: either the flip `k + 1 → k` in a star, by `h` times, with the coefficient `0`, or the belt wall -/
theorem walls2 {C C' : Set (ℤ × B)} {b b' : ℤ × B} {c : ℤ × B → ℝ} (h : WallC χ st m C C' b b' c) :
    (∃ k : ℕ, k + 1 ≤ m ∧ C = Far χ m f e (b.1 + 1 + (k + 1 : ℕ) * χ.order) (k + 1) ∧ C' = Far χ m f e (b.1 + 1 + (k + 1 : ℕ) * χ.order) k ∧ b = pt f e b.1 ∧ b' = pt f e (b.1 + χ.order) ∧
      pt f e (b.1 + 1 + (k + 1 : ℕ) * χ.order) ∈ Rem χ st m C b ∧ ∀ x ∈ Rem χ st m C b, c x = 0) ∨
    (C = Joint χ st m b.1 ∅ ∧ C' = Joint χ st m (b.1 + 1) ∅ ∧ b = pt f e b.1 ∧ b' = pt f e (b.1 + 2) ∧ pt f e (b.1 + 1) ∈ Rem χ st m C b ∧
      dv χ (pt f e b.1) + dv χ (pt f e (b.1 + 2)) = c (pt f e (b.1 + 1)) • dv χ (pt f e (b.1 + 1))) := by
  have hL := L_pos hM χ (m := m)
  have h2 := PERC.two_h hM χ
  have hLd : LL = m * χ.order + 2 := rfl
  have hC := h.clu
  have hb := h.mem
  have hbp := pl_pt hf he hB (hC.1.pl b hb)
  obtain ⟨o, o1, o2, o3, o4⟩ := other hf he hB hM hm hst hC hb
  have hadd : ∀ t : ℤ, Add χ st m (Rem χ st m C b) (pt f e t) = Cl2 f e LL o t := fun t => by
    ext x; constructor
    · rintro (hx | hx)
      · obtain ⟨k, hk⟩ := (o4 x).1 hx; exact ⟨k, Or.inl hk⟩
      · obtain ⟨k, hk⟩ := (sl_pt hf he hB hM hst _ _).1 hx; exact ⟨k, Or.inr hk⟩
    · rintro ⟨k, hk | hk⟩
      · exact Or.inl ((o4 x).2 ⟨k, hk⟩)
      · exact Or.inr ((sl_pt hf he hB hM hst _ _).2 ⟨k, hk⟩)
  have hor : pt f e o ∈ Rem χ st m C b := (o4 _).2 ⟨0, by simp⟩
  have hN := rem_pc hM χ hst hC.1 b
  rcases next2 hf he hB hM hm hst hC hb h.nx o1 o2 o4 with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · left
    obtain ⟨x, k, hk, hx⟩ := clusters hf he hB hM hm hst hC
    have hne : ¬ ∃ j : ℤ, o = b.1 + j * LL := by
      rintro ⟨j, hj⟩
      have c1 : j * LL < 1 * LL := by omega
      have c2 : 0 * LL < j * LL := by omega
      have := lt_of_mul_lt_mul_right c1 hL.le
      have := lt_of_mul_lt_mul_right c2 hL.le
      omega
    have hbad : ¬ ∃ j : ℤ, o = b.1 + 1 + j * LL := by
      rintro ⟨j, hj⟩
      have c1 : j * LL < 1 * LL := by omega
      have c2 : 0 * LL < j * LL := by omega
      have := lt_of_mul_lt_mul_right c1 hL.le
      have := lt_of_mul_lt_mul_right c2 hL.le
      omega
    have key : ∃ k : ℕ, k ≤ m ∧ ∃ j : ℤ, o = b.1 + 1 + k * χ.order + j * LL := by
      rw [o3] at hx
      rcases cl2_eq hx hne with ⟨⟨i, hi⟩, j, hj⟩ | ⟨⟨i, hi⟩, j, hj⟩
      · refine ⟨m - k, Nat.sub_le _ _, i - j - 1, ?_⟩
        rw [Nat.cast_sub hk, hLd]; rw [hLd] at hi hj; linear_combination hi - hj
      · exact ⟨k, hk, j - i, by linear_combination hj - hi⟩
    obtain ⟨k, hk, j, hj⟩ := key
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact absurd ⟨j, by rw [hj]; push_cast; ring⟩ hbad
      · exact ⟨k - 1, by omega⟩
    have hor' : pt f e (b.1 + 1 + (k + 1 : ℕ) * χ.order) ∈ Rem χ st m C b := (o4 _).2 ⟨-j, by rw [hj]; congr 1; ring⟩
    refine ⟨k, hk, ?_, ?_, hbp, g1, hor', fun x hx => ?_⟩
    · rw [o3, cl2_symm]; unfold Far
      exact cl2_sh ⟨j, hj⟩ ⟨0, by push_cast; ring⟩
    · rw [h.eq, g1, hadd]; unfold Far
      exact cl2_sh ⟨j, hj⟩ ⟨0, by push_cast; ring⟩
    · obtain ⟨i, rfl⟩ := (o4 x).1 hx
      have h5 : c (pt f e (o + i * LL)) = c (pt f e o) := lab_SL hM χ hst hN h.sh hor ((sl_pt hf he hB hM hst _ _).2 ⟨i, rfl⟩)
      rw [h5]; by_contra h6
      have h7 := h.bt (pt f e o) ((mem_Wn χ).2 ⟨hor, by show b.1 ≤ o; omega, by show o ≤ _; omega⟩) h6
      have h8 : o < b'.1 := h7.2
      rw [g1] at h8; have h9 : o < b.1 + χ.order := h8; omega
  · right
    subst g2
    refine ⟨by rw [o3, joint_pt hf he hB hM hst], ?_, hbp, g1, hor, ?_⟩
    · rw [h.eq, g1, hadd, joint_pt hf he hB hM hst]; congr 1; ring
    · have h5 := h.dr
      have h6 : Wn χ m (Rem χ st m C b) b.1 = {pt f e (b.1 + 1)} := by
        ext x; rw [mem_Wn, Finset.mem_singleton]; constructor
        · rintro ⟨hx, h7, h8⟩
          obtain ⟨i, rfl⟩ := (o4 x).1 hx
          have h7 : b.1 ≤ b.1 + 1 + i * LL := h7
          have h8 : b.1 + 1 + i * LL ≤ b.1 + LL - 1 := h8
          have c1 : i * LL < 1 * LL := by omega
          have c2 : (-1) * LL < i * LL := by omega
          have := lt_of_mul_lt_mul_right c1 hL.le
          have := lt_of_mul_lt_mul_right c2 hL.le
          obtain rfl : i = 0 := by omega
          simp
        · rintro rfl; exact ⟨hor, by show b.1 ≤ b.1 + 1; omega, by show b.1 + 1 ≤ _; omega⟩
      rw [h6, Finset.sum_singleton, g1] at h5
      have h9 : dv χ (pt f e b.1) = dv χ b := congrArg _ hbp.symm
      rw [h9]; exact h5
end A
end RKTWO
end

section
open Topology Filter Set

namespace RKTWO
open _root_.RKTWO hiding clusters walls2
open F1 F16 F18 F74 CLJUMP VIII10A CLHALF CLFOLDOPP
open _root_.CLCHART hiding pt_inj
open _root_.CLSTAB hiding pt vec
open _root_.CLHREAL (gf_act)
open _root_.OBEDGE (tube re2c oCh cCh)
open _root_.ORTHM (IsEdgeBasism)
open _root_.HREALM (EBm IsRealFormm)
open _root_.ODDREAL (cw)
open _root_.CLBASE (Po Po_open Po_convex one)
open JOINM
open _root_.ENDSM (Pm AtP TDo half_o)
open BELTM
open _root_.BASEM hiding Ex
open _root_.RK2M (Sig Sig_open)
open _root_.CLENDS (Kc mem_Kc)
open _root_.RAYM (Flm flat_sys)
open _root_.RAY (FlatSys ActSys Pos Tb)
open _root_.ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

section P
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}
variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}
end P
end RKTWO
end

section
open Topology Filter Set

namespace RKTWO
open _root_.RKTWO hiding clusters walls2
open F1 F16 F18 F74 CLJUMP VIII10A CLHALF CLFOLDOPP
open _root_.CLCHART hiding pt_inj
open _root_.CLSTAB hiding pt vec
open _root_.CLHREAL (gf_act wC wC_vc)
open _root_.OBEDGE (tube re2c oCh cCh)
open _root_.ORTHM (IsEdgeBasism)
open _root_.HREALM (EBm IsRealFormm)
open _root_.ODDREAL (cw)
open _root_.CLBASE (Po Po_open Po_convex one)
open JOINM
open _root_.ENDSM (Pm AtP TDo half_o)
open BELTM
open _root_.BASEM hiding Ex
open _root_.CLORTH (PP)
open _root_.RK2M (Sig Sig_open)
open _root_.CLENDS (Kc mem_Kc)
open _root_.RAYM (Flm flat_sys)
open _root_.RAY (FlatSys ActSys Pos Tb)
open _root_.ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

section P
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}
variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}
variable {tn fn : B} (ht : χ.colour tn = true) (hf : χ.colour fn = false) (hB : ∀ i : B, i = fn ∨ i = tn)
end P
end RKTWO
end

section
open Topology Filter Set

namespace RKTWO
open _root_.RKTWO hiding clusters walls2
open F1 F16 F18 F74 CLJUMP VIII10A CLHALF CLFOLDOPP
open _root_.CLCHART hiding pt_inj
open _root_.CLSTAB hiding pt vec
open _root_.CLHREAL (gf_act wC wC_vc)
open _root_.OBEDGE (tube re2c oCh cCh)
open _root_.ORTHM (IsEdgeBasism)
open _root_.HREALM (EBm IsRealFormm)
open _root_.ODDREAL (cw)
open _root_.CLBASE (Po Po_open Po_convex one)
open JOINM
open _root_.ENDSM (Pm AtP TDo half_o)
open BELTM
open _root_.BASEM hiding Ex
open _root_.CLORTH (PP)
open _root_.RK2M (Sig Sig_open)
open _root_.CLENDS (Kc mem_Kc)
open _root_.RAYM (Flm flat_sys)
open _root_.RAY (FlatSys ActSys Pos Tb)
open _root_.ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

section Abs
variable {B : Type} [Fintype B] [DecidableEq B] {X : Type*} {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q : ℝ → X → X}
variable {k e : B} (hke : k ≠ e) (hor : ∀ j : B, j = k ∨ j = e)
end Abs

section P
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}
variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}
variable {tn fn : B} (ht : χ.colour tn = true) (hf : χ.colour fn = false) (hB : ∀ i : B, i = fn ∨ i = tn)
end P
end RKTWO
end

section
open Topology Filter Set

namespace RKTWO
open _root_.RKTWO hiding clusters walls2
open F1 F16 F18 F74 CLJUMP VIII10A CLHALF CLFOLDOPP
open _root_.CLCHART hiding pt_inj
open _root_.CLSTAB hiding pt vec
open _root_.CLHREAL (gf_act wC wC_vc)
open _root_.OBEDGE (tube re2c oCh cCh)
open _root_.ORTHM (IsEdgeBasism)
open _root_.HREALM (EBm IsRealFormm)
open _root_.ODDREAL (cw)
open _root_.CLBASE (Po Po_open Po_convex one)
open JOINM
open _root_.ENDSM (Pm AtP TDo half_o)
open BELTM
open _root_.BASEM hiding Ex
open _root_.CLORTH (PP)
open _root_.RK2M (Sig Sig_open)
open _root_.CLENDS (Kc mem_Kc)
open _root_.RAYM (Flm flat_sys)
open _root_.RAY (FlatSys ActSys Pos Tb)
open _root_.ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

section P
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {R : Reg cs → Set ((B → ℂ) → ℂ)}
end P

section L
open _root_.FUSSPL (IsPl Fw dv shk)
open _root_.VIII11M (SL SL_trans SL_symm IsPC IsCl Enu)
open _root_.PERC (Joint jp jp_iff jp_snd)
open _root_.TUBE (Lab RotM)
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}
variable (hM : IsIrreducible M) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
include hM hst
end L

section Pm
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {R : Reg cs → Set ((B → ℂ) → ℂ)}
end Pm
end RKTWO
end

section
open Topology Filter Set

namespace RKTWO
open _root_.RKTWO hiding clusters walls2
open F1 F16 F18 F74 CLJUMP VIII10A CLHALF CLFOLDOPP
open _root_.CLCHART hiding pt_inj
open _root_.CLSTAB hiding pt vec
open _root_.CLHREAL (gf_act wC wC_vc)
open _root_.OBEDGE (tube re2c oCh cCh)
open _root_.ORTHM (IsEdgeBasism)
open _root_.HREALM (EBm IsRealFormm)
open _root_.ODDREAL (cw)
open _root_.CLBASE (Po Po_open Po_convex one)
open JOINM
open _root_.ENDSM (Pm AtP TDo half_o)
open BELTM
open _root_.BASEM hiding Ex
open _root_.CLORTH (PP)
open _root_.RK2M (Sig Sig_open)
open _root_.CLENDS (Kc mem_Kc)
open _root_.RAYM (Flm flat_sys)
open _root_.RAY (FlatSys ActSys Pos Tb)
open _root_.ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

section Abs
variable {B : Type} [Fintype B] [DecidableEq B] {X : Type*} {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q : ℝ → X → X}
variable {k e : B} (hke : k ≠ e) (hor : ∀ j : B, j = k ∨ j = e)
end Abs

section P
open _root_.FUSSPL (IsPl Fw dv shk)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}
variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}
variable {tn fn : B} (ht : χ.colour tn = true) (hf : χ.colour fn = false) (hB : ∀ i : B, i = fn ∨ i = tn)
end P
end RKTWO
end

section
open Topology Filter Set

namespace RKTWO
open _root_.RKTWO hiding clusters walls2
open F1 F16 F18 F74 CLJUMP VIII10A CLHALF CLFOLDOPP
open _root_.CLCHART hiding pt_inj
open _root_.CLSTAB hiding pt vec
open _root_.CLHREAL (gf_act wC wC_vc)
open _root_.OBEDGE (tube re2c oCh cCh)
open _root_.ORTHM (IsEdgeBasism)
open _root_.HREALM (EBm IsRealFormm)
open _root_.ODDREAL (cw)
open _root_.CLBASE (Po Po_open Po_convex one)
open JOINM
open _root_.ENDSM (Pm AtP TDo half_o)
open BELTM
open _root_.BASEM hiding Ex
open _root_.CLORTH (PP)
open _root_.RK2M (Sig Sig_open)
open _root_.CLENDS (Kc mem_Kc)
open _root_.RAYM (Flm flat_sys)
open _root_.RAY (FlatSys ActSys Pos Tb)
open _root_.ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

section P
open _root_.FUSSPL (IsPl Fw dv shk)
open _root_.VIII11M (SL SL_trans SL_symm IsPC IsCl Enu)
open _root_.PERC (Joint jp jp_iff jp_snd)
open _root_.TUBE (Lab RotM)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R R₀ : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}
variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}
variable {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}
end P
end RKTWO
end

section
open Topology Filter Set

namespace RKB
open _root_.RKB hiding fam oddview rank2_odd tubes
open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.CLSTAB hiding vec
open _root_.CLBASE (Po Po_open Po_convex one)
open JOINM
open BASEM BELTM
open _root_.CLENDS (Kc mem_Kc)
open _root_.RAYM (Flm flat_sys)
open _root_.RAY (FlatSys ActSys Pos Tb)
open _root_.ODDEND (roA RP LinSys Fit lin_sys flS KS BC FullT)
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE hiding percf unitProof_TUBE wall1 walls
open K1.TUBE
open _root_.RKTWO hiding Dt clusters walls2
open K1.RKTWO

section P
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}
variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}
variable {fn tn : B} (hf : χ.colour fn = false) (ht : χ.colour tn = true) (hB : ∀ i : B, i = fn ∨ i = tn)
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "LL" => Lp χ m
end P
end RKB
end

section
open Topology Filter Set

namespace RKB
open _root_.RKB hiding fam oddview rank2_odd tubes
open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.CLSTAB hiding vec
open _root_.CLBASE (Po Po_open Po_convex one)
open JOINM
open BASEM BELTM
open _root_.CLENDS (Kc mem_Kc)
open _root_.RAYM (Flm flat_sys)
open _root_.RAY (FlatSys ActSys Pos Tb)
open _root_.ODDEND (roA RP LinSys Fit lin_sys flS KS BC FullT)
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE hiding percf unitProof_TUBE wall1 walls
open K1.TUBE
open _root_.RKTWO hiding Dt clusters walls2
open K1.RKTWO

section P
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}
variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}
local notation "LL" => Lp χ m
variable {fn tn : B} (D : Dt cs χ m st ω p R ψ Φ X₀ x F ρ Q fn tn) {K K' : Set (ℤ × B)} {q q' : ℤ × B → ℂ}
include D

/-- each cluster has a view from an odd time -/
theorem oddview (hK : IsCl χ st m K) : ∃ (y : ℤ) (k : ℕ), y % 2 = 1 ∧ k ≤ m ∧ K = Far χ m fn tn y k := by
  obtain ⟨y, k, hk, e⟩ := clusters D.hf D.ht D.hB D.C.hM D.C.ho.pos D.hst hK
  by_cases hy : y % 2 = 1
  · exact ⟨y, k, hy, hk, e⟩
  by_cases hev : Even χ.order
  · have h1 := h_even D hev k
    refine ⟨y - 1 - k * χ.order, m - k, by omega, Nat.sub_le _ _, ?_⟩
    rw [e]; unfold Far; rw [cl2_symm]
    refine (cl2_sh ⟨0, by ring⟩ ⟨-1, ?_⟩).symm
    unfold Lp; push_cast [Nat.cast_sub hk]; ring
  · have h1 := L_odd D hev
    refine ⟨y + LL, k, by omega, hk, ?_⟩
    rw [e]; exact (cl2_sh ⟨1, by ring⟩ ⟨1, by ring⟩).symm

/-- **EACH TUBE IS FULL**, in each list of the labels -/
theorem tubes (hK : IsCl χ st m K) {l : B → ℤ × B} (hl : Enu χ st m K l) : ∃ Ψ, FullT cs χ m R Ψ ∧ ∀ q, Lab χ st m K q → (∀ a ∈ K, 0 < (q a).re) → Hf cs χ m F ρ Q fn tn K q = Ψ fun i => q (l i) := by
  have hM := D.C.hM
  obtain ⟨y, k, hy, hk, e⟩ := oddview D hK
  have m1 : pt fn tn y ∈ K := e ▸ far1 y k
  have m2 : pt fn tn (y - 1 - k * χ.order) ∈ K := e ▸ far2 y k
  obtain ⟨a, ha, -⟩ := hl.2 _ m1
  obtain ⟨b, hb, -⟩ := hl.2 _ m2
  have hab : a ≠ b := fun h => by
    subst h
    have h1 := SL_trans hM χ D.hst (SL_symm hM χ D.hst ha) hb
    obtain ⟨j, hj⟩ := (sl_pt D.hf D.ht D.hB hM D.hst y _).1 h1
    exact two_lab D hk ⟨j, congrArg Prod.fst hj⟩
  let σ : B → B := fun j => if χ.colour j = true then a else b
  have s1 : σ tn = a := if_pos D.ht
  have s2 : σ fn = b := if_neg (by rw [D.hf]; exact Bool.false_ne_true)
  have hσ : ∀ i, σ (σ i) = i := fun i => by
    rcases D.hB i with rfl | rfl <;> rcases D.hB a with ha' | ha' <;> rcases D.hB b with hb' | hb' <;> simp_all
  have e1 : ∀ v : B → ℂ, tf χ (v a) (v b) = fun i => v (σ i) := fun v => by funext i; show (if _ then _ else _) = v (if _ then _ else _); split_ifs <;> rfl
  have hfl : ∀ w ∈ RP B, Flm cs χ m R (fun v => Gv cs χ m F ρ Q y k fun i => v (σ i)) w := fun w hw => fl_perm (lin_sys D.C.hR) hσ (Gv_fl D y hk _ fun i => hw _)
  refine ⟨fun v => Gv cs χ m F ρ Q y k fun i => v (σ i), ⟨ODDEND.flatM_of hfl, fun w hw => (hfl w hw).cont.continuousWithinAt, fun w hw e he => (hfl w hw).fr he⟩, fun q hq hpos => ?_⟩
  rw [Hf_view D hK hq hpos hk hy e]
  show _ = Gv cs χ m F ρ Q y k fun i => (fun i => q (l i)) (σ i)
  rw [← e1 fun i => q (l i)]
  rw [lab_SL hM χ D.hst hK.1 hq (hl.1 a) ha, lab_SL hM χ D.hst hK.1 hq (hl.1 b) hb]

/-- **THE FAMILY OF FULL TUBES OVER ALL `m`-CLUSTERS, RANK TWO**: it fits at every wall and it is the explicit belt over each belt cluster -/
theorem fam : FamC χ st m (RotM cs χ m) (FullT cs χ m R) {C | IsCl χ st m C} (Hf cs χ m F ρ Q fn tn) ∧
    ∀ s q, Lab χ st m (Joint χ st m s ∅) q → (∀ a ∈ Joint χ st m s ∅, 0 < (q a).re) → Hf cs χ m F ρ Q fn tn (Joint χ st m s ∅) q = fs cs χ m F ρ Q s fun i => q (jp χ s ∅ i) := by
  refine ⟨⟨fun K hK l hl => tubes D hK hl, fun K hK K' hK' b b' c hW q q' hq hq' h1 h2 hpos h3 h4 => rot_of D.hΦ D.hQe ?_⟩, fun s q => belts D s⟩
  rcases walls2 D.hf D.ht D.hB D.C.hM D.C.ho.pos D.hst hW with ⟨k, hk, e, e', hb, hb', hr, hc⟩ | ⟨e, e', hb, hb', hr, hc⟩
  · have e1 : b.1 + 1 + (k + 1 : ℕ) * (χ.order : ℤ) - 1 - (k + 1 : ℕ) * χ.order = b.1 := by ring
    have e2 : b.1 + 1 + (k + 1 : ℕ) * (χ.order : ℤ) - 1 - k * χ.order = b.1 + χ.order := by push_cast; ring
    refine wall3 D hK hK' hq hq' hpos hk e e' ?_ ?_ ?_ ?_
    · rw [h2 _ hr, hc _ hr]; push_cast; ring
    · rw [e1, e2, ← hb, ← hb']; exact h1
    · rw [e1, ← hb]; exact h3
    · exact h4 _ hr
  · subst e e'
    refine wall4 D b.1 hc hq hq' hpos ?_ ?_ ?_ ?_
    · rw [← hb, ← hb']; exact h1
    · rw [h2 _ hr, ← hb]
    · rw [← hb]; exact h3
    · exact h4 _ hr
end P
end RKB
end

section
open Topology Filter Set

namespace RKB
open _root_.RKB hiding fam oddview rank2_odd tubes
open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.CLSTAB hiding vec
open JOINM
open BASEM BELTM
open _root_.CLENDS (Kc mem_Kc)
open _root_.RAYM (Flm flat_sys)
open _root_.RAY (FlatSys ActSys Pos Tb)
open _root_.ODDEND (roA RP LinSys Fit lin_sys flS KS BC FullT)
open FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE hiding percf unitProof_TUBE wall1 walls
open K1.TUBE

section P
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

open Classical in
theorem rank2_odd (hM : IsIrreducible M) (h2 : Fintype.card B = 2) (ho : Odd m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}
    (hI : ODDPLAN.IsBelts cs χ st m R Hb) : ∃ H, FamC χ st m (RotM cs χ m) (FullT cs χ m R) {C | IsCl χ st m C} H ∧ ∀ s, H (Joint χ st m s ∅) = Hb (Joint χ st m s ∅) := by
  -- the two nodes
  obtain ⟨fn, hf⟩ : ∃ i, χ.colour i = false := by
    obtain ⟨i, hi⟩ := ODDEND.col_ex (cs := cs) hM χ h2.ge 0
    exact ⟨i, by unfold IsPl at hi; simpa using hi⟩
  obtain ⟨tn, ht⟩ : ∃ i, χ.colour i = true := by
    obtain ⟨i, hi⟩ := ODDEND.col_ex (cs := cs) hM χ h2.ge 1
    exact ⟨i, by unfold IsPl at hi; simpa using hi⟩
  have hft : fn ≠ tn := fun h => by rw [h, ht] at hf; exact Bool.noConfusion hf
  have hB : ∀ i : B, i = fn ∨ i = tn := fun i => by
    by_contra h
    push Not at h
    have h3 : ({i, fn, tn} : Finset B).card = 3 := Finset.card_eq_three.2 ⟨i, fn, tn, h.1, h.2, hft, rfl⟩
    have := Finset.card_le_univ ({i, fn, tn} : Finset B)
    omega
  obtain ⟨ω, p, R₀, ψ, Φ, X₀, x, F, ρ, Q, E⟩ := RKTWO.belts_explicit hM h2 ho hst hI ht hf hB
  set t : ℝ := m * Real.pi / 2 with htd
  have hfit : ∀ s : ℤ, Fit Q 1 (Kc χ (decide (s % 2 = 1))) (cM M) (fs cs χ m F ρ Q s) (fs cs χ m F ρ Q (s + 1)) := fun s w hw => by
    have h := RKTWO.given_fit hM ho.pos hst hI E.hΦ E.hQe (f := fun s w => Q t (fs cs χ m F ρ Q s w)) E.hH s w hw
    unfold ODDEND.hat at h ⊢
    rw [← E.hQ.Cadd, add_comm, E.hQ.Cadd] at h
    exact RKTWO.Q_inj E.hQ t h
  have D : Dt cs χ m st ω p R₀ ψ Φ X₀ x F ρ Q fn tn := ⟨E.C, E.hΦ, E.H, E.hρ, E.hρs, E.hQ, E.hQe, hfit, hf, ht, hB, hst⟩
  obtain ⟨hF, hJ⟩ := fam D
  let H : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs := fun C q => if ∃ s, C = Joint χ st m s ∅ then Hb C q else Q t (Hf cs χ m F ρ Q fn tn C q)
  have hH : ∀ C q, Lab χ st m C q → (∀ a ∈ C, 0 < (q a).re) → H C q = Q t (Hf cs χ m F ρ Q fn tn C q) := fun C q hq hpos => by
    show (if _ then _ else _) = _
    split_ifs with h
    · obtain ⟨s, rfl⟩ := h
      rw [E.hH s q hq hpos, hJ s q hq hpos]
    · rfl
  refine ⟨H, ⟨fun C hC l hl => ?_, fun C hC C' hC' b b' c hW q q' hq hq' h1 h2' hpos h3 h4 => ?_⟩, fun s => funext fun q => if_pos ⟨s, rfl⟩⟩
  · obtain ⟨Ψ, h1, h3⟩ := hF.tube C hC l hl
    have hfl : ∀ w ∈ RP B, Flm cs χ m R (fun v => Q t (Ψ v)) w := fun w hw => E.hR _ _ ⟨RP B, ODDEND.RP_open, hw, h1.2⟩
    exact ⟨_, ⟨ODDEND.flatM_of hfl, fun w hw => (hfl w hw).cont.continuousWithinAt, fun w hw e he => (hfl w hw).fr he⟩, fun q hq hpos => (hH C q hq hpos).trans (congrArg (Q t) (h3 q hq hpos))⟩
  · have hp' : ∀ a ∈ C', 0 < (-Complex.I * q' a).re := fun a ha => by
      have e : (-Complex.I * q' a).re = (q' a).im := by simp
      rw [e]
      rw [hW.eq] at ha
      rcases ha with ha | ha
      · exact h4 a ha
      · have hb' : b' ∈ C' := by rw [hW.eq]; exact Or.inr (ODDEND.sl_rfl hM χ hst b')
        have h5 : q' a = q' b' := lab_SL hM χ hst hC'.1 hq' hb' ha
        rw [h5, h1, Complex.neg_im]; linarith
    have hq2 : Lab χ st m C' fun a => -Complex.I * q' a := lab_mI D hq'
    rw [hH C q hq hpos, hH C' _ hq2 hp']
    exact rotm_rot E.hΦ E.hQe t (hF.fit C hC C' hC' b b' c hW q q' hq hq' h1 h2' hpos h3 h4)
end P
end RKB

namespace ODDPLAN
open _root_.ODDPLAN hiding family_of_clusters unitProof_RANK2_odd

/-- **RANK2 AT EVERY ODD LEVEL** -/
theorem unitProof_RANK2_odd : UNIT_RANK2 Odd := fun B W _ _ M _ _ cs hM h2 χ m ho st hst _ R Hb hI => RKB.rank2_odd hM h2 ho hst hI
end ODDPLAN
end
end K1
