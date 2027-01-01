/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NegativeSimpleNotPos
public import Library.MilnorTools.SupportAddIff

@[expose] public section

/-!
# An order function on the cluster fan

HAND PROOF. (1) A pivot of a set `S` of compatible labels is a label `a ∈ S` with a linear form `d` such that `d(a) = 1`, `d(b) ≤ 0` for the other `b ∈ S`, and `d(b) = 0` if `b` is compatible with `a`. If `-α_i ∈ S`, the negative of the `i`-th coordinate gives a pivot (`pivot_negative`).
If no `-α_i` is in `S`, the piecewise linear map `τ` is linear on `S`, and a pivot of the image is pulled back (`pivot_pull`). Each label comes to a negative simple root after some steps of the rotation, so induction on the number of steps gives a pivot for each nonempty `S` (`exists_pivot`).
(2) `supports_labels`: induction on the number of labels. Remove a pivot `a`. Take values `v` and forms `l_C` for the remaining set. Choose a large value at `a`, and add the correct multiple of `d` to `l_C` for each `C` that contains `a`.
Then `l_C(b) = v(b)` for `b ∈ C` and `l_C(b) < v(b)` for `b ∉ C`. (3) `support_points`: the invariant form changes each `l_C` into a point `p_C`. (4) `positive_carrier`: each vector `x` is a positive combination of the rays of one face `T`.
(5) `maximizer_iff`: compare the pairings `(p_D, x)` term by term on `T`. The point `p_C` gives the maximum exactly if `T ⊆ C`, that is, if `x` lies in the cone of `C`. (6) `order_function`: so `x ↦ max_C (p_C, x)` is an order function of the fan.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace ORDF

def UNIT_ORDF : Prop := THMT.ORDERFN

end ORDF

namespace HXORDFAux

open F1 F16 F18 HXRF

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor)

local notation "V" => (Q.B →₀ ℝ)

abbrev FaceOf (Q : CoxFactor) := ↥(gammaC Q.chi)

local notation "Face" => FaceOf Q

/-- A linear form that singles out one ray and vanishes on its compatible neighbours. -/
def HasPivot (S : Finset V) : Prop :=
  ∃ a ∈ S, ∃ d : V →ₗ[ℝ] ℝ, d a = 1 ∧
    ∀ b ∈ S, b ≠ a → d b ≤ 0 ∧ (Compat Q.chi a b → d b = 0)

theorem pivot_negative {S : Finset V} (hS : S ⊆ aPos Q.cs) {i : Q.B}
    (hi : -simpleRoot i ∈ S) : HasPivot Q S := by
  classical
  refine ⟨_, hi, -Finsupp.lapply (R := ℝ) i, ?_, ?_⟩
  · simp [simpleRoot]
  · intro b hb hne
    change -b i ≤ 0 ∧ (Compat Q.chi (-simpleRoot i) b → -b i = 0)
    exact ⟨neg_nonpos.mpr (HXU06.U06dAux.coord_nonneg Q (hS hb) i hne),
      fun hc => neg_eq_zero.mpr ((F49.C1Api.compat_neg_simple Q.cs Q.chi i b (hS hb)).mp hc)⟩

theorem tau_image_labels (e : Bool) {S : Finset V} (hS : S ⊆ aPos Q.cs) :
    S.image (F49.tauC Q.chi e) ⊆ aPos Q.cs := by
  rintro _ hb
  obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hb
  exact (F49.BaseApi.tau_aPos16 Q.cs Q.chi).1 e b (hS hbS)

theorem pivot_pull (e : Bool) {S : Finset V} (hS : S ⊆ aPos Q.cs)
    (h : HasPivot Q (S.image (F49.tauC Q.chi e))) : HasPivot Q S := by
  classical
  by_cases hn : ∃ i : Q.B, -simpleRoot i ∈ S
  · obtain ⟨i,hi⟩ := hn
    exact pivot_negative Q hS hi
  have lin (a : V) (ha : a ∈ S) :
      F49.tauC Q.chi e a = grp Q (Q.chi.prod e) a := by
    apply ite_eq_right
    rintro ⟨i, _, rfl⟩
    exact hn ⟨i,ha⟩
  obtain ⟨v, hv, d, hd, hrest⟩ := h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  refine ⟨a, ha, d.comp (grp Q (Q.chi.prod e)), ?_, ?_⟩
  · simpa only [LinearMap.comp_apply, ← lin a ha] using hd
  · intro b hb hba
    have neq : F49.tauC Q.chi e b ≠ F49.tauC Q.chi e a := by
      intro hh
      have inv := (F49.BaseApi.tau_eq16 Q.cs Q.chi).2.2.2
      have eq := congrArg (F49.tauC Q.chi e) hh
      exact hba (by simpa only [inv e b (hS hb), inv e a (hS ha)] using eq)
    obtain ⟨hle, hz⟩ := hrest _ (Finset.mem_image_of_mem _ hb) neq
    change d (grp Q (Q.chi.prod e) b) ≤ 0 ∧ _
    rw [← lin b hb]
    refine ⟨hle, fun hc => ?_⟩
    change d (grp Q (Q.chi.prod e) b) = 0
    rw [← lin b hb]
    exact hz (HXU06.U06rAux.tau_compat Q e ⟨a,hS ha⟩ ⟨b,hS hb⟩ hc)

theorem pivot_of_iterate (k : ℕ) {S : Finset V} (hS : S ⊆ aPos Q.cs) {a : V}
    (ha : a ∈ S) {i : Q.B} (hit : (Rphi Q.chi)^[k] a = -simpleRoot i) :
    HasPivot Q S := by
  classical
  induction k generalizing S a with
  | zero =>
    change a = -simpleRoot i at hit
    exact pivot_negative Q hS (hit ▸ ha)
  | succ k ih =>
    apply pivot_pull Q false hS
    apply pivot_pull Q true (tau_image_labels Q false hS)
    apply ih (tau_image_labels Q true (tau_image_labels Q false hS))
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha))
    simpa only [Function.iterate_succ_apply, (F49.BaseApi.tau_eq16 Q.cs Q.chi).2.1] using hit

theorem exists_pivot {S : Finset V} (hS : S ⊆ aPos Q.cs) (hne : S.Nonempty) :
    HasPivot Q S := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨k,i,hit⟩ := (F49.rot_neg Q.cs Q.chi).1 a (hS ha)
  exact pivot_of_iterate Q k hS ha hit

/-- Support values and one certifying functional per face, restricted to S. -/
def Supports (S : Finset V) : Prop :=
  ∃ (v : V → ℝ) (l : Face → (V →ₗ[ℝ] ℝ)), ∀ (C : Face) (b : V), b ∈ S →
    (b ∈ C.val → l C b = v b) ∧ (b ∉ C.val → l C b < v b)

theorem supports_labels (S : Finset V) (hS : S ⊆ aPos Q.cs) : Supports Q S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, 0, by simp⟩
    obtain ⟨a, ha, d, hd, hrest⟩ := exists_pivot Q hS hne
    obtain ⟨v,l,h⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
      (fun _ hb => hS (Finset.mem_of_mem_erase hb))
    let M := 1 + ∑ C : Face, |l C a|
    have hM (C : Face) : l C a < M := by
      have hb := Finset.single_le_sum (f := fun D : Face => |l D a|)
        (fun D _ => abs_nonneg _) (Finset.mem_univ C)
      change l C a < 1 + ∑ D : Face, |l D a|
      linarith only [hb, le_abs_self (l C a)]
    let L (C : Face) : V →ₗ[ℝ] ℝ :=
      if a ∈ C.val then l C + (M - l C a) • d else l C
    refine ⟨fun b => if b = a then M else v b, L, ?_⟩
    intro C b hb
    by_cases he : b = a
    · subst b
      simp only [ite_true]
      constructor
      · intro hC
        simp [L,hC,hd]
      · intro hC
        simpa [L,hC] using hM C
    · simp only [he, ite_false]
      have old := h C b (Finset.mem_erase.mpr ⟨he,hb⟩)
      by_cases hC : a ∈ C.val
      · have step := hrest b hb he
        have eval : L C b = l C b + (M-l C a) * d b := by simp [L,hC]
        rw [eval]
        constructor
        · intro hbc
          have hc := ((F16.CpfApi.mem_gammaC_iff Q.chi C.val).mp C.prop).2 a hC b hbc (Ne.symm he)
          simp [step.2 hc, old.1 hbc]
        · intro hbc
          have hcorr := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hM C).le) step.1
          linarith only [hcorr, old.2 hbc]
      · simpa [L,hC] using old

theorem point_of_form (l : V →ₗ[ℝ] ℝ) : ∃ p : V, ∀ x, bf Q p x = l x := by
  classical
  refine ⟨∑ i : Q.B, l (simpleRoot i) • omegaV Q i, fun x => ?_⟩
  rw [U09b2Aux.pair_comm]
  unfold bf
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  change ∑ i, l (simpleRoot i) * bf Q x (omegaV Q i) = l x
  simp only [U09b2Aux.omega_pair]
  have decomp : ∑ i : Q.B, x i • (simpleRoot i : V) = x :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr x
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using congrArg l decomp

theorem support_points : ∃ (p : Face → V) (v : V → ℝ),
    ∀ (C : Face) (b : V), b ∈ aPos Q.cs →
      (b ∈ C.val → bf Q (p C) (lam Q b) = v b) ∧
      (b ∉ C.val → bf Q (p C) (lam Q b) < v b) := by
  classical
  obtain ⟨v,l,h⟩ := supports_labels Q (aPos Q.cs) (fun _ hb => hb)
  let E := HXU06.U06dAux.lamE Q
  choose p hp using fun C : Face => point_of_form Q ((l C).comp E.symm.toLinearMap)
  refine ⟨p,v,fun C b hb => ?_⟩
  have he : bf Q (p C) (lam Q b) = l C b := by
    change bf Q (p C) (E b) = _
    rw [hp]
    simp
  rw [he]
  exact h C b hb

theorem positive_carrier (x : V) :
    ∃ T : Face, ∃ t : V → ℝ, (∀ b ∈ T.val, 0 < t b) ∧
      ∑ b ∈ T.val, t b • lam Q b = x := by
  let E := HXU06.U06dAux.lamE Q
  obtain ⟨T,hT,t,ht,he⟩ := U22tAux.gammaC_positive_expansion3 Q (E.symm x)
  refine ⟨⟨T,hT⟩,t,ht,?_⟩
  change ∑ b ∈ T, t b • E b = x
  simpa only [map_sum, map_smul, LinearEquiv.apply_symm_apply] using congrArg E he

theorem cone_mono {A B : Finset V} (h : A ⊆ B) {x : V} (hx : x ∈ THMT.LCone Q A) :
    x ∈ THMT.LCone Q B := by
  classical
  obtain ⟨t,ht,he⟩ := hx
  refine ⟨fun b => if b ∈ A then t b else 0, fun b _ => ?_, ?_⟩
  · by_cases hb : b ∈ A
    · simpa [hb] using ht b hb
    · simp [hb]
  · have hf : B.filter (· ∈ A) = A := by ext b; simp only [Finset.mem_filter]; exact ⟨And.right,fun hb => ⟨h hb,hb⟩⟩
    calc
      x = ∑ b ∈ B.filter (· ∈ A), t b • lam Q b := by rwa [hf]
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b ∈ A <;> simp [hb]

theorem form_sum (z : V) (S : Finset V) (t : V → ℝ) :
    bf Q z (∑ b ∈ S, t b • lam Q b) = ∑ b ∈ S, t b * bf Q z (lam Q b) := by
  simp [bf, smul_eq_mul]

theorem maximizer_iff (p : Face → V)
    (ray_le : ∀ (C T : Face) b, b ∈ T.val → bf Q (p C) (lam Q b) ≤ bf Q (p T) (lam Q b))
    (ray_lt : ∀ (C T : Face) b, b ∈ T.val → b ∉ C.val →
      bf Q (p C) (lam Q b) < bf Q (p T) (lam Q b))
    (C : Face) (x : V) :
    (∀ D : Face, bf Q (p D) x ≤ bf Q (p C) x) ↔ x ∈ THMT.LCone Q C.val := by
  classical
  constructor
  · intro hmax
    obtain ⟨T,t,ht,he⟩ := positive_carrier Q x
    have hsub : T.val ⊆ C.val := by
      intro b hb
      by_contra hbc
      have hm := hmax T
      rw [← he, form_sum, form_sum] at hm
      apply (not_lt_of_ge hm)
      apply Finset.sum_lt_sum
      · exact fun a ha => mul_le_mul_of_nonneg_left (ray_le C T a ha) (ht a ha).le
      · exact ⟨b,hb,mul_lt_mul_of_pos_left (ray_lt C T b hb hbc) (ht b hb)⟩
    exact cone_mono Q hsub ⟨t,fun b hb => (ht b hb).le,he.symm⟩
  · rintro ⟨t,ht,he⟩ D
    rw [he,form_sum,form_sum]
    exact Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (ray_le D C b hb) (ht b hb)

theorem order_function : THMT.ORDERFN := by
  classical
  intro Q
  obtain ⟨p,v,h⟩ := support_points Q
  have strict (C T : ↥(gammaC Q.chi)) b (hb : b ∈ T.val) (hn : b ∉ C.val) :
      bf Q (p C) (lam Q b) < bf Q (p T) (lam Q b) := by
    have hap := ((F16.CpfApi.mem_gammaC_iff Q.chi T.val).mp T.prop).1 hb
    rw [(h T b hap).1 hb]
    exact (h C b hap).2 hn
  have weak (C T : ↥(gammaC Q.chi)) b (hb : b ∈ T.val) :
      bf Q (p C) (lam Q b) ≤ bf Q (p T) (lam Q b) := by
    by_cases hc : b ∈ C.val
    · have hap := ((F16.CpfApi.mem_gammaC_iff Q.chi T.val).mp T.prop).1 hb
      rw [(h T b hap).1 hb, (h C b hap).1 hc]
    · exact (strict C T b hb hc).le
  refine ⟨Finset.univ.image p,fun x y => ?_⟩
  constructor
  · rintro ⟨z,hz,hm⟩
    obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp hz
    have hD (D : ↥(gammaC Q.chi)) := hm (p D) (Finset.mem_image_of_mem p (Finset.mem_univ D))
    exact ⟨C.val,C.prop,(maximizer_iff Q p weak strict C x).mp (fun D => (hD D).1),
      (maximizer_iff Q p weak strict C y).mp (fun D => (hD D).2)⟩
  · rintro ⟨T,hT,hx,hy⟩
    let C : ↥(gammaC Q.chi) := ⟨T,hT⟩
    refine ⟨p C,Finset.mem_image_of_mem _ (Finset.mem_univ C),?_⟩
    intro z hz
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(maximizer_iff Q p weak strict C x).mpr hx D, (maximizer_iff Q p weak strict C y).mpr hy D⟩

end HXORDFAux

theorem ORDF.unitProof_ORDF : ORDF.UNIT_ORDF := by
  exact HXORDFAux.order_function
