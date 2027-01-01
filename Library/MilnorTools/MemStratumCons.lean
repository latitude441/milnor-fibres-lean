/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.CardNNeZero
public import Library.MilnorTools.MonicDegreeOfUniqueTop
public import Library.ParkingComplex.Step61.RankApi
public import Library.MilnorTools.YUEqFixSub
public import Library.MilnorTools.RegionSigns
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step70.Ncp

@[expose] public section

/-!
# The faces of the chamber, the fundamental domain and stabilisers

HAND PROOF. `α_i` are the simple roots, `B` the form, and `C_U` the face of the closed chamber with `B(α_j, p) > 0` for `j ∈ U` and `B(α_j, p) = 0` for `j ∉ U`; `Y_U` is the flat of the equations `B(α_j, y) = 0`, `j ∉ U`.
(1) Each root is `≥ 0` or `≤ 0` in the simple roots (`root_sign`). So the sign of `B(γ, p)` for a root `γ` is the same at all points `p` of `C_U` (`sign_const`), and a root that vanishes at a point of `C_U` vanishes on `Y_U` (`root_supp`): a sum of terms `≥ 0` is `0` only if each term is `0`.
(2) As `B` is positive definite, there is a vector with given values `B(α_i, p)` (`exists_dual`): the linear map to these values is injective, and the dimensions are equal.
(3) Fundamental domain (`fd`). Let `B(ρ, α_i) = 1` for all `i`, and choose `u ∈ W` with `B(ρ, u x)` as large as possible. The comparison with `s_i u` gives `B(α_i, u x) ≥ 0` for all `i`.
(4) Stabiliser (`stab_aux`, `stab`). Let `x` and `w x` be in the closed chamber. Then `w x = x`, and `w` is in the subgroup of the simple reflections that fix `x`. The proof is by induction on the length of `w`.
(5) `map_eq`: if `Y` is a flat, `x = u x₀ ∈ Y` with `x₀ ∈ C_U`, and no root that cuts `Y` vanishes at `x`, then `Y = u Y_U`. By (1), a root that vanishes at `x` vanishes on `u Y_U`, and this gives one inclusion; the other one is the assumption on the roots that cut `Y`.
(6) `fiber_eq`: if all the roots have the same signs at `u p` and at `u' p'`, with the base points `p ∈ C_U`, `p' ∈ C_U'`, then `v = u'⁻¹ u` maps `p` into the closed chamber. By (4), `v p = p`; so `U = U'`, and `v` is a product of simple reflections `s_i`, `i ∉ U`, which fix `Y_U` pointwise.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXP2L6BSAux

open P2L1F F16

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

local notation "S" => Submodule ℝ (B →₀ ℝ)

/-- `Y_U` is a flat. -/
theorem YU_flat (U : Finset B) : P2T1.IsFlat cs (P2L6C.YU cs U) := by
  classical
  refine ⟨(Finset.univ \ U).image cs.simple, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ht
    exact cs.isReflection_simple i
  · ext v
    simp only [P2L6C.YU, Submodule.mem_iInf, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro h t ⟨i, hi, rfl⟩
      exact h i hi
    · intro h i hi
      exact h _ ⟨i, hi, rfl⟩

end HXP2L6BSAux

namespace P2CFD

/-- **Fundamental domain**: every `W`-orbit meets the closed fundamental chamber `{x | ∀ i, 0 ≤ B(α_i, x)}`. -/
def FD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (x : B →₀ ℝ), ∃ u : W, ∀ i : B,
      0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs u x)

end P2CFD

namespace HXP2CFACEAux

open Finset

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "Bf" => F16.CoxeterMatrix.geometricForm M

local notation "α" => F16.simpleRoot

omit [Group W] in
theorem bf_expand (v y : B →₀ ℝ) : Bf v y = v.sum (fun j c => c * Bf (α j) y) := by
  conv_lhs => rw [← Finsupp.sum_single v]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rfl

omit [Group W] in
theorem bf_nonneg (v y : B →₀ ℝ) (hv : ∀ j, 0 ≤ v j) (hy : ∀ j, 0 ≤ Bf (α j) y) : 0 ≤ Bf v y := by
  rw [bf_expand]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hv j) (hy j))

omit [Group W] in
theorem bf_zero_supp (v y : B →₀ ℝ) (hv : ∀ j, 0 ≤ v j) (hy : ∀ j, 0 ≤ Bf (α j) y) (h0 : Bf v y = 0)
    (j : B) (hj : v j ≠ 0) : Bf (α j) y = 0 := by
  rw [bf_expand, Finsupp.sum] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hv k) (hy k))).mp h0
  have := hall j (Finsupp.mem_support_iff.mpr hj)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hj
  · exact h

/-- Every root is nonnegative or nonpositive. -/
theorem root_sign (w : W) (i : B) :
    F16.IsNonneg (σ w (α i)) ∨ F16.IsNonneg (-(σ w (α i))) := by
  rcases cs.length_mul_simple w i with h | h
  · left; exact F16.Glue.nonneg_of_length_lt cs w i (by omega)
  · right
    have h2 : cs.length (w * cs.simple i) < cs.length (w * cs.simple i * cs.simple i) := by
      rw [mul_assoc, cs.simple_mul_simple_self, mul_one]; omega
    have := F16.Glue.nonneg_of_length_lt cs (w * cs.simple i) i h2
    rwa [F16.Glue.geometricRepresentation_mul_simple_simpleRoot] at this

theorem root_sign' {γ : B →₀ ℝ} (hγ : γ ∈ F16.roots cs) :
    ∃ v : B →₀ ℝ, (∀ j, 0 ≤ v j) ∧ (γ = v ∨ γ = -v) := by
  obtain ⟨w, i, rfl⟩ := hγ
  rcases root_sign cs w i with h | h
  · exact ⟨_, h, Or.inl rfl⟩
  · exact ⟨_, h, Or.inr (by rw [neg_neg])⟩

/-- `p` lies in the face `C_U` of the closed chamber. -/
def InC (U : Finset B) (p : B →₀ ℝ) : Prop :=
  ∀ j, (j ∈ U → 0 < Bf (α j) p) ∧ (j ∉ U → Bf (α j) p = 0)

omit [Group W] in
theorem InC.nonneg {U : Finset B} {p : B →₀ ℝ} (hp : InC (M := M) U p) (j : B) : 0 ≤ Bf (α j) p := by
  by_cases hj : j ∈ U
  · exact le_of_lt ((hp j).1 hj)
  · exact le_of_eq ((hp j).2 hj).symm

omit [Group W] in
theorem zero_iff {U : Finset B} {p v : B →₀ ℝ} (hp : InC (M := M) U p) (hv : ∀ j, 0 ≤ v j) :
    Bf v p = 0 ↔ ∀ j ∈ U, v j = 0 := by
  constructor
  · intro h0 j hj
    by_contra hne
    have := bf_zero_supp v p hv hp.nonneg h0 j hne
    exact absurd this (ne_of_gt ((hp j).1 hj))
  · intro h
    rw [bf_expand, Finsupp.sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hj : j ∈ U
    · rw [h j hj, zero_mul]
    · rw [(hp j).2 hj, mul_zero]

/-- Sign constancy on a face `C_U`. -/
theorem sign_const {U : Finset B} {p q γ : B →₀ ℝ} (hp : InC (M := M) U p) (hq : InC (M := M) U q)
    (hγ : γ ∈ F16.roots cs) : SignType.sign (Bf γ p) = SignType.sign (Bf γ q) := by
  obtain ⟨v, hv, hγv⟩ := root_sign' cs hγ
  have key : SignType.sign (Bf v p) = SignType.sign (Bf v q) := by
    have h1 := bf_nonneg v p hv hp.nonneg
    have h2 := bf_nonneg v q hv hq.nonneg
    by_cases hz : ∀ j ∈ U, v j = 0
    · rw [(zero_iff hp hv).mpr hz, (zero_iff hq hv).mpr hz]
    · have hp0 : Bf v p ≠ 0 := fun h => hz ((zero_iff hp hv).mp h)
      have hq0 : Bf v q ≠ 0 := fun h => hz ((zero_iff hq hv).mp h)
      rw [sign_pos (lt_of_le_of_ne h1 (Ne.symm hp0)), sign_pos (lt_of_le_of_ne h2 (Ne.symm hq0))]
  rcases hγv with rfl | rfl
  · exact key
  · simp only [map_neg, LinearMap.neg_apply]
    rw [Left.sign_neg, Left.sign_neg, key]

/-- Root support: a root vanishing at a point of `C_U` vanishes on `Y_U`. -/
theorem root_supp {U : Finset B} {p γ : B →₀ ℝ} (hp : InC (M := M) U p) (hγ : γ ∈ F16.roots cs)
    (h0 : Bf γ p = 0) (y : B →₀ ℝ) (hy : ∀ j, j ∉ U → Bf (α j) y = 0) : Bf γ y = 0 := by
  obtain ⟨v, hv, hγv⟩ := root_sign' cs hγ
  have hv0 : Bf v p = 0 := by
    rcases hγv with rfl | rfl
    · exact h0
    · simpa using h0
  have hz := (zero_iff hp hv).mp hv0
  have hvy : Bf v y = 0 := by
    rw [bf_expand, Finsupp.sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hj : j ∈ U
    · rw [hz j hj, zero_mul]
    · rw [hy j hj, mul_zero]
  rcases hγv with rfl | rfl
  · exact hvy
  · simp [hvy]

include cs in
/-- Positive definiteness gives a point with prescribed values on the simple roots. -/
theorem exists_dual [Fintype B] [Finite W] (c : B → ℝ) : ∃ p : B →₀ ℝ, ∀ i, Bf (α i) p = c i := by
  classical
  let L : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi (fun i => Bf (α i))
  have hL : ∀ v i, L v i = Bf (α i) v := fun v i => rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have hpos := F16.Glue.geometricForm_pos cs v hne
    have hz : ∀ i, Bf (α i) v = 0 := fun i => by rw [← hL, hv]; rfl
    have : Bf v v = 0 := by
      rw [bf_expand, Finsupp.sum]
      exact Finset.sum_eq_zero (fun j _ => by rw [hz j, mul_zero])
    linarith
  have hsurj : Function.Surjective L := by
    have hdim : Module.finrank ℝ (B →₀ ℝ) = Module.finrank ℝ (B → ℝ) := by
      rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨p, hp⟩ := hsurj c
  exact ⟨p, fun i => by rw [← hL, hp]⟩

/-- **Fundamental domain.** -/
theorem fd [Fintype B] [Fintype W] (x : B →₀ ℝ) : ∃ u : W, ∀ i, 0 ≤ Bf (α i) (σ u x) := by
  obtain ⟨ρ, hρ⟩ := exists_dual cs (fun _ => (1 : ℝ))
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ (fun u : W => Bf ρ (σ u x)) Finset.univ_nonempty
  refine ⟨u, fun i => ?_⟩
  have h := hu (cs.simple i * u) (Finset.mem_univ _)
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply,
    map_sub, map_smul, smul_eq_mul] at h
  have hr : Bf ρ (α i) = 1 := by rw [F16.Glue.geometricForm_comm]; exact hρ i
  rw [hr] at h
  linarith

/-- **Stabiliser**, by induction on the length. -/
theorem stab_aux (x : B →₀ ℝ) (hx : ∀ i, 0 ≤ Bf (α i) x) :
    ∀ n, ∀ w : W, cs.length w = n → (∀ i, 0 ≤ Bf (α i) (σ w x)) →
      σ w x = x ∧ w ∈ F16.parabolic cs {i | Bf (α i) x = 0} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn hw
  by_cases h1 : w = 1
  · subst h1
    exact ⟨F16.Glue.geometricRepresentation_one_apply cs x, Subgroup.one_mem _⟩
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one h1
  have hi' : cs.length (w * cs.simple i) < cs.length w := hi
  have hww : w = (w * cs.simple i) * cs.simple i := by
    rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
  have hlen : cs.length (w * cs.simple i) < cs.length (w * cs.simple i * cs.simple i) := by
    rw [← hww]; exact hi'
  have hnn := F16.Glue.nonneg_of_length_lt cs (w * cs.simple i) i hlen
  have hwα : σ w (α i) = -(σ (w * cs.simple i) (α i)) := by
    conv_lhs => rw [hww]
    rw [F16.Glue.geometricRepresentation_mul_simple_simpleRoot]
  have hle : Bf (α i) x ≤ 0 := by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs w (α i) x, hwα, map_neg, LinearMap.neg_apply]
    have := bf_nonneg (σ (w * cs.simple i) (α i)) (σ w x) hnn hw
    linarith
  have h0 : Bf (α i) x = 0 := le_antisymm hle (hx i)
  have hsx : σ (cs.simple i) x = x := by
    rw [F16.Glue.geometricRepresentation_simple_apply, h0]; simp
  have hw'x : σ (w * cs.simple i) x = σ w x := by
    rw [F16.Glue.geometricRepresentation_mul_apply, hsx]
  have hlt : cs.length (w * cs.simple i) < n := hn ▸ hi'
  obtain ⟨e1, e2⟩ := ih _ hlt (w * cs.simple i) rfl (by rw [hw'x]; exact hw)
  refine ⟨by rw [← hw'x]; exact e1, ?_⟩
  rw [hww]
  exact Subgroup.mul_mem _ e2 (F16.Glue.simple_mem_parabolic cs (show i ∈ {i | Bf (α i) x = 0} from h0))

/-- The pointwise fixer of a set as a subgroup. -/
def fixer (S : Set (B →₀ ℝ)) : Subgroup W where
  carrier := {w | ∀ y ∈ S, σ w y = y}
  mul_mem' := by
    intro a b ha hb y hy
    rw [F16.Glue.geometricRepresentation_mul_apply, hb y hy, ha y hy]
  one_mem' := fun y _ => F16.Glue.geometricRepresentation_one_apply cs y
  inv_mem' := by
    intro a ha y hy
    have h := ha y hy
    conv_lhs => rw [← h]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs a y

theorem stab (x : B →₀ ℝ) (hx : ∀ i, 0 ≤ Bf (α i) x) :
    (∀ w : W, (∀ i, 0 ≤ Bf (α i) (σ w x)) → σ w x = x) ∧
      ∀ w : W, σ w x = x ↔ w ∈ F16.parabolic cs {i | Bf (α i) x = 0} := by
  refine ⟨fun w hw => (stab_aux cs x hx _ w rfl hw).1, fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (stab_aux cs x hx _ w rfl (by rw [h]; exact hx)).2
  · have hle : F16.parabolic cs {i | Bf (α i) x = 0} ≤ fixer cs {x} := by
      rw [F16.Glue.parabolic_le_iff]
      intro i hi
      show ∀ y ∈ ({x} : Set (B →₀ ℝ)), σ (cs.simple i) y = y
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [F16.Glue.geometricRepresentation_simple_apply]
      have : Bf (α i) y = 0 := hi
      rw [this]; simp
    exact hle h x rfl

theorem mem_fixer {S : Set (B →₀ ℝ)} {v : W} : v ∈ fixer cs S ↔ ∀ y ∈ S, σ v y = y := Iff.rfl

theorem bf_inv (u : W) (β y : B →₀ ℝ) : Bf (σ u⁻¹ β) y = Bf β (σ u y) := by
  have h := F16.Glue.geometricForm_geometricRepresentation cs u (σ u⁻¹ β) y
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
  exact h.symm

theorem bf_inv' (u : W) (β y : B →₀ ℝ) : Bf (σ u β) y = Bf β (σ u⁻¹ y) := by
  have h := F16.Glue.geometricForm_geometricRepresentation cs u β (σ u⁻¹ y)
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
  exact h

theorem mem_fixSp_simple (i : B) (y : B →₀ ℝ) :
    y ∈ PRINTBR.fixSp cs (cs.simple i) ↔ Bf (α i) y = 0 := by
  unfold PRINTBR.fixSp
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, F16.Glue.geometricRepresentation_simple_apply,
    sub_sub_cancel_left, neg_eq_zero, smul_eq_zero]
  simp [F16.Glue.simpleRoot_ne_zero]

theorem mem_fixSp_conj (w : W) (k : B) (y : B →₀ ℝ) :
    y ∈ PRINTBR.fixSp cs (w * cs.simple k * w⁻¹) ↔ Bf (σ w (α k)) y = 0 := by
  unfold PRINTBR.fixSp
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, F16.Glue.geometricRepresentation_conj_apply,
    sub_sub_cancel_left, neg_eq_zero, smul_eq_zero]
  have hne : σ w (α k) ≠ 0 := F16.Glue.root_ne_zero cs ⟨w, k, rfl⟩
  simp [hne]

theorem mem_YU (U : Finset B) (y : B →₀ ℝ) : y ∈ P2FCS.YU cs U ↔ ∀ i, i ∉ U → Bf (α i) y = 0 := by
  unfold P2FCS.YU
  simp only [Submodule.mem_iInf, mem_fixSp_simple]

theorem flat_mem {Y : Submodule ℝ (B →₀ ℝ)} [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W]
    (hY : P2T1.IsFlat cs Y) {x z : B →₀ ℝ} (hx : x ∈ Y)
    (h : ∀ β ∈ F16.roots cs, Bf β x = 0 → Bf β z = 0) : z ∈ Y := by
  obtain ⟨A, hA, rfl⟩ := hY
  simp only [Submodule.mem_iInf] at hx ⊢
  intro t ht
  obtain ⟨w, k, rfl⟩ := hA t ht
  have hx1 := hx _ ht
  rw [mem_fixSp_conj] at hx1 ⊢
  exact h _ ⟨w, k, rfl⟩ hx1

theorem InC_iff_sign {U : Finset B} {p : B →₀ ℝ} (hp : InC (M := M) U p) (j : B) :
    j ∈ U ↔ SignType.sign (Bf (α j) p) = 1 := by
  by_cases hj : j ∈ U
  · simp only [hj, true_iff]; exact sign_pos ((hp j).1 hj)
  · simp only [hj, false_iff]; rw [(hp j).2 hj, sign_zero]; decide

open Classical in
/-- A point of the face `C_U`. -/
noncomputable def pt [Fintype B] [Finite W] (U : Finset B) : B →₀ ℝ :=
  Classical.choose (exists_dual cs (fun i => if i ∈ U then (1 : ℝ) else 0))

open Classical in
theorem pt_InC [Fintype B] [Finite W] (U : Finset B) : InC (M := M) U (pt cs U) := by
  have h := Classical.choose_spec (exists_dual cs (fun i => if i ∈ U then (1 : ℝ) else 0))
  intro j
  constructor
  · intro hj; rw [pt, h j, if_pos hj]; exact one_pos
  · intro hj; rw [pt, h j, if_neg hj]

theorem pt_mem [Fintype B] [Finite W] (U : Finset B) : pt cs U ∈ P2FCS.YU cs U :=
  (mem_YU cs U _).mpr (fun j hj => (pt_InC cs U j).2 hj)

theorem inY_of [Fintype B] [Finite W] {Y : Submodule ℝ (B →₀ ℝ)} {U : Finset B} {u : W}
    (hm : (P2FCS.YU cs U).map (σ u) = Y) : σ u (pt cs U) ∈ Y := by
  rw [← hm]; exact Submodule.mem_map_of_mem (pt_mem cs U)

theorem gen_of {Y : Submodule ℝ (B →₀ ℝ)} {U : Finset B} {u : W} {p : B →₀ ℝ} (hp : InC (M := M) U p)
    (hm : (P2FCS.YU cs U).map (σ u) = Y) (β : B →₀ ℝ) (hβ : P2FSPL.CutsY cs Y β) : Bf β (σ u p) ≠ 0 := by
  intro h0
  apply hβ.2
  intro z hz
  rw [← hm, Submodule.mem_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [← bf_inv] at h0
  have := root_supp cs hp (F16.Glue.geometricRepresentation_mem_roots cs _ hβ.1) h0 y ((mem_YU cs U y).mp hy)
  rwa [bf_inv] at this

theorem map_eq [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] {Y : Submodule ℝ (B →₀ ℝ)}
    (hY : P2T1.IsFlat cs Y) {x x0 : B →₀ ℝ} {U : Finset B} {u : W}
    (hx0 : InC (M := M) U x0) (hxx : x = σ u x0) (hx : x ∈ Y)
    (hgen : ∀ β, P2FSPL.CutsY cs Y β → Bf β x ≠ 0) : (P2FCS.YU cs U).map (σ u) = Y := by
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply flat_mem cs hY hx
    intro β hβ h0
    rw [hxx, ← bf_inv] at h0
    have := root_supp cs hx0 (F16.Glue.geometricRepresentation_mem_roots cs _ hβ) h0 y ((mem_YU cs U y).mp hy)
    rwa [bf_inv] at this
  · intro hz
    refine ⟨σ u⁻¹ z, (mem_YU cs U _).mpr (fun i hi => ?_), F16.Glue.geometricRepresentation_apply_inv_apply cs u z⟩
    rw [← bf_inv']
    have hroot : σ u (α i) ∈ F16.roots cs := ⟨u, i, rfl⟩
    have h0 : Bf (σ u (α i)) x = 0 := by
      rw [hxx, bf_inv', F16.Glue.geometricRepresentation_inv_apply_apply]; exact (hx0 i).2 hi
    by_contra hne
    exact hgen _ ⟨hroot, fun hall => hne (hall z hz)⟩ h0

theorem fiber_eq [Fintype B] [Fintype W] {U U' : Finset B} {u u' : W}
    (hs : ∀ β ∈ F16.roots cs, SignType.sign (Bf β (σ u (pt cs U))) = SignType.sign (Bf β (σ u' (pt cs U')))) :
    U = U' ∧ u'⁻¹ * u ∈ fixer cs (P2FCS.YU cs U : Set (B →₀ ℝ)) := by
  have hp := pt_InC cs U
  have hp' := pt_InC cs U'
  have hsi : ∀ i, SignType.sign (Bf (α i) (σ (u'⁻¹ * u) (pt cs U))) = SignType.sign (Bf (α i) (pt cs U')) := by
    intro i
    have h := hs (σ u' (α i)) ⟨u', i, rfl⟩
    rw [bf_inv', bf_inv', F16.Glue.geometricRepresentation_inv_apply_apply] at h
    rw [F16.Glue.geometricRepresentation_mul_apply]
    exact h
  have hD : ∀ i, 0 ≤ Bf (α i) (σ (u'⁻¹ * u) (pt cs U)) := by
    intro i
    have h2 : 0 ≤ SignType.sign (Bf (α i) (pt cs U')) := sign_nonneg_iff.mpr (hp'.nonneg i)
    rw [← hsi i] at h2
    exact sign_nonneg_iff.mp h2
  obtain ⟨hfix, hpar⟩ := stab cs (pt cs U) hp.nonneg
  have hv : σ (u'⁻¹ * u) (pt cs U) = pt cs U := hfix _ hD
  have hmem := (hpar (u'⁻¹ * u)).mp hv
  constructor
  · ext j
    rw [InC_iff_sign hp j, InC_iff_sign hp' j, ← hsi j, hv]
  · have hle : F16.parabolic cs {i | Bf (α i) (pt cs U) = 0} ≤ fixer cs (P2FCS.YU cs U : Set (B →₀ ℝ)) := by
      rw [F16.Glue.parabolic_le_iff]
      intro i hi
      rw [mem_fixer]
      intro y hy
      have hiU : i ∉ U := fun h => absurd (show Bf (α i) (pt cs U) = 0 from hi) (ne_of_gt ((hp i).1 h))
      rw [F16.Glue.geometricRepresentation_simple_apply, (mem_YU cs U y).mp hy i hiU]
      simp
    exact hle hmem

end HXP2CFACEAux
