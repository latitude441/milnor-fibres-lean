/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.GammaPEqGammaMSwap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A vector is the difference of two colour actions on its weight vector

HAND PROOF. `c_b` is the product of the simple reflections of the colour `b`, and `λ(v) = ∑_i ε_i v_i ω_i` with the sign `ε_i` of the colour of `i`. The claim (`colour_difference`) is `c_0 λ(v) - c_1 λ(v) = v`, with `c_0` for the colour `false`. (1) `orbit_sum_zero`: let
`A = ∑_(w ∈ W) w`. Then `A = A s_i`, so `A α_i = A (s_i α_i) = -A α_i = 0` for each `i`, and `A = 0`. (2) `radical_zero`: if `x` is orthogonal to each simple root, then each `w` fixes `x`, so `|W| x = A x = 0` and `x = 0`. (3) `fund_pair`: by (2) the map
`x ↦ (G(α_j, x))_j` is injective, so it is bijective, and the vectors `ω_i` with `2 G(α_j, ω_i) = δ_ij` exist. (4) `colour_fund`: `s_j ω_i = ω_i` for `j ≠ i` and `s_i ω_i = ω_i - α_i`. The reflections of one colour commute, so `c_b ω_i` is `ω_i - α_i` when `i` has the colour `b`,
and `ω_i` when not. (5) So `c_0 ω_i - c_1 ω_i` is `-α_i` for the colour `false` and `α_i` for the colour `true`, which is `ε_i α_i`. As `ε_i² = 1`, the sum over `i` of `v_i ε_i` times this is `∑ v_i α_i = v`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXP1L61Aux

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private noncomputable abbrev act := CoxeterSystem.geometricRepresentation cs

private noncomputable abbrev form (M : CoxeterMatrix B) := CoxeterMatrix.geometricForm M

private theorem act_mul (g h : W) (x : B →₀ ℝ) :
    act cs (g * h) x = act cs g (act cs h x) := by rw [map_mul]; rfl

private theorem act_one (x : B →₀ ℝ) : act cs 1 x = x := by rw [map_one]; rfl

private theorem act_simple (i : B) (x : B →₀ ℝ) :
    act cs (cs.simple i) x = x - (2 * form M (simpleRoot i) x) • simpleRoot i := by
  change F2.CoxGeom.CoxeterSystem.geometricRepresentation cs _ _ = _
  rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple]
  exact F2.CoxGeom.CoxeterMatrix.geometricReflection_apply M i x

private theorem form_self_simple (i : B) : form M (simpleRoot i) (simpleRoot i) = 1 :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i

private theorem form_symm (x y : B →₀ ℝ) : form M x y = form M y x :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_comm M x y

/-- The orbit sum of each simple root is zero by right multiplication by its reflection. -/
private theorem orbit_sum_zero [Fintype W] (x : B →₀ ℝ) :
    (∑ w : W, act cs w x) = 0 := by
  classical
  let A : Module.End ℝ (B →₀ ℝ) := ∑ w : W, act cs w
  have hA (i : B) : A (simpleRoot i) = 0 := by
    have hs : act cs (cs.simple i) (simpleRoot i) = -simpleRoot i := by
      rw [act_simple, form_self_simple]; module
    have he : A (simpleRoot i) = -A (simpleRoot i) := calc
      A (simpleRoot i) = ∑ w : W, act cs (w * cs.simple i) (simpleRoot i) := by
        simp only [A, LinearMap.sum_apply]
        exact (Fintype.sum_equiv (Equiv.mulRight (cs.simple i)) _ _ (fun _ => rfl)).symm
      _ = -A (simpleRoot i) := by
        simp only [act_mul, hs, map_neg, A, LinearMap.sum_apply, Finset.sum_neg_distrib]
    exact Finsupp.ext fun j => by
      have h := congrArg (fun v : B →₀ ℝ => v j) he
      change A (simpleRoot i) j = -A (simpleRoot i) j at h
      change A (simpleRoot i) j = 0
      linarith
  have hz : A = 0 := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    exact hA i
  simpa only [A, LinearMap.sum_apply, LinearMap.zero_apply] using LinearMap.congr_fun hz x

include cs in
private theorem radical_zero [Finite W] (x : B →₀ ℝ)
    (h : ∀ i, form M (simpleRoot i) x = 0) : x = 0 := by
  classical
  let _ := Fintype.ofFinite W
  have hf (w : W) : act cs w x = x := by
    apply cs.simple_induction_left w
    · exact act_one cs x
    · intro u i hu
      rw [act_mul, hu, act_simple, h i]; simp
  have he := orbit_sum_zero cs x
  simp only [hf, Finset.sum_const, Finset.card_univ] at he
  exact (smul_eq_zero.mp (show (Fintype.card W : ℝ) • x = 0 by exact_mod_cast he)).resolve_left
    (by exact_mod_cast Fintype.card_ne_zero)

open Classical in
include cs in
private theorem fund_pair [Fintype B] [Finite W] (i j : B) :
    2 * form M (simpleRoot j) (TWM.fundW M i) = if j = i then 1 else 0 := by
  classical
  let e := Finsupp.linearEquivFunOnFinite ℝ ℝ B
  let c : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun j => form M (simpleRoot j)
  have hc : Function.Injective c := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x h => radical_zero cs x (fun k => congrFun h k)
  let g := c.comp e.symm.toLinearMap
  have hg : Function.Injective g := fun _ _ h => e.symm.injective (hc h)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.1 hg) (fun k => if k = i then 1/2 else 0)
  have hspec : ∃ y : B →₀ ℝ, ∀ k, TWM.corootPair M y k = if k = i then 1 else 0 := by
    refine ⟨e.symm v, fun k => ?_⟩
    have hk : form M (simpleRoot k) (e.symm v) = _ := congrFun hv k
    change 2 * form M (e.symm v) (simpleRoot k) / form M (simpleRoot k) (simpleRoot k) = _
    rw [form_self_simple, div_one, form_symm, hk]
    split <;> norm_num
  have h := (Classical.epsilon_spec hspec) j
  change 2 * form M (TWM.fundW M i) (simpleRoot j) / form M (simpleRoot j) (simpleRoot j) = _ at h
  rwa [form_self_simple, div_one, form_symm] at h

private theorem prod_fixes (s : Finset B) (comm : (s : Set B).Pairwise (Function.onFun Commute cs.simple))
    (x : B →₀ ℝ) (h : ∀ i ∈ s, act cs (cs.simple i) x = x) :
    act cs (s.noncommProd cs.simple comm) x = x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, act_mul,
      ih _ (fun k hk => h k (Finset.mem_insert_of_mem hk))]
    exact h i (Finset.mem_insert_self _ _)

private theorem colour_fund [Fintype B] [Finite W] (χ : Bicolouring cs) (b : Bool) (i : B) :
    act cs (χ.prod b) (TWM.fundW M i) =
      if χ.colour i = b then TWM.fundW M i - simpleRoot i else TWM.fundW M i := by
  classical
  let s := Finset.univ.filter fun j => χ.colour j = b
  have hc : (s : Set B).Pairwise (Function.onFun Commute cs.simple) :=
    fun j hj k hk _ => χ.comm j k ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
  have hout (j : B) (hj : j ≠ i) : act cs (cs.simple j) (TWM.fundW M i) = TWM.fundW M i := by
    rw [act_simple, fund_pair cs i j]; simp [hj]
  change act cs (s.noncommProd cs.simple hc) _ = _
  by_cases hi : χ.colour i = b
  · have hm : i ∈ s := by simp [s, hi]
    rw [ite_eq_left hi, ← Finset.mul_noncommProd_erase s hm cs.simple hc, act_mul]
    have he : act cs ((s.erase i).noncommProd cs.simple (hc.mono (Finset.erase_subset i s))) (TWM.fundW M i) = TWM.fundW M i :=
      prod_fixes cs (s.erase i) (hc.mono (Finset.erase_subset i s)) _ (fun j hj => hout j (Finset.mem_erase.mp hj).1)
    rw [he, act_simple, fund_pair cs]
    simp
  · rw [ite_eq_right hi]
    exact prod_fixes cs _ _ _ (fun j hj => hout j (fun h => hi (h ▸ (Finset.mem_filter.mp hj).2)))

/-- Subtracting the two colour actions on the signed fundamental-weight expansion recovers the root. -/
theorem colour_difference [Fintype B] [Finite W] (χ : Bicolouring cs) (v : B →₀ ℝ) :
    act cs (χ.prod false) (TWU.lamV χ v) - act cs (χ.prod true) (TWU.lamV χ v) = v := by
  classical
  simp only [TWU.lamV, Finsupp.sum, map_sum, map_smul, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ v.support, Finsupp.single i (v i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [colour_fund, colour_fund]
      cases hi : χ.colour i <;> simp [TWU.epsCol, hi, smul_sub, simpleRoot]
    _ = v := Finsupp.sum_single v

end HXP1L61Aux
