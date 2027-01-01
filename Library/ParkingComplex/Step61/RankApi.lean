/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step53.Shared
public import Library.MilnorBase.RootSystem.Fixer
public import Library.ParkingComplex.Step18.Main
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step16.MainOpt
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step49.Main

@[expose] public section

/-!
# The dimension of a fixed space, and the rotation as a piecewise linear map

HAND PROOF. (1) The vectors fixed by the conjugate `z W_K z⁻¹` of a parabolic subgroup are those orthogonal to the roots `z α_k`, `k ∈ K`, by the
formula for the reflection `z s_k z⁻¹`. These roots are linearly independent and the form is not degenerate, so the fixed space has dimension `n -
|K|` (`finrank_fixSub_conj_parabolic`). (2) The product `c_ε` of one colour sends a positive root `a` that is not a simple root of this colour to a
positive root (`prodX_pos`): a root has all coordinates `≥ 0` or all `≤ 0`. If `a` has a positive coordinate at a node of the other colour, this
coordinate does not change. If not, `a` has coordinates only at nodes of the colour `ε`, which are pairwise orthogonal, and then `a` is one of these
simple roots. (3) For each colour define a piecewise linear map: replace the negative coordinates of the other colour by `0`, apply `c_ε`, and add the
removed part again. It is an involution. On the almost positive roots, the product of the two maps is the rotation `R` (`rpl_eq`, by the cases of the
definition of `R`). So `R` sends almost positive roots to almost positive roots, and it is injective there.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F61

open F53

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace RankApi

section LinAlg

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B}

/-- The vectors fixed by every element of a subgroup `H`, as a submodule. -/
def fixSub (cs : CoxeterSystem M W) (H : Subgroup W) : Submodule ℝ (B →₀ ℝ) where
  carrier := {v | ∀ w ∈ H, F16.CoxeterSystem.geometricRepresentation cs w v = v}
  add_mem' := by
    intro a b ha hb w hw
    rw [map_add, ha w hw, hb w hw]
  zero_mem' := by
    intro w _
    exact map_zero _
  smul_mem' := by
    intro c a ha w hw
    rw [map_smul, ha w hw]

theorem mem_fixSub (cs : CoxeterSystem M W) (H : Subgroup W) (v : B →₀ ℝ) :
    v ∈ fixSub cs H ↔ ∀ w ∈ H, F16.CoxeterSystem.geometricRepresentation cs w v = v := Iff.rfl

/-- The stabiliser of a vector, as a subgroup. -/
def vecStab (cs : CoxeterSystem M W) (v : B →₀ ℝ) : Subgroup W where
  carrier := {w | F16.CoxeterSystem.geometricRepresentation cs w v = v}
  one_mem' := F16.Glue.geometricRepresentation_one_apply cs v
  mul_mem' := by
    intro a b ha hb
    change F16.CoxeterSystem.geometricRepresentation cs a v = v at ha
    change F16.CoxeterSystem.geometricRepresentation cs b v = v at hb
    change F16.CoxeterSystem.geometricRepresentation cs (a * b) v = v
    rw [F16.Glue.geometricRepresentation_mul_apply, hb, ha]
  inv_mem' := by
    intro a ha
    change F16.CoxeterSystem.geometricRepresentation cs a v = v at ha
    change F16.CoxeterSystem.geometricRepresentation cs a⁻¹ v = v
    conv_lhs => rw [← ha]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs a v

/-- The reflection formula for a conjugate of a simple reflection:
`σ(z s_k z⁻¹) v = v - 2 B(σ(z) α_k, v) σ(z) α_k`. -/
theorem conj_simple_apply (cs : CoxeterSystem M W) (z : W) (k : B) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (z * cs.simple k * z⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (F16.CoxeterSystem.geometricRepresentation cs z (simpleRoot k)) v) •
        F16.CoxeterSystem.geometricRepresentation cs z (simpleRoot k) := by
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_simple_apply]
  set u := F16.CoxeterSystem.geometricRepresentation cs z⁻¹ v with hu
  have hv : v = F16.CoxeterSystem.geometricRepresentation cs z u := by
    rw [hu, F16.Glue.geometricRepresentation_apply_inv_apply]
  rw [map_sub, map_smul]
  have hB : CoxeterMatrix.geometricForm M (simpleRoot k) u =
      CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs z (simpleRoot k)) v := by
    rw [hv, F16.Glue.geometricForm_geometricRepresentation]
  rw [hB, ← hv]

theorem root_ne_zero (cs : CoxeterSystem M W) (z : W) (k : B) :
    F16.CoxeterSystem.geometricRepresentation cs z (simpleRoot k) ≠ 0 := by
  intro h
  have := F16.Glue.geometricForm_root_self cs z k
  rw [h] at this
  simp at this

/-- The fixed space of `z W_K z⁻¹` is cut out by `B(σ(z) α_k, ·) = 0`, `k ∈ K`. -/
theorem mem_fixSub_conj_parabolic (cs : CoxeterSystem M W) (z : W) (K : Set B) (v : B →₀ ℝ) :
    v ∈ fixSub cs ((F16.parabolic cs K).map (MulAut.conj z).toMonoidHom) ↔
      ∀ k ∈ K, CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs z (simpleRoot k)) v = 0 := by
  constructor
  · intro h k hk
    have hmem : z * cs.simple k * z⁻¹ ∈
        (F16.parabolic cs K).map (MulAut.conj z).toMonoidHom := by
      refine ⟨cs.simple k, Subgroup.subset_closure ⟨k, hk, rfl⟩, ?_⟩
      simp [MulAut.conj_apply]
    have h1 := h _ hmem
    rw [conj_simple_apply] at h1
    have h2 := sub_eq_self.mp h1
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 (root_ne_zero cs z k)
  · intro h
    have hle : (F16.parabolic cs K).map (MulAut.conj z).toMonoidHom ≤ vecStab cs v := by
      rw [Subgroup.map_le_iff_le_comap]
      unfold F16.parabolic
      rw [Subgroup.closure_le]
      rintro _ ⟨k, hk, rfl⟩
      change F16.CoxeterSystem.geometricRepresentation cs (z * cs.simple k * z⁻¹) v = v
      rw [conj_simple_apply, h k hk]
      simp
    intro w hw
    exact hle hw

end LinAlg

section Dim

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem form_nondeg (cs : CoxeterSystem M W) : (CoxeterMatrix.geometricForm M).Nondegenerate := by
  have sep : ∀ x : B →₀ ℝ, (∀ y, CoxeterMatrix.geometricForm M x y = 0) → x = 0 := by
    intro x hx
    by_contra hne
    have h := F8.geometricForm_pos cs x hne
    have h0 : CoxeterMatrix.geometricForm M x x = 0 := hx x
    exact absurd h (by rw [show F8.CoxeterMatrix.geometricForm M x x = 0 from h0]; exact lt_irrefl _)
  refine ⟨sep, fun y hy => sep y (fun x => ?_)⟩
  rw [F16.Glue.geometricForm_comm]
  exact hy x

/-- **R1.** The fixed space of `z W_K z⁻¹` has dimension `|B| - |K|`. -/
theorem finrank_fixSub_conj_parabolic (cs : CoxeterSystem M W) (z : W) (K : Finset B) :
    Module.finrank ℝ (fixSub cs ((F16.parabolic cs (K : Set B)).map (MulAut.conj z).toMonoidHom)) =
      Fintype.card B - K.card := by
  let f : K → (B →₀ ℝ) := fun k => F16.CoxeterSystem.geometricRepresentation cs z (simpleRoot k.1)
  have hli : LinearIndependent ℝ f := by
    have h0 : LinearIndependent ℝ (fun i : B => (Finsupp.single i (1 : ℝ) : B →₀ ℝ)) := by
      have := (Finsupp.basisSingleOne (R := ℝ) (ι := B)).linearIndependent
      simpa using this
    have h1 : LinearIndependent ℝ (fun k : K => (simpleRoot k.1 : B →₀ ℝ)) :=
      h0.comp (fun k : K => k.1) Subtype.val_injective
    exact h1.map' (F16.CoxeterSystem.geometricRepresentation cs z)
      (LinearMap.ker_eq_bot.2 (F16.Glue.geometricRepresentation_apply_injective cs z))
  have heq : fixSub cs ((F16.parabolic cs (K : Set B)).map (MulAut.conj z).toMonoidHom) =
      (CoxeterMatrix.geometricForm M).orthogonal (Submodule.span ℝ (Set.range f)) := by
    ext v
    rw [mem_fixSub_conj_parabolic, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h n hn
      induction hn using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact h k.1 k.2
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
    · intro h k hk
      exact h (f ⟨k, hk⟩) (Submodule.subset_span ⟨_, rfl⟩)
  rw [heq, LinearMap.BilinForm.finrank_orthogonal (form_nondeg cs), Module.finrank_finsupp_self,
    finrank_span_eq_card hli, Fintype.card_coe]

end Dim

namespace IndepAux

section Lin

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B}

omit [Fintype B] [DecidableEq B] in
/-- Expansion of the canonical form in its first argument along the simple roots. -/
theorem formX_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

omit [DecidableEq B] in
theorem prodX_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) v =
      v - ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = ε),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot l) v) • simpleRoot l :=
  F9.Bic.prod_apply' cs (F16.Glue.toF9 χ) ε v

/-- Coordinates of `σ(c_ε) v`: only the coordinates of colour `ε` move. -/
theorem prodX_coord (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) (m : B) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) v m =
      if χ.colour m = ε then v m - 2 * CoxeterMatrix.geometricForm M (simpleRoot m) v else v m := by
  rw [prodX_apply, Finsupp.sub_apply, Finset.sum_apply']
  simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

theorem prodX_coord_other (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) {m : B}
    (hm : χ.colour m ≠ ε) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) v m = v m := by
  rw [prodX_coord, ite_eq_right hm]

/-- `σ(c_ε) α_l = -α_l` for `l` of colour `ε`. -/
theorem prodX_simple_self (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) {l : B}
    (hl : χ.colour l = ε) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) (simpleRoot l) = -simpleRoot l := by
  ext m
  rw [prodX_coord]
  split_ifs with hm
  · by_cases hml : m = l
    · subst hml
      rw [F16.Glue.geometricForm_simpleRoot_self]
      simp [simpleRoot]
      norm_num
    · rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hml (hm.trans hl.symm)]
      simp [simpleRoot, Ne.symm hml]
  · have hml : l ≠ m := fun h => hm (h ▸ hl)
    simp [simpleRoot, hml]

omit [DecidableEq B] in
/-- `c_ε` is an involution on `V`. -/
theorem prodX_invol (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply]
  have h : χ.prod ε * χ.prod ε = 1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) ε
  rw [h, F16.Glue.geometricRepresentation_one_apply]

omit [Fintype B] in
theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (l : B) :
    simpleRoot l ∈ positiveRoots cs := by
  refine ⟨F16.Glue.simpleRoot_mem_roots cs l, fun m => ?_⟩
  simp only [simpleRoot, Finsupp.single_apply]
  split_ifs <;> norm_num

omit [Fintype B] in
theorem neg_simpleRoot_ne_simpleRoot (l i : B) : -simpleRoot l ≠ simpleRoot i := by
  intro h
  have := congrArg (fun v : B →₀ ℝ => v l) h
  simp only [Finsupp.neg_apply, simpleRoot, Finsupp.single_apply] at this
  split_ifs at this <;> norm_num at this

omit [Fintype B] [DecidableEq B] in
theorem simpleRoot_injective : Function.Injective (simpleRoot : B → B →₀ ℝ) := by
  intro i j h
  exact Finsupp.single_left_injective one_ne_zero h

/-- A positive root that is not a simple root of colour `ε` stays positive under `c_ε`. -/
theorem prodX_pos (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (a : B →₀ ℝ)
    (ha : a ∈ positiveRoots cs) (hne : ∀ l, χ.colour l = ε → a ≠ simpleRoot l) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) a ∈ positiveRoots cs := by
  obtain ⟨hroot, hnn⟩ := ha
  have hroot' : F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) a ∈ roots cs :=
    F16.Glue.geometricRepresentation_mem_roots cs _ hroot
  refine ⟨hroot', ?_⟩
  by_cases hm : ∃ m, χ.colour m ≠ ε ∧ 0 < a m
  · obtain ⟨m, hmc, hmpos⟩ := hm
    rcases (F8.root_nonneg_or_nonpos cs _ hroot').1 with h | h
    · exact h
    · exfalso
      have h1 := h m
      rw [prodX_coord_other cs χ ε a hmc] at h1
      linarith
  · exfalso
    push Not at hm
    have hz : ∀ m, χ.colour m ≠ ε → a m = 0 := fun m hm' => le_antisymm (hm m hm') (hnn m)
    have ha0 : a ≠ 0 := F16.Glue.root_ne_zero cs hroot
    obtain ⟨l0, hl0⟩ : ∃ l0, a l0 ≠ 0 := by
      by_contra h
      push Not at h
      exact ha0 (Finsupp.ext h)
    have hl0pos : 0 < a l0 := lt_of_le_of_ne (hnn l0) (Ne.symm hl0)
    have hl0c : χ.colour l0 = ε := by
      by_contra hc
      exact hl0 (hz l0 hc)
    have hB : CoxeterMatrix.geometricForm M (simpleRoot l0) a = a l0 := by
      rw [F16.Glue.geometricForm_comm, formX_eq_sum]
      rw [Finset.sum_eq_single l0]
      · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one]
      · intro k hk hkl
        have hkc : χ.colour k = ε := by
          by_contra hc
          exact (Finsupp.mem_support_iff.mp hk) (hz k hc)
        rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hkl (hkc.trans hl0c.symm), mul_zero]
      · intro h
        exact absurd (Finsupp.mem_support_iff.mpr hl0) h
    have hs := F16.Glue.geometricRepresentation_mem_roots cs (cs.simple l0) hroot
    rw [F16.Glue.geometricRepresentation_simple_apply, hB] at hs
    rcases (F8.root_nonneg_or_nonpos cs _ hs).1 with h | h
    · have h1 := h l0
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] at h1
      linarith
    · have hrest : ∀ k, k ≠ l0 → a k = 0 := by
        intro k hk
        have h1 := h k
        simp only [Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot, Finsupp.single_apply,
          smul_eq_mul, Ne.symm hk, ite_false, mul_zero, sub_zero] at h1
        exact le_antisymm h1 (hnn k)
      have haeq : a = a l0 • simpleRoot l0 := by
        ext k
        by_cases hk : k = l0
        · subst hk
          simp [simpleRoot]
        · simp [simpleRoot, Ne.symm hk, hrest k hk]
      rcases F8.Roots.eq_one_or_eq_neg_one_of_eq_smul cs hroot
          (F16.Glue.simpleRoot_mem_roots cs l0) haeq with h1 | h1
      · exact hne l0 hl0c (by rw [haeq, h1, one_smul])
      · linarith

/-- The vector `v` with the negative parts of its coordinates of the colour other than `ε` removed. -/
noncomputable def ppart {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) :
    B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (fun m => if χ.colour m = ε then v m else max (v m) 0)

omit [DecidableEq B] in
theorem ppart_apply {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) (m : B) :
    ppart χ ε v m = if χ.colour m = ε then v m else max (v m) 0 := by
  simp [ppart]

/-- FZ's piecewise-linear `τ~_ε`: `σ(c_ε)` on the positive part, the identity on the rest. -/
noncomputable def plMap (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) :
    B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) (ppart χ ε v) + (v - ppart χ ε v)

theorem plMap_coord_other (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ)
    {m : B} (hm : χ.colour m ≠ ε) : plMap cs χ ε v m = v m := by
  simp only [plMap, Finsupp.add_apply, Finsupp.sub_apply]
  rw [prodX_coord_other cs χ ε _ hm]
  ring

omit [DecidableEq B] in
theorem plMap_of_nonneg (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ)
    (hv : ∀ m, χ.colour m ≠ ε → 0 ≤ v m) :
    plMap cs χ ε v = F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) v := by
  have hp : ppart χ ε v = v := by
    ext m
    rw [ppart_apply]
    split_ifs with h
    · rfl
    · exact max_eq_left (hv m h)
  rw [plMap, hp, sub_self, add_zero]

theorem plMap_neg_simple_other (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) {l : B}
    (hl : χ.colour l ≠ ε) : plMap cs χ ε (-simpleRoot l) = -simpleRoot l := by
  have hp : ppart χ ε (-simpleRoot l) = 0 := by
    ext m
    rw [ppart_apply]
    split_ifs with h
    · have hml : l ≠ m := fun h' => hl (h' ▸ h)
      simp [simpleRoot, hml]
    · simp only [Finsupp.neg_apply, simpleRoot, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> norm_num
  rw [plMap, hp, map_zero, zero_add, sub_zero]

theorem plMap_invol (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) :
    plMap cs χ ε (plMap cs χ ε v) = v := by
  have hpu : ppart χ ε (plMap cs χ ε v) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) (ppart χ ε v) := by
    ext m
    rw [ppart_apply]
    by_cases h : χ.colour m = ε
    · rw [ite_eq_left h]
      simp only [plMap, Finsupp.add_apply, Finsupp.sub_apply]
      rw [ppart_apply, ite_eq_left h]
      ring
    · rw [ite_eq_right h, plMap_coord_other cs χ ε v h, prodX_coord_other cs χ ε _ h, ppart_apply, ite_eq_right h]
  have hdef : plMap cs χ ε (plMap cs χ ε v) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) (ppart χ ε (plMap cs χ ε v)) +
        (plMap cs χ ε v - ppart χ ε (plMap cs χ ε v)) := rfl
  rw [hdef, hpu, prodX_invol]
  simp only [plMap]
  abel

theorem plMap_injective (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) :
    Function.Injective (plMap cs χ ε) :=
  Function.LeftInverse.injective (plMap_invol cs χ ε)

end Lin

section Rot

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem not_neg_black_of_pos {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ positiveRoots cs) : ¬ ∃ i, χ.colour i = true ∧ a = -simpleRoot i := by
  rintro ⟨i, _, rfl⟩
  have h1 := ha.2 i
  norm_num [simpleRoot] at h1

theorem rpl_eq (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) (ha : a ∈ aPos cs) :
    plMap cs χ true (plMap cs χ false a) = Rphi χ a := by
  rcases (F16.mem_aPos cs a).1 ha with hpos | ⟨l, rfl⟩
  · by_cases hw : ∃ i, χ.colour i = false ∧ a = simpleRoot i
    · obtain ⟨l, hl, rfl⟩ := hw
      rw [Rphi, ite_eq_left ⟨l, hl, rfl⟩,
        plMap_of_nonneg cs χ false _ (fun m _ => (simpleRoot_mem_positiveRoots cs l).2 m),
        prodX_simple_self cs χ false hl,
        plMap_neg_simple_other cs χ true (by simp [hl])]
    · rw [Rphi, ite_eq_right hw, ite_eq_right (not_neg_black_of_pos χ hpos)]
      have h2 := prodX_pos cs χ false a hpos (fun l hl h => hw ⟨l, hl, h⟩)
      rw [plMap_of_nonneg cs χ false a (fun m _ => hpos.2 m),
        plMap_of_nonneg cs χ true _ (fun m _ => h2.2 m),
        F16.Glue.geometricRepresentation_mul_apply]
  · have hw : ¬ ∃ i, χ.colour i = false ∧ -simpleRoot l = simpleRoot i := by
      rintro ⟨i, _, h⟩
      exact neg_simpleRoot_ne_simpleRoot l i h
    cases hc : χ.colour l
    · have hb : ¬ ∃ i, χ.colour i = true ∧ -simpleRoot l = -simpleRoot i := by
        rintro ⟨i, hi, h⟩
        have h' := simpleRoot_injective (neg_injective h)
        subst h'
        rw [hc] at hi
        exact Bool.false_ne_true hi
      rw [Rphi, ite_eq_right hw, ite_eq_right hb, F16.Glue.geometricRepresentation_mul_apply]
      have h1 : plMap cs χ false (-simpleRoot l) = simpleRoot l := by
        rw [plMap_of_nonneg cs χ false _ (fun m hm => ?_), map_neg, prodX_simple_self cs χ false hc,
          neg_neg]
        have hml : l ≠ m := fun h => hm (h ▸ hc)
        simp [simpleRoot, hml]
      rw [h1, map_neg, prodX_simple_self cs χ false hc, neg_neg,
        plMap_of_nonneg cs χ true _ (fun m _ => (simpleRoot_mem_positiveRoots cs l).2 m)]
    · rw [Rphi, ite_eq_right hw, ite_eq_left ⟨l, hc, rfl⟩, neg_neg,
        plMap_neg_simple_other cs χ false (by simp [hc]),
        plMap_of_nonneg cs χ true _ (fun m hm => ?_), map_neg, prodX_simple_self cs χ true hc, neg_neg]
      have hml : l ≠ m := fun h => hm (h ▸ hc)
      simp [simpleRoot, hml]

/-- `R` maps `Φ_{≥-1}` into itself. -/
theorem Rphi_mem_aPos (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi χ a ∈ aPos cs := by
  rw [F16.mem_aPos] at ha ⊢
  rcases ha with hpos | ⟨l, rfl⟩
  · by_cases hw : ∃ i, χ.colour i = false ∧ a = simpleRoot i
    · rw [Rphi, ite_eq_left hw]
      obtain ⟨l, _, rfl⟩ := hw
      exact Or.inr ⟨l, rfl⟩
    · rw [Rphi, ite_eq_right hw, ite_eq_right (not_neg_black_of_pos χ hpos), F16.Glue.geometricRepresentation_mul_apply]
      have h2 := prodX_pos cs χ false a hpos (fun l hl h => hw ⟨l, hl, h⟩)
      by_cases hb2 : ∃ l, χ.colour l = true ∧
          F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a = simpleRoot l
      · obtain ⟨l, hl, hl2⟩ := hb2
        rw [hl2, prodX_simple_self cs χ true hl]
        exact Or.inr ⟨l, rfl⟩
      · exact Or.inl (prodX_pos cs χ true _ h2 (fun l hl h => hb2 ⟨l, hl, h⟩))
  · have hw : ¬ ∃ i, χ.colour i = false ∧ -simpleRoot l = simpleRoot i := by
      rintro ⟨i, _, h⟩
      exact neg_simpleRoot_ne_simpleRoot l i h
    cases hc : χ.colour l
    · have hb : ¬ ∃ i, χ.colour i = true ∧ -simpleRoot l = -simpleRoot i := by
        rintro ⟨i, hi, h⟩
        have h' := simpleRoot_injective (neg_injective h)
        subst h'
        rw [hc] at hi
        exact Bool.false_ne_true hi
      rw [Rphi, ite_eq_right hw, ite_eq_right hb, F16.Glue.geometricRepresentation_mul_apply, map_neg,
        prodX_simple_self cs χ false hc, neg_neg]
      refine Or.inl (prodX_pos cs χ true _ (simpleRoot_mem_positiveRoots cs l) (fun m hm h => ?_))
      have h' := simpleRoot_injective h
      subst h'
      rw [hc] at hm
      exact Bool.false_ne_true hm
    · rw [Rphi, ite_eq_right hw, ite_eq_left ⟨l, hc, rfl⟩, neg_neg]
      exact Or.inl (simpleRoot_mem_positiveRoots cs l)

/-- `R` is injective on `Φ_{≥-1}` (each `τ~_ε` is an involution). -/
theorem Rphi_injOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs)
    (hb : b ∈ aPos cs) (h : Rphi χ a = Rphi χ b) : a = b := by
  rw [← rpl_eq cs χ a ha, ← rpl_eq cs χ b hb] at h
  exact plMap_injective cs χ false (plMap_injective cs χ true h)

end Rot

end IndepAux

end RankApi

end F61
