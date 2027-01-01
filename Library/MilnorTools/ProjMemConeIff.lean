/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PureMinusOne

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The part of a root hyperplane that satisfies all supporting cuts is covered by the cones of the cluster fan

HAND PROOF. The file works in root coordinates: the weight vector `λ_a` is replaced by the label `a`, and the pairing `(r, λ_a)` by the form `E(r, a) = ∑_i ± r_i a_i`, with `+` for black and `-` for white nodes, up to the factor 2. `rootCone T` is the cone of a compatible set `T` of
almost positive roots.
(1) Two cones meet in a common face (`rootCone_face`): turn a label to a negative simple root by the piecewise linear rotation; there its coefficient is the negative part of one coordinate of the point (`coeff_zero_off_face`).
(2) Each closed Coxeter chamber is in one cluster cone. More generally, let `X` be a set of vectors with support in `D` on which no root of `D` takes both signs; then `X` is in one cone (`chamber_refinement_on`). Induction on `D`. If some vector of `X` has a negative coordinate
`j`, all coordinates `j` in `X` are `≤ 0`; split off `-α_j` and use the case `D ∖ {j}` (`pop_negative`). If all vectors are `≥ 0`, one of the two products of the reflections of one colour in `D` makes a height function smaller (`lowering_block`), and a cone for the image gives a cone for `X`
(`cone_undo`). The height takes a finite number of values on the orbit of a vector, so this ends. The chambers cover the space, so each vector is a positive combination of a compatible set (`positive_carrier`).
(3) There is one order of the almost positive roots, given by a number `t(a)`, such that for each positive root `r` the roots `a` with `E(r, a) > 0` come before a value `k(r)` and those with `E(r, a) < 0` after it (`label_order`). Take positive weights `w` with
`∑_j K_ij w_j = s w_i` for the coupling matrix `K` of the simple roots; they exist because `K ≥ 0` is symmetric and the diagram is connected. In the plane of the two colour sums of `w` each almost positive root has a representative with the same signs (`planesign`), and the
sign there is found from the ratio of the black and the white weight of `r`.
(4) `cut_from_split`: let `r = k p + l q` be a positive combination of two positive roots. Then, by the order in (3), `p` or `q` with a sign gives a supporting cut, and a point of the cut region of `r` cannot be on its wrong side. So, if `x` is in the cut region of `r`, the
coordinate `x_i` is `≥ 0` if `r` splits off `α_i`; in particular if `(α_i, r) > 0`, or if `r` has at most two nodes and `i` is one of them (`support_at_simple_split`, `support_at_descent`, `support_on_two_nodes`).
(5) Claim `P(r)`: if a positive combination of a compatible set `T` is in the cut region of `r`, all labels of `T` are in the hyperplane of `r`. For a simple root `r` the claim is direct (`root_in_simple_wall`). The products of the reflections of one colour carry the cut region of `r` to
that of the image of `r` (`cuts_block`) if the coordinates of the other colour are `≥ 0`, so `P` goes over from the image to `r` if the point is `≥ 0` at the nodes of `r` (`carrier_step`). This condition always holds: for at most two nodes by (4). For more nodes let `x` be a point with a negative
coordinate there. Add a generic positive vector of the wall until all coordinates are `≥ 0`. The result is a point `y ≥ 0` of the cut region with `y_i = 0`, on no hyperplane of a root `q` with `q_i = 0` (`exit_point`). By the case already proved, `y` is in a cone in the hyperplane of
`r`; but such a point is on a hyperplane of a root `q` with `q_i = 0` (`deletion_wall_irregular`, which uses (1) and (2) for `y ± t α_k`). This is a contradiction.
(6) Each positive root goes to a negative simple root by a power of the rotation, and the rotation is the product of the two colour steps. So induction on this power gives `P(r)` for all `r` (`cut_coverage_direct`). A point of the cut region has a positive carrier by (2), and by `P(r)` this carrier is in
the hyperplane of `r`: this is the assertion.

FIDELITY. This is a support file. It states no printed result. The statement `CF91` that `unitProof_CF91` proves asks for a rank larger than two; the proof does not use this.
-/

namespace HXNQ

open F1 F16 F18 HXRF

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `c_J`: the product of the simple reflections of `J`, the colour of `N_F` (white for `F = S`, black for `F = SR`; as `InJ`). -/
noncomputable def cJ (Q : CoxFactor) (F : F16.Refl) : Q.G :=
  Q.chi.prod (match F with | F16.Refl.S => false | F16.Refl.SR => true)

end HXNQ

namespace HXAP

open F1 F16 F18 HXRF

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `V_I = span{α_i : i ∈ I}`. -/
noncomputable def VI (Q : CoxFactor) (I : Finset Q.B) : Submodule ℝ (Q.B →₀ ℝ) :=
  Submodule.span ℝ ((fun i => simpleRoot i) '' (↑I : Set Q.B))

end HXAP

namespace HXAPC

open F1 F16 F18 HXRF

open scoped NNReal

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `M = Fix(-h)`, `h = c_J D`, as a subspace: the kernel of `c_J D + 1` (its members are the `x` with `HXAP.InM`). -/
noncomputable def Msub (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B) : Submodule ℝ (Q.B →₀ ℝ) :=
  LinearMap.ker ((grp Q (HXNQ.cJ Q F)).comp (dlin Q δ) + LinearMap.id)

end HXAPC

namespace HXRF.PERRONLOCAux

open F16 F18

open scoped NNReal

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

private theorem prod_coord (Q : CoxFactor) (c : Bool) (r : Q.B →₀ ℝ) (j : Q.B) :
    grp Q (Q.chi.prod c) r j =
      r j - (if Q.chi.colour j = c then 2 * bf Q (simpleRoot j) r else 0) := by
  classical
  unfold grp
  rw [F44.Bridge.prod_apply]
  simp [bf, simpleRoot, Finsupp.single_apply]

private theorem cw_lam (Q : CoxFactor) (a : Q.B →₀ ℝ) :
    grp Q (cw Q) (lam Q a) = xv Q.chi a := by
  change (grp Q (cw Q) * grp Q (cw Q)) (xv Q.chi a) = _
  unfold grp cw
  rw [← map_mul, F44.Bridge.prod_mul_self, map_one]
  rfl

private theorem signed_coord (Q : CoxFactor) (a : Q.B →₀ ℝ) (j : Q.B) :
    2 * bf Q (simpleRoot j) (lam Q a) = if Q.chi.colour j then a j else -(a j) := by
  have heq : grp Q (Q.chi.prod false) (lam Q a) - grp Q (Q.chi.prod true) (lam Q a) = a := by
    rw [show Q.chi.prod false = cw Q from rfl, cw_lam]
    simpa only [map_mul, Module.End.mul_apply, lam, grp, cw] using F44.Bridge.xv_sub Q.cs Q.chi a
  have hj := DFunLike.congr_fun heq j
  rw [Finsupp.sub_apply, prod_coord, prod_coord] at hj
  cases hc : Q.chi.colour j <;> simp [hc] at hj ⊢ <;> linarith

private theorem bf_comm (Q : CoxFactor) (x y : Q.B →₀ ℝ) : bf Q x y = bf Q y x := by
  exact F16.Glue.geometricForm_comm x y

/-- The signed simple-root coordinates of a weight in the parabolic subsystem. -/
noncomputable def rootCoords (Q : CoxFactor) (I : Finset Q.B) :
    (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm.toLinearMap.comp (LinearMap.pi fun j =>
    if j ∈ I then (if Q.chi.colour j then (2 : ℝ) else -2) •
      (CoxeterMatrix.geometricForm Q.M).flip (simpleRoot j) else 0)

theorem rootCoords_apply (Q : CoxFactor) (I : Finset Q.B) (w : Q.B →₀ ℝ) (j : Q.B) :
    rootCoords Q I w j = if j ∈ I then
      (if Q.chi.colour j then (2 : ℝ) else -2) * bf Q w (simpleRoot j) else 0 := by
  classical
  by_cases h : j ∈ I <;> cases hc : Q.chi.colour j <;> simp [rootCoords, bf, h, hc]

/-- Pull a root-coordinate cone back to weights in the parabolic span. -/
noncomputable def coneInVI (Q : CoxFactor) (I : Finset Q.B)
    (C : Submodule ℝ≥0 (Q.B →₀ ℝ)) : Submodule ℝ≥0 (Q.B →₀ ℝ) :=
  (HXAP.VI Q I).restrictScalars ℝ≥0 ⊓ C.comap ((rootCoords Q I).restrictScalars ℝ≥0)

theorem coneInVI_bot (Q : CoxFactor) (I : Finset Q.B) : coneInVI Q I ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  rintro x ⟨hx, hzero⟩
  change rootCoords Q I x = 0 at hzero
  change x = 0
  by_contra hn
  have hker : HXAP.VI Q I ≤ LinearMap.ker (CoxeterMatrix.geometricForm Q.M x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change bf Q x (simpleRoot j) = 0
    change j ∈ I at hj
    have hjzero := DFunLike.congr_fun hzero j
    rw [rootCoords_apply, ite_eq_left hj] at hjzero
    cases hc : Q.chi.colour j <;> simpa [hc] using hjzero
  exact (ne_of_gt (F16.Glue.geometricForm_pos Q.cs x hn)) (hker hx)

noncomputable def rootCone (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) :
    Submodule ℝ≥0 (Q.B →₀ ℝ) :=
  Submodule.span ℝ≥0 (T : Set (Q.B →₀ ℝ))

/-- Ambient compatible faces supported on the parabolic nodes. -/
def supportedFaces (Q : CoxFactor) (I : Finset Q.B) : Set (Finset (Q.B →₀ ℝ)) :=
  {T | T ∈ F16.gammaC Q.chi ∧ ∀ a ∈ T, a.support ⊆ I}

private theorem rot_mem (Q : CoxFactor) (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) :
    Rphi Q.chi a ∈ aPos Q.cs := by
  exact F61.RankApi.IndepAux.Rphi_mem_aPos Q.cs Q.chi ha

private theorem rot_inj (Q : CoxFactor) :
    Set.InjOn (Rphi Q.chi) (aPos Q.cs : Set _) := by
  exact fun _ ha _ hb he => F61.RankApi.IndepAux.Rphi_injOn Q.cs Q.chi ha hb he

private theorem face_apos (Q : CoxFactor) {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi)
    {a} (ha : a ∈ T) : a ∈ aPos Q.cs := by
  classical
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at hT
  exact hT.1 ha

private theorem face_compat (Q : CoxFactor) {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi)
    {a b} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) : Compat Q.chi a b := by
  classical
  simp only [gammaC, Finset.mem_filter] at hT
  exact hT.2 a ha b hb hne

private theorem iter_mem (Q : CoxFactor) {a} (ha : a ∈ aPos Q.cs) (k : ℕ) :
    (Rphi Q.chi)^[k] a ∈ aPos Q.cs := by
  induction k with
  | zero => exact ha
  | succ k ih => exact Function.iterate_succ_apply' _ _ _ ▸ rot_mem Q _ ih

private theorem iter_inj (Q : CoxFactor) (k : ℕ) :
    Set.InjOn ((Rphi Q.chi)^[k]) (aPos Q.cs : Set _) := by
  induction k with
  | zero => exact fun _ _ _ _ h => h
  | succ k ih =>
    intro a ha b hb h
    simp only [Function.iterate_succ_apply'] at h
    exact ih ha hb (rot_inj Q (iter_mem Q ha k) (iter_mem Q hb k) h)

private theorem neg_coord_root (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs)
    {j} (hj : a j < 0) : a = -simpleRoot j := by
  classical
  simp only [aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at ha
  rcases ha with ⟨_, hnn⟩ | ⟨i, rfl⟩
  · exact False.elim ((hnn j).not_gt hj)
  · by_contra he
    have hij : i ≠ j := fun h => he (by rw [h])
    simp [simpleRoot, hij] at hj

private theorem orbit_sign (Q : CoxFactor) {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi)
    (k : ℕ) (j : Q.B) :
    (∀ a ∈ T, 0 ≤ ((Rphi Q.chi)^[k] a) j) ∨ (∀ a ∈ T, ((Rphi Q.chi)^[k] a) j ≤ 0) := by
  classical
  by_cases h : ∀ a ∈ T, 0 ≤ ((Rphi Q.chi)^[k] a) j
  · exact Or.inl h
  · push Not at h
    obtain ⟨a, ha, hj⟩ := h
    have hm := face_apos Q hT ha
    have he := neg_coord_root Q (iter_mem Q hm k) hj
    refine Or.inr (fun b hb => ?_)
    by_cases hab : a = b
    · subst b
      exact hj.le
    · exact le_of_eq (((F49.C1Api.compat_c1 Q.cs Q.chi).2 a hm b (face_apos Q hT hb)
        k j he).1 (face_compat Q hT ha hb hab))

/-- The nonpositive coordinates of one colour, used to extend the rotation to cones. -/
private noncomputable def negPart (Q : CoxFactor) (c : Bool) (x : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm (fun j =>
    if Q.chi.colour j = c then min (x j) 0 else 0)

private theorem negPart_apply (Q : CoxFactor) (c : Bool) (x : Q.B →₀ ℝ) (j : Q.B) :
    negPart Q c x j = if Q.chi.colour j = c then min (x j) 0 else 0 := rfl

private theorem negPart_zero (Q : CoxFactor) (c : Bool) {a} (ha : a ∈ aPos Q.cs)
    (h : ¬∃ i, Q.chi.colour i = c ∧ a = -simpleRoot i) : negPart Q c a = 0 := by
  ext j
  rw [negPart_apply]
  by_cases hj : Q.chi.colour j = c
  · have hn : 0 ≤ a j := le_of_not_gt (fun hn => h ⟨j, hj, neg_coord_root Q ha hn⟩)
    simp [hj, min_eq_right hn]
  · simp [hj]

private theorem negPart_negSimple (Q : CoxFactor) (c : Bool) (j : Q.B) (hj : Q.chi.colour j = c) :
    negPart Q c (-simpleRoot j) = -simpleRoot j := by
  ext i
  rw [negPart_apply]
  by_cases hi : j = i
  · subst i
    simp [hj, simpleRoot]
  · simp [simpleRoot, hi]

private theorem negPart_sum (Q : CoxFactor) (c : Bool) {T : Finset (Q.B →₀ ℝ)}
    (hT : T ∈ gammaC Q.chi) (f : (Q.B →₀ ℝ) → ℝ≥0) (k : ℕ) :
    negPart Q c (∑ a ∈ T, f a • (Rphi Q.chi)^[k] a) =
      ∑ a ∈ T, f a • negPart Q c ((Rphi Q.chi)^[k] a) := by
  classical
  ext j
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, negPart_apply, NNReal.smul_def,
    smul_eq_mul]
  by_cases hc : Q.chi.colour j = c
  · simp only [ite_eq_left hc]
    rcases orbit_sign Q hT k j with h | h
    · rw [min_eq_right (Finset.sum_nonneg (fun a ha => mul_nonneg (f a).coe_nonneg (h a ha)))]
      symm
      exact Finset.sum_eq_zero (fun a ha => by rw [min_eq_right (h a ha), mul_zero])
    · rw [min_eq_left (Finset.sum_nonpos (fun a ha => mul_nonpos_of_nonneg_of_nonpos (f a).coe_nonneg (h a ha)))]
      exact Finset.sum_congr rfl (fun a ha => by rw [min_eq_left (h a ha)])
  · simp [hc]

private theorem negPart_simple (Q : CoxFactor) (c : Bool) (j : Q.B) :
    negPart Q c (simpleRoot j) = 0 := by
  ext i
  by_cases hj : j = i <;> simp [negPart_apply, simpleRoot, hj]

private noncomputable abbrev colMap (Q : CoxFactor) (c : Bool) := grp Q (Q.chi.prod c)

private theorem colMap_self (Q : CoxFactor) (i : Q.B) :
    colMap Q (Q.chi.colour i) (simpleRoot i) = -simpleRoot i :=
  F61.RankApi.IndepAux.prodX_simple_self Q.cs Q.chi _ rfl

private noncomputable def beforeRot (Q : CoxFactor) (x : Q.B →₀ ℝ) :=
  colMap Q true (colMap Q false (x - negPart Q true x) + negPart Q true x)

private noncomputable def afterRot (Q : CoxFactor) (y : Q.B →₀ ℝ) :=
  y - negPart Q false y + colMap Q true (negPart Q false y)

/-- The black reflections preserve white coordinates, so the white correction can be
recovered from its corrected vector. -/
private theorem afterRot_injective (Q : CoxFactor) : Function.Injective (afterRot Q) := by
  intro x y h
  have hpart : negPart Q false x = negPart Q false y := by
    ext j
    by_cases hj : Q.chi.colour j = false
    · have e := DFunLike.congr_fun h j
      simp only [afterRot, Finsupp.add_apply, Finsupp.sub_apply, colMap, prod_coord, hj,
        Bool.false_eq_true, ite_false, sub_zero, sub_add_cancel] at e
      simp [negPart_apply, hj, e]
    · simp [negPart_apply, hj]
  simpa only [afterRot, hpart, add_left_inj, sub_left_inj] using h

private theorem rot_identity (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    afterRot Q (Rphi Q.chi a) = beforeRot Q a := by
  classical
  by_cases hw : ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i
  · have hr : Rphi Q.chi a = -a := by simp [Rphi, hw]
    obtain ⟨i, hi, rfl⟩ := hw
    have hs := colMap_self Q i
    rw [hi] at hs
    simp [afterRot, beforeRot, hr, negPart_negSimple Q false i hi, negPart_simple, hs]
  by_cases hb : ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i
  · have hr : Rphi Q.chi a = -a := by simp [Rphi, hw, hb]
    obtain ⟨i, hi, rfl⟩ := hb
    have hs := colMap_self Q i
    rw [hi] at hs
    simp [afterRot, beforeRot, hr, negPart_negSimple Q true i hi, negPart_simple, hs]
  have hout : ¬∃ i, Q.chi.colour i = false ∧ Rphi Q.chi a = -simpleRoot i := by
    rintro ⟨i, hi, he⟩
    have hs : simpleRoot i ∈ aPos Q.cs :=
      (F16.mem_aPos Q.cs _).2 (Or.inl (F61.RankApi.IndepAux.simpleRoot_mem_positiveRoots Q.cs i))
    have rotS : Rphi Q.chi (simpleRoot i) = -simpleRoot i := by
      rw [Rphi, ite_eq_left (show ∃ j, Q.chi.colour j = false ∧ simpleRoot i = simpleRoot j from ⟨i, hi, rfl⟩)]
    exact hw ⟨i, hi, rot_inj Q ha hs (he.trans rotS.symm)⟩
  simp only [afterRot, beforeRot, negPart_zero Q false (rot_mem Q _ ha) hout,
    negPart_zero Q true ha hb, map_zero, sub_zero, add_zero]
  simp [Rphi, hw, hb, colMap, grp, Module.End.mul_apply]

private theorem rot_sum_step (Q : CoxFactor) {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi)
    (f : (Q.B →₀ ℝ) → ℝ≥0) (k : ℕ) :
    afterRot Q (∑ a ∈ T, f a • (Rphi Q.chi)^[k+1] a) =
      beforeRot Q (∑ a ∈ T, f a • (Rphi Q.chi)^[k] a) := by
  unfold afterRot beforeRot
  rw [negPart_sum Q false hT f (k+1), negPart_sum Q true hT f k]
  simp only [Function.iterate_succ_apply',
    NNReal.smul_def, map_add, map_sub, map_sum, map_smul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← smul_sub, ← smul_add]
  apply Finset.sum_congr rfl
  intro a ha
  have he := rot_identity Q (iter_mem Q (face_apos Q hT ha) k)
  simp only [beforeRot, afterRot, map_add, map_sub] at he
  rw [he]

private theorem rotate_expansions (Q : CoxFactor) {T U : Finset (Q.B →₀ ℝ)}
    (hT : T ∈ gammaC Q.chi) (hU : U ∈ gammaC Q.chi) (f g : (Q.B →₀ ℝ) → ℝ≥0)
    (h : ∑ a ∈ T, f a • a = ∑ a ∈ U, g a • a) (k : ℕ) :
    ∑ a ∈ T, f a • (Rphi Q.chi)^[k] a = ∑ a ∈ U, g a • (Rphi Q.chi)^[k] a := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply afterRot_injective Q
    rw [rot_sum_step Q hT, rot_sum_step Q hU, ih]

/-- Rotate the chosen label to a negative simple root. Its coefficient is then read
from a single coordinate, which is nonnegative throughout the other expansion. -/
private theorem coeff_zero_off_face (Q : CoxFactor) {T U : Finset (Q.B →₀ ℝ)}
    (hT : T ∈ gammaC Q.chi) (hU : U ∈ gammaC Q.chi) (f g : (Q.B →₀ ℝ) → ℝ≥0)
    (h : ∑ a ∈ T, f a • a = ∑ a ∈ U, g a • a) {a} (ha : a ∈ T) (hau : a ∉ U) :
    f a = 0 := by
  classical
  have hm := face_apos Q hT ha
  obtain ⟨k, j, hneg⟩ := F49.C1Api.iterate_neg Q.cs Q.chi a hm
  have hn : ∀ b ∈ U, 0 ≤ ((Rphi Q.chi)^[k] b) j := by
    intro b hb
    apply le_of_not_gt
    intro hlt
    have hbm := face_apos Q hU hb
    have he := neg_coord_root Q (iter_mem Q hbm k) hlt
    exact hau (iter_inj Q k hbm hm (he.trans hneg.symm) ▸ hb)
  have hrot := DFunLike.congr_fun (rotate_expansions Q hT hU f g h k) j
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, NNReal.smul_def, smul_eq_mul] at hrot
  rw [Finset.sum_eq_single_of_mem a ha, hneg] at hrot
  · have hge := Finset.sum_nonneg (s := U)
        (fun b hb => mul_nonneg (g b).coe_nonneg (hn b hb))
    rw [← hrot] at hge
    have hle : (f a : ℝ) ≤ 0 := by simpa [simpleRoot] using hge
    exact_mod_cast le_antisymm hle (f a).coe_nonneg
  · intro b hb hba
    have hbj := ((F49.C1Api.compat_c1 Q.cs Q.chi).2 a hm b (face_apos Q hT hb) k j hneg).1
      (face_compat Q hT ha hb (Ne.symm hba))
    rw [hbj, mul_zero]

/-- Compatible root cones meet along faces, before any parabolic restriction. -/
theorem rootCone_face (Q : CoxFactor) {U V : Finset (Q.B →₀ ℝ)}
    (hU : U ∈ gammaC Q.chi) (hV : V ∈ gammaC Q.chi)
    {x y} (hx : x ∈ rootCone Q U) (hy : y ∈ rootCone Q U) (hxy : x + y ∈ rootCone Q V) :
    x ∈ rootCone Q V := by
  classical
  obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp hx
  obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp hy
  obtain ⟨d, _, hd⟩ := Submodule.mem_span_finset.mp hxy
  have he : ∑ a ∈ U, (f a + g a) • a = ∑ a ∈ V, d a • a := by
    calc
      _ = ∑ a ∈ U, (f a • a + g a • a) := Finset.sum_congr rfl fun a _ => by
        simp only [NNReal.smul_def, NNReal.coe_add, add_smul]
      _ = _ := by rw [Finset.sum_add_distrib, hf, hg, hd]
  rw [← hf]
  apply Submodule.sum_mem
  intro a ha
  by_cases hav : a ∈ V
  · exact Submodule.smul_mem _ _ (Submodule.subset_span hav)
  · have hz : f a + g a = 0 := coeff_zero_off_face Q hU hV (fun b => f b + g b) d he ha hav
    simp [(add_eq_zero.mp hz).1]

private theorem pos_mem (Q : CoxFactor) (j : Q.B) : simpleRoot j ∈ aPos Q.cs :=
  (F16.mem_aPos Q.cs _).2 (Or.inl (F61.RankApi.IndepAux.simpleRoot_mem_positiveRoots Q.cs j))

private theorem neg_mem (Q : CoxFactor) (j : Q.B) : -simpleRoot j ∈ aPos Q.cs :=
  (F16.mem_aPos Q.cs _).2 (Or.inr ⟨j, rfl⟩)

private theorem root_expansion (Q : CoxFactor) (r : Q.B →₀ ℝ) :
    r = ∑ i, r i • simpleRoot i := by
  classical
  ext i
  simp [simpleRoot]

private theorem parabolic_coordinate (Q : CoxFactor) (j : Q.B) {g : Q.G}
    (hg : g ∈ F16.parabolic Q.cs {i | i ≠ j}) (y : Q.B →₀ ℝ) :
    grp Q g y j = y j := by
  change g ∈ Subgroup.closure (Q.cs.simple '' {i | i ≠ j}) at hg
  induction hg using Subgroup.closure_induction generalizing y with
  | mem g h =>
    obtain ⟨i, hij, rfl⟩ := h
    change i ≠ j at hij
    simp [grp, F16.Glue.geometricRepresentation_simple_apply, simpleRoot, hij]
  | one => simp [grp]
  | mul g k _ _ ihg ihk =>
    rw [show grp Q (g * k) y = grp Q g (grp Q k y) from F16.Glue.geometricRepresentation_mul_apply ..]
    rw [ihg, ihk]
  | inv g _ ih =>
    have e := ih (grp Q g⁻¹ y)
    rw [grp_inv_apply] at e
    exact e.symm

/-- A Coxeter chamber in the signed weight coordinates of the cluster fan. -/
def InWeightChamber (Q : CoxFactor) (g : Q.G) (a : Q.B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ bf Q (grp Q g (simpleRoot i)) (lam Q a)

private theorem chamber_pair_nonneg (Q : CoxFactor) {a : Q.B →₀ ℝ} {w : Q.G}
    (ha : InWeightChamber Q w a) (r : Q.B →₀ ℝ) (hr : IsNonneg r) :
    0 ≤ bf Q (grp Q w r) (lam Q a) := by
  rw [root_expansion Q r]
  unfold bf
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (ha i)

/-- Every label vector has its weight in a closed Coxeter chamber. -/
theorem weightChamber_exists (Q : CoxFactor) (a : Q.B →₀ ℝ) :
    ∃ w, InWeightChamber Q w a := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  let v := (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm (fun i => if Q.chi.colour i then (1 : ℝ) else -1)
  let ρ := lam Q v
  have hρ (i : Q.B) : 2 * bf Q (simpleRoot i) ρ = 1 := by
    rw [show ρ = lam Q v from rfl, signed_coord]
    cases hc : Q.chi.colour i <;> simp [v, hc]
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image (Finset.univ : Finset Q.G)
    (fun w => bf Q (grp Q w ρ) (lam Q a)) Finset.univ_nonempty
  refine ⟨w, fun i => ?_⟩
  have he : grp Q (w * Q.cs.simple i) ρ = grp Q w ρ - grp Q w (simpleRoot i) := by
    unfold grp
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply]
    change (grp Q w) (ρ - (2 * bf Q (simpleRoot i) ρ) • simpleRoot i) = _
    rw [hρ, one_smul, map_sub]
    rfl
  have h := hw (w * Q.cs.simple i) (Finset.mem_univ _)
  rw [he] at h
  simpa [bf] using h

private theorem left_signs (Q : CoxFactor) (w : Q.G) (i : Q.B) :
    (Q.cs.length w < Q.cs.length (Q.cs.simple i * w) ↔ IsNonneg (grp Q w⁻¹ (simpleRoot i))) ∧
    (Q.cs.length (Q.cs.simple i * w) < Q.cs.length w ↔ IsNonneg (-(grp Q w⁻¹ (simpleRoot i)))) := by
  have pos (v : Q.G) (h : Q.cs.length v < Q.cs.length (Q.cs.simple i * v)) :
      IsNonneg (grp Q v⁻¹ (simpleRoot i)) := by
    apply F16.Glue.nonneg_of_length_lt
    simpa only [mul_inv_rev, Q.cs.inv_simple] using
      (show Q.cs.length v⁻¹ < Q.cs.length (Q.cs.simple i * v)⁻¹ by
        simpa only [Q.cs.length_inv] using h)
  have neg (h : Q.cs.length (Q.cs.simple i * w) < Q.cs.length w) :
      IsNonneg (-grp Q w⁻¹ (simpleRoot i)) := by
    have he := pos (Q.cs.simple i * w) (by simpa only [← mul_assoc,
      Q.cs.simple_mul_simple_self, one_mul] using h)
    simpa only [mul_inv_rev, Q.cs.inv_simple, grp, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg] using he
  have disj (h₁ : IsNonneg (grp Q w⁻¹ (simpleRoot i))) (h₂ : IsNonneg (-grp Q w⁻¹ (simpleRoot i))) : False := by
    apply root_ne_zero' Q (show grp Q w⁻¹ (simpleRoot i) ∈ roots Q.cs from ⟨w⁻¹, i, rfl⟩)
    ext k
    exact le_antisymm (neg_nonneg.mp (h₂ k)) (h₁ k)
  rcases lt_or_gt_of_ne (Q.cs.length_simple_mul_ne w i) with h | h
  · exact ⟨⟨pos _, fun h₁ => (disj h₁ (neg h)).elim⟩, ⟨neg, fun _ => h⟩⟩
  · exact ⟨⟨pos _, fun _ => h⟩, ⟨neg, fun h₂ => (disj (pos _ h) h₂).elim⟩⟩

private theorem parabolic_univ (Q : CoxFactor) : F16.parabolic Q.cs Set.univ = ⊤ := by
  simp only [F16.parabolic, Set.image_univ]
  exact CoxeterSystem.subgroup_closure_range_simple Q.cs

private theorem mem_VI (Q : CoxFactor) (I : Finset Q.B) (x : Q.B →₀ ℝ) :
    x ∈ HXAP.VI Q I ↔ ∀ i ∉ I, x i = 0 := by
  classical
  constructor
  · intro hx i hi
    apply Submodule.span_induction (p := fun y _ => y i = 0) _ _ _ _ hx
    · rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [simpleRoot, hji]
    · rfl
    · intro a b _ _ ha hb
      simp [ha, hb]
    · intro t a _ ha
      simp [ha]
  · intro hx
    rw [root_expansion Q x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ I
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · simp [hx i hi]

private theorem mono_pair (Q : CoxFactor) (F : Refl) {I : Finset Q.B}
    (hc : ∀ i ∈ I, InJ Q F i) {x} (hx : x ∈ HXAP.VI Q I) {i} (hi : i ∈ I) :
    bf Q (simpleRoot i) x = x i := by
  have he : grp Q (HXNQ.cJ Q F) x = -x := by
    apply Submodule.span_induction (p := fun y _ => grp Q (HXNQ.cJ Q F) y = -y) _ _ _ _ hx
    · rintro _ ⟨j, hj, rfl⟩
      exact F61.RankApi.IndepAux.prodX_simple_self Q.cs Q.chi _ (hc j hj)
    · simp
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, neg_add]
    · intro t a _ ha
      rw [map_smul, ha, smul_neg]
  have h := DFunLike.congr_fun he i
  have hj : HXNQ.cJ Q F = Q.chi.prod (Q.chi.colour i) := congrArg Q.chi.prod (Eq.symm (hc i hi))
  rw [hj, prod_coord, ite_eq_left rfl, Finsupp.neg_apply] at h
  linarith

private theorem simple_in_VI (Q : CoxFactor) {I : Finset Q.B} {i : Q.B} (hi : i ∈ I) :
    simpleRoot i ∈ HXAP.VI Q I := Submodule.subset_span ⟨i, hi, rfl⟩

private theorem simple_pos (Q : CoxFactor) (i : Q.B) : IsPosRoot Q (simpleRoot i) :=
  F61.RankApi.IndepAux.simpleRoot_mem_positiveRoots Q.cs i

private theorem rot_cases (Q : CoxFactor) (a : Q.B →₀ ℝ) :
    (∃ i, Q.chi.colour i = false ∧ a = simpleRoot i ∧ Rphi Q.chi a = -a) ∨
    (∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i ∧ Rphi Q.chi a = -a) ∨
    Rphi Q.chi a = colMap Q true (colMap Q false a) := by
  unfold Rphi
  split
  next h => obtain ⟨i, hi, he⟩ := h; exact Or.inl ⟨i, hi, he, rfl⟩
  next =>
    split
    next h => obtain ⟨i, hi, he⟩ := h; exact Or.inr (Or.inl ⟨i, hi, he, rfl⟩)
    next => exact Or.inr (Or.inr (by simp [colMap, grp, Module.End.mul_apply]))

/-- No edge of the Coxeter diagram joins these two sets of nodes. -/
def OrthNodes (Q : CoxFactor) (A B : Finset Q.B) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, bf Q (simpleRoot i) (simpleRoot j) = 0

private theorem orthNodes_symm (Q : CoxFactor) {A B} (h : OrthNodes Q A B) : OrthNodes Q B A :=
  fun j hj i hi => (bf_comm Q _ _).trans (h i hi j hj)

private theorem orthNodes_disjoint (Q : CoxFactor) {A B} (h : OrthNodes Q A B) : Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact (F16.Glue.geometricForm_pos Q.cs _ (root_ne_zero' Q (simple_pos Q i).1)).ne' (h i hi i hj)

private theorem vi_mono (Q : CoxFactor) {A B : Finset Q.B} (h : A ⊆ B) : HXAP.VI Q A ≤ HXAP.VI Q B :=
  fun _ hx => (mem_VI Q B _).2 fun i hi => (mem_VI Q A _).1 hx i (fun ha => hi (h ha))

private theorem root_signs (Q : CoxFactor) {x} (hx : x ∈ roots Q.cs) : IsNonneg x ∨ IsNonneg (-x) := by
  obtain ⟨w, i, rfl⟩ := hx
  rcases lt_or_gt_of_ne (Q.cs.length_simple_mul_ne w⁻¹ i).symm with h | h
  · exact Or.inl (by simpa only [inv_inv, grp] using (left_signs Q w⁻¹ i).1.mp h)
  · exact Or.inr (by simpa only [inv_inv, grp] using (left_signs Q w⁻¹ i).2.mp h)

private theorem coords_vi (Q : CoxFactor) (A : Finset Q.B) (x : Q.B →₀ ℝ) : rootCoords Q A x ∈ HXAP.VI Q A := by
  apply (mem_VI Q A _).2
  intro i hi
  simp [rootCoords_apply, hi]

private theorem rootCone_vi (Q : CoxFactor) {A T} (hT : T ∈ supportedFaces Q A) {r} (hr : r ∈ rootCone Q T) :
    r ∈ HXAP.VI Q A := by
  have h : rootCone Q T ≤ (HXAP.VI Q A).restrictScalars ℝ≥0 := by
    apply Submodule.span_le.mpr
    intro a ha
    exact (mem_VI Q A a).2 (fun i hi => Finsupp.notMem_support_iff.mp (fun h => hi (hT.2 a ha h)))
  exact h hr

private abbrev colouring26 (Q : CoxFactor) : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩

private def gramSum {ι : Type} [Fintype ι] (K : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * K i j * y j

private def squareSum {ι : Type} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

private theorem gram_scale {ι : Type} [Fintype ι] (K : ι → ι → ℝ) (x : ι → ℝ) (s : ℝ) :
    gramSum K (s • x) (s • x) = s ^ 2 * gramSum K x x := by
  simp only [gramSum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem square_scale {ι : Type} [Fintype ι] (x : ι → ℝ) (s : ℝ) :
    squareSum (s • x) = s ^ 2 * squareSum x := by
  simp only [squareSum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow]

private theorem gram_add_right {ι : Type} [Fintype ι] (K : ι → ι → ℝ) (x y z : ι → ℝ) :
    gramSum K x (y+z) = gramSum K x y + gramSum K x z := by
  simp [gramSum, mul_add, Finset.sum_add_distrib]

private theorem gram_symm {ι : Type} [Fintype ι] (K : ι → ι → ℝ) (hs : ∀ i j, K i j = K j i) (x y : ι → ℝ) :
    gramSum K x y = gramSum K y x := by
  unfold gramSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i j]
  ring

private theorem gram_single {ι : Type} [Fintype ι] [DecidableEq ι] (K : ι → ι → ℝ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    gramSum K (Pi.single i t) x = t * ∑ j, K i j * x j := by
  unfold gramSum
  rw [Finset.sum_eq_single i]
  · simp [Finset.mul_sum, mul_assoc]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem nonnegative_eigenvector {ι : Type} [Fintype ι] [Nonempty ι] (K : ι → ι → ℝ)
    (hn : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i) :
    ∃ (u : ι → ℝ) (lmax : ℝ), squareSum u = 1 ∧ (∀ i, 0 ≤ u i) ∧
      ∀ i, ∑ j, K i j * u j = lmax * u i := by
  classical
  let S : Set (ι → ℝ) := {x | squareSum x = 1}
  have cs : Continuous (squareSum (ι := ι)) := by unfold squareSum; fun_prop
  have cq : Continuous (fun x : ι → ℝ => gramSum K x x) := by unfold gramSum; fun_prop
  have hc : IsCompact S := by
    apply (isCompact_Icc (a := fun _ : ι => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
      (isClosed_eq cs continuous_const)
    intro x hx
    change squareSum x = 1 at hx
    have bound (i) : x i ^ 2 ≤ 1 := hx ▸ Finset.single_le_sum
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    exact ⟨fun i => by dsimp; nlinarith [bound i, sq_nonneg (x i + 1)],
      fun i => by dsimp; nlinarith [bound i, sq_nonneg (x i - 1)]⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have ne : S.Nonempty := ⟨Pi.single i₀ 1, by simp [S, squareSum, Pi.single_apply, ite_pow]⟩
  obtain ⟨z, hz, hzmax⟩ := hc.exists_isMaxOn ne cq.continuousOn
  let u (i) := |z i|
  have hu : squareSum u = 1 := by simpa [u, squareSum] using (show squareSum z = 1 from hz)
  have huq : gramSum K z z ≤ gramSum K u u := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    simpa only [u, abs_mul, abs_of_nonneg (hn i j)] using le_abs_self (z i * K i j * z j)
  let l := gramSum K u u
  have upper (x : ι → ℝ) : gramSum K x x ≤ l * squareSum x := by
    have hn0 : 0 ≤ squareSum x := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
    rcases hn0.eq_or_lt with hzero | hpos
    · have hx : x = 0 := by
        funext i
        have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).1
          (show ∑ j, x j ^ 2 = 0 from hzero.symm) i (Finset.mem_univ _)
        simpa using e
      simp [hx, gramSum, squareSum]
    · let s := Real.sqrt (squareSum x)
      have hsp : 0 < s := Real.sqrt_pos.mpr hpos
      have hs2 : s ^ 2 = squareSum x := Real.sq_sqrt hn0
      have hunit : s⁻¹ • x ∈ S := by
        change squareSum _ = 1
        rw [square_scale, ← hs2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hsp.ne')]
      have hh := (hzmax hunit).trans huq
      change gramSum K (s⁻¹ • x) (s⁻¹ • x) ≤ l at hh
      rw [gram_scale, inv_pow] at hh
      calc
        _ = s ^ 2 * ((s ^ 2)⁻¹ * gramSum K x x) := by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hsp.ne'), one_mul]
        _ ≤ s ^ 2 * l := mul_le_mul_of_nonneg_left hh (sq_nonneg s)
        _ = _ := by rw [hs2, mul_comm]
  refine ⟨u, l, hu, fun i => abs_nonneg _, fun i => ?_⟩
  let b := ∑ j, K i j * u j
  have quad (t : ℝ) : 2*t*(b - l*u i) ≤ (l-K i i)*t^2 := by
    let v : ι → ℝ := Pi.single i t
    have hv : gramSum K v v = t * K i i * t := by
      rw [gram_single]
      simp [v, Pi.single_apply, mul_ite]
      ring
    have hq : gramSum K (u+v) (u+v) = l + 2*t*b + t*K i i*t := by
      rw [gram_add_right, gram_symm K hs (u+v) u, gram_symm K hs (u+v) v,
        gram_add_right, gram_add_right, gram_symm K hs u v, hv, gram_single]
      dsimp only [l, b]
      ring
    have hd : squareSum (u+v) = 1 + 2*t*u i + t^2 := by
      change ∑ j, (u j + v j)^2 = _
      simp only [add_sq, Finset.sum_add_distrib, ← show ∑ j, u j ^ 2 = 1 from hu]
      simp [v, Pi.single_apply, ite_pow, mul_comm]
      ring
    have hh := upper (u+v)
    rw [hq, hd] at hh
    linarith
  let d := b-l*u i
  let k := |l-K i i|+1
  have hk : 0 < k := by dsimp [k]; positivity
  have h := quad (d/k)
  change 2*(d/k)*d ≤ (l-K i i)*(d/k)^2 at h
  field_simp [hk.ne'] at h
  have hk' : l-K i i < 2*k := by dsimp [k]; linarith [le_abs_self (l-K i i), abs_nonneg (l-K i i)]
  have hd : d = 0 := by
    by_contra hne
    have hp := mul_pos (sub_pos.mpr hk') (sq_pos_of_ne_zero hne)
    nlinarith
  exact sub_eq_zero.mp hd

/-- Off-diagonal entries of the negated Gram matrix in the simple-root basis. -/
noncomputable def coupling (Q : CoxFactor) (i j : Q.B) : ℝ :=
  if i = j then 0 else -bf Q (simpleRoot i) (simpleRoot j)

private theorem coupling_symm (Q : CoxFactor) (i j : Q.B) : coupling Q i j = coupling Q j i := by
  by_cases e : i = j
  · subst j; rfl
  · simp [coupling, e, Ne.symm e, bf_comm Q (simpleRoot i) (simpleRoot j)]

private theorem coupling_nonneg (Q : CoxFactor) (i j : Q.B) : 0 ≤ coupling Q i j := by
  unfold coupling
  split
  · exact le_rfl
  next h =>
    simp only [bf, F16.Glue.geometricForm_simpleRoot_simpleRoot, neg_neg]
    by_cases hz : Q.M.M i j = 0
    · simp [hz]
    have hne := Q.M.off_diagonal i j h
    have ht : (2 : ℝ) ≤ Q.M.M i j := by exact_mod_cast (show 2 ≤ Q.M.M i j by omega)
    apply Real.cos_nonneg_of_mem_Icc
    exact ⟨le_trans (show -(Real.pi / 2) ≤ 0 by linarith [Real.pi_pos]) (by positivity),
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) ht⟩

private theorem coupling_diag (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hd : IsColDiag Q δ) (i j) :
    coupling Q (δ i) (δ j) = coupling Q i j := by
  simp [coupling, bf, F16.Glue.geometricForm_simpleRoot_simpleRoot, hd.1]

private theorem coupling_orth (Q : CoxFactor) {A B} (h : OrthNodes Q A B)
    {i j} (hi : i ∈ A) (hj : j ∈ B) : coupling Q i j = 0 := by
  simp [coupling, h i hi j hj]

private theorem strict_cut_left {α : Type} [DecidableEq α] {A B : Finset α} (hd : Disjoint A B) (hn : B.Nonempty) :
    A ⊂ A ∪ B := by
  obtain ⟨i, hi⟩ := hn
  exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).2
    ⟨i, Finset.mem_union_right _ hi, Finset.disjoint_right.mp hd hi⟩

/-- The positive weights solve the Perron equations on every component; the
eigenvalue is constant on each edge, and the weights respect the diagram action. -/
def ComponentWeights (Q : CoxFactor) (I : Finset Q.B) (δ : Equiv.Perm Q.B) (w l : Q.B → ℝ) : Prop :=
  (∀ i ∈ I, 0 < w i ∧ w (δ i) = w i) ∧
  (∀ i ∈ I, ∑ j ∈ I, coupling Q i j * w j = l i * w i) ∧
  ∀ i ∈ I, ∀ j ∈ I, coupling Q i j ≠ 0 → l i = l j

theorem exists_component_weights (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hd : IsColDiag Q δ)
    (h2 : ∀ i, δ (δ i) = i) (I : Finset Q.B) (hi : ∀ i, i ∈ I ↔ δ i ∈ I) :
    ∃ w l, ComponentWeights Q I δ w l := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hn
    · exact ⟨0, 0, by simp [ComponentWeights]⟩
    have : Nonempty (↥I) := by obtain ⟨i, hi⟩ := hn; exact ⟨⟨i, hi⟩⟩
    obtain ⟨u, lmax, hunit, hu, heig⟩ := nonnegative_eigenvector
      (fun i j : ↥I => coupling Q i j) (fun i j => coupling_nonneg Q i j) (fun i j => coupling_symm Q i j)
    let d : ↥I ≃ ↥I :=
      { toFun := fun i => ⟨δ i, (hi _).1 i.property⟩
        invFun := fun i => ⟨δ i, (hi _).1 i.property⟩
        left_inv := fun i => Subtype.ext (h2 _)
        right_inv := fun i => Subtype.ext (h2 _) }
    let v (i : Q.B) := if e : i ∈ I then u ⟨i,e⟩ + u (d ⟨i,e⟩) else 0
    have val (i : ↥I) : v i = u i + u (d i) := by simp [v, i.property]
    have vpos (i : Q.B) : 0 ≤ v i := by
      by_cases e : i ∈ I
      · exact (val ⟨i,e⟩).symm ▸ add_nonneg (hu _) (hu _)
      · simp [v, e]
    have vinv (i : Q.B) (e : i ∈ I) : v (δ i) = v i := by
      have eq : d (d ⟨i,e⟩) = ⟨i,e⟩ := Subtype.ext (h2 _)
      change v (d ⟨i,e⟩).val = v (⟨i,e⟩ : ↥I).val
      rw [val, val, eq, add_comm]
    have veig (i : ↥I) : ∑ j ∈ I, coupling Q i j * v j = lmax * v i := by
      rw [← Finset.sum_coe_sort]
      simp only [val, mul_add, Finset.sum_add_distrib, heig]
      congr 1
      calc
        _ = ∑ j : ↥I, coupling Q (d i) (d j) * u (d j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show coupling Q (d i) (d j) = coupling Q i j from coupling_diag Q hd i j]
        _ = _ := (d.sum_comp (fun j : ↥I => coupling Q (d i) j * u j)).trans (heig (d i))
    let A := I.filter (fun i => 0 < v i)
    let B := I.filter (fun i => v i = 0)
    have union : A ∪ B = I := by
      ext i
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun h =>
        (vpos i).eq_or_lt.elim (fun e => Or.inr ⟨h,e.symm⟩) (fun hp => Or.inl ⟨h,hp⟩)⟩
    have orth : OrthNodes Q B A := by
      intro i hBi j hAj
      obtain ⟨hiI, hz⟩ := Finset.mem_filter.mp hBi
      obtain ⟨hjI, hp⟩ := Finset.mem_filter.mp hAj
      have hsum := veig ⟨i, hiI⟩
      change ∑ j ∈ I, coupling Q i j * v j = lmax * v i at hsum
      rw [hz, mul_zero] at hsum
      have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (coupling_nonneg Q i j) (vpos j))).1 hsum j hjI
      have hij : i ≠ j := fun e => hp.ne' (e ▸ hz)
      simpa [coupling, hij] using (mul_eq_zero.mp e).resolve_right hp.ne'
    have hA : A.Nonempty := by
      by_contra hnone
      have hz (i : ↥I) : u i = 0 := by
        have hv : ¬0 < v i := fun hp => hnone ⟨i, Finset.mem_filter.mpr ⟨i.property,hp⟩⟩
        rw [val] at hv
        linarith [hu i, hu (d i)]
      simp [squareSum, hz] at hunit
    have hB : B ⊂ I := by
      rw [← union]
      simpa only [Finset.union_comm B A] using strict_cut_left (orthNodes_disjoint Q orth) hA
    have stable (i) : i ∈ B ↔ δ i ∈ B := by
      simp only [B, Finset.mem_filter]
      exact ⟨fun h => ⟨(hi i).1 h.1, (vinv i h.1).trans h.2⟩,
        fun h => ⟨(hi i).2 h.1, (vinv i ((hi i).2 h.1)).symm.trans h.2⟩⟩
    obtain ⟨w, l, hw, hel, hc⟩ := ih B hB stable
    let W (i) := if i ∈ B then w i else v i
    let L (i) := if i ∈ B then l i else lmax
    have dis := orthNodes_disjoint Q orth
    refine ⟨W, L, ?_, ?_, ?_⟩
    · intro i hiI
      by_cases e : i ∈ B
      · simpa [W, e, (stable i).1 e] using hw i e
      · have ha : i ∈ A := (Finset.mem_union.mp (union.symm ▸ hiI)).resolve_right e
        exact ⟨by simpa [W, e] using (Finset.mem_filter.mp ha).2,
          by simpa [W, e, mt (stable i).2 e] using vinv i hiI⟩
    · intro i hiI
      by_cases e : i ∈ B
      · rw [← union, Finset.sum_union dis.symm]
        have ha : ∑ j ∈ A, coupling Q i j * W j = 0 := Finset.sum_eq_zero
          (fun j hj => by rw [coupling_orth Q orth e hj, zero_mul])
        rw [ha, zero_add]
        rw [Finset.sum_congr rfl (fun j (hj : j ∈ B) =>
          show coupling Q i j * W j = coupling Q i j * w j by simp [W,hj])]
        simpa [W, L, e] using hel i e
      · have ha : i ∈ A := (Finset.mem_union.mp (union.symm ▸ hiI)).resolve_right e
        calc
          _ = ∑ j ∈ I, coupling Q i j * v j := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : j ∈ B
            · rw [coupling_orth Q (orthNodes_symm Q orth) ha hj, zero_mul, zero_mul]
            · simp [W,hj]
          _ = _ := by simpa only [W,L,ite_eq_right e] using veig ⟨i,hiI⟩
    · intro i hiI j hjI hn
      by_cases ei : i ∈ B <;> by_cases ej : j ∈ B
      · simpa [L,ei,ej] using hc i ei j ej hn
      · exact (hn (coupling_orth Q orth ei ((Finset.mem_union.mp (union.symm ▸ hjI)).resolve_right ej))).elim
      · exact (hn (coupling_orth Q (orthNodes_symm Q orth) ((Finset.mem_union.mp (union.symm ▸ hiI)).resolve_right ei) ej)).elim
      · simp [L,ei,ej]

private noncomputable def subsystemCoords (Q : CoxFactor) (D : Finset Q.B) :
    HXAP.VI Q D →ₗ[ℝ] HXAP.VI Q D :=
  ((rootCoords Q D).comp (HXAP.VI Q D).subtype).codRestrict _ (fun x => coords_vi Q D x)

private theorem subsystemCoords_inj (Q : CoxFactor) (D : Finset Q.B) :
    Function.Injective (subsystemCoords Q D) := by
  intro x y h
  have hz : rootCoords Q D (x - y) = 0 := by
    change rootCoords Q D ((x : Q.B →₀ ℝ) - y) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  have hmem : ((x : Q.B →₀ ℝ) - y) ∈ coneInVI Q D ⊥ := ⟨(HXAP.VI Q D).sub_mem x.2 y.2, hz⟩
  rw [coneInVI_bot] at hmem
  exact Subtype.ext (sub_eq_zero.mp hmem)

private theorem exists_dual (Q : CoxFactor) {D : Finset Q.B} {i} (hi : i ∈ D) :
    ∃ z ∈ HXAP.VI Q D, ∀ j ∈ D, 2 * bf Q (simpleRoot j) z = if j = i then 1 else 0 := by
  classical
  let s : ℝ := if Q.chi.colour i then 1 else -1
  have surj : Function.Surjective (subsystemCoords Q D) :=
    @LinearMap.surjective_of_injective ℝ (HXAP.VI Q D) _ _ _ _ (subsystemCoords Q D) (subsystemCoords_inj Q D)
  obtain ⟨z, hz⟩ := surj ⟨s • simpleRoot i, (HXAP.VI Q D).smul_mem s (simple_in_VI Q hi)⟩
  refine ⟨z, z.property, fun j hj => ?_⟩
  have e := DFunLike.congr_fun (congrArg Subtype.val hz) j
  change rootCoords Q D z j = (s • simpleRoot i) j at e
  rw [rootCoords_apply, ite_eq_left hj, bf_comm] at e
  by_cases h : j = i
  · subst j
    cases hcol : Q.chi.colour i <;> simp [hcol,s,simpleRoot] at e ⊢ <;> linarith
  · cases hcol : Q.chi.colour j <;> simp [h,simpleRoot,hcol,Ne.symm h] at e ⊢ <;> linarith

private theorem same_colour_pair (Q : CoxFactor) {i j : Q.B} (hc : Q.chi.colour i = Q.chi.colour j) :
    bf Q (simpleRoot i) (simpleRoot j) = if i = j then 1 else 0 := by
  classical
  let D : Finset Q.B := {i,j}
  have hcol (k) (hk : k ∈ D) : Q.chi.colour k = Q.chi.colour i := by
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rfl
    · exact hc.symm
  have he : bf Q (simpleRoot i) (simpleRoot j) = simpleRoot j i := by
    have hi : i ∈ D := by simp [D]
    have hj : j ∈ D := by simp [D]
    cases e : Q.chi.colour i
    · exact mono_pair Q .S (fun k hk => (hcol k hk).trans e) (simple_in_VI Q hj) hi
    · exact mono_pair Q .SR (fun k hk => (hcol k hk).trans e) (simple_in_VI Q hj) hi
  rw [he]
  by_cases e : i = j <;> simp [simpleRoot, e, Ne.symm]

private theorem adj_nonorth (Q : CoxFactor) {i j} (h : (coxeterGraph Q.M).Adj i j) :
    bf Q (simpleRoot i) (simpleRoot j) ≠ 0 := by
  have hne : i ≠ j := h.ne
  have hm : Q.M.M i j ≠ 2 := by
    change i ≠ j ∧ (Q.M.M i j ≠ 2 ∨ Q.M.M j i ≠ 2) at h
    simpa only [Q.M.symmetric j i, or_self] using h.2
  simp only [bf, F16.Glue.geometricForm_simpleRoot_simpleRoot, neg_ne_zero]
  by_cases hz : Q.M.M i j = 0
  · simp [hz]
  have hM := Q.M.off_diagonal i j hne
  have ht : (2 : ℝ) < Q.M.M i j := by exact_mod_cast (show 2 < Q.M.M i j by omega)
  apply ne_of_gt
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨lt_of_lt_of_le (show -(Real.pi/2) < 0 by linarith [Real.pi_pos]) (by positivity),
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) ht⟩

/-- The signed colour sum restricted to D, without the sign. -/
private noncomputable def colourSum (Q : CoxFactor) (D : Finset Q.B) (c : Bool) (w : Q.B → ℝ) : Q.B →₀ ℝ :=
  ∑ i ∈ D, (if Q.chi.colour i = c then w i else 0) • simpleRoot i

private theorem colourSum_pair (Q : CoxFactor) {D w s} (he : ∀ i ∈ D, ∑ j ∈ D, coupling Q i j * w j = s*w i)
    (c : Bool) {i : Q.B} (hi : i ∈ D) :
    bf Q (simpleRoot i) (colourSum Q D c w) = if Q.chi.colour i = c then w i else -(s*w i) := by
  classical
  simp only [colourSum, bf, map_sum, map_smul, smul_eq_mul]
  by_cases h : Q.chi.colour i = c
  · rw [ite_eq_left h, Finset.sum_eq_single i]
    · simp [h, show (CoxeterMatrix.geometricForm Q.M) (simpleRoot i) (simpleRoot i) = 1 by
        simpa [bf] using same_colour_pair Q (i := i) rfl]
    · intro j _ hn
      by_cases hj : Q.chi.colour j = c
      · have hh := same_colour_pair Q (h.trans hj.symm)
        simp only [ite_eq_right hn.symm] at hh
        simp [bf] at hh
        simp [hh]
      · simp [hj]
    · exact fun hn => (hn hi).elim
  · rw [ite_eq_right h, ← he i hi, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : Q.chi.colour j = c
    · have hij : i ≠ j := fun e => h (e ▸ hj)
      simp [hj, coupling, hij, bf, mul_comm]
    · have hcol : Q.chi.colour i = Q.chi.colour j := by
        cases c <;> simp_all
      by_cases hij : i = j
      · simp [hij,hj,coupling]
      · have hh := same_colour_pair Q hcol
        simp [hij] at hh
        simp [coupling,hij,hj,hh]

/-- Simultaneous reflection in any chosen subset of a colour. -/
private theorem colour_reflection (Q : CoxFactor) (c : Bool) (A : Finset Q.B)
    (hc : ∀ i ∈ A, Q.chi.colour i = c) : ∃ g ∈ F16.parabolic Q.cs (A : Set Q.B), ∀ x,
    grp Q g x = x - ∑ i ∈ A, (2 * bf Q (simpleRoot i) x) • simpleRoot i := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1, Subgroup.one_mem _, by simp [grp]⟩
  | @insert i A hi ih =>
    obtain ⟨g,hg,eg⟩ := ih (fun k hk => hc k (Finset.mem_insert_of_mem hk))
    have hsub : (A : Set Q.B) ⊆ (↑(insert i A) : Set Q.B) := by simp
    have hg' := Subgroup.closure_mono (Set.image_mono (f := Q.cs.simple) hsub) hg
    have hsi : Q.cs.simple i ∈ F16.parabolic Q.cs (↑(insert i A) : Set Q.B) :=
      Subgroup.subset_closure ⟨i, Finset.mem_insert_self .., rfl⟩
    refine ⟨Q.cs.simple i * g, Subgroup.mul_mem _ hsi hg', fun x => ?_⟩
    have eq : bf Q (simpleRoot i) (grp Q g x) = bf Q (simpleRoot i) x := by
      rw [eg]
      simp only [bf, map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_self]
      apply Finset.sum_eq_zero
      intro j hj
      have e := same_colour_pair Q ((hc i (Finset.mem_insert_self ..)).trans
        (hc j (Finset.mem_insert_of_mem hj)).symm)
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      change _ * bf Q (simpleRoot i) (simpleRoot j) = 0
      simp [e, hij]
    rw [show grp Q (Q.cs.simple i * g) x = grp Q (Q.cs.simple i) (grp Q g x) from
      F16.Glue.geometricRepresentation_mul_apply ..]
    change _ = _
    rw [show grp Q (Q.cs.simple i) (grp Q g x) = grp Q g x -
      (2 * bf Q (simpleRoot i) (grp Q g x)) • simpleRoot i from F16.Glue.geometricRepresentation_simple_apply ..,
      eq, eg, Finset.sum_insert hi]
    abel

private def colourNodes (Q : CoxFactor) (D : Finset Q.B) (c : Bool) := D.filter (fun i => Q.chi.colour i = c)

private theorem sum_colour (Q : CoxFactor) (D : Finset Q.B) (c : Bool) (w : Q.B → ℝ) :
    ∑ i ∈ colourNodes Q D c, w i • simpleRoot i = colourSum Q D c w := by
  classical
  simp only [colourNodes, Finset.sum_filter, colourSum, ite_smul, zero_smul]

/-- On the Perron plane, the action of all reflections of one colour is a single reflection. -/
private theorem block_on_plane (Q : CoxFactor) {D w s}
    (he : ∀ i ∈ D, ∑ j ∈ D, coupling Q i j * w j = s * w i)
    (c d : Bool) {g : Q.G} (hg : ∀ x, grp Q g x = x -
      ∑ i ∈ colourNodes Q D c, (2 * bf Q (simpleRoot i) x) • simpleRoot i) :
    grp Q g (colourSum Q D d w) = colourSum Q D d w -
      (if c = d then 2 else -(2*s)) • colourSum Q D c w := by
  classical
  rw [hg, ← sum_colour Q D c w, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi,hiC⟩ := Finset.mem_filter.mp hi
  rw [colourSum_pair Q he d hi, hiC, smul_smul]
  by_cases e : c = d <;> simp [e] <;> ring_nf

private def IsColourBlock (Q : CoxFactor) (D : Finset Q.B) (c : Bool) (g : Q.G) : Prop :=
  g ∈ F16.parabolic Q.cs (D : Set Q.B) ∧
    ∀ x, grp Q g x = x - ∑ i ∈ colourNodes Q D c, (2 * bf Q (simpleRoot i) x) • simpleRoot i

private theorem block_exists (Q : CoxFactor) (D : Finset Q.B) (c : Bool) : ∃ g, IsColourBlock Q D c g := by
  obtain ⟨g,hg,e⟩ := colour_reflection Q c (colourNodes Q D c) (fun _ hi => (Finset.mem_filter.mp hi).2)
  have h : ((colourNodes Q D c : Finset Q.B) : Set Q.B) ⊆ D := fun _ hi => (Finset.mem_filter.mp hi).1
  exact ⟨g, Subgroup.closure_mono (Set.image_mono (f := Q.cs.simple) h) hg, e⟩

private def colourWords (Q : CoxFactor) (D : Finset Q.B) : Submonoid Q.G :=
  Submonoid.closure {g | ∃ c, IsColourBlock Q D c g}

private noncomputable def PerronPlane (Q : CoxFactor) (D : Finset Q.B) (w : Q.B → ℝ) :=
  Submodule.span ℝ (Set.range (fun c => colourSum Q D c w))

private theorem word_plane (Q : CoxFactor) {D w s}
    (he : ∀ i ∈ D, ∑ j ∈ D, coupling Q i j * w j = s * w i)
    {g} (hg : g ∈ colourWords Q D) {x} (hx : x ∈ PerronPlane Q D w) :
    grp Q g x ∈ PerronPlane Q D w := by
  induction hg using Submonoid.closure_induction generalizing x with
  | mem g hg =>
    obtain ⟨c,hc⟩ := hg
    apply (show PerronPlane Q D w ≤ (PerronPlane Q D w).comap (grp Q g) from ?_) hx
    apply Submodule.span_le.mpr
    rintro _ ⟨d,rfl⟩
    change grp Q g (colourSum Q D d w) ∈ PerronPlane Q D w
    rw [block_on_plane Q he c d hc.2]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨d,rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨c,rfl⟩))
  | one => simpa [grp] using hx
  | mul g k _ _ hg hk =>
    rw [show grp Q (g*k) x = grp Q g (grp Q k x) from F16.Glue.geometricRepresentation_mul_apply ..]
    exact hg (hk hx)

private theorem par_vi (Q : CoxFactor) {D : Finset Q.B} {g : Q.G}
    (hg : g ∈ F16.parabolic Q.cs (D : Set Q.B)) {x} (hx : x ∈ HXAP.VI Q D) :
    grp Q g x ∈ HXAP.VI Q D := by
  apply (mem_VI Q D _).2
  intro i hi
  have hsub : (D : Set Q.B) ⊆ {j | j ≠ i} := fun j hj e => hi (e ▸ hj)
  rw [parabolic_coordinate Q i (Subgroup.closure_mono (Set.image_mono (f := Q.cs.simple) hsub) hg)]
  exact (mem_VI Q D x).1 hx i hi

private theorem root_image (Q : CoxFactor) (g : Q.G) {r} (hr : r ∈ roots Q.cs) :
    grp Q g r ∈ roots Q.cs := by
  obtain ⟨v,i,rfl⟩ := hr
  exact ⟨g*v,i,F16.Glue.geometricRepresentation_mul_apply ..⟩

private theorem root_minus (Q : CoxFactor) {r} (hr : r ∈ roots Q.cs) : -r ∈ roots Q.cs := by
  obtain ⟨v,i,rfl⟩ := hr
  refine ⟨v * Q.cs.simple i, i, ?_⟩
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_simpleRoot,map_neg]

private theorem pair_pull (Q : CoxFactor) (g : Q.G) (r x : Q.B →₀ ℝ) :
    bf Q r (grp Q g x) = bf Q (grp Q g⁻¹ r) x := by
  conv_lhs => arg 2; rw [← grp_inv_apply Q g r]
  exact F16.Glue.geometricForm_geometricRepresentation ..

private theorem part_pair (Q : CoxFactor) {A : Finset Q.B} {c : Bool} (hc : ∀ i ∈ A, Q.chi.colour i = c)
    {g : Q.G} (hg : ∀ x, grp Q g x = x - ∑ i ∈ A, (2 * bf Q (simpleRoot i) x) • simpleRoot i)
    (x : Q.B →₀ ℝ) {j} (hj : Q.chi.colour j = c) :
    bf Q (simpleRoot j) (grp Q g x) =
      if j ∈ A then -bf Q (simpleRoot j) x else bf Q (simpleRoot j) x := by
  classical
  rw [hg]
  have each (i) (hi : i ∈ A) := same_colour_pair Q (hj.trans (hc i hi).symm)
  simp only [bf] at each ⊢
  simp only [map_sub,map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_congr rfl fun i hi => congrArg (_ * ·) (each i hi)]
  by_cases he : j ∈ A <;> simp [mul_ite,he] <;> ring

private theorem block_coord (Q : CoxFactor) {D c g} (h : IsColourBlock Q D c g) (x : Q.B →₀ ℝ) (i) :
    grp Q g x i = x i - if i ∈ colourNodes Q D c then 2 * bf Q (simpleRoot i) x else 0 := by
  classical
  rw [h.2,Finsupp.sub_apply,Finsupp.finsetSum_apply]
  simp [simpleRoot, Finsupp.single_apply]

private theorem block_square (Q : CoxFactor) {D c g} (h : IsColourBlock Q D c g) (x : Q.B →₀ ℝ) :
    grp Q g (grp Q g x) = x := by
  classical
  ext i
  rw [block_coord Q h,block_coord Q h]
  by_cases hi : i ∈ colourNodes Q D c
  · have hp := part_pair Q (fun j hj => (Finset.mem_filter.mp hj).2) h.2 x (Finset.mem_filter.mp hi).2
    rw [if_pos (show i ∈ {j ∈ D | Q.chi.colour j = c} from hi)] at hp
    simp only [hp, if_pos hi]
    ring
  · simp [hi]

private theorem coord_difference (Q : CoxFactor) {D b v} (hb : IsColourBlock Q D true b)
    (hv : IsColourBlock Q D false v) (x : Q.B →₀ ℝ) : rootCoords Q D x = grp Q v x - grp Q b x := by
  classical
  ext i
  simp only [rootCoords_apply,Finsupp.sub_apply,block_coord Q hb,block_coord Q hv,bf_comm Q x (simpleRoot i)]
  by_cases hi : i ∈ D <;> cases hc : Q.chi.colour i <;> simp [colourNodes,hi,hc] <;> ring

private noncomputable def dual (Q : CoxFactor) (D : Finset Q.B) (i : ↥D) : Q.B →₀ ℝ :=
  Classical.choose (exists_dual Q i.property)

private theorem dual_mem (Q : CoxFactor) {D : Finset Q.B} (i : ↥D) : dual Q D i ∈ HXAP.VI Q D :=
  (Classical.choose_spec (exists_dual Q i.property)).1

private theorem dual_pair (Q : CoxFactor) {D : Finset Q.B} (i : ↥D) {j} (hj : j ∈ D) :
    2 * bf Q (simpleRoot j) (dual Q D i) = if j = i.val then 1 else 0 :=
  (Classical.choose_spec (exists_dual Q i.property)).2 j hj

private theorem rootCoords_eps_pair (Q : CoxFactor) {D x r} (hr : r ∈ HXAP.VI Q D) :
    F26.epsForm Q.chi.colour (rootCoords Q D x) r = 2 * bf Q r x := by
  classical
  conv_rhs => arg 2; arg 2; rw [root_expansion Q r]
  simp only [F26.epsForm,bf,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ D
  · rw [rootCoords_apply,ite_eq_left hi,bf_comm Q x (simpleRoot i)]
    cases c : Q.chi.colour i <;> simp [c,bf] <;> ring
  · simp [(mem_VI Q D r).mp hr i hi]

private noncomputable abbrev E (Q : CoxFactor) := F26.epsForm Q.chi.colour

private theorem E_symm (Q : CoxFactor) (a b : Q.B →₀ ℝ) : E Q a b = E Q b a := by
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem E_simple (Q : CoxFactor) (i : Q.B) (b : Q.B →₀ ℝ) :
    E Q (simpleRoot i) b = (if Q.chi.colour i then 1 else -1) * b i := by
  classical
  simp [E,F26.epsForm,simpleRoot,Finsupp.single_apply,mul_ite,ite_mul]

private theorem E_minus (Q : CoxFactor) (a b : Q.B →₀ ℝ) : E Q (-a) b = -E Q a b := by
  simp only [E,F26.epsForm,Finsupp.neg_apply,mul_neg,neg_mul,Finset.sum_neg_distrib]

private theorem E_erase (Q : CoxFactor) {r : Q.B →₀ ℝ} {j} (hr : r j = 0) (a : Q.B →₀ ℝ) :
    E Q r (a.erase j) = E Q r a := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = j
  · subst i; simp [hr]
  · rw [Finsupp.erase_ne h]

private theorem block_adjoint (Q : CoxFactor) {D c b v}
    (hb : IsColourBlock Q D c b) (hv : IsColourBlock Q D (!c) v)
    {a r : Q.B →₀ ℝ} (ha : a ∈ HXAP.VI Q D) (hr : r ∈ HXAP.VI Q D) :
    E Q (grp Q b a) r = - E Q a (grp Q v r) := by
  obtain ⟨x,hx⟩ := (@LinearMap.surjective_of_injective ℝ (HXAP.VI Q D) _ _ _ _
    (subsystemCoords Q D) (subsystemCoords_inj Q D)) ⟨a,ha⟩
  have ee : rootCoords Q D x = a := congrArg Subtype.val hx
  have conj : grp Q b (rootCoords Q D x) = -rootCoords Q D (grp Q v x) := by
    cases c
    · rw [coord_difference Q hv hb,coord_difference Q hv hb,map_sub,block_square Q hb,block_square Q hv,neg_sub]
    · rw [coord_difference Q hb hv,coord_difference Q hb hv,map_sub,block_square Q hb,block_square Q hv,neg_sub]
  have pair : bf Q r (grp Q v x) = bf Q (grp Q v r) x := by
    have vv := block_square Q hv (grp Q v⁻¹ r)
    rw [grp_inv_apply] at vv
    rw [pair_pull,vv.symm]
  rw [← ee,conj,E_minus]
  unfold E
  rw [rootCoords_eps_pair Q hr,rootCoords_eps_pair Q (par_vi Q hv.1 hr),pair]

private theorem coloured_simple_image (Q : CoxFactor) {D c g i} (hg : IsColourBlock Q D c g)
    (hi : i ∈ D) (hcol : Q.chi.colour i = c) : grp Q g (simpleRoot i) = -simpleRoot i := by
  ext j
  rw [block_coord Q hg]
  by_cases hj : j ∈ colourNodes Q D c
  · have hC := (Finset.mem_filter.mp hj).2
    rw [if_pos hj,same_colour_pair Q (hC.trans hcol.symm)]
    by_cases e : j = i <;> simp [e,simpleRoot,Ne.symm] <;> norm_num
  · have ne : i ≠ j := fun e => hj (e ▸ Finset.mem_filter.mpr ⟨hi,hcol⟩)
    simp [hj,simpleRoot,ne]

private theorem block_apos (Q : CoxFactor) {D c g} (hg : IsColourBlock Q D c g)
    {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hD : a ∈ HXAP.VI Q D)
    (hop : ∀ i, Q.chi.colour i ≠ c → 0 ≤ a i) : grp Q g a ∈ aPos Q.cs := by
  classical
  rcases (F16.mem_aPos Q.cs a).mp ha with pos | ⟨i,rfl⟩
  · have hr := root_image Q g pos.1
    rcases root_signs Q hr with hp | hn
    · exact (F16.mem_aPos Q.cs _).2 (Or.inl ⟨hr,hp⟩)
    have outside (i) (h : Q.chi.colour i ≠ c) : a i = 0 := by
      have e := hn i
      simp [Finsupp.neg_apply,block_coord Q hg,colourNodes,h] at e
      exact le_antisymm e (pos.2 i)
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hz
      exact root_ne_zero' Q pos.1 (by ext i; exact hz i)
    have hiD : i ∈ D := by by_contra h; exact hi ((mem_VI Q D a).1 hD i h)
    have hiC : Q.chi.colour i = c := by by_contra h; exact hi (outside i h)
    have pair : bf Q (simpleRoot i) a = a i := by
      have ha' : a ∈ HXAP.VI Q (colourNodes Q D c) := (mem_VI Q _ _).2 fun j hj => by
        by_cases h : j ∈ D
        · exact outside j (fun e => hj (Finset.mem_filter.mpr ⟨h,e⟩))
        · exact (mem_VI Q D a).1 hD j h
      have ii : i ∈ colourNodes Q D c := Finset.mem_filter.mpr ⟨hiD,hiC⟩
      cases c
      · exact mono_pair Q .S (I := colourNodes Q D false) (fun _ hj => (Finset.mem_filter.mp hj).2) ha' ii
      · exact mono_pair Q .SR (I := colourNodes Q D true) (fun _ hj => (Finset.mem_filter.mp hj).2) ha' ii
    have sign := root_signs Q (root_image Q (Q.cs.simple i) pos.1)
    have form : grp Q (Q.cs.simple i) a = a - (2*a i) • simpleRoot i := by
      rw [← pair]; exact F16.Glue.geometricRepresentation_simple_apply ..
    rw [form] at sign
    have support (j) (hj : i ≠ j) : a j = 0 := by
      rcases sign with p | n
      · have le := p i
        simp [simpleRoot] at le
        linarith [lt_of_le_of_ne (pos.2 i) hi.symm]
      · have le := n j
        simp [simpleRoot,hj] at le
        exact le_antisymm le (pos.2 j)
    have single : a = a i • simpleRoot i := by
      ext j
      by_cases e : i = j <;> simp [simpleRoot,e,support j]
    have norm : bf Q a a = 1 := by
      obtain ⟨w,k,ek⟩ := pos.1
      rw [← ek]
      exact (F16.Glue.geometricForm_geometricRepresentation ..).trans (by simpa [bf] using same_colour_pair Q (i:=k) rfl)
    conv_lhs at norm => arg 2; rw [single]
    rw [show bf Q (a i • simpleRoot i) a = a i * bf Q (simpleRoot i) a by simp [bf],pair] at norm
    have e : a i = 1 := by nlinarith [pos.2 i]
    rw [e,one_smul] at single
    rw [single,coloured_simple_image Q hg hiD hiC]
    exact neg_mem Q i
  · have ci : Q.chi.colour i = c := by by_contra h; have := hop i h; norm_num [simpleRoot] at this
    have hi : i ∈ D := by
      by_contra h
      have hz := (mem_VI Q D _).1 hD i h
      simp [simpleRoot] at hz
    rw [map_neg,coloured_simple_image Q hg hi ci,neg_neg]
    exact pos_mem Q i

private def BlackException (Q : CoxFactor) (a : Q.B →₀ ℝ) : Prop :=
  ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i

private theorem tau_effect (Q : CoxFactor) {D b} (hb : IsColourBlock Q D true b)
    {a z} (hz : z ∈ HXAP.VI Q D) (h : ¬BlackException Q a) :
    E Q z (F26.tauC (colouring26 Q) true a) = E Q z (grp Q b a) := by
  unfold F26.tauC
  split
  next yes =>
    obtain ⟨i,hi,ha⟩ := yes
    exact (h ⟨i,by simpa [colouring26] using hi,ha⟩).elim
  · apply Finset.sum_congr rfl
    intro i _
    change _ * z i * (grp Q (Q.chi.prod true) a i) = _
    by_cases hi : i ∈ D
    · simp [block_coord Q hb,prod_coord,colourNodes,hi]
    · simp [(mem_VI Q D z).1 hz i hi]

private theorem tau_white (Q : CoxFactor) {i : Q.B} (hi : Q.chi.colour i = false) :
    F26.tauC (colouring26 Q) true (-simpleRoot i) = -simpleRoot i := by
  unfold F26.tauC
  rw [if_pos (show ∃ j, (colouring26 Q).colour j ≠ true ∧ -simpleRoot i = -F26.simpleRoot j from
    ⟨i,by simp [colouring26,hi],rfl⟩)]

private theorem white_linear_le (Q : CoxFactor) {D b} (hb : IsColourBlock Q D true b)
    {i} (hi : Q.chi.colour i = false) {z : Q.B →₀ ℝ} (hz : ∀ j, Q.chi.colour j = true → 0 ≤ z j) :
    E Q z (grp Q b (-simpleRoot i)) ≤ E Q z (-simpleRoot i) := by
  apply Finset.sum_le_sum
  intro j _
  rw [block_coord Q hb]
  by_cases hj : j ∈ colourNodes Q D true
  · have hc := (Finset.mem_filter.mp hj).2
    have hn : j ≠ i := fun e => by simp [e,hi] at hc
    have hpos := coupling_nonneg Q j i
    simp only [coupling,if_neg hn] at hpos
    simp only [hc,if_true,ite_true,if_pos hj,Finsupp.neg_apply,one_mul]
    have form : bf Q (simpleRoot j) (-simpleRoot i) = -bf Q (simpleRoot j) (simpleRoot i) := by simp [bf]
    rw [form]
    nlinarith [mul_nonneg (hz j hc) hpos]
  · rw [if_neg hj,sub_zero]

private def OtherNonneg (Q : CoxFactor) (c : Bool) (a : Q.B →₀ ℝ) : Prop := ∀ i, Q.chi.colour i ≠ c → 0 ≤ a i

private theorem unchanged_other (Q : CoxFactor) {D c g} (hg : IsColourBlock Q D c g)
    {a} (ha : OtherNonneg Q c a) : OtherNonneg Q c (grp Q g a) := by
  intro i hi
  simpa [block_coord Q hg,colourNodes,hi] using ha i hi

private theorem block_pair_test (Q : CoxFactor) {D c b} (hb : IsColourBlock Q D true b)
    {a z : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hz : z ∈ aPos Q.cs) (aD : a ∈ HXAP.VI Q D) (zD : z ∈ HXAP.VI Q D)
    (aN : OtherNonneg Q c a) (zN : OtherNonneg Q c z) :
    Compat Q.chi a z ↔ a ≠ z ∧ E Q a (grp Q b z) ≤ 0 ∧ E Q z (grp Q b a) ≤ 0 := by
  rw [F49.C1Api.compat_iff_fzDC Q.cs Q.chi (colouring26 Q) rfl a ha z hz]
  simp only [F26.fzDC, max_eq_right_iff, max_le_iff]
  change ((E Q a (F26.tauC (colouring26 Q) true z) ≤ 0 ∧ E Q (F26.tauC (colouring26 Q) true a) z ≤ 0) ∧ a ≠ z) ↔ _
  rw [E_symm Q (F26.tauC (colouring26 Q) true a) z]
  have rule {x y} (xD : x ∈ HXAP.VI Q D) (xN : OtherNonneg Q c x) (yN : OtherNonneg Q c y) :
      E Q x (grp Q b y) ≤ E Q x (F26.tauC (colouring26 Q) true y) ∧
      (E Q x (F26.tauC (colouring26 Q) true y) = E Q x (grp Q b y) ∨
       E Q x (F26.tauC (colouring26 Q) true y) = E Q y (grp Q b x)) := by
    by_cases he : BlackException Q y
    · obtain ⟨i,hi,rfl⟩ := he
      have hc : c = false := by
        cases c
        · rfl
        · have := yN i (by simp [hi]); norm_num [simpleRoot] at this
      rw [tau_white Q hi]
      refine ⟨white_linear_le Q hb hi (fun j hj => xN j (by simp [hc,hj])), Or.inr ?_⟩
      rw [E_symm Q x,E_minus,E_simple,E_minus,E_simple,block_coord Q hb]
      simp [colourNodes,hi]
    · rw [tau_effect Q hb xD he]
      exact ⟨le_rfl, Or.inl rfl⟩
  obtain ⟨l,e⟩ := rule aD aN zN
  obtain ⟨l',e'⟩ := rule zD zN aN
  change ((_ ≤ 0 ∧ _ ≤ 0) ∧ a ≠ z) ↔ _
  constructor
  · rintro ⟨⟨h,h'⟩,hn⟩; exact ⟨hn,l.trans h,l'.trans h'⟩
  · rintro ⟨hn,h,h'⟩
    exact ⟨⟨e.elim (fun eq => eq.symm ▸ h) (fun eq => eq.symm ▸ h'),
      e'.elim (fun eq => eq.symm ▸ h') (fun eq => eq.symm ▸ h)⟩,hn⟩

private theorem compat_block (Q : CoxFactor) {D c g} (hg : IsColourBlock Q D c g)
    {a z : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hz : z ∈ aPos Q.cs) (aD : a ∈ HXAP.VI Q D) (zD : z ∈ HXAP.VI Q D)
    (aN : OtherNonneg Q c a) (zN : OtherNonneg Q c z) (h : Compat Q.chi a z) :
    Compat Q.chi (grp Q g a) (grp Q g z) := by
  obtain ⟨b,hb⟩ := block_exists Q D true
  have form {x y} (xD : x ∈ HXAP.VI Q D) (yD : y ∈ HXAP.VI Q D) :
      E Q (grp Q g x) (grp Q b (grp Q g y)) = E Q y (grp Q b x) := by
    cases c
    · rw [block_adjoint Q hg hb xD (par_vi Q hb.1 (par_vi Q hg.1 yD)),block_square Q hb,
        E_symm Q x,block_adjoint Q hg hb yD xD,neg_neg]
    · have eq (t : Q.B →₀ ℝ) : grp Q b t = grp Q g t := (hb.2 t).trans (hg.2 t).symm
      rw [eq,block_square Q hg,eq,E_symm]
  obtain ⟨hn,le,le'⟩ := (block_pair_test Q hb ha hz aD zD aN zN).1 h
  apply (block_pair_test Q hb (block_apos Q hg ha aD aN) (block_apos Q hg hz zD zN)
    (par_vi Q hg.1 aD) (par_vi Q hg.1 zD) (unchanged_other Q hg aN) (unchanged_other Q hg zN)).2
  refine ⟨fun he => hn (by simpa only [block_square Q hg] using congrArg (grp Q g) he), ?_, ?_⟩
  · rwa [form aD zD]
  · rwa [form zD aD]

private theorem sv_vi (Q : CoxFactor) {D T} (hT : T ∈ supportedFaces Q D) {a} (ha : a ∈ T) :
    a ∈ HXAP.VI Q D := rootCone_vi Q hT (Submodule.subset_span ha)

private theorem sv_support (Q : CoxFactor) {D a} (ha : a ∈ HXAP.VI Q D) : a.support ⊆ D :=
  fun j hj => by by_contra hn; exact Finsupp.mem_support_iff.mp hj ((mem_VI Q D a).1 ha j hn)

private theorem subset_supported (Q : CoxFactor) {D T U} (hT : T ∈ supportedFaces Q D) (sub : U ⊆ T) :
    U ∈ supportedFaces Q D := by
  classical
  refine ⟨?_, fun a ha => hT.2 a (sub ha)⟩
  simp only [gammaC,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨fun _ ha => face_apos Q hT.1 (sub ha),fun _ ha _ hb => face_compat Q hT.1 (sub ha) (sub hb)⟩

private theorem rotated_face (Q : CoxFactor) {D c g} (hg : IsColourBlock Q D c g)
    {T} (hT : T ∈ supportedFaces Q D) (hn : ∀ a ∈ T, OtherNonneg Q c a) :
    T.image (grp Q g) ∈ supportedFaces Q D := by
  classical
  refine ⟨?_, ?_⟩
  · simp only [gammaC,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · intro a ha
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      exact block_apos Q hg (face_apos Q hT.1 hz) (sv_vi Q hT hz) (hn _ hz)
    · intro a ha b hb ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      exact compat_block Q hg (face_apos Q hT.1 hx) (face_apos Q hT.1 hy) (sv_vi Q hT hx) (sv_vi Q hT hy)
        (hn _ hx) (hn _ hy) (face_compat Q hT.1 hx hy (fun he => ne (congrArg (grp Q g) he)))
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    exact sv_support Q (par_vi Q hg.1 (sv_vi Q hT hz))

open Classical in
private theorem prune_other (Q : CoxFactor) {D T c} (hT : T ∈ supportedFaces Q D) {x} (hx : x ∈ rootCone Q T)
    (hn : OtherNonneg Q c x) : x ∈ rootCone Q (T.filter (OtherNonneg Q c)) := by
  classical
  obtain ⟨f,_,ef⟩ := Submodule.mem_span_finset.mp hx
  rw [← ef]
  apply Submodule.sum_mem
  intro a ha
  by_cases h : OtherNonneg Q c a
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_filter.mpr ⟨ha,h⟩))
  · obtain ⟨j,hj,hneg⟩ : ∃ j, Q.chi.colour j ≠ c ∧ a j < 0 := by
      unfold OtherNonneg at h
      push Not at h
      exact h
    have sign := (orbit_sign Q hT.1 0 j).resolve_left fun H => hneg.not_ge (H _ ha)
    have sum := DFunLike.congr_fun ef j
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,NNReal.smul_def,smul_eq_mul] at sum
    have z := Finset.sum_nonpos fun b hb => mul_nonpos_of_nonneg_of_nonpos (f b).coe_nonneg (sign b hb)
    have eq := (Finset.sum_eq_zero_iff_of_nonpos (fun b hb => mul_nonpos_of_nonneg_of_nonpos (f b).coe_nonneg (sign b hb))).1
      (le_antisymm z (sum ▸ hn j hj)) a ha
    have f0 : f a = 0 := by exact_mod_cast (mul_eq_zero.mp eq).resolve_right hneg.ne
    simp [f0]

private theorem cone_image (Q : CoxFactor) (g : Q.G) {T x} (hx : x ∈ rootCone Q T) :
    grp Q g x ∈ rootCone Q (T.image (grp Q g)) := by
  classical
  obtain ⟨f,_,ef⟩ := Submodule.mem_span_finset.mp hx
  rw [← ef,map_sum]
  apply Submodule.sum_mem
  intro a ha
  change grp Q g ((f a : ℝ) • a) ∈ _
  rw [map_smul]
  exact Submodule.smul_mem _ (f a) (Submodule.subset_span (Finset.mem_image_of_mem _ ha))

private def InOneCone (Q : CoxFactor) (D : Finset Q.B) (X : Set (Q.B →₀ ℝ)) : Prop :=
  ∃ T ∈ supportedFaces Q D, ∀ x ∈ X, x ∈ rootCone Q T

private def RootSignsAgree (Q : CoxFactor) (D : Finset Q.B) (X : Set (Q.B →₀ ℝ)) : Prop :=
  (∀ x ∈ X, x ∈ HXAP.VI Q D) ∧ ∀ r ∈ roots Q.cs, r ∈ HXAP.VI Q D →
    (∀ x ∈ X, 0 ≤ E Q r x) ∨ (∀ x ∈ X, E Q r x ≤ 0)

private theorem signs_image (Q : CoxFactor) {D c g} (hg : IsColourBlock Q D c g) {X}
    (hX : RootSignsAgree Q D X) : RootSignsAgree Q D (grp Q g '' X) := by
  obtain ⟨v,hv⟩ := block_exists Q D (!c)
  refine ⟨?_,fun r hr hD => ?_⟩
  · rintro _ ⟨x,hx,rfl⟩; exact par_vi Q hg.1 (hX.1 _ hx)
  have e {x} (hx : x ∈ X) : E Q r (grp Q g x) = -E Q (grp Q v r) x := by
    rw [E_symm,block_adjoint Q hg hv (hX.1 _ hx) hD,E_symm Q x]
  rcases hX.2 _ (root_image Q v hr) (par_vi Q hv.1 hD) with p | n
  · exact Or.inr (by rintro _ ⟨x,hx,rfl⟩; rw [e hx]; exact neg_nonpos.mpr (p _ hx))
  · exact Or.inl (by rintro _ ⟨x,hx,rfl⟩; rw [e hx]; exact neg_nonneg.mpr (n _ hx))

private theorem cone_undo (Q : CoxFactor) {D c g} (hg : IsColourBlock Q D c g) {X : Set (Q.B →₀ ℝ)}
    (hn : ∀ x ∈ X, OtherNonneg Q c x) (hold : InOneCone Q D (grp Q g '' X)) : InOneCone Q D X := by
  classical
  obtain ⟨T,hT,ht⟩ := hold
  let U := T.filter (OtherNonneg Q c)
  have hU := subset_supported Q hT (show U ⊆ T from Finset.filter_subset ..)
  refine ⟨_,rotated_face Q hg hU (fun _ hu => (Finset.mem_filter.mp hu).2),fun x hx => ?_⟩
  have h := cone_image Q g (prune_other Q hT (ht _ ⟨x,hx,rfl⟩) (unchanged_other Q hg (hn _ hx)))
  rwa [block_square Q hg] at h

private theorem negative_simple_extension (Q : CoxFactor) {D : Finset Q.B} {j} (hj : j ∈ D) {T}
    (hT : T ∈ supportedFaces Q (D.erase j)) : insert (-simpleRoot j) T ∈ supportedFaces Q D := by
  classical
  have comp {a} (ha : a ∈ T) : Compat Q.chi (-simpleRoot j) a :=
    (F49.C1Api.compat_neg_simple Q.cs Q.chi j _ (face_apos Q hT.1 ha)).2
      ((mem_VI Q _ a).1 (sv_vi Q hT ha) j (by simp))
  refine ⟨?_,?_⟩
  · simp only [gammaC,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact neg_mem Q j
      · exact face_apos Q hT.1 ha
    · intro a ha b hb hn
      rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hn rfl).elim
      · exact comp hb
      · exact ((F49.C1Api.compat_c1 Q.cs Q.chi).1 _ (face_apos Q hT.1 ha) _ (neg_mem Q j)).2 (comp ha)
      · exact face_compat Q hT.1 ha hb hn
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact sv_support Q ((HXAP.VI Q D).neg_mem (simple_in_VI Q hj))
    · exact (hT.2 _ ha).trans (Finset.erase_subset ..)

private theorem pop_negative (Q : CoxFactor) {D : Finset Q.B} {X} (hs : RootSignsAgree Q D X) {j : Q.B}
    (hj : j ∈ D) (neg : ∃ x ∈ X, x j < 0)
    (ih : ∀ Y, RootSignsAgree Q (D.erase j) Y → InOneCone Q (D.erase j) Y) : InOneCone Q D X := by
  classical
  have signs := hs.2 _ (simple_pos Q j).1 (simple_in_VI Q hj)
  obtain ⟨x,hx,hneg⟩ := neg
  have le (z) (hz : z ∈ X) : z j ≤ 0 := by
    rcases signs with p | n
    · have ex := p _ hx; have ez := p _ hz
      rw [E_simple] at ex ez
      cases hc : Q.chi.colour j <;> simp [hc] at ex ez <;> linarith
    · have ex := n _ hx; have ez := n _ hz
      rw [E_simple] at ex ez
      cases hc : Q.chi.colour j <;> simp [hc] at ex ez <;> linarith
  let Y := (fun a : Q.B →₀ ℝ => a.erase j) '' X
  have hY : RootSignsAgree Q (D.erase j) Y := by
    refine ⟨?_,fun r hr hD => ?_⟩
    · rintro _ ⟨a,ha,rfl⟩
      apply (mem_VI Q _ _).2
      intro k hk
      by_cases e : k = j
      · subst k; simp
      · rw [Finsupp.erase_ne e]
        exact (mem_VI Q D a).1 (hs.1 a ha) k (fun h => hk (Finset.mem_erase.mpr ⟨e,h⟩))
    have ze := (mem_VI Q _ _).1 hD j (by simp)
    rcases hs.2 r hr (vi_mono Q (Finset.erase_subset ..) hD) with p | n
    · exact Or.inl (by rintro _ ⟨a,ha,rfl⟩; rw [E_erase Q ze]; exact p _ ha)
    · exact Or.inr (by rintro _ ⟨a,ha,rfl⟩; rw [E_erase Q ze]; exact n _ ha)
  obtain ⟨T,hT,ht⟩ := ih Y hY
  refine ⟨_,negative_simple_extension Q hj hT,fun z hz => ?_⟩
  let K := rootCone Q (insert (-simpleRoot j) T)
  have e : z = z.erase j + (-z j) • (-simpleRoot j) := by
    ext i
    by_cases h : i = j <;> simp [h,Ne.symm,simpleRoot]
  rw [e]
  apply K.add_mem
  · have sub : rootCone Q T ≤ K := by
      apply Submodule.span_mono
      intro t ht
      exact Finset.mem_insert_of_mem ht
    exact sub (ht _ ⟨z,hz,rfl⟩)
  · exact K.smul_mem (⟨-z j,neg_nonneg.mpr (le _ hz)⟩ : ℝ≥0) (Submodule.subset_span (Finset.mem_insert_self ..))

private noncomputable def height (Q : CoxFactor) (D : Finset Q.B) (ρ x : Q.B →₀ ℝ) :=
  ∑ i ∈ D, ρ i * x i

private theorem lowering_block (Q : CoxFactor) (D : Finset Q.B) :
    ∃ ρ : Q.B →₀ ℝ, ∀ x ∈ HXAP.VI Q D, IsNonneg x → x ≠ 0 →
      ∃ c g, IsColourBlock Q D c g ∧ height Q D ρ (grp Q g x) < height Q D ρ x := by
  classical
  let ρ := ∑ i : ↥D, dual Q D i
  have hρ : ρ ∈ HXAP.VI Q D := Submodule.sum_mem _ (fun i _ => dual_mem Q i)
  have pair (i) (hi : i ∈ D) : 2 * bf Q (simpleRoot i) ρ = 1 := by
    simp only [ρ,bf,map_sum,Finset.mul_sum]
    have eq (j : ↥D) : 2 * ((CoxeterMatrix.geometricForm Q.M) (simpleRoot i)) (dual Q D j) = if (⟨i,hi⟩ : ↥D) = j then 1 else 0 := by
      by_cases h : i = j.val
      · simpa [bf,h,show (⟨i,hi⟩ : ↥D) = j from Subtype.ext h] using dual_pair Q j hi
      · simpa [bf,h,show (⟨i,hi⟩ : ↥D) ≠ j from fun e => h (congrArg Subtype.val e)] using dual_pair Q j hi
    simp [eq]
  refine ⟨ρ,fun x hx hn hnz => ?_⟩
  have dot : 0 < 2 * bf Q ρ x := by
    rw [bf_comm,root_expansion Q x]
    simp only [bf,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    have e (i) : 2 * (x i * ((CoxeterMatrix.geometricForm Q.M) (simpleRoot i)) ρ) = x i := by
      by_cases hi : i ∈ D
      · have h := pair i hi; unfold bf at h; linear_combination x i * h
      · simp [(mem_VI Q D x).1 hx i hi]
    simp only [e]
    apply Finset.sum_pos' (fun i _ => hn i)
    by_contra! hz
    exact hnz (by ext i; exact le_antisymm (hz i (Finset.mem_univ _)) (hn i))
  have expansion : ∑ i ∈ D, ρ i * (2 * bf Q (simpleRoot i) x) = 2 * bf Q ρ x := by
    conv_rhs => arg 2; arg 2; rw [root_expansion Q ρ]
    simp only [bf,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ D) (fun i _ hi => by rw [(mem_VI Q D ρ).1 hρ i hi]; ring)]
    apply Finset.sum_congr rfl; intro i _; ring
  obtain ⟨b,hb⟩ := block_exists Q D true
  obtain ⟨v,hv⟩ := block_exists Q D false
  have tot : (height Q D ρ x - height Q D ρ (grp Q b x)) + (height Q D ρ x - height Q D ρ (grp Q v x)) = 2 * bf Q ρ x := by
    rw [← expansion]
    unfold height
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [block_coord Q hb,block_coord Q hv]
    cases h : Q.chi.colour i <;> simp [colourNodes,hi,h] <;> ring
  by_cases h : height Q D ρ (grp Q b x) < height Q D ρ x
  · exact ⟨true,b,hb,h⟩
  · exact ⟨false,v,hv,by linarith⟩

theorem chamber_refinement_on (Q : CoxFactor) (D : Finset Q.B) (X : Set (Q.B →₀ ℝ))
    (hX : RootSignsAgree Q D X) : InOneCone Q D X := by
  classical
  induction D using Finset.strongInductionOn generalizing X with
  | _ D ih =>
    by_contra bad
    obtain ⟨x,hx,hn⟩ : ∃ x ∈ X, x ≠ 0 := by
      by_contra! h
      exact bad ⟨∅,by simp [supportedFaces,gammaC],fun z hz => h z hz ▸ Submodule.zero_mem _⟩
    obtain ⟨ρ,lower⟩ := lowering_block Q D
    let H := F16.parabolic Q.cs (D : Set Q.B)
    let := Fintype.ofFinite H
    let C := (Finset.univ : Finset H).filter fun g =>
      RootSignsAgree Q D (grp Q g.val '' X) ∧ ¬InOneCone Q D (grp Q g.val '' X)
    have one : (1 : H) ∈ C := by
      have eq : grp Q 1 '' X = X := by simpa [grp] using Set.image_id (s := X)
      simpa [C,eq] using And.intro hX bad
    obtain ⟨g,hg,minimal⟩ := Finset.exists_min_image C (fun g => height Q D ρ (grp Q g.val x)) ⟨1,one⟩
    obtain ⟨agree,fail⟩ := (Finset.mem_filter.mp hg).2
    have pos (z) (hz : z ∈ grp Q g.val '' X) : IsNonneg z := by
      intro j
      by_contra! hn
      have hj : j ∈ D := by by_contra h; have := (mem_VI Q D _).1 (agree.1 z hz) j h; linarith
      exact fail (pop_negative Q agree hj ⟨z,hz,hn⟩ (fun Y hy => ih _ (Finset.erase_ssubset hj) Y hy))
    have gx : grp Q g.val x ∈ grp Q g.val '' X := ⟨x,hx,rfl⟩
    have nz : grp Q g.val x ≠ 0 := by
      intro eq
      apply hn
      simpa only [map_zero,show grp Q g.val⁻¹ (grp Q g.val x) = x by simpa using grp_inv_apply Q g.val⁻¹ x] using congrArg (grp Q g.val⁻¹) eq
    obtain ⟨c,k,hk,less⟩ := lower _ (agree.1 _ gx) (pos _ gx) nz
    let kg : H := ⟨k*g.val,H.mul_mem hk.1 g.property⟩
    have eq : grp Q kg.val '' X = grp Q k '' (grp Q g.val '' X) := by
      rw [Set.image_image]
      exact congrArg (fun f : (Q.B →₀ ℝ) → (Q.B →₀ ℝ) => f '' X) (funext fun a => F16.Glue.geometricRepresentation_mul_apply Q.cs k g.val a)
    have member : kg ∈ C := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [eq]
      exact ⟨signs_image Q hk agree,fun h => fail (cone_undo Q hk (fun z hz i _ => pos z hz i) h)⟩
    exact less.not_ge (by simpa only [kg,grp,F16.Glue.geometricRepresentation_mul_apply] using minimal kg member)

private theorem chamber_signs_agree (Q : CoxFactor) (g : Q.G) :
    RootSignsAgree Q Finset.univ {a | InWeightChamber Q g a} := by
  refine ⟨fun a _ => (mem_VI Q _ _).2 (by simp),fun r hr hD => ?_⟩
  have eq (a) : E Q r a = 2 * bf Q (grp Q g (grp Q g⁻¹ r)) (lam Q a) := by
    rw [grp_inv_apply,E_symm]
    have he : rootCoords Q Finset.univ (lam Q a) = a := by
      ext i
      have hs := signed_coord Q a i
      rw [rootCoords_apply,ite_eq_left (Finset.mem_univ _),bf_comm]
      cases hi : Q.chi.colour i <;> simp [hi] at hs ⊢ <;> linarith
    exact (congrArg (fun z => E Q z r) he).symm.trans (rootCoords_eps_pair Q hD)
  rcases root_signs Q (root_image Q g⁻¹ hr) with p | n
  · exact Or.inl (fun a ha => eq a ▸ mul_nonneg (by norm_num) (chamber_pair_nonneg Q ha _ p))
  · refine Or.inr fun a ha => ?_
    have hp := chamber_pair_nonneg Q ha _ n
    rw [map_neg] at hp
    rw [eq]
    simp only [bf,map_neg,LinearMap.neg_apply,neg_nonneg] at hp
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hp

theorem chamber_class_exists (Q : CoxFactor) :
    ∃ cls : Q.G → Finset (Q.B →₀ ℝ), (∀ w, cls w ∈ gammaC Q.chi) ∧
      ∀ w a, InWeightChamber Q w a → a ∈ rootCone Q (cls w) := by
  classical
  have H (w : Q.G) := chamber_refinement_on Q _ _ (chamber_signs_agree Q w)
  choose cls mem hold using H
  exact ⟨cls,fun w => (mem w).1,hold⟩

private theorem global_eigen (Q : CoxFactor) : ∃ w : Q.B → ℝ, ∃ s : ℝ,
    (∀ i, 0 < w i) ∧ ∀ i, ∑ j, coupling Q i j * w j = s * w i := by
  classical
  have diag : IsColDiag Q (1 : Equiv.Perm Q.B) := ⟨fun _ _ => rfl,fun _ => rfl⟩
  obtain ⟨w,l,hw⟩ := exists_component_weights Q 1 diag (fun _ => rfl) Finset.univ (by simp)
  obtain ⟨i₀⟩ := Q.irr.2.nonempty
  have same {i j} (e : (coxeterGraph Q.M).Adj i j) : l i = l j :=
    hw.2.2 i (Finset.mem_univ _) j (Finset.mem_univ _) (by simpa [coupling,e.ne] using adj_nonorth Q e)
  have eq {i j} (p : (coxeterGraph Q.M).Walk i j) : l i = l j := by
    induction p with
    | nil => rfl
    | cons e _ ih => exact (same e).trans ih
  refine ⟨w,l i₀,fun i => (hw.1 i (Finset.mem_univ _)).1,fun i => ?_⟩
  obtain ⟨path⟩ := Q.irr.2.preconnected i i₀
  simpa only [eq path] using hw.2.1 i (Finset.mem_univ _)

private theorem global_block (Q : CoxFactor) (c : Bool) :
    IsColourBlock Q Finset.univ c (Q.chi.prod c) := by
  obtain ⟨g,hg⟩ := block_exists Q Finset.univ c
  refine ⟨by rw [Finset.coe_univ,parabolic_univ]; trivial,fun x => ?_⟩
  rw [← hg.2]
  ext j
  simp [prod_coord,block_coord Q hg,colourNodes]

private theorem planesign (Q : CoxFactor) {w : Q.B → ℝ} {s : ℝ} (hw : ∀ i, 0 < w i)
    (he : ∀ i, ∑ j, coupling Q i j * w j = s * w i) {a} (ha : a ∈ aPos Q.cs) :
    ∃ z ∈ PerronPlane Q Finset.univ w, ∀ r ∈ roots Q.cs,
      (0 < E Q r a → 0 < E Q r z) ∧ (E Q r a < 0 → E Q r z < 0) := by
  classical
  let P (a : Q.B →₀ ℝ) := ∃ z ∈ PerronPlane Q Finset.univ w, ∀ r ∈ roots Q.cs,
      (0 < E Q r a → 0 < E Q r z) ∧ (E Q r a < 0 → E Q r z < 0)
  have minus {v} (h : P v) : P (-v) := by
    obtain ⟨z,hz,hr⟩ := h
    refine ⟨-z,Submodule.neg_mem _ hz,fun r h => ?_⟩
    have en (x : Q.B →₀ ℝ) : E Q r (-x) = -E Q r x := by rw [E_symm,E_minus,E_symm Q x]
    simpa only [en,Left.neg_pos_iff,Left.neg_neg_iff,and_comm] using hr r h
  have simple (i : Q.B) : P (simpleRoot i) := by
    let c := Q.chi.colour i
    let z := colourSum Q Finset.univ c w
    have coord (j) : z j = if Q.chi.colour j = c then w j else 0 := by
      simp only [z,colourSum,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
      simp [simpleRoot,Finsupp.single_apply,mul_ite]
    have nz {r : Q.B →₀ ℝ} (hn : IsNonneg r) (hi : 0 < r i) :
        0 < ∑ j ∈ colourNodes Q Finset.univ c, r j * w j :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hn j) (hw j).le)
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,mul_pos hi (hw i)⟩
    have formula (r : Q.B →₀ ℝ) : E Q r z =
        (if c then (1 : ℝ) else -1) * ∑ j ∈ colourNodes Q Finset.univ c, r j * w j := by
      rw [Finset.mul_sum]
      simp only [E,F26.epsForm,colourNodes,Finset.sum_filter,coord]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : Q.chi.colour j = c <;> simp [h] <;> ring
    refine ⟨z,Submodule.subset_span ⟨c,rfl⟩,fun r hr => ?_⟩
    rw [E_symm Q r (simpleRoot i),E_simple,formula]
    change (0 < (if c then 1 else -1)*r i → 0 < (if c then 1 else -1)*_) ∧
      ((if c then 1 else -1)*r i < 0 → (if c then 1 else -1)*_ < 0)
    rcases root_signs Q hr with pos | neg
    · have ge : 0 ≤ r i := pos i
      cases e : c <;> simp only [e,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul,neg_pos,neg_lt_zero]
      all_goals constructor <;> intro h <;> first | simpa only [e] using nz pos h | exact (ge.not_gt h).elim
    · have ge : r i ≤ 0 := neg_nonneg.mp (neg i)
      have hlt (h : r i < 0) : ∑ j ∈ colourNodes Q Finset.univ c, r j * w j < 0 := by
        have hn := nz neg (neg_pos.mpr h)
        simpa only [Finsupp.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_pos] using hn
      cases e : c <;> simp only [e,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul,neg_pos,neg_lt_zero]
      all_goals constructor <;> intro h <;> first | simpa only [e] using hlt h | exact (ge.not_gt h).elim
  have mem (x : Q.B →₀ ℝ) : x ∈ HXAP.VI Q Finset.univ := (mem_VI Q _ _).2 (by simp)
  have block {a} (c : Bool) (h : P a) : P (colMap Q c a) := by
    obtain ⟨z,hz,sign⟩ := h
    refine ⟨colMap Q c z,word_plane Q (fun j _ => he j) (Submonoid.subset_closure ⟨c,global_block Q c⟩) hz,fun r hr => ?_⟩
    have e (x : Q.B →₀ ℝ) : E Q r (colMap Q c x) = -E Q (colMap Q (!c) r) x := by
      rw [E_symm,block_adjoint Q (global_block Q c) (global_block Q (!c)) (mem x) (mem r),E_symm Q x]
    simp only [e,neg_pos,neg_lt_zero]
    exact ⟨(sign _ (root_image Q _ hr)).2,(sign _ (root_image Q _ hr)).1⟩
  obtain ⟨k,i,eq⟩ := F49.C1Api.iterate_neg Q.cs Q.chi a ha
  have walk {a : Q.B →₀ ℝ} {k : ℕ} (h : P ((Rphi Q.chi)^[k] a)) : P a := by
    induction k generalizing a with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply] at h
      have next := ih h
      rcases rot_cases Q a with ⟨j,_,e,_⟩ | ⟨j,_,e,_⟩ | e
      · exact e ▸ simple j
      · exact e ▸ minus (simple j)
      · rw [e] at next
        have back := block false (block true next)
        simpa only [colMap,block_square Q (global_block Q true),block_square Q (global_block Q false)] using back
  exact walk (k := k) (eq ▸ minus (simple i))

private theorem plane_coordinates (Q : CoxFactor) {z w} (hz : z ∈ PerronPlane Q Finset.univ w) :
    ∃ b v : ℝ, ∀ i, z i = (if Q.chi.colour i then b else v) * w i := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c,rfl⟩ := hx
    refine ⟨if c then 1 else 0,if c then 0 else 1,fun i => ?_⟩
    simp only [colourSum,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    simp [simpleRoot,Finsupp.single_apply,mul_ite]
    cases c <;> cases Q.chi.colour i <;> simp
  | zero => exact ⟨0,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b,v,eb⟩ := hx; obtain ⟨d,u,eu⟩ := hy
    exact ⟨b+d,v+u,fun i => by simp only [Finsupp.add_apply,eb,eu]; cases Q.chi.colour i <;> simp [add_mul]⟩
  | smul t _ _ hx =>
    obtain ⟨b,v,eb⟩ := hx
    exact ⟨t*b,t*v,fun i => by simp only [Finsupp.smul_apply,smul_eq_mul,eb]; cases Q.chi.colour i <;> simp [mul_assoc]⟩

private def mass (Q : CoxFactor) (w : Q.B → ℝ) (c : Bool) (r : Q.B →₀ ℝ) :=
  ∑ i ∈ colourNodes Q Finset.univ c, r i * w i

/-- All label rays have an order, common to every positive root, in which
positive evaluations precede negative evaluations (zeros may occur anywhere). -/
private theorem label_order_weights (Q : CoxFactor) :
    ∃ w : Q.B → ℝ, (∀ i, 0 < w i) ∧ ∃ t : (Q.B →₀ ℝ) → ℝ, ∀ r, IsPosRoot Q r →
      0 < mass Q w true r + mass Q w false r ∧ ∀ a ∈ aPos Q.cs,
      let k := mass Q w true r / (mass Q w true r + mass Q w false r)
      (0 < E Q r a → t a < k) ∧ (E Q r a < 0 → k < t a) := by
  classical
  obtain ⟨w,s,hw,he⟩ := global_eigen Q
  have tot {r} (hr : IsPosRoot Q r) : 0 < mass Q w true r + mass Q w false r := by
    have eq : mass Q w true r + mass Q w false r = ∑ i, r i*w i := by
      simp only [mass,colourNodes,Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; cases Q.chi.colour i <;> simp
    rw [eq]
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hr.2 i) (hw i).le)
    by_contra! hn
    exact root_ne_zero' Q hr.1 (by ext i; have h := hn i (Finset.mem_univ _); exact le_antisymm (le_of_not_gt fun pos => (mul_pos pos (hw i)).not_ge h) (hr.2 i))
  let cut (r : Q.B →₀ ℝ) := mass Q w true r / (mass Q w true r + mass Q w false r)
  have bounds {r} (hr : IsPosRoot Q r) : 0 ≤ cut r ∧ cut r ≤ 1 := by
    have nn (c) : 0 ≤ mass Q w c r := Finset.sum_nonneg fun i _ => mul_nonneg (hr.2 i) (hw i).le
    exact ⟨div_nonneg (nn _) (tot hr).le,(div_le_one (tot hr)).2 (by linarith [nn false])⟩
  have each (a : Q.B →₀ ℝ) : ∃ t : ℝ, ∀ r, IsPosRoot Q r → a ∈ aPos Q.cs →
      (0 < E Q r a → t < cut r) ∧ (E Q r a < 0 → cut r < t) := by
    by_cases ha : a ∈ aPos Q.cs
    swap
    · exact ⟨0,fun _ _ h => (ha h).elim⟩
    by_cases hp : ∀ r, IsPosRoot Q r → 0 ≤ E Q r a
    · exact ⟨-1,fun r hr _ => ⟨fun _ => by linarith [(bounds hr).1],fun hn => ((hp r hr).not_gt hn).elim⟩⟩
    by_cases hn : ∀ r, IsPosRoot Q r → E Q r a ≤ 0
    · exact ⟨2,fun r hr _ => ⟨fun h => ((hn r hr).not_gt h).elim,fun _ => by linarith [(bounds hr).2]⟩⟩
    obtain ⟨z,hz,sign⟩ := planesign Q hw he ha
    obtain ⟨b,v,ec⟩ := plane_coordinates Q hz
    have f (r) : E Q r z = b * mass Q w true r - v * mass Q w false r := by
      simp only [E,F26.epsForm,mass,colourNodes,Finset.sum_filter,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [ec]
      cases Q.chi.colour i <;> simp <;> ring
    have has (c : Bool) : ∃ i, Q.chi.colour i = c ∧ 0 < a i := by
      by_contra! h
      rcases (F16.mem_aPos Q.cs _).1 ha with pos | ⟨i,ea⟩
      · have e (j) (hj : Q.chi.colour j = c) := le_antisymm (h j hj) (pos.2 j)
        have le (r) (hr : IsPosRoot Q r) : 0 ≤ ∑ j, r j*a j := Finset.sum_nonneg fun j _ => mul_nonneg (hr.2 j) (pos.2 j)
        have eq (r) : E Q r a = (if c then (-1 : ℝ) else 1) * ∑ j, r j*a j := by
          simp only [E,F26.epsForm,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hcol : Q.chi.colour j = c <;> cases ec : c <;> cases ej : Q.chi.colour j <;> simp_all
        cases ec : c
        · exact hp fun r hr => by simpa [eq r,ec] using le r hr
        · exact hn fun r hr => by rw [eq]; simpa [ec] using le r hr
      · subst a
        cases ec : Q.chi.colour i
        · exact hp fun r hr => by rw [E_symm,E_minus,E_simple]; simpa [ec] using hr.2 i
        · exact hn fun r hr => by rw [E_symm,E_minus,E_simple]; simpa [ec] using hr.2 i
    have coef (c : Bool) : 0 < (if c then b else v) := by
      obtain ⟨i,hi,hpos⟩ := has c
      have h := sign (simpleRoot i) (simple_pos Q i).1
      rw [E_simple,E_simple,ec i,hi] at h
      cases c <;> simp at h ⊢
      · exact pos_of_mul_pos_left (h.2 hpos) (hw i).le
      · exact pos_of_mul_pos_left (h.1 hpos) (hw i).le
    have bv : 0 < b+v := add_pos (by simpa using coef true) (by simpa using coef false)
    refine ⟨v/(b+v),fun r hr _ => ?_⟩
    have h := sign r hr.1
    rw [f] at h
    constructor
    · intro p
      apply (div_lt_div_iff₀ bv (tot hr)).2
      nlinarith only [h.1 p]
    · intro n
      apply (div_lt_div_iff₀ (tot hr) bv).2
      nlinarith only [h.2 n]
  choose t ht using each
  exact ⟨w,hw,t,fun r hr => ⟨tot hr,fun a ha => ht a r hr ha⟩⟩

theorem label_order (Q : CoxFactor) :
    ∃ t : (Q.B →₀ ℝ) → ℝ, ∀ r, IsPosRoot Q r → ∃ k : ℝ, ∀ a ∈ aPos Q.cs,
      (0 < E Q r a → t a < k) ∧ (E Q r a < 0 → k < t a) := by
  obtain ⟨w,_,t,ht⟩ := label_order_weights Q
  exact ⟨t,fun r hr => ⟨_,(ht r hr).2⟩⟩

noncomputable def chamberClass (Q : CoxFactor) : Q.G → Finset (Q.B →₀ ℝ) :=
  Classical.choose (chamber_class_exists Q)

private theorem class_mem (Q : CoxFactor) (g : Q.G) : chamberClass Q g ∈ gammaC Q.chi :=
  (Classical.choose_spec (chamber_class_exists Q)).1 g

private theorem class_holds (Q : CoxFactor) {g a} (ha : InWeightChamber Q g a) :
    a ∈ rootCone Q (chamberClass Q g) := (Classical.choose_spec (chamber_class_exists Q)).2 _ _ ha

private theorem pos_simple_reflect (Q : CoxFactor) {r i} (hr : IsPosRoot Q r) (h : r ≠ simpleRoot i) :
    IsPosRoot Q (grp Q (Q.cs.simple i) r) := by
  have mem := root_image Q (Q.cs.simple i) hr.1
  refine ⟨mem,(root_signs Q mem).resolve_right ?_⟩
  intro n
  have all0 (j) (hji : i ≠ j) : r j = 0 := by
    have hle := n j
    rw [show grp Q (Q.cs.simple i) r = r - (2 * bf Q (simpleRoot i) r) • simpleRoot i from
      F16.Glue.geometricRepresentation_simple_apply ..] at hle
    exact le_antisymm (by simpa [simpleRoot,hji] using hle) (hr.2 j)
  have single : r = r i • simpleRoot i := by
    ext j
    by_cases e : i = j <;> simp [simpleRoot,e,all0 j]
  have norm : bf Q r r = 1 := by
    obtain ⟨w,k,ek⟩ := hr.1
    rw [← ek]
    exact (F16.Glue.geometricForm_geometricRepresentation ..).trans (by simpa [bf] using same_colour_pair Q (i:=k) rfl)
  conv_lhs at norm => rw [single]
  simp only [bf,map_smul,LinearMap.smul_apply,smul_eq_mul] at norm
  have u := same_colour_pair Q (i:=i) rfl
  simp [bf] at u
  rw [u] at norm
  have eq : r i = 1 := by nlinarith [hr.2 i]
  exact h (by simpa only [eq,one_smul] using single)

private theorem E_affine (Q : CoxFactor) (r x d : Q.B →₀ ℝ) (t : ℝ) :
    E Q r (x+t•d) = E Q r x + t*E Q r d := by
  simp only [E,F26.epsForm,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem E_weight (Q : CoxFactor) (r a : Q.B →₀ ℝ) :
    E Q r a = 2*bf Q r (lam Q a) := by
  have h : rootCoords Q Finset.univ (lam Q a) = a := by
    ext i
    have hs := signed_coord Q a i
    rw [rootCoords_apply,ite_eq_left (Finset.mem_univ _),bf_comm]
    cases hc : Q.chi.colour i <;> simp [hc] at hs ⊢ <;> linarith
  rw [E_symm]
  exact (congrArg (fun z => E Q z r) h).symm.trans (rootCoords_eps_pair Q ((mem_VI Q _ _).2 (by simp)))

open Filter Topology in
private theorem small_step {ι : Type*} [Finite ι] (f d : ι → ℝ) :
    ∃ t > (0 : ℝ), ∀ i, (0 < f i → 0 < f i+t*d i) ∧ (f i < 0 → f i+t*d i < 0) := by
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, (0 < f i → 0 < f i+t*d i) ∧ (f i < 0 → f i+t*d i < 0) := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun t : ℝ => f i+t*d i) := by fun_prop
    rcases lt_trichotomy (0 : ℝ) (f i) with p | z | n
    · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (x := (0:ℝ)) (by simpa using p)]
        with t ht using ⟨fun _ => ht,fun h => (p.not_gt h).elim⟩
    · exact Eventually.of_forall fun _ => ⟨fun h => (h.ne z).elim,fun h => (h.ne' z).elim⟩
    · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (x := (0:ℝ)) (by simpa using n)]
        with t ht using ⟨fun h => (n.not_gt h).elim,fun _ => ht⟩
  obtain ⟨e,he,h⟩ := Metric.eventually_nhds_iff.mp ev
  exact ⟨e/2,half_pos he,h (show dist (e/2) 0 < e by rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos he)]; exact half_lt_self he)⟩

private theorem E_sum (Q : CoxFactor) (r) (T : Finset (Q.B →₀ ℝ)) (f : (Q.B →₀ ℝ) → ℝ≥0) :
    E Q r (∑ a ∈ T, f a • a) = ∑ a ∈ T, (f a:ℝ) * E Q r a := by
  simp only [E,F26.epsForm,Finsupp.finsetSum_apply,NNReal.smul_def,Finsupp.smul_apply,smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem wall_annihilator (Q : CoxFactor) {r p} (hr : IsPosRoot Q r)
    (hz : ∀ a, IsPosRoot Q a → E Q r a = 0 → E Q p a = 0) : ∃ k : ℝ, p = k • r := by
  classical
  let P (r : Q.B →₀ ℝ) := ∀ p : Q.B →₀ ℝ,
    (∀ z ∈ roots Q.cs, E Q r z = 0 → E Q p z = 0) → ∃ k : ℝ, p = k • r
  have sgn {x} (hx : P x) : P (-x) := by
    intro p h
    obtain ⟨k,e⟩ := hx p (fun z hz eq => h z hz (by rw [E_minus,eq,neg_zero]))
    exact ⟨-k,by simpa using e⟩
  have simple (i : Q.B) : P (simpleRoot i) := by
    intro p h
    refine ⟨p i,?_⟩
    ext j
    by_cases e : i=j
    · simp [simpleRoot,e]
    · have hz := h (simpleRoot j) (simple_pos Q j).1 (by rw [E_simple]; simp [simpleRoot,e,Ne.symm e])
      rw [E_symm,E_simple] at hz
      cases c : Q.chi.colour j <;> simpa [simpleRoot,e,c] using hz
  have act (c : Bool) {r} (h : P r) : P (colMap Q c r) := by
    intro p orth
    have mem (x : Q.B →₀ ℝ) : x ∈ HXAP.VI Q Finset.univ := (mem_VI Q _ _).2 (by simp)
    have adj (x z) := block_adjoint Q (global_block Q c) (global_block Q (!c)) (mem x) (mem z)
    obtain ⟨k,hk⟩ := h (colMap Q c p) (fun z hz zero => by
      rw [adj]
      have z0 : E Q (colMap Q c r) (colMap Q (!c) z) = 0 := by
        rw [adj,block_square Q (global_block Q (!c)),zero,neg_zero]
      rw [orth _ (root_image Q _ hz) z0,neg_zero])
    refine ⟨k,?_⟩
    simpa only [colMap,block_square Q (global_block Q c),map_smul] using congrArg (colMap Q c) hk
  have walk {a : Q.B →₀ ℝ} {k : ℕ} (h : P ((Rphi Q.chi)^[k] a)) : P a := by
    induction k generalizing a with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply] at h
      have next := ih h
      rcases rot_cases Q a with ⟨j,_,e,_⟩ | ⟨j,_,e,_⟩ | e
      · exact e ▸ simple j
      · exact e ▸ sgn (simple j)
      · rw [e] at next
        simpa only [colMap,block_square Q (global_block Q true),block_square Q (global_block Q false)]
          using act false (act true next)
  obtain ⟨k,i,eq⟩ := F49.C1Api.iterate_neg Q.cs Q.chi r ((F16.mem_aPos Q.cs _).2 (Or.inl hr))
  have h := walk (k:=k) (a:=r) (eq ▸ sgn (simple i))
  exact h p (fun z mem zero => by
    rcases root_signs Q mem with pos | neg
    · exact hz z ⟨mem,pos⟩ zero
    · have en (x : Q.B →₀ ℝ) : E Q x (-z) = -E Q x z := by rw [E_symm,E_minus,E_symm Q z]
      have hh := hz (-z) ⟨root_minus Q mem,neg⟩ (by rw [en,zero,neg_zero])
      simpa only [en,neg_eq_zero] using hh)

private theorem wall_labels_separate (Q : CoxFactor) {r p} (hr : IsPosRoot Q r) (hp : IsPosRoot Q p)
    (ne : p ≠ r) : ∃ a ∈ aPos Q.cs, E Q r a = 0 ∧ E Q p a ≠ 0 := by
  by_contra! hz
  obtain ⟨k,eq⟩ := wall_annihilator Q hr fun a ha za => hz a ((F16.mem_aPos Q.cs _).2 (Or.inl ha)) za
  have norm {z} (hz : IsPosRoot Q z) : bf Q z z = 1 := by
    obtain ⟨g,j,ej⟩ := hz.1
    rw [← ej]
    exact (F16.Glue.geometricForm_geometricRepresentation ..).trans (by simpa [bf] using same_colour_pair Q (i:=j) rfl)
  have e := norm hp
  rw [eq] at e
  simp only [bf,map_smul,LinearMap.smul_apply,smul_eq_mul] at e
  change k*(k*bf Q r r) = 1 at e
  rw [norm hr] at e
  have kn : 0 ≤ k := by
    by_contra! lt
    apply root_ne_zero' Q hr.1
    ext i
    have le := hp.2 i
    rw [eq] at le
    exact le_antisymm (le_of_not_gt (fun hi => (mul_neg_of_neg_of_pos lt hi).not_ge le)) (hr.2 i)
  exact ne (by simpa only [show k=1 by nlinarith,one_smul] using eq)

private theorem coords_lam (Q : CoxFactor) (a : Q.B →₀ ℝ) : rootCoords Q Finset.univ (lam Q a) = a := by
  ext i
  have hs := signed_coord Q a i
  rw [rootCoords_apply,ite_eq_left (Finset.mem_univ _),bf_comm]
  cases hc : Q.chi.colour i <;> simp [hc] at hs ⊢ <;> linarith

private theorem sigma_in_rootCoords (Q : CoxFactor) {r x}
    (mem : ⇑(lam Q x) ∈ HXU06.SigmaT Q r) :
    ∃ T ∈ gammaC Q.chi, (∀ a ∈ T, E Q r a = 0) ∧ x ∈ rootCone Q T := by
  obtain ⟨T,hT,orth,f,hf,eq⟩ := mem
  refine ⟨T,hT,fun a ha => by rw [E_weight,show bf Q r (lam Q a) = 0 from orth a ha,mul_zero],?_⟩
  have e := congrArg (rootCoords Q Finset.univ) (DFunLike.ext' eq)
  rw [coords_lam,map_sum] at e
  rw [e]
  apply Submodule.sum_mem
  intro y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
  rw [map_smul,coords_lam]
  exact Submodule.smul_mem _ (⟨f _,hf _⟩ : ℝ≥0) (Submodule.subset_span ha)

private theorem eval_mix (Q : CoxFactor) {r p q : Q.B →₀ ℝ} {k l : ℝ} (e : r = k•p+l•q) (x) :
    E Q r x = k*E Q p x+l*E Q q x := by
  rw [e]
  simp only [E,F26.epsForm,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem rootForm_coe (Q : CoxFactor) (r z : Q.B →₀ ℝ) :
    HXU06.rootForm Q r (⇑z) = bf Q r z := by
  change bf Q r ((Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm ((Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B) z)) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem oriented_cut (Q : CoxFactor) {r x : Q.B →₀ ℝ} (hr : IsPosRoot Q r)
    (rx : E Q r x = 0) (bad : ⇑(lam Q x) ∉ HXU06.rankTwoCutRegion Q r) :
    ∃ p q, IsPosRoot Q p ∧ IsPosRoot Q q ∧ (∃ k l : ℝ, 0<k ∧ 0<l ∧ r=k•p+l•q) ∧
      0 < E Q p x ∧ E Q q x < 0 ∧ ∃ a ∈ aPos Q.cs, E Q p a < 0 ∧ 0 < E Q q a := by
  classical
  have r0 : HXU06.rootForm Q r (⇑(lam Q x)) = 0 := by rw [rootForm_coe]; linarith [E_weight Q r x]
  obtain ⟨⟨p,c⟩,⟨hp,ne,⟨q,hq,k,l,hk,hl,eq⟩,all⟩,lt⟩ :
      ∃ cut, HXU06.SupportsShard Q r cut ∧ HXU06.signedForm Q cut (⇑(lam Q x)) < 0 := by
    by_contra! h
    exact bad ⟨r0,h⟩
  obtain ⟨a,ha,zero,nz⟩ := wall_labels_separate Q hr hp ne
  have h := all a ha (show HXU06.gf Q r (lam Q a) = 0 from by change bf Q r (lam Q a) = 0; linarith [E_weight Q r a])
  have mix := eval_mix Q eq x
  have mix' := eval_mix Q eq a
  have f (z) := E_weight Q p z
  cases c <;> simp only [HXU06.signedForm,Bool.false_eq_true,ite_false,ite_true,LinearMap.neg_apply,rootForm_coe] at lt h
  · have pos : 0 < E Q p x := by linarith [f x]
    have neg : E Q p a < 0 := lt_of_le_of_ne (by linarith [f a]) nz
    exact ⟨p,q,hp,hq,⟨k,l,hk,hl,eq⟩,pos,by nlinarith [mul_pos hk pos],a,ha,neg,by nlinarith [mul_neg_of_pos_of_neg hk neg]⟩
  · have neg : E Q p x < 0 := by linarith [f x]
    have pos : 0 < E Q p a := lt_of_le_of_ne (by linarith [f a]) nz.symm
    exact ⟨q,p,hq,hp,⟨l,k,hl,hk,by rwa [add_comm]⟩,by nlinarith [mul_neg_of_pos_of_neg hk neg],neg,
      a,ha,by nlinarith [mul_pos hk pos],pos⟩

private theorem global_adjoint (Q : CoxFactor) (c : Bool) (r x : Q.B →₀ ℝ) :
    E Q (colMap Q (!c) r) (colMap Q c x) = -E Q r x := by
  have e := block_adjoint Q (global_block Q (!c)) (by simpa using global_block Q c)
    (show r ∈ HXAP.VI Q Finset.univ from (mem_VI ..).2 (by simp))
    (show colMap Q c x ∈ HXAP.VI Q Finset.univ from (mem_VI ..).2 (by simp))
  simpa only [colMap,block_square Q (global_block Q c)] using e

private theorem cut_from_split (Q : CoxFactor) {r p q z : Q.B →₀ ℝ}
    (hr : IsPosRoot Q r) (hp : IsPosRoot Q p) (hq : IsPosRoot Q q) {k l : ℝ}
    (hk : 0<k) (hl : 0<l) (eq : r = k•p+l•q) {b} (hb : b ∈ aPos Q.cs)
    (pz : 0 < E Q p z) (pb : E Q p b < 0) (qb : 0 < E Q q b) (rz : E Q r z = 0) :
    ⇑(lam Q z) ∉ HXU06.rankTwoCutRegion Q r := by
  obtain ⟨phase,order⟩ := label_order Q
  obtain ⟨i,ip⟩ := order p hp
  obtain ⟨j,jq⟩ := order q hq
  have ij := ((ip b hb).2 pb).trans ((jq b hb).1 qb)
  have ne : p ≠ r := by rintro rfl; exact pz.ne' rz
  have cut : HXU06.SupportsShard Q r (p,false) := by
    refine ⟨hp,ne,⟨q,hq,k,l,hk,hl,eq⟩,fun a ha zero => ?_⟩
    have z0 : E Q r a = 0 := by rw [E_weight,show bf Q r (lam Q a) = 0 from zero,mul_zero]
    have h : E Q p a ≤ 0 := by
      by_contra! pos
      have neg : E Q q a < 0 := by
        by_contra! nn
        rw [eval_mix Q eq] at z0
        exact (add_pos_of_pos_of_nonneg (mul_pos hk pos) (mul_nonneg hl.le nn)).ne' z0
      exact ij.asymm (((jq a ha).2 neg).trans ((ip a ha).1 pos))
    simp only [HXU06.signedForm,Bool.false_eq_true,ite_false,LinearMap.neg_apply,rootForm_coe,neg_nonneg]
    linarith [E_weight Q p a]
  intro hz
  have hy := hz.2 _ cut
  simp only [HXU06.signedForm,Bool.false_eq_true,ite_false,LinearMap.neg_apply,rootForm_coe,neg_nonneg] at hy
  linarith [E_weight Q p z]

private theorem oppositely_signed_label (Q : CoxFactor) {p q b}
    (hp : IsPosRoot Q p) (hq : IsPosRoot Q q) (hb : b ∈ aPos Q.cs)
    (h : E Q p b < 0) (h' : 0 < E Q q b) : IsNonneg b := by
  rcases (F16.mem_aPos Q.cs b).1 hb with pos | ⟨i,rfl⟩
  · exact pos.2
  · rw [E_symm,E_minus,E_simple] at h h'
    have pp := hp.2 i
    have qq := hq.2 i
    cases hc : Q.chi.colour i <;> simp [hc] at h h' <;> linarith

private theorem pos_after_block (Q : CoxFactor) (c : Bool) {r} (hr : IsPosRoot Q r)
    (ns : ∀ i, Q.chi.colour i = c → r ≠ simpleRoot i) : IsPosRoot Q (colMap Q c r) := by
  have h := block_apos Q (global_block Q c) ((F16.mem_aPos Q.cs _).2 (Or.inl hr))
    ((mem_VI Q _ _).2 (by simp)) (fun i _ => hr.2 i)
  rcases (F16.mem_aPos Q.cs _).1 h with p | ⟨i,e⟩
  · exact p
  have hc : Q.chi.colour i = c := by
    by_contra ne
    have hh := DFunLike.congr_fun e i
    simp [prod_coord,ne,simpleRoot,colMap] at hh
    linarith [hr.2 i]
  apply False.elim (ns i hc ?_)
  have hh := congrArg (colMap Q c) e
  simpa only [colMap,block_square Q (global_block Q c),map_neg,
    coloured_simple_image Q (global_block Q c) (Finset.mem_univ _) hc,neg_neg] using hh

/-- Linear belt transport of the supporting cuts on the sector where the opposite
colour coordinates are nonnegative. -/
private theorem cuts_block (Q : CoxFactor) (c : Bool) {r x} (hr : IsPosRoot Q r)
    (hr' : IsPosRoot Q (colMap Q (!c) r)) (nn : OtherNonneg Q c x)
    (inside : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r) :
    ⇑(lam Q (colMap Q c x)) ∈ HXU06.rankTwoCutRegion Q (colMap Q (!c) r) := by
  classical
  let r' := colMap Q (!c) r
  let y := colMap Q c x
  have rx : E Q r x = 0 := by
    have eq := inside.1
    rw [rootForm_coe] at eq
    rw [E_weight,eq,mul_zero]
  have ry : E Q r' y = 0 := by rw [show E Q r' y = _ from global_adjoint Q c r x,rx,neg_zero]
  by_contra no
  obtain ⟨p,q,hp,hq,⟨k,l,hk,hl,eq⟩,py,qy,b,hb,pb,qb⟩ := oriented_cut Q hr' ry no
  have nb := oppositely_signed_label Q hp hq hb pb qb
  have ny := unchanged_other Q (global_block Q c) nn
  have split_ne (i) (hi : Q.chi.colour i = !c) : p ≠ simpleRoot i ∧ q ≠ simpleRoot i := by
    have nyi := ny i (by simp [hi])
    have nbi := nb i
    constructor
    · rintro rfl
      rw [E_simple] at py pb
      cases hc : Q.chi.colour i <;> simp [hc] at py pb <;> linarith
    · rintro rfl
      rw [E_simple] at qy qb
      cases hc : Q.chi.colour i <;> simp [hc] at qy qb <;> linarith
  have bp := pos_after_block Q (!c) hp (fun i hi => (split_ne i hi).1)
  have bq := pos_after_block Q (!c) hq (fun i hi => (split_ne i hi).2)
  have eq' := congrArg (colMap Q (!c)) eq
  change colMap Q (!c) (colMap Q (!c) r) = _ at eq'
  simp only [colMap,block_square Q (global_block Q (!c)),map_add,map_smul] at eq'
  have bz := block_apos Q (global_block Q c) hb ((mem_VI Q _ _).2 (by simp)) (fun i _ => nb i)
  have rev (s) : E Q (colMap Q (!c) s) x = -E Q s y := by
    simpa only [y,colMap,block_square Q (global_block Q c)] using global_adjoint Q c s y
  exact cut_from_split Q hr bq bp hl hk (eq'.trans (add_comm ..)) bz
    (by rw [rev]; exact neg_pos.mpr qy)
    (by rw [global_adjoint]; exact neg_lt_zero.mpr qb)
    (by rw [global_adjoint]; exact neg_pos.mpr pb) rx inside

private theorem no_cut_of_same_signs (Q : CoxFactor) {r x y : Q.B →₀ ℝ}
    (same : ∀ p : Q.B →₀ ℝ, (∀ i, r i = 0 → p i = 0) → E Q p x = E Q p y)
    (inside : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r) :
    ⇑(lam Q y) ∈ HXU06.rankTwoCutRegion Q r := by
  have ev (p : Q.B →₀ ℝ) (hp : ∀ i, r i = 0 → p i = 0) : bf Q p (lam Q x) = bf Q p (lam Q y) := by
    linarith [same p hp,E_weight Q p x,E_weight Q p y]
  obtain ⟨z,all⟩ := inside
  refine ⟨?_,?_⟩
  · rw [rootForm_coe,← ev r (fun i h => h),← rootForm_coe]
    exact z
  · rintro ⟨p,c⟩ cut
    have ok := all _ cut
    obtain ⟨hp,_,⟨q,hq,k,l,hk,hl,eq⟩,_⟩ := cut
    have hs (i) (h : r i = 0) : p i = 0 := by
      have e := DFunLike.congr_fun eq i
      simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,h] at e
      by_contra! ne
      have pos := lt_of_le_of_ne (hp.2 i) ne.symm
      linarith [mul_pos hk pos,mul_nonneg hl.le (hq.2 i)]
    cases c <;> simpa only [HXU06.signedForm,Bool.false_eq_true,ite_false,ite_true,LinearMap.neg_apply,rootForm_coe,← ev p hs] using ok

private theorem cut_labels (Q : CoxFactor) {r x : Q.B →₀ ℝ}
    {T} (hT : T ∈ gammaC Q.chi) (f : (Q.B →₀ ℝ) → ℝ≥0)
    (eq : x = ∑ a ∈ T, f a • a) (orth : ∀ a ∈ T, E Q r a = 0) :
    ⇑(lam Q x) ∈ HXU06.SigmaT Q r := by
  classical
  have inj : Function.Injective (lam Q) := fun a b e => by
    simpa only [coords_lam] using congrArg (rootCoords Q Finset.univ) e
  have ea : lam Q x = ∑ a ∈ T, (f a:ℝ) • lam Q a := by
    have mem (v : Q.B →₀ ℝ) : v ∈ HXAP.VI Q Finset.univ := (mem_VI Q _ _).2 (by simp)
    let a : ↥(HXAP.VI Q Finset.univ) := ⟨lam Q x,mem _⟩
    let b : ↥(HXAP.VI Q Finset.univ) := ⟨∑ z ∈ T, (f z:ℝ) • lam Q z,mem _⟩
    apply congrArg Subtype.val (show a = b from ?_)
    apply subsystemCoords_inj Q Finset.univ
    apply Subtype.ext
    change rootCoords Q Finset.univ (lam Q x) = rootCoords Q Finset.univ (∑ z ∈ T, (f z:ℝ) • lam Q z)
    simpa only [coords_lam,map_sum,map_smul,NNReal.smul_def] using eq
  refine ⟨T,hT,fun a ha => ?_,?_⟩
  · change bf Q r (lam Q a) = 0
    linarith [E_weight Q r a,orth a ha]
  let val (y : Q.B →₀ ℝ) : ℝ := if e : ∃ a, lam Q a = y then (f e.choose:ℝ) else 0
  refine ⟨val,fun y => by unfold val; split <;> positivity,?_⟩
  apply congrArg DFunLike.coe
  rw [Finset.sum_image (fun a _ b _ ex => inj ex),ea]
  apply Finset.sum_congr rfl
  intro a _
  have ex : ∃ b, lam Q b = lam Q a := ⟨a,rfl⟩
  simp only [val,dif_pos ex,inj ex.choose_spec]

private theorem rootCoords_full_inj (Q : CoxFactor) : Function.Injective (rootCoords Q Finset.univ) := by
  intro x y eq
  have mem (v : Q.B →₀ ℝ) : v ∈ HXAP.VI Q Finset.univ := (mem_VI Q _ _).2 (by simp)
  let a : ↥(HXAP.VI Q Finset.univ) := ⟨x,mem _⟩
  let b : ↥(HXAP.VI Q Finset.univ) := ⟨y,mem _⟩
  exact congrArg Subtype.val (subsystemCoords_inj Q Finset.univ
    (show subsystemCoords Q Finset.univ a = subsystemCoords Q Finset.univ b from Subtype.ext eq))

private theorem root_in_simple_wall (Q : CoxFactor) {T} (hT : T ∈ gammaC Q.chi)
    {r : Q.B →₀ ℝ} {i} (eq : r = simpleRoot i) (f : (Q.B →₀ ℝ) → ℝ≥0)
    (pos : ∀ a ∈ T, 0 < f a) (zero : E Q r (∑ a ∈ T, f a • a) = 0) : ∀ a ∈ T, E Q r a = 0 := by
  subst r
  rw [E_simple] at zero
  have z : ∑ a ∈ T, (f a:ℝ)*a i = 0 := by
    cases hc : Q.chi.colour i <;> simpa [hc,Finsupp.finsetSum_apply,NNReal.smul_def] using zero
  intro a ha
  have fi : (f a:ℝ) ≠ 0 := (show (0:ℝ) < f a from pos a ha).ne'
  rcases orbit_sign Q hT 0 i with pp | nn
  · have term := (Finset.sum_eq_zero_iff_of_nonneg (fun b hb => mul_nonneg (f b).coe_nonneg (pp b hb))).1 z a ha
    rw [E_simple,show a i = 0 from (mul_eq_zero.mp term).resolve_left fi,mul_zero]
  · have term := (Finset.sum_eq_zero_iff_of_nonpos (fun b hb => mul_nonpos_of_nonneg_of_nonpos (f b).coe_nonneg (nn b hb))).1 z a ha
    rw [E_simple,show a i = 0 from (mul_eq_zero.mp term).resolve_left fi,mul_zero]

private theorem carrier_step (Q : CoxFactor) {r} (hr : IsPosRoot Q r) (c : Bool)
    (next : ∀ T ∈ gammaC Q.chi, ∀ f : (Q.B →₀ ℝ) → ℝ≥0, (∀ a ∈ T, 0 < f a) →
      ⇑(lam Q (∑ a ∈ T, f a • a)) ∈ HXU06.rankTwoCutRegion Q (colMap Q (!c) r) →
      ∀ a ∈ T, E Q (colMap Q (!c) r) a = 0)
    (rr : IsPosRoot Q (colMap Q (!c) r))
    {T} (hT : T ∈ gammaC Q.chi) (f : (Q.B →₀ ℝ) → ℝ≥0) (pos : ∀ a ∈ T, 0 < f a)
    (inside : ⇑(lam Q (∑ a ∈ T, f a • a)) ∈ HXU06.rankTwoCutRegion Q r) :
    (∀ i, 0 < r i → 0 ≤ (∑ a ∈ T, f a • a) i) →
    ∀ a ∈ T, E Q r a = 0 := by
  classical
  intro hs
  let U := T.filter (OtherNonneg Q c)
  let x := ∑ a ∈ T, f a • a
  let y := ∑ a ∈ U, f a • a
  have dropped {a} (ha : a ∈ T) (no : a ∉ U) : ∃ j, a = -simpleRoot j ∧ r j = 0 := by
    obtain ⟨i,hi,n⟩ : ∃ i, Q.chi.colour i ≠ c ∧ a i < 0 := by
      by_contra! all
      exact no (Finset.mem_filter.mpr ⟨ha,all⟩)
    have nn := (orbit_sign Q hT 0 i).resolve_left (fun h => n.not_ge (h a ha))
    have neg : x i < 0 := by
      simp only [x,Finsupp.finsetSum_apply,NNReal.smul_def,Finsupp.smul_apply,smul_eq_mul]
      exact Finset.sum_neg' (fun b hb => mul_nonpos_of_nonneg_of_nonpos (f b).coe_nonneg (nn b hb))
        ⟨a,ha,mul_neg_of_pos_of_neg (pos a ha) n⟩
    exact ⟨i,neg_coord_root Q (face_apos Q hT ha) n,le_antisymm (le_of_not_gt fun p => neg.not_ge (hs i p)) (hr.2 i)⟩
  have omitted {p : Q.B →₀ ℝ} (hp : ∀ i, r i = 0 → p i = 0) {a} (ha : a ∈ T) (no : a ∉ U) :
      E Q p a = 0 := by
    obtain ⟨i,e,ri⟩ := dropped ha no
    rw [e,E_symm,E_minus,E_simple,hp i ri,mul_zero,neg_zero]
  have uy : ⇑(lam Q y) ∈ HXU06.rankTwoCutRegion Q r := no_cut_of_same_signs Q (x:=x) (fun p hp => by
    simp only [x,y,E_sum]
    exact (Finset.sum_subset (Finset.filter_subset _ T) (fun a ha no => by rw [omitted hp ha no,mul_zero])).symm) inside
  have posU (a) (ha : a ∈ U) := (Finset.mem_filter.mp ha).2
  have nn : OtherNonneg Q c y := fun i hi => by
    simp only [y,Finsupp.finsetSum_apply,NNReal.smul_def,Finsupp.smul_apply,smul_eq_mul]
    exact Finset.sum_nonneg (fun a ha => mul_nonneg (f a).coe_nonneg (posU a ha i hi))
  let g := colMap Q c
  let V := U.image g
  have uface : U ∈ supportedFaces Q Finset.univ :=
    subset_supported Q (show T ∈ supportedFaces Q Finset.univ from ⟨hT,by simp⟩) (Finset.filter_subset _ _)
  have face := rotated_face Q (global_block Q c) uface posU
  have inj : Function.Injective g := fun a b e => by
    simpa only [g,colMap,block_square Q (global_block Q c)] using congrArg g e
  let h := fun b => f (g b)
  have sq (a) : g (g a) = a := block_square Q (global_block Q c) a
  have eq : ∑ b ∈ V, h b • b = g y := by
    rw [Finset.sum_image (fun a _ b _ e => inj e)]
    simp only [h,sq,y,NNReal.smul_def,map_sum,map_smul]
  have positive (b) (hb : b ∈ V) : 0 < h b := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    simpa only [h,sq] using pos a (Finset.mem_filter.mp ha).1
  have vv := next V face.1 h positive (eq ▸ cuts_block Q c hr rr nn uy)
  intro a ha
  by_cases inU : a ∈ U
  · have val := vv (g a) (Finset.mem_image_of_mem g inU)
    simpa only [g,global_adjoint,neg_eq_zero] using val
  · exact omitted (fun i h => h) ha inU

theorem support_at_simple_split (Q : CoxFactor) {r x : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (i : Q.B)
    (splitRoot : r = simpleRoot i ∨ ∃ q, IsPosRoot Q q ∧ ∃ k l : ℝ, 0 < k ∧ 0 < l ∧ r = k • simpleRoot i + l • q)
    (ct : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r) : 0 ≤ x i := by
  have ez : E Q r x = 0 := by
    have e := ct.1
    rw [rootForm_coe] at e
    rw [E_weight,e,mul_zero]
  by_cases simple : r = simpleRoot i
  · rw [simple,E_simple] at ez
    cases hc : Q.chi.colour i <;> simp [hc] at ez <;> linarith
  obtain ⟨q,pos,k,l,hk,hl,e⟩ := splitRoot.resolve_left simple
  let p := simpleRoot i
  by_contra! neg
  have qp := eval_mix Q e x
  have witness := wall_labels_separate Q hr (simple_pos Q i) (Ne.symm simple)
  obtain ⟨b,hb,rz,pn⟩ := witness
  have zero (T : Q.B →₀ ℝ) (h : T ∈ aPos Q.cs) (z : E Q r T=0) : 0 ≤ T i := by
    by_contra! n
    rw [neg_coord_root Q h n,E_symm,E_minus,E_simple] at z
    have hi : r i ≠ 0 := by
      intro h
      have non := pos.2 i
      have eq := DFunLike.congr_fun e i
      change r i = k * p i + l*q i at eq
      simp [p,simpleRoot,h] at eq
      linarith [mul_nonneg hl.le non]
    cases c : Q.chi.colour i <;> simp [c,hi] at z
  have bh : 0 < b i := by
    apply lt_of_le_of_ne (zero b hb rz)
    intro h
    exact pn (by rw [E_simple,← h,mul_zero])
  have bmix := eval_mix Q e b
  change E Q p b ≠ 0 at pn
  have sm (a) : E Q p a = (if Q.chi.colour i then 1 else -1)*a i := E_simple Q i a
  cases hc : Q.chi.colour i
  · have pp : E Q p x > 0 := by simpa [sm,hc] using neg
    have bp : E Q p b < 0 := by simpa [sm,hc] using bh
    have bq : E Q q b > 0 := by by_contra! no; linarith [mul_neg_of_pos_of_neg hk bp,mul_nonpos_of_nonneg_of_nonpos hl.le no]
    exact cut_from_split Q hr (simple_pos Q i) pos hk hl e hb pp bp bq ez ct
  · have pp : E Q p x < 0 := by simpa [sm,hc] using neg
    have bp : E Q p b > 0 := by simpa [sm,hc] using bh
    have qx : E Q q x > 0 := by by_contra! no; linarith [mul_neg_of_pos_of_neg hk pp,mul_nonpos_of_nonneg_of_nonpos hl.le no]
    have bq : E Q q b < 0 := by by_contra! no; linarith [mul_pos hk bp,mul_nonneg hl.le no]
    exact cut_from_split Q hr pos (simple_pos Q i) hl hk (e.trans (add_comm ..)) hb qx bq bp ez ct

theorem support_at_descent (Q : CoxFactor) {r x : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (i : Q.B)
    (desc : 0 < bf Q (simpleRoot i) r) (ct : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r) : 0 ≤ x i := by
  apply support_at_simple_split Q hr i _ ct
  by_cases e : r = simpleRoot i
  · exact Or.inl e
  exact Or.inr ⟨_,pos_simple_reflect Q hr e,_,1,mul_pos (by norm_num : (0:ℝ)<2) desc,one_pos,by
    rw [one_smul,show grp Q (Q.cs.simple i) r = r -
      (2 * bf Q (simpleRoot i) r) • simpleRoot i from F16.Glue.geometricRepresentation_simple_apply Q.cs i r]
    abel⟩

theorem support_on_two_nodes (Q : CoxFactor) {r x : Q.B →₀ ℝ} (hr : IsPosRoot Q r)
    {i : Q.B} (hi : 0 < r i) (sz : r.support.card ≤ 2)
    (ct : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r) : 0 ≤ x i := by
  classical
  have mem : i ∈ r.support := Finsupp.mem_support_iff.mpr hi.ne'
  have small : (r.support.erase i).card ≤ 1 := by
    rw [Finset.card_erase_of_mem mem]
    omega
  by_cases nonempty : (r.support.erase i).Nonempty
  · obtain ⟨j,hj⟩ := nonempty
    have hjr := (Finset.mem_erase.mp hj).2
    have hpj : 0 < r j := lt_of_le_of_ne (hr.2 j) (Finsupp.mem_support_iff.mp hjr).symm
    apply support_at_simple_split Q hr i _ ct
    refine Or.inr ⟨simpleRoot j,simple_pos Q j,r i,r j,hi,hpj,?_⟩
    ext k
    by_cases ik : i = k
    · subst k
      simp [simpleRoot,(Finset.mem_erase.mp hj).1]
    by_cases jk : j = k
    · subst k
      simp [simpleRoot,ik]
    have h : r k = 0 := by
      by_contra hn
      exact jk (Finset.card_le_one.mp small j hj k (Finset.mem_erase.mpr ⟨Ne.symm ik,Finsupp.mem_support_iff.mpr hn⟩))
    simp [simpleRoot,ik,jk,h]
  · have single : r = r i • simpleRoot i := by
      ext k
      by_cases ik : i = k
      · subst k; simp [simpleRoot]
      · have h : r k = 0 := by
          by_contra hn
          exact nonempty ⟨k,Finset.mem_erase.mpr ⟨Ne.symm ik,Finsupp.mem_support_iff.mpr hn⟩⟩
        simp [simpleRoot,ik,h]
    apply support_at_descent Q hr i _ ct
    conv_rhs => rw [single]
    change 0 < (CoxeterMatrix.geometricForm Q.M (simpleRoot i)) (r i • simpleRoot i)
    rw [map_smul,smul_eq_mul,show (CoxeterMatrix.geometricForm Q.M (simpleRoot i)) (simpleRoot i) = 1
      from by simpa [bf] using same_colour_pair Q (i:=i) rfl,mul_one]
    exact hi

private theorem zero_on_wall_cone (Q : CoxFactor) {r T}
    (hz : ∀ a ∈ T, E Q r a = 0) {x} (hx : x ∈ rootCone Q T) : E Q r x = 0 := by
  obtain ⟨f,_,eq⟩ := Submodule.mem_span_finset.mp hx
  rw [← eq,E_sum]
  exact Finset.sum_eq_zero fun a ha => by rw [hz a ha,mul_zero]

/-- A wall point that is regular in the deletion and has a transverse supported direction
cannot have a cluster carrier contained in the wall. -/
theorem deletion_wall_irregular (Q : CoxFactor) {y r : Q.B →₀ ℝ} {i k : Q.B}
    (yi : y i = 0) (ki : k ≠ i) (rk : 0 < r k)
    (wall : ⇑(lam Q y) ∈ HXU06.SigmaT Q r) :
    ∃ q, IsPosRoot Q q ∧ q i = 0 ∧ E Q q y = 0 := by
  classical
  obtain ⟨T,hT,zero,hy⟩ := sigma_in_rootCoords Q wall
  have zy := zero_on_wall_cone Q zero hy
  by_contra! regular
  let D := Finset.univ.erase i
  let d := simpleRoot k
  let A := ↥(aPos Q.cs) × Bool
  let s (a : A) := if a.2 then E Q a.1.val d else -E Q a.1.val d
  obtain ⟨t,ht,sg⟩ := small_step (fun a : A => E Q a.1.val y) s
  let X : Set (Q.B →₀ ℝ) := {y + t • d, y + t • (-d)}
  have same : RootSignsAgree Q D X := by
    constructor
    · intro x hx
      apply (mem_VI Q D _).2
      intro j hj
      have e : j = i := by simpa [D] using hj
      subst j
      rcases hx with e | e <;> subst x <;> simp [yi,d,simpleRoot,ki]
    · intro q hq hD
      have qi := (mem_VI Q D _).1 hD i (by simp [D])
      have sign (p : Q.B →₀ ℝ) (hp : IsPosRoot Q p) (pi : p i=0) :
          (∀ x ∈ X, 0 ≤ E Q p x) ∨ (∀ x ∈ X, E Q p x ≤ 0) := by
        let a : ↥(aPos Q.cs) := ⟨p,(F16.mem_aPos Q.cs _).2 (Or.inl hp)⟩
        have e : E Q p (-d) = -E Q p d := by rw [E_symm,E_minus,E_symm Q d]
        have sp := sg (a,true)
        have sn := sg (a,false)
        simp only [a,s,ite_true,Bool.false_eq_true,ite_false] at sp sn
        rcases lt_or_gt_of_ne (regular p hp pi) with n | v
        · right; intro x hx; rcases hx with h | h <;> subst x
          · rw [E_affine]; exact (sp.2 n).le
          · rw [E_affine,e]; exact (sn.2 n).le
        · left; intro x hx; rcases hx with h | h <;> subst x
          · rw [E_affine]; exact (sp.1 v).le
          · rw [E_affine,e]; exact (sn.1 v).le
      rcases root_signs Q hq with pos | neg
      · exact sign q ⟨hq,pos⟩ qi
      · rcases sign (-q) ⟨root_minus Q hq,neg⟩ (by simp [qi]) with p | n
        · right; intro z hz; simpa [E_minus] using p z hz
        · left; intro z hz; simpa [E_minus] using n z hz
  obtain ⟨U,hU,hold⟩ := chamber_refinement_on Q D X same
  have xp := hold _ (show y + t • d ∈ X from Set.mem_insert ..)
  have xn := hold _ (show y + t • (-d) ∈ X from Set.mem_insert_of_mem _ rfl)
  have eq : (y+t•d)+(y+t•(-d)) = y+y := by rw [smul_neg]; abel
  have zz := zero_on_wall_cone Q zero (rootCone_face Q hU.1 hT xp xn (eq ▸ (rootCone Q T).add_mem hy hy))
  rw [E_affine,zy,zero_add,E_symm Q r d,E_simple] at zz
  cases hc : Q.chi.colour k <;> simp [hc,ht.ne',rk.ne'] at zz

private theorem cut_affine (Q : CoxFactor) {r x z} (ct : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r)
    (cz : ⇑(lam Q z) ∈ HXU06.rankTwoCutRegion Q r) {t : ℝ} (ht : 0 ≤ t) :
    ⇑(lam Q (x+t•z)) ∈ HXU06.rankTwoCutRegion Q r := by
  have lin (p) : HXU06.rootForm Q p (⇑(lam Q (x+t•z))) =
      HXU06.rootForm Q p (⇑(lam Q x)) + t * HXU06.rootForm Q p (⇑(lam Q z)) := by
    simp only [rootForm_coe]
    linarith [E_weight Q p (x+t•z),E_affine Q p x z t,E_weight Q p x,
      congrArg (t * ·) (E_weight Q p z)]
  refine ⟨by rw [lin,ct.1,cz.1,mul_zero,add_zero],?_⟩
  rintro ⟨p,c⟩ support
  have a := ct.2 _ support
  have b := cz.2 _ support
  cases c <;> simp only [HXU06.signedForm,Bool.false_eq_true,ite_false,ite_true,LinearMap.neg_apply,neg_nonneg] at a b ⊢
  · exact (lin p).trans_le (add_nonpos a (mul_nonpos_of_nonneg_of_nonpos ht b))
  · exact (lin p).ge.trans' (add_nonneg a (mul_nonneg ht b))

private theorem generic_wall_sum (Q : CoxFactor) {r} (hr : IsPosRoot Q r)
    (N : Finset (Q.B →₀ ℝ)) (nh : ∀ p ∈ N, ¬∃ k : ℝ, p = k • r) :
    ∃ b, IsNonneg b ∧ ⇑(lam Q b) ∈ HXU06.rankTwoCutRegion Q r ∧ ∀ p ∈ N, E Q p b ≠ 0 := by
  classical
  induction N using Finset.induction_on with
  | empty =>
    refine ⟨0,fun _ => le_rfl,⟨?_,?_⟩,by simp⟩
    · rw [rootForm_coe]; have h := E_weight Q r 0; simp [E,F26.epsForm] at h; linarith
    · rintro ⟨p,c⟩ _
      have h := E_weight Q p 0
      simp [E,F26.epsForm] at h
      cases c <;> simp [HXU06.signedForm,rootForm_coe] <;> linarith
  | @insert p N absent ih =>
    obtain ⟨b,bn,ct,bg⟩ := ih fun a ha => nh a (Finset.mem_insert_of_mem ha)
    obtain ⟨a,ha,za,pa⟩ : ∃ a, IsPosRoot Q a ∧ E Q r a = 0 ∧ E Q p a ≠ 0 := by
      by_contra! n
      exact nh p (Finset.mem_insert_self ..) (wall_annihilator Q hr n)
    have cut : ⇑(lam Q a) ∈ HXU06.rankTwoCutRegion Q r := by
      have e : bf Q r (lam Q a) = 0 := by linarith [E_weight Q r a]
      exact ⟨by rwa [rootForm_coe],fun s hs => hs.2.2.2 a ((F16.mem_aPos Q.cs _).2 (Or.inl ha)) e⟩
    by_cases done : E Q p b ≠ 0
    · exact ⟨b,bn,ct,by simpa using And.intro done bg⟩
    push_neg at done
    obtain ⟨t,ht,st⟩ := small_step (fun q : ↥N => E Q q.val b) (fun q => E Q q.val a)
    refine ⟨b+t•a,fun i => add_nonneg (bn i) (mul_nonneg ht.le (ha.2 i)),cut_affine Q ct cut ht.le,?_⟩
    intro q hq
    rw [E_affine]
    rcases Finset.mem_insert.mp hq with e | mem
    · subst q; simpa [done] using mul_ne_zero ht.ne' pa
    · rcases lt_or_gt_of_ne (bg q mem) with neg | pos
      · exact ((st ⟨q,mem⟩).2 neg).ne
      · exact ((st ⟨q,mem⟩).1 pos).ne'

private noncomputable def crossRow (Q : CoxFactor) (x q : Q.B →₀ ℝ) (i : Q.B) :=
  x i • q - ((if Q.chi.colour i then (1:ℝ) else -1)*E Q q x) • simpleRoot i

private theorem eval_crossRow (Q : CoxFactor) (x q b : Q.B →₀ ℝ) (i : Q.B) :
    E Q (crossRow Q x q i) b = x i * E Q q b - E Q q x * b i := by
  have lin (u v : Q.B →₀ ℝ) (k l : ℝ) :
      E Q (k • u + l • v) b = k * E Q u b + l * E Q v b := by
    simpa [E_symm Q b,E,F26.epsForm,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
      Finset.mul_sum,← Finset.sum_add_distrib] using (show
        (∑ j, (if Q.chi.colour j then (1:ℝ) else -1) * (k*u j+l*v j) * b j) =
        ∑ j, (k*((if Q.chi.colour j then (1:ℝ) else -1)*u j*b j)+l*((if Q.chi.colour j then (1:ℝ) else -1)*v j*b j)) from
        Finset.sum_congr rfl fun j _ => by ring)
  unfold crossRow
  rw [sub_eq_add_neg,← neg_smul,lin,E_simple]
  split <;> ring

private theorem transverse_row (Q : CoxFactor) {r x q : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (hq : IsPosRoot Q q)
    {i : Q.B} (hi : x i < 0) (ri : 0 < r i) (qi : q i = 0)
    (ct : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r) : ¬∃ k : ℝ, crossRow Q x q i = k • r := by
  rintro ⟨k,ek⟩
  have coef (j) (ne : i ≠ j) : x i * q j = k * r j := by
    have h := DFunLike.congr_fun ek j
    change x i * q j - _ * (simpleRoot i : Q.B →₀ ℝ) j = k * r j at h
    simpa [simpleRoot,ne,Ne.symm ne] using h
  obtain ⟨j,hj⟩ : ∃ j, 0 < q j := by
    by_contra! n
    exact root_ne_zero' Q hq.1 (by ext j; exact le_antisymm (n j) (hq.2 j))
  have ij : i ≠ j := by rintro rfl; linarith
  have kn : k < 0 := by
    by_contra! nn
    exact (mul_neg_of_neg_of_pos hi hj).not_ge ((coef j ij).symm ▸ mul_nonneg nn (hr.2 j))
  apply hi.not_ge
  apply support_at_simple_split Q hr i _ ct
  refine Or.inr ⟨q,hq,r i,x i/k,ri,div_pos_of_neg_of_neg hi kn,?_⟩
  ext j
  by_cases ne : i=j
  · subst j; simp [simpleRoot,qi]
  · simp [simpleRoot,ne]
    field_simp [kn.ne]
    linarith [coef j ne]

/-- A bad coordinate gives a nonnegative wall point regular in the deletion of a zero coordinate. -/
private theorem exit_point (Q : CoxFactor) {r x : Q.B →₀ ℝ} (hr : IsPosRoot Q r)
    (sz : 2 < r.support.card) (ct : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r)
    (bad : ∃ i, 0 < r i ∧ x i < 0) :
    ∃ (y : Q.B →₀ ℝ) (i k : Q.B), IsNonneg y ∧ y i = 0 ∧ k ≠ i ∧ 0 < r k ∧
      ⇑(lam Q y) ∈ HXU06.rankTwoCutRegion Q r ∧ ∀ q, IsPosRoot Q q → q i=0 → E Q q y ≠ 0 := by
  classical
  let z := x.filter (fun j => 0 < r j)
  have zct : ⇑(lam Q z) ∈ HXU06.rankTwoCutRegion Q r := by
    apply no_cut_of_same_signs Q (x:=x) _ ct
    intro p h
    unfold E F26.epsForm
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : 0 < r j
    · simp [z,Finsupp.filter_apply,e]
    · have h0 := h j (le_antisymm (le_of_not_gt e) (hr.2 j))
      simp [h0]
  have zr (i) (h : z i < 0) : 0 < r i := by
    by_contra v
    simp [z,Finsupp.filter_apply,v] at h
  let A := (Finset.univ : Finset (Q.B × ↥(aPos Q.cs))).filter fun w =>
    z w.1 < 0 ∧ IsPosRoot Q w.2.val ∧ w.2.val w.1 = 0
  let N := Finset.univ.image (fun j : Q.B => simpleRoot j) ∪ A.image (fun w => crossRow Q z w.2.val w.1)
  obtain ⟨b,bn,bc,ng⟩ := generic_wall_sum Q hr N (by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      rintro ⟨a,eq⟩
      have nz : a ≠ 0 := by
        rintro rfl
        have e := DFunLike.congr_fun eq i
        simp [simpleRoot] at e
      have sub : r.support ⊆ {i} := by
        intro j hj
        by_contra ne
        have ij : i ≠ j := fun e => ne (by simp [e])
        have e := DFunLike.congr_fun eq j
        simp [simpleRoot,ij,nz,Finsupp.mem_support_iff.mp hj] at e
      have := Finset.card_le_card sub
      simp at this; omega
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hn,hp,qi⟩ := (Finset.mem_filter.mp hw).2
      exact transverse_row Q hr hp hn (zr _ hn) qi zct)
  have bp (j) : 0 < b j := by
    have e := ng (simpleRoot j) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [E_simple] at e
    exact lt_of_le_of_ne (bn j) fun eq => e (by rw [← eq,mul_zero])
  obtain ⟨i₀,ri₀,xi₀⟩ := bad
  have zi₀ : z i₀ < 0 := by simpa [z,Finsupp.filter_apply,ri₀] using xi₀
  obtain ⟨i,_,largest⟩ := Finset.exists_max_image (Finset.univ : Finset Q.B) (fun j => -(z j)/b j) ⟨i₀,Finset.mem_univ _⟩
  let t := -(z i)/b i
  have ht : 0 < t := (div_pos (neg_pos.mpr zi₀) (bp i₀)).trans_le (largest i₀ (Finset.mem_univ _))
  have zi : z i < 0 := neg_pos.mp ((div_pos_iff_of_pos_right (bp i)).mp ht)
  obtain ⟨k,ki,rk⟩ : ∃ k ≠ i, 0 < r k := by
    by_contra! all
    have sub : r.support ⊆ {i} := by
      intro j hj
      by_contra ne
      exact Finsupp.mem_support_iff.mp hj (le_antisymm (all j fun e => ne (by simp [e])) (hr.2 j))
    have := Finset.card_le_card sub
    simp at this; omega
  refine ⟨z+t•b,i,k,fun j => ?_,?_,ki,rk,cut_affine Q zct bc ht.le,?_⟩
  · have h := (div_le_iff₀ (bp j)).mp (largest j (Finset.mem_univ _))
    change 0 ≤ z j + t*b j
    linarith
  · change z i+t*b i=0
    rw [show t*b i = -(z i) from div_mul_cancel₀ _ (bp i).ne']; ring
  · intro q hq qi zero
    let a : ↥(aPos Q.cs) := ⟨q,(F16.mem_aPos Q.cs _).2 (Or.inl hq)⟩
    have mem : (i,a) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,zi,hq,qi⟩
    have ev := ng _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem))
    apply ev
    change E Q (crossRow Q z q i) b = 0
    rw [eval_crossRow]
    rw [E_affine] at zero
    have tt : t*b i = -z i := div_mul_cancel₀ _ (bp i).ne'
    linear_combination -(b i)*zero + E Q q b*tt

private theorem positive_carrier (Q : CoxFactor) (x : Q.B →₀ ℝ) :
    ∃ T ∈ gammaC Q.chi, ∃ f : (Q.B →₀ ℝ) → ℝ≥0, (∀ a ∈ T, 0 < f a) ∧ ∑ a ∈ T, f a • a = x := by
  classical
  obtain ⟨w,hw⟩ := weightChamber_exists Q x
  obtain ⟨f,_,eq⟩ := Submodule.mem_span_finset.mp (class_holds Q hw)
  let T := (chamberClass Q w).filter (fun a => 0 < f a)
  have hT := subset_supported Q (show chamberClass Q w ∈ supportedFaces Q Finset.univ from ⟨class_mem Q w,by simp⟩)
    (Finset.filter_subset (fun a => 0 < f a) _)
  have eqT : ∑ a ∈ T, f a • a = x := by
    rw [← eq]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha no
    have le : f a ≤ 0 := le_of_not_gt fun p => no (Finset.mem_filter.mpr ⟨ha,p⟩)
    simp [nonpos_iff_eq_zero.mp le]
  exact ⟨T,hT.1,f,fun _ ha => (Finset.mem_filter.mp ha).2,eqT⟩

theorem cut_coverage_direct (Q : CoxFactor) :
    ∀ r, IsPosRoot Q r → HXU06.rankTwoCutRegion Q r ⊆ HXU06.SigmaT Q r := by
  classical
  let P (r : Q.B →₀ ℝ) := ∀ T ∈ gammaC Q.chi, ∀ f : (Q.B →₀ ℝ) → ℝ≥0,
    (∀ a ∈ T, 0 < f a) → ⇑(lam Q (∑ a ∈ T, f a • a)) ∈ HXU06.rankTwoCutRegion Q r → ∀ a ∈ T, E Q r a = 0
  have base (i : Q.B) : P (simpleRoot i) := by
    intro T hT f pos cut
    apply root_in_simple_wall Q hT rfl f pos
    have z := cut.1
    rw [rootForm_coe] at z
    rw [E_weight,z,mul_zero]
  have back (c : Bool) {r} (hr : IsPosRoot Q r) (h : P (colMap Q (!c) r)) : P r := by
    by_cases simple : ∃ j, r = simpleRoot j
    · obtain ⟨i,rfl⟩ := simple; exact base i
    intro T hT f pos ct
    have rr := pos_after_block Q (!c) hr (fun i _ e => simple ⟨i,e⟩)
    apply carrier_step Q hr c h rr hT f pos ct
    intro j rj
    by_contra! neg
    by_cases sz : r.support.card ≤ 2
    · exact neg.not_ge (support_on_two_nodes Q hr rj sz ct)
    obtain ⟨y,i,k,nn,yi,ki,rk,yct,reg⟩ := exit_point Q hr (lt_of_not_ge sz) ct ⟨j,rj,neg⟩
    obtain ⟨U,hU,g,gp,eq⟩ := positive_carrier Q y
    have vv := carrier_step Q hr c h rr hU g gp (eq ▸ yct) (fun i _ => eq ▸ nn i)
    have wall := cut_labels Q hU g eq.symm vv
    obtain ⟨q,hq,qi,e⟩ := deletion_wall_irregular Q yi ki rk wall
    exact reg q hq qi e
  have walk {a : Q.B →₀ ℝ} {k : ℕ} (hr : IsPosRoot Q a) (neg : ∃ i, (Rphi Q.chi)^[k] a = -simpleRoot i) : P a := by
    induction k generalizing a with
    | zero =>
      obtain ⟨i,e⟩ := neg
      change a = -simpleRoot i at e
      have n := hr.2 i
      norm_num [e,simpleRoot] at n
    | succ k ih =>
      rw [Function.iterate_succ_apply] at neg
      by_cases simpA : ∃ i, a = simpleRoot i
      · obtain ⟨i,rfl⟩ := simpA; exact base i
      obtain ⟨_,_,e,_⟩ | ⟨i,_,e,_⟩ | e := rot_cases Q a
      · exact (simpA ⟨_,e⟩).elim
      · have n := hr.2 i; norm_num [e,simpleRoot] at n
      have h1 := pos_after_block Q false hr (fun i _ e => simpA ⟨i,e⟩)
      apply back true hr
      by_cases sing : ∃ i, colMap Q false a = simpleRoot i
      · obtain ⟨i,eq⟩ := sing; rw [show (!true) = false from rfl,eq]; exact base i
      apply back false h1
      have h2 := pos_after_block Q true h1 (fun i _ e => sing ⟨i,e⟩)
      rw [e] at neg
      exact ih h2 neg
  intro r hr z hz
  let u := (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm z
  let x := rootCoords Q Finset.univ u
  have e : lam Q x = u := rootCoords_full_inj Q (coords_lam Q x)
  have ez : ⇑(lam Q x) = z := by rw [e]; exact (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).apply_symm_apply z
  obtain ⟨T,hT,f,hp,eqT⟩ := positive_carrier Q x
  obtain ⟨k,i,ex⟩ := F49.C1Api.iterate_neg Q.cs Q.chi r ((F16.mem_aPos Q.cs _).2 (Or.inl hr))
  have inx : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r := ez ▸ hz
  rw [← ez]
  exact cut_labels Q hT f eqT.symm (walk hr ⟨i,ex⟩ T hT f hp (eqT ▸ inx))

end HXRF.PERRONLOCAux

theorem unitProof_CF91 : HXU06.CF91 := by
  intro Q _ r hr z hz
  exact HXRF.PERRONLOCAux.cut_coverage_direct Q r hr hz
