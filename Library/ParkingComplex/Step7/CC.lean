/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step7.Defs
public import Library.ParkingComplex.Step7.Bridge
public import Library.MilnorBase.CoxeterGroups.ParabolicMembership
public import Library.ParkingComplex.Step2.CoxGeom

@[expose] public section

/-!
# The parity of the Coxeter number and the opposition

HAND PROOF. Let `h` be the order of the bipartite Coxeter element, `c_b`, `c_w` the products of the two colours, `w_0` the longest element and `i ↦
i*` the opposition, `w_0 s_i w_0 = s_(i*)`. The hypothesis is that `w_0` is the alternating word in `c_b`, `c_w` with `h` letters, for each of the two
first letters. The theorem `cc_of_awWord'`: `h` is even exactly when `*` keeps the colours, and odd exactly when `*` changes each colour; in the odd
case `*` has no fixed node and the rank is even. (1) If `h` is even, `w_0 = (c_b c_w)^k = (c_w c_b)^k`, and `w_0² = 1` gives `w_0 c_b w_0 = c_b`. If
`h` is odd, the same algebra gives `w_0 c_w w_0 = c_b`. (2) If `w_0 c_b w_0` is the product of the colour `b'`, then `*` sends the colour `b` into
`b'`: `w_0 c_b w_0` is a product of different simple reflections, and one of them is `s_(i*)`, so it is not in the maximal parabolic subgroup without
`i*`; but the product of the colour `b'` is in it when `i*` has another colour. (3) In the odd case `*` is an involution of the graph that changes the
colours, so the number of nodes is even.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F7.CC

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- A product of pairwise commuting involutions is an involution. -/
theorem noncommProd_mul_self_of_forall {α β : Type*} [Monoid β] (s : Finset α) (f : α → β)
    (comm : (s : Set α).Pairwise (Function.onFun Commute f)) (hf : ∀ i ∈ s, f i * f i = 1) :
    s.noncommProd f comm * s.noncommProd f comm = 1 := by
  rw [← Finset.noncommProd_mul_distrib f f comm comm comm,
    Finset.noncommProd_eq_pow_card _ _ _ 1 (fun x hx => by simpa using hf x hx), one_pow]

/-- Internal: a colour-class product is an involution. -/
theorem prod_mul_self [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  unfold Bicolouring.prod
  exact noncommProd_mul_self_of_forall _ _ _ (fun i _ => cs.simple_mul_simple_self i)

theorem noncommProd_not_mem_maxParabolic (cs : CoxeterSystem M W) (X : Finset B) (f : B → B)
    (hX : (X : Set B).Pairwise fun i j => Commute (cs.simple (f i)) (cs.simple (f j)))
    (hf : Set.InjOn f X) (i₀ : B) (hi₀ : i₀ ∈ X) :
    X.noncommProd (fun i => cs.simple (f i)) hX ∉ maxParabolic cs (f i₀) := by
  classical
  intro hmem
  rw [← Finset.noncommProd_erase_mul X hi₀ (fun i => cs.simple (f i)) hX] at hmem
  have hrest : ∀ c, (X.erase i₀).noncommProd (fun i => cs.simple (f i)) c ∈ maxParabolic cs (f i₀) := by
    intro c
    refine Subgroup.noncommProd_mem _ c (fun i hi => ?_)
    have hne : f i ≠ f i₀ := fun h =>
      Finset.ne_of_mem_erase hi (hf (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hi))
        (Finset.mem_coe.mpr hi₀) h)
    exact F2.CoxParabolic.simple_mem_parabolic cs (show f i ∈ ({f i₀}ᶜ : Set B) from hne)
  have hlast : cs.simple (f i₀) ∈ maxParabolic cs (f i₀) :=
    (Subgroup.mul_mem_cancel_left _ (hrest _)).mp hmem
  exact ((F2.CoxParabolic.simple_mem_parabolic_iff cs (F2.CoxGeom.simple_injective cs)).mp hlast)
    (Set.mem_singleton _)

/-- Internal: a class product lies in `W_(S - a)` when `a` is not in the class. -/
theorem prod_mem_maxParabolic [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) (a : B)
    (ha : χ.colour a ≠ b) : χ.prod b ∈ maxParabolic cs a := by
  unfold Bicolouring.prod
  refine Subgroup.noncommProd_mem _ _ (fun j hj => ?_)
  have hjb : χ.colour j = b := (Finset.mem_filter.mp hj).2
  have hne : j ≠ a := fun h => ha (h ▸ hjb)
  exact F2.CoxParabolic.simple_mem_parabolic cs (show j ∈ ({a}ᶜ : Set B) from hne)

/-- Internal: conjugating a class product by `w₀` gives a product of the `s_(ι j)`, which does not lie in
`W_(S - ι i)` for `i` in the class (`Finset.map_noncommProd` with `MulAut.conj w₀`, then the SUPPORT step). -/
theorem conj_prod_not_mem [Fintype B] (cs : CoxeterSystem M W) (hL : LongestUnivFacts cs)
    (hO : OppUnivFacts cs) (χ : Bicolouring cs) (b : Bool) (i : B) (hi : χ.colour i = b) :
    longest cs Set.univ * χ.prod b * longest cs Set.univ ∉ maxParabolic cs (opp cs Set.univ i) := by
  have hw : (longest cs Set.univ)⁻¹ = longest cs Set.univ := inv_eq_of_mul_eq_one_left hL.2.2.1
  have hc : longest cs Set.univ * χ.prod b * longest cs Set.univ =
      MulAut.conj (longest cs Set.univ) (χ.prod b) := by
    rw [MulAut.conj_apply, hw]
  have hcomm : ((Finset.univ.filter (fun i => χ.colour i = b) : Finset B) : Set B).Pairwise
      (Function.onFun Commute cs.simple) := fun i hi j hj _ =>
    χ.comm i j ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm)
  have hP : χ.prod b = (Finset.univ.filter (fun i => χ.colour i = b)).noncommProd cs.simple hcomm := rfl
  have hs : ∀ j ∈ Finset.univ.filter (fun i => χ.colour i = b),
      MulAut.conj (longest cs Set.univ) (cs.simple j) = cs.simple (opp cs Set.univ j) := by
    intro j _
    rw [MulAut.conj_apply, hw]
    exact hO.2.1 j
  have hcomm' : ((Finset.univ.filter (fun i => χ.colour i = b) : Finset B) : Set B).Pairwise
      fun i j => Commute (cs.simple (opp cs Set.univ i)) (cs.simple (opp cs Set.univ j)) := by
    intro i hi j hj hij
    have hij' := (show Commute (cs.simple i) (cs.simple j) from hcomm hi hj hij).map
      (MulAut.conj (longest cs Set.univ))
    rwa [hs i hi, hs j hj] at hij'
  have hconj : MulAut.conj (longest cs Set.univ)
      ((Finset.univ.filter (fun i => χ.colour i = b)).noncommProd cs.simple hcomm) =
      (Finset.univ.filter (fun i => χ.colour i = b)).noncommProd
        (fun j => cs.simple (opp cs Set.univ j)) hcomm' :=
    (Finset.map_noncommProd _ _ hcomm _).trans (Finset.noncommProd_congr rfl hs _)
  rw [hc, hP, hconj]
  exact noncommProd_not_mem_maxParabolic cs _ _ hcomm' hO.1.injective.injOn i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

/-- Internal: if `w₀ c_b w₀ = c_b'`, then `ι` maps the colour class `b` into the class `b'`. -/
theorem colour_opp_of_conj [Fintype B] (cs : CoxeterSystem M W) (hL : LongestUnivFacts cs)
    (hO : OppUnivFacts cs) (χ : Bicolouring cs) (b b' : Bool)
    (h : longest cs Set.univ * χ.prod b * longest cs Set.univ = χ.prod b') (i : B) (hi : χ.colour i = b) :
    χ.colour (opp cs Set.univ i) = b' := by
  by_contra hne
  have hnot := conj_prod_not_mem cs hL hO χ b i hi
  rw [h] at hnot
  exact hnot (prod_mem_maxParabolic χ b' (opp cs Set.univ i) hne)

/-- `(x y)^k x = x (y x)^k`. -/
theorem pow_mul_eq_mul_pow {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    (x * y) ^ k * x = x * (y * x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (x * y) ^ (k + 1) * x = (x * y) ^ k * x * (y * x) := by rw [pow_succ]; simp only [mul_assoc]
      _ = x * (y * x) ^ k * (y * x) := by rw [ih]
      _ = x * (y * x) ^ (k + 1) := by rw [pow_succ]; simp only [mul_assoc]

/-- EVEN case algebra: `w₀ = (x y)^k = (y x)^k` and `w₀² = 1` give `w₀ x w₀ = x`. -/
theorem conj_eq_of_even {G : Type*} [Group G] (x y w : G) (k : ℕ) (h1 : (x * y) ^ k = w)
    (h2 : (y * x) ^ k = w) (hw : w * w = 1) : w * x * w = x := by
  calc w * x * w = (x * y) ^ k * x * w := by rw [h1]
    _ = x * (y * x) ^ k * w := by rw [pow_mul_eq_mul_pow]
    _ = x * w * w := by rw [h2]
    _ = x := by rw [mul_assoc, hw, mul_one]

/-- ODD case algebra: `x² = y² = 1`, `w₀ = x (y x)^k = y (x y)^k` give `w₀ y w₀ = x`. -/
theorem conj_eq_of_odd {G : Type*} [Group G] (x y w : G) (k : ℕ) (hx : x * x = 1) (hy : y * y = 1)
    (h1 : x * (y * x) ^ k = w) (h2 : y * (x * y) ^ k = w) : w * y * w = x := by
  have hinv : y * x = (x * y)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_assoc, ← mul_assoc x x y, hx, one_mul, hy])
  calc w * y * w = x * (y * x) ^ k * y * (y * (x * y) ^ k) := by rw [h1, h2]
    _ = x * ((y * x) ^ k * (y * y) * (x * y) ^ k) := by simp only [mul_assoc]
    _ = x * ((y * x) ^ k * (x * y) ^ k) := by rw [hy, mul_one]
    _ = x := by rw [hinv, inv_pow, inv_mul_cancel, mul_one]

theorem cc_of_awWord' [Fintype B] [Nonempty B] [Finite W] (cs : CoxeterSystem M W)
    (hBip : BipCardProp B) (hL : LongestUnivFacts cs) (hO : OppUnivFacts cs)
    (χ : Bicolouring cs) (hAW : χ.AWWord) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) := by
  obtain ⟨hA1, hA2⟩ := hAW
  have hcb := prod_mul_self χ true
  have hcw := prod_mul_self χ false
  have hw0 : longest cs Set.univ * longest cs Set.univ = 1 := hL.2.2.1
  have hpres : Even χ.order → ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i := by
    rintro ⟨k, hk⟩ i
    have hk2 : χ.order = 2 * k := by omega
    rw [hk2, F7.Bridge.altProd_two_mul] at hA1 hA2
    have hb : longest cs Set.univ * χ.prod true * longest cs Set.univ = χ.prod true :=
      conj_eq_of_even _ _ _ k hA1 hA2 hw0
    have hw : longest cs Set.univ * χ.prod false * longest cs Set.univ = χ.prod false :=
      conj_eq_of_even _ _ _ k hA2 hA1 hw0
    cases hci : χ.colour i
    · exact colour_opp_of_conj cs hL hO χ false false hw i hci
    · exact colour_opp_of_conj cs hL hO χ true true hb i hci
  have hswap : Odd χ.order → ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i := by
    rintro ⟨k, hk⟩ i
    rw [hk, F7.Bridge.altProd_two_mul_add_one] at hA1 hA2
    have hb : longest cs Set.univ * χ.prod false * longest cs Set.univ = χ.prod true :=
      conj_eq_of_odd _ _ _ k hcb hcw hA1 hA2
    have hw : longest cs Set.univ * χ.prod true * longest cs Set.univ = χ.prod false :=
      conj_eq_of_odd _ _ _ k hcw hcb hA2 hA1
    cases hci : χ.colour i
    · rw [colour_opp_of_conj cs hL hO χ false true hb i hci]
      exact fun h => Bool.noConfusion h
    · rw [colour_opp_of_conj cs hL hO χ true false hw i hci]
      exact fun h => Bool.noConfusion h
  have hexcl : ¬ ((∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i)) := by
    rintro ⟨hp, hs⟩
    obtain ⟨i⟩ := (inferInstance : Nonempty B)
    exact hs i (hp i)
  refine ⟨⟨hpres, fun hp => ?_⟩, ⟨hswap, fun hs => ?_⟩, ?_, ?_⟩
  · rcases Nat.even_or_odd χ.order with he | ho
    · exact he
    · exact (hexcl ⟨hp, hswap ho⟩).elim
  · rcases Nat.even_or_odd χ.order with he | ho
    · exact (hexcl ⟨hpres he, hs⟩).elim
    · exact ho
  · intro ho i hfix
    have := hswap ho i
    rw [hfix] at this
    exact this rfl
  · intro ho
    let φ : (⊥ : SimpleGraph B) ≃g (⊥ : SimpleGraph B) :=
      { toEquiv := Function.Involutive.toPerm _ hO.1
        map_rel_iff' := by simp }
    exact hBip ⊥ χ.colour φ (fun v => hO.1 v) (fun v => hswap ho v)

end F7.CC
