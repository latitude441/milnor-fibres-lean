/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step9.PlaneAlg

@[expose] public section

/-!
# The alternating products of length h are the longest element

HAND PROOF. Let the plane of Steinberg have the parameter `μ = cos(π/p)`. The theorem `awWord_of_plane'` says that both alternating products of `p`
factors are the longest element `w_0`, and that the order `h` of `c` is `p`. (1) From `u_k sin θ = sin(kθ)` with `θ = π/p` one has `u_(p-1) = 1`, `u_p
= 0`, `u_(p+1) = -1`. So both products send `a + b` to `-(a + b)`. (2) The point `a + b` is in the open chamber. An element that sends a point of the
open chamber to its negative is `w_0`, because `w_0` sends the open chamber to its negative and only the identity keeps a point of it inside. (3)
`c^p` is an alternating product of `2p` factors, so it is the product of two of the words, `w_0 w_0 = 1`. For `0 < m < p`, `c^m = 1` would give
`u_(2m) = 0` and `u_(2m+1) = 1`, that is, `sin(2mθ) = 0` and `cos(2mθ) = 1`, which is false for `0 < 2mθ < 2π`. (4) For one node both products of two
factors are `s`, and `h = 2`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F9.Word

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `altProd x y 1 = x`. -/
theorem altProd_one {G : Type*} [Monoid G] (x y : G) : altProd x y 1 = x := mul_one x

/-- `altProd x y 2 = x y`. -/
theorem altProd_two {G : Type*} [Monoid G] (x y : G) : altProd x y 2 = x * y := by
  show x * (y * 1) = x * y
  rw [mul_one]

/-- Splitting an alternating product after `m` factors. -/
theorem altProd_add {G : Type*} [Monoid G] (x y : G) (m n : ℕ) :
    altProd x y (m + n) =
      altProd x y m * altProd (if Even m then x else y) (if Even m then y else x) n := by
  induction m generalizing x y with
  | zero =>
    rw [zero_add, Glue.altProd_zero, one_mul, ite_eq_left Even.zero, ite_eq_left Even.zero]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, Glue.altProd_succ, ih, Glue.altProd_succ, mul_assoc,
      PlaneAlg.ite_even_succ, PlaneAlg.ite_even_succ]

/-- The last factor of an alternating product: `x` after an even number of factors, `y` after an odd one. -/
theorem altProd_succ_right {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    altProd x y (k + 1) = altProd x y k * (if Even k then x else y) := by
  rw [altProd_add x y k 1, altProd_one]

/-- `altProd x y (2 m) = (x y)^m`. -/
theorem altProd_two_mul {G : Type*} [Monoid G] (x y : G) (m : ℕ) :
    altProd x y (2 * m) = (x * y) ^ m := by
  induction m with
  | zero => rw [mul_zero, Glue.altProd_zero, pow_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Glue.altProd_succ, Glue.altProd_succ, ih, pow_succ',
      mul_assoc]

/-- With a single node `i`: `χ.prod b` is `s_i` when `i` has colour `b`, and `1` otherwise. -/
theorem prod_eq_of_unique [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B}
    (hi : ∀ j : B, j = i) (b : Bool) :
    χ.prod b = if χ.colour i = b then cs.simple i else 1 := by
  unfold Bicolouring.prod
  by_cases hb : χ.colour i = b
  · rw [ite_eq_left hb]
    have hs : Finset.univ.filter (fun j => χ.colour j = b) = {i} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩, fun x _ => hi x⟩
    refine (Finset.noncommProd_congr (g := cs.simple) hs (fun _ _ => rfl) _).trans ?_
    exact Finset.noncommProd_singleton _ _
  · rw [ite_eq_right hb]
    have hs : Finset.univ.filter (fun j => χ.colour j = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      rw [hi x] at hx
      exact hb hx
    refine (Finset.noncommProd_congr (g := cs.simple) hs (fun _ _ => rfl) _).trans ?_
    exact Finset.noncommProd_empty _ _

/-- With a single node `i`: `w₀ = s_i`. -/
theorem longest_eq_simple [Finite W] (cs : CoxeterSystem M W) {i : B} (hi : ∀ j : B, j = i) :
    longest cs Set.univ = cs.simple i := by
  have hL : IsLongest cs Set.univ (cs.simple i) := by
    unfold IsLongest
    refine ⟨?_, fun s _ => ?_⟩
    · rw [Glue.parabolic_univ cs]
      exact Subgroup.mem_top _
    · rw [hi s, cs.simple_mul_simple_self, CoxeterSystem.length_one, cs.length_simple]
      exact Nat.one_pos
  exact (Glue.existsUnique_isLongest cs Set.univ).unique (Glue.isLongest_longest cs) hL

/-- Rank one: AW-WORD holds and `h = 2`. -/
theorem awWord_rank_one' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (h : ∃ i : B, ∀ j : B, j = i) :
    χ.AWWord ∧ χ.order = 2 := by
  obtain ⟨i, hi⟩ := h
  have hw0 := longest_eq_simple cs hi
  have hc : χ.prod true * χ.prod false = cs.simple i ∧ χ.prod false * χ.prod true = cs.simple i := by
    rw [prod_eq_of_unique cs χ hi true, prod_eq_of_unique cs χ hi false]
    cases χ.colour i <;> simp
  have hord : χ.order = 2 := by
    unfold Bicolouring.order
    rw [hc.1]
    exact Glue.orderOf_simple cs i
  refine ⟨?_, hord⟩
  unfold Bicolouring.AWWord
  rw [hord, altProd_two, altProd_two, hc.1, hc.2, hw0]
  exact ⟨rfl, rfl⟩

/-- `IsPlane` at `μ = cos (π / p)` forces `p ≥ 3` (`0 < μ < 1`). -/
theorem three_le_of_isPlane [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {p : ℕ} (hP : IsPlane cs χ a b (Real.cos (Real.pi / p))) : 3 ≤ p := by
  by_contra hlt
  have h3 : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases h3 with rfl | rfl | rfl
  · have h := hP.mu_lt_one
    rw [Nat.cast_zero, div_zero, Real.cos_zero] at h
    exact lt_irrefl _ h
  · have h := hP.mu_pos
    rw [Nat.cast_one, div_one, Real.cos_pi] at h
    linarith
  · have h := hP.mu_pos
    rw [Nat.cast_ofNat, Real.cos_pi_div_two] at h
    exact lt_irrefl _ h

/-- The values `u_q = 1`, `u_{q+1} = 0`, `u_{q+2} = -1` at `μ = cos (π / (q + 1))`, `q ≥ 1`. -/
theorem planeSeq_values (q : ℕ) (hq : 1 ≤ q) :
    planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) q = 1 ∧
      planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (q + 1) = 0 ∧
      planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (q + 1 + 1) = -1 := by
  set θ := Real.pi / ((q + 1 : ℕ) : ℝ) with hθ
  have hpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hq1 : (1 : ℝ) < ((q + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    push_cast
    linarith
  have hθpos : 0 < θ := div_pos Real.pi_pos hpos
  have hθlt : θ < Real.pi := by
    rw [hθ]
    exact div_lt_self Real.pi_pos hq1
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
  have hpθ : ((q + 1 : ℕ) : ℝ) * θ = Real.pi := by
    rw [hθ]
    field_simp
  have hqθ : (q : ℝ) * θ = Real.pi - θ := by
    have e : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
    rw [e] at hpθ
    linarith
  have hq2θ : ((q + 1 + 1 : ℕ) : ℝ) * θ = Real.pi + θ := by
    have e : ((q + 1 + 1 : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e, add_mul, hpθ, one_mul]
  have e0 := PlaneAlg.planeSeq_mul_sin' θ q
  have e1 := PlaneAlg.planeSeq_mul_sin' θ (q + 1)
  have e2 := PlaneAlg.planeSeq_mul_sin' θ (q + 1 + 1)
  rw [hqθ, Real.sin_pi_sub] at e0
  rw [hpθ, Real.sin_pi] at e1
  rw [hq2θ, Real.sin_add, Real.sin_pi, Real.cos_pi] at e2
  refine ⟨?_, ?_, ?_⟩
  · exact mul_right_cancel₀ hs.ne' (e0.trans (one_mul _).symm)
  · exact (mul_eq_zero.mp e1).resolve_right hs.ne'
  · exact mul_right_cancel₀ hs.ne' (by rw [e2]; ring)

/-- `c^m ≠ 1` on the plane: `u_{2m} = 0` and `u_{2m+1} = 1` are impossible for `0 < m < q + 1`. -/
theorem planeSeq_not_period (q m : ℕ) (hm0 : 0 < m) (hm : m < q + 1) :
    ¬ (planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m) = 0 ∧
      planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m + 1) = 1) := by
  rintro ⟨h0, h1⟩
  set θ := Real.pi / ((q + 1 : ℕ) : ℝ) with hθ
  have hpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hq1 : (1 : ℝ) < ((q + 1 : ℕ) : ℝ) := by
    have h1q : 1 ≤ q := by omega
    have : (1 : ℝ) ≤ q := by exact_mod_cast h1q
    push_cast
    linarith
  have hθpos : 0 < θ := div_pos Real.pi_pos hpos
  have hθlt : θ < Real.pi := by
    rw [hθ]
    exact div_lt_self Real.pi_pos hq1
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
  have e0 := PlaneAlg.planeSeq_mul_sin' θ (2 * m)
  have e1 := PlaneAlg.planeSeq_mul_sin' θ (2 * m + 1)
  rw [h0, zero_mul] at e0
  rw [h1, one_mul] at e1
  have hcast : ((2 * m + 1 : ℕ) : ℝ) * θ = ((2 * m : ℕ) : ℝ) * θ + θ := by push_cast; ring
  rw [hcast, Real.sin_add, ← e0, zero_mul, zero_add] at e1
  have hc : Real.cos (((2 * m : ℕ) : ℝ) * θ) = 1 :=
    mul_right_cancel₀ hs.ne' (e1.symm.trans (one_mul _).symm)
  have hxpos : 0 < ((2 * m : ℕ) : ℝ) * θ := by
    have : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
    exact mul_pos this hθpos
  have hxlt : ((2 * m : ℕ) : ℝ) * θ < 2 * Real.pi := by
    have hmr : (m : ℝ) < (q : ℝ) + 1 := by exact_mod_cast hm
    rw [hθ, ← mul_div_assoc, div_lt_iff₀ hpos]
    push_cast
    nlinarith [Real.pi_pos]
  have hx0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hxlt).mp hc
  linarith

/-- `a + b` lies in the open chamber. -/
theorem add_mem_openChamber [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) : a + b ∈ openChamber M := by
  have h := (hP.chamber 1 1).mpr ⟨by linarith [hP.mu_lt_one], by linarith [hP.mu_lt_one]⟩
  rwa [one_smul, one_smul] at h

/-- An element sending a point of the open chamber to its negative is `w₀`. -/
theorem eq_longest_of_apply_neg [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ}
    (hx : x ∈ openChamber M) {w : W} (hw : CoxeterSystem.geometricRepresentation cs w x = -x) :
    w = longest cs Set.univ := by
  have h1 := Set.mem_image_of_mem
    (fun y => CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) y) hx
  rw [Glue.longest_openChamber_univ cs] at h1
  have h2 : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ * w) x ∈ openChamber M := by
    rw [Glue.geometricRepresentation_mul_apply, hw, map_neg]
    exact h1
  have h3 := Glue.eq_one_of_mem_openChamber cs hx h2
  rw [eq_inv_of_mul_eq_one_right h3, Glue.longest_inv]

/-- The word of `q + 1` factors starting with `c_b` sends `a + b` to `-(a + b)`. -/
theorem black_neg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) {q : ℕ}
    (h0 : planeSeq μ q = 1) (h1 : planeSeq μ (q + 1) = 0) (h2 : planeSeq μ (q + 1 + 1) = -1) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (q + 1)) (a + b) =
      -(a + b) := by
  have hB := PlaneAlg.altProd_apply_black' cs χ hP (q + 1)
  have hB' := PlaneAlg.altProd_apply_black' cs χ hP q
  rw [h1, h2] at hB
  rw [h0, h1] at hB'
  rw [PlaneAlg.ite_even_succ] at hB
  by_cases hq : Even q
  · rw [ite_eq_left hq] at hB hB'
    have ha : CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod true) (χ.prod false) (q + 1)) a = -b := by
      rw [altProd_succ_right, ite_eq_left hq, Glue.geometricRepresentation_mul_apply, hP.black_a, map_neg,
        hB']
      module
    rw [map_add, ha, hB]
    module
  · rw [ite_eq_right hq] at hB hB'
    have hb : CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod true) (χ.prod false) (q + 1)) b = -b := by
      rw [altProd_succ_right, ite_eq_right hq, Glue.geometricRepresentation_mul_apply, hP.white_b, map_neg,
        hB']
      module
    rw [map_add, hB, hb]
    module

/-- The word of `q + 1` factors starting with `c_w` sends `a + b` to `-(a + b)`. -/
theorem white_neg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) {q : ℕ}
    (h0 : planeSeq μ q = 1) (h1 : planeSeq μ (q + 1) = 0) (h2 : planeSeq μ (q + 1 + 1) = -1) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod false) (χ.prod true) (q + 1)) (a + b) =
      -(a + b) := by
  have hW := PlaneAlg.altProd_apply_white' cs χ hP (q + 1)
  have hW' := PlaneAlg.altProd_apply_white' cs χ hP q
  rw [h1, h2] at hW
  rw [h0, h1] at hW'
  rw [PlaneAlg.ite_even_succ] at hW
  by_cases hq : Even q
  · rw [ite_eq_left hq] at hW hW'
    have hb : CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod false) (χ.prod true) (q + 1)) b = -a := by
      rw [altProd_succ_right, ite_eq_left hq, Glue.geometricRepresentation_mul_apply, hP.white_b, map_neg,
        hW']
      module
    rw [map_add, hW, hb]
    module
  · rw [ite_eq_right hq] at hW hW'
    have ha : CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod false) (χ.prod true) (q + 1)) a = -a := by
      rw [altProd_succ_right, ite_eq_right hq, Glue.geometricRepresentation_mul_apply, hP.black_a, map_neg,
        hW']
      module
    rw [map_add, ha, hW]
    module

/-- On Steinberg's plane at `μ = cos (π / (q + 1))`, with both words of `q + 1` factors equal to `w₀`:
`h = q + 1`. -/
theorem order_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {q : ℕ} (hP : IsPlane cs χ a b (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))))
    (hX : altProd (χ.prod true) (χ.prod false) (q + 1) = longest cs Set.univ)
    (hY : altProd (χ.prod false) (χ.prod true) (q + 1) = longest cs Set.univ) :
    χ.order = q + 1 := by
  unfold Bicolouring.order
  rw [orderOf_eq_iff (Nat.succ_pos q)]
  refine ⟨?_, fun m hm hm0 hcm => ?_⟩
  · rw [← altProd_two_mul, two_mul, altProd_add]
    by_cases he : Even (q + 1)
    · rw [ite_eq_left he, ite_eq_left he, hX, Glue.longest_mul_self]
    · rw [ite_eq_right he, ite_eq_right he, hX, hY, Glue.longest_mul_self]
  · rw [← altProd_two_mul] at hcm
    have hB := PlaneAlg.altProd_apply_black' cs χ hP (2 * m)
    rw [ite_eq_left (even_two_mul m), hcm, Glue.geometricRepresentation_one_apply] at hB
    have hz : (planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m + 1) - 1) • a +
        planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m) • b = 0 := by
      have e : (planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m + 1) - 1) • a +
          planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m) • b =
          (planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m + 1) • a +
            planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m) • b) - a := by
        module
      rw [e, ← hB, sub_self]
    obtain ⟨hs, ht⟩ := hP.indep _ _ hz
    exact planeSeq_not_period q m hm0 hm ⟨ht, by linarith⟩

/-- For finite `W` and Steinberg's plane at `μ = cos (π / p)`: both alternating products of `p` factors equal
`w₀` (they send the chamber point `a + b` to `-(a + b)`), and `h = orderOf (c_b c_w) = p`. -/
theorem awWord_of_plane' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {p : ℕ} (hP : IsPlane cs χ a b (Real.cos (Real.pi / p))) :
    χ.AWWord ∧ χ.order = p := by
  have hp3 := three_le_of_isPlane cs χ hP
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨h0, h1, h2⟩ := planeSeq_values q (by omega)
  have hC := add_mem_openChamber cs χ hP
  have hX := eq_longest_of_apply_neg cs hC (black_neg cs χ hP h0 h1 h2)
  have hY := eq_longest_of_apply_neg cs hC (white_neg cs χ hP h0 h1 h2)
  have hord := order_eq cs χ hP hX hY
  refine ⟨?_, hord⟩
  unfold Bicolouring.AWWord
  rw [hord]
  exact ⟨hX, hY⟩

end F9.Word
