/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step20.Basic
public import Library.ParkingComplex.Step20.Glue
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step8.Inv

@[expose] public section

/-!
# The maps `τ_e` on the almost positive roots, and compatibility

HAND PROOF. `τ_e` fixes `-α_i` for `i` of the other colour and is the class product `c_e` elsewhere.
The class product changes only the coordinates of colour `e` and sends `α_i` to `-α_i` for `i` of
colour `e`. A positive root that is not a simple root of colour `e` goes to a positive root: if it
has a positive coordinate of the other colour, this coordinate does not change; if not, its support
has no edge, so it is a simple root (this is a hypothesis of the statements). So `τ_e` is an
involution of the almost positive roots, and `S = τ_+` and `R = τ_+ τ_-` are bijections (`tau_eq`,
`tau_aPos`). As `τ_e` is an involution, each step of a walk can be reversed (`qWalk_back`).

`ifr22_of`: let `D` be a function on pairs of almost positive roots with `D(-α_i, b) = max(b_i, 0)`
that is symmetric and invariant under `τ_+` and `τ_-`, and let some power `R^k` send each root to a
negative simple root. For `a ≠ b` with `R^k a = -α_i` the value `D(a, b)` is `max((R^k b)_i, 0)`. As
`R^k b ≠ -α_i`, the coordinate is `≥ 0`, so `D(a, b) = 0` exactly when it is `0`, that is, when `a`
and `b` are compatible. So compatibility is symmetric and invariant under `R` and `τ_e`; `-α_i` is
compatible with a positive root `b` exactly when `b_i = 0`, and with each other negative simple
root; and no root is compatible with itself.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F20

namespace TauApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

namespace TauInt

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem b_ne_true {b : Bool} (h : b = false) : b ≠ true := by
  rw [h]
  decide

theorem b_ne_false {b : Bool} (h : b = true) : b ≠ false := by
  rw [h]
  decide

theorem b_eq_false {b : Bool} (h : b ≠ true) : b = false := by
  revert h
  cases b <;> decide

theorem b_eq_true {b : Bool} (h : b ≠ false) : b = true := by
  revert h
  cases b <;> decide

theorem simpleRoot_apply_of_ne {i j : B} (h : j ≠ i) : simpleRoot i j = 0 :=
  Finsupp.single_eq_of_ne h

theorem neg_simpleRoot_apply_self (i : B) : (-simpleRoot i) i = -1 := by
  rw [Finsupp.neg_apply, Glue.simpleRoot_apply_self]

theorem neg_simpleRoot_apply_of_ne {i j : B} (h : j ≠ i) : (-simpleRoot i) j = 0 := by
  rw [Finsupp.neg_apply, simpleRoot_apply_of_ne h, neg_zero]

theorem not_isNonneg_neg_simpleRoot (i : B) : ¬ IsNonneg (-simpleRoot i) := by
  intro h
  have h1 := h i
  rw [neg_simpleRoot_apply_self] at h1
  norm_num at h1

theorem ne_neg_simpleRoot_of_nonneg {a : B →₀ ℝ} (ha : IsNonneg a) (i : B) : a ≠ -simpleRoot i := by
  rintro rfl
  exact not_isNonneg_neg_simpleRoot i ha

theorem neg_simpleRoot_inj {i j : B} (h : -simpleRoot i = -simpleRoot j) : i = j := by
  by_contra hij
  have h1 : (-simpleRoot i) i = (-simpleRoot j) i := by rw [h]
  rw [neg_simpleRoot_apply_self, neg_simpleRoot_apply_of_ne hij] at h1
  norm_num at h1

theorem simpleRoot_nonneg (i : B) : IsNonneg (simpleRoot i) := by
  intro j
  by_cases h : j = i
  · subst h
    rw [Glue.simpleRoot_apply_self]
    norm_num
  · rw [simpleRoot_apply_of_ne h]

theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  ⟨Glue.simpleRoot_mem_roots cs i, simpleRoot_nonneg i⟩

theorem neg_simpleRoot_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    -simpleRoot i ∈ aPos cs :=
  (Glue.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)

theorem mem_aPos_of_positiveRoots [Fintype B] [Finite W] (cs : CoxeterSystem M W) {a : B →₀ ℝ}
    (ha : a ∈ positiveRoots cs) : a ∈ aPos cs :=
  (Glue.mem_aPos cs _).2 (Or.inl ha)

/-- (T1) `σ(c_e)` fixes the coordinates of the other colour. -/
theorem prod_apply_of_colour_ne [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (v : B →₀ ℝ) {j : B} (hj : χ.colour j ≠ e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v j = v j := by
  rw [Glue.prod_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero, sub_zero]
  intro i hi
  have hie : χ.colour i = e := (Finset.mem_filter.mp hi).2
  have hji : j ≠ i := by
    rintro rfl
    exact hj hie
  rw [Finsupp.smul_apply, simpleRoot_apply_of_ne hji, smul_zero]

theorem prod_simpleRoot_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool} {t : B}
    (ht : χ.colour t = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot t) = -simpleRoot t := by
  subst ht
  rw [Glue.prod_apply, Finset.sum_eq_single t]
  · rw [Glue.geometricForm_simpleRoot_self]
    module
  · intro i hi hit
    rw [Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hit (Finset.mem_filter.mp hi).2, mul_zero,
      zero_smul]
  · intro ht
    exact (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩)).elim

theorem prod_neg_simpleRoot_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool}
    {t : B} (ht : χ.colour t = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (-simpleRoot t) = simpleRoot t := by
  rw [map_neg, prod_simpleRoot_self cs χ ht, neg_neg]

/-- A class product is an involution on `V` (idiom I9). -/
theorem prod_prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e)
      (CoxeterSystem.geometricRepresentation cs (χ.prod e) v) = v := by
  rw [← Glue.geometricRepresentation_mul_apply, Glue.prod_mul_self, Glue.geometricRepresentation_one_apply]

theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) {β : B →₀ ℝ}
    (hβ : β ∈ positiveRoots cs) (hne : β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ positiveRoots cs ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple i) β ≠ simpleRoot i :=
  F8.Inv.simple_apply_mem_positiveRoots cs
    ⟨F8.nonneg_of_length_lt cs, F8.nonpos_of_length_gt cs, F8.root_nonneg_or_nonpos cs⟩ i hβ hne

theorem simple_apply_simple_apply (cs : CoxeterSystem M W) (a : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple a)
      (CoxeterSystem.geometricRepresentation cs (cs.simple a) v) = v := by
  rw [← Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
    Glue.geometricRepresentation_one_apply]

theorem simple_apply_simpleRoot_of_orth (cs : CoxeterSystem M W) {a i : B}
    (h : CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot i) = 0) :
    CoxeterSystem.geometricRepresentation cs (cs.simple a) (simpleRoot i) = simpleRoot i := by
  rw [Glue.geometricRepresentation_simple_apply, h, mul_zero, zero_smul, sub_zero]

theorem wordProd_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (l : List B) (hl : ∀ a ∈ l, χ.colour a = e) (β : B →₀ ℝ) (hβ : β ∈ positiveRoots cs)
    (hne : ∀ i, χ.colour i = e → β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd l) β ∈ positiveRoots cs ∧
      ∀ i, χ.colour i = e → CoxeterSystem.geometricRepresentation cs (cs.wordProd l) β ≠ simpleRoot i := by
  induction l with
  | nil =>
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
    exact ⟨hβ, hne⟩
  | cons a l ih =>
    have ha : χ.colour a = e := hl a (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨hδ, hδne⟩ := ih (fun x hx => hl x (List.mem_cons.2 (Or.inr hx)))
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply]
    obtain ⟨h1, h2⟩ := simple_apply_mem_positiveRoots cs a hδ (hδne a ha)
    refine ⟨h1, fun i hi heq => ?_⟩
    by_cases hia : i = a
    · subst hia
      exact h2 heq
    · apply hδne i hi
      have h3 : CoxeterSystem.geometricRepresentation cs (cs.simple a)
          (CoxeterSystem.geometricRepresentation cs (cs.simple a)
            (CoxeterSystem.geometricRepresentation cs (cs.wordProd l) β)) =
          CoxeterSystem.geometricRepresentation cs (cs.simple a) (simpleRoot i) := by
        rw [heq]
      rw [simple_apply_simple_apply, simple_apply_simpleRoot_of_orth cs
        (Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hia) (ha.trans hi.symm))] at h3
      exact h3

theorem prod_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (β : B →₀ ℝ) (hβ : β ∈ positiveRoots cs) (hne : ∀ i, χ.colour i = e → β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) β ∈ positiveRoots cs := by
  rw [← Glue.wordProd_classList cs χ e]
  refine (wordProd_mem_positiveRoots cs χ e (classList χ e) (fun a ha => ?_) β hβ hne).1
  unfold classList at ha
  rw [Finset.mem_toList, Finset.mem_filter] at ha
  exact ha.2

theorem tauC_of_not [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {e : Bool}
    {a : B →₀ ℝ} (h : ¬ ∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i) :
    tauC χ e a = CoxeterSystem.geometricRepresentation cs (χ.prod e) a := by
  unfold tauC
  rw [ite_eq_right h]

theorem tauC_of_nonneg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (a : B →₀ ℝ) (ha : IsNonneg a) :
    tauC χ e a = CoxeterSystem.geometricRepresentation cs (χ.prod e) a := by
  apply tauC_of_not χ
  rintro ⟨i, -, rfl⟩
  exact not_isNonneg_neg_simpleRoot i ha

theorem tauC_neg_simpleRoot_of_ne [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {e : Bool}
    {i : B} (hi : χ.colour i ≠ e) : tauC χ e (-simpleRoot i) = -simpleRoot i := by
  unfold tauC
  rw [ite_eq_left ⟨i, hi, rfl⟩]

theorem tauC_neg_simpleRoot_self [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {e : Bool}
    {i : B} (hi : χ.colour i = e) : tauC χ e (-simpleRoot i) = simpleRoot i := by
  rw [tauC_of_not χ, prod_neg_simpleRoot_self cs χ hi]
  rintro ⟨j, hj, hij⟩
  have hij' := neg_simpleRoot_inj hij
  subst hij'
  exact hj hi

/-- (T5) `τ_e` maps `Φ_{≥-1}` into itself (no hypothesis). -/
theorem tauC_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : tauC χ e a ∈ aPos cs := by
  rcases (Glue.mem_aPos cs a).1 ha with hpos | ⟨i, rfl⟩
  · rw [tauC_of_nonneg cs χ e a hpos.2]
    by_cases hs : ∃ i, χ.colour i = e ∧ a = simpleRoot i
    · obtain ⟨i, hi, rfl⟩ := hs
      rw [prod_simpleRoot_self cs χ hi]
      exact neg_simpleRoot_mem_aPos cs i
    · refine mem_aPos_of_positiveRoots cs (prod_mem_positiveRoots cs χ e a hpos ?_)
      intro i hi hai
      exact hs ⟨i, hi, hai⟩
  · by_cases hi : χ.colour i = e
    · rw [tauC_neg_simpleRoot_self χ hi]
      exact mem_aPos_of_positiveRoots cs (simpleRoot_mem_positiveRoots cs i)
    · rw [tauC_neg_simpleRoot_of_ne χ hi]
      exact ha

/-- (T6) `τ_e` is an involution on `Φ_{≥-1}`. -/
theorem tauC_tauC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : tauC χ e (tauC χ e a) = a := by
  rcases (Glue.mem_aPos cs a).1 ha with hpos | ⟨i, rfl⟩
  · rw [tauC_of_nonneg cs χ e a hpos.2, tauC_of_not χ, prod_prod_apply]
    rintro ⟨j, hj, hj'⟩
    have h1 := prod_apply_of_colour_ne cs χ e a hj
    rw [hj', neg_simpleRoot_apply_self] at h1
    have h2 := hpos.2 j
    linarith
  · by_cases hi : χ.colour i = e
    · rw [tauC_neg_simpleRoot_self χ hi, tauC_of_nonneg cs χ e _ (simpleRoot_nonneg i),
        prod_simpleRoot_self cs χ hi]
    · rw [tauC_neg_simpleRoot_of_ne χ hi, tauC_neg_simpleRoot_of_ne χ hi]

theorem Sphi_eq_tauC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Sphi χ a = tauC χ true a := by
  unfold Sphi
  by_cases h1 : ∃ i, χ.colour i = false ∧ a = -simpleRoot i
  · rw [ite_eq_left h1]
    obtain ⟨i, hi, rfl⟩ := h1
    rw [tauC_neg_simpleRoot_of_ne χ (b_ne_true hi)]
  · rw [ite_eq_right h1]
    have h1' : ¬ ∃ i, χ.colour i ≠ true ∧ a = -simpleRoot i := by
      rintro ⟨i, hi, hai⟩
      exact h1 ⟨i, b_eq_false hi, hai⟩
    rw [tauC_of_not χ h1']
    by_cases h2 : ∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)
    · rw [ite_eq_left h2]
      obtain ⟨i, hi, rfl | rfl⟩ := h2
      · rw [prod_simpleRoot_self cs χ hi]
      · rw [prod_neg_simpleRoot_self cs χ hi, neg_neg]
    · rw [ite_eq_right h2]

theorem Rphi_eq_tauC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Rphi χ a = tauC χ true (tauC χ false a) := by
  unfold Rphi
  by_cases h1 : ∃ i, χ.colour i = false ∧ a = simpleRoot i
  · rw [ite_eq_left h1]
    obtain ⟨i, hi, rfl⟩ := h1
    rw [tauC_of_nonneg cs χ false _ (simpleRoot_nonneg i), prod_simpleRoot_self cs χ hi,
      tauC_neg_simpleRoot_of_ne χ (b_ne_true hi)]
  · rw [ite_eq_right h1]
    by_cases h2 : ∃ i, χ.colour i = true ∧ a = -simpleRoot i
    · rw [ite_eq_left h2]
      obtain ⟨i, hi, rfl⟩ := h2
      rw [tauC_neg_simpleRoot_of_ne χ (b_ne_false hi), tauC_neg_simpleRoot_self χ hi, neg_neg]
    · rw [ite_eq_right h2]
      have hw : ¬ ∃ i, χ.colour i ≠ false ∧ a = -simpleRoot i := by
        rintro ⟨i, hi, hai⟩
        exact h2 ⟨i, b_eq_true hi, hai⟩
      have hb : ¬ ∃ i, χ.colour i ≠ true ∧
          CoxeterSystem.geometricRepresentation cs (χ.prod false) a = -simpleRoot i := by
        rintro ⟨i, hi, hai⟩
        apply h1
        refine ⟨i, b_eq_false hi, ?_⟩
        have h3 : CoxeterSystem.geometricRepresentation cs (χ.prod false)
            (CoxeterSystem.geometricRepresentation cs (χ.prod false) a) =
            CoxeterSystem.geometricRepresentation cs (χ.prod false) (-simpleRoot i) := by
          rw [hai]
        rwa [prod_prod_apply, prod_neg_simpleRoot_self cs χ (b_eq_false hi)] at h3
      rw [tauC_of_not χ hw, tauC_of_not χ hb, Glue.geometricRepresentation_mul_apply]

theorem Rphi_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Rphi χ a ∈ aPos cs := by
  rw [Rphi_eq_tauC]
  exact tauC_mem_aPos cs χ true (tauC_mem_aPos cs χ false ha)

theorem tauC_bijOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    Set.BijOn (tauC χ e) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) :=
  Set.InvOn.bijOn
    ⟨fun _ ha => tauC_tauC cs χ e (Finset.mem_coe.1 ha), fun _ ha => tauC_tauC cs χ e (Finset.mem_coe.1 ha)⟩
    (fun _ ha => Finset.mem_coe.2 (tauC_mem_aPos cs χ e (Finset.mem_coe.1 ha)))
    (fun _ ha => Finset.mem_coe.2 (tauC_mem_aPos cs χ e (Finset.mem_coe.1 ha)))

theorem Rphi_bijOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  have h : Rphi χ = tauC χ true ∘ tauC χ false := funext fun a => Rphi_eq_tauC χ a
  rw [h]
  exact (tauC_bijOn cs χ true).comp (tauC_bijOn cs χ false)

theorem qWalk_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ t k, qWalk χ t k ∈ aPos cs := by
  intro t k
  induction k with
  | zero => exact neg_simpleRoot_mem_aPos cs t
  | succ k ih => exact tauC_mem_aPos cs χ _ ih

end Internal

end TauInt

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tau_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a, Sphi χ a = tauC χ true a) ∧
      (∀ a, Rphi χ a = tauC χ true (tauC χ false a)) ∧
      (∀ a ∈ aPos cs, Sphi χ (Rphi χ a) = tauC χ false a) ∧
      ∀ e, ∀ a ∈ aPos cs, tauC χ e (tauC χ e a) = a := by
  refine ⟨fun a => TauInt.Sphi_eq_tauC χ a, fun a => TauInt.Rphi_eq_tauC χ a, fun a ha => ?_,
    fun e a ha => TauInt.tauC_tauC cs χ e ha⟩
  rw [TauInt.Sphi_eq_tauC, TauInt.Rphi_eq_tauC,
    TauInt.tauC_tauC cs χ true (TauInt.tauC_mem_aPos cs χ false ha)]

theorem tau_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact ⟨fun e a ha => TauInt.tauC_mem_aPos cs χ e ha, TauInt.Rphi_bijOn cs χ⟩

theorem tauC_of_nonneg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (a : B →₀ ℝ) (ha : IsNonneg a) :
    tauC χ e a = CoxeterSystem.geometricRepresentation cs (χ.prod e) a := by
  exact TauInt.tauC_of_nonneg cs χ e a ha

theorem prod_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (β : B →₀ ℝ) (hβ : β ∈ positiveRoots cs) (hne : ∀ i, χ.colour i = e → β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) β ∈ positiveRoots cs := by
  exact TauInt.prod_mem_positiveRoots cs χ e β hβ hne

theorem qWalk_one [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    qWalk χ t 1 = simpleRoot t := by
  show tauC χ (if 0 % 2 = 0 then χ.colour t else !χ.colour t) (-simpleRoot t) = simpleRoot t
  rw [ite_eq_left (Nat.zero_mod 2)]
  exact TauInt.tauC_neg_simpleRoot_self χ rfl

theorem qWalk_back [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    ∀ t k, tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t (k + 1)) = qWalk χ t k := by
  intro t k
  exact TauInt.tauC_tauC cs χ _ (TauInt.qWalk_mem_aPos cs χ t k)

theorem ifr22_of [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (hE : ∀ a ∈ aPos cs, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i)
    (D : (B →₀ ℝ) → (B →₀ ℝ) → ℝ)
    (hFZ : (∀ i, ∀ β ∈ aPos cs, D (-simpleRoot i) β = max (β i) 0) ∧
      (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, D a b = D b a) ∧
      (∀ e, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, D (tauC χ e a) (tauC χ e b) = D a b)) :
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b →
      (Compat χ a b ↔ Compat χ b a) ∧ (Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b) ∧
        (∀ e, Compat χ (tauC χ e a) (tauC χ e b) ↔ Compat χ a b) ∧ (Compat χ a b ↔ D a b = 0)) ∧
      (∀ i, ∀ β ∈ positiveRoots cs, Compat χ (-simpleRoot i) β ↔ β i = 0) ∧
      (∀ i j, i ≠ j → Compat χ (-simpleRoot i) (-simpleRoot j)) ∧
      ∀ a, ¬ Compat χ a a := by
  have hbij := TauInt.Rphi_bijOn cs χ
  have hmapsk : ∀ k, ∀ a ∈ aPos cs, (Rphi χ)^[k] a ∈ aPos cs := fun k a ha =>
    Finset.mem_coe.1 (hbij.mapsTo.iterate k (Finset.mem_coe.2 ha))
  have hinjk : ∀ k, Set.InjOn (Rphi χ)^[k] (aPos cs : Set (B →₀ ℝ)) := fun k => (hbij.iterate k).injOn
  have hDR : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, D (Rphi χ a) (Rphi χ b) = D a b := by
    intro a ha b hb
    rw [TauInt.Rphi_eq_tauC χ a, TauInt.Rphi_eq_tauC χ b,
      hFZ.2.2 true _ (TauInt.tauC_mem_aPos cs χ false ha) _ (TauInt.tauC_mem_aPos cs χ false hb),
      hFZ.2.2 false a ha b hb]
  have hDRk : ∀ k, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, D ((Rphi χ)^[k] a) ((Rphi χ)^[k] b) = D a b := by
    intro k
    induction k with
    | zero =>
      intro a _ b _
      rfl
    | succ k ih =>
      intro a ha b hb
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hDR _ (hmapsk k a ha) _ (hmapsk k b hb), ih a ha b hb]
  have key : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b → (Compat χ a b ↔ D a b = 0) := by
    intro a ha b hb hab
    constructor
    · rintro ⟨k, i, hk, hki⟩
      rw [← hDRk k a ha b hb, hk, hFZ.1 i _ (hmapsk k b hb), hki, max_self]
    · intro hD
      obtain ⟨k, i, hk⟩ := hE a ha
      refine ⟨k, i, hk, ?_⟩
      have h1 : D ((Rphi χ)^[k] a) ((Rphi χ)^[k] b) = 0 := by
        rw [hDRk k a ha b hb, hD]
      rw [hk, hFZ.1 i _ (hmapsk k b hb)] at h1
      have hle : ((Rphi χ)^[k] b) i ≤ 0 := by
        have h2 := le_max_left (((Rphi χ)^[k] b) i) 0
        linarith
      rcases (Glue.mem_aPos cs _).1 (hmapsk k b hb) with hpos | ⟨j, hj⟩
      · exact le_antisymm hle (hpos.2 i)
      · have hij : i ≠ j := by
          rintro rfl
          exact hab (hinjk k (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) (hk.trans hj.symm))
        rw [hj]
        exact TauInt.neg_simpleRoot_apply_of_ne hij
  refine ⟨fun a ha b hb hab => ⟨?_, ?_, ?_, key a ha b hb hab⟩, ?_, ?_, ?_⟩
  ·
    rw [key a ha b hb hab, key b hb a ha (Ne.symm hab), hFZ.2.1 a ha b hb]
  ·
    have hRa : Rphi χ a ∈ aPos cs := TauInt.Rphi_mem_aPos cs χ ha
    have hRb : Rphi χ b ∈ aPos cs := TauInt.Rphi_mem_aPos cs χ hb
    have hRab : Rphi χ a ≠ Rphi χ b := fun h =>
      hab (hbij.injOn (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) h)
    rw [key _ hRa _ hRb hRab, key a ha b hb hab, hDR a ha b hb]
  ·
    intro e
    have hta := TauInt.tauC_mem_aPos cs χ e ha
    have htb := TauInt.tauC_mem_aPos cs χ e hb
    have htab : tauC χ e a ≠ tauC χ e b := by
      intro h
      apply hab
      have h2 := congrArg (tauC χ e) h
      rwa [TauInt.tauC_tauC cs χ e ha, TauInt.tauC_tauC cs χ e hb] at h2
    rw [key _ hta _ htb htab, key a ha b hb hab, hFZ.2.2 e a ha b hb]
  ·
    intro i β hβ
    have hneg := TauInt.neg_simpleRoot_mem_aPos cs i
    have hβa := TauInt.mem_aPos_of_positiveRoots cs hβ
    have hne : -simpleRoot i ≠ β := fun h => TauInt.ne_neg_simpleRoot_of_nonneg hβ.2 i h.symm
    rw [key _ hneg _ hβa hne, hFZ.1 i β hβa, max_eq_left (hβ.2 i)]
  ·
    intro i j hij
    exact ⟨0, i, rfl, TauInt.neg_simpleRoot_apply_of_ne hij⟩
  ·
    rintro a ⟨k, i, hk, hki⟩
    rw [hk, TauInt.neg_simpleRoot_apply_self] at hki
    norm_num at hki

end Exports

end TauApi

end F20
