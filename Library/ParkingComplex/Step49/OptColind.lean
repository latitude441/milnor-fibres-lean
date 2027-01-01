/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step49.Basic
public import Library.ParkingComplex.Step49.BaseApi
public import Library.ParkingComplex.Step49.C1Api

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Compatibility does not change when the two colours change places

HAND PROOF. Let `χ'` be the colouring `χ` with the two colours exchanged. Then the two colour products, and the two half rotations, change places. The
half rotations are involutions of the almost positive roots, so the rotation `R'` for `χ'` is the inverse of `R` (`R_Rflip`), and `R^k R'^k = 1`. The
set is finite and `R` is a bijection, so `R^N = 1` for some `N > 0` (`period`). So `R'^k = R^(Nk - k)`. If `R'^k` sends `a` to `-α_i` and the
coordinate of `R'^k b` at `i` is `0`, then the same holds for the power `Nk - k` of `R`. So compatibility for `χ'` implies compatibility for `χ`; the
other direction is the same with the two colourings exchanged.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F49

namespace OptColind

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Flipping the colouring swaps the class products. -/
private lemma prod_flip [Fintype B] {cs : CoxeterSystem M W} (χ χ' : Bicolouring cs)
    (hχ : ∀ i, χ'.colour i = !χ.colour i) (e : Bool) : χ'.prod e = χ.prod (!e) := by
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hχ]
  cases e <;> cases χ.colour i <;> simp

/-- `τ'_e = τ_{-e}`. -/
private lemma tauC_flip [Fintype B] {cs : CoxeterSystem M W} (χ χ' : Bicolouring cs)
    (hχ : ∀ i, χ'.colour i = !χ.colour i) (e : Bool) (a : B →₀ ℝ) :
    tauC χ' e a = tauC χ (!e) a := by
  unfold tauC
  rw [prod_flip χ χ' hχ e]
  have : (∃ i, χ'.colour i ≠ e ∧ a = -simpleRoot i) ↔ (∃ i, χ.colour i ≠ !e ∧ a = -simpleRoot i) := by
    refine exists_congr (fun i => and_congr_left (fun _ => ?_))
    rw [hχ]
    cases e <;> cases χ.colour i <;> simp
  by_cases h : ∃ i, χ'.colour i ≠ e ∧ a = -simpleRoot i
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

/-- `R` has a positive period on `Φ_{≥-1}`. -/
private lemma period [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∃ N, 0 < N ∧ ∀ x ∈ aPos cs, ∀ m, (Rphi χ)^[N * m] x = x := by
  have hb := (BaseApi.tau_aPos16 cs χ).2
  have hmaps : ∀ x : aPos cs, Rphi χ x ∈ aPos cs := fun x => hb.mapsTo x.2
  let f : aPos cs → aPos cs := fun x => ⟨Rphi χ x, hmaps x⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hb.injOn x.2 y.2 (congrArg Subtype.val hxy))
    · intro y
      obtain ⟨x, hx, hxy⟩ := hb.surjOn y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let σ : Equiv.Perm (aPos cs) := Equiv.ofBijective f hf
  have hσ : ∀ n : ℕ, ∀ x : aPos cs, ((σ ^ n) x : B →₀ ℝ) = (Rphi χ)^[n] x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply]
      rfl
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  have h1 : ∀ x ∈ aPos cs, (Rphi χ)^[orderOf σ] x = x := by
    intro x hx
    have := hσ (orderOf σ) ⟨x, hx⟩
    rw [pow_orderOf_eq_one] at this
    exact this.symm
  intro x hx m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, h1 x hx, ih]

/-- On `Φ_{≥-1}`: `R' R = id`. -/
private lemma R_Rflip [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ χ' : Bicolouring cs)
    (hχ : ∀ i, χ'.colour i = !χ.colour i) (a : B →₀ ℝ) (ha : a ∈ aPos cs) :
    Rphi χ (Rphi χ' a) = a := by
  have h1 := BaseApi.tau_eq16 cs χ
  have h2 := BaseApi.tau_eq16 cs χ'
  have h3 := (BaseApi.tau_aPos16 cs χ).1
  rw [(h2.2.1) a, (h1.2.1), tauC_flip χ χ' hχ true, tauC_flip χ χ' hχ false]
  simp only [Bool.not_true, Bool.not_false]
  rw [h1.2.2.2 false _ (h3 true a ha), h1.2.2.2 true a ha]

/-- iterate: `R^k R'^k = id` and stay in `Φ_{≥-1}`. -/
private lemma iter_flip [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ χ' : Bicolouring cs)
    (hχ : ∀ i, χ'.colour i = !χ.colour i) (k : ℕ) :
    ∀ a ∈ aPos cs, (Rphi χ')^[k] a ∈ aPos cs ∧ (Rphi χ)^[k] ((Rphi χ')^[k] a) = a := by
  have hb' := (BaseApi.tau_aPos16 cs χ').2
  induction k with
  | zero => intro a ha; exact ⟨ha, rfl⟩
  | succ k ih =>
    intro a ha
    obtain ⟨h1, h2⟩ := ih a ha
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact hb'.mapsTo h1
    · have e1 : (Rphi χ')^[k+1] a = Rphi χ' ((Rphi χ')^[k] a) := Function.iterate_succ_apply' _ _ _
      have e2 : ∀ y, (Rphi χ)^[k+1] y = (Rphi χ)^[k] (Rphi χ y) := fun y => Function.iterate_succ_apply _ _ _
      rw [e1, e2, R_Rflip cs χ χ' hχ _ h1]
      exact h2

/-- one direction of the swap. -/
private lemma compat_flip [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ χ' : Bicolouring cs)
    (hχ : ∀ i, χ'.colour i = !χ.colour i) (a : B →₀ ℝ) (ha : a ∈ aPos cs) (b : B →₀ ℝ) (hb : b ∈ aPos cs) :
    Compat χ' a b → Compat χ a b := by
  rintro ⟨k, i, h1, h2⟩
  obtain ⟨N, hN, hper⟩ := period cs χ
  have key : ∀ x ∈ aPos cs, (Rphi χ')^[k] x = (Rphi χ)^[N * k - k] x := by
    intro x hx
    obtain ⟨hm, hr⟩ := iter_flip cs χ χ' hχ k x hx
    have hle : k ≤ N * k := Nat.le_mul_of_pos_left k hN
    have := hper _ hm k
    have h5 : N * k = (N * k - k) + k := (Nat.sub_add_cancel hle).symm
    rw [h5, Function.iterate_add_apply, hr] at this
    exact this.symm
  exact ⟨N * k - k, i, by rw [← key a ha]; exact h1, by rw [← key b hb]; exact h2⟩

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem compat_swap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ χ' : Bicolouring cs)
    (hχ : ∀ i, χ'.colour i = !χ.colour i) :
    ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ' a b ↔ Compat χ a b := by
  intro a ha b hb
  refine ⟨compat_flip cs χ χ' hχ a ha b hb, ?_⟩
  refine compat_flip cs χ' χ (fun i => ?_) a ha b hb
  rw [hχ i]; simp

end Exports

end OptColind

end F49
