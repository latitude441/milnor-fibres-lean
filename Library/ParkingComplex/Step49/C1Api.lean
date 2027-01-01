/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step49.Basic
public import Library.ParkingComplex.Step49.BaseApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step26.Main
public import Library.ParkingComplex.Step32.Main

@[expose] public section

/-!
# Compatibility of almost positive roots does not depend on the choice of the rotation

HAND PROOF. Two almost positive roots `a`, `b` are compatible if some power `R^k` sends `a` to a negative simple root `-α_i` and `(R^k b)_i = 0`. (1)
Each orbit of `R` meets the negative simple roots (`exists_iterate_neg`). If not, all the iterates of `a` are positive roots, and `R` acts on them as
the linear map `c`. The set is finite, so two iterates agree; then the sum of the iterates over one cycle is fixed by `c`, so it is `0`; but it is a
sum of positive roots, and some coordinate is positive (`no_cycle`). (2) The compatibility degree `D(a, b)` of an earlier file is symmetric, does not
change under the two half rotations, so not under `R`, and `D(-α_i, b) = max(b_i, 0)`. (3) So `a`, `b` are compatible exactly when `D(a, b) = 0` and
`a ≠ b` (`compat_iff_fzDC`): move `a` to `-α_i` with a power of `R`; an almost positive root with coordinate `≤ 0` at `i` that is not `-α_i` has
coordinate `0` there. (4) So compatibility is symmetric, and any power of `R` that sends `a` to a negative simple root may be used for the test
(`compat_c1`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F49

namespace C1Api

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `R` acts as the linear `c = σ(c_b c_w)` on a vector that is neither a white simple root nor a black
negative simple root (the third branch of `Rphi`). -/
theorem rphi_eq_c [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (x : B →₀ ℝ)
    (h1 : ¬ ∃ i, χ.colour i = false ∧ x = simpleRoot i)
    (h2 : ¬ ∃ i, χ.colour i = true ∧ x = -simpleRoot i) :
    Rphi χ x = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x := by
  rw [Rphi, ite_eq_right h1, ite_eq_right h2]

/-- `R α_w = -α_w` for a white node `w` (the first branch of `Rphi`). -/
theorem rphi_white [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B)
    (hi : χ.colour i = false) : Rphi χ (simpleRoot i) = -simpleRoot i := by
  have h : ∃ j, χ.colour j = false ∧ simpleRoot i = simpleRoot j := ⟨i, hi, rfl⟩
  rw [Rphi, ite_eq_left h]

/-- `(-α_j)_i = 0` for `j ≠ i`. -/
theorem neg_simpleRoot_ne {i j : B} (h : j ≠ i) : (-simpleRoot j : B →₀ ℝ) i = 0 := by
  classical
  rw [Finsupp.neg_apply, simpleRoot, Finsupp.single_apply, ite_eq_right h, neg_zero]

/-- The `R`-iterates of a point of `Φ_{≥-1}` stay in `Φ_{≥-1}` (`R` maps `Φ_{≥-1}` into itself: `tau_aPos16`). -/
theorem iterate_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (k : ℕ) : (Rphi χ)^[k] a ∈ aPos cs :=
  (BaseApi.tau_aPos16 cs χ).2.mapsTo.iterate k ha

/-- `R^k` is injective on `Φ_{≥-1}` (`R` is a bijection of `Φ_{≥-1}`: `tau_aPos16`). -/
theorem iterate_injOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    Set.InjOn (Rphi χ)^[k] (aPos cs : Set (B →₀ ℝ)) :=
  (BaseApi.tau_aPos16 cs χ).2.injOn.iterate (BaseApi.tau_aPos16 cs χ).2.mapsTo k

theorem fzDC_rphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    F26.fzDC (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) (Rphi χ a) (Rphi χ b) =
      F26.fzDC (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) a b := by
  have hinv : ∀ e, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs,
      F26.fzDC (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) (tauC χ e a) (tauC χ e b) =
        F26.fzDC (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) a b :=
    (F26.hfz_fzDC cs (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs)).2.2
  have hτ := (BaseApi.tau_aPos16 cs χ).1
  rw [(BaseApi.tau_eq16 cs χ).2.1 a, (BaseApi.tau_eq16 cs χ).2.1 b,
    hinv true _ (hτ false a ha) _ (hτ false b hb), hinv false a ha b hb]

/-- The invariance iterated: `D(R^k a, R^k b) = D(a, b)` on `Φ_{≥-1}`. -/
theorem fzDC_iterate [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (k : ℕ) :
    F26.fzDC (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) ((Rphi χ)^[k] a) ((Rphi χ)^[k] b) =
      F26.fzDC (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      fzDC_rphi cs χ (iterate_mem cs χ ha k) (iterate_mem cs χ hb k), ih]

theorem fzDC_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    {β : B →₀ ℝ} (hβ : β ∈ aPos cs) :
    F26.fzDC (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) (-simpleRoot i) β = max (β i) 0 :=
  (F26.hfz_fzDC cs (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs)).1 i β hβ

theorem fzDC_symm [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    F26.fzDC (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) a b =
      F26.fzDC (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) b a :=
  (F26.hfz_fzDC cs (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs)).2.1 a ha b hb

/-- On `Φ_{≥-1}`: a vector with `β_i ≤ 0` other than `-α_i` has `β_i = 0` (a positive root has `β_i ≥ 0`; a
`-α_j` with `j ≠ i` has `β_i = 0`). -/
theorem coord_eq_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B)
    {β : B →₀ ℝ} (hβ : β ∈ aPos cs) (hle : β i ≤ 0) (hne : β ≠ -simpleRoot i) : β i = 0 := by
  rcases (F16.mem_aPos cs β).1 hβ with hp | ⟨j, rfl⟩
  · exact le_antisymm hle (hp.2 i)
  · have hji : j ≠ i := by
      rintro rfl
      exact hne rfl
    exact neg_simpleRoot_ne hji

/-- If no `R`-iterate of `a ∈ Φ_{≥-1}` is a negative simple root, every iterate is a positive root. -/
theorem iterate_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (hno : ∀ (k : ℕ) (i : B), (Rphi χ)^[k] a ≠ -simpleRoot i)
    (k : ℕ) : (Rphi χ)^[k] a ∈ positiveRoots cs := by
  rcases (F16.mem_aPos cs _).1 (iterate_mem cs χ ha k) with h | ⟨i, hi⟩
  · exact h
  · exact absurd hi (hno k i)

/-- ... and then `R` acts on the orbit as the linear `c` (no iterate is a white simple root, since
`R α_w = -α_w` would be the next iterate; none is a black negative simple root). -/
theorem iterate_succ_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (hno : ∀ (k : ℕ) (i : B), (Rphi χ)^[k] a ≠ -simpleRoot i) (k : ℕ) :
    (Rphi χ)^[k + 1] a =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) ((Rphi χ)^[k] a) := by
  rw [Function.iterate_succ_apply']
  apply rphi_eq_c
  · rintro ⟨j, hj, hx⟩
    apply hno (k + 1) j
    rw [Function.iterate_succ_apply', hx, rphi_white χ j hj]
  · rintro ⟨j, -, hx⟩
    exact hno k j hx

/-- A telescoping sum: if a linear `c` moves `f m` to `f (m + 1)` and `f n = f 0`, then `c` fixes
`∑_{m < n} f m`. -/
theorem sum_fixed (c : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (f : ℕ → B →₀ ℝ) (n : ℕ)
    (hcf : ∀ m, c (f m) = f (m + 1)) (hfn : f n = f 0) :
    c (∑ m ∈ Finset.range n, f m) = ∑ m ∈ Finset.range n, f m := by
  rw [map_sum]
  simp only [hcf]
  have h1 := Finset.sum_range_succ' f n
  have h2 := Finset.sum_range_succ f n
  rw [hfn] at h2
  exact add_right_cancel (h1.symm.trans h2)

theorem no_cycle [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (hno : ∀ (k : ℕ) (i : B), (Rphi χ)^[k] a ≠ -simpleRoot i)
    {p q : ℕ} (hpq : p < q) (heq : (Rphi χ)^[p] a = (Rphi χ)^[q] a) : False := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + p := ⟨q - p, by omega⟩
  have hn : 0 < n := by omega
  have hcf : ∀ m, F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      ((Rphi χ)^[m + p] a) = (Rphi χ)^[(m + 1) + p] a := by
    intro m
    rw [show m + 1 + p = (m + p) + 1 by omega]
    exact (iterate_succ_eq cs χ hno (m + p)).symm
  have hfn : (Rphi χ)^[n + p] a = (Rphi χ)^[0 + p] a := by
    rw [zero_add, ← heq]
  have hcs := sum_fixed (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false))
    (fun m => (Rphi χ)^[m + p] a) n hcf hfn
  have hs0 : (∑ m ∈ Finset.range n, (Rphi χ)^[m + p] a) = 0 := F16.Glue.lemma0_fix cs χ _ hcs
  have hb : (Rphi χ)^[0 + p] a ∈ positiveRoots cs := iterate_pos cs χ ha hno (0 + p)
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 (F16.Glue.root_ne_zero cs hb.1)
  have hj0 : ((Rphi χ)^[0 + p] a) j ≠ 0 := by simpa using hj
  have hpos : 0 < ((Rphi χ)^[0 + p] a) j := lt_of_le_of_ne (hb.2 j) (Ne.symm hj0)
  have hsj : 0 < (∑ m ∈ Finset.range n, (Rphi χ)^[m + p] a) j := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_pos' (fun m _ => (iterate_pos cs χ ha hno (m + p)).2 j)
      ⟨0, Finset.mem_range.2 hn, hpos⟩
  rw [hs0] at hsj
  simp at hsj

/-- Every `R`-orbit of `Φ_{≥-1}` meets `-Π` (the pigeonhole on the finite `Φ_{≥-1}` and `no_cycle`). -/
theorem exists_iterate_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : ∃ (k : ℕ) (i : B), (Rphi χ)^[k] a = -simpleRoot i := by
  by_contra hcon
  have hno : ∀ (k : ℕ) (i : B), (Rphi χ)^[k] a ≠ -simpleRoot i := fun k i h => hcon ⟨k, i, h⟩
  obtain ⟨p, q, hpq, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨(Rphi χ)^[k] a, iterate_mem cs χ ha k⟩ : {x // x ∈ aPos cs}))
  have he' : (Rphi χ)^[p] a = (Rphi χ)^[q] a := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hpq with h | h
  · exact no_cycle cs χ ha hno h he'
  · exact no_cycle cs χ ha hno h he'.symm

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem iterate_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, ∃ (k : ℕ) (i : B), (Rphi χ)^[k] a = -simpleRoot i := by
  intro a ha
  exact exists_iterate_neg cs χ ha

theorem compat_irrefl [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    ¬ Compat χ a a := by
  rintro ⟨k, i, h1, h2⟩
  rw [h1] at h2
  simp [simpleRoot] at h2

theorem compat_iff_fzDC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (χ26 : F26.Bicolouring cs) (hχ : χ26.colour = χ.colour) :
    ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ a b ↔ (F26.fzDC χ26 a b = 0 ∧ a ≠ b) := by
  obtain rfl : χ26 = (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) := by
    cases χ26 with
    | mk c hc =>
      change c = χ.colour at hχ
      subst hχ
      rfl
  intro a ha b hb
  constructor
  · rintro ⟨k, i, hk, hki⟩
    refine ⟨?_, ?_⟩
    · rw [← fzDC_iterate cs χ ha hb k, hk, fzDC_neg cs χ i (iterate_mem cs χ hb k), hki, max_self]
    · intro hab
      subst hab
      exact compat_irrefl χ _ ⟨k, i, hk, hki⟩
  · rintro ⟨h0, hne⟩
    obtain ⟨k, i, hk⟩ := iterate_neg cs χ a ha
    refine ⟨k, i, hk, ?_⟩
    have h1 := fzDC_iterate cs χ ha hb k
    rw [hk, fzDC_neg cs χ i (iterate_mem cs χ hb k), h0] at h1
    have hle : ((Rphi χ)^[k] b) i ≤ 0 := by
      have := le_max_left (((Rphi χ)^[k] b) i) 0
      linarith
    refine coord_eq_zero cs i (iterate_mem cs χ hb k) hle ?_
    intro hbk
    exact hne (iterate_injOn cs χ k ha hb (hk.trans hbk.symm))

theorem compat_neg_simple [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) :
    ∀ b ∈ aPos cs, Compat χ (-simpleRoot i) b ↔ b i = 0 := by
  intro b hb
  have hneg : (-simpleRoot i : B →₀ ℝ) ∈ aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)
  constructor
  · intro hC
    obtain ⟨h0, hne⟩ := (compat_iff_fzDC cs χ ⟨χ.colour, χ.comm⟩ rfl _ hneg b hb).1 hC
    rw [fzDC_neg cs χ i hb] at h0
    have hle : b i ≤ 0 := by
      have := le_max_left (b i) 0
      linarith
    exact coord_eq_zero cs i hb hle (Ne.symm hne)
  · intro h
    exact ⟨0, i, rfl, h⟩

theorem compat_c1 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ a b ↔ Compat χ b a) ∧
      ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, ∀ (k : ℕ) (i : B),
        (Rphi χ)^[k] a = -simpleRoot i → (Compat χ a b ↔ ((Rphi χ)^[k] b) i = 0) := by
  have hC := compat_iff_fzDC cs χ ⟨χ.colour, χ.comm⟩ rfl
  refine ⟨fun a ha b hb => ?_, fun a ha b hb k i hk => ?_⟩
  · rw [hC a ha b hb, hC b hb a ha, fzDC_symm cs χ ha hb]
    exact and_congr_right fun _ => ne_comm
  · rw [hC a ha b hb, ← fzDC_iterate cs χ ha hb k, ← (iterate_injOn cs χ k).ne_iff ha hb,
      ← hC _ (iterate_mem cs χ ha k) _ (iterate_mem cs χ hb k), hk]
    exact compat_neg_simple cs χ i _ (iterate_mem cs χ hb k)

end Exports

end C1Api

end F49
