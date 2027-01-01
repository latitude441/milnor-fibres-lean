/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic

@[expose] public section

/-!
# A facet of a subword complex has a neighbour across each ridge

HAND PROOF. `ridge_delta`: let `W` be finite, let `T` be a word and suppose that `T` without its letter at place `i` is a reduced word of the longest
element `w₀`. Then there is a place `j ≠ i` such that `T` without the letter at `j` is also a reduced word of `w₀`.
Write `T = A s C` with `s` at place `i`, and let `u`, `v` be the products of `A`, `C`, so `u v = w₀`. If `s` is a right descent of `u`, the exchange
condition deletes a letter of `A` with `u = (product of the rest) s`; so `T` without that letter has the product `u s s v = w₀`. If `s` is not a right
descent of `u`, then it is a left descent of `v` (`leftDescent_of_not_rightDescent`: `v = u⁻¹ w₀` and `ℓ(x w₀) = ℓ(w₀) - ℓ(x)`), and the exchange
condition deletes a letter of `C` in the same way. The new word has the length of `w₀` and the product `w₀`, so it is reduced.

FIDELITY. This is a support file. It states no printed result of the paper. The fact is the special case `π = w₀` of the known structure of subword
complexes (Knutson and Miller), stated for words only.
-/

namespace HXT120

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section N1Props

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def RidgeDeltaWord [Finite W] (cs : CoxeterSystem M W) : Prop :=
  ∀ (T : List B) (i : ℕ), i < T.length → cs.IsReduced (T.eraseIdx i) →
    cs.wordProd (T.eraseIdx i) = F16.longest cs Set.univ →
      ∃ j < T.length, j ≠ i ∧ cs.IsReduced (T.eraseIdx j) ∧ cs.wordProd (T.eraseIdx j) = F16.longest cs Set.univ

end N1Props

section Ridge

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem leftDescent_of_not_rightDescent [Finite W] (cs : CoxeterSystem M W) {u v : W} (s : B)
    (huv : u * v = F16.longest cs Set.univ) (hs : ¬ cs.IsRightDescent u s) : cs.IsLeftDescent v s := by
  set w0 := F16.longest cs Set.univ
  have hself : w0 * w0 = 1 := by
    simpa [F16.Glue.longest_eq_F9, w0] using F9.Glue.longest_mul_self cs
  have hinv : w0⁻¹ = w0 := inv_eq_of_mul_eq_one_right hself
  have hlen (x : W) : cs.length (w0 * x) + cs.length x = cs.length w0 := by
    simpa [F16.Glue.longest_eq_F9, w0] using (F9.Glue.longest_univ_spec cs).1 x
  have hright (x : W) : cs.length (x * w0) + cs.length x = cs.length w0 := by
    have h1 : cs.length (x * w0) = cs.length (w0 * x⁻¹) := by
      calc
        cs.length (x * w0) = cs.length ((x * w0)⁻¹) := by rw [cs.length_inv]
        _ = cs.length (w0⁻¹ * x⁻¹) := by rw [mul_inv_rev]
        _ = cs.length (w0 * x⁻¹) := by rw [hinv]
    rw [h1]
    simpa [cs.length_inv] using hlen x⁻¹
  have hsinv : (cs.simple s)⁻¹ = cs.simple s :=
    inv_eq_of_mul_eq_one_right (cs.simple_mul_simple_self s)
  have hv : v = u⁻¹ * w0 := by
    rw [← huv, ← mul_assoc, inv_mul_cancel, one_mul]
  have hsv : cs.simple s * v = (u * cs.simple s)⁻¹ * w0 := by
    rw [hv, ← mul_assoc, mul_inv_rev, hsinv]
  have hvu : cs.length v + cs.length u = cs.length w0 := by
    rw [hv]
    simpa [cs.length_inv] using hright u⁻¹
  have hsvlen : cs.length (cs.simple s * v) + cs.length (u * cs.simple s) = cs.length w0 := by
    rw [hsv, ← cs.length_inv (u * cs.simple s)]
    exact hright ((u * cs.simple s)⁻¹)
  have hus : cs.length (u * cs.simple s) = cs.length u + 1 := by
    rcases cs.length_mul_simple u s with hup | hdown
    · exact hup
    · exfalso
      apply hs
      unfold CoxeterSystem.IsRightDescent
      omega
  unfold CoxeterSystem.IsLeftDescent
  omega

theorem ridge_delta [Finite W] (cs : CoxeterSystem M W) : RidgeDeltaWord cs := by
  intro T i hi hred hprod
  set w0 := F16.longest cs Set.univ
  set A := T.take i
  set s := T[i]
  set C := T.drop (i + 1)
  have hT : T = A ++ s :: C := by
    simp [A, s, C]
  have herase : T.eraseIdx i = A ++ C := by
    simpa [A, C] using List.eraseIdx_eq_take_drop_succ T i
  have hAlen : A.length = i := by
    simpa [A] using List.length_take_of_le (Nat.le_of_lt hi)
  have hredAC : cs.IsReduced (A ++ C) := by simpa [herase] using hred
  have hAred : cs.IsReduced A := by
    simpa [List.take_append_length] using hredAC.take A.length
  have hCred : cs.IsReduced C := by
    simpa [List.drop_append_length] using hredAC.drop A.length
  set u := cs.wordProd A
  set v := cs.wordProd C
  have huv : u * v = w0 := by
    rw [← cs.wordProd_append]
    simpa [herase, u, v, w0] using hprod
  have hlen0 : (T.eraseIdx i).length = cs.length w0 := by
    rw [← hred.eq, hprod]
  have hlenk (k : ℕ) (hk : k < T.length) : (T.eraseIdx k).length = cs.length w0 := by
    rw [List.length_eraseIdx_of_lt hk, ← List.length_eraseIdx_of_lt hi, hlen0]
  have hredk (k : ℕ) (hk : k < T.length) (hp : cs.wordProd (T.eraseIdx k) = w0) :
      cs.IsReduced (T.eraseIdx k) := by
    unfold CoxeterSystem.IsReduced
    rw [hp, ← hlenk k hk]
  by_cases hdesc : cs.IsRightDescent u s
  · obtain ⟨j, hj, hje, _⟩ := F2.CoxParabolic.exchangeCondition_right cs hAred hdesc
    have hjT : j < T.length := by rw [hAlen] at hj; omega
    have hne : j ≠ i := by rw [hAlen] at hj; omega
    have herasej : T.eraseIdx j = A.eraseIdx j ++ s :: C := by
      rw [hT, List.eraseIdx_append_of_lt_length (by simpa [hAlen] using hj)]
    have hprodj : cs.wordProd (T.eraseIdx j) = w0 := by
      rw [herasej, cs.wordProd_append, cs.wordProd_cons, ← hje, ← mul_assoc,
        cs.simple_mul_simple_cancel_right]
      simpa [u, v] using huv
    exact ⟨j, hjT, hne, hredk j hjT hprodj, hprodj⟩
  · have hleft : cs.IsLeftDescent v s := leftDescent_of_not_rightDescent cs s huv hdesc
    obtain ⟨j', hj', hje, _⟩ := F2.CoxParabolic.exchangeCondition cs hCred hleft
    set j := i + 1 + j'
    have hjT : j < T.length := by
      have hlenT : T.length = i + 1 + C.length := by
        rw [hT, List.length_append, List.length_cons, hAlen, Nat.add_comm (C.length) 1,
          ← Nat.add_assoc]
      omega
    have hne : j ≠ i := by omega
    have herasej : T.eraseIdx j = A ++ s :: C.eraseIdx j' := by
      have hk : A.length ≤ j := by rw [hAlen]; omega
      rw [hT, List.eraseIdx_append_of_length_le hk]
      have hsub : j - A.length = j' + 1 := by rw [hAlen]; omega
      rw [hsub, List.eraseIdx_cons_succ]
    have hprodj : cs.wordProd (T.eraseIdx j) = w0 := by
      rw [herasej, cs.wordProd_append, cs.wordProd_cons, ← hje,
        cs.simple_mul_simple_cancel_left]
      simpa [u, v] using huv
    exact ⟨j, hjT, hne, hredk j hjT hprodj, hprodj⟩

end Ridge

end HXT120
