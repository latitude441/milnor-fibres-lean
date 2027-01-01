/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FwalkRun
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

/-!
# Transition elements between two clusters

HAND PROOF. Let `a` and `a'` be clusters and `s` an integer. (1) There is exactly one `r_s ∈ W` that sends the vector `l_b` to `y^s(b)` for the lifts `b` of the second cluster in the window `[s, s+h+1]`. Existence is the library theorem `FANTRANS`. It is unique because the vectors of a window span the space (`sep`) and the reflection representation is faithful.
(2) When `s` goes to `s + 1`, the vectors `y^s` change by the product of the reflections at time `s`. So `r_(s+1)` is `r_s` with one such product for each cluster on its two sides, by uniqueness. Induction on the number of steps gives the formula for all `s`.
(3) `flip_r`: after an exchange of one label, `r` stays the same or it is multiplied by one reflection. (4) `kernel`: a vector that is supported in two consecutive windows and is killed by the two evaluation maps is 0. So `G(z) K(1/z) = 1` for the two transition matrices with entries in the Laurent polynomials (`GK`).
(5) The determinant of `G(z)` is a unit of the ring of Laurent polynomials, so it is a monomial (`laurent_unit`). So `det G(z) = det G · z^e`, and it is not 0 (`detG`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FANTWO

open F1 F16 F74 FANCHAR FANTRUNC FANCUTF

open HXT41 (levIdx)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The vector `y^s_C(b)` for the lift number `m` of the label `a' j`: the lift of `a i` in the window of `b` has the number `m + num`, and the coefficients
are the column `j` of the window matrix `G`. -/
noncomputable def yG (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (s : ℤ) (j : B) (m : ℤ) : B →₀ ℝ :=
  yv χ a s (fun i => m + num χ (a i) (a' j)) fun i => G i j

/-- `r` is the transition element `r_s(C, D)`: `r l_b = y^s_C(b)` for all lifts `b` of `D` in `[s, s+h+1]`. -/
def IsTrans (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (s : ℤ) (r : W) : Prop :=
  ∀ (j : B) (m : ℤ), s ≤ time χ (a' j) m → time χ (a' j) m ≤ s + χ.order + 1 →
    F16.CoxeterSystem.geometricRepresentation cs r (lft χ m (xv χ (a' j))) = yG χ a a' G s j m

/-- `K` is the matrix of the coefficients `K_ba` of the roots of `a` in the lifts of `a'`: the lift of `a' j` in the window `[t_a - 1, t_a + h]` of the root
`a i` has the number `-num`. -/
def IsBack (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (K : Matrix B B ℝ) : Prop := ∀ i, a i = ∑ j, K j i • lft χ (-num χ (a i) (a' j)) (a' j)

/-- `G(z)`, a matrix of Laurent polynomials. -/
noncomputable def Gz (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) : Matrix B B (LaurentPolynomial ℝ) :=
  Matrix.of fun i j => LaurentPolynomial.C (G i j) * LaurentPolynomial.T (Eab χ a a' i j)

/-- `K(1/z)`, a matrix of Laurent polynomials. -/
noncomputable def Kz' (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (K : Matrix B B ℝ) : Matrix B B (LaurentPolynomial ℝ) :=
  Matrix.of fun j i => LaurentPolynomial.C (K j i) * LaurentPolynomial.T (-Eab χ a a' i j)

end Defs

def UNIT_FANTWO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a → Lists χ a' → IsWindow χ a a' G →
      (∀ s, ∃! r : W, IsTrans χ a a' G s r) ∧
      (∀ (s : ℤ) (j j' : B) (m m' : ℤ), s ≤ time χ (a' j) m → time χ (a' j) m ≤ s + χ.order + 1 → s ≤ time χ (a' j') m' → time χ (a' j') m' ≤ s + χ.order + 1 →
        ip M (yG χ a a' G s j m) (yG χ a a' G s j' m') = ip M (lft χ m (xv χ (a' j))) (lft χ m' (xv χ (a' j')))) ∧
      (∀ (s : ℤ) (r : W), IsTrans χ a a' G s r →
        (∀ i m, time χ (a i) m = s → F16.CoxeterSystem.geometricRepresentation cs r (lft χ m (xv χ (a i))) = lft χ m (xv χ (a i))) ∧
        (∀ r' : W, IsTrans χ a a' G (s + 1) r' → ∀ v, F16.CoxeterSystem.geometricRepresentation cs r' v =
          CR χ a s (F16.CoxeterSystem.geometricRepresentation cs r (CR χ a' s v))) ∧
        ∀ i m, s ≤ time χ (a i) m → time χ (a i) m ≤ s + χ.order + 1 → F16.CoxeterSystem.geometricRepresentation cs r⁻¹ (lft χ m (xv χ (a i))) =
          walk χ a' (time χ (a i) m) (lft χ m (xv χ (a i))) (time χ (a i) m - s).toNat) ∧
      (∀ (a'' : B → B →₀ ℝ) (G'' : Matrix B B ℝ) (i0 : B), Lists χ a'' → IsWindow χ a a'' G'' → (∀ e, e ≠ i0 → a' e = a'' e) → a' i0 ≠ a'' i0 →
        ∀ (s p : ℤ), time χ (a' i0) p = s → ∀ r r'' : W, IsTrans χ a a' G s r → IsTrans χ a a'' G'' s r'' →
          r'' = r ∨ ∀ v, F16.CoxeterSystem.geometricRepresentation cs r'' v =
            F16.CoxeterSystem.geometricRepresentation cs r (v - ip M (lft χ p (a' i0)) v • lft χ p (a' i0))) ∧
      ((∃! X : HH B →ₗ[ℝ] (B →₀ ℝ), ∀ i m, X (eA (i, m)) = lft χ m (xv χ (a i))) ∧
        ∀ s : ℤ, (∃! Y : HH B →ₗ[ℝ] (B →₀ ℝ), (∀ i m, s ≤ time χ (a i) m → time χ (a i) m ≤ s + χ.order + 1 → Y (eA (i, m)) = lft χ m (xv χ (a i))) ∧
          ∀ w, Y (shft B w) = -Y w) ∧
        ∀ X Y : HH B →ₗ[ℝ] (B →₀ ℝ), (∀ i m, X (eA (i, m)) = lft χ m (xv χ (a i))) →
          (∀ i m, s ≤ time χ (a i) m → time χ (a i) m ≤ s + χ.order + 1 → Y (eA (i, m)) = lft χ m (xv χ (a i))) → (∀ w, Y (shft B w) = -Y w) →
          (∀ j m, s ≤ time χ (a' j) m → time χ (a' j) m ≤ s + χ.order + 1 →
            X (eB χ a a' G (j, m)) = lft χ m (xv χ (a' j)) ∧ Y (eB χ a a' G (j, m)) = yG χ a a' G s j m) ∧
          ∀ w ∈ spA χ a (Set.Icc (s - χ.order) (s + χ.order)), X w = 0 → Y w = 0 → w = 0) ∧
      (∃! K : Matrix B B ℝ, IsBack χ a a' K) ∧ ∀ K : Matrix B B ℝ, IsBack χ a a' K → Gz χ a a' G * Kz' χ a a' K = 1 ∧ G.det ≠ 0 ∧
        ∃ e : ℤ, (Gz χ a a' G).det = LaurentPolynomial.C G.det * LaurentPolynomial.T e

end FANTWO

namespace FANTWO

open F1 F16 F74 FANCHAR FANTRUNC FANCUTF SGAL SGAL.Gal Module

open HXT41 (levIdx)

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

/-- the invertible Laurent polynomials over a field are the monomials -/
theorem laurent_unit {f g : LaurentPolynomial ℝ} (h : f * g = 1) : ∃ (c : ℝ) (e : ℤ), f = LaurentPolynomial.C c * LaurentPolynomial.T e := by
  obtain ⟨n, f', hf⟩ := LaurentPolynomial.exists_T_pow f
  obtain ⟨m, g', hg⟩ := LaurentPolynomial.exists_T_pow g
  have h1 : f' * g' = Polynomial.X ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hf, hg, Polynomial.toLaurent_X_pow, Nat.cast_add, LaurentPolynomial.T_add]
    calc f * LaurentPolynomial.T n * (g * LaurentPolynomial.T m) = (f * g) * (LaurentPolynomial.T n * LaurentPolynomial.T m) := by ring
      _ = _ := by rw [h, one_mul]
  obtain ⟨j, -, hj⟩ := (dvd_prime_pow Polynomial.prime_X _).1 (Dvd.intro _ h1)
  obtain ⟨u, hu⟩ := hj.symm
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 u.isUnit
  refine ⟨c, (j : ℤ) - n, ?_⟩
  have h2 : f * LaurentPolynomial.T n = LaurentPolynomial.C c * LaurentPolynomial.T j := by
    rw [← hf, ← hu, ← hc, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C, mul_comm]
  have h3 : f = f * LaurentPolynomial.T n * LaurentPolynomial.T (-n) := by
    rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
  rw [h3, h2, LaurentPolynomial.mul_T_assoc, sub_eq_add_neg]

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G)

theorem lft_add (m n : ℤ) (v : B →₀ ℝ) : lft χ (m + n) v = lft χ m (lft χ n v) := by
  unfold lft
  rw [map_smul, smul_smul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_add, FANFLIP.mul_ap]

theorem lft_sum (m : ℤ) (g : B → ℝ) (f : B → B →₀ ℝ) : lft χ m (∑ i, g i • f i) = ∑ i, g i • lft χ m (f i) := by
  change FANFLIP.lf cs χ m _ = _
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

theorem lft_gam (m : ℤ) (v : B →₀ ℝ) : gam χ (lft χ m v) = -lft χ (m + 1) v := by
  rw [FANFLIP.lft_succ, neg_neg]; rfl

include hM ha ha' in
theorem numwin (i j : B) (m : ℤ) : time χ (a' j) m - χ.order ≤ time χ (a i) (m + num χ (a i) (a' j)) ∧ time χ (a i) (m + num χ (a i) (a' j)) ≤ time χ (a' j) m + 1 := by
  have h1 := FANFLIP.ap cs χ hM ha i
  have h2 := FANFLIP.ap cs χ hM ha' j
  unfold time num
  split_ifs <;> constructor <;> linarith

include hG in
theorem expl (j : B) (m : ℤ) : lft χ m (a' j) = ∑ i, G i j • lft χ (m + num χ (a i) (a' j)) (a i) := by
  conv_lhs => rw [hG j]
  rw [lft_sum]; exact Finset.sum_congr rfl fun i _ => by rw [lft_add]

theorem gfi (r : W) (u v : B →₀ ℝ) : ip M (ρ r u) (ρ r v) = ip M u v := by
  unfold ip; rw [F16.Glue.geometricForm_geometricRepresentation]

include hM ha' in
/-- a vector that is orthogonal to all weight vectors of the lifts of a cluster in a window is zero -/
theorem sep (s : ℤ) {v : B →₀ ℝ} (h : ∀ j m, s ≤ time χ (a' j) m → time χ (a' j) m ≤ s + χ.order + 1 → ip M (lft χ m (xv χ (a' j))) v = 0) : v = 0 := by
  refine (clu cs χ hM ha').span s v fun t h1 h2 x hx => ?_
  obtain ⟨j, m, rfl, rfl⟩ := (mC_iff cs χ hM ha').1 hx
  rw [← lX cs χ hM]
  exact h j m h1 (by rw [SGINST.gal_h] at h2; omega)

include hM ha' in
theorem trans_unique {s : ℤ} {r r' : W} (h : IsTrans χ a a' G s r) (h' : IsTrans χ a a' G s r') : r = r' := by
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
  have key : ρ r⁻¹ (ρ r' v) - v = 0 := by
    refine sep cs χ hM ha' s fun j m h1 h2 => ?_
    have e1 : ip M (lft χ m (xv χ (a' j))) (ρ r⁻¹ (ρ r' v)) = ip M (ρ r (lft χ m (xv χ (a' j)))) (ρ r' v) := by
      rw [← gfi cs r (lft χ m (xv χ (a' j))), ← FANFLIP.mul_ap, mul_inv_cancel, map_one]; rfl
    have e2 : ∀ u x y : B →₀ ℝ, ip M u (x - y) = ip M u x - ip M u y := fun u x y => by unfold ip; rw [map_sub]; ring
    rw [e2, e1, h j m h1 h2, ← h' j m h1 h2, gfi, sub_self]
  have := congrArg (ρ r) (sub_eq_zero.1 key)
  rw [← FANFLIP.mul_ap, mul_inv_cancel, map_one] at this
  exact this.symm

include hM ha ha' hG in
theorem trans_exists (s : ℤ) : ∃ r : W, IsTrans χ a a' G s r := by
  obtain ⟨r, hr, -⟩ := (FANTRANS.unitProof_FANTRANS B W M cs hM χ a a' ha ha' s).2.2.2
  exact ⟨r, fun j m h1 h2 => hr j m _ (fun i => G i j) h1 h2 (fun i => numwin cs χ hM ha ha' i j m) (expl cs χ hG j m)⟩

include hM ha ha' hG in
theorem yG_step {s : ℤ} {j : B} {m : ℤ} (h0 : time χ (a' j) m - χ.order - 1 ≤ s) (h1 : s ≤ time χ (a' j) m + 1) :
    CR χ a s (yG χ a a' G (s + 1) j m) = yG χ a a' G s j m :=
  CR_yv cs χ hM ha (mem_ap cs χ ha' j) (fun i => numwin cs χ hM ha ha' i j m) (expl cs χ hG j m) h0 h1

theorem time_succ (v : B →₀ ℝ) (m : ℤ) : time χ v (m + 1) = time χ v m + (χ.order + 2) := by unfold time; ring

include hM ha ha' hG in
/-- the vector `y^s(b)` for `s = t_b + 1` is `γ l_b` -/
theorem yG_top {j : B} {m s : ℤ} (hs : s = time χ (a' j) m + 1) : yG χ a a' G s j m = gam χ (lft χ m (xv χ (a' j))) := by
  unfold yG yv
  rw [xexp cs χ hM (expl cs χ hG j m), gam_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  by_cases hz : G i j = 0
  · rw [hz, zero_smul, zero_smul]
  have h1 := numwin cs χ hM ha ha' i j m
  have h2 : time χ (a i) (m + num χ (a i) (a' j)) ≠ time χ (a' j) m + 1 := fun h =>
    hz (last_zero cs χ hM ha (mem_ap cs χ ha' j) (N := fun i => m + num χ (a i) (a' j)) (g := fun i => G i j) (fun i => numwin cs χ hM ha ha' i j m) (expl cs χ hG j m) h)
  rw [ite_eq_right (by omega)]

include hM ha ha' hG in
/-- the vector `y^s(b)` for `s = t_b - h` or less is `l_b` -/
theorem yG_bot {j : B} {m s : ℤ} (hs : s ≤ time χ (a' j) m - χ.order) : yG χ a a' G s j m = lft χ m (xv χ (a' j)) := by
  unfold yG yv
  rw [xexp cs χ hM (expl cs χ hG j m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  have h1 := numwin cs χ hM ha ha' i j m
  rw [ite_eq_left (by omega)]

theorem ip_symm (u v : B →₀ ℝ) : ip M u v = ip M v u := by unfold ip; rw [F16.Glue.geometricForm_comm]

theorem ip_sub (u x y : B →₀ ℝ) : ip M u (x - y) = ip M u x - ip M u y := by unfold ip; rw [map_sub]; ring

theorem ip_smul (u x : B →₀ ℝ) (r : ℝ) : ip M u (r • x) = r * ip M u x := by unfold ip; rw [map_smul, smul_eq_mul]; ring

theorem ip_sum (u : B →₀ ℝ) (f : B → B →₀ ℝ) : ip M u (∑ i, f i) = ∑ i, ip M u (f i) := by unfold ip; rw [map_sum, Finset.mul_sum]

include hM ha ha' hG in
/-- (r1) -/
theorem r1 {s : ℤ} {r : W} (h : IsTrans χ a a' G s r) {i : B} {m : ℤ} (hi : time χ (a i) m = s) : ρ r (lft χ m (xv χ (a i))) = lft χ m (xv χ (a i)) := by
  have hC := clu cs χ hM ha
  have key : lft χ m (xv χ (a i)) - ρ r⁻¹ (lft χ m (xv χ (a i))) = 0 := by
    refine sep cs χ hM ha' s fun j n h1 h2 => ?_
    have e1 : ip M (lft χ n (xv χ (a' j))) (ρ r⁻¹ (lft χ m (xv χ (a i)))) = ip M (yG χ a a' G s j n) (lft χ m (xv χ (a i))) := by
      rw [← h j n h1 h2, ← gfi cs r (lft χ n (xv χ (a' j))), ← FANFLIP.mul_ap, mul_inv_cancel, map_one]; rfl
    have e2 := ((FANCUTF.unitProof_FANCUTF B W M cs hM χ a ha).2.2 (a' j) (mem_ap cs χ ha' j) n _ (fun i => G i j) (fun i => numwin cs χ hM ha ha' i j n)
      (expl cs χ hG j n) s (by omega) (by omega)).2.1
    rw [ip_sub, e1, ip_symm (yG χ a a' G s j n)]
    change _ - ip M _ (yv χ a s _ _) = 0
    rw [e2, ip_sub, ip_sum, Finset.sum_eq_zero, sub_zero, ip_symm, sub_self]
    intro i' _
    split_ifs with hlt
    · have h3 := (numwin cs χ hM ha ha' i' j n).1
      have := hC.van _ _ _ _ (mC cs χ hM ha i' (n + num χ (a i') (a' j))) (mC cs χ hM ha i m) (by omega) (by rw [SGINST.gal_h]; omega)
      rw [ip_smul, lX cs χ hM]
      exact mul_eq_zero_of_right _ this
    · unfold ip; simp
  have := congrArg (ρ r) (sub_eq_zero.1 key)
  rwa [← FANFLIP.mul_ap, mul_inv_cancel, map_one] at this

include hM ha in
theorem CR_W (p : ℤ) : ∃ c : W, ∀ v, ρ c v = CR χ a p v := by
  obtain ⟨c, hc⟩ := SW_rf cs χ hM p _ ((clu cs χ hM ha).sub p)
  exact ⟨c, fun v => by rw [hc, CR_eq cs χ hM ha]; rfl⟩

include hM ha ha' hG in
/-- (r2) -/
theorem r2 {s : ℤ} {r r' : W} (h : IsTrans χ a a' G s r) (h' : IsTrans χ a a' G (s + 1) r') (v : B →₀ ℝ) : ρ r' v = CR χ a s (ρ r (CR χ a' s v)) := by
  obtain ⟨c, hc⟩ := CR_W cs χ hM ha s
  obtain ⟨d, hd⟩ := CR_W cs χ hM ha' s
  have key : IsTrans χ a a' G (s + 1) (c * r * d) := by
    intro j m h1 h2
    rw [FANFLIP.mul_ap, FANFLIP.mul_ap, hc, hd]
    by_cases hlt : time χ (a' j) m ≤ s + χ.order + 1
    · rw [CR_low cs χ hM ha' (by omega) (by omega), h j m (by omega) hlt, ← yG_step cs χ hM ha ha' hG (by omega) (by omega), CR_inv cs χ hM ha]
    · have ht : time χ (a' j) (m - 1) = s := by have := time_succ cs χ (a' j) (m - 1); rw [sub_add_cancel] at this; omega
      have hl : lft χ m (xv χ (a' j)) = -gam χ (lft χ (m - 1) (xv χ (a' j))) := by rw [lft_gam, neg_neg, sub_add_cancel]
      rw [yG_bot cs χ hM ha ha' hG (by omega)]
      rw [hl, CR_neg cs χ hM ha', ← ht, CR_at' cs χ hM ha', map_neg, CR_neg cs χ hM ha, ht, h j (m - 1) ht.ge (by omega),
        ← yG_step cs χ hM ha ha' hG (by omega) (by omega), CR_inv cs χ hM ha, yG_top cs χ hM ha ha' hG (by rw [ht])]
  rw [trans_unique cs χ hM ha' h' key, FANFLIP.mul_ap, FANFLIP.mul_ap, hc, hd]

include hM ha ha' hG in
/-- (r3) -/
theorem r3 {i : B} {m : ℤ} : ∀ (k : ℕ), k ≤ χ.order + 1 → ∀ r : W, IsTrans χ a a' G (time χ (a i) m - k) r →
    ρ r (walk χ a' (time χ (a i) m) (lft χ m (xv χ (a i))) k) = lft χ m (xv χ (a i)) := by
  intro k
  induction k with
  | zero => intro _ r hr; exact r1 cs χ hM ha ha' hG hr (by simp)
  | succ k ih =>
    intro hk r hr
    obtain ⟨r', hr'⟩ := trans_exists cs χ hM ha ha' hG (time χ (a i) m - (k + 1 : ℕ) + 1)
    have h1 := ih (by omega) r' (by convert hr' using 1; push_cast; ring)
    rw [r2 cs χ hM ha ha' hG hr hr'] at h1
    change ρ r (CR χ a' (time χ (a i) m - (k + 1)) (walk χ a' (time χ (a i) m) (lft χ m (xv χ (a i))) k)) = _
    have h2 := congrArg (CR χ a (time χ (a i) m - (k + 1 : ℕ))) h1
    rw [CR_inv cs χ hM ha, CR_low cs χ hM ha (by push_cast; omega) (by push_cast; omega)] at h2
    push_cast at h2
    exact h2

theorem ip_add (u x y : B →₀ ℝ) : ip M u (x + y) = ip M u x + ip M u y := by unfold ip; rw [map_add]; ring

include hM ha ha' hG in
/-- the flip of the second cluster -/
theorem flip_r {a'' : B → B →₀ ℝ} {G'' : Matrix B B ℝ} {i0 : B} (ha'' : Lists χ a'') (hG'' : IsWindow χ a a'' G'') (hE : ∀ e, e ≠ i0 → a' e = a'' e)
    {s p : ℤ} (hp : time χ (a' i0) p = s) {r r'' : W} (hr : IsTrans χ a a' G s r) (hr'' : IsTrans χ a a'' G'' s r'') :
    r'' = r ∨ ∀ v, ρ r'' v = ρ r (v - ip M (lft χ p (a' i0)) v • lft χ p (a' i0)) := by
  have hD := clu cs χ hM ha'
  have hcol := FANFLIP.col_eq cs χ hM ha ha'' hG hG'' hE
  set x := lft χ p (a' i0) with hx
  set lx := lft χ p (xv χ (a' i0)) with hlx
  have hnorm : ip M x x = 2 := (SGINST.gal cs χ hM).norm (hD.sub _ (mC cs χ hM ha' i0 p))
  have hself : ip M lx x = 1 := by rw [hlx, lX cs χ hM]; exact (SGINST.gal cs χ hM).wt_self (hD.sub _ (mC cs χ hM ha' i0 p))
  set u : W := r⁻¹ * r'' with hu
  have hue : ∀ e m, e ≠ i0 → s ≤ time χ (a' e) m → time χ (a' e) m ≤ s + χ.order + 1 → ρ u (lft χ m (xv χ (a' e))) = lft χ m (xv χ (a' e)) := by
    intro e m he h1 h2
    have e1 := hr'' e m (by rw [← hE e he]; exact h1) (by rw [← hE e he]; exact h2)
    have e2 : yG χ a a'' G'' s e m = yG χ a a' G s e m := by
      unfold yG; rw [hcol]; simp only [Matrix.updateCol_ne he, hE e he]
    rw [e2, ← hr e m h1 h2, ← hE e he] at e1
    rw [hu, FANFLIP.mul_ap, e1, ← FANFLIP.mul_ap, inv_mul_cancel, map_one]; rfl
  have hxe : ∀ e m, e ≠ i0 → s ≤ time χ (a' e) m → time χ (a' e) m ≤ s + χ.order + 1 → ip M (lft χ m (xv χ (a' e))) x = 0 := by
    intro e m he h1 h2
    rw [lX cs χ hM]
    have m1 := mC cs χ hM ha' e m
    have m2 := mC cs χ hM ha' i0 p
    rcases h1.eq_or_lt with h | h
    · have hne : lft χ m (a' e) ≠ x := by
        intro h3
        have hw := FANFLIP.per_eq (l := levIdx χ (a' e)) (l' := levIdx χ (a' i0)) (m := m) (m' := p) (L := (χ.order : ℤ) + 2)
        have b1 := FANFLIP.ap cs χ hM ha' e; have b2 := FANFLIP.ap cs χ hM ha' i0
        have hmp : m = p := by
          have hLp : (0 : ℤ) < χ.order + 2 := by positivity
          unfold time at h hp
          by_contra hn
          rcases lt_or_gt_of_ne hn with h' | h' <;> nlinarith
        rw [hmp] at h3
        exact he (ha'.1 ((SGINST.deck cs χ hM).inj p h3))
      exact (SGINST.gal cs χ hM).wt_orth (hD.sub _ m1) (by rw [← h, ← hp]; exact hD.sub _ m2) hne
    · exact hD.van _ _ _ _ m2 m1 (by omega) (by rw [SGINST.gal_h]; omega)
  have hi0 : ∀ m, s ≤ time χ (a' i0) m → time χ (a' i0) m ≤ s + χ.order + 1 → m = p := by
    intro m h1 h2
    have hLp : (0 : ℤ) < χ.order + 2 := by positivity
    unfold time at h1 h2 hp
    by_contra hn
    rcases lt_or_gt_of_ne hn with h' | h' <;> nlinarith
  have line : ∀ v, (∀ e m, e ≠ i0 → s ≤ time χ (a' e) m → time χ (a' e) m ≤ s + χ.order + 1 → ip M (lft χ m (xv χ (a' e))) v = 0) → v = ip M lx v • x := by
    intro v hv
    refine sub_eq_zero.1 (sep cs χ hM ha' s fun j m h1 h2 => ?_)
    rw [ip_sub, ip_smul]
    by_cases hj : j = i0
    · subst hj
      obtain rfl := hi0 m h1 h2
      rw [← hlx, hself, mul_one, sub_self]
    · rw [hv j m hj h1 h2, hxe j m hj h1 h2, mul_zero, sub_self]
  obtain ⟨c, hc⟩ : ∃ c, ρ u x = c • x := ⟨_, line _ fun e m he h1 h2 => by rw [← hue e m he h1 h2, gfi, hxe e m he h1 h2]⟩
  have hc2 : c * c = 1 := by
    have := gfi cs u x x
    rw [hc, ip_smul, ip_symm, ip_smul, hnorm] at this
    linarith
  have hmove : ∀ v, ρ u v = v + ((c - 1) / 2 * ip M x v) • x := by
    intro v
    have h1 : ρ u v - v = ip M lx (ρ u v - v) • x := line _ fun e m he h1 h2 => by
      rw [ip_sub]
      conv_lhs => rw [← hue e m he h1 h2, gfi, hue e m he h1 h2, sub_self]
    have h2 : ip M x (ρ u v - v) = (c - 1) * ip M x v := by
      have e1 : ip M (ρ u x) (ρ u v) = ip M x v := gfi cs u x v
      rw [hc, ip_symm, ip_smul, ip_symm] at e1
      have : ip M x (ρ u v) = c * ip M x v := by rw [← e1, ← mul_assoc, hc2, one_mul]
      rw [ip_sub, this]; ring
    rw [h1, ip_smul, hnorm] at h2
    have h3 : ip M lx (ρ u v - v) = (c - 1) / 2 * ip M x v := by linarith
    rw [h3] at h1
    rw [← h1]; abel
  have hr2 : ∀ v, ρ r'' v = ρ r (ρ u v) := fun v => by rw [hu, FANFLIP.mul_ap, ← FANFLIP.mul_ap cs r, mul_inv_cancel, map_one]; rfl
  rcases mul_self_eq_one_iff.1 hc2 with h | h
  · left
    refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
    rw [hr2, hmove, h]; simp
  · right
    intro v
    rw [hr2, hmove, h]
    congr 1
    rw [show ((-1 : ℝ) - 1) / 2 * ip M x v = -ip M x v by ring, neg_smul]; abel

theorem eA_ext {X X' : HH B →ₗ[ℝ] (B →₀ ℝ)} (h : ∀ i m, X (eA (i, m)) = X' (eA (i, m))) : X = X' :=
  (FANFLIP.stA B).ext fun p => by rw [FANFLIP.stA_apply]; exact h p.1 p.2

include hM ha in
theorem winnum (s : ℤ) (i : B) : ∃ m, s ≤ time χ (a i) m ∧ time χ (a i) m ≤ s + χ.order + 1 := by
  obtain ⟨m, hm, -⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ (a i)) s (by positivity)
  exact ⟨m, hm.1, by unfold time; linarith [hm.2]⟩

theorem time_inj {v : B →₀ ℝ} {s m m' : ℤ} (h1 : s ≤ time χ v m) (h2 : time χ v m ≤ s + χ.order + 1) (h3 : s ≤ time χ v m') (h4 : time χ v m' ≤ s + χ.order + 1) : m = m' := by
  have hLp : (0 : ℤ) < χ.order + 2 := by positivity
  unfold time at h1 h2 h3 h4
  by_contra hn
  rcases lt_or_gt_of_ne hn with h' | h' <;> nlinarith

theorem Y_zpow {Y : HH B →ₗ[ℝ] (B →₀ ℝ)} (hY : ∀ w, Y (shft B w) = -Y w) (i : B) (m n : ℤ) : Y (eA (i, m + n)) = ((-1 : ℝ) ^ n) • Y (eA (i, m)) := by
  have key : ∀ k : ℤ, Y (eA (i, k + 1)) = -Y (eA (i, k)) := fun k => by rw [← hY, shft_eA]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [← add_assoc, key, ih, zpow_add_one₀ (by norm_num), mul_neg_one, neg_smul]
  | pred n ih =>
    have := key (m + (-(n : ℤ) - 1))
    rw [show m + (-(n : ℤ) - 1) + 1 = m + -n by ring, ih] at this
    rw [zpow_sub_one₀ (by norm_num), show ((-1 : ℝ))⁻¹ = -1 by norm_num, mul_neg_one, neg_smul, this, neg_neg]

include hM ha in
theorem X_exists : ∃! X : HH B →ₗ[ℝ] (B →₀ ℝ), ∀ i m, X (eA (i, m)) = lft χ m (xv χ (a i)) := by
  refine ⟨(FANFLIP.stA B).constr ℝ fun p => lft χ p.2 (xv χ (a p.1)), fun i m => ?_, fun X' h => eA_ext fun i m => ?_⟩
  · rw [← FANFLIP.stA_apply, Basis.constr_basis]
  · rw [h, ← FANFLIP.stA_apply, Basis.constr_basis]

include hM ha in
theorem Y_exists (s : ℤ) : ∃! Y : HH B →ₗ[ℝ] (B →₀ ℝ), (∀ i m, s ≤ time χ (a i) m → time χ (a i) m ≤ s + χ.order + 1 → Y (eA (i, m)) = lft χ m (xv χ (a i))) ∧
    ∀ w, Y (shft B w) = -Y w := by
  choose n hn1 hn2 using winnum cs χ hM ha s
  refine ⟨(FANFLIP.stA B).constr ℝ fun p => ((-1 : ℝ) ^ (p.2 - n p.1)) • lft χ (n p.1) (xv χ (a p.1)), ⟨fun i m h1 h2 => ?_, fun w => ?_⟩, fun Y' h => eA_ext fun i m => ?_⟩
  · rw [← FANFLIP.stA_apply, Basis.constr_basis]
    simp only [time_inj cs χ h1 h2 (hn1 i) (hn2 i)]; simp
  · refine LinearMap.congr_fun (f := ((FANFLIP.stA B).constr ℝ fun p => ((-1 : ℝ) ^ (p.2 - n p.1)) • lft χ (n p.1) (xv χ (a p.1))) ∘ₗ shft B)
      (g := -((FANFLIP.stA B).constr ℝ fun p => ((-1 : ℝ) ^ (p.2 - n p.1)) • lft χ (n p.1) (xv χ (a p.1)))) (eA_ext fun i m => ?_) w
    rw [LinearMap.comp_apply, shft_eA, LinearMap.neg_apply, ← FANFLIP.stA_apply, ← FANFLIP.stA_apply, Basis.constr_basis, Basis.constr_basis]
    simp only
    rw [show m + 1 - n i = m - n i + 1 by ring, zpow_add_one₀ (by norm_num), mul_neg_one, neg_smul]
  · rw [← FANFLIP.stA_apply, Basis.constr_basis, FANFLIP.stA_apply, show m = n i + (m - n i) by ring, Y_zpow h.2, h.1 i _ (hn1 i) (hn2 i)]
    simp only [add_sub_cancel_left]

/-- the value of `Y` just below the window -/
theorem Y_low {Y : HH B →ₗ[ℝ] (B →₀ ℝ)} {s : ℤ} (h1 : ∀ i m, s ≤ time χ (a i) m → time χ (a i) m ≤ s + χ.order + 1 → Y (eA (i, m)) = lft χ m (xv χ (a i)))
    (hY : ∀ w, Y (shft B w) = -Y w) {i : B} {m : ℤ} (h2 : s - (χ.order + 2) ≤ time χ (a i) m) (h3 : time χ (a i) m < s) : Y (eA (i, m)) = gam χ (lft χ m (xv χ (a i))) := by
  have := hY (eA (i, m))
  rw [shft_eA, h1 i (m + 1) (by rw [time_succ]; omega) (by rw [time_succ]; omega)] at this
  rw [lft_gam, this, neg_neg]

include hM ha ha' hG in
theorem XY_b {X Y : HH B →ₗ[ℝ] (B →₀ ℝ)} {s : ℤ} (hX : ∀ i m, X (eA (i, m)) = lft χ m (xv χ (a i)))
    (h1 : ∀ i m, s ≤ time χ (a i) m → time χ (a i) m ≤ s + χ.order + 1 → Y (eA (i, m)) = lft χ m (xv χ (a i)))
    (hY : ∀ w, Y (shft B w) = -Y w) {j : B} {m : ℤ} (h2 : s ≤ time χ (a' j) m) (h3 : time χ (a' j) m ≤ s + χ.order + 1) :
    X (eB χ a a' G (j, m)) = lft χ m (xv χ (a' j)) ∧ Y (eB χ a a' G (j, m)) = yG χ a a' G s j m := by
  constructor
  · rw [xexp cs χ hM (expl cs χ hG j m)]
    unfold eB
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hX]
  · unfold eB yG yv
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [map_smul]
    by_cases hz : G i j = 0
    · rw [hz, zero_smul, zero_smul]
    have k1 := numwin cs χ hM ha ha' i j m
    have k2 : time χ (a i) (m + num χ (a i) (a' j)) ≠ time χ (a' j) m + 1 := fun h =>
      hz (last_zero cs χ hM ha (mem_ap cs χ ha' j) (N := fun i => m + num χ (a i) (a' j)) (g := fun i => G i j) (fun i => numwin cs χ hM ha ha' i j m) (expl cs χ hG j m) h)
    congr 1
    split_ifs with h
    · exact h1 _ _ h (by omega)
    · exact Y_low cs χ h1 hY (by omega) (by omega)

include hM ha in
/-- the weight vectors of the lifts of a cluster in one window are independent -/
theorem indepX (N : B → ℤ) (s : ℤ) (h0 : ∀ i, s ≤ time χ (a i) (N i)) (h1 : ∀ i, time χ (a i) (N i) ≤ s + χ.order + 1) (g : B → ℝ)
    (hg : ∑ i, g i • lft χ (N i) (xv χ (a i)) = 0) : ∀ i, g i = 0 := by
  refine FANFLIP.indep cs χ hM ha N s h0 h1 g ?_
  have h2 : gam χ (∑ i, g i • lft χ (N i) (xv χ (a i))) = 0 := by rw [hg]; exact map_zero _
  rw [gam_sum] at h2
  calc ∑ i, g i • lft χ (N i) (a i) = ∑ i, g i • lft χ (N i) (xv χ (a i)) - ∑ i, g i • gam χ (lft χ (N i) (xv χ (a i))) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [← smul_sub, sub_gam]
    _ = 0 := by rw [hg, h2, sub_zero]

include hM ha in
theorem kernel {X Y : HH B →ₗ[ℝ] (B →₀ ℝ)} {s : ℤ} (hX : ∀ i m, X (eA (i, m)) = lft χ m (xv χ (a i)))
    (h1 : ∀ i m, s ≤ time χ (a i) m → time χ (a i) m ≤ s + χ.order + 1 → Y (eA (i, m)) = lft χ m (xv χ (a i)))
    (hY : ∀ w, Y (shft B w) = -Y w) {w : HH B} (hw : w ∈ spA χ a (Set.Icc (s - χ.order) (s + χ.order))) (hXw : X w = 0) (hYw : Y w = 0) : w = 0 := by
  choose n hn1 hn2 using winnum cs χ hM ha s
  have hsup : ∀ p : B × ℤ, (FANFLIP.stA B).repr w p ≠ 0 → s - χ.order ≤ time χ (a p.1) p.2 ∧ time χ (a p.1) p.2 ≤ s + χ.order := by
    intro p hp
    have hw' : w ∈ Submodule.span ℝ ((FANFLIP.stA B) '' {p | time χ (a p.1) p.2 ∈ Set.Icc (s - (χ.order : ℤ)) (s + χ.order)}) := by
      have : (FANFLIP.stA B : B × ℤ → HH B) = eA := funext FANFLIP.stA_apply
      rw [this]; exact hw
    exact (Basis.mem_span_image _).1 hw' (Finsupp.mem_support_iff.2 hp)
  set c : B → ℝ := fun i => (FANFLIP.stA B).repr w (i, n i) with hc
  set c' : B → ℝ := fun i => (FANFLIP.stA B).repr w (i, n i - 1) with hc'
  have hdec : w = ∑ i, (c i • eA (i, n i) + c' i • eA (i, n i - 1)) := by
    apply (FANFLIP.stA B).repr.injective
    ext ⟨i, m⟩
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp only [map_add, map_smul, ← FANFLIP.stA_apply, Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Prod.mk.injEq, true_and]
      by_cases e1 : n i = m
      · subst e1; simp [hc]
      · by_cases e2 : n i - 1 = m
        · subst e2
          simp only [hc', e1, ite_false, ite_true, mul_zero, zero_add, mul_one]
        · simp only [e1, e2, ite_false, mul_zero, add_zero]
          by_contra h0
          have h2 := hsup (i, m) h0
          simp only at h2
          rcases le_or_gt s (time χ (a i) m) with h | h
          · exact e1 (time_inj cs χ (hn1 i) (hn2 i) h (by omega))
          · refine e2 ?_
            have := time_inj cs χ (hn1 i) (hn2 i) (m' := m + 1) (by rw [time_succ]; omega) (by rw [time_succ]; omega)
            omega
    · intro i' _ hne
      simp only [map_add, map_smul, ← FANFLIP.stA_apply, Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Prod.mk.injEq, hne, false_and, ite_false, mul_zero, add_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hlo : ∀ i, Y (eA (i, n i - 1)) = -lft χ (n i) (xv χ (a i)) := fun i => by
    have := hY (eA (i, n i - 1))
    rw [shft_eA] at this
    simp only [sub_add_cancel] at this
    rw [h1 i _ (hn1 i) (hn2 i)] at this
    rw [this, neg_neg]
  have hcc : ∀ i, c i - c' i = 0 := by
    refine indepX cs χ hM ha n s hn1 hn2 (fun i => c i - c' i) ?_
    rw [← hYw]
    conv_rhs => rw [hdec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_smul, map_smul, h1 i _ (hn1 i) (hn2 i), hlo, sub_smul, smul_neg, sub_eq_add_neg]
  have hc0 : ∀ i, c' i = 0 := by
    refine FANFLIP.indep cs χ hM ha (fun i => n i - 1) (s - (χ.order + 2)) (fun i => ?_) (fun i => ?_) c' ?_
    · have := time_succ cs χ (a i) (n i - 1); rw [sub_add_cancel] at this; have := hn1 i; omega
    · have := time_succ cs χ (a i) (n i - 1); rw [sub_add_cancel] at this; have := hn2 i; omega
    · rw [← hXw]
      conv_rhs => rw [hdec]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : lft χ (n i) (xv χ (a i)) = -gam χ (lft χ (n i - 1) (xv χ (a i))) := by rw [lft_gam, neg_neg, sub_add_cancel]
      rw [map_add, map_smul, map_smul, hX, hX, sub_eq_zero.1 (hcc i), e1, ← sub_gam cs χ (n i - 1) (a i)]
      module
  rw [hdec]
  exact Finset.sum_eq_zero fun i _ => by rw [sub_eq_zero.1 (hcc i), hc0 i]; simp

include hM ha ha' in
theorem backwin (i j : B) : (levIdx χ (a i) : ℤ) - 1 ≤ time χ (a' j) (-num χ (a i) (a' j)) ∧ time χ (a' j) (-num χ (a i) (a' j)) ≤ (levIdx χ (a i) : ℤ) - 1 + χ.order + 1 := by
  have h := numwin cs χ hM ha ha' i j 0
  unfold time at h ⊢
  constructor <;> linarith [h.1, h.2]

include hM ha ha' hG in
theorem K_exists : ∃! K : Matrix B B ℝ, IsBack χ a a' K := by
  obtain ⟨⟨K, n, hKt, hKx, -⟩, -⟩ := (((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').2 G hG).1
  refine ⟨Matrix.of fun j i => K j i, fun i => ?_, fun K' hK' => ?_⟩
  · conv_lhs => rw [hKx i]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : K j i = 0
    · rw [Matrix.of_apply, hz, zero_smul, zero_smul]
    have h1 := hKt i j hz
    have h2 := backwin cs χ hM ha ha' i j
    have e : n i j = -num χ (a i) (a' j) := time_inj cs χ (v := a' j) (s := (levIdx χ (a i) : ℤ) - 1) (by linarith [h1.1]) (by linarith [h1.2]) h2.1 h2.2
    rw [e]; rfl
  · ext j i
    have h0 : a i = ∑ j, K j i • lft χ (-num χ (a i) (a' j)) (a' j) := by
      conv_lhs => rw [hKx i]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hz : K j i = 0
      · rw [hz, zero_smul, zero_smul]
      have h1 := hKt i j hz
      have h2 := backwin cs χ hM ha ha' i j
      have e : n i j = -num χ (a i) (a' j) := time_inj cs χ (v := a' j) (s := (levIdx χ (a i) : ℤ) - 1) (by linarith [h1.1]) (by linarith [h1.2]) h2.1 h2.2
      rw [e]
    have := FANFLIP.indep cs χ hM ha' (fun j => -num χ (a i) (a' j)) ((levIdx χ (a i) : ℤ) - 1) (fun j => (backwin cs χ hM ha ha' i j).1)
      (fun j => (backwin cs χ hM ha ha' i j).2) (fun j => K' j i - K j i) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [← h0, ← hK' i, sub_self]) j
    rw [Matrix.of_apply]; linarith

include hM ha ha' hG in
theorem GK {K : Matrix B B ℝ} (hK : IsBack χ a a' K) : Gz χ a a' G * Kz' χ a a' K = 1 := by
  obtain ⟨⟨K0, n, hKt, hKx, hKe⟩, -⟩ := (((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').2 G hG).1
  have hn : ∀ i j, K0 j i ≠ 0 → n i j = -num χ (a i) (a' j) := fun i j hz => by
    have h1 := hKt i j hz
    have h2 := backwin cs χ hM ha ha' i j
    exact time_inj cs χ (s := (levIdx χ (a i) : ℤ) - 1) (by linarith [h1.1]) (by linarith [h1.2]) h2.1 h2.2
  have hKK : K = Matrix.of fun j i => K0 j i := (K_exists cs χ hM ha ha' hG).unique hK fun i => by
    conv_lhs => rw [hKx i]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : K0 j i = 0
    · rw [Matrix.of_apply, hz, zero_smul, zero_smul]
    rw [hn i j hz]; rfl
  have hco : ∀ i' i (k : ℤ), (∑ j, if num χ (a i') (a' j) - num χ (a i) (a' j) = k then G i' j * K j i else 0) = if i' = i ∧ k = 0 then 1 else 0 := by
    intro i' i k
    have h1 := congrArg (fun w => (FANFLIP.stA B).repr w (i', k)) (hKe i 0)
    simp only [eB, map_sum, map_smul, ← FANFLIP.stA_apply, Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Prod.mk.injEq] at h1
    rw [show (if i' = i ∧ k = 0 then (1 : ℝ) else 0) = if i = i' ∧ (0 : ℤ) = k then 1 else 0 from if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl, h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i']
    · rw [hKK, Matrix.of_apply]
      by_cases hz : K0 j i = 0
      · simp [hz]
      rw [hn i j hz]
      by_cases hk : num χ (a i') (a' j) - num χ (a i) (a' j) = k
      · rw [ite_eq_left hk, ite_eq_left ⟨rfl, by linarith⟩]; ring
      · rw [ite_eq_right hk, ite_eq_right (fun h => hk (by linarith [h.2]))]; ring
    · intro i'' _ hne; rw [ite_eq_right (fun h => hne h.1), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext1 i' i
  rw [Matrix.mul_apply]
  have hE : ∀ j, Eab χ a a' i' j - Eab χ a a' i j = (levIdx χ (a i) : ℤ) - levIdx χ (a i') - (num χ (a i') (a' j) - num χ (a i) (a' j)) * ((χ.order : ℤ) + 2) := fun j => by
    unfold Eab time; ring
  have h2 : ∀ j, Gz χ a a' G i' j * Kz' χ a a' K j i = LaurentPolynomial.C (G i' j * K j i) *
      LaurentPolynomial.T ((levIdx χ (a i) : ℤ) - levIdx χ (a i') - (num χ (a i') (a' j) - num χ (a i) (a' j)) * ((χ.order : ℤ) + 2)) := fun j => by
    rw [← hE, Gz, Kz', Matrix.of_apply, Matrix.of_apply, sub_eq_add_neg, LaurentPolynomial.T_add, map_mul]; ring
  simp only [h2]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image fun j => num χ (a i') (a' j) - num χ (a i) (a' j)) (g := fun j => num χ (a i') (a' j) - num χ (a i) (a' j))
    (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))]
  have h3 : ∀ k ∈ Finset.univ.image fun j => num χ (a i') (a' j) - num χ (a i) (a' j),
      (∑ j ∈ Finset.univ.filter fun j => num χ (a i') (a' j) - num χ (a i) (a' j) = k, LaurentPolynomial.C (G i' j * K j i) *
        LaurentPolynomial.T ((levIdx χ (a i) : ℤ) - levIdx χ (a i') - (num χ (a i') (a' j) - num χ (a i) (a' j)) * ((χ.order : ℤ) + 2))) =
      if i' = i ∧ k = 0 then (1 : LaurentPolynomial ℝ) else 0 := by
    intro k _
    rw [Finset.sum_congr rfl (g := fun j => LaurentPolynomial.C (G i' j * K j i) * LaurentPolynomial.T ((levIdx χ (a i) : ℤ) - levIdx χ (a i') - k * ((χ.order : ℤ) + 2)))
      fun j hj => by rw [(Finset.mem_filter.1 hj).2], ← Finset.sum_mul, ← map_sum, Finset.sum_filter, hco]
    split_ifs with h
    · rw [h.1, h.2]; simp
    · simp
  rw [Finset.sum_congr rfl h3, Matrix.one_apply]
  by_cases h : i' = i
  · subst h
    simp only [true_and, ite_true, sub_self]
    have : Nonempty B := ⟨i'⟩
    simp
  · simp [h]

include hM ha ha' hG in
theorem detG {K : Matrix B B ℝ} (hK : IsBack χ a a' K) : G.det ≠ 0 ∧ ∃ e : ℤ, (Gz χ a a' G).det = LaurentPolynomial.C G.det * LaurentPolynomial.T e := by
  refine ⟨(FANFLIP.sgn cs χ hM ha ha' hG).1, ?_⟩
  have h := congrArg Matrix.det (GK cs χ hM ha ha' hG hK)
  rw [Matrix.det_mul, Matrix.det_one] at h
  obtain ⟨c, e, hc⟩ := laurent_unit h
  refine ⟨e, ?_⟩
  rw [hc]
  congr 2
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)) hc
  rw [RingHom.map_det] at h1
  have h2 : (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)).mapMatrix (Gz χ a a' G) = G := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Gz, Matrix.of_apply, LaurentPolynomial.eval₂_C_mul_T]; simp
  rw [h2, LaurentPolynomial.eval₂_C_mul_T] at h1
  rw [h1]; simp

end

theorem unitProof_FANTWO : UNIT_FANTWO := by
  intro B W _ _ M _ _ cs hM χ a a' G ha ha' hG
  refine ⟨fun s => ?_, fun s j j' m m' h1 h2 h3 h4 => ?_, fun s r hr => ⟨fun i m h => r1 cs χ hM ha ha' hG hr h, fun r' hr' v => r2 cs χ hM ha ha' hG hr hr' v, fun i m h1 h2 => ?_⟩,
    fun a'' G'' i0 ha'' hG'' hE hne s p hp r r'' hr hr'' => flip_r cs χ hM ha ha' hG ha'' hG'' hE hp hr hr'',
    ⟨X_exists cs χ hM ha, fun s => ⟨Y_exists cs χ hM ha s, fun X Y hX hY1 hY2 => ⟨fun j m h1 h2 => XY_b cs χ hM ha ha' hG hX hY1 hY2 h1 h2, fun w hw hXw hYw => kernel cs χ hM ha hX hY1 hY2 hw hXw hYw⟩⟩⟩,
    K_exists cs χ hM ha ha' hG, fun K hK => ⟨GK cs χ hM ha ha' hG hK, detG cs χ hM ha ha' hG hK⟩⟩
  · obtain ⟨r, hr⟩ := trans_exists cs χ hM ha ha' hG s
    exact ⟨r, hr, fun r' hr' => trans_unique cs χ hM ha' hr' hr⟩
  · obtain ⟨r, hr⟩ := trans_exists cs χ hM ha ha' hG s
    rw [← hr j m h1 h2, ← hr j' m' h3 h4, gfi]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = time χ (a i) m - s := ⟨(time χ (a i) m - s).toNat, Int.toNat_of_nonneg (by linarith)⟩
    rw [← hk, Int.toNat_natCast]
    obtain rfl : s = time χ (a i) m - k := by omega
    have := r3 cs χ hM ha ha' hG (i := i) (m := m) k (by omega) r hr
    conv_lhs => rw [← this]
    rw [← FANFLIP.mul_ap, inv_mul_cancel, map_one]; rfl

end FANTWO
