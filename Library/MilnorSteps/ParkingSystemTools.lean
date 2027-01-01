/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.Strong.EverySystem
public import Library.MilnorBase.ComplexReflection.GaloisTwists
public import Library.MilnorBase.Strong.Bijection
public import Library.MilnorBase.Strong.Generic
public import Library.MilnorBase.ComplexReflection.ParkingOrbit
public import Mathlib
public import Library.MilnorBase.ComplexReflection.GroupsForParking
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength
public import Library.MilnorBase.Koszul.DeformationForParking
public import Library.MilnorBase.Koszul.DualityForParking

@[expose] public section

/-!
# The theorems of the introduction on parking functions, from the general theorems

HAND PROOF. (1) `rot` is the rotation `g` of the pairs `(C; v_0, …, v_k)`, written as a permutation of all pairs, and `lact` is the left action of the group; they commute (`lact_rot`). (2) `count_int`: the number of the parking functions that `w g^j` fixes is known for `j ≥ 0` (`parking_fixed_prim`) as a power of `kh + 1` with the dimension of an eigenspace as the exponent. For `j < 0` use that `w g^(-j)` and `w⁻¹ g^j` fix the same pairs, and that `w` and `w⁻¹` have inverse eigenvalues. The dimension of the eigenspace is the multiplicity in the characteristic polynomial, because an
element of finite order is semisimple. (3) For a finite irreducible real reflection group the group of its complex matrices has the same parking functions (`Ps`), and the characteristic polynomial is real, so `ω^j` and `ω^(-j)` have the same multiplicity (`mult_neg`). This gives `count_real` and `intro_main`. (4) `strongIso_iff`, `strongRed_iff`: the two known criteria (the bijection for all systems; reducedness of all systems) have the same condition on `n`, `k` and `h`.

FIDELITY. This is a support file for Remark 6.4. Its theorems are results of the paper "The Strong Parking Conjecture for reflection groups", which this paper cites. In Lean `k = m + 1`; a system is a tuple of polynomials that commutes with the group, is homogeneous, and has 0 as the only zero; a bijection is a map on the whole space that is bijective between the two sets; and for a real group `h` is the order of
the Coxeter element `c`.
-/

noncomputable section

open MvPolynomial Module Matrix

open ComplexParking

open HXP6R95Aux (e e_surj e_inj mat_e Ps Ps_inj Ps_surj Ps_act Ps_gen mem_park)

open P6R95 (cx)

namespace PaperP

section rot

variable {G : Type} [Group G]

def rotT (c : G) {m : ℕ} : Equiv.Perm (Fin (m + 2) → G) where
  toFun v := Fin.cons (c * v (Fin.last _) * c⁻¹ * v 0 * (c * v (Fin.last _) * c⁻¹)⁻¹)
    (Fin.cons (c * v (Fin.last _) * c⁻¹) (fun i : Fin m => v i.succ.castSucc))
  invFun v := Fin.cons ((v 1)⁻¹ * v 0 * v 1) (Fin.snoc (fun i : Fin m => v i.succ.succ) (c⁻¹ * v 1 * c) : Fin (m + 1) → G)
  left_inv v := by
    refine funext fun i => Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i
    · simp only [Fin.cons_zero, show (1 : Fin (m + 2)) = Fin.succ 0 from rfl, Fin.cons_succ]
      group
    · simp only [show (1 : Fin (m + 2)) = Fin.succ 0 from rfl, Fin.cons_succ, Fin.cons_zero, Fin.snoc_last]
      rw [Fin.succ_last]; group
    · simp only [Fin.cons_succ, Fin.snoc_castSucc]
      rw [Fin.succ_castSucc]
  right_inv v := by
    refine funext fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · simp only [Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
      group
    · simp only [Fin.cons_succ, Fin.cons_zero, ← Fin.succ_last, Fin.snoc_last]
      change _ = v 1
      group
    · simp only [Fin.cons_succ, ← Fin.succ_castSucc, Fin.snoc_castSucc]

/-- right multiplication of a set by an element -/
def rmul (C : Set G) (x : G) : Set G := {g | ∃ t ∈ C, g = t * x}

theorem rmul_rmul (C : Set G) (x y : G) : rmul (rmul C x) y = rmul C (x * y) := by
  ext g; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, mul_assoc _ _ _⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t * x, ⟨t, ht, rfl⟩, (mul_assoc _ _ _).symm⟩

theorem rmul_one (C : Set G) : rmul C 1 = C := by
  ext g; constructor
  · rintro ⟨t, ht, rfl⟩; rwa [mul_one]
  · intro h; exact ⟨g, h, (mul_one g).symm⟩

/-- **the rotation** `g (C; v_0, .., v_k) = (C b⁻¹; b v_0 b⁻¹, b, v_1, .., v_(k-1))`, `b = c v_k c⁻¹`, `k = m + 1`, as a permutation of all pairs. For `v_0 .. v_k = c` the factor
`v_0 .. v_(k-1) c⁻¹` is `b⁻¹`. -/
def rot (c : G) {m : ℕ} : Equiv.Perm (Set G × (Fin (m + 2) → G)) where
  toFun a := (rmul a.1 ((List.ofFn (Fin.init a.2)).prod * c⁻¹), rotT c a.2)
  invFun a := (rmul a.1 ((List.ofFn (Fin.init ((rotT c).symm a.2))).prod * c⁻¹)⁻¹, (rotT c).symm a.2)
  left_inv a := by
    refine Prod.ext ?_ ((rotT c).symm_apply_apply a.2)
    change rmul (rmul a.1 _) ((List.ofFn (Fin.init ((rotT c).symm (rotT c a.2)))).prod * c⁻¹)⁻¹ = a.1
    rw [(rotT c).symm_apply_apply, rmul_rmul, mul_inv_cancel, rmul_one]
  right_inv a := by
    refine Prod.ext ?_ ((rotT c).apply_symm_apply a.2)
    change rmul (rmul a.1 _) _ = a.1
    rw [rmul_rmul, inv_mul_cancel, rmul_one]

/-- on a tuple with the product `c` the factor is `b⁻¹` -/
theorem rot_factor (c : G) {m : ℕ} (v : Fin (m + 2) → G) (h : (List.ofFn v).prod = c) : (List.ofFn (Fin.init v)).prod * c⁻¹ = (c * v (Fin.last _) * c⁻¹)⁻¹ := by
  have h1 : (List.ofFn (Fin.init v)).prod * v (Fin.last _) = c := by
    rw [← h, List.ofFn_succ' v, List.concat_eq_append, List.prod_append, List.prod_singleton]; rfl
  have h2 : (List.ofFn (Fin.init v)).prod = c * (v (Fin.last _))⁻¹ := by rw [← h1]; group
  rw [h2]; group

/-- left multiplication on the coset -/
def lact (w : G) {k : ℕ} : Equiv.Perm (Set G × (Fin k → G)) where
  toFun a := ({g | ∃ t ∈ a.1, g = w * t}, a.2)
  invFun a := ({g | ∃ t ∈ a.1, g = w⁻¹ * t}, a.2)
  left_inv a := by
    refine Prod.ext (Set.ext fun g => ⟨?_, fun h => ⟨w * g, ⟨g, h, rfl⟩, by group⟩⟩) rfl
    rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; simpa using ht
  right_inv a := by
    refine Prod.ext (Set.ext fun g => ⟨?_, fun h => ⟨w⁻¹ * g, ⟨g, h, rfl⟩, by group⟩⟩) rfl
    rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; simpa using ht

theorem lact_inv (w : G) {k : ℕ} : (lact w⁻¹ : Equiv.Perm (Set G × (Fin k → G))) = (lact w)⁻¹ := Equiv.ext fun _ => rfl

theorem lact_rot (w c : G) {m : ℕ} : Commute (lact w) (rot c : Equiv.Perm (Set G × (Fin (m + 2) → G))) := by
  refine Equiv.ext fun a => Prod.ext (Set.ext fun g => ?_) rfl
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨w * t, ⟨t, ht, rfl⟩, (mul_assoc _ _ _).symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, mul_assoc _ _ _⟩

/-- `w g^(-j)` and `w⁻¹ g^j` fix the same pairs -/
theorem fix_neg (w c : G) {m : ℕ} (j : ℤ) (a : Set G × (Fin (m + 2) → G)) : lact w ((rot c ^ (-j)) a) = a ↔ lact w⁻¹ ((rot c ^ j) a) = a := by
  have h : (lact w * rot c ^ (-j))⁻¹ = lact w⁻¹ * (rot c ^ j : Equiv.Perm (Set G × (Fin (m + 2) → G))) := by
    rw [_root_.mul_inv_rev, _root_.zpow_neg, inv_inv, lact_inv]
    exact (((lact_rot w c).inv_left).zpow_right j).eq.symm
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← h, Equiv.Perm.inv_eq_iff_eq]
  exact eq_comm

end rot

theorem mult_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {N : ℕ} (hN : 0 < N) (hA : A ^ N = 1) (μ : ℂ) :
    A.charpoly.rootMultiplicity μ = finrank ℂ (End.eigenspace A.mulVecLin μ) := by
  have h1 : (A.mulVecLin : End ℂ (Fin n → ℂ)) = Matrix.toLinAlgEquiv' A := rfl
  have h2 : End.IsSemisimple (Matrix.toLinAlgEquiv' A : End ℂ (Fin n → ℂ)) := by
    refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ N - 1) ?_ ?_
    · exact (Polynomial.X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hN.ne')).squarefree
    · rw [map_sub, map_pow, Polynomial.aeval_X, map_one, ← map_pow, hA, map_one, sub_self]
  rw [h1, ← h2.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq]
  congr 1
  exact (Matrix.charpoly_mulVecLin A).symm

theorem mat_fin {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} [Finite W] (w : W) : mat w ^ orderOf w = 1 := by
  rw [← Galois.mat_pow, pow_orderOf_eq_one]; rfl

section fixed

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

theorem rgen_iter (c : W) {m : ℕ} (v : ℕ) (a : Set W × (Fin (m + 2) → W)) : (rot c ^ (v : ℤ)) a = (Rgen c)^[v] a := by
  rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl

theorem count_nat (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹) (w : W) (v : ℕ) :
    Set.ncard {a | a ∈ LPark c (m + 1) ∧ lact w ((rot c ^ (v : ℤ)) a) = a} = ((m + 1) * h + 1) ^ finrank ℂ (End.eigenspace (mat w).mulVecLin (ω ^ v)⁻¹) := by
  have hh := duality_pos hW hD
  have h0 : ω ≠ 0 := hω.ne_zero (Nat.mul_pos (Nat.succ_pos m) hh).ne'
  rw [← Galois.finrank_Efix w v h0, ← parking_fixed_prim hW hh hD m hω hc {(w, v)}]
  congr 1; ext a
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, rgen_iter]
  rfl

theorem eig_inv {A B : Matrix (Fin n) (Fin n) ℂ} (hAB : A * B = 1) {μ : ℂ} (hμ : μ ≠ 0) : End.eigenspace A.mulVecLin μ = End.eigenspace B.mulVecLin μ⁻¹ := by
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  ext x
  rw [End.mem_eigenspace_iff, End.mem_eigenspace_iff, mulVecLin_apply, mulVecLin_apply]
  constructor
  · intro h
    have h1 : B *ᵥ (A *ᵥ x) = B *ᵥ (μ • x) := by rw [h]
    rw [mulVec_mulVec, hBA, one_mulVec, mulVec_smul] at h1
    conv_rhs => rw [h1]
    rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
  · intro h
    have h1 : A *ᵥ (B *ᵥ x) = A *ᵥ (μ⁻¹ • x) := by rw [h]
    rw [mulVec_mulVec, hAB, one_mulVec, mulVec_smul] at h1
    conv_rhs => rw [h1]
    rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]

theorem count_int (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹) (w : W) (j : ℤ) :
    Set.ncard {a | a ∈ LPark c (m + 1) ∧ lact w ((rot c ^ j) a) = a} = ((m + 1) * h + 1) ^ (mat w).charpoly.rootMultiplicity (ω ^ (-j)) := by
  have := hW.finite
  have hh := duality_pos hW hD
  have h0 : ω ≠ 0 := hω.ne_zero (Nat.mul_pos (Nat.succ_pos m) hh).ne'
  rw [mult_eq _ (orderOf_pos w) (mat_fin w)]
  obtain ⟨v, rfl | rfl⟩ := j.eq_nat_or_neg
  · rw [count_nat hW hD m hω hc, _root_.zpow_neg, zpow_natCast]
  · simp only [fix_neg]
    rw [count_nat hW hD m hω hc, neg_neg, zpow_natCast]
    have h1 : mat w * mat w⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
    rw [eig_inv h1 (pow_ne_zero v h0)]

end fixed

section real

variable {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))

/-- a system of degree `D`: a homogeneous map `T : V → V` of degree `D` over `ℂ` that commutes with `W` and has the only zero `0` -/
def IsSys (D : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  T ∈ GSTRONG.HomW W D ∧ ∀ x : Fin n → ℂ, (∀ i, eval x (T i) = 0) → x = 0

/-- reduced: each fixed point is simple, that is, `1` is not an eigenvalue of `dT(x)` -/
def Reduced (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ x ∈ VT T, ∀ u : Fin n → ℂ, (Matrix.of fun i j => eval x (pderiv j (T i))) *ᵥ u = u → u = 0

variable {W}

/-- `ω = exp(2 π i / (k h))`, `k = m + 1`, `h` the order of `c` -/
def omR (c : W) (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c))

/-- a bijection `V^T → Park_c(k)`, `k = m + 1`, that commutes with `W` and carries the multiplication by `ω` to `g` -/
def IsoR (c : W) (m : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT T) (C86.RPark W c (m + 1)) ∧
    (∀ w : W, ∀ x ∈ VT T, C86.cM W w *ᵥ x ∈ VT T ∧ Φ (C86.cM W w *ᵥ x) = lact w (Φ x)) ∧
    ∀ x ∈ VT T, omR c m • x ∈ VT T ∧ Φ (omR c m • x) = rot c (Φ x)

theorem isoR_iff (c : W) (m : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : IsoR c m T ↔ GSTRONG.ParkIso W c m T := by
  unfold IsoR GSTRONG.ParkIso; rw [GSTRONG.VT_eq]; rfl

theorem reduced_iff_det (T : Fin n → MvPolynomial (Fin n) ℂ) : Reduced T ↔ ∀ x ∈ C86.VT T, (Matrix.of fun i j => eval x (pderiv j (T i - X i))).det ≠ 0 := by
  rw [GSTRONG.VT_eq]; exact forall₂_congr fun x _ => PARKDEGEN.det_iff T x

theorem two_le {c : W} (hW : NCCount.IsFinIrrRefl W) (m : ℕ) : 2 ≤ (m + 1) * orderOf c + 1 := by
  have h1 := HXP6R95Aux.order_pos hW c
  have h2 : 0 < (m + 1) * orderOf c := Nat.mul_pos (Nat.succ_pos m) h1
  omega

theorem mem_RR_iff {c : W} (hW : NCCount.IsFinIrrRefl W) (m : ℕ) (T : GSTRONG.HomW W ((m + 1) * orderOf c + 1)) :
    T ∈ GSTRONG.RR W ((m + 1) * orderOf c + 1) ↔ IsSys W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨T.2, h1⟩, (reduced_iff_det _).mpr ((GSTRONG.reduced_iff (two_le hW m) T.2.1 h1).mp h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.2, (GSTRONG.reduced_iff (two_le hW m) T.2.1 h1.2).mpr ((reduced_iff_det _).mp h2)⟩

theorem choice_iff (c : W) (m : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : PARKSTRONG.Choice W c m T ↔ IsSys W ((m + 1) * orderOf c + 1) T :=
  ⟨fun h => ⟨⟨h.hom, h.equiv⟩, h.zero⟩, fun h => ⟨h.1.1, h.2, C86.finite_quot h.2, h.1.2⟩⟩

/-- the pairs for `W` and the pairs for its group of complex matrices -/
def PsE (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (k : ℕ) : (Set W × (Fin k → W)) ≃ (Set (cx W) × (Fin k → cx W)) := Equiv.ofBijective Ps ⟨Ps_inj, Ps_surj⟩

theorem Ps_rot (c : W) {m : ℕ} (j : ℤ) (a : Set W × (Fin (m + 2) → W)) : Ps ((rot c ^ j) a) = (rot (e W c) ^ j) (Ps a) := by
  have h1 : (PsE W (m + 2)).permCongrHom (rot c) = rot (e W c) := Equiv.ext fun b => by
    obtain ⟨b, rfl⟩ := (PsE W (m + 2)).surjective b
    change Ps (rot c ((PsE W (m + 2)).symm (PsE W (m + 2) b))) = _
    rw [Equiv.symm_apply_apply]; exact Ps_gen c b
  rw [← h1, ← map_zpow]
  change _ = Ps ((rot c ^ j) ((PsE W (m + 2)).symm (PsE W (m + 2) a)))
  rw [Equiv.symm_apply_apply]

theorem mult_conj (w : W) (μ : ℂ) : (C86.cM W w).charpoly.rootMultiplicity ((starRingEnd ℂ) μ) = (C86.cM W w).charpoly.rootMultiplicity μ := by
  have h1 : (C86.cM W w).map (starRingEnd ℂ) = C86.cM W w := by
    ext i j; exact Complex.conj_ofReal _
  have h2 : (C86.cM W w).charpoly.map (starRingEnd ℂ) = (C86.cM W w).charpoly := by rw [← Matrix.charpoly_map, h1]
  conv_lhs => rw [← h2]
  exact (Polynomial.eq_rootMultiplicity_map (starRingEnd ℂ).injective μ).symm

theorem mult_neg (c w : W) (m : ℕ) (j : ℤ) : (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j) = (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ (-j)) := by
  rw [← mult_conj w (omR c m ^ j)]
  congr 1
  have h := HXP6R95Aux.conj_ze (h := (m + 1) * orderOf c) j
  rw [_root_.zpow_neg]
  unfold omR
  push_cast at h ⊢
  exact h

/-- the count for a real group: `W` and its group of complex matrices have the same parking functions (`Ps`), and the eigenvalues `ω^j` and `ω^(-j)` have the same multiplicity (`mult_neg`) -/
theorem count_real {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) (w : W) (j : ℤ) :
    Set.ncard {a | a ∈ C86.RPark W c (m + 1) ∧ lact w ((rot c ^ j) a) = a} = ((m + 1) * orderOf c + 1) ^ (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j) := by
  have hG := (HXP6R95Aux.crg hW hc).toIsFinIrr
  have hh := HXP6R95Aux.order_pos hW c
  have hr : IsRegFor (cx W) (e W c) (om (m + 1) (orderOf c) ^ (m + 1))⁻¹ := by
    rw [Galois.om_pow_eq hh]; exact (WellGen.regFor (HXP6R95Aux.crg hW hc) _ _).mpr (HXP6R95Aux.regular hW hc)
  have h1 := count_int hG (HXP6R95Aux.dual hW hc) m (Galois.om_prim hh m) hr (e W w) j
  rw [mat_e, ← C86.cM_eq] at h1
  rw [mult_neg]
  refine Eq.trans ?_ h1
  rw [← Set.ncard_image_of_injective _ (Ps_inj (W := W))]
  congr 1; ext b
  constructor
  · rintro ⟨a, ⟨h2, h3⟩, rfl⟩
    refine ⟨(mem_park hW hc _ a).mpr h2, ?_⟩
    rw [← Ps_rot]; exact (Ps_act w _).symm.trans (congrArg Ps h3)
  · rintro ⟨h2, h3⟩
    obtain ⟨a, rfl⟩ := Ps_surj b
    refine ⟨a, ⟨(mem_park hW hc _ a).mp h2, Ps_inj ?_⟩, rfl⟩
    rw [← Ps_rot] at h3; exact (Ps_act w _).trans h3

theorem intro_main {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    NCCount.refLen W c = n ∧
    (∃ T, IsSys W ((m + 1) * orderOf c + 1) T ∧ Reduced T) ∧
    (∀ T, IsSys W ((m + 1) * orderOf c + 1) T → Reduced T → IsoR c m T) ∧
    (∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ C86.RPark W c (m + 1) ∧ lact w ((rot c ^ j) a) = a} =
      ((m + 1) * orderOf c + 1) ^ (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j)) ∧
    ∀ (w : W) (j : ℤ), (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j) = (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ (-j)) := by
  refine ⟨(C86.exists_points hW hc 0).1, ?_, fun T h1 h2 => ?_, count_real hW hc m, fun w j => mult_neg c w m j⟩
  · obtain ⟨T, hT⟩ := (GSTRONG.unit_RR_open W c m hW hc).2
    exact ⟨T.1, (mem_RR_iff hW m T).mp hT⟩
  · exact (isoR_iff c m T).mpr ((GSTRONG.unit_GSTRONG W c m hW hc).1 ⟨T, h1.1⟩ ((mem_RR_iff hW m ⟨T, h1.1⟩).mpr ⟨h1, h2⟩))

theorem strongIso_iff {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    (∀ T, IsSys W ((m + 1) * orderOf c + 1) T → IsoR c m T) ↔ n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c)) := by
  refine Iff.trans ?_ (PARKSTRONGBIJ.strongBij_iff W c m hW hc)
  exact forall_congr' fun T => by rw [choice_iff, isoR_iff]

theorem strongRed_iff {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    (∀ T, IsSys W ((m + 1) * orderOf c + 1) T → Reduced T) ↔ n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c)) := by
  refine Iff.trans ?_ (PARKRANGE.range_simple W c m hW hc)
  exact forall_congr' fun T => by rw [choice_iff, reduced_iff_det]

theorem intro_all {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    (GSTRONG.ZOpen {T : GSTRONG.HomW W ((m + 1) * orderOf c + 1) | IsSys W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1} ∧
      {T : GSTRONG.HomW W ((m + 1) * orderOf c + 1) | IsSys W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1}.Nonempty) ∧
    (∀ T, IsSys W ((m + 1) * orderOf c + 1) T →
      ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, Set.MapsTo Φ (C86.RPark W c (m + 1)) (VT T) ∧ Set.SurjOn Φ (C86.RPark W c (m + 1)) (VT T) ∧
        (∀ w : W, ∀ a ∈ C86.RPark W c (m + 1), Φ (lact w a) = C86.cM W w *ᵥ Φ a) ∧ (∀ a ∈ C86.RPark W c (m + 1), Φ (rot c a) = omR c m • Φ a) ∧
        ∀ v ∈ VT T, {a | a ∈ C86.RPark W c (m + 1) ∧ Φ a = v}.ncard = PARKDEGEN.mult T v) ∧
    ((∀ T, IsSys W ((m + 1) * orderOf c + 1) T → IsoR c m T) ↔ n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) ∧
    ((∀ T, IsSys W ((m + 1) * orderOf c + 1) T → Reduced T) ↔ n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) := by
  have h1 : {T : GSTRONG.HomW W ((m + 1) * orderOf c + 1) | IsSys W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1} = GSTRONG.RR W ((m + 1) * orderOf c + 1) :=
    Set.ext fun T => (mem_RR_iff hW m T).symm
  rw [h1]
  exact ⟨GSTRONG.unit_RR_open W c m hW hc, fun T hT => PARKDEGEN.real_every W c m hW hc ⟨T, hT.1⟩ hT.2, strongIso_iff hW hc m, strongRed_iff hW hc m⟩

end real

end PaperP
