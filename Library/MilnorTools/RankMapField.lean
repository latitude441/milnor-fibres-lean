/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step36.Cryst
public import Library.MilnorTools.ExistsPolyChoose
public import Library.MilnorBase.Noncrossing.InvariantTheory

@[expose] public section

/-!
# Eigenspaces of `W` and roots of unity of order dividing `h + 2`; the trace of the rotation

HAND PROOF of `gal`: for `w ∈ W` the dimension of `ker(w - μ)` depends only on the order of `μ`, if `μ^(h+2) = 1`.
1. (`exists_unit`, `exists_aut`) Let `μ` and `ν` have the same order `N`, `N ∣ h + 2`, and `ν = μ^a`. As `gcd(h, N) ∣ 2`, there is a number `u` prime to a given large `L` with `u ≡ 1` modulo `h` and `u ≡ a` modulo `N`. Let `σ` be the automorphism `ζ ↦ ζ^u` of the cyclotomic field `K` of level `L`. Choose `L` so that `K` contains `μ`, the `h`-th roots of unity and all numbers `2 cos(π/m_ij)`.
2. (`trace_cox`) The trace of the bipartite Coxeter element `c` is `-n + ∑ 4 cos²(π/m_ij)`, over the pairs (black, white). The eigenvalues of `c` are `h`-th roots of unity, so `σ` fixes the trace. So the sum of the numbers `4 cos²(π u/m_ij)` is equal to the sum of the numbers `4 cos²(π/m_ij)`.
3. (`cos_sq_le`) `cos²(π u/m) ≤ cos²(π/m)` for each `u` prime to `m`. So all terms in step 2 are equal, and `σ` changes each number `2 cos(π/m_ij)` at most by a sign.
4. (`exists_sign`) The Coxeter graph has no cycle, so these signs are `d_i d_j` for one function `d` with values `±1`. So the diagonal matrix of `d` conjugates `σ(A)` into `A`, for the matrix `A` of each simple reflection, and so for the matrix of each `w`.
5. (`rank_map_field`, `eigD_rank`) The rank does not change under `σ`. So `rank(A - μ) = rank(σ(A) - σ(μ)) = rank(A - ν)`, and the eigenspaces have the same dimension.

HAND PROOF of `nc` and `conj86_full`. The geometric representation is a finite irreducible group of isometries of a Euclidean space (`exists_isometry`, `Rlz`). This dictionary carries reflections, reflection length, the Coxeter element, eigenspaces, noncrossing parking functions, the rotation and the action of `W` to those of the general theorem on the number of the parking functions that `w ρ^v` fixes, which is `(mh + 1)^(dim)`. So this count holds for `W` (`nc`). `conj86_full` puts `nc` and `gal` into `RT.conj86_all`, which computes the trace from these two facts.

FIDELITY. `conj86_full` states Conjecture 8.6 of arXiv 2607.04999 for each finite irreducible Coxeter system: the trace of `R^k w` on the top reduced homology of the complex of the cluster parking functions is `(-1)^n (-h-1)^(dim ker(w - μ))`. Here the homology has rational coefficients, `R^k w` acts on the complex as the permutation `g` of the vertices, and `μ` is each complex number with the order `(h + 2)/gcd(h + 2, k)`. There is no other hypothesis. For the paper the file is a support file and states no numbered result.
-/

section

set_option linter.unusedSectionVars false

namespace C86

/-- among the numbers `cos (π u / m)`, `u` prime to `m`, the square is largest at `u = 1` -/
theorem cos_sq_le {m u : ℕ} (hm : 2 ≤ m) (hu : u.Coprime m) :
    Real.cos (Real.pi * u / m) ^ 2 ≤ Real.cos (Real.pi / m) ^ 2 := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hpi := Real.pi_pos
  have key : ∀ r : ℕ, 1 ≤ r → 2 * r ≤ m → Real.sin (Real.pi / m) ≤ Real.sin (Real.pi * r / m) := by
    intro r h1 h2
    have h1' : (1 : ℝ) ≤ r := by exact_mod_cast h1
    have h2' : 2 * (r : ℝ) ≤ m := by exact_mod_cast h2
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
    · have : 0 < Real.pi / m := by positivity
      linarith
    · rw [div_le_iff₀ hm0]; nlinarith
    · refine div_le_div_of_nonneg_right ?_ hm0.le
      nlinarith
  have hs0 : 0 ≤ Real.sin (Real.pi / m) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ hm0]
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hr0 : u % m ≠ 0 := by
    intro h
    have h3 := Nat.eq_one_of_dvd_coprimes hu (Nat.dvd_of_mod_eq_zero h) dvd_rfl
    omega
  have hrm : u % m < m := Nat.mod_lt _ (by omega)
  have hsin : Real.sin (Real.pi / m) ≤ Real.sin (Real.pi * (u % m : ℕ) / m) := by
    by_cases h : 2 * (u % m) ≤ m
    · exact key _ (by omega) h
    · have h4 := key (m - u % m) (by omega) (by omega)
      have h5 : Real.pi * ((m - u % m : ℕ) : ℝ) / m = Real.pi - Real.pi * (u % m : ℕ) / m := by
        rw [Nat.cast_sub hrm.le]; field_simp
      rwa [h5, Real.sin_pi_sub] at h4
  have hu' : Real.pi * u / m = Real.pi * (u % m : ℕ) / m + (u / m : ℕ) * Real.pi := by
    have h6 : (u : ℝ) = m * (u / m : ℕ) + (u % m : ℕ) := by exact_mod_cast (Nat.div_add_mod u m).symm
    conv_lhs => rw [h6]
    field_simp; ring
  have hsq : Real.sin (Real.pi * u / m) ^ 2 = Real.sin (Real.pi * (u % m : ℕ) / m) ^ 2 := by
    rw [hu', Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; norm_num
  rw [Real.cos_sq', Real.cos_sq', hsq]
  have := pow_le_pow_left₀ hs0 hsin 2
  linarith

/-- the rank of a matrix does not change under a homomorphism of fields -/
theorem rank_map_field {n K L : Type*} [Fintype n] [DecidableEq n] [Field K] [Field L] (f : K →+* L) (A : Matrix n n K) :
    (A.map f).rank = A.rank := by
  classical
  obtain ⟨L1, L2, D, h⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal A
  set P := (L1.map Matrix.TransvectionStruct.toMatrix).prod with hP
  set Q := (L2.map Matrix.TransvectionStruct.toMatrix).prod with hQ
  have dP : P.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod L1
  have dQ : Q.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod L2
  have r1 : A.rank = (Matrix.diagonal D).rank := by
    rw [← h, Matrix.rank_mul_eq_left_of_isUnit_det Q _ (by rw [dQ]; exact isUnit_one),
      Matrix.rank_mul_eq_right_of_isUnit_det P _ (by rw [dP]; exact isUnit_one)]
  have e : f.mapMatrix P * A.map f * f.mapMatrix Q = Matrix.diagonal (fun i => f (D i)) := by
    have := congrArg f.mapMatrix h
    rw [map_mul, map_mul] at this
    refine Eq.trans this ?_
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have r2 : (A.map f).rank = (Matrix.diagonal fun i => f (D i)).rank := by
    rw [← e, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by rw [← RingHom.map_det, dQ, map_one]; exact isUnit_one),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by rw [← RingHom.map_det, dP, map_one]; exact isUnit_one)]
  rw [r1, r2, Matrix.rank_diagonal, Matrix.rank_diagonal]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
  simp

section Cyc

variable {L : ℕ} [NeZero L] {K : Type} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {L} ℚ K] (ι : K →+* ℂ)

theorem exists_lift {x : ℂ} (hx : x ^ L = 1) : ∃ y : K, y ^ L = 1 ∧ ι y = x := by
  have h1 := (IsCyclotomicExtension.zeta_spec L ℚ K).map_of_injective ι.injective
  obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one hx
  refine ⟨IsCyclotomicExtension.zeta L ℚ K ^ i, ?_, by rw [map_pow, hi]⟩
  rw [← pow_mul, mul_comm, pow_mul, (IsCyclotomicExtension.zeta_spec L ℚ K).pow_eq_one, one_pow]

variable (K) in
theorem exists_aut {u : ℕ} (hu : u.Coprime L) : ∃ σ : K →+* K, ∀ y, y ^ L = 1 → σ y = y ^ u := by
  have h1 := IsCyclotomicExtension.zeta_spec L ℚ K
  have h2 := h1.pow_of_coprime u hu
  have h3 := Polynomial.cyclotomic.irreducible_rat (NeZero.pos L)
  refine ⟨(IsCyclotomicExtension.fromZetaAut h2 h3 : K ≃ₐ[ℚ] K).toRingEquiv.toRingHom, fun y hy => ?_⟩
  obtain ⟨i, -, rfl⟩ := h1.eq_pow_of_pow_eq_one hy
  change (IsCyclotomicExtension.fromZetaAut h2 h3) _ = _
  rw [map_pow, IsCyclotomicExtension.fromZetaAut_spec, ← pow_mul, ← pow_mul, mul_comm]

/-- `-2 cos (π / m)` in the cyclotomic field, with its image under the map `ζ ↦ ζ ^ u` -/
theorem exists_cosK {σ : K →+* K} {u : ℕ} (hσ : ∀ y, y ^ L = 1 → σ y = y ^ u)
    {m : ℕ} (hm : m ≠ 0) (hL : 2 * m ∣ L) :
    ∃ x : K, ι x = ((2 * -Real.cos (Real.pi / m) : ℝ) : ℂ) ∧ ι (σ x) = ((2 * -Real.cos (Real.pi * u / m) : ℝ) : ℂ) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  set z := Complex.exp ((Real.pi / m : ℝ) * Complex.I) with hz
  have hz1 : z ^ (2 * m) = 1 := by
    rw [hz, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; field_simp⟩
  obtain ⟨k, hk⟩ := hL
  obtain ⟨y, hy, hyz⟩ := exists_lift (L := L) ι (x := z) (by rw [hk, pow_mul, hz1, one_pow])
  have hc : ∀ t : ℝ, Complex.exp (t * Complex.I) + (Complex.exp (t * Complex.I))⁻¹ = ((2 * Real.cos t : ℝ) : ℂ) := by
    intro t
    rw [← Complex.exp_neg]; push_cast
    rw [Complex.cos]; ring_nf
  refine ⟨-(y + y⁻¹), ?_, ?_⟩
  · rw [map_neg, map_add, map_inv₀, hyz, hz, hc]; push_cast; ring
  · rw [map_neg, map_add, map_inv₀, hσ y hy, map_neg, map_add, map_inv₀, map_pow, hyz, hz, ← Complex.exp_nat_mul]
    have e : (u : ℂ) * ((Real.pi / m : ℝ) * Complex.I) = ((Real.pi * u / m : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, hc]; push_cast; ring

/-- a cyclotomic field with an embedding in the complex numbers -/
theorem exists_field (L : ℕ) [NeZero L] : ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K), IsCyclotomicExtension {L} ℚ K ∧ Nonempty (K →+* ℂ) := by
  refine ⟨CyclotomicField L ℚ, inferInstance, CyclotomicField.algebra L ℚ, CyclotomicField.isCyclotomicExtension L ℚ, ?_⟩
  let _ := CyclotomicField.algebra L ℚ
  have : IsCyclotomicExtension {L} ℚ (CyclotomicField L ℚ) := CyclotomicField.isCyclotomicExtension L ℚ
  have : FiniteDimensional ℚ (CyclotomicField L ℚ) := IsCyclotomicExtension.finite {L} ℚ _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (S := CyclotomicField L ℚ) (M := ℂ)).toRingHom⟩

end Cyc

/-- a number `u` prime to `L` with given residues modulo `h` and modulo a divisor `N` of `h + 2` -/
theorem exists_unit {h N L a : ℕ} (hN : N ∣ h + 2) (ha : a.Coprime N) (hL : L ≠ 0) (hhL : h ∣ L) (hNL : N ∣ L) :
    ∃ u : ℕ, u.Coprime L ∧ u ≡ 1 [MOD h] ∧ u ≡ a [MOD N] := by
  have hg : Nat.gcd h N ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left h N)).mp ((Nat.gcd_dvd_right h N).trans hN)
  have h1 : 1 ≡ a [MOD Nat.gcd h N] := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hg with h' | h'
    · rw [h']; exact Nat.modEq_one
    · rw [h']
      have h2 : 2 ∣ N := h' ▸ Nat.gcd_dvd_right h N
      have h3 : ¬ 2 ∣ a := fun h4 => by have := Nat.eq_one_of_dvd_coprimes ha h4 h2; omega
      unfold Nat.ModEq; omega
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder' h1
  have c1 : k.Coprime h := by rw [Nat.Coprime, hk1.gcd_eq]; simp
  have c2 : k.Coprime N := by rw [Nat.Coprime, hk2.gcd_eq]; exact ha
  have c3 : k.Coprime (Nat.lcm h N) := Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul h N) (c1.mul_right c2)
  have : NeZero L := ⟨hL⟩
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective (Nat.lcm_dvd hhL hNL) (ZMod.unitOfCoprime k c3)
  have h5 : ((v : ZMod L).val : ZMod (Nat.lcm h N)) = (k : ZMod (Nat.lcm h N)) := by
    have h6 := congrArg Units.val hv
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at h6
    rw [← h6, ZMod.natCast_val]
  have h7 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h5
  exact ⟨(v : ZMod L).val, ZMod.val_coe_unit_coprime v, (h7.of_dvd (Nat.dvd_lcm_left h N)).trans hk1,
    (h7.of_dvd (Nat.dvd_lcm_right h N)).trans hk2⟩

end C86

end

section

set_option linter.unusedSectionVars false

open Finset F16

namespace C86

section Forest

variable {V : Type} {G : SimpleGraph V}

theorem exists_sign (hG : G.IsAcyclic) (c : V → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v) (r : V → V → ℝ)
    (hr : ∀ u v, r u v = 1 ∨ r u v = -1) (hs : ∀ u v, r u v = r v u) :
    ∃ d : V → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧ ∀ u v, G.Adj u v → r u v = d u * d v := by
  have h1 : ∀ n : ℕ, ∀ x : V, G.dist (F36.Cryst.root G x) x = n → F36.Cryst.len G r x = 1 ∨ F36.Cryst.len G r x = -1 := by
    intro n
    induction n with
    | zero => intro x hx; left; unfold F36.Cryst.len; rw [hx]; rfl
    | succ n ih =>
      intro x hx
      have hne : F36.Cryst.root G x ≠ x := by
        intro h; rw [h, SimpleGraph.dist_self] at hx; omega
      obtain ⟨hadj, hd⟩ := F36.Cryst.par_spec hne
      rw [F36.Cryst.len_step r hne]
      have := ih (F36.Cryst.par G x) (by rw [F36.Cryst.root_eq hadj.reachable]; omega)
      rcases hr (F36.Cryst.par G x) x with h | h <;> rcases this with h' | h' <;> rw [h, h'] <;> norm_num
  refine ⟨F36.Cryst.len G r, fun v => h1 _ v rfl, ?_⟩
  have h2 : ∀ u v, G.Adj u v → G.dist (F36.Cryst.root G v) u + 1 = G.dist (F36.Cryst.root G v) v → r u v = F36.Cryst.len G r u * F36.Cryst.len G r v := by
    intro u v huv hd
    rw [F36.Cryst.len_edge hG r huv hd]
    rcases h1 _ u rfl with h | h <;> rw [h] <;> ring
  intro u v huv
  have hroot : F36.Cryst.root G u = F36.Cryst.root G v := F36.Cryst.root_eq huv.reachable
  rcases F36.Cryst.adj_dist c hc (b := F36.Cryst.root G v) ((F36.Cryst.root_reach v).trans huv.symm.reachable) huv with h | h
  · exact h2 u v huv h.symm
  · rw [hs, mul_comm]; exact h2 v u huv.symm (by rw [hroot]; exact h.symm)

end Forest

section Mat

variable {B W : Type} [Group W] [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- the matrix of `w` in the basis of the simple roots -/
noncomputable def mR (w : W) : Matrix B B ℝ :=
  LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne (F16.CoxeterSystem.geometricRepresentation cs w)

theorem mR_apply (w : W) (i j : B) : mR cs w i j = F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot j) i := by
  rw [mR, LinearMap.toMatrix_apply]; simp [simpleRoot]

theorem mR_mul (w u : W) : mR cs (w * u) = mR cs w * mR cs u := by
  rw [mR, map_mul]; exact LinearMap.toMatrix_mul ..

theorem mR_one : mR cs 1 = 1 := by
  rw [mR, map_one]; exact LinearMap.toMatrix_one ..

noncomputable def mC (w : W) : Matrix B B ℂ := (mR cs w).map (algebraMap ℝ ℂ)

theorem mC_mul (w u : W) : mC cs (w * u) = mC cs w * mC cs u := by
  rw [mC, mR_mul]; exact Matrix.map_mul

theorem mC_one : mC cs 1 = 1 := by
  rw [mC, mR_one]; exact Matrix.map_one _ (map_zero _) (map_one _)

theorem mC_pow (w : W) (k : ℕ) : mC cs (w ^ k) = mC cs w ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mC_one]
  | succ k ih => rw [pow_succ, pow_succ, mC_mul, ih]

/-- the eigenspace dimension is a corank -/
theorem eigD_rank (w : W) (μ : ℂ) : RT.eigD cs w μ + (mC cs w - μ • (1 : Matrix B B ℂ)).rank = Fintype.card B := by
  set T := LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) with hT
  set b := Algebra.TensorProduct.basis ℂ (Finsupp.basisSingleOne (R := ℝ) (ι := B)) with hb
  have h1 : LinearMap.toMatrix b b (T - μ • 1) = mC cs w - μ • (1 : Matrix B B ℂ) := by
    rw [map_sub, map_smul, LinearMap.toMatrix_one, hT, hb, LinearMap.toMatrix_baseChange]; rfl
  have h2 : (mC cs w - μ • (1 : Matrix B B ℂ)).rank = Module.finrank ℂ (LinearMap.range (T - μ • 1)) := by
    rw [Matrix.rank_eq_finrank_range_toLin _ b b, ← h1, Matrix.toLin_toMatrix]
  have h3 : RT.eigD cs w μ = Module.finrank ℂ (LinearMap.ker (T - μ • 1)) := by
    unfold RT.eigD; rw [Module.End.eigenspace_def, ← hT]
  have : Module.Finite ℂ (TensorProduct ℝ ℂ (B →₀ ℝ)) := Module.Finite.of_basis b
  rw [h2, h3, add_comm, LinearMap.finrank_range_add_finrank_ker, Module.finrank_eq_card_basis b]

variable {cs}

/-- coordinates of a colour product -/
theorem prod_coord (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) (k : B) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v k =
      if χ.colour k = b then v k - 2 * CoxeterMatrix.geometricForm M (simpleRoot k) v else v k := by
  have h := F9.Bic.prod_apply' cs (F16.Glue.toF9 χ) b v
  have h' : F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b), (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := h
  rw [h', Finsupp.sub_apply]
  have h2 := map_sum (Finsupp.lapply k : (B →₀ ℝ) →ₗ[ℝ] ℝ) (fun i => (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) (Finset.univ.filter (fun i => χ.colour i = b))
  simp only [Finsupp.lapply_apply] at h2
  rw [h2]
  have e : ∀ i, ((2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) k =
      if k = i then 2 * CoxeterMatrix.geometricForm M (simpleRoot i) v else 0 := by
    intro i; rw [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply]
    by_cases hki : k = i
    · subst hki; simp
    · rw [if_neg hki, if_neg (Ne.symm hki), smul_zero]
  simp only [e, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

/-- **the trace of the bipartite Coxeter element** is `-n` plus the sum of `4 cos² (π / m)` over the pairs black, white -/
theorem trace_cox (χ : Bicolouring cs) :
    (mR cs (χ.prod true * χ.prod false)).trace = -(Fintype.card B : ℝ) +
      ∑ k ∈ univ.filter (fun i => χ.colour i = true), ∑ j ∈ univ.filter (fun i => χ.colour i = false),
        (2 * -Real.cos (Real.pi / M k j)) ^ 2 := by
  have hf : ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -Real.cos (Real.pi / M i j) :=
    F16.Glue.geometricForm_simpleRoot_simpleRoot
  have hd : ∀ k, mR cs (χ.prod true * χ.prod false) k k = -1 +
      (if χ.colour k = true then ∑ j ∈ univ.filter (fun i => χ.colour i = false), (2 * -Real.cos (Real.pi / M k j)) ^ 2 else 0) := by
    intro k
    rw [mR_apply, F16.Glue.geometricRepresentation_mul_apply, prod_coord]
    have h1 : simpleRoot k k = (1 : ℝ) := F16.Glue.simpleRoot_apply_self k
    have h2 := F16.Glue.geometricForm_simpleRoot_self (M := M) k
    by_cases hk : χ.colour k = true
    · rw [if_pos hk, if_pos hk, prod_coord, if_neg (by rw [hk]; decide), h1]
      have h := F9.Bic.prod_apply' cs (F16.Glue.toF9 χ) false (simpleRoot k)
      have h' : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot k) = simpleRoot k -
        ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = false), (2 * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k)) • simpleRoot i := h
      rw [h', map_sub, map_sum, h2, mul_sub, Finset.mul_sum]
      have e : ∀ j ∈ univ.filter (fun i => χ.colour i = false),
          2 * CoxeterMatrix.geometricForm M (simpleRoot k) ((2 * CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot k)) • simpleRoot j) =
          (2 * -Real.cos (Real.pi / M k j)) ^ 2 := by
        intro j _
        rw [map_smul, smul_eq_mul, F16.Glue.geometricForm_comm (simpleRoot j), hf]; ring
      rw [Finset.sum_congr rfl e]; ring
    · have hk' : χ.colour k = false := by simpa using hk
      rw [if_neg hk, if_neg hk, prod_coord, if_pos hk', h1, h2]; norm_num
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Finset.sum_filter]
  simp

end Mat

section Main

variable {B W : Type} [Group W] [Fintype B] [DecidableEq B] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- eigenvalues of a matrix of finite order -/
theorem root_pow {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {h : ℕ} (hA : A ^ h = 1) {r : ℂ} (hr : r ∈ A.charpoly.roots) : r ^ h = 1 := by
  have h1 : A.charpoly.eval r = 0 := (Polynomial.mem_roots'.mp hr).2
  rw [Matrix.eval_charpoly] at h1
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h1
  have h2 : A.mulVec v = r • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [← hv]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have h3 : ∀ k : ℕ, (A ^ k).mulVec v = r ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have h4 := h3 h
  rw [hA, Matrix.one_mulVec] at h4
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  have h5 := congrFun h4 i
  rw [Pi.smul_apply, smul_eq_mul] at h5
  have hi' : v i ≠ 0 := hi
  exact mul_right_cancel₀ hi' (by rw [one_mul]; exact h5.symm)

set_option maxHeartbeats 1600000 in
/-- **THEOREM (GAL).** For every finite Coxeter system with a bicolouring, `dim ker(w - μ)` depends only on the order of `μ`, for the
orders that divide `h + 2`. -/
theorem gal (χ : Bicolouring cs) : RT.GAL cs χ.order := by
  intro w μ ν hμ hμν
  set h := χ.order with hh
  have hpos : 0 < h := orderOf_pos _
  have hMne : ∀ i j, M i j ≠ 0 := F16.Glue.coxeterMatrix_ne_zero cs
  obtain ⟨L, hL0, hhL, h2L, hmL⟩ : ∃ L : ℕ, L ≠ 0 ∧ h ∣ L ∧ h + 2 ∣ L ∧ ∀ i j, 2 * M i j ∣ L := by
    refine ⟨h * (h + 2) * (2 * ∏ p : B × B, M p.1 p.2), mul_ne_zero (mul_ne_zero hpos.ne' (by omega)) (mul_ne_zero two_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun p _ => hMne _ _)), ⟨(h + 2) * (2 * ∏ p : B × B, M p.1 p.2), by ring⟩,
      ⟨h * (2 * ∏ p : B × B, M p.1 p.2), by ring⟩, fun i j => ?_⟩
    exact Dvd.dvd.mul_left (mul_dvd_mul_left 2 (Finset.dvd_prod_of_mem (fun p : B × B => M p.1 p.2) (Finset.mem_univ (i, j)))) _
  have : NeZero L := ⟨hL0⟩
  set N := orderOf μ with hN
  have hNh : N ∣ h + 2 := orderOf_dvd_of_pow_eq_one hμ
  have hN0 : 0 < N := Nat.pos_of_dvd_of_pos hNh (by omega)
  have : NeZero (orderOf μ) := ⟨hN0.ne'⟩
  obtain ⟨a, -, ha⟩ := (IsPrimitiveRoot.orderOf μ).eq_pow_of_pow_eq_one (ξ := ν) (by rw [← hN, hμν]; exact pow_orderOf_eq_one ν)
  have haN : a.Coprime N := by
    rw [← (IsPrimitiveRoot.orderOf μ).pow_iff_coprime hN0 a, ha, ← hN, hμν]; exact IsPrimitiveRoot.orderOf ν
  obtain ⟨u, huL, hu1, hua⟩ := exists_unit hNh haN hL0 hhL (hNh.trans h2L)
  obtain ⟨K, _, _, _, ⟨ι⟩⟩ := exists_field L
  obtain ⟨σ, hσ⟩ := exists_aut K huL
  choose x hx hxσ using fun i j => exists_cosK (L := L) ι hσ (hMne i j) (hmL i j)
  obtain ⟨μK, hμK, hμι⟩ := exists_lift (L := L) ι (x := μ) (by
    obtain ⟨k, hk⟩ := h2L; rw [hk, pow_mul, hμ, one_pow])
  have hνι : ι (σ μK) = ν := by
    rw [hσ _ hμK, map_pow, hμι, ← ha]
    exact pow_eq_pow_of_modEq hua (pow_orderOf_eq_one μ)
  have hsymm : ∀ i j, x i j = x j i := fun i j => ι.injective (by rw [hx, hx, M.symmetric])
  have hdiag : ∀ i, x i i = 2 := fun i => ι.injective (by rw [hx, M.diagonal, map_ofNat]; simp)
  set S : B → Matrix B B (K) := fun i => Matrix.of fun j k => (if j = k then 1 else 0) - (if j = i then x i k else 0) with hS
  have hSa : ∀ i j k, S i j k = (if j = k then 1 else 0) - (if j = i then x i k else 0) := fun _ _ _ => rfl
  have hSι : ∀ i, (S i).map ι = mC cs (cs.simple i) := by
    intro i; ext j k
    rw [mC, Matrix.map_apply, Matrix.map_apply, mR_apply, F16.Glue.geometricRepresentation_simple_apply,
      F16.Glue.geometricForm_simpleRoot_simpleRoot, hSa, map_sub]
    rw [Finsupp.sub_apply, Finsupp.smul_apply]
    have e1 : ∀ p q : B, (simpleRoot p : B →₀ ℝ) q = if q = p then 1 else 0 := by
      intro p q; simp [simpleRoot, Finsupp.single_apply, eq_comm]
    rw [e1, e1]
    by_cases h2 : j = i
    · rw [if_pos h2, if_pos h2, hx]; by_cases h1 : j = k <;> simp [h1]
    · rw [if_neg h2, if_neg h2]; by_cases h1 : j = k <;> simp [h1]
  have hKmat : ∀ g : W, ∃ A : Matrix B B (K), A.map ι = mC cs g ∧ ∀ d : B → K,
      (∀ i, Matrix.diagonal d * (S i).map σ = S i * Matrix.diagonal d) → Matrix.diagonal d * A.map σ = A * Matrix.diagonal d := by
    intro g
    refine cs.simple_induction_left (p := fun g => ∃ A : Matrix B B (K), A.map ι = mC cs g ∧ ∀ d : B → K,
      (∀ i, Matrix.diagonal d * (S i).map σ = S i * Matrix.diagonal d) → Matrix.diagonal d * A.map σ = A * Matrix.diagonal d) g ?_ ?_
    · refine ⟨1, by rw [mC_one]; exact Matrix.map_one _ (map_zero _) (map_one _), fun d _ => ?_⟩
      rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]
    · rintro g i ⟨A, hA1, hA2⟩
      refine ⟨S i * A, by rw [Matrix.map_mul, hSι, hA1, mC_mul], fun d hd => ?_⟩
      rw [Matrix.map_mul, ← mul_assoc, hd i, mul_assoc, hA2 d hd, mul_assoc]
  obtain ⟨C, hC, -⟩ := hKmat (χ.prod true * χ.prod false)
  have hfixT : σ C.trace = C.trace := by
    have h1 : ι C.trace = (mC cs (χ.prod true * χ.prod false)).charpoly.roots.sum := by
      rw [← Matrix.trace_eq_sum_roots_charpoly, ← hC]
      simp [Matrix.trace, map_sum]
    have h2 : ∀ r ∈ (mC cs (χ.prod true * χ.prod false)).charpoly.roots, r ^ h = 1 := fun r hr =>
      root_pow (by rw [← mC_pow, hh, Bicolouring.order, pow_orderOf_eq_one, mC_one]) hr
    have h3 : ∀ s : Multiset ℂ, (∀ r ∈ s, r ^ h = 1) → ∃ y : K, ι y = s.sum ∧ σ y = y := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; exact ⟨0, by simp, by simp⟩
      | cons r s ih =>
        intro hs
        obtain ⟨y, hy1, hy2⟩ := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
        have hr := hs r (Multiset.mem_cons_self r s)
        obtain ⟨z, hz1, hz2⟩ := exists_lift (L := L) ι (x := r) (by obtain ⟨k, hk⟩ := hhL; rw [hk, pow_mul, hr, one_pow])
        refine ⟨z + y, by rw [map_add, hz2, hy1, Multiset.sum_cons], ?_⟩
        rw [map_add, hy2, hσ z hz1]
        congr 1
        apply ι.injective
        rw [map_pow, hz2]
        conv_rhs => rw [← pow_one r]
        exact pow_eq_pow_of_modEq hu1 hr
    obtain ⟨y, hy1, hy2⟩ := h3 _ h2
    have h4 : C.trace = y := ι.injective (h1.trans hy1.symm)
    rw [h4, hy2]
  set P := univ.filter (fun i => χ.colour i = true) with hP
  set Q := univ.filter (fun i => χ.colour i = false) with hQ
  have htr : C.trace = -(Fintype.card B : K) + ∑ k ∈ P, ∑ j ∈ Q, x k j ^ 2 := by
    apply ι.injective
    have h1 : ι C.trace = (((mR cs (χ.prod true * χ.prod false)).trace : ℝ) : ℂ) := by
      have : ι C.trace = (C.map ι).trace := by simp [Matrix.trace, map_sum]
      rw [this, hC, mC]; simp [Matrix.trace]
    rw [h1, trace_cox χ]
    simp only [map_add, map_neg, map_natCast, map_sum, map_pow, hx]
    push_cast; rfl
  have hsum : ∑ p ∈ P ×ˢ Q, (2 * -Real.cos (Real.pi * u / M p.1 p.2)) ^ 2 = ∑ p ∈ P ×ˢ Q, (2 * -Real.cos (Real.pi / M p.1 p.2)) ^ 2 := by
    have h1 := hfixT
    rw [htr, map_add, map_neg, map_natCast, add_right_inj, map_sum] at h1
    have h2 := congrArg ι h1
    simp only [map_sum, map_pow, hx, hxσ] at h2
    rw [Finset.sum_product, Finset.sum_product]
    exact_mod_cast h2
  have hPQ : ∀ i j, χ.colour i ≠ χ.colour j → i ≠ j := fun i j h h' => h (h' ▸ rfl)
  have hM2 : ∀ i j, i ≠ j → 2 ≤ M i j := fun i j hij => by
    have h1 := hMne i j; have h2 := M.off_diagonal i j hij; omega
  have huM : ∀ i j, u.Coprime (M i j) := fun i j => Nat.Coprime.of_dvd_right ((Dvd.intro_left 2 rfl).trans (hmL i j)) huL
  have hterm : ∀ i ∈ P, ∀ j ∈ Q, (2 * -Real.cos (Real.pi * u / M i j)) ^ 2 = (2 * -Real.cos (Real.pi / M i j)) ^ 2 := by
    have h1 := (Finset.sum_eq_sum_iff_of_le (fun p hp => by
      rw [Finset.mem_product, hP, hQ, Finset.mem_filter, Finset.mem_filter] at hp
      have h2 := cos_sq_le (hM2 p.1 p.2 (hPQ _ _ (by rw [hp.1.2, hp.2.2]; decide))) (huM p.1 p.2)
      nlinarith)).mp hsum
    exact fun i hi j hj => h1 (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)
  have hsq : ∀ i j, σ (x i j) ^ 2 = x i j ^ 2 := by
    have h1 : ∀ i ∈ P, ∀ j ∈ Q, σ (x i j) ^ 2 = x i j ^ 2 := fun i hi j hj => ι.injective (by
      rw [map_pow, map_pow, hx, hxσ]; exact_mod_cast hterm i hi j hj)
    intro i j
    by_cases hij : i = j
    · subst hij; rw [hdiag, map_ofNat]
    by_cases hc : χ.colour i = χ.colour j
    · have h2 := F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hij hc
      have h3 : x i j = 0 := ι.injective (by rw [hx, h2]; simp)
      rw [h3, map_zero]
    · cases hi : χ.colour i with
      | true => exact h1 i (by simp [hP, hi]) j (by simp only [hQ, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hi] at hc; cases hj : χ.colour j <;> simp_all)
      | false =>
        rw [hsymm]
        exact h1 j (by simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hi] at hc; cases hj : χ.colour j <;> simp_all) i (by simp [hQ, hi])
  have hsgn : ∀ i j, σ (x i j) = x i j ∨ σ (x i j) = -x i j := fun i j => sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i j)
  classical
  let r : B → B → ℝ := fun i j => if σ (x i j) = x i j then 1 else -1
  obtain ⟨d, hd1, hd2⟩ := exists_sign (F16.Glue.coxeterGraph_isAcyclic cs) χ.colour (fun i j hij hc => by
      obtain ⟨h1, h2⟩ := F36.Glue.coxeterGraph_adj_iff.mp hij
      exact h2 (F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ h1 hc)) r
    (fun i j => by simp only [r]; split_ifs <;> simp) (fun i j => by simp only [r, hsymm i j])
  let e : B → K := fun i => if d i = 1 then 1 else -1
  have he : ∀ i, e i * e i = 1 := fun i => by simp only [e]; split_ifs <;> norm_num
  have hrel : ∀ i j, e i * σ (x i j) = x i j * e j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [hdiag, map_ofNat, mul_comm]
    by_cases hm : M i j = 2
    · have h3 : x i j = 0 := ι.injective (by rw [hx, hm]; simp)
      rw [h3, map_zero, mul_zero, zero_mul]
    have h1 := hd2 i j (F36.Glue.coxeterGraph_adj_iff.mpr ⟨hij, hm⟩)
    by_cases h2 : σ (x i j) = x i j
    · have h3 : r i j = 1 := if_pos h2
      rw [h3] at h1
      rw [h2, mul_comm]; congr 1
      simp only [e]
      rcases hd1 i with h4 | h4 <;> rcases hd1 j with h5 | h5 <;> rw [h4, h5] at h1 ⊢ <;> norm_num at h1
    · have h3 : r i j = -1 := if_neg h2
      rw [h3] at h1
      rw [(hsgn i j).resolve_left h2]
      have h6 : e i = -e j := by
        simp only [e]
        rcases hd1 i with h4 | h4 <;> rcases hd1 j with h5 | h5 <;> rw [h4, h5] at h1 ⊢ <;> first | (exfalso; norm_num at h1; done) | norm_num
      rw [h6]; ring
  have hSd : ∀ i, Matrix.diagonal e * (S i).map σ = S i * Matrix.diagonal e := by
    intro i; ext j k
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, hSa, map_sub, mul_sub, sub_mul]
    congr 1
    · by_cases h1 : j = k <;> simp [h1]
    · by_cases h1 : j = i
      · subst h1; simp only [if_true]; exact hrel j k
      · simp [h1]
  obtain ⟨A, hA1, hA2⟩ := hKmat w
  have hA := hA2 e hSd
  have hdet : IsUnit (Matrix.diagonal e).det := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ h0 => by have := he i; rw [h0] at this; simp at this).isUnit
  have r0 : ∀ t : K, (mC cs w - ι t • (1 : Matrix B B ℂ)).rank = (A - t • (1 : Matrix B B (K))).rank := by
    intro t
    rw [← rank_map_field ι, ← hA1]
    congr 1
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have r1 : (A - μK • (1 : Matrix B B (K))).rank = (A - σ μK • (1 : Matrix B B (K))).rank := by
    rw [← rank_map_field σ, ← Matrix.rank_mul_eq_right_of_isUnit_det (Matrix.diagonal e) _ hdet,
      ← Matrix.rank_mul_eq_left_of_isUnit_det (Matrix.diagonal e) (A - σ μK • (1 : Matrix B B (K))) hdet]
    congr 1
    have h1 : (A - μK • (1 : Matrix B B (K))).map σ = A.map σ - σ μK • (1 : Matrix B B (K)) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, mul_sub, sub_mul, hA]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  have e1 := eigD_rank cs w μ
  have e2 := eigD_rank cs w ν
  rw [← hμι, r0, r1, ← r0, hνι] at e1
  rw [← hμι] at *
  omega

end Main

end C86

end

section

set_option linter.unusedSectionVars false

open Module F16 NCCount

open scoped RealInnerProductSpace TensorProduct

namespace C86

abbrev EV (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- a positive definite symmetric form is the standard scalar product in suitable coordinates -/
theorem exists_isometry {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (F : LinearMap.BilinForm ℝ E)
    (hs : ∀ x y, F x y = F y x) (hp : ∀ x, x ≠ 0 → 0 < F x x) {n : ℕ} (hn : finrank ℝ E = n) :
    ∃ φ : E ≃ₗ[ℝ] EV n, ∀ x y, ⟪φ x, φ y⟫ = F x y := by
  let core : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => F x y
      conj_inner_symm := fun x y => by simpa using hs y x
      re_inner_nonneg := fun x => by
        by_cases h : x = 0
        · subst h; simp
        · simpa using (hp x h).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x h => by
        by_contra h0
        exact (hp x h0).ne' h }
  let _ : NormedAddCommGroup E := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ E := InnerProductSpace.ofCore core.toCore
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
  exact ⟨b.repr.toLinearEquiv, fun x y => b.repr.inner_map_map x y⟩

section Tr

variable {B W : Type} [Group W] [Fintype B] [DecidableEq B] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- the geometric representation as a group of isometries of a Euclidean space -/
structure Rlz (n : ℕ) where
  φ : (B →₀ ℝ) ≃ₗ[ℝ] EV n
  f : W →* (EV n ≃ₗᵢ[ℝ] EV n)
  inner : ∀ x y, ⟪φ x, φ y⟫ = CoxeterMatrix.geometricForm M x y
  apply : ∀ w v, f w (φ v) = φ (F16.CoxeterSystem.geometricRepresentation cs w v)

theorem exists_real : Nonempty (Rlz cs (Fintype.card B)) := by
  obtain ⟨φ, hφ⟩ := exists_isometry (CoxeterMatrix.geometricForm M) (F16.Glue.geometricForm_comm (M := M))
    (fun x hx => F16.Glue.geometricForm_pos cs x hx) (n := Fintype.card B) (by simp)
  let σ := F16.CoxeterSystem.geometricRepresentation cs
  let l : W → (EV (Fintype.card B) ≃ₗ[ℝ] EV (Fintype.card B)) := fun w =>
    LinearEquiv.ofLinear (φ.toLinearMap ∘ₗ σ w ∘ₗ φ.symm.toLinearMap) (φ.toLinearMap ∘ₗ σ w⁻¹ ∘ₗ φ.symm.toLinearMap)
      (LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.id_apply]
        rw [F16.Glue.geometricRepresentation_apply_inv_apply, LinearEquiv.apply_symm_apply])
      (LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.id_apply]
        rw [F16.Glue.geometricRepresentation_inv_apply_apply, LinearEquiv.apply_symm_apply])
  have hl : ∀ w x, l w x = φ (σ w (φ.symm x)) := fun w x => rfl
  have hi : ∀ w x y, ⟪l w x, l w y⟫ = ⟪x, y⟫ := fun w x y => by
    rw [hl, hl, hφ, F16.Glue.geometricForm_geometricRepresentation, ← hφ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let f : W →* (EV (Fintype.card B) ≃ₗᵢ[ℝ] EV (Fintype.card B)) := MonoidHom.mk' (fun w => (l w).isometryOfInner (hi w)) (fun a b =>
    LinearIsometryEquiv.ext fun x => by
      change l (a * b) x = l a (l b x)
      rw [hl, hl, hl, LinearEquiv.symm_apply_apply, F16.Glue.geometricRepresentation_mul_apply])
  exact ⟨⟨φ, f, hφ, fun w v => by change l w (φ v) = _; rw [hl, LinearEquiv.symm_apply_apply]⟩⟩

variable {cs} {n : ℕ} (R : Rlz cs n)

theorem Rlz.inj : Function.Injective R.f := fun a b h => F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => R.φ.injective (by
  rw [← R.apply, ← R.apply, h]))

/-- the image group -/
noncomputable abbrev Rlz.G : Subgroup (EV n ≃ₗᵢ[ℝ] EV n) := R.f.range

noncomputable def Rlz.e : W ≃* R.G := MonoidHom.ofInjective R.inj

theorem Rlz.e_val (w : W) : (R.e w).1 = R.f w := rfl

theorem Rlz.simple (i : B) : IsReflIn (R.φ (simpleRoot i)) (R.f (cs.simple i)) := by
  refine ⟨fun h => F16.Glue.simpleRoot_ne_zero (B := B) i ((map_eq_zero_iff R.φ R.φ.injective).mp h), fun x => ?_⟩
  obtain ⟨v, rfl⟩ := R.φ.surjective x
  rw [R.apply, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, R.inner, R.inner, F16.Glue.geometricForm_simpleRoot_self, div_one]

theorem Rlz.refl_iff (t : W) : IsRefl (R.f t) ↔ cs.IsReflection t := by
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨β, rfl⟩ := R.φ.surjective a
    have h1 : ∀ v, F16.CoxeterSystem.geometricRepresentation cs t v = v - (2 * CoxeterMatrix.geometricForm M β v / CoxeterMatrix.geometricForm M β β) • β := by
      intro v; apply R.φ.injective
      rw [← R.apply, h, R.inner, R.inner, map_sub, map_smul]
    have h2 : F48.reflLength cs t ≤ 1 := by
      rw [F48.RlApi.reflLength_eq_finrank]
      refine le_trans (Submodule.finrank_mono (t := Submodule.span ℝ {β}) ?_) ((finrank_span_le_card ({β} : Set (B →₀ ℝ))).trans (by simp))
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.sub_apply, LinearMap.id_apply, h1, sub_sub_cancel_left, ← neg_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self β)
    have h3 : F48.reflLength cs t ≠ 0 := by
      intro h0
      have h4 := (F48.RlApi.reflLength_eq_zero_iff cs t).mp h0
      have h5 := h1 β
      have hβ : β ≠ 0 := fun h => ha (by rw [h, map_zero])
      have hp := F16.Glue.geometricForm_pos cs β hβ
      rw [h4, F16.Glue.geometricRepresentation_one_apply, mul_div_assoc, div_self hp.ne', eq_comm, sub_eq_self, smul_eq_zero] at h5
      rcases h5 with h5 | h5
      · norm_num at h5
      · exact hβ h5
    obtain ⟨ts, l1, l2, l3⟩ := F48.RlApi.exists_list_reflLength cs t
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp (l1.trans (by omega : F48.reflLength cs t = 1))
    rw [List.prod_singleton] at l3
    rw [← l3]; exact l2 r (List.mem_singleton_self r)
  · rintro ⟨w, i, rfl⟩
    rw [map_mul, map_mul, map_inv]
    exact isRefl_conj _ _ ⟨_, R.simple i⟩

theorem Rlz.len (w : W) : refLen R.G (R.e w) = F48.reflLength cs w := by
  unfold refLen F48.reflLength
  congr 1; ext k; constructor
  · rintro ⟨l, h1, h2, h3⟩
    refine ⟨l.map R.e.symm, by simpa using h1, fun t ht => ?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      rw [← R.refl_iff, ← R.e_val, MulEquiv.apply_symm_apply]; exact h2 s hs
    · rw [← map_list_prod, h3, MulEquiv.symm_apply_apply]
  · rintro ⟨l, h1, h2, h3⟩
    refine ⟨l.map R.e, by simpa using h1, fun t ht => ?_, by rw [← map_list_prod, h3]⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact (R.refl_iff s).mpr (h2 s hs)

theorem Rlz.irr (hI : IsIrreducible M) : IsFinIrrRefl R.G := by
  have hin : ∀ i j, ⟪R.φ (simpleRoot i), R.φ (simpleRoot j)⟫ = -Real.cos (Real.pi / M i j) := fun i j => by
    rw [R.inner]; exact F16.Glue.geometricForm_simpleRoot_simpleRoot i j
  have hspan : ∀ E : Submodule ℝ (EV n), (∀ i, R.φ (simpleRoot i) ∈ E) → E = ⊤ := by
    intro E h
    rw [eq_top_iff]; intro x _
    obtain ⟨v, rfl⟩ := R.φ.surjective x
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact E.add_mem (ha trivial) (hb trivial)
    | single i t =>
      have : (Finsupp.single i t : B →₀ ℝ) = t • simpleRoot i := by simp [simpleRoot]
      rw [this, map_smul]; exact E.smul_mem _ (h i)
  refine ⟨Finite.of_surjective R.e R.e.surjective, le_antisymm ?_ ?_, ?_, ?_⟩
  · rw [Subgroup.closure_le]; exact fun g hg => hg.1
  · rintro _ ⟨w, rfl⟩
    have h1 : w ∈ Subgroup.closure (Set.range cs.simple) := by rw [cs.subgroup_closure_range_simple]; trivial
    have h2 := Subgroup.mem_map_of_mem R.f h1
    rw [MonoidHom.map_closure] at h2
    refine Subgroup.closure_mono ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨⟨_, rfl⟩, _, R.simple i⟩
  · obtain ⟨i⟩ := hI.1
    exact ⟨R.φ (simpleRoot i), 0, (R.simple i).1⟩
  · intro E hE
    by_cases h : ∃ i, R.φ (simpleRoot i) ∈ E
    · right
      obtain ⟨i, hi⟩ := h
      refine hspan E fun j => ?_
      obtain ⟨p⟩ := hI.2.preconnected i j
      induction p with
      | nil => exact hi
      | cons hadj p ih =>
        rename_i a b c
        refine ih ?_
        obtain ⟨h1, h2⟩ := F36.Glue.coxeterGraph_adj_iff.mp hadj
        have h3 := hE _ ⟨cs.simple b, rfl⟩ _ hi
        rw [(R.simple b).2, hin, hin, M.diagonal] at h3
        have h4 := E.sub_mem hi h3
        rw [sub_sub_cancel] at h4
        have hm := F16.Glue.coxeterMatrix_ne_zero cs b a
        have hm1 := M.off_diagonal b a (Ne.symm h1)
        have hm2 : M b a ≠ 2 := by rw [M.symmetric]; exact h2
        have hm3 : (3 : ℝ) ≤ M b a := by exact_mod_cast (by omega : 3 ≤ M b a)
        have hc : 0 < Real.cos (Real.pi / M b a) := by
          refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
          · have : 0 < Real.pi / M b a := by have := Real.pi_pos; positivity
            have := Real.pi_pos; linarith
          · rw [div_lt_iff₀ (by linarith)]; have := Real.pi_pos; nlinarith
        refine (E.smul_mem_iff ?_).mp h4
        simp only [Nat.cast_one, div_one, Real.cos_pi]
        norm_num; exact hc.ne'
    · left
      push Not at h
      rw [eq_bot_iff]; intro x hx
      have h1 : ∀ i, ⟪R.φ (simpleRoot i), x⟫ = 0 := by
        intro i
        by_contra h0
        have h2 := E.sub_mem hx (hE _ ⟨cs.simple i, rfl⟩ x hx)
        rw [(R.simple i).2, sub_sub_cancel] at h2
        refine h i ((E.smul_mem_iff ?_).mp h2)
        rw [hin, M.diagonal]; simp [h0]
      have h2 := hspan (LinearMap.ker (innerₛₗ ℝ x)) fun i => by
        rw [LinearMap.mem_ker]; change ⟪x, _⟫ = 0; rw [real_inner_comm]; exact h1 i
      have h3 : x ∈ LinearMap.ker (innerₛₗ ℝ x) := by rw [h2]; trivial
      rw [LinearMap.mem_ker] at h3
      exact inner_self_eq_zero.mp h3

theorem ofFn_get {α β : Type*} (g : α → β) (l : List α) : ∀ (k : ℕ) (h : k = l.length), List.ofFn (fun i : Fin k => g (l.get (Fin.cast h i))) = l.map g := by
  rintro _ rfl
  rw [← List.ofFn_getElem_eq_map]; rfl

theorem ncp {α β : Type*} [DecidableEq α] [Monoid β] (f : α → β) (l : List α) (hl : l.Nodup) : ∀ (s : Finset α) (_ : l.toFinset = s) (comm), s.noncommProd f comm = (l.map f).prod := by
  rintro _ rfl comm; exact Finset.noncommProd_toFinset l f comm hl

/-- an order of the simple reflections with product `c` -/
theorem exists_order (χ : Bicolouring cs) (k : ℕ) (hk : k = Fintype.card B) :
    ∃ e : Fin k ≃ B, (List.ofFn fun i => cs.simple (e i)).prod = χ.prod true * χ.prod false := by
  set l1 := (Finset.univ.filter fun i => χ.colour i = true).toList with h1
  set l2 := (Finset.univ.filter fun i => χ.colour i = false).toList with h2
  have nd : (l1 ++ l2).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [h1, h2, Finset.mem_toList, Finset.mem_filter] at ha hb
    rw [ha.2] at hb; exact absurd hb.2 (by decide)
  have hall : ∀ x, x ∈ l1 ++ l2 := by
    intro x; simp only [h1, h2, List.mem_append, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    cases χ.colour x <;> simp
  let e0 : Fin (l1 ++ l2).length ≃ B := List.Nodup.getEquivOfForallMemList _ nd hall
  have hc : k = (l1 ++ l2).length := by rw [hk, ← Fintype.card_congr e0, Fintype.card_fin]
  refine ⟨(finCongr hc).trans e0, ?_⟩
  have h3 := ofFn_get cs.simple (l1 ++ l2) k hc
  refine Eq.trans (congrArg List.prod h3) ?_
  rw [List.map_append, List.prod_append]
  have a1 : χ.prod true = (l1.map cs.simple).prod := ncp cs.simple l1 (Finset.nodup_toList _) _ (Finset.toList_toFinset _) _
  have a2 : χ.prod false = (l2.map cs.simple).prod := ncp cs.simple l2 (Finset.nodup_toList _) _ (Finset.toList_toFinset _) _
  rw [a1, a2]

theorem Rlz.cox (hn : n = Fintype.card B) (χ : Bicolouring cs) : IsCoxeterElt R.G (R.e (χ.prod true * χ.prod false)) := by
  obtain ⟨e, he⟩ := exists_order χ (finrank ℝ (EV n)) (by rw [finrank_euclideanSpace, Fintype.card_fin, hn])
  let α : Basis (Fin (finrank ℝ (EV n))) ℝ (EV n) := ((Finsupp.basisSingleOne (R := ℝ) (ι := B)).map R.φ).reindex e.symm
  have hα : ∀ i, α i = R.φ (simpleRoot (e i)) := fun i => by simp [α, simpleRoot]
  refine ⟨α, fun i => R.e (cs.simple (e i)), fun i => ?_, fun i => ?_, fun i j hij => ?_, ?_, ?_⟩
  · rw [hα, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, R.inner, F16.Glue.geometricForm_simpleRoot_self]; norm_num
  · rw [hα]; exact R.simple (e i)
  · rw [hα, hα, R.inner, F16.Glue.geometricForm_simpleRoot_simpleRoot, ← map_mul, MulEquiv.orderOf_eq, F16.Glue.orderOf_simple_mul_simple]
  · rw [eq_top_iff]; intro g _
    obtain ⟨w, rfl⟩ := R.e.surjective g
    have h1 : w ∈ Subgroup.closure (Set.range cs.simple) := by rw [cs.subgroup_closure_range_simple]; trivial
    have h2 := Subgroup.mem_map_of_mem R.e.toMonoidHom h1
    rw [MonoidHom.map_closure] at h2
    refine Subgroup.closure_mono ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm i, by simp⟩
  · rw [← he, map_list_prod, List.map_ofFn]; rfl

/-- the eigenspaces agree -/
theorem Rlz.eig (c w : W) (m v h : ℕ) (hh : orderOf c = h) :
    finrank ℂ (eigenE R.G (R.e c) (R.e w) m v) = RT.eigD cs w (Complex.exp (2 * Real.pi * Complex.I * v / (m * h))) := by
  let Φ : (ℂ ⊗[ℝ] (B →₀ ℝ)) ≃ₗ[ℂ] (ℂ ⊗[ℝ] EV n) := LinearEquiv.baseChange ℝ ℂ _ _ R.φ
  have h1 : ∀ x, cx R.G (R.e w) (Φ x) = Φ (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul z x =>
      change z ⊗ₜ[ℝ] (R.f w (R.φ x)) = z ⊗ₜ[ℝ] (R.φ _)
      rw [R.apply]
  have h2 : (theta m (orderOf (R.e c))) ^ v = Complex.exp (2 * Real.pi * Complex.I * v / (m * h)) := by
    rw [theta, ← Complex.exp_nat_mul, MulEquiv.orderOf_eq, hh]; congr 1; ring
  unfold RT.eigD
  rw [← LinearEquiv.finrank_map_eq Φ]
  suffices he : eigenE R.G (R.e c) (R.e w) m v = Submodule.map (Φ : (ℂ ⊗[ℝ] (B →₀ ℝ)) →ₗ[ℂ] (ℂ ⊗[ℝ] EV n))
      (Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)) (Complex.exp (2 * Real.pi * Complex.I * v / (m * h)))) by
    rw [he]
  ext y
  obtain ⟨x, rfl⟩ := Φ.surjective y
  unfold eigenE
  rw [h2, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, h1, ← map_smul, ← map_sub, LinearEquiv.map_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h; exact ⟨x, Module.End.mem_eigenspace_iff.mpr h, rfl⟩
  · rintro ⟨x', hx', h⟩
    have : x' = x := Φ.injective h
    subst this; exact Module.End.mem_eigenspace_iff.mp hx'

/-- the dictionary for the tuples -/
noncomputable def Rlz.pk (m : ℕ) : ((Fin m → W) × Set W) ≃ PreP R.G m where
  toFun p := (R.e '' p.2, fun i => R.e (p.1 i))
  invFun a := (fun i => R.e.symm (a.2 i), R.e.symm '' a.1)
  left_inv p := by simp [Set.image_image]
  right_inv a := by simp [Set.image_image]

theorem Rlz.pk_fst (m : ℕ) (p : (Fin m → W) × Set W) : (R.pk m p).1 = R.e '' p.2 := rfl

theorem Rlz.pk_snd (m : ℕ) (p : (Fin m → W) × Set W) (i : Fin m) : (R.pk m p).2 i = R.e (p.1 i) := rfl

theorem Rlz.rev (m : ℕ) (p : (Fin m → W) × Set W) : revProd (R.pk m p).2 = R.e (RT.rpr p.1) := by
  unfold revProd RT.rpr
  rw [map_list_prod, List.map_reverse, List.map_ofFn]; rfl

theorem Rlz.coset_eq (u x : W) : coset R.G (R.e u) (R.e x) = R.e '' {v | u⁻¹ * v ∈ RT.Par cs x} := by
  have h1 : ∀ t : W, (∀ v : EV n, (R.e x).1 v = v → (R.e t).1 v = v) ↔ t ∈ RT.Par cs x := by
    intro t
    constructor
    · intro h v hv
      have h2 := h (R.φ v) (by rw [R.e_val, R.apply]; exact congrArg R.φ hv)
      rw [R.e_val, R.apply] at h2; exact R.φ.injective h2
    · intro h y hy
      obtain ⟨v, rfl⟩ := R.φ.surjective y
      rw [R.e_val, R.apply] at hy ⊢
      exact congrArg R.φ (h v (R.φ.injective hy))
  ext g
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨t, rfl⟩ := R.e.surjective t
    refine ⟨u * t, ?_, map_mul _ _ _⟩
    change u⁻¹ * (u * t) ∈ RT.Par cs x
    rw [inv_mul_cancel_left]; exact (h1 t).mp ht
  · rintro ⟨v, hv, rfl⟩
    exact ⟨R.e (u⁻¹ * v), (h1 _).mpr hv, by rw [← map_mul, mul_inv_cancel_left]⟩

theorem Rlz.park (hn : n = Fintype.card B) (χ : Bicolouring cs) (m : ℕ) (p : (Fin m → W) × Set W) :
    R.pk m p ∈ Park R.G (R.e (RT.cox χ)) m ↔ RT.IsPark cs χ p := by
  subst hn
  unfold Park RT.IsPark
  have h1 : (revProd (R.pk m p).2)⁻¹ * R.e (RT.cox χ) = R.e (RT.Kx χ p.1) := by
    rw [R.rev, ← map_inv, ← map_mul]; rfl
  rw [Set.mem_setOf_eq, h1, and_comm, R.len, F48.Ncc.reflLength_cox, finrank_euclideanSpace, Fintype.card_fin, add_comm]
  refine and_congr ?_ ?_
  · simp only [R.pk_snd, R.len]
  · rw [R.e.surjective.exists]
    refine exists_congr fun u => ?_
    rw [R.coset_eq, R.pk_fst]
    exact (Set.image_injective.mpr R.e.injective).eq_iff

theorem Rlz.rot (χ : Bicolouring cs) (k : ℕ) (p : (Fin (k + 1) → W) × Set W) :
    R.pk (k + 1) (RT.prot χ p) = rho R.G (R.e (RT.cox χ)) (R.pk (k + 1) p) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · rw [R.pk_fst]; ext g; constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨R.e (v * p.1 0), ⟨_, hv, rfl⟩, by rw [R.pk_snd, ← map_inv, ← map_mul, mul_inv_cancel_right]⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨v * (p.1 0)⁻¹, ?_, by rw [R.pk_snd, ← map_inv, ← map_mul]⟩
      change v * (p.1 0)⁻¹ * p.1 0 ∈ p.2
      rwa [inv_mul_cancel_right]
  · rw [R.pk_snd]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [rho, Fin.snoc_last, R.pk_snd, RT.prot, Fin.val_last, lt_irrefl, dite_false]
      rw [map_mul, map_mul, map_inv]
    · simp only [rho, Fin.snoc_castSucc, Fin.tail, R.pk_snd, RT.prot, Fin.val_castSucc]
      rw [dif_pos (by omega)]; rfl

theorem Rlz.wact (w : W) (m : ℕ) (p : (Fin m → W) × Set W) : R.pk m (RT.wact w p) = act R.G (R.e w) (R.pk m p) := by
  refine Prod.ext ?_ rfl
  rw [R.pk_fst]; ext g; constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨R.e (w⁻¹ * v), ⟨_, hv, rfl⟩, by rw [← map_mul, mul_inv_cancel_left]⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨w * v, ?_, map_mul _ _ _⟩
    change w⁻¹ * (w * v) ∈ p.2
    rwa [inv_mul_cancel_left]

theorem nc (hI : IsIrreducible M) (χ : Bicolouring cs) : RT.NC cs χ (RT.eigD cs) := by
  obtain ⟨R⟩ := exists_real cs
  intro m hm v w
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.out
  have h1 := unit_NCFULL _ R.G (R.e (RT.cox χ)) k (R.irr hI) (R.cox rfl χ) (R.e w) v
  have h2 : orderOf (R.e (RT.cox χ)) = χ.order := MulEquiv.orderOf_eq R.e _
  rw [R.eig (RT.cox χ) w (k + 1) v χ.order rfl, h2] at h1
  refine Eq.trans ?_ h1
  unfold RT.parkFix
  refine Nat.card_congr ((R.pk (k + 1)).subtypeEquiv fun p => ?_)
  refine and_congr (R.park rfl χ (k + 1) p).symm ?_
  have h3 : ∀ j : ℕ, R.pk (k + 1) ((RT.prot χ)^[j] p) = (rho R.G (R.e (RT.cox χ)))^[j] (R.pk (k + 1) p) := fun j =>
    Function.Semiconj.iterate_right (f := R.pk (k + 1)) (fun q => R.rot χ k q) j p
  rw [← h3, ← R.wact]
  exact (R.pk (k + 1)).injective.eq_iff.symm

end Tr

end C86

end

section

open Finset F16 F18

namespace C86

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- **THEOREM (Conjecture 8.6 of arXiv 2607.04999, the printed form, with no hypothesis).** For every finite irreducible Coxeter
system with a bicolouring, every power `R^k` of the rotation, every `w`, and every root of unity `μ` with the order of `R^k` in the
dihedral group of order `2 (h + 2)`: the trace of `R^k w` on the top reduced homology of the cluster parking function complex is
`(-1)^n (-h - 1)^(dim ker(w - μ))`. -/
theorem conj86_full (Q : F18.CoxFactor) (k : ℕ) (w : Q.G) (μ : ℂ)
    (hμ : orderOf μ = (Q.chi.order + 2) / Nat.gcd (Q.chi.order + 2) k) :
    (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v).1 = (F16.Rx Q.chi)^[k] (act Q.cs w v.1)) ∧
    ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v).1 = (F16.Rx Q.chi)^[k] (act Q.cs w v.1)) →
      (∃ φ, LTJ.Induced Q g φ) ∧ ∀ φ, LTJ.Induced Q g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) = (-1 : ℚ) ^ Fintype.card Q.B *
          (-(Q.chi.order : ℚ) - 1) ^ RT.eigD Q.cs w μ :=
  RT.conj86_all Q (nc Q.irr Q.chi) (gal Q.chi) k w μ hμ

end C86

end
