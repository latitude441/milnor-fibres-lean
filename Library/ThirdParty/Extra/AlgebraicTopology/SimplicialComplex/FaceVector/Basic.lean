/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Collapse.Cone
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

/-! Changed copy of a file of github.com/google-deepmind/formal-papers (PaperLib/AlgebraicTopology/SimplicialComplex/FaceVector/Basic.lean). -/

public section

namespace PreAbstractSimplicialComplex

section Definitions

variable {ι : Type*}

private theorem mem_faces_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ K.faces ↔ σ ∈ K := Iff.rfl

/-- Simplicial precomplexes on a nonempty vertex type form a nontrivial type (`⊥ ≠ point v`). -/
instance instNontrivial [Nonempty ι] : Nontrivial (PreAbstractSimplicialComplex ι) := by
  obtain ⟨v⟩ := ‹Nonempty ι›
  exact ⟨⊥, point v, (point_ne_bot v).symm⟩

/-- Membership in the join `K ⊔ L` of two simplicial precomplexes is disjunction of membership. -/
@[simp, grind =]
theorem mem_sup {K L : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ K ⊔ L ↔ σ ∈ K ∨ σ ∈ L := Iff.rfl

/-- The `k`-dimensional face count `f_k(K)` of `K` (taking value `0` when infinite). -/
noncomputable def faceCount (K : PreAbstractSimplicialComplex ι) (k : ℕ) : ℕ :=
  Set.ncard {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1}

/-- Definitional equation for `PreAbstractSimplicialComplex.faceCount`. -/
theorem faceCount_def (K : PreAbstractSimplicialComplex ι) (k : ℕ) :
    K.faceCount k = Set.ncard {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1} := by rfl

/-- Augmented face count `\tilde{f}_i(K)`, equal to `1` at `0` and `f_{i - 1}(K)` at `i + 1`. -/
noncomputable def augFaceCount (K : PreAbstractSimplicialComplex ι) : ℕ → ℕ
  | 0 => 1
  | i + 1 => K.faceCount i

/-- The `0`-th augmented face count `\tilde{f}_0(K)` equals `1`. -/
@[simp, grind =]
theorem augFaceCount_zero (K : PreAbstractSimplicialComplex ι) : K.augFaceCount 0 = 1 := by rfl

/-- For `i : ℕ`, the `(i + 1)`-st augmented face count equals `K.faceCount i`. -/
@[simp, grind =]
theorem augFaceCount_succ (K : PreAbstractSimplicialComplex ι) (i : ℕ) :
    K.augFaceCount (i + 1) = K.faceCount i := by rfl

/-- Combinatorial Euler characteristic `χ(K) = ∑ᶠ σ : Face K, (-1)^(|σ| + 1)` of `K`. -/
noncomputable def eulerChar (K : PreAbstractSimplicialComplex ι) : ℤ :=
  ∑ᶠ σ : TauCeti.SetLike.Face K, (-1 : ℤ) ^ (σ.1.card + 1)

/-- Definitional equation for `PreAbstractSimplicialComplex.eulerChar`. -/
theorem eulerChar_def (K : PreAbstractSimplicialComplex ι) :
    K.eulerChar = ∑ᶠ σ : TauCeti.SetLike.Face K, (-1 : ℤ) ^ (σ.1.card + 1) := by rfl

/-- For `K` with finitely many faces, `χ(K)` is the sum of `(-1)^(|σ| + 1)` over `hK.toFinset`. -/
theorem eulerChar_eq_sum_toFinset {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    K.eulerChar = ∑ σ ∈ hK.toFinset, (-1 : ℤ) ^ (σ.card + 1) := by
  have : Finite (TauCeti.SetLike.Face K) := hK
  let := Fintype.ofFinite (TauCeti.SetLike.Face K)
  rw [eulerChar_def, finsum_eq_sum_of_fintype]
  exact Finset.sum_bij (fun (σ : TauCeti.SetLike.Face K) _ ↦ σ.1)
    (fun σ _ ↦ hK.mem_toFinset.mpr σ.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun σ hσ ↦ ⟨⟨σ, hK.mem_toFinset.mp hσ⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Reduced combinatorial Euler characteristic `\tilde{χ}(K) = χ(K) - 1` of `K`. -/
noncomputable def reducedEulerChar (K : PreAbstractSimplicialComplex ι) : ℤ :=
  K.eulerChar - 1

/-- Definitional equation for `PreAbstractSimplicialComplex.reducedEulerChar`. -/
theorem reducedEulerChar_def (K : PreAbstractSimplicialComplex ι) :
    K.reducedEulerChar = K.eulerChar - 1 := by rfl

/-- Rank-`d` `f`-polynomial `F_{K, d}(X) = ∑_{i = 0}^d \tilde{f}_i(K) X^i` in `ℤ[X]`. -/
noncomputable def fPolynomial (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (K.augFaceCount i : ℤ) * Polynomial.X ^ i

/-- Definitional equation for `PreAbstractSimplicialComplex.fPolynomial`. -/
theorem fPolynomial_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.fPolynomial d =
      ∑ i ∈ Finset.range (d + 1), Polynomial.C (K.augFaceCount i : ℤ) * Polynomial.X ^ i := by rfl

/-- The `j`-th coefficient of `F_{K, d}(X)` is `\tilde{f}_j(K)` for `j ≤ d` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_fPolynomial (K : PreAbstractSimplicialComplex ι) (d j : ℕ) :
    (K.fPolynomial d).coeff j = if j ≤ d then (K.augFaceCount j : ℤ) else 0 := by
  rw [fPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · exact fun _ _ hij ↦ ite_eq_right hij.symm
    · exact fun hjmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hjmem
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega)

/-- Rank-`d` `h`-polynomial `H_{K, d}(X) = ∑_{i = 0}^d \tilde{f}_i(K) X^i (1 - X)^{d - i}`. -/
noncomputable def hPolynomial (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (d + 1),
    Polynomial.C (K.augFaceCount i : ℤ) * Polynomial.X ^ i * (1 - Polynomial.X) ^ (d - i)

/-- Definitional equation for `PreAbstractSimplicialComplex.hPolynomial`. -/
theorem hPolynomial_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.hPolynomial d =
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.C (K.augFaceCount i : ℤ) * Polynomial.X ^ i * (1 - Polynomial.X) ^ (d - i) := by
  rfl

/-- The `k`-th `h`-number `h_k(K, d) = [X^k] H_{K, d}(X)` of `K` at rank `d`. -/
noncomputable def hNumber (K : PreAbstractSimplicialComplex ι) (d k : ℕ) : ℤ :=
  (K.hPolynomial d).coeff k

/-- The `k`-th coefficient of `K.hPolynomial d` equals `K.hNumber d k`. -/
@[simp, grind =]
theorem coeff_hPolynomial (K : PreAbstractSimplicialComplex ι) (d k : ℕ) :
    (K.hPolynomial d).coeff k = K.hNumber d k := by rfl

private theorem faceCount_eq_card_filter_of_iff {K : PreAbstractSimplicialComplex ι}
    {A : Finset (Finset ι)} (hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K) (k : ℕ) :
    K.faceCount k = (A.filter fun σ ↦ σ.card = k + 1).card := by
  have heq : {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1} =
      ((A.filter fun σ ↦ σ.card = k + 1) : Set (Finset ι)) := by
    ext σ; simp only [Set.mem_ofPred_eq, Finset.coe_filter, hA]
    exact ⟨fun ⟨hσ, hc⟩ ↦ ⟨Or.inr hσ, hc⟩, fun ⟨hσ, hc⟩ ↦
      ⟨hσ.elim (fun h0 ↦ by simp [h0] at hc) id, hc⟩⟩
  rw [faceCount_def, heq, Set.ncard_coe_finset]

/-- Groups a cardinality-dependent sum over an augmented face finset `A = K ∪ {∅}` by augmented
face counts `\tilde{f}_i(K)` when every face of `K` has cardinality at most `d`. -/
theorem sum_augFaces_eq_sum_range {M : Type*} [AddCommMonoid M]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {A : Finset (Finset ι)}
    (hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K) (hd : ∀ σ ∈ K, σ.card ≤ d) (g : ℕ → M) :
    ∑ σ ∈ A, g σ.card = ∑ i ∈ Finset.range (d + 1), K.augFaceCount i • g i := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (d + 1)) (g := Finset.card)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const]
    cases i with
    | zero =>
      have hzero : A.filter (fun σ ↦ σ.card = 0) = {∅} := by
        ext σ; simp only [Finset.mem_filter, hA, Finset.card_eq_zero, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩
      rw [hzero, Finset.card_singleton, augFaceCount_zero]
    | succ k => rw [augFaceCount_succ, faceCount_eq_card_filter_of_iff hA k]
  · exact fun σ hσ ↦ ((hA σ).mp hσ).elim (fun h0 ↦ by simp [h0])
      (fun hσK ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hd σ hσK)))

/-- Expresses `H_{K, d}(X)` as `∑_{σ ∈ A} X^{|σ|} (1 - X)^{d - |σ|}` over `A = K ∪ {∅}`. -/
theorem hPolynomial_eq_sum_augFaces {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {A : Finset (Finset ι)} (hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.hPolynomial d =
      ∑ σ ∈ A, Polynomial.X ^ σ.card * (1 - Polynomial.X) ^ (d - σ.card) := by
  rw [sum_augFaces_eq_sum_range hA hd
    (fun i ↦ (Polynomial.X : Polynomial ℤ) ^ i * (1 - Polynomial.X) ^ (d - i)), hPolynomial_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [nsmul_eq_mul, ← Polynomial.C_eq_natCast, ← mul_assoc]

end Definitions

section EulerianSphere

variable {ι : Type*} [DecidableEq ι]

/-- `K` is an Eulerian sphere complex of rank `d` if `K` is finite of face cardinality `≤ d` with
`1 - χ(K) = (-1)^d` and `1 - χ(\mathrm{lk}_K(σ)) = (-1)^{d - |σ|}` for every `σ ∈ K`. -/
def IsEulerianSphere (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.faces.Finite ∧ (∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.card ≤ d) ∧
    1 - K.eulerChar = (-1 : ℤ) ^ d ∧
    ∀ ⦃σ : Finset ι⦄, σ ∈ K → 1 - (link K σ).eulerChar = (-1 : ℤ) ^ (d - σ.card)

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsEulerianSphere`. -/
theorem isEulerianSphere_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.IsEulerianSphere d ↔
      K.faces.Finite ∧ (∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.card ≤ d) ∧
        1 - K.eulerChar = (-1 : ℤ) ^ d ∧
        ∀ ⦃σ : Finset ι⦄, σ ∈ K → 1 - (link K σ).eulerChar = (-1 : ℤ) ^ (d - σ.card) := by rfl

/-- Characterization of `K.IsEulerianSphere d`: `K` is finite of face cardinality at most `d`,
with `1 - χ(K) = (-1)^d` and `1 - χ(\mathrm{lk}_K(σ)) = (-1)^{d - |σ|}` for every face `σ ∈ K`. -/
@[simp, grind =]
theorem isEulerianSphere_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    K.IsEulerianSphere d ↔
      K.faces.Finite ∧ (∀ σ ∈ K, σ.card ≤ d) ∧
        1 - K.eulerChar = (-1 : ℤ) ^ d ∧
        ∀ σ ∈ K, 1 - (link K σ).eulerChar = (-1 : ℤ) ^ (d - σ.card) := by
  rw [isEulerianSphere_def]

end EulerianSphere

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- The `k`-dimensional face count `f_k(K)` of an abstract simplicial complex `K`. -/
noncomputable def faceCount (K : AbstractSimplicialComplex ι) (k : ℕ) : ℕ :=
  K.toPreAbstractSimplicialComplex.faceCount k

/-- The `k`-dimensional face count of `K.toPreAbstractSimplicialComplex` equals `K.faceCount k`. -/
@[simp, grind =]
theorem toPreAbstractSimplicialComplex_faceCount (K : AbstractSimplicialComplex ι) (k : ℕ) :
    K.toPreAbstractSimplicialComplex.faceCount k = K.faceCount k := by rfl

/-- The combinatorial Euler characteristic `χ(K)` of an abstract simplicial complex `K`. -/
noncomputable def eulerChar (K : AbstractSimplicialComplex ι) : ℤ :=
  K.toPreAbstractSimplicialComplex.eulerChar

/-- The Euler characteristic of `K.toPreAbstractSimplicialComplex` equals `K.eulerChar`. -/
@[simp, grind =]
theorem toPreAbstractSimplicialComplex_eulerChar (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.eulerChar = K.eulerChar := by rfl

/-- The reduced combinatorial Euler characteristic `\tilde{χ}(K) = χ(K) - 1` of `K`. -/
noncomputable def reducedEulerChar (K : AbstractSimplicialComplex ι) : ℤ :=
  K.toPreAbstractSimplicialComplex.reducedEulerChar

/-- The reduced Euler characteristic of `K.toPreAbstractSimplicialComplex` equals
`K.reducedEulerChar`. -/
@[simp, grind =]
theorem toPreAbstractSimplicialComplex_reducedEulerChar (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.reducedEulerChar = K.reducedEulerChar := by rfl

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

section StandardAndBounded

variable {ι : Type*}

/-- The void precomplex `⊥` has zero `k`-dimensional faces for every `k`. -/
@[simp, grind =]
theorem faceCount_bot (k : ℕ) : (⊥ : PreAbstractSimplicialComplex ι).faceCount k = 0 := by
  have h0 : {σ : Finset ι | σ ∈ (⊥ : PreAbstractSimplicialComplex ι) ∧ σ.card = k + 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ h.1
  rw [faceCount_def, h0, Set.ncard_empty]

/-- The void precomplex `⊥` has combinatorial Euler characteristic `0`. -/
@[simp, grind =]
theorem eulerChar_bot : (⊥ : PreAbstractSimplicialComplex ι).eulerChar = 0 := by
  have : IsEmpty (TauCeti.SetLike.Face (⊥ : PreAbstractSimplicialComplex ι)) := ⟨fun σ ↦ σ.2⟩
  rw [eulerChar_def, finsum_of_isEmpty]

/-- The void precomplex `⊥` has reduced Euler characteristic `-1`. -/
@[simp, grind =]
theorem reducedEulerChar_bot : (⊥ : PreAbstractSimplicialComplex ι).reducedEulerChar = -1 := by
  rw [reducedEulerChar_def, eulerChar_bot]; norm_num

/-- For any finite set `V`, `(simplex V).faceCount k = V.card.choose (k + 1)`. -/
@[simp, grind =]
theorem faceCount_simplex (V : Finset ι) (k : ℕ) :
    (simplex V).faceCount k = V.card.choose (k + 1) := by
  classical
  have heq : {σ : Finset ι | σ ∈ simplex V ∧ σ.card = k + 1} =
      (V.powersetCard (k + 1) : Set (Finset ι)) := by
    ext σ; simp only [Set.mem_ofPred_eq, mem_simplex, Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hsub⟩, hc⟩ ↦ ⟨hsub, hc⟩,
      fun ⟨hsub, hc⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), hsub⟩, hc⟩⟩
  rw [faceCount_def, heq, Set.ncard_coe_finset, Finset.card_powersetCard]

end StandardAndBounded

section CollapseAndCones

variable {ι : Type*}

/-- A single-vertex precomplex `point v` has combinatorial Euler characteristic `1`. -/
@[simp, grind =]
theorem eulerChar_point (v : ι) : (point v).eulerChar = 1 := by
  have hfin : (point v).faces.Finite := (Set.finite_singleton {v}).subset fun _ ↦ mem_point.mp
  have hto : hfin.toFinset = {{v}} := by ext σ; simp [Set.Finite.mem_toFinset, mem_faces_iff]
  rw [eulerChar_eq_sum_toFinset hfin, hto, Finset.sum_singleton, Finset.card_singleton]; norm_num

/-- A single-vertex precomplex `point v` has reduced Euler characteristic `0`. -/
@[simp, grind =]
theorem reducedEulerChar_point (v : ι) : (point v).reducedEulerChar = 0 := by
  rw [reducedEulerChar_def, eulerChar_point]; norm_num

end CollapseAndCones

end PreAbstractSimplicialComplex
