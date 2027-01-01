/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.ParkingComplex.Step49.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The degree of the truncated colour involutions

HAND PROOF. `τ_e` is the truncated action of the product `c_e` of the simple reflections of the colour `e`: it fixes `-α_j` for `j` of the other colour, and it is `c_e` on the other labels. (1) `tau_face_properties`: `τ_e` maps the almost positive roots to themselves and is its own
inverse, so it is injective; it keeps the compatibility of two labels, so it maps faces to faces. (2) `det_tau_on_face`: let `C` be a face. Let `L` be the linear map with `L α_j = α_j` if `j` does not have the colour `e` and `-α_j` is in `C`, and `L α_j = c_e α_j` for the other
`j`. Then `L = τ_e` on `C`: for `-α_j` in `C` this is the definition, and each other label of `C` is compatible with `-α_j`, so its coefficient at `α_j` is 0. (3) `det L = (-1)^(number of the nodes of colour e)`: `L α_j = -α_j` for `j` of the colour `e`, and `L` does not change the
coordinates of the other colour. So the off-diagonal entries go from one colour to the other only, and only the identity permutation counts in the determinant (`det_of_two_blocks`). (4) A linear map multiplies the determinant of a family of `n` vectors by its own
determinant (`det_map_columns`). This is used for `L` and for the linear map from the labels to the rays. So the determinant of the rays of `τ_e(C)` is `det L` times that of the rays of `C`. (5) The product of the two signs is `(-1)^n`, because each node has one of the two colours.

FIDELITY. A support file. It states no printed result. `W` is any finite irreducible Coxeter group of rank at least two. The proof uses the invariance of the compatibility under `τ_e` from another file.
-/

namespace P6DEG

open F16

open Classical in
def DEG42 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs),
      (∀ e : Bool,
        (∀ a ∈ aPos cs, F49.tauC χ e a ∈ aPos cs) ∧ Set.InjOn (F49.tauC χ e) (aPos cs : Set (B →₀ ℝ)) ∧
        (∀ f ∈ gammaC χ, f.image (F49.tauC χ e) ∈ gammaC χ) ∧
        ∀ C ∈ gammaC χ, C.card = Fintype.card B → ∀ σ : B ≃ C,
          Matrix.det (Matrix.of fun (i k : B) => TWU.lamV χ (F49.tauC χ e (σ k : B →₀ ℝ)) i) =
            (-1 : ℝ) ^ (Finset.univ.filter fun j => χ.colour j = e).card *
              Matrix.det (Matrix.of fun (i k : B) => TWU.lamV χ (σ k : B →₀ ℝ) i)) ∧
      (-1 : ℝ) ^ (Finset.univ.filter fun j => χ.colour j = true).card *
          (-1 : ℝ) ^ (Finset.univ.filter fun j => χ.colour j = false).card = (-1 : ℝ) ^ Fintype.card B

def UNIT_P6DEG : Prop := DEG42

end P6DEG

namespace HXP6DEGAux

open F16

open scoped BigOperators

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B}

omit [DecidableEq B] in
private theorem linear_apply_eq_sum (L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (x : B →₀ ℝ) :
    L x = ∑ j : B, x j • L (simpleRoot j) := by
  have hx : (∑ j : B, x j • simpleRoot j) = x := by
    simp only [simpleRoot, Finsupp.smul_single_one, Finsupp.univ_sum_single]
  calc
    L x = L (∑ j : B, x j • simpleRoot j) := congrArg L hx.symm
    _ = _ := by simp only [map_sum, map_smul]

private theorem det_map_columns (L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (v : B → B →₀ ℝ) :
    (Matrix.of fun i k => L (v k) i).det =
      (Matrix.of fun i j => L (simpleRoot j) i).det * (Matrix.of fun i k => v k i).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i k
  change L (v k) i = ∑ j : B, L (simpleRoot j) i * v k j
  rw [linear_apply_eq_sum L (v k), Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- If the off-diagonal entries go only from the complement of `p` to `p`,
only the identity permutation contributes to the determinant. -/
private theorem det_of_two_blocks (A : Matrix B B ℝ) (p : B → Prop)
    (hcol : ∀ i j, p j → i ≠ j → A i j = 0)
    (hrow : ∀ i j, ¬ p i → i ≠ j → A i j = 0) :
    A.det = ∏ i, A i i := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm B)]
  · simp
  · intro π _ hπ
    obtain ⟨k, hk⟩ : ∃ k, π k ≠ k := by
      by_contra! h
      apply hπ
      ext k
      exact h k
    obtain ⟨j, hj⟩ : ∃ j, A (π j) j = 0 := by
      by_cases hp : p k
      · exact ⟨k, hcol _ _ hp hk⟩
      · obtain ⟨j, hj⟩ := π.surjective k
        have hkj : k ≠ j := by
          rintro rfl
          exact hk hj
        exact ⟨j, by rw [hj]; exact hrow _ _ hp hkj⟩
    have hz : (∏ i, A (π i) i) = 0 :=
      Finset.prod_eq_zero (f := fun i => A (π i) i) (Finset.mem_univ j) hj
    rw [hz, smul_zero]
  · simp

variable [Finite W]

private theorem tau_face_properties (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (e : Bool) :
    (∀ a ∈ aPos cs, F49.tauC χ e a ∈ aPos cs) ∧
    Set.InjOn (F49.tauC χ e) (aPos cs : Set (B →₀ ℝ)) ∧
    (∀ f ∈ gammaC χ, f.image (F49.tauC χ e) ∈ gammaC χ) := by
  classical
  have hmap := (F49.BaseApi.tau_aPos16 cs χ).1 e
  have hinv := (F49.BaseApi.tau_eq16 cs χ).2.2.2 e
  have hinj : Set.InjOn (F49.tauC χ e) (aPos cs : Set (B →₀ ℝ)) := by
    intro a ha b hb hab
    exact (hinv a ha).symm.trans ((congrArg (F49.tauC χ e) hab).trans (hinv b hb))
  let χ32 : F32.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  have hcompat := (F32.ifr22_fzDC cs hirr χ32).1
  refine ⟨hmap, hinj, ?_⟩
  intro f hf
  obtain ⟨hfsub, hfpair⟩ := (F16.CpfApi.mem_gammaC_iff χ f).mp hf
  apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
  constructor
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact hmap x (hfsub hx)
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxy : x ≠ y := fun h => hab (congrArg (F49.tauC χ e) h)
    exact ((hcompat x (hfsub hx) y (hfsub hy) hxy).2.2.1 e).mpr (hfpair x hx y hy hxy)

/-- On a face, the truncated action is represented by the colour product with
the columns at the fixed negative simple roots replaced by identity columns. -/
private theorem det_tau_on_face (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (C : Finset (B →₀ ℝ)) (hC : C ∈ gammaC χ) (σ : B ≃ C) :
    (Matrix.of fun i k => TWU.lamV χ (F49.tauC χ e (σ k : B →₀ ℝ)) i).det =
      (-1 : ℝ) ^ (Finset.univ.filter fun j => χ.colour j = e).card *
        (Matrix.of fun i k => TWU.lamV χ (σ k : B →₀ ℝ) i).det := by
  classical
  obtain ⟨hCsub, hCpair⟩ := (F16.CpfApi.mem_gammaC_iff χ C).mp hC
  let ρ : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := F16.CoxeterSystem.geometricRepresentation cs (χ.prod e)
  let L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    Finsupp.linearCombination ℝ fun j =>
      if χ.colour j ≠ e ∧ -simpleRoot j ∈ C then simpleRoot j else ρ (simpleRoot j)
  have hL (j : B) : L (simpleRoot j) =
      if χ.colour j ≠ e ∧ -simpleRoot j ∈ C then simpleRoot j else ρ (simpleRoot j) := by
    simp only [L, simpleRoot, Finsupp.linearCombination_single, one_smul]
  have haction (a : B →₀ ℝ) (ha : a ∈ C) : L a = F49.tauC χ e a := by
    by_cases h : ∃ j, χ.colour j ≠ e ∧ a = -simpleRoot j
    · obtain ⟨j, hj, rfl⟩ := h
      rw [F49.tauC, ite_eq_left ⟨j, hj, rfl⟩, map_neg, hL, ite_eq_left ⟨hj, ha⟩]
    · rw [F49.tauC, ite_eq_right h]
      change L a = ρ a
      rw [linear_apply_eq_sum L a, linear_apply_eq_sum ρ a]
      apply Finset.sum_congr rfl
      intro j _
      rw [hL]
      split
      · rename_i hj
        have hne : a ≠ -simpleRoot j := fun h' => h ⟨j, hj.1, h'⟩
        have hz := (F49.C1Api.compat_neg_simple cs χ j a (hCsub ha)).mp
          (hCpair (-simpleRoot j) hj.2 a ha hne.symm)
        simp [hz]
      · rfl
  have hactive (j : B) (hj : χ.colour j = e) : L (simpleRoot j) = -simpleRoot j := by
    rw [hL, ite_eq_right (fun h => h.1 hj)]
    exact F20.TauApi.TauInt.prod_simpleRoot_self cs (F20.Glue.ofF16 χ) hj
  have hother (i : B) (hi : χ.colour i ≠ e) (j : B) :
      L (simpleRoot j) i = simpleRoot j i := by
    rw [hL]
    split
    · rfl
    · exact F20.TauApi.TauInt.prod_apply_of_colour_ne cs (F20.Glue.ofF16 χ) e (simpleRoot j) hi
  let A : Matrix B B ℝ := Matrix.of fun i j => L (simpleRoot j) i
  have hdet : A.det = (-1 : ℝ) ^ (Finset.univ.filter fun j => χ.colour j = e).card := by
    calc
      A.det = ∏ i, A i i := by
        apply det_of_two_blocks A (fun j => χ.colour j = e)
        · intro i j hj hij
          change L (simpleRoot j) i = 0
          rw [hactive j hj]
          simp [simpleRoot, hij.symm]
        · intro i j hi hij
          change L (simpleRoot j) i = 0
          rw [hother i hi j]
          simp [simpleRoot, hij.symm]
      _ = _ := by
        have hdiag (j : B) : A j j = if χ.colour j = e then -1 else 1 := by
          change L (simpleRoot j) j = _
          by_cases hj : χ.colour j = e
          · rw [hactive j hj, ite_eq_left hj, Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self]
          · rw [hother j hj j, ite_eq_right hj, F16.Glue.simpleRoot_apply_self]
        simp_rw [hdiag]
        rw [← Finset.prod_filter (s := Finset.univ) (fun j => χ.colour j = e) (fun _ => (-1 : ℝ))]
        simp
  let Λ : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    Finsupp.linearCombination ℝ fun j => TWU.epsCol χ j • TWM.fundW M j
  have hΛ (a : B →₀ ℝ) : TWU.lamV χ a = Λ a := by
    change a.sum (fun j r => (r * TWU.epsCol χ j) • TWM.fundW M j) = _
    simp only [Λ, Finsupp.linearCombination_apply, smul_smul]
  let v : B → B →₀ ℝ := fun k => σ k
  have hτ : (fun k => F49.tauC χ e (v k)) = fun k => L (v k) := by
    funext k
    exact (haction _ (σ k).property).symm
  simp_rw [hΛ]
  change (Matrix.of fun i k => Λ ((fun k => F49.tauC χ e (v k)) k) i).det =
    (-1 : ℝ) ^ (Finset.univ.filter fun j => χ.colour j = e).card *
      (Matrix.of fun i k => Λ (v k) i).det
  rw [hτ, det_map_columns Λ (fun k => L (v k)), det_map_columns L v, det_map_columns Λ v]
  change _ * (A.det * _) = _ * (_ * _)
  rw [hdet]
  ring

omit [DecidableEq B] in
private theorem colour_signs_mul (colour : B → Bool) :
    (-1 : ℝ) ^ (Finset.univ.filter fun j => colour j = true).card *
        (-1 : ℝ) ^ (Finset.univ.filter fun j => colour j = false).card =
      (-1 : ℝ) ^ Fintype.card B := by
  classical
  have hfalse : (Finset.univ.filter fun j => ¬ colour j = true) =
      (Finset.univ.filter fun j => colour j = false) := by
    ext j
    cases colour j <;> simp
  rw [← pow_add, ← hfalse, Finset.card_filter_add_card_filter_not, Finset.card_univ]

end HXP6DEGAux

theorem P6DEG.unitProof_P6DEG : P6DEG.UNIT_P6DEG := by
  unfold P6DEG.UNIT_P6DEG P6DEG.DEG42
  intro B W _ _ M _ _ cs hirr _ χ
  refine ⟨?_, HXP6DEGAux.colour_signs_mul χ.colour⟩
  intro e
  obtain ⟨hmap, hinj, hface⟩ := HXP6DEGAux.tau_face_properties cs hirr χ e
  exact ⟨hmap, hinj, hface, fun C hC _ σ => HXP6DEGAux.det_tau_on_face cs χ e C hC σ⟩
