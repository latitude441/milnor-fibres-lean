/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Third-party parts of this file (Section 4 (b) of the licence: they are changed copies, and only the declarations that are used are kept).

The proof of `independent_of_nonpositive` is a changed copy of the proof of `LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero` in Mathlib:
Copyright (c) 2023 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: Eric Wieser.
Source: github.com/leanprover-community/mathlib4, file Mathlib/LinearAlgebra/QuadraticForm/Dual.lean, commit 957aaac3eedba59f06dde6e25469a7a0c556097c.
Changed: it is stated for the geometric form of a Coxeter system.
-/
module

public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.ParkingComplex.Step49.Main
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.FaceXSubInv

@[expose] public section

/-!
# For each face and each sign there is exactly one cluster with this wall sign

HAND PROOF. (1) Choose `η` with a positive pairing with each positive root. Let `f` be a face, `u` a point in its relative interior, and take the point `k u + σ η` for a large number `k`. In the coordinates of a cluster `C ⊇ f`, the coordinates at `f` are positive for large `k`, and the other coordinates have the signs of the pairings of `σ η` with the wall roots.
So the point lies in the cone of `C` exactly if all walls of `C` outside `f` have the sign `σ` (`coordinate_sign`, `perturbation_sign`). The cones cover the space, so such a cluster exists, and the point lies in the interior of its cone, so the cluster is unique (`uniqueCluster_of_fan`).
(2) The facts on the fan are proved here. Rotate a set of compatible labels until one of them is `-α_i`. The `i`-th coordinate separates this label from the others (`label_pivot`), so the vectors are independent (`face_independent`) and an expansion with positive coefficients is unique (`coefficients_unique`).
(3) Second claim: the wall roots of `C ∖ f` for the sign `+` are the simple roots of the positive system of `f` (`simple_at_signed`). Strong induction on `|C ∖ f|`: if all labels of `f` have `i`-th coordinate 0 for some node `i`, add `-α_i` to `f`; if not, apply the rotation until this is possible. Simple roots have pairings `≤ 0` with each other, so they are independent, and a count of the two sets gives equality.

FIDELITY. This is a support file. It states no printed result of the paper. The statement is a known lemma on cluster fans.
-/

namespace P1L34

open F1 F16 P1OD3

/-- The two sides, for `y = λ`. -/
def L34 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)), f ∈ gammaC χ → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      (∃! C, (C ∈ gammaC χ ∧ C.card = Fintype.card B) ∧ f ⊆ C ∧
        ∀ a ∈ C, a ∉ f → wallSign cs (yM χ false) C a = σ) ∧
      ∀ C, (C ∈ gammaC χ ∧ C.card = Fintype.card B) → f ⊆ C →
        (∀ a ∈ C, a ∉ f → wallSign cs (yM χ false) C a = σ) →
          (↑((C \ f).image (wallR cs (yM χ false) C)) : Set (B →₀ ℝ)) = PiY cs (yM χ false) f

def UNIT_P1L34 : Prop := L34

end P1L34

namespace HXP1L34Aux

open F16 P1OD3

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- In the canonical reflection representation every root has squared length one. -/
theorem root_square_eq_one {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    F16.CoxeterMatrix.geometricForm M r r = 1 := by
  obtain ⟨w, i, rfl⟩ := hr
  exact (F2.CoxGeom.CoxeterSystem.geometricForm_geometricRepresentation cs w
    (simpleRoot i) (simpleRoot i)).trans
    (F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i)

/-- Averaging the geometric representation kills every simple root. A vector in the
radical would also be fixed by that average after division by the group order. -/
theorem eq_zero_of_simple_perp (cs : CoxeterSystem M W) (x : B →₀ ℝ)
    (hx : ∀ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) x = 0) : x = 0 := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let ρ := F2.CoxGeom.CoxeterSystem.geometricRepresentation cs
  let A : Module.End ℝ (B →₀ ℝ) := ∑ w : W, ρ w
  have hA (i : B) : A (simpleRoot i) = 0 := by
    have hneg : ρ (cs.simple i) (simpleRoot i) = -simpleRoot i := by
      dsimp [ρ]
      rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple]
      exact F2.CoxGeom.CoxeterMatrix.geometricReflection_apply_single_self M i
    have hsum := Fintype.sum_equiv (Equiv.mulRight (cs.simple i))
      (fun w => ρ w (-simpleRoot i)) (fun w => ρ w (simpleRoot i)) (fun w => by
        simp only [Equiv.coe_mulRight, map_mul, Module.End.mul_apply, hneg])
    have h : -A (simpleRoot i) = A (simpleRoot i) := by
      simpa [A, LinearMap.sum_apply] using hsum
    ext j
    have e := DFunLike.congr_fun h j
    simp only [Finsupp.neg_apply] at e
    simpa using (show A (simpleRoot i) j = 0 by linarith)
  have hzero : A = 0 := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    simpa [simpleRoot] using hA i
  have hfixed (w : W) : ρ w x = x := by
    induction w using cs.simple_induction with
    | one => simp [ρ]
    | mul u v hu hv => rw [map_mul, Module.End.mul_apply, hv, hu]
    | simple i =>
      change F2.CoxGeom.CoxeterSystem.geometricRepresentation cs (cs.simple i) x = x
      rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple,
        F2.CoxGeom.CoxeterMatrix.geometricReflection_apply]
      change x - (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) x) • simpleRoot i = x
      simp [hx i]
  have hav : (Fintype.card W : ℝ) • x = 0 := by
    have h := LinearMap.congr_fun hzero x
    simpa [A, LinearMap.sum_apply, hfixed, ← Nat.cast_smul_eq_nsmul ℝ] using h
  exact (smul_eq_zero.mp hav).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

open Classical in
/-- The chosen fundamental weight has the prescribed pairings, also for reducible systems. -/
theorem weight_pair (cs : CoxeterSystem M W) (i j : B) :
    2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (TWM.fundW M i) =
      if j = i then 1 else 0 := by
  classical
  let e := Finsupp.linearEquivFunOnFinite ℝ ℝ B
  let G := F16.CoxeterMatrix.geometricForm M
  let L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    e.symm.toLinearMap.comp (LinearMap.pi fun k => G (simpleRoot k))
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact eq_zero_of_simple_perp cs x fun k =>
      DFunLike.congr_fun (show L x = 0 from hx) k
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj (Finsupp.single i (1/2 : ℝ))
  have hs (k : B) : TWM.corootPair M x k = if k = i then 1 else 0 := by
    have h : G (simpleRoot k) x = (Finsupp.single i (1/2 : ℝ)) k := DFunLike.congr_fun hx k
    rw [TWM.corootPair, show F16.CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot k) = 1 from
      F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M k, div_one,
      show F16.CoxeterMatrix.geometricForm M x (simpleRoot k) = G (simpleRoot k) x from
        F2.CoxGeom.CoxeterMatrix.geometricForm_comm M _ _, h]
    by_cases hk : k = i <;> simp [hk, Ne.symm]
  have h := Classical.epsilon_spec (p := fun v => ∀ k : B,
    TWM.corootPair M v k = if k = i then 1 else 0) ⟨x, hs⟩ j
  change TWM.corootPair M (TWM.fundW M i) j = _ at h
  rwa [TWM.corootPair, show F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot j) = 1 from
    F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M j, div_one,
    show F16.CoxeterMatrix.geometricForm M (TWM.fundW M i) (simpleRoot j) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot j) (TWM.fundW M i) from
        F2.CoxGeom.CoxeterMatrix.geometricForm_comm M _ _] at h

/-- The sum of the fundamental weights pairs strictly positively with every positive root. -/
theorem dominant_direction (cs : CoxeterSystem M W) :
    ∃ η : B →₀ ℝ, ∀ r ∈ positiveRoots cs, 0 < F16.CoxeterMatrix.geometricForm M r η := by
  classical
  let G := F16.CoxeterMatrix.geometricForm M
  let η := ∑ i : B, TWM.fundW M i
  have hη (j : B) : 2 * G (simpleRoot j) η = 1 := by
    simp [G, η, Finset.mul_sum, weight_pair cs]
  refine ⟨η, ?_⟩
  intro r hr
  obtain ⟨hroot, hpos⟩ := hr
  have hexp : (∑ i : B, r i • simpleRoot i) = r := by
    ext j
    simp [simpleRoot]
  obtain ⟨j, hj⟩ : ∃ j, 0 < r j := by
    by_contra! h
    have hz : r = 0 := Finsupp.ext fun i => le_antisymm (h i) (hpos i)
    have he := root_square_eq_one hroot
    simp [hz] at he
  change 0 < G r η
  rw [← hexp]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (hpos i) (by linarith [hη i])
  · exact ⟨j, Finset.mem_univ j, mul_pos hj (by linarith [hη j])⟩

/-- Pairing with a wall normal extracts its one surviving term from a cluster expansion. -/
theorem pair_expansion_at_wall {C : Finset (B →₀ ℝ)} {a : B →₀ ℝ} (ha : a ∈ C)
    (y : (B →₀ ℝ) → B →₀ ℝ) (r : B →₀ ℝ)
    (hperp : ∀ b ∈ C, b ≠ a → F16.CoxeterMatrix.geometricForm M r (y b) = 0)
    (t : (B →₀ ℝ) → ℝ) :
    F16.CoxeterMatrix.geometricForm M r (∑ b ∈ C, t b • y b) =
      t a * F16.CoxeterMatrix.geometricForm M r (y a) := by
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_eq_single_of_mem a ha fun b hb hba => by rw [hperp b hb hba, mul_zero]

/-- Coordinate functionals for a full cluster, written on the ambient label type. -/
theorem cluster_coordinates (C : Finset (B →₀ ℝ)) (hc : C.card = Fintype.card B)
    (hi : LinearIndependent ℝ (fun b : C => yM χ false (b : B →₀ ℝ))) :
    ∃ c : (B →₀ ℝ) →ₗ[ℝ] ((B →₀ ℝ) → ℝ),
      (∀ v, v = ∑ b ∈ C, c v b • yM χ false b) ∧
      ∀ (t : (B →₀ ℝ) → ℝ) (v : B →₀ ℝ),
        v = ∑ b ∈ C, t b • yM χ false b → ∀ b ∈ C, c v b = t b := by
  classical
  have hn : Fintype.card C = Module.finrank ℝ (B →₀ ℝ) := by simpa using hc
  let bs := basisOfLinearIndependentOfCardEqFinrank' _ hi hn
  have hb (i : C) : bs i = yM χ false (i : B →₀ ℝ) := by simp [bs]
  refine ⟨{ toFun := fun v b => if h : b ∈ C then bs.repr v ⟨b,h⟩ else 0
            map_add' := ?_, map_smul' := ?_ }, ?_, ?_⟩
  · intro v w; funext b; by_cases h : b ∈ C <;> simp [h]
  · intro s v; funext b; by_cases h : b ∈ C <;> simp [h]
  · intro v
    refine (bs.sum_repr v).symm.trans ?_
    rw [← Finset.sum_coe_sort C]
    exact Finset.sum_congr rfl fun i _ => by simp [i.2, hb]
  · intro t v hv b h
    have he : v = ∑ i : C, t i • bs i := by
      conv_lhs => rw [hv]
      rw [← Finset.sum_coe_sort C]
      exact Finset.sum_congr rfl fun i _ => by rw [hb]
    have e := bs.repr_sum_self (fun i : C => t i)
    rw [← he] at e
    simpa [h] using congrFun e (⟨b,h⟩ : C)

/-- The coordinate of the signed dominant direction detects the sign of the opposite wall. -/
theorem coordinate_sign {C : Finset (B →₀ ℝ)} {a η : B →₀ ℝ} (ha : a ∈ C)
    (y : (B →₀ ℝ) → B →₀ ℝ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hη : ∀ r ∈ positiveRoots cs, 0 < F16.CoxeterMatrix.geometricForm M r η)
    (hw : ∃ r ∈ positiveRoots cs, ∀ b ∈ C, b ≠ a → F16.CoxeterMatrix.geometricForm M r (y b) = 0)
    (t : (B →₀ ℝ) → ℝ) (ht : (σ : ℝ) • η = ∑ b ∈ C, t b • y b) :
    t a ≠ 0 ∧ (0 < t a ↔ wallSign cs y C a = σ) := by
  let r := wallR cs y C a
  let G := F16.CoxeterMatrix.geometricForm M
  have hr : r ∈ positiveRoots cs ∧ ∀ b ∈ C, b ≠ a → G r (y b) = 0 := Classical.epsilon_spec hw
  have he : (σ : ℝ) * G r η = t a * G r (y a) := by
    calc _ = G r ((σ : ℝ) • η) := by simp
         _ = _ := ht ▸ pair_expansion_at_wall ha y r hr.2 t
  have hp := hη r hr.1
  change 0 < G r η at hp
  change t a ≠ 0 ∧ (0 < t a ↔ (if 0 < G r (y a) then (1:ℤ) else -1) = σ)
  rcases hσ with rfl | rfl
  · norm_num at he
    have hprod : 0 < t a * G r (y a) := he ▸ hp
    rcases mul_pos_iff.mp hprod with ⟨u,v⟩ | ⟨u,v⟩
    · simp [u, v, u.ne']
    · simp [u.not_gt, v.not_gt, u.ne]
  · norm_num at he
    have hprod : t a * G r (y a) < 0 := by linarith
    rcases mul_neg_iff.mp hprod with ⟨u,v⟩ | ⟨u,v⟩
    · simp [u, v.not_gt, u.ne']
    · simp [u.not_gt, v, u.ne]

/-- At a sufficiently large scale the first nonzero coordinate decides the side. -/
theorem perturbation_sign {k u v : ℝ} (hk : |v / u| < k) (hv : v ≠ 0) :
    k * u + v ≠ 0 ∧ (0 < k * u + v ↔ 0 < u ∨ u = 0 ∧ 0 < v) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [abs_div, abs_of_neg hu, div_lt_iff₀ (neg_pos.mpr hu)] at hk
    have hneg : k * u + v < 0 := by linarith [le_abs_self v]
    simp [hneg.ne, hneg.not_gt, hu.not_gt, hu.ne]
  · simp [hv]
  · rw [abs_div, abs_of_pos hu, div_lt_iff₀ hu] at hk
    have hpos : 0 < k * u + v := by linarith [neg_abs_le v]
    simp [hpos, hpos.ne', hu]

abbrev IsCluster (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ C.card = Fintype.card B

/-- Fan and wall properties used by the perturbation argument. The support property says that
a point in the relative interior of a face can belong only to cones containing that face. -/
structure ClusterConeGeometry (χ : Bicolouring cs) : Prop where
  cover : ∀ v, ∃ C, IsCluster χ C ∧ ∃ t : (B →₀ ℝ) → ℝ,
    (∀ a ∈ C, 0 ≤ t a) ∧ v = ∑ a ∈ C, t a • yM χ false a
  support : ∀ f ∈ gammaC χ, ∀ C, IsCluster χ C → ∀ t u : (B →₀ ℝ) → ℝ,
    (∀ a ∈ f, 0 < t a) → (∀ a ∈ C, 0 ≤ u a) →
    ∑ a ∈ f, t a • yM χ false a = ∑ a ∈ C, u a • yM χ false a → f ⊆ C
  wall : ∀ C, IsCluster χ C → ∀ a ∈ C, ∃ r ∈ positiveRoots cs,
    ∀ b ∈ C, b ≠ a → F16.CoxeterMatrix.geometricForm M r (yM χ false b) = 0

structure ClusterFanWalls (χ : Bicolouring cs) : Prop extends ClusterConeGeometry χ where
  independent : ∀ C, IsCluster χ C → LinearIndependent ℝ (fun a : C => yM χ false (a : B →₀ ℝ))

/-- One perturbation tests all containing clusters at once, giving both existence and uniqueness. -/
theorem uniqueCluster_of_fan (H : ClusterFanWalls χ) {f : Finset (B →₀ ℝ)}
    (hf : f ∈ gammaC χ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∃! C, IsCluster χ C ∧ f ⊆ C ∧ ∀ a ∈ C, a ∉ f → wallSign cs (yM χ false) C a = σ := by
  classical
  let y := yM χ false
  let K := (gammaC χ).filter fun C => C.card = Fintype.card B
  have hK (C : Finset (B →₀ ℝ)) : C ∈ K ↔ IsCluster χ C := Finset.mem_filter
  have hcoord (C : K) := cluster_coordinates (χ := χ) C.val ((hK _).mp C.property).2
    (H.independent C.val ((hK _).mp C.property))
  choose c repr recover using hcoord
  obtain ⟨η, hη⟩ := dominant_direction cs
  let v := (σ : ℝ) • η
  let x := ∑ a ∈ f, y a
  have direction (C : K) (a) (ha : a ∈ C.val) :
      c C v a ≠ 0 ∧ (0 < c C v a ↔ wallSign cs y C.val a = σ) :=
    coordinate_sign ha y σ hσ hη (H.wall _ ((hK _).mp C.property) a ha) _ (repr C v)
  let T (C : K) := ∑ a ∈ C.val, |c C v a / c C x a|
  let k := 1 + ∑ C : K, T C
  let p := k • x + v
  have lexcoord (C : K) (a) (ha : a ∈ C.val) :
      c C p a ≠ 0 ∧ (0 < c C p a ↔ 0 < c C x a ∨ c C x a = 0 ∧ 0 < c C v a) := by
    have h₁ : |c C v a / c C x a| ≤ T C :=
      Finset.single_le_sum (fun b _ => abs_nonneg (c C v b / c C x b)) ha
    have h₂ : T C ≤ ∑ D : K, T D :=
      Finset.single_le_sum (f := T) (fun D _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ C)
    have hk : |c C v a / c C x a| < k :=
      (h₁.trans h₂).trans_lt (lt_add_of_pos_left _ zero_lt_one)
    simpa [p, Pi.smul_apply, smul_eq_mul] using perturbation_sign hk (direction C a ha).1
  have from_face (C : K) (hfC : f ⊆ C.val) (a) (ha : a ∈ C.val) :
      c C x a = if a ∈ f then 1 else 0 := by
    apply recover C (fun b => if b ∈ f then 1 else 0) x _ a ha
    dsimp [x, y]
    symm
    calc
      _ = ∑ b ∈ C.val, if b ∈ f then yM χ false b else 0 := by
        apply Finset.sum_congr rfl
        intro b _; by_cases hb : b ∈ f <;> simp [hb]
      _ = _ := by rw [← Finset.sum_filter]; congr 1; ext b; simp; exact fun h => hfC h
  have test (C : K) : (∀ a ∈ C.val, 0 < c C p a) ↔
      f ⊆ C.val ∧ ∀ a ∈ C.val, a ∉ f → wallSign cs y C.val a = σ := by
    constructor
    · intro pos
      have nn (a) (ha : a ∈ C.val) : 0 ≤ c C x a := by
        rcases (lexcoord C a ha).2.mp (pos a ha) with h | ⟨h,_⟩
        exacts [h.le, h.ge]
      have sub := H.support f hf C.val ((hK _).mp C.property) (fun _ => 1) (c C x)
        (fun _ _ => zero_lt_one) nn (by simpa [x, y] using repr C x)
      refine ⟨sub, fun a ha hnf => (direction C a ha).2.mp ?_⟩
      have h := (lexcoord C a ha).2.mp (pos a ha)
      simpa [from_face C sub a ha, hnf] using h
    · rintro ⟨sub, signs⟩ a ha
      apply (lexcoord C a ha).2.mpr
      by_cases h : a ∈ f
      · left; simp [from_face C sub a ha, h]
      · right; exact ⟨by simp [from_face C sub a ha, h], (direction C a ha).2.mpr (signs a ha h)⟩
  obtain ⟨C, hC, t, ht, he⟩ := H.cover p
  let D : K := ⟨C, (hK _).mpr hC⟩
  have posD (a) (ha : a ∈ C) : 0 < c D p a :=
    lt_of_le_of_ne (by rw [recover D t p he a ha]; exact ht a ha) (lexcoord D a ha).1.symm
  refine ⟨C, ⟨hC, (test D).mp posD⟩, ?_⟩
  rintro E ⟨hE, good⟩
  let E' : K := ⟨E, (hK _).mpr hE⟩
  have posE := (test E').mpr good
  have sub := H.support E hE.1 C hC (c E' p) (c D p) posE (fun a ha => (posD a ha).le)
    ((repr E' p).symm.trans (repr D p))
  exact Finset.eq_of_subset_of_card_le sub (hC.2.trans hE.2.symm).le

/-- Pairing a simple root with the weight of any label reads one signed coordinate. -/
theorem lambda_simple_pair (χ : Bicolouring cs) (x : B →₀ ℝ) (j : B) :
    2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (yM χ false x) =
      x j * TWU.epsCol χ j := by
  classical
  change 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (TWU.lamV χ x) = _
  rw [TWU.lamV, Finsupp.sum_fintype _ _ (by simp)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  calc
    _ = ∑ i : B, (x i * TWU.epsCol χ i) * (2 * F16.CoxeterMatrix.geometricForm M
          (simpleRoot j) (TWM.fundW M i)) := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp [weight_pair cs]

/-- Cutting the positive roots of a face by a supporting hyperplane preserves simplicity
of each simple root of the cut. This is the inclusion needed in the growing step. -/
theorem simpleRoots_insert_subset [DecidableEq B] (y : (B →₀ ℝ) → B →₀ ℝ)
    (f : Finset (B →₀ ℝ)) (b : B →₀ ℝ)
    (hside : (∀ x ∈ PhiY cs y f, 0 ≤ F16.CoxeterMatrix.geometricForm M x (y b)) ∨
             (∀ x ∈ PhiY cs y f, F16.CoxeterMatrix.geometricForm M x (y b) ≤ 0)) :
    PiY cs y (insert b f) ⊆ PiY cs y f := by
  classical
  let G := F16.CoxeterMatrix.geometricForm M
  rintro r ⟨⟨hpos, hperp⟩, hsimple⟩
  have hrb : G r (y b) = 0 := hperp b (Finset.mem_insert_self _ _)
  refine ⟨⟨hpos, fun a ha => hperp a (Finset.mem_insert_of_mem ha)⟩, ?_⟩
  rintro ⟨s, c, hs, hc, he⟩
  have hsum : ∑ x ∈ s, c x * G x (y b) = 0 := by
    calc _ = G (∑ x ∈ s, c x • x) (y b) := by
           simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
         _ = 0 := he ▸ hrb
  have hz (x : B →₀ ℝ) (hx : x ∈ s) : c x * G x (y b) = 0 := by
    rcases hside with h | h
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun z hz => mul_nonneg (hc z hz) (h z (hs hz).1))).mp hsum x hx
    · exact (Finset.sum_eq_zero_iff_of_nonpos (fun z hz => mul_nonpos_of_nonneg_of_nonpos
        (hc z hz) (h z (hs hz).1))).mp hsum x hx
  apply hsimple
  refine ⟨s.filter (fun z => c z ≠ 0), c, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx', hx0⟩ := Finset.mem_filter.mp hx
    refine ⟨⟨(hs hx').1.1, ?_⟩, (hs hx').2⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact (mul_eq_zero.mp (hz x hx')).resolve_left hx0
    · exact (hs hx').1.2 _ ha
  · intro x hx; exact hc x (Finset.mem_filter.mp hx).1
  · rw [he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : c x = 0 <;> simp [h]

/-- The explicit wall pairing, in simple-root coordinates of both vectors. -/
theorem lambda_pair (χ : Bicolouring cs) (r x : B →₀ ℝ) :
    2 * F16.CoxeterMatrix.geometricForm M r (yM χ false x) =
      ∑ i : B, r i * (x i * TWU.epsCol χ i) := by
  classical
  have he : (∑ i : B, r i • simpleRoot i) = r := by ext j; simp [simpleRoot]
  conv_lhs => rw [← he]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_left_comm, lambda_simple_pair χ]

/-- A positive root supported at a single node is the simple root at that node. -/
theorem eq_simple_of_support {r : B →₀ ℝ} (hr : r ∈ positiveRoots cs) (i : B)
    (hs : ∀ j, j ≠ i → r j = 0) : r = simpleRoot i := by
  classical
  have he : r = r i • simpleRoot i := by
    ext j
    by_cases h : j = i
    · subst j; simp [simpleRoot]
    · simp [simpleRoot, h, hs j h]
  have h₁ := root_square_eq_one hr.1
  conv at h₁ => lhs; rw [he]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h₁
  have h₂ : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
    F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i
  rw [h₂, mul_one] at h₁
  have h₃ : r i = 1 := by nlinarith [hr.2 i, sq_nonneg (r i - 1)]
  simpa [h₃] using he

/-- An ambient simple root lying in the perpendicular subsystem remains simple there. -/
theorem simpleRoot_mem_PiY (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) (i : B)
    (hi : simpleRoot i ∈ PhiY cs y f) : simpleRoot i ∈ PiY cs y f := by
  classical
  refine ⟨hi, ?_⟩
  rintro ⟨s, c, hs, hc, he⟩
  have coord (j : B) : simpleRoot i j = ∑ z ∈ s, c z * z j := by
    simpa [Finsupp.finsetSum_apply, smul_eq_mul] using DFunLike.congr_fun he j
  have forced (z : B →₀ ℝ) (hz : z ∈ s) (hcz : c z ≠ 0) : z = simpleRoot i := by
    apply eq_simple_of_support (hs hz).1.1
    intro j hji
    have hj : ∑ q ∈ s, c q * q j = 0 := by simpa [simpleRoot, Ne.symm hji] using (coord j).symm
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun q hq => mul_nonneg (hc q hq) ((hs hq).1.1.2 j))).mp hj z hz
    exact (mul_eq_zero.mp hzero).resolve_left hcz
  have vanish (z : B →₀ ℝ) (hz : z ∈ s) : c z = 0 := by
    by_contra hn
    exact (hs hz).2 (forced z hz hn)
  have hz : ∑ z ∈ s, c z * z i = 0 := Finset.sum_eq_zero fun z hz => by rw [vanish z hz, zero_mul]
  simpa [simpleRoot, hz] using coord i

noncomputable def signedAxis (s : B → Bool) (i : B) : B →₀ ℝ :=
  if s i then simpleRoot i else -simpleRoot i

/-- The wall pairing on a signed coordinate axis is a single coordinate, with its colour sign. -/
theorem signedAxis_pair (χ : Bicolouring cs) (r : B →₀ ℝ) (s : B → Bool) (i : B) :
    2 * F16.CoxeterMatrix.geometricForm M r (yM χ false (signedAxis s i)) =
      if s i = χ.colour i then r i else -r i := by
  classical
  rw [lambda_pair]
  rw [Finset.sum_eq_single i]
  · cases a : s i <;> cases b : χ.colour i <;> simp [signedAxis, simpleRoot, TWU.epsCol, a, b]
  · intro j _ h
    cases a : s i <;> simp [signedAxis, simpleRoot, a, Ne.symm h]
  · simp

theorem simpleRoot_positive (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ positiveRoots cs := by
  classical
  refine ⟨⟨1, i, by simp⟩, fun j => ?_⟩
  by_cases h : i = j <;> simp [simpleRoot, h]

theorem mem_aPos (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    x ∈ aPos cs ↔ x ∈ positiveRoots cs ∨ ∃ i, x = -simpleRoot i := by
  classical
  unfold aPos
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨⟨w,i⟩, hw⟩, hp⟩ | ⟨i,hi⟩)
    · exact Or.inl ⟨⟨w,i,hw⟩, hp⟩
    · exact Or.inr ⟨i, hi.symm⟩
  · rintro (⟨⟨w,i,hw⟩, hp⟩ | ⟨i,hi⟩)
    · exact Or.inl ⟨⟨(w,i),hw⟩, hp⟩
    · exact Or.inr ⟨i, hi.symm⟩

theorem mem_gamma (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    f ∈ gammaC χ ↔ f ⊆ aPos cs ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b := by
  classical
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]

/-- For a full cluster, its wall roots give the basis dual to the weight vectors after
normalizing each root by its pairing with the opposite label. -/
theorem expansion_in_wall_roots (H : ClusterFanWalls χ) {C : Finset (B →₀ ℝ)}
    (hC : IsCluster χ C) :
    let y := yM χ false
    let G := F16.CoxeterMatrix.geometricForm M
    let w := wallR cs y C
    (∀ a ∈ C, w a ∈ positiveRoots cs ∧ (∀ b ∈ C, b ≠ a → G (w a) (y b) = 0) ∧ G (w a) (y a) ≠ 0) ∧
    ∀ z : B →₀ ℝ, z = ∑ a ∈ C, (G z (y a) / G (w a) (y a)) • w a := by
  classical
  let y := yM χ false
  let G := F16.CoxeterMatrix.geometricForm M
  let w := wallR cs y C
  obtain ⟨c, repr, _⟩ := cluster_coordinates C hC.2 (H.independent C hC)
  have wall (a) (ha : a ∈ C) :
      w a ∈ positiveRoots cs ∧ (∀ b ∈ C, b ≠ a → G (w a) (y b) = 0) ∧ G (w a) (y a) ≠ 0 := by
    have hr : w a ∈ positiveRoots cs ∧ ∀ b ∈ C, b ≠ a → G (w a) (y b) = 0 :=
      Classical.epsilon_spec (H.wall C hC a ha)
    refine ⟨hr.1, hr.2, ?_⟩
    intro hz
    have he := pair_expansion_at_wall ha y (w a) hr.2 (c (w a))
    change G (w a) (∑ b ∈ C, c (w a) b • y b) = _ at he
    rw [← repr (w a)] at he
    have hu := root_square_eq_one hr.1.1
    change G (w a) (w a) = 1 at hu
    change G (w a) (w a) = _ * G (w a) (y a) at he
    rw [hu, hz, mul_zero] at he; exact one_ne_zero he
  refine ⟨wall, ?_⟩
  intro z
  let t (a : B →₀ ℝ) := G z (y a) / G (w a) (y a)
  let z' := ∑ a ∈ C, t a • w a
  change z = z'
  apply sub_eq_zero.mp
  apply eq_zero_of_simple_perp cs
  intro i
  have sym := F2.CoxGeom.CoxeterMatrix.geometricForm_comm M (simpleRoot i) (z - z')
  change G (simpleRoot i) (z - z') = G (z - z') (simpleRoot i) at sym
  change G (simpleRoot i) (z - z') = 0
  rw [sym]
  rw [repr (simpleRoot i), map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  simp only [map_smul, smul_eq_mul]
  apply mul_eq_zero_of_right
  change G (z - z') (y b) = 0
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  symm
  change G (∑ a ∈ C, t a • w a) (y b) = G z (y b)
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem b hb (fun a ha hne => by rw [(wall a ha).2.1 b hb hne.symm, mul_zero])]
  exact div_mul_cancel₀ _ (wall b hb).2.2

/-- Two proportional positive roots coincide in the canonical normalization. -/
theorem eq_of_proportional_positive {r z : B →₀ ℝ} (hr : r ∈ positiveRoots cs)
    (hz : z ∈ positiveRoots cs) {k : ℝ} (he : z = k • r) : z = r := by
  obtain ⟨η,hη⟩ := dominant_direction cs
  have p := hη z hz
  rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul] at p
  have hk := pos_of_mul_pos_left p (hη r hr).le
  have hs := root_square_eq_one hz.1
  simp only [he, map_smul, LinearMap.smul_apply, smul_eq_mul, root_square_eq_one hr.1, mul_one] at hs
  have : k = 1 := by nlinarith
  simpa [this] using he

/-- Coefficient of the wall root opposite `a` in the expansion of `z`. -/
noncomputable def wallCoeff (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (z a : B →₀ ℝ) : ℝ :=
  F16.CoxeterMatrix.geometricForm M z (yM χ false a) /
    F16.CoxeterMatrix.geometricForm M (wallR cs (yM χ false) C a) (yM χ false a)

/-- A product of simple reflections leaves every coordinate outside its index set fixed. -/
theorem product_outside_coordinate (cs : CoxeterSystem M W)
    (S : Finset B) (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple))
    {i : B} (hi : i ∉ S) (x : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple comm) x i = x i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have hji : j ≠ i := fun e => hi (e ▸ Finset.mem_insert_self j S)
    have hS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, map_mul, Module.End.mul_apply]
    change F2.CoxGeom.CoxeterSystem.geometricRepresentation cs (cs.simple j) _ i = _
    rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple,
      F2.CoxGeom.CoxeterMatrix.geometricReflection_apply]
    simpa [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, hji] using ih _ hS

/-- Commuting distinct simple reflections fix one another's simple roots. -/
theorem commuting_reflection_fixes (cs : CoxeterSystem M W) {i j : B} (hne : i ≠ j)
    (hc : Commute (cs.simple i) (cs.simple j)) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (simpleRoot i) = simpleRoot i := by
  classical
  let ρ := F16.CoxeterSystem.geometricRepresentation cs
  have outside (u k : B) (h : u ≠ k) (v : B →₀ ℝ) : ρ (cs.simple u) v k = v k := by
    change F2.CoxGeom.CoxeterSystem.geometricRepresentation cs (cs.simple u) v k = v k
    rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple,
      F2.CoxGeom.CoxeterMatrix.geometricReflection_apply]
    simp [Finsupp.sub_apply, h]
  have hn : ρ (cs.simple i) (simpleRoot i) = -simpleRoot i := by
    change F2.CoxGeom.CoxeterSystem.geometricRepresentation cs (cs.simple i) _ = _
    rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple]
    exact F2.CoxGeom.CoxeterMatrix.geometricReflection_apply_single_self M i
  have e := congrArg (fun w => ρ w (simpleRoot i)) hc.eq
  simp only [map_mul, Module.End.mul_apply, hn, map_neg] at e
  ext k
  by_cases hk : i = k
  · subst k; exact outside j i hne.symm _
  · have eqn := DFunLike.congr_fun e k
    rw [outside i k hk, Finsupp.neg_apply] at eqn
    change ρ (cs.simple j) (simpleRoot i) k = _
    rw [show simpleRoot i k = (0:ℝ) by simp [simpleRoot, hk]]
    linarith

/-- On a white coordinate the first exceptional branch of rotation still has
the same coordinate as the linear Coxeter element. -/
theorem rotation_white_coordinate (χ : Bicolouring cs) {i : B} (hw : χ.colour i = false)
    (x : B →₀ ℝ) (hn : ¬ ∃ j, χ.colour j = true ∧ x = -simpleRoot j) :
    Rphi χ x i = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x i := by
  classical
  let ρ := F16.CoxeterSystem.geometricRepresentation cs
  have own (S : Finset B) (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple))
      (white : ∀ j ∈ S, χ.colour j = false) (k : B) (hk : χ.colour k = false) :
      ρ (S.noncommProd cs.simple comm) (simpleRoot k) = if k ∈ S then -simpleRoot k else simpleRoot k := by
    induction S using Finset.induction_on with
    | empty => simp [ρ]
    | @insert j S hj ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, map_mul, Module.End.mul_apply,
        ih _ (fun l hl => white l (Finset.mem_insert_of_mem hl))]
      by_cases he : k = j
      · subst j
        have eqn : ρ (cs.simple k) (simpleRoot k) = -simpleRoot k := by
          change F2.CoxGeom.CoxeterSystem.geometricRepresentation cs (cs.simple k) _ = _
          rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple]
          exact F2.CoxGeom.CoxeterMatrix.geometricReflection_apply_single_self M k
        simp [hj, eqn]
      · have eqn := commuting_reflection_fixes cs he (χ.comm k j (hk.trans (white j (Finset.mem_insert_self j S)).symm))
        change ρ (cs.simple j) (simpleRoot k) = simpleRoot k at eqn
        by_cases h : k ∈ S <;> simp [h, he, eqn]
  unfold Rphi
  split
  · rename_i hx
    obtain ⟨k,hk,rfl⟩ := hx
    change _ = ρ (χ.prod true * χ.prod false) _ i
    rw [map_mul, Module.End.mul_apply]
    let S := fun b : Bool => Finset.univ.filter (fun j => χ.colour j = b)
    have hc (b) : ((S b : Finset B) : Set B).Pairwise (Function.onFun Commute cs.simple) := by
      intro l hl j hj _
      exact χ.comm _ _ ((Finset.mem_filter.mp hl).2.trans (Finset.mem_filter.mp hj).2.symm)
    let v := ρ (χ.prod false) (simpleRoot k)
    change (-simpleRoot k) i = ρ ((S true).noncommProd cs.simple (hc true)) v i
    have hi : i ∉ S true := by simp [S, hw]
    exact (show (-simpleRoot k) i = v i by
      change _ = ρ ((S false).noncommProd cs.simple (hc false)) (simpleRoot k) i
      rw [own _ _ (fun _ h => (Finset.mem_filter.mp h).2) k hk]
      simp [hk]).trans (product_outside_coordinate cs (S true) (hc true) hi v).symm
  · simp

/-- Up to the first negative simple or white simple label, rotation acts linearly on
the whole set. At that first label a coordinate separates it from the compatible labels. -/
theorem first_rotation_pivot (χ : Bicolouring cs) (S : Finset (B →₀ ℝ))
    (hit : ∃ a ∈ S, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i)
    (sync : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ k i, (Rphi χ)^[k] a = -simpleRoot i →
      ((Rphi χ)^[k] b) i = 0) :
    ∃ a ∈ S, ∃ L : Module.End ℝ (B →₀ ℝ), ∃ i : B,
      L a i ≠ 0 ∧ ∀ b ∈ S, a ≠ b → L b i = 0 := by
  classical
  let Q := F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
  let z := fun (k : ℕ) (b : B →₀ ℝ) => (Rphi χ)^[k] b
  let mark := fun (k : ℕ) => ∃ a ∈ S, (∃ i, z k a = -simpleRoot i) ∨
    ∃ i, χ.colour i = false ∧ z k a = simpleRoot i
  have ex : ∃ k, mark k := by
    obtain ⟨a,ha,k,i,he⟩ := hit
    exact ⟨k,a,ha,Or.inl ⟨i,he⟩⟩
  let m := Nat.find ex
  have prev {k : ℕ} (hk : k < m) : ¬ mark k := Nat.find_min ex hk
  have step (k : ℕ) (a : B →₀ ℝ) : z (k+1) a = Rphi χ (z k a) := Function.iterate_succ_apply' _ _ _
  have lin (k : ℕ) (hk : k ≤ m) (a : B →₀ ℝ) (ha : a ∈ S) : z k a = (Q ^ k) a := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      have hn := prev (show k < m by omega)
      have h₁ : ¬ ∃ i, χ.colour i = false ∧ z k a = simpleRoot i := fun h => hn ⟨a,ha,Or.inr h⟩
      have h₂ : ¬ ∃ i, χ.colour i = true ∧ z k a = -simpleRoot i := by
        rintro ⟨i,_,he⟩; exact hn ⟨a,ha,Or.inl ⟨i,he⟩⟩
      rw [step, Rphi, ite_eq_right h₁, ite_eq_right h₂, ih (by omega), pow_succ', Module.End.mul_apply]
  by_cases neg : ∃ a ∈ S, ∃ i, z m a = -simpleRoot i
  · obtain ⟨a,ha,i,e⟩ := neg
    refine ⟨a,ha,Q^m,i,?_,?_⟩
    · rw [← lin m le_rfl a ha,e]; simp [simpleRoot]
    · intro b hb ne
      rw [← lin m le_rfl b hb]; exact sync a ha b hb ne m i e
  · obtain ⟨a,ha,marka⟩ := Nat.find_spec ex
    obtain ⟨i,hi,e⟩ := marka.resolve_left (fun h => neg ⟨a,ha,h⟩)
    have eqn (b) (hb : b ∈ S) : z (m+1) b i = (Q ^ (m+1)) b i := by
      have no : ¬ ∃ j, χ.colour j = true ∧ z m b = -simpleRoot j := by
        rintro ⟨j,_,he⟩; exact neg ⟨b,hb,j,he⟩
      rw [step, rotation_white_coordinate χ hi _ no, lin m le_rfl b hb, pow_succ', Module.End.mul_apply]
    have he : z (m+1) a = -simpleRoot i := by
      have hx : ∃ j, χ.colour j = false ∧ z m a = simpleRoot j := ⟨i,hi,e⟩
      rw [step,Rphi,ite_eq_left hx,e]
    refine ⟨a,ha,Q^(m+1),i,?_,?_⟩
    · rw [← eqn a ha,he]; simp [simpleRoot]
    · intro b hb ne
      rw [← eqn b hb]; exact sync a ha b hb ne (m+1) i he

theorem lambda_left_inverse (χ : Bicolouring cs) :
    ∃ L : Module.End ℝ (B →₀ ℝ), ∀ a, L (yM χ false a) = a := by
  classical
  let G := F16.CoxeterMatrix.geometricForm M
  let e := Finsupp.linearEquivFunOnFinite ℝ ℝ B
  refine ⟨e.symm.toLinearMap.comp (LinearMap.pi fun i => (2 * TWU.epsCol χ i) • G (simpleRoot i)), ?_⟩
  intro a; ext i
  change (2 * TWU.epsCol χ i) * G (simpleRoot i) (yM χ false a) = a i
  have he := lambda_simple_pair χ a i
  change 2 * G (simpleRoot i) _ = _ at he
  cases h : χ.colour i <;> simp [TWU.epsCol, h] at he ⊢ <;> linarith

/-- The negative-simple compatibility rule implies independence on every face.
The orbit meeting needed for a non-singleton support is already witnessed by Compat. -/
theorem face_independent_of_rotation (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hc : C ∈ gammaC χ)
    (sync : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ∀ k i, (Rphi χ)^[k] a = -simpleRoot i →
      ((Rphi χ)^[k] b) i = 0) :
    LinearIndependent ℝ (fun a : C => yM χ false (a : B →₀ ℝ)) := by
  classical
  obtain ⟨inv,hinv⟩ := lambda_left_inverse χ
  rw [Fintype.linearIndependent_iff]
  intro g hg b₀
  let t := fun a : B →₀ ℝ => if h : a ∈ C then g ⟨a,h⟩ else 0
  have eqn : ∑ a ∈ C, t a • a = 0 := by
    rw [← C.sum_attach]
    simpa [t,map_sum,map_smul,hinv] using congrArg inv hg
  let S := C.filter (fun a => t a ≠ 0)
  have hz : ∑ a ∈ S, t a • a = 0 := by
    rw [← eqn]
    apply Finset.sum_subset (Finset.filter_subset _ C)
    intro a ha hout
    have he : t a = 0 := by by_contra ne; exact hout (Finset.mem_filter.mpr ⟨ha,ne⟩)
    rw [he,zero_smul]
  by_contra nz
  have hb : b₀.val ∈ S := Finset.mem_filter.mpr ⟨b₀.property, by simpa [t,b₀.property] using nz⟩
  have sub : S ⊆ C := Finset.filter_subset _ _
  have vanish (L : Module.End ℝ (B →₀ ℝ)) (i : B) :
      ∑ a ∈ S, t a * L a i = 0 := by
    have e := DFunLike.congr_fun (congrArg L hz) i
    simpa [map_sum, map_smul, Finsupp.smul_apply] using e
  have p : ∃ a ∈ S, ∃ L : Module.End ℝ (B →₀ ℝ), ∃ i : B,
      L a i ≠ 0 ∧ ∀ b ∈ S, a ≠ b → L b i = 0 := by
    by_cases other : ∃ b ∈ S, b₀.val ≠ b
    · obtain ⟨b,hb',ne⟩ := other
      obtain ⟨k,i,e,_⟩ := ((mem_gamma χ C).mp hc).2 _ b₀.property b (sub hb') ne
      exact first_rotation_pivot χ S ⟨_,hb,k,i,e⟩ (fun a ha b hb => sync a (sub ha) b (sub hb))
    · have dne : b₀.val ≠ 0 := by
        intro he
        rcases (mem_aPos cs _).mp (((mem_gamma χ _).mp hc).1 b₀.property) with hp | ⟨i,hi⟩
        · have h := root_square_eq_one hp.1; simp [he] at h
        · have h := DFunLike.congr_fun (hi.symm.trans he) i; simp [simpleRoot] at h
      obtain ⟨i,hi⟩ : ∃ i, b₀.val i ≠ 0 := by
        by_contra! h; exact dne (Finsupp.ext fun j => h j)
      exact ⟨_,hb,LinearMap.id,i,hi,fun b h ne => (other ⟨b,h,ne⟩).elim⟩
  obtain ⟨a,ha,L,i,hn,hoff⟩ := p
  have h := vanish L i
  rw [Finset.sum_eq_single_of_mem a ha (fun b hb ne => by rw [hoff b hb ne.symm, mul_zero])] at h
  exact (mul_ne_zero (Finset.mem_filter.mp ha).2 hn) h

/-- At a growing step the signed cluster must actually contain the negative
simple label. Evaluate its coordinate expansion at the vanishing node of the face. -/
theorem forced_negative_simple (H : ClusterFanWalls χ) {C f : Finset (B →₀ ℝ)}
    (hC : IsCluster χ C) (i : B) (hf : ∀ b ∈ f, b i = 0) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hi : (σ : ℝ) = -TWU.epsCol χ i)
    (hs : ∀ a ∈ C, a ∉ f → wallSign cs (yM χ false) C a = σ) : -simpleRoot i ∈ C := by
  classical
  let y := yM χ false
  let G := F16.CoxeterMatrix.geometricForm M
  let v := y (-simpleRoot i)
  have p (r : B →₀ ℝ) : 2 * G r v = (σ : ℝ) * r i := by
    have h := signedAxis_pair χ r (fun _ => false) i
    change 2 * G r v = _ at h
    rw [hi]
    cases e : χ.colour i <;> simpa [e, TWU.epsCol] using h
  obtain ⟨t, repr, _⟩ := cluster_coordinates C hC.2 (H.independent C hC)
  change ∀ z, z = ∑ b ∈ C, t z b • y b at repr
  obtain ⟨wall, _⟩ := expansion_in_wall_roots H hC
  have nonneg (a) (ha : a ∈ C) (hn : a ∉ f) : 0 ≤ t v a := by
    let w := wallR cs y C a
    obtain ⟨hw,hoff,hne⟩ := wall a ha
    have he := pair_expansion_at_wall ha y w hoff (t v)
    change G w (∑ b ∈ C, t v b • y b) = t v a * G w (y a) at he
    rw [← repr v] at he
    have hp := p w
    rw [he] at hp
    have hwi : 0 ≤ w i := hw.2 i
    have sign := hs a ha hn
    change (if 0 < G w (y a) then (1:ℤ) else -1) = σ at sign
    change G w (y a) ≠ 0 at hne
    rcases hσ with rfl | rfl
    · have pos : 0 < G w (y a) := by
        split at sign
        · assumption
        · norm_num at sign
      norm_num at hp
      exact nonneg_of_mul_nonneg_left (show 0 ≤ t v a * G w (y a) by linarith) pos
    · have neg : G w (y a) < 0 := by
        split at sign
        · norm_num at sign
        · exact lt_of_le_of_ne (le_of_not_gt (by assumption)) hne
      norm_num at hp
      exact nonneg_of_mul_nonpos_left (show t v a * G w (y a) ≤ 0 by linarith) neg
  by_contra hnot
  have label (b) (hb : b ∈ C) : 0 ≤ b i := by
    rcases (mem_aPos cs _).mp (((mem_gamma χ C).mp hC.1).1 hb) with hr | ⟨j,rfl⟩
    · exact hr.2 i
    · have ne : j ≠ i := fun e => hnot (e ▸ hb)
      simp [simpleRoot,ne]
  obtain ⟨L,hL⟩ := lambda_left_inverse χ
  have e := DFunLike.congr_fun (congrArg L (repr v)) i
  change L (yM χ false (-simpleRoot i)) i = _ at e
  simp only [hL, map_sum, map_smul, y, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.neg_apply] at e
  have lower : 0 ≤ ∑ b ∈ C, t v b * b i := by
    apply Finset.sum_nonneg
    intro b hb
    by_cases hbf : b ∈ f
    · rw [hf b hbf,mul_zero]
    · exact mul_nonneg (nonneg b hb hbf) (label b hb)
  rw [show simpleRoot i i = (1 : ℝ) by simp [simpleRoot]] at e
  linarith

/-- Clause two of (C1) at an arbitrary negative-simple visit of a face label. -/
theorem face_rotation_coordinate (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)}
    (hC : C ∈ gammaC χ) (a : B →₀ ℝ) (ha : a ∈ C) (b : B →₀ ℝ) (hb : b ∈ C)
    (hne : a ≠ b) (k : ℕ) (i : B) (hi : (Rphi χ)^[k] a = -simpleRoot i) :
    ((Rphi χ)^[k] b) i = 0 := by
  obtain ⟨sub, compat⟩ := (mem_gamma χ C).mp hC
  exact ((F49.compat_c1 cs χ).2 a (sub ha) b (sub hb) k i hi).mp (compat a ha b hb hne)

open Classical in
theorem rphi_mem_aPos_i [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Rphi χ a ∈ aPos cs := by
  exact F49.C1Api.iterate_mem cs χ ha 1

open Classical in
theorem compat_rphi_iff_i [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b := by
  intro a ha b hb
  obtain ⟨k, i, hk⟩ := (F49.rot_neg cs χ).1 (Rphi χ a) (rphi_mem_aPos_i cs χ ha)
  have h1 := (F49.compat_c1 cs χ).2 (Rphi χ a) (rphi_mem_aPos_i cs χ ha) (Rphi χ b) (rphi_mem_aPos_i cs χ hb) k i hk
  have hk' : (Rphi χ)^[k + 1] a = -simpleRoot i := by
    rw [Function.iterate_succ_apply]; exact hk
  have h2 := (F49.compat_c1 cs χ).2 a ha b hb (k + 1) i hk'
  rw [h1, h2, Function.iterate_succ_apply]

open Classical in
theorem compat_iterate_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ ((Rphi χ)^[k] a) ((Rphi χ)^[k] b) ↔ Compat χ a b := by
  induction k with
  | zero => intro a _ b _; exact Iff.rfl
  | succ k ih =>
    intro a ha b hb
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      compat_rphi_iff_i cs χ _ (F49.C1Api.iterate_mem cs χ ha k) _ (F49.C1Api.iterate_mem cs χ hb k)]
    exact ih a ha b hb

open Classical in
theorem exists_period [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ∈ aPos cs, (Rphi χ)^[N] a = a := by
  classical
  have hb := (F49.BaseApi.tau_aPos16 cs χ).2
  let e : Equiv.Perm ↥(aPos cs : Set (B →₀ ℝ)) := Set.BijOn.equiv _ hb
  refine ⟨orderOf e, orderOf_pos e, fun a ha => ?_⟩
  have h2 : ∀ n : ℕ, (((e ^ n) ⟨a, ha⟩ : ↥(aPos cs : Set (B →₀ ℝ))) : B →₀ ℝ) = (Rphi χ)^[n] a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
      rfl
  rw [← h2, pow_orderOf_eq_one]
  rfl

open Classical in
theorem image_iterate_mem_gammaC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : ℕ) (f : Finset (B →₀ ℝ)) (hf : f ⊆ aPos cs) :
    (f.image (Rphi χ)^[k] ∈ gammaC χ ↔ f ∈ gammaC χ) ∧ (f.image (Rphi χ)^[k]).card = f.card := by
  have hinj : Set.InjOn (Rphi χ)^[k] (f : Set (B →₀ ℝ)) :=
    (F49.C1Api.iterate_injOn cs χ k).mono (Finset.coe_subset.2 hf)
  refine ⟨?_, Finset.card_image_of_injOn hinj⟩
  rw [F16.CpfApi.mem_gammaC_iff, F16.CpfApi.mem_gammaC_iff]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hf, fun a ha b hb hab => ?_⟩
    have := h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
      (fun he => hab (hinj ha hb he))
    exact (compat_iterate_iff cs χ k a (hf ha) b (hf hb)).1 this
  · rintro ⟨-, h⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact F49.C1Api.iterate_mem cs χ (hf ha) k
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      exact (compat_iterate_iff cs χ k a (hf ha) b (hf hb)).2 (h a ha b hb (fun he => hxy (he ▸ rfl)))

open Classical in
theorem negSimple_mem_gammaC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (Finset.univ.image fun i : B => -simpleRoot i) ∈ gammaC χ ∧
      (Finset.univ.image fun i : B => -simpleRoot i).card = Fintype.card B := by
  have hinj : Function.Injective (fun i : B => -simpleRoot i) := by
    intro i j hij
    have h' : (Finsupp.single i (1 : ℝ)) = Finsupp.single j 1 := neg_injective hij
    exact Finsupp.single_left_injective one_ne_zero h'
  refine ⟨?_, ?_⟩
  · rw [F16.CpfApi.mem_gammaC_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (mem_aPos cs _).2 (Or.inr ⟨i,rfl⟩)
    · intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      have hji : j ≠ i := fun h => hxy (h ▸ rfl)
      exact ⟨0, i, rfl, F49.C1Api.neg_simpleRoot_ne hji⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

open Classical in
theorem exists_link [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (P : Prop)
    (h : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (ι : W' →* W),
      Function.Injective e → (∀ k, k ≠ i ↔ ∃ k', e k' = k) → (∀ k l, M' k l = M (e k) (e l)) →
      (∀ k, χ'.colour k = χ.colour (e k)) → Function.Injective ι → (∀ k, ι (cs'.simple k) = cs.simple (e k)) →
      Fintype.card B' + 1 = Fintype.card B → P) : P := by
  classical
  let K : Set B := {k | k ≠ i}
  let cs' := (F13.restrictMatrix M K).toCoxeterSystem
  obtain ⟨ι,hι⟩ := F49.BaseApi.exists_lift cs cs' Subtype.val (fun _ _ => rfl)
  have inj : Function.Injective ι := by
    intro g l he
    apply F8.geometricRepresentation_injective cs'
    apply LinearMap.ext
    intro v
    apply Finsupp.mapDomain_injective (M := ℝ) Subtype.val_injective
    exact (F49.BaseApi.transport_apply cs cs' Subtype.val (fun _ _ => rfl) ι hι g v).symm.trans
      ((congrArg (fun w => F16.CoxeterSystem.geometricRepresentation cs w (Finsupp.mapDomain Subtype.val v)) he).trans
        (F49.BaseApi.transport_apply cs cs' Subtype.val (fun _ _ => rfl) ι hι l v))
  letI : Finite (F13.restrictMatrix M K).Group := Finite.of_injective ι inj
  have hcomm : ∀ k l : K, χ.colour k.1 = χ.colour l.1 → Commute (cs'.simple k) (cs'.simple l) := by
    intro k l hkl
    have hc := (χ.comm k.1 l.1 hkl).eq
    apply inj
    simpa only [map_mul,hι] using hc
  let χ' : Bicolouring cs' := ⟨fun k => χ.colour k.1, hcomm⟩
  refine h cs' χ' Subtype.val ι Subtype.val_injective ?_ ?_ ?_ inj hι ?_
  · intro k
    exact ⟨fun hk => ⟨⟨k, hk⟩, rfl⟩, fun ⟨k', hk'⟩ => hk' ▸ k'.2⟩
  · intro k l
    rfl
  · intro k
    rfl
  · rw [Fintype.card_subtype]
    have hfil : (Finset.univ.filter (fun k => k ∈ K)) = Finset.univ.erase i := by
      ext k
      simp [K]
    rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have := Fintype.card_pos_iff.2 ⟨i⟩
    omega

open Classical in
theorem subset_aPos_of_mem_gammaC {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    {cs : CoxeterSystem M W} {χ : Bicolouring cs} {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) :
    f ⊆ aPos cs :=
  ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).1

open Classical in
theorem singleton_mem_gammaC {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    ({a} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
  rw [F16.CpfApi.mem_gammaC_iff]
  refine ⟨Finset.singleton_subset_iff.2 ha, ?_⟩
  intro x hx y hy hxy
  rw [Finset.mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

open Classical in
theorem exists_inv_iter {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    ∃ k' : ℕ, ∀ a ∈ aPos cs,
      (Rphi χ)^[k'] ((Rphi χ)^[k] a) = a ∧ (Rphi χ)^[k] ((Rphi χ)^[k'] a) = a := by
  obtain ⟨N, hN, hfix⟩ := exists_period cs χ
  have hle : k + 1 ≤ N * (k + 1) := Nat.le_mul_of_pos_left _ hN
  refine ⟨N * (k + 1) - k, fun a ha => ?_⟩
  have h1 : N * (k + 1) - k + k = N * (k + 1) := by omega
  have h2 : k + (N * (k + 1) - k) = N * (k + 1) := by omega
  have h3 : (Rphi χ)^[N * (k + 1)] a = a := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed (hfix a ha) _
  constructor
  · rw [← Function.iterate_add_apply, h1]
    exact h3
  · rw [← Function.iterate_add_apply, h2]
    exact h3

open Classical in
theorem image_iter_back {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k k' : ℕ)
    (hk : ∀ a ∈ aPos cs, (Rphi χ)^[k'] ((Rphi χ)^[k] a) = a)
    (f : Finset (B →₀ ℝ)) (hf : f ⊆ aPos cs) :
    (f.image (Rphi χ)^[k]).image (Rphi χ)^[k'] = f := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    rw [hk z (hf hz)]
    exact hz
  · intro hx
    exact ⟨(Rphi χ)^[k] x, ⟨x, hx, rfl⟩, hk x (hf hx)⟩

open Classical in
theorem rot_face {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) :
    f.image (Rphi χ)^[k] ∈ gammaC χ ∧ (f.image (Rphi χ)^[k]).card = f.card := by
  have h := image_iterate_mem_gammaC cs χ k f (subset_aPos_of_mem_gammaC hf)
  exact ⟨h.1.2 hf, h.2⟩

open Classical in
theorem neg_simple_ne_mapDomain {B B' : Type} (e : B' → B) (i : B)
    (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k) (b' : B' →₀ ℝ) :
    -simpleRoot i ≠ Finsupp.mapDomain e b' := by
  intro h
  have hi : i ∉ Set.range e := by
    rintro ⟨k', hk'⟩
    exact ((hrange i).2 ⟨k', hk'⟩) rfl
  have h0 : Finsupp.mapDomain e b' i = 0 := Finsupp.mapDomain_of_notMem_range _ _ hi
  rw [← h] at h0
  have h1 : (-simpleRoot i : B →₀ ℝ) i = -1 := by
    rw [Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self]
  rw [h1] at h0
  norm_num at h0

open Classical in
theorem mapDomain_inj_real {B B' : Type} (e : B' → B) (he : Function.Injective e) :
    Function.Injective (Finsupp.mapDomain e : (B' →₀ ℝ) → (B →₀ ℝ)) :=
  Finsupp.mapDomain_injective he

open Classical in
theorem insert_neg_card {B B' : Type} (e : B' → B) (he : Function.Injective e) (i : B)
    (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k) (h : Finset (B' →₀ ℝ)) :
    (insert (-simpleRoot i) (h.image (Finsupp.mapDomain e))).card = h.card + 1 := by
  have hnot : -simpleRoot i ∉ h.image (Finsupp.mapDomain e) := by
    intro hmem
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hmem
    exact neg_simple_ne_mapDomain e i hrange b hb.symm
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (mapDomain_inj_real e he)]

open Classical in
theorem insert_image_inj {B B' : Type} (e : B' → B) (he : Function.Injective e) (i : B)
    (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k) {h1 h2 : Finset (B' →₀ ℝ)}
    (heq : insert (-simpleRoot i) (h1.image (Finsupp.mapDomain e)) =
      insert (-simpleRoot i) (h2.image (Finsupp.mapDomain e))) : h1 = h2 := by
  have hn : ∀ h : Finset (B' →₀ ℝ), -simpleRoot i ∉ h.image (Finsupp.mapDomain e) := by
    intro h hmem
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hmem
    exact neg_simple_ne_mapDomain e i hrange b hb.symm
  have e1 : (insert (-simpleRoot i) (h1.image (Finsupp.mapDomain e))).erase (-simpleRoot i) =
      (insert (-simpleRoot i) (h2.image (Finsupp.mapDomain e))).erase (-simpleRoot i) := by
    rw [heq]
  rw [Finset.erase_insert (hn h1), Finset.erase_insert (hn h2)] at e1
  exact Finset.image_injective (mapDomain_inj_real e he) e1

open Classical in
theorem link_pkg {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (P : Prop)
    (h : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B),
      Function.Injective e → (∀ k, k ≠ i ↔ ∃ k', e k' = k) → Fintype.card B' + 1 = Fintype.card B →
      (∀ f : Finset (B →₀ ℝ), (f ∈ gammaC χ ∧ -simpleRoot i ∈ f) ↔
        ∃ g ∈ gammaC χ', f = insert (-simpleRoot i) (g.image (Finsupp.mapDomain e))) → P) : P :=
  exists_link cs χ i P (fun cs' χ' e _ι he hrange hM hc _hι _hιs hcard =>
    h cs' χ' e he hrange hcard (fun f => F49.link_neg cs χ i cs' χ' e he hrange hM hc f))

open Classical in
theorem pure_aux : ∀ (n : ℕ) {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs), Fintype.card B = n →
    ∀ f ∈ gammaC χ, f.card ≤ Fintype.card B ∧ ∃ g ∈ gammaC χ, f ⊆ g ∧ g.card = Fintype.card B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B W _ _ _ M cs χ hn f hf
    rcases f.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · subst h0
      obtain ⟨h1, h2⟩ := negSimple_mem_gammaC cs χ
      exact ⟨by simp, _, h1, Finset.empty_subset _, h2⟩
    · have hsub : f ⊆ aPos cs := subset_aPos_of_mem_gammaC hf
      obtain ⟨k, i, hki⟩ := (F49.rot_neg cs χ).1 a (hsub ha)
      obtain ⟨hf', hcf'⟩ := rot_face cs χ k hf
      have hmem' : -simpleRoot i ∈ f.image (Rphi χ)^[k] := Finset.mem_image.2 ⟨a, ha, hki⟩
      obtain ⟨k', hk'⟩ := exists_inv_iter cs χ k
      refine link_pkg cs χ i _ ?_
      intro B' W' _ _ _ M' cs' χ' e he hrange hcard hlink
      obtain ⟨g, hg, hfg⟩ := (hlink _).1 ⟨hf', hmem'⟩
      obtain ⟨hgc, h, hh, hgh, hhc⟩ := ih (Fintype.card B') (by omega) cs' χ' rfl g hg
      have hH : insert (-simpleRoot i) (h.image (Finsupp.mapDomain e)) ∈ gammaC χ :=
        ((hlink _).2 ⟨h, hh, rfl⟩).1
      have hHcard : (insert (-simpleRoot i) (h.image (Finsupp.mapDomain e))).card = Fintype.card B := by
        rw [insert_neg_card e he i hrange h, hhc]
        exact hcard
      have hf'H : f.image (Rphi χ)^[k] ⊆ insert (-simpleRoot i) (h.image (Finsupp.mapDomain e)) := by
        rw [hfg]
        exact Finset.insert_subset_insert _ (Finset.image_subset_image hgh)
      have hcard_f : f.card ≤ Fintype.card B := by
        have h1 : f.card = (insert (-simpleRoot i) (g.image (Finsupp.mapDomain e))).card :=
          hcf'.symm.trans (congrArg Finset.card hfg)
        have h2 := Finset.card_insert_le (-simpleRoot i) (g.image (Finsupp.mapDomain e))
        have h3 : (g.image (Finsupp.mapDomain e)).card ≤ g.card := Finset.card_image_le
        omega
      obtain ⟨hH', hcH'⟩ := rot_face cs χ k' hH
      refine ⟨hcard_f, _, hH', ?_, ?_⟩
      · intro x hx
        exact Finset.mem_image.2 ⟨(Rphi χ)^[k] x, hf'H (Finset.mem_image.2 ⟨x, hx, rfl⟩),
          (hk' x (hsub hx)).1⟩
      · rw [hcH', hHcard]

open Classical in
theorem ridge_aux : ∀ (n : ℕ) {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs), Fintype.card B = n →
    ∀ g ∈ gammaC χ, g.card + 1 = Fintype.card B →
      ((gammaC χ).filter (fun f => g ⊆ f ∧ f.card = Fintype.card B)).card = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B W _ _ _ M cs χ hn g hg hgc
    by_cases h1 : Fintype.card B = 1
    ·
      have hg0 : g = ∅ := Finset.card_eq_zero.1 (by omega)
      obtain ⟨i⟩ : Nonempty B := Fintype.card_pos_iff.1 (by omega)
      have hu : ∀ j : B, j = i := F16.RkModel.uniq_of_card h1 i
      have hmem : ∀ a, a ∈ aPos cs ↔ a = simpleRoot i ∨ a = -simpleRoot i :=
        F16.RkModel.mem_aPos_iff cs i hu
      have hne : simpleRoot i ≠ -simpleRoot i := F16.RkModel.simpleRoot_ne_neg i
      have hset : (gammaC χ).filter (fun f => g ⊆ f ∧ f.card = Fintype.card B) =
          {({simpleRoot i} : Finset (B →₀ ℝ)), {-simpleRoot i}} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hg0,
          Finset.empty_subset, true_and]
        constructor
        · rintro ⟨hfγ, hfc⟩
          rw [h1] at hfc
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hfc
          have ha : a ∈ aPos cs := subset_aPos_of_mem_gammaC hfγ (Finset.mem_singleton_self a)
          rcases (hmem a).1 ha with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨singleton_mem_gammaC cs χ ((hmem _).2 (Or.inl rfl)), by rw [Finset.card_singleton, h1]⟩
          · exact ⟨singleton_mem_gammaC cs χ ((hmem _).2 (Or.inr rfl)), by rw [Finset.card_singleton, h1]⟩
      rw [hset]
      exact Finset.card_pair (fun h => hne (Finset.singleton_injective h))
    ·
      have hg1 : 0 < g.card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.1 hg1
      have hsub : g ⊆ aPos cs := subset_aPos_of_mem_gammaC hg
      obtain ⟨k, i, hki⟩ := (F49.rot_neg cs χ).1 a (hsub ha)
      obtain ⟨hg', hcg'⟩ := rot_face cs χ k hg
      have hmem' : -simpleRoot i ∈ g.image (Rphi χ)^[k] := Finset.mem_image.2 ⟨a, ha, hki⟩
      obtain ⟨k', hk'⟩ := exists_inv_iter cs χ k
      refine link_pkg cs χ i _ ?_
      intro B' W' _ _ _ M' cs' χ' e he hrange hcard hlink
      obtain ⟨g'', hg'', hgeq⟩ := (hlink _).1 ⟨hg', hmem'⟩
      have hg''c : g''.card + 1 = Fintype.card B' := by
        have h2 : (g.image (Rphi χ)^[k]).card = g''.card + 1 := by
          rw [hgeq]
          exact insert_neg_card e he i hrange g''
        omega
      have hIH := ih (Fintype.card B') (by omega) cs' χ' rfl g'' hg'' hg''c
      have hrot : ((gammaC χ).filter (fun f => g ⊆ f ∧ f.card = Fintype.card B)).card =
          ((gammaC χ).filter
            (fun f => g.image (Rphi χ)^[k] ⊆ f ∧ f.card = Fintype.card B)).card := by
        refine Finset.card_nbij' (fun f : Finset (B →₀ ℝ) => f.image (Rphi χ)^[k])
          (fun f : Finset (B →₀ ℝ) => f.image (Rphi χ)^[k']) ?_ ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter] at hf ⊢
          obtain ⟨hfγ, hgf, hfc⟩ := hf
          obtain ⟨hfγ', hfc'⟩ := rot_face cs χ k hfγ
          exact ⟨hfγ', Finset.image_subset_image hgf, hfc'.trans hfc⟩
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter] at hf ⊢
          obtain ⟨hfγ, hgf, hfc⟩ := hf
          obtain ⟨hfγ', hfc'⟩ := rot_face cs χ k' hfγ
          refine ⟨hfγ', ?_, hfc'.trans hfc⟩
          have hs := Finset.image_subset_image (f := (Rphi χ)^[k']) hgf
          rwa [image_iter_back cs χ k k' (fun a ha => (hk' a ha).1) g hsub] at hs
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter] at hf
          exact image_iter_back cs χ k k' (fun a ha => (hk' a ha).1) f (subset_aPos_of_mem_gammaC hf.1)
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter] at hf
          exact image_iter_back cs χ k' k (fun a ha => (hk' a ha).2) f (subset_aPos_of_mem_gammaC hf.1)
      have hlinkc : ((gammaC χ').filter (fun f => g'' ⊆ f ∧ f.card = Fintype.card B')).card =
          ((gammaC χ).filter
            (fun f => g.image (Rphi χ)^[k] ⊆ f ∧ f.card = Fintype.card B)).card := by
        refine Finset.card_nbij
          (fun h : Finset (B' →₀ ℝ) => insert (-simpleRoot i) (h.image (Finsupp.mapDomain e))) ?_ ?_ ?_
        · intro h hh
          simp only [Finset.mem_coe, Finset.mem_filter] at hh ⊢
          obtain ⟨hhγ, hgh, hhc⟩ := hh
          refine ⟨((hlink _).2 ⟨h, hhγ, rfl⟩).1, ?_, ?_⟩
          · rw [hgeq]
            exact Finset.insert_subset_insert _ (Finset.image_subset_image hgh)
          · rw [insert_neg_card e he i hrange h, hhc]
            exact hcard
        · intro h1' _ h2' _ heq
          exact insert_image_inj e he i hrange (h1 := h1') (h2 := h2') heq
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter] at hf
          obtain ⟨hfγ, hgf, hfc⟩ := hf
          have hnegf : -simpleRoot i ∈ f := hgf hmem'
          obtain ⟨h, hh, hfh⟩ := (hlink f).1 ⟨hfγ, hnegf⟩
          refine (Set.mem_image _ _ _).2 ⟨h, ?_, hfh.symm⟩
          simp only [Finset.mem_coe, Finset.mem_filter]
          refine ⟨hh, ?_, ?_⟩
          · intro y hy
            have hy1 : Finsupp.mapDomain e y ∈ g.image (Rphi χ)^[k] := by
              rw [hgeq]
              exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨y, hy, rfl⟩)
            have hy2 := hgf hy1
            rw [hfh] at hy2
            rcases Finset.mem_insert.1 hy2 with hy3 | hy3
            · exact absurd hy3.symm (neg_simple_ne_mapDomain e i hrange y)
            · obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 hy3
              rw [mapDomain_inj_real e he hzy] at hz
              exact hz
          · have hc := insert_neg_card e he i hrange h
            rw [← hfh, hfc] at hc
            omega
      exact hrot.trans (hlinkc.symm.trans hIH)

section FiniteFan

open Finset

variable {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

theorem crd_exists [FiniteDimensional ℝ V] (v : ι → V) (T : Finset ι)
    (hind : LinearIndependent ℝ (fun b : T => v b)) (hcard : T.card = Module.finrank ℝ V) :
    ∃ c : V →ₗ[ℝ] (ι → ℝ), (∀ y, y = ∑ b ∈ T, c y b • v b) ∧
      ∀ (a : ι → ℝ) (y : V), y = ∑ b ∈ T, a b • v b → ∀ b ∈ T, c y b = a b := by
  classical
  have hc : Fintype.card T = Module.finrank ℝ V := by simpa using hcard
  let bs : Module.Basis T ℝ V := basisOfLinearIndependentOfCardEqFinrank' (fun b : T => v b) hind hc
  have hbs : ∀ i : T, bs i = v i := fun i => by simp [bs]
  refine ⟨{ toFun := fun y b => if h : b ∈ T then bs.repr y ⟨b, h⟩ else 0
            map_add' := ?_, map_smul' := ?_ }, ?_, ?_⟩
  · intro y z; funext b; by_cases h : b ∈ T <;> simp [h]
  · intro r y; funext b; by_cases h : b ∈ T <;> simp [h]
  · intro y
    refine (bs.sum_repr y).symm.trans ?_
    rw [← Finset.sum_coe_sort T]
    apply Finset.sum_congr rfl
    intro i _
    simp [i.2, hbs]
  · intro a y hy b hb
    have h1 : y = ∑ i : T, a i • bs i := by
      rw [hy, ← Finset.sum_coe_sort T]
      apply Finset.sum_congr rfl
      intro i _
      rw [hbs]
    have h2 := bs.repr_sum_self (fun i : T => a i)
    rw [← h1] at h2
    have h3 := congrFun h2 ⟨b, hb⟩
    simpa [hb] using h3

end FiniteFan

section FiniteFan

open Finset

variable {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

theorem swap_id (v : ι → V) (S : Finset ι) (b0 b1 : ι) (κ : ℝ) (hκ : κ ≠ 0) (a : ι → ℝ)
    (hv1 : v b1 = κ • v b0 + ∑ b ∈ S, a b • v b) (ρ : ι → ℝ) (c : ℝ) :
    c • v b0 + ∑ b ∈ S, ρ b • v b = (c / κ) • v b1 + ∑ b ∈ S, (ρ b - c / κ * a b) • v b := by
  have h1 : ∑ b ∈ S, (ρ b - c / κ * a b) • v b
      = ∑ b ∈ S, ρ b • v b - (c / κ) • ∑ b ∈ S, a b • v b := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [sub_smul, mul_smul]
  have h2 : c / κ * κ = c := by field_simp
  rw [h1, hv1, smul_add, smul_smul, h2]
  abel

end FiniteFan

section FiniteFan

open Finset

variable {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

open Filter Topology in
theorem exist_abs [FiniteDimensional ℝ V] (v : ι → V) (F : Finset (Finset ι))
    (hsub : ∀ S ∈ F, ∀ S' : Finset ι, S' ⊆ S → S' ∈ F)
    (hind : ∀ S ∈ F, LinearIndependent ℝ (fun b : S => v b))
    (hunq : ∀ S ∈ F, ∀ S' ∈ F, ∀ t t' : ι → ℝ, (∀ b ∈ S, 0 < t b) → (∀ b ∈ S', 0 < t' b) →
        ∑ b ∈ S, t b • v b = ∑ b ∈ S', t' b • v b → S = S')
    (hex : ∃ T ∈ F, T.card = Module.finrank ℝ V)
    (hridge : ∀ S ∈ F, S.card + 1 = Module.finrank ℝ V → ∀ b0 ∉ S, insert b0 S ∈ F →
        ∃ b1 ∉ S, b1 ≠ b0 ∧ insert b1 S ∈ F)
    (y : V) : ∃ S ∈ F, ∃ t : ι → ℝ, (∀ b ∈ S, 0 < t b) ∧ y = ∑ b ∈ S, t b • v b := by
  classical
  by_contra hy
  push_neg at hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Module.finrank ℝ V := ⟨_, rfl⟩
  obtain ⟨Cl, hCl⟩ : ∃ Cl : Finset (Finset ι), ∀ T, T ∈ Cl ↔ T ∈ F ∧ T.card = n :=
    ⟨F.filter (fun T => T.card = n), fun T => Finset.mem_filter⟩
  have hcl : ∀ T ∈ Cl, ∃ c : V →ₗ[ℝ] (ι → ℝ), (∀ y, y = ∑ b ∈ T, c y b • v b) ∧
      ∀ (a : ι → ℝ) (y : V), y = ∑ b ∈ T, a b • v b → ∀ b ∈ T, c y b = a b := by
    intro T hT
    rw [hCl] at hT
    exact crd_exists v T (hind T hT.1) (by rw [hT.2, hn])
  choose! crd hcrd1 hcrd2 using hcl
  have hCU_pos : ∀ y', (∃ T ∈ Cl, ∀ b ∈ T, 0 ≤ crd T y' b) →
      ∃ S ∈ F, ∃ t : ι → ℝ, (∀ b ∈ S, 0 < t b) ∧ y' = ∑ b ∈ S, t b • v b := by
    rintro y' ⟨T, hT, hnn⟩
    refine ⟨T.filter (fun b => 0 < crd T y' b), hsub T ((hCl T).1 hT).1 _ (Finset.filter_subset _ _),
      crd T y', ?_, ?_⟩
    · intro b hb
      exact (Finset.mem_filter.1 hb).2
    · have h := hcrd1 T hT y'
      rw [Finset.sum_filter_of_ne]
      · exact h
      · intro b hb hne
        have h0 : crd T y' b ≠ 0 := fun h0 => hne (by rw [h0, zero_smul])
        exact lt_of_le_of_ne (hnn b hb) (Ne.symm h0)
  have hyU : ¬ (∃ T ∈ Cl, ∀ b ∈ T, 0 ≤ crd T y b) := by
    intro h
    obtain ⟨S, hS, t, ht, hrep⟩ := hCU_pos y h
    exact hy S hS t ht hrep
  obtain ⟨S0, hS0F, hS0c⟩ := hex
  have hS0 : S0 ∈ Cl := (hCl S0).2 ⟨hS0F, by rw [hS0c, hn]⟩
  obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset (Finset ι), ∀ T, T ∈ Fs ↔ T ∈ F ∧ T.card + 2 ≤ n :=
    ⟨F.filter (fun T => T.card + 2 ≤ n), fun T => Finset.mem_filter⟩
  obtain ⟨W, hW⟩ : ∃ W : Finset ι → Submodule ℝ V, ∀ T, W T =
      Submodule.span ℝ ((insert y (T.image v) : Finset V) : Set V) := ⟨_, fun _ => rfl⟩
  have hWtop : ∀ T ∈ Fs, W T ≠ ⊤ := by
    intro T hT hTop
    have hc := ((hFs T).1 hT).2
    have h1 : Module.finrank ℝ (W T) ≤ (insert y (T.image v)).card := by
      rw [hW]
      exact finrank_span_finset_le_card (R := ℝ) _
    have h2 : (insert y (T.image v)).card ≤ T.card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    rw [hTop, finrank_top, ← hn] at h1
    omega
  have hd : ∃ d : V, ∀ T ∈ Fs, d ∉ W T := by
    have hnot : (⊤ : Subspace ℝ V) ∉ Fs.image W := by
      intro h
      obtain ⟨T, hT, hTW⟩ := Finset.mem_image.1 h
      exact hWtop T hT hTW
    have hne := Subspace.biUnion_ne_univ_of_top_notMem hnot
    by_contra hcon
    push_neg at hcon
    apply hne
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨T, hT, hx⟩ := hcon x
    simp only [Set.mem_iUnion]
    exact ⟨W T, Finset.mem_image_of_mem W hT, hx⟩
  obtain ⟨d, hd'⟩ := hd
  obtain ⟨e, he⟩ : ∃ e : V, e = ∑ b ∈ S0, v b := ⟨_, rfl⟩
  have hc0e : ∀ b ∈ S0, crd S0 e b = 1 := by
    intro b hb
    exact hcrd2 S0 hS0 (fun _ => 1) e (by simp [he]) b hb
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + ∑ b ∈ S0, |crd S0 d b| := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    have := Finset.sum_nonneg (fun b (_ : b ∈ S0) => abs_nonneg (crd S0 d b))
    rw [hM]; linarith
  have hεcone : ∀ ε : ℝ, 0 < ε → ε < 1 / M → ∀ b ∈ S0, 0 ≤ 1 + ε * crd S0 d b := by
    intro ε hε0 hε1 b hb
    have h1 : |crd S0 d b| ≤ ∑ b ∈ S0, |crd S0 d b| :=
      Finset.single_le_sum (f := fun b => |crd S0 d b|) (fun b _ => abs_nonneg (crd S0 d b)) hb
    have h2 : ε * M < 1 := by
      calc ε * M < (1 / M) * M := mul_lt_mul_of_pos_right hε1 hMpos
        _ = 1 := by field_simp
    have h3 : -|crd S0 d b| ≤ crd S0 d b := neg_abs_le _
    have h4 := mul_le_mul_of_nonneg_left h3 hε0.le
    have h5 := mul_le_mul_of_nonneg_left h1 hε0.le
    rw [hM] at h2
    nlinarith
  have hsub1 : ∀ T ∈ Fs, ({ε : ℝ | e + ε • d ∈ W T}).Subsingleton := by
    intro T hT ε1 h1 ε2 h2
    by_contra hne
    apply hd' T hT
    have h1' : e + ε1 • d ∈ W T := h1
    have h2' : e + ε2 • d ∈ W T := h2
    have h3 : (ε1 - ε2) • d ∈ W T := by
      have : (ε1 - ε2) • d = (e + ε1 • d) - (e + ε2 • d) := by rw [sub_smul]; abel
      rw [this]
      exact Submodule.sub_mem _ h1' h2'
    have h4 : (ε1 - ε2)⁻¹ • ((ε1 - ε2) • d) ∈ W T := Submodule.smul_mem _ _ h3
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at h4
  have hBad : (⋃ T ∈ (Fs : Set (Finset ι)), {ε : ℝ | e + ε • d ∈ W T}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet Fs) (fun T hT => (hsub1 T hT).finite)
  obtain ⟨ε, ⟨hε0, hε1⟩, hεnot⟩ := ((Set.Ioo_infinite (show (0:ℝ) < 1 / M by positivity)).diff hBad).nonempty
  obtain ⟨y0, hy0cone, hy0W⟩ : ∃ y0 : V, (∀ b ∈ S0, 0 ≤ crd S0 y0 b) ∧ ∀ T ∈ Fs, y0 ∉ W T := by
    refine ⟨e + ε • d, ?_, ?_⟩
    · intro b hb
      rw [map_add, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hc0e b hb]
      exact hεcone ε hε0 hε1 b hb
    · intro T hT hmem
      apply hεnot
      simp only [Set.mem_iUnion]
      exact ⟨T, hT, hmem⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ → V, ∀ s, p s = y0 + s • (y - y0) := ⟨_, fun _ => rfl⟩
  have hG : ∀ T ∈ Fs, ∀ s : ℝ, s < 1 → ∀ t : ι → ℝ, p s ≠ ∑ b ∈ T, t b • v b := by
    intro T hT s hs1 t heq
    apply hy0W T hT
    have hm : (1 - s) • y0 = (∑ b ∈ T, t b • v b) - s • y := by
      rw [← heq, hp]; module
    have hmem : (∑ b ∈ T, t b • v b) - s • y ∈ W T := by
      rw [hW]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ (fun b hb => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem v hb)))))) (Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_self _ _))))
    have h1 : y0 = (1 - s)⁻¹ • ((1 - s) • y0) := by
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (sub_pos.2 hs1)), one_smul]
    rw [h1, hm]
    exact Submodule.smul_mem _ _ hmem
  have hg : ∀ T b (s : ℝ), crd T (p s) b = crd T y0 b + s * crd T (y - y0) b := by
    intro T b s
    rw [hp, map_add, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcont : ∀ T b, Continuous (fun s : ℝ => crd T (p s) b) := by
    intro T b
    have : (fun s : ℝ => crd T (p s) b) = fun s => crd T y0 b + s * crd T (y - y0) b :=
      funext (hg T b)
    rw [this]
    exact continuous_const.add (continuous_id.mul continuous_const)
  obtain ⟨Sset, hSset⟩ : ∃ Sset : Set ℝ, ∀ s, s ∈ Sset ↔ ∃ T ∈ Cl, ∀ b ∈ T, 0 ≤ crd T (p s) b :=
    ⟨{s | ∃ T ∈ Cl, ∀ b ∈ T, 0 ≤ crd T (p s) b}, fun s => Iff.rfl⟩
  have hclosed : IsClosed Sset := by
    have : Sset = ⋃ T ∈ (Cl : Set (Finset ι)), ⋂ b ∈ (T : Set ι), {s : ℝ | 0 ≤ crd T (p s) b} := by
      ext s
      simp [hSset]
    rw [this]
    apply (Finset.finite_toSet Cl).isClosed_biUnion
    intro T _
    apply isClosed_biInter
    intro b _
    exact isClosed_le continuous_const (hcont T b)
  have hlocal : ∀ x ∈ Sset ∩ Set.Ico (0:ℝ) 1, Sset ∈ 𝓝[>] x := by
    rintro x ⟨hxS, hx0, hx1⟩
    suffices h : Sset ∈ 𝓝 x from mem_nhdsWithin_of_mem_nhds h
    obtain ⟨T0, hT0, hnn⟩ := (hSset x).1 hxS
    have hT0F := (hCl T0).1 hT0
    set t : ι → ℝ := crd T0 (p x) with ht
    have hrep : p x = ∑ b ∈ T0, t b • v b := hcrd1 T0 hT0 (p x)
    obtain ⟨Z, hZ⟩ : ∃ Z : Finset ι, Z = T0.filter (fun b => ¬ 0 < t b) := ⟨_, rfl⟩
    have hZcard : Z.card ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have hsum := Finset.card_filter_add_card_filter_not (s := T0) (fun b => 0 < t b)
      have hT' : T0.filter (fun b => 0 < t b) ∈ Fs :=
        (hFs _).2 ⟨hsub T0 hT0F.1 _ (Finset.filter_subset _ _), by rw [hZ] at hcon; omega⟩
      apply hG _ hT' x hx1 t
      rw [Finset.sum_filter_of_ne]
      · exact hrep
      · intro b hb hne
        have h0 : t b ≠ 0 := fun h0 => hne (by rw [h0, zero_smul])
        exact lt_of_le_of_ne (hnn b hb) (Ne.symm h0)
    have hmemS' : ∀ b, b ∈ Z ↔ b ∈ T0 ∧ ¬ 0 < t b := by
      intro b; rw [hZ]; exact Finset.mem_filter
    rcases (by omega : Z.card = 0 ∨ Z.card = 1) with h0 | h1
    ·
      have hpos : ∀ b ∈ T0, 0 < t b := by
        intro b hb
        by_contra hcon
        have : b ∈ Z := (hmemS' b).2 ⟨hb, hcon⟩
        rw [Finset.card_eq_zero.1 h0] at this
        simp at this
      have hev : ∀ᶠ s in 𝓝 x, ∀ b ∈ T0, 0 < crd T0 (p s) b := by
        rw [Filter.eventually_all_finset]
        intro b hb
        exact ((hcont T0 b).tendsto x).eventually (lt_mem_nhds (hpos b hb))
      exact hev.mono (fun s hs => (hSset s).2 ⟨T0, hT0, fun b hb => (hs b hb).le⟩)
    · obtain ⟨b0, hZb⟩ := Finset.card_eq_one.1 h1
      have hb0 : b0 ∈ T0 ∧ ¬ 0 < t b0 := (hmemS' b0).1 (by rw [hZb]; exact Finset.mem_singleton_self _)
      have ht0 : t b0 = 0 := le_antisymm (not_lt.1 hb0.2) (hnn b0 hb0.1)
      have hpos : ∀ b ∈ T0, b ≠ b0 → 0 < t b := by
        intro b hb hne
        by_contra hcon
        have : b ∈ Z := (hmemS' b).2 ⟨hb, hcon⟩
        rw [hZb] at this
        exact hne (Finset.mem_singleton.1 this)
      obtain ⟨S, hSdef⟩ : ∃ S : Finset ι, S = T0.erase b0 := ⟨_, rfl⟩
      have hmemS : ∀ b, b ∈ S ↔ b ∈ T0 ∧ b ≠ b0 := by
        intro b; rw [hSdef, Finset.mem_erase]; tauto
      have hb0S : b0 ∉ S := fun h => ((hmemS b0).1 h).2 rfl
      have hT0S : insert b0 S = T0 := by rw [hSdef]; exact Finset.insert_erase hb0.1
      have hSF : S ∈ F := hsub T0 hT0F.1 S (by rw [hSdef]; exact Finset.erase_subset _ _)
      have hScard : S.card + 1 = n := by
        rw [hSdef, Finset.card_erase_of_mem hb0.1]
        have : 0 < T0.card := Finset.card_pos.2 ⟨b0, hb0.1⟩
        omega
      obtain ⟨b1, hb1S, hb1ne, hT1F⟩ := hridge S hSF (by rw [hScard, hn]) b0 hb0S
        (by rw [hT0S]; exact hT0F.1)
      have hT1 : insert b1 S ∈ Cl :=
        (hCl _).2 ⟨hT1F, by rw [Finset.card_insert_of_notMem hb1S]; exact hScard⟩
      have hsum : ∀ f : ι → V, ∑ b ∈ T0, f b = f b0 + ∑ b ∈ S, f b := by
        intro f; rw [← hT0S, Finset.sum_insert hb0S]
      obtain ⟨a, ha⟩ : ∃ a : ι → ℝ, a = crd T0 (v b1) := ⟨_, rfl⟩
      have hv1 : v b1 = a b0 • v b0 + ∑ b ∈ S, a b • v b := by
        have h := hcrd1 T0 hT0 (v b1)
        rw [hsum] at h
        rw [ha]; exact h
      have hκne : a b0 ≠ 0 := by
        intro hκ0
        have hv1' : v b1 = ∑ b ∈ S, a b • v b := by rw [hv1, hκ0]; simp
        have hr1 : v b1 = ∑ b ∈ insert b1 S, (fun b => if b = b1 then (0:ℝ) else a b) b • v b := by
          rw [Finset.sum_insert hb1S, hv1']
          simp only [if_true, zero_smul, zero_add]
          apply Finset.sum_congr rfl
          intro b hb
          rw [if_neg (fun h : b = b1 => hb1S (h ▸ hb))]
        have hzero : ∑ b ∈ S, (fun b => if b = b1 then (1:ℝ) else 0) b • v b = 0 :=
          Finset.sum_eq_zero (fun b hb => by
            have hne : ¬ b = b1 := fun h : b = b1 => hb1S (h ▸ hb)
            simp only [hne, if_false, zero_smul])
        have hr2 : v b1 = ∑ b ∈ insert b1 S, (fun b => if b = b1 then (1:ℝ) else 0) b • v b := by
          rw [Finset.sum_insert hb1S, hzero]
          simp
        have e1 := hcrd2 (insert b1 S) hT1 _ (v b1) hr1 b1 (Finset.mem_insert_self _ _)
        have e2 := hcrd2 (insert b1 S) hT1 _ (v b1) hr2 b1 (Finset.mem_insert_self _ _)
        simp only [if_true] at e1 e2
        have := e1.symm.trans e2
        norm_num at this
      have hκneg : a b0 < 0 := by
        rcases lt_or_gt_of_ne hκne with h | h
        · exact h
        · exfalso
          have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ b ∈ S, 0 < t b - ε / a b0 * a b := by
            have : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ b ∈ S, 0 < t b - ε / a b0 * a b := by
              rw [Filter.eventually_all_finset]
              intro b hb
              have hc : Continuous (fun ε : ℝ => t b - ε / a b0 * a b) := by fun_prop
              have h0 : 0 < t b - (0:ℝ) / a b0 * a b := by
                rw [zero_div, zero_mul, sub_zero]
                exact hpos b ((hmemS b).1 hb).1 ((hmemS b).1 hb).2
              exact (hc.tendsto 0).eventually (lt_mem_nhds h0)
            exact Filter.Eventually.filter_mono nhdsWithin_le_nhds this
          obtain ⟨ε, hε, hε0⟩ := (hev.and (eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := (0:ℝ)))).exists
          have hε' : 0 < ε := hε0
          have hpos0 : ∀ b ∈ T0, 0 < (fun b => if b = b0 then ε else t b) b := by
            intro b hb
            by_cases hbb : b = b0
            · simp only [hbb, if_true]; exact hε'
            · simp only [hbb, if_false]; exact hpos b hb hbb
          have hpos1 : ∀ b ∈ insert b1 S,
              0 < (fun b => if b = b1 then ε / a b0 else t b - ε / a b0 * a b) b := by
            intro b hb
            by_cases hbb : b = b1
            · simp only [hbb, if_true]; exact div_pos hε' h
            · simp only [hbb, if_false]
              have hbS : b ∈ S := by
                rcases Finset.mem_insert.1 hb with h' | h'
                · exact absurd h' hbb
                · exact h'
              exact hε b hbS
          have heq : ∑ b ∈ T0, (fun b => if b = b0 then ε else t b) b • v b
              = ∑ b ∈ insert b1 S, (fun b => if b = b1 then ε / a b0 else t b - ε / a b0 * a b) b • v b := by
            rw [hsum, Finset.sum_insert hb1S]
            simp only [if_true]
            have h1 : ∑ b ∈ S, (if b = b0 then ε else t b) • v b = ∑ b ∈ S, t b • v b :=
              Finset.sum_congr rfl (fun b hb => by rw [if_neg (fun h : b = b0 => hb0S (h ▸ hb))])
            have h2 : ∑ b ∈ S, (if b = b1 then ε / a b0 else t b - ε / a b0 * a b) • v b
                = ∑ b ∈ S, (t b - ε / a b0 * a b) • v b :=
              Finset.sum_congr rfl (fun b hb => by rw [if_neg (fun h : b = b1 => hb1S (h ▸ hb))])
            rw [h1, h2]
            exact swap_id v S b0 b1 (a b0) hκne a hv1 t ε
          have hTT := hunq T0 hT0F.1 (insert b1 S) hT1F _ _ hpos0 hpos1 heq
          have hb1T : b1 ∈ T0 := by rw [hTT]; exact Finset.mem_insert_self _ _
          exact hb1S ((hmemS b1).2 ⟨hb1T, hb1ne⟩)
      have hev : ∀ᶠ s in 𝓝 x, ∀ b ∈ S, 0 < crd T0 (p s) b ∧
          0 < crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b := by
        rw [Filter.eventually_all_finset]
        intro b hb
        have hbT : b ∈ T0 ∧ b ≠ b0 := (hmemS b).1 hb
        have hc1 := hcont T0 b
        have hc0 := hcont T0 b0
        have h1 : 0 < crd T0 (p x) b := hpos b hbT.1 hbT.2
        have h2 : 0 < crd T0 (p x) b - crd T0 (p x) b0 / a b0 * a b := by
          have h00 : crd T0 (p x) b0 = 0 := ht0
          rw [h00, zero_div, zero_mul, sub_zero]; exact h1
        have hcc : Continuous (fun s => crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b) :=
          hc1.sub ((hc0.div_const _).mul_const _)
        exact ((hc1.tendsto x).eventually (lt_mem_nhds h1)).and
          ((hcc.tendsto x).eventually (lt_mem_nhds h2))
      refine hev.mono (fun s hs => ?_)
      refine (hSset s).2 ?_
      by_cases hc : 0 ≤ crd T0 (p s) b0
      · refine ⟨T0, hT0, fun b hb => ?_⟩
        by_cases hbb : b = b0
        · rw [hbb]; exact hc
        · exact (hs b ((hmemS b).2 ⟨hb, hbb⟩)).1.le
      · push_neg at hc
        refine ⟨insert b1 S, hT1, fun b hb => ?_⟩
        have hrep' : p s = ∑ b ∈ insert b1 S,
            (fun b => if b = b1 then crd T0 (p s) b0 / a b0
              else crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b) b • v b := by
          rw [Finset.sum_insert hb1S]
          simp only [if_true]
          have h2 : ∑ b ∈ S, (if b = b1 then crd T0 (p s) b0 / a b0
              else crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b) • v b
              = ∑ b ∈ S, (crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b) • v b :=
            Finset.sum_congr rfl (fun b hb => by rw [if_neg (fun h : b = b1 => hb1S (h ▸ hb))])
          rw [h2, ← swap_id v S b0 b1 (a b0) hκne a hv1 (crd T0 (p s)) (crd T0 (p s) b0)]
          have := hcrd1 T0 hT0 (p s)
          rw [hsum] at this
          exact this
        have hcc := hcrd2 (insert b1 S) hT1 _ (p s) hrep' b hb
        rw [hcc]
        by_cases hbb : b = b1
        · simp only [hbb, if_true]
          exact (div_pos_of_neg_of_neg hc hκneg).le
        · simp only [hbb, if_false]
          have hbS : b ∈ S := by
            rcases Finset.mem_insert.1 hb with h' | h'
            · exact absurd h' hbb
            · exact h'
          exact (hs b hbS).2.le
  have h0S : (0:ℝ) ∈ Sset := by
    rw [hSset]
    refine ⟨S0, hS0, ?_⟩
    rw [hp, zero_smul, add_zero]
    exact hy0cone
  have hIcc := IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hclosed.inter isClosed_Icc) h0S hlocal
  have h1S : (1:ℝ) ∈ Sset := hIcc ⟨zero_le_one, le_rfl⟩
  obtain ⟨T, hT, hnn⟩ := (hSset 1).1 h1S
  have hp1 : p 1 = y := by rw [hp, one_smul]; abel
  rw [hp1] at hnn
  exact hyU ⟨T, hT, hnn⟩

end FiniteFan

/-- At the first negative-simple visit a single coordinate separates the selected
label from all others, and vanishes on its compatible labels. -/
theorem label_pivot (χ : Bicolouring cs) {S : Finset (B →₀ ℝ)}
    (sub : S ⊆ aPos cs) (hS : S.Nonempty) :
    ∃ a ∈ S, ∃ L : Module.End ℝ (B →₀ ℝ), ∃ i : B,
      L a i < 0 ∧ ∀ b ∈ S, a ≠ b → 0 ≤ L b i ∧ (Compat χ a b → L b i = 0) := by
  classical
  let Q := F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
  let z := fun (k : ℕ) (b : B →₀ ℝ) => (Rphi χ)^[k] b
  let mark := fun (k : ℕ) => ∃ a ∈ S, (∃ i, z k a = -simpleRoot i) ∨
    ∃ i, χ.colour i = false ∧ z k a = simpleRoot i
  have ex : ∃ k, mark k := by
    obtain ⟨a,ha⟩ := hS
    obtain ⟨k,i,he⟩ := (F49.rot_neg cs χ).1 a (sub ha)
    exact ⟨k,a,ha,Or.inl ⟨i,he⟩⟩
  let m := Nat.find ex
  have prev {k : ℕ} (hk : k < m) : ¬ mark k := Nat.find_min ex hk
  have step (k : ℕ) (a : B →₀ ℝ) : z (k+1) a = Rphi χ (z k a) := Function.iterate_succ_apply' _ _ _
  have lin (k : ℕ) (hk : k ≤ m) (a : B →₀ ℝ) (ha : a ∈ S) : z k a = (Q ^ k) a := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      have hn := prev (show k < m by omega)
      have h₁ : ¬ ∃ i, χ.colour i = false ∧ z k a = simpleRoot i := fun h => hn ⟨a,ha,Or.inr h⟩
      have h₂ : ¬ ∃ i, χ.colour i = true ∧ z k a = -simpleRoot i := by
        rintro ⟨i,_,he⟩; exact hn ⟨a,ha,Or.inl ⟨i,he⟩⟩
      rw [step, Rphi, ite_eq_right h₁, ite_eq_right h₂, ih (by omega), pow_succ', Module.End.mul_apply]
  have finish (a) (ha : a ∈ S) (k : ℕ) (i : B) (L : Module.End ℝ (B →₀ ℝ))
      (he : z k a = -simpleRoot i) (coord : ∀ b ∈ S, z k b i = L b i) :
      L a i < 0 ∧ ∀ b ∈ S, a ≠ b → 0 ≤ L b i ∧ (Compat χ a b → L b i = 0) := by
    refine ⟨?_,?_⟩
    · rw [← coord a ha,he]; simp [simpleRoot]
    · intro b hb ne
      rw [← coord b hb]
      refine ⟨?_, ((F49.compat_c1 cs χ).2 a (sub ha) b (sub hb) k i he).mp⟩
      rcases (mem_aPos cs _).mp (F49.C1Api.iterate_mem cs χ (sub hb) k) with hp | ⟨j,ej⟩
      · exact hp.2 i
      · change z k b = -simpleRoot j at ej
        have hji : j ≠ i := by
          rintro rfl
          exact ne (F49.C1Api.iterate_injOn cs χ k (sub ha) (sub hb) (he.trans ej.symm))
        rw [ej]; simp [simpleRoot,hji]
  by_cases neg : ∃ a ∈ S, ∃ i, z m a = -simpleRoot i
  · obtain ⟨a,ha,i,e⟩ := neg
    exact ⟨a,ha,Q^m,i,finish a ha m i _ e (fun b hb => DFunLike.congr_fun (lin m le_rfl b hb) i)⟩
  · obtain ⟨a,ha,marka⟩ := Nat.find_spec ex
    obtain ⟨i,hi,e⟩ := marka.resolve_left (fun h => neg ⟨a,ha,h⟩)
    have eqn (b) (hb : b ∈ S) : z (m+1) b i = (Q ^ (m+1)) b i := by
      have no : ¬ ∃ j, χ.colour j = true ∧ z m b = -simpleRoot j := by
        rintro ⟨j,_,he⟩; exact neg ⟨b,hb,j,he⟩
      rw [step, rotation_white_coordinate χ hi _ no, lin m le_rfl b hb, pow_succ', Module.End.mul_apply]
    have he : z (m+1) a = -simpleRoot i := by
      have hx : ∃ j, χ.colour j = false ∧ z m a = simpleRoot j := ⟨i,hi,e⟩
      rw [step,Rphi,ite_eq_left hx,e]
    exact ⟨a,ha,Q^(m+1),i,finish a ha (m+1) i _ he eqn⟩

/-- Two nonnegative face expansions agree on each coefficient, after extending by zero. -/
theorem coefficients_unique (χ : Bicolouring cs) {A C : Finset (B →₀ ℝ)}
    (hA : A ∈ gammaC χ) (hC : C ∈ gammaC χ) (t u : (B →₀ ℝ) → ℝ)
    (ht : ∀ a ∈ A, 0 ≤ t a) (hu : ∀ a ∈ C, 0 ≤ u a)
    (he : ∑ a ∈ A, t a • yM χ false a = ∑ a ∈ C, u a • yM χ false a) :
    ∀ a, (if a ∈ A then t a else 0) = (if a ∈ C then u a else 0) := by
  classical
  let p := fun a => if a ∈ A then t a else 0
  let q := fun a => if a ∈ C then u a else 0
  let U := aPos cs
  let S := U.filter (fun a => p a ≠ q a)
  have sub : S ⊆ aPos cs := Finset.filter_subset _ _
  have pad (F : Finset (B →₀ ℝ)) (hF : F ⊆ U) (v : (B →₀ ℝ) → ℝ) :
      ∑ a ∈ U, (if a ∈ F then v a else 0) • a = ∑ a ∈ F, v a • a := by
    calc _ = ∑ a ∈ F, (if a ∈ F then v a else 0) • a := by
           symm; apply Finset.sum_subset hF; intro b _ hb; simp [hb]
         _ = _ := Finset.sum_congr rfl (fun a ha => by simp [ha])
  obtain ⟨inv,hinv⟩ := lambda_left_inverse χ
  have raw : ∑ a ∈ A, t a • a = ∑ a ∈ C, u a • a := by
    simpa only [map_sum,map_smul,hinv] using congrArg inv he
  have eqn : ∑ a ∈ S, (p a - q a) • a = 0 := by
    calc _ = ∑ a ∈ U, (p a - q a) • a := by
           apply Finset.sum_subset (Finset.filter_subset _ _)
           intro b hb hn
           have h : p b = q b := by by_contra ne; exact hn (Finset.mem_filter.mpr ⟨hb,ne⟩)
           simp [h]
         _ = (∑ a ∈ U, p a • a) - ∑ a ∈ U, q a • a := by simp_rw [sub_smul,Finset.sum_sub_distrib]
         _ = 0 := by rw [show (∑ a ∈ U, p a • a) = _ from pad A (subset_aPos_of_mem_gammaC hA) t,
                         show (∑ a ∈ U, q a • a) = _ from pad C (subset_aPos_of_mem_gammaC hC) u,raw,sub_self]
  have pn (b) : 0 ≤ p b := by dsimp [p]; split <;> simp_all only [le_refl]
  have qn (b) : 0 ≤ q b := by dsimp [q]; split <;> simp_all only [le_refl]
  by_contra! bad
  obtain ⟨b,hb⟩ := bad
  have badb : p b ≠ q b := by
    by_cases x : b ∈ A <;> by_cases z : b ∈ C <;> simpa [p,q,x,z] using hb
  have hbu : b ∈ U := by
    by_contra h
    have ha : b ∉ A := fun ha => h (subset_aPos_of_mem_gammaC hA ha)
    have hc : b ∉ C := fun hc => h (subset_aPos_of_mem_gammaC hC hc)
    simp [p,q,ha,hc] at badb
  obtain ⟨a,ha,L,i,hn,hoff⟩ := label_pivot χ sub ⟨b,Finset.mem_filter.mpr ⟨hbu,badb⟩⟩
  have zero : ∑ b ∈ S, (p b - q b) * L b i = 0 := by
    simpa [map_sum, map_smul, Finsupp.smul_apply] using DFunLike.congr_fun (congrArg L eqn) i
  have side (v w : (B →₀ ℝ) → ℝ) (F : Finset (B →₀ ℝ)) (hF : F ∈ gammaC χ)
      (mem : ∀ b, w b < v b → b ∈ F) (pos : w a < v a) :
      ∑ b ∈ S, (v b - w b) * L b i < 0 := by
    apply Finset.sum_neg'
    · intro b hb
      by_cases e : b = a
      · subst b; exact (mul_neg_of_pos_of_neg (sub_pos.mpr pos) hn).le
      · rcases le_or_gt (v b) (w b) with le | lt
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) (hoff b hb (Ne.symm e)).1
        · rw [(hoff b hb (Ne.symm e)).2 (((mem_gamma χ _).mp hF).2 _ (mem a pos) _ (mem b lt) (Ne.symm e)),mul_zero]
    · exact ⟨a,ha,mul_neg_of_pos_of_neg (sub_pos.mpr pos) hn⟩
  have pa (b) (h : q b < p b) : b ∈ A := by by_contra h'; simp [p,h'] at h; exact (qn b).not_gt h
  have qb (b) (h : p b < q b) : b ∈ C := by by_contra h'; simp [q,h'] at h; exact (pn b).not_gt h
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp ha).2 with lt | lt
  · have h := side q p C hC qb lt
    have e : (∑ b ∈ S, (q b - p b) * L b i) = -(∑ b ∈ S, (p b - q b) * L b i) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro b _; ring
    rw [e,zero,neg_zero] at h; exact lt_irrefl _ h
  · exact (side p q A hA pa lt).ne zero

theorem face_independent (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hf : C ∈ gammaC χ) :
    LinearIndependent ℝ (fun a : C => yM χ false (a : B →₀ ℝ)) :=
  face_independent_of_rotation χ hf (face_rotation_coordinate χ hf)

/-- The cluster cones cover the space and contain a relative interior point of a
face precisely on the face-support side needed for the perturbation argument. -/
theorem cluster_cover_support (χ : Bicolouring cs) :
    (∀ v, ∃ C, IsCluster χ C ∧ ∃ t : (B →₀ ℝ) → ℝ,
      (∀ a ∈ C, 0 ≤ t a) ∧ v = ∑ a ∈ C, t a • yM χ false a) ∧
    ∀ f ∈ gammaC χ, ∀ C, IsCluster χ C → ∀ t u : (B →₀ ℝ) → ℝ,
      (∀ a ∈ f, 0 < t a) → (∀ a ∈ C, 0 ≤ u a) →
      ∑ a ∈ f, t a • yM χ false a = ∑ a ∈ C, u a • yM χ false a → f ⊆ C := by
  classical
  have sub (f C : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) (hc : C ∈ gammaC χ) (t u : (B →₀ ℝ) → ℝ)
      (ht : ∀ a ∈ f, 0 < t a) (hu : ∀ a ∈ C, 0 ≤ u a)
      (eqn : ∑ a ∈ f, t a • yM χ false a = ∑ a ∈ C, u a • yM χ false a) : f ⊆ C := by
    intro a ha
    by_contra h
    have e := coefficients_unique χ hf hc t u (fun b hb => (ht b hb).le) hu eqn a
    simp only [ha,h,ite_true,ite_false] at e
    exact (ht a ha).ne' e
  refine ⟨?_,fun f hf C hc => sub f C hf hc.1⟩
  intro v
  have close := (F16.gammaC_isComplex cs χ).2
  have unique (A) (hA : A ∈ gammaC χ) (C) (hC : C ∈ gammaC χ) (t u : (B →₀ ℝ) → ℝ)
      (ht : ∀ a ∈ A, 0 < t a) (hu : ∀ a ∈ C, 0 < u a)
      (eqn : ∑ a ∈ A, t a • yM χ false a = ∑ a ∈ C, u a • yM χ false a) : A = C :=
    Finset.Subset.antisymm (sub A C hA hC t u ht (fun _ h => (hu _ h).le) eqn)
      (sub C A hC hA u t hu (fun _ h => (ht _ h).le) eqn.symm)
  have ridge (S : Finset (B →₀ ℝ)) (hS : S ∈ gammaC χ) (hc : S.card + 1 = Module.finrank ℝ (B →₀ ℝ))
      (b : B →₀ ℝ) (hb : b ∉ S) (hi : insert b S ∈ gammaC χ) :
      ∃ b' ∉ S, b' ≠ b ∧ insert b' S ∈ gammaC χ := by
    have n : S.card + 1 = Fintype.card B := by simpa using hc
    have h := ridge_aux _ cs χ rfl S hS n
    let K := (gammaC χ).filter (fun C => S ⊆ C ∧ C.card = Fintype.card B)
    change K.card = 2 at h
    have hin : insert b S ∈ K := Finset.mem_filter.mpr ⟨hi,Finset.subset_insert _ _, by simpa [hb] using n⟩
    have diff : ∃ C ∈ K, C ≠ insert b S := by
      obtain ⟨X,hX,Y,hY,nXY⟩ := Finset.one_lt_card.mp (show 1 < K.card by omega)
      by_cases eqX : X = insert b S
      · exact ⟨Y,hY,fun eqY => nXY (eqX.trans eqY.symm)⟩
      · exact ⟨X,hX,eqX⟩
    obtain ⟨C,hC,hne⟩ := diff
    obtain ⟨hface,hSC,hcard⟩ := Finset.mem_filter.mp hC
    have eqc : (C \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hSC,hcard]; omega
    obtain ⟨b',he⟩ := Finset.card_eq_one.mp eqc
    have hm : b' ∈ C \ S := he ▸ Finset.mem_singleton_self _
    have ce : insert b' S = C := by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset (Finset.mem_sdiff.mp hm).1 hSC)
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hm).2,hcard,n]
    exact ⟨b',(Finset.mem_sdiff.mp hm).2,fun e => hne (e ▸ ce.symm),ce ▸ hface⟩
  obtain ⟨N,hn,hcard⟩ : ∃ N ∈ gammaC χ, N.card = Module.finrank ℝ (B →₀ ℝ) :=
    ⟨_,(negSimple_mem_gammaC cs χ).1,by simpa using (negSimple_mem_gammaC cs χ).2⟩
  obtain ⟨S,hS,t,ht,he⟩ := exist_abs (yM χ false) (gammaC χ) close (fun _ h => face_independent χ h)
    unique ⟨N,hn,hcard⟩ ridge v
  obtain ⟨_,C,hC,hSC,hcard⟩ := pure_aux _ cs χ rfl S hS
  refine ⟨C,⟨hC,hcard⟩,fun b => if b ∈ S then t b else 0,?_,?_⟩
  · intro b _; by_cases hb : b ∈ S
    · simpa [hb] using (ht b hb).le
    · simp [hb]
  · rw [he,← Finset.sum_subset hSC (f := fun b => (if b ∈ S then t b else 0) • yM χ false b)
        (fun b _ h => by simp [h])]
    exact Finset.sum_congr rfl fun b hb => by simp [hb]

/-- Subtracting the two colour products in the geometric representation inverts λ. -/
theorem colour_difference_lambda (χ : Bicolouring cs) (a : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (yM χ false a) -
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (yM χ false a) = a := by
  classical
  rw [F49.BaseApi.prod_apply16,F49.BaseApi.prod_apply16]
  ext i
  simp only [Finsupp.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, lambda_simple_pair]
  cases h : χ.colour i <;> simp [simpleRoot,Finsupp.single_apply, TWU.epsCol,h] <;> ring

theorem lambda_colour_action (χ : Bicolouring cs) (e : Bool) (a : B →₀ ℝ) :
    yM χ false (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) a) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) (yM χ false a) := by
  let ρ := F16.CoxeterSystem.geometricRepresentation cs
  let A := ρ (χ.prod false) - ρ (χ.prod true)
  have leftInv (v) : A (yM χ false v) = v := colour_difference_lambda χ v
  have inj := LinearMap.injective_iff_surjective.mpr (show Function.Surjective A from fun v => ⟨_,leftInv v⟩)
  have twice (c : Bool) (v : B →₀ ℝ) : ρ (χ.prod c) (ρ (χ.prod c) v) = v := by
    rw [← Module.End.mul_apply,← map_mul,F49.BaseApi.prod_mul_self16,map_one]; rfl
  apply inj
  rw [leftInv]
  conv_lhs => rw [← leftInv a]
  change ρ (χ.prod e) (ρ (χ.prod false) (yM χ false a) - ρ (χ.prod true) (yM χ false a)) =
    ρ (χ.prod false) (-ρ (χ.prod (!e)) (yM χ false a)) -
    ρ (χ.prod true) (-ρ (χ.prod (!e)) (yM χ false a))
  cases e <;> simp only [Bool.not_true,Bool.not_false,map_sub,map_neg,twice] <;> abel

/-- Explicit reflection formula for a subset of one colour class. -/
theorem part_product_apply (χ : Bicolouring cs) (S : Finset B) (c : Bool)
    (mono : ∀ i ∈ S, χ.colour i = c) (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple))
    (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple comm) v =
      v - ∑ i ∈ S, (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, map_mul, Module.End.mul_apply,
        ih (fun i hi => mono i (Finset.mem_insert_of_mem hi)), map_sub, map_sum, Finset.sum_insert hj]
    have h : ∀ i ∈ S, F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (simpleRoot i) = simpleRoot i := by
      intro i hi
      exact commuting_reflection_fixes cs (fun e => hj (e ▸ hi))
        (χ.comm i j ((mono i (Finset.mem_insert_of_mem hi)).trans (mono _ (Finset.mem_insert_self _ _)).symm))
    simp only [map_smul, Finset.sum_congr rfl (fun i hi => congrArg (fun v' : B →₀ ℝ =>
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • v') (h i hi))]
    change F2.CoxGeom.CoxeterSystem.geometricRepresentation cs (cs.simple j) v - _ = _
    rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple, F2.CoxGeom.CoxeterMatrix.geometricReflection_apply]
    change v - (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) v) • simpleRoot j - _ = _
    abel

open Classical in
theorem tau_face (χ : Bicolouring cs) (e : Bool) {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) :
    C.image (F49.tauC χ e) ∈ gammaC χ ∧ (C.image (F49.tauC χ e)).card = C.card := by
  let τ := F49.tauC χ e
  let χ' : F26.Bicolouring cs := ⟨χ.colour,χ.comm⟩
  obtain ⟨sub,hpair⟩ := (mem_gamma χ _).mp hC
  have hm := (F49.BaseApi.tau_aPos16 cs χ).1 e
  have inv := (F49.BaseApi.tau_eq16 cs χ).2.2.2 e
  have inj : Set.InjOn τ (C : Set (B →₀ ℝ)) := fun a ha b hb h =>
    (inv a (sub ha)).symm.trans ((congrArg τ h).trans (inv b (sub hb)))
  refine ⟨(mem_gamma χ _).2 ⟨?_,?_⟩, Finset.card_image_of_injOn inj⟩
  · rintro _ hx; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx; exact hm a (sub ha)
  · intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    have iff := F49.C1Api.compat_iff_fzDC cs χ χ' rfl
    apply (iff _ (hm a (sub ha)) _ (hm b (sub hb))).2
    refine ⟨?_,ne⟩
    exact ((F26.hfz_fzDC cs χ').2.2 e a (sub ha) b (sub hb)).trans
      ((iff a (sub ha) b (sub hb)).mp (hpair a ha b hb (fun h => ne (congrArg τ h)))).1

open Classical in
/-- The partial colour product for a half rotation, together with its action on
the face and its possible inversions among positive roots. -/
theorem turn_isometry (χ : Bicolouring cs) (e : Bool) {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) :
    ∃ w : W, w * w = 1 ∧
      (∀ a ∈ C, yM χ false (F49.tauC χ e a) =
        if ∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i then
          F16.CoxeterSystem.geometricRepresentation cs w (yM χ false a)
        else -F16.CoxeterSystem.geometricRepresentation cs w (yM χ false a)) ∧
      (∀ r ∈ positiveRoots cs, (∀ i, χ.colour i ≠ e → -simpleRoot i ∉ C → r ≠ simpleRoot i) →
        F16.CoxeterSystem.geometricRepresentation cs w r ∈ positiveRoots cs) ∧
      ∀ i, χ.colour i ≠ e → -simpleRoot i ∉ C →
        F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = -simpleRoot i := by
  let T := Finset.univ.filter (fun i => χ.colour i = !e)
  let S := T.filter (fun i => -simpleRoot i ∉ C)
  have inc : S ⊆ T := Finset.filter_subset _ _
  have col (i) (hi : i ∈ S) : χ.colour i = !e := (Finset.mem_filter.mp (inc hi)).2
  have hcomm : (S : Set B).Pairwise (Function.onFun Commute cs.simple) := by
    intro i hi j hj _; exact χ.comm i j ((col _ hi).trans (col _ hj).symm)
  let w := S.noncommProd cs.simple hcomm
  let ρ := F16.CoxeterSystem.geometricRepresentation cs
  let G := F16.CoxeterMatrix.geometricForm M
  have form (v) : ρ w v = v - ∑ i ∈ S, (2 * G (simpleRoot i) v) • simpleRoot i :=
    part_product_apply χ S (!e) col hcomm v
  have neCol {i : B} : χ.colour i ≠ e ↔ χ.colour i = !e := by cases e <;> cases χ.colour i <;> decide
  have invol (s : Finset B) (hc : (s : Set B).Pairwise (Function.onFun Commute cs.simple)) :
      s.noncommProd cs.simple hc * s.noncommProd cs.simple hc = 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj]
      have hc' : (s : Set B).Pairwise (Function.onFun Commute cs.simple) :=
        fun i hi k hk ne => hc (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hk) ne
      have com : Commute (cs.simple j) (s.noncommProd cs.simple hc') := Finset.noncommProd_commute s cs.simple hc' _
        (fun i hi => hc (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi) (fun he => hj (he ▸ hi)))
      rw [com.symm.mul_mul_mul_comm, ih, cs.simple_mul_simple_self, mul_one]
  refine ⟨w,invol S hcomm,?_,?_,?_⟩
  · intro a ha
    split
    · rename_i h
      obtain ⟨i,hi,rfl⟩ := h
      have fixed : F49.tauC χ e (-simpleRoot i) = -simpleRoot i := by
        rw [F49.tauC, ite_eq_left (show ∃ j, χ.colour j ≠ e ∧ -simpleRoot i = -simpleRoot j from ⟨i,hi,rfl⟩)]
      rw [fixed,form,Finset.sum_eq_zero,sub_zero]
      intro j hj
      have ji : j ≠ i := fun eq => (Finset.mem_filter.mp hj).2 (eq.symm ▸ ha)
      rw [lambda_simple_pair]; simp [simpleRoot,ji.symm]
    · rename_i h
      have agree : ρ w (yM χ false a) = ρ (χ.prod (!e)) (yM χ false a) := by
        rw [form,F49.BaseApi.prod_apply16]
        congr 1
        apply Finset.sum_subset inc
        intro i hi hout
        have hn : -simpleRoot i ∈ C := by by_contra nn; exact hout (Finset.mem_filter.mpr ⟨hi,nn⟩)
        have ne : -simpleRoot i ≠ a := fun eq => h ⟨i,neCol.mpr (Finset.mem_filter.mp hi).2,eq.symm⟩
        have hz : a i = 0 := face_rotation_coordinate χ hC _ hn a ha ne 0 i rfl
        rw [lambda_simple_pair,hz,zero_mul,zero_smul]
      change _ = -ρ w (yM χ false a)
      rw [F49.tauC,ite_eq_right h,lambda_colour_action,agree]
  · intro r hr exc
    have root : ρ w r ∈ roots cs := F19.Glue.geometricRepresentation_mem_roots cs w hr.1
    by_cases pos : ∃ i ∉ S, 0 < r i
    · obtain ⟨i,hi,hp⟩ := pos
      apply F19.Glue.mem_positiveRoots_of_pos cs root (i := i)
      change 0 < ρ w r i
      exact (product_outside_coordinate cs S hcomm hi r).symm ▸ hp
    · have supp (i : B) (hi : r i ≠ 0) : i ∈ S := by
        by_contra ni; exact pos ⟨i,ni,lt_of_le_of_ne (hr.2 i) hi.symm⟩
      have mat := F26.Glue.hc (⟨χ.colour,χ.comm⟩ : F26.Bicolouring cs)
      obtain ⟨i, he | he⟩ := F19.supp_c cs r hr.1 (fun i j hi hj hadj =>
        F19.Glue.colour_ne_of_adj mat hadj ((col i (supp i hi)).trans (col j (supp j hj)).symm))
      · change r = simpleRoot i at he
        have hri : r i ≠ 0 := by rw [he]; simp [simpleRoot]
        exact (exc i (neCol.mpr (col i (supp i hri))) (Finset.mem_filter.mp (supp i hri)).2 he).elim
      · change r = -simpleRoot i at he
        have hp := hr.2 i; rw [he] at hp; norm_num [simpleRoot] at hp
  · intro i hi hn
    have hin : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,neCol.mp hi⟩,hn⟩
    rw [form,Finset.sum_eq_single_of_mem i hin]
    · change simpleRoot i - (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i)) • _ = _
      rw [show F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 from
        F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i]
      module
    · intro j hj ne
      have hz := F26.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq
        (⟨χ.colour,χ.comm⟩ : F26.Bicolouring cs) ne ((col j hj).trans (col i hin).symm)
      change G (simpleRoot j) (simpleRoot i) = 0 at hz
      rw [hz,mul_zero,zero_smul]

open Classical in
theorem cluster_wall_exists (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ)
    {a} (ha : a ∈ C) :
    ∃ r ∈ positiveRoots cs, ∀ b ∈ C, b ≠ a → F16.CoxeterMatrix.geometricForm M r (yM χ false b) = 0 := by
  let G := F16.CoxeterMatrix.geometricForm M
  let ρ := F16.CoxeterSystem.geometricRepresentation cs
  let y := yM χ false
  let P := fun (S : Finset (B →₀ ℝ)) (v : B →₀ ℝ) =>
    ∃ r ∈ roots cs, ∀ b ∈ S, b ≠ v → G r (y b) = 0
  have back (e : Bool) (S : Finset (B →₀ ℝ)) (hS : S ∈ gammaC χ) (v : B →₀ ℝ) (hv : v ∈ S)
      (hp : P (S.image (F49.tauC χ e)) (F49.tauC χ e v)) : P S v := by
    obtain ⟨w,hww,tr,_,_⟩ := turn_isometry χ e hS
    obtain ⟨r,hr,horth⟩ := hp
    refine ⟨ρ w r,F19.Glue.geometricRepresentation_mem_roots cs w hr,?_⟩
    intro b hb bne
    have nn : F49.tauC χ e b ≠ F49.tauC χ e v := by
      intro eq
      have inv := (F49.BaseApi.tau_eq16 cs χ).2.2.2 e
      exact bne ((inv b (subset_aPos_of_mem_gammaC hS hb)).symm.trans
        ((congrArg (F49.tauC χ e) eq).trans (inv v (subset_aPos_of_mem_gammaC hS hv))))
    have ho := horth _ (Finset.mem_image_of_mem _ hb) nn
    change G r (yM χ false (F49.tauC χ e b)) = 0 at ho
    rw [tr b hb] at ho
    have hzero : G r (ρ w (y b)) = 0 := by split at ho <;> simpa [y,ρ] using ho
    have iso := F2.CoxGeom.CoxeterSystem.geometricForm_geometricRepresentation cs w r (ρ w (y b))
    change G (ρ w r) (ρ w (ρ w (y b))) = G r (ρ w (y b)) at iso
    rw [← Module.End.mul_apply,← map_mul,hww,map_one] at iso
    exact iso.trans hzero
  have till (k : ℕ) (S : Finset (B →₀ ℝ)) (hS : S ∈ gammaC χ) (v : B →₀ ℝ) (hv : v ∈ S)
      (i : B) (hi : (Rphi χ)^[k] v = -simpleRoot i) : P S v := by
    induction k generalizing S v with
    | zero =>
      change v = -simpleRoot i at hi
      refine ⟨simpleRoot i,(simpleRoot_positive cs i).1,?_⟩
      intro b hb ne
      have h0 : b i = 0 := face_rotation_coordinate χ hS v hv b hb ne.symm 0 i hi
      have eq := lambda_simple_pair χ b i
      rw [h0,zero_mul] at eq
      change G (simpleRoot i) (y b) = 0
      change 2 * G (simpleRoot i) (y b) = 0 at eq
      linarith
    | succ k ih =>
      let T := S.image (F49.tauC χ false)
      have hT := (tau_face χ false hS).1
      apply back false S hS v hv
      apply back true T hT _ (Finset.mem_image_of_mem _ hv)
      apply ih _ (tau_face χ true hT).1 _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv))
      rw [← (F49.BaseApi.tau_eq16 cs χ).2.1 v,← Function.iterate_succ_apply]; exact hi
  obtain ⟨k,i,hi⟩ := (F49.rot_neg cs χ).1 a (subset_aPos_of_mem_gammaC hC ha)
  obtain ⟨r,hr,ho⟩ := till k C hC a ha i hi
  rcases (F8.root_nonneg_or_nonpos cs r hr).1 with pos | neg
  · exact ⟨r,⟨hr,pos⟩,ho⟩
  · refine ⟨-r,⟨(F8.neg_mem_roots_iff cs r).2 hr,fun j => by simpa using neg_nonneg.mpr (neg j)⟩,?_⟩
    intro b hb ne
    change G (-r) (y b) = 0
    rw [map_neg,LinearMap.neg_apply,ho b hb ne,neg_zero]

theorem cluster_fan_walls (χ : Bicolouring cs) : ClusterFanWalls χ := by
  obtain ⟨cover,support⟩ := cluster_cover_support χ
  exact ⟨⟨cover,support,fun _ hC _ ha => cluster_wall_exists χ hC.1 ha⟩,
    fun _ hC => face_independent χ hC.1⟩

theorem wall_unique (H : ClusterFanWalls χ) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C)
    {a} (ha : a ∈ C) {r} (hr : r ∈ positiveRoots cs)
    (ho : ∀ b ∈ C, b ≠ a → F16.CoxeterMatrix.geometricForm M r (yM χ false b) = 0) :
    r = wallR cs (yM χ false) C a := by
  obtain ⟨wall,exp⟩ := expansion_in_wall_roots H hC
  apply eq_of_proportional_positive (wall a ha).1 hr (k := wallCoeff χ C r a)
  refine (exp r).trans (Finset.sum_eq_single_of_mem a ha ?_)
  intro b hb ne
  rw [ho b hb ne,zero_div,zero_smul]

open Classical in
theorem pull_simple_root (y : (B →₀ ℝ) → B →₀ ℝ) (f g : Finset (B →₀ ℝ))
    (L : Module.End ℝ (B →₀ ℝ)) (inv : ∀ x, L (L x) = x)
    (maps : ∀ x ∈ PhiY cs y f, L x ∈ PhiY cs y g) {r} (hr : r ∈ PhiY cs y f)
    (hs : L r ∈ PiY cs y g) : r ∈ PiY cs y f := by
  refine ⟨hr,?_⟩
  rintro ⟨s,t,sub,nn,decomp⟩
  have inj : Function.Injective L := (show Function.LeftInverse L L from inv).injective
  apply hs.2
  refine ⟨s.image L,fun x => t (L x),?_,?_,?_⟩
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨maps b (sub hb).1,fun he => (sub hb).2 (inj he)⟩
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    change 0 ≤ t (L (L b))
    rw [inv]; exact nn _ hb
  · rw [Finset.sum_image (fun _ _ _ _ eq => inj eq)]
    simp only [inv]
    simpa [map_sum,map_smul] using congrArg L decomp

/-- A simple root cannot have a positive summand on a different positive-root ray. -/
theorem simple_no_split (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ))
    {r u v : B →₀ ℝ} (hr : r ∈ PiY cs y f) (hu : u ∈ PhiY cs y f) (hv : v ∈ PhiY cs y f)
    (ne : u ≠ r) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (he : r = c • u + d • v) : False := by
  classical
  have nv : v ≠ r := by
    intro ev
    subst v
    apply ne
    apply eq_of_proportional_positive hr.1.1 hu.1 (k := c⁻¹ * (1-d))
    have eq : c • u = (1-d) • r := by rw [sub_smul,one_smul]; exact eq_sub_of_add_eq he.symm
    calc u = c⁻¹ • (c • u) := by rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
         _ = _ := by rw [eq,smul_smul]
  apply hr.2
  let s : Finset (B →₀ ℝ) := {u,v}
  let t (x : B →₀ ℝ) := (if x = u then c else 0) + (if x = v then d else 0)
  refine ⟨s,t,?_,?_,?_⟩
  · intro x hx
    rcases (show x = u ∨ x = v by simpa [s] using hx) with rfl | rfl
    · exact ⟨hu,ne⟩
    · exact ⟨hv,nv⟩
  · intro x _; dsimp [t]; positivity
  · have term (x : B →₀ ℝ) (k : ℝ) (hx : x ∈ s) :
        ∑ b ∈ s, (if b = x then k else 0) • b = k • x := by
      rw [Finset.sum_eq_single_of_mem x hx (fun b _ h => by simp [h])]; simp
    dsimp only [t]; simp_rw [add_smul,Finset.sum_add_distrib]
    rw [term u c (by simp [s]),term v d (by simp [s])]; exact he

theorem simple_pair_nonpositive (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ))
    {r s : B →₀ ℝ} (hr : r ∈ PiY cs y f) (hs : s ∈ PiY cs y f) (ne : r ≠ s) :
    F16.CoxeterMatrix.geometricForm M r s ≤ 0 := by
  by_contra! pos
  let c := 2 * F16.CoxeterMatrix.geometricForm M r s
  have hc : 0 < c := mul_pos (by norm_num) pos
  let q := s - c • r
  have hroot : q ∈ roots cs := by
    obtain ⟨w,i,e⟩ := hr.1.1.1
    have eq := F8.geometricRepresentation_conj_apply cs w i s
    have mem := F19.Glue.geometricRepresentation_mem_roots cs (w * cs.simple i * w⁻¹) hs.1.1.1
    change F8.CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) s ∈ F16.roots cs at mem
    rw [eq] at mem
    change s - (2 * F16.CoxeterMatrix.geometricForm M
      (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) s) •
      F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∈ roots cs at mem
    rwa [e] at mem
  have perp (a) (ha : a ∈ f) : F16.CoxeterMatrix.geometricForm M q (y a) = 0 := by
    simp [q,map_sub,hs.1.2 a ha,hr.1.2 a ha]
  rcases (F8.root_nonneg_or_nonpos cs q hroot).1 with hp | hp
  · apply simple_no_split y f hs hr.1 (v := q) ⟨⟨hroot,hp⟩,perp⟩ ne hc zero_lt_one
    simp [q]
  · have hneg : -q ∈ PhiY cs y f := ⟨⟨(F8.neg_mem_roots_iff cs q).2 hroot,
        fun j => by simpa using (neg_nonneg.mpr (hp j))⟩,fun a ha => by simp [perp a ha]⟩
    apply simple_no_split y f hr hs.1 hneg ne.symm (inv_pos.mpr hc) (inv_pos.mpr hc)
    rw [← smul_add,show s + -q = c • r by dsimp [q]; abel,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]

/-- Linear independence criterion for a family on the positive side of a linear form
whose distinct vectors have nonpositive pairings, specialized to the geometric form. -/
theorem independent_of_nonpositive {ι : Type} (cs : CoxeterSystem M W) (f : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (v : ι → B →₀ ℝ) (hp : ∀ i, 0 < f (v i))
    (hn : Pairwise fun i j => F16.CoxeterMatrix.geometricForm M (v i) (v j) ≤ 0) :
    LinearIndependent ℝ v := by
  classical
  let G := F16.CoxeterMatrix.geometricForm M
  refine linearIndependent_iff'.mpr fun s c hc ↦ ?_
  set x := ∑ i ∈ s with 0 < c i, c i • v i with hx
  set y := ∑ i ∈ s with 0 < -c i, (-c i) • v i with hy
  replace hc : x = y := by
    classical
    simp_rw [hx, hy, neg_smul, Finset.sum_neg_distrib, ← add_eq_zero_iff_eq_neg]
    rw [← hc, ← Finset.sum_union, Finset.sum_subset]
    · grind only [= Finset.subset_iff, = Finset.mem_union, = Finset.mem_filter]
    · simp +contextual [eq_comm (a := (0 : ℝ))]
    · grind only [Finset.disjoint_filter]
  have hx₀ : x = 0 := by
    suffices hq : G x y ≤ 0 by
      by_contra hx
      exact (not_lt_of_ge (hc ▸ hq)) (F8.geometricForm_pos cs y (hc ▸ hx))
    suffices 0 ≤ ∑ x ∈ s with c x < 0, ∑ i ∈ s with 0 < c i, c x * (c i * (G (v i)) (v x)) by
      simpa [hx, hy, map_neg, Finset.mul_sum]
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    change Pairwise (fun i j => G (v i) (v j) ≤ 0) at hn
    grind [Pairwise, mul_nonneg_iff, mul_nonpos_iff]
  have H (c : ι → ℝ) (h : ∑ i ∈ s with 0 < c i, c i • v i = 0) (i : ι) (hi : i ∈ s) : c i ≤ 0 := by
    have : ∑ i ∈ s with 0 < c i, c i * f (v i) = 0 := by simpa using (congr(f $h))
    rw [Finset.sum_eq_zero_iff_of_nonneg (by grind [mul_nonneg])] at this
    by_contra! hi'
    have : 0 < c i * f (v i) := mul_pos hi' (hp i)
    grind
  replace hx (i : ι) (hi : i ∈ s) : c i ≤ 0 := H _ (by grind) i hi
  replace hy (i : ι) (hi : i ∈ s) : -c i ≤ 0 := H (-c ·) (by grind) i hi
  grind

theorem simple_roots_independent (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) :
    LinearIndepOn ℝ id (PiY cs y f) := by
  let G := F16.CoxeterMatrix.geometricForm M
  obtain ⟨η,hη⟩ := dominant_direction cs
  change LinearIndependent ℝ (fun r : PiY cs y f => (r : B →₀ ℝ))
  apply independent_of_nonpositive cs (G η)
  · intro i
    rw [show G η i.val = G i.val η from F2.CoxGeom.CoxeterMatrix.geometricForm_comm M _ _]
    exact hη _ i.property.1.1
  · intro i j ne
    exact simple_pair_nonpositive y f i.property j.property (fun h => ne (Subtype.ext h))

open Classical in
theorem wallRoots_eq_of_simple (H : ClusterFanWalls χ) {f C : Finset (B →₀ ℝ)} (hC : IsCluster χ C)
    (hs : ∀ a ∈ C, a ∉ f → wallR cs (yM χ false) C a ∈ PiY cs (yM χ false) f) :
    (↑((C \ f).image (wallR cs (yM χ false) C)) : Set (B →₀ ℝ)) = PiY cs (yM χ false) f := by
  let y := yM χ false
  let P := PiY cs y f
  let w := wallR cs y C
  apply Set.Subset.antisymm
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    exact hs a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2
  · intro r hr
    by_contra ne
    have notSpan := (simple_roots_independent y f).notMem_span hr
    apply notSpan
    change r ∈ Submodule.span ℝ (id '' (P \ {r}))
    have eq := (expansion_in_wall_roots H hC).2 r
    change r = ∑ a ∈ C, wallCoeff χ C r a • w a at eq
    apply (congrArg (fun x => x ∈ Submodule.span ℝ (id '' (P \ {r}))) eq).mpr
    apply Submodule.sum_mem
    intro a ha
    by_cases af : a ∈ f
    · have h0 : wallCoeff χ C r a = 0 := by unfold wallCoeff; rw [hr.1.2 _ af,zero_div]
      rw [h0,zero_smul]; exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨w a,⟨hs a ha af,?_⟩,rfl⟩
      intro he
      exact ne (Finset.mem_image.mpr ⟨a,Finset.mem_sdiff.mpr ⟨ha,af⟩,he⟩)

def sideSign (e : Bool) : ℤ := if e then 1 else -1

def CanGrow (χ : Bicolouring cs) (e : Bool) (f : Finset (B →₀ ℝ)) : Prop :=
  ∃ i, χ.colour i ≠ e ∧ ∀ b ∈ f, b i = 0

def ClusterSigned (χ : Bicolouring cs) (e : Bool) (C f : Finset (B →₀ ℝ)) : Prop :=
  ∀ a ∈ C, a ∉ f → wallSign cs (yM χ false) C a = sideSign e

def SimpleWalls (χ : Bicolouring cs) (C f : Finset (B →₀ ℝ)) : Prop :=
  ∀ a ∈ C, a ∉ f → wallR cs (yM χ false) C a ∈ PiY cs (yM χ false) f

open Classical in
theorem growing_step (H : ClusterFanWalls χ) {C f : Finset (B →₀ ℝ)} {e : Bool}
    (hC : IsCluster χ C) (sub : f ⊆ C) (hs : ClusterSigned χ e C f)
    (can : CanGrow χ e f) :
    ∃ g ⊆ C, (C \ g).card < (C \ f).card ∧ ClusterSigned χ e C g ∧
      (SimpleWalls χ C g → SimpleWalls χ C f) := by
  obtain ⟨i,hcol,hzero⟩ := can
  let n := -simpleRoot i
  let g := insert n f
  have hσ : sideSign e = 1 ∨ sideSign e = -1 := by cases e <;> simp [sideSign]
  have ci : ((sideSign e : ℤ) : ℝ) = -TWU.epsCol χ i := by
    cases e <;> cases h : χ.colour i <;> simp_all [sideSign,TWU.epsCol]
  have hn : n ∈ C := forced_negative_simple H hC i hzero hσ ci hs
  have nf : n ∉ f := by intro h; have z := hzero n h; simp [n,simpleRoot] at z
  have sep (b) (hb : b ∈ C) (ne : b ≠ n) :
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) (yM χ false b) = 0 := by
    have hb0 : b i = 0 := face_rotation_coordinate χ hC.1 n hn b hb (Ne.symm ne) 0 i rfl
    have hi := lambda_simple_pair χ b i
    rw [hb0,zero_mul] at hi; linarith
  have wr : wallR cs (yM χ false) C n = simpleRoot i :=
    (wall_unique H hC hn (simpleRoot_positive cs i) sep).symm
  refine ⟨g,Finset.insert_subset hn sub,?_,?_,?_⟩
  · apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.sdiff_subset_sdiff (by rfl) (Finset.subset_insert _ _),?_⟩
    intro eq
    have hm : n ∈ C \ f := Finset.mem_sdiff.mpr ⟨hn,nf⟩
    have mm : n ∈ C \ g := eq ▸ hm
    exact (Finset.mem_sdiff.mp mm).2 (Finset.mem_insert_self _ _)
  · intro a ha hg; exact hs a ha (fun hf => hg (Finset.mem_insert_of_mem hf))
  · intro root a ha af
    by_cases an : a = n
    · subst a; rw [wr]
      apply simpleRoot_mem_PiY
      exact ⟨simpleRoot_positive cs i,fun b hb => sep b (sub hb) (fun he => nf (he ▸ hb))⟩
    · apply simpleRoots_insert_subset (yM χ false) f n _ (root a ha (by simp [g,an,af]))
      have pair (z : B →₀ ℝ) := signedAxis_pair χ z (fun _ => false) i
      change ∀ z, 2 * F16.CoxeterMatrix.geometricForm M z (yM χ false n) =
        (if false = χ.colour i then z i else -z i) at pair
      cases h : χ.colour i
      · left; intro z hz; have eq := pair z; simp [h] at eq; linarith [hz.1.2 i]
      · right; intro z hz; have eq := pair z; simp [h] at eq; linarith [hz.1.2 i]

open Classical in
theorem turning_step (H : ClusterFanWalls χ) {C f : Finset (B →₀ ℝ)} {e : Bool}
    (hC : IsCluster χ C) (sub : f ⊆ C) (hs : ClusterSigned χ e C f)
    (stop : ¬ CanGrow χ e f) :
    let τ := F49.tauC χ e
    ClusterSigned χ (!e) (C.image τ) (f.image τ) ∧
      (SimpleWalls χ (C.image τ) (f.image τ) → SimpleWalls χ C f) := by
  classical
  let τ := F49.tauC χ e
  let y := yM χ false
  let G := F16.CoxeterMatrix.geometricForm M
  obtain ⟨w,hww,tr,pos,_⟩ := turn_isometry χ e hC.1
  let L := F16.CoxeterSystem.geometricRepresentation cs w
  have inv (x : B →₀ ℝ) : L (L x) = x := by
    dsimp only [L]; rw [← Module.End.mul_apply,← map_mul,hww,map_one]; rfl
  have invol := (F49.BaseApi.tau_eq16 cs χ).2.2.2 e
  have inj : Set.InjOn τ (C : Set (B →₀ ℝ)) := fun a ha b hb eq =>
    (invol a (subset_aPos_of_mem_gammaC hC.1 ha)).symm.trans
      ((congrArg τ eq).trans (invol b (subset_aPos_of_mem_gammaC hC.1 hb)))
  have hc' : IsCluster χ (C.image τ) := ⟨(tau_face χ e hC.1).1,(tau_face χ e hC.1).2.trans hC.2⟩
  let exc := fun a : B →₀ ℝ => ∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i
  have pair (r a : B →₀ ℝ) (ha : a ∈ C) :
      G (L r) (y (τ a)) = if exc a then G r (y a) else -G r (y a) := by
    change G (L r) (yM χ false (F49.tauC χ e a)) = _
    rw [tr a ha]
    have iso : G (L r) (L (y a)) = G r (y a) :=
      F2.CoxGeom.CoxeterSystem.geometricForm_geometricRepresentation cs w _ _
    by_cases h : exc a
    · simpa only [exc,ite_eq_left h] using iso
    · simpa only [exc,ite_eq_right h,map_neg,neg_inj] using iso
  have maps (r : B →₀ ℝ) (hr : r ∈ PhiY cs y f) : L r ∈ PhiY cs y (f.image τ) := by
    refine ⟨pos r hr.1 ?_,?_⟩
    · intro i hi _ eq
      apply stop
      refine ⟨i,hi,?_⟩
      intro b hb
      have h0 : G (simpleRoot i) (y b) = 0 := eq ▸ hr.2 b hb
      have p := lambda_simple_pair χ b i
      change 2 * G (simpleRoot i) (y b) = _ at p
      rw [h0,mul_zero] at p
      cases h : χ.colour i <;> simpa [TWU.epsCol,h] using p.symm
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      rw [pair r a (sub ha),hr.2 a ha,neg_zero,ite_self]
  have facts (a) (ha : a ∈ C) (nf : a ∉ f) :
      let r := wallR cs y C a
      r ∈ PhiY cs y f ∧ L r = wallR cs y (C.image τ) (τ a) ∧ ¬ exc a := by
    let r := wallR cs y C a
    have wall := (expansion_in_wall_roots H hC).1 a ha
    have hr : r ∈ PhiY cs y f :=
      ⟨wall.1,fun b hb => wall.2.1 b (sub hb) (fun eq => nf (eq ▸ hb))⟩
    refine ⟨hr,wall_unique H hc' (Finset.mem_image_of_mem _ ha) (maps r hr).1 ?_,?_⟩
    · intro b hb ne
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
      have zero : G r (y t) = 0 := wall.2.1 t ht (fun eq => ne (congrArg τ eq))
      change G (L r) (y (τ t)) = 0
      rw [pair r t ht,zero,neg_zero,ite_self]
    · rintro ⟨i,hi,eq⟩
      apply stop; refine ⟨i,hi,?_⟩
      intro b hb
      exact face_rotation_coordinate χ hC.1 a ha b (sub hb) (fun ab => nf (ab ▸ hb)) 0 i eq
  constructor
  · intro t ht nf
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    have af : a ∉ f := fun h => nf (Finset.mem_image_of_mem _ h)
    obtain ⟨_,wr,regular⟩ := facts a ha af
    let r := wallR cs y C a
    have orig := hs a ha af
    change (if 0 < G r (y a) then (1:ℤ) else -1) = sideSign e at orig
    have nn : G r (y a) ≠ 0 := ((expansion_in_wall_roots H hC).1 a ha).2.2
    change (if 0 < G (wallR cs y (C.image τ) (τ a)) (y (τ a)) then (1:ℤ) else -1) = _
    rw [← wr,pair _ a ha,ite_eq_right regular]
    change (if 0 < -G r (y a) then (1:ℤ) else -1) = sideSign (!e)
    rcases lt_or_gt_of_ne nn with h | h
    · cases e <;> simp [sideSign,h,not_lt_of_gt h] at orig ⊢
    · cases e <;> simp [sideSign,h,not_lt_of_gt h] at orig ⊢
  · intro dest a ha nf
    obtain ⟨hr,wr,regular⟩ := facts a ha nf
    apply pull_simple_root y f (f.image τ) L inv maps hr
    rw [wr]
    apply dest _ (Finset.mem_image_of_mem _ ha)
    intro hn
    obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp hn
    exact nf (inj (sub hb) ha eq ▸ hb)

open Classical in
theorem simple_at_signed (H : ClusterFanWalls χ) :
    ∀ (d : ℕ) (C f : Finset (B →₀ ℝ)) (e : Bool), IsCluster χ C → f ⊆ C →
      (C \ f).card = d → ClusterSigned χ e C f → SimpleWalls χ C f := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    let P := fun (e : Bool) (C f : Finset (B →₀ ℝ)) (b : B →₀ ℝ) =>
      IsCluster χ C ∧ f ⊆ C ∧ (C \ f).card = d ∧ ClusterSigned χ e C f ∧
        (¬ SimpleWalls χ C f) ∧ b ∈ C ∧ b ∉ f
    let step := fun (e : Bool) (s : Finset (B →₀ ℝ)) => s.image (F49.tauC χ e)
    have noGrow {e C f b} (p : P e C f b) : ¬ CanGrow χ e f := by
      obtain ⟨hC,hf,hd,hs,bad,_⟩ := p
      intro hg
      obtain ⟨g,sub,lt,sg,back⟩ := growing_step H hC hf hs hg
      exact bad (back (ih _ (lt_of_lt_of_eq lt hd) C g e hC sub rfl sg))
    have avoid {e C f b} (p : P e C f b) (i : B) (hi : χ.colour i ≠ e) : b ≠ -simpleRoot i := by
      intro he
      apply noGrow p
      refine ⟨i,hi,?_⟩
      obtain ⟨hC,sub,_,_,_,hb,bf⟩ := p
      intro a ha
      exact face_rotation_coordinate χ hC.1 b hb a (sub ha) (fun eq => bf (eq ▸ ha)) 0 i he
    have move (e) {C f b} (p : P e C f b) : P (!e) (step e C) (step e f) (F49.tauC χ e b) := by
      have ng := noGrow p
      obtain ⟨hC,sub,hd,hs,bad,hb,bf⟩ := p
      have hf := (F16.gammaC_isComplex cs χ).2 C hC.1 f sub
      have tr := turning_step H hC sub hs ng
      have tc := tau_face χ e hC.1
      have tf := tau_face χ e hf
      have sub' := Finset.image_subset_image (f := F49.tauC χ e) sub
      refine ⟨⟨tc.1,tc.2.trans hC.2⟩,sub',?_,tr.1,fun h => bad (tr.2 h),Finset.mem_image_of_mem _ hb,?_⟩
      · dsimp only [step]; rw [Finset.card_sdiff_of_subset sub',tc.2,tf.2,← Finset.card_sdiff_of_subset sub,hd]
      · intro mm
        obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp mm
        have inv := (F49.BaseApi.tau_eq16 cs χ).2.2.2 e
        have h : a = b := (inv a (subset_aPos_of_mem_gammaC hf ha)).symm.trans
          ((congrArg (F49.tauC χ e) eq).trans (inv b (subset_aPos_of_mem_gammaC hC.1 hb)))
        exact bf (h ▸ ha)
    have advance {C f b} (p : P false C f b) :
        ∃ D g, P false D g (Rphi χ b) ∧ ∀ i, Rphi χ b ≠ -simpleRoot i := by
      have mid := move false p
      have fin := move true mid
      rw [(F49.BaseApi.tau_eq16 cs χ).2.1 b]
      refine ⟨_,_,fin,?_⟩
      intro i he
      by_cases hi : χ.colour i = true
      · exact avoid fin i (by simpa [hi]) he
      · have fixed : F49.tauC χ true (-simpleRoot i) = -simpleRoot i := by
          unfold F49.tauC; rw [ite_eq_left (show ∃ j, χ.colour j ≠ true ∧ -simpleRoot i = -simpleRoot j from ⟨i,hi,rfl⟩)]
        have ha : F49.tauC χ false b ∈ aPos cs := (F49.BaseApi.tau_aPos16 cs χ).1 false b
          (subset_aPos_of_mem_gammaC p.1.1 p.2.2.2.2.2.1)
        have inv := (F49.BaseApi.tau_eq16 cs χ).2.2.2 true _ ha
        exact avoid mid i hi (inv.symm.trans ((congrArg (F49.tauC χ true) he).trans fixed))
    intro C f e hC sub hd hs
    by_contra bad
    have pick : ∃ b ∈ C, b ∉ f := by
      by_contra! h; exact bad (fun a ha af => (af (h a ha)).elim)
    obtain ⟨b,hb,bf⟩ := pick
    have initial : P e C f b := ⟨hC,sub,hd,hs,bad,hb,bf⟩
    obtain ⟨X,Y,x,hx⟩ : ∃ X Y x, P false X Y x := by
      cases e
      · exact ⟨_,_,_,initial⟩
      · exact ⟨_,_,_,move true initial⟩
    have walk (k : ℕ) : ∃ S g, P false S g ((Rphi χ)^[k] x) := by
      induction k with
      | zero => exact ⟨_,_,hx⟩
      | succ k hk =>
        obtain ⟨S,g,p⟩ := hk
        obtain ⟨D,u,q,_⟩ := advance p
        rw [Function.iterate_succ_apply']; exact ⟨D,u,q⟩
    obtain ⟨k,i,he⟩ := (F49.rot_neg cs χ).1 (Rphi χ x)
      (rphi_mem_aPos_i cs χ (subset_aPos_of_mem_gammaC hx.1.1 hx.2.2.2.2.2.1))
    obtain ⟨S,g,p⟩ := walk k
    obtain ⟨_,_,_,exclude⟩ := advance p
    apply exclude i
    exact ((Function.iterate_succ_apply' (Rphi χ) k x).symm.trans
      (Function.iterate_succ_apply (Rphi χ) k x)).trans he

/-- Both conclusions for a face and either side of the bipartite cluster fan. -/
theorem two_sides [DecidableEq B] (χ : Bicolouring cs) {f : Finset (B →₀ ℝ)}
    (hf : f ∈ gammaC χ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    (∃! C, IsCluster χ C ∧ f ⊆ C ∧
      ∀ a ∈ C, a ∉ f → wallSign cs (yM χ false) C a = σ) ∧
    ∀ C, IsCluster χ C → f ⊆ C →
      (∀ a ∈ C, a ∉ f → wallSign cs (yM χ false) C a = σ) →
      (↑((C \ f).image (wallR cs (yM χ false) C)) : Set (B →₀ ℝ)) = PiY cs (yM χ false) f := by
  have H := cluster_fan_walls χ
  refine ⟨uniqueCluster_of_fan H hf hσ,?_⟩
  intro C hC sub hs
  have roots : SimpleWalls χ C f := by
    rcases hσ with rfl | rfl
    · exact simple_at_signed H _ C f true hC sub rfl hs
    · exact simple_at_signed H _ C f false hC sub rfl hs
  have eqn := wallRoots_eq_of_simple H hC (f := f) roots
  ext z
  simpa only [Finset.mem_coe, Finset.mem_image, Finset.mem_sdiff] using Set.ext_iff.mp eqn z

end HXP1L34Aux

theorem P1L34.unitProof_P1L34 : P1L34.UNIT_P1L34 := by
  intro B W _ _ M _ _ cs χ f hf σ hσ
  exact HXP1L34Aux.two_sides χ hf hσ
