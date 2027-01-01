/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FacetSkeleton
public import Library.MilnorTools.PosAgreeOf
public import Library.MilnorTools.AddIso
public import Library.MilnorTools.MutMMutM

@[expose] public section

/-!
# Classes of reachable collections and the stability space

HAND PROOF. (1) `tl k p` is the matrix of the change of classes under a tilt at `k`. It is an involution. The mutation of a skew-symmetric matrix `v` is `tl · v · tlᵀ`, for each of the two signs; this is by the cases of the maximum in the mutation rule (`mut_congr`). (2) `lft`: an additive function on the objects factors through `K_0`.
(3) The Euler pairing of the simple objects is the matrix of the quiver, and it is skew-symmetric (`vR_skew`, `vM_simples`). (4) `classes`: induction on the number of tilts. The classes of a reachable collection are `[Y_i] = Σ_j g_ij [S_j]` with an invertible integer matrix `g`, and its matrix is `g Q gᵀ`.
(5) `br94z`, `br94q`: from the listed statements on the nodes of the atlas, which are hypotheses of these theorems, there is a homeomorphism between the finite-type part of the stability space and the tropical atlas, and it agrees with the charts.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

section

namespace SKEL

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open VIII10C.DG (DQ IsSimpleAt Stab StabBr)

open SMCD Matrix

open CLCHART (TropAtlas mutM mutT)

open BRCHART (sig Sig U IsVarpi)

open STABZ (cl Fcell IsClass BR94Z IsSimples)

section Mat

variable {B : Type} [Fintype B] [DecidableEq B] {R : Type} [CommRing R]

/-- the matrix of the classes after a tilt at `k`: row `k` is `-e_k`, row `i` is `e_i + p_i e_k` -/
def tl (k : B) (p : B → R) : Matrix B B R := fun i j => if i = k then (if j = k then -1 else 0) else (if i = j then 1 else 0) + if j = k then p i else 0

theorem tl_mul (k : B) (p : B → R) (g : Matrix B B R) (i j : B) : (tl k p * g) i j = if i = k then -g k j else g i j + p i * g k j := by
  rw [Matrix.mul_apply]
  by_cases h : i = k
  · simp [tl, h]
  · simp [tl, h, add_mul, Finset.sum_add_distrib]

theorem tl_sq (k : B) (p : B → R) : tl k p * tl k p = 1 := by
  ext i j
  rw [tl_mul, Matrix.one_apply]
  by_cases h : i = k
  · subst h; by_cases h' : i = j
    · simp [tl, h']
    · simp [tl, h', Ne.symm h']
  · by_cases h' : j = k
    · subst h'; simp [tl, h]
    · by_cases h2 : i = j <;> simp [tl, h, h', h2]

theorem mul_tl (k : B) (p : B → R) (g : Matrix B B R) (i j : B) : (g * (tl k p)ᵀ) i j = if j = k then -g i k else g i j + p j * g i k := by
  have h : g * (tl k p)ᵀ = (tl k p * gᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [h, Matrix.transpose_apply, tl_mul]; rfl

theorem aux_p (x y z : ℝ) : (if 0 ≤ -x ∧ 0 ≤ y then z + -x * y else if -x ≤ 0 ∧ y ≤ 0 then z - -x * y else z) = z + max 0 x * y + max 0 y * -x := by
  rcases lt_trichotomy x 0 with a | rfl | a <;> rcases lt_trichotomy y 0 with b | rfl | b <;>
    simp [*, le_of_lt, not_le_of_gt,] <;> ring

theorem aux_m (x y z : ℝ) : (if 0 ≤ -x ∧ 0 ≤ y then z + -x * y else if -x ≤ 0 ∧ y ≤ 0 then z - -x * y else z) = z + max 0 (-x) * y + max 0 (-y) * -x := by
  rcases lt_trichotomy x 0 with a | rfl | a <;> rcases lt_trichotomy y 0 with b | rfl | b <;>
    simp [*, le_of_lt, not_le_of_gt,] <;> ring

/-- mutation of a skew matrix is the change of the basis, for both signs -/
theorem mut_congr (v : Matrix B B ℝ) (hv : ∀ i j, v i j = -v j i) (k : B) (p : B → ℝ) (hp : (∀ i, p i = max 0 (v k i)) ∨ ∀ i, p i = max 0 (-v k i)) :
    mutM v k = tl k p * v * (tl k p)ᵀ := by
  have h0 : v k k = 0 := by have := hv k k; linarith
  ext i j
  rw [mul_tl, tl_mul, tl_mul]
  have hi := hv i k
  unfold mutM
  by_cases h1 : i = k
  · subst h1; by_cases h2 : j = i
    · subst h2; simp [h0]
    · simp [h2, h0]
  · by_cases h2 : j = k
    · subst h2; simp [h1, h0]
    · simp only [h1, h2, ite_false, or_self, h0, mul_zero, add_zero]
      rw [hi]
      rcases hp with hp | hp <;> rw [hp i, hp j]
      · exact aux_p _ _ _
      · exact aux_m _ _ _

end Mat

section Lft

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

def lft {G : Type*} [AddCommGroup G] {f : C → G} (hf : Addv f) : K0 C →+ G :=
  QuotientAddGroup.lift (SMCD.Rel C) (FreeAbelianGroup.lift f) ((AddSubgroup.closure_le _).2 (by
    rintro _ ⟨t, ht, rfl⟩
    show FreeAbelianGroup.lift f _ = 0
    rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, hf t ht]; abel))

theorem lft_cls {G : Type*} [AddCommGroup G] {f : C → G} (hf : Addv f) (X : C) : lft hf (cls X) = f X := FreeAbelianGroup.lift_apply_of f X

end Lft

section Cls

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem vM_iso {Y Y' : B → DQ B} (h : ∀ i, Nonempty (Y i ≅ Y' i)) : vR Y = vR Y' := by
  ext i j
  unfold vR vM
  rw [finrank_iso (h j).some (shi 1 (h i).some), finrank_iso (h i).some (shi 1 (h j).some)]

theorem vR_skew (Y : B → DQ B) (i j : B) : vR Y i j = -vR Y j i := by unfold vR vM; push_cast; ring

/-- small test of K3 (b): the matrix of the simple objects is the matrix of the quiver -/
theorem vM_simples (h : K3b B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) (i j : B) : vM S i j = VIII10C.quivM B i j := by
  unfold vM VIII10C.quivM
  rw [h.2.2 S hS j i 1, h.2.2 S hS i j 1]; simp

/-- G10, the classes: the classes of a reachable `Y` are `[Y i] = ∑ g_ij [S j]` with `g` invertible over `ℤ`, and `vM Y = g (quivM) gᵀ` -/
theorem classes (h3b : K3b B) (h3a : G3a B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) {Y : B → DQ B} (hY : Rch S Y) :
    ∃ g : Matrix B B ℤ, IsUnit g ∧ (∀ i, cls (Y i) = ∑ j, g i j • cls (S j)) ∧
      vR Y = g.map (Int.castRingHom ℝ) * (Matrix.of fun i j => (VIII10C.quivM B i j : ℝ)) * (g.map (Int.castRingHom ℝ))ᵀ := by
  have key : ∀ (Y Y' : B → DQ B) (k : B) (p : B → ℤ), ((∀ i, p i = max 0 (vM Y k i)) ∨ ∀ i, p i = max 0 (-vM Y k i)) → cls (Y' k) = -cls (Y k) → (∀ j ≠ k, cls (Y' j) = cls (Y j) + p j • cls (Y k)) → vR Y' = mutM (vR Y) k →
      (∃ g : Matrix B B ℤ, IsUnit g ∧ (∀ i, cls (Y i) = ∑ j, g i j • cls (S j)) ∧ vR Y = g.map (Int.castRingHom ℝ) * (Matrix.of fun i j => (VIII10C.quivM B i j : ℝ)) * (g.map (Int.castRingHom ℝ))ᵀ) →
      ∃ g : Matrix B B ℤ, IsUnit g ∧ (∀ i, cls (Y' i) = ∑ j, g i j • cls (S j)) ∧ vR Y' = g.map (Int.castRingHom ℝ) * (Matrix.of fun i j => (VIII10C.quivM B i j : ℝ)) * (g.map (Int.castRingHom ℝ))ᵀ := by
    rintro Y Y' k p hp h1 h2 h3 ⟨g, hg, hc, hv⟩
    refine ⟨tl k p * g, (IsUnit.of_mul_eq_one _ (tl_sq k p)).mul hg, fun i => ?_, ?_⟩
    · by_cases h : i = k
      · subst h
        rw [h1, hc, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [tl_mul, ite_eq_left rfl, neg_smul]
      · rw [h2 i h, hc i, hc k, Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [tl_mul, ite_eq_right h, add_smul, mul_smul]
    · have e : (tl k p).map (Int.castRingHom ℝ) = tl k fun i => ((p i : ℤ) : ℝ) := by
        ext i j; simp only [Matrix.map_apply, tl]; split_ifs <;> simp
      rw [h3, mut_congr (vR Y) (vR_skew Y) k (fun i => ((p i : ℤ) : ℝ)) ?_, hv, Matrix.map_mul, e, Matrix.transpose_mul]
      · simp only [Matrix.mul_assoc]
      · rcases hp with hp | hp
        · exact .inl fun i => by rw [hp i]; unfold vR; push_cast; rfl
        · exact .inr fun i => by rw [hp i]; unfold vR; push_cast; rfl
  induction hY with
  | base h =>
    refine ⟨1, isUnit_one, fun i => ?_, ?_⟩
    · rw [Addv.iso cls_add (h i).some]; simp [Matrix.one_apply]
    · rw [vM_iso h]; ext i j; simp [Matrix.map_one, vR, vM_simples h3b hS]
  | @fwd Y Y' k hY hF ih =>
    obtain ⟨h1, h2, h3⟩ := (h3a S hS Y Y' k hY).1 hF
    exact key Y Y' k _ (.inl fun _ => rfl) h1 h2 h3 ih
  | @bwd Y Y' k hY hF ih =>
    obtain ⟨h1, h2, h3⟩ := (h3a S hS Y Y' k hY).2 hF
    exact key Y Y' k _ (.inr fun _ => rfl) h1 h2 h3 ih

omit [DecidableEq B] in
/-- an additive function with values in `ℂ` on a combination of classes -/
theorem isClass_of {S Y : B → DQ B} {g : Matrix B B ℤ} (h : ∀ i, cls (Y i) = ∑ j, g i j • cls (S j)) : IsClass S Y g := by
  intro f hf i
  have hF : ∀ E, lft (f := f) hf (cls E) = f E := lft_cls (f := f) hf
  rw [← hF, h i, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, hF, zsmul_eq_mul]

end Cls

section G10

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem ex_simples (hB : Dyn B) : ∃ S : B → DQ B, ∀ i, IsSimpleAt i (S i) := by
  obtain ⟨M, W, _, _, cs, hM, hs, hQ⟩ := hB
  exact (SIMPLES.unitProof_SIMPLES.2.2.2 B W M cs hQ).1

/-- **G10 for each exchange graph and each family**: the nodes give `BR94Z A S`. -/
theorem br94z (hB : Dyn B) (h3b : K3b B) (h3a : G3a B) (h5b : G5b B) (h6 : G6 B) (h8 : G8 B) (h9a : G9a B) (h9b : G9b B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i))
    (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) : BR94Z A S := by
  obtain ⟨q, hq, -, hch⟩ := h6 S hS A s₀ e₀ he
  obtain ⟨Ω, hΩ⟩ := h8 S hS A s₀ e₀ he q hq
  have hT7 : TROPICAL.T7 A B := by
    obtain ⟨M, W, _, _, cs, hM, hs, hQ⟩ := hB
    exact ((TROPICAL.unitProof_TROPICAL_ADE B W M cs hM hs hQ).2 A s₀ e₀ he).2.2.2
  refine ⟨(h9b S hS A s₀ e₀ he q hq Ω hΩ).homeomorph, fun σ => ?_⟩
  obtain ⟨Y, hY, hU⟩ := h5b S hS σ
  obtain ⟨s, o, hs, hv⟩ := hch Y hY
  obtain ⟨h1, h2, h3⟩ := h9a S hS A s₀ e₀ he q hq Ω hΩ σ Y hY hU s o hs hv
  obtain ⟨-, -, -, w, hw, -⟩ := hT7.2 _ h1 s fun x hx => hx.1
  obtain ⟨g, hg, hc, hm⟩ := classes h3b h3a hS hY
  refine ⟨s, face A s o Y σ, w, o, Y, g, h1, fun x hx => hx.1, hw, h2, hg, isClass_of hc, fun i j => ?_, (h3 w hw).mono fun σ' h => h.2⟩
  rw [← hv i j, hm, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  rfl

/-- **NODE G10**: `STABFIN.BR94Q B`, the cited input of the headline, from the nodes K3 (b), G3 (a), G5 (b), G6, G8, G9. -/
theorem br94q (hB : Dyn B) (h3b : K3b B) (h3a : G3a B) (h5b : G5b B) (h6 : G6 B) (h8 : G8 B) (h9a : G9a B) (h9b : G9b B) : STABFIN.BR94Q B := by
  obtain ⟨S, hS⟩ := ex_simples hB
  obtain ⟨A, s₀, e₀, he⟩ := CLCHART.unitProof_CLSPACE.1 B fun i j => (VIII10C.quivM B i j : ℝ)
  exact ⟨A, s₀, e₀, S, he, hS, br94z hB h3b h3a h5b h6 h8 h9a h9b hS A s₀ e₀ he⟩

end G10

end SKEL

end
