/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.EqOfTwo
public import Library.MilnorTools.RankMapField
public import Library.MilnorTools.FactorOfSplitQuotient
public import Library.MilnorTools.ZpwImageZero
public import Library.ParkingComplex.Step60.Main
public import Library.ParkingComplex.Step74.Act
public import Mathlib
public import Library.MilnorTools.ConnectedGraph
public import Library.MilnorTools.PureMinusOne
public import Library.ParkingComplex.Step61.RankApi
public import Library.ParkingComplex.Step13.Glue
public import Library.ParkingComplex.Step26.MainOpt
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Matrix.Normed
public import Library.ParkingComplex.Step25.TVGraph
public import Library.ParkingComplex.Step25.Forest

@[expose] public section

/-!
# Finite invariant sets of vectors for the groups of rank at least six

HAND PROOF. Let the group act on the Euclidean space with the unit simple roots `a_i`. (1) A property that the simple reflections keep is kept by the whole group (`stab_of_simple`). An invariant set with a vector `≠ 0` spans the space, because the group is irreducible (`span_top`). (2) `laced`: let all labels be at most 3. The set `Y` of the vectors `√2 w a_i` consists of vectors of length `√2` with integral products, and it is closed under its reflections; its number is `n h`, and `∑ ⟨β, x⟩² = 2h ⟨x, x⟩` on it. The theorem on such systems (`dich`) gives three cases: the vectors are the differences `y - y'` of a set `Z`
with constant products; or they are the sums `y + y'` of orthogonal vectors of a set `Z = -Z` of unit vectors; or a numerical relation between `n` and `h` holds. In the first two cases the simple reflections permute `Z`, by direct computation: this gives `CA`, with permutations, or `CD`, with even sign changes, where the product of the reflections in `y + y'` and `y - y'` changes the two signs. The number of `Z` is `h + 2`, by a count of the products. The third case is `CE`. (3) `four`: let a label be 4 (larger labels do not occur for this rank). By the classification of the diagrams it is the only label
larger than 3, and one end `u` of this edge has no other neighbour. Scale the other simple roots by `√2`; the products become integral, so the vectors of the orbit of `a_u` have products `0, ± 1`. So any two of them are equal, opposite or orthogonal, and the reflection in one of them changes only its sign: this is `CB`. (4) `cases` puts (2) and (3) together.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


noncomputable section

namespace DegG

open scoped RealInnerProductSpace

open Classical F1 F16 C86 DegR

variable {B W : Type} [Group W] [Fintype B] [DecidableEq B] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (R : C86.Rlz cs (Fintype.card B))

local notation "VV" => EuclideanSpace ℝ (Fin (Fintype.card B))

/-- the simple root as a vector of the Euclidean space -/
def av (i : B) : VV := R.φ (simpleRoot i)

theorem av_inner (i j : B) : ⟪av R i, av R j⟫ = -Real.cos (Real.pi / M i j) := by
  rw [av, av, R.inner]; exact F16.Glue.geometricForm_simpleRoot_simpleRoot i j

theorem av_self (i : B) : ⟪av R i, av R i⟫ = 1 := by rw [av, R.inner]; exact F16.Glue.geometricForm_simpleRoot_self i

theorem f_simple (i : B) (x : VV) : R.f (cs.simple i) x = x - (2 * ⟪av R i, x⟫) • av R i := by
  obtain ⟨v, rfl⟩ := R.φ.surjective x
  rw [R.apply, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, av, R.inner]

theorem f_mul (v w : W) (x : VV) : R.f (v * w) x = R.f v (R.f w x) := by rw [map_mul]; rfl

theorem f_one (x : VV) : R.f 1 x = x := by rw [map_one]; rfl

theorem f_inv (w : W) (x : VV) : R.f w (R.f w⁻¹ x) = x := by rw [← f_mul, mul_inv_cancel, f_one]

theorem f_inv' (w : W) (x : VV) : R.f w⁻¹ (R.f w x) = x := by rw [← f_mul, inv_mul_cancel, f_one]

theorem f_conj (w : W) (i : B) (x : VV) : R.f (w * cs.simple i * w⁻¹) x = x - (2 * ⟪R.f w (av R i), x⟫) • R.f w (av R i) := by
  rw [f_mul, f_mul, f_simple, map_sub, map_smul, f_inv]
  congr 3
  have h1 := (R.f w).inner_map_map (av R i) (R.f w⁻¹ x)
  rw [f_inv] at h1; rw [h1]

theorem stab_of_simple {Y : VV → Prop} (h : ∀ i y, Y y → Y (R.f (cs.simple i) y)) (w : W) : ∀ y, Y y → Y (R.f w y) := by
  induction w using cs.simple_induction_left with
  | one => intro y hy; rwa [f_one]
  | mul_simple_left w i ih => intro y hy; rw [f_mul]; exact h i _ (ih y hy)

theorem irr' (hirr : IsIrreducible M) (K : Submodule ℝ VV) (h : ∀ w x, x ∈ K → R.f w x ∈ K) : K = ⊥ ∨ K = ⊤ :=
  (R.irr hirr).irr K (by rintro _ ⟨w, rfl⟩ x hx; exact h w x hx)

theorem span_top (hirr : IsIrreducible M) {Y : Finset VV} (hY : ∀ w, ∀ y ∈ Y, R.f w y ∈ Y) {y : VV} (hy : y ∈ Y) (h0 : y ≠ 0) : Submodule.span ℝ (Y : Set VV) = ⊤ := by
  refine (irr' R hirr _ fun w x hx => ?_).resolve_left fun h => h0 ?_
  · induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hY w x hx)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul t x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  · have : y ∈ Submodule.span ℝ (Y : Set VV) := Submodule.subset_span hy
    rwa [h, Submodule.mem_bot] at this

/-- the lattice of the scaled simple roots -/
theorem lat (v : B → VV) (h1 : ∀ i j, ∃ k : ℤ, (2 * ⟪av R i, v j⟫) • av R i = k • v i) (h2 : ∀ i j, ∃ k : ℤ, ⟪v i, v j⟫ = k) (w w' : W) (i j : B) : ∃ k : ℤ, ⟪R.f w (v i), R.f w' (v j)⟫ = k := by
  let L := AddSubgroup.closure (Set.range v)
  have hv : ∀ i, v i ∈ L := fun i => AddSubgroup.subset_closure ⟨i, rfl⟩
  have hs : ∀ w x, x ∈ L → R.f w x ∈ L := fun w => stab_of_simple R (Y := fun x => x ∈ L) (fun i x hx => by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨k, hk⟩ := h1 i j
      rw [f_simple, hk]; exact L.sub_mem (hv j) (L.zsmul_mem (hv i) k)
    | zero => rw [map_zero]; exact L.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact L.neg_mem hx) w
  have hp : ∀ x ∈ L, ∀ y ∈ L, ∃ k : ℤ, ⟪x, y⟫ = k := fun x hx y hy => by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hy using AddSubgroup.closure_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h2 i j
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy => obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, by rw [inner_add_right, ha, hb]; push_cast; rfl⟩
      | neg x _ hx => obtain ⟨a, ha⟩ := hx; exact ⟨-a, by rw [inner_neg_right, ha]; push_cast; rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy => obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, by rw [inner_add_left, ha, hb]; push_cast; rfl⟩
    | neg x _ hx => obtain ⟨a, ha⟩ := hx; exact ⟨-a, by rw [inner_neg_left, ha]; push_cast; rfl⟩
  exact hp _ (hs w _ (hv i)) _ (hs w' _ (hv j))

def Stab (Y : Finset VV) : Prop := (∀ w, ∀ y ∈ Y, R.f w y ∈ Y) ∧ Submodule.span ℝ (Y : Set VV) = ⊤

def Sgn (Y : Finset VV) : Prop := (∀ y ∈ Y, ⟪y, y⟫ = 1) ∧ (∀ y ∈ Y, -y ∈ Y) ∧ ∀ y ∈ Y, ∀ y' ∈ Y, y' = y ∨ y' = -y ∨ ⟪y, y'⟫ = 0

/-- permutations -/
def CA : Prop := ∃ (Y : Finset VV) (c : ℝ), Stab R Y ∧ ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ⟪y, y'⟫ = c

/-- signed permutations with all sign changes -/
def CB : Prop := ∃ Y : Finset VV, Stab R Y ∧ Sgn Y ∧ ∀ y ∈ Y, ∃ v : W, R.f v y = -y ∧ ∀ y' ∈ Y, ⟪y, y'⟫ = 0 → R.f v y' = y'

/-- signed permutations with the even sign changes -/
def CD (h : ℕ) : Prop := ∃ Y : Finset VV, Stab R Y ∧ Sgn Y ∧ (∀ y ∈ Y, ∀ y' ∈ Y, ⟪y, y'⟫ = 0 → ∃ v : W, R.f v y = -y ∧ R.f v y' = -y' ∧ ∀ z ∈ Y, ⟪y, z⟫ = 0 → ⟪y', z⟫ = 0 → R.f v z = z) ∧ Y.card = h + 2

/-- the radial case -/
def CE (h : ℕ) : Prop := ∃ Y : Finset VV, Stab R Y ∧ RS Y ∧ Y.card = Fintype.card B * h ∧ (∀ x, ∑ β ∈ Y, ⟪β, x⟫ ^ 2 = 2 * (h : ℝ) * ⟪x, x⟫) ∧ (∀ i, Real.sqrt 2 • av R i ∈ Y) ∧ (h : ℝ) * (10 - Fintype.card B) = 6 * Fintype.card B + 12

/-- all labels at most three -/
theorem laced (hirr : IsIrreducible M) (χ : Bicolouring cs) (hn : 6 ≤ Fintype.card B) (h3 : ∀ i j, M i j ≤ 3) : CA R ∨ CD R χ.order ∨ CE R χ.order := by
  haveI := Fintype.ofFinite W
  let v : B → VV := fun i => Real.sqrt 2 • av R i
  let Y : Finset VV := Finset.univ.image fun q : W × B => R.f q.1 (v q.2)
  have mY : ∀ y, y ∈ Y ↔ ∃ w i, R.f w (v i) = y := fun y => by simp [Y]
  have hint : ∀ i j, ∃ k : ℤ, 2 * ⟪av R i, av R j⟫ = k := fun i j => by
    rw [av_inner]
    have h0 := F16.Glue.coxeterMatrix_ne_zero cs i j
    have := h3 i j
    obtain h | h | h : M i j = 1 ∨ M i j = 2 ∨ M i j = 3 := by omega
    · exact ⟨2, by rw [h]; norm_num⟩
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨-1, by rw [h]; norm_num [Real.cos_pi_div_three]⟩
  have hvv : ∀ i j, ⟪v i, v j⟫ = 2 * ⟪av R i, av R j⟫ := fun i j => by
    simp only [v, inner_smul_left, inner_smul_right, conj_trivial]; rw [← mul_assoc, (Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2))]
  have hL := lat R v (fun i j => by
    obtain ⟨k, hk⟩ := hint i j
    refine ⟨k, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, ← hk]; simp only [v, inner_smul_right, smul_smul]; congr 1; ring) (fun i j => by rw [hvv]; exact hint i j)
  have hst : ∀ w, ∀ y ∈ Y, R.f w y ∈ Y := fun w y hy => by
    obtain ⟨u, i, rfl⟩ := (mY y).1 hy; exact (mY _).2 ⟨w * u, i, f_mul R _ _ _⟩
  have hrf : ∀ a ∈ Y, ∃ u : W, ∀ x, R.f u x = x - ⟪a, x⟫ • a := fun a ha => by
    obtain ⟨w, i, rfl⟩ := (mY a).1 ha
    refine ⟨w * cs.simple i * w⁻¹, fun x => ?_⟩
    rw [f_conj]; simp only [v, map_smul, inner_smul_left, smul_smul, conj_trivial]; congr 2
    linear_combination (-⟪R.f w (av R i), x⟫) * (Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2))
  have hvY : ∀ i, v i ∈ Y := fun i => (mY _).2 ⟨1, i, f_one R _⟩
  have S : RS Y := by
    refine ⟨fun a ha => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_, fun K hK => ?_, ?_⟩
    · obtain ⟨w, i, rfl⟩ := (mY a).1 ha
      rw [(R.f w).inner_map_map, hvv, av_self]; norm_num
    · obtain ⟨u, hu⟩ := hrf a ha; rw [← hu]; exact hst u b hb
    · obtain ⟨w, i, rfl⟩ := (mY a).1 ha; obtain ⟨u, j, rfl⟩ := (mY b).1 hb; exact hL w u i j
    · refine irr' R hirr K fun w => stab_of_simple R (Y := fun x => x ∈ K) (fun i x hx => ?_) w
      have e : R.f (cs.simple i) x = x - ⟪v i, x⟫ • v i := by
        rw [f_simple]; simp only [v, inner_smul_left, smul_smul, conj_trivial]; congr 2; linear_combination (-⟪av R i, x⟫) * (Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2))
      rw [e]
      rcases hK _ (hvY i) with h | h
      · exact K.sub_mem hx (K.smul_mem _ h)
      · rw [real_inner_comm, (Submodule.mem_orthogonal K _).1 h x hx, zero_smul, sub_zero]; exact hx
    · obtain ⟨i⟩ := hirr.1; exact ⟨_, hvY i⟩
  have hfr : Module.finrank ℝ VV = Fintype.card B := by simp
  have hcard : Y.card = Fintype.card B * χ.order := by
    have h1 := F26.coxnum cs ((F26.Glue.isIrreducible_iff_F16 M).2 hirr) ⟨χ.colour, χ.comm⟩
    have h6 : (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs).order = χ.order := rfl
    rw [h6] at h1
    rw [← h1, ← Set.ncard_coe_finset]
    have e : (Y : Set VV) = (fun u => Real.sqrt 2 • R.φ u) '' F26.roots cs := by
      ext y; rw [Finset.mem_coe, mY]; constructor
      · rintro ⟨w, i, rfl⟩
        exact ⟨_, ⟨w, i, rfl⟩, by show Real.sqrt 2 • R.φ _ = R.f w (Real.sqrt 2 • av R i); rw [map_smul, av, R.apply]; rfl⟩
      · rintro ⟨_, ⟨w, i, rfl⟩, rfl⟩
        exact ⟨w, i, by show R.f w (Real.sqrt 2 • av R i) = Real.sqrt 2 • R.φ _; rw [map_smul, av, R.apply]; rfl⟩
    rw [e, Set.ncard_image_of_injective _ fun x y h => R.φ.injective (smul_right_injective VV (by positivity : Real.sqrt 2 ≠ 0) h)]
  obtain ⟨c, hc⟩ := second S
  have hc2 : c = 2 * χ.order := by
    have h1 := second_card S hc
    rw [hfr, hcard] at h1
    have h2 : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card B ≠ 0)
    push_cast at h1
    exact mul_right_cancel₀ h2 (by linarith)
  have hroot : ∀ Z : Finset VV, (∀ i z, z ∈ Z → z - ⟪v i, z⟫ • v i ∈ Z) → ∀ w, ∀ z ∈ Z, R.f w z ∈ Z := fun Z hZ w => stab_of_simple R (Y := fun z => z ∈ Z) (fun i x hx => by
    have e : R.f (cs.simple i) x = x - ⟪v i, x⟫ • v i := by
      rw [f_simple]; simp only [v, inner_smul_left, smul_smul, conj_trivial]; congr 2; linear_combination (-⟪av R i, x⟫) * (Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2))
    rw [e]; exact hZ i x hx) w
  have hspan : ∀ Z : Finset VV, (∀ i, v i ∈ Submodule.span ℝ (Z : Set VV)) → (∀ w, ∀ z ∈ Z, R.f w z ∈ Z) → Submodule.span ℝ (Z : Set VV) = ⊤ := fun Z h1 h2 => by
    by_cases h0 : ∃ z ∈ Z, z ≠ 0
    · obtain ⟨z, hz, h0⟩ := h0; exact span_top R hirr h2 hz h0
    · push Not at h0
      obtain ⟨i⟩ := hirr.1
      have h3 : Submodule.span ℝ (Z : Set VV) = ⊥ := Submodule.span_eq_bot.2 h0
      have := h1 i; rw [h3, Submodule.mem_bot] at this
      exact absurd this (S.ne0 (hvY i))
  rcases dich S (by rw [hfr]; omega) with ⟨Z, c0, z1, z2, z3, z4⟩ | ⟨Z, z1, z2, z3, z4, z5⟩ | hk
  · left
    have hs : ∀ w, ∀ z ∈ Z, R.f w z ∈ Z := hroot Z fun i z hz => by
      obtain ⟨y, hy, y', hy', hne, e⟩ := z4 _ (hvY i)
      rw [e, inner_sub_left]
      by_cases e1 : z = y
      · rw [e1, z1 y hy, z2 y' hy' y hy hne.symm]
        have : y - (c0 + 1 - c0) • (y - y') = y' := by rw [add_sub_cancel_left, one_smul, sub_sub_cancel]
        rw [this]; exact hy'
      · by_cases e2 : z = y'
        · rw [e2, z1 y' hy', z2 y hy y' hy' hne]
          have : y' - (c0 - (c0 + 1)) • (y - y') = y := by module
          rw [this]; exact hy
        · rw [z2 y hy z hz (Ne.symm e1), z2 y' hy' z hz (Ne.symm e2), sub_self, zero_smul, sub_zero]; exact hz
    refine ⟨Z, c0, ⟨hs, hspan Z (fun i => ?_) hs⟩, z2⟩
    obtain ⟨y, hy, y', hy', -, e⟩ := z4 _ (hvY i)
    rw [e]; exact Submodule.sub_mem _ (Submodule.subset_span hy) (Submodule.subset_span hy')
  · right; left
    have hs : ∀ w, ∀ z ∈ Z, R.f w z ∈ Z := hroot Z fun i z hz => by
      obtain ⟨y, hy, y', hy', h0, e⟩ := z5 _ (hvY i)
      have h0' : ⟪y', y⟫ = 0 := by rw [real_inner_comm]; exact h0
      rw [e, inner_add_left]
      rcases z3 y hy z hz with rfl | rfl | h1
      · rw [z1 z hz, h0', add_zero, one_smul]; have : z - (z + y') = -y' := by abel
        rw [this]; exact z2 _ hy'
      · rw [inner_neg_right, inner_neg_right, z1 y hy, h0']; have : -y - (-1 + -0 : ℝ) • (y + y') = y' := by module
        rw [this]; exact hy'
      · rcases z3 y' hy' z hz with rfl | rfl | h2
        · rw [z1 z hz, h0, zero_add, one_smul]; have : z - (y + z) = -y := by abel
          rw [this]; exact z2 _ hy
        · rw [inner_neg_right, inner_neg_right, z1 y' hy', h0]; have : -y' - (-0 + -1 : ℝ) • (y + y') = y := by module
          rw [this]; exact hy
        · rw [h1, h2, add_zero, zero_smul, sub_zero]; exact hz
    have hsp := hspan Z (fun i => by
      obtain ⟨y, hy, y', hy', -, e⟩ := z5 _ (hvY i)
      rw [e]; exact Submodule.add_mem _ (Submodule.subset_span hy) (Submodule.subset_span hy')) hs
    refine ⟨Z, ⟨hs, hsp⟩, ⟨z1, z2, z3⟩, fun y hy y' hy' h0 => ?_, ?_⟩
    · obtain ⟨u1, h1⟩ := hrf _ (z4 y hy y' hy' h0)
      obtain ⟨u2, h2⟩ := hrf _ (z4 y hy (-y') (z2 _ hy') (by rw [inner_neg_right, h0, neg_zero]))
      have h0' : ⟪y', y⟫ = 0 := by rw [real_inner_comm]; exact h0
      refine ⟨u1 * u2, ?_, ?_, fun z hz h3 h4 => ?_⟩
      · rw [f_mul, h2, inner_add_left, inner_neg_left, z1 y hy, h0', h1]
        have : y - (1 + -0 : ℝ) • (y + -y') = y' := by module
        rw [this, inner_add_left, h0, z1 y' hy']; module
      · rw [f_mul, h2, inner_add_left, inner_neg_left, z1 y' hy', h0, h1]
        have : y' - (0 + -1 : ℝ) • (y + -y') = y := by module
        rw [this, inner_add_left, h0', z1 y hy]; module
      · rw [f_mul, h2, inner_add_left, inner_neg_left, h3, h4, h1]
        have : z - (0 + -0 : ℝ) • (y + -y') = z := by module
        rw [this, inner_add_left, h3, h4]; module
    · obtain ⟨i⟩ := hirr.1
      obtain ⟨y, hy, -⟩ := z5 _ (hvY i)
      have := coordD_card hc z1 z2 z3 z4 z5 hy
      rw [hc2] at this
      have : ((Z.card : ℕ) : ℝ) = ((χ.order + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  · right; right
    have h1 := radial S (by rw [hfr]; omega) hc hk
    rw [hfr, hc2] at h1
    refine ⟨Y, ⟨hst, hspan Y (fun i => Submodule.subset_span (hvY i)) hst⟩, S, hcard, fun x => by rw [hc x, hc2], hvY, by linarith⟩

/-- a label four -/
theorem four (hirr : IsIrreducible M) (hn : 6 ≤ Fintype.card B) {a b : B} (hab : 4 ≤ M a b) : CB R := by
  haveI := Fintype.ofFinite W
  have h4 : ∀ i j, M i j ≤ 4 := P53D.labels_le_four cs hirr (by omega)
  have hpos := F16.Glue.coxeterMatrix_ne_zero cs
  have ad : ∀ {i j : B}, i ≠ j → M i j ≠ 2 → (F25.coxeterGraph M).Adj i j := fun h h' => F25.Glue.coxeterGraph_adj_iff.mpr ⟨h, h'⟩
  have tv := F25.TVGraph.tvGraph cs ((F25.Glue.isIrreducible_iff_F16 M).2 hirr) (fun i j hij => by
    have := M.off_diagonal i j hij; have := h4 i j; have := hpos i j; omega) (F25.Forest.forestFacts _ (F25.Glue.coxeterGraph_isAcyclic cs))
  have nab : a ≠ b := by rintro rfl; rw [M.diagonal] at hab; omega
  have eab : M a b = 4 := le_antisymm (h4 a b) hab
  obtain ⟨u, v, huv, euv, leaf⟩ : ∃ u v, u ≠ v ∧ M u v = 4 ∧ ∀ j, j ≠ u → j ≠ v → M u j = 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨x, h1, h2, h3⟩ := hc a b nab eab
    obtain ⟨y, h5, h6, h7⟩ := hc b a nab.symm (by rw [M.symmetric]; exact eab)
    have := tv.2.2.1 a b x y (ad nab (by omega)) (by omega) (ad h1.symm h3) h2 (ad h5.symm h7) h6
    omega
  have lab : ∀ i j, i ≠ u → j ≠ u → M i j ≤ 3 := fun i j hi hj => by
    by_contra hc
    have h1 : i ≠ j := by rintro rfl; rw [M.diagonal] at hc; omega
    rcases tv.2.1 u v i j (ad huv (by omega)) (ad h1 (by omega)) (by omega) (by omega) with h | h
    · exact hi h.1.symm
    · exact hj h.1.symm
  let s : B → ℝ := fun i => if i = u then 1 else Real.sqrt 2
  let z : B → VV := fun i => s i • av R i
  have su : s u = 1 := ite_eq_left rfl
  have sn : ∀ i, i ≠ u → s i = Real.sqrt 2 := fun i hi => ite_eq_right hi
  have c4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have iu : ∀ j, j ≠ u → ∃ k : ℤ, Real.sqrt 2 * ⟪av R u, av R j⟫ = k := fun j hj => by
    by_cases hv : j = v
    · refine ⟨-1, ?_⟩
      rw [av_inner, hv, euv]; push_cast; rw [c4]; linear_combination (-1 / 2) * (Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2))
    · exact ⟨0, by rw [av_inner, leaf j hj hv]; norm_num⟩
  have hint : ∀ i j, i ≠ u → j ≠ u → ∃ k : ℤ, 2 * ⟪av R i, av R j⟫ = k := fun i j hi hj => by
    rw [av_inner]
    have h0 := hpos i j
    have := lab i j hi hj
    obtain h | h | h : M i j = 1 ∨ M i j = 2 ∨ M i j = 3 := by omega
    · exact ⟨2, by rw [h]; norm_num⟩
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨-1, by rw [h]; norm_num [Real.cos_pi_div_three]⟩
  have h2 : ∀ i j, ∃ k : ℤ, ⟪z i, z j⟫ = k := fun i j => by
    simp only [z, inner_smul_left, inner_smul_right, conj_trivial]
    by_cases hi : i = u <;> by_cases hj : j = u
    · rw [hi, hj, su, av_self]; exact ⟨1, by norm_num⟩
    · rw [hi, su, sn j hj, one_mul]; exact iu j hj
    · rw [hj, su, sn i hi, one_mul, real_inner_comm]; exact iu i hi
    · rw [sn i hi, sn j hj, ← mul_assoc, (Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2))]; exact hint i j hi hj
  have h1 : ∀ i j, ∃ k : ℤ, (2 * ⟪av R i, z j⟫) • av R i = k • z i := fun i j => by
    have key : ∀ k : ℤ, 2 * (s j * ⟪av R i, av R j⟫) = k * s i → (2 * ⟪av R i, z j⟫) • av R i = k • z i := fun k hk => by
      rw [← Int.cast_smul_eq_zsmul ℝ]; simp only [z, inner_smul_right, smul_smul]; rw [hk]
    by_cases hi : i = u <;> by_cases hj : j = u
    · exact ⟨2, key 2 (by rw [hi, hj, su, av_self]; norm_num)⟩
    · obtain ⟨k, hk⟩ := iu j hj
      exact ⟨2 * k, key _ (by rw [hi, su, sn j hj, hk]; push_cast; ring)⟩
    · obtain ⟨k, hk⟩ := iu i hi
      refine ⟨k, key _ ?_⟩
      rw [hj, su, sn i hi, ← hk, real_inner_comm]; linear_combination (-⟪av R u, av R i⟫) * (Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2))
    · obtain ⟨k, hk⟩ := hint i j hi hj
      exact ⟨k, key _ (by rw [sn i hi, sn j hj, ← hk]; ring)⟩
  have hL := lat R z h1 h2
  let Y : Finset VV := Finset.univ.image fun w : W => R.f w (av R u)
  have mY : ∀ y, y ∈ Y ↔ ∃ w, R.f w (av R u) = y := fun y => by simp [Y]
  have hst : ∀ w, ∀ y ∈ Y, R.f w y ∈ Y := fun w y hy => by
    obtain ⟨u', rfl⟩ := (mY y).1 hy; exact (mY _).2 ⟨w * u', f_mul R _ _ _⟩
  have huY : av R u ∈ Y := (mY _).2 ⟨1, f_one R _⟩
  have h11 : ∀ y ∈ Y, ⟪y, y⟫ = 1 := fun y hy => by obtain ⟨w, rfl⟩ := (mY y).1 hy; rw [(R.f w).inner_map_map, av_self]
  have hfl : ∀ y ∈ Y, ∃ v : W, ∀ x, R.f v x = x - (2 * ⟪y, x⟫) • y := fun y hy => by
    obtain ⟨w, rfl⟩ := (mY y).1 hy; exact ⟨_, f_conj R w u⟩
  have hneg : ∀ y ∈ Y, ∃ v : W, R.f v y = -y ∧ ∀ y' ∈ Y, ⟪y, y'⟫ = 0 → R.f v y' = y' := fun y hy => by
    obtain ⟨v, hv⟩ := hfl y hy
    exact ⟨v, by rw [hv, h11 y hy]; module, fun y' _ h => by rw [hv, h]; simp⟩
  refine ⟨Y, ⟨hst, span_top R hirr hst huY fun h => ?_⟩, ⟨h11, fun y hy => ?_, fun y hy y' hy' => ?_⟩, hneg⟩
  · have := av_self R u; rw [h, inner_zero_left] at this; norm_num at this
  · obtain ⟨v, hv, -⟩ := hneg y hy; rw [← hv]; exact hst v y hy
  · obtain ⟨w, rfl⟩ := (mY y).1 hy; obtain ⟨w', rfl⟩ := (mY y').1 hy'
    have zu : z u = av R u := by simp only [z]; rw [su, one_smul]
    obtain ⟨k, hk⟩ := hL w w' u u
    rw [zu] at hk
    set y := R.f w (av R u); set y' := R.f w' (av R u)
    have p1 : (0 : ℝ) ≤ ⟪y' - y, y' - y⟫ := real_inner_self_nonneg
    have p2 : (0 : ℝ) ≤ ⟪y' + y, y' + y⟫ := real_inner_self_nonneg
    have e1 : ⟪y' - y, y' - y⟫ = 2 - 2 * k := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y y', hk, h11 y hy, h11 y' hy']; ring
    have e2 : ⟪y' + y, y' + y⟫ = 2 + 2 * k := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm y y', hk, h11 y hy, h11 y' hy']; ring
    rw [e1] at p1; rw [e2] at p2
    have k1 : k ≤ 1 := by have : (k : ℝ) ≤ 1 := by linarith
                          exact_mod_cast this
    have k2 : -1 ≤ k := by have : (-1 : ℝ) ≤ k := by linarith
                           exact_mod_cast this
    obtain rfl | rfl | rfl : k = 1 ∨ k = -1 ∨ k = 0 := by omega
    · left; exact sub_eq_zero.1 (inner_self_eq_zero.1 (e1.trans (by norm_num)))
    · right; left; exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 (e2.trans (by norm_num)))
    · right; right; rw [hk]; norm_num

/-- **the cases of a finite irreducible Coxeter group of rank at least six** -/
theorem cases (hirr : IsIrreducible M) (χ : Bicolouring cs) (hn : 6 ≤ Fintype.card B) : CA R ∨ CB R ∨ CD R χ.order ∨ CE R χ.order := by
  by_cases h : ∀ i j, M i j ≤ 3
  · rcases laced R hirr χ hn h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · push Not at h
    obtain ⟨a, b, hab⟩ := h
    exact Or.inr (Or.inl (four R hirr hn hab))

end DegG

end
