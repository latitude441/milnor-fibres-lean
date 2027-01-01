/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.MilnorTools.UniqueClusterOfCardEq
public import Library.ParkingComplex.Step73.RootApi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Two maximal cones at a wall, the elements that fix the wall, and the change of orientation

HAND PROOF. Let `D`, `D'` be two clusters with `n` members that have a common subset `E` with `n - 1` members. Let `λ_a` be the vector of the fan for `a`.
(1) `clusterSpans`: the vectors `λ_a`, `a ∈ D`, are a basis, because they are independent and there are `n` of them. `singletonComplement`: `D` has exactly one member `x` that is not in `E`.
(2) `wallPairingNeZero`: if a root `r` is orthogonal to all `λ_a`, `a ∈ E`, then `(r, λ_x) ≠ 0`; if not, `r` is orthogonal to a basis, so `r = 0`.
(3) `adjacentClusters`: the sign rule for the walls of the fan gives a root `r` orthogonal to the `λ_a`, `a ∈ E`, and exactly one cluster on each side of the wall. So `D` and `D'` are the only clusters with `n` members that contain `E`, and `(r, λ_x)`, `(r, λ_x')` have opposite signs.
(4) `ridgeFixers`: an element `g` of `W` that fixes all `λ_a`, `a ∈ E`, maps `r` to a multiple of `r`. It keeps the form, so the factor is `1` or `-1`. In the first case `g = 1`, and in the second `g` is the reflection in `r`.
(5) `determinantOpposite`: replace the column `λ_x` of the matrix of `D` by `λ_x'`. The determinant is multiplied with the coordinate of `λ_x'` at `λ_x`. This coordinate is `(r, λ_x')/(r, λ_x) < 0`, so the two determinants have opposite signs.
`unitProof_P6RDG` puts (3), (4) and (5) together.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P6RDG

open F16

open Classical in
/-- The four facets around a parking ridge, and the opposite orientations induced across the wall. -/
def RDG412 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (D D' : Finset (B →₀ ℝ)),
      D ∈ gammaC χ → D.card = Fintype.card B → D' ∈ gammaC χ → D'.card = Fintype.card B →
      (D ∩ D').card + 1 = Fintype.card B →
      (∃ s : W, s ≠ 1 ∧ (∀ a ∈ D ∩ D', CoxeterSystem.geometricRepresentation cs s (TWU.lamV χ a) = TWU.lamV χ a) ∧
        ∀ (z w : W) (C : Finset (B →₀ ℝ)),
          (C ∈ gammaC χ ∧ C.card = Fintype.card B ∧ D ∩ D' ⊆ C ∧
            ∀ a ∈ D ∩ D', CoxeterSystem.geometricRepresentation cs w (TWU.lamV χ a) =
              CoxeterSystem.geometricRepresentation cs z (TWU.lamV χ a)) ↔
          ((C = D ∨ C = D') ∧ (w = z ∨ w = z * s))) ∧
      ∀ (i0 : B) (τ : B → (B →₀ ℝ)), Function.Injective τ → τ i0 ∈ D \ D' → (∀ i, i ≠ i0 → τ i ∈ D ∩ D') →
        ∀ x' ∈ D' \ D,
          Matrix.det (Matrix.of fun (i k : B) => TWU.lamV χ (τ k) i) *
            Matrix.det (Matrix.of fun (i k : B) => TWU.lamV χ (Function.update τ i0 x' k) i) < 0

def UNIT_P6RDG : Prop := RDG412

end P6RDG

namespace HXP6RDGAux

open Classical F16 P1OD3

open scoped BigOperators

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)

local notation "L" => TWU.lamV χ

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

omit [DecidableEq B] in
private theorem clusterSpans {C : Finset V} (hC : C ∈ gammaC χ)
    (hcard : C.card = Fintype.card B) :
    Submodule.span ℝ (Set.range fun a : C => L a.val) = ⊤ := by
  have hi : LinearIndependent ℝ (fun a : C => L a.val) := by
    simpa [yM] using HXP1L34Aux.face_independent χ hC
  apply hi.span_eq_top_of_card_eq_finrank'
  rw [Fintype.card_coe, Module.finrank_finsupp_self, hcard]

omit [Fintype B] in
private theorem singletonComplement {E C : Finset V} (hEC : E ⊆ C)
    (hcard : E.card + 1 = C.card) : ∃ x, C \ E = {x} := by
  apply Finset.card_eq_one.mp
  rw [Finset.card_sdiff_of_subset hEC]
  omega

private theorem wallPairingNeZero {E C : Finset V} {x r : V}
    (hC : C ∈ gammaC χ) (hcard : C.card = Fintype.card B)
    (hother : ∀ a ∈ C, a ≠ x → a ∈ E) (hr : r ∈ roots cs)
    (hperp : ∀ a ∈ E, G r (L a) = 0) : G r (L x) ≠ 0 := by
  intro hx
  have hzero : G r = 0 := by
    apply LinearMap.ext_on_range (clusterSpans χ hC hcard)
    intro a
    change G r (L a.val) = 0
    by_cases ha : a.val = x
    · rwa [ha]
    · exact hperp _ (hother _ a.property ha)
  have h := DFunLike.congr_fun hzero r
  rw [F73.RootApi.form_root_self cs hr, LinearMap.zero_apply] at h
  exact one_ne_zero h

/-- A ridge has one cluster on each side and a common positive wall root. -/
private theorem adjacentClusters {D D' : Finset V}
    (hD : D ∈ gammaC χ) (hDc : D.card = Fintype.card B)
    (hD' : D' ∈ gammaC χ) (hD'c : D'.card = Fintype.card B)
    (hcard : (D ∩ D').card + 1 = Fintype.card B) :
    (∀ C ∈ gammaC χ, C.card = Fintype.card B → D ∩ D' ⊆ C → C = D ∨ C = D') ∧
    ∃ r ∈ roots cs, (∀ a ∈ D ∩ D', G r (L a) = 0) ∧
      ∀ x ∈ D \ D', ∀ x' ∈ D' \ D,
        (0 < G r (L x) ∧ G r (L x') < 0) ∨ (G r (L x) < 0 ∧ 0 < G r (L x')) := by
  let E := D ∩ D'
  let y := yM χ false
  let sign := wallSign cs y
  let wall := wallR cs y
  let onSide (C : Finset V) (ε : ℤ) :=
    (C ∈ gammaC χ ∧ C.card = Fintype.card B) ∧ E ⊆ C ∧
      ∀ a ∈ C, a ∉ E → sign C a = ε
  have hED : E ⊆ D := Finset.inter_subset_left
  have hED' : E ⊆ D' := Finset.inter_subset_right
  have hE := (F16.gammaC_isComplex cs χ).2 D hD E hED
  have hne : D ≠ D' := by
    intro h
    subst D'
    rw [Finset.inter_self] at hcard
    omega
  have sole {C : Finset V} {x : V} (h : C \ E = {x}) {a : V}
      (ha : a ∈ C) (hne : a ∉ E) : a = x := by
    have hm := Finset.mem_sdiff.mpr ⟨ha, hne⟩
    rw [h, Finset.mem_singleton] at hm
    exact hm
  have other {C : Finset V} {x : V} (h : C \ E = {x}) {a : V}
      (ha : a ∈ C) (hne : a ≠ x) : a ∈ E := by
    by_contra hout
    exact hne (sole h ha hout)
  have side {C : Finset V} (hC : C ∈ gammaC χ) (hCc : C.card = Fintype.card B)
      (hEC : E ⊆ C) {x : V} (hx : C \ E = {x}) : onSide C (sign C x) := by
    refine ⟨⟨hC, hCc⟩, hEC, ?_⟩
    intro a ha hout
    rw [sole hx ha hout]
  have signCases (C : Finset V) (x : V) : sign C x = 1 ∨ sign C x = -1 := by
    change (if 0 < G (wall C x) (y x) then (1 : ℤ) else -1) = 1 ∨
      (if 0 < G (wall C x) (y x) then (1 : ℤ) else -1) = -1
    split <;> simp
  have twoSides (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :=
    P1L34.unitProof_P1L34 B W M cs χ E hE ε hε
  have unique {C C' : Finset V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
      (hC : onSide C ε) (hC' : onSide C' ε) : C = C' := by
    obtain ⟨A, _, hu⟩ := (twoSides ε hε).1
    exact (hu C hC).trans (hu C' hC').symm
  obtain ⟨x, hx⟩ := singletonComplement hED (hcard.trans hDc.symm)
  obtain ⟨x', hx'⟩ := singletonComplement hED' (hcard.trans hD'c.symm)
  have hs := side hD hDc hED hx
  have hs' := side hD' hD'c hED' hx'
  have hsign_ne : sign D x ≠ sign D' x' := by
    intro he
    apply hne
    exact unique (signCases D x) hs (he.symm ▸ hs')
  have walls {C : Finset V} {t : V} (ht : C \ E = {t}) (hC : onSide C (sign C t)) :
      ({wall C t} : Set V) = PiY cs y E := by
    have hw := (twoSides _ (signCases C t)).2 C hC.1 hC.2.1 hC.2.2
    change (↑((C \ E).image (wall C)) : Set V) = PiY cs y E at hw
    rwa [ht, Finset.image_singleton, Finset.coe_singleton] at hw
  let r := wall D x
  have hrPi : r ∈ PiY cs y E := by
    rw [← walls hx hs]
    exact Set.mem_singleton _
  have hrPhi : r ∈ PhiY cs y E := hrPi.1
  have hr : r ∈ roots cs := hrPhi.1.1
  have hperp : ∀ a ∈ E, G r (L a) = 0 := by
    simpa [y, yM] using hrPhi.2
  have hrEq : r = wall D' x' := by
    rw [← walls hx' hs'] at hrPi
    exact Set.mem_singleton_iff.mp hrPi
  have hxne := wallPairingNeZero χ hD hDc (fun a ha hn => other hx ha hn) hr hperp
  have hx'ne := wallPairingNeZero χ hD' hD'c (fun a ha hn => other hx' ha hn) hr hperp
  have hsign :
      (if 0 < G r (L x) then (1 : ℤ) else -1) ≠
        (if 0 < G r (L x') then (1 : ℤ) else -1) := by
    change (if 0 < G r (y x) then (1 : ℤ) else -1) ≠
      (if 0 < G (wall D' x') (y x') then (1 : ℤ) else -1) at hsign_ne
    rw [← hrEq] at hsign_ne
    simpa [y, yM] using hsign_ne
  refine ⟨?_, r, hr, hperp, ?_⟩
  · intro C hC hCc hEC
    obtain ⟨t, ht⟩ := singletonComplement hEC (hcard.trans hCc.symm)
    have hCt := side hC hCc hEC ht
    by_cases he : sign C t = sign D x
    · exact Or.inl (unique (signCases C t) hCt (he.symm ▸ hs))
    · have he' : sign C t = sign D' x' := by
        rcases signCases C t with ht | ht <;> rcases signCases D x with hd | hd <;>
          rcases signCases D' x' with hd' | hd' <;>
          first
          | exact ht.trans hd'.symm
          | exact (he (ht.trans hd.symm)).elim
          | exact (hsign_ne (hd.trans hd'.symm)).elim
      exact Or.inr (unique (signCases C t) hCt (he'.symm ▸ hs'))
  · intro a ha a' ha'
    obtain ⟨haD, haD'⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨ha'D', ha'D⟩ := Finset.mem_sdiff.mp ha'
    have he := sole hx haD (fun h => haD' (Finset.mem_inter.mp h).2)
    have he' := sole hx' ha'D' (fun h => ha'D (Finset.mem_inter.mp h).1)
    rw [he, he']
    by_cases hpos : 0 < G r (L x)
    · have hnpos : ¬ 0 < G r (L x') := by
        intro hp
        exact hsign (by simp [hpos, hp])
      exact Or.inl ⟨hpos, lt_of_le_of_ne (le_of_not_gt hnpos) hx'ne⟩
    · have hpos' : 0 < G r (L x') := by
        by_contra hn
        exact hsign (by simp [hpos, hn])
      exact Or.inr ⟨lt_of_le_of_ne (le_of_not_gt hpos) hxne, hpos'⟩

/-- The ridge normal spans the perpendicular line, so a fixer acts on it by a sign. -/
private theorem ridgeFixers {E C : Finset V} {x r : V}
    (hC : C ∈ gammaC χ) (hcard : C.card = Fintype.card B)
    (hother : ∀ a ∈ C, a ≠ x → a ∈ E)
    (hr : r ∈ roots cs) (hperp : ∀ a ∈ E, G r (L a) = 0) :
    ∃ s : W, s ≠ 1 ∧ (∀ a ∈ E, ρ s (L a) = L a) ∧
      ∀ g : W, (∀ a ∈ E, ρ g (L a) = L a) ↔ g = 1 ∨ g = s := by
  have hspan := clusterSpans χ hC hcard
  have hx := wallPairingNeZero χ hC hcard hother hr hperp
  have hr2 := F73.RootApi.form_root_self cs hr
  let s := F16.rootRefl cs r
  have hsE (a) (ha : a ∈ E) : ρ s (L a) = L a :=
    (F73.RootApi.rootRefl_fix_iff cs hr _).2 (hperp a ha)
  have hsr : ρ s r = -r := F73.RootApi.rootRefl_self cs hr
  have hsne : s ≠ 1 := by
    intro hs
    rw [hs, F16.Glue.geometricRepresentation_one_apply] at hsr
    have h := congrArg (G r) hsr
    rw [map_neg, hr2] at h
    norm_num at h
  have normal {v : V} (hv : ∀ a ∈ E, G v (L a) = 0) : ∃ c : ℝ, v = c • r := by
    let c := G v (L x) / G r (L x)
    refine ⟨c, ?_⟩
    have hform : G v = c • G r := by
      apply LinearMap.ext_on_range hspan
      intro a
      change G v (L a.val) = c * G r (L a.val)
      by_cases ha : a.val = x
      · rw [ha]
        exact (div_mul_cancel₀ _ hx).symm
      · have he := hother _ a.property ha
        rw [hv _ he, hperp _ he, mul_zero]
    by_contra hne
    have hzeroForm : G (v - c • r) = 0 := by
      rw [map_sub, map_smul, ← hform, sub_self]
    have hzero : G (v - c • r) (v - c • r) = 0 := by
      rw [hzeroForm, LinearMap.zero_apply]
    exact (ne_of_gt (F16.Glue.geometricForm_pos cs _ (sub_ne_zero.mpr hne))) hzero
  have preserved := F16.Glue.geometricForm_geometricRepresentation cs
  have applyMul := F16.Glue.geometricRepresentation_mul_apply cs
  have oneApply := F16.Glue.geometricRepresentation_one_apply cs
  have invApply := F16.Glue.geometricRepresentation_inv_apply_apply cs
  have eqOne {g : W} (hg : ∀ a ∈ E, ρ g (L a) = L a) (hgr : ρ g r = r) : g = 1 := by
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro v
    rw [oneApply]
    obtain ⟨c, hc⟩ := normal (v := ρ g v - v) (by
      intro a ha
      have h := preserved g v (L a)
      rw [hg a ha] at h
      rw [LinearMap.BilinForm.sub_left, h, sub_self])
    have h := preserved g v r
    rw [hgr] at h
    have hc0 : c = 0 := by
      have hz : G (ρ g v - v) r = 0 := by
        rw [LinearMap.BilinForm.sub_left, h, sub_self]
      rwa [hc, LinearMap.BilinForm.smul_left, hr2, mul_one] at hz
    exact sub_eq_zero.mp (by simpa [hc0] using hc)
  refine ⟨s, hsne, hsE, fun g => ⟨?_, ?_⟩⟩
  · intro hg
    obtain ⟨c, hc⟩ := normal (v := ρ g r) (by
      intro a ha
      have h := preserved g r (L a)
      rwa [hg a ha, hperp a ha] at h)
    have hq := preserved g r r
    rw [hc, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hr2, mul_one] at hq
    have hz : (c - 1) * (c + 1) = 0 := by nlinarith [hq]
    rcases mul_eq_zero.mp hz with h | h
    · left
      apply eqOne hg
      simpa [sub_eq_zero.mp h] using hc
    · right
      have hcneg : c = -1 := by linarith
      have hgr : ρ g r = -r := by simpa [hcneg] using hc
      have hsg : s⁻¹ * g = 1 := eqOne (by
        intro a ha
        rw [applyMul, hg a ha]
        exact (congrArg (ρ s⁻¹) (hsE a ha).symm).trans (invApply s _))
        (by rw [applyMul, hgr, ← hsr, invApply])
      calc
        g = s * (s⁻¹ * g) := by simp
        _ = s := by rw [hsg, mul_one]
  · rintro (rfl | rfl) a ha
    · exact oneApply _
    · exact hsE a ha

/-- The determinant with a replaced column scales by that column's coordinate in the old basis. -/
private theorem determinantOpposite {D E : Finset V} {r : V}
    (hD : D ∈ gammaC χ) (hED : E ⊆ D) (hperp : ∀ a ∈ E, G r (L a) = 0)
    (i0 : B) (τ : B → V) (hinj : Function.Injective τ)
    (hτ : τ i0 ∈ D) (hrest : ∀ i, i ≠ i0 → τ i ∈ E) (x' : V)
    (hside : (0 < G r (L (τ i0)) ∧ G r (L x') < 0) ∨
      (G r (L (τ i0)) < 0 ∧ 0 < G r (L x'))) :
    Matrix.det (Matrix.of fun (i k : B) => L (τ k) i) *
      Matrix.det (Matrix.of fun (i k : B) => L (Function.update τ i0 x' k) i) < 0 := by
  let v : B → V := fun i => L (τ i)
  have hmem (i : B) : τ i ∈ D := by
    by_cases hi : i = i0
    · rwa [hi]
    · exact hED (hrest i hi)
  have hiD : LinearIndependent ℝ (fun a : D => L a.val) := by
    simpa [yM] using HXP1L34Aux.face_independent χ hD
  have hi : LinearIndependent ℝ v :=
    hiD.comp (fun i => ⟨τ i, hmem i⟩) (fun _ _ hij => hinj (congrArg Subtype.val hij))
  have hspan := hi.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_finsupp_self])
  have hmem' : L x' ∈ Submodule.span ℝ (Set.range v) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem'
  have hp : G r (L x') = c i0 * G r (v i0) := by
    rw [← hc, map_sum]
    simp only [LinearMap.BilinForm.smul_right]
    exact Finset.sum_eq_single i0
      (fun i _ hi => by simp [v, hperp _ (hrest i hi)])
      (fun hn => (hn (Finset.mem_univ i0)).elim)
  have hcneg : c i0 < 0 := by
    by_contra! hn
    rcases hside with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · change 0 < G r (v i0) at hpos
      rw [hp] at hneg
      exact (not_lt_of_ge (mul_nonneg hn hpos.le)) hneg
    · change G r (v i0) < 0 at hneg
      rw [hp] at hpos
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hn hneg.le)) hpos
  let A : Matrix B B ℝ := Matrix.of fun i k => v k i
  have hcols : LinearIndependent ℝ A.col := by
    let e := Finsupp.linearEquivFunOnFinite ℝ ℝ B
    change LinearIndependent ℝ (e.toLinearMap ∘ v)
    exact hi.map' e.toLinearMap (LinearMap.ker_eq_bot_of_injective e.injective)
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_col_iff_isUnit.mp hcols))
  have hupdate : (Matrix.of fun (i k : B) => L (Function.update τ i0 x' k) i) =
      A.updateCol i0 (fun j => ∑ i, c i • A j i) := by
    apply Matrix.ext
    intro i k
    by_cases hk : k = i0
    · subst k
      rw [Matrix.updateCol_self]
      have h := congrArg (Finsupp.lapply i : V →ₗ[ℝ] ℝ) hc
      simp only [map_sum, map_smul] at h
      change (∑ k, c k • v k i) = L x' i at h
      simpa only [Matrix.of_apply, Function.update_self, A] using h.symm
    · rw [Matrix.updateCol_ne hk]
      simp only [Matrix.of_apply, Function.update_of_ne hk, A, v]
  change A.det * _ < 0
  rw [hupdate, Matrix.det_updateCol_sum]
  change A.det * (c i0 * A.det) < 0
  calc
    A.det * (c i0 * A.det) = c i0 * A.det ^ 2 := by ring
    _ < 0 := mul_neg_of_neg_of_pos hcneg (sq_pos_of_ne_zero hdet)

end HXP6RDGAux

theorem P6RDG.unitProof_P6RDG : P6RDG.UNIT_P6RDG := by
  classical
  intro B W _ _ M _ _ cs _ _ χ D D' hD hDc hD' hD'c hcard
  obtain ⟨clusters, r, hr, hperp, sides⟩ :=
    HXP6RDGAux.adjacentClusters χ hD hDc hD' hD'c hcard
  obtain ⟨x, hx⟩ := HXP6RDGAux.singletonComplement
    (E := D ∩ D') Finset.inter_subset_left (hcard.trans hDc.symm)
  have hother (a) (ha : a ∈ D) (hax : a ≠ x) : a ∈ D ∩ D' := by
    by_contra hn
    have hm := Finset.mem_sdiff.mpr ⟨ha, hn⟩
    rw [hx, Finset.mem_singleton] at hm
    exact hax hm
  obtain ⟨s, hs, hsE, fixers⟩ := HXP6RDGAux.ridgeFixers χ hD hDc hother hr hperp
  constructor
  · refine ⟨s, hs, hsE, ?_⟩
    intro z w C
    have hcancel : z * (z⁻¹ * w) = w := by simp
    constructor
    · rintro ⟨hC, hCc, hEC, hfix⟩
      refine ⟨clusters C hC hCc hEC, ?_⟩
      have hg := (fixers (z⁻¹ * w)).mp (by
        intro a ha
        rw [F16.Glue.geometricRepresentation_mul_apply, hfix a ha,
          F16.Glue.geometricRepresentation_inv_apply_apply])
      rcases hg with h | h
      · exact Or.inl (by rw [← hcancel, h, mul_one])
      · exact Or.inr (by rw [← hcancel, h])
    · rintro ⟨hC, hw⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hC with rfl | rfl
        · exact hD
        · exact hD'
      · rcases hC with rfl | rfl
        · exact hDc
        · exact hD'c
      · rcases hC with rfl | rfl
        · exact Finset.inter_subset_left
        · exact Finset.inter_subset_right
      · intro a ha
        rcases hw with rfl | rfl
        · rfl
        · rw [F16.Glue.geometricRepresentation_mul_apply, hsE a ha]
  · intro i0 τ hinj hi0 hrest x' hx'
    exact HXP6RDGAux.determinantOpposite χ hD Finset.inter_subset_left hperp i0 τ hinj
      (Finset.mem_sdiff.mp hi0).1 hrest x' (sides _ hi0 _ hx')
