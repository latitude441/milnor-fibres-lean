/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# The sine clock keeps the sign of a determinant

HAND PROOF. For a real matrix `G` and an integer matrix `E` of the same size, `wt φ E G` has the entries `φ(E i j) · G i j`. `orientM_of_nondegCos`:
if the determinant of the matrix with entries `cos(t (E i j - (h+2)/2)) · G i j` is not zero for all `t` in `[0, π/(h+2)]`, then the matrix with
entries `sin(π E i j/(h+2)) · G i j` has a determinant of the same sign as `G`.
The matrices form a continuous path. At `t = 0` all weights are `1`, so the matrix is `G`. At `t = π/(h+2)` the weight is `cos(π e/(h+2) - π/2) =
sin(π e/(h+2))` (`cos_path_end`). A continuous determinant without a zero on an interval has one sign there, by the intermediate value theorem
(`det_sign_eq_of_path`). `orG_of_go_nondegCos` adds the hypothesis that `G` and `R` have determinants of the same sign.

FIDELITY. This is a support file. It states no printed result of the paper. That the determinant does not vanish on the path (`NondegCos`) is a
hypothesis here.
-/

namespace HXT115

open Matrix

section Defs

/-- (weight convention `φ : ℤ → ℝ`).  THE WEIGHTED MATRIX `φ(E) ∘ G`: entry `(i, j)` is
`φ(E i j) * G i j` (`E` the elapsed times, `G` Theorem W's window coordinates; rows `C`, columns `C'`). -/
noncomputable def wt {ι : Type*} (φ : ℤ → ℝ) (E : ι → ι → ℤ) (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => φ (E i j) * G i j

noncomputable def sineClock (h : ℕ) (e : ℤ) : ℝ :=
  Real.sin (Real.pi * (e : ℝ) / ((h : ℝ) + 2))

/-- NONDEG(cos on `[0, π/(h+2)]`): along the cosine clock `t ↦ cos(t (E - (h+2)/2)) ∘ G`,
`0 ≤ t ≤ π/(h+2)`, the determinant never vanishes. -/
def NondegCos (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / ((h : ℝ) + 2)),
    (wt (fun e => Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2))) E G).det ≠ 0

def GO {n : ℕ} (G R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  SignType.sign G.det = SignType.sign R.det

end Defs

section Deform

/-- THE DEFORMATION LEMMA, MATRIX FORM: a continuous path of real matrices whose determinant does not vanish
on `[a, b]` has the same determinant sign at both ends (IVT). -/
theorem det_sign_eq_of_path {n : ℕ} (N : ℝ → Matrix (Fin n) (Fin n) ℝ) (hN : Continuous N) {a b : ℝ}
    (hab : a ≤ b) (hnd : ∀ s ∈ Set.Icc a b, (N s).det ≠ 0) :
    SignType.sign (N a).det = SignType.sign (N b).det := by
  have hf := hN.matrix_det
  have ha := hnd a ⟨le_rfl, hab⟩
  have hb := hnd b ⟨hab, le_rfl⟩
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · rw [sign_neg ha, sign_neg hb]
  · obtain ⟨s, hs, hz⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb.le⟩
    exact (hnd s hs hz).elim
  · obtain ⟨s, hs, hz⟩ := intermediate_value_Icc' hab hf.continuousOn ⟨hb.le, ha.le⟩
    exact (hnd s hs hz).elim
  · rw [sign_pos ha, sign_pos hb]

/-- THE DEFORMATION LEMMA, WEIGHTS FORM: a continuous path of weights `φ_s` (`a ≤ s ≤ b`) from `1` to the sine clock
along which every `det(φ_s(E) ∘ G)` is nonzero gives (M): `sign det(σ(E) ∘ G) = sign det G`. -/
theorem deform_weights (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (φ : ℝ → ℤ → ℝ) (hφ : ∀ i j, Continuous fun s => φ s (E i j)) {a b : ℝ} (hab : a ≤ b)
    (h1 : ∀ i j, φ a (E i j) = 1) (hσ : ∀ i j, φ b (E i j) = sineClock h (E i j))
    (hnd : ∀ s ∈ Set.Icc a b, (wt (φ s) E G).det ≠ 0) :
    SignType.sign (wt (sineClock h) E G).det = SignType.sign G.det := by
  have hN : Continuous (fun s => wt (φ s) E G) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (hφ i j).mul continuous_const
  have hstart : wt (φ a) E G = G := by
    ext i j
    simp only [wt, Matrix.of_apply, h1, one_mul]
  have hend : wt (φ b) E G = wt (sineClock h) E G := by
    ext i j
    simp only [wt, Matrix.of_apply, hσ]
  have he := det_sign_eq_of_path (fun s => wt (φ s) E G) hN hab hnd
  rw [hstart, hend] at he
  exact he.symm

end Deform

section Reductions

/-- THE END OF THE COSINE PATH: `cos(π/(h+2) · (e - (h+2)/2)) = sin(π e/(h+2))`. -/
theorem cos_path_end (h : ℕ) (e : ℤ) :
    Real.cos (Real.pi / ((h : ℝ) + 2) * ((e : ℝ) - ((h : ℝ) + 2) / 2)) = sineClock h e := by
  have hh : (h : ℝ) + 2 ≠ 0 := by positivity
  have he : Real.pi / ((h : ℝ)+2) * ((e : ℝ)-((h : ℝ)+2)/2) =
      Real.pi * e / ((h : ℝ)+2) - Real.pi/2 := by field_simp
  rw [he, Real.cos_sub_pi_div_two]
  rfl

/-- THE COSINE CLOCK GIVES (M): NONDEG(cos on `[0, π/(h+2)]`) implies `sign det(σ(E) ∘ G) = sign det G`. -/
theorem orientM_of_nondegCos (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hND : NondegCos h E G) :
    SignType.sign (wt (sineClock h) E G).det = SignType.sign G.det := by
  apply deform_weights h E G (fun t e => Real.cos (t * ((e : ℝ)-((h : ℝ)+2)/2)))
    (fun i j => Real.continuous_cos.comp (continuous_id.mul continuous_const))
    (a := 0) (b := Real.pi / ((h : ℝ)+2)) (by positivity)
  · intro i j
    simp only [zero_mul, Real.cos_zero]
  · intro i j
    exact cos_path_end h (E i j)
  · exact hND

theorem orG_of_go_nondegCos (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G R : Matrix (Fin n) (Fin n) ℝ)
    (hGO : GO G R) (hND : NondegCos h E G) :
    SignType.sign (wt (sineClock h) E G).det = SignType.sign R.det := by
  exact (orientM_of_nondegCos h E G hND).trans hGO

end Reductions

end HXT115
