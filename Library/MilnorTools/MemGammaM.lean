/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main

@[expose] public section

/-!
# Generalised cluster complexes: membership, and the case `m = 1`

HAND PROOF. `mem_gammaM`: a set of coloured roots is a face of the complex at level `m` exactly when it consists of labels and its elements are pairwise compatible; this is the definition.
Case `m = 1`. Each label has the colour `1` (`label_one`). The rotation at level 1 is the rotation of the almost positive roots, with the colour not changed (`rot_one`, by induction on the number of the steps). So coloured roots `(a, 1)` and `(b, 1)` are compatible exactly when `a` and `b` are (`compat_one`). So `f ↦ {(a, 1) : a ∈ f}` maps the faces
of the cluster complex onto the faces of the complex at level 1 (`gamma_one`).
The last three lemmas rewrite the action of `W`: `(ab) v = a (b v)`, the vector `λ_a` is the image of the vector `x_a` (`xv χ a`) under the product of the reflections of one colour, and so `w λ_a` is the image of `x_a` under `w` times this product.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXII2Aux

open F1 F16 FUSS PRINTBR HXPRINTBR

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder

section A

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_gammaM [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (f : Finset ((B →₀ ℝ) × ℕ)) :
    f ∈ gammaM χ m ↔ f ⊆ labelsM cs m ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatM χ m a b := by
  unfold gammaM
  simp only [Finset.mem_filter, Finset.mem_powerset]

theorem rot_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (n : ℕ) (a : B →₀ ℝ) : (rotM χ 1)^[n] (a, 1) = ((Rphi χ)^[n] a, 1) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    exact ite_eq_right fun h => lt_irrefl _ h.2

theorem compat_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) : CompatM χ 1 (a, 1) (b, 1) ↔ Compat χ a b := by
  unfold CompatM Compat
  simp only [rot_one, Prod.mk.injEq, and_true]

theorem label_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : (B →₀ ℝ) × ℕ) : a ∈ labelsM cs 1 ↔ a.1 ∈ aPos cs ∧ a.2 = 1 := by
  unfold labelsM
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, _⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by omega, by omega⟩, Or.inr h2⟩

open Classical in
theorem gamma_one [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : gammaM χ 1 = (gammaC χ).image (fun f => f.image fun a => (a, 1)) := by
  ext f
  rw [mem_gammaM, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' (a) (ha : a ∈ f) : a.1 ∈ aPos cs ∧ a = (a.1, 1) := by
      have := (label_one cs a).1 (h1 ha)
      exact ⟨this.1, Prod.ext rfl this.2⟩
    refine ⟨f.image Prod.fst, (CpfApi.mem_gammaC_iff χ _).2 ⟨fun b hb => ?_, fun b hb b' hb' hne => ?_⟩, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact (h1' a ha).1
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hb'
      have := h2 a ha a' ha' (fun h => hne (h ▸ rfl))
      rw [(h1' a ha).2, (h1' a' ha').2, compat_one] at this
      exact this
    · rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := f)]
      exact Finset.image_congr fun a ha => (h1' a ha).2.symm
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨h1, h2⟩ := (CpfApi.mem_gammaC_iff χ g).1 hg
    refine ⟨fun a ha => ?_, fun a ha b hb hne => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      exact (label_one cs _).2 ⟨h1 hc, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hb
      exact (compat_one χ c c').2 (h2 c hc c' hc' fun h => hne (h ▸ rfl))

theorem g_mul (cs : CoxeterSystem M W) (a b : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (a * b) v =
      CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs b v) := by
  rw [map_mul]; rfl

theorem lam_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    TWU.lamV χ a = CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a) :=
  LD1Aux.lam_eq_cw_xv cs χ a

theorem lam_pt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (a : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (TWU.lamV χ a) =
      CoxeterSystem.geometricRepresentation cs (w * χ.prod false) (xv χ a) := by
  rw [lam_eq, g_mul]

end A

end HXII2Aux
