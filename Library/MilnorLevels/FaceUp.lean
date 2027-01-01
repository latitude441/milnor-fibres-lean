/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restrict.Slack

@[expose] public section

/-!
# A face of a face is a face

HAND PROOF. Let `F` be the shape of a face of the polytope `w`: a linear injective map `φ` takes the points `(1, F_i)` to positive multiples of the points `(1, w_(e i))`. Let `Z` be a face of `F`, cut out by a linear form `g` that is `0` on `Z` and positive off `Z`.
Composed with a left inverse of `φ`, it is a linear form that has the value `c_i⁻¹ g(1, F_i)`, `c_i > 0`, at the vertex `e i`. So it is `≥ 0` on the vertices of the face and `0` exactly on `e(Z)`. A subset that a form cuts out of a face in this way is a face of the
polytope (`rel_face`).

FIDELITY. This is a support file; it states no printed result.
-/

open Module MvPolynomial

open Module MvPolynomial

namespace PT4.GConv

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G (Real coord Cls cl FaceAs)

open PT4Fin (Eh hom)

variable {V I : Type} [Finite V] {d r : ℕ} {v : V → Fin d → ℝ}

/-- a face of the shape is a face of the polytope -/
theorem face_up {F : I → Fin r → ℝ} {w : V → Fin d → ℝ} {e : I → V} (h : FaceAs F w e) {Z : Set I} (hZ : IsFace F Z) : IsFace w (e '' Z) := by
  obtain ⟨he, hK, φ, c, h1, h2⟩ := h
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective φ (LinearMap.ker_eq_bot.2 h1)
  obtain ⟨g, g0, g1⟩ := (isFace_vf F Z).1 hZ
  have v' : ∀ i, (g.comp ρ) (hom w (e i)) = (c i)⁻¹ * g (1, F i) := fun i => by
    have e1 : hom w (e i) = (c i)⁻¹ • φ (1, F i) := by rw [(h2 i).2, smul_smul, inv_mul_cancel₀ (h2 i).1.ne', one_smul]
    have e2 : ρ (φ (1, F i)) = (1, F i) := LinearMap.congr_fun hρ _
    show g (ρ (hom w (e i))) = _
    rw [e1, map_smul, e2, map_smul, smul_eq_mul]
  have n : ∀ i, 0 ≤ g (1, F i) := fun i => by by_cases h : i ∈ Z; exacts [(g0 i h).ge, (g1 i h).le]
  have := rel_face ((isFace_vf w _).1 hK) (g.comp ρ) (by rintro _ ⟨i, rfl⟩; rw [v']; exact mul_nonneg (inv_pos.2 (h2 i).1).le (n i))
  rw [isFace_vf]
  convert this using 1
  ext i
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, by rw [v']; exact mul_eq_zero_of_right _ (g0 i hi)⟩
  · rintro ⟨⟨i, rfl⟩, h⟩
    rw [v'] at h
    refine ⟨i, ?_, rfl⟩
    by_contra q
    exact (mul_pos (inv_pos.2 (h2 i).1) (g1 i q)).ne' h

end PT4.GConv
