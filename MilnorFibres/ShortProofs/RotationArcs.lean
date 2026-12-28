/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorLevels.FanLevelOne
import Library.MilnorTools.FctFaBridge

/-!
# The pairs (A, A) and the rotation arcs in the doubled fan, for every level m ≥ 1

SOURCE. Section 4.1 of the paper on parking complexes and Milnor fibres (the text after (4.2)), and the fact (F1) of Appendix A. Here the pairs `(A, A)` are proved to span cones for every `m ≥ 1`, so the formula also holds at the level one.

HAND PROOF.
1. The complete fan with the vectors `ρ_1(v), ρ_2(v)`, in which the cones of each copy are the faces of `Δ`, is unique (the library theorem `FANONE.unitProof_FANONE`). The complex of the linked pairs `(A, A')` of facets of `Δ`
is such a fan for every `m ≥ 1` (`FUSSLEVONE.fan_all`). So it is the fan.
2. Two vertices `[x_i; u l_{x_i}]`, `[x_j; u l_{x_j}]` of one facet have places `x_i`, `x_j` with times in one window of length `mh+2` and `⟨d_{x_i}, l_{x_j}⟩ = 0` if the time of `x_i` is not larger. If the time of `x_i` is not
larger, they are linked by definition. If it is larger, shift the place `x_j` by one window; the product stays `0`. This is `FUSSFAN.LK_self`. So `(A, A)` is a linked pair for each facet `A`, and a face `s` is in a facet.
3. `sin(α-β) + sin β cos α = sin α cos β` gives the formula for `e^{iβ} x`. Both coefficients are at least `0` for `0 ≤ β ≤ α`, the first is positive for `β < α` and the second for `β > 0`. As `ζ ρ_1(v) = ρ_2(v)`, the point
`e^{iβ} x` is in the cone of the pair `(s, s)` with these coordinates, and the first part is the first summand.

FIDELITY STATEMENT.
`V_ℂ` is the real space of the pairs `(x, y) = x + iy`; `ray χ m false v` is `ρ_1(v)` and `ray χ m true v` is `ρ_2(v)`; `rotL β` is the multiplication by `e^{iβ}`; `cpfL cs χ m` is `Δ`; `FANONE.IsFan cs χ m Φ` says that `Φ` is
the complete simplicial fan on these vectors in which each copy has the faces of `Δ` as its cones; `D = m h + 2` and `h = χ.order`.
`xi_fan`: the sets `ρ_1(A) ∪ ρ_2(B)` for the linked pairs `(A, B)`, with all their subsets, span the cones of this fan; it does not state that these cones are the maximal ones, nor the three formulas of (F1). `self_cone`: for every face `s` of `Δ` the vectors `ρ_1(v), ρ_2(v)`, `v ∈ s`, span a cone of the fan. `arc`: the formula, the signs of the coefficients, the coordinates in the cone `(s, s)`, and the value of the first part.
`r` is any map that deletes on each cone the coordinates of the second copy. Every `m ≥ 1` and every finite irreducible `W`. No cited hypothesis.
Reader verdicts, against the last paragraph of Remark 9.3 (a retraction at level one):
- `self_cone`: STRONGER; each face and every m >= 1.
- `arc`: WEAKER; it has beta >= 0 only. The displayed formula for negative beta is `first_part` in the module EmbeddedRetract.
The statements and their definitions were read first, without the proof, and then compared with the printed text, by a separate AI reader. The entry of Remark 9.3 in CORRESPONDENCE.md has the printed text and the full lines.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.RotationArcs
open F1 F16 F18 F74 FUSSRED
open FUSSRAY (ray)
open FUSS (FussVtx)
open P1OF (cpfL)
open ROTCM (rotL)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

include hM hm in
/-- each face of the complex is in a facet that is linked with itself -/
theorem self_pr {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) {s : Finset (FussVtx B)} (hs : s ∈ cpfL cs χ m) : ∃ A, s ⊆ A ∧ FUSSFAN.Pr cs χ m vt A A := by
  obtain ⟨A, hA, hsA, hc⟩ := hV.pure s hs
  refine ⟨A, hsA, ⟨hA, hc⟩, ⟨hA, hc⟩, ?_⟩
  obtain ⟨x, u, hx, rfl⟩ := (hV.full A).1 ⟨hA, hc⟩
  intro v hv v' hv'
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv'
  exact FUSSFAN.LK_self cs χ hM hV hx u i j

include hM hm in
/-- the complex of the linked pairs is the fan -/
theorem xi_fan {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) : FANONE.IsFan cs χ m (FUSSFAN.Xi cs χ m vt) := by
  classical
  refine ⟨FUSSLEVONE.fan_all hM χ hm hV, fun b s => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨A, A', hP, hc⟩ := (FUSSFAN.mem_Xi cs χ).1 h
    have hcx := (FUSSRAY.cpf_cx (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm)
    cases b
    · refine hcx.2 A hP.1.1 s fun v hv => ?_
      rcases FUSSFAN.mem_cc.1 (hc (Finset.mem_image_of_mem (Cop.mk false) hv)) with h | h
      · exact h.2
      · exact absurd h.1 (by simp)
    · refine hcx.2 A' hP.2.1.1 s fun v hv => ?_
      rcases FUSSFAN.mem_cc.1 (hc (Finset.mem_image_of_mem (Cop.mk true) hv)) with h | h
      · exact absurd h.1 (by simp)
      · exact h.2
  · obtain ⟨A, hsA, hP⟩ := self_pr hM χ hm hV h
    refine (FUSSFAN.mem_Xi cs χ).2 ⟨A, A, hP, fun a ha => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    refine FUSSFAN.mem_cc.2 ?_
    cases b
    · exact Or.inl ⟨rfl, hsA hv⟩
    · exact Or.inr ⟨rfl, hsA hv⟩

/-- **the pair `(s, s)` spans a cone of the doubled fan, for every level `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem self_cone (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (hΦ : FANONE.IsFan cs χ m Φ) {s : Finset (FussVtx B)} (hs : s ∈ cpfL cs χ m) :
    s.image (Cop.mk false) ∪ s.image (Cop.mk true) ∈ Φ := by
  classical
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ hm
  obtain ⟨Φ₀, -, hu⟩ := (FANONE.unitProof_FANONE.1 B W M cs hM χ m hm).1
  rw [hu Φ hΦ, ← hu _ (xi_fan hM χ hm hV)]
  obtain ⟨A, hsA, hP⟩ := self_pr hM χ hm hV hs
  exact (FUSSFAN.mem_Xi cs χ).2 ⟨A, A, hP, (FUSSFAN.cc_sub.2 ⟨hsA, hsA⟩ : FUSSFAN.cc s s ⊆ FUSSFAN.cc A A)⟩

/-- `e^{iβ} z` by `z` and `e^{iα} z` -/
theorem rot_split {α : ℝ} (h0 : Real.sin α ≠ 0) (β : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    rotL B β z = (Real.sin (α - β) / Real.sin α) • z + (Real.sin β / Real.sin α) • rotL B α z := by
  have h1 : Real.cos β = Real.sin (α - β) / Real.sin α + Real.sin β / Real.sin α * Real.cos α := by
    rw [Real.sin_sub]; field_simp; ring
  have h2 : Real.sin β = Real.sin β / Real.sin α * Real.sin α := by field_simp
  rw [ROTCM.rotL_apply, ROTCM.rotL_apply]
  refine Prod.ext ?_ ?_ <;> ext i <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  · linear_combination (z.1 i) * h1 - (z.2 i) * h2
  · linear_combination (z.1 i) * h2 + (z.2 i) * h1

/-- the angle `π / D` is positive and at most `π / 2` -/
theorem al_bd (χ : Bicolouring cs) (m : ℕ) : 0 < Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) ∧ Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) ≤ Real.pi / 2 := by
  refine ⟨div_pos Real.pi_pos (by positivity), ?_⟩
  gcongr
  have : (0 : ℝ) ≤ (m : ℝ) * χ.order := by positivity
  linarith

/-- **the rotation arc of the pair `(s, s)`, for every level `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem arc (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (hΦ : FANONE.IsFan cs χ m Φ) {s : Finset (FussVtx B)} (hs : s ∈ cpfL cs χ m)
    {l : FussVtx B → ℝ} (hl : ∀ v ∈ s, 0 ≤ l v) {x : (B →₀ ℝ) × (B →₀ ℝ)} (hx : x = ∑ v ∈ s, l v • ray χ m false v) {α β : ℝ} (hα : α = Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (h0 : 0 ≤ β) (h1 : β ≤ α) :
    ∃ a b : ℝ, a = Real.sin (α - β) / Real.sin α ∧ b = Real.sin β / Real.sin α ∧ 0 ≤ a ∧ 0 ≤ b ∧ (β < α → 0 < a) ∧ (0 < β → 0 < b) ∧
      -- the two-term formula, `ζ = e^{iα}`
      rotL B β x = a • x + b • rotL B α x ∧
      -- the coordinates of `e^{iβ} x` in the cone `(s, s)` of the fan
      s.image (Cop.mk false) ∪ s.image (Cop.mk true) ∈ Φ ∧ rotL B β x = ∑ v ∈ s, (a * l v) • ray χ m false v + ∑ v ∈ s, (b * l v) • ray χ m true v ∧
      -- the first part
      ∀ r : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ),
        (∀ c ∈ Φ, ∀ k : Cop Bool (FussVtx B) → ℝ, (∀ p ∈ c, 0 ≤ k p) → r (∑ p ∈ c, k p • ray χ m p.cp p.vx) = ∑ p ∈ c with p.cp = false, k p • ray χ m p.cp p.vx) → r (rotL B β x) = a • x := by
  classical
  obtain ⟨p0, p1⟩ := al_bd χ m
  rw [← hα] at p0 p1
  have hpi := Real.pi_pos
  have hs0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi p0 (by linarith)
  have a0 : 0 ≤ Real.sin (α - β) / Real.sin α := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hs0.le
  have b0 : 0 ≤ Real.sin β / Real.sin α := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)) hs0.le
  have hc := self_cone hM χ hm hΦ hs
  have hv : ∀ v ∈ s, v ∈ verts (cpfL cs χ m) := fun v hv => FUSSRAY.face_vert (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm hs hv
  have hz : rotL B α x = ∑ v ∈ s, l v • ray χ m true v := by
    rw [hx, map_sum]
    exact Finset.sum_congr rfl fun v h => by rw [map_smul, hα, ((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).1 v (hv v h)).2.2.2.1]
  have e1 := rot_split hs0.ne' β x
  have e2 : rotL B β x = ∑ v ∈ s, (Real.sin (α - β) / Real.sin α * l v) • ray χ m false v + ∑ v ∈ s, (Real.sin β / Real.sin α * l v) • ray χ m true v := by
    rw [e1, hz]; nth_rw 1 [hx]
    rw [Finset.smul_sum, Finset.smul_sum]
    simp only [smul_smul]
  refine ⟨_, _, rfl, rfl, a0, b0, fun h => div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hs0, fun h => div_pos (Real.sin_pos_of_pos_of_lt_pi h (by linarith)) hs0, e1, hc, e2, fun r hr => ?_⟩
  let k : Cop Bool (FussVtx B) → ℝ := fun p => if p.cp = false then Real.sin (α - β) / Real.sin α * l p.vx else Real.sin β / Real.sin α * l p.vx
  have e3 : rotL B β x = ∑ p ∈ FUSSFAN.cc s s, k p • ray χ m p.cp p.vx := by
    rw [FUSSFAN.cc_sum, e2]
    congr 1 <;> exact Finset.sum_congr rfl fun v _ => by simp [k]
  have hk : ∀ p ∈ FUSSFAN.cc s s, 0 ≤ k p := fun p hp => by
    simp only [k]
    rcases FUSSFAN.mem_cc.1 hp with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [if_pos h]; exact mul_nonneg a0 (hl _ h')
    · rw [if_neg (by rw [h]; simp)]; exact mul_nonneg b0 (hl _ h')
  have h9 := hr (FUSSFAN.cc s s) hc k hk
  rw [e3, h9, Finset.sum_filter]
  rw [FUSSFAN.cc_sum, hx, Finset.smul_sum]
  simp [k, smul_smul]

end MilnorFibres.RotationArcs
end
#print axioms MilnorFibres.RotationArcs.self_cone
#print axioms MilnorFibres.RotationArcs.arc
