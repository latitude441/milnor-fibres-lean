/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ShDnM

@[expose] public section

/-!
# The relation of a flip over two time steps

HAND PROOF. `Γ_ik = -⟨α_i, α_k⟩ = 2 cos(π/m_ik)`, from the matrix of the form, and it is symmetric. `two_rel`: let the facet `C'` come from `C` by the flip of `(t, l)` to `(t + 2, l)`, and let all nodes `(t + 1, e)` be in `C`. The flip has a relation `d_(t,l) + d_(t+2,l) = ∑ c_e d_e` over the window of the common part. By `num_two` the coefficient of a node `(t + 1, e)` is `2 cos(π/m_el) = Γ_el`, and the coefficients of all other places are 0. So the sum is over the nodes of the
time between only. The same holds for the vectors `l`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

namespace PLZ5

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC FNUM

open TUBE (WallC)

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the cluster of the facet `O`: the labels of the places `(0, i)`, `i ∈ I_0`, and `(-1, k)`, `k ∈ I_1` -/
def OC (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Set (ℤ × B) :=
  {x | (∃ i, χ.colour i = false ∧ SL χ st m (0, i) x) ∨ ∃ k, χ.colour k = true ∧ SL χ st m (-1, k) x}

/-- `p` is the previous complement of `b` among the complements of `N`, and the relation is `d_p + d_b = ∑_{i ∈ S} c_i d_{e i}`, also for the vectors `l` -/
def Prev (χ : Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b p : ℤ × B) (S : Finset B) (e : B → ℤ × B) (c : B → ℝ) : Prop :=
  Nxt χ st m N p b ∧ dv χ p + dv χ b = ∑ i ∈ S, c i • dv χ (e i) ∧ lv χ p + lv χ b = ∑ i ∈ S, c i • lv χ (e i)

/-- `Γ_ik = -⟨α_i, α_k⟩` -/
noncomputable def Gam (M : CoxeterMatrix B) (i k : B) : ℝ := -ip M (simpleRoot i) (simpleRoot k)

end Defs

section Prf

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem gam_cos (i k : B) : Gam M i k = 2 * Real.cos (Real.pi / M i k) := by
  unfold Gam; rw [ip_gf, F16.Glue.geometricForm_simpleRoot_simpleRoot]; ring

theorem gam_symm (i k : B) : Gam M i k = Gam M k i := by unfold Gam; rw [ip_symm]

include hM hm hst in
/-- the relation of a flip over two time steps, as a sum over the nodes of the time between -/
theorem two_rel {C C' : Set (ℤ × B)} {t : ℤ} {l : B} {c : ℤ × B → ℝ} (hl : IsPl χ (t, l)) (h : WallC χ st m C C' (t, l) (t + 2, l) c) (hN : ∀ e, IsPl χ (t + 1, e) → (t + 1, e) ∈ Rem χ st m C (t, l))
    {S : Finset B} (hS : ∀ e, e ∈ S ↔ IsPl χ (t + 1, e)) :
    dv χ (t, l) + dv χ (t + 2, l) = ∑ e ∈ S, Gam M e l • dv χ (t + 1, e) ∧ lv χ (t, l) + lv χ (t + 2, l) = ∑ e ∈ S, Gam M e l • lv χ (t + 1, e) := by
  have hL := LL_ge hM χ hm
  have hh := PERC.two_h hM χ
  obtain ⟨n1, n2⟩ := num_two hM χ hm hst hl h hN
  have hinj : Function.Injective fun e : B => ((t + 1, e) : ℤ × B) := fun a b h => congrArg Prod.snd h
  have hsub : S.image (fun e : B => ((t + 1, e) : ℤ × B)) ⊆ Wn χ m (Rem χ st m C (t, l)) t := fun x hx => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    exact (mem_Wn χ).2 ⟨hN e ((hS e).1 he), by dsimp only; omega, by dsimp only; omega⟩
  have key : ∀ F : ℤ × B → B →₀ ℝ, ∑ e ∈ Wn χ m (Rem χ st m C (t, l)) t, c e • F e = ∑ e ∈ S, Gam M e l • F (t + 1, e) := fun F => by
    rw [← Finset.sum_subset hsub fun x hx hx' => ?_, Finset.sum_image fun a _ b _ h => hinj h]
    · exact Finset.sum_congr rfl fun e he => by rw [n1 e ((hS e).1 he), gam_cos]
    · by_cases h6 : x.1 = t + 1
      · exfalso; refine hx' (Finset.mem_image.2 ⟨x.2, (hS _).2 ?_, by rw [← h6]⟩)
        rw [← h6]; exact h.clu.1.pl x ((mem_Wn χ).1 hx).1.1
      · rw [n2 x hx h6, zero_smul]
  exact ⟨h.dr.trans (key _), h.lr.trans (key _)⟩

end Prf

end PLZ5
