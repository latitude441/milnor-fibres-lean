/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LamZero
public import Library.MilnorTools.HolFormm
public import Library.MilnorTools.ScClosed

@[expose] public section

/-!
# Two descriptions of the flat coordinates of the fan

HAND PROOF.
1. `flat_qt`. Let the point `z` have flat coordinates `w` at the facet `A`. By definition there are a linked facet `A'` and numbers `λ, μ ≥ 0` such that `z` is the sum of the `λ_i` times the first vectors of `A` and the `μ_j` times the second vectors of `A'`, and `w = λ + i G μ` with the matrix `G` of the pair. The coordinates of a point with respect to the doubled fan are unique. So the functions `ψ`, `φ` of the fan have the values `λ`, `μ` on the vertices of `A`, `A'` and are `0` elsewhere. The entries of `G` do not change when a place is replaced by its shift in the window. So `w_i` is the chart function `QU` of the facet at the vertex number `i`.
2. `oc_lho`. The orbit map from the regular points to the quotient by `W` is continuous and open, and it is injective near each regular point. So it is a local homeomorphism.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace HOLM
end HOLM

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

open Topology Filter

namespace HOLREGM

open F1 F16 FUSSPL VIII11M FLATCHARTS FLATCHARTS.PM CLCHART CLHALF CLFOLDOPP COVERM COVERTUBEM

open SOLM (IsSolm)

open HOLM (FlatCo)

open HREALM (IsRealFormm)

open ORTHM (IsFramem)

section Prf

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- the two forms of the flat coordinates -/
theorem flat_qt {C : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} {A : Finset Cl} (hA : Fct χ st m C y f (A : Set Cl)) {x : B → ℤ × B} (hx : Enu χ st m C x) {z : VC cs} {w : B → ℂ} (h : FlatCo cs χ st m C y (A : Set Cl) x z w) :
    ∃ A' : Finset Cl, (MP hM χ hm2 hst).At ((toVC cs).symm z) A A' ∧ ∀ i, w i = QU χ st m A ((toVC cs).symm z) (cl χ st m (x i) (y (x i))) := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨D, y', f', A0, x', G, lam, mu, hA', hl, hx', hG, h1, h2, h3, h4⟩ := h
  obtain ⟨A', rfl⟩ : ∃ A' : Finset Cl, (A' : Set Cl) = A0 := ⟨(A_fin hM χ hst hA').toFinset, by simp⟩
  have hlk : LK χ st m A A' := ⟨VIII11M.fct_mem χ hM hm hst hA, VIII11M.fct_mem χ hM hm hst hA', hl⟩
  set z' := (toVC cs).symm z with hz'
  let v : B → Cl := fun i => cl χ st m (x i) (y (x i))
  let v' : B → Cl := fun i => cl χ st m (x' i) (y' (x' i))
  have hv : Function.Injective v := vert_inj hM χ hst hA hx
  have hv' : Function.Injective v' := vert_inj hM χ hst hA' hx'
  let p : Cl → ℝ := fun a => ∑ i, if v i = a then lam i else 0
  let p' : Cl → ℝ := fun a => ∑ i, if v' i = a then mu i else 0
  have hp : ∀ i, p (v i) = lam i := fun i => by
    show ∑ j, (if v j = v i then lam j else 0) = _
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (fun h => hj (hv h))]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  have hp' : ∀ i, p' (v' i) = mu i := fun i => by
    show ∑ j, (if v' j = v' i then mu j else 0) = _
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (fun h => hj (hv' h))]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  have hvA : ∀ i, v i ∈ A := fun i => Finset.mem_coe.1 ((hA.vec _).2 ⟨x i, hx.1 i, rfl⟩)
  have hvA' : ∀ i, v' i ∈ A' := fun i => Finset.mem_coe.1 ((hA'.vec _).2 ⟨x' i, hx'.1 i, rfl⟩)
  have s1 : ∀ i, i ∉ A → p i = 0 := fun a ha => Finset.sum_eq_zero fun i _ => if_neg fun h => ha (by rw [← h]; exact hvA i)
  have s2 : ∀ i, i ∉ A' → p' i = 0 := fun a ha => Finset.sum_eq_zero fun i _ => if_neg fun h => ha (by rw [← h]; exact hvA' i)
  have hu := (MP hM χ hm2 hst).uni hlk p p' (fun a => Finset.sum_nonneg fun i _ => by split_ifs; exacts [h1 i, le_rfl]) (fun a => Finset.sum_nonneg fun i _ => by split_ifs; exacts [h2 i, le_rfl]) s1 s2 z' (by
    refine h3.trans ?_
    congr 1
    · refine ((sum_A hM χ hst hA hx (fun a => p a • rv χ m false a)).trans (Finset.sum_congr rfl fun i _ => ?_)).symm
      show p (v i) • _ = _; rw [hp]; rfl
    · refine ((sum_A hM χ hst hA' hx' (fun a => p' a • rv χ m true a)).trans (Finset.sum_congr rfl fun i _ => ?_)).symm
      show p' (v' i) • _ = _; rw [hp']; rfl)
  have hu1 : psiV χ st m z' = p := hu.1
  have hu2 : phiV χ st m z' = p' := hu.2
  refine ⟨A', ⟨hlk, fun i hi => (congrFun hu1 i).trans (s1 i hi), fun i hi => (congrFun hu2 i).trans (s2 i hi)⟩, fun i => ?_⟩
  have e1 : ∑ᶠ b, gV χ st m (A : Set Cl) (v i) b * phiV χ st m z' b = ∑ b ∈ A', gV χ st m (A : Set Cl) (v i) b * p' b := by
    rw [hu2]
    exact finsum_eq_sum_of_support_subset _ fun b hb => Finset.mem_coe.2 (by by_contra h; exact hb (by show _ * p' b = 0; rw [s2 b h, mul_zero]))
  have e2 : ∑ b ∈ A', gV χ st m (A : Set Cl) (v i) b * p' b = ((Gm χ st m G x x').mulVec mu) i := by
    rw [sum_A hM χ hst hA' hx']
    refine Finset.sum_congr rfl fun j _ => ?_
    show gV χ st m (A : Set Cl) (v i) (v' j) * p' (v' j) = Gm χ st m G x x' i j * mu j
    rw [hp']; congr 1
    have h5 := gV_eq hM χ hm hst hA hG hA'.clu.1.pl (hx'.1 j) (lif_mem hM χ hA.clu.1 ((x' j).1 - Lp χ m + 1) (hx.1 i)) (y' (x' j))
    rw [show cl χ st m (lif χ st m ((x' j).1 - Lp χ m + 1) (x i)) (y (lif χ st m ((x' j).1 - Lp χ m + 1) (x i))) = v i from FIVEFLIPS.vtx_lift hM χ hst hA (hx.1 i) _] at h5
    exact h5
  rw [h4]
  show ((lam i : ℝ) : ℂ) + (((Gm χ st m G x x').mulVec mu i : ℝ) : ℂ) * Complex.I = ((psiV χ st m z' (v i) : ℝ) : ℂ) + Complex.I * ((∑ᶠ b, gV χ st m (A : Set Cl) (v i) b * phiV χ st m z' b : ℝ) : ℂ)
  rw [hu1, hp, e1, e2, mul_comm Complex.I]

theorem oc_lho (hM : IsIrreducible M) (χ : Bicolouring cs) : IsLocalHomeomorph (oc cs) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun s => ?_
  obtain ⟨V, hV, hi⟩ := CLCOVER.oc_inj hM χ s
  obtain ⟨U, hUV, hUo, hsU⟩ := mem_nhds_iff.1 hV
  exact ⟨U, hUo.mem_nhds hsU, IsOpenEmbedding.of_continuous_injective_isOpenMap ((oc_cont cs).comp continuous_subtype_val) (fun a b h => Subtype.ext (hi (hUV a.2) (hUV b.2) h)) ((oc_quot cs).isOpenMap.comp hUo.isOpenMap_subtype_val)⟩

end Prf

end HOLREGM
