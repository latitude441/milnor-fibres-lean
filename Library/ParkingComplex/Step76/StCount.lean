/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.XiBase
public import Library.ParkingComplex.Step76.Coord
public import Library.ParkingComplex.Step76.StarPoint
public import Library.ParkingComplex.Step76.StarOnly
public import Mathlib

@[expose] public section

/-!
# A general point in exactly one cone of the doubled complex

HAND PROOF. Take the real star of the hypothesis `XiRealStar`: a chamber `g`, vertices `τ_i` with rays `(g ω_i, 0)`, and for each `i` two vertices on
the two sides, with the angles `± π/(h+2)`; the facets that contain all real rays of this chamber are the sets of the `τ_i` with one choice of side
for each `i`. Let `y = ∑ g ω_i` and `p = (y, ε y)`, `ε > 0` small. (1) By `star_point`, `p` is in the cone of the facet with all sides `+`, in no cone
of a proper subset of it, and not in the cone of a facet of the star with a side `-`. (2) A facet whose cone contains `(y, 0)` contains all real rays
of the chamber (`xi_star_only`), so it is in the star. (3) The other facets are finitely many cones that do not contain `(y, 0)`; so they do not
contain `p` for small `ε` (`eps_avoid`). So `p` lies in exactly one maximal cone. It is not in the cone of a proper subset of any facet, because the
cone of a subset lies in the cone of the facet.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F76.StCount

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xi_st_point (hFlag : CoxFlag) [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hC1 : XiUnfolded cs χ ω k) (hC3 : XiPointed cs χ ω k) (hST : XiRealStar cs χ ω k)
    (hRP : XiRealPairs cs χ ω k) :
    ∃ p : (B →₀ ℝ) × (B →₀ ℝ), (∀ c ∈ facets (Xi cs χ ω k), ∀ s, s ⊂ c → p ∉ coneOf (xiRay χ k) s) ∧
      ∃! c, c ∈ facets (Xi cs χ ω k) ∧ p ∈ coneOf (xiRay χ k) c := by
  obtain ⟨g, τ, vp, vm, hτ, hvp, hvm, hfac, hconv⟩ := hST
  obtain ⟨ε₀, hε₀, hstar⟩ := F76.StarPoint.star_point cs χ ω k hC1 g τ vp vm hτ hvp hvm hfac
  set x : B →₀ ℝ := ∑ i, CoxeterSystem.geometricRepresentation cs g (ω i) with hx_def
  have hind : ∀ F ∈ xiFacets cs χ ω k, LinearIndependent ℝ (fun a : F => xiRay χ k (a : XiVtx B)) :=
    fun F hF => hC1.1 F (by rw [F76.XiBase.facets_xi]; exact hF)
  let Φ2 : Finset (Finset (XiVtx B)) := (xiFacets cs χ ω k).filter
    (fun F => ∀ e : B → Bool,
      F ≠ Finset.univ.image τ ∪ Finset.univ.image (fun i => if e i then vp i else vm i))
  have hΦ2 : ∀ F ∈ Φ2, (x, (0 : B →₀ ℝ)) ∉ coneOf (xiRay χ k) F := by
    intro F hF hx
    rw [Finset.mem_filter] at hF
    obtain ⟨e, he⟩ := hconv F hF.1 (F76.StarOnly.xi_star_only hFlag cs χ ω hω k hC3 hRP g hF.1 hx)
    exact hF.2 e he
  obtain ⟨ε₁, hε₁, havoid⟩ := F76.Coord.eps_avoid (Φ := Φ2) (x, (0 : B →₀ ℝ)) ((0 : B →₀ ℝ), x)
    (fun F hF => hind F (Finset.mem_filter.mp hF).1)
    (fun F hF => by
      rw [F76.XiBase.card_of_mem_xiFacets cs χ ω k F (Finset.mem_filter.mp hF).1, F76.XiBase.finrank_prod])
    hΦ2
  have hmin : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  set ε : ℝ := min ε₀ ε₁ / 2 with hε_def
  have hε : 0 < ε := half_pos hmin
  have hεlt₀ : ε < ε₀ := lt_of_lt_of_le (half_lt_self hmin) (min_le_left _ _)
  have hεlt₁ : ε < ε₁ := lt_of_lt_of_le (half_lt_self hmin) (min_le_right _ _)
  obtain ⟨hA, hB, hC⟩ := hstar ε hε hεlt₀
  have hp : (x, ε • x) = (x, (0 : B →₀ ℝ)) + ε • ((0 : B →₀ ℝ), x) := by
    refine Prod.ext ?_ ?_ <;> simp
  have hpΦ2 : ∀ F ∈ Φ2, (x, ε • x) ∉ coneOf (xiRay χ k) F := fun F hF => by
    rw [hp]
    exact havoid ε hε hεlt₁ F hF
  have hFp : Finset.univ.image τ ∪ Finset.univ.image vp ∈ xiFacets cs χ ω k := by
    have h := hfac (fun _ => true)
    have hv : (fun i => if (fun _ : B => true) i then vp i else vm i) = vp := funext fun i => ite_eq_left rfl
    rwa [hv] at h
  have hcases : ∀ c ∈ xiFacets cs χ ω k, c = Finset.univ.image τ ∪ Finset.univ.image vp ∨
      (∃ e : B → Bool, (∃ i, e i = false) ∧
        c = Finset.univ.image τ ∪ Finset.univ.image (fun i => if e i then vp i else vm i)) ∨ c ∈ Φ2 := by
    intro c hc
    by_cases h : ∃ e : B → Bool,
        c = Finset.univ.image τ ∪ Finset.univ.image (fun i => if e i then vp i else vm i)
    · obtain ⟨e, rfl⟩ := h
      by_cases he : ∃ i, e i = false
      · exact Or.inr (Or.inl ⟨e, he, rfl⟩)
      · refine Or.inl ?_
        have hv : (fun i => if e i then vp i else vm i) = vp := by
          funext i
          have hei : e i = true := by
            by_contra h'
            exact he ⟨i, by simpa using h'⟩
          rw [ite_eq_left hei]
        rw [hv]
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hc, fun e he => h ⟨e, he⟩⟩))
  refine ⟨(x, ε • x), ?_, ?_⟩
  ·
    intro c hc s hs
    rw [F76.XiBase.facets_xi] at hc
    have hsub : s ⊆ c := (Finset.ssubset_def.mp hs).1
    rcases hcases c hc with rfl | ⟨e, he, rfl⟩ | hc2
    · exact hB s hs
    · exact fun h => hC e he (F76.Coord.coneOf_mono hsub h)
    · exact fun h => hpΦ2 c hc2 (F76.Coord.coneOf_mono hsub h)
  ·
    refine ⟨Finset.univ.image τ ∪ Finset.univ.image vp,
      ⟨by rw [F76.XiBase.facets_xi]; exact hFp, hA⟩, ?_⟩
    rintro c ⟨hc, hpc⟩
    rw [F76.XiBase.facets_xi] at hc
    rcases hcases c hc with rfl | ⟨e, he, rfl⟩ | hc2
    · rfl
    · exact absurd hpc (hC e he)
    · exact absurd hpc (hpΦ2 c hc2)

end Statements

end F76.StCount
