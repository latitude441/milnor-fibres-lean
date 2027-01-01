/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Basic
public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Step79.Basic
public import Library.ParkingComplex.Step74.Basic
public import Library.ParkingComplex.Step75.Basic
public import Library.ParkingComplex.Tool96.Main

@[expose] public section

/-!
# The rays of the star of a real chamber

HAND PROOF. This file gives a theorem of an earlier file in the form that later files take as a hypothesis: the vertices of the star of a chamber have
the expected rays, that is, the real rays `(g ω_i, 0)` and the two neighbours with the angles `± π/(h+2)`. The earlier file has its own type for the
vertices of the doubled complex. The first lemma shows that a facet that contains a vertex corresponds to a facet with the corresponding vertex in the
other type; so the statement passes from one type to the other.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F80.Opt96

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section FacetLemma

attribute [local instance] F74.XiVtx.linearOrder HXT96.XiVtx.linearOrder

open Classical in
theorem mem_hxt_xiFacets {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {F : Finset (F74.XiVtx B)}
    (hF : F ∈ F74.xiFacets cs χ ω k) {v : F74.XiVtx B} (hv : v ∈ F) :
    ∃ F' ∈ HXT96.xiFacets cs χ ω k, (⟨v.half, v.vtx⟩ : HXT96.XiVtx B) ∈ F' := by
  unfold F74.xiFacets at hF
  rw [Finset.mem_image] at hF
  obtain ⟨⟨s1, s2⟩, hp, rfl⟩ := hF
  rw [Finset.mem_filter] at hp
  obtain ⟨hmem, hadj⟩ := hp
  unfold HXT96.xiFacets
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem, hadj⟩), ?_⟩
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hv
  simp only [Finset.mem_union, Finset.mem_image]
  rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · exact Or.inl ⟨w, hw, rfl⟩
  · exact Or.inr ⟨w, hw, rfl⟩

end FacetLemma

theorem hx96 : F78.HX96 := by
  unfold F78.HX96 F78.T96_xiStarRays
  intro B W _ M _ _ _ cs hirr χ ω hω k hDEC hSPEC hEQ
  have H := @HXT96.xiStarRays B W _ M _ _ _ cs hirr χ ω hω k hDEC hSPEC hEQ
  unfold HXT96.XiStarRays at H
  unfold F76.XiStarRays
  intro g
  obtain ⟨h1, h2, h3⟩ := H g
  refine ⟨fun i => h1 i, fun e i => h2 e i, ?_⟩
  intro F hF v hv i hray
  obtain ⟨F', hF', hv'⟩ := mem_hxt_xiFacets cs χ ω k hF hv
  have h := h3 F' hF' _ hv' i hray
  exact congrArg (fun u : HXT96.XiVtx B => (⟨u.half, u.vtx⟩ : F74.XiVtx B)) h

end F80.Opt96
