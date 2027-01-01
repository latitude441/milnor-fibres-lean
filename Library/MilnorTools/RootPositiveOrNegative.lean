/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.CardWXNeZero
public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.MilnorTools.FacesInOppositeFrame
public import Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.LexAsymmNat
public import Library.MilnorTools.SimpleSelf
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.GammaPEqGammaMSwap
public import Library.MilnorTools.FaceXSubInv
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.MemStratumCons
public import Library.MilnorTools.UniqueClusterOfCardEq
public import Library.MilnorTools.TriangularOfRegions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The descent polynomial of the stabiliser of a subspace under a change of the subspace

Setting. For a subspace `X`, `Φ⁺_X` is the set of the positive roots orthogonal to `X`, `Π_X` is the set of the elements of `Φ⁺_X` that are not a nonnegative combination of other elements, and `Des(W_X; q) = ∑ q^(des g)` over the elements `g` that fix `X` pointwise, with `des g` the number of the `r ∈ Π_X` with `g r < 0`.

HAND PROOF of `desX_of_positive_transport`: if `u` sends each root of `Φ⁺_X` to a positive root, then `Des(W_X; q) = Des(W_(uX); q)`.
1. (`root_positive_or_negative`, `positive_not_negative`) A root is positive or negative, not both.
2. (`perp_map`, `phiX_transport`) `r` is orthogonal to `X` if and only if `u r` is orthogonal to `uX`. If `u r ∈ Φ⁺_(uX)`, then `r` is a root orthogonal to `X`. If `r` were negative, `-r` would be in `Φ⁺_X`, and `-u r` would be positive, a contradiction. So `u` maps `Φ⁺_X` onto `Φ⁺_(uX)`.
3. (`map_decomposition`, `piX_transport`) `u` is linear and invertible. So it carries nonnegative combinations to nonnegative combinations, and it maps `Π_X` onto `Π_(uX)`.
4. (`fix_map_iff`) `g` fixes `X` pointwise if and only if `u g u⁻¹` fixes `uX` pointwise.
5. For `r ∈ Π_X`, `g r` is a root orthogonal to `X`, and `(u g u⁻¹)(u r) = u(g r)`. By step 2, `g r` is negative if and only if `u(g r)` is negative. So `des(u g u⁻¹) = des(g)`, and the two sums are equal term by term.

FIDELITY. This is a support file. It states no printed result.
-/

namespace P1H12

open F1 F16 FUSS P1OF

/-- `Φ⁺_X`: the positive roots perpendicular to the subspace `X`. -/
def PhiX {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {r | r ∈ positiveRoots cs ∧ ∀ x ∈ X, F16.CoxeterMatrix.geometricForm M r x = 0}

/-- `Π_X`: the simple roots of `Φ⁺_X`, the elements of `Φ⁺_X` that are not a nonnegative combination of other elements of `Φ⁺_X`. -/
def PiX {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {r | r ∈ PhiX cs X ∧ ¬ ∃ (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ),
      (↑s : Set (B →₀ ℝ)) ⊆ PhiX cs X \ {r} ∧ (∀ x ∈ s, 0 ≤ c x) ∧ r = ∑ x ∈ s, c x • x}

open Classical in
/-- `Des(W_X; q) = Σ_{g ∈ W_X} q^{des(g)}`, `W_X` the pointwise stabiliser of `X`, `des(g)` the number of `r ∈ Π_X` with `g r < 0`. -/
noncomputable def DesX {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) : Polynomial ℤ :=
  letI : Fintype W := Fintype.ofFinite W
  ∑ g ∈ Finset.univ.filter (fun g : W => ∀ x ∈ X, CoxeterSystem.geometricRepresentation cs g x = x),
    Polynomial.X ^ ((aPos cs).filter fun r => r ∈ PiX cs X ∧
      IsNegRoot cs (CoxeterSystem.geometricRepresentation cs g r)).card

end P1H12

namespace HXP1H12CAux

open F1 F16 FUSS P1OF F16.Glue

open scoped BigOperators

set_option maxHeartbeats 1500000

section

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

variable (cs : CoxeterSystem M W)

local notation "V" => B →₀ ℝ

local notation "σ" => CoxeterSystem.geometricRepresentation cs

local notation "β" => F16.CoxeterMatrix.geometricForm M

local notation "X₀" => (Polynomial.X : Polynomial ℤ)

private noncomputable def geoEquiv (u : W) : V ≃ₗ[ℝ] V where
  toLinearMap := σ u
  invFun := σ u⁻¹
  left_inv := geometricRepresentation_inv_apply_apply cs u
  right_inv := geometricRepresentation_apply_inv_apply cs u

private theorem root_positive_or_negative {r : V} (hr : r ∈ roots cs) :
    r ∈ positiveRoots cs ∨ IsNegRoot cs r := by
  rcases (F8.root_nonneg_or_nonpos cs r hr).1 with hp | hn
  · exact Or.inl ⟨hr, hp⟩
  · exact Or.inr ⟨(F16.Glue.neg_mem_roots_iff cs r).mpr hr,
      fun i => by simpa using neg_nonneg.mpr (hn i)⟩

private theorem positive_not_negative {r : V} (hr : r ∈ positiveRoots cs) :
    ¬ IsNegRoot cs r := by
  intro hn
  exact (F8.root_nonneg_or_nonpos cs r hr.1).2
    ⟨hr.2, fun i => by simpa using neg_nonneg.mp (show 0 ≤ -r i by simpa using hn.2 i)⟩

private theorem perp_map (u : W) (X : Submodule ℝ V) (r : V) :
    (∀ x ∈ X, β r x = 0) ↔ ∀ y ∈ X.map (σ u), β (σ u r) y = 0 := by
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact (geometricForm_geometricRepresentation cs u r x).trans (h x hx)
  · intro h x hx
    simpa only [geometricForm_geometricRepresentation] using
      h (σ u x) (Submodule.mem_map_of_mem hx)

private theorem phiX_transport (u : W) (X : Submodule ℝ V)
    (hpos : ∀ r ∈ P1H12.PhiX cs X, σ u r ∈ positiveRoots cs) (r : V) :
    r ∈ P1H12.PhiX cs X ↔ σ u r ∈ P1H12.PhiX cs (X.map (σ u)) := by
  constructor
  · intro hr
    exact ⟨hpos r hr, (perp_map cs u X r).mp hr.2⟩
  · intro hr
    have hroot : r ∈ roots cs := by
      simpa only [geometricRepresentation_inv_apply_apply] using
        geometricRepresentation_mem_roots cs u⁻¹ hr.1.1
    have hperp := (perp_map cs u X r).mpr hr.2
    refine ⟨(root_positive_or_negative cs hroot).resolve_right ?_, hperp⟩
    intro hn
    have hn' := hpos (-r) ⟨hn, fun x hx => by
      rw [map_neg, LinearMap.neg_apply, hperp x hx, neg_zero]⟩
    exact positive_not_negative cs hr.1 (by simpa only [IsNegRoot, map_neg] using hn')

private theorem map_decomposition (e : V ≃ₗ[ℝ] V) {P Q : Set V} {r : V}
    (he : ∀ x, x ∈ P ↔ e x ∈ Q)
    (h : ∃ (s : Finset V) (c : V → ℝ),
      (↑s : Set V) ⊆ P \ {r} ∧ (∀ x ∈ s, 0 ≤ c x) ∧ r = ∑ x ∈ s, c x • x) :
    ∃ (s : Finset V) (c : V → ℝ),
      (↑s : Set V) ⊆ Q \ {e r} ∧ (∀ x ∈ s, 0 ≤ c x) ∧ e r = ∑ x ∈ s, c x • x := by
  classical
  obtain ⟨s, c, hs, hc, hr⟩ := h
  refine ⟨s.image e, c ∘ e.symm, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact ⟨(he x).mp (hs hx).1, fun hh => (hs hx).2 (by
      simpa only [Set.mem_singleton_iff] using e.injective (Set.mem_singleton_iff.mp hh))⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simpa using hc x hx
  · rw [Finset.sum_image e.injective.injOn, hr, map_sum]
    simp

private theorem piX_transport (u : W) (X : Submodule ℝ V)
    (hpos : ∀ r ∈ P1H12.PhiX cs X, σ u r ∈ positiveRoots cs) (r : V) :
    r ∈ P1H12.PiX cs X ↔ σ u r ∈ P1H12.PiX cs (X.map (σ u)) := by
  let e := geoEquiv cs u
  have he (x : V) : x ∈ P1H12.PhiX cs X ↔ e x ∈ P1H12.PhiX cs (X.map (σ u)) :=
    phiX_transport cs u X hpos x
  refine and_congr (he r) (not_congr ⟨map_decomposition e he, ?_⟩)
  intro h
  have hm := map_decomposition e.symm (P := P1H12.PhiX cs (X.map (σ u)))
    (Q := P1H12.PhiX cs X) (r := e r)
    (fun x => by simpa only [e.apply_symm_apply] using (he (e.symm x)).symm) h
  simpa only [e.symm_apply_apply] using hm

private theorem conjugate_apply (u g : W) (x : V) :
    σ (u * g * u⁻¹) (σ u x) = σ u (σ g x) := by
  simp only [geometricRepresentation_mul_apply, geometricRepresentation_inv_apply_apply]

private theorem fix_map_iff (u g : W) (X : Submodule ℝ V) :
    (∀ x ∈ X, σ g x = x) ↔ ∀ y ∈ X.map (σ u), σ (u * g * u⁻¹) y = y := by
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    rw [conjugate_apply, h x hx]
  · intro h x hx
    apply geometricRepresentation_apply_injective cs u
    rw [← conjugate_apply cs u g x]
    exact h _ (Submodule.mem_map_of_mem hx)

private theorem desX_of_positive_transport [Fintype B] [DecidableEq B] [Finite W]
    (u : W) (X : Submodule ℝ V)
    (hpos : ∀ r ∈ P1H12.PhiX cs X, σ u r ∈ positiveRoots cs) :
    P1H12.DesX cs X = P1H12.DesX cs (X.map (σ u)) := by
  classical
  let conj : W ≃ W := (Equiv.mulLeft u).trans (Equiv.mulRight u⁻¹)
  unfold P1H12.DesX
  refine Finset.sum_equiv conj (fun g => ?_) (fun g hg => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fix_map_iff cs u g X
  · have hf : ∀ x ∈ X, σ g x = x := (Finset.mem_filter.mp hg).2
    have hn (r : V) (hr : r ∈ P1H12.PiX cs X) :
        IsNegRoot cs (σ g r) ↔ IsNegRoot cs (σ (conj g) (σ u r)) := by
      rw [show conj g = u * g * u⁻¹ by rfl, conjugate_apply]
      change -(σ g r) ∈ positiveRoots cs ↔ -(σ u (σ g r)) ∈ positiveRoots cs
      rw [← (σ u).map_neg]
      have hp : ∀ x ∈ X, β (-(σ g r)) x = 0 := by
        intro x hx
        rw [map_neg, LinearMap.neg_apply, ← hf x hx,
          geometricForm_geometricRepresentation, hr.1.2 x hx, neg_zero]
      exact ⟨fun h => hpos _ ⟨h, hp⟩, fun h =>
        (phiX_transport cs u X hpos _).mpr ⟨h, (perp_map cs u X _).mp hp⟩ |>.1⟩
    congr 1
    apply Finset.card_equiv (geoEquiv cs u).toEquiv
    intro r
    simp only [Finset.mem_filter]
    change ((r ∈ aPos cs) ∧ r ∈ P1H12.PiX cs X ∧ IsNegRoot cs (σ g r)) ↔
      (σ u r ∈ aPos cs) ∧ σ u r ∈ P1H12.PiX cs (X.map (σ u)) ∧
        IsNegRoot cs (σ (conj g) (σ u r))
    have hpi := piX_transport cs u X hpos r
    constructor
    · rintro ⟨_, hr, h⟩
      have h' := hpi.mp hr
      exact ⟨(F16.mem_aPos cs _).mpr (Or.inl h'.1.1), h', (hn r hr).mp h⟩
    · rintro ⟨_, hr, h⟩
      have h' := hpi.mpr hr
      exact ⟨(F16.mem_aPos cs _).mpr (Or.inl h'.1.1), h', (hn r h').mpr h⟩

end

end HXP1H12CAux
