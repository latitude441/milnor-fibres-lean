/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.RayDef
public import Library.ParkingComplex.Step76.RealPoint
public import Library.ParkingComplex.Step76.Chamber
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.MilnorBase.RootSystem.FormBBridge
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Facets that contain a point of a real chamber

HAND PROOF. Let `g` be a group element and let the point `(∑ g ω_i, 0)` lie in the cone of a facet `F`. The theorem `xi_star_only` says that `F`
contains a vertex on each ray `(g ω_i, 0)`. (1) By `xi_real_point` the point is a combination, with coefficients `≥ 0`, of the real rays of `F`. (2)
By the hypothesis on pairs, each two real rays of `F` lie in one chamber as multiples of moved fundamental weights; by the lemma on flags (`CoxFlag`)
there is one `g'` for all of them. (3) So `∑ g ω_i = ∑ c_i g' ω_i` with `c_i ≥ 0`, and by `eq_of_sum_weights` `g' = g`. (4) The coefficient of `g ω_j`
is `1`, so it is not `0`, and some real vertex of `F` lies on the ray of `g ω_j`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F76.StarOnly

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

private theorem sum_smul_fiber {ι V κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype κ] [DecidableEq κ]
    (R : Finset ι) (iv : ι → κ) (f : ι → ℝ) (e : κ → V) :
    ∑ v ∈ R, f v • e (iv v) = ∑ i, (∑ v ∈ R.filter (fun v => iv v = i), f v) • e i := by
  rw [← Finset.sum_fiberwise R iv (fun v => f v • e (iv v))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [(Finset.mem_filter.mp hv).2]

private theorem star_only_real (hFlag : CoxFlag) [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hRP : XiRealPairs cs χ ω k) (g : W)
    {F : Finset (XiVtx B)} (hF : F ∈ xiFacets cs χ ω k) (R : Finset (XiVtx B))
    (hRF : ∀ v ∈ R, v ∈ F ∧ Real.sin (xiAngle χ k v) = 0) (l : XiVtx B → ℝ) (hl : ∀ v ∈ R, 0 ≤ l v)
    (hsum : ((∑ i, CoxeterSystem.geometricRepresentation cs g (ω i)), (0 : B →₀ ℝ)) =
      ∑ v ∈ R, l v • xiRay χ k v)
    (j : B) :
    ∃ v ∈ F, OnRay (xiRay χ k v) (CoxeterSystem.geometricRepresentation cs g (ω j), (0 : B →₀ ℝ)) := by
  have h1 : ∑ i, CoxeterSystem.geometricRepresentation cs g (ω i) =
      ∑ v ∈ R, l v • (xiRay χ k v).1 := by
    have h := congrArg Prod.fst hsum
    rw [Prod.fst_sum] at h
    exact h
  obtain ⟨g2, hg2⟩ := hFlag B W M cs ω hω (R.image (fun v => (xiRay χ k v).1)) (by
    intro y hy y' hy'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy'
    exact hRP F hF u (hRF u hu).1 v (hRF v hv).1 (hRF u hu).2 (hRF v hv).2)
  have hch : ∀ v : XiVtx B, ∃ (i : B) (t : ℝ), v ∈ R →
      0 < t ∧ (xiRay χ k v).1 = t • CoxeterSystem.geometricRepresentation cs g2 (ω i) := by
    intro v
    by_cases hv : v ∈ R
    · obtain ⟨i, t, ht, he⟩ := hg2 _ (Finset.mem_image_of_mem _ hv)
      exact ⟨i, t, fun _ => ⟨ht, he⟩⟩
    · exact ⟨j, 1, fun h => absurd h hv⟩
  choose iv tv hivt using hch
  obtain ⟨c, hc⟩ : ∃ c : B → ℝ, ∀ i, c i = ∑ v ∈ R.filter (fun v => iv v = i), l v * tv v :=
    ⟨fun i => ∑ v ∈ R.filter (fun v => iv v = i), l v * tv v, fun _ => rfl⟩
  have hx2 : ∑ i, CoxeterSystem.geometricRepresentation cs g (ω i) =
      ∑ i, c i • CoxeterSystem.geometricRepresentation cs g2 (ω i) := by
    calc ∑ i, CoxeterSystem.geometricRepresentation cs g (ω i)
          = ∑ v ∈ R, l v • (xiRay χ k v).1 := h1
      _ = ∑ v ∈ R, (l v * tv v) • CoxeterSystem.geometricRepresentation cs g2 (ω (iv v)) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [(hivt v hv).2, smul_smul]
      _ = ∑ i, (∑ v ∈ R.filter (fun v => iv v = i), l v * tv v) •
            CoxeterSystem.geometricRepresentation cs g2 (ω i) :=
          sum_smul_fiber R iv (fun v => l v * tv v)
            (fun i => CoxeterSystem.geometricRepresentation cs g2 (ω i))
      _ = ∑ i, c i • CoxeterSystem.geometricRepresentation cs g2 (ω i) := by
          simp only [hc]
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    rw [hc i]
    exact Finset.sum_nonneg fun v hv =>
      mul_nonneg (hl v (Finset.mem_filter.mp hv).1) (hivt v (Finset.mem_filter.mp hv).1).1.le
  have hg : g2 = g := F76.Chamber.eq_of_sum_weights cs hω c hc0 hx2
  rw [hg] at hx2
  have hcj : c j = 1 := by
    have h1' := F76.Chamber.pair_weights cs hω g c j
    rw [← hx2] at h1'
    have h2 := F76.Chamber.pair_weights cs hω g (fun _ => (1 : ℝ)) j
    simp only [one_smul] at h2
    exact h1'.symm.trans h2
  have hne : ∑ v ∈ R.filter (fun v => iv v = j), l v * tv v ≠ 0 := by
    rw [← hc j, hcj]
    exact one_ne_zero
  obtain ⟨v, hv, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hvR, hvj⟩ := Finset.mem_filter.mp hv
  obtain ⟨hvF, hvs⟩ := hRF v hvR
  have hray : xiRay χ k v = (tv v • CoxeterSystem.geometricRepresentation cs g (ω j), (0 : B →₀ ℝ)) := by
    have hfst := (hivt v hvR).2
    rw [hvj, hg] at hfst
    exact Prod.ext hfst (F76.RayDef.xiRay_of_real χ k v hvs).1
  refine ⟨v, hvF, tv v, (hivt v hvR).1, ?_⟩
  rw [hray, Prod.smul_mk, smul_zero]

theorem xi_star_only (hFlag : CoxFlag) [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hC3 : XiPointed cs χ ω k) (hRP : XiRealPairs cs χ ω k) (g : W) {F : Finset (XiVtx B)}
    (hF : F ∈ xiFacets cs χ ω k)
    (hx : ((∑ i, CoxeterSystem.geometricRepresentation cs g (ω i)), (0 : B →₀ ℝ)) ∈ coneOf (xiRay χ k) F) :
    ∀ i, ∃ v ∈ F, OnRay (xiRay χ k v) (CoxeterSystem.geometricRepresentation cs g (ω i), (0 : B →₀ ℝ)) := by
  intro j
  obtain ⟨l, hl, hsum⟩ := F76.RealPoint.xi_real_point cs χ ω k hC3 hF hx rfl
  refine star_only_real hFlag cs χ ω hω k hRP g hF _ ?_ l hl hsum j
  intro v hv
  exact Finset.mem_filter.mp hv

end Statements

end F76.StarOnly
