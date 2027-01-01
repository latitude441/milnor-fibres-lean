/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main

@[expose] public section

/-!
# Two complementary induced subcomplexes of a homology sphere

HAND PROOF. Let `Δ` be a homology `N`-sphere and `W` a set of vertices with `dim Δ[W] + dim Δ[Wᶜ] =
N - 1`. A facet `F` of `Δ` has `N + 1` vertices. The parts `F ∩ W` and `F ∩ Wᶜ` are faces of the two
subcomplexes, so they have at most `dim Δ[W] + 1` and `dim Δ[Wᶜ] + 1` vertices. The sum of these two
bounds is `N + 1`, so both are equalities.

So each facet of `Δ` meets `W` in the same number of vertices. A facet `s` of `Δ[W]` is in a facet
`F` of `Δ`, and `s = F ∩ W` as `s` is maximal; so `Δ[W]` is pure. It is Cohen-Macaulay by the
statement on induced subcomplexes that each facet meets in a constant number of vertices, a
consequence of Alexander duality. The same holds for `Wᶜ` (`pure_cm_of_split`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F2.CsContract

open F1 F2

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

omit [LinearOrder V] in
/-- Internal (suggested): every face has at most `dim Δ + 1` vertices. -/
theorem card_le_dim_add_one (Δ : Finset (Finset V)) : ∀ s ∈ Δ, (s.card : ℤ) ≤ dim Δ + 1 := by
  intro s hs
  have h := Finset.le_sup (f := Finset.card) hs
  have h' : (s.card : ℤ) ≤ ((Δ.sup Finset.card : ℕ) : ℤ) := by exact_mod_cast h
  unfold dim
  omega

omit [LinearOrder V] in
/-- Internal (suggested): a nonempty `Δ` has a face with exactly `dim Δ + 1` vertices. -/
theorem exists_card_eq_dim_add_one (Δ : Finset (Finset V)) (h : Δ.Nonempty) :
    ∃ s ∈ Δ, (s.card : ℤ) = dim Δ + 1 := by
  obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_sup Δ h Finset.card
  refine ⟨s, hs, ?_⟩
  unfold dim
  rw [heq]
  ring

/-- Internal (suggested): on a `ℤ`-homology `d`-sphere every facet has `d + 1` vertices. -/
theorem card_facet_of_sphere [Fintype V] (Δ : Finset (Finset V)) (d : ℤ) (hΔ : IsHomologySphere Δ d) :
    ∀ F ∈ facets Δ, (F.card : ℤ) = d + 1 := by
  intro F hF
  rw [Glue.mem_facets_iff] at hF
  obtain ⟨G, hG, hFG, hGc⟩ := Sphere.sphere_facet Δ d hΔ F hF.1
  rw [hF.2 G hG hFG]
  exact hGc

/-- Internal: a face of a `ℤ`-homology `d`-sphere with `d + 1` vertices is a facet. -/
theorem mem_facets_of_card (Δ : Finset (Finset V)) (d : ℤ) (hΔ : IsHomologySphere Δ d) (F : Finset V)
    (hF : F ∈ Δ) (hc : (F.card : ℤ) = d + 1) : F ∈ facets Δ := by
  rw [Glue.mem_facets_iff]
  refine ⟨hF, fun t ht hFt => ?_⟩
  have h1 := Sphere.sphere_card_le Δ d hΔ t ht
  exact Finset.eq_of_subset_of_card_le hFt (by omega)

/-- Internal: if every facet of the homology sphere `Δ` meets `X` in `dim Δ[X] + 1` vertices, then `Δ[X]` is pure
(a facet `s` of `Δ[X]` lies in a facet `F` of `Δ`, and `s = F ∩ X` by maximality) and CM over `ℤ` (RSJ). -/
theorem pure_cm_of_split [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (X : Finset V)
    (hΔ : IsHomologySphere Δ N)
    (hk : ∀ F ∈ facets Δ, ((F ∩ X).card : ℤ) = dim (induced Δ X) + 1) :
    IsPure (induced Δ X) ∧ IsCM (induced Δ X) := by
  constructor
  · intro s hs
    rw [Glue.mem_facets_iff, Glue.mem_induced_iff] at hs
    obtain ⟨⟨hsΔ, hsX⟩, hmax⟩ := hs
    obtain ⟨F, hFΔ, hsF, hFc⟩ := Sphere.sphere_facet Δ N hΔ s hsΔ
    have hFfac := mem_facets_of_card Δ N hΔ F hFΔ hFc
    have hFX : F ∩ X ∈ induced Δ X :=
      Glue.mem_induced_iff.2 ⟨hΔ.1.2 F hFΔ _ Finset.inter_subset_left, Finset.inter_subset_right⟩
    have hseq : s = F ∩ X := hmax _ hFX (Finset.subset_inter hsF hsX)
    have h1 := hk F hFfac
    rw [hseq]
    omega
  · have hk' : ∀ F ∈ facets Δ, (F ∩ X).card = (induced Δ X).sup Finset.card := by
      intro F hF
      have h1 := hk F hF
      unfold dim at h1
      omega
    exact Glue.rsjProp_of Sphere.sphereFacts
      (fun Δ' d' h' A i => alexander_duality Δ' d' h' A i) Δ N X _ hΔ hk'

theorem colourSphere_isCM' [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1) :
    (IsPure (induced Δ W) ∧ IsCM (induced Δ W)) ∧
      (IsPure (induced Δ Wᶜ) ∧ IsCM (induced Δ Wᶜ)) := by
  have hfac : ∀ F ∈ facets Δ, ((F ∩ W).card : ℤ) = dim (induced Δ W) + 1 ∧
      ((F ∩ Wᶜ).card : ℤ) = dim (induced Δ Wᶜ) + 1 := by
    intro F hF
    have hFc := card_facet_of_sphere Δ N hΔ F hF
    have hFΔ : F ∈ Δ := (Glue.mem_facets_iff.1 hF).1
    have h1 : F ∩ W ∈ induced Δ W :=
      Glue.mem_induced_iff.2 ⟨hΔ.1.2 F hFΔ _ Finset.inter_subset_left, Finset.inter_subset_right⟩
    have h2 : F ∩ Wᶜ ∈ induced Δ Wᶜ :=
      Glue.mem_induced_iff.2 ⟨hΔ.1.2 F hFΔ _ Finset.inter_subset_left, Finset.inter_subset_right⟩
    have b1 := card_le_dim_add_one _ _ h1
    have b2 := card_le_dim_add_one _ _ h2
    have hsplit := Finset.card_sdiff_add_card_inter F W
    rw [Finset.sdiff_eq_inter_compl] at hsplit
    have hsplit' : ((F ∩ Wᶜ).card : ℤ) + ((F ∩ W).card : ℤ) = (F.card : ℤ) := by
      exact_mod_cast hsplit
    constructor <;> omega
  exact ⟨pure_cm_of_split Δ N W hΔ (fun F hF => (hfac F hF).1),
    pure_cm_of_split Δ N Wᶜ hΔ (fun F hF => (hfac F hF).2)⟩

end F2.CsContract
