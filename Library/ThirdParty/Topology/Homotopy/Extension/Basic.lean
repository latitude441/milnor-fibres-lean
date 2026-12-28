/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Homotopy/Extension/Basic.lean). -/

public section

namespace TauCeti

open Set unitInterval

universe u u' v

variable {X : Type u} {A : Set X}

/-- The subspace `{0} × X ∪ I × A` of the cylinder `I × X`: the bottom of the cylinder together
with the part of the cylinder lying over `A`.  For closed `A`, a homotopy extension problem for
`A ⊆ X` is exactly the problem of extending a map defined on this subspace over the whole
cylinder; the closedness is what lets the two pieces of initial data be glued into a single
continuous map on the union. -/
def cylinderExtensionDomain (A : Set X) : Set (I × X) := {p | p.1 = 0 ∨ p.2 ∈ A}

@[simp]
lemma mem_cylinderExtensionDomain_iff {p : I × X} :
    p ∈ cylinderExtensionDomain A ↔ p.1 = 0 ∨ p.2 ∈ A := Iff.rfl

lemma zero_mem_cylinderExtensionDomain (x : X) : ((0 : I), x) ∈ cylinderExtensionDomain A :=
  Or.inl rfl

lemma mem_cylinderExtensionDomain_of_mem {t : I} {x : X} (hx : x ∈ A) :
    (t, x) ∈ cylinderExtensionDomain A := Or.inr hx

variable [TopologicalSpace X]

/-- A subset `A` of `X` has the *homotopy extension property* when every homotopy of maps out of
`A` whose initial map extends to `X` is itself the restriction of a homotopy of maps out of `X`.
Only targets `Y` in the universe of `X` are quantified over here.  For a closed subset this is
no restriction: `TauCeti.HasHomotopyExtensionProperty.exists_extension_of_isClosed` then
extends homotopies with values in a space in an arbitrary universe. -/
def HasHomotopyExtensionProperty (A : Set X) : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (H : C(I × A, Y)),
    (∀ a : A, H (0, a) = f a) →
      ∃ G : C(I × X, Y), (∀ x, G (0, x) = f x) ∧ ∀ (t : I) (a : A), G (t, a) = H (t, a)

/-- Unfolding of `TauCeti.HasHomotopyExtensionProperty`, so that the property can be proved and
used in modules that only import this one. -/
theorem hasHomotopyExtensionProperty_iff :
    HasHomotopyExtensionProperty A ↔
      ∀ {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (H : C(I × A, Y)),
        (∀ a : A, H (0, a) = f a) →
          ∃ G : C(I × X, Y), (∀ x, G (0, x) = f x) ∧ ∀ (t : I) (a : A), G (t, a) = H (t, a) :=
  Iff.rfl

/-- The defining consequence of the homotopy extension property: a homotopy out of `A` whose
initial map extends to `X` extends to a homotopy out of `X`. -/
theorem HasHomotopyExtensionProperty.exists_extension (h : HasHomotopyExtensionProperty A)
    {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (H : C(I × A, Y))
    (hH : ∀ a : A, H (0, a) = f a) :
    ∃ G : C(I × X, Y), (∀ x, G (0, x) = f x) ∧ ∀ (t : I) (a : A), G (t, a) = H (t, a) :=
  h f H hH

/-- A retraction of the cylinder `I × X` onto `{0} × X ∪ I × A` solves every homotopy extension
problem for a closed subset `A ⊆ X`, with values in a space in any universe. -/
theorem exists_homotopy_extension_of_retraction {Y : Type v} [TopologicalSpace Y]
    (hA : IsClosed A) {r : C(I × X, I × X)} (hr : ∀ p, r p ∈ cylinderExtensionDomain A)
    (hr' : ∀ p ∈ cylinderExtensionDomain A, r p = p)
    (f : C(X, Y)) (H : C(I × A, Y)) (hH : ∀ a : A, H (0, a) = f a) :
    ∃ G : C(I × X, Y), (∀ x, G (0, x) = f x) ∧ ∀ (t : I) (a : A), G (t, a) = H (t, a) := by
  classical
  let g : I × X → Y := fun p => if h : (r p).2 ∈ A then H ((r p).1, ⟨(r p).2, h⟩) else f (r p).2
  have hg : Continuous g := by
    have hcover : {p : I × X | (r p).2 ∈ A} ∪ {p : I × X | (r p).1 = 0} = univ := by
      ext p
      simpa [or_comm] using hr p
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA.preimage (by fun_prop))
      ((isClosed_singleton (x := (0 : I))).preimage (by fun_prop))
    · refine continuousOn_iff_continuous_domRestrict.2 <| (H.continuous.comp
        (f := fun p : {p : I × X | (r p).2 ∈ A} => ((r p).1, (⟨(r p).2, p.2⟩ : A)))
        (by fun_prop)).congr fun p => ?_
      have hp : (r p).2 ∈ A := p.2
      simp [g, hp]
    · refine (f.continuous.comp r.continuous.snd).continuousOn.congr fun p hp => ?_
      have hp : (r p).1 = 0 := hp
      by_cases h : (r p).2 ∈ A
      · simpa [g, h, hp] using hH ⟨_, h⟩
      · exact dite_eq_right h
  refine ⟨⟨g, hg⟩, fun x => ?_, fun t a => ?_⟩
  · by_cases h : x ∈ A <;> simp [g, hr' _ (zero_mem_cylinderExtensionDomain x), h, hH]
  · simp [g, hr' _ (mem_cylinderExtensionDomain_of_mem a.2)]

/-- A closed subset onto whose cylinder extension domain the cylinder retracts has the homotopy
extension property. -/
theorem hasHomotopyExtensionProperty_of_retraction (hA : IsClosed A) {r : C(I × X, I × X)}
    (hr : ∀ p, r p ∈ cylinderExtensionDomain A)
    (hr' : ∀ p ∈ cylinderExtensionDomain A, r p = p) :
    HasHomotopyExtensionProperty A :=
  fun f H hH => exists_homotopy_extension_of_retraction hA hr hr' f H hH

/-- Solving the universal homotopy extension problem, the one whose target is the subspace
`{0} × X ∪ I × A` itself, produces a retraction of the cylinder onto that subspace. -/
theorem HasHomotopyExtensionProperty.exists_retraction (h : HasHomotopyExtensionProperty A) :
    ∃ r : C(I × X, I × X), (∀ p, r p ∈ cylinderExtensionDomain A) ∧
      ∀ p ∈ cylinderExtensionDomain A, r p = p := by
  obtain ⟨G, hG₀, hG₁⟩ :=
    h (Y := cylinderExtensionDomain A)
      ⟨fun x => ⟨((0 : I), x), zero_mem_cylinderExtensionDomain x⟩, by fun_prop⟩
      ⟨fun q => ⟨(q.1, (q.2 : X)), mem_cylinderExtensionDomain_of_mem q.2.2⟩, by fun_prop⟩
      (fun _ => rfl)
  refine ⟨⟨fun p => (G p : I × X), continuous_subtype_val.comp G.continuous⟩,
    fun p => (G p).2, ?_⟩
  rintro ⟨t, x⟩ (h0 | hx)
  · obtain rfl : t = 0 := h0
    exact congrArg Subtype.val (hG₀ x)
  · exact congrArg Subtype.val (hG₁ t ⟨x, hx⟩)

/-- For a closed subset, the homotopy extension property extends homotopies with values in a
space in an arbitrary universe, not only in the universe of `X`.  The closedness hypothesis is
what routes the argument through the retraction characterisation, which is universe-free. -/
theorem HasHomotopyExtensionProperty.exists_extension_of_isClosed (hA : IsClosed A)
    (h : HasHomotopyExtensionProperty A) {Y : Type v} [TopologicalSpace Y] (f : C(X, Y))
    (H : C(I × A, Y)) (hH : ∀ a : A, H (0, a) = f a) :
    ∃ G : C(I × X, Y), (∀ x, G (0, x) = f x) ∧ ∀ (t : I) (a : A), G (t, a) = H (t, a) :=
  let ⟨_, hr, hr'⟩ := h.exists_retraction
  exists_homotopy_extension_of_retraction hA hr hr' f H hH

/-- In a Hausdorff space, a subset with the homotopy extension property is closed, so the
inclusion of such a subset is a closed cofibration. -/
theorem HasHomotopyExtensionProperty.isClosed [T2Space X] (h : HasHomotopyExtensionProperty A) :
    IsClosed A := by
  obtain ⟨r, hr, hr'⟩ := h.exists_retraction
  have hA : A = {x : X | r (1, x) = (1, x)} := by
    ext x
    refine ⟨fun hx => hr' _ (mem_cylinderExtensionDomain_of_mem hx), fun hx => ?_⟩
    rw [mem_ofPred_eq] at hx
    simpa [hx] using hr (1, x)
  exact hA ▸ isClosed_eq (by fun_prop) (by fun_prop)

/-- The homotopy extension property transports along a homeomorphism onto a space in the same
universe, with no hypothesis on `A`: a homotopy extension problem for `e '' A` is carried back
along `e` to one for `A`, and its solution carried forward again. -/
theorem HasHomotopyExtensionProperty.image {X' : Type u} [TopologicalSpace X']
    (h : HasHomotopyExtensionProperty A) (e : X ≃ₜ X') :
    HasHomotopyExtensionProperty (e '' A) := by
  intro Y _ f H hH
  obtain ⟨G, hG₀, hG₁⟩ :=
    h (f.comp ⟨e, e.continuous⟩)
      (H.comp ⟨fun q => (q.1, ⟨e q.2, mem_image_of_mem e q.2.2⟩), by fun_prop⟩)
      fun a => hH ⟨e a, mem_image_of_mem e a.2⟩
  refine ⟨G.comp ⟨fun q => (q.1, e.symm q.2), by fun_prop⟩, fun x' => ?_, fun t b => ?_⟩
  · simpa using hG₀ (e.symm x')
  · obtain ⟨a, ha, hae⟩ := b.2
    have hsymm : e.symm (b : X') = a := by rw [← hae, e.symm_apply_apply]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hsymm]
    rw [hG₁ t ⟨a, ha⟩]
    exact congrArg (fun c => H (t, c)) (Subtype.ext hae)

end TauCeti
