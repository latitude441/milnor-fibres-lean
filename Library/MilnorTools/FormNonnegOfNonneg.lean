/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MemGammaM
public import Library.MilnorTools.MapMemFacesPush
public import Library.ParkingComplex.Step24.Glue
public import Library.MilnorTools.PfSubIff

@[expose] public section

/-!
# Elementary facts on the faces `[f, z]` of the parking complex

HAND PROOF. A face is `[f, z] = {(a, z λ(a)) : a ∈ f}`. The vertex keeps the coloured root `a`, so
`a ↦ (a, z λ(a))` is injective (`pf_inj`). So `[f, z]` has as many vertices as `f` (`pf_card`), and
`[f, z] ⊆ [g, z]` if and only if `f ⊆ g` (`pf_sub_iff`). Each subset of `[C, z]` is `[f, z]` for the
`f ⊆ C` of the roots whose vertices are in it (`sub_pf`). The action of `k` carries `[f, z]` to `[f,
k z]`, because the representation is multiplicative (`pf_mul`). A subset of a compatible set is
compatible (`gammaP_sub`). The set `Tset` is by its definition the union of `Dset` and the roots of
`C` whose wall root becomes negative under `z`, so it is a subset of `C` (`mem_Tset`, `Tset_sub`).
The last three lemmas restate membership rules for finite sets for any choice of the decidability
instances.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. `LEM43B` (each face of the `m`-cluster complex is in an `m`-cluster) is only a
definition here; it is not proved in this file.
-/

namespace P1FCP

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- `P1F5.LEM43B` (a named hypothesis here): every face of the
`m`-cluster complex lies in an `m`-cluster. -/
def LEM43B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ f ∈ gammaP χ m, ∃ C, IsCl χ m C ∧ f ⊆ C

/-- The left translation `(a, p) ↦ (a, k p)` of the vertices. -/
noncomputable def tk {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (k : W) (v : FussVtx B) :
    FussVtx B :=
  ⟨v.root, v.colour, CoxeterSystem.geometricRepresentation cs k v.pt⟩

section Proof

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The vertex `(a, z λ(a))`. -/
noncomputable def vtxL (cs : CoxeterSystem M W) (χ : Bicolouring cs) (z : W) (a : (B →₀ ℝ) × ℕ) : FussVtx B :=
  ⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩

open Classical in
theorem mem_Tset [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (z : W) (x : (B →₀ ℝ) × ℕ) :
    x ∈ Tset cs χ m ρ C z ↔ x ∈ Dset χ m ρ C ∨
      (x ∈ C ∧ IsNegRoot cs (CoxeterSystem.geometricRepresentation cs z (wallR cs (lamL χ) C x))) := by
  unfold Tset
  rw [Finset.mem_union, Finset.mem_filter]

open Classical in
theorem pf_eq (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    pf χ f z = f.image (vtxL cs χ z) := rfl

open Classical in
theorem pf_mul (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (k z : W) :
    pf χ f (k * z) = (pf χ f z).image (tk cs k) := by
  unfold pf
  rw [Finset.image_image]
  apply Finset.image_congr
  intro a _
  simp only [Function.comp_apply, tk]
  rw [map_mul]
  rfl

open Classical in
theorem pf_inj {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : W) :
    Function.Injective (fun a : (B →₀ ℝ) × ℕ =>
      (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B)) := by
  intro a b h
  simp only [FussVtx.mk.injEq] at h
  exact Prod.ext h.1 h.2.1

open Classical in
theorem pf_card {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    (pf χ f z).card = f.card := by
  unfold pf
  convert Finset.card_image_of_injective f (pf_inj χ z)

open Classical in
theorem pf_sub_iff {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f g : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    pf χ f z ⊆ pf χ g z ↔ f ⊆ g := by
  unfold pf
  convert Finset.image_subset_image_iff (pf_inj χ z)

open Classical in
theorem Tset_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (z : W) : Tset cs χ m ρ C z ⊆ C := by
  intro x hx
  unfold Tset at hx
  rcases Finset.mem_union.mp hx with h | h
  · unfold Dset at h
    exact (Finset.mem_filter.mp h).1
  · exact (Finset.mem_filter.mp h).1

open Classical in
theorem gammaP_sub [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    {f C : Finset ((B →₀ ℝ) × ℕ)} (hC : C ∈ gammaP χ m) (hf : f ⊆ C) : f ∈ gammaP χ m := by
  unfold gammaP at hC ⊢
  rw [Finset.mem_filter, Finset.mem_powerset] at hC ⊢
  exact ⟨hf.trans hC.1, fun a ha b hb hab => hC.2 a (hf ha) b (hf hb) hab⟩

open Classical in
theorem sub_pf {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset ((B →₀ ℝ) × ℕ)) (z : W)
    (S : Finset (FussVtx B)) (hS : S ⊆ pf χ C z) : ∃ f, f ⊆ C ∧ pf χ f z = S := by
  refine ⟨C.filter fun a => (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B) ∈ S,
    fun a ha => (Finset.mem_filter.mp ha).1, ?_⟩
  ext v
  unfold pf
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2
  · intro hv
    have hv' := hS hv
    unfold pf at hv'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv'
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hv⟩, rfl⟩

theorem mem_filter_any {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p inst s x

theorem mem_image_any {α β : Type*} {inst : DecidableEq β} {f : α → β} {s : Finset α} {y : β} :
    y ∈ @Finset.image α β inst f s ↔ ∃ x ∈ s, f x = y := @Finset.mem_image α β inst f s y

theorem mem_univ_any {α : Type*} {inst : Fintype α} (x : α) : x ∈ @Finset.univ α inst := @Finset.mem_univ α inst x

end Proof

end P1FCP
