/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step44.Basic
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step16.CpfApi
public import Library.ParkingComplex.Step16.RkVertex
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step30.Main
public import Library.ParkingComplex.Step32.Main

@[expose] public section

/-!
# Roots, levels and vertices of `CPF(W)`: the statements that this folder uses

HAND PROOF. Most statements repeat earlier files for the definitions of this folder: the sum formula
for the class products, `x_a - c x_a = a`, the formulas for `x_(c_e v)`, the maps `R` and `S` as
`τ_+ τ_-` and `τ_+`, and the properties of compatibility: symmetric, invariant under `R`, `S` and `S
R`, `-α_i` is compatible with a positive root `β` exactly when `β_i = 0`, and two negative simple
roots are compatible.

The other statements write out definitions. A set is a face of `CPF(W)` exactly when for some face
`f` of the cluster complex and one `u ∈ W` its vertices are the pairs `(a, u x_a)`, `a ∈ f`. The
level `0` is the set of the negatives of the white simple roots and the level `1` is the set of the
black simple roots. The level factor of one root is its reflection when the root is in the level,
and `1` when it is not.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F44

namespace Bridge

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def to20 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F20.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def to30 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F30.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def to32 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F32.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem exists_fundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, ∀ i j,
      F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 :=
  F20.Glue.exists_isFundamentalWeights cs

/-- THE CLASS FORMULA: `σ(c_e) v = v - Σ_{colour i = e} 2 B(α_i, v) α_i`. -/
theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F20.Glue.prod_apply cs (to20 χ) b v

/-- A class product is an involution: `c_e c_e = 1`. -/
theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 :=
  F20.Glue.prod_mul_self cs (to20 χ) b

theorem xv_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  (F16.one_sub_cox_bijective cs χ).2 a

/-- `x_a = y` iff `y - c y = a` (`1 - σ(c)` is injective). -/
theorem xv_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a y : B →₀ ℝ) :
    xv χ a = y ↔ y - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y = a :=
  F20.Glue.xv_eq_iff cs (to20 χ) a y

theorem x_comm [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
        -F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v) ∧
      xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
        -F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true * χ.prod false)
          (xv χ v) :=
  F30.x_comm cs (to30 χ) v

theorem rphi_bijOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) :=
  (F32.tau_aPos cs (to32 χ)).2

theorem sphi_eq_tau [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Sphi χ a = F32.tauC (to32 χ) true a :=
  (F20.tau_eq cs (to20 χ)).1 a

theorem srphi_eq_tau [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : Sphi χ (Rphi χ a) = F32.tauC (to32 χ) false a :=
  (F20.tau_eq cs (to20 χ)).2.2.1 a ha

/-- `S` maps `Φ_{≥-1}` into itself. -/
theorem sphi_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : Sphi χ a ∈ aPos cs := by
  rw [sphi_eq_tau cs χ a]
  exact (F32.tau_aPos cs (to32 χ)).1 true a ha

/-- `S` is an involution of `Φ_{≥-1}`. -/
theorem sphi_sphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : Sphi χ (Sphi χ a) = a := by
  rw [sphi_eq_tau cs χ (Sphi χ a), sphi_eq_tau cs χ a]
  exact (F20.tau_eq cs (to20 χ)).2.2.2 true a ha

/-- `S R` maps `Φ_{≥-1}` into itself. -/
theorem srphi_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : Sphi χ (Rphi χ a) ∈ aPos cs :=
  sphi_mem_aPos cs χ ((rphi_bijOn cs χ).mapsTo ha)

/-- `S R` is an involution of `Φ_{≥-1}`. -/
theorem srphi_srphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : Sphi χ (Rphi χ (Sphi χ (Rphi χ a))) = a := by
  rw [srphi_eq_tau cs χ (srphi_mem_aPos cs χ ha), srphi_eq_tau cs χ ha]
  exact (F20.tau_eq cs (to20 χ)).2.2.2 false a ha

/-- `Compat` is symmetric on distinct almost positive roots. -/
theorem compat_symm [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) :
    Compat χ a b ↔ Compat χ b a :=
  ((F32.ifr22_fzDC cs hirr (to32 χ)).1 a ha b hb hab).1

/-- `Compat` is `R`-invariant on distinct almost positive roots. -/
theorem compat_rphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) :
    Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b :=
  ((F32.ifr22_fzDC cs hirr (to32 χ)).1 a ha b hb hab).2.1

/-- `Compat` is `S`-invariant (`S = τ_b`) on distinct almost positive roots. -/
theorem compat_sphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) :
    Compat χ (Sphi χ a) (Sphi χ b) ↔ Compat χ a b := by
  rw [sphi_eq_tau cs χ a, sphi_eq_tau cs χ b]
  exact ((F32.ifr22_fzDC cs hirr (to32 χ)).1 a ha b hb hab).2.2.1 true

/-- `Compat` is `S R`-invariant (`S R = τ_w` on `Φ_{≥-1}`) on distinct almost positive roots. -/
theorem compat_srphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) :
    Compat χ (Sphi χ (Rphi χ a)) (Sphi χ (Rphi χ b)) ↔ Compat χ a b := by
  rw [srphi_eq_tau cs χ ha, srphi_eq_tau cs χ hb]
  exact ((F32.ifr22_fzDC cs hirr (to32 χ)).1 a ha b hb hab).2.2.1 false

/-- THE NEGATIVE-SIMPLE RULE: `Compat (-α_i) β ↔ β_i = 0` for a positive root `β`. -/
theorem compat_neg_simpleRoot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (i : B) {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) :
    Compat χ (-simpleRoot i) β ↔ β i = 0 :=
  (F32.ifr22_fzDC cs hirr (to32 χ)).2.1 i β hβ

/-- `-Π` is a cluster: distinct negative simple roots are compatible. -/
theorem compat_neg_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {i j : B} (hij : i ≠ j) : Compat χ (-simpleRoot i) (-simpleRoot j) :=
  (F32.ifr22_fzDC cs hirr (to32 χ)).2.2.1 i j hij

/-- No root is compatible with itself. -/
theorem not_compat_self [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (a : B →₀ ℝ) : ¬ Compat χ a a :=
  (F32.ifr22_fzDC cs hirr (to32 χ)).2.2.2 a

theorem mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i, a = -simpleRoot i :=
  F16.CpfApi.mem_aPos cs a

theorem singleton_mem_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : CPFVtx B) :
    {v} ∈ cpf cs χ ↔
      v.root ∈ aPos cs ∧ ∃ u : W, v.pt = F16.CoxeterSystem.geometricRepresentation cs u (xv χ v.root) :=
  F16.CpfApi.singleton_mem_cpf cs χ v

theorem cpf_isComplex [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    IsComplex (cpf cs χ) :=
  F16.CpfApi.cpf_isComplex cs χ

/-- Membership in `Γ` (D4). -/
theorem mem_gammaC_iff [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) :
    f ∈ gammaC χ ↔ f ⊆ aPos cs ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b :=
  F16.CpfApi.mem_gammaC_iff χ f

/-- Membership in `CPF` (D7): `s` is a face iff for some `f ∈ Γ` and ONE `u ∈ W` the vertices of `s` are exactly
the `(a, σ(u) x_a)`, `a ∈ f`. -/
theorem mem_cpf_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (CPFVtx B)) :
    s ∈ cpf cs χ ↔ ∃ f ∈ gammaC χ, ∃ u : W, ∀ v : CPFVtx B,
      v ∈ s ↔ ∃ a ∈ f, (⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B) = v :=
  F16.CpfApi.mem_cpf_iff cs χ s

/-- `S` on a vertex `(a, y)`, unfolded. -/
theorem Sx_mk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a y : B →₀ ℝ) :
    Sx χ (CPFVtx.mk a y) =
      CPFVtx.mk (Sphi χ a)
        (F16.CoxeterSystem.geometricRepresentation cs (chooseU χ a y * lam χ a) (xv χ (Sphi χ a))) :=
  rfl

/-- Level 0 is `-Π_w` (D5 at `i = 0`). -/
theorem mem_lev_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ 0 ↔ ∃ j, χ.colour j = false ∧ a = -simpleRoot j :=
  F16.RkVertex.mem_lev_zero χ a

/-- Level 1 is `Π_b` (D5 at `i = 1`). -/
theorem mem_lev_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ 1 ↔ ∃ j, χ.colour j = true ∧ a = simpleRoot j :=
  F16.RkVertex.mem_lev_one χ a

/-- `f_(n)` of the singleton face `{a}` when `a` lies in level `n`. -/
theorem lvlFactor_of_mem [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) (n : ℕ)
    (h : a ∈ lev χ n) : lvlFactor χ a n = rootRefl cs a :=
  F16.RkVertex.lvlFactor_of_mem χ a n h

/-- `f_(n)` of the singleton face `{a}` when `a` is not in level `n`. -/
theorem lvlFactor_of_not_mem [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ)
    (n : ℕ) (h : a ∉ lev χ n) : lvlFactor χ a n = 1 :=
  F16.RkVertex.lvlFactor_of_not_mem χ a n h

end Bridge

end F44
