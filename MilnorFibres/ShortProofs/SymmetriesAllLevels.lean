/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorSteps.FlatSpan
import all Library.MilnorSteps.IsRootOf
import all Library.MilnorSteps.Tilt
import all Library.MilnorTools.ConeClosed
import all Library.MilnorTools.FrameSymm
import all Library.MilnorTools.PerRegOfHolFormm
import all Library.MilnorTools.PeriodOdd
import all Library.MilnorTools.PfSum
import all Library.MilnorTools.ReDual
import all Library.MilnorTools.WaRmFix
import all MilnorFibres.ShortProofs.ChartContinuation
import all MilnorFibres.ShortProofs.FlatSymmetries
import all MilnorFibres.ShortProofs.ShearMirrors
import all MilnorFibres.ShortProofs.ShearProduct
import all MilnorFibres.ShortProofs.Translations
public import MilnorFibres.ShortProofs.FanFactsAllLevels
public import MilnorFibres.ShortProofs.RotationAllLevels
public import MilnorFibres.ShortProofs.ShearProduct
public import MilnorFibres.ShortProofs.ChartContinuation

@[expose] public section

/-!
# Section A.6 for every level `m ≥ 1`: shears, rotations and translations

SOURCE. The paper on cluster parking complexes and Milnor fibres of reflection groups, Section A.6, the paragraphs "Shears and rotations" and "Translations". The appendix is for every `m ≥ 1`. The printed text is in the heads of the files `ShearProduct`, `ShearMirrors`, `FlatSymmetries`, `ChartContinuation` and `Translations`, which have the theorems for `m ≥ 2`.

HAND PROOF. The arguments are those of the five files; none of them uses more of the level than the facts below, and these hold for each `m ≥ 1`.
1. The input. The linked pairs give a complete simplicial fan with the matrices `G` and `H`, the maps `Q^A : St(A) → (ℝ_≥0 + iℝ)^A` and `Q_(B) : St'(B) → (ℝ + iℝ_≥0)^B` are homeomorphisms, two facets at one point are joined by changes of the chart at coordinates with real part `0`, the period map is a homeomorphism with the properties of Theorem 3.5, and the flat charts exist (`K1.FLATCHARTS`, `K1.EXTENDM`, `LV1.MPO.period`).
2. Shears. `σ'_t(z)` is the point of `St(A)` with `Q^A(σ'_t z) = Q^A(z) + it Re Q^A(z)`. In a change of the chart at `a` we have `Re Q^A(z)_a = 0`, so `Q^A_a` does not change, the change is real linear, and the definition does not depend on `A`. There are finitely many closed stars, so `σ'` is continuous. `σ_t = ζ⁻¹σ'_(-t)ζ` is the same for `Q_(B)` and the imaginary part. Both commute with `W`, because `Q^(wA)(wz) = Q^A(z)`, and a mirror is the fixed set of a reflection, so both keep the mirrors.
3. Rotations. With the period map `Φ` put `ϱ_t = Φ ∘ e^(it/κ) ∘ Φ⁻¹`, `κ = D/2`. This is a one-parameter group with the listed properties, and there is only one. After `Φ` the flat charts are solutions of a linear system that is invariant under scalars, so `ϱ_t` is complex linear in flat charts. The equation of Euler gives `Q(ϱ_t z) = e^(it) Q(z)` for short times, and the times for which the continuation exists are an open and closed set.
4. The product. For small parameters the relations of the real 2 by 2 matrices hold inside one star, by Lemma A.11 (a facet at `z` on which small shears of one sign stay). The set of the parameters `T = tan(t/2)` for which `ϱ_t = σ_(-T) σ'_(sin t) σ_(-T)` holds at a point is open and closed in `ℝ`, so it is everything.
5. Translations. `τ_u(z)` is the point of `St(A)` with `Q^A = Q^A(z) + u`. In a change of the chart at `a` we have `ψ_a(z) = 0`, so `a ∉ A_0` and `u_a = 0`, and the definition does not depend on `A`. The inverse is `τ_(-u)`. In flat charts `τ_u` has at each point near a regular point one of finitely many affine maps, and finitely many holomorphic functions with a continuous choice between them are one function, so one affine map serves.
The command `port_level` takes the proofs for `m ≥ 2`, puts the facts of 1 for `m ≥ 1` in the place of those for `m ≥ 2`, and proves again by arithmetic the few small steps that name the bound. The kernel checks each new proof.

FIDELITY. The seven statements are those of `ShearProduct.shear_product`, `ShearMirrors.shears_keep`, `ShearMirrors.rotation_group`, `FlatSymmetries.rotation_continued`, `ChartContinuation.continued_chart`, `Translations.translations` and `FlatSymmetries.translation_affine`, word for word, with `1 ≤ m` in the place of `2 ≤ m`; the variables of the sections are written out. `W` is any finite irreducible Coxeter group, `χ` any two-colouring, `D = m · χ.order + 2`, `st` is the map `i ↦ i*`, given by its defining property.
A point of `𝓜` is a pair (real part, imaginary part) of vectors of `V`. `Stc χ st m A` is `St(A)`, `Std χ st m B` is `St'(B)`, `QU χ st m A z` is `Q^A(z)`, `QL χ st m B z` is `Q_(B)(z)`, `ze χ m` is the multiplication by `ζ`, `FUSSRAY.wL cs w` the action of `w`, `OnM M b z` says that `z` is on the mirror of the root `b`, `OnMir cs z` that `z` is on some mirror. `IsShearR` is the family `σ'` with its printed formula, the group law and the continuity. `IsRot` lists the printed properties of `ϱ`: one-parameter group of homeomorphisms, (A.15), commutes with `W` and with scaling, keeps the mirrors, the rule for the conjugation, `ϱ_(π/2) = ζ`. `FCh χ st m z₀ c`: `c` is a flat chart at `z₀`. `Tr χ st m A₀ u` is the open set of the paragraph on translations, and `u` is `0` outside `A₀`.
The text of the section needs the seven theorems together: a single one states a part only. The proof of the product formula differs from the print: the print follows the flat functions along paths in `𝓜°`, the proof here compares the product with the group that the period map gives. No cited theorem.
-/
set_option autoImplicit false
-- No time limit in this file: `port_level` rewrites long proof terms, and the kernel checks each result.
set_option maxHeartbeats 0
set_option maxRecDepth 100000
port_level MilnorFibres.ShearProduct.shear_product MilnorFibres.Translations.translations MilnorFibres.ShearMirrors.shears_keep MilnorFibres.ShearMirrors.rotation_group MilnorFibres.FlatSymmetries.translation_affine MilnorFibres.FlatSymmetries.rotation_continued MilnorFibres.ChartContinuation.continued_chart

noncomputable section
namespace MilnorFibres.SymmetriesAllLevels
open Topology Filter
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM PLZ5
open MilnorFibres.ShearProduct (IsShearR)
open MilnorFibres.Translations (Tr)
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- **The shears `σ'`, `σ`, and the rotation as a product of three shears, every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem shear_product_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    -- there is exactly one family `σ'` of homeomorphisms with the printed property, and it is a continuous one-parameter group
    ∃ S : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsShearR cs χ st m S ∧
      (∀ S' : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) → ((B →₀ ℝ) × (B →₀ ℝ)), (∀ (t : ℝ) A z, z ∈ Stc χ st m A → S' t z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (S' t z) a = QU χ st m A z a + Complex.I * t * (QU χ st m A z a).re) → ∀ t z, S' t z = S t z) ∧
      -- `σ_t = ζ⁻¹ σ'_(-t) ζ`, again homeomorphisms, with `Q_(B)(σ_t z) = Q_(B)(z) + t Im Q_(B)(z)`
      ∃ Sd : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), (∀ t z, ze χ m (Sd t z) = S (-t) (ze χ m z)) ∧ Function.Injective (ze χ m : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) ∧
        (∀ (t : ℝ) A' z, z ∈ Std χ st m A' → Sd t z ∈ Std χ st m A' ∧ ∀ b ∈ A', QL χ st m A' (Sd t z) b = QL χ st m A' z b + t * (QL χ st m A' z b).im) ∧
        -- and `ϱ_t = σ_(-tan(t/2)) σ'_(sin t) σ_(-tan(t/2))` for `|t| < π`, for the group of rotations `ϱ` of the fan
        ∀ ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro → ∀ t : ℝ, |t| < Real.pi → ∀ z,
          ro t z = Sd (-Real.tan (t / 2)) (S (Real.sin t) (Sd (-Real.tan (t / 2)) z)) :=
  LV1.MilnorFibres.ShearProduct.shear_product cs hM χ m hm st hst

/-- **The shears commute with `W` and keep each mirror, every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem shears_keep_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (S Sd : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)))
    -- `Q^A(σ'_t z) = Q^A(z) + i t Re Q^A(z)` for each facet `A` at `z`
    (hS : ∀ (t : ℝ) A z, z ∈ Stc χ st m A → S t z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (S t z) a = QU χ st m A z a + Complex.I * t * (QU χ st m A z a).re)
    -- `ζ σ_t = σ'_(-t) ζ`
    (hSd : ∀ t z, ze χ m (Sd t z) = S (-t) (ze χ m z)) :
    ∀ t : ℝ, ((∀ (w : W) z, S t (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (S t z)) ∧ ∀ b, IsRoot cs b → ∀ z, OnM M b (S t z) ↔ OnM M b z) ∧
      (∀ (w : W) z, Sd t (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (Sd t z)) ∧ ∀ b, IsRoot cs b → ∀ z, OnM M b (Sd t z) ↔ OnM M b z :=
  LV1.MilnorFibres.ShearMirrors.shears_keep cs hM χ m hm st hst S Sd hS hSd

/-- **There is exactly one group of rotations, and it is holomorphic on the regular part, every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem rotation_group_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∃! ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro) ∧
    ∀ ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro → ∀ (t : ℝ) z₀, ¬ OnMir cs z₀ →
      ¬ OnMir cs (ro t z₀) ∧ ∃ c c' : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ), FCh χ st m z₀ c ∧ FCh χ st m (ro t z₀) c' ∧
        ∃ L : (B → ℂ) →ₗ[ℂ] (B → ℂ), ∀ᶠ z in 𝓝 z₀, z ∈ c.source ∧ ro t z ∈ c'.source ∧ c' (ro t z) = L (c z) :=
  LV1.MilnorFibres.ShearMirrors.rotation_group cs hM χ m hm st hst

/-- **`Q(ϱ_t z) = e^(it) Q(z)` along each continuation of `Q`, every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem rotation_continued_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    {ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ))} (hR : IsRot cs χ st m ro) {z₀ : (B →₀ ℝ) × (B →₀ ℝ)} (hz : ¬ OnMir cs z₀)
    (c : ℝ → OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) (hc : ∀ s, FCh χ st m (ro s z₀) (c s)) (hcc : ∀ s, ∀ᶠ s' in 𝓝 s, ∀ᶠ z in 𝓝 (ro s' z₀), c s' z = c s z) :
    ∀ t : ℝ, c t (ro t z₀) = Complex.exp ((t : ℂ) * Complex.I) • c 0 z₀ :=
  LV1.MilnorFibres.FlatSymmetries.rotation_continued hM χ hm hst hR hz c hc hcc

/-- **The continuation of `Q` along the rotations exists, every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem continued_chart_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    {ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ))} (hR : IsRot cs χ st m ro) {z₀ : (B →₀ ℝ) × (B →₀ ℝ)} (hz : ¬ OnMir cs z₀) {c₀ : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)} (h₀ : FCh χ st m z₀ c₀) :
    ∃ c : ℝ → OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ), (∀ᶠ z in 𝓝 z₀, c 0 z = c₀ z) ∧ (∀ s, FCh χ st m (ro s z₀) (c s)) ∧ (∀ s, ∀ᶠ s' in 𝓝 s, ∀ᶠ z in 𝓝 (ro s' z₀), c s' z = c s z) ∧
      ∀ t : ℝ, c t (ro t z₀) = Complex.exp ((t : ℂ) * Complex.I) • c₀ z₀ :=
  LV1.MilnorFibres.ChartContinuation.continued_chart hM χ hm hst hR hz h₀

/-- **The translations `τ_u`, every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem translations_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {A₀ : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {u : Set ((ℤ × B) × (B →₀ ℝ)) → ℂ} (hu : ∀ a, a ∉ A₀ → u a = 0) :
    IsOpen (Tr χ st m A₀ u) ∧ ∃ τ : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) ((B →₀ ℝ) × (B →₀ ℝ)), τ.source = Tr χ st m A₀ u ∧ τ.target = Tr χ st m A₀ (-u) ∧
    ∀ z ∈ Tr χ st m A₀ u,
      (∀ A, z ∈ Stc χ st m A → A₀ ⊆ A) ∧
      (∀ A, (τ z ∈ Stc χ st m A ↔ z ∈ Stc χ st m A) ∧ (z ∈ Stc χ st m A → ∀ a ∈ A, QU χ st m A (τ z) a = QU χ st m A z a + u a)) ∧
      (∀ z' A, z ∈ Stc χ st m A → z' ∈ Stc χ st m A → (∀ a ∈ A, QU χ st m A z' a = QU χ st m A z a + u a) → z' = τ z) ∧
      (∀ b, IsRoot cs b → (OnM M b (τ z) ↔ OnM M b z)) ∧
      (∀ w : W, (∀ a ∈ A₀, Wa cs w a = a) → FUSSRAY.wL cs w z ∈ Tr χ st m A₀ u ∧ τ (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (τ z)) ∧
      Aff χ st m τ z :=
  LV1.MilnorFibres.Translations.translations hM χ hm hst hu

/-- **The translations are affine in the flat functions, every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem translation_affine_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {A₀ : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {u : Set ((ℤ × B) × (B →₀ ℝ)) → ℂ}
    (hu : ∀ a, a ∉ A₀ → u a = 0) (τ : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ))
    (hτ : ∀ z ∈ Tr χ st m A₀ u, ∀ A, z ∈ Stc χ st m A → τ z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (τ z) a = QU χ st m A z a + u a) :
    ∀ z₀ ∈ Tr χ st m A₀ u, ¬ OnMir cs z₀ → ¬ OnMir cs (τ z₀) ∧ (∃ c, FCh χ st m z₀ c) ∧ (∃ c', FCh χ st m (τ z₀) c') ∧
      ∀ c c' : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ), FCh χ st m z₀ c → FCh χ st m (τ z₀) c' →
        ∃ (L : (B → ℂ) →ₗ[ℂ] (B → ℂ)) (b : B → ℂ), ∀ᶠ z in 𝓝 z₀, z ∈ c.source ∧ τ z ∈ c'.source ∧ c' (τ z) = L (c z) + b :=
  LV1.MilnorFibres.FlatSymmetries.translation_affine hM χ hm hst hu τ hτ

end MilnorFibres.SymmetriesAllLevels
end
