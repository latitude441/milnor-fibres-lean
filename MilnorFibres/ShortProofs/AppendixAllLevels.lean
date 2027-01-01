/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.AllLevelsLoops
public import MilnorFibres.ShortProofs.AllLevelsProjection

@[expose] public section

/-!
# The lemmas of Appendix A for every level `m ≥ 1`

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Appendix A. The print says `m ≥ 1`; the theorems `MilnorFibres.PeriodAppendix.*` have the hypothesis `2 ≤ m`.
Each theorem here is that statement, word for word, with `1 ≤ m` in the place of `2 ≤ m`. All other words are the same.

HAND PROOF, IN GENERAL. The printed proofs do not use `m ≥ 2`. In the Lean proofs for `m ≥ 2` the hypothesis `2 ≤ m` occurs at three places.
(a) `2h + 2 ≤ D`, for a window that holds two lifts at once. At `m = 1` only `h + 2 ≤ D` holds, and it is enough, because the two lifts are in one window of length `h + 1` (`K1.VIII11M.two_h`).
(b) The ring of the facets round a cone of codimension two, and the walk from a facet to its image. At `m = 1` they stay in the first window and end with the last step.
(c) The existence of the period map. For `m ≥ 1` it is `K1.Z3Per.per_ex`.
All other steps are the same proof terms with `1 ≤ m`; the kernel has checked each of them again.

FIDELITY. The differences from the print are those that are listed for these theorems in `MilnorFibres/CORRESPONDENCE.md`, and no others: a vertex is a class of pairs (place, vector), `V_ℂ` is the space of the pairs `(x, y) = x + iy`. No cited hypothesis.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace AllLevels
open MilnorFibres.PeriodAppendix hiding local_fans wall_roots mirror_criterion flat_chart tilt_flat full_period_map complex_structure quotient_projective


section
open F16 PLZ5
open FUSSPL VIII11M FLATCHARTS
/-- **Lemma A.5 (lem:local) for every `m ≥ 1`.** WORDS. For each facet `A` the cones of the matrices `G^(A,B)` over all `B` linked with `A` are the maximal cones of a complete simplicial fan in `ℝ^A`, one for each `B`; the same for the matrices `H^(A,B)` over all `A` linked with a fixed `B`.
HAND PROOF. The printed proof. It uses the complete doubled fan, fact (F2) and the sign rule (F4). They hold for each `m ≥ 1`: the lifts that occur lie in one window, for which `h + 2 ≤ D` is enough.
FIDELITY. The statement `MilnorFibres.PeriodAppendix.local_fans` with `1 ≤ m`; see the head of the file. -/
theorem local_fans {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∀ A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m →
      MaxOfFan {T : Set (A → ℝ) | ∃ A', LK χ st m A A' ∧ T = CG χ st m A A'} ∧
      ∀ A' A'', LK χ st m A A' → LK χ st m A A'' → CG χ st m A A' = CG χ st m A A'' → A' = A'') ∧
    ∀ A' : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m →
      MaxOfFan {T : Set (A' → ℝ) | ∃ A, LK χ st m A A' ∧ T = CH χ st m A A'} ∧
      ∀ A A'', LK χ st m A A' → LK χ st m A'' A' → CH χ st m A A' = CH χ st m A'' A' → A = A'' :=
  LV1.MilnorFibres.PeriodAppendix.local_fans cs hM χ m hm2 st hst
end

section
open F16 PLZ5
open FUSSPL VIII11M FLATCHARTS
/-- **Lemma A.8 (lem:wallroot) for every `m ≥ 1`.** WORDS. For a facet `A` and `v ∈ A` the hyperplane spanned by the vectors of the other vertices is a mirror of `W`; the wall vectors of the different `v` are linearly independent.
HAND PROOF. The printed proof: the group element that carries the facet to a window that starts with the vertex carries the wall to a simple mirror. It has no condition on `m` besides `m ≥ 1`.
FIDELITY. The statement `MilnorFibres.PeriodAppendix.wall_roots` with `1 ≤ m`; see the head of the file. -/
theorem wall_roots {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (hA : (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m) :
    (∀ v ∈ A, ∃ b, IsRoot cs b ∧ WallVec M A v b) ∧
    ∀ b : A → (B →₀ ℝ), (∀ v : A, WallVec M A v (b v)) → LinearIndependent ℝ b :=
  LV1.MilnorFibres.PeriodAppendix.wall_roots cs hM χ m hm2 st hst A hA
end

section
open F16 PLZ5
open FUSSPL VIII11M FLATCHARTS
/-- **Lemma A.9 (lem:mirror) for every `m ≥ 1`.** WORDS. A point `z` of `St(A)` is on the mirror of the wall of `a` if `ψ_a(z) = 0` and `Im Q^A_a(z) = 0`; each point on a mirror has such an `A` and `a`; the same for the second parts.
HAND PROOF. The printed proof. For `m = 1` the ring of the facets round the first facet `C` without `v_k` stays in the first window: its labels are the pairs of the times `-1` and `0`, and the element that closes the ring is `g₁ s_k`. The facet of the wall with the numbers `Γ` is the last one of the walk (`p = m`).
FIDELITY. The statement `MilnorFibres.PeriodAppendix.mirror_criterion` with `1 ≤ m`; see the head of the file. -/
theorem mirror_criterion {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    (∀ A, z ∈ Stc χ st m A → ∀ a ∈ A, psiV χ st m z a = 0 → (QU χ st m A z a).im = 0 → (∃ b, IsRoot cs b ∧ WallVec M A a b) ∧ ∀ b, WallVec M A a b → OnM M b z) ∧
    ((∃ b, IsRoot cs b ∧ OnM M b z) → ∃ A, z ∈ Stc χ st m A ∧ ∃ a ∈ A, psiV χ st m z a = 0 ∧ (QU χ st m A z a).im = 0) ∧
    (∀ A', z ∈ Std χ st m A' → ∀ a ∈ A', phiV χ st m z a = 0 → (QL χ st m A' z a).re = 0 → (∃ b, IsRoot cs b ∧ WallVec M A' a b) ∧ ∀ b, WallVec M A' a b → OnM M b z) ∧
    ((∃ b, IsRoot cs b ∧ OnM M b z) → ∃ A', z ∈ Std χ st m A' ∧ ∃ a ∈ A', phiV χ st m z a = 0 ∧ (QL χ st m A' z a).re = 0) :=
  LV1.MilnorFibres.PeriodAppendix.mirror_criterion cs hM χ m hm2 st hst z
end

section
open F16 PLZ5
open FUSSPL VIII11M FLATCHARTS
open Topology
attribute [local instance] vtop
/-- **Lemma A.10 (lem:flatchart) for every `m ≥ 1`.** WORDS. The maps `Q^A` near a point outside the mirrors differ by real invertible matrices and give one chart `e`, which is unique near the point.
HAND PROOF. The printed proof: across a wall `Q^A` and `Q^A₁` are related by the wall relation of (F3), and round a cone of codimension two by the ring of A.9, which has no `m ≥ 2` in it (see A.9).
FIDELITY. The statement `MilnorFibres.PeriodAppendix.flat_chart` with `1 ≤ m`; see the head of the file. -/
theorem flat_chart {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∀ z₀, ∀ A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m → (∀ a ∈ A, 0 < psiV χ st m z₀ a) → ¬ OnMir cs z₀) ∧
    ∀ z₀, ¬ OnMir cs z₀ → ∀ As, z₀ ∈ Stc χ st m As →
      ∃ T : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ,
        (∀ A, z₀ ∈ Stc χ st m A → ∃ S : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ,
          (∀ a' ∈ As, ∑ a ∈ A, T A a' a * S a a' = 1) ∧ (∀ a' ∈ As, ∀ a'' ∈ As, a' ≠ a'' → ∑ a ∈ A, T A a' a * S a a'' = 0) ∧
          (∀ a ∈ A, ∑ a' ∈ As, S a a' * T A a' a = 1) ∧ ∀ a ∈ A, ∀ a₁ ∈ A, a ≠ a₁ → ∑ a' ∈ As, S a a' * T A a' a₁ = 0) ∧
        ∃ e : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (As → ℂ), z₀ ∈ e.source ∧
          (∀ z ∈ e.source, (∃ A, z ∈ Stc χ st m A) ∧ ∀ A, z ∈ Stc χ st m A → z₀ ∈ Stc χ st m A) ∧
          (∀ z ∈ e.source, z ∈ Stc χ st m As → ∀ a' : As, e z a' = QU χ st m As z a') ∧
          (∀ A, z₀ ∈ Stc χ st m A → ∀ z ∈ e.source, z ∈ Stc χ st m A → ∀ a' : As, e z a' = ∑ a ∈ A, (T A a' a : ℂ) * QU χ st m A z a) ∧
          (∀ z z', psiV χ st m z = psiV χ st m z' → ∀ a' : As, (e z a').re = (e z' a').re) ∧ (∀ z z', phiV χ st m z = phiV χ st m z' → ∀ a' : As, (e z a').im = (e z' a').im) ∧
          ∀ Q' : ((B →₀ ℝ) × (B →₀ ℝ)) → As → ℂ, (∀ᶠ z in 𝓝 z₀, z ∈ Stc χ st m As → ∀ a' : As, Q' z a' = QU χ st m As z a') →
            (∀ A, z₀ ∈ Stc χ st m A → ∃ T' : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ, ∀ᶠ z in 𝓝 z₀, z ∈ Stc χ st m A → ∀ a' : As, Q' z a' = ∑ a ∈ A, (T' a' a : ℂ) * QU χ st m A z a) →
            ∀ᶠ z in 𝓝 z₀, Q' z = e z :=
  LV1.MilnorFibres.PeriodAppendix.flat_chart cs hM χ m hm2 st hst
end

section
open F16 PLZ5
open FUSSPL VIII11M FLATCHARTS
open Topology Filter
open F16 CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open CONFN ENDN EXTENDM
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
/-- **Lemma A.11 (lem:tilt) for every `m ≥ 1`.** WORDS. There is exactly one flow `ϱ` as in (A.4). For each `z` there is an `A` with `Im Q^A ≥ 0` at the vertices with `ψ = 0`; for small `ε > 0` the support `E` of `ϱ(-ε) z` spans the flat of `z`, and its dimension is the number of the elements of `E`.
HAND PROOF. The printed proof; the facts on the charts are A.9 and A.10 for `m ≥ 1`.
FIDELITY. The statement `MilnorFibres.PeriodAppendix.tilt_flat` with `1 ≤ m`; see the head of the file. -/
theorem tilt_flat {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∃! ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro) ∧
    ∀ ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro → ∀ z : (B →₀ ℝ) × (B →₀ ℝ),
      (∃ A, z ∈ Stc χ st m A ∧ ∀ x ∈ A, psiV χ st m z x = 0 → 0 ≤ (QU χ st m A z x).im) ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ E : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (∀ v, v ∈ E ↔ psiV χ st m (ro (-ε) z) v ≠ 0) ∧
        (∀ A₁, ro (-ε) z ∈ Stc χ st m A₁ → ∀ x ∈ A₁, x ∉ E → QU χ st m A₁ (ro (-ε) z) x = 0) ∧
        FlatOf cs z = SpanY E ∧ Module.finrank ℝ (FlatOf cs z) = E.card ∧ (E = ∅ → z = 0) :=
  LV1.MilnorFibres.PeriodAppendix.tilt_flat cs hM χ m hm2 st hst
end

section
open F16 PLZ5
open FUSSPL VIII11M FLATCHARTS
open Topology Filter
open F16 CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open CONFN ENDN EXTENDM
open ODDPLAN (uS)
open CLHREAL (wC)
open Set (Icc)
local notation "I" => unitInterval
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
/-- **Proposition A.13 (prop:full) for every `m ≥ 1`.** WORDS. There is a homeomorphism `Ψ` with `Ψ(0) = 0` and `Ψ(C) = C` that commutes with `W`, conjugation and `ζ`, is homogeneous, turns the flow into the multiplication by `e^(it)`, satisfies `q_j ∘ Ψ = Q_j` on `C`, and carries the loops `T_j` to the loops `T_j`, for both signs.
HAND PROOF. The printed induction. At `m = 1` the path from `C` to `ζ^(-m) C` has one step, so the facet in which it ends (`p = m`) is reached by the last step; the bound that is used is `h + 2 ≤ D`. The existence of the package for each `m ≥ 1` is `K1.Z3Per.per_ex`.
FIDELITY. The statement `MilnorFibres.PeriodAppendix.full_period_map` with `1 ≤ m`; see the head of the file. -/
theorem full_period_map {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∃! ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro) ∧
    ∀ ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro →
    ∃ Ψ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), FullSt cs χ m st ro Ψ ∧
      (∃ p : B → (B → ℂ) → ℂ, PNorm cs χ m (fun z => vc cs (toVC cs (Ψ z))) p ∧ ∀ z, Cham M z → ∀ l, QC χ m false z l = uS χ m l * p l (vc cs (toVC cs (Ψ z)))) ∧
      ∀ (σ : Bool) (j : B) (x : B → ℝ), (∀ l, l ≠ j → 0 < x l) → ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ∃ γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ), γ 0 = ZQ χ m σ (Function.update x j δ) 0 ∧ γ ((m + 1) * Real.pi + 1) = FUSSRAY.wL cs (cs.simple j) (γ 0) ∧ IsLoop cs χ st m j (fun t => γ (t * ((m + 1) * Real.pi))) ∧
          (∀ φ ∈ Icc ((m + 1) * Real.pi) ((m + 1) * Real.pi + 1), Inn χ st m (OF cs χ st m) (FUSSRAY.wL cs (cs.simple j) (γ φ))) ∧
          ∃ (a b a' b' : Rg cs) (κ : Path a b) (g : Path a a') (κ' : Path a' b') (h : Path b b'),
            (∀ t : I, (κ t).1 = vc cs (toVC cs (Ψ (ZQ χ m σ (Function.update x j δ) (t * m))))) ∧ (∀ t : I, (g t).1 = vc cs (toVC cs (Ψ (γ (t * ((m + 1) * Real.pi + 1)))))) ∧ (∀ t : I, (κ' t).1 = wC cs (cs.simple j) (κ t).1) ∧
            (∀ t : I, (h t).1 = zq χ m σ • hf M j (vc cs (toVC cs (Ψ (chP M (Function.update x j δ))))) t) ∧ ((κ.symm.trans g).trans κ').Homotopic h :=
  LV1.MilnorFibres.PeriodAppendix.full_period_map cs hM χ m hm2 st hst
end

section
open F16 PLZ5
open FUSSPL VIII11M FLATCHARTS
open Topology Filter LinearAlgebra.Projectivization
open F16 CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open CONFN ENDN EXTENDM
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
/-- **Proposition A.16 (prop:mfd) for every `m ≥ 1`.** WORDS. The space has exactly one complex structure for which the charts of A.10 are holomorphic outside the mirrors; `W`, the flow and `ζ` are biholomorphic, conjugation is antiholomorphic, and the space with it is `ℂ^n` with the linear action of `W`.
HAND PROOF. The printed proof from A.10, A.13 and A.14 for `m ≥ 1`.
FIDELITY. The statement `MilnorFibres.PeriodAppendix.complex_structure` with `1 ≤ m`; see the head of the file. -/
theorem complex_structure {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∃! ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro) ∧
    ∃ 𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
      IsCx cs χ st m 𝒜 ∧ (∀ 𝒜', IsCx cs χ st m 𝒜' → 𝒜' = 𝒜) ∧
      (∀ w, Hol 𝒜 (FUSSRAY.wL cs w)) ∧ (∀ ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro → ∀ t, Hol 𝒜 (ro t)) ∧ Hol 𝒜 (ze χ m) ∧ AHol 𝒜 (cjL B) ∧
      ∃ u : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ (B → ℂ), u 0 = 0 ∧ (∀ w z, u (FUSSRAY.wL cs w z) = LINEZ.gC cs w (u z)) ∧
        (∀ c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ), c ∈ 𝒜 ↔ (0 : ((B →₀ ℝ) × (B →₀ ℝ))) ∉ c.source ∧ ContDiffOn ℂ 1 (fun x => c (u.symm x)) (u.symm ⁻¹' c.source) ∧ ContDiffOn ℂ 1 (fun y => u (c.symm y)) c.target) ∧
        ∀ c, FlatCh cs χ st m c → ∀ z ∈ c.source, ∃ G, IsFramem cs χ m G (u z) ∧ ∃ (L L' : Matrix B B ℂ) (b b' : B → ℂ),
          (∀ᶠ x in 𝓝 (u z), c (u.symm x) = L.mulVec (G x) + b) ∧ ∀ᶠ x in 𝓝 (u z), G x = L'.mulVec (c (u.symm x)) + b' :=
  LV1.MilnorFibres.PeriodAppendix.complex_structure cs hM χ m hm2 st hst
end

section
open F16 PLZ5
open FUSSPL VIII11M FLATCHARTS
open Topology Filter LinearAlgebra.Projectivization
open F16 CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open CONFN ENDN EXTENDM
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
/-- **Lemma A.17 (lem:Pk) for every `m ≥ 1`.** WORDS. The flow and the radial action give an action of `ℂ^×` with finite stabilisers as printed; the quotient of the fixed space of a set of mirrors without `0` is a projective space, the sections of the bundles are those of `O(l)`, and the homogeneous functions of degree one are the linear ones.
HAND PROOF. The printed proof from A.13 and A.16 for `m ≥ 1`.
FIDELITY. The statement `MilnorFibres.PeriodAppendix.quotient_projective` with `1 ≤ m`; see the head of the file. -/
theorem quotient_projective {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∃! ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro) ∧ (∃! 𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)), IsCx cs χ st m 𝒜) ∧
    ∀ ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro → ∀ 𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)), IsCx cs χ st m 𝒜 →
      (∀ z, z ≠ 0 → ∀ t, stA χ m ro t z = z ↔ Complex.exp t = 1) ∧
      ∀ S : Set (B →₀ ℝ), (∀ b ∈ S, IsRoot cs b) →
        ∃ (u : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ (B → ℂ)) (h0 : u 0 = 0) (hu : ∀ b ∈ S, ∀ z, OnM M b z ↔ pr M b (u z) = 0), u0 u ∈ 𝒜 ∧ 𝒜 = At0 u ∧ (∀ t z, u (stA χ m ro t z) = Complex.exp t • u z) ∧
          Module.finrank ℂ (XC M S) = Module.finrank ℝ (XR M S) ∧
          (∃ e : Quot (OrbR S χ m ro) ≃ₜ ℙ ℂ (XC M S), (∀ z : XMo M S, e (Quot.mk _ z) = Projectivization.mk ℂ (uX S u h0 hu z).1 (uX S u h0 hu z).2) ∧
            ∀ (l : ℤ) (U : Set (ℙ ℂ (XC M S))), IsOpen U → ∀ f : XMo M S → ℂ, SecB 𝒜 S χ m ro l (e ⁻¹' U) f ↔ SecP l U (exF S u h0 hu f)) ∧
          ∀ f : XMo M S → ℂ, (DifferentiableOn ℂ (exF S u h0 hu f) {0}ᶜ ∧ ∀ (t : ℂ) (z z' : XMo M S), z'.1 = stA χ m ro t z.1 → f z' = Complex.exp t * f z) ↔ ∃ ℓ : XC M S →ₗ[ℂ] ℂ, ∀ z, f z = ℓ (uX S u h0 hu z).1 :=
  LV1.MilnorFibres.PeriodAppendix.quotient_projective cs hM χ m hm2 st hst
end
end AllLevels
end
