/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NearOfBall
public import Library.MilnorTools.SumNonposZero
public import Library.MilnorTools.LamPolarNonneg
public import Library.MilnorTools.OmegaUnique
public import Library.MilnorTools.InvOfBase
public import Library.MilnorTools.GoodOfBig
public import Library.MilnorTools.WaRmFix
public import Library.MilnorTools.FlatHomeo
public import Library.MilnorTools.NamesUniq
public import Library.MilnorTools.LstFrom

@[expose] public section

/-!
# Stability conditions modulo twists and the regular orbit space, for `m ≥ 2`

HAND PROOF. A point of the space is a pair of vectors with coordinates `ψ` and `φ` on the vertices of a complete simplicial fan, and with a charge `Q_a` for each vertex `a` of a facet `A` at the point (real part `ψ_a`).
(1) `half_ex`, `half_uniq`: at a point off the mirrors there is exactly one facet `A` with all charges in the half-plane (`ψ_a > 0`, or `ψ_a = 0` and `Im Q_a < 0`). Move the point to `ψ - ε Im Q`; for small `ε > 0` it is in the open cone of such a facet (`lo_eps`), and in a complete fan a point is in at most one open cone. For the existence take a facet that occurs for arbitrarily small `ε`, and go to the limit. `off_of_half`: a point with such a facet is off the mirrors, because the condition goes along a gallery of the facets at the point.
(2) `flip_at`: if `ψ_a = 0` and `Im Q_a < 0`, the next flip at `a` gives another facet at the same point, and the charges change by the rule of the flip. `chart_near`, `chart_lab`: near a point, the charges at one facet are a chart, and the charges at the other facets are linear functions of them.
(3) `Inp` is the list of inputs on the category and on the fan. `bij_core`: send a stability condition with the simple objects `Y` to the point whose charges at the facet of `Y` are `-i Z(Y_j)`. A twist moves the point by an element of `W`, so there is a map of the quotients. It is one to one: if two points are in one orbit, (1) gives equal facets up to `W`, and an input gives a twist that takes one collection to the other. It is onto by (1) and the input that each facet occurs.
(4) `Inp.loc`: for `τ` near `σ` the simple objects of `τ` are reached from those of `σ` by forward tilts at objects whose charge at `σ` is on the boundary of the half-plane. By induction on the tilts, (2) follows them with next flips at the same point. So the image of `τ` has a representative near that of `σ`, in the same chart, with the charges of `τ`.
(5) `homeo_gen`: by (4) the map is, near `σ`, the composite of the charges of `Y`, the inverse of the chart of (2), and the quotient by `W`. The charges are a local homeomorphism on the stability conditions, and the other two maps are open and continuous. So the bijection of (3) is a homeomorphism, and it is unique.
(6) The input "equal places give a twist". Each label has a place with a time in `[0, L)`, and a tilt moves the time of one label up by at most `h`, modulo `L`, with `2h < L` (`Sys`). Do only the tilts that do not pass the end of the interval. The weight falls (`wt_lt`), so this stops (`nf_ex`). Two such tilts at different labels close to a square or to a pentagon, and the inequalities for the times show that all sides of the pentagon are allowed (`times`, `conf`). So the end is unique up to names (`nf_uniq`). As `m + 1` tilts at one label are the identity, every tilt keeps the end (`jn_f`), and all collections have one end. Two classes with equal places follow the same tilts to the same end, and tilts are one to one, so the classes are equal (`inj`).
(7) The category satisfies (6): `square`, `pentagon` compare the tilts at two labels, and `chain_twist` shows that `N - 1` tilts at one label are a spherical twist, with `N = m + 2`. On the fan, `cy_it` and `plcW` read the places and the times from the cycle of the facets around a ridge, and `symW` gives the action of `W`. `main` puts these inputs in (3) and (5), and `unitProof_HOMEON` adds the family of labelled facets from an earlier file.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.deprecated false

set_option linter.style.longLine false

set_option linter.unusedFintypeInType false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace HOMEON

open CategoryTheory SMCD DN FLATCHARTS

open F1 F16 FUSSPL VIII11M

section Stmt

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

attribute [local instance] vtop

/-- **`M°`**: the points of `V × V` that are on no mirror of `W`, with the topology of a subspace -/
abbrev Mo (cs : CoxeterSystem M W) : Type := {z : (B →₀ ℝ) × (B →₀ ℝ) // ¬ OnMir cs z}

theorem wL_one' (cs : CoxeterSystem M W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : FUSSRAY.wL cs 1 z = z := by
  unfold FUSSRAY.wL; simp only [LinearMap.prodMap_apply]; rw [rho_one, rho_one]

theorem wL_mul' (cs : CoxeterSystem M W) (a b : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : FUSSRAY.wL cs (a * b) z = FUSSRAY.wL cs a (FUSSRAY.wL cs b z) := by
  unfold FUSSRAY.wL; simp only [LinearMap.prodMap_apply]; rw [rho_mul, rho_mul]

/-- two points of `M°` in one orbit of `W`; `w` acts on both parts of `V × V` -/
def orbM (cs : CoxeterSystem M W) : Setoid (Mo cs) where
  r z z' := ∃ w : W, FUSSRAY.wL cs w z.1 = z'.1
  iseqv := ⟨fun z => ⟨1, wL_one' cs z.1⟩, fun {z z'} ⟨w, h⟩ => ⟨w⁻¹, by rw [← h, ← wL_mul', inv_mul_cancel, wL_one']⟩, fun {x y z} ⟨w, h⟩ ⟨w', h'⟩ => ⟨w' * w, by rw [wL_mul', h, h']⟩⟩

/-- **the space `M°/W`**, with the quotient topology -/
def MoW (cs : CoxeterSystem M W) : Type := Quotient (orbM cs)

instance (cs : CoxeterSystem M W) : TopologicalSpace (MoW cs) := inferInstanceAs (TopologicalSpace (Quotient (orbM cs)))

/-- the class of a point of `M°` -/
def cmo (cs : CoxeterSystem M W) (z : Mo cs) : MoW cs := Quotient.mk (orbM cs) z

/-- **the point of a stability condition in the chart of a labelled facet**: `z` is in `St(A)`, `A` the facet with the vertices `D i`, and `i Q^A(z)_(D i) = Z_σ(Y_i)` for each label `i` -/
def IsPt [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] {N : ℤ} (χ : Bicolouring cs) (st : B → B) (m : ℕ) (D : B → Set ((ℤ × B) × (B →₀ ℝ))) (σ : StabN B N) (Y : B → DQN B N) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Prop :=
  z ∈ Stc χ st m (CONFN.vs D) ∧ ∀ i, Complex.I * QU χ st m (CONFN.vs D) z (D i) = σ.Z (Y i)

/-- **`e` is a flat chart at `z₀` with the first chart `Q^As`** (`FLATCHARTS.FLAT4`, clause (b); its last part says that two such charts agree near `z₀`): on each star `St(A)` at `z₀` it is a constant real matrix times `Q^A`, and on `St(As)` it is `Q^As` -/
def IsFlat (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) (As : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (e : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (As → ℂ)) : Prop :=
  z₀ ∈ e.source ∧ (∀ z ∈ e.source, z ∈ Stc χ st m As → ∀ a : As, e z a = QU χ st m As z a) ∧
  ∀ A, z₀ ∈ Stc χ st m A → ∃ T : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ, ∀ z ∈ e.source, z ∈ Stc χ st m A → ∀ a' : As, e z a' = ∑ a ∈ A, (T a' a : ℂ) * QU χ st m A z a

theorem mem_vs (D : B → Set ((ℤ × B) × (B →₀ ℝ))) (i : B) : D i ∈ CONFN.vs D := by classical exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

end Stmt

open Filter Topology in
attribute [local instance] vtop in
def UNIT_HOMEON : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ (B W : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M →
    (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → VIII10C.IsOrient M → ∀ (χ : Bicolouring cs) (st : B → B),
    (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i)) → ∀ S : B → DQN B ((m : ℤ) + 2), HEARTN.Simples ((m : ℤ) + 2) B S →
    (∃ a, CONFN.Family χ st m S a) ∧ ∀ a, CONFN.Family χ st m S a →
    (∀ Y Y', Rch S Y → Rch S Y' → (∀ i, ∃ x y y', a Y i = cl χ st m x y ∧ a Y' i = cl χ st m x y') → ∃ Θ, KTWIST.TwGen (fun X => ∃ b : B, IsSimpleAtN ((m : ℤ) + 2) b X) Θ ∧ ∀ i, Nonempty (Θ.obj (Y i) ≅ Y' i)) ∧
    (∀ C, IsCl χ st m C → ∃ Y, Rch S Y ∧ C = {x | ∃ i y, a Y i = cl χ st m x y}) ∧
    ∃! Ω : StabBrN B ((m : ℤ) + 2) ≃ₜ MoW cs, ∀ (σ : StabN B ((m : ℤ) + 2)) (Y : B → DQN B ((m : ℤ) + 2)), Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) →
      (∃ z : Mo cs, IsPt χ st m (a Y) σ Y z.1) ∧ ∀ z : Mo cs, IsPt χ st m (a Y) σ Y z.1 → Ω (Quotient.mk'' σ) = cmo cs z ∧
        ∀ e, IsFlat χ st m z.1 (CONFN.vs (a Y)) e → ∀ᶠ τ in 𝓝 σ, ∃ z' : Mo cs, z'.1 ∈ e.source ∧ Ω (Quotient.mk'' τ) = cmo cs z' ∧ ∀ i, Complex.I * e z'.1 ⟨a Y i, mem_vs (a Y) i⟩ = τ.Z (Y i)

end HOMEON

section

namespace HOMEON

open FLATCHARTS FLATCHARTS.PM Filter Topology

section Fan

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

/-- `i Q^A(z)_a` is in the half-plane `0 ≤ arg < π` for each vertex `a` of `A` (the real part `ψ_a(z)` of `Q^A(z)_a` is always `≥ 0`) -/
def Lo (P : PM X E) (z : E) (A : Finset X) : Prop := ∀ a ∈ A, P.psi z a = 0 → P.im A z a < 0

/-- for small `ε > 0` all numbers `ψ_a - ε Im Q_a` are positive -/
theorem lo_eps {z : E} {A : Finset X} (h : Lo P z A) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a ∈ A, 0 < P.psi z a - ε * P.im A z a := by
  refine (Filter.eventually_all_finset A).2 fun a ha => ?_
  by_cases h0 : P.psi z a = 0
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have h1 := h a ha h0
    have h2 : (0:ℝ) < ε := hε
    rw [h0]; nlinarith
  · have h1 : 0 < P.psi z a := lt_of_le_of_ne (P.psi0 z a) (Ne.symm h0)
    have h2 : Tendsto (fun ε : ℝ => P.psi z a - ε * P.im A z a) (𝓝 0) (𝓝 (P.psi z a - 0 * P.im A z a)) := tendsto_const_nhds.sub (tendsto_id.mul_const _)
    rw [zero_mul, sub_zero] at h2
    exact nhdsWithin_le_nhds (h2.eventually (lt_mem_nhds h1))

/-- `φ_b = ∑ h_ba Im Q_a` -/
theorem phi_im {z : E} {A B : Finset X} (h : P.At z A B) {b : X} (hb : b ∈ B) : P.phi z b = ∑ a ∈ A, P.h B b a * P.im A z a := by
  have e : ∀ a ∈ A, P.h B b a * P.im A z a = ∑ b' ∈ B, P.h B b a * P.g A a b' * P.phi z b' := fun a _ => by
    rw [im_eq h, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  have e2 : ∀ b' ∈ B, ∑ a ∈ A, P.h B b a * P.g A a b' * P.phi z b' = (if b = b' then 1 else 0) * P.phi z b' := fun b' hb' => by
    rw [← Finset.sum_mul, P.HG h.1 b hb b' hb']
  rw [Finset.sum_congr rfl e2]
  simp [hb]

/-- **Lemma 6.1 (uniqueness)**: at a point off the mirrors at most one facet has all charges in the half-plane -/
theorem half_uniq {z : E} (hO : P.Off z) {A B A' B' : Finset X} (h : P.At z A B) (h' : P.At z A' B') (hl : Lo P z A) (hl' : Lo P z A') : A = A' := by
  have h1 : P.At z A' B := all_lk hO h' h
  obtain ⟨κ, -, -, k3⟩ := loc_ex (P := P.dual) (P.lkF h.1).2
  obtain ⟨ε, h2, h3⟩ := ((lo_eps hl).and (lo_eps hl')).exists
  let q : B → ℝ := fun b => P.re B z b - ε * P.phi z b
  let p : Finset X → X → ℝ := fun A a => if a ∈ A then P.psi z a - ε * P.im A z a else 0
  have key : ∀ A, P.At z A B → (∀ a ∈ A, 0 < P.psi z a - ε * P.im A z a) → κ q = p A := fun A hA h4 => by
    refine k3 q A (p A) hA.1 (fun i => ?_) (fun i hi => if_neg hi) fun b => ?_
    · by_cases hi : i ∈ A
      · simp only [p, if_pos hi]; exact (h4 i hi).le
      · simp only [p, if_neg hi]; exact le_rfl
    · show P.re B z b - ε * P.phi z b = ∑ a ∈ A, P.h B b a * p A a
      rw [re_eq hA, phi_im hA b.2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a ha => by simp only [p, if_pos ha]; ring
  have sub : ∀ A A', P.At z A B → (∀ a ∈ A, 0 < P.psi z a - ε * P.im A z a) → P.At z A' B → (∀ a ∈ A', 0 < P.psi z a - ε * P.im A' z a) → A ⊆ A' := fun A A' hA h4 hA' h4' a ha => by
    by_contra hn
    have e := congrFun ((key A hA h4).symm.trans (key A' hA' h4')) a
    simp only [p, if_pos ha, if_neg hn] at e
    exact (h4 a ha).ne' e
  exact Finset.Subset.antisymm (sub A A' h h2 h1 h3) (sub A' A h1 h3 h h2)

/-- **Lemma 6.1 (existence)**: at a point off the mirrors there is a facet with all charges in the half-plane -/
theorem half_ex {z : E} (hO : P.Off z) : ∃ A B, P.At z A B ∧ Lo P z A := by
  obtain ⟨A₀, B, h⟩ := P.at_ex z
  obtain ⟨κ, k1, k2, k3⟩ := loc_ex (P := P.dual) (P.lkF h.1).2
  let q : ℝ → B → ℝ := fun ε b => P.re B z b - ε * P.phi z b
  have hcq : Continuous q := continuous_pi fun b => by fun_prop
  have hq0 : κ (q 0) = P.psi z := k3 _ A₀ _ h.1 (P.psi0 z) h.2.1 fun b => by simp only [q, zero_mul, sub_zero]; exact re_eq h B b
  obtain ⟨A, hA, hf⟩ := freq (l := 𝓝[>] (0:ℝ)) (S := P.F) (p := fun A ε => P.lk A B ∧ (∀ i, i ∉ A → κ (q ε) i = 0) ∧ ∀ b : B, q ε b = ∑ a ∈ A, P.h B b a * κ (q ε) a)
    fun ε => by obtain ⟨-, A, h1, h2, h3⟩ := k2 (q ε); exact ⟨A, (P.dual.lkF h1).2, h1, h2, h3⟩
  have hl := hf.exists.choose_spec.1
  have hAt : P.At z A B := ⟨hl, fun i hi => by
    have ht : Tendsto (fun ε => κ (q ε) i) (𝓝[>] (0:ℝ)) (𝓝 (κ (q 0) i)) := (((k1 i).comp hcq).tendsto 0).mono_left nhdsWithin_le_nhds
    have := (isClosed_singleton (x := (0:ℝ))).mem_of_frequently_of_tendsto (hf.mono fun ε hε => hε.2.1 i hi) ht
    rw [hq0] at this; exact this, h.2.2⟩
  refine ⟨A, B, hAt, fun a ha h0 => lt_of_le_of_ne ?_ ((hO A B hAt).1 a ha h0)⟩
  obtain ⟨ε, ⟨-, -, h3⟩, h4⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
  have h4' : (0:ℝ) < ε := h4
  have e1 : κ (q ε) a = P.psi z a - ε * P.im A z a := by
    have e2 : ∑ b ∈ B, P.g A a b * (P.re B z b - ε * P.phi z b) = κ (q ε) a := by
      have e3 : ∀ b ∈ B, P.g A a b * (P.re B z b - ε * P.phi z b) = ∑ a' ∈ A, P.g A a b * P.h B b a' * κ (q ε) a' := fun b hb => by
        have h5 : P.re B z b - ε * P.phi z b = ∑ a' ∈ A, P.h B b a' * κ (q ε) a' := h3 ⟨b, hb⟩
        rw [h5, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [Finset.sum_congr rfl e3, Finset.sum_comm, Finset.sum_congr rfl fun a' ha' => by rw [← Finset.sum_mul, P.GH hl a ha a' ha']]
      simp [ha]
    rw [← e2, psi_re hAt ha, im_eq hAt, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h6 : 0 ≤ κ (q ε) a := (k2 (q ε)).1 a
  rw [e1, h0] at h6
  nlinarith

/-- a facet with all charges in the half-plane: no coordinate of a linked `B` is 0 -/
theorem lo_good {z : E} {A B : Finset X} (h : P.At z A B) (hl : Lo P z A) : ∀ b ∈ B, P.phi z b = 0 → P.re B z b ≠ 0 := by
  intro b hb h0 h1
  obtain ⟨ε, h2⟩ := (lo_eps hl).exists
  have e : ∑ a ∈ A, P.h B b a * (P.psi z a - ε * P.im A z a) = 0 := by
    have : ∀ a ∈ A, P.h B b a * (P.psi z a - ε * P.im A z a) = P.h B b a * P.psi z a - ε * (P.h B b a * P.im A z a) := fun _ _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← phi_im h hb, ← re_eq h, h0, h1]; ring
  have h3 : ∀ a ∈ A, P.h B b a = 0 := fun a ha => by
    have h4 : P.h B b a * (P.psi z a - ε * P.im A z a) = 0 := by
      rcases P.rh h.1 b hb with h5 | h5
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun a ha => mul_nonneg (h5 a ha) (h2 a ha).le).1 e a ha
      · exact (Finset.sum_eq_zero_iff_of_nonpos fun a ha => mul_nonpos_of_nonpos_of_nonneg (h5 a ha) (h2 a ha).le).1 e a ha
    exact (mul_eq_zero.1 h4).resolve_right (h2 a ha).ne'
  have h5 := P.HG h.1 b hb b hb
  rw [Finset.sum_eq_zero fun a ha => by rw [h3 a ha, zero_mul], if_pos rfl] at h5
  exact zero_ne_one h5

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- **a point with a facet that has all charges in the half-plane is off the mirrors** -/
theorem off_of_half {I : Type} (M : MR P I) (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) {z : E} {A B : Finset X} (h : P.At z A B) (hl : Lo P z A) : P.Off z := by
  have all : ∀ Q : Finset X × Finset X, Relation.ReflTransGen (fun P' Q : Finset X × Finset X => (P.lk P'.1 P'.2 ∧ (∀ i, i ∉ P'.1 → P.psi z i = 0) ∧ ∀ i, i ∉ P'.2 → P.phi z i = 0) ∧
      (P.lk Q.1 Q.2 ∧ (∀ i, i ∉ Q.1 → P.psi z i = 0) ∧ ∀ i, i ∉ Q.2 → P.phi z i = 0) ∧
      ((P'.1 = Q.1 ∧ (P'.2 ∩ Q.2).card + 1 = P'.2.card) ∨ (P'.2 = Q.2 ∧ (P'.1 ∩ Q.1).card + 1 = P'.1.card))) (A, B) Q → P.At z A Q.2 := by
    intro Q hQ
    induction hQ with
    | refl => exact h
    | @tail Q R _ h1 ih =>
      obtain ⟨h2, h3, h4⟩ := h1
      rcases h4 with ⟨e, h5⟩ | ⟨e, -⟩
      · have h6 : P.At z Q.1 R.2 := by rw [e]; exact h3
        obtain ⟨A1, b, k1, k2, k3, k4, k5, k6⟩ := step_of (P := P.dual) (P.At_dual.2 h2) (P.At_dual.2 h6) h5
        obtain ⟨q, c, -, -, h7⟩ := chg (P := P.dual) k1 k2 k3 k5 k6 (lo_good ih hl b k3 k4)
        exact P.At_dual.1 (h7 A (P.At_dual.2 ih)).1
      · rw [← e]; exact ih
  have good : ∀ A' B', P.At z A' B' → ∀ b ∈ B', P.phi z b = 0 → P.re B' z b ≠ 0 := fun A' B' h' =>
    lo_good (all (A', B') (P.gal z h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2)) hl
  have h1 : ¬ ∃ s, M.act s z = z := fun h2 => by
    obtain ⟨A', B', h3, b, hb, h4, h5⟩ := (M.mirror' c1 c2 z).1 h2
    exact good A' B' h3 b hb h4 h5
  exact fun A' B' h' => ⟨fun a ha h2 h3 => h1 ((M.mirror c1 c2 z).2 ⟨A', B', h', a, ha, h2, h3⟩), good A' B' h'⟩

end Fan

section Next

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E]

def NextAt (P : PM X E) (A : Finset X) (a q : X) (c : X → ℝ) : Prop := ∀ A₀, P.lk A₀ A → (∀ x ∈ A₀, 0 ≤ P.h A a x) →
  q ∉ A ∧ P.lk A₀ (insert q (A.erase a)) ∧ ∀ x ∈ A₀, P.g A₀ x q = -P.g A₀ x a + ∑ e ∈ A.erase a, c e * P.g A₀ x e

variable {P : PM X E} {A : Finset X} {a q : X} {c : X → ℝ}

/-- the same flip, seen from the other member of the pairs -/
theorem next_dual (hA : A ∈ P.F) (ha : a ∈ A) (h : NextAt P A a q c) {B : Finset X} (hB : P.lk A B) (h0 : ∀ b ∈ B, P.g A a b ≤ 0) :
    q ∉ A ∧ P.lk (insert q (A.erase a)) B ∧ ∀ b ∈ B, P.h B b q = -P.h B b a + ∑ e ∈ A.erase a, c e * P.h B b e := by
  obtain ⟨h1, h2, h3⟩ := h A (P.self hA) fun x hx => by rw [P.hs hA a ha x hx]; split_ifs <;> norm_num
  have hqe : q ∉ A.erase a := fun h => h1 (Finset.mem_of_mem_erase h)
  have haq : a ≠ q := fun e => h1 (e ▸ ha)
  set N := insert q (A.erase a) with hN
  have hNF : N ∈ P.F := (P.lkF h2).2
  have g1 : ∀ x ∈ A, P.g A x q = if x = a then -1 else c x := fun x hx => by
    rw [h3 x hx, P.gs hA x hx a ha]
    split_ifs with e
    · subst e
      rw [Finset.sum_eq_zero fun e he => by rw [P.gs hA x hx e (Finset.mem_of_mem_erase he), if_neg fun h => (Finset.mem_erase.1 he).1 h.symm, mul_zero]]; ring
    · rw [Finset.sum_eq_single x (fun e he hne => by rw [P.gs hA x hx e (Finset.mem_of_mem_erase he), if_neg fun h => hne h.symm, mul_zero]) fun h => absurd (Finset.mem_erase.2 ⟨e, hx⟩) h,
        P.gs hA x hx x hx, if_pos rfl]; ring
  have g2 : ∀ e ∈ A.erase a, P.g A a e = 0 := fun e he => by
    rw [P.gs hA a ha e (Finset.mem_of_mem_erase he), if_neg fun h => (Finset.mem_erase.1 he).1 h.symm]
  obtain ⟨q', c', hq'⟩ := P.flA hA a ha false
  obtain ⟨-, -, j3, j4⟩ := hq' N h2 fun b hb => by
    rcases Finset.mem_insert.1 hb with rfl | hb
    · rw [g1 a ha, if_pos rfl]; norm_num [bsg]
    · rw [g2 b hb, mul_zero]
  have e1 : N = insert q' (A.erase a) := j4 N (P.self hNF) (fun e => h1 (e ▸ Finset.mem_insert_self _ _)) (Finset.subset_insert _ _)
  have e2 : q = q' := by
    have : q ∈ insert q' (A.erase a) := e1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.1 this).resolve_right hqe
  subst e2
  have h4 : ∀ e ∈ A.erase a, P.h N e a = c e := fun e he => by
    have heN : e ∈ N := Finset.mem_insert_of_mem he
    have k := P.HG h2 e heN q (Finset.mem_insert_self _ _)
    rw [if_neg fun h : e = q => hqe (h ▸ he), ← Finset.add_sum_erase A _ ha, g1 a ha, if_pos rfl] at k
    have k2 : ∑ x ∈ A.erase a, P.h N e x * P.g A x q = c e := by
      rw [Finset.sum_eq_single e]
      · rw [P.hs hNF e heN e heN, if_pos rfl, one_mul, g1 e (Finset.mem_of_mem_erase he), if_neg (Finset.mem_erase.1 he).1]
      · intro x hx hne; rw [P.hs hNF e heN x (Finset.mem_insert_of_mem hx), if_neg fun h => hne h.symm, zero_mul]
      · exact fun h => absurd he h
    rw [k2] at k; linarith
  have h5 : ∀ e ∈ A.erase a, c' e = c e := fun e he => by
    have heN : e ∈ N := Finset.mem_insert_of_mem he
    have k := j3 e heN
    rw [P.hs hNF e heN q (Finset.mem_insert_self _ _), if_neg fun h : e = q => hqe (h ▸ he), h4 e he, Finset.sum_eq_single e (fun x hx hne => by
      rw [P.hs hNF e heN x (Finset.mem_insert_of_mem hx), if_neg fun h => hne h.symm, mul_zero]) fun h => absurd he h, P.hs hNF e heN e heN, if_pos rfl] at k
    linarith
  obtain ⟨-, l2, l3, -⟩ := hq' B hB fun b hb => by have := h0 b hb; simp only [bsg]; norm_num; linarith
  exact ⟨h1, l2, fun b hb => by rw [l3 b hb, Finset.sum_congr rfl fun e he => by rw [h5 e he]]⟩

end Next

end HOMEON

end

section

namespace HOMEON

open FLATCHARTS FLATCHARTS.PM Filter Topology

section Fan

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

/-- the transition matrix `T_A = G^(A*,B*) H^(A,B*)` from the chart at `A` to the chart at `A*` (Lemma 2.2 (b) of PROOF-M-v4) -/
noncomputable def TT (P : PM X E) (As Bs : Finset X) (a' x : X) : ℝ := ∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' x

variable {z0 : E} (hO : P.Off z0) {As Bs : Finset X} (hs : P.At z0 As Bs)

include hO hs

/-- **A NEXT FLIP AT `z₀`**: at a vertex `a` with `ψ_a(z₀) = 0` and `Im Q_a < 0` the next flip of a facet at `z₀` is at `z₀`, and the coordinates and the transition matrix change by the coefficients `c` -/
theorem flip_at {A B : Finset X} {a q : X} {c : X → ℝ} (h : P.At z0 A B) (ha : a ∈ A) (h0 : P.psi z0 a = 0) (hi : P.im A z0 a < 0) (hn : NextAt P A a q c) :
    q ∉ A ∧ P.At z0 (insert q (A.erase a)) Bs ∧ P.psi z0 q = 0 ∧ P.im (insert q (A.erase a)) z0 q = -P.im A z0 a ∧ (∀ e ∈ A.erase a, P.im (insert q (A.erase a)) z0 e = P.im A z0 e + c e * P.im A z0 a) ∧ (∀ a' ∈ As, TT P As Bs a' q = -TT P As Bs a' a + ∑ e ∈ A.erase a, c e * TT P As Bs a' e) := by
  have hA : P.At z0 A Bs := all_lk hO h hs
  have hr : ∀ b ∈ Bs, P.g A a b ≤ 0 := by
    rcases P.rg hA.1 a ha with h1 | h1
    · have := Finset.sum_nonneg fun b hb => mul_nonneg (h1 b hb) (P.phi0 z0 b)
      rw [← im_eq hA] at this; linarith
    · exact h1
  obtain ⟨h1, h2, h3⟩ := next_dual (P.lkF h.1).1 ha hn hA.1 hr
  obtain ⟨g1, g2, g3, g4⟩ := change hA ha h0 h1 h2 h3
  refine ⟨h1, g1, g2, g3, g4, fun a' _ => ?_⟩
  unfold TT
  rw [Finset.sum_congr rfl fun b hb => by rw [h3 b hb]]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun _ _ => by ring

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

omit hO hs in
include c1 c2 in
/-- the points off the mirrors are an open set -/
theorem off_open : IsOpen {z | P.Off z} := by
  rw [isOpen_iff_mem_nhds]
  intro z0 h0
  have ci : ∀ A a, Continuous fun z => P.im A z a := fun A a => by unfold PM.im; exact continuous_finsetSum _ fun b _ => continuous_const.mul (c2 b)
  have cr : ∀ B b, Continuous fun z => P.re B z b := fun B b => by unfold PM.re; exact continuous_finsetSum _ fun a _ => continuous_const.mul (c1 a)
  have pair : ∀ (f g : E → ℝ), Continuous f → Continuous g → (f z0 = 0 → g z0 ≠ 0) → ∀ᶠ z in 𝓝 z0, f z = 0 → g z ≠ 0 := fun f g hf hg h => by
    by_cases h1 : f z0 = 0
    · exact (hg.continuousAt.eventually_ne (h h1)).mono fun z hz _ => hz
    · exact (hf.continuousAt.eventually_ne h1).mono fun z hz h2 => absurd h2 hz
  have e1 : ∀ᶠ z in 𝓝 z0, ∀ A ∈ P.F, ∀ B ∈ P.F, P.At z0 A B → (∀ a ∈ A, P.psi z a = 0 → P.im A z a ≠ 0) ∧ ∀ b ∈ B, P.phi z b = 0 → P.re B z b ≠ 0 := by
    refine (Filter.eventually_all_finset _).2 fun A _ => (Filter.eventually_all_finset _).2 fun B _ => ?_
    by_cases h : P.At z0 A B
    · have h1 := h0 A B h
      filter_upwards [(Filter.eventually_all_finset A).2 fun a ha => pair _ _ (c1 a) (ci A a) (h1.1 a ha), (Filter.eventually_all_finset B).2 fun b hb => pair _ _ (c2 b) (cr B b) (h1.2 b hb)] with z h2 h3 _
      exact ⟨h2, h3⟩
    · exact Eventually.of_forall fun z h' => absurd h' h
  filter_upwards [e1, near c1 c2 z0] with z h1 h2 A B h
  exact h1 A (P.lkF h.1).1 B (P.lkF h.1).2 (h2 A B h)

include c1 c2 in
/-- **THE CHART NEAR `z₀`.** Let `w` be near `Q(z₀)`, `A` a facet at `z₀`, `q ∈ ℂ^A` with `T_A q = w`. Then `Re q_a > 0` where `ψ_a(z₀) > 0`; and if all `Re q_a ≥ 0`, then `q = Q^A(z)` for a point `z` of `St(A)` in the given neighbourhood of `z₀`, and `Q(z) = w`. -/
theorem chart_near {U : Set E} (hU : U ∈ 𝓝 z0) : ∀ᶠ w in 𝓝 (P.QF As Bs z0), ∀ A ∈ P.F, (∃ B, P.At z0 A B) → ∀ q : A → ℂ, (∀ a' : As, w a' = ∑ a : A, (TT P As Bs a' a : ℂ) * q a) →
    (∀ a : A, 0 < P.psi z0 a → 0 < (q a).re) ∧ ((∀ a, 0 ≤ (q a).re) → ∃ z ∈ U, (∃ B, P.At z A B) ∧ (∀ a : A, P.QA A z a = q a) ∧ ∀ a', P.QF As Bs z a' = w a') := by
  classical
  refine (Filter.eventually_all_finset _).2 fun A hAF => ?_
  by_cases hA : ∃ B, P.At z0 A B
  swap
  · exact Eventually.of_forall fun w h => absurd h hA
  obtain ⟨B, hB⟩ := hA
  have hAB : P.At z0 A Bs := all_lk hO hB hs
  let S : A → As → ℝ := fun a a' => ∑ b' ∈ Bs, P.g A a b' * P.h Bs b' a'
  let Sw : (As → ℂ) → A → ℂ := fun w a => ∑ a' : As, (S a a' : ℂ) * w a'
  have cS : Continuous Sw := continuous_pi fun a => continuous_finsetSum _ fun a' _ => continuous_const.mul (continuous_apply a')
  have hSq : ∀ (w : As → ℂ) (q : A → ℂ), (∀ a' : As, w a' = ∑ a : A, (TT P As Bs a' a : ℂ) * q a) → Sw w = q := fun w q h => by
    funext a
    have e : ∀ a2 : A, ∑ a' : As, (S a a' : ℂ) * TT P As Bs a' a2 = if a = a2 then 1 else 0 := fun a2 => by
      have h1 := T_inv hO hAB hs a a.2 a2 a2.2
      rw [← Finset.sum_coe_sort As fun a' => (∑ b' ∈ Bs, P.g A a b' * P.h Bs b' a') * ∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' a2] at h1
      have h2 := congrArg (Complex.ofReal) h1
      push_cast at h2
      simp only [S, TT]
      push_cast
      rw [h2]
      by_cases h3 : a = a2
      · rw [if_pos h3, if_pos (congrArg Subtype.val h3), Complex.ofReal_one]
      · rw [if_neg h3, if_neg fun h => h3 (Subtype.ext h), Complex.ofReal_zero]
    simp only [Sw]
    rw [Finset.sum_congr rfl fun a' _ => by rw [h a', Finset.mul_sum], Finset.sum_comm]
    rw [Finset.sum_congr rfl fun a2 _ => by rw [Finset.sum_congr rfl fun a' _ => (mul_assoc _ _ _).symm, ← Finset.sum_mul, e a2]]
    simp
  have gl : ∀ z, P.At z0 A Bs → (∃ B, P.At z A B ∧ P.At z0 A B) → ∀ a', P.QF As Bs z a' = ∑ a : A, (TT P As Bs a' a : ℂ) * P.QA A z a := fun z _ ⟨B, h1, h2⟩ a' => by
    rw [glue hO hs h2 h1]; rfl
  have hS0 : Sw (P.QF As Bs z0) = fun a : A => P.QA A z0 a := hSq _ _ (gl z0 hAB ⟨B, hB, hB⟩)
  obtain ⟨ch, hch⟩ := chart c1 c2 hAF
  obtain ⟨N, hN, oN, zN⟩ := eventually_nhds_iff.1 ((near c1 c2 z0).and hU)
  have hopen : IsOpen {q : {q : A → ℂ | ∀ a, 0 ≤ (q a).re} | (ch.symm q).1 ∈ N} := oN.preimage (continuous_subtype_val.comp ch.symm.continuous)
  obtain ⟨O, oO, hO2⟩ := isOpen_induced_iff.1 hopen
  let z0' : P.St A := ⟨z0, B, hB⟩
  have hz0 : (ch z0').1 = fun a : A => P.QA A z0 a := funext fun a => hch z0' a
  have hO0 : (fun a : A => P.QA A z0 a) ∈ O := by
    have h1 : ch z0' ∈ Subtype.val ⁻¹' O := by
      rw [hO2]; show (ch.symm (ch z0')).1 ∈ N; rw [ch.symm_apply_apply]; exact zN
    rw [← hz0]; exact h1
  have hre : ∀ᶠ q in 𝓝 (fun a : A => P.QA A z0 a), ∀ a : A, 0 < P.psi z0 a → 0 < (q a).re := Filter.eventually_all.2 fun a => by
    by_cases h : 0 < P.psi z0 a
    · have h1 : Tendsto (fun q : A → ℂ => (q a).re) (𝓝 fun a : A => P.QA A z0 a) (𝓝 (P.QA A z0 a).re) := (Complex.continuous_re.comp (continuous_apply a)).tendsto _
      have h2 : 0 < (P.QA A z0 a).re := by simpa [QA] using h
      exact (h1.eventually (lt_mem_nhds h2)).mono fun q hq _ => hq
    · exact Eventually.of_forall fun q h' => absurd h' h
  have ht : Tendsto Sw (𝓝 (P.QF As Bs z0)) (𝓝 fun a : A => P.QA A z0 a) := hS0 ▸ cS.tendsto _
  filter_upwards [ht.eventually (oO.mem_nhds hO0), ht.eventually hre] with w h1 h2 _ q hq
  rw [hSq w q hq] at h1 h2
  refine ⟨h2, fun hq0 => ?_⟩
  let z1 := ch.symm ⟨q, hq0⟩
  have h3 : z1.1 ∈ N := by
    have : (⟨q, hq0⟩ : {q : A → ℂ | ∀ a, 0 ≤ (q a).re}) ∈ Subtype.val ⁻¹' O := h1
    rw [hO2] at this; exact this
  obtain ⟨B1, h4⟩ := z1.2
  have h5 : ∀ a : A, P.QA A z1.1 a = q a := fun a => by
    have := hch z1 a
    rw [show ch z1 = ⟨q, hq0⟩ from ch.apply_symm_apply _] at this
    exact this.symm
  refine ⟨z1.1, (hN _ h3).2, ⟨B1, h4⟩, h5, fun a' => ?_⟩
  rw [gl z1.1 hAB ⟨B1, h4, (hN _ h3).1 A B1 h4⟩, hq a']
  exact Finset.sum_congr rfl fun a _ => by rw [h5]

end Fan

section Lab

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} {B : Type} [Fintype B]

/-- the set of the vertices of a labelled facet -/
def im (D : B → X) : Finset X := Finset.univ.image D

theorem mem_im (D : B → X) (b : B) : D b ∈ im D := Finset.mem_image_of_mem _ (Finset.mem_univ b)

theorem mem_im' {D : B → X} {x : X} : x ∈ im D ↔ ∃ b, D b = x := by simp [im]

/-- the labels are the vertices -/
noncomputable def lab {D : B → X} (h : Function.Injective D) : B ≃ im D := Equiv.ofBijective (fun b => ⟨D b, mem_im D b⟩) ⟨fun _ _ e => h (congrArg Subtype.val e), fun ⟨x, hx⟩ => (mem_im'.1 hx).imp fun _ e => Subtype.ext e⟩

theorem lab_val {D : B → X} (h : Function.Injective D) (b : B) : (lab h b : X) = D b := rfl

variable {z0 : E} (hO : P.Off z0) {D₀ : B → X} (h₀ : Function.Injective D₀) {Bs : Finset X} (hs : P.At z0 (im D₀) Bs)

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

include hO hs c1 c2

/-- the chart near `z₀` for labelled facets -/
theorem chart_lab {U : Set E} (hU : U ∈ 𝓝 z0) : ∀ᶠ v in 𝓝 (fun i => P.QF (im D₀) Bs z0 (lab h₀ i)), ∀ D : B → X, Function.Injective D → im D ∈ P.F → (∃ B', P.At z0 (im D) B') →
    ∀ q : B → ℂ, (∀ i, v i = ∑ j, (TT P (im D₀) Bs (D₀ i) (D j) : ℂ) * q j) →
      (∀ j, 0 < P.psi z0 (D j) → 0 < (q j).re) ∧ ((∀ j, 0 ≤ (q j).re) → ∃ z ∈ U, (∃ B', P.At z (im D) B') ∧ (∀ j, P.QA (im D) z (D j) = q j) ∧ ∀ i, P.QF (im D₀) Bs z (lab h₀ i) = v i) := by
  have ct : Tendsto (fun v : B → ℂ => fun a' : im D₀ => v ((lab h₀).symm a')) (𝓝 (fun i => P.QF (im D₀) Bs z0 (lab h₀ i))) (𝓝 (P.QF (im D₀) Bs z0)) := by
    have h1 : Continuous fun v : B → ℂ => fun a' : im D₀ => v ((lab h₀).symm a') := continuous_pi fun a' => continuous_apply _
    have h2 := h1.tendsto (fun i => P.QF (im D₀) Bs z0 (lab h₀ i))
    simp only [Equiv.apply_symm_apply] at h2
    exact h2
  filter_upwards [ct.eventually (chart_near hO hs c1 c2 hU)] with v h1 D hD hDF hD0 q hq
  obtain ⟨h2, h3⟩ := h1 (im D) hDF hD0 (fun a => q ((lab hD).symm a)) fun a' => by
    obtain ⟨i, rfl⟩ := (lab h₀).surjective a'
    show v ((lab h₀).symm _) = _
    rw [Equiv.symm_apply_apply, hq i, ← (lab hD).sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [Equiv.symm_apply_apply]; rfl
  refine ⟨fun j hj => ?_, fun h4 => ?_⟩
  · have := h2 (lab hD j) hj
    simpa using this
  · obtain ⟨z, k1, k2, k3, k4⟩ := h3 fun a => h4 _
    refine ⟨z, k1, k2, fun j => ?_, fun i => ?_⟩
    · have := k3 (lab hD j)
      simp only [Equiv.symm_apply_apply] at this
      exact this
    · have := k4 (lab h₀ i)
      simpa using this

end Lab

end HOMEON

end

section

namespace HOMEON

open FLATCHARTS FLATCHARTS.PM Filter Topology

section Target

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E]

/-- `M°`, the points off the mirrors -/
abbrev Reg (P : PM X E) : Type := {z : E // P.Off z}

/-- two points of `M°` in one orbit of `W` -/
def orb (P : PM X E) (W : Type) [Group W] [MulAction W E] : Setoid (Reg P) where
  r z z' := ∃ w : W, w • z.1 = z'.1
  iseqv := ⟨fun z => ⟨1, one_smul _ _⟩, fun {z z'} ⟨w, h⟩ => ⟨w⁻¹, by rw [← h, inv_smul_smul]⟩, fun {x y z} ⟨w, h⟩ ⟨w', h'⟩ => ⟨w' * w, by rw [mul_smul, h, h']⟩⟩

/-- **the space `M°/W`** with the quotient topology -/
def MW (P : PM X E) (W : Type) [Group W] [MulAction W E] : Type := Quotient (orb P W)

/-- the class of a point of `M°` in `M°/W` -/
def cm {P : PM X E} (W : Type) [Group W] [MulAction W E] (z : Reg P) : MW P W := Quotient.mk (orb P W) z

variable {P : PM X E} {W : Type} [Group W] [MulAction W E]

theorem cm_eq {z z' : Reg P} : cm W z = cm W z' ↔ ∃ w : W, w • z.1 = z'.1 := ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

variable [TopologicalSpace E]

instance : TopologicalSpace (MW P W) := inferInstanceAs (TopologicalSpace (Quotient (orb P W)))

theorem cm_cont : Continuous (cm W : Reg P → MW P W) := continuous_quotient_mk'

/-- the class map of `M°/W` is open -/
theorem cm_open (hc : ∀ w : W, Continuous fun z : E => w • z) (ho : IsOpen {z | P.Off z}) : IsOpenMap (cm W : Reg P → MW P W) := by
  intro U hU
  refine isOpen_coinduced.2 ?_
  have h : (cm W : Reg P → MW P W) ⁻¹' (cm W '' U) = ⋃ w : W, (fun z : Reg P => w • z.1) ⁻¹' (Subtype.val '' U) := by
    ext z
    rw [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, h1⟩
      obtain ⟨w, hw⟩ := cm_eq.1 h1.symm
      exact ⟨w, y, hy, hw.symm⟩
    · rintro ⟨w, y, hy, h1⟩
      exact ⟨y, hy, (cm_eq.2 ⟨w, h1.symm⟩).symm⟩
  exact h ▸ isOpen_iUnion fun w => (ho.isOpenMap_subtype_val U hU).preimage ((hc w).comp continuous_subtype_val)

end Target

/-- a bijection that is open and continuous at each point after an open continuous onto map is a homeomorphism -/
theorem homeo_nhds {Y Q P : Type*} [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace P] {q : Y → Q} (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q) (Ω : Q ≃ P)
    (H : ∀ x, map (fun x' => Ω (q x')) (𝓝 x) = 𝓝 (Ω (q x))) : IsHomeomorph Ω := by
  have h1 : ∀ y, map Ω (𝓝 y) = 𝓝 (Ω y) := fun y => by
    obtain ⟨x, rfl⟩ := hs y
    have h2 : map q (𝓝 x) = 𝓝 (q x) := le_antisymm hc.continuousAt (ho.nhds_le x)
    rw [← h2, map_map]
    exact H x
  exact ⟨continuous_iff_continuousAt.2 fun y => (h1 y).le, isOpenMap_iff_nhds_le.2 fun y => (h1 y).ge, Ω.bijective⟩

section Data

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD KTWIST

universe v u

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- **`W` acts on the fan of the linked pairs**: `wa w` moves the vertices, `pl` gives the place of a vertex (the labelled facets over one `m`-cluster are the facets with the same places). -/
structure Sym (P : PM X E) (W : Type) [Group W] [MulAction W E] {K : Type} (wa : W → X → X) (pl : X → K) : Prop where
  cont : ∀ w : W, Continuous fun z : E => w • z
  st : ∀ (w : W) (z : E) A, (∃ B, P.At z A B) → ∃ B, P.At (w • z) (A.image (wa w)) B
  qa : ∀ (w : W) (z : E) A, (∃ B, P.At z A B) → ∀ a ∈ A, P.QA (A.image (wa w)) (w • z) (wa w a) = P.QA A z a
  plw : ∀ (w : W) A, A ∈ P.F → ∀ a ∈ A, pl (wa w a) = pl a
  plinj : ∀ A ∈ P.F, Set.InjOn pl (A : Set X)
  trans : ∀ A ∈ P.F, ∀ A' ∈ P.F, pl '' (A : Set X) = pl '' (A' : Set X) → ∃ w : W, A' = A.image (wa w)

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type} [Fintype B]

/-- **THE INPUT** for the collections of a category `C` and the facets of the fan `P`: `S` a family of objects, `s` the objects of the twists, `A Y` the labelled facet of the collection `Y`.
`smc`, `basis`, `g4b`, `heart`: the nodes G2, K3, G4 (b), G5 (b). `lf`, `fwd`, `perm`: PLAN-N 5.5 with 5.4 (a): a forward tilt is a next flip, and the classes change by the coefficients of the flip. `inv`: PLAN-N 5.6. `inj`, `onto`: PLAN-N 5.7. -/
structure Inp (s : C → Prop) (S : B → C) (P : PM X E) (W : Type) [Group W] [MulAction W E] {K : Type} (wa : W → X → X) (pl : X → K) (A : (B → C) → B → X) : Prop where
  smc : ∀ Y, Rch S Y → SMC Y
  basis : Nonempty (Module.Basis B ℤ (K0 C))
  g4b : CELLS.G4b S
  heart : ∀ σ : Cond C, ∃ Y, Rch S Y ∧ ∀ E, Uc σ E ↔ Up Y 0 E
  lf : ∀ Y, Rch S Y → Function.Injective (A Y) ∧ im (A Y) ∈ P.F
  fwd : ∀ Y k Y', Rch S Y → Fwd Y k Y' → ∃ (c : X → ℝ) (n : B → ℤ), NextAt P (im (A Y)) (A Y k) (A Y' k) c ∧ (∀ j, j ≠ k → A Y' j = A Y j ∧ c (A Y j) = n j ∧ cls (Y' j) = cls (Y j) + n j • cls (Y k)) ∧ cls (Y' k) = -cls (Y k)
  perm : ∀ Y Y', Rch S Y → Rch S Y' → ∀ π : B ≃ B, (∀ i, Nonempty (Y i ≅ Y' (π i))) → ∀ i, A Y i = A Y' (π i)
  inv : ∀ Θ, TwGen s Θ → ∀ Y, Rch S Y → Rch S (fun i => Θ.obj (Y i)) ∧ ∃ w : W, ∀ i, A (fun i => Θ.obj (Y i)) i = wa w (A Y i)
  inj : ∀ Y Y', Rch S Y → Rch S Y' → ∀ π : B ≃ B, (∀ i, pl (A Y i) = pl (A Y' (π i))) → ∃ Θ, TwGen s Θ ∧ ∀ i, Nonempty (Θ.obj (Y i) ≅ Y' (π i))
  onto : ∀ D ∈ P.F, ∃ Y, Rch S Y ∧ pl '' (im (A Y) : Set X) = pl '' (D : Set X)

/-- `z` is the point of `σ` in the chart of `Y`: `z ∈ St(A_Y)` and `i Q^(A_Y)(z)_j = Z_σ(Y_j)` for each label `j` -/
def IsImg (P : PM X E) (A : (B → C) → B → X) (σ : Cond C) (Y : B → C) (z : E) : Prop := (∃ B', P.At z (im (A Y)) B') ∧ ∀ j, Complex.I * P.QA (im (A Y)) z (A Y j) = σ.Z (Y j)

end Data

end HOMEON

end

section

namespace HOMEON

open FLATCHARTS FLATCHARTS.PM Filter Topology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD KTWIST

open CLCHART (Hhalf)

universe v u

section Pt

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {P : PM X E} {B : Type} [Fintype B]

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
theorem qa_re (A : Finset X) (z : E) (a : X) : (P.QA A z a).re = P.psi z a := by simp [QA]

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
theorem qa_im (A : Finset X) (z : E) (a : X) : (P.QA A z a).im = P.im A z a := by simp [QA]

theorem i_mul {q w : ℂ} (h : Complex.I * q = w) : q.re = w.im ∧ q.im = -w.re ∧ q = -Complex.I * w := by
  subst h
  refine ⟨by simp, by simp, ?_⟩
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

include c1 c2 in
/-- each tuple of charges in the half-plane is the tuple of the charges of one point of `St(A)` -/
theorem pt_ex {D : B → X} (hD : Function.Injective D) (hF : im D ∈ P.F) (w : B → ℂ) (hw : ∀ i, w i ∈ Hhalf) : ∃ z, (∃ B', P.At z (im D) B') ∧ ∀ j, Complex.I * P.QA (im D) z (D j) = w j := by
  obtain ⟨ch, hch⟩ := chart c1 c2 hF
  let z := ch.symm ⟨fun a => -Complex.I * w ((lab hD).symm a), fun a => by simpa using (CELLS.half (hw _)).1⟩
  refine ⟨z.1, z.2, fun j => ?_⟩
  have h1 := hch z (lab hD j)
  rw [show ch z = _ from ch.apply_symm_apply _] at h1
  simp only [Equiv.symm_apply_apply] at h1
  have h2 : P.QA (im D) z.1 (D j) = -Complex.I * w j := h1.symm
  rw [h2, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

include c1 c2 in
/-- the chart at a facet is one to one -/
theorem pt_uniq {A : Finset X} (hF : A ∈ P.F) {z z' : E} (h : ∃ B', P.At z A B') (h' : ∃ B', P.At z' A B') (e : ∀ a ∈ A, P.QA A z a = P.QA A z' a) : z = z' := by
  obtain ⟨ch, hch⟩ := chart c1 c2 hF
  have h1 : ch ⟨z, h⟩ = ch ⟨z', h'⟩ := Subtype.ext (funext fun a => (hch ⟨z, h⟩ a).trans ((e a a.2).trans (hch ⟨z', h'⟩ a).symm))
  exact congrArg Subtype.val (ch.injective h1)

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
theorem img_lo {A : (B → C) → B → X} {σ : Cond C} {Y : B → C} {z : E} (h : IsImg P A σ Y z) (hw : ∀ i, σ.Z (Y i) ∈ Hhalf) : Lo P z (im (A Y)) := by
  intro a ha h0
  obtain ⟨j, rfl⟩ := mem_im'.1 ha
  obtain ⟨h1, h2, -⟩ := i_mul (h.2 j)
  rw [qa_re, h0] at h1
  rw [qa_im] at h2
  have := (CELLS.half (hw j)).2 h1.symm
  linarith

end Pt

section Bij

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {P : PM X E} {B : Type} [Fintype B]

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) {I : Type} (M : MR P I)

variable {W : Type} [Group W] [MulAction W E] {K : Type} {wa : W → X → X} {pl : X → K} (hW : Sym P W wa pl)

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [IsTriangulated C]

variable {s : C → Prop} {S : B → C} {A : (B → C) → B → X} (H : Inp s S P W wa pl A)

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
include H in
theorem Inp.half {σ : Cond C} {Y : B → C} (hY : Rch S Y) (hU : ∀ E, Uc σ E ↔ Up Y 0 E) (i : B) : σ.Z (Y i) ∈ Hhalf :=
  CELLS.half_of ((H.smc Y hY).nz i) (((s2 (B := B) σ).2.2.2 Y (H.smc Y hY) hU _).1 (hrt_gen Y i))

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
include H in
/-- the point does not depend on the collection of the class of `σ` -/
theorem Inp.indep {σ : Cond C} {Y Y' : B → C} (hY : Rch S Y) (hY' : Rch S Y') (hU : ∀ E, Uc σ E ↔ Up Y 0 E) (hU' : ∀ E, Uc σ E ↔ Up Y' 0 E) {z : E} (h : IsImg P A σ Y z) : IsImg P A σ Y' z := by
  obtain ⟨π, hπ⟩ := SMCD.m1e Y Y' (H.smc Y hY) (H.smc Y' hY') fun E => (hU E).symm.trans (hU' E)
  have e1 : ∀ i, A Y i = A Y' (π i) := H.perm Y Y' hY hY' π hπ
  have e2 : im (A Y) = im (A Y') := by
    ext x; rw [mem_im', mem_im']
    exact ⟨fun ⟨b, hb⟩ => ⟨π b, by rw [← e1, hb]⟩, fun ⟨b, hb⟩ => ⟨π.symm b, by rw [e1, π.apply_symm_apply, hb]⟩⟩
  refine ⟨e2 ▸ h.1, fun j => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective j
  obtain ⟨e⟩ := hπ i
  rw [← e2, ← e1, h.2 i]
  exact KTWIST.add_iso σ.add e

include H c1 c2 M in
/-- the point of `σ` is in `M°` -/
theorem Inp.pt (σ : Cond C) : ∃ z : Reg P, ∀ Y, Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) → IsImg P A σ Y z.1 := by
  obtain ⟨Y, hY, hU⟩ := H.heart σ
  obtain ⟨h1, h2⟩ := H.lf Y hY
  obtain ⟨z, h3, h4⟩ := pt_ex c1 c2 h1 h2 (fun i => σ.Z (Y i)) (H.half hY hU)
  have h5 : IsImg P A σ Y z := ⟨h3, h4⟩
  obtain ⟨B', h6⟩ := h3
  exact ⟨⟨z, off_of_half M c1 c2 h6 (img_lo h5 (H.half hY hU))⟩, fun Y' hY' hU' => H.indep hY hY' hU hU' h5⟩

include H c1 c2 in
theorem Inp.img_uniq {σ : Cond C} {Y : B → C} (hY : Rch S Y) {z z' : E} (h : IsImg P A σ Y z) (h' : IsImg P A σ Y z') : z = z' :=
  pt_uniq c1 c2 (H.lf Y hY).2 h.1 h'.1 fun a ha => by
    obtain ⟨j, rfl⟩ := mem_im'.1 ha
    exact mul_left_cancel₀ Complex.I_ne_zero ((h.2 j).trans (h'.2 j).symm)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [IsTriangulated C] in
include H hW in
/-- a twist moves the point by an element of `W` -/
theorem Inp.move {Θ : C ⥤ C} (hΘ : TwGen s Θ) {σ τ : Cond C} (hc : Carries Θ σ τ) {Y : B → C} (hY : Rch S Y) {z : E} (h : IsImg P A σ Y z) : ∃ w : W, IsImg P A τ (fun i => Θ.obj (Y i)) (w • z) := by
  obtain ⟨h1, w, h2⟩ := H.inv Θ hΘ Y hY
  have e : im (A fun i => Θ.obj (Y i)) = (im (A Y)).image (wa w) := by
    ext x; simp only [mem_im', Finset.mem_image]
    exact ⟨fun ⟨b, hb⟩ => ⟨_, ⟨b, rfl⟩, by rw [← h2, hb]⟩, fun ⟨_, ⟨b, rfl⟩, hb⟩ => ⟨b, by rw [h2, hb]⟩⟩
  refine ⟨w, ?_, fun j => ?_⟩
  · rw [e]; exact hW.st w z _ h.1
  · rw [e, h2, hW.qa w z _ h.1 _ (mem_im _ j), h.2 j]; exact (hc.1 _).symm

include H c1 c2 M hW in
/-- **5.7, last sentence**: there is exactly one map `Stab/Br → M°/W` that sends the class of `σ` to the class of the point `z ∈ St(A_Y)` with the charges of the `Y_i`; it is a bijection -/
theorem bij_core : ∃! Ω : Quo s ≃ MW P W, ∀ (σ : Cond C) (Y : B → C), Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) → ∀ z : Reg P, IsImg P A σ Y z.1 → Ω (Quotient.mk'' σ) = cm W z := by
  choose f hf using H.pt c1 c2 M
  have key : ∀ σ Y, Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) → ∀ z : Reg P, IsImg P A σ Y z.1 → f σ = z := fun σ Y hY hU z hz => Subtype.ext (H.img_uniq c1 c2 hY (hf σ Y hY hU) hz)
  have hinv : ∀ π ∈ Br s, ∀ σ, cm W (f (π σ)) = cm W (f σ) := fun π hπ σ => by
    obtain ⟨Θ, hΘ, hc⟩ := of_mem_br hπ
    obtain ⟨Y, hY, hU⟩ := H.heart σ
    obtain ⟨w, hw⟩ := H.move hW hΘ (hc σ) hY (hf σ Y hY hU)
    have hY' := (H.inv Θ hΘ Y hY).1
    have h3 := hf (π σ) _ hY' (OMEGA.uc_carry hΘ.aut (hc σ) hU)
    exact (cm_eq.2 ⟨w, H.img_uniq c1 c2 hY' hw h3⟩).symm
  let F : Quo s → MW P W := Quotient.lift (fun σ => cm W (f σ)) fun a b h => by
    obtain ⟨⟨π, hπ⟩, rfl⟩ := MulAction.orbitRel_apply.1 h
    exact hinv π hπ b
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨σ⟩ ⟨σ'⟩ h
      have h : cm W (f σ) = cm W (f σ') := h
      obtain ⟨w, hw⟩ := cm_eq.1 h
      obtain ⟨Y, hY, hU⟩ := H.heart σ
      obtain ⟨Y', hY', hU'⟩ := H.heart σ'
      have p := hf σ Y hY hU
      have p' := hf σ' Y' hY' hU'
      obtain ⟨B1, a1⟩ := hW.st w _ _ p.1
      have hlo : Lo P (w • (f σ).1) ((im (A Y)).image (wa w)) := by
        intro x hx h0
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        have h1 := hW.qa w _ _ p.1 a ha
        have h2 := congrArg Complex.re h1
        have h3 := congrArg Complex.im h1
        rw [qa_re, qa_re] at h2; rw [qa_im, qa_im] at h3
        rw [h3]; exact img_lo p (H.half hY hU) a ha (h2 ▸ h0)
      obtain ⟨B2, a2⟩ := p'.1
      rw [← hw] at a2
      have hO : P.Off (w • (f σ).1) := by rw [hw]; exact (f σ').2
      have e : (im (A Y)).image (wa w) = im (A Y') := half_uniq hO a1 a2 hlo (by rw [hw]; exact img_lo p' (H.half hY' hU'))
      have hex : ∀ i, ∃ j, A Y' j = wa w (A Y i) := fun i => mem_im'.1 (e ▸ Finset.mem_image_of_mem _ (mem_im _ i))
      choose ρ hρ using hex
      obtain ⟨i1, iF⟩ := H.lf Y hY
      obtain ⟨i1', iF'⟩ := H.lf Y' hY'
      have hpl : ∀ i, pl (A Y' (ρ i)) = pl (A Y i) := fun i => by rw [hρ, hW.plw w _ iF _ (mem_im _ i)]
      have hρi : Function.Injective ρ := fun i j hij => i1 (hW.plinj _ iF (mem_im _ i) (mem_im _ j) (by rw [← hpl, ← hpl, hij]))
      let r : B ≃ B := Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hρi)
      obtain ⟨Ψ, hΨ, e3⟩ := H.inj Y Y' hY hY' r fun i => (hpl i).symm
      obtain ⟨π, hπ, -⟩ := hΨ.aut.perm
      have h1 := OMEGA.uc_carry hΨ.aut (hπ σ) hU
      obtain ⟨b⟩ := H.basis
      have hZ : π σ = σ' := by
        refine (CONDONE.s1 b Y' (H.smc Y' hY') (fun i => σ'.Z (Y' i)) (H.half hY' hU')).unique ⟨fun j => ?_, fun E => (h1 E).trans (OMEGA.up_perm r e3 0 E)⟩ ⟨fun i => rfl, hU'⟩
        obtain ⟨i, rfl⟩ := r.surjective j
        obtain ⟨e4⟩ := e3 i
        rw [← KTWIST.add_iso (π σ).add e4, (hπ σ).1, ← p.2 i, ← p'.2 (r i), ← hw, ← e]
        show _ = Complex.I * P.QA _ _ (A Y' (ρ i))
        rw [hρ, hW.qa w _ _ p.1 _ (mem_im _ i)]
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨π⁻¹, inv_mem (mem_br hΨ π hπ)⟩, by rw [← hZ]; exact π.symm_apply_apply σ⟩)
    · rintro ⟨z⟩
      obtain ⟨D, B1, h1, h2⟩ := half_ex z.2
      obtain ⟨Y, hY, e⟩ := H.onto D (P.lkF h1.1).1
      obtain ⟨i1, iF⟩ := H.lf Y hY
      obtain ⟨w, hw⟩ := hW.trans D (P.lkF h1.1).1 _ iF e.symm
      obtain ⟨B2, h3⟩ := hW.st w z.1 D ⟨B1, h1⟩
      rw [← hw] at h3
      have hq : ∀ j, ∃ a ∈ D, A Y j = wa w a := fun j => by
        have := mem_im (A Y) j
        rw [hw] at this
        obtain ⟨a, ha, h⟩ := Finset.mem_image.1 this
        exact ⟨a, ha, h.symm⟩
      have hv : ∀ j, Complex.I * P.QA (im (A Y)) (w • z.1) (A Y j) ∈ Hhalf := fun j => by
        obtain ⟨a, ha, h⟩ := hq j
        rw [h, hw, hW.qa w z.1 D ⟨B1, h1⟩ a ha, OMEGA.half_iff]
        have e1 : (Complex.I * P.QA D z.1 a).im = P.psi z.1 a := by rw [← qa_re (P := P) D]; simp
        have e2 : (Complex.I * P.QA D z.1 a).re = -P.im D z.1 a := by rw [← qa_im (P := P) D]; simp
        rw [e1, e2]
        rcases (P.psi0 z.1 a).lt_or_eq with h4 | h4
        · exact Or.inl h4
        · exact Or.inr ⟨h4.symm, by have := h2 a ha h4.symm; linarith⟩
      obtain ⟨b⟩ := H.basis
      obtain ⟨σ, ⟨g1, g2⟩, -⟩ := CONDONE.s1 b Y (H.smc Y hY) _ hv
      have g3 : IsImg P A σ Y (w • z.1) := ⟨⟨B2, h3⟩, fun j => (g1 j).symm⟩
      refine ⟨Quotient.mk'' σ, ?_⟩
      show cm W (f σ) = cm W z
      exact (cm_eq.2 ⟨w, H.img_uniq c1 c2 hY g3 (hf σ Y hY g2)⟩).symm
  refine ⟨Equiv.ofBijective F hF, fun σ Y hY hU z hz => ?_, fun Ω hΩ => Equiv.ext ?_⟩
  · show cm W (f σ) = cm W z
    rw [key σ Y hY hU z hz]
  · rintro ⟨σ⟩
    obtain ⟨Y, hY, hU⟩ := H.heart σ
    exact hΩ σ Y hY hU (f σ) (hf σ Y hY hU)

end Bij

end HOMEON

end

section

namespace HOMEON

open FLATCHARTS FLATCHARTS.PM Filter Topology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD KTWIST

open CLCHART (Hhalf)

universe v u

section Loc

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} {B : Type} [Fintype B]

theorem qf_qa {A Bs : Finset X} (hl : P.lk A Bs) {z : E} (h : ∃ B', P.At z A B') (a : A) : P.QF A Bs z a = P.QA A z a := by
  obtain ⟨B', h⟩ := h
  rw [PM.QF, PM.QA, ← PM.psi_re' hl h.2.1 a.2]

/-- the vertices after a flip at the label `k` -/
theorem im_flip {D D' : B → X} (hD : Function.Injective D) {k : B} (h : ∀ j, j ≠ k → D' j = D j) : im D' = insert (D' k) ((im D).erase (D k)) := by
  ext x
  simp only [mem_im', Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨b, rfl⟩
    by_cases hb : b = k
    · subst hb; exact .inl rfl
    · exact .inr ⟨by rw [h b hb]; exact fun e => hb (hD e), b, (h b hb).symm⟩
  · rintro (rfl | ⟨h1, b, rfl⟩)
    · exact ⟨k, rfl⟩
    · exact ⟨b, h b fun e => h1 (by rw [e])⟩

theorem sum_im {D : B → X} (hD : Function.Injective D) {k : B} {M : Type} [AddCommMonoid M] [DecidableEq B] (f : X → M) : ∑ e ∈ (im D).erase (D k), f e = ∑ j ∈ Finset.univ.erase k, f (D j) := by
  have : (im D).erase (D k) = (Finset.univ.erase k).image D := by
    ext x
    simp only [mem_im', Finset.mem_erase, Finset.mem_image, Finset.mem_univ, and_true]
    exact ⟨fun ⟨h1, b, hb⟩ => ⟨b, fun e => h1 (by rw [← hb, e]), hb⟩, fun ⟨b, h1, hb⟩ => ⟨fun e => h1 (hD (hb.trans e)), b, hb⟩⟩
  rw [this]
  exact Finset.sum_image fun _ _ _ _ e => hD e

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

variable {W : Type} [Group W] [MulAction W E] {K : Type} {wa : W → X → X} {pl : X → K}

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [IsTriangulated C]

variable {s : C → Prop} {S : B → C} {A : (B → C) → B → X} (H : Inp s S P W wa pl A)

include H c1 c2 in
/-- **THE LOCAL FORM** (PROOF-v5 [7.10], without its Lemmas 7.1 and 7.2). Let `Y` be the collection of `σ` and `z₀ ∈ M°` its point. For `τ` near `σ` the point of `τ` has a representative `z` near `z₀`, and the flat chart `Q` at `(A_Y, B)` has at `z` the values with `i Q_i = Z_τ(Y_i)`. -/
theorem Inp.loc {σ : Cond C} {Y : B → C} (hY : Rch S Y) (hU : ∀ E, Uc σ E ↔ Up Y 0 E) {z0 : E} (hO : P.Off z0) (hz : IsImg P A σ Y z0) {Bs : Finset X} (hs : P.At z0 (im (A Y)) Bs) {U : Set E} (hN : U ∈ 𝓝 z0) :
    ∀ᶠ τ in 𝓝 σ, ∃ Z, Rch S Z ∧ (∀ E, Uc τ E ↔ Up Z 0 E) ∧ ∃ z ∈ U, IsImg P A τ Z z ∧ ∀ i, Complex.I * P.QF (im (A Y)) Bs z (lab (H.lf Y hY).1 i) = τ.Z (Y i) := by
  classical
  have h₀ := (H.lf Y hY).1
  have hSY : SMC Y := H.smc Y hY
  have hS : ∀ E, Hrt Y E ↔ Hc σ E := (s2 σ).2.2.2 Y hSY hU
  let v : Cond C → B → ℂ := fun τ i => -Complex.I * τ.Z (Y i)
  have cv : Continuous v := continuous_pi fun i => continuous_const.mul (CELLS.Z_cont (Y i))
  have hv0 : v σ = fun i => P.QF (im (A Y)) Bs z0 (lab h₀ i) := funext fun i => by
    rw [qf_qa hs.1 hz.1]; exact (i_mul (hz.2 i)).2.2.symm
  have hev := cv.tendsto σ
  rw [hv0] at hev
  obtain ⟨α, a1, a2, a3⟩ := CELLS.gap hS
  filter_upwards [hev.eventually (chart_lab hO h₀ hs c1 c2 hN), (STABZ.bl_open σ (ENNReal.ofReal_pos.2 a1)).mem_nhds (Set.mem_insert _ _)] with τ d1 d2
  have hn := CELLS.near_of_ball a1 d2
  obtain ⟨e1, e2⟩ := CELLS.itv_near a2 a3 hU ((s2 (B := B) τ).1) hn
  obtain ⟨Z, f1, f2⟩ := H.g4b Y hY (Uc τ) (s2 (B := B) τ).1 e1 e2
  have J : P.At z0 (im (A Z)) Bs ∧ (∀ (υ : Cond C) i, υ.Z (Y i) = ∑ j, (TT P (im (A Y)) Bs (A Y i) (A Z j) : ℂ) * υ.Z (Z j)) ∧ ∀ j, Complex.I * P.QA (im (A Z)) z0 (A Z j) = σ.Z (Z j) := by
    clear f2
    induction f1 with
    | base _ =>
      refine ⟨hs, fun υ i => ?_, hz.2⟩
      have h1 : ∀ j, TT P (im (A Y)) Bs (A Y i) (A Y j) = if i = j then 1 else 0 := fun j => by
        unfold TT; rw [P.GH hs.1 _ (mem_im _ i) _ (mem_im _ j)]
        exact if_congr h₀.eq_iff rfl rfl
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [h1, if_neg fun e => hj e.symm, Complex.ofReal_zero, zero_mul]) fun h => absurd (Finset.mem_univ _) h, h1, if_pos rfl, Complex.ofReal_one, one_mul]
    | @step Z Z' k hZ hk hI ih =>
      obtain ⟨j1, j2, j3⟩ := ih
      have hRZ := hZ.rch hY
      have hSZ := H.smc Z hRZ
      have hRZ' : Rch S Z' := .fwd hRZ hk
      obtain ⟨iZ, FZ⟩ := H.lf Z hRZ
      have hp : Hrt Y (Z k) := m5c Y Z Z' hSY hSZ hZ.last.1 k hk hI.1
      have h7 : (τ.Z (Z k)).im < 0 := CELLS.low_near a2 hn (hSZ.nz k) ((hU _).2 (hrt_up hp)) fun E hE => (Fwd.up_sub hSZ hk (hI.2 E hE)).2
      have h8 : P.psi z0 (A Z k) = 0 := by
        by_contra h0
        have h1 := (d1 (A Z) iZ FZ ⟨Bs, j1⟩ (fun j => -Complex.I * τ.Z (Z j)) fun i => by
          show -Complex.I * τ.Z (Y i) = _
          rw [j2 τ i, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring).1 k (lt_of_le_of_ne (P.psi0 _ _) (Ne.symm h0))
        have h2 : (-Complex.I * τ.Z (Z k)).re = (τ.Z (Z k)).im := by simp
        rw [h2] at h1; linarith
      obtain ⟨m1, m2, -⟩ := i_mul (j3 k)
      rw [qa_re, h8] at m1; rw [qa_im] at m2
      have h9 : P.im (im (A Z)) z0 (A Z k) < 0 := by
        have := (CELLS.half (CELLS.half_of (hSZ.nz k) ((hS _).1 hp))).2 m1.symm
        linarith
      obtain ⟨c, n, g1, g2, g3⟩ := H.fwd Z k Z' hRZ hk
      obtain ⟨-, k1, k2, k3, k4, k5⟩ := flip_at hO hs j1 (mem_im _ k) h8 h9 g1
      have hi : im (A Z') = insert (A Z' k) ((im (A Z)).erase (A Z k)) := im_flip iZ fun j hj => (g2 j hj).1
      have hz1 : ∀ υ : Cond C, υ.Z (Z' k) = -υ.Z (Z k) ∧ ∀ j, j ≠ k → υ.Z (Z' j) = υ.Z (Z j) + n j * υ.Z (Z k) := fun υ => by
        obtain ⟨F, hF⟩ := CELLS.lift_ex (ξ := υ.Z) υ.add
        refine ⟨by rw [← hF, g3, map_neg, hF], fun j hj => ?_⟩
        rw [← hF, (g2 j hj).2.2, map_add, map_zsmul, hF, hF, zsmul_eq_mul]
      refine ⟨by rw [hi]; exact k1, fun υ i => ?_, fun j => ?_⟩
      · obtain ⟨u1, u2⟩ := hz1 υ
        have e3 := k5 (A Y i) (mem_im _ i)
        rw [sum_im iZ, Finset.sum_congr rfl fun j hj => by rw [(g2 j (Finset.ne_of_mem_erase hj)).2.1]] at e3
        have e5 : ∑ j ∈ Finset.univ.erase k, (TT P (im (A Y)) Bs (A Y i) (A Z' j) : ℂ) * υ.Z (Z' j) =
            ∑ j ∈ Finset.univ.erase k, (TT P (im (A Y)) Bs (A Y i) (A Z j) : ℂ) * υ.Z (Z j) + ∑ j ∈ Finset.univ.erase k, (TT P (im (A Y)) Bs (A Y i) (A Z j) : ℂ) * (n j * υ.Z (Z k)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j hj => by rw [u2 j (Finset.ne_of_mem_erase hj), (g2 j (Finset.ne_of_mem_erase hj)).1, mul_add]
        rw [j2 υ i, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ (fun j => (TT P (im (A Y)) Bs (A Y i) (A Z' j) : ℂ) * υ.Z (Z' j)) (Finset.mem_univ k), e5, u1, e3]
        push_cast
        have e4 : ∑ j ∈ Finset.univ.erase k, (TT P (im (A Y)) Bs (A Y i) (A Z j) : ℂ) * (n j * υ.Z (Z k)) = (∑ j ∈ Finset.univ.erase k, (n j : ℂ) * TT P (im (A Y)) Bs (A Y i) (A Z j)) * υ.Z (Z k) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [e4]; ring
      · obtain ⟨u1, u2⟩ := hz1 σ
        have q0 : P.QA (im (A Z)) z0 (A Z k) = Complex.I * P.im (im (A Z)) z0 (A Z k) := by unfold QA; rw [h8]; push_cast; ring
        by_cases hj : j = k
        · subst hj
          rw [u1, ← j3 j, q0, hi]; unfold QA; rw [k2, k3]; push_cast; ring
        · rw [u2 j hj, ← j3 j, ← j3 k, q0, hi, (g2 j hj).1]; unfold QA
          rw [k4 _ (Finset.mem_erase.2 ⟨fun e => hj (iZ e), mem_im _ j⟩), (g2 j hj).2.1]; push_cast; ring
  have hZ : Rch S Z := f1.rch hY
  obtain ⟨iZ, FZ⟩ := H.lf Z hZ
  obtain ⟨j1, j2, -⟩ := J
  obtain ⟨z, l1, l2, l3, l4⟩ := (d1 (A Z) iZ FZ ⟨Bs, j1⟩ (fun j => -Complex.I * τ.Z (Z j)) fun i => by
    show -Complex.I * τ.Z (Y i) = _
    rw [j2 τ i, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring).2 fun j => by simpa using (CELLS.half (H.half hZ f2 j)).1
  have ii : ∀ x : ℂ, Complex.I * (-Complex.I * x) = x := fun x => by rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  exact ⟨Z, hZ, f2, z, l1, ⟨l2, fun j => by rw [l3 j, ii]⟩, fun i => by rw [l4 i]; exact ii _⟩

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] {I : Type} (M : MR P I) (hW : Sym P W wa pl)

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
include H in
/-- node S5 for the charges `Z(Y_i)` -/
theorem Inp.charges {σ : Cond C} {Y : B → C} (hY : Rch S Y) (hU : ∀ E, Uc σ E ↔ Up Y 0 E) : map (fun τ : Cond C => fun i => τ.Z (Y i)) (𝓝 σ) = 𝓝 fun i => σ.Z (Y i) := by
  obtain ⟨b⟩ := H.basis
  obtain ⟨α, e, -, -, h1, h2, -⟩ := (NALL.s145 C B).2.2 b Y (H.smc Y hY) σ hU
  have h3 : (fun τ : Cond C => fun i => τ.Z (Y i)) =ᶠ[𝓝 σ] e := by
    filter_upwards [e.open_source.mem_nhds h1] with τ h4
    exact funext fun i => (h2 τ h4 i).symm
  rw [map_congr h3, e.map_nhds_eq h1]
  exact congrArg 𝓝 (funext fun i => h2 σ h1 i)

include H c1 c2 M hW in
/-- **PLAN-N 5.8 for a general category**: the bijection is a homeomorphism, and it carries the charges to the flat coordinates -/
theorem homeo_gen : ∃! Θ : Quo s ≃ₜ MW P W, ∀ (σ : Cond C) (Y : B → C), Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) →
    (∃ z : Reg P, IsImg P A σ Y z.1) ∧ ∀ z : Reg P, IsImg P A σ Y z.1 → Θ (Quotient.mk'' σ) = cm W z ∧
      ∀ (Bs : Finset X) (hD : Function.Injective (A Y)), P.At z.1 (im (A Y)) Bs → ∀ U ∈ 𝓝 z.1, ∀ᶠ τ in 𝓝 σ, ∃ z' : Reg P, z'.1 ∈ U ∧ Θ (Quotient.mk'' τ) = cm W z' ∧ ∀ i, Complex.I * P.QF (im (A Y)) Bs z'.1 (lab hD i) = τ.Z (Y i) := by
  obtain ⟨Ω, hΩ, huq⟩ := bij_core c1 c2 M hW H
  have hop := off_open c1 c2
  have loc : ∀ (σ : Cond C) (Y : B → C), Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) → ∀ z : Reg P, IsImg P A σ Y z.1 → ∀ (Bs : Finset X) (hD : Function.Injective (A Y)), P.At z.1 (im (A Y)) Bs → ∀ U ∈ 𝓝 z.1,
      ∀ᶠ τ in 𝓝 σ, ∃ z' : Reg P, z'.1 ∈ U ∧ Ω (Quotient.mk'' τ) = cm W z' ∧ ∀ i, Complex.I * P.QF (im (A Y)) Bs z'.1 (lab hD i) = τ.Z (Y i) := fun σ Y hY hU z hz Bs hD hs U hN => by
    filter_upwards [H.loc c1 c2 hY hU z.2 hz hs (Filter.inter_mem hN (hop.mem_nhds z.2))] with τ ⟨Z, h1, h2, z', h3, h4, h5⟩
    exact ⟨⟨z', h3.2⟩, h3.1, hΩ τ Z h1 h2 ⟨z', h3.2⟩ h4, h5⟩
  have hsq : Function.Surjective (Quotient.mk'' : Cond C → Quo s) := Quotient.mk''_surjective
  have hh : IsHomeomorph Ω := homeo_nhds (q := (Quotient.mk'' : Cond C → Quo s)) continuous_quotient_mk' (STABZ.quo_open s) hsq Ω fun σ => by
    classical
    obtain ⟨Y, hY, hU⟩ := H.heart σ
    obtain ⟨hD, hF⟩ := H.lf Y hY
    obtain ⟨z0', hz0'⟩ := H.pt c1 c2 M σ
    have hz := hz0' Y hY hU
    obtain ⟨Bs, hs⟩ := hz.1
    obtain ⟨e, e1, e2, e3⟩ := flat_homeo z0'.2 c1 c2 hs
    let g : E → MW P W := fun z => if h : P.Off z then cm W ⟨z, h⟩ else cm W z0'
    have gv : ∀ z : Reg P, g z.1 = cm W z := fun z => dif_pos z.2
    have hg : map g (𝓝 z0'.1) = 𝓝 (cm W z0') := by
      have h1 : map (fun z : Reg P => z.1) (𝓝 z0') = 𝓝 z0'.1 := (hop.isOpenEmbedding_subtypeVal).map_nhds_eq z0'
      rw [← h1, map_map]
      exact (map_congr (Eventually.of_forall gv)).trans (le_antisymm (cm_cont.tendsto z0') ((cm_open hW.cont hop).nhds_le z0'))
    let L : (B → ℂ) ≃ₜ (im (A Y) → ℂ) := (Homeomorph.piCongrLeft (Y := fun _ => ℂ) (lab hD)).trans (Homeomorph.piCongrRight fun _ => Homeomorph.mulLeft₀ (-Complex.I) (by simp))
    have hL : ∀ (x : B → ℂ) i, L x (lab hD i) = -Complex.I * x i := fun x i => by
      show -Complex.I * (Homeomorph.piCongrLeft (Y := fun _ => ℂ) (lab hD)) x (lab hD i) = _
      congr 1
      exact Equiv.piCongrLeft_apply_apply (P := fun _ => ℂ) (lab hD) x i
    have hq : ∀ (z : E) (x : B → ℂ), (∀ i, Complex.I * P.QF (im (A Y)) Bs z (lab hD i) = x i) → L x = e z := fun z x h => funext fun a => by
      obtain ⟨i, rfl⟩ := (lab hD).surjective a
      rw [hL, e2]; exact (i_mul (h i)).2.2.symm
    have hL0 : L (fun i => σ.Z (Y i)) = e z0'.1 := hq _ _ fun i => by rw [qf_qa hs.1 hz.1]; exact hz.2 i
    have h2 : (fun τ : Cond C => Ω (Quotient.mk'' τ)) =ᶠ[𝓝 σ] fun τ => g (e.symm (L fun i => τ.Z (Y i))) := by
      filter_upwards [loc σ Y hY hU z0' hz Bs hD hs e.source (e.open_source.mem_nhds e1)] with τ ⟨z', h3, h4, h5⟩
      rw [h4, hq z'.1 _ h5, e.left_inv h3]
      exact (gv z').symm
    have h3 : (fun τ : Cond C => g (e.symm (L fun i => τ.Z (Y i)))) = g ∘ e.symm ∘ L ∘ fun τ : Cond C => fun i => τ.Z (Y i) := rfl
    rw [map_congr h2, h3, ← map_map, ← map_map, ← map_map, H.charges hY hU, L.map_nhds_eq, hL0, e.symm.map_nhds_eq (e.map_source e1), e.left_inv e1, hg, hΩ σ Y hY hU z0' hz]
  refine ⟨hh.homeomorph, fun σ Y hY hU => ⟨?_, fun z hz => ⟨hΩ σ Y hY hU z hz, loc σ Y hY hU z hz⟩⟩, fun Θ' hΘ => ?_⟩
  · obtain ⟨z, h⟩ := H.pt c1 c2 M σ
    exact ⟨z, h Y hY hU⟩
  · have := huq Θ'.toEquiv fun σ Y hY hU z hz => ((hΘ σ Y hY hU).2 z hz).1
    ext x
    show Θ' x = Ω x
    exact Equiv.congr_fun this x

end Loc

end HOMEON

end

section

namespace HOMEON.FLOW

open Function

/-- the classes `V` of labelled collections (labels `B`), the forward tilt `f k`, the change of the labels `s π`, the places `c v b` of the labels (in `K`), the time `t` of a place, in `[0, L)`. `chg v k l`: the forward tilt at `k` changes the class of the label `l`. -/
structure Sys (V B K : Type*) [DecidableEq B] (f : B → V → V) (s : Equiv.Perm B → V → V) (c : V → B → K) (t : K → ℤ) (chg : V → B → B → Prop) (L h : ℤ) (m : ℕ) : Prop where
  hL : 2 * h < L
  t0 : ∀ v b, 0 ≤ t (c v b)
  t1 : ∀ v b, t (c v b) < L
  cinj : ∀ v, Injective (c v)
  fix : ∀ v k j, j ≠ k → c (f k v) j = c v j
  det : ∀ v v', c v = c v' → ∀ k, c (f k v) = c (f k v')
  stp : ∀ v k, ∃ d, 0 < d ∧ d ≤ h ∧ (t (c (f k v) k) = t (c v k) + d ∨ t (c (f k v) k) = t (c v k) + d - L) ∧
    ∀ l, l ≠ k → chg v k l → ∃ j : ℤ, t (c v k) < t (c v l) + j * L ∧ t (c v l) + j * L < t (c v k) + d
  per : ∀ v k, (f k)^[m + 1] v = v
  f1 : ∀ v k, t (c (f k v) k) ≤ t (c v k) → ∀ i < m, t (c ((f k)^[i] (f k v)) k) < t (c ((f k)^[i + 1] (f k v)) k)
  sq : ∀ v k l, k ≠ l → ¬ chg v k l → ¬ chg v l k → f l (f k v) = f k (f l v)
  pent : ∀ v k l, k ≠ l → chg v k l → chg (f k v) l k ∧ chg (f l (f k v)) k l ∧ f k (f l (f k v)) = s (Equiv.swap k l) (f k (f l v))
  s1 : ∀ v, s 1 v = v
  sm : ∀ π ρ v, s (π * ρ) v = s π (s ρ v)
  sf : ∀ π k v, s π (f k v) = f (π k) (s π v)
  sc : ∀ π v b, c (s π v) (π b) = c v b

theorem jlt {j L : ℤ} (hL : 0 < L) (h : j * L < L) : j < 1 := lt_of_mul_lt_mul_right (by rwa [one_mul]) hL.le

theorem jgt {j L : ℤ} (hL : 0 < L) (h : -L < j * L) : -1 < j := lt_of_mul_lt_mul_right (by rwa [neg_one_mul]) hL.le

/-- the times in the pentagon -/
theorem times {L h a b a1 b1 b2 j1 j3 j4 d1 d2 d3 d4 d5 : ℤ} (hL : 2 * h < L) (t1 : 0 ≤ a) (t2 : 0 ≤ b) (t3 : 0 ≤ a1) (t4 : 0 ≤ b1) (t5 : 0 ≤ b2) (r1 : a < L) (r2 : b < L) (r3 : a1 < L) (r4 : b1 < L) (r5 : b2 < L)
    (hk : a < a1) (hl : b < b1) (x1 : 0 < d1) (y1 : d1 ≤ h) (x2 : 0 < d2) (y2 : d2 ≤ h) (x3 : 0 < d3) (y3 : d3 ≤ h) (x4 : 0 < d4) (y4 : d4 ≤ h) (x5 : 0 < d5) (y5 : d5 ≤ h)
    (a3 : a1 = a + d1 ∨ a1 = a + d1 - L) (b3 : b1 = b + d2 ∨ b1 = b + d2 - L) (c3 : b2 = b + d3 ∨ b2 = b + d3 - L) (e3 : b1 = a1 + d4 ∨ b1 = a1 + d4 - L) (g3 : b2 = a + d5 ∨ b2 = a + d5 - L)
    (a5 : a < b + j1 * L) (a6 : b + j1 * L < a + d1) (c5 : b < a1 + j3 * L) (c6 : a1 + j3 * L < b + d3) (e5 : a1 < b2 + j4 * L) (e6 : b2 + j4 * L < a1 + d4) : b < b2 ∧ a1 < b1 ∧ a < b2 := by
  have h0 : 0 < L := by omega
  have k1 := jlt (j := j1) h0 (by omega)
  have k2 := jgt (j := j1) h0 (by omega)
  obtain rfl : j1 = 0 := by omega
  have k3 := jlt (j := j3) h0 (by omega)
  have k4 := jgt (j := j3) h0 (by omega)
  obtain rfl : j3 = 0 := by omega
  have k5 := jlt (j := j4) h0 (by omega)
  have k6 : j4 * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) h0.le
  omega

section

variable {V B K : Type*} [DecidableEq B] {f : B → V → V} {s : Equiv.Perm B → V → V} {c : V → B → K} {t : K → ℤ} {chg : V → B → B → Prop} {L h : ℤ} {m : ℕ}

/-- the forward flip at `k` is inner: the time goes up in the window `[0, L)` -/
def Inn (f : B → V → V) (c : V → B → K) (t : K → ℤ) (v : V) (k : B) : Prop := t (c v k) < t (c (f k v) k)

/-- a step of the flow -/
def Red (f : B → V → V) (c : V → B → K) (t : K → ℤ) (v v' : V) : Prop := ∃ k, Inn f c t v k ∧ v' = f k v

/-- `o` is an end of the flow from `v` -/
def Nf (f : B → V → V) (c : V → B → K) (t : K → ℤ) (v o : V) : Prop := Relation.ReflTransGen (Red f c t) v o ∧ ∀ k, ¬ Inn f c t o k

/-- the same class up to the labels -/
def Eqv (s : Equiv.Perm B → V → V) (v v' : V) : Prop := ∃ π, v' = s π v

variable (H : Sys V B K f s c t chg L h m)

include H

theorem Eqv.refl' (v : V) : Eqv s v v := ⟨1, (H.s1 v).symm⟩

theorem Eqv.symm' {v v' : V} (e : Eqv s v v') : Eqv s v' v := by
  obtain ⟨π, rfl⟩ := e
  exact ⟨π⁻¹, by rw [← H.sm, inv_mul_cancel, H.s1]⟩

theorem Eqv.trans' {u v w : V} (e : Eqv s u v) (e' : Eqv s v w) : Eqv s u w := by
  obtain ⟨π, rfl⟩ := e
  obtain ⟨ρ, rfl⟩ := e'
  exact ⟨ρ * π, (H.sm _ _ _).symm⟩

theorem inn_s (π : Equiv.Perm B) (v : V) (k : B) : Inn f c t (s π v) (π k) ↔ Inn f c t v k := by
  unfold Inn; rw [← H.sf, H.sc, H.sc]

theorem red_s (π : Equiv.Perm B) {v v' : V} (h : Red f c t v v') : Red f c t (s π v) (s π v') := by
  obtain ⟨k, h1, rfl⟩ := h
  exact ⟨π k, (inn_s H π v k).2 h1, H.sf _ _ _⟩

theorem nf_s (π : Equiv.Perm B) {v o : V} (h : Nf f c t v o) : Nf f c t (s π v) (s π o) :=
  ⟨Relation.ReflTransGen.lift (s π) (fun _ _ => red_s H π) _ _ h.1, fun k hk => h.2 (π.symm k) ((inn_s H π o _).1 (by rwa [Equiv.apply_symm_apply]))⟩

/-- **LOCAL CONFLUENCE**, with the times: the two polygons have only inner steps -/
theorem conf {v : V} {k l : B} (hkl : k ≠ l) (hk : Inn f c t v k) (hl : Inn f c t v l) :
    ∃ u u', Relation.ReflTransGen (Red f c t) (f k v) u ∧ Relation.ReflTransGen (Red f c t) (f l v) u' ∧ Eqv s u u' := by
  have pentagon : ∀ {k l : B}, k ≠ l → Inn f c t v k → Inn f c t v l → chg v k l →
      ∃ u u', Relation.ReflTransGen (Red f c t) (f k v) u ∧ Relation.ReflTransGen (Red f c t) (f l v) u' ∧ Eqv s u u' := by
    intro k l hkl hk hl h0
    obtain ⟨h1, h2, h3⟩ := H.pent v k l hkl h0
    have hlk := hkl.symm
    have hL := H.hL
    unfold Inn at hk hl
    have p1 : c (f k v) l = c v l := H.fix _ _ _ hlk
    have p2 : c (f l v) k = c v k := H.fix _ _ _ hkl
    have p3 : c (f l (f k v)) k = c (f k v) k := H.fix _ _ _ hkl
    have p4 : c (f k (f l (f k v))) l = c (f l (f k v)) l := H.fix _ _ _ hlk
    have p5 : c (f k (f l v)) l = c (f l v) l := H.fix _ _ _ hlk
    have q1 : c (f k (f l (f k v))) k = c (f l v) l := by
      rw [h3, ← p5]
      have := H.sc (Equiv.swap k l) (f k (f l v)) l
      rwa [Equiv.swap_apply_right] at this
    have q2 : c (f l (f k v)) l = c (f k (f l v)) k := by
      rw [← p4, h3]
      have := H.sc (Equiv.swap k l) (f k (f l v)) k
      rwa [Equiv.swap_apply_left] at this
    obtain ⟨d1, a1, a2, a3, a4⟩ := H.stp v k
    obtain ⟨j1, a5, a6⟩ := a4 l hlk h0
    obtain ⟨d2, b1, b2, b3, -⟩ := H.stp v l
    obtain ⟨d3, c1, c2, c3, c4⟩ := H.stp (f k v) l
    obtain ⟨j3, c5, c6⟩ := c4 k hkl h1
    obtain ⟨d4, e1, e2, e3, e4⟩ := H.stp (f l (f k v)) k
    obtain ⟨j4, e5, e6⟩ := e4 l hlk h2
    obtain ⟨d5, g1, g2, g3, -⟩ := H.stp (f l v) k
    have t1 := H.t0 v k; have t2 := H.t0 v l; have t3 := H.t0 (f k v) k; have t4 := H.t0 (f l v) l; have t5 := H.t0 (f l (f k v)) l
    have r1 := H.t1 v k; have r2 := H.t1 v l; have r3 := H.t1 (f k v) k; have r4 := H.t1 (f l v) l; have r5 := H.t1 (f l (f k v)) l
    rw [p1] at c3 c5 c6
    rw [p3, q1] at e3; rw [p3] at e5 e6
    rw [p2, ← q2] at g3
    obtain ⟨z1, z2, z3⟩ := times hL t1 t2 t3 t4 t5 r1 r2 r3 r4 r5 hk hl a1 a2 b1 b2 c1 c2 e1 e2 g1 g2 a3 b3 c3 e3 g3 a5 a6 c5 c6 e5 e6
    refine ⟨_, _, ((Relation.ReflTransGen.single ⟨l, ?_, rfl⟩).tail ⟨k, ?_, rfl⟩), .single ⟨k, ?_, rfl⟩, Eqv.symm' H ⟨_, h3⟩⟩
    · show t _ < t _; rw [p3, q1]; exact z2
    · show t _ < t _; rw [p2, ← q2]; exact z3
    · show t _ < t _; rw [p1]; exact z1
  by_cases h1 : chg v k l
  · exact pentagon hkl hk hl h1
  by_cases h2 : chg v l k
  · obtain ⟨u, u', a, b, e⟩ := pentagon hkl.symm hl hk h2
    exact ⟨u', u, b, a, e.symm' H⟩
  have e := H.sq v k l hkl h1 h2
  refine ⟨_, _, .single ⟨l, ?_, rfl⟩, .single ⟨k, ?_, rfl⟩, e ▸ Eqv.refl' H _⟩
  · unfold Inn at *
    rw [e, H.fix (f l v) k l hkl.symm, H.fix v k l hkl.symm]; exact hl
  · unfold Inn at *
    rw [← e, H.fix (f k v) l k hkl, H.fix v l k hkl]; exact hk

variable [Fintype B]

/-- the weight that falls -/
def wt (c : V → B → K) (t : K → ℤ) (L : ℤ) (v : V) : ℕ := (∑ b, (L - t (c v b))).toNat

theorem wt_lt {v v' : V} (h : Red f c t v v') : wt c t L v' < wt c t L v := by
  obtain ⟨k, h1, rfl⟩ := h
  have h2 : ∑ b, (L - t (c (f k v) b)) < ∑ b, (L - t (c v b)) := Finset.sum_lt_sum (fun b _ => by
    by_cases e : b = k
    · subst e; unfold Inn at h1; omega
    · rw [H.fix _ _ _ e]) ⟨k, Finset.mem_univ _, by unfold Inn at h1; omega⟩
  have h3 : 0 ≤ ∑ b, (L - t (c (f k v) b)) := Finset.sum_nonneg fun b _ => by have := H.t1 (f k v) b; omega
  unfold wt; omega

theorem nf_ex (v : V) : ∃ o, Nf f c t v o := by
  induction hn : wt c t L v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases h0 : ∃ k, Inn f c t v k
    · obtain ⟨k, hk⟩ := h0
      obtain ⟨o, h1, h2⟩ := ih _ (hn ▸ wt_lt H ⟨k, hk, rfl⟩) (f k v) rfl
      exact ⟨o, h1.head ⟨k, hk, rfl⟩, h2⟩
    · exact ⟨v, .refl, fun k hk => h0 ⟨k, hk⟩⟩

/-- **one end only** (Newman), up to the labels -/
theorem nf_uniq {v o o' : V} (ho : Nf f c t v o) (ho' : Nf f c t v o') : Eqv s o o' := by
  induction hn : wt c t L v using Nat.strong_induction_on generalizing v o o' with
  | _ n ih =>
    obtain ⟨r, e⟩ := ho
    obtain ⟨r', e'⟩ := ho'
    rcases r.cases_head with rfl | ⟨v1, ⟨k, hk, rfl⟩, r1⟩
    · rcases r'.cases_head with rfl | ⟨v2, ⟨l, hl, rfl⟩, -⟩
      · exact Eqv.refl' H _
      · exact absurd hl (e l)
    rcases r'.cases_head with rfl | ⟨v2, ⟨l, hl, rfl⟩, r2⟩
    · exact absurd hk (e' k)
    have w1 := hn ▸ wt_lt H ⟨k, hk, rfl⟩
    have w2 := hn ▸ wt_lt H ⟨l, hl, rfl⟩
    by_cases hkl : k = l
    · subst hkl; exact ih _ w1 ⟨r1, e⟩ ⟨r2, e'⟩ rfl
    obtain ⟨u, _, g1, g2, π, rfl⟩ := conf H hkl hk hl
    obtain ⟨n0, hn0⟩ := nf_ex H u
    have k1 := ih _ w1 ⟨r1, e⟩ ⟨g1.trans hn0.1, hn0.2⟩ rfl
    have h2 := nf_s H π hn0
    have k2 := ih _ w2 ⟨g2.trans h2.1, h2.2⟩ ⟨r2, e'⟩ rfl
    exact k1.trans' H (Eqv.trans' H ⟨π, rfl⟩ k2)

/-- the two flows have one end -/
def Jn (f : B → V → V) (s : Equiv.Perm B → V → V) (c : V → B → K) (t : K → ℤ) (v v' : V) : Prop := ∃ o o', Nf f c t v o ∧ Nf f c t v' o' ∧ Eqv s o o'

theorem jn_eqv : Equivalence (Jn f s c t) where
  refl v := by obtain ⟨o, h⟩ := nf_ex H v; exact ⟨o, o, h, h, .refl' H _⟩
  symm := fun ⟨o, o', a, b, e⟩ => ⟨o', o, b, a, e.symm' H⟩
  trans := fun ⟨o, o', a, b, e⟩ ⟨p, p', a', b', e'⟩ => ⟨o, p', a, b', e.trans' H ((nf_uniq H b a').trans' H e')⟩

theorem jn_red {v v' : V} (r : Relation.ReflTransGen (Red f c t) v v') : Jn f s c t v v' := by
  obtain ⟨o, h⟩ := nf_ex H v'
  exact ⟨o, o, ⟨r.trans h.1, h.2⟩, h, .refl' H _⟩

theorem jn_s (π : Equiv.Perm B) (v : V) : Jn f s c t v (s π v) := by
  obtain ⟨o, h⟩ := nf_ex H v
  exact ⟨o, _, h, nf_s H π h, π, rfl⟩

/-- a tilt keeps the end: an inner one by `nf_uniq`, another one because `m` more tilts at the label go back and are inner -/
theorem jn_f (k : B) (v : V) : Jn f s c t v (f k v) := by
  by_cases h0 : Inn f c t v k
  · exact jn_red H (.single ⟨k, h0, rfl⟩)
  · refine (jn_eqv H).symm (jn_red H ?_)
    have h1 := H.f1 v k (not_lt.1 h0)
    have h2 : ∀ i ≤ m, Relation.ReflTransGen (Red f c t) (f k v) ((f k)^[i] (f k v)) := by
      intro i hi
      induction i with
      | zero => exact .refl
      | succ i ih =>
        refine (ih (by omega)).tail ⟨k, ?_, iterate_succ_apply' _ _ _⟩
        have := h1 i (by omega)
        rwa [iterate_succ_apply'] at this
    have h3 := h2 m le_rfl
    rwa [← iterate_succ_apply, H.per] at h3

/-- **THE FLOW** (PLAN-N 5.7, "one to one"). If `V` is connected by tilts and changes of the labels, then a class is given by the places of its labels. -/
theorem inj (con : ∀ v v' : V, Relation.EqvGen (fun a b => (∃ k, b = f k a) ∨ ∃ π, b = s π a) v v') : Injective c := by
  have finj : ∀ k, Injective (f k) := fun k => by
    have : Injective ((f k)^[m] ∘ f k) := fun a b e => by
      have e : (f k)^[m + 1] a = (f k)^[m + 1] b := e
      rwa [H.per, H.per] at e
    exact this.of_comp
  have hJ : ∀ v v', Jn f s c t v v' := fun v v' => by
    induction con v v' with
    | rel a b h =>
      rcases h with ⟨k, rfl⟩ | ⟨π, rfl⟩
      · exact jn_f H k _
      · exact jn_s H π _
    | refl a => exact (jn_eqv H).refl a
    | symm a b _ ih => exact (jn_eqv H).symm ih
    | trans a b d _ _ ih ih' => exact (jn_eqv H).trans ih ih'
  have fol : ∀ {v o : V}, Relation.ReflTransGen (Red f c t) v o → ∀ v', c v = c v' → ∃ o', Relation.ReflTransGen (Red f c t) v' o' ∧ c o = c o' ∧ (o = o' → v = v') := by
    intro v o r
    induction r with
    | refl => exact fun v' e => ⟨v', .refl, e, fun h => h⟩
    | tail _ h ih =>
      obtain ⟨k, h1, rfl⟩ := h
      intro v' e
      obtain ⟨o', a, b, d⟩ := ih v' e
      refine ⟨f k o', a.tail ⟨k, ?_, rfl⟩, H.det _ _ b k, fun h => d (finj k h)⟩
      unfold Inn at *; rwa [← b, ← H.det _ _ b k]
  intro v v' e
  obtain ⟨o, r, n⟩ := nf_ex H v
  obtain ⟨o', r', e', i⟩ := fol r v' e
  have n' : ∀ k, ¬ Inn f c t o' k := fun k hk => n k (by unfold Inn at *; rwa [e', H.det _ _ e' k])
  obtain ⟨p, p', a, a', a''⟩ := hJ v v'
  obtain ⟨π, rfl⟩ := (nf_uniq H ⟨r, n⟩ a).trans' H (a''.trans' H (nf_uniq H a' ⟨r', n'⟩))
  have h1 : π = 1 := Equiv.ext fun b => (H.cinj o (by rw [Equiv.Perm.one_apply]; exact ((H.sc π o b).symm.trans (congrFun e'.symm _)))).symm
  exact i (by rw [h1, H.s1])

end

end HOMEON.FLOW

end

section

namespace HOMEON

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

open KTWIST (TwGen Aut3)

open TOPN (GoodN TA)

universe v u

section Cat

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

variable {B : Type} {X Y Z V Y' Z' : B → C} {k l : B}

/-- the tilt at `k` keeps the member `j` if there is no map to `X_k[1]` -/
theorem fwd_stay (t : Fwd X k Y) {j : B} (hj : j ≠ k) (h : HZ (X j) ((X k)⟦(1:ℤ)⟧)) : Nonempty (Y j ≅ X j) := by
  rcases t.2 j hj with h1 | ⟨-, a, b, c, hc, -⟩
  · exact h1.2
  · exact absurd (h c) hc

/-- after the tilts at `k` and at `l` there is no change of the member `X_k[1]`, because `Hom(X_k[1], X_l[1]) = 0` -/
theorem fwd_two (hX : SMC X) (hkl : k ≠ l) (t : Fwd X k Y) (h : HZ (X l) ((X k)⟦(1:ℤ)⟧)) (t2 : Fwd Y l Z) : Nonempty (Z k ≅ (X k)⟦(1:ℤ)⟧) ∧ Nonempty (Z l ≅ (X l)⟦(1:ℤ)⟧) := by
  obtain ⟨e⟩ := t.1
  obtain ⟨f⟩ := fwd_stay t hkl.symm h
  obtain ⟨g⟩ := t2.1
  obtain ⟨i⟩ := fwd_stay t2 hkl (((hz_shift (1:ℤ)).2 (hX.orth k l hkl)).iso e (shi 1 f))
  exact ⟨⟨i ≪≫ e⟩, ⟨g ≪≫ shi 1 f⟩⟩

theorem name_uniq (hZ : SMC Z) {A : C} {i j : B} (a : Nonempty (A ≅ Z i)) (b : Nonempty (A ≅ Z j)) : i = j := by
  by_contra h
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  have h0 := hZ.orth i j h (a.symm ≪≫ b).hom
  exact hZ.nz i ((IsZero.iff_id_eq_zero _).2 (by rw [← (a.symm ≪≫ b).hom_inv_id, h0, zero_comp]))

variable [Fintype B]

/-- **THE SQUARE** -/
theorem square (hX : SMC X) (hY : SMC Y) (hY' : SMC Y') (hZ : SMC Z) (hZ' : SMC Z') (rX : ∀ i, HZ (X i) ((X i)⟦(1:ℤ)⟧)) (rY : ∀ i, HZ (Y i) ((Y i)⟦(1:ℤ)⟧)) (rY' : ∀ i, HZ (Y' i) ((Y' i)⟦(1:ℤ)⟧))
    (hkl : k ≠ l) (t1 : Fwd X k Y) (t2 : Fwd Y l Z) (t1' : Fwd X l Y') (t2' : Fwd Y' k Z') (h1 : HZ (X l) ((X k)⟦(1:ℤ)⟧)) (h2 : HZ (X k) ((X l)⟦(1:ℤ)⟧)) :
    ∃ π : B ≃ B, (∀ i, Nonempty (Z i ≅ Z' (π i))) ∧ π k = k ∧ π l = l := by
  obtain ⟨f⟩ := fwd_stay t1 hkl.symm h1
  obtain ⟨f'⟩ := fwd_stay t1' hkl h2
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := fwd_two hX hkl t1 h1 t2
  obtain ⟨⟨b'⟩, ⟨a'⟩⟩ := fwd_two hX hkl.symm t1' h2 t2'
  obtain ⟨π, hπ⟩ := m1e Z Z' hZ hZ' fun E => by
    rw [t2.up_iff hY (rY l), t1.up_iff hX (rX k), t2'.up_iff hY' (rY' k), t1'.up_iff hX (rX l)]
    constructor
    · rintro ⟨⟨c1, c2⟩, c3⟩
      exact ⟨⟨c1, HZ.isoR c3 f.symm⟩, HZ.isoR c2 f'⟩
    · rintro ⟨⟨c1, c2⟩, c3⟩
      exact ⟨⟨c1, HZ.isoR c3 f'.symm⟩, HZ.isoR c2 f⟩
  exact ⟨π, hπ, (name_uniq hZ' ⟨a ≪≫ a'.symm⟩ (hπ k)).symm, (name_uniq hZ' ⟨b ≪≫ b'.symm⟩ (hπ l)).symm⟩

/-- the two triangles of a tilt that changes the member `j` -/
theorem fwd_chg (hX : SMC X) (t : Fwd X k Y) {j : B} (hj : j ≠ k) (h : ¬ HZ (X j) ((X k)⟦(1:ℤ)⟧)) :
    (Module.finrank ℂ (X j ⟶ (X k)⟦(1:ℤ)⟧) = 1 ∧ ∃ (a : X k ⟶ Y j) (b : Y j ⟶ X j) (c : X j ⟶ (X k)⟦(1:ℤ)⟧), c ≠ 0 ∧ Triangle.mk a b c ∈ distTriang C) ∧
    Module.finrank ℂ (Y k ⟶ (Y j)⟦(1:ℤ)⟧) = 1 ∧ ∃ (a : Y j ⟶ X j) (b : X j ⟶ Y k) (c : Y k ⟶ (Y j)⟦(1:ℤ)⟧), c ≠ 0 ∧ Triangle.mk a b c ∈ distTriang C := by
  refine ⟨(t.2 j hj).resolve_left fun h0 => h h0.1, ((Fwd.bwd hX t).2 j hj).resolve_left fun h0 => ?_⟩
  obtain ⟨-, a, b, c, hc, H⟩ := (t.2 j hj).resolve_left fun h0 => h h0.1
  obtain ⟨e⟩ := h0.2
  have h1 := h0.1
  obtain ⟨⟨ek⟩, -⟩ := t
  have hu : a = 0 := by
    have : HZ (X k) (Y j) := (hz_shift (1:ℤ)).1 (HZ.isoL h1 ek.symm)
    exact this a
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₁ _ H (𝟙 _) (by dsimp; simp [hu])
  rw [hz_z0.1 (hX.hzgen k j (by norm_num : (0:ℤ) < 1)) s, zero_comp] at hs
  exact hX.nz k ((isZero_shift 1).1 ((IsZero.iff_id_eq_zero _).2 hs))

theorem ne_hz {A D : C} {c : A ⟶ D} (hc : c ≠ 0) : ¬ HZ A D := fun h => hc (h c)

/-- **THE PENTAGON**: `X_l` has a map to `X_k[1]`, `X_k` has no map to `X_l[1]`. The tilts at `k`, `l`, `k` and at `l`, `k` end in one collection, with `k` and `l` exchanged, and each tilt of the long side changes the other of the two members -/
theorem pentagon (hX : SMC X) (hY : SMC Y) (hZ : SMC Z) (hV : SMC V) (hY' : SMC Y') (hZ' : SMC Z') (rX : ∀ i, HZ (X i) ((X i)⟦(1:ℤ)⟧)) (rY : ∀ i, HZ (Y i) ((Y i)⟦(1:ℤ)⟧)) (rZ : ∀ i, HZ (Z i) ((Z i)⟦(1:ℤ)⟧)) (rY' : ∀ i, HZ (Y' i) ((Y' i)⟦(1:ℤ)⟧))
    (hkl : k ≠ l) (t1 : Fwd X k Y) (t2 : Fwd Y l Z) (t3 : Fwd Z k V) (t1' : Fwd X l Y') (t2' : Fwd Y' k Z') (h1 : ¬ HZ (X l) ((X k)⟦(1:ℤ)⟧)) (h2 : HZ (X k) ((X l)⟦(1:ℤ)⟧)) :
    ¬ HZ (Y k) ((Y l)⟦(1:ℤ)⟧) ∧ ¬ HZ (Z l) ((Z k)⟦(1:ℤ)⟧) ∧ ∃ π : B ≃ B, (∀ i, Nonempty (V i ≅ Z' (π i))) ∧ π k = l ∧ π l = k := by
  obtain ⟨⟨-, a, b, c, hc, H⟩, d1, a1, b1, c1, hc1, H1⟩ := fwd_chg hX t1 hkl.symm h1
  have g1 := ne_hz hc1
  obtain ⟨⟨-, a2, b2, c2, hc2, H2⟩, d3, a3, b3, c3, hc3, H3⟩ := fwd_chg hY t2 hkl g1
  have g2 := ne_hz hc3
  obtain ⟨⟨-, a4, b4, c4, hc4, H4⟩, -⟩ := fwd_chg hZ t3 hkl.symm g2
  obtain ⟨i1⟩ := INVAR.mid_uniq d1 hc2 hc1 H2 H1
  obtain ⟨i2⟩ := INVAR.mid_uniq d3 hc4 hc3 H4 H3
  obtain ⟨ek⟩ := t1.1
  obtain ⟨e3⟩ := t3.1
  obtain ⟨f'⟩ := fwd_stay t1' hkl h2
  obtain ⟨⟨b'⟩, ⟨a'⟩⟩ := fwd_two hX hkl.symm t1' h2 t2'
  obtain ⟨π, hπ⟩ := m1e V Z' hV hZ' fun E => by
    rw [t3.up_iff hZ (rZ k), t2.up_iff hY (rY l), t1.up_iff hX (rX k), t2'.up_iff hY' (rY' k), t1'.up_iff hX (rX l)]
    constructor
    · rintro ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩
      exact ⟨⟨c1, HZ.isoR c4 i1.symm⟩, HZ.isoR c2 f'⟩
    · rintro ⟨⟨c1, c2⟩, c3⟩
      have c4 : HZ E (X k) := HZ.isoR c3 f'.symm
      exact ⟨⟨⟨c1, c4⟩, (Tri.of H).hzR c4 c2⟩, HZ.isoR c2 i1⟩
  refine ⟨g1, g2, π, hπ, ?_, ?_⟩
  · exact (name_uniq hZ' ⟨e3 ≪≫ shi 1 i1 ≪≫ b'.symm⟩ (hπ k)).symm
  · exact (name_uniq hZ' ⟨i2 ≪≫ ek ≪≫ a'.symm⟩ (hπ l)).symm

end Cat

end HOMEON

end

section

namespace HOMEON

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

open KTWIST (TwGen Aut3)

open TOPN (GoodN TA Sph)

universe v u

section Cat

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

variable {B : Type} {N : ℤ} {T : C ⥤ C}

/-- **5.3 (b)**. `X 0, X 1, ...` a chain of forward tilts at the label `k`, all `GoodN`; `T` the twist in `X 0 k`: then `T` sends `X (N - 1)` to `X 0`, label by label. -/
theorem chain_twist (hF : NONCYC.HomFin C) (hN : 3 ≤ N) (X : ℕ → B → C) (k : B) (g : ∀ r, GoodN N (X r)) (t : ∀ r, Fwd (X r) k (X (r + 1))) (hT : TA N T (X 0 k)) (ha : Aut3 T) (n : ℕ) (hn : (n : ℤ) = N - 1) (j : B) :
    Nonempty (T.obj (X n j) ≅ X 0 j) := by
  have hk : ∀ r : ℕ, Nonempty (X r k ≅ (X 0 k)⟦(r : ℤ)⟧) := fun r => by
    induction r with
    | zero => exact ⟨(sh0 _).symm⟩
    | succ r ih =>
      obtain ⟨e⟩ := (t r).1
      obtain ⟨f⟩ := ih
      exact ⟨e ≪≫ shi 1 f ≪≫ shc _ (by push_cast; ring)⟩
  have hTr := ha.1
  by_cases hj : j = k
  · subst hj
    obtain ⟨e⟩ := hk n
    obtain ⟨f⟩ := hT.self (n : ℤ) 0 (by omega)
    exact ⟨T.mapIso e ≪≫ f ≪≫ sh0 _⟩
  have ns : ∀ d : ℤ, d ≠ 0 → d ≠ N → HZ (X 0 k) ((X 0 k)⟦d⟧) := fun d h1 h2 => (NONCYC.hz_iff hF).1 (((g 0).sph k d).trans (if_neg (by omega)))
  have stay : ∀ r : ℕ, HZ (X r j) ((X 0 k)⟦(r : ℤ) + 1⟧) → Nonempty (X (r + 1) j ≅ X r j) := fun r h => by
    obtain ⟨f⟩ := hk r
    exact fwd_stay (t r) hj (h.isoR (shi 1 f ≪≫ shc _ rfl))
  by_cases h0 : ∀ d : ℤ, HZ (X 0 j) ((X 0 k)⟦d⟧)
  · have h1 : ∀ r : ℕ, Nonempty (X r j ≅ X 0 j) := fun r => by
      induction r with
      | zero => exact ⟨Iso.refl _⟩
      | succ r ih =>
        obtain ⟨e⟩ := ih
        obtain ⟨f⟩ := stay r (HZ.isoL (h0 _) e)
        exact ⟨f ≪≫ e⟩
    obtain ⟨e⟩ := h1 n
    obtain ⟨f⟩ := hT.zero (X 0 j) fun m => by
      by_contra h2
      have h3 : ¬ HZ (X 0 k) ((X 0 j)⟦-m⟧) := fun h => h2 (REACH.hz_src (l := -m) (by omega) h)
      exact (g 0).dual (d' := N + m) (by omega) h3 (h0 _)
    exact ⟨T.mapIso e ≪≫ f⟩
  · obtain ⟨e, he⟩ := not_forall.1 h0
    have e1 := (g 0).pos hj he
    have e2 := (g 0).pos (Ne.symm hj) ((g 0).dual (d' := N - e) (by omega) he)
    have uq : ∀ d : ℤ, d ≠ e → HZ (X 0 j) ((X 0 k)⟦d⟧) := fun d hd => by
      by_contra h; exact hd ((g 0).uniq j k hj _ _ h he)
    have key : ∀ r : ℕ, (r : ℤ) ≤ N - 1 → ((r : ℤ) < e → Nonempty (X r j ≅ X 0 j)) ∧ (e ≤ r → Nonempty (T.obj (X r j) ≅ X 0 j) ∧ Tri ((X 0 k)⟦e - 1⟧) (X r j) (X 0 j)) := fun r => by
      induction r with
      | zero => exact fun _ => ⟨fun _ => ⟨Iso.refl _⟩, fun h => by push_cast at h; omega⟩
      | succ r ih =>
        intro hr
        push_cast at hr
        obtain ⟨i1, i2⟩ := ih (by omega)
        rcases lt_trichotomy ((r : ℤ) + 1) e with h | h | h
        · refine ⟨fun _ => ?_, fun h' => by push_cast at h'; omega⟩
          obtain ⟨p⟩ := i1 (by omega)
          obtain ⟨f⟩ := stay r (HZ.isoL (uq _ (by omega)) p)
          exact ⟨f ≪≫ p⟩
        · refine ⟨fun h' => by push_cast at h'; omega, fun _ => ?_⟩
          obtain ⟨p⟩ := i1 (by omega)
          obtain ⟨f⟩ := hk r
          have hT' := (hT.shift ha (r : ℤ)).iso ha f.symm
          rcases (g r).place_fwd hF hN hT' (t r) hj with ⟨z, -⟩ | ⟨z, ⟨q⟩⟩
          · exact absurd (HZ.iso z p.symm ((shc _ h).symm ≪≫ shi 1 f.symm)) he
          · exact ⟨⟨q ≪≫ p⟩, z.iso (eqToIso (by rw [← h]; simp) ≪≫ f.symm) (Iso.refl _) p.symm⟩
        · refine ⟨fun h' => by push_cast at h'; omega, fun _ => ?_⟩
          obtain ⟨⟨q⟩, z⟩ := i2 (by omega)
          obtain ⟨f⟩ := stay r (z.hzL ((hz_sh (n := e - 1) (a := r + 2 - e) (by ring)).2 (ns _ (by omega) (by omega))) (uq _ (by omega)))
          exact ⟨⟨T.mapIso f ≪≫ q⟩, z.iso (Iso.refl _) f (Iso.refl _)⟩
    exact ((key n (by omega)).2 (by omega)).1

end Cat

end HOMEON

end

section

namespace HOMEON

open FLATCHARTS FLATCHARTS.PM

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

open KTWIST (TwGen Aut3)

open TOPN (GoodN TA)

open CONFN (Nxt LF Tilts Fam)

universe v u

structure Plc {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} (F : Nxt P) (B : Type) [Fintype B] [DecidableEq B] {W : Type} [Group W] {K : Type} (wa : W → X → X) (pl : X → K) (tm : K → ℤ) (L h : ℤ) (m : ℕ) : Prop where
  hL : 2 * h < L
  t0 : ∀ A ∈ P.F, ∀ a ∈ A, 0 ≤ tm (pl a) ∧ tm (pl a) < L
  stp : ∀ D : B → X, LF P D → ∀ k, ∃ d, 0 < d ∧ d ≤ h ∧ (tm (pl (F.fl D k k)) = tm (pl (D k)) + d ∨ tm (pl (F.fl D k k)) = tm (pl (D k)) + d - L) ∧
    ∀ l, l ≠ k → F.col D l k = 1 → ∃ j : ℤ, tm (pl (D k)) < tm (pl (D l)) + j * L ∧ tm (pl (D l)) + j * L < tm (pl (D k)) + d
  f1 : ∀ D : B → X, LF P D → ∀ k, tm (pl (F.fl D k k)) ≤ tm (pl (D k)) → ∀ i < m, tm (pl ((fun D => F.fl D k)^[i] (F.fl D k) k)) < tm (pl ((fun D => F.fl D k)^[i + 1] (F.fl D k) k))
  eqv : ∀ (w : W) (D : B → X), LF P D → ∀ k, F.fl (fun i => wa w (D i)) k = fun i => wa w (F.fl D k i)
  adj : ∀ D : B → X, LF P D → ∀ A' ∈ P.F, (im D ∩ A').card + 1 = (im D).card → ∃ k i, im ((fun D => F.fl D k)^[i] D) = A'

section Cat

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

variable {B : Type} [Fintype B] [DecidableEq B] {S Y Y' Z Z' : B → C}

theorem fwd_perm {k : B} (t : Fwd Y k Z) (σ : B ≃ B) : Fwd (Y ∘ σ) (σ.symm k) (Z ∘ σ) := by
  obtain ⟨k, rfl⟩ := σ.surjective k
  rw [Equiv.symm_apply_apply]
  exact ⟨t.1, fun j hj => t.2 (σ j) fun h => hj (σ.injective h)⟩

theorem smc_perm (σ : B ≃ B) (h : SMC (Y ∘ σ)) : SMC Y where
  neg i j m hm := by
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    exact h.neg i j m hm
  orth i j hij := by
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    exact h.orth i j fun e => hij (congrArg σ e)
  one i := by
    obtain ⟨i, rfl⟩ := σ.surjective i
    exact h.one i
  gen E := by
    obtain ⟨m, hm⟩ := h.gen E
    exact ⟨m, (CONFN.up_re (Z := Y) (Z' := Y ∘ σ) (σ := σ) fun i => ⟨Iso.refl _⟩).1 hm⟩

theorem good_perm {N : ℤ} (σ : B ≃ B) (h : GoodN N (Y ∘ σ)) : GoodN N Y where
  smc := smc_perm σ h.smc
  sph i := by
    obtain ⟨i, rfl⟩ := σ.surjective i
    exact h.sph i
  perf i := by
    obtain ⟨i, rfl⟩ := σ.surjective i
    exact h.perf i
  le_one i j hij d := by
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    exact h.le_one i j (fun e => hij (congrArg σ e)) d
  uniq i j hij d d' h1 h2 := by
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    exact h.uniq i j (fun e => hij (congrArg σ e)) d d' h1 h2

/-- `Y` is a reachable collection up to the names of the labels -/
def Rc (S Y : B → C) : Prop := ∃ σ : B ≃ B, Rch S (Y ∘ σ)

theorem Rc.fwd {k : B} (h : Rc S Y) (t : Fwd Y k Z) : Rc S Z := by
  obtain ⟨σ, h⟩ := h
  exact ⟨σ, .fwd h (fwd_perm t σ)⟩

theorem cls_iso' {E E' : C} (h : Nonempty (E ≅ E')) : cls E = cls E' := CONFN.cls_iso h

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} {F : Nxt P} {e : (B → C) → B → B → ℤ} {R : B → (B → B → ℤ) → (B → B → ℤ) → Prop} {As : B → X} {a : (B → C) → B → X}

variable {W : Type} [Group W] {K : Type} {wa : W → X → X} {pl : X → K} {tm : K → ℤ} {L h N : ℤ} {m : ℕ} {s : C → Prop}

open Classical in
/-- the labelled facet of a collection with other names -/
noncomputable def ah (a : (B → C) → B → X) (S Y : B → C) : B → X := if h : Rc S Y then a (Y ∘ h.choose) ∘ h.choose.symm else a Y

section Fm

variable (hA : Fam F S e As a)

include hA

theorem ah_eq {σ : B ≃ B} (h : Rch S (Y ∘ σ)) : ah a S Y = a (Y ∘ σ) ∘ σ.symm := by
  have h' : Rc S Y := ⟨σ, h⟩
  unfold ah
  rw [dif_pos h', hA.names (Y ∘ σ) (Y ∘ h'.choose) (h'.choose.trans σ.symm) h h'.choose_spec fun i => ⟨eqToIso (by simp)⟩]
  funext b; simp

theorem ah_rch (h : Rch S Y) : ah a S Y = a Y := ah_eq hA (σ := Equiv.refl B) h

theorem ah_names (σ : B ≃ B) (h : Rc S Y) (i : ∀ i, Nonempty (Y' i ≅ Y (σ i))) : Rc S Y' ∧ ah a S Y' = ah a S Y ∘ σ := by
  obtain ⟨τ, h⟩ := h
  have h1 : Rch S (Y' ∘ (τ.trans σ.symm)) := REACH.rch_iso (fun j => by have := i (σ.symm (τ j)); simp only [Equiv.apply_symm_apply] at this; exact ⟨this.some.symm⟩) h
  refine ⟨⟨_, h1⟩, ?_⟩
  rw [ah_eq hA h, ah_eq hA h1, hA.names (Y ∘ τ) (Y' ∘ (τ.trans σ.symm)) (Equiv.refl B) h h1 fun j => by have := i (σ.symm (τ j)); simp only [Equiv.apply_symm_apply] at this; exact this]
  funext b; simp

theorem ah_tilt {k : B} (h : Rc S Y) (t : Fwd Y k Z) : ah a S Z = F.fl (ah a S Y) k := by
  obtain ⟨σ, h⟩ := h
  have t' := fwd_perm t σ
  rw [ah_eq hA h, ah_eq hA (.fwd h t' : Rch S (Z ∘ σ)), hA.tilt _ _ _ h t', CONFN.fl_perm]

theorem ah_lf (h : Rc S Y) : LF P (ah a S Y) := by
  obtain ⟨σ, h⟩ := h
  rw [ah_eq hA h]; exact CONFN.LF_perm (hA.lf _ h).1 _

end Fm

/-- a map to `Y_k[1]` gives the colour 1 -/
theorem col_one (T : Tilts S e R) (hA : Fam F S e As a) (h : Rc S Y) {k l : B} (hl : l ≠ k) (t : Fwd Y k Z) (h1 : ¬ HZ (Y l) ((Y k)⟦(1:ℤ)⟧)) : F.col (ah a S Y) l k = 1 := by
  obtain ⟨σ, h⟩ := h
  have t' := fwd_perm t σ
  rw [ah_eq hA h, CONFN.col_perm, (hA.lf _ h).2]
  have c := (T.cls _ _ _ h t').2 (σ.symm l) fun e => hl (σ.symm.injective e)
  obtain ⟨-, f, g, d, -, H⟩ := (t.2 l hl).resolve_left fun h0 => h1 h0.1
  have c2 : cls (Z l) = cls (Y k) + cls (Y l) := cls_add _ H
  simp only [Function.comp, Equiv.apply_symm_apply] at c
  rw [c2, add_comm] at c
  have c3 := add_left_cancel c
  by_contra h0
  rw [if_neg h0, zero_smul] at c3
  obtain ⟨b, hb⟩ := CONFN.basY T h
  have := b.ne_zero (σ.symm k)
  rw [hb] at this
  exact this (by simpa using c3)

/-- the collections with names, reachable up to the names -/
def Lc (S : B → C) : Type _ := {Y : B → C // Rc S Y}

/-- one class: a functor of `𝒢` sends one to the other, label by label -/
def Rl (s : C → Prop) (S : B → C) : Setoid (Lc S) where
  r Y Y' := ∃ Θ, TwGen s Θ ∧ ∀ i, Nonempty (Θ.obj (Y.1 i) ≅ Y'.1 i)
  iseqv := {
    refl := fun Y => ⟨𝟭 C, .id, fun i => ⟨Iso.refl _⟩⟩
    symm := fun ⟨Θ, h, i⟩ => by
      obtain ⟨Ω, hΩ, j, -⟩ := h.exists_inv
      exact ⟨Ω, hΩ, fun b => ⟨Ω.mapIso (i b).some.symm ≪≫ (j _).some⟩⟩
    trans := fun ⟨Θ, h, i⟩ ⟨Θ', h', i'⟩ => ⟨Θ ⋙ Θ', h.comp h', fun b => ⟨Θ'.mapIso (i b).some ≪≫ (i' b).some⟩⟩ }

/-- **the inputs of 5.7 and 5.8**: `T`, `A`: 5.5; `inv`: 5.6; `good`, `tw`: G2 for `N`; `sym`, `plc`: the fan -/
structure In (N : ℤ) (s : C → Prop) (S : B → C) (F : Nxt P) (e : (B → C) → B → B → ℤ) (R : B → (B → B → ℤ) → (B → B → ℤ) → Prop) (As : B → X) (a : (B → C) → B → X) [MulAction W E] [TopologicalSpace E]
    (wa : W → X → X) (pl : X → K) (tm : K → ℤ) (L h : ℤ) (m : ℕ) : Prop where
  hN : (m : ℤ) + 2 = N
  h3 : 3 ≤ N
  T : Tilts S e R
  A : Fam F S e As a
  fin : NONCYC.HomFin C
  good : ∀ Y, Rch S Y → GoodN N Y
  tw : ∀ Y, Rch S Y → ∀ k, ∃ Ψ : C ⥤ C, TwGen s Ψ ∧ TA N Ψ (Y k)
  inv : ∀ Θ, TwGen s Θ → ∀ Y, Rch S Y → Rch S (fun i => Θ.obj (Y i)) ∧ ∃ w : W, ∀ i, a (fun i => Θ.obj (Y i)) i = wa w (a Y i)
  sym : Sym P W wa pl
  plc : Plc F B wa pl tm L h m

variable [MulAction W E] [TopologicalSpace E] (H : In N s S F e R As a wa pl tm L h m)

include H

theorem In.gd (h : Rc S Y) : GoodN N Y := by obtain ⟨σ, h⟩ := h; exact good_perm σ (H.good _ h)

theorem In.rig (h : Rc S Y) (k : B) : HZ (Y k) ((Y k)⟦(1:ℤ)⟧) := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨k, rfl⟩ := σ.surjective k
  exact (H.T.rigid _ h).2 k

theorem In.ex (h : Rc S Y) (k : B) : ∃ Z, Fwd Y k Z :=
  (m2f Y k (H.gd h).smc (H.rig h k)).1 fun j hj => by
    have h1 := (H.gd h).le_one j k hj 1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h2 | h2
    · exact .inl ((NONCYC.hz_iff H.fin).1 h2)
    · exact .inr h2

/-- two tilts at one label are isomorphic, label by label -/
theorem fwd_uniq {k : B} (t : Fwd Y k Z) (t' : Fwd Y k Z') (i : B) : Nonempty (Z i ≅ Z' i) := by
  by_cases hi : i = k
  · subst hi; exact ⟨t.1.some ≪≫ t'.1.some.symm⟩
  · rcases t.2 i hi with ⟨h1, h2⟩ | ⟨h1, a, b, c, hc, H1⟩
    · exact ⟨h2.some ≪≫ (fwd_stay t' hi h1).some.symm⟩
    · obtain ⟨-, a', b', c', hc', H1'⟩ := (t'.2 i hi).resolve_left fun h0 => hc (h0.1 c)
      exact INVAR.mid_uniq h1 hc hc' H1 H1'

omit H in
/-- the forward tilt, chosen -/
noncomputable def In.nx (Y : Lc S) (k : B) : Lc S := ⟨(H.ex Y.2 k).choose, Y.2.fwd (H.ex Y.2 k).choose_spec⟩

theorem In.nx_t (Y : Lc S) (k : B) : Fwd Y.1 k (H.nx Y k).1 := (H.ex Y.2 k).choose_spec

/-- the forward tilt on the classes -/
noncomputable def In.f (k : B) : Quotient (Rl s S) → Quotient (Rl s S) := Quotient.map (fun Y => H.nx Y k) fun Y Y' ⟨Θ, h, i⟩ =>
  ⟨Θ, h, fun b => by
    have t := REACH.fwd_iso i (fun b => ⟨Iso.refl _⟩) (h.aut.fwd (H.nx_t Y k))
    exact fwd_uniq H t (H.nx_t Y' k) b⟩

theorem In.f_mk {k : B} (Y Z : Lc S) (t : Fwd Y.1 k Z.1) : H.f k (Quotient.mk (Rl s S) Y) = Quotient.mk (Rl s S) Z :=
  Quotient.sound ⟨𝟭 C, .id, fun b => fwd_uniq H (H.nx_t Y k) t b⟩

variable (s S) in
omit H in
/-- the change of the names -/
def sgp (π : Equiv.Perm B) : Quotient (Rl s S) → Quotient (Rl s S) := Quotient.map (fun Y => ⟨Y.1 ∘ π.symm, by obtain ⟨σ, h⟩ := Y.2; exact ⟨σ.trans π, by simpa [Function.comp_def] using h⟩⟩)
  fun Y Y' ⟨Θ, h, i⟩ => ⟨Θ, h, fun b => i _⟩

/-- the places of the labels -/
noncomputable def In.c : Quotient (Rl s S) → B → K := Quotient.lift (fun Y b => pl (ah a S Y.1 b)) fun Y Y' ⟨Θ, hΘ, i⟩ => by
  funext b
  obtain ⟨σ, h⟩ := Y.2
  obtain ⟨h1, w, h2⟩ := H.inv Θ hΘ _ h
  have h3 : Rch S (Y'.1 ∘ σ) := REACH.rch_iso (fun j => i (σ j)) h1
  have h4 := H.A.names _ (Y'.1 ∘ σ) (Equiv.refl B) h1 h3 fun j => ⟨(i (σ j)).some.symm⟩
  show pl (ah a S Y.1 b) = pl (ah a S Y'.1 b)
  rw [ah_eq H.A h, ah_eq H.A h3, h4]
  show _ = pl (a (fun i => Θ.obj ((Y.1 ∘ σ) i)) (σ.symm b))
  rw [h2, H.sym.plw w _ (H.A.lf _ h).1.2 _ (mem_im _ _)]; rfl

/-- `k` changes `l` -/
def In.chg (_ : In N s S F e R As a wa pl tm L h m) (v : Quotient (Rl s S)) (k l : B) : Prop := ∃ Y : Lc S, Quotient.mk (Rl s S) Y = v ∧ ¬ HZ (Y.1 l) ((Y.1 k)⟦(1:ℤ)⟧)

omit H in
theorem chg_all {Y Y' : Lc S} (h : (Rl s S).r Y Y') {k l : B} (h1 : ¬ HZ (Y'.1 l) ((Y'.1 k)⟦(1:ℤ)⟧)) : ¬ HZ (Y.1 l) ((Y.1 k)⟦(1:ℤ)⟧) := fun h0 => h1 (by
  obtain ⟨Θ, h, i⟩ := h
  obtain ⟨j⟩ := h.aut.shi (Y.1 k) 1
  obtain ⟨_, ⟨_, _⟩, _, _⟩ := h.aut
  exact (REACH.hz_map0 Θ h0).iso (i l).some.symm (shi 1 (i k).some.symm ≪≫ j.symm))

/-- equal places: one element of `W` -/
theorem In.wtr {D D' : B → X} (hD : LF P D) (hD' : LF P D') (h : ∀ i, pl (D i) = pl (D' i)) : ∃ w : W, D' = fun i => wa w (D i) := by
  obtain ⟨w, hw⟩ := H.sym.trans _ hD.2 _ hD'.2 (by
    ext x; constructor
    · rintro ⟨_, hx, rfl⟩; obtain ⟨i, rfl⟩ := CONFN.mem_im'.1 (Finset.mem_coe.1 hx); exact ⟨_, CONFN.mem_im D' i, (h i).symm⟩
    · rintro ⟨_, hx, rfl⟩; obtain ⟨i, rfl⟩ := CONFN.mem_im'.1 (Finset.mem_coe.1 hx); exact ⟨_, CONFN.mem_im D i, h i⟩)
  refine ⟨w, funext fun i => ?_⟩
  have h1 := CONFN.mem_im D' i
  rw [hw, Finset.mem_image] at h1
  obtain ⟨x, hx, e⟩ := h1
  obtain ⟨j, rfl⟩ := CONFN.mem_im'.1 hx
  have h2 : j = i := hD.1 (H.sym.plinj _ hD.2 (Finset.mem_coe.2 (CONFN.mem_im D j)) (Finset.mem_coe.2 (CONFN.mem_im D i)) (by rw [h i, ← e, H.sym.plw w _ hD.2 _ hx]))
  rw [← e, h2]

theorem In.f_iter (k : B) (Y : Lc S) (r : ℕ) : (H.f k)^[r] (Quotient.mk (Rl s S) Y) = Quotient.mk (Rl s S) ((fun Y => H.nx Y k)^[r] Y) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

theorem In.ah_iter (k : B) (Y : Lc S) (r : ℕ) : ah a S ((fun Y => H.nx Y k)^[r] Y).1 = (fun D => F.fl D k)^[r] (ah a S Y.1) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; exact ah_tilt H.A (Subtype.property _) (H.nx_t _ k)

/-- **the flow of 5.7 on the classes of the reachable collections** -/
theorem In.sys : FLOW.Sys (Quotient (Rl s S)) B K H.f (sgp S s) H.c tm H.chg L h m where
  hL := H.plc.hL
  t0 v b := by induction v using Quotient.inductionOn with | h Y => exact (H.plc.t0 _ (ah_lf H.A Y.2).2 _ (mem_im _ b)).1
  t1 v b := by induction v using Quotient.inductionOn with | h Y => exact (H.plc.t0 _ (ah_lf H.A Y.2).2 _ (mem_im _ b)).2
  cinj v := by
    induction v using Quotient.inductionOn with
    | h Y => exact fun b b' e => (ah_lf H.A Y.2).1 (H.sym.plinj _ (ah_lf H.A Y.2).2 (Finset.mem_coe.2 (mem_im _ b)) (Finset.mem_coe.2 (mem_im _ b')) e)
  fix v k j hj := by
    induction v using Quotient.inductionOn with
    | h Y =>
      show pl (ah a S (H.nx Y k).1 j) = pl (ah a S Y.1 j)
      rw [ah_tilt H.A Y.2 (H.nx_t Y k), Nxt.fl, Function.update_of_ne hj]
  det v v' e k := by
    induction v using Quotient.inductionOn with
    | h Y =>
    induction v' using Quotient.inductionOn with
    | h Y' =>
      obtain ⟨w, hw⟩ := H.wtr (ah_lf H.A Y.2) (ah_lf H.A Y'.2) fun i => congrFun e i
      funext b
      show pl (ah a S (H.nx Y k).1 b) = pl (ah a S (H.nx Y' k).1 b)
      rw [ah_tilt H.A Y.2 (H.nx_t Y k), ah_tilt H.A Y'.2 (H.nx_t Y' k), hw, H.plc.eqv w _ (ah_lf H.A Y.2) k, H.sym.plw w _ (CONFN.fl_LF F (ah_lf H.A Y.2) k).2 _ (mem_im _ b)]
  stp v k := by
    induction v using Quotient.inductionOn with
    | h Y =>
      obtain ⟨d, h1, h2, h3, h4⟩ := H.plc.stp _ (ah_lf H.A Y.2) k
      refine ⟨d, h1, h2, ?_, fun l hl ⟨Y', e, hc⟩ => h4 l hl (col_one H.T H.A Y.2 hl (H.nx_t Y k) (chg_all (Quotient.exact e.symm) hc))⟩
      show tm (pl (ah a S (H.nx Y k).1 k)) = tm (pl (ah a S Y.1 k)) + d ∨ tm (pl (ah a S (H.nx Y k).1 k)) = tm (pl (ah a S Y.1 k)) + d - L
      rw [ah_tilt H.A Y.2 (H.nx_t Y k)]; exact h3
  per v k := by
    induction v using Quotient.inductionOn with
    | h Y =>
      rw [H.f_iter]
      obtain ⟨σ, hσ⟩ := Y.2
      obtain ⟨Ψ, h1, h2⟩ := H.tw _ hσ (σ.symm k)
      simp only [Function.comp, Equiv.apply_symm_apply] at h2
      exact Quotient.sound ⟨Ψ, h1, chain_twist H.fin H.h3 (fun r => ((fun Y => H.nx Y k)^[r] Y).1) k (fun r => H.gd (Subtype.property _))
        (fun r => by rw [Function.iterate_succ_apply']; exact H.nx_t _ k) h2 h1.aut (m + 1) (by have := H.hN; push_cast; omega)⟩
  f1 v k h0 i hi := by
    induction v using Quotient.inductionOn with
    | h Y =>
      have e : ah a S (H.nx Y k).1 = F.fl (ah a S Y.1) k := ah_tilt H.A Y.2 (H.nx_t Y k)
      have h1 := H.plc.f1 _ (ah_lf H.A Y.2) k (by rw [← e]; exact h0) i hi
      have e2 : ∀ r, H.c ((H.f k)^[r] (H.f k (Quotient.mk (Rl s S) Y))) k = pl ((fun D => F.fl D k)^[r] (F.fl (ah a S Y.1) k) k) := fun r => by
        rw [show H.f k (Quotient.mk (Rl s S) Y) = Quotient.mk (Rl s S) (H.nx Y k) from rfl, H.f_iter, ← e, ← H.ah_iter]; rfl
      rw [e2, e2]; exact h1
  sq v k l hkl h1 h2 := by
    induction v using Quotient.inductionOn with
    | h Y =>
      let Y1 := H.nx Y k; let Z := H.nx Y1 l; let Y2 := H.nx Y l; let Z' := H.nx Y2 k
      have t1 := H.nx_t Y k; have t2 := H.nx_t Y1 l; have t3 := H.nx_t Y l; have t4 := H.nx_t Y2 k
      obtain ⟨π, e, ek, el⟩ := square (H.gd Y.2).smc (H.gd Y1.2).smc (H.gd Y2.2).smc (H.gd Z.2).smc (H.gd Z'.2).smc (H.rig Y.2) (H.rig Y1.2) (H.rig Y2.2) hkl t1 t2 t3 t4
        (by_contra fun h0 => h1 ⟨Y, rfl, h0⟩) (by_contra fun h0 => h2 ⟨Y, rfl, h0⟩)
      have hn := (ah_names H.A π Z'.2 e).2
      have hπ : ∀ i, π i = i := fun i => by
        by_cases hk : i = k
        · rw [hk, ek]
        by_cases hl : i = l
        · rw [hl, el]
        refine ((ah_lf H.A Z'.2).1 ?_)
        have := congrFun hn i
        rw [ah_tilt H.A Y1.2 t2, ah_tilt H.A Y.2 t1, Nxt.fl, Function.update_of_ne hl, Nxt.fl, Function.update_of_ne hk] at this
        rw [show ah a S Z'.1 (π i) = (ah a S Z'.1 ∘ π) i from rfl, ← this, ah_tilt H.A Y2.2 t4, ah_tilt H.A Y.2 t3, Nxt.fl, Function.update_of_ne hk, Nxt.fl, Function.update_of_ne hl]
      exact Quotient.sound (⟨𝟭 C, .id, fun i => by have := e i; rw [hπ] at this; exact this⟩ : (Rl s S).r Z Z')
  pent v k l hkl h1 := by
    obtain ⟨Y, rfl, h1⟩ := h1
    let Y1 := H.nx Y k; let Z := H.nx Y1 l; let V := H.nx Z k; let Y2 := H.nx Y l; let Z' := H.nx Y2 k
    have h2 : HZ (Y.1 k) ((Y.1 l)⟦(1:ℤ)⟧) := by
      by_contra h0
      have h3 := (H.gd Y.2).dual (d' := N - 1) (by omega) h1
      have := (H.gd Y.2).uniq k l hkl _ _ h0 h3
      have := H.h3
      omega
    have t1 := H.nx_t Y k; have t2 := H.nx_t Y1 l; have t3 := H.nx_t Z k
    obtain ⟨c1, c2, π, e, ek, el⟩ := pentagon (H.gd Y.2).smc (H.gd Y1.2).smc (H.gd Z.2).smc (H.gd V.2).smc (H.gd Y2.2).smc (H.gd Z'.2).smc (H.rig Y.2) (H.rig Y1.2) (H.rig Z.2) (H.rig Y2.2) hkl t1 t2 t3 (H.nx_t Y l) (H.nx_t Y2 k) h1 h2
    refine ⟨⟨Y1, rfl, c1⟩, ⟨Z, rfl, c2⟩, ?_⟩
    have hn := (ah_names H.A π Z'.2 e).2
    have hπ : ∀ i, π i = Equiv.swap k l i := fun i => by
      by_cases hk : i = k
      · rw [hk, ek, Equiv.swap_apply_left]
      by_cases hl : i = l
      · rw [hl, el, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne hk hl]
      refine ((ah_lf H.A Z'.2).1 ?_)
      have := congrFun hn i
      rw [ah_tilt H.A Z.2 t3, ah_tilt H.A Y1.2 t2, ah_tilt H.A Y.2 t1, Nxt.fl, Function.update_of_ne hk, Nxt.fl, Function.update_of_ne hl, Nxt.fl, Function.update_of_ne hk] at this
      rw [show ah a S Z'.1 (π i) = (ah a S Z'.1 ∘ π) i from rfl, ← this, ah_tilt H.A Y2.2 (H.nx_t Y2 k), ah_tilt H.A Y.2 (H.nx_t Y l), Nxt.fl, Function.update_of_ne hk, Nxt.fl, Function.update_of_ne hl]
    show Quotient.mk (Rl s S) V = Quotient.mk (Rl s S) ⟨Z'.1 ∘ (Equiv.swap k l).symm, _⟩
    exact Quotient.sound ⟨𝟭 C, .id, fun i => by have := e i; rw [hπ] at this; exact this⟩
  s1 v := by induction v using Quotient.inductionOn with | h Y => rfl
  sm π ρ v := by induction v using Quotient.inductionOn with | h Y => rfl
  sf π k v := by
    induction v using Quotient.inductionOn with
    | h Y =>
      refine (H.f_mk _ _ ?_).symm
      have := fwd_perm (H.nx_t Y k) π.symm
      simpa using this
  sc π v b := by
    induction v using Quotient.inductionOn with
    | h Y =>
      show pl (ah a S (Y.1 ∘ π.symm) (π b)) = pl (ah a S Y.1 b)
      rw [(ah_names H.A π.symm Y.2 (Y' := Y.1 ∘ π.symm) fun i => ⟨Iso.refl _⟩).2]; simp

/-- the classes are connected by tilts and names -/
theorem In.con (v v' : Quotient (Rl s S)) : Relation.EqvGen (fun a b => (∃ k, b = H.f k a) ∨ ∃ π, b = sgp S s π a) v v' := by
  have hS : Rch S S := .base fun i => ⟨Iso.refl _⟩
  have key : ∀ Y (h : Rch S Y), Relation.EqvGen (fun a b => (∃ k, b = H.f k a) ∨ ∃ π, b = sgp S s π a) (Quotient.mk (Rl s S) ⟨S, Equiv.refl B, hS⟩) (Quotient.mk (Rl s S) ⟨Y, Equiv.refl B, h⟩) := by
    intro Y h
    induction h with
    | @base Y i =>
      have : Quotient.mk (Rl s S) ⟨S, Equiv.refl B, hS⟩ = Quotient.mk (Rl s S) ⟨Y, Equiv.refl B, .base i⟩ := Quotient.sound ⟨𝟭 C, .id, fun b => ⟨(i b).some.symm⟩⟩
      rw [this]; exact .refl _
    | @fwd Y Z k hY t ih => exact ih.trans _ _ _ (.rel _ _ (.inl ⟨k, (H.f_mk ⟨Y, _⟩ ⟨Z, _⟩ t).symm⟩))
    | @bwd Y Z k hY t ih =>
      have r := H.T.rigid Y hY
      exact ih.trans _ _ _ ((Relation.EqvGen.rel _ _ (.inl ⟨k, (H.f_mk ⟨Z, Equiv.refl B, .bwd hY t⟩ ⟨Y, _⟩ ((m2b Y k r.1 (r.2 k)).2 Z t).2.2).symm⟩)).symm _ _)
  have key2 : ∀ v, Relation.EqvGen (fun a b => (∃ k, b = H.f k a) ∨ ∃ π, b = sgp S s π a) (Quotient.mk (Rl s S) ⟨S, Equiv.refl B, hS⟩) v := fun v => by
    induction v using Quotient.inductionOn with
    | h Y =>
      obtain ⟨σ, h⟩ := Y.2
      refine (key _ h).trans _ _ _ (.rel _ _ (.inr ⟨σ, Quotient.sound ⟨𝟭 C, .id, fun i => ⟨eqToIso (by simp)⟩⟩⟩))
  exact ((key2 v).symm _ _).trans _ _ _ (key2 v')

/-- **5.7, one to one, with the labels** -/
theorem In.one (hY : Rch S Y) (hY' : Rch S Y') (π : B ≃ B) (h0 : ∀ i, pl (a Y i) = pl (a Y' (π i))) : ∃ Θ, TwGen s Θ ∧ ∀ i, Nonempty (Θ.obj (Y i) ≅ Y' (π i)) := by
  have r : Rc S (Y' ∘ π) := ⟨π.symm, by simpa [Function.comp_def] using hY'⟩
  refine Quotient.exact (FLOW.inj H.sys H.con (a₁ := Quotient.mk (Rl s S) ⟨Y, Equiv.refl B, hY⟩) (a₂ := Quotient.mk (Rl s S) ⟨Y' ∘ π, r⟩) (funext fun i => ?_))
  show pl (ah a S Y i) = pl (ah a S (Y' ∘ π) i)
  have h1 := congrFun (ah_names H.A π (Y := Y') (Y' := Y' ∘ π) ⟨Equiv.refl B, hY'⟩ fun i => ⟨Iso.refl _⟩).2 i
  rw [ah_rch H.A hY, h1, ah_rch H.A hY']; exact h0 i

/-- **5.7, onto**: the facets are connected by next flips, up to `W` -/
theorem In.ont : ∀ D ∈ P.F, ∃ Y, Rch S Y ∧ pl '' (im (a Y) : Set X) = pl '' (D : Set X) := by
  have hS : Rch S S := .base fun i => ⟨Iso.refl _⟩
  have step : ∀ A A', A ∈ P.F → A' ∈ P.F → (A ∩ A').card + 1 = A.card → (∃ Y, Rch S Y ∧ pl '' (im (a Y) : Set X) = pl '' (A : Set X)) → ∃ Y, Rch S Y ∧ pl '' (im (a Y) : Set X) = pl '' (A' : Set X) := by
    rintro A A' hA hA' hc ⟨Y, hY, e⟩
    have lY := (H.A.lf Y hY).1
    obtain ⟨w, hw⟩ := H.sym.trans _ lY.2 _ hA e
    have iw : Function.Injective fun i => wa w (a Y i) := fun i j h => lY.1 (H.sym.plinj _ lY.2 (Finset.mem_coe.2 (mem_im _ i)) (Finset.mem_coe.2 (mem_im _ j)) (by
      rw [← H.sym.plw w _ lY.2 _ (mem_im _ i), ← H.sym.plw w _ lY.2 _ (mem_im _ j)]; exact congrArg pl h))
    have ew : im (fun i => wa w (a Y i)) = A := by
      ext x; rw [hw]; simp only [mem_im', CONFN.mem_im', Finset.mem_image]
      exact ⟨fun ⟨b, h⟩ => ⟨_, ⟨b, rfl⟩, h⟩, fun ⟨_, ⟨b, rfl⟩, h⟩ => ⟨b, h⟩⟩
    have lw : LF P (fun i => wa w (a Y i)) := ⟨iw, by show im _ ∈ _; rw [ew]; exact hA⟩
    obtain ⟨k, i, hi⟩ := H.plc.adj _ lw A' hA' (by rw [ew]; exact hc)
    have it : ∀ r, ∃ Z, Rch S Z ∧ (fun D => F.fl D k)^[r] (fun i => wa w (a Y i)) = fun i => wa w (a Z i) := fun r => by
      induction r with
      | zero => exact ⟨Y, hY, rfl⟩
      | succ r ih =>
        obtain ⟨Z, hZ, e⟩ := ih
        obtain ⟨Z', t⟩ := H.ex ⟨Equiv.refl B, hZ⟩ k
        refine ⟨Z', .fwd hZ t, ?_⟩
        rw [Function.iterate_succ_apply', e, H.plc.eqv w _ (H.A.lf Z hZ).1 k, H.A.tilt Z Z' k hZ t]
    obtain ⟨Z, hZ, e2⟩ := it i
    refine ⟨Z, hZ, ?_⟩
    rw [← hi, e2]
    ext x
    simp only [Set.mem_image, Finset.mem_coe, mem_im']
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨_, ⟨j, rfl⟩, H.sym.plw w _ (H.A.lf Z hZ).1.2 _ (mem_im _ j)⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨_, ⟨j, rfl⟩, (H.sym.plw w _ (H.A.lf Z hZ).1.2 _ (mem_im _ j)).symm⟩
  intro D hD
  have lS := (H.A.lf S hS).1
  have z0 := P.uni (P.self lS.2) 0 0 (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ => rfl) 0 (by simp)
  have g := P.gal 0 (P.self lS.2) (fun i _ => congrFun z0.1 i) (fun i _ => congrFun z0.2 i) (P.self hD) (fun i _ => congrFun z0.1 i) (fun i _ => congrFun z0.2 i)
  have : ∀ q : Finset X × Finset X, q = (D, D) → ∃ Y, Rch S Y ∧ pl '' (im (a Y) : Set X) = pl '' (q.1 : Set X) := by
    rintro q rfl
    generalize ((D, D) : Finset X × Finset X) = q at g
    induction g with
    | refl => exact ⟨S, hS, rfl⟩
    | tail _ h ih =>
      obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, h3 | h3⟩ := h
      · rw [← h3.1]; exact ih
      · exact step _ _ (P.lkF h1).1 (P.lkF h2).1 h3.2 ih
  exact this _ rfl

/-- **the input list of 5.8** -/
theorem In.inp (hB : HEARTS.G5b S) (hG : CELLS.G4b S) : Inp s S P W wa pl a where
  smc Y hY := (H.T.rigid Y hY).1
  basis := H.T.bas
  g4b := hG
  heart := hB
  lf Y hY := (H.A.lf Y hY).1
  fwd Y k Y' hY t := by
    have lY := (H.A.lf Y hY)
    have e := H.A.tilt Y Y' k hY t
    refine ⟨fun x => if F.q (im (a Y)) x (a Y k) = 1 then 1 else 0, fun j => if F.q (im (a Y)) (a Y j) (a Y k) = 1 then 1 else 0, fun A₀ h1 h2 => ?_, fun j hj => ⟨?_, by push_cast; rfl, ?_⟩, (H.T.cls Y Y' k hY t).1⟩
    · rw [e, Nxt.fl, Function.update_self]; exact F.flip lY.1.2 _ (mem_im _ k) A₀ h1 h2
    · rw [e, Nxt.fl, Function.update_of_ne hj]
    · rw [(H.T.cls Y Y' k hY t).2 j hj, ← lY.2, Nxt.col, if_neg hj]; rfl
  perm Y Y' hY hY' π i b := congrFun (H.A.names Y' Y π hY' hY i) b
  inv := H.inv
  inj Y Y' hY hY' π h0 := H.one hY hY' π h0
  onto := H.ont

end Cat

end HOMEON

end

section

namespace HOMEON

open FLATCHARTS FLATCHARTS.PM

open F1 F16 FUSSPL VIII11M FMSH

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the place of a vertex `[x; y]`: the class of `x` up to the shift, as a set of lifts -/
def plc (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v : Set ((ℤ × B) × (B →₀ ℝ))) : Set (ℤ × B) := {x | ∃ y, v = cl χ st m x y}

open Classical in
/-- the time in `[0, L)` of a place -/
noncomputable def tmc (χ : Bicolouring cs) (m : ℕ) (s : Set (ℤ × B)) : ℤ := if h : s.Nonempty then h.some.1 % Lp χ m else 0

end Defs

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C C' : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))}

include hM hst in
theorem plc_cl (x : ℤ × B) (u : V) : plc χ st m (cl χ st m x u) = {z | SL χ st m x z} := by
  ext z; constructor
  · rintro ⟨u', h⟩
    obtain ⟨k, h1, -⟩ := (cl_iff hM χ hst).1 h
    exact ⟨k, h1⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, (cl_iff hM χ hst).2 ⟨k, rfl, rfl⟩⟩

theorem tmc_sl (x : ℤ × B) : tmc χ m {z | SL χ st m x z} = x.1 % LL := by
  have h : ({z | SL χ st m x z} : Set (ℤ × B)).Nonempty := ⟨shk χ st m 0 x, 0, rfl⟩
  unfold tmc
  rw [dif_pos h]
  obtain ⟨k, hk⟩ := h.some_mem
  rw [hk]
  show (x.1 + k * LL) % LL = _
  exact Int.add_mul_emod_self_right _ _ _

include hM hst in
theorem tm_cl (x : ℤ × B) (u : V) : tmc χ m (plc χ st m (cl χ st m x u)) = x.1 % LL := by rw [plc_cl hM χ hst, tmc_sl]

/-- `W` on the data of a facet -/
theorem fct_W (w : W) (h : Fct χ st m C y f A) : Fct χ st m C (fun x => ρ cs w (y x)) (fun s => w * f s) (Wa cs w '' A) where
  clu := h.clu
  vec v := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (h.vec u).1 hu
      exact ⟨a, ha, Wa_cl χ w _ _⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, (h.vec _).2 ⟨a, ha, rfl⟩, Wa_cl χ w _ _⟩
  tw a ha := by
    show ρ cs w (y _) = _
    rw [h.tw a ha, sgv_map]
  el s a ha := by
    show ρ cs w (y a) = _
    rw [h.el s a ha, rho_mul]

theorem Wa_inv' (w : W) (v : Cl) : Wa cs w⁻¹ (Wa cs w v) = v := by
  have := Wa_inv (cs := cs) w⁻¹ v
  rwa [inv_inv] at this

theorem isCf_W (w : W) {δ : ℤ} {a b : Cl} {r : ℝ} (h : IsCf χ st m δ A a b r) : IsCf χ st m δ (Wa cs w '' A) (Wa cs w a) (Wa cs w b) r := by
  obtain ⟨C, y, f, hF, x, hx, z, y', hz, rfl, rfl, h0, h1, G, hG, e⟩ := h
  exact ⟨C, _, _, fct_W χ w hF, x, hx, z, ρ cs w y', hz, Wa_cl χ w _ _, Wa_cl χ w _ _, h0, h1, G, hG, e⟩

open Classical in
theorem cf_W (w : W) (δ : ℤ) (a b : Cl) : cf χ st m δ (Wa cs w '' A) (Wa cs w a) (Wa cs w b) = cf χ st m δ A a b := by
  have h : (fun r => IsCf χ st m δ (Wa cs w '' A) (Wa cs w a) (Wa cs w b) r) = fun r => IsCf χ st m δ A a b r := by
    funext r
    refine propext ⟨fun h => ?_, isCf_W χ w⟩
    have h1 := isCf_W χ w⁻¹ h
    rwa [Wa_inv', Wa_inv', Set.image_image, show (fun x => Wa cs w⁻¹ (Wa cs w x)) = (id : Cl → Cl) from funext fun x => Wa_inv' w x, Set.image_id] at h1
  unfold cf
  exact congrArg (fun P : ℝ → Prop => if h : ∃ r, P r then h.choose else 0) h

include hM hm2 hst in
/-- the coordinates of `w z` -/
theorem psi_W (w : W) (z : V × V) : psiV χ st m (FUSSRAY.wL cs w z) = (fun i => psiV χ st m z (Wa cs w⁻¹ i)) ∧ phiV χ st m (FUSSRAY.wL cs w z) = fun i => phiV χ st m z (Wa cs w⁻¹ i) := by
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
  have hl : LK χ st m A A' := h.1
  have he : z = ∑ a ∈ A, psiV χ st m z a • rv χ m false a + ∑ b ∈ A', phiV χ st m z b • rv χ m true b := h.eq
  have hp : ∀ i, i ∉ A → psiV χ st m z i = 0 := h.2.1
  have hq : ∀ i, i ∉ A' → phiV χ st m z i = 0 := h.2.2
  have hw : FUSSRAY.wL cs w z = ∑ a ∈ A, psiV χ st m z a • rv χ m false (Wa cs w a) + ∑ b ∈ A', phiV χ st m z b • rv χ m true (Wa cs w b) := by
    conv_lhs => rw [he]
    rw [map_add, map_sum, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a ha => by rw [map_smul, W_rv χ w false (fcs_vtx χ hl.1 ha)]
    · exact Finset.sum_congr rfl fun a ha => by rw [map_smul, W_rv χ w true (fcs_vtx χ hl.2.1 ha)]
  have ex : ∀ (S : Finset Cl) (p : Cl → ℝ) (b : Bool), ∑ a ∈ WF cs w S, p (Wa cs w⁻¹ a) • rv χ m b a = ∑ a ∈ S, p a • rv χ m b (Wa cs w a) := fun S p b => by
    unfold WF
    rw [Finset.sum_image fun a _ a' _ e => Wa_inj w e]
    exact Finset.sum_congr rfl fun a _ => by rw [Wa_inv']
  have ez : ∀ (S : Finset Cl) (p : Cl → ℝ), (∀ i, i ∉ S → p i = 0) → ∀ i, i ∉ WF cs w S → p (Wa cs w⁻¹ i) = 0 := fun S p hS i hi =>
    hS _ fun h2 => hi (by have := Finset.mem_image_of_mem (Wa cs w) h2; rwa [Wa_inv] at this)
  exact (MP hM χ hm2 hst).uni (lk_WF hM χ hm2 hst w hl) (fun i => psiV χ st m z (Wa cs w⁻¹ i)) (fun i => phiV χ st m z (Wa cs w⁻¹ i)) (fun i => (MP hM χ hm2 hst).psi0 z _) (fun i => (MP hM χ hm2 hst).phi0 z _) (ez _ _ hp) (ez _ _ hq) _
    (by
      show FUSSRAY.wL cs w z = ∑ a ∈ WF cs w A, psiV χ st m z (Wa cs w⁻¹ a) • rv χ m false a + ∑ b ∈ WF cs w A', phiV χ st m z (Wa cs w⁻¹ b) • rv χ m true b
      rw [ex, ex]; exact hw)

include hM hm2 hst in
theorem at_W (w : W) {z : V × V} {A B' : Finset Cl} (h : (MP hM χ hm2 hst).At z A B') : (MP hM χ hm2 hst).At (FUSSRAY.wL cs w z) (WF cs w A) (WF cs w B') := by
  have hz : ∀ (S : Finset Cl) (i : Cl), i ∉ WF cs w S → Wa cs w⁻¹ i ∉ S := fun S i hi h2 => hi (by have := Finset.mem_image_of_mem (Wa cs w) h2; rwa [Wa_inv] at this)
  refine ⟨lk_WF hM χ hm2 hst w h.1, fun i hi => ?_, fun i hi => ?_⟩
  · show psiV χ st m _ i = 0
    rw [(psi_W hM χ hm2 hst w z).1]
    exact h.2.1 _ (hz _ i hi)
  · show phiV χ st m _ i = 0
    rw [(psi_W hM χ hm2 hst w z).2]
    exact h.2.2 _ (hz _ i hi)

theorem WF_coe (w : W) (A : Finset Cl) : ((WF cs w A : Finset Cl) : Set Cl) = Wa cs w '' (A : Set Cl) := by unfold WF; rw [Finset.coe_image]

omit [Fintype B] [DecidableEq B] [Finite W] in
/-- `W` acts on `V × V`, on both parts -/
@[instance_reducible]
noncomputable def actW (cs : CoxeterSystem M W) : MulAction W (V × V) where
  smul w z := FUSSRAY.wL cs w z
  one_smul z := by
    show FUSSRAY.wL cs 1 z = z
    unfold FUSSRAY.wL
    simp only [LinearMap.prodMap_apply]
    rw [rho_one, rho_one]
  mul_smul a b z := by
    show FUSSRAY.wL cs (a * b) z = FUSSRAY.wL cs a (FUSSRAY.wL cs b z)
    unfold FUSSRAY.wL
    simp only [LinearMap.prodMap_apply]
    rw [rho_mul, rho_mul]

theorem wL_cont (w : W) : Continuous fun z : V × V => FUSSRAY.wL cs w z := by
  have h1 : Continuous (F16.CoxeterSystem.geometricRepresentation cs w : V →ₗ[ℝ] V) := LinearMap.continuous_of_finiteDimensional _
  exact (h1.comp continuous_fst).prodMk (h1.comp continuous_snd)

/-- **the group `W` on the fan of `K(W,m)`** -/
theorem symW : letI := actW cs; Sym (MP hM χ hm2 hst) W (Wa cs) (plc χ st m) := by
  letI := actW cs
  have hm : 1 ≤ m := by omega
  have mF : ∀ {A : Finset Cl}, A ∈ (MP hM χ hm2 hst).F → ∃ C y f, Fct χ st m C y f (A : Set Cl) := fun h => fct_of hM χ hm hst h
  refine ⟨fun w => wL_cont w, fun w z A ⟨B', h⟩ => ⟨WF cs w B', at_W hM χ hm2 hst w h⟩, fun w z A ⟨B', h⟩ a ha => ?_, fun w A hA a ha => ?_, fun A hA v hv v' hv' e => ?_, fun A hA A' hA' e => ?_⟩
  · have h' := at_W hM χ hm2 hst w h
    show (MP hM χ hm2 hst).QA (WF cs w A) (FUSSRAY.wL cs w z) (Wa cs w a) = _
    unfold PM.QA
    rw [im_eq h', im_eq h]
    congr 1
    · show ((psiV χ st m (FUSSRAY.wL cs w z) (Wa cs w a) : ℝ) : ℂ) = (psiV χ st m z a : ℝ)
      rw [(psi_W hM χ hm2 hst w z).1]; dsimp only; rw [Wa_inv']
    · congr 2
      show ∑ b ∈ WF cs w B', gV χ st m ((WF cs w A : Finset Cl) : Set Cl) (Wa cs w a) b * phiV χ st m (FUSSRAY.wL cs w z) b = ∑ b ∈ B', gV χ st m (A : Set Cl) a b * phiV χ st m z b
      rw [(psi_W hM χ hm2 hst w z).2, WF_coe]
      conv_lhs => unfold WF
      rw [Finset.sum_image fun a _ a' _ e => Wa_inj w e]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [Wa_inv']
      unfold gV
      rw [cf_W]
  · obtain ⟨C, y, f, hF⟩ := mF hA
    obtain ⟨x, hx, rfl⟩ := (hF.vec a).1 (Finset.mem_coe.2 ha)
    rw [Wa_cl, plc_cl hM χ hst, plc_cl hM χ hst]
  · obtain ⟨C, y, f, hF⟩ := mF hA
    obtain ⟨x, hx, rfl⟩ := (hF.vec v).1 hv
    obtain ⟨x', hx', rfl⟩ := (hF.vec v').1 hv'
    rw [plc_cl hM χ hst, plc_cl hM χ hst] at e
    have h1 : x' ∈ {z | SL χ st m x z} := e ▸ ⟨0, (sh_zero' χ x').symm⟩
    obtain ⟨k, rfl⟩ := h1
    exact (FIVEFLIPS.vtx_lift hM χ hst hF hx k).symm
  · obtain ⟨C, y, f, hF⟩ := mF hA
    obtain ⟨C', y', f', hF'⟩ := mF hA'
    have key : ∀ {C : Set (ℤ × B)} {y f} {A : Set Cl}, Fct χ st m C y f A → ∀ x, x ∈ C ↔ ∃ s ∈ plc χ st m '' A, x ∈ s := fun {C y f A} hF x => by
      constructor
      · intro hx
        exact ⟨_, ⟨_, (hF.vec _).2 ⟨x, hx, rfl⟩, rfl⟩, y x, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, u, rfl⟩
        exact (CONFN.vtx_at hM χ hst hF hv).1
    have eC : C = C' := by ext x; rw [key hF, key hF', e]
    subst eC
    refine ⟨f' 0 * (f 0)⁻¹, Finset.coe_injective ?_⟩
    rw [Finset.coe_image, fct_fac hM χ hm hst hF 0, fac_W, inv_mul_cancel_right]
    exact fct_fac hM χ hm hst hF' 0

end Fan

end HOMEON

end

section

namespace HOMEON

open FLATCHARTS FLATCHARTS.PM

open F1 F16 FUSSPL VIII11M FMSH COLFAN CONFN

open OBCOL (Col COEF SUMN TIMES)

open FIVEFLIPS (Rem)

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C C' : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))}

include hM hm2 hst in
/-- there is only one next flip -/
theorem nF_uq (hA : A ∈ Fs χ st m) {a v : Cl} (ha : a ∈ A) (h : IsN χ st m A a v) : nF χ st m A a = v := by
  have key : ∀ v, IsN χ st m A a v → v ∉ A ∧ LK χ st m A (insert v (A.erase a)) ∧ ∀ A'', LK χ st m A A'' → A'' ≠ A → A.erase a ⊆ A'' → A'' = insert v (A.erase a) := by
    rintro v ⟨C, y, f, a0, e, K, hF, h1, rfl, hc, rfl⟩
    have hP := (MP hM χ hm2 hst).self hA
    obtain ⟨g1, g2, -, g4⟩ := flipB_ex hM χ hm2 hst hF h1 true (q0 := e 1) (c0 := 1) (g := K 0) (by rw [if_pos rfl]; exact isNext hM χ hm2 hst hF.clu h1 hc) A hP fun x hx => by
      have h := (MP hM χ hm2 hst).hs hA _ ha x hx
      change hV χ st m (A : Set Cl) _ x = _ at h
      rw [h]; simp only [bsg]; split_ifs <;> norm_num
    exact ⟨g1, g2, g4⟩
  obtain ⟨a1, a2, a3⟩ := key _ (nF_is hM χ hm2 hst hA ha)
  obtain ⟨b1, b2, -⟩ := key _ h
  have h2 := a3 _ b2 (fun h => b1 (h ▸ Finset.mem_insert_self _ _)) (Finset.subset_insert _ _)
  have h3 : v ∈ insert (nF χ st m A a) (A.erase a) := h2 ▸ Finset.mem_insert_self _ _
  exact ((Finset.mem_insert.1 h3).resolve_right fun h => b1 (Finset.mem_erase.1 h).2).symm

section Cy

variable {N : Set (ℤ × B)} {Y : ℤ × B → B →₀ ℝ} {ν : B →₀ ℝ} {e : ℤ → ℤ × B} {yy : ℤ → ℤ × B → B →₀ ℝ} {ff : ℤ → ℤ → W} {F : ℤ → Set (Set ((ℤ × B) × (B →₀ ℝ)))}

/-- the vertex of `F_i` that is not in the ridge -/
def vx (χ : Bicolouring cs) (st : B → B) (m : ℕ) (e : ℤ → ℤ × B) (yy : ℤ → ℤ × B → V) (i : ℤ) : Cl := cl χ st m (e i) (yy i (e i))

variable (hN : IsRd χ st m N) (c : Cyc χ st m N Y ν e yy ff F)

include hM hm2 hst hN c

theorem cy_mem (i : ℤ) (v : Cl) : v ∈ F i ↔ v = vx χ st m e yy i ∨ ∃ x ∈ N, v = cl χ st m x (Y x) := by
  have hF := c.fct i
  rw [hF.vec]
  constructor
  · rintro ⟨a, ha | ⟨k, rfl⟩, rfl⟩
    · exact .inr ⟨a, ha, by rw [c.same i a ha]⟩
    · exact .inl (FIVEFLIPS.vtx_lift hM χ hst hF (ad_self χ _) k)
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨_, ad_self χ _, rfl⟩
    · exact ⟨x, .inl hx, by rw [c.same i x hx]⟩

theorem cy_ne (i : ℤ) {x : ℤ × B} (hx : x ∈ N) (u : V) : cl χ st m x u ≠ vx χ st m e yy i := fun h =>
  not_SL hM χ (by omega) hst hN (c.lst.cp i) hx (cl_sl hM χ hst h)

theorem cy_chn (i : ℤ) : ∃ K, Chn χ st m (ad χ st m N (e i)) (e i) (fun j => e (i + j)) K ∧ vx χ st m e yy (i + 1) = nwv χ st m (yy i) (e i) (e (i + 1)) (K 0) := by
  have eR : Rem χ st m (ad χ st m N (e i)) (e i) = N := rem_ad hM χ hst hm2 hN (c.lst.cp i)
  choose κ hκ hy using c.relv
  have s : ∀ k t : ℤ, i + (k + t) = i + k + t := fun k t => by ring
  refine ⟨fun j => κ (i + j), ⟨?_, by rw [add_zero], fun k => ?_⟩, ?_⟩
  · rw [eR]
    refine ⟨fun k => c.lst.cp _, fun b hb => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k j hj => ?_, fun k => ?_⟩
    · obtain ⟨k, hk⟩ := c.lst.all b hb; exact ⟨k - i, by rw [add_sub_cancel]; exact hk⟩
    · rw [s]; exact c.lst.lo _
    · rw [s]; exact c.lst.hi _
    · rw [s]; exact c.lst.two _
    · rw [s]; exact c.lst.sh _
    · rw [s]; exact c.lst.val _ j hj
    · rw [s]; exact c.lst.rel _
  · rw [eR, s]; exact hκ _
  · unfold nwv vx
    dsimp only
    rw [add_zero]
    congr 1
    rw [eq_sub_iff_add_eq', hy i]
    exact Finsupp.sum_congr fun x hx => by rw [c.same i x ((hκ i).1 x hx).1]

/-- the next flip of `F_i` at the vertex that is not in the ridge is `F_(i+1)` -/
theorem cy_isN (i : ℤ) (hA : (A : Set Cl) = F i) : IsN χ st m A (vx χ st m e yy i) (vx χ st m e yy (i + 1)) := by
  obtain ⟨K, h1, h2⟩ := cy_chn hM χ hm2 hst hN c i
  exact ⟨_, _, _, e i, _, K, hA ▸ c.fct i, ad_self χ _, rfl, h1, h2⟩

end Cy

variable (hK : COEF χ st m) (hS : SUMN χ st m)

/-- the repeated next flips at one label run through the cycle of the ridge -/
theorem cy_it {D : B → Cl} (hD : LF (MP hM χ hm2 hst) D) (k : B) : ∃ (N : Set (ℤ × B)) (Y : ℤ × B → V) (ν : V) (e : ℤ → ℤ × B) (yy : ℤ → ℤ × B → V) (ff : ℤ → ℤ → W) (F : ℤ → Set Cl),
    IsRd χ st m N ∧ Cyc χ st m N Y ν e yy ff F ∧ D k = vx χ st m e yy 0 ∧
    ∀ i : ℕ, (fun D => (NM hM χ hm2 hst hK hS).fl D k)^[i] D = Function.update D k (vx χ st m e yy i) ∧ (im ((fun D => (NM hM χ hm2 hst hK hS).fl D k)^[i] D) : Set Cl) = F i := by
  obtain ⟨C, y, f, hF⟩ := fct_of hM χ (by omega) hst hD.2
  obtain ⟨a, ha, e0⟩ := (hF.vec _).1 (Finset.mem_coe.2 (mem_im D k))
  obtain ⟨e, yy, ff, F, c, h0, h1, h2, h3⟩ := cyc_ex hM χ hst hm2 hF ha
  have hN := (rd_of hM χ (by omega) hst hF.clu ha).1
  have e1 : D k = vx χ st m e yy 0 := by unfold vx; rw [e0, h0, h3 a ha]
  refine ⟨_, _, _, e, yy, ff, F, hN, c, e1, fun i => ?_⟩
  induction i with
  | zero => exact ⟨by rw [Nat.cast_zero, ← e1, Function.update_eq_self]; rfl, h1.symm⟩
  | succ i ih =>
    obtain ⟨i1, i2⟩ := ih
    have hL : LF (MP hM χ hm2 hst) ((fun D => (NM hM χ hm2 hst hK hS).fl D k)^[i] D) := by
      clear i1 i2
      induction i with
      | zero => exact hD
      | succ i ih => rw [Function.iterate_succ_apply']; exact fl_LF _ ih k
    rw [Function.iterate_succ_apply']
    set D' := (fun D => (NM hM χ hm2 hst hK hS).fl D k)^[i] D with hD'
    have dk : D' k = vx χ st m e yy i := by rw [i1, Function.update_self]
    have q1 : nF χ st m (im D') (D' k) = vx χ st m e yy ((i : ℤ) + 1) :=
      nF_uq hM χ hm2 hst hL.2 (mem_im D' k) (dk ▸ cy_isN hM χ hm2 hst hN c i i2)
    have q2 : (NM hM χ hm2 hst hK hS).fl D' k = Function.update D' k (vx χ st m e yy ((i : ℤ) + 1)) := by
      show Function.update D' k (nF χ st m (im D') (D' k)) = _
      rw [q1]
    refine ⟨?_, ?_⟩
    · show (NM hM χ hm2 hst hK hS).fl D' k = _
      rw [q2, i1, Function.update_idem, Nat.cast_succ]
    · show (CONFN.im ((NM hM χ hm2 hst hK hS).fl D' k) : Set Cl) = _
      rw [im_fl _ hL k]
      show ((insert (nF χ st m (im D') (D' k)) ((CONFN.im D').erase (D' k)) : Finset Cl) : Set Cl) = _
      rw [show CONFN.im D' = im D' from rfl, q1, dk]
      ext v
      rw [Nat.cast_succ, cy_mem hM χ hm2 hst hN c, Finset.coe_insert, Finset.coe_erase, i2]
      refine or_congr Iff.rfl ⟨fun ⟨h4, h5⟩ => ((cy_mem hM χ hm2 hst hN c i v).1 h4).resolve_left h5, ?_⟩
      rintro ⟨x, hx, rfl⟩
      exact ⟨(cy_mem hM χ hm2 hst hN c i _).2 (.inr ⟨x, hx, rfl⟩), cy_ne hM χ hm2 hst hN c i hx _⟩

theorem isN_W (w : W) {a v : Cl} (h : IsN χ st m A a v) : IsN χ st m (WF cs w A) (Wa cs w a) (Wa cs w v) := by
  obtain ⟨C, y, f, a0, e, K, hF, h1, rfl, hc, rfl⟩ := h
  refine ⟨C, _, _, a0, e, K, by rw [WF_coe]; exact fct_W χ w hF, h1, Wa_cl χ w _ _, hc, ?_⟩
  unfold nwv
  rw [Wa_cl, map_sub]
  unfold Finsupp.sum
  rw [map_sum]
  simp only [map_smul]

theorem mod_step {a d L : ℤ} (hL : 0 < L) (h0 : 0 < d) (h1 : d < L) : (a + d) % L = a % L + d ∨ (a + d) % L = a % L + d - L := by
  have b0 := Int.emod_nonneg a hL.ne'
  have b1 := Int.emod_lt_of_pos a hL
  by_cases h : a % L + d < L
  · left
    rw [Int.add_emod, Int.emod_eq_of_lt h0.le h1, Int.emod_eq_of_lt (by omega) h]
  · right
    rw [Int.add_emod, Int.emod_eq_of_lt h0.le h1, ← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]

include hM hm2 hst in
/-- **the places and the times on the fan of `K(W,m)`** -/
theorem plcW : Plc (NM hM χ hm2 hst hK hS) B (Wa cs) (plc χ st m) (tmc χ m) (Lp χ m) χ.order m := by
  have hm : 1 ≤ m := by omega
  have eL : (Lp χ m : ℤ) = m * χ.order + 2 := rfl
  have hhL := h_le_L χ hm2
  have hh : (0 : ℤ) ≤ χ.order := by positivity
  have h2L : 2 * (χ.order : ℤ) < LL := by
    have : (2 : ℤ) * χ.order ≤ m * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) hh
    omega
  have hL0 : 0 < LL := by omega
  have ti : ∀ {e : ℤ → ℤ × B} {yy : ℤ → ℤ × B → V} (i : ℤ), tmc χ m (plc χ st m (vx χ st m e yy i)) = (e i).1 % LL := fun i => tm_cl hM χ hst _ _
  refine ⟨h2L, fun A hA a ha => ?_, fun D hD k => ?_, fun D hD k h1 i hi => ?_, fun w D hD k => ?_, fun D hD A' hA' h1 => ?_⟩
  · obtain ⟨C, y, f, hF⟩ := fct_of hM χ hm hst hA
    obtain ⟨x, hx, rfl⟩ := (hF.vec a).1 (Finset.mem_coe.2 ha)
    rw [tm_cl hM χ hst]
    exact ⟨Int.emod_nonneg _ hL0.ne', Int.emod_lt_of_pos _ hL0⟩
  · obtain ⟨N, Y, ν, e, yy, ff, F, hN, c, e0, hi⟩ := cy_it hM χ hm2 hst hK hS hD k
    have e1 : (NM hM χ hm2 hst hK hS).fl D k k = vx χ st m e yy 1 := by
      have h := congrFun (hi 1).1 k
      rw [Function.update_self] at h
      exact h
    have l0 := c.lst.lo 0
    have l1 := c.lst.hi 0
    rw [zero_add] at l0 l1
    have g1 : 0 < (e 1).1 - (e 0).1 := by omega
    have g2 : (e 1).1 - (e 0).1 ≤ χ.order := by omega
    have g3 : tmc χ m (plc χ st m ((NM hM χ hm2 hst hK hS).fl D k k)) = tmc χ m (plc χ st m (D k)) + ((e 1).1 - (e 0).1) ∨
        tmc χ m (plc χ st m ((NM hM χ hm2 hst hK hS).fl D k k)) = tmc χ m (plc χ st m (D k)) + ((e 1).1 - (e 0).1) - LL := by
      rw [e1, e0, ti 1, ti 0]
      have h := mod_step (a := (e 0).1) (d := (e 1).1 - (e 0).1) hL0 (by omega) (by omega)
      rw [add_sub_cancel] at h
      exact h
    refine ⟨(e 1).1 - (e 0).1, g1, g2, g3, ?_⟩
    · intro l hl hq
      have hF0 : (im D : Set Cl) = F 0 := (hi 0).2
      have hl0 : D l ∈ F 0 := by rw [← hF0]; exact Finset.mem_coe.2 (mem_im D l)
      obtain h3 | ⟨x, hx, h3⟩ := (cy_mem hM χ hm2 hst hN c 0 (D l)).1 hl0
      · exact absurd (hD.1 (h3.trans e0.symm)) hl
      obtain ⟨K, hc, -⟩ := cy_chn hM χ hm2 hst hN c 0
      have hf : Fct χ st m (ad χ st m N (e 0)) (yy 0) (ff 0) (im D : Set Cl) := hF0 ▸ c.fct 0
      have hne : ¬ SL χ st m (e 0) x := fun h => not_SL hM χ hm hst hN (c.lst.cp 0) hx (SL_symm hM χ hst h)
      have hxC : x ∈ ad χ st m N (e 0) := .inl hx
      obtain ⟨q, hq'⟩ := col_ex χ hS hf.clu (ad_self χ _) hxC hne
      have q1 : (q : ℤ) = 1 := by
        rw [← qF_eq hM χ hm2 hst hS hf hxC (ad_self χ _) hne hq', c.same 0 x hx, ← h3]
        have h4 : (NM hM χ hm2 hst hK hS).col D l k = qF χ st m (im D) (D l) (D k) := by unfold Nxt.col; rw [if_neg hl]; rfl
        rw [← hq, h4, e0]; rfl
      obtain ⟨j, x', hj, h5, ⟨p, rfl⟩, h6⟩ := col_pos hM χ hst hS hm2 hf.clu hc (ad_self χ _) hxC hne hq' (by omega)
      obtain rfl : j = 0 := by omega
      obtain ⟨-, b1, b2⟩ := (hc.rel 0).1 _ (Finsupp.mem_support_iff.2 h6)
      simp only [Nat.cast_zero, zero_add, add_zero] at b1 b2
      have h7 : (shk χ st m p x).1 = x.1 + p * LL := rfl
      rw [h7] at b1 b2
      refine ⟨x.1 / LL + p - (e 0).1 / LL, ?_⟩
      rw [h3, e0, tm_cl hM χ hst, ti]
      have d1 := Int.emod_add_mul_ediv x.1 LL
      have d2 := Int.emod_add_mul_ediv (e 0).1 LL
      have d3 : (x.1 / LL + p - (e 0).1 / LL) * LL = LL * (x.1 / LL) + p * LL - LL * ((e 0).1 / LL) := by ring
      rw [d3]
      constructor <;> omega
  · obtain ⟨N, Y, ν, e, yy, ff, F, hN, c, e0, hit⟩ := cy_it hM χ hm2 hst hK hS hD k
    have ek : ∀ i : ℕ, (fun D => (NM hM χ hm2 hst hK hS).fl D k)^[i] ((NM hM χ hm2 hst hK hS).fl D k) k = vx χ st m e yy ((i : ℤ) + 1) := fun i => by
      have := congrFun (hit (i + 1)).1 k
      rwa [Function.update_self, Function.iterate_succ_apply, Nat.cast_succ] at this
    have e1 := ek 0
    rw [Function.iterate_zero, id, Nat.cast_zero, zero_add] at e1
    rw [ek, ek, ti, ti]
    rw [e1, e0, ti, ti] at h1
    have l0 := c.lst.lo 0
    have l1 := c.lst.hi 0
    rw [zero_add] at l0 l1
    have s1 := (mod_step (a := (e 0).1) (d := (e 1).1 - (e 0).1) hL0 (by omega) (by omega))
    rw [add_sub_cancel] at s1
    have s2 : (e 1).1 % LL = (e 0).1 % LL + ((e 1).1 - (e 0).1) - LL := by omega
    have b0 := Int.emod_nonneg (e 1).1 hL0.ne'
    have b1 := Int.emod_lt_of_pos (e 0).1 hL0
    have top : (e ((m : ℤ) + 1)).1 = (e 0).1 + LL := by
      have := c.lst.sh 0
      rw [zero_add] at this
      rw [this]
      show (e 0).1 + 1 * LL = _
      ring
    have m1 := lst_mono χ c.lst (show (1 : ℤ) ≤ (i : ℤ) + 1 by omega)
    have m2 := lst_mono χ c.lst (show ((i : ℤ) + 1) ≤ ((i + 1 : ℕ) : ℤ) + 1 by push_cast; omega)
    have m3 := lst_mono χ c.lst (show ((i + 1 : ℕ) : ℤ) + 1 ≤ (m : ℤ) + 1 by push_cast; omega)
    have d1 := Int.emod_add_mul_ediv (e 1).1 LL
    have hv : ∀ t : ℤ, (e 1).1 ≤ t → t ≤ (e 0).1 + LL → t % LL = t - LL * ((e 1).1 / LL) := fun t t1 t2 => by
      rw [← Int.sub_mul_emod_self_left t LL ((e 1).1 / LL)]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hv _ (by push_cast at *; omega) (by push_cast at *; omega), hv _ (by push_cast at *; omega) (by push_cast at *; omega)]
    push_cast at *; omega
  · have e1 : im (fun i => Wa cs w (D i)) = WF cs w (im D) := by
      unfold im WF; rw [Finset.image_image]; rfl
    have e2 : nF χ st m (im fun i => Wa cs w (D i)) (Wa cs w (D k)) = Wa cs w (nF χ st m (im D) (D k)) := by
      rw [e1]
      refine nF_uq hM χ hm2 hst ?_ (Finset.mem_image_of_mem _ (mem_im D k)) (isN_W χ w (nF_is hM χ hm2 hst hD.2 (mem_im D k)))
      have h := (mem_Fs hM χ hm hst).1 hD.2
      exact (mem_Fs hM χ hm hst).2 (by rw [WF_coe]; exact fcs_W χ w h)
    show Function.update (fun i => Wa cs w (D i)) k (nF χ st m (im fun i => Wa cs w (D i)) (Wa cs w (D k))) = fun i => Wa cs w (Function.update D k (nF χ st m (im D) (D k)) i)
    rw [e2]
    funext i
    by_cases h : i = k
    · subst h; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  · have h2 : (im D \ A').card = 1 := by
      have := Finset.card_sdiff_add_card_inter (im D) A'
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h2
    obtain ⟨k, rfl⟩ := mem_im'.1 (Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)).1
    obtain ⟨N, Y, ν, e, yy, ff, F, hN, c, e0, hit⟩ := cy_it hM χ hm2 hst hK hS hD k
    obtain ⟨j, hj⟩ := c.all (A' : Set Cl) ((mem_Fs hM χ hm hst).1 hA') fun x hx => by
      by_contra h3
      have hF0 : (im D : Set Cl) = F 0 := (hit 0).2
      have h4 : cl χ st m x (Y x) ∈ im D := by
        rw [← Finset.mem_coe, hF0]
        exact (cy_mem hM χ hm2 hst hN c 0 _).2 (.inr ⟨x, hx, rfl⟩)
      have h5 := Finset.mem_singleton.1 (hv ▸ Finset.mem_sdiff.2 ⟨h4, fun h => h3 (Finset.mem_coe.2 h)⟩)
      exact cy_ne hM χ hm2 hst hN c 0 hx _ (h5.trans e0)
    have hp : (0 : ℤ) < 2 * (m + 1) := by positivity
    refine ⟨k, (j % (2 * (m + 1))).toNat, Finset.coe_injective ?_⟩
    rw [(hit _).2, hj, Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'), c.inj]
    exact ⟨-(j / (2 * (m + 1))), by have := Int.emod_add_mul_ediv j (2 * ((m : ℤ) + 1)); linarith⟩

end Fan

end HOMEON

end

section

namespace HOMEON

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD DN FLATCHARTS FLATCHARTS.PM VIII10C.CatStab

open F1 F16 FUSSPL VIII11M FMSH CONFN

open KTWIST (TwGen)

open OBCOL (COEF SUMN TIMES)

open Filter Topology

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- "off the mirrors" of the fan is "on no mirror of `W`" -/
theorem off_iff (z : V × V) : (MP hM χ hm2 hst).Off z ↔ ¬ OnMir cs z := by
  have h3 := flat3 hM χ hm2 hst
  constructor
  · intro hO h
    obtain ⟨A, hA, a, ha, h0, hi⟩ := (h3.2.2.2.2.1 z).1 h
    rw [Stc_eq hM χ hm2 hst] at hA
    obtain ⟨A', hA⟩ := hA
    rw [QU_im hM χ hm2 hst] at hi
    exact (hO A A' hA).1 a ha h0 hi
  · exact fun hz A A' h => ⟨fun a ha h0 hi => hz ((h3.2.2.2.2.1 z).2 ⟨A, by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h⟩, a, ha, h0, by rw [QU_im hM χ hm2 hst]; exact hi⟩),
      fun b hb h0 hi => hz ((h3.2.2.2.2.2 z).2 ⟨A', by rw [Std_eq hM χ hm2 hst]; exact ⟨A, (PM.At_dual _).2 h⟩, b, hb, h0, by rw [QL_re hM χ hm2 hst]; exact hi⟩)⟩

/-- the points of `M°` in the two texts -/
noncomputable def rg : Reg (MP hM χ hm2 hst) ≃ₜ Mo cs := (Homeomorph.refl (V × V)).subtype fun z => off_iff hM χ hm2 hst z

/-- the space `M°/W` in the two texts -/
noncomputable def mw : letI := actW cs; MW (MP hM χ hm2 hst) W ≃ₜ MoW cs :=
  letI := actW cs
  { toEquiv := Quotient.congr (ra := orb (MP hM χ hm2 hst) W) (rb := orbM cs) (rg hM χ hm2 hst).toEquiv fun _ _ => Iff.rfl
    continuous_toFun := by
      refine (isQuotientMap_quotient_mk' (s := orb (MP hM χ hm2 hst) W)).continuous_iff.2 ?_
      exact (continuous_quotient_mk' (s := orbM cs)).comp (rg hM χ hm2 hst).continuous
    continuous_invFun := by
      refine (isQuotientMap_quotient_mk' (s := orbM cs)).continuous_iff.2 ?_
      exact (continuous_quotient_mk' (s := orb (MP hM χ hm2 hst) W)).comp (rg hM χ hm2 hst).symm.continuous }

theorem mw_cm (z : Reg (MP hM χ hm2 hst)) : letI := actW cs; mw hM χ hm2 hst (cm W z) = cmo cs (rg hM χ hm2 hst z) := rfl

/-- a chart with the text `IsFlat` is the chart of `FLATCH4` near its point -/
theorem flat_ev {z₀ : V × V} (hO : (MP hM χ hm2 hst).Off z₀) {As Bs : Finset Cl} (hs : (MP hM χ hm2 hst).At z₀ As Bs) {e : OpenPartialHomeomorph (V × V) (As → ℂ)} (h : IsFlat χ st m z₀ As e) :
    ∀ᶠ z in 𝓝 z₀, e z = (MP hM χ hm2 hst).QF As Bs z := by
  obtain ⟨k1, k2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨h0, h1, h2⟩ := h
  have hn := e.open_source.mem_nhds h0
  refine PM.flat_uniq hO k1 k2 hs e ?_ fun A hA => ?_
  · filter_upwards [hn] with z hz h3 a
    rw [h1 z hz (by rw [Stc_eq hM χ hm2 hst]; exact h3), QU_eq hM χ hm2 hst]
  · obtain ⟨T, hT⟩ := h2 A (by rw [Stc_eq hM χ hm2 hst]; exact hA)
    refine ⟨fun a' a => T a' a, ?_⟩
    filter_upwards [hn] with z hz h3
    funext a'
    rw [hT z hz (by rw [Stc_eq hM χ hm2 hst]; exact h3)]
    unfold PM.TQ
    rw [← Finset.sum_coe_sort A]
    exact Finset.sum_congr rfl fun a _ => by rw [QU_eq hM χ hm2 hst]

theorem QF_cast {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] (P : PM X E) {A A' : Finset X} (h : A = A') (Bs : Finset X) (z : E) (a : A) (a' : A') (e : (a : X) = a') : P.QF A Bs z a = P.QF A' Bs z a' := by
  subst h; rw [Subtype.ext e]

include hM hst in
/-- the places of a facet are its cluster -/
theorem fct_plc {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} (hF : Fct χ st m C y f A) (x : ℤ × B) : x ∈ C ↔ ∃ s ∈ plc χ st m '' A, x ∈ s := by
  constructor
  · intro hx
    exact ⟨_, ⟨_, (hF.vec _).2 ⟨x, hx, rfl⟩, rfl⟩, y x, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, u, rfl⟩
    exact (vtx_at hM χ hst hF hv).1

end Fan

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable (hK : COEF χ st m) (hSu : SUMN χ st m)

/-- the data of 5.7 and 5.8 for `D_N` -/
theorem inN (hQ : REDUC.DynR B) {S : B → DQN B ((m : ℤ) + 2)} (hS : HEARTN.Simples ((m : ℤ) + 2) B S) {a : (B → DQN B ((m : ℤ) + 2)) → B → Set ((ℤ × B) × (B →₀ ℝ))} (ha : Family χ st m S a)
    (hinv : ∀ Θ, TwGen (fun X => ∃ b : B, IsSimpleAtN ((m : ℤ) + 2) b X) Θ → ∃ w : W, ∀ Y, Rch S Y → Rch S (fun i => Θ.obj (Y i)) ∧ ∀ i, a (fun i => Θ.obj (Y i)) i = Wa cs w (a Y i)) :
    letI := actW cs
    In ((m : ℤ) + 2) (fun X => ∃ b : B, IsSimpleAtN ((m : ℤ) + 2) b X) S (NM hM χ hm2 hst hK hSu) (eY ((m : ℤ) + 2)) (RU ((m : ℤ) + 2)) (a S) a (Wa cs) (plc χ st m) (tmc χ m) (Lp χ m) χ.order m := by
  letI := actW cs
  have h3 : (3 : ℤ) ≤ (m : ℤ) + 2 := by omega
  obtain ⟨hb, hs, hTw, -⟩ := TWLINE.inputs h3 hQ hS
  exact
  { hN := rfl
    h3 := h3
    T := tiltsN h3 hQ hS
    A := (fam_iff hM χ hm2 hst hK hSu).1 ⟨ha, rfl⟩
    fin := hb.fin
    good := fun Y hY => TOPN.reach_good hb hs hTw hY
    tw := fun Y hY k => by
      obtain ⟨Θ, -, h, -, -, -, t⟩ := TWLINE.twist_at h3 hQ hS hY k
      exact ⟨Θ, h, t⟩
    inv := fun Θ hΘ Y hY => by
      obtain ⟨w, h⟩ := hinv Θ hΘ
      exact ⟨(h Y hY).1, w, (h Y hY).2⟩
    sym := symW hM χ hm2 hst
    plc := plcW hM χ hm2 hst hK hSu }

include hM hm2 hst in
theorem main (hB : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (hQ : VIII10C.IsOrient M) {S : B → DQN B ((m : ℤ) + 2)} (hS : HEARTN.Simples ((m : ℤ) + 2) B S) {a : (B → DQN B ((m : ℤ) + 2)) → B → Set ((ℤ × B) × (B →₀ ℝ))} (ha : Family χ st m S a)
    (hinv : ∀ Θ, TwGen (fun X => ∃ b : B, IsSimpleAtN ((m : ℤ) + 2) b X) Θ → ∃ w : W, ∀ Y, Rch S Y → Rch S (fun i => Θ.obj (Y i)) ∧ ∀ i, a (fun i => Θ.obj (Y i)) i = Wa cs w (a Y i)) :
    (∀ Y Y', Rch S Y → Rch S Y' → (∀ i, ∃ x y y', a Y i = cl χ st m x y ∧ a Y' i = cl χ st m x y') → ∃ Θ, KTWIST.TwGen (fun X => ∃ b : B, IsSimpleAtN ((m : ℤ) + 2) b X) Θ ∧ ∀ i, Nonempty (Θ.obj (Y i) ≅ Y' i)) ∧
    (∀ C, IsCl χ st m C → ∃ Y, Rch S Y ∧ C = {x | ∃ i y, a Y i = cl χ st m x y}) ∧
    ∃! Ω : StabBrN B ((m : ℤ) + 2) ≃ₜ MoW cs, ∀ (σ : StabN B ((m : ℤ) + 2)) (Y : B → DQN B ((m : ℤ) + 2)), Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) →
      (∃ z : Mo cs, IsPt χ st m (a Y) σ Y z.1) ∧ ∀ z : Mo cs, IsPt χ st m (a Y) σ Y z.1 → Ω (Quotient.mk'' σ) = cmo cs z ∧
        ∀ e, IsFlat χ st m z.1 (CONFN.vs (a Y)) e → ∀ᶠ τ in 𝓝 σ, ∃ z' : Mo cs, z'.1 ∈ e.source ∧ Ω (Quotient.mk'' τ) = cmo cs z' ∧ ∀ i, Complex.I * e z'.1 ⟨a Y i, mem_vs (a Y) i⟩ = τ.Z (Y i) := by
  letI := actW cs
  have hm : 1 ≤ m := by omega
  have h3 : (3 : ℤ) ≤ (m : ℤ) + 2 := by omega
  have hD : REDUC.DynR B := ⟨M, W, inferInstance, inferInstance, cs, hB, hQ⟩
  obtain ⟨hK, hSu, -⟩ := OBCOL.unitProof_COLOUR cs hM hB χ m hm2 st hst
  have H := inN hM χ hm2 hst hK hSu hD hS ha hinv
  obtain ⟨-, -, G, -⟩ := TOPN.unitProof_TOPN ((m : ℤ) + 2) h3 B hD
  obtain ⟨-, g4, -, g5b, -⟩ := (TOPN.unitProof_TOPN ((m : ℤ) + 2) h3 B hD).2.1 S hS
  have g4b : CELLS.G4b S := fun Y hY U h1 h2 h3 => by
    obtain ⟨Z, hZ, e⟩ := (g4 Y hY).2 U h1 h2 h3
    exact ⟨Z, TOPN.fch_conv.2 hZ, e⟩
  have I := H.inp g5b g4b
  obtain ⟨k1, k2, -⟩ := crd_all hM χ hm2 hst
  have ev : ∀ Y, vs (a Y) = im (a Y) := fun Y => vs_im (a Y)
  have pt : ∀ (σ : StabN B ((m : ℤ) + 2)) (Y : B → DQN B ((m : ℤ) + 2)) (z : V × V), IsPt χ st m (a Y) σ Y z ↔ IsImg (MP hM χ hm2 hst) a σ Y z := fun σ Y z => by
    unfold IsPt IsImg
    rw [ev, Stc_eq hM χ hm2 hst]
    simp only [QU_eq hM χ hm2 hst]
    exact Iff.rfl
  refine ⟨fun Y Y' hY hY' h => ?_, fun C hC => ?_, ?_⟩
  · refine H.one hY hY' (Equiv.refl B) fun i => ?_
    obtain ⟨x, y, y', e1, e2⟩ := h i
    show plc χ st m (a Y i) = plc χ st m (a Y' i)
    rw [e1, e2, plc_cl hM χ hst, plc_cl hM χ hst]
  · obtain ⟨y, f, A, hF, -⟩ : ∃ y f, ∃ A : Set Cl, Fct χ st m C y f A ∧ f 0 = 1 := by
      obtain ⟨y, f, h1, h2⟩ := fct_ex hM χ hm hst hC (1 : W) 0
      exact ⟨y, f, _, h1, h2⟩
    have h1 : A ∈ Fcs χ st m := by rw [fct_fac hM χ hm hst hF 0]; exact fac_mem hM χ hm hst hC _ _
    have hf := A_fin hM χ hst hF
    have hD : hf.toFinset ∈ Fs χ st m := (mem_Fs hM χ hm hst).2 (by rw [hf.coe_toFinset]; exact h1)
    obtain ⟨Y, hY, e⟩ := H.ont _ hD
    rw [hf.coe_toFinset] at e
    refine ⟨Y, hY, ?_⟩
    ext x
    rw [fct_plc hM χ hst hF, ← e]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, u, hu⟩
      obtain ⟨i, rfl⟩ := mem_im'.1 (Finset.mem_coe.1 hv)
      exact ⟨i, u, hu⟩
    · rintro ⟨i, u, hu⟩
      exact ⟨_, ⟨_, Finset.mem_coe.2 (mem_im _ i), rfl⟩, u, hu⟩
  · obtain ⟨Θ, hΘ, -⟩ := homeo_gen k1 k2 I (RP hM χ hm2 hst) (symW hM χ hm2 hst)
    refine ⟨Θ.trans (mw hM χ hm2 hst), fun σ Y hY hU => ?_, fun Ω' h' => ?_⟩
    · obtain ⟨⟨z, hz⟩, h2⟩ := hΘ σ Y hY hU
      refine ⟨⟨rg hM χ hm2 hst z, (pt σ Y z.1).2 hz⟩, fun z hz => ?_⟩
      have hO : (MP hM χ hm2 hst).Off z.1 := (off_iff hM χ hm2 hst z.1).2 z.2
      obtain ⟨h4, h5⟩ := h2 ⟨z.1, hO⟩ ((pt σ Y z.1).1 hz)
      refine ⟨(congrArg (mw hM χ hm2 hst) h4).trans rfl, fun e he => ?_⟩
      obtain ⟨Bs, hBs⟩ := ((pt σ Y z.1).1 hz).1
      have hD := (I.lf Y hY).1
      have hs : (MP hM χ hm2 hst).At z.1 (vs (a Y)) Bs := by rw [ev]; exact hBs
      have h6 := flat_ev hM χ hm2 hst hO hs he
      have h7 := h5 Bs hD hBs (e.source ∩ {z' | e z' = (MP hM χ hm2 hst).QF (vs (a Y)) Bs z'}) (Filter.inter_mem (e.open_source.mem_nhds he.1) h6)
      refine h7.mono fun τ h8 => ?_
      obtain ⟨z', hu, u3, u4⟩ := h8
      have u1 : z'.1 ∈ e.source := hu.1
      have u2 : e z'.1 = (MP hM χ hm2 hst).QF (vs (a Y)) Bs z'.1 := hu.2
      clear h7 h5 h2
      have u5 : (Θ.trans (mw hM χ hm2 hst)) (Quotient.mk'' τ) = cmo cs (rg hM χ hm2 hst z') := (congrArg (mw hM χ hm2 hst) u3).trans (mw_cm hM χ hm2 hst z')
      have u6 : ∀ i, Complex.I * e z'.1 ⟨a Y i, mem_vs (a Y) i⟩ = τ.Z (Y i) := fun i => by
        rw [← u4 i]
        congr 1
        exact (congrFun u2 _).trans (QF_cast _ (ev Y) Bs z'.1 _ _ rfl)
      exact ⟨rg hM χ hm2 hst z', u1, u5, u6⟩
    · refine Homeomorph.ext fun q => ?_
      obtain ⟨σ, rfl⟩ := Quotient.mk''_surjective q
      obtain ⟨Y, hY, hU⟩ := g5b σ
      obtain ⟨⟨z, hz⟩, h2⟩ := h' σ Y hY hU
      have hO : (MP hM χ hm2 hst).Off z.1 := (off_iff hM χ hm2 hst z.1).2 z.2
      rw [(h2 z hz).1]
      exact ((congrArg (mw hM χ hm2 hst) ((hΘ σ Y hY hU).2 ⟨z.1, hO⟩ ((pt σ Y z.1).1 hz)).1).trans rfl).symm

end Main

end HOMEON

end

section

namespace HOMEON

open CategoryTheory SMCD DN

theorem unitProof_HOMEON : UNIT_HOMEON := by
  intro m hm2 B W _ _ _ _ _ _ M cs hM hB hQ χ st hst S hS
  obtain ⟨⟨A, hA⟩, h2, -⟩ := CONFN.unitProof_CONFN m hm2 B W M cs hM hB hQ χ st hst S hS
  obtain ⟨a, ha, -⟩ := h2 A hA
  refine ⟨⟨a, ha⟩, fun a ha => ?_⟩
  have h3 := (CONFN.unitProof_WACT m hm2 B W M cs hM hB hQ χ st hst S hS a ha).1
  exact main hM χ hm2 hst hB hQ hS ha fun Θ hΘ => by
    obtain ⟨w, hw, -⟩ := h3 Θ hΘ
    exact ⟨w, hw⟩

end HOMEON

end
