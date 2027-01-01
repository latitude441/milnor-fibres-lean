/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.FlatSpan
public import Library.MilnorSteps.WallRoot
public import Library.MilnorTools.PeriodOdd

@[expose] public section

/-!
# Lemma A.11: a small rotation of a point of the fan, and the group of rotations

PRINTED TEXT OF A.11. "Let `z ∈ 𝓜`. There is a facet `A` at `z` with `Im Q^A(z)_x ≥ 0` for all `x ∈ A ∖ supp ψ(z)`. For small `ε > 0` let `z₁ = ϱ_(-ε) z` and `A_ε = supp ψ(z₁)`. Then `Q^(A₁)(z₁)_x = 0` for each facet `A₁` at `z₁` and each `x ∈ A₁ ∖ A_ε`. The smallest flat that
contains `z` is spanned by the `y_v`, `v ∈ A_ε`, and has dimension `|A_ε|`. The face `A_ε` is empty only for `z = 0`."

The group `ϱ_t` is defined in the text before the lemma. Its properties there: `ϱ_t` is a one-parameter group of homeomorphisms of `𝓜`; it keeps the mirrors; it commutes with `W` and with the scaling; complex conjugation takes `ϱ_t` to `ϱ_(-t)`; `ϱ_(π/2) = ζ`; and (A.15): if
`e^(it') Q^A(z) ∈ (ℝ_≥0 + iℝ)^A` for all `t'` between `0` and `t`, `|t| < π/2`, then `ϱ_t z ∈ St(A)` and `Q^A(ϱ_t z) = e^(it) Q^A(z)`.

HAND PROOF.
(1) Let `Φ : V_ℂ → V_ℂ` be the period homeomorphism of level `m` (Theorem 3.5) and `κ = 1 + mh/2`. Put `ϱ_τ = Φ ∘ e^(τ/κ) ∘ Φ⁻¹`, `τ ∈ ℂ`. This is a continuous action of `ℂ`, and it commutes with `W`.
(2) Let `z` be in the interior of `St(A)` and let the real parts of `e^(sσ) Q^A(z)` be positive for all `s ∈ [0,1]`. Let `γ(s)` be the point of `St(A)` with `Q^A = e^(sσ) Q^A(z)`. The set of the `s` with `ϱ_(sσ) z = γ(s)` is closed and contains `0`. It is open: `γ(s₀)` is
regular, and near a regular point the flat chart composed with `Φ` is homogeneous of degree `κ`. So the chart has the same value at `ϱ_(sσ) z` and at `γ(s)` for `s` near `s₀`, and the chart is injective. So the set is `[0,1]`. On the closed star replace `Q^A(z)` by
`Q^A(z) + δ u` with one `u` such that all `e^(sσ) u` have positive real part, and let `δ → 0`. For `σ = it`, `|t| < π/2`, take `u = e^(-it/2)`: this is (A.15). For real `σ = log r` take `u = 1`: `ϱ_σ z = r z`, so the group commutes with the scaling. A mirror is the fixed set of a
reflection, so it is kept. `Φ` commutes with the complex conjugation and with `ζ = e^(πi/(mh+2))`, and `iπ/2 = κ πi/(mh+2)`.
(3) Uniqueness. For two such families the set of the `t ≥ 0` with `ϱ_(-s) z = ϱ'_(-s) z` for `s ≤ t` is closed, and it is open to the right by (4) and (A.15) at the point `ϱ_(-s) z`. So the two families agree for negative times, and by the group law for all times.
(4) First claim. Let `z ∈ τ(A₁, D)`. For `t > 0` let `y(t)` be the point of `St'(D)` with `Q_(D)(y(t)) = Q_(D)(z) + t φ(z)`. There is a facet `A` with `y(t) ∈ τ(A, D)` for arbitrarily small `t > 0`, and then `z ∈ τ(A, D)`. From `Q^A = G^(A,D) Q_(D)` we get
`ψ_a(y(t)) = ψ_a(z) + t Im Q^A(z)_a`. This is `≥ 0`, so `Im Q^A(z)_a ≥ 0` if `ψ_a(z) = 0`.
(5) By (A.15) `z₁ ∈ St(A)`, and the real parts at `z₁` are `ψ_x cos ε + Im Q^A(z)_x sin ε`. So for `x ∈ A ∖ A_ε` both `ψ_x(z)` and `Im Q^A(z)_x` are `0`, and `Q^A(z₁)_x = 0`. A change of the facet at such an `x` keeps this property by the formula for the change, and two facets
at `z₁` are joined by such changes. This is the second claim.
(6) A root `b` is `0` at `z` if and only if it is `0` at `z₁`. If so, its reflection fixes `z₁`, so it fixes each `v ∈ A_ε`, and `b` is `0` on `y_v`. For `x ∈ A ∖ A_ε` the root `b_x` of Lemma A.8 is `0` at `z₁` by Lemma A.9, so also at `z`. The `y_v`, `v ∈ A`, are a basis of `V`.
If `u = ∑ c_v y_v` is orthogonal to all roots that are `0` at `z`, then `0 = c_x ⟨b_x, y_x⟩`, so `c_x = 0` for `x ∉ A_ε`. So the smallest flat is the span of the `y_v`, `v ∈ A_ε`, and its dimension is `|A_ε|`. If `A_ε = ∅`, the flat is `0`, and it contains the two parts of `z`.

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring, and `m ≥ 2`. There is no other hypothesis and no cited theorem. `𝓜 = V_ℂ` is written as the pairs `(z.1, z.2)` of the real and the imaginary part, with the topology of a real vector space of
finite dimension. `Stc A` is `St(A)`, `QU A z` is `Q^A(z)`, `psiV z` is `ψ(z)`; "a facet `A` at `z`" is `z ∈ Stc A`. A vertex `v` is a class of pairs (place, vector), whose vectors are `± y_v`, so `SpanY E` is the span of the `y_v`, `v ∈ E`. `FlatOf z` is the real flat of the vectors
that are orthogonal to each root `b` with `b(z) = 0`. It is contained in each flat whose complexification contains `z`, and its own complexification contains `z`. `E` is `A_ε`.
DIFFERENCES. (a) The paper builds `ϱ_t` from shears. Here a group of rotations is a family with the properties `IsRot` listed above; `rotation` proves that there is exactly one such family, and `tilt` holds for it. That the product of shears of the paper has these properties is not
stated here. (b) The paper also says that `ϱ_t` is holomorphic on the regular part. `IsRot` does not list this, and the lemma does not use it. (c) The order of the proofs: the paper proves the lemma before Theorem 3.5 and uses it there. Here `rotation` uses the theorem on the
period map of the library, whose proof does not use this lemma. So there is no circle, but the proof of the paper in this place is not the one that is checked. `tilt` itself takes the group of rotations as given and does not use the period map.

READER VERDICTS

None, because no numbered statement of the paper is in this file.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ')

section Tilt

theorem im_step {z : V × V} {A A' : Finset Cl} (h : (MP hM χ hm2 hst).St1 z A A') (hA : ∀ a ∈ A, psiV χ st m z a = 0 → (MP hM χ hm2 hst).im A z a = 0) :
    ∀ a ∈ A', psiV χ st m z a = 0 → (MP hM χ hm2 hst).im A' z a = 0 := by
  obtain ⟨D, a, h1, h2, ha, h0, hne, hs⟩ := h
  obtain ⟨s, hs'⟩ : ∃ s : Bool, ∀ b ∈ D, 0 ≤ bsg s * (MP hM χ hm2 hst).g A a b := by
    rcases (MP hM χ hm2 hst).rg h1.1 a ha with h | h
    · by_cases e : bsg true = 1
      · exact ⟨true, fun b hb => by rw [e, one_mul]; exact h b hb⟩
      · exact ⟨false, fun b hb => by rw [show bsg false = 1 by simp [bsg] at e ⊢, one_mul]; exact h b hb⟩
    · by_cases e : bsg true = -1
      · exact ⟨true, fun b hb => by rw [e]; linarith [h b hb]⟩
      · exact ⟨false, fun b hb => by rw [show bsg false = -1 by simp [bsg] at e ⊢]; linarith [h b hb]⟩
  obtain ⟨q, c, hq⟩ := (MP hM χ hm2 hst).flA ((MP hM χ hm2 hst).lkF h1.1).1 a ha s
  obtain ⟨q1, q2, q3, q4⟩ := hq D h1.1 hs'
  obtain rfl := q4 A' h2.1 hne hs
  obtain ⟨-, -, c1, c2⟩ := PM.change h1 ha h0 q1 q2 q3
  have h00 := hA a ha h0
  intro x hx hx0
  rcases Finset.mem_insert.1 hx with rfl | hx
  · rw [c1, h00, neg_zero]
  · rw [c2 x hx, h00, mul_zero, add_zero]; exact hA x (Finset.mem_of_mem_erase hx) hx0

include hM hst hm2 in
/-- if the coordinates of `z` on `A` with real part 0 are 0, then this holds for each facet at `z` -/
theorem im_all {z : V × V} {A A' : Finset Cl} (h : z ∈ Stc χ st m A) (h' : z ∈ Stc χ st m A') (hA : ∀ a ∈ A, psiV χ st m z a = 0 → QU χ st m A z a = 0) :
    ∀ a ∈ A', psiV χ st m z a = 0 → QU χ st m A' z a = 0 := by
  rw [Stc_eq hM χ hm2 hst] at h h'
  obtain ⟨D, h⟩ := h
  obtain ⟨D', h'⟩ := h'
  have key : ∀ A₂, Relation.ReflTransGen ((MP hM χ hm2 hst).St1 z) A A₂ → ∀ a ∈ A₂, psiV χ st m z a = 0 → (MP hM χ hm2 hst).im A₂ z a = 0 := fun A₂ hc => by
    induction hc with
    | refl => exact fun a ha h0 => by rw [← QU_im hM χ hm2 hst, hA a ha h0]; rfl
    | tail _ h1 ih => exact im_step hM χ hm2 hst h1 ih
  have key := key A' (PM.chain h h')
  exact fun a ha h0 => Complex.ext (by rw [QU_re', h0]; rfl) (by rw [QU_im hM χ hm2 hst, key a ha h0]; rfl)

/-- the smallest flat of the arrangement that contains `z`: the vectors orthogonal to each root whose mirror contains `z` -/
noncomputable def FlatOf (cs : CoxeterSystem M W) (z : V × V) : Submodule ℝ V where
  carrier := {v | ∀ b, IsRoot cs b → OnM M b z → ip M b v = 0}
  add_mem' h h' b hb hz := by rw [map_add, h b hb hz, h' b hb hz, add_zero]
  zero_mem' b hb hz := map_zero _
  smul_mem' c v h b hb hz := by rw [map_smul, h b hb hz, smul_zero]

/-- the span of the vectors `y_v`, `v ∈ E` (a vertex `v` is a class of labelled vectors, all equal to `± y_v`) -/
noncomputable def SpanY (E : Finset Cl) : Submodule ℝ V := Submodule.span ℝ {y | ∃ v ∈ E, ∃ q ∈ v, y = q.2}

include hM hst hm2 in
theorem flat_span {A E : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) (hE : E ⊆ A) {z : V × V} (h1 : ∀ v ∈ E, ∀ b, IsRoot cs b → OnM M b z → ∀ q ∈ v, ip M b q.2 = 0)
    (h2 : ∀ a ∈ A, a ∉ E → ∃ b, IsRoot cs b ∧ OnM M b z ∧ WallVec M A a b) : FlatOf cs z = SpanY E ∧ Module.finrank ℝ (FlatOf cs z) = E.card := by
  classical
  have hq : ∀ a : A, ∃ q, q ∈ a.1 := fun a => (cl_mem hM χ hst hA hm2 a.2).1
  choose q hq using hq
  obtain ⟨hw, -⟩ := wallroot cs hM χ m hm2 st hst A hA
  choose! b hb1 hb2 using hw
  let y : A → V := fun a => (q a).2
  have hy : ∀ a a' : A, ip M (b a) (y a') = if a' = a then ip M (b a) (y a) else 0 := fun a a' => by
    split_ifs with h
    · rw [h]
    · exact (hb2 a a.2).1 a' a'.2 (fun e => h (Subtype.ext e)) _ (hq a')
  have hy0 : ∀ a : A, ip M (b a) (y a) ≠ 0 := fun a => (hb2 a a.2).2 _ (hq a)
  have li : LinearIndependent ℝ y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have h := congrArg (ip M (b a)) hg
    rw [map_sum, map_zero, Finset.sum_eq_single a (fun u _ hu => by rw [map_smul, hy, if_neg hu, smul_zero]) (fun h => absurd (Finset.mem_univ _) h), map_smul] at h
    exact (smul_eq_zero.1 h).resolve_right (hy0 a)
  have hcard : A.card = Module.finrank ℝ V := by
    rw [Module.finrank_finsupp_self]
    obtain ⟨C, y, f, h⟩ := fcs_ex hM χ (by omega) hst hA
    exact A_card hM χ (by omega) hst h
  have hsp : Submodule.span ℝ (Set.range y) = ⊤ := li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, hcard])
  have e1 : FlatOf cs z = SpanY E := by
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hsp ▸ Submodule.mem_top (x := v))
      rw [← hc]
      refine Submodule.sum_mem _ fun a _ => ?_
      by_cases ha : a.1 ∈ E
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.1, ha, _, hq a, rfl⟩)
      · obtain ⟨β, k1, k2, k3⟩ := h2 a a.2 ha
        have k4 := hv β k1 k2
        rw [← hc, map_sum, Finset.sum_eq_single a (fun u _ hu => by rw [map_smul, k3.1 u u.2 (fun e => hu (Subtype.ext e)) _ (hq u), smul_zero]) (fun h => absurd (Finset.mem_univ _) h), map_smul] at k4
        rw [(smul_eq_zero.1 k4).resolve_right (k3.2 _ (hq a)), zero_smul]; exact zero_mem _
    · rintro _ ⟨v, hv, p, hp, rfl⟩ β hβ hz
      exact h1 v hv β hβ hz p hp
  refine ⟨e1, ?_⟩
  have e2 : SpanY E = Submodule.span ℝ (Set.range fun v : E => y ⟨v.1, hE v.2⟩) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨v, hv, p, hp, rfl⟩
      have k := (cl_mem hM χ hst hA hm2 (hE hv)).2 _ (hq ⟨v, hE hv⟩)
      have hp' := hp
      rw [k] at hp'
      obtain ⟨k, rfl⟩ := hp'
      have k5 : (q ⟨v, hE hv⟩).2 ∈ Submodule.span ℝ (Set.range fun v : E => y ⟨v.1, hE v.2⟩) := Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
      show sgv (m * k) (q ⟨v, hE hv⟩).2 ∈ Submodule.span ℝ (Set.range fun v : E => y ⟨v.1, hE v.2⟩)
      unfold sgv
      split_ifs
      · exact k5
      · exact neg_mem k5
    · rintro _ ⟨v, rfl⟩
      exact ⟨v.1, v.2, _, hq ⟨v.1, hE v.2⟩, rfl⟩
  have li' : LinearIndependent ℝ fun v : E => y ⟨v.1, hE v.2⟩ := li.comp (fun v : E => (⟨v.1, hE v.2⟩ : A)) fun u v h => Subtype.ext (congrArg (fun a : A => a.1) h)
  rw [e1, e2, finrank_span_eq_card li', Fintype.card_coe]

include hM hst hm2 in
/-- **the lemma A.11** for a rotation `ro` -/
theorem tilt_all {ro : ℝ → (V × V) ≃ₜ (V × V)} (hR : IsRot cs χ st m ro) (z : V × V) :
    (∃ A, z ∈ Stc χ st m A ∧ ∀ x ∈ A, psiV χ st m z x = 0 → 0 ≤ (QU χ st m A z x).im) ∧
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ E : Finset Cl, (∀ v, v ∈ E ↔ psiV χ st m (ro (-ε) z) v ≠ 0) ∧
      (∀ A₁, ro (-ε) z ∈ Stc χ st m A₁ → ∀ x ∈ A₁, x ∉ E → QU χ st m A₁ (ro (-ε) z) x = 0) ∧
      FlatOf cs z = SpanY E ∧ Module.finrank ℝ (FlatOf cs z) = E.card ∧ (E = ∅ → z = 0) := by
  classical
  obtain ⟨A, hA, hg⟩ := good_ex hM χ hm2 hst z
  refine ⟨⟨A, hA, hg⟩, ?_⟩
  obtain ⟨ε₀, h0, he⟩ := tilt_pt hM χ hm2 hst z hA hg
  refine ⟨min ε₀ Real.pi, lt_min h0 Real.pi_pos, fun ε hε hε' => ?_⟩
  obtain ⟨⟨k1, k2⟩, k3⟩ := he ro hR ε hε.le (lt_of_lt_of_le hε' (min_le_left _ _))
  have hsin : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (lt_of_lt_of_le hε' (min_le_right _ _))
  have hAF := stc_fac hM χ hm2 hst hA
  have hsupp : ∀ v, psiV χ st m (ro (-ε) z) v ≠ 0 → v ∈ A := fun v hv => by
    rw [Stc_eq hM χ hm2 hst] at k1
    obtain ⟨D, hD⟩ := k1
    by_contra hn; exact hv (hD.2.1 v hn)
  -- on `A` the coordinates with real part 0 are 0
  have hz : ∀ a ∈ A, psiV χ st m (ro (-ε) z) a = 0 → QU χ st m A (ro (-ε) z) a = 0 := fun a ha h => by
    obtain ⟨l1, l2⟩ := k3 a ha
    have p0 : 0 ≤ psiV χ st m z a := (MP hM χ hm2 hst).psi0 z a
    have p1 : psiV χ st m z a = 0 := by
      by_contra hn
      exact (l2 (lt_of_le_of_ne p0 (Ne.symm hn))).ne' h
    rw [h, p1, zero_mul, zero_add] at l1
    have p2 : (QU χ st m A z a).im = 0 := (mul_eq_zero.1 l1.symm).resolve_right hsin.ne'
    rw [k2 a ha, show QU χ st m A z a = 0 from Complex.ext (by rw [QU_re', p1]; rfl) p2, mul_zero]
  let E : Finset Cl := A.filter fun v => psiV χ st m (ro (-ε) z) v ≠ 0
  have hE : ∀ v, v ∈ E ↔ psiV χ st m (ro (-ε) z) v ≠ 0 := fun v => by rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsupp v h, h⟩⟩
  have hf := flat_span hM χ hm2 hst hAF (Finset.filter_subset _ _ : E ⊆ A) (z := z) (fun v hv b hb hbz q hq => by
    obtain ⟨w, w1, w2, w3⟩ := onM_fix hb
    have h1 := (fix_iff' hM χ hm2 hst w _).1 ((w3 _).1 ((hR.mir (-ε) b hb z).2 hbz)) v (Or.inl ((hE v).1 hv))
    have h2 := (fix_q hM χ hst hAF hm2 (Finset.mem_of_mem_filter _ hv) hq w).1 h1
    rw [w2] at h2
    have h3 := sub_eq_self.1 h2
    rcases smul_eq_zero.1 h3 with h | h
    · exact h
    · rw [h, map_zero, LinearMap.zero_apply]) (fun a ha hn => by
    have h0 : psiV χ st m (ro (-ε) z) a = 0 := by by_contra h; exact hn ((hE a).2 h)
    obtain ⟨b, hb, hw⟩ := (wallroot cs hM χ m hm2 st hst A hAF).1 a ha
    exact ⟨b, hb, (hR.mir (-ε) b hb z).1 ((mirror cs hM χ m hm2 st hst _).1 A k1 a ha h0 (by rw [hz a ha h0]; rfl) b hw), hw⟩)
  refine ⟨E, hE, fun A₁ h1 x hx hn => im_all hM χ hm2 hst k1 h1 hz x hx (by by_contra h; exact hn ((hE x).2 h)), hf.1, hf.2, fun h => ?_⟩
  have h1 : FlatOf cs z = ⊥ := by
    have h' : FlatOf cs z = SpanY E := hf.1
    rw [h', h]; refine Submodule.span_eq_bot.2 ?_; rintro _ ⟨v, hv, -⟩; exact absurd hv (Finset.notMem_empty v)
  have h2 : z.1 ∈ FlatOf cs z := fun b _ hb => hb.1
  have h3 : z.2 ∈ FlatOf cs z := fun b _ hb => hb.2
  rw [h1, Submodule.mem_bot] at h2 h3
  exact Prod.ext h2 h3

end Tilt

end A

section Final

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- **The rotation of the fan** (the text before Lemma A.11, with (A.15)): there is exactly one family `ϱ_t`, `t ∈ ℝ`, of homeomorphisms with the properties of `IsRot`: the group law, continuity, (eq:rotstar), and it commutes with `W`
and with the scaling, keeps the mirrors, is reversed by the complex conjugation, and `ϱ_(π/2) = ζ`. Hand proof (1)-(3) and fidelity: head of the file. -/
theorem rotation {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    ∃! ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro := by
  obtain ⟨Φ', hH⟩ := MPO.period B W M cs hM χ m hm2 st hst
  exact ⟨_, rt_rot hM χ hm2 hst hH, fun ro h => funext fun t => Homeomorph.ext fun z => h.uniq hM χ hm2 hst (rt_rot hM χ hm2 hst hH) t z⟩

/-- **Lemma A.11**, for the rotation `ϱ` of `rotation`. Hand proof (4)-(6) and fidelity: head of the file. -/
theorem tilt {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ))) (hR : IsRot cs χ st m ro) (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    (∃ A, z ∈ Stc χ st m A ∧ ∀ x ∈ A, psiV χ st m z x = 0 → 0 ≤ (QU χ st m A z x).im) ∧
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ E : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (∀ v, v ∈ E ↔ psiV χ st m (ro (-ε) z) v ≠ 0) ∧
      (∀ A₁, ro (-ε) z ∈ Stc χ st m A₁ → ∀ x ∈ A₁, x ∉ E → QU χ st m A₁ (ro (-ε) z) x = 0) ∧
      FlatOf cs z = SpanY E ∧ Module.finrank ℝ (FlatOf cs z) = E.card ∧ (E = ∅ → z = 0) :=
  tilt_all hM χ hm2 hst hR z

end Final

end PLZ5
