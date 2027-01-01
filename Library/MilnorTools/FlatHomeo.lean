/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.WaRmFix

@[expose] public section

/-!
# The flat chart is a local homeomorphism

HAND PROOF. The setting is a model with linked pairs `(A, B)`, nonnegative coordinates `ψ` on `A`
and `φ` on `B`, and the charts `Q^A(z)_a = ψ_a + i ∑_b G_ab φ_b`. A point is off the mirrors if no
coordinate is `0` in either family of charts. Let `z_0` be such a point.

(1) `all_lk`: if `(A, B)` and `(A', B')` are pairs at `z_0`, so is `(A, B')`. Two pairs at `z_0` are
joined by a gallery of flips; each flip of a first facet uses a coordinate `Im Q_a(z_0) ≠ 0`, whose
sign selects the new vertex, and this selection does not depend on the second facet (`chg`). (2)
`T_ex`, `T_eq`: so there is one real matrix `T_A = G^(A*,B*) H^(A,B*)` with `T_A G^(A,B) = G^(A*,B)`
for all `B` at `z_0`; it is the product of the matrices of the flips. Take a fixed pair `(A*, B*)`
at `z_0` and define the flat chart by `Re = G (Re Q_(B*))` and `Im = Im Q^(A*)`. By (2) it is `T_A
Q^A` on the star of each `A` at `z_0` (`glue`).

(3) `flat_homeo`: all pairs at points near `z_0` are pairs at `z_0` (`near`), as a coordinate `≠ 0`
stays `≠ 0`. An inverse `S` is written down: the local fans of `B*` and of `A*` are complete, so `Re
w` gives the coordinates `ψ` and `Im w` the coordinates `φ`, continuously (`loc_ex`). Near `z_0` the
uniqueness of the coordinates gives `S(Q(z)) = z`; near `Q(z_0)` the facets that `S` finds are again
at `z_0`, by (1) they are linked, and `Q(S(w)) = w`. So the chart is a homeomorphism of a
neighbourhood onto an open set. (4) `flat_uniq`: a map that is `Q^(A*)` on the star of `A*`, and a
real matrix `T` times `Q^A` on the star of each `A`, is the flat chart near `z_0`. Move `z_0` a
little along a ray `b` of the second facet: both formulas hold on the common wall region, and the
derivative gives `T G^(A,B) = G^(A*,B)`; as `G H = 1`, `T = T_A`.

(5) `flat4` states this for the model of a finite irreducible Coxeter group with `m ≥ 2`, at each
point that is not on a mirror. `off_int` and `off_ex`: a point in the interior of the cone of a
facet is on no mirror, so such points exist.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`.
-/

namespace FLATCHARTS

open F1

set_option linter.unusedSectionVars false

namespace PM

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

/-- no coordinate at `z` is `0`, in both families of charts -/
def Off (P : PM X E) (z : E) : Prop := ∀ A B, P.At z A B → (∀ a ∈ A, P.psi z a = 0 → P.im A z a ≠ 0) ∧ ∀ b ∈ B, P.phi z b = 0 → P.re B z b ≠ 0

/-- the change of the chart does not depend on the second member -/
theorem chg {z : E} {A A' B : Finset X} {a : X} (h : P.At z A B) (h' : P.At z A' B) (ha : a ∈ A) (hne : A' ≠ A) (hs : A.erase a ⊆ A') (hi : P.im A z a ≠ 0) :
    ∃ (q : X) (c : X → ℝ), q ∉ A ∧ A' = insert q (A.erase a) ∧ ∀ B', P.At z A B' → P.At z A' B' ∧ ∀ b ∈ B', P.h B' b q = -P.h B' b a + ∑ e ∈ A.erase a, c e * P.h B' b e := by
  have hsg : ∃ s : Bool, ∀ B', P.At z A B' → ∀ b ∈ B', 0 ≤ bsg s * P.g A a b := by
    rcases lt_or_gt_of_ne hi with h1 | h1
    · refine ⟨false, fun B' h2 b hb => ?_⟩
      rcases P.rg h2.1 a ha with h3 | h3
      · have := Finset.sum_nonneg fun b hb => mul_nonneg (h3 b hb) (P.phi0 z b)
        rw [← im_eq h2] at this; linarith
      · simpa [bsg] using h3 b hb
    · refine ⟨true, fun B' h2 b hb => ?_⟩
      rcases P.rg h2.1 a ha with h3 | h3
      · simpa [bsg] using h3 b hb
      · have := Finset.sum_nonpos fun b hb => mul_nonpos_of_nonpos_of_nonneg (h3 b hb) (P.phi0 z b)
        rw [← im_eq h2] at this; linarith
  obtain ⟨s, hsg⟩ := hsg
  obtain ⟨q, c, hq⟩ := P.flA (P.lkF h.1).1 a ha s
  obtain ⟨h1, -, -, h2⟩ := hq B h.1 (hsg B h)
  have e := h2 A' h'.1 hne hs
  refine ⟨q, c, h1, e, fun B' hB' => ?_⟩
  obtain ⟨-, h3, h4, -⟩ := hq B' hB'.1 (hsg B' hB')
  exact ⟨⟨e ▸ h3, h'.2.1, hB'.2.2⟩, h4⟩

variable {z0 : E} (hO : P.Off z0)

include hO

/-- **Lemma 2.2 (a)** -/
theorem all_lk {A B A' B' : Finset X} (h : P.At z0 A B) (h' : P.At z0 A' B') : P.At z0 A B' := by
  have key := P.gal z0 h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
  suffices ∀ Q : Finset X × Finset X, Relation.ReflTransGen _ (A, B) Q → ∀ B'', P.At z0 Q.1 B'' → P.At z0 A B'' from this _ key B' h'
  intro Q hQ
  induction hQ with
  | refl => exact fun _ h => h
  | @tail Q R _ h1 ih =>
    obtain ⟨h2, h3, h4⟩ := h1
    intro B'' hB
    apply ih
    rcases h4 with ⟨e, -⟩ | ⟨e, h5⟩
    · rw [e]; exact hB
    · have h6 : P.At z0 Q.1 R.2 := by rw [← e]; exact h2
      have hc : (R.1 ∩ Q.1).card + 1 = R.1.card := by rw [Finset.inter_comm, h5, P.cd (P.lkF h2.1).1, P.cd (P.lkF h3.1).1]
      have hne : Q.1 ≠ R.1 := fun e => by rw [e, Finset.inter_self] at hc; omega
      obtain ⟨B1, a, k1, k2, k3, k4, k5, k6⟩ := step_of (P := P) h3 h6 hc
      obtain ⟨q, c, -, -, h7⟩ := chg k1 k2 k3 hne k6 ((hO _ _ k1).1 a k3 k4)
      exact (h7 B'' hB).1

/-- the transition matrices -/
theorem T_ex {As Bs A B : Finset X} (hs : P.At z0 As Bs) (h : P.At z0 A B) :
    ∃ T : X → X → ℝ, ∀ B', P.At z0 As B' → ∀ b ∈ B', ∀ a' ∈ As, ∑ a ∈ A, T a' a * P.g A a b = P.g As a' b := by
  classical
  have key := chain hs h
  clear h
  induction key with
  | refl => exact ⟨fun a a' => if a = a' then 1 else 0, fun B' hB' b hb a' ha' => by simp [ha']⟩
  | @tail A A' _ h1 ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨B1, a, k1, k2, k3, k4, k5, k6⟩ := h1
    obtain ⟨q, c, hq, e, h7⟩ := chg k1 k2 k3 k5 k6 ((hO _ _ k1).1 a k3 k4)
    refine ⟨fun a' x => if x = q then -T a' a + ∑ e ∈ A.erase a, T a' e * c e else T a' x, fun B' hB' b hb a' ha' => ?_⟩
    have hAB := all_lk hO k1 hB'
    obtain ⟨h8, h9⟩ := h7 B' hAB
    have hqe : q ∉ A.erase a := fun h => hq (Finset.mem_of_mem_erase h)
    have k := g_flip hAB.1 k3 hq (e ▸ h8.1) h9 b hb
    have es : ∑ x ∈ A.erase a, (if x = q then -T a' a + ∑ e ∈ A.erase a, T a' e * c e else T a' x) * P.g (insert q (A.erase a)) x b = ∑ x ∈ A.erase a, T a' x * (P.g A x b + c x * P.g A a b) :=
      Finset.sum_congr rfl fun x hx => by rw [if_neg fun h : x = q => hqe (h ▸ hx), k.2 x hx]
    rw [← hT B' hB' b hb a' ha', e, Finset.sum_insert hqe, es]
    beta_reduce
    rw [if_pos rfl, k.1, ← Finset.add_sum_erase A _ k3]
    simp only [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul]
    have : ∑ i ∈ A.erase a, T a' i * (c i * P.g A a b) = -∑ i ∈ A.erase a, T a' i * c i * -P.g A a b := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring

/-- `T_A = G^(A*,B*) H^(A,B*)` and `T_A G^(A,B) = G^(A*,B)` for all `A`, `B` at `z0` -/
theorem T_eq {As Bs A B : Finset X} (hs : P.At z0 As Bs) (h : P.At z0 A B) : ∀ b ∈ B, ∀ a' ∈ As, ∑ a ∈ A, (∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' a) * P.g A a b = P.g As a' b := by
  obtain ⟨T, hT⟩ := T_ex hO hs h
  have hA := all_lk hO h hs
  have e : ∀ a' ∈ As, ∀ a ∈ A, ∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' a = T a' a := fun a' ha' a ha => by
    have e1 : ∀ b' ∈ Bs, P.g As a' b' * P.h Bs b' a = ∑ x ∈ A, T a' x * (P.g A x b' * P.h Bs b' a) := fun b' hb' => by
      rw [← hT Bs hs b' hb' a' ha', Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x hx => by rw [P.GH hA.1 x hx a ha]]
    simp [ha]
  intro b hb a' ha'
  rw [Finset.sum_congr rfl fun a ha => by rw [e a' ha' a ha]]
  exact hT B (all_lk hO hs h) b hb a' ha'

omit hO

/-- `ψ = G (Re Q_(B))`, only the first part of `z` is used -/
theorem psi_re' {z : E} {A B : Finset X} (h : P.lk A B) (hp : ∀ i, i ∉ A → P.psi z i = 0) {a : X} (ha : a ∈ A) : P.psi z a = ∑ b ∈ B, P.g A a b * P.re B z b := by
  have e : ∀ b ∈ B, P.g A a b * P.re B z b = ∑ a' ∈ A, P.g A a b * P.h B b a' * P.psi z a' := fun b _ => by
    unfold re
    rw [sum_V (P.lkF h).1 fun i hi => by rw [hp i hi, mul_zero], Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  have e2 : ∀ a' ∈ A, ∑ b ∈ B, P.g A a b * P.h B b a' * P.psi z a' = (if a = a' then 1 else 0) * P.psi z a' := fun a' ha' => by
    rw [← Finset.sum_mul, P.GH h a ha a' ha']
  rw [Finset.sum_congr rfl e2]
  simp [ha]

/-- the flat chart from the pair `(A, B)` -/
noncomputable def QF (P : PM X E) (A B : Finset X) (z : E) (a : A) : ℂ := (∑ b ∈ B, P.g A a b * P.re B z b : ℝ) + Complex.I * P.im A z a

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
open Filter Topology in
include c1 c2 in
/-- the pairs at the points near `z0` are at `z0` -/
theorem near (z0 : E) : ∀ᶠ z in 𝓝 z0, ∀ A B, P.At z A B → P.At z0 A B := by
  have h1 : ∀ᶠ z in 𝓝 z0, ∀ i ∈ P.V, (P.psi z0 i ≠ 0 → P.psi z i ≠ 0) ∧ (P.phi z0 i ≠ 0 → P.phi z i ≠ 0) := by
    refine (Filter.eventually_all_finset _).2 fun i _ => Filter.Eventually.and ?_ ?_
    · by_cases h : P.psi z0 i = 0
      · exact Eventually.of_forall fun z h' => absurd h h'
      · exact ((c1 i).continuousAt.eventually_ne h).mono fun z hz _ => hz
    · by_cases h : P.phi z0 i = 0
      · exact Eventually.of_forall fun z h' => absurd h h'
      · exact ((c2 i).continuousAt.eventually_ne h).mono fun z hz _ => hz
  filter_upwards [h1] with z hz A B h
  obtain ⟨A0, B0, h0⟩ := P.at_ex z0
  refine ⟨h.1, fun i hi => ?_, fun i hi => ?_⟩
  · by_contra hn
    have hV : i ∈ P.V := by by_contra h2; exact hn (h0.2.1 i fun h3 => h2 (sub_V (P.lkF h0.1).1 h3))
    exact (hz i hV).1 hn (h.2.1 i hi)
  · by_contra hn
    have hV : i ∈ P.V := by by_contra h2; exact hn (h0.2.2 i fun h3 => h2 (sub_V (P.lkF h0.1).2 h3))
    exact (hz i hV).2 hn (h.2.2 i hi)

/-- the map `T Q^A` -/
noncomputable def TQ (P : PM X E) (As A : Finset X) (T : Matrix As A ℝ) (z : E) (a' : As) : ℂ := ∑ a : A, (T a' a : ℂ) * P.QA A z a

include hO in
theorem glue {As Bs A B : Finset X} (hs : P.At z0 As Bs) (h : P.At z0 A B) {z : E} (hz : P.At z A B) (a' : As) :
    P.QF As Bs z a' = P.TQ As A (fun a' a => ∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' a) z a' := by
  have e1 : ∑ b ∈ Bs, P.g As a' b * P.re Bs z b = ∑ a ∈ A, (∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' a) * P.psi z a := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [re_eq hz, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : P.im As z a' = ∑ a ∈ A, (∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' a) * P.im A z a := by
    rw [im_eq hz]
    have : ∀ a ∈ A, (∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' a) * P.im A z a = ∑ b ∈ B, (∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' a) * P.g A a b * P.phi z b := fun a _ => by
      rw [im_eq hz, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← Finset.sum_mul, T_eq hO hs h b hb a' a'.2]
  unfold QF TQ QA
  rw [e1, e2, ← Finset.sum_coe_sort A, ← Finset.sum_coe_sort A]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

include c1 c2 in
theorem QF_cont (As Bs : Finset X) : Continuous fun z => P.QF As Bs z := by
  refine continuous_pi fun a => ?_
  have h1 : ∀ b, Continuous fun z => P.re Bs z b := fun b => by unfold re; exact continuous_finsetSum _ fun a _ => continuous_const.mul (c1 a)
  have h2 : Continuous fun z => P.im As z a := by unfold im; exact continuous_finsetSum _ fun b _ => continuous_const.mul (c2 b)
  exact (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun b _ => continuous_const.mul (h1 b))).add (continuous_const.mul (Complex.continuous_ofReal.comp h2))

open Filter Topology in
include hO c1 c2 in
/-- **Lemma 2.2 (b)**: the flat chart is a local homeomorphism -/
theorem flat_homeo {As Bs : Finset X} (hs : P.At z0 As Bs) : ∃ e : OpenPartialHomeomorph E (As → ℂ), z0 ∈ e.source ∧ (∀ z, e z = P.QF As Bs z) ∧ ∀ z ∈ e.source, ∀ A B, P.At z A B → P.At z0 A B := by
  classical
  obtain ⟨κ, k1, k2, k3⟩ := loc_ex (P.lkF hs.1).1
  obtain ⟨μ, m1, m2, m3⟩ := loc_ex (P := P.dual) (P.lkF hs.1).2
  let u : (As → ℂ) → Bs → ℝ := fun w b => ∑ a : As, P.h Bs b a * (w a).re
  let v : (As → ℂ) → As → ℝ := fun w a => (w a).im
  have cu : Continuous u := continuous_pi fun b => continuous_finsetSum _ fun a _ => continuous_const.mul (Complex.continuous_re.comp (continuous_apply a))
  have cv : Continuous v := continuous_pi fun a => Complex.continuous_im.comp (continuous_apply a)
  let S : (As → ℂ) → E := fun w => ∑ a ∈ P.V, μ (u w) a • P.r1 a + ∑ b ∈ P.V, κ (v w) b • P.r2 b
  have cS : Continuous S := (continuous_finsetSum _ fun a _ => ((m1 a).comp cu).smul continuous_const).add (continuous_finsetSum _ fun b _ => ((k1 b).comp cv).smul continuous_const)
  have cQ := QF_cont c1 c2 As Bs
  have huv : ∀ z A B, P.At z A B → P.At z0 A B → μ (u (P.QF As Bs z)) = P.psi z ∧ κ (v (P.QF As Bs z)) = P.phi z := by
    intro z A B hz h0
    constructor
    · refine m3 _ A _ (all_lk hO h0 hs).1 (P.psi0 z) hz.2.1 fun b => ?_
      show ∑ a : As, P.h Bs b a * (P.QF As Bs z a).re = ∑ a ∈ A, P.h Bs b a * P.psi z a
      have e1 : ∀ a : As, (P.QF As Bs z a).re = ∑ b ∈ Bs, P.g As a b * P.re Bs z b := fun a => by simp [QF]
      simp only [e1]
      rw [← re_eq hz, Finset.sum_coe_sort As fun a => P.h Bs b a * ∑ b ∈ Bs, P.g As a b * P.re Bs z b]
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul]
      rw [Finset.sum_congr rfl fun b' hb' => by rw [P.HG hs.1 b b.2 b' hb']]
      simp
    · refine k3 _ B _ (all_lk hO hs h0).1 (P.phi0 z) hz.2.2 fun a => ?_
      show (P.QF As Bs z a).im = _
      rw [← im_eq hz]; simp [QF]
  have hSQ : ∀ z A B, P.At z A B → P.At z0 A B → S (P.QF As Bs z) = z := by
    intro z A B hz h0
    obtain ⟨e1, e2⟩ := huv z A B hz h0
    simp only [S]
    rw [e1, e2, sum_V (P.lkF hz.1).1 fun i hi => by rw [hz.2.1 i hi, zero_smul], sum_V (P.lkF hz.1).2 fun i hi => by rw [hz.2.2 i hi, zero_smul]]
    exact hz.eq.symm
  have hO' : ∀ᶠ w in 𝓝 (P.QF As Bs z0), ∀ i ∈ P.V, (P.psi z0 i ≠ 0 → μ (u w) i ≠ 0) ∧ (P.phi z0 i ≠ 0 → κ (v w) i ≠ 0) := by
    obtain ⟨e1, e2⟩ := huv z0 As Bs hs hs
    refine (Filter.eventually_all_finset _).2 fun i _ => Filter.Eventually.and ?_ ?_
    · by_cases h : P.psi z0 i = 0
      · exact Eventually.of_forall fun z h' => absurd h h'
      · exact (((m1 i).comp cu).continuousAt.eventually_ne (by show μ (u (P.QF As Bs z0)) i ≠ 0; rw [e1]; exact h)).mono fun z hz _ => hz
    · by_cases h : P.phi z0 i = 0
      · exact Eventually.of_forall fun z h' => absurd h h'
      · exact (((k1 i).comp cv).continuousAt.eventually_ne (by show κ (v (P.QF As Bs z0)) i ≠ 0; rw [e2]; exact h)).mono fun z hz _ => hz
  have hQS : ∀ w, (∀ i ∈ P.V, (P.psi z0 i ≠ 0 → μ (u w) i ≠ 0) ∧ (P.phi z0 i ≠ 0 → κ (v w) i ≠ 0)) → P.QF As Bs (S w) = w := by
    intro w hw
    obtain ⟨p0, A, p1, p2, p3⟩ := m2 (u w)
    obtain ⟨q0, B, q1, q2, q3⟩ := k2 (v w)
    have p1' : P.lk A Bs := p1
    have hA : P.At z0 A Bs := ⟨p1', fun i hi => by
      by_contra hn
      have hV : i ∈ P.V := by by_contra h2; exact hn (hs.2.1 i fun h3 => h2 (sub_V (P.lkF hs.1).1 h3))
      exact (hw i hV).1 hn (p2 i hi), hs.2.2⟩
    have hB : P.At z0 As B := ⟨q1, hs.2.1, fun i hi => by
      by_contra hn
      have hV : i ∈ P.V := by by_contra h2; exact hn (hs.2.2 i fun h3 => h2 (sub_V (P.lkF hs.1).2 h3))
      exact (hw i hV).2 hn (q2 i hi)⟩
    have hAB := all_lk hO hA hB
    obtain ⟨e1, e2⟩ := P.uni hAB.1 (μ (u w)) (κ (v w)) p0 q0 p2 q2 (S w) (by
      simp only [S]
      rw [sum_V (P.lkF hAB.1).1 fun i hi => by rw [p2 i hi, zero_smul], sum_V (P.lkF hAB.1).2 fun i hi => by rw [q2 i hi, zero_smul]])
    have hSw : P.At (S w) A B := ⟨hAB.1, by rw [e1]; exact p2, by rw [e2]; exact q2⟩
    funext a
    have r1 : ∑ b ∈ Bs, P.g As a b * P.re Bs (S w) b = (w a).re := by
      have e3 : ∀ b ∈ Bs, P.g As a b * P.re Bs (S w) b = ∑ a' : As, P.g As a b * P.h Bs b a' * (w a').re := fun b hb => by
        rw [re_eq hSw, e1]
        have := p3 ⟨b, hb⟩
        have h4 : ∑ x ∈ A, P.h Bs b x * μ (u w) x = ∑ a' : As, P.h Bs b a' * (w a').re := this.symm
        rw [h4, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [Finset.sum_congr rfl e3, Finset.sum_comm]
      simp only [← Finset.sum_mul]
      rw [Finset.sum_congr rfl fun a' _ => by rw [P.GH hs.1 a a.2 a' a'.2]]
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl, one_mul]
      · intro a' _ hne; rw [if_neg fun e => hne (Subtype.ext e.symm), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    have r2 : P.im As (S w) a = (w a).im := by rw [im_eq hSw, e2]; exact (q3 a).symm
    unfold QF
    rw [r1, r2, mul_comm]; exact Complex.re_add_im _
  obtain ⟨N, hN, oN, zN⟩ := eventually_nhds_iff.1 (near c1 c2 z0)
  obtain ⟨O, hO2, oO, zO⟩ := eventually_nhds_iff.1 hO'
  have hNS : ∀ z ∈ N, S (P.QF As Bs z) = z := fun z hz => by
    obtain ⟨A, B, h⟩ := P.at_ex z; exact hSQ z A B h (hN z hz A B h)
  refine ⟨{
    toFun := P.QF As Bs
    invFun := S
    source := N ∩ P.QF As Bs ⁻¹' O
    target := O ∩ S ⁻¹' N
    map_source' := fun z hz => ⟨hz.2, by show S _ ∈ N; rw [hNS z hz.1]; exact hz.1⟩
    map_target' := fun w hw => ⟨hw.2, by show P.QF As Bs (S w) ∈ O; rw [hQS w (hO2 w hw.1)]; exact hw.1⟩
    left_inv' := fun z hz => hNS z hz.1
    right_inv' := fun w hw => hQS w (hO2 w hw.1)
    open_source := oN.inter (oO.preimage cQ)
    open_target := oO.inter (oN.preimage cS)
    continuousOn_toFun := cQ.continuousOn
    continuousOn_invFun := cS.continuousOn }, ⟨zN, zO⟩, fun z => rfl, fun z hz => hN z hz.1⟩

open Filter Topology in
include hO in
/-- **Lemma 2.2 (b)**, uniqueness: a map that is `Q^(A*)` on `St(A*)` and `T_A Q^A` on `St(A)`, `T_A` real, is the flat chart near `z0` -/
theorem flat_uniq (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) {As Bs : Finset X} (hs : P.At z0 As Bs) (Q' : E → As → ℂ)
    (h1 : ∀ᶠ z in 𝓝 z0, z ∈ P.St As → ∀ a, Q' z a = P.QA As z a) (h2 : ∀ A, z0 ∈ P.St A → ∃ T : Matrix As A ℝ, ∀ᶠ z in 𝓝 z0, z ∈ P.St A → Q' z = P.TQ As A T z) :
    ∀ᶠ z in 𝓝 z0, Q' z = P.QF As Bs z := by
  classical
  have key : ∀ A B, P.At z0 A B → ∀ T : Matrix As A ℝ, (∀ᶠ z in 𝓝 z0, z ∈ P.St A → Q' z = P.TQ As A T z) → T = fun (a' : As) (a : A) => ∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' a := by
    intro A B h T hT
    have hAs := all_lk hO hs h
    have mv : ∀ b ∈ B, ∀ a' : As, ∑ a : A, T a' a * P.g A a b = P.g As a' b := by
      intro b hb a'
      let w : ℝ → E := fun ε => z0 + ε • P.r2 b
      have cw : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
      have w0 : w 0 = z0 := by simp [w]
      have hev : ∀ᶠ ε in 𝓝 (0:ℝ), (w ε ∈ P.St As → ∀ a, Q' (w ε) a = P.QA As (w ε) a) ∧ (w ε ∈ P.St A → Q' (w ε) = P.TQ As A T (w ε)) :=
        (cw.tendsto 0).eventually (by rw [w0]; exact h1.and hT)
      have hsm : ∀ ε, 0 ≤ ε → P.psi (w ε) = P.psi z0 ∧ P.phi (w ε) = fun i => P.phi z0 i + if i = b then ε else 0 := by
        intro ε hε
        refine P.uni h.1 _ _ (P.psi0 z0) (fun i => add_nonneg (P.phi0 z0 i) (by split_ifs; exacts [hε, le_rfl])) h.2.1 (fun i hi => by rw [h.2.2 i hi, if_neg fun e : i = b => hi (e ▸ hb), add_zero]) _ ?_
        simp only [w, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', if_pos hb]
        rw [← add_assoc, ← h.eq]
      have hat : ∀ ε, 0 ≤ ε → ∀ {A'}, P.lk A' B → (∀ i, i ∉ A' → P.psi z0 i = 0) → P.At (w ε) A' B := fun ε hε A' h3 h4 => by
        obtain ⟨e1, e2⟩ := hsm ε hε
        exact ⟨h3, by rw [e1]; exact h4, fun i hi => by rw [e2]; dsimp only; rw [h.2.2 i hi, if_neg fun e : i = b => hi (e ▸ hb), add_zero]⟩
      have him : ∀ ε, 0 ≤ ε → ∀ {A'}, P.lk A' B → (∀ i, i ∉ A' → P.psi z0 i = 0) → ∀ x, P.im A' (w ε) x = P.im A' z0 x + ε * P.g A' x b := fun ε hε A' h3 h4 x => by
        rw [im_eq (hat ε hε h3 h4), im_eq (⟨h3, h4, h.2.2⟩ : P.At z0 A' B), (hsm ε hε).2]
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', if_pos hb]
        ring
      have hev' : ∀ ε, 0 ≤ ε → (w ε ∈ P.St As → ∀ a, Q' (w ε) a = P.QA As (w ε) a) ∧ (w ε ∈ P.St A → Q' (w ε) = P.TQ As A T (w ε)) →
          ∑ a : A, T a' a * (P.im A z0 a + ε * P.g A a b) = P.im As z0 a' + ε * P.g As a' b := by
        intro ε hε ⟨h3, h4⟩
        have h5 := (congrFun (h4 ⟨B, hat ε hε h.1 h.2.1⟩) a').symm.trans (h3 ⟨B, hat ε hε hAs.1 hs.2.1⟩ a')
        have h6 := congrArg Complex.im h5
        have e1 : (P.QA As (w ε) a').im = P.im As (w ε) a' := by simp [QA]
        have e2 : (P.TQ As A T (w ε) a').im = ∑ a : A, T a' a * P.im A (w ε) a := by
          unfold TQ; rw [Complex.im_sum]; exact Finset.sum_congr rfl fun a _ => by simp [QA]
        rw [e1, e2, him ε hε hAs.1 hs.2.1] at h6
        rw [← h6]
        exact Finset.sum_congr rfl fun a _ => by rw [him ε hε h.1 h.2.1]
      obtain ⟨ε, h3, h4⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
      have h4' : (0:ℝ) < ε := h4
      have e1 := hev' ε h4'.le h3
      have e0 := hev' 0 le_rfl hev.self_of_nhds
      simp only [mul_add, Finset.sum_add_distrib, zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at e0 e1
      rw [e0] at e1
      have e2 : ε * ∑ a : A, T a' a * P.g A a b = ε * P.g As a' b := by
        rw [← add_left_cancel e1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      exact mul_left_cancel₀ h4'.ne' e2
    ext a' a
    have e1 : ∑ b ∈ B, P.g As a' b * P.h B b a = T a' a := by
      rw [Finset.sum_congr rfl fun b hb => by rw [← mv b hb a', Finset.sum_mul], Finset.sum_comm]
      have : ∀ x : A, ∑ b ∈ B, T a' x * P.g A x b * P.h B b a = T a' x * if (x : X) = a then 1 else 0 := fun x => by
        rw [← P.GH h.1 x x.2 a a.2, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_eq_single a]
      · rw [if_pos rfl, mul_one]
      · intro x _ hne; rw [if_neg fun e => hne (Subtype.ext e), mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    have e2 : ∑ b ∈ B, P.g As a' b * P.h B b a = ∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' a := by
      rw [Finset.sum_congr rfl fun b hb => by rw [← T_eq hO hs h b hb a' a'.2, Finset.sum_mul], Finset.sum_comm]
      have : ∀ x ∈ A, ∑ b ∈ B, (∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' x) * P.g A x b * P.h B b a = (∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' x) * if x = a then 1 else 0 := fun x hx => by
        rw [← P.GH h.1 x hx a a.2, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [Finset.sum_congr rfl this]
      simp
    rw [← e1, e2]
  have h3 : ∀ᶠ z in 𝓝 z0, ∀ A ∈ P.F, z0 ∈ P.St A → z ∈ P.St A → Q' z = P.TQ As A (fun a' a => ∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' a) z := by
    refine (Filter.eventually_all_finset _).2 fun A _ => ?_
    by_cases hA : z0 ∈ P.St A
    · obtain ⟨T, hT⟩ := h2 A hA
      obtain ⟨B, hB⟩ := hA
      rw [← key A B hB T hT]
      exact hT.mono fun z hz _ => hz
    · exact Eventually.of_forall fun z h => absurd h hA
  filter_upwards [h3, near c1 c2 z0] with z hz hn
  obtain ⟨A, B, hAB⟩ := P.at_ex z
  have h0 := hn A B hAB
  rw [hz A (P.lkF hAB.1).1 ⟨B, h0⟩ ⟨B, hAB⟩]
  funext a'
  exact (glue hO hs h0 hAB a').symm

end PM

end FLATCHARTS

namespace FLATCHARTS

open F1 F16 FUSSPL VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Defs4

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

attribute [local instance] vtop

open Filter Topology in
/-- **Lemma 2.2**, the flat charts, at each point `z₀` that is not on a mirror -/
def FLAT4 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) : Prop :=
  (∀ A A', z₀ ∈ Stc χ st m A → z₀ ∈ Std χ st m A' → LK χ st m A A' ∧ z₀ ∈ tau χ m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) A') ∧
  ∀ As, z₀ ∈ Stc χ st m As → ∃ T : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ,
    (∀ A, z₀ ∈ Stc χ st m A → (∀ A', z₀ ∈ Std χ st m A' → ∀ a' ∈ As, ∀ b ∈ A', ∑ a ∈ A, T A a' a * gV χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) a b = gV χ st m (As : Set (Set ((ℤ × B) × (B →₀ ℝ)))) a' b) ∧
      ∃ S : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ, (∀ a' ∈ As, ∑ a ∈ A, T A a' a * S a a' = 1) ∧ (∀ a' ∈ As, ∀ a'' ∈ As, a' ≠ a'' → ∑ a ∈ A, T A a' a * S a a'' = 0) ∧
        (∀ a ∈ A, ∑ a' ∈ As, S a a' * T A a' a = 1) ∧ ∀ a ∈ A, ∀ a₁ ∈ A, a ≠ a₁ → ∑ a' ∈ As, S a a' * T A a' a₁ = 0) ∧
    ∃ e : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (As → ℂ), z₀ ∈ e.source ∧
      (∀ z ∈ e.source, (∃ A, z ∈ Stc χ st m A) ∧ ∀ A, z ∈ Stc χ st m A → z₀ ∈ Stc χ st m A) ∧
      (∀ z ∈ e.source, z ∈ Stc χ st m As → ∀ a' : As, e z a' = QU χ st m As z a') ∧
      (∀ A, z₀ ∈ Stc χ st m A → ∀ z ∈ e.source, z ∈ Stc χ st m A → ∀ a' : As, e z a' = ∑ a ∈ A, (T A a' a : ℂ) * QU χ st m A z a) ∧
      (∀ z z', psiV χ st m z = psiV χ st m z' → ∀ a' : As, (e z a').re = (e z' a').re) ∧ (∀ z z', phiV χ st m z = phiV χ st m z' → ∀ a' : As, (e z a').im = (e z' a').im) ∧
      ∀ Q' : (B →₀ ℝ) × (B →₀ ℝ) → As → ℂ, (∀ᶠ z in 𝓝 z₀, z ∈ Stc χ st m As → ∀ a' : As, Q' z a' = QU χ st m As z a') →
        (∀ A, z₀ ∈ Stc χ st m A → ∃ T' : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ, ∀ᶠ z in 𝓝 z₀, z ∈ Stc χ st m A → ∀ a' : As, Q' z a' = ∑ a ∈ A, (T' a' a : ℂ) * QU χ st m A z a) →
        ∀ᶠ z in 𝓝 z₀, Q' z = e z

end Defs4

/-- `FLAT4` at each point off the mirrors, for each finite irreducible Coxeter system, each two-colouring and each `m ≥ 2`. The two clauses before it: there is a point on no mirror; if `ψ_a(z) > 0` for all vertices `a` of a facet, `z` is on no mirror. -/
def UNIT_FLATCH4 : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    (∃! st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
      (∃ z₀ : (B →₀ ℝ) × (B →₀ ℝ), ¬ OnMir cs z₀) ∧
      (∀ z₀, ∀ A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m → (∀ a ∈ A, 0 < psiV χ st m z₀ a) → ¬ OnMir cs z₀) ∧
      ∀ z₀, ¬ OnMir cs z₀ → FLAT4 cs χ st m z₀

/-- the transition matrices are invertible -/
theorem PM.T_inv {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} {z0 : E} (hO : P.Off z0) {As Bs A : Finset X} (hs : P.At z0 As Bs) (h : P.At z0 A Bs) :
    ∀ a' ∈ As, ∀ a'' ∈ As, ∑ a ∈ A, (∑ b' ∈ Bs, P.g As a' b' * P.h Bs b' a) * (∑ b' ∈ Bs, P.g A a b' * P.h Bs b' a'') = if a' = a'' then 1 else 0 := fun a' h1 a'' h2 => by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← P.GH hs.1 a' h1 a'' h2]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← PM.T_eq hO hs h b hb a' h1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

section Prf4

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
theorem flat4 {z₀ : V × V} (hz : ¬ OnMir cs z₀) : FLAT4 cs χ st m z₀ := by
  have hm : 1 ≤ m := by omega
  obtain ⟨k1, k2, -⟩ := crd_all hM χ hm2 hst
  have h3 := flat3 hM χ hm2 hst
  have hO : (MP hM χ hm2 hst).Off z₀ := fun A A' h => ⟨fun a ha h0 hi => hz ((h3.2.2.2.2.1 z₀).2 ⟨A, by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h⟩, a, ha, h0, by rw [QU_im hM χ hm2 hst]; exact hi⟩),
    fun b hb h0 hi => hz ((h3.2.2.2.2.2 z₀).2 ⟨A', by rw [Std_eq hM χ hm2 hst]; exact ⟨A, (PM.At_dual _).2 h⟩, b, hb, h0, by rw [QL_re hM χ hm2 hst]; exact hi⟩)⟩
  have all : ∀ A A', z₀ ∈ Stc χ st m A → z₀ ∈ Std χ st m A' → (MP hM χ hm2 hst).At z₀ A A' := fun A A' h h' => by
    rw [Stc_eq hM χ hm2 hst] at h; rw [Std_eq hM χ hm2 hst] at h'
    obtain ⟨A1, h⟩ := h
    obtain ⟨A2, h'⟩ := h'
    exact PM.all_lk hO h ((PM.At_dual _).1 h')
  refine ⟨fun A A' h h' => ⟨(all A A' h h').1, (tau_iff hM χ hm2 hst (all A A' h h').1 z₀).2 (all A A' h h')⟩, fun As hAs => ?_⟩
  obtain ⟨Bs, hs⟩ : ∃ Bs, (MP hM χ hm2 hst).At z₀ As Bs := by rw [Stc_eq hM χ hm2 hst] at hAs; exact hAs
  have hBs : z₀ ∈ Std χ st m Bs := by rw [Std_eq hM χ hm2 hst]; exact ⟨As, (PM.At_dual _).2 hs⟩
  obtain ⟨e, e1, e2, e3⟩ := PM.flat_homeo hO k1 k2 hs
  have hz0 : ∀ z ∈ e.source, ∀ A, z ∈ Stc χ st m A → z₀ ∈ Stc χ st m A := fun z hz A h => by
    rw [Stc_eq hM χ hm2 hst] at h ⊢
    obtain ⟨A', h⟩ := h
    exact ⟨A', e3 z hz A A' h⟩
  have qa : ∀ (A : Finset Cl) (z : V × V), ∀ a : A, QU χ st m A z a = (MP hM χ hm2 hst).QA A z a := fun A z a => QU_eq hM χ hm2 hst A z a
  have tq : ∀ (A : Finset Cl) (z : V × V), ∀ T : Cl → Cl → ℝ, ∀ a' : As, ∑ a ∈ A, (T a' a : ℂ) * QU χ st m A z a = (MP hM χ hm2 hst).TQ As A (fun a' a => T a' a) z a' := fun A z T a' => by
    unfold PM.TQ
    rw [← Finset.sum_coe_sort A]
    exact Finset.sum_congr rfl fun a _ => by rw [qa]
  refine ⟨fun A a' a => ∑ b' ∈ Bs, gV χ st m (As : Set Cl) a' b' * hV χ st m (Bs : Set Cl) b' a, fun A hA => ⟨fun A' hA' a' ha' b hb => ?_, fun a a' => ∑ b' ∈ Bs, gV χ st m (A : Set Cl) a b' * hV χ st m (Bs : Set Cl) b' a', ?_⟩,
    e, e1, fun z hz => ⟨?_, hz0 z hz⟩, fun z hz h a' => ?_, fun A hA z hz h a' => ?_, fun z z' h a' => ?_, fun z z' h a' => ?_, fun Q' h1 h2 => ?_⟩
  · exact PM.T_eq hO hs (all A A' hA hA') b hb a' ha'
  · have hA' := all A Bs hA hBs
    have u1 := PM.T_inv hO hs hA'
    have u2 := PM.T_inv hO hA' hs
    exact ⟨fun a' h => (u1 a' h a' h).trans (if_pos rfl), fun a' h a'' h' hne => (u1 a' h a'' h').trans (if_neg hne), fun a' h => (u2 a' h a' h).trans (if_pos rfl), fun a' h a'' h' hne => (u2 a' h a'' h').trans (if_neg hne)⟩
  · obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
    exact ⟨A, by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h⟩⟩
  · rw [Stc_eq hM χ hm2 hst] at h
    obtain ⟨A', h⟩ := h
    rw [e2, QU_eq hM χ hm2 hst, PM.QF, PM.QA, ← PM.psi_re' hs.1 h.2.1 a'.2]
  · rw [Stc_eq hM χ hm2 hst] at h
    obtain ⟨A', h⟩ := h
    rw [e2, tq A z (fun a' a => ∑ b' ∈ Bs, gV χ st m (As : Set Cl) a' b' * hV χ st m (Bs : Set Cl) b' a) a']
    exact PM.glue hO hs (e3 z hz A A' h) h a'
  · have h' : (MP hM χ hm2 hst).psi z = (MP hM χ hm2 hst).psi z' := h
    rw [e2, e2]; simp [PM.QF, PM.re, h']
  · have h' : (MP hM χ hm2 hst).phi z = (MP hM χ hm2 hst).phi z' := h
    rw [e2, e2]; simp [PM.QF, PM.im, h']
  · have := PM.flat_uniq hO k1 k2 hs Q' (h1.mono fun z hz h a => (hz (by rw [Stc_eq hM χ hm2 hst]; exact h) a).trans (qa As z a)) fun A hA => by
      obtain ⟨T', hT⟩ := h2 A (by rw [Stc_eq hM χ hm2 hst]; exact hA)
      exact ⟨fun a' a => T' a' a, hT.mono fun z hz h => funext fun a' => (hz (by rw [Stc_eq hM χ hm2 hst]; exact h) a').trans (tq A z T' a')⟩
    exact this.mono fun z hz => hz.trans (e2 z).symm

include hM hst hm2 in
/-- if the support of `ψ(z)` is a facet, `z` is on no mirror -/
theorem off_int {z : V × V} {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) (h : ∀ a ∈ A, 0 < psiV χ st m z a) : ¬ OnMir cs z := by
  rintro ⟨w, hw, h1⟩
  have h2 := (fix_iff' hM χ hm2 hst w z).1 ((mir_wL w z).2 h1)
  obtain ⟨x, hx, hx'⟩ := rf_nf hM χ hm2 hst hw hA
  exact hx' (h2 x (Or.inl (h x hx).ne'))

include hM hst hm2 in
theorem off_ex : ∃ z : V × V, ¬ OnMir cs z := by
  classical
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex 0
  have hA : LK χ st m A A := (MP hM χ hm2 hst).self ((MP hM χ hm2 hst).lkF h.1).1
  obtain ⟨u1, -⟩ := (MP hM χ hm2 hst).uni hA (fun b => if b ∈ A then 1 else 0) (fun _ => 0) (fun b => by split_ifs <;> norm_num) (fun _ => le_rfl) (fun _ hb => if_neg hb) (fun _ _ => rfl) (∑ b ∈ A, rv χ m false b) (by
    simp only [zero_smul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun b hb => by rw [if_pos hb, one_smul]; rfl)
  refine ⟨∑ b ∈ A, rv χ m false b, off_int hM χ hm2 hst (A := A) hA.1 fun a ha => ?_⟩
  rw [show psiV χ st m (∑ b ∈ A, rv χ m false b) a = _ from congrFun u1 a, if_pos ha]
  exact one_pos

end Prf4

end FLATCHARTS
