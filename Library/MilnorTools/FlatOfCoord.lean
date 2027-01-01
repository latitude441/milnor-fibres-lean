/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SinSmall
public import Library.MilnorTools.ShWinInj

@[expose] public section

/-!
# The link of a vertex in the flat charts, and a frame from its coordinates

HAND PROOF. The points `z` of the fan have at each facet `A` two sets of real coordinates: `ψ_a(z)`
and `Im Q_a(z)`, `a ∈ A`. (1) Flips. If two facets at a point differ by the exchange of `a` for `q`
(sign `s`, coefficients `c`), then at a point with `ψ_a = 0` and that sign of `Im Q_a` we have `ψ_q
= 0`, `Im Q_q = - Im Q_a`, and `Im Q_e` becomes `Im Q_e + c_e Im Q_a` for the other vertices `e`
(`Flp.at`). Each change of the first facet at a point is a sequence of such flips (`step_flp`). (2)
The link. The facets that contain a vertex `u` correspond to the facets `φ(A)` of the smaller fans
of the components. A flip at `a ≠ u` is a flip of `φ(A)` with the same sign and coefficients in one
component, and changes nothing in the others (`lnk_ok`, `lnk_ok_dual`, `lnkF_ok`). (3) The
projection. If a point `p` of the smaller fan has at `φ(A)` the coordinates that `z` has at `A`,
then this holds for all facets at `z`: go along a gallery and use that both sides change by the same
rule (`rl_all`). So there is one continuous map `p` on `{ψ_u > 0}` with this property; on each star
it is an inverse chart map, and the stars are a finite closed cover (`fanv`). (4) The last
coordinate. The matrices of the linked pairs at `u` are those of the smaller fans, with zero entries
between components (`mt_all`). If also `φ_u > 0`, then `Im Q_u = φ_u + t_A(p)` with `t_A` linear in
the coordinates of `p` (`im_up`). Without this condition, first raise `Im Q_u` by a number `T` and
leave the other coordinates (`up_ex`); the same `T` serves all facets at `z`. So there is one
continuous `Y` with `Im Q_u = Y + t_A(p)` for all `A` that contain `u` (`fib`). (5) The product. The
map `z ↦ (p(z), ψ_u + iY)` is a homeomorphism of `{ψ_u > 0}` onto the product of the smaller fans
and the half plane `Re > 0` (`prod_chart`, and `fibre` at the vertices `g v_i`). It is onto because
a facet with given images is found component by component (`LnkF.move`). It is injective because a
facet is determined by its images (`LnkF.ext`) and a point by its coordinates in one facet. (6)
Frames. If near a point each flat coordinate `w_i` is a member `φ_i` of a real form of solutions,
then the `φ_i` are a frame (`flat_of_coord`): suppose `∑ c_i φ_i = 0` with real `c_i`; the same
relation holds for the coordinates near the point; move by `t > 0` along the ray `k`; only `w_k`
changes, by `t`; so `c_k t = 0`. (7) Invariance. An element of the group that fixes the vertex acts
on `p` by its components, and `t_A`, `ψ_u` and `Y` are invariant, by the uniqueness of these maps
and the invariance of the matrices (`pz_n`, `tA_n`, `y_n`).

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. The level is `m ≥ 2`.
-/

namespace HOLM
end HOLM

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

section

namespace FANVM

open FLATCHARTS Topology Filter

open STARM (Lst SU J_ex SU_uniq)

section Abs

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

/-- `A' = A - a + q` is THE FLIP of the facet `A` at `a` with the sign `s`, with the coefficients `c`: for each `B` linked with `A` for which the row `a` of `G^(A,B)` has the sign `s`, `(A', B)` is linked and `(1.3)` holds -/
structure Flp (P : PM X E) (s : Bool) (A : Finset X) (a q : X) (A' : Finset X) (c : X → ℝ) : Prop where
  qn : q ∉ A
  eq : A' = insert q (A.erase a)
  hc : ∀ B, P.lk A B → (∀ b ∈ B, 0 ≤ bsg s * P.g A a b) → P.lk A' B ∧ ∀ b ∈ B, P.h B b q = -P.h B b a + ∑ e ∈ A.erase a, c e * P.h B b e

/-- the next flip: `(A, A')` is linked with the matrix of the flip -/
theorem flp_next {A A' : Finset X} {a q : X} {c : X → ℝ} (h : P.lk A A') (ha : a ∈ A) (hq : q ∉ A) (e : A' = insert q (A.erase a)) (g1 : P.g A a q = -1) (g2 : ∀ e ∈ A.erase a, P.g A e q = c e) :
    Flp P false A a q A' c := by
  obtain ⟨hA, hA'⟩ := P.lkF h
  obtain ⟨q', c', H⟩ := P.flA hA a ha false
  have hqq : q ∉ A.erase a := fun h => hq (Finset.mem_of_mem_erase h)
  have mq : q ∈ A' := by rw [e]; exact Finset.mem_insert_self _ _
  have me : ∀ x ∈ A.erase a, x ∈ A' := fun x hx => by rw [e]; exact Finset.mem_insert_of_mem hx
  have hne : A' ≠ A := fun h => hq (h ▸ mq)
  have row : ∀ b ∈ A', 0 ≤ bsg false * P.g A a b := fun b hb => by
    rw [e, Finset.mem_insert] at hb
    rcases hb with rfl | hb
    · rw [g1]; norm_num [bsg]
    · rw [P.gs hA a ha b (Finset.mem_of_mem_erase hb), ite_eq_right (Finset.ne_of_mem_erase hb).symm, mul_zero]
  obtain ⟨h1, h2, h3, h4⟩ := H A' h row
  have h5 := h4 A' (P.self hA') hne me
  have hqq' : q = q' := by
    have : q ∈ insert q' (A.erase a) := h5 ▸ mq
    exact (Finset.mem_insert.1 this).resolve_right hqq
  subst hqq'
  have col : ∀ x ∈ A, P.g A x q * P.h A' q a + (if x = a then 0 else P.h A' x a) = if x = a then 1 else 0 := fun x hx => by
    have k := P.GH h x hx a ha
    rw [e, Finset.sum_insert hqq, ← e] at k
    rw [← k]; congr 1
    rw [Finset.sum_congr rfl fun b hb => by rw [P.gs hA x hx b (Finset.mem_of_mem_erase hb), ite_mul, one_mul, zero_mul]]
    rw [Finset.sum_ite_eq]
    by_cases hxa : x = a
    · subst hxa; simp
    · rw [ite_eq_right hxa, ite_eq_left (Finset.mem_erase.2 ⟨hxa, hx⟩)]
  have k1 : P.h A' q a = -1 := by have := col a ha; rw [g1] at this; simp at this; linarith
  have k2 : ∀ x ∈ A.erase a, P.h A' x a = c x := fun x hx => by
    have := col x (Finset.mem_of_mem_erase hx)
    rw [g2 x hx, k1, ite_eq_right (Finset.ne_of_mem_erase hx), ite_eq_right (Finset.ne_of_mem_erase hx)] at this; linarith
  have hcc : ∀ x ∈ A.erase a, c' x = c x := fun x hx => by
    have k := h3 x (me x hx)
    rw [P.hs hA' x (me x hx) q mq, ite_eq_right (show ¬ x = q from fun h => hqq (h ▸ hx)), Finset.sum_congr rfl fun b hb => by rw [P.hs hA' x (me x hx) b (me b hb), mul_ite, mul_one, mul_zero], Finset.sum_ite_eq, ite_eq_left hx, k2 x hx] at k
    linarith
  refine ⟨hq, e, fun B hB hr => ?_⟩
  obtain ⟨-, b2, b3, -⟩ := H B hB hr
  refine ⟨e ▸ b2, fun b hb => (b3 b hb).trans ?_⟩
  rw [Finset.sum_congr rfl fun x hx => by rw [hcc x hx]]

/-- the previous flip: `(A', A)` is linked with the matrix of the flip `A' → A` -/
theorem flp_prev {A A' : Finset X} {a q : X} {c : X → ℝ} (h : P.lk A' A) (ha : a ∈ A) (hq : q ∉ A) (e : A' = insert q (A.erase a)) (g1 : P.g A' q a = -1) (g2 : ∀ e ∈ A.erase a, P.g A' e a = c e) :
    Flp P true A a q A' c := by
  obtain ⟨hA', hA⟩ := P.lkF h
  obtain ⟨q', c', H⟩ := P.flA hA a ha true
  have hqq : q ∉ A.erase a := fun h => hq (Finset.mem_of_mem_erase h)
  have mq : q ∈ A' := by rw [e]; exact Finset.mem_insert_self _ _
  have me : ∀ x ∈ A.erase a, x ∈ A' := fun x hx => by rw [e]; exact Finset.mem_insert_of_mem hx
  have hne : A' ≠ A := fun h => hq (h ▸ mq)
  have row : ∀ b ∈ A, 0 ≤ bsg true * P.g A a b := fun b hb => by
    rw [P.gs hA a ha b hb]; split_ifs <;> norm_num [bsg]
  obtain ⟨h1, h2, h3, h4⟩ := H A (P.self hA) row
  have h5 := h4 A' h hne me
  have hqq' : q = q' := by
    have : q ∈ insert q' (A.erase a) := h5 ▸ mq
    exact (Finset.mem_insert.1 this).resolve_right hqq
  subst hqq'
  have col : ∀ x ∈ A.erase a, P.h A x q * P.g A' q a + P.g A' x a = 0 := fun x hx => by
    have hxA := Finset.mem_of_mem_erase hx
    have k := P.HG h x hxA a ha
    rw [e, Finset.sum_insert hqq, ← e, ite_eq_right (Finset.ne_of_mem_erase hx)] at k
    rw [← k]; congr 1
    rw [Finset.sum_congr rfl fun b hb => by rw [P.hs hA x hxA b (Finset.mem_of_mem_erase hb), ite_mul, one_mul, zero_mul], Finset.sum_ite_eq, ite_eq_left hx]
  have hcc : ∀ x ∈ A.erase a, c' x = c x := fun x hx => by
    have hxA := Finset.mem_of_mem_erase hx
    have k := h3 x hxA
    rw [P.hs hA x hxA a ha, ite_eq_right (Finset.ne_of_mem_erase hx), Finset.sum_congr rfl fun b hb => by rw [P.hs hA x hxA b (Finset.mem_of_mem_erase hb), mul_ite, mul_one, mul_zero], Finset.sum_ite_eq, ite_eq_left hx] at k
    have k' := col x hx
    rw [g1, g2 x hx] at k'; linarith
  refine ⟨hq, e, fun B hB hr => ?_⟩
  obtain ⟨-, b2, b3, -⟩ := H B hB hr
  refine ⟨e ▸ b2, fun b hb => (b3 b hb).trans ?_⟩
  rw [Finset.sum_congr rfl fun x hx => by rw [hcc x hx]]

/-- the change (2.2) at a point -/
theorem Flp.at {s : Bool} {A A' : Finset X} {a q : X} {c : X → ℝ} (f : Flp P s A a q A' c) {z : E} {B : Finset X} (h : P.At z A B) (ha : a ∈ A) (h0 : P.psi z a = 0) (hs : 0 ≤ bsg s * P.im A z a) :
    ∃ B', P.At z A' B' ∧ P.psi z q = 0 ∧ P.im A' z q = -P.im A z a ∧ ∀ e ∈ A.erase a, P.im A' z e = P.im A z e + c e * P.im A z a := by
  obtain ⟨B', h1, h2⟩ := PM.row_at h ha s hs
  obtain ⟨k1, k2⟩ := f.hc B' h1.1 h2
  have e := f.eq; subst e
  exact ⟨B', PM.change h1 ha h0 f.qn k1 k2⟩

/-- a change of the first facet at `z` is a flip with a sign -/
theorem step_flp {z : E} {A A₂ : Finset X} (h : P.St1 z A A₂) : ∃ a s, a ∈ A ∧ P.psi z a = 0 ∧ (∃ B, P.At z A B) ∧ 0 ≤ bsg s * P.im A z a ∧ ∀ q A' c, Flp P s A a q A' c → A₂ = A' := by
  obtain ⟨B, a, h1, h2, ha, h0, hne, hs⟩ := h
  obtain ⟨s, hr⟩ := PM.rgs h1.1 ha
  refine ⟨a, s, ha, h0, ⟨B, h1⟩, ?_, fun q A' c f => ?_⟩
  · rw [PM.im_eq h1, Finset.mul_sum]
    exact Finset.sum_nonneg fun b hb => by rw [← mul_assoc]; exact mul_nonneg (hr b hb) (P.phi0 z b)
  · obtain ⟨q', c', H⟩ := P.flA (P.lkF h1.1).1 a ha s
    obtain ⟨-, -, -, u⟩ := H B h1.1 hr
    have hA' : A' ≠ A := fun e => f.qn (e ▸ f.eq ▸ Finset.mem_insert_self _ _)
    rw [u A₂ h2.1 hne hs, u A' (f.hc B h1.1 hr).1 hA' (f.eq ▸ Finset.subset_insert _ _)]

variable {X' E' : Type} [LinearOrder X'] [AddCommGroup E'] [Module ℝ E'] {P' : PM X' E'}

/-- **THE LINK OF A VERTEX `u`, ONE COMPONENT**: `φ A` is the facet of the smaller fan of the facet `A ∋ u`, `κ` carries the vertices of the smaller fan to the vertices of the fan; each flip of `A` at `a ≠ u` is, with the same sign and coefficients, a flip of `φ A`,
or it does not change `φ A` and its coefficients are `0` there -/
structure Lnk (P : PM X E) (P' : PM X' E') (u : X) (φ : Finset X → Finset X') (κ : X' → X) : Prop where
  fac : ∀ A ∈ P.F, u ∈ A → φ A ∈ P'.F
  mem : ∀ A ∈ P.F, u ∈ A → ∀ x ∈ φ A, κ x ∈ A ∧ κ x ≠ u
  inj : ∀ A ∈ P.F, u ∈ A → ∀ x ∈ φ A, ∀ y ∈ φ A, κ x = κ y → x = y
  flp : ∀ A ∈ P.F, u ∈ A → ∀ a ∈ A, a ≠ u → ∀ s, ∃ q A' c, Flp P s A a q A' c ∧
    ((∃ a' q', a' ∈ φ A ∧ κ a' = a ∧ κ q' = q ∧ Flp P' s (φ A) a' q' (φ A') fun x => c (κ x)) ∨ (φ A' = φ A ∧ ∀ x ∈ φ A, κ x ≠ a ∧ c (κ x) = 0))

/-- `p` is the point of the star of `φ A` with the coordinates that `z` has at `A` -/
def Rl (P : PM X E) (P' : PM X' E') (φ : Finset X → Finset X') (κ : X' → X) (A : Finset X) (z : E) (p : E') : Prop :=
  (∃ B', P'.At p (φ A) B') ∧ ∀ x ∈ φ A, P'.psi p x = P.psi z (κ x) ∧ P'.im (φ A) p x = P.im A z (κ x)

/-- **ONE POINT FOR ALL FACETS OF THE STAR** -/
theorem rl_all {u : X} {φ : Finset X → Finset X'} {κ : X' → X} (L : Lnk P P' u φ κ) {z : E} (hu : 0 < P.psi z u) {A₁ B₁ A₂ B₂ : Finset X} (h1 : P.At z A₁ B₁) (h2 : P.At z A₂ B₂) {p : E'}
    (h : Rl P P' φ κ A₁ z p) : Rl P P' φ κ A₂ z p := by
  have hmem : ∀ {A B}, P.At z A B → u ∈ A := fun hA => by by_contra hn; rw [hA.2.1 u hn] at hu; exact lt_irrefl _ hu
  have ch := PM.chain h1 h2
  clear h2
  induction ch with
  | refl => exact h
  | @tail A A₂ _ st ih =>
    obtain ⟨⟨B', hB'⟩, hx⟩ := ih
    obtain ⟨a, s, ha, h0, ⟨B, hB⟩, hs, hu2⟩ := step_flp st
    have hAF := (P.lkF hB.1).1
    have huA := hmem hB
    have hau : a ≠ u := fun e => by rw [← e, h0] at hu; exact lt_irrefl _ hu
    obtain ⟨q, A', c, f, H⟩ := L.flp A hAF huA a ha hau s
    obtain rfl := hu2 q A' c f
    obtain ⟨C, hC, f1, f2, f3⟩ := f.at hB ha h0 hs
    have hA'F := (P.lkF hC.1).1
    rcases H with ⟨a', q', ha', rfl, rfl, f'⟩ | ⟨e, H⟩
    · obtain ⟨C', hC', f1', f2', f3'⟩ := f'.at hB' ha' (by rw [(hx a' ha').1, h0]) (by rw [(hx a' ha').2]; exact hs)
      refine ⟨⟨C', hC'⟩, fun x hx' => ?_⟩
      have hx2 := hx'
      rw [f'.eq, Finset.mem_insert] at hx2
      rcases hx2 with rfl | hx2
      · exact ⟨by rw [f1', f1], by rw [f2', f2, (hx a' ha').2]⟩
      · have hxA := Finset.mem_of_mem_erase hx2
        refine ⟨(hx x hxA).1, ?_⟩
        rw [f3' x hx2, f3 (κ x) (Finset.mem_erase.2 ⟨fun e => Finset.ne_of_mem_erase hx2 (L.inj A hAF huA x hxA a' ha' e), (L.mem A hAF huA x hxA).1⟩), (hx x hxA).2, (hx a' ha').2]
    · unfold Rl; rw [e]
      refine ⟨⟨B', hB'⟩, fun x hx' => ⟨(hx x hx').1, ?_⟩⟩
      rw [f3 (κ x) (Finset.mem_erase.2 ⟨(H x hx').1, (L.mem A hAF huA x hx').1⟩), (H x hx').2, zero_mul, add_zero]; exact (hx x hx').2

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [TopologicalSpace E'] [IsTopologicalAddGroup E'] [ContinuousSMul ℝ E'] [T2Space E']

theorem st_closed (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) (A : Finset X) : IsClosed (P.St A) := by
  classical
  have e : P.St A = ⋃ B ∈ P.F.filter (P.lk A), {z | (∀ i, i ∉ A → P.psi z i = 0) ∧ ∀ i, i ∉ B → P.phi z i = 0} := by
    ext z; simp only [Set.mem_iUnion, Finset.mem_filter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨B, h⟩; exact ⟨B, ⟨(P.lkF h.1).2, h.1⟩, h.2⟩
    · rintro ⟨B, ⟨-, h1⟩, h2⟩; exact ⟨B, h1, h2⟩
  rw [e]
  refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun B _ => ?_
  have s1 : {z : E | (∀ i, i ∉ A → P.psi z i = 0) ∧ ∀ i, i ∉ B → P.phi z i = 0} = (⋂ i, ⋂ (_ : i ∉ A), {z | P.psi z i = 0}) ∩ ⋂ i, ⋂ (_ : i ∉ B), {z | P.phi z i = 0} := by
    ext z; simp
  rw [s1]
  exact (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (c1 i) continuous_const).inter (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (c2 i) continuous_const)

theorem im_cont (c2 : ∀ i, Continuous fun z => P.phi z i) (A : Finset X) (a : X) : Continuous fun z => P.im A z a :=
  continuous_finsetSum _ fun b _ => continuous_const.mul (c2 b)

/-- **LEMMA FANV, abstract, one component**: one continuous map `p` on `{ψ_u > 0}` that reads the coordinates at the smaller fan, for ALL facets at the point; it is unique -/
theorem fanv {u : X} {φ : Finset X → Finset X'} {κ : X' → X} (L : Lnk P P' u φ κ) (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i)
    (c1' : ∀ i, Continuous fun z => P'.psi z i) (c2' : ∀ i, Continuous fun z => P'.phi z i) :
    ∃ p : E → E', ContinuousOn p {z | 0 < P.psi z u} ∧ ∀ z, 0 < P.psi z u → ∀ A B, P.At z A B → u ∈ A ∧ Rl P P' φ κ A z (p z) ∧ ∀ p', Rl P P' φ κ A z p' → p' = p z := by
  classical
  have hmem : ∀ {z A B}, 0 < P.psi z u → P.At z A B → u ∈ A := fun hu hA => by by_contra hn; rw [hA.2.1 u hn] at hu; exact lt_irrefl _ hu
  have hl : ∀ A : Finset X', Lst A (Subtype.val : A → X') := fun A => ⟨Subtype.val_injective, fun v => ⟨fun h => ⟨⟨v, h⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩⟩
  let w : ∀ A : Finset X, E → φ A → ℂ := fun A z x => ⟨P.psi z (κ x), P.im A z (κ x)⟩
  have hw : ∀ A, Continuous (w A) := fun A => continuous_pi fun x => by
    have e : (fun z => w A z x) = fun z => ((P.psi z (κ x) : ℝ) : ℂ) + ((P.im A z (κ x) : ℝ) : ℂ) * Complex.I := by funext z; apply Complex.ext <;> simp [w]
    rw [e]; exact (Complex.continuous_ofReal.comp (c1 _)).add ((Complex.continuous_ofReal.comp (im_cont c2 A _)).mul continuous_const)
  have rs : ∀ A z q, SU P' (φ A) Subtype.val q (w A z) ↔ Rl P P' φ κ A z q := fun A z q => and_congr_right fun _ => ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩
  have hJ : ∀ A, ∃ J : (φ A → ℂ) → E', A ∈ P.F → u ∈ A → Continuous J ∧ ∀ z, Rl P P' φ κ A z (J (w A z)) ∧ ∀ q, Rl P P' φ κ A z q → q = J (w A z) := fun A => by
    by_cases h : A ∈ P.F ∧ u ∈ A
    · obtain ⟨J, j1, j2, j3⟩ := J_ex c1' c2' (L.fac A h.1 h.2) (hl _)
      exact ⟨J, fun _ _ => ⟨j1, fun z => ⟨(rs A z _).1 (j2 _ fun x => P.psi0 z _), fun q hq => (j3 _ _ ((rs A z q).2 hq)).symm⟩⟩⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose J hJ using hJ
  have hex : ∀ z, ∃ A B, P.At z A B := P.at_ex
  choose A0 B0 h0 using hex
  have key : ∀ z, 0 < P.psi z u → ∀ A B, P.At z A B → J (A0 z) (w (A0 z) z) = J A (w A z) := fun z hz A B hA => by
    obtain ⟨-, k1⟩ := hJ (A0 z) (P.lkF (h0 z).1).1 (hmem hz (h0 z))
    obtain ⟨-, k2⟩ := hJ A (P.lkF hA.1).1 (hmem hz hA)
    exact (k2 z).2 _ (rl_all L hz (h0 z) hA (k1 z).1)
  refine ⟨fun z => J (A0 z) (w (A0 z) z), ?_, fun z hz A B hA => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    let f : P.F → Set {z | 0 < P.psi z u} := fun A => Subtype.val ⁻¹' P.St A
    refine (locallyFinite_of_finite f).continuous ?_ (fun A => (st_closed c1 c2 A.1).preimage continuous_subtype_val) fun A => ?_
    · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨⟨A0 z, (P.lkF (h0 z).1).1⟩, ⟨B0 z, h0 z⟩⟩
    · by_cases huA : u ∈ A.1
      · refine ContinuousOn.congr (f := fun z : {z | 0 < P.psi z u} => J A.1 (w A.1 z.1)) (Continuous.continuousOn (((hJ A.1 A.2 huA).1.comp (hw _)).comp continuous_subtype_val)) fun z hz => ?_
        obtain ⟨B, hB⟩ := hz
        exact key z.1 z.2 _ _ hB
      · intro z hz; obtain ⟨B, hB⟩ := hz; exact absurd (hmem z.2 hB) huA
  · have k := hJ A (P.lkF hA.1).1 (hmem hz hA)
    show u ∈ A ∧ Rl P P' φ κ A z (J (A0 z) (w (A0 z) z)) ∧ ∀ p', Rl P P' φ κ A z p' → p' = J (A0 z) (w (A0 z) z)
    rw [key z hz A B hA]
    exact ⟨hmem hz hA, k.2 z⟩

end Abs

end FANVM

end

section

namespace FANVM

open STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open ODDEND (flS flM Fl0 BC)

open ODDPLAN (VChart vray)

open PERC (Joint jp)

open TUBE (WallC WallF WD)

open FIVEFLIPS (Rem)

open COVERM (sm_TV)

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

include hM hst hm2 in
/-- the linked pair of a flip, for two given facets with one group element in the window: the labels `x k`, `k ∈ F`, all at the time `s`, are replaced by later labels `x' k`, at most `h` later, with `d(x' k) = - d(x k) + ∑ c_ik d(x i)`: the facets are linked, with the matrix of the flip -/
theorem lk_flip {D D' : Set (ℤ × B)} (hD : IsCl χ st m D) (hD' : IsCl χ st m D') {x x' : B → ℤ × B} (hx : Enu χ st m D x) (hx' : Enu χ st m D' x')
    (F : Finset B) (c : B → B → ℝ) (s : ℤ) {g : W} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Finset Cl} (h1 : Fct χ st m D y f (A : Set Cl)) (h1' : Fct χ st m D' y' f' (A' : Set Cl))
    (h3 : ∀ e ∈ Wn χ m D s, y e = ρ cs g (lv χ e)) (h3' : ∀ e ∈ Wn χ m D' s, y' e = ρ cs g (lv χ e)) (w1 : ∀ i, x i ∈ Wn χ m D s) (w1' : ∀ i, x' i ∈ Wn χ m D' s) (e : ∀ i, i ∉ F → x' i = x i) (t : ∀ i ∈ F, (x i).1 = s ∧ (x' i).1 ≤ s + χ.order)
    (r : ∀ k ∈ F, dv χ (x' k) = -dv χ (x k) + ∑ i ∈ Finset.univ.filter (· ∉ F), c i k • dv χ (x i)) (r' : ∀ k ∈ F, ∀ i, i ∉ F → c i k ≠ 0 → (x i).1 ≤ (x' k).1) :
    LK χ st m A A' ∧ ∀ i k, gV χ st m (A : Set Cl) (vt χ st m x y i) (vt χ st m x' y' k) = flM F c i k := by
  classical
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have ha := lst_vt χ hM hst h1 hx
  have ha' := lst_vt χ hM hst h1' hx'
  have hF : A ∈ (PP).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst h1)
  have hF' : A' ∈ (PP).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst h1')
  have em : ∀ i, i ∉ F → vt χ st m x' y' i = vt χ st m x y i := fun i hi => by
    unfold vt; rw [h3' _ (w1' i), h3 _ (w1 i), e i hi]
  have lk : LK χ st m A A' := by
    refine ⟨fct_mem χ hM hm hst h1, fct_mem χ hM hm hst h1', fun u hu u' hu' => ?_⟩
    obtain ⟨i, rfl⟩ := (ha.2 u).1 hu
    obtain ⟨j, rfl⟩ := (ha'.2 u').1 hu'
    by_cases hi : i ∈ F
    · by_cases hj : j ∈ F
      · refine ⟨x i, x' j, g, hD.1.pl _ (hx.1 i), hD'.1.pl _ (hx'.1 j), ?_, ?_, ?_, ?_, Or.inl ?_⟩
        · have := ((mem_Wn χ).1 (w1' j)).2.1; have := (t i hi).1; omega
        · have := ((mem_Wn χ).1 (w1' j)).2.2; have := (t i hi).1; omega
        · unfold vt; rw [h3 _ (w1 i)]
        · unfold vt; rw [h3' _ (w1' j)]
        · have := (t j hj).2; have := (t i hi).1; omega
      · exact lk_self hM χ hm hst h1 _ (ha.mem i) _ (by rw [em j hj]; exact ha.mem j)
    · exact lk_self hM χ hm hst h1' _ (by rw [← em i hi]; exact ha'.mem i) _ (ha'.mem j)
  refine ⟨lk, fun i k => ?_⟩
  by_cases hk : k ∈ F
  · set z := x' k with hz
    have hz1 : s ≤ z.1 := ((mem_Wn χ).1 (w1' k)).2.1
    have hz2 : z.1 ≤ s + χ.order := (t k hk).2
    have hz3 : (x k).1 = s := (t k hk).1
    have hz4 : ∀ i, s ≤ (x i).1 := fun i => ((mem_Wn χ).1 (w1 i)).2.1
    set X : B → ℤ × B := fun i => lif χ st m (z.1 + (1 - Lp χ m)) (x i) with hX
    have hXe : Enu χ st m D X := enu_lif hM χ hst hD.1 hx _
    have hXi : Function.Injective X := enu_inj hM χ hst hD.1 hx _
    have ek : ∀ i, z.1 + (1 - Lp χ m) ≤ (x i).1 → (x i).1 ≤ z.1 → X i = x i := fun i h4 h5 => lif_eq hM χ hst (SL_refl χ _) ⟨h4, by omega⟩
    have hXk : X k = x k := ek k (by omega) (by omega)
    have hXc : ∀ i, i ∉ F → c i k ≠ 0 → X i = x i := fun i hi hc => ek i (by have := hz4 i; omega) (r' k hk i hi hc)
    let G : ℤ × B → ℝ := fun u => ∑ j, if X j = u then flM F c j k else 0
    have hG : ∀ j, G (X j) = flM F c j k := fun j => by
      show ∑ l, (if X l = X j then flM F c l k else 0) = _
      rw [Finset.sum_eq_single j (fun l _ hl => ite_eq_right fun h => hl (hXi h)) (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl]
    have hsum : dv χ z = ∑ u ∈ Wn χ m D (z.1 + (1 - Lp χ m)), G u • dv χ u := by
      rw [sum_Wn hM χ hst hD.1 hx, r k hk]
      show _ = ∑ j, G (X j) • dv χ (X j)
      simp only [hG]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ F)]
      congr 1
      · rw [Finset.sum_eq_single k (fun j hj hjk => ?_) (fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) h)]
        · rw [hXk]; simp [flM, hk]
        · have : j ∈ F := (Finset.mem_filter.1 hj).2
          have h' : ¬ k = j := fun h => hjk h.symm
          simp [flM, this, h']
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj : j ∉ F := (Finset.mem_filter.1 hj).2
        have hkj : k ≠ j := fun h => hj (h ▸ hk)
        have : flM F c j k = c j k := by simp [flM, hj, hk, hkj]
        rw [this]
        by_cases hc : c j k = 0
        · simp [hc]
        · rw [hXc j hj hc]
    have hw := lif_win hM χ (m := m) (st := st) (z.1 + (1 - Lp χ m)) (x i)
    have h5 := cf_eq hM χ hm hst (δ := 1 - Lp χ m) h1 (x := X i) (z := z) (hXe.1 i) (hD'.1.pl _ (hx'.1 k)) hw.1 hw.2 hsum (y' z)
    rw [hG] at h5
    refine Eq.trans ?_ h5
    show cf χ st m (1 - Lp χ m) _ _ _ = _
    congr 1
    exact (FIVEFLIPS.vtx_lift hM χ hst h1 (hx.1 i) _).symm
  · rw [em k hk]
    refine ((PP).gs hF _ (ha.mem i) _ (ha.mem k)).trans ?_
    by_cases h : i = k
    · subst h; simp [flM, hk]
    · rw [ite_eq_right fun e => h (ha.1 e)]
      have h' : ¬ k = i := fun e => h e.symm
      by_cases hi : i ∈ F
      · simp [flM, hi, h']
      · simp [flM, hi, hk, h']

include hM hst hm2 in
/-- **A WALL IS A LINKED PAIR** with the matrix of the flip -/
theorem wallF_lk {A A' : Finset Cl} {v q : Cl} {c : Cl → ℝ} (H : WallF χ st m (A : Set Cl) (A' : Set Cl) v q c) :
    LK χ st m A A' ∧ v ∈ A ∧ q ∉ A ∧ A' = insert q (A.erase v) ∧ gV χ st m (A : Set Cl) v q = -1 ∧ ∀ e ∈ A.erase v, gV χ st m (A : Set Cl) e q = c e := by
  obtain ⟨D, D', b, b', c₀, y, y', f, f', d⟩ := TUBE.wd_of hM χ (by omega) hst H
  have h := d.wc
  classical
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  obtain ⟨x0, hx0⟩ := enu_ex hM χ hm hst h.clu
  set x : B → ℤ × B := fun i => lif χ st m b.1 (x0 i) with hxd
  have hx : Enu χ st m D x := enu_lif hM χ hst h.clu.1 hx0 _
  have hw : ∀ i, x i ∈ Wn χ m D b.1 := fun i => lif_mem hM χ h.clu.1 _ (hx0.1 i)
  obtain ⟨i, hi, -⟩ := hx.2 b h.mem
  have hwi := (mem_Wn χ).1 (hw i)
  have hib : x i = b := SL_win hM χ hi (by omega) (by omega)
  have hx' := ODDEND.enu_flip hM χ hm hst h hx hib
  have hD' := (TUBE.wc_facts hM χ hm hst h).1
  have hrem : ∀ j, j ≠ i → x j ∈ Rem χ st m D b := fun j hj => ⟨hx.1 j, fun h6 => hj ((hx.2 _ (hx.1 j)).unique (SL_refl χ _) (hib ▸ h6))⟩
  have hinj : ∀ j l, x j = x l → j = l := fun j l e => (hx.2 _ (hx.1 l)).unique (e ▸ SL_refl χ _) (SL_refl χ _)
  have hwn : Wn χ m (Rem χ st m D b) b.1 = (Finset.univ.filter (· ∉ ({i} : Finset B))).image x := by
    ext u
    rw [mem_Wn χ, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨j, hj, -⟩ := hx.2 u h1.1
      have hwj := (mem_Wn χ).1 (hw j)
      have hju : x j = u := SL_win hM χ hj (by omega) (by omega)
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h4 => h1.2 ?_⟩, hju⟩
      rw [Finset.mem_singleton] at h4; subst h4; rw [← hju, hib]; exact SL_refl χ _
    · rintro ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun h4 => (Finset.mem_filter.1 hj).2 (Finset.mem_singleton.2 h4)
      exact ⟨hrem j hji, ((mem_Wn χ).1 (hw j)).2⟩
  have upd : ∀ j, j ≠ i → Function.update x i b' j = x j := fun j hj => Function.update_of_ne hj _ _
  have lo := h.nx.lo
  have hi2 := h.nx.hi
  have K : LK χ st m A A' ∧ ∀ j k, gV χ st m (A : Set Cl) (vt χ st m x y j) (vt χ st m (Function.update x i b') y' k) = flM {i} (fun j _ => c₀ (x j)) j k := by
    refine lk_flip hM χ hm2 hst h.clu hD' hx hx' {i} (fun j _ => c₀ (x j)) b.1 d.fa d.fa' (fun e he => d.fa.el b.1 e he) (fun e he => by rw [d.fa'.el b.1 e he, d.el]) hw (fun j => (mem_Wn χ).2 ⟨hx'.1 j, ?_⟩) (fun j hj => upd j fun h4 => hj (Finset.mem_singleton.2 h4)) (fun j hj => ?_) (fun k hk => ?_) (fun k hk j hj hc => ?_)
    · by_cases hj : j = i
      · subst hj; rw [Function.update_self]; omega
      · rw [upd j hj]; exact ((mem_Wn χ).1 (hw j)).2
    · rw [Finset.mem_singleton] at hj; subst hj; rw [Function.update_self, hib]; exact ⟨rfl, hi2⟩
    · rw [Finset.mem_singleton] at hk; subst hk
      rw [Function.update_self, hib]
      have := h.dr
      rw [hwn, Finset.sum_image fun j _ l _ e => hinj j l e] at this
      rw [← this]; abel
    · rw [Finset.mem_singleton] at hk; subst hk
      rw [Function.update_self]
      have hjk : j ≠ k := fun h4 => hj (Finset.mem_singleton.2 h4)
      exact (h.bt _ ((mem_Wn χ).2 ⟨hrem j hjk, ((mem_Wn χ).1 (hw j)).2⟩) hc).2.le
  obtain ⟨k1, k2⟩ := K
  obtain ⟨w1, w2, w3, w4, w5⟩ := TUBE.wall1 hM χ hm hst H
  have hvi : vt χ st m x y i = v := by rw [d.hv]; unfold vt; rw [hib]
  have hqi : vt χ st m (Function.update x i b') y' i = q := by rw [d.hv']; unfold vt; rw [Function.update_self]
  have hA' : A' = insert q (A.erase v) := by
    ext e
    rw [Finset.mem_insert, Finset.mem_erase]
    have := w5 e
    constructor
    · intro he
      by_cases h : e = q
      · exact Or.inl h
      · obtain ⟨a1, a2⟩ := this.2 ⟨he, h⟩; exact Or.inr ⟨a2, a1⟩
    · rintro (rfl | ⟨a1, a2⟩)
      · exact w2
      · exact (this.1 ⟨a2, a1⟩).1
  refine ⟨k1, w1, w4, hA', ?_, fun e he => ?_⟩
  · have := k2 i i; rw [hvi, hqi] at this; rw [this]; simp [flM]
  · obtain ⟨hev, heA⟩ := Finset.mem_erase.1 he
    obtain ⟨j, hj⟩ := ((lst_vt χ hM hst d.fa hx).2 e).1 heA
    have hji : j ≠ i := fun h4 => hev (by rw [← hj, h4, hvi])
    have h5 := k2 j i
    rw [hj, hqi] at h5
    rw [h5, ← hj]
    have h6 := d.hc (x j) (hrem j hji)
    have h7 : c (vt χ st m x y j) = c₀ (x j) := h6
    rw [h7]; simp [flM, hji, Ne.symm hji]

include hM hst hm2 in
theorem flp_of_next {A A' : Finset Cl} {v q : Cl} {c : Cl → ℝ} (H : WallF χ st m (A : Set Cl) (A' : Set Cl) v q c) : Flp PP false A v q A' c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := wallF_lk hM χ hm2 hst H
  exact flp_next (P := PP) h1 h2 h3 h4 h5 h6

include hM hst hm2 in
theorem flp_of_prev {A A' : Finset Cl} {v q : Cl} {c : Cl → ℝ} (H : WallF χ st m (A' : Set Cl) (A : Set Cl) q v c) : Flp PP true A v q A' c := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := wallF_lk hM χ hm2 hst H
  have hv : v ∉ A'.erase q := fun h => h3 (Finset.mem_of_mem_erase h)
  have e1 : A.erase v = A'.erase q := by rw [h4, Finset.erase_insert hv]
  refine flp_prev (P := PP) h1 (h4 ▸ Finset.mem_insert_self _ _) (fun h => ?_) ?_ h5 fun e he => h6 e (e1 ▸ he)
  · rw [h4, Finset.mem_insert] at h
    rcases h with h | h
    · exact h3 (h ▸ h2)
    · exact Finset.notMem_erase _ _ h
  · rw [e1, Finset.insert_erase h2]

end Conc

end FANVM

end

section

namespace FANVM

open STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open TUBE (WallF Vx)

open LINKM (Star ph FACETS)

open FUSSLINK (em pcs pchi Comps)

attribute [local instance] FUSSLINK.setFin

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

/-- the facet `A'_c` of the fan of `W_c`: the vertices whose image is in `A` -/
noncomputable def lnk (i : B) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ) (g : W) (c : Fin r) (A : Finset Cl) : Finset (Vx (P c)) := by
  classical exact (QQ c).V.filter fun v => ph cs i κ τ g c v ∈ A

include hM hst in
theorem fin_of {A : Set Cl} (h : A ∈ Fcs χ st m) (hm : 1 ≤ m) : ∃ A' : Finset Cl, (A' : Set Cl) = A := by
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h
  exact ⟨(A_fin hM χ hst hA).toFinset, by simp⟩

include hM hst hm2 in
theorem wall_mem {A A' : Set Cl} {v q : Cl} {c : Cl → ℝ} (h : WallF χ st m A A' v q c) : A ∈ Fcs χ st m ∧ A' ∈ Fcs χ st m := by
  obtain ⟨D, D', b, b', c₀, y, y', f, f', d⟩ := TUBE.wd_of hM χ (by omega) hst h
  exact ⟨fct_mem χ hM (by omega) hst d.fa, fct_mem χ hM (by omega) hst d.fa'⟩

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

include hF in
theorem lnk_star {A : Finset Cl} {g : W} {F : ∀ c, Set (Vx (P c))} (h1 : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) (h2 : Star χ st m i κ τ g F = A) (c : Fin r) :
    (lnk χ hm2 hP hs i κ τ g c A : Set (Vx (P c))) = F c := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨F', hF'⟩ := fin_of (hP.irr c) (pchi χ (P c)) (hs c) (h1 c) hm
  have hF1 : F' ∈ (QQ c).F := (mem_Fs (hP.irr c) (pchi χ (P c)) hm (hs c)).2 (hF' ▸ h1 c)
  have k := ((hF g).2.1 F h1).1 c
  ext v
  unfold lnk
  rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe (s := A), ← h2]
  constructor
  · rintro ⟨hv, hv2⟩
    obtain ⟨A1, hA1, hv1⟩ := Finset.mem_biUnion.1 hv
    exact (k v (LINKM.fcs_vtx _ ((mem_Fs (hP.irr c) (pchi χ (P c)) hm (hs c)).1 hA1) hv1)).1 hv2
  · intro hv
    exact ⟨PM.sub_V hF1 (by rw [← Finset.mem_coe, hF']; exact hv), (k v (LINKM.fcs_vtx _ (h1 c) hv)).2 hv⟩

include hF hW hm2 hP hs in
/-- the vertex map is one to one on a facet of the smaller fan -/
theorem ph_inj {g : W} {F : ∀ c, Set (Vx (P c))} (h1 : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) (c : Fin r) {e e' : Vx (P c)} (he : e ∈ F c) (he' : e' ∈ F c) (h : ph cs i κ τ g c e = ph cs i κ τ g c e') : e = e' := by
  classical
  have hm : 1 ≤ m := by omega
  by_contra hne
  obtain ⟨⟨G, ⟨v', q, hw⟩, -⟩, -⟩ := (TUBE.walls (hP.irr c) (pchi χ (P c)) hm (hs c)).2.1 (F c) (h1 c) e' he'
  obtain ⟨w1, w2, w3, w4, w5⟩ := TUBE.wall1 (hP.irr c) (pchi χ (P c)) hm (hs c) hw
  have h1' : ∀ d, Function.update F c G d ∈ Fcs (pchi χ (P d)) (s' d) m := fun d => by
    by_cases hd : d = c
    · subst hd; rw [Function.update_self]; exact (wall_mem (hP.irr d) (pchi χ (P d)) hm2 (hs d) hw).2
    · rw [Function.update_of_ne hd]; exact h1 d
  have k := ((hF g).2.1 _ h1').1 c
  have a1 := (k e (LINKM.fcs_vtx _ (h1 c) he)).2 (by rw [Function.update_self]; exact ((w5 e).1 ⟨he, hne⟩).1)
  have a2 := (k e' (LINKM.fcs_vtx _ (h1 c) he')).1 (h ▸ a1)
  rw [Function.update_self] at a2
  exact w3 a2

include hF hW in
/-- **THE LINK OF `g v_i`** has the property of Part 1 -/
theorem lnk_ok (g : W) (c : Fin r) : Lnk PP (QQ c) (LINKM.vt χ st m i g) (lnk χ hm2 hP hs i κ τ g c) (ph cs i κ τ g c) := by
  classical
  have hm : 1 ≤ m := by omega
  have fcs : ∀ {A : Finset Cl}, A ∈ (PP).F → (A : Set Cl) ∈ Fcs χ st m := fun h => (mem_Fs hM χ hm hst).1 h
  have sur : ∀ {A : Set Cl}, A ∈ Fcs χ st m → LINKM.vt χ st m i g ∈ A → ∃ F, (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) ∧ Star χ st m i κ τ g F = A := fun h1 h2 => (hF g).1.surjOn ⟨h1, h2⟩
  refine ⟨fun A hA hu => ?_, fun A hA hu x hx => ?_, fun A hA hu x hx y hy h => ?_, fun A hA hu a ha hau s => ?_⟩
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    exact (mem_Fs (hP.irr c) (pchi χ (P c)) hm (hs c)).2 (by rw [lnk_star χ hm2 hP hs hF h1 h2 c]; exact h1 c)
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    have hx' : x ∈ F c := by rw [← lnk_star χ hm2 hP hs hF h1 h2 c]; exact hx
    exact ⟨(Finset.mem_filter.1 hx).2, ((hF g).2.1 F h1).2 c x hx'⟩
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    have e := lnk_star χ hm2 hP hs hF h1 h2 c
    exact ph_inj χ hm2 hP hs hF hW h1 c (by rw [← e]; exact hx) (by rw [← e]; exact hy) h
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    have e := lnk_star χ hm2 hP hs hF h1 h2 c
    obtain ⟨⟨A1, ⟨q1, c1, w1⟩, -⟩, ⟨A0, ⟨q0, c0, w0⟩, -⟩⟩ := (TUBE.walls hM χ hm hst).2.1 A (fcs hA) a ha
    cases s with
    | false =>
      obtain ⟨A', rfl⟩ := fin_of hM χ hst (wall_mem hM χ hm2 hst w1).2 hm
      obtain ⟨d, G, v, v', k1, k2, k3, k4, k5⟩ := (hW g F h1).2 A' a q1 c1 (h2 ▸ w1) hau
      have h1' : ∀ d', Function.update F d G d' ∈ Fcs (pchi χ (P d')) (s' d') m := fun d' => by
        by_cases hd : d' = d
        · subst hd; rw [Function.update_self]; exact (wall_mem (hP.irr d') (pchi χ (P d')) hm2 (hs d') k1).2
        · rw [Function.update_of_ne hd]; exact h1 d'
      have e' := lnk_star χ hm2 hP hs hF h1' k2.symm c
      refine ⟨q1, A', c1, flp_of_next hM χ hm2 hst w1, ?_⟩
      by_cases hd : c = d
      · subst hd
        rw [Function.update_self] at e'
        left
        refine ⟨v, v', ?_, k3.symm, k4.symm, ?_⟩
        · rw [← Finset.mem_coe, e]; exact (TUBE.wall1 (hP.irr c) (pchi χ (P c)) hm (hs c) k1).1
        · exact flp_of_next (hP.irr c) (pchi χ (P c)) hm2 (hs c) (by rw [e, e']; exact k1)
      · rw [Function.update_of_ne hd] at e'
        right
        refine ⟨Finset.coe_injective (e'.trans e.symm), fun x hx => ⟨fun h => ?_, k5 c hd x (by rw [← e]; exact hx)⟩⟩
        have hx' : x ∈ lnk χ hm2 hP hs i κ τ g c A' := by rw [← Finset.mem_coe, e', ← e]; exact hx
        exact (TUBE.wall1 hM χ hm hst w1).2.2.1 (h ▸ (Finset.mem_filter.1 hx').2)
    | true =>
      obtain ⟨A', rfl⟩ := fin_of hM χ hst (wall_mem hM χ hm2 hst w0).1 hm
      have W1 := TUBE.wall1 hM χ hm hst w0
      have hu' := (W1.2.2.2.2 (LINKM.vt χ st m i g)).2 ⟨hu, fun h => hau h.symm⟩
      obtain ⟨F0, h01, h02⟩ := sur (wall_mem hM χ hm2 hst w0).1 hu'.1
      obtain ⟨d, G, v, v', k1, k2, k3, k4, k5⟩ := (hW g F0 h01).2 A q0 a c0 (h02 ▸ w0) (fun h => hu'.2 h.symm)
      have h1' : ∀ d', Function.update F0 d G d' ∈ Fcs (pchi χ (P d')) (s' d') m := fun d' => by
        by_cases hd : d' = d
        · subst hd; rw [Function.update_self]; exact (wall_mem (hP.irr d') (pchi χ (P d')) hm2 (hs d') k1).2
        · rw [Function.update_of_ne hd]; exact h01 d'
      have e' := lnk_star χ hm2 hP hs hF h01 h02 c
      have e2 := lnk_star χ hm2 hP hs hF h1' k2.symm c
      refine ⟨q0, A', c0, flp_of_prev hM χ hm2 hst w0, ?_⟩
      by_cases hd : c = d
      · subst hd
        rw [Function.update_self] at e2
        left
        refine ⟨v', v, ?_, k4.symm, k3.symm, ?_⟩
        · rw [← Finset.mem_coe, e2]; exact (TUBE.wall1 (hP.irr c) (pchi χ (P c)) hm (hs c) k1).2.1
        · exact flp_of_prev (hP.irr c) (pchi χ (P c)) hm2 (hs c) (by rw [e2, e']; exact k1)
      · rw [Function.update_of_ne hd] at e2
        right
        refine ⟨Finset.coe_injective (e'.trans e2.symm), fun x hx => ⟨fun h => ?_, k5 c hd x (by rw [← e2]; exact hx)⟩⟩
        have hx' : x ∈ lnk χ hm2 hP hs i κ τ g c A' := by rw [← Finset.mem_coe, e', ← e2]; exact hx
        exact W1.2.2.2.1 (h ▸ (Finset.mem_filter.1 hx').2)

end Conc

end FANVM

end

section

namespace FANVM

open FLATCHARTS Topology Filter

section Abs

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

/-- a point along a ray of the first copy -/
theorem ray1 {A B : Finset X} {z : E} (h : P.At z A B) {a : X} (ha : a ∈ A) {t : ℝ} (ht : 0 ≤ t) :
    P.At (z + t • P.r1 a) A B ∧ (∀ v, P.psi (z + t • P.r1 a) v = P.psi z v + if v = a then t else 0) ∧ ∀ C v, P.im C (z + t • P.r1 a) v = P.im C z v := by
  classical
  let q : X → ℝ := fun v => P.psi z v + if v = a then t else 0
  have hq : ∀ v, 0 ≤ q v := fun v => add_nonneg (P.psi0 z v) (by split_ifs; exacts [ht, le_rfl])
  have hq0 : ∀ v, v ∉ A → q v = 0 := fun v hv => by simp only [q]; rw [h.2.1 v hv, ite_eq_right (fun e : v = a => hv (by rw [e]; exact ha)), add_zero]
  have e : z + t • P.r1 a = ∑ v ∈ A, q v • P.r1 v + ∑ v ∈ B, P.phi z v • P.r2 v := by
    conv_lhs => rw [h.eq]
    simp only [q, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', ha, ite_true]
    abel
  obtain ⟨h1, h2⟩ := P.uni h.1 q (P.phi z) hq (P.phi0 z) hq0 h.2.2 _ e
  have hA : P.At (z + t • P.r1 a) A B := ⟨h.1, fun v hv => by rw [h1]; exact hq0 v hv, fun v hv => by rw [h2]; exact h.2.2 v hv⟩
  exact ⟨hA, fun v => by rw [h1], fun C v => by rw [PM.im_eq hA, PM.im_eq h, h2]⟩

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

/-- the coordinate at `u` of the full flat chart is the coordinate at `u` of each facet, up to a REAL combination of the other coordinates -/
theorem qf_u {z₀ : E} (hO : P.Off z₀) {As Bs A B : Finset X} (hs : P.At z₀ As Bs) (h : P.At z₀ A B) {u : X} (hu : u ∈ As) (huA : u ∈ A) :
    ∃ T : X → ℝ, ∀ z B', P.At z₀ A B' → P.At z A B' → P.QF As Bs z ⟨u, hu⟩ = P.QA A z u + ∑ a ∈ A.erase u, (T a : ℂ) * P.QA A z a := by
  classical
  let T : X → ℝ := fun a => ∑ b' ∈ Bs, P.g As u b' * P.h Bs b' a
  have k : ∀ z B', P.At z₀ A B' → P.At z A B' → P.QF As Bs z ⟨u, hu⟩ = ∑ a ∈ A, (T a : ℂ) * P.QA A z a := fun z B' h1 h2 => by
    rw [PM.glue hO hs h1 h2]
    show ∑ a : A, (T a : ℂ) * P.QA A z a = _
    rw [← Finset.sum_coe_sort A fun a => (T a : ℂ) * P.QA A z a]
  have hAB := PM.all_lk hO h hs
  have hu1 : T u = 1 := by
    obtain ⟨s1, s2, s3⟩ := ray1 hs hu zero_le_one
    obtain ⟨r1, r2, r3⟩ := ray1 hAB huA zero_le_one
    have e0 : P.psi z₀ u = ∑ a ∈ A, T a * P.psi z₀ a := by
      rw [PM.psi_re hs hu]; simp only [T, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [PM.re_eq hAB, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e1 : P.psi (z₀ + (1:ℝ) • P.r1 u) u = ∑ a ∈ A, T a * P.psi (z₀ + (1:ℝ) • P.r1 u) a := by
      rw [PM.psi_re s1 hu]; simp only [T, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [PM.re_eq r1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [s2, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', huA, ite_true] at e1
    linarith
  refine ⟨T, fun z B' h1 h2 => ?_⟩
  rw [k z B' h1 h2, ← Finset.add_sum_erase A _ huA, hu1, Complex.ofReal_one, one_mul]

end Abs

end FANVM

end

section

namespace FANVM

open STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open CLMAXI (rv_emb ev_iff)

open TUBE (WallF Vx)

open LINKM (Star ph FACETS)

open FUSSLINK (em pcs pchi Comps)

open ORTHM (IsFramem)

open HREALM (IsRealFormm)

open SOLM (IsSolm)

open COVERM (TV TV_ap)

open ODDEND (real_sum)

attribute [local instance] FUSSLINK.setFin

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

include hM hst hm2 in
/-- the flat coordinates of `e` at a facet, in the model: both directions -/
theorem co_iff {A : Finset Cl} {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B} (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x) (e : VC cs) (w : B → ℂ) :
    FlatCo cs χ st m C y (A : Set Cl) x e w ↔ (∃ A', (PP).At ((toVC cs).symm e) A A') ∧ ∀ i, w i = (PP).QA A ((toVC cs).symm e) (vt χ st m x y i) := by
  constructor
  · intro h
    obtain ⟨A', h1, h2⟩ := HOLREGM.flat_qt hM χ hm2 hst hA hx h
    exact ⟨⟨A', h1⟩, fun i => by rw [h2, QU_eq hM χ hm2 hst]; rfl⟩
  · rintro ⟨⟨A', h1⟩, h2⟩
    have h3 : (toVC cs).symm e ∈ Stc χ st m A := by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h1⟩
    have h4 := flatCo χ hM hm2 hst hA hx h3
    rw [LinearEquiv.apply_symm_apply] at h4
    convert h4 using 1
    funext i; rw [h2, QU_eq hM χ hm2 hst]; rfl

include hM hst hm2 in
/-- **THE CLAUSE `flat` AT ONE POINT AND ONE FACET FOLLOWS FROM THE COORDINATES ONE BY ONE**: if near `e` each flat coordinate is an element of the real form at the image, then the coordinates together are a frame -/
theorem flat_of_coord (hR : IsRealFormm cs χ m R) {Θ : VC cs → VC cs} {e : VC cs} (hc : ContinuousAt Θ e) (h : Θ e ∈ Reg cs) {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set Cl} {x : B → ℤ × B}
    (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) (hw : ∃ w, FlatCo cs χ st m C y A x e w)
    (H : ∀ i, ∃ φ ∈ R ⟨Θ e, h⟩, ∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x e' w → w i = φ (vc cs (Θ e'))) :
    ∃ g, IsFramem cs χ m g ⟨Θ e, h⟩ ∧ (∀ i, (fun z => g z i) ∈ R ⟨Θ e, h⟩) ∧ ∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x e' w → w = g (vc cs (Θ e')) := by
  classical
  obtain ⟨A, rfl⟩ : ∃ A' : Finset Cl, (A' : Set Cl) = A := ⟨(A_fin hM χ hst hA).toFinset, by simp⟩
  choose φ hφ H using H
  refine ⟨fun z i => φ i z, FLOW1M.frame_of_indep hR hφ fun c hc0 => ?_, hφ, ?_⟩
  · funext k
    obtain ⟨w, hw⟩ := hw
    obtain ⟨⟨A', hat⟩, hwi⟩ := (co_iff hM χ hm2 hst hA hx e w).1 hw
    have hl := lst_vt χ hM hst hA hx
    set z₀ := (toVC cs).symm e with hz₀
    have hv : ∀ᶠ e' in 𝓝 e, ∑ i, (c i : ℂ) * φ i (vc cs (Θ e')) = 0 := (STARM.vcC.continuousAt.comp hc).eventually hc0
    have hall : ∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y (A : Set Cl) x e' w → ∑ i, (c i : ℂ) * w i = 0 := by
      filter_upwards [hv, eventually_all.2 H] with e' h1 h2 w hw
      rw [← h1]; exact Finset.sum_congr rfl fun i _ => by rw [h2 i w hw]
    have hray : Tendsto (fun t : ℝ => toVC cs (z₀ + t • (PP).r1 (vt χ st m x y k))) (𝓝[>] 0) (𝓝 e) := by
      have h1 : Continuous fun t : ℝ => TV cs (z₀ + t • (PP).r1 (vt χ st m x y k)) := (TV cs).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have h3 : TV cs (z₀ + (0:ℝ) • (PP).r1 (vt χ st m x y k)) = e := by rw [zero_smul, add_zero, TV_ap, hz₀, LinearEquiv.apply_symm_apply]
      rw [h3] at h2; exact h2
    obtain ⟨t, h1, ht⟩ := ((hray.eventually hall).and self_mem_nhdsWithin).exists
    have ht : 0 < t := ht
    obtain ⟨r1, r2, r3⟩ := ray1 hat (hl.mem k) ht.le
    have h2 := h1 _ ((co_iff hM χ hm2 hst hA hx _ fun i => (PP).QA A (z₀ + t • (PP).r1 (vt χ st m x y k)) (vt χ st m x y i)).2 ⟨⟨A', by rw [LinearEquiv.symm_apply_apply]; exact r1⟩, fun i => by rw [LinearEquiv.symm_apply_apply]⟩)
    have h3 := hall.self_of_nhds w hw
    have h4 : ∀ i, (PP).QA A (z₀ + t • (PP).r1 (vt χ st m x y k)) (vt χ st m x y i) = w i + if i = k then (t : ℂ) else 0 := fun i => by
      rw [hwi i]; unfold PM.QA; rw [r2, r3]
      by_cases hik : i = k
      · subst hik; simp; ring
      · rw [ite_eq_right fun h => hik (hl.1 h), ite_eq_right hik]; simp
    simp only [h4, mul_add, Finset.sum_add_distrib, h3, zero_add, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    have h5 : ((c k * t : ℝ) : ℂ) = 0 := by push_cast; exact h2
    exact (mul_eq_zero.1 (Complex.ofReal_eq_zero.1 h5)).resolve_right ht.ne'
  · filter_upwards [eventually_all.2 H] with e' h2 w hw
    funext i; exact h2 i w hw

end Conc

end FANVM

end

section

namespace FANVM

open STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open TUBE (WallF Vx)

open LINKM (Star ph FACETS)

open FUSSLINK (em pcs pchi Comps)

open ORTHM (IsFramem)

open HREALM (IsRealFormm)

open SOLM (IsSolm)

open COVERM (TV TV_ap)

open ODDEND (real_sum)

attribute [local instance] FUSSLINK.setFin

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

/-- **THE POINT MAP** `p_c : {ψ_u > 0} → V'_c` of Lemma FANV -/
noncomputable def pz (g : W) (c : Fin r) : (B →₀ ℝ) × (B →₀ ℝ) → (P c →₀ ℝ) × (P c →₀ ℝ) :=
  Classical.choose (fanv (lnk_ok hM χ hm2 hst hP hs hF hW g c) (crd_all hM χ hm2 hst).1 (crd_all hM χ hm2 hst).2.1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1)

theorem pz_cont (g : W) (c : Fin r) : ContinuousOn (pz hM χ hm2 hst hP hs hF hW g c) {z | 0 < psiV χ st m z (LINKM.vt χ st m i g)} :=
  (Classical.choose_spec (fanv (lnk_ok hM χ hm2 hst hP hs hF hW g c) (crd_all hM χ hm2 hst).1 (crd_all hM χ hm2 hst).2.1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1)).1

theorem pz_at (g : W) (c : Fin r) {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (LINKM.vt χ st m i g)) {A A' : Finset Cl} (h : (PP).At z A A') :
    LINKM.vt χ st m i g ∈ A ∧ (∃ B', (QQ c).At (pz hM χ hm2 hst hP hs hF hW g c z) (lnk χ hm2 hP hs i κ τ g c A) B') ∧
      ∀ x ∈ lnk χ hm2 hP hs i κ τ g c A, (QQ c).QA (lnk χ hm2 hP hs i κ τ g c A) (pz hM χ hm2 hst hP hs hF hW g c z) x = (PP).QA A z (ph cs i κ τ g c x) := by
  obtain ⟨h1, ⟨h2, h3⟩, -⟩ := (Classical.choose_spec (fanv (lnk_ok hM χ hm2 hst hP hs hF hW g c) (crd_all hM χ hm2 hst).1 (crd_all hM χ hm2 hst).2.1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1)).2 z hz A A' h
  refine ⟨h1, h2, fun x hx => ?_⟩
  obtain ⟨a1, a2⟩ := h3 x hx
  unfold PM.QA; rw [← a1, ← a2]; rfl

include hM hst hF in
/-- each vertex of a facet `A ∋ u`, not `u`, comes from one of the components -/
theorem lnk_sur {g : W} {A : Finset Cl} (hA : A ∈ (PP).F) (hu : LINKM.vt χ st m i g ∈ A) {a : Cl} (ha : a ∈ A) (hau : a ≠ LINKM.vt χ st m i g) : ∃ c, ∃ x ∈ lnk χ hm2 hP hs i κ τ g c A, ph cs i κ τ g c x = a := by
  obtain ⟨F, h1, h2⟩ := (hF g).1.surjOn ⟨(mem_Fs hM χ (by omega) hst).1 hA, hu⟩
  have ha' : a ∈ Star χ st m i κ τ g F := by rw [h2]; exact ha
  rcases ha' with e | ⟨c, x, hx, e⟩
  · exact absurd e hau
  · exact ⟨c, x, by rw [← Finset.mem_coe, lnk_star χ hm2 hP hs hF h1 h2 c]; exact hx, e.symm⟩

end Conc

end FANVM

end

section

namespace FANVM

open FLATCHARTS Topology Filter

section Abs

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

/-- the column of `H` that belongs to the matrix of a flip -/
theorem hcol {A A' : Finset X} {a q : X} {c : X → ℝ} (h : P.lk A A') (ha : a ∈ A) (hq : q ∉ A) (e : A' = insert q (A.erase a)) (g1 : P.g A a q = -1) (g2 : ∀ e ∈ A.erase a, P.g A e q = c e) :
    P.h A' q a = -1 ∧ ∀ x ∈ A.erase a, P.h A' x a = c x := by
  obtain ⟨hA, hA'⟩ := P.lkF h
  have hqq : q ∉ A.erase a := fun h => hq (Finset.mem_of_mem_erase h)
  have col : ∀ x ∈ A, P.g A x q * P.h A' q a + (if x = a then 0 else P.h A' x a) = if x = a then 1 else 0 := fun x hx => by
    have k := P.GH h x hx a ha
    rw [e, Finset.sum_insert hqq, ← e] at k
    rw [← k]; congr 1
    rw [Finset.sum_congr rfl fun b hb => by rw [P.gs hA x hx b (Finset.mem_of_mem_erase hb), ite_mul, one_mul, zero_mul]]
    rw [Finset.sum_ite_eq]
    by_cases hxa : x = a
    · subst hxa; simp
    · rw [ite_eq_right hxa, ite_eq_left (Finset.mem_erase.2 ⟨hxa, hx⟩)]
  have k1 : P.h A' q a = -1 := by have := col a ha; rw [g1] at this; simp at this; linarith
  refine ⟨k1, fun x hx => ?_⟩
  have := col x (Finset.mem_of_mem_erase hx)
  rw [g2 x hx, k1, ite_eq_right (Finset.ne_of_mem_erase hx), ite_eq_right (Finset.ne_of_mem_erase hx)] at this; linarith

variable {X' E' : Type} [LinearOrder X'] [AddCommGroup E'] [Module ℝ E'] {P' : PM X' E'}

/-- the pair `(A, B)` and its image have the same matrices, and the entries between the component and the other vertices are `0` -/
structure Mt (P : PM X E) (P' : PM X' E') (φ : Finset X → Finset X') (κ : X' → X) (A B : Finset X) : Prop where
  lk : P'.lk (φ A) (φ B)
  g : ∀ x ∈ φ A, ∀ y ∈ φ B, P'.g (φ A) x y = P.g A (κ x) (κ y)
  h : ∀ y ∈ φ B, ∀ x ∈ φ A, P'.h (φ B) y x = P.h B (κ y) (κ x)
  g0 : ∀ x ∈ φ A, ∀ b ∈ B, (∀ y ∈ φ B, κ y ≠ b) → P.g A (κ x) b = 0
  h0 : ∀ y ∈ φ B, ∀ a ∈ A, (∀ x ∈ φ A, κ x ≠ a) → P.h B (κ y) a = 0

theorem Mt.dual {φ : Finset X → Finset X'} {κ : X' → X} {A B : Finset X} (h : Mt P P' φ κ A B) : Mt P.dual P'.dual φ κ B A := ⟨h.lk, h.h, h.g, h.h0, h.g0⟩

/-- one flip in the first member -/
theorem mt_step {u : X} {φ : Finset X → Finset X'} {κ : X' → X} (L : Lnk P P' u φ κ) {A B A₂ : Finset X} (hl : P.lk A B) (hl2 : P.lk A₂ B) (hu : u ∈ A) (huB : u ∈ B) (hu2 : u ∈ A₂) (M : Mt P P' φ κ A B)
    (hB : ∀ y ∈ φ B, κ y ∈ B) {a : X} (ha : a ∈ A) (hne : A₂ ≠ A) (hs : A.erase a ⊆ A₂) : Mt P P' φ κ A₂ B := by
  classical
  have hAF := (P.lkF hl).1
  have hau : a ≠ u := fun e => by
    have : A ⊆ A₂ := fun x hx => by
      by_cases h : x = a
      · rw [h, e]; exact hu2
      · exact hs (Finset.mem_erase.2 ⟨h, hx⟩)
    exact hne (Finset.eq_of_subset_of_card_le this (by rw [P.cd (P.lkF hl2).1, P.cd hAF])).symm
  obtain ⟨s, hr⟩ := PM.rgs hl ha
  obtain ⟨q, A', c, f, H⟩ := L.flp A hAF hu a ha hau s
  obtain rfl : A₂ = A' := by
    obtain ⟨q', c', H'⟩ := P.flA hAF a ha s
    obtain ⟨-, -, -, u'⟩ := H' B hl hr
    have hA' : A' ≠ A := fun e => f.qn (e ▸ f.eq ▸ Finset.mem_insert_self _ _)
    rw [u' A₂ hl2 hne hs, u' A' (f.hc B hl hr).1 hA' (f.eq ▸ Finset.subset_insert _ _)]
  obtain ⟨-, h1⟩ := f.hc B hl hr
  have g1 := PM.g_flip hl ha f.qn (f.eq ▸ hl2) h1
  rw [← f.eq] at g1
  have hk := L.mem A hAF hu
  rcases H with ⟨a', q', ha', rfl, rfl, f'⟩ | ⟨e, H⟩
  · have ne : ∀ x ∈ (φ A).erase a', κ x ∈ A.erase (κ a') := fun x hx => Finset.mem_erase.2 ⟨fun e => Finset.ne_of_mem_erase hx (L.inj A hAF hu x (Finset.mem_of_mem_erase hx) a' ha' e), (hk x (Finset.mem_of_mem_erase hx)).1⟩
    obtain ⟨l1, h1'⟩ := f'.hc (φ B) M.lk fun y hy => by rw [M.g a' ha' y hy]; exact hr _ (hB y hy)
    have g1' := PM.g_flip M.lk ha' f'.qn (f'.eq ▸ l1) h1'
    rw [← f'.eq] at g1'
    have mem2 : ∀ x ∈ φ A₂, x = q' ∨ x ∈ (φ A).erase a' := fun x hx => by rw [f'.eq] at hx; exact Finset.mem_insert.1 hx
    refine ⟨l1, fun x hx y hy => ?_, fun y hy x hx => ?_, fun x hx b hb hby => ?_, fun y hy e he hex => ?_⟩
    · rcases mem2 x hx with rfl | hx
      · rw [(g1' y hy).1, (g1 _ (hB y hy)).1, M.g a' ha' y hy]
      · rw [(g1' y hy).2 x hx, (g1 _ (hB y hy)).2 _ (ne x hx), M.g a' ha' y hy, M.g x (Finset.mem_of_mem_erase hx) y hy]
    · rcases mem2 x hx with rfl | hx
      · rw [h1' y hy, h1 _ (hB y hy), M.h y hy a' ha']
        congr 1
        have e1 : ∑ e ∈ (φ A).erase a', c (κ e) * P'.h (φ B) y e = ∑ e ∈ ((φ A).erase a').image κ, c e * P.h B (κ y) e := by
          rw [Finset.sum_image fun p hp p' hp' e => L.inj A hAF hu p (Finset.mem_of_mem_erase hp) p' (Finset.mem_of_mem_erase hp') e]
          exact Finset.sum_congr rfl fun p hp => by rw [M.h y hy p (Finset.mem_of_mem_erase hp)]
        · refine e1.trans (Finset.sum_subset (fun e he => ?_) fun e he hn => ?_)
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he; exact ne p hp
          · rw [M.h0 y hy e (Finset.mem_of_mem_erase he) fun p hp hpe => hn (Finset.mem_image.2 ⟨p, Finset.mem_erase.2 ⟨fun h => Finset.ne_of_mem_erase he (by rw [← hpe, h]), hp⟩, hpe⟩), mul_zero]
      · exact M.h y hy x (Finset.mem_of_mem_erase hx)
    · rcases mem2 x hx with rfl | hx
      · rw [(g1 b hb).1, M.g0 a' ha' b hb hby, neg_zero]
      · rw [(g1 b hb).2 _ (ne x hx), M.g0 a' ha' b hb hby, M.g0 x (Finset.mem_of_mem_erase hx) b hb hby, mul_zero, add_zero]
    · have he2 := he
      rw [f.eq, Finset.mem_insert] at he2
      rcases he2 with rfl | he2
      · exact absurd rfl (hex q' (by rw [f'.eq]; exact Finset.mem_insert_self _ _))
      · refine M.h0 y hy e (Finset.mem_of_mem_erase he2) fun x hx hxe => ?_
        refine hex x ?_ hxe
        rw [f'.eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => Finset.ne_of_mem_erase he2 (by rw [← hxe, h]), hx⟩)
  · have ne : ∀ x ∈ φ A, κ x ∈ A.erase a := fun x hx => Finset.mem_erase.2 ⟨(H x hx).1, (hk x hx).1⟩
    refine ⟨e ▸ M.lk, ?_, ?_, ?_, ?_⟩
    · rw [e]; intro x hx y hy; rw [(g1 _ (hB y hy)).2 _ (ne x hx), (H x hx).2, zero_mul, add_zero]; exact M.g x hx y hy
    · rw [e]; intro y hy x hx; exact M.h y hy x hx
    · rw [e]; intro x hx b hb hby; rw [(g1 b hb).2 _ (ne x hx), (H x hx).2, zero_mul, add_zero]; exact M.g0 x hx b hb hby
    · rw [e]; intro y hy e' he' hex
      have he2 := he'
      rw [f.eq, Finset.mem_insert] at he2
      rcases he2 with rfl | he2
      · rw [h1 _ (hB y hy), M.h0 y hy a ha fun x hx => (H x hx).1, neg_zero, zero_add]
        refine Finset.sum_eq_zero fun p hp => ?_
        by_cases hpx : ∃ x ∈ φ A, κ x = p
        · obtain ⟨x, hx, rfl⟩ := hpx; rw [(H x hx).2, zero_mul]
        · rw [M.h0 y hy p (Finset.mem_of_mem_erase hp) fun x hx h => hpx ⟨x, hx, h⟩, mul_zero]
      · exact M.h0 y hy e' (Finset.mem_of_mem_erase he2) hex

/-- **LINKED PAIRS THAT CONTAIN `u` GO TO LINKED PAIRS**, with the same matrices -/
theorem mt_all {u : X} {φ : Finset X → Finset X'} {κ : X' → X} (L : Lnk P P' u φ κ) (L' : Lnk P.dual P'.dual u φ κ) {A B : Finset X} (h : P.lk A B) (hu : u ∈ A) (huB : u ∈ B) : Mt P P' φ κ A B := by
  classical
  have hA := (P.lkF h).1
  have key : ∀ {A₀ B₀}, P.lk A₀ B₀ → u ∈ A₀ → u ∈ B₀ → ∃ z, P.At z A₀ B₀ ∧ 0 < P.psi z u ∧ 0 < P.phi z u ∧ ∀ v, v ≠ u → P.psi z v = 0 ∧ P.phi z v = 0 := fun {A₀ B₀} h0 h1 h2 => by
    have e : P.r1 u + P.r2 u = ∑ a ∈ A₀, (if a = u then (1:ℝ) else 0) • P.r1 a + ∑ b ∈ B₀, (if b = u then (1:ℝ) else 0) • P.r2 b := by simp [h1, h2]
    obtain ⟨k1, k2⟩ := P.uni h0 (fun a => if a = u then (1:ℝ) else 0) (fun a => if a = u then (1:ℝ) else 0) (fun i => by split_ifs <;> norm_num) (fun i => by split_ifs <;> norm_num)
      (fun i hi => ite_eq_right fun e : i = u => hi (e ▸ h1)) (fun i hi => ite_eq_right fun e : i = u => hi (e ▸ h2)) _ e
    exact ⟨_, ⟨h0, fun i hi => by rw [k1]; exact ite_eq_right fun e : i = u => hi (e ▸ h1), fun i hi => by rw [k2]; exact ite_eq_right fun e : i = u => hi (e ▸ h2)⟩, by rw [k1]; simp, by rw [k2]; simp, fun v hv => by rw [k1, k2]; simp [hv]⟩
  obtain ⟨z, hz, p1, p2, p3⟩ := key h hu huB
  have hzz : P.At z A A := ⟨P.self hA, hz.2.1, fun i hi => (p3 i fun e => hi (e ▸ hu)).2⟩
  have start : Mt P P' φ κ A A := by
    have hF := L.fac A hA hu
    refine ⟨P'.self hF, fun x hx y hy => ?_, fun x hx y hy => ?_, fun x hx b hb hby => ?_, fun x hx b hb hby => ?_⟩
    · rw [P'.gs hF x hx y hy, P.gs hA _ (L.mem A hA hu x hx).1 _ (L.mem A hA hu y hy).1]
      by_cases e : x = y
      · simp [e]
      · rw [ite_eq_right e, ite_eq_right fun h => e (L.inj A hA hu x hx y hy h)]
    · rw [P'.hs hF x hx y hy, P.hs hA _ (L.mem A hA hu x hx).1 _ (L.mem A hA hu y hy).1]
      by_cases e : x = y
      · simp [e]
      · rw [ite_eq_right e, ite_eq_right fun h => e (L.inj A hA hu x hx y hy h)]
    · rw [P.gs hA _ (L.mem A hA hu x hx).1 b hb, ite_eq_right (hby x hx)]
    · rw [P.hs hA _ (L.mem A hA hu x hx).1 b hb, ite_eq_right (hby x hx)]
  have ch := P.gal z hzz.1 hzz.2.1 hzz.2.2 hz.1 hz.2.1 hz.2.2
  suffices ∀ Q : Finset X × Finset X, Relation.ReflTransGen _ (A, A) Q → Mt P P' φ κ Q.1 Q.2 from this _ ch
  intro Q hQ
  induction hQ with
  | refl => exact start
  | @tail Q Q' _ st ih =>
    obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hc⟩ := st
    have m1 : u ∈ Q.1 := by by_contra hn; exact p1.ne' (a2 u hn)
    have m2 : u ∈ Q.2 := by by_contra hn; exact p2.ne' (a3 u hn)
    have m1' : u ∈ Q'.1 := by by_contra hn; exact p1.ne' (b2 u hn)
    have m2' : u ∈ Q'.2 := by by_contra hn; exact p2.ne' (b3 u hn)
    rcases hc with ⟨e, hc⟩ | ⟨e, hc⟩
    ·
      have st : P.dual.St1 z Q.2 Q'.2 := PM.step_of (P := P.dual) (B := Q.1) ((PM.At_dual P).2 ⟨a1, a2, a3⟩) ((PM.At_dual P).2 (by rw [e]; exact ⟨b1, b2, b3⟩)) hc
      obtain ⟨-, a, -, -, ha, -, hne, hs⟩ := st
      have b1' : P.lk Q.1 Q'.2 := e ▸ b1
      have := mt_step (P := P.dual) (P' := P'.dual) L' (A := Q.2) (B := Q.1) (A₂ := Q'.2) a1 b1' m2 m1 m2' ih.dual (fun y hy => (L.mem Q.1 (P.lkF a1).1 m1 y hy).1) ha hne hs
      rw [← e]; exact this.dual
    · have st : P.St1 z Q.1 Q'.1 := PM.step_of (B := Q.2) ⟨a1, a2, a3⟩ (by rw [e]; exact ⟨b1, b2, b3⟩) hc
      obtain ⟨-, a, -, -, ha, -, hne, hs⟩ := st
      have b1' : P.lk Q'.1 Q.2 := e ▸ b1
      have := mt_step L a1 b1' m1 m2 m1' ih (fun y hy => (L'.mem Q.2 (P.lkF a1).2 m2 y hy).1) ha hne hs
      rw [← e]; exact this

end Abs

end FANVM

end

section

namespace FANVM

open STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open TUBE (WallF Vx)

open LINKM (Star ph FACETS)

open FUSSLINK (em pcs pchi Comps)

attribute [local instance] FUSSLINK.setFin

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

include hM hst hm2 in
theorem flpd_of_next {A A' : Finset Cl} {v q : Cl} {c : Cl → ℝ} (H : WallF χ st m (A : Set Cl) (A' : Set Cl) v q c) : Flp (PP).dual true A v q A' c := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := wallF_lk hM χ hm2 hst H
  obtain ⟨k1, k2⟩ := hcol (P := PP) h1 h2 h3 h4 h5 h6
  exact flp_prev (P := (PP).dual) h1 h2 h3 h4 k1 k2

include hM hst hm2 in
theorem flpd_of_prev {A A' : Finset Cl} {v q : Cl} {c : Cl → ℝ} (H : WallF χ st m (A' : Set Cl) (A : Set Cl) q v c) : Flp (PP).dual false A v q A' c := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := wallF_lk hM χ hm2 hst H
  obtain ⟨k1, k2⟩ := hcol (P := PP) h1 h2 h3 h4 h5 h6
  have hv : v ∉ A'.erase q := fun h => h3 (Finset.mem_of_mem_erase h)
  have e1 : A.erase v = A'.erase q := by rw [h4, Finset.erase_insert hv]
  refine flp_next (P := (PP).dual) h1 (h4 ▸ Finset.mem_insert_self _ _) (fun h => ?_) ?_ k1 fun e he => k2 e (e1 ▸ he)
  · rw [h4, Finset.mem_insert] at h
    rcases h with h | h
    · exact h3 (h ▸ h2)
    · exact Finset.notMem_erase _ _ h
  · rw [e1, Finset.insert_erase h2]

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

include hF hW in
/-- the same for the second copy of the vertices -/
theorem lnk_ok_dual (g : W) (c : Fin r) : Lnk (PP).dual (QQ c).dual (LINKM.vt χ st m i g) (lnk χ hm2 hP hs i κ τ g c) (ph cs i κ τ g c) := by
  classical
  have hm : 1 ≤ m := by omega
  have fcs : ∀ {A : Finset Cl}, A ∈ (PP).F → (A : Set Cl) ∈ Fcs χ st m := fun h => (mem_Fs hM χ hm hst).1 h
  have sur : ∀ {A : Set Cl}, A ∈ Fcs χ st m → LINKM.vt χ st m i g ∈ A → ∃ F, (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) ∧ Star χ st m i κ τ g F = A := fun h1 h2 => (hF g).1.surjOn ⟨h1, h2⟩
  refine ⟨fun A hA hu => ?_, fun A hA hu x hx => ?_, fun A hA hu x hx y hy h => ?_, fun A hA hu a ha hau s => ?_⟩
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    exact (mem_Fs (hP.irr c) (pchi χ (P c)) hm (hs c)).2 (by rw [lnk_star χ hm2 hP hs hF h1 h2 c]; exact h1 c)
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    have hx' : x ∈ F c := by rw [← lnk_star χ hm2 hP hs hF h1 h2 c]; exact hx
    exact ⟨(Finset.mem_filter.1 hx).2, ((hF g).2.1 F h1).2 c x hx'⟩
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    have e := lnk_star χ hm2 hP hs hF h1 h2 c
    exact ph_inj χ hm2 hP hs hF hW h1 c (by rw [← e]; exact hx) (by rw [← e]; exact hy) h
  · obtain ⟨F, h1, h2⟩ := sur (fcs hA) hu
    have e := lnk_star χ hm2 hP hs hF h1 h2 c
    obtain ⟨⟨A1, ⟨q1, c1, w1⟩, -⟩, ⟨A0, ⟨q0, c0, w0⟩, -⟩⟩ := (TUBE.walls hM χ hm hst).2.1 A (fcs hA) a ha
    cases s with
    | true =>
      obtain ⟨A', rfl⟩ := fin_of hM χ hst (wall_mem hM χ hm2 hst w1).2 hm
      obtain ⟨d, G, v, v', k1, k2, k3, k4, k5⟩ := (hW g F h1).2 A' a q1 c1 (h2 ▸ w1) hau
      have h1' : ∀ d', Function.update F d G d' ∈ Fcs (pchi χ (P d')) (s' d') m := fun d' => by
        by_cases hd : d' = d
        · subst hd; rw [Function.update_self]; exact (wall_mem (hP.irr d') (pchi χ (P d')) hm2 (hs d') k1).2
        · rw [Function.update_of_ne hd]; exact h1 d'
      have e' := lnk_star χ hm2 hP hs hF h1' k2.symm c
      refine ⟨q1, A', c1, flpd_of_next hM χ hm2 hst w1, ?_⟩
      by_cases hd : c = d
      · subst hd
        rw [Function.update_self] at e'
        left
        refine ⟨v, v', ?_, k3.symm, k4.symm, ?_⟩
        · rw [← Finset.mem_coe, e]; exact (TUBE.wall1 (hP.irr c) (pchi χ (P c)) hm (hs c) k1).1
        · exact flpd_of_next (hP.irr c) (pchi χ (P c)) hm2 (hs c) (by rw [e, e']; exact k1)
      · rw [Function.update_of_ne hd] at e'
        right
        refine ⟨Finset.coe_injective (e'.trans e.symm), fun x hx => ⟨fun h => ?_, k5 c hd x (by rw [← e]; exact hx)⟩⟩
        have hx' : x ∈ lnk χ hm2 hP hs i κ τ g c A' := by rw [← Finset.mem_coe, e', ← e]; exact hx
        exact (TUBE.wall1 hM χ hm hst w1).2.2.1 (h ▸ (Finset.mem_filter.1 hx').2)
    | false =>
      obtain ⟨A', rfl⟩ := fin_of hM χ hst (wall_mem hM χ hm2 hst w0).1 hm
      have W1 := TUBE.wall1 hM χ hm hst w0
      have hu' := (W1.2.2.2.2 (LINKM.vt χ st m i g)).2 ⟨hu, fun h => hau h.symm⟩
      obtain ⟨F0, h01, h02⟩ := sur (wall_mem hM χ hm2 hst w0).1 hu'.1
      obtain ⟨d, G, v, v', k1, k2, k3, k4, k5⟩ := (hW g F0 h01).2 A q0 a c0 (h02 ▸ w0) (fun h => hu'.2 h.symm)
      have h1' : ∀ d', Function.update F0 d G d' ∈ Fcs (pchi χ (P d')) (s' d') m := fun d' => by
        by_cases hd : d' = d
        · subst hd; rw [Function.update_self]; exact (wall_mem (hP.irr d') (pchi χ (P d')) hm2 (hs d') k1).2
        · rw [Function.update_of_ne hd]; exact h01 d'
      have e' := lnk_star χ hm2 hP hs hF h01 h02 c
      have e2 := lnk_star χ hm2 hP hs hF h1' k2.symm c
      refine ⟨q0, A', c0, flpd_of_prev hM χ hm2 hst w0, ?_⟩
      by_cases hd : c = d
      · subst hd
        rw [Function.update_self] at e2
        left
        refine ⟨v', v, ?_, k4.symm, k3.symm, ?_⟩
        · rw [← Finset.mem_coe, e2]; exact (TUBE.wall1 (hP.irr c) (pchi χ (P c)) hm (hs c) k1).2.1
        · exact flpd_of_prev (hP.irr c) (pchi χ (P c)) hm2 (hs c) (by rw [e2, e']; exact k1)
      · rw [Function.update_of_ne hd] at e2
        right
        refine ⟨Finset.coe_injective (e'.trans e2.symm), fun x hx => ⟨fun h => ?_, k5 c hd x (by rw [← e2]; exact hx)⟩⟩
        have hx' : x ∈ lnk χ hm2 hP hs i κ τ g c A' := by rw [← Finset.mem_coe, e', ← e2]; exact hx
        exact W1.2.2.2.1 (h ▸ (Finset.mem_filter.1 hx').2)

include hF hW hm2 hP hs hM hst in
/-- vertices of two components have different images in a facet -/
theorem ph_dis {g : W} {F : ∀ c, Set (Vx (P c))} (h1 : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) {c d : Fin r} (hcd : c ≠ d) {e : Vx (P c)} {e' : Vx (P d)} (he : e ∈ F c) (he' : e' ∈ F d) : ph cs i κ τ g c e ≠ ph cs i κ τ g d e' := by
  classical
  have hm : 1 ≤ m := by omega
  intro h
  obtain ⟨⟨G, ⟨v', q, hw⟩, -⟩, -⟩ := (TUBE.walls (hP.irr c) (pchi χ (P c)) hm (hs c)).2.1 (F c) (h1 c) e he
  obtain ⟨q', hw', -⟩ := (hW g F h1).1 c G e v' q hw
  refine (TUBE.wall1 hM χ hm hst hw').2.2.1 (Or.inr ⟨d, e', ?_, h⟩)
  rw [Function.update_of_ne hcd.symm]; exact he'

end Conc

end FANVM

end

section

namespace FANVM

open FLATCHARTS Topology Filter

open STARM (Lst SU J_ex SU_uniq)

section Abs

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

theorem flp_uniq {A B A₁ A₂ : Finset X} {a q₁ q₂ : X} {c₁ c₂ : X → ℝ} {s : Bool} (h : P.lk A B) (ha : a ∈ A) (hr : ∀ b ∈ B, 0 ≤ bsg s * P.g A a b) (f₁ : Flp P s A a q₁ A₁ c₁) (f₂ : Flp P s A a q₂ A₂ c₂) : A₁ = A₂ := by
  obtain ⟨q', c', H'⟩ := P.flA (P.lkF h).1 a ha s
  obtain ⟨-, -, -, u'⟩ := H' B h hr
  have k : ∀ {A' q c}, Flp P s A a q A' c → A' = insert q' (A.erase a) := fun {A' q c} f =>
    u' A' (f.hc B h hr).1 (fun e => f.qn (e ▸ f.eq ▸ Finset.mem_insert_self _ _)) (f.eq ▸ Finset.subset_insert _ _)
  rw [k f₁, k f₂]

/-- the positive multiples of a point -/
theorem at_smul {z : E} {A B : Finset X} (h : P.At z A B) {T : ℝ} (hT : 0 ≤ T) : (∀ v, P.psi (T • z) v = T * P.psi z v) ∧ (∀ v, P.phi (T • z) v = T * P.phi z v) ∧ P.At (T • z) A B := by
  have e : T • z = ∑ v ∈ A, (T * P.psi z v) • P.r1 v + ∑ v ∈ B, (T * P.phi z v) • P.r2 v := by
    conv_lhs => rw [h.eq]
    rw [smul_add, Finset.smul_sum, Finset.smul_sum]; simp only [smul_smul]
  obtain ⟨h1, h2⟩ := P.uni h.1 (fun v => T * P.psi z v) (fun v => T * P.phi z v) (fun v => mul_nonneg hT (P.psi0 z v)) (fun v => mul_nonneg hT (P.phi0 z v)) (fun v hv => by simp only [h.2.1 v hv, mul_zero]) (fun v hv => by simp only [h.2.2 v hv, mul_zero]) _ e
  exact ⟨fun v => by rw [h1], fun v => by rw [h2], h.1, fun v hv => by rw [h1]; simp only [h.2.1 v hv, mul_zero], fun v hv => by rw [h2]; simp only [h.2.2 v hv, mul_zero]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X' E' : ι → Type} [∀ c, LinearOrder (X' c)] [∀ c, AddCommGroup (E' c)] [∀ c, Module ℝ (E' c)]

/-- **THE LINK OF `u`, ALL COMPONENTS** -/
structure LnkF (P : PM X E) (P' : ∀ c, PM (X' c) (E' c)) (u : X) (φ : ∀ c, Finset X → Finset (X' c)) (κ : ∀ c, X' c → X) : Prop where
  one : ∀ c, Lnk P (P' c) u (φ c) (κ c)
  dul : ∀ c, Lnk P.dual (P' c).dual u (φ c) (κ c)
  dis : ∀ A ∈ P.F, u ∈ A → ∀ c d, c ≠ d → ∀ x ∈ φ c A, ∀ y ∈ φ d A, κ c x ≠ κ d y
  sur : ∀ A ∈ P.F, u ∈ A → ∀ a ∈ A, a ≠ u → ∃ c, ∃ x ∈ φ c A, κ c x = a

variable {P' : ∀ c, PM (X' c) (E' c)} {u : X} {φ : ∀ c, Finset X → Finset (X' c)} {κ : ∀ c, X' c → X}

/-- a sum over a facet that contains `u` -/
theorem LnkF.sum (L : LnkF P P' u φ κ) {A : Finset X} (hA : A ∈ P.F) (hu : u ∈ A) (f : X → ℝ) : ∑ a ∈ A, f a = f u + ∑ c, ∑ x ∈ φ c A, f (κ c x) := by
  classical
  rw [← Finset.add_sum_erase A f hu, Finset.sum_sigma' Finset.univ (fun c => φ c A) fun c x => f (κ c x)]
  congr 1
  symm
  refine Finset.sum_bij (fun p _ => κ p.1 p.2) (fun p hp => ?_) (fun p hp p' hp' h => ?_) (fun a ha => ?_) fun p hp => rfl
  · obtain ⟨-, hp⟩ := Finset.mem_sigma.1 hp
    exact Finset.mem_erase.2 ⟨((L.one p.1).mem A hA hu p.2 hp).2, ((L.one p.1).mem A hA hu p.2 hp).1⟩
  · obtain ⟨c, x⟩ := p; obtain ⟨d, y⟩ := p'
    obtain ⟨-, hp⟩ := Finset.mem_sigma.1 hp; obtain ⟨-, hp'⟩ := Finset.mem_sigma.1 hp'
    by_cases hcd : c = d
    · subst hcd; exact congrArg _ ((L.one c).inj A hA hu x hp y hp' h)
    · exact absurd h (L.dis A hA hu c d hcd x hp y hp')
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ha
    obtain ⟨c, x, hx, e⟩ := L.sur A hA hu a h2 h1
    exact ⟨⟨c, x⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hx⟩, e⟩

/-- a facet that contains `u` is known by its images -/
theorem LnkF.ext (L : LnkF P P' u φ κ) {A A₂ : Finset X} (hA : A ∈ P.F) (hu : u ∈ A) (hA2 : A₂ ∈ P.F) (hu2 : u ∈ A₂) (h : ∀ c, φ c A = φ c A₂) : A = A₂ := by
  have k : ∀ {A A₂}, A ∈ P.F → u ∈ A → A₂ ∈ P.F → u ∈ A₂ → (∀ c, φ c A = φ c A₂) → A ⊆ A₂ := fun {A A₂} hA hu hA2 hu2 h a ha => by
    by_cases hau : a = u
    · rw [hau]; exact hu2
    · obtain ⟨c, x, hx, rfl⟩ := L.sur A hA hu a ha hau
      exact ((L.one c).mem A₂ hA2 hu2 x (h c ▸ hx)).1
  exact (k hA hu hA2 hu2 h).antisymm (k hA2 hu2 hA hu fun c => (h c).symm)

/-- a change of one component at a point `q` lifts to a change of the facet; the point `z` stays in the star, if `q` has its coordinates -/
theorem LnkF.lift1 (L : LnkF P P' u φ κ) {A : Finset X} (hA : A ∈ P.F) (hu : u ∈ A) {c : ι} {q : E' c} {Q : Finset (X' c)} (st : (P' c).St1 q (φ c A) Q) :
    ∃ A₂ ∈ P.F, u ∈ A₂ ∧ φ c A₂ = Q ∧ (∀ d, d ≠ c → φ d A₂ = φ d A) ∧ ∀ z B, P.At z A B → Rl P (P' c) (φ c) (κ c) A z q → ∃ B₂, P.At z A₂ B₂ := by
  classical
  obtain ⟨a, s, ha, h0, ⟨B', hB'⟩, hs, hq⟩ := step_flp st
  have hka := (L.one c).mem A hA hu a ha
  obtain ⟨q₁, A₁, c₁, f₁, H₁⟩ := (L.one c).flp A hA hu (κ c a) hka.1 hka.2 s
  have hB : ∃ B, P.lk A B ∧ ∀ b ∈ B, 0 ≤ bsg s * P.g A (κ c a) b := by
    obtain ⟨z, hz⟩ : ∃ z, P.At z A A := ⟨0, P.self hA, by
      obtain ⟨h1, h2⟩ := P.uni (P.self hA) (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ => rfl) 0 (by simp)
      exact ⟨fun i _ => by rw [h1], fun i _ => by rw [h2]⟩⟩
    have h1 : P.phi (0:E) = fun _ => 0 := (P.uni (P.self hA) (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ => rfl) 0 (by simp)).2
    have h2 : P.psi (0:E) = fun _ => 0 := (P.uni (P.self hA) (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ => rfl) 0 (by simp)).1
    have hz0 : P.At (0:E) A A := ⟨P.self hA, fun i _ => by rw [h2], fun i _ => by rw [h1]⟩
    obtain ⟨B, h3, h4⟩ := PM.both hz0 hka.1 (by rw [PM.im_eq hz0, h1]; simp) s
    exact ⟨B, h3.1, h4⟩
  obtain ⟨B, hB1, hB2⟩ := hB
  have hA1 := (P.lkF (f₁.hc B hB1 hB2).1).1
  refine ⟨A₁, hA1, ?_, ?_, fun d hd => ?_, fun z C hz hR => ?_⟩
  · rw [f₁.eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hka.2.symm, hu⟩)
  · rcases H₁ with ⟨a', q', ha', e1, e2, f'⟩ | ⟨-, H⟩
    · obtain rfl := (L.one c).inj A hA hu a' ha' a ha e1
      exact (hq _ _ _ f').symm
    · exact absurd rfl (H a ha).1
  · obtain ⟨q₂, A₂, c₂, f₂, H₂⟩ := (L.one d).flp A hA hu (κ c a) hka.1 hka.2 s
    obtain rfl := flp_uniq hB1 hka.1 hB2 f₁ f₂
    rcases H₂ with ⟨a', q', ha', e1, -, -⟩ | ⟨e, -⟩
    · exact absurd e1 (L.dis A hA hu d c hd a' ha' a ha)
    · exact e
  · obtain ⟨-, hx⟩ := hR
    obtain ⟨B₂, h2, -⟩ := f₁.at hz hka.1 (by rw [← (hx a ha).1, h0]) (by rw [← (hx a ha).2]; exact hs)
    exact ⟨B₂, h2⟩

/-- a facet can be moved, component by component, to a facet with given images -/
theorem LnkF.move (L : LnkF P P' u φ κ) {A : Finset X} (hA : A ∈ P.F) (hu : u ∈ A) (q : ∀ c, E' c) (Q : ∀ c, Finset (X' c)) (h1 : ∀ c, ∃ B, (P' c).At (q c) (φ c A) B) (h2 : ∀ c, ∃ B, (P' c).At (q c) (Q c) B) :
    ∃ A₂ ∈ P.F, u ∈ A₂ ∧ (∀ c, φ c A₂ = Q c) ∧ ∀ z B, 0 < P.psi z u → P.At z A B → (∀ c, Rl P (P' c) (φ c) (κ c) A z (q c)) → ∃ B₂, P.At z A₂ B₂ := by
  classical
  suffices ∀ S : Finset ι, ∃ A₂ ∈ P.F, u ∈ A₂ ∧ (∀ c ∈ S, φ c A₂ = Q c) ∧ (∀ c, ∃ B, (P' c).At (q c) (φ c A₂) B) ∧ ∀ z B, 0 < P.psi z u → P.At z A B → (∀ c, Rl P (P' c) (φ c) (κ c) A z (q c)) → ∃ B₂, P.At z A₂ B₂ by
    obtain ⟨A₂, a1, a2, a3, -, a4⟩ := this Finset.univ
    exact ⟨A₂, a1, a2, fun c => a3 c (Finset.mem_univ c), a4⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨A, hA, hu, by simp, h1, fun z B _ h _ => ⟨B, h⟩⟩
  | insert c S hc ih =>
    obtain ⟨A₃, a1, a2, a3, a4, a5⟩ := ih
    obtain ⟨B, hB⟩ := a4 c
    obtain ⟨B', hB'⟩ := h2 c
    have ch := PM.chain hB hB'
    suffices ∀ T, Relation.ReflTransGen ((P' c).St1 (q c)) (φ c A₃) T → ∃ A₂ ∈ P.F, u ∈ A₂ ∧ φ c A₂ = T ∧ (∀ d, d ≠ c → φ d A₂ = φ d A₃) ∧ (∃ B, (P' c).At (q c) T B) ∧ ∀ z B, 0 < P.psi z u → P.At z A B → (∀ c, Rl P (P' c) (φ c) (κ c) A z (q c)) → ∃ B₂, P.At z A₂ B₂ by
      obtain ⟨A₂, b1, b2, b3, b4, b5, b6⟩ := this _ ch
      refine ⟨A₂, b1, b2, fun d hd => ?_, fun d => ?_, b6⟩
      · by_cases hdc : d = c
        · subst hdc; exact b3
        · rw [b4 d hdc]; exact a3 d ((Finset.mem_insert.1 hd).resolve_left hdc)
      · by_cases hdc : d = c
        · subst hdc; rw [b3]; exact b5
        · rw [b4 d hdc]; exact a4 d
    intro T hT
    induction hT with
    | refl => exact ⟨A₃, a1, a2, rfl, fun _ _ => rfl, ⟨B, hB⟩, a5⟩
    | @tail T T' _ st ih =>
      obtain ⟨A₂, b1, b2, b3, b4, b5, b6⟩ := ih
      subst b3
      obtain ⟨A₄, d1, d2, d3, d4, d5⟩ := L.lift1 b1 b2 st
      refine ⟨A₄, d1, d2, d3, fun d hd => by rw [d4 d hd, b4 d hd], ?_, fun z C hz hC hR => ?_⟩
      · obtain ⟨B₁, _, -, k, -⟩ := st; exact ⟨B₁, k⟩
      · obtain ⟨C₂, hC2⟩ := b6 z C hz hC hR
        exact d5 z C₂ hC2 (rl_all (L.one c) hz hC hC2 (hR c))

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

/-- **UP THE FIBRE**: a point `z'` with the coordinates of `z`, only `Im Q_u` is larger by `T`, the same for all facets at `z`, and with `φ_u(z') > 0` -/
theorem up_ex (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) (hfl : ∀ A ∈ P.F, u ∈ A → ∀ a ∈ A, a ≠ u → ∀ s, ∃ q A' c, Flp P s A a q A' c) {z : E} (hu : 0 < P.psi z u) :
    ∃ (T : ℝ) (z' : E), 0 < P.phi z' u ∧ 0 < P.psi z' u ∧ ∀ A B, P.At z A B → ∃ B', P.At z' A B' ∧ ∀ a ∈ A, P.psi z' a = P.psi z a ∧ P.im A z' a = P.im A z a + if a = u then T else 0 := by
  classical
  have hmem : ∀ {z A B}, 0 < P.psi z u → P.At z A B → u ∈ A := fun hu hA => by by_contra hn; rw [hA.2.1 u hn] at hu; exact lt_irrefl _ hu
  obtain ⟨A, B, hA⟩ := P.at_ex z
  have huA := hmem hu hA
  have hAF := (P.lkF hA.1).1
  have hl : Lst A (Subtype.val : A → X) := ⟨Subtype.val_injective, fun v => ⟨fun h => ⟨⟨v, h⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩⟩
  obtain ⟨J, j1, j2, j3⟩ := J_ex c1 c2 hAF hl
  let w : ℝ → A → ℂ := fun s a => ((s * P.psi z a : ℝ) : ℂ) + ((s * P.im A z a + if (a : X) = u then 1 else 0 : ℝ) : ℂ) * Complex.I
  have wr : ∀ s a, (w s a).re = s * P.psi z a := fun s a => by simp [w]
  have wi : ∀ s a, (w s a).im = s * P.im A z a + if (a : X) = u then 1 else 0 := fun s a => by simp only [w, Complex.add_im, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  have hw : Continuous w := continuous_pi fun a => by fun_prop
  have h0 : J (w 0) = P.r2 u := by
    have e : P.r2 u = ∑ a ∈ A, (0:ℝ) • P.r1 a + ∑ b ∈ A, (if b = u then (1:ℝ) else 0) • P.r2 b := by simp [huA]
    obtain ⟨k1, k2⟩ := P.uni (P.self hAF) (fun _ => 0) (fun b => if b = u then (1:ℝ) else 0) (fun _ => le_rfl) (fun i => by split_ifs <;> norm_num) (fun _ _ => rfl) (fun i hi => ite_eq_right fun e : i = u => hi (e ▸ huA)) _ e
    have hat : P.At (P.r2 u) A A := ⟨P.self hAF, fun i _ => by rw [k1], fun i hi => by rw [k2]; exact ite_eq_right fun e : i = u => hi (e ▸ huA)⟩
    refine j3 _ _ ⟨⟨A, hat⟩, fun a => ⟨by rw [wr, k1, zero_mul], ?_⟩⟩
    rw [wi, PM.im_eq hat, k2]; simp [huA, P.gs hAF a.1 a.2 u huA]
  have h1 : P.phi (P.r2 u) u = 1 := by
    have e : P.r2 u = ∑ a ∈ A, (0:ℝ) • P.r1 a + ∑ b ∈ A, (if b = u then (1:ℝ) else 0) • P.r2 b := by simp [huA]
    rw [(P.uni (P.self hAF) (fun _ => 0) (fun b => if b = u then (1:ℝ) else 0) (fun _ => le_rfl) (fun i => by split_ifs <;> norm_num) (fun _ _ => rfl) (fun i hi => ite_eq_right fun e : i = u => hi (e ▸ huA)) _ e).2]; simp
  have ht : Tendsto (fun s => P.phi (J (w s)) u) (𝓝[>] 0) (𝓝 1) := by
    have := (((c2 u).comp (j1.comp hw)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simp only [Function.comp_def, h0, h1] at this; exact this
  obtain ⟨s, hs1, hs⟩ := ((ht.eventually (lt_mem_nhds one_pos)).and self_mem_nhdsWithin).exists
  have hs : 0 < s := hs
  obtain ⟨⟨C, hC⟩, hco⟩ := j2 (w s) fun a => by rw [wr]; exact mul_nonneg hs.le (P.psi0 z _)
  obtain ⟨m1, m2, m3⟩ := at_smul hC (inv_pos.2 hs).le
  have k0 : ∀ a ∈ A, P.psi (s⁻¹ • J (w s)) a = P.psi z a ∧ P.im A (s⁻¹ • J (w s)) a = P.im A z a + if a = u then s⁻¹ else 0 := fun a ha => by
    obtain ⟨n1, n2⟩ := hco ⟨a, ha⟩
    refine ⟨by rw [m1, show P.psi (J (w s)) a = _ from n1, wr]; field_simp, ?_⟩
    rw [PM.im_eq m3]; simp only [m2]
    have e : P.im A (J (w s)) a = s * P.im A z a + if a = u then 1 else 0 := by rw [show P.im A (J (w s)) a = _ from n2, wi]
    rw [PM.im_eq hC] at e
    have e2 : ∑ b ∈ C, P.g A a b * (s⁻¹ * P.phi (J (w s)) b) = s⁻¹ * ∑ b ∈ C, P.g A a b * P.phi (J (w s)) b := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e2, e, mul_add, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]; split_ifs <;> simp
  refine ⟨s⁻¹, s⁻¹ • J (w s), by rw [m2]; exact mul_pos (inv_pos.2 hs) hs1, by rw [(k0 u huA).1]; exact hu, fun A₂ B₂ h2 => ?_⟩
  have ch := PM.chain hA h2
  suffices ∀ T, Relation.ReflTransGen (P.St1 z) A T → (∃ B, P.At z T B) ∧ ∃ B', P.At (s⁻¹ • J (w s)) T B' ∧ ∀ a ∈ T, P.psi (s⁻¹ • J (w s)) a = P.psi z a ∧ P.im T (s⁻¹ • J (w s)) a = P.im T z a + if a = u then s⁻¹ else 0 from (this _ ch).2
  intro T hT
  induction hT with
  | refl => exact ⟨⟨B, hA⟩, C, m3, k0⟩
  | @tail T T' _ st ih =>
    obtain ⟨⟨B₁, hB1⟩, C₁, hC1, hk⟩ := ih
    obtain ⟨a, σ, ha, ha0, -, hσ, hq⟩ := step_flp st
    have huT := hmem hu hB1
    have hau : a ≠ u := fun e => by rw [← e, ha0] at hu; exact lt_irrefl _ hu
    obtain ⟨q, T₂, c, f⟩ := hfl T (P.lkF hB1.1).1 huT a ha hau σ
    obtain rfl := hq _ _ _ f
    have e1 : P.im T (s⁻¹ • J (w s)) a = P.im T z a := by rw [(hk a ha).2, ite_eq_right hau, add_zero]
    obtain ⟨D, d1, d2, d3, d4⟩ := f.at hB1 ha ha0 hσ
    obtain ⟨D', d1', d2', d3', d4'⟩ := f.at hC1 ha (by rw [(hk a ha).1, ha0]) (by rw [e1]; exact hσ)
    have hqu : q ≠ u := fun e => f.qn (e ▸ huT)
    refine ⟨⟨D, d1⟩, D', d1', fun v hv => ?_⟩
    rw [f.eq, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact ⟨by rw [d2, d2'], by rw [d3, d3', e1, ite_eq_right hqu, add_zero]⟩
    · have hv' := hk v (Finset.mem_of_mem_erase hv)
      exact ⟨hv'.1, by rw [d4 v hv, d4' v hv, e1, hv'.2]; ring⟩

end Abs

end FANVM

end

section

namespace FANVM

open FLATCHARTS Topology Filter

open STARM (Lst SU J_ex SU_uniq)

section Abs

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X' E' : ι → Type} [∀ c, LinearOrder (X' c)] [∀ c, AddCommGroup (E' c)] [∀ c, Module ℝ (E' c)]

variable {P' : ∀ c, PM (X' c) (E' c)} {u : X} {φ : ∀ c, Finset X → Finset (X' c)} {κ : ∀ c, X' c → X}

/-- **`T_A / i`**: `T_A(q) = i ∑_c ∑_b G^A_(u, κ b) φ'_b(q_c)`, an explicit function on the whole product of the smaller fans -/
noncomputable def tA (P : PM X E) (P' : ∀ c, PM (X' c) (E' c)) (u : X) (κ : ∀ c, X' c → X) (A : Finset X) (q : ∀ c, E' c) : ℝ := ∑ c, ∑ b ∈ (P' c).V, P.g A u (κ c b) * (P' c).phi (q c) b

theorem zero_co (P : PM X E) (v : X) : P.psi 0 v = 0 ∧ P.phi 0 v = 0 := by
  obtain ⟨A, B, h⟩ := P.at_ex 0
  obtain ⟨h1, h2⟩ := P.uni h.1 (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ => rfl) 0 (by simp)
  exact ⟨by rw [h1], by rw [h2]⟩

theorem tA_zero (A : Finset X) : tA P P' u κ A 0 = 0 :=
  Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun b _ => by rw [show (0 : ∀ c, E' c) c = 0 from rfl, (zero_co (P' c) b).2, mul_zero]

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

variable [∀ c, TopologicalSpace (E' c)] [∀ c, IsTopologicalAddGroup (E' c)] [∀ c, ContinuousSMul ℝ (E' c)] [∀ c, T2Space (E' c)]

omit [∀ c, IsTopologicalAddGroup (E' c)] [∀ c, ContinuousSMul ℝ (E' c)] [∀ c, T2Space (E' c)] in
theorem tA_cont (c2' : ∀ c i, Continuous fun z => (P' c).phi z i) (A : Finset X) : Continuous (tA P P' u κ A) :=
  continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun b _ => continuous_const.mul ((c2' c b).comp (continuous_apply c))

/-- a function that is continuous on each star is continuous -/
theorem glue_ct (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) {Y : Type} [TopologicalSpace Y] {U : Set E} {F : E → Y} (h : ∀ A ∈ P.F, ContinuousOn F (U ∩ P.St A)) : ContinuousOn F U := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : P.F → Set U := fun A => Subtype.val ⁻¹' P.St A
  refine (locallyFinite_of_finite f).continuous ?_ (fun A => (st_closed c1 c2 A.1).preimage continuous_subtype_val) fun A => ?_
  · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨A, B, h⟩ := P.at_ex z.1
    exact ⟨⟨A, (P.lkF h.1).1⟩, ⟨B, h⟩⟩
  · exact (h A.1 A.2).comp continuous_subtype_val.continuousOn fun z hz => ⟨z.2, hz⟩

/-- the data of the point maps of Lemma FANV -/
structure PtM (P : PM X E) (P' : ∀ c, PM (X' c) (E' c)) (u : X) (φ : ∀ c, Finset X → Finset (X' c)) (κ : ∀ c, X' c → X) (p : ∀ c, E → E' c) : Prop where
  ct : ∀ c, ContinuousOn (p c) {z | 0 < P.psi z u}
  rl : ∀ c z, 0 < P.psi z u → ∀ A B, P.At z A B → u ∈ A ∧ Rl P (P' c) (φ c) (κ c) A z (p c z) ∧ ∀ p', Rl P (P' c) (φ c) (κ c) A z p' → p' = p c z

variable (L : LnkF P P' u φ κ) {p : ∀ c, E → E' c} (hp : PtM P P' u φ κ p)

variable (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) (c1' : ∀ c i, Continuous fun z => (P' c).psi z i) (c2' : ∀ c i, Continuous fun z => (P' c).phi z i)

include L hp in
omit [∀ c, IsTopologicalAddGroup (E' c)] [∀ c, ContinuousSMul ℝ (E' c)] [∀ c, T2Space (E' c)] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
/-- high up in the fibre: `Im Q_u = φ_u + T_A / i` -/
theorem im_up {z : E} (hz : 0 < P.psi z u) (hz2 : 0 < P.phi z u) {A B : Finset X} (h : P.At z A B) : P.im A z u = P.phi z u + tA P P' u κ A fun c => p c z := by
  classical
  have hu := (P.lkF h.1)
  have huA : u ∈ A := by by_contra hn; exact hz.ne' (h.2.1 u hn)
  have huB : u ∈ B := by by_contra hn; exact hz2.ne' (h.2.2 u hn)
  rw [PM.im_eq h, L.sum hu.2 huB, P.gs hu.1 u huA u huA, ite_eq_left rfl, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have M := mt_all (L.one c) (L.dul c) h.1 huA huB
  have hB := (L.dul c).mem B hu.2 huB
  have hiB := (L.dul c).inj B hu.2 huB
  have hA := (L.one c).mem A hu.1 huA
  have hiA := (L.one c).inj A hu.1 huA
  let a : X' c → ℝ := fun x => if x ∈ φ c A then P.psi z (κ c x) else 0
  let b : X' c → ℝ := fun x => if x ∈ φ c B then P.phi z (κ c x) else 0
  obtain ⟨k1, k2⟩ := (P' c).uni M.lk a b (fun i => by simp only [a]; split_ifs; exacts [P.psi0 z _, le_rfl]) (fun i => by simp only [b]; split_ifs; exacts [P.phi0 z _, le_rfl])
    (fun i hi => ite_eq_right hi) (fun i hi => ite_eq_right hi) _ rfl
  set q := ∑ x ∈ φ c A, a x • (P' c).r1 x + ∑ y ∈ φ c B, b y • (P' c).r2 y with hq
  have hat : (P' c).At q (φ c A) (φ c B) := ⟨M.lk, fun i hi => by rw [k1]; exact ite_eq_right hi, fun i hi => by rw [k2]; exact ite_eq_right hi⟩
  have e : q = p c z := ((hp.rl c z hz A B h).2.2 q ⟨⟨_, hat⟩, fun x hx => ⟨by rw [k1]; exact ite_eq_left hx, by
    rw [PM.im_eq hat, PM.im_eq h, k2, L.sum hu.2 huB, P.gs hu.1 _ (hA x hx).1 u huA, ite_eq_right (hA x hx).2, zero_mul, zero_add]
    rw [Finset.sum_eq_single c]
    · exact Finset.sum_congr rfl fun y hy => by simp only [b, hy, ite_true]; rw [M.g x hx y hy]
    · exact fun d _ hd => Finset.sum_eq_zero fun y hy => by
        rw [M.g0 x hx _ ((L.dul d).mem B hu.2 huB y hy).1 fun y' hy' h => L.dis B hu.2 huB c d hd.symm y' hy' y hy h, zero_mul]
    · exact fun h => absurd (Finset.mem_univ c) h⟩⟩)
  show _ = ∑ b ∈ (P' c).V, P.g A u (κ c b) * (P' c).phi (p c z) b
  rw [← e, PM.sum_V (P := P' c) ((P' c).lkF M.lk).2 fun i hi => by rw [hat.2.2 i hi, mul_zero]]
  exact Finset.sum_congr rfl fun y hy => by rw [k2]; simp only [b, hy, ite_true]

include L hp c1 c2 c2' in
omit [∀ c, IsTopologicalAddGroup (E' c)] [∀ c, ContinuousSMul ℝ (E' c)] [∀ c, T2Space (E' c)] in
/-- **THE FIBRE COORDINATE**: one continuous function `Y` on `{ψ_u > 0}` with `Im Q^A_u = Y + T_A(p) / i` for ALL facets `A` -/
theorem fib : ∃ Y : E → ℝ, ContinuousOn Y {z | 0 < P.psi z u} ∧ ∀ z, 0 < P.psi z u → ∀ A B, P.At z A B → P.im A z u = Y z + tA P P' u κ A fun c => p c z := by
  classical
  have key : ∀ z, ∃ y : ℝ, 0 < P.psi z u → ∀ A B, P.At z A B → P.im A z u = y + tA P P' u κ A fun c => p c z := fun z => by
    by_cases hz : 0 < P.psi z u
    swap
    · exact ⟨0, fun h => absurd h hz⟩
    have hfl : ∀ A ∈ P.F, u ∈ A → ∀ a ∈ A, a ≠ u → ∀ s, ∃ q A' c, Flp P s A a q A' c := fun A hA hu a ha hau s => by
      obtain ⟨c, x, hx, rfl⟩ := L.sur A hA hu a ha hau
      obtain ⟨q, A', c', f, -⟩ := (L.one c).flp A hA hu _ ha hau s; exact ⟨q, A', c', f⟩
    obtain ⟨T, z', h1, h2, h3⟩ := up_ex c1 c2 hfl hz
    refine ⟨P.phi z' u - T, fun _ A B hA => ?_⟩
    obtain ⟨B', h4, h5⟩ := h3 A B hA
    have huA := P.lkF hA.1
    have hu : u ∈ A := by by_contra hn; exact hz.ne' (hA.2.1 u hn)
    have e : (fun c => p c z') = fun c => p c z := funext fun c => by
      obtain ⟨-, ⟨b1, b2⟩, -⟩ := hp.rl c z hz A B hA
      refine ((hp.rl c z' h2 A B' h4).2.2 _ ⟨b1, fun x hx => ?_⟩).symm
      obtain ⟨m1, m2⟩ := (L.one c).mem A huA.1 hu x hx
      obtain ⟨n1, n2⟩ := h5 _ m1
      rw [n1, n2, ite_eq_right m2, add_zero]; exact b2 x hx
    have := im_up L hp h2 h1 h4
    rw [(h5 u hu).2, ite_eq_left rfl, e] at this; linarith
  choose Y hY using key
  refine ⟨Y, glue_ct c1 c2 fun A hA => ?_, hY⟩
  have h1 : ContinuousOn (fun z => P.im A z u - tA P P' u κ A fun c => p c z) {z | 0 < P.psi z u} :=
    (im_cont c2 A u).continuousOn.sub ((tA_cont c2' A).comp_continuousOn (continuousOn_pi.2 hp.ct))
  exact (h1.mono Set.inter_subset_left).congr fun z hz => by obtain ⟨hz1, B, hB⟩ := hz; have := hY z hz1 A B hB; show Y z = P.im A z u - _; linarith

include L hp c1 c2 c1' c2' in
/-- **THE PRODUCT CHART**: `z ↦ (p(z), ψ_u + i Y)` is a homeomorphism from all of `{ψ_u > 0}` onto the product of the smaller fans and the half plane `Re > 0` -/
theorem prod_chart {Y : E → ℝ} (hY : ContinuousOn Y {z | 0 < P.psi z u}) (hY2 : ∀ z, 0 < P.psi z u → ∀ A B, P.At z A B → P.im A z u = Y z + tA P P' u κ A fun c => p c z) (hne : ∃ A ∈ P.F, u ∈ A) :
    ∃ s : (∀ c, E' c) × ℂ → E, ContinuousOn s {q | 0 < q.2.re} ∧ (∀ q, 0 < q.2.re → 0 < P.psi (s q) u ∧ (∀ c, p c (s q) = q.1 c) ∧ P.psi (s q) u = q.2.re ∧ Y (s q) = q.2.im) ∧
      ∀ z, 0 < P.psi z u → s (fun c => p c z, ⟨P.psi z u, Y z⟩) = z := by
  classical
  have hl : ∀ A : Finset X, Lst A (Subtype.val : A → X) := fun A => ⟨Subtype.val_injective, fun v => ⟨fun h => ⟨⟨v, h⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩⟩
  have hmem : ∀ {z A B}, 0 < P.psi z u → P.At z A B → u ∈ A := fun hu hA => by by_contra hn; rw [hA.2.1 u hn] at hu; exact lt_irrefl _ hu
  let re' : ∀ A : Finset X, (∀ c, E' c) × ℂ → X → ℝ := fun A q a => if a = u then q.2.re else ∑ c, ∑ x ∈ φ c A, if κ c x = a then (P' c).psi (q.1 c) x else 0
  let im' : ∀ A : Finset X, (∀ c, E' c) × ℂ → X → ℝ := fun A q a => if a = u then q.2.im + tA P P' u κ A q.1 else ∑ c, ∑ x ∈ φ c A, if κ c x = a then (P' c).im (φ c A) (q.1 c) x else 0
  have hsel : ∀ A ∈ P.F, u ∈ A → ∀ (f : ∀ c, X' c → ℝ) c, ∀ x ∈ φ c A, (∑ d, ∑ y ∈ φ d A, if κ d y = κ c x then f d y else 0) = f c x := fun A hA hu f c x hx => by
    rw [Finset.sum_eq_single c, Finset.sum_eq_single x, ite_eq_left rfl]
    · exact fun y hy hyx => ite_eq_right fun h => hyx ((L.one c).inj A hA hu y hy x hx h)
    · exact fun h => absurd hx h
    · exact fun d _ hd => Finset.sum_eq_zero fun y hy => ite_eq_right fun h => L.dis A hA hu d c hd y hy x hx h
    · exact fun h => absurd (Finset.mem_univ c) h
  have hJ : ∀ A : Finset X, ∃ J : (A → ℂ) → E, A ∈ P.F → Continuous J ∧ (∀ w, (∀ i, 0 ≤ (w i).re) → SU P A Subtype.val (J w) w) ∧ ∀ z w, SU P A Subtype.val z w → J w = z := fun A => by
    by_cases h : A ∈ P.F
    · obtain ⟨J, h1⟩ := J_ex c1 c2 h (hl A); exact ⟨J, fun _ => h1⟩
    · exact ⟨fun _ => 0, fun h1 => absurd h1 h⟩
  choose J hJ using hJ
  let S : Finset X → (∀ c, E' c) × ℂ → E := fun A q => J A fun a => ((re' A q a : ℝ) : ℂ) + ((im' A q a : ℝ) : ℂ) * Complex.I
  have hS : ∀ A ∈ P.F, Continuous (S A) := fun A hA => by
    refine (hJ A hA).1.comp (continuous_pi fun a => ?_)
    have h1 : Continuous fun q => re' A q a := by
      by_cases h : (a : X) = u
      · simp only [re', h, ite_true]; exact Complex.continuous_re.comp continuous_snd
      · simp only [re', h, ite_false]
        refine continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun x _ => ?_
        split_ifs
        · exact (c1' c x).comp ((continuous_apply c).comp continuous_fst)
        · exact continuous_const
    have h2 : Continuous fun q => im' A q a := by
      by_cases h : (a : X) = u
      · simp only [im', h, ite_true]; exact (Complex.continuous_im.comp continuous_snd).add ((tA_cont c2' A).comp continuous_fst)
      · simp only [im', h, ite_false]
        refine continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun x _ => ?_
        split_ifs
        · exact (im_cont (c2' c) _ x).comp ((continuous_apply c).comp continuous_fst)
        · exact continuous_const
    exact (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp h2).mul continuous_const)
  have hpt : ∀ A ∈ P.F, u ∈ A → ∀ q : (∀ c, E' c) × ℂ, 0 < q.2.re → (∀ c, ∃ B, (P' c).At (q.1 c) (φ c A) B) → (∃ B, P.At (S A q) A B) ∧ 0 < P.psi (S A q) u ∧ (∀ c, p c (S A q) = q.1 c) ∧ P.psi (S A q) u = q.2.re ∧ Y (S A q) = q.2.im := fun A hA hu q hq hB => by
    obtain ⟨⟨B, hat⟩, hco⟩ := (hJ A hA).2.1 (fun a => ((re' A q a : ℝ) : ℂ) + ((im' A q a : ℝ) : ℂ) * Complex.I) fun a => by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      simp only [re']; split_ifs
      · exact hq.le
      · exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun x _ => by split_ifs; exacts [(P' c).psi0 _ _, le_rfl]
    have hco' : ∀ a ∈ A, P.psi (S A q) a = re' A q a ∧ P.im A (S A q) a = im' A q a := fun a ha => by
      obtain ⟨h1, h2⟩ := hco ⟨a, ha⟩
      exact ⟨h1.trans (by simp), h2.trans (by simp)⟩
    have hpsi : P.psi (S A q) u = q.2.re := by rw [(hco' u hu).1]; simp only [re', ite_true]
    have hpos : 0 < P.psi (S A q) u := by rw [hpsi]; exact hq
    have hpc : ∀ c, p c (S A q) = q.1 c := fun c => by
      refine ((hp.rl c _ hpos A B hat).2.2 _ ⟨hB c, fun x hx => ?_⟩).symm
      obtain ⟨m1, m2⟩ := (L.one c).mem A hA hu x hx
      rw [(hco' _ m1).1, (hco' _ m1).2]
      simp only [re', im', m2, ite_false]
      exact ⟨(hsel A hA hu (fun d y => (P' d).psi (q.1 d) y) c x hx).symm, (hsel A hA hu (fun d y => (P' d).im (φ d A) (q.1 d) y) c x hx).symm⟩
    refine ⟨⟨B, hat⟩, hpos, hpc, hpsi, ?_⟩
    have h1 := hY2 _ hpos A B hat
    rw [(hco' u hu).2, show (fun c => p c (S A q)) = q.1 from funext hpc] at h1
    simp only [im', ite_true] at h1; linarith
  have hinj : ∀ z z', 0 < P.psi z u → 0 < P.psi z' u → (∀ c, p c z = p c z') → P.psi z u = P.psi z' u → Y z = Y z' → z = z' := fun z z' hz hz' h1 h2 h3 => by
    obtain ⟨A, B, hA⟩ := P.at_ex z
    obtain ⟨A₂, B₂, hA2⟩ := P.at_ex z'
    have hu := hmem hz hA; have hu2 := hmem hz' hA2
    have hAF := (P.lkF hA.1).1; have hAF2 := (P.lkF hA2.1).1
    obtain ⟨A₃, a1, a2, a3, a4⟩ := L.move hAF hu (fun c => p c z) (fun c => φ c A₂) (fun c => (hp.rl c z hz A B hA).2.1.1) fun c => by rw [h1 c]; exact (hp.rl c z' hz' A₂ B₂ hA2).2.1.1
    obtain rfl := L.ext a1 a2 hAF2 hu2 a3
    obtain ⟨B₃, hA3⟩ := a4 z B hz hA fun c => (hp.rl c z hz A B hA).2.1
    refine SU_uniq c1 c2 a1 (hl A₃) (w := fun a => ⟨P.psi z a, P.im A₃ z a⟩) ⟨⟨B₃, hA3⟩, fun a => ⟨rfl, rfl⟩⟩ ⟨⟨B₂, hA2⟩, fun a => ?_⟩
    show P.psi z' a = P.psi z a ∧ P.im A₃ z' a = P.im A₃ z a
    by_cases ha : (a : X) = u
    · rw [ha]; exact ⟨h2.symm, by rw [hY2 z hz _ _ hA3, hY2 z' hz' _ _ hA2, h3]; simp only [h1]⟩
    · obtain ⟨c, x, hx, e⟩ := L.sur A₃ a1 a2 a a.2 ha
      obtain ⟨k1, k2⟩ := (hp.rl c z hz _ _ hA3).2.1.2 x hx
      obtain ⟨k1', k2'⟩ := (hp.rl c z' hz' _ _ hA2).2.1.2 x hx
      rw [← e, ← k1, ← k2, ← k1', ← k2', h1 c]; exact ⟨rfl, rfl⟩
  have hfac : ∀ q : ∀ c, E' c, ∃ A ∈ P.F, u ∈ A ∧ ∀ c, ∃ B, (P' c).At (q c) (φ c A) B := fun q => by
    obtain ⟨A, hA, hu⟩ := hne
    have h0 : ∀ c Q B, (P' c).lk Q B → (P' c).At 0 Q B := fun c Q B h => ⟨h, fun i _ => (zero_co (P' c) i).1, fun i _ => (zero_co (P' c) i).2⟩
    choose Q B hQ using fun c => (P' c).at_ex (q c)
    obtain ⟨A₂, a1, a2, a3, -⟩ := L.move hA hu (fun _ => 0) Q (fun c => ⟨_, h0 c _ _ ((P' c).self ((L.one c).fac A hA hu))⟩) fun c => ⟨_, h0 c _ _ (hQ c).1⟩
    exact ⟨A₂, a1, a2, fun c => ⟨B c, by rw [a3 c]; exact hQ c⟩⟩
  choose A0 a1 a2 a3 using hfac
  have heq : ∀ A ∈ P.F, u ∈ A → ∀ q : (∀ c, E' c) × ℂ, 0 < q.2.re → (∀ c, ∃ B, (P' c).At (q.1 c) (φ c A) B) → S (A0 q.1) q = S A q := fun A hA hu q hq hB => by
    obtain ⟨-, k1, k2, k3, k4⟩ := hpt _ (a1 q.1) (a2 q.1) q hq (a3 q.1)
    obtain ⟨-, k1', k2', k3', k4'⟩ := hpt A hA hu q hq hB
    exact hinj _ _ k1 k1' (fun c => by rw [k2, k2']) (by rw [k3, k3']) (by rw [k4, k4'])
  refine ⟨fun q => S (A0 q.1) q, ?_, fun q hq => (hpt _ (a1 q.1) (a2 q.1) q hq (a3 q.1)).2, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let f : P.F → Set {q : (∀ c, E' c) × ℂ | 0 < q.2.re} := fun A => {q | u ∈ A.1 ∧ ∀ c, q.1.1 c ∈ (P' c).St (φ c A.1)}
    refine (locallyFinite_of_finite f).continuous ?_ (fun A => ?_) fun A => ?_
    · ext q; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨⟨A0 q.1.1, a1 _⟩, a2 _, a3 _⟩
    · by_cases hu : u ∈ A.1
      · have e : f A = ⋂ c, {q | q.1.1 c ∈ (P' c).St (φ c A.1)} := by ext q; simp [f, hu]
        rw [e]
        exact isClosed_iInter fun c => (st_closed (c1' c) (c2' c) (φ c A.1)).preimage ((continuous_apply c).comp (continuous_fst.comp continuous_subtype_val))
      · have e : f A = ∅ := by ext q; simp [f, hu]
        rw [e]; exact isClosed_empty
    · refine ContinuousOn.congr (f := fun q : {q : (∀ c, E' c) × ℂ | 0 < q.2.re} => S A.1 q.1) ((hS A.1 A.2).comp continuous_subtype_val).continuousOn fun q hq => ?_
      exact heq A.1 A.2 hq.1 q.1 q.2 hq.2
  · obtain ⟨-, k1, k2, k3, k4⟩ := hpt _ (a1 fun c => p c z) (a2 _) (fun c => p c z, ⟨P.psi z u, Y z⟩) hz (a3 _)
    exact hinj _ _ k1 hz k2 k3 k4

end Abs

end FANVM

end

section

namespace FANVM

open STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open TUBE (WallF Vx)

open LINKM (Star ph FACETS)

open FUSSLINK (em pcs pchi Comps)

open ORTHM (IsFramem)

open HREALM (IsRealFormm)

open SOLM (IsSolm)

open COVERM (TV TV_ap)

open ODDEND (real_sum)

attribute [local instance] FUSSLINK.setFin

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

include hF hW in
/-- the link of `g v_i` with all components -/
theorem lnkF_ok (g : W) : LnkF (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (lnk χ hm2 hP hs i κ τ g) (ph cs i κ τ g) := by
  classical
  have hm : 1 ≤ m := by omega
  refine ⟨lnk_ok hM χ hm2 hst hP hs hF hW g, lnk_ok_dual hM χ hm2 hst hP hs hF hW g, fun A hA hu c d hcd x hx y hy => ?_, fun A hA hu a ha hau => lnk_sur hM χ hm2 hst hP hs hF hA hu ha hau⟩
  obtain ⟨F, h1, h2⟩ := (hF g).1.surjOn ⟨(mem_Fs hM χ hm hst).1 hA, hu⟩
  exact ph_dis hM χ hm2 hst hP hs hF hW h1 hcd (by rw [← lnk_star χ hm2 hP hs hF h1 h2 c]; exact hx) (by rw [← lnk_star χ hm2 hP hs hF h1 h2 d]; exact hy)

theorem ptm (g : W) : PtM (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (lnk χ hm2 hP hs i κ τ g) (ph cs i κ τ g) (pz hM χ hm2 hst hP hs hF hW g) :=
  ⟨pz_cont hM χ hm2 hst hP hs hF hW g, fun c => (Classical.choose_spec (fanv (lnk_ok hM χ hm2 hst hP hs hF hW g c) (crd_all hM χ hm2 hst).1 (crd_all hM χ hm2 hst).2.1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1)).2⟩

theorem fibre (g : W) : ∃ (y : (B →₀ ℝ) × (B →₀ ℝ) → ℂ) (s : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ → (B →₀ ℝ) × (B →₀ ℝ)),
    ContinuousOn y {z | 0 < psiV χ st m z (LINKM.vt χ st m i g)} ∧
    (∀ z, 0 < psiV χ st m z (LINKM.vt χ st m i g) → (y z).re = psiV χ st m z (LINKM.vt χ st m i g) ∧
      ∀ A A', (PP).At z A A' → (PP).QA A z (LINKM.vt χ st m i g) = y z + Complex.I * tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (ph cs i κ τ g) A fun c => pz hM χ hm2 hst hP hs hF hW g c z) ∧
    (∀ A, Continuous (tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (ph cs i κ τ g) A) ∧ tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (ph cs i κ τ g) A 0 = 0) ∧
    ContinuousOn s {q | 0 < q.2.re} ∧
    (∀ q, 0 < q.2.re → 0 < psiV χ st m (s q) (LINKM.vt χ st m i g) ∧ (∀ c, pz hM χ hm2 hst hP hs hF hW g c (s q) = q.1 c) ∧ y (s q) = q.2) ∧
    ∀ z, 0 < psiV χ st m z (LINKM.vt χ st m i g) → s (fun c => pz hM χ hm2 hst hP hs hF hW g c z, y z) = z := by
  classical
  have L := lnkF_ok hM χ hm2 hst hP hs hF hW g
  have hp := ptm hM χ hm2 hst hP hs hF hW g
  have c1 := (crd_all hM χ hm2 hst).1
  have c2 := (crd_all hM χ hm2 hst).2.1
  have c1' := fun c => (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1
  have c2' := fun c => (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1
  obtain ⟨Y, hY1, hY2⟩ := fib L hp c1 c2 c2'
  have hne : ∃ A ∈ (PP).F, LINKM.vt χ st m i g ∈ A := by
    obtain ⟨F, hFF⟩ : ∃ F : ∀ c, Set (Vx (P c)), ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m := by
      have : ∀ c, ∃ F, F ∈ Fcs (pchi χ (P c)) (s' c) m := fun c => by
        obtain ⟨A, B', h⟩ := (QQ c).at_ex 0
        exact ⟨_, (mem_Fs (hP.irr c) (pchi χ (P c)) (by omega) (hs c)).1 ((QQ c).lkF h.1).1⟩
      choose F hF' using this; exact ⟨F, hF'⟩
    obtain ⟨h1, h2⟩ := (hF g).1.mapsTo hFF
    obtain ⟨A, hA⟩ := fin_of hM χ hst h1 (by omega)
    exact ⟨A, (mem_Fs hM χ (by omega) hst).2 (hA ▸ h1), by rw [← Finset.mem_coe, hA]; exact h2⟩
  obtain ⟨s, s1, s2, s3⟩ := prod_chart L hp c1 c2 c1' c2' hY1 hY2 hne
  refine ⟨fun z => ((psiV χ st m z (LINKM.vt χ st m i g) : ℝ) : ℂ) + ((Y z : ℝ) : ℂ) * Complex.I, s, ?_, fun z hz => ⟨by simp, fun A A' h => ?_⟩, fun A => ⟨tA_cont c2' A, tA_zero A⟩, s1, fun q hq => ?_, fun z hz => ?_⟩
  · exact (Complex.continuous_ofReal.comp (c1 _)).continuousOn.add ((Complex.continuous_ofReal.comp_continuousOn hY1).mul continuousOn_const)
  · unfold PM.QA; rw [hY2 z hz A A' h]
    show ((psiV χ st m z (LINKM.vt χ st m i g) : ℝ) : ℂ) + _ = _
    push_cast; ring
  · obtain ⟨k1, k2, k3, k4⟩ := s2 q hq
    refine ⟨k1, k2, ?_⟩
    have k3 : psiV χ st m (s q) (LINKM.vt χ st m i g) = q.2.re := k3
    simp only [k3, k4, Complex.re_add_im]
  · have e : ((psiV χ st m z (LINKM.vt χ st m i g) : ℝ) : ℂ) + ((Y z : ℝ) : ℂ) * Complex.I = ⟨psiV χ st m z (LINKM.vt χ st m i g), Y z⟩ := by apply Complex.ext <;> simp
    simp only [e]; exact s3 z hz

end Conc

end FANVM

end

section

namespace FANVM

open FLATCHARTS Topology Filter

section Abs

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E}

/-- **a move along a ray of the first copy**, `s ≥ - ψ_a(z)`: the same cones, only `ψ_a` changes, by `s` -/
theorem move1 {A B : Finset X} {z : E} (h : P.At z A B) {a : X} (ha : a ∈ A) {t : ℝ} (ht : -P.psi z a ≤ t) :
    P.At (z + t • P.r1 a) A B ∧ (∀ v, P.psi (z + t • P.r1 a) v = P.psi z v + if v = a then t else 0) ∧ ∀ v, P.phi (z + t • P.r1 a) v = P.phi z v := by
  classical
  let q : X → ℝ := fun v => P.psi z v + if v = a then t else 0
  have hq : ∀ v, 0 ≤ q v := fun v => by
    simp only [q]; split_ifs with h1
    · rw [h1]; linarith
    · rw [add_zero]; exact P.psi0 z v
  have hq0 : ∀ v, v ∉ A → q v = 0 := fun v hv => by simp only [q]; rw [h.2.1 v hv, ite_eq_right (fun e : v = a => hv (by rw [e]; exact ha)), add_zero]
  have e : z + t • P.r1 a = ∑ v ∈ A, q v • P.r1 v + ∑ v ∈ B, P.phi z v • P.r2 v := by
    conv_lhs => rw [h.eq]
    simp only [q, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', ha, ite_true]
    abel
  obtain ⟨h1, h2⟩ := P.uni h.1 q (P.phi z) hq (P.phi0 z) hq0 h.2.2 _ e
  exact ⟨⟨h.1, fun v hv => by rw [h1]; exact hq0 v hv, fun v hv => by rw [h2]; exact h.2.2 v hv⟩, fun v => by rw [h1], fun v => by rw [h2]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X' E' : ι → Type} [∀ c, LinearOrder (X' c)] [∀ c, AddCommGroup (E' c)] [∀ c, Module ℝ (E' c)]

variable {P' : ∀ c, PM (X' c) (E' c)} {u : X} {κ : ∀ c, X' c → X}

end Abs

end FANVM

end

section

namespace FANVM

open STARM

open Topology Filter

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP HOLM

open TUBE (WallF Vx)

open LINKM (Star ph FACETS)

open FUSSLINK (em pcs pchi Comps)

open ORTHM (IsFramem)

open HREALM (IsRealFormm)

open SOLM (IsSolm)

open COVERM (TV TV_ap)

open ODDEND (real_sum)

attribute [local instance] FUSSLINK.setFin

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

open Classical in
theorem ch_eq {p q : ℝ → Prop} (e : p = q) : (if h : ∃ r, p r then h.choose else 0 : ℝ) = if h : ∃ r, q r then h.choose else 0 := by subst e; rfl

section Act

variable {B' W' : Type} [Fintype B'] [DecidableEq B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W'}

theorem isCf_W (χ' : Bicolouring cs') {st' : B' → B'} (w : W') {δ : ℤ} {A : Set (Set ((ℤ × B') × (B' →₀ ℝ)))} {a b : Set ((ℤ × B') × (B' →₀ ℝ))} {x : ℝ} (h : IsCf χ' st' m δ A a b x) : IsCf χ' st' m δ (Wa cs' w '' A) (Wa cs' w a) (Wa cs' w b) x := by
  obtain ⟨C, y, f, h1, e, he, z, y', h2, rfl, rfl, h3, h4, G, h5, h6⟩ := h
  exact ⟨C, _, _, fct_W χ' w h1, e, he, z, F16.CoxeterSystem.geometricRepresentation cs' w y', h2, Wa_cl χ' w _ _, Wa_cl χ' w _ _, h3, h4, G, h5, h6⟩

/-- the matrix entries do not see `W`, for ALL second members -/
theorem gV_all (χ' : Bicolouring cs') {st' : B' → B'} (w : W') (A : Set (Set ((ℤ × B') × (B' →₀ ℝ)))) (a b : Set ((ℤ × B') × (B' →₀ ℝ))) : gV χ' st' m (Wa cs' w '' A) (Wa cs' w a) (Wa cs' w b) = gV χ' st' m A a b := by
  have inv' : ∀ v : Set ((ℤ × B') × (B' →₀ ℝ)), Wa cs' w⁻¹ (Wa cs' w v) = v := fun v => by have := Wa_inv (cs := cs') w⁻¹ v; rwa [inv_inv] at this
  have e : (fun x => IsCf χ' st' m (1 - Lp χ' m) (Wa cs' w '' A) (Wa cs' w a) (Wa cs' w b) x) = fun x => IsCf χ' st' m (1 - Lp χ' m) A a b x := by
    funext x
    refine propext ⟨fun h => ?_, isCf_W χ' w⟩
    have h1 := isCf_W χ' w⁻¹ h
    rw [inv', inv', Set.image_image] at h1
    simpa only [inv', Set.image_id'] using h1
  unfold gV cf
  exact ch_eq e

variable (hM' : IsIrreducible M') (χ' : Bicolouring cs') {st' : B' → B'} (hst' : ∀ i, F16.CoxeterSystem.geometricRepresentation cs' (Fw χ' χ'.order) (simpleRoot i) = -simpleRoot (st' i))

theorem WF_F (w : W') {A : Finset (Set ((ℤ × B') × (B' →₀ ℝ)))} (hA : A ∈ (MP hM' χ' hm2 hst').F) : WF cs' w A ∈ (MP hM' χ' hm2 hst').F := by
  refine (mem_Fs hM' χ' (by omega) hst').2 ?_
  unfold WF; rw [Finset.coe_image]; exact fcs_W χ' w ((mem_Fs hM' χ' (by omega) hst').1 hA)

theorem WF_V (w : W') {b : Set ((ℤ × B') × (B' →₀ ℝ))} (hb : b ∈ (MP hM' χ' hm2 hst').V) : Wa cs' w b ∈ (MP hM' χ' hm2 hst').V := by
  obtain ⟨A, h1, h2⟩ := Finset.mem_biUnion.1 hb
  exact PM.sub_V (WF_F hm2 hM' χ' hst' w h1) (Finset.mem_image_of_mem _ h2)

include hM' hm2 hst' in
/-- the coordinate functions of the second copy under `W` -/
theorem phi_W (w : W') (z : (B' →₀ ℝ) × (B' →₀ ℝ)) (b : Set ((ℤ × B') × (B' →₀ ℝ))) : phiV χ' st' m (FUSSRAY.wL cs' w z) (Wa cs' w b) = phiV χ' st' m z b := by
  obtain ⟨A, C, h⟩ := (MP hM' χ' hm2 hst').at_ex z
  obtain ⟨t1, -, t2⟩ := tr_W hM' χ' hm2 hst' w h
  by_cases hb : b ∈ C
  · exact (t2 b hb).1
  · refine (t1.2.2 _ fun h' => hb ?_).trans (h.2.2 _ hb).symm
    obtain ⟨b', h1, h2⟩ := Finset.mem_image.1 h'
    exact Wa_inj w h2 ▸ h1

end Act

section Stab

variable {w : W} {u : ∀ c, F13.parabolic cs (P c)} (hfix : ρ cs w (TWM.fundW M i) = TWM.fundW M i) (hu : LINKM.Pts cs w u)

include hfix hu in
theorem ph_n (g : W) (c : Fin r) (x : Vx (P c)) : Wa cs (g * w * g⁻¹) (ph cs i κ τ g c x) = ph cs i κ τ g c (Wa (pcs cs (P c)) (u c) x) := by
  rw [← LINKM.ph_W hfix hu g c x]
  unfold ph Wa
  rw [Set.image_image]
  refine Set.image_congr fun q _ => ?_
  unfold LINKM.pm; dsimp only
  rw [← rho_mul, inv_mul_cancel_right]

include hfix in
theorem vt_n (g : W) : Wa cs (g * w * g⁻¹) (LINKM.vt χ st m i g) = LINKM.vt χ st m i g := by
  unfold LINKM.vt
  rw [Wa_cl, ← rho_mul, inv_mul_cancel_right, rho_mul, hfix]

include hfix hu in
theorem lnk_n (g : W) (c : Fin r) (A : Finset Cl) : lnk χ hm2 hP hs i κ τ g c (WF cs (g * w * g⁻¹) A) = WF (pcs cs (P c)) (u c) (lnk χ hm2 hP hs i κ τ g c A) := by
  classical
  ext v
  unfold lnk WF
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨h1, a, ha, h2⟩
    have hv : Wa (pcs cs (P c)) (u c) (Wa (pcs cs (P c)) (u c)⁻¹ v) = v := Wa_inv _ _
    refine ⟨Wa (pcs cs (P c)) (u c)⁻¹ v, ⟨WF_V hm2 (hP.irr c) (pchi χ (P c)) (hs c) _ h1, ?_⟩, hv⟩
    have : Wa cs (g * w * g⁻¹) (ph cs i κ τ g c (Wa (pcs cs (P c)) (u c)⁻¹ v)) = Wa cs (g * w * g⁻¹) a := by rw [ph_n hfix hu, hv, h2]
    rw [Wa_inj _ this]; exact ha
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨WF_V hm2 (hP.irr c) (pchi χ (P c)) (hs c) _ h1, _, h2, ph_n hfix hu g c x⟩

include hfix hu in
/-- **INVARIANCE OF THE POINT MAPS**: `w' = g w g⁻¹` fixes `g v_i`, `u_c` are the parts of `w`; then `ψ_v(w' z) = ψ_v(z)` and `p_c(w' z) = u_c p_c(z)` -/
theorem pz_n (g : W) {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (LINKM.vt χ st m i g)) :
    psiV χ st m (FUSSRAY.wL cs (g * w * g⁻¹) z) (LINKM.vt χ st m i g) = psiV χ st m z (LINKM.vt χ st m i g) ∧
      ∀ c, pz hM χ hm2 hst hP hs hF hW g c (FUSSRAY.wL cs (g * w * g⁻¹) z) = FUSSRAY.wL (pcs cs (P c)) (u c) (pz hM χ hm2 hst hP hs hF hW g c z) := by
  obtain ⟨A, C, h⟩ := (PP).at_ex z
  obtain ⟨t1, t2, -⟩ := tr_W hM χ hm2 hst (g * w * g⁻¹) h
  have huA : LINKM.vt χ st m i g ∈ A := by by_contra hn; exact hz.ne' (h.2.1 _ hn)
  have e1 := (t2 _ huA).1
  rw [vt_n χ hfix g] at e1
  have e1 : psiV χ st m (FUSSRAY.wL cs (g * w * g⁻¹) z) (LINKM.vt χ st m i g) = psiV χ st m z (LINKM.vt χ st m i g) := e1
  refine ⟨e1, fun c => ?_⟩
  obtain ⟨-, ⟨⟨B', b1⟩, b2⟩, -⟩ := (ptm hM χ hm2 hst hP hs hF hW g).rl c z hz A C h
  obtain ⟨r1, r2, -⟩ := tr_W (hP.irr c) (pchi χ (P c)) hm2 (hs c) (u c) b1
  refine (((ptm hM χ hm2 hst hP hs hF hW g).rl c _ (by rw [show (PP).psi _ _ = _ from e1]; exact hz) _ _ t1).2.2 _ ⟨⟨WF (pcs cs (P c)) (u c) B', ?_⟩, fun x hx => ?_⟩).symm
  · rw [lnk_n χ hm2 hP hs hfix hu]; exact r1
  · rw [lnk_n χ hm2 hP hs hfix hu] at hx ⊢
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    have hA : ph cs i κ τ g c x0 ∈ A := (Finset.mem_filter.1 hx0).2
    rw [(r2 x0 hx0).1, (r2 x0 hx0).2, ← ph_n hfix hu, (t2 _ hA).1, (t2 _ hA).2]
    exact b2 x0 hx0

include hfix hu in
/-- **INVARIANCE OF `t_A`**, at every point of the product of the smaller fans -/
theorem tA_n (g : W) (A : Finset Cl) (q : ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) :
    tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (ph cs i κ τ g) (WF cs (g * w * g⁻¹) A) (fun c => FUSSRAY.wL (pcs cs (P c)) (u c) (q c)) =
      tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (ph cs i κ τ g) A q := by
  classical
  unfold tA
  refine Finset.sum_congr rfl fun c _ => ?_
  symm
  refine Finset.sum_bij (fun b _ => Wa (pcs cs (P c)) (u c) b) (fun b hb => WF_V hm2 (hP.irr c) (pchi χ (P c)) (hs c) _ hb) (fun b _ b' _ e => Wa_inj _ e) (fun b hb => ?_) fun b hb => ?_
  · exact ⟨Wa (pcs cs (P c)) (u c)⁻¹ b, WF_V hm2 (hP.irr c) (pchi χ (P c)) (hs c) _ hb, Wa_inv _ _⟩
  · congr 1
    · have := gV_all (m := m) χ (st' := st) (g * w * g⁻¹) (A : Set Cl) (LINKM.vt χ st m i g) (ph cs i κ τ g c b)
      rw [vt_n χ hfix g, ph_n hfix hu] at this
      refine Eq.trans this.symm ?_
      show gV χ st m _ _ _ = gV χ st m ((A.image (Wa cs (g * w * g⁻¹)) : Finset Cl) : Set Cl) _ _
      rw [Finset.coe_image]
    · exact (phi_W hm2 (hP.irr c) (pchi χ (P c)) (hs c) (u c) (q c) b).symm

include hfix hu in
/-- **INVARIANCE OF THE FIBRE COORDINATE**: each `y` with `Q^A_v = y + i t_A(p)` for all facets has `y(w' z) = y(z)` -/
theorem y_n (g : W) {y : (B →₀ ℝ) × (B →₀ ℝ) → ℂ}
    (hy : ∀ z, 0 < psiV χ st m z (LINKM.vt χ st m i g) → ∀ A A', (PP).At z A A' → (PP).QA A z (LINKM.vt χ st m i g) =
      y z + Complex.I * tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) PP (fun c => QQ c) (LINKM.vt χ st m i g) (ph cs i κ τ g) A fun c => pz hM χ hm2 hst hP hs hF hW g c z)
    {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (LINKM.vt χ st m i g)) : y (FUSSRAY.wL cs (g * w * g⁻¹) z) = y z := by
  obtain ⟨A, C, h⟩ := (PP).at_ex z
  obtain ⟨t1, t2, -⟩ := tr_W hM χ hm2 hst (g * w * g⁻¹) h
  have huA : LINKM.vt χ st m i g ∈ A := by by_contra hn; exact hz.ne' (h.2.1 _ hn)
  obtain ⟨e1, e2⟩ := pz_n hM χ hm2 hst hP hs hF hW hfix hu g hz
  have k1 := hy z hz A C h
  have k2 := hy _ (by rw [e1]; exact hz) _ _ t1
  simp only [e2] at k2
  rw [tA_n hM χ hm2 hst hP hs hfix hu g A fun c => pz hM χ hm2 hst hP hs hF hW g c z] at k2
  have k3 : (PP).QA (WF cs (g * w * g⁻¹) A) (FUSSRAY.wL cs (g * w * g⁻¹) z) (LINKM.vt χ st m i g) = (PP).QA A z (LINKM.vt χ st m i g) := by
    obtain ⟨a1, a2⟩ := t2 _ huA
    rw [vt_n χ hfix g] at a1 a2
    unfold PM.QA; rw [a1, a2]
  rw [k3, k1] at k2
  exact (add_right_cancel k2).symm

end Stab

end Conc

end FANVM

end
