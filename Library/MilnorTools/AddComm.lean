/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.JointCard
public import Library.MilnorTools.DehnSommerville
public import Library.ParkingComplex.Step73.RootApi
public import Library.MilnorTools.FctFaBridge

@[expose] public section

/-!
# Two complements of a partial cluster with a negative bracket are consecutive

HAND PROOF. Places are pairs of a time and a node; a place `p` has the vector `l_p` (`lv`), the dual vector `dv p`, and the bracket `bk p q = (dv p, l_q)`. Let `P` be a compatible set. (1) `EE` is the form `E(u, v) = (u - γu, v)`, with `γ` the Coxeter element, so `E(l_p, v) = (dv p, v)`. If `E(v, v) = 0`, then `(γv, γv) = (v, v)` gives `|v - γv|² = 0`; as `γ` has no fixed vector, `v = 0` (`EE_zero`). (2) `red_ex`: for a place `p` compatible with `P` there is a reduction `r`: `(dv y, r) = 0` for each `y` of `P` in the window, and `l_p - r` is in the span of the `l_y` with `y` later than `p`. The matrix of the linear equations for the later `y` is injective by (1) and because the `l_y` are linearly independent, so there is a solution; for the earlier `y` the equations are true because all the brackets are 0 by compatibility. (3) `red_key`: for `p` not later than `q` the reductions satisfy `E(r_p, r_q) = bk p q`, because the correction terms are orthogonal by (2) and by compatibility. (4) `red_rel`: a linear relation between three vectors `l` modulo the span of `P` is a relation of their reductions, because the only vector in the span that is orthogonal to all `dv y` is 0, by (1). (5) `nxtN`: let `x'` be the next complement after `x`, let `z` be a complement at most `h` later than `x`, and let `bk x z < 0`. If `x'` is not before `z`, then `x' = z`, because there is no complement between `x` and `x'`. If `x'` is before `z`, the exchange relation says that `l_x + l_(x')` is in the span of `P`, so `r_(x') = -r_x` by (4), and by (3) `bk x' z = -bk x z > 0`. But such a bracket is at most 0 (`bk_np`), a contradiction. (6) `edge`: the next complement exists by the flips of a cluster (`nx_ex`), so (5) says that the flip goes from `p` to `q`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

namespace CUT

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

section Basic

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

noncomputable def EE : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := (ip M).comp (LinearMap.id - ρ cs gg)

theorem EE_ap (u v : V) : EE χ u v = ip M (u - ρ cs gg u) v := rfl

include hM in
theorem EE_l {x : ℤ × B} (hx : IsPl χ x) (v : V) : EE χ (lv χ x) v = ip M (dv χ x) v := by rw [EE_ap, dl hM χ hx]

include hM hm hst in
theorem EE_zero {v : V} (h : EE χ v v = 0) : v = 0 := by
  by_contra hv
  have h1 : v - ρ cs gg v ≠ 0 := fun h1 => hv (gam_inj hM χ hm hst (by rw [h1, map_zero, sub_zero]))
  have h2 := ip_pos cs h1
  rw [EE_ap] at h
  have h3 : ip M (ρ cs gg v) (ρ cs gg v) = ip M v v := ip_rho cs _ _ _
  have h4 : ip M v (ρ cs gg v) = ip M (ρ cs gg v) v := ip_symm _ _
  simp only [map_sub, LinearMap.sub_apply] at h h2
  linarith

/-- `p` is a place that is not in `P` and is compatible with `P` -/
def Fr (χ : Bicolouring cs) (st : B → B) (m : ℕ) (P : Set (ℤ × B)) (p : ℤ × B) : Prop := p ∉ P ∧ ∃ E, IsPC χ st m E ∧ P ⊆ E ∧ p ∈ E

variable {P : Set (ℤ × B)}

theorem fr_pl {p : ℤ × B} (h : Fr χ st m P p) : IsPl χ p := by obtain ⟨-, E, h1, -, h2⟩ := h; exact h1.pl p h2

include hM in
theorem fr_hi {p y : ℤ × B} (h : Fr χ st m P p) (hy : y ∈ P) (h0 : p.1 ≤ y.1) (h1 : y.1 ≤ p.1 + LL - 1) : bk χ p y = 0 := by
  obtain ⟨h2, E, h3, h4, h5⟩ := h
  exact cp0 hM χ h3 (h4 hy) h5 (fun e => h2 (e ▸ hy)) (by omega) (by omega)

include hM in
theorem fr_lo {p y : ℤ × B} (h : Fr χ st m P p) (hy : y ∈ P) (h0 : y.1 ≤ p.1) (h1 : p.1 ≤ y.1 + LL - 1) : bk χ y p = 0 := by
  obtain ⟨h2, E, h3, h4, h5⟩ := h
  exact cp0 hM χ h3 h5 (h4 hy) (fun e => h2 (e ▸ hy)) (by omega) (by omega)

/-- `r` is the reduction of `l_p` modulo `P`, in the window that starts at `u` -/
structure Red (χ : Bicolouring cs) (m : ℕ) (P : Set (ℤ × B)) (u : ℤ) (p : ℤ × B) (r : V) : Prop where
  ort : ∀ y ∈ Wn χ m P u, ip M (dv χ y) r = 0
  spn : lv χ p - r ∈ Submodule.span ℝ (lv χ '' {y | y ∈ Wn χ m P u ∧ p.1 < y.1})

/-- the span of the vectors `l_y` of the lifts of `P` in the window -/
noncomputable def Sp (χ : Bicolouring cs) (m : ℕ) (P : Set (ℤ × B)) (u : ℤ) : Submodule ℝ V := Submodule.span ℝ (lv χ '' {y | y ∈ Wn χ m P u})

theorem red_sp {u : ℤ} {p : ℤ × B} {r : V} (h : Red χ m P u p r) : lv χ p - r ∈ Sp χ m P u :=
  by
  refine Submodule.span_mono ?_ h.spn
  rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hy.1, rfl⟩

include hM in
theorem EE_sp (hP : IsPC χ st m P) {u : ℤ} {q v : V} (hq : ∀ y ∈ Wn χ m P u, ip M (dv χ y) q = 0) (hv : v ∈ Sp χ m P u) : EE χ v q = 0 := by
  have h : Sp χ m P u ≤ LinearMap.ker ((EE χ).flip q) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hP.pl y ((mem_Wn χ).1 hy).1
    show EE χ (lv χ y) q = 0
    rw [EE_l hM χ h1]; exact hq y hy
  exact h hv

include hM hm hst in
theorem sp_zero (hP : IsPC χ st m P) {u : ℤ} {v : V} (hv : v ∈ Sp χ m P u) (h : ∀ y ∈ Wn χ m P u, ip M (dv χ y) v = 0) : v = 0 :=
  EE_zero hM χ hm hst (EE_sp hM χ hP h hv)

include hM hm hst in
theorem red_ex (hP : IsPC χ st m P) {u : ℤ} {p : ℤ × B} (hp : Fr χ st m P p) (h0 : u ≤ p.1) (h1 : p.1 ≤ u + LL - 1) : ∃ r, Red χ m P u p r := by
  classical
  set S := (Wn χ m P u).filter fun y => p.1 < y.1 with hS
  have hSm : ∀ y, y ∈ S ↔ y ∈ Wn χ m P u ∧ p.1 < y.1 := fun y => by rw [hS, Finset.mem_filter]
  have hC := (Cmp_def χ).1 (Wn_Cmp hM χ hP u)
  have hCS : Cmp χ m u S := (Cmp_def χ).2 ⟨fun x hx => hC.1 x ((hSm x).1 hx).1, fun x hx y hy => hC.2 x ((hSm x).1 hx).1 y ((hSm y).1 hy).1⟩
  let T : (S → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun y => (ip M (dv χ y.1)).comp (∑ z : S, (LinearMap.proj z).smulRight (lv χ z.1))
  have hT : ∀ c y, T c y = ip M (dv χ y.1) (∑ z : S, c z • lv χ z.1) := fun c y => by
    simp [T]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h2 : ∀ y : S, ip M (dv χ y.1) (∑ z : S, c z • lv χ z.1) = 0 := fun y => by rw [← hT, hc]; rfl
    have h3 : ∑ z : S, c z • lv χ z.1 = 0 := by
      refine EE_zero hM χ hm hst ?_
      have h5 : ∀ v : V, EE χ (∑ z : S, c z • lv χ z.1) v = ∑ z : S, EE χ (c z • lv χ z.1) v := fun v => by rw [map_sum, LinearMap.sum_apply]
      rw [h5]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [map_smul, LinearMap.smul_apply, EE_l hM χ (hCS.1 y.1 y.2).1, h2, smul_zero]
    have h4 := (Fintype.linearIndependent_iff.1 (l_li hM χ hCS)) c h3
    exact funext h4
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.1 hinj) fun y => ip M (dv χ y.1) (lv χ p)
  have hc' : ∀ y ∈ S, ip M (dv χ y) (∑ z : S, c z • lv χ z.1) = bk χ y p := fun y hy => by
    rw [← hT c ⟨y, hy⟩, hc]; rfl
  refine ⟨lv χ p - ∑ z : S, c z • lv χ z.1, fun y hy => ?_, ?_⟩
  · rw [map_sub, sub_eq_zero]
    by_cases h : p.1 < y.1
    · exact (hc' y ((hSm y).2 ⟨hy, h⟩)).symm
    · have hy' := (mem_Wn χ).1 hy
      have h2 := fr_lo hM χ hp hy'.1 (by omega) (by omega)
      unfold bk at h2
      rw [h2, map_sum]
      symm
      refine Finset.sum_eq_zero fun z _ => ?_
      have hz := (hSm z.1).1 z.2
      have h3 := hC.2 y hy z.1 hz.1 (fun e => h (e ▸ hz.2)) (by omega)
      unfold bk at h3
      rw [map_smul, h3, smul_zero]
  · rw [sub_sub_cancel]
    exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z.1, (hSm z.1).1 z.2, rfl⟩)

include hM in
/-- KEY FORMULA -/
theorem red_key (hP : IsPC χ st m P) {u : ℤ} {p q : ℤ × B} {r r' : V} (hp : Fr χ st m P p) (h : Red χ m P u p r) (h' : Red χ m P u q r') (h0 : u ≤ p.1) (h1 : p.1 ≤ q.1) :
    EE χ r r' = bk χ p q := by
  have h2 := EE_sp hM χ hP h'.ort (red_sp χ h)
  have h3 : EE χ (lv χ p) (lv χ q - r') = 0 := by
    have h4 : Submodule.span ℝ (lv χ '' {y | y ∈ Wn χ m P u ∧ q.1 < y.1}) ≤ LinearMap.ker (EE χ (lv χ p)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      have h5 := (mem_Wn χ).1 hy.1
      show EE χ (lv χ p) (lv χ y) = 0
      rw [EE_l hM χ (fr_pl χ hp)]
      exact fr_hi hM χ hp h5.1 (by have := hy.2; omega) (by omega)
    exact h4 h'.spn
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h2
  rw [map_sub, sub_eq_zero] at h3
  rw [← h2, ← h3, EE_l hM χ (fr_pl χ hp)]; rfl

end Basic

section Basic

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {P : Set (ℤ × B)}

theorem sub_add (P : Set (ℤ × B)) (x : ℤ × B) : P ⊆ Add χ st m P x := Set.subset_union_left

include hM hst in
theorem nsl (hP : IsPC χ st m P) {x y : ℤ × B} (hx : x ∉ P) (hy : y ∈ P) : ¬ SL χ st m x y := fun h => by
  obtain ⟨k, hk⟩ := SL_symm hM χ hst h
  exact hx (hk ▸ hP.sh y hy k)

include hM hst in
theorem rem_add (hP : IsPC χ st m P) {x : ℤ × B} (hx : x ∉ P) : Rem χ st m (Add χ st m P x) x = P := by
  ext y; constructor
  · rintro ⟨h | h, h'⟩; exacts [h, absurd h h']
  · intro h; exact ⟨Or.inl h, nsl hM χ hst hP hx h⟩

theorem fr_of {Q : Set (ℤ × B)} (hQ : IsPC χ st m Q) (h : P ⊆ Q) {p : ℤ × B} (hp : p ∈ Q) (hp' : p ∉ P) : Fr χ st m P p := ⟨hp', Q, hQ, h, hp⟩

theorem ort_lin {S : Finset (ℤ × B)} {r₁ r₂ r₃ : V} (h1 : ∀ y ∈ S, ip M (dv χ y) r₁ = 0) (h2 : ∀ y ∈ S, ip M (dv χ y) r₂ = 0) (h3 : ∀ y ∈ S, ip M (dv χ y) r₃ = 0) (a b : ℝ) :
    ∀ y ∈ S, ip M (dv χ y) (r₁ - a • r₂ - b • r₃) = 0 := fun y hy => by
  simp only [map_sub, map_smul, h1 y hy, h2 y hy, h3 y hy, smul_zero, sub_zero]

include hM hm hst in
/-- a relation modulo the span of `P` is a relation of the reductions -/
theorem red_rel (hP : IsPC χ st m P) {u : ℤ} {l₁ l₂ l₃ r₁ r₂ r₃ : V} {a b : ℝ} (h1 : ∀ y ∈ Wn χ m P u, ip M (dv χ y) r₁ = 0) (h2 : ∀ y ∈ Wn χ m P u, ip M (dv χ y) r₂ = 0)
    (h3 : ∀ y ∈ Wn χ m P u, ip M (dv χ y) r₃ = 0) (h1' : l₁ - r₁ ∈ Sp χ m P u) (h2' : l₂ - r₂ ∈ Sp χ m P u) (h3' : l₃ - r₃ ∈ Sp χ m P u) (h : l₁ - a • l₂ - b • l₃ ∈ Sp χ m P u) :
    r₁ = a • r₂ + b • r₃ := by
  have h4 : r₁ - a • r₂ - b • r₃ ∈ Sp χ m P u := by
    have := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ h h1') (Submodule.smul_mem _ a h2')) (Submodule.smul_mem _ b h3')
    convert this using 1
    module
  have h5 := sp_zero hM χ hm hst hP h4 (ort_lin χ h1 h2 h3 a b)
  rw [sub_sub, sub_eq_zero] at h5; exact h5

include hM hm hst in
/-- **LEMMA N.** Two complements of `P` at times at most `h` apart, with a negative bracket, are consecutive. -/
theorem nxtN (hP : IsPC χ st m P) {x z x' : ℤ × B} (hx : x ∉ P) (hz : z ∉ P) (hx' : x' ∉ P) (cz : IsCl χ st m (Add χ st m P z)) (nx : Nxt χ st m P x x')
    (h1 : x.1 < z.1) (h3 : z.1 ≤ x.1 + χ.order) (ha : bk χ x z < 0) : x' = z := by
  have hL := LL_ge hM χ hm
  have hh := PERC.two_h hM χ
  have hlo := nx.lo
  have hhi := nx.hi
  have plz : IsPl χ z := cz.1.pl z (mem_add χ z)
  rcases lt_or_ge x'.1 z.1 with h | h
  swap
  · rcases nx.gap z plz cz h1.le h with e | e
    · rw [e] at h1; omega
    · exact e.symm
  exfalso
  have fx : Fr χ st m P x := fr_of χ nx.cl.1 (sub_add χ P x) (mem_add χ x) hx
  have fz : Fr χ st m P z := fr_of χ cz.1 (sub_add χ P z) (mem_add χ z) hz
  have fx' : Fr χ st m P x' := fr_of χ nx.cl'.1 (sub_add χ P x') (mem_add χ x') hx'
  obtain ⟨rx, Rx⟩ := red_ex hM χ hm hst hP (u := x.1) fx le_rfl (by omega)
  obtain ⟨rz, Rz⟩ := red_ex hM χ hm hst hP (u := x.1) fz (by omega) (by omega)
  obtain ⟨rx', Rx'⟩ := red_ex hM χ hm hst hP (u := x.1) fx' (by omega) (by omega)
  have kxz := red_key hM χ hP fx Rx Rz le_rfl (by omega)
  have ex : rx' = (-1 : ℝ) • rx + (0 : ℝ) • rx := by
    refine red_rel hM χ hm hst hP Rx'.ort Rx.ort Rx.ort (red_sp χ Rx') (red_sp χ Rx) (red_sp χ Rx) ?_
    obtain ⟨κ, h4, -, -, h5⟩ := nx.rel
    have h6 : lv χ x + lv χ x' ∈ Sp χ m P x.1 := by
      rw [h5]
      refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, ?_, rfl⟩)
      obtain ⟨h7, h8, h9⟩ := h4 e he
      exact (mem_Wn χ).2 ⟨h7, by omega, by omega⟩
    convert h6 using 1; module
  have k := red_key hM χ hP fx' Rx' Rz (by omega) h.le
  rw [ex, zero_smul, add_zero, map_smul, LinearMap.smul_apply, kxz, smul_eq_mul] at k
  have := bk_np hM χ nx.pl' plz (by omega) (by omega)
  linarith

end Basic

section Chain

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {P : Set (ℤ × B)}

include hM hm hst in
/-- the next flip of `x` in the cluster `Q + x` -/
theorem nx_ex {Q : Set (ℤ × B)} (hQ : IsPC χ st m Q) {x : ℤ × B} (hx : x ∉ Q) (hD : IsCl χ st m (Add χ st m Q x)) : ∃ x', Nxt χ st m Q x x' ∧ x' ∉ Q := by
  obtain ⟨x', h, -⟩ := (flips hM χ hm hst hD (mem_add χ x)).1
  have h2 := nin hM χ hst hD.1 (mem_add χ x) h.cl'
  rw [rem_add hM χ hst hQ hx] at h h2
  exact ⟨x', h, h2⟩

include hM hm hst in
/-- Lemma N as a statement on the flip -/
theorem edge {Q : Set (ℤ × B)} (hQ : IsPC χ st m Q) {p q : ℤ × B} (hp : p ∉ Q) (hq : q ∉ Q) (cp : IsCl χ st m (Add χ st m Q p)) (cq : IsCl χ st m (Add χ st m Q q))
    (h1 : p.1 < q.1) (h3 : q.1 ≤ p.1 + χ.order) (ha : bk χ p q < 0) : Nxt χ st m Q p q := by
  obtain ⟨x', h, h'⟩ := nx_ex hM χ hm hst hQ hp cp
  rwa [nxtN hM χ hm hst hQ hp hq h' cq h h1 h3 ha] at h

end Chain

end CUT
