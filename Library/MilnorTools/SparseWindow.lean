/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.DualExtCobOnFace
import all Library.MilnorTools.IncidenceInOrder
import all Library.MilnorTools.NonnegOfReducedAppend
import all Library.MilnorTools.ZeroPairingForCompat
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.LabelEqOfDiff
public import Library.MilnorTools.ImageEraseOfInjOn
public import Mathlib
public import Library.MilnorTools.BasisFromLinkCycles
public import Library.MilnorTools.ZeroPairingForCompat
public import Library.MilnorTools.UniqueClusterOfCardEq
public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.TauImageLabels
public import Library.MilnorTools.DualExtCobOnFace
public import Library.ParkingComplex.Step1.Main
public import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Dominance for a residual group, the opposite colouring, and a kernel of dual maps

HAND PROOF. `Residual` is the following situation. `T` and `N` are the fixed and the free labels of a cluster with the vectors `y_a`. For each `x ∈ N` there is a positive root `γ_x` orthogonal to all `y_a`, `a ≠ x`. Each positive root orthogonal to the `y_a`, `a ∈ T`, is a nonnegative combination of the `γ_x`.
(1) `Residual.dom`: with its sign, `y_x` pairs nonnegatively with each such root, by the expansion of the root (`Residual.pair`). `Residual.obtuse`: `(γ_x, γ_a) ≤ 0` for `a ≠ x`; if not, the reflection of `γ_a` in `γ_x` is a root with coefficients of both signs.
(2) `Residual.descend`: let `v` be dominant for the residual group, and let `w` fix the `y_a`, `a ∈ T`. Then `v - w v` is a nonnegative combination of the `γ_x`. Suppose not, and take among all bad `w` one for which `w v` has the largest pairing with a fixed regular dominant vector. If `w v` is not dominant, a reflection of the residual group makes the pairing larger, so the new element is good; the difference is a positive multiple of a residual root, so `w` is good. If `w v` is dominant, take the shortest `u` with `u v = w v`. It maps the walls to positive roots, because if not, a shorter element has the same property. So `u = 1` and `v - w v = 0`.
(3) `Residual.second`: apply (2) to `y_a` with its sign and pair the difference with `y_x`. If the pairing of `y_x` and `w y_a` is that of `y_x` and `y_a`, the coefficient at `γ_x` is 0. Then (1) gives that `γ_x` pairs nonnegatively with `w y_a`, with its sign.
(4) `op`: the opposite colouring has the inverse rotation (`R_op`) and the same order (`op_order`). So a root of the level `p` has the level `h + 1 - p` for the opposite colouring (`lev_op`, by induction on `p`).
(5) `dual_link_kernel`: let `ℤ^ι → ℤ^κ → ℤ^μ` be exact at the middle. A surjection from the dual of `ℤ^ι` to the kernel of `d` that kills the image of the dual of `d` has exactly this image as its kernel. The cokernel of the dual of `d` is isomorphic to this kernel, and a surjective endomorphism of a finitely generated group is injective.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P6DOM
end P6DOM

namespace P6L43B
end P6L43B

namespace P6LF
end P6LF

namespace P6V
end P6V

namespace QGLink
end QGLink

namespace SHL
end SHL

section ModDelD

namespace QGFlats

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- A set of vertices as the name of a block, with any linear well-order. -/
structure Blk (V : Type) where
  /-- The vertices of the base. -/
  s : Finset V

noncomputable instance (V : Type) : LinearOrder (Blk V) := IsWellOrder.linearOrder WellOrderingRel

instance (V : Type) : WellFoundedLT (Blk V) := ⟨fun a => (WellOrderingRel.isWellOrder (α := Blk V)).wf.apply a⟩

end QGFlats

end ModDelD

section ModDelE

namespace QGFlats

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Residual

open Classical

variable (Q : CoxFactor) (m : ℕ)

theorem refl_formula {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (x : Q.B →₀ ℝ) : grp Q (rootRefl Q.cs r) x = x - (2 * bf Q r x) • r := by
  have h := F44.Vert.rootRefl_apply Q.cs hr.1 x
  exact h

theorem bf_sub' (x a b : Q.B →₀ ℝ) : bf Q x (a - b) = bf Q x a - bf Q x b := by
  rw [sub_eq_add_neg, bf_add, bf_neg, sub_eq_add_neg]

theorem bf_sum' {ι : Type*} (s : Finset ι) (f : ι → Q.B →₀ ℝ) (y : Q.B →₀ ℝ) : bf Q y (∑ i ∈ s, f i) = ∑ i ∈ s, bf Q y (f i) := by
  rw [bf_comm, bf_sum]
  exact Finset.sum_congr rfl fun i _ => bf_comm Q _ _

/-- The walls of a cluster at its free labels are a simple system of the residual group: the data used below. -/
structure Residual (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) (ε : (Q.B →₀ ℝ) × ℕ → ℝ) (T N : Finset ((Q.B →₀ ℝ) × ℕ)) (γ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) : Prop where
  pos : ∀ x ∈ N, IsPosRoot Q (γ x)
  perp : ∀ x ∈ N, ∀ a, (a ∈ T ∨ a ∈ N) → a ≠ x → bf Q (γ x) (y a) = 0
  sign : ∀ x ∈ N, 0 < ε x * bf Q (γ x) (y x)
  disj : ∀ x ∈ N, x ∉ T
  cone : ∀ r, IsPosRoot Q r → (∀ a ∈ T, bf Q r (y a) = 0) → ∃ c : (Q.B →₀ ℝ) × ℕ → ℝ, (∀ x ∈ N, 0 ≤ c x) ∧ r = ∑ x ∈ N, c x • γ x

variable {Q} {y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} {ε : (Q.B →₀ ℝ) × ℕ → ℝ} {T N : Finset ((Q.B →₀ ℝ) × ℕ)} {γ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)}

theorem Residual.pair (h : Residual Q y ε T N γ) (c : (Q.B →₀ ℝ) × ℕ → ℝ) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ N) :
    bf Q (∑ a ∈ N, c a • γ a) (y x) = c x * bf Q (γ x) (y x) := by
  rw [bf_sum, Finset.sum_eq_single x]
  · rw [smul_bf]
  · intro a ha hne
    rw [smul_bf, h.perp a ha x (Or.inr hx) hne.symm, mul_zero]
  · exact fun hn => (hn hx).elim

theorem Residual.ne (h : Residual Q y ε T N γ) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ N) : bf Q (γ x) (y x) ≠ 0 := by
  intro h0
  have := h.sign x hx
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this

/-- The vector of a free label, with its sign, is dominant for the residual group. -/
theorem Residual.dom (h : Residual Q y ε T N γ) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ N) {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r)
    (hp : ∀ a ∈ T, bf Q r (y a) = 0) : 0 ≤ bf Q r (ε x • y x) := by
  obtain ⟨c, hc, he⟩ := h.cone r hr hp
  rw [bf_smul, he, h.pair c hx]
  have := mul_nonneg (hc x hx) (h.sign x hx).le
  linarith

/-- Distinct walls make an obtuse angle. -/
theorem Residual.obtuse (h : Residual Q y ε T N γ) {x a : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ N) (ha : a ∈ N) (hne : a ≠ x) : bf Q (γ x) (γ a) ≤ 0 := by
  have hf := refl_formula Q (h.pos x hx) (γ a)
  have hroot := root_grp Q (rootRefl Q.cs (γ x)) (h.pos a ha).1
  rw [hf] at hroot
  have hT : ∀ b ∈ T, bf Q (γ a - (2 * bf Q (γ x) (γ a)) • γ x) (y b) = 0 := by
    intro b hb
    rw [bf_comm, bf_sub', bf_smul, bf_comm Q (y b), bf_comm Q (y b), h.perp a ha b (Or.inl hb) (fun he => h.disj a ha (he ▸ hb)),
      h.perp x hx b (Or.inl hb) (fun he => h.disj x hx (he ▸ hb))]
    simp
  have e1 : bf Q (γ a - (2 * bf Q (γ x) (γ a)) • γ x) (y a) = bf Q (γ a) (y a) := by
    rw [bf_comm, bf_sub', bf_smul, bf_comm Q (y a), bf_comm Q (y a), h.perp x hx a (Or.inr ha) hne]
    ring
  have e2 : bf Q (γ a - (2 * bf Q (γ x) (γ a)) • γ x) (y x) = -(2 * bf Q (γ x) (γ a)) * bf Q (γ x) (y x) := by
    rw [bf_comm, bf_sub', bf_smul, bf_comm Q (y x), bf_comm Q (y x), h.perp a ha x (Or.inr hx) hne.symm]
    ring
  rcases sign_root Q hroot with hr | hr
  · obtain ⟨c, hc, he⟩ := h.cone _ hr hT
    rw [he, h.pair c hx] at e2
    have := mul_right_cancel₀ (h.ne hx) e2
    have := hc x hx
    linarith
  · exfalso
    obtain ⟨c, hc, he⟩ := h.cone _ hr fun b hb => by rw [neg_bf, hT b hb, neg_zero]
    have h1 : bf Q (-(γ a - (2 * bf Q (γ x) (γ a)) • γ x)) (y a) = c a * bf Q (γ a) (y a) := by rw [he, h.pair c ha]
    rw [neg_bf, e1] at h1
    have h2 : c a = -1 := by
      have h3 : (c a + 1) * bf Q (γ a) (y a) = 0 := by rw [add_mul, ← h1]; ring
      have := (mul_eq_zero.1 h3).resolve_right (h.ne ha)
      linarith
    have := hc a ha
    linarith

/-- **DOMINANCE**: a residual dominant vector minus an element of its orbit is a nonnegative combination of the walls. -/
theorem Residual.descend (h : Residual Q y ε T N γ) {v : Q.B →₀ ℝ} (hv : ∀ r, IsPosRoot Q r → (∀ a ∈ T, bf Q r (y a) = 0) → 0 ≤ bf Q r v)
    (w : Q.G) (hw : ∀ a ∈ T, grp Q w (y a) = y a) : ∃ c : (Q.B →₀ ℝ) × ℕ → ℝ, (∀ x ∈ N, 0 ≤ c x) ∧ v - grp Q w v = ∑ x ∈ N, c x • γ x := by
  by_contra hno
  have hfix_inv : ∀ u : Q.G, (∀ a ∈ T, grp Q u (y a) = y a) → ∀ r, (∀ a ∈ T, bf Q r (y a) = 0) → ∀ a ∈ T, bf Q (grp Q u r) (y a) = 0 := by
    intro u hu r hr a ha
    have := bf_grp Q u r (y a)
    rw [hu a ha] at this
    rw [this, hr a ha]
  obtain ⟨w0, ⟨hw0, hno0⟩, hmax⟩ := Set.exists_max_image {u : Q.G | (∀ a ∈ T, grp Q u (y a) = y a) ∧
    ¬ ∃ c : (Q.B →₀ ℝ) × ℕ → ℝ, (∀ x ∈ N, 0 ≤ c x) ∧ v - grp Q u v = ∑ x ∈ N, c x • γ x} (fun u => bf Q (grp Q u v) (v0 Q)) (Set.toFinite _) ⟨w, hw, hno⟩
  by_cases hdom : ∀ r, IsPosRoot Q r → (∀ a ∈ T, bf Q r (y a) = 0) → 0 ≤ bf Q r (grp Q w0 v)
  ·
    obtain ⟨u, ⟨hu, huv⟩, hmin⟩ := Set.exists_min_image {u : Q.G | (∀ a ∈ T, grp Q u (y a) = y a) ∧ grp Q u v = grp Q w0 v} (fun u => Q.cs.length u) (Set.toFinite _)
      ⟨w0, hw0, rfl⟩
    have hk : ∀ x ∈ N, IsPosRoot Q (grp Q u (γ x)) := by
      intro x hx
      by_contra hn
      have hr := (sign_root Q (root_grp Q u (h.pos x hx).1)).resolve_left hn
      have hT : ∀ a ∈ T, bf Q (γ x) (y a) = 0 := fun a ha => h.perp x hx a (Or.inl ha) fun he => h.disj x hx (he ▸ ha)
      have h1 := hdom _ hr fun a ha => by rw [neg_bf, hfix_inv u hu _ hT a ha, neg_zero]
      rw [neg_bf, ← huv, bf_grp] at h1
      have h2 := hv _ (h.pos x hx) hT
      have h3 : bf Q (γ x) v = 0 := by linarith
      have h4 := hmin (u * rootRefl Q.cs (γ x)) ⟨fun a ha => by rw [grp_mul, refl_fix Q (h.pos x hx) (hT a ha), hu a ha], by
        rw [grp_mul, refl_fix Q (h.pos x hx) h3, huv]⟩
      exact absurd (shorter Q u (h.pos x hx) hn) (not_lt.2 h4)
    have hkeep : ∀ r ∈ RP Q (y '' (↑T : Set ((Q.B →₀ ℝ) × ℕ))), IsPosRoot Q r → IsPosRoot Q (grp Q u r) := by
      intro r hr hp
      refine ⟨root_grp Q u hp.1, fun i => ?_⟩
      obtain ⟨c, hc, he⟩ := h.cone r hp fun a ha => hr.2 _ ⟨a, ha, rfl⟩
      rw [he, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg fun x hx => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (hc x hx) ((hk x hx).2 i)
    have hone (t : Q.B →₀ ℝ) : grp Q 1 t = t := geometricRepresentation_one_apply Q.cs t
    refine hno0 ⟨fun _ => 0, fun _ _ => le_rfl, ?_⟩
    rcases coset_min Q _ u hkeep 1 (by rintro _ ⟨a, ha, rfl⟩; rw [hone, hu a ha]) with h1 | h1
    · rw [← huv, ← h1, hone]
      simp
    · rw [CoxeterSystem.length_one] at h1
      exact (Nat.not_lt_zero _ h1).elim
  · push Not at hdom
    obtain ⟨r, hr, hrT, hneg⟩ := hdom
    have hw1 : ∀ a ∈ T, grp Q (rootRefl Q.cs r * w0) (y a) = y a := fun a ha => by rw [grp_mul, hw0 a ha, refl_fix Q hr (hrT a ha)]
    have he : grp Q (rootRefl Q.cs r * w0) v = grp Q w0 v - (2 * bf Q r (grp Q w0 v)) • r := by rw [grp_mul, refl_formula Q hr]
    by_cases hP : ∃ c : (Q.B →₀ ℝ) × ℕ → ℝ, (∀ x ∈ N, 0 ≤ c x) ∧ v - grp Q (rootRefl Q.cs r * w0) v = ∑ x ∈ N, c x • γ x
    · obtain ⟨c, hc, hce⟩ := hP
      obtain ⟨c', hc', hce'⟩ := h.cone r hr hrT
      refine hno0 ⟨fun x => c x + -(2 * bf Q r (grp Q w0 v)) * c' x, fun x hx => add_nonneg (hc x hx) (mul_nonneg (by linarith) (hc' x hx)), ?_⟩
      rw [he] at hce
      have : v - grp Q w0 v = (v - (grp Q w0 v - (2 * bf Q r (grp Q w0 v)) • r)) + (-(2 * bf Q r (grp Q w0 v))) • r := by
        rw [neg_smul]; abel
      rw [this, hce]
      generalize bf Q r (grp Q w0 v) = t
      rw [hce', Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [smul_smul, add_smul]
    · have h1 := hmax _ ⟨hw1, hP⟩
      rw [he, bf_comm, bf_sub', bf_smul, bf_comm Q (v0 Q) r, bf_comm Q (v0 Q)] at h1
      have := mul_pos_of_neg_of_neg hneg (neg_lt_zero.2 (v0_pos Q hr))
      nlinarith [v0_pos Q hr]

/-- The wall of one deleted ray pairs nonnegatively with the other deleted ray, if the two rays have the Gram entry of their weights. -/
theorem Residual.second (h : Residual Q y ε T N γ) {x a : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ N) (ha : a ∈ N) (hne : a ≠ x)
    (w : Q.G) (hw : ∀ b ∈ T, grp Q w (y b) = y b) (hgram : bf Q (y x) (grp Q w (y a)) = bf Q (y x) (y a)) :
    0 ≤ bf Q (γ x) (grp Q w (ε a • y a)) := by
  obtain ⟨c, hc, he⟩ := h.descend (v := ε a • y a) (fun r hr hp => h.dom ha hr hp) w hw
  have h1 : bf Q (∑ b ∈ N, c b • γ b) (y x) = 0 := by
    rw [← he, bf_comm, bf_sub', map_smul, bf_smul, bf_smul, hgram, sub_self]
  rw [h.pair c hx] at h1
  have h2 : c x = 0 := (mul_eq_zero.1 h1).resolve_right (h.ne hx)
  have h3 : grp Q w (ε a • y a) = ε a • y a - ∑ b ∈ N, c b • γ b := by rw [← he]; abel
  rw [h3, bf_sub', bf_smul, h.perp x hx a (Or.inr ha) hne, mul_zero, zero_sub, bf_sum', neg_nonneg]
  refine Finset.sum_nonpos fun b hb => ?_
  rw [bf_smul]
  by_cases hbx : b = x
  · rw [hbx, h2, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (hc b hb) (h.obtuse hx hb hbx)

end Residual

end QGFlats

end ModDelE

section ModFanN

namespace QGFan

section Lifted

set_option maxHeartbeats 4000000

set_option linter.unusedSectionVars false

open F1 F16 P6V Classical

open F1 P6V P6L43B

open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.MilnorTools.DualExtCobOnFace

open private coefficient coefficient_cycle coefficient_unit from Library.MilnorTools.IncidenceInOrder

open P6DOM P6LF HXP6DOMAux

open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.MilnorTools.ZeroPairingForCompat

open private col_lt_order from Library.MilnorTools.NonnegOfReducedAppend

open private phi_onto from Library.MilnorTools.DualExtCobOnFace

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The opposite colouring. -/
def op (χ : Bicolouring cs) : Bicolouring cs := ⟨fun i => !χ.colour i, fun i j h => χ.comm i j (by simpa using h)⟩

theorem op_colour (i : I) : (op χ).colour i = !χ.colour i := rfl

theorem op_prod (e : Bool) : (op χ).prod e = χ.prod (!e) := by
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, op_colour]
  cases e <;> cases h : χ.colour i <;> simp [h]

theorem prod_sq (e : Bool) : χ.prod e * χ.prod e = 1 := by
  exact F49.BaseApi.prod_mul_self16 cs χ e

theorem op_order : (op χ).order = χ.order := by
  unfold Bicolouring.order
  rw [op_prod, op_prod]
  simp only [Bool.not_false, Bool.not_true]
  have h : χ.prod false * χ.prod true = MulAut.conj (χ.prod false) (χ.prod true * χ.prod false) := by rw [MulAut.conj_apply]; group
  rw [h]
  exact MulEquiv.orderOf_eq (MulAut.conj (χ.prod false)) _

theorem R_op {a : I →₀ ℝ} (ha : a ∈ aPos cs) : Rphi χ (Rphi (op χ) a) = a := by
  have h1 := F49.BaseApi.tau_eq16 cs χ
  have h2 := F49.BaseApi.tau_eq16 cs (op χ)
  have h3 := (F49.BaseApi.tau_aPos16 cs χ).1
  have flip : ∀ (e : Bool) (a : I →₀ ℝ), F49.tauC (op χ) e a = F49.tauC χ (!e) a := by
    intro e a
    unfold F49.tauC
    rw [op_prod]
    have : (∃ i, (op χ).colour i ≠ e ∧ a = -simpleRoot i) ↔ (∃ i, χ.colour i ≠ !e ∧ a = -simpleRoot i) := by
      refine exists_congr (fun i => and_congr_left (fun _ => ?_))
      rw [op_colour]
      cases e <;> cases χ.colour i <;> simp
    by_cases h : ∃ i, (op χ).colour i ≠ e ∧ a = -simpleRoot i
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  rw [(h2.2.1) a, (h1.2.1), flip true, flip false]
  simp only [Bool.not_true, Bool.not_false]
  rw [h1.2.2.2 false _ (h3 true a ha), h1.2.2.2 true a ha]

/-- The levels of the opposite colouring are the levels in the opposite order. -/
theorem lev_op (hirr : IsIrreducible M) : ∀ (p : ℕ) (a : I →₀ ℝ), p ≤ χ.order + 1 → a ∈ lev χ p → a ∈ lev (op χ) (χ.order + 1 - p) := by
  have hL := F72.Rot.levelsL1_of cs hirr χ
  have hL' := F72.Rot.levelsL1_of cs hirr (op χ)
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro a hp ha
    rcases Nat.lt_or_ge p 2 with h2 | h2
    · obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
      · obtain ⟨j, hj, rfl⟩ := (F44.Bridge.mem_lev_zero χ a).1 ha
        have h := (F44.top_levels cs (op χ) hL').2
        rw [op_order] at h
        rw [Nat.sub_zero, h]
        exact ⟨j, by rw [op_colour, hj]; rfl, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := (F44.Bridge.mem_lev_one χ a).1 ha
        have h3 := hL'.2.2 χ.order (by rw [op_order]; omega)
        rw [op_order, Nat.mod_self] at h3
        have hj' : (op χ).colour j = false := by rw [op_colour, hj]; rfl
        have h4 : -simpleRoot j ∈ lev (op χ) 0 := (F44.Bridge.mem_lev_zero (op χ) _).2 ⟨j, hj', rfl⟩
        rw [← h3] at h4
        obtain ⟨b, hb, hbe⟩ := h4
        have hba : b ∈ aPos cs := hL'.1 _ (by rw [op_order]; omega) hb
        have hR : Rphi (op χ) (simpleRoot j) = -simpleRoot j := by unfold Rphi; exact if_pos ⟨j, hj', rfl⟩
        have := (F44.Bridge.rphi_bijOn cs (op χ)).injOn hba (hL.1 1 hp ha) (hbe.trans hR.symm)
        rw [← this, Nat.add_sub_cancel]
        exact hb
    · obtain ⟨b, hb, rfl⟩ := F72.Prim.lev_down χ ha h2
      have h3 := ih (p - 2) (by omega) b (by omega) hb
      obtain ⟨a', ha', hae⟩ := F72.Prim.lev_down (op χ) h3 (by omega)
      have ha'a : a' ∈ aPos cs := hL'.1 _ (by rw [op_order]; omega) ha'
      rw [← hae, R_op ha'a]
      rwa [show χ.order + 1 - (p - 2) - 2 = χ.order + 1 - p by omega] at ha'

end Lifted

end QGFan

end ModFanN

section ModFanS

namespace QGFan

section Copy

open F1 F16 P6V

theorem dual_link_kernel {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (d : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (e : (κ → ℤ) →ₗ[ℤ] (μ → ℤ))
    (hex : LinearMap.range d = LinearMap.ker e)
    (F : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] LinearMap.ker d) (hsurj : Function.Surjective F)
    (hkill : ∀ ψ, F (d.dualMap ψ) = 0) (φ : Module.Dual ℤ (ι → ℤ)) :
    F φ = 0 ↔ ∃ ψ, d.dualMap ψ = φ := by
  let boundaries := LinearMap.range d.dualMap
  have hle : boundaries ≤ LinearMap.ker F := by
    rintro _ ⟨ψ, rfl⟩
    exact LinearMap.mem_ker.mpr (hkill ψ)
  let Q := boundaries.liftQ F hle
  obtain ⟨E⟩ := F4.TopUct.dual_coker_equiv d e hex
  let G := Q.comp E.symm.toLinearMap
  have heval (p : Module.Dual ℤ (ι → ℤ)) : G (E (Submodule.Quotient.mk p)) = F p := by
    change Q (E.symm (E (Submodule.Quotient.mk p))) = F p
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hG : Function.Surjective G := by
    intro c
    obtain ⟨p, rfl⟩ := hsurj c
    exact ⟨E (Submodule.Quotient.mk p), heval p⟩
  obtain ⟨hfin, hfree⟩ := F4.TopUct.ker_finite_free d
  let := hfin
  let := hfree
  have hinj := (P6THA.unitProof_P6THA _ G hG).1
  constructor
  · intro hφ
    have hzero : G (E (Submodule.Quotient.mk φ)) = G (E 0) := by
      rw [heval, hφ, map_zero, map_zero]
    change φ ∈ boundaries
    rw [← Submodule.Quotient.mk_eq_zero]
    exact E.injective (hinj hzero)
  · rintro ⟨ψ, rfl⟩
    exact hkill ψ

end Copy

end QGFan

end ModFanS
