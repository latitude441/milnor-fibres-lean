/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.LinkedFanAllLevels

/-!
# Fact (F1) of Appendix A: "linked" does not depend on the lifts, for every level `m ≥ 1`

SOURCE. The paper on cluster parking complexes and Milnor fibres of reflection groups, Appendix A, fact (F1): "Call an ordered pair $(A,B)$ of facets \emph{linked} if the following holds for all $v\in A$ and $v'\in B$. Let $x$ and $x'$ be lifts of the labels of $v$ and $v'$ with $0\le t_{x'}-t_x\le D-1$. Then there is $w\in W$ with $v=[x;wl_x]$ and $v'=[x';wl_{x'}]$, and $t_{x'}-t_x\le h$ or $\bk x{x'}=0$. This does not depend on $x$: if we shift both places, we replace $w$ by $w\gamma^{-1}$."

HAND PROOF. Let `sh` be the shift of the places, so that the lifts of one label are the `sh^k x`, `k ∈ ℤ`. The time of `sh^k x` is `t_x + kD`.
1. One shift of both places. We have `l_(sh^k x) = (-1)^(mk) γ^k l_x` and `[sh^k x; (-1)^(mk) y] = [x; y]`. So `[sh^k x; wγ^(-k) l_(sh^k x)] = [sh^k x; (-1)^(mk) w l_x] = [x; w l_x]`. The difference of the times does not change, and `⟨sh^k x | sh^k x'⟩ = ⟨x | x'⟩`, because the two signs cancel and `γ^k` keeps the inner product.
2. The range. Let `x`, `x'` and `z = sh^k x`, `z' = sh^j x'` be two choices of lifts of `v`, `v'`, both with `0 ≤ t_(x') - t_x ≤ D - 1` and `0 ≤ t_(z') - t_z ≤ D - 1`. The two differences of times differ by `(j - k)D`, and their distance is less than `D`, so `j = k`. By 1 the condition for `x`, `x'` with `w` is the condition for `z`, `z'` with `wγ^(-k)`.
3. Lifts in the range exist: the times of the lifts of `v'` are one class modulo `D`, so exactly one of them is in the window `[t_x, t_x + D - 1]`. So "for all lifts in the range" and "for one choice of lifts in the range" say the same.

FIDELITY. `W` is any finite irreducible Coxeter group, `χ` any two-colouring, `m ≥ 1`, `h = χ.order`, `Lp χ m = D`, `γ = χ.prod false * χ.prod true = c_0 c_1`, `st` is the map `i ↦ i*`. `cl χ st m x y` is `[x; y]`, `shk χ st m k` is `sh^k`, `lv χ x` is `l_x`, `bk χ y x` is `⟨y|x⟩ = ⟨d_y, l_x⟩`, `Fcs` is the set of the facets. `Linked` is the relation of `linked_fan_all`; its definition asks for ONE choice of the lifts for each two vertices.
`IsLift v x`: the place `x` is a lift of the label of the vertex `v`. `LinkAt v v' x x'`: the printed condition for the given lifts `x`, `x'`.
`linked_lifts` has these parts. (1) The shift of both places by `k` with `wγ^(-k)` in the place of `w`; `k = 1` is the printed sentence. (2) For two vertices the printed condition has the same truth value for all choices of lifts in the range. (3) Each vertex of a facet has a lift, and for each lift `x` of `v` exactly one lift `x'` of `v'` is in the range; so the condition is never empty. (4) `Linked` is the printed definition with all lifts in the range. (5) `Linked` is the same with one choice of the lifts for each two vertices.
What the file does not say: the other sentences of (F1), which are in `LinkedFanAllLevels`. No cited theorem.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.LinkedLifts
open F1 F16 FUSSPL VIII11M FLATCHARTS PLZ5
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the place `x` is a lift of the label of the vertex `v`: `v = [x; y]` for some vector `y` -/
def IsLift (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v : Set ((ℤ × B) × (B →₀ ℝ))) (x : ℤ × B) : Prop :=
  IsPl χ x ∧ ∃ y : B →₀ ℝ, v = cl χ st m x y

/-- the printed condition on two vertices `v`, `v'` for the given lifts `x`, `x'`: there is `w` in `W` with `v = [x; w l_x]` and `v' = [x'; w l_x']`, and `t_x' - t_x ≤ h` or `⟨x|x'⟩ = 0` -/
def LinkAt (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v v' : Set ((ℤ × B) × (B →₀ ℝ))) (x x' : ℤ × B) : Prop :=
  ∃ w : W, v = cl χ st m x (F16.CoxeterSystem.geometricRepresentation cs w (lv χ x)) ∧
    v' = cl χ st m x' (F16.CoxeterSystem.geometricRepresentation cs w (lv χ x')) ∧ (x'.1 - x.1 ≤ χ.order ∨ bk χ x x' = 0)

/-- **"Linked" does not depend on the lifts, every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem linked_lifts {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    -- a shift of both places by `k` windows: `w` is replaced by `w γ^(-k)`, and the condition on the times and the bracket stays
    (∀ x x' : ℤ × B, ∀ (k : ℤ) (w : W),
      cl χ st m (shk χ st m k x) (F16.CoxeterSystem.geometricRepresentation cs (w * (χ.prod false * χ.prod true) ^ (-k)) (lv χ (shk χ st m k x))) =
        cl χ st m x (F16.CoxeterSystem.geometricRepresentation cs w (lv χ x)) ∧
      (shk χ st m k x').1 - (shk χ st m k x).1 = x'.1 - x.1 ∧ bk χ (shk χ st m k x) (shk χ st m k x') = bk χ x x') ∧
    -- the condition is the same for all lifts `x`, `x'` and `z`, `z'` in the range
    (∀ v v' : Set ((ℤ × B) × (B →₀ ℝ)), ∀ x x' z z' : ℤ × B, IsLift χ st m v x → IsLift χ st m v' x' → IsLift χ st m v z → IsLift χ st m v' z' →
      0 ≤ x'.1 - x.1 → x'.1 - x.1 ≤ Lp χ m - 1 → 0 ≤ z'.1 - z.1 → z'.1 - z.1 ≤ Lp χ m - 1 → (LinkAt χ st m v v' x x' ↔ LinkAt χ st m v v' z z')) ∧
    ∀ A ∈ Fcs χ st m, ∀ A' ∈ Fcs χ st m,
      -- each vertex has a lift, and for each lift `x` of `v` there is exactly one lift `x'` of `v'` in the range
      (∀ v ∈ A, ∀ v' ∈ A', (∃ x, IsLift χ st m v x) ∧ ∀ x, IsLift χ st m v x → ∃! x', IsLift χ st m v' x' ∧ 0 ≤ x'.1 - x.1 ∧ x'.1 - x.1 ≤ Lp χ m - 1) ∧
      -- `Linked` is the printed definition, for all lifts in the range, and also for one choice of the lifts
      (Linked χ st m A A' ↔ ∀ v ∈ A, ∀ v' ∈ A', ∀ x x', IsLift χ st m v x → IsLift χ st m v' x' → 0 ≤ x'.1 - x.1 → x'.1 - x.1 ≤ Lp χ m - 1 → LinkAt χ st m v v' x x') ∧
      (Linked χ st m A A' ↔ ∀ v ∈ A, ∀ v' ∈ A', ∃ x x', IsLift χ st m v x ∧ IsLift χ st m v' x' ∧ 0 ≤ x'.1 - x.1 ∧ x'.1 - x.1 ≤ Lp χ m - 1 ∧ LinkAt χ st m v v' x x') := by
  have key : ∀ v v' : Set ((ℤ × B) × (B →₀ ℝ)), ∀ x x' : ℤ × B, IsLift χ st m v x → IsLift χ st m v' x' → 0 ≤ x'.1 - x.1 → x'.1 - x.1 ≤ Lp χ m - 1 →
      (LinkAt χ st m v v' x x' ↔ LkV χ st m v v') := by
    rintro v v' x x' ⟨hx, y, rfl⟩ ⟨hx', y', rfl⟩ h0 h1
    constructor
    · rintro ⟨w, e, e', h⟩
      exact ⟨x, x', w, hx, hx', h0, h1, e, e', h⟩
    · intro h
      obtain ⟨g, rfl, rfl, h2⟩ := (LkV_iff hM χ hm hst hx hx' h0 h1 y y').1 h
      exact ⟨g, rfl, rfl, h2⟩
  have ex : ∀ A ∈ Fcs χ st m, ∀ v ∈ A, ∃ x, IsLift χ st m v x := fun A hA v hv => by
    obtain ⟨a, g, ha, rfl⟩ := PLZ5.fcs_vtx χ hA hv
    exact ⟨a, ha, _, rfl⟩
  have un : ∀ v' : Set ((ℤ × B) × (B →₀ ℝ)), (∃ x, IsLift χ st m v' x) → ∀ x : ℤ × B, ∃! x', IsLift χ st m v' x' ∧ 0 ≤ x'.1 - x.1 ∧ x'.1 - x.1 ≤ Lp χ m - 1 := by
    rintro _ ⟨b, hb, y, rfl⟩ x
    obtain ⟨k, h1, h2⟩ := win_ex hM χ (m := m) (st := st) x.1 b
    refine ⟨shk χ st m k b, ⟨⟨sh_pl' hM χ hst hb k, _, (cl_sh hM χ hst k b y).symm⟩, by omega, by omega⟩, ?_⟩
    rintro z ⟨⟨hz, u, e⟩, h3, h4⟩
    obtain ⟨j, rfl, -⟩ := (cl_iff hM χ hst).1 e
    exact SL_win hM χ (st := st) (m := m) ⟨k - j, by rw [sh_sh' hM χ hst, sub_add_cancel]⟩ (by omega) (by omega)
  refine ⟨fun x x' k w => ⟨?_, by rw [sh_fst', sh_fst']; ring, bk_sh hM χ hm hst k x' x⟩, fun v v' x x' z z' hx hx' hz hz' h0 h1 h2 h3 => (key v v' x x' hx hx' h0 h1).trans (key v v' z z' hz hz' h2 h3).symm,
    fun A hA A' hA' => ⟨fun v hv v' hv' => ⟨ex A hA v hv, fun x _ => un v' (ex A' hA' v' hv') x⟩, ⟨fun h v hv v' hv' x x' hx hx' h0 h1 => (key v v' x x' hx hx' h0 h1).2 (h v hv v' hv'), fun h v hv v' hv' => ?_⟩,
      ⟨fun h v hv v' hv' => ?_, fun h v hv v' hv' => ?_⟩⟩⟩
  · rw [lv_sh hM χ hm hst, sgv_map, ← rho_mul, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    exact cl_sh hM χ hst k x _
  · obtain ⟨x, hx⟩ := ex A hA v hv
    obtain ⟨x', ⟨hx', h0, h1⟩, -⟩ := un v' (ex A' hA' v' hv') x
    exact (key v v' x x' hx hx' h0 h1).1 (h v hv v' hv' x x' hx hx' h0 h1)
  · obtain ⟨x, hx⟩ := ex A hA v hv
    obtain ⟨x', ⟨hx', h0, h1⟩, -⟩ := un v' (ex A' hA' v' hv') x
    exact ⟨x, x', hx, hx', h0, h1, (key v v' x x' hx hx' h0 h1).2 (h v hv v' hv')⟩
  · obtain ⟨x, x', hx, hx', h0, h1, h2⟩ := h v hv v' hv'
    exact (key v v' x x' hx hx' h0 h1).1 h2
end MilnorFibres.LinkedLifts
end
#print axioms MilnorFibres.LinkedLifts.linked_lifts
