/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.FormZero
public import Library.MilnorTools.BiUnionMapAtomEmb
public import Library.MilnorTools.ColOmOther

@[expose] public section

/-!
# The complex in rank two: a model with the vectors at the angles `iπ/h`

HAND PROOF. Let the rank be two, with the nodes `k`, `j` and `h ≥ 3`. Let `ev(i)` be the vector at the angle `iπ/h` in the real plane; `ev(0)` and `ev(1)` are the fundamental weights. (1) The simple reflections act by `i ↦ 2 - i` and `i ↦ -i`
(`refl_ev`), so the Coxeter element moves the index by two (`gam_ev`), and the invariant form is `B(ev(i), ev(j)) = β cos((i - j)π/h)` with `β > 0` (`form_ev`). (2) `place_model`: the places of the level `m` are the integers `t`, with the
vector `ev(t)`. The root vector at the place `t` is `ev(t) - ev(t+2)`, and its form with `ev(t')` is a positive multiple of `sin((t + 1 - t')π/h)`. By `sin_dvd` this is `0` if and only if `h` divides `t + 1 - t'`. So two places `t ≤ t'` span an
edge if and only if `t' = t + 1 + κh` with `0 ≤ κ ≤ m`. A face has at most two elements because its vectors are independent, so this lists all faces. (3) `L1_equiv`: two coordinates on the plane, found by pairing with the simple
roots.

FIDELITY. This is a support file; it states no printed result.
-/

namespace FUSSI2

section Geo

/-- `V ⊗ ℂ` for `V = ℝ²`: (real part, imaginary part). -/
abbrev E4 := (ℝ × ℝ) × (ℝ × ℝ)

/-- the vector `e_j ⊗ ζ^T`: `e_j` at the angle `jψ`, `ζ^T` at the angle `Tφ` -/
noncomputable def ry (ψ φ : ℝ) (T j : ℤ) : E4 :=
  ((Real.cos (j * ψ) * Real.cos (T * φ), Real.sin (j * ψ) * Real.cos (T * φ)), (Real.cos (j * ψ) * Real.sin (T * φ), Real.sin (j * ψ) * Real.sin (T * φ)))

variable (ψ φ : ℝ)

end Geo

end FUSSI2

namespace FUSSI2

open F1 F74

section Lat

variable {P : Type} [LinearOrder P] {ρ : P → E4} {h m : ℕ} {pt : ℤ → ℤ → P}

/-- the points `pt T j` are the points of `ℤ²` modulo `(L, h)` and `(0, 2h)`, `L = mh + 2`, and `pt T j` has the ray `e_j ⊗ ζ^T` -/
structure Lat (h m : ℕ) (ρ : P → E4) (pt : ℤ → ℤ → P) : Prop where
  eq : ∀ T j T' j', pt T j = pt T' j' ↔ ∃ a b : ℤ, T' = T + a * (m * h + 2) ∧ j' = j + a * h + 2 * b * h
  ray : ∀ T j, ρ (pt T j) = ry (Real.pi / h) (Real.pi / (m * h + 2)) T j

variable (H : Lat h m ρ pt) (hh : 3 ≤ h) (hm : 1 ≤ m)

end Lat

end FUSSI2

namespace FUSSI2

open F1 F74

section Stars

variable {P : Type} [LinearOrder P] {ρ : P → E4} {h m : ℕ} {pt : ℤ → ℤ → P}

variable (H : Lat h m ρ pt) (hh : 3 ≤ h) (hm : 1 ≤ m)

include hm in
theorem sin_pos_ang (hh : 3 ≤ h) : 0 < Real.sin (Real.pi / h) ∧ 0 < Real.sin (Real.pi / (m * h + 2)) := by
  have hp := Real.pi_pos
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
  · exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos (by linarith : (0 : ℝ) < m) (by linarith : (0 : ℝ) < h)])

end Stars

end FUSSI2

namespace FUSSI2

open F1 F16 F74

section Dih

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "bl" => F16.CoxeterMatrix.geometricForm M

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the two nodes; the order of the Coxeter element is the entry of the Coxeter matrix, and it is at least 3 -/
theorem nodes (hirr : IsIrreducible M) (hB : Fintype.card B = 2) (χ : Bicolouring cs) : ∃ k j : B, χ.colour k = false ∧ χ.colour j = true ∧ k ≠ j ∧ (∀ i, i = k ∨ i = j) ∧
    χ.order = M k j ∧ 3 ≤ χ.order ∧ χ.prod false = cs.simple k ∧ χ.prod true = cs.simple j := by
  obtain ⟨x, y, hxy, hu⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hB)
  have hall : ∀ i, i = x ∨ i = y := fun i => by have := Finset.mem_univ i; rw [hu] at this; simpa using this
  have hadj : (coxeterGraph M).Adj x y := by
    by_contra hn
    have hbot : coxeterGraph M = ⊥ := by
      ext a b
      rw [SimpleGraph.bot_adj, iff_false]
      intro h
      rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
      · exact h.ne rfl
      · exact hn h
      · exact hn h.symm
      · exact h.ne rfl
    have := hirr.2.preconnected x y
    rw [hbot, SimpleGraph.reachable_bot] at this
    exact hxy this
  have main : ∀ k j : B, (coxeterGraph M).Adj k j → χ.colour k = false → χ.colour j = true → (∀ i, i = k ∨ i = j) → k ≠ j ∧ χ.order = M k j ∧ 3 ≤ χ.order ∧ χ.prod false = cs.simple k ∧ χ.prod true = cs.simple j := by
    intro k j h ck cj hkj
    have hne := h.ne
    have p1 : χ.prod false = cs.simple k := by
      unfold Bicolouring.prod
      have : Finset.univ.filter (fun i => χ.colour i = false) = {k} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases hkj i with rfl | rfl
        · simp [ck]
        · simp [cj, hne.symm]
      exact (Finset.noncommProd_congr this (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)
    have p2 : χ.prod true = cs.simple j := by
      unfold Bicolouring.prod
      have : Finset.univ.filter (fun i => χ.colour i = true) = {j} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases hkj i with rfl | rfl
        · simp [ck, hne]
        · simp [cj]
      exact (Finset.noncommProd_congr this (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)
    have ho : χ.order = M k j := by
      unfold Bicolouring.order
      rw [p1, p2, F16.Glue.orderOf_simple_mul_simple, M.symmetric]
    have h2 := SGINST.two_le_order cs χ hirr
    have h3 : M k j ≠ 2 := by
      rcases (SimpleGraph.fromRel_adj _ k j).mp h with ⟨-, h' | h'⟩
      · exact h'
      · rwa [M.symmetric] at h'
    exact ⟨hne, ho, by omega, p1, p2⟩
  have hc := F16.Glue.colour_ne_of_adj χ hadj
  cases hx : χ.colour x <;> cases hy : χ.colour y
  · rw [hx, hy] at hc; exact absurd rfl hc
  · obtain ⟨h1, h2, h3, h4, h5⟩ := main x y hadj hx hy hall
    exact ⟨x, y, hx, hy, h1, hall, h2, h3, h4, h5⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := main y x hadj.symm hy hx (fun i => (hall i).symm)
    exact ⟨y, x, hy, hx, h1, fun i => (hall i).symm, h2, h3, h4, h5⟩
  · rw [hx, hy] at hc; exact absurd rfl hc

include cs in
theorem weight_pair (i j : B) : bl (simpleRoot j) (TWM.fundW M i) = if j = i then 1 / 2 else 0 := by
  have g : ∀ x k, TWM.corootPair M x k = 2 * bl (simpleRoot k) x := fun x k => by
    unfold TWM.corootPair
    rw [F16.Glue.geometricForm_simpleRoot_self, div_one, F16.Glue.geometricForm_comm]
  have spec : ∃ x : B →₀ ℝ, ∀ k : B, TWM.corootPair M x k = if k = i then 1 else 0 := by
    obtain ⟨ω, hω⟩ := F24.Glue.exists_isFundamentalWeights cs
    refine ⟨(2 : ℝ)⁻¹ • ω i, fun k => ?_⟩
    have hk : bl (simpleRoot k) (ω i) = if k = i then 1 else 0 := hω i k
    rw [g, map_smul, hk]; split_ifs <;> simp
  have hj : TWM.corootPair M (TWM.fundW M i) j = if j = i then 1 else 0 := by
    have := Classical.epsilon_spec spec j
    unfold TWM.fundW
    convert this
  rw [g] at hj
  split_ifs at hj ⊢ <;> linarith

variable {k j : B} (hkj : k ≠ j) (hall : ∀ i, i = k ∨ i = j) {h : ℕ} (hM : M k j = h) (hh : 3 ≤ h)

/-- the second basis vector of the plane -/
noncomputable def fv (M : CoxeterMatrix B) (k j : B) (h : ℕ) : B →₀ ℝ := (Real.sin (Real.pi / h))⁻¹ • (TWM.fundW M j - Real.cos (Real.pi / h) • TWM.fundW M k)

/-- the vector at the angle `iπ/h` -/
noncomputable def ev (M : CoxeterMatrix B) (k j : B) (h : ℕ) (i : ℤ) : B →₀ ℝ := Real.cos (i * (Real.pi / h)) • TWM.fundW M k + Real.sin (i * (Real.pi / h)) • fv M k j h

include hh in
theorem sψ : 0 < Real.sin (Real.pi / h) := (sin_pos_ang (h := h) (m := 1) le_rfl hh).1

include hh in
theorem ev_zero : ev M k j h 0 = TWM.fundW M k := by unfold ev; simp

include hh in
theorem fv_eq : TWM.fundW M j = Real.cos (Real.pi / h) • TWM.fundW M k + Real.sin (Real.pi / h) • fv M k j h := by
  unfold fv
  rw [smul_smul, mul_inv_cancel₀ (sψ hh).ne', one_smul]; abel

include hh in
theorem ev_one : ev M k j h 1 = TWM.fundW M j := by rw [fv_eq (M := M) (k := k) (j := j) hh]; unfold ev; simp

include cs hkj hh in
theorem pair_k (i : ℤ) : bl (simpleRoot k) (ev M k j h i) = (Real.cos (i * (Real.pi / h)) - Real.sin (i * (Real.pi / h)) * ((Real.sin (Real.pi / h))⁻¹ * Real.cos (Real.pi / h))) / 2 ∧
    bl (simpleRoot j) (ev M k j h i) = Real.sin (i * (Real.pi / h)) * (Real.sin (Real.pi / h))⁻¹ / 2 := by
  unfold ev fv
  simp only [map_add, map_sub, map_smul, smul_eq_mul, weight_pair cs, if_true, if_neg hkj, if_neg hkj.symm]
  constructor <;> ring

include cs hall hkj hM hh in
/-- the simple roots -/
theorem roots_eq : simpleRoot k = (2 : ℝ) • TWM.fundW M k - (2 * Real.cos (Real.pi / h)) • TWM.fundW M j ∧
    simpleRoot j = (2 : ℝ) • TWM.fundW M j - (2 * Real.cos (Real.pi / h)) • TWM.fundW M k := by
  have hM' : M j k = h := by rw [M.symmetric]; exact hM
  constructor
  · rw [← sub_eq_zero]
    refine F9.EO.eq_zero_of_form_eq_zero cs fun i => ?_
    change bl (simpleRoot i) _ = 0
    simp only [map_sub, map_smul, smul_eq_mul, weight_pair cs]
    rcases hall i with rfl | rfl
    · rw [F16.Glue.geometricForm_simpleRoot_self]; simp [hkj]
    · rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hM']; simp [hkj.symm]; ring
  · rw [← sub_eq_zero]
    refine F9.EO.eq_zero_of_form_eq_zero cs fun i => ?_
    change bl (simpleRoot i) _ = 0
    simp only [map_sub, map_smul, smul_eq_mul, weight_pair cs]
    rcases hall i with rfl | rfl
    · rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hM]; simp [hkj]; ring
    · rw [F16.Glue.geometricForm_simpleRoot_self]; simp [hkj.symm]

include hall hkj hM hh in
/-- the two simple reflections are `i ↦ 2 - i` and `i ↦ -i` on the angles -/
theorem refl_ev (i : ℤ) : σ (cs.simple k) (ev M k j h i) = ev M k j h (2 - i) ∧ σ (cs.simple j) (ev M k j h i) = ev M k j h (-i) := by
  obtain ⟨r1, r2⟩ := roots_eq cs hkj hall hM hh
  obtain ⟨p1, p2⟩ := pair_k cs hkj hh i
  have s0 := (sψ (h := h) hh).ne'
  have t := Real.sin_sq_add_cos_sq (Real.pi / h)
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, p1, p2, r1, r2, fv_eq (M := M) (k := k) (j := j) hh]
  unfold ev
  have a1 : Real.cos (((2 - i : ℤ) : ℝ) * (Real.pi / h)) = (2 * Real.cos (Real.pi / h) ^ 2 - 1) * Real.cos (i * (Real.pi / h)) + 2 * Real.sin (Real.pi / h) * Real.cos (Real.pi / h) * Real.sin (i * (Real.pi / h)) := by
    rw [show ((2 - i : ℤ) : ℝ) * (Real.pi / h) = 2 * (Real.pi / h) - i * (Real.pi / h) by push_cast; ring, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]
  have a2 : Real.sin (((2 - i : ℤ) : ℝ) * (Real.pi / h)) = 2 * Real.sin (Real.pi / h) * Real.cos (Real.pi / h) * Real.cos (i * (Real.pi / h)) - (2 * Real.cos (Real.pi / h) ^ 2 - 1) * Real.sin (i * (Real.pi / h)) := by
    rw [show ((2 - i : ℤ) : ℝ) * (Real.pi / h) = 2 * (Real.pi / h) - i * (Real.pi / h) by push_cast; ring, Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul]
  have a3 : Real.cos (((-i : ℤ) : ℝ) * (Real.pi / h)) = Real.cos (i * (Real.pi / h)) := by rw [show ((-i : ℤ) : ℝ) * (Real.pi / h) = -(i * (Real.pi / h)) by push_cast; ring, Real.cos_neg]
  have a4 : Real.sin (((-i : ℤ) : ℝ) * (Real.pi / h)) = -Real.sin (i * (Real.pi / h)) := by rw [show ((-i : ℤ) : ℝ) * (Real.pi / h) = -(i * (Real.pi / h)) by push_cast; ring, Real.sin_neg]
  rw [a1, a2, a3, a4]
  generalize Real.sin (Real.pi / h) = S at *
  generalize Real.cos (Real.pi / h) = C at *
  generalize Real.sin (i * (Real.pi / h)) = x at *
  generalize Real.cos (i * (Real.pi / h)) = y at *
  constructor
  · match_scalars
    · field_simp; linear_combination (-2 * x * C) * t
    · field_simp; ring
  · match_scalars
    · field_simp; ring
    · field_simp; ring

include hall hkj hM hh in
/-- each element of `W` is a signed even translation of the angles -/
theorem act_ev (g : W) : ∃ s c : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i, σ g (ev M k j h i) = ev M k j h (s * i + 2 * c) := by
  refine cs.simple_induction_left (p := fun g => ∃ s c : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i, σ g (ev M k j h i) = ev M k j h (s * i + 2 * c)) g ?_ ?_
  · exact ⟨1, 0, Or.inl rfl, fun i => by rw [F16.Glue.geometricRepresentation_one_apply]; congr 1; ring⟩
  · rintro w i ⟨s, c, hs, hw⟩
    rcases hall i with rfl | rfl
    · refine ⟨-s, 1 - c, by omega, fun i' => ?_⟩
      rw [F16.Glue.geometricRepresentation_mul_apply, hw, (refl_ev cs hkj hall hM hh _).1]; congr 1; ring
    · refine ⟨-s, -c, by omega, fun i' => ?_⟩
      rw [F16.Glue.geometricRepresentation_mul_apply, hw, (refl_ev cs hkj hall hM hh _).2]; congr 1; ring

include hall hkj hM hh in
theorem gam_ev (n : ℤ) (i : ℤ) : σ ((cs.simple k * cs.simple j) ^ n) (ev M k j h i) = ev M k j h (i + 2 * n) := by
  have one : ∀ i, σ (cs.simple k * cs.simple j) (ev M k j h i) = ev M k j h (i + 2) := fun i => by
    rw [F16.Glue.geometricRepresentation_mul_apply, (refl_ev cs hkj hall hM hh _).2, (refl_ev cs hkj hall hM hh _).1]; congr 1; ring
  have inv : ∀ i, σ (cs.simple k * cs.simple j)⁻¹ (ev M k j h i) = ev M k j h (i - 2) := fun i => by
    have := one (i - 2)
    rw [show i - 2 + 2 = i by ring] at this
    rw [← this, F16.Glue.geometricRepresentation_inv_apply_apply]
  induction n using Int.induction_on generalizing i with
  | zero => rw [zpow_zero, F16.Glue.geometricRepresentation_one_apply]; congr 1; ring
  | succ n ih => rw [zpow_add_one, F16.Glue.geometricRepresentation_mul_apply, one, ih]; congr 1; ring
  | pred n ih => rw [zpow_sub_one, F16.Glue.geometricRepresentation_mul_apply, inv, ih]; congr 1; ring

include cs hall hkj hM hh in
/-- the form of two vectors of the plane -/
theorem form_ev : ∃ β : ℝ, 0 < β ∧ ∀ i i' : ℤ, bl (ev M k j h i) (ev M k j h i') = β * Real.cos (((i - i' : ℤ) : ℝ) * (Real.pi / h)) := by
  obtain ⟨r1, r2⟩ := roots_eq cs hkj hall hM hh
  have s0 := (sψ (h := h) hh).ne'
  have w := weight_pair cs
  have w1 := w k k
  have w2 := w k j
  have w3 := w j k
  have w4 := w j j
  rw [if_pos rfl] at w1 w4
  rw [if_neg hkj.symm] at w2
  rw [if_neg hkj] at w3
  rw [r1] at w1 w3
  rw [r2] at w2 w4
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at w1 w2 w3 w4
  have cm := F16.Glue.geometricForm_comm (M := M) (TWM.fundW M j) (TWM.fundW M k)
  have hne : TWM.fundW M k ≠ 0 := fun e => by
    have := w k k; rw [e, map_zero, if_pos rfl] at this; norm_num at this
  have pos := F16.Glue.geometricForm_pos cs (TWM.fundW M k) hne
  refine ⟨bl (TWM.fundW M k) (TWM.fundW M k), pos, fun i i' => ?_⟩
  have t := Real.sin_sq_add_cos_sq (Real.pi / h)
  unfold ev fv
  rw [Int.cast_sub, sub_mul, Real.cos_sub]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [cm] at w2 ⊢
  rw [cm] at w1
  generalize bl (TWM.fundW M k) (TWM.fundW M k) = β at *
  generalize bl (TWM.fundW M k) (TWM.fundW M j) = γ at *
  generalize bl (TWM.fundW M j) (TWM.fundW M j) = δ at *
  generalize Real.sin (Real.pi / h) = S at *
  generalize Real.cos (Real.pi / h) = C at *
  have g1 : γ = C * β := by linarith
  have g2 : δ = β := by rw [g1] at w1 w4; nlinarith
  rw [g1, g2]
  generalize Real.sin (i * (Real.pi / h)) = x
  generalize Real.sin (i' * (Real.pi / h)) = x'
  generalize Real.cos (i * (Real.pi / h)) = y
  generalize Real.cos (i' * (Real.pi / h)) = y'
  field_simp
  linear_combination (-(x * x')) * t

end Dih

end FUSSI2

namespace FUSSI2

open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED FUSSPL

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Bridge

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the node of the time `t` -/
def nd (k j : B) (t : ℤ) : B := if t % 2 = 0 then k else j

theorem sin_dvd {h : ℕ} (hh : 0 < h) (n : ℤ) : Real.sin (n * (Real.pi / h)) = 0 ↔ (h : ℤ) ∣ n := by
  have hp := Real.pi_pos
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h2 : (c : ℝ) * h * Real.pi = n * Real.pi := by
      have : (c : ℝ) * Real.pi * h = n * Real.pi := by rw [hc]; field_simp
      linarith
    have h3 : c * (h : ℤ) = n := by exact_mod_cast mul_right_cancel₀ hp.ne' h2
    exact ⟨c, by rw [← h3]; ring⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by push_cast; field_simp⟩

/-- what the bridge uses of the place model -/
structure PM (χ : Bicolouring cs) (m : ℕ) (k j : B) (V : ℤ → (B →₀ ℝ) → FussVtx B) : Prop where
  emp : ∅ ∈ cpfL cs χ m
  vert : ∀ t g, V t (σ g (ev M k j χ.order t)) ∈ verts (cpfL cs χ m)
  ray : ∀ t g b, FUSSRAY.ray χ m b (V t (σ g (ev M k j χ.order t))) = rotL B (((m * t + if b then 1 else 0 : ℤ) : ℝ) * (Real.pi / (m * χ.order + 2))) (σ g (ev M k j χ.order t), 0)
  sur : ∀ v ∈ verts (cpfL cs χ m), ∃ t g, v = V t (σ g (ev M k j χ.order t))
  edge : ∀ (t κ : ℤ), 0 ≤ κ → κ ≤ m → ∀ g, ({V t (σ g (ev M k j χ.order t)), V (t + 1 + κ * χ.order) (σ g (ev M k j χ.order (t + 1 + κ * χ.order)))} : Finset (FussVtx B)) ∈ cpfL cs χ m
  face : ∀ f ∈ cpfL cs χ m, f = ∅ ∨ (∃ t g, f = {V t (σ g (ev M k j χ.order t))}) ∨
    ∃ (t κ : ℤ) (g : W), 0 ≤ κ ∧ κ ≤ m ∧ f = {V t (σ g (ev M k j χ.order t)), V (t + 1 + κ * χ.order) (σ g (ev M k j χ.order (t + 1 + κ * χ.order)))}

theorem place_model (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {k j : B} (ck : χ.colour k = false) (cj : χ.colour j = true) (hkj : k ≠ j) (hall : ∀ i, i = k ∨ i = j)
    (hB : Fintype.card B = 2) (hM : M k j = χ.order) (hh : 3 ≤ χ.order) (p1 : χ.prod false = cs.simple k) (p2 : χ.prod true = cs.simple j) : ∃ V, PM cs χ m k j V := by
  classical
  obtain ⟨st, V, -, h1, -, ⟨h3a, h3b, -⟩, -, -, h6, h7⟩ := FUSSPL.unitProof_FUSSPL B W M cs hirr χ m hm
  have pl : ∀ t, IsPl χ (t, nd k j t) := by
    intro t
    unfold IsPl nd
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · simp [h, ck]
    · simp [h, cj]
  have pl' : ∀ x : ℤ × B, IsPl χ x → x = (x.1, nd k j x.1) := by
    rintro ⟨t, i⟩ hx
    unfold IsPl at hx
    unfold nd
    dsimp only at hx ⊢
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · rcases hall i with rfl | rfl
      · simp [h]
      · rw [cj, h] at hx; exact absurd hx (by decide)
    · rcases hall i with rfl | rfl
      · rw [ck, h] at hx; exact absurd hx (by decide)
      · simp [h]
  have hl : ∀ t, lv χ (t, nd k j t) = ev M k j χ.order t := by
    intro t
    unfold lv Fw nd
    dsimp only
    rw [p1, p2, F16.Glue.geometricRepresentation_mul_apply]
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · rw [if_pos h, if_pos h, F16.Glue.geometricRepresentation_one_apply, ← ev_zero (M := M) (k := k) (j := j) hh, gam_ev cs hkj hall hM hh]
      congr 1; omega
    · rw [if_neg (by omega), if_neg (by omega), ← ev_one (M := M) (k := k) (j := j) hh, (refl_ev cs hkj hall hM hh _).1, gam_ev cs hkj hall hM hh]
      congr 1; omega
  have hd : ∀ t, dv χ (t, nd k j t) = ev M k j χ.order t - ev M k j χ.order (t + 2) := by
    intro t
    rw [(h1 _ (pl t)).2.1.2.2, hl, p1, p2]
    have := gam_ev cs hkj hall hM hh 1 t
    rw [zpow_one] at this
    rw [this]; rfl
  obtain ⟨β, hβ, hform⟩ := form_ev cs hkj hall hM hh
  have pair0 : ∀ t t', F16.CoxeterMatrix.geometricForm M (dv χ (t, nd k j t)) (lv χ (t', nd k j t')) = 0 ↔ (χ.order : ℤ) ∣ t + 1 - t' := by
    intro t t'
    rw [hd, hl, map_sub, LinearMap.sub_apply, hform, hform, ← sin_dvd (by omega : 0 < χ.order)]
    have e : β * Real.cos (((t - t' : ℤ) : ℝ) * (Real.pi / χ.order)) - β * Real.cos (((t + 2 - t' : ℤ) : ℝ) * (Real.pi / χ.order)) =
        2 * β * Real.sin (Real.pi / χ.order) * Real.sin (((t + 1 - t' : ℤ) : ℝ) * (Real.pi / χ.order)) := by
      rw [show ((t - t' : ℤ) : ℝ) * (Real.pi / χ.order) = ((t + 1 - t' : ℤ) : ℝ) * (Real.pi / χ.order) - Real.pi / χ.order by push_cast; ring,
        show ((t + 2 - t' : ℤ) : ℝ) * (Real.pi / χ.order) = ((t + 1 - t' : ℤ) : ℝ) * (Real.pi / χ.order) + Real.pi / χ.order by push_cast; ring, Real.cos_sub, Real.cos_add]
      ring
    rw [e]
    have s0 := sψ (h := χ.order) hh
    constructor
    · intro h; exact (mul_eq_zero.1 h).resolve_left (by positivity)
    · intro h; rw [h, mul_zero]
  have hpos : (0 : ℤ) < χ.order := by omega
  refine ⟨fun t y => V (t, nd k j t) y, ⟨(h6 0 ∅).2 ⟨∅, 1, ⟨by simp, by simp⟩, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t g
    have := (h3a _ (pl t) g).1
    rwa [hl] at this
  · intro t g b
    have := (h3a _ (pl t) g).2 b
    rw [hl] at this
    rw [this]
    congr 2
    cases b <;> push_cast <;> ring
  · intro v hv
    obtain ⟨x, g, hx, -, -, e⟩ := h3b v hv
    refine ⟨x.1, g, ?_⟩
    rw [pl' x hx, hl] at e; exact e
  · intro t κ k0 k1 g
    refine (h6 t _).2 ⟨{(t, nd k j t), (t + 1 + κ * χ.order, nd k j (t + 1 + κ * χ.order))}, g, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      have b1 : 0 ≤ κ * (χ.order : ℤ) := mul_nonneg k0 hpos.le
      have b2 : κ * (χ.order : ℤ) ≤ m * χ.order := mul_le_mul_of_nonneg_right k1 hpos.le
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨pl _, le_rfl, by dsimp only; omega⟩
      · rw [Finset.mem_singleton.1 hx]; exact ⟨pl _, by dsimp only; omega, by dsimp only; omega⟩
    · intro x hx y hy hxy hle
      have b1 : 0 ≤ κ * (χ.order : ℤ) := mul_nonneg k0 hpos.le
      rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
      · exact absurd rfl hxy
      · rw [Finset.mem_singleton.1 hy, pair0]; exact ⟨-κ, by ring⟩
      · rw [Finset.mem_singleton.1 hx] at hle; dsimp only at hle; omega
      · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hxy; exact absurd rfl hxy
    · rw [Finset.image_insert, Finset.image_singleton, hl, hl]
  · intro f hf
    obtain ⟨C, g, hC, rfl⟩ := (h6 0 f).1 hf
    have hcard : C.card ≤ 2 := by
      have := (h7 0 C hC).2.fintype_card_le_finrank
      rwa [Fintype.card_coe, Module.finrank_finsupp_self, hB] at this
    have two : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → ∃ κ : ℤ, 0 ≤ κ ∧ κ ≤ m ∧ y.1 = x.1 + 1 + κ * χ.order := by
      intro x hx y hy hxy hle
      have h8 := hC.2 x hx y hy hxy hle
      obtain ⟨px, x1, x2⟩ := hC.1 x hx
      obtain ⟨py, y1, y2⟩ := hC.1 y hy
      have ex := pl' x px
      have ey := pl' y py
      have hne : x.1 ≠ y.1 := fun e => hxy (by rw [ex, ey, e])
      rw [ex, ey, pair0] at h8
      obtain ⟨c, hc⟩ := h8
      refine ⟨-c, ?_, ?_, by linarith [mul_comm c (χ.order : ℤ)]⟩
      · by_contra hneg
        have : 1 ≤ c := by omega
        nlinarith
      · by_contra hneg
        have : c + 1 ≤ -m := by omega
        nlinarith
    rcases Nat.lt_or_ge C.card 1 with h8 | h8
    · left
      have h0 : C = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [h0, Finset.image_empty]
    · right
      rcases Nat.lt_or_ge C.card 2 with h9 | h9
      · left
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (by omega : C.card = 1)
        refine ⟨x.1, g, ?_⟩
        rw [Finset.image_singleton]
        have := pl' x (hC.1 x (Finset.mem_singleton_self x)).1
        rw [this, hl]
      · right
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (by omega : C.card = 2)
        have ex := pl' x (hC.1 x (by simp)).1
        have ey := pl' y (hC.1 y (by simp)).1
        rcases le_total x.1 y.1 with hle | hle
        · obtain ⟨κ, k0, k1, e⟩ := two x (by simp) y (by simp) hxy hle
          refine ⟨x.1, κ, g, k0, k1, ?_⟩
          rw [Finset.image_insert, Finset.image_singleton, ← e]
          rw [ex, ey, hl, hl]
        · obtain ⟨κ, k0, k1, e⟩ := two y (by simp) x (by simp) hxy.symm hle
          refine ⟨y.1, κ, g, k0, k1, ?_⟩
          rw [Finset.image_insert, Finset.image_singleton, ← e, Finset.pair_comm]
          rw [ex, ey, hl, hl]

end Bridge

end FUSSI2

namespace FUSSI2

open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED FUSSPL

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the coordinates of the plane -/
noncomputable def L1 (M : CoxeterMatrix B) (k j : B) (h : ℕ) : (ℝ × ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  (LinearMap.toSpanSingleton ℝ _ (TWM.fundW M k)).coprod (LinearMap.toSpanSingleton ℝ _ (fv M k j h))

theorem L1_apply (k j : B) (h : ℕ) (a b : ℝ) : L1 M k j h (a, b) = a • TWM.fundW M k + b • fv M k j h := rfl

include cs in
theorem L1_equiv {k j : B} (hkj : k ≠ j) {h : ℕ} (hh : 3 ≤ h) (hB : Fintype.card B = 2) : ∃ f : (ℝ × ℝ) ≃ₗ[ℝ] (B →₀ ℝ), ∀ a b, f (a, b) = a • TWM.fundW M k + b • fv M k j h := by
  have inj : Function.Injective (L1 M k j h) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ e
    rw [L1_apply] at e
    have s0 := (sψ (h := h) hh).ne'
    have w := weight_pair cs
    have e1 := congrArg (F16.CoxeterMatrix.geometricForm M (simpleRoot j)) e
    have e2 := congrArg (F16.CoxeterMatrix.geometricForm M (simpleRoot k)) e
    unfold fv at e1 e2
    simp only [map_add, map_sub, map_smul, smul_eq_mul, w, if_true, if_neg hkj, if_neg hkj.symm, map_zero, mul_zero, zero_add, sub_zero] at e1 e2
    have hb : b = 0 := by
      rcases mul_eq_zero.1 e1 with h1 | h1
      · exact h1
      · exact absurd h1 (mul_ne_zero (inv_ne_zero s0) (by norm_num))
    rw [hb] at e2
    have ha : a = 0 := by linarith
    rw [ha, hb]; rfl
  have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (B →₀ ℝ) := by
    rw [Module.finrank_finsupp_self, hB, Module.finrank_prod, Module.finrank_self]
  exact ⟨LinearMap.linearEquivOfInjective (L1 M k j h) inj hd, fun a b => rfl⟩

end Main

end FUSSI2
