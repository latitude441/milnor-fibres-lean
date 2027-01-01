/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step16.CpfApi
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step44.Vert

@[expose] public section

/-!
# The first two and the last coefficients in the window of a column

HAND PROOF. A label `a` has a level from `0` to `h + 1`, and its lift with the index `z` has the time `lev(a) + z(h + 2)` and the vector `(-c)^z a`. `b` is a label, and `b = ∑ g_a a(t)` is an expansion in the lifts of a cluster `C` with the times in the window `[lev(b) - h, lev(b) + 1]`. The elapsed time of `a` is
`E = lev(b) + 1 - t`. The claim (`bt`): `g_a = 0` if `E = 0`; if `E = 1` and `g_a ≠ 0`, the lift is `b`; if `E = h + 1` and `g_a ≠ 0`, the lift is `-b`. If the lifts are independent, then in the last two cases `g_a` is `1` or `-1` and all other coefficients are 0.
(1) The levels: the rotation `R` adds 2 to the level modulo `h + 2`. The levels `0`, `1`, `h`, `h + 1` are the sets of the `-α_j` (white), `α_j` (black), `α_j` (white), `-α_j` (black). (2) Rotation (`core`): below the level `h` the rotation of `b` is `c b`, and the rotation of all labels moves the lifts by `c` and all times by 2, so it keeps the
elapsed times and the coefficients. So it is sufficient to have `b` at the level `h` or `h + 1`; this is an induction on `h + 1 - lev(b)`. (3) `b = α_i` at the level `h` (`s5`): all indices `z` are 0. If `E = 0`, then `a = -α_j` with `j` black. Each other member of the cluster has the coordinate 0 at `j`
(`coord_zero`), and so has `b`; so `g_a = 0`. If `E = h + 1`, then `a = -α_k` with `k` white, and the coordinate at `k` gives `g_a = 0` for `k ≠ i`. If `E = 1`, then `a = α_k` with `k` white; apply `c` and take the coordinate at `k`: the rotated members other than `-α_k` are compatible with `-α_k` and have the
coordinate 0, so `g_a = 0` for `k ≠ i`. (4) `b = -α_i` at the level `h + 1` (`s6`): the same kind of argument by coordinates, with the two colours exchanged and with the inverse of `c`; the members of the level 0 occur with the index 1, and this case is split off. (5) If the lifts are independent, the expansion of `b` as `±` one lift is
the only one, so all other coefficients are 0.

FIDELITY. A support file. It states no printed result. `W` is any finite irreducible Coxeter group with any two-colouring. The independence of the lifts is a hypothesis only in the last clause.
-/

set_option maxHeartbeats 1000000

namespace LFNBT

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

noncomputable def levl [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  sInf {i : ℕ | i ≤ χ.order + 1 ∧ a ∈ lev χ i}

/-- The bipartite Coxeter element `c = c_b c_w` (`c_b` = product of the black, `c_w` of the white
simple reflections; black = colour `true`). -/
noncomputable def cox [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : W :=
  χ.prod true * χ.prod false

/-- The lift of the label `a` at the time `t = lev(a) + z L` (`L = h + 2`): the vector
`a(t) = (-c)^z a = (-1)^z σ(c^z) a`, `σ` the geometric representation. -/
noncomputable def lift [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ)
    (z : ℤ) : B →₀ ℝ :=
  ((-1 : ℝ) ^ z) • CoxeterSystem.geometricRepresentation cs (cox χ ^ z) a

/-- The time `t = lev(a) + z L` of the lift of `a` with index `z` (`L = h + 2`, `h = χ.order`). -/
noncomputable def time [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ)
    (z : ℤ) : ℤ :=
  (levl χ a : ℤ) + z * ((χ.order : ℤ) + 2)

/-- The time of `a` lies in the window of the column `b`: `lev(b) - h ≤ t ≤ lev(b) + 1` (this fixes
`t = t_ab`, the one time of `a` in the window). -/
def InWindow [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) (z : ℤ) :
    Prop :=
  (levl χ b : ℤ) - (χ.order : ℤ) ≤ time χ a z ∧ time χ a z ≤ (levl χ b : ℤ) + 1

/-- The elapsed time `E_ab = lev(b) + 1 - t_ab`. -/
noncomputable def elapsed [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (a b : B →₀ ℝ) (z : ℤ) : ℤ :=
  (levl χ b : ℤ) + 1 - time χ a z

def BT : Prop :=
  ∀ (B W : Type) [Group W] (M : CoxeterMatrix B) [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs), IsIrreducible M →
    ∀ C D : Finset (B →₀ ℝ), IsCluster χ C → IsCluster χ D →
    ∀ b ∈ D, ∀ z : (B →₀ ℝ) → ℤ, (∀ a ∈ C, InWindow χ a b (z a)) →
    ∀ g : (B →₀ ℝ) → ℝ, b = ∑ a ∈ C, g a • lift χ a (z a) →
    ∀ a ∈ C,
      (elapsed χ a b (z a) = 0 → g a = 0) ∧
      (elapsed χ a b (z a) = 1 → g a ≠ 0 → lift χ a (z a) = b ∧
        (LinearIndependent ℝ (fun x : C => lift χ (x : B →₀ ℝ) (z x)) →
          g a = 1 ∧ ∀ a' ∈ C, a' ≠ a → g a' = 0)) ∧
      (elapsed χ a b (z a) = (χ.order : ℤ) + 1 → g a ≠ 0 → lift χ a (z a) = -b ∧
        (LinearIndependent ℝ (fun x : C => lift χ (x : B →₀ ℝ) (z x)) →
          g a = -1 ∧ ∀ a' ∈ C, a' ≠ a → g a' = 0))

end LFNBT

namespace LFNBTAux

open F16 LFNBT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem sr_apply_ne {i j : B} (h : j ≠ i) : (simpleRoot i : B →₀ ℝ) j = 0 := by
  classical
  unfold simpleRoot
  rw [Finsupp.single_apply, if_neg (fun e => h e.symm)]

theorem sr_self (i : B) : (simpleRoot i : B →₀ ℝ) i = 1 := F16.Glue.simpleRoot_apply_self i

theorem ne_of_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : χ.colour i ≠ χ.colour j) : i ≠ j := fun e => h (by rw [e])

theorem kspec [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hL : F44.LevelsL1 χ) (a : B →₀ ℝ) (ha : a ∈ aPos cs) :
    levl χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levl χ a) ∧
      ∀ i, i ≤ χ.order + 1 → a ∈ lev χ i → i = levl χ a := by
  obtain ⟨i0, hi0, huq⟩ := hL.2.1 a ha
  have hmem : levl χ a ∈ {i : ℕ | i ≤ χ.order + 1 ∧ a ∈ lev χ i} :=
    Nat.sInf_mem ⟨i0, hi0⟩
  exact ⟨hmem.1, hmem.2, fun i hi hai => (huq i ⟨hi, hai⟩).trans (huq _ hmem).symm⟩

theorem mem_lev0 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B)
    (hi : χ.colour i = false) : -simpleRoot i ∈ lev χ 0 :=
  (F44.Bridge.mem_lev_zero χ _).2 ⟨i, hi, rfl⟩

theorem mem_lev1 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (j : B)
    (hj : χ.colour j = true) : simpleRoot j ∈ lev χ 1 :=
  (F44.Bridge.mem_lev_one χ _).2 ⟨j, hj, rfl⟩

theorem lev_neg_white [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B)
    (hi : χ.colour i = false) : levl χ (-simpleRoot i) = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨Nat.zero_le _, mem_lev0 χ i hi⟩)

theorem lev_black [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (j : B)
    (hj : χ.colour j = true) : levl χ (simpleRoot j) = 1 := by
  have h1 : (1 : ℕ) ∈ {i : ℕ | i ≤ χ.order + 1 ∧ simpleRoot j ∈ lev χ i} :=
    ⟨by omega, mem_lev1 χ j hj⟩
  apply le_antisymm (Nat.sInf_le h1)
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rcases Nat.sInf_eq_zero.1 h0 with h | h
  · obtain ⟨k, -, hk⟩ := (F44.Bridge.mem_lev_zero χ _).1 h.2
    exact F44.Vert.simpleRoot_ne_neg j k hk
  · rw [h] at h1
    simp at h1

theorem mod_aux (k h : ℕ) (hk : k ≤ h + 1) :
    (k + 2) % (h + 2) = if k < h then k + 2 else k - h := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem lev_rot [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hL : F44.LevelsL1 χ) (a : B →₀ ℝ) (ha : a ∈ aPos cs) :
    levl χ (Rphi χ a) = (levl χ a + 2) % (χ.order + 2) := by
  obtain ⟨hk, hak, -⟩ := kspec χ hL a ha
  have hlt : (levl χ a + 2) % (χ.order + 2) ≤ χ.order + 1 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have hR : Rphi χ a ∈ lev χ ((levl χ a + 2) % (χ.order + 2)) := by
    rw [← hL.2.2 _ hk]
    exact ⟨a, hak, rfl⟩
  have hRa : Rphi χ a ∈ aPos cs := hL.1 _ hlt hR
  exact ((kspec χ hL _ hRa).2.2 _ hlt hR).symm

theorem lev_white [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hL : F44.LevelsL1 χ) (i : B) (hi : χ.colour i = false) :
    levl χ (simpleRoot i) = χ.order := by
  have ha := F44.Vert.simpleRoot_mem_aPos cs i
  have h := lev_rot χ hL _ ha
  have hk := (kspec χ hL _ ha).1
  rw [F44.Vert.rphi_white χ hi, lev_neg_white χ i hi, mod_aux _ _ hk] at h
  split_ifs at h with hlt <;> omega

theorem lev_neg_black [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hL : F44.LevelsL1 χ) (k : B) (hk : χ.colour k = true) :
    levl χ (-simpleRoot k) = χ.order + 1 := by
  have ha := F44.Vert.neg_simpleRoot_mem_aPos cs k
  have h := lev_rot χ hL _ ha
  have hk' := (kspec χ hL _ ha).1
  rw [F44.Vert.rphi_black χ hk, lev_black χ k hk, mod_aux _ _ hk'] at h
  split_ifs at h with hlt <;> omega

theorem rphi_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Rphi χ a ∈ aPos cs :=
  Finset.mem_coe.1 ((F44.Bridge.rphi_bijOn cs χ).mapsTo (Finset.mem_coe.2 ha))

theorem rphi_inj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a a' : B →₀ ℝ} (ha : a ∈ aPos cs) (ha' : a' ∈ aPos cs) (h : Rphi χ a = Rphi χ a') : a = a' :=
  (F44.Bridge.rphi_bijOn cs χ).injOn (Finset.mem_coe.2 ha) (Finset.mem_coe.2 ha') h

theorem lev0 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hL : F44.LevelsL1 χ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) (h0 : levl χ a = 0) :
    ∃ j, χ.colour j = false ∧ a = -simpleRoot j := by
  have := (kspec χ hL a ha).2.1
  rw [h0] at this
  exact (F44.Bridge.mem_lev_zero χ a).1 this

theorem lev1 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hL : F44.LevelsL1 χ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) (h1 : levl χ a = 1) :
    ∃ j, χ.colour j = true ∧ a = simpleRoot j := by
  have := (kspec χ hL a ha).2.1
  rw [h1] at this
  exact (F44.Bridge.mem_lev_one χ a).1 this

/-- S1: level `h` is `Π_w`. -/
theorem levh [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hL : F44.LevelsL1 χ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) (hh : levl χ a = χ.order) :
    ∃ j, χ.colour j = false ∧ a = simpleRoot j := by
  have hR := lev_rot χ hL a ha
  rw [hh, mod_aux _ _ (by omega), if_neg (by omega)] at hR
  have hR0 : levl χ (Rphi χ a) = 0 := by rw [hR]; omega
  obtain ⟨j, hj, hRj⟩ := lev0 χ hL (rphi_mem cs χ ha) hR0
  refine ⟨j, hj, rphi_inj cs χ ha (F44.Vert.simpleRoot_mem_aPos cs j) ?_⟩
  rw [hRj, F44.Vert.rphi_white χ hj]

/-- S1: level `h + 1` is `-Π_b`. -/
theorem levh1 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hL : F44.LevelsL1 χ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) (hh : levl χ a = χ.order + 1) :
    ∃ j, χ.colour j = true ∧ a = -simpleRoot j := by
  have hR := lev_rot χ hL a ha
  rw [hh, mod_aux _ _ (by omega), if_neg (by omega)] at hR
  have hR1 : levl χ (Rphi χ a) = 1 := by rw [hR]; omega
  obtain ⟨j, hj, hRj⟩ := lev1 χ hL (rphi_mem cs χ ha) hR1
  refine ⟨j, hj, rphi_inj cs χ ha (F44.Vert.neg_simpleRoot_mem_aPos cs j) ?_⟩
  rw [hRj, F44.Vert.rphi_black χ hj]

/-- Below level `h`, `R = c` and the level grows by `2`. -/
theorem low [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hL : F44.LevelsL1 χ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) (hlt : levl χ a < χ.order) :
    Rphi χ a = CoxeterSystem.geometricRepresentation cs (cox χ) a ∧
      levl χ (Rphi χ a) = levl χ a + 2 := by
  have h1 : ¬∃ i, χ.colour i = false ∧ a = simpleRoot i := by
    rintro ⟨i, hi, rfl⟩
    rw [lev_white χ hL i hi] at hlt
    omega
  have h2 : ¬∃ i, χ.colour i = true ∧ a = -simpleRoot i := by
    rintro ⟨i, hi, rfl⟩
    rw [lev_neg_black χ hL i hi] at hlt
    omega
  refine ⟨F44.Vert.rphi_other χ h1 h2, ?_⟩
  rw [lev_rot χ hL a ha, mod_aux _ _ (kspec χ hL a ha).1, if_pos hlt]

/-- At levels `h` and `h + 1`, `R a = -a` and the level drops by `h`. -/
theorem high [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hL : F44.LevelsL1 χ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) (hlt : ¬ levl χ a < χ.order) :
    Rphi χ a = -a ∧ levl χ (Rphi χ a) + (χ.order + 2) = levl χ a + 2 := by
  have hle := (kspec χ hL a ha).1
  rcases (show levl χ a = χ.order ∨ levl χ a = χ.order + 1 by omega) with hh | hh
  · obtain ⟨j, hj, rfl⟩ := levh χ hL ha hh
    rw [F44.Vert.rphi_white χ hj, lev_neg_white χ j hj, lev_white χ hL j hj]
    exact ⟨rfl, by omega⟩
  · obtain ⟨j, hj, rfl⟩ := levh1 χ hL ha hh
    rw [F44.Vert.rphi_black χ hj, lev_black χ j hj, lev_neg_black χ hL j hj, neg_neg]
    exact ⟨rfl, by omega⟩

theorem lift_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    lift χ a 0 = a := by
  unfold lift
  rw [zpow_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply]

theorem cox_comm [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : ℤ) :
    cox χ ^ z * cox χ = cox χ * cox χ ^ z :=
  ((Commute.refl (cox χ)).zpow_left z).eq

theorem lift_cox [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : B →₀ ℝ) (z : ℤ) :
    lift χ (CoxeterSystem.geometricRepresentation cs (cox χ) v) z =
      CoxeterSystem.geometricRepresentation cs (cox χ) (lift χ v z) := by
  unfold lift
  rw [LinearMap.map_smul, ← F16.Glue.geometricRepresentation_mul_apply,
    ← F16.Glue.geometricRepresentation_mul_apply, cox_comm]

theorem lift_neg_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : B →₀ ℝ)
    (z : ℤ) :
    lift χ (-v) (z + 1) = CoxeterSystem.geometricRepresentation cs (cox χ) (lift χ v z) := by
  unfold lift
  rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_add_one, cox_comm,
    F16.Glue.geometricRepresentation_mul_apply, LinearMap.map_smul]
  simp only [map_neg, mul_neg_one, neg_smul, smul_neg, neg_neg]

theorem lift_one_neg [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : B →₀ ℝ) :
    lift χ (-v) 1 = CoxeterSystem.geometricRepresentation cs (cox χ) v := by
  have := lift_neg_succ χ v 0
  rw [zero_add, lift_zero] at this
  exact this

theorem lin_sum_apply (T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) {ι : Type} [Fintype ι] (g : ι → ℝ)
    (v : ι → B →₀ ℝ) (k : B) :
    (T (∑ q, g q • v q)) k = ∑ q, g q * (T (v q)) k := by
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [LinearMap.map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem sum_apply' {ι : Type} [Fintype ι] (g : ι → ℝ) (v : ι → B →₀ ℝ) (k : B) :
    (∑ q, g q • v q) k = ∑ q, g q * (v q) k := by
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Finsupp.smul_apply, smul_eq_mul]

theorem cls_other [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) {k : B}
    (hk : χ.colour k ≠ e) (v : B →₀ ℝ) :
    (CoxeterSystem.geometricRepresentation cs (χ.prod e) v) k = v k := by
  rw [F44.Bridge.prod_apply cs χ e v, Finsupp.sub_apply, Finsupp.finsetSum_apply,
    Finset.sum_eq_zero, sub_zero]
  intro i hi
  have hik : i ≠ k := by
    intro e'
    apply hk
    rw [← e']
    exact (Finset.mem_filter.1 hi).2
  rw [Finsupp.smul_apply, sr_apply_ne (Ne.symm hik), smul_zero]

theorem cls_same [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) {k : B}
    (hk : χ.colour k = e) (v : B →₀ ℝ) :
    (CoxeterSystem.geometricRepresentation cs (χ.prod e) v) k =
      v k - 2 * CoxeterMatrix.geometricForm M (simpleRoot k) v := by
  rw [F44.Bridge.prod_apply cs χ e v, Finsupp.sub_apply, Finsupp.finsetSum_apply,
    Finset.sum_eq_single k]
  · rw [Finsupp.smul_apply, sr_self, smul_eq_mul, mul_one]
  · intro i _ hik
    rw [Finsupp.smul_apply, sr_apply_ne (Ne.symm hik), smul_zero]
  · intro hk'
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) hk'

/-- `[c v]_k = v_k - 2 B(α_k, v)` for `k` white. -/
theorem phiW [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {k : B}
    (hk : χ.colour k = false) (v : B →₀ ℝ) :
    (CoxeterSystem.geometricRepresentation cs (cox χ) v) k =
      v k - 2 * CoxeterMatrix.geometricForm M (simpleRoot k) v := by
  unfold cox
  rw [F16.Glue.geometricRepresentation_mul_apply, cls_other cs χ true (by rw [hk]; decide),
    cls_same cs χ false hk]

/-- `[c_w c_b v]_k = v_k - 2 B(α_k, v)` for `k` black. -/
theorem phiB [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {k : B}
    (hk : χ.colour k = true) (v : B →₀ ℝ) :
    (CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) v) k =
      v k - 2 * CoxeterMatrix.geometricForm M (simpleRoot k) v := by
  rw [F16.Glue.geometricRepresentation_mul_apply, cls_other cs χ false (by rw [hk]; decide),
    cls_same cs χ true hk]

theorem phiW_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {k : B}
    (hk : χ.colour k = false) :
    (CoxeterSystem.geometricRepresentation cs (cox χ) (simpleRoot k)) k = -1 := by
  rw [phiW cs χ hk, sr_self, F16.Glue.geometricForm_simpleRoot_self]
  norm_num

theorem phiW_other [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {k m : B}
    (hk : χ.colour k = false) (hm : χ.colour m = false) (hkm : k ≠ m) :
    (CoxeterSystem.geometricRepresentation cs (cox χ) (simpleRoot m)) k = 0 := by
  rw [phiW cs χ hk, sr_apply_ne hkm,
    F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hkm (hk.trans hm.symm)]
  norm_num

theorem phiB_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {k : B}
    (hk : χ.colour k = true) :
    (CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (simpleRoot k)) k = -1 := by
  rw [phiB cs χ hk, sr_self, F16.Glue.geometricForm_simpleRoot_self]
  norm_num

theorem phiB_other [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {k m : B}
    (hk : χ.colour k = true) (hm : χ.colour m = true) (hkm : k ≠ m) :
    (CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (simpleRoot m)) k = 0 := by
  rw [phiB cs χ hk, sr_apply_ne hkm,
    F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hkm (hk.trans hm.symm)]
  norm_num

/-- `c_w c_b c = 1`. -/
theorem d_cox [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true)
      (CoxeterSystem.geometricRepresentation cs (cox χ) v) = v := by
  unfold cox
  rw [← F16.Glue.geometricRepresentation_mul_apply]
  have e : χ.prod false * χ.prod true * (χ.prod true * χ.prod false) = 1 := by
    rw [mul_assoc, ← mul_assoc (χ.prod true), F44.Bridge.prod_mul_self cs χ true, one_mul,
      F44.Bridge.prod_mul_self cs χ false]
  rw [e, F16.Glue.geometricRepresentation_one_apply]

/-- The negative-simple rule in the form used: `x ≠ -α_j` compatible with `-α_j` has `x_j = 0`. -/
theorem coord_zero [Fintype B] [Finite W] {cs : CoxeterSystem M W} (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {j : B} {x : B →₀ ℝ} (hx : x ∈ aPos cs) (hne : x ≠ -simpleRoot j)
    (hc : Compat χ (-simpleRoot j) x) : x j = 0 := by
  rcases (F44.Bridge.mem_aPos cs x).1 hx with hp | ⟨m, rfl⟩
  · exact (F44.Bridge.compat_neg_simpleRoot cs hirr χ j hp).1 hc
  · have hmj : m ≠ j := fun e => hne (by rw [e])
    rw [Finsupp.neg_apply, sr_apply_ne (Ne.symm hmj), neg_zero]

/-- The conclusion for one row `p` of an indexed family. -/
def Concl [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : B →₀ ℝ) {ι : Type}
    (f : ι → B →₀ ℝ) (z : ι → ℤ) (g : ι → ℝ) (p : ι) : Prop :=
  (elapsed χ (f p) b (z p) = 0 → g p = 0) ∧
  (elapsed χ (f p) b (z p) = 1 → g p ≠ 0 → lift χ (f p) (z p) = b) ∧
  (elapsed χ (f p) b (z p) = (χ.order : ℤ) + 1 → g p ≠ 0 → lift χ (f p) (z p) = -b)

theorem zwin (la lb hh z : ℤ) (h0a : 0 ≤ la) (ha : la ≤ hh + 1) (h0b : 0 ≤ lb) (hb : lb ≤ hh + 1)
    (hh0 : 0 ≤ hh) (w1 : lb - hh ≤ la + z * (hh + 2)) (w2 : la + z * (hh + 2) ≤ lb + 1) :
    z = -1 ∨ z = 0 ∨ z = 1 := by
  by_cases hz : z ≤ -2
  · nlinarith [mul_nonneg (show (0 : ℤ) ≤ -2 - z by linarith) (show (0 : ℤ) ≤ hh + 2 by linarith)]
  by_cases hz' : 2 ≤ z
  · nlinarith [mul_nonneg (show (0 : ℤ) ≤ z - 2 by linarith) (show (0 : ℤ) ≤ hh + 2 by linarith)]
  omega

/-- The sum of a family at a coordinate where one member is `-α_j`. -/
theorem coord_sum [Fintype B] [Finite W] {cs : CoxeterSystem M W} (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {ι : Type} [Fintype ι] (f : ι → B →₀ ℝ) (hf : ∀ i, f i ∈ aPos cs)
    (hinj : Function.Injective f) (hcomp : ∀ i j, i ≠ j → Compat χ (f i) (f j))
    (g : ι → ℝ) (u : ι → B →₀ ℝ) {q : ι} {j : B} (hq : f q = -simpleRoot j) (huq : u q = f q)
    (hu : ∀ r, r ≠ q → u r j = 0 ∨ g r = 0) :
    (∑ r, g r • u r) j = -g q := by
  rw [sum_apply', Finset.sum_eq_single q]
  · rw [huq, hq, Finsupp.neg_apply, sr_self]
    ring
  · intro r _ hrq
    rcases hu r hrq with h | h
    · rw [h, mul_zero]
    · rw [h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- S5: the column at level `h` (`b = α_i`, `i` white). -/
theorem s5 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hL : F44.LevelsL1 χ) (b : B →₀ ℝ) (hb : b ∈ aPos cs)
    (hlb : levl χ b = χ.order) (ι : Type) [Fintype ι] (f : ι → B →₀ ℝ)
    (hf : ∀ i, f i ∈ aPos cs) (hinj : Function.Injective f)
    (hcomp : ∀ i j, i ≠ j → Compat χ (f i) (f j)) (z : ι → ℤ)
    (hz : ∀ i, InWindow χ (f i) b (z i)) (g : ι → ℝ)
    (hg : b = ∑ i, g i • lift χ (f i) (z i)) (p : ι) : Concl χ b f z g p := by
  have hz0 : ∀ q, z q = 0 := by
    intro q
    obtain ⟨w1, w2⟩ := hz q
    unfold time at w1 w2
    rw [hlb] at w1 w2
    have hla := (kspec χ hL (f q) (hf q)).1
    rcases zwin (levl χ (f q)) (χ.order) (χ.order) (z q) (by positivity) (by exact_mod_cast hla)
      (by positivity) (by omega) (by positivity) w1 w2 with e | e | e
    · rw [e] at w1
      omega
    · exact e
    · rw [e] at w2
      omega
  have hlift : ∀ q, lift χ (f q) (z q) = f q := fun q => by rw [hz0 q, lift_zero]
  have hel : ∀ q, elapsed χ (f q) b (z q) = (χ.order : ℤ) + 1 - levl χ (f q) := by
    intro q
    unfold elapsed time
    rw [hz0 q, hlb]
    ring
  have hg' : b = ∑ q, g q • f q := by
    rw [hg]
    exact Finset.sum_congr rfl (fun q _ => by rw [hlift q])
  obtain ⟨i, hi, rfl⟩ := levh χ hL hb hlb
  have pa : ∀ q, elapsed χ (f q) (simpleRoot i) (z q) = 0 → g q = 0 := by
    intro q hE
    rw [hel q] at hE
    have hla := (kspec χ hL (f q) (hf q)).1
    obtain ⟨j, hj, hfj⟩ := levh1 χ hL (hf q) (by omega)
    have hji : j ≠ i := ne_of_colour χ (by rw [hj, hi]; decide)
    have hc := congrArg (fun v : B →₀ ℝ => v j) hg'
    try simp only at hc
    rw [coord_sum hirr χ f hf hinj hcomp g f hfj rfl (fun r hr => Or.inl (coord_zero hirr χ (hf r)
      (by rw [← hfj]; exact hinj.ne hr) (by rw [← hfj]; exact hcomp q r (Ne.symm hr)))),
      sr_apply_ne hji] at hc
    linarith
  refine ⟨pa p, ?_, ?_⟩
  ·
    intro hE hg0
    rw [hel p] at hE
    obtain ⟨k, hk, hfk⟩ := levh χ hL (hf p) (by omega)
    rw [hlift p, hfk]
    by_cases hki : k = i
    · rw [hki]
    exfalso
    apply hg0
    have hc := congrArg (fun v : B →₀ ℝ =>
      (CoxeterSystem.geometricRepresentation cs (cox χ) v) k) hg'
    try simp only at hc
    rw [lin_sum_apply, phiW_other cs χ hk hi hki, Finset.sum_eq_single p] at hc
    · rw [hfk, phiW_self cs χ hk] at hc
      linarith
    · intro q _ hqp
      by_cases hq1 : levl χ (f q) = χ.order + 1
      · rw [pa q (by rw [hel q, hq1]; push_cast; ring), zero_mul]
      by_cases hq2 : ∃ m, χ.colour m = false ∧ f q = simpleRoot m
      · obtain ⟨m, hm, hfm⟩ := hq2
        have hkm : k ≠ m := by
          intro e
          apply hqp
          apply hinj
          rw [hfm, hfk, e]
        rw [hfm, phiW_other cs χ hk hm hkm, mul_zero]
      · have hq3 : ¬∃ m, χ.colour m = true ∧ f q = -simpleRoot m := by
          rintro ⟨m, hm, hfm⟩
          apply hq1
          rw [hfm, lev_neg_black χ hL m hm]
        have hR := F44.Vert.rphi_other χ hq2 hq3
        have hcR : Compat χ (Rphi χ (f p)) (Rphi χ (f q)) :=
          (F44.Bridge.compat_rphi cs hirr χ (hf p) (hf q) (hinj.ne (Ne.symm hqp))).2
            (hcomp p q (Ne.symm hqp))
        rw [hfk, F44.Vert.rphi_white χ hk] at hcR
        have hne : Rphi χ (f q) ≠ -simpleRoot k := by
          intro e
          apply hqp
          apply hinj
          apply rphi_inj cs χ (hf q) (hf p)
          rw [e, hfk, F44.Vert.rphi_white χ hk]
        have h0 := coord_zero hirr χ (rphi_mem cs χ (hf q)) hne hcR
        rw [hR] at h0
        rw [show (CoxeterSystem.geometricRepresentation cs (cox χ) (f q)) k = 0 from h0, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ p) h
  ·
    intro hE hg0
    rw [hel p] at hE
    have hla := (kspec χ hL (f p) (hf p)).1
    obtain ⟨k, hk, hfk⟩ := lev0 χ hL (hf p) (by omega)
    have hc := congrArg (fun v : B →₀ ℝ => v k) hg'
    try simp only at hc
    rw [coord_sum hirr χ f hf hinj hcomp g f hfk rfl (fun r hr => Or.inl (coord_zero hirr χ (hf r)
      (by rw [← hfk]; exact hinj.ne hr) (by rw [← hfk]; exact hcomp p r (Ne.symm hr))))] at hc
    rw [hlift p, hfk]
    by_cases hki : k = i
    · rw [hki]
    exfalso
    apply hg0
    rw [sr_apply_ne hki] at hc
    linarith

/-- S6: the column at level `h + 1` (`b = -α_i`, `i` black). -/
theorem s6 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hL : F44.LevelsL1 χ) (b : B →₀ ℝ) (hb : b ∈ aPos cs)
    (hlb : levl χ b = χ.order + 1) (ι : Type) [Fintype ι] (f : ι → B →₀ ℝ)
    (hf : ∀ i, f i ∈ aPos cs) (hinj : Function.Injective f)
    (hcomp : ∀ i j, i ≠ j → Compat χ (f i) (f j)) (z : ι → ℤ)
    (hz : ∀ i, InWindow χ (f i) b (z i)) (g : ι → ℝ)
    (hg : b = ∑ i, g i • lift χ (f i) (z i)) (p : ι) : Concl χ b f z g p := by
  have hcase : ∀ q, (levl χ (f q) = 0 ∧ z q = 1) ∨ (1 ≤ levl χ (f q) ∧ z q = 0) := by
    intro q
    obtain ⟨w1, w2⟩ := hz q
    unfold time at w1 w2
    rw [hlb] at w1 w2
    push_cast at w1 w2
    have hla := (kspec χ hL (f q) (hf q)).1
    rcases zwin (levl χ (f q)) (χ.order + 1) (χ.order) (z q) (by positivity)
      (by exact_mod_cast hla) (by positivity) (by omega) (by positivity) w1 w2 with e | e | e
    · rw [e] at w1
      omega
    · rw [e] at w1
      right
      exact ⟨by omega, e⟩
    · rw [e] at w2
      left
      exact ⟨by omega, e⟩
  have hel : ∀ q, elapsed χ (f q) b (z q) =
      (χ.order : ℤ) + 2 - levl χ (f q) - z q * ((χ.order : ℤ) + 2) := by
    intro q
    unfold elapsed time
    rw [hlb]
    push_cast
    ring
  obtain ⟨i, hi, rfl⟩ := levh1 χ hL hb hlb
  have hl0 : ∀ q, levl χ (f q) = 0 → z q = 1 → ∃ m, χ.colour m = false ∧
      f q = -simpleRoot m ∧ lift χ (f q) (z q) =
        CoxeterSystem.geometricRepresentation cs (cox χ) (simpleRoot m) := by
    intro q h0 hz1
    obtain ⟨m, hm, hfm⟩ := lev0 χ hL (hf q) h0
    exact ⟨m, hm, hfm, by rw [hz1, hfm, lift_one_neg]⟩
  have hl1 : ∀ q, z q = 0 → lift χ (f q) (z q) = f q := fun q hz0 => by rw [hz0, lift_zero]
  have pa : ∀ q, elapsed χ (f q) (-simpleRoot i) (z q) = 0 → g q = 0 := by
    intro q hE
    rw [hel q] at hE
    have hla := (kspec χ hL (f q) (hf q)).1
    rcases hcase q with ⟨h0, hz1⟩ | ⟨h1, hz0⟩
    · obtain ⟨m, hm, hfm, hlm⟩ := hl0 q h0 hz1
      have hmi : m ≠ i := ne_of_colour χ (by rw [hm, hi]; decide)
      have hc := congrArg (fun v : B →₀ ℝ => v m) hg
      try simp only at hc
      rw [sum_apply', Finset.sum_eq_single q] at hc
      · rw [hlm, phiW_self cs χ hm, Finsupp.neg_apply, sr_apply_ne hmi] at hc
        linarith
      · intro r _ hrq
        rcases hcase r with ⟨r0, rz1⟩ | ⟨r1, rz0⟩
        · obtain ⟨m', hm', hfm', hlm'⟩ := hl0 r r0 rz1
          have hmm : m ≠ m' := by
            intro e
            apply hrq
            apply hinj
            rw [hfm', hfm, e]
          rw [hlm', phiW_other cs χ hm hm' hmm, mul_zero]
        · rw [hl1 r rz0, coord_zero hirr χ (hf r) (by rw [← hfm]; exact hinj.ne hrq)
            (by rw [← hfm]; exact hcomp q r (Ne.symm hrq)), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ q) h
    · rw [hz0] at hE
      push_cast at hE
      omega
  refine ⟨pa p, ?_, ?_⟩
  ·
    intro hE hg0
    rw [hel p] at hE
    have hla := (kspec χ hL (f p) (hf p)).1
    rcases hcase p with ⟨h0, hz1⟩ | ⟨h1, hz0⟩
    · rw [hz1, h0] at hE
      push_cast at hE
      omega
    rw [hz0] at hE
    push_cast at hE
    obtain ⟨k, hk, hfk⟩ := levh1 χ hL (hf p) (by omega)
    rw [hl1 p hz0, hfk]
    by_cases hki : k = i
    · rw [hki]
    exfalso
    apply hg0
    have hc := congrArg (fun v : B →₀ ℝ => v k) hg
    try simp only at hc
    rw [coord_sum hirr χ f hf hinj hcomp g (fun q => lift χ (f q) (z q)) hfk (hl1 p hz0)
      (fun r hr => by
        rcases hcase r with ⟨r0, rz1⟩ | ⟨r1, rz0⟩
        · right
          exact pa r (by rw [hel r, r0, rz1]; push_cast; ring)
        · left
          try simp only
          rw [hl1 r rz0]
          exact coord_zero hirr χ (hf r) (by rw [← hfk]; exact hinj.ne hr)
            (by rw [← hfk]; exact hcomp p r (Ne.symm hr))),
      Finsupp.neg_apply, sr_apply_ne hki] at hc
    linarith
  ·
    intro hE hg0
    rw [hel p] at hE
    have hla := (kspec χ hL (f p) (hf p)).1
    rcases hcase p with ⟨h0, hz1⟩ | ⟨h1, hz0⟩
    · rw [hz1, h0] at hE
      push_cast at hE
      omega
    rw [hz0] at hE
    push_cast at hE
    obtain ⟨k, hk, hfk⟩ := lev1 χ hL (hf p) (by omega)
    rw [hl1 p hz0, hfk]
    by_cases hki : k = i
    · rw [hki, neg_neg]
    exfalso
    apply hg0
    have hc := congrArg (fun v : B →₀ ℝ =>
      (CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) v) k) hg
    try simp only at hc
    rw [lin_sum_apply, map_neg, Finsupp.neg_apply, phiB_other cs χ hk hi hki, neg_zero,
      Finset.sum_eq_single p] at hc
    · rw [hl1 p hz0, hfk, phiB_self cs χ hk] at hc
      linarith
    · intro q _ hqp
      rcases hcase q with ⟨q0, qz1⟩ | ⟨q1, qz0⟩
      · rw [pa q (by rw [hel q, q0, qz1]; push_cast; ring), zero_mul]
      rw [hl1 q qz0]
      by_cases hq2 : ∃ m, χ.colour m = true ∧ f q = simpleRoot m
      · obtain ⟨m, hm, hfm⟩ := hq2
        have hkm : k ≠ m := by
          intro e
          apply hqp
          apply hinj
          rw [hfm, hfk, e]
        rw [hfm, phiB_other cs χ hk hm hkm, mul_zero]
      · obtain ⟨y, hy, hRy⟩ := (F44.Bridge.rphi_bijOn cs χ).surjOn (Finset.mem_coe.2 (hf q))
        have hy' : y ∈ aPos cs := Finset.mem_coe.1 hy
        have hyk : y ≠ -simpleRoot k := by
          intro e
          apply hqp
          apply hinj
          rw [← hRy, e, F44.Vert.rphi_black χ hk, hfk]
        have hcy : Compat χ (-simpleRoot k) y := by
          have h1 := hcomp p q (Ne.symm hqp)
          rw [hfk, ← F44.Vert.rphi_black χ hk, ← hRy] at h1
          exact (F44.Bridge.compat_rphi cs hirr χ (F44.Vert.neg_simpleRoot_mem_aPos cs k) hy'
            (Ne.symm hyk)).1 h1
        have hy0 := coord_zero hirr χ hy' hyk hcy
        have hn1 : ¬∃ m, χ.colour m = false ∧ y = simpleRoot m := by
          rintro ⟨m, hm, rfl⟩
          rw [F44.Vert.rphi_white χ hm] at hRy
          rw [← hRy, lev_neg_white χ m hm] at q1
          omega
        have hn2 : ¬∃ m, χ.colour m = true ∧ y = -simpleRoot m := by
          rintro ⟨m, hm, rfl⟩
          rw [F44.Vert.rphi_black χ hm] at hRy
          exact hq2 ⟨m, hm, hRy.symm⟩
        have hRc := F44.Vert.rphi_other χ hn1 hn2
        rw [← hRy, show Rphi χ y = CoxeterSystem.geometricRepresentation cs (cox χ) y from hRc,
          d_cox, hy0, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ p) h

/-- The rotation step (S3) and the induction to a normal position (S4). -/
theorem core [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hL : F44.LevelsL1 χ) : ∀ (m : ℕ) (b : B →₀ ℝ), b ∈ aPos cs →
      levl χ b + m = χ.order + 1 →
      ∀ (ι : Type) [Fintype ι] (f : ι → B →₀ ℝ), (∀ i, f i ∈ aPos cs) → Function.Injective f →
        (∀ i j, i ≠ j → Compat χ (f i) (f j)) → ∀ z : ι → ℤ, (∀ i, InWindow χ (f i) b (z i)) →
        ∀ g : ι → ℝ, b = ∑ i, g i • lift χ (f i) (z i) → ∀ p, Concl χ b f z g p := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro b hb hbm ι _ f hf hinj hcomp z hz g hg p
  rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with h0 | h1 | h2
  · exact s6 cs hirr χ hL b hb (by omega) ι f hf hinj hcomp z hz g hg p
  · exact s5 cs hirr χ hL b hb (by omega) ι f hf hinj hcomp z hz g hg p
  obtain ⟨hRb, hlRb⟩ := low χ hL hb (by omega)
  let f' : ι → B →₀ ℝ := fun q => Rphi χ (f q)
  let z' : ι → ℤ := fun q => z q + if levl χ (f q) < χ.order then 0 else 1
  have hlift : ∀ q, lift χ (f' q) (z' q) =
      CoxeterSystem.geometricRepresentation cs (cox χ) (lift χ (f q) (z q)) := by
    intro q
    by_cases hq : levl χ (f q) < χ.order
    · show lift χ (Rphi χ (f q)) (z q + if levl χ (f q) < χ.order then 0 else 1) = _
      rw [if_pos hq, add_zero, (low χ hL (hf q) hq).1, lift_cox]
    · show lift χ (Rphi χ (f q)) (z q + if levl χ (f q) < χ.order then 0 else 1) = _
      rw [if_neg hq, (high χ hL (hf q) hq).1, lift_neg_succ]
  have htime : ∀ q, time χ (f' q) (z' q) = time χ (f q) (z q) + 2 := by
    intro q
    show time χ (Rphi χ (f q)) (z q + if levl χ (f q) < χ.order then 0 else 1) = _
    unfold time
    by_cases hq : levl χ (f q) < χ.order
    · rw [if_pos hq, add_zero, (low χ hL (hf q) hq).2]
      push_cast
      ring
    · rw [if_neg hq]
      have e := congrArg (fun n : ℕ => (n : ℤ)) (high χ hL (hf q) hq).2
      push_cast at e
      linear_combination e
  have hRbmem : Rphi χ b ∈ aPos cs := rphi_mem cs χ hb
  have hf' : ∀ q, f' q ∈ aPos cs := fun q => rphi_mem cs χ (hf q)
  have hinj' : Function.Injective f' := fun q r e => hinj (rphi_inj cs χ (hf q) (hf r) e)
  have hcomp' : ∀ q r, q ≠ r → Compat χ (f' q) (f' r) := fun q r hqr =>
    (F44.Bridge.compat_rphi cs hirr χ (hf q) (hf r) (hinj.ne hqr)).2 (hcomp q r hqr)
  have hz' : ∀ q, InWindow χ (f' q) (Rphi χ b) (z' q) := by
    intro q
    obtain ⟨w1, w2⟩ := hz q
    unfold InWindow
    rw [htime q, hlRb]
    push_cast
    constructor <;> linarith
  have hel : ∀ q, elapsed χ (f' q) (Rphi χ b) (z' q) = elapsed χ (f q) b (z q) := by
    intro q
    unfold elapsed
    rw [htime q, hlRb]
    push_cast
    ring
  have hg' : Rphi χ b = ∑ q, g q • lift χ (f' q) (z' q) := by
    rw [hRb, hg, map_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [LinearMap.map_smul, hlift q]
  obtain ⟨ka, kb, kc⟩ := ih (m - 2) (by omega) (Rphi χ b) hRbmem (by rw [hlRb]; omega) ι f' hf'
    hinj' hcomp' z' hz' g hg' p
  refine ⟨fun hE => ka (by rw [hel p]; exact hE), fun hE hg0 => ?_, fun hE hg0 => ?_⟩
  · have e := kb (by rw [hel p]; exact hE) hg0
    rw [hlift p, hRb] at e
    exact F16.Glue.geometricRepresentation_apply_injective cs _ e
  · have e := kc (by rw [hel p]; exact hE) hg0
    rw [hlift p, hRb, ← map_neg] at e
    exact F16.Glue.geometricRepresentation_apply_injective cs _ e

theorem bt : LFNBT.BT := by
  intro B W _ M _ _ cs χ hirr C D hC hD b hbD z hz g hg a haC
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  have hCf := (F16.CpfApi.mem_gammaC_iff χ C).1 hC.1
  have hDf := (F16.CpfApi.mem_gammaC_iff χ D).1 hD.1
  have hb : b ∈ aPos cs := hDf.1 hbD
  have hle := (kspec χ hL b hb).1
  have hg' : b = ∑ x : C, g x • lift χ (x : B →₀ ℝ) (z x) := by
    rw [hg]
    exact (Finset.sum_coe_sort C (fun a => g a • lift χ a (z a))).symm
  have key := core cs hirr χ hL (χ.order + 1 - levl χ b) b hb (by omega) C
    (fun x => (x : B →₀ ℝ)) (fun x => hCf.1 x.2) Subtype.val_injective
    (fun x y hxy => hCf.2 x.1 x.2 y.1 y.2 (fun e => hxy (Subtype.ext e))) (fun x => z x)
    (fun x => hz x.1 x.2) (fun x => g x) hg' ⟨a, haC⟩
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨k1, fun hE hg0 => ⟨k2 hE hg0, fun hli => ?_⟩, fun hE hg0 => ⟨k3 hE hg0, fun hli => ?_⟩⟩
  · classical
    have hs1 : ∑ x : C, (if (x : B →₀ ℝ) = a then (1 : ℝ) else 0) • lift χ (x : B →₀ ℝ) (z x) =
        lift χ a (z a) := by
      rw [Finset.sum_eq_single ⟨a, haC⟩]
      · simp
      · intro x _ hx
        rw [if_neg (fun e => hx (Subtype.ext e)), zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hsum : ∑ x : C, (g x - if (x : B →₀ ℝ) = a then (1 : ℝ) else 0) •
        lift χ (x : B →₀ ℝ) (z x) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [hs1, ← hg', k2 hE hg0, sub_self]
    have hco := Fintype.linearIndependent_iff.1 hli _ hsum
    refine ⟨?_, fun a' ha' hne => ?_⟩
    · have h0 : g a - (if a = a then (1 : ℝ) else 0) = 0 := hco ⟨a, haC⟩
      rw [if_pos rfl] at h0
      linarith
    · have h0 : g a' - (if a' = a then (1 : ℝ) else 0) = 0 := hco ⟨a', ha'⟩
      rw [if_neg hne] at h0
      linarith
  · classical
    have hs1 : ∑ x : C, (if (x : B →₀ ℝ) = a then (-1 : ℝ) else 0) • lift χ (x : B →₀ ℝ) (z x) =
        -lift χ a (z a) := by
      rw [Finset.sum_eq_single ⟨a, haC⟩]
      · simp
      · intro x _ hx
        rw [if_neg (fun e => hx (Subtype.ext e)), zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hsum : ∑ x : C, (g x - if (x : B →₀ ℝ) = a then (-1 : ℝ) else 0) •
        lift χ (x : B →₀ ℝ) (z x) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [hs1, ← hg', k3 hE hg0, neg_neg, sub_self]
    have hco := Fintype.linearIndependent_iff.1 hli _ hsum
    refine ⟨?_, fun a' ha' hne => ?_⟩
    · have h0 : g a - (if a = a then (-1 : ℝ) else 0) = 0 := hco ⟨a, haC⟩
      rw [if_pos rfl] at h0
      linarith
    · have h0 : g a' - (if a' = a then (-1 : ℝ) else 0) = 0 := hco ⟨a', ha'⟩
      rw [if_neg hne] at h0
      linarith

end LFNBTAux
