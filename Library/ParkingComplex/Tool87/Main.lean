/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step44.Main

@[expose] public section

/-!
# The two ends of a window are in one double coset

HAND PROOF. Notation: `ρ_k` is the block of level `k`, the product of all generators of one colour,
with alternating colours; `R(j, k) = ρ_j ⋯ ρ_(k-1)`; `t` is a generator with the colour of `ρ_j`;
`s` is any generator; `j + 2 ≤ k`.

(1) `rho_split`: `R(j, k) = ρ_j ρ_(j+1) R(j + 2, k)`. As the generators of one colour commute, `ρ_j
= s_t e` with `e` in the parabolic subgroup of the generators other than `t` (`prod_split`), and
`ρ_(j+1)` is in this subgroup (`prod_mem_ne`).

(2) `endpoint_identity`: `Q(ω_t, R(j, k) ω_s) = Q(ω_t, R(j + 2, k) ω_s) + 2 Q(α_t, R(j, k) ω_s)`.
Move the involution `ρ_j` to the first argument: `ρ_j ω_t = ω_t - 2 α_t` and `ρ_j α_t = -α_t`. The
block `ρ_(j+1)` fixes `ω_t`. Then the two sides are equal.

(3) `endpoints_dcoset`: let `Q(α_t, R(j, k) ω_s) = 0`, and write `R(j, k) = s_t x` with `x = e
ρ_(j+1) R(j + 2, k)`. Then `α_t` is orthogonal to `x ω_s`, so `s_t` fixes `x ω_s`, and `x⁻¹ s_t x`
fixes `ω_s`. By the hypothesis on the stabilizer of `ω_s` this element is in the parabolic subgroup
of the generators other than `s`. So `R(j, k) = (e ρ_(j+1)) R(j + 2, k) (x⁻¹ s_t x)` is in the
double coset of `R(j + 2, k)`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT87

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

section Pos

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (`colour(k)`, the letters of the block `ρ_k`).  The indices of colour
`decide (k % 2 = 1)`: white (`I+`) for even `k`, black (`I-`) for odd `k`, in a fixed order (`Finset.toList`). -/
noncomputable def blockLetters [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) : List B :=
  (Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))).toList

/-- the letters of the `m` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+m-1)`. -/
noncomputable def blockWord [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m : ℕ) : List B :=
  ((List.range' i m).map (blockLetters χ)).flatten

/-- (`M = ρ_i ⋯ ρ_(j-1)`; natural subtraction as in `keptWord`). -/
noncomputable def rhoProd [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i j : ℕ) : W :=
  cs.wordProd (blockWord χ i (j - i))

end Pos

section Bruhat

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `y` lies in the parabolic double coset `W_I x W_J`. -/
def InDCoset (cs : CoxeterSystem M W) (I J : Set B) (x y : W) : Prop :=
  ∃ u ∈ parabolic cs I, ∃ v ∈ parabolic cs J, y = u * x * v

end Bruhat

section NamedInputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def StabOmega (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) : Prop :=
  ∀ (t : B) (w : W), CoxeterSystem.geometricRepresentation cs w (ω t) = ω t ↔ w ∈ parabolic cs {t}ᶜ

end NamedInputs

section Helpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma colour_succ' (k : ℕ) : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
  have he : (k + 1) % 2 = 1 ↔ ¬k % 2 = 1 := by omega
  simp only [he, decide_not]

lemma word_block' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    cs.wordProd (blockLetters χ k) = χ.prod (decide (k % 2 = 1)) := by
  classical
  let S : Finset B := Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))
  have hc : (S.toList.toFinset : Set B).Pairwise (Function.onFun Commute cs.simple) := by
    intro a ha b hb _
    have ha' : χ.colour a = decide (k % 2 = 1) := by simpa [S] using ha
    have hb' : χ.colour b = decide (k % 2 = 1) := by simpa [S] using hb
    exact χ.comm a b (ha'.trans hb'.symm)
  have he := Finset.noncommProd_toFinset S.toList cs.simple hc S.nodup_toList
  simpa only [S, Finset.toList_toFinset, blockLetters, CoxeterSystem.wordProd, Bicolouring.prod] using he.symm

lemma blockWord_two [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (j n : ℕ) :
    blockWord χ j (n + 1 + 1) = blockLetters χ j ++ (blockLetters χ (j + 1) ++ blockWord χ (j + 2) n) := by
  rfl

lemma rho_split [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j k : ℕ} (h2 : j + 2 ≤ k) :
    rhoProd cs χ j k =
      χ.prod (decide (j % 2 = 1)) * χ.prod (decide ((j + 1) % 2 = 1)) * rhoProd cs χ (j + 2) k := by
  unfold rhoProd
  rw [show k - j = (k - (j + 2)) + 1 + 1 by omega, blockWord_two, CoxeterSystem.wordProd_append,
    CoxeterSystem.wordProd_append, word_block', word_block', mul_assoc]

lemma prod_split [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    ∃ e ∈ parabolic cs {t}ᶜ, χ.prod (χ.colour t) = cs.simple t * e := by
  classical
  let S : Finset B := Finset.univ.filter (fun i => χ.colour i = χ.colour t)
  have ht : t ∈ S := by simp [S]
  have hcomm : (S : Set B).Pairwise (Function.onFun Commute cs.simple) := fun a ha b hb _ =>
    χ.comm a b ((Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.symm)
  have hcomm' : ((S.erase t : Finset B) : Set B).Pairwise (Function.onFun Commute cs.simple) :=
    fun a ha b hb hab => hcomm (Finset.mem_of_mem_erase (Finset.mem_coe.mp ha))
      (Finset.mem_of_mem_erase (Finset.mem_coe.mp hb)) hab
  refine ⟨(S.erase t).noncommProd cs.simple hcomm', ?_, ?_⟩
  · apply Subgroup.noncommProd_mem
    intro i hi
    exact Subgroup.subset_closure ⟨i, Set.mem_compl_singleton_iff.mpr (Finset.ne_of_mem_erase hi), rfl⟩
  · exact (Finset.mul_noncommProd_erase S ht cs.simple hcomm hcomm').symm

lemma prod_mem_ne [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {t : B} {b : Bool}
    (hb : χ.colour t ≠ b) : χ.prod b ∈ parabolic cs {t}ᶜ := by
  unfold Bicolouring.prod
  apply Subgroup.noncommProd_mem
  intro i hi
  refine Subgroup.subset_closure ⟨i, Set.mem_compl_singleton_iff.mpr ?_, rfl⟩
  rintro rfl
  exact hb (Finset.mem_filter.mp hi).2

lemma colour_ne_succ {cs : CoxeterSystem M W} (χ : Bicolouring cs) {j : ℕ} {tp : B}
    (htp : χ.colour tp = decide (j % 2 = 1)) : χ.colour tp ≠ decide ((j + 1) % 2 = 1) := by
  rw [colour_succ', ← htp]
  cases χ.colour tp <;> decide

lemma form_swap_invol (cs : CoxeterSystem M W) (g : W) (hg : g * g = 1) (x y : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M x (CoxeterSystem.geometricRepresentation cs g y) =
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs g x) y := by
  rw [← Glue.geometricForm_geometricRepresentation cs g (CoxeterSystem.geometricRepresentation cs g x) y,
    ← Glue.geometricRepresentation_mul_apply, hg, Glue.geometricRepresentation_one_apply]

end Helpers

section Endpoints

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem endpoint_identity [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) {j k : ℕ} (h2 : j + 2 ≤ k) {tp : B}
    (htp : χ.colour tp = decide (j % 2 = 1)) (tq : B) :
    CoxeterMatrix.geometricForm M (ω tp) (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) =
      CoxeterMatrix.geometricForm M (ω tp)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (j + 2) k) (ω tq)) +
        2 * CoxeterMatrix.geometricForm M (simpleRoot tp)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) := by
  have hg : χ.prod (decide (j % 2 = 1)) * χ.prod (decide (j % 2 = 1)) = 1 := F44.Bridge.prod_mul_self cs χ _
  have hgω := F44.Orth.prod_weight_eq cs χ hω htp
  have hgα : CoxeterSystem.geometricRepresentation cs (χ.prod (decide (j % 2 = 1))) (simpleRoot tp) =
      -simpleRoot tp := by
    have h1 : CoxeterSystem.geometricRepresentation cs (χ.prod (decide (j % 2 = 1)))
        (CoxeterSystem.geometricRepresentation cs (χ.prod (decide (j % 2 = 1))) (ω tp)) = ω tp := by
      rw [← Glue.geometricRepresentation_mul_apply, hg, Glue.geometricRepresentation_one_apply]
    rw [hgω, map_sub, map_smul, hgω, sub_sub, sub_eq_self, ← smul_add, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · norm_num at h1
    · exact (add_eq_zero_iff_neg_eq.mp h1).symm
  have h1fix := F44.Orth.prod_weight_ne cs χ hω (colour_ne_succ χ htp)
  have hL : CoxeterMatrix.geometricForm M (ω tp)
      (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (j + 2) k) (ω tq)) =
      CoxeterMatrix.geometricForm M (ω tp)
        (CoxeterSystem.geometricRepresentation cs (χ.prod (decide ((j + 1) % 2 = 1)))
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (j + 2) k) (ω tq))) := by
    conv_rhs => rw [← h1fix]
    rw [Glue.geometricForm_geometricRepresentation]
  rw [rho_split cs χ h2, mul_assoc, Glue.geometricRepresentation_mul_apply,
    Glue.geometricRepresentation_mul_apply, form_swap_invol cs _ hg, form_swap_invol cs _ hg, hgω, hgα, hL]
  simp only [map_sub, map_smul, map_neg, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    smul_eq_mul]
  ring

/-- STEP 3, THE ENDPOINTS SHARE A DOUBLE COSET: if `B(α_tp, M ω_tq) = 0` then
`M ∈ W_(S - tp) L W_(S - tq)`.  Hand proof: with `ρ_j = s_tp e` and `Y = ρ_(j+1) L` as in `endpoint_identity`,
`B(α_tp, Y ω_tq) = 0`, so `s_tp` fixes `Y ω_tq` and `M ω_tq = e ρ_(j+1) L ω_tq`; hence
`(e ρ_(j+1) L)⁻¹ M` fixes `ω_tq` and lies in `W_(S - tq)` (N4), and `e ρ_(j+1) ∈ W_(S - tp)` (all its letters differ
from `tp`).  So `M = (e ρ_(j+1)) L v` with `v ∈ W_(S - tq)`.  (Only N4 is used of `ω`: no
`IsFundamentalWeights` hypothesis.) -/
theorem endpoints_dcoset [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hN4 : StabOmega cs ω) {j k : ℕ} (h2 : j + 2 ≤ k) {tp : B}
    (htp : χ.colour tp = decide (j % 2 = 1)) (tq : B)
    (hE : CoxeterMatrix.geometricForm M (simpleRoot tp)
      (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) = 0) :
    InDCoset cs {tp}ᶜ {tq}ᶜ (rhoProd cs χ (j + 2) k) (rhoProd cs χ j k) := by
  obtain ⟨e, he, hρ⟩ := prod_split cs χ tp
  rw [htp] at hρ
  have hg1 := prod_mem_ne cs χ (colour_ne_succ χ htp)
  set x := e * χ.prod (decide ((j + 1) % 2 = 1)) * rhoProd cs χ (j + 2) k with hx
  have hM : rhoProd cs χ j k = cs.simple tp * x := by
    rw [rho_split cs χ h2, hρ, hx]
    simp only [mul_assoc]
  set y := CoxeterSystem.geometricRepresentation cs x (ω tq) with hy
  have hB : CoxeterMatrix.geometricForm M (simpleRoot tp) y = 0 := by
    rw [hM, Glue.geometricRepresentation_mul_apply, ← hy, Glue.geometricRepresentation_simple_apply] at hE
    simp only [map_sub, map_smul, smul_eq_mul, Glue.geometricForm_simpleRoot_self] at hE
    linarith
  have hsy : CoxeterSystem.geometricRepresentation cs (cs.simple tp) y = y := by
    rw [Glue.geometricRepresentation_simple_apply, hB]
    simp
  have hfix : CoxeterSystem.geometricRepresentation cs (x⁻¹ * cs.simple tp * x) (ω tq) = ω tq := by
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, ← hy, hsy, hy,
      Glue.geometricRepresentation_inv_apply_apply]
  refine ⟨e * χ.prod (decide ((j + 1) % 2 = 1)), Subgroup.mul_mem _ he hg1, x⁻¹ * cs.simple tp * x,
    (hN4 tq _).mp hfix, ?_⟩
  rw [hM, hx]
  group

end Endpoints

end HXT87
