/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step44.Top
public import Library.ParkingComplex.Step44.SLift

@[expose] public section

/-!
# `R` on the vertices of `CPF(W)`

HAND PROOF. The map `R` on `CPF(W)` is defined by `R(a, u x_a) = (R a, u κ x_(R a))`, where `κ` is
the product over the levels `0, …, h - 1` of the reflections `t_a` of the roots in the level. For
one root `a` the levels are a partition, so `κ = t_a` if the level of `a` is below `h`, and `κ = 1`
if `a` is in one of the two last levels, that is, a white simple root or the negative of a black
simple root.

(1) If `a` is in one of the two last levels, `R a = -a`, so the second entry is `u x_(-a) = -u x_a`
(`rx_pt_top`). (2) If not, `R a = c a` and `x_(c a) = c x_a = x_a - a`. As `B(a, x_a) = 1/2`, the
reflection `t_a` sends `x_a` to `x_a - a`, so `t_a` sends `c x_a` to `x_a` and the second entry does
not change (`rx_pt_other`).

For `S R` use the formula for `S`: the sign of `S` at `R a` is `1` exactly when `R a = -α_i` for `i`
white, that is, `a = α_i`. The product of the signs is `1` for `a = -α_i`, `i` black, and `-1` for
the other roots (`rlift_of`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F44

namespace RLift

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Every factor `f j` with `j < k` is `1`: the ordered product over `List.range k` is `1`. -/
theorem prod_range_eq_one {G : Type*} [Monoid G] (f : ℕ → G) (k : ℕ) (hf : ∀ j < k, f j = 1) :
    ((List.range k).map f).prod = 1 := by
  apply List.prod_eq_one
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  exact hf j (List.mem_range.1 hj)

/-- Every factor `f j` with `j < k`, `j ≠ n` is `1` and `n < k`: the ordered product over `List.range k` is `f n`. -/
theorem prod_range_eq_single {G : Type*} [Monoid G] (f : ℕ → G) (n : ℕ) :
    ∀ k, n < k → (∀ j < k, j ≠ n → f j = 1) → ((List.range k).map f).prod = f n := by
  intro k
  induction k with
  | zero => intro hnk; exact absurd hnk (Nat.not_lt_zero n)
  | succ k ih =>
    intro hnk hf
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    rcases Nat.lt_or_ge n k with h | h
    · rw [ih h (fun j hj hjn => hf j (by omega) hjn), hf k (by omega) (by omega), mul_one]
    · have hk : n = k := by omega
      rw [← hk, prod_range_eq_one f n (fun j hj => hf j (by omega) (by omega)), one_mul]

/-- `κ_{a} = 1` when `a` lies in no level `j < h`. -/
theorem kappa_eq_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ)
    (h : ∀ j < χ.order, a ∉ lev χ j) : kappa χ a = 1 := by
  unfold kappa
  exact prod_range_eq_one _ _ (fun j hj => Bridge.lvlFactor_of_not_mem χ a j (h j hj))

/-- `κ_{a} = t_a` when `a` lies in the level `n < h` and in no other level `j < h`. -/
theorem kappa_eq_rootRefl [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) (n : ℕ)
    (hn : n < χ.order) (hmem : a ∈ lev χ n) (h : ∀ j < χ.order, j ≠ n → a ∉ lev χ j) :
    kappa χ a = rootRefl cs a := by
  unfold kappa
  rw [prod_range_eq_single _ n _ hn (fun j hj hjn => Bridge.lvlFactor_of_not_mem χ a j (h j hj hjn))]
  exact Bridge.lvlFactor_of_mem χ a n hmem

/-- `κ_{a} = 1` on `Π_w ∪ -Π_b`, from the partition clause `hpart` of (L1) and the top levels `htop` (`Top.top`). -/
theorem kappa_top [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hpart : ∀ a ∈ aPos cs, ∃! i, i ≤ χ.order + 1 ∧ a ∈ lev χ i)
    (htop : lev χ χ.order = {a | ∃ i, χ.colour i = false ∧ a = simpleRoot i} ∧
      lev χ (χ.order + 1) = {a | ∃ i, χ.colour i = true ∧ a = -simpleRoot i})
    {a : B →₀ ℝ} (ha : a ∈ aPos cs)
    (hc : (∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ a = -simpleRoot i) :
    kappa χ a = 1 := by
  have hm : ∃ m, χ.order ≤ m ∧ m ≤ χ.order + 1 ∧ a ∈ lev χ m := by
    rcases hc with hw | hb
    · refine ⟨χ.order, le_refl _, Nat.le_succ _, ?_⟩
      rw [htop.1]
      exact hw
    · refine ⟨χ.order + 1, Nat.le_succ _, le_refl _, ?_⟩
      rw [htop.2]
      exact hb
  obtain ⟨m, hm1, hm2, hmem⟩ := hm
  apply kappa_eq_one
  intro j hj hjmem
  have hjm : j = m := (hpart a ha).unique ⟨by omega, hjmem⟩ ⟨hm2, hmem⟩
  omega

/-- `κ_{a} = t_a` off `Π_w ∪ -Π_b` (the level of `a` is then `< h`), from `hpart` and `htop` as in `kappa_top`. -/
theorem kappa_other [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hpart : ∀ a ∈ aPos cs, ∃! i, i ≤ χ.order + 1 ∧ a ∈ lev χ i)
    (htop : lev χ χ.order = {a | ∃ i, χ.colour i = false ∧ a = simpleRoot i} ∧
      lev χ (χ.order + 1) = {a | ∃ i, χ.colour i = true ∧ a = -simpleRoot i})
    {a : B →₀ ℝ} (ha : a ∈ aPos cs)
    (h1 : ¬∃ i, χ.colour i = false ∧ a = simpleRoot i) (h2 : ¬∃ i, χ.colour i = true ∧ a = -simpleRoot i) :
    kappa χ a = rootRefl cs a := by
  obtain ⟨n, ⟨hn, hmem⟩, huniq⟩ := hpart a ha
  have hnh : n ≠ χ.order := by
    intro hnh
    rw [hnh, htop.1] at hmem
    exact h1 hmem
  have hnh1 : n ≠ χ.order + 1 := by
    intro hnh1
    rw [hnh1, htop.2] at hmem
    exact h2 hmem
  refine kappa_eq_rootRefl χ a n (by omega) hmem ?_
  intro j hj hjn hjmem
  exact hjn (huniq j ⟨by omega, hjmem⟩)

/-- `σ(t_a)(c x_a) = x_a` for a root `a` (`t_a x_a = x_a - 2 B(a, x_a) a = x_a - a = c x_a` and `t_a t_a = 1`). -/
theorem rootRefl_cox_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ roots cs) :
    F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs a)
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a)) = xv χ a := by
  have hBaa : F16.CoxeterMatrix.geometricForm M a a = 1 := by
    obtain ⟨w, j, rfl⟩ := ha
    exact F16.Glue.geometricForm_root_self cs w j
  have hta : F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs a) (xv χ a) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) := by
    rw [Vert.rootRefl_apply cs ha, Orth.form_xv_self cs χ a, hBaa,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    have hsub := Bridge.xv_sub cs χ a
    generalize xv χ a = x at hsub ⊢
    rw [← hsub, sub_sub_cancel]
  rw [← hta, ← F16.Glue.geometricRepresentation_mul_apply, Vert.rootRefl_mul_self cs ha,
    F16.Glue.geometricRepresentation_one_apply]

/-- On `Π_w ∪ -Π_b` (from `hpart`, `htop` as in `kappa_top`): the point of `R(a, y)` is `-y`. -/
theorem rx_pt_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hpart : ∀ a ∈ aPos cs, ∃! i, i ≤ χ.order + 1 ∧ a ∈ lev χ i)
    (htop : lev χ χ.order = {a | ∃ i, χ.colour i = false ∧ a = simpleRoot i} ∧
      lev χ (χ.order + 1) = {a | ∃ i, χ.colour i = true ∧ a = -simpleRoot i})
    {a y : B →₀ ℝ} (ha : a ∈ aPos cs)
    (hu : F16.CoxeterSystem.geometricRepresentation cs (chooseU χ a y) (xv χ a) = y)
    (hc : (∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ a = -simpleRoot i) :
    F16.CoxeterSystem.geometricRepresentation cs (chooseU χ a y * kappa χ a) (xv χ (Rphi χ a)) = -y := by
  rw [kappa_top χ hpart htop ha hc, mul_one]
  rcases hc with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [Vert.rphi_white χ hi, Orth.xv_neg cs χ, map_neg, hu]
  · have hx : xv χ (simpleRoot i) = -xv χ (-simpleRoot i) := by
      rw [Orth.xv_neg cs χ, neg_neg]
    rw [Vert.rphi_black χ hi, hx, map_neg, hu]

/-- Off `Π_w ∪ -Π_b` (from `hpart`, `htop` as in `kappa_top`): the point of `R(a, y)` is `y`. -/
theorem rx_pt_other [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hpart : ∀ a ∈ aPos cs, ∃! i, i ≤ χ.order + 1 ∧ a ∈ lev χ i)
    (htop : lev χ χ.order = {a | ∃ i, χ.colour i = false ∧ a = simpleRoot i} ∧
      lev χ (χ.order + 1) = {a | ∃ i, χ.colour i = true ∧ a = -simpleRoot i})
    {a y : B →₀ ℝ} (ha : a ∈ aPos cs)
    (hu : F16.CoxeterSystem.geometricRepresentation cs (chooseU χ a y) (xv χ a) = y)
    (h1 : ¬∃ i, χ.colour i = false ∧ a = simpleRoot i) (h2 : ¬∃ i, χ.colour i = true ∧ a = -simpleRoot i) :
    F16.CoxeterSystem.geometricRepresentation cs (chooseU χ a y * kappa χ a) (xv χ (Rphi χ a)) = y := by
  rw [kappa_other χ hpart htop ha h1 h2, Vert.rphi_other χ h1 h2, Orth.xv_cox cs χ,
    F16.Glue.geometricRepresentation_mul_apply cs (chooseU χ a y) (rootRefl cs a),
    rootRefl_cox_xv cs χ (Vert.mem_roots_of_mem_aPos cs ha), hu]

/-- `R a = -α_i` for a white `i` iff `a = α_i` for a white `i` (`R` is injective on `Φ_{≥-1}`, `R α_i = -α_i`). -/
theorem rphi_eq_neg_white_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (∃ i, χ.colour i = false ∧ Rphi χ a = -simpleRoot i) ↔ ∃ i, χ.colour i = false ∧ a = simpleRoot i := by
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    have hinj := (Bridge.rphi_bijOn cs χ).injOn
    exact hinj (Finset.mem_coe.2 ha) (Finset.mem_coe.2 (Vert.simpleRoot_mem_aPos cs i))
      (h.trans (Vert.rphi_white χ hi).symm)
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, Vert.rphi_white χ hi⟩

/-- `Π_w` and `-Π_b` are disjoint. -/
theorem not_white_and_negBlack {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ} :
    ¬((∃ i, χ.colour i = false ∧ a = simpleRoot i) ∧ ∃ i, χ.colour i = true ∧ a = -simpleRoot i) := by
  rintro ⟨⟨i, -, rfl⟩, ⟨j, -, hj⟩⟩
  exact Vert.simpleRoot_ne_neg i j hj

open Classical in
theorem rlift_of [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hpart : ∀ a ∈ aPos cs, ∃! i, i ≤ χ.order + 1 ∧ a ∈ lev χ i)
    (htop : lev χ χ.order = {a | ∃ i, χ.colour i = false ∧ a = simpleRoot i} ∧
      lev χ (χ.order + 1) = {a | ∃ i, χ.colour i = true ∧ a = -simpleRoot i})
    (hS : ∀ v ∈ verts (cpf cs χ),
      Sx χ v = ⟨Sphi χ v.root, if ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i then v.pt else -v.pt⟩) :
    ∀ v ∈ verts (cpf cs χ),
      Rx χ v = ⟨Rphi χ v.root,
          if (∃ i, χ.colour i = false ∧ v.root = simpleRoot i) ∨
              ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i then -v.pt else v.pt⟩ ∧
        SRx χ v = ⟨Sphi χ (Rphi χ v.root),
          if ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i then v.pt else -v.pt⟩ := by
  intro v hv
  have ha : v.root ∈ aPos cs := ((Vert.mem_verts_cpf cs χ v).1 hv).1
  have hu : F16.CoxeterSystem.geometricRepresentation cs (chooseU χ v.root v.pt) (xv χ v.root) = v.pt :=
    Vert.chooseU_vert cs χ hv
  have hRdef : Rx χ v = ⟨Rphi χ v.root, F16.CoxeterSystem.geometricRepresentation cs
      (chooseU χ v.root v.pt * kappa χ v.root) (xv χ (Rphi χ v.root))⟩ := rfl
  have hRv : Rx χ v ∈ verts (cpf cs χ) := by
    rw [hRdef]
    exact Vert.mk_mem_verts cs χ ((Bridge.rphi_bijOn cs χ).mapsTo (Finset.mem_coe.2 ha))
      (chooseU χ v.root v.pt * kappa χ v.root)
  constructor
  ·
    rw [hRdef]
    congr 1
    split_ifs with hc
    · exact rx_pt_top cs χ hpart htop ha hu hc
    · exact rx_pt_other cs χ hpart htop ha hu (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h))
  ·
    show Sx χ (Rx χ v) = _
    rw [hS _ hRv, hRdef]
    dsimp only
    congr 1
    have hW := rphi_eq_neg_white_iff cs χ ha
    have hnot := not_white_and_negBlack χ (a := v.root)
    by_cases hw : ∃ i, χ.colour i = false ∧ v.root = simpleRoot i
    · have hcW : ∃ i, χ.colour i = false ∧ Rphi χ v.root = -simpleRoot i := hW.2 hw
      have hc1 : (∃ i, χ.colour i = false ∧ v.root = simpleRoot i) ∨
          ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i := Or.inl hw
      have hcB : ¬∃ i, χ.colour i = true ∧ v.root = -simpleRoot i := fun hb => hnot ⟨hw, hb⟩
      rw [ite_eq_left hcW, rx_pt_top cs χ hpart htop ha hu hc1, ite_eq_right hcB]
    · have hcW : ¬∃ i, χ.colour i = false ∧ Rphi χ v.root = -simpleRoot i := fun h => hw (hW.1 h)
      by_cases hb : ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i
      · have hc1 : (∃ i, χ.colour i = false ∧ v.root = simpleRoot i) ∨
            ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i := Or.inr hb
        rw [ite_eq_right hcW, rx_pt_top cs χ hpart htop ha hu hc1, ite_eq_left hb, neg_neg]
      · rw [ite_eq_right hcW, rx_pt_other cs χ hpart htop ha hu hw hb, ite_eq_right hb]

open Classical in
theorem rlift [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    ∀ v ∈ verts (cpf cs χ),
      Rx χ v = ⟨Rphi χ v.root,
          if (∃ i, χ.colour i = false ∧ v.root = simpleRoot i) ∨
              ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i then -v.pt else v.pt⟩ ∧
        SRx χ v = ⟨Sphi χ (Rphi χ v.root),
          if ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i then v.pt else -v.pt⟩ := by
  obtain ⟨hsub, hpart, hshift⟩ := hL
  exact rlift_of cs χ hpart (Top.top cs χ ⟨hsub, hpart, hshift⟩) (SLift.slift cs χ)

end RLift

end F44
