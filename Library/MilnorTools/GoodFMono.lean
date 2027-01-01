/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step1.Basic
public import Library.MilnorTools.MapMemFacesPush
public import Library.MilnorTools.FormSimpleEmbPos
public import Library.MilnorTools.CardLeOfShelling
public import Library.ParkingComplex.Step49.Main
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.WindowMatrixEqShear
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.AbsSinAddPi
public import Batteries.Tactic.OpenPrivate
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic
public import Library.MilnorTools.DiameterData
public import Library.MilnorTools.PolyCompat
public import Library.MilnorTools.TransCond
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.ParkingComplex.Step16.CpfApi
public import Library.MilnorTools.LinearOrder
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step10.Glueing
public import Library.ParkingComplex.Step10.PureConn
public import Library.MilnorTools.CmOfVertexLinks
public import Library.MilnorTools.RelOfAct
public import Library.MilnorTools.ReachZero
public import Library.MilnorTools.HasTypeOfPath
public import Library.MilnorTools.TEEqNegSimpleRoot
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step18.OptApi
public import Library.ParkingComplex.Step43.Main
public import Library.ParkingComplex.Step44.MainOpt
public import Library.MilnorTools.TradeReflEqFpp

@[expose] public section

/-!
# Folds of coloured Coxeter systems, and Coxeter numbers from tables

HAND PROOF.
1. `Fold0` is a fold of a coloured system `Q` onto `Q'`: a diagram involution that keeps the colours and moves no node to a neighbour, a map of the nodes with its orbits as fibres, and scale factors such that the forms of the simple roots agree. The lemmas `rp_mul`, `rp_inv`, `rp_inv'`, `rp_one` and `lin_ext` are the rules for the action on vectors; linear maps that agree on the simple roots are equal.
2. `order_of_table` finds the order of the Coxeter element `c`. The coordinates of the vectors `c^k α_j` are numbers `a + bθ` with integers `a`, `b`, where `θ² = pθ + q`. A table of these vectors is checked step by step. If `c^N` fixes each simple root, and for each prime `r` that divides `N` the power `c^(N/r)` moves a root, the order is `N`.
3. The tables of the types `E₆`, `E₇`, `E₈`, `F₄`, `H₃`, `H₄` give 12, 18, 30, 12, 10, 30. This step is a finite computation in integers, done by the kernel.
4. `finite_below`: let a linear surjection carry the root space of a finite system onto the one of a second system, and let each simple reflection below lift. Then each element below has a lift, and an element is determined by its lift, because the representation is faithful. So the second group is finite.
5. The fold of `E₆` onto `F₄`: the nodes, fibres, forms and lifts are compared by finite checks (`form6`, `form4`, `gram6`, `fib6`, `orth6`, `lift6`), and step 4 gives `finite4`. The colours of `F₄` come from those of `E₆` (`chi4`).
6. The fold of `D_(m+2)` onto `B_(m+1)`: `entD`, `formD` and `sumD` give the entries, the form and the sums over the fibres. The group of type `B_(m+1)` is finite by step 4 from type `A_(2m+1)` (`liftB`, `finB`). The colours come from those of `D_(m+2)` (`chiB`).

FIDELITY. This is a support file and states no printed result. The Coxeter numbers and the folds are standard facts, here proved for the matrices that the library uses.
-/

namespace DNM1
end DNM1

namespace DNM4A
end DNM4A

namespace DNM9
end DNM9

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.ambiguousOpen false

namespace L85Row.TA

open DICTA F16

variable {n : ℕ}

/-- number of tokens of `S` with a number at most `k` -/
def cnt (S : Finset (Fin (n + 1))) (k : ℕ) : ℕ := (S.filter fun z => z.val ≤ k).card

/-- the centred indicator of a set of tokens, as a vector of the root space -/
noncomputable def pt (S : Finset (Fin (n + 1))) : Fin n →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun k : Fin n => (cnt S k.val : ℝ) - (k.val + 1) * S.card / (n + 1)

end L85Row.TA

namespace L85Row

open F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- the action on vectors -/
noncomputable abbrev rp (Q : CoxFactor) (w : Q.G) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) := F16.CoxeterSystem.geometricRepresentation Q.cs w

/-- the form -/
noncomputable abbrev fo (Q : CoxFactor) : LinearMap.BilinForm ℝ (Q.B →₀ ℝ) := F16.CoxeterMatrix.geometricForm Q.M

/-- **A FOLD** of the coloured system `Q` onto `Q'`: `δ` is a diagram involution of `Q` that keeps the colours and moves no node to a neighbour, `π` is the map of the nodes onto the
nodes of `Q'` with the orbits of `δ` as fibres, and the simple root `α_i` of `Q` projects to `sc i` times the simple root `α_(π i)` of `Q'` (`gram` is this rule for the forms). -/
structure Fold0 (Q Q' : CoxFactor) where
  δ : Equiv.Perm Q.B
  π : Q.B → Q'.B
  sc : Q.B → ℝ
  col : IsColDiag Q δ
  inv : ∀ i, δ (δ i) = i
  orth : ∀ i, δ i ≠ i → Q.M i (δ i) = 2
  fib : ∀ i j, π j = π i ↔ (j = i ∨ j = δ i)
  surj : Function.Surjective π
  colr : ∀ i, Q'.chi.colour (π i) = Q.chi.colour i
  scpos : ∀ i, 0 < sc i
  scd : ∀ i, sc (δ i) = sc i
  gram : ∀ (k : Q'.B) (j : Q.B), sc j * fo Q' (simpleRoot k) (simpleRoot (π j)) = ∑ i ∈ Finset.univ.filter (fun i => π i = k), sc i * fo Q (simpleRoot i) (simpleRoot j)

namespace Fold0

variable {Q Q' : CoxFactor} (Φ : Fold0 Q Q')

/-- linear maps that agree on the simple roots -/
theorem lin_ext {E : Type*} [AddCommMonoid E] [Module ℝ E] {f g : (Q.B →₀ ℝ) →ₗ[ℝ] E} (h : ∀ i, f (simpleRoot i) = g (simpleRoot i)) : f = g :=
  Finsupp.lhom_ext' fun i => LinearMap.ext_ring (h i)

theorem rp_mul (u u' : Q.G) (v : Q.B →₀ ℝ) : rp Q (u * u') v = rp Q u (rp Q u' v) := by unfold rp; rw [map_mul]; rfl

theorem rp_inv (u : Q.G) (v : Q.B →₀ ℝ) : rp Q u⁻¹ (rp Q u v) = v := by
  have := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs u⁻¹ v
  rwa [inv_inv] at this

theorem rp_inv' (u : Q.G) (v : Q.B →₀ ℝ) : rp Q u (rp Q u⁻¹ v) = v := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs u v

theorem rp_one (v : Q.B →₀ ℝ) : rp Q 1 v = v := by unfold rp; rw [map_one]; rfl

end Fold0

end L85Row

namespace L85Row

open F16 F18 TA DICTA

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

namespace TB

variable {m : ℕ} {V W : Type} [Group V] [Finite V] [Group W] [Finite W] (cA : CoxeterSystem (CoxeterMatrix.A (2 * m + 1)) V) {cB : CoxeterSystem (CoxeterMatrix.B (m + 1)) W} (χ : Bicolouring cB)

/-- the coloured system of type `A_(2m+1)` above -/
@[reducible] def QA : CoxFactor := ⟨Fin (2 * m + 1), CoxeterMatrix.A (2 * m + 1), V, cA, FOLDB.up cA χ, path_irreducible (by omega)⟩

/-- the coloured system of type `B_(m+1)` -/
@[reducible] def QB : CoxFactor := ⟨Fin (m + 1), CoxeterMatrix.B (m + 1), W, cB, χ, FOLDB.irrB m⟩

end TB

end L85Row

namespace L85Row

open F16 F18

open Fold0 (rp_mul rp_inv rp_inv' rp_one)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

namespace Num

/-- numbers `a + b θ`, `θ² = p θ + q` -/
abbrev R := ℤ × ℤ

/-- the product with `θ` -/
def th (p q : ℤ) (x : R) : R := (q * x.2, x.1 + p * x.2)

/-- `-2 (α_i, α_k)` times `x`, from the entry of the Coxeter matrix (2, 3, or the one other entry of the type) -/
def mc (p q : ℤ) (m : ℕ) (x : R) : R := if m = 2 then 0 else if m = 3 then x else th p q x

/-- the product of the simple reflections of one class -/
def step {n : ℕ} (p q : ℤ) (M : Fin n → Fin n → ℕ) (col : Fin n → Bool) (b : Bool) (v : Fin n → R) (i : Fin n) : R :=
  if col i = b then -v i + ∑ k, (if k = i then 0 else mc p q (M i k) (v k)) else v i

/-- one step of the Coxeter element -/
def C {n : ℕ} (p q : ℤ) (M : Fin n → Fin n → ℕ) (col : Fin n → Bool) (v : Fin n → R) : Fin n → R := step p q M col false (step p q M col true v)

variable {n : ℕ} {M : CoxeterMatrix (Fin n)} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {p q : ℤ} {θ : ℝ}

/-- the vector with the coordinates `v` -/
noncomputable def vec (θ : ℝ) (v : Fin n → R) : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => (v i).1 + (v i).2 * θ

theorem vec_apply (v : Fin n → R) (i : Fin n) : vec θ v i = (v i).1 + (v i).2 * θ := rfl

theorem form_exp (i : Fin n) (x : Fin n →₀ ℝ) : F16.CoxeterMatrix.geometricForm M (simpleRoot i) x = ∑ k, x k * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [Finsupp.add_apply]; ring
  | single j r =>
    have H : Finsupp.single j r = r • simpleRoot j := by simp [simpleRoot]
    rw [H, map_smul, smul_eq_mul]
    simp only [simpleRoot, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]; simp

include cs in
theorem step_spec (hθ : θ * θ = p * θ + q) (hM' : ∀ i k, i ≠ k → M i k ≠ 2 → M i k ≠ 3 → -2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k) = θ)
    (col : Fin n → Bool) (b b' : Bool) (hc : ∀ i, χ.colour i = b' ↔ col i = b) (v : Fin n → R) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b') (vec θ v) = vec θ (step p q M col b v) := by
  rw [F44.Bridge.prod_apply]
  ext i
  rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
  have h1 : ∑ k ∈ Finset.univ.filter (fun k => χ.colour k = b'), ((2 * F16.CoxeterMatrix.geometricForm M (simpleRoot k) (vec θ v)) • (simpleRoot k : Fin n →₀ ℝ)) i =
      if χ.colour i = b' then 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (vec θ v) else 0 := by
    simp only [simpleRoot, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']; simp
  rw [h1, vec_apply, vec_apply]
  unfold step
  by_cases hi : col i = b
  · rw [ite_eq_left ((hc i).2 hi), ite_eq_left hi, form_exp, Finset.mul_sum]
    have h2 : ∀ k, 2 * (vec θ v k * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k)) =
        (if k = i then 2 * (((v i).1 : ℝ) + (v i).2 * θ) else 0) - ((((if k = i then (0 : R) else mc p q (M i k) (v k)).1 : ℤ) : ℝ) + ((if k = i then (0 : R) else mc p q (M i k) (v k)).2 : ℤ) * θ) := by
      intro k
      by_cases hk : k = i
      · subst hk; rw [F16.Glue.geometricForm_simpleRoot_self, vec_apply]; simp
      · rw [ite_eq_right hk, ite_eq_right hk, vec_apply]
        unfold mc
        by_cases m2 : M i k = 2
        · rw [ite_eq_left m2, F16.Glue.geometricForm_simpleRoot_simpleRoot, m2]; simp
        · by_cases m3 : M i k = 3
          · rw [ite_eq_right m2, ite_eq_left m3, F16.Glue.geometricForm_simpleRoot_simpleRoot, m3]
            rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three]; ring
          · rw [ite_eq_right m2, ite_eq_right m3]
            have := hM' i k (Ne.symm hk) m2 m3
            unfold th; push_cast
            linear_combination -(((v k).1 : ℝ) + (v k).2 * θ) * this - ((v k).2 : ℝ) * hθ
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rw [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_sum, Prod.snd_sum]
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  · rw [ite_eq_right (fun h => hi ((hc i).1 h)), ite_eq_right hi]; ring

def un (j : Fin n) : Fin n → R := fun i => if i = j then (1, 0) else 0

theorem vec_un (j : Fin n) : vec θ (un j) = simpleRoot j := by
  ext i; rw [vec_apply]; simp only [un, simpleRoot, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

omit [Finite W] in
/-- the colours are those of `col`, up to an exchange -/
theorem colours {cs : CoxeterSystem M W} (χ : Bicolouring cs) (o : Fin n) (col : Fin n → Bool) (hco : col o = true) (par : Fin n → Fin n)
    (dep : Fin n → ℕ) (hpar : ∀ i, i ≠ o → dep (par i) < dep i ∧ M i (par i) ≠ 2 ∧ i ≠ par i ∧ col i = !col (par i)) : ∀ i, χ.colour i = !xor (χ.colour o) (col i) := by
  have hcol : ∀ d, ∀ i, dep i = d → χ.colour i = !xor (χ.colour o) (col i) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi
      by_cases hio : i = o
      · subst hio; rw [hco]; cases χ.colour i <;> rfl
      · obtain ⟨h1, h2, h3, h4⟩ := hpar i hio
        have h5 := ih _ (hi ▸ h1) (par i) rfl
        have h6 : χ.colour i ≠ χ.colour (par i) := by
          intro h
          have h7 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h3 h
          rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, neg_eq_zero] at h7
          have h8 : M i (par i) ≠ 1 := M.off_diagonal i (par i) h3
          have h9 : M i (par i) = 0 ∨ 3 ≤ M i (par i) := by omega
          rcases h9 with h9 | h9
          · rw [h9] at h7; simp at h7
          · have h10 : (3 : ℝ) ≤ M i (par i) := by exact_mod_cast h9
            have : 0 < Real.cos (Real.pi / M i (par i)) := by
              apply Real.cos_pos_of_mem_Ioo
              constructor
              · have : 0 < Real.pi / M i (par i) := by positivity
                linarith [Real.pi_pos]
              · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
                nlinarith [Real.pi_pos]
            exact this.ne' h7
        have h11 : χ.colour i = !χ.colour (par i) := by revert h6; cases χ.colour i <;> cases χ.colour (par i) <;> simp
        rw [h11, h5, h4]
        cases χ.colour o <;> cases col (par i) <;> rfl
  exact fun i => hcol _ i rfl

/-- **THE COXETER NUMBER FROM A TABLE**. `tab j k` are the coordinates of `c^k α_j`. `par` gives each node a neighbour of smaller depth, so the colours are those of `col`, up to an
exchange. -/
theorem order_of_table (hθ : θ * θ = p * θ + q) (hM' : ∀ i k, i ≠ k → M i k ≠ 2 → M i k ≠ 3 → -2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k) = θ)
    (o : Fin n) (col : Fin n → Bool) (hco : col o = true) (par : Fin n → Fin n) (dep : Fin n → ℕ) (hpar : ∀ i, i ≠ o → dep (par i) < dep i ∧ M i (par i) ≠ 2 ∧ i ≠ par i ∧ col i = !col (par i))
    (N : ℕ) (hN : 0 < N) (tab : Fin n → ℕ → Fin n → R) (t0 : ∀ j, tab j 0 = un j) (ts : ∀ j, ∀ k < N, C p q M col (tab j k) = tab j (k + 1)) (tN : ∀ j, tab j N = un j)
    (tp : ∀ r, r.Prime → r ∣ N → ∃ j i, (tab j (N / r) i).2 = (un j i).2 ∧ (tab j (N / r) i).1 ≠ (un j i).1) : χ.order = N := by
  have hcol : ∀ i, χ.colour i = !xor (χ.colour o) (col i) := colours χ o col hco par dep hpar
  let c : W := χ.prod (!χ.colour o) * χ.prod (χ.colour o)
  have hc : ∀ v, F16.CoxeterSystem.geometricRepresentation cs c (vec θ v) = vec θ (C p q M col v) := by
    intro v
    change F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!χ.colour o) * χ.prod (χ.colour o)) (vec θ v) = _
    rw [map_mul, Module.End.mul_apply]
    have a1 := step_spec cs χ hθ hM' col true (χ.colour o) (fun i => by
      rw [hcol i]; cases χ.colour o <;> cases col i <;> simp) v
    rw [a1]
    exact step_spec cs χ hθ hM' col false (!χ.colour o) (fun i => by
      rw [hcol i]; cases χ.colour o <;> cases col i <;> simp) _
  have hck : ∀ j, ∀ k ≤ N, F16.CoxeterSystem.geometricRepresentation cs (c ^ k) (simpleRoot j) = vec θ (tab j k) := by
    intro j k
    induction k with
    | zero => intro _; rw [t0, vec_un, pow_zero, map_one]; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ', map_mul, Module.End.mul_apply, ih (by omega), hc, ts j k (by omega)]
  have hord : orderOf c = N := by
    refine orderOf_eq_of_pow_and_pow_div_prime hN ?_ fun r hr hrN h => ?_
    · apply F16.Glue.geometricRepresentation_injective cs
      refine Fold0.lin_ext (Q := ⟨Fin n, M, W, cs, χ, ?_⟩) fun j => ?_
      · exact irr_of o par dep hpar
      · change F16.CoxeterSystem.geometricRepresentation cs (c ^ N) (simpleRoot j) = F16.CoxeterSystem.geometricRepresentation cs 1 (simpleRoot j)
        rw [hck j N le_rfl, tN, vec_un, map_one]; rfl
    · obtain ⟨j, i, h1, h2⟩ := tp r hr hrN
      have h3 := hck j (N / r) (Nat.div_le_self _ _)
      rw [h, map_one] at h3
      have h4 := DFunLike.congr_fun h3 i
      change (simpleRoot j : Fin n →₀ ℝ) i = _ at h4
      rw [← vec_un (θ := θ), vec_apply, vec_apply, h1] at h4
      exact h2 (by exact_mod_cast (add_right_cancel h4).symm)
  unfold Bicolouring.order
  rw [← hord]
  change orderOf (χ.prod true * χ.prod false) = orderOf (χ.prod (!χ.colour o) * χ.prod (χ.colour o))
  cases χ.colour o
  · rfl
  · change _ = orderOf (χ.prod false * χ.prod true)
    rw [← orderOf_inv, mul_inv_rev, ← eq_inv_of_mul_eq_one_left (F44.Bridge.prod_mul_self cs χ false), ← eq_inv_of_mul_eq_one_left (F44.Bridge.prod_mul_self cs χ true)]
where
  irr_of {n : ℕ} {M : CoxeterMatrix (Fin n)} {col : Fin n → Bool} (o : Fin n) (par : Fin n → Fin n) (dep : Fin n → ℕ) (hpar : ∀ i, i ≠ o → dep (par i) < dep i ∧ M i (par i) ≠ 2 ∧ i ≠ par i ∧ col i = !col (par i)) : IsIrreducible M := by
    have reach : ∀ d, ∀ i, dep i = d → (coxeterGraph M).Reachable i o := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i hi
        by_cases hio : i = o
        · rw [hio]
        · obtain ⟨h1, h2, h3, _⟩ := hpar i hio
          exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h3, .inl h2⟩)).trans (ih _ (hi ▸ h1) (par i) rfl)
    exact ⟨⟨o⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨o, fun i => (reach _ i rfl).symm⟩⟩

end Num

end L85Row

set_option maxRecDepth 100000

namespace L85Row

open F16 F18 Num

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

namespace TE6

def col : Fin 6 → Bool := ![true, false, false, true, false, true]

def par : Fin 6 → Fin 6 := ![0, 3, 0, 2, 3, 4]

def dep : Fin 6 → ℕ := ![0, 3, 1, 2, 3, 4]

def tabL : List (List (List R)) := [[[(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]]]

def tab (j : Fin 6) (k : ℕ) (i : Fin 6) : R := ((tabL.getD j.val []).getD k []).getD i.val (0, 0)

theorem order {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₆ W) (χ : Bicolouring cs) : χ.order = 12 := by
  refine order_of_table cs χ (p := 0) (q := 0) (θ := 0) (by norm_num) (fun i k h h2 h3 => ((show ∀ i k : Fin 6, i = k ∨ CoxeterMatrix.E₆ i k = 2 ∨ CoxeterMatrix.E₆ i k = 3 from (by intro i; fin_cases i <;> decide)) i k).elim (fun h4 => absurd h4 h) (fun h4 => absurd h4 (not_or.2 ⟨h2, h3⟩))) 0 col rfl par dep (by decide) 12 (by norm_num) tab (by decide) (by decide) (by decide) fun r hr hrN => ?_
  have h : r = 2 ∨ r = 3 := by
    have h1 : r ∈ Nat.primeFactors 12 := Nat.mem_primeFactors.2 ⟨hr, hrN, by norm_num⟩
    have h2 : Nat.primeFactors 12 = {2, 3} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩

end TE6

namespace TE7

def col : Fin 7 → Bool := ![true, false, false, true, false, true, false]

def par : Fin 7 → Fin 7 := ![0, 3, 0, 2, 3, 4, 5]

def dep : Fin 7 → ℕ := ![0, 3, 1, 2, 3, 4, 5]

def tabL : List (List (List R)) := [[[(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]]]

def tab (j : Fin 7) (k : ℕ) (i : Fin 7) : R := ((tabL.getD j.val []).getD k []).getD i.val (0, 0)

theorem order {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₇ W) (χ : Bicolouring cs) : χ.order = 18 := by
  refine order_of_table cs χ (p := 0) (q := 0) (θ := 0) (by norm_num) (fun i k h h2 h3 => ((show ∀ i k : Fin 7, i = k ∨ CoxeterMatrix.E₇ i k = 2 ∨ CoxeterMatrix.E₇ i k = 3 from (by intro i; fin_cases i <;> decide)) i k).elim (fun h4 => absurd h4 h) (fun h4 => absurd h4 (not_or.2 ⟨h2, h3⟩))) 0 col rfl par dep (by decide) 18 (by norm_num) tab (by decide) (by decide) (by decide) fun r hr hrN => ?_
  have h : r = 2 ∨ r = 3 := by
    have h1 : r ∈ Nat.primeFactors 18 := Nat.mem_primeFactors.2 ⟨hr, hrN, by norm_num⟩
    have h2 : Nat.primeFactors 18 = {2, 3} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩

end TE7

namespace TE8

def col : Fin 8 → Bool := ![true, false, false, true, false, true, false, true]

def par : Fin 8 → Fin 8 := ![0, 3, 0, 2, 3, 4, 5, 6]

def dep : Fin 8 → ℕ := ![0, 3, 1, 2, 3, 4, 5, 6]

def tabL : List (List (List R)) := [[[(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(2, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (4, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (3, 0), (4, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (4, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-2, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-4, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-3, 0), (-4, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-3, 0), (-4, 0), (-6, 0), (-5, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-3, 0), (-4, 0), (-6, 0), (-5, 0), (-4, 0), (-3, 0), (-1, 0)], [(-2, 0), (-3, 0), (-4, 0), (-6, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0)], [(-2, 0), (-3, 0), (-4, 0), (-6, 0), (-5, 0), (-4, 0), (-2, 0), (-1, 0)], [(-2, 0), (-3, 0), (-4, 0), (-6, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-2, 0), (-3, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-4, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (3, 0), (4, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (3, 0), (4, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (3, 0), (4, 0), (6, 0), (5, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (3, 0), (4, 0), (6, 0), (5, 0), (4, 0), (3, 0), (1, 0)], [(2, 0), (3, 0), (4, 0), (6, 0), (5, 0), (4, 0), (3, 0), (2, 0)], [(2, 0), (3, 0), (4, 0), (6, 0), (5, 0), (4, 0), (2, 0), (1, 0)], [(2, 0), (3, 0), (4, 0), (6, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (2, 0), (3, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (4, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(2, 0), (2, 0), (3, 0), (4, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (3, 0), (3, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (2, 0), (4, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (3, 0), (3, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (3, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (2, 0), (3, 0), (4, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (4, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-2, 0), (-2, 0), (-3, 0), (-4, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-3, 0), (-3, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-2, 0), (-4, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-3, 0), (-3, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-3, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-2, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-2, 0), (-2, 0), (-4, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(2, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (2, 0), (2, 0), (4, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]]]

def tab (j : Fin 8) (k : ℕ) (i : Fin 8) : R := ((tabL.getD j.val []).getD k []).getD i.val (0, 0)

theorem order {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) : χ.order = 30 := by
  refine order_of_table cs χ (p := 0) (q := 0) (θ := 0) (by norm_num) (fun i k h h2 h3 => ((show ∀ i k : Fin 8, i = k ∨ CoxeterMatrix.E₈ i k = 2 ∨ CoxeterMatrix.E₈ i k = 3 from (by intro i; fin_cases i <;> decide)) i k).elim (fun h4 => absurd h4 h) (fun h4 => absurd h4 (not_or.2 ⟨h2, h3⟩))) 0 col rfl par dep (by decide) 30 (by norm_num) tab (by decide) (by decide) (by decide) fun r hr hrN => ?_
  have h : r = 2 ∨ r = 3 ∨ r = 5 := by
    have h1 : r ∈ Nat.primeFactors 30 := Nat.mem_primeFactors.2 ⟨hr, hrN, by norm_num⟩
    have h2 : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl | rfl
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩

end TE8

namespace TF4

def col : Fin 4 → Bool := ![true, false, true, false]

def par : Fin 4 → Fin 4 := ![0, 0, 1, 2]

def dep : Fin 4 → ℕ := ![0, 1, 2, 3]

def tabL : List (List (List R)) := [[[(1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, -1), (0, -1)], [(-1, 0), (-2, 0), (0, -1), (0, 0)], [(-1, 0), (-1, 0), (0, -1), (0, -1)], [(0, 0), (-1, 0), (0, -1), (0, 0)], [(-1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 1), (0, 1)], [(1, 0), (2, 0), (0, 1), (0, 0)], [(1, 0), (1, 0), (0, 1), (0, 1)], [(0, 0), (1, 0), (0, 1), (0, 0)], [(1, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (2, 0), (0, 1), (0, 1)], [(1, 0), (3, 0), (0, 2), (0, 1)], [(2, 0), (3, 0), (0, 2), (0, 1)], [(1, 0), (2, 0), (0, 2), (0, 1)], [(1, 0), (1, 0), (0, 1), (0, 0)], [(0, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-2, 0), (0, -1), (0, -1)], [(-1, 0), (-3, 0), (0, -2), (0, -1)], [(-2, 0), (-3, 0), (0, -2), (0, -1)], [(-1, 0), (-2, 0), (0, -2), (0, -1)], [(-1, 0), (-1, 0), (0, -1), (0, 0)], [(0, 0), (1, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (1, 0), (0, 0)], [(0, 0), (0, -1), (-1, 0), (-1, 0)], [(0, -1), (0, -2), (-2, 0), (-1, 0)], [(0, -1), (0, -2), (-3, 0), (-2, 0)], [(0, -1), (0, -2), (-3, 0), (-1, 0)], [(0, -1), (0, -1), (-2, 0), (-1, 0)], [(0, 0), (0, 0), (-1, 0), (0, 0)], [(0, 0), (0, 1), (1, 0), (1, 0)], [(0, 1), (0, 2), (2, 0), (1, 0)], [(0, 1), (0, 2), (3, 0), (2, 0)], [(0, 1), (0, 2), (3, 0), (1, 0)], [(0, 1), (0, 1), (2, 0), (1, 0)], [(0, 0), (0, 0), (1, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (1, 0)], [(0, 0), (0, 1), (1, 0), (0, 0)], [(0, 1), (0, 1), (1, 0), (1, 0)], [(0, 0), (0, 1), (2, 0), (1, 0)], [(0, 1), (0, 1), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0)], [(0, 0), (0, -1), (-1, 0), (0, 0)], [(0, -1), (0, -1), (-1, 0), (-1, 0)], [(0, 0), (0, -1), (-2, 0), (-1, 0)], [(0, -1), (0, -1), (-1, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (1, 0)]]]

def tab (j : Fin 4) (k : ℕ) (i : Fin 4) : R := ((tabL.getD j.val []).getD k []).getD i.val (0, 0)

theorem order {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.F₄ W) (χ : Bicolouring cs) : χ.order = 12 := by
  refine order_of_table cs χ (p := 0) (q := 2) (θ := Real.sqrt 2) (by rw [Real.mul_self_sqrt (by norm_num)]; norm_num) (fun i k h h2 h3 => by
    have h4 : CoxeterMatrix.F₄ i k = 4 := ((((show ∀ i k : Fin 4, i = k ∨ CoxeterMatrix.F₄ i k = 2 ∨ CoxeterMatrix.F₄ i k = 3 ∨ CoxeterMatrix.F₄ i k = 4 from (by intro i; fin_cases i <;> decide)) i k).resolve_left h).resolve_left h2).resolve_left h3
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h4, show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.cos_pi_div_four]; ring) 0 col rfl par dep (by decide) 12 (by norm_num) tab (by decide) (by decide) (by decide) fun r hr hrN => ?_
  have h : r = 2 ∨ r = 3 := by
    have h1 : r ∈ Nat.primeFactors 12 := Nat.mem_primeFactors.2 ⟨hr, hrN, by norm_num⟩
    have h2 : Nat.primeFactors 12 = {2, 3} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩

end TF4

namespace TH3

def col : Fin 3 → Bool := ![true, false, true]

def par : Fin 3 → Fin 3 := ![0, 0, 1]

def dep : Fin 3 → ℕ := ![0, 1, 2]

def tabL : List (List (List R)) := [[[(1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, -1), (0, -1)], [(0, -1), (0, -1), (-1, 0)], [(0, 0), (-1, 0), (0, -1)], [(-1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (0, 0)], [(0, 0), (0, 1), (0, 1)], [(0, 1), (0, 1), (1, 0)], [(0, 0), (1, 0), (0, 1)], [(1, 0), (0, 0), (0, 0)]],
  [[(0, 0), (1, 0), (0, 0)], [(1, 0), (1, 1), (0, 1)], [(0, 1), (0, 2), (1, 1)], [(0, 1), (1, 1), (1, 1)], [(1, 0), (1, 0), (0, 1)], [(0, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, -1), (0, -1)], [(0, -1), (0, -2), (-1, -1)], [(0, -1), (-1, -1), (-1, -1)], [(-1, 0), (-1, 0), (0, -1)], [(0, 0), (1, 0), (0, 0)]],
  [[(0, 0), (0, 0), (1, 0)], [(0, 0), (0, -1), (-1, 0)], [(0, -1), (-1, -1), (0, -1)], [(-1, 0), (-1, -1), (-1, -1)], [(0, -1), (0, -1), (0, -1)], [(0, 0), (0, 0), (-1, 0)], [(0, 0), (0, 1), (1, 0)], [(0, 1), (1, 1), (0, 1)], [(1, 0), (1, 1), (1, 1)], [(0, 1), (0, 1), (0, 1)], [(0, 0), (0, 0), (1, 0)]]]

def tab (j : Fin 3) (k : ℕ) (i : Fin 3) : R := ((tabL.getD j.val []).getD k []).getD i.val (0, 0)

theorem order {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W) (χ : Bicolouring cs) : χ.order = 10 := by
  refine order_of_table cs χ (p := 1) (q := 1) (θ := (1 + Real.sqrt 5) / 2) (by have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num); push_cast; nlinarith) (fun i k h h2 h3 => by
    have h4 : CoxeterMatrix.H₃ i k = 5 := ((((show ∀ i k : Fin 3, i = k ∨ CoxeterMatrix.H₃ i k = 2 ∨ CoxeterMatrix.H₃ i k = 3 ∨ CoxeterMatrix.H₃ i k = 5 from (by intro i; fin_cases i <;> decide)) i k).resolve_left h).resolve_left h2).resolve_left h3
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h4, show ((5 : ℕ) : ℝ) = 5 by norm_num, Real.cos_pi_div_five]; ring) 0 col rfl par dep (by decide) 10 (by norm_num) tab (by decide) (by decide) (by decide) fun r hr hrN => ?_
  have h : r = 2 ∨ r = 5 := by
    have h1 : r ∈ Nat.primeFactors 10 := Nat.mem_primeFactors.2 ⟨hr, hrN, by norm_num⟩
    have h2 : Nat.primeFactors 10 = {2, 5} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩

end TH3

namespace TH4

def col : Fin 4 → Bool := ![true, false, true, false]

def par : Fin 4 → Fin 4 := ![0, 0, 1, 2]

def dep : Fin 4 → ℕ := ![0, 1, 2, 3]

def tabL : List (List (List R)) := [[[(1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (0, -1)], [(0, 0), (0, -1), (0, -1), (-1, 0)], [(0, -1), (0, -1), (0, -1), (0, -1)], [(0, 0), (-1, 0), (-1, -1), (-1, -1)], [(-1, 0), (-1, -1), (-1, -1), (0, -1)], [(0, -1), (0, -1), (-1, -1), (-1, -1)], [(0, 0), (0, -1), (0, -2), (-1, -1)], [(0, -1), (-1, -1), (-1, -1), (0, -1)], [(-1, 0), (-1, 0), (-1, -1), (-1, -1)], [(0, 0), (0, -1), (-1, -1), (0, -1)], [(0, -1), (0, -1), (0, -1), (-1, 0)], [(0, 0), (0, 0), (0, -1), (0, -1)], [(0, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (0, 1)], [(0, 0), (0, 1), (0, 1), (1, 0)], [(0, 1), (0, 1), (0, 1), (0, 1)], [(0, 0), (1, 0), (1, 1), (1, 1)], [(1, 0), (1, 1), (1, 1), (0, 1)], [(0, 1), (0, 1), (1, 1), (1, 1)], [(0, 0), (0, 1), (0, 2), (1, 1)], [(0, 1), (1, 1), (1, 1), (0, 1)], [(1, 0), (1, 0), (1, 1), (1, 1)], [(0, 0), (0, 1), (1, 1), (0, 1)], [(0, 1), (0, 1), (0, 1), (1, 0)], [(0, 0), (0, 0), (0, 1), (0, 1)], [(0, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (0, 1)], [(0, 0), (0, 1), (1, 1), (1, 1)], [(0, 1), (0, 2), (0, 2), (1, 1)], [(0, 1), (1, 1), (1, 2), (1, 2)], [(1, 0), (2, 1), (2, 2), (1, 2)], [(1, 1), (1, 2), (2, 2), (1, 2)], [(0, 1), (0, 2), (1, 3), (2, 2)], [(0, 1), (1, 2), (1, 3), (1, 2)], [(1, 1), (2, 1), (2, 2), (1, 2)], [(1, 0), (1, 1), (2, 2), (1, 2)], [(0, 1), (0, 2), (1, 2), (1, 1)], [(0, 1), (0, 1), (0, 2), (1, 1)], [(0, 0), (1, 0), (1, 1), (0, 1)], [(1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (0, -1)], [(0, 0), (0, -1), (-1, -1), (-1, -1)], [(0, -1), (0, -2), (0, -2), (-1, -1)], [(0, -1), (-1, -1), (-1, -2), (-1, -2)], [(-1, 0), (-2, -1), (-2, -2), (-1, -2)], [(-1, -1), (-1, -2), (-2, -2), (-1, -2)], [(0, -1), (0, -2), (-1, -3), (-2, -2)], [(0, -1), (-1, -2), (-1, -3), (-1, -2)], [(-1, -1), (-2, -1), (-2, -2), (-1, -2)], [(-1, 0), (-1, -1), (-2, -2), (-1, -2)], [(0, -1), (0, -2), (-1, -2), (-1, -1)], [(0, -1), (0, -1), (0, -2), (-1, -1)], [(0, 0), (-1, 0), (-1, -1), (0, -1)], [(-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (0, -1)], [(-1, 0), (-1, -1), (-1, -1), (-1, -1)], [(0, -1), (0, -2), (-1, -2), (-1, -2)], [(0, -1), (-1, -2), (-1, -3), (-2, -2)], [(-1, -1), (-2, -2), (-2, -3), (-1, -3)], [(-1, -1), (-2, -2), (-3, -3), (-2, -3)], [(-1, -1), (-1, -3), (-2, -4), (-2, -3)], [(0, -2), (-1, -3), (-2, -4), (-2, -3)], [(-1, -1), (-2, -2), (-2, -4), (-2, -3)], [(-1, -1), (-2, -2), (-3, -3), (-1, -3)], [(-1, -1), (-1, -2), (-2, -3), (-2, -2)], [(0, -1), (0, -2), (-1, -3), (-1, -2)], [(0, -1), (-1, -1), (-1, -2), (-1, -1)], [(-1, 0), (-1, 0), (-1, -1), (0, -1)], [(0, 0), (0, 0), (-1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (0, 1)], [(1, 0), (1, 1), (1, 1), (1, 1)], [(0, 1), (0, 2), (1, 2), (1, 2)], [(0, 1), (1, 2), (1, 3), (2, 2)], [(1, 1), (2, 2), (2, 3), (1, 3)], [(1, 1), (2, 2), (3, 3), (2, 3)], [(1, 1), (1, 3), (2, 4), (2, 3)], [(0, 2), (1, 3), (2, 4), (2, 3)], [(1, 1), (2, 2), (2, 4), (2, 3)], [(1, 1), (2, 2), (3, 3), (1, 3)], [(1, 1), (1, 2), (2, 3), (2, 2)], [(0, 1), (0, 2), (1, 3), (1, 2)], [(0, 1), (1, 1), (1, 2), (1, 1)], [(1, 0), (1, 0), (1, 1), (0, 1)], [(0, 0), (0, 0), (1, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (1, 0)], [(0, 0), (0, 1), (0, 1), (0, 1)], [(0, 1), (1, 1), (1, 1), (1, 1)], [(1, 0), (1, 1), (1, 2), (1, 2)], [(0, 1), (1, 2), (2, 2), (1, 2)], [(1, 1), (1, 2), (1, 3), (2, 2)], [(0, 1), (1, 2), (2, 3), (1, 3)], [(1, 1), (2, 2), (2, 3), (2, 2)], [(1, 1), (1, 2), (2, 3), (1, 3)], [(0, 1), (1, 2), (2, 3), (2, 2)], [(1, 1), (1, 2), (1, 3), (1, 2)], [(0, 1), (1, 1), (2, 2), (1, 2)], [(1, 0), (1, 1), (1, 2), (1, 1)], [(0, 1), (0, 1), (1, 1), (0, 1)], [(0, 0), (0, 0), (0, 1), (1, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0)], [(0, 0), (0, -1), (0, -1), (0, -1)], [(0, -1), (-1, -1), (-1, -1), (-1, -1)], [(-1, 0), (-1, -1), (-1, -2), (-1, -2)], [(0, -1), (-1, -2), (-2, -2), (-1, -2)], [(-1, -1), (-1, -2), (-1, -3), (-2, -2)], [(0, -1), (-1, -2), (-2, -3), (-1, -3)], [(-1, -1), (-2, -2), (-2, -3), (-2, -2)], [(-1, -1), (-1, -2), (-2, -3), (-1, -3)], [(0, -1), (-1, -2), (-2, -3), (-2, -2)], [(-1, -1), (-1, -2), (-1, -3), (-1, -2)], [(0, -1), (-1, -1), (-2, -2), (-1, -2)], [(-1, 0), (-1, -1), (-1, -2), (-1, -1)], [(0, -1), (0, -1), (-1, -1), (0, -1)], [(0, 0), (0, 0), (0, -1), (-1, 0)], [(0, 0), (0, 0), (0, 0), (1, 0)]]]

def tab (j : Fin 4) (k : ℕ) (i : Fin 4) : R := ((tabL.getD j.val []).getD k []).getD i.val (0, 0)

theorem order {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₄ W) (χ : Bicolouring cs) : χ.order = 30 := by
  refine order_of_table cs χ (p := 1) (q := 1) (θ := (1 + Real.sqrt 5) / 2) (by have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num); push_cast; nlinarith) (fun i k h h2 h3 => by
    have h4 : CoxeterMatrix.H₄ i k = 5 := ((((show ∀ i k : Fin 4, i = k ∨ CoxeterMatrix.H₄ i k = 2 ∨ CoxeterMatrix.H₄ i k = 3 ∨ CoxeterMatrix.H₄ i k = 5 from (by intro i; fin_cases i <;> decide)) i k).resolve_left h).resolve_left h2).resolve_left h3
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h4, show ((5 : ℕ) : ℝ) = 5 by norm_num, Real.cos_pi_div_five]; ring) 0 col rfl par dep (by decide) 30 (by norm_num) tab (by decide) (by decide) (by decide) fun r hr hrN => ?_
  have h : r = 2 ∨ r = 3 ∨ r = 5 := by
    have h1 : r ∈ Nat.primeFactors 30 := Nat.mem_primeFactors.2 ⟨hr, hrN, by norm_num⟩
    have h2 : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl | rfl
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩

end TH4

end L85Row

namespace L85Row

open F16 F18 Num

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Rows

variable {W : Type} [Group W] [Finite W]

theorem TE7.irr : IsIrreducible CoxeterMatrix.E₇ := order_of_table.irr_of (col := TE7.col) 0 TE7.par TE7.dep (by decide)

theorem TE8.irr : IsIrreducible CoxeterMatrix.E₈ := order_of_table.irr_of (col := TE8.col) 0 TE8.par TE8.dep (by decide)

theorem TF4.irr : IsIrreducible CoxeterMatrix.F₄ := order_of_table.irr_of (col := TF4.col) 0 TF4.par TF4.dep (by decide)

theorem TH4.irr : IsIrreducible CoxeterMatrix.H₄ := order_of_table.irr_of (col := TH4.col) 0 TH4.par TH4.dep (by decide)

theorem TE6.irr : IsIrreducible CoxeterMatrix.E₆ := order_of_table.irr_of (col := TE6.col) 0 TE6.par TE6.dep (by decide)

end Rows

end L85Row

namespace L85Row

open F16 F18 Num

open Fold0 (rp_mul rp_inv rp_inv' rp_one)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem finite_below {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W') (Q : CoxFactor) (P : (Q.B →₀ ℝ) →ₗ[ℝ] (B' →₀ ℝ)) (hP : Function.Surjective P)
    (h : ∀ k, ∃ u : Q.G, ∀ v, P (rp Q u v) = F16.CoxeterSystem.geometricRepresentation cs' (cs'.simple k) (P v)) : Finite W' := by
  have ex : ∀ w : W', ∃ u : Q.G, ∀ v, P (rp Q u v) = F16.CoxeterSystem.geometricRepresentation cs' w (P v) := by
    intro w
    refine cs'.simple_induction (p := fun w => ∃ u : Q.G, ∀ v, P (rp Q u v) = F16.CoxeterSystem.geometricRepresentation cs' w (P v)) w h ⟨1, fun v => by rw [rp_one, map_one]; rfl⟩ (fun w w' h h' => ?_)
    obtain ⟨u, hu⟩ := h; obtain ⟨u', hu'⟩ := h'
    exact ⟨u * u', fun v => by rw [rp_mul, hu, hu', map_mul]; rfl⟩
  choose f hf using ex
  refine Finite.of_injective f fun w w' he => ?_
  apply F16.Glue.geometricRepresentation_injective cs'
  apply LinearMap.ext; intro v
  obtain ⟨v, rfl⟩ := hP v
  rw [← hf, ← hf, he]

namespace TE6

/-- the flip of `E₆` -/
def fl : Equiv.Perm (Fin 6) := ⟨![5, 1, 4, 3, 2, 0], ![5, 1, 4, 3, 2, 0], by decide, by decide⟩

/-- the node of `F₄` under a node of `E₆` -/
def pi (i : Fin 6) : Fin 4 := ![3, 0, 2, 1, 2, 3] i

/-- a node of `E₆` over a node of `F₄` -/
def sec (k : Fin 4) : Fin 6 := ![1, 3, 4, 5] k

noncomputable def scl (i : Fin 6) : ℝ := if i = 1 ∨ i = 3 then 1 else Real.sqrt 2 / 2

theorem form6 (i j : Fin 6) : F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i) (simpleRoot j) = if CoxeterMatrix.E₆ i j = 1 then 1 else if CoxeterMatrix.E₆ i j = 3 then -(1 / 2) else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have h : CoxeterMatrix.E₆ i j = 1 ∨ CoxeterMatrix.E₆ i j = 2 ∨ CoxeterMatrix.E₆ i j = 3 := by revert j; revert i; intro i; fin_cases i <;> decide
  rcases h with h | h | h <;> rw [h]
  · simp
  · simp
  · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three]; norm_num

theorem form4 (i j : Fin 4) : F16.CoxeterMatrix.geometricForm CoxeterMatrix.F₄ (simpleRoot i) (simpleRoot j) =
    if CoxeterMatrix.F₄ i j = 1 then 1 else if CoxeterMatrix.F₄ i j = 3 then -(1 / 2) else if CoxeterMatrix.F₄ i j = 4 then -(Real.sqrt 2 / 2) else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have h : CoxeterMatrix.F₄ i j = 1 ∨ CoxeterMatrix.F₄ i j = 2 ∨ CoxeterMatrix.F₄ i j = 3 ∨ CoxeterMatrix.F₄ i j = 4 := by revert j; revert i; intro i; fin_cases i <;> decide
  rcases h with h | h | h | h <;> rw [h]
  · simp
  · simp
  · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three]; norm_num
  · rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.cos_pi_div_four]; norm_num

theorem gram6 (k : Fin 4) (j : Fin 6) : scl j * F16.CoxeterMatrix.geometricForm CoxeterMatrix.F₄ (simpleRoot k) (simpleRoot (pi j)) =
    ∑ i ∈ Finset.univ.filter (fun i => pi i = k), scl i * F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i) (simpleRoot j) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Finset.sum_filter, form4]
  simp only [form6, Fin.sum_univ_six]
  fin_cases k <;> fin_cases j <;> simp [pi, scl, CoxeterMatrix.E₆, CoxeterMatrix.F₄] <;> nlinarith

theorem fib6 : ∀ i j : Fin 6, pi j = pi i ↔ (j = i ∨ j = fl i) := by intro i; fin_cases i <;> decide

theorem orth6 : ∀ i : Fin 6, fl i ≠ i → CoxeterMatrix.E₆ i (fl i) = 2 := by decide

end TE6

end L85Row

namespace L85Row

open F16 F18 Num

open Fold0 (rp_mul rp_inv rp_inv' rp_one lin_ext)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

namespace TE6

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₆ W) (χ : Bicolouring cs)

@[reducible] def Q6 : CoxFactor := ⟨Fin 6, CoxeterMatrix.E₆, W, cs, χ, TE6.irr⟩

/-- the system of type `F₄` -/
abbrev W4 : Type := (CoxeterMatrix.F₄).Group

/-- its Coxeter system -/
def cs4 : CoxeterSystem CoxeterMatrix.F₄ W4 := (CoxeterMatrix.F₄).toCoxeterSystem

/-- the projection -/
noncomputable def P6 : (Fin 6 →₀ ℝ) →ₗ[ℝ] (Fin 4 →₀ ℝ) := Finsupp.linearCombination ℝ fun i => scl i • simpleRoot (pi i)

theorem P6_simple (i : Fin 6) : P6 (simpleRoot i) = scl i • simpleRoot (pi i) := by simp [P6, simpleRoot]

theorem scl_pos (i : Fin 6) : 0 < scl i := by unfold scl; split_ifs <;> positivity

theorem scl_fl (i : Fin 6) : scl (fl i) = scl i := by
  unfold scl
  have : (fl i = 1 ∨ fl i = 3) ↔ (i = 1 ∨ i = 3) := by revert i; decide
  simp only [this]

theorem pi_sec (k : Fin 4) : pi (sec k) = k := by revert k; decide

theorem P6_surj : Function.Surjective P6 := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg => obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg; exact ⟨a + b, map_add _ _ _⟩
  | single k r =>
    refine ⟨(r / scl (sec k)) • simpleRoot (sec k), ?_⟩
    rw [map_smul, P6_simple, smul_smul, div_mul_cancel₀ _ (scl_pos _).ne', pi_sec]; simp [simpleRoot]

theorem form_P6 (k : Fin 4) (v : Fin 6 →₀ ℝ) : F16.CoxeterMatrix.geometricForm CoxeterMatrix.F₄ (simpleRoot k) (P6 v) =
    ∑ i ∈ Finset.univ.filter (fun i => pi i = k), scl i * F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [map_add]; ring
  | single j r =>
    have H : Finsupp.single j r = r • simpleRoot j := by simp [simpleRoot]
    rw [H, map_smul, map_smul, P6_simple, map_smul, smul_eq_mul, smul_eq_mul, gram6, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring

theorem lift6 (k : Fin 4) : ∃ u : W, ∀ v, P6 (F16.CoxeterSystem.geometricRepresentation cs u v) = F16.CoxeterSystem.geometricRepresentation cs4 (cs4.simple k) (P6 v) := by
  obtain ⟨i, rfl⟩ : ∃ i, pi i = k := ⟨sec k, pi_sec k⟩
  have rs : ∀ (i : Fin 6) v, F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v = v - (2 * F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i) v) • simpleRoot i := fun i v => F16.Glue.geometricRepresentation_simple_apply cs i v
  by_cases h : fl i = i
  · refine ⟨cs.simple i, fun v => ?_⟩
    have hf : Finset.univ.filter (fun j => pi j = pi i) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; rw [fib6, h, or_self]
    rw [rs, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, P6_simple, form_P6, hf, Finset.sum_singleton, smul_smul]; congr 2; ring
  · have ho : F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i) (simpleRoot (fl i)) = 0 := by
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, orth6 i h]; simp
    refine ⟨cs.simple i * cs.simple (fl i), fun v => ?_⟩
    have hf : Finset.univ.filter (fun j => pi j = pi i) = {i, fl i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; rw [fib6]
    have hp : pi (fl i) = pi i := (fib6 i (fl i)).2 (.inr rfl)
    rw [map_mul, Module.End.mul_apply, rs, rs, map_sub (F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i)), map_smul (F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i)), ho, smul_zero, sub_zero,
      F16.Glue.geometricRepresentation_simple_apply, map_sub, map_sub, map_smul, map_smul, P6_simple, P6_simple, form_P6, hf, Finset.sum_pair (Ne.symm h), hp, scl_fl, smul_smul, smul_smul, sub_sub, ← add_smul]
    congr 2; ring

include cs χ in
theorem finite4 : Finite W4 := finite_below cs4 (Q6 cs χ) P6 P6_surj (fun k => lift6 cs k)

theorem sec_mat : ∀ i j : Fin 4, i = j ∨ CoxeterMatrix.F₄ i j = 2 ∨ CoxeterMatrix.E₆ (sec i) (sec j) ≠ 2 := by intro i; fin_cases i <;> decide

theorem ent6 : ∀ i j : Fin 6, i = j ∨ CoxeterMatrix.E₆ i j = 2 ∨ CoxeterMatrix.E₆ i j = 3 := by intro i; fin_cases i <;> decide

/-- the colours of `F₄` -/
def chi4 : Bicolouring cs4 where
  colour k := χ.colour (sec k)
  comm i j h := by
    by_cases hij : i = j
    · rw [hij]
    · have hM : CoxeterMatrix.F₄ i j = 2 := by
        by_contra hc
        have h1 : CoxeterMatrix.E₆ (sec i) (sec j) ≠ 2 := ((sec_mat i j).resolve_left hij).resolve_left hc
        have h2 : sec i ≠ sec j := fun h => hij (by rw [← pi_sec i, h, pi_sec])
        have h0 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h2 h
        rw [form6, ite_eq_right (CoxeterMatrix.E₆.off_diagonal _ _ h2)] at h0
        have h3 : CoxeterMatrix.E₆ (sec i) (sec j) = 3 := ((ent6 _ _).resolve_left h2).resolve_left h1
        rw [ite_eq_left h3] at h0; norm_num at h0
      exact F18.OptApi.simple_commute_of_two cs4 hM

@[reducible] noncomputable def Q4 : CoxFactor := @CoxFactor.mk (Fin 4) inferInstance inferInstance CoxeterMatrix.F₄ W4 inferInstance (finite4 cs χ) cs4 (chi4 cs χ) TF4.irr

end TE6

end L85Row

namespace L85Row

open F16 F18

open DNM1 DNM4A DNM5 DNM1Aux DNM9

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

namespace TDF

/-- the node of `B_(m+1)` under a node of `D_(m+2)` -/
def pi (m : ℕ) (i : Fin (m + 2)) : Fin (m + 1) := ⟨min i.val m, by omega⟩

/-- the exchange of the two end nodes -/
def sw (m : ℕ) : Equiv.Perm (Fin (m + 2)) := Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩

/-- two nodes are joined -/
def adj (m i j : ℕ) : Prop := (i + 1 = j ∧ j ≤ m) ∨ (j + 1 = i ∧ i ≤ m) ∨ (i + 1 = m ∧ j = m + 1) ∨ (j + 1 = m ∧ i = m + 1)

instance (m i j : ℕ) : Decidable (adj m i j) := by unfold adj; infer_instance

/-- the system of type `B_(m+1)` -/
abbrev WB (m : ℕ) : Type := (CoxeterMatrix.B (m + 1)).Group

def csB (m : ℕ) : CoxeterSystem (CoxeterMatrix.B (m + 1)) (WB m) := (CoxeterMatrix.B (m + 1)).toCoxeterSystem

/-- the system of type `A_(2m+1)` -/
abbrev WA (m : ℕ) : Type := (CoxeterMatrix.A (2 * m + 1)).Group

def csA (m : ℕ) : CoxeterSystem (CoxeterMatrix.A (2 * m + 1)) (WA m) := (CoxeterMatrix.A (2 * m + 1)).toCoxeterSystem

theorem finA (m : ℕ) : Finite (WA m) := FOLDB.finite_A (csA m)

open FOLDB in
/-- the simple reflections of `B_(m+1)` lift to `A_(2m+1)` (FOLDB.lift_simple without the hypothesis that the group below is finite) -/
theorem liftB {m : ℕ} (k : Fin (m + 1)) : ∃ u : WA m, ∀ v, pr m (F16.CoxeterSystem.geometricRepresentation (csA m) u v) =
    F16.CoxeterSystem.geometricRepresentation (csB m) ((csB m).simple k) (pr m v) := by
  by_cases hk : k.val = m
  · refine ⟨(csA m).simple (lo m k), fun v => ?_⟩
    rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, form_pr, sum_fib,
      ite_eq_left hk, map_sub, map_smul, pr_simple, fn_lo, smul_smul]
    congr 2; ring
  · refine ⟨(csA m).simple (lo m k) * (csA m).simple (hi m k), fun v => ?_⟩
    rw [map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_simple_apply,
      F16.Glue.geometricRepresentation_simple_apply (csA m) (hi m k), F16.Glue.geometricRepresentation_simple_apply, form_pr,
      sum_fib, ite_eq_right hk]
    have h0 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2 * m + 1)) (simpleRoot (lo m k)) (simpleRoot (hi m k)) = 0 := by
      have q1 : (lo m k).val = k.val := rfl
      have q2 : (hi m k).val = 2 * m - k.val := rfl
      have := k.isLt
      rw [formA, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [map_sub, map_smul, h0, smul_eq_mul, mul_zero, sub_zero, pr_simple, fn_lo, fn_hi, smul_smul]
    rw [sub_sub, ← add_smul]
    congr 2; ring

variable {m : ℕ} {W : Type} [Group W] [Finite W] {M : CoxeterMatrix (Fin (m + 2))} {cs : CoxeterSystem M W} (hm : 2 ≤ m) (hD : IsTypeD (m + 2) M) (χ : Bicolouring cs)

include hD in
theorem entD (i j : Fin (m + 2)) : M i j = if i.val = j.val then 1 else if adj m i.val j.val then 3 else 2 := by
  have h := hD i j
  change M i j = _ at h
  rw [h]; unfold dM adj
  simp only [Fin.ext_iff]
  split_ifs <;> first | rfl | omega

include hD in
theorem formD (i j : Fin (m + 2)) : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = if i.val = j.val then 1 else if adj m i.val j.val then -(1 / 2) else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, entD hD]
  split_ifs
  · simp
  · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three]
  · simp

theorem sumD (g : Fin (m + 2) → ℝ) (k : Fin (m + 1)) : ∑ i ∈ Finset.univ.filter (fun i => pi m i = k), g i =
    if k.val < m then g ⟨k.val, by omega⟩ else g ⟨m, by omega⟩ + g ⟨m + 1, by omega⟩ := by
  have hk := k.isLt
  split_ifs with h
  · have : Finset.univ.filter (fun i => pi m i = k) = {⟨k.val, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, pi]; omega
    rw [this, Finset.sum_singleton]
  · have : Finset.univ.filter (fun i => pi m i = k) = {⟨m, by omega⟩, ⟨m + 1, by omega⟩} := by
      ext i; have := i.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pi]; omega
    rw [this, Finset.sum_pair (by simp [Fin.ext_iff])]

include hm hD in
/-- its colours -/
def chiB : Bicolouring (csB m) where
  colour k := χ.colour ⟨k.val, by omega⟩
  comm i j h := by
    by_cases hij : i = j
    · rw [hij]
    · have hM : CoxeterMatrix.B (m + 1) i j = 2 := by
        by_contra hc
        have hadj : adj m i.val j.val := by
          have h1 := FOLDB.entryB (m + 1) i j
          rw [ite_eq_right hij] at h1
          have hi := i.isLt; have hj := j.isLt
          unfold adj
          by_contra h2
          apply hc; rw [h1, ite_eq_right (by omega), ite_eq_right (by omega)]
        have hne : (⟨i.val, by omega⟩ : Fin (m + 2)) ≠ ⟨j.val, by omega⟩ := fun e => hij (Fin.ext (Fin.mk.inj e))
        have h0 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hne h
        rw [formD hD, ite_eq_right (fun e => hij (Fin.ext e)), ite_eq_left hadj] at h0
        norm_num at h0
      exact F18.OptApi.simple_commute_of_two (csB m) hM

include hm hD χ in
theorem finB : Finite (WB m) := by
  have := finA m
  exact finite_below (csB m) ⟨Fin (2 * m + 1), CoxeterMatrix.A (2 * m + 1), WA m, csA m, FOLDB.up (csA m) (chiB hm hD χ), DICTA.path_irreducible (by omega)⟩ (FOLDB.pr m) FOLDB.pr_surj (fun k => liftB k)

@[reducible] def QD : CoxFactor := ⟨Fin (m + 2), M, W, cs, χ, DNM9VEC.irr_D (by omega) hD⟩

@[reducible] noncomputable def QBD : CoxFactor := @CoxFactor.mk (Fin (m + 1)) inferInstance inferInstance (CoxeterMatrix.B (m + 1)) (WB m) inferInstance (finB hm hD χ) (csB m) (chiB hm hD χ) (FOLDB.irrB m)

end TDF

end L85Row
