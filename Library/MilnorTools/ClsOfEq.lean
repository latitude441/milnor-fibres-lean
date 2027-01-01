/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TriZeroRight
public import Library.MilnorTools.MutMMutM

@[expose] public section

/-!
# Finitely many hearts in an interval

HAND PROOF. The file proves `unitProof_INTERVAL`. The hypotheses are: the spaces of maps are finite-dimensional, K₀ has a finite basis, the collections of simple objects reached by tilts are good, their classes follow the mutation rule, and the mutation words give only finitely many changes of coordinates.
(1) The finiteness of the changes of coordinates passes to each collection that a word reaches (`T3_of_reach`).
(2) Along a chain of forward tilts in the interval of Y, the mutation word is linear on the vectors with coordinates ≥ 0. Its matrix is that of the classes of the simple objects (`chain_lin`). The reason is that the class of an object of the heart has coordinates ≥ 0.
(3) So the word determines the classes at the end of the chain (`cls_of_eq`). By the hypothesis there are finitely many families of classes (`fin_cls`), and finitely many extension classes Up Z 0 (`fin_up`).
(4) Let U be an extension class between Up Y 1 and Up Y 0. By (3) take an end Z of a chain with U ⊆ Up Z 0 and Up Z 0 minimal. If the two are different, some simple object of Z is not in U. The forward tilt at this object is still in the family and is strictly smaller. This is a contradiction, so U = Up Z 0 (`reach_cl`).
(5) The other clauses of the theorem follow from (3) and (4).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace INTERVAL

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD

open CLCHART (mutM mutT Reach)

universe v u

section Defs

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type}

/-- a chain of forward tilts `Y = Z₀ → Z₁ → ... → Z` in which each member (also the first and the last one) has the property `P` -/
inductive FCh (P : (B → C) → Prop) (Y : B → C) : (B → C) → Prop
  | base : P Y → FCh P Y Y
  | step {Z Z' : B → C} (k : B) : FCh P Y Z → Fwd Z k Z' → P Z' → FCh P Y Z'

/-- the matrix `v_X` with real entries -/
noncomputable def vR (X : B → C) : Matrix B B ℝ := fun i j => (vM X i j : ℝ)

variable (C) in
/-- K3 (b), first clause: all `Hom` spaces are finite-dimensional -/
def HomFin : Prop := ∀ E F : C, Module.Finite ℂ (E ⟶ F)

/-- G2 (a), first clause: each reachable collection is `Good` -/
def G2a (S : B → C) : Prop := ∀ Y, Rch S Y → Good Y

variable [DecidableEq B]

def G3a (S : B → C) : Prop := ∀ (Y Y' : B → C) (k : B), Rch S Y → Fwd Y k Y' →
  cls (Y' k) = -cls (Y k) ∧ (∀ j ≠ k, cls (Y' j) = cls (Y j) + max 0 (vM Y k j) • cls (Y k)) ∧ vR Y' = mutM (vR Y) k

/-- T3 for the matrix `v₀`: the words of mutations reach finitely many coordinate changes -/
def T3 (v₀ : Matrix B B ℝ) : Prop := {φ | ∃ v, Reach v₀ v φ}.Finite

/-- **G4.** Let `Y` be reachable from `S`. (a) The classes `Up Z 0`, for the `Z` that come from `Y` by forward tilts inside the interval of `Y`, are finitely many.
(b) Each extension class `U` with `Up Y 1 ⊆ U ⊆ Up Y 0` is `Up Z 0` for the end `Z` of a chain of forward tilts from `Y`, and each member `Z'` of the chain is in the interval of `Y` and has `U ⊆ Up Z' 0`. -/
def G4 (S : B → C) : Prop := ∀ Y, Rch S Y →
  {U : C → Prop | ∃ Z, FCh (Itv Y) Y Z ∧ U = Up Z 0}.Finite ∧
  ∀ U : C → Prop, IsExtCl U → (∀ E, Up Y 1 E → U E) → (∀ E, U E → Up Y 0 E) →
    ∃ Z, FCh (fun Z' => Itv Y Z' ∧ ∀ E, U E → Up Z' 0 E) Y Z ∧ ∀ E, U E ↔ Up Z 0 E

/-- Corollaries of G4: (c) the interval of `Y` has finitely many extension classes at all; (d) the classes `[Z i]` in `K_0(C)` of the chain members are finitely many families; (e) each simple-minded collection in the interval is the end of a chain, up to the labels. -/
def G4cor (S : B → C) : Prop := ∀ Y, Rch S Y →
  {U : C → Prop | IsExtCl U ∧ (∀ E, Up Y 1 E → U E) ∧ ∀ E, U E → Up Y 0 E}.Finite ∧
  {c : B → K0 C | ∃ Z, FCh (Itv Y) Y Z ∧ c = fun i => cls (Z i)}.Finite ∧
  ∀ X, SMC X → Itv Y X → ∃ Z, FCh (Itv Y) Y Z ∧ ∃ π : B ≃ B, ∀ i, Nonempty (X i ≅ Z (π i))

end Defs

def UNIT_INTERVAL : Prop :=
  ∀ (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    [Linear ℂ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (B : Type) [Fintype B] [DecidableEq B] (S : B → C),
    HomFin C → Nonempty (Module.Basis B ℤ (K0 C)) → G2a S → G3a S → T3 (vR S) → G4 S ∧ G4cor S

end INTERVAL

namespace INTERVAL

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD

open CLCHART (mutM mutT Reach)

universe v u

section Num

variable {B : Type} [DecidableEq B]

theorem reach_trans {v₀ v₁ v₂ : Matrix B B ℝ} {φ ψ : (B → ℝ) → (B → ℝ)} (h : Reach v₀ v₁ ψ) (h' : Reach v₁ v₂ φ) : Reach v₀ v₂ (φ ∘ ψ) := by
  induction h' with
  | base => exact h
  | step k _ ih => exact .step k ih

theorem mutT_surj (v : Matrix B B ℝ) (k : B) : Function.Surjective (mutT v k) := fun w =>
  ⟨mutT (mutM v k) k w, by have := CLCHART.mutT_mutT (mutM v k) k w; rwa [CLCHART.mutM_mutM] at this⟩

theorem reach_surj {v₀ v : Matrix B B ℝ} {φ : (B → ℝ) → (B → ℝ)} (h : Reach v₀ v φ) : Function.Surjective φ := by
  induction h with
  | base => exact Function.surjective_id
  | step k _ ih => exact (mutT_surj _ k).comp ih

/-- finiteness goes along a word -/
theorem T3_of_reach {v₀ v₁ : Matrix B B ℝ} {ψ : (B → ℝ) → (B → ℝ)} (h : Reach v₀ v₁ ψ) (hf : T3 v₀) : T3 v₁ := by
  refine Set.Finite.of_injOn (t := {φ | ∃ v, Reach v₀ v φ}) (f := fun φ => φ ∘ ψ) (fun φ ⟨v, hv⟩ => ⟨v, reach_trans h hv⟩) (fun φ _ φ' _ he => ?_) hf
  exact (reach_surj h).injective_comp_right he

theorem mutT_pos (v : Matrix B B ℝ) (k : B) (w : B → ℝ) (h : 0 ≤ w k) (j : B) : mutT v k w j = if j = k then -w k else w j + max 0 (v k j) * w k := by
  unfold mutT
  by_cases hj : j = k
  · simp [hj]
  · by_cases hv : 0 ≤ v k j
    · simp [hj, hv, max_eq_right h]
    · simp [hj, hv, max_eq_left (not_le.1 hv).le, h]

end Num

section Cat

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type} {S Y : B → C}

theorem FCh.mono {P Q : (B → C) → Prop} (h : ∀ Z, P Z → Q Z) {Z : B → C} (hZ : FCh P Y Z) : FCh Q Y Z := by
  induction hZ with
  | base h0 => exact .base (h _ h0)
  | step k _ hk h1 ih => exact .step k ih hk (h _ h1)

theorem FCh.last {P : (B → C) → Prop} {Z : B → C} (hZ : FCh P Y Z) : P Z := by
  cases hZ <;> assumption

theorem FCh.rch {P : (B → C) → Prop} (hY : Rch S Y) {Z : B → C} (hZ : FCh P Y Z) : Rch S Z := by
  induction hZ with
  | base _ => exact hY
  | step k _ hk _ ih => exact .fwd ih hk

theorem hom0 (hF : HomFin C) {E F : C} (h : Module.finrank ℂ (E ⟶ F) = 0) (f : E ⟶ F) : f = 0 := by
  have := hF E F
  have := Module.finrank_zero_iff.1 h
  exact Subsingleton.elim _ _

theorem Good.rigid (hF : HomFin C) {X : B → C} (h : Good X) (k : B) (f : X k ⟶ (X k)⟦(1:ℤ)⟧) : f = 0 := hom0 hF (by rw [h.2.1 k 1]; norm_num) f

theorem Good.le_one (hF : HomFin C) {X : B → C} (h : Good X) {j k : B} (hj : j ≠ k) : (∀ f : X j ⟶ (X k)⟦(1:ℤ)⟧, f = 0) ∨ Module.finrank ℂ (X j ⟶ (X k)⟦(1:ℤ)⟧) = 1 := by
  have := h.2.2 j k hj
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ (X j ⟶ (X k)⟦(1:ℤ)⟧)) with h0 | h0
  · exact .inl (hom0 hF h0)
  · exact .inr (by omega)

theorem vR_iso {X X' : B → C} (h : ∀ i, Nonempty (X i ≅ X' i)) : vR X = vR X' := by
  have key : ∀ i j, Module.finrank ℂ (X i ⟶ (X j)⟦(1:ℤ)⟧) = Module.finrank ℂ (X' i ⟶ (X' j)⟦(1:ℤ)⟧) := fun i j => by
    obtain ⟨a⟩ := h i; obtain ⟨b⟩ := h j
    exact finrank_iso a ((shiftFunctor C (1:ℤ)).mapIso b)
  funext i j
  simp only [vR, vM, key]

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] [IsTriangulated C] [DecidableEq B]

/-- each reachable collection has a matrix that a word of mutations reaches from the matrix of `S` -/
theorem rch_reach (hF : HomFin C) (h2 : G2a S) (h3 : G3a S) (hY : Rch S Y) : ∃ φ, Reach (vR S) (vR Y) φ := by
  induction hY with
  | base h => exact ⟨id, by rw [vR_iso h]; exact .base⟩
  | @fwd X Y k hX hk ih =>
    obtain ⟨φ, hφ⟩ := ih
    exact ⟨_, by rw [(h3 X Y k hX hk).2.2]; exact .step k hφ⟩
  | @bwd X Y k hX hk ih =>
    obtain ⟨φ, hφ⟩ := ih
    have h1 : Fwd Y k X := ((m2b X k (h2 X hX).1 (Good.rigid hF (h2 X hX) k)).2 Y hk).2.2
    have h4 : vR Y = mutM (vR X) k := by rw [(h3 Y X k (.bwd hX hk) h1).2.2, CLCHART.mutM_mutM]
    exact ⟨_, by rw [h4]; exact .step k hφ⟩

/-- the class of an object of the heart has coordinates `≥ 0` -/
theorem repr_nonneg (b : Module.Basis B ℤ (K0 C)) (hb : ∀ i, b i = cls (Y i)) {E : C} (hE : Hrt Y E) (j : B) : 0 ≤ b.repr (cls E) j := by
  refine ExtCl.ind (R := fun E => 0 ≤ b.repr (cls E) j) (fun E h => by rw [cls_add.zero h]; simp) ?_ (fun A E D t h1 h2 => by rw [cls_add.tri t]; simpa using add_nonneg h1 h2) hE
  rintro E ⟨i, ⟨e⟩⟩
  rw [cls_add.iso e, ← hb i, b.repr_self, Finsupp.single_apply]
  split <;> norm_num

variable [Fintype B]

/-- G3 (c), in the form that is used: along a chain in the interval of `Y` the word of mutations is linear on `x ≥ 0`, with the matrix of the classes -/
theorem chain_lin (h2 : G2a S) (h3 : G3a S) (hY : Rch S Y) (b : Module.Basis B ℤ (K0 C)) (hb : ∀ i, b i = cls (Y i)) {Z : B → C} (hZ : FCh (Itv Y) Y Z) :
    ∃ φ, Reach (vR Y) (vR Z) φ ∧ ∀ x : B → ℝ, (∀ j, 0 ≤ x j) → ∀ i, φ x i = ∑ j, (b.repr (cls (Z i)) j : ℝ) * x j := by
  induction hZ with
  | base _ =>
    refine ⟨id, .base, fun x _ i => ?_⟩
    simp [← hb, Finsupp.single_apply]
  | @step Z Z' k hZ hk hI ih =>
    obtain ⟨φ, hφ, hl⟩ := ih
    have hRZ := hZ.rch hY
    have hp : Hrt Y (Z k) := m5c Y Z Z' (h2 Y hY).1 (h2 Z hRZ).1 hZ.last k hk hI
    obtain ⟨e1, e2, e3⟩ := h3 Z Z' k hRZ hk
    refine ⟨_, by rw [e3]; exact .step k hφ, fun x hx i => ?_⟩
    have h0 : 0 ≤ φ x k := by
      rw [hl x hx k]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast repr_nonneg b hb hp j) (hx j)
    rw [Function.comp_apply, mutT_pos _ _ _ h0]
    by_cases hi : i = k
    · subst hi
      simp [e1, hl x hx, Finset.sum_neg_distrib]
    · rw [ite_eq_right hi, hl x hx, hl x hx, e2 i hi, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, vR]
      push_cast
      ring

/-- a word of mutations fixes the classes at the end of the chain -/
theorem cls_of_eq (b : Module.Basis B ℤ (K0 C)) {Z Z' : B → C} {φ : (B → ℝ) → (B → ℝ)}
    (h : ∀ x : B → ℝ, (∀ j, 0 ≤ x j) → ∀ i, φ x i = ∑ j, (b.repr (cls (Z i)) j : ℝ) * x j)
    (h' : ∀ x : B → ℝ, (∀ j, 0 ≤ x j) → ∀ i, φ x i = ∑ j, (b.repr (cls (Z' i)) j : ℝ) * x j) (i : B) : cls (Z i) = cls (Z' i) := by
  refine b.repr.injective (Finsupp.ext fun j => ?_)
  have hx : ∀ l, 0 ≤ (Pi.single j 1 : B → ℝ) l := fun l => by
    by_cases hl : l = j
    · subst hl; simp
    · simp [hl]
  have := (h _ hx i).symm.trans (h' _ hx i)
  simpa [Pi.single_apply] using this

/-- (d): finitely many families of classes -/
theorem fin_cls (hF : HomFin C) (h2 : G2a S) (h3 : G3a S) (hT : T3 (vR S)) (hY : Rch S Y) (b : Module.Basis B ℤ (K0 C)) (hb : ∀ i, b i = cls (Y i)) :
    {c : B → K0 C | ∃ Z, FCh (Itv Y) Y Z ∧ c = fun i => cls (Z i)}.Finite := by
  obtain ⟨ψ, hψ⟩ := rch_reach hF h2 h3 hY
  have hf : T3 (vR Y) := T3_of_reach hψ hT
  have key : ∀ c ∈ {c : B → K0 C | ∃ Z, FCh (Itv Y) Y Z ∧ c = fun i => cls (Z i)}, ∃ φ, (∃ v, Reach (vR Y) v φ) ∧
      ∀ x : B → ℝ, (∀ j, 0 ≤ x j) → ∀ i, φ x i = ∑ j, (b.repr (c i) j : ℝ) * x j := by
    rintro c ⟨Z, hZ, rfl⟩
    obtain ⟨φ, h1, h4⟩ := chain_lin h2 h3 hY b hb hZ
    exact ⟨φ, ⟨_, h1⟩, h4⟩
  choose! F hF1 hF2 using key
  refine Set.Finite.of_injOn (t := {φ | ∃ v, Reach (vR Y) v φ}) (f := F) (fun c hc => hF1 c hc) ?_ hf
  rintro c hc c' hc' he
  have h1 := hF2 c hc
  have h4 := hF2 c' hc'
  obtain ⟨Z, _, rfl⟩ := hc
  obtain ⟨Z', _, rfl⟩ := hc'
  rw [← he] at h4
  exact funext fun i => cls_of_eq b h1 h4 i

/-- (a) -/
theorem fin_up (hF : HomFin C) (hK : Nonempty (Module.Basis B ℤ (K0 C))) (h2 : G2a S) (h3 : G3a S) (hT : T3 (vR S)) (hY : Rch S Y) :
    {U : C → Prop | ∃ Z, FCh (Itv Y) Y Z ∧ U = Up Z 0}.Finite := by
  obtain ⟨b₀⟩ := hK
  obtain ⟨b, hb⟩ := m1d b₀ Y (h2 Y hY).1
  have hf := fin_cls hF h2 h3 hT hY b hb
  have : Nonempty (B → C) := ⟨Y⟩
  have key : ∀ U ∈ {U : C → Prop | ∃ Z, FCh (Itv Y) Y Z ∧ U = Up Z 0}, ∃ Z, FCh (Itv Y) Y Z ∧ U = Up Z 0 := fun _ h => h
  choose! F hF1 hF2 using key
  refine Set.Finite.of_injOn (t := {c : B → K0 C | ∃ Z, FCh (Itv Y) Y Z ∧ c = fun i => cls (Z i)}) (f := fun (U : C → Prop) (i : B) => cls (F U i)) (fun U hU => ⟨F U, hF1 U hU, rfl⟩) ?_ hf
  intro U hU U' hU' he
  obtain ⟨b1, hb1⟩ := m1d b₀ (F U) (h2 _ ((hF1 U hU).rch hY)).1
  rw [hF2 U hU, hF2 U' hU']
  funext E
  exact propext (m6cls Y (F U) (F U') (h2 Y hY).1 (h2 _ ((hF1 U hU).rch hY)).1 (h2 _ ((hF1 U' hU').rch hY)).1 (hF1 U hU).last (hF1 U' hU').last ⟨b1, hb1⟩
    ⟨Equiv.refl B, fun i => (congrFun he i).symm⟩ E)

/-- (b) -/
theorem reach_cl (hF : HomFin C) (h2 : G2a S) (hY : Rch S Y) (hfin : {U : C → Prop | ∃ Z, FCh (Itv Y) Y Z ∧ U = Up Z 0}.Finite)
    (U : C → Prop) (hU : IsExtCl U) (hU1 : ∀ E, Up Y 1 E → U E) (hU0 : ∀ E, U E → Up Y 0 E) :
    ∃ Z, FCh (fun Z' => Itv Y Z' ∧ ∀ E, U E → Up Z' 0 E) Y Z ∧ ∀ E, U E ↔ Up Z 0 E := by
  let P : (B → C) → Prop := fun Z' => Itv Y Z' ∧ ∀ E, U E → Up Z' 0 E
  have hf : {V : C → Prop | ∃ Z, FCh P Y Z ∧ V = Up Z 0}.Finite := hfin.subset fun V ⟨Z, hZ, hV⟩ => ⟨Z, hZ.mono fun _ h => h.1, hV⟩
  have hne : {V : C → Prop | ∃ Z, FCh P Y Z ∧ V = Up Z 0}.Nonempty := ⟨_, Y, .base ⟨⟨fun E h => Up.mono (by norm_num) h, fun _ h => h⟩, hU0⟩, rfl⟩
  obtain ⟨V, hV⟩ := hf.exists_minimal hne
  obtain ⟨Z, hZ, rfl⟩ := hV.prop
  refine ⟨Z, hZ, fun E => ⟨hZ.last.2 E, fun hE => ?_⟩⟩
  by_contra hUE
  have hR := hZ.rch hY
  have hG := h2 Z hR
  have hr := Good.rigid hF hG
  have h10 : ∀ E, Up Z 1 E → U E := fun E h => by
    refine hU1 E ?_
    have h1 : Up Z 0 (E⟦(-1:ℤ)⟧) := (up_shift (-1) (by norm_num)).2 h
    exact (up_shift (-1) (by norm_num)).1 (hZ.last.1.2 _ h1)
  obtain ⟨⟨k, hk⟩, h4⟩ := m3 Z U hG.1 hU h10 hZ.last.2 ⟨E, hE, hUE⟩
  obtain ⟨Z', hZ'⟩ := (m2f Z k hG.1 (hr k)).1 fun j hj => Good.le_one hF hG hj
  have h5 := ((m2f Z k hG.1 (hr k)).2 Z' hZ').2.1
  have h6 := (h4 k hk).2 (hr k) Z' hZ'
  have hP : P Z' := ⟨⟨fun E h => h6 E (hU1 E h), fun E h => hZ.last.1.2 E ((h5 E).1 h).1⟩, h6⟩
  have h7 := hV.le_of_le ⟨Z', .step k hZ hZ' hP, rfl⟩ (fun E h => ((h5 E).1 h).1)
  exact hG.1.nz k ((IsZero.iff_id_eq_zero _).2 (((h5 (Z k)).1 (h7 (Z k) (up_gen Z k))).2 (𝟙 _)))

end Cat

theorem unitProof_INTERVAL : UNIT_INTERVAL.{v, u} := by
  intro C _ _ _ _ _ _ _ _ _ B _ _ S hF hK h2 h3 hT
  have hb : G4 S := fun Y hY => ⟨fin_up hF hK h2 h3 hT hY, reach_cl hF h2 hY (fin_up hF hK h2 h3 hT hY)⟩
  refine ⟨hb, fun Y hY => ⟨?_, ?_, fun X hX hI => ?_⟩⟩
  · refine (hb Y hY).1.subset fun U ⟨h1, h4, h5⟩ => ?_
    obtain ⟨Z, hZ, h6⟩ := (hb Y hY).2 U h1 h4 h5
    exact ⟨Z, hZ.mono fun _ h => h.1, funext fun E => propext (h6 E)⟩
  · obtain ⟨b₀⟩ := hK
    obtain ⟨b, hb⟩ := m1d b₀ Y (h2 Y hY).1
    exact fin_cls hF h2 h3 hT hY b hb
  · obtain ⟨Z, hZ, h6⟩ := (hb Y hY).2 (Up X 0) (isExtCl_up X 0) hI.1 hI.2
    have hZ' : FCh (Itv Y) Y Z := hZ.mono fun _ h => h.1
    exact ⟨Z, hZ', m1e X Z hX (h2 Z (hZ'.rch hY)).1 h6⟩

end INTERVAL
