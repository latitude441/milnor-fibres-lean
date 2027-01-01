/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TriZeroRight
public import Library.MilnorTools.OrientBelongs

@[expose] public section

/-!
# Each heart between two shifts is reached by tilts

HAND PROOF. A heart is given here by its aisle. The one-step statement (`G4`) is a hypothesis: from a collection that can be reached, each heart between it and
its first shift is reached by a finite chain of tilts, and there are finitely many such hearts. (1) `g5a_nat`: a heart between a collection and its shift by `m`
is reached by a chain, by induction on `m`. The extension closure of the heart and of the shifted collection is one step away and is reached by `G4`; the rest
has length `m - 1`. (2) `back`, `down`: the shifts `S[-n]` of the first collection, with a relabelling, can be reached. The chain from `S` to `S[1]` is undone
by backward tilts, which exist because the collections are rigid. (3) `g5b`: for a stability condition the simple objects lie between two shifts of its heart,
so by (2) there is a collection that can be reached and that has the heart between it and one of its shifts. Then (1) reaches the heart. (4) `fin`: the number
of the hearts between a collection and its shift by `m` is finite, by induction on `m` with `G4`. (5) `dq_shift_linear`: the shift of the category `D` is a
linear functor. (6) `unitProof_G5_DQ` applies (1) to (4) to `D`; the rigidity comes from the dimension of `Hom(Y_k, Y_k[1])`, which is `0`.

FIDELITY. Support file. It states no printed result of the paper. The results are conditional: the one-step statement and the statements on the Hom spaces are
hypotheses of the last theorem.
-/

namespace HEARTS

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD VIII10C.CatStab

universe v u w

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w}

/-- a chain of forward tilts `Y = Z₀ → Z₁ → ... → Z` in which each member (also the first and the last one) has the property `P` (the same text as `INTERVAL.FCh`) -/
inductive FCh (P : (B → C) → Prop) (Y : B → C) : (B → C) → Prop
  | base : P Y → FCh P Y Y
  | step {Z Z' : B → C} (k : B) : FCh P Y Z → Fwd Z k Z' → P Z' → FCh P Y Z'

def G4 (S : B → C) : Prop := ∀ Y, Rch S Y →
  {U : C → Prop | ∃ Z, FCh (Itv Y) Y Z ∧ U = Up Z 0}.Finite ∧
  ∀ U : C → Prop, IsExtCl U → (∀ E, Up Y 1 E → U E) → (∀ E, U E → Up Y 0 E) →
    ∃ Z, FCh (fun Z' => Itv Y Z' ∧ ∀ E, U E → Up Z' 0 E) Y Z ∧ ∀ E, U E ↔ Up Z 0 E

/-- **G5 (a)**: `Rch S Y`, `m ≥ 0`, `U` an extension class with `U[1] ⊆ U` and `Up Y m ⊆ U ⊆ Up Y 0`. Then `U = Up Z 0` for the end `Z` of a chain of forward tilts from `Y`, and each member `Z'` of the chain has `U ⊆ Up Z' 0`. -/
def G5a (S : B → C) : Prop := ∀ Y, Rch S Y → ∀ m : ℤ, 0 ≤ m → ∀ U : C → Prop, IsExtCl U → (∀ E, U E → U (E⟦(1:ℤ)⟧)) → (∀ E, Up Y m E → U E) → (∀ E, U E → Up Y 0 E) →
  ∃ Z, FCh (fun Z' => ∀ E, U E → Up Z' 0 E) Y Z ∧ ∀ E, U E ↔ Up Z 0 E

/-- **G5 (b)**: for each stability condition `σ` there is a reachable `Y` with `U_σ = Up Y 0`. -/
def G5b (S : B → C) : Prop := ∀ σ : Cond C, ∃ Y, Rch S Y ∧ ∀ E, Uc σ E ↔ Up Y 0 E

/-- **G5 (c)**: for each `N` the classes `Up Y 0` with `Rch S Y` and `Up S N ⊆ Up Y 0 ⊆ Up S (-N)` are finitely many. -/
def G5c (S : B → C) : Prop := ∀ N : ℤ, {U : C → Prop | ∃ Y, Rch S Y ∧ U = Up Y 0 ∧ (∀ E, Up S N E → Up Y 0 E) ∧ ∀ E, Up Y 0 E → Up S (-N) E}.Finite

/-- The part of G2 (a) (with the finite dimensions of K3 (b)) that G5 needs: a reachable collection is simple-minded and has no loops. -/
def Rigid (S : B → C) : Prop := ∀ Y, Rch S Y → SMC Y ∧ ∀ k, ∀ f : Y k ⟶ (Y k)⟦(1:ℤ)⟧, f = 0

end Gen

/-- The node **G5** for a category `C`: from the finite interval (G4) and the rigidity of the reachable collections. `M1 (e)`, `M2`, `M4`, `S2` are theorems of `OB.SMC`. -/
def UNIT_G5 : Prop := ∀ (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] [Linear ℂ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] (B : Type w) [Finite B] (S : B → C),
  Rigid S → G4 S → G5a S ∧ G5b S ∧ G5c S

/-- The node **G5 for `DQ B`**. Hypotheses: `S` simple objects, `Good` on the reachable collections (G2 (a)), finite-dimensional Hom spaces (K3 (b)), G4. -/
def UNIT_G5_DQ : Prop := ∀ (B : Type) [Quiver.{0} B] [Fintype B] [∀ i j : B, Fintype (i ⟶ j)] (S : B → VIII10C.DG.DQ B), (∀ i, VIII10C.DG.IsSimpleAt i (S i)) →
  (∀ E F : VIII10C.DG.DQ B, Module.Finite ℂ (E ⟶ F)) → (∀ Y, Rch S Y → Good Y) → G4 S → G5a S ∧ G5b S ∧ G5c S

end HEARTS

namespace HEARTS

set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD VIII10C.CatStab

universe v u w

section Pf

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type w}

theorem Fwd.isoY {X Y Y' : B → C} {k : B} (h : Fwd X k Y) (e : ∀ i, Nonempty (Y' i ≅ Y i)) : Fwd X k Y' := by
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨a⟩ := e k; obtain ⟨b⟩ := h.1; exact ⟨a ≪≫ b⟩
  · obtain ⟨u⟩ := e j
    rcases h.2 j hj with ⟨h1, ⟨b⟩⟩ | ⟨h1, a, b, c, hc, H⟩
    · exact .inl ⟨h1, ⟨u ≪≫ b⟩⟩
    · refine .inr ⟨h1, _, _, _, ?_, tri_isoT H (Iso.refl _) u (Iso.refl _)⟩
      simpa using hc

theorem Bwd.isoY {X Y Y' : B → C} {k : B} (h : Bwd X k Y) (e : ∀ i, Nonempty (Y' i ≅ Y i)) : Bwd X k Y' := by
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨a⟩ := e k; obtain ⟨b⟩ := h.1; exact ⟨a ≪≫ b⟩
  · obtain ⟨u⟩ := e j
    rcases h.2 j hj with ⟨h1, ⟨b⟩⟩ | ⟨h1, a, b, c, hc, H⟩
    · exact .inl ⟨h1, ⟨u ≪≫ b⟩⟩
    · refine .inr ⟨h1, _, _, _, ?_, tri_isoT H (Iso.refl _) u (Iso.refl _)⟩
      simpa using hc

/-- a collection isomorphic to a reachable one is reachable -/
theorem Rch.iso {S X X' : B → C} (h : Rch S X) (e : ∀ i, Nonempty (X' i ≅ X i)) : Rch S X' := by
  cases h with
  | base h => exact .base fun i => by obtain ⟨a⟩ := e i; obtain ⟨b⟩ := h i; exact ⟨a ≪≫ b⟩
  | fwd h1 h2 => exact .fwd h1 (Fwd.isoY h2 e)
  | bwd h1 h2 => exact .bwd h1 (Bwd.isoY h2 e)

theorem Bwd.relabel {X Y : B → C} (ρ : B ≃ B) {k : B} (h : Bwd X (ρ k) Y) : Bwd (fun i => X (ρ i)) k (fun i => Y (ρ i)) :=
  ⟨h.1, fun j hj => h.2 (ρ j) (ρ.injective.ne hj)⟩

theorem Bwd.shift [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] {X Y : B → C} {k : B} (h : Bwd X k Y) (n : ℤ) : Bwd (fun i => (X i)⟦n⟧) k (fun i => (Y i)⟦n⟧) := by
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨e⟩ := h.1
    exact ⟨shi n e ≪≫ shiftComm (X k) (-1) n⟩
  · rcases h.2 j hj with ⟨h1, ⟨e⟩⟩ | ⟨h1, a, b, c, hc, H⟩
    · exact .inl ⟨HZ.isoR ((hz_shift n).2 h1) (shiftComm (X j) 1 n).symm, ⟨shi n e⟩⟩
    · refine .inr ⟨?_, _, _, _, ?_, Triangle.shift_distinguished _ H n⟩
      · rw [finrank_iso (Iso.refl _) (shiftComm (X j) 1 n).symm, finrank_shift]; exact h1
      · intro h0
        apply hc
        dsimp at h0
        rw [smul_eq_zero_iff_eq] at h0
        have h2 : c⟦n⟧' = 0 := by
          rw [← cancel_mono ((shiftFunctorComm C 1 n).hom.app (X j)), h0, zero_comp]
        exact (shiftFunctor C n).map_eq_zero_iff.1 h2

theorem FCh.rch {S Y Z : B → C} {P : (B → C) → Prop} (h : FCh P Y Z) (hY : Rch S Y) : Rch S Z := by
  induction h with
  | base => exact hY
  | step k _ h1 _ ih => exact .fwd ih h1

theorem FCh.mono {Y Z : B → C} {P Q : (B → C) → Prop} (hPQ : ∀ Z, P Z → Q Z) (h : FCh P Y Z) : FCh Q Y Z := by
  induction h with
  | base h => exact .base (hPQ _ h)
  | step k _ h1 h2 ih => exact .step k ih h1 (hPQ _ h2)

theorem FCh.trans {X Y Z : B → C} {P : (B → C) → Prop} (h1 : FCh P X Y) (h2 : FCh P Y Z) : FCh P X Z := by
  induction h2 with
  | base => exact h1
  | step k _ a b ih => exact .step k ih a b

theorem up_mono {X : B → C} {a b : ℤ} (h : a ≤ b) {E : C} (hE : Up X b E) : Up X a E := Wn.mono (Set.Ici_subset_Ici.2 h) (up_iff.1 hE)

/-- `U ⊇ (Up Y 0)[m]` in place of `U ⊇ Up Y m` -/
theorem up_le_iff {Y : B → C} {U : C → Prop} (hU : IsExtCl U) (m : ℤ) : (∀ E, Up Y m E → U E) ↔ ∀ E, Up Y 0 E → U (E⟦m⟧) :=
  ⟨fun h _ hE => h _ ((up_shift m (zero_add m)).2 hE),
    fun h E hE => hU.iso (shiftNegShift E m).symm (h _ ((up_shift (-m) (by ring)).2 hE))⟩

/-- the class of the shifted and relabelled collection -/
theorem up_shifted (X : B → C) (ρ : B ≃ B) (a m : ℤ) (E : C) : Up (fun i => (X (ρ i))⟦a⟧) m E ↔ Up X (m + a) E := by
  constructor
  · refine ExtCl.bind ?_
    rintro F ⟨i, n, hn, ⟨e⟩⟩
    exact .base ⟨ρ i, a + n, by linarith, ⟨e ≪≫ shc _ rfl⟩⟩
  · refine ExtCl.bind ?_
    rintro F ⟨i, n, hn, ⟨e⟩⟩
    refine .base ⟨ρ.symm i, n - a, by linarith, ⟨e ≪≫ ?_⟩⟩
    exact (shc (X i) (by ring)).symm ≪≫ shi (n - a) (shi a (eqToIso (by simp)))

theorem smc_shift1 [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] {X : B → C} (hX : SMC X) : SMC (fun i => (X i)⟦(1:ℤ)⟧) where
  neg i j m hm := (hX.hzgen i j (show 1 + m < 1 by omega)).isoR (shc _ rfl)
  orth i j hij := hX.hzne hij 1
  one i := (finrank_shift _ _ _).trans (hX.one i)
  gen E := by
    obtain ⟨m, hm⟩ := hX.gen E
    exact ⟨m - 1, (up_shifted X (Equiv.refl B) 1 (m - 1) E).2 (by rwa [sub_add_cancel])⟩

variable [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] {S : B → C}

theorem g5a_nat (h4 : G4 S) (m : ℕ) : ∀ Y, Rch S Y → ∀ U : C → Prop, IsExtCl U → (∀ E, U E → U (E⟦(1:ℤ)⟧)) → (∀ E, Up Y m E → U E) → (∀ E, U E → Up Y 0 E) →
    ∃ Z, FCh (fun Z' => ∀ E, U E → Up Z' 0 E) Y Z ∧ ∀ E, U E ↔ Up Z 0 E := by
  induction m with
  | zero => exact fun Y _ U _ _ h1 h2 => ⟨Y, .base h2, fun E => ⟨h2 E, fun h => h1 E (by simpa using h)⟩⟩
  | succ m ih =>
    intro Y hY U hU hs h1 h2
    obtain ⟨k1, k2, k3, k4, k5⟩ := m4 (B := B) Y ((m + 1 : ℕ) : ℤ) U (by push_cast; omega) hU hs h1 h2
    obtain ⟨Z₁, c1, hZ⟩ := (h4 Y hY).2 _ k1 k2 k3
    obtain ⟨Z, c2, hZ2⟩ := ih Z₁ (c1.rch hY) U hU hs
      ((up_le_iff hU m).2 fun E hE => by simpa using k5 E ((hZ E).2 hE)) fun E hE => (hZ E).1 (k4 E hE)
    exact ⟨Z, (c1.mono fun _ h E hE => h.2 E (k4 E hE)).trans c2, hZ2⟩

theorem g5a (h4 : G4 S) : G5a S := by
  intro Y hY m hm
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  exact g5a_nat h4 n Y hY

theorem back {P : (B → C) → Prop} {Y Z : B → C} (hr : Rigid S) (hY : Rch S Y) (c : FCh P Y Z) (n : ℤ) (ρ : B ≃ B) (h : Rch S fun i => (Z (ρ i))⟦n⟧) :
    Rch S fun i => (Y (ρ i))⟦n⟧ := by
  induction c with
  | base => exact h
  | @step Z Z' k c h1 _ ih =>
    refine ih ?_
    obtain ⟨k, rfl⟩ := ρ.surjective k
    obtain ⟨hZ, hk⟩ := hr Z (c.rch hY)
    exact .bwd h (Bwd.shift (Bwd.relabel ρ ((m2f Z _ hZ (hk _)).2 _ h1).2.2) n)

theorem down (hr : Rigid S) (h4 : G4 S) (n : ℕ) : ∃ ρ : B ≃ B, Rch S fun i => (S (ρ i))⟦(-(n:ℤ))⟧ := by
  have hS : Rch S S := .base fun i => ⟨Iso.refl _⟩
  induction n with
  | zero => exact ⟨Equiv.refl B, .base fun i => ⟨eqToIso (by simp) ≪≫ sh0 (S i)⟩⟩
  | succ n ih =>
    obtain ⟨ρ, hρ⟩ := ih
    obtain ⟨Z, c, hZ⟩ := (h4 S hS).2 (Up S 1) (isExtCl_up S 1) (fun _ h => h) fun E h => up_mono (by norm_num) h
    obtain ⟨π, hπ⟩ := m1e Z _ (hr Z (c.rch hS)).1 (smc_shift1 (hr S hS).1) fun E =>
      ((hZ E).symm.trans (by simpa using (up_shifted S (Equiv.refl B) 1 0 E).symm))
    refine ⟨ρ.trans π.symm, back hr hS c _ (ρ.trans π.symm) (Rch.iso hρ fun i => ?_)⟩
    obtain ⟨e⟩ := hπ ((ρ.trans π.symm) i)
    exact ⟨shi _ e ≪≫ shc _ (by push_cast; ring) ≪≫ shi _ (eqToIso (by simp))⟩

/-- the class of the lowest shift -/
theorem low (hr : Rigid S) (h4 : G4 S) (N : ℤ) : ∃ Y, Rch S Y ∧ (∀ E, Up S (-N) E → Up Y 0 E) ∧ ∀ E, Up Y (2 * N.natAbs : ℕ) E → Up S N E := by
  obtain ⟨ρ, h⟩ := down hr h4 N.natAbs
  refine ⟨_, h, fun E hE => (up_shifted S ρ _ _ E).2 (up_mono (by omega) hE), fun E hE => up_mono (by omega) ((up_shifted S ρ _ _ E).1 hE)⟩

theorem g5b [Finite B] (hr : Rigid S) (h4 : G4 S) : G5b S := by
  intro σ
  obtain ⟨h1, h2, h3, -⟩ := s2 (B := B) σ
  obtain ⟨N, a, b⟩ := h3 S (hr S (.base fun i => ⟨Iso.refl _⟩)).1
  obtain ⟨Y, hY, c, d⟩ := low hr h4 N
  obtain ⟨Z, e, f⟩ := g5a_nat h4 _ Y hY (Uc σ) h1 h2 (fun E hE => a E (d E hE)) fun E hE => c E (b E hE)
  exact ⟨Z, e.rch hY, f⟩

theorem fin (h4 : G4 S) (m : ℕ) : ∀ Y, Rch S Y →
    {U : C → Prop | IsExtCl U ∧ (∀ E, U E → U (E⟦(1:ℤ)⟧)) ∧ (∀ E, Up Y 0 E → U (E⟦(m:ℤ)⟧)) ∧ ∀ E, U E → Up Y 0 E}.Finite := by
  induction m with
  | zero =>
    refine fun Y _ => (Set.finite_singleton (Up Y 0)).subset ?_
    rintro U ⟨h1, -, h2, h3⟩
    exact funext fun E => propext ⟨h3 E, fun h => h1.iso (sh0 E).symm (h2 E h)⟩
  | succ m ih =>
    intro Y hY
    refine ((h4 Y hY).1.biUnion (t := fun V => {U | IsExtCl U ∧ (∀ E, U E → U (E⟦(1:ℤ)⟧)) ∧ (∀ E, V E → U (E⟦(m:ℤ)⟧)) ∧ ∀ E, U E → V E}) ?_).subset ?_
    · rintro V ⟨Z, c, rfl⟩
      exact ih Z (c.rch hY)
    · rintro U ⟨hU, hs, h1, h2⟩
      obtain ⟨k1, k2, k3, k4, k5⟩ := m4 (B := B) Y ((m + 1 : ℕ) : ℤ) U (by push_cast; omega) hU hs ((up_le_iff hU _).2 h1) h2
      obtain ⟨Z, c, hZ⟩ := (h4 Y hY).2 _ k1 k2 k3
      exact Set.mem_biUnion (x := Up Z 0) ⟨Z, c.mono fun _ h => h.1, rfl⟩ ⟨hU, hs, fun E hE => by simpa using k5 E ((hZ E).2 hE), fun E hE => (hZ E).1 (k4 E hE)⟩

theorem g5c (hr : Rigid S) (h4 : G4 S) : G5c S := by
  intro N
  obtain ⟨Y, hY, c, d⟩ := low hr h4 N
  refine (fin h4 (2 * N.natAbs) Y hY).subset ?_
  rintro U ⟨X, hX, rfl, h1, h2⟩
  refine ⟨isExtCl_up X 0, fun E hE => up_mono (by norm_num) ((up_shift 1 (zero_add 1)).2 hE), (up_le_iff (isExtCl_up X 0) _).1 fun E hE => h1 E (d E hE), fun E hE => c E (h2 E hE)⟩

end Pf

theorem dq_shift_linear (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (n : ℤ) : (shiftFunctor (VIII10C.DG.DQ Q) n).Linear ℂ := by
  let P := (VIII10C.DG.FinCoh (VIII10C.DG.gam Q) ⊓ VIII10C.DG.KProj (VIII10C.DG.gam Q))
  refine ⟨fun {X Y} f r => P.ι.map_injective ?_⟩
  have k : ∀ g : X ⟶ Y, P.ι.map (g⟦n⟧') = (P.ι.commShiftIso n).hom.app X ≫ (P.ι.map g)⟦n⟧' ≫ (P.ι.commShiftIso n).inv.app Y := fun g => by
    rw [← Functor.commShiftIso_hom_naturality_assoc]; simp
  rw [k, P.ι.map_smul, P.ι.map_smul, k, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

theorem unitProof_G5 : UNIT_G5.{v, u, w} := by
  intro C _ _ _ _ _ _ _ _ _ B _ S hr h4
  exact ⟨g5a h4, g5b hr h4, g5c hr h4⟩

theorem unitProof_G5_DQ : UNIT_G5_DQ := by
  intro B _ _ _ S _ hf hg h4
  have := dq_shift_linear B
  refine unitProof_G5 _ B S (fun Y hY => ⟨(hg Y hY).1, fun k => ?_⟩) h4
  have h1 := (hg Y hY).2.1 k 1
  rw [ite_eq_right (by norm_num)] at h1
  have := hf (Y k) ((Y k)⟦(1:ℤ)⟧)
  have := Module.finrank_zero_iff.1 h1
  exact fun f => Subsingleton.elim _ _

end HEARTS
