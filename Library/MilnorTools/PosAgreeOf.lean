/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.VertData

@[expose] public section

/-!
# Confluence of forward tilts with coordinate changes

A seed is a collection with a chart of the exchange graph whose exchange matrix is the matrix of the collection. A chain is positive if the coordinate at each mutation has classes `≥ 0`.

HAND PROOF.
1. `signRule`, `posLin`. The piecewise linear mutation at `k` is linear where the coordinate `k` is `≥ 0`. By induction, along a positive chain the coordinate change on the vectors `≥ 0` is the linear map of the matrix of the classes.
2. `seed_mut`, `seed_perm`, `pos_seed`. A mutation, a change of the labels and a positive chain carry seeds to seeds.
3. `posFin_of`. The coordinate change determines the pair (matrix, classes), by its values at the unit vectors. The atlas has a finite number of coordinate changes, so there is a finite number of pairs.
4. `posAgree_of`. Two positive chains with the same classes and the same matrix agree on the vectors `≥ 0`, by step 1. By a property of the atlas, two charts that agree there and have the same matrix agree everywhere.
5. `nf_ex`, `newman`. In a bounded set there is no infinite chain of forward tilts, so each chain has a maximal continuation. By the local confluence and a well-founded induction (Newman's lemma), the ends of two maximal chains are equal up to an isomorphism, with the same coordinate change.
6. `pth_nf`, `pth_unique`. A tilt back is the inverse mutation, so a path does not change the coordinate change to the end. Thus two paths to isomorphic collections have the same coordinate change.
7. `confluence`. Define the chart of a collection along any path to it. By step 6 it exists and does not depend on the path. By step 2 it is a seed.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace TROPCONF

open CLCHART (TropAtlas mutM mutT Reach)

universe u

section Seeds

variable {B : Type} [DecidableEq B]

/-- `(v, q)` is a labelled seed of the exchange graph `A`: `q` is the chart of `A.X` at a vertex `s` and `v` is the matrix there, with a numbering `o : B ≃ I(s)` (last sentence of G6: "each `q_Y` is a chart") -/
def IsSeed (A : TropAtlas) (v : Matrix B B ℝ) (q : A.X → B → ℝ) : Prop :=
  ∃ (s : A.V) (o : B ≃ A.I s), (∀ x i, q x i = x.1 s (o i)) ∧ ∀ i j, v i j = A.v s (o i) (o j)

/-- **G3 (b), the signs**: the piecewise linear mutation is the formula of the forward tilt where `w k ≥ 0`, and that of the backward tilt where `w k ≤ 0` -/
def SignRule (B : Type) [DecidableEq B] : Prop :=
  ∀ (v : Matrix B B ℝ) (k : B) (w : B → ℝ),
    (0 ≤ w k → mutT v k w = fun j => if j = k then -w k else w j + max 0 (v k j) * w k) ∧
    (w k ≤ 0 → mutT v k w = fun j => if j = k then -w k else w j + max 0 (-v k j) * w k)

/-- the classes after a forward tilt at `k`: `[Y'_k] = -[Y_k]`, `[Y'_j] = [Y_j] + max(0, v_kj) [Y_k]`; the row `g i` is the class of `Y_i` in the basis of the first collection -/
def tiltC (v : Matrix B B ℝ) (k : B) (g : Matrix B B ℝ) : Matrix B B ℝ := fun i j => if i = k then -g k j else g i j + max 0 (v k i) * g k j

/-- a chain of forward tilts in which each tilted simple is POSITIVE (its class has coefficients `≥ 0` in the basis of the first collection; M5 (c)): the matrix `v`, the coordinate change `φ` and the classes `g` at the end -/
inductive PosCh (v₀ : Matrix B B ℝ) : Matrix B B ℝ → ((B → ℝ) → (B → ℝ)) → Matrix B B ℝ → Prop
  | base : PosCh v₀ v₀ id 1
  | step {v φ g} (k : B) : PosCh v₀ v φ g → (∀ j, 0 ≤ g k j) → PosCh v₀ (mutM v k) (mutT v k ∘ φ) (tiltC v k g)

variable [Fintype B]

/-- **G3 (c)**: along a positive chain the coordinate change is LINEAR on the vectors `x ≥ 0`, with the matrix of the classes -/
def PosLin (B : Type) [DecidableEq B] [Fintype B] : Prop :=
  ∀ (v₀ v : Matrix B B ℝ) (φ : (B → ℝ) → (B → ℝ)) (g : Matrix B B ℝ), PosCh v₀ v φ g → Reach v₀ v φ ∧ ∀ x : B → ℝ, (∀ i, 0 ≤ x i) → ∀ i, φ x i = ∑ j, g i j * x j

/-- **G4 (a), numerical part**: from a seed of `A` the positive chains give finitely many pairs (matrix, classes) -/
def PosFin (B : Type) [DecidableEq B] [Fintype B] (A : TropAtlas) : Prop :=
  ∀ (v₀ : Matrix B B ℝ) (q : A.X → B → ℝ), IsSeed A v₀ q → {p : Matrix B B ℝ × Matrix B B ℝ | ∃ φ, PosCh v₀ p.1 φ p.2}.Finite

/-- **G6, step 4**: two positive chains from one seed of `A`. If at the ends the classes and the matrices agree by a bijection `π`, then the coordinate changes agree by `π` on ALL vectors -/
def PosAgree (B : Type) [DecidableEq B] [Fintype B] (A : TropAtlas) : Prop :=
  ∀ (v₀ : Matrix B B ℝ) (q : A.X → B → ℝ), IsSeed A v₀ q → ∀ (v₁ v₂ : Matrix B B ℝ) (φ₁ φ₂ : (B → ℝ) → (B → ℝ)) (g₁ g₂ : Matrix B B ℝ),
    PosCh v₀ v₁ φ₁ g₁ → PosCh v₀ v₂ φ₂ g₂ → ∀ π : B ≃ B, (∀ i j, g₁ i j = g₂ (π i) j) → (∀ i j, v₁ i j = v₂ (π i) (π j)) → ∀ w i, φ₁ w i = φ₂ w (π i)

end Seeds

section Abs

variable {B : Type} [DecidableEq B]

/-- An abstract system of forward tilts. `N`: the collections; `v a`: the matrix of `a`; `fw a k b`: `b` is a forward tilt of `a` at `k`; `iso a π b`: `a_i ≅ b_(π i)` for all `i`. -/
structure Tilts (B : Type) [DecidableEq B] (N : Type u) where
  v : N → Matrix B B ℝ
  fw : N → B → N → Prop
  iso : N → (B ≃ B) → N → Prop
  refl : ∀ a, iso a (Equiv.refl B) a
  symm : ∀ {a π b}, iso a π b → iso b π.symm a
  trans : ∀ {a π b ρ c}, iso a π b → iso b ρ c → iso a (π.trans ρ) c
  /-- the members of one collection are not isomorphic to each other -/
  rigid : ∀ {a π}, iso a π a → π = Equiv.refl B
  v_iso : ∀ {a π b}, iso a π b → ∀ i j, v a i j = v b (π i) (π j)
  v_fw : ∀ {a k b}, fw a k b → v b = mutM (v a) k
  /-- a tilt can be copied along an isomorphism -/
  copy : ∀ {a π b k c}, iso a π b → fw a k c → ∃ d, fw b (π k) d ∧ iso c π d

variable {N : Type u} (𝒯 : Tilts B N)

/-- a chain of forward tilts inside the set `P`, with its coordinate change -/
inductive Tilts.Ch (P : Set N) (a : N) : N → ((B → ℝ) → (B → ℝ)) → Prop
  | refl : a ∈ P → Tilts.Ch P a a id
  | step {b c φ k} : Tilts.Ch P a b φ → 𝒯.fw b k c → c ∈ P → Tilts.Ch P a c (mutT (𝒯.v b) k ∘ φ)

/-- reachable from `S` by forward tilts, backward tilts and isomorphisms -/
inductive Tilts.Zig (S : N) : N → Prop
  | base : Tilts.Zig S S
  | fwd {a k b} : Tilts.Zig S a → 𝒯.fw a k b → Tilts.Zig S b
  | bwd {a k b} : Tilts.Zig S a → 𝒯.fw b k a → Tilts.Zig S b
  | iso {a π b} : Tilts.Zig S a → 𝒯.iso a π b → Tilts.Zig S b

/-- what G5 and G4 (b) give: `P n` is an increasing family of sets that covers all reachable collections, closed under isomorphism; in `P n` there is no infinite chain of forward tilts;
and two tilts `b`, `c` of one `a` in `P n` have chains in `P n` to isomorphic ends, with coordinate changes that agree -/
structure Tilts.Bounded (S : N) (P : ℕ → Set N) : Prop where
  mono : Monotone P
  cover : ∀ a, 𝒯.Zig S a → ∃ n, a ∈ P n
  iso_mem : ∀ {n a π b}, 𝒯.iso a π b → a ∈ P n → b ∈ P n
  wf : ∀ n, WellFounded fun b a : N => a ∈ P n ∧ b ∈ P n ∧ ∃ k, 𝒯.fw a k b
  loc : ∀ {n a k b l c}, a ∈ P n → b ∈ P n → c ∈ P n → 𝒯.fw a k b → 𝒯.fw a l c →
    ∃ z₁ z₂ φ₁ φ₂ π, 𝒯.Ch (P n) b z₁ φ₁ ∧ 𝒯.Ch (P n) c z₂ φ₂ ∧ 𝒯.iso z₁ π z₂ ∧ ∀ w i, φ₁ (mutT (𝒯.v a) k w) i = φ₂ (mutT (𝒯.v a) l w) (π i)

/-- the rules (a), (b), (c) of G6 for a family `q` on the reachable collections, with the chart `q₀` at `S` -/
def Tilts.IsQ (S : N) {X : Type} (q₀ : X → B → ℝ) (q : {a // 𝒯.Zig S a} → X → B → ℝ) : Prop :=
  q ⟨S, .base⟩ = q₀ ∧ (∀ a b k, 𝒯.fw a.1 k b.1 → ∀ x, q b x = mutT (𝒯.v a.1) k (q a x)) ∧ ∀ a b π, 𝒯.iso a.1 π b.1 → ∀ x i, q a x i = q b x (π i)

/-- **G6, abstract form (steps 1, 2, 5)**: in a bounded, locally confluent system of tilts there is exactly one family `q` with the rules (a), (b), (c); if the start is a seed of `A`, each `q_Y` is a seed of `A` with the matrix `v Y` -/
def Confluence (B : Type) [DecidableEq B] : Prop :=
  ∀ (N : Type u) (𝒯 : Tilts B N) (S : N) (P : ℕ → Set N), 𝒯.Bounded S P → ∀ (A : TropAtlas) (q₀ : A.X → B → ℝ), IsSeed A (𝒯.v S) q₀ →
    (∃! q, 𝒯.IsQ S q₀ q) ∧ ∀ q, 𝒯.IsQ S q₀ q → ∀ a, IsSeed A (𝒯.v a.1) (q a)

end Abs

end TROPCONF

section

namespace TROPCONF

open CLCHART (TropAtlas mutM mutT Reach mutT_mutT mutM_mutM mutT_congr mutM_congr)

open TROPICAL (mutT_inj)

section A

variable {B : Type} [DecidableEq B]

theorem seed_mut {A : TropAtlas} {v : Matrix B B ℝ} {q : A.X → B → ℝ} (h : IsSeed A v q) (k : B) : IsSeed A (mutM v k) (fun x => mutT v k (q x)) := by
  obtain ⟨s, o, h1, h2⟩ := h
  let _ := A.dec
  refine ⟨A.tgt s (o k), o.trans (A.ρ s (o k)), fun x i => ?_, fun i j => ?_⟩
  · show _ = x.1 _ (A.ρ s (o k) (o i))
    rw [x.2 s (A.tgt s (o k)), A.mut_φ]
    exact (mutT_congr o (fun i j => (h2 i j).symm) k (fun i => (h1 x i).symm) i).symm
  · show _ = A.v _ (A.ρ s (o k) (o i)) (A.ρ s (o k) (o j))
    rw [A.mut_v]; exact (mutM_congr o (fun i j => (h2 i j).symm) k i j).symm

theorem seed_perm {A : TropAtlas} {v : Matrix B B ℝ} {q : A.X → B → ℝ} (h : IsSeed A v q) (π : B ≃ B) : IsSeed A (fun i j => v (π i) (π j)) (fun x i => q x (π i)) := by
  obtain ⟨s, o, h1, h2⟩ := h
  exact ⟨s, π.trans o, fun x i => h1 x (π i), fun i j => h2 (π i) (π j)⟩

theorem signRule : SignRule B := fun v k w => by
  refine ⟨fun h => funext fun j => ?_, fun h => funext fun j => ?_⟩ <;> unfold mutT <;> by_cases hj : j = k
  · simp only [hj, ite_true]
  · simp only [hj, ite_false]
    split_ifs with h1
    · rw [max_eq_right h, max_eq_right h1]
    · rw [max_eq_left (neg_nonpos.2 h), max_eq_left (not_le.1 h1).le]; ring
  · simp only [hj, ite_true]
  · simp only [hj, ite_false]
    split_ifs with h1
    · rw [max_eq_left h, max_eq_left (neg_nonpos.2 h1)]; ring
    · rw [max_eq_right (neg_nonneg.2 h), max_eq_right (neg_nonneg.2 (not_le.1 h1).le)]; ring

theorem posLin [Fintype B] : PosLin B := fun v₀ v φ g h => by
  induction h with
  | base => exact ⟨.base, fun x _ i => by simp [Matrix.one_apply]⟩
  | @step v φ g k _ hk ih =>
    refine ⟨.step k ih.1, fun x hx i => ?_⟩
    have h1 : 0 ≤ φ x k := by rw [ih.2 x hx]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hk j) (hx j)
    show mutT v k (φ x) i = _
    rw [(signRule v k (φ x)).1 h1]
    show (if i = k then -φ x k else φ x i + max 0 (v k i) * φ x k) = ∑ j, (if i = k then -g k j else g i j + max 0 (v k i) * g k j) * x j
    rw [ih.2 x hx k, ih.2 x hx i]
    split_ifs
    · simp only [neg_mul, Finset.sum_neg_distrib]
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring

theorem pos_seed {A : TropAtlas} {v₀ v : Matrix B B ℝ} {q : A.X → B → ℝ} {φ : (B → ℝ) → (B → ℝ)} {g : Matrix B B ℝ} (hq : IsSeed A v₀ q) (h : PosCh v₀ v φ g) : IsSeed A v (fun x => φ (q x)) := by
  induction h with
  | base => exact hq
  | step k _ _ ih => exact seed_mut ih k

/-- the numerical part of G4 (a) from T3 -/
theorem posFin_of [Fintype B] {v₀ : Matrix B B ℝ} (h : TROPICAL.T3 v₀) : {p : Matrix B B ℝ × Matrix B B ℝ | ∃ φ, PosCh v₀ p.1 φ p.2}.Finite := by
  refine (h.2.image fun p => (p.1, fun i j => p.2 (Pi.single j 1) i)).subset ?_
  rintro ⟨v, g⟩ ⟨φ, hφ⟩
  obtain ⟨h1, h2⟩ := posLin _ _ _ _ hφ
  refine ⟨(v, φ), h1, Prod.ext rfl (funext fun i => funext fun j => ?_)⟩
  show φ (Pi.single j 1) i = g i j
  rw [h2 _ (fun l => by by_cases hl : l = j
                        · subst hl; rw [Pi.single_eq_same]; exact zero_le_one
                        · rw [Pi.single_eq_of_ne hl]) i, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one]
  · intro l _ hl; rw [Pi.single_eq_of_ne hl, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- G6, step 4, from T6 -/
theorem posAgree_of [Fintype B] {A : TropAtlas} (h6 : TROPICAL.T6 A) : PosAgree B A := by
  intro v₀ q hq v₁ v₂ φ₁ φ₂ g₁ g₂ h1 h2 π hg hv w i
  obtain ⟨t₁, o₁, a1, b1⟩ := pos_seed hq h1
  obtain ⟨t₂, o₂, a2, b2⟩ := pos_seed hq h2
  obtain ⟨s, o, a, -⟩ := hq
  replace a1 : ∀ x i, φ₁ (q x) i = x.1 t₁ (o₁ i) := a1
  replace a2 : ∀ x i, φ₂ (q x) i = x.1 t₂ (o₂ i) := a2
  obtain ⟨x, hx⟩ := (CLCHART.unitProof_CLSPACE.2.1 A s).surjective fun j => w (o.symm j)
  have hw : q x = w := funext fun i => by rw [a]; exact (congrFun hx (o i)).trans (congrArg w (o.symm_apply_apply i))
  have key := h6 s t₁ t₂ ((o₁.symm.trans π).trans o₂) (fun i j => by
      obtain ⟨i, rfl⟩ := o₁.surjective i
      obtain ⟨j, rfl⟩ := o₁.surjective j
      show _ = A.v t₂ (o₂ (π (o₁.symm (o₁ i)))) (o₂ (π (o₁.symm (o₁ j))))
      rw [o₁.symm_apply_apply, o₁.symm_apply_apply, ← b1, ← b2, hv]) (fun x hx i => by
      obtain ⟨i, rfl⟩ := o₁.surjective i
      show _ = x.1 t₂ (o₂ (π (o₁.symm (o₁ i))))
      have h0 : ∀ i, 0 ≤ q x i := fun i => by rw [a]; exact hx _
      rw [o₁.symm_apply_apply, ← a1, ← a2, (posLin _ _ _ _ h1).2 _ h0, (posLin _ _ _ _ h2).2 _ h0]
      exact Finset.sum_congr rfl fun j _ => by rw [hg]) x (o₁ i)
  have key' : x.1 t₁ (o₁ i) = x.1 t₂ (o₂ (π (o₁.symm (o₁ i)))) := key
  rw [o₁.symm_apply_apply, ← a1, ← a2, hw] at key'
  exact key'

end A

section Bb

variable {B : Type} [DecidableEq B] {N : Type*} {𝒯 : Tilts B N} {P : Set N}

theorem Tilts.Ch.mem_l {a b : N} {φ} (h : 𝒯.Ch P a b φ) : a ∈ P := by
  induction h with
  | refl h => exact h
  | step _ _ _ ih => exact ih

theorem Tilts.Ch.mem_r {a b : N} {φ} (h : 𝒯.Ch P a b φ) : b ∈ P := by
  cases h with
  | refl h => exact h
  | step _ _ h => exact h

theorem Tilts.Ch.inj {a b : N} {φ} (h : 𝒯.Ch P a b φ) : Function.Injective φ := by
  induction h with
  | refl _ => exact Function.injective_id
  | step _ _ _ ih => exact (mutT_inj _ _).comp ih

theorem Tilts.Ch.comp {a b c : N} {φ ψ} (h : 𝒯.Ch P a b φ) (h' : 𝒯.Ch P b c ψ) : 𝒯.Ch P a c (ψ ∘ φ) := by
  induction h' with
  | refl _ => exact h
  | step _ h1 h2 ih => exact .step ih h1 h2

theorem Tilts.Ch.head {a b : N} {φ} (h : 𝒯.Ch P a b φ) : (b = a ∧ φ = id) ∨ ∃ k c ψ, 𝒯.fw a k c ∧ 𝒯.Ch P c b ψ ∧ φ = ψ ∘ mutT (𝒯.v a) k := by
  induction h with
  | refl _ => exact .inl ⟨rfl, rfl⟩
  | @step b c φ k _ h1 h2 ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨l, d, ψ, h3, h4, rfl⟩
    · exact .inr ⟨k, c, id, h1, .refl h2, rfl⟩
    · exact .inr ⟨l, d, _, h3, .step h4 h1 h2, rfl⟩

theorem Tilts.Ch.copy (hP : ∀ {a π b}, 𝒯.iso a π b → a ∈ P → b ∈ P) {a b c : N} {π : B ≃ B} {φ} (hi : 𝒯.iso a π b) (h : 𝒯.Ch P a c φ) :
    ∃ d ψ, 𝒯.Ch P b d ψ ∧ 𝒯.iso c π d ∧ ∀ w w' : B → ℝ, (∀ i, w i = w' (π i)) → ∀ i, φ w i = ψ w' (π i) := by
  induction h with
  | refl h => exact ⟨b, id, .refl (hP hi h), hi, fun _ _ h => h⟩
  | @step c c' φ k _ h1 h2 ih =>
    obtain ⟨d, ψ, a1, a2, a3⟩ := ih
    obtain ⟨d', b1, b2⟩ := 𝒯.copy a2 h1
    exact ⟨d', _, .step a1 b1 (hP b2 h2), b2, fun w w' hw i => (mutT_congr π (fun i j => (𝒯.v_iso a2 i j).symm) k (fun i => (a3 w w' hw i).symm) i).symm⟩

/-- no forward tilt inside `P` -/
def Nf (𝒯 : Tilts B N) (P : Set N) (z : N) : Prop := ∀ k b, b ∈ P → ¬ 𝒯.fw z k b

theorem Nf.iso (hP : ∀ {a π b}, 𝒯.iso a π b → a ∈ P → b ∈ P) {a b : N} {π : B ≃ B} (hi : 𝒯.iso a π b) (h : Nf 𝒯 P a) : Nf 𝒯 P b := fun k c hc hf => by
  obtain ⟨d, h1, h2⟩ := 𝒯.copy (𝒯.symm hi) hf
  exact h _ d (hP h2 hc) h1

variable (hP : ∀ {a π b}, 𝒯.iso a π b → a ∈ P → b ∈ P) (wf : WellFounded fun b a : N => a ∈ P ∧ b ∈ P ∧ ∃ k, 𝒯.fw a k b)

include wf in
theorem nf_ex (a : N) (ha : a ∈ P) : ∃ z φ, 𝒯.Ch P a z φ ∧ Nf 𝒯 P z := by
  induction a using wf.induction with
  | _ a ih =>
    by_cases h : Nf 𝒯 P a
    · exact ⟨a, id, .refl ha, h⟩
    · unfold Nf at h; push Not at h
      obtain ⟨k, b, hb, hf⟩ := h
      obtain ⟨z, φ, h1, h2⟩ := ih b ⟨ha, hb, k, hf⟩ hb
      exact ⟨z, _, (Tilts.Ch.step (.refl ha) hf hb).comp h1, h2⟩

variable (loc : ∀ {a k b l c}, a ∈ P → b ∈ P → c ∈ P → 𝒯.fw a k b → 𝒯.fw a l c →
    ∃ z₁ z₂ φ₁ φ₂ π, 𝒯.Ch P b z₁ φ₁ ∧ 𝒯.Ch P c z₂ φ₂ ∧ 𝒯.iso z₁ π z₂ ∧ ∀ w i, φ₁ (mutT (𝒯.v a) k w) i = φ₂ (mutT (𝒯.v a) l w) (π i))

include hP wf loc in
/-- Newman's lemma with coordinate changes: the end of all maximal chains from `a` is the same up to `iso`, with the same coordinate change -/
theorem newman (a : N) : ∀ {z₁ φ₁ z₂ φ₂}, 𝒯.Ch P a z₁ φ₁ → Nf 𝒯 P z₁ → 𝒯.Ch P a z₂ φ₂ → Nf 𝒯 P z₂ → ∃ π, 𝒯.iso z₁ π z₂ ∧ ∀ w i, φ₁ w i = φ₂ w (π i) := by
  induction a using wf.induction with
  | _ a ih =>
    intro z₁ φ₁ z₂ φ₂ h1 n1 h2 n2
    have ha := h1.mem_l
    rcases h1.head with ⟨rfl, rfl⟩ | ⟨k, b, ψ₁, f1, c1, rfl⟩
    · rcases h2.head with ⟨rfl, rfl⟩ | ⟨l, c, ψ₂, f2, c2, rfl⟩
      · exact ⟨_, 𝒯.refl _, fun _ _ => rfl⟩
      · exact absurd f2 (n1 _ _ c2.mem_l)
    · rcases h2.head with ⟨rfl, rfl⟩ | ⟨l, c, ψ₂, f2, c2, rfl⟩
      · exact absurd f1 (n2 _ _ c1.mem_l)
      · obtain ⟨y₁, y₂, χ₁, χ₂, π, d1, d2, hi, he⟩ := loc ha c1.mem_l c2.mem_l f1 f2
        obtain ⟨n, ν, e1, e2⟩ := nf_ex wf y₁ d1.mem_r
        obtain ⟨n', ν', e3, e4, e5⟩ := e1.copy hP hi
        obtain ⟨ρ₁, i1, j1⟩ := ih b ⟨ha, c1.mem_l, k, f1⟩ c1 n1 (d1.comp e1) e2
        obtain ⟨ρ₂, i2, j2⟩ := ih c ⟨ha, c2.mem_l, l, f2⟩ (d2.comp e3) (e2.iso hP e4) c2 n2
        refine ⟨(ρ₁.trans π).trans ρ₂, 𝒯.trans (𝒯.trans i1 e4) i2, fun w i => ?_⟩
        show ψ₁ (mutT (𝒯.v a) k w) i = ψ₂ (mutT (𝒯.v a) l w) (ρ₂ (π (ρ₁ i)))
        rw [j1, ← j2]
        exact e5 _ _ (he w) _

/-- a path of tilts, back tilts and isomorphisms in `P`, with its coordinate change -/
inductive Pth (𝒯 : Tilts B N) (P : Set N) (S : N) : N → ((B → ℝ) → (B → ℝ)) → Prop
  | base : S ∈ P → Pth 𝒯 P S S id
  | fwd {a k b τ} : Pth 𝒯 P S a τ → 𝒯.fw a k b → b ∈ P → Pth 𝒯 P S b (mutT (𝒯.v a) k ∘ τ)
  | bwd {a k b τ} : Pth 𝒯 P S a τ → 𝒯.fw b k a → b ∈ P → Pth 𝒯 P S b (mutT (𝒯.v a) k ∘ τ)
  | iso {a π b τ} : Pth 𝒯 P S a τ → 𝒯.iso a π b → b ∈ P → Pth 𝒯 P S b (fun w i => τ w (π.symm i))

theorem Pth.mem {S a : N} {τ} (h : Pth 𝒯 P S a τ) : a ∈ P := by
  cases h with
  | base h => exact h
  | fwd _ _ h => exact h
  | bwd _ _ h => exact h
  | iso _ _ h => exact h

theorem v_back {a b : N} {k : B} (h : 𝒯.fw b k a) : 𝒯.v b = mutM (𝒯.v a) k := by rw [𝒯.v_fw h, mutM_mutM]

theorem back {a b : N} {k : B} (h : 𝒯.fw b k a) (w : B → ℝ) : mutT (𝒯.v b) k (mutT (𝒯.v a) k w) = w := by rw [v_back h, mutT_mutT]

theorem back' {a b : N} {k : B} (h : 𝒯.fw b k a) (w : B → ℝ) : mutT (𝒯.v a) k (mutT (𝒯.v b) k w) = w := by rw [𝒯.v_fw h, mutT_mutT]

include hP wf loc in
/-- a path does not change the coordinate change to the end of the maximal chains -/
theorem pth_nf {S a : N} {τ} (h : Pth 𝒯 P S a τ) : ∃ z₁ φ₁ z₂ φ₂ π, 𝒯.Ch P S z₁ φ₁ ∧ Nf 𝒯 P z₁ ∧ 𝒯.Ch P a z₂ φ₂ ∧ Nf 𝒯 P z₂ ∧ 𝒯.iso z₁ π z₂ ∧ ∀ w i, φ₁ w i = φ₂ (τ w) (π i) := by
  induction h with
  | base h =>
    obtain ⟨z, φ, h1, h2⟩ := nf_ex wf S h
    exact ⟨z, φ, z, φ, _, h1, h2, h1, h2, 𝒯.refl z, fun _ _ => rfl⟩
  | @fwd a k b τ hp hf hb ih =>
    obtain ⟨z₁, φ₁, z₂, φ₂, π, h1, n1, h2, n2, hi, he⟩ := ih
    obtain ⟨z₃, φ₃, h3, n3⟩ := nf_ex wf b hb
    obtain ⟨ρ, i1, j1⟩ := newman hP wf loc a h2 n2 ((Tilts.Ch.step (.refl hp.mem) hf hb).comp h3) n3
    exact ⟨z₁, φ₁, z₃, φ₃, _, h1, n1, h3, n3, 𝒯.trans hi i1, fun w i => by rw [he, j1]; rfl⟩
  | @bwd a k b τ hp hf hb ih =>
    obtain ⟨z₁, φ₁, z₂, φ₂, π, h1, n1, h2, n2, hi, he⟩ := ih
    refine ⟨z₁, φ₁, z₂, _, π, h1, n1, (Tilts.Ch.step (.refl hb) hf hp.mem).comp h2, n2, hi, fun w i => ?_⟩
    show _ = φ₂ (mutT (𝒯.v b) k (mutT (𝒯.v a) k (τ w))) (π i)
    rw [back hf, he]
  | @iso a π' b τ hp hj hb ih =>
    obtain ⟨z₁, φ₁, z₂, φ₂, π, h1, n1, h2, n2, hi, he⟩ := ih
    obtain ⟨d, ψ, c1, c2, c3⟩ := h2.copy hP hj
    exact ⟨z₁, φ₁, d, ψ, _, h1, n1, c1, n2.iso hP c2, 𝒯.trans hi c2, fun w i => by
      rw [he]; exact c3 _ _ (fun i => by show _ = τ w (π'.symm (π' i)); rw [π'.symm_apply_apply]) _⟩

theorem iso_eq {a b : N} {π ρ : B ≃ B} (h : 𝒯.iso a π b) (h' : 𝒯.iso a ρ b) : π = ρ := by
  have h1 := 𝒯.rigid (𝒯.trans h (𝒯.symm h'))
  ext i
  have h2 : ρ.symm (π i) = i := Equiv.congr_fun h1 i
  rw [← h2, ρ.apply_symm_apply, h2]

include hP wf loc in
/-- two paths from `S` to isomorphic ends have the same coordinate change -/
theorem pth_unique {S a b : N} {τ τ'} {π : B ≃ B} (h : Pth 𝒯 P S a τ) (h' : Pth 𝒯 P S b τ') (hi : 𝒯.iso a π b) (w : B → ℝ) (i : B) : τ w i = τ' w (π i) := by
  obtain ⟨z₁, φ₁, z₂, φ₂, π₁, a1, a2, a3, a4, a5, a6⟩ := pth_nf hP wf loc h
  obtain ⟨y₁, ψ₁, y₂, ψ₂, π₂, b1, b2, b3, b4, b5, b6⟩ := pth_nf hP wf loc h'
  obtain ⟨d, χ, c1, c2, c3⟩ := a3.copy hP hi
  obtain ⟨ρ, d1, d2⟩ := newman hP wf loc b c1 (a4.iso hP c2) b3 b4
  obtain ⟨σ, e1, e2⟩ := newman hP wf loc S a1 a2 b1 b2
  have h0 : ((π₁.trans π).trans ρ) = σ.trans π₂ := iso_eq (𝒯.trans (𝒯.trans a5 c2) d1) (𝒯.trans e1 b5)
  have h1 : ψ₂ (fun j => τ w (π.symm j)) = ψ₂ (τ' w) := funext fun j => by
    obtain ⟨j, rfl⟩ := (σ.trans π₂).surjective j
    have e3 : ψ₂ (τ' w) ((σ.trans π₂) j) = φ₁ w j := by rw [e2, b6]; rfl
    rw [e3, ← h0, a6, c3 _ (fun j => τ w (π.symm j)) (fun i => by rw [π.symm_apply_apply]), d2]; rfl
  have h2 := congrFun (b3.inj h1) (π i)
  rw [← h2, π.symm_apply_apply]

theorem Pth.mono {P' : Set N} (hh : P ⊆ P') {S a : N} {τ} (h : Pth 𝒯 P S a τ) : Pth 𝒯 P' S a τ := by
  induction h with
  | base h => exact .base (hh h)
  | fwd _ h1 h2 ih => exact .fwd ih h1 (hh h2)
  | bwd _ h1 h2 ih => exact .bwd ih h1 (hh h2)
  | iso _ h1 h2 ih => exact .iso ih h1 (hh h2)

theorem Pth.zig {S a : N} {τ} (h : Pth 𝒯 P S a τ) : 𝒯.Zig S a := by
  induction h with
  | base h => exact .base
  | fwd _ h1 h2 ih => exact .fwd ih h1
  | bwd _ h1 h2 ih => exact .bwd ih h1
  | iso _ h1 h2 ih => exact .iso ih h1

theorem zig_pth {S a : N} (h : 𝒯.Zig S a) : ∃ τ, Pth 𝒯 Set.univ S a τ := by
  induction h with
  | base => exact ⟨_, .base trivial⟩
  | fwd _ h1 ih => exact ⟨_, .fwd ih.choose_spec h1 trivial⟩
  | bwd _ h1 ih => exact ⟨_, .bwd ih.choose_spec h1 trivial⟩
  | iso _ h1 ih => exact ⟨_, .iso ih.choose_spec h1 trivial⟩

theorem pth_in {S : N} {Q : ℕ → Set N} (hQ : 𝒯.Bounded S Q) {a : N} {τ} (h : Pth 𝒯 Set.univ S a τ) : ∃ n, Pth 𝒯 (Q n) S a τ := by
  have key : ∀ {a b : N} {τ : (B → ℝ) → (B → ℝ)}, 𝒯.Zig S b → (∃ n, Pth 𝒯 (Q n) S a τ) → ∃ n, Pth 𝒯 (Q n) S a τ ∧ b ∈ Q n := fun hb ⟨n, hn⟩ => by
    obtain ⟨m, hm⟩ := hQ.cover _ hb
    exact ⟨max n m, hn.mono (hQ.mono (le_max_left n m)), hQ.mono (le_max_right n m) hm⟩
  induction h with
  | base _ => obtain ⟨n, hn⟩ := hQ.cover S .base; exact ⟨n, .base hn⟩
  | fwd hp h1 _ ih => obtain ⟨n, h2, h3⟩ := key (hp.zig.fwd h1) ih; exact ⟨n, .fwd h2 h1 h3⟩
  | bwd hp h1 _ ih => obtain ⟨n, h2, h3⟩ := key (hp.zig.bwd h1) ih; exact ⟨n, .bwd h2 h1 h3⟩
  | iso hp h1 _ ih => obtain ⟨n, h2, h3⟩ := key (hp.zig.iso h1) ih; exact ⟨n, .iso h2 h1 h3⟩

/-- the rules (a), (b), (c) fix the value along each path -/
theorem isQ_pth {S : N} {X : Type} {q₀ : X → B → ℝ} {q : {a // 𝒯.Zig S a} → X → B → ℝ} (hq : 𝒯.IsQ S q₀ q) {a : N} {τ} (h : Pth 𝒯 P S a τ) (ha : 𝒯.Zig S a) (x : X) : q ⟨a, ha⟩ x = τ (q₀ x) := by
  induction h with
  | base _ => exact congrFun hq.1 x
  | fwd hp h1 _ ih => rw [hq.2.1 ⟨_, hp.zig⟩ ⟨_, ha⟩ _ h1, ih hp.zig]; rfl
  | bwd hp h1 _ ih =>
    have h2 := hq.2.1 ⟨_, ha⟩ ⟨_, hp.zig⟩ _ h1 x
    rw [ih hp.zig] at h2
    show _ = mutT _ _ _
    rw [h2, back' h1]
  | @iso a π b τ hp h1 _ ih =>
    funext i
    have h2 := hq.2.2 ⟨_, hp.zig⟩ ⟨_, ha⟩ _ h1 x (π.symm i)
    rw [ih hp.zig, π.apply_symm_apply] at h2
    exact h2.symm

theorem confluence.{u} : Confluence.{u} B := by
  intro N 𝒯 S Q hQ A q₀ hq₀
  have huniq : ∀ {a b : N} {τ τ' : (B → ℝ) → (B → ℝ)} {π : B ≃ B}, Pth 𝒯 Set.univ S a τ → Pth 𝒯 Set.univ S b τ' → 𝒯.iso a π b → ∀ w i, τ w i = τ' w (π i) := fun h h' hi => by
    obtain ⟨n, hn⟩ := pth_in hQ h
    obtain ⟨m, hm⟩ := pth_in hQ h'
    exact pth_unique (P := Q (max n m)) (fun h1 h2 => hQ.iso_mem h1 h2) (hQ.wf _) (fun h1 h2 h3 => hQ.loc h1 h2 h3) (hn.mono (hQ.mono (le_max_left n m))) (hm.mono (hQ.mono (le_max_right n m))) hi
  have hseed : ∀ {a : N} {τ}, Pth 𝒯 Set.univ S a τ → IsSeed A (𝒯.v a) fun x => τ (q₀ x) := fun h => by
    induction h with
    | base _ => exact hq₀
    | fwd _ h1 _ ih => rw [𝒯.v_fw h1]; exact seed_mut ih _
    | bwd _ h1 _ ih => rw [v_back h1]; exact seed_mut ih _
    | @iso a π b τ _ h1 _ ih =>
      have := seed_perm ih π.symm
      rwa [show (fun i j => 𝒯.v a (π.symm i) (π.symm j)) = 𝒯.v b from funext fun i => funext fun j => by rw [𝒯.v_iso h1, π.apply_symm_apply, π.apply_symm_apply]] at this
  choose τ hτ using fun a : {a // 𝒯.Zig S a} => zig_pth a.2
  refine ⟨⟨fun a x => τ a (q₀ x), ⟨funext fun x => funext fun i => huniq (hτ ⟨S, .base⟩) (.base trivial) (𝒯.refl S) _ i, fun a b k h x => funext fun i => ?_, fun a b π h x i => huniq (hτ a) (hτ b) h _ i⟩, fun q hq => ?_⟩, fun q hq a => ?_⟩
  · exact huniq (hτ b) (.fwd (hτ a) h trivial) (𝒯.refl b.1) _ i
  · exact funext fun a => funext fun x => isQ_pth hq (hτ a) a.2 x
  · have := hseed (hτ a)
    rwa [show (fun x => τ a (q₀ x)) = q a from funext fun x => (isQ_pth hq (hτ a) a.2 x).symm] at this

end Bb

end TROPCONF

end
