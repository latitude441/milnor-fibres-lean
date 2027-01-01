/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step48.RootApi
public import Library.ParkingComplex.Step48.RlApi
public import Library.ParkingComplex.Step72.Lev
public import Library.ParkingComplex.Step73.RootApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The rotation of a cluster and its effect on the labels

HAND PROOF. Notation: `c` is the product of the two colour classes, `h` its order, `R` the rotation
of the almost positive roots, `f_i(C)` the product of the reflections in the roots of `C` of level
`i`, `U_C(θ) = f_θ ⋯ f_0`, and `C' = R C`.

(1) `isCluster_rot_iff`: `R` is a bijection that keeps compatibility in both directions, so it sends
clusters to clusters.

(2) On the levels below `h` the rotation is the action of `c`; on the levels `h` and `h + 1` it is
`a ↦ -a`. It sends the level `p` to the level `p + 2` modulo `h + 2`. As a root and its negative
have the same reflection, `f_(p+2)(C') = c f_p(C) c⁻¹` for `p < h`, `f_0(C') = f_h(C)` and `f_1(C')
= f_(h+1)(C)`. The product of these gives `chainU_rot`: `U_(C')(1) = T` with `T = f_(h+1)(C)
f_h(C)`, and `U_(C')(θ + 2) = c U_C(θ) c⁻¹ T` for `θ + 2 ≤ h + 1`.

(3) `chainU_top`: `U_C(h + 1) = c`. The product of the reflections of a cluster is below `c` in the
absolute order, and its reflection length is the number of the roots of `C`. This is the rank by the
hypothesis `ClusterPure`, which is also the reflection length of `c`. So the two are equal.

(4) `labelY_rot`: the label of `R b` relative to `C'` is `±T⁻¹ c` applied to the label of `b`
relative to `C`, with the sign `-1` exactly for the levels `h` and `h + 1` of `b`. The proof is by
the cases `k ≤ h - 2`, `k = h - 1`, `k = h`, `k = h + 1` of the level. In the last cases (3) shows
that the labels are the vectors `x` themselves. For `k = h - 1` and `k = h + 1` one also uses that a
block fixes the vector of a root of the next level (hypothesis `BeltVanish`).

(5) `gram_rot_iff`: by (4) the product of two labels is multiplied by the product `ε` of the two
signs. The product `Q(x_e, x_f)` is multiplied by the same `ε`: this is clear if both roots are
negated or both are moved by `c`; if one is negated and the other moved, use `c x_f = x_f - f` and
`Q(x_e, f) = 0` for compatible roots. As `ε² = 1`, the Gram identity is true for `(C, e, f)` exactly
if it is true for `(R C, R e, R f)`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT92

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Chain

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def chainU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))).map (F48.levProd χ C)).prod

noncomputable def chainV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  (chainU χ C θ)⁻¹ * (χ.prod true * χ.prod false)

noncomputable def labelY [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (p : ℕ)
    (b : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (chainV χ C (p + 1)) (xv χ b)

end Chain

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- NAMED HYPOTHESIS, CLASSICAL (the cluster complex is pure: Fomin-Zelevinsky, Fomin-Reading): every
cluster has `|B|` elements. -/
def ClusterPure [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → C.card = Fintype.card B

def FormXvCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ e f : B →₀ ℝ, e ∈ aPos cs → f ∈ aPos cs → Compat χ e f → ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ p →
    e ∈ lev χ p → f ∈ lev χ q → CoxeterMatrix.geometricForm M (xv χ e) f = 0

def BeltVanish [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a b : B →₀ ℝ, ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ p → p ≤ q + 1 → a ∈ lev χ p → b ∈ lev χ q → a ≠ b →
    CoxeterMatrix.geometricForm M (xv χ a) b = 0

end Inputs

section Twist

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def topProd [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : W :=
  F48.levProd χ C (χ.order + 1) * F48.levProd χ C χ.order

noncomputable def rotTwist [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : W :=
  (topProd χ C)⁻¹ * (χ.prod true * χ.prod false)

end Twist

section Rotation

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private lemma mem_gammaC_iff' [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    f ∈ gammaC χ ↔ (∀ a ∈ f, a ∈ aPos cs) ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b := by
  classical
  unfold gammaC
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]

private lemma mem_aPos_of_isCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    {χ : Bicolouring cs} {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) :
    ∀ a ∈ C, a ∈ aPos cs :=
  ((mem_gammaC_iff' χ C).mp hC.1).1

private lemma gammaC_rot_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) (hCa : ∀ a ∈ C, a ∈ aPos cs)
    (hRC : ∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b) :
    C ∈ gammaC χ ↔ C' ∈ gammaC χ := by
  have hbij := F44.Bridge.rphi_bijOn cs χ
  have hC'a : ∀ b ∈ C', b ∈ aPos cs := by
    intro b hb
    rcases (hRC b).mp hb with ⟨a, haC, rfl⟩
    exact hbij.mapsTo (hCa a haC)
  rw [mem_gammaC_iff' χ C, mem_gammaC_iff' χ C']
  constructor
  · rintro ⟨-, hcomp⟩
    refine ⟨hC'a, fun b₁ hb₁ b₂ hb₂ hne => ?_⟩
    rcases (hRC b₁).mp hb₁ with ⟨a₁, ha₁, rfl⟩
    rcases (hRC b₂).mp hb₂ with ⟨a₂, ha₂, rfl⟩
    have ha_ne : a₁ ≠ a₂ := fun h => hne (congrArg (Rphi χ) h)
    exact ((F72.Rot.compat_rot cs hM χ a₁ (hCa a₁ ha₁)).2 a₂ (hCa a₂ ha₂)).1.mp (hcomp a₁ ha₁ a₂ ha₂ ha_ne)
  · rintro ⟨-, hcomp'⟩
    refine ⟨hCa, fun a₁ ha₁ a₂ ha₂ hne => ?_⟩
    have hb₁ : Rphi χ a₁ ∈ C' := (hRC _).mpr ⟨a₁, ha₁, rfl⟩
    have hb₂ : Rphi χ a₂ ∈ C' := (hRC _).mpr ⟨a₂, ha₂, rfl⟩
    have hb_ne : Rphi χ a₁ ≠ Rphi χ a₂ := fun h =>
      hne (hbij.injOn (hCa a₁ ha₁) (hCa a₂ ha₂) h)
    exact ((F72.Rot.compat_rot cs hM χ a₁ (hCa a₁ ha₁)).2 a₂ (hCa a₂ ha₂)).1.mpr (hcomp' _ hb₁ _ hb₂ hb_ne)

theorem isCluster_rot_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) (hCa : ∀ a ∈ C, a ∈ aPos cs)
    (hRC : ∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b) :
    IsCluster χ C ↔ IsCluster χ C' := by
  have hbij := F44.Bridge.rphi_bijOn cs χ
  have hgam := gammaC_rot_iff cs hM χ C C' hCa hRC
  constructor
  · intro hC
    refine ⟨hgam.mp hC.1, fun D hD hsub => ?_⟩
    classical
    have hDa : ∀ b ∈ D, b ∈ aPos cs := ((mem_gammaC_iff' χ D).mp hD).1
    let D₀ := (aPos cs).filter (fun a => Rphi χ a ∈ D)
    have hD₀a : ∀ a ∈ D₀, a ∈ aPos cs := fun a ha => (Finset.mem_filter.mp ha).1
    have hD₀_mem : D₀ ∈ gammaC χ := by
      rw [mem_gammaC_iff' χ D₀]
      refine ⟨hD₀a, fun a₁ ha₁ a₂ ha₂ hne => ?_⟩
      have hr₁ : Rphi χ a₁ ∈ D := (Finset.mem_filter.mp ha₁).2
      have hr₂ : Rphi χ a₂ ∈ D := (Finset.mem_filter.mp ha₂).2
      have hr_ne : Rphi χ a₁ ≠ Rphi χ a₂ := fun h =>
        hne (hbij.injOn (hD₀a a₁ ha₁) (hD₀a a₂ ha₂) h)
      exact ((F72.Rot.compat_rot cs hM χ a₁ (hD₀a a₁ ha₁)).2 a₂ (hD₀a a₂ ha₂)).1.mpr
        (((mem_gammaC_iff' χ D).mp hD).2 _ hr₁ _ hr₂ hr_ne)
    have hCD₀ : C ⊆ D₀ := fun a ha =>
      Finset.mem_filter.mpr ⟨hCa a ha, hsub ((hRC _).mpr ⟨a, ha, rfl⟩)⟩
    have hEq₀ : C = D₀ := hC.2 D₀ hD₀_mem hCD₀
    ext b
    refine ⟨fun hb => hsub hb, fun hbD => ?_⟩
    rcases hbij.surjOn (hDa b hbD) with ⟨a, ha_apos, rfl⟩
    have haD₀ : a ∈ D₀ := Finset.mem_filter.mpr ⟨ha_apos, hbD⟩
    rw [← hEq₀] at haD₀
    exact (hRC _).mpr ⟨a, haD₀, rfl⟩
  · intro hC'
    refine ⟨hgam.mpr hC'.1, fun D hD hsub => ?_⟩
    classical
    have hDa : ∀ a ∈ D, a ∈ aPos cs := ((mem_gammaC_iff' χ D).mp hD).1
    let D' := D.image (Rphi χ)
    have hRD : ∀ b, b ∈ D' ↔ ∃ a ∈ D, Rphi χ a = b := fun _ => Finset.mem_image
    have hD'_mem : D' ∈ gammaC χ := (gammaC_rot_iff cs hM χ D D' hDa hRD).mp hD
    have hC'D' : C' ⊆ D' := by
      intro b hb
      rcases (hRC b).mp hb with ⟨a, haC, rfl⟩
      exact (hRD _).mpr ⟨a, hsub haC, rfl⟩
    have hEq' : C' = D' := hC'.2 D' hD'_mem hC'D'
    ext a
    refine ⟨fun ha => hsub ha, fun haD => ?_⟩
    have hrC' : Rphi χ a ∈ C' := by
      rw [hEq']
      exact (hRD _).mpr ⟨a, haD, rfl⟩
    rcases (hRC _).mp hrC' with ⟨a₀, ha₀C, heq⟩
    have ha₀_eq : a₀ = a := hbij.injOn (hCa a₀ ha₀C) (hDa a haD) heq
    exact ha₀_eq ▸ ha₀C

private lemma ite_true_of {α : Type*} {P : Prop} {_inst : Decidable P} {x y : α} (h : P) :
    @ite α P _inst x y = x := by
  cases _inst with
  | isFalse hnp => exact absurd h hnp
  | isTrue _ => rfl

private lemma ite_false_of_not {α : Type*} {P : Prop} {_inst : Decidable P} {x y : α} (h : ¬ P) :
    @ite α P _inst x y = y := by
  cases _inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

private lemma neg_simpleRoot_ne_simpleRoot (j i : B) : (-simpleRoot j : B →₀ ℝ) ≠ simpleRoot i := by
  classical
  intro h
  have h1 := congrArg (fun v : B →₀ ℝ => v j) h
  simp only [simpleRoot, Finsupp.neg_apply, Finsupp.single_apply] at h1
  rw [ite_true_of trivial] at h1
  split_ifs at h1
  · have h2 : (2 : ℝ) = 0 := by
      calc
        (2 : ℝ) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [h1]
        _ = 0 := sub_self 1
    exact two_ne_zero h2
  · exact one_ne_zero (neg_eq_zero.mp h1)

private lemma Rphi_eq_cox_of_lt_order [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) {a : B →₀ ℝ} {p : ℕ} (ha : a ∈ lev χ p) (hp : p + 1 ≤ χ.order) :
    Rphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a := by
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · unfold lev at ha
    have h0 : 0 % 2 = 0 := rfl
    rw [ite_true_of h0] at ha
    rcases ha with ⟨x, ⟨j, hj, rfl⟩, hx⟩
    change -simpleRoot j = a at hx
    subst hx
    have hn1 : ¬ ∃ i, χ.colour i = false ∧ (-simpleRoot j : B →₀ ℝ) = simpleRoot i :=
      fun ⟨i, _, h⟩ => neg_simpleRoot_ne_simpleRoot j i h
    have hn2 : ¬ ∃ i, χ.colour i = true ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot i := by
      classical
      rintro ⟨i, hi, h⟩
      have h1 := congrArg (fun v : B →₀ ℝ => v j) (neg_inj.mp h)
      simp only [simpleRoot, Finsupp.single_apply] at h1
      rw [ite_true_of trivial] at h1
      split_ifs at h1 with hij
      · subst hij
        rw [hj] at hi
        exact Bool.false_ne_true hi
      · exact one_ne_zero h1
    unfold Rphi
    rw [ite_false_of_not hn1, ite_false_of_not hn2]
  · exact F72.Lev.Rphi_eq_cox_of_lev cs hM χ ha hp_pos hp

private lemma Rphi_eq_neg_of_ge_order [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) {a : B →₀ ℝ} {p : ℕ} (ha : a ∈ lev χ p) (hp1 : χ.order ≤ p) (hp2 : p ≤ χ.order + 1) :
    Rphi χ a = -a := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  have hcases : p = χ.order ∨ p = χ.order + 1 := by omega
  rcases hcases with rfl | rfl
  · rw [(F44.top_levels cs χ hL).1] at ha
    rcases ha with ⟨i, hi, rfl⟩
    have hex : ∃ i', χ.colour i' = false ∧ simpleRoot i = simpleRoot i' := ⟨i, hi, rfl⟩
    unfold Rphi
    rw [ite_true_of hex]
  · rw [(F44.top_levels cs χ hL).2] at ha
    rcases ha with ⟨j, hj, rfl⟩
    have hn1 : ¬ ∃ i, χ.colour i = false ∧ (-simpleRoot j : B →₀ ℝ) = simpleRoot i :=
      fun ⟨i, _, h⟩ => neg_simpleRoot_ne_simpleRoot j i h
    have hex : ∃ i', χ.colour i' = true ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot i' := ⟨j, hj, rfl⟩
    unfold Rphi
    rw [ite_false_of_not hn1, ite_true_of hex]

private lemma mem_lev_rot_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) {p : ℕ} (hp : p ≤ χ.order + 1) :
    Rphi χ a ∈ lev χ ((p + 2) % (χ.order + 2)) ↔ a ∈ lev χ p := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  rw [← hL.2.2 p hp]
  constructor
  · rintro ⟨a₀, ha₀, heq⟩
    have ha₀_apos : a₀ ∈ aPos cs := hL.1 p hp ha₀
    exact (F44.Bridge.rphi_bijOn cs χ).injOn ha₀_apos ha heq ▸ ha₀
  · intro hap
    exact ⟨a, hap, rfl⟩

private lemma mod_succ_two (n : ℕ) : (n + 1 + 2) % (n + 2) = 1 := by
  rw [Nat.mod_eq_sub_mod (by omega)]
  have hsub : n + 1 + 2 - (n + 2) = 1 := by omega
  rw [hsub]
  exact Nat.mod_eq_of_lt (by omega)

private lemma nodup_map_on {α β : Type*} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_on hnd.2 (fun a ha b hb =>
      hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    rw [List.mem_map]
    rintro ⟨y, hy, hfy⟩
    exact hnd.1 (hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hfy ▸ hy)

private lemma pairwise_of_forall {α : Type*} {R : α → α → Prop} {s : α → Prop}
    (hR : ∀ x y, s x → s y → R x y) :
    ∀ {l : List α}, (∀ x ∈ l, s x) → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | x :: _xs, hl =>
    List.Pairwise.cons (fun y hy => hR x y (hl x List.mem_cons_self) (hl y (List.mem_cons_of_mem _ hy)))
      (pairwise_of_forall hR (fun y hy => hl y (List.mem_cons_of_mem _ hy)))

private lemma list_map_congr {α β : Type*} {f g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | x :: _xs, h =>
    congrArg₂ List.cons (h x List.mem_cons_self)
      (list_map_congr fun y hy => h y (List.mem_cons_of_mem _ hy))

private lemma toList_prod_rot_aux [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C C' s s' : Finset (B →₀ ℝ)) (hCa : ∀ a ∈ C, a ∈ aPos cs)
    (hRC : ∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b) {p q : ℕ} (hp : p ≤ χ.order + 1)
    (hq_mod : q = (p + 2) % (χ.order + 2))
    (hs : ∀ a, a ∈ s ↔ a ∈ C ∧ a ∈ lev χ p)
    (hs' : ∀ b, b ∈ s' ↔ b ∈ C' ∧ b ∈ lev χ q) :
    ((s'.toList).map (rootRefl cs)).prod =
      ((s.toList).map (fun a => rootRefl cs (Rphi χ a))).prod := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  have hbij := F44.Bridge.rphi_bijOn cs χ
  have hq_le : q ≤ χ.order + 1 := by
    rw [hq_mod]
    have hlt := Nat.mod_lt (p + 2) (by omega : 0 < χ.order + 2)
    omega
  have hnd1 : s'.toList.Nodup := Finset.nodup_toList s'
  have hnd2 : ((s.toList).map (Rphi χ)).Nodup := by
    refine nodup_map_on (Finset.nodup_toList s) fun x hx y hy hxy => ?_
    rw [Finset.mem_toList, hs] at hx hy
    exact hbij.injOn (hCa x hx.1) (hCa y hy.1) hxy
  have hperm : List.Perm s'.toList ((s.toList).map (Rphi χ)) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro b
    rw [Finset.mem_toList, hs', List.mem_map]
    constructor
    · rintro ⟨hbC', hbq⟩
      rcases (hRC b).mp hbC' with ⟨a, haC, rfl⟩
      rw [hq_mod, mem_lev_rot_iff cs hM χ (hCa a haC) hp] at hbq
      exact ⟨a, Finset.mem_toList.mpr ((hs a).mpr ⟨haC, hbq⟩), rfl⟩
    · rintro ⟨a, ha_mem, rfl⟩
      rw [Finset.mem_toList, hs] at ha_mem
      refine ⟨(hRC _).mpr ⟨a, ha_mem.1, rfl⟩, ?_⟩
      rw [hq_mod, mem_lev_rot_iff cs hM χ (hCa a ha_mem.1) hp]
      exact ha_mem.2
  have hcomm : ((s'.toList).map (rootRefl cs)).Pairwise Commute := by
    refine pairwise_of_forall (s := fun t => ∃ b, b ∈ lev χ q ∧ rootRefl cs b = t)
      (fun _ _ ⟨b₁, hb₁, heq₁⟩ ⟨b₂, hb₂, heq₂⟩ =>
        heq₁ ▸ heq₂ ▸ (F48.levc cs χ hL q hq_le b₁ b₂ hb₁ hb₂).2) ?_
    intro t ht
    rw [List.mem_map] at ht
    rcases ht with ⟨b, hb, rfl⟩
    rw [Finset.mem_toList, hs'] at hb
    exact ⟨b, hb.2, rfl⟩
  rw [List.Perm.prod_eq' (hperm.map (rootRefl cs)) hcomm, List.map_map]
  rfl

private lemma levProd_rot_low [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) (hCa : ∀ a ∈ C, a ∈ aPos cs)
    (hRC : ∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b) {p : ℕ} (hp : p + 1 ≤ χ.order) :
    F48.levProd χ C' (p + 2) =
      (χ.prod true * χ.prod false) * F48.levProd χ C p * (χ.prod true * χ.prod false)⁻¹ := by
  classical
  have hp1 : p ≤ χ.order + 1 := by omega
  have hmod : p + 2 = (p + 2) % (χ.order + 2) := (Nat.mod_eq_of_lt (by omega)).symm
  unfold F48.levProd
  rw [toList_prod_rot_aux cs hM χ C C' _ _ hCa hRC hp1 hmod
    (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter)]
  rw [list_map_congr (g := fun a => (χ.prod true * χ.prod false) * rootRefl cs a * (χ.prod true * χ.prod false)⁻¹)
    (fun a ha => by
      rw [Finset.mem_toList, Finset.mem_filter] at ha
      have ha_root : a ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs (hCa a ha.1)
      rw [Rphi_eq_cox_of_lt_order cs hM χ ha.2 hp,
        ← F73.RootApi.rootRefl_conj cs ha_root (χ.prod true * χ.prod false)])]
  have hcomp :
      List.map (fun a => (χ.prod true * χ.prod false) * rootRefl cs a * (χ.prod true * χ.prod false)⁻¹)
        (Finset.filter (Membership.mem (lev χ p)) C).toList =
      List.map (fun t => (χ.prod true * χ.prod false) * t * (χ.prod true * χ.prod false)⁻¹)
        (List.map (rootRefl cs) (Finset.filter (Membership.mem (lev χ p)) C).toList) := by
    rw [List.map_map]
    rfl
  rw [hcomp, F48.RlApi.prod_map_conj_aux]

private lemma levProd_rot_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) (hCa : ∀ a ∈ C, a ∈ aPos cs)
    (hRC : ∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b) :
    F48.levProd χ C' 0 = F48.levProd χ C χ.order := by
  classical
  have hp1 : χ.order ≤ χ.order + 1 := by omega
  have hmod : 0 = (χ.order + 2) % (χ.order + 2) := (Nat.mod_self _).symm
  unfold F48.levProd
  rw [toList_prod_rot_aux cs hM χ C C' _ _ hCa hRC hp1 hmod
    (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter)]
  rw [list_map_congr (g := rootRefl cs) (fun a ha => by
    rw [Finset.mem_toList, Finset.mem_filter] at ha
    have ha_root : a ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs (hCa a ha.1)
    rw [Rphi_eq_neg_of_ge_order cs hM χ ha.2 le_rfl hp1, F73.RootApi.rootRefl_neg cs ha_root])]

private lemma levProd_rot_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) (hCa : ∀ a ∈ C, a ∈ aPos cs)
    (hRC : ∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b) :
    F48.levProd χ C' 1 = F48.levProd χ C (χ.order + 1) := by
  classical
  have hmod : 1 = (χ.order + 1 + 2) % (χ.order + 2) := (mod_succ_two χ.order).symm
  unfold F48.levProd
  rw [toList_prod_rot_aux cs hM χ C C' _ _ hCa hRC le_rfl hmod
    (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter)]
  rw [list_map_congr (g := rootRefl cs) (fun a ha => by
    rw [Finset.mem_toList, Finset.mem_filter] at ha
    have ha_root : a ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs (hCa a ha.1)
    rw [Rphi_eq_neg_of_ge_order cs hM χ ha.2 (by omega) le_rfl, F73.RootApi.rootRefl_neg cs ha_root])]

private lemma reverse_range_succ (n : ℕ) :
    (List.range (n + 1)).reverse = n :: (List.range n).reverse := by
  rw [List.range_succ, List.reverse_append]
  rfl

private lemma reverse_range_filter_le :
    ∀ (n : ℕ) {m : ℕ}, m < n →
      ((List.range n).reverse).filter (fun i => decide (i ≤ m)) = (List.range (m + 1)).reverse
  | 0, _, hm => absurd hm (by omega)
  | n + 1, m, hm => by
    by_cases hmn : m = n
    · subst hmn
      exact List.filter_eq_self.mpr fun i hi => by
        rw [List.mem_reverse, List.mem_range] at hi
        exact decide_eq_true (by omega)
    · have hlt : m < n := by omega
      rw [reverse_range_succ, List.filter_cons_of_neg (by simp; omega)]
      exact reverse_range_filter_le n hlt

private lemma chainU_eq_of_le [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (D : Finset (B →₀ ℝ)) {m : ℕ} (hm : m ≤ χ.order + 1) :
    chainU χ D m = (((List.range (m + 1)).reverse).map (F48.levProd χ D)).prod := by
  unfold chainU
  rw [reverse_range_filter_le (χ.order + 2) (by omega)]

private lemma reverse_range_add_two :
    ∀ (θ : ℕ), (List.range (θ + 3)).reverse = ((List.range (θ + 1)).reverse).map (· + 2) ++ [1, 0]
  | 0 => rfl
  | θ + 1 => by
    have h1 : θ + 1 + 3 = (θ + 3) + 1 := by omega
    rw [h1, reverse_range_succ (θ + 3), reverse_range_add_two θ,
      reverse_range_succ (θ + 1), List.map_cons, List.cons_append]

theorem chainU_rot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (hRC : ∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b) :
    chainU χ C' 1 = topProd χ C ∧
      ∀ θ : ℕ, θ + 2 ≤ χ.order + 1 →
        chainU χ C' (θ + 2) =
          (χ.prod true * χ.prod false) * chainU χ C θ * (χ.prod true * χ.prod false)⁻¹ * topProd χ C := by
  have hCa : ∀ a ∈ C, a ∈ aPos cs := mem_aPos_of_isCluster hC
  have htop_eq : ([1, 0].map (F48.levProd χ C')).prod = topProd χ C := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      levProd_rot_one cs hM χ C C' hCa hRC, levProd_rot_zero cs hM χ C C' hCa hRC, topProd]
  refine ⟨?_, fun θ hθ => ?_⟩
  · rw [chainU_eq_of_le χ C' (by omega : 1 ≤ χ.order + 1)]
    exact htop_eq
  · rw [chainU_eq_of_le χ C' hθ, chainU_eq_of_le χ C (by omega : θ ≤ χ.order + 1)]
    have hlen : θ + 2 + 1 = θ + 3 := rfl
    rw [hlen, reverse_range_add_two θ, List.map_append, List.prod_append, htop_eq, List.map_map]
    have hcong : ((List.range (θ + 1)).reverse).map ((F48.levProd χ C') ∘ (· + 2)) =
        (((List.range (θ + 1)).reverse).map (F48.levProd χ C)).map
          (fun t => (χ.prod true * χ.prod false) * t * (χ.prod true * χ.prod false)⁻¹) := by
      rw [List.map_map]
      refine list_map_congr fun i hi => ?_
      rw [List.mem_reverse, List.mem_range] at hi
      exact levProd_rot_low cs hM χ C C' hCa hRC (by omega)
    rw [hcong, F48.RlApi.prod_map_conj_aux]

theorem chainU_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hCP : ClusterPure χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) :
    chainU χ C (χ.order + 1) = χ.prod true * χ.prod false := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  have hEq : chainU χ C (χ.order + 1) = F48.jvProd χ C := by
    rw [chainU_eq_of_le χ C le_rfl]
    rfl
  rw [hEq]
  have hC_jv : C ∈ F48.gammaJV χ := by
    rw [F48.gammaJV_eq cs hM χ hL (F49.compat_c1 cs χ)]
    exact hC.1
  have hjv : F48.absLe cs (F48.jvProd χ C) (χ.prod true * χ.prod false) ∧
      F48.reflLength cs (F48.jvProd χ C) = C.card := by
    classical
    unfold F48.gammaJV at hC_jv
    exact (Finset.mem_filter.mp hC_jv).2
  have hcard : C.card = Fintype.card B := hCP C hC
  have hncc : F48.reflLength cs (χ.prod true * χ.prod false) = Fintype.card B := (F48.ncc cs χ).1
  have hlen0 : F48.reflLength cs ((F48.jvProd χ C)⁻¹ * (χ.prod true * χ.prod false)) = 0 := by
    have habs := hjv.1
    unfold F48.absLe at habs
    omega
  have hone : (F48.jvProd χ C)⁻¹ * (χ.prod true * χ.prod false) = 1 :=
    (F48.RlApi.reflLength_eq_zero_iff cs _).mp hlen0
  calc
    F48.jvProd χ C = F48.jvProd χ C * ((F48.jvProd χ C)⁻¹ * (χ.prod true * χ.prod false)) := by
      rw [hone, mul_one]
    _ = χ.prod true * χ.prod false := by group

private lemma chainU_eq_top_of_ge [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (D : Finset (B →₀ ℝ)) {θ : ℕ} (hθ : χ.order + 1 ≤ θ) :
    chainU χ D θ = chainU χ D (χ.order + 1) := by
  unfold chainU
  have hf1 : ((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ)) =
      (List.range (χ.order + 2)).reverse :=
    List.filter_eq_self.mpr fun i hi => by
      rw [List.mem_reverse, List.mem_range] at hi
      exact decide_eq_true (by omega)
  have hf2 : ((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ χ.order + 1)) =
      (List.range (χ.order + 2)).reverse :=
    List.filter_eq_self.mpr fun i hi => by
      rw [List.mem_reverse, List.mem_range] at hi
      exact decide_eq_true (by omega)
  rw [hf1, hf2]

private lemma chainU_succ_order [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (D : Finset (B →₀ ℝ)) :
    chainU χ D (χ.order + 1) = F48.levProd χ D (χ.order + 1) * chainU χ D χ.order := by
  rw [chainU_eq_of_le χ D le_rfl, chainU_eq_of_le χ D (by omega : χ.order ≤ χ.order + 1)]
  have h1 : χ.order + 1 + 1 = (χ.order + 1) + 1 := rfl
  rw [h1, reverse_range_succ (χ.order + 1), List.map_cons, List.prod_cons]

private lemma list_prod_fix (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    ∀ {l : List W}, (∀ g ∈ l, CoxeterSystem.geometricRepresentation cs g v = v) →
      CoxeterSystem.geometricRepresentation cs l.prod v = v
  | [], _ => F16.Glue.geometricRepresentation_one_apply cs v
  | g :: gs, hl => by
    rw [List.prod_cons, F16.Glue.geometricRepresentation_mul_apply,
      list_prod_fix cs v (fun x hx => hl x (List.mem_cons_of_mem _ hx)),
      hl g List.mem_cons_self]

private lemma levProd_inv_fix_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hBV : BeltVanish cs χ) (D : Finset (B →₀ ℝ)) (hDa : ∀ a ∈ D, a ∈ aPos cs)
    {q : ℕ} (hq : q + 1 ≤ χ.order + 1) {x : B →₀ ℝ} (hx : x ∈ lev χ (q + 1)) :
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ D q)⁻¹ (xv χ x) = xv χ x := by
  classical
  have hfix : CoxeterSystem.geometricRepresentation cs (F48.levProd χ D q) (xv χ x) = xv χ x := by
    unfold F48.levProd
    refine list_prod_fix cs (xv χ x) fun g hg => ?_
    rw [List.mem_map] at hg
    rcases hg with ⟨y, hy, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter] at hy
    have hy_root : y ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs (hDa y hy.1)
    have hxy : x ≠ y := by
      rintro rfl
      have := F72.Lev.lev_unique cs hM χ hx hy.2 hq (by omega)
      omega
    have h0 : CoxeterMatrix.geometricForm M y (xv χ x) = 0 := by
      rw [F16.Glue.geometricForm_comm]
      exact hBV x y (q + 1) q hq (by omega) le_rfl hx hy.2 hxy
    exact (F73.RootApi.rootRefl_fix_iff cs hy_root (xv χ x)).mpr h0
  calc
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ D q)⁻¹ (xv χ x)
        = CoxeterSystem.geometricRepresentation cs (F48.levProd χ D q)⁻¹
            (CoxeterSystem.geometricRepresentation cs (F48.levProd χ D q) (xv χ x)) :=
          congrArg (CoxeterSystem.geometricRepresentation cs (F48.levProd χ D q)⁻¹) hfix.symm
    _ = xv χ x := F16.Glue.geometricRepresentation_inv_apply_apply cs _ _

theorem labelY_rot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hCP : ClusterPure χ) (hBV : BeltVanish cs χ) (C C' : Finset (B →₀ ℝ))
    (hC : IsCluster χ C) (hRC : ∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b) {b : B →₀ ℝ} (hb : b ∈ aPos cs)
    {k : ℕ} (hk : k ≤ χ.order + 1) (hbk : b ∈ lev χ k) :
    labelY cs χ C' ((k + 2) % (χ.order + 2)) (Rphi χ b) =
      (if χ.order ≤ k then (-1 : ℝ) else 1) •
        CoxeterSystem.geometricRepresentation cs (rotTwist χ C) (labelY cs χ C k b) := by
  have hCa : ∀ a ∈ C, a ∈ aPos cs := mem_aPos_of_isCluster hC
  have hC' : IsCluster χ C' := (isCluster_rot_iff cs hM χ C C' hCa hRC).mp hC
  have hrot := chainU_rot cs hM χ C C' hC hRC
  have hcases : k + 2 ≤ χ.order ∨ k + 1 = χ.order ∨ k = χ.order ∨ k = χ.order + 1 := by omega
  rcases hcases with hk2 | hk1 | rfl | rfl
  · have hnk : ¬ χ.order ≤ k := by omega
    rw [ite_false_of_not hnk, one_smul]
    have hmod : (k + 2) % (χ.order + 2) = k + 2 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, Rphi_eq_cox_of_lt_order cs hM χ hbk (by omega)]
    unfold labelY
    rw [F48.XApi.xv_cox cs χ b, ← F16.Glue.geometricRepresentation_mul_apply,
      ← F16.Glue.geometricRepresentation_mul_apply]
    have hgrp : chainV χ C' (k + 2 + 1) * (χ.prod true * χ.prod false) =
        rotTwist χ C * chainV χ C (k + 1) := by
      unfold chainV rotTwist
      have hU := hrot.2 (k + 1) (by omega)
      have heq : k + 2 + 1 = k + 1 + 2 := by omega
      rw [heq, hU]
      group
    rw [hgrp]
  · have hnk : ¬ χ.order ≤ k := by omega
    rw [ite_false_of_not hnk, one_smul]
    have hmod : (k + 2) % (χ.order + 2) = χ.order + 1 := by
      have hk2 : k + 2 = χ.order + 1 := by omega
      rw [hk2]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod, Rphi_eq_cox_of_lt_order cs hM χ hbk (by omega)]
    have hRb_lev :
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) b ∈ lev χ (χ.order + 1) := by
      rw [← Rphi_eq_cox_of_lt_order cs hM χ hbk (by omega), ← hmod]
      exact (mem_lev_rot_iff cs hM χ hb hk).mpr hbk
    have hLHS :
        labelY cs χ C' (χ.order + 1)
            (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) b) =
          xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) b) := by
      unfold labelY chainV
      rw [chainU_eq_top_of_ge χ C' (by omega), chainU_top cs hM χ hCP C' hC',
        inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]
    rw [hLHS]
    unfold labelY
    rw [← F16.Glue.geometricRepresentation_mul_apply, hk1]
    have hgrp : rotTwist χ C * chainV χ C χ.order =
        (F48.levProd χ C χ.order)⁻¹ * (χ.prod true * χ.prod false) := by
      unfold rotTwist chainV topProd
      have htop : χ.prod true * χ.prod false =
          F48.levProd χ C (χ.order + 1) * chainU χ C χ.order := by
        rw [← chainU_succ_order χ C, chainU_top cs hM χ hCP C hC]
      calc
        (F48.levProd χ C (χ.order + 1) * F48.levProd χ C χ.order)⁻¹ *
            (χ.prod true * χ.prod false) *
            ((chainU χ C χ.order)⁻¹ * (χ.prod true * χ.prod false))
            = (F48.levProd χ C (χ.order + 1) * F48.levProd χ C χ.order)⁻¹ *
                (F48.levProd χ C (χ.order + 1) * chainU χ C χ.order) *
                ((chainU χ C χ.order)⁻¹ * (χ.prod true * χ.prod false)) :=
              congrArg₂ (· * ·) (congrArg _ htop) rfl
        _ = (F48.levProd χ C χ.order)⁻¹ * (χ.prod true * χ.prod false) := by group
    rw [hgrp, F16.Glue.geometricRepresentation_mul_apply cs (F48.levProd χ C χ.order)⁻¹ (χ.prod true * χ.prod false),
      ← F48.XApi.xv_cox cs χ b, levProd_inv_fix_xv cs hM χ hBV C hCa le_rfl hRb_lev]
  · have hk_top : χ.order ≤ χ.order := le_rfl
    rw [ite_true_of hk_top, Nat.mod_self,
      Rphi_eq_neg_of_ge_order cs hM χ hbk le_rfl hk]
    have hRHS : labelY cs χ C χ.order b = xv χ b := by
      unfold labelY chainV
      rw [chainU_top cs hM χ hCP C hC, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]
    rw [hRHS]
    unfold labelY chainV rotTwist
    rw [hrot.1, F48.XApi.xv_neg cs χ b, map_neg, neg_one_smul]
  · have hk_top : χ.order ≤ χ.order + 1 := by omega
    rw [ite_true_of hk_top, mod_succ_two]
    have hRb_lev : Rphi χ b ∈ lev χ 1 := by
      rw [← mod_succ_two χ.order]
      exact (mem_lev_rot_iff cs hM χ hb hk).mpr hbk
    have hRHS : labelY cs χ C (χ.order + 1) b = xv χ b := by
      unfold labelY chainV
      rw [chainU_eq_top_of_ge χ C (by omega), chainU_top cs hM χ hCP C hC,
        inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]
    rw [hRHS]
    have hord_pos : 0 < χ.order := orderOf_pos (χ.prod true * χ.prod false)
    have hgrp : chainV χ C' 2 = rotTwist χ C * (F48.levProd χ C 0)⁻¹ := by
      unfold chainV rotTwist
      have hU2 := hrot.2 0 (by omega)
      have hU0 : chainU χ C 0 = F48.levProd χ C 0 := by
        rw [chainU_eq_of_le χ C (by omega : 0 ≤ χ.order + 1)]
        exact mul_one (F48.levProd χ C 0)
      rw [hU2, hU0]
      group
    unfold labelY
    change CoxeterSystem.geometricRepresentation cs (chainV χ C' 2) (xv χ (Rphi χ b)) = _
    rw [hgrp, F16.Glue.geometricRepresentation_mul_apply,
      levProd_inv_fix_xv cs hM χ hBV C hCa (by omega : 0 + 1 ≤ χ.order + 1) hRb_lev,
      Rphi_eq_neg_of_ge_order cs hM χ hbk (by omega) le_rfl,
      F48.XApi.xv_neg cs χ b, map_neg, neg_one_smul]

theorem gram_rot_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hCP : ClusterPure χ) (hEC : FormXvCompat cs χ) (hBV : BeltVanish cs χ)
    (C C' : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (hRC : ∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b)
    {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs) (hef : Compat χ e f) {p q : ℕ}
    (hp : p ≤ χ.order + 1) (hq : q ≤ χ.order + 1) (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q) :
    CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) ↔
      CoxeterMatrix.geometricForm M (labelY cs χ C' ((p + 2) % (χ.order + 2)) (Rphi χ e))
          (labelY cs χ C' ((q + 2) % (χ.order + 2)) (Rphi χ f)) =
        CoxeterMatrix.geometricForm M (xv χ (Rphi χ e)) (xv χ (Rphi χ f)) := by
  set ε_p : ℝ := if χ.order ≤ p then (-1 : ℝ) else 1
  set ε_q : ℝ := if χ.order ≤ q then (-1 : ℝ) else 1
  have hlhs : CoxeterMatrix.geometricForm M (labelY cs χ C' ((p + 2) % (χ.order + 2)) (Rphi χ e))
        (labelY cs χ C' ((q + 2) % (χ.order + 2)) (Rphi χ f)) =
      (ε_p * ε_q) * CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) := by
    rw [labelY_rot cs hM χ hCP hBV C C' hC hRC he hp hep,
      labelY_rot cs hM χ hCP hBV C C' hC hRC hf hq hfq]
    simp only [ε_p, ε_q, map_smul, LinearMap.smul_apply, smul_eq_mul,
      F16.Glue.geometricForm_geometricRepresentation]
    ring
  have hrhs : CoxeterMatrix.geometricForm M (xv χ (Rphi χ e)) (xv χ (Rphi χ f)) =
      (ε_p * ε_q) * CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) := by
    by_cases hp_top : χ.order ≤ p
    · have hRe : xv χ (Rphi χ e) = -xv χ e := by
        rw [Rphi_eq_neg_of_ge_order cs hM χ hep hp_top hp, F48.XApi.xv_neg cs χ e]
      have hεp : ε_p = -1 := ite_true_of hp_top
      by_cases hq_top : χ.order ≤ q
      · have hRf : xv χ (Rphi χ f) = -xv χ f := by
          rw [Rphi_eq_neg_of_ge_order cs hM χ hfq hq_top hq, F48.XApi.xv_neg cs χ f]
        have hεq : ε_q = -1 := ite_true_of hq_top
        rw [hRe, hRf, hεp, hεq]
        simp only [map_neg, LinearMap.neg_apply]
        ring
      · have hRf : xv χ (Rphi χ f) = xv χ f - f := by
          rw [Rphi_eq_cox_of_lt_order cs hM χ hfq (by omega), F48.XApi.xv_cox cs χ f]
          calc
            CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f)
                = xv χ f - (xv χ f - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ f)) := by
                  ext j; simp only [Finsupp.sub_apply]; ring
            _ = xv χ f - f := by rw [F48.XApi.xv_spec cs χ f]
        have hεq : ε_q = 1 := ite_false_of_not hq_top
        have hzero : CoxeterMatrix.geometricForm M (xv χ e) f = 0 :=
          hEC e f he hf hef p q hp (by omega) hep hfq
        rw [hRe, hRf, hεp, hεq]
        simp only [map_neg, map_sub, LinearMap.neg_apply, hzero]
        ring
    · have hεp : ε_p = 1 := ite_false_of_not hp_top
      by_cases hq_top : χ.order ≤ q
      · have hRe : xv χ (Rphi χ e) = xv χ e - e := by
          rw [Rphi_eq_cox_of_lt_order cs hM χ hep (by omega), F48.XApi.xv_cox cs χ e]
          calc
            CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ e)
                = xv χ e - (xv χ e - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ e)) := by
                  ext j; simp only [Finsupp.sub_apply]; ring
            _ = xv χ e - e := by rw [F48.XApi.xv_spec cs χ e]
        have hRf : xv χ (Rphi χ f) = -xv χ f := by
          rw [Rphi_eq_neg_of_ge_order cs hM χ hfq hq_top hq, F48.XApi.xv_neg cs χ f]
        have hεq : ε_q = -1 := ite_true_of hq_top
        have hfe : Compat χ f e := ((F49.compat_c1 cs χ).1 e he f hf).mp hef
        have hzero : CoxeterMatrix.geometricForm M e (xv χ f) = 0 := by
          rw [F16.Glue.geometricForm_comm]
          exact hEC f e hf he hfe q p hq (by omega) hfq hep
        rw [hRe, hRf, hεp, hεq]
        simp only [map_neg, map_sub, LinearMap.sub_apply, hzero]
        ring
      · have hεq : ε_q = 1 := ite_false_of_not hq_top
        rw [Rphi_eq_cox_of_lt_order cs hM χ hep (by omega),
          Rphi_eq_cox_of_lt_order cs hM χ hfq (by omega),
          F48.XApi.xv_cox cs χ e, F48.XApi.xv_cox cs χ f,
          F16.Glue.geometricForm_geometricRepresentation, hεp, hεq]
        ring
  have hsq : (ε_p * ε_q) * (ε_p * ε_q) = 1 := by
    simp only [ε_p, ε_q]
    split_ifs <;> ring
  rw [hlhs, hrhs]
  constructor
  · intro h
    rw [h]
  · intro h
    calc
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f)
          = 1 * CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) :=
            (one_mul _).symm
      _ = ((ε_p * ε_q) * (ε_p * ε_q)) *
            CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) := by
          rw [hsq]
      _ = (ε_p * ε_q) * ((ε_p * ε_q) *
            CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f)) :=
          mul_assoc _ _ _
      _ = (ε_p * ε_q) * ((ε_p * ε_q) * CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)) := by
          rw [h]
      _ = ((ε_p * ε_q) * (ε_p * ε_q)) * CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) :=
          (mul_assoc _ _ _).symm
      _ = 1 * CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) := by rw [hsq]
      _ = CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) := one_mul _

end Rotation

end HXT92
