/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step48.RootApi

@[expose] public section

/-!
# On an adjacent sheet the vectors are the labels

HAND PROOF. Notation: `c` is the product of the two colour classes, `x_a - c x_a = a`, `y(C, b)` is
the label of `b` relative to the cluster `C`, and `δ = 1` if the level of `b` is at most the level
of `a` minus `2`, else `δ = 0`. The hypothesis `hMIX` says that `(a, g x_a)` and `(b, g' x_b)` are
adjacent exactly if one `u ∈ W` sends `x_a` to `g x_a` and `c^δ x_b` to `g' x_b`. The facts on
levels and the two rules for the chain of a cluster are hypotheses also.

(1) `baseAdjacent_of_mix`: `u = 1` shows that `x_a` is adjacent to `x_b` if `δ = 0` and to `c x_b`
if `δ = 1`.

(2) `inner_of_mixedAdj`: if `(a, x_a)` and `(b, r x_b)` are adjacent, then `Q(x_a, r x_b) = Q(u x_a,
u c^δ x_b) = Q(x_a, c^δ x_b)`.

(3) `inner_labelY`: for `a ∈ C` also `Q(x_a, y(C, b)) = Q(x_a, c^δ x_b)`. For `δ = 1` the level of
`a` is above the chain product `U`, which then fixes `x_a`, and `U y(C, b) = c x_b`. For `δ = 0` the
element that defines the label fixes `x_a`.

(4) `sheet_label`: if each `(b, r x_b)`, `b ∈ C'`, is adjacent to each `(a, x_a)`, `a ∈ C`, then `r
x_b - y(C, b)` is orthogonal to all `x_a`, `a ∈ C`, by (2) and (3). These vectors span, and the form
is positive definite, so the difference is `0`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT80

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def absDk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (v w : CPFVtx B) : ℕ :=
  min (k w.root + 1 - k v.root).val (2 * (χ.order + 2) - (k w.root + 1 - k v.root).val)

def mixedAdj [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v w : CPFVtx B) : Prop :=
  ∃ (g : W) (i j : B) (t s : ℝ), 0 < t ∧ 0 < s ∧
    CoxeterSystem.geometricRepresentation cs g v.pt = t • ω i ∧
    CoxeterSystem.geometricRepresentation cs g w.pt =
      s • CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k v w - 2)) (ω j)

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

def SheetAdj [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (C C' : Finset (B →₀ ℝ)) (r : W) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C', mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, CoxeterSystem.geometricRepresentation cs r (xv χ b)⟩

end Xi

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

end Witness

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

def ClusterSpans [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) = ⊤

end Inputs

section Inputs2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def BaseAdjacent [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ χ.order + 1 → a ∈ lev χ p → b ∈ lev χ q →
    (p ≤ q + 1 → mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, xv χ b⟩) ∧
      (q + 2 ≤ p → mixedAdj cs χ ω k ⟨a, xv χ a⟩
        ⟨b, CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)⟩)

end Inputs2

section Sheets

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_aPos_of_isCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    {χ : Bicolouring cs} {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a : B →₀ ℝ}
    (ha : a ∈ C) : a ∈ aPos cs := by
  unfold IsCluster at hC
  classical
  have hsub : C ⊆ aPos cs := by
    have hg : C ∈ gammaC χ := hC.1
    unfold gammaC at hg
    rw [Finset.mem_filter, Finset.mem_powerset] at hg
    exact hg.1
  exact hsub ha

theorem baseAdjacent_of_mix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (hMIX : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      (mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
          ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
        ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
            CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          CoxeterSystem.geometricRepresentation cs u
              (CoxeterSystem.geometricRepresentation cs
                ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
            CoxeterSystem.geometricRepresentation cs g' (xv χ b))) :
    BaseAdjacent cs χ ω k := by
  intro a ha b hb p q hp hq hap hbq
  have hia : levIdx χ a = p := hLEV hp hap
  have hib : levIdx χ b = q := hLEV hq hbq
  constructor
  · intro hpq
    have hne : ¬ levIdx χ b + 2 ≤ levIdx χ a := by
      rw [hia, hib]
      omega
    have hiff := hMIX ha hb 1 1
    simp only [F16.Glue.geometricRepresentation_one_apply] at hiff
    refine hiff.2 ⟨1, F16.Glue.geometricRepresentation_one_apply cs (xv χ a), ?_⟩
    rw [ite_eq_right hne, pow_zero, F16.Glue.geometricRepresentation_one_apply,
      F16.Glue.geometricRepresentation_one_apply]
  · intro hpq
    have hle : levIdx χ b + 2 ≤ levIdx χ a := by
      rw [hia, hib]
      exact hpq
    have hiff := hMIX ha hb 1 (χ.prod true * χ.prod false)
    simp only [F16.Glue.geometricRepresentation_one_apply] at hiff
    refine hiff.2 ⟨1, F16.Glue.geometricRepresentation_one_apply cs (xv χ a), ?_⟩
    rw [ite_eq_left hle, pow_one, F16.Glue.geometricRepresentation_one_apply]

/-- LEMMA 3 (iii), THE METRIC FORM, at `g = 1` (= `form_sheet` from `hMIX`): on an adjacent pair
`(a, x_a) ~ (b, σ(r) x_b)` the inner product is `B(x_a, σ(c^e) x_b)`. -/
theorem inner_of_mixedAdj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hMIX : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      (mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
          ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
        ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
            CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          CoxeterSystem.geometricRepresentation cs u
              (CoxeterSystem.geometricRepresentation cs
                ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
            CoxeterSystem.geometricRepresentation cs g' (xv χ b)))
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (r : W)
    (hab : mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, CoxeterSystem.geometricRepresentation cs r (xv χ b)⟩) :
    CoxeterMatrix.geometricForm M (xv χ a) (CoxeterSystem.geometricRepresentation cs r (xv χ b)) =
      CoxeterMatrix.geometricForm M (xv χ a)
        (CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) := by
  have hiff := hMIX ha hb 1 r
  simp only [F16.Glue.geometricRepresentation_one_apply] at hiff
  obtain ⟨u, hu1, hu2⟩ := hiff.1 hab
  have hpres :=
    F16.Glue.geometricForm_geometricRepresentation cs u (xv χ a)
      (CoxeterSystem.geometricRepresentation cs
        ((χ.prod true * χ.prod false) ^
          (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b))
  rw [hu1, hu2] at hpres
  exact hpres

theorem inner_labelY [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hCFL : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a)
    (hCFH : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {a : B →₀ ℝ} (ha : a ∈ C) (b : B →₀ ℝ) (p : ℕ) :
    CoxeterMatrix.geometricForm M (xv χ a) (labelY cs χ C p b) =
      CoxeterMatrix.geometricForm M (xv χ a)
        (CoxeterSystem.geometricRepresentation cs
          ((χ.prod true * χ.prod false) ^ (if p + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) := by
  have haP : a ∈ aPos cs := mem_aPos_of_isCluster hC ha
  obtain ⟨hq, hlev⟩ := hSPEC haP
  by_cases hle : p + 2 ≤ levIdx χ a
  · have hfix := hCFH C hC a ha (levIdx χ a) (p + 1) hq (by omega) hlev
    rw [labelY, chainV, F16.Glue.geometricRepresentation_mul_apply, ite_eq_left hle, pow_one]
    have hpres :=
      F16.Glue.geometricForm_geometricRepresentation cs (chainU χ C (p + 1)) (xv χ a)
        (CoxeterSystem.geometricRepresentation cs (chainU χ C (p + 1))⁻¹
          (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)))
    rw [hfix, F16.Glue.geometricRepresentation_apply_inv_apply] at hpres
    exact hpres.symm
  · have hfix := hCFL C hC a ha (levIdx χ a) (p + 1) hq (by omega) hlev
    rw [labelY, ite_eq_right hle, pow_zero, F16.Glue.geometricRepresentation_one_apply]
    have hpres :=
      F16.Glue.geometricForm_geometricRepresentation cs (chainV χ C (p + 1)) (xv χ a) (xv χ b)
    rw [hfix] at hpres
    exact hpres

theorem sheet_label [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (hMIX : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      (mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
          ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
        ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
            CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          CoxeterSystem.geometricRepresentation cs u
              (CoxeterSystem.geometricRepresentation cs
                ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
            CoxeterSystem.geometricRepresentation cs g' (xv χ b)))
    (hCFL : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a)
    (hCFH : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a)
    (hCS : ClusterSpans χ) (C C' : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (hC' : IsCluster χ C') (r : W)
    (hr : SheetAdj cs χ ω k C C' r) :
    ∀ b ∈ C', ∀ p : ℕ, p ≤ χ.order + 1 → b ∈ lev χ p →
      CoxeterSystem.geometricRepresentation cs r (xv χ b) = labelY cs χ C p b := by
  intro b hb p hp hbLev
  have hbP : b ∈ aPos cs := mem_aPos_of_isCluster hC' hb
  have hidx : levIdx χ b = p := hLEV hp hbLev
  let diff : B →₀ ℝ :=
    CoxeterSystem.geometricRepresentation cs r (xv χ b) - labelY cs χ C p b
  have horth : ∀ a ∈ C, CoxeterMatrix.geometricForm M (xv χ a) diff = 0 := by
    intro a ha
    have haP : a ∈ aPos cs := mem_aPos_of_isCluster hC ha
    have h1 := inner_of_mixedAdj cs χ ω k hMIX haP hbP r (hr a ha b hb)
    have h2 := inner_labelY cs χ hSPEC hCFL hCFH C hC ha b p
    rw [hidx] at h1
    change CoxeterMatrix.geometricForm M (xv χ a)
      (CoxeterSystem.geometricRepresentation cs r (xv χ b) - labelY cs χ C p b) = 0
    rw [LinearMap.map_sub, h1, h2, sub_self]
  have hz : diff ∈ Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) := by
    rw [hCS C hC]
    exact Submodule.mem_top
  have hzero : CoxeterMatrix.geometricForm M diff diff = 0 := by
    refine Submodule.span_induction
      (p := fun x _ => CoxeterMatrix.geometricForm M x diff = 0)
      (mem := fun y hy => by
        obtain ⟨a, ha, rfl⟩ := hy
        exact horth a ha)
      (zero := by
        rw [LinearMap.map_zero]
        exact LinearMap.zero_apply diff)
      (add := fun x y _ _ hpx hpy => by
        rw [LinearMap.map_add, LinearMap.add_apply, hpx, hpy, add_zero])
      (smul := fun t x _ hpx => by
        rw [LinearMap.map_smul, LinearMap.smul_apply, hpx, smul_zero])
      hz
  have hdz : diff = 0 := by
    by_contra hne
    have hpos := F16.Glue.geometricForm_pos cs diff hne
    rw [hzero] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  change CoxeterSystem.geometricRepresentation cs r (xv χ b) - labelY cs χ C p b = 0 at hdz
  exact sub_eq_zero.mp hdz

end Sheets

end HXT80
