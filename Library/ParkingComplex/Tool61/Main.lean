/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step72.Lev

@[expose] public section

/-!
# One group element that carries the labels of a cluster, from the Gram identity

HAND PROOF. Notation: `c` is the product of the two colour classes, `x_a` (`xv χ a`) is the vector
with `x_a - c x_a = a`, `Q` is the geometric form, and `y(C, b) = v_C(p + 1) x_b` (`labelY`) is the
label of a root `b` of level `p` relative to the cluster `C`. The hypotheses are: the labels of the
roots of `C` itself are `x_b`; for each `b ∈ C` some `t ∈ W` fixes all `x_a`, `a ∈ C`, `a ≠ b`, and
moves `x_b`; two clusters are joined by flips; the vectors `x_a`, `a ∈ C`, span; and `Q(y(C, e),
y(C, f)) = Q(x_e, x_f)` for compatible `e`, `f` (the Gram identity).

(1) `two_ridge_choices`: let `z` have the same products with `x_a`, `a ∈ C`, `a ≠ b`, as `x_b`, and
the same length. Put `w = t x_b - x_b` and `d = z - x_b`. Both are orthogonal to all `x_a` with `a ≠
b`. As the `x_a` span and `Q` is positive definite, a vector orthogonal to all `x_a` is `0`
(`zero_of_pairings`), so `d = κ w`. The two length conditions `Q(x_b + w, x_b + w) = Q(x_b, x_b)`
and `Q(z, z) = Q(x_b, x_b)` give `κ (κ - 1) Q(w, w) = 0`. So `z = x_b` or `z = t x_b`.

(2) `labelSheet_of_gram`: for clusters `C`, `C'` there is `r ∈ W` with `r x_b = y(C, b)` for all `b
∈ C'`. Induction on a path of flips from `C`. For `C' = C` take `r = 1`. For a flip from `D` to `E`
with the new root `b`, let `r` be the element for `D` and `z = r⁻¹ y(C, b)`. By the Gram identity
`z` satisfies the conditions of (1) in `E`. If `z = x_b`, keep `r`; if `z = t x_b`, take `r t`.

(3) `oneSheet_of_gram`: if each label `y(C, b)` is adjacent to each `x_a`, `a ∈ C`, then the sheet
of `C` and the translate by `r` of the sheet of `C'` are completely adjacent.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT61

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

section Gram

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def GramLabel [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ e ∈ aPos cs, ∀ f ∈ aPos cs, Compat χ e f →
    ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ χ.order + 1 → e ∈ lev χ p → f ∈ lev χ q →
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

end Gram

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def LabelsAdjacent [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ b ∈ aPos cs, ∀ p : ℕ, p ≤ χ.order + 1 → b ∈ lev χ p →
    ∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, labelY cs χ C p b⟩

def LabelsOfCluster [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ b ∈ C, ∀ p : ℕ, p ≤ χ.order + 1 → b ∈ lev χ p →
    labelY cs χ C p b = xv χ b

def RidgeReflection [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ b ∈ C, ∃ t : W,
    (∀ b' ∈ C, b' ≠ b → CoxeterSystem.geometricRepresentation cs t (xv χ b') = xv χ b') ∧
      CoxeterSystem.geometricRepresentation cs t (xv χ b) ≠ xv χ b

open Classical in
/-- Two clusters differ by a FLIP: exactly one root leaves and exactly one enters. -/
def IsFlip [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (D D' : Finset (B →₀ ℝ)) : Prop :=
  IsCluster χ D ∧ IsCluster χ D' ∧ (D \ D').card = 1 ∧ (D' \ D).card = 1

def FlipConnected [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C C' : Finset (B →₀ ℝ), IsCluster χ C → IsCluster χ C' → Relation.ReflTransGen (IsFlip χ) C C'

def ClusterSpans [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) = ⊤

end Inputs

section Sheets

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma zero_of_pairings [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hCS : ClusterSpans χ) (D : Finset (B →₀ ℝ)) (hD : IsCluster χ D)
    (z : B →₀ ℝ) (hz : ∀ b ∈ D, CoxeterMatrix.geometricForm M z (xv χ b) = 0) : z = 0 := by
  have hl : CoxeterMatrix.geometricForm M z = 0 := by
    apply LinearMap.ext_on (hCS D hD)
    rintro x ⟨b, hb, rfl⟩
    exact hz b hb
  by_contra hn
  have hp := Glue.geometricForm_pos cs z hn
  have he := DFunLike.congr_fun hl z
  change CoxeterMatrix.geometricForm M z z = 0 at he
  linarith

lemma two_ridge_choices [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hCS : ClusterSpans χ) (D : Finset (B →₀ ℝ)) (hD : IsCluster χ D)
    (b : B →₀ ℝ) (hb : b ∈ D) (t : W)
    (ht : ∀ a ∈ D, a ≠ b → CoxeterSystem.geometricRepresentation cs t (xv χ a) = xv χ a)
    (htb : CoxeterSystem.geometricRepresentation cs t (xv χ b) ≠ xv χ b)
    (z : B →₀ ℝ)
    (hz : ∀ a ∈ D, a ≠ b → CoxeterMatrix.geometricForm M z (xv χ a) =
      CoxeterMatrix.geometricForm M (xv χ b) (xv χ a))
    (hzn : CoxeterMatrix.geometricForm M z z = CoxeterMatrix.geometricForm M (xv χ b) (xv χ b)) :
    z = xv χ b ∨ z = CoxeterSystem.geometricRepresentation cs t (xv χ b) := by
  let x := xv χ b
  let w := CoxeterSystem.geometricRepresentation cs t x - x
  let d := z - x
  let Q := CoxeterMatrix.geometricForm M
  have hw (a : B →₀ ℝ) (ha : a ∈ D) (hab : a ≠ b) : Q w (xv χ a) = 0 := by
    have hh := Glue.geometricForm_geometricRepresentation cs t x (xv χ a)
    rw [ht a ha hab] at hh
    dsimp [Q, w]
    rw [map_sub, LinearMap.sub_apply, hh, sub_self]
  have hd (a : B →₀ ℝ) (ha : a ∈ D) (hab : a ≠ b) : Q d (xv χ a) = 0 := by
    dsimp [Q, d, x]
    rw [map_sub, LinearMap.sub_apply, hz a ha hab, sub_self]
  have hwne : w ≠ 0 := sub_ne_zero.mpr htb
  have hww : 0 < Q w w := Glue.geometricForm_pos cs w hwne
  have htw : CoxeterSystem.geometricRepresentation cs t x = x + w := by
    dsimp [w]
    abel
  have hsym : Q w x = Q x w := Glue.geometricForm_comm _ _
  have hnw : 2 * Q x w + Q w w = 0 := by
    have hh := Glue.geometricForm_geometricRepresentation cs t x x
    rw [htw] at hh
    change Q (x + w) (x + w) = Q x x at hh
    simp only [map_add, LinearMap.add_apply] at hh
    linarith
  have hwx : Q w x ≠ 0 := by intro hh; linarith
  have hline : (Q w x) • d - (Q d x) • w = 0 := by
    apply zero_of_pairings cs χ hCS D hD
    intro a ha
    change Q ((Q w x) • d - (Q d x) • w) (xv χ a) = 0
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst a
      change Q w x * Q d x - Q d x * Q w x = 0
      ring
    · rw [hd a ha hab, hw a ha hab]
      ring
  let κ := Q d x / Q w x
  have hdκ : d = κ • w := by
    have hh := congrArg (fun y : B →₀ ℝ => (Q w x)⁻¹ • y) (sub_eq_zero.mp hline)
    simpa only [smul_smul, inv_mul_cancel₀ hwx, one_smul, κ, div_eq_mul_inv, mul_comm] using hh
  have hzκ : z = x + κ • w := by rw [← hdκ]; dsimp [d]; abel
  have hnz : 2 * κ * Q x w + κ * κ * Q w w = 0 := by
    change Q z z = Q x x at hzn
    rw [hzκ] at hzn
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hzn
    rw [hsym] at hzn
    nlinarith
  have hpoly : κ * (κ - 1) * Q w w = 0 := by
    have hh := congrArg (fun r : ℝ => κ * r) hnw
    nlinarith
  have hk := (mul_eq_zero.mp hpoly).resolve_right (ne_of_gt hww)
  rcases mul_eq_zero.mp hk with hk | hk
  · left
    simpa only [hk, zero_smul, add_zero] using hzκ
  · right
    have hk1 : κ = 1 := by linarith
    rw [hk1, one_smul, ← htw] at hzκ
    exact hzκ

theorem labelSheet_of_gram [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hLC : LabelsOfCluster cs χ) (hRR : RidgeReflection cs χ) (hFC : FlipConnected χ)
    (hCS : ClusterSpans χ) (hG : GramLabel cs χ) (C C' : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (hC' : IsCluster χ C') :
    ∃ r : W, ∀ b ∈ C', ∀ p : ℕ, p ≤ χ.order + 1 → b ∈ lev χ p →
      CoxeterSystem.geometricRepresentation cs r (xv χ b) = labelY cs χ C p b := by
  classical
  have hpath := hFC C C' hC hC'
  induction hpath with
  | refl =>
    refine ⟨1, ?_⟩
    intro b hb p hp hbp
    rw [Glue.geometricRepresentation_one_apply, hLC C hC b hb p hp hbp]
  | @tail D E hpath hflip ih =>
    obtain ⟨hD, hE, _, hcard⟩ := hflip
    obtain ⟨r, hr⟩ := ih hD
    obtain ⟨b, hnew⟩ := Finset.card_eq_one.mp hcard
    have hbE : b ∈ E := (Finset.mem_sdiff.mp (show b ∈ E \ D by rw [hnew]; simp)).1
    have hcommon (a : B →₀ ℝ) (ha : a ∈ E) (hab : a ≠ b) : a ∈ D := by
      by_contra hn
      have hh : a ∈ E \ D := Finset.mem_sdiff.mpr ⟨ha, hn⟩
      rw [hnew, Finset.mem_singleton] at hh
      exact hab hh
    have hlevels := (F72.Rot.levelsL1_of cs hM χ).2.1
    have hbPos := ((F16.CpfApi.mem_gammaC_iff χ _).mp hE.1).1 hbE
    obtain ⟨p, ⟨hp, hbp⟩, _⟩ := hlevels b hbPos
    obtain ⟨t, ht, htb⟩ := hRR E hE b hbE
    let z := CoxeterSystem.geometricRepresentation cs r⁻¹ (labelY cs χ C p b)
    have hzrep : CoxeterSystem.geometricRepresentation cs r z = labelY cs χ C p b :=
      Glue.geometricRepresentation_apply_inv_apply cs r _
    have hz (a : B →₀ ℝ) (ha : a ∈ E) (hab : a ≠ b) :
        CoxeterMatrix.geometricForm M z (xv χ a) =
          CoxeterMatrix.geometricForm M (xv χ b) (xv χ a) := by
      have haPos := ((F16.CpfApi.mem_gammaC_iff χ _).mp hE.1).1 ha
      obtain ⟨q, ⟨hq, haq⟩, _⟩ := hlevels a haPos
      have hcompat := ((F16.CpfApi.mem_gammaC_iff χ _).mp hE.1).2 b hbE a ha hab.symm
      calc
        _ = CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs r z)
            (CoxeterSystem.geometricRepresentation cs r (xv χ a)) :=
          (Glue.geometricForm_geometricRepresentation cs r z (xv χ a)).symm
        _ = CoxeterMatrix.geometricForm M (labelY cs χ C p b) (labelY cs χ C q a) := by
          rw [hzrep, hr a (hcommon a ha hab) q hq haq]
        _ = _ := hG C hC b hbPos a haPos hcompat p q hp hq hbp haq
    have hzn : CoxeterMatrix.geometricForm M z z =
        CoxeterMatrix.geometricForm M (xv χ b) (xv χ b) := by
      dsimp [z, labelY]
      rw [Glue.geometricForm_geometricRepresentation, Glue.geometricForm_geometricRepresentation]
    rcases two_ridge_choices cs χ hCS E hE b hbE t ht htb z hz hzn with hz | hz
    · refine ⟨r, ?_⟩
      intro a ha q hq haq
      by_cases hab : a = b
      · subst a
        have hqp := F72.Lev.lev_unique cs hM χ haq hbp hq hp
        subst q
        rwa [hz] at hzrep
      · exact hr a (hcommon a ha hab) q hq haq
    · refine ⟨r * t, ?_⟩
      intro a ha q hq haq
      rw [Glue.geometricRepresentation_mul_apply]
      by_cases hab : a = b
      · subst a
        have hqp := F72.Lev.lev_unique cs hM χ haq hbp hq hp
        subst q
        rwa [hz] at hzrep
      · rw [ht a ha hab]
        exact hr a (hcommon a ha hab) q hq haq

theorem oneSheet_of_gram [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hLA : LabelsAdjacent cs χ ω k) (hLC : LabelsOfCluster cs χ) (hRR : RidgeReflection cs χ)
    (hFC : FlipConnected χ) (hCS : ClusterSpans χ) (hG : GramLabel cs χ) (C C' : Finset (B →₀ ℝ))
    (hC : IsCluster χ C) (hC' : IsCluster χ C') :
    ∃ r : W, SheetAdj cs χ ω k C C' r := by
  obtain ⟨r, hr⟩ := labelSheet_of_gram cs hM χ hLC hRR hFC hCS hG C C' hC hC'
  refine ⟨r, ?_⟩
  intro a ha b hb
  have hbPos := ((F16.CpfApi.mem_gammaC_iff χ _).mp hC'.1).1 hb
  obtain ⟨p, ⟨hp, hbp⟩, _⟩ := (F72.Rot.levelsL1_of cs hM χ).2.1 b hbPos
  rw [hr b hb p hp hbp]
  exact hLA C hC b hbPos p hp hbp a ha

end Sheets

end HXT61
