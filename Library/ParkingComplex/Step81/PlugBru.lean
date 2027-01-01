/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step81.Basic
public import Library.ParkingComplex.Tool84.Main
public import Library.ParkingComplex.Tool85.Main
public import Library.ParkingComplex.Tool86.Main
public import Library.ParkingComplex.Tool87.Main
public import Library.ParkingComplex.Tool88.Main
public import Library.ParkingComplex.Tool89.Main

@[expose] public section

/-!
# Levels, words and windows, in one notation

HAND PROOF. Some earlier files have their own copies of the definitions of the elements `g_k` (products of blocks of alternating colours), the roots
`g_k α_t` at the positions of the word, and the words and products of the letters that are not in a set `C`. The file proves that the copies are
equal: for `g_k` by induction on `k`, and then for the other definitions by replacing equal parts. With this it restates six groups of theorems: the
levels are the roots at the positions, with formulas for the products `B`; the product of the remaining letters lies between two products of blocks in
the Bruhat order; double cosets are convex; the identity for the endpoints of a window; the equality of the values in a window and its use for the
products of labels; the inverse keeps the Bruhat order, and the stabiliser of a fundamental weight is a parabolic subgroup.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F81.PlugBru

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Bridge

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem gLev_eq84 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) :
    HXT84.gLev χ k = F81.gLev χ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [HXT84.gLev, F81.gLev, ih]

theorem posRoot_eq84 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT84.posRoot cs χ = F81.posRoot cs χ := by
  funext k t
  unfold HXT84.posRoot F81.posRoot
  rw [gLev_eq84 χ k]

theorem keptWord_eq84 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT84.keptWord cs χ = F81.keptWord cs χ := by
  funext C i j
  unfold HXT84.keptWord HXT84.keptLetters
  rewrite [posRoot_eq84]
  rfl

theorem keptProd_eq84 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT84.keptProd cs χ = F81.keptProd cs χ := by
  funext C i j
  unfold HXT84.keptProd
  rewrite [keptWord_eq84]
  rfl

theorem gLev_eq85 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) :
    HXT85.gLev χ k = F81.gLev χ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [HXT85.gLev, F81.gLev, ih]

theorem posRoot_eq85 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT85.posRoot cs χ = F81.posRoot cs χ := by
  funext k t
  unfold HXT85.posRoot F81.posRoot
  rw [gLev_eq85 χ k]

theorem keptWord_eq85 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT85.keptWord cs χ = F81.keptWord cs χ := by
  funext C i j
  unfold HXT85.keptWord HXT85.keptLetters
  rewrite [posRoot_eq85]
  rfl

theorem keptProd_eq85 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT85.keptProd cs χ = F81.keptProd cs χ := by
  funext C i j
  unfold HXT85.keptProd
  rewrite [keptWord_eq85]
  rfl

theorem clusterIsFacet_eq85 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT85.ClusterIsFacet cs χ = F81.ClusterIsFacet cs χ := by
  unfold HXT85.ClusterIsFacet
  rewrite [keptWord_eq85]
  rfl

theorem gLev_eq88 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) :
    HXT88.gLev χ k = F81.gLev χ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [HXT88.gLev, F81.gLev, ih]

theorem posRoot_eq88 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT88.posRoot cs χ = F81.posRoot cs χ := by
  funext k t
  unfold HXT88.posRoot F81.posRoot
  rw [gLev_eq88 χ k]

theorem keptWord_eq88 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT88.keptWord cs χ = F81.keptWord cs χ := by
  funext C i j
  unfold HXT88.keptWord HXT88.keptLetters
  rewrite [posRoot_eq88]
  rfl

theorem keptProd_eq88 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT88.keptProd cs χ = F81.keptProd cs χ := by
  funext C i j
  unfold HXT88.keptProd
  rewrite [keptWord_eq88]
  rfl

theorem clusterIsFacet_eq88 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT88.ClusterIsFacet cs χ = F81.ClusterIsFacet cs χ := by
  unfold HXT88.ClusterIsFacet
  rewrite [keptWord_eq88]
  rfl

theorem intervalUpper_eq88 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT88.IntervalUpper cs χ = F81.IntervalUpper cs χ := by
  unfold HXT88.IntervalUpper
  rewrite [keptProd_eq88]
  rfl

theorem intervalLower_eq88 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT88.IntervalLower cs χ = F81.IntervalLower cs χ := by
  unfold HXT88.IntervalLower
  rewrite [clusterIsFacet_eq88, keptProd_eq88]
  rfl

theorem windowEuler_eq88 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) : HXT88.WindowEuler cs χ ω = F81.WindowEuler cs χ ω := by
  unfold HXT88.WindowEuler
  rewrite [keptProd_eq88]
  rfl

theorem typeLev_eq88 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    HXT88.TypeLev cs χ = F81.TypeLev cs χ := by
  unfold HXT88.TypeLev
  rewrite [posRoot_eq88]
  rfl

theorem typeLabelForm_eq88 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : HXT88.TypeLabelForm cs χ ω = F81.TypeLabelForm cs χ ω := by
  unfold HXT88.TypeLabelForm
  rewrite [posRoot_eq88, keptProd_eq88]
  rfl

theorem typeXForm_eq88 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : HXT88.TypeXForm cs χ ω = F81.TypeXForm cs χ ω := by
  unfold HXT88.TypeXForm
  rewrite [posRoot_eq88]
  rfl

theorem typeEuler_eq88 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : HXT88.TypeEuler cs χ ω = F81.TypeEuler cs χ ω := by
  unfold HXT88.TypeEuler
  rewrite [posRoot_eq88]
  rfl

end Bridge

theorem hx84 : HX84 := by
  unfold HX84 T84_lev_iff_posRoot T84_form_labelY_posRoot T84_form_xv_posRoot T84_form_xv_posRoot_root
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  · intro B W _ M _ _ cs hM χ p hp b
    have h := HXT84.lev_iff_posRoot cs hM χ hp b
    rewrite [posRoot_eq84] at h
    exact h
  · intro B W _ M _ _ _ cs hM χ ω hω C p q hqp hp te tf hte htf
    have h := HXT84.form_labelY_posRoot cs hM χ ω hω C hqp hp hte htf
    rewrite [posRoot_eq84, keptProd_eq84] at h
    exact h
  · intro B W _ M _ _ _ cs χ ω hω p q hqp te tf hte htf
    have h := HXT84.form_xv_posRoot cs χ ω hω hqp hte htf
    rewrite [posRoot_eq84] at h
    exact h
  · intro B W _ M _ _ _ cs χ ω hω p q hqp te tf hte
    have h := HXT84.form_xv_posRoot_root cs χ ω hω hqp tf hte
    rewrite [posRoot_eq84] at h
    exact h

theorem hx85 : HX85 := by
  unfold HX85 T85_kept_le_rho T85_rho_le_kept
  refine And.intro ?_ ?_
  · intro B W _ M _ _ cs χ hN3 C j k hk
    have h := HXT85.kept_le_rho cs χ hN3 C hk
    rewrite [keptProd_eq85] at h
    exact h
  · intro B W _ M _ _ cs χ hN1 hN3 hInv hW0 C hC j k h2 hk htop
    rewrite [← clusterIsFacet_eq85] at hN1
    have h := HXT85.rho_le_kept cs χ hN1 hN3 hInv hW0 C hC h2 hk htop
    rewrite [keptProd_eq85] at h
    exact h

theorem hx86 : HX86 := by
  unfold HX86 T86_dcoset_convex
  intro B W _ M cs hInv hMono hUniq I J x a b y ha hb hay hyb
  exact HXT86.dcoset_convex cs hInv hMono hUniq I J ha hb hay hyb

theorem hx87 : HX87 := by
  unfold HX87 T87_endpoint_identity T87_endpoints_dcoset
  refine And.intro ?_ ?_
  · intro B W _ M _ _ cs χ ω hω j k h2 tp htp tq
    exact HXT87.endpoint_identity cs χ ω hω h2 htp tq
  · intro B W _ M _ cs χ ω hN4 j k h2 tp htp tq hE
    exact HXT87.endpoints_dcoset cs χ ω hN4 h2 htp tq hE

theorem hx88 : HX88 := by
  unfold HX88 T88_window_euler T88_g2Middle_of_window
  refine And.intro ?_ ?_
  · intro B W _ M _ _ cs χ ω hN1 hInv hW0 hMono hUniq hN3 hN4 hUp hLo hCv hEnd
    rewrite [← clusterIsFacet_eq88] at hN1
    rewrite [← intervalUpper_eq88] at hUp
    rewrite [← intervalLower_eq88] at hLo
    rewrite [← windowEuler_eq88]
    exact HXT88.window_euler cs χ ω hN1 hInv hW0 hMono hUniq hN3 hN4 hUp hLo hCv hEnd
  · intro B W _ M _ _ _ cs hM χ ω hω hLev hLab hX hEu hFX hWE
    rewrite [← typeLev_eq88] at hLev
    rewrite [← typeLabelForm_eq88] at hLab
    rewrite [← typeXForm_eq88] at hX
    rewrite [← typeEuler_eq88] at hEu
    rewrite [← windowEuler_eq88] at hWE
    exact HXT88.g2Middle_of_window cs hM χ ω hω hLev hLab hX hEu hFX hWE

theorem hx89 : HX89 := by
  unfold HX89 T89_bruhatInv T89_stabOmega_of_fundamental
  refine And.intro ?_ ?_
  · intro B W _ M cs
    exact HXT89.bruhatInv cs
  · intro B W _ M _ _ cs ω hω
    exact HXT89.stabOmega_of_fundamental cs ω hω

end F81.PlugBru
