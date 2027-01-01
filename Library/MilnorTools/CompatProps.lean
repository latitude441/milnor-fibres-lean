/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ForkAltProdZero
public import Library.MilnorTools.SignFan
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.FiniteOfFan
public import Library.ParkingComplex.Tool5.Main
public import Mathlib
public import Library.ParkingComplex.Step75.Basic
public import Library.ParkingComplex.Tool6.Main
public import Library.ParkingComplex.Tool8.Main
public import Library.ParkingComplex.Tool11.Main
public import Library.ParkingComplex.Tool12.Main
public import Library.ParkingComplex.Tool13.Main
public import Library.ParkingComplex.Tool14.Main
public import Library.ParkingComplex.Tool15.Main
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step37.Glue
public import Library.ParkingComplex.Tool22.Main
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Library.ParkingComplex.Step18.RkPiece
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step56.Base
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step56.Rot
public import Library.ParkingComplex.Step59.Basic
public import Library.ParkingComplex.Step13.Main
public import Library.ParkingComplex.Step13.Glue
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step47.MainOpt
public import Library.ParkingComplex.Step59.Orb
public import Library.ParkingComplex.Step59.BaseApi
public import Library.ParkingComplex.Step25.Main
public import Mathlib.LinearAlgebra.Trace
public import Library.ParkingComplex.Step59.OppAux
public import Library.ParkingComplex.Tool34.Main
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step43.Main
public import Library.ParkingComplex.Step7.Main
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step1.Main
public import Library.MilnorTools.WeightImageEqIffCosetEq
public import Library.ParkingComplex.Tool38.Main
public import Library.MilnorTools.EndpointOrder
public import Library.MilnorTools.CosNonnegOfNeOne
public import Library.ParkingComplex.Step13.Para
public import Library.MilnorTools.NonnegIff
public import Library.MilnorTools.VertexConeSums
public import Library.MilnorTools.ZpwImageZero

@[expose] public section

/-!
# Labels of places and compatibility

HAND PROOF. Let T be the shift (t, i) ↦ (t + h + 2, i*) of the places.
(1) The powers of T add. They keep the places, the labels (`lab_shf`) and the pairing (d_y, l_x), because T multiplies both d and l by −c (`ip_shf`).
(2) The compatibility relation is a Fomin–Zelevinsky relation, and it is symmetric (`compat_props`).
(3) Let x ≠ y be places with 0 ≤ t_x − t_y ≤ h + 1. Then their labels are different, and the labels are compatible if and only if (d_y, l_x) = 0 (`compat_lab`). By (1) we can shift both places so that y is in the window 0 ≤ t ≤ h + 1. If x is also in the window, use the bijection between the window and the almost positive roots. If not, shift x back once, and change the order of the pair by the exchange law of the pairing and by the symmetry of the relation.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FANJOIN

open F1 F16 F74 FANPLACE

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `st` is the permutation `i ↦ i*` of the nodes: `w₀ α_i = -α_{i*}`. -/
def IsStar (cs : CoxeterSystem M W) (st : B → B) : Prop :=
  ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)

/-- The vector `β(x) = c_0 d_x` of a place `x`. -/
noncomputable def bt (χ : Bicolouring cs) (x : ℤ × B) : B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dd χ x)

/-- The power `σ^m` of the shift `σ(t, i) = (t + h + 2, i*)`: as `i** = i`, the node is `i` for even `m` and `i*` for odd `m`. -/
noncomputable def shf (χ : Bicolouring cs) (st : B → B) (m : ℤ) (x : ℤ × B) : ℤ × B :=
  (x.1 + m * (χ.order + 2), if m % 2 = 0 then x.2 else st x.2)

/-- The number `m` with `x = σ^m x₀`, where `x₀` is the lift of the label of `x` with `0 ≤ t ≤ h + 1`. -/
noncomputable def num (χ : Bicolouring cs) (x : ℤ × B) : ℤ := x.1 / (χ.order + 2)

/-- The almost positive root of the label of the place `x`: `β(x₀)` for the lift `x₀` of the label of `x` with `0 ≤ t ≤ h + 1`. -/
noncomputable def lab (χ : Bicolouring cs) (st : B → B) (x : ℤ × B) : B →₀ ℝ := bt χ (shf χ st (-num χ x) x)

def IsFZ [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : (B →₀ ℝ) → (B →₀ ℝ) → Prop) : Prop :=
  (∀ e : Bool, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b → (C (F49.tauC χ e a) (F49.tauC χ e b) ↔ C a b)) ∧
    ∀ i, ∀ b ∈ aPos cs, b ≠ -simpleRoot i → (C (-simpleRoot i) b ↔ b i = 0)

end Defs

end FANJOIN

namespace FANJOIN

open F1 F16 F74 FANPLACE

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Places

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B} (hst : IsStar cs st)

/-- the shift -/
noncomputable def T (χ : Bicolouring cs) (st : B → B) (x : ℤ × B) : ℤ × B := (x.1 + χ.order + 2, st x.2)

include hst in
theorem stst (i : B) : st (st i) = i := st_inv cs hst i

include hM hst in
theorem pl_T {x : ℤ × B} (hx : Pl χ x) : Pl χ (T cs χ st x) := by
  have := pl_2 cs χ (pl_h cs χ hM hst (t := x.1) (i := x.2) hx)
  exact this

theorem shf_zero (x : ℤ × B) : shf χ st 0 x = x := by unfold shf; simp

include hst in
theorem shf_succ (m : ℤ) (x : ℤ × B) : shf χ st (m + 1) x = T cs χ st (shf χ st m x) := by
  unfold shf T
  refine Prod.ext (by simp only; ring) ?_
  simp only
  by_cases h : m % 2 = 0
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega), stst cs hst]

include hst in
theorem shf_add (m n : ℤ) (x : ℤ × B) : shf χ st m (shf χ st n x) = shf χ st (m + n) x := by
  unfold shf
  refine Prod.ext (by simp only; ring) ?_
  simp only
  by_cases h : m % 2 = 0 <;> by_cases h' : n % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h', ite_eq_left (by omega)]
  · rw [ite_eq_left h, ite_eq_right h', ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left h', ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_right h', ite_eq_left (by omega), stst cs hst]

include hM hst in
theorem pl_shf {x : ℤ × B} (hx : Pl χ x) (m : ℤ) : Pl χ (shf χ st m x) := by
  unfold shf Pl at *
  by_cases h : m % 2 = 0
  · rw [ite_eq_left h]
    obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero h
    simp only at hx ⊢
    rw [hx]; congr 1
    have : (x.1 + 2 * q * ((χ.order : ℤ) + 2)) % 2 = x.1 % 2 := by
      rw [show x.1 + 2 * q * ((χ.order : ℤ) + 2) = x.1 + 2 * (q * ((χ.order : ℤ) + 2)) by ring, Int.add_mul_emod_self_left]
    rw [this]
  · rw [ite_eq_right h]
    have h1 : χ.colour (st x.2) = decide ((x.1 + χ.order + 2) % 2 = 1) := pl_T cs χ hM hst hx
    simp only
    rw [h1]; congr 1
    obtain ⟨q, hq⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
    have : (x.1 + m * ((χ.order : ℤ) + 2)) % 2 = (x.1 + χ.order + 2) % 2 := by
      rw [hq, show x.1 + (2 * q + 1) * ((χ.order : ℤ) + 2) = x.1 + χ.order + 2 + 2 * (q * ((χ.order : ℤ) + 2)) by ring, Int.add_mul_emod_self_left]
    rw [this]

include hM hst in
/-- a function that the shift keeps is kept by all powers of the shift -/
theorem shf_ind {α : Type} (f : ℤ × B → α) (hf : ∀ x, Pl χ x → f (T cs χ st x) = f x) {x : ℤ × B} (hx : Pl χ x) (m : ℤ) : f (shf χ st m x) = f x := by
  induction m using Int.induction_on with
  | zero => rw [shf_zero]
  | succ n ih => rw [shf_succ cs χ hst, hf _ (pl_shf cs χ hM hst hx _), ih]
  | pred n ih =>
    rw [← ih, ← hf _ (pl_shf cs χ hM hst hx _), ← shf_succ cs χ hst]
    congr 2; ring

theorem L_pos : (0 : ℤ) < (χ.order : ℤ) + 2 := by omega

theorem rep_time (x : ℤ × B) : (shf χ st (-num χ x) x).1 = x.1 % (χ.order + 2) := by
  unfold shf num
  simp only
  have := Int.emod_add_mul_ediv x.1 ((χ.order : ℤ) + 2)
  linarith [mul_comm ((χ.order : ℤ) + 2) (x.1 / ((χ.order : ℤ) + 2))]

theorem rep_range (x : ℤ × B) : 0 ≤ (shf χ st (-num χ x) x).1 ∧ (shf χ st (-num χ x) x).1 ≤ χ.order + 1 := by
  rw [rep_time]
  have h1 := Int.emod_nonneg x.1 (L_pos cs χ).ne'
  have h2 := Int.emod_lt_of_pos x.1 (L_pos cs χ)
  omega

theorem num_window {x : ℤ × B} (h0 : 0 ≤ x.1) (h1 : x.1 ≤ χ.order + 1) : num χ x = 0 := Int.ediv_eq_zero_of_lt h0 (by omega)

theorem num_T (x : ℤ × B) : num χ (T cs χ st x) = num χ x + 1 := by
  unfold num T
  simp only
  rw [show x.1 + (χ.order : ℤ) + 2 = x.1 + 1 * ((χ.order : ℤ) + 2) by ring, Int.add_mul_ediv_right _ _ (L_pos cs χ).ne']

theorem lab_window {x : ℤ × B} (h0 : 0 ≤ x.1) (h1 : x.1 ≤ χ.order + 1) : lab χ st x = bt χ x := by
  unfold lab; rw [num_window cs χ h0 h1, neg_zero, shf_zero]

include hst in
theorem lab_T (x : ℤ × B) : lab χ st (T cs χ st x) = lab χ st x := by
  unfold lab
  rw [num_T, show T cs χ st x = shf χ st 1 x by rw [← zero_add (1 : ℤ), shf_succ cs χ hst, shf_zero], shf_add cs χ hst]
  congr 2; ring

include hM hst in
theorem lab_shf {x : ℤ × B} (hx : Pl χ x) (m : ℤ) : lab χ st (shf χ st m x) = lab χ st x := shf_ind cs χ hM hst _ (fun _ _ => lab_T cs χ hst _) hx m

include hM hst in
theorem dd_T (x : ℤ × B) : dd χ (T cs χ st x) = -ρ (gam χ) (dd χ x) := by
  have h1 := dd_2 cs χ (x.1 + χ.order, st x.2)
  unfold T
  rw [h1, dd_h cs χ hM hst x, map_neg]

include hM hω hst in
theorem ll_T (x : ℤ × B) : ll χ ω (T cs χ st x) = -ρ (gam χ) (ll χ ω x) := by
  have h1 := ll_2 cs χ (ω := ω) (x.1 + χ.order, st x.2)
  unfold T
  rw [h1, ll_h cs χ hM hω hst x, map_neg]

include hM hω hst in
theorem ip_shf (x y : ℤ × B) (m : ℤ) : ip M (dd χ (shf χ st m y)) (ll χ ω (shf χ st m x)) = ip M (dd χ y) (ll χ ω x) := by
  induction m using Int.induction_on with
  | zero => rw [shf_zero, shf_zero]
  | succ n ih =>
    rw [shf_succ cs χ hst, shf_succ cs χ hst, dd_T cs χ hM hst, ll_T cs χ hM hω hst, ip_neg, ip_neg', neg_neg, ip_rep, ih]
  | pred n ih =>
    have e : ∀ z : ℤ × B, shf χ st (-(n : ℤ)) z = T cs χ st (shf χ st (-(n : ℤ) - 1) z) := fun z => by
      rw [← shf_succ cs χ hst]; congr 1; ring
    rw [← ih, e x, e y, dd_T cs χ hM hst, ll_T cs χ hM hω hst, ip_neg, ip_neg', neg_neg, ip_rep]

/-- `Compat` is a relation of Fomin and Zelevinsky and is symmetric -/
theorem compat_props (hM : IsIrreducible M) : IsFZ cs χ (Compat χ) ∧ ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ a b ↔ Compat χ b a := by
  have h := (PaperV.compatibility46 B W M cs hM χ).1 (Compat χ)
  have h' := h.2 fun a _ b _ => Iff.rfl
  exact ⟨⟨fun e a ha b hb _ => h'.2.1 e a ha b hb, fun i b hb _ => h'.2.2 i b hb⟩, h'.1⟩

include hM hω hst in
theorem bt_mem {x : ℤ × B} (hx : Pl χ x) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ χ.order + 1) : bt χ x ∈ aPos cs :=
  (roots B W M cs hM χ ω hω st hst (bt χ) (fun _ => rfl)).1.mapsTo ⟨hx, h0, h1⟩

include hM hω hst in
theorem lab_mem {x : ℤ × B} (hx : Pl χ x) : lab χ st x ∈ aPos cs :=
  bt_mem cs χ hM hω hst (pl_shf cs χ hM hst hx _) (rep_range cs χ x).1 (rep_range cs χ x).2

include hM hω hst in
/-- compatibility of two labels, by any lifts with `0 ≤ t_x - t_y ≤ h + 1` -/
theorem compat_lab {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (hne : x ≠ y) (h0 : 0 ≤ x.1 - y.1) (h1 : x.1 - y.1 ≤ χ.order + 1) :
    lab χ st x ≠ lab χ st y ∧ (Compat χ (lab χ st x) (lab χ st y) ↔ ip M (dd χ y) (ll χ ω x) = 0) := by
  have hR := roots B W M cs hM χ ω hω st hst (bt χ) (fun _ => rfl)
  have hsym := (compat_props cs χ hM).2
  obtain ⟨m, hm⟩ : ∃ m, m = -num χ y := ⟨_, rfl⟩
  have hy' := pl_shf cs χ hM hst hy m
  have hx' := pl_shf cs χ hM hst hx m
  have hr := rep_range cs χ (st := st) y
  rw [← hm] at hr
  have hd : (shf χ st m x).1 - (shf χ st m y).1 = x.1 - y.1 := by unfold shf; simp only; ring
  have hne' : shf χ st m x ≠ shf χ st m y := fun h => hne (by
    have := congrArg (shf χ st (-m)) h
    rwa [shf_add cs χ hst, shf_add cs χ hst, neg_add_cancel, shf_zero, shf_zero] at this)
  rw [← lab_shf cs χ hM hst hx m, ← lab_shf cs χ hM hst hy m, ← ip_shf cs χ hM hω hst x y m]
  generalize shf χ st m x = u at *
  generalize shf χ st m y = v at *
  rw [lab_window cs χ (x := v) hr.1 hr.2]
  rcases le_or_gt u.1 (χ.order + 1) with hu | hu
  · rw [lab_window cs χ (x := u) (by omega) hu]
    refine ⟨fun h => hne' (hR.1.injOn ⟨hx', by omega, hu⟩ ⟨hy', hr.1, hr.2⟩ h), hR.2.2 u v hx' hy' hr.1 (by omega) hu hne'⟩
  ·
    obtain ⟨u₁, hu₁⟩ : ∃ u₁, u₁ = shf χ st (-1) u := ⟨_, rfl⟩
    have e : u = T cs χ st u₁ := by rw [hu₁, ← shf_succ cs χ hst, neg_add_cancel, shf_zero]
    have hp : Pl χ u₁ := hu₁ ▸ pl_shf cs χ hM hst hx' _
    have ht : u₁.1 = u.1 - (χ.order + 2) := by rw [e]; unfold T; simp only; ring
    have hne1 : v ≠ u₁ := fun h => by have := congrArg Prod.fst h; omega
    rw [e, lab_T cs χ hst, lab_window cs χ (x := u₁) (by omega) (by omega), ll_T cs χ hM hω hst, ip_neg']
    have h5 : ip M (dd χ v) (ρ (gam χ) (ll χ ω u₁)) = -ip M (dd χ u₁) (ll χ ω v) := by
      have h6 := n4b cs χ hM hω hy' hp
      rw [ll_2] at h6
      exact h6
    rw [h5, neg_neg, hsym _ (bt_mem cs χ hM hω hst hp (by omega) (by omega)) _ (bt_mem cs χ hM hω hst hy' hr.1 hr.2)]
    refine ⟨fun h => hne1 (hR.1.injOn ⟨hy', hr.1, hr.2⟩ ⟨hp, by omega, by omega⟩ h.symm), hR.2.2 v u₁ hy' hp (by omega) (by omega) hr.2 hne1⟩

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

end Places

end FANJOIN
