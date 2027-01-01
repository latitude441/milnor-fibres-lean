/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step48.RootApi
public import Library.ParkingComplex.Step62.Shared
public import Library.MilnorTools.GeometricRepresentationInvApplyApply
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.AlternatingWordTwoMulSucc
public import Mathlib
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.NotIsNonnegNegSimpleRoot
public import Library.ParkingComplex.Step13.Para
public import Library.ParkingComplex.Step2.Basic
public import Library.MilnorTools.RotPEqRotMSwap
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step2.CsContract
public import Library.MilnorTools.ReflApply
public import Library.MilnorTools.EqOfAbsOrdOfEqLength
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.ParkingComplex.Step48.Ncc
public import Library.ParkingComplex.Step48.RlApi
public import Library.MilnorTools.FacesInOppositeFrame
public import Library.MilnorTools.TriangularOfRegions
public import Library.MilnorTools.IntervalRepresentative
public import Library.MilnorTools.MapMemFacesPush
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.PaperListExists
public import Library.MilnorTools.GammaPEqGammaMSwap
public import Library.MilnorTools.ProvedLemmaPairs
public import Library.MilnorTools.ProvedCorollaries
public import Library.MilnorTools.RootCoordinateDetSq
public import Library.ParkingComplex.Tool84.Main
public import Library.ParkingComplex.Step47.Shared
public import Library.MilnorTools.TakeSuccReverseProd
public import Library.MilnorTools.FinrankAddLeOfInfEqBot
public import Library.MilnorTools.OneSubSurjective
public import Library.MilnorTools.RootFixedOfCommute
public import Library.MilnorTools.CardWXNeZero
public import Library.MilnorTools.LayerPositivity
public import Library.MilnorTools.RestrictedFlatSetEq
public import Library.MilnorTools.RootPositiveOrNegative
public import Library.MilnorTools.ColOmOther
public import Library.MilnorTools.FacePointsNotOpposite
public import Library.MilnorTools.WeightImageEqIffCosetEq
public import Library.MilnorTools.LevNegWhite
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step47.MainOpt
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step20.Glue
public import Library.ParkingComplex.Step18.Main
public import Library.MilnorBase.RootSystem.FormABridge
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step18.OptApi
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step50.Faith
public import Library.ParkingComplex.Step50.Schur
public import Library.ParkingComplex.Step50.LemmaD
public import Library.ParkingComplex.Step59.Basic
public import Library.ParkingComplex.Step22.Basic
public import Library.ParkingComplex.Step13.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step16.CpfApi
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.ParkingComplex.Step19.Main
public import Library.ParkingComplex.Step19.Glue
public import Library.ParkingComplex.Step19.TProd
public import Library.MilnorTools.MemFix
public import Library.ParkingComplex.Step20.VecApi
public import Library.ParkingComplex.Step62.Exch

@[expose] public section

/-!
# The two reflections of the complex map faces to faces

HAND PROOF. Let `K`, `J` be the products of the simple reflections of the two colours, and let `Λ` be the linear map with `K Λ v - J Λ v = v`.
(1) `lamJ`, `lamK`: `Λ J = -K Λ` and `Λ K = -J Λ`. Put the first relation at `J b` and at `b`; the difference of the two sides is a vector `z` with `K z = J z`, and such a vector is 0, because the Coxeter element fixes only 0 (`Dinj`). So `J` fixes `Λ α_i` for a node `i` of the first colour, and `K` fixes it for a node of the second (`JlK`, `KlJ`). The same holds for the fundamental weights (`uq_J`, `uq_K`).
(2) `uq_refl`: so the change of the sign of the time is an element of `W` on the vectors of the places: `K l_(-t,i) = γ l_(t,i)`.
(3) By `FUSSPL.unitProof_FUSSPL` a face of the complex is given by a set of places, compatible in pairs, in one window of times, and an element of `W`; the window can be moved. The rotation `R` moves the times, so it maps faces to faces (`face_R`, `face_Rit`). The map `R^(mh+2-m) S` changes the sign of the times by (2), and the compatibility is symmetric, so it maps faces to faces (`face_S1`).
(4) `face_F`: `R` has the order `mh + 2` up to the names of the vertices, so `S` is a power of `R` after the map of (3), and `T` is `S` after `R`. So both maps carry faces to faces. `mem_verts` says that each member of a face is a vertex.

FIDELITY. This is a support file. It states no printed result of the paper.
-/


namespace FUSSREFLCOS

open F1 F16 FUSS P1OF R3EVEN

attribute [local instance] FUSS.FussVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The reflection of the vertices of `CPF^(m)(W)`: `S_m` for `false`, `T_m = S_m R` (`R` first) for `true`. -/
noncomputable def Fm [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : Bool → FussVtx B → FussVtx B
  | false => fuS χ m
  | true => fuT χ m

end Defs

end FUSSREFLCOS

namespace HXFUSSREFLCOSAux

open F1 F16 FUSS P1OF R3EVEN FUSSREFLCOS

attribute [local instance] FUSS.FussVtx.linearOrder

section Alg

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "K" => Bicolouring.prod χ false

local notation "J" => Bicolouring.prod χ true

local notation "Λ" => TWU.lamV χ

omit [Fintype B] [Finite W] in
theorem mul_ap (a b : W) (x : B →₀ ℝ) : σ (a * b) x = σ a (σ b x) := F16.Glue.geometricRepresentation_mul_apply cs a b x

omit [Finite W] in
theorem sq_ap (e : Bool) (x : B →₀ ℝ) : σ (χ.prod e) (σ (χ.prod e) x) = x := by
  rw [← mul_ap, HXP1L41Aux.prod_mul_self, F16.Glue.geometricRepresentation_one_apply]

theorem df (v : B →₀ ℝ) : σ K (Λ v) - σ J (Λ v) = v := HXP1L61Aux.colour_difference cs χ v

theorem Dinj {z : B →₀ ℝ} (h : σ K z = σ J z) : z = 0 := F16.Glue.lemma0_fix cs χ z (by rw [mul_ap, h, sq_ap])

/-- `λ c_J = -c_K λ` -/
theorem lamJ (b : B →₀ ℝ) : Λ (σ J b) = -σ K (Λ b) := by
  have h1 := df χ (σ J b)
  have h2 := congrArg (σ J) (df χ b)
  rw [map_sub, sq_ap] at h2
  refine eq_neg_of_add_eq_zero_left (Dinj χ ?_)
  rw [map_add, map_add, sq_ap, sub_eq_iff_eq_add.1 h1, sub_eq_iff_eq_add.1 h2]
  abel

/-- `λ c_K = -c_J λ` -/
theorem lamK (b : B →₀ ℝ) : Λ (σ K b) = -σ J (Λ b) := by
  have h1 := df χ (σ K b)
  have h2 := congrArg (σ K) (df χ b)
  rw [map_sub, sq_ap] at h2
  refine eq_neg_of_add_eq_zero_left (Dinj χ ?_)
  rw [map_add, map_add, sq_ap, sub_eq_iff_eq_add.1 h1, ← h2]
  abel

omit [Fintype B] [Finite W] in
theorem lam_neg (b : B →₀ ℝ) : Λ (-b) = -Λ b := by
  unfold TWU.lamV
  rw [Finsupp.sum_neg_index (fun i => by simp)]
  simp only [Finsupp.sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp

end Alg

section Lab

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "K" => Bicolouring.prod χ false

local notation "J" => Bicolouring.prod χ true

local notation "Λ" => TWU.lamV χ

local notation "Φp" => positiveRoots cs

omit [Finite W] in
theorem KK {i : B} (hi : χ.colour i = false) : σ K (simpleRoot i) = -simpleRoot i := HXP1L41Aux.prod_simpleRoot_self cs χ hi

omit [Finite W] in
theorem JJ {i : B} (hi : χ.colour i = true) : σ J (simpleRoot i) = -simpleRoot i := HXP1L41Aux.prod_simpleRoot_self cs χ hi

theorem JlK {i : B} (hi : χ.colour i = false) : σ J (Λ (simpleRoot i)) = Λ (simpleRoot i) := by
  have h := lamK χ (simpleRoot i)
  rw [KK χ hi, lam_neg] at h
  exact (neg_inj.1 h).symm

theorem KlJ {j : B} (hj : χ.colour j = true) : σ K (Λ (simpleRoot j)) = Λ (simpleRoot j) := by
  have h := lamJ χ (simpleRoot j)
  rw [JJ χ hj, lam_neg] at h
  exact (neg_inj.1 h).symm

variable (m : ℕ)

end Lab

section Faces

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "K" => Bicolouring.prod χ false

local notation "J" => Bicolouring.prod χ true

local notation "Λ" => TWU.lamV χ

local notation "Lb" => (B →₀ ℝ) × ℕ

variable (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)

omit [Fintype B] [Finite W] in
theorem mem_pf {f : Finset Lb} {z : W} {x : FussVtx B} : x ∈ pf χ f z ↔ ∃ a ∈ f, (⟨a.1, a.2, σ z (Λ a.1)⟩ : FussVtx B) = x := by
  unfold pf; exact Finset.mem_image

theorem mem_cpf {t : Finset (FussVtx B)} : t ∈ cpfL cs χ m ↔ ∃ f ∈ gammaP χ m, ∃ g : W, pf χ f g = t := by
  classical
  unfold cpfL
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  exact ⟨fun ⟨f, g, hf, h⟩ => ⟨f, hf, g, h⟩, fun ⟨f, hf, g, h⟩ => ⟨f, g, hf, h⟩⟩

omit [Finite W] in
theorem uq_prod (b : Bool) : χ.prod b * χ.prod b = 1 := HXP1L41Aux.prod_mul_self χ b

theorem uq_J {i : B} (h : χ.colour i = false) : σ J (TWM.fundW M i) = TWM.fundW M i := by
  have h1 := JlK χ h
  have h2 : Λ (simpleRoot i) = -TWM.fundW M i := by
    unfold TWU.lamV simpleRoot TWU.epsCol
    rw [Finsupp.sum_single_index (by simp), h]; simp
  rw [h2, map_neg] at h1; exact neg_inj.1 h1

theorem uq_K {i : B} (h : χ.colour i = true) : σ K (TWM.fundW M i) = TWM.fundW M i := by
  have h1 := KlJ χ h
  have h2 : Λ (simpleRoot i) = TWM.fundW M i := by
    unfold TWU.lamV simpleRoot TWU.epsCol
    rw [Finsupp.sum_single_index (by simp), h]; simp
  rwa [h2] at h1

/-- the reflection of the time: `c_K l_(-t,i) = γ l_(t,i)` -/
theorem uq_refl {x : ℤ × B} (hx : FUSSPL.IsPl χ x) : σ K (FUSSPL.lv χ (-x.1, x.2)) = σ (K * J) (FUSSPL.lv χ x) := by
  obtain ⟨t, i⟩ := x
  have hK := uq_prod χ false
  have hJ := uq_prod χ true
  have hKi : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_left hK
  have hJi : (χ.prod true)⁻¹ = χ.prod true := inv_eq_of_mul_eq_one_left hJ
  have hc : ∀ k : ℤ, χ.prod false * (χ.prod false * χ.prod true) ^ (-k) = (χ.prod false * χ.prod true) ^ k * χ.prod false := by
    intro k
    have h1 : χ.prod false * (χ.prod false * χ.prod true)⁻¹ * (χ.prod false)⁻¹ = χ.prod false * χ.prod true := by
      rw [mul_inv_rev, hKi, hJi, mul_assoc, mul_assoc, hK, mul_one]
    have h2 : χ.prod false * ((χ.prod false * χ.prod true)⁻¹) ^ k * (χ.prod false)⁻¹ = (χ.prod false * χ.prod true) ^ k := by
      rw [← conj_zpow, h1]
    rw [zpow_neg, ← inv_zpow, ← h2]; group
  unfold FUSSPL.IsPl at hx
  simp only at hx
  unfold FUSSPL.lv FUSSPL.Fw
  simp only
  rcases Int.even_or_odd' t with ⟨k, rfl | rfl⟩
  · rw [decide_eq_false (by omega)] at hx
    rw [show -(2 * k) / 2 = -k by omega, show 2 * k / 2 = k by omega, ite_eq_left (by omega), ite_eq_left (by omega), mul_one, mul_one, ← mul_ap, hc, mul_ap, ← mul_ap (χ.prod false * χ.prod true),
      ← zpow_one_add, add_comm, zpow_add_one, mul_ap _ (χ.prod false * χ.prod true), mul_ap (χ.prod false) (χ.prod true), uq_J χ hx]
  · rw [decide_eq_true (by omega)] at hx
    rw [show -(2 * k + 1) / 2 = -(k + 1) by omega, show (2 * k + 1) / 2 = k by omega, ite_eq_right (by omega), ite_eq_right (by omega), ← mul_ap, ← mul_assoc, hc, mul_assoc, hK, mul_one, ← mul_ap,
      ← mul_assoc, ← zpow_one_add, mul_ap _ (χ.prod false), uq_K χ hx, add_comm]

include hirr hm in
/-- `R` maps faces to faces -/
theorem face_R {f : Finset (FussVtx B)} (hf : f ∈ cpfL cs χ m) : f.image (fuR χ m) ∈ cpfL cs χ m := by
  classical
  obtain ⟨st, V, h0, h1, -, -, -, h5, h6, -⟩ := FUSSPL.unitProof_FUSSPL B W M cs hirr χ m hm
  obtain ⟨C, g, hC, rfl⟩ := (h6 0 f).1 hf
  refine (h6 (χ.order : ℤ) _).2 ⟨C.image (FUSSPL.up χ st), g, ⟨fun y hy => ?_, fun y hy y' hy' hne hle => ?_⟩, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨a, b, c⟩ := hC.1 x hx
    exact ⟨(h1 x a).1.1, by simp only [FUSSPL.up]; omega, by simp only [FUSSPL.up]; omega⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
    rw [(h1 x (hC.1 x hx).1).1.2.1, (h1 x' (hC.1 x' hx').1).1.2.2, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    exact hC.2 x hx x' hx' (fun h => hne (by rw [h])) (by simp only [FUSSPL.up] at hle; omega)
  · ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      rw [(h5 x (hC.1 x hx).1 g _ rfl).2.1, (h1 x (hC.1 x hx).1).1.2.2, map_neg]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      rw [(h5 x (hC.1 x hx).1 g _ rfl).2.1, (h1 x (hC.1 x hx).1).1.2.2, map_neg]

include hirr hm in
/-- `R^(m h + 2 - m) S` maps faces to faces: it changes the sign of the times -/
theorem face_S1 {f : Finset (FussVtx B)} (hf : f ∈ cpfL cs χ m) :
    f.image (fun v => (fuR χ m)^[m * χ.order + 2 - m] (fuS χ m v)) ∈ cpfL cs χ m := by
  classical
  obtain ⟨st, V, h0, h1, h2, -, -, h5, h6, -⟩ := FUSSPL.unitProof_FUSSPL B W M cs hirr χ m hm
  obtain ⟨C, g, hC, rfl⟩ := (h6 0 f).1 hf
  have hpl : ∀ x : ℤ × B, FUSSPL.IsPl χ x → FUSSPL.IsPl χ (-x.1, x.2) := by
    intro x hx
    unfold FUSSPL.IsPl at hx ⊢
    simp only
    rw [hx]; congr 1; exact propext (by omega)
  have hl := fun (x : ℤ × B) hx => uq_refl χ (x := x) hx
  have hK := uq_prod χ false
  have hl' : ∀ x : ℤ × B, FUSSPL.IsPl χ x → FUSSPL.lv χ (-x.1, x.2) = σ K (σ (K * J) (FUSSPL.lv χ x)) := by
    intro x hx
    rw [← hl x hx, sq_ap]
  have hd' : ∀ x : ℤ × B, FUSSPL.IsPl χ x → σ K (FUSSPL.dv χ (-x.1, x.2)) = -FUSSPL.dv χ x := by
    intro x hx
    rw [(h1 _ (hpl x hx)).2.1.2.2, (h1 x hx).2.1.2.2, map_sub, hl x hx, hl' x hx]
    rw [mul_ap (χ.prod false) (χ.prod true) (σ K _), sq_ap, mul_ap (χ.prod false) (χ.prod true), sq_ap, sq_ap]
    abel
  refine (h6 (-((m : ℤ) * χ.order + 1)) _).2 ⟨C.image (fun x => (-x.1, x.2)), g * (χ.prod false * χ.prod true)⁻¹ * χ.prod false, ⟨fun y hy => ?_, fun y hy y' hy' hne hle => ?_⟩, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨a, b, c⟩ := hC.1 x hx
    exact ⟨hpl x a, by simp only; omega, by simp only; omega⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
    have a := (hC.1 x hx).1
    have a' := (hC.1 x' hx').1
    rw [← F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false), hd' x a, hl x' a', map_neg, LinearMap.neg_apply, h2 x' x a' a, neg_neg]
    exact hC.2 x' hx' x hx (fun h => hne (by rw [h])) (by simp only at hle; omega)
  · have key : ∀ x ∈ C, (fuR χ m)^[m * χ.order + 2 - m] (fuS χ m (V x (σ g (FUSSPL.lv χ x)))) =
        V (-x.1, x.2) (σ (g * (χ.prod false * χ.prod true)⁻¹ * χ.prod false) (FUSSPL.lv χ (-x.1, x.2))) := by
      intro x hx
      rw [(h5 x (hC.1 x hx).1 g _ rfl).2.2, mul_ap, hl x (hC.1 x hx).1, ← mul_ap, inv_mul_cancel_right]
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, (key x hx).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, key x hx⟩

theorem mem_verts {c : Finset (FussVtx B)} (hc : c ∈ cpfL cs χ m) {v : FussVtx B} (hv : v ∈ c) : v ∈ verts (cpfL cs χ m) := by
  classical
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨⟨c, hc, hv⟩, ?_⟩
  obtain ⟨f, hf, g, rfl⟩ := (mem_cpf χ).1 hc
  obtain ⟨a, ha, rfl⟩ := (mem_pf χ).1 hv
  refine (mem_cpf χ).2 ⟨{a}, ?_, g, ?_⟩
  · unfold gammaP at hf ⊢
    rw [Finset.mem_filter, Finset.mem_powerset] at hf ⊢
    refine ⟨Finset.singleton_subset_iff.2 (hf.1 ha), fun x hx y hy hxy => ?_⟩
    rw [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  · ext x
    rw [mem_pf, Finset.mem_singleton]
    exact ⟨fun ⟨b, hb, h⟩ => by rw [← h, Finset.mem_singleton.1 hb], fun h => ⟨a, Finset.mem_singleton_self a, h.symm⟩⟩

include hirr hm in
theorem face_Rit (j : ℕ) {c : Finset (FussVtx B)} (hc : c ∈ cpfL cs χ m) : c.image ((fuR χ m)^[j]) ∈ cpfL cs χ m := by
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    have h := face_R χ hirr hm ih
    rw [Finset.image_image] at h
    rwa [Function.iterate_succ']

include hirr hm in
/-- `S` and `T` map faces to faces -/
theorem face_F (t : Bool) {c : Finset (FussVtx B)} (hc : c ∈ cpfL cs χ m) : c.image (Fm χ m t) ∈ cpfL cs χ m := by
  classical
  have hS : ∀ c ∈ cpfL cs χ m, c.image (fuS χ m) ∈ cpfL cs χ m := by
    intro c hc
    have h := face_Rit χ hirr hm m (face_S1 χ hirr hm hc)
    rw [Finset.image_image] at h
    convert h using 1
    refine Finset.image_congr fun v hv => ?_
    have hv' := ((FUSSRAY.unitProof_FUSSRAY B W M cs hirr χ m hm).1 v (mem_verts χ hc hv)).2.2.1
    have h1 := ((FUSSRAY.unitProof_FUSSRAY B W M cs hirr χ m hm).2.2.2.1 _ hv').1
    have h2 : 0 < χ.order := orderOf_pos _
    have h3 : m ≤ m * χ.order + 2 := (Nat.le_mul_of_pos_right m h2).trans (Nat.le_add_right _ _)
    change _ = (fuR χ m)^[m] ((fuR χ m)^[m * χ.order + 2 - m] (fuS χ m v))
    rw [← Function.iterate_add_apply, show m + (m * χ.order + 2 - m) = m * χ.order + 2 by omega, h1]
  cases t
  · exact hS c hc
  · have h := hS _ (face_R χ hirr hm hc)
    rw [Finset.image_image] at h
    exact h

variable {ρ : (B →₀ ℝ) × ℕ → ℕ} (hρ : IsLabOrd cs χ m ρ)

end Faces

end HXFUSSREFLCOSAux
