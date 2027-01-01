/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LenStep

@[expose] public section

/-!
# The signs of the two transition matrices of a pair of clusters

HAND PROOF. (1) `dict`: a label is an almost positive root, and the places with times from `0` to `h + 1` are in bijection with the labels, with the time as the level; two labels are compatible if and only if the pairing of the places is 0. So the lists of the labels of a cluster and the
clusters of places are the same data. (2) `lthree`: `G` is the matrix that expands the vectors of `D` in the lifts of `C` in the window of each place of `D`. A lift in this window is the vector `l_a` itself, or it is `-l_a` after the class product (`lift_cases`). So `k^C ω_j` at the time
`t_b + 1` is the combination of the `l_a` with the coefficients `eps(a, b) G_ab` (`kG`), and the pairing with the dual basis `β_a` gives `G_ab = x^C_b(a)`. The matrix `K` of the opposite direction is treated in the same way with three cases for a lift (`Kcases`); the coefficients at the first time
of the window are 0 (`K_zero`). `G K = 1` is a result of an earlier file. (3) `lthrees`: by (1) the statement for places follows; the element `r_0(C, D)` is unique, because the vectors `l_b` of a cluster span the space and the representation is injective. (4) `foura`: let `C' = C - a + a'`.
The signs of `x^C_b(a)` in the window are the signs of the gallery at `β_a` (`sgn_z`). `R` and `R'` differ by an element that fixes the `l_e`, `e ∈ C - a`, so it is 1 or the reflection `τ` in `β_a` (`refl_or`). The galleries of `C` and `C'` are equal at the times outside the interval of `a`, `a'` and differ by `τ` at
the times inside it (`flip_all`). If `R' = R`, the vectors with the time inside are fixed by `τ`, so their pairing with `β_a` is 0; if `R' = τ R`, the same holds for the vectors with the time outside. In both cases the signs that remain are the ones of the claim. (5) `fourb` is the same argument for a
flip of `D`, with the interval moved by one time.

FIDELITY. A support file. It states no numbered result of the paper; the numbers in the comments of the definitions only name parts of the argument. `W` is any finite irreducible Coxeter group with any two-colouring, and there is no other hypothesis.
-/


namespace DSHSIGN

open F1 F16 F74

open FANPLACE (ip Pl dd ll)

open FANCHAR (Lists IsWindow)

open FANTWO (IsTrans IsBack)

open DSHGAL (IsCl IsFlip kk be sr)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `x i` is the place in the window `[0, h + 1]` of the label `a i`. (The labels are moved by the class product `c_0`: the root of the place is `c_0 (a i)`.) -/
def Plc (χ : Bicolouring cs) (a : B → B →₀ ℝ) (x : B → ℤ × B) : Prop :=
  ∀ i, Pl χ (x i) ∧ 0 ≤ (x i).1 ∧ (x i).1 ≤ χ.order + 1 ∧ dd χ (x i) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (a i)

/-- `eps(a, b) = 1` if `t_a ≤ t_b`, and `-1` if `t_a > t_b`. -/
def ep (a b : ℤ × B) : ℝ := if a.1 ≤ b.1 then 1 else -1

/-- `x^C_b(a) = eps(a, b) ⟨β^C_a, k^C_{t_b + 1} ω_j⟩` for a place `b = (t_b, j)`. -/
noncomputable def xC (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (C : Finset (ℤ × B)) (b a : ℤ × B) : ℝ :=
  ep a b * ip M (be χ C a) (F16.CoxeterSystem.geometricRepresentation cs (kk χ C (b.1 + 1).toNat) ((1 / 2 : ℝ) • ω b.2))

/-- `z^D_a(b) = eps(a, b) ⟨β^D_b, k^D_{t_a} ω_i⟩` for a place `a = (t_a, i)`. -/
noncomputable def zD (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (D : Finset (ℤ × B)) (a b : ℤ × B) : ℝ :=
  ep a b * ip M (be χ D b) (F16.CoxeterSystem.geometricRepresentation cs (kk χ D a.1.toNat) ((1 / 2 : ℝ) • ω a.2))

/-- `R = r_0(C, D)`: `R l_b = k^C_{t_b + 1} ω_j` for all `b = (t_b, j)` in `D`. -/
def IsR (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (C D : Finset (ℤ × B)) (R : W) : Prop :=
  ∀ b ∈ D, F16.CoxeterSystem.geometricRepresentation cs R (ll χ ω b) = F16.CoxeterSystem.geometricRepresentation cs (kk χ C (b.1 + 1).toNat) ((1 / 2 : ℝ) • ω b.2)

/-- `sgn(β_a)` for a flip with the partners `a`, `a'` (Lemma 2 (c)): `1` if `t_a < t_a'`, and `-1` otherwise. -/
def sg (a a' : ℤ × B) : ℝ := if a.1 < a'.1 then 1 else -1

/-- `t ∈ M(a)`: `min(t_a, t_a') ≤ t < max(t_a, t_a')`. -/
def InM (a a' : ℤ × B) (t : ℤ) : Prop := min a.1 a'.1 ≤ t ∧ t < max a.1 a'.1

/-- `t ∈ M*(a)`: `min(t_a, t_a') < t ≤ max(t_a, t_a')`. -/
def InMs (a a' : ℤ × B) (t : ℤ) : Prop := min a.1 a'.1 < t ∧ t ≤ max a.1 a'.1

end Defs

/-- The dictionary between lists of the labels of a cluster and clusters of places: each list has exactly one list of places, these are different and form a cluster; and
each cluster of places comes from a list. -/
def DICT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω →
      (∀ a, Lists χ a → ∃! x, Plc χ a x) ∧ (∀ a x, Lists χ a → Plc χ a x → Function.Injective x ∧ IsCl χ ω (Finset.univ.image x)) ∧
      ∀ C, IsCl χ ω C → ∃ a x, Lists χ a ∧ Plc χ a x ∧ Finset.univ.image x = C

def LTHREE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (a a' : B → B →₀ ℝ) (x y : B → ℤ × B), Lists χ a → Lists χ a' → Plc χ a x → Plc χ a' y →
      ∀ (G K : Matrix B B ℝ) (r : W), IsWindow χ a a' G → IsBack χ a a' K → IsTrans χ a a' G 0 r →
        IsR χ ω (Finset.univ.image x) (Finset.univ.image y) (χ.prod false * r * χ.prod false) ∧
        (∀ i j, G i j = xC χ ω (Finset.univ.image x) (y j) (x i)) ∧ (∀ i j, K j i = zD χ ω (Finset.univ.image y) (x i) (y j)) ∧ G * K = 1

/-- LEMMA 3 for clusters of places. `r_0(C, D)` exists and is unique; `r_0(C, D)⁻¹ l_a = k^D_{t_a} ω_i` for `a = (t_a, i)` in `C`; and the matrices `(x^C_b(a))` and
`(z^D_a(b))`, `a ∈ C`, `b ∈ D`, are inverse to each other. -/
def LTHREES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ C D, IsCl χ ω C → IsCl χ ω D →
      (∃! R : W, IsR χ ω C D R) ∧
      (∀ R : W, IsR χ ω C D R → ∀ a ∈ C, F16.CoxeterSystem.geometricRepresentation cs R⁻¹ (ll χ ω a) =
        F16.CoxeterSystem.geometricRepresentation cs (kk χ D a.1.toNat) ((1 / 2 : ℝ) • ω a.2)) ∧
      (∀ a ∈ C, ∀ e ∈ C, ∑ b ∈ D, xC χ ω C b a * zD χ ω D e b = if a = e then 1 else 0) ∧
      ∀ b ∈ D, ∀ f ∈ D, ∑ a ∈ C, zD χ ω D a b * xC χ ω C f a = if b = f then 1 else 0

/-- LEMMA 4 (a). `C' = C - a + a'` is a flip, `D` a cluster, `R = r_0(C, D)`, `R' = r_0(C', D)`, and `τ` is the reflection in `β_a`. For each place `b` of the window,
`sgn(β_a) x^C_b(a)` is `≥ 0` if `t_b ∈ M(a)`, and `≤ 0` if not. `R'` is `R` or `τ R`. If `R' = R`, then `x^C_b(a) = 0` for the `b ∈ D` with `t_b ∈ M(a)`, and
`sgn(β_a) x^C_b(a) ≤ 0` for all `b ∈ D`. If `R' = τ R`, then `x^C_b(a) = 0` for the `b ∈ D` with `t_b ∉ M(a)`, and `sgn(β_a) x^C_b(a) ≥ 0` for all `b ∈ D`. -/
def FOURA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ C C' a a', IsFlip χ ω C C' a a' →
      (∀ b, Pl χ b → 0 ≤ b.1 → b.1 ≤ χ.order + 1 →
        (InM a a' b.1 → 0 ≤ sg a a' * xC χ ω C b a) ∧ (¬ InM a a' b.1 → sg a a' * xC χ ω C b a ≤ 0)) ∧
      ∀ D, IsCl χ ω D → ∀ R R' τ : W, IsR χ ω C D R → IsR χ ω C' D R' → (∀ v, F16.CoxeterSystem.geometricRepresentation cs τ v = sr M (be χ C a) v) →
        (R' = R ∨ R' = τ * R) ∧
        (R' = R → (∀ b ∈ D, InM a a' b.1 → xC χ ω C b a = 0) ∧ ∀ b ∈ D, sg a a' * xC χ ω C b a ≤ 0) ∧
        (R' = τ * R → (∀ b ∈ D, ¬ InM a a' b.1 → xC χ ω C b a = 0) ∧ ∀ b ∈ D, 0 ≤ sg a a' * xC χ ω C b a)

/-- LEMMA 4 (b). `D' = D - b + b'` is a flip, `C` a cluster, `R = r_0(C, D)`, `R' = r_0(C, D')`, and `τ` is the reflection in `β_b`. For each place `a` of the window,
`sgn(β_b) z^D_a(b)` is `≤ 0` if `t_a ∈ M*(b)`, and `≥ 0` if not. `R'` is `R` or `R τ`. If `R' = R`, then `z^D_a(b) = 0` for the `a ∈ C` with `t_a ∈ M*(b)`, and
`sgn(β_b) z^D_a(b) ≥ 0` for all `a ∈ C`. If `R' = R τ`, then `z^D_a(b) = 0` for the `a ∈ C` with `t_a ∉ M*(b)`, and `sgn(β_b) z^D_a(b) ≤ 0` for all `a ∈ C`. -/
def FOURB : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ D D' b b', IsFlip χ ω D D' b b' →
      (∀ a, Pl χ a → 0 ≤ a.1 → a.1 ≤ χ.order + 1 →
        (InMs b b' a.1 → sg b b' * zD χ ω D a b ≤ 0) ∧ (¬ InMs b b' a.1 → 0 ≤ sg b b' * zD χ ω D a b)) ∧
      ∀ C, IsCl χ ω C → ∀ R R' τ : W, IsR χ ω C D R → IsR χ ω C D' R' → (∀ v, F16.CoxeterSystem.geometricRepresentation cs τ v = sr M (be χ D b) v) →
        (R' = R ∨ R' = R * τ) ∧
        (R' = R → (∀ a ∈ C, InMs b b' a.1 → zD χ ω D a b = 0) ∧ ∀ a ∈ C, 0 ≤ sg b b' * zD χ ω D a b) ∧
        (R' = R * τ → (∀ a ∈ C, ¬ InMs b b' a.1 → zD χ ω D a b = 0) ∧ ∀ a ∈ C, sg b b' * zD χ ω D a b ≤ 0)

def UNIT_DSHSIGN : Prop := DICT ∧ LTHREE ∧ LTHREES ∧ FOURA ∧ FOURB

end DSHSIGN

namespace DSHSIGN

open F1 F16 F74 FANPLACE LASTLETTER DSHGAL

open FANCHAR (Lists lft time IsWindow num)

open FANTWO (yG IsTrans IsBack)

open HXT41 (levIdx)

section Dict

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable {a a' : B → B →₀ ℝ} {x y : B → ℤ × B}

include hM hω in
theorem rts : Set.BijOn (fun z => ρ (χ.prod false) (dd χ z)) {z | Pl χ z ∧ 0 ≤ z.1 ∧ z.1 ≤ χ.order + 1} (aPos cs) ∧
    (∀ z, Pl χ z → 0 ≤ z.1 → z.1 ≤ χ.order + 1 → (levIdx χ (ρ (χ.prod false) (dd χ z)) : ℤ) = z.1) ∧
    ∀ z z', Pl χ z → Pl χ z' → 0 ≤ z'.1 → z'.1 ≤ z.1 → z.1 ≤ χ.order + 1 → z ≠ z' →
      (Compat χ (ρ (χ.prod false) (dd χ z)) (ρ (χ.prod false) (dd χ z')) ↔ ip M (dd χ z') (ll χ ω z) = 0) := by
  obtain ⟨st, hst⟩ := ex_st cs
  have h := FANPLACE.roots B W M cs hM χ ω hω st hst (fun z => ρ (χ.prod false) (dd χ z)) fun _ => rfl
  exact ⟨h.1, fun z h1 h2 h3 => (h.2.1 z h1 h2 h3).1, h.2.2⟩

theorem lab_eq (hx : Plc χ a x) (i : B) : ρ (χ.prod false) (dd χ (x i)) = a i := by rw [(hx i).2.2.2, c0c0]

include hM hω in
theorem lev (hx : Plc χ a x) (i : B) : time χ (a i) 0 = (x i).1 := by
  unfold time
  have := (rts cs χ hM hω).2.1 _ (hx i).1 (hx i).2.1 (hx i).2.2.1
  rw [lab_eq cs χ hx i] at this
  rw [this]; ring

include hM hω in
theorem levI (hx : Plc χ a x) (i : B) : (levIdx χ (a i) : ℤ) = (x i).1 := by
  have := lev cs χ hM hω hx i
  unfold time at this; linarith

include hω in
theorem ll_lab (hx : Plc χ a x) (i : B) : ll χ ω (x i) = ρ (χ.prod false) (xv χ (a i)) := by
  rw [ll_xv cs χ hω (hx i).1, ← lab_eq cs χ hx i, dd_rt, c0c0]

include hM hω in
theorem inj (ha : Lists χ a) (hx : Plc χ a x) : Function.Injective x := fun i j e => ha.1 (by rw [← lab_eq cs χ hx i, ← lab_eq cs χ hx j, e])

include hM hω in
theorem isCl (ha : Lists χ a) (hx : Plc χ a x) : IsCl χ ω (Finset.univ.image x) := by
  have hc := (F76.OneSheet.isCluster_iff cs χ _).1 ha.2
  have hcp := ((F16.CpfApi.mem_gammaC_iff χ _).1 hc.1).2
  refine ⟨⟨fun z hz => ?_, fun z hz z' hz' hne hle => ?_⟩, by rw [Finset.card_image_of_injective _ (inj cs χ hM hω ha hx), Finset.card_univ]⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    rw [zero_add]; exact ⟨(hx i).1, (hx i).2.1, (hx i).2.2.1⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz'
    refine ((rts cs χ hM hω).2.2 _ _ (hx i).1 (hx j).1 (hx j).2.1 hle (hx i).2.2.1 hne).1 ?_
    rw [lab_eq cs χ hx, lab_eq cs χ hx]
    exact hcp _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) fun e => hne (by rw [ha.1 e])

theorem dict : DICT := by
  classical
  intro B W _ _ M _ _ cs hM χ ω hω
  have hr := rts cs χ hM hω
  refine ⟨fun a ha => ?_, fun a x ha hx => ⟨inj cs χ hM hω ha hx, isCl cs χ hM hω ha hx⟩, fun C hC => ?_⟩
  · have h : ∀ i, ∃ z, (Pl χ z ∧ 0 ≤ z.1 ∧ z.1 ≤ χ.order + 1) ∧ F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dd χ z) = a i := fun i => by
      obtain ⟨z, hz, e⟩ := hr.1.2.2 (FANCHAR.mem_ap cs χ ha i); exact ⟨z, hz, e⟩
    choose x hx using h
    refine ⟨x, fun i => ⟨(hx i).1.1, (hx i).1.2.1, (hx i).1.2.2, by rw [← (hx i).2, c0c0]⟩, fun x' hx' => funext fun i => ?_⟩
    exact hr.1.2.1 ⟨(hx' i).1, (hx' i).2.1, (hx' i).2.2.1⟩ (hx i).1 (by show _ = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dd χ (x i)); rw [(hx i).2]; exact lab_eq cs χ hx' i)
  · obtain ⟨a, ha, hm⟩ := labels cs χ hM hω hC.1 hC.2
    have h : ∀ i, ∃ z, (Pl χ z ∧ 0 ≤ z.1 ∧ z.1 ≤ χ.order + 1) ∧ F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dd χ z) = a i := fun i => by
      obtain ⟨z, hz, e⟩ := hr.1.2.2 (FANCHAR.mem_ap cs χ ha i); exact ⟨z, hz, e⟩
    choose x hx using h
    have hP : Plc χ a x := fun i => ⟨(hx i).1.1, (hx i).1.2.1, (hx i).1.2.2, by rw [← (hx i).2, c0c0]⟩
    refine ⟨a, x, ha, hP, Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      refine (hm _).2 ⟨⟨(hP i).1, i, 0, (lev cs χ hM hω hP i).symm, ?_⟩, (hP i).2.1, by rw [zero_add]; exact (hP i).2.2.1⟩
      rw [FANFLIP.lft_zero]; exact (hP i).2.2.2
    · rw [hC.2, Finset.card_image_of_injective _ (inj cs χ hM hω ha hP), Finset.card_univ]

end Dict

section Three

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable {a a' : B → B →₀ ℝ} {x y : B → ℤ × B} (ha : Lists χ a) (ha' : Lists χ a') (hx : Plc χ a x) (hy : Plc χ a' y)

theorem c0gam (v : B →₀ ℝ) : ρ (χ.prod false) (FANCUTF.gam χ v) = ρ (FANPLACE.gam χ) (ρ (χ.prod false) v) := by
  show ρ (χ.prod false) (ρ (χ.prod true * χ.prod false) v) = ρ (χ.prod false * χ.prod true) (ρ (χ.prod false) v)
  rw [mulA, mulA]

theorem ep_sq (a b : ℤ × B) : ep a b * ep a b = 1 := by unfold ep; split_ifs <;> norm_num

theorem mm_kk {C : Finset (ℤ × B)} (hC : Fam χ ω 0 C) (t : ℕ) (v : B →₀ ℝ) : ρ (kk χ C t) v = ρ (mm cs χ 0 C t) (ρ (Fs χ t) v) := by
  rw [kk_uu cs χ hC, uu_ap, zero_add]

include hω in
/-- `F_(t+1) ω_j = l_(t+2, j)` for a place `(t, j)` -/
theorem Fs_om {z : ℤ × B} (hz : Pl χ z) (h0 : 0 ≤ z.1) : ρ (Fs χ ((z.1 + 1).toNat : ℤ)) ((1 / 2 : ℝ) • ω z.2) = ll χ ω (z.1 + 2, z.2) := by
  rw [show (((z.1 + 1).toNat : ℕ) : ℤ) = z.1 + 1 by omega, Fw cs χ hω, show z.1 + 1 + 1 = z.1 + 2 by ring]
  rw [show χ.colour z.2 = decide (z.1 % 2 = 1) from hz]
  by_cases h : z.1 % 2 = 1
  · have h' : (z.1 + 1 + 1) % 2 = 1 := by omega
    simp only [h, h']
  · have h' : ¬ (z.1 + 1 + 1) % 2 = 1 := by omega
    simp only [h, h']

/-- the lifts of `C` in the window of a place of `D` -/
theorem lift_cases {G : Matrix B B ℝ} (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (ha : Lists χ a) (ha' : Lists χ a') (hx : Plc χ a x) (hy : Plc χ a' y) (hG : IsWindow χ a a' G) (i j : B) (hz : G i j ≠ 0) :
    ((x i).1 ≤ (y j).1 ∧ ρ (χ.prod false) (lft χ (num χ (a i) (a' j)) (xv χ (a i))) = ll χ ω (x i)) ∨
      ((y j).1 + 1 < (x i).1 ∧ ρ (FANPLACE.gam χ) (ρ (χ.prod false) (lft χ (num χ (a i) (a' j)) (xv χ (a i)))) = -ll χ ω (x i)) := by
  have n1 := FANTWO.numwin cs χ hM ha ha' i j 0
  have n2 : time χ (a i) (0 + num χ (a i) (a' j)) ≠ time χ (a' j) 0 + 1 := fun h =>
    hz (FANCUTF.last_zero cs χ hM ha (FANCHAR.mem_ap cs χ ha' j) (N := fun i => 0 + num χ (a i) (a' j)) (g := fun i => G i j) (fun i => FANTWO.numwin cs χ hM ha ha' i j 0)
      (FANTWO.expl cs χ hG j 0) h)
  have e1 := levI cs χ hM hω hx i
  have e2 := levI cs χ hM hω hy j
  have w1 := hx i
  have w2 := hy j
  unfold time at n1 n2
  rw [e1, e2] at n1 n2
  have hn : num χ (a i) (a' j) = if (x i).1 < (y j).1 - χ.order then 1 else if (x i).1 ≤ (y j).1 + 1 then 0 else -1 := by unfold num; rw [e1, e2]
  rw [hn] at n1 n2 ⊢
  split_ifs at n1 n2 ⊢ with h1 h2
  · exfalso; have := w1.2.1; have := w2.2.2.1; push_cast at n1 n2; omega
  · refine Or.inl ⟨by push_cast at n1 n2; omega, ?_⟩
    rw [FANFLIP.lft_zero, ll_lab cs χ hω hx]
  · refine Or.inr ⟨by omega, ?_⟩
    rw [← c0gam, FANTWO.lft_gam cs χ, show (-1 : ℤ) + 1 = 0 by norm_num, FANFLIP.lft_zero, map_neg, ll_lab cs χ hω hx]

include hM hω ha ha' hx hy in
/-- `k^C_{t_b + 1} ω_j` in the basis `l_a`, `a ∈ C`: the coefficients are `eps(a, b) G_ab` -/
theorem kG {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) (j : B) :
    ρ (kk χ (Finset.univ.image x) ((y j).1 + 1).toNat) ((1 / 2 : ℝ) • ω (y j).2) = ∑ i, (G i j * ep (x i) (y j)) • ll χ ω (x i) := by
  have hC := isCl cs χ hM hω ha hx
  have hmem : ∀ i, x i ∈ Finset.univ.image x := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [mm_kk cs χ hC.1, Fs_om cs χ hω (hy j).1 (hy j).2.1, ll_2, ll_lab cs χ hω hy]
  have h1 : xv χ (a' j) = ∑ i, G i j • lft χ (num χ (a i) (a' j)) (xv χ (a i)) := by
    have := FANCUTF.xexp cs χ hM (a := a) (b := a' j) (n := 0) (N := fun i => num χ (a i) (a' j)) (g := fun i => G i j) (by rw [FANFLIP.lft_zero]; exact hG j)
    rwa [FANFLIP.lft_zero] at this
  rw [h1, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, map_smul, mul_smul]
  by_cases hz : G i j = 0
  · rw [hz, zero_smul, zero_smul]
  congr 1
  have h0 := (hy j).2.1
  rcases lift_cases cs χ hM hω ha ha' hx hy hG i j hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h3, ← ll_2, mm_early cs χ hM hω hC.1 (hmem i) _ (by omega)]
    unfold ep; rw [ite_eq_left h2, one_smul]
  · rw [h3, map_neg, mm_late cs χ hC.1 (hmem i) (by omega)]
    unfold ep; rw [ite_eq_right (by omega), neg_one_smul]

include hM hω ha ha' hx hy in
theorem isR_of {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {r : W} (hr : IsTrans χ a a' G 0 r) : IsR χ ω (Finset.univ.image x) (Finset.univ.image y) (χ.prod false * r * χ.prod false) := by
  intro b hb
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  rw [kG cs χ hM hω ha ha' hx hy hG j, mulA, mulA, ll_lab cs χ hω hy, c0c0]
  have h1 := hr j 0 (by rw [lev cs χ hM hω hy]; exact (hy j).2.1) (by rw [lev cs χ hM hω hy, zero_add]; exact (hy j).2.2.1)
  rw [FANFLIP.lft_zero] at h1
  rw [h1]
  unfold FANTWO.yG FANCUTF.yv
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_smul, mul_smul]
  by_cases hz : G i j = 0
  · rw [hz, zero_smul, zero_smul]
  congr 1
  rw [zero_add]
  have hn : time χ (a i) (num χ (a i) (a' j)) = (x i).1 + num χ (a i) (a' j) * (χ.order + 2) := by unfold time; rw [levI cs χ hM hω hx]
  have hn' : num χ (a i) (a' j) = if (x i).1 < (y j).1 - χ.order then 1 else if (x i).1 ≤ (y j).1 + 1 then 0 else -1 := by unfold num; rw [levI cs χ hM hω hx, levI cs χ hM hω hy]
  have w1 := hx i
  rcases lift_cases cs χ hM hω ha ha' hx hy hG i j hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have h4 : 0 ≤ time χ (a i) (num χ (a i) (a' j)) := by
      rw [hn, hn']; have := w1.2.1; split_ifs <;> push_cast <;> omega
    rw [ite_eq_left h4, h3]; unfold ep; rw [ite_eq_left h2, one_smul]
  · have h4 : ¬ 0 ≤ time χ (a i) (num χ (a i) (a' j)) := by
      rw [hn, hn', ite_eq_right (by omega), ite_eq_right (by omega)]; have := w1.2.2.1; omega
    rw [ite_eq_right h4, c0gam, h3]; unfold ep; rw [ite_eq_right (by omega), neg_one_smul]

include hM hω ha hx in
/-- the coefficients of a combination of the `l_a` -/
theorem coeff (g : B → ℝ) (i : B) : ip M (be χ (Finset.univ.image x) (x i)) (∑ e, g e • ll χ ω (x e)) = g i := by
  have hC := isCl cs χ hM hω ha hx
  have hmem : ∀ i, x i ∈ Finset.univ.image x := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [ip_sum', Finset.sum_eq_single i]
  · rw [ip_smul_r, (galb B W M cs hM χ ω hω _ hC _ (hmem i)).2.1 _ (hmem i), ite_eq_left rfl, mul_one]
  · intro e _ hne
    rw [ip_smul_r, (galb B W M cs hM χ ω hω _ hC _ (hmem i)).2.1 _ (hmem e), ite_eq_right (fun h => hne (inj cs χ hM hω ha hx h).symm), mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

include hM hω ha ha' hx hy in
theorem G_x {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) (i j : B) : G i j = xC χ ω (Finset.univ.image x) (y j) (x i) := by
  unfold xC
  rw [kG cs χ hM hω ha ha' hx hy hG j, coeff cs χ hM hω ha hx (fun e => G e j * ep (x e) (y j)) i, mul_comm, mul_assoc, ep_sq, mul_one]

/-- the expansion of `l_a` in the lifts of `D` in the window `[t_a - 1, t_a + h]` -/
theorem Kexp {K : Matrix B B ℝ} (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hx : Plc χ a x) (hK : IsBack χ a a' K) (i : B) :
    ll χ ω (x i) = ∑ j, K j i • ρ (χ.prod false) (lft χ (-num χ (a i) (a' j)) (xv χ (a' j))) := by
  have := FANCUTF.xexp cs χ hM (a := a') (b := a i) (n := 0) (N := fun j => -num χ (a i) (a' j)) (g := fun j => K j i) (by rw [FANFLIP.lft_zero]; exact hK i)
  rw [FANFLIP.lft_zero] at this
  rw [ll_lab cs χ hω hx, this, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]

/-- the three cases for a lift of `D` -/
theorem Kcases (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hx : Plc χ a x) (hy : Plc χ a' y) (i j : B) :
    ((x i).1 = 0 ∧ (y j).1 = χ.order + 1 ∧ ρ (FANPLACE.gam χ) (ρ (χ.prod false) (lft χ (-num χ (a i) (a' j)) (xv χ (a' j)))) = -ll χ ω (y j)) ∨
    ((x i).1 ≤ (y j).1 + 1 ∧ (y j).1 ≤ (x i).1 + χ.order ∧ ρ (χ.prod false) (lft χ (-num χ (a i) (a' j)) (xv χ (a' j))) = ll χ ω (y j)) ∨
    ((y j).1 + 1 < (x i).1 ∧ ρ (χ.prod false) (lft χ (-num χ (a i) (a' j)) (xv χ (a' j))) = -ll χ ω ((y j).1 + 2, (y j).2)) := by
  have w1 := hx i
  have w2 := hy j
  have hn : num χ (a i) (a' j) = if (x i).1 < (y j).1 - χ.order then 1 else if (x i).1 ≤ (y j).1 + 1 then 0 else -1 := by
    unfold num; rw [levI cs χ hM hω hx, levI cs χ hM hω hy]
  rw [hn]
  split_ifs with h1 h2
  · refine Or.inl ⟨by have := w1.2.1; have := w2.2.2.1; omega, by have := w1.2.1; have := w2.2.2.1; omega, ?_⟩
    rw [← c0gam, FANTWO.lft_gam cs χ, show (-1 : ℤ) + 1 = 0 by norm_num, FANFLIP.lft_zero, map_neg, ll_lab cs χ hω hy]
  · refine Or.inr (Or.inl ⟨h2, by omega, ?_⟩)
    rw [neg_zero, FANFLIP.lft_zero, ll_lab cs χ hω hy]
  · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
    have h3 := FANTWO.lft_gam cs χ 0 (xv χ (a' j))
    rw [FANFLIP.lft_zero, zero_add] at h3
    rw [neg_neg, ll_2, ll_lab cs χ hω hy, ← c0gam, h3, map_neg, neg_neg]

include hM hω ha' hx hy in
/-- the coefficient of a lift at the first time `t_a - 1` of the window is zero -/
theorem K_zero {K : Matrix B B ℝ} (hK : IsBack χ a a' K) (i j : B) (h : (y j).1 + 1 = (x i).1 ∨ ((x i).1 = 0 ∧ (y j).1 = χ.order + 1)) : K j i = 0 := by
  have hD := isCl cs χ hM hω ha' hy
  have hmem : ∀ i, y i ∈ Finset.univ.image y := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hinj := inj cs χ hM hω ha' hy
  have hE := Kexp cs χ hM hω hx hK i
  have hself : ip M (dd χ (y j)) (ll χ ω (y j)) = 1 := by rw [n1e cs χ hM hω (hy j).1 (hy j).1 rfl, ite_eq_left rfl]
  rcases h with h | ⟨h, h'⟩
  · have h1 := congrArg (ip M (dd χ (y j))) hE
    rw [n3 cs χ hM hω (hy j).1 (hx i).1 (Or.inl (by omega)), ip_sum', Finset.sum_eq_single j] at h1
    · rw [ip_smul_r] at h1
      rcases Kcases cs χ hM hω hx hy i j with h2 | h2 | h2
      · have := (hy j).2.1; omega
      · rw [h2.2.2, hself, mul_one] at h1; exact h1.symm
      · omega
    · intro e _ hne
      have hne' : y e ≠ y j := fun h => hne (hinj h)
      rw [ip_smul_r]
      rcases Kcases cs χ hM hω hx hy i e with h2 | h2 | h2
      · have := (hy j).2.1; omega
      · rw [h2.2.2, hD.1.2 _ (hmem e) _ (hmem j) hne' (by omega), mul_zero]
      · rw [h2.2, ip_neg', n4b cs χ hM hω (hy j).1 (hy e).1, hD.1.2 _ (hmem j) _ (hmem e) hne'.symm (by omega), neg_zero, neg_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  · have h1 := congrArg (fun v => ip M (dd χ (y j)) (ρ (FANPLACE.gam χ) v)) hE
    rw [← ll_2, n4b cs χ hM hω (hy j).1 (hx i).1, n3 cs χ hM hω (hx i).1 (hy j).1 (Or.inr (Or.inr (by omega))), neg_zero, map_sum, ip_sum', Finset.sum_eq_single j] at h1
    · rw [map_smul, ip_smul_r] at h1
      rcases Kcases cs χ hM hω hx hy i j with h2 | h2 | h2
      · rw [h2.2.2, ip_neg', hself] at h1; linarith
      · omega
      · omega
    · intro e _ hne
      have hne' : y e ≠ y j := fun h => hne (hinj h)
      rw [map_smul, ip_smul_r]
      rcases Kcases cs χ hM hω hx hy i e with h2 | h2 | h2
      · rw [h2.2.2, ip_neg', n1e cs χ hM hω (hy j).1 (hy e).1 (by omega), ite_eq_right hne'.symm, neg_zero, mul_zero]
      · rw [h2.2.2, ← ll_2, n4b cs χ hM hω (hy j).1 (hy e).1, hD.1.2 _ (hmem j) _ (hmem e) hne'.symm (by omega), neg_zero, mul_zero]
      · have := (hy e).2.1; omega
    · exact fun h => absurd (Finset.mem_univ j) h

include hω in
theorem k_ll {D : Finset (ℤ × B)} (hD : Fam χ ω 0 D) {z : ℤ × B} (h0 : 0 ≤ z.1) : ρ (kk χ D z.1.toNat) ((1 / 2 : ℝ) • ω z.2) = ρ (mm cs χ 0 D z.1.toNat) (ll χ ω z) := by
  rw [mm_kk cs χ hD, show ((z.1.toNat : ℕ) : ℤ) = z.1 by omega]; rfl

include hM hω ha' hx hy in
/-- `k^D_{t_a} ω_i` in the basis `l_b`, `b ∈ D`: the coefficients are `eps(a, b) K_ba` -/
theorem kK {K : Matrix B B ℝ} (hK : IsBack χ a a' K) (i : B) :
    ρ (kk χ (Finset.univ.image y) (x i).1.toNat) ((1 / 2 : ℝ) • ω (x i).2) = ∑ j, (K j i * ep (x i) (y j)) • ll χ ω (y j) := by
  have hD := isCl cs χ hM hω ha' hy
  have hmem : ∀ i, y i ∈ Finset.univ.image y := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [k_ll cs χ hω hD.1 (hx i).2.1, Kexp cs χ hM hω hx hK i, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, mul_smul]
  by_cases hz : K j i = 0
  · rw [hz, zero_smul, zero_smul]
  congr 1
  have h0 := (hx i).2.1
  have h5 := (hy j).2.1
  rcases Kcases cs χ hM hω hx hy i j with h2 | h2 | h2
  · exact absurd (K_zero cs χ hM hω ha' hx hy hK i j (Or.inr ⟨h2.1, h2.2.1⟩)) hz
  · have h3 : (x i).1 ≤ (y j).1 := by
      by_contra h; exact hz (K_zero cs χ hM hω ha' hx hy hK i j (Or.inl (by omega)))
    rw [h2.2.2, mm_late cs χ hD.1 (hmem j) (by omega)]
    unfold ep; rw [ite_eq_left h3, one_smul]
  · rw [h2.2, map_neg, mm_early cs χ hM hω hD.1 (hmem j) _ (by omega)]
    unfold ep; rw [ite_eq_right (by omega), neg_one_smul]

include hM hω ha' hx hy in
theorem K_z {K : Matrix B B ℝ} (hK : IsBack χ a a' K) (i j : B) : K j i = zD χ ω (Finset.univ.image y) (x i) (y j) := by
  unfold zD
  rw [kK cs χ hM hω ha' hx hy hK i, coeff cs χ hM hω ha' hy (fun e => K e i * ep (x i) (y e)) j, mul_comm, mul_assoc, ep_sq, mul_one]

include hM ha ha' in
theorem GKone {G K : Matrix B B ℝ} (hG : IsWindow χ a a' G) (hK : IsBack χ a a' K) : G * K = 1 := by
  have h1 := congrArg ((LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)).mapMatrix) (FANTWO.GK cs χ hM ha ha' hG hK)
  rw [map_mul, map_one] at h1
  have h2 : (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)).mapMatrix (FANTWO.Gz χ a a' G) = G := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, FANTWO.Gz, Matrix.of_apply, LaurentPolynomial.eval₂_C_mul_T]; simp
  have h3 : (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)).mapMatrix (FANTWO.Kz' χ a a' K) = K := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, FANTWO.Kz', Matrix.of_apply, LaurentPolynomial.eval₂_C_mul_T]; simp
  rwa [h2, h3] at h1

theorem lthree : LTHREE := by
  intro B W _ _ M _ _ cs hM χ ω hω a a' x y ha ha' hx hy G K r hG hK hr
  exact ⟨isR_of cs χ hM hω ha ha' hx hy hG hr, G_x cs χ hM hω ha ha' hx hy hG, K_z cs χ hM hω ha' hx hy hK, GKone cs χ hM ha ha' hG hK⟩

end Three

end DSHSIGN

namespace DSHSIGN

open F1 F16 F74 FANPLACE LASTLETTER DSHGAL

open FANCHAR (Lists lft time IsWindow num)

open FANTWO (yG IsTrans IsBack)

open HXT41 (levIdx)

section Wlk

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable {a a' : B → B →₀ ℝ} {x y : B → ℤ × B} (ha : Lists χ a) (ha' : Lists χ a') (hx : Plc χ a x) (hy : Plc χ a' y)

include hM hω ha' hy in
theorem CR_Rr {p : ℤ} (h0 : 0 ≤ p) (h1 : p ≤ χ.order + 1) (v : B →₀ ℝ) :
    ρ (χ.prod false) (FANTRUNC.CR χ a' p v) = Rr cs χ p (Cn (Finset.univ.image y) p) (ρ (χ.prod false) v) := by
  have hinj := inj cs χ hM hω ha' hy
  unfold FANTRUNC.CR Rr
  rw [map_sub, map_sum]
  congr 1
  have e1 : ∀ i, ρ (χ.prod false) (if ((χ.order : ℤ) + 2) ∣ p - levIdx χ (a' i) then
      FANTRUNC.ip M (lft χ ((p - levIdx χ (a' i)) / ((χ.order : ℤ) + 2)) (a' i)) v • lft χ ((p - levIdx χ (a' i)) / ((χ.order : ℤ) + 2)) (a' i) else 0) =
      if (y i).1 = p then ip M (dd χ (y i)) (ρ (χ.prod false) v) • dd χ (y i) else 0 := fun i => by
    have hl := levI cs χ hM hω hy i
    have hw := hy i
    rw [hl]
    by_cases h : (y i).1 = p
    · rw [ite_eq_left h, h, sub_self, ite_eq_left (dvd_zero _), Int.zero_ediv, FANFLIP.lft_zero, map_smul, ← hw.2.2.2, hw.2.2.2]
      congr 1
      exact (ip_rep cs (χ.prod false) (a' i) v).symm
    · rw [ite_eq_right h, ite_eq_right, map_zero]
      intro hd
      have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; have := hw.2.1; have := hw.2.2.1; constructor <;> omega)
      omega
  rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (y i).2) (fun i hi => ?_) (fun i hi j hj e => ?_) (fun j hj => ?_) fun i hi => ?_
  · exact mem_Cn'.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, Prod.ext (Finset.mem_filter.1 hi).2 rfl⟩)
  · exact hinj (Prod.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm) e)
  · obtain ⟨i, -, e⟩ := Finset.mem_image.1 (mem_Cn'.1 hj)
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [e]⟩, by rw [e]⟩
  · rw [show ((p, (y i).2) : ℤ × B) = y i from Prod.ext (Finset.mem_filter.1 hi).2.symm rfl]

include hM hω ha' hy in
theorem walk_mm (t : ℕ) (ht : (t : ℤ) ≤ χ.order + 1) (v : B →₀ ℝ) : ρ (χ.prod false) (FANTRUNC.walk χ a' t v t) = ρ (mm cs χ 0 (Finset.univ.image y) t) (ρ (χ.prod false) v) := by
  have hD := isCl cs χ hM hω ha' hy
  have key : ∀ k n : ℕ, n + k = t → ρ (mm cs χ 0 (Finset.univ.image y) n) (ρ (χ.prod false) (FANTRUNC.walk χ a' t v k)) = ρ (mm cs χ 0 (Finset.univ.image y) t) (ρ (χ.prod false) v) := by
    intro k
    induction k with
    | zero => intro n hn; rw [show n = t by omega]; rfl
    | succ k ih =>
      intro n hn
      rw [← ih (n + 1) (by omega)]
      show ρ _ (ρ _ (FANTRUNC.CR χ a' (t - (k + 1)) (FANTRUNC.walk χ a' t v k))) = ρ (mm cs χ 0 (Finset.univ.image y) n * Re cs χ (0 + n) (Cn (Finset.univ.image y) (0 + n))) _
      rw [CR_Rr cs χ hM hω ha' hy (by omega) (by omega), mulA, Re_ap cs χ (Cn_pl cs χ hD.1 _), show (0 + (n : ℤ)) = t - (k + 1) by omega]
  have h := key t 0 (by omega)
  rw [← h]
  exact (F16.Glue.geometricRepresentation_one_apply cs _).symm

include hM hω ha ha' hx hy in
/-- `r⁻¹ l_a = k^D_{t_a} ω_i` -/
theorem inv_of {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {r : W} (hr : IsTrans χ a a' G 0 r) (i : B) :
    ρ (χ.prod false * r * χ.prod false)⁻¹ (ll χ ω (x i)) = ρ (kk χ (Finset.univ.image y) (x i).1.toNat) ((1 / 2 : ℝ) • ω (x i).2) := by
  have hD := isCl cs χ hM hω ha' hy
  have h0 := (hx i).2.1
  have h1 := (((FANTWO.unitProof_FANTWO B W M cs hM χ a a' G ha ha' hG).2.2.1 0 r hr).2.2) i 0 (by rw [lev cs χ hM hω hx]; exact h0)
    (by rw [lev cs χ hM hω hx, zero_add]; exact (hx i).2.2.1)
  rw [FANFLIP.lft_zero, lev cs χ hM hω hx, sub_zero] at h1
  have h2 := walk_mm cs χ hM hω ha' hy (x i).1.toNat (by have := (hx i).2.2.1; omega) (xv χ (a i))
  rw [show (((x i).1.toNat : ℕ) : ℤ) = (x i).1 by omega] at h2
  have e : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_left (HXT190.colour_prod_sq cs χ false)
  rw [k_ll cs χ hω hD.1 h0, ll_lab cs χ hω hx, ← h2, ← h1, mul_inv_rev, mul_inv_rev, e, mulA, mulA, c0c0]

end Wlk

section Cl

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable {C D : Finset (ℤ × B)}

include hM hω in
theorem lin_ext (hC : IsCl χ ω C) {f g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)} (h : ∀ c ∈ C, f (ll χ ω c) = g (ll χ ω c)) : f = g := LinearMap.ext fun v => by
  rw [exp_ll cs χ hM hω hC.1 hC.2 v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun c hc => by rw [map_smul, map_smul, h c hc]

include hM hω in
theorem isR_unique (hD : IsCl χ ω D) {R R' : W} (h : IsR χ ω C D R) (h' : IsR χ ω C D R') : R = R' :=
  F16.Glue.geometricRepresentation_injective cs (lin_ext cs χ hM hω hD fun b hb => by rw [h b hb, h' b hb])

theorem lthrees : LTHREES := by
  classical
  intro B W _ _ M _ _ cs hM χ ω hω C D hC hD
  obtain ⟨a, x, ha, hx, rfl⟩ := (dict B W M cs hM χ ω hω).2.2 C hC
  obtain ⟨a', y, ha', hy, rfl⟩ := (dict B W M cs hM χ ω hω).2.2 D hD
  obtain ⟨G, hG⟩ : ∃ G, IsWindow χ a a' G := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1.exists
  obtain ⟨r, hr⟩ := FANTWO.trans_exists cs χ hM ha ha' hG 0
  obtain ⟨K, hK, -⟩ := FANTWO.K_exists cs χ hM ha ha' hG
  have hR := isR_of cs χ hM hω ha ha' hx hy hG hr
  have hGK := GKone cs χ hM ha ha' hG hK
  have hKG : K * G = 1 := mul_eq_one_comm.1 hGK
  have hix := inj cs χ hM hω ha hx
  have hiy := inj cs χ hM hω ha' hy
  refine ⟨⟨_, hR, fun R' h' => isR_unique cs χ hM hω hD h' hR⟩, fun R h' z hz => ?_, fun z hz e he => ?_, fun z hz e he => ?_⟩
  · rw [isR_unique cs χ hM hω hD h' hR]
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact inv_of cs χ hM hω ha ha' hx hy hG hr i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
    rw [Finset.sum_image fun _ _ _ _ h => hiy h]
    have h1 := congrFun (congrFun hGK i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [Finset.sum_congr rfl fun k _ => by rw [← G_x cs χ hM hω ha ha' hx hy hG i k, ← K_z cs χ hM hω ha' hx hy hK j k], h1]
    exact if_congr ⟨fun h => by rw [h], fun h => hix h⟩ rfl rfl
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
    rw [Finset.sum_image fun _ _ _ _ h => hix h]
    have h1 := congrFun (congrFun hKG i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [Finset.sum_congr rfl fun k _ => by rw [← G_x cs χ hM hω ha ha' hx hy hG k j, ← K_z cs χ hM hω ha' hx hy hK k i], h1]
    exact if_congr ⟨fun h => by rw [h], fun h => hiy h⟩ rfl rfl

include hM hω in
/-- an element that fixes `l_e` for `e ∈ C - a` is `1` or the reflection in `β_a` -/
theorem refl_or (hC : IsCl χ ω C) {a : ℤ × B} (ha : a ∈ C) {g τ : W} (hτ : ∀ v, ρ τ v = sr M (be χ C a) v) (h : ∀ e ∈ C, e ≠ a → ρ g (ll χ ω e) = ll χ ω e) : g = 1 ∨ g = τ := by
  obtain ⟨b1, b2, -⟩ := galb B W M cs hM χ ω hω C hC a ha
  have hp := hC.1.1 a ha
  have hbc := be_bc cs χ hC.1 hp.1 hp.2.1
  obtain ⟨β, hβ⟩ : ∃ β, β = be χ C a := ⟨_, rfl⟩
  rw [← hβ] at b1 b2 hτ hbc
  have h2 := ip_root cs b1
  have haa : ip M β (ll χ ω a) = 1 := by rw [b2 a ha, ite_eq_left rfl]
  have h3 := exp_bc cs χ hM hω hC.1 hC.2 (ρ g β)
  rw [Finset.sum_eq_single a (fun e he hne => by
      rw [← h e he hne, ip_rep, b2 e he, ite_eq_right hne.symm, zero_smul]) (fun h' => absurd ha h'), ← hbc] at h3
  obtain ⟨c, hc⟩ : ∃ c, c = ip M (ρ g β) (ll χ ω a) := ⟨_, rfl⟩
  rw [← hc] at h3
  have h4 : c * c = 1 := by
    have h5 : ip M (ρ g β) (ρ g β) = 2 := by rw [ip_rep]; exact h2
    rw [h3, ip_smul, ip_smul_r, h2] at h5; linarith
  have h6 : ρ g (ll χ ω a - (1 / 2 : ℝ) • β) = ll χ ω a - (1 / 2 : ℝ) • β := by
    have h7 := exp_ll cs χ hM hω hC.1 hC.2 (ll χ ω a - (1 / 2 : ℝ) • β)
    rw [← Finset.add_sum_erase _ _ ha, ← hbc, ip_sub', ip_smul_r, h2, haa, show (1 : ℝ) - 1 / 2 * 2 = 0 by norm_num, zero_smul, zero_add] at h7
    rw [h7, map_sum]
    exact Finset.sum_congr rfl fun e he => by rw [map_smul, h e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he)]
  have h8 : ρ g (ll χ ω a) = ll χ ω a - (1 / 2 : ℝ) • β + (c / 2) • β := by
    have : ll χ ω a = (ll χ ω a - (1 / 2 : ℝ) • β) + (1 / 2 : ℝ) • β := by abel
    conv_lhs => rw [this]
    rw [map_add, h6, map_smul, h3]; module
  rcases mul_self_eq_one_iff.1 h4 with h9 | h9
  · refine Or.inl (F16.Glue.geometricRepresentation_injective cs (lin_ext cs χ hM hω hC fun e he => ?_))
    rw [F16.Glue.geometricRepresentation_one_apply]
    by_cases hne : e = a
    · subst hne; rw [h8, h9]; module
    · exact h e he hne
  · refine Or.inr (F16.Glue.geometricRepresentation_injective cs (lin_ext cs χ hM hω hC fun e he => ?_))
    rw [hτ]; unfold sr
    by_cases hne : e = a
    · subst hne; rw [h8, h9, haa]; module
    · rw [h e he hne, b2 e he, ite_eq_right (Ne.symm hne), zero_smul, sub_zero]

variable {C' : Finset (ℤ × B)} {a a' : ℤ × B}

theorem flip_symm (h : IsFlip χ ω C C' a a') : IsFlip χ ω C' C a' a := by
  obtain ⟨h1, h2, h3, h4, rfl⟩ := h
  refine ⟨h2, h1, Finset.mem_insert_self _ _, fun h5 => ?_, ?_⟩
  · rcases Finset.mem_insert.1 h5 with h6 | h6
    · exact h4 (h6 ▸ h3)
    · exact (Finset.mem_erase.1 h6).1 rfl
  · rw [Finset.erase_insert (fun h5 => h4 (Finset.mem_of_mem_erase h5)), Finset.insert_erase h3]

include hM hω in
/-- Lemma 2 (d) for both orders of the times of `a`, `a'` -/
theorem flip_all (h : IsFlip χ ω C C' a a') (t : ℕ) (v : B →₀ ℝ) :
    ((InMs a a' t) → ρ (kk χ C' t) v = sr M (be χ C a) (ρ (kk χ C t) v)) ∧ (¬ InMs a a' t → ρ (kk χ C' t) v = ρ (kk χ C t) v) := by
  have hne := (galc B W M cs hM χ ω hω C C' a a' h).1
  unfold InMs
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have h2 := (gald B W M cs hM χ ω hω C C' a a' h h1).1 t v
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · rw [h2, ite_eq_left (by omega)]
    · rw [h2, ite_eq_right (by omega)]
  · have h' := flip_symm cs χ h
    have h2 := gald B W M cs hM χ ω hω C' C a' a h' h1
    have hr := ip_root cs (galb B W M cs hM χ ω hω C' h'.1 a' h'.2.2.1).1
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · rw [h2.1 t v, ite_eq_left (by omega), h2.2.1, sr_neg, sr_sr hr]
    · rw [h2.1 t v, ite_eq_right (by omega)]

omit [Group W] [Finite W] in
theorem sr_fix {β v : B →₀ ℝ} (hβ : ip M β β = 2) (h : sr M β v = v) : ip M β v = 0 := by
  have h1 : ip M β v • β = 0 := by unfold sr at h; exact sub_eq_self.1 h
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact h2
  · rw [h2, ip_zero'] at hβ; norm_num at hβ

include hM hω in
/-- `sgn(β_a) ⟨β_a, k_t ω_i⟩` is `≥ 0` for `t ≤ t_a'` and `≤ 0` for `t > t_a'` -/
theorem sgn_z (h : IsFlip χ ω C C' a a') (t : ℕ) (ht : t ≤ χ.order + 2) (i : B) :
    ((t : ℤ) ≤ a'.1 → 0 ≤ sg a a' * ip M (be χ C a) (ρ (kk χ C t) ((1 / 2 : ℝ) • ω i))) ∧ (a'.1 < t → sg a a' * ip M (be χ C a) (ρ (kk χ C t) ((1 / 2 : ℝ) • ω i)) ≤ 0) := by
  obtain ⟨h1, -, h2, h3, h4⟩ := galc B W M cs hM χ ω hω C C' a a' h
  have e : sg a a' * ip M (be χ C a) (ρ (kk χ C t) ((1 / 2 : ℝ) • ω i)) = ip M (be χ C a') (ρ (kk χ C t) ((1 / 2 : ℝ) • ω i)) := by
    unfold sg
    rcases lt_or_gt_of_ne h1 with h5 | h5
    · rw [ite_eq_left h5, one_mul, h2 h5]
    · rw [ite_eq_right (by omega), h3 h5, ip_neg, neg_one_mul]
  rw [e]; exact h4 t ht i

end Cl

theorem foura : FOURA := by
  intro B W _ _ M _ _ cs hM χ ω hω C C' a a' hF
  have hne := (galc B W M cs hM χ ω hω C C' a a' hF).1
  have hF' := hF
  obtain ⟨hC, hC', ha, ha', e⟩ := hF'
  have hr := ip_root cs (galb B W M cs hM χ ω hω C hC a ha).1
  have h1 : ∀ b : ℤ × B, Pl χ b → 0 ≤ b.1 → b.1 ≤ χ.order + 1 →
      (InM a a' b.1 → 0 ≤ sg a a' * xC χ ω C b a) ∧ (¬ InM a a' b.1 → sg a a' * xC χ ω C b a ≤ 0) := fun b hb h0 hh => by
    obtain ⟨p1, p2⟩ := sgn_z cs χ hM hω hF (b.1 + 1).toNat (by omega) b.2
    unfold InM xC ep
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases h2 : a.1 ≤ b.1
      · rw [ite_eq_left h2, one_mul]; exact p1 (by omega)
      · rw [ite_eq_right h2, neg_one_mul, mul_neg]; exact neg_nonneg.2 (p2 (by omega))
    · by_cases h2 : a.1 ≤ b.1
      · rw [ite_eq_left h2, one_mul]; exact p2 (by omega)
      · rw [ite_eq_right h2, neg_one_mul, mul_neg]; exact neg_nonpos.2 (p1 (by omega))
  refine ⟨h1, fun D hD R R' τ hR hR' hτ => ?_⟩
  have hin : ∀ b : ℤ × B, 0 ≤ b.1 → (InMs a a' ((b.1 + 1).toNat : ℤ) ↔ InM a a' b.1) := fun b h0 => by unfold InMs InM; omega
  have hz : ∀ b ∈ D, F16.CoxeterSystem.geometricRepresentation cs R' (ll χ ω b) = F16.CoxeterSystem.geometricRepresentation cs R (ll χ ω b) → InM a a' b.1 → xC χ ω C b a = 0 := fun b hb e1 h2 => by
    have hp := hD.1.1 b hb
    rw [hR' b hb, hR b hb, (flip_all cs χ hM hω hF _ _).1 ((hin b hp.2.1).2 h2)] at e1
    unfold xC; rw [sr_fix hr e1, mul_zero]
  have hz' : ∀ b ∈ D, F16.CoxeterSystem.geometricRepresentation cs R' (ll χ ω b) = sr M (be χ C a) (F16.CoxeterSystem.geometricRepresentation cs R (ll χ ω b)) → ¬ InM a a' b.1 → xC χ ω C b a = 0 := fun b hb e1 h2 => by
    have hp := hD.1.1 b hb
    rw [hR' b hb, hR b hb, (flip_all cs χ hM hω hF _ _).2 (mt (hin b hp.2.1).1 h2)] at e1
    unfold xC; rw [sr_fix hr e1.symm, mul_zero]
  refine ⟨?_, fun h2 => ⟨fun b hb => hz b hb (by rw [h2]), fun b hb => ?_⟩, fun h2 => ⟨fun b hb => hz' b hb (by rw [h2, mulA, hτ]), fun b hb => ?_⟩⟩
  · have h3 : ∀ e ∈ C, e ≠ a → F16.CoxeterSystem.geometricRepresentation cs (R' * R⁻¹) (ll χ ω e) = ll χ ω e := fun f hf hne' => by
      have hf' : f ∈ C' := by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne', hf⟩)
      rw [mulA, (lthrees B W M cs hM χ ω hω C D hC hD).2.1 R hR f hf, ← (lthrees B W M cs hM χ ω hω C' D hC' hD).2.1 R' hR' f hf', ap_inv]
    rcases refl_or cs χ hM hω hC ha hτ h3 with h4 | h4
    · exact Or.inl (mul_inv_eq_one.1 h4)
    · exact Or.inr (mul_inv_eq_iff_eq_mul.1 h4)
  · have hp := hD.1.1 b hb
    by_cases h3 : InM a a' b.1
    · rw [hz b hb (by rw [h2]) h3, mul_zero]
    · exact (h1 b hp.1 hp.2.1 (by have := hp.2.2; omega)).2 h3
  · have hp := hD.1.1 b hb
    by_cases h3 : InM a a' b.1
    · exact (h1 b hp.1 hp.2.1 (by have := hp.2.2; omega)).1 h3
    · rw [hz' b hb (by rw [h2, mulA, hτ]) h3, mul_zero]

theorem fourb : FOURB := by
  intro B W _ _ M _ _ cs hM χ ω hω D D' b b' hF
  have hne := (galc B W M cs hM χ ω hω D D' b b' hF).1
  have hF' := hF
  obtain ⟨hD, hD', hb, hb', e⟩ := hF'
  have hr := ip_root cs (galb B W M cs hM χ ω hω D hD b hb).1
  have h1 : ∀ a : ℤ × B, Pl χ a → 0 ≤ a.1 → a.1 ≤ χ.order + 1 →
      (InMs b b' a.1 → sg b b' * zD χ ω D a b ≤ 0) ∧ (¬ InMs b b' a.1 → 0 ≤ sg b b' * zD χ ω D a b) := fun a ha h0 hh => by
    obtain ⟨p1, p2⟩ := sgn_z cs χ hM hω hF a.1.toNat (by omega) a.2
    unfold InMs zD ep
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases h2 : a.1 ≤ b.1
      · rw [ite_eq_left h2, one_mul]; exact p2 (by omega)
      · rw [ite_eq_right h2, neg_one_mul, mul_neg]; exact neg_nonpos.2 (p1 (by omega))
    · by_cases h2 : a.1 ≤ b.1
      · rw [ite_eq_left h2, one_mul]; exact p1 (by omega)
      · rw [ite_eq_right h2, neg_one_mul, mul_neg]; exact neg_nonneg.2 (p2 (by omega))
  refine ⟨h1, fun C hC R R' τ hR hR' hτ => ?_⟩
  have hiR := (lthrees B W M cs hM χ ω hω C D hC hD).2.1 R hR
  have hiR' := (lthrees B W M cs hM χ ω hω C D' hC hD').2.1 R' hR'
  have hin : ∀ a : ℤ × B, 0 ≤ a.1 → (InMs b b' (a.1.toNat : ℤ) ↔ InMs b b' a.1) := fun a h0 => by unfold InMs; omega
  have hτ2 : ∀ v, F16.CoxeterSystem.geometricRepresentation cs τ⁻¹ v = sr M (be χ D b) v := fun v => by
    have h2 : v = F16.CoxeterSystem.geometricRepresentation cs τ (sr M (be χ D b) v) := by rw [hτ, sr_sr hr]
    conv_lhs => rw [h2]
    rw [inv_ap]
  have hz : ∀ a ∈ C, R' = R → InMs b b' a.1 → zD χ ω D a b = 0 := fun a ha e1 h2 => by
    have hp := hC.1.1 a ha
    have h3 := hiR' a ha
    rw [e1, hiR a ha, (flip_all cs χ hM hω hF _ _).1 ((hin a hp.2.1).2 h2)] at h3
    unfold zD; rw [sr_fix hr h3.symm, mul_zero]
  have hz' : ∀ a ∈ C, R' = R * τ → ¬ InMs b b' a.1 → zD χ ω D a b = 0 := fun a ha e1 h2 => by
    have hp := hC.1.1 a ha
    have h3 := hiR' a ha
    rw [e1, mul_inv_rev, mulA, hiR a ha, hτ2, (flip_all cs χ hM hω hF _ _).2 (mt (hin a hp.2.1).1 h2)] at h3
    unfold zD; rw [sr_fix hr h3, mul_zero]
  refine ⟨?_, fun h2 => ⟨fun a ha => hz a ha h2, fun a ha => ?_⟩, fun h2 => ⟨fun a ha => hz' a ha h2, fun a ha => ?_⟩⟩
  · have h3 : ∀ f ∈ D, f ≠ b → F16.CoxeterSystem.geometricRepresentation cs (R⁻¹ * R') (ll χ ω f) = ll χ ω f := fun f hf hne' => by
      have hf' : f ∈ D' := by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne', hf⟩)
      rw [mulA, hR' f hf', ← hR f hf, inv_ap]
    rcases refl_or cs χ hM hω hD hb hτ h3 with h4 | h4
    · exact Or.inl (inv_mul_eq_one.1 h4).symm
    · exact Or.inr (inv_mul_eq_iff_eq_mul.1 h4)
  · have hp := hC.1.1 a ha
    by_cases h3 : InMs b b' a.1
    · rw [hz a ha h2 h3, mul_zero]
    · exact (h1 a hp.1 hp.2.1 (by have := hp.2.2; omega)).2 h3
  · have hp := hC.1.1 a ha
    by_cases h3 : InMs b b' a.1
    · exact (h1 a hp.1 hp.2.1 (by have := hp.2.2; omega)).1 h3
    · rw [hz' a ha h2 h3, mul_zero]

theorem unitProof_DSHSIGN : UNIT_DSHSIGN := ⟨dict, lthree, lthrees, foura, fourb⟩

end DSHSIGN
