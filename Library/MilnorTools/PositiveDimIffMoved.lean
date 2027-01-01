/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.CompEqOfCommon
import all Library.MilnorTools.PCEqInterHOfIsComp
import all Library.MilnorTools.RootFixedOfCommute
public import Library.MilnorTools.MarkedChamberCoordinates

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Weighted flags of a flat

HAND PROOF of `unitProof_P2C12`. Let `X` be a flat of the arrangement of `W`, `W_Y` the pointwise stabilizer of a flat `Y`, and `χ` the characteristic polynomials.
1. `flag_rank`. In a saturated flag of length `dim X` from the zero flat to `X`, the flat number `i` has the dimension `i`.
2. `unique_component_of_step`, `positive_dim_iff_moved`. For one step `Y < Z` the dimensions that the components of `W_Y` gain have the sum 1. So exactly one component of `W_Y` has a reflection that does not fix `Z`.
3. For `Y ≤ X` let `P(Y, X)` be the product over the components `C` of `W_Y` of `(-1)^(d_C) χ_C(-m h_C - 1)`. Then `P(X, X) = 1` (`value_diag`) and `P(0, X) = (-1)^(dim X) χ_X(-mh - 1)` (`value_bottom`).
4. `component_recursion`. For one component, `d_C` times its factor is `m h_C + 2` times the sum, over the lines in the interval of `C`, of the values above the line. The component is carried to an irreducible standard parabolic subgroup (`standard_base`, `standard_lift`, `recursion_in_lift`). There this is the recursion theorem for flats, with the Möbius functions transported (`component_factor_transport`).
5. `line_equiv`, `value_refine`, `line_rec_of_components`. A flat below `X` that has one dimension more than `Y` is the same as a component `C` and a line in its interval. The components above it are the parts of the components of `W_Y`. Multiply step 4 by the factors of the other components and add: `(dim X - dim Y) P(Y, X) = ∑_Z (m h(Y, Z) + 2) P(Z, X)`.
6. `path_sum_of_rec`, `weighted_flags`. By induction on `dim X - dim Y`, the number `(dim X)! P(0, X)` is the sum over the saturated flags of the products of the numbers `m h_i + 2`.

FIDELITY STATEMENT. This is a support file . The paper does not print its theorem. The definition `COR12` has a clause on exactly one component. In Lean `m` is an arbitrary integer, the dimension of the quotient is a `finrank`, and the sum over the flags is a finite sum over the functions that are saturated flags.
-/

namespace P2C12

open Finset F1 F16

/-- `Q_0 ⊊ ... ⊊ Q_k` is a saturated flag of the flat `X`: flats, `Q_0 = 0`, `Q_k = X`, strictly increasing. -/
def IsSatFlag {B W : Type} [Group W] [Fintype B] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ))
    (k : ℕ) (Q : Fin (k + 1) → Submodule ℝ (B →₀ ℝ)) : Prop :=
  (∀ i, P2T1.IsFlat cs (Q i)) ∧ Q 0 = ⊥ ∧ Q (Fin.last k) = X ∧ ∀ i : Fin k, Q i.castSucc < Q i.succ

/-- `h_i` for the step `Y = Q_(i-1) ⊊ Z = Q_i`: the Coxeter number of the component of `W_Y` that has a reflection not
fixing `Z` (summed over such components; exactly one by part (a) of the statement). -/
noncomputable def hFlag {B W : Type} [Group W] [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (Y Z : Submodule ℝ (B →₀ ℝ)) : ℚ :=
  ∑ᶠ (C : Set W) (_ : P2L1F.IsComp cs Y C ∧ ∃ t ∈ C, ¬ Z ≤ PRINTBR.fixSp cs t), P2L1F.coxNumC cs C

/-- (with the clause "exactly one component" of the paragraph before it). -/
def COR12 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X →
      (∀ Q : Fin (Module.finrank ℝ X + 1) → Submodule ℝ (B →₀ ℝ), IsSatFlag cs X (Module.finrank ℝ X) Q →
        ∀ i : Fin (Module.finrank ℝ X),
          ∃! C : Set W, P2L1F.IsComp cs (Q i.castSucc) C ∧ ∃ t ∈ C, ¬ Q i.succ ≤ PRINTBR.fixSp cs t) ∧
      ∀ m : ℤ,
        ((Module.finrank ℝ X).factorial : ℚ) *
            ((-1) ^ Module.finrank ℝ X * (P2T1.chiX cs μ X (-m * (P2L2.hC χ : ℤ) - 1) : ℚ)) =
          ∑ᶠ (Q : Fin (Module.finrank ℝ X + 1) → Submodule ℝ (B →₀ ℝ)) (_ : IsSatFlag cs X (Module.finrank ℝ X) Q),
            ∏ i : Fin (Module.finrank ℝ X), ((m : ℚ) * hFlag cs (Q i.castSucc) (Q i.succ) + 2)

def UNIT_P2C12 : Prop := COR12

end P2C12

namespace HXP2C12Aux

open Finset P2L1F P2C12

open private PC_isCFlat le_PC component_rank_difference CompIndex flatIndexFintype from Library.MilnorTools.RootFixedOfCommute

variable {B W : Type} [Fintype B] [Group W] [Fintype W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "Space" => Submodule ℝ (B →₀ ℝ)

local notation "dim" => Module.finrank ℝ

omit [Fintype W] in
theorem flag_rank {X : Space} {Q : Fin (dim X + 1) → Space}
    (hf : IsSatFlag cs X (dim X) Q) (i : Fin (dim X + 1)) : dim (Q i) = i.val := by
  have hm : StrictMono Q := Fin.strictMono_iff_lt_succ.mpr hf.2.2.2
  have bound (j : Fin (dim X + 1)) : dim (Q j) ≤ dim X := by
    rw [← hf.2.2.1]
    exact Submodule.finrank_mono (hm.monotone (Fin.le_last j))
  let d (j : Fin (dim X + 1)) : Fin (dim X + 1) := ⟨dim (Q j), Nat.lt_succ_of_le (bound j)⟩
  have hd : StrictMono d := fun _ _ h => Submodule.finrank_lt_finrank_of_lt (hm h)
  exact congrArg Fin.val (congrFun hd.eq_id i)

theorem positive_dim_iff_moved (C : Set W) (X : Space) :
    0 < dimXC cs C X ↔ ∃ t ∈ C, ¬ X ≤ PRINTBR.fixSp cs t := by
  classical
  rw [component_rank_difference]
  constructor
  · intro h
    by_contra! hn
    have e : {t | t ∈ C ∧ X ≤ PRINTBR.fixSp cs t} = C :=
      Set.ext fun t => ⟨And.left, fun ht => ⟨ht, hn t ht⟩⟩
    rw [PC, e, Nat.sub_self] at h
    exact (Nat.lt_irrefl 0) h
  · rintro ⟨t, ht, hmove⟩
    apply Nat.sub_pos_of_lt
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (HXP2L1FAux.interH_le_cflat cs (PC_isCFlat cs C X)) ?_
    intro e
    apply hmove
    exact (le_PC cs C X).trans (e ▸ (show interH cs C ≤ PRINTBR.fixSp cs t from iInf₂_le t ht))

/-- The component dimensions are nonnegative and sum to the dimension gained in this step. -/
theorem unique_component_of_step {Y Z : Space} (hY : P2T1.IsFlat cs Y)
    (hZ : P2T1.IsFlat cs Z) (hle : Y ≤ Z) (hd : dim Y + 1 = dim Z) :
    ∃! C : Set W, IsComp cs Y C ∧ ∃ t ∈ C, ¬ Z ≤ PRINTBR.fixSp cs t := by
  classical
  let I := {C : Set W // IsComp cs Y C}
  let : Fintype I := Fintype.ofFinite I
  let d (a : I) := dimXC cs a.val Z
  have h := HXP2C3Aux.component_dimension cs hY hZ hle
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype] at h
  have hs : ∑ a : I, d a = 1 := by
    change (∑ a : I, d a) + dim Y = dim Z at h
    omega
  obtain ⟨c, hc⟩ : ∃ c : I, 0 < d c := by
    by_contra! hn
    have hz (c : I) : d c = 0 := Nat.eq_zero_of_le_zero (hn c)
    simp [hz] at hs
  refine ⟨c.val, ⟨c.property, (positive_dim_iff_moved cs _ _).mp hc⟩, ?_⟩
  rintro D ⟨hD, ht⟩
  let a : I := ⟨D, hD⟩
  have ha : 0 < d a := (positive_dim_iff_moved cs _ _).mpr ht
  suffices a = c from congrArg Subtype.val this
  by_contra ne
  have mem : a ∈ (univ : Finset I).erase c := mem_erase.mpr ⟨ne, mem_univ _⟩
  have lb : d a ≤ ∑ j ∈ (univ : Finset I).erase c, d j :=
    single_le_sum (fun j _ => Nat.zero_le (d j)) mem
  have total := sum_erase_add (univ : Finset I) d (mem_univ c)
  omega

theorem flag_component {X : Space} {Q : Fin (dim X + 1) → Space}
    (hf : IsSatFlag cs X (dim X) Q) (i : Fin (dim X)) :
    ∃! C : Set W, IsComp cs (Q i.castSucc) C ∧ ∃ t ∈ C, ¬ Q i.succ ≤ PRINTBR.fixSp cs t := by
  apply unique_component_of_step cs (hf.1 _) (hf.1 _) (hf.2.2.2 i).le
  rw [flag_rank cs hf, flag_rank cs hf]
  rfl

section Chains

open Classical

variable [DecidableEq B]

private abbrev Flat := {Z : Space // P2T1.IsFlat cs Z}

attribute [local instance] flatIndexFintype

private abbrev Step (Y Z : Flat cs) := Y ≤ Z ∧ dim Z.val = dim Y.val + 1

private abbrev Next (Y X : Flat cs) := {Z : Flat cs // Step cs Y Z ∧ Z ≤ X}

private abbrev Path (n : ℕ) (Y X : Flat cs) :=
  {Q : Fin (n+1) → Flat cs // Q 0 = Y ∧ Q (Fin.last n) = X ∧
    ∀ i : Fin n, Step cs (Q i.castSucc) (Q i.succ)}

private noncomputable abbrev edgeWeight (m : ℤ) (Y Z : Flat cs) : ℚ := (m : ℚ) * hFlag cs Y.val Z.val + 2

private noncomputable abbrev pathWeight (m : ℤ) {n : ℕ} {Y X : Flat cs} (p : Path cs n Y X) : ℚ :=
  ∏ i : Fin n, edgeWeight cs m (p.val i.castSucc) (p.val i.succ)

/-- Deleting the initial flat identifies a path with its first successor and the path above it. -/
private def pathSplit (n : ℕ) (Y X : Flat cs) :
    Path cs (n+1) Y X ≃ (Σ Z : Next cs Y X, Path cs n Z.val X) where
  toFun p := by
    let Z := p.val (0 : Fin (n+1)).succ
    have mono : Monotone p.val := Fin.monotone_iff_le_succ.mpr (fun i => (p.property.2.2 i).1)
    have first : Step cs Y Z := p.property.1 ▸ p.property.2.2 0
    have last : Z ≤ X := p.property.2.1 ▸ mono (Fin.le_last _)
    exact ⟨⟨Z, first, last⟩, fun j => p.val j.succ, rfl, p.property.2.1,
      fun i => p.property.2.2 i.succ⟩
  invFun p := by
    refine ⟨Fin.cons Y p.2.val, Fin.cons_zero _ _, ?_, ?_⟩
    · simpa only [Fin.cons_last] using p.2.property.2.1
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change Step cs Y (p.2.val 0)
        rw [p.2.property.1]
        exact p.1.property.1
      · exact p.2.property.2.2 j
  left_inv p := by
    apply Subtype.ext
    funext i
    exact Fin.cases p.property.1.symm (fun _ => rfl) i
  right_inv := by
    rintro ⟨⟨Z, hZ⟩, ⟨q, hq, hlast, hstep⟩⟩
    change q 0 = Z at hq
    subst Z
    rfl

private theorem path_sum_succ (m : ℤ) (n : ℕ) (Y X : Flat cs) :
    (∑ p : Path cs (n+1) Y X, pathWeight cs m p) =
      ∑ Z : Next cs Y X, edgeWeight cs m Y Z.val * ∑ q : Path cs n Z.val X, pathWeight cs m q := by
  classical
  let e := pathSplit cs n Y X
  rw [← e.symm.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro Z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  change edgeWeight cs m Y (q.val 0) * _ = _
  rw [q.property.1]
  rfl

private theorem path_sum_diagonal (m : ℤ) (Y : Flat cs) :
    (∑ p : Path cs 0 Y Y, pathWeight cs m p) = 1 := by
  classical
  let c : Path cs 0 Y Y := ⟨fun _ => Y, rfl, rfl, Fin.elim0⟩
  have he (p : Path cs 0 Y Y) : p = c := by
    apply Subtype.ext
    funext j
    rw [show j = 0 from Fin.ext (by have := j.isLt; omega)]
    exact p.property.1
  rw [Fintype.sum_eq_single c (fun p hp => (hp (he p)).elim)]
  simp [pathWeight]

private theorem path_sum_of_rec (m : ℤ) (P : Flat cs → Flat cs → ℚ)
    (diagonal : ∀ X, P X X = 1)
    (rec : ∀ (Y X : Flat cs) (n : ℕ), Y ≤ X → dim X.val = dim Y.val + (n+1) →
      (n+1 : ℕ) * P Y X = ∑ Z : Next cs Y X, edgeWeight cs m Y Z.val * P Z.val X)
    (n : ℕ) {Y X : Flat cs} (le : Y ≤ X) (rank : dim X.val = dim Y.val + n) :
    (n.factorial : ℚ) * P Y X = ∑ p : Path cs n Y X, pathWeight cs m p := by
  classical
  induction n generalizing Y with
  | zero =>
    have e : Y = X := Subtype.ext (Submodule.eq_of_le_of_finrank_le le (by omega))
    subst Y
    simp [diagonal, path_sum_diagonal]
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n+1 : ℕ) : ℚ), mul_assoc,
      rec Y X n le rank, Finset.mul_sum, path_sum_succ]
    apply Finset.sum_congr rfl
    intro Z _
    rw [mul_left_comm]
    exact congrArg _ (ih Z.property.2 (by have := Z.property.1.2; omega))

private theorem sum_frozen_flags (m : ℤ) (X : Flat cs) (hb : P2T1.IsFlat cs (⊥ : Space)) :
    (∑ p : Path cs (dim X.val) ⟨⊥, hb⟩ X, pathWeight cs m p) =
      ∑ᶠ (Q : Fin (dim X.val + 1) → Space) (_ : IsSatFlag cs X.val (dim X.val) Q),
        ∏ i : Fin (dim X.val), ((m : ℚ) * hFlag cs (Q i.castSucc) (Q i.succ) + 2) := by
  classical
  let F := {Q : Fin (dim X.val + 1) → Space // IsSatFlag cs X.val (dim X.val) Q}
  let e : Path cs (dim X.val) ⟨⊥, hb⟩ X ≃ F :=
    { toFun := fun p => ⟨fun i => (p.val i).val, fun i => (p.val i).property,
        congrArg Subtype.val p.property.1, congrArg Subtype.val p.property.2.1,
        fun i => lt_of_le_of_ne (p.property.2.2 i).1 (fun eq => by
          have h := (p.property.2.2 i).2
          change (p.val i.castSucc).val = (p.val i.succ).val at eq
          rw [eq] at h
          omega)⟩
      invFun := fun q => ⟨fun i => ⟨q.val i, q.property.1 i⟩, Subtype.ext q.property.2.1,
        Subtype.ext q.property.2.2.1, fun i => ⟨(q.property.2.2.2 i).le, by
          change dim (q.val i.succ) = dim (q.val i.castSucc) + 1
          rw [flag_rank cs q.property, flag_rank cs q.property]
          rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fintype F := Fintype.ofEquiv _ e
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  exact e.sum_comp (fun q : F => ∏ i : Fin (dim X.val),
    ((m : ℚ) * hFlag cs (q.val i.castSucc) (q.val i.succ) + 2))

end Chains

section Components

open Classical HXP2L1FAux

open private comp_eq_of_common comp_of_refl component_sup_other PC_le_cflat iInf_component_PC sum_subtype_filter from Library.MilnorTools.RootFixedOfCommute

open private exists_component_mobius from Library.MilnorTools.PCEqInterHOfIsComp

local notation "Parts" => CompIndex

private noncomputable abbrev factor (ν : Set W → Space → Space → ℤ)
    (m : ℤ) (C : Set W) (X : Space) : ℚ :=
  (-1 : ℚ) ^ dimXC cs C X * chiC cs C (ν C) (PC cs C X) (-(m : ℚ) * coxNumC cs C - 1)

private noncomputable abbrev value (ν : Set W → Space → Space → ℤ)
    (m : ℤ) (Y X : Space) : ℚ := ∏ C : Parts cs Y, factor cs ν m C.val X

private abbrev HasMu (ν : Set W → Space → Space → ℤ) :=
  ∀ C, IsMobiusC cs C (ν C)

attribute [local instance] flatIndexFintype

private theorem value_eq_cond (ν : Set W → Space → Space → ℤ) (m : ℤ) (Y X : Space) :
    value cs ν m Y X = ∏ᶠ (C : Set W) (_ : IsComp cs Y C), factor cs ν m C X := by
  rw [← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype]

private theorem value_diag {ν : Set W → Space → Space → ℤ} (hm : HasMu cs ν)
    (m : ℤ) (Y : Space) : value cs ν m Y Y = 1 := by
  apply Finset.prod_eq_one
  intro C _
  simp only [factor, dimXC_at_base cs C.property, PC_at_base cs C.property,
    chiC_interH cs (hm _), pow_zero, one_mul]

private theorem value_bottom [DecidableEq B] [DecidableEq W] (χ : F16.Bicolouring cs)
    (hi : F26.IsIrreducible M) {μ : Space → Space → ℤ} (hm : P2T1.IsMobius cs μ)
    {ν : Set W → Space → Space → ℤ} (hn : HasMu cs ν) {X : Space} (hX : P2T1.IsFlat cs X)
    (m : ℤ) : value cs ν m ⊥ X = (-1 : ℚ) ^ dim X * (P2T1.chiX cs μ X (-m * (P2L2.hC χ : ℤ) - 1) : ℚ) := by
  have hm' : P2T1.IsMobius cs (ν (reflsOf cs ⊥)) := by
    simpa only [IsMobiusC, P2T1.IsMobius, isCFlat_all_reflections] using hn (reflsOf cs ⊥)
  rw [value_eq_cond]
  simp only [isComp_bot_iff cs hi, finprod_cond_eq_left, factor, dimXC_all_reflections cs χ hX,
    PC_reflsOf cs hX bot_le, coxNumC_all_reflections cs hi χ, chiC, isCFlat_all_reflections,
    rankC_all_reflections cs χ, Nat.sub_self, Nat.sub_zero, P2T1.chiX]
  congr 1
  rw [sum_subtype_filter, sum_subtype_filter, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases hz : Z.val ≤ X
  · simp [hz, mobius_agrees cs hm' hm Z.property hX hz]
  · simp [hz]

private theorem hFlag_of_moved [DecidableEq B] {Y Z : Space} (hY : P2T1.IsFlat cs Y)
    (hZ : P2T1.IsFlat cs Z) (le : Y ≤ Z) (hd : dim Y + 1 = dim Z)
    {C : Set W} (hc : IsComp cs Y C) (hm : ∃ t ∈ C, ¬ Z ≤ PRINTBR.fixSp cs t) :
    hFlag cs Y Z = coxNumC cs C := by
  obtain ⟨U, hu, uq⟩ := unique_component_of_step cs hY hZ le hd
  have he (D : Set W) : (IsComp cs Y D ∧ ∃ t ∈ D, ¬ Z ≤ PRINTBR.fixSp cs t) ↔ D = C :=
    ⟨fun h => (uq _ h).trans (uq C ⟨hc, hm⟩).symm, fun h => h ▸ ⟨hc, hm⟩⟩
  simp only [hFlag, he, finsum_cond_eq_left]

omit [Fintype B] [Fintype W] in
private theorem parent_closed {Y : Space} {C : Set W} (hc : IsComp cs Y C)
    {r s : W} (hr : r ∈ C) (hs : s ∈ reflsOf cs Y)
    (path : Relation.EqvGen (linked cs Y) r s) : s ∈ C := by
  obtain ⟨t, _, rfl⟩ := hc
  exact ⟨hs, .trans _ _ _ hr.2 path⟩

private theorem refls_projection {Y : Space} (C : Parts cs Y) (Z : Space) :
    reflsOf cs (PC cs C.val Z) = {t | t ∈ C.val ∧ Z ≤ PRINTBR.fixSp cs t} := by
  ext t
  constructor
  · rintro ⟨hr, ht⟩
    refine ⟨?_, (le_PC cs _ _).trans ht⟩
    by_contra outside
    have hf := (interH_le_cflat cs (PC_isCFlat cs C.val Z)).trans ht
    have yfix : Y ≤ interH cs C.val := le_iInf₂ fun s hs => (comp_subset cs C.property hs).2
    have ho : t ∈ reflsOf cs Y \ C.val := ⟨⟨hr, yfix.trans hf⟩, outside⟩
    have hall : (⊤ : Space) ≤ PRINTBR.fixSp cs t :=
      (component_sup_other cs C).ge.trans (sup_le hf (iInf₂_le t ho))
    have hc := F9.carter_reflLength_add_finrank_ker cs t
    change PRINTBR.reflLen cs t + dim (PRINTBR.fixSp cs t) = Fintype.card B at hc
    have len : PRINTBR.reflLen cs t = 1 := F48.RlApi.reflLength_of_isReflection cs hr
    rw [top_unique hall, finrank_top, Module.finrank_finsupp_self, len] at hc
    omega
  · rintro ⟨hc, hz⟩
    exact ⟨(comp_subset cs C.property hc).1, iInf₂_le t ⟨hc, hz⟩⟩

private theorem eqv_restrict {α : Type*} {R S : α → α → Prop} {p : α → Prop}
    (closed : ∀ {a b}, R a b → (p a ↔ p b))
    (restrict : ∀ {a b}, R a b → p a → S a b)
    {a b : α} (h : Relation.EqvGen R a b) :
    (p a ↔ p b) ∧ (p a → Relation.EqvGen S a b) := by
  induction h with
  | rel a b h => exact ⟨closed h, fun ha => .rel _ _ (restrict h ha)⟩
  | refl a => exact ⟨Iff.rfl, fun _ => .refl _⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun hb => .symm _ _ (ih.2 (ih.1.mpr hb))⟩
  | trans a b c _ _ ih jh => exact ⟨ih.1.trans jh.1, fun ha => .trans _ _ _ (ih.2 ha) (jh.2 (ih.1.mp ha))⟩

/-- The components above the projected flat are precisely the components above the original flat contained in this parent. -/
private theorem projected_components {Y L : Space} (le : Y ≤ L)
    (C : Parts cs Y) (D : Set W) :
    IsComp cs (PC cs C.val L) D ↔ IsComp cs L D ∧ D ⊆ C.val := by
  let P := PC cs C.val L
  have hp (t : W) : t ∈ reflsOf cs P ↔ t ∈ C.val ∧ L ≤ PRINTBR.fixSp cs t := by
    rw [show P = PC cs C.val L from rfl, refls_projection]; rfl
  have up {t : W} (h : t ∈ reflsOf cs P) : t ∈ reflsOf cs L := ⟨h.1, (le_PC cs _ _).trans h.2⟩
  have sub {s t : W} (h : linked cs P s t) : linked cs L s t := ⟨up h.1, up h.2.1, h.2.2⟩
  have old {s t : W} (h : linked cs L s t) : linked cs Y s t :=
    ⟨⟨h.1.1, le.trans h.1.2⟩, ⟨h.2.1.1, le.trans h.2.1.2⟩, h.2.2⟩
  have closed {s t : W} (h : linked cs L s t) :
      (s ∈ reflsOf cs P ↔ t ∈ reflsOf cs P) := by
    have g := old h
    have pa : Relation.EqvGen (linked cs Y) s t := .rel _ _ g
    exact ⟨fun hs => (hp _).mpr ⟨parent_closed cs C.2 ((hp _).mp hs).1 g.2.1 pa, h.2.1.2⟩,
      fun ht => (hp _).mpr ⟨parent_closed cs C.2 ((hp _).mp ht).1 g.1 (.symm _ _ pa), h.1.2⟩⟩
  have down {s t : W} (h : linked cs L s t) (hs : s ∈ reflsOf cs P) : linked cs P s t :=
    ⟨hs, (closed h).mp hs, h.2.2⟩
  have same (s : W) (hs : s ∈ reflsOf cs P) :
      {t | t ∈ reflsOf cs P ∧ Relation.EqvGen (linked cs P) s t} =
      {t | t ∈ reflsOf cs L ∧ Relation.EqvGen (linked cs L) s t} := by
    ext t
    refine ⟨fun ⟨ht, e⟩ => ⟨up ht, ?_⟩, fun ⟨_, e⟩ => ?_⟩
    · exact e.mono (fun _ _ h => sub h)
    · have eh := eqv_restrict (p := fun r => r ∈ reflsOf cs P) (fun h => closed h) (fun h => down h) e
      exact ⟨eh.1.mp hs, eh.2 hs⟩
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, up hs, same s hs⟩, fun t ht => ((hp t).mp ht.1).1⟩
  · rintro ⟨⟨s, hs, rfl⟩, hc⟩
    have h : s ∈ reflsOf cs P := (hp s).mpr ⟨hc ⟨hs, .refl _⟩, hs.2⟩
    exact ⟨s, h, (same s h).symm⟩

omit [Fintype B] [Fintype W] in
private theorem component_has_parent {Y L : Space} (le : Y ≤ L) (D : Parts cs L) :
    ∃! C : Parts cs Y, D.val ⊆ C.val := by
  obtain ⟨D, r, hr, rfl⟩ := D
  obtain ⟨C, hc⟩ := comp_of_refl cs (Y := Y) (t := r) ⟨hr.1, le.trans hr.2⟩
  refine ⟨C, fun t ht => ?_, fun A ha => comp_eq_of_common cs A C (ha ⟨hr, .refl _⟩) hc⟩
  apply parent_closed cs C.2 hc ⟨ht.1.1, le.trans ht.1.2⟩
  exact ht.2.mono (fun _ _ h =>
    ⟨⟨h.1.1, le.trans h.1.2⟩, ⟨h.2.1.1, le.trans h.2.1.2⟩, h.2.2⟩)

private theorem value_refine (ν : Set W → Space → Space → ℤ) (m : ℤ)
    {Y L : Space} (le : Y ≤ L) (X : Space) :
    value cs ν m L X = ∏ C : Parts cs Y, value cs ν m (PC cs C.val L) X := by
  let S := Σ C : Parts cs Y, Parts cs (PC cs C.val L)
  let f (a : S) : Parts cs L := ⟨a.2.val, ((projected_components cs le a.1 _).mp a.2.property).1⟩
  have sub (a : S) : (f a).val ⊆ a.1.val := ((projected_components cs le a.1 _).mp a.2.property).2
  have inj : Function.Injective f := by
    rintro ⟨A, D⟩ ⟨B', E⟩ h
    have q := component_has_parent cs le (f ⟨A, D⟩)
    have he : A = B' := q.unique (sub ⟨A, D⟩) (h ▸ sub ⟨B', E⟩)
    subst B'
    have : D = E := Subtype.ext (congrArg (fun x : Parts cs L => x.val) h)
    subst E
    rfl
  have surj : Function.Surjective f := by
    intro D
    obtain ⟨A, hA, _⟩ := component_has_parent cs le D
    exact ⟨⟨A, D.val, (projected_components cs le A _).mpr ⟨D.2, hA⟩⟩, rfl⟩
  let e := Equiv.ofBijective f ⟨inj, surj⟩
  unfold value
  rw [← e.prod_comp, Fintype.prod_sigma]
  rfl

private abbrev ComponentLine (C : Set W) (X : Space) :=
  {P : Space // IsCFlat cs C P ∧ P ≤ PC cs C X ∧ dim P = dim (interH cs C) + 1}

private noncomputable local instance lineEnumeration (C : Set W) (X : Space) :
    Fintype (ComponentLine cs C X) := by
  apply Set.Finite.fintype (s := {P : Space | IsCFlat cs C P ∧ P ≤ PC cs C X ∧ dim P = dim (interH cs C) + 1})
  apply (Set.finite_range (fun A : Finset W => interH cs (A : Set W))).subset
  rintro P ⟨⟨A, _, e⟩, _⟩
  exact ⟨A, e.symm⟩

omit [Fintype B] in
private theorem PC_mono (C : Set W) {T X : Space} (le : T ≤ X) : PC cs C T ≤ PC cs C X :=
  PC_le_cflat cs (PC_isCFlat cs C X) (le.trans (le_PC cs C X))

private theorem value_component_base (ν : Set W → Space → Space → ℤ) (m : ℤ)
    {Y : Space} (C : Parts cs Y) (X : Space) :
    value cs ν m (interH cs C.val) X = factor cs ν m C.val X := by
  have he (D : Set W) : IsComp cs (interH cs C.val) D ↔ D = C.val := by
    rw [← PC_at_base cs C.property, projected_components cs (le_refl Y)]
    constructor
    · rintro ⟨h, incl⟩
      obtain ⟨r, hr, defn⟩ := h
      have mem : r ∈ D := defn ▸ ⟨hr, .refl _⟩
      have eq := comp_eq_of_common cs (⟨D, r, hr, defn⟩ : Parts cs Y) C mem (incl mem)
      exact congrArg Subtype.val eq
    · rintro rfl
      exact ⟨C.property, fun _ h => h⟩
  simp only [value_eq_cond, he, finprod_cond_eq_left]

private noncomputable abbrev coord {Y : Space} (C : Parts cs Y) (P : Space) (D : Parts cs Y) : Space :=
  if D = C then P else interH cs D.val

private theorem line_coordinates {Y X : Flat cs} (le : Y ≤ X) (C : Parts cs Y.val)
    (P : ComponentLine cs C.val X.val) :
    ∃ L : Next cs Y X, ∀ D : Parts cs Y.val, PC cs D.val L.val.val = coord cs C P.val D := by
  obtain ⟨e, he⟩ := component_interval_equiv cs X.property le
  have good (D : Parts cs Y.val) :
      IsCFlat cs D.val (coord cs C P.val D) ∧ coord cs C P.val D ≤ PC cs D.val X.val := by
    by_cases h : D = C
    · subst D
      rw [coord, ite_eq_left rfl]
      exact ⟨P.property.1, P.property.2.1⟩
    · simp only [coord, ite_eq_right h]
      exact ⟨interH_isCFlat cs _ _ (fun _ h => h), interH_le_cflat cs (PC_isCFlat cs _ _)⟩
  let g := fun D : Parts cs Y.val => (⟨coord cs C P.val D, good D⟩ :
    {T : Space // IsCFlat cs D.val T ∧ T ≤ PC cs D.val X.val})
  let L := e.symm g
  have eqs (D : Parts cs Y.val) : PC cs D.val L.val = coord cs C P.val D := by
    rw [← he L D]
    change ((e (e.symm g)) D).val = _
    rw [e.apply_symm_apply]
  have dims (D : Parts cs Y.val) : dimXC cs D.val L.val = if D = C then 1 else 0 := by
    rw [component_rank_difference, eqs]
    by_cases h : D = C
    · subst D
      rw [coord, ite_eq_left rfl, ite_eq_left rfl, P.property.2.2]
      omega
    · rw [coord, ite_eq_right h, ite_eq_right h, Nat.sub_self]
  have hd := HXP2C3Aux.component_dimension cs Y.property L.property.1 L.property.2.1
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype] at hd
  change (∑ D : Parts cs Y.val, dimXC cs D.val L.val) + dim Y.val = dim L.val at hd
  simp only [dims, sum_ite_eq', mem_univ, ite_true] at hd
  exact ⟨⟨⟨L.val, L.property.1⟩, ⟨L.property.2.1, by change dim L.val = dim Y.val + 1; omega⟩, L.property.2.2⟩, eqs⟩

private theorem coordinates_of_line {Y X : Flat cs} (L : Next cs Y X) :
    ∃ C : Parts cs Y.val, ∃ P : ComponentLine cs C.val X.val,
      ∀ D : Parts cs Y.val, PC cs D.val L.val.val = coord cs C P.val D := by
  obtain ⟨C, ⟨hc, hm⟩, hu⟩ := unique_component_of_step cs Y.property L.val.property
    L.property.1.1 L.property.1.2.symm
  let a : Parts cs Y.val := ⟨C, hc⟩
  have rest (D : Parts cs Y.val) (ne : D ≠ a) : PC cs D.val L.val.val = interH cs D.val := by
    have all (t : W) (ht : t ∈ D.val) : L.val.val ≤ PRINTBR.fixSp cs t := by
      by_contra h
      exact ne (Subtype.ext (hu _ ⟨D.property, t, ht, h⟩))
    have e : {t | t ∈ D.val ∧ L.val.val ≤ PRINTBR.fixSp cs t} = D.val :=
      Set.ext fun t => ⟨And.left, fun h => ⟨h, all t h⟩⟩
    rw [PC, e]
  have dim0 (D : Parts cs Y.val) (ne : D ≠ a) : dimXC cs D.val L.val.val = 0 := by
    rw [component_rank_difference, rest _ ne, Nat.sub_self]
  have hd := HXP2C3Aux.component_dimension cs Y.property L.val.property L.property.1.1
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype] at hd
  change (∑ D : Parts cs Y.val, dimXC cs D.val L.val.val) + dim Y.val = dim L.val.val at hd
  rw [Fintype.sum_eq_single a dim0, component_rank_difference] at hd
  have hRank := L.property.1.2
  change dim L.val.val = dim Y.val + 1 at hRank
  refine ⟨a, ⟨PC cs a.val L.val.val, PC_isCFlat cs _ _, PC_mono cs _ L.property.2, by omega⟩, ?_⟩
  intro D
  by_cases h : D = a
  · subst D
    simp [coord]
  · simpa [coord,h] using rest D h

/-- A relative line selects one component and a line in its projected interval. -/
private theorem line_equiv {Y X : Flat cs} (le : Y ≤ X) :
    ∃ e : (Σ C : Parts cs Y.val, ComponentLine cs C.val X.val) ≃ Next cs Y X,
      ∀ a D, PC cs D.val (e a).val.val = coord cs a.1 a.2.val D := by
  let f (a : Σ C : Parts cs Y.val, ComponentLine cs C.val X.val) :=
    (line_coordinates cs le a.1 a.2).choose
  have spec (a : Σ C : Parts cs Y.val, ComponentLine cs C.val X.val) :=
    (line_coordinates cs le a.1 a.2).choose_spec
  change ∀ a D, PC cs D.val (f a).val.val = coord cs a.1 a.2.val D at spec
  have inj : Function.Injective f := by
    rintro ⟨A, P⟩ ⟨B', T⟩ he
    have eqs (D : Parts cs Y.val) : coord cs A P.val D = coord cs B' T.val D := by
      rw [← spec ⟨A,P⟩ D, ← spec ⟨B',T⟩ D, he]
    have same : A = B' := by
      by_contra ne
      have hp := eqs A
      change (if A = A then P.val else interH cs A.val) = (if A = B' then T.val else interH cs A.val) at hp
      rw [ite_eq_left rfl, ite_eq_right ne] at hp
      have hd := P.property.2.2
      rw [hp] at hd
      omega
    subst B'
    have ep : P = T := Subtype.ext (by simpa [coord] using eqs A)
    subst T
    rfl
  have sur : Function.Surjective f := by
    intro L
    obtain ⟨A, P, h⟩ := coordinates_of_line cs L
    refine ⟨⟨A,P⟩, Subtype.ext (Subtype.ext ?_)⟩
    let J := f ⟨A,P⟩
    change J.val.val = L.val.val
    rw [← iInf_component_PC cs J.val.property J.property.1.1,
      ← iInf_component_PC cs L.val.property L.property.1.1]
    exact iInf_congr (fun D => (spec ⟨A,P⟩ D).trans (h D).symm)
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩, spec⟩

/-- Multiply each component recursion by the other factors. The relative-line equivalence indexes the resulting sum. -/
private theorem line_rec_of_components [DecidableEq B]
    (ν : Set W → Space → Space → ℤ) (m : ℤ)
    (localRec : ∀ {Y : Space} (C : Parts cs Y) (X : Flat cs), Y ≤ X.val →
      (dimXC cs C.val X.val : ℚ) * factor cs ν m C.val X.val =
      ((m : ℚ) * coxNumC cs C.val + 2) *
        ∑ P : ComponentLine cs C.val X.val, value cs ν m P.val X.val)
    (Y X : Flat cs) (n : ℕ) (le : Y ≤ X) (rank : dim X.val = dim Y.val + (n + 1)) :
    ((n+1 : ℕ) : ℚ) * value cs ν m Y.val X.val =
      ∑ L : Next cs Y X, edgeWeight cs m Y L.val * value cs ν m L.val.val X.val := by
  obtain ⟨e, spec⟩ := line_equiv cs le
  have hd := HXP2C3Aux.component_dimension cs Y.property X.property le
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype] at hd
  change (∑ C : Parts cs Y.val, dimXC cs C.val X.val) + dim Y.val = dim X.val at hd
  have tot : n+1 = ∑ C : Parts cs Y.val, dimXC cs C.val X.val := by omega
  let f (C : Parts cs Y.val) := factor cs ν m C.val X.val
  let others (C : Parts cs Y.val) := ∏ D ∈ univ.erase C, f D
  have decomp (C : Parts cs Y.val) : value cs ν m Y.val X.val = f C * others C := by
    rw [mul_comm]
    exact (prod_erase_mul _ _ (mem_univ C)).symm
  rw [tot, Nat.cast_sum, Finset.sum_mul, ← e.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro C _
  rw [decomp C, ← mul_assoc, localRec C X le, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro P _
  let L := e ⟨C,P⟩
  have hp : PC cs C.val L.val.val = P.val := by simpa [L, coord] using spec ⟨C,P⟩ C
  have moved : ∃ t ∈ C.val, ¬ L.val.val ≤ PRINTBR.fixSp cs t := by
    apply (positive_dim_iff_moved cs _ _).mp
    rw [component_rank_difference, hp, P.property.2.2]
    omega
  have hw : edgeWeight cs m Y L.val = (m : ℚ) * coxNumC cs C.val + 2 := by
    rw [edgeWeight, hFlag_of_moved cs Y.property L.val.property L.property.1.1 L.property.1.2.symm C.property moved]
  have hv : value cs ν m L.val.val X.val = value cs ν m P.val X.val * others C := by
    rw [value_refine cs ν m L.property.1.1, ← prod_erase_mul _ _ (mem_univ C), hp, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro D hD
    have ne := (mem_erase.mp hD).1
    have eq := spec ⟨C,P⟩ D
    change PC cs D.val L.val.val = coord cs C P.val D at eq
    rw [eq, coord, ite_eq_right ne, value_component_base]
  change _ = edgeWeight cs m Y L.val * value cs ν m L.val.val X.val
  rw [hw,hv,mul_assoc]

private theorem refls_base {Y : Space} (C : Parts cs Y) : reflsOf cs (interH cs C.val) = C.val := by
  rw [← PC_at_base cs C.property, refls_projection]
  exact Set.ext (fun t => ⟨And.left, fun h => ⟨h, (comp_subset cs C.property h).2⟩⟩)

omit [Fintype B] [Fintype W] in
private theorem PC_nested {D C : Set W} (sub : D ⊆ C) (X : Space) :
    PC cs D (PC cs C X) = PC cs D X := by
  have h : {r | r ∈ D ∧ PC cs C X ≤ PRINTBR.fixSp cs r} = {r | r ∈ D ∧ X ≤ PRINTBR.fixSp cs r} := by
    ext t
    exact ⟨fun ⟨ht, h⟩ => ⟨ht, (le_PC cs _ _).trans h⟩, fun ⟨ht, h⟩ => ⟨ht, iInf₂_le t ⟨sub ht, h⟩⟩⟩
  unfold PC
  exact congrArg (interH cs) h

omit [Fintype W] in
private theorem factor_project {D C : Set W} (sub : D ⊆ C)
    (ν : Set W → Space → Space → ℤ) (m : ℤ) (X : Space) :
    factor cs ν m D (PC cs C X) = factor cs ν m D X := by
  unfold factor dimXC
  rw [PC_nested cs sub]

section Transport

variable {I G : Type} [Fintype I] [Group G] [Fintype G] {N : CoxeterMatrix I}
    (ds : CoxeterSystem N G)

local notation "Small" => Submodule ℝ (I →₀ ℝ)

/-- A parabolic embedding lifts subspaces by adjoining a fixed space. Its dimension shift cancels in component ranks. -/
private structure ParabolicLift where
  φ : G →* W
  inj : Function.Injective φ
  up : Small → Space
  shift : ℕ
  order (A B : Small) : up A ≤ up B ↔ A ≤ B
  rank (A : Small) : dim (up A) = dim A + shift
  size : Fintype.card B = Fintype.card I + shift
  cut (T : Set G) : interH cs (φ '' T) = up (interH ds T)
  refl : φ '' reflsOf ds ⊥ = reflsOf cs (up ⊥)

variable {cs ds} (R : ParabolicLift cs ds)

omit [Fintype W] [Fintype G] in
private theorem lift_injective : Function.Injective R.up :=
  fun A B e => le_antisymm ((R.order A B).mp e.le) ((R.order B A).mp e.ge)

omit [Fintype W] [Fintype G] in
private theorem lift_fix (r : G) : PRINTBR.fixSp cs (R.φ r) = R.up (PRINTBR.fixSp ds r) := by
  simpa [interH] using R.cut {r}

omit [Fintype W] [Fintype G] in
private theorem lift_pc (D : Set G) (A : Small) : PC cs (R.φ '' D) (R.up A) = R.up (PC ds D A) := by
  have eqs : {t | t ∈ R.φ '' D ∧ R.up A ≤ PRINTBR.fixSp cs t} =
      R.φ '' {r | r ∈ D ∧ A ≤ PRINTBR.fixSp ds r} := by
    ext t
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, h⟩
      exact ⟨r, ⟨hr, (R.order _ _).mp ((lift_fix R r) ▸ h)⟩, rfl⟩
    · rintro ⟨r, ⟨hr,h⟩, rfl⟩
      exact ⟨⟨r,hr,rfl⟩, (lift_fix R r) ▸ (R.order _ _).mpr h⟩
  rw [PC, eqs, R.cut]
  rfl

omit [Fintype W] [Fintype G] in
private theorem lift_rankC (D : Set G) : rankC cs (R.φ '' D) = rankC ds D := by
  rw [rankC, rankC, R.cut, R.rank, R.size, Nat.add_sub_add_right]

omit [Fintype W] [Fintype G] in
private theorem lift_cox (D : Set G) : coxNumC cs (R.φ '' D) = coxNumC ds D := by
  simp only [coxNumC, lift_rankC R, Set.ncard_image_of_injective _ R.inj]

omit [Fintype W] [Fintype G] in
private theorem lift_dim (D : Set G) (A : Small) : dimXC cs (R.φ '' D) (R.up A) = dimXC ds D A := by
  rw [dimXC, dimXC, lift_rankC, lift_pc, R.rank, R.size, Nat.add_sub_add_right]

private theorem lift_cflat (D : Set G) (X : Space) :
    IsCFlat cs (R.φ '' D) X ↔ ∃ A, IsCFlat ds D A ∧ R.up A = X := by
  constructor
  · rintro ⟨T, sub, rfl⟩
    let T' := R.φ ⁻¹' (T : Set W)
    have h (r : G) (hr : r ∈ T') : r ∈ D := by
      obtain ⟨s, hs, he⟩ := sub (R.φ r) hr
      exact R.inj he ▸ hs
    have ei : R.φ '' T' = (T : Set W) := by
      ext t
      refine ⟨fun ⟨_,ht,e⟩ => e ▸ ht, fun ht => ?_⟩
      obtain ⟨r, _, rfl⟩ := sub t ht
      exact ⟨r, ht, rfl⟩
    exact ⟨interH ds T', interH_isCFlat ds _ _ h, (R.cut T').symm.trans (congrArg (interH cs) ei)⟩
  · rintro ⟨_, ⟨T, sub, rfl⟩, rfl⟩
    change IsCFlat cs _ (R.up (interH ds (T : Set G)))
    rw [← R.cut]
    exact interH_isCFlat cs _ _ (Set.image_mono sub)

private theorem lift_sum (D : Set G) (p : Space → Prop) (v : Space → ℚ) :
    (∑ᶠ (X : Space) (_ : IsCFlat cs (R.φ '' D) X ∧ p X), v X) =
      ∑ᶠ (A : Small) (_ : IsCFlat ds D A ∧ p (R.up A)), v (R.up A) := by
  let S := {A : Small // IsCFlat ds D A ∧ p (R.up A)}
  let T := {X : Space // IsCFlat cs (R.φ '' D) X ∧ p X}
  let f (a : S) : T := ⟨R.up a.val, (lift_cflat R _ _).mpr ⟨a.val, a.2.1, rfl⟩, a.2.2⟩
  have inj : Function.Injective f := fun a b he => Subtype.ext (lift_injective R (congrArg (fun z : T => z.val) he))
  have onto : Function.Surjective f := by
    rintro ⟨X,hX,hp⟩
    obtain ⟨A,ha,rfl⟩ := (lift_cflat R _ _).mp hX
    exact ⟨⟨A,ha,hp⟩,rfl⟩
  let e := Equiv.ofBijective f ⟨inj,onto⟩
  rw [← finsum_subtype_eq_finsum_cond, ← finsum_subtype_eq_finsum_cond]
  exact (finsum_comp_equiv e (f := fun t : T => v t.val)).symm

private abbrev pullMu (ν : Set W → Space → Space → ℤ) (D : Set G) (A B : Small) :=
  ν (R.φ '' D) (R.up A) (R.up B)

open private component_factor_transport from Library.MilnorTools.PCEqInterHOfIsComp

private theorem lift_mobius {ν : Set W → Space → Space → ℤ} (hn : HasMu cs ν) :
    HasMu ds (pullMu R ν) := by
  intro D
  exact (component_factor_transport cs ds R.φ R.inj R.up R.order R.shift R.size R.rank R.cut
    (R.up ⊥) ⊥ (fun T => lift_pc R T ⊥) D _ (hn _)).1

private theorem lift_factor (ν : Set W → Space → Space → ℤ) (m : ℤ) (D : Set G) (A : Small) :
    factor cs ν m (R.φ '' D) (R.up A) = factor ds (pullMu R ν) m D A := by
  simp only [factor, lift_dim, lift_pc, lift_cox]
  congr 1
  unfold chiC
  rw [lift_sum]
  have degree (F : Small) : dim (R.up F) - (Fintype.card B - rankC cs (R.φ '' D)) =
      dim F - (Fintype.card I - rankC ds D) := by
    rw [R.rank, lift_rankC, R.size]
    have h : rankC ds D ≤ Fintype.card I := Nat.sub_le _ _
    omega
  simp only [R.order,degree,pullMu]

omit [Fintype W] [Fintype G] in
private theorem lift_refls (A : Small) : R.φ '' reflsOf ds A = reflsOf cs (R.up A) := by
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h : R.φ r ∈ reflsOf cs (R.up ⊥) := R.refl ▸ Set.mem_image_of_mem R.φ (show r ∈ reflsOf ds ⊥ from ⟨hr.1,bot_le⟩)
    exact ⟨h.1, (lift_fix R r) ▸ (R.order _ _).mpr hr.2⟩
  · intro ht
    have h : t ∈ reflsOf cs (R.up ⊥) := ⟨ht.1, ((R.order _ _).mpr bot_le).trans ht.2⟩
    obtain ⟨r,hr,rfl⟩ := R.refl ▸ h
    refine ⟨r, ⟨hr.1, (R.order _ _).mp ?_⟩, rfl⟩
    rw [← lift_fix]
    exact ht.2

open private eqvGen_image from Library.MilnorTools.CompEqOfCommon

omit [Fintype W] [Fintype G] in
private theorem lift_parts (A : Small) :
    ∃ e : Parts ds A ≃ Parts cs (R.up A), ∀ D, (e D).val = R.φ '' D.val := by
  let f := R.φ
  let back := Function.invFun f
  have inj : Function.Injective f := R.inj
  have left : Function.LeftInverse back f := Function.leftInverse_invFun inj
  have eqr := lift_refls R A
  change f '' reflsOf ds A = reflsOf cs (R.up A) at eqr
  have mem (r : G) : f r ∈ reflsOf cs (R.up A) ↔ r ∈ reflsOf ds A := eqr ▸ inj.mem_set_image
  have up {r s : G} (h : linked ds A r s) : linked cs (R.up A) (f r) (f s) :=
    ⟨(mem _).mpr h.1, (mem _).mpr h.2.1, fun e => h.2.2 (inj (by simpa only [map_mul] using e))⟩
  have down {r s : W} (h : linked cs (R.up A) r s) : linked ds A (back r) (back s) := by
    obtain ⟨a,ha,er⟩ := eqr ▸ h.1
    obtain ⟨b,hb,es⟩ := eqr ▸ h.2.1
    subst r
    subst s
    rw [left,left]
    exact ⟨ha,hb,fun e => h.2.2 (by simpa only [map_mul] using congrArg f e)⟩
  have eqc (r : G) :
      f '' {t | t ∈ reflsOf ds A ∧ Relation.EqvGen (linked ds A) r t} =
      {t | t ∈ reflsOf cs (R.up A) ∧ Relation.EqvGen (linked cs (R.up A)) (f r) t} := by
    ext t
    constructor
    · rintro ⟨s,⟨hs,path⟩,rfl⟩
      exact ⟨(mem _).mpr hs,eqvGen_image f (fun _ _ h => up h) path⟩
    · rintro ⟨ht,path⟩
      obtain ⟨s,hs,rfl⟩ := eqr ▸ ht
      have hpath := eqvGen_image back (fun _ _ h => down h) path
      rw [left r,left s] at hpath
      exact ⟨s,⟨hs,hpath⟩,rfl⟩
  let g (D : Parts ds A) : Parts cs (R.up A) := ⟨f '' D.val, by
    obtain ⟨t,ht,hd⟩ := D.property
    exact ⟨f t, (mem _).mpr ht, hd ▸ eqc t⟩⟩
  have i : Function.Injective g := fun a b he =>
    Subtype.ext (Set.image_injective.mpr inj (congrArg (fun z : Parts cs (R.up A) => z.val) he))
  have s : Function.Surjective g := by
    rintro ⟨D,t,ht,rfl⟩
    obtain ⟨r,hr,rfl⟩ := eqr ▸ ht
    exact ⟨⟨_,r,hr,rfl⟩,Subtype.ext (eqc r)⟩
  exact ⟨Equiv.ofBijective g ⟨i,s⟩,fun _ => rfl⟩

/-- Transport Corollary 3 from the irreducible subsystem, including the Möbius functions and line weights. -/
private theorem recursion_in_lift [DecidableEq I] [DecidableEq G]
    (χ : F16.Bicolouring ds) (irr : F26.IsIrreducible N)
    {Y : Space} (C : Parts cs Y) (base : R.up ⊥ = interH cs C.val)
    (ν : Set W → Space → Space → ℤ) (hn : HasMu cs ν) (m : ℤ) (X : Flat cs) :
    (dimXC cs C.val X.val : ℚ) * factor cs ν m C.val X.val =
      ((m : ℚ) * coxNumC cs C.val + 2) *
        ∑ P : ComponentLine cs C.val X.val, value cs ν m P.val X.val := by
  let all := reflsOf ds (⊥ : Small)
  have im : R.φ '' all = C.val := R.refl.trans (base ▸ refls_base cs C)
  have flatTop : IsCFlat cs (R.φ '' all) (PC cs C.val X.val) := im ▸ PC_isCFlat cs _ _
  obtain ⟨A,hA,upA⟩ := (lift_cflat R all _).mp flatTop
  have flat := (isCFlat_all_reflections ds A).mp hA
  let ν' := pullMu R ν
  let μ := ν' all
  have hn' : HasMu ds ν' := lift_mobius R hn
  have hm : P2T1.IsMobius ds μ := by
    simpa only [IsMobiusC,P2T1.IsMobius,isCFlat_all_reflections,μ,all] using hn' all
  have hd : dimXC cs C.val X.val = dim A := by
    have eq := lift_dim R all A
    rw [im,upA] at eq
    rw [dimXC, PC_nested cs (show C.val ⊆ C.val from fun _ h => h)] at eq
    exact eq.trans (dimXC_all_reflections ds χ flat)
  have hnum : coxNumC cs C.val = (P2L2.hC χ : ℚ) :=
    im ▸ (lift_cox R all).trans (coxNumC_all_reflections ds irr χ)
  have transport (D : Set G) (sub : D ⊆ all) :
      factor cs ν m (R.φ '' D) X.val = factor ds ν' m D A := by
    have sub' : R.φ '' D ⊆ C.val := im ▸ Set.image_mono sub
    rw [← factor_project cs sub' ν m, ← upA]
    exact lift_factor R ν m D A
  have full : factor cs ν m C.val X.val =
      (-1 : ℚ) ^ dim A * (P2T1.chiX ds μ A (-m * (P2L2.hC χ : ℤ) - 1) : ℚ) := by
    rw [← value_bottom ds χ irr hm hn' flat m, value_eq_cond]
    simp only [isComp_bot_iff ds irr, finprod_cond_eq_left]
    exact im ▸ transport all (fun _ h => h)
  have val (L : Small) : value cs ν m (R.up L) X.val = value ds ν' m L A := by
    obtain ⟨e,he⟩ := lift_parts R L
    unfold value
    rw [← e.prod_comp]
    apply Finset.prod_congr rfl
    intro D _
    rw [he]
    exact transport D.val (fun t ht => ⟨(comp_subset ds D.property ht).1, bot_le⟩)
  let Lines := {L : Small // P2T1.IsFlat ds L ∧ dim L = 1 ∧ L ≤ A}
  have atBase : dim (interH cs C.val) = dim (⊥ : Small) + R.shift := base ▸ R.rank ⊥
  rw [finrank_bot,zero_add] at atBase
  let f (q : Lines) : ComponentLine cs C.val X.val := ⟨R.up q.val, by
    refine ⟨im ▸ (lift_cflat R all _).mpr ⟨_,(isCFlat_all_reflections ds _).mpr q.property.1,rfl⟩,
      upA ▸ (R.order _ _).mpr q.property.2.2, ?_⟩
    rw [R.rank,q.property.2.1,atBase,add_comm]⟩
  have inj : Function.Injective f := fun a b e =>
    Subtype.ext (lift_injective R (congrArg (fun z : ComponentLine cs C.val X.val => z.val) e))
  have onto : Function.Surjective f := by
    intro P
    have hp : IsCFlat cs (R.φ '' all) P.val := by rw [im]; exact P.property.1
    obtain ⟨q,hq,eq⟩ := (lift_cflat R all _).mp hp
    have hr := R.rank q
    rw [eq,P.property.2.2,atBase] at hr
    have le : R.up q ≤ R.up A := by rw [eq,upA]; exact P.property.2.1
    exact ⟨⟨q,(isCFlat_all_reflections ds _).mp hq,by omega,(R.order _ _).mp le⟩,Subtype.ext eq⟩
  let e := Equiv.ofBijective f ⟨inj,onto⟩
  by_cases ha : 1 ≤ dim A
  · have cor := P2C3.unitProof_P2C3 I G N ds χ irr μ hm ν' (fun _ D _ _ => hn' D) A flat ha m
    rw [hd,full,hnum,cor]
    congr 1
    rw [← finsum_subtype_eq_finsum_cond, ← finsum_eq_sum_of_fintype, ← finsum_comp_equiv e]
    apply finsum_congr
    intro q
    exact (value_eq_cond ds ν' m q.val A).symm.trans (val q.val).symm
  · have no (P : ComponentLine cs C.val X.val) : False := by
      obtain ⟨q, _⟩ := onto P
      exact ha (q.property.2.1 ▸ Submodule.finrank_mono q.property.2.2)
    rw [hd,show dim A = 0 by omega, Finset.sum_eq_zero (fun P _ => (no P).elim)]
    simp

end Transport

section Realization

open PRINTBR

open private regular_point translate translate_le_iff translate_mul translate_one sameType_finrank surviving_chambers surviving_dimension weightsIn from Library.MilnorTools.CompEqOfCommon

open private root_space_and_fixed_space conjEmbed conjEmbed_injective component_intersection_restrict restricted_dimension subsystemFlat complement_card reflection_image induced_colouring disconnected_partition standardProductModel ProductModel ProductModel.groupEquiv ProductModel.reflections ProductModel.length refl_iff_length_one from Library.MilnorTools.CompEqOfCommon

variable [DecidableEq B] [DecidableEq W]

/-- A regular point of the flat determines a chamber face whose span is a translate of the flat. -/
private theorem standard_base (χ : F16.Bicolouring cs) {F : Space} (hF : P2T1.IsFlat cs F) :
    ∃ (U : Finset B) (g : W), translate cs g (fixSp cs (P2L3.gU χ U)) = F := by
  obtain ⟨ω,hω⟩ := F8.exists_isFundamentalWeights cs
  obtain ⟨v,hv,reg⟩ := regular_point cs F
  obtain ⟨g,hg⟩ := F8.exists_mem_closedChamber cs (-v)
  let U := weightsIn cs ω F g
  have he := (surviving_chambers cs hω hF hv reg g).mpr hg
  have hd : U.card = dim F := surviving_dimension cs χ hω hF hv reg g he.le
  have sub : fixSp cs (P2L3.gU χ U) ≤ translate cs g F := by
    rw [HXP2PSAux.deleted_fixed_space cs χ hω]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact (Finset.mem_filter.mp (show j ∈ weightsIn cs ω F g from hj)).2
  have eq := Submodule.eq_of_le_of_finrank_le sub (by
    rw [HXP2PSAux.deleted_fixed_dimension,hd]
    exact (sameType_finrank cs (show P2L2.SameType cs F (translate cs g F) from ⟨g,rfl⟩)).le)
  exact ⟨U, g⁻¹, by rw [eq, ← translate_mul, inv_mul_cancel, translate_one]⟩

local notation "J[" U "]" => ((↑U : Set B)ᶜ)

local notation "sys[" S "]" => CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M S)

private theorem standard_lift (χ : F16.Bicolouring cs) (U : Finset B) (g : W) :
    ∃ R : ParabolicLift cs sys[J[U]], R.up ⊥ = translate cs g (fixSp cs (P2L3.gU χ U)) := by
  let S := J[U]
  let K := fixSp cs (P2L3.gU χ U)
  let j := F13.Para.embed S
  let lift (P : Submodule ℝ (S →₀ ℝ)) := translate cs g (P.map j ⊔ K)
  let down (F : Space) := subsystemFlat cs U g F
  let base := translate cs g K
  have zero : lift ⊥ = base := by simp [lift,base]
  have above (P) : base ≤ lift P := Submodule.map_mono (le_sup_right : K ≤ P.map j ⊔ K)
  have size (P : Submodule ℝ (S →₀ ℝ)) : dim (lift P) = dim P + U.card := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq (P.map j) K
    have incl : P.map j ≤ LinearMap.range j := fun _ ⟨y, _, e⟩ => ⟨y,e⟩
    have dis : P.map j ⊓ K = ⊥ :=
      le_antisymm ((inf_le_inf_right K incl).trans
        (root_space_and_fixed_space cs χ U).1.le) bot_le
    rw [dis,finrank_bot,add_zero, ← (Submodule.equivMapOfInjective j (F13.Para.embed_injective S) P).finrank_eq,
      show dim K = U.card from HXP2PSAux.deleted_fixed_dimension cs χ U] at e
    exact (sameType_finrank cs (show P2L2.SameType cs (P.map j ⊔ K) (lift P) from ⟨g,rfl⟩)).trans e
  have adj (P : Submodule ℝ (S →₀ ℝ)) (F : Space) (hb : base ≤ F) : lift P ≤ F ↔ P ≤ down F := by
    change translate cs g (P.map j ⊔ K) ≤ F ↔ P ≤ (translate cs g⁻¹ F).comap j
    rw [translate_le_iff, sup_le_iff, Submodule.map_le_iff_le_comap]
    exact and_iff_left ((translate_le_iff cs g K F).mp hb)
  have left (P) : down (lift P) = P := by
    refine (Submodule.eq_of_le_of_finrank_le ((adj P _ (above P)).mp le_rfl) ?_).symm
    have d : dim (down (lift P)) + U.card = dim (lift P) := restricted_dimension cs χ U g _ (above P)
    exact (Nat.add_right_cancel (d.trans (size P))).le
  have right (F : Space) (hb : base ≤ F) : lift (down F) = F := by
    apply Submodule.eq_of_le_of_finrank_le ((adj _ F hb).mpr le_rfl)
    rw [size]
    exact (restricted_dimension cs χ U g F hb).ge
  refine ⟨⟨conjEmbed cs U g, conjEmbed_injective cs U g, lift, U.card,
    fun P Q => (adj P _ (above Q)).trans (by rw [left]), size, (complement_card U).symm, ?_, ?_⟩, zero⟩
  · intro D
    obtain ⟨hb,eq⟩ := component_intersection_restrict cs χ U g D
    exact (right _ hb).symm.trans (congrArg lift eq)
  · rw [zero]
    exact reflection_image cs χ U g

/-- In a disconnected diagram, a path of noncommuting reflections stays in one direct factor. -/
private theorem irreducible_of_reflection_component
    (full : IsComp cs ⊥ (reflsOf cs ⊥)) : F26.IsIrreducible M := by
  obtain ⟨r,hr,eq⟩ := full
  obtain ⟨w,i,hi⟩ := hr.1
  by_contra disconnected
  obtain ⟨U,V,nu,nv,_,_,part,cross⟩ := disconnected_partition (show Nonempty B from ⟨i⟩) disconnected
  let S := J[U]
  let T := J[V]
  let : Finite (F13.restrictMatrix M S).Group := Finite.of_injective _ (F13.Para.psi_injective cs S)
  let : Finite (F13.restrictMatrix M T).Group := Finite.of_injective _ (F13.Para.psi_injective cs T)
  let : Fintype (F13.restrictMatrix M S).Group := Fintype.ofFinite _
  let : Fintype (F13.restrictMatrix M T).Group := Fintype.ofFinite _
  let model := standardProductModel cs S T part cross
  let e := ProductModel.groupEquiv model
  let p (s : W) := (e.symm s).2 = 1
  have forward {s t : W} (h : linked cs ⊥ s t) (hs : p s) : p t := by
    obtain ⟨a,rfl⟩ := e.surjective s
    obtain ⟨b,rfl⟩ := e.surjective t
    have ha : a.2 = 1 := by simpa only [p, e.symm_apply_apply] using hs
    rcases ProductModel.reflections model b h.2.1.1 with hb | hb
    · simpa only [p,e.symm_apply_apply] using hb.2
    · exfalso
      apply h.2.2
      rw [← map_mul, ← map_mul]
      apply congrArg e
      exact Prod.ext (by simp [hb.1]) (by simp [ha])
  have closed {s t : W} (h : linked cs ⊥ s t) : p s ↔ p t :=
    ⟨forward h, forward (s := t) (t := s) ⟨h.2.1,h.1,Ne.symm h.2.2⟩⟩
  let a := sys[S].simple (Classical.choice nu)
  let b := sys[T].simple (Classical.choice nv)
  have la : reflLen sys[S] a = 1 := (refl_iff_length_one _ _).mp (sys[S].isReflection_simple _)
  have lb : reflLen sys[T] b = 1 := (refl_iff_length_one _ _).mp (sys[T].isReflection_simple _)
  have zeroS : reflLen sys[S] 1 = 0 := F9.Carter.reflLength_one _
  have zeroT : reflLen sys[T] 1 = 0 := F9.Carter.reflLength_one _
  have aR : e (a,1) ∈ reflsOf cs ⊥ := by
    refine ⟨(refl_iff_length_one _ _).mpr ?_, bot_le⟩
    exact (ProductModel.length model (a,1)).trans (by change reflLen sys[S] a + reflLen sys[T] 1 = 1; rw [la,zeroT])
  have bR : e (1,b) ∈ reflsOf cs ⊥ := by
    refine ⟨(refl_iff_length_one _ _).mpr ?_, bot_le⟩
    exact (ProductModel.length model (1,b)).trans (by change reflLen sys[S] 1 + reflLen sys[T] b = 1; rw [lb,zeroS])
  have path (t : W) (ht : t ∈ reflsOf cs ⊥) : Relation.EqvGen (linked cs ⊥) r t := by
    have h : t ∈ {s | s ∈ reflsOf cs ⊥ ∧ Relation.EqvGen (linked cs ⊥) r s} := eq ▸ ht
    exact h.2
  have ab := Relation.EqvGen.trans _ _ _ (.symm _ _ (path _ aR)) (path _ bR)
  have inv := (eqv_restrict (R := linked cs ⊥) (S := fun _ _ => True) (p := p) (fun h => closed h)
    (fun _ _ => trivial) ab).1
  have hb := inv.mp (show p (e (a,1)) by simp [p])
  have bone : b = 1 := by simpa [p] using hb
  rw [bone,zeroT] at lb
  contradiction

private theorem component_recursion (χ : F16.Bicolouring cs) (ν : Set W → Space → Space → ℤ)
    (hn : HasMu cs ν) (m : ℤ) {Y : Space} (C : Parts cs Y) (X : Flat cs) :
    (dimXC cs C.val X.val : ℚ) * factor cs ν m C.val X.val =
      ((m : ℚ) * coxNumC cs C.val + 2) *
        ∑ P : ComponentLine cs C.val X.val, value cs ν m P.val X.val := by
  have flat : P2T1.IsFlat cs (interH cs C.val) := by
    apply (isCFlat_all_reflections cs _).mp
    apply interH_isCFlat
    exact fun t ht => ⟨(comp_subset cs C.property ht).1,bot_le⟩
  obtain ⟨U,g,hg⟩ := standard_base cs χ flat
  let S := J[U]
  let : Finite (F13.restrictMatrix M S).Group := Finite.of_injective _ (F13.Para.psi_injective cs S)
  let : Fintype (F13.restrictMatrix M S).Group := Fintype.ofFinite _
  obtain ⟨R, hR⟩ := standard_lift cs χ U g
  have base := hR.trans hg
  have full : IsComp cs (R.up ⊥) C.val := by
    rw [base,← PC_at_base cs C.property,projected_components cs (le_refl Y)]
    exact ⟨C.property, fun _ h => h⟩
  obtain ⟨e,he⟩ := lift_parts R ⊥
  obtain ⟨D,eq⟩ := e.surjective ⟨C.val,full⟩
  have im : R.φ '' D.val = C.val := (he D).symm.trans (congrArg Subtype.val eq)
  have allset : D.val = reflsOf sys[S] ⊥ := Set.image_injective.mpr R.inj
    (im.trans (by rw [R.refl,base,refls_base]))
  apply recursion_in_lift R (induced_colouring cs χ S) _ C base ν hn m X
  exact irreducible_of_reflection_component sys[S] (allset ▸ D.property)

end Realization

theorem weighted_flags [DecidableEq B] [DecidableEq W] (χ : F16.Bicolouring cs)
    (hi : F26.IsIrreducible M) {μ : Space → Space → ℤ} (hm : P2T1.IsMobius cs μ)
    {X : Space} (hx : P2T1.IsFlat cs X) (m : ℤ) :
    ((dim X).factorial : ℚ) * ((-1) ^ dim X * (P2T1.chiX cs μ X (-m * (P2L2.hC χ : ℤ) - 1) : ℚ)) =
      ∑ᶠ (Q : Fin (dim X + 1) → Space) (_ : IsSatFlag cs X (dim X) Q),
        ∏ i : Fin (dim X), ((m : ℚ) * hFlag cs (Q i.castSucc) (Q i.succ) + 2) := by
  let ν (C : Set W) := (exists_component_mobius cs C).choose
  have hn : HasMu cs ν := fun C => (exists_component_mobius cs C).choose_spec
  let hb := bot_isFlat cs χ
  let O : Flat cs := ⟨⊥,hb⟩
  let T : Flat cs := ⟨X,hx⟩
  let P (A B : Flat cs) := value cs ν m A.val B.val
  have recurrence (Y Z : Flat cs) (n : ℕ) (le : Y ≤ Z) (hd : dim Z.val = dim Y.val + (n+1)) :=
    line_rec_of_components cs ν m (fun C F _ => component_recursion cs χ ν hn m C F) Y Z n le hd
  have hp := path_sum_of_rec cs m P (fun Z => value_diag cs hn m Z.val) recurrence (dim X) (Y := O) (X := T)
    (show (⊥ : Space) ≤ X from bot_le) (show dim X = dim (⊥ : Space) + dim X by simp)
  rw [← value_bottom cs χ hi hm hn hx m]
  exact hp.trans (sum_frozen_flags cs m T hb)

end Components

end HXP2C12Aux

theorem P2C12.unitProof_P2C12 : P2C12.UNIT_P2C12 := by
  intro B W _ _ _ _ _ M cs χ hi μ hm X hx
  exact ⟨fun _ h i => HXP2C12Aux.flag_component cs h i, HXP2C12Aux.weighted_flags cs χ hi hm hx⟩
