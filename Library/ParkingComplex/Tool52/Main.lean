/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main

@[expose] public section

/-!
# The orbit bound for the nonreal dimension

HAND PROOF. For linear maps on a finite-dimensional space, the nonreal dimension of g on U is dim U minus the dimension of the kernel of g^2 - 1 on U,
and the index of an involution t on U is the dimension of its (-1)-space on U.
The nonreal dimension is the rank of g^2 - 1 on U (`nonrealOn_eq_finrank_map`), so it is subadditive for sums of subspaces (`nonrealOn_sup_le`). If t
exchanges two disjoint subspaces U1 and U2, then the index of t on the sum is dim U1, and thus the nonreal dimension of any g on the sum is at most 2
dim U1 = 2 index (`pair_le`).
`orbit_sum`: let a finite independent family of subspaces be permuted by t. Then the nonreal dimension of g on the sum of the family, minus twice the
index of t, is at most the sum of the same differences over the members that t keeps. The proof is by induction on the family. Remove one member U and
its image under t. The index is additive and the nonreal dimension is subadditive. If t keeps U, its difference is a term of the sum. If not,
`pair_le` shows that the pair contributes at most 0.
`orbit_bound`: if each kept member U has nonreal dimension at most 2 index + 2k(U), and the k(U) have a sum of at most m, then the nonreal dimension
on the total is at most 2 index + 2m.
`nonreal_top_le`: if the space is H + K and g^2 is the identity on H, then the rank minus the dimension of the kernel of g^2 - 1 is at most the
nonreal dimension on K, by subadditivity, because H contributes 0.

FIDELITY. This is a support file. It states no printed result of the paper. The index of an exchanged pair and the additivity of the index are
explicit hypotheses.
-/

namespace HXT52

section Defs

variable {B : Type}

noncomputable def indOn (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (f + 1) ⊓ U : Submodule ℝ (B →₀ ℝ))

noncomputable def nonrealOn (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  Module.finrank ℝ U - Module.finrank ℝ (LinearMap.ker (f * f - 1) ⊓ U : Submodule ℝ (B →₀ ℝ))

end Defs

section Core

variable {B : Type}

/-- (1) The nonreal dimension is the rank of `f * f - 1` on `U`. -/
theorem nonrealOn_eq_finrank_map [Fintype B] (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) :
    nonrealOn f U = Module.finrank ℝ (U.map (f * f - 1)) := by
  let d := f * f - 1
  have hr := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := U) (V₂ := B →₀ ℝ) (d.domRestrict U)
  have hk : Module.finrank ℝ (LinearMap.ker (d.domRestrict U)) =
      Module.finrank ℝ (LinearMap.ker d ⊓ U : Submodule ℝ (B →₀ ℝ)) := by
    rw [← Submodule.finrank_map_subtype_eq U (LinearMap.ker (d.domRestrict U)),
      LinearMap.ker_domRestrict, Submodule.map_comap_subtype, inf_comm]
  rw [LinearMap.range_domRestrict, hk] at hr
  unfold nonrealOn
  change Module.finrank ℝ U - Module.finrank ℝ (LinearMap.ker d ⊓ U : Submodule ℝ (B →₀ ℝ)) = _
  dsimp [d] at hr hk ⊢
  omega

/-- (3) Subadditive (no invariance needed). -/
theorem nonrealOn_sup_le [Fintype B] (f : Module.End ℝ (B →₀ ℝ)) (U1 U2 : Submodule ℝ (B →₀ ℝ)) :
    nonrealOn f (U1 ⊔ U2) ≤ nonrealOn f U1 + nonrealOn f U2 := by
  rw [nonrealOn_eq_finrank_map, nonrealOn_eq_finrank_map, nonrealOn_eq_finrank_map,
    Submodule.map_sup]
  exact Submodule.finrank_add_le_finrank_add_finrank (U1.map (f * f - 1)) (U2.map (f * f - 1))

lemma map_twice (t : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1)
    (U : Submodule ℝ (B →₀ ℝ)) : (U.map t).map t = U := by
  rw [← Submodule.map_comp]
  change U.map (t * t) = U
  rw [ht]
  exact Submodule.map_id U

lemma map_finrank [Fintype B] (t : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1)
    (U : Submodule ℝ (B →₀ ℝ)) : Module.finrank ℝ (U.map t) = Module.finrank ℝ U := by
  apply le_antisymm (Submodule.finrank_map_le t U)
  have h := Submodule.finrank_map_le t (U.map t)
  rw [map_twice t ht U] at h
  exact h

/-- (4) AN EXCHANGED PAIR (N17): the nonreal dimension of any `g` is at most twice the minus index of `t`. -/
theorem pair_le [Fintype B] (t g : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1) (U1 U2 : Submodule ℝ (B →₀ ℝ))
    (hd : Disjoint U1 U2) (hmap : U1.map t = U2)
    (h19pair : ∀ (t : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1) (U1 U2 : Submodule ℝ (B →₀ ℝ))
      (hd : Disjoint U1 U2) (hmap : U1.map t = U2), indOn t (U1 ⊔ U2) = Module.finrank ℝ U1) :
    nonrealOn g (U1 ⊔ U2) ≤ 2 * indOn t (U1 ⊔ U2) := by
  rw [h19pair t ht U1 U2 hd hmap]
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U1 U2
  rw [hd.eq_bot, finrank_bot, add_zero] at hs
  have he : Module.finrank ℝ U2 = Module.finrank ℝ U1 := by
    rw [← hmap, map_finrank t ht]
  unfold nonrealOn
  omega

lemma indep_subfamily (C D : Finset (Submodule ℝ (B →₀ ℝ)))
    (h : iSupIndep (fun U : C => U.1)) (hDC : D ⊆ C) :
    iSupIndep (fun U : D => U.1) := by
  exact h.comp (f := fun U : D => (⟨U.1, hDC U.2⟩ : C))
    (fun _ _ he => Subtype.ext (congrArg (fun X : C => X.1) he))

lemma indep_disjoint_rest (C D : Finset (Submodule ℝ (B →₀ ℝ)))
    (h : iSupIndep (fun U : C => U.1)) (hDC : D ⊆ C)
    (U : Submodule ℝ (B →₀ ℝ)) (hU : U ∈ C) (hn : U ∉ D) :
    Disjoint U (⨆ V ∈ D, V) := by
  apply (h ⟨U, hU⟩).mono_right
  refine iSup_le fun V => iSup_le fun hV => ?_
  refine le_iSup_of_le (⟨V, hDC hV⟩ : C) (le_iSup_of_le ?_ le_rfl)
  intro he
  have hvu : V = U := congrArg Subtype.val he
  exact hn (hvu ▸ hV)

lemma family_invariant (t : Module.End ℝ (B →₀ ℝ)) (C : Finset (Submodule ℝ (B →₀ ℝ)))
    (hC : ∀ U ∈ C, U.map t ∈ C) : ∀ x ∈ (⨆ U ∈ C, U), t x ∈ (⨆ U ∈ C, U) := by
  have hm : (⨆ U ∈ C, U).map t ≤ (⨆ U ∈ C, U) := by
    simp only [Submodule.map_iSup]
    exact iSup_le fun U => iSup_le fun hU => le_iSup_of_le (U.map t)
      (le_iSup_of_le (hC U hU) le_rfl)
  intro x hx
  exact hm (Submodule.mem_map_of_mem hx)

lemma invariant_of_map_eq (t : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ))
    (h : U.map t = U) : ∀ x ∈ U, t x ∈ U := by
  intro x hx
  rw [← h]
  exact Submodule.mem_map_of_mem hx

open Classical in
/-- (5) THE ORBIT SUM (N48's face sum, its linear algebra). -/
theorem orbit_sum [Fintype B] (t g : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1)
    (𝒞 : Finset (Submodule ℝ (B →₀ ℝ))) (hind : iSupIndep (fun U : 𝒞 => U.1))
    (htC : ∀ U ∈ 𝒞, U.map t ∈ 𝒞)
    (h19pair : ∀ (t : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1) (U1 U2 : Submodule ℝ (B →₀ ℝ))
      (hd : Disjoint U1 U2) (hmap : U1.map t = U2), indOn t (U1 ⊔ U2) = Module.finrank ℝ U1)
    (h19sup : ∀ (f : Module.End ℝ (B →₀ ℝ)) (U1 U2 : Submodule ℝ (B →₀ ℝ)) (hd : Disjoint U1 U2)
      (h1 : ∀ x ∈ U1, f x ∈ U1) (h2 : ∀ x ∈ U2, f x ∈ U2), indOn f (U1 ⊔ U2) = indOn f U1 + indOn f U2) :
    (nonrealOn g (⨆ U ∈ 𝒞, U) : ℤ) - 2 * (indOn t (⨆ U ∈ 𝒞, U) : ℤ) ≤
      ∑ U ∈ 𝒞.filter (fun U => U.map t = U), ((nonrealOn g U : ℤ) - 2 * (indOn t U : ℤ)) := by
  classical
  revert hind htC
  induction 𝒞 using Finset.strongInduction with
  | H C ih =>
    intro hind htC
    by_cases hempty : C = ∅
    · subst C
      have he : (⨆ U ∈ (∅ : Finset (Submodule ℝ (B →₀ ℝ))), U) = ⊥ := by
        exact iSup_eq_bot.mpr (fun U => iSup_eq_bot.mpr (fun h => False.elim (Finset.notMem_empty U h)))
      rw [he]
      simp [nonrealOn, indOn]
    obtain ⟨U, hU⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hV := htC U hU
    let D := (C.erase U).erase (U.map t)
    let O := U ⊔ U.map t
    let R := ⨆ V ∈ D, V
    have hDC : D ⊆ C := fun V hV => (Finset.mem_erase.mp (Finset.mem_erase.mp hV).2).2
    have hnU : U ∉ D := by simp [D]
    have hnV : U.map t ∉ D := by simp [D]
    have hDss : D ⊂ C := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hDC, ?_⟩
      intro he
      exact hnU (he ▸ hU)
    have htD : ∀ V ∈ D, V.map t ∈ D := by
      intro V hVD
      obtain ⟨hVU, hVC⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hVD).2
      have hVV := (Finset.mem_erase.mp hVD).1
      apply Finset.mem_erase.mpr
      constructor
      · intro he
        have he' := congrArg (fun X : Submodule ℝ (B →₀ ℝ) => X.map t) he
        rw [map_twice t ht, map_twice t ht] at he'
        exact hVU he'
      · apply Finset.mem_erase.mpr
        constructor
        · intro he
          have he' := congrArg (fun X : Submodule ℝ (B →₀ ℝ) => X.map t) he
          rw [map_twice t ht] at he'
          exact hVV he'
        · exact htC V hVC
    have hrest := ih D hDss (indep_subfamily C D hind hDC) htD
    have hCeq : C = insert U (insert (U.map t) D) := by
      ext V
      by_cases h1 : V = U <;> by_cases h2 : V = U.map t <;> simp_all [D]
    have htotal : (⨆ V ∈ C, V) = O ⊔ R := by
      rw [hCeq]
      rw [Finset.iSup_insert, Finset.iSup_insert]
      exact (sup_assoc U (U.map t) R).symm
    have hd : Disjoint O R := by
      by_cases hkeep : U.map t = U
      · have hO : O = U := by simp [O, hkeep]
        rw [hO]
        exact indep_disjoint_rest C D hind hDC U hU hnU
      · have hUVR := indep_disjoint_rest C (insert (U.map t) D) hind
          (Finset.insert_subset_iff.mpr ⟨hV, hDC⟩) U hU
          (by simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm hkeep, hnU⟩)
        rw [Finset.iSup_insert] at hUVR
        exact (indep_disjoint_rest C D hind hDC (U.map t) hV hnV).disjoint_sup_left_of_disjoint_sup_right hUVR
    have htO : O.map t = O := by
      dsimp [O]
      rw [Submodule.map_sup, map_twice t ht, sup_comm]
    have hindex := h19sup t O R hd (invariant_of_map_eq t O htO) (family_invariant t D htD)
    have hsub := nonrealOn_sup_le g O R
    have hsubZ : (nonrealOn g (O ⊔ R) : ℤ) ≤ (nonrealOn g O : ℤ) + (nonrealOn g R : ℤ) :=
      by exact_mod_cast hsub
    have hindexZ : (indOn t (O ⊔ R) : ℤ) = (indOn t O : ℤ) + (indOn t R : ℤ) :=
      by exact_mod_cast hindex
    rw [htotal]
    by_cases hkeep : U.map t = U
    · have hO : O = U := by simp [O, hkeep]
      have hsum : (∑ V ∈ C.filter (fun V => V.map t = V),
          ((nonrealOn g V : ℤ) - 2 * (indOn t V : ℤ))) =
          ((nonrealOn g U : ℤ) - 2 * (indOn t U : ℤ)) +
          ∑ V ∈ D.filter (fun V => V.map t = V),
            ((nonrealOn g V : ℤ) - 2 * (indOn t V : ℤ)) := by
        rw [hCeq, hkeep, Finset.insert_idem, Finset.filter_insert, if_pos hkeep,
          Finset.sum_insert (by exact fun h => hnU (Finset.mem_filter.mp h).1)]
      rw [hsum, hO]
      rw [hO] at hsubZ hindexZ
      change (nonrealOn g R : ℤ) - 2 * (indOn t R : ℤ) ≤ _ at hrest
      omega
    · have hdUV : Disjoint U (U.map t) := hind.pairwiseDisjoint
        (show (⟨U, hU⟩ : C) ≠ ⟨U.map t, hV⟩ from
          fun he => hkeep (congrArg Subtype.val he).symm)
      have hp := pair_le t g ht U (U.map t) hdUV rfl h19pair
      have hpZ : (nonrealOn g O : ℤ) ≤ 2 * (indOn t O : ℤ) := by exact_mod_cast hp
      have hnotV : (U.map t).map t ≠ U.map t := by
        rw [map_twice t ht]
        exact Ne.symm hkeep
      have hsum : (∑ V ∈ C.filter (fun V => V.map t = V),
          ((nonrealOn g V : ℤ) - 2 * (indOn t V : ℤ))) =
          ∑ V ∈ D.filter (fun V => V.map t = V),
            ((nonrealOn g V : ℤ) - 2 * (indOn t V : ℤ)) := by
        rw [hCeq, Finset.filter_insert, if_neg hkeep, Finset.filter_insert, if_neg hnotV]
      rw [hsum]
      change (nonrealOn g R : ℤ) - 2 * (indOn t R : ℤ) ≤ _ at hrest
      omega

open Classical in
/-- (6) THE ORBIT BOUND: kept members with `nonrealOn ≤ 2 indOn + 2 k`, `∑ k ≤ m`, give `≤ 2 indOn + 2 m` on the
sum (GD2: `m = 1`, one tripod; OPP-EXACT: `m = 0`). -/
theorem orbit_bound [Fintype B] (t g : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1)
    (𝒞 : Finset (Submodule ℝ (B →₀ ℝ))) (hind : iSupIndep (fun U : 𝒞 => U.1))
    (htC : ∀ U ∈ 𝒞, U.map t ∈ 𝒞) (k : Submodule ℝ (B →₀ ℝ) → ℕ) (m : ℕ)
    (hk : ∀ U ∈ 𝒞, U.map t = U → nonrealOn g U ≤ 2 * indOn t U + 2 * k U)
    (hm : ∑ U ∈ 𝒞.filter (fun U => U.map t = U), k U ≤ m)
    (h19pair : ∀ (t : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1) (U1 U2 : Submodule ℝ (B →₀ ℝ))
      (hd : Disjoint U1 U2) (hmap : U1.map t = U2), indOn t (U1 ⊔ U2) = Module.finrank ℝ U1)
    (h19sup : ∀ (f : Module.End ℝ (B →₀ ℝ)) (U1 U2 : Submodule ℝ (B →₀ ℝ)) (hd : Disjoint U1 U2)
      (h1 : ∀ x ∈ U1, f x ∈ U1) (h2 : ∀ x ∈ U2, f x ∈ U2), indOn f (U1 ⊔ U2) = indOn f U1 + indOn f U2) :
    nonrealOn g (⨆ U ∈ 𝒞, U) ≤ 2 * indOn t (⨆ U ∈ 𝒞, U) + 2 * m := by
  classical
  have ho := orbit_sum t g ht 𝒞 hind htC h19pair h19sup
  have hs : (∑ U ∈ 𝒞.filter (fun U => U.map t = U),
      ((nonrealOn g U : ℤ) - 2 * (indOn t U : ℤ))) ≤
      ∑ U ∈ 𝒞.filter (fun U => U.map t = U), 2 * (k U : ℤ) := by
    apply Finset.sum_le_sum
    intro U hU
    obtain ⟨hUC, hkeep⟩ := Finset.mem_filter.mp hU
    have hb := hk U hUC hkeep
    have hbZ : (nonrealOn g U : ℤ) ≤ 2 * (indOn t U : ℤ) + 2 * (k U : ℤ) := by exact_mod_cast hb
    omega
  rw [← Finset.mul_sum] at hs
  have hmZ : (∑ U ∈ 𝒞.filter (fun U => U.map t = U), (k U : ℤ)) ≤ (m : ℤ) := by exact_mod_cast hm
  omega

/-- (7) THE FIXED PART CARRIES NO NONREAL DIMENSION: `ρ`'s numerator `card B - dim ker (g * g - 1)` is at most the
nonreal dimension on a complement `K` of a subspace `H` fixed by `g * g` (`K = H^⊥` for a face). -/
theorem nonreal_top_le [Fintype B] (g : Module.End ℝ (B →₀ ℝ)) (H K : Submodule ℝ (B →₀ ℝ)) (hHK : H ⊔ K = ⊤)
    (hfix : ∀ x ∈ H, (g * g) x = x) :
    (Fintype.card B : ℤ) - (Module.finrank ℝ (LinearMap.ker (g * g - 1)) : ℤ) ≤ (nonrealOn g K : ℤ) := by
  have hh : H ≤ LinearMap.ker (g * g - 1) := by
    intro x hx
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, hfix x hx, sub_self]
  have hn : nonrealOn g H = 0 := by
    rw [nonrealOn, inf_eq_right.mpr hh, Nat.sub_self]
  have hs := nonrealOn_sup_le g H K
  rw [hHK, hn, zero_add] at hs
  have hk : Module.finrank ℝ (LinearMap.ker (g * g - 1)) ≤ Fintype.card B := by
    have hh := Submodule.finrank_le (LinearMap.ker (g * g - 1))
    rw [Module.finrank_finsupp_self] at hh
    exact hh
  rw [nonrealOn, inf_top_eq, finrank_top, Module.finrank_finsupp_self] at hs
  omega

end Core

end HXT52
