/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step72.Rot
public import Library.ParkingComplex.Step44.Main

@[expose] public section

/-!
# The levels of the positive roots

HAND PROOF. Let the system be irreducible. The levels divide the almost positive roots, so the level is unique. The levels `0` and `h + 1` contain
exactly the negative simple roots, so the positive roots are those of the levels `1, ..., h` (`lev_pos`, `exists_lev`). On a root of a level `p` with
`1 ≤ p ≤ h - 1` the rotation `R` is the Coxeter element `c`: the root is not negative simple, and it is not a white simple root, because these have
the level `h`. A finite set of positive roots can be put in the order of rising levels (`exists_sorted`). The space orthogonal to the `α_j`, `j ∈ J`,
has dimension `n - |J|` (`finrank_perp`): the map to the products with the `α_j` is surjective, because on the span of these `α_j` it is injective, as
the form is positive definite.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F72.Lev

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem lev_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    {a : B →₀ ℝ} {p q : ℕ} (hp : a ∈ lev χ p) (hq : a ∈ lev χ q) (hp' : p ≤ χ.order + 1) (hq' : q ≤ χ.order + 1) :
    p = q := by
  obtain ⟨hsub, hpart, -⟩ := Rot.levelsL1_of cs hirr χ
  obtain ⟨i, -, huniq⟩ := hpart a (hsub p hp' hp)
  exact (huniq p ⟨hp', hp⟩).trans (huniq q ⟨hq', hq⟩).symm

theorem lev_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    {a : B →₀ ℝ} {p : ℕ} (ha : a ∈ lev χ p) (hp1 : 1 ≤ p) (hph : p ≤ χ.order) : a ∈ positiveRoots cs := by
  have hL := Rot.levelsL1_of cs hirr χ
  have hA : a ∈ aPos cs := hL.1 p (by omega) ha
  rcases (F44.Bridge.mem_aPos cs a).mp hA with hpos | ⟨j, rfl⟩
  · exact hpos
  · exfalso
    by_cases hj : χ.colour j = true
    · have h1 : -simpleRoot j ∈ lev χ (χ.order + 1) := by
        rw [(F44.top_levels cs χ hL).2]
        exact ⟨j, hj, rfl⟩
      have := lev_unique cs hirr χ ha h1 (by omega) le_rfl
      omega
    · have h0 : -simpleRoot j ∈ lev χ 0 := by
        unfold lev
        rw [if_pos (by norm_num)]
        exact ⟨-simpleRoot j, ⟨j, by simpa using hj, rfl⟩, rfl⟩
      have := lev_unique cs hirr χ ha h0 (by omega) (by omega)
      omega

theorem exists_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ positiveRoots cs) : ∃ p, 1 ≤ p ∧ p ≤ χ.order ∧ a ∈ lev χ p := by
  have hL := Rot.levelsL1_of cs hirr χ
  have hnn : ∀ i, 0 ≤ a i := ha.2
  have hA : a ∈ aPos cs := (F44.Bridge.mem_aPos cs a).mpr (Or.inl ha)
  obtain ⟨p, ⟨hp, hpa⟩, -⟩ := hL.2.1 a hA
  refine ⟨p, ?_, ?_, hpa⟩
  · rcases Nat.eq_zero_or_pos p with rfl | hp0
    · exfalso
      unfold lev at hpa
      rw [if_pos (by norm_num)] at hpa
      obtain ⟨x, ⟨j, _, rfl⟩, hx⟩ := hpa
      have h := hnn j
      rw [← hx] at h
      norm_num [simpleRoot] at h
    · exact hp0
  · by_contra hph
    have hp' : p = χ.order + 1 := by omega
    rw [hp', (F44.top_levels cs χ hL).2] at hpa
    obtain ⟨j, _, rfl⟩ := hpa
    have h := hnn j
    norm_num [simpleRoot] at h

theorem Rphi_eq_cox_of_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {a : B →₀ ℝ} {p : ℕ} (ha : a ∈ lev χ p) (hp1 : 1 ≤ p) (hph : p + 1 ≤ χ.order) :
    Rphi χ a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a := by
  have hL := Rot.levelsL1_of cs hirr χ
  have hnn : ∀ i, 0 ≤ a i := (lev_pos cs hirr χ ha hp1 (by omega)).2
  have h1 : ¬ ∃ i, χ.colour i = false ∧ a = simpleRoot i := by
    rintro ⟨i, hi, rfl⟩
    have h2 : simpleRoot i ∈ lev χ χ.order := by
      rw [(F44.top_levels cs χ hL).1]
      exact ⟨i, hi, rfl⟩
    have := lev_unique cs hirr χ ha h2 (by omega) (by omega)
    omega
  have h2 : ¬ ∃ i, χ.colour i = true ∧ a = -simpleRoot i := by
    rintro ⟨i, _, rfl⟩
    have h := hnn i
    norm_num [simpleRoot] at h
  unfold Rphi
  rw [if_neg h1, if_neg h2]

theorem finrank_perp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (J : Finset B) :
    Module.finrank ℝ ((⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j)) :
        Submodule ℝ (B →₀ ℝ))) = Fintype.card B - J.card := by
  classical
  let φ : (B →₀ ℝ) →ₗ[ℝ] (J → ℝ) :=
    LinearMap.pi (fun j : J => F16.CoxeterMatrix.geometricForm M (simpleRoot (j : B)))
  have hφ : ∀ v (j : J), φ v j = F16.CoxeterMatrix.geometricForm M (simpleRoot (j : B)) v := fun _ _ => rfl
  have hker : LinearMap.ker φ =
      (⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j)) : Submodule ℝ (B →₀ ℝ)) := by
    ext v
    rw [Prim.mem_perp_iff, LinearMap.mem_ker]
    constructor
    · intro h j hj
      have := congrFun h ⟨j, hj⟩
      rwa [hφ] at this
    · intro h
      funext j
      rw [hφ]
      exact h j j.2
  let S : Submodule ℝ (B →₀ ℝ) := Finsupp.supported ℝ ℝ (↑J : Set B)
  have hS : Module.finrank ℝ S = J.card := by
    rw [(Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ) (↑J : Set B)).finrank_eq, Module.finrank_finsupp_self]
    simp
  have hinj : Function.Injective (φ.comp S.subtype) := by
    intro a b hab
    have hab' : φ ((a : B →₀ ℝ) - b) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hab
    have hx' : ((a : B →₀ ℝ) - b) ∈ LinearMap.ker φ := hab'
    rw [hker, Prim.mem_perp_iff] at hx'
    have hsupp : ∀ i, i ∉ J → ((a : B →₀ ℝ) - b) i = 0 := fun i hi =>
      (Finsupp.mem_supported' _ _).mp (S.sub_mem a.2 b.2) i (by simpa using hi)
    by_contra hne
    have hne' : ((a : B →₀ ℝ) - b) ≠ 0 := fun h => hne (Subtype.ext (sub_eq_zero.mp h))
    have h1 := F16.Glue.geometricForm_pos cs _ hne'
    have h2 := Prim.form_eq_zero_of_supp J _ _ hsupp hx'
    linarith
  have hsurj : Function.Surjective (φ.comp S.subtype) :=
    (@LinearMap.injective_iff_surjective_of_finrank_eq_finrank ℝ S _ _ _ (J → ℝ) _ _ _ _
      (by rw [hS, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]) (φ.comp S.subtype)).mp hinj
  have hrange : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, hx⟩
  have := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, hker, Module.finrank_finsupp_self,
    Fintype.card_coe] at this
  omega

theorem exists_sorted [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (s : Finset (B →₀ ℝ)) (hs : ∀ r ∈ s, r ∈ positiveRoots cs) :
    ∃ l : List (B →₀ ℝ), l.Nodup ∧ l.toFinset = s ∧
      l.Pairwise (fun a b => ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ χ.order ∧ a ∈ lev χ p ∧ b ∈ lev χ q) := by
  classical
  let f : (B →₀ ℝ) → ℕ := fun a =>
    if h : a ∈ positiveRoots cs then Classical.choose (exists_lev cs hirr χ h) else 0
  have hf : ∀ a ∈ s, 1 ≤ f a ∧ f a ≤ χ.order ∧ a ∈ lev χ (f a) := by
    intro a ha
    have h := hs a ha
    simp only [f, dif_pos h]
    exact Classical.choose_spec (exists_lev cs hirr χ h)
  let r : (B →₀ ℝ) → (B →₀ ℝ) → Prop := fun a b => f a ≤ f b
  have : Std.Total r := ⟨fun a b => le_total (f a) (f b)⟩
  have : IsTrans (B →₀ ℝ) r := ⟨fun _ _ _ hab hbc => le_trans hab hbc⟩
  have hperm := List.perm_insertionSort r s.toList
  refine ⟨List.insertionSort r s.toList, hperm.nodup_iff.mpr s.nodup_toList, ?_, ?_⟩
  · rw [List.toFinset_eq_of_perm _ _ hperm, Finset.toList_toFinset]
  · refine (List.pairwise_insertionSort r s.toList).imp_of_mem ?_
    intro a b ha hb hab
    have ha' : a ∈ s := Finset.mem_toList.mp (hperm.subset ha)
    have hb' : b ∈ s := Finset.mem_toList.mp (hperm.subset hb)
    obtain ⟨h1a, -, hla⟩ := hf a ha'
    obtain ⟨-, h2b, hlb⟩ := hf b hb'
    exact ⟨f a, f b, h1a, hab, h2b, hla, hlb⟩

end F72.Lev
