/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step47.Basic
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step20.Glue

@[expose] public section

/-!
# Levels, `R`, `S` and diagram automorphisms: shared statements

HAND PROOF. (1) Values: `R α_j = -α_j` for `j` white, `R(-α_j) = α_j` for `j` black; `S` is `c_b`
outside the level `0`, and `S R` is `c_w` on the almost positive roots that are not negatives of
black simple roots. (2) A permutation of the simple roots that keeps the matrix and the colours
commutes with `R`, `S` and `a ↦ x_a`, maps the almost positive roots onto themselves and keeps
compatibility; these are earlier statements in the notation of this folder. (3) A map that commutes
with `R` and maps the levels `0` and `1` onto themselves maps each level onto itself, as the level
`i + 2` is the image of the level `i` under `R`.

(4) Under the hypothesis that the levels `0, …, h + 1` are a partition with `R Π_i = Π_(i+2)`,
indices modulo `h + 2`: `R^k` maps the level `i` into the level `(i + 2k) mod (h + 2)`; the level
`h` is the set of the white simple roots and the level `h + 1` is the set of the negatives of the
black simple roots, since `R` is injective; so `R a = -a` on these two levels and `R a = c a` on the
other levels.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F47

namespace Shared

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem simpleRoot_ne_neg_simpleRoot (i j : B) : simpleRoot i ≠ -simpleRoot j := by
  have h : simpleRoot i ≠ -simpleRoot j :=
    F20.TauApi.TauInt.ne_neg_simpleRoot_of_nonneg (F20.TauApi.TauInt.simpleRoot_nonneg i) j
  exact h

theorem simpleRoot_mem_aPos' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (j : B) :
    simpleRoot j ∈ aPos cs := by
  have h : simpleRoot j ∈ positiveRoots cs := F20.TauApi.TauInt.simpleRoot_mem_positiveRoots cs j
  exact (F16.mem_aPos cs _).2 (Or.inl h)

theorem neg_simpleRoot_mem_aPos' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (j : B) :
    -simpleRoot j ∈ aPos cs :=
  (F16.mem_aPos cs _).2 (Or.inr ⟨j, rfl⟩)

/-- `R α_j = -α_j` for `j` white (`Rphi`'s first branch). -/
theorem rphi_simpleRoot_white [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = false) : Rphi χ (simpleRoot j) = -simpleRoot j := by
  have h : ∃ i, χ.colour i = false ∧ simpleRoot j = simpleRoot i := ⟨j, hj, rfl⟩
  unfold F16.Rphi
  rw [ite_eq_left h]

/-- `R (-α_j) = α_j` for `j` black (`Rphi`'s first test fails, the second holds). -/
theorem rphi_neg_simpleRoot_black [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = true) : Rphi χ (-simpleRoot j) = simpleRoot j := by
  have h1 : ¬ ∃ i, χ.colour i = false ∧ -simpleRoot j = simpleRoot i := by
    rintro ⟨i, -, hi⟩
    exact simpleRoot_ne_neg_simpleRoot i j hi.symm
  have h2 : ∃ i, χ.colour i = true ∧ -simpleRoot j = -simpleRoot i := ⟨j, hj, rfl⟩
  unfold F16.Rphi
  rw [ite_eq_right h1, ite_eq_left h2, neg_neg]

/-- `R '' Π_w = -Π_w`. -/
theorem image_rphi_white [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Rphi χ '' {a | ∃ j, χ.colour j = false ∧ a = simpleRoot j} =
      {a | ∃ j, χ.colour j = false ∧ a = -simpleRoot j} := by
  ext b
  constructor
  · rintro ⟨a, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, rphi_simpleRoot_white χ hj⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨simpleRoot j, ⟨j, hj, rfl⟩, rphi_simpleRoot_white χ hj⟩

/-- `R '' (-Π_b) = Π_b`. -/
theorem image_rphi_negBlack [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Rphi χ '' {a | ∃ j, χ.colour j = true ∧ a = -simpleRoot j} =
      {a | ∃ j, χ.colour j = true ∧ a = simpleRoot j} := by
  ext b
  constructor
  · rintro ⟨a, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, rphi_neg_simpleRoot_black χ hj⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨-simpleRoot j, ⟨j, hj, rfl⟩, rphi_neg_simpleRoot_black χ hj⟩

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem thetaV_eq_mapDomain (δ : Equiv.Perm B) (v : B →₀ ℝ) : F20.thetaV δ v = Finsupp.mapDomain δ v := by
  unfold F20.thetaV
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

/-- **BRIDGE** on images of sets. -/
theorem image_thetaV (δ : Equiv.Perm B) (s : Set (B →₀ ℝ)) :
    ⇑(F20.thetaV δ) '' s = Finsupp.mapDomain δ '' s :=
  Set.image_congr (fun v _ => thetaV_eq_mapDomain δ v)

/-- `Finsupp.mapDomain f α_i = α_{f i}` (any index map `f`). -/
theorem mapDomain_simpleRoot {X Y : Type} (f : X → Y) (i : X) :
    Finsupp.mapDomain f (simpleRoot i) = simpleRoot (f i) := by
  unfold F16.simpleRoot
  exact Finsupp.mapDomain_single

/-- `Finsupp.mapDomain f (-v) = -Finsupp.mapDomain f v` (any index map `f`). -/
theorem mapDomain_neg {X Y : Type} (f : X → Y) (v : X →₀ ℝ) :
    Finsupp.mapDomain f (-v) = -Finsupp.mapDomain f v := by
  have h := Finsupp.mapDomain_sub (v₁ := (0 : X →₀ ℝ)) (v₂ := v) (f := f)
  rwa [zero_sub, Finsupp.mapDomain_zero, zero_sub] at h

theorem l0_simple [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) (i : B)
    (v : B →₀ ℝ) :
    Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v) =
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple (δ i)) (Finsupp.mapDomain δ v) := by
  have h := (F20.lemma0_comm cs (F20.Glue.ofF16 χ) δ hδM hδc).2.2.1 i v
  rw [thetaV_eq_mapDomain, thetaV_eq_mapDomain] at h
  exact h

theorem l0_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) (a : B →₀ ℝ) :
    Finsupp.mapDomain δ (xv χ a) = xv χ (Finsupp.mapDomain δ a) := by
  have h := (F20.lemma0_comm cs (F20.Glue.ofF16 χ) δ hδM hδc).2.2.2 a
  rw [thetaV_eq_mapDomain, thetaV_eq_mapDomain] at h
  exact h

theorem l0_sphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) (a : B →₀ ℝ) :
    Finsupp.mapDomain δ (Sphi χ a) = Sphi χ (Finsupp.mapDomain δ a) := by
  have h := ((F20.lemma0_stable cs (F20.Glue.ofF16 χ) δ hδM hδc).2.2.2 a).1
  rw [thetaV_eq_mapDomain, thetaV_eq_mapDomain] at h
  exact h

theorem l0_rphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) (a : B →₀ ℝ) :
    Finsupp.mapDomain δ (Rphi χ a) = Rphi χ (Finsupp.mapDomain δ a) := by
  have h := ((F20.lemma0_stable cs (F20.Glue.ofF16 χ) δ hδM hδc).2.2.2 a).2.1
  rw [thetaV_eq_mapDomain, thetaV_eq_mapDomain] at h
  exact h

theorem l0_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) :
    Finsupp.mapDomain δ '' (aPos cs : Set (B →₀ ℝ)) = (aPos cs : Set (B →₀ ℝ)) := by
  have h := (F20.lemma0_stable cs (F20.Glue.ofF16 χ) δ hδM hδc).1
  rw [image_thetaV] at h
  exact h

theorem l0_negSimple [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) (e : Bool) :
    Finsupp.mapDomain δ '' {a | ∃ i, χ.colour i = e ∧ a = -simpleRoot i} =
      {a | ∃ i, χ.colour i = e ∧ a = -simpleRoot i} := by
  have h := (F20.lemma0_stable cs (F20.Glue.ofF16 χ) δ hδM hδc).2.2.1 e
  rw [image_thetaV] at h
  exact h

theorem l0_conj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) (z : W) :
    ∃ z' : W, ∀ v, Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation cs z v) =
      F16.CoxeterSystem.geometricRepresentation cs z' (Finsupp.mapDomain δ v) := by
  obtain ⟨z', hz'⟩ := (F20.lemma0_cpf cs (F20.Glue.ofF16 χ) δ hδM hδc).2.2.1 z
  refine ⟨z', fun v => ?_⟩
  have h := hz' v
  rw [thetaV_eq_mapDomain, thetaV_eq_mapDomain] at h
  exact h

open Classical in
theorem l0_gamma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i)
    (f : Finset (B →₀ ℝ)) :
    f ∈ gammaC χ ↔ f.image (Finsupp.mapDomain δ) ∈ gammaC χ := by
  have h := (F20.lemma0_cpf cs (F20.Glue.ofF16 χ) δ hδM hδc).2.1 f
  rw [show ⇑(F20.thetaV δ) = Finsupp.mapDomain δ from funext (thetaV_eq_mapDomain δ)] at h
  exact h

theorem rphi_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Rphi χ a ∈ aPos cs := by
  exact F20.TauApi.TauInt.Rphi_mem_aPos cs (F20.Glue.ofF16 χ) ha

theorem rphi_bijOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact F20.TauApi.TauInt.Rphi_bijOn cs (F20.Glue.ofF16 χ)

theorem sphi_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Sphi χ a ∈ aPos cs := by
  have h := F20.TauApi.TauInt.tauC_mem_aPos cs (F20.Glue.ofF16 χ) true (a := a) ha
  rw [← F20.TauApi.TauInt.Sphi_eq_tauC] at h
  exact h

theorem sphi_sphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Sphi χ (Sphi χ a) = a := by
  have h := F20.TauApi.TauInt.tauC_tauC cs (F20.Glue.ofF16 χ) true (a := a) ha
  rw [← F20.TauApi.TauInt.Sphi_eq_tauC, ← F20.TauApi.TauInt.Sphi_eq_tauC] at h
  exact h

theorem sr_sr [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Sphi χ (Rphi χ (Sphi χ (Rphi χ a))) = a := by
  have hT := F20.tau_eq cs (F20.Glue.ofF16 χ)
  have h1 : Sphi χ (Rphi χ a) = F20.tauC (F20.Glue.ofF16 χ) false a := hT.2.2.1 a ha
  have h2 := F20.TauApi.TauInt.tauC_mem_aPos cs (F20.Glue.ofF16 χ) false (a := a) ha
  have h3 : Sphi χ (Rphi χ (F20.tauC (F20.Glue.ofF16 χ) false a)) =
      F20.tauC (F20.Glue.ofF16 χ) false (F20.tauC (F20.Glue.ofF16 χ) false a) := hT.2.2.1 _ h2
  rw [h1, h3]
  exact F20.TauApi.TauInt.tauC_tauC cs (F20.Glue.ofF16 χ) false ha

/-- `Π^(0) = -Π_w`. -/
theorem lev_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    lev χ 0 = {a | ∃ j, χ.colour j = false ∧ a = -simpleRoot j} := by
  unfold F16.lev
  rw [ite_eq_left (by norm_num), show (0 : ℕ) / 2 = 0 from rfl, Function.iterate_zero, Set.image_id]

/-- `Π^(1) = Π_b`. -/
theorem lev_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    lev χ 1 = {a | ∃ j, χ.colour j = true ∧ a = simpleRoot j} := by
  unfold F16.lev
  rw [ite_eq_right (by norm_num), show (1 : ℕ) / 2 = 0 from rfl, Function.iterate_zero, Set.image_id]

theorem lev_add_two [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : ℕ) :
    lev χ (i + 2) = Rphi χ '' lev χ i := by
  unfold F16.lev
  rw [show (i + 2) % 2 = i % 2 from Nat.add_mod_right i 2, show (i + 2) / 2 = i / 2 + 1 by omega]
  split_ifs <;> rw [Function.iterate_succ', Set.image_comp]

/-- A map `T` that commutes with `R` and maps `Π^(0)` and `Π^(1)` onto themselves maps every level onto itself
(no hypothesis on the levels). -/
theorem image_lev_of_comm [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (T : (B →₀ ℝ) → (B →₀ ℝ)) (hT : ∀ a, T (Rphi χ a) = Rphi χ (T a)) (h0 : T '' lev χ 0 = lev χ 0)
    (h1 : T '' lev χ 1 = lev χ 1) :
    ∀ i, T '' lev χ i = lev χ i := by
  have key : ∀ k, T '' lev χ k = lev χ k ∧ T '' lev χ (k + 1) = lev χ (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 from rfl, lev_add_two, ← Set.image_comp,
        show T ∘ Rphi χ = Rphi χ ∘ T from funext hT, Set.image_comp, ih.1]
  exact fun i => (key i).1

/-- `S` is `c_b` off `Π^(0) = -Π_w` (on all of `V`; `S = τ_b`). -/
theorem sphi_of_not_mem_lev_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∉ lev χ 0) :
    Sphi χ a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) a := by
  rw [lev_zero] at ha
  refine (F20.TauApi.TauInt.Sphi_eq_tauC (F20.Glue.ofF16 χ) a).trans ?_
  unfold F20.tauC
  rw [ite_eq_right]
  · rfl
  · rintro ⟨i, hi, hai⟩
    change χ.colour i ≠ true at hi
    exact ha ⟨i, by simpa using hi, hai⟩

/-- `S R` (`R` first) is `c_w` on `Φ_{≥-1} \ -Π_b` (`S R = τ_w` on `Φ_{≥-1}`). -/
theorem sr_of_not_negBlack [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : ¬ ∃ j, χ.colour j = true ∧ a = -simpleRoot j) :
    Sphi χ (Rphi χ a) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a := by
  refine ((F20.tau_eq cs (F20.Glue.ofF16 χ)).2.2.1 a ha).trans ?_
  unfold F20.tauC
  rw [ite_eq_right]
  · rfl
  · rintro ⟨i, hi, hai⟩
    change χ.colour i ≠ false at hi
    exact hb ⟨i, by simpa using hi, hai⟩

/-- Under (L1) an almost positive root lies in at most one level `Π^(i)`, `i ≤ h + 1`. -/
theorem lev_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    {i j : ℕ} {a : B →₀ ℝ} (hi : i ≤ χ.order + 1) (hj : j ≤ χ.order + 1) (hai : a ∈ lev χ i)
    (haj : a ∈ lev χ j) : i = j := by
  obtain ⟨k, -, huniq⟩ := hL.2.1 a (Finset.mem_coe.mp (hL.1 i hi hai))
  exact (huniq i ⟨hi, hai⟩).trans (huniq j ⟨hj, haj⟩).symm

theorem top_levels [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    lev χ χ.order = {a | ∃ j, χ.colour j = false ∧ a = simpleRoot j} ∧
      lev χ (χ.order + 1) = {a | ∃ j, χ.colour j = true ∧ a = -simpleRoot j} := by
  have hinj : Set.InjOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) := (rphi_bijOn cs χ).injOn
  constructor
  · have h1 : lev χ χ.order ⊆ (aPos cs : Set (B →₀ ℝ)) := hL.1 χ.order (Nat.le_succ _)
    have h2 : {a | ∃ j, χ.colour j = false ∧ a = simpleRoot j} ⊆ (aPos cs : Set (B →₀ ℝ)) := by
      rintro a ⟨j, -, rfl⟩
      exact Finset.mem_coe.mpr (simpleRoot_mem_aPos' cs j)
    refine (hinj.image_eq_image_iff h1 h2).mp ?_
    rw [hL.2.2 χ.order (Nat.le_succ _), Nat.mod_self, lev_zero, image_rphi_white]
  · have h1 : lev χ (χ.order + 1) ⊆ (aPos cs : Set (B →₀ ℝ)) := hL.1 (χ.order + 1) le_rfl
    have h2 : {a | ∃ j, χ.colour j = true ∧ a = -simpleRoot j} ⊆ (aPos cs : Set (B →₀ ℝ)) := by
      rintro a ⟨j, -, rfl⟩
      exact Finset.mem_coe.mpr (neg_simpleRoot_mem_aPos' cs j)
    have hmod : (χ.order + 1 + 2) % (χ.order + 2) = 1 := by
      rw [show χ.order + 1 + 2 = 1 + (χ.order + 2) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    refine (hinj.image_eq_image_iff h1 h2).mp ?_
    rw [hL.2.2 (χ.order + 1) le_rfl, hmod, lev_one, image_rphi_negBlack]

/-- Under (L1): `a ∈ Π^(i)` (`i ≤ h + 1`) gives `R^k a ∈ Π^((i + 2k) mod (h + 2))`. -/
theorem lev_iterate [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    {i : ℕ} (hi : i ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ i) (k : ℕ) :
    (Rphi χ)^[k] a ∈ lev χ ((i + 2 * k) % (χ.order + 2)) := by
  induction k with
  | zero =>
    have hlt : i < χ.order + 2 := by omega
    rw [Function.iterate_zero_apply, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hlt]
    exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hj : (i + 2 * k) % (χ.order + 2) ≤ χ.order + 1 := by
      have := Nat.mod_lt (i + 2 * k) (show χ.order + 2 > 0 by omega)
      omega
    have hmem : Rphi χ ((Rphi χ)^[k] a) ∈ Rphi χ '' lev χ ((i + 2 * k) % (χ.order + 2)) :=
      Set.mem_image_of_mem (Rphi χ) ih
    rw [hL.2.2 _ hj, Nat.mod_add_mod, show i + 2 * k + 2 = i + 2 * (k + 1) by ring] at hmem
    exact hmem

/-- Under (L1): `R a = -a` on the two top levels `Π^(h) ∪ Π^(h+1)`. -/
theorem rphi_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    {a : B →₀ ℝ} (ha : a ∈ lev χ χ.order ∪ lev χ (χ.order + 1)) : Rphi χ a = -a := by
  obtain ⟨htop0, htop1⟩ := top_levels cs χ hL
  rw [htop0, htop1] at ha
  rcases ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact rphi_simpleRoot_white χ hj
  · rw [rphi_neg_simpleRoot_black χ hj, neg_neg]

/-- Under (L1): `R a = c a` on `Π^(i)` for `i < h`. -/
theorem rphi_low [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    {i : ℕ} (hi : i < χ.order) {a : B →₀ ℝ} (ha : a ∈ lev χ i) :
    Rphi χ a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a := by
  obtain ⟨htop0, htop1⟩ := top_levels cs χ hL
  have hw : ¬ ∃ j, χ.colour j = false ∧ a = simpleRoot j := by
    rintro ⟨j, hj, haj⟩
    have h' : a ∈ lev χ χ.order := by
      rw [htop0]
      exact ⟨j, hj, haj⟩
    have := lev_unique cs χ hL (by omega) (Nat.le_succ _) ha h'
    omega
  have hb : ¬ ∃ j, χ.colour j = true ∧ a = -simpleRoot j := by
    rintro ⟨j, hj, haj⟩
    have h' : a ∈ lev χ (χ.order + 1) := by
      rw [htop1]
      exact ⟨j, hj, haj⟩
    have := lev_unique cs χ hL (by omega) le_rfl ha h'
    omega
  unfold F16.Rphi
  rw [ite_eq_right hw, ite_eq_right hb]

end Exports

end Shared

end F47
