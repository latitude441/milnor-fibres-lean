/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ConnectedOfCentre

@[expose] public section

/-!
# Positive invariant forms go to folded root systems

HAND PROOF. `SIG1S` is the set of the end points of paths in the regular part, straight near the end, along which all wall functions have real end values. `GoodFormS` says that there is an invariant form of degree `mh + 2` with a given property `q` of its values on `SIG1S` without `0`.
1. `restrict_bS`: let `U` be a subspace of `E` such that the smaller root system on `U` comes from the root system on `E` by restriction (`RestrictHyp`). A path in `U` is a path in `E`. It stays regular, because each root of `E` restricts to a non-zero multiple of a root of `U`; it stays straight near the end. A flat field along it in `E` projects to a flat field in `U`, so the end values are real. So `SIG1S` of `U` goes into `SIG1S` of `E`.
2. `restrict_cS`, `goodForm_restrictS`: so the restriction of a good form on `E` to `U` is a good form. It is invariant, because each element of the smaller group is the restriction of an element of the larger group.
3. `sig_isoS`, `goodForm_isoS`, `goodForm_transferS`: an isometry carries the paths, the flat fields and the forms. Two root systems with the same Gram matrix of simple roots are isometric, so the statement depends only on the Gram matrix.
4. `posOdd_of_restrictS`, `reducesS`: a folding of the Coxeter graph gives such a subspace, with the same order of the Coxeter element, and a two-colouring of the folded graph pulls back.
5. `thm_REDS`: the foldings `E₆ → F₄`, `D₆ → H₃`, `E₈ → H₄` give the three implications.

FIDELITY. This is a support file. It states no printed result: each part of `thm_REDS` is an implication between two types, and `m` odd is not used in its proof.
-/

open scoped InnerProductSpace

open Filter Topology Finset FOLDU THMRED

namespace REDS

set_option linter.unusedSectionVars false

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The path `c` is a straight segment near its end `x`. -/
def IsStraight (c : ℝ → E × E) (x : E × E) : Prop := ∃ v : E × E, ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (1 - δ) 1, c t = x + (1 - t) • v

def SIG1S (Φ : Set E) (a : ι → E) (χ : ι → Bool) (m h : ℕ) : Set (E × E) :=
  {x | ∃ c : ℝ → E × E, IsPath Φ a c x ∧ IsStraight c x ∧ ∀ j, ∀ w, IsWallFlat Φ a m j w → ∀ W, IsFlatAlong Φ a m c W →
    W 0 = (w (c 0).1, 0) → ∃ y : ℝ, Filter.Tendsto
      (fun t => (if χ j then Complex.I ^ m else 1) * (cdot (c t) (W t) / (1 + m * h / 2))) (𝓝[<] 1) (𝓝 (y : ℂ))}

def GoodFormS (S : Subring ℂ) (q : ℂ → Prop) (Φ : Set E) (a : ι → E) (χ : ι → Bool) (m h : ℕ) : Prop :=
  ∃ f : E × E → ℂ, IsForm S (m * h + 2) f ∧ (∀ g ∈ reflGroup Φ, ∀ z : E × E, f (g z.1, g z.2) = f z) ∧
    ∀ z ∈ SIG1S Φ a χ m h, z ≠ 0 → q (f z)

end Defs

def PosOddForS.{u} {ι : Type*} [Fintype ι] (S : Subring ℂ) (q : ℂ → Prop) (G : ι → ι → ℝ) (m : ℕ) (χ : ι → Bool) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Φ : Set E) (a : ι → E),
    Realizes G Φ a → ∀ l : List ι, IsOrder l → GoodFormS S q Φ a χ m (orderOf (coxElt a l))

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : Set E} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {a : ι → E} {U : Submodule ℝ E} {Ψ : Set U} {γ : κ → U} {π : ι → κ}

theorem restrict_bS (h : IsRootSystem Φ) (H : RestrictHyp Φ a U Ψ γ π) (χ : κ → Bool) (m k : ℕ) {x : U × U}
    (hx : x ∈ SIG1S Ψ γ χ m k) : incl x ∈ SIG1S Φ a (fun i => χ (π i)) m k := by
  obtain ⟨c, hc, ⟨v, δ, hδ, hv⟩, hreal⟩ := hx
  have hreg : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ r ∈ Ψ, cval r (c t) ≠ 0 := hc.regular
  let L : (U × U) →L[ℝ] (E × E) := U.subtypeL.prodMap U.subtypeL
  have hL : ∀ z, L z = incl z := fun z => rfl
  refine ⟨fun t => incl (c t), ?_, ⟨incl v, δ, hδ, fun t ht => by simp only [hv t ht]; rw [← hL, map_add, map_smul, hL, hL]⟩, ?_⟩
  · refine ⟨continuous_incl.comp_continuousOn hc.cont, fun t ht => ?_, ?_, ?_, ?_, fun t ht b hb => ?_⟩
    · exact L.differentiableAt.comp t (hc.diff t ht)
    · simp [incl, hc.start_real]
    · exact (H.h4_chamber _).1 hc.start_mem
    · simp only [hc.stop]
    · obtain ⟨r, hr, hbr⟩ := exists_line H hb
      have h1 := proj_on_line (H.rootSystem.norm r hr.1) hbr
      have h2 : ⟪b, (r : E)⟫_ℝ / 2 ≠ 0 := by
        intro h0; rw [h0, zero_smul] at h1; exact H.h1_ne b hb h1
      rw [cval_incl, h1, cval_smul]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 h2) (hreg t ht r hr.1)
  · intro j w hw W hW h0
    have hflat : IsFlatAlong Ψ γ m c (fun t => projC U (W t)) := by
      refine ⟨(projC U).continuous.comp_continuousOn hW.1, fun t ht => ?_⟩
      have h1 := (projC U).hasFDerivAt.comp_hasDerivAt t (hW.2 t ht)
      have h2 : deriv (fun t => incl (c t)) t = incl (deriv c t) :=
        (L.hasFDerivAt.comp_hasDerivAt t (hc.diff t ht).hasDerivAt).deriv
      rw [h2, restrict_omega h H m (hreg t ⟨ht.1.le, ht.2⟩)] at h1
      exact h1
    have hstart : projC U (W 0) = (proj U (w ((c 0).1 : E)), 0) := by
      rw [h0]
      simp [projC_apply, incl]
    obtain ⟨y, hy⟩ := hreal (π j) _ (restrict_wall h H hw) _ hflat hstart
    refine ⟨y, hy.congr fun t => ?_⟩
    rw [cdot_incl]

theorem restrict_cS (h : IsRootSystem Φ) (H : RestrictHyp Φ a U Ψ γ π) (χ : κ → Bool) (m k : ℕ) (f : E × E → ℂ)
    (hinv : ∀ g ∈ reflGroup Φ, ∀ z : E × E, f (g z.1, g z.2) = f z) :
    (∀ g ∈ reflGroup Ψ, ∀ z : U × U, f (incl (g z.1, g z.2)) = f (incl z)) ∧
    ((∀ z ∈ SIG1S Φ a (fun i => χ (π i)) m k, z ≠ 0 → 0 < (f z).re) →
      ∀ z ∈ SIG1S Ψ γ χ m k, z ≠ 0 → 0 < (f (incl z)).re) ∧
    ((∀ z ∈ SIG1S Φ a (fun i => χ (π i)) m k, z ≠ 0 → f z ≠ 0) →
      ∀ z ∈ SIG1S Ψ γ χ m k, z ≠ 0 → f (incl z) ≠ 0) := by
  have hne : ∀ z : U × U, z ≠ 0 → (incl z : E × E) ≠ 0 := by
    intro z hz h0
    apply hz
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  refine ⟨fun g hg z => ?_, fun hf z hz h0 => hf _ (restrict_bS h H χ m k hz) (hne z h0),
    fun hf z hz h0 => hf _ (restrict_bS h H χ m k hz) (hne z h0)⟩
  obtain ⟨g', hg', hl⟩ := H.h0 g hg
  rw [← hinv g' hg' (incl z)]
  simp only [incl, hl]

theorem goodForm_restrictS (h : IsRootSystem Φ) (H : RestrictHyp Φ a U Ψ γ π) {S : Subring ℂ} {q : ℂ → Prop} {χ : κ → Bool} {m k : ℕ}
    (hf : GoodFormS S q Φ a (fun i => χ (π i)) m k) : GoodFormS S q Ψ γ χ m k := by
  obtain ⟨f, h1, h2, h3⟩ := hf
  refine ⟨_, isForm_restrict h1, (restrict_cS h H χ m k f h2).1, fun z hz h0 => h3 _ (restrict_bS h H χ m k hz) fun h4 => h0 ?_⟩
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h4)) (Subtype.ext (congrArg Prod.snd h4))

end Restrict

section Iso

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Φ : Set E} {ι : Type*} [Fintype ι] {a : ι → E} (L : E ≃ₗᵢ[ℝ] F)

theorem sig_isoS (h : IsRootSystem Φ) {χ : ι → Bool} {m k : ℕ} {z : F × F}
    (hz : z ∈ SIG1S (L '' Φ) (fun i => L (a i)) χ m k) : (L.symm z.1, L.symm z.2) ∈ SIG1S Φ a χ m k := by
  obtain ⟨c, hc, ⟨v, δ, hδ, hv⟩, hreal⟩ := hz
  let B : (F × F) →L[ℝ] (E × E) := L.symm.toContinuousLinearEquiv.toContinuousLinearMap.prodMap
    L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A : (E × E) →L[ℝ] (F × F) := L.toContinuousLinearEquiv.toContinuousLinearMap.prodMap
    L.toContinuousLinearEquiv.toContinuousLinearMap
  have hB : ∀ z, B z = (L.symm z.1, L.symm z.2) := fun z => rfl
  have hA : ∀ z, A z = (L z.1, L z.2) := fun z => rfl
  have hAB : ∀ z, A (B z) = z := fun z => by simp [hA, hB]
  have hcv : ∀ b z, cval (L b) z = cval b (B z) := fun b z => by
    rw [← cval_iso L, ← hA, hAB]
  refine ⟨fun t => B (c t), ⟨B.continuous.comp_continuousOn hc.cont, fun t ht => B.differentiableAt.comp t (hc.diff t ht), ?_, ?_,
    by simp only [hc.stop, hB], fun t ht b hb => ?_⟩, ⟨B v, δ, hδ, fun t ht => by simp only [hv t ht]; rw [map_add, map_smul, ← hB]⟩, ?_⟩
  · simp [hB, hc.start_real]
  · exact (chamber_iso L _).1 hc.start_mem
  · rw [← hcv]; exact hc.regular t ht _ ⟨b, hb, rfl⟩
  · intro j w hw W hW h0
    have hflat : IsFlatAlong (L '' Φ) (fun i => L (a i)) m c fun t => A (W t) := by
      refine ⟨A.continuous.comp_continuousOn hW.1, fun t ht => ?_⟩
      have h1 := A.hasFDerivAt.comp_hasDerivAt t (hW.2 t ht)
      have h2 : deriv (fun t => B (c t)) t = B (deriv c t) :=
        (B.hasFDerivAt.comp_hasDerivAt t (hc.diff t ht).hasDerivAt).deriv
      rw [h2] at h1
      have h3 := omega_iso (a := a) L h m (B (c t)) (B (deriv c t)) (W t)
      rw [← hA, ← hA, ← hA, ← hA, hAB, hAB] at h3
      rw [h3]
      exact h1
    have hstart : A (W 0) = (L (w (L.symm (c 0).1)), 0) := by rw [h0]; simp [hA, hB]
    obtain ⟨y, hy⟩ := hreal j _ (wall_iso L h hw) _ hflat hstart
    refine ⟨y, hy.congr fun t => ?_⟩
    have : cdot (c t) (A (W t)) = cdot (B (c t)) (W t) := by
      rw [← cdot_iso L, ← hA, ← hA, hAB]
    rw [this]

theorem goodForm_isoS (h : IsRootSystem Φ) {S : Subring ℂ} {q : ℂ → Prop} {χ : ι → Bool} {m k : ℕ}
    (hf : GoodFormS S q Φ a χ m k) : GoodFormS S q (L '' Φ) (fun i => L (a i)) χ m k := by
  obtain ⟨f, h1, h2, h3⟩ := hf
  refine ⟨_, isForm_iso L h1, fun g hg => ?_, fun z hz h0 => h3 _ (sig_isoS L h hz) fun h4 => h0 ?_⟩
  · unfold reflGroup at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hx
      intro z
      have h4 : ∀ v, L.symm (refl (L r) v) = refl r (L.symm v) := fun v => by
        rw [L.symm_apply_eq, ← refl_iso, L.apply_symm_apply]
      simp only [h4]
      exact h2 _ (Subgroup.subset_closure ⟨r, hr, rfl⟩) (L.symm z.1, L.symm z.2)
    | one => intro z; rfl
    | mul x y _ _ hx hy => intro z; exact (hx (y z.1, y z.2)).trans (hy z)
    | inv x _ hx =>
      intro z
      have := hx (x⁻¹ z.1, x⁻¹ z.2)
      simp only [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply] at this ⊢
      exact this.symm
  · have h5 : L.symm z.1 = 0 := congrArg Prod.fst h4
    have h6 : L.symm z.2 = 0 := congrArg Prod.snd h4
    exact Prod.ext (by simpa using h5) (by simpa using h6)

end Iso

section Same

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Φ Φ' : Set E} {Ψ : Set F} {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → E} {b : ι → F} {G : ι → ι → ℝ}

/-- A root system is determined by its simple roots. -/
theorem goodForm_transferS [Nonempty ι] (ha : Realizes G Φ a) (hb : Realizes G Ψ b) {S : Subring ℂ} {q : ℂ → Prop} {χ : ι → Bool}
    {m : ℕ} {l : List ι} (hf : GoodFormS S q Φ a χ m (orderOf (coxElt a l))) :
    GoodFormS S q Ψ b χ m (orderOf (coxElt b l)) := by
  obtain ⟨L, rfl, rfl⟩ := exists_iso ha hb
  rw [order_iso]
  exact goodForm_isoS L ha.root hf

end Same

theorem posOdd_of_restrictS.{u, v} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {G : ι → ι → ℝ} {G₀ : κ → κ → ℝ} {π : ι → κ} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {Φ : Set V} {a : ι → V} {U : Submodule ℝ V} {Ψ : Set U} {γ : κ → U} (hR : Realizes G Φ a)
    (H : RestrictHyp Φ a U Ψ γ π) (hγ : ∀ j l, ⟪γ j, γ l⟫_ℝ = G₀ j l) {S : Subring ℂ} {q : ℂ → Prop} {m : ℕ} {χ : κ → Bool}
    (hP : PosOddForS.{u} S q G m fun i => χ (π i)) : PosOddForS.{v} S q G₀ m χ := by
  intro F _ _ _ Ψ' b hb l hl
  obtain ⟨l', hl', he⟩ := H.h3_order l hl
  have h1 := goodForm_restrictS hR.root H (hP V Φ a hR l' hl')
  rw [← he] at h1
  exact goodForm_transferS ⟨H.rootSystem, H.h4_simple, H.h3_irred, hγ⟩ hb h1

def PosOddAllS.{u} {ι : Type*} [Fintype ι] (S : Subring ℂ) (q : ℂ → Prop) (G : ι → ι → ℝ) (m : ℕ) : Prop :=
  ∀ χ, IsCol G χ → PosOddForS.{u} S q G m χ

/-- **POSODD** for `SIG1S`. -/
def POSODDS.{u} {ι : Type*} [Fintype ι] (G : ι → ι → ℝ) (m : ℕ) : Prop := PosOddAllS.{u} ⊤ (fun w => 0 < w.re) G m

theorem reducesS.{v} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    {G : ι → ι → ℝ} {G₀ : κ → κ → ℝ} {π : ι → κ} {d : ι → ℝ} {M : κ → κ → ℝ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Φ : Set V} {a : ι → V} (hR : Realizes G Φ a) (F : IsFolding a π d M)
    (hγ : ∀ j l, ⟪foldSimple a π d j, foldSimple a π d l⟫_ℝ = G₀ j l) (m : ℕ) : POSODDS.{0} G m → POSODDS.{v} G₀ m := by
  have H := (fold_u hR.root hR.simple hR.irred F).1
  refine fun h χ hχ => posOdd_of_restrictS hR H hγ (h _ fun i j hij h0 => ?_)
  exact pull_colour hR.root hR.simple F (χ₀ := χ) (fun i j hij h0 => hχ i j hij (by rwa [← hγ])) i j hij (by rwa [hR.gram])

/-- **THEOREM RED** for `SIG1S`. -/
theorem thm_REDS.{v} (m : ℕ) (_ : Odd m) :
    (POSODDS.{0} (gramOf CoxeterMatrix.E₆) m → POSODDS.{v} (gramOf CoxeterMatrix.F₄) m) ∧
    (POSODDS.{0} gramD6 m → POSODDS.{v} (gramOf CoxeterMatrix.H₃) m) ∧
    (POSODDS.{0} (gramOf CoxeterMatrix.E₈) m → POSODDS.{v} (gramOf CoxeterMatrix.H₄) m) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨V, _, _, _, Φ, a, h⟩ := exists_E6
    exact reducesS h (folding_E6 h.gram) (fold_E6_F4 h.root h.simple h.irred h.gram).2 m
  · obtain ⟨V, _, _, _, Φ, a, h⟩ := exists_D6
    exact reducesS h (folding_D6 h.gram) (fold_D6_H3 h.root h.simple h.irred h.gram).2 m
  · obtain ⟨V, _, _, _, Φ, a, h⟩ := exists_E8
    exact reducesS h (folding_E8 h.gram) (fold_E8_H4 h.root h.simple h.irred h.gram).2 m

end REDS
