/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.LayerCounts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Weights of a component of reflections in a smaller Coxeter group

HAND PROOF. `C` is a set of reflections; its flats are the intersections of the reflecting hyperplanes of finite subsets of `C`.
1. `component_factor_transport`. Let `φ : H → W` be an injective map, and let `lift` be a map from the subspaces of the space of `H` to those of the space of `W` that keeps and reflects the order, adds the constant `d` to each dimension, and carries the intersection of the hyperplanes of `D` to that of `φ(D)`. Then the flats of `φ(D)` are the lifts of the flats of `D`. The ranks, the numbers of reflections and so the Coxeter numbers agree, and so do the dimensions of the two flats of the point `X`. A sum over the flats of `φ(D)` is the sum over the flats of `D` of the lifted terms. So the Möbius function of `φ(C)`, read through `lift`, has the two properties that define the Möbius function of `C`, and the characteristic polynomials agree. The two signed values at `-(1 + h)` are then equal.
2. `exists_component_mobius`. The flats of `C` are finite in number. Take the Möbius function of this finite ordered set and extend it by `0`. Its sum over each interval with different ends is `0`.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace HXP2C2AAux

private theorem component_factor_transport {B W K H : Type} [Fintype B] [Group W] [Fintype W]
    [Fintype K] [Group H] [Fintype H] {M : CoxeterMatrix B} {M' : CoxeterMatrix K}
    (cs : CoxeterSystem M W) (small : CoxeterSystem M' H) (φ : H → W) (hφ : Function.Injective φ)
    (lift : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (B →₀ ℝ))
    (orderLift : ∀ A B, lift A ≤ lift B ↔ A ≤ B) (d : ℕ) (size : Fintype.card B = Fintype.card K + d)
    (rankLift : ∀ A, Module.finrank ℝ (lift A) = Module.finrank ℝ A + d)
    (interLift : ∀ D : Set H, P2L1F.interH cs (φ '' D) = lift (P2L1F.interH small D))
    (X : Submodule ℝ (B →₀ ℝ)) (Z' : Submodule ℝ (K →₀ ℝ))
    (pcLift : ∀ D : Set H, P2L1F.PC cs (φ '' D) X = lift (P2L1F.PC small D Z'))
    (C : Set H) (ν : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (hm : P2L1F.IsMobiusC cs (φ '' C) ν) :
    P2L1F.IsMobiusC small C (fun A B => ν (lift A) (lift B)) ∧
      (-1 : ℚ) ^ P2L1F.dimXC cs (φ '' C) X *
        P2L1F.chiC cs (φ '' C) ν (P2L1F.PC cs (φ '' C) X) (-(1 + P2L1F.coxNumC cs (φ '' C))) =
      (-1 : ℚ) ^ P2L1F.dimXC small C Z' *
        P2L1F.chiC small C (fun A B => ν (lift A) (lift B)) (P2L1F.PC small C Z') (-(1 + P2L1F.coxNumC small C)) := by
  classical
  let imageC (D : Set H) := φ '' D
  let μ (A B : Submodule ℝ (K →₀ ℝ)) := ν (lift A) (lift B)
  have liftInj : Function.Injective lift := fun _ _ he => le_antisymm ((orderLift _ _).mp he.le) ((orderLift _ _).mp he.ge)
  have flatLift (D : Set H) (F : Submodule ℝ (B →₀ ℝ)) : P2L1F.IsCFlat cs (imageC D) F ↔
      ∃ A, P2L1F.IsCFlat small D A ∧ lift A = F := by
    constructor
    · rintro ⟨S, hs, hf⟩
      let T := Finset.univ.filter (fun a : H => φ a ∈ S)
      have him : imageC (T : Set H) = (S : Set W) := by
        ext t
        refine ⟨fun ⟨a,ha,he⟩ => he ▸ (Finset.mem_filter.mp ha).2, fun ht => ?_⟩
        obtain ⟨a,_,rfl⟩ := hs t ht
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩, rfl⟩
      have hT (a) (ha : a ∈ T) : a ∈ D := by
        obtain ⟨b,hb,he⟩ := hs _ (Finset.mem_filter.mp ha).2
        exact hφ he ▸ hb
      exact ⟨P2L1F.interH small (T : Set H), ⟨T,hT,rfl⟩,
        (interLift (T : Set H)).symm.trans ((congrArg (P2L1F.interH cs) him).trans hf.symm)⟩
    · rintro ⟨_,⟨T,hT,rfl⟩,rfl⟩
      refine ⟨T.image φ, ?_, ?_⟩
      · intro t ht
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
        exact ⟨a,hT a ha,rfl⟩
      · change lift (P2L1F.interH small (T : Set H)) = P2L1F.interH cs ((T.image φ : Finset _) : Set W)
        rw [Finset.coe_image]
        exact (interLift _).symm
  have rankComp (D : Set H) : P2L1F.rankC cs (imageC D) = P2L1F.rankC small D := by
    change Fintype.card B - Module.finrank ℝ (P2L1F.interH cs (imageC D)) =
      Fintype.card K - Module.finrank ℝ (P2L1F.interH small D)
    rw [interLift D, rankLift, size, Nat.add_sub_add_right]
  have numberComp (D : Set H) : P2L1F.coxNumC cs (imageC D) = P2L1F.coxNumC small D := by
    rw [P2L1F.coxNumC, P2L1F.coxNumC, rankComp, show (imageC D).ncard = D.ncard from Set.ncard_image_of_injective _ hφ]
  have dimComp (D : Set H) : P2L1F.dimXC cs (imageC D) X = P2L1F.dimXC small D Z' := by
    change P2L1F.rankC cs (imageC D) - (Fintype.card B - Module.finrank ℝ (P2L1F.PC cs (imageC D) X)) =
      P2L1F.rankC small D - (Fintype.card K - Module.finrank ℝ (P2L1F.PC small D Z'))
    rw [rankComp, pcLift D, rankLift, size, Nat.add_sub_add_right]
  have sumLift {R : Type} [AddCommMonoid R] (D : Set H) (P : Submodule ℝ (B →₀ ℝ) → Prop)
      (F : Submodule ℝ (B →₀ ℝ) → R) :
      (∑ᶠ (T : Submodule ℝ (B →₀ ℝ)) (_ : P2L1F.IsCFlat cs (imageC D) T ∧ P T), F T) =
      ∑ᶠ (A : Submodule ℝ (K →₀ ℝ)) (_ : P2L1F.IsCFlat small D A ∧ P (lift A)), F (lift A) := by as_aux_lemma =>
    have finite : {A | P2L1F.IsCFlat small D A ∧ P (lift A)}.Finite := by
      apply (Set.finite_range (fun t : Finset H => P2L1F.interH small (t : Set H))).subset
      rintro _ ⟨⟨t,_,rfl⟩,_⟩
      exact ⟨t,rfl⟩
    let T := finite.toFinset
    have memT (A) : P2L1F.IsCFlat small D A ∧ P (lift A) ↔ A ∈ T := finite.mem_toFinset.symm
    have memU (Z) : P2L1F.IsCFlat cs (imageC D) Z ∧ P Z ↔ Z ∈ T.image lift := by
      rw [flatLift]
      exact ⟨fun ⟨⟨A,hA,he⟩,hp⟩ => Finset.mem_image.mpr ⟨A,(memT A).mp ⟨hA,he.symm ▸ hp⟩,he⟩,
        fun h => by obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp h; exact ⟨⟨A,((memT A).mpr hA).1,rfl⟩,((memT A).mpr hA).2⟩⟩
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {A} _ => memU A),
      finsum_cond_eq_sum_of_cond_iff _ (fun {A} _ => memT A), Finset.sum_image liftInj.injOn]
  have chiLift (D : Set H) (A : Submodule ℝ (K →₀ ℝ)) (t : ℚ) :
      P2L1F.chiC cs (imageC D) ν (lift A) t = P2L1F.chiC small D μ A t := by
    unfold P2L1F.chiC
    rw [sumLift D (fun T => T ≤ lift A)]
    have shift (T : Submodule ℝ (K →₀ ℝ)) :
        Module.finrank ℝ (lift T) - (Fintype.card B - P2L1F.rankC cs (imageC D)) =
          Module.finrank ℝ T - (Fintype.card K - P2L1F.rankC small D) := by
      rw [rankLift, rankComp, size]
      have bound : P2L1F.rankC small D ≤ Fintype.card K := Nat.sub_le _ _
      omega
    simp only [μ, orderLift, shift]
  constructor
  · have isF (A) (hA : P2L1F.IsCFlat small C A) := (flatLift C (lift A)).mpr ⟨A,hA,rfl⟩
    refine ⟨fun A hA => hm.1 _ (isF A hA), ?_⟩
    intro A B ha hb hle hne
    have he := hm.2 _ _ (isF A ha) (isF B hb) ((orderLift _ _).mpr hle) (liftInj.ne hne)
    rw [sumLift C (fun T => lift B ≤ T ∧ T ≤ lift A)] at he
    simpa only [orderLift] using he
  · change (-1 : ℚ) ^ P2L1F.dimXC cs (imageC C) X * _ = _
    rw [dimComp, pcLift, numberComp, chiLift]

set_option quotPrecheck false in
local notation "rootCountAt(" cs "," χ "," X ")" =>
  ({r | r ∈ F16.gammaC χ ∧ P2L2.SameType cs X
    ((Submodule.span ℝ (r : Set _)).comap (HXPRINTBR.sg cs (PRINTBR.coxC χ) - LinearMap.id))}.ncard : ℚ)

set_option quotPrecheck false in
local notation "weightAt(" cs "," ν "," X ")" =>
  (∏ᶠ (D : Set _) (_ : P2L1F.IsComp cs ⊥ D), (-1 : ℚ) ^ P2L1F.dimXC cs D X *
    P2L1F.chiC cs D (ν D) (P2L1F.PC cs D X) (-(1 + P2L1F.coxNumC cs D)))

set_option quotPrecheck false in
local notation "wordEvalAt(" cs "," χ "," μ "," X ")" =>
  ((P2L3.Fall cs χ X 1 : ℚ) * (P2T1.cardN cs X : ℚ) =
    ((-1 : ℚ) ^ Module.finrank ℝ X * (P2T1.chiX cs μ X (-(P2L2.hC χ : ℤ) - 1) : ℚ)) * (P2T1.cardWX cs X : ℚ))

set_option quotPrecheck false in
local notation "endCountAt(" cs "," χ "," X ")" =>
  (∑ j : Fin (P2L2.word χ 1).length,
    if ((P2L2.word χ 1).get j).1 = 0 ∨ ((P2L2.word χ 1).get j).1 = P2L2.hC χ + 1 then
      ({f : Finset (Fin (P2L2.word χ 1).length) | (P2L2.IsFace χ 1 f ∧ P2L2.SameType cs X
        (PRINTBR.fixSp cs ((P2L2.prodL χ 1 f)⁻¹ * PRINTBR.coxC χ))) ∧ j ∈ f} : Set _).ncard else 0)

set_option quotPrecheck false in
local notation "linesWeightAt(" cs "," ν "," X ")" =>
  (∑ᶠ (L : Submodule ℝ _) (_ : P2T1.IsFlat cs L ∧ Module.finrank ℝ L = 1 ∧ L ≤ X),
    ∏ᶠ (C : Set _) (_ : P2L1F.IsComp cs L C), (-1 : ℚ) ^ P2L1F.dimXC cs C X *
      P2L1F.chiC cs C (ν C) (P2L1F.PC cs C X) (-(1 + P2L1F.coxNumC cs C)))

private theorem exists_component_mobius {B W : Type} [Group W] [Fintype W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (C : Set W) : ∃ η, P2L1F.IsMobiusC cs C η := by
  classical
  let S : Set (Submodule ℝ (B →₀ ℝ)) := {A | P2L1F.IsCFlat cs C A}
  have finite : S.Finite := by
    apply (Set.finite_range (fun A : Finset W => P2L1F.interH cs (A : Set W))).subset
    rintro _ ⟨A,_,rfl⟩
    exact ⟨A,rfl⟩
  let _ : Fintype S := finite.fintype
  let _ : LocallyFiniteOrder S := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  let η (A B : Submodule ℝ (B →₀ ℝ)) := if hA : A ∈ S then if hB : B ∈ S then
    IncidenceAlgebra.mu ℤ (⟨B,hB⟩ : S) (⟨A,hA⟩ : S) else 0 else 0
  have value (a b : S) : η a.1 b.1 = IncidenceAlgebra.mu ℤ b a := by simp [η,a.property,b.property]
  refine ⟨η, fun A hA => (value ⟨A,hA⟩ ⟨A,hA⟩).trans (IncidenceAlgebra.mu_self _), ?_⟩
  intro P Q hP hQ _ hne
  let a : S := ⟨P,hP⟩
  let b : S := ⟨Q,hQ⟩
  let I := Finset.Icc b a
  have mem (Z : Submodule ℝ (B →₀ ℝ)) :
      P2L1F.IsCFlat cs C Z ∧ Q ≤ Z ∧ Z ≤ P ↔ Z ∈ I.image Subtype.val := by
    constructor
    · rintro ⟨hZ,h1,h2⟩
      exact Finset.mem_image.mpr ⟨⟨Z,hZ⟩,Finset.mem_Icc.mpr ⟨h1,h2⟩,rfl⟩
    · intro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      have hz' : b ≤ z ∧ z ≤ a := Finset.mem_Icc.mp (show z ∈ Finset.Icc b a from hz)
      exact ⟨z.property,hz'⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => mem Z), Finset.sum_image Subtype.val_injective.injOn]
  change (∑ z ∈ Finset.Icc b a, η a.1 z.1) = 0
  simp only [value,IncidenceAlgebra.sum_Icc_mu_left, ite_eq_right (show b ≠ a from fun he => hne (congrArg Subtype.val he))]

end HXP2C2AAux
