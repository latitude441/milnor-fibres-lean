/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OrientBelongs

@[expose] public section

/-!
# The twist in a 3-spherical object is an equivalence, and the group of the twists

HAND PROOF. `S` is 3-spherical (`Hom(S, S[m])` has dimension one for `m = 0, 3` and is `0` for the other `m`), the pairing `Hom(S, E) × Hom(E, S[3]) → Hom(S, S[3])` is perfect, and `Φ` is a triangulated linear functor with triangles `X_E → E → ΦE → X_E[1]`, where `X_E = ⊕ Hom(S[n], E) ⊗ S[n]` is a finite sum. `hd S E n` is the dimension of `Hom(S[n], E)`.
(1) `hd_eq`: each map `S[m] → E` factors through `X_E → E`. So the long exact sequence splits into short ones, and with the dimensions of `Hom(S[m], X_E)` (`hdX`) one gets `hd S (ΦE) m = hd S E (m + 2)`. `at_self`: for `E = S` the sum is `S ⊕ S[-3]`, the first summand cancels against `S`, and `ΦS = S[-2]`.
(2) `step2`: `Φg ≠ 0` for `0 ≠ g : S → S[3]`. In the triangle `S → S[3] → K → S[1]` of `g`, `Hom(S, K) = 0`, because `Hom(S, S[1]) = 0` and `Hom(S, S[3])` is spanned by `g`. By (1), `Hom(S[-2], ΦK) = 0` and `Hom(S[-2], ΦS[3])` has dimension one. If `Φg = 0`, a nonzero map `S[-2] → Φ(S[3])` would factor through `Φg`.
(3) `step3`: `Φ` is bijective on `Hom(E, S[3])`. If `f ≠ 0` and `Φf = 0`, the pairing gives `g` with `g f ≠ 0` and `Φ(g f) = 0`, against (2). So `Φ` is injective, and by the pairing and (1) both sides have the same dimension. By shifts and finite sums it is bijective on `Hom(E, S[n])` and `Hom(E, X_G)` (`step3'`, `step3X`).
(4) `step4`: if `hd S E n ≠ 0` implies `hd S G (n + 2) = hd S G (n + 3) = 0`, then all maps `E → X_G`, `E → X_G[1]`, `X_E → ΦG`, `X_E[1] → ΦG` are `0`, and the two triangles give the bijection `Hom(E, G) = Hom(ΦE, ΦG)`.
(5) `step5`: `Φ` is fully faithful. By (1), `Φ^k G` is far from the shifts `E[j]`, `j ≥ 0`, for large `k`, so (4) applies to it. Then go down from `Φ^(k+1) G` to `Φ^k G` with the triangle of `Φ^k G`, (3) and the five lemma (`bj_tri`), until `k = 0`.
(6) `k7`: the image of a full and faithful triangulated functor is closed under extensions. It contains `S[n] = Φ(S[n+2])`, so each `X_E`, and `ΦE`; so by the triangle it contains `E`. So `Φ` is an equivalence.
(7) `twTri_iso`, `cone_iso`: an isomorphic object `S'` has the same twists, and two choices of bases give isomorphic evaluation maps, so isomorphic cones; so `ΦE` does not depend on the choices, up to isomorphism.
(8) `pull`, `Aut3.perm`: an equivalence `Φ` with quasi-inverse `Ψ` carries a stability condition `(Z, P)` to `(Z ∘ Ψ, Ψ⁻¹P)`, and to no other; so it gives exactly one permutation of the stability conditions. `mem_br`, `of_mem_br`: the permutations of the products of twists and quasi-inverses are the elements of the group that the permutations of the twists generate, by induction
on the product. `unitProof_K8` collects (7) and (8). `dq_shift_linear`: the shifts of the derived category of the Ginzburg algebra of a finite quiver are linear, so (6) applies to it.

FIDELITY. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

namespace KTWIST

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab

universe v u

section Defs

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

/-- `S` is 3-spherical: `Hom(S, S[m])` has dimension 1 for `m = 0` and `m = 3`, and dimension 0 for all other `m`. -/
def Sph3 (S : C) : Prop := ∀ m : ℤ, Module.finrank ℂ (S ⟶ S⟦m⟧) = if m = 0 ∨ m = 3 then 1 else 0

/-- For each `E` the composition `Hom(S, E) × Hom(E, S[3]) → Hom(S, S[3])` is non-degenerate on both sides. -/
def Perf (S : C) : Prop := ∀ E : C, (∀ f : S ⟶ E, f ≠ 0 → ∃ g : E ⟶ S⟦(3 : ℤ)⟧, f ≫ g ≠ 0) ∧ ∀ g : E ⟶ S⟦(3 : ℤ)⟧, g ≠ 0 → ∃ f : S ⟶ E, f ≫ g ≠ 0

/-- The last clause of `IsTwist S Φ`, word for word: a natural map from the identity to `Φ` that completes each evaluation map `⊕ Hom(S[n], E) ⊗ S[n] → E` to a distinguished triangle. -/
def TwTri (S : C) (Φ : C ⥤ C) : Prop := ∃ η : 𝟭 C ⟶ Φ, ∀ E : C,
    ∃ (d : ℤ → ℕ) (b : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ (S⟦n⟧ ⟶ E)) (X : C) (ι : ∀ p : Σ n : ℤ, Fin (d n), S⟦p.1⟧ ⟶ X) (ev : X ⟶ E) (δ : Φ.obj E ⟶ X⟦(1 : ℤ)⟧),
      {n | d n ≠ 0}.Finite ∧ Nonempty (IsColimit (Cofan.mk X ι)) ∧ (∀ p, ι p ≫ ev = b p.1 p.2) ∧ Triangle.mk ev (η.app E) δ ∈ distTriang C

/-- The class of the functors that are made from the spherical twists in the objects with the property `s` by composition and quasi-inverse. -/
inductive TwGen (s : C → Prop) : (C ⥤ C) → Prop
  | id : TwGen s (𝟭 C)
  | twist {S : C} {Φ : C ⥤ C} : s S → IsTwist S Φ → TwGen s Φ
  | comp {Φ Ψ : C ⥤ C} : TwGen s Φ → TwGen s Ψ → TwGen s (Φ ⋙ Ψ)
  | inv {Φ Ψ : C ⥤ C} : TwGen s Φ → Nonempty (Φ ⋙ Ψ ≅ 𝟭 C) → Nonempty (Ψ ⋙ Φ ≅ 𝟭 C) → TwGen s Ψ

end Defs

/-- **K8 (b), (c), (d)**, for each functor with `IsTwist`. -/
def UNIT_K8 : Prop :=
  ∀ (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C],
    (∀ (S S' : C) (Φ Φ' : C ⥤ C), Nonempty (S ≅ S') → IsTwist S Φ → IsTwist S' Φ' → ∀ E, Nonempty (Φ.obj E ≅ Φ'.obj E)) ∧
    (∀ (S S' : C) (Φ : C ⥤ C), Nonempty (S ≅ S') → IsTwist S Φ → IsTwist S' Φ) ∧
    (∀ (S : C) (Φ : C ⥤ C), IsTwist S Φ → ∃! π : Equiv.Perm (Cond C), ∀ Φ', IsTwist S Φ' → ∀ σ, Carries Φ' σ (π σ)) ∧
    (∀ (S : C) (Φ : C ⥤ C), IsTwist S Φ → ∃! π : Equiv.Perm (Cond C), ∀ σ, Carries Φ σ (π σ)) ∧
    ∀ s : C → Prop,
      (∀ (S : C) (Φ : C ⥤ C) (π : Equiv.Perm (Cond C)), s S → IsTwist S Φ → (∀ σ, Carries Φ σ (π σ)) → π ∈ Br s) ∧
      (∀ π ∈ Br s, ∃ Θ, TwGen s Θ ∧ ∀ σ, Carries Θ σ (π σ)) ∧
      (∀ Θ, TwGen s Θ → ∃! π : Equiv.Perm (Cond C), ∀ σ, Carries Θ σ (π σ)) ∧
      (∀ (Θ : C ⥤ C) (π : Equiv.Perm (Cond C)), TwGen s Θ → (∀ σ, Carries Θ σ (π σ)) → π ∈ Br s) ∧
      ∀ Θ, TwGen s Θ → Θ.IsEquivalence ∧ (∃ _ : Θ.Additive, Θ.Linear ℂ) ∧ ∃ _ : Θ.CommShift ℤ, Θ.IsTriangulated

section Bij

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `Φ` is bijective on the maps from `E` to `F`. -/
def Bj (Φ : C ⥤ C) (E F : C) : Prop := Function.Bijective (fun f : E ⟶ F => Φ.map f)

variable {Φ : C ⥤ C}

theorem bj_mk [Φ.Additive] {E F : C} (h1 : ∀ f : E ⟶ F, Φ.map f = 0 → f = 0) (h2 : ∀ g : Φ.obj E ⟶ Φ.obj F, ∃ f, Φ.map f = g) : Bj Φ E F :=
  ⟨fun a b hab => sub_eq_zero.1 (h1 _ (by rw [Φ.map_sub]; exact sub_eq_zero.2 hab)), h2⟩

theorem bj_inj [Φ.Additive] {E F : C} (h : Bj Φ E F) (f : E ⟶ F) (hf : Φ.map f = 0) : f = 0 := h.1 (by simpa using hf)

theorem bj_iso {E E' F F' : C} (a : E ≅ E') (b : F ≅ F') (h : Bj Φ E F) : Bj Φ E' F' := by
  constructor
  · intro f g hfg
    have : a.hom ≫ f ≫ b.inv = a.hom ≫ g ≫ b.inv := h.1 (by simp only [Functor.map_comp]; rw [show Φ.map f = Φ.map g from hfg])
    simpa using this
  · intro g
    obtain ⟨f, hf⟩ := h.2 (Φ.map a.hom ≫ g ≫ Φ.map b.inv)
    refine ⟨a.inv ≫ f ≫ b.hom, ?_⟩
    simp only [Functor.map_comp]
    rw [show Φ.map f = _ from hf]
    simp only [Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc]
    simp

theorem bj_shift [Φ.CommShift ℤ] {E F : C} (n : ℤ) (h : Bj Φ (E⟦n⟧) (F⟦n⟧)) : Bj Φ E F := by
  have key : ∀ f : E ⟶ F, Φ.map (f⟦n⟧') = (Φ.commShiftIso n).hom.app E ≫ (Φ.map f)⟦n⟧' ≫ (Φ.commShiftIso n).inv.app F := fun f => by
    rw [← Functor.commShiftIso_hom_naturality_assoc]; simp
  constructor
  · intro f g hfg
    apply (shiftFunctor C n).map_injective
    apply h.1
    change Φ.map (f⟦n⟧') = Φ.map (g⟦n⟧')
    rw [key, key, show Φ.map f = Φ.map g from hfg]
  · intro g
    obtain ⟨f, hf⟩ := h.2 ((Φ.commShiftIso n).hom.app E ≫ g⟦n⟧' ≫ (Φ.commShiftIso n).inv.app F)
    obtain ⟨f, rfl⟩ := (shiftFunctor C n).map_surjective f
    refine ⟨f, (shiftFunctor C n).map_injective ?_⟩
    have h2 : Φ.map (f⟦n⟧') = _ := hf
    rw [key] at h2
    rw [cancel_epi, cancel_mono] at h2
    exact h2

/-- the five lemma for the maps out of a fixed object into a distinguished triangle -/
theorem bj_tri [Φ.CommShift ℤ] [Φ.IsTriangulated] {E : C} (T : Triangle C) (hT : T ∈ distTriang C) (h1 : Bj Φ E T.obj₁) (h1' : Bj Φ E (T.obj₁⟦(1 : ℤ)⟧)) (h3 : Bj Φ E T.obj₃)
    (h3' : Bj Φ E (T.obj₃⟦(-1 : ℤ)⟧)) : Bj Φ E T.obj₂ := by
  obtain ⟨u, hu0, hu⟩ : ∃ u : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁, u ≫ T.mor₁ = 0 ∧ ∀ x : Φ.obj E ⟶ Φ.obj T.obj₁, x ≫ Φ.map T.mor₁ = 0 → ∃ b : Φ.obj E ⟶ Φ.obj (T.obj₃⟦(-1 : ℤ)⟧), x = b ≫ Φ.map u :=
    ⟨T.invRotate.mor₁, comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang _ hT), fun x hx => Triangle.coyoneda_exact₂ _ (Φ.map_distinguished _ (inv_rot_of_distTriang _ hT)) x hx⟩
  have hM := Φ.map_distinguished _ hT
  refine bj_mk (fun f hf => ?_) (fun y => ?_)
  · have e1 : f ≫ T.mor₂ = 0 := bj_inj h3 _ (by rw [Φ.map_comp, hf, zero_comp])
    obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ T hT f e1
    have e2 : Φ.map a ≫ Φ.map T.mor₁ = 0 := by rw [← Φ.map_comp, ← ha, hf]
    obtain ⟨b, hb⟩ := hu _ e2
    obtain ⟨c, hc⟩ := h3'.2 b
    have e3 : a = c ≫ u := h1.1 (by
      change Φ.map a = Φ.map (c ≫ u)
      rw [Φ.map_comp, show Φ.map c = b from hc, hb])
    rw [ha, e3, Category.assoc, hu0, comp_zero]
  · obtain ⟨c, hc⟩ := h3.2 (y ≫ Φ.map T.mor₂)
    have hc : Φ.map c = y ≫ Φ.map T.mor₂ := hc
    have e1 : c ≫ T.mor₃ = 0 := bj_inj h1' _ (by
      rw [Φ.map_comp, hc, Category.assoc, ← Φ.map_comp, comp_distTriang_mor_zero₂₃ _ hT, Φ.map_zero, comp_zero])
    obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₃ T hT c e1
    have e2 : (y - Φ.map b) ≫ Φ.map T.mor₂ = 0 := by rw [Preadditive.sub_comp, ← hc, hb, Φ.map_comp, sub_self]
    obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ hM (y - Φ.map b) e2
    obtain ⟨a', ha'⟩ := h1.2 a
    refine ⟨a' ≫ T.mor₁ + b, ?_⟩
    rw [Φ.map_add, Φ.map_comp, show Φ.map a' = a from ha']
    have ha : y - Φ.map b = a ≫ Φ.map T.mor₁ := ha
    rw [← ha, sub_add_cancel]

end Bij

section Split

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- the projections of a finite direct sum -/
theorem exists_proj {J : Type} [Fintype J] [DecidableEq J] {Y : J → C} {X : C} {ι : ∀ p, Y p ⟶ X} (hc : IsColimit (Cofan.mk X ι)) :
    ∃ π : ∀ p, X ⟶ Y p, (∀ p, ι p ≫ π p = 𝟙 _) ∧ (∀ p q, p ≠ q → ι p ≫ π q = 0) ∧ ∑ p, π p ≫ ι p = 𝟙 X := by
  let π : ∀ p, X ⟶ Y p := fun p => Cofan.IsColimit.desc hc fun q => if h : q = p then eqToHom (by rw [h]) else 0
  have h0 : ∀ p q, ι p ≫ π q = if h : p = q then eqToHom (by rw [h]) else 0 := fun p q => Cofan.IsColimit.fac hc _ p
  have h1 : ∀ p, ι p ≫ π p = 𝟙 _ := fun p => by rw [h0, dite_eq_left rfl]; rfl
  have h2 : ∀ p q, p ≠ q → ι p ≫ π q = 0 := fun p q h => by rw [h0, dite_eq_right h]
  refine ⟨π, h1, h2, Cofan.IsColimit.hom_ext hc _ _ fun p => ?_⟩
  change ι p ≫ _ = ι p ≫ _
  rw [Preadditive.comp_sum, Finset.sum_eq_single p, ← Category.assoc, h1, Category.id_comp, Category.comp_id]
  · intro q _ hq; rw [← Category.assoc, h2 _ _ hq.symm, zero_comp]
  · simp

theorem idx_finite {d : ℤ → ℕ} (h : {n | d n ≠ 0}.Finite) : Finite (Σ n : ℤ, Fin (d n)) := by
  have : Finite {n // d n ≠ 0} := h
  refine Finite.of_injective (β := Σ n : {n // d n ≠ 0}, Fin (d n)) (fun p => ⟨⟨p.1, fun h => by have := p.2.2; omega⟩, p.2⟩) ?_
  rintro ⟨n, i⟩ ⟨m, j⟩ h
  simp only [Sigma.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simpa using h

theorem bj_sum {Φ : C ⥤ C} [Φ.Additive] {E X : C} {J : Type} [Fintype J] {Y : J → C} {ι : ∀ p, Y p ⟶ X} {π : ∀ p, X ⟶ Y p} (h : ∑ p, π p ≫ ι p = 𝟙 X)
    (hb : ∀ p, Function.Bijective fun f : E ⟶ Y p => Φ.map f) : Function.Bijective fun f : E ⟶ X => Φ.map f := by
  have hs : ∀ {A : C} (f : A ⟶ X), f = ∑ p, (f ≫ π p) ≫ ι p := fun f => by
    conv_lhs => rw [← Category.comp_id f, ← h, Preadditive.comp_sum]
    simp
  constructor
  · intro f g hfg
    have hfg : Φ.map f = Φ.map g := hfg
    rw [hs f, hs g]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show f ≫ π p = g ≫ π p from (hb p).1 (by simp only [Φ.map_comp, hfg])]
  · intro y
    choose a ha using fun p => (hb p).2 (y ≫ Φ.map (π p))
    refine ⟨∑ p, a p ≫ ι p, ?_⟩
    change Φ.map _ = y
    rw [Φ.map_sum]
    calc ∑ p, Φ.map (a p ≫ ι p) = ∑ p, y ≫ Φ.map (π p ≫ ι p) := Finset.sum_congr rfl fun p _ => by
          rw [Φ.map_comp, show Φ.map (a p) = _ from ha p, Φ.map_comp, Category.assoc]
      _ = y := by rw [← Preadditive.comp_sum, ← Φ.map_sum, h, Φ.map_id, Category.comp_id]

end Split

section Dim

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

/-- the dimension of `Hom(S[n], E)` -/
noncomputable def hd (S E : C) (n : ℤ) : ℕ := Module.finrank ℂ (S⟦n⟧ ⟶ E)

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

/-- the shift on a space of maps -/
noncomputable def shE (A B : C) (n : ℤ) : (A ⟶ B) ≃ₗ[ℂ] (A⟦n⟧ ⟶ B⟦n⟧) :=
  LinearEquiv.ofBijective { toFun := fun f => f⟦n⟧', map_add' := fun _ _ => Functor.map_add _, map_smul' := fun c f => Functor.map_smul _ c f }
    ⟨(shiftFunctor C n).map_injective, (shiftFunctor C n).map_surjective⟩

/-- `Hom(A[a], B) = Hom(A[a+n], B[n])` -/
noncomputable def shE' (A B : C) (a n b : ℤ) (h : a + n = b) : (A⟦a⟧ ⟶ B) ≃ₗ[ℂ] (A⟦b⟧ ⟶ B⟦n⟧) :=
  (shE _ _ n).trans (Linear.homCongr ℂ ((shiftFunctorAdd' C a n b h).app A).symm (Iso.refl _))

theorem shE'_comp {A B B' : C} (a n b : ℤ) (h : a + n = b) (f : A⟦a⟧ ⟶ B) (g : B ⟶ B') : shE' A B a n b h f ≫ g⟦n⟧' = shE' A B' a n b h (f ≫ g) := by
  have e : ∀ {B : C} (f : A⟦a⟧ ⟶ B), shE' A B a n b h f = ((shiftFunctorAdd' C a n b h).app A).hom ≫ f⟦n⟧' := fun f => by
    change (Linear.homCongr ℂ _ _) (f⟦n⟧') = _
    simp [Linear.homCongr]
  rw [e, e, Functor.map_comp, Category.assoc]

/-- `Hom(A, B[b]) = Hom(A[n], B[b+n])` -/
noncomputable def shE'' (A B : C) (b n c : ℤ) (h : b + n = c) : (A ⟶ B⟦b⟧) ≃ₗ[ℂ] (A⟦n⟧ ⟶ B⟦c⟧) :=
  (shE _ _ n).trans (Linear.homCongr ℂ (Iso.refl _) ((shiftFunctorAdd' C b n c h).app B).symm)

theorem hd_shift (S E : C) (k n : ℤ) : hd S (E⟦k⟧) n = hd S E (n - k) := (LinearEquiv.finrank_eq (shE' S E (n - k) k n (by omega))).symm

omit [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem hd_iso (S : C) {E F : C} (e : E ≅ F) (n : ℤ) : hd S E n = hd S F n := LinearEquiv.finrank_eq (Linear.homCongr ℂ (Iso.refl _) e)

theorem hd_self {S : C} (hS : Sph3 S) (n m : ℤ) : hd S (S⟦n⟧) m = if n = m ∨ n = m + 3 then 1 else 0 := by
  have := LinearEquiv.finrank_eq (shE'' S S (n - m) m n (by omega))
  rw [hd, ← this, hS (n - m)]
  exact if_congr (by omega) rfl rfl

theorem hd_self0 {S : C} (hS : Sph3 S) (m : ℤ) : hd S S m = if m = 0 ∨ m = -3 then 1 else 0 := by
  have := hd_iso S (E := S⟦(0 : ℤ)⟧) (F := S) ((shiftFunctorZero C ℤ).app S) m
  rw [← this, hd_self hS]
  exact if_congr (by omega) rfl rfl

/-- a perfect pairing gives equal dimensions -/
theorem perf_dim {S E : C} (h1 : Module.finrank ℂ (S ⟶ S⟦(3 : ℤ)⟧) = 1) (hP : Perf S) [Module.Finite ℂ (S ⟶ E)] :
    Module.Finite ℂ (E ⟶ S⟦(3 : ℤ)⟧) ∧ Module.finrank ℂ (E ⟶ S⟦(3 : ℤ)⟧) = Module.finrank ℂ (S ⟶ E) := by
  have : Module.Finite ℂ (S ⟶ S⟦(3 : ℤ)⟧) := Module.finite_of_finrank_eq_succ h1
  let φ : (S ⟶ S⟦(3 : ℤ)⟧) ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (by rw [h1, Module.finrank_self])
  let L : (S ⟶ E) →ₗ[ℂ] Module.Dual ℂ (E ⟶ S⟦(3 : ℤ)⟧) := (Linear.comp S E (S⟦(3 : ℤ)⟧)).compr₂ φ.toLinearMap
  have hL : ∀ f g, L f g = φ (f ≫ g) := fun f g => rfl
  have i1 : Function.Injective L := (injective_iff_map_eq_zero L).2 fun f hf => by
    by_contra h
    obtain ⟨g, hg⟩ := (hP E).1 f h
    exact hg (φ.injective (by rw [← hL, hf, map_zero]; rfl))
  have i2 : Function.Injective L.flip := (injective_iff_map_eq_zero L.flip).2 fun g hg => by
    by_contra h
    obtain ⟨f, hf⟩ := (hP E).2 g h
    exact hf (φ.injective (by rw [← hL, ← L.flip_apply, hg, map_zero]; rfl))
  have f1 : Module.Finite ℂ (E ⟶ S⟦(3 : ℤ)⟧) := Module.Finite.of_injective L.flip i2
  refine ⟨f1, le_antisymm ?_ ?_⟩
  · simpa using LinearMap.finrank_le_finrank_of_injective i2
  · simpa using LinearMap.finrank_le_finrank_of_injective i1

/-- the finite-dimensional condition on the spaces `Hom(S[n], E)` -/
theorem zero_of_hd {S E : C} {n : ℤ} [Module.Finite ℂ (S⟦n⟧ ⟶ E)] (h : hd S E n = 0) (f : S⟦n⟧ ⟶ E) : f = 0 := by
  have : Subsingleton (S⟦n⟧ ⟶ E) := Module.finrank_zero_iff.1 h
  exact Subsingleton.elim _ _

theorem cohd {S E : C} (hS : Sph3 S) (hP : Perf S) (n : ℤ) [Module.Finite ℂ (S⟦n - 3⟧ ⟶ E)] : Module.Finite ℂ (E ⟶ S⟦n⟧) ∧ Module.finrank ℂ (E ⟶ S⟦n⟧) = hd S E (n - 3) := by
  let e1 := shE' S E (n - 3) (3 - n) 0 (by omega)
  let e1' := e1.trans (Linear.homCongr ℂ ((shiftFunctorZero C ℤ).app S) (Iso.refl _))
  have : Module.Finite ℂ (S ⟶ E⟦3 - n⟧) := Module.Finite.equiv e1'
  obtain ⟨h1, h2⟩ := perf_dim (E := E⟦3 - n⟧) (by simpa using hS 3) hP
  let e2 := shE'' E S n (3 - n) 3 (by omega)
  exact ⟨Module.Finite.equiv e2.symm, by rw [e2.finrank_eq, h2]; exact e1'.finrank_eq.symm⟩

end Dim

section Data

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

/-- The data of the last clause of `IsTwist` at one object, with the projections of the direct sum. -/
structure Dt (S E F : C) (η : E ⟶ F) where
  J : Type
  ft : Fintype J
  dec : DecidableEq J
  r : J → ℤ
  X : C
  ι : ∀ p, S⟦r p⟧ ⟶ X
  π : ∀ p, X ⟶ S⟦r p⟧
  ev : X ⟶ E
  δ : F ⟶ X⟦(1 : ℤ)⟧
  colim : IsColimit (Cofan.mk X ι)
  h1 : ∀ p, ι p ≫ π p = 𝟙 _
  h2 : ∀ p q, p ≠ q → ι p ≫ π q = 0
  hs : ∑ p, π p ≫ ι p = 𝟙 X
  tri : Triangle.mk ev η δ ∈ distTriang C
  onto : ∀ (n : ℤ) (f : S⟦n⟧ ⟶ E), ∃ g, g ≫ ev = f
  cnt : ∀ a : ℤ, (Finset.univ.filter fun p => r p = a).card = hd S E a
  ne : ∀ p, ι p ≫ ev ≠ 0
  fin : ∀ n : ℤ, Module.Finite ℂ (S⟦n⟧ ⟶ E)

attribute [instance] Dt.ft Dt.dec

theorem exists_dt {S E F : C} {η : E ⟶ F}
    (h : ∃ (d : ℤ → ℕ) (b : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ (S⟦n⟧ ⟶ E)) (X : C) (ι : ∀ p : Σ n : ℤ, Fin (d n), S⟦p.1⟧ ⟶ X) (ev : X ⟶ E) (δ : F ⟶ X⟦(1 : ℤ)⟧),
      {n | d n ≠ 0}.Finite ∧ Nonempty (IsColimit (Cofan.mk X ι)) ∧ (∀ p, ι p ≫ ev = b p.1 p.2) ∧ Triangle.mk ev η δ ∈ distTriang C) : Nonempty (Dt S E F η) := by
  classical
  obtain ⟨d, b, X, ι, ev, δ, hfin, ⟨hc⟩, hb, hT⟩ := h
  have := idx_finite hfin
  let ft : Fintype (Σ n : ℤ, Fin (d n)) := Fintype.ofFinite _
  obtain ⟨π, h1, h2, h3⟩ := exists_proj hc
  refine ⟨⟨_, ft, inferInstance, fun p => p.1, X, ι, π, ev, δ, hc, h1, h2, h3, hT, fun n f => ?_, fun a => ?_, fun p => ?_, fun n => Module.Finite.of_basis (b n)⟩⟩
  · refine ⟨∑ i, (b n).repr f i • ι ⟨n, i⟩, ?_⟩
    rw [Preadditive.sum_comp]
    conv_rhs => rw [← (b n).sum_repr f]
    exact Finset.sum_congr rfl fun i _ => by rw [Linear.smul_comp, hb]
  · rw [hd, Module.finrank_eq_card_basis (b a), Fintype.card_fin]
    conv_rhs => rw [← Fintype.card_fin (d a), ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun i _ => ⟨a, i⟩) (fun i _ => by simp) (fun i _ j _ h => by simpa using h) ?_
    rintro ⟨n, i⟩ h
    obtain rfl : n = a := by simpa using h
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · rw [hb]; exact (b p.1).ne_zero p.2

variable {S E F : C} {η : E ⟶ F}

/-- maps into the direct sum -/
noncomputable def Dt.eqv (D : Dt S E F η) (A : C) : (A ⟶ D.X) ≃ₗ[ℂ] ∀ p, (A ⟶ S⟦D.r p⟧) where
  toFun f p := f ≫ D.π p
  map_add' f g := by ext p; simp
  map_smul' c f := by ext p; simp
  invFun g := ∑ p, g p ≫ D.ι p
  left_inv f := by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, D.hs, Category.comp_id]
  right_inv g := by
    funext p
    change (∑ q, g q ≫ D.ι q) ≫ D.π p = g p
    rw [Preadditive.sum_comp, Finset.sum_eq_single p]
    · rw [Category.assoc, D.h1, Category.comp_id]
    · intro q _ hq; rw [Category.assoc, D.h2 _ _ hq, comp_zero]
    · simp

variable [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

theorem Dt.hdX (D : Dt S E F η) (hS : Sph3 S) (hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E)) (m : ℤ) : hd S D.X m = hd S E m + hd S E (m + 3) := by
  rw [hd, (D.eqv _).finrank_eq, Module.finrank_pi_fintype, ← D.cnt, ← D.cnt, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have := hd_self hS (D.r p) m
  rw [hd] at this
  rw [this]
  split_ifs <;> omega

/-- STEP 1: `Hom(S[m], ΦE) = Hom(S[m+2], E)`. -/
theorem Dt.hd_eq (D : Dt S E F η) (hS : Sph3 S) (hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E)) (m : ℤ) : hd S F m = hd S E (m + 2) := by
  have honto : ∀ f : S⟦m⟧ ⟶ E⟦(1 : ℤ)⟧, ∃ g : S⟦m⟧ ⟶ D.X⟦(1 : ℤ)⟧, g ≫ D.ev⟦(1 : ℤ)⟧' = f := fun f => by
    obtain ⟨f', rfl⟩ := (shE' S E (m - 1) 1 m (by omega)).surjective f
    obtain ⟨g, rfl⟩ := D.onto _ f'
    exact ⟨shE' S D.X (m - 1) 1 m (by omega) g, shE'_comp _ _ _ _ _ _⟩
  let a : (S⟦m⟧ ⟶ F) →ₗ[ℂ] (S⟦m⟧ ⟶ D.X⟦(1 : ℤ)⟧) := Linear.rightComp ℂ _ D.δ
  let b : (S⟦m⟧ ⟶ D.X⟦(1 : ℤ)⟧) →ₗ[ℂ] (S⟦m⟧ ⟶ E⟦(1 : ℤ)⟧) := Linear.rightComp ℂ _ (D.ev⟦(1 : ℤ)⟧')
  have hb : Function.Surjective b := honto
  have ha : Function.Injective a := (injective_iff_map_eq_zero a).2 fun f hf => by
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ D.tri f hf
    obtain ⟨g', hg'⟩ := D.onto _ g
    have e : D.ev ≫ η = 0 := comp_distTriang_mor_zero₁₂ _ D.tri
    rw [hg, ← hg']
    change (g' ≫ D.ev) ≫ η = 0
    rw [Category.assoc, e, comp_zero]
  have hab : LinearMap.range a = LinearMap.ker b := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have e : D.δ ≫ D.ev⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ D.tri
      change (y ≫ D.δ) ≫ D.ev⟦(1 : ℤ)⟧' = 0
      rw [Category.assoc, e, comp_zero]
    · intro hx
      obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₁ _ D.tri x hx
      exact ⟨y, hy.symm⟩
  have f1 := hF F m
  have f2 := hF (D.X⟦(1 : ℤ)⟧) m
  have f3 := hF (E⟦(1 : ℤ)⟧) m
  have e1 := LinearMap.finrank_range_add_finrank_ker b
  rw [LinearMap.range_eq_top.2 hb, finrank_top, ← hab, LinearMap.finrank_range_of_inj ha] at e1
  have e2 : hd S (E⟦(1 : ℤ)⟧) m + hd S F m = hd S (D.X⟦(1 : ℤ)⟧) m := e1
  rw [hd_shift, hd_shift, D.hdX hS hF, show m - 1 + 3 = m + 2 by omega] at e2
  omega

end Data

section Steps

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]
  [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

theorem sph_ne {S : C} (hS : Sph3 S) : ¬ IsZero S := fun h => by
  have h0 := hd_self0 hS 0
  have : Subsingleton (S⟦(0 : ℤ)⟧ ⟶ S) := ⟨fun a b => h.eq_of_tgt a b⟩
  rw [hd, Module.finrank_zero_of_subsingleton] at h0
  simp at h0

/-- each non-zero map `S[0] → S` is an isomorphism -/
theorem isIso_of_ne {S : C} (hS : Sph3 S) (f : S⟦(0 : ℤ)⟧ ⟶ S) (hf : f ≠ 0) : IsIso f := by
  have h0 : hd S S 0 = 1 := by rw [hd_self0 hS]; simp
  let e : S⟦(0 : ℤ)⟧ ≅ S := (shiftFunctorZero C ℤ).app S
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' f hf).1 h0 e.hom
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    refine sph_ne hS ((IsZero.iff_id_eq_zero _).2 ?_)
    rw [← e.inv_hom_id, ← hc, comp_zero]
  have hf' : f = c⁻¹ • e.hom := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨c • e.inv, ?_, ?_⟩
  · rw [hf', Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul, e.hom_inv_id]
  · rw [hf', Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul, e.inv_hom_id]

/-- `Φ S = S[-2]` -/
theorem Dt.at_self {S F : C} {η : S ⟶ F} (D : Dt S S F η) (hS : Sph3 S) : Nonempty (F ≅ S⟦(-2 : ℤ)⟧) := by
  have c0 := D.cnt 0
  have c1 := D.cnt (-3)
  rw [hd_self0 hS] at c0 c1
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (c0.trans (by simp))
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (c1.trans (by simp))
  have hp0 : D.r p = 0 := by have : p ∈ Finset.univ.filter fun p => D.r p = 0 := by rw [hp]; simp
                             simpa using this
  have hq0 : D.r q = -3 := by have : q ∈ Finset.univ.filter fun p => D.r p = -3 := by rw [hq]; simp
                              simpa using this
  have hpq : p ≠ q := by rintro rfl; omega
  have hall : ∀ t, t ≠ p → t = q := fun t ht => by
    have h1 : hd S S (D.r t) ≠ 0 := fun h => D.ne t (by have := D.fin (D.r t); exact zero_of_hd h _)
    rw [hd_self0 hS] at h1
    have h2 : D.r t = 0 ∨ D.r t = -3 := by by_contra h; simp [h] at h1
    rcases h2 with h2 | h2
    · exact absurd (by have : t ∈ Finset.univ.filter fun p => D.r p = 0 := by simp [h2]
                       rw [hp] at this; simpa using this) ht
    · have : t ∈ Finset.univ.filter fun p => D.r p = -3 := by simp [h2]
      rw [hq] at this; simpa using this
  have hsum : D.π p ≫ D.ι p + D.π q ≫ D.ι q = 𝟙 D.X := by
    rw [← D.hs, ← Finset.sum_pair (f := fun p => D.π p ≫ D.ι p) hpq]
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact absurd (hall t ht.1) ht.2
  have hiso : ∀ (n : ℤ), n = 0 → ∀ f : S⟦n⟧ ⟶ S, f ≠ 0 → IsIso f := by rintro _ rfl f hf; exact isIso_of_ne hS f hf
  have i1 : IsIso (D.ι p ≫ D.ev) := hiso _ hp0 _ (D.ne p)
  let s : S ⟶ D.X := inv (D.ι p ≫ D.ev) ≫ D.ι p
  have s1 : s ≫ D.ev = 𝟙 _ := by simp [s]
  have s2 : D.ι p ≫ D.ev ≫ s = D.ι p := by simp only [s]; rw [← Category.assoc, IsIso.hom_inv_id_assoc]
  have s3 : s ≫ D.π q = 0 := by simp only [s, Category.assoc, D.h2 _ _ hpq, comp_zero]
  let w : S⟦D.r q⟧ ⟶ D.X := D.ι q - (D.ι q ≫ D.ev) ≫ s
  have w1 : w ≫ D.ev = 0 := by simp only [w, Preadditive.sub_comp, Category.assoc, s1, Category.comp_id, sub_self]
  have w2 : w ≫ D.π q = 𝟙 _ := by simp only [w, Preadditive.sub_comp, Category.assoc, s3, comp_zero, sub_zero, D.h1]
  have w3 : D.π q ≫ w = 𝟙 _ - D.ev ≫ s := by
    have : D.ev ≫ s = D.π p ≫ D.ι p + D.π q ≫ (D.ι q ≫ D.ev) ≫ s := by
      conv_lhs => rw [← Category.id_comp D.ev, ← hsum]
      simp only [Preadditive.add_comp, Category.assoc, s2]
    rw [this, ← hsum]
    simp only [w, Preadditive.comp_sub]
    abel
  have hη : η = 0 := by
    have e : D.ev ≫ η = 0 := comp_distTriang_mor_zero₁₂ _ D.tri
    rw [← Category.id_comp η, ← s1, Category.assoc, e, comp_zero]
  obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₁ _ D.tri (w⟦(1 : ℤ)⟧') (by
    change w⟦(1 : ℤ)⟧' ≫ D.ev⟦(1 : ℤ)⟧' = 0
    rw [← Functor.map_comp, w1, Functor.map_zero])
  change S⟦D.r q⟧⟦(1 : ℤ)⟧ ⟶ F at t
  have ht : w⟦(1 : ℤ)⟧' = t ≫ D.δ := ht
  have e1 : D.δ ≫ D.ev⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ D.tri
  let i : F ≅ S⟦D.r q⟧⟦(1 : ℤ)⟧ := {
    hom := D.δ ≫ (D.π q)⟦(1 : ℤ)⟧'
    inv := t
    inv_hom_id := by rw [← Category.assoc, ← ht, ← Functor.map_comp, w2]; exact (shiftFunctor C (1 : ℤ)).map_id _
    hom_inv_id := by
      have e2 : ((D.δ ≫ (D.π q)⟦(1 : ℤ)⟧') ≫ t - 𝟙 F) ≫ D.δ = 0 := by
        rw [Preadditive.sub_comp, Category.assoc, ← ht, Category.assoc, ← Functor.map_comp, w3, Functor.map_sub, Functor.map_comp, Preadditive.comp_sub, ← Category.assoc D.δ, e1]
        simp
      obtain ⟨z, hz⟩ := Triangle.coyoneda_exact₃ _ D.tri _ e2
      have hz : (D.δ ≫ (D.π q)⟦(1 : ℤ)⟧') ≫ t - 𝟙 F = z ≫ η := hz
      exact sub_eq_zero.1 (hz.trans ((congrArg (z ≫ ·) hη).trans comp_zero)) }
  exact ⟨i ≪≫ ((shiftFunctorAdd' C (D.r q) 1 (-2) (by omega)).app S).symm⟩

variable {S : C} {Φ : C ⥤ C} {η : 𝟭 C ⟶ Φ}

/-- STEP 2: `Φ g ≠ 0` for `g ≠ 0` in `Hom(S, S[3])`. -/
theorem step2 (hS : Sph3 S) (hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E)) [Φ.CommShift ℤ] [Φ.IsTriangulated] (hd2 : ∀ E m, hd S (Φ.obj E) m = hd S E (m + 2))
    (g : S ⟶ S⟦(3 : ℤ)⟧) (hg : g ≠ 0) : Φ.map g ≠ 0 := fun hΦ => by
  obtain ⟨K, a, b, hT⟩ := distinguished_cocone_triangle g
  have hK : hd S K 0 = 0 := by
    have : Subsingleton (S⟦(0 : ℤ)⟧ ⟶ K) := ⟨fun x y => by
      have : ∀ x : S ⟶ K, x = 0 := fun x => by
        have h1 : x ≫ b = 0 := by
          have := hS 1
          have hfin : Module.Finite ℂ (S ⟶ S⟦(1 : ℤ)⟧) := Module.Finite.equiv (Linear.homCongr ℂ ((shiftFunctorZero C ℤ).app S) (Iso.refl (S⟦(1 : ℤ)⟧)))
          have : Subsingleton (S ⟶ S⟦(1 : ℤ)⟧) := Module.finrank_zero_iff.1 (by simpa using this)
          exact Subsingleton.elim _ _
        obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ hT x h1
        have hy : x = y ≫ a := hy
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' g hg).1 (by simpa using hS 3) y
        have e : g ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ hT
        rw [hy, ← hc, Linear.smul_comp, e, smul_zero]
      let e : S⟦(0 : ℤ)⟧ ≅ S := (shiftFunctorZero C ℤ).app S
      rw [← cancel_epi e.inv, this (e.inv ≫ x), this (e.inv ≫ y)]⟩
    exact Module.finrank_zero_of_subsingleton
  have h2 : hd S (Φ.obj K) (-2) = 0 := by rw [hd2]; exact hK
  have h3 : hd S (Φ.obj (S⟦(3 : ℤ)⟧)) (-2) = 1 := by rw [hd2, hd_self hS]; simp
  have : Nontrivial (S⟦(-2 : ℤ)⟧ ⟶ Φ.obj (S⟦(3 : ℤ)⟧)) := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [← hd, h3]; exact one_pos)
  obtain ⟨z, hz⟩ := exists_ne (0 : S⟦(-2 : ℤ)⟧ ⟶ Φ.obj (S⟦(3 : ℤ)⟧))
  have hfin := hF (Φ.obj K) (-2)
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ (Φ.map_distinguished _ hT) z (zero_of_hd h2 _)
  have hy : z = y ≫ Φ.map g := hy
  exact hz (by rw [hy, hΦ, comp_zero])

/-- STEP 3 for `S[3]`: `Φ` is bijective on the maps from `E` to `S[3]`. -/
theorem step3 (hS : Sph3 S) (hP : Perf S) (hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E)) [Φ.Additive] [Φ.Linear ℂ] [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hd2 : ∀ E m, hd S (Φ.obj E) m = hd S E (m + 2)) (hself : Nonempty (Φ.obj S ≅ S⟦(-2 : ℤ)⟧)) (E : C) : Bj Φ E (S⟦(3 : ℤ)⟧) := by
  obtain ⟨i⟩ := hself
  have i1 := hF E (3 - 3)
  have i2 := hF (Φ.obj E) (1 - 3)
  obtain ⟨a1, a2⟩ := cohd (E := E) hS hP 3
  obtain ⟨b1, b2⟩ := cohd (E := Φ.obj E) hS hP 1
  let j : S⟦(1 : ℤ)⟧ ≅ Φ.obj (S⟦(3 : ℤ)⟧) := (shiftFunctorAdd' C (-2) 3 1 (by omega)).app S ≪≫ (shiftFunctor C (3 : ℤ)).mapIso i.symm ≪≫ ((Φ.commShiftIso (3 : ℤ)).app S).symm
  let e := Linear.homCongr ℂ (Iso.refl (Φ.obj E)) j
  have c1 : Module.Finite ℂ (Φ.obj E ⟶ Φ.obj (S⟦(3 : ℤ)⟧)) := Module.Finite.equiv e
  let N : (E ⟶ S⟦(3 : ℤ)⟧) →ₗ[ℂ] (Φ.obj E ⟶ Φ.obj (S⟦(3 : ℤ)⟧)) := Φ.mapLinearMap ℂ
  have hN : Function.Injective N := (injective_iff_map_eq_zero N).2 fun f hf => by
    by_contra h
    obtain ⟨g, hg⟩ := (hP E).2 f h
    refine step2 hS hF hd2 _ hg ?_
    have hf : Φ.map f = 0 := hf
    rw [Φ.map_comp, hf, comp_zero]
  refine ⟨hN, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hN⟩
  rw [← e.finrank_eq, a2, b2, hd2]
  rfl

/-- STEP 3 for all shifts of `S`. -/
theorem step3' [Φ.CommShift ℤ] (h : ∀ E, Bj Φ E (S⟦(3 : ℤ)⟧)) (n : ℤ) (E : C) : Bj Φ E (S⟦n⟧) :=
  bj_shift (3 - n) (bj_iso (Iso.refl _) ((shiftFunctorAdd' C n (3 - n) 3 (by omega)).app S) (h _))

/-- STEP 3 for the direct sums and their shifts by 1. -/
theorem step3X [Φ.Additive] [Φ.CommShift ℤ] (h : ∀ (n : ℤ) E, Bj Φ E (S⟦n⟧)) {G F : C} {θ : G ⟶ F} (D : Dt S G F θ) (E : C) : Bj Φ E D.X ∧ Bj Φ E (D.X⟦(1 : ℤ)⟧) := by
  have h1 : ∀ E, Bj Φ E D.X := fun E => bj_sum D.hs fun p => h _ E
  refine ⟨h1 E, bj_shift (-1) (bj_iso (Iso.refl _) ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)).app D.X).symm (h1 _))⟩

theorem zero_out {G F : C} {θ : G ⟶ F} (D : Dt S G F θ) {E : C} (h : ∀ n, hd S G n ≠ 0 → ∀ f : S⟦n⟧ ⟶ E, f = 0) (f : D.X ⟶ E) : f = 0 := by
  rw [← Category.id_comp f, ← D.hs, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Category.assoc, h (D.r p) (fun h => D.ne p (by have := D.fin (D.r p); exact zero_of_hd h _)) (D.ι p ≫ f), comp_zero]

theorem zero_in {G F : C} {θ : G ⟶ F} (D : Dt S G F θ) {E : C} (h : ∀ n, hd S G n ≠ 0 → ∀ f : E ⟶ S⟦n⟧, f = 0) (f : E ⟶ D.X) : f = 0 := by
  rw [← Category.comp_id f, ← D.hs, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← Category.assoc, h (D.r p) (fun h => D.ne p (by have := D.fin (D.r p); exact zero_of_hd h _)) (f ≫ D.π p), zero_comp]

/-- a map `A[1] → B` is zero if all maps `A → B[-1]` are -/
theorem zero_shift {A B : C} (h : ∀ f : A ⟶ B⟦(-1 : ℤ)⟧, f = 0) (f : A⟦(1 : ℤ)⟧ ⟶ B) : f = 0 := by
  have := h (((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)).app A).inv ≫ f⟦(-1 : ℤ)⟧')
  have : f⟦(-1 : ℤ)⟧' = 0 := (cancel_epi ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)).app A).inv).1 (this.trans comp_zero.symm)
  exact (shiftFunctor C (-1 : ℤ)).map_injective (by rw [this, Functor.map_zero])

/-- a map `A → B[1]` is zero if all maps `A[-1] → B` are -/
theorem zero_shift' {A B : C} (h : ∀ f : A⟦(-1 : ℤ)⟧ ⟶ B, f = 0) (f : A ⟶ B⟦(1 : ℤ)⟧) : f = 0 := by
  have := h (f⟦(-1 : ℤ)⟧' ≫ ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)).app B).hom)
  have : f⟦(-1 : ℤ)⟧' = 0 := (cancel_mono ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)).app B).hom).1 (this.trans zero_comp.symm)
  exact (shiftFunctor C (-1 : ℤ)).map_injective (by rw [this, Functor.map_zero])

/-- STEP 4: `Φ` is bijective on the maps from `E` to `G`, if `Hom(S[*], E)` and `Hom(S[*], G)` are far from each other. -/
theorem step4 (hS : Sph3 S) (hP : Perf S) (hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E)) (hD : ∀ E, Nonempty (Dt S E (Φ.obj E) (η.app E))) (hd2 : ∀ E m, hd S (Φ.obj E) m = hd S E (m + 2))
    (E G : C) (h : ∀ n, hd S E n ≠ 0 → hd S G (n + 2) = 0 ∧ hd S G (n + 3) = 0) : Bj Φ E G := by
  obtain ⟨DE⟩ := hD E
  obtain ⟨DG⟩ := hD G
  have hco : ∀ (E : C) (n : ℤ), hd S E (n - 3) = 0 → ∀ f : E ⟶ S⟦n⟧, f = 0 := fun E n h f => by
    have := hF E (n - 3)
    obtain ⟨a1, a2⟩ := cohd (E := E) hS hP n
    have : Subsingleton (E ⟶ S⟦n⟧) := Module.finrank_zero_iff.1 (a2.trans h)
    exact Subsingleton.elim _ _
  have z1 : ∀ f : E ⟶ DG.X, f = 0 := zero_in DG fun n hn => hco _ _ (by
    by_contra h'; exact hn (by have := (h _ h').2; rwa [show n - 3 + 3 = n by omega] at this))
  have z2 : ∀ f : E ⟶ DG.X⟦(1 : ℤ)⟧, f = 0 := zero_shift' (zero_in DG fun n hn => hco _ _ (by
    rw [hd_shift]
    by_contra h'; exact hn (by have := (h _ h').1; rwa [show n - 3 - -1 + 2 = n by omega] at this)))
  have z3 : ∀ f : DE.X ⟶ Φ.obj G, f = 0 := zero_out DE fun n hn f => by
    have := hF (Φ.obj G) n
    exact zero_of_hd (by rw [hd2]; exact (h n hn).1) f
  have z4 : ∀ f : DE.X⟦(1 : ℤ)⟧ ⟶ Φ.obj G, f = 0 := zero_shift (zero_out DE fun n hn f => by
    have := hF ((Φ.obj G)⟦(-1 : ℤ)⟧) n
    exact zero_of_hd (by rw [hd_shift, hd2]; have := (h n hn).2; rwa [show n - -1 + 2 = n + 3 by omega]) f)
  have nat : ∀ f : E ⟶ G, f ≫ η.app G = η.app E ≫ Φ.map f := fun f => η.naturality f
  have inj : ∀ y : Φ.obj E ⟶ Φ.obj G, η.app E ≫ y = 0 → y = 0 := fun y hy => by
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ DE.tri y hy
    have hg : y = DE.δ ≫ g := hg
    rw [hg, z4 g, comp_zero]
  constructor
  · intro f g hfg
    have hfg : Φ.map f = Φ.map g := hfg
    have e : (f - g) ≫ η.app G = 0 := by rw [Preadditive.sub_comp, nat, nat, hfg, sub_self]
    obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ DG.tri (f - g) e
    have hx : f - g = x ≫ DG.ev := hx
    rw [z1 x, zero_comp] at hx
    exact sub_eq_zero.1 hx
  · intro y
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ DG.tri (η.app E ≫ y) (z2 _)
    have hf : η.app E ≫ y = f ≫ η.app G := hf
    refine ⟨f, ?_⟩
    change Φ.map f = y
    exact sub_eq_zero.1 (inj _ (by rw [Preadditive.comp_sub, ← nat, ← hf, sub_self]))

/-- `Φ^k G` -/
def itr (Φ : C ⥤ C) (G : C) : ℕ → C
  | 0 => G
  | k + 1 => Φ.obj (itr Φ G k)

theorem bounded {E F : C} {θ : E ⟶ F} (D : Dt S E F θ) : ∃ N : ℕ, ∀ n, hd S E n ≠ 0 → |n| ≤ N := by
  refine ⟨∑ p, (D.r p).natAbs, fun n hn => ?_⟩
  rw [← D.cnt] at hn
  obtain ⟨p, hp⟩ := Finset.card_ne_zero.1 hn
  have h1 : D.r p = n := by simpa using hp
  have h2 : (D.r p).natAbs ≤ ∑ p, (D.r p).natAbs := Finset.single_le_sum (f := fun p => (D.r p).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  rw [← h1, Int.abs_eq_natAbs]
  exact_mod_cast h2

/-- STEP 5: `Φ` is fully faithful. -/
theorem step5 (hS : Sph3 S) (hP : Perf S) (hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E)) (hD : ∀ E, Nonempty (Dt S E (Φ.obj E) (η.app E))) (hd2 : ∀ E m, hd S (Φ.obj E) m = hd S E (m + 2))
    [Φ.Additive] [Φ.Linear ℂ] [Φ.CommShift ℤ] [Φ.IsTriangulated] (E G : C) : Bj Φ E G := by
  have hself : Nonempty (Φ.obj S ≅ S⟦(-2 : ℤ)⟧) := (hD S).elim fun D => D.at_self hS
  have h3 := fun (n : ℤ) E => step3' (step3 hS hP hF hd2 hself) n E
  have hit : ∀ (k : ℕ) (m : ℤ), hd S (itr Φ G k) m = hd S G (m + 2 * k) := fun k => by
    induction k with
    | zero => intro m; simp [itr]
    | succ k ih => intro m; rw [itr, hd2, ih]; congr 1; push_cast; ring
  obtain ⟨A, hA⟩ := (hD E).elim bounded
  obtain ⟨B, hB⟩ := (hD G).elim bounded
  have far : ∀ j : ℕ, Bj Φ (E⟦(j : ℤ)⟧) (itr Φ G (A + B)) := fun j => step4 hS hP hF hD hd2 _ _ fun n hn => by
    rw [hd_shift] at hn
    have h1 := abs_le.1 (hA _ hn)
    constructor
    · rw [hit]; by_contra h; have := abs_le.1 (hB _ h); push_cast at this; omega
    · rw [hit]; by_contra h; have := abs_le.1 (hB _ h); push_cast at this; omega
  have down : ∀ k : ℕ, (∀ j : ℕ, Bj Φ (E⟦(j : ℤ)⟧) (itr Φ G (k + 1))) → ∀ j : ℕ, Bj Φ (E⟦(j : ℤ)⟧) (itr Φ G k) := fun k hk j => by
    obtain ⟨D⟩ := hD (itr Φ G k)
    have h1 := step3X h3 D (E⟦(j : ℤ)⟧)
    refine bj_tri _ D.tri h1.1 h1.2 (hk j) (bj_shift 1 (bj_iso ((shiftFunctorAdd' C (j : ℤ) 1 ((j + 1 : ℕ) : ℤ) (by push_cast; rfl)).app E) ?_ (hk (j + 1))))
    exact ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by omega)).app (itr Φ G (k + 1))).symm
  have all : ∀ k : ℕ, k ≤ A + B → ∀ j : ℕ, Bj Φ (E⟦(j : ℤ)⟧) (itr Φ G (A + B - k)) := fun k => by
    induction k with
    | zero => intro _; exact far
    | succ k ih =>
      intro hk
      refine down _ ?_
      rw [show A + B - (k + 1) + 1 = A + B - k by omega]
      exact ih (by omega)
  have := all (A + B) le_rfl 0
  rw [Nat.sub_self] at this
  exact bj_iso ((shiftFunctorZero C ℤ).app E) (Iso.refl _) this

end Steps

/-- **K7.** The statement is `UNIT_K7`. -/
theorem k7 {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]
    [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] {S : C} (hS : Sph3 S) (hP : Perf S) (Φ : C ⥤ C) [Φ.Additive] [Φ.Linear ℂ] [Φ.CommShift ℤ] [Φ.IsTriangulated] (hT : TwTri S Φ) : Φ.IsEquivalence := by
  obtain ⟨η, hη⟩ := hT
  have hD : ∀ E, Nonempty (Dt S E (Φ.obj E) (η.app E)) := fun E => exists_dt (hη E)
  have hF : ∀ (E : C) (n : ℤ), Module.Finite ℂ (S⟦n⟧ ⟶ E) := fun E => (hD E).elim fun D => D.fin
  have hd2 : ∀ E m, hd S (Φ.obj E) m = hd S E (m + 2) := fun E m => (hD E).elim fun D => D.hd_eq hS hF m
  have hB := step5 hS hP hF hD hd2
  have full : Φ.Full := ⟨fun {E G} => (hB E G).2⟩
  have faith : Φ.Faithful := ⟨fun {E G} _ _ h => (hB E G).1 h⟩
  refine { essSurj := ⟨fun E => ?_⟩ }
  obtain ⟨i⟩ : Nonempty (Φ.obj S ≅ S⟦(-2 : ℤ)⟧) := (hD S).elim fun D => D.at_self hS
  obtain ⟨D⟩ := hD E
  have hs : ∀ n : ℤ, Φ.obj (S⟦n + 2⟧) ≅ S⟦n⟧ := fun n => (Φ.commShiftIso (n + 2)).app S ≪≫ (shiftFunctor C (n + 2)).mapIso i ≪≫ ((shiftFunctorAdd' C (-2) (n + 2) n (by omega)).app S).symm
  have hX : Φ.essImage D.X := by
    let b := fun p => S⟦D.r p + 2⟧
    exact ⟨⨁ b, ⟨Φ.mapBiproduct b ≪≫ biproduct.mapIso (fun p => hs (D.r p)) ≪≫ (biproduct.isColimit _).coconePointUniqueUpToIso D.colim⟩⟩
  exact Φ.essImage.ext_of_isTriangulatedClosed₂ _ D.tri hX ⟨E, ⟨Iso.refl _⟩⟩

section Uniq

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

/-- the last clause of `IsTwist` goes over to an isomorphic object `S'` -/
theorem twTri_iso {S S' : C} (e : S ≅ S') {Φ : C ⥤ C} (h : TwTri S Φ) : TwTri S' Φ := by
  obtain ⟨η, h⟩ := h
  refine ⟨η, fun E => ?_⟩
  obtain ⟨d, b, X, ι, ev, δ, hfin, ⟨hc⟩, hb, hT⟩ := h E
  let e' : ∀ n : ℤ, S⟦n⟧ ≅ S'⟦n⟧ := fun n => (shiftFunctor C n).mapIso e
  refine ⟨d, fun n => (b n).map (Linear.homCongr ℂ (e' n) (Iso.refl E)), X, fun p => (e' p.1).inv ≫ ι p, ev, δ, hfin, ⟨?_⟩, fun p => ?_, hT⟩
  · exact Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc hc fun p => (e' p.1).hom ≫ s.inj p)
      (fun s p => by
        change ((e' p.1).inv ≫ ι p) ≫ _ = _
        rw [Category.assoc, show ι p ≫ _ = _ from Cofan.IsColimit.fac hc _ p, Iso.inv_hom_id_assoc])
      (fun s m hm => Cofan.IsColimit.hom_ext hc _ _ fun p => by
        rw [Cofan.IsColimit.fac hc]
        have h1 : ((e' p.1).inv ≫ ι p) ≫ m = s.inj p := hm p
        rw [← h1, Category.assoc, Iso.hom_inv_id_assoc]
        rfl)
  · rw [Category.assoc, hb, Module.Basis.map_apply]
    simp [Linear.homCongr]

theorem isTwist_iso {S S' : C} (e : S ≅ S') {Φ : C ⥤ C} (h : IsTwist S Φ) : IsTwist S' Φ := ⟨h.1, h.2.1, h.2.2.1, twTri_iso e h.2.2.2⟩

/-- two bases give isomorphic evaluation maps, so isomorphic cones -/
theorem cone_iso {S E F F' : C} {η : E ⟶ F} {η' : E ⟶ F'}
    (h : ∃ (d : ℤ → ℕ) (b : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ (S⟦n⟧ ⟶ E)) (X : C) (ι : ∀ p : Σ n : ℤ, Fin (d n), S⟦p.1⟧ ⟶ X) (ev : X ⟶ E) (δ : F ⟶ X⟦(1 : ℤ)⟧),
      {n | d n ≠ 0}.Finite ∧ Nonempty (IsColimit (Cofan.mk X ι)) ∧ (∀ p, ι p ≫ ev = b p.1 p.2) ∧ Triangle.mk ev η δ ∈ distTriang C)
    (h' : ∃ (d : ℤ → ℕ) (b : ∀ n : ℤ, Module.Basis (Fin (d n)) ℂ (S⟦n⟧ ⟶ E)) (X : C) (ι : ∀ p : Σ n : ℤ, Fin (d n), S⟦p.1⟧ ⟶ X) (ev : X ⟶ E) (δ : F' ⟶ X⟦(1 : ℤ)⟧),
      {n | d n ≠ 0}.Finite ∧ Nonempty (IsColimit (Cofan.mk X ι)) ∧ (∀ p, ι p ≫ ev = b p.1 p.2) ∧ Triangle.mk ev η' δ ∈ distTriang C) : Nonempty (F ≅ F') := by
  obtain ⟨d, b, X, ι, ev, δ, -, ⟨hc⟩, hb, hT⟩ := h
  obtain ⟨d', b', X', ι', ev', δ', -, ⟨hc'⟩, hb', hT'⟩ := h'
  let l : ∀ n : ℤ, (S⟦n⟧ ⟶ E) →ₗ[ℂ] (S⟦n⟧ ⟶ X) := fun n => (b n).constr ℂ fun i => ι ⟨n, i⟩
  let l' : ∀ n : ℤ, (S⟦n⟧ ⟶ E) →ₗ[ℂ] (S⟦n⟧ ⟶ X') := fun n => (b' n).constr ℂ fun i => ι' ⟨n, i⟩
  have hl : ∀ n i, l n (b n i) = ι ⟨n, i⟩ := fun n i => (b n).constr_basis ℂ _ i
  have hl' : ∀ n i, l' n (b' n i) = ι' ⟨n, i⟩ := fun n i => (b' n).constr_basis ℂ _ i
  let a : X ⟶ X' := Cofan.IsColimit.desc hc fun p => l' p.1 (b p.1 p.2)
  let a' : X' ⟶ X := Cofan.IsColimit.desc hc' fun p => l p.1 (b' p.1 p.2)
  have ha : ∀ p, ι p ≫ a = l' p.1 (b p.1 p.2) := fun p => Cofan.IsColimit.fac hc _ p
  have ha' : ∀ p, ι' p ≫ a' = l p.1 (b' p.1 p.2) := fun p => Cofan.IsColimit.fac hc' _ p
  have k : ∀ n f, l n f ≫ a = l' n f := fun n f => by
    have : (Linear.rightComp ℂ _ a) ∘ₗ l n = l' n := (b n).ext fun i => by
      change l n (b n i) ≫ a = _
      rw [hl, ha]
    exact LinearMap.congr_fun this f
  have k' : ∀ n f, l' n f ≫ a' = l n f := fun n f => by
    have : (Linear.rightComp ℂ _ a') ∘ₗ l' n = l n := (b' n).ext fun i => by
      change l' n (b' n i) ≫ a' = _
      rw [hl', ha']
    exact LinearMap.congr_fun this f
  have kev : ∀ n f, l' n f ≫ ev' = f := fun n f => by
    have : (Linear.rightComp ℂ _ ev') ∘ₗ l' n = LinearMap.id := (b' n).ext fun i => by
      change l' n (b' n i) ≫ ev' = _
      rw [hl', hb']; rfl
    exact LinearMap.congr_fun this f
  let i : X ≅ X' := {
    hom := a
    inv := a'
    hom_inv_id := Cofan.IsColimit.hom_ext hc _ _ fun p => by
      change ι p ≫ a ≫ a' = ι p ≫ 𝟙 X
      rw [← Category.assoc, ha, k', Category.comp_id]; exact hl p.1 p.2
    inv_hom_id := Cofan.IsColimit.hom_ext hc' _ _ fun p => by
      change ι' p ≫ a' ≫ a = ι' p ≫ 𝟙 X'
      rw [← Category.assoc, ha', k, Category.comp_id]; exact hl' p.1 p.2 }
  have e : a ≫ ev' = ev := Cofan.IsColimit.hom_ext hc _ _ fun p => by
    change ι p ≫ a ≫ ev' = ι p ≫ ev
    rw [← Category.assoc, ha, kev, hb]
  exact ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ hT hT' i (Iso.refl E) (by
    change ev ≫ 𝟙 E = a ≫ ev'
    rw [e, Category.comp_id]))⟩

end Uniq

section Move

open ZeroObject

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

@[ext] theorem Cond.ext' {σ τ : Cond C} (h1 : σ.Z = τ.Z) (h2 : σ.P = τ.P) : σ = τ := by
  cases σ; cases τ; cases h1; cases h2; rfl

/-- an additive function is 0 on the zero objects and equal on isomorphic objects -/
theorem add_iso {A : Type*} [AddGroup A] {f : C → A} (hf : ∀ T ∈ distTriang C, f T.obj₂ = f T.obj₁ + f T.obj₃) {E F : C} (e : E ≅ F) : f E = f F := by
  have h0 : f (0 : C) = 0 := by
    have : f (0 : C) = f 0 + f 0 := hf _ (contractible_distinguished (0 : C))
    simpa using this.symm
  have h2 : Triangle.mk e.hom (0 : F ⟶ (0 : C)) (0 : (0 : C) ⟶ E⟦(1 : ℤ)⟧) ∈ distTriang C :=
    (Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).2 (inferInstanceAs (IsIso e.hom))
  have h3 : f F = f E + f 0 := hf _ h2
  rw [h3, h0, add_zero]

variable {Φ Ψ : C ⥤ C}

theorem HN.map [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.Faithful] {P P' : ℝ → C → Prop} (h : ∀ φ E, P φ E → P' φ (Φ.obj E)) {E : C} {l : List (ℝ × C)} (hl : HN P E l) :
    HN P' (Φ.obj E) (l.map fun p => (p.1, Φ.obj p.2)) := by
  induction hl with
  | nil h0 => exact HN.nil (Φ.map_isZero h0)
  | @snoc E' E A l φ f g δ _ hT hA h0 hlt ih =>
    rw [List.map_append]
    refine HN.snoc (Φ.map f) (Φ.map g) (Φ.map δ ≫ (Φ.commShiftIso (1 : ℤ)).hom.app E') ih (Φ.map_distinguished _ hT) (h _ _ hA) (fun hz => h0 ?_) ?_
    · rw [IsZero.iff_id_eq_zero] at hz ⊢
      exact Φ.map_injective (by rw [Φ.map_id, hz, Φ.map_zero])
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hlt q hq

/-- the stability condition `(Z ∘ Ψ, Ψ⁻¹ P)` for a triangulated equivalence `Ψ` with the quasi-inverse `Φ` -/
noncomputable def pull (Φ Ψ : C ⥤ C) [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.Faithful] [Ψ.CommShift ℤ] [Ψ.IsTriangulated] [Ψ.Faithful] (e : Ψ ⋙ Φ ≅ 𝟭 C) (e' : Φ ⋙ Ψ ≅ 𝟭 C) (σ : Cond C) : Cond C where
  Z E := σ.Z (Ψ.obj E)
  P φ E := σ.P φ (Ψ.obj E)
  add T hT := σ.add _ (Ψ.map_distinguished T hT)
  iso h i := σ.iso h (Ψ.mapIso i)
  zero h := σ.zero (Ψ.map_isZero h)
  sum h h' := by
    have := preservesBinaryBiproducts_of_preservesBiproducts Ψ
    exact σ.iso (σ.sum h h') (Ψ.mapBiprod _ _).symm
  charge h h0 := σ.charge h fun hz => h0 (by
    rw [IsZero.iff_id_eq_zero] at hz ⊢
    exact Ψ.map_injective (by rw [Ψ.map_id, hz, Ψ.map_zero]))
  shift := fun {φ E} => ⟨fun h => σ.shift.1 (σ.iso h ((Ψ.commShiftIso (1 : ℤ)).app E)), fun h => σ.iso (σ.shift.2 h) ((Ψ.commShiftIso (1 : ℤ)).app E).symm⟩
  hom hlt hE hF f := Ψ.map_injective (by rw [σ.hom hlt hE hF (Ψ.map f), Ψ.map_zero])
  hn E := by
    obtain ⟨l, hl⟩ := σ.hn (Ψ.obj E)
    have h1 := HN.map (Φ := Φ) (P' := fun φ E => σ.P φ (Ψ.obj E)) (fun φ E h => σ.iso h (e'.app E).symm) hl
    generalize hm : l.map (fun p => (p.1, Φ.obj p.2)) = m at h1
    refine ⟨m, ?_⟩
    have i : Φ.obj (Ψ.obj E) ≅ E := e.app E
    cases h1 with
    | nil h0 => exact HN.nil (h0.of_iso i.symm)
    | snoc f g δ a b c d d' =>
      exact HN.snoc (f ≫ i.hom) (i.inv ≫ g) δ a (isomorphic_distinguished _ b _ (Triangle.isoMk _ _ (Iso.refl _) i.symm (Iso.refl _) (by simp) (by simp) (by simp))) c d d'
  supp f hf := by
    obtain ⟨K, hK⟩ := σ.supp (fun E => f (Φ.obj E)) fun T hT => hf _ (Φ.map_distinguished T hT)
    refine ⟨K, fun φ E h => ?_⟩
    have i : f (Φ.obj (Ψ.obj E)) = f E := add_iso hf (e.app E)
    rw [← i]
    exact hK φ _ h

variable [Linear ℂ C]

/-- a `ℂ`-linear triangulated autoequivalence -/
def Aut3 (Φ : C ⥤ C) : Prop := Φ.IsEquivalence ∧ (∃ _ : Φ.Additive, Φ.Linear ℂ) ∧ ∃ _ : Φ.CommShift ℤ, Φ.IsTriangulated

theorem carries_unique [Φ.EssSurj] {σ τ τ' : Cond C} (h : Carries Φ σ τ) (h' : Carries Φ σ τ') : τ = τ' := by
  refine Cond.ext' (funext fun E => ?_) (funext fun φ => funext fun E => propext ?_)
  · rw [← add_iso τ.add (Φ.objObjPreimageIso E), ← add_iso τ'.add (Φ.objObjPreimageIso E), h.1, h'.1]
  · have i := Φ.objObjPreimageIso E
    constructor
    · intro hE; exact τ'.iso ((h'.2 _ _).2 ((h.2 _ _).1 (τ.iso hE i.symm))) i
    · intro hE; exact τ.iso ((h.2 _ _).2 ((h'.2 _ _).1 (τ'.iso hE i.symm))) i

theorem carries_pull [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.Faithful] [Ψ.CommShift ℤ] [Ψ.IsTriangulated] [Ψ.Faithful] (e : Ψ ⋙ Φ ≅ 𝟭 C) (e' : Φ ⋙ Ψ ≅ 𝟭 C) (σ : Cond C) :
    Carries Φ σ (pull Φ Ψ e e' σ) :=
  ⟨fun E => add_iso σ.add (e'.app E), fun _ E => ⟨fun h => σ.iso h (e'.app E), fun h => σ.iso h (e'.app E).symm⟩⟩

theorem carries_iso {Φ' : C ⥤ C} (h : ∀ E, Nonempty (Φ.obj E ≅ Φ'.obj E)) {σ τ : Cond C} (hc : Carries Φ σ τ) : Carries Φ' σ τ :=
  ⟨fun E => (h E).elim fun i => (add_iso τ.add i).symm.trans (hc.1 E), fun φ E => (h E).elim fun i => ⟨fun x => (hc.2 φ E).1 (τ.iso x i.symm), fun x => τ.iso ((hc.2 φ E).2 x) i⟩⟩

/-- the quasi-inverse of a `ℂ`-linear triangulated autoequivalence is one -/
theorem Aut3.inv (h : Aut3 Φ) (e' : Φ ⋙ Ψ ≅ 𝟭 C) (e : Ψ ⋙ Φ ≅ 𝟭 C) : Aut3 Ψ := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  let q : C ≌ C := CategoryTheory.Equivalence.mk Φ Ψ e'.symm e
  let q1 : q.functor.CommShift ℤ := h4
  have q2 : q.functor.IsTriangulated := h5
  let q3 : q.inverse.CommShift ℤ := q.commShiftInverse ℤ
  have q4 : q.CommShift ℤ := q.commShift_of_functor ℤ
  have q5 : q.IsTriangulated := Equivalence.IsTriangulated.mk' q q2
  have q6 : q.inverse.IsTriangulated := inferInstance
  have q7 : q.inverse.IsEquivalence := inferInstance
  have q8 : q.inverse.Additive := inferInstance
  have q9 : Ψ.Faithful := q7.faithful
  refine ⟨q7, ⟨q8, ⟨fun {X Y} f r => ?_⟩⟩, q3, q6⟩
  have : Φ.Faithful := h1.faithful
  apply Φ.map_injective
  have n1 : Φ.map (Ψ.map (r • f)) = e.hom.app X ≫ (r • f) ≫ e.inv.app Y := by
    have := e.hom.naturality (r • f)
    rw [Functor.id_map] at this
    rw [← Category.assoc, ← this]; simp
  have n2 : Φ.map (Ψ.map f) = e.hom.app X ≫ f ≫ e.inv.app Y := by
    have := e.hom.naturality f
    rw [Functor.id_map] at this
    rw [← Category.assoc, ← this]; simp
  rw [n1, Φ.map_smul, n2, Linear.smul_comp, Linear.comp_smul]

/-- each `ℂ`-linear triangulated autoequivalence carries exactly one permutation -/
theorem Aut3.perm (h : Aut3 Φ) : ∃! π : Equiv.Perm (Cond C), ∀ σ, Carries Φ σ (π σ) := by
  have h1 := h.1
  let q := Φ.asEquivalence
  have hi : Aut3 q.inverse := h.inv q.unitIso.symm q.counitIso
  obtain ⟨-, -, h4, h5⟩ := h
  obtain ⟨i1, -, i4, i5⟩ := hi
  let e' : Φ ⋙ q.inverse ≅ 𝟭 C := q.unitIso.symm
  let e : q.inverse ⋙ Φ ≅ 𝟭 C := q.counitIso
  have c1 := fun σ => carries_pull e e' σ
  have c2 := fun σ => carries_pull e' e σ
  have key : ∀ {A B : C ⥤ C} (_ : B ⋙ A ≅ 𝟭 C) (_ : A.EssSurj) {σ τ ρ : Cond C}, Carries B σ τ → Carries A τ ρ → ρ = σ := fun {A B} w _ {σ τ ρ} x y => by
    refine Cond.ext' (funext fun E => ?_) (funext fun φ => funext fun E => propext ?_)
    · exact (add_iso ρ.add (w.app E)).symm.trans ((y.1 _).trans (x.1 _))
    · constructor
      · intro hE; exact (x.2 _ _).1 ((y.2 _ _).1 (ρ.iso hE (w.app E).symm))
      · intro hE; exact ρ.iso ((y.2 _ _).2 ((x.2 _ _).2 hE)) (w.app E)
  refine ⟨⟨pull Φ q.inverse e e', pull q.inverse Φ e' e, fun σ => key e' inferInstance (c1 σ) (c2 _), fun σ => key e inferInstance (c2 σ) (c1 _)⟩, c1, fun π hπ => Equiv.ext fun σ => carries_unique (hπ σ) (c1 σ)⟩

theorem aut3_id : Aut3 (𝟭 C) := ⟨inferInstance, ⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩

theorem Aut3.comp (h : Aut3 Φ) (h' : Aut3 Ψ) : Aut3 (Φ ⋙ Ψ) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  obtain ⟨i1, ⟨i2, i3⟩, i4, i5⟩ := h'
  exact ⟨inferInstance, ⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩

theorem TwGen.aut {s : C → Prop} {Θ : C ⥤ C} (h : TwGen s Θ) : Aut3 Θ := by
  induction h with
  | id => exact aut3_id
  | twist _ h => exact ⟨h.1, h.2.1, h.2.2.1⟩
  | comp _ _ h h' => exact h.comp h'
  | inv _ i j h => exact i.elim fun i => j.elim fun j => h.inv i j

theorem carries_comp {σ τ ρ : Cond C} (h : Carries Φ σ τ) (h' : Carries Ψ τ ρ) : Carries (Φ ⋙ Ψ) σ ρ :=
  ⟨fun E => (h'.1 _).trans (h.1 E), fun φ E => (h'.2 φ _).trans (h.2 φ E)⟩

theorem carries_inv (e : Ψ ⋙ Φ ≅ 𝟭 C) {σ τ : Cond C} (h : Carries Φ σ τ) : Carries Ψ τ σ :=
  ⟨fun E => (h.1 _).symm.trans (add_iso τ.add (e.app E)), fun φ E => (h.2 φ _).symm.trans ⟨fun x => τ.iso x (e.app E), fun x => τ.iso x (e.app E).symm⟩⟩

theorem mem_br {s : C → Prop} {Θ : C ⥤ C} (h : TwGen s Θ) : ∀ π : Equiv.Perm (Cond C), (∀ σ, Carries Θ σ (π σ)) → π ∈ Br s := by
  induction h with
  | id =>
    intro π hπ
    obtain rfl : π = 1 := aut3_id.perm.unique hπ fun σ => ⟨fun _ => rfl, fun _ _ => Iff.rfl⟩
    exact one_mem _
  | twist hs h => intro π hπ; exact Subgroup.subset_closure ⟨_, _, hs, h, hπ⟩
  | @comp Φ Ψ a b h h' =>
    intro π hπ
    obtain ⟨p, hp, -⟩ := a.aut.perm
    obtain ⟨q, hq, -⟩ := b.aut.perm
    obtain rfl : π = q * p := (a.aut.comp b.aut).perm.unique hπ fun σ => carries_comp (hp σ) (hq _)
    exact mul_mem (h' q hq) (h p hp)
  | @inv Φ Ψ a i j h =>
    intro π hπ
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    obtain ⟨p, hp, -⟩ := a.aut.perm
    obtain rfl : π = p⁻¹ := (a.aut.inv i j).perm.unique hπ fun σ => carries_inv j (by have := hp (p⁻¹ σ); rwa [show p (p⁻¹ σ) = σ from p.apply_symm_apply σ] at this)
    exact inv_mem (h p hp)

theorem of_mem_br {s : C → Prop} {π : Equiv.Perm (Cond C)} (h : π ∈ Br s) : ∃ Θ, TwGen s Θ ∧ ∀ σ, Carries Θ σ (π σ) := by
  induction h using Subgroup.closure_induction with
  | mem π h => obtain ⟨S, Φ, hs, hT, hc⟩ := h; exact ⟨Φ, .twist hs hT, hc⟩
  | one => exact ⟨_, .id, fun σ => ⟨fun _ => rfl, fun _ _ => Iff.rfl⟩⟩
  | mul p q _ _ h h' =>
    obtain ⟨Θ, a, b⟩ := h
    obtain ⟨Θ', a', b'⟩ := h'
    exact ⟨_, .comp a' a, fun σ => carries_comp (b' σ) (b _)⟩
  | inv p _ h =>
    obtain ⟨Θ, a, b⟩ := h
    have := a.aut.1
    let q := Θ.asEquivalence
    exact ⟨q.inverse, .inv a ⟨q.unitIso.symm⟩ ⟨q.counitIso⟩, fun σ => carries_inv q.counitIso (by have := b (p⁻¹ σ); rwa [show p (p⁻¹ σ) = σ from p.apply_symm_apply σ] at this)⟩

end Move

theorem unitProof_K8 : UNIT_K8.{v, u} := by
  intro C _ _ _ _ _ _ _
  have hb : ∀ (S S' : C) (Φ Φ' : C ⥤ C), Nonempty (S ≅ S') → IsTwist S Φ → IsTwist S' Φ' → ∀ E, Nonempty (Φ.obj E ≅ Φ'.obj E) := fun S S' Φ Φ' ⟨i⟩ h h' E => by
    obtain ⟨η, hη⟩ := (isTwist_iso i h).2.2.2
    obtain ⟨η', hη'⟩ := h'.2.2.2
    exact cone_iso (hη E) (hη' E)
  have ha : ∀ (S : C) (Φ : C ⥤ C), IsTwist S Φ → Aut3 Φ := fun S Φ h => ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨hb, fun S S' Φ ⟨i⟩ h => isTwist_iso i h, fun S Φ h => ?_, fun S Φ h => (ha S Φ h).perm, fun s => ⟨fun S Φ π hs h hc => mem_br (.twist hs h) π hc, fun π h => of_mem_br h,
    fun Θ h => h.aut.perm, fun Θ π h hc => mem_br h π hc, fun Θ h => h.aut⟩⟩
  obtain ⟨π, h1, h2⟩ := (ha S Φ h).perm
  exact ⟨π, fun Φ' h' σ => carries_iso (hb S S Φ Φ' ⟨Iso.refl _⟩ h h') (h1 σ), fun π' h' => h2 _ fun σ => h' Φ h σ⟩

/-- **THE USE FOR `DQ B`.** The shift functors of the derived category of the Ginzburg algebra are `ℂ`-linear, so `UNIT_K7` applies to `C = DQ Q`. -/
theorem dq_shift_linear (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (n : ℤ) : (shiftFunctor (VIII10C.DG.DQ Q) n).Linear ℂ := by
  let P := (VIII10C.DG.FinCoh (VIII10C.DG.gam Q) ⊓ VIII10C.DG.KProj (VIII10C.DG.gam Q))
  refine ⟨fun {X Y} f r => P.ι.map_injective ?_⟩
  have k : ∀ g : X ⟶ Y, P.ι.map (g⟦n⟧') = (P.ι.commShiftIso n).hom.app X ≫ (P.ι.map g)⟦n⟧' ≫ (P.ι.commShiftIso n).inv.app Y := fun g => by
    rw [← Functor.commShiftIso_hom_naturality_assoc]; simp
  rw [k, P.ι.map_smul, P.ι.map_smul, k, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

end KTWIST
