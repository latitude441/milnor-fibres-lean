/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are changed copies (Section 4 (b) of the licence: another namespace, and only a part of the declarations) from the Tau Ceti project, or follow its proofs:
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors.
Source: github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77.
-/
module

public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.GammaPEqGammaMSwap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1L44S

open F1 F16 FUSS P1OF

/-- **The wall roots**: independence, uniqueness of the wall root, dimension. -/
def L44R : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∀ f ∈ gammaP χ m, LinearIndependent ℝ (fun a : f => lamL χ (a : (B →₀ ℝ) × ℕ))) ∧
      (∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C → ∀ k ∈ C, ∀ r ∈ positiveRoots cs,
        (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0) → r = wallR cs (lamL χ) C k) ∧
      (∀ f ∈ gammaP χ m, Module.finrank ℝ (Submodule.span ℝ
        {r : B →₀ ℝ | r ∈ roots cs ∧ ∀ a ∈ f, F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0}) =
          Fintype.card B - f.card)

def UNIT_P1L44S : Prop := L44R

end P1L44S

namespace HXP1L44SAux

open F16 P1OF

section Linear

variable {V ι : Type} [AddCommGroup V] [Module ℝ V] [Fintype ι]

/-- Applying each functional to a linear relation isolates one coefficient. -/
private theorem independent_of_pairings (v : ι → V) (p : ι → V →ₗ[ℝ] ℝ)
    (hoff : ∀ i j, j ≠ i → p i (v j) = 0) (hdiag : ∀ i, p i (v i) ≠ 0) :
    LinearIndependent ℝ v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (p i) hc
  rw [map_sum, Finset.sum_eq_single i, map_smul, smul_eq_mul, map_zero] at he
  · exact (mul_eq_zero.mp he).resolve_right (hdiag i)
  · intro j _ hji
    simp [hoff i j hji]
  · simp

private theorem eval_onto (v : ι → V) (p : ι → V →ₗ[ℝ] ℝ)
    (hoff : ∀ i j, j ≠ i → p j (v i) = 0) (hdiag : ∀ i, p i (v i) ≠ 0) :
    Function.Surjective (LinearMap.pi p) := by
  classical
  intro t
  refine ⟨∑ i, (t i / p i (v i)) • v i, ?_⟩
  funext j
  change p j _ = t j
  rw [map_sum, Finset.sum_eq_single j, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hdiag j)]
  · intro i _ hij
    simp [hoff i j hij.symm]
  · simp

end Linear

section Walls

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

private noncomputable abbrev form := F16.CoxeterMatrix.geometricForm (B := B) M

private noncomputable abbrev wt := lamL (cs := cs) χ

private noncomputable abbrev wall (C : Finset ((B →₀ ℝ) × ℕ)) := wallR cs (lamL χ) C

private theorem root_unit {r : B →₀ ℝ} (hr : r ∈ roots cs) : form (M := M) r r = 1 := by
  obtain ⟨w, i, rfl⟩ := hr
  exact (F2.CoxGeom.CoxeterSystem.geometricForm_geometricRepresentation cs w
    (simpleRoot i) (simpleRoot i)).trans (F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i)

private theorem positive_on_line {r s : B →₀ ℝ} (hr : r ∈ positiveRoots cs)
    (hs : s ∈ positiveRoots cs) {t : ℝ} (h : r = t • s) : r = s := by
  have hnorm := root_unit hr.1
  rw [h, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, root_unit hs.1] at hnorm
  have ht : t = 1 ∨ t = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    nlinarith
  rcases ht with rfl | rfl
  · simpa using h
  · have hneg : r = -s := by simpa using h
    have hs0 : s = 0 := by
      ext i
      have hi := hr.2 i
      rw [hneg, Finsupp.neg_apply] at hi
      exact le_antisymm (neg_nonneg.mp hi) (hs.2 i)
    have := root_unit hs.1
    simp [hs0] at this

private def WallData (χ : Bicolouring cs) (C : Finset ((B →₀ ℝ) × ℕ)) : Prop :=
  ∀ k ∈ C, wall (χ := χ) C k ∈ positiveRoots cs ∧
    (∀ a ∈ C, a ≠ k → form (M := M) (wall (χ := χ) C k) (wt (χ := χ) a) = 0) ∧
    form (M := M) (wall (χ := χ) C k) (wt (χ := χ) k) ≠ 0

/-- Evaluation on a full cluster is an isomorphism. The coordinate line at
`k` therefore pulls back to a line, which contains at most one positive root. -/
private theorem unique_wall {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) (hw : WallData χ C)
    {k : (B →₀ ℝ) × ℕ} (hk : k ∈ C) {r : B →₀ ℝ} (hr : r ∈ positiveRoots cs)
    (horth : ∀ a ∈ C, a ≠ k → form (M := M) r (wt (χ := χ) a) = 0) :
    r = wall (χ := χ) C k := by
  classical
  let p (a : C) := (form (M := M)).flip (wt (χ := χ) a)
  let g (a : C) := wall (χ := χ) C a
  have off (i j : C) (hne : j ≠ i) : p j (g i) = 0 :=
    (hw i i.2).2.1 j j.2 (fun h => hne (Subtype.ext h))
  have diag (i : C) : p i (g i) ≠ 0 := (hw i i.2).2.2
  have hi : Function.Injective (LinearMap.pi p) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hC.2])).2
      (eval_onto g p off diag)
  let i : C := ⟨k, hk⟩
  apply positive_on_line hr (hw k hk).1 (t := p i r / p i (g i))
  apply hi
  funext j
  change p j r = p j (_ • g i)
  rw [map_smul, smul_eq_mul]
  by_cases hj : j = i
  · subst j
    rw [div_mul_cancel₀ _ (diag i)]
  · rw [off i j hj, mul_zero]
    exact horth j j.2 (fun h => hj (Subtype.ext h))

private theorem face_linear {f C : Finset ((B →₀ ℝ) × ℕ)} (hf : f ⊆ C)
    (hw : WallData χ C) : LinearIndependent ℝ (fun a : f => lamL χ a.val) := by
  apply independent_of_pairings (fun a : f => lamL χ a.val) (fun a : f => form (M := M) (wall (χ := χ) C a))
  · exact fun i j h => (hw i (hf i.2)).2.1 j (hf j.2) (fun e => h (Subtype.ext e))
  · exact fun i => (hw i (hf i.2)).2.2

/-- Rank-nullity for evaluation on the face gives the upper bound. The wall
roots of the omitted cluster labels give an independent family attaining it. -/
private theorem face_dimension {f C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C)
    (hf : f ⊆ C) (hw : WallData χ C) :
    Module.finrank ℝ (Submodule.span ℝ {r : B →₀ ℝ | r ∈ roots cs ∧
      ∀ a ∈ f, form (M := M) r (wt (χ := χ) a) = 0}) = Fintype.card B - f.card := by
  classical
  let S := Submodule.span ℝ {r : B →₀ ℝ | r ∈ roots cs ∧
    ∀ a ∈ f, form (M := M) r (wt (χ := χ) a) = 0}
  change Module.finrank ℝ S = _
  let p (a : f) := (form (M := M)).flip (wt (χ := χ) a)
  let T := LinearMap.pi p
  have onto : Function.Surjective T :=
    eval_onto (fun a : f => wall (χ := χ) C a) p
      (fun i j h => (hw i (hf i.2)).2.1 j (hf j.2) (fun e => h (Subtype.ext e)))
      (fun i => (hw i (hf i.2)).2.2)
  have hle : S ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    intro r hr
    apply LinearMap.mem_ker.mpr
    funext a
    exact hr.2 a a.2
  have hker := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto] at hker
  simp only [finrank_top, Module.finrank_pi, Module.finrank_finsupp_self, Fintype.card_coe] at hker
  have upper := Submodule.finrank_mono hle
  let d := C \ f
  let g (k : d) := wall (χ := χ) C k
  have hmem (k : d) := Finset.mem_sdiff.mp k.2
  have hli : LinearIndependent ℝ g := by
    apply independent_of_pairings g (fun k => (form (M := M)).flip (wt (χ := χ) k))
    · intro i j hij
      exact (hw j (hmem j).1).2.1 i (hmem i).1 (fun e => hij (Subtype.ext e.symm))
    · exact fun i => (hw i (hmem i).1).2.2
  have hsub : Submodule.span ℝ (Set.range g) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    apply Submodule.subset_span
    exact ⟨(hw k (hmem k).1).1.1, fun a ha => (hw k (hmem k).1).2.1 a (hf ha)
      (fun e => (hmem k).2 (e ▸ ha))⟩
  have lower := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hli, Fintype.card_coe] at lower
  change (C \ f).card ≤ Module.finrank ℝ S at lower
  rw [Finset.card_sdiff_of_subset hf, hC.2] at lower
  omega

end Walls

private theorem of_extension_and_walls {B W : Type} [Fintype B] [DecidableEq B]
    {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
    (extension : ∀ f ∈ gammaP χ m, ∃ C, IsCl χ m C ∧ f ⊆ C)
    (walls : ∀ C, IsCl χ m C → WallData χ C) :
    (∀ f ∈ gammaP χ m, LinearIndependent ℝ (fun a : f => lamL χ a.val)) ∧
    (∀ C, IsCl χ m C → ∀ k ∈ C, ∀ r ∈ positiveRoots cs,
      (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0) →
        r = wallR cs (lamL χ) C k) ∧
    (∀ f ∈ gammaP χ m, Module.finrank ℝ (Submodule.span ℝ {r : B →₀ ℝ | r ∈ roots cs ∧
      ∀ a ∈ f, F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0}) = Fintype.card B - f.card) := by
  refine ⟨?_, fun C hc k hk r hr h => unique_wall hc (walls C hc) hk hr h, ?_⟩
  · intro f hf
    obtain ⟨C, hc, hsub⟩ := extension f hf
    exact face_linear hsub (walls C hc)
  · intro f hf
    obtain ⟨C, hc, hsub⟩ := extension f hf
    exact face_dimension hc hsub (walls C hc)

namespace F9.CoxeterMatrix

section

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • geometricForm M (Finsupp.single i 1))

theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F2.CoxGeom.CoxeterMatrix.isLiftable_geometricReflection M

end

end F9.CoxeterMatrix

namespace F9.CoxeterSystem

section

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end

end F9.CoxeterSystem

namespace F9

section

attribute [local instance high] Finset.decidableDforallFinset

variable {B : Type*} {W : Type*} [Group W]

variable {M : CoxeterMatrix B}

export _root_.F26 (longest)

end

end F9

namespace F9

section

attribute [local instance high] Finset.decidableDforallFinset

export _root_.F9 (altProd)

end

end F9

namespace F9

section

attribute [local instance high] Finset.decidableDforallFinset

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

export _root_.F9 (positiveRoots)

export _root_.F26 (IsIrreducible)

end

end F9

namespace F7

section

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {B : Type*} {W : Type*} [Group W]

variable {M : CoxeterMatrix B}

export _root_.F26 (longest)

end

end F7

namespace F7

section

open F1

attribute [local instance high] Finset.decidableDforallFinset

export _root_.F9 (altProd)

end

end F7

namespace F2.CoxParabolic

section

variable {B N : Type*} [Monoid N]

theorem prod_map_alternatingWord (f : B → N) (i i' : B) (m : ℕ) :
    ((CoxeterSystem.alternatingWord i i' m).map f).prod
      = (if Even m then 1 else f i') * (f i * f i') ^ (m / 2) := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ', List.map_cons, List.prod_cons, ih]
    by_cases hm : Even m
    · have h₁ : ¬ Even (m + 1) := by simp [hm, parity_simps]
      have h₂ : (m + 1) / 2 = m / 2 := Nat.succ_div_of_not_dvd <| by rwa [← even_iff_two_dvd]
      simp [hm, h₁, h₂]
    · have h₁ : Even (m + 1) := by simp [hm, parity_simps]
      have h₂ : (m + 1) / 2 = m / 2 + 1 := Nat.succ_div_of_dvd h₁.two_dvd
      simp [hm, h₁, h₂, ← pow_succ', ← mul_assoc]

private theorem alternatingWord_two_mul_succ (i i' : B) (m : ℕ) :
    CoxeterSystem.alternatingWord i i' (2 * (m + 1))
      = i :: i' :: CoxeterSystem.alternatingWord i i' (2 * m) := by
  have h : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  rw [h, CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
  simp

private theorem alternatingWord_two_mul_succ' (i i' : B) (m : ℕ) :
    CoxeterSystem.alternatingWord i i' (2 * (m + 1))
      = CoxeterSystem.alternatingWord i i' (2 * m) ++ [i, i'] := by
  have h : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  rw [h, CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ]
  simp

theorem reverse_alternatingWord_two_mul (i i' : B) (m : ℕ) :
    (CoxeterSystem.alternatingWord i i' (2 * m)).reverse
      = CoxeterSystem.alternatingWord i' i (2 * m) := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [alternatingWord_two_mul_succ' i i' m, alternatingWord_two_mul_succ i' i m]
    simp [ih]

end

end F2.CoxParabolic

namespace F2.CoxParabolic

section

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "ℓ " => cs.length

local prefix:100 "π " => cs.wordProd

local prefix:100 "ris " => cs.rightInvSeq

local prefix:100 "lis " => cs.leftInvSeq

theorem simple_conj_conj (i : B) (w : W) :
    cs.simple i * (cs.simple i * w * cs.simple i) * cs.simple i = w := by
  rw [mul_assoc (cs.simple i) w, cs.simple_mul_simple_cancel_left,
    cs.simple_mul_simple_cancel_right]

theorem simple_conj_eq_simple_iff (i : B) (w : W) :
    cs.simple i * w * cs.simple i = cs.simple i ↔ w = cs.simple i := by
  constructor
  · intro h
    have h' := congrArg (fun x ↦ cs.simple i * x * cs.simple i) h
    simpa [simple_conj_conj cs i w, cs.simple_mul_simple_self i] using h'
  · rintro rfl
    rw [cs.simple_mul_simple_self, one_mul]

theorem leftInvSeq_alternatingWord_two_mul (i i' : B) {m : ℕ}
    (hm : (cs.simple i * cs.simple i') ^ m = 1) :
    lis (CoxeterSystem.alternatingWord i' i (2 * m))
      = ((List.range m).map fun k ↦ cs.simple i' * (cs.simple i * cs.simple i') ^ k)
        ++ ((List.range m).map fun k ↦ cs.simple i' * (cs.simple i * cs.simple i') ^ k) := by
  have hlen : (lis (CoxeterSystem.alternatingWord i' i (2 * m))).length = 2 * m := by
    rw [cs.length_leftInvSeq, CoxeterSystem.length_alternatingWord]
  have hentry : ∀ n : ℕ, π (CoxeterSystem.alternatingWord i i' (2 * n + 1))
      = cs.simple i' * (cs.simple i * cs.simple i') ^ n := by
    intro n
    have hodd : ¬ Even (2 * n + 1) := by simp
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [cs.prod_alternatingWord_eq_mul_pow]
    simp [hodd, hdiv]
  refine List.ext_getElem (by rw [hlen]; simp; omega) fun k h₁ h₂ ↦ ?_
  rw [hlen] at h₁
  rw [cs.getElem_leftInvSeq_alternatingWord i' i m k h₁, hentry k]
  rcases lt_or_ge k m with hk | hk
  · rw [List.getElem_append_left (by simpa using hk)]
    simp
  · have hk' : k = (k - m) + m := by omega
    have hpow : (cs.simple i * cs.simple i') ^ (k - m) = (cs.simple i * cs.simple i') ^ k := by
      conv_rhs => rw [hk']
      rw [pow_add, hm, mul_one]
    rw [List.getElem_append_right (by simpa using hk)]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    rw [hpow]

end

end F2.CoxParabolic

namespace F2.CoxParabolic

section

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "ℓ " => cs.length

local prefix:100 "π " => cs.wordProd

local prefix:100 "ris " => cs.rightInvSeq

local prefix:100 "lis " => cs.leftInvSeq

variable [DecidableEq W]

def reflectionSwapFun (i : B) (p : W × ZMod 2) : W × ZMod 2 :=
  (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)

theorem reflectionSwapFun_involutive (i : B) :
    Function.Involutive (reflectionSwapFun cs i) := by
  rintro ⟨w, e⟩
  have hz : ∀ e x : ZMod 2, e + x + x = e := by decide
  simp only [reflectionSwapFun, simple_conj_eq_simple_iff cs i w, simple_conj_conj cs i w,
    Prod.mk.injEq, true_and]
  exact hz _ _

def reflectionSwap (i : B) : Equiv.Perm (W × ZMod 2) :=
  (reflectionSwapFun_involutive cs i).toPerm _

theorem reflectionSwap_apply (i : B) (p : W × ZMod 2) :
    reflectionSwap cs i p
      = (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0) := (rfl)

theorem prod_map_reflectionSwap_apply (ω : List B) (w : W) (e : ZMod 2) :
    (ω.map (reflectionSwap cs)).prod (w, e)
      = (π ω * w * (π ω)⁻¹, e + (((ris ω).count w : ℕ) : ZMod 2)) := by
  induction ω generalizing w e with
  | nil => simp
  | cons i ω ih =>
    have hris : ris (i :: ω) = ((π ω)⁻¹ * cs.simple i * π ω) :: ris ω := by
      simp [CoxeterSystem.rightInvSeq]
    have hiff : (π ω * w * (π ω)⁻¹ = cs.simple i) ↔ ((π ω)⁻¹ * cs.simple i * π ω = w) := by
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [← h]; group
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, reflectionSwap_apply, hris]
    refine Prod.ext ?_ ?_
    · simp only [cs.wordProd_cons, mul_inv_rev, cs.inv_simple]
      group
    · simp only [List.count_cons, beq_iff_eq, Nat.cast_add,
        apply_ite ((↑) : ℕ → ZMod 2), Nat.cast_one, Nat.cast_zero, hiff]
      ring

theorem isLiftable_reflectionSwap : M.IsLiftable (reflectionSwap cs) := by
  intro i i'
  have hm : (cs.simple i * cs.simple i') ^ M i i' = 1 := cs.simple_mul_simple_pow i i'
  have hprod : ((CoxeterSystem.alternatingWord i i' (2 * M i i')).map
      (reflectionSwap cs)).prod = (reflectionSwap cs i * reflectionSwap cs i') ^ M i i' := by
    simp [prod_map_alternatingWord]
  have hword : π (CoxeterSystem.alternatingWord i i' (2 * M i i')) = 1 := by
    rw [CoxeterSystem.wordProd]
    simp [prod_map_alternatingWord, hm]
  have hseq : ris (CoxeterSystem.alternatingWord i i' (2 * M i i'))
      = (lis (CoxeterSystem.alternatingWord i' i (2 * M i i'))).reverse := by
    rw [← cs.rightInvSeq_reverse, reverse_alternatingWord_two_mul]
  refine Equiv.ext fun p ↦ ?_
  obtain ⟨w, e⟩ := p
  rw [← hprod, prod_map_reflectionSwap_apply, hword, hseq, List.count_reverse,
    leftInvSeq_alternatingWord_two_mul cs i i' hm, List.count_append, Nat.cast_add,
    CharTwo.add_self_eq_zero]
  simp

noncomputable def reflectionSwapHom : W →* Equiv.Perm (W × ZMod 2) :=
  cs.lift ⟨reflectionSwap cs, isLiftable_reflectionSwap cs⟩

noncomputable def reflectionParity (v t : W) : ZMod 2 :=
  (reflectionSwapHom cs v (t, 0)).2

theorem reflectionSwapHom_wordProd (ω : List B) :
    reflectionSwapHom cs (π ω) = (ω.map (reflectionSwap cs)).prod := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ cs.lift_apply_simple _ i)

theorem reflectionParity_wordProd (ω : List B) (t : W) :
    reflectionParity cs (π ω) t = (((ris ω).count t : ℕ) : ZMod 2) := by
  simp only [reflectionParity, reflectionSwapHom_wordProd, prod_map_reflectionSwap_apply]
  simp

theorem reflectionSwapHom_apply (v : W) (p : W × ZMod 2) :
    reflectionSwapHom cs v p = (v * p.1 * v⁻¹, p.2 + reflectionParity cs v p.1) := by
  obtain ⟨w, e⟩ := p
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced v
  simp only [reflectionParity, reflectionSwapHom_wordProd, prod_map_reflectionSwap_apply]
  simp

theorem reflectionParity_one (t : W) : reflectionParity cs 1 t = 0 := by
  simp [reflectionParity]

theorem reflectionParity_mul (u v t : W) :
    reflectionParity cs (u * v) t
      = reflectionParity cs u (v * t * v⁻¹) + reflectionParity cs v t := by
  have h : reflectionSwapHom cs (u * v) (t, 0)
      = reflectionSwapHom cs u (reflectionSwapHom cs v (t, 0)) := by
    rw [map_mul, Equiv.Perm.mul_apply]
  have h2 := congrArg Prod.snd h
  rw [reflectionSwapHom_apply cs (u * v) (t, 0), reflectionSwapHom_apply cs v (t, 0),
    reflectionSwapHom_apply cs u] at h2
  simpa [add_comm] using h2

theorem reflectionParity_inv (v t : W) :
    reflectionParity cs v⁻¹ (v * t * v⁻¹) = reflectionParity cs v t := by
  have h : reflectionParity cs (v⁻¹ * v) t = 0 := by rw [inv_mul_cancel, reflectionParity_one]
  rw [reflectionParity_mul] at h
  have h2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact h2 _ _ h

theorem reflectionParity_simple_self (i : B) :
    reflectionParity cs (cs.simple i) (cs.simple i) = 1 := by
  rw [reflectionParity, reflectionSwapHom, cs.lift_apply_simple, reflectionSwap_apply]
  simp

theorem reflectionParity_self_of_isReflection {t : W} (ht : cs.IsReflection t) :
    reflectionParity cs t t = 1 := by
  obtain ⟨v, i, rfl⟩ := ht
  have hsplit : v * (cs.simple i * v⁻¹) = v * cs.simple i * v⁻¹ := by group
  have hconj : cs.simple i * v⁻¹ * (v * cs.simple i * v⁻¹) * (cs.simple i * v⁻¹)⁻¹
      = cs.simple i := by group
  have hconj' : v⁻¹ * (v * cs.simple i * v⁻¹) * v⁻¹⁻¹ = cs.simple i := by group
  have key1 := reflectionParity_mul cs v (cs.simple i * v⁻¹) (v * cs.simple i * v⁻¹)
  rw [hsplit, hconj] at key1
  have key2 := reflectionParity_mul cs (cs.simple i) v⁻¹ (v * cs.simple i * v⁻¹)
  rw [hconj', reflectionParity_simple_self, reflectionParity_inv] at key2
  rw [key1, key2]
  generalize reflectionParity cs v (cs.simple i) = x
  revert x
  decide

theorem isRightInversion_of_reflectionParity {v t : W}
    (h : reflectionParity cs v t = 1) : cs.IsRightInversion v t := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced v
  rw [reflectionParity_wordProd] at h
  refine cs.isRightInversion_of_mem_rightInvSeq hω ?_
  by_contra hmem
  rw [List.count_eq_zero.mpr hmem, Nat.cast_zero] at h
  exact zero_ne_one h

theorem reflectionParity_of_isRightInversion {v t : W}
    (h : cs.IsRightInversion v t) : reflectionParity cs v t = 1 := by
  by_contra hne
  have h0 : reflectionParity cs v t = 0 := by
    revert hne
    generalize reflectionParity cs v t = x
    revert x
    decide
  have he : t * t * t⁻¹ = t := by rw [h.1.mul_self, one_mul, h.1.inv]
  have hvt : reflectionParity cs (v * t) t = 1 := by
    rw [reflectionParity_mul, he, h0, reflectionParity_self_of_isReflection cs h.1, zero_add]
  exact h.1.not_isRightInversion_mul_left_iff.mpr h (isRightInversion_of_reflectionParity cs hvt)

end

end F2.CoxParabolic

namespace F2.CoxParabolic

section

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "ℓ " => cs.length

local prefix:100 "π " => cs.wordProd

local prefix:100 "ris " => cs.rightInvSeq

local prefix:100 "lis " => cs.leftInvSeq

theorem mem_rightInvSeq_of_isRightInversion (ω : List B) {t : W}
    (ht : cs.IsRightInversion (π ω) t) : t ∈ ris ω := by
  classical
  by_contra hmem
  have hp := reflectionParity_of_isRightInversion cs ht
  rw [reflectionParity_wordProd, List.count_eq_zero.mpr hmem, Nat.cast_zero] at hp
  exact zero_ne_one hp

@[simp]
theorem mem_rightInvSeq_iff_isRightInversion {ω : List B} (hω : cs.IsReduced ω) {t : W} :
    t ∈ ris ω ↔ cs.IsRightInversion (π ω) t :=
  ⟨cs.isRightInversion_of_mem_rightInvSeq hω, mem_rightInvSeq_of_isRightInversion cs ω⟩

theorem strongExchange_right {ω : List B} {t : W} (ht : cs.IsRightInversion (π ω) t) :
    ∃ j < ω.length, π ω * t = π (ω.eraseIdx j) := by
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (mem_rightInvSeq_of_isRightInversion cs ω ht)
  rw [cs.length_rightInvSeq] at hj
  refine ⟨j, hj, ?_⟩
  rw [← hjt, ← List.getD_eq_getElem (ris ω) 1 (by rw [cs.length_rightInvSeq]; exact hj),
    cs.wordProd_mul_getD_rightInvSeq]

theorem exchangeCondition_right {ω : List B} (hω : cs.IsReduced ω) {i : B}
    (hi : cs.IsRightDescent (π ω) i) :
    ∃ j < ω.length, π ω * cs.simple i = π (ω.eraseIdx j) ∧ cs.IsReduced (ω.eraseIdx j) := by
  obtain ⟨j, hj, hje⟩ :=
    strongExchange_right cs ((cs.isRightInversion_simple_iff_isRightDescent _ i).mpr hi)
  refine ⟨j, hj, hje, ?_⟩
  have hlen : (ω.eraseIdx j).length + 1 = ω.length := List.length_eraseIdx_add_one hj
  have hl : ℓ (π (ω.eraseIdx j)) + 1 = ω.length := by
    rw [← hje, cs.isRightDescent_iff.mp hi, hω.eq]
  exact show ℓ (π (ω.eraseIdx j)) = (ω.eraseIdx j).length from by omega

theorem deletionCondition {ω : List B} (hω : ¬ cs.IsReduced ω) :
    ∃ j k, j < k ∧ k < ω.length ∧ π ω = π ((ω.eraseIdx k).eraseIdx j) := by
  classical
  have hex : ∃ k, ¬ cs.IsReduced (List.take (k + 1) ω) :=
    ⟨ω.length, by rwa [List.take_of_length_le (by omega)]⟩
  set k := Nat.find hex
  have hk : ¬ cs.IsReduced (List.take (k + 1) ω) := Nat.find_spec hex
  have hred : cs.IsReduced (List.take k ω) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]
      simp [CoxeterSystem.IsReduced]
    · have h := Nat.find_min hex (m := k - 1) (by omega)
      have hk1 : k - 1 + 1 = k := by omega
      rw [not_not, hk1] at h
      exact h
  have hklt : k < ω.length := by
    by_contra hcon
    rw [List.take_of_length_le (by omega)] at hred
    exact hω hred
  have hlenk : (List.take k ω).length = k := by rw [List.length_take]; omega
  have hlen1 : (List.take (k + 1) ω).length = k + 1 := by rw [List.length_take]; omega
  have hprod : π (List.take (k + 1) ω) = π (List.take k ω) * cs.simple ω[k] := by
    rw [← List.take_concat_get hklt, List.concat_eq_append, cs.wordProd_append,
      cs.wordProd_singleton]
  have hdesc : cs.IsRightDescent (π (List.take k ω)) ω[k] := by
    by_contra hcon
    rw [cs.not_isRightDescent_iff] at hcon
    exact hk (show ℓ (π (List.take (k + 1) ω)) = (List.take (k + 1) ω).length from by
      rw [hprod, hcon, hred.eq, hlenk, hlen1])
  obtain ⟨j, hj, hje, -⟩ := exchangeCondition_right cs hred hdesc
  rw [hlenk] at hj
  refine ⟨j, k, hj, hklt, ?_⟩
  have hera : (ω.eraseIdx k).eraseIdx j
      = ((List.take k ω).eraseIdx j) ++ List.drop (k + 1) ω := by
    rw [List.eraseIdx_eq_take_drop_succ ω k,
      List.eraseIdx_append_of_lt_length (by rw [hlenk]; exact hj)]
  rw [hera, cs.wordProd_append, ← hje, ← hprod, ← cs.wordProd_append, List.take_append_drop]

theorem exists_isReduced_sublist (ω : List B) :
    ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ π σ = π ω := by
  suffices H : ∀ n : ℕ, ∀ ω : List B, ω.length ≤ n →
      ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ π σ = π ω from H ω.length ω le_rfl
  intro n
  induction n with
  | zero =>
    intro ω hω
    obtain rfl : ω = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hω)
    exact ⟨[], List.Sublist.refl [], by simp [CoxeterSystem.IsReduced], rfl⟩
  | succ n ih =>
    intro ω hω
    by_cases hred : cs.IsReduced ω
    · exact ⟨ω, List.Sublist.refl ω, hred, rfl⟩
    obtain ⟨j, k, -, hk, hprod⟩ := deletionCondition cs hred
    have hlen : ((ω.eraseIdx k).eraseIdx j).length ≤ n := by
      have h₁ := (List.eraseIdx_sublist (ω.eraseIdx k) j).length_le
      have h₂ := List.length_eraseIdx_add_one hk
      omega
    obtain ⟨σ, hσ, hσred, hσprod⟩ := ih ((ω.eraseIdx k).eraseIdx j) hlen
    exact ⟨σ, hσ.trans ((List.eraseIdx_sublist (ω.eraseIdx k) j).trans
      (List.eraseIdx_sublist ω k)), hσred, by rw [hσprod, ← hprod]⟩

end

end F2.CoxParabolic

namespace F2.CoxParabolic

section

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "s " => cs.simple

local prefix:100 "π " => cs.wordProd

local prefix:100 "ℓ " => cs.length

def parabolic (J : Set B) : Subgroup W := Subgroup.closure (cs.simple '' J)

theorem simple_mem_parabolic {J : Set B} {i : B} (hi : i ∈ J) : s i ∈ parabolic cs J :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

@[simp]
theorem parabolic_empty : parabolic cs (∅ : Set B) = ⊥ := by
  rw [parabolic, Set.image_empty, Subgroup.closure_empty]

theorem wordProd_mem_parabolic {J : Set B} {ω : List B} (hω : ∀ i ∈ ω, i ∈ J) :
    π ω ∈ parabolic cs J := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    rw [cs.wordProd_cons]
    exact mul_mem (simple_mem_parabolic cs (hω a (by simp)))
      (ih fun i hi => hω i (List.mem_cons_of_mem a hi))

@[simp]
theorem parabolic_univ : parabolic cs (Set.univ : Set B) = ⊤ := by
  refine le_antisymm le_top fun w _ => ?_
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  exact wordProd_mem_parabolic cs fun i _ => Set.mem_univ i

theorem exists_wordProd_eq_of_mem_parabolic {J : Set B} {w : W} (hw : w ∈ parabolic cs J) :
    ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ π ω = w := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], by simpa using hi, cs.wordProd_singleton i⟩
  | one => exact ⟨[], by simp, cs.wordProd_nil⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨ω₁, h₁, rfl⟩ := ihx
    obtain ⟨ω₂, h₂, rfl⟩ := ihy
    refine ⟨ω₁ ++ ω₂, fun i hi => ?_, cs.wordProd_append ω₁ ω₂⟩
    rcases List.mem_append.mp hi with hi | hi
    exacts [h₁ i hi, h₂ i hi]
  | inv x _ ih =>
    obtain ⟨ω, h, rfl⟩ := ih
    exact ⟨ω.reverse, fun i hi => h i (by simpa using hi), cs.wordProd_reverse ω⟩

theorem exists_isReduced_wordProd_eq_of_mem_parabolic {J : Set B} {w : W}
    (hw : w ∈ parabolic cs J) :
    ∃ ω : List B, cs.IsReduced ω ∧ (∀ i ∈ ω, i ∈ J) ∧ π ω = w := by
  obtain ⟨ω, hωJ, rfl⟩ := exists_wordProd_eq_of_mem_parabolic cs hw
  obtain ⟨σ, hsub, hred, hprod⟩ := exists_isReduced_sublist cs ω
  exact ⟨σ, hred, fun i hi => hωJ i (hsub.subset hi), hprod⟩

theorem exists_rightDescent_mem_of_mem_parabolic_of_ne_one {J : Set B} {v : W}
    (hv : v ∈ parabolic cs J) (hv₁ : v ≠ 1) : ∃ i ∈ J, cs.IsRightDescent v i := by
  obtain ⟨ω, hred, hωJ, rfl⟩ := exists_isReduced_wordProd_eq_of_mem_parabolic cs hv
  obtain rfl | ⟨ω', i, rfl⟩ := List.eq_nil_or_concat' ω
  · exact absurd cs.wordProd_nil hv₁
  refine ⟨i, hωJ i (by simp), ?_⟩
  rw [IsRightDescent, hred.eq, cs.wordProd_append, cs.wordProd_singleton,
    cs.simple_mul_simple_cancel_right, List.length_append, List.length_singleton]
  exact Nat.lt_succ_of_le (cs.length_wordProd_le ω')

def IsMinimalCosetRep (J : Set B) (u : W) : Prop := ∀ v ∈ parabolic cs J, ℓ u ≤ ℓ (u * v)

theorem exists_isMinimalCosetRep (J : Set B) (w : W) :
    ∃ v ∈ parabolic cs J, IsMinimalCosetRep cs J (w * v) := by
  classical
  have hex : ∃ n : ℕ, ∃ v, v ∈ parabolic cs J ∧ ℓ (w * v) = n :=
    ⟨ℓ (w * 1), 1, one_mem _, rfl⟩
  obtain ⟨v₀, hv₀mem, hv₀⟩ := Nat.find_spec hex
  refine ⟨v₀, hv₀mem, fun v hv => ?_⟩
  rw [hv₀, mul_assoc]
  exact Nat.find_le ⟨v₀ * v, mul_mem hv₀mem hv, rfl⟩

private theorem not_isRightDescent_mul_of_isMinimalCosetRep_aux {J : Set B} {u : W}
    (hu : IsMinimalCosetRep cs J u) {v : W} (hv : v ∈ parabolic cs J) (huv : ℓ (u * v) = ℓ u + ℓ v)
    {i : B} (hi : s i ∈ parabolic cs J) (hvi : ¬ cs.IsRightDescent v i) :
    ¬ cs.IsRightDescent (u * v) i := by
  intro hdesc
  obtain ⟨α, hαred, rfl⟩ := cs.exists_isReduced u
  obtain ⟨ω, hωred, rfl⟩ := cs.exists_isReduced v
  rw [← cs.wordProd_append] at huv hdesc
  have hcat : cs.IsReduced (α ++ ω) :=
    show ℓ (π (α ++ ω)) = (α ++ ω).length by rw [huv, hαred.eq, hωred.eq, List.length_append]
  obtain ⟨k, hk, hke, -⟩ := exchangeCondition_right cs hcat hdesc
  rw [List.length_append] at hk
  rcases Nat.lt_or_ge k α.length with hkα | hkα
  ·
    rw [List.eraseIdx_append_of_lt_length hkα, cs.wordProd_append, cs.wordProd_append] at hke
    have hmin := hu _ (mul_mem (mul_mem hv hi) (inv_mem hv))
    rw [← mul_assoc, ← mul_assoc, hke, mul_inv_cancel_right, hαred.eq] at hmin
    have := cs.length_wordProd_le (α.eraseIdx k)
    have := List.length_eraseIdx_add_one hkα
    omega
  ·
    rw [List.eraseIdx_append_of_length_le hkα, cs.wordProd_append, cs.wordProd_append,
      mul_assoc] at hke
    have hle := cs.length_wordProd_le (ω.eraseIdx (k - α.length))
    rw [← mul_left_cancel hke, cs.not_isRightDescent_iff.mp hvi, hωred.eq] at hle
    have := List.length_eraseIdx_add_one (by omega : k - α.length < ω.length)
    omega

theorem length_mul_of_isMinimalCosetRep {J : Set B} {u : W} (hu : IsMinimalCosetRep cs J u)
    {v : W} (hv : v ∈ parabolic cs J) : ℓ (u * v) = ℓ u + ℓ v := by
  obtain ⟨n, hn⟩ : ∃ n, ℓ v = n := ⟨_, rfl⟩
  induction n generalizing v with
  | zero => simp [cs.length_eq_zero_iff.mp hn]
  | succ n ih =>
    obtain ⟨j, hj, hdesc⟩ := exists_rightDescent_mem_of_mem_parabolic_of_ne_one cs hv fun h => by
      simp [h] at hn
    have hlen := cs.isRightDescent_iff.mp hdesc
    have hvj : v * s j ∈ parabolic cs J := mul_mem hv (simple_mem_parabolic cs hj)
    have hIH := ih hvj (by omega)
    have h := cs.not_isRightDescent_iff.mp <|
      not_isRightDescent_mul_of_isMinimalCosetRep_aux cs hu hvj hIH (simple_mem_parabolic cs hj)
        (cs.isRightDescent_iff_not_isRightDescent_mul.mp hdesc)
    rw [hIH, ← mul_assoc, cs.simple_mul_simple_cancel_right] at h
    omega

@[simp]
theorem isMinimalCosetRep_iff {J : Set B} {u : W} :
    IsMinimalCosetRep cs J u ↔ ∀ i ∈ J, ¬ cs.IsRightDescent u i := by
  refine ⟨fun hu i hi hdesc => (hu _ (simple_mem_parabolic cs hi)).not_gt ?_, fun hu => ?_⟩
  · rwa [IsRightDescent] at hdesc
  obtain ⟨v₀, hv₀, hmin⟩ := exists_isMinimalCosetRep cs J u
  obtain ⟨m, y, hy, hm, rfl⟩ : ∃ m y, y ∈ parabolic cs J ∧ IsMinimalCosetRep cs J m ∧ u = m * y :=
    ⟨u * v₀, v₀⁻¹, inv_mem hv₀, hmin, (mul_inv_cancel_right u v₀).symm⟩
  rcases eq_or_ne y 1 with rfl | hy₁
  · rwa [mul_one]
  obtain ⟨i, hiJ, hdesc⟩ := exists_rightDescent_mem_of_mem_parabolic_of_ne_one cs hy hy₁
  refine absurd (cs.isRightDescent_iff.mpr ?_) (hu i hiJ)
  rw [mul_assoc, length_mul_of_isMinimalCosetRep cs hm (mul_mem hy (simple_mem_parabolic cs hiJ)),
    length_mul_of_isMinimalCosetRep cs hm hy, ← cs.isRightDescent_iff.mp hdesc, add_assoc]

end

end F2.CoxParabolic

namespace F8.CoxeterMatrix

section

open F1

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • geometricForm M (Finsupp.single i 1))

theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F2.CoxGeom.CoxeterMatrix.isLiftable_geometricReflection M

end

end F8.CoxeterMatrix

namespace F8.CoxeterSystem

section

open F1

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end

end F8.CoxeterSystem

namespace F8

section

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

export _root_.F9 (positiveRoots)

end

end F8

namespace F8

section

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {B : Type*}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end

end F8

namespace F8

section

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def PDFacts (M : CoxeterMatrix B) : Prop :=
  ∀ v : B →₀ ℝ, v ≠ 0 → 0 < CoxeterMatrix.geometricForm M v v

end

end F8

namespace F8.Bridge

section

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_comm M u v

theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i

theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F2.CoxGeom.CoxeterMatrix.geometricReflection_apply M i v

theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple cs i

theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  rw [geometricRepresentation_simple, geometricReflection_apply]

theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i := by
  rw [geometricRepresentation_simple_apply, geometricForm_simpleRoot_self]
  module

theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F2.CoxGeom.CoxeterSystem.geometricForm_geometricRepresentation cs w u v

theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) := by
  rw [map_mul, Module.End.mul_apply]

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v := by
  rw [map_one, Module.End.one_apply]

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v := by
  rw [← geometricRepresentation_mul_apply, inv_mul_cancel, geometricRepresentation_one_apply]

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v := by
  rw [← geometricRepresentation_mul_apply, mul_inv_cancel, geometricRepresentation_one_apply]

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := by
  intro h
  have := congrArg (fun v : B →₀ ℝ => v i) h
  simp [simpleRoot] at this

theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hβ
  intro h
  apply simpleRoot_ne_zero i
  have := congrArg (CoxeterSystem.geometricRepresentation cs w⁻¹) h
  rwa [geometricRepresentation_inv_apply_apply, map_zero] at this

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F2.CoxGeom.CoxeterSystem.simple_injective cs

theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  Finite.of_injective cs.simple (simple_injective cs)

end

end F8.Bridge

namespace F8.PD

section

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Real

theorem bilin_expand [Fintype B] (β : LinearMap.BilinForm ℝ (B →₀ ℝ)) (v y : B →₀ ℝ) :
    β v y = ∑ a : B, v a * β (simpleRoot a) y := by
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

end

end F8.PD

namespace F8.PD

section

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Real

variable [Fintype W] [Fintype B]

noncomputable def invForm (cs : CoxeterSystem M W) : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  ∑ w : W, ∑ k : B, (LinearMap.mul ℝ ℝ).compl₁₂
    ((Finsupp.lapply k).comp (CoxeterSystem.geometricRepresentation cs w))
    ((Finsupp.lapply k).comp (CoxeterSystem.geometricRepresentation cs w))

theorem invForm_apply (cs : CoxeterSystem M W) (u v : B →₀ ℝ) :
    invForm cs u v = ∑ w : W, ∑ k : B,
      CoxeterSystem.geometricRepresentation cs w u k *
        CoxeterSystem.geometricRepresentation cs w v k := by
  simp only [invForm, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.coe_comp, Function.comp_apply, Finsupp.lapply_apply]

theorem invForm_comm (cs : CoxeterSystem M W) (u v : B →₀ ℝ) :
    invForm cs u v = invForm cs v u := by
  rw [invForm_apply, invForm_apply]
  simp_rw [mul_comm]

theorem invForm_self_pos (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < invForm cs v v := by
  rw [invForm_apply]
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Finsupp.ext h)
  have hterm : ∀ (w : W) (a : B), 0 ≤ CoxeterSystem.geometricRepresentation cs w v a *
      CoxeterSystem.geometricRepresentation cs w v a := fun _ _ => mul_self_nonneg _
  calc (0 : ℝ) < v k * v k := mul_self_pos.mpr hk
    _ = CoxeterSystem.geometricRepresentation cs 1 v k *
          CoxeterSystem.geometricRepresentation cs 1 v k := by
        rw [Bridge.geometricRepresentation_one_apply]
    _ ≤ ∑ a : B, CoxeterSystem.geometricRepresentation cs 1 v a *
          CoxeterSystem.geometricRepresentation cs 1 v a :=
        Finset.single_le_sum (f := fun a => CoxeterSystem.geometricRepresentation cs 1 v a *
          CoxeterSystem.geometricRepresentation cs 1 v a) (fun a _ => hterm 1 a)
          (Finset.mem_univ k)
    _ ≤ ∑ w : W, ∑ a : B, CoxeterSystem.geometricRepresentation cs w v a *
          CoxeterSystem.geometricRepresentation cs w v a :=
        Finset.single_le_sum (f := fun w => ∑ a : B, CoxeterSystem.geometricRepresentation cs w v a *
          CoxeterSystem.geometricRepresentation cs w v a)
          (fun w _ => Finset.sum_nonneg fun a _ => hterm w a) (Finset.mem_univ 1)

theorem invForm_invariant (cs : CoxeterSystem M W) (g : W) (u v : B →₀ ℝ) :
    invForm cs (CoxeterSystem.geometricRepresentation cs g u)
        (CoxeterSystem.geometricRepresentation cs g v) = invForm cs u v := by
  rw [invForm_apply, invForm_apply]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun w => ?_
  simp only [Equiv.coe_mulRight, Bridge.geometricRepresentation_mul_apply]

end

end F8.PD

namespace F8.PD

section

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Real

theorem psd_radical {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : LinearMap.BilinForm ℝ V)
    (hsymm : ∀ x y, φ x y = φ y x) (hpsd : ∀ x, 0 ≤ φ x x) {u : V} (hu : φ u u = 0) (y : V) :
    φ u y = 0 := by
  have h : ∀ t : ℝ, 0 ≤ φ y y * (t * t) + (2 * φ u y) * t + φ u u := by
    intro t
    have hexp : φ (u + t • y) (u + t • y) = φ y y * (t * t) + (2 * φ u y) * t + φ u u := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hsymm y u]
      ring
    rw [← hexp]
    exact hpsd _
  have hd := discrim_le_zero h
  rw [discrim, hu, mul_zero, sub_zero] at hd
  have h2 : (2 * φ u y) ^ 2 = 0 := le_antisymm hd (sq_nonneg _)
  have h3 : 2 * φ u y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h2
  linarith

noncomputable def coordEquiv [Finite B] : (B → ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm

end

end F8.PD

namespace F8.PD

section

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Real

variable [Fintype B]

theorem continuous_quad (β : LinearMap.BilinForm ℝ (B →₀ ℝ)) :
    Continuous fun x : B → ℝ => β (coordEquiv x) (coordEquiv x) := by
  have h : (fun x : B → ℝ => β (coordEquiv x) (coordEquiv x)) =
      fun x => ∑ a : B, x a * ((β (simpleRoot a)).comp (coordEquiv (B := B)).toLinearMap) x := by
    funext x
    rw [bilin_expand β]
    rfl
  rw [h]
  refine continuous_finsetSum _ fun a _ => (continuous_apply a).mul ?_
  change Continuous (fun x : B → ℝ => β (simpleRoot a) (coordEquiv x))
  have he : (fun x : B → ℝ => β (simpleRoot a) (coordEquiv x)) =
      fun x => ∑ b : B, x b * β (simpleRoot a) (simpleRoot b) := by
    funext x
    exact bilin_expand β.flip (coordEquiv x) (simpleRoot a)
  rw [he]
  exact continuous_finsetSum _ fun b _ => (continuous_apply b).mul continuous_const

theorem quad_smul (β : LinearMap.BilinForm ℝ (B →₀ ℝ)) (c : ℝ) (x : B → ℝ) :
    β (coordEquiv (c • x)) (coordEquiv (c • x)) = c * c * β (coordEquiv x) (coordEquiv x) := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

end

end F8.PD

namespace F8.PD

section

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Real

variable [Fintype B]

variable [Fintype W]

theorem exists_min_ratio [Nonempty B] (cs : CoxeterSystem M W) :
    ∃ (lam : ℝ) (u : B →₀ ℝ), u ≠ 0 ∧
      (∀ v : B →₀ ℝ, lam * invForm cs v v ≤ CoxeterMatrix.geometricForm M v v) ∧
      CoxeterMatrix.geometricForm M u u = lam * invForm cs u u := by
  set F : (B → ℝ) → ℝ := fun x =>
    CoxeterMatrix.geometricForm M (coordEquiv x) (coordEquiv x) with hF
  set G : (B → ℝ) → ℝ := fun x => invForm cs (coordEquiv x) (coordEquiv x) with hG
  have hGpos : ∀ x : B → ℝ, x ≠ 0 → 0 < G x := fun x hx =>
    invForm_self_pos cs _ ((LinearEquiv.map_ne_zero_iff coordEquiv).mpr hx)
  have hsph : ∀ x ∈ Metric.sphere (0 : B → ℝ) 1, x ≠ 0 := by
    intro x hx h
    rw [mem_sphere_zero_iff_norm, h, norm_zero] at hx
    exact zero_ne_one hx
  have hK : IsCompact (Metric.sphere (0 : B → ℝ) 1) := isCompact_sphere 0 1
  have hKne : (Metric.sphere (0 : B → ℝ) 1).Nonempty :=
    ⟨fun _ => (1 : ℝ), by simp [mem_sphere_zero_iff_norm]⟩
  have hcont : ContinuousOn (fun x => F x / G x) (Metric.sphere (0 : B → ℝ) 1) :=
    (continuous_quad _).continuousOn.div (continuous_quad _).continuousOn
      fun x hx => (hGpos x (hsph x hx)).ne'
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hcont
  have hx₀ne := hsph x₀ hx₀
  refine ⟨F x₀ / G x₀, coordEquiv x₀, (LinearEquiv.map_ne_zero_iff coordEquiv).mpr hx₀ne,
    fun v => ?_, ?_⟩
  · set x : B → ℝ := (coordEquiv (B := B)).symm v with hx
    have hv : coordEquiv x = v := by rw [hx, LinearEquiv.apply_symm_apply]
    rw [← hv]
    by_cases hx0 : x = 0
    · rw [hx0]
      simp
    have hc : ‖x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx0)
    have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : B → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have h1 := isMinOn_iff.mp hmin _ hy
    simp only [hF, hG, quad_smul] at h1
    rw [mul_div_mul_left _ _ (mul_ne_zero hc hc)] at h1
    exact (le_div_iff₀ (hGpos x hx0)).mp h1
  · exact (div_mul_cancel₀ _ (hGpos x₀ hx₀ne).ne').symm

theorem pd_of_fintype (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v := by
  rcases isEmpty_or_nonempty B with hB | hB
  · exact absurd (Finsupp.ext fun a => isEmptyElim a) hv
  obtain ⟨lam, u, hu0, hle, heq⟩ := exists_min_ratio cs
  let φ : LinearMap.BilinForm ℝ (B →₀ ℝ) := CoxeterMatrix.geometricForm M - lam • invForm cs
  have hφapp : ∀ x y, φ x y =
      CoxeterMatrix.geometricForm M x y - lam * invForm cs x y := fun x y => by
    simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hφsymm : ∀ x y, φ x y = φ y x := by
    intro x y
    rw [hφapp, hφapp, Bridge.geometricForm_comm, invForm_comm]
  have hφpsd : ∀ x, 0 ≤ φ x x := fun x => by
    rw [hφapp]
    linarith [hle x]
  have hφu : φ u u = 0 := by
    rw [hφapp, heq]
    ring
  have hrad : ∀ y, φ u y = 0 := psd_radical φ hφsymm hφpsd hφu
  have hφinv : ∀ (g : W) (x y : B →₀ ℝ), φ (CoxeterSystem.geometricRepresentation cs g x)
      (CoxeterSystem.geometricRepresentation cs g y) = φ x y := by
    intro g x y
    rw [hφapp, hφapp, Bridge.geometricForm_geometricRepresentation, invForm_invariant]
  obtain ⟨i, hi⟩ : ∃ i, CoxeterMatrix.geometricForm M (simpleRoot i) u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply (invForm_self_pos cs u hu0).ne'
    have hfix : ∀ k, CoxeterSystem.geometricRepresentation cs (cs.simple k) u = u := fun k => by
      rw [Bridge.geometricRepresentation_simple_apply, hcon k, mul_zero, zero_smul, sub_zero]
    have hQk : ∀ k, invForm cs u (simpleRoot k) = 0 := by
      intro k
      have h1 := invForm_invariant cs (cs.simple k) u (simpleRoot k)
      rw [hfix k, Bridge.geometricRepresentation_simple_simpleRoot, map_neg] at h1
      linarith
    rw [bilin_expand (invForm cs) u u]
    exact Finset.sum_eq_zero fun a _ => by rw [invForm_comm, hQk, mul_zero]
  have hrad' : ∀ y, φ (CoxeterSystem.geometricRepresentation cs (cs.simple i) u) y = 0 := by
    intro y
    have h1 := hφinv (cs.simple i) u
      (CoxeterSystem.geometricRepresentation cs (cs.simple i)⁻¹ y)
    rw [Bridge.geometricRepresentation_apply_inv_apply] at h1
    rw [h1, hrad]
  have hαrad : φ (simpleRoot i) (simpleRoot i) = 0 := by
    have h1 := hrad (simpleRoot i)
    have h2 := hrad' (simpleRoot i)
    rw [Bridge.geometricRepresentation_simple_apply, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, h1] at h2
    have hc : 2 * CoxeterMatrix.geometricForm M (simpleRoot i) u ≠ 0 :=
      mul_ne_zero two_ne_zero hi
    have h3 : (2 * CoxeterMatrix.geometricForm M (simpleRoot i) u) *
        φ (simpleRoot i) (simpleRoot i) = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left hc
  have hlam : 0 < lam := by
    rw [hφapp, Bridge.geometricForm_simpleRoot_self] at hαrad
    have hQ := invForm_self_pos cs (simpleRoot i) (Bridge.simpleRoot_ne_zero i)
    by_contra h
    push Not at h
    nlinarith
  calc 0 < lam * invForm cs v v := mul_pos hlam (invForm_self_pos cs v hv)
    _ ≤ CoxeterMatrix.geometricForm M v v := hle v

end

end F8.PD

namespace F8.PD

section

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Real

theorem geometricForm_pos' [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v := by
  have : Finite B := Bridge.finite_index cs
  have : Fintype W := Fintype.ofFinite W
  have : Fintype B := Fintype.ofFinite B
  exact pd_of_fintype cs v hv

end

end F8.PD

namespace F8.CH

section

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

theorem eq_zero_of_form_simpleRoot_eq_zero (hPD : PDFacts M) {x : B →₀ ℝ}
    (hx : ∀ j, CoxeterMatrix.geometricForm M (simpleRoot j) x = 0) : x = 0 := by
  by_contra hne
  have hpos := hPD x hne
  rw [form_eq_sum] at hpos
  simp only [hx, mul_zero, Finset.sum_const_zero] at hpos
  exact lt_irrefl _ hpos

noncomputable def coordMap (M : CoxeterMatrix B) : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) :=
  LinearMap.pi fun j => CoxeterMatrix.geometricForm M (simpleRoot j)

theorem coordMap_apply (x : B →₀ ℝ) (j : B) :
    coordMap M x j = CoxeterMatrix.geometricForm M (simpleRoot j) x :=
  rfl

theorem coordMap_injective (hPD : PDFacts M) : Function.Injective (coordMap M) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine eq_zero_of_form_simpleRoot_eq_zero hPD fun j => ?_
  have h := congrFun hx j
  rwa [coordMap_apply, Pi.zero_apply] at h

theorem exists_isFundamentalWeights_aux [Finite B] [DecidableEq B] (hPD : PDFacts M) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω := by
  let e := Finsupp.linearEquivFunOnFinite ℝ ℝ B
  let g : (B → ℝ) →ₗ[ℝ] (B → ℝ) := (coordMap M).comp e.symm.toLinearMap
  have hg : Function.Injective g := by
    intro a b h
    exact e.symm.injective (coordMap_injective hPD h)
  have hs : Function.Surjective g := LinearMap.injective_iff_surjective.1 hg
  refine ⟨fun i => e.symm (Classical.choose (hs fun j => if j = i then 1 else 0)), fun i j => ?_⟩
  have h := congrFun (Classical.choose_spec (hs fun j => if j = i then 1 else 0)) j
  exact h

theorem exists_isFundamentalWeights' [Finite W] [DecidableEq B] (cs : CoxeterSystem M W)
    (hPD : PDFacts M) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω := by
  have := Bridge.finite_index cs
  exact exists_isFundamentalWeights_aux hPD

end

end F8.CH

namespace F8

section

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v := by
  exact PD.geometricForm_pos' cs v hv

theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω := by
  exact CH.exists_isFundamentalWeights' cs (fun v hv => geometricForm_pos cs v hv)

end

end F8

namespace F9.Glue

section

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

@[simp] theorem altProd_zero {G : Type*} [Monoid G] (x y : G) : altProd x y 0 = 1 := rfl

theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F8.Bridge.geometricForm_comm (M := M) u v

theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F8.Bridge.root_ne_zero cs hβ

end

end F9.Glue

namespace F16.Glue

section

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F9.Glue.geometricForm_comm (M := M) u v

theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F9.Glue.root_ne_zero cs hβ

end

end F16.Glue

namespace F20.CoxeterMatrix

section

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

end

end F20.CoxeterMatrix

namespace F20

section

attribute [local instance high] Finset.decidableDforallFinset

variable {B : Type*} {W : Type*} [Group W]

variable {M : CoxeterMatrix B}

export _root_.F26 (longest)

end

end F20

namespace F20

section

attribute [local instance high] Finset.decidableDforallFinset

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

export _root_.F9 (positiveRoots)

export _root_.F26 (IsIrreducible)

end

end F20

namespace F20

section

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

export _root_.F26 (awList)

end

end F20

namespace F32.CoxeterMatrix

section

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

end

end F32.CoxeterMatrix

namespace F19.CoxeterMatrix

section

open Real

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

end

end F19.CoxeterMatrix

namespace F19

section

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

export _root_.F9 (positiveRoots)

end

end F19

namespace F26.CoxeterMatrix

section

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

end

end F26.CoxeterMatrix

namespace F26

section

attribute [local instance high] Finset.decidableDforallFinset

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

export _root_.F9 (positiveRoots)

export _root_.F26 (IsIrreducible)

end

end F26

namespace F26

section

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

export _root_.F26 (awList)

end

end F26

namespace F26

section

attribute [local instance high] Finset.decidableDforallFinset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

export _root_.F26 (hred)

end

end F26

namespace F24.CoxeterMatrix

section

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

end

end F24.CoxeterMatrix

namespace F24

section

attribute [local instance high] Finset.decidableDforallFinset

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

end

end F24

namespace F24

section

attribute [local instance high] Finset.decidableDforallFinset

variable {B : Type*}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end

end F24

namespace F24.Glue

section

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem exists_isFundamentalWeights [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundamentalWeights M ω :=
  F8.exists_isFundamentalWeights cs

end

end F24.Glue

namespace LD1Aux

section

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

theorem gram_symm (x y : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M x y = F16.CoxeterMatrix.geometricForm M y x := by
  exact F16.Glue.geometricForm_comm x y

theorem gram_diag (i : B) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot i) = 1 := by
  simp [F16.CoxeterMatrix.geometricForm, F16.simpleRoot]

include cs in
open Classical in
theorem weight_spec (i j : B) :
    2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (TWM.fundW M i) =
      if j = i then 1 else 0 := by
  have spec : ∃ x : B →₀ ℝ, ∀ k : B, TWM.corootPair M x k = if k = i then 1 else 0 := by
    obtain ⟨ω, hω⟩ := F24.Glue.exists_isFundamentalWeights cs
    refine ⟨(2 : ℝ)⁻¹ • ω i, fun k => ?_⟩
    unfold TWM.corootPair
    rw [gram_diag, div_one, gram_symm]
    have hk : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) (ω i) =
        if k = i then 1 else 0 := hω i k
    simp [hk]
  have hj := Classical.epsilon_spec spec j
  change TWM.corootPair M (TWM.fundW M i) j = _ at hj
  rw [TWM.corootPair, gram_diag, div_one, gram_symm] at hj
  exact hj

theorem lam_pair (x : B →₀ ℝ) (j : B) :
    2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (TWU.lamV χ x) =
      x j * TWU.epsCol χ j := by
  classical
  rw [TWU.lamV, Finsupp.sum_fintype _ _ (by simp)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  calc
    _ = ∑ i : B, (x i * TWU.epsCol χ i) * (2 * F16.CoxeterMatrix.geometricForm M
          (F16.simpleRoot j) (TWM.fundW M i)) := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp [weight_spec cs]

end

end LD1Aux

namespace P1MKB

section

open F1 _root_.F16 F16 FUSS P1OF

open P1F1 (swapC)

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_filter_any' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p inst s x

theorem swapC_prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (swapC χ).prod b = χ.prod (!b) := by
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapC]
  cases h : χ.colour i <;> cases b <;> simp [h]

open Classical in
theorem RP_eq_Rphi_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : RP χ = Rphi (swapC χ) := by
  funext x
  have h1 : (∃ i, (swapC χ).colour i = false ∧ x = simpleRoot i) ↔ (∃ j, χ.colour j = true ∧ x = simpleRoot j) := by
    simp [swapC]
  have h2 : (∃ i, (swapC χ).colour i = true ∧ x = -simpleRoot i) ↔ (∃ i, χ.colour i = false ∧ x = -simpleRoot i) := by
    simp [swapC]
  unfold RP Rphi
  rw [swapC_prod, swapC_prod]
  by_cases a : ∃ j, χ.colour j = true ∧ x = simpleRoot j
  · rw [if_pos a, if_pos (h1.2 a)]
  · rw [if_neg a, if_neg (fun h => a (h1.1 h))]
    by_cases b : ∃ i, χ.colour i = false ∧ x = -simpleRoot i
    · rw [if_pos b, if_pos (h2.2 b)]
    · rw [if_neg b, if_neg (fun h => b (h2.1 h))]
      rfl

theorem rotP_eq_rotM_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    rotP χ m = rotM (swapC χ) m := by
  funext a
  unfold rotP rotM
  rw [RP_eq_Rphi_swap]

theorem gammaP_eq_gammaM_swap [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    gammaP χ m = gammaM (swapC χ) m := by
  have h : CompatP χ m = CompatM (swapC χ) m := by
    funext a b
    unfold CompatP CompatM
    rw [rotP_eq_rotM_swap]
  ext f
  unfold gammaP gammaM
  rw [mem_filter_any', mem_filter_any', h]

end

end P1MKB

section

open F1 _root_.F16 F16 F18 _root_.HXRF FUSS P1OF

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable {cs : CoxeterSystem M W} (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)

include hirr hm in
theorem cluster_walls (C : Finset ((B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) : WallData χ C := by
  intro k hk
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hirr
  have hCg : C ∈ gammaM Q.chi m := by
    have h := hC.1
    rw [P1MKB.gammaP_eq_gammaM_swap] at h
    exact h
  obtain ⟨hlab, hface⟩ := (HXFUSS.mem_gamma Q m hm).1 hCg
  have hca : ∀ a ∈ C, HXFUSS.Cod Q m a (HXFUSS.code Q m a) := fun a ha => (HXFUSS.mem_labels Q m hm).1 (hlab a ha)
  have hcinj : Set.InjOn (HXFUSS.code Q m) ↑C := by
    intro a ha b hb he
    exact HXFUSS.cod_inj Q m (hca a ha) (by rw [he]; exact hca b hb)
  have hcard : (C.image (HXFUSS.code Q m)).card = Fintype.card Q.B := by
    rw [Finset.card_image_of_injOn hcinj]
    exact hC.2
  have hlam : ∀ (r v : B →₀ ℝ), bf Q r (_root_.HXRF.lam Q v) = -bf Q r (TWU.lamV χ v) := by
    intro r v
    rw [HXFUSS.bf_expand Q r (_root_.HXRF.lam Q v), HXFUSS.bf_expand Q r (TWU.lamV χ v), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := U09b2Aux.lam_pair Q v i
    have h2 : 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i := by
      apply LD1Aux.lam_pair
    have h2' : bf Q (simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i / 2 := by
      change F16.CoxeterMatrix.geometricForm M (simpleRoot i) (TWU.lamV χ v) = _
      linarith
    rw [HXFUSS.bf_comm Q (simpleRoot i), h1, h2']
    have hc : Q.chi.colour i = !χ.colour i := rfl
    rw [hc]
    unfold TWU.epsCol
    cases χ.colour i <;> simp <;> ring
  have hperp : ∀ a ∈ C, ∀ r : B →₀ ℝ,
      (bf Q r (HXFUSS.vec Q m true (HXFUSS.code Q m a)) = 0 ↔ F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0) := by
    intro a ha r
    have hx1 : (HXFUSS.code Q m a).1 = a.1 ∨ (HXFUSS.code Q m a).1 = -a.1 := by
      have hc := hca a ha
      rw [HXFUSS.cod_code Q m hc]
      rcases hc with ⟨_, _, _, hx⟩ | ⟨i, _, ha', hx⟩ | ⟨j, _, ha', hx⟩
      · left; rw [hx]
      · right; rw [hx, ha']; simp
      · right; rw [hx, ha']; simp
    rw [HXFUSS.vec_perp Q m r]
    have hL : bf Q r (HXFUSS.L Q true (HXFUSS.code Q m a).1) = 0 ↔ bf Q r (HXFUSS.L Q true a.1) = 0 := by
      rcases hx1 with h | h
      · rw [h]
      · rw [h, HXFUSS.L_neg Q true, HXFUSS.bf_neg Q, neg_eq_zero]
    rw [hL, HXFUSS.perp_L Q true r a.1, hlam r a.1, neg_eq_zero]
    rfl
  obtain ⟨g, hgpos, hgo, _⟩ := HXFUSS.wall Q m hface (Finset.mem_image_of_mem (HXFUSS.code Q m) hk)
  have hex : ∃ r : B →₀ ℝ, r ∈ positiveRoots cs ∧
      ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0 := by
    refine ⟨g, hgpos, fun a ha hak => (hperp a ha g).1 (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hcinj ha hk h))⟩
  have hspec : wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
      ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0 :=
    Classical.epsilon_spec hex
  refine ⟨hspec.1, hspec.2, fun h0 => ?_⟩
  have hz : wallR cs (lamL χ) C k = 0 := by
    refine HXFUSS.perp_full Q m hface hcard fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    refine (hperp a ha _).2 ?_
    by_cases hak : a = k
    · rw [hak]; exact h0
    · exact hspec.2 a ha hak
  exact F16.Glue.root_ne_zero cs hspec.1.1 hz

include hirr hm in
theorem cluster_extension : ∀ f ∈ gammaP χ m, ∃ C, IsCl χ m C ∧ f ⊆ C := by
  intro f hf
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hirr
  rw [P1MKB.gammaP_eq_gammaM_swap] at hf
  have hf' : f ∈ gammaM Q.chi m := hf
  obtain ⟨hlab, hface⟩ := (HXFUSS.mem_gamma Q m hm).1 hf'
  obtain ⟨C', hC', hC'card, hsub⟩ := HXFUSS.pure Q m hm _ true _ hface rfl
  have hcod : ∀ x ∈ C', HXFUSS.Cod Q m (HXFUSS.icode Q m x) x := fun x hx => HXFUSS.icode_cod Q m (hC'.1 x hx)
  have hci : ∀ x ∈ C', HXFUSS.code Q m (HXFUSS.icode Q m x) = x := fun x hx => HXFUSS.cod_code Q m (hcod x hx)
  have hinj : Set.InjOn (HXFUSS.icode Q m) ↑C' := by
    intro x hx y hy he
    rw [← hci x hx, ← hci y hy, he]
  have himg : (C'.image (HXFUSS.icode Q m)).image (HXFUSS.code Q m) = C' := by
    rw [Finset.image_image]
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rw [Function.comp_apply, hci y hy]
      exact hy
    · intro hx
      exact Finset.mem_image.2 ⟨x, hx, by rw [Function.comp_apply, hci x hx]⟩
  refine ⟨C'.image (HXFUSS.icode Q m), ⟨?_, ?_⟩, ?_⟩
  · rw [P1MKB.gammaP_eq_gammaM_swap]
    show C'.image (HXFUSS.icode Q m) ∈ gammaM Q.chi m
    refine (HXFUSS.mem_gamma Q m hm).2 ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      refine (HXFUSS.mem_labels Q m hm).2 ?_
      rw [hci x hx]
      exact hcod x hx
    · rw [himg]
      exact hC'
  · rw [Finset.card_image_of_injOn hinj]
    exact hC'card
  · intro a ha
    have hca : HXFUSS.Cod Q m a (HXFUSS.code Q m a) := (HXFUSS.mem_labels Q m hm).1 (hlab a ha)
    have hx : HXFUSS.code Q m a ∈ C' := hsub (Finset.mem_image_of_mem _ ha)
    exact Finset.mem_image.2 ⟨_, hx, HXFUSS.cod_icode Q m hca⟩

end

end HXP1L44SAux

theorem P1L44S.unitProof_P1L44S : P1L44S.UNIT_P1L44S := by
  intro B W _ _ M _ _ cs hirr χ m hm
  exact HXP1L44SAux.of_extension_and_walls (HXP1L44SAux.cluster_extension hirr χ m hm)
    (HXP1L44SAux.cluster_walls hirr χ m hm)
