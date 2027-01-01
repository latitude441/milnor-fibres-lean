/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step60.Main
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Basic.Sign.Basic

@[expose] public section

/-!
# The coordinate matrix of two clusters has the quotient of their determinants

HAND PROOF. Let `a` and `a'` be two ordered clusters, and let `G` be the matrix of the coefficients of the roots `a'_j` in the window vectors of `a`,
for the threshold (level of `a'_j`) + 1. `goDet`: `det G · det(a) = det(a')`.
(1) If the two clusters are the same set, the windows for the threshold (level of `a'_j`) + 1 contain `a'_j` itself, so `G` is a permutation matrix
and the formula holds (`self_matrix_det`). (2) Let one root `a_i` be exchanged (`matrix_flip_det`). By `MutRule` the row `i` changes its sign and the
row `k` gets the multiple `m_k` or `m'_k` of the row `i`; which of the two depends on the column. By `SCG` the entries of the row `i` have one sign,
and by `OrdSign` the sign of an entry says which case holds for its column, unless the entry is `0`, when both cases agree. So one choice serves all
columns, and the new matrix is `U G` with a matrix `U` of determinant `-1` (`mutationMatrix_det`). So `det G` changes its sign, and by `FlipDet` so
does `det(a)`. (3) Two clusters are joined by a chain of exchanges (strong connectedness of the cluster complex), so the formula goes from `a'` to `a`
by induction on the chain.
`goSign`: the determinants of clusters are not `0`, because the roots of a cluster span the space, so the sign of `det G` is the product of the signs
of the two determinants.

FIDELITY. This is a support file. It states no printed result of the paper. `SCG`, `OrdSign`, `MutRule`, `FlipDet`, `PartnerGap`, `WindowExpand` and
`ClusterSpans` are explicit hypotheses; other files of the library prove them.
-/

namespace HXT196

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

end Witness

section Chain

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def chainU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))).map (F48.levProd χ C)).prod

end Chain

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def ClusterSpans [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) = ⊤

end Inputs

section Window

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def winLift [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) :
    B →₀ ℝ :=
  if levIdx χ a ≤ θ then a
  else -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) a

noncomputable def elapsed [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) : ℤ :=
  (θ : ℤ) - (if levIdx χ a ≤ θ then (levIdx χ a : ℤ) else (levIdx χ a : ℤ) - ((χ.order : ℤ) + 2))

end Window

section DualRoot

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def levRange [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun l => decide (i < l ∧ l ≤ j))).map (F48.levProd χ C)).prod

/-- (`ρ_a^(θ) = s_(w_n) ⋯ s_(w_(p+1)) w_p`, level form of 2.2).  THE DUAL ROOT of `a ∈ C` in the window
`θ`: for `k_a ≤ θ` (`a` in the window, time `k_a`) the later lifts are the roots of `C` of levels `k_a < l ≤ θ`:
`ρ = U_> a`; for `k_a > θ` (`a` lifted to `-c⁻¹ a`, time `k_a - (h+2)`) the later lifts are `-c⁻¹ e`, `k_e > k_a`, then
all of `U(θ)`: `ρ = U(θ) c⁻¹ Λ_> c (-c⁻¹ a) = -U(θ) c⁻¹ Λ_> a`. -/
noncomputable def dualRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ : ℕ)
    (a : B →₀ ℝ) : B →₀ ℝ :=
  if levIdx χ a ≤ θ then CoxeterSystem.geometricRepresentation cs (levRange χ C (levIdx χ a) θ) a
  else -CoxeterSystem.geometricRepresentation cs
    (chainU χ C θ * (χ.prod true * χ.prod false)⁻¹ * levRange χ C (levIdx χ a) (χ.order + 1)) a

def LevOrth [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ l : ℕ, l ≤ χ.order + 1 → ∀ e ∈ lev χ l, ∀ f ∈ lev χ l, e ≠ f → F16.CoxeterMatrix.geometricForm M e f = 0

end DualRoot

section Inputs7

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def PartnerGap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (a : B →₀ ℝ), a ∈ C → ∀ (a2 : B →₀ ℝ), a2 ∉ C →
    IsCluster χ (insert a2 (C.erase a)) →
    levIdx χ a + 2 ≤ levIdx χ a2 + χ.order + 2 ∧ levIdx χ a2 + 2 ≤ levIdx χ a + χ.order + 2 ∧
      (levIdx χ a + 2 ≤ levIdx χ a2 ∨ levIdx χ a2 + 2 ≤ levIdx χ a)

def OrdSign [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ a2 : B →₀ ℝ, a2 ∉ C → IsCluster χ (insert a2 (C.erase a)) →
    ∀ b ∈ aPos cs, ∀ g : (B →₀ ℝ) → ℝ, b = ∑ e ∈ C, g e • winLift χ (levIdx χ b + 1) e →
      (elapsed χ (levIdx χ b + 1) a < elapsed χ (levIdx χ b + 1) a2 → 0 ≤ g a) ∧
      (elapsed χ (levIdx χ b + 1) a2 < elapsed χ (levIdx χ b + 1) a → g a ≤ 0)

def WindowExpand [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (b : B →₀ ℝ),
    b = ∑ a ∈ C, -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ a)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b))) • winLift χ θ a

/-- (THEOREM SCG).  ROW SIGN COHERENCE: for clusters `C`, `C'` and `a ∈ C`, the window
coordinates at `a` of the roots `b ∈ C'` (each in its own window `levIdx b + 1`) are all `≥ 0` or all `≤ 0`. -/
def SCG [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ C' : Finset (B →₀ ℝ), IsCluster χ C' → ∀ a ∈ C,
    ∀ g : (B →₀ ℝ) → (B →₀ ℝ) → ℝ, (∀ b ∈ C', b = ∑ e ∈ C, g b e • winLift χ (levIdx χ b + 1) e) →
      (∀ b ∈ C', 0 ≤ g b a) ∨ (∀ b ∈ C', g b a ≤ 0)

/-- (`μ^<` and `μ^>`).  THE MUTATION RULE: for a flip `C → C2`, `m` the coordinates
of `a2` over `C` in `a2`'s window and `m'` those of `a` over `C2` in `a`'s window, the coordinates `g`, `g2` of any
almost positive `b` over `C` and over `C2` (in `b`'s window) satisfy `g2 a2 = -g a` and `g2 e = g e + μ e * g a` on
`C - a`, `μ = m` if `a2` is above `a` in `b`'s window, `μ = m'` if below. -/
def MutRule [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ a2 : B →₀ ℝ, a2 ∉ C → IsCluster χ (insert a2 (C.erase a)) →
    ∀ m m' : (B →₀ ℝ) → ℝ, a2 = ∑ e ∈ C, m e • winLift χ (levIdx χ a2 + 1) e →
      a = ∑ e ∈ insert a2 (C.erase a), m' e • winLift χ (levIdx χ a + 1) e →
    ∀ b ∈ aPos cs, ∀ g g2 : (B →₀ ℝ) → ℝ, b = ∑ e ∈ C, g e • winLift χ (levIdx χ b + 1) e →
      b = ∑ e ∈ insert a2 (C.erase a), g2 e • winLift χ (levIdx χ b + 1) e →
      g2 a2 = -g a ∧
        (elapsed χ (levIdx χ b + 1) a2 < elapsed χ (levIdx χ b + 1) a → ∀ e ∈ C.erase a, g2 e = g e + m e * g a) ∧
        (elapsed χ (levIdx χ b + 1) a < elapsed χ (levIdx χ b + 1) a2 → ∀ e ∈ C.erase a, g2 e = g e + m' e * g a)

end Inputs7

section Orient

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- (the exact form of the flip sign: `det R_C2 = -det R_C`).  THE FLIP DETERMINANT. -/
def FlipDet {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ (a : B → B →₀ ℝ) (i : B) (v : B →₀ ℝ), Function.Injective a → v ∉ Set.range a →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image (Function.update a i v)) →
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det (Function.update a i v) =
        -(Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a

def GoSign (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      SignType.sign (Matrix.det G) =
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a) *
          SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a')

def GoDet (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      Matrix.det G * (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a =
        (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a'

end Orient

section GO

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

lemma erase_eq_classical {α : Type*} (d : DecidableEq α) (C : Finset α) (a : α) :
    @Finset.erase α d C a = @Finset.erase α (fun x y => Classical.propDecidable (x = y)) C a := by
  have h : d = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  cases h
  rfl

lemma insert_eq_classical {α : Type*} (d : DecidableEq α) (a : α) (C : Finset α) :
    @insert α (Finset α) (@Finset.instInsert α d) a C =
      @insert α (Finset α) (@Finset.instInsert α (fun x y => Classical.propDecidable (x = y))) a C := by
  have h : d = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  cases h
  rfl

lemma inter_eq_classical {α : Type*} (d : DecidableEq α) (C D : Finset α) :
    @Inter.inter (Finset α) (@Finset.instInter α d) C D =
      @Inter.inter (Finset α) (@Finset.instInter α (fun x y => Classical.propDecidable (x = y))) C D := by
  have h : d = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  cases h
  rfl

lemma gamma_data (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) :
    C ∈ gammaC χ ↔ C ⊆ aPos cs ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Compat χ x y := by
  classical
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]

lemma cluster_card (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) : C.card = Fintype.card B := by
  obtain ⟨_, D, hD, hCD, hn⟩ := F60.gamma_pure cs χ C hC.1
  rw [hC.2 D hD hCD]
  exact hn

lemma cluster_of_card (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (hC : C ∈ gammaC χ) (hn : C.card = Fintype.card B) :
    IsCluster χ C := by
  refine ⟨hC, fun D hD hCD => Finset.eq_of_subset_of_card_le hCD ?_⟩
  rw [hn]
  exact (F60.gamma_pure cs χ D hD).1

lemma image_update_cluster (a : B → B →₀ ℝ) (i : B) (v : B →₀ ℝ)
    (ha : Function.Injective a) :
    Finset.univ.image (Function.update a i v) = insert v ((Finset.univ.image a).erase (a i)) := by
  classical
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · subst j; simp
    · right
      refine ⟨?_, j, ?_⟩
      · simpa only [Function.update_of_ne hj] using (fun he => hj (ha he))
      · simp only [Function.update_of_ne hj]
  · rintro (rfl | ⟨hne, j, rfl⟩)
    · exact ⟨i, by simp⟩
    · exact ⟨j, Function.update_of_ne (fun hj => hne (congrArg a hj)) v a⟩

lemma update_injective (a : B → B →₀ ℝ) (i : B) (v : B →₀ ℝ)
    (ha : Function.Injective a) (hv : v ∉ Set.range a) :
    Function.Injective (Function.update a i v) := by
  intro j k h
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · exact hk.symm
    · rw [Function.update_self, Function.update_of_ne hk] at h
      exact (hv ⟨k, h.symm⟩).elim
  · by_cases hk : k = i
    · subst k
      rw [Function.update_of_ne hj, Function.update_self] at h
      exact (hv ⟨j, h⟩).elim
    · rw [Function.update_of_ne hj, Function.update_of_ne hk] at h
      exact ha h

open Classical in
noncomputable def extendCoeff (a : B → B →₀ ℝ) (g : B → ℝ) (v : B →₀ ℝ) : ℝ :=
  ∑ i, if a i = v then g i else 0

lemma extendCoeff_apply (a : B → B →₀ ℝ) (ha : Function.Injective a) (g : B → ℝ) (i : B) :
    extendCoeff a g (a i) = g i := by
  classical
  simp [extendCoeff, ha.eq_iff]

lemma sum_image_family (a : B → B →₀ ℝ) (ha : Function.Injective a)
    (f : (B →₀ ℝ) → B →₀ ℝ) :
    ∑ e ∈ Finset.univ.image a, f e = ∑ i, f (a i) := by
  classical
  exact Finset.sum_image (fun i _ j _ h => ha h)

noncomputable def canonicalCoeff (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (θ : ℕ) (b e : B →₀ ℝ) : ℝ :=
  -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ e)
    (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)))

lemma window_independent (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWE : WindowExpand cs χ) (a : B → B →₀ ℝ) (ha : Function.Injective a)
    (hC : IsCluster χ (Finset.univ.image a)) (θ : ℕ) :
    LinearIndependent ℝ (fun i => winLift χ θ (a i)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · intro v _
    rw [hWE (Finset.univ.image a) hC θ v, sum_image_family a ha]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · exact (Module.finrank_finsupp_self (R := ℝ)).symm

lemma window_unique (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWE : WindowExpand cs χ) (a : B → B →₀ ℝ) (ha : Function.Injective a)
    (hC : IsCluster χ (Finset.univ.image a)) (θ : ℕ) (g g' : B → ℝ)
    (h : ∑ i, g i • winLift χ θ (a i) = ∑ i, g' i • winLift χ θ (a i)) : g = g' := by
  have hi := (Fintype.linearIndependent_iff.mp (window_independent cs χ hWE a ha hC θ))
  have hz : ∑ i, (g i - g' i) • winLift χ θ (a i) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  funext i
  exact sub_eq_zero.mp (hi _ hz i)

lemma matrix_exists (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hWE : WindowExpand cs χ)
    (a a' : B → B →₀ ℝ) (ha : Function.Injective a)
    (hC : IsCluster χ (Finset.univ.image a)) :
    ∃ G : Matrix B B ℝ, ∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i) := by
  refine ⟨fun i j => canonicalCoeff cs χ (Finset.univ.image a) (levIdx χ (a' j) + 1) (a' j) (a i), ?_⟩
  intro j
  simpa only [canonicalCoeff, sum_image_family a ha] using
    hWE (Finset.univ.image a) hC (levIdx χ (a' j) + 1) (a' j)

lemma det_linear_combination (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ)
    (h : ∀ j, a' j = ∑ i, G i j • a i) :
    Matrix.det G * (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a =
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a' := by
  let b : Module.Basis B ℝ (B →₀ ℝ) := Finsupp.basisSingleOne
  have he : b.toMatrix a' = b.toMatrix a * G := by
    ext i j
    rw [Module.Basis.toMatrix_apply, h j]
    simp [Matrix.mul_apply, Module.Basis.toMatrix_apply, map_sum, map_smul,
      Finsupp.sum_apply, Finsupp.smul_apply, mul_comm]
  change Matrix.det G * b.det a = b.det a'
  rw [b.det_apply, b.det_apply, he, Matrix.det_mul, mul_comm]

lemma self_matrix_det (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hWE : WindowExpand cs χ)
    (a a' : B → B →₀ ℝ) (ha : Function.Injective a)
    (hC : IsCluster χ (Finset.univ.image a)) (he : Finset.univ.image a = Finset.univ.image a')
    (G : Matrix B B ℝ) (hG : ∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) :
    Matrix.det G * (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a =
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a' := by
  apply det_linear_combination
  intro j
  have hj : a' j ∈ Finset.univ.image a := by rw [he]; simp
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hj
  have hdelta : a' j = ∑ i, (if i = k then (1 : ℝ) else 0) •
      winLift χ (levIdx χ (a' j) + 1) (a i) := by
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hk, winLift, if_pos (Nat.le_succ _)]
  have hc := window_unique cs χ hWE a ha hC (levIdx χ (a' j) + 1)
    (fun i => G i j) (fun i => if i = k then 1 else 0) ((hG j).symm.trans hdelta)
  simp_rw [congrFun hc]
  simpa using hk.symm

lemma partner_elapsed_ne (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hPG : PartnerGap cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C)
    (v : B →₀ ℝ) (hv : v ∉ C) (hD : IsCluster χ (insert v (C.erase a))) (θ : ℕ) :
    elapsed χ θ a ≠ elapsed χ θ v := by
  obtain ⟨h1, h2, h3⟩ := hPG C hC a ha v hv (by simpa only [erase_eq_classical, insert_eq_classical] using hD)
  unfold elapsed
  split_ifs <;> omega

noncomputable def mutationMatrix (i : B) (u : B → ℝ) : Matrix B B ℝ :=
  Matrix.updateCol 1 i (fun k => if k = i then -1 else u k)

lemma mutationMatrix_det (i : B) (u : B → ℝ) : Matrix.det (mutationMatrix i u) = -1 := by
  classical
  let v : B → ℝ := fun k => if k = i then -1 else u k
  have hv : (fun k => ∑ j, v j • (1 : Matrix B B ℝ) k j) = v := by
    funext k
    simp [Matrix.one_apply]
  have hd := Matrix.det_updateCol_sum (1 : Matrix B B ℝ) i v
  rw [hv] at hd
  simpa [mutationMatrix, v] using hd

lemma mutationMatrix_mul (i k j : B) (u : B → ℝ) (G : Matrix B B ℝ) :
    (mutationMatrix i u * G) k j =
      if k = i then -G i j else G k j + u k * G i j := by
  classical
  rw [Matrix.mul_apply]
  by_cases hki : k = i
  · subst k
    have he : ∀ l, mutationMatrix i u i l * G l j = if l = i then -G i j else 0 := by
      intro l
      by_cases hl : l = i
      · subst l; simp [mutationMatrix]
      · simp [mutationMatrix, Matrix.updateCol_apply, Matrix.one_apply, hl, Ne.symm hl]
    simp_rw [he]
    simp
  · have he : ∀ l, mutationMatrix i u k l * G l j =
        (if l = k then G k j else 0) + (if l = i then u k * G i j else 0) := by
      intro l
      by_cases hli : l = i <;> by_cases hlk : l = k <;>
        simp_all [mutationMatrix, Matrix.updateCol_apply, Matrix.one_apply, Ne.symm]
    simp_rw [he]
    simp [Finset.sum_add_distrib, hki]

lemma indexed_expansion (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (a : B → B →₀ ℝ) (ha : Function.Injective a) (θ : ℕ) (b : B →₀ ℝ) (g : B → ℝ)
    (hg : b = ∑ i, g i • winLift χ θ (a i)) :
    b = ∑ e ∈ Finset.univ.image a, extendCoeff a g e • winLift χ θ e := by
  rw [sum_image_family a ha]
  simpa only [extendCoeff_apply a ha] using hg

lemma matrix_flip_det (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSCG : SCG cs χ) (hOS : OrdSign cs χ) (hMUT : MutRule cs χ)
    (hPG : PartnerGap cs χ) (hWE : WindowExpand cs χ)
    (a a' : B → B →₀ ℝ) (ha : Function.Injective a) (ha' : Function.Injective a')
    (hC : IsCluster χ (Finset.univ.image a)) (hC' : IsCluster χ (Finset.univ.image a'))
    (i : B) (v : B →₀ ℝ) (hv : v ∉ Set.range a)
    (hD : IsCluster χ (Finset.univ.image (Function.update a i v)))
    (G G2 : Matrix B B ℝ)
    (hG : ∀ j, a' j = ∑ k, G k j • winLift χ (levIdx χ (a' j) + 1) (a k))
    (hG2 : ∀ j, a' j = ∑ k, G2 k j • winLift χ (levIdx χ (a' j) + 1) (Function.update a i v k)) :
    Matrix.det G2 = -Matrix.det G := by
  classical
  let C := Finset.univ.image a
  let d := Function.update a i v
  let D := Finset.univ.image d
  have hd : Function.Injective d := update_injective a i v ha hv
  have hDset : D = insert v (C.erase (a i)) := image_update_cluster a i v ha
  have hDi : IsCluster χ (insert v (C.erase (a i))) := hDset ▸ hD
  have hi : a i ∈ C := by simp [C]
  have hvC : v ∉ C := by simpa [C] using hv
  let m := canonicalCoeff cs χ C (levIdx χ v + 1) v
  let m' := canonicalCoeff cs χ D (levIdx χ (a i) + 1) (a i)
  have hm : v = ∑ e ∈ C, m e • winLift χ (levIdx χ v + 1) e := hWE C hC _ _
  have hm' : a i = ∑ e ∈ insert v (C.erase (a i)), m' e • winLift χ (levIdx χ (a i) + 1) e := by
    rw [← hDset]
    exact hWE D hD _ _
  let g : (B →₀ ℝ) → (B →₀ ℝ) → ℝ :=
    fun b e => extendCoeff a' (fun j => extendCoeff a (fun k => G k j) e) b
  have hgj (j : B) (e : B →₀ ℝ) : g (a' j) e = extendCoeff a (fun k => G k j) e := by
    exact extendCoeff_apply a' ha' _ j
  have hgall : ∀ b ∈ Finset.univ.image a', b = ∑ e ∈ C, g b e • winLift χ (levIdx χ b + 1) e := by
    intro b hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    simp_rw [hgj]
    exact indexed_expansion cs χ a ha _ _ _ (hG j)
  have hrow : (∀ j, 0 ≤ G i j) ∨ (∀ j, G i j ≤ 0) := by
    rcases hSCG C hC (Finset.univ.image a') hC' (a i) hi g hgall with h | h
    · left; intro j
      simpa only [hgj, extendCoeff_apply a ha] using h (a' j) (by simp)
    · right; intro j
      simpa only [hgj, extendCoeff_apply a ha] using h (a' j) (by simp)
  let mu : (B →₀ ℝ) → ℝ := if ∀ j, 0 ≤ G i j then m' else m
  have hmatrix : G2 = mutationMatrix i (fun k => mu (a k)) * G := by
    ext k j
    let gj := extendCoeff a (fun l => G l j)
    let gj2 := extendCoeff d (fun l => G2 l j)
    have hbj : a' j ∈ aPos cs := ((gamma_data cs χ _).mp hC'.1).1 (by simp)
    have hgjexp : a' j = ∑ e ∈ C, gj e • winLift χ (levIdx χ (a' j) + 1) e :=
      indexed_expansion cs χ a ha _ _ _ (hG j)
    have hgj2exp : a' j = ∑ e ∈ insert v (C.erase (a i)), gj2 e • winLift χ (levIdx χ (a' j) + 1) e := by
      rw [← hDset]
      exact indexed_expansion cs χ d hd _ _ _ (hG2 j)
    have hmut := hMUT C hC (a i) hi v hvC (by simpa only [erase_eq_classical, insert_eq_classical] using hDi) m m' hm (by simpa only [erase_eq_classical, insert_eq_classical] using hm')
      (a' j) hbj gj gj2 hgjexp (by simpa only [erase_eq_classical, insert_eq_classical] using hgj2exp)
    have hval (l : B) : gj (a l) = G l j := extendCoeff_apply a ha _ l
    have hnew : gj2 v = G2 i j := by
      simpa only [d, Function.update_self] using extendCoeff_apply d hd (fun l => G2 l j) i
    rw [mutationMatrix_mul]
    by_cases hki : k = i
    · subst k
      simpa only [ite_true, hnew, hval] using hmut.1
    · rw [if_neg hki]
      have hsame : gj2 (a k) = G2 k j := by
        simpa only [d, Function.update_of_ne hki] using extendCoeff_apply d hd (fun l => G2 l j) k
      have hk : a k ∈ C.erase (a i) := by simp [C, Finset.mem_erase, ha.eq_iff, hki]
      have horder := hOS C hC (a i) hi v hvC (by simpa only [erase_eq_classical, insert_eq_classical] using hDi) (a' j) hbj gj hgjexp
      have hne := partner_elapsed_ne cs χ hPG C hC (a i) hi v hvC hDi (levIdx χ (a' j) + 1)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have he := hmut.2.2 hlt (a k) (by simpa only [erase_eq_classical, insert_eq_classical] using hk)
        rw [hsame, hval, hval] at he
        by_cases hp : ∀ j, 0 ≤ G i j
        · simpa only [mu, if_pos hp] using he
        · have hn : ∀ j, G i j ≤ 0 := hrow.resolve_left hp
          have hz : G i j = 0 := le_antisymm (hn j) (by simpa only [hval] using horder.1 hlt)
          simpa [mu, hp, hz] using he
      · have he := hmut.2.1 hgt (a k) (by simpa only [erase_eq_classical, insert_eq_classical] using hk)
        rw [hsame, hval, hval] at he
        by_cases hp : ∀ j, 0 ≤ G i j
        · have hz : G i j = 0 := le_antisymm (by simpa only [hval] using horder.2 hgt) (hp j)
          simpa [mu, hp, hz] using he
        · simpa only [mu, if_neg hp] using he
  rw [hmatrix, Matrix.det_mul, mutationMatrix_det]
  ring

lemma adjacent_as_update (C D : Finset (B →₀ ℝ))
    (hcard : C.card = D.card) (hadj : (C ∩ D).card + 1 = C.card)
    (a : B → B →₀ ℝ) (ha : Function.Injective a) (he : Finset.univ.image a = C) :
    ∃ i v, v ∉ Set.range a ∧ Finset.univ.image (Function.update a i v) = D := by
  classical
  have hc : (C \ D).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_comm]
    omega
  have hd : (D \ C).card = 1 := by
    rw [Finset.card_sdiff]
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hd
  have hxmem : x ∈ C ∧ x ∉ D := Finset.mem_sdiff.mp (by rw [hx]; simp)
  have hvmem : v ∈ D ∧ v ∉ C := Finset.mem_sdiff.mp (by rw [hv]; simp)
  have hxi : x ∈ Finset.univ.image a := by rw [he]; exact hxmem.1
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxi
  refine ⟨i, v, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    apply hvmem.2
    rw [← he, ← hj]
    simp
  · rw [image_update_cluster a i v ha, he, hi]
    ext e
    have hxc : e ∈ C ∧ e ∉ D ↔ e = x := by
      rw [← Finset.mem_sdiff, hx, Finset.mem_singleton]
    have hvc : e ∈ D ∧ e ∉ C ↔ e = v := by
      rw [← Finset.mem_sdiff, hv, Finset.mem_singleton]
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hne, heC⟩)
      · exact hvmem.1
      · by_contra heD
        exact hne (hxc.mp ⟨heC, heD⟩)
    · intro heD
      by_cases heC : e ∈ C
      · right
        exact ⟨fun hex => hxmem.2 (hex ▸ heD), heC⟩
      · exact Or.inl (hvc.mp ⟨heD, heC⟩)

/-- The exact form, relative to the named hypotheses. -/
theorem goDet (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (hSCG : SCG cs χ)
    (hOS : OrdSign cs χ) (hMUT : MutRule cs χ) (hFD : FlipDet χ) (hPG : PartnerGap cs χ) (hWE : WindowExpand cs χ)
    (hSP : ClusterSpans χ) : GoDet cs χ := by
  classical
  intro a a' ha ha' hC hC' G hG
  let C' := Finset.univ.image a'
  let P : Finset (B →₀ ℝ) → Prop := fun C =>
    ∀ (a : B → B →₀ ℝ), Function.Injective a → Finset.univ.image a = C →
    ∀ (G : Matrix B B ℝ), (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      Matrix.det G * (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a =
        (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a'
  have hbase : P C' := by
    intro b hb he H hH
    exact self_matrix_det cs χ hWE b a' hb (by simpa only [he] using hC') he H hH
  have hpath := F60.gamma_strongConn cs χ C' hC'.1 (Finset.univ.image a) hC.1
    (cluster_card cs χ _ hC') (cluster_card cs χ _ hC)
  have hall : ∀ D, Relation.ReflTransGen (fun E F : Finset (B →₀ ℝ) =>
      E ∈ gammaC χ ∧ F ∈ gammaC χ ∧ E.card = Fintype.card B ∧
      F.card = Fintype.card B ∧ (E ∩ F).card + 1 = Fintype.card B) C' D → P D := by
    intro D hpath
    induction hpath with
    | refl => exact hbase
    | @tail D E hpath hstep ih =>
      rcases hstep with ⟨hD, hE, hnD, hnE, hadj⟩
      intro b hb he H hH
      have hEb : IsCluster χ (Finset.univ.image b) :=
        by simpa only [he] using cluster_of_card cs χ E hE hnE
      have hrev : (E ∩ D).card + 1 = E.card := by rw [Finset.inter_comm, hnE]; exact hadj
      obtain ⟨i, v, hv, hd⟩ := adjacent_as_update E D (hnE.trans hnD.symm) hrev b hb he
      let d := Function.update b i v
      have hdi : Function.Injective d := update_injective b i v hb hv
      have hDc : IsCluster χ (Finset.univ.image d) :=
        by simpa only [d, hd] using cluster_of_card cs χ D hD hnD
      obtain ⟨H2, hH2⟩ := matrix_exists cs χ hWE d a' hdi hDc
      have hp := ih d hdi hd H2 hH2
      have hgflip := matrix_flip_det cs χ hSCG hOS hMUT hPG hWE b a' hb ha'
        hEb hC' i v hv hDc H H2 hH hH2
      have hrflip := hFD b i v hb hv hEb hDc
      rw [hgflip, hrflip, neg_mul_neg] at hp
      exact hp
  exact hall _ (by simpa only [inter_eq_classical] using hpath) a ha rfl G hG

lemma root_span_top (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hSP : ClusterSpans χ)
    (a : B → B →₀ ℝ) (hC : IsCluster χ (Finset.univ.image a)) :
    Submodule.span ℝ (Set.range a) = ⊤ := by
  classical
  let C := Finset.univ.image a
  let d : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := LinearMap.id -
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
  have hd (v : B →₀ ℝ) : d (xv χ v) = v := F48.XApi.xv_spec cs χ v
  have hs : d '' (xv χ '' (C : Set (B →₀ ℝ))) = Set.range a := by
    rw [Set.image_image]
    change (fun v => d (xv χ v)) '' (C : Set (B →₀ ℝ)) = Set.range a
    simp only [hd, Set.image_id]
    ext v
    simp [C]
  apply top_unique
  intro v _
  have hx : xv χ v ∈ Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) := by
    rw [hSP C hC]
    trivial
  have hm : d (xv χ v) ∈ (Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ)))).map d :=
    ⟨xv χ v, hx, rfl⟩
  rw [Submodule.map_span, hs, hd] at hm
  exact hm

lemma root_det_ne_zero (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hSP : ClusterSpans χ)
    (a : B → B →₀ ℝ) (hC : IsCluster χ (Finset.univ.image a)) :
    (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a ≠ 0 := by
  have hs := root_span_top cs χ hSP a hC
  have hi : LinearIndependent ℝ a := linearIndependent_of_top_le_span_of_card_eq_finrank
    hs.ge (Module.finrank_finsupp_self (R := ℝ)).symm
  exact ((Module.Basis.is_basis_iff_det (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ))).mp
    ⟨hi, hs⟩).ne_zero

theorem goSign (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (hGD : GoDet cs χ)
    (hSP : ClusterSpans χ) : GoSign cs χ := by
  classical
  intro a a' ha ha' hC hC' G hG
  have hn := root_det_ne_zero cs χ hSP a hC
  have he := congrArg SignType.sign (hGD a a' ha ha' hC hC' G hG)
  rw [sign_mul] at he
  have hs : SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a) *
      SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a) = 1 := by
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · simp [sign_neg hneg]
    · simp [sign_pos hpos]
  calc
    SignType.sign (Matrix.det G) = SignType.sign (Matrix.det G) *
        (SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a) *
         SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a)) := by rw [hs, mul_one]
    _ = SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a) *
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a') := by
      rw [← mul_assoc, he, mul_comm]

end GO

end HXT196
