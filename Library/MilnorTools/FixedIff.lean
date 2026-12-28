/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.EvalZeroOfHom
import Library.MilnorTools.LPLenAll
import Library.MilnorTools.RotToPMul
import Library.MilnorTools.CharacteristicEqSignedFixedSpaces
import Mathlib
import Library.MilnorTools.DunInvMul
import Library.MilnorTools.RowTToNMul
import Library.MilnorTools.MemGammaM
import Library.MilnorTools.NegSimpleApply
import Library.MilnorTools.GammaPEqGammaMSwap

/-!
# Eigenspaces and degrees, and functions on flags of flats

HAND PROOF. (1) The dimension bound `kr`: let `G_1, …, G_r` be polynomials on `ℂ^n` that are `0` on
a subspace `Z`, let their common zeros be covered by finitely many subspaces `E_w`, and let `Z` be
maximal among the `E_w`, in the sense that `Z ⊆ E_w` gives `E_w ⊆ Z`. Then `codim Z ≤ r`. The ideal
`I(Z)` is prime, as the kernel of the substitution of a projection onto `Z` (`vi_prime`), and its
height is at least the codimension, by a chain of larger and larger subspaces (`vi_height`). It is
minimal over the ideal of the `G_i`: a prime `P` between them contains the intersection of the
`I(E_w)` by the Nullstellensatz, so it contains one `I(E_w)`, so `Z ⊆ E_w`, so `E_w ⊆ Z` and `P =
I(Z)`. By Krull's height theorem the height is at most `r`.

(2) `sep`: the basic invariants separate the orbits of `W` on the complex space. If `x'` is not in
the orbit of `x`, a product of linear factors gives a polynomial that is `0` on the orbit of `x` and
not at `x'`; from it an invariant polynomial is made with the values `1` at `x` and `0` at `x'`. Its
real and imaginary parts are invariant, so they are polynomials in the basic invariants
(`inv_complex`), and these agree at `x` and `x'`: a contradiction.

(3) Let `a(μ)` be the number of the degrees `d` with `μ^d = 1`. A vector `x` is in an eigenspace
`ker(w - μ)` for some `w` if and only if the basic invariants of the degrees with `μ^d ≠ 1` are `0`
at `x` (`zero_of`; `mem_zero`, by (2) for `x` and `μ x`). So by (1) a maximal eigenspace has
dimension at least `a(μ)` (`max_lower`). Each eigenspace `E` has dimension at most `a(μ)`
(`eig_upper`): on `E` the other `a(μ)` invariants have only `0` as a common zero, by (2), and (1)
applies to `Z = 0` in `E`.

(4) The rest has the data for the counting on flats: the flats in a flat `Y` with the action of its
normalizer `N(Y)`, and the spaces `G p` of functions on flags with `p` members whose sums over each
inner member are `0`. Such a function is `0` on flags of any other length, by induction (`G_len`),
so the spaces have finite dimension.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. The statements of (3) are classical (Springer 1974, regular elements of finite
reflection groups); they are proved here and are not hypotheses.
-/

set_option linter.all false

section

namespace FUSSFACES

open Finset F16 F18 F48 RT Matrix

open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable local instance instFA (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

/-- A finite complex `X` on labels `V`, a point of the space for each label, the maps `th k` (the power `R^k` on the labels) with signs, and the complex `Xc` of the
translates of the faces, with the numbers that the proof uses. `D` is `m h + 1`. -/
structure Eng (Q : F18.CoxFactor) (D : ℕ) where
  V : Type
  ft : Fintype V
  X : Finset (Finset V)
  down : ∀ H ∈ X, ∀ f ⊆ H, f ∈ X
  pt : V → Q.B →₀ ℝ
  li : ∀ H ∈ X, LinearIndependent ℝ (fun a : H => pt a.1)
  fx : ∀ H ∈ X, ∃ x : Q.G, LinearMap.ker (σr Q.cs x - LinearMap.id) = Submodule.span ℝ (Set.range fun a : H => pt a.1)
  th : ℕ → Equiv.Perm V
  eps : ℕ → V → ℝ
  eps_sq : ∀ k a, eps k a * eps k a = 1
  thX : ∀ k, ∀ H ∈ X, H.map (th k).toEmbedding ∈ X
  zc : ∀ k, ∀ H ∈ X, ∃ z : Q.G, ∀ a ∈ H, σr Q.cs z (pt a) = eps k a • pt (th k a)
  mu : ℕ → ℂ
  mu_pow : ∀ k, mu k ^ (D + 1) = 1
  prod_eps : ∀ k, ∀ H ∈ X, H = H.map (th k).toEmbedding → ((∏ a ∈ H, eps k a : ℝ) : ℂ) = mu k ^ H.card
  P : Type
  vx : V → (Q.B →₀ ℝ) → P
  vx_inj : ∀ a b y z, vx a y = vx b z → a = b ∧ y = z
  Xc : Finset (Finset P)
  mem_Xc : ∀ s, s ∈ Xc ↔ ∃ H ∈ X, ∃ u : Q.G, s = H.image fun a => vx a (σr Q.cs u (pt a))
  T : ℕ → Q.G → P → P
  T_vx : ∀ k w a y, T k w (vx a y) = vx (th k a) (eps k a • σr Q.cs w y)
  count : ∀ k w, ∑ t ∈ Xc.filter (fun t => t.image (T k w) = t), (-1 : ℤ) ^ N3Mixed.orbN (T k w) t = (-(D : ℤ)) ^ RT.eigD Q.cs w (mu k)

namespace Eng

attribute [instance] Eng.ft

variable {Q : F18.CoxFactor} {D : ℕ} (E : Eng Q D)

variable {E}

open FCKOSZ

end Eng

end FUSSFACES

end

section

namespace FUSSFACES

open Finset F1 F16 F18 F48 RT FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL

open scoped Classical

attribute [local instance] FUSS.FussVtx.linearOrder

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable {Q : CoxFactor} (χ : Bicolouring Q.cs) (m : ℕ)

/-- the labels -/
abbrev Lb : Type := {a : (Q.B →₀ ℝ) × ℕ // a ∈ labelsM Q.cs m}

variable {m}

variable (hm : 1 ≤ m)

end FUSSFACES

end

section

namespace FUSSFACES

open Finset F16 F18 FCKOSZ

open scoped Classical

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFD (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

end FUSSFACES

end

section

namespace FUSSFACES

open Finset F1 F16 F18 F48 Conj86 RT

open scoped Classical

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [-instance] Subtype.instLT Subtype.instLE Subtype.preorder Subtype.partialOrder

variable {Q : F18.CoxFactor} {D : ℕ} {E : Eng Q D}

/-- one decidable equality on the labels -/
noncomputable local instance (priority := 5000) decV : DecidableEq E.V := fun a b => Classical.propDecidable (a = b)

open FUSS P1OF FUSSRAY

variable (χ : Bicolouring Q.cs) {m : ℕ} (hm : 1 ≤ m)

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

end FUSSFACES

end

section

namespace FUSSFACES

open Finset

open scoped Classical

section Dict

open N3Mixed F1 F16 FUSS P1OF ROTCM FUSSRAY

open scoped TensorProduct

variable {B : Type} [Fintype B]

variable {W : Type} [Group W] {M : CoxeterMatrix B}

/-- the eigenspace `ker (w - μ)` in `Y ⊗ ℂ` -/
noncomputable def EE {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (μ : ℂ) (w : W) (Y : Submodule ℝ (B →₀ ℝ)) : Submodule ℂ (ℂ ⊗[ℝ] (B →₀ ℝ)) :=
  Y.baseChange ℂ ⊓ Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)) μ

end Dict

end FUSSFACES

end

section

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFD7 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

section Flats

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- the traces on `E` of the flats: the lattice of the intersections of the hyperplanes `E ∩ H_ℂ` of the mirrors `H`, with `E` itself -/
noncomputable def Lat (E : Submodule ℂ (ℂ ⊗[ℝ] (B →₀ ℝ))) : Set (Submodule ℂ (ℂ ⊗[ℝ] (B →₀ ℝ))) := Set.range fun S : Set W => (flatOf cs S).baseChange ℂ ⊓ E

instance (E : Submodule ℂ (ℂ ⊗[ℝ] (B →₀ ℝ))) : Finite (Lat cs E) := inferInstanceAs (Finite (Set.range _))

theorem flat_union (S T : Set W) : flatOf cs (S ∪ T) = flatOf cs S ⊓ flatOf cs T := by
  ext y; rw [Submodule.mem_inf, mem_flat, mem_flat, mem_flat]
  exact ⟨fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩, fun h q hq => hq.elim (h.1 q) (h.2 q)⟩

/-- the flats, as a finite set -/
noncomputable def FL : Finset (Submodule ℝ (B →₀ ℝ)) := (Set.finite_range (flatOf cs)).toFinset

theorem mem_FL {Y : Submodule ℝ (B →₀ ℝ)} : Y ∈ FL cs ↔ ∃ S, flatOf cs S = Y := by unfold FL; rw [Set.Finite.mem_toFinset]; rfl

end Flats

variable {Q : CoxFactor} (χ : Bicolouring Q.cs) {m : ℕ} (hm : 1 ≤ m)

theorem mem_act {Y : Submodule ℝ (Q.B →₀ ℝ)} {z : Q.G} {y : Q.B →₀ ℝ} : y ∈ Y.map (σr Q.cs z) ↔ σr Q.cs z⁻¹ y ∈ Y := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [F16.Glue.geometricRepresentation_inv_apply_apply]; exact hx
  · intro h; exact ⟨_, h, F16.Glue.geometricRepresentation_apply_inv_apply _ _ _⟩

end FUSSFACES

end

section

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFD8 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

variable {Q : CoxFactor} (χ : Bicolouring Q.cs) {m : ℕ} (hm : 1 ≤ m)

theorem map_mul (Y : Submodule ℝ (Q.B →₀ ℝ)) (a b : Q.G) : Y.map (σr Q.cs (a * b)) = (Y.map (σr Q.cs b)).map (σr Q.cs a) := by
  ext y; rw [mem_act, mem_act, mem_act, _root_.mul_inv_rev, F16.Glue.geometricRepresentation_mul_apply]

theorem map_one (Y : Submodule ℝ (Q.B →₀ ℝ)) : Y.map (σr Q.cs 1) = Y := by
  ext y; rw [mem_act, inv_one, F16.Glue.geometricRepresentation_one_apply]

/-- `N(Y)` as a subgroup -/
def NY (Y : Submodule ℝ (Q.B →₀ ℝ)) : Subgroup Q.G where
  carrier := {g | Y.map (σr Q.cs g) = Y}
  mul_mem' := fun {a b} ha hb => by rw [Set.mem_setOf_eq] at *; rw [map_mul, hb, ha]
  one_mem' := map_one Y
  inv_mem' := fun {a} ha => by rw [Set.mem_setOf_eq] at *; conv_lhs => rw [← ha]; rw [← map_mul, inv_mul_cancel, map_one]

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset MvPolynomial

section Forms

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (f : PaperII.BasicInvariants cs)

local notation "SS" => MvPolynomial B ℝ

local notation "nn" => Fintype.card B

theorem Ac_inv {p : SS} (hp : PaperII.IsInvariant cs p) (w : W) : T11.Ac cs w p = p := T11.lsub_inv cs hp w

end Forms

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset MvPolynomial

section Krull

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- a projection onto `Z`, as polynomials -/
theorem proj_ex (Z : Submodule ℂ (σ → ℂ)) : ∃ T : (σ → ℂ) →ₗ[ℂ] (σ → ℂ), (∀ x, T x ∈ Z) ∧ ∀ z ∈ Z, T z = z := by
  obtain ⟨g, hg⟩ := Z.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype Z)
  exact ⟨Z.subtype ∘ₗ g, fun x => (g x).2, fun z hz => congrArg Subtype.val (LinearMap.congr_fun hg ⟨z, hz⟩)⟩

/-- the substitution of a linear map -/
noncomputable def subL (T : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ := aeval fun s => ∑ j, C (T (Pi.single j 1) s) * X j

theorem subL_eval (T : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) (x : σ → ℂ) (p : MvPolynomial σ ℂ) : aeval x (subL T p) = aeval (T x) p := by
  have h : (aeval x).comp (subL T) = aeval (T x) := by
    refine MvPolynomial.algHom_ext fun s => ?_
    rw [AlgHom.comp_apply, subL, aeval_X, aeval_X, map_sum]
    have h1 : x = ∑ j, x j • (Pi.single j 1 : σ → ℂ) := by
      funext s; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h1]
    rw [_root_.map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_mul, aeval_X, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp
  exact DFunLike.congr_fun h p

theorem vi_prime (Z : Submodule ℂ (σ → ℂ)) : (vanishingIdeal ℂ (Z : Set (σ → ℂ))).IsPrime := by
  obtain ⟨T, h1, h2⟩ := proj_ex Z
  have h : vanishingIdeal ℂ (Z : Set (σ → ℂ)) = RingHom.ker (subL T) := by
    ext p
    rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
    constructor
    · intro hp
      refine MvPolynomial.funext fun x => ?_
      have := subL_eval T x p
      rw [hp _ (h1 x)] at this
      rw [map_zero]; exact this
    · intro hp z hz
      have := subL_eval T z p
      rw [hp, map_zero, h2 z hz] at this
      exact this.symm
  rw [h]
  exact RingHom.ker_isPrime _

theorem vi_le {Z Z' : Submodule ℂ (σ → ℂ)} (h : vanishingIdeal ℂ (Z : Set (σ → ℂ)) ≤ vanishingIdeal ℂ (Z' : Set (σ → ℂ))) : Z' ≤ Z := by
  obtain ⟨T, h1, h2⟩ := proj_ex Z
  intro z hz
  have h3 : T z = z := by
    funext s
    have h4 : subL T (X s) - X s ∈ vanishingIdeal ℂ (Z : Set (σ → ℂ)) := fun x hx => by
      rw [map_sub, subL_eval, h2 x hx, sub_self]
    have h5 := h h4 z hz
    rw [map_sub, subL_eval, aeval_X, aeval_X] at h5
    exact sub_eq_zero.mp h5
  rw [← h3]; exact h1 z

theorem vi_height : ∀ (c : ℕ) (Z : Submodule ℂ (σ → ℂ)), Module.finrank ℂ Z + c = Fintype.card σ → (c : ℕ∞) ≤ (vanishingIdeal ℂ (Z : Set (σ → ℂ))).height := by
  intro c
  induction c with
  | zero => intro Z _; simp
  | succ c ih =>
    intro Z hZ
    have h1 : ∃ v, v ∉ Z := by
      by_contra h
      push Not at h
      have : Z = ⊤ := eq_top_iff.mpr fun v _ => h v
      rw [this, finrank_top, Module.finrank_fintype_fun_eq_card] at hZ
      omega
    obtain ⟨v, hv⟩ := h1
    have hlt : Z < Z ⊔ Submodule.span ℂ {v} := lt_of_le_of_ne le_sup_left fun h => hv (by rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
    have h2 := Submodule.finrank_lt_finrank_of_lt hlt
    have h3 := Submodule.finrank_add_le_finrank_add_finrank Z (Submodule.span ℂ {v})
    have h4 : Module.finrank ℂ (Submodule.span ℂ {v}) ≤ 1 := (finrank_span_singleton (K := ℂ) (fun h : v = 0 => hv (by rw [h]; exact Submodule.zero_mem _))).le
    have h5 := ih (Z ⊔ Submodule.span ℂ {v}) (by omega)
    have p1 := vi_prime Z
    have p2 := vi_prime (Z ⊔ Submodule.span ℂ {v})
    have h6 : vanishingIdeal ℂ ((Z ⊔ Submodule.span ℂ {v} : Submodule ℂ (σ → ℂ)) : Set (σ → ℂ)) < vanishingIdeal ℂ (Z : Set (σ → ℂ)) :=
      lt_of_le_not_ge (vanishingIdeal_anti_mono hlt.le) fun h => (not_le_of_gt hlt) (vi_le h)
    have h7 := Ideal.height_strict_mono_of_isPrime h6
    push_cast
    exact (add_le_add_left h5 1).trans (Order.add_one_le_of_lt h7)

/-- **the dimension bound**: a maximal member `Z` of a finite family of subspaces that covers the common zeros of `r` polynomials has codimension at most `r` -/
theorem kr {ι κ : Type} [Fintype ι] [Fintype κ] (Z : Submodule ℂ (σ → ℂ)) (G : ι → MvPolynomial σ ℂ) (E : κ → Submodule ℂ (σ → ℂ))
    (h1 : ∀ i, ∀ z ∈ Z, aeval z (G i) = 0) (h2 : ∀ x : σ → ℂ, (∀ i, aeval x (G i) = 0) → ∃ w, x ∈ E w) (h3 : ∀ w, Z ≤ E w → E w ≤ Z) :
    Fintype.card σ ≤ Module.finrank ℂ Z + Fintype.card ι := by
  classical
  let J : Ideal (MvPolynomial σ ℂ) := Ideal.span (Set.range G)
  have p1 := vi_prime Z
  have hJ : J ≤ vanishingIdeal ℂ (Z : Set (σ → ℂ)) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩ z hz; exact h1 i z hz
  have hmin : vanishingIdeal ℂ (Z : Set (σ → ℂ)) ∈ J.minimalPrimes := by
    refine ⟨⟨p1, hJ⟩, fun P hP hPZ => ?_⟩
    obtain ⟨hP1, hP2⟩ := hP
    have h4 : (Finset.univ.inf fun w => vanishingIdeal ℂ (E w : Set (σ → ℂ))) ≤ P := by
      refine le_trans ?_ ((Ideal.IsPrime.radical_le_iff hP1).mpr hP2)
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      intro p hp x hx
      obtain ⟨w, hw⟩ := h2 x fun i => hx (G i) (Ideal.subset_span ⟨i, rfl⟩)
      exact (Finset.inf_le (f := fun w => vanishingIdeal ℂ (E w : Set (σ → ℂ))) (Finset.mem_univ w)) hp x hw
    obtain ⟨w, _, hw⟩ := (Ideal.IsPrime.inf_le' hP1).mp h4
    exact (vanishingIdeal_anti_mono (h3 w (vi_le (hw.trans hPZ)))).trans hw
  have hfin : Module.finrank ℂ Z ≤ Fintype.card σ := by
    have := Submodule.finrank_le Z; rwa [Module.finrank_fintype_fun_eq_card] at this
  have h5 := vi_height (Fintype.card σ - Module.finrank ℂ Z) Z (by omega)
  have h6 := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range G) hmin
  have h7 : (Set.range G).ncard ≤ Fintype.card ι := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have h8 : ((Fintype.card σ - Module.finrank ℂ Z : ℕ) : ℕ∞) ≤ ((Set.range G).ncard : ℕ∞) := h5.trans h6
  have h9 : Fintype.card σ - Module.finrank ℂ Z ≤ (Set.range G).ncard := by exact_mod_cast h8
  omega

end Krull

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset MvPolynomial Matrix

section Springer

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (f : PaperII.BasicInvariants cs)

/-- the eigenspace `ker (w - μ)` in the coordinates of the simple roots -/
noncomputable def Eg (μ : ℂ) (w : W) : Submodule ℂ (B → ℂ) := LinearMap.ker (Matrix.toLin' (C86.mC cs w) - μ • LinearMap.id)

theorem mem_Eg {μ : ℂ} {w : W} {x : B → ℂ} : x ∈ Eg cs μ w ↔ C86.mC cs w *ᵥ x = μ • x := by
  unfold Eg
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl

theorem mC_vec (u w : W) (x : B → ℂ) : C86.mC cs u *ᵥ (C86.mC cs w *ᵥ x) = C86.mC cs (u * w) *ᵥ x := by
  rw [Matrix.mulVec_mulVec, C86.mC_mul]

theorem mC_real (w : W) (v : B →₀ ℝ) : (C86.mC cs w *ᵥ fun i => (v i : ℂ)) = fun i => ((F16.CoxeterSystem.geometricRepresentation cs w v i : ℝ) : ℂ) := by
  funext i
  have h := T11.sg_apply cs w v i
  change F16.CoxeterSystem.geometricRepresentation cs w v i = _ at h
  rw [h]
  simp only [Matrix.mulVec, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have : C86.mC cs w i j = ((C86.mR cs w i j : ℝ) : ℂ) := rfl
  rw [this, C86.mR_apply]; rfl

/-- complex invariants are polynomials in the basic invariants -/
theorem inv_complex (R : MvPolynomial B ℂ) (hR : ∀ w x, aeval (C86.mC cs w *ᵥ x) R = aeval x R) {x x' : B → ℂ}
    (h : ∀ i, aeval (R := ℝ) x (f.generators i) = aeval (R := ℝ) x' (f.generators i)) : aeval x R = aeval x' R := by
  let a : MvPolynomial B ℝ := ∑ m ∈ R.support, monomial m (R.coeff m).re
  let b : MvPolynomial B ℝ := ∑ m ∈ R.support, monomial m (R.coeff m).im
  have hab : R = MvPolynomial.map (algebraMap ℝ ℂ) a + C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) b := by
    simp only [a, b, map_sum, map_monomial, Finset.mul_sum, C_mul_monomial]
    rw [← Finset.sum_add_distrib]
    conv_lhs => rw [← support_sum_monomial_coeff R]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_add]
    congr 1
    rw [mul_comm]; exact (Complex.re_add_im _).symm
  have hev : ∀ y : B → ℂ, aeval y R = aeval (R := ℝ) y a + Complex.I * aeval (R := ℝ) y b := by
    intro y
    conv_lhs => rw [hab]
    rw [map_add, _root_.map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap]; rfl
  have hre : ∀ (p : MvPolynomial B ℝ) (v : B → ℝ), aeval (R := ℝ) (fun i => (v i : ℂ)) p = ((eval v p : ℝ) : ℂ) := by
    intro p v
    have := (aeval_algebraMap_apply (A := ℝ) ℂ v p)
    refine Eq.trans this ?_
    exact congrArg (algebraMap ℝ ℂ) (RingHom.congr_fun (MvPolynomial.coe_aeval_eq_eval v) p)
  have hinv : PaperII.IsInvariant cs a ∧ PaperII.IsInvariant cs b := by
    have key : ∀ w (v : B →₀ ℝ), eval (fun i => F16.CoxeterSystem.geometricRepresentation cs w v i) a = eval (fun i => v i) a ∧
        eval (fun i => F16.CoxeterSystem.geometricRepresentation cs w v i) b = eval (fun i => v i) b := by
      intro w v
      have h1 := hR w fun i => (v i : ℂ)
      rw [mC_real, hev, hev, hre, hre, hre, hre] at h1
      have h2 := congrArg Complex.re h1
      have h3 := congrArg Complex.im h1
      simp at h2 h3
      exact ⟨h2, h3⟩
    exact ⟨fun w v => (key w v).1, fun w v => (key w v).2⟩
  have hle : ∀ p, PaperII.IsInvariant cs p → aeval (R := ℝ) x p = aeval (R := ℝ) x' p := by
    intro p hp
    have h1 := (f.generates p).mpr hp
    have h2 : Algebra.adjoin ℝ (Set.range f.generators) ≤ AlgHom.equalizer (aeval (R := ℝ) x) (aeval (R := ℝ) x') :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h i)
    exact h2 h1
  rw [hev, hev, hle a hinv.1, hle b hinv.2]

/-- **the basic invariants separate the orbits** on the complex space -/
theorem sep {x x' : B → ℂ} (h : ∀ i, aeval (R := ℝ) x (f.generators i) = aeval (R := ℝ) x' (f.generators i)) : ∃ w, C86.mC cs w *ᵥ x = x' := by
  classical
  by_contra hne
  push Not at hne
  have h1 : ∀ w, ∃ b, (C86.mC cs w *ᵥ x) b ≠ x' b := fun w => by
    by_contra h2; push Not at h2; exact hne w (funext h2)
  choose b hb using h1
  let G : (B → ℂ) → ℂ := fun y => ∏ w, (y (b w) - (C86.mC cs w *ᵥ x) (b w))
  let GP : W → MvPolynomial B ℂ := fun u => ∏ w, ((∑ j, C (C86.mC cs u (b w) j) * X j) - C ((C86.mC cs w *ᵥ x) (b w)))
  have hG : ∀ u y, aeval y (GP u) = G (C86.mC cs u *ᵥ y) := by
    intro u y
    simp only [GP, G, map_prod, map_sub, map_sum, _root_.map_mul, aeval_X, aeval_C]
    rfl
  have h0 : G x' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => sub_ne_zero.mpr (hb w).symm
  let N : MvPolynomial B ℂ := ∏ u, (1 - C (G x')⁻¹ * GP u)
  have hN : ∀ y, aeval y N = ∏ u, (1 - (G x')⁻¹ * G (C86.mC cs u *ᵥ y)) := by
    intro y
    simp only [N, map_prod, map_sub, _root_.map_mul, _root_.map_one, hG, aeval_C]; rfl
  have h2 := inv_complex cs f N (fun w y => by
    rw [hN, hN, ← Equiv.prod_comp (Equiv.mulRight w) fun u => 1 - (G x')⁻¹ * G (C86.mC cs u *ᵥ y)]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [mC_vec]; rfl) h
  rw [hN, hN] at h2
  have h3 : ∏ u, (1 - (G x')⁻¹ * G (C86.mC cs u *ᵥ x)) = 1 := Finset.prod_eq_one fun u _ => by
    have : G (C86.mC cs u *ᵥ x) = 0 := Finset.prod_eq_zero (Finset.mem_univ u) (sub_self _)
    rw [this, mul_zero, sub_zero]
  have h4 : ∏ u, (1 - (G x')⁻¹ * G (C86.mC cs u *ᵥ x')) = 0 := Finset.prod_eq_zero (Finset.mem_univ 1) (by
    rw [C86.mC_one, Matrix.one_mulVec, inv_mul_cancel₀ h0, sub_self])
  rw [h3, h4] at h2
  exact one_ne_zero h2

theorem gen_smul (i) (μ : ℂ) (x : B → ℂ) : aeval (R := ℝ) (μ • x) (f.generators i) = μ ^ f.degree i * aeval (R := ℝ) x (f.generators i) := by
  have h := T11.gen_hom cs f i
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∑ j ∈ m.support, m j = f.degree i := by
    have := h (mem_support_iff.mp hm)
    rwa [Finsupp.weight_apply, Finsupp.sum, Finset.sum_congr rfl fun j _ => (by simp : m j • (1 : B → ℕ) j = m j)] at this
  rw [← h1, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]

/-- the number of the degrees `d` with `μ^d = 1` -/
noncomputable def aD (μ : ℂ) : ℕ := by classical exact (Finset.univ.filter fun i => μ ^ f.degree i = 1).card

theorem mem_zero {μ : ℂ} (x : B → ℂ) (h : ∀ i, μ ^ f.degree i ≠ 1 → aeval (R := ℝ) x (f.generators i) = 0) : ∃ w, x ∈ Eg cs μ w := by
  obtain ⟨w, hw⟩ := sep cs f (x := x) (x' := μ • x) fun i => by
    rw [gen_smul]
    by_cases h1 : μ ^ f.degree i = 1
    · rw [h1, one_mul]
    · rw [h i h1, mul_zero]
  exact ⟨w, (mem_Eg cs).mpr hw⟩

theorem zero_of {μ : ℂ} {w : W} {x : B → ℂ} (hx : x ∈ Eg cs μ w) (i) (hi : μ ^ f.degree i ≠ 1) : aeval (R := ℝ) x (f.generators i) = 0 := by
  have h1 : aeval (R := ℝ) (C86.mC cs w *ᵥ x) (f.generators i) = aeval (R := ℝ) x (f.generators i) := by
    have h2 := Ac_inv cs (T11.gen_inv cs f i) w
    conv_rhs => rw [← h2]
    rw [← AlgHom.comp_apply]
    refine DFunLike.congr_fun ?_ (f.generators i)
    refine MvPolynomial.algHom_ext fun s => ?_
    rw [AlgHom.comp_apply, aeval_X, aeval_X, T11.lsub, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_mul, aeval_X, aeval_C]
    have : C86.mC cs w s j = ((C86.mR cs w s j : ℝ) : ℂ) := rfl
    change C86.mC cs w s j * x j = _
    rw [this, C86.mR_apply]; rfl
  rw [(mem_Eg cs).mp hx, gen_smul] at h1
  have h3 : (μ ^ f.degree i - 1) * aeval (R := ℝ) x (f.generators i) = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hi)

/-- a maximal eigenspace has dimension at least the number of the degrees `d` with `μ^d = 1` -/
theorem max_lower {μ : ℂ} {g : W} (hmax : ∀ w, Eg cs μ g ≤ Eg cs μ w → Eg cs μ w ≤ Eg cs μ g) : aD cs f μ ≤ Module.finrank ℂ (Eg cs μ g) := by
  classical
  have h := kr (ι := {i // μ ^ f.degree i ≠ 1}) (κ := W) (Eg cs μ g) (fun i => MvPolynomial.map (algebraMap ℝ ℂ) (f.generators i.1)) (Eg cs μ)
    (fun i z hz => by rw [aeval_map_algebraMap]; exact zero_of cs f hz i.1 i.2)
    (fun x hx => mem_zero cs f x fun i hi => by have := hx ⟨i, hi⟩; rwa [aeval_map_algebraMap] at this) hmax
  have h1 : aD cs f μ + Fintype.card {i // μ ^ f.degree i ≠ 1} = Fintype.card B := by
    unfold aD
    rw [Fintype.card_subtype, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  omega

/-- each eigenspace has dimension at most the number of the degrees `d` with `μ^d = 1` -/
theorem eig_upper (μ : ℂ) (g : W) : Module.finrank ℂ (Eg cs μ g) ≤ aD cs f μ := by
  classical
  set d := Module.finrank ℂ (Eg cs μ g)
  let e : (Fin d → ℂ) ≃ₗ[ℂ] Eg cs μ g := (Module.finBasis ℂ (Eg cs μ g)).equivFun.symm
  let L : (Fin d → ℂ) →ₗ[ℂ] (B → ℂ) := (Eg cs μ g).subtype ∘ₗ e.toLinearMap
  let G : {i // μ ^ f.degree i = 1} → MvPolynomial (Fin d) ℂ := fun i => aeval (R := ℝ) (fun b => ∑ j, C (L (Pi.single j 1) b) * X j) (f.generators i.1)
  have hG : ∀ i (x : Fin d → ℂ), aeval x (G i) = aeval (R := ℝ) (L x) (f.generators i.1) := by
    intro i x
    have h1 : ((aeval x : MvPolynomial (Fin d) ℂ →ₐ[ℂ] ℂ).restrictScalars ℝ).comp (aeval (R := ℝ) (fun b => ∑ j, C (L (Pi.single j 1) b) * X j)) = aeval (R := ℝ) (L x) := by
      refine MvPolynomial.algHom_ext fun s => ?_
      rw [AlgHom.comp_apply, aeval_X, aeval_X, AlgHom.restrictScalars_apply, map_sum]
      have h1 : x = ∑ j, x j • (Pi.single j 1 : Fin d → ℂ) := by
        funext s; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [h1]
      rw [_root_.map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [_root_.map_mul, aeval_X, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      simp
    exact DFunLike.congr_fun h1 (f.generators i.1)
  have h := kr (κ := Unit) (⊥ : Submodule ℂ (Fin d → ℂ)) G (fun _ => ⊥)
    (fun i z hz => by
      rw [(Submodule.mem_bot ℂ).mp hz, hG, map_zero]
      have := gen_smul cs f i.1 0 (0 : B → ℂ)
      rw [zero_smul, zero_pow (by have := T11.two_le_degree cs f i.1; omega), zero_mul] at this
      exact this)
    (fun x hx => ⟨(), (Submodule.mem_bot ℂ).mpr (by
      have h2 : ∀ i, aeval (R := ℝ) (L x) (f.generators i) = aeval (R := ℝ) (0 : B → ℂ) (f.generators i) := by
        intro i
        have h3 := gen_smul cs f i 0 (0 : B → ℂ)
        rw [zero_smul, zero_pow (by have := T11.two_le_degree cs f i; omega), zero_mul] at h3
        rw [h3]
        by_cases hi : μ ^ f.degree i = 1
        · have := hx ⟨i, hi⟩; rwa [hG] at this
        · exact zero_of cs f (e x).2 i hi
      obtain ⟨w, hw⟩ := sep cs f h2
      have h4 : L x = 0 := by
        have h5 : C86.mC cs w⁻¹ *ᵥ (C86.mC cs w *ᵥ L x) = C86.mC cs w⁻¹ *ᵥ 0 := congrArg (fun v => C86.mC cs w⁻¹ *ᵥ v) hw
        rwa [mC_vec, inv_mul_cancel, C86.mC_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h5
      have h6 : e x = 0 := Subtype.ext h4
      exact e.map_eq_zero_iff.mp h6)⟩) (fun _ h => h)
  rw [finrank_bot, zero_add, Fintype.card_fin, Fintype.card_subtype] at h
  exact h

end Springer

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFD16 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

section Coord

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- the coordinates of the simple roots on `V ⊗ ℂ` -/
noncomputable def eV (B : Type) [Fintype B] : (ℂ ⊗[ℝ] (B →₀ ℝ)) ≃ₗ[ℂ] (B → ℂ) := (Algebra.TensorProduct.basis ℂ (Finsupp.basisSingleOne (R := ℝ) (ι := B))).equivFun

theorem eV_act (w : W) (x : ℂ ⊗[ℝ] (B →₀ ℝ)) : eV B (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) x) = (C86.mC cs w).mulVec (eV B x) := by
  have h := LinearMap.toMatrix_mulVec_repr (Algebra.TensorProduct.basis ℂ (Finsupp.basisSingleOne (R := ℝ) (ι := B))) (Algebra.TensorProduct.basis ℂ (Finsupp.basisSingleOne (R := ℝ) (ι := B)))
    (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)) x
  rw [LinearMap.toMatrix_baseChange] at h
  exact h.symm

/-- the eigenspace `ker (w - μ)` on `V ⊗ ℂ` -/
noncomputable def ES (μ : ℂ) (w : W) : Submodule ℂ (ℂ ⊗[ℝ] (B →₀ ℝ)) := Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)) μ

theorem mem_ES {μ : ℂ} {w : W} {x : ℂ ⊗[ℝ] (B →₀ ℝ)} : x ∈ ES cs μ w ↔ eV B x ∈ Eg cs μ w := by
  unfold ES
  rw [Module.End.mem_eigenspace_iff, mem_Eg, ← eV_act, ← map_smul]
  exact (eV B).injective.eq_iff.symm

theorem ES_fin (μ : ℂ) (w : W) : Module.finrank ℂ (ES cs μ w) = Module.finrank ℂ (Eg cs μ w) := by
  have h : (ES cs μ w).map (eV B).toLinearMap = Eg cs μ w := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (mem_ES cs).mp hx
    · intro hy; exact ⟨(eV B).symm y, (mem_ES cs).mpr (by rw [LinearEquiv.apply_symm_apply]; exact hy), LinearEquiv.apply_symm_apply _ _⟩
  rw [← h]; exact ((eV B).submoduleMap (ES cs μ w)).finrank_eq

end Coord

variable {Q : CoxFactor} (χ : Bicolouring Q.cs) {m : ℕ} (hm : 1 ≤ m)

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder F16.CPFVtx.linearOrder

noncomputable local instance instFD17 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

variable {Q : CoxFactor} (χ : Bicolouring Q.cs)

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder F16.CPFVtx.linearOrder

noncomputable local instance instFD18 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

variable {Q : CoxFactor} (χ : Bicolouring Q.cs)

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset

open scoped Classical

section Flags

variable {L : Type} [Fintype L] [SemilatticeInf L] [OrderTop L] (cd : L → ℕ)

/-- the lowest member of a flag that is written from the bottom to the top; the empty flag has the top element -/
def hd : List L → L
  | [] => ⊤
  | x :: _ => x

/-- the part of a function on flags with the lowest member `Z` -/
noncomputable def tl (Z : L) : (List L → ℂ) →ₗ[ℂ] (List L → ℂ) := LinearMap.funLeft ℂ ℂ (List.cons Z)

@[simp] theorem tl_app (Z : L) (c : List L → ℂ) (l : List L) : tl Z c l = c (Z :: l) := rfl

/-- the boundary map: the sum over the lowest member -/
noncomputable def dl : (List L → ℂ) →ₗ[ℂ] (List L → ℂ) := ∑ X : L, tl X

/-- `G p`: the functions on the flags `Z_p < … < Z_1 < ⊤`, `Z_i` of codimension `i`, for which the sum over each inner member `Z_i`, `i < p`, is `0` -/
noncomputable def G : ℕ → Submodule ℂ (List L → ℂ)
  | 0 => { carrier := {c | ∀ l, l ≠ [] → c l = 0}
           add_mem' := fun {a b} ha hb l hl => by rw [Pi.add_apply, ha l hl, hb l hl, add_zero]
           zero_mem' := fun l _ => rfl
           smul_mem' := fun r c hc l hl => by rw [Pi.smul_apply, hc l hl, smul_zero] }
  | p + 1 => { carrier := {c | c [] = 0 ∧ ∀ Z, (cd Z ≠ p + 1 → tl Z c = 0) ∧ tl Z c ∈ G p ∧ dl (tl Z c) = 0 ∧ ∀ l, ¬ Z < hd l → c (Z :: l) = 0}
               add_mem' := fun {a b} ha hb => ⟨by rw [Pi.add_apply, ha.1, hb.1, add_zero], fun Z => ⟨fun h => by rw [map_add, (ha.2 Z).1 h, (hb.2 Z).1 h, add_zero],
                 by rw [map_add]; exact Submodule.add_mem _ (ha.2 Z).2.1 (hb.2 Z).2.1, by rw [map_add, map_add, (ha.2 Z).2.2.1, (hb.2 Z).2.2.1, add_zero],
                 fun l h => by rw [Pi.add_apply, (ha.2 Z).2.2.2 l h, (hb.2 Z).2.2.2 l h, add_zero]⟩⟩
               zero_mem' := ⟨rfl, fun Z => ⟨fun _ => map_zero _, by rw [map_zero]; exact Submodule.zero_mem _, by rw [map_zero, map_zero], fun l _ => rfl⟩⟩
               smul_mem' := fun r c hc => ⟨by rw [Pi.smul_apply, hc.1, smul_zero], fun Z => ⟨fun h => by rw [map_smul, (hc.2 Z).1 h, smul_zero],
                 by rw [map_smul]; exact Submodule.smul_mem _ _ (hc.2 Z).2.1, by rw [map_smul, map_smul, (hc.2 Z).2.2.1, smul_zero],
                 fun l h => by rw [Pi.smul_apply, (hc.2 Z).2.2.2 l h, smul_zero]⟩⟩ }

theorem mem_G0 {c : List L → ℂ} : c ∈ G cd 0 ↔ ∀ l, l ≠ [] → c l = 0 := Iff.rfl

theorem mem_GS {p : ℕ} {c : List L → ℂ} : c ∈ G cd (p + 1) ↔ c [] = 0 ∧ ∀ Z, (cd Z ≠ p + 1 → tl Z c = 0) ∧ tl Z c ∈ G cd p ∧ dl (tl Z c) = 0 ∧ ∀ l, ¬ Z < hd l → c (Z :: l) = 0 := Iff.rfl

variable {cd} (h0 : cd ⊤ = 0)

/-- the restriction by a condition on the lowest member -/
noncomputable def rs (P : L → Prop) : (List L → ℂ) →ₗ[ℂ] (List L → ℂ) := LinearMap.pi fun l => if P (hd l) then LinearMap.proj l else 0

variable (a : L)

variable (ha : a ≠ ⊤) (hlt : ∀ x y : L, x < y → cd y < cd x) (hinf : ∀ x : L, ¬ x ≤ a → cd (x ⊓ a) = cd x + 1)

end Flags

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset

open scoped Classical

section Flags

variable {L : Type} [Fintype L] [SemilatticeInf L] [OrderTop L] (cd : L → ℕ)

theorem G_len : ∀ {p : ℕ} {c : List L → ℂ}, c ∈ G cd p → ∀ l, c l ≠ 0 → l.length = p
  | 0, c, h, [], _ => rfl
  | 0, c, h, x :: l, hl => absurd ((mem_G0 cd).mp h _ (List.cons_ne_nil _ _)) hl
  | p + 1, c, h, [], hl => absurd ((mem_GS cd).mp h).1 hl
  | p + 1, c, h, x :: l, hl => by rw [List.length_cons, G_len (((mem_GS cd).mp h).2 x).2.1 l hl]

instance G_fin (p : ℕ) : Module.Finite ℂ (G cd p) := by
  refine Module.Finite.of_injective ((LinearMap.funLeft ℂ ℂ (fun v : List.Vector L p => v.1)) ∘ₗ (G cd p).subtype) ?_
  intro c c' h
  refine Subtype.ext (funext fun l => ?_)
  by_cases hl : l.length = p
  · exact congrFun h ⟨l, hl⟩
  · have h1 : c.1 l = 0 := by by_contra hn; exact hl (G_len cd c.2 l hn)
    have h2 : c'.1 l = 0 := by by_contra hn; exact hl (G_len cd c'.2 l hn)
    rw [h1, h2]

/-- `H(Z)`: the functions on the maximal flags `Z = Z_p < … < Z_1 < ⊤` for which the sum over each inner member `Z_i`, `i < p`, is `0`. For `p ≥ 2` this is the top reduced homology of the
order complex of the open interval `(Z, ⊤)`, written on the maximal chains -/
noncomputable def Hf (Z : L) : Submodule ℂ (List L → ℂ) := G cd (cd Z) ⊓ LinearMap.ker (rs fun X => X ≠ Z)

/-- the functions on the flags with `p` members, all above `Z0` -/
noncomputable def Wf (Z0 : L) (p : ℕ) : Submodule ℂ (List L → ℂ) := G cd p ⊓ LinearMap.ker (rs fun X => ¬ Z0 ≤ X)

instance Hf_fin (Z : L) : Module.Finite ℂ (Hf cd Z) := Submodule.finiteDimensional_of_le (S₂ := G cd (cd Z)) inf_le_left

instance Wf_fin (Z : L) (p : ℕ) : Module.Finite ℂ (Wf cd Z p) := Submodule.finiteDimensional_of_le (S₂ := G cd p) inf_le_left

variable {cd}

variable (h0 : cd ⊤ = 0) (hlt : ∀ x y : L, x < y → cd y < cd x) (hat : ∀ Z : L, Z ≠ ⊤ → ∃ a, Z ≤ a ∧ a ≠ ⊤ ∧ ∀ x : L, ¬ x ≤ a → cd (x ⊓ a) = cd x + 1)

end Flags

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFD23 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

section Lat

variable {Q : CoxFactor} (S : Set Q.G)

/-- the flats in the flat `Y = Fix(S)` -/
abbrev LY : Type := {Z : Submodule ℝ (Q.B →₀ ℝ) // (∃ T, flatOf Q.cs T = Z) ∧ Z ≤ flatOf Q.cs S}

noncomputable instance LY_fin : Fintype (LY S) := by
  have : Finite (LY S) := Finite.of_injective (fun z : LY S => (⟨z.1, (mem_FL Q.cs).mpr z.2.1⟩ : FL Q.cs)) fun a b h => Subtype.ext (congrArg (fun z : FL Q.cs => z.1) h)
  exact Fintype.ofFinite _

noncomputable instance LY_inf : SemilatticeInf (LY S) := Subtype.semilatticeInf fun x y hx hy => ⟨by
  obtain ⟨T, rfl⟩ := hx.1; obtain ⟨T', rfl⟩ := hy.1; exact ⟨T ∪ T', flat_union Q.cs T T'⟩, inf_le_left.trans hx.2⟩

noncomputable instance LY_top : OrderTop (LY S) where
  top := ⟨flatOf Q.cs S, ⟨S, rfl⟩, le_rfl⟩
  le_top z := z.2.2

/-- the action of `N(Y)` on the flats in `Y` -/
noncomputable def mv (g : NY (flatOf Q.cs S)) (Z : LY S) : LY S := ⟨Z.1.map (σr Q.cs g.1), by
  obtain ⟨T, hT⟩ := Z.2.1
  refine ⟨{x | g.1⁻¹ * x * g.1 ∈ T}, ?_⟩
  ext y
  rw [mem_act, ← hT, mem_flat, mem_flat]
  constructor
  · intro h t ht
    have h1 := h (g.1 * t * g.1⁻¹) (by change g.1⁻¹ * (g.1 * t * g.1⁻¹) * g.1 ∈ T; rwa [show g.1⁻¹ * (g.1 * t * g.1⁻¹) * g.1 = t by group])
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply] at h1
    conv_rhs => rw [← h1]
    rw [F16.Glue.geometricRepresentation_inv_apply_apply]
  · intro h x hx
    have h1 := h _ hx
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_apply_inv_apply] at h1
    have h2 := congrArg (σr Q.cs g.1) h1
    rwa [F16.Glue.geometricRepresentation_apply_inv_apply, F16.Glue.geometricRepresentation_apply_inv_apply] at h2,
  (Submodule.map_mono Z.2.2).trans (le_of_eq g.2)⟩

noncomputable instance LY_act : MulAction (NY (flatOf Q.cs S)) (LY S) where
  smul := mv S
  one_smul Z := Subtype.ext (map_one Z.1)
  mul_smul a b Z := Subtype.ext (map_mul Z.1 a.1 b.1)

variable (χ : Bicolouring Q.cs) {m : ℕ} (hm : 1 ≤ m)

end Lat

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFD24 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY FCKOSZ Matrix

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFD25 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFD26 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY FCKOSZ Matrix

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFD27 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY FCKOSZ Matrix

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFD28 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

end FUSSFACES

end

section

set_option linter.all false

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY FCKOSZ Matrix

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

noncomputable local instance instFD29 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

end FUSSFACES

end

section

namespace FUSSFACES

open Finset F1 F16 F18 FUSS P1OF N3Mixed ROTCM FUSSRAY

open scoped Classical TensorProduct

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [-instance] Subtype.instLT Subtype.instLE Subtype.preorder Subtype.partialOrder

noncomputable local instance instFD9 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

noncomputable local instance (priority := 5000) decL {Q : CoxFactor} {m : ℕ} : DecidableEq (Lb (Q := Q) m) := fun a b => Classical.propDecidable (a = b)

end FUSSFACES

end
