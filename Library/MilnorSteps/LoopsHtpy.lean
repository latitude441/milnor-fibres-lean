/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.TurnHtpy

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Homotopies of four paths round a square

HAND PROOF. (1) `sq_path`: for a map `F` of a square the two ways from one corner to the opposite corner are homotopic: they are so in the square, which is contractible, and `F` keeps the homotopy. (2) `path_alg`: if `γ` is homotopic to `h₀`, and `h₀ κ'` to `κ h`, then `κ⁻¹ γ κ'` is homotopic to `h`, by the associative law and `κ⁻¹ κ ≃ 1`. (3) `hf_cont`, `ZQ_joint`: the half turn at a mirror and the paths with a moved coordinate `x_j`
are continuous in both variables together, from the formulas. (4) `reg_unif`: if a family of half turns is off the mirror of `b` for the parameter 0, it is so for all small parameters, because the parameters of the path and of the half turn are in compact intervals.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option linter.all false

open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open STARM (Lst)

open SOLM (IsSolm)

open CLSOL (RR mem_RR)

open CLHREAL (wC)

open Set (Icc)

local notation "I" => unitInterval

section Sq

variable {X : Type} [TopologicalSpace X]

/-- the path from `0` to `1` in `[0, 1]` -/
def idP : Path (0 : I) (1 : I) := ⟨⟨id, continuous_id⟩, rfl, rfl⟩

/-- the two ways round a square are homotopic -/
theorem sq_path (F : C(I × I, X)) {a b c d : X} (p : Path a b) (q : Path b c) (r : Path a d) (s : Path d c) (hp : ∀ t, p t = F (0, t)) (hq : ∀ t, q t = F (t, 1)) (hr : ∀ t, r t = F (t, 0)) (hs : ∀ t, s t = F (1, t)) :
    (p.trans q).Homotopic (r.trans s) := by
  obtain rfl : F (0, 0) = a := by rw [← hp 0, p.source]
  obtain rfl : F (0, 1) = b := by rw [← hp 1, p.target]
  obtain rfl : F (1, 1) = c := by rw [← hq 1, q.target]
  obtain rfl : F (1, 0) = d := by rw [← hr 1, r.target]
  let P1 : Path ((0 : I), (0 : I)) (0, 1) := (Path.refl 0).prod idP
  let Q1 : Path ((0 : I), (1 : I)) (1, 1) := idP.prod (Path.refl 1)
  let R1 : Path ((0 : I), (0 : I)) (1, 0) := idP.prod (Path.refl 0)
  let S1 : Path ((1 : I), (0 : I)) (1, 1) := (Path.refl 1).prod idP
  have e1 : p = P1.map F.continuous := by ext t; rw [hp t]; rfl
  have e2 : q = Q1.map F.continuous := by ext t; rw [hq t]; rfl
  have e3 : r = R1.map F.continuous := by ext t; rw [hr t]; rfl
  have e4 : s = S1.map F.continuous := by ext t; rw [hs t]; rfl
  haveI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  haveI : ContractibleSpace (I × I) := inferInstance
  have h : (P1.trans Q1).Homotopic (R1.trans S1) := SimplyConnectedSpace.paths_homotopic _ _
  have h2 := h.map F
  rw [e1, e2, e3, e4, ← Path.map_trans, ← Path.map_trans]
  exact h2

/-- the algebra of the four paths -/
theorem path_alg {a b a' b' : X} (κ : Path a b) (γ h0 : Path a a') (κ' : Path a' b') (h : Path b b') (h1 : γ.Homotopic h0) (h2 : (h0.trans κ').Homotopic (κ.trans h)) : ((κ.symm.trans γ).trans κ').Homotopic h := by
  have a1 : ((κ.symm.trans γ).trans κ').Homotopic (κ.symm.trans (γ.trans κ')) := ⟨Path.Homotopy.transAssoc _ _ _⟩
  have a2 : (κ.symm.trans (γ.trans κ')).Homotopic (κ.symm.trans (κ.trans h)) := (Path.Homotopic.refl _).hcomp ((h1.hcomp (Path.Homotopic.refl _)).trans h2)
  have a3 : ((κ.symm.trans κ).trans h).Homotopic (κ.symm.trans (κ.trans h)) := ⟨Path.Homotopy.transAssoc _ _ _⟩
  have a4 : ((Path.refl b).trans h).Homotopic ((κ.symm.trans κ).trans h) := Path.Homotopic.hcomp ⟨Path.Homotopy.reflSymmTrans κ⟩ (Path.Homotopic.refl _)
  have a5 : ((Path.refl b).trans h).Homotopic h := ⟨Path.Homotopy.reflTrans h⟩
  exact a1.trans (a2.trans (a3.symm.trans (a4.symm.trans a5)))

end Sq

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- `V_ℂ^reg`: the points of `V_ℂ` on no mirror -/
abbrev Rg (cs : CoxeterSystem M W) := {y : B → ℂ // ∀ b ∈ roots cs, pr M b y ≠ 0}

theorem hf_cont : Continuous fun q : (B → ℂ) × ℝ => hf M j q.1 q.2 := by
  unfold hf
  have h1 : Continuous fun q : (B → ℂ) × ℝ => pr M (simpleRoot j) q.1 := (pr M (simpleRoot j)).continuous.comp continuous_fst
  have h2 : Continuous fun q : (B → ℂ) × ℝ => Complex.exp (Real.pi * q.2 * Complex.I) - 1 := by fun_prop
  exact continuous_fst.add ((h2.mul h1).smul continuous_const)

theorem reg_unif {j : B} (b : B →₀ ℝ) (Φ : ℝ × ℝ → B → ℂ) (hΦ : Continuous Φ) {K : ℝ} (h0 : ∀ s ∈ Icc (0 : ℝ) K, ∀ t ∈ Icc (0 : ℝ) 1, pr M b (hf M j (Φ (0, s)) t) ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) K ×ˢ Icc (0 : ℝ) 1, pr M b (hf M j (Φ (δ, q.1)) q.2) ≠ 0 := by
  have hc : Continuous fun z : ℝ × (ℝ × ℝ) => pr M b (hf M j (Φ (z.1, z.2.1)) z.2.2) := by
    have h1 : Continuous fun z : ℝ × (ℝ × ℝ) => Φ (z.1, z.2.1) := hΦ.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (pr M b).continuous.comp ((hf_cont (M := M) (j := j)).comp (h1.prodMk (continuous_snd.comp continuous_snd)))
  exact (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) K ×ˢ Icc (0 : ℝ) 1)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun δ q => pr M b (hf M j (Φ (δ, q.1)) q.2) ≠ 0) fun q hq =>
    hc.continuousAt.eventually_ne (h0 q.1 hq.1 q.2 hq.2)

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ')

local notation "PP" => MP hM χ hm2 hst

theorem ZQ_joint (σ : Bool) (x : B → ℝ) (j : B) : Continuous fun q : ℝ × ℝ => ZQ χ m σ (Function.update x j q.1) q.2 := by
  unfold ZQ pC
  refine continuous_finsetSum _ fun l _ => ?_
  have h1 : Continuous fun q : ℝ × ℝ => Function.update x j q.1 l := by
    by_cases h : l = j
    · subst h; simp only [Function.update_self]; exact continuous_fst
    · simp only [Function.update_of_ne h]; exact continuous_const
  have h2 : Continuous fun q : ℝ × ℝ => al χ m * aQ χ m σ q.2 l := by unfold aQ; split_ifs <;> fun_prop
  have h3 : Continuous fun q : ℝ × ℝ => rp (al χ m * aQ χ m σ q.2 l) (TWM.fundW M l) := by
    unfold rp; exact ((Real.continuous_cos.comp h2).smul continuous_const).prodMk ((Real.continuous_sin.comp h2).smul continuous_const)
  exact h1.smul h3

end A

end PLZ5
