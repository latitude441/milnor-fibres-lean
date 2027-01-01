/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# The second homology lattice of a finite complex for a monomial group

HAND PROOF. The result (`unitProof_L101E3`): let `D = 30 m + 2` with `m ≥ 3` odd, and `Γ` the group of the monomial 3×3 matrices whose entries are the `D`-th
roots of unity with exponents `a_i`, `4 (a_i - a_j) = 0`. Let `K` be the kernel of the last boundary map of a finite 2-dimensional complex with an action of
`Γ`, with the properties that the structure lists (exactness below degree 2, stabilizers, Euler numbers of the fixed sets, connected fixed graphs). Then for
each prime `p` each indecomposable projective lattice of `Γ` over the `p`-adic integers is a summand of the completion of `K`, and the trace ideal of `K` is the
whole integral group ring.

(1) `faithful_trace`: if a finite group algebra over a field acts faithfully on a module, the trace ideal is the whole algebra. `lift_p`, `trace_padic` lift
this to the `p`-adic integers. `end_local`: an indecomposable projective lattice has a local endomorphism ring; the closure of the powers of an endomorphism is
a compact semigroup, so it contains an idempotent. So the trace ideal gives the lattice as a summand (`summand`, `pims_of_trace`). It remains to show that the
action on `K` mod `p` is faithful.

(2) If it is not, there are a subgroup `H` with the diagonal group in it and a character `θ` of `H` such that each `θ`-equivariant 2-cochain is a coboundary
(`char_of`).

(3) `count`, `count2`: let `f_i` be the dimension of the `θ`-equivariant `i`-cochains. Then `f_2 + f_0 ≤ f_1 + 3` for `p` odd and `≤ f_1 + 20` for `p = 2`.
Average over the subgroups of order prime to `p`. Then go up to `H` by steps: for an element `σ` over a smaller subgroup solve the equation `T_σ c' - c' = c`
(`prim`); the number of the obstructions bounds the loss in the step. For `p = 2` there are five such steps.

(4) `final_bound`: compute the `f_i` as means of the numbers of fixed cells, with a complex character that has the same kernel. The Euler number at 1 is then at
most the constant of (3) times `|H|` plus the sum of the absolute Euler numbers at the other elements.

(5) `num`: at most 24 elements other than 1 have a fixed space of dimension at least 2, at most 2304 have a fixed vector, and `|Γ| ≤ 96 D`. So for `D ≥ 92` the
bound of (4) is false. This is a contradiction, so the action is faithful.

(6) `trace_top`: the trace ideal is the whole ring at each prime, so it is the whole integral group ring (`E3_all`).

The facts on the permutations of three letters are finite checks by computation.

FIDELITY. Support file: it states no printed result of a paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace L101E8LT

open TensorProduct

def traceIdeal (A M : Type) [Ring A] [AddCommGroup M] [Module A M] : Submodule A A := ⨆ f : M →ₗ[A] A, LinearMap.range f

def Indec (A P : Type) [Ring A] [AddCommGroup P] [Module A P] : Prop :=
  Nontrivial P ∧ ∀ P₁ P₂ : Submodule A P, IsCompl P₁ P₂ → P₁ = ⊥ ∨ P₂ = ⊥

variable {Γ : Type} [Group Γ] {K : Type} [AddCommGroup K]

/-- `K ⊗ ℤ_p` with the action of `Γ` -/
noncomputable def loc (p : ℕ) [Fact p.Prime] (ρ : Representation ℤ Γ K) : Representation ℤ_[p] Γ (ℤ_[p] ⊗[ℤ] K) where
  toFun g := (ρ g).baseChange ℤ_[p]
  map_one' := by rw [map_one]; exact LinearMap.baseChange_id
  map_mul' g h := by rw [map_mul]; exact LinearMap.baseChange_comp _ _

/-- each projective indecomposable lattice of `Γ` over `ℤ_p` is a direct summand of `K ⊗ ℤ_p` -/
def Pims (p : ℕ) [Fact p.Prime] (ρ : Representation ℤ Γ K) : Prop :=
  ∀ (P : Type) [AddCommGroup P] [Module (MonoidAlgebra ℤ_[p] Γ) P], Module.Finite (MonoidAlgebra ℤ_[p] Γ) P → Module.Projective (MonoidAlgebra ℤ_[p] Γ) P →
    Indec (MonoidAlgebra ℤ_[p] Γ) P → ∃ (i : P →ₗ[MonoidAlgebra ℤ_[p] Γ] (loc p ρ).asModule) (r : (loc p ρ).asModule →ₗ[MonoidAlgebra ℤ_[p] Γ] P), r ∘ₗ i = LinearMap.id

end L101E8LT

namespace L101E8GRP

open Equiv

/-- exponents: `(a_0, a_1, a_2)` in `(Z/D)^3` with `4 (a_i - a_j) = 0` -/
def AA (D : ℕ) : AddSubgroup (Fin 3 → ZMod D) where
  carrier := {a | ∀ i j, 4 * (a i - a j) = 0}
  add_mem' {a b} ha hb i j := by
    have : 4 * ((a + b) i - (a + b) j) = 4 * (a i - a j) + 4 * (b i - b j) := by simp only [Pi.add_apply]; ring
    rw [this, ha, hb, add_zero]
  zero_mem' i j := by simp
  neg_mem' {a} ha i j := by
    have : 4 * ((-a) i - (-a) j) = -(4 * (a i - a j)) := by simp only [Pi.neg_apply]; ring
    rw [this, ha, neg_zero]

/-- the permutations act on the exponents -/
def act (D : ℕ) : Perm (Fin 3) →* MulAut (Multiplicative (AA D)) where
  toFun s := AddEquiv.toMultiplicative
    { toFun := fun a => ⟨fun i => a.1 (s⁻¹ i), fun i j => a.2 _ _⟩
      invFun := fun a => ⟨fun i => a.1 (s i), fun i j => a.2 _ _⟩
      left_inv := fun a => by ext i; simp
      right_inv := fun a => by ext i; simp
      map_add' := fun a b => rfl }
  map_one' := by ext a i; rfl
  map_mul' s t := by ext a i; simp [Perm.mul_apply]

/-- the group -/
abbrev Gam (D : ℕ) : Type := Multiplicative (AA D) ⋊[act D] Perm (Fin 3)

variable {D : ℕ}

/-- the exponent of the nonzero entry in row `i` -/
def ent (g : Gam D) (i : Fin 3) : ZMod D := (Multiplicative.toAdd g.left).1 i

/-- `ζ^a`, `ζ = exp(2 π i / D)` -/
noncomputable def zz (D : ℕ) (a : ZMod D) : ℂ := Complex.exp (2 * Real.pi * Complex.I / D) ^ a.val

/-- the monomial matrix of an element: column `j` has the entry `ζ^(a_i)` in the row `i = s j` -/
noncomputable def mat (g : Gam D) : Matrix (Fin 3) (Fin 3) ℂ := fun i j => if g.right j = i then zz D (ent g i) else 0

/-- the dimension of the space of the fixed vectors -/
noncomputable def fd (g : Gam D) : ℕ := Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (mat g) - 1))

end L101E8GRP

namespace L101E8E3

open Equiv L101E8GRP L101E8LT

/-- the sum of the coefficients -/
noncomputable def aug (Ω : Type) : (Ω →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun _ => 1

/-- INPUTS (A1), (A2): a finite 2-dimensional complex with the action of `Gam D` and with exact augmented chain complex below degree 2 -/
structure Cx (D : ℕ) where
  (Ω₀ Ω₁ Ω₂ : Type)
  [i0 : Fintype Ω₀] [i1 : Fintype Ω₁] [i2 : Fintype Ω₂]
  [a0 : MulAction (Gam D) Ω₀] [a1 : MulAction (Gam D) Ω₁] [a2 : MulAction (Gam D) Ω₂]
  d1 : (Ω₁ →₀ ℤ) →ₗ[ℤ] (Ω₀ →₀ ℤ)
  d2 : (Ω₂ →₀ ℤ) →ₗ[ℤ] (Ω₁ →₀ ℤ)
  eq1 : ∀ (g : Gam D) x, d1 (Finsupp.mapDomain (g • ·) x) = Finsupp.mapDomain (g • ·) (d1 x)
  eq2 : ∀ (g : Gam D) x, d2 (Finsupp.mapDomain (g • ·) x) = Finsupp.mapDomain (g • ·) (d2 x)
  ex0 : LinearMap.range d1 = LinearMap.ker (aug Ω₀)
  ex1 : LinearMap.range d2 = LinearMap.ker d1
  st0 : ∀ (g : Gam D) (v : Ω₀), g • v = v → 1 ≤ fd g
  st1 : ∀ (g : Gam D) (v : Ω₁), g • v = v → 2 ≤ fd g
  st2 : ∀ (g : Gam D) (v : Ω₂), g • v = v → 3 ≤ fd g
  euler : ∀ g : Gam D, (Nat.card (MulAction.fixedBy Ω₀ g) : ℤ) - Nat.card (MulAction.fixedBy Ω₁ g) + Nat.card (MulAction.fixedBy Ω₂ g) = 1 - (-((D : ℤ) - 1)) ^ fd g

attribute [instance] Cx.i0 Cx.i1 Cx.i2 Cx.a0 Cx.a1 Cx.a2

variable {D : ℕ} (C : Cx D)

/-- the lattice `K = H_2 = ker d2` with the action of `Gam D` -/
noncomputable def Cx.K : Representation ℤ (Gam D) (LinearMap.ker C.d2) where
  toFun g := (Finsupp.lmapDomain ℤ ℤ (fun v : C.Ω₂ => g • v)).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [Finsupp.lmapDomain_apply, C.eq2, hx, Finsupp.mapDomain_zero]
  map_one' := by
    ext1 x; apply Subtype.ext
    simp only [LinearMap.coe_restrict_apply, Finsupp.lmapDomain_apply, one_smul]; exact Finsupp.mapDomain_id
  map_mul' g h := by
    ext1 x; apply Subtype.ext
    simp only [LinearMap.coe_restrict_apply, Finsupp.lmapDomain_apply, Module.End.mul_apply, ← Finsupp.mapDomain_comp]
    congr 1; ext v; simp [mul_smul]

/-- INPUTS (A1), (A2) for the prime 2: the vertices are points of `E3 = ℂ^3`, not 0, and the fixed graph of an element with a fixed plane is connected -/
structure Cx2 (D : ℕ) extends Cx D where
  pos : Ω₀ → Fin 3 → ℂ
  pos_ne : ∀ v, pos v ≠ 0
  pos_inj : Function.Injective pos
  pos_eq : ∀ (g : Gam D) (v : Ω₀), pos (g • v) = (mat g).mulVec (pos v)
  con : ∀ g : Gam D, fd g = 2 → ∀ v v' : Ω₀, g • v = v → g • v' = v' →
    ∃ y : Ω₁ →₀ ℤ, (∀ e ∈ y.support, g • e = e) ∧ d1 y = Finsupp.single v 1 - Finsupp.single v' 1

/-- (1) every odd prime `p`: each projective indecomposable `ℤ_p[Γ]`-lattice is a direct summand of `K ⊗ ℤ_p`, `D = 30 m + 2`, `m ≥ 3` odd -/
def ODDPRIMES : Prop := ∀ m : ℕ, 3 ≤ m → Odd m → ∀ (C : Cx (30 * m + 2)) (p : ℕ) [Fact p.Prime], p ≠ 2 → Pims p C.K

/-- (2) the prime 2 -/
def PRIMETWO : Prop := ∀ m : ℕ, 3 ≤ m → Odd m → ∀ C : Cx2 (30 * m + 2), Pims 2 C.K

/-- (3) the trace ideal of `K` is the whole group ring `ℤ[Γ]` -/
def TRACE : Prop := ∀ m : ℕ, 3 ≤ m → Odd m → ∀ C : Cx2 (30 * m + 2), traceIdeal (MonoidAlgebra ℤ (Gam (30 * m + 2))) C.K.asModule = ⊤

def UNIT_L101E3 : Prop := ODDPRIMES ∧ PRIMETWO ∧ TRACE

end L101E8E3

section

namespace L101E8LT

open TensorProduct

variable {Γ : Type} [Group Γ] {K : Type} [AddCommGroup K]

theorem trace_top {A M : Type} [Ring A] [IsNoetherianRing A] [AddCommGroup M] [Module A M]
    (h : ∀ (P : Type) [AddCommGroup P] [Module A P], Module.Finite A P → Module.Projective A P → Indec A P → ∃ (i : P →ₗ[A] M) (r : M →ₗ[A] P), r ∘ₗ i = LinearMap.id) :
    traceIdeal A M = ⊤ := by
  by_contra hT
  set T := traceIdeal A M with hTd
  let S : Set (Submodule A A) := {Q' | ∃ Q, IsCompl Q Q' ∧ ¬ Q ≤ T}
  have hS : S.Nonempty := ⟨⊥, ⊤, isCompl_top_bot, fun hh => hT (top_le_iff.1 hh)⟩
  obtain ⟨Q', ⟨Q, hc, hQ⟩, hm⟩ := WellFounded.has_min (wellFounded_gt (α := Submodule A A)) S hS
  have hproj : Module.Projective A Q := Module.Projective.of_split Q.subtype (Submodule.projectionOnto Q Q' hc) (LinearMap.ext fun x => Submodule.projectionOnto_apply_left hc x)
  have hind : Indec A Q := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.nontrivial_iff_ne_bot]; rintro rfl; exact hQ bot_le
    · have key : ∀ P₁ P₂ : Submodule A Q, IsCompl P₁ P₂ → ¬ (P₁.map Q.subtype ≤ T) → P₂ = ⊥ := by
        intro P₁ P₂ hP h1
        have hle : ∀ P : Submodule A Q, P.map Q.subtype ≤ Q := fun P => Submodule.map_subtype_le Q P
        have hsup : P₁.map Q.subtype ⊔ P₂.map Q.subtype = Q := by rw [← Submodule.map_sup, hP.sup_eq_top, Submodule.map_subtype_top]
        have hinf : P₁.map Q.subtype ⊓ P₂.map Q.subtype = ⊥ := by
          rw [← Submodule.map_inf _ Q.injective_subtype, hP.inf_eq_bot, Submodule.map_bot]
        have hcc : IsCompl (P₁.map Q.subtype) (P₂.map Q.subtype ⊔ Q') := by
          constructor
          · rw [Submodule.disjoint_def]
            intro x hx1 hx2
            obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx2
            have hzQ : z ∈ Q := by
              have := Q.sub_mem (hle _ hx1) (hle _ hy); simpa using this
            have hz0 : z = 0 := (Submodule.disjoint_def.1 hc.disjoint) z hzQ hz
            subst hz0
            rw [add_zero] at hx1 ⊢
            exact (Submodule.mem_bot A).1 (hinf ▸ Submodule.mem_inf.2 ⟨hx1, hy⟩)
          · rw [codisjoint_iff, ← sup_assoc, hsup, hc.sup_eq_top]
        have hnot := hm _ ⟨_, hcc, h1⟩
        have h2 : P₂.map Q.subtype ≤ Q' := by
          by_contra hcon
          exact hnot (lt_of_le_of_ne le_sup_right fun he => hcon (he ▸ le_sup_left))
        have h3 : P₂.map Q.subtype = ⊥ := le_bot_iff.1 (hc.inf_eq_bot ▸ le_inf (hle _) h2)
        exact Submodule.map_injective_of_injective Q.injective_subtype (h3.trans (Submodule.map_bot _).symm)
      intro P₁ P₂ hP
      by_cases h1 : P₁.map Q.subtype ≤ T
      · refine Or.inl (key P₂ P₁ hP.symm fun h2 => hQ ?_)
        have hsup : P₁.map Q.subtype ⊔ P₂.map Q.subtype = Q := by rw [← Submodule.map_sup, hP.sup_eq_top, Submodule.map_subtype_top]
        rw [← hsup]; exact sup_le h1 h2
      · exact Or.inr (key P₁ P₂ hP h1)
  obtain ⟨i, r, hir⟩ := h Q inferInstance hproj hind
  refine hQ fun x hx => ?_
  refine (le_iSup (fun f : M →ₗ[A] A => LinearMap.range f) (Q.subtype ∘ₗ r)) ⟨i ⟨x, hx⟩, ?_⟩
  have := LinearMap.congr_fun hir ⟨x, hx⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
  simp [this]

section glob

variable [Finite Γ]

/-- a functional on `K` gives a linear map to the group ring -/
noncomputable def lift {A V : Type} [CommRing A] [AddCommGroup V] [Module A V] (ρ : Representation A Γ V) (φ : V →ₗ[A] A) : ρ.asModule →ₗ[MonoidAlgebra A Γ] MonoidAlgebra A Γ :=
  haveI := Fintype.ofFinite Γ
  MonoidAlgebra.equivariantOfLinearOfComm
    { toFun := fun x => ∑ g : Γ, MonoidAlgebra.single g (φ (ρ g⁻¹ (ρ.asModuleEquiv x)))
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum] }
    (fun h x => by
      have e : ρ.asModuleEquiv (MonoidAlgebra.single h (1 : A) • x) = ρ h (ρ.asModuleEquiv x) := by
        rw [Representation.asModuleEquiv_map_smul]; simp
      simp only [LinearMap.coe_mk, AddHom.coe_mk, e, smul_eq_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
      refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_).symm
      simp only [Equiv.coe_mulLeft, mul_inv_rev, map_mul, Module.End.mul_apply]
      rw [← Module.End.mul_apply (ρ h⁻¹) (ρ h), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply])

theorem lift_coeff {A V : Type} [CommRing A] [AddCommGroup V] [Module A V] (ρ : Representation A Γ V) (φ : V →ₗ[A] A) (x : ρ.asModule) (g : Γ) : (lift ρ φ x).coeff g = φ (ρ g⁻¹ (ρ.asModuleEquiv x)) := by
  classical
  have := Fintype.ofFinite Γ
  have e : lift ρ φ x = ∑ g : Γ, MonoidAlgebra.single g (φ (ρ g⁻¹ (ρ.asModuleEquiv x))) := by
    unfold lift; simp only [MonoidAlgebra.equivariantOfLinearOfComm_apply, LinearMap.coe_mk, AddHom.coe_mk]; exact Finset.sum_congr (by congr!) fun _ _ => rfl
  rw [e, MonoidAlgebra.coeff_sum]
  simp [Finsupp.single_apply]

instance finMA (A : Type) [CommRing A] : Module.Finite A (MonoidAlgebra A Γ) := by
  have := Fintype.ofFinite Γ
  exact Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv A).symm

instance noethMA (A : Type) [CommRing A] [IsNoetherianRing A] : IsNoetherianRing (MonoidAlgebra A Γ) :=
  isNoetherian_of_tower A (isNoetherian_of_isNoetherianRing_of_finite A _)

/-- the value of the map of `lift` on the reductions modulo `p` -/
theorem approx (p : ℕ) [Fact p.Prime] [Module.Free ℤ K] (ρ : Representation ℤ Γ K) (f : (loc p ρ).asModule →ₗ[MonoidAlgebra ℤ_[p] Γ] MonoidAlgebra ℤ_[p] Γ) (x : K) :
    ∃ j ∈ traceIdeal (MonoidAlgebra ℤ Γ) ρ.asModule, MonoidAlgebra.mapRingHom Γ (PadicInt.toZMod (p := p)) (f ((loc p ρ).asModuleEquiv.symm (1 ⊗ₜ x))) = MonoidAlgebra.mapRingHom Γ (Int.castRingHom (ZMod p)) j := by
  classical
  let b := Module.Free.chooseBasis ℤ K
  let f1 : K → ℤ_[p] := fun y => (f ((loc p ρ).asModuleEquiv.symm (1 ⊗ₜ y))).coeff 1
  let φ : K →ₗ[ℤ] ℤ := b.constr ℤ fun i => Function.surjInv (ZMod.intCast_surjective (n := p)) (PadicInt.toZMod (f1 (b i)))
  have f1add : ∀ y z, f1 (y + z) = f1 y + f1 z := fun y z => by simp [f1, TensorProduct.tmul_add]
  let f2 : K →ₗ[ℤ] ZMod p := (((PadicInt.toZMod (p := p)).toAddMonoidHom.comp (AddMonoidHom.mk' f1 f1add))).toIntLinearMap
  have hφ : ∀ y, ((φ y : ℤ) : ZMod p) = PadicInt.toZMod (f1 y) := by
    have : (Int.castAddHom (ZMod p)).toIntLinearMap ∘ₗ φ = f2 := by
      refine b.ext fun i => ?_
      simp [φ, f2, Function.surjInv_eq]
    intro y; exact LinearMap.congr_fun this y
  refine ⟨lift ρ φ (ρ.asModuleEquiv.symm x), (le_iSup (fun f : ρ.asModule →ₗ[MonoidAlgebra ℤ Γ] MonoidAlgebra ℤ Γ => LinearMap.range f) (lift ρ φ)) ⟨_, rfl⟩, ?_⟩
  ext g
  rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_mapRingHom]
  simp only [lift_coeff, LinearEquiv.apply_symm_apply]
  have h1 : f ((loc p ρ).asModuleEquiv.symm (1 ⊗ₜ (ρ g⁻¹ x))) = MonoidAlgebra.single g⁻¹ 1 * f ((loc p ρ).asModuleEquiv.symm (1 ⊗ₜ x)) := by
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    apply (loc p ρ).asModuleEquiv.injective
    rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Representation.asAlgebraHom_single, one_smul]
    exact (LinearMap.baseChange_tmul _ _ _).symm
  have h2 : f1 (ρ g⁻¹ x) = (f ((loc p ρ).asModuleEquiv.symm (1 ⊗ₜ x))).coeff g := by
    simp only [f1]; rw [h1]; simp [MonoidAlgebra.coeff_single_mul_apply]
  rw [← h2]
  simpa using (hφ (ρ g⁻¹ x)).symm

theorem mod_p (p : ℕ) [Fact p.Prime] [Module.Free ℤ K] (ρ : Representation ℤ Γ K) (hT : traceIdeal (MonoidAlgebra ℤ_[p] Γ) (loc p ρ).asModule = ⊤) :
    ∃ j ∈ traceIdeal (MonoidAlgebra ℤ Γ) ρ.asModule, ∃ s : MonoidAlgebra ℤ Γ, 1 - j = (p : ℤ) • s := by
  classical
  set J := traceIdeal (MonoidAlgebra ℤ Γ) ρ.asModule
  let S : AddSubgroup (MonoidAlgebra (ZMod p) Γ) := J.toAddSubgroup.map (MonoidAlgebra.mapRingHom Γ (Int.castRingHom (ZMod p))).toAddMonoidHom
  have hf : ∀ (f : (loc p ρ).asModule →ₗ[MonoidAlgebra ℤ_[p] Γ] MonoidAlgebra ℤ_[p] Γ) (y : ℤ_[p] ⊗[ℤ] K), MonoidAlgebra.mapRingHom Γ (PadicInt.toZMod (p := p)) (f ((loc p ρ).asModuleEquiv.symm y)) ∈ S := by
    intro f y
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, map_add]; exact S.add_mem hy hz
    | tmul a x =>
      obtain ⟨j, hj, e⟩ := approx p ρ f x
      have h1 : (loc p ρ).asModuleEquiv.symm (a ⊗ₜ x) = (MonoidAlgebra.single 1 a : MonoidAlgebra ℤ_[p] Γ) • (loc p ρ).asModuleEquiv.symm (1 ⊗ₜ x) := by
        apply (loc p ρ).asModuleEquiv.injective
        rw [Representation.asModuleEquiv_map_smul]
        simp [TensorProduct.smul_tmul']
      rw [h1, map_smul, smul_eq_mul, map_mul, e]
      obtain ⟨n, hn⟩ := ZMod.intCast_surjective (PadicInt.toZMod a)
      refine ⟨n • j, J.toAddSubgroup.zsmul_mem hj _, ?_⟩
      have e3 : (MonoidAlgebra.mapRingHom Γ (Int.castRingHom (ZMod p))).toAddMonoidHom (n • j) = n • MonoidAlgebra.mapRingHom Γ (Int.castRingHom (ZMod p)) j := map_zsmul _ n j
      rw [e3]
      ext g
      rw [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_mapRingHom, zsmul_eq_mul, hn]
      simp [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_single_mul_apply]
  have h1 : (1 : MonoidAlgebra ℤ_[p] Γ) ∈ traceIdeal (MonoidAlgebra ℤ_[p] Γ) (loc p ρ).asModule := hT ▸ Submodule.mem_top
  have h2 : ∀ z ∈ traceIdeal (MonoidAlgebra ℤ_[p] Γ) (loc p ρ).asModule, MonoidAlgebra.mapRingHom Γ (PadicInt.toZMod (p := p)) z ∈ S := by
    intro z hz
    induction hz using Submodule.iSup_induction' with
    | mem f x hx => obtain ⟨y, rfl⟩ := hx; exact hf f ((loc p ρ).asModuleEquiv y)
    | zero => simp [S.zero_mem]
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  obtain ⟨j, hj, e⟩ := h2 1 h1
  refine ⟨j, hj, ?_⟩
  have h3 : ∀ g, (p : ℤ) ∣ (1 - j : MonoidAlgebra ℤ Γ).coeff g := by
    intro g
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have e' : MonoidAlgebra.mapRingHom Γ (Int.castRingHom (ZMod p)) (1 - j) = 0 := by
      rw [map_sub, map_one, sub_eq_zero, ← map_one (MonoidAlgebra.mapRingHom Γ (PadicInt.toZMod (p := p)))]; exact e.symm
    have := congrArg (fun z => MonoidAlgebra.coeff z g) e'
    rw [MonoidAlgebra.coeff_mapRingHom] at this; exact this
  have := Fintype.ofFinite Γ
  choose c hc using h3
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm c), ?_⟩
  ext g; rw [hc g, MonoidAlgebra.coeff_smul_apply]; rfl

theorem no_div {Q : Type} [AddCommGroup Q] [Module.Finite ℤ Q] (h : ∀ p : ℕ, p.Prime → ∀ x : Q, ∃ y : Q, x = p • y) : ∀ x : Q, x = 0 := by
  have h2 : (⊤ : Submodule ℤ Q) ≤ (Ideal.span {(2 : ℤ)}) • ⊤ := fun x _ => by
    obtain ⟨y, rfl⟩ := h 2 Nat.prime_two x
    rw [← natCast_zsmul]; exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  obtain ⟨r, hr, h0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _ Module.Finite.fg_top h2
  have hr0 : r.natAbs ≠ 0 := by
    intro hh; rw [Int.natAbs_eq_zero] at hh; subst hh
    rw [Ideal.mem_span_singleton] at hr; omega
  have key : ∀ n : ℕ, n ≠ 0 → (∀ x : Q, n • x = 0) → ∀ x : Q, x = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hx x
      by_cases h1 : n = 1
      · simpa [h1] using hx x
      · obtain ⟨q, hq, k, rfl⟩ := Nat.exists_prime_and_dvd h1
        have hk : k ≠ 0 := by rintro rfl; simp at hn
        refine ih k (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk) hq.one_lt) hk (fun y => ?_) x
        obtain ⟨z, rfl⟩ := h q hq y
        rw [smul_smul, mul_comm]; exact hx z
  refine key _ hr0 fun x => ?_
  have := h0 x trivial
  rcases Int.natAbs_eq r with e | e <;> rw [e] at this
  · simpa using this
  · simpa using this

/-- THE LOCAL TEST -/
theorem local_test [Module.Free ℤ K] (ρ : Representation ℤ Γ K) (h : ∀ (p : ℕ) [Fact p.Prime], Pims p ρ) : traceIdeal (MonoidAlgebra ℤ Γ) ρ.asModule = ⊤ := by
  set J := traceIdeal (MonoidAlgebra ℤ Γ) ρ.asModule
  have hp : ∀ p : ℕ, p.Prime → ∃ j ∈ J, ∃ s : MonoidAlgebra ℤ Γ, 1 - j = (p : ℤ) • s := fun p hp => by
    have := Fact.mk hp
    exact mod_p p ρ (trace_top fun P _ _ => h p P)
  have hfin : Module.Finite ℤ (MonoidAlgebra ℤ Γ ⧸ J) := Module.Finite.of_surjective ((J.mkQ).restrictScalars ℤ) J.mkQ_surjective
  have := no_div (Q := MonoidAlgebra ℤ Γ ⧸ J) fun p hq x => by
    obtain ⟨x, rfl⟩ := J.mkQ_surjective x
    obtain ⟨j, hj, s, e⟩ := hp p hq
    refine ⟨J.mkQ (x * s), ?_⟩
    have e2 : x = x * j + p • (x * s) := by
      have : x * (1 - j) = x * ((p : ℤ) • s) := by rw [e]
      rw [mul_sub, mul_one, mul_smul_comm, natCast_zsmul] at this
      rw [← this]; abel
    conv_lhs => rw [e2]
    rw [map_add, map_nsmul]
    have : J.mkQ (x * j) = 0 := by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact J.smul_mem x hj
    rw [this, zero_add]
  rw [eq_top_iff]; intro x _
  have := this (J.mkQ x)
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

end glob

end L101E8LT

end

section

namespace L101E8LT

open TensorProduct

variable {Γ : Type} [Group Γ] [Finite Γ]

theorem trace_right {A M : Type} [Ring A] [AddCommGroup M] [Module A M] : ∀ t ∈ traceIdeal A M, ∀ a, t * a ∈ traceIdeal A M := by
  intro t ht a
  induction ht using Submodule.iSup_induction' with
  | mem f x hx =>
    obtain ⟨y, rfl⟩ := hx
    exact (le_iSup (fun f : M →ₗ[A] A => LinearMap.range f) ((LinearMap.toSpanSingleton A A a) ∘ₗ f)) ⟨y, by simp⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy

theorem faithful_trace {k V : Type} [Field k] [AddCommGroup V] [Module k V] (ρ : Representation k Γ V)
    (hf : ∀ z : MonoidAlgebra k Γ, ρ.asAlgebraHom z = 0 → z = 0) : traceIdeal (MonoidAlgebra k Γ) ρ.asModule = ⊤ := by
  classical
  have := Fintype.ofFinite Γ
  set T := traceIdeal (MonoidAlgebra k Γ) ρ.asModule with hTd
  by_contra hT
  have hT' : T.restrictScalars k < ⊤ := lt_top_iff_ne_top.2 fun h => hT (by
    rw [eq_top_iff]; intro x _
    have : x ∈ T.restrictScalars k := h ▸ Submodule.mem_top
    exact this)
  obtain ⟨l, hl0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ hT'
  let z : MonoidAlgebra k Γ := ∑ g : Γ, MonoidAlgebra.single g⁻¹ (l (MonoidAlgebra.single g 1))
  have hz : ∀ x : MonoidAlgebra k Γ, (z * x).coeff 1 = l x := by
    intro x
    have hx : x = ∑ g : Γ, x.coeff g • MonoidAlgebra.single g (1 : k) := by
      ext h; simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]
    have h1 : (z * x).coeff 1 = ∑ g : Γ, l (MonoidAlgebra.single g 1) * x.coeff g := by
      simp only [z, Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, MonoidAlgebra.coeff_single_mul_apply, inv_inv, mul_one]
    rw [h1]; conv_rhs => rw [hx]
    rw [map_sum]; exact Finset.sum_congr rfl fun g _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hz0 : z ≠ 0 := by
    intro h; apply hl0; ext x; simp [← hz, h]
  have hzT : ∀ t ∈ T, z * t = 0 := by
    intro t ht; ext h
    have h2 : (z * (t * MonoidAlgebra.single h⁻¹ 1)).coeff 1 = (z * t).coeff h := by
      rw [← mul_assoc]; simp
    rw [← h2, hz]; simpa using hl (show t * MonoidAlgebra.single h⁻¹ 1 ∈ T.restrictScalars k from trace_right t ht _)
  refine hz0 (hf z (LinearMap.ext fun m => ?_))
  rw [LinearMap.zero_apply, ← Module.forall_dual_apply_eq_zero_iff k]
  intro μ
  have h3 := hzT (lift ρ μ (ρ.asModuleEquiv.symm m)) ((le_iSup (fun f : ρ.asModule →ₗ[MonoidAlgebra k Γ] MonoidAlgebra k Γ => LinearMap.range f) (lift ρ μ)) ⟨_, rfl⟩)
  rw [← smul_eq_mul, ← map_smul] at h3
  have h4 := lift_coeff ρ μ (z • ρ.asModuleEquiv.symm m) 1
  rw [h3, Representation.asModuleEquiv_map_smul] at h4
  simpa using h4.symm

/-- `K ⊗ F_p` with the action of `Γ` -/
noncomputable def red {K : Type} [AddCommGroup K] (p : ℕ) (ρ : Representation ℤ Γ K) : Representation (ZMod p) Γ (ZMod p ⊗[ℤ] K) where
  toFun g := (ρ g).baseChange (ZMod p)
  map_one' := by rw [map_one]; exact LinearMap.baseChange_id
  map_mul' g h := by rw [map_mul]; exact LinearMap.baseChange_comp _ _

/-- the general form: `A → F_p` a surjective ring map; the trace ideal of `K ⊗ F_p` is the reduction of that of `K ⊗ A` -/
theorem lift_p {K : Type} [AddCommGroup K] [Module.Free ℤ K] (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] (π : A →+* ZMod p) (hπ : Function.Surjective π) (ρ : Representation ℤ Γ K)
    (ρA : Representation A Γ (A ⊗[ℤ] K)) (hρ : ∀ g, ρA g = (ρ g).baseChange A)
    (hT : traceIdeal (MonoidAlgebra (ZMod p) Γ) (red p ρ).asModule = ⊤) : ∃ j ∈ traceIdeal (MonoidAlgebra A Γ) ρA.asModule, MonoidAlgebra.mapRingHom Γ π j = 1 := by
  classical
  set J := traceIdeal (MonoidAlgebra A Γ) ρA.asModule
  let S : AddSubgroup (MonoidAlgebra (ZMod p) Γ) := J.toAddSubgroup.map (MonoidAlgebra.mapRingHom Γ π).toAddMonoidHom
  let b := Module.Free.chooseBasis ℤ K
  have hf : ∀ (f : (red p ρ).asModule →ₗ[MonoidAlgebra (ZMod p) Γ] MonoidAlgebra (ZMod p) Γ) (y : ZMod p ⊗[ℤ] K), f ((red p ρ).asModuleEquiv.symm y) ∈ S := by
    intro f y
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add]; exact S.add_mem hy hz
    | tmul a x =>
      obtain ⟨a, rfl⟩ := hπ a
      let f1 : (ZMod p ⊗[ℤ] K) → ZMod p := fun y => (f ((red p ρ).asModuleEquiv.symm y)).coeff 1
      let ψ : A ⊗[ℤ] K →ₗ[A] A := (b.baseChange A).constr A fun i => Function.surjInv hπ (f1 (1 ⊗ₜ b i))
      have hψ : ∀ (c : A) (y : K), π (ψ (c ⊗ₜ y)) = f1 (π c ⊗ₜ y) := by
        have f1add : ∀ y z, f1 (y + z) = f1 y + f1 z := fun y z => by simp [f1]
        have f1s : ∀ (c : ZMod p) y, f1 (c • y) = c * f1 y := fun c y => by
          have : (red p ρ).asModuleEquiv.symm (c • y) = c • (red p ρ).asModuleEquiv.symm y := map_smul _ _ _
          simp only [f1]
          rw [this, ← algebraMap_smul (MonoidAlgebra (ZMod p) Γ) c, map_smul]
          simp [MonoidAlgebra.coeff_single_mul_apply]
        intro c y
        have e1 : c ⊗ₜ[ℤ] y = c • ((1 : A) ⊗ₜ[ℤ] y) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have e2 : π c ⊗ₜ[ℤ] y = π c • ((1 : ZMod p) ⊗ₜ[ℤ] y) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [e1, e2, f1s, map_smul, smul_eq_mul, map_mul]
        congr 1
        let u : K →+ ZMod p := AddMonoidHom.mk' (fun y => π (ψ (1 ⊗ₜ y))) fun y z => by rw [TensorProduct.tmul_add, map_add, map_add]
        let v : K →+ ZMod p := AddMonoidHom.mk' (fun y => f1 (1 ⊗ₜ y)) fun y z => by rw [TensorProduct.tmul_add, f1add]
        have : u.toIntLinearMap = v.toIntLinearMap := b.ext fun i => by
          simp only [u, v, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply, ψ]
          rw [← Module.Basis.baseChange_apply A b i, Module.Basis.constr_basis, Function.surjInv_eq hπ]
        exact LinearMap.congr_fun this y
      refine ⟨lift ρA ψ (ρA.asModuleEquiv.symm (a ⊗ₜ x)), (le_iSup (fun f : ρA.asModule →ₗ[MonoidAlgebra A Γ] MonoidAlgebra A Γ => LinearMap.range f) (lift ρA ψ)) ⟨_, rfl⟩, ?_⟩
      ext g
      have h1 : f ((red p ρ).asModuleEquiv.symm (π a ⊗ₜ (ρ g⁻¹ x))) = MonoidAlgebra.single g⁻¹ 1 * f ((red p ρ).asModuleEquiv.symm (π a ⊗ₜ x)) := by
        rw [← smul_eq_mul, ← map_smul]
        congr 1
        apply (red p ρ).asModuleEquiv.injective
        rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Representation.asAlgebraHom_single, one_smul]
        exact (LinearMap.baseChange_tmul _ _ _).symm
      have h2 : f1 (π a ⊗ₜ ρ g⁻¹ x) = (f ((red p ρ).asModuleEquiv.symm (π a ⊗ₜ x))).coeff g := by
        simp only [f1]; rw [h1]; simp [MonoidAlgebra.coeff_single_mul_apply]
      rw [← h2]
      change (MonoidAlgebra.mapRingHom Γ π _).coeff g = _
      rw [MonoidAlgebra.coeff_mapRingHom]
      change π ((lift ρA ψ (ρA.asModuleEquiv.symm (a ⊗ₜ x))).coeff g) = _
      rw [lift_coeff, LinearEquiv.apply_symm_apply, hρ, LinearMap.baseChange_tmul, hψ]
  have h1 : (1 : MonoidAlgebra (ZMod p) Γ) ∈ traceIdeal (MonoidAlgebra (ZMod p) Γ) (red p ρ).asModule := hT ▸ Submodule.mem_top
  have h2 : ∀ z ∈ traceIdeal (MonoidAlgebra (ZMod p) Γ) (red p ρ).asModule, z ∈ S := by
    intro z hz
    induction hz using Submodule.iSup_induction' with
    | mem f x hx => obtain ⟨y, rfl⟩ := hx; exact hf f ((red p ρ).asModuleEquiv y)
    | zero => exact S.zero_mem
    | add x y _ _ hx hy => exact S.add_mem hx hy
  obtain ⟨j, hj, e⟩ := h2 1 h1
  exact ⟨j, hj, e⟩

/-- faithful reduction modulo `p` gives trace ideal the whole ring over `ℤ_p` -/
theorem trace_padic {K : Type} [AddCommGroup K] [Module.Free ℤ K] (p : ℕ) [Fact p.Prime] (ρ : Representation ℤ Γ K)
    (hf : ∀ z : MonoidAlgebra (ZMod p) Γ, (red p ρ).asAlgebraHom z = 0 → z = 0) : traceIdeal (MonoidAlgebra ℤ_[p] Γ) (loc p ρ).asModule = ⊤ := by
  classical
  obtain ⟨j, hj, e⟩ := lift_p p (PadicInt.toZMod (p := p)) (ZMod.ringHom_surjective _) ρ (loc p ρ) (fun _ => rfl) (faithful_trace (red p ρ) hf)
  set T := traceIdeal (MonoidAlgebra ℤ_[p] Γ) (loc p ρ).asModule
  have h1 : (⊤ : Submodule ℤ_[p] (MonoidAlgebra ℤ_[p] Γ)) ≤ T.restrictScalars ℤ_[p] ⊔ (IsLocalRing.maximalIdeal ℤ_[p]) • ⊤ := by
    intro x _
    have hx : x = x * j + x * (1 - j) := by rw [mul_sub, mul_one]; abel
    rw [hx]
    refine Submodule.add_mem_sup (show x * j ∈ T from T.smul_mem x hj) ?_
    have h2 : ∀ y : MonoidAlgebra ℤ_[p] Γ, MonoidAlgebra.mapRingHom Γ (PadicInt.toZMod (p := p)) y = 0 → y ∈ (IsLocalRing.maximalIdeal ℤ_[p]) • (⊤ : Submodule ℤ_[p] (MonoidAlgebra ℤ_[p] Γ)) := by
      intro y hy
      have := Fintype.ofFinite Γ
      have e3 : y = ∑ g : Γ, y.coeff g • MonoidAlgebra.single g (1 : ℤ_[p]) := by
        ext h; simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]
      rw [e3]
      refine Submodule.sum_mem _ fun g _ => Submodule.smul_mem_smul ?_ trivial
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
      have := congrArg (fun z => MonoidAlgebra.coeff z g) hy
      rw [MonoidAlgebra.coeff_mapRingHom] at this; exact this
    exact h2 _ (by rw [map_mul, map_sub, map_one, e, sub_self, mul_zero])
  have h3 := Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top) (IsLocalRing.maximalIdeal_le_jacobson _) h1
  rw [eq_top_iff]; intro x _; exact h3 trivial

end L101E8LT

end

section

namespace L101E8CORE

variable {k : Type} [Field k] {G : Type} [Group G]

/-- precomposition with `g` -/
def T {Ω : Type} [MulAction G Ω] (g : G) : (Ω → k) →ₗ[k] (Ω → k) where
  toFun f := fun x => f (g • x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem T_apply {Ω : Type} [MulAction G Ω] (g : G) (f : Ω → k) (x : Ω) : T g f x = f (g • x) := rfl

theorem T_mul {Ω : Type} [MulAction G Ω] (g h : G) (f : Ω → k) : T (g * h) f = T h (T g f) := by ext x; simp [mul_smul]

theorem T_one {Ω : Type} [MulAction G Ω] (f : Ω → k) : T (1 : G) f = f := by ext x; simp

/-- the functions with `f (g x) = θ(g) f(x)` for `g` in the set `S` -/
def EqF {Ω : Type} [MulAction G Ω] (S : Set G) (θ : G → k) : Submodule k (Ω → k) where
  carrier := {f | ∀ g ∈ S, T g f = θ g • f}
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg, smul_add]
  zero_mem' g _ := by rw [map_zero, smul_zero]
  smul_mem' c f hf g hg := by rw [map_smul, hf g hg, smul_comm]

section avg

variable {Ω : Type} [MulAction G Ω] (R : Subgroup G) [Fintype R] (θ : G →* k)

/-- the average over a finite subgroup -/
noncomputable def av : (Ω → k) →ₗ[k] (Ω → k) := ((Fintype.card R : k)⁻¹) • ∑ r : R, θ (r : G)⁻¹ • T (r : G)

theorem th_inv (g : G) : θ g * θ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

theorem th_ne (g : G) : θ g ≠ 0 := left_ne_zero_of_mul_eq_one (th_inv θ g)

theorem av_apply (f : Ω → k) : av R θ f = ((Fintype.card R : k)⁻¹) • ∑ r : R, θ (r : G)⁻¹ • T (r : G) f := by
  simp [av, LinearMap.sum_apply]

theorem av_mem (f : Ω → k) : av R θ f ∈ EqF (R : Set G) θ := by
  intro g hg
  have e : ∀ S : Ω → k, θ g • ((Fintype.card R : k)⁻¹ • S) = (Fintype.card R : k)⁻¹ • (θ g • S) := fun S => smul_comm _ _ _
  rw [av_apply, map_smul, e]
  congr 1
  rw [map_sum]
  refine Eq.trans ?_ (Finset.smul_sum (r := θ g) (s := Finset.univ) (f := fun r : R => θ (r : G)⁻¹ • T (r : G) f)).symm
  refine Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : R)) _ _ fun r => ?_
  rw [map_smul, ← T_mul, smul_smul]
  congr 1
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_inv_rev, map_mul]
  rw [← mul_assoc, th_inv, one_mul]

theorem av_fix (hR : (Fintype.card R : k) ≠ 0) {f : Ω → k} (hf : f ∈ EqF (R : Set G) θ) : av R θ f = f := by
  rw [av_apply]
  have : ∀ r : R, θ (r : G)⁻¹ • T (r : G) f = f := fun r => by rw [hf r r.2, smul_smul, mul_comm, th_inv, one_smul]
  rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hR, one_smul]

theorem av_eq {f : Ω → k} {S : Set G} (n : ∀ r ∈ R, ∀ s ∈ S, r * s * r⁻¹ ∈ S) (hf : f ∈ EqF S θ) : av R θ f ∈ EqF S θ := by
  intro s hs
  have e : ∀ S : Ω → k, θ s • ((Fintype.card R : k)⁻¹ • S) = (Fintype.card R : k)⁻¹ • (θ s • S) := fun S => smul_comm _ _ _
  rw [av_apply, map_smul, e]
  congr 1
  rw [map_sum]
  refine Eq.trans ?_ (Finset.smul_sum (r := θ s) (s := Finset.univ) (f := fun r : R => θ (r : G)⁻¹ • T (r : G) f)).symm
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : (r : G) * s = ((r : G) * s * (r : G)⁻¹) * r := by group
  rw [map_smul, ← T_mul, h1, T_mul, hf _ (n r r.2 s hs), map_smul, smul_smul, smul_smul]
  congr 1
  rw [map_mul, map_mul, mul_comm (θ s)]
  calc _ = θ (r : G)⁻¹ * θ s * (θ r * θ (r : G)⁻¹) := by ring
    _ = _ := by rw [th_inv, mul_one]

variable {Ω' : Type} [MulAction G Ω']

theorem av_comm (d : (Ω → k) →ₗ[k] (Ω' → k)) (hd : ∀ (g : G) f, d (T g f) = T g (d f)) (f : Ω → k) : d (av R θ f) = av R θ (d f) := by
  simp only [av_apply, map_smul, map_sum, hd]

end avg

section cyc

variable {Ω : Type} [MulAction G Ω]

/-- the explicit primitive: if `N c = 0`, `Σ T^i u = 1` off `Z`, `c = 0` on `Z` -/
theorem prim (σ : G) (q : ℕ) (hσ : σ ^ q = 1) (c u : Ω → k) (hN : ∑ i ∈ Finset.range q, T (σ ^ i) c = 0) (Z : Set Ω)
    (hu : ∀ v ∉ Z, ∑ i ∈ Finset.range q, u (σ ^ i • v) = 1) (hc : ∀ v ∈ Z, c v = 0) :
    let c' : Ω → k := -∑ i ∈ Finset.range q, T (σ ^ i) u * ∑ j ∈ Finset.range i, T (σ ^ j) c
    T σ c' - c' = c := by
  intro c'
  have hs : ∀ i, T σ (∑ j ∈ Finset.range i, T (σ ^ j) c) = (∑ j ∈ Finset.range (i + 1), T (σ ^ j) c) - c := by
    intro i
    rw [Finset.sum_range_succ', map_sum, pow_zero, T_one, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun j _ => by rw [← T_mul, pow_succ]
  have hm : ∀ a b : Ω → k, T σ (a * b) = T σ a * T σ b := fun a b => by ext x; simp
  let F : ℕ → (Ω → k) := fun i => T (σ ^ i) u * ∑ j ∈ Finset.range i, T (σ ^ j) c
  have h0 : F 0 = 0 := by simp [F]
  have hq : F q = 0 := by simp only [F]; rw [hN, mul_zero]
  have h1 : T σ c' = -(∑ i ∈ Finset.range q, F i) + (∑ i ∈ Finset.range q, T (σ ^ (i + 1)) u) * c := by
    simp only [c']
    rw [map_neg, map_sum, Finset.sum_mul]
    have h2 : ∀ i, T σ (T (σ ^ i) u * ∑ j ∈ Finset.range i, T (σ ^ j) c) = F (i + 1) - T (σ ^ (i + 1)) u * c := by
      intro i; rw [hm, hs, ← T_mul, ← pow_succ]; simp only [F]; ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib]
    have h3 : ∑ i ∈ Finset.range q, F (i + 1) = ∑ i ∈ Finset.range q, F i := by
      have := Finset.sum_range_succ' F q
      rw [Finset.sum_range_succ, h0, hq] at this; simpa using this.symm
    rw [h3]; ring
  have h4 : (∑ i ∈ Finset.range q, T (σ ^ (i + 1)) u) * c = c := by
    ext v
    by_cases hv : v ∈ Z
    · simp [hc v hv]
    · have h5 : ∑ i ∈ Finset.range q, u (σ ^ (i + 1) • v) = 1 := by
        rw [← hu v hv]
        have := Finset.sum_range_succ' (fun i => u (σ ^ i • v)) q
        rw [Finset.sum_range_succ, hσ, pow_zero] at this
        exact (add_right_cancel this).symm
      simp only [Pi.mul_apply, Finset.sum_apply, T_apply, h5, one_mul]
  rw [h1, h4]; simp only [c', F]; abel

end cyc

section count

variable (θ : G →* k)

theorem eq_closure {Ω : Type} [MulAction G Ω] {S : Set G} {f : Ω → k} (hf : f ∈ EqF S θ) : f ∈ EqF (Subgroup.closure S : Set G) θ := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hf x hx
  | one => rw [T_one, map_one, one_smul]
  | mul x y _ _ hx hy => rw [T_mul, hx, map_smul, hy, smul_smul, map_mul]
  | inv x _ hx =>
    have h1 : T x⁻¹ (T x f) = f := by rw [← T_mul, mul_inv_cancel, T_one]
    rw [hx, map_smul] at h1
    calc T x⁻¹ f = (θ x⁻¹ * θ x) • T x⁻¹ f := by rw [mul_comm, th_inv, one_smul]
      _ = θ x⁻¹ • f := by rw [mul_smul, h1]

theorem eq_mono {Ω : Type} [MulAction G Ω] {S S' : Set G} (h : S ⊆ S') {f : Ω → k} (hf : f ∈ EqF S' θ) : f ∈ EqF S θ := fun g hg => hf g (h hg)

variable {Ω₀ Ω₁ Ω₂ : Type} [MulAction G Ω₀] [MulAction G Ω₁] [MulAction G Ω₂] [Fintype Ω₀] [Fintype Ω₁] [Fintype Ω₂]

/-- THE COUNT -/
theorem count (d₀ : (Ω₀ → k) →ₗ[k] (Ω₁ → k)) (d₁ : (Ω₁ → k) →ₗ[k] (Ω₂ → k))
    (hd₀ : ∀ (g : G) f, d₀ (T g f) = T g (d₀ f)) (hd₁ : ∀ (g : G) f, d₁ (T g f) = T g (d₁ f))
    (E0 : ∀ c, d₀ c = 0 → ∃ a : k, c = fun _ => a) (E1 : ∀ y, d₁ y = 0 → ∃ c, d₀ c = y) (E10 : ∀ c, d₁ (d₀ c) = 0)
    (A R : Subgroup G) [Fintype A] [Fintype R] (hA : (Fintype.card A : k) ≠ 0) (hR : (Fintype.card R : k) ≠ 0)
    (σ : G) (q : ℕ) (hσ : σ ^ q = 1) (hθ : θ σ = 1) (nσ : ∀ a ∈ A, σ * a * σ⁻¹ ∈ A)
    (nR : ∀ r ∈ R, ∀ s ∈ Subgroup.closure ((A : Set G) ∪ {σ}), r * s * r⁻¹ ∈ Subgroup.closure ((A : Set G) ∪ {σ}))
    (gen : Subgroup.closure ((Subgroup.closure ((A : Set G) ∪ {σ}) : Set G) ∪ R) = ⊤)
    (u : Ω₀ → k) (Z : Set Ω₀) (hu : ∀ v ∉ Z, ∑ i ∈ Finset.range q, u (σ ^ i • v) = 1) (huA : ∀ a ∈ A, T a u = u)
    (l : (Ω₀ → k) →ₗ[k] k) (hl : ∀ c ∈ EqF (A : Set G) θ, l c = 0 → ∀ v ∈ Z, c v = 0) (v₀ : Ω₀)
    (H : EqF (Ω := Ω₂) Set.univ θ ≤ LinearMap.range d₁) :
    Module.finrank k (EqF (Ω := Ω₂) Set.univ θ) + Module.finrank k (EqF (Ω := Ω₀) Set.univ θ) ≤ Module.finrank k (EqF (Ω := Ω₁) Set.univ θ) + 3 := by
  classical
  have dEq : ∀ {S : Set G} {f : Ω₀ → k}, f ∈ EqF S θ → d₀ f ∈ EqF S θ := fun hf g hg => by rw [← hd₀, hf g hg, map_smul]
  have dEq1 : ∀ {S : Set G} {f : Ω₁ → k}, f ∈ EqF S θ → d₁ f ∈ EqF S θ := fun hf g hg => by rw [← hd₁, hf g hg, map_smul]
  have TA : ∀ {Ω : Type} [MulAction G Ω] {f : Ω → k}, f ∈ EqF (A : Set G) θ → T σ f ∈ EqF (A : Set G) θ := by
    intro Ω _ f hf a ha
    have h1 : σ * a = (σ * a * σ⁻¹) * σ := by group
    rw [← T_mul, h1, T_mul, hf _ (nσ a ha), map_smul]
    congr 1
    rw [map_mul, map_mul, hθ, one_mul]
    have := th_inv θ σ
    rw [hθ, one_mul] at this; rw [this, mul_one]
  have TAi : ∀ {f : Ω₀ → k}, f ∈ EqF (A : Set G) θ → ∀ i : ℕ, T (σ ^ i) f ∈ EqF (A : Set G) θ := by
    intro f hf i
    induction i with
    | zero => rw [pow_zero, T_one]; exact hf
    | succ i ih => rw [pow_succ, T_mul]; exact TA ih
  have uA : ∀ i : ℕ, ∀ a ∈ A, T a (T (σ ^ i) u) = T (σ ^ i) u := by
    intro i
    induction i with
    | zero => intro a ha; rw [pow_zero, T_one]; exact huA a ha
    | succ i ih =>
      intro a ha
      have h1 : σ * a = (σ * a * σ⁻¹) * σ := by group
      rw [pow_succ, T_mul, ← T_mul, h1, T_mul, ih _ (nσ a ha)]
  let E : Submodule k ((Ω₁ → k) × (Ω₀ → k)) :=
    { carrier := {w | w.1 ∈ EqF (A : Set G) θ ∧ w.2 ∈ EqF (A : Set G) θ ∧ d₀ w.2 = T σ w.1 - w.1 ∧ d₁ w.1 ∈ EqF Set.univ θ}
      add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2.1 hb.2.1, by
        simp only [Prod.fst_add, Prod.snd_add, map_add, ha.2.2.1, hb.2.2.1]; abel, by simpa using Submodule.add_mem _ ha.2.2.2 hb.2.2.2⟩
      zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _, by simp, by simp [Submodule.zero_mem]⟩
      smul_mem' := fun c w ha => ⟨Submodule.smul_mem _ _ ha.1, Submodule.smul_mem _ _ ha.2.1, by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ha.2.2.1, smul_sub], by simpa using Submodule.smul_mem _ c ha.2.2.2⟩ }
  let N : (Ω₀ → k) →ₗ[k] (Ω₀ → k) := ∑ i ∈ Finset.range q, T (σ ^ i)
  have hNa : ∀ c, N c = ∑ i ∈ Finset.range q, T (σ ^ i) c := fun c => by simp [N, LinearMap.sum_apply]
  let Φ : E →ₗ[k] k × k := (((LinearMap.proj v₀ : (Ω₀ → k) →ₗ[k] k) ∘ₗ N ∘ₗ LinearMap.snd k _ _).prod (l ∘ₗ LinearMap.snd k _ _)) ∘ₗ E.subtype
  let W : Submodule k (Ω₂ → k) := (EqF (Ω := Ω₁) Set.univ θ).map d₁
  have tel : ∀ y : Ω₁ → k, ∑ i ∈ Finset.range q, T (σ ^ i) (T σ y - y) = 0 := by
    intro y
    have h1 : ∀ i, T (σ ^ i) (T σ y - y) = T (σ ^ (i + 1)) y - T (σ ^ i) y := fun i => by rw [map_sub, ← T_mul, ← pow_succ']
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_range_sub (fun i => T (σ ^ i) y), hσ, pow_zero, sub_self]
  have key : ∀ w : E, Φ w = 0 → d₁ w.1.1 ∈ W := by
    rintro ⟨⟨y, c⟩, hy, hc, hyc, hx⟩ hΦ
    have h1 : N c v₀ = 0 := congrArg Prod.fst hΦ
    have h2 : l c = 0 := congrArg Prod.snd hΦ
    simp only at hy hc hyc hx ⊢
    have h3 : N c = 0 := by
      obtain ⟨a, ha⟩ := E0 (N c) (by
        rw [hNa, map_sum, Finset.sum_congr rfl fun i _ => hd₀ _ c, hyc]; exact tel y)
      rw [ha] at h1; simp only at h1; rw [ha, h1]; rfl
    have h4 := prim σ q hσ c u (by rw [← hNa]; exact h3) Z hu (hl c hc h2)
    set c' : Ω₀ → k := -∑ i ∈ Finset.range q, T (σ ^ i) u * ∑ j ∈ Finset.range i, T (σ ^ j) c with hc'
    have h5 : c' ∈ EqF (A : Set G) θ := by
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => ?_)
      intro a ha
      have h6 := (Submodule.sum_mem (EqF (A : Set G) θ) fun j (_ : j ∈ Finset.range i) => TAi hc j) a ha
      have hm : ∀ a' b' : Ω₀ → k, T a (a' * b') = T a a' * T a b' := fun a' b' => by ext x; simp
      rw [hm, h6, uA i a ha, mul_smul_comm]
    let y' := y - d₀ c'
    have h6 : y' ∈ EqF ((A : Set G) ∪ {σ}) θ := by
      rintro g (hg | hg)
      · exact Submodule.sub_mem _ hy (dEq h5) g hg
      · rw [Set.mem_singleton_iff] at hg; subst hg
        rw [hθ, one_smul]
        simp only [y']
        rw [map_sub, ← hd₀, ← sub_eq_zero]
        have h7 : d₀ (T g c') - d₀ c' = T g y - y := by rw [← map_sub]; exact (congrArg d₀ h4).trans hyc
        rw [show T g y - d₀ (T g c') - (y - d₀ c') = (T g y - y) - (d₀ (T g c') - d₀ c') by abel, h7, sub_self]
    have h8 := eq_closure θ h6
    have h9 : av R θ y' ∈ EqF Set.univ θ := by
      have h10 : av R θ y' ∈ EqF ((Subgroup.closure ((A : Set G) ∪ {σ}) : Set G) ∪ R) θ := by
        rintro g (hg | hg)
        · exact av_eq R θ nR h8 g hg
        · exact av_mem R θ y' g hg
      have := eq_closure θ h10
      rwa [gen, Subgroup.coe_top] at this
    refine ⟨_, h9, ?_⟩
    rw [av_comm R θ d₁ hd₁]
    have h11 : d₁ y' = d₁ y := by simp only [y']; rw [map_sub, E10, sub_zero]
    rw [h11]; exact av_fix R θ hR (eq_mono θ (Set.subset_univ _) hx)
  have surj : ∀ x ∈ EqF (Ω := Ω₂) Set.univ θ, ∃ w : E, d₁ w.1.1 = x := by
    intro x hx
    obtain ⟨y, rfl⟩ := H hx
    have hy1 : d₁ (av A θ y) = d₁ y := by rw [av_comm A θ d₁ hd₁]; exact av_fix A θ hA (eq_mono θ (Set.subset_univ _) hx)
    obtain ⟨c, hc⟩ := E1 (T σ (av A θ y) - av A θ y) (by rw [map_sub, hd₁, hy1, hx σ trivial, hθ, one_smul, sub_self])
    refine ⟨⟨(av A θ y, av A θ c), av_mem A θ y, av_mem A θ c, ?_, ?_⟩, hy1⟩
    · simp only
      rw [av_comm A θ d₀ hd₀, hc]
      exact av_fix A θ hA (Submodule.sub_mem _ (TA (av_mem A θ y)) (av_mem A θ y))
    · simp only; rw [hy1]; exact hx
  have hW : W ≤ EqF (Ω := Ω₂) Set.univ θ := by rintro _ ⟨y, hy, rfl⟩; exact dEq1 hy
  have hdim : Module.finrank k (EqF (Ω := Ω₂) Set.univ θ) ≤ Module.finrank k W + 2 := by
    let Ψ : E →ₗ[k] ((Ω₂ → k) ⧸ W) := W.mkQ ∘ₗ d₁ ∘ₗ LinearMap.fst k _ _ ∘ₗ E.subtype
    have h1 : (LinearMap.ker Φ) ≤ LinearMap.ker Ψ := fun w hw => by
      rw [LinearMap.mem_ker]; simp only [Ψ, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact key w hw
    have h2 : Module.finrank k (LinearMap.range Ψ) ≤ 2 := by
      have e1 := LinearMap.finrank_range_add_finrank_ker Φ
      have e2 := LinearMap.finrank_range_add_finrank_ker Ψ
      have e3 := Submodule.finrank_mono h1
      have e4 : Module.finrank k (LinearMap.range Φ) ≤ 2 := (Submodule.finrank_le _).trans (by simp)
      omega
    have h3 : (EqF (Ω := Ω₂) Set.univ θ).map W.mkQ ≤ LinearMap.range Ψ := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, hw⟩ := surj x hx
      exact ⟨w, by simp only [Ψ, LinearMap.comp_apply]; rw [← hw]; rfl⟩
    have h4 := (Submodule.finrank_mono h3).trans h2
    have h5 := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict (EqF (Ω := Ω₂) Set.univ θ))
    rw [LinearMap.range_domRestrict] at h5
    have h6 : Module.finrank k (LinearMap.ker (W.mkQ.domRestrict (EqF (Ω := Ω₂) Set.univ θ))) ≤ Module.finrank k W := by
      refine LinearMap.finrank_le_finrank_of_injective (f := ((EqF (Ω := Ω₂) Set.univ θ).subtype ∘ₗ Submodule.subtype _).codRestrict W fun x => ?_) ?_
      · have := x.2; rw [LinearMap.mem_ker] at this
        exact (Submodule.Quotient.mk_eq_zero W).1 this
      · intro x y hxy; have := congrArg Subtype.val hxy; exact Subtype.ext (Subtype.ext this)
    omega
  have hW1 : Module.finrank k W + Module.finrank k (EqF (Ω := Ω₀) Set.univ θ) ≤ Module.finrank k (EqF (Ω := Ω₁) Set.univ θ) + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (d₁.domRestrict (EqF (Ω := Ω₁) Set.univ θ))
    rw [LinearMap.range_domRestrict] at h1
    let D : EqF (Ω := Ω₀) Set.univ θ →ₗ[k] (Ω₁ → k) := d₀ ∘ₗ Submodule.subtype _
    have h2 := LinearMap.finrank_range_add_finrank_ker D
    have h3 : Module.finrank k (LinearMap.range D) ≤ Module.finrank k (LinearMap.ker (d₁.domRestrict (EqF (Ω := Ω₁) Set.univ θ))) := by
      have h7 : LinearMap.range D ≤ (LinearMap.ker (d₁.domRestrict (EqF (Ω := Ω₁) Set.univ θ))).map (Submodule.subtype _) := by
        rintro _ ⟨c, rfl⟩
        exact ⟨⟨d₀ c.1, dEq c.2⟩, by rw [SetLike.mem_coe, LinearMap.mem_ker]; exact E10 c.1, rfl⟩
      exact (Submodule.finrank_mono h7).trans (Submodule.finrank_map_le _ _)
    have h4 : Module.finrank k (LinearMap.ker D) ≤ 1 := by
      have : Module.finrank k (LinearMap.ker D) ≤ Module.finrank k k := by
        refine LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.proj v₀ : (Ω₀ → k) →ₗ[k] k) ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _) ?_
        refine (injective_iff_map_eq_zero _).2 ?_
        intro c hc
        have h5 : d₀ c.1.1 = 0 := by
          have := c.2; rw [LinearMap.mem_ker] at this
          exact this
        obtain ⟨a, ha⟩ := E0 _ h5
        have h6 : c.1.1 v₀ = 0 := hc
        rw [ha] at h6
        apply Subtype.ext; apply Subtype.ext; rw [ha]; simp only at h6; rw [h6]; rfl
      simpa using this
    change Module.finrank k ((EqF (Ω := Ω₁) Set.univ θ).map d₁) + _ ≤ _
    omega
  omega

end count

end L101E8CORE

end

section

namespace L101E8CORE

open MulAction

variable {G : Type} [Group G]

section

variable {k : Type} [Field k] (θ : G →* k) (Ω : Type) [MulAction G Ω]

/-- the good orbits: `θ = 1` on the stabiliser -/
def Good : Set (orbitRel.Quotient G Ω) := {o | ∀ g : G, g • o.out = o.out → θ g = 1}

theorem ex_out (x : Ω) : ∃ g : G, g • (Quotient.mk (orbitRel G Ω) x).out = x := by
  exact (orbitRel G Ω).symm (@Quotient.mk_out _ (orbitRel G Ω) x)

noncomputable def tr (x : Ω) : G := (ex_out (G := G) Ω x).choose

theorem tr_spec (x : Ω) : tr (G := G) Ω x • (Quotient.mk (orbitRel G Ω) x).out = x := (ex_out (G := G) Ω x).choose_spec

theorem dim_good [Finite Ω] : Module.finrank k (EqF (Ω := Ω) Set.univ θ) = Nat.card (Good θ Ω) := by
  classical
  have := Fintype.ofFinite (Good θ Ω)
  let F : EqF (Ω := Ω) Set.univ θ →ₗ[k] (Good θ Ω → k) := { toFun := fun f o => f.1 o.1.out, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hF : Function.Bijective F := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
      apply Subtype.ext; ext x
      have h1 : f.1 x = θ (tr (G := G) Ω x) * f.1 (Quotient.mk (orbitRel G Ω) x).out := by
        have := congrFun (f.2 (tr (G := G) Ω x) trivial) (Quotient.mk (orbitRel G Ω) x).out
        rw [T_apply, tr_spec] at this; exact this
      have h2 : f.1 (Quotient.mk (orbitRel G Ω) x).out = 0 := by
        by_cases hg : (Quotient.mk (orbitRel G Ω) x) ∈ Good θ Ω
        · exact congrFun hf ⟨_, hg⟩
        · simp only [Good, Set.mem_ofPred_eq, not_forall] at hg
          obtain ⟨g, hg1, hg2⟩ := hg
          have := congrFun (f.2 g trivial) (Quotient.mk (orbitRel G Ω) x).out
          rw [T_apply, hg1, Pi.smul_apply, smul_eq_mul] at this
          have h3 : (θ g - 1) * f.1 (Quotient.mk (orbitRel G Ω) x).out = 0 := by rw [sub_mul, one_mul, ← this, sub_self]
          exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hg2)
      rw [h1, h2, mul_zero]; rfl
    · intro h
      let f : Ω → k := fun x => if hg : (Quotient.mk (orbitRel G Ω) x) ∈ Good θ Ω then θ (tr (G := G) Ω x) * h ⟨_, hg⟩ else 0
      have hq : ∀ (g : G) x, Quotient.mk (orbitRel G Ω) (g • x) = Quotient.mk (orbitRel G Ω) x := fun g x => Quotient.sound ⟨g, rfl⟩
      have hf : f ∈ EqF (Ω := Ω) Set.univ θ := by
        intro g _
        ext x
        rw [T_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hg : (Quotient.mk (orbitRel G Ω) x) ∈ Good θ Ω
        · have hg' : (Quotient.mk (orbitRel G Ω) (g • x)) ∈ Good θ Ω := by rw [hq]; exact hg
          have e1 : θ (tr (G := G) Ω (g • x)) = θ g * θ (tr (G := G) Ω x) := by
            have h1 : ((g * tr (G := G) Ω x)⁻¹ * tr (G := G) Ω (g • x)) • (Quotient.mk (orbitRel G Ω) x).out = (Quotient.mk (orbitRel G Ω) x).out := by
              have h2 := tr_spec (G := G) Ω (g • x)
              rw [hq] at h2
              rw [mul_smul, h2, inv_smul_eq_iff, mul_smul, tr_spec]
            have h3 := hg _ h1
            calc θ (tr (G := G) Ω (g • x)) = θ ((g * tr (G := G) Ω x) * ((g * tr (G := G) Ω x)⁻¹ * tr (G := G) Ω (g • x))) := by congr 1; group
              _ = _ := by rw [map_mul, h3, mul_one, map_mul]
          have e2 : h ⟨_, hg'⟩ = h ⟨_, hg⟩ := by congr 1; exact Subtype.ext (hq g x)
          simp only [f, dite_eq_left hg, dite_eq_left hg', e1, e2, mul_assoc]
        · have hg' : (Quotient.mk (orbitRel G Ω) (g • x)) ∉ Good θ Ω := by rw [hq]; exact hg
          simp only [f, dite_eq_right hg, dite_eq_right hg', mul_zero]
      refine ⟨⟨f, hf⟩, ?_⟩
      ext ⟨o, ho⟩
      change f o.out = h ⟨o, ho⟩
      have e0 : Quotient.mk (orbitRel G Ω) o.out = o := Quotient.out_eq o
      have ho' : Quotient.mk (orbitRel G Ω) o.out ∈ Good θ Ω := by rw [e0]; exact ho
      have h1 : tr (G := G) Ω o.out • o.out = o.out := by have := tr_spec (G := G) Ω o.out; rwa [e0] at this
      simp only [f, dite_eq_left ho', ho _ h1, one_mul]
      congr 1; exact Subtype.ext e0
  rw [(LinearEquiv.ofBijective F hF).finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end

/-- the mean -/
theorem dim_mean [Fintype G] (θ : G →* ℂ) (Ω : Type) [MulAction G Ω] [Finite Ω] :
    (Fintype.card G : ℂ) * Module.finrank ℂ (EqF (Ω := Ω) Set.univ θ) = ∑ g : G, θ g⁻¹ * (Nat.card (fixedBy Ω g) : ℂ) := by
  classical
  have := Fintype.ofFinite Ω
  have hc : (Fintype.card (⊤ : Subgroup G) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : LinearMap.IsProj (EqF (Ω := Ω) Set.univ θ) (av (⊤ : Subgroup G) θ) :=
    ⟨fun f => av_mem (⊤ : Subgroup G) θ f, fun f hf => av_fix (⊤ : Subgroup G) θ hc hf⟩
  have h1 := hp.trace
  have h2 : ∀ g : G, LinearMap.trace ℂ (Ω → ℂ) (T g) = (Nat.card (fixedBy Ω g) : ℂ) := by
    intro g
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Ω), Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, T_apply, Pi.single_apply]
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have h3 : Fintype.card (⊤ : Subgroup G) = Fintype.card G := Fintype.card_congr Subgroup.topEquiv.toEquiv
  rw [h3] at hc
  rw [← h1, av, map_smul, map_sum, smul_eq_mul, h3, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  refine Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun g => ?_
  rw [map_smul, h2, smul_eq_mul]; rfl

/-- a character to a field and a complex character with the same kernel -/
theorem lift_char [Finite G] {k : Type} [Field k] (θ : G →* k) : ∃ θc : G →* ℂ, (∀ g, θc g = 1 ↔ θ g = 1) ∧ ∀ g, ‖θc g‖ = 1 := by
  classical
  let H := θ.toHomUnits.range
  have hfin : Finite H := (Set.finite_range θ.toHomUnits).to_subtype
  have hcyc : IsCyclic H := inferInstance
  have hne : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  have hcard : Nat.card H = Nat.card (rootsOfUnity (Nat.card H) ℂ) := (Complex.card_rootsOfUnity _).symm
  let e : H ≃* rootsOfUnity (Nat.card H) ℂ := mulEquivOfCyclicCardEq hcard
  let θc : G →* ℂ := (Units.coeHom ℂ).comp ((rootsOfUnity (Nat.card H) ℂ).subtype.comp (e.toMonoidHom.comp θ.toHomUnits.rangeRestrict))
  refine ⟨θc, fun g => ?_, fun g => ?_⟩
  · have h1 : θc g = 1 ↔ θ.toHomUnits.rangeRestrict g = 1 := by
      rw [← map_eq_one_iff e e.injective, ← Subtype.val_inj, ← Units.val_inj]; rfl
    rw [h1, ← Subtype.val_inj, ← Units.val_inj]; rfl
  · refine Complex.norm_eq_one_of_pow_eq_one (n := Nat.card G) ?_ Nat.card_pos.ne'
    rw [← map_pow, pow_card_eq_one', map_one]

theorem final_bound (n : ℕ) [Fintype G] {k : Type} [Field k] (θ : G →* k) {Ω₀ Ω₁ Ω₂ : Type} [MulAction G Ω₀] [MulAction G Ω₁] [MulAction G Ω₂] [Finite Ω₀] [Finite Ω₁] [Finite Ω₂]
    (e : G → ℤ) (he : ∀ g, e g = (Nat.card (fixedBy Ω₀ g) : ℤ) - Nat.card (fixedBy Ω₁ g) + Nat.card (fixedBy Ω₂ g))
    (h : Module.finrank k (EqF (Ω := Ω₂) Set.univ θ) + Module.finrank k (EqF (Ω := Ω₀) Set.univ θ) ≤ Module.finrank k (EqF (Ω := Ω₁) Set.univ θ) + n) [DecidableEq G] :
    e 1 ≤ n * Fintype.card G + ∑ g ∈ Finset.univ.erase (1 : G), |e g| := by
  obtain ⟨θc, h1, h2⟩ := lift_char θ
  have hd : ∀ (Ω : Type) [MulAction G Ω] [Finite Ω], Module.finrank k (EqF (Ω := Ω) Set.univ θ) = Module.finrank ℂ (EqF (Ω := Ω) Set.univ θc) := by
    intro Ω _ _
    rw [dim_good, dim_good]
    have : Good θ Ω = Good θc Ω := by ext o; simp only [Good, Set.mem_ofPred_eq, h1]
    rw [this]
  rw [hd, hd, hd] at h
  set f₀ := Module.finrank ℂ (EqF (Ω := Ω₀) Set.univ θc)
  set f₁ := Module.finrank ℂ (EqF (Ω := Ω₁) Set.univ θc)
  set f₂ := Module.finrank ℂ (EqF (Ω := Ω₂) Set.univ θc)
  have h3 : (Fintype.card G : ℂ) * ((f₀ : ℂ) - f₁ + f₂) = ∑ g : G, θc g⁻¹ * (e g : ℂ) := by
    rw [mul_add, mul_sub, dim_mean, dim_mean, dim_mean, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [he]; push_cast; ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), inv_one, map_one, one_mul] at h3
  have h4 := congrArg Complex.re h3
  have h5 : ((Fintype.card G : ℂ) * ((f₀ : ℂ) - f₁ + f₂)).re = Fintype.card G * ((f₀ : ℝ) - f₁ + f₂) := by
    have : ((Fintype.card G : ℂ) * ((f₀ : ℂ) - f₁ + f₂)) = ((Fintype.card G * ((f₀ : ℝ) - f₁ + f₂) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have h6 : |(∑ g ∈ Finset.univ.erase (1 : G), θc g⁻¹ * (e g : ℂ)).re| ≤ ∑ g ∈ Finset.univ.erase (1 : G), |(e g : ℝ)| := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_))
    rw [norm_mul, h2, one_mul]; exact le_of_eq (Complex.norm_intCast _)
  rw [h5, Complex.add_re, Complex.intCast_re] at h4
  have h7 : (f₀ : ℝ) - f₁ + f₂ ≤ n := by
    have : ((f₂ + f₀ : ℕ) : ℝ) ≤ ((f₁ + n : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith
  have h8 : (Fintype.card G : ℝ) * ((f₀ : ℝ) - f₁ + f₂) ≤ Fintype.card G * n := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)
  have h9 := (abs_le.1 h6).1
  have h10 : (e 1 : ℝ) ≤ n * Fintype.card G + ∑ g ∈ Finset.univ.erase (1 : G), |(e g : ℝ)| := by linarith
  exact_mod_cast h10

end L101E8CORE

end

section

namespace L101E8GRP

open Equiv

variable {D : ℕ}

theorem ent_mul (g h : Gam D) (i : Fin 3) : ent (g * h) i = ent g i + ent h (g.right⁻¹ i) := rfl

theorem ent_one (i : Fin 3) : ent (1 : Gam D) i = 0 := rfl

theorem ent_rat (g : Gam D) (i j : Fin 3) : 4 * (ent g i - ent g j) = 0 := (Multiplicative.toAdd g.left).2 i j

theorem ext' {g h : Gam D} (h1 : ∀ i, ent g i = ent h i) (h2 : g.right = h.right) : g = h :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective (Subtype.ext (funext h1))) h2

theorem zz_prim [NeZero D] : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / D)) D := Complex.isPrimitiveRoot_exp D (NeZero.ne D)

theorem zz_add [NeZero D] (a b : ZMod D) : zz D (a + b) = zz D a * zz D b := by
  rw [zz, zz, zz, ← pow_add, ZMod.val_add, ← pow_mod_orderOf _ (a.val + b.val), ← zz_prim.eq_orderOf]

theorem zz_zero : zz D 0 = 1 := by simp [zz]

theorem zz_inj [NeZero D] {a b : ZMod D} (h : zz D a = zz D b) : a = b :=
  ZMod.val_injective D (zz_prim.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

theorem zz_one [NeZero D] {a : ZMod D} : zz D a = 1 ↔ a = 0 := ⟨fun h => zz_inj (h.trans zz_zero.symm), fun h => h ▸ zz_zero⟩

theorem zz_ne (a : ZMod D) : zz D a ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)

theorem mat_vec (g : Gam D) (x : Fin 3 → ℂ) (i : Fin 3) : (mat g).mulVec x i = zz D (ent g i) * x (g.right⁻¹ i) := by
  classical
  simp only [Matrix.mulVec, dotProduct, mat, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (g.right⁻¹ i)]
  · simp
  · intro j _ hj; rw [ite_eq_right]; rintro rfl; exact hj (by simp)
  · simp

theorem mat_mul [NeZero D] (g h : Gam D) : mat (g * h) = mat g * mat h := by
  apply Matrix.mulVec_injective; ext x i
  rw [← Matrix.mulVec_mulVec, mat_vec, mat_vec, mat_vec, ent_mul, zz_add, SemidirectProduct.mul_right, mul_inv_rev, Perm.mul_apply, mul_assoc]

theorem mat_inj [NeZero D] {g h : Gam D} (e : mat g = mat h) : g = h := by
  have h1 : g.right = h.right := by
    ext1 j
    by_contra hne
    have := congrFun (congrFun e (g.right j)) j
    simp only [mat, ite_true, ite_eq_right (Ne.symm hne)] at this
    exact zz_ne _ this
  refine ext' (fun i => ?_) h1
  have := congrFun (congrFun e i) (g.right⁻¹ i)
  have h3 : g.right (g.right⁻¹ i) = i := by simp
  simp only [mat, ← h1, h3, ite_true] at this
  exact zz_inj this

theorem mem_fix (g : Gam D) (x : Fin 3 → ℂ) : x ∈ LinearMap.ker (Matrix.toLin' (mat g) - 1) ↔ ∀ i, zz D (ent g i) * x (g.right⁻¹ i) = x i := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply, sub_eq_zero]
  constructor
  · intro h i; rw [← mat_vec, h]
  · intro h; ext i; rw [mat_vec, h]

theorem fd_le (g : Gam D) : fd g ≤ 3 := (Submodule.finrank_le _).trans (by simp)

theorem fd_three [NeZero D] {g : Gam D} (h : 3 ≤ fd g) : g = 1 := by
  have h1 : LinearMap.ker (Matrix.toLin' (mat g) - 1) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    have := fd_le g; rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; unfold fd at *; omega)
  apply mat_inj
  have h2 : ∀ x, (mat g).mulVec x = x := fun x => by
    have : x ∈ LinearMap.ker (Matrix.toLin' (mat g) - 1) := h1 ▸ Submodule.mem_top
    ext i; rw [mat_vec]; exact (mem_fix g x).1 this i
  apply Matrix.mulVec_injective; ext x i
  rw [h2, mat_vec, ent_one, zz_zero, one_mul]; rfl

theorem fd_one [NeZero D] : fd (1 : Gam D) = 3 := by
  have h1 : LinearMap.ker (Matrix.toLin' (mat (1 : Gam D)) - 1) = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [mem_fix]; intro i; rw [ent_one, zz_zero, one_mul]; rfl
  rw [fd, h1, finrank_top]; simp

theorem fd_pos {g : Gam D} (h : 1 ≤ fd g) : ∃ x : Fin 3 → ℂ, x ≠ 0 ∧ ∀ i, zz D (ent g i) * x (g.right⁻¹ i) = x i := by
  have : LinearMap.ker (Matrix.toLin' (mat g) - 1) ≠ ⊥ := by
    intro e; rw [fd, e, finrank_bot] at h; omega
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  exact ⟨x, h0, (mem_fix g x).1 hx⟩

theorem ent_pow_diag {g : Gam D} (h : g.right = 1) (n : ℕ) (i : Fin 3) : ent (g ^ n) i = n * ent g i := by
  induction n with
  | zero => simp [ent_one]
  | succ n ih =>
    rw [pow_succ, ent_mul, ih]
    have : (g ^ n).right = 1 := by rw [← SemidirectProduct.rightHom_eq_right, map_pow, SemidirectProduct.rightHom_eq_right, h, one_pow]
    rw [this]; push_cast; simp only [inv_one, Perm.one_apply]; ring

/-- a diagonal element with a fixed vector has a zero exponent -/
theorem diag_fix [NeZero D] {g : Gam D} (hd : 1 ≤ fd g) (h : g.right = 1) : ∃ i, ent g i = 0 := by
  obtain ⟨x, h0, hx⟩ := fd_pos hd
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  refine ⟨i, zz_one.1 ?_⟩
  have := hx i
  rw [h, inv_one, Perm.one_apply] at this
  exact mul_right_cancel₀ hi (this.trans (one_mul _).symm)

theorem diag_fix4 [NeZero D] {g : Gam D} (hd : 1 ≤ fd g) (h : g.right = 1) (j : Fin 3) : 4 * ent g j = 0 := by
  obtain ⟨i, hi⟩ := diag_fix hd h
  have := ent_rat g j i
  rwa [hi, sub_zero] at this

theorem perm_six (s : Perm (Fin 3)) : s ^ 6 = 1 := by revert s; decide

theorem fix24 [NeZero D] {g : Gam D} (hd : 1 ≤ fd g) (j : Fin 3) : 24 * ent g j = 0 := by
  obtain ⟨x, h0, hx⟩ := fd_pos hd
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have key : ∀ n : ℕ, ∃ b : ZMod D, 4 * b = 4 * (n * ent g i) ∧ zz D b * x ((g.right⁻¹ ^ n) i) = x i := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp, by simp [zz_zero]⟩
    | succ n ih =>
      obtain ⟨b, hb, e⟩ := ih
      refine ⟨b + ent g ((g.right⁻¹ ^ n) i), ?_, ?_⟩
      · have := ent_rat g ((g.right⁻¹ ^ n) i) i
        rw [mul_sub, sub_eq_zero] at this
        rw [mul_add, hb, this]; push_cast; ring
      · rw [zz_add, mul_assoc, pow_succ', Perm.mul_apply, hx, e]
  obtain ⟨b, hb, e⟩ := key 6
  rw [perm_six, Perm.one_apply] at e
  have hb0 : b = 0 := zz_one.1 (mul_right_cancel₀ hi (e.trans (one_mul _).symm))
  rw [hb0, mul_zero] at hb
  have := ent_rat g j i
  calc 24 * ent g j = 6 * (4 * (ent g j - ent g i)) + 4 * ((6 : ℕ) * ent g i) := by push_cast; ring
    _ = 0 := by rw [this, ← hb]; simp

/-- a space of fixed vectors of dimension at least 2 has a nonzero vector with a given zero coordinate -/
theorem fd_two {g : Gam D} (h : 2 ≤ fd g) (i : Fin 3) : ∃ x : Fin 3 → ℂ, x ≠ 0 ∧ x i = 0 ∧ ∀ i, zz D (ent g i) * x (g.right⁻¹ i) = x i := by
  let F := LinearMap.ker (Matrix.toLin' (mat g) - 1)
  let f : F →ₗ[ℂ] ℂ := (LinearMap.proj i : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) ∘ₗ F.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Module.finrank ℂ (LinearMap.range f) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
  have h3 : LinearMap.ker f ≠ ⊥ := by
    intro e; rw [e, finrank_bot] at h1; unfold fd at h; change 2 ≤ Module.finrank ℂ F at h; omega
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨x.1, fun e => h0 (Subtype.ext e), hx, (mem_fix g x.1).1 x.2⟩

/-- the 3-cycle -/
def cy : Perm (Fin 3) := finRotate 3

theorem perm_cases (s : Perm (Fin 3)) : s = 1 ∨ (∃ k, s = swap (k + 1) (k + 2)) ∨ s = cy ∨ s = cy⁻¹ := by revert s; decide

theorem cy_fd [NeZero D] {g : Gam D} (h : g.right = cy ∨ g.right = cy⁻¹) : fd g ≤ 1 := by
  by_contra hc
  obtain ⟨x, h0, hx0, hx⟩ := fd_two (g := g) (by omega) 0
  apply h0
  have e0 := hx 0; have e1 := hx 1; have e2 := hx 2
  have c0 : cy⁻¹ 0 = 2 := by decide
  have c1 : cy⁻¹ 1 = 0 := by decide
  have c2 : cy⁻¹ 2 = 1 := by decide
  have d0 : cy 0 = 1 := by decide
  have d1 : cy 1 = 2 := by decide
  have d2 : cy 2 = 0 := by decide
  rcases h with h | h <;> rw [h] at e0 e1 e2 <;> simp only [inv_inv, c0, c1, c2, d0, d1, d2, hx0, mul_zero, mul_eq_zero, zz_ne, false_or] at e0 e1 e2
  · ext i; fin_cases i
    · exact hx0
    · exact e1.symm
    · exact e0
  · ext i; fin_cases i
    · exact hx0
    · exact e0
    · exact e2.symm

theorem cy_fd_one [NeZero D] : fd (SemidirectProduct.inr cy : Gam D) = 1 := by
  refine le_antisymm (cy_fd (Or.inl rfl)) ?_
  rw [Nat.one_le_iff_ne_zero]
  intro h
  have h1 : LinearMap.ker (Matrix.toLin' (mat (SemidirectProduct.inr cy : Gam D)) - 1) = ⊥ := Submodule.finrank_eq_zero.1 h
  have h2 : (fun _ => 1 : Fin 3 → ℂ) ∈ LinearMap.ker (Matrix.toLin' (mat (SemidirectProduct.inr cy : Gam D)) - 1) := by
    rw [mem_fix]; intro i
    have : ent (SemidirectProduct.inr cy : Gam D) i = 0 := rfl
    rw [this, zz_zero, one_mul]
  rw [h1] at h2
  have := congrFun ((Submodule.mem_bot ℂ).1 h2) 0
  simp at this

theorem card_tor [NeZero D] (n : ℕ) (hn : 0 < n) : Fintype.card {z : ZMod D // (n : ZMod D) * z = 0} ≤ n := by
  rw [Fintype.card_subtype]
  have := IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod D) hn
  simpa only [nsmul_eq_mul] using this

instance [NeZero D] : Finite (Gam D) := by
  have h1 : Finite (Multiplicative (AA D)) := inferInstanceAs (Finite (AA D))
  exact Finite.of_injective (fun g : Gam D => (g.left, g.right)) fun g h e => SemidirectProduct.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

noncomputable instance [NeZero D] : Fintype (Gam D) := Fintype.ofFinite _

noncomputable instance : DecidableEq (Gam D) := Classical.decEq _

/-- the reflections of the first kind and of the second kind -/
def rfl1 (k : Fin 3) (z : {z : ZMod D // ((4 : ℕ) : ZMod D) * z = 0}) : Gam D :=
  ⟨Multiplicative.ofAdd ⟨fun j => if j = k then z.1 else 0, fun i j => by
    have := z.2; push_cast at this; beta_reduce; split_ifs <;> simp [this]⟩, 1⟩

def rfl2 (k : Fin 3) (z : {z : ZMod D // ((4 : ℕ) : ZMod D) * z = 0}) : Gam D :=
  ⟨Multiplicative.ofAdd ⟨fun j => if j = k then 0 else if j = k + 1 then z.1 else -z.1, fun i j => by
    have := z.2; push_cast at this; beta_reduce; split_ifs <;> simp [this, mul_add, sub_eq_add_neg]⟩, swap (k + 1) (k + 2)⟩

theorem f1 : ∀ i j : Fin 3, j ≠ i → ∃ l, l ≠ i ∧ l ≠ j := by decide

theorem f2 : ∀ i j l m : Fin 3, j ≠ i → l ≠ i → l ≠ j → m = i ∨ m = j ∨ m = l := by decide

theorem f3 : ∀ i : Fin 3, ∃ j, j ≠ i := by decide

theorem f4 : ∀ k : Fin 3, (swap (k + 1) (k + 2))⁻¹ (k + 1) = k + 2 ∧ (swap (k + 1) (k + 2))⁻¹ (k + 2) = k + 1 ∧ (swap (k + 1) (k + 2))⁻¹ k = k := by decide

theorem f5 : ∀ k m : Fin 3, m = k ∨ m = k + 1 ∨ m = k + 2 := by decide

theorem f6 : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by decide

theorem two_forms [NeZero D] {g : Gam D} (h : 2 ≤ fd g) (h1 : g ≠ 1) : (∃ k z, g = rfl1 k z) ∨ ∃ k z, g = rfl2 k z := by
  rcases perm_cases g.right with hs | ⟨k, hs⟩ | hs | hs
  · left
    have hex : ∃ i, ent g i ≠ 0 := by
      by_contra hc; push Not at hc; exact h1 (ext' (fun i => by rw [hc, ent_one]) hs)
    obtain ⟨i, hi⟩ := hex
    have key : ∀ j, j ≠ i → ent g j = 0 := by
      intro j hj
      obtain ⟨l, hl1, hl2⟩ := f1 i j hj
      obtain ⟨x, h0, hx0, hx⟩ := fd_two h l
      have hxi : x i = 0 := by
        by_contra hc
        have := hx i; rw [hs, inv_one, Perm.one_apply] at this
        exact hi (zz_one.1 (mul_right_cancel₀ hc (this.trans (one_mul _).symm)))
      have hxj : x j ≠ 0 := by
        intro hc; apply h0; ext m
        have := f2 i j l m hj hl1 hl2
        rcases this with rfl | rfl | rfl <;> assumption
      have := hx j; rw [hs, inv_one, Perm.one_apply] at this
      exact zz_one.1 (mul_right_cancel₀ hxj (this.trans (one_mul _).symm))
    obtain ⟨j, hj⟩ := f3 i
    have h4 : ((4 : ℕ) : ZMod D) * ent g i = 0 := by have := ent_rat g i j; rw [key j hj, sub_zero] at this; exact_mod_cast this
    refine ⟨i, ⟨ent g i, h4⟩, ext' (fun j => ?_) hs⟩
    change ent g j = if j = i then ent g i else 0
    split_ifs with e
    · rw [e]
    · exact key j e
  · right
    obtain ⟨a1, a2, a0⟩ := f4 k
    have all := f5 k
    have hk : ent g k = 0 := by
      obtain ⟨x, h0, hx0, hx⟩ := fd_two h (k + 1)
      have e1 := hx (k + 1); rw [hs, a1, hx0, mul_eq_zero] at e1
      have hx2 := e1.resolve_left (zz_ne _)
      have hxk : x k ≠ 0 := by
        intro hc; apply h0; ext m
        rcases all m with rfl | rfl | rfl <;> assumption
      have := hx k; rw [hs, a0] at this
      exact zz_one.1 (mul_right_cancel₀ hxk (this.trans (one_mul _).symm))
    have hsum : ent g (k + 1) + ent g (k + 2) = 0 := by
      obtain ⟨x, h0, hx0, hx⟩ := fd_two h k
      have e1 := hx (k + 1); have e2 := hx (k + 2)
      rw [hs, a1] at e1; rw [hs, a2] at e2
      have hx1 : x (k + 1) ≠ 0 := by
        intro hc
        rw [hc, mul_eq_zero] at e1
        have hx2 := e1.resolve_left (zz_ne _)
        apply h0; ext m
        rcases all m with rfl | rfl | rfl <;> assumption
      apply zz_one.1; rw [zz_add]
      refine mul_right_cancel₀ hx1 ?_
      rw [mul_assoc, e2, e1, one_mul]
    have h4 : ((4 : ℕ) : ZMod D) * ent g (k + 1) = 0 := by have := ent_rat g (k + 1) k; rw [hk, sub_zero] at this; exact_mod_cast this
    refine ⟨k, ⟨ent g (k + 1), h4⟩, ext' (fun j => ?_) hs⟩
    change ent g j = if j = k then 0 else if j = k + 1 then ent g (k + 1) else -ent g (k + 1)
    obtain ⟨b1, b2, b3⟩ := f6 k
    rcases all j with rfl | rfl | rfl
    · simp [hk]
    · simp [b1]
    · rw [ite_eq_right b2, ite_eq_right b3]; exact eq_neg_of_add_eq_zero_right hsum
  · have := cy_fd (g := g) (Or.inl hs); omega
  · have := cy_fd (g := g) (Or.inr hs); omega

theorem card_two [NeZero D] : (Finset.univ.filter fun g : Gam D => 2 ≤ fd g ∧ g ≠ 1).card ≤ 24 := by
  classical
  let f : Bool × Fin 3 × {z : ZMod D // ((4 : ℕ) : ZMod D) * z = 0} → Gam D := fun w => if w.1 then rfl1 w.2.1 w.2.2 else rfl2 w.2.1 w.2.2
  have h1 : (Finset.univ.filter fun g : Gam D => 2 ≤ fd g ∧ g ≠ 1) ⊆ Finset.univ.image f := by
    intro g hg
    rw [Finset.mem_filter] at hg
    rw [Finset.mem_image]
    rcases two_forms hg.2.1 hg.2.2 with ⟨k, z, h⟩ | ⟨k, z, h⟩
    · exact ⟨(true, k, z), Finset.mem_univ _, h.symm⟩
    · exact ⟨(false, k, z), Finset.mem_univ _, h.symm⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have := card_tor (D := D) 4 (by norm_num); omega

theorem card_code [NeZero D] (S : Finset (Gam D)) (P : ZMod D → Prop) [DecidablePred P] (h : ∀ g ∈ S, P (ent g 0)) :
    S.card ≤ Fintype.card {z // P z} * 96 := by
  classical
  let C := {z : ZMod D // P z} × {z : ZMod D // ((4 : ℕ) : ZMod D) * z = 0} × {z : ZMod D // ((4 : ℕ) : ZMod D) * z = 0} × Perm (Fin 3)
  let f : S → C := fun g => ⟨⟨ent g.1 0, h g.1 g.2⟩, ⟨ent g.1 1 - ent g.1 0, by exact_mod_cast ent_rat g.1 1 0⟩, ⟨ent g.1 2 - ent g.1 0, by exact_mod_cast ent_rat g.1 2 0⟩, g.1.right⟩
  have hf : Function.Injective f := by
    intro g g' e
    have e0 : ent g.1 0 = ent g'.1 0 := congrArg (fun w : C => w.1.1) e
    have e1 : ent g.1 1 - ent g.1 0 = ent g'.1 1 - ent g'.1 0 := congrArg (fun w : C => w.2.1.1) e
    have e2 : ent g.1 2 - ent g.1 0 = ent g'.1 2 - ent g'.1 0 := congrArg (fun w : C => w.2.2.1.1) e
    have e3 : g.1.right = g'.1.right := congrArg (fun w : C => w.2.2.2) e
    refine Subtype.ext (ext' (fun i => ?_) e3)
    fin_cases i
    · exact e0
    · change ent g.1 1 = ent g'.1 1; rw [e0] at e1; exact sub_left_inj.1 e1
    · change ent g.1 2 = ent g'.1 2; rw [e0] at e2; exact sub_left_inj.1 e2
  have h1 := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at h1
  refine h1.trans ?_
  simp only [C, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  have h4 := card_tor (D := D) 4 (by norm_num)
  have : Fintype.card {z : ZMod D // ((4 : ℕ) : ZMod D) * z = 0} * (Fintype.card {z : ZMod D // ((4 : ℕ) : ZMod D) * z = 0} * Nat.factorial 3) ≤ 96 := by
    calc _ ≤ 4 * (4 * Nat.factorial 3) := Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ h4)
      _ = 96 := by decide
  exact Nat.mul_le_mul_left _ this

theorem card_one [NeZero D] : (Finset.univ.filter fun g : Gam D => 1 ≤ fd g).card ≤ 2304 := by
  have := card_code (Finset.univ.filter fun g : Gam D => 1 ≤ fd g) (fun z => ((24 : ℕ) : ZMod D) * z = 0) (fun g hg => by
    rw [Finset.mem_filter] at hg; exact_mod_cast fix24 hg.2 0)
  have h2 := card_tor (D := D) 24 (by norm_num); omega

theorem card_gam [NeZero D] : Fintype.card (Gam D) ≤ 96 * D := by
  have := card_code (Finset.univ : Finset (Gam D)) (fun _ => True) (fun _ _ => trivial)
  rw [Finset.card_univ] at this
  have h2 : Fintype.card {z : ZMod D // True} = D := by rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), ZMod.card]
  rw [h2] at this; omega

/-- the Euler number of the fixed complex -/
noncomputable def eu (D : ℕ) (g : Gam D) : ℤ := 1 - (-((D : ℤ) - 1)) ^ fd g

theorem eu_sum [NeZero D] (hD : 92 ≤ D) : ∑ g ∈ Finset.univ.erase (1 : Gam D), |eu D g| ≤ 24 * (((D : ℤ) - 1) ^ 2 - 1) + 2304 * D := by
  classical
  have h1 : ∀ g ∈ Finset.univ.erase (1 : Gam D), |eu D g| ≤ (if 2 ≤ fd g ∧ g ≠ 1 then (((D : ℤ) - 1) ^ 2 - 1) else 0) + (if 1 ≤ fd g then (D : ℤ) else 0) := by
    intro g hg
    have hg1 := (Finset.mem_erase.1 hg).1
    have hD' : (92 : ℤ) ≤ D := by exact_mod_cast hD
    have h3 : fd g < 3 := by by_contra hc; exact hg1 (fd_three (by omega))
    unfold eu
    interval_cases hf : fd g
    · simp
    · simp only [pow_one, hg1, ne_eq, not_false_eq_true, and_true]
      rw [abs_of_nonneg (by linarith)]; norm_num
    · simp only [hg1, ne_eq, not_false_eq_true, and_true, le_refl, ite_true]
      rw [neg_sq, abs_of_nonpos (by nlinarith)]; norm_num
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib]
  have h2 : ∑ g ∈ Finset.univ.erase (1 : Gam D), (if 2 ≤ fd g ∧ g ≠ 1 then (((D : ℤ) - 1) ^ 2 - 1) else 0) ≤ 24 * (((D : ℤ) - 1) ^ 2 - 1) := by
    refine (Finset.sum_le_univ_sum_of_nonneg (fun g => ?_)).trans ?_
    · split_ifs
      · have hD' : (92 : ℤ) ≤ D := by exact_mod_cast hD
        nlinarith
      · exact le_refl _
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hD' : (92 : ℤ) ≤ D := by exact_mod_cast hD
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_two) (by nlinarith)
  have h3 : ∑ g ∈ Finset.univ.erase (1 : Gam D), (if 1 ≤ fd g then (D : ℤ) else 0) ≤ 2304 * D := by
    refine (Finset.sum_le_univ_sum_of_nonneg (fun g => ?_)).trans ?_
    · split_ifs <;> positivity
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_one) (by positivity)
  linarith

/-- the numerical contradiction, for every subgroup -/
theorem num [NeZero D] (hD : 92 ≤ D) (H : Subgroup (Gam D)) [Fintype H] [DecidableEq H] : 20 * (Fintype.card H : ℤ) + ∑ h ∈ Finset.univ.erase (1 : H), |eu D h.1| < eu D 1 := by
  classical
  have h1 : (Fintype.card H : ℤ) ≤ 96 * D := by
    exact_mod_cast (Fintype.card_le_of_injective (Subtype.val : H → Gam D) Subtype.val_injective).trans card_gam
  have h2 : ∑ h ∈ Finset.univ.erase (1 : H), |eu D h.1| ≤ ∑ g ∈ Finset.univ.erase (1 : Gam D), |eu D g| := by
    rw [← Finset.sum_image (f := fun g : Gam D => |eu D g|) (g := (Subtype.val : H → Gam D)) (fun x _ y _ h => Subtype.val_injective h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) (fun _ _ _ => abs_nonneg _)
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hg
    exact Finset.mem_erase.2 ⟨fun e => (Finset.mem_erase.1 hh).1 (Subtype.ext e), Finset.mem_univ _⟩
  have h3 := eu_sum hD
  have h4 : eu D 1 = 1 + ((D : ℤ) - 1) ^ 3 := by rw [eu, fd_one]; ring
  have hD' : (92 : ℤ) ≤ D := by exact_mod_cast hD
  rw [h4]
  nlinarith [mul_nonneg (sub_nonneg.2 hD') (sub_nonneg.2 hD'), mul_nonneg (mul_nonneg (sub_nonneg.2 hD') (sub_nonneg.2 hD')) (sub_nonneg.2 hD')]

end L101E8GRP

end

section

namespace L101E8RED

open Equiv L101E8GRP

variable {k : Type} [Field k] [IsAlgClosed k]

theorem common_eig {ι V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (f : ι → Module.End k V) (hc : ∀ i j, Commute (f i) (f j)) :
    ∀ (n : ℕ) (W : Submodule k V), Module.finrank k W = n → W ≠ ⊥ → (∀ i, ∀ v ∈ W, f i v ∈ W) → ∃ v ∈ W, v ≠ 0 ∧ ∃ χ : ι → k, ∀ i, f i v = χ i • v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hn hW hs
    by_cases h : ∀ i, ∃ c : k, ∀ v ∈ W, f i v = c • v
    · choose c hc using h
      obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      exact ⟨v, hv, h0, c, fun i => hc i v hv⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
      obtain ⟨c, hc1⟩ := Module.End.exists_eigenvalue ((f i).restrict (hs i))
      obtain ⟨w, hw⟩ := hc1.exists_hasEigenvector
      let W' : Submodule k V := W ⊓ LinearMap.ker (f i - c • 1)
      have hm : ∀ v, v ∈ LinearMap.ker (f i - c • 1) ↔ f i v = c • v := fun v => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
      have h1 : W' ≠ ⊥ := by
        intro e
        have h2 : w.1 ∈ W' := ⟨w.2, (hm _).2 (congrArg Subtype.val hw.apply_eq_smul)⟩
        rw [e, Submodule.mem_bot] at h2
        exact hw.2 (Subtype.ext h2)
      have h2 : W' < W := lt_of_le_of_ne inf_le_left fun e => by
        obtain ⟨v, hv, hv2⟩ := hi c
        rw [← e] at hv; exact hv2 ((hm v).1 hv.2)
      obtain ⟨v, hv, h0, χ, hχ⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt h2) W' rfl h1 (fun j v hv => ⟨hs j v hv.1, by
        refine (hm _).2 ?_
        have := congrArg (fun T => T v) (hc i j)
        simp only [Module.End.mul_apply] at this
        rw [this, (hm v).1 hv.2, map_smul]⟩)
      exact ⟨v, hv.1, h0, χ, hχ⟩

omit [IsAlgClosed k] in
theorem ch_of {G : Type} [Group G] {η : G → k} (h1 : η 1 = 1) (h : ∀ s, η s ≠ 0 → ∃ c : k, ∀ x, η (s * x) = c * η x) : ∀ s, η s ≠ 0 → ∀ x, η (s * x) = η s * η x := by
  intro s hs x
  obtain ⟨c, hc⟩ := h s hs
  have := hc 1; rw [mul_one, h1, mul_one] at this
  rw [this, hc]

theorem p1 : ∀ x : Perm (Fin 3), Perm.sign x = -1 → x * cy = cy⁻¹ * x := by decide

theorem p2 : ∀ x : Perm (Fin 3), Perm.sign x = 1 → x = 1 ∨ x = cy ∨ x = cy⁻¹ := by decide

theorem p3 : ∀ x : Perm (Fin 3), Perm.sign x = -1 → x = swap 0 1 ∨ x = cy * swap 0 1 ∨ x = cy⁻¹ * swap 0 1 := by decide

theorem p4 : ∀ x y : Perm (Fin 3), x ≠ 1 → y ≠ 1 → x ≠ y → Perm.sign x = -1 → Perm.sign y = -1 → x * y = cy ∨ x * y = cy⁻¹ := by decide

theorem p5 : ∀ x : Perm (Fin 3), Perm.sign x = -1 → x * x = 1 ∧ x ≠ 1 := by decide

theorem p6 : cy * cy * cy = 1 := by decide

theorem sgn2 (x : Perm (Fin 3)) : Perm.sign x = 1 ∨ Perm.sign x = -1 := Int.units_eq_one_or _

theorem perm_red (S : Subgroup (Perm (Fin 3))) (Y : Submodule k (Perm (Fin 3) → k)) (hs : ∀ y ∈ Y, ∀ s, y s ≠ 0 → s ∈ S)
    (hl : ∀ y ∈ Y, ∀ t ∈ S, (fun s => y (t * s)) ∈ Y) (hr : ∀ y ∈ Y, ∀ t ∈ S, (fun s => y (s * t)) ∈ Y) (y : Perm (Fin 3) → k) (hy : y ∈ Y) (h1 : y 1 = 1) :
    ∃ η ∈ Y, η 1 = 1 ∧ ∀ s, η s ≠ 0 → ∀ x, η (s * x) = η s * η x := by
  by_cases hc : cy ∈ S
  · obtain ⟨v, hv, h0, χ, hχ⟩ := common_eig (ι := Unit) (fun _ => LinearMap.funLeft k k fun s : Perm (Fin 3) => cy * s) (fun _ _ => Commute.refl _) _ Y rfl
      (fun e => by rw [e, Submodule.mem_bot] at hy; rw [hy] at h1; exact zero_ne_one h1) (fun _ v hv => hl v hv cy hc)
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 h0
    let ω := χ ()
    let y₁ : Perm (Fin 3) → k := (v s₀)⁻¹ • fun s => v (s * s₀)
    have hy₁ : y₁ ∈ Y := Y.smul_mem _ (hr v hv s₀ (hs v hv s₀ hs₀))
    have y1 : y₁ 1 = 1 := by simp only [y₁, Pi.smul_apply, one_mul, smul_eq_mul]; exact inv_mul_cancel₀ hs₀
    have yc : ∀ x, y₁ (cy * x) = ω * y₁ x := by
      intro x
      have := congrFun (hχ ()) (x * s₀)
      simp only [LinearMap.funLeft_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [y₁, Pi.smul_apply, smul_eq_mul, mul_assoc, this]; ring
    have h3 : ω * ω * ω = 1 := by
      have := yc (cy * cy)
      rw [← mul_assoc, p6, y1] at this
      have e2 := yc cy
      have e3 := yc 1
      rw [mul_one, y1, mul_one] at e3
      rw [e2, e3] at this; rw [mul_assoc]; exact this.symm
    have hω : ω ≠ 0 := by rintro e; rw [e] at h3; simp at h3
    have yci : ∀ x, y₁ (cy⁻¹ * x) = ω⁻¹ * y₁ x := by
      intro x
      have := yc (cy⁻¹ * x)
      rw [mul_inv_cancel_left] at this; rw [this, inv_mul_cancel_left₀ hω]
    by_cases h2 : ω * ω = 1
    · have hω1 : ω = 1 := by rw [h2, one_mul] at h3; exact h3
      rw [hω1] at yc yci; simp only [inv_one, one_mul] at yc yci
      have ev : ∀ x, Perm.sign x = 1 → y₁ x = 1 := by
        intro x hx
        rcases p2 x hx with rfl | rfl | rfl
        · exact y1
        · rw [← mul_one cy, yc, y1]
        · rw [← mul_one cy⁻¹, yci, y1]
      by_cases ht : swap 0 1 ∈ S
      · set b := y₁ (swap 0 1) with hb
        have od : ∀ x, Perm.sign x = -1 → y₁ x = b := by
          intro x hx
          rcases p3 x hx with rfl | rfl | rfl
          · rfl
          · rw [yc]
          · rw [yci]
        have hsw : Perm.sign (swap (0 : Fin 3) 1) = -1 := by decide
        by_cases hb1 : 1 + b = 0
        · have hb2 : b = -1 := (neg_eq_of_add_eq_zero_right hb1).symm
          refine ⟨y₁, hy₁, y1, ch_of y1 fun s _ => ?_⟩
          rcases sgn2 s with h | h
          · refine ⟨1, fun x => ?_⟩
            rcases sgn2 x with h' | h'
            · rw [ev _ (by rw [Perm.sign_mul, h, h', one_mul]), ev x h', one_mul]
            · rw [od _ (by rw [Perm.sign_mul, h, h', one_mul]), od x h', one_mul]
          · refine ⟨-1, fun x => ?_⟩
            rcases sgn2 x with h' | h'
            · rw [od _ (by rw [Perm.sign_mul, h, h', mul_one]), ev x h', hb2, mul_one]
            · rw [ev _ (by rw [Perm.sign_mul, h, h']; rfl), od x h', hb2]; ring
        · have e : ((1 + b)⁻¹ • (y₁ + fun s => y₁ (swap 0 1 * s))) = fun _ => 1 := by
            ext x
            simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
            rcases sgn2 x with h' | h'
            · rw [ev x h', od _ (by rw [Perm.sign_mul, hsw, h', mul_one])]; exact inv_mul_cancel₀ hb1
            · rw [od x h', ev _ (by rw [Perm.sign_mul, hsw, h']; rfl), add_comm b 1]; exact inv_mul_cancel₀ hb1
          refine ⟨_, e ▸ Y.smul_mem _ (Y.add_mem hy₁ (hl _ hy₁ _ ht)), rfl, fun _ _ _ => (one_mul _).symm⟩
      · have od : ∀ x, Perm.sign x = -1 → y₁ x = 0 := by
          intro x hx
          by_contra hne
          have hxS := hs _ hy₁ x hne
          apply ht
          rcases p3 x hx with rfl | rfl | rfl
          · exact hxS
          · exact (S.mul_mem_cancel_left hc).1 hxS
          · exact (S.mul_mem_cancel_left (S.inv_mem hc)).1 hxS
        refine ⟨y₁, hy₁, y1, ch_of y1 fun s hs' => ?_⟩
        have hse : Perm.sign s = 1 := (sgn2 s).resolve_right fun h => hs' (od s h)
        refine ⟨1, fun x => ?_⟩
        rcases sgn2 x with h' | h'
        · rw [ev _ (by rw [Perm.sign_mul, hse, h', one_mul]), ev x h', one_mul]
        · rw [od _ (by rw [Perm.sign_mul, hse, h', one_mul]), od x h', one_mul]
    · have hd : ω - ω⁻¹ ≠ 0 := by
        intro e; apply h2
        have := sub_eq_zero.1 e
        nth_rewrite 2 [this]; exact mul_inv_cancel₀ hω
      let η : Perm (Fin 3) → k := (ω - ω⁻¹)⁻¹ • ((fun s => y₁ (s * cy)) - ω⁻¹ • y₁)
      have hη : η ∈ Y := Y.smul_mem _ (Y.sub_mem (hr _ hy₁ cy hc) (Y.smul_mem _ hy₁))
      have ηa : ∀ x, η x = (ω - ω⁻¹)⁻¹ * (y₁ (x * cy) - ω⁻¹ * y₁ x) := fun x => rfl
      have od : ∀ x, Perm.sign x = -1 → η x = 0 := by
        intro x hx; rw [ηa, p1 x hx, yci, sub_self, mul_zero]
      have η1 : η 1 = 1 := by
        rw [ηa, one_mul, y1, mul_one]
        have := yc 1; rw [mul_one, y1, mul_one] at this
        rw [this]; exact inv_mul_cancel₀ hd
      have ηc : ∀ x, η (cy * x) = ω * η x := by intro x; rw [ηa, ηa, mul_assoc, yc, yc]; ring
      have ηci : ∀ x, η (cy⁻¹ * x) = ω⁻¹ * η x := by intro x; rw [ηa, ηa, mul_assoc, yci, yci]; ring
      refine ⟨η, hη, η1, ch_of η1 fun s hs' => ?_⟩
      have hse : Perm.sign s = 1 := (sgn2 s).resolve_right fun h => hs' (od s h)
      rcases p2 s hse with rfl | rfl | rfl
      · exact ⟨1, fun x => by rw [one_mul, one_mul]⟩
      · exact ⟨ω, ηc⟩
      · exact ⟨ω⁻¹, ηci⟩
  · have hS : ∀ s ∈ S, s = 1 ∨ Perm.sign s = -1 := by
      intro s hsS
      rcases sgn2 s with h | h
      · rcases p2 s h with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hsS hc
        · exact absurd (by simpa using S.inv_mem hsS) hc
      · exact Or.inr h
    by_cases ht : ∃ τ ∈ S, τ ≠ 1
    · obtain ⟨τ, hτ, hτ1⟩ := ht
      have hτs := (hS τ hτ).resolve_left hτ1
      have hττ := (p5 τ hτs).1
      have hS2 : ∀ s ∈ S, s = 1 ∨ s = τ := by
        intro s hsS
        rcases hS s hsS with h | h
        · exact Or.inl h
        · right; by_contra hne
          rcases p4 s τ (p5 s h).2 hτ1 hne h hτs with e | e
          · exact hc (e ▸ S.mul_mem hsS hτ)
          · exact hc (by have := S.inv_mem (e ▸ S.mul_mem hsS hτ); simpa using this)
      by_cases hb : 1 + y τ = 0
      · have hb2 : y τ = -1 := (neg_eq_of_add_eq_zero_right hb).symm
        refine ⟨y, hy, h1, ch_of h1 fun s hs' => ?_⟩
        rcases hS2 s (hs y hy s hs') with rfl | rfl
        · exact ⟨1, fun x => by rw [one_mul, one_mul]⟩
        · refine ⟨-1, fun x => ?_⟩
          by_cases hx : x ∈ S
          · rcases hS2 x hx with rfl | rfl
            · rw [mul_one, hb2, h1, mul_one]
            · rw [hττ, h1, hb2]; ring
          · have e1 : y x = 0 := by by_contra h; exact hx (hs y hy x h)
            have e2 : y (s * x) = 0 := by by_contra h; exact hx ((S.mul_mem_cancel_left hτ).1 (hs y hy _ h))
            rw [e1, e2, mul_zero]
      · let η : Perm (Fin 3) → k := (1 + y τ)⁻¹ • (y + fun s => y (τ * s))
        have hη : η ∈ Y := Y.smul_mem _ (Y.add_mem hy (hl y hy τ hτ))
        have ηa : ∀ x, η x = (1 + y τ)⁻¹ * (y x + y (τ * x)) := fun x => rfl
        have η1 : η 1 = 1 := by rw [ηa, h1, mul_one]; exact inv_mul_cancel₀ hb
        refine ⟨η, hη, η1, ch_of η1 fun s hs' => ⟨1, fun x => ?_⟩⟩
        rcases hS2 s (hs η hη s hs') with rfl | rfl
        · rw [one_mul, one_mul]
        · rw [ηa, ηa, ← mul_assoc, hττ, one_mul, one_mul]; congr 1; exact add_comm _ _
    · push Not at ht
      refine ⟨y, hy, h1, ch_of h1 fun s hs' => ⟨1, fun x => ?_⟩⟩
      rw [ht s (hs y hy s hs'), one_mul, one_mul]

open SemidirectProduct in
/-- THE REDUCTION -/
theorem red_main {D : ℕ} [NeZero D] (J : Submodule k (Gam D → k)) (hl : ∀ z ∈ J, ∀ h, (fun g => z (h * g)) ∈ J) (hr : ∀ z ∈ J, ∀ h, (fun g => z (g * h)) ∈ J) (hJ : J ≠ ⊥) :
    ∃ z ∈ J, z 1 = 1 ∧ (∀ g, z g ≠ 0 → ∀ x, z (g * x) = z g * z x) ∧ ∀ a, z (inl a) ≠ 0 := by
  have hcm : ∀ a b : Multiplicative (AA D), a * b = b * a := fun a b => mul_comm a b
  obtain ⟨v, hv, h0, χ, hχ⟩ := common_eig (ι := Multiplicative (AA D) ⊕ Multiplicative (AA D))
    (Sum.elim (fun a => LinearMap.funLeft k k fun g : Gam D => inl a * g) (fun a => LinearMap.funLeft k k fun g : Gam D => g * inl a)) (by
      rintro (a | a) (b | b) <;> refine LinearMap.ext fun z => funext fun g => congrArg z ?_
      · change inl b * (inl a * g) = inl a * (inl b * g); rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hcm]
      · change inl a * g * inl b = inl a * (g * inl b); rw [mul_assoc]
      · change inl b * (g * inl a) = inl b * g * inl a; rw [mul_assoc]
      · change g * inl a * inl b = g * inl b * inl a; rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, hcm]) _ J rfl hJ (by
      rintro (a | a) v hv
      · exact hl v hv _
      · exact hr v hv _)
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 h0
  have e1 : ∀ a g, v (inl a * g) = χ (Sum.inl a) * v g := fun a g => congrFun (hχ (Sum.inl a)) g
  have e2 : ∀ a g, v (g * inl a) = χ (Sum.inr a) * v g := fun a g => congrFun (hχ (Sum.inr a)) g
  let z : Gam D → k := (v g₀)⁻¹ • fun g => v (g * g₀)
  have hz : z ∈ J := J.smul_mem _ (hr v hv g₀)
  have z1 : z 1 = 1 := by simp only [z, Pi.smul_apply, one_mul, smul_eq_mul]; exact inv_mul_cancel₀ hg₀
  have conjl : ∀ (g : Gam D) (a : Multiplicative (AA D)), ∃ b, g * inl a = inl b * g := by
    intro g a
    have : g * inl a * g⁻¹ ∈ (inl : Multiplicative (AA D) →* Gam D).range := by
      rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker]; simp
    obtain ⟨b, hb⟩ := this
    exact ⟨b, by rw [hb]; group⟩
  have conjr : ∀ (g : Gam D) (a : Multiplicative (AA D)), ∃ b, inl a * g = g * inl b := by
    intro g a
    have : g⁻¹ * inl a * g ∈ (inl : Multiplicative (AA D) →* Gam D).range := by
      rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker]; simp
    obtain ⟨b, hb⟩ := this
    exact ⟨b, by rw [hb]; group⟩
  let α : Multiplicative (AA D) → k := fun a => z (inl a)
  have zl : ∀ a g, z (inl a * g) = α a * z g := by
    have h2 : ∀ a g, z (inl a * g) = χ (Sum.inl a) * z g := by
      intro a g; simp only [z, Pi.smul_apply, smul_eq_mul, mul_assoc, e1]; ring
    intro a g
    have h3 := h2 a 1; rw [mul_one, z1, mul_one] at h3
    rw [h2]; simp only [α]; rw [h3]
  have zr : ∀ a g, z (g * inl a) = α a * z g := by
    intro a g
    obtain ⟨b, hb⟩ := conjr g₀ a
    have h2 : ∀ g, z (g * inl a) = χ (Sum.inr b) * z g := by
      intro g
      simp only [z, Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc g, hb, ← mul_assoc, e2]; ring
    have h3 := h2 1; rw [one_mul, z1, mul_one] at h3
    rw [h2]; simp only [α]; rw [h3]
  have αm : ∀ a b, α (a * b) = α a * α b := fun a b => by simp only [α]; rw [map_mul, zl]
  have α1 : α 1 = 1 := by simp only [α]; rw [map_one, z1]
  have αne : ∀ a, α a ≠ 0 := fun a h => by
    have := αm a a⁻¹; rw [mul_inv_cancel, α1, h, zero_mul] at this; exact one_ne_zero this
  let S : Subgroup (Perm (Fin 3)) :=
    { carrier := {s | ∀ a, α (act D s a) = α a}
      mul_mem' := fun {s t} hs ht a => by rw [map_mul, MulAut.mul_apply, hs, ht]
      one_mem' := fun a => by rw [map_one]; rfl
      inv_mem' := fun {s} hs a => by have := hs (act D s⁻¹ a); rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one] at this; exact this.symm }
  let Z : (Perm (Fin 3) → k) → Gam D → k := fun η g => α g.left * η g.right
  let Y : Submodule k (Perm (Fin 3) → k) :=
    { carrier := {η | (∀ s, η s ≠ 0 → s ∈ S) ∧ Z η ∈ J}
      add_mem' := fun {a b} ha hb => ⟨fun s h => by
          by_cases h' : a s = 0
          · exact hb.1 s fun e => h (by rw [Pi.add_apply, h', e, add_zero])
          · exact ha.1 s h', by
          have : Z (a + b) = Z a + Z b := by ext g; simp only [Z, Pi.add_apply]; ring
          rw [this]; exact J.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨fun s h => absurd rfl h, by
          have : Z 0 = 0 := by ext g; simp [Z]
          rw [this]; exact J.zero_mem⟩
      smul_mem' := fun c a ha => ⟨fun s h => ha.1 s fun e => h (by rw [Pi.smul_apply, e, smul_zero]), by
          have : Z (c • a) = c • Z a := by ext g; simp only [Z, Pi.smul_apply, smul_eq_mul]; ring
          rw [this]; exact J.smul_mem _ ha.2⟩ }
  have hyZ : Z (fun s => z (inr s)) = z := by
    ext g; simp only [Z]; rw [← zl, inl_left_mul_inr_right]
  obtain ⟨η, hη, η1, hch⟩ := perm_red S Y (fun y hy => hy.1) (fun y hy t ht => ⟨fun s h => (S.mul_mem_cancel_left ht).1 (hy.1 _ h), by
      have : Z (fun s => y (t * s)) = fun g => Z y (inr t * g) := by
        ext g; simp only [Z, mul_left, mul_right, left_inr, right_inr, one_mul]; rw [ht]
      rw [this]; exact hl _ hy.2 _⟩) (fun y hy t ht => ⟨fun s h => (S.mul_mem_cancel_right ht).1 (hy.1 _ h), by
      have : Z (fun s => y (s * t)) = fun g => Z y (g * inr t) := by
        ext g; simp only [Z, mul_left, mul_right, left_inr, right_inr, map_one, mul_one]
      rw [this]; exact hr _ hy.2 _⟩) (fun s => z (inr s)) ⟨fun s hsz a => by
      have e3 := zr a (inr s)
      have e4 : (inr s : Gam D) * inl a = inl (act D s a) * inr s := by
        refine SemidirectProduct.ext ?_ ?_ <;> simp
      rw [e4, zl] at e3; exact mul_right_cancel₀ hsz e3, by rw [hyZ]; exact hz⟩ (by simp only [map_one, z1])
  refine ⟨Z η, hη.2, by simp only [Z, one_left, one_right, α1, η1, mul_one], ch_of (by simp only [Z, one_left, one_right, α1, η1, mul_one]) fun g hg => ?_, fun a => ?_⟩
  · have hg1 : η g.right ≠ 0 := right_ne_zero_of_mul hg
    refine ⟨Z η g, fun x => ?_⟩
    simp only [Z, mul_left, mul_right]
    rw [αm, hη.1 _ hg1, hch _ hg1]; ring
  · simp only [Z, left_inl, right_inl, η1, mul_one]; exact αne a

end L101E8RED

end

section

namespace L101E8CORE

open L101E8GRP

section uex

variable {k : Type} [Field k] {G Ω : Type} [Group G] [MulAction G Ω]

theorem conj_pow (A : Subgroup G) (σ : G) (nσ : ∀ a ∈ A, σ * a * σ⁻¹ ∈ A) (i : ℕ) : ∀ a ∈ A, ∃ b ∈ A, σ ^ i * a = b * σ ^ i := by
  induction i with
  | zero => intro a ha; exact ⟨a, ha, by simp⟩
  | succ i ih =>
    intro a ha
    obtain ⟨b, hb, e⟩ := ih _ (nσ a ha)
    refine ⟨b, hb, ?_⟩
    calc σ ^ (i + 1) * a = σ ^ i * (σ * a * σ⁻¹) * σ := by rw [pow_succ]; group
      _ = b * σ ^ (i + 1) := by rw [e, pow_succ, mul_assoc]

/-- a function invariant under `A` whose translates by the powers of `σ` have the sum 1 off `Z` -/
theorem uex (A : Subgroup G) (σ : G) (q : ℕ) (hq : 0 < q) (hσ : σ ^ q = 1) (nσ : ∀ a ∈ A, σ * a * σ⁻¹ ∈ A) (Z : Set Ω)
    (hV : ∀ v ∉ Z, ∀ i : ℕ, ∀ a ∈ A, σ ^ i • v = a • v → q ∣ i) :
    ∃ u : Ω → k, (∀ a ∈ A, T a u = u) ∧ ∀ v ∉ Z, ∑ i ∈ Finset.range q, u (σ ^ i • v) = 1 := by
  classical
  have hinv : ∀ i : ℕ, σ ^ ((q - 1) * i + i) = 1 := by
    intro i
    have : (q - 1) * i + i = q * i := by obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩; simp; ring
    rw [this, pow_mul, hσ, one_pow]
  let s : Setoid Ω :=
    { r := fun v w => ∃ a ∈ A, ∃ i : ℕ, a • σ ^ i • v = w
      iseqv :=
        { refl := fun v => ⟨1, A.one_mem, 0, by simp⟩
          symm := by
            rintro v w ⟨a, ha, i, rfl⟩
            obtain ⟨b, hb, e⟩ := conj_pow A σ nσ ((q - 1) * i) a ha
            refine ⟨b⁻¹, A.inv_mem hb, (q - 1) * i, ?_⟩
            rw [← mul_smul (σ ^ _) a, e, mul_smul, ← mul_smul (σ ^ _) (σ ^ _), ← pow_add, hinv, one_smul, inv_smul_smul]
          trans := by
            rintro v w x ⟨a, ha, i, rfl⟩ ⟨a', ha', j, rfl⟩
            obtain ⟨b, hb, e⟩ := conj_pow A σ nσ j a ha
            refine ⟨a' * b, A.mul_mem ha' hb, j + i, ?_⟩
            rw [← mul_smul (σ ^ _) a, e, mul_smul, mul_smul, pow_add, mul_smul] } }
  let w : Ω → Ω := fun v => (Quotient.mk s v).out
  have wr : ∀ v, ∃ a ∈ A, ∃ i : ℕ, a • σ ^ i • v = w v := fun v => s.symm (Quotient.mk_out v)
  have wa : ∀ a ∈ A, ∀ v, w (a • v) = w v := fun a ha v => by
    have : Quotient.mk s (a • v) = Quotient.mk s v := Quotient.sound (s.symm ⟨a, ha, 0, by simp⟩)
    simp only [w, this]
  have ws : ∀ (i : ℕ) v, w (σ ^ i • v) = w v := fun i v => by
    have : Quotient.mk s (σ ^ i • v) = Quotient.mk s v := Quotient.sound (s.symm ⟨1, A.one_mem, i, by simp⟩)
    simp only [w, this]
  refine ⟨fun v => if ∃ a ∈ A, a • w v = v then 1 else 0, fun a ha => ?_, fun v hv => ?_⟩
  · ext v
    simp only [T_apply, wa a ha]
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨b, hb, e⟩; exact ⟨a⁻¹ * b, A.mul_mem (A.inv_mem ha) hb, by rw [mul_smul, e, inv_smul_smul]⟩
    · rintro ⟨b, hb, e⟩; exact ⟨a * b, A.mul_mem ha hb, by rw [mul_smul, e]⟩
  · simp only [ws]
    obtain ⟨a, ha, i, e⟩ := wr v
    have e1 : σ ^ (i % q) • v = a⁻¹ • w v := by
      rw [← e, inv_smul_smul]; conv_rhs => rw [← Nat.div_add_mod i q, pow_add, pow_mul, hσ, one_pow, one_mul]
    rw [Finset.sum_eq_single (i % q)]
    · rw [ite_eq_left]; exact ⟨a⁻¹, A.inv_mem ha, e1.symm⟩
    · intro j hj hne
      rw [ite_eq_right]
      rintro ⟨b, hb, e2⟩
      apply hne
      have two : ∀ (m n : ℕ) (a b : G), a ∈ A → b ∈ A → m ≤ n → n < q → a • w v = σ ^ m • v → b • w v = σ ^ n • v → m = n := by
        intro m n a b ha hb hmn hn h1 h2
        have h3 : σ ^ n • v = (b * a⁻¹) • σ ^ m • v := by rw [← h1, ← h2, mul_smul, inv_smul_smul]
        obtain ⟨c, hc, e3⟩ := conj_pow A σ nσ ((q - 1) * m) (b * a⁻¹) (A.mul_mem hb (A.inv_mem ha))
        have h4 : σ ^ (n - m) • v = c • v := by
          have h5 := congrArg (fun x => σ ^ ((q - 1) * m) • x) h3
          replace h5 : σ ^ ((q - 1) * m) • σ ^ n • v = σ ^ ((q - 1) * m) • (b * a⁻¹) • σ ^ m • v := h5
          rw [← mul_smul, ← mul_smul, e3, ← pow_add, mul_smul c, ← mul_smul (σ ^ _) (σ ^ _), ← pow_add, hinv, one_smul] at h5
          rw [← h5]; congr 1
          have : (q - 1) * m + n = ((q - 1) * m + m) + (n - m) := by omega
          rw [this, pow_add, hinv, one_mul]
        have h6 := hV v hv _ c hc h4
        have := Nat.eq_zero_of_dvd_of_lt h6 (by omega); omega
      have hj' := Finset.mem_range.1 hj
      have hi' := Nat.mod_lt i hq
      rcases le_total j (i % q) with h | h
      · exact two j (i % q) b a⁻¹ hb (A.inv_mem ha) h hi' e2 e1.symm
      · exact (two (i % q) j a⁻¹ b (A.inv_mem ha) hb h hj' e1.symm e2).symm
    · intro h; exact absurd (Finset.mem_range.2 (Nat.mod_lt i hq)) h

end uex

theorem card_ne {G : Type} [Group G] {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : Subgroup G) [Fintype A] (h : ∀ g ∈ A, g ^ p = 1 → g = 1) : (Fintype.card A : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k p]
  intro hd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hd
  have h1 : g.1 ^ p = 1 := by have := pow_orderOf_eq_one g; rw [hg] at this; exact congrArg Subtype.val this
  have h2 : g = 1 := Subtype.ext (h g.1 g.2 h1)
  rw [h2, orderOf_one] at hg; exact (Fact.out : p.Prime).one_lt.ne hg

/-- THE COUNT for a subgroup `H` of a group `Γ`, all data in `Γ` -/
theorem gen {Γ : Type} [Group Γ] [Finite Γ] {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {Ω₀ Ω₁ Ω₂ : Type} [MulAction Γ Ω₀] [MulAction Γ Ω₁] [MulAction Γ Ω₂] [Fintype Ω₀] [Fintype Ω₁] [Fintype Ω₂]
    (d₀ : (Ω₀ → k) →ₗ[k] (Ω₁ → k)) (d₁ : (Ω₁ → k) →ₗ[k] (Ω₂ → k))
    (hd₀ : ∀ (g : Γ) f, d₀ (T g f) = T g (d₀ f)) (hd₁ : ∀ (g : Γ) f, d₁ (T g f) = T g (d₁ f))
    (E0 : ∀ c, d₀ c = 0 → ∃ a : k, c = fun _ => a) (E1 : ∀ y, d₁ y = 0 → ∃ c, d₀ c = y) (E10 : ∀ c, d₁ (d₀ c) = 0)
    (H : Subgroup Γ) (θ : H →* k) (hH : EqF (Ω := Ω₂) Set.univ θ ≤ LinearMap.range d₁)
    (A R : Subgroup Γ) (hAH : A ≤ H) (hA : ∀ g ∈ A, g ^ p = 1 → g = 1) (hR : ∀ g ∈ R, g ∈ H → g ^ p = 1 → g = 1)
    (σ : Γ) (hσH : σ ∈ H) (m : ℕ) (hσ : σ ^ p ^ m = 1) (nσ : ∀ a ∈ A, σ * a * σ⁻¹ ∈ A)
    (nR : ∀ r ∈ R, r ∈ H → ∀ a ∈ A, r * a * r⁻¹ ∈ A) (nR' : ∀ r ∈ R, r ∈ H → ∃ i : ℕ, r * σ * r⁻¹ = σ ^ i)
    (hgen : ∀ h ∈ H, ∃ a ∈ A, ∃ i : ℕ, ∃ r ∈ R, h = a * σ ^ i * r)
    (v₀ : Ω₀) (hV : ∀ v : Ω₀, (∃ a ∈ A, a • v₀ = v) ∨ ∀ i : ℕ, ∀ a ∈ A, σ ^ i • v = a • v → p ^ m ∣ i) :
    Module.finrank k (EqF (Ω := Ω₂) Set.univ θ) + Module.finrank k (EqF (Ω := Ω₀) Set.univ θ) ≤ Module.finrank k (EqF (Ω := Ω₁) Set.univ θ) + 3 := by
  classical
  let A1 := A.subgroupOf H
  let R1 := R.subgroupOf H
  let s1 : H := ⟨σ, hσH⟩
  have := Fintype.ofFinite A1
  have := Fintype.ofFinite R1
  have hp : p.Prime := Fact.out
  have hs1 : s1 ^ p ^ m = 1 := Subtype.ext hσ
  have hn1 : ∀ a ∈ A1, s1 * a * s1⁻¹ ∈ A1 := fun a ha => nσ a.1 ha
  obtain ⟨u, hu, hu1⟩ := uex (k := k) (Ω := Ω₀) A1 s1 (p ^ m) (pow_pos hp.pos m) hs1 hn1 {v | ∃ a ∈ A1, a • v₀ = v} (fun v hv i a ha e => by
    rcases hV v with ⟨b, hb, e'⟩ | h
    · exact absurd ⟨⟨b, hAH hb⟩, hb, e'⟩ hv
    · exact h i a.1 ha e)
  have hθ : θ s1 = 1 := by
    have h1 : θ s1 ^ p ^ m = 1 := by rw [← map_pow, hs1, map_one]
    have h2 : (θ s1 - 1) ^ p ^ m = 0 := by rw [sub_pow_char_pow, h1, one_pow, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos hp.pos m).ne' |>.1 h2)
  refine count θ d₀ d₁ (fun g f => hd₀ g.1 f) (fun g f => hd₁ g.1 f) E0 E1 E10 A1 R1 (card_ne p A1 fun g hg h => Subtype.ext (hA g.1 hg (congrArg Subtype.val h)))
    (card_ne p R1 fun g hg h => Subtype.ext (hR g.1 hg g.2 (congrArg Subtype.val h))) s1 (p ^ m) hs1 hθ hn1 ?_ ?_ u _ hu1 hu (LinearMap.proj v₀) ?_ v₀ hH
  · intro r hr s hs
    induction hs using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact Subgroup.subset_closure (Or.inl (nR r.1 hr r.2 x.1 hx))
      · rw [Set.mem_singleton_iff] at hx; subst hx
        obtain ⟨i, hi⟩ := nR' r.1 hr r.2
        have : r * s1 * r⁻¹ = s1 ^ i := Subtype.ext hi
        rw [this]; exact Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inr rfl)) i
    | one => simp
    | mul x y _ _ hx hy => have : r * (x * y) * r⁻¹ = (r * x * r⁻¹) * (r * y * r⁻¹) := by group
                           rw [this]; exact Subgroup.mul_mem _ hx hy
    | inv x _ hx => have : r * x⁻¹ * r⁻¹ = (r * x * r⁻¹)⁻¹ := by group
                    rw [this]; exact Subgroup.inv_mem _ hx
  · rw [eq_top_iff]; intro h _
    obtain ⟨a, ha, i, r, hr, e⟩ := hgen h.1 h.2
    have hrH : r ∈ H := by
      have : r = (a * σ ^ i)⁻¹ * h.1 := by rw [e]; group
      rw [this]; exact H.mul_mem (H.inv_mem (H.mul_mem (hAH ha) (H.pow_mem hσH i))) h.2
    have e2 : h = (⟨a, hAH ha⟩ : H) * s1 ^ i * ⟨r, hrH⟩ := Subtype.ext e
    rw [e2]
    refine Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl (Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ha)) (Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inr rfl)) i)))) (Subgroup.subset_closure (Or.inr hr))
  · rintro c hc h0 v ⟨a, ha, rfl⟩
    have := congrFun (hc a ha) v₀
    rw [T_apply, Pi.smul_apply] at this
    rw [this]; have h1 : c v₀ = 0 := h0
    rw [h1, smul_zero]

end L101E8CORE

end

section

namespace L101E8LT

/-- the local property of the endomorphism ring gives a summand -/
theorem summand {A M P : Type} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P] [Nontrivial P]
    (hT : traceIdeal A M = ⊤) (hloc : ∀ f : Module.End A P, IsUnit f ∨ IsUnit (1 - f)) :
    ∃ (i : P →ₗ[A] M) (r : M →ₗ[A] P), r ∘ₗ i = LinearMap.id := by
  by_contra hno
  let J : AddSubmonoid (Module.End A P) := AddSubmonoid.closure {e | ∃ (i : P →ₗ[A] M) (r : M →ₗ[A] P), e = r ∘ₗ i}
  have key : ∀ e ∈ J, ∀ u : Module.End A P, IsUnit u → IsUnit (u - e) := by
    intro e he
    induction he using AddSubmonoid.closure_induction with
    | mem e he =>
      obtain ⟨i, r, rfl⟩ := he
      rintro _ ⟨u, rfl⟩
      have h1 : ¬ IsUnit ((↑u⁻¹ : Module.End A P) * (r ∘ₗ i)) := by
        rintro ⟨w, hw⟩
        refine hno ⟨i, ((↑w⁻¹ : Module.End A P) * (↑u⁻¹ : Module.End A P)) ∘ₗ r, ?_⟩
        have : (↑w⁻¹ : Module.End A P) * ((↑u⁻¹ : Module.End A P) * (r ∘ₗ i)) = 1 := by rw [← hw, Units.inv_mul]
        rw [LinearMap.comp_assoc]; rw [← mul_assoc] at this; exact this
      have h2 := (hloc _).resolve_left h1
      have : (u : Module.End A P) - r ∘ₗ i = u * (1 - (↑u⁻¹ : Module.End A P) * (r ∘ₗ i)) := by rw [mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
      rw [this]; exact u.isUnit.mul h2
    | zero => intro u hu; rwa [sub_zero]
    | add e e' _ _ h h' => intro u hu; rw [← sub_sub]; exact h' _ (h u hu)
  have h1 : ∀ t ∈ traceIdeal A M, ∀ (f : P →ₗ[A] A) (x : P), (LinearMap.toSpanSingleton A P (t • x)) ∘ₗ f ∈ J := by
    intro t ht f x
    induction ht using Submodule.iSup_induction' with
    | mem φ t ht =>
      obtain ⟨m, rfl⟩ := ht
      refine AddSubmonoid.subset_closure ⟨(LinearMap.toSpanSingleton A M m) ∘ₗ f, (LinearMap.toSpanSingleton A P x) ∘ₗ φ, ?_⟩
      ext y; simp [mul_smul]
    | zero =>
      have : (LinearMap.toSpanSingleton A P ((0 : A) • x)) ∘ₗ f = 0 := by ext y; simp
      rw [this]; exact J.zero_mem
    | add s t _ _ hs ht =>
      have : (LinearMap.toSpanSingleton A P ((s + t) • x)) ∘ₗ f = (LinearMap.toSpanSingleton A P (s • x)) ∘ₗ f + (LinearMap.toSpanSingleton A P (t • x)) ∘ₗ f := by
        ext y; simp [add_smul, smul_add]
      rw [this]; exact J.add_mem hs ht
  obtain ⟨n, q, s, -, -, hqs⟩ := Module.Finite.exists_comp_eq_id_of_projective A P
  have h2 : (1 : Module.End A P) ∈ J := by
    have : (1 : Module.End A P) = ∑ j : Fin n, (LinearMap.toSpanSingleton A P ((1 : A) • q (Pi.single j 1))) ∘ₗ ((LinearMap.proj j : (Fin n → A) →ₗ[A] A) ∘ₗ s) := by
      ext y
      have h3 := LinearMap.congr_fun hqs y
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h3
      rw [Module.End.one_apply, LinearMap.sum_apply]
      conv_lhs => rw [← h3, pi_eq_sum_univ' (s y), map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, one_smul]; rfl
    rw [this]; exact J.sum_mem fun j _ => h1 1 (hT ▸ Submodule.mem_top) _ _
  have h3 := key 1 h2 1 isUnit_one
  rw [sub_self, isUnit_zero_iff] at h3
  obtain ⟨x, hx⟩ := exists_ne (0 : P)
  exact hx (by simpa using (LinearMap.congr_fun h3 x).symm)

/-- the endomorphism ring of an indecomposable projective lattice over `ℤ_p[Γ]` is local -/
theorem end_local {Γ : Type} [Group Γ] [Finite Γ] (p : ℕ) [Fact p.Prime] {P : Type} [AddCommGroup P] [Module (MonoidAlgebra ℤ_[p] Γ) P]
    [Module.Finite (MonoidAlgebra ℤ_[p] Γ) P] [Module.Projective (MonoidAlgebra ℤ_[p] Γ) P] (hP : Indec (MonoidAlgebra ℤ_[p] Γ) P) (f : Module.End (MonoidAlgebra ℤ_[p] Γ) P) :
    IsUnit f ∨ IsUnit (1 - f) := by
  classical
  let _ : Module ℤ_[p] P := Module.compHom P (algebraMap ℤ_[p] (MonoidAlgebra ℤ_[p] Γ))
  have : IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] Γ) P := ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  have : Module.Finite ℤ_[p] P := Module.Finite.trans (MonoidAlgebra ℤ_[p] Γ) P
  have : Module.Free ℤ_[p] P := by
    obtain ⟨n, q, s, -, hs, -⟩ := Module.Finite.exists_comp_eq_id_of_projective (MonoidAlgebra ℤ_[p] Γ) P
    have : Module.Finite ℤ_[p] (Fin n → MonoidAlgebra ℤ_[p] Γ) := inferInstance
    have : Module.Free ℤ_[p] (Fin n → MonoidAlgebra ℤ_[p] Γ) := inferInstance
    exact Module.Free.of_equiv (LinearEquiv.ofInjective (s.restrictScalars ℤ_[p]) hs).symm
  let b := Module.Free.chooseBasis ℤ_[p] P
  let ι := Module.Free.ChooseBasisIndex ℤ_[p] P
  let Φ : Module.End ℤ_[p] P ≃ₐ[ℤ_[p]] Matrix ι ι ℤ_[p] := LinearMap.toMatrixAlgEquiv b
  have cpt : CompactSpace (Matrix ι ι ℤ_[p]) := inferInstanceAs (CompactSpace (ι → ι → ℤ_[p]))
  let R (h : Module.End (MonoidAlgebra ℤ_[p] Γ) P) : Module.End ℤ_[p] P := h.restrictScalars ℤ_[p]
  let F := Φ (R f)
  let act (g : Γ) : Module.End ℤ_[p] P := Module.toModuleEnd ℤ_[p] (S := MonoidAlgebra ℤ_[p] Γ) P (MonoidAlgebra.single g 1)
  let s : Set (Matrix ι ι ℤ_[p]) := closure (Set.range fun n : ℕ => F ^ (n + 1))
  obtain ⟨e, he, hee⟩ := exists_idempotent_in_compact_subsemigroup (fun r : Matrix ι ι ℤ_[p] => continuous_id.mul continuous_const) s ⟨F, subset_closure ⟨0, by simp⟩⟩ isClosed_closure.isCompact (by
    intro x hx y hy
    refine map_mem_closure₂ continuous_mul hx hy ?_
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨m + n + 1, by simp only; rw [← pow_add]; congr 1; ring⟩)
  have hcomm : ∀ g, e * Φ (act g) = Φ (act g) * e := by
    intro g
    have hcl : IsClosed {A : Matrix ι ι ℤ_[p] | A * Φ (act g) = Φ (act g) * A} := isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    refine (closure_minimal ?_ hcl) he
    rintro _ ⟨n, rfl⟩
    have h1 : Commute F (Φ (act g)) := by
      change F * Φ (act g) = Φ (act g) * F
      simp only [F]; rw [← map_mul, ← map_mul]; congr 1
      ext x; exact f.map_smul _ _
    exact h1.pow_left (n + 1)
  let e' : Module.End ℤ_[p] P := Φ.symm e
  have hc' : ∀ (g : Γ) x, e' (MonoidAlgebra.single g (1 : ℤ_[p]) • x) = MonoidAlgebra.single g (1 : ℤ_[p]) • e' x := by
    intro g x
    have h1 : e' * act g = act g * e' := by
      apply Φ.injective; rw [map_mul, map_mul]; simp only [e', AlgEquiv.apply_symm_apply]; exact hcomm g
    exact LinearMap.congr_fun h1 x
  let ε : P →ₗ[MonoidAlgebra ℤ_[p] Γ] P := MonoidAlgebra.equivariantOfLinearOfComm e' hc'
  have hεε : IsIdempotentElem ε := by
    have h1 : e' * e' = e' := by apply Φ.injective; rw [map_mul]; simp only [e', AlgEquiv.apply_symm_apply]; exact hee
    ext x; exact LinearMap.congr_fun h1 x
  have hun : ∀ A : Matrix ι ι ℤ_[p], IsUnit A ↔ IsUnit A.det := fun A => Matrix.isUnit_iff_isUnit_det A
  have hop : IsOpen {x : ℤ_[p] | IsUnit x} := Units.isOpen
  have back : ∀ h : Module.End (MonoidAlgebra ℤ_[p] Γ) P, IsUnit (Φ (R h)) → IsUnit h := by
    intro h hh
    have h1 : IsUnit (R h) := by have := hh.map Φ.symm; rwa [AlgEquiv.symm_apply_apply] at this
    rw [Module.End.isUnit_iff] at h1 ⊢; exact h1
  rcases hP.2 _ _ (LinearMap.IsIdempotentElem.isCompl hεε) with h0 | h0
  · right
    have e0 : e = 0 := by
      have : e' = 0 := by ext x; exact LinearMap.congr_fun (LinearMap.range_eq_bot.1 h0) x
      have h2 := congrArg Φ this; simpa [e'] using h2
    have hU : IsOpen {A : Matrix ι ι ℤ_[p] | IsUnit (1 - A).det} := hop.preimage ((continuous_const.sub continuous_id).matrix_det)
    obtain ⟨_, h1, n, rfl⟩ := mem_closure_iff.1 he _ hU (by rw [e0]; simp)
    have h2 : IsUnit (1 - F ^ (n + 1)) := (hun _).2 h1
    rw [← mul_neg_geom_sum] at h2
    have h3 : Commute (1 - F) (∑ i ∈ Finset.range (n + 1), F ^ i) := Commute.sum_right _ _ _ fun i _ => ((Commute.one_left F).sub_left (Commute.refl F)).pow_right i
    have h4 := (h3.isUnit_mul_iff.1 h2).1
    refine back _ ?_
    have : Φ (R (1 - f)) = 1 - F := by
      have : R (1 - f) = 1 - R f := rfl
      rw [this, map_sub, map_one]
    rw [this]; exact h4
  · left
    have e1 : e = 1 := by
      have h5 : ε = 1 := by
        have h6 := LinearMap.ker_eq_bot.1 h0
        ext x; exact h6 (LinearMap.congr_fun hεε x)
      have : e' = 1 := by ext x; exact LinearMap.congr_fun h5 x
      have h2 := congrArg Φ this; simpa [e'] using h2
    have hU : IsOpen {A : Matrix ι ι ℤ_[p] | IsUnit A.det} := hop.preimage (continuous_id.matrix_det)
    obtain ⟨_, h1, n, rfl⟩ := mem_closure_iff.1 he _ hU (by rw [e1]; simp)
    have h2 : IsUnit (F ^ (n + 1)) := (hun _).2 h1
    exact back f (isUnit_pow_succ_iff.1 h2)

theorem pims_of_trace {Γ : Type} [Group Γ] [Finite Γ] {K : Type} [AddCommGroup K] (p : ℕ) [Fact p.Prime] (ρ : Representation ℤ Γ K)
    (h : traceIdeal (MonoidAlgebra ℤ_[p] Γ) (loc p ρ).asModule = ⊤) : Pims p ρ := by
  intro P _ _ hf hp hi
  have := hi.1
  exact summand h (end_local p hi)

end L101E8LT

end

section

namespace L101E8E3

open Equiv L101E8GRP L101E8CORE L101E8LT SemidirectProduct

variable {D : ℕ} (C : Cx D)

theorem Cx.K_apply (g : Gam D) (x : LinearMap.ker C.d2) : (C.K g x).1 = Finsupp.mapDomain (g • ·) x.1 := rfl

section cochains

variable {k : Type} [Field k] {Ω Ω' : Type}

/-- the cochain map dual to a chain map -/
noncomputable def co (d : (Ω' →₀ ℤ) →ₗ[ℤ] (Ω →₀ ℤ)) : (Ω → k) →ₗ[k] (Ω' → k) where
  toFun c e := Finsupp.linearCombination ℤ c (d (Finsupp.single e 1))
  map_add' c c' := by ext e; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' a c := by ext e; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

theorem lin_co (d : (Ω' →₀ ℤ) →ₗ[ℤ] (Ω →₀ ℤ)) (c : Ω → k) (x : Ω' →₀ ℤ) : Finsupp.linearCombination ℤ (co d c) x = Finsupp.linearCombination ℤ c (d x) := by
  have : Finsupp.linearCombination ℤ (co d c) = Finsupp.linearCombination ℤ c ∘ₗ d := by
    refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
    simp [co]
  rw [this]; rfl

theorem lin_inj {c c' : Ω → k} (h : ∀ x : Ω →₀ ℤ, Finsupp.linearCombination ℤ c x = Finsupp.linearCombination ℤ c' x) : c = c' := by
  ext v; simpa using h (Finsupp.single v 1)

theorem lin_T {G : Type} [Group G] [MulAction G Ω] (g : G) (c : Ω → k) (x : Ω →₀ ℤ) : Finsupp.linearCombination ℤ (T g c) x = Finsupp.linearCombination ℤ c (Finsupp.mapDomain (g • ·) x) := by
  rw [Finsupp.linearCombination_mapDomain]; rfl

theorem co_T {G : Type} [Group G] [MulAction G Ω] [MulAction G Ω'] (d : (Ω' →₀ ℤ) →ₗ[ℤ] (Ω →₀ ℤ)) (hd : ∀ (g : G) x, d (Finsupp.mapDomain (g • ·) x) = Finsupp.mapDomain (g • ·) (d x))
    (g : G) (c : Ω → k) : co d (T g c) = T g (co d c) := by
  refine lin_inj fun x => ?_
  rw [lin_co, lin_T, lin_T, lin_co, hd]

/-- functionals extend, because the next image is free -/
theorem extend {L : Type} [AddCommGroup L] [Module.Finite ℤ L] [Module.Free ℤ L] (d : (Ω' →₀ ℤ) →ₗ[ℤ] (Ω →₀ ℤ)) (d' : (Ω →₀ ℤ) →ₗ[ℤ] L) (hd : LinearMap.range d = LinearMap.ker d')
    (φ : Ω' → k) (h : ∀ x, d x = 0 → Finsupp.linearCombination ℤ φ x = 0) : ∃ c : Ω → k, co d c = φ := by
  have : Module.Projective ℤ (LinearMap.range d') := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d'.rangeRestrict LinearMap.id d'.surjective_rangeRestrict
  let r : (Ω →₀ ℤ) →ₗ[ℤ] LinearMap.range d := (LinearMap.id - s ∘ₗ d'.rangeRestrict).codRestrict _ fun x => by
    rw [hd, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hs (d'.rangeRestrict x))).symm
  let φ' : LinearMap.range d →ₗ[ℤ] k := (LinearMap.ker d).liftQ (Finsupp.linearCombination ℤ φ) (fun x hx => h x hx) ∘ₗ d.quotKerEquivRange.symm.toLinearMap
  have h1 : ∀ x, φ' ⟨d x, x, rfl⟩ = Finsupp.linearCombination ℤ φ x := by
    intro x
    have : d.quotKerEquivRange.symm ⟨d x, x, rfl⟩ = (LinearMap.ker d).mkQ x := d.quotKerEquivRange_symm_apply_image x _
    simp only [φ', LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    exact (LinearMap.ker d).liftQ_apply _ x
  have h2 : ∀ x, r (d x) = ⟨d x, x, rfl⟩ := by
    intro x; apply Subtype.ext
    have h3 : d'.rangeRestrict (d x) = 0 := Subtype.ext (LinearMap.mem_ker.1 (hd ▸ LinearMap.mem_range_self d x))
    change d x - s (d'.rangeRestrict (d x)) = d x
    rw [h3, map_zero, sub_zero]
  refine ⟨fun v => φ' (r (Finsupp.single v 1)), lin_inj fun x => ?_⟩
  have h4 : Finsupp.linearCombination ℤ (fun v => φ' (r (Finsupp.single v 1))) = φ' ∘ₗ r := by
    refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
    simp
  rw [lin_co, h4, LinearMap.comp_apply, h2, h1]

end cochains

section free

variable {k : Type} [Field k] {Γ Ω : Type} [Group Γ] [Fintype Γ] [MulAction Γ Ω]

theorem free_part (fr : ∀ (g : Γ) (v : Ω), g • v = v → g = 1) (z : Γ → k) (z1 : z 1 = 1) (zm : ∀ g, z g ≠ 0 → ∀ x, z (g * x) = z g * z x) (H : Subgroup Γ) (hH : ∀ g, g ∈ H ↔ z g ≠ 0)
    (y : Ω → k) (hy : ∀ h ∈ H, ∀ v, y (h • v) = z h⁻¹ * y v) : ∃ x : Ω → k, ∑ g, z g • T g x = y := by
  classical
  refine ⟨fun w => if (Quotient.mk (MulAction.orbitRel H Ω) w).out = w then y w else 0, funext fun v => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, T_apply, smul_eq_mul]
  have h1 : ∃ h₀ : H, h₀ • v = (Quotient.mk (MulAction.orbitRel H Ω) v).out := Quotient.mk_out (s := MulAction.orbitRel H Ω) v
  obtain ⟨h₀, e⟩ := h1
  have cl : ∀ h : H, Quotient.mk (MulAction.orbitRel H Ω) (h • v) = Quotient.mk (MulAction.orbitRel H Ω) v := fun h => Quotient.sound (s := MulAction.orbitRel H Ω) ⟨h, rfl⟩
  rw [Finset.sum_eq_single h₀.1]
  · have e2 : (Quotient.mk (MulAction.orbitRel H Ω) (h₀.1 • v)).out = h₀.1 • v := by
      have := cl h₀; rw [← this] at e; exact e.symm
    rw [ite_eq_left e2, hy _ h₀.2, ← mul_assoc, ← zm _ ((hH _).1 h₀.2), mul_inv_cancel, z1, one_mul]
  · intro g _ hg
    by_cases hz : z g = 0
    · rw [hz, zero_mul]
    · rw [ite_eq_right, mul_zero]
      intro e3
      have h4 := cl ⟨g, (hH g).2 hz⟩
      change Quotient.mk (MulAction.orbitRel H Ω) (g • v) = _ at h4
      rw [h4, ← e] at e3
      apply hg
      have h5 := fr (h₀.1⁻¹ * g) v (by rw [mul_smul, inv_smul_eq_iff]; exact e3.symm)
      exact (inv_mul_eq_one.1 h5).symm
  · intro h; exact absurd (Finset.mem_univ _) h

end free

/-- the scalar `ζ^x` -/
def sc (x : ZMod D) : Gam D := ⟨Multiplicative.ofAdd ⟨fun _ => x, fun _ _ => by simp⟩, 1⟩

theorem sc_ent (x : ZMod D) (i : Fin 3) : ent (sc x) i = x := rfl

theorem sc_right (x : ZMod D) : (sc x).right = 1 := rfl

theorem sc_comm (x : ZMod D) (g : Gam D) : sc x * g = g * sc x := by
  refine ext' (fun i => ?_) ?_
  · rw [ent_mul, ent_mul, sc_ent, sc_ent, sc_right, inv_one, Perm.one_apply, add_comm]
  · rw [mul_right, mul_right, sc_right, one_mul, mul_one]

theorem sc_mul (x y : ZMod D) : sc x * sc y = sc (x + y) := ext' (fun _ => rfl) rfl

theorem sc_pow (x : ZMod D) (n : ℕ) : sc x ^ n = sc ((n : ZMod D) * x) := by
  refine ext' (fun i => ?_) ?_
  · rw [ent_pow_diag (sc_right x), sc_ent, sc_ent]
  · rw [← rightHom_eq_right, map_pow, rightHom_eq_right, sc_right, one_pow]; rfl

theorem sc_zero : sc (0 : ZMod D) = 1 := ext' (fun _ => rfl) rfl

/-- the diagonal element with given exponents -/
def dg (f : Fin 3 → ZMod D) (hf : ∀ i j, 4 * (f i - f j) = 0) : Gam D := ⟨Multiplicative.ofAdd ⟨f, hf⟩, 1⟩

theorem dg_ent (f : Fin 3 → ZMod D) (hf) (i : Fin 3) : ent (dg f hf) i = f i := rfl

theorem dg_right (f : Fin 3 → ZMod D) (hf) : (dg f hf).right = 1 := rfl

theorem inr_ent (s : Perm (Fin 3)) (i : Fin 3) : ent (inr s : Gam D) i = 0 := rfl

theorem cop [NeZero D] {a b : ℕ} (h : a.Coprime b) {x : ZMod D} (ha : (a : ZMod D) * x = 0) (hb : (b : ZMod D) * x = 0) : x = 0 := by
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have := congrArg (fun n : ℤ => (n : ZMod D)) e
  push_cast at this
  calc x = ((u : ZMod D) * a + v * b) * x := by rw [this, one_mul]
    _ = u * (a * x) + v * (b * x) := by ring
    _ = 0 := by rw [ha, hb]; ring

/-- the 3-cycle as an element -/
def sg : Gam D := inr cy

theorem q1 : ∀ s : Perm (Fin 3), s * cy * s⁻¹ = cy ^ 1 ∨ s * cy * s⁻¹ = cy ^ 2 := by decide

theorem q2 : ∀ s : Perm (Fin 3), ∃ i : Fin 3, s = cy ^ (i : ℕ) * 1 ∨ s = cy ^ (i : ℕ) * swap 0 1 := by decide

theorem q3 : ∀ s : Perm (Fin 3), s ^ 3 = 1 → s = 1 ∨ s = cy ∨ s = cy⁻¹ := by decide

theorem q4 : cy ^ 3 = 1 := by decide

theorem q5 : (swap 0 1 : Perm (Fin 3)) ^ 2 = 1 := by decide

section three

variable [NeZero D]

theorem fix_sg_card : Nat.card (MulAction.fixedBy C.Ω₀ (sg : Gam D)) = D := by
  have h := C.euler sg
  have h1 : fd (sg : Gam D) = 1 := cy_fd_one
  have e1 : IsEmpty (MulAction.fixedBy C.Ω₁ (sg : Gam D)) := ⟨fun v => by have := C.st1 _ _ v.2; omega⟩
  have e2 : IsEmpty (MulAction.fixedBy C.Ω₂ (sg : Gam D)) := ⟨fun v => by have := C.st2 _ _ v.2; omega⟩
  rw [h1, Nat.card_eq_zero.2 (Or.inl e1), Nat.card_eq_zero.2 (Or.inl e2)] at h
  push_cast at h; have : (Nat.card (MulAction.fixedBy C.Ω₀ (sg : Gam D)) : ℤ) = D := by linarith
  exact_mod_cast this

theorem trans_sg {v₀ : C.Ω₀} (h0 : (sg : Gam D) • v₀ = v₀) (w : C.Ω₀) (hw : (sg : Gam D) • w = w) : ∃ x : ZMod D, (sc x : Gam D) • v₀ = w := by
  let f : ZMod D → MulAction.fixedBy C.Ω₀ (sg : Gam D) := fun x => ⟨sc x • v₀, by
    rw [MulAction.mem_fixedBy, ← mul_smul, ← sc_comm, mul_smul, h0]⟩
  have hf : Function.Injective f := by
    intro x y e
    have e1 : (sc x : Gam D) • v₀ = sc y • v₀ := congrArg Subtype.val e
    have e2 : (sc (x - y) : Gam D) • v₀ = v₀ := by
      have : (sc (x - y) : Gam D) = sc (-y) * sc x := by rw [sc_mul]; congr 1; ring
      rw [this, mul_smul, e1, ← mul_smul, sc_mul, neg_add_cancel, sc_zero, one_smul]
    obtain ⟨i, hi⟩ := diag_fix (C.st0 _ _ e2) (sc_right _)
    exact sub_eq_zero.1 hi
  have hb := (Nat.bijective_iff_injective_and_card f).2 ⟨hf, by rw [fix_sg_card C, Nat.card_zmod]⟩
  obtain ⟨x, hx⟩ := hb.2 ⟨w, hw⟩
  exact ⟨x, congrArg Subtype.val hx⟩

theorem sum_zero {g : Gam D} (h : 1 ≤ fd g) (hr : g.right = cy ∨ g.right = cy⁻¹) : ent g 0 + ent g 1 + ent g 2 = 0 := by
  obtain ⟨x, h0, hx⟩ := fd_pos h
  have e0 := hx 0; have e1 := hx 1; have e2 := hx 2
  have c0 : cy⁻¹ 0 = 2 := by decide
  have c1 : cy⁻¹ 1 = 0 := by decide
  have c2 : cy⁻¹ 2 = 1 := by decide
  have d0 : cy 0 = 1 := by decide
  have d1 : cy 1 = 2 := by decide
  have d2 : cy 2 = 0 := by decide
  apply zz_one.1; rw [zz_add, zz_add]
  rcases hr with hr | hr <;> rw [hr] at e0 e1 e2 <;> simp only [inv_inv, c0, c1, c2, d0, d1, d2] at e0 e1 e2
  · have h2 : x 0 ≠ 0 := by
      intro hc; apply h0
      rw [hc, mul_zero] at e1
      rw [← e1, mul_zero] at e2
      ext i; fin_cases i
      · exact hc
      · exact e1.symm
      · exact e2.symm
    refine mul_right_cancel₀ h2 ?_
    rw [one_mul]
    calc _ = zz D (ent g 0) * (zz D (ent g 2) * (zz D (ent g 1) * x 0)) := by ring
      _ = x 0 := by rw [e1, e2, e0]
  · have h2 : x 0 ≠ 0 := by
      intro hc; apply h0
      rw [hc, mul_zero] at e2
      rw [← e2, mul_zero] at e1
      ext i; fin_cases i
      · exact hc
      · exact e1.symm
      · exact e2.symm
    refine mul_right_cancel₀ h2 ?_
    rw [one_mul]
    calc _ = zz D (ent g 0) * (zz D (ent g 1) * (zz D (ent g 2) * x 0)) := by ring
      _ = x 0 := by rw [e2, e1, e0]

/-- an element of order 3 with a fixed vector is conjugate to the 3-cycle under the diagonal group -/
theorem conj3 (h3 : ¬ 3 ∣ D) {g : Gam D} (h : 1 ≤ fd g) (hr : g.right = cy ∨ g.right = cy⁻¹) : ∃ b : Gam D, b.right = 1 ∧ g * b = b * inr g.right := by
  have hs := sum_zero h hr
  have h4 : ∀ j, 4 * ent g j = 0 := by
    intro j
    refine cop (a := 3) (b := D) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3) ?_ (by rw [ZMod.natCast_self, zero_mul])
    have r0 := ent_rat g j 0; have r1 := ent_rat g j 1; have r2 := ent_rat g j 2
    push_cast
    calc (3 : ZMod D) * (4 * ent g j) = 4 * (ent g j - ent g 0) + 4 * (ent g j - ent g 1) + 4 * (ent g j - ent g 2) + 4 * (ent g 0 + ent g 1 + ent g 2) := by ring
      _ = 0 := by rw [r0, r1, r2, hs]; ring
  have mk : ∀ u v : ZMod D, 4 * u = 0 → 4 * v = 0 → ∀ i j, 4 * ((![0, u, v] : Fin 3 → ZMod D) i - (![0, u, v] : Fin 3 → ZMod D) j) = 0 := by
    intro u v hu hv i j; rw [mul_sub]; fin_cases i <;> fin_cases j <;> simp [hu, hv]
  have c0 : cy⁻¹ 0 = 2 := by decide
  have c1 : cy⁻¹ 1 = 0 := by decide
  have c2 : cy⁻¹ 2 = 1 := by decide
  have d0 : cy 0 = 1 := by decide
  have d1 : cy 1 = 2 := by decide
  have d2 : cy 2 = 0 := by decide
  rcases hr with hr | hr
  · refine ⟨dg _ (mk (ent g 1) (ent g 1 + ent g 2) (h4 1) (by rw [mul_add, h4, h4, add_zero])), rfl, ext' (fun i => ?_) (by simp [mul_right, dg_right])⟩
    rw [ent_mul, ent_mul, inr_ent, hr, dg_ent, dg_ent, add_zero]
    fin_cases i
    · change ent g 0 + ![0, ent g 1, ent g 1 + ent g 2] (cy⁻¹ 0) = 0; rw [c0]; change ent g 0 + (ent g 1 + ent g 2) = 0; rw [← hs]; ring
    · change ent g 1 + ![0, ent g 1, ent g 1 + ent g 2] (cy⁻¹ 1) = ent g 1; rw [c1]; exact add_zero _
    · change ent g 2 + ![0, ent g 1, ent g 1 + ent g 2] (cy⁻¹ 2) = ent g 1 + ent g 2; rw [c2]; exact add_comm _ _
  · refine ⟨dg _ (mk (ent g 1 + ent g 2) (ent g 2) (by rw [mul_add, h4, h4, add_zero]) (h4 2)), rfl, ext' (fun i => ?_) (by simp [mul_right, dg_right])⟩
    rw [ent_mul, ent_mul, inr_ent, hr, inv_inv, dg_ent, dg_ent, add_zero]
    fin_cases i
    · change ent g 0 + ![0, ent g 1 + ent g 2, ent g 2] (cy 0) = 0; rw [d0]; change ent g 0 + (ent g 1 + ent g 2) = 0; rw [← hs]; ring
    · change ent g 1 + ![0, ent g 1 + ent g 2, ent g 2] (cy 1) = ent g 1 + ent g 2; rw [d1]; rfl
    · change ent g 2 + ![0, ent g 1 + ent g 2, ent g 2] (cy 2) = ent g 2; rw [d2]; exact add_zero _

omit [NeZero D] in
theorem sg_cube : (sg : Gam D) ^ 3 = 1 := by rw [sg, ← map_pow, q4, map_one]

/-- each vertex is in the diagonal orbit of `v₀`, or no power of the 3-cycle keeps its diagonal orbit -/
theorem vertices (h3 : ¬ 3 ∣ D) {v₀ : C.Ω₀} (h0 : (sg : Gam D) • v₀ = v₀) (v : C.Ω₀) :
    (∃ a ∈ (rightHom : Gam D →* Perm (Fin 3)).ker, a • v₀ = v) ∨ ∀ i : ℕ, ∀ a ∈ (rightHom : Gam D →* Perm (Fin 3)).ker, (sg : Gam D) ^ i • v = a • v → 3 ^ 1 ∣ i := by
  by_cases hc : ∀ i : ℕ, ∀ a ∈ (rightHom : Gam D →* Perm (Fin 3)).ker, (sg : Gam D) ^ i • v = a • v → 3 ^ 1 ∣ i
  · exact Or.inr hc
  · left
    push Not at hc
    obtain ⟨i, a, ha, e, hi⟩ := hc
    rw [pow_one] at hi
    rw [MonoidHom.mem_ker, rightHom_eq_right] at ha
    let g : Gam D := a⁻¹ * sg ^ i
    have hg : g • v = v := by rw [mul_smul, e, inv_smul_smul]
    have hgr : g.right = cy ^ i := by
      simp only [g]; rw [← rightHom_eq_right, map_mul, map_inv, rightHom_eq_right, ha, inv_one, one_mul, ← rightHom_eq_right, map_pow]; rfl
    have hgr2 : g.right = cy ∨ g.right = cy⁻¹ := by
      rw [hgr, ← Nat.div_add_mod i 3, pow_add, pow_mul, q4, one_pow, one_mul]
      have : i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases this with h | h <;> rw [h]
      · left; exact pow_one _
      · right; decide
    obtain ⟨b, hb, eb⟩ := conj3 h3 (C.st0 _ _ hg) hgr2
    have hw : (inr g.right : Gam D) • b⁻¹ • v = b⁻¹ • v := by
      have : (inr g.right : Gam D) = b⁻¹ * g * b := by rw [mul_assoc, eb, inv_mul_cancel_left]
      rw [this, mul_smul, mul_smul, smul_inv_smul, hg]
    have hw2 : (sg : Gam D) • b⁻¹ • v = b⁻¹ • v := by
      rcases hgr2 with h | h <;> rw [h] at hw
      · exact hw
      · rw [map_inv, inv_smul_eq_iff] at hw; exact hw.symm
    obtain ⟨x, hx⟩ := trans_sg C h0 _ hw2
    refine ⟨b * sc x, ?_, by rw [mul_smul, hx, smul_inv_smul]⟩
    rw [MonoidHom.mem_ker, map_mul, rightHom_eq_right, hb, sc_right, one_mul]

end three

section main

variable [NeZero D] {k : Type} [Field k]

theorem exact0 (c : C.Ω₀ → k) (h : co C.d1 c = 0) : ∃ a : k, c = fun _ => a := by
  have hne : Nonempty C.Ω₀ := by
    have h1 := fix_sg_card C
    by_contra hc
    rw [not_nonempty_iff] at hc
    rw [Nat.card_of_isEmpty] at h1; exact NeZero.ne D h1.symm
  obtain ⟨v₀⟩ := hne
  refine ⟨c v₀, funext fun v => ?_⟩
  have h1 : Finsupp.single v 1 - Finsupp.single v₀ 1 ∈ LinearMap.range C.d1 := by
    rw [C.ex0, LinearMap.mem_ker]; simp [aug]
  obtain ⟨x, hx⟩ := h1
  have h2 := lin_co C.d1 c x
  rw [hx, h] at h2
  have h3 : Finsupp.linearCombination ℤ (0 : C.Ω₁ → k) x = 0 := by simp [Finsupp.linearCombination_apply]
  rw [h3, map_sub] at h2
  simpa [sub_eq_zero, eq_comm] using h2

/-- THE REDUCTION for the complex: a nonzero element of `k[Gam D]` that moves all 2-cochains into the coboundaries gives a linear character of a subgroup -/
theorem char_of [IsAlgClosed k] (z : Gam D → k) (hne : ¬ z = 0)
    (hz : ∀ x : C.Ω₂ → k, ∑ g, z g • T g x ∈ LinearMap.range (co (k := k) C.d2)) :
    ∃ H : Subgroup (Gam D), (rightHom : Gam D →* Perm (Fin 3)).ker ≤ H ∧ ∃ θ : H →* k, EqF (Ω := C.Ω₂) Set.univ θ ≤ LinearMap.range (co (k := k) C.d2) := by
  classical
  have hd1 : ∀ (g : Gam D) (f : C.Ω₁ → k), co C.d2 (T g f) = T g (co C.d2 f) := fun g f => co_T C.d2 C.eq2 g f
  let J : Submodule k (Gam D → k) :=
    { carrier := {z | ∀ x : C.Ω₂ → k, ∑ g, z g • T g x ∈ LinearMap.range (co (k := k) C.d2)}
      add_mem' := fun {a b} ha hb x => by
        have : ∑ g, (a + b) g • T g x = ∑ g, a g • T g x + ∑ g, b g • T g x := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun g _ => add_smul _ _ _
        rw [this]; exact Submodule.add_mem _ (ha x) (hb x)
      zero_mem' := fun x => by simp
      smul_mem' := fun c a ha x => by
        have : ∑ g, (c • a) g • T g x = c • ∑ g, a g • T g x := by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun g _ => by rw [Pi.smul_apply, smul_assoc]
        rw [this]; exact Submodule.smul_mem _ _ (ha x) }
  have hJ : J ≠ ⊥ := fun e => hne (by have : z ∈ J := hz; rw [e] at this; exact (Submodule.mem_bot k).1 this)
  obtain ⟨z, hzJ, z1, zm, zA⟩ := L101E8RED.red_main J (by
    intro z hz h x
    have : ∑ g, z (h * g) • T g x = ∑ g, z g • T g (T h⁻¹ x) := by
      refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
      rw [Equiv.coe_mulLeft, ← T_mul, inv_mul_cancel_left]
    simp only [this]; exact hz _) (by
    intro z hz h x
    have : ∑ g, z (g * h) • T g x = T h⁻¹ (∑ g, z g • T g x) := by
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
      rw [Equiv.coe_mulRight, map_smul, ← T_mul, mul_inv_cancel_right]
    simp only [this]
    obtain ⟨y, hy⟩ := hz x
    exact ⟨T h⁻¹ y, by rw [hd1, hy]⟩) hJ
  have inv_ne : ∀ g, z g ≠ 0 → z g * z g⁻¹ = 1 := fun g hg => by rw [← zm g hg, mul_inv_cancel, z1]
  let H : Subgroup (Gam D) :=
    { carrier := {g | z g ≠ 0}
      mul_mem' := fun {a b} ha hb => by change z (a * b) ≠ 0; rw [zm a ha]; exact mul_ne_zero ha hb
      one_mem' := by change z 1 ≠ 0; rw [z1]; exact one_ne_zero
      inv_mem' := fun {a} ha => right_ne_zero_of_mul_eq_one (inv_ne a ha) }
  have hHm : ∀ g, g ∈ H ↔ z g ≠ 0 := fun g => Iff.rfl
  let θ : H →* k :=
    { toFun := fun h => z h.1⁻¹
      map_one' := by simp [z1]
      map_mul' := fun a b => by
        have : (a * b : H).1⁻¹ = b.1⁻¹ * a.1⁻¹ := by simp
        rw [this, zm _ (H.inv_mem b.2), mul_comm] }
  have hfr : ∀ (g : Gam D) (v : C.Ω₂), g • v = v → g = 1 := fun g v h => fd_three (C.st2 g v h)
  have hrange : EqF (Ω := C.Ω₂) Set.univ θ ≤ LinearMap.range (co (k := k) C.d2) := by
    intro y hy
    obtain ⟨x, hx⟩ := free_part hfr z z1 zm H hHm y (fun h hh v => congrFun (hy ⟨h, hh⟩ trivial) v)
    rw [← hx]; exact hzJ x
  refine ⟨H, ?_, θ, hrange⟩
  intro g hg
  have h1 : g = inl g.left := SemidirectProduct.ext rfl hg
  rw [h1]; exact zA _

/-- THE COUNT for the complex: no nonzero element of `k[Gam D]` moves all 2-cochains into the coboundaries -/
theorem J_bot [IsAlgClosed k] (h4 : 4 ∣ D) (h3 : ¬ 3 ∣ D) (hD : 92 ≤ D) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) [CharP k p] (z : Gam D → k)
    (hz : ∀ x : C.Ω₂ → k, ∑ g, z g • T g x ∈ LinearMap.range (co (k := k) C.d2)) : z = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hd1 : ∀ (g : Gam D) (f : C.Ω₁ → k), co C.d2 (T g f) = T g (co C.d2 f) := fun g f => co_T C.d2 C.eq2 g f
  have hd0 : ∀ (g : Gam D) (f : C.Ω₀ → k), co C.d1 (T g f) = T g (co C.d1 f) := fun g f => co_T C.d1 C.eq1 g f
  by_contra hne
  obtain ⟨H, hker, θ, hrange⟩ := char_of C z hne hz
  have E1 : ∀ y : C.Ω₁ → k, co C.d2 y = 0 → ∃ c, co C.d1 c = y := by
    intro y hy
    refine extend C.d1 (aug C.Ω₀) C.ex0 y fun x hx => ?_
    obtain ⟨w, rfl⟩ : x ∈ LinearMap.range C.d2 := by rw [C.ex1]; exact hx
    rw [← lin_co, hy]; simp
  have E10 : ∀ c : C.Ω₀ → k, co C.d2 (co C.d1 c) = 0 := by
    intro c; refine lin_inj fun x => ?_
    rw [lin_co, lin_co]
    have : C.d1 (C.d2 x) = 0 := by have := LinearMap.mem_range_self C.d2 x; rw [C.ex1] at this; exact this
    rw [this, map_zero]; simp
  have E0 := exact0 (k := k) C
  have split : ∀ h : Gam D, ∃ a ∈ (rightHom : Gam D →* Perm (Fin 3)).ker, h = a * inr h.right := fun h => ⟨inl h.left, by rw [MonoidHom.mem_ker, rightHom_inl], (inl_left_mul_inr_right h).symm⟩
  have hv : Nonempty (MulAction.fixedBy C.Ω₀ (sg : Gam D)) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have := fix_sg_card C; rw [Nat.card_of_isEmpty] at this; exact NeZero.ne D this.symm
  obtain ⟨⟨v₀, hv₀⟩⟩ := hv
  have ent_pow : ∀ (a : Gam D), a.right = 1 → a ^ p = 1 → ∀ i, (p : ZMod D) * ent a i = 0 := fun a ha h i => by
    rw [← ent_pow_diag ha, h, ent_one]
  have hfin : Module.finrank k (EqF (Ω := C.Ω₂) Set.univ θ) + Module.finrank k (EqF (Ω := C.Ω₀) Set.univ θ) ≤ Module.finrank k (EqF (Ω := C.Ω₁) Set.univ θ) + 3 := by
    by_cases hp3 : p = 3
    · subst hp3
      have hA : ∀ g ∈ (rightHom : Gam D →* Perm (Fin 3)).ker, g ^ 3 = 1 → g = 1 := by
        intro g hg h
        refine ext' (fun i => ?_) hg
        exact cop (a := 3) (b := D) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3) (ent_pow g hg h i) (by rw [ZMod.natCast_self, zero_mul])
      by_cases hcy : (sg : Gam D) ∈ H
      · refine gen 3 (co C.d1) (co C.d2) hd0 hd1 E0 E1 E10 H θ hrange _ ((Subgroup.zpowers (swap 0 1)).map inr) hker hA ?_ sg hcy 1 (by rw [pow_one]; exact sg_cube) ?_ ?_ ?_ ?_ v₀ (vertices C h3 hv₀)
        · rintro _ ⟨s, hs, rfl⟩ _ h
          rw [← map_pow, ← map_one (inr : Perm (Fin 3) →* Gam D)] at h
          have h1 := inr_injective h
          obtain ⟨n, rfl⟩ := hs
          have h2 : (swap 0 1 ^ n : Perm (Fin 3)) ^ 2 = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, q5, one_zpow]
          have h5 : (swap 0 1 ^ n : Perm (Fin 3)) = 1 := by rw [pow_succ, h2, one_mul] at h1; exact h1
          simp only [h5, map_one]
        · intro a ha; exact (MonoidHom.normal_ker _).conj_mem a ha _
        · intro r _ _ a ha; exact (MonoidHom.normal_ker _).conj_mem a ha _
        · rintro _ ⟨s, -, rfl⟩ _
          rcases q1 s with h | h
          · exact ⟨1, by rw [sg, ← map_inv, ← map_mul, ← map_mul, h, map_pow]⟩
          · exact ⟨2, by rw [sg, ← map_inv, ← map_mul, ← map_mul, h, map_pow]⟩
        · intro h _
          obtain ⟨a, ha, e⟩ := split h
          obtain ⟨i, hi | hi⟩ := q2 h.right
          · refine ⟨a, ha, i, 1, Subgroup.one_mem _, ?_⟩
            rw [mul_one, sg, ← map_pow, ← mul_one (cy ^ (i : ℕ)), ← hi]; exact e
          · refine ⟨a, ha, i, inr (swap 0 1), ⟨_, Subgroup.mem_zpowers _, rfl⟩, ?_⟩
            rw [sg, ← map_pow, mul_assoc, ← map_mul, ← hi]; exact e
      · refine gen 3 (co C.d1) (co C.d2) hd0 hd1 E0 E1 E10 H θ hrange _ (inr : Perm (Fin 3) →* Gam D).range hker hA ?_ 1 H.one_mem 0 (by simp) ?_ ?_ ?_ ?_ v₀ (fun v => Or.inr fun i _ _ _ => by rw [pow_zero]; exact one_dvd _)
        · rintro _ ⟨s, rfl⟩ hs h
          rw [← map_pow, ← map_one (inr : Perm (Fin 3) →* Gam D)] at h
          rcases q3 s (inr_injective h) with rfl | rfl | rfl
          · exact map_one _
          · exact absurd hs hcy
          · exact absurd (by rw [map_inv] at hs; exact (Subgroup.inv_mem_iff H).1 hs) hcy
        · intro a ha; simpa using ha
        · intro r _ _ a ha; exact (MonoidHom.normal_ker _).conj_mem a ha _
        · intro r _ _; exact ⟨0, by simp⟩
        · intro h _
          obtain ⟨a, ha, e⟩ := split h
          exact ⟨a, ha, 0, inr h.right, ⟨_, rfl⟩, by rw [pow_zero, mul_one]; exact e⟩
    · have hp5 : p.Coprime 6 := by
        have h2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).2 hp2
        have h3 : p.Coprime 3 := (Nat.coprime_primes hp Nat.prime_three).2 hp3
        exact Nat.Coprime.mul_right h2 h3
      obtain ⟨m, D', hpD, hDD⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne D) p hp.one_lt.ne'
      have hcop : p.Coprime D' := (Nat.Prime.coprime_iff_not_dvd hp).2 hpD
      have h4p : (4 : ℕ).Coprime p := by
        have : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).2 hp2
        exact (Nat.Coprime.pow_left 2 this.symm : (2 ^ 2).Coprime p)
      have h4D : 4 ∣ D' := (h4p.pow_right m).dvd_of_dvd_mul_left (hDD ▸ h4)
      have hzero : ((p ^ m : ℕ) : ZMod D) * (D' : ZMod D) = 0 := by rw [← Nat.cast_mul, ← hDD, ZMod.natCast_self]
      let A : Subgroup (Gam D) :=
        { carrier := {g | g.right = 1 ∧ ∀ i, (D' : ZMod D) * ent g i = 0}
          mul_mem' := fun {a b} ha hb => ⟨by rw [mul_right, ha.1, hb.1, one_mul], fun i => by rw [ent_mul, mul_add, ha.2, hb.2, add_zero]⟩
          one_mem' := ⟨rfl, fun i => by rw [ent_one, mul_zero]⟩
          inv_mem' := fun {a} ha => by
            have h1 : (a⁻¹).right = 1 := by rw [← rightHom_eq_right, map_inv, rightHom_eq_right, ha.1, inv_one]
            refine ⟨h1, fun i => ?_⟩
            have h2 := ent_mul a⁻¹ a i
            rw [inv_mul_cancel, ent_one, h1, inv_one, Perm.one_apply] at h2
            have h5 : ent a⁻¹ i = - ent a i := eq_neg_of_add_eq_zero_left h2.symm
            rw [h5, mul_neg, ha.2, neg_zero] }
      have hAk : ∀ a ∈ A, a.right = 1 := fun a ha => ha.1
      refine gen p (co C.d1) (co C.d2) hd0 hd1 E0 E1 E10 H θ hrange A (inr : Perm (Fin 3) →* Gam D).range (fun a ha => hker (hAk a ha)) ?_ ?_ (sc (D' : ZMod D)) (hker (sc_right (D' : ZMod D))) m
        (by rw [sc_pow, hzero, sc_zero]) ?_ ?_ ?_ ?_ v₀ (fun v => Or.inr ?_)
      · intro g hg h
        exact ext' (fun i => cop hcop (ent_pow g hg.1 h i) (hg.2 i)) hg.1
      · rintro _ ⟨s, rfl⟩ _ h
        rw [← map_pow, ← map_one (inr : Perm (Fin 3) →* Gam D)] at h
        have h1 := inr_injective h
        have h2 : s ^ Nat.gcd p 6 = 1 := pow_gcd_eq_one.2 ⟨h1, perm_six s⟩
        rw [hp5, pow_one] at h2; rw [h2, map_one]
      · intro a ha; rw [sc_comm, mul_inv_cancel_right]; exact ha
      · rintro _ ⟨s, rfl⟩ _ a ha
        refine ⟨by rw [mul_right, mul_right, ha.1, mul_one, ← mul_right, mul_inv_cancel]; rfl, fun i => ?_⟩
        rw [← map_inv, ent_mul, ent_mul, inr_ent, inr_ent, zero_add, add_zero]; exact ha.2 _
      · intro r _ _; exact ⟨1, by rw [← sc_comm, mul_inv_cancel_right, pow_one]⟩
      · intro h _
        obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 (hcop.pow_left m)
        have e' := congrArg (fun n : ℤ => (n : ZMod D)) e
        push_cast at e'
        obtain ⟨a, ha, ea⟩ := split h
        have ha : a.right = 1 := ha
        let i : ℕ := (ent a 0 * w).val
        have hi : (i : ZMod D) = ent a 0 * w := ZMod.natCast_zmod_val _
        refine ⟨a * sc (-((i : ZMod D) * (D' : ZMod D))), ⟨by rw [mul_right, ha, sc_right, one_mul], fun j => ?_⟩, i, inr h.right, ⟨_, rfl⟩, ?_⟩
        · rw [ent_mul, sc_ent, hi]
          obtain ⟨q, hq⟩ := h4D
          have h5 : (D' : ZMod D) * (ent a j - ent a 0) = 0 := by
            rw [hq]; push_cast
            calc (4 : ZMod D) * q * (ent a j - ent a 0) = q * (4 * (ent a j - ent a 0)) := by ring
              _ = 0 := by rw [ent_rat, mul_zero]
          push_cast at hzero
          calc (D' : ZMod D) * (ent a j + -(ent a 0 * w * D')) = D' * (ent a j - ent a 0) + D' * ent a 0 * (1 - w * D') := by ring
            _ = D' * (ent a j - ent a 0) + D' * ent a 0 * (u * (p : ZMod D) ^ m) := by rw [← e']; ring
            _ = D' * (ent a j - ent a 0) + ent a 0 * u * ((p : ZMod D) ^ m * D') := by ring
            _ = 0 := by rw [h5, hzero]; ring
        · rw [sc_pow, mul_assoc a, sc_mul, neg_add_cancel, sc_zero, mul_one]; exact ea
      · intro i a ha e
        have hg : (a⁻¹ * sc (D' : ZMod D) ^ i) • v = v := by rw [mul_smul, e, inv_smul_smul]
        have ha' := A.inv_mem ha
        have h5 := diag_fix4 (C.st0 _ _ hg) (by rw [sc_pow, mul_right, ha'.1, sc_right, one_mul]) 0
        rw [sc_pow, ent_mul, sc_ent] at h5
        have h6 : ((4 * i * D' * D' : ℕ) : ZMod D) = 0 := by
          push_cast
          calc (4 : ZMod D) * i * D' * D' = D' * (4 * (ent a⁻¹ 0 + i * D')) - 4 * (D' * ent a⁻¹ 0) := by ring
            _ = 0 := by rw [h5, ha'.2]; ring
        rw [ZMod.natCast_eq_zero_iff] at h6
        have h7 : p ^ m ∣ 4 * i * D' * D' := (Dvd.intro _ hDD.symm).trans h6
        have h8 := (hcop.pow_left m).dvd_of_dvd_mul_right h7
        have h9 := (hcop.pow_left m).dvd_of_dvd_mul_right h8
        exact ((h4p.symm).pow_left m).dvd_of_dvd_mul_left h9
  have := Fintype.ofFinite H
  have h5 := final_bound (G := H) 3 θ (Ω₀ := C.Ω₀) (Ω₁ := C.Ω₁) (Ω₂ := C.Ω₂) (fun h => eu D h.1) (fun h => (C.euler h.1).symm) hfin
  have h6 := num hD H
  have h7 : (0 : ℤ) ≤ Fintype.card H := by positivity
  push_cast at h5
  exact absurd h5 (not_le.2 (lt_of_le_of_lt (by linarith) h6))

end main

/-- `K` is faithful modulo `p` when no nonzero element moves all 2-cochains into the coboundaries -/
theorem faithful_of [NeZero D] (p : ℕ) [Fact p.Prime]
    (hJ : ∀ z : Gam D → AlgebraicClosure (ZMod p), (∀ x : C.Ω₂ → AlgebraicClosure (ZMod p), ∑ g, z g • T g x ∈ LinearMap.range (co (k := AlgebraicClosure (ZMod p)) C.d2)) → z = 0) (a : MonoidAlgebra (ZMod p) (Gam D))
    (ha : (red p C.K).asAlgebraHom a = 0) : a = 0 := by
  classical
  let k := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* k := algebraMap (ZMod p) k
  have hch : CharP k p := charP_of_injective_algebraMap ι.injective p
  have h1 := hJ (fun g => ι (a.coeff g)) (by
    intro x
    obtain ⟨c, hc⟩ := extend C.d2 C.d1 C.ex1 (∑ g, ι (a.coeff g) • T g x) (by
      intro κ hκ
      let κ' : LinearMap.ker C.d2 := ⟨κ, hκ⟩
      let Φ : TensorProduct ℤ (ZMod p) (LinearMap.ker C.d2) →ₗ[ℤ] k := TensorProduct.lift
        ((LinearMap.mul ℤ k).compl₁₂ ι.toAddMonoidHom.toIntLinearMap (Finsupp.linearCombination ℤ x ∘ₗ (LinearMap.ker C.d2).subtype))
      have hΦ : ∀ (c : ZMod p) y, Φ (c ⊗ₜ y) = ι c * Finsupp.linearCombination ℤ x y.1 := fun c y => rfl
      have h2 : (red p C.K).asAlgebraHom a (1 ⊗ₜ κ') = ∑ g, a.coeff g ⊗ₜ[ℤ] C.K g κ' := by
        have e3 : a = ∑ g, a.coeff g • MonoidAlgebra.single g (1 : ZMod p) := by
          ext h; simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]
        conv_lhs => rw [e3, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_smul, LinearMap.smul_apply, Representation.asAlgebraHom_single_one]
        change a.coeff g • ((C.K g).baseChange (ZMod p)) (1 ⊗ₜ κ') = _
        rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have h5 := congrArg Φ h2
      rw [ha, LinearMap.zero_apply, map_zero, map_sum] at h5
      simp only [hΦ, C.K_apply] at h5
      have h6 : Finsupp.linearCombination ℤ (∑ g, ι (a.coeff g) • T g x) κ = ∑ g, ι (a.coeff g) * Finsupp.linearCombination ℤ x (Finsupp.mapDomain (g • ·) κ) := by
        simp only [← lin_T]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, Finset.mul_sum, smul_eq_mul, mul_smul_comm]
        exact Finset.sum_comm
      rw [h6]; exact h5.symm)
    exact ⟨c, hc⟩)
  ext g
  exact ι.injective ((congrFun h1 g).trans (map_zero ι).symm)

/-- `K` is faithful modulo each odd prime -/
theorem faithful [NeZero D] (h4 : 4 ∣ D) (h3 : ¬ 3 ∣ D) (hD : 92 ≤ D) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : MonoidAlgebra (ZMod p) (Gam D))
    (ha : (red p C.K).asAlgebraHom a = 0) : a = 0 := by
  have hch : CharP (AlgebraicClosure (ZMod p)) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
  exact faithful_of C p (J_bot C h4 h3 hD p hp2) a ha

instance : Module.Free ℤ (LinearMap.ker C.d2) := inferInstance

theorem trace_E3 [NeZero D] (h4 : 4 ∣ D) (h3 : ¬ 3 ∣ D) (hD : 92 ≤ D) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : traceIdeal (MonoidAlgebra ℤ_[p] (Gam D)) (loc p C.K).asModule = ⊤ :=
  trace_padic p C.K (faithful C h4 h3 hD p hp2)

/-- THE THEOREM AT E3: for `D = 30 m + 2`, `m >= 3` odd, and each odd prime `p`, each projective indecomposable `ℤ_p[Γ]`-lattice is a direct summand of `K ⊗ ℤ_p` -/
theorem pims_E3 (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) (C : Cx (30 * m + 2)) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : Pims p C.K := by
  have : NeZero (30 * m + 2) := ⟨by omega⟩
  obtain ⟨j, rfl⟩ := ho
  exact pims_of_trace p C.K (trace_E3 C (by omega) (by omega) (by omega) p hp2)

end L101E8E3

end

section

namespace L101E8CORE

variable {k : Type} [Field k] {G : Type} [Group G]

theorem codim {E V X : Type} [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X] [FiniteDimensional k E] [FiniteDimensional k V] [FiniteDimensional k X]
    (π : E →ₗ[k] V) (Φ : E →ₗ[k] X) (W V' : Submodule k V) (hW : W ≤ LinearMap.range π) (h : ∀ w, Φ w = 0 → π w ∈ V') : Module.finrank k W ≤ Module.finrank k V' + Module.finrank k X := by
  let π' := π ∘ₗ (LinearMap.ker Φ).subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 := LinearMap.finrank_range_add_finrank_ker π
  have h3 := LinearMap.finrank_range_add_finrank_ker π'
  have h4 : Module.finrank k (LinearMap.range π') ≤ Module.finrank k V' := Submodule.finrank_mono (by rintro _ ⟨w, rfl⟩; exact h w.1 w.2)
  have h5 : Module.finrank k (LinearMap.ker π') ≤ Module.finrank k (LinearMap.ker π) := by
    let g : LinearMap.ker π' →ₗ[k] LinearMap.ker π := LinearMap.codRestrict _ ((LinearMap.ker Φ).subtype ∘ₗ (LinearMap.ker π').subtype) fun w => w.2
    exact LinearMap.finrank_le_finrank_of_injective (f := g) fun a b h => by
      have h' : (g a).1 = (g b).1 := by rw [h]
      exact Subtype.ext (Subtype.ext h')
  have h6 := Submodule.finrank_mono hW
  have h7 := Submodule.finrank_le (LinearMap.range Φ)
  omega

variable (θ : G →* k) {Ω₀ Ω₁ Ω₂ : Type} [MulAction G Ω₀] [MulAction G Ω₁] [MulAction G Ω₂] [Fintype Ω₀] [Fintype Ω₁] [Fintype Ω₂]

/-- the coboundaries of `S`-equivariant 1-cochains that are equivariant for the whole group -/
def VL (d₁ : (Ω₁ → k) →ₗ[k] (Ω₂ → k)) (S : Set G) : Submodule k (Ω₂ → k) := (EqF (Ω := Ω₁) S θ).map d₁ ⊓ EqF Set.univ θ

section

variable (d₀ : (Ω₀ → k) →ₗ[k] (Ω₁ → k)) (d₁ : (Ω₁ → k) →ₗ[k] (Ω₂ → k))
    (hd₀ : ∀ (g : G) f, d₀ (T g f) = T g (d₀ f)) (hd₁ : ∀ (g : G) f, d₁ (T g f) = T g (d₁ f))
    (E0 : ∀ c, d₀ c = 0 → ∃ a : k, c = fun _ => a) (E1 : ∀ y, d₁ y = 0 → ∃ c, d₀ c = y) (E10 : ∀ c, d₁ (d₀ c) = 0)

include hd₀ hd₁ E0 E1 E10

/-- ONE CYCLIC STEP: from `L` to `L' = L⟨σ⟩` the dimension falls by at most `r + 1 + n` -/
theorem step (L : Subgroup G) (σ : G) (q : ℕ) (hq : 0 < q) (hσ : σ ^ q = 1) (hθ : θ σ = 1) (nσ : ∀ a ∈ L, σ * a * σ⁻¹ ∈ L)
    (r : ℕ) (gen : Fin r → G) (genL : ∀ j, gen j ∈ L) (hgen : L ≤ Subgroup.closure (Set.range gen)) (n : ℕ) (P : Fin n → Ω₀) (v₀ : Ω₀)
    (hV : ∀ v : Ω₀, (∀ i : ℕ, ∀ a ∈ L, σ ^ i • v = a • v → q ∣ i) ∨ ∃ l ∈ L, ∃ j, ∃ a ∈ L, θ a = 1 ∧ (l • v = P j ∨ (σ • l • v = a • l • v ∧ σ • P j = a • P j ∧
      ∀ c : Ω₀ → k, (∀ e : Ω₁, σ • e = a • e → d₀ c e = 0) → ∀ v v' : Ω₀, σ • v = a • v → σ • v' = a • v' → c v = c v')))
    (L' : Subgroup G) (hL' : L' ≤ Subgroup.closure ((L : Set G) ∪ {σ})) :
    Module.finrank k (VL θ d₁ (L : Set G)) ≤ Module.finrank k (VL θ d₁ (L' : Set G)) + (r + (1 + n)) := by
  classical
  have dEq : ∀ {S : Set G} {f : Ω₀ → k}, f ∈ EqF S θ → d₀ f ∈ EqF S θ := fun hf g hg => by rw [← hd₀, hf g hg, map_smul]
  have TA : ∀ {Ω : Type} [MulAction G Ω] {f : Ω → k}, f ∈ EqF (L : Set G) θ → T σ f ∈ EqF (L : Set G) θ := by
    intro Ω _ f hf a ha
    have h1 : σ * a = (σ * a * σ⁻¹) * σ := by group
    rw [← T_mul, h1, T_mul, hf _ (nσ a ha), map_smul]
    congr 1
    rw [map_mul, map_mul, hθ, one_mul]
    have := th_inv θ σ
    rw [hθ, one_mul] at this; rw [this, mul_one]
  have TAi : ∀ {f : Ω₀ → k}, f ∈ EqF (L : Set G) θ → ∀ i : ℕ, T (σ ^ i) f ∈ EqF (L : Set G) θ := by
    intro f hf i
    induction i with
    | zero => rw [pow_zero, T_one]; exact hf
    | succ i ih => rw [pow_succ, T_mul]; exact TA ih
  let Z : Set Ω₀ := {v | ¬ ∀ i : ℕ, ∀ a ∈ L, σ ^ i • v = a • v → q ∣ i}
  obtain ⟨u, huA, hu⟩ := uex (k := k) (Ω := Ω₀) L σ q hq hσ nσ Z (fun v hv i a ha e => (not_not.1 hv) i a ha e)
  have uA : ∀ i : ℕ, ∀ a ∈ L, T a (T (σ ^ i) u) = T (σ ^ i) u := by
    intro i
    induction i with
    | zero => intro a ha; rw [pow_zero, T_one]; exact huA a ha
    | succ i ih =>
      intro a ha
      have h1 : σ * a = (σ * a * σ⁻¹) * σ := by group
      rw [pow_succ, T_mul, ← T_mul, h1, T_mul, ih _ (nσ a ha)]
  let E : Submodule k ((Ω₁ → k) × (Ω₀ → k)) :=
    { carrier := {w | w.1 ∈ EqF (L : Set G) θ ∧ d₀ w.2 = T σ w.1 - w.1 ∧ d₁ w.1 ∈ EqF Set.univ θ}
      add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
        simp only [Prod.fst_add, Prod.snd_add, map_add, ha.2.1, hb.2.1]; abel, by simpa using Submodule.add_mem _ ha.2.2 hb.2.2⟩
      zero_mem' := ⟨Submodule.zero_mem _, by simp, by simp [Submodule.zero_mem]⟩
      smul_mem' := fun c w ha => ⟨Submodule.smul_mem _ _ ha.1, by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ha.2.1, smul_sub], by simpa using Submodule.smul_mem _ c ha.2.2⟩ }
  let N : (Ω₀ → k) →ₗ[k] (Ω₀ → k) := ∑ i ∈ Finset.range q, T (σ ^ i)
  have hNa : ∀ c, N c = ∑ i ∈ Finset.range q, T (σ ^ i) c := fun c => by simp [N, LinearMap.sum_apply]
  let ev (v : Ω₀) : (Ω₀ → k) →ₗ[k] k := LinearMap.proj v
  let Φ : E →ₗ[k] (Fin r → k) × (k × (Fin n → k)) :=
    ((LinearMap.pi fun j => ev v₀ ∘ₗ (T (gen j) - θ (gen j) • LinearMap.id)).prod ((ev v₀ ∘ₗ N).prod (LinearMap.pi fun j => ev (P j)))) ∘ₗ LinearMap.snd k _ _ ∘ₗ E.subtype
  have tel : ∀ y : Ω₁ → k, ∑ i ∈ Finset.range q, T (σ ^ i) (T σ y - y) = 0 := by
    intro y
    have h1 : ∀ i, T (σ ^ i) (T σ y - y) = T (σ ^ (i + 1)) y - T (σ ^ i) y := fun i => by rw [map_sub, ← T_mul, ← pow_succ']
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_range_sub (fun i => T (σ ^ i) y), hσ, pow_zero, sub_self]
  have const0 : ∀ c : Ω₀ → k, d₀ c = 0 → c v₀ = 0 → c = 0 := by
    intro c hc h0
    obtain ⟨a, ha⟩ := E0 c hc
    rw [ha] at h0; rw [ha]; simp only at h0; rw [h0]; rfl
  have hfr : Module.finrank k ((Fin r → k) × (k × (Fin n → k))) = r + (1 + n) := by simp
  rw [← hfr]
  refine codim (d₁ ∘ₗ LinearMap.fst k _ _ ∘ₗ E.subtype) Φ _ _ ?_ ?_
  · rintro _ ⟨⟨y, hy, rfl⟩, hx⟩
    obtain ⟨c, hc⟩ := E1 (T σ y - y) (by rw [map_sub, hd₁, hx σ trivial, hθ, one_smul, sub_self])
    exact ⟨⟨(y, c), hy, hc, hx⟩, rfl⟩
  · rintro ⟨⟨y, c⟩, hy, hyc, hx⟩ hΦ
    have h0 : ∀ j, (T (gen j) c - θ (gen j) • c) v₀ = 0 := fun j => congrFun (congrArg Prod.fst hΦ) j
    have h1 : N c v₀ = 0 := congrArg Prod.fst (congrArg Prod.snd hΦ)
    have h2 : ∀ j, c (P j) = 0 := fun j => congrFun (congrArg Prod.snd (congrArg Prod.snd hΦ)) j
    simp only at hy hyc hx
    have hb : d₀ c ∈ EqF (L : Set G) θ := by rw [hyc]; exact Submodule.sub_mem _ (TA hy) hy
    have hc : c ∈ EqF (L : Set G) θ := by
      have h3 : c ∈ EqF (Set.range gen) θ := by
        rintro _ ⟨j, rfl⟩
        exact sub_eq_zero.1 (const0 _ (by rw [map_sub, hd₀, map_smul, hb _ (genL j), sub_self]) (h0 j))
      exact eq_mono θ hgen (eq_closure θ h3)
    have h3 : N c = 0 := const0 _ (by rw [hNa, map_sum, Finset.sum_congr rfl fun i _ => hd₀ _ c, hyc]; exact tel y) h1
    have hZ : ∀ v ∈ Z, c v = 0 := by
      intro v hv
      obtain ⟨l, hl, j, a, ha, hθa, h⟩ := (hV v).resolve_left hv
      have h5 : c (l • v) = 0 := by
        rcases h with h | ⟨h, h', hcon⟩
        · rw [h, h2]
        · rw [hcon c (fun e he => ?_) (l • v) (P j) h h', h2]
          rw [hyc, Pi.sub_apply, T_apply, he, sub_eq_zero]
          have := congrFun (hy a ha) e
          rw [T_apply, hθa, one_smul] at this; exact this
      have h6 := congrFun (hc l hl) v
      rw [T_apply, h5, Pi.smul_apply, smul_eq_mul] at h6
      exact (mul_eq_zero.1 h6.symm).resolve_left (th_ne θ l)
    have h4 := prim σ q hσ c u (by rw [← hNa]; exact h3) Z hu hZ
    set c' : Ω₀ → k := -∑ i ∈ Finset.range q, T (σ ^ i) u * ∑ j ∈ Finset.range i, T (σ ^ j) c with hc'
    have h5 : c' ∈ EqF (L : Set G) θ := by
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => ?_)
      intro a ha
      have h6 := (Submodule.sum_mem (EqF (L : Set G) θ) fun j (_ : j ∈ Finset.range i) => TAi hc j) a ha
      have hm : ∀ a' b' : Ω₀ → k, T a (a' * b') = T a a' * T a b' := fun a' b' => by ext x; simp
      rw [hm, h6, uA i a ha, mul_smul_comm]
    let y' := y - d₀ c'
    have h6 : y' ∈ EqF ((L : Set G) ∪ {σ}) θ := by
      rintro g (hg | hg)
      · exact Submodule.sub_mem _ hy (dEq h5) g hg
      · rw [Set.mem_singleton_iff] at hg; subst hg
        rw [hθ, one_smul]
        simp only [y']
        rw [map_sub, ← hd₀, ← sub_eq_zero]
        have h7 : d₀ (T g c') - d₀ c' = T g y - y := by rw [← map_sub]; exact (congrArg d₀ h4).trans hyc
        rw [show T g y - d₀ (T g c') - (y - d₀ c') = (T g y - y) - (d₀ (T g c') - d₀ c') by abel, h7, sub_self]
    refine ⟨⟨y', eq_mono θ hL' (eq_closure θ h6), ?_⟩, hx⟩
    change d₁ y' = d₁ y
    simp only [y']; rw [map_sub, E10, sub_zero]

omit hd₀ E0 E1 E10 in
/-- an averaging step -/
theorem avg_step (L R L' : Subgroup G) [Fintype R] (hR : (Fintype.card R : k) ≠ 0) (nR : ∀ r ∈ R, ∀ s ∈ (L : Set G), r * s * r⁻¹ ∈ (L : Set G))
    (hL' : L' ≤ Subgroup.closure ((L : Set G) ∪ R)) : Module.finrank k (VL θ d₁ (L : Set G)) ≤ Module.finrank k (VL θ d₁ (L' : Set G)) := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨⟨y, hy, rfl⟩, hx⟩
  refine ⟨⟨av R θ y, eq_mono θ hL' (eq_closure θ ?_), ?_⟩, hx⟩
  · rintro g (hg | hg)
    · exact av_eq R θ nR hy g hg
    · exact av_mem R θ y g hg
  · rw [av_comm R θ d₁ hd₁]; exact av_fix R θ hR (eq_mono θ (Set.subset_univ _) hx)

omit hd₁ E1 in
/-- the end of the chain -/
theorem last_step (v₀ : Ω₀) : Module.finrank k (VL θ d₁ (Set.univ : Set G)) + Module.finrank k (EqF (Ω := Ω₀) Set.univ θ) ≤ Module.finrank k (EqF (Ω := Ω₁) Set.univ θ) + 1 := by
  have h1 : Module.finrank k (VL θ d₁ (Set.univ : Set G)) ≤ Module.finrank k (LinearMap.range (d₁ ∘ₗ (EqF (Ω := Ω₁) (Set.univ : Set G) θ).subtype)) :=
    Submodule.finrank_mono (by rintro _ ⟨⟨y, hy, rfl⟩, -⟩; exact ⟨⟨y, hy⟩, rfl⟩)
  have h2 := LinearMap.finrank_range_add_finrank_ker (d₁ ∘ₗ (EqF (Ω := Ω₁) (Set.univ : Set G) θ).subtype)
  let f : EqF (Ω := Ω₀) (Set.univ : Set G) θ →ₗ[k] LinearMap.ker (d₁ ∘ₗ (EqF (Ω := Ω₁) (Set.univ : Set G) θ).subtype) :=
    LinearMap.codRestrict _ (LinearMap.codRestrict _ (d₀ ∘ₗ (EqF (Ω := Ω₀) (Set.univ : Set G) θ).subtype) fun c g hg => by
      change T g (d₀ c.1) = _ • d₀ c.1; rw [← hd₀, c.2 g hg, map_smul]) fun c => E10 c.1
  have h3 := LinearMap.finrank_range_add_finrank_ker (K := k) (V := EqF (Ω := Ω₀) (Set.univ : Set G) θ) (V₂ := LinearMap.ker (d₁ ∘ₗ (EqF (Ω := Ω₁) (Set.univ : Set G) θ).subtype)) f
  have h4 := Submodule.finrank_le (LinearMap.range f)
  have h5 : Module.finrank k (LinearMap.ker f) ≤ 1 := by
    have : Function.Injective ((LinearMap.proj v₀ : (Ω₀ → k) →ₗ[k] k) ∘ₗ (EqF (Ω := Ω₀) (Set.univ : Set G) θ).subtype ∘ₗ (LinearMap.ker f).subtype) := by
      suffices key : ∀ x : LinearMap.ker f, x.1.1 v₀ = 0 → x = 0 by
        intro a b hab
        exact sub_eq_zero.1 (key (a - b) (sub_eq_zero.2 hab))
      rintro ⟨c, hc⟩ h
      have h6 : d₀ c.1 = 0 := congrArg (fun x => x.1.1) (LinearMap.mem_ker.1 hc)
      obtain ⟨a, ha⟩ := E0 _ h6
      have h7 : c.1 v₀ = 0 := h
      rw [ha] at h7; simp only at h7
      apply Subtype.ext; apply Subtype.ext; rw [ha, h7]; rfl
    have := LinearMap.finrank_le_finrank_of_injective this
    simpa using this
  omega

end

section sub

variable {Γ : Type} [Group Γ] (H : Subgroup Γ)

theorem closure_sub (S : Set Γ) (hS : S ⊆ H) {h : Γ} (hh : h ∈ Subgroup.closure S) : ∃ hh' : h ∈ H, (⟨h, hh'⟩ : H) ∈ Subgroup.closure ((Subtype.val : H → Γ) ⁻¹' S) := by
  induction hh using Subgroup.closure_induction with
  | mem x hx => exact ⟨hS hx, Subgroup.subset_closure hx⟩
  | one => exact ⟨H.one_mem, Subgroup.one_mem _⟩
  | mul x y _ _ hx hy => obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy; exact ⟨H.mul_mem h1 h3, Subgroup.mul_mem _ h2 h4⟩
  | inv x _ hx => obtain ⟨h1, h2⟩ := hx; exact ⟨H.inv_mem h1, Subgroup.inv_mem _ h2⟩

end sub

end L101E8CORE

end

section

namespace L101E8E3

open Equiv L101E8GRP L101E8CORE L101E8LT SemidirectProduct

/-- the functions with zero coboundary on the fixed edges are constant on the fixed vertices -/
def Con {k Γ Ω₀ Ω₁ : Type} [Field k] [Group Γ] [MulAction Γ Ω₀] [MulAction Γ Ω₁] (d₀ : (Ω₀ → k) →ₗ[k] (Ω₁ → k)) (g : Γ) : Prop :=
  ∀ c : Ω₀ → k, (∀ e : Ω₁, g • e = e → d₀ c e = 0) → ∀ v v' : Ω₀, g • v = v → g • v' = v' → c v = c v'

/-- the step for a subgroup `H` of `Γ`, all data in `Γ` -/
theorem stepH {Γ : Type} [Group Γ] {k : Type} [Field k] [CharP k 2]
    {Ω₀ Ω₁ Ω₂ : Type} [MulAction Γ Ω₀] [MulAction Γ Ω₁] [MulAction Γ Ω₂] [Fintype Ω₀] [Fintype Ω₁] [Fintype Ω₂]
    (d₀ : (Ω₀ → k) →ₗ[k] (Ω₁ → k)) (d₁ : (Ω₁ → k) →ₗ[k] (Ω₂ → k))
    (hd₀ : ∀ (g : Γ) f, d₀ (T g f) = T g (d₀ f)) (hd₁ : ∀ (g : Γ) f, d₁ (T g f) = T g (d₁ f))
    (E0 : ∀ c, d₀ c = 0 → ∃ a : k, c = fun _ => a) (E1 : ∀ y, d₁ y = 0 → ∃ c, d₀ c = y) (E10 : ∀ c, d₁ (d₀ c) = 0)
    (H : Subgroup Γ) (θ : H →* k) (L L' : Subgroup Γ) (hL : L ≤ H) (σ : Γ) (hσH : σ ∈ H) (m : ℕ) (hσ : σ ^ 2 ^ m = 1) (nσ : ∀ a ∈ L, σ * a * σ⁻¹ ∈ L)
    (r : ℕ) (gen : Fin r → Γ) (genL : ∀ j, gen j ∈ L) (hgen : L ≤ Subgroup.closure (Set.range gen)) (n : ℕ) (P : Fin n → Ω₀) (v₀ : Ω₀)
    (hV : ∀ v : Ω₀, (∀ i : ℕ, ∀ a ∈ L, σ ^ i • v = a • v → 2 ^ m ∣ i) ∨ ∃ l ∈ L, ∃ j, ∃ a ∈ L, a ^ 2 ^ 2 = 1 ∧ (l • v = P j ∨ (σ • l • v = a • l • v ∧ σ • P j = a • P j ∧ Con d₀ (a⁻¹ * σ))))
    (hL' : ∀ h ∈ L', ∃ a ∈ L, ∃ i : ℕ, h = a * σ ^ i) :
    Module.finrank k (VL θ d₁ (L.subgroupOf H : Set H)) ≤ Module.finrank k (VL θ d₁ (L'.subgroupOf H : Set H)) + (r + (1 + n)) := by
  have tw : ∀ (x : H) (n : ℕ), x ^ 2 ^ n = 1 → θ x = 1 := by
    intro x n hx
    have h1 : θ x ^ 2 ^ n = 1 := by rw [← map_pow, hx, map_one]
    have h2 : (θ x - 1) ^ 2 ^ n = 0 := by rw [sub_pow_char_pow, h1, one_pow, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos two_pos n).ne' |>.1 h2)
  refine step θ d₀ d₁ (fun g f => hd₀ g.1 f) (fun g f => hd₁ g.1 f) E0 E1 E10 (L.subgroupOf H) ⟨σ, hσH⟩ (2 ^ m) (pow_pos two_pos m) (Subtype.ext hσ) (tw _ m (Subtype.ext hσ)) (fun a ha => nσ a.1 ha)
    r (fun j => ⟨gen j, hL (genL j)⟩) genL ?_ n P v₀ (fun v => ?_) (L'.subgroupOf H) ?_
  · intro h hh
    obtain ⟨h1, h2⟩ := closure_sub H (Set.range gen) (by rintro _ ⟨j, rfl⟩; exact hL (genL j)) (hgen hh)
    refine Subgroup.closure_mono ?_ h2
    rintro x ⟨j, hj⟩; exact ⟨j, Subtype.ext hj⟩
  · rcases hV v with h | ⟨l, hl, j, a, ha, ha2, h⟩
    · exact Or.inl fun i a ha e => h i a.1 ha e
    · refine Or.inr ⟨⟨l, hL hl⟩, hl, j, ⟨a, hL ha⟩, ha, tw _ 2 (Subtype.ext ha2), ?_⟩
      rcases h with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, h2, fun c hc v v' hv hv' => h3 c (fun e he => hc e ?_) v v' ?_ ?_⟩
        · rw [mul_smul, inv_smul_eq_iff] at he; exact he
        · rw [mul_smul, inv_smul_eq_iff]; exact hv
        · rw [mul_smul, inv_smul_eq_iff]; exact hv'
  · intro h hh
    obtain ⟨a, ha, i, e⟩ := hL' h.1 hh
    have : h = (⟨a, hL ha⟩ : H) * ⟨σ, hσH⟩ ^ i := Subtype.ext e
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ha)) (Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inr rfl)) i)

section geom

variable {D : ℕ} [NeZero D]

theorem fd_ge2 {g : Gam D} (x y : Fin 3 → ℂ) (hx : ∀ i, zz D (ent g i) * x (g.right⁻¹ i) = x i) (hy : ∀ i, zz D (ent g i) * y (g.right⁻¹ i) = y i) (i j : Fin 3)
    (hd : x i * y j - x j * y i ≠ 0) (h1 : g ≠ 1) : fd g = 2 := by
  have h3 : fd g < 3 := by by_contra hc; exact h1 (fd_three (by omega))
  have h2 : 2 ≤ fd g := by
    let F := LinearMap.ker (Matrix.toLin' (mat g) - 1)
    let w : Fin 2 → F := ![⟨x, (mem_fix g x).2 hx⟩, ⟨y, (mem_fix g y).2 hy⟩]
    have hw : LinearIndependent ℂ w := by
      rw [LinearIndependent.pair_iff]
      intro s t e
      have e1 : ∀ l, s * x l + t * y l = 0 := fun l => congrFun (congrArg Subtype.val e) l
      constructor
      · have : s * (x i * y j - x j * y i) = 0 := by linear_combination y j * e1 i - y i * e1 j
        exact (mul_eq_zero.1 this).resolve_right hd
      · have : t * (x i * y j - x j * y i) = 0 := by linear_combination x i * e1 j - x j * e1 i
        exact (mul_eq_zero.1 this).resolve_right hd
    have h5 := hw.fintype_card_le_finrank
    rw [Fintype.card_fin] at h5; exact h5
  omega

variable (C : Cx2 D)

theorem fx {g : Gam D} {v : C.Ω₀} : g • v = v ↔ ∀ i, zz D (ent g i) * C.pos v (g.right⁻¹ i) = C.pos v i := by
  constructor
  · intro h i; rw [← mat_vec, ← C.pos_eq, h]
  · intro h; apply C.pos_inj; ext i; rw [C.pos_eq, mat_vec, h]

theorem px (g : Gam D) (v : C.Ω₀) (i : Fin 3) : C.pos (g • v) i = zz D (ent g i) * C.pos v (g.right⁻¹ i) := by rw [C.pos_eq, mat_vec]

theorem pxd {g : Gam D} (h : g.right = 1) (v : C.Ω₀) (i : Fin 3) : C.pos (g • v) i = zz D (ent g i) * C.pos v i := by rw [px, h, inv_one, Perm.one_apply]

theorem pxs (s : Perm (Fin 3)) (v : C.Ω₀) (i : Fin 3) : C.pos ((inr s : Gam D) • v) i = C.pos v (s⁻¹ i) := by rw [px, inr_ent, zz_zero, one_mul]; rfl

/-- the vertices on a fixed line are one orbit of the scalars -/
theorem line {g : Gam D} (h1 : fd g = 1) : (∃ v : C.Ω₀, g • v = v) ∧ ∀ v w : C.Ω₀, g • v = v → g • w = w → ∃ x : ZMod D, (sc x : Gam D) • v = w := by
  have hc : Nat.card (MulAction.fixedBy C.Ω₀ g) = D := by
    have h := C.euler g
    have e1 : IsEmpty (MulAction.fixedBy C.Ω₁ g) := ⟨fun v => by have := C.st1 _ _ v.2; omega⟩
    have e2 : IsEmpty (MulAction.fixedBy C.Ω₂ g) := ⟨fun v => by have := C.st2 _ _ v.2; omega⟩
    rw [h1, Nat.card_eq_zero.2 (Or.inl e1), Nat.card_eq_zero.2 (Or.inl e2)] at h
    push_cast at h; have : (Nat.card (MulAction.fixedBy C.Ω₀ g) : ℤ) = D := by linarith
    exact_mod_cast this
  refine ⟨?_, fun v₀ w h0 hw => ?_⟩
  · by_contra hn
    have : IsEmpty (MulAction.fixedBy C.Ω₀ g) := ⟨fun v => hn ⟨v.1, v.2⟩⟩
    rw [Nat.card_of_isEmpty] at hc; exact NeZero.ne D hc.symm
  · let f : ZMod D → MulAction.fixedBy C.Ω₀ g := fun x => ⟨sc x • v₀, by
      rw [MulAction.mem_fixedBy, ← mul_smul, ← sc_comm, mul_smul, h0]⟩
    have hf : Function.Injective f := by
      intro x y e
      have e1 : (sc x : Gam D) • v₀ = sc y • v₀ := congrArg Subtype.val e
      have e2 : (sc (x - y) : Gam D) • v₀ = v₀ := by
        have : (sc (x - y) : Gam D) = sc (-y) * sc x := by rw [sc_mul]; congr 1; ring
        rw [this, mul_smul, e1, ← mul_smul, sc_mul, neg_add_cancel, sc_zero, one_smul]
      obtain ⟨i, hi⟩ := diag_fix (C.st0 _ _ e2) (sc_right _)
      exact sub_eq_zero.1 hi
    have hb := (Nat.bijective_iff_injective_and_card f).2 ⟨hf, by rw [hc, Nat.card_zmod]⟩
    obtain ⟨x, hx⟩ := hb.2 ⟨w, hw⟩
    exact ⟨x, congrArg Subtype.val hx⟩

theorem con_of {k : Type} [Field k] {g : Gam D} (h : fd g = 2) : Con (Ω₀ := C.Ω₀) (Ω₁ := C.Ω₁) (co (k := k) C.d1) g := by
  intro c hc v v' hv hv'
  obtain ⟨y, hy, e⟩ := C.con g h v v' hv hv'
  have h1 := lin_co C.d1 c y
  rw [e, map_sub] at h1
  have h2 : Finsupp.linearCombination ℤ (co C.d1 c) y = 0 := by
    rw [Finsupp.linearCombination_apply]
    exact Finset.sum_eq_zero fun e he => by simp only; rw [hc e (hy e he), smul_zero]
  rw [h2] at h1
  simpa [sub_eq_zero, eq_comm] using h1

omit [NeZero D] in
theorem right_mul_one {g h : Gam D} (hg : g.right = 1) (hh : h.right = 1) : (g * h).right = 1 := by rw [mul_right, hg, hh, one_mul]

omit [NeZero D] in
theorem ent_mul' {g h : Gam D} (hg : g.right = 1) (i : Fin 3) : ent (g * h) i = ent g i + ent h i := by rw [ent_mul, hg, inv_one, Perm.one_apply]

omit [NeZero D] in
theorem inv_right_one {g : Gam D} (hg : g.right = 1) : (g⁻¹).right = 1 := by rw [← rightHom_eq_right, map_inv, rightHom_eq_right, hg, inv_one]

omit [NeZero D] in
theorem ent_inv' {g : Gam D} (hg : g.right = 1) (i : Fin 3) : ent g⁻¹ i = - ent g i := by
  have h2 := ent_mul' (h := g) (inv_right_one hg) i
  rw [inv_mul_cancel, ent_one] at h2
  exact eq_neg_of_add_eq_zero_left h2.symm

omit [NeZero D] in
theorem diag_comm {g h : Gam D} (hg : g.right = 1) (hh : h.right = 1) : g * h = h * g :=
  ext' (fun i => by rw [ent_mul' hg, ent_mul' hh, add_comm]) (by rw [right_mul_one hg hh, right_mul_one hh hg])

/-- the diagonal elements with exponents in an additive group -/
def dS (M : AddSubgroup (Fin 3 → ZMod D)) : Subgroup (Gam D) where
  carrier := {g | g.right = 1 ∧ ent g ∈ M}
  mul_mem' {a b} ha hb := ⟨right_mul_one ha.1 hb.1, by
    have : ent (a * b) = ent a + ent b := funext fun i => ent_mul' ha.1 i
    rw [this]; exact M.add_mem ha.2 hb.2⟩
  one_mem' := ⟨rfl, M.zero_mem⟩
  inv_mem' {a} ha := ⟨inv_right_one ha.1, by
    have : ent a⁻¹ = - ent a := funext fun i => ent_inv' ha.1 i
    rw [this]; exact M.neg_mem ha.2⟩

/-- scalars, killed by `n` -/
def M1 (D n : ℕ) : AddSubgroup (Fin 3 → ZMod D) where
  carrier := {f | (∀ i, f i = f 0) ∧ (n : ZMod D) * f 0 = 0}
  add_mem' {a b} ha hb := ⟨fun i => by simp only [Pi.add_apply, ha.1 i, hb.1 i], by simp only [Pi.add_apply, mul_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, by simp⟩
  neg_mem' {a} ha := ⟨fun i => by simp only [Pi.neg_apply, ha.1 i], by simp only [Pi.neg_apply, mul_neg, ha.2, neg_zero]⟩

/-- the first and the last exponent are equal -/
def M2 (D : ℕ) : AddSubgroup (Fin 3 → ZMod D) where
  carrier := {f | f 0 = f 2}
  add_mem' {a b} ha hb := by
    change a 0 + b 0 = a 2 + b 2; rw [show a 0 = a 2 from ha, show b 0 = b 2 from hb]
  zero_mem' := rfl
  neg_mem' {a} ha := by change - a 0 = - a 2; rw [show a 0 = a 2 from ha]

theorem sc_mem_M1 {n : ℕ} {x : ZMod D} (h : (n : ZMod D) * x = 0) : sc x ∈ dS (M1 D n) := ⟨rfl, fun _ => rfl, h⟩

theorem M1_sc {n : ℕ} {g : Gam D} (h : g ∈ dS (M1 D n)) : g = sc (ent g 0) := ext' (fun i => h.2.1 i) h.1

theorem tor4 (h4 : 4 ∣ D) {y : ZMod D} (hy : 4 * y = 0) : ∃ n : ℕ, y = n * ((D / 4 : ℕ) : ZMod D) := by
  obtain ⟨q, hq⟩ := h4
  have hq0 : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have h1 : ((4 * y.val : ℕ) : ZMod D) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; exact hy
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h2 : q ∣ y.val := by
    have : 4 * q ∣ 4 * y.val := hq ▸ h1
    exact (Nat.mul_dvd_mul_iff_left (by norm_num)).1 this
  obtain ⟨n, hn⟩ := h2
  refine ⟨n, ?_⟩
  have : D / 4 = q := by omega
  rw [this, ← Nat.cast_mul, mul_comm n q, ← hn, ZMod.natCast_zmod_val]

theorem tor4' (h4 : 4 ∣ D) {i : ℕ} (h : (i : ZMod D) * ((D / 4 : ℕ) : ZMod D) = 0) : 4 ∣ i := by
  obtain ⟨q, hq⟩ := h4
  have hq0 : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have h5 : D / 4 = q := by omega
  rw [h5, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  have : 4 * q ∣ i * q := hq ▸ h
  exact (Nat.mul_dvd_mul_iff_right (by omega)).1 this

omit [NeZero D] in
theorem four_q (h4 : 4 ∣ D) : (4 : ZMod D) * ((D / 4 : ℕ) : ZMod D) = 0 := by
  have : ((4 * (D / 4) : ℕ) : ZMod D) = 0 := by rw [Nat.mul_div_cancel' h4, ZMod.natCast_self]
  exact_mod_cast this

theorem q_ne (h4 : 4 ∣ D) : ((D / 4 : ℕ) : ZMod D) ≠ 0 := by
  intro h
  have := tor4' h4 (i := 1) (by rw [h, mul_zero]); omega

/-- exponent `y` at the place `j`, zero at the other places -/
def one1 (j : Fin 3) (y : ZMod D) (hy : 4 * y = 0) : Gam D := dg (fun i => if i = j then y else 0) (fun a b => by
  beta_reduce; split_ifs <;> simp [hy])

theorem one1_ent (j : Fin 3) (y : ZMod D) (hy) (i : Fin 3) : ent (one1 j y hy) i = if i = j then y else 0 := rfl

theorem one1_right (j : Fin 3) (y : ZMod D) (hy) : (one1 j y hy).right = 1 := rfl

theorem one1_pow (j : Fin 3) (y : ZMod D) (hy) (n : ℕ) : one1 j y hy ^ n = one1 j ((n : ZMod D) * y) (by rw [mul_left_comm, hy, mul_zero]) := by
  refine ext' (fun i => ?_) ?_
  · rw [ent_pow_diag (one1_right _ _ _), one1_ent, one1_ent, mul_ite, mul_zero]
  · rw [← rightHom_eq_right, map_pow, rightHom_eq_right, one1_right, one_pow]; rfl

theorem one1_zero (j : Fin 3) (hy) : one1 j (0 : ZMod D) hy = 1 := ext' (fun i => by rw [one1_ent, ite_self, ent_one]) rfl

theorem f7 : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 1 ≠ j + 2 := by decide

theorem one1_fd (j : Fin 3) {y : ZMod D} (hy) (h0 : y ≠ 0) : fd (one1 j y hy) = 2 := by
  obtain ⟨h1, h2, h3⟩ := f7 j
  refine fd_ge2 (Pi.single (j + 1) 1) (Pi.single (j + 2) 1) ?_ ?_ (j + 1) (j + 2) ?_ ?_
  · intro i; rw [one1_ent, one1_right, inv_one, Perm.one_apply]; split_ifs with h
    · rw [h, Pi.single_eq_of_ne h1.symm, mul_zero]
    · rw [zz_zero, one_mul]
  · intro i; rw [one1_ent, one1_right, inv_one, Perm.one_apply]; split_ifs with h
    · rw [h, Pi.single_eq_of_ne h2.symm, mul_zero]
    · rw [zz_zero, one_mul]
  · rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne h3, mul_zero, sub_zero, one_mul]; exact one_ne_zero
  · intro h
    have := congrArg (fun g => ent g j) h
    simp only [one1_ent, ite_true, ent_one] at this; exact h0 this

/-- the element with the axis `j` as fixed line -/
theorem axis_fd (h4 : 4 ∣ D) (j : Fin 3) : ∃ g : Gam D, fd g = 1 ∧ ∀ v : C.Ω₀, g • v = v ↔ ∀ i, i ≠ j → C.pos v i = 0 := by
  let q : ZMod D := ((D / 4 : ℕ) : ZMod D)
  have hq : 4 * q = 0 := four_q h4
  let g : Gam D := dg (fun i => if i = j then 0 else q) (fun a b => by beta_reduce; split_ifs <;> simp [hq])
  have ge : ∀ i, ent g i = if i = j then 0 else q := fun _ => rfl
  have key : ∀ x : Fin 3 → ℂ, (∀ i, zz D (ent g i) * x (g.right⁻¹ i) = x i) ↔ ∀ i, i ≠ j → x i = 0 := by
    intro x
    have hr : g.right⁻¹ = 1 := inv_one
    constructor
    · intro h i hi
      have := h i
      rw [hr, Perm.one_apply, ge, ite_eq_right hi] at this
      by_contra hc
      exact q_ne h4 (zz_one.1 (mul_right_cancel₀ hc (this.trans (one_mul _).symm)))
    · intro h i
      rw [hr, Perm.one_apply, ge]; split_ifs with hi
      · rw [zz_zero, one_mul]
      · rw [h i hi, mul_zero]
  refine ⟨g, le_antisymm ?_ ?_, fun v => (fx C).trans (key _)⟩
  · by_contra hc
    obtain ⟨x, h0, hx0, hx⟩ := fd_two (g := g) (by omega) j
    apply h0; ext i
    by_cases hi : i = j
    · rw [hi]; exact hx0
    · exact (key x).1 hx i hi
  · rw [Nat.one_le_iff_ne_zero]; intro h
    have h1 : LinearMap.ker (Matrix.toLin' (mat g) - 1) = ⊥ := Submodule.finrank_eq_zero.1 h
    have h2 : (Pi.single j 1 : Fin 3 → ℂ) ∈ LinearMap.ker (Matrix.toLin' (mat g) - 1) := by
      rw [mem_fix, key]; intro i hi; exact Pi.single_eq_of_ne hi _
    rw [h1, Submodule.mem_bot] at h2
    have := congrFun h2 j; rw [Pi.single_eq_same] at this; exact one_ne_zero this

theorem swap_fd (k : Fin 3) : fd (inr (swap (k + 1) (k + 2)) : Gam D) = 2 := by
  obtain ⟨h1, h2, h3⟩ := f7 k
  obtain ⟨a1, a2, a0⟩ := f4 k
  refine fd_ge2 (Pi.single k 1) (fun _ => 1) ?_ ?_ k (k + 1) ?_ ?_
  · intro i; rw [inr_ent, zz_zero, one_mul, right_inr]
    rcases f5 k i with h | h | h <;> rw [h]
    · rw [a0]
    · rw [a1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h1]
    · rw [a2, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h1]
  · intro i; rw [inr_ent, zz_zero, one_mul]
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne h1]; norm_num
  · intro h
    have := congrArg (fun g => g.right (k + 1)) h
    simp only [right_inr, one_right, swap_apply_left, Perm.one_apply] at this
    exact h3 this.symm

end geom

end L101E8E3

end

section

namespace L101E8E3

open Equiv L101E8GRP L101E8CORE L101E8LT SemidirectProduct

variable {D : ℕ} [NeZero D] (C : Cx2 D) {k : Type} [Field k] [CharP k 2]

theorem Ed0 (g : Gam D) (f : C.Ω₀ → k) : co C.d1 (T g f) = T g (co C.d1 f) := co_T C.d1 C.eq1 g f

theorem Ed1 (g : Gam D) (f : C.Ω₁ → k) : co C.d2 (T g f) = T g (co C.d2 f) := co_T C.d2 C.eq2 g f

theorem EE1 (y : C.Ω₁ → k) (hy : co C.d2 y = 0) : ∃ c, co C.d1 c = y := by
  refine extend C.d1 (aug C.Ω₀) C.ex0 y fun x hx => ?_
  obtain ⟨w, rfl⟩ : x ∈ LinearMap.range C.d2 := by rw [C.ex1]; exact hx
  rw [← lin_co, hy]; simp

theorem EE10 (c : C.Ω₀ → k) : co C.d2 (co C.d1 c) = 0 := by
  refine lin_inj fun x => ?_
  rw [lin_co, lin_co]
  have : C.d1 (C.d2 x) = 0 := by have := LinearMap.mem_range_self C.d2 x; rw [C.ex1] at this; exact this
  rw [this, map_zero]; simp

/-- the diagonal subgroup -/
abbrev AD (D : ℕ) : Subgroup (Gam D) := (rightHom : Gam D →* Perm (Fin 3)).ker

theorem dS_le (M : AddSubgroup (Fin 3 → ZMod D)) : dS M ≤ AD D := fun _ hg => hg.1

variable (H : Subgroup (Gam D)) (hH : AD D ≤ H) (θ : H →* k)

/-- the dimension for a subgroup -/
noncomputable def VH (L : Subgroup (Gam D)) : ℕ := Module.finrank k (VL θ (co (k := k) C.d2) (L.subgroupOf H : Set H))

theorem conj_diag {σ : Gam D} (hσ : σ.right = 1) {L : Subgroup (Gam D)} (hL : L ≤ AD D) : ∀ a ∈ L, σ * a * σ⁻¹ ∈ L := by
  intro a ha
  rw [diag_comm hσ (hL ha), mul_inv_cancel_right]; exact ha

theorem sc_closure {S : Set (Gam D)} (h : sc (1 : ZMod D) ∈ S) (x : ZMod D) : sc x ∈ Subgroup.closure S := by
  have : sc x = sc (1 : ZMod D) ^ x.val := by rw [sc_pow, ZMod.natCast_zmod_val, mul_one]
  rw [this]; exact Subgroup.pow_mem _ (Subgroup.subset_closure h) _

include hH

theorem s1 (m D' : ℕ) (hD : D = 2 ^ m * D') (h2 : ¬ 2 ∣ D') : VH C H θ (dS (M1 D D')) ≤ VH C H θ (dS (M1 D 0)) + (1 + (1 + 0)) := by
  have hcop : Nat.Coprime 2 D' := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2
  have hzero : ((2 ^ m : ℕ) : ZMod D) * (D' : ZMod D) = 0 := by rw [← Nat.cast_mul, ← hD, ZMod.natCast_self]
  obtain ⟨v₀, -⟩ := (line C (g := sg) cy_fd_one).1
  refine stepH _ _ (Ed0 C) (Ed1 C) (exact0 C.toCx) (EE1 C) (EE10 C) H θ _ _ ((dS_le _).trans hH) (sc (D' : ZMod D)) (hH (sc_right (D' : ZMod D))) m (by rw [sc_pow, hzero, sc_zero]) (conj_diag (sc_right _) (dS_le _))
    1 (fun _ => sc ((2 ^ m : ℕ) : ZMod D)) (fun _ => sc_mem_M1 (by rw [mul_comm]; exact hzero)) ?_ 0 Fin.elim0 v₀ (fun v => Or.inl ?_) ?_
  · intro g hg
    rw [M1_sc hg]
    have h1 := hg.2.2
    have h5 : ((D' * (ent g 0).val : ℕ) : ZMod D) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; exact h1
    rw [ZMod.natCast_eq_zero_iff] at h5
    obtain ⟨n, hn⟩ := (hcop.pow_left m).dvd_of_dvd_mul_left ((Dvd.intro _ hD.symm).trans h5)
    have h6 : sc (ent g 0) = sc ((2 ^ m : ℕ) : ZMod D) ^ n := by
      rw [sc_pow, ← Nat.cast_mul, mul_comm n, ← hn, ZMod.natCast_zmod_val]
    rw [h6]; exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self (0 : Fin 1))) n
  · intro i a ha e
    have hg : (a⁻¹ * sc (D' : ZMod D) ^ i) • v = v := by rw [mul_smul, e, inv_smul_smul]
    have ha' := (dS (M1 D D')).inv_mem ha
    obtain ⟨j, hj⟩ := diag_fix (C.st0 _ _ hg) (by rw [sc_pow]; exact right_mul_one ha'.1 (sc_right _))
    rw [sc_pow, ent_mul' ha'.1, sc_ent, ha'.2.1 j] at hj
    have h6 : ((i * D' * D' : ℕ) : ZMod D) = 0 := by
      push_cast
      calc (i : ZMod D) * D' * D' = D' * (ent a⁻¹ 0 + i * D') - D' * ent a⁻¹ 0 := by ring
        _ = 0 := by rw [hj, ha'.2.2]; ring
    rw [ZMod.natCast_eq_zero_iff] at h6
    exact (hcop.pow_left m).dvd_of_dvd_mul_right ((hcop.pow_left m).dvd_of_dvd_mul_right ((Dvd.intro _ hD.symm).trans h6))
  · intro h hh
    obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 (hcop.pow_left m)
    have e' := congrArg (fun n : ℤ => (n : ZMod D)) e
    push_cast at e' hzero
    let i : ℕ := (ent h 0 * w).val
    have hi : (i : ZMod D) = ent h 0 * w := ZMod.natCast_zmod_val _
    refine ⟨sc (ent h 0 - (i : ZMod D) * (D' : ZMod D)), sc_mem_M1 ?_, i, ?_⟩
    · rw [hi]
      calc (D' : ZMod D) * (ent h 0 - ent h 0 * w * D') = D' * ent h 0 * (1 - w * D') := by ring
        _ = D' * ent h 0 * (u * (2 : ZMod D) ^ m) := by rw [← e']; ring
        _ = ent h 0 * u * ((2 : ZMod D) ^ m * D') := by ring
        _ = 0 := by rw [hzero, mul_zero]
    · rw [sc_pow, sc_mul, sub_add_cancel]; exact M1_sc hh

/-- a vertex on the axis `j` -/
theorem ax (h4 : 4 ∣ D) (j : Fin 3) : ∃ v : C.Ω₀, (∀ i, i ≠ j → C.pos v i = 0) ∧ ∀ w : C.Ω₀, (∀ i, i ≠ j → C.pos w i = 0) → ∃ x : ZMod D, (sc x : Gam D) • w = v := by
  obtain ⟨g, hg, h⟩ := axis_fd C h4 j
  obtain ⟨⟨v, hv⟩, h2⟩ := line C hg
  exact ⟨v, (h v).1 hv, fun w hw => h2 w v ((h w).2 hw) hv⟩

theorem s2 (h4 : 4 ∣ D) : VH C H θ (dS (M1 D 0)) ≤ VH C H θ (dS (M2 D)) + (1 + (1 + 2)) := by
  have hq : (4 : ZMod D) * ((D / 4 : ℕ) : ZMod D) = 0 := four_q h4
  obtain ⟨p0, hp0, -⟩ := ax C H hH h4 0
  obtain ⟨p1, hp1, hp1'⟩ := ax C H hH h4 1
  let σ : Gam D := one1 1 _ hq
  have hσr : σ.right = 1 := rfl
  have hσe : ∀ i, ent σ i = if i = 1 then ((D / 4 : ℕ) : ZMod D) else 0 := fun _ => rfl
  have fixσ : ∀ v : C.Ω₀, C.pos v 1 = 0 → σ • v = v := by
    intro v hv; apply C.pos_inj; ext i; rw [pxd C hσr, hσe]; split_ifs with h
    · rw [h, hv, mul_zero]
    · rw [zz_zero, one_mul]
  refine stepH _ _ (Ed0 C) (Ed1 C) (exact0 C.toCx) (EE1 C) (EE10 C) H θ _ _ ((dS_le _).trans hH) σ (hH hσr) 2 ?_ (conj_diag hσr (dS_le _))
    1 (fun _ => sc 1) (fun _ => sc_mem_M1 (by simp)) (fun g hg => by rw [M1_sc hg]; exact sc_closure (Set.mem_range_self (0 : Fin 1)) _) 2 ![p0, p1] p0 (fun v => ?_) ?_
  · change σ ^ 4 = 1
    refine ext' (fun i => ?_) ?_
    · rw [ent_pow_diag hσr, hσe, ent_one]; split_ifs
      · exact_mod_cast hq
      · rw [mul_zero]
    · rw [← rightHom_eq_right, map_pow, rightHom_eq_right, hσr, one_pow]; rfl
  · by_cases hy : C.pos v 1 = 0
    · refine Or.inr ⟨1, Subgroup.one_mem _, 0, 1, Subgroup.one_mem _, one_pow _, Or.inr ⟨?_, ?_, ?_⟩⟩
      · rw [one_smul, one_smul]; exact fixσ v hy
      · rw [one_smul]; exact fixσ p0 (hp0 1 (by decide))
      · rw [inv_one, one_mul]; exact con_of C (one1_fd _ _ (q_ne h4))
    · by_cases hax : ∀ i, i ≠ 1 → C.pos v i = 0
      · obtain ⟨x, hx⟩ := hp1' v hax
        exact Or.inr ⟨sc x, sc_mem_M1 (by simp), 1, 1, Subgroup.one_mem _, one_pow _, Or.inl hx⟩
      · left
        push Not at hax
        obtain ⟨c, hc, hxc⟩ := hax
        intro i a ha e
        have e1 := congrArg (fun w => C.pos w c) e
        have e2 := congrArg (fun w => C.pos w 1) e
        have hσi : (σ ^ i).right = 1 := by rw [← rightHom_eq_right, map_pow, rightHom_eq_right, hσr, one_pow]
        simp only [pxd C hσi, pxd C ha.1, ent_pow_diag hσr, hσe, ite_eq_right hc, ite_true, mul_zero, zz_zero, one_mul] at e1 e2
        have h1 : ent a c = 0 := zz_one.1 (mul_right_cancel₀ hxc (e1.symm.trans (one_mul _).symm))
        rw [ha.2.1 1, ← ha.2.1 c, h1, zz_zero, one_mul] at e2
        exact tor4' h4 (zz_one.1 (mul_right_cancel₀ hy (e2.trans (one_mul _).symm)))
  · intro h hh
    have h5 := ent_rat h 1 0
    obtain ⟨n, hn⟩ := tor4 h4 h5
    refine ⟨sc (ent h 0), sc_mem_M1 (by simp), n, ext' (fun i => ?_) ?_⟩
    · rw [ent_mul' (sc_right _), sc_ent, ent_pow_diag hσr, hσe]
      fin_cases i
      · simp
      · change ent h 1 = ent h 0 + n * ((D / 4 : ℕ) : ZMod D); rw [← hn]; ring
      · change ent h 2 = ent h 0 + n * 0; rw [mul_zero, add_zero]; exact hh.2.symm
    · rw [right_mul_one (sc_right _) (by rw [← rightHom_eq_right, map_pow, rightHom_eq_right, hσr, one_pow])]; exact hh.1

theorem M2_gen (h4 : 4 ∣ D) {S : Set (Gam D)} (h1 : sc (1 : ZMod D) ∈ S) (h2 : one1 1 _ (four_q h4) ∈ S) : dS (M2 D) ≤ Subgroup.closure S := by
  intro h hh
  obtain ⟨n, hn⟩ := tor4 h4 (ent_rat h 1 0)
  have : h = sc (ent h 0) * one1 1 _ (four_q h4) ^ n := by
    rw [one1_pow]
    refine ext' (fun i => ?_) (hh.1.trans (right_mul_one (sc_right _) (one1_right _ _ _)).symm)
    rw [ent_mul' (sc_right _), sc_ent, one1_ent]
    fin_cases i
    · simp
    · change ent h 1 = ent h 0 + n * ((D / 4 : ℕ) : ZMod D); rw [← hn]; ring
    · change ent h 2 = ent h 0 + 0; rw [add_zero]; exact hh.2.symm
  rw [this]; exact Subgroup.mul_mem _ (sc_closure h1 _) (Subgroup.pow_mem _ (Subgroup.subset_closure h2) n)

theorem s3 (h4 : 4 ∣ D) : VH C H θ (dS (M2 D)) ≤ VH C H θ (AD D) + (2 + (1 + 2)) := by
  have hq : (4 : ZMod D) * ((D / 4 : ℕ) : ZMod D) = 0 := four_q h4
  obtain ⟨p1, hp1, -⟩ := ax C H hH h4 1
  let q : ZMod D := ((D / 4 : ℕ) : ZMod D)
  let σ : Gam D := one1 2 _ hq
  have hσr : σ.right = 1 := rfl
  have hσe : ∀ i, ent σ i = if i = 2 then ((D / 4 : ℕ) : ZMod D) else 0 := fun _ => rfl
  let b : Gam D := one1 0 _ hq
  have hbr : b.right = 1 := rfl
  have hbe : ∀ i, ent b i = if i = 0 then ((D / 4 : ℕ) : ZMod D) else 0 := fun _ => rfl
  have o4 : ∀ j, (one1 j _ hq : Gam D) ^ 4 = 1 := by
    intro j; rw [one1_pow]
    refine ext' (fun i => ?_) rfl
    rw [one1_ent, ent_one]; split_ifs
    · exact_mod_cast hq
    · rfl
  have fx1 : ∀ v : C.Ω₀, C.pos v 2 = 0 → σ • v = v := by
    intro v hv; apply C.pos_inj; ext i; rw [pxd C hσr, hσe]; split_ifs with h
    · rw [h, hv, mul_zero]
    · rw [zz_zero, one_mul]
  have fx0 : ∀ v : C.Ω₀, C.pos v 0 = 0 → b • v = v := by
    intro v hv; apply C.pos_inj; ext i; rw [pxd C hbr, hbe]; split_ifs with h
    · rw [h, hv, mul_zero]
    · rw [zz_zero, one_mul]
  have hcm : σ * b = b * σ := diag_comm hσr hbr
  refine stepH _ _ (Ed0 C) (Ed1 C) (exact0 C.toCx) (EE1 C) (EE10 C) H θ _ _ ((dS_le _).trans hH) σ (hH hσr) 2 (o4 2) (conj_diag hσr (dS_le _))
    2 ![sc 1, one1 1 _ hq] ?_ (M2_gen H hH h4 (Set.mem_range_self (0 : Fin 2)) (Set.mem_range_self (1 : Fin 2))) 2 ![p1, p1] p1 (fun v => ?_) ?_
  · intro j; fin_cases j
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · by_cases hz : C.pos v 2 = 0
    · refine Or.inr ⟨1, Subgroup.one_mem _, 0, 1, Subgroup.one_mem _, one_pow _, Or.inr ⟨?_, ?_, ?_⟩⟩
      · rw [one_smul, one_smul]; exact fx1 v hz
      · rw [one_smul]; exact fx1 p1 (hp1 2 (by decide))
      · rw [inv_one, one_mul]; exact con_of C (one1_fd _ _ (q_ne h4))
    · by_cases hx : C.pos v 0 = 0
      · refine Or.inr ⟨1, Subgroup.one_mem _, 1, σ * b, ⟨right_mul_one hσr hbr, ?_⟩, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
        · change ent (σ * b) 0 = ent (σ * b) 2
          rw [ent_mul' hσr, ent_mul' hσr, hσe, hσe, hbe, hbe]; simp
        · change (σ * b) ^ 4 = 1
          rw [Commute.mul_pow hcm, o4, o4, one_mul]
        · rw [one_smul, mul_smul, fx0 v hx]
        · change σ • p1 = (σ * b) • p1
          rw [mul_smul, fx0 p1 (hp1 0 (by decide))]
        · have : (σ * b)⁻¹ * σ = one1 0 (-((D / 4 : ℕ) : ZMod D)) (by rw [mul_neg, hq, neg_zero]) := by
            have h5 : (σ * b)⁻¹ * σ = b⁻¹ := by group
            rw [h5]
            refine ext' (fun i => ?_) (inv_right_one hbr)
            rw [ent_inv' hbr, hbe, one1_ent]; split_ifs <;> simp
          rw [this]; exact con_of C (one1_fd _ _ (neg_ne_zero.2 (q_ne h4)))
      · left
        intro i a ha e
        have e1 := congrArg (fun w => C.pos w 0) e
        have e2 := congrArg (fun w => C.pos w 2) e
        have hσi : (σ ^ i).right = 1 := by rw [← rightHom_eq_right, map_pow, rightHom_eq_right, hσr, one_pow]
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        simp only [pxd C hσi, pxd C ha.1, ent_pow_diag hσr, hσe, ite_eq_right h02, ite_true, mul_zero, zz_zero, one_mul] at e1 e2
        have h1 : ent a 0 = 0 := zz_one.1 (mul_right_cancel₀ hx (e1.symm.trans (one_mul _).symm))
        have h6 : ent a 0 = ent a 2 := ha.2
        rw [← h6, h1, zz_zero, one_mul] at e2
        exact tor4' h4 (zz_one.1 (mul_right_cancel₀ hz (e2.trans (one_mul _).symm)))
  · intro h hh
    obtain ⟨n, hn⟩ := tor4 h4 (ent_rat h 2 0)
    refine ⟨h * (σ ^ n)⁻¹, ?_, n, by rw [inv_mul_cancel_right]⟩
    have hσi : (σ ^ n).right = 1 := by rw [← rightHom_eq_right, map_pow, rightHom_eq_right, hσr, one_pow]
    refine ⟨right_mul_one hh (inv_right_one hσi), ?_⟩
    change ent (h * (σ ^ n)⁻¹) 0 = ent (h * (σ ^ n)⁻¹) 2
    rw [ent_mul' hh, ent_mul' hh, ent_inv' hσi, ent_inv' hσi, ent_pow_diag hσr, ent_pow_diag hσr, hσe, hσe, ite_eq_right (by decide), ite_eq_left rfl, ← hn]; ring

theorem AD_gen (h4 : 4 ∣ D) {S : Set (Gam D)} (h1 : sc (1 : ZMod D) ∈ S) (h2 : one1 1 _ (four_q h4) ∈ S) (h3 : one1 2 _ (four_q h4) ∈ S) : AD D ≤ Subgroup.closure S := by
  intro h hh
  obtain ⟨n, hn⟩ := tor4 h4 (ent_rat h 2 0)
  have h5 : h * (one1 2 _ (four_q h4) ^ n)⁻¹ ∈ dS (M2 D) := by
    rw [one1_pow]
    refine ⟨right_mul_one hh (inv_right_one rfl), ?_⟩
    change ent (h * _) 0 = ent (h * _) 2
    rw [ent_mul' hh, ent_mul' hh, ent_inv' (one1_right _ _ _), ent_inv' (one1_right _ _ _), one1_ent, one1_ent, ite_eq_right (by decide), ite_eq_left rfl, ← hn]; ring
  have : h = h * (one1 2 _ (four_q h4) ^ n)⁻¹ * one1 2 _ (four_q h4) ^ n := by rw [inv_mul_cancel_right]
  rw [this]; exact Subgroup.mul_mem _ (M2_gen H hH h4 h1 h2 h5) (Subgroup.pow_mem _ (Subgroup.subset_closure h3) n)

/-- the even part of `H` -/
def PP : Subgroup (Gam D) := H ⊓ ((Perm.sign : Perm (Fin 3) →* ℤˣ).comp rightHom).ker

omit [NeZero D] hH in
theorem mem_PP {g : Gam D} : g ∈ PP H ↔ g ∈ H ∧ Perm.sign g.right = 1 := Iff.rfl

omit [NeZero D] in
theorem AD_PP : AD D ≤ PP H := fun g hg => (mem_PP H).2 ⟨hH hg, by rw [show g.right = 1 from hg, map_one]⟩

omit [NeZero D] in
theorem inrH {g : Gam D} (hg : g ∈ H) : (inr g.right : Gam D) ∈ H := by
  have h1 : (inl g.left : Gam D) ∈ H := hH (by rw [MonoidHom.mem_ker, rightHom_inl])
  have h2 : (inr g.right : Gam D) = (inl g.left)⁻¹ * g := by rw [eq_inv_mul_iff_mul_eq, inl_left_mul_inr_right]
  rw [h2]; exact H.mul_mem (H.inv_mem h1) hg

omit [NeZero D] in
/-- an even element of `H` is a diagonal element times a power of the 3-cycle, and the 3-cycle is in `H` when it is needed -/
theorem PP_cases {g : Gam D} (hg : g ∈ PP H) : g ∈ AD D ∨ ((sg : Gam D) ∈ H ∧ ∃ i : ℕ, ∃ a ∈ AD D, g = a * sg ^ i) := by
  have h1 := inrH H hH hg.1
  have mk : ∀ i : ℕ, g.right = cy ^ i → ∃ a ∈ AD D, g = a * sg ^ i := fun i hi => ⟨inl g.left, by rw [MonoidHom.mem_ker, rightHom_inl], by
    rw [sg, ← map_pow, ← hi, inl_left_mul_inr_right]⟩
  rcases L101E8RED.p2 g.right hg.2 with h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨by rw [h] at h1; exact h1, 1, mk 1 (by rw [h, pow_one])⟩
  · exact Or.inr ⟨by rw [h, map_inv] at h1; exact (Subgroup.inv_mem_iff H).1 h1, 2, mk 2 (by rw [h]; decide)⟩

omit [NeZero D] in
theorem sg_PP (h : (sg : Gam D) ∈ H) : (sg : Gam D) ∈ PP H := (mem_PP H).2 ⟨h, by change Perm.sign cy = 1; decide⟩

theorem s4 : VH C H θ (AD D) ≤ VH C H θ (PP H) := by
  classical
  by_cases hs : (sg : Gam D) ∈ H
  · let R : Subgroup (Gam D) := Subgroup.zpowers sg
    have hR : ∀ g ∈ R, g ^ 3 = 1 := by
      rintro _ ⟨n, rfl⟩
      simp only; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, sg_cube, one_zpow]
    have := Fintype.ofFinite (R.subgroupOf H)
    refine avg_step θ _ (fun g f => Ed1 C g.1 f) ((AD D).subgroupOf H) (R.subgroupOf H) ((PP H).subgroupOf H) (card_ne 2 _ fun g hg h => ?_) (fun r _ s hs' => (MonoidHom.normal_ker _).conj_mem s.1 hs' r.1) ?_
    · have h3 : g ^ 3 = 1 := Subtype.ext (hR g.1 hg)
      rwa [pow_succ, h, one_mul] at h3
    · intro h hh
      rcases PP_cases H hH hh with h1 | ⟨-, i, a, ha, e⟩
      · exact Subgroup.subset_closure (Or.inl h1)
      · have : h = (⟨a, hH ha⟩ : H) * ⟨sg, hs⟩ ^ i := Subtype.ext e
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ha)) (Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inr (Subgroup.mem_zpowers (sg : Gam D)))) i)
  · have : PP H = AD D := le_antisymm (fun g hg => (PP_cases H hH hg).resolve_right fun h => hs h.1) (AD_PP H hH)
    rw [this]

omit [NeZero D] hH in
theorem q6 : ∀ k k' : Fin 3, swap (k' + 1) (k' + 2) = swap (k + 1) (k + 2) ∨ ((swap (k' + 1) (k' + 2) * swap (k + 1) (k + 2) = cy ∨ swap (k' + 1) (k' + 2) * swap (k + 1) (k + 2) = cy⁻¹) ∧
    ∃ j : Fin 3, cy ^ (j : ℕ) * swap (k' + 1) (k' + 2) * (cy ^ (j : ℕ))⁻¹ = swap (k + 1) (k + 2)) := by decide

omit [NeZero D] hH in
theorem q7 : ∀ k : Fin 3, Perm.sign (swap (k + 1) (k + 2)) = -1 := by decide

omit [NeZero D] hH in
theorem q8 : ∀ s : Perm (Fin 3), Perm.sign s = -1 → ∃ k : Fin 3, s = swap (k + 1) (k + 2) := by decide

omit hH in
theorem two_uniq {y z : ZMod D} (hy : 2 * y = 0) (hz : 2 * z = 0) (y0 : y ≠ 0) (z0 : z ≠ 0) : y = z := by
  have key : ∀ y : ZMod D, 2 * y = 0 → y ≠ 0 → 2 * y.val = D := by
    intro y hy y0
    have h1 : ((2 * y.val : ℕ) : ZMod D) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; exact hy
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h2 := ZMod.val_lt y
    have h3 : 0 < y.val := Nat.pos_of_ne_zero fun h => y0 ((ZMod.val_eq_zero y).1 h)
    obtain ⟨c, hc⟩ := h1
    have : c = 1 := by
      have h4 : c < 2 := by by_contra h; have : D * 2 ≤ D * c := Nat.mul_le_mul_left _ (by omega); omega
      have h5 : c ≠ 0 := by rintro rfl; omega
      omega
    rw [this, mul_one] at hc; exact hc
  exact ZMod.val_injective D (by have := key y hy y0; have := key z hz z0; omega)

theorem s5 (h4 : 4 ∣ D) : VH C H θ (PP H) ≤ VH C H θ H + (4 + (1 + 2)) := by
  classical
  have hq : (4 : ZMod D) * ((D / 4 : ℕ) : ZMod D) = 0 := four_q h4
  by_cases hs : ∀ h ∈ H, Perm.sign h.right = 1
  · have : PP H = H := le_antisymm inf_le_left fun g hg => (mem_PP H).2 ⟨hg, hs g hg⟩
    rw [this]; omega
  push Not at hs
  obtain ⟨h₀, hh₀, hsg⟩ := hs
  obtain ⟨k, hk⟩ := q8 _ ((L101E8RED.sgn2 _).resolve_left hsg)
  let s : Perm (Fin 3) := swap (k + 1) (k + 2)
  let τ : Gam D := inr s
  have hτ : τ ∈ H := by have := inrH H hH hh₀; rw [hk] at this; exact this
  have ss : s * s = 1 := swap_mul_self _ _
  have si : s⁻¹ = s := inv_eq_of_mul_eq_one_left ss
  obtain ⟨n1, n2, n3⟩ := f7 k
  obtain ⟨b1, b2, b0⟩ := f4 k
  have t1 : s⁻¹ (k + 1) = k + 2 := b1
  have t2 : s⁻¹ (k + 2) = k + 1 := b2
  have t0 : s⁻¹ k = k := b0
  obtain ⟨pk, hpk, hpk'⟩ := ax C H hH h4 k
  have hc := q7 k
  let G8 (g : Gam D) : Prop := g.right = s ∧ ent g k = ent g (k + 1) ∧ ent g (k + 1) + ent g (k + 2) = 0 ∧ 4 * ent g (k + 1) ≠ 0
  have G8fd : ∀ g, G8 g → ∀ v : C.Ω₀, g • v = v → fd g = 1 := by
    rintro g ⟨g1, g2, g3, g4⟩ v hv
    refine le_antisymm ?_ (C.st0 _ _ hv)
    by_contra hcc
    obtain ⟨x, h0, hx0, hx⟩ := fd_two (g := g) (by omega) (k + 2)
    apply h0
    have e0 := hx k; have e1 := hx (k + 1)
    rw [g1, t0] at e0; rw [g1, t1, hx0, mul_zero] at e1
    have hxk : x k = 0 := by
      by_contra hne
      have := zz_one.1 (mul_right_cancel₀ hne (e0.trans (one_mul _).symm))
      rw [g2] at this; exact g4 (by rw [this, mul_zero])
    ext m; rcases f5 k m with h | h | h <;> rw [h]
    · exact hxk
    · exact e1.symm
    · exact hx0
  obtain ⟨p8, hp8⟩ : ∃ p8 : C.Ω₀, ∀ g v, G8 g → g • v = v → ∃ g', G8 g' ∧ g' • p8 = p8 := by
    by_cases h : ∃ g v, G8 g ∧ g • (v : C.Ω₀) = v
    · obtain ⟨g, v, h1, h2⟩ := h
      exact ⟨v, fun _ _ _ _ => ⟨g, h1, h2⟩⟩
    · exact ⟨pk, fun g v h1 h2 => absurd ⟨g, v, h1, h2⟩ h⟩
  have τfix : ∀ v : C.Ω₀, C.pos v (k + 1) = C.pos v (k + 2) → τ • v = v := by
    intro v hv; apply C.pos_inj; ext i; rw [pxs]
    rcases f5 k i with h | h | h <;> rw [h]
    · rw [t0]
    · rw [t1, hv]
    · rw [t2, hv]
  let gens : Fin 4 → Gam D := ![sc 1, one1 1 _ hq, one1 2 _ hq, if (sg : Gam D) ∈ H then sg else 1]
  have hAP := AD_PP H hH
  refine stepH _ _ (Ed0 C) (Ed1 C) (exact0 C.toCx) (EE1 C) (EE10 C) H θ (PP H) H inf_le_left τ hτ 1 ?_ ?_ 4 gens ?_ ?_ 2 ![pk, p8] pk (fun v => ?_) ?_
  · change τ ^ 2 = 1; simp only [τ]; rw [← map_pow, pow_two, ss, map_one]
  · intro a ha
    refine (mem_PP H).2 ⟨H.mul_mem (H.mul_mem hτ ha.1) (H.inv_mem hτ), ?_⟩
    have h1 : Perm.sign a.right = 1 := ha.2
    have : (τ * a * τ⁻¹).right = s * a.right * s⁻¹ := by
      simp only [τ]; rw [← map_inv, mul_right, mul_right, right_inr, right_inr]
    rw [this, map_mul, map_mul, h1, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · intro j; fin_cases j
    · exact hAP rfl
    · exact hAP rfl
    · exact hAP rfl
    · change (if (sg : Gam D) ∈ H then sg else 1) ∈ PP H
      split_ifs with h
      · exact sg_PP H hH h
      · exact Subgroup.one_mem _
  · have hA := AD_gen H hH h4 (S := Set.range gens) (Set.mem_range_self (0 : Fin 4)) (Set.mem_range_self (1 : Fin 4)) (Set.mem_range_self (2 : Fin 4))
    intro g hg
    rcases PP_cases H hH hg with h1 | ⟨h1, i, a, ha, e⟩
    · exact hA h1
    · rw [e]
      refine Subgroup.mul_mem _ (hA ha) (Subgroup.pow_mem _ (Subgroup.subset_closure (show sg ∈ Set.range gens from ⟨3, ?_⟩)) i)
      change (if (sg : Gam D) ∈ H then sg else 1) = sg
      rw [ite_eq_left h1]
  · by_cases hfree : ∀ i : ℕ, ∀ a ∈ PP H, τ ^ i • v = a • v → 2 ^ 1 ∣ i
    · exact Or.inl hfree
    right
    push Not at hfree
    obtain ⟨i, a, ha, e, hi⟩ := hfree
    have hτi : τ ^ i = τ := by
      obtain ⟨m, rfl⟩ : ∃ m, i = 2 * m + 1 := ⟨i / 2, by omega⟩
      rw [pow_succ, pow_mul]
      have : τ ^ 2 = 1 := by simp only [τ]; rw [← map_pow, pow_two, ss, map_one]
      rw [this, one_pow, one_mul]
    rw [hτi] at e
    let g : Gam D := a⁻¹ * τ
    have hgH : g ∈ H := H.mul_mem (H.inv_mem ha.1) hτ
    have hg : g • v = v := by rw [mul_smul, e, inv_smul_smul]
    have hgs : Perm.sign g.right = -1 := by
      have h1 : Perm.sign a.right = 1 := ha.2
      have : g.right = a.right⁻¹ * s := by
        simp only [g]; rw [mul_right, ← rightHom_eq_right, map_inv]; rfl
      rw [this, map_mul, map_inv, h1, inv_one, one_mul]; exact hc
    obtain ⟨k', hk'⟩ := q8 _ hgs
    obtain ⟨l, hl, g₁, hg₁, hgr⟩ : ∃ l ∈ PP H, ∃ g₁ : Gam D, g₁ • l • v = l • v ∧ g₁.right = s := by
      rcases q6 k k' with h | ⟨h, j, hj⟩
      · exact ⟨1, Subgroup.one_mem _, g, by rw [one_smul, hg], hk'.trans h⟩
      · have hsgH : (sg : Gam D) ∈ H := by
          have h1 : (inr (g.right * s) : Gam D) ∈ H := by rw [map_mul]; exact H.mul_mem (inrH H hH hgH) hτ
          rw [hk'] at h1
          rcases h with h | h
          · rw [show swap (k' + 1) (k' + 2) * s = cy from h] at h1; exact h1
          · rw [show swap (k' + 1) (k' + 2) * s = cy⁻¹ from h, map_inv] at h1; exact (Subgroup.inv_mem_iff H).1 h1
        refine ⟨sg ^ (j : ℕ), Subgroup.pow_mem _ (sg_PP H hH hsgH) _, sg ^ (j : ℕ) * g * (sg ^ (j : ℕ))⁻¹, ?_, ?_⟩
        · rw [mul_smul, inv_smul_smul, mul_smul, hg]
        · rw [sg, ← map_pow, ← map_inv, mul_right, mul_right, right_inr, right_inr, hk']; exact hj
    set v₁ := l • v with hv₁
    have hx := (fx C).1 hg₁
    have e0 := hx k; have e1 := hx (k + 1); have e2 := hx (k + 2)
    rw [hgr, t0] at e0; rw [hgr, t1] at e1; rw [hgr, t2] at e2
    by_cases h1 : C.pos v₁ (k + 1) = 0
    · have h2 : C.pos v₁ (k + 2) = 0 := by rw [← e2, h1, mul_zero]
      obtain ⟨x, hx⟩ := hpk' v₁ (fun i hi => by
        rcases f5 k i with h | h | h
        · exact absurd h hi
        · rw [h, h1]
        · rw [h, h2])
      exact ⟨sc x * l, Subgroup.mul_mem _ (hAP rfl) hl, 0, 1, Subgroup.one_mem _, one_pow _, Or.inl (by rw [mul_smul]; exact hx)⟩
    · have hsum : ent g₁ (k + 1) + ent g₁ (k + 2) = 0 := by
        apply zz_one.1; rw [zz_add]
        refine mul_right_cancel₀ h1 ?_
        rw [mul_assoc, e2, e1, one_mul]
      by_cases h5 : 4 * ent g₁ (k + 1) = 0
      · let b : Gam D := one1 (k + 2) _ h5
        have hv2 : τ • b • v₁ = b • v₁ := by
          apply τfix
          rw [pxd C (one1_right _ _ _), pxd C (one1_right _ _ _), one1_ent, one1_ent, ite_eq_right n3, ite_eq_left rfl, zz_zero, one_mul, e1]
        refine ⟨b * l, Subgroup.mul_mem _ (hAP rfl) hl, 0, 1, Subgroup.one_mem _, one_pow _, Or.inr ⟨?_, ?_, ?_⟩⟩
        · rw [mul_smul, one_smul]; exact hv2
        · rw [one_smul]; exact τfix pk (by rw [hpk _ n1, hpk _ n2])
        · rw [inv_one, one_mul]; exact con_of C (swap_fd k)
      · have hxk : C.pos v₁ k = 0 := by
          by_contra hne
          have h6 := zz_one.1 (mul_right_cancel₀ hne (e0.trans (one_mul _).symm))
          have := ent_rat g₁ (k + 1) k
          rw [h6, sub_zero] at this; exact h5 this
        have h8 : 2 * (4 * ent g₁ (k + 1)) = 0 := by
          have h7 := ent_rat g₁ (k + 1) (k + 2)
          have h9 : ent g₁ (k + 2) = - ent g₁ (k + 1) := eq_neg_of_add_eq_zero_right hsum
          rw [h9] at h7
          calc 2 * (4 * ent g₁ (k + 1)) = 4 * (ent g₁ (k + 1) - -ent g₁ (k + 1)) := by ring
            _ = 0 := h7
        let a' : Gam D := one1 k (ent g₁ (k + 1) - ent g₁ k) (ent_rat g₁ _ _)
        have ha' : G8 (a' * g₁) := by
          refine ⟨by rw [mul_right, one1_right, one_mul, hgr], ?_, ?_, ?_⟩ <;>
            simp only [ent_mul' (one1_right _ _ _), a', one1_ent, ite_true, ite_eq_right n1, ite_eq_right n2, zero_add]
          · ring
          · exact hsum
          · exact h5
        have hav : (a' * g₁) • v₁ = v₁ := by
          rw [mul_smul, hg₁]; apply C.pos_inj; ext i
          rw [pxd C (one1_right _ _ _), one1_ent]; split_ifs with h
          · rw [h, hxk, mul_zero]
          · rw [zz_zero, one_mul]
        obtain ⟨g', hg', hgp⟩ := hp8 _ _ ha' hav
        obtain ⟨g1', g2', g3', g4'⟩ := hg'
        have h9 : 2 * (4 * ent g' (k + 1)) = 0 := by
          have h7 := ent_rat g' (k + 1) (k + 2)
          have h9 : ent g' (k + 2) = - ent g' (k + 1) := eq_neg_of_add_eq_zero_right g3'
          rw [h9] at h7
          calc 2 * (4 * ent g' (k + 1)) = 4 * (ent g' (k + 1) - -ent g' (k + 1)) := by ring
            _ = 0 := h7
        have h10 := two_uniq h8 h9 h5 g4'
        have h11 : 4 * (ent g₁ (k + 1) - ent g' (k + 1)) = 0 := by rw [mul_sub, h10, sub_self]
        let b : Gam D := one1 (k + 2) _ h11
        have p1 : C.pos (b • v₁) k = 0 := by rw [pxd C (one1_right _ _ _), hxk, mul_zero]
        have p2 : C.pos (b • v₁) (k + 1) = C.pos v₁ (k + 1) := by rw [pxd C (one1_right _ _ _), one1_ent, ite_eq_right n3, zz_zero, one_mul]
        have p3 : zz D (ent g' (k + 1)) * C.pos (b • v₁) (k + 2) = C.pos (b • v₁) (k + 1) := by
          rw [p2, pxd C (one1_right _ _ _), one1_ent, ite_eq_left rfl, ← mul_assoc, ← zz_add, add_sub_cancel, e1]
        have hb : g' • b • v₁ = b • v₁ := by
          rw [fx C]; intro i
          rcases f5 k i with h | h | h <;> rw [h, g1']
          · rw [t0, p1, mul_zero]
          · rw [t1, p3]
          · rw [t2, ← p3, ← mul_assoc, ← zz_add, add_comm, g3', zz_zero, one_mul]
        obtain ⟨x, hx⟩ := (line C (G8fd g' ⟨g1', g2', g3', g4'⟩ _ hgp)).2 _ _ hb hgp
        exact ⟨sc x * (b * l), Subgroup.mul_mem _ (hAP rfl) (Subgroup.mul_mem _ (hAP rfl) hl), 1, 1, Subgroup.one_mem _, one_pow _, Or.inl (by rw [mul_smul, mul_smul]; exact hx)⟩
  · intro h hh
    rcases L101E8RED.sgn2 h.right with h1 | h1
    · exact ⟨h, (mem_PP H).2 ⟨hh, h1⟩, 0, by rw [pow_zero, mul_one]⟩
    · refine ⟨h * τ⁻¹, (mem_PP H).2 ⟨H.mul_mem hh (H.inv_mem hτ), ?_⟩, 1, by rw [pow_one, inv_mul_cancel_right]⟩
      have : (h * τ⁻¹).right = h.right * s⁻¹ := by simp only [τ]; rw [← map_inv, mul_right, right_inr]
      rw [this, map_mul, map_inv, h1, show Perm.sign s = -1 from hc]; rfl

/-- THE COUNT for the prime 2 -/
theorem count2 (h4 : 4 ∣ D) (hr : EqF (Ω := C.Ω₂) Set.univ θ ≤ LinearMap.range (co (k := k) C.d2)) :
    Module.finrank k (EqF (Ω := C.Ω₂) Set.univ θ) + Module.finrank k (EqF (Ω := C.Ω₀) Set.univ θ) ≤ Module.finrank k (EqF (Ω := C.Ω₁) Set.univ θ) + 20 := by
  classical
  obtain ⟨m, D', h2, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne D) 2 (by norm_num)
  obtain ⟨v₀, -⟩ := (line C (g := sg) cy_fd_one).1
  have h1 := s1 C H hH θ m D' hD h2
  have h3 := s2 C H hH θ h4
  have h5 := s3 C H hH θ h4
  have h6 := s4 C H hH θ
  have h7 := s5 C H hH θ h4
  have h8 := last_step θ (co (k := k) C.d1) (co (k := k) C.d2) (fun g f => Ed0 C g.1 f) (exact0 C.toCx) (EE10 C) v₀
  have h9 : VH C H θ H = Module.finrank k (VL θ (co (k := k) C.d2) (Set.univ : Set H)) := by
    unfold VH; rw [Subgroup.subgroupOf_self]; rfl
  have h0 : Module.finrank k (EqF (Ω := C.Ω₂) Set.univ θ) ≤ VH C H θ (dS (M1 D D')) := by
    let R := (dS (M1 D D')).subgroupOf H
    have := Fintype.ofFinite R
    have hcop : Nat.Coprime 2 D' := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2
    have hR : (Fintype.card R : k) ≠ 0 := card_ne 2 _ fun g hg h => Subtype.ext (by
      have hg' : g.1 ∈ dS (M1 D D') := hg
      have h : g.1 ^ 2 = 1 := congrArg Subtype.val h
      refine ext' (fun i => ?_) hg'.1
      change ent g.1 i = 0
      refine cop hcop ?_ (by rw [hg'.2.1 i]; exact hg'.2.2)
      rw [← ent_pow_diag hg'.1, h, ent_one])
    refine Submodule.finrank_mono fun x hx => ?_
    obtain ⟨y, rfl⟩ := hr hx
    refine ⟨⟨av R θ y, av_mem R θ y, ?_⟩, hx⟩
    rw [av_comm R θ _ (fun g f => Ed1 C g.1 f)]; exact av_fix R θ hR (eq_mono θ (Set.subset_univ _) hx)
  omega

omit hH

theorem J_bot2 [IsAlgClosed k] (h4 : 4 ∣ D) (hD : 92 ≤ D) (z : Gam D → k)
    (hz : ∀ x : C.Ω₂ → k, ∑ g, z g • T g x ∈ LinearMap.range (co (k := k) C.d2)) : z = 0 := by
  classical
  by_contra hne
  obtain ⟨H, hker, θ, hrange⟩ := char_of C.toCx z hne hz
  have := Fintype.ofFinite H
  have h5 := final_bound (G := H) 20 θ (Ω₀ := C.Ω₀) (Ω₁ := C.Ω₁) (Ω₂ := C.Ω₂) (fun h => eu D h.1) (fun h => (C.euler h.1).symm) (count2 C H hker θ h4 hrange)
  exact absurd h5 (not_le.2 (by have := num hD H; push_cast; exact this))

theorem faithful2 (h4 : 4 ∣ D) (hD : 92 ≤ D) (a : MonoidAlgebra (ZMod 2) (Gam D)) (ha : (red 2 C.K).asAlgebraHom a = 0) : a = 0 := by
  have hch : CharP (AlgebraicClosure (ZMod 2)) 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2
  exact faithful_of C.toCx 2 (J_bot2 C h4 hD) a ha

/-- E3P2: the prime 2 at `E3` -/
theorem pims_E3_two (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) (C : Cx2 (30 * m + 2)) : Pims 2 C.K := by
  have : NeZero (30 * m + 2) := ⟨by omega⟩
  obtain ⟨j, rfl⟩ := ho
  exact pims_of_trace 2 C.K (trace_padic 2 C.K (faithful2 C (by omega) (by omega)))

/-- ALL PRIMES at `E3`: the trace ideal of `K` is the whole group ring -/
theorem E3_all (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) (C : Cx2 (30 * m + 2)) : (∀ p [Fact p.Prime], Pims p C.K) ∧ traceIdeal (MonoidAlgebra ℤ (Gam (30 * m + 2))) C.K.asModule = ⊤ := by
  have h : ∀ p [Fact p.Prime], Pims p C.K := by
    intro p _
    by_cases hp : p = 2
    · subst hp; exact pims_E3_two m hm ho C
    · exact pims_E3 m hm ho C.toCx p hp
  have : NeZero (30 * m + 2) := ⟨by omega⟩
  exact ⟨h, local_test C.K fun p hp => h p⟩

end L101E8E3

end

theorem L101E8E3.unitProof_L101E3 : L101E8E3.UNIT_L101E3 :=
  ⟨fun m hm ho C p _ hp => L101E8E3.pims_E3 m hm ho C p hp, fun m hm ho C => L101E8E3.pims_E3_two m hm ho C, fun m hm ho C => (L101E8E3.E3_all m hm ho C).2⟩
