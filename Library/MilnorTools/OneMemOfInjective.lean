/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FreeOfReduction

@[expose] public section

/-!
# The lattice of top cycles of a join, and signed permutation lattices

HAND PROOF. The file defines two modules over an integral group ring and checks the laws of an action.
(1) `N` is the group of the pairs (vector of phases, permutation). An element permutes the `d` positions of a tuple of labels and rotates the label at each position by its phase (`mv`). The product rules `ph_mul`, `pm_mul` give `mv (g h) = mv g ∘ mv h`. `Cyc` is the lattice of the integral functions on the `d`-tuples of labels whose sum along each position,
with the other entries fixed, is zero. These are the top cycles of the join of `d` copies of the label set. The group acts by `(g f)(z) = sgn(g) f(g⁻¹ z)`. The result is a cycle: a change of the entry `i` of `z` changes one entry of `g⁻¹ z` (`mv_update`), and the labels at this entry are only permuted by a translation, so the sum is again zero.
The sign is multiplicative, so this is a representation (`rho`), and it makes `KLat` a module over the group ring. It is a finitely generated free abelian group, as a subgroup of a finitely generated free abelian group.
(2) For a character `χ : N → {±1}` and an `N`-set `Ω`, the group acts on the functions `Ω → ℤ` by `(g f)(ω) = χ(g) f(g⁻¹ ω)`; this is the module `SLat`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Finset Equiv

open scoped MonoidAlgebra

namespace N3ID

open N3CANC

section Lattice

variable {r p d k : ℕ} {hp : p ∣ r} {b : Fin d → ℤ}

/-- The labels: `k` free orbits of `ℤ/r`. -/
abbrev Lab (k r : ℕ) : Type := Fin k × ZMod r

/-- The phase vector of an element of `N`. -/
def ph (g : WMon r p d hp b) : Fin d → ZMod r := (Multiplicative.toAdd g.left).1

/-- The permutation of an element of `N`. -/
def pm (g : WMon r p d hp b) : Perm (Fin d) := g.right.1

theorem ph_mul (g h : WMon r p d hp b) (i : Fin d) : ph (g * h) i = ph g i + ph h ((pm g).symm i) := rfl

theorem pm_mul (g h : WMon r p d hp b) : pm (g * h) = pm g * pm h := rfl

theorem pm_one : pm (1 : WMon r p d hp b) = 1 := rfl

/-- `N` permutes the positions and rotates the labels: `(a, s) z` has the label `a_i + z_(s⁻¹ i)` at `i`. -/
def mv (g : WMon r p d hp b) (z : Fin d → Lab k r) : Fin d → Lab k r :=
  fun i => ((z ((pm g).symm i)).1, ph g i + (z ((pm g).symm i)).2)

theorem mv_mul (g h : WMon r p d hp b) (z : Fin d → Lab k r) : mv (g * h) z = mv g (mv h z) := by
  funext i
  refine Prod.ext rfl ?_
  change ph (g * h) i + _ = ph g i + (ph h ((pm g).symm i) + _)
  rw [ph_mul, add_assoc]; rfl

theorem mv_one (z : Fin d → Lab k r) : mv (1 : WMon r p d hp b) z = z := by
  funext i; exact Prod.ext rfl (zero_add _)

/-- The sign of the permutation. -/
def sg (g : WMon r p d hp b) : ℤ := ((Perm.sign (pm g) : ℤˣ) : ℤ)

theorem sg_mul (g h : WMon r p d hp b) : sg (g * h) = sg g * sg h := by
  unfold sg; rw [pm_mul, map_mul, Units.val_mul]

theorem sg_one : sg (1 : WMon r p d hp b) = 1 := by unfold sg; rw [pm_one, map_one]; rfl

variable (r d k) in
/-- **The lattice of the paper**: the integral `(d-1)`-cycles of the join of `d` copies of the label set. A top chain is a function on the
`d`-tuples of labels; it is a cycle when its values sum to zero along each position with the others held fixed. -/
def Cyc [NeZero r] : Submodule ℤ ((Fin d → Lab k r) → ℤ) where
  carrier := {f | ∀ i z, ∑ c, f (Function.update z i c) = 0}
  zero_mem' := fun i z => by simp
  add_mem' := fun {f g} hf hg i z => by simp only [Pi.add_apply, Finset.sum_add_distrib, hf i z, hg i z, add_zero]
  smul_mem' := fun c f hf i z => by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf i z, mul_zero]

theorem mv_update [NeZero r] (g : WMon r p d hp b) (z : Fin d → Lab k r) (i : Fin d) (c : Lab k r) :
    mv g (Function.update z i c) = Function.update (mv g z) (pm g i) (c.1, ph g (pm g i) + c.2) := by
  funext j
  by_cases h : j = pm g i
  · subst h; simp [mv]
  · have h' : (pm g).symm j ≠ i := fun e => h (by rw [← e]; simp)
    rw [Function.update_of_ne h]
    simp only [mv, Function.update_of_ne h']

/-- The action on chains: permute the tuples and multiply by the sign of the permutation (the orientation of the join). -/
def act [NeZero r] (g : WMon r p d hp b) : Cyc r d k →ₗ[ℤ] Cyc r d k where
  toFun f := ⟨fun z => sg g * f.1 (mv g⁻¹ z), fun i z => by
    rw [← Finset.mul_sum]
    simp only [mv_update]
    have : ∑ c : Lab k r, f.1 (Function.update (mv g⁻¹ z) (pm g⁻¹ i) (c.1, ph g⁻¹ (pm g⁻¹ i) + c.2)) =
        ∑ c : Lab k r, f.1 (Function.update (mv g⁻¹ z) (pm g⁻¹ i) c) :=
      Fintype.sum_equiv ((Equiv.refl (Fin k)).prodCongr (Equiv.addLeft (ph g⁻¹ (pm g⁻¹ i)))) _ _ (fun c => rfl)
    rw [this, f.2, mul_zero]⟩
  map_add' f f' := Subtype.ext (funext fun z => mul_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun z => by
    change sg g * (c * f.1 _) = c * (sg g * f.1 _); ring)

variable (r p d k hp b) in
/-- The representation of `N` on the lattice. -/
def rho [NeZero r] : WMon r p d hp b →* Module.End ℤ (Cyc r d k) where
  toFun g := act g
  map_one' := by
    ext f z; change sg 1 * f.1 (mv 1⁻¹ z) = f.1 z
    rw [sg_one, one_mul, inv_one, mv_one]
  map_mul' g h := by
    ext f z; change sg (g * h) * f.1 (mv (g * h)⁻¹ z) = sg g * (sg h * f.1 (mv h⁻¹ (mv g⁻¹ z)))
    rw [sg_mul, mul_inv_rev, mv_mul, mul_assoc]

def KLat (r p d k : ℕ) (_hp : p ∣ r) (_b : Fin d → ℤ) [NeZero r] : Type := Cyc r d k

instance [NeZero r] : AddCommGroup (KLat r p d k hp b) := inferInstanceAs (AddCommGroup (Cyc r d k))

instance [NeZero r] : Module.Finite ℤ (KLat r p d k hp b) := inferInstanceAs (Module.Finite ℤ (Cyc r d k))

instance [NeZero r] : Module.Free ℤ (KLat r p d k hp b) := inferInstanceAs (Module.Free ℤ (Cyc r d k))

noncomputable instance [NeZero r] : Module ℤ[WMon r p d hp b] (KLat r p d k hp b) :=
  Module.compHom (Cyc r d k) (MonoidAlgebra.lift ℤ (Module.End ℤ (Cyc r d k)) (WMon r p d hp b) (rho r p d k hp b)).toRingHom

end Lattice

end N3ID

open Finset Equiv

open scoped MonoidAlgebra

open Finset Equiv

open scoped MonoidAlgebra

open Finset Equiv

open scoped MonoidAlgebra

namespace N3ID

open N3CANC

set_option linter.unusedSectionVars false

section Signed

variable {N : Type} [Group N] (χ : N →* ℤˣ) (Ω : Type) [MulAction N Ω]

/-- The representation on the functions on `Ω`, twisted by the character `χ`. -/
def sgnRep : N →* Module.End ℤ (Ω → ℤ) where
  toFun g := { toFun := fun f ω => (χ g : ℤ) * f (g⁻¹ • ω)
               map_add' := fun f f' => funext fun ω => mul_add _ _ _
               map_smul' := fun c f => funext fun ω => by
                change (χ g : ℤ) * (c * f _) = c * ((χ g : ℤ) * f _); ring }
  map_one' := by ext f ω; change ((χ 1 : ℤˣ) : ℤ) * f ((1 : N)⁻¹ • ω) = f ω; rw [map_one, inv_one, one_smul]; exact one_mul _
  map_mul' g h := by
    ext f ω; change ((χ (g * h) : ℤˣ) : ℤ) * f ((g * h)⁻¹ • ω) = (χ g : ℤ) * ((χ h : ℤ) * f (h⁻¹ • g⁻¹ • ω))
    rw [map_mul, mul_inv_rev, mul_smul, Units.val_mul, mul_assoc]

/-- **The lattice `χ ⊗ ℤ[Ω]`** of a finite `N`-set `Ω`. -/
def SLat (_χ : N →* ℤˣ) (Ω : Type) [MulAction N Ω] : Type := Ω → ℤ

instance : AddCommGroup (SLat χ Ω) := inferInstanceAs (AddCommGroup (Ω → ℤ))

noncomputable instance : Module ℤ[N] (SLat χ Ω) := Module.compHom (Ω → ℤ) (MonoidAlgebra.lift ℤ (Module.End ℤ (Ω → ℤ)) N (sgnRep χ Ω)).toRingHom

variable [Fintype N]

end Signed

end N3ID
