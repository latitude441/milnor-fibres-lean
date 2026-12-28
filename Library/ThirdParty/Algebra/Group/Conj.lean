/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Group/Conj.lean). -/

public section

namespace TauCeti

variable {G : Type*} [Group G]

/-- Conjugacy is inherited by inverses in both directions.
Not `@[simp]`: Mathlib's `isConj_iff` is itself `simp`, so the left-hand side simplifies to
`∃ c, c * x⁻¹ * c⁻¹ = y⁻¹` and the simp normal form linter rejects the pair. -/
theorem isConj_inv_iff {x y : G} : IsConj x⁻¹ y⁻¹ ↔ IsConj x y := by
  simp only [IsConj, SemiconjBy.inv_right_iff]

/-- **Inversion of conjugacy classes.** Inversion of the group respects conjugacy, so it descends
to the conjugacy classes; there it is an involution, because it is one on the group. -/
instance instInvolutiveInvConjClasses : InvolutiveInv (ConjClasses G) where
  inv := Quotient.lift (fun g => ConjClasses.mk g⁻¹) fun _ _ h =>
    ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_inv_iff.mpr h)
  inv_inv C := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    exact congrArg ConjClasses.mk (inv_inv g)

end TauCeti

namespace ConjClasses

variable {G : Type*} [Group G]

/-- The inverse of the conjugacy class of `g` is the conjugacy class of `g⁻¹`. -/
@[simp]
theorem inv_mk (g : G) : (ConjClasses.mk g)⁻¹ = ConjClasses.mk g⁻¹ :=
  (rfl)

/-- The class of the identity is its own inverse. -/
@[simp]
theorem inv_one : (1 : ConjClasses G)⁻¹ = 1 := by
  rw [one_eq_mk_one, inv_mk, _root_.inv_one]

/-- An element lies in the inverse of a conjugacy class exactly when its inverse lies in the
class. -/
@[simp]
theorem mem_carrier_inv_iff {C : ConjClasses G} {x : G} :
    x ∈ (C⁻¹).carrier ↔ x⁻¹ ∈ C.carrier := by
  rw [mem_carrier_iff_mk_eq, mem_carrier_iff_mk_eq, ← inv_mk, inv_eq_iff_eq_inv]

/-- **A conjugacy class and its inverse have the same size**, inversion of the group restricting to
a bijection between them.
This is the `Set.ncard` form, which is the simp normal form: Mathlib's `Nat.card_coe_set_eq` is
itself `simp`. See `ConjClasses.card_carrier_inv` for the `Nat.card` form. -/
@[simp]
theorem ncard_carrier_inv (C : ConjClasses G) :
    Set.ncard (C⁻¹).carrier = Set.ncard C.carrier :=
  Nat.card_congr ((Equiv.inv G).subtypeEquiv fun _ => mem_carrier_inv_iff)

/-- **The conjugacy class of a central element is a single point**: nothing moves it. -/
@[simp]
theorem ncard_carrier_mk_of_mem_center {M : Type*} [Monoid M] {g : M}
    (hg : g ∈ Submonoid.center M) : (ConjClasses.mk g).carrier.ncard = 1 := by
  refine Set.ncard_eq_one.mpr ⟨g, Set.eq_singleton_iff_unique_mem.mpr ⟨mem_carrier_mk, ?_⟩⟩
  intro x hx
  exact (mk_eq_mk_iff_isConj.mp (mem_carrier_iff_mk_eq.mp hx)).eq_of_right_mem_center hg

/-- **The size of a conjugacy class as a `Finset` cardinality**: the members of the class of `g`
are the elements of the monoid whose class is that of `g`, so in a finite monoid with decidable
equality the class size is a count that can be evaluated. -/
@[simp]
theorem ncard_carrier_mk_eq_card_filter {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (g : M) :
    (ConjClasses.mk g).carrier.ncard =
      {x ∈ (Finset.univ : Finset M) | ConjClasses.mk x = ConjClasses.mk g}.card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [mem_carrier_iff_mk_eq]

end ConjClasses

namespace TauCeti

variable {G : Type*} [Group G]

/-- **A real conjugacy class**: one containing an element conjugate to its own inverse. -/
def IsRealClass (C : ConjClasses G) : Prop :=
  ∃ g : G, ConjClasses.mk g = C ∧ IsConj g g⁻¹

/-- **A class is real exactly when inversion fixes it.** -/
@[simp]
theorem isRealClass_iff_inv_eq {C : ConjClasses G} : IsRealClass C ↔ C⁻¹ = C := by
  constructor
  · rintro ⟨g, rfl, hg⟩
    rw [ConjClasses.inv_mk, ConjClasses.mk_eq_mk_iff_isConj]
    exact hg.symm
  · intro h
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    rw [ConjClasses.inv_mk, ConjClasses.mk_eq_mk_iff_isConj] at h
    exact ⟨g, rfl, h.symm⟩

end TauCeti

namespace ConjClasses

variable {M : Type*} [Monoid M]

/-- **The `j`-th power of a conjugacy class.** Powering respects conjugacy (`IsConj.pow`), so it
descends to the conjugacy classes of a monoid: `C.pow j` is the class of the `j`-th powers of the
members of `C`. The `Pow` instance below spells it `C ^ j`, which is the form every lemma here
is stated in. -/
def pow (C : ConjClasses M) (j : ℕ) : ConjClasses M :=
  Quotient.map (· ^ j) (fun _ _ h ↦ IsConj.pow j h) C

instance instPowNat : Pow (ConjClasses M) ℕ :=
  ⟨pow⟩

/-- The `j`-th power of the class of `a` is the class of `a ^ j`. -/
@[simp]
theorem mk_pow (a : M) (j : ℕ) : ConjClasses.mk a ^ j = ConjClasses.mk (a ^ j) := by
  change pow (ConjClasses.mk a) j = ConjClasses.mk (a ^ j)
  rw [pow]
  exact Quotient.map_mk _ _ _

/-- An element lies in `C ^ j` exactly when it is a `j`-th power of a member of `C`. -/
@[simp]
theorem mem_pow_iff {C : ConjClasses M} {τ : M} {j : ℕ} :
    τ ∈ (C ^ j).carrier ↔ ∃ σ ∈ C.carrier, σ ^ j = τ := by
  obtain ⟨a, rfl⟩ := exists_rep C
  simp only [mk_pow, mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj]
  refine ⟨fun h ↦ ?_, fun ⟨σ, ⟨c, hc⟩, hσ⟩ ↦ hσ ▸ ⟨c, hc.pow_right j⟩⟩
  obtain ⟨c, hc⟩ := h.symm
  exact ⟨c * a * ↑c⁻¹, IsConj.symm ⟨c, Units.mk_semiconjBy c a⟩,
    by rw [Units.conj_pow, hc.eq, Units.mul_inv_cancel_right]⟩

/-- The zeroth power of any conjugacy class is the class of `1`. -/
@[simp]
theorem pow_zero (C : ConjClasses M) : C ^ 0 = 1 := by
  obtain ⟨a, rfl⟩ := exists_rep C
  rw [mk_pow, _root_.pow_zero, ← one_eq_mk_one]

/-- The first power of a conjugacy class is the class itself. -/
@[simp]
theorem pow_one (C : ConjClasses M) : C ^ 1 = C := by
  obtain ⟨a, rfl⟩ := exists_rep C
  rw [mk_pow, _root_.pow_one]

/-- Iterated powers compose: raising `C ^ i` to the `j`-th power gives `C ^ (i * j)`. Tagged
`@[simp]` because the single power is the normal form: it rewrites towards `C ^ (i * j)`, which
is the direction the rest of this API (`pow_zero`, `pow_one`, `mk_pow`) already normalises to.
Note this is the mirror image of Mathlib's root-level `pow_mul`, which orients the equation the
other way for monoid elements. -/
@[simp]
theorem pow_mul (C : ConjClasses M) (i j : ℕ) : (C ^ i) ^ j = C ^ (i * j) := by
  obtain ⟨a, rfl⟩ := exists_rep C
  rw [mk_pow, mk_pow, mk_pow, _root_.pow_mul]

/-- The image of the class of `a` under `ConjClasses.map f` is the class of `f a`. -/
@[simp]
theorem map_mk {N : Type*} [Monoid N] (f : M →* N) (a : M) :
    map f (ConjClasses.mk a) = ConjClasses.mk (f a) := rfl

end ConjClasses

namespace MulEquiv

variable {M N P : Type*} [Monoid M] [Monoid N] [Monoid P]

/-- A multiplicative equivalence induces an equivalence of conjugacy classes. -/
def conjClassesEquiv (e : M ≃* N) : ConjClasses M ≃ ConjClasses N where
  toFun := ConjClasses.map e.toMonoidHom
  invFun := ConjClasses.map e.symm.toMonoidHom
  left_inv C := by
    obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C
    simp
  right_inv C := by
    obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C
    simp

/-- The equivalence on conjugacy classes sends the class of a representative to the class of its
image. -/
@[simp]
theorem conjClassesEquiv_mk (e : M ≃* N) (a : M) :
    e.conjClassesEquiv (ConjClasses.mk a) = ConjClasses.mk (e a) :=
  ConjClasses.map_mk e.toMonoidHom a

/-- Equivalences on conjugacy classes respect composition of multiplicative equivalences. -/
@[simp]
theorem conjClassesEquiv_trans (e : M ≃* N) (f : N ≃* P) :
    (e.trans f).conjClassesEquiv = e.conjClassesEquiv.trans f.conjClassesEquiv := by
  ext C
  obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C
  simp

/-- The equivalence on conjugacy classes induced by an inverse multiplicative equivalence is the
inverse equivalence. -/
@[simp]
theorem conjClassesEquiv_symm (e : M ≃* N) :
    e.symm.conjClassesEquiv = e.conjClassesEquiv.symm := by
  ext C
  rfl

/-- The inverse equivalence on conjugacy classes maps a representative by the inverse
multiplicative equivalence. -/
@[simp]
theorem conjClassesEquiv_symm_mk (e : M ≃* N) (b : N) :
    e.conjClassesEquiv.symm (ConjClasses.mk b) = ConjClasses.mk (e.symm b) := by
  rw [← conjClassesEquiv_symm, conjClassesEquiv_mk]

/-- The identity multiplicative equivalence induces the identity on conjugacy classes. -/
@[simp]
theorem conjClassesEquiv_refl :
    (refl M).conjClassesEquiv = Equiv.refl (ConjClasses M) := by
  ext C
  obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C
  simp

end MulEquiv

namespace ConjClasses

variable {M : Type*} [Monoid M]

/-- Powering a conjugacy class is natural in the monoid. -/
@[simp]
theorem map_pow {N : Type*} [Monoid N] (f : M →* N) (C : ConjClasses M) (j : ℕ) :
    map f (C ^ j) = map f C ^ j := by
  obtain ⟨a, rfl⟩ := exists_rep C
  rw [mk_pow, map_mk, map_mk, mk_pow, _root_.map_pow]

end ConjClasses

namespace MulEquiv

variable {M N : Type*} [Monoid M] [Monoid N]

/-- An equivalence induced on conjugacy classes commutes with powers. -/
@[simp]
theorem conjClassesEquiv_pow (e : M ≃* N) (C : ConjClasses M) (j : ℕ) :
    e.conjClassesEquiv (C ^ j) = e.conjClassesEquiv C ^ j :=
  ConjClasses.map_pow e.toMonoidHom C j

/-- An equivalence induced on conjugacy classes of groups commutes with inversion. -/
@[simp]
theorem conjClassesEquiv_inv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (C : ConjClasses G) : e.conjClassesEquiv C⁻¹ = (e.conjClassesEquiv C)⁻¹ := by
  obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C
  simp

end MulEquiv

namespace TauCeti

variable {G : Type*}

section Monoid

variable [Monoid G]

/-- An automorphism acts on conjugacy classes by mapping representatives. -/
instance instMulActionMulAutConjClasses : MulAction (MulAut G) (ConjClasses G) where
  smul φ c := ConjClasses.map φ.toMonoidHom c
  one_smul c := by
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    change ConjClasses.map (1 : MulAut G).toMonoidHom (ConjClasses.mk x) =
      ConjClasses.mk x
    rw [ConjClasses.map_mk]
    simp
  mul_smul φ ψ c := by
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    change ConjClasses.map (φ * ψ).toMonoidHom (ConjClasses.mk x) =
      ConjClasses.map φ.toMonoidHom
        (ConjClasses.map ψ.toMonoidHom (ConjClasses.mk x))
    simp only [ConjClasses.map_mk]
    exact congrArg ConjClasses.mk (MulAut.mul_apply G φ ψ x)

end Monoid

end TauCeti

namespace MulAut

variable {G : Type*}

section Monoid

variable [Monoid G]

/-- The automorphism action is computed on representatives. -/
@[simp]
theorem smul_conjClasses_mk (φ : MulAut G) (x : G) :
    φ • ConjClasses.mk x = ConjClasses.mk (φ x) :=
  ConjClasses.map_mk _ x

/-- The equivalence on conjugacy classes induced by an automorphism agrees with the existing
automorphism action. -/
theorem conjClassesEquiv_apply (φ : MulAut G) (C : ConjClasses G) :
    φ.conjClassesEquiv C = φ • C := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep C
  rw [MulEquiv.conjClassesEquiv_mk, smul_conjClasses_mk]

/-- Automorphisms commute with powering conjugacy classes. -/
@[simp]
theorem smul_conjClasses_pow (φ : MulAut G) (c : ConjClasses G) (n : ℕ) :
    φ • (c ^ n) = (φ • c) ^ n :=
  ConjClasses.map_pow φ.toMonoidHom c n

end Monoid

variable [Group G]

/-- Automorphisms commute with inversion of conjugacy classes. -/
@[simp]
theorem smul_conjClasses_inv (φ : MulAut G) (c : ConjClasses G) :
    φ • c⁻¹ = (φ • c)⁻¹ := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
  simp only [ConjClasses.inv_mk, smul_conjClasses_mk, map_inv]

end MulAut

namespace TauCeti

variable {G : Type*} [Group G]

/-- Inner automorphisms fix every conjugacy class. -/
@[simp]
theorem mulAut_conj_smul_conjClasses (g : G) (c : ConjClasses G) :
    MulAut.conj g • c = c := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
  rw [MulAut.smul_conjClasses_mk]
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr
    (isConj_iff.mpr ⟨g, (MulAut.conj_apply g x).symm⟩)).symm

end TauCeti
