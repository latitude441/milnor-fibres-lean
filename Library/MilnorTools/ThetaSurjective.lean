/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step36.Cryst
public import Mathlib
public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.EqOfClusterPairings
public import Library.MilnorTools.ProdOtherColourFundW
public import Library.MilnorTools.NegSimpleCoord
public import Library.MilnorTools.PropositionOfAir

@[expose] public section

/-!
# Reflection functors for a bipartite species, and one indecomposable module for each positive root

HAND PROOF. A species has a field at each vertex and a bimodule for each arrow, and each arrow goes from the colour `false` to the colour `true`. A module is written as an additive group with an action of the vertex algebra `D` and an action of the arrows `A` (`Act`).
(1) Sink reflection (`Plus`): keep the part at the sources, and replace the part at the sinks by the kernel of the collected incoming map. Source reflection (`Minus`): use the cokernel of the curried arrow map. A dual basis of `A` over `D` (from the trace form of a finite field extension, `field_dual`, `pi_dual`) turns the arrows around.
(2) If the incoming map is onto, `Minus (Plus X) ≅ X`; if the curried map is one to one, `Plus (Minus X') ≅ X'` (`G1_minus_plus`, `G1_plus_minus`). The comparison maps are written down, and `theta_surjective`, `psi_injective` and the like are checked on elements. The maps are natural.
(3) So the reflections keep indecomposable modules (`indec_plus`, `indec_minus`). The sink reflection is exact on the class of (2), so the source reflection keeps rigid modules, that is, modules with only split self-extensions (`rigid_minus`). (4) As `D` is semisimple, an indecomposable module outside the class of (2) lives on the reflected colour and has zero arrows, so it is a simple module at one vertex (`split_sink`, `split_source`, `simple_unique`).
(5) Count the elements: the sizes of the parts at a sink before and after the reflection multiply to a product over the arrows into this sink (`card_plus_sink`). So the scaled dimension vector is changed by the product of the reflections of one colour (`refl_true`, `refl_false`).
(6) Termination: the orbit sum of the Coxeter element is 0, so a nonzero vector with coordinates `≥ 0` gets a negative coordinate after finitely many alternating steps (`stops_of_nonneg`). (7) So each finite indecomposable module comes from a simple module by source reflections, and its vector is a positive root up to a scale (`Roots.classify`).
Each positive root occurs (`Roots.realize`), and two modules with the same root are isomorphic (`Roots.iso_of_vec`). (8) `family` collects this: one finite, indecomposable, rigid module for each positive root, and each finite indecomposable module is isomorphic to one of them. The file also shows that the algebra is hereditary (`hered`) and gives its simple modules, and it treats rank one directly.

FIDELITY. This is a support file. It states no printed result of the paper. The species and its scales `t_i` with `t_i² = d_i` are given data here, with the identity between the Euler form and the geometric form as a hypothesis.
-/

namespace F36.Cryst
end F36.Cryst

namespace P6V
end P6V

set_option autoImplicit false

namespace FAMIN

variable {D A : Type} [CommRing D] [CommRing A]

/-- An action of the species algebra with target-side map `lam` and source-side map `rho` on an additive group. -/
structure Act (lam rho : D →+* A) (X : Type) [AddCommGroup X] where
  d : D → X → X
  a : A → X → X
  d_add : ∀ c x y, d c (x + y) = d c x + d c y
  d_addl : ∀ c c' x, d (c + c') x = d c x + d c' x
  d_one : ∀ x, d 1 x = x
  d_mul : ∀ c c' x, d (c * c') x = d c (d c' x)
  a_add : ∀ z x y, a z (x + y) = a z x + a z y
  a_addl : ∀ z z' x, a (z + z') x = a z x + a z' x
  tgt : ∀ c z x, a (lam c * z) x = d c (a z x)
  src : ∀ c z x, a (rho c * z) x = a z (d c x)
  sq : ∀ z z' x, a z (a z' x) = 0

/-- The colour idempotent: `w` is the sum of the vertex idempotents of the sources. -/
structure Bip (lam rho : D →+* A) where
  w : D
  idem : w * w = w
  hr : rho w = 1
  hl : lam w = 0

/-- A dual basis for the pairing `(a, b) ↦ l (a * b)` over the source side. -/
structure Dual (rho : D →+* A) where
  n : ℕ
  u : Fin n → A
  v : Fin n → A
  l : A →+ D
  lin : ∀ c z, l (rho c * z) = c * l z
  exp1 : ∀ z, ∑ i, rho (l (z * v i)) * u i = z
  exp2 : ∀ z, ∑ i, rho (l (u i * z)) * v i = z

variable {lam rho : D →+* A} {X : Type} [AddCommGroup X] {X' : Type} [AddCommGroup X']

namespace Act

variable (α : Act lam rho X)

def dHom (c : D) : X →+ X := AddMonoidHom.mk' (α.d c) (α.d_add c)

def aHom (z : A) : X →+ X := AddMonoidHom.mk' (α.a z) (α.a_add z)

def aHomL (x : X) : A →+ X := AddMonoidHom.mk' (fun z => α.a z x) (fun z z' => α.a_addl z z' x)

def dHomL (x : X) : D →+ X := AddMonoidHom.mk' (fun c => α.d c x) (fun c c' => α.d_addl c c' x)

theorem d_zero (c : D) : α.d c 0 = 0 := map_zero (α.dHom c)

theorem a_zero (z : A) : α.a z 0 = 0 := map_zero (α.aHom z)

theorem a_zerol (x : X) : α.a 0 x = 0 := map_zero (α.aHomL x)

theorem d_zerol (x : X) : α.d 0 x = 0 := map_zero (α.dHomL x)

theorem d_neg (c : D) (x : X) : α.d c (-x) = -α.d c x := map_neg (α.dHom c) x

theorem a_neg (z : A) (x : X) : α.a z (-x) = -α.a z x := map_neg (α.aHom z) x

theorem d_sub (c : D) (x y : X) : α.d c (x - y) = α.d c x - α.d c y := map_sub (α.dHom c) x y

theorem a_sum {ι : Type} (s : Finset ι) (z : A) (x : ι → X) :
    α.a z (∑ i ∈ s, x i) = ∑ i ∈ s, α.a z (x i) := map_sum (α.aHom z) x s

theorem d_sum {ι : Type} (s : Finset ι) (c : D) (x : ι → X) :
    α.d c (∑ i ∈ s, x i) = ∑ i ∈ s, α.d c (x i) := map_sum (α.dHom c) x s

theorem a_suml {ι : Type} (s : Finset ι) (z : ι → A) (x : X) :
    α.a (∑ i ∈ s, z i) x = ∑ i ∈ s, α.a (z i) x := map_sum (α.aHomL x) z s

end Act

/-- The Casimir element of the dual basis commutes with the arrows. -/
theorem cas_inv (δ : Dual rho) (α : Act lam rho X) (f : A →+ X)
    (hf : ∀ c z, f (rho c * z) = α.d c (f z)) (b : A) :
    ∑ i, α.a (δ.u i) (f (b * δ.v i)) = ∑ i, α.a (b * δ.u i) (f (δ.v i)) := by
  have h1 : ∀ i, f (b * δ.v i) = ∑ j, α.d (δ.l (δ.u j * (b * δ.v i))) (f (δ.v j)) := by
    intro i
    have e := congrArg f (δ.exp2 (b * δ.v i))
    rw [← e, map_sum]
    exact Finset.sum_congr rfl fun j _ => hf _ _
  have h2 : ∀ j, ∑ i, α.a (rho (δ.l (δ.u j * (b * δ.v i))) * δ.u i) (f (δ.v j)) =
      α.a (b * δ.u j) (f (δ.v j)) := by
    intro j
    have e : ∑ i, rho (δ.l (δ.u j * (b * δ.v i))) * δ.u i = b * δ.u j := by
      have e' := δ.exp1 (δ.u j * b)
      simp only [mul_assoc] at e'
      rw [e', mul_comm]
    exact (α.a_suml _ _ _).symm.trans (congrArg (fun t => α.a t (f (δ.v j))) e)
  calc ∑ i, α.a (δ.u i) (f (b * δ.v i))
      = ∑ i, ∑ j, α.a (rho (δ.l (δ.u j * (b * δ.v i))) * δ.u i) (f (δ.v j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h1 i, α.a_sum]
        exact Finset.sum_congr rfl fun j _ => (α.src _ _ _).symm
    _ = ∑ j, ∑ i, α.a (rho (δ.l (δ.u j * (b * δ.v i))) * δ.u i) (f (δ.v j)) := Finset.sum_comm
    _ = ∑ j, α.a (b * δ.u j) (f (δ.v j)) := Finset.sum_congr rfl fun j _ => h2 j

/-- The carrier of the sink reflection: the source part of `X` and the kernel of the collected incoming map. -/
def Plus (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) : AddSubgroup (X × (A →+ X)) where
  carrier := {p | α.d β.w p.1 = p.1 ∧ (∀ c z, p.2 (rho c * z) = α.d c (p.2 z)) ∧
    ∑ i, α.a (δ.u i) (p.2 (δ.v i)) = 0}
  zero_mem' := ⟨α.d_zero _, fun c _ => (α.d_zero c).symm, Finset.sum_eq_zero fun _ _ => α.a_zero _⟩
  add_mem' := by
    rintro p q ⟨hp1, hp2, hp3⟩ ⟨hq1, hq2, hq3⟩
    refine ⟨?_, ?_, ?_⟩
    · show α.d β.w (p.1 + q.1) = p.1 + q.1
      rw [α.d_add, hp1, hq1]
    · intro c z
      show p.2 (rho c * z) + q.2 (rho c * z) = α.d c (p.2 z + q.2 z)
      rw [α.d_add, hp2, hq2]
    · show ∑ i, α.a (δ.u i) (p.2 (δ.v i) + q.2 (δ.v i)) = 0
      simp only [α.a_add, Finset.sum_add_distrib, hp3, hq3, add_zero]
  neg_mem' := by
    rintro p ⟨hp1, hp2, hp3⟩
    refine ⟨?_, ?_, ?_⟩
    · show α.d β.w (-p.1) = -p.1
      rw [α.d_neg, hp1]
    · intro c z
      show -(p.2 (rho c * z)) = α.d c (-(p.2 z))
      rw [α.d_neg, hp2]
    · show ∑ i, α.a (δ.u i) (-(p.2 (δ.v i))) = 0
      simp only [α.a_neg, Finset.sum_neg_distrib, hp3, neg_zero]

theorem mem_Plus {β : Bip lam rho} {δ : Dual rho} {α : Act lam rho X} {p : X × (A →+ X)} :
    p ∈ Plus β δ α ↔ (α.d β.w p.1 = p.1 ∧ (∀ c z, p.2 (rho c * z) = α.d c (p.2 z)) ∧
      ∑ i, α.a (δ.u i) (p.2 (δ.v i)) = 0) := Iff.rfl

/-- The sink reflection: an action of the reversed species on `Plus`. -/
def plusAct (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) : Act rho lam (Plus β δ α) where
  d c p := ⟨(α.d c p.1.1, p.1.2.comp (AddMonoidHom.mulLeft (lam c))), by
    obtain ⟨h1, h2, h3⟩ := mem_Plus.1 p.2
    refine mem_Plus.2 ⟨?_, ?_, ?_⟩
    · show α.d β.w (α.d c p.1.1) = α.d c p.1.1
      rw [← α.d_mul, mul_comm, α.d_mul, h1]
    · intro c' z
      show p.1.2 (lam c * (rho c' * z)) = α.d c' (p.1.2 (lam c * z))
      rw [← h2, mul_left_comm]
    · show ∑ i, α.a (δ.u i) (p.1.2 (lam c * δ.v i)) = 0
      have e : ∑ i, α.a (lam c * δ.u i) (p.1.2 (δ.v i)) =
          α.d c (∑ i, α.a (δ.u i) (p.1.2 (δ.v i))) := by
        rw [α.d_sum]
        exact Finset.sum_congr rfl fun i _ => α.tgt _ _ _
      rw [cas_inv δ α p.1.2 h2 (lam c), e, h3, α.d_zero]⟩
  a z p := ⟨(p.1.2 z, 0), by
    obtain ⟨_, h2, _⟩ := mem_Plus.1 p.2
    refine mem_Plus.2 ⟨?_, fun c' _ => (α.d_zero c').symm, Finset.sum_eq_zero fun _ _ => α.a_zero _⟩
    show α.d β.w (p.1.2 z) = p.1.2 z
    rw [← h2, β.hr, one_mul]⟩
  d_add c p q := Subtype.ext (Prod.ext (α.d_add c p.1.1 q.1.1) (AddMonoidHom.ext fun _ => rfl))
  d_addl c c' p := Subtype.ext (Prod.ext (α.d_addl c c' p.1.1) (AddMonoidHom.ext fun z => by
    show p.1.2 (lam (c + c') * z) = p.1.2 (lam c * z) + p.1.2 (lam c' * z)
    rw [map_add, add_mul, map_add]))
  d_one p := Subtype.ext (Prod.ext (α.d_one p.1.1) (AddMonoidHom.ext fun z => by
    show p.1.2 (lam 1 * z) = p.1.2 z
    rw [map_one, one_mul]))
  d_mul c c' p := Subtype.ext (Prod.ext (α.d_mul c c' p.1.1) (AddMonoidHom.ext fun z => by
    show p.1.2 (lam (c * c') * z) = p.1.2 (lam c' * (lam c * z))
    rw [map_mul lam c c', mul_comm (lam c) (lam c'), mul_assoc]))
  a_add z p q := Subtype.ext (Prod.ext rfl (add_zero 0).symm)
  a_addl z z' p := Subtype.ext (Prod.ext (map_add p.1.2 z z') (add_zero 0).symm)
  tgt c z p := Subtype.ext (Prod.ext ((mem_Plus.1 p.2).2.1 c z) (AddMonoidHom.ext fun _ => rfl))
  src c z p := Subtype.ext (Prod.ext rfl rfl)
  sq z z' p := Subtype.ext (Prod.ext rfl rfl)

/-- `α'` (an action of the reversed species on `X'`) is a sink reflection of `α`: the source parts are identified and
`0 → (sink part of X') → Hom(A, source part of X) → (sink part of X) → 0` is exact. -/
structure Refl (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) (α' : Act rho lam X') where
  p : X →+ X'
  p' : X' →+ X
  p'p : ∀ x, p' (p x) = α.d β.w x
  pp' : ∀ y, p (p' y) = α'.d β.w y
  pd : ∀ c x, p (α.d c x) = α'.d c (p x)
  p'd : ∀ c y, p' (α'.d c y) = α.d c (p' y)
  pw : ∀ x, α'.d β.w (p x) = p x
  p'w : ∀ y, α.d β.w (p' y) = p' y
  inj : ∀ y, α'.d β.w y = 0 → (∀ z, α'.a z y = 0) → y = 0
  zero : ∀ y, ∑ i, α.a (δ.u i) (p' (α'.a (δ.v i) y)) = 0
  ex : ∀ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) → ∑ i, α.a (δ.u i) (g (δ.v i)) = 0 →
    ∃ y, α'.d β.w y = 0 ∧ ∀ z, p' (α'.a z y) = g z
  onto : ∀ x, α.d β.w x = 0 → ∃ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) ∧
    ∑ i, α.a (δ.u i) (g (δ.v i)) = x

variable {β : Bip lam rho} {δ : Dual rho} {α : Act lam rho X} {α' : Act rho lam X'}

/-- The comparison map of a sink reflection with the kernel construction. -/
def theta (R : Refl β δ α α') : X' →+ Plus β δ α :=
  AddMonoidHom.mk' (fun y => ⟨(R.p' y, R.p'.comp (α'.aHomL y)), mem_Plus.2 ⟨R.p'w y, fun c z => by
      show R.p' (α'.a (rho c * z) y) = α.d c (R.p' (α'.a z y))
      rw [α'.tgt, R.p'd], R.zero y⟩⟩)
    (fun y y' => Subtype.ext (Prod.ext (map_add R.p' y y') (AddMonoidHom.ext fun z => by
      show R.p' (α'.a z (y + y')) = R.p' (α'.a z y) + R.p' (α'.a z y')
      rw [α'.a_add, map_add])))

theorem theta_d (R : Refl β δ α α') (c : D) (y : X') :
    theta R (α'.d c y) = (plusAct β δ α).d c (theta R y) :=
  Subtype.ext (Prod.ext (R.p'd c y) (AddMonoidHom.ext fun z => by
    show R.p' (α'.a z (α'.d c y)) = R.p' (α'.a (lam c * z) y)
    rw [α'.src]))

theorem theta_a (R : Refl β δ α α') (z : A) (y : X') :
    theta R (α'.a z y) = (plusAct β δ α).a z (theta R y) :=
  Subtype.ext (Prod.ext rfl (AddMonoidHom.ext fun z' => by
    show R.p' (α'.a z' (α'.a z y)) = 0
    rw [α'.sq, map_zero]))

theorem theta_injective (R : Refl β δ α α') : Function.Injective (theta R) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h1 : R.p' y = 0 := congrArg (fun q : Plus β δ α => q.1.1) hy
  have h2 : ∀ z, R.p' (α'.a z y) = 0 := fun z => congrArg (fun q : Plus β δ α => q.1.2 z) hy
  apply R.inj y
  · rw [← R.pp', h1, map_zero]
  · intro z
    have e : α'.a z y = α'.d β.w (α'.a z y) := by
      rw [← α'.tgt, β.hr, one_mul]
    rw [e, ← R.pp', h2, map_zero]

theorem theta_surjective (R : Refl β δ α α') : Function.Surjective (theta R) := by
  rintro ⟨⟨x, g⟩, hq⟩
  obtain ⟨h1, h2, h3⟩ := mem_Plus.1 hq
  obtain ⟨y0, hy0, hg⟩ := R.ex g h2 h3
  refine ⟨R.p x + y0, Subtype.ext (Prod.ext ?_ (AddMonoidHom.ext fun z => ?_))⟩
  · show R.p' (R.p x + y0) = x
    have e0 : R.p' y0 = 0 := by rw [← R.p'w, ← R.p'd, hy0, map_zero]
    rw [map_add, R.p'p, e0, add_zero]
    exact h1
  · show R.p' (α'.a z (R.p x + y0)) = g z
    have e1 : α'.a z (R.p x) = 0 := by
      rw [← R.pw, ← α'.src, β.hl, zero_mul, α'.a_zerol]
    rw [α'.a_add, e1, zero_add, hg]

/-- The kernel construction is a sink reflection as soon as the collected incoming map is onto. -/
def reflPlus (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X)
    (h : ∀ x, α.d β.w x = 0 → ∃ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) ∧
      ∑ i, α.a (δ.u i) (g (δ.v i)) = x) : Refl β δ α (plusAct β δ α) where
  p := AddMonoidHom.mk' (fun x => ⟨(α.d β.w x, 0), mem_Plus.2 ⟨by
      show α.d β.w (α.d β.w x) = α.d β.w x
      rw [← α.d_mul, β.idem], fun c _ => (α.d_zero c).symm,
      Finset.sum_eq_zero fun _ _ => α.a_zero _⟩⟩)
    (fun x y => Subtype.ext (Prod.ext (α.d_add _ x y) (add_zero 0).symm))
  p' := (AddMonoidHom.fst X (A →+ X)).comp (Plus β δ α).subtype
  p'p _ := rfl
  pp' y := Subtype.ext (Prod.ext rfl (AddMonoidHom.ext fun z => by
    show (0 : X) = y.1.2 (lam β.w * z)
    rw [β.hl, zero_mul, map_zero]))
  pd c x := Subtype.ext (Prod.ext (by
    show α.d β.w (α.d c x) = α.d c (α.d β.w x)
    rw [← α.d_mul, ← α.d_mul, mul_comm]) (AddMonoidHom.ext fun _ => rfl))
  p'd _ _ := rfl
  pw x := Subtype.ext (Prod.ext (by
    show α.d β.w (α.d β.w x) = α.d β.w x
    rw [← α.d_mul, β.idem]) (AddMonoidHom.ext fun _ => rfl))
  p'w y := (mem_Plus.1 y.2).1
  inj y hw ha := Subtype.ext (Prod.ext
    ((mem_Plus.1 y.2).1.symm.trans (congrArg (fun q : Plus β δ α => q.1.1) hw))
    (AddMonoidHom.ext fun z => congrArg (fun q : Plus β δ α => q.1.1) (ha z)))
  zero y := (mem_Plus.1 y.2).2.2
  ex g hg hq := ⟨⟨(0, g), mem_Plus.2 ⟨α.d_zero _, hg, hq⟩⟩,
    Subtype.ext (Prod.ext (α.d_zero _) (AddMonoidHom.ext fun z => by
      show g (lam β.w * z) = 0
      rw [β.hl, zero_mul, map_zero])), fun _ => rfl⟩
  onto := h

/-- Pairs (element of the kept part, source-side linear map). -/
def T (β : Bip lam rho) (α' : Act rho lam X') : AddSubgroup (X' × (A →+ X')) where
  carrier := {p | α'.d β.w p.1 = p.1 ∧ ∀ c z, p.2 (rho c * z) = α'.d c (p.2 z)}
  zero_mem' := ⟨α'.d_zero _, fun c _ => (α'.d_zero c).symm⟩
  add_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    refine ⟨?_, ?_⟩
    · show α'.d β.w (p.1 + q.1) = p.1 + q.1
      rw [α'.d_add, hp1, hq1]
    · intro c z
      show p.2 (rho c * z) + q.2 (rho c * z) = α'.d c (p.2 z + q.2 z)
      rw [α'.d_add, hp2, hq2]
  neg_mem' := by
    rintro p ⟨hp1, hp2⟩
    refine ⟨?_, ?_⟩
    · show α'.d β.w (-p.1) = -p.1
      rw [α'.d_neg, hp1]
    · intro c z
      show -(p.2 (rho c * z)) = α'.d c (-(p.2 z))
      rw [α'.d_neg, hp2]

theorem mem_T {β : Bip lam rho} {α' : Act rho lam X'} {p : X' × (A →+ X')} :
    p ∈ T β α' ↔ (α'.d β.w p.1 = p.1 ∧ ∀ c z, p.2 (rho c * z) = α'.d c (p.2 z)) := Iff.rfl

/-- The image of the curried arrow map. -/
def N (β : Bip lam rho) (α' : Act rho lam X') : AddSubgroup (T β α') where
  carrier := {p | p.1.1 = 0 ∧ ∃ y, ∀ z, p.1.2 z = α'.a z y}
  zero_mem' := ⟨rfl, 0, fun z => (α'.a_zero z).symm⟩
  add_mem' := by
    rintro p q ⟨hp1, y, hy⟩ ⟨hq1, y', hy'⟩
    refine ⟨?_, y + y', fun z => ?_⟩
    · show p.1.1 + q.1.1 = 0
      rw [hp1, hq1, add_zero]
    · show p.1.2 z + q.1.2 z = α'.a z (y + y')
      rw [α'.a_add, hy, hy']
  neg_mem' := by
    rintro p ⟨hp1, y, hy⟩
    refine ⟨?_, -y, fun z => ?_⟩
    · show -p.1.1 = 0
      rw [hp1, neg_zero]
    · show -(p.1.2 z) = α'.a z (-y)
      rw [α'.a_neg, hy]

theorem mem_N {β : Bip lam rho} {α' : Act rho lam X'} {p : T β α'} :
    p ∈ N β α' ↔ (p.1.1 = 0 ∧ ∃ y, ∀ z, p.1.2 z = α'.a z y) := Iff.rfl

/-- The carrier of the source reflection: kept part and cokernel of the curried arrow map. -/
abbrev Minus (β : Bip lam rho) (α' : Act rho lam X') : Type := T β α' ⧸ N β α'

def dT (β : Bip lam rho) (α' : Act rho lam X') (c : D) : T β α' →+ T β α' :=
  AddMonoidHom.mk' (fun p => ⟨(α'.d c p.1.1, p.1.2.comp (AddMonoidHom.mulLeft (lam c))), by
      obtain ⟨h1, h2⟩ := mem_T.1 p.2
      refine mem_T.2 ⟨?_, ?_⟩
      · show α'.d β.w (α'.d c p.1.1) = α'.d c p.1.1
        rw [← α'.d_mul, mul_comm, α'.d_mul, h1]
      · intro c' z
        show p.1.2 (lam c * (rho c' * z)) = α'.d c' (p.1.2 (lam c * z))
        rw [← h2, mul_left_comm]⟩)
    (fun p q => Subtype.ext (Prod.ext (α'.d_add c p.1.1 q.1.1) (AddMonoidHom.ext fun _ => rfl)))

def eta (δ : Dual rho) (α' : Act rho lam X') (z : A) (y : X') : A →+ X' :=
  (α'.dHomL y).comp (δ.l.comp (AddMonoidHom.mulLeft z))

theorem eta_apply (δ : Dual rho) (α' : Act rho lam X') (z z' : A) (y : X') :
    eta δ α' z y z' = α'.d (δ.l (z * z')) y := rfl

def aT (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (z : A) : T β α' →+ T β α' :=
  AddMonoidHom.mk' (fun p => ⟨(0, eta δ α' z p.1.1), mem_T.2 ⟨α'.d_zero _, fun c z' => by
      show eta δ α' z p.1.1 (rho c * z') = α'.d c (eta δ α' z p.1.1 z')
      rw [eta_apply, eta_apply, mul_left_comm, δ.lin, α'.d_mul]⟩⟩)
    (fun p q => Subtype.ext (Prod.ext (add_zero 0).symm (AddMonoidHom.ext fun z' => by
      show α'.d (δ.l (z * z')) (p.1.1 + q.1.1) =
        α'.d (δ.l (z * z')) p.1.1 + α'.d (δ.l (z * z')) q.1.1
      rw [α'.d_add])))

theorem dT_N (β : Bip lam rho) (α' : Act rho lam X') (c : D) :
    N β α' ≤ (N β α').comap (dT β α' c) := by
  intro p hp
  obtain ⟨h0, y, hy⟩ := mem_N.1 hp
  show dT β α' c p ∈ N β α'
  refine mem_N.2 ⟨?_, α'.d c y, fun z => ?_⟩
  · show α'.d c p.1.1 = 0
    rw [h0, α'.d_zero]
  · show p.1.2 (lam c * z) = α'.a z (α'.d c y)
    rw [hy, α'.src]

theorem aT_N (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (z : A) :
    N β α' ≤ (N β α').comap (aT β δ α' z) := by
  intro p hp
  obtain ⟨h0, -⟩ := mem_N.1 hp
  show aT β δ α' z p ∈ N β α'
  refine mem_N.2 ⟨rfl, 0, fun z' => ?_⟩
  show α'.d (δ.l (z * z')) p.1.1 = α'.a z' 0
  rw [h0, α'.d_zero, α'.a_zero]

theorem dT_addl (β : Bip lam rho) (α' : Act rho lam X') (c c' : D) (p : T β α') :
    dT β α' (c + c') p = dT β α' c p + dT β α' c' p :=
  Subtype.ext (Prod.ext (α'.d_addl c c' p.1.1) (AddMonoidHom.ext fun z => by
    show p.1.2 (lam (c + c') * z) = p.1.2 (lam c * z) + p.1.2 (lam c' * z)
    rw [map_add, add_mul, map_add]))

theorem dT_one (β : Bip lam rho) (α' : Act rho lam X') (p : T β α') : dT β α' 1 p = p :=
  Subtype.ext (Prod.ext (α'.d_one p.1.1) (AddMonoidHom.ext fun z => by
    show p.1.2 (lam 1 * z) = p.1.2 z
    rw [map_one, one_mul]))

theorem dT_mul (β : Bip lam rho) (α' : Act rho lam X') (c c' : D) (p : T β α') :
    dT β α' (c * c') p = dT β α' c (dT β α' c' p) :=
  Subtype.ext (Prod.ext (α'.d_mul c c' p.1.1) (AddMonoidHom.ext fun z => by
    show p.1.2 (lam (c * c') * z) = p.1.2 (lam c' * (lam c * z))
    rw [map_mul lam c c', mul_comm (lam c) (lam c'), mul_assoc]))

theorem aT_addl (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (z z' : A) (p : T β α') :
    aT β δ α' (z + z') p = aT β δ α' z p + aT β δ α' z' p :=
  Subtype.ext (Prod.ext (add_zero 0).symm (AddMonoidHom.ext fun z'' => by
    show α'.d (δ.l ((z + z') * z'')) p.1.1 =
      α'.d (δ.l (z * z'')) p.1.1 + α'.d (δ.l (z' * z'')) p.1.1
    rw [add_mul, map_add, α'.d_addl]))

theorem aT_tgt (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (c : D) (z : A) (p : T β α') :
    aT β δ α' (lam c * z) p = dT β α' c (aT β δ α' z p) :=
  Subtype.ext (Prod.ext (α'.d_zero c).symm (AddMonoidHom.ext fun z' => by
    show α'.d (δ.l (lam c * z * z')) p.1.1 = α'.d (δ.l (z * (lam c * z'))) p.1.1
    rw [mul_assoc, mul_left_comm]))

theorem aT_src (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (c : D) (z : A) (p : T β α') :
    aT β δ α' (rho c * z) p = aT β δ α' z (dT β α' c p) :=
  Subtype.ext (Prod.ext rfl (AddMonoidHom.ext fun z' => by
    show α'.d (δ.l (rho c * z * z')) p.1.1 = α'.d (δ.l (z * z')) (α'.d c p.1.1)
    rw [mul_assoc, δ.lin, mul_comm c, α'.d_mul]))

theorem aT_sq (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (z z' : A) (p : T β α') :
    aT β δ α' z (aT β δ α' z' p) = 0 :=
  Subtype.ext (Prod.ext rfl (AddMonoidHom.ext fun _ => α'.d_zero _))

/-- The source reflection: an action of the reversed species on the cokernel construction. -/
def minusAct (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') : Act lam rho (Minus β α') where
  d c x := QuotientAddGroup.map (N β α') (N β α') (dT β α' c) (dT_N β α' c) x
  a z x := QuotientAddGroup.map (N β α') (N β α') (aT β δ α' z) (aT_N β δ α' z) x
  d_add c x y := map_add _ x y
  d_addl c c' x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β α')) (dT_addl β α' c c' p)
  d_one x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β α')) (dT_one β α' p)
  d_mul c c' x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β α')) (dT_mul β α' c c' p)
  a_add z x y := map_add _ x y
  a_addl z z' x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β α')) (aT_addl β δ α' z z' p)
  tgt c z x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β α')) (aT_tgt β δ α' c z p)
  src c z x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β α')) (aT_src β δ α' c z p)
  sq z z' x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (congrArg (QuotientAddGroup.mk' (N β α')) (aT_sq β δ α' z z' p)).trans (map_zero _)

def fstT (β : Bip lam rho) (α' : Act rho lam X') : T β α' →+ X' :=
  (AddMonoidHom.fst X' (A →+ X')).comp (T β α').subtype

def sndT (β : Bip lam rho) (α' : Act rho lam X') (z : A) : T β α' →+ X' :=
  AddMonoidHom.mk' (fun p => p.1.2 z) (fun _ _ => rfl)

def inT (β : Bip lam rho) (α' : Act rho lam X') : X' →+ T β α' :=
  AddMonoidHom.mk' (fun y => ⟨(α'.d β.w y, 0), mem_T.2 ⟨by
      show α'.d β.w (α'.d β.w y) = α'.d β.w y
      rw [← α'.d_mul, β.idem], fun c _ => (α'.d_zero c).symm⟩⟩)
    (fun y y' => Subtype.ext (Prod.ext (α'.d_add _ y y') (add_zero 0).symm))

theorem sum_aT (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (h : A →+ X')
    (hh : ∀ c z, h (rho c * z) = α'.d c (h z)) :
    ∑ i, aT β δ α' (δ.u i) (inT β α' (h (δ.v i))) =
      (⟨(0, h), mem_T.2 ⟨α'.d_zero _, hh⟩⟩ : T β α') := by
  refine Subtype.ext (Prod.ext ?_ (AddMonoidHom.ext fun z => ?_))
  · have e := map_sum (fstT β α') (fun i => aT β δ α' (δ.u i) (inT β α' (h (δ.v i)))) Finset.univ
    exact e.trans (Finset.sum_eq_zero fun _ _ => rfl)
  · have e := map_sum (sndT β α' z) (fun i => aT β δ α' (δ.u i) (inT β α' (h (δ.v i)))) Finset.univ
    refine e.trans ?_
    show ∑ i, α'.d (δ.l (δ.u i * z)) (α'.d β.w (h (δ.v i))) = h z
    have e2 : ∀ i, α'.d (δ.l (δ.u i * z)) (α'.d β.w (h (δ.v i))) =
        h (rho (δ.l (δ.u i * z)) * δ.v i) := by
      intro i
      rw [← hh β.w, β.hr, one_mul, hh]
    exact (Finset.sum_congr rfl fun i _ => e2 i).trans
      ((map_sum h (fun i => rho (δ.l (δ.u i * z)) * δ.v i) Finset.univ).symm.trans
        (congrArg h (δ.exp2 z)))

def pM (β : Bip lam rho) (α' : Act rho lam X') : Minus β α' →+ X' :=
  QuotientAddGroup.lift (N β α') (fstT β α') (fun _ hp => AddMonoidHom.mem_ker.2 (mem_N.1 hp).1)

def pM' (β : Bip lam rho) (α' : Act rho lam X') : X' →+ Minus β α' :=
  (QuotientAddGroup.mk' (N β α')).comp (inT β α')

theorem pM'_pM (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (x : Minus β α') :
    pM' β α' (pM β α' x) = (minusAct β δ α').d β.w x := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have e : inT β α' q.1.1 = dT β α' β.w q :=
    Subtype.ext (Prod.ext rfl (AddMonoidHom.ext fun z => by
      show (0 : X') = q.1.2 (lam β.w * z)
      rw [β.hl, zero_mul, map_zero]))
  exact congrArg (QuotientAddGroup.mk' (N β α')) e

theorem pM_d (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (c : D) (x : Minus β α') :
    pM β α' ((minusAct β δ α').d c x) = α'.d c (pM β α' x) := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  rfl

theorem pM'_d (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (c : D) (y : X') :
    pM' β α' (α'.d c y) = (minusAct β δ α').d c (pM' β α' y) := by
  have e : inT β α' (α'.d c y) = dT β α' c (inT β α' y) :=
    Subtype.ext (Prod.ext (by
      show α'.d β.w (α'.d c y) = α'.d c (α'.d β.w y)
      rw [← α'.d_mul, ← α'.d_mul, mul_comm]) (AddMonoidHom.ext fun _ => rfl))
  exact congrArg (QuotientAddGroup.mk' (N β α')) e

theorem sumM (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (h : A →+ X')
    (hh : ∀ c z, h (rho c * z) = α'.d c (h z)) :
    ∑ i, (minusAct β δ α').a (δ.u i) (pM' β α' (h (δ.v i))) =
      QuotientAddGroup.mk' (N β α') ⟨(0, h), mem_T.2 ⟨α'.d_zero _, hh⟩⟩ := by
  have e := map_sum (QuotientAddGroup.mk' (N β α'))
    (fun i => aT β δ α' (δ.u i) (inT β α' (h (δ.v i)))) Finset.univ
  exact e.symm.trans (congrArg (QuotientAddGroup.mk' (N β α')) (sum_aT β δ α' h hh))

/-- The cokernel construction is a source reflection as soon as the curried arrow map is injective on the reflected part:
`α'` is then a sink reflection of it. -/
def reflMinus (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X')
    (h : ∀ y, α'.d β.w y = 0 → (∀ z, α'.a z y = 0) → y = 0) :
    Refl β δ (minusAct β δ α') α' where
  p := pM β α'
  p' := pM' β α'
  p'p := pM'_pM β δ α'
  pp' _ := rfl
  pd := pM_d β δ α'
  p'd := pM'_d β δ α'
  pw x := by
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (mem_T.1 q.2).1
  p'w y := by
    have e : dT β α' β.w (inT β α' y) = inT β α' y :=
      Subtype.ext (Prod.ext (by
        show α'.d β.w (α'.d β.w y) = α'.d β.w y
        rw [← α'.d_mul, β.idem]) (AddMonoidHom.ext fun _ => rfl))
    exact congrArg (QuotientAddGroup.mk' (N β α')) e
  inj := h
  zero y := (sumM β δ α' (α'.aHomL y) (fun c z => α'.tgt c z y)).trans
    ((QuotientAddGroup.eq_zero_iff _).2 (mem_N.2 ⟨rfl, y, fun _ => rfl⟩))
  ex g hg hq := by
    have hgw : ∀ z, g z = pM' β α' (pM β α' (g z)) := fun z => by
      rw [pM'_pM β δ α', ← hg, β.hr, one_mul]
    have h1 : ∀ c z, (pM β α').comp g (rho c * z) = α'.d c ((pM β α').comp g z) := fun c z => by
      show pM β α' (g (rho c * z)) = α'.d c (pM β α' (g z))
      rw [hg, pM_d β δ α']
    have h2 : ∑ i, (minusAct β δ α').a (δ.u i) (g (δ.v i)) =
        QuotientAddGroup.mk' (N β α') ⟨(0, (pM β α').comp g), mem_T.2 ⟨α'.d_zero _, h1⟩⟩ := by
      rw [← sumM β δ α' ((pM β α').comp g) h1]
      exact Finset.sum_congr rfl fun i _ => congrArg ((minusAct β δ α').a (δ.u i)) (hgw (δ.v i))
    rw [h2] at hq
    obtain ⟨-, y, hy⟩ := mem_N.1 ((QuotientAddGroup.eq_zero_iff _).1 hq)
    refine ⟨y - α'.d β.w y, ?_, fun z => ?_⟩
    · rw [α'.d_sub, ← α'.d_mul, β.idem, sub_self]
    · have e : α'.a z (y - α'.d β.w y) = pM β α' (g z) := by
        have e3 : α'.a z (α'.d β.w y) = 0 := by rw [← α'.src, β.hl, zero_mul, α'.a_zerol]
        have e4 : α'.a z (y - α'.d β.w y) = α'.a z y - α'.a z (α'.d β.w y) :=
          map_sub (α'.aHom z) _ _
        rw [e4, e3, sub_zero]
        exact (hy z).symm
      rw [e]
      exact (hgw z).symm
  onto x hx := by
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hx' : QuotientAddGroup.mk' (N β α') (dT β α' β.w q) = 0 := hx
    have hq0 : q.1.1 = 0 :=
      (mem_T.1 q.2).1.symm.trans (mem_N.1 ((QuotientAddGroup.eq_zero_iff (dT β α' β.w q)).1 hx')).1
    refine ⟨(pM' β α').comp q.1.2, fun c z => ?_, ?_⟩
    · show pM' β α' (q.1.2 (rho c * z)) = (minusAct β δ α').d c (pM' β α' (q.1.2 z))
      rw [(mem_T.1 q.2).2, pM'_d β δ α']
    · refine (sumM β δ α' q.1.2 (mem_T.1 q.2).2).trans ?_
      exact congrArg (QuotientAddGroup.mk' (N β α')) (Subtype.ext (Prod.ext hq0.symm rfl))

def psiT (R : Refl β δ α α') : T β α' →+ X :=
  AddMonoidHom.mk' (fun q => R.p' q.1.1 + ∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i))))
    (fun q q' => by
      show R.p' (q.1.1 + q'.1.1) + ∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i) + q'.1.2 (δ.v i))) =
        (R.p' q.1.1 + ∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i)))) +
          (R.p' q'.1.1 + ∑ i, α.a (δ.u i) (R.p' (q'.1.2 (δ.v i))))
      simp only [map_add, α.a_add, Finset.sum_add_distrib]
      abel)

theorem psiT_N (R : Refl β δ α α') : N β α' ≤ (psiT R).ker := by
  intro q hq
  obtain ⟨h0, y, hy⟩ := mem_N.1 hq
  show R.p' q.1.1 + ∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i))) = 0
  rw [h0, map_zero, zero_add]
  simp only [hy]
  exact R.zero y

def psi (R : Refl β δ α α') : Minus β α' →+ X := QuotientAddGroup.lift (N β α') (psiT R) (psiT_N R)

theorem psi_lin (R : Refl β δ α α') (q : T β α') (c : D) (z : A) :
    (R.p'.comp q.1.2) (rho c * z) = α.d c ((R.p'.comp q.1.2) z) := by
  show R.p' (q.1.2 (rho c * z)) = α.d c (R.p' (q.1.2 z))
  rw [(mem_T.1 q.2).2, R.p'd]

theorem psi_d (R : Refl β δ α α') (c : D) (x : Minus β α') :
    psi R ((minusAct β δ α').d c x) = α.d c (psi R x) := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have e1 := cas_inv δ α (R.p'.comp q.1.2) (psi_lin R q) (lam c)
  have e2 : ∑ i, α.a (lam c * δ.u i) ((R.p'.comp q.1.2) (δ.v i)) =
      α.d c (∑ i, α.a (δ.u i) ((R.p'.comp q.1.2) (δ.v i))) := by
    rw [α.d_sum]
    exact Finset.sum_congr rfl fun i _ => α.tgt _ _ _
  show R.p' (α'.d c q.1.1) + ∑ i, α.a (δ.u i) ((R.p'.comp q.1.2) (lam c * δ.v i)) =
    α.d c (R.p' q.1.1 + ∑ i, α.a (δ.u i) ((R.p'.comp q.1.2) (δ.v i)))
  rw [e1, e2, R.p'd, α.d_add]

theorem psi_a (R : Refl β δ α α') (z : A) (x : Minus β α') :
    psi R ((minusAct β δ α').a z x) = α.a z (psi R x) := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  show R.p' 0 + ∑ i, α.a (δ.u i) (R.p' (α'.d (δ.l (z * δ.v i)) q.1.1)) =
    α.a z (R.p' q.1.1 + ∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i))))
  have e1 : ∑ i, α.a (δ.u i) (R.p' (α'.d (δ.l (z * δ.v i)) q.1.1)) = α.a z (R.p' q.1.1) := by
    have e : ∀ i, α.a (δ.u i) (R.p' (α'.d (δ.l (z * δ.v i)) q.1.1)) =
        α.a (rho (δ.l (z * δ.v i)) * δ.u i) (R.p' q.1.1) := fun i => by
      rw [R.p'd, α.src]
    exact (Finset.sum_congr rfl fun i _ => e i).trans
      ((α.a_suml _ _ _).symm.trans (congrArg (fun t => α.a t (R.p' q.1.1)) (δ.exp1 z)))
  have e2 : α.a z (∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i)))) = 0 := by
    rw [α.a_sum]
    exact Finset.sum_eq_zero fun i _ => α.sq _ _ _
  rw [map_zero, zero_add, e1, α.a_add, e2, add_zero]

theorem psi_injective (R : Refl β δ α α') : Function.Injective (psi R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hx' : R.p' q.1.1 + ∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i))) = 0 := hx
  have hb : α.d β.w (∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i)))) = 0 := by
    rw [α.d_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← α.tgt, β.hl, zero_mul, α.a_zerol]
  have h1 : R.p' q.1.1 = 0 := by
    have e := congrArg (α.d β.w) hx'
    rw [α.d_add, hb, add_zero, R.p'w, α.d_zero] at e
    exact e
  have h2 : ∑ i, α.a (δ.u i) ((R.p'.comp q.1.2) (δ.v i)) = 0 := by
    rw [h1, zero_add] at hx'
    exact hx'
  obtain ⟨y, -, hg⟩ := R.ex (R.p'.comp q.1.2) (psi_lin R q) h2
  have key : ∀ t : X', α'.d β.w t = t → R.p' t = 0 → t = 0 := fun t ht h0 => by
    rw [← ht, ← R.pp', h0, map_zero]
  refine (QuotientAddGroup.eq_zero_iff q).2 (mem_N.2 ⟨key _ (mem_T.1 q.2).1 h1, y, fun z => ?_⟩)
  have e : q.1.2 z - α'.a z y = 0 := by
    apply key
    · rw [α'.d_sub, ← (mem_T.1 q.2).2, β.hr, one_mul, ← α'.tgt, β.hr, one_mul]
    · rw [map_sub, hg]
      exact sub_self _
  exact sub_eq_zero.1 e

theorem psi_surjective (R : Refl β δ α α') : Function.Surjective (psi R) := by
  intro x
  obtain ⟨g, hg, hs⟩ := R.onto (x - α.d β.w x) (by rw [α.d_sub, ← α.d_mul, β.idem, sub_self])
  refine ⟨QuotientAddGroup.mk' (N β α') ⟨(R.p x, R.p.comp g), mem_T.2 ⟨R.pw x, fun c z => ?_⟩⟩, ?_⟩
  · show R.p (g (rho c * z)) = α'.d c (R.p (g z))
    rw [hg, R.pd]
  · show R.p' (R.p x) + ∑ i, α.a (δ.u i) (R.p' (R.p (g (δ.v i)))) = x
    have e : ∀ i, R.p' (R.p (g (δ.v i))) = g (δ.v i) := fun i => by
      rw [R.p'p, ← hg, β.hr, one_mul]
    simp only [e]
    rw [R.p'p, hs]
    abel

theorem G1_minus_plus (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X)
    (h : ∀ x, α.d β.w x = 0 → ∃ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) ∧
      ∑ i, α.a (δ.u i) (g (δ.v i)) = x) :
    ∃ e : Minus β (plusAct β δ α) ≃+ X,
      (∀ c x, e ((minusAct β δ (plusAct β δ α)).d c x) = α.d c (e x)) ∧
      (∀ z x, e ((minusAct β δ (plusAct β δ α)).a z x) = α.a z (e x)) :=
  ⟨AddEquiv.ofBijective (psi (reflPlus β δ α h)) ⟨psi_injective _, psi_surjective _⟩,
    fun c x => psi_d _ c x, fun z x => psi_a _ z x⟩

theorem G1_plus_minus (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X')
    (h : ∀ y, α'.d β.w y = 0 → (∀ z, α'.a z y = 0) → y = 0) :
    ∃ e : X' ≃+ Plus β δ (minusAct β δ α'),
      (∀ c y, e (α'.d c y) = (plusAct β δ (minusAct β δ α')).d c (e y)) ∧
      (∀ z y, e (α'.a z y) = (plusAct β δ (minusAct β δ α')).a z (e y)) :=
  ⟨AddEquiv.ofBijective (theta (reflMinus β δ α' h)) ⟨theta_injective _, theta_surjective _⟩,
    fun c y => theta_d _ c y, fun z y => theta_a _ z y⟩

/-- The sink reflection always lies in the class where the curried arrow map is injective on the reflected part. -/
theorem plus_into (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) (y : Plus β δ α)
    (hw : (plusAct β δ α).d β.w y = 0) (ha : ∀ z, (plusAct β δ α).a z y = 0) : y = 0 :=
  Subtype.ext (Prod.ext
    ((mem_Plus.1 y.2).1.symm.trans (congrArg (fun q : Plus β δ α => q.1.1) hw))
    (AddMonoidHom.ext fun z => congrArg (fun q : Plus β δ α => q.1.1) (ha z)))

variable {Y : Type} [AddCommGroup Y] {Y' : Type} [AddCommGroup Y'] {Z : Type} [AddCommGroup Z]

/-- An additive map commuting with both actions. -/
structure Equi (α : Act lam rho X) (γ : Act lam rho Y) (h : X →+ Y) : Prop where
  d : ∀ c x, h (α.d c x) = γ.d c (h x)
  a : ∀ z x, h (α.a z x) = γ.a z (h x)

theorem Equi.id (α : Act lam rho X) : Equi α α (AddMonoidHom.id X) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Equi.comp {α : Act lam rho X} {γ : Act lam rho Y} {ζ : Act lam rho Z} {h : X →+ Y} {h' : Y →+ Z}
    (hh : Equi α γ h) (hh' : Equi γ ζ h') : Equi α ζ (h'.comp h) :=
  ⟨fun c x => by
      show h' (h (α.d c x)) = ζ.d c (h' (h x))
      rw [hh.d, hh'.d],
    fun z x => by
      show h' (h (α.a z x)) = ζ.a z (h' (h x))
      rw [hh.a, hh'.a]⟩

theorem Equi.symm {α : Act lam rho X} {γ : Act lam rho Y} (e : X ≃+ Y) (he : Equi α γ e.toAddMonoidHom) :
    Equi γ α e.symm.toAddMonoidHom :=
  ⟨fun c y => by
      show e.symm (γ.d c y) = α.d c (e.symm y)
      have h1 : e (α.d c (e.symm y)) = γ.d c (e (e.symm y)) := he.d c (e.symm y)
      rw [e.apply_symm_apply] at h1
      rw [← h1, e.symm_apply_apply],
    fun z y => by
      show e.symm (γ.a z y) = α.a z (e.symm y)
      have h1 : e (α.a z (e.symm y)) = γ.a z (e (e.symm y)) := he.a z (e.symm y)
      rw [e.apply_symm_apply] at h1
      rw [← h1, e.symm_apply_apply]⟩

/-- Isomorphic actions. -/
def Iso (α : Act lam rho X) (γ : Act lam rho Y) : Prop := ∃ e : X ≃+ Y, Equi α γ e.toAddMonoidHom

theorem Iso.refl (α : Act lam rho X) : Iso α α := Exists.intro (AddEquiv.refl X) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Iso.symm {α : Act lam rho X} {γ : Act lam rho Y} (h : Iso α γ) : Iso γ α := by
  obtain ⟨e, he⟩ := h
  exact Exists.intro e.symm (Equi.symm e he)

theorem Iso.trans {α : Act lam rho X} {γ : Act lam rho Y} {ζ : Act lam rho Z} (h : Iso α γ) (h' : Iso γ ζ) :
    Iso α ζ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact Exists.intro (e.trans e') ⟨fun c x => (he.comp he').d c x, fun z x => (he.comp he').a z x⟩

/-- The class where the collected incoming map is onto. -/
def Onto (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) : Prop :=
  ∀ x, α.d β.w x = 0 → ∃ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) ∧
    ∑ i, α.a (δ.u i) (g (δ.v i)) = x

/-- The class where the curried arrow map is injective on the reflected part. -/
def Into (β : Bip lam rho) (α' : Act rho lam X') : Prop :=
  ∀ y, α'.d β.w y = 0 → (∀ z, α'.a z y = 0) → y = 0

/-- The sink reflection on maps. -/
def plusMap (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {γ : Act lam rho Y} (h : X →+ Y)
    (hh : Equi α γ h) : Plus β δ α →+ Plus β δ γ :=
  AddMonoidHom.mk' (fun p => ⟨(h p.1.1, h.comp p.1.2), by
      obtain ⟨h1, h2, h3⟩ := mem_Plus.1 p.2
      refine mem_Plus.2 ⟨?_, ?_, ?_⟩
      · show γ.d β.w (h p.1.1) = h p.1.1
        rw [← hh.d, h1]
      · intro c z
        show h (p.1.2 (rho c * z)) = γ.d c (h (p.1.2 z))
        rw [h2, hh.d]
      · show ∑ i, γ.a (δ.u i) (h (p.1.2 (δ.v i))) = 0
        have e : ∑ i, γ.a (δ.u i) (h (p.1.2 (δ.v i))) = h (∑ i, α.a (δ.u i) (p.1.2 (δ.v i))) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => (hh.a _ _).symm
        rw [e, h3, map_zero]⟩)
    (fun p q => Subtype.ext (Prod.ext (map_add h p.1.1 q.1.1)
      (AddMonoidHom.ext fun z => map_add h (p.1.2 z) (q.1.2 z))))

theorem plusMap_equi (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {γ : Act lam rho Y} (h : X →+ Y)
    (hh : Equi α γ h) : Equi (plusAct β δ α) (plusAct β δ γ) (plusMap β δ h hh) :=
  ⟨fun c p => Subtype.ext (Prod.ext (hh.d c p.1.1) rfl),
    fun z p => Subtype.ext (Prod.ext rfl (AddMonoidHom.comp_zero h))⟩

theorem plusMap_comp' (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {γ : Act lam rho Y}
    {ζ : Act lam rho Z} {h : X →+ Y} {h' : Y →+ Z} {k : X →+ Z} (hh : Equi α γ h) (hh' : Equi γ ζ h')
    (hk : Equi α ζ k) (e : ∀ x, k x = h' (h x)) (p : Plus β δ α) :
    plusMap β δ k hk p = plusMap β δ h' hh' (plusMap β δ h hh p) :=
  Subtype.ext (Prod.ext (e p.1.1) (AddMonoidHom.ext fun z => e (p.1.2 z)))

theorem plusMap_id' (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {k : X →+ X}
    (hk : Equi α α k) (e : ∀ x, k x = x) (p : Plus β δ α) : plusMap β δ k hk p = p :=
  Subtype.ext (Prod.ext (e p.1.1) (AddMonoidHom.ext fun z => e (p.1.2 z)))

theorem plusMap_zero' (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {γ : Act lam rho Y} {k : X →+ Y}
    (hk : Equi α γ k) (e : ∀ x, k x = 0) (p : Plus β δ α) : plusMap β δ k hk p = 0 :=
  Subtype.ext (Prod.ext (e p.1.1) (AddMonoidHom.ext fun z => e (p.1.2 z)))

/-- The source reflection on representatives. -/
def tMap (β : Bip lam rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'} (h : X' →+ Y')
    (hh : Equi α' γ' h) : T β α' →+ T β γ' :=
  AddMonoidHom.mk' (fun p => ⟨(h p.1.1, h.comp p.1.2), by
      obtain ⟨h1, h2⟩ := mem_T.1 p.2
      refine mem_T.2 ⟨?_, ?_⟩
      · show γ'.d β.w (h p.1.1) = h p.1.1
        rw [← hh.d, h1]
      · intro c z
        show h (p.1.2 (rho c * z)) = γ'.d c (h (p.1.2 z))
        rw [h2, hh.d]⟩)
    (fun p q => Subtype.ext (Prod.ext (map_add h p.1.1 q.1.1)
      (AddMonoidHom.ext fun z => map_add h (p.1.2 z) (q.1.2 z))))

theorem tMap_N (β : Bip lam rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'} (h : X' →+ Y')
    (hh : Equi α' γ' h) : N β α' ≤ (N β γ').comap (tMap β h hh) := by
  intro p hp
  obtain ⟨h0, y, hy⟩ := mem_N.1 hp
  refine mem_N.2 ⟨?_, h y, fun z => ?_⟩
  · show h p.1.1 = 0
    rw [h0, map_zero]
  · show h (p.1.2 z) = γ'.a z (h y)
    rw [hy, hh.a]

/-- The source reflection on maps. -/
def minusMap (β : Bip lam rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'} (h : X' →+ Y')
    (hh : Equi α' γ' h) : Minus β α' →+ Minus β γ' :=
  QuotientAddGroup.map (N β α') (N β γ') (tMap β h hh) (tMap_N β h hh)

theorem minusMap_equi (β : Bip lam rho) (δ : Dual rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'}
    (h : X' →+ Y') (hh : Equi α' γ' h) :
    Equi (minusAct β δ α') (minusAct β δ γ') (minusMap β h hh) := by
  refine ⟨fun c x => ?_, fun z x => ?_⟩
  · obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β γ')) (Subtype.ext (Prod.ext (hh.d c p.1.1) rfl))
  · obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β γ')) (Subtype.ext (Prod.ext (map_zero h)
      (AddMonoidHom.ext fun z' => hh.d (δ.l (z * z')) p.1.1)))

theorem minusMap_comp' (β : Bip lam rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'} {Z' : Type}
    [AddCommGroup Z'] {ζ' : Act rho lam Z'} {h : X' →+ Y'} {h' : Y' →+ Z'} {k : X' →+ Z'}
    (hh : Equi α' γ' h) (hh' : Equi γ' ζ' h') (hk : Equi α' ζ' k) (e : ∀ x, k x = h' (h x))
    (q : Minus β α') : minusMap β k hk q = minusMap β h' hh' (minusMap β h hh q) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact congrArg (QuotientAddGroup.mk' (N β ζ'))
    (Subtype.ext (Prod.ext (e t.1.1) (AddMonoidHom.ext fun z => e (t.1.2 z))))

theorem minusMap_id' (β : Bip lam rho) {α' : Act rho lam X'} {k : X' →+ X'}
    (hk : Equi α' α' k) (e : ∀ x, k x = x) (q : Minus β α') : minusMap β k hk q = q := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact congrArg (QuotientAddGroup.mk' (N β α'))
    (Subtype.ext (Prod.ext (e t.1.1) (AddMonoidHom.ext fun z => e (t.1.2 z))))

theorem minusMap_zero' (β : Bip lam rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'} {k : X' →+ Y'}
    (hk : Equi α' γ' k) (e : ∀ x, k x = 0) (q : Minus β α') : minusMap β k hk q = 0 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact congrArg (QuotientAddGroup.mk' (N β γ'))
    (Subtype.ext (Prod.ext (e t.1.1) (AddMonoidHom.ext fun z => e (t.1.2 z))))

theorem Iso.minus (β : Bip lam rho) (δ : Dual rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'}
    (hi : Iso α' γ') : Iso (minusAct β δ α') (minusAct β δ γ') := by
  obtain ⟨e, he⟩ := hi
  have hs := Equi.symm e he
  refine Exists.intro
    { toFun := minusMap β e.toAddMonoidHom he
      invFun := minusMap β e.symm.toAddMonoidHom hs
      left_inv := fun q => ((minusMap_comp' β he hs (Equi.id α') (fun x => (e.symm_apply_apply x).symm) q).symm.trans
        (minusMap_id' β (Equi.id α') (fun _ => rfl) q))
      right_inv := fun q => ((minusMap_comp' β hs he (Equi.id γ') (fun x => (e.apply_symm_apply x).symm) q).symm.trans
        (minusMap_id' β (Equi.id γ') (fun _ => rfl) q))
      map_add' := map_add _ }
    ⟨fun c p => (minusMap_equi β δ _ he).d c p, fun z p => (minusMap_equi β δ _ he).a z p⟩

/-- Naturality of the first comparison map. -/
theorem psi_nat (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {γ : Act lam rho Y}
    (hα : Onto β δ α) (hγ : Onto β δ γ) (h : X →+ Y) (hh : Equi α γ h) (q : Minus β (plusAct β δ α)) :
    h (psi (reflPlus β δ α hα) q) =
      psi (reflPlus β δ γ hγ) (minusMap β (plusMap β δ h hh) (plusMap_equi β δ h hh) q) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  show h (t.1.1.1.1 + ∑ i, α.a (δ.u i) ((t.1.2 (δ.v i)).1.1)) =
    h t.1.1.1.1 + ∑ i, γ.a (δ.u i) (h ((t.1.2 (δ.v i)).1.1))
  rw [map_add, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => hh.a _ _)

theorem pM'_nat (β : Bip lam rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'} (h : X' →+ Y')
    (hh : Equi α' γ' h) (y : X') : pM' β γ' (h y) = minusMap β h hh (pM' β α' y) :=
  congrArg (QuotientAddGroup.mk' (N β γ'))
    (Subtype.ext (Prod.ext (hh.d _ _).symm (AddMonoidHom.comp_zero h).symm))

/-- Naturality of the second comparison map. -/
theorem theta_nat (β : Bip lam rho) (δ : Dual rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'}
    (hα : Into β α') (hγ : Into β γ') (h : X' →+ Y') (hh : Equi α' γ' h) (y : X') :
    theta (reflMinus β δ γ' hγ) (h y) =
      plusMap β δ (minusMap β h hh) (minusMap_equi β δ h hh) (theta (reflMinus β δ α' hα) y) := by
  refine Subtype.ext (Prod.ext (pM'_nat β h hh y) (AddMonoidHom.ext fun z => ?_))
  show pM' β γ' (γ'.a z (h y)) = minusMap β h hh (pM' β α' (α'.a z y))
  rw [← hh.a]
  exact pM'_nat β h hh _

/-- A nonzero action whose equivariant idempotent endomorphisms are zero or the identity. -/
def Indec (α : Act lam rho X) : Prop :=
  (∃ x : X, x ≠ 0) ∧ ∀ e : X →+ X, Equi α α e → (∀ x, e (e x) = e x) → (∀ x, e x = 0) ∨ (∀ x, e x = x)

theorem Indec.iso {α : Act lam rho X} {γ : Act lam rho Y} (e : X ≃+ Y) (he : Equi α γ e.toAddMonoidHom)
    (hi : Indec α) : Indec γ := by
  obtain ⟨⟨x, hx⟩, hI⟩ := hi
  refine ⟨⟨e x, fun h0 => hx (e.injective (h0.trans (map_zero e).symm))⟩, fun k hk hkk => ?_⟩
  have hs := Equi.symm e he
  have hk' : Equi α α (e.symm.toAddMonoidHom.comp (k.comp e.toAddMonoidHom)) := (he.comp hk).comp hs
  rcases hI _ hk' (fun x => by
    show e.symm (k (e (e.symm (k (e x))))) = e.symm (k (e x))
    rw [e.apply_symm_apply, hkk]) with h0 | h1
  · left
    intro y
    have h2 : e.symm (k (e (e.symm y))) = 0 := h0 (e.symm y)
    rw [e.apply_symm_apply] at h2
    exact e.symm.injective (h2.trans (map_zero e.symm).symm)
  · right
    intro y
    have h2 : e.symm (k (e (e.symm y))) = e.symm y := h1 (e.symm y)
    rw [e.apply_symm_apply] at h2
    exact e.symm.injective h2

theorem Indec.of_iso {α : Act lam rho X} {γ : Act lam rho Y} (h : Iso α γ) (hi : Indec α) : Indec γ := by
  obtain ⟨e, he⟩ := h
  exact Indec.iso e he hi

/-- The source reflection of an indecomposable of the into class is indecomposable. -/
theorem indec_minus (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (h : Into β α') (hi : Indec α') :
    Indec (minusAct β δ α') := by
  have hP : Indec (plusAct β δ (minusAct β δ α')) :=
    Indec.iso (AddEquiv.ofBijective (theta (reflMinus β δ α' h)) ⟨theta_injective _, theta_surjective _⟩)
      ⟨fun c y => theta_d _ c y, fun z y => theta_a _ z y⟩ hi
  have hon : Onto β δ (minusAct β δ α') := (reflMinus β δ α' h).onto
  obtain ⟨⟨y, hy⟩, _⟩ := hi
  refine ⟨?_, fun e he hee => ?_⟩
  · by_contra hall
    have h0 : ∀ m : Minus β α', m = 0 := fun m => by_contra fun hm => hall ⟨m, hm⟩
    apply hy
    apply theta_injective (reflMinus β δ α' h)
    rw [map_zero]
    exact Subtype.ext (Prod.ext (h0 _) (AddMonoidHom.ext fun z => h0 _))
  · rcases hP.2 (plusMap β δ e he) (plusMap_equi β δ e he)
      (fun p => (plusMap_comp' β δ he he he (fun x => (hee x).symm) p).symm) with h0 | h1
    · left
      intro x
      obtain ⟨q, rfl⟩ := psi_surjective (reflPlus β δ (minusAct β δ α') hon) x
      rw [psi_nat β δ hon hon e he q, minusMap_zero' β (plusMap_equi β δ e he) h0 q, map_zero]
    · right
      intro x
      obtain ⟨q, rfl⟩ := psi_surjective (reflPlus β δ (minusAct β δ α') hon) x
      rw [psi_nat β δ hon hon e he q, minusMap_id' β (plusMap_equi β δ e he) h1 q]

/-- The sink reflection of an indecomposable of the onto class is indecomposable. -/
theorem indec_plus (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) (h : Onto β δ α) (hi : Indec α) :
    Indec (plusAct β δ α) := by
  have hψ : Equi (minusAct β δ (plusAct β δ α)) α
      (AddEquiv.ofBijective (psi (reflPlus β δ α h)) ⟨psi_injective _, psi_surjective _⟩).toAddMonoidHom :=
    ⟨fun c x => psi_d _ c x, fun z x => psi_a _ z x⟩
  have hM : Indec (minusAct β δ (plusAct β δ α)) := Indec.iso _ (Equi.symm _ hψ) hi
  have hin : Into β (plusAct β δ α) := plus_into β δ α
  obtain ⟨⟨x, hx⟩, _⟩ := hi
  refine ⟨?_, fun e he hee => ?_⟩
  · by_contra hall
    have h0 : ∀ p : Plus β δ α, p = 0 := fun p => by_contra fun hp => hall ⟨p, hp⟩
    obtain ⟨q, hq⟩ := psi_surjective (reflPlus β δ α h) x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    have ht : t = 0 := Subtype.ext (Prod.ext (h0 _) (AddMonoidHom.ext fun z => h0 _))
    rw [ht] at hq
    exact hx (hq.symm.trans (map_zero (psi (reflPlus β δ α h))))
  · rcases hM.2 (minusMap β e he) (minusMap_equi β δ e he)
      (fun q => (minusMap_comp' β he he he (fun x => (hee x).symm) q).symm) with h0 | h1
    · left
      intro y
      apply theta_injective (reflMinus β δ (plusAct β δ α) hin)
      exact ((theta_nat β δ hin hin e he y).trans
        (plusMap_zero' β δ (minusMap_equi β δ e he) h0 (theta (reflMinus β δ (plusAct β δ α) hin) y))).trans
        (map_zero (theta (reflMinus β δ (plusAct β δ α) hin))).symm
    · right
      intro y
      apply theta_injective (reflMinus β δ (plusAct β δ α) hin)
      exact (theta_nat β δ hin hin e he y).trans
        (plusMap_id' β δ (minusMap_equi β δ e he) h1 (theta (reflMinus β δ (plusAct β δ α) hin) y))

variable {E : Type} [AddCommGroup E]

/-- Every extension of the action by itself splits. -/
def Rigid (α : Act lam rho X) : Prop :=
  ∀ (E : Type) [AddCommGroup E] (ε : Act lam rho E) (f : X →+ E) (g : E →+ X),
    Equi α ε f → Equi ε α g → Function.Injective f → Function.Surjective g →
    (∀ y, g y = 0 ↔ ∃ x, f x = y) → ∃ s : X →+ E, Equi α ε s ∧ ∀ x, g (s x) = x

theorem Rigid.iso {α : Act lam rho X} {γ : Act lam rho Y} (e : X ≃+ Y) (he : Equi α γ e.toAddMonoidHom)
    (hr : Rigid α) : Rigid γ := by
  intro E _ ε f g hf hg fi gs ex
  have hs := Equi.symm e he
  have hex : ∀ y, (e.symm.toAddMonoidHom.comp g) y = 0 ↔ ∃ x, (f.comp e.toAddMonoidHom) x = y := by
    intro y
    constructor
    · intro h0
      have h1 : g y = 0 := e.symm.injective (h0.trans (map_zero e.symm).symm)
      obtain ⟨x, hx⟩ := (ex y).1 h1
      refine ⟨e.symm x, ?_⟩
      show f (e (e.symm x)) = y
      rw [e.apply_symm_apply, hx]
    · rintro ⟨x, rfl⟩
      show e.symm (g (f (e x))) = 0
      rw [(ex _).2 ⟨e x, rfl⟩, map_zero]
  obtain ⟨s, hs', hgs⟩ := hr E ε (f.comp e.toAddMonoidHom) (e.symm.toAddMonoidHom.comp g) (he.comp hf)
    (hg.comp hs) (fi.comp e.injective) (e.symm.surjective.comp gs) hex
  refine ⟨s.comp e.symm.toAddMonoidHom, hs.comp hs', fun y => ?_⟩
  have h2 : e.symm (g (s (e.symm y))) = e.symm y := hgs (e.symm y)
  exact e.symm.injective h2

theorem Rigid.of_iso {α : Act lam rho X} {γ : Act lam rho Y} (h : Iso α γ) (hr : Rigid α) : Rigid γ := by
  obtain ⟨e, he⟩ := h
  exact Rigid.iso e he hr

/-- Lifting of source-side linear maps out of `A` along a surjection (the dual basis makes `A` free enough). -/
theorem lift_lin (δ : Dual rho) {ε : Act lam rho E} {γ : Act lam rho Y} (g : E →+ Y) (hg : Equi ε γ g)
    (gs : Function.Surjective g) (φ : A →+ Y) (hφ : ∀ c z, φ (rho c * z) = γ.d c (φ z)) :
    ∃ ψ : A →+ E, (∀ c z, ψ (rho c * z) = ε.d c (ψ z)) ∧ ∀ z, g (ψ z) = φ z := by
  choose e he using fun i => gs (φ (δ.u i))
  refine ⟨AddMonoidHom.mk' (fun z => ∑ i, ε.d (δ.l (z * δ.v i)) (e i)) (fun z z' => by
    simp only [add_mul, map_add, ε.d_addl, Finset.sum_add_distrib]), fun c z => ?_, fun z => ?_⟩
  · show ∑ i, ε.d (δ.l (rho c * z * δ.v i)) (e i) = ε.d c (∑ i, ε.d (δ.l (z * δ.v i)) (e i))
    rw [ε.d_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, δ.lin, ε.d_mul]
  · show g (∑ i, ε.d (δ.l (z * δ.v i)) (e i)) = φ z
    rw [map_sum]
    have e1 : ∀ i, g (ε.d (δ.l (z * δ.v i)) (e i)) = φ (rho (δ.l (z * δ.v i)) * δ.u i) := fun i => by
      rw [hg.d, he, hφ]
    simp only [e1]
    rw [← map_sum, δ.exp1]

/-- The onto class is closed under extensions. -/
theorem onto_ext (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {ε : Act lam rho E} {γ : Act lam rho Y}
    (f : X →+ E) (g : E →+ Y) (hf : Equi α ε f) (hg : Equi ε γ g) (fi : Function.Injective f)
    (gs : Function.Surjective g) (ex : ∀ y, g y = 0 ↔ ∃ x, f x = y) (hα : Onto β δ α) (hγ : Onto β δ γ) :
    Onto β δ ε := by
  intro y hy
  have hgy : γ.d β.w (g y) = 0 := by rw [← hg.d, hy, map_zero]
  obtain ⟨φ2, hφ2, hs2⟩ := hγ (g y) hgy
  obtain ⟨φ, hφ, hgφ⟩ := lift_lin δ g hg gs φ2 hφ2
  have hk : g (y - ∑ i, ε.a (δ.u i) (φ (δ.v i))) = 0 := by
    rw [map_sub, map_sum]
    simp only [hg.a, hgφ]
    rw [hs2, sub_self]
  obtain ⟨x, hx⟩ := (ex _).1 hk
  have e0 : ∀ i, ε.d β.w (ε.a (δ.u i) (φ (δ.v i))) = 0 := fun i => by
    rw [← ε.tgt, β.hl, zero_mul, ε.a_zerol]
  have hwx : α.d β.w x = 0 := by
    apply fi
    rw [hf.d, hx, map_zero, ε.d_sub, hy, ε.d_sum]
    simp only [e0, Finset.sum_const_zero, sub_zero]
  obtain ⟨ψ, hψ, hsψ⟩ := hα x hwx
  refine ⟨φ + f.comp ψ, fun c z => ?_, ?_⟩
  · show φ (rho c * z) + f (ψ (rho c * z)) = ε.d c (φ z + f (ψ z))
    rw [hφ, hψ, hf.d, ε.d_add]
  · show ∑ i, ε.a (δ.u i) (φ (δ.v i) + f (ψ (δ.v i))) = y
    have e1 : ∀ i, ε.a (δ.u i) (φ (δ.v i) + f (ψ (δ.v i))) =
        ε.a (δ.u i) (φ (δ.v i)) + f (α.a (δ.u i) (ψ (δ.v i))) := fun i => by
      rw [hf.a, ε.a_add]
    simp only [e1, Finset.sum_add_distrib]
    rw [← map_sum, hsψ, hx]
    abel

theorem plusMap_inj (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {ε : Act lam rho E} (f : X →+ E)
    (hf : Equi α ε f) (fi : Function.Injective f) : Function.Injective (plusMap β δ f hf) := by
  intro p q hpq
  have h1 : f p.1.1 = f q.1.1 := congrArg (fun r : Plus β δ ε => r.1.1) hpq
  have h2 : ∀ z, f (p.1.2 z) = f (q.1.2 z) := fun z => congrArg (fun r : Plus β δ ε => r.1.2 z) hpq
  exact Subtype.ext (Prod.ext (fi h1) (AddMonoidHom.ext fun z => fi (h2 z)))

/-- The sink reflection is right exact on the onto class. -/
theorem plusMap_surj (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {ε : Act lam rho E}
    {γ : Act lam rho Y} (f : X →+ E) (g : E →+ Y) (hf : Equi α ε f) (hg : Equi ε γ g)
    (fi : Function.Injective f) (gs : Function.Surjective g) (ex : ∀ y, g y = 0 ↔ ∃ x, f x = y)
    (hα : Onto β δ α) : Function.Surjective (plusMap β δ g hg) := by
  intro p
  obtain ⟨h1, h2, h3⟩ := mem_Plus.1 p.2
  obtain ⟨y, hy⟩ := gs p.1.1
  obtain ⟨φ, hφ, hgφ⟩ := lift_lin δ g hg gs p.1.2 h2
  have hk : g (∑ i, ε.a (δ.u i) (φ (δ.v i))) = 0 := by
    rw [map_sum]
    simp only [hg.a, hgφ]
    exact h3
  obtain ⟨x, hx⟩ := (ex _).1 hk
  have hwx : α.d β.w x = 0 := by
    apply fi
    rw [hf.d, hx, map_zero, ε.d_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← ε.tgt, β.hl, zero_mul, ε.a_zerol]
  obtain ⟨ψ, hψ, hsψ⟩ := hα x hwx
  refine ⟨⟨(ε.d β.w y, φ - f.comp ψ), mem_Plus.2 ⟨?_, fun c z => ?_, ?_⟩⟩, ?_⟩
  · show ε.d β.w (ε.d β.w y) = ε.d β.w y
    rw [← ε.d_mul, β.idem]
  · show φ (rho c * z) - f (ψ (rho c * z)) = ε.d c (φ z - f (ψ z))
    rw [hφ, hψ, hf.d, ε.d_sub]
  · show ∑ i, ε.a (δ.u i) (φ (δ.v i) - f (ψ (δ.v i))) = 0
    have e1 : ∀ i, ε.a (δ.u i) (φ (δ.v i) - f (ψ (δ.v i))) =
        ε.a (δ.u i) (φ (δ.v i)) - f (α.a (δ.u i) (ψ (δ.v i))) := fun i => by
      rw [hf.a]
      exact map_sub (ε.aHom (δ.u i)) _ _
    simp only [e1, Finset.sum_sub_distrib]
    rw [← map_sum, hsψ, hx, sub_self]
  · refine Subtype.ext (Prod.ext ?_ (AddMonoidHom.ext fun z => ?_))
    · show g (ε.d β.w y) = p.1.1
      rw [hg.d, hy, h1]
    · show g (φ z - f (ψ z)) = p.1.2 z
      rw [map_sub, hgφ, (ex _).2 ⟨ψ z, rfl⟩, sub_zero]

/-- The sink reflection is exact in the middle. -/
theorem plusMap_exact (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {ε : Act lam rho E}
    {γ : Act lam rho Y} (f : X →+ E) (g : E →+ Y) (hf : Equi α ε f) (hg : Equi ε γ g)
    (fi : Function.Injective f) (ex : ∀ y, g y = 0 ↔ ∃ x, f x = y) (p : Plus β δ ε) :
    plusMap β δ g hg p = 0 ↔ ∃ q, plusMap β δ f hf q = p := by
  constructor
  · intro h0
    have h01 : g p.1.1 = 0 := congrArg (fun q : Plus β δ γ => q.1.1) h0
    have h02 : ∀ z, g (p.1.2 z) = 0 := fun z => congrArg (fun q : Plus β δ γ => q.1.2 z) h0
    obtain ⟨h1, h2, h3⟩ := mem_Plus.1 p.2
    obtain ⟨x, hx⟩ := (ex _).1 h01
    choose φ hφ using fun z => (ex _).1 (h02 z)
    refine ⟨⟨(x, AddMonoidHom.mk' φ (fun z z' => fi (by rw [map_add, hφ, hφ, hφ, map_add]))),
      mem_Plus.2 ⟨?_, fun c z => ?_, ?_⟩⟩, ?_⟩
    · show α.d β.w x = x
      apply fi
      rw [hf.d, hx, h1]
    · show φ (rho c * z) = α.d c (φ z)
      apply fi
      rw [hf.d, hφ, hφ, h2]
    · show ∑ i, α.a (δ.u i) (φ (δ.v i)) = 0
      apply fi
      rw [map_sum, map_zero]
      simp only [hf.a, hφ]
      exact h3
    · exact Subtype.ext (Prod.ext hx (AddMonoidHom.ext fun z => hφ z))
  · rintro ⟨q, rfl⟩
    exact Subtype.ext (Prod.ext ((ex _).2 ⟨q.1.1, rfl⟩) (AddMonoidHom.ext fun z => (ex _).2 ⟨q.1.2 z, rfl⟩))

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- The source reflection of a rigid action of the into class is rigid. -/
theorem rigid_minus (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (h : Into β α') (hr : Rigid α') :
    Rigid (minusAct β δ α') := by
  have hon : Onto β δ (minusAct β δ α') := (reflMinus β δ α' h).onto
  have hP : Rigid (plusAct β δ (minusAct β δ α')) :=
    Rigid.iso (AddEquiv.ofBijective (theta (reflMinus β δ α' h)) ⟨theta_injective _, theta_surjective _⟩)
      ⟨fun c y => theta_d _ c y, fun z y => theta_a _ z y⟩ hr
  intro E _ ε f g hf hg fi gs ex
  have hE : Onto β δ ε := onto_ext β δ f g hf hg fi gs ex hon hon
  obtain ⟨s, hs, hgs⟩ := hP (Plus β δ ε) (plusAct β δ ε) (plusMap β δ f hf) (plusMap β δ g hg)
    (plusMap_equi β δ f hf) (plusMap_equi β δ g hg) (plusMap_inj β δ f hf fi)
    (plusMap_surj β δ f g hf hg fi gs ex hon) (plusMap_exact β δ f g hf hg fi ex)
  have hψX : Equi (minusAct β δ (plusAct β δ (minusAct β δ α'))) (minusAct β δ α')
      (AddEquiv.ofBijective (psi (reflPlus β δ (minusAct β δ α') hon))
        ⟨psi_injective _, psi_surjective _⟩).toAddMonoidHom :=
    ⟨fun c x => psi_d _ c x, fun z x => psi_a _ z x⟩
  have hψXs := Equi.symm _ hψX
  have hψE : Equi (minusAct β δ (plusAct β δ ε)) ε (psi (reflPlus β δ ε hE)) :=
    ⟨fun c x => psi_d _ c x, fun z x => psi_a _ z x⟩
  refine ⟨(psi (reflPlus β δ ε hE)).comp ((minusMap β s hs).comp
    (AddEquiv.ofBijective (psi (reflPlus β δ (minusAct β δ α') hon))
      ⟨psi_injective _, psi_surjective _⟩).symm.toAddMonoidHom),
    (hψXs.comp (minusMap_equi β δ s hs)).comp hψE, fun x => ?_⟩
  obtain ⟨q, rfl⟩ := psi_surjective (reflPlus β δ (minusAct β δ α') hon) x
  have e3 : (AddEquiv.ofBijective (psi (reflPlus β δ (minusAct β δ α') hon))
      ⟨psi_injective _, psi_surjective _⟩).symm (psi (reflPlus β δ (minusAct β δ α') hon) q) = q :=
    AddEquiv.symm_apply_apply (AddEquiv.ofBijective (psi (reflPlus β δ (minusAct β δ α') hon))
      ⟨psi_injective _, psi_surjective _⟩) q
  show g (psi (reflPlus β δ ε hE) (minusMap β s hs ((AddEquiv.ofBijective
    (psi (reflPlus β δ (minusAct β δ α') hon)) ⟨psi_injective _, psi_surjective _⟩).symm
      (psi (reflPlus β δ (minusAct β δ α') hon) q)))) = psi (reflPlus β δ (minusAct β δ α') hon) q
  rw [e3]
  have e0 := psi_nat β δ hE hon g hg (minusMap β s hs q)
  have e1 := minusMap_comp' β hs (plusMap_equi β δ g hg) (Equi.id (plusAct β δ (minusAct β δ α')))
    (fun p => (hgs p).symm) q
  have e2 := minusMap_id' β (Equi.id (plusAct β δ (minusAct β δ α'))) (fun _ => rfl) q
  exact e0.trans (congrArg (psi (reflPlus β δ (minusAct β δ α') hon)) (e1.symm.trans e2))

def Act.dMod (α : Act lam rho X) : Module D X where
  smul c x := α.d c x
  one_smul := α.d_one
  mul_smul := α.d_mul
  smul_zero := α.d_zero
  smul_add := α.d_add
  add_smul := α.d_addl
  zero_smul := α.d_zerol

/-- Over a semisimple `D` every `D`-stable subgroup is the image of a `D`-linear idempotent. -/
theorem exists_proj [IsSemisimpleRing D] (α : Act lam rho X) (I : AddSubgroup X)
    (hI : ∀ c x, x ∈ I → α.d c x ∈ I) :
    ∃ π : X →+ X, (∀ c x, π (α.d c x) = α.d c (π x)) ∧ (∀ x, π x ∈ I) ∧ (∀ x, x ∈ I → π x = x) := by
  letI : Module D X := α.dMod
  let I' : Submodule D X :=
    { carrier := I
      add_mem' := fun ha hb => I.add_mem ha hb
      zero_mem' := I.zero_mem
      smul_mem' := fun c x hx => hI c x hx }
  obtain ⟨Q, hQ⟩ := exists_isCompl I'
  refine ⟨(I'.subtype.comp (Submodule.linearProjOfIsCompl I' Q hQ)).toAddMonoidHom,
    fun c x => ?_, fun x => ?_, fun x hx => ?_⟩
  · exact map_smul (I'.subtype.comp (Submodule.linearProjOfIsCompl I' Q hQ)) c x
  · exact (Submodule.linearProjOfIsCompl I' Q hQ x).2
  · exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hQ (⟨x, hx⟩ : I'))

/-- The image of the collected incoming map. -/
def Img (δ : Dual rho) (α : Act lam rho X) : AddSubgroup X where
  carrier := {x | ∃ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) ∧ ∑ i, α.a (δ.u i) (g (δ.v i)) = x}
  zero_mem' := ⟨0, fun c _ => (α.d_zero c).symm, Finset.sum_eq_zero fun _ _ => α.a_zero _⟩
  add_mem' := by
    rintro x y ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
    refine ⟨g + g', fun c z => ?_, ?_⟩
    · show g (rho c * z) + g' (rho c * z) = α.d c (g z + g' z)
      rw [hg, hg', α.d_add]
    · show ∑ i, α.a (δ.u i) (g (δ.v i) + g' (δ.v i)) =
        ∑ i, α.a (δ.u i) (g (δ.v i)) + ∑ i, α.a (δ.u i) (g' (δ.v i))
      simp only [α.a_add, Finset.sum_add_distrib]
  neg_mem' := by
    rintro x ⟨g, hg, rfl⟩
    refine ⟨-g, fun c z => ?_, ?_⟩
    · show -(g (rho c * z)) = α.d c (-(g z))
      rw [hg, α.d_neg]
    · show ∑ i, α.a (δ.u i) (-(g (δ.v i))) = -∑ i, α.a (δ.u i) (g (δ.v i))
      simp only [α.a_neg, Finset.sum_neg_distrib]

theorem mem_Img {δ : Dual rho} {α : Act lam rho X} {x : X} :
    x ∈ Img δ α ↔ ∃ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) ∧
      ∑ i, α.a (δ.u i) (g (δ.v i)) = x := Iff.rfl

theorem Img_d (δ : Dual rho) (α : Act lam rho X) (c : D) (x : X) (hx : x ∈ Img δ α) : α.d c x ∈ Img δ α := by
  obtain ⟨g, hg, rfl⟩ := mem_Img.1 hx
  refine mem_Img.2 ⟨g.comp (AddMonoidHom.mulLeft (lam c)), fun c' z => ?_, ?_⟩
  · show g (lam c * (rho c' * z)) = α.d c' (g (lam c * z))
    rw [← hg, mul_left_comm]
  · show ∑ i, α.a (δ.u i) (g (lam c * δ.v i)) = α.d c (∑ i, α.a (δ.u i) (g (δ.v i)))
    rw [cas_inv δ α g hg (lam c), α.d_sum]
    exact Finset.sum_congr rfl fun i _ => α.tgt _ _ _

theorem a_mem_Img (δ : Dual rho) (α : Act lam rho X) (z : A) (x : X) : α.a z x ∈ Img δ α := by
  refine mem_Img.2 ⟨(α.dHomL x).comp (δ.l.comp (AddMonoidHom.mulLeft z)), fun c z' => ?_, ?_⟩
  · show α.d (δ.l (z * (rho c * z'))) x = α.d c (α.d (δ.l (z * z')) x)
    rw [mul_left_comm, δ.lin, α.d_mul]
  · show ∑ i, α.a (δ.u i) (α.d (δ.l (z * δ.v i)) x) = α.a z x
    have e1 : ∀ i, α.a (δ.u i) (α.d (δ.l (z * δ.v i)) x) = α.a (rho (δ.l (z * δ.v i)) * δ.u i) x :=
      fun i => (α.src _ _ _).symm
    simp only [e1]
    rw [← α.a_suml, δ.exp1]

/-- Split-off at the sinks: an indecomposable outside the onto class is supported on the sinks, with zero arrows. -/
theorem split_sink [IsSemisimpleRing D] (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) (hi : Indec α)
    (hn : ¬ Onto β δ α) : (∀ x, α.d β.w x = 0) ∧ (∀ z x, α.a z x = 0) := by
  obtain ⟨π, hπ1, hπ2, hπ3⟩ := exists_proj α (Img δ α) (Img_d δ α)
  have hw0 : ∀ z x, α.d β.w (α.a z x) = 0 := fun z x => by rw [← α.tgt, β.hl, zero_mul, α.a_zerol]
  have haw : ∀ z x, α.a z (α.d β.w x) = α.a z x := fun z x => by rw [← α.src, β.hr, one_mul]
  have hI0 : ∀ y, y ∈ Img δ α → α.d β.w y = 0 := by
    intro y hy
    obtain ⟨g, _, rfl⟩ := mem_Img.1 hy
    rw [α.d_sum]
    exact Finset.sum_eq_zero fun i _ => hw0 _ _
  have hπ0 : ∀ y, α.d β.w (π y) = 0 := fun y => hI0 _ (hπ2 y)
  have haπ : ∀ z y, α.a z (π y) = 0 := fun z y => by rw [← haw, hπ0, α.a_zero]
  have hww : ∀ x, α.d β.w (α.d β.w x) = α.d β.w x := fun x => by rw [← α.d_mul, β.idem]
  have hcomm : ∀ c x, α.d β.w (α.d c x) = α.d c (α.d β.w x) := fun c x => by
    rw [← α.d_mul, mul_comm, α.d_mul]
  have hd : ∀ x, α.d β.w (α.d β.w x + π (x - α.d β.w x)) = α.d β.w x := fun x => by
    rw [α.d_add, hww, hπ0, add_zero]
  have he : Equi α α (α.dHom β.w + π.comp (AddMonoidHom.id X - α.dHom β.w)) := by
    refine ⟨fun c x => ?_, fun z x => ?_⟩
    · show α.d β.w (α.d c x) + π (α.d c x - α.d β.w (α.d c x)) =
        α.d c (α.d β.w x + π (x - α.d β.w x))
      rw [hcomm c x, ← α.d_sub, hπ1, α.d_add]
    · show α.d β.w (α.a z x) + π (α.a z x - α.d β.w (α.a z x)) =
        α.a z (α.d β.w x + π (x - α.d β.w x))
      rw [hw0, zero_add, sub_zero, hπ3 _ (a_mem_Img δ α z x), α.a_add, haw, haπ, add_zero]
  rcases hi.2 _ he (fun x => by
    show α.d β.w (α.d β.w x + π (x - α.d β.w x)) +
      π (α.d β.w x + π (x - α.d β.w x) - α.d β.w (α.d β.w x + π (x - α.d β.w x))) =
        α.d β.w x + π (x - α.d β.w x)
    rw [hd, add_sub_cancel_left, hπ3 _ (hπ2 _)]) with h0 | h1
  · have hz : ∀ x, α.d β.w x = 0 := fun x => by
      have h2 : α.d β.w x + π (x - α.d β.w x) = 0 := h0 x
      rw [← hd x, h2, α.d_zero]
    exact ⟨hz, fun z x => by rw [← haw, hz, α.a_zero]⟩
  · refine (hn fun x hx => ?_).elim
    have h2 : α.d β.w x + π (x - α.d β.w x) = x := h1 x
    rw [hx, zero_add, sub_zero] at h2
    have h3 : x ∈ Img δ α := h2 ▸ hπ2 x
    exact mem_Img.1 h3

/-- The part killed by the idempotent and by all arrows. -/
def Ker (β : Bip lam rho) (α' : Act rho lam X') : AddSubgroup X' where
  carrier := {y | α'.d β.w y = 0 ∧ ∀ z, α'.a z y = 0}
  zero_mem' := ⟨α'.d_zero _, fun z => α'.a_zero z⟩
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, fun z => ?_⟩
    · show α'.d β.w (x + y) = 0
      rw [α'.d_add, hx1, hy1, add_zero]
    · show α'.a z (x + y) = 0
      rw [α'.a_add, hx2, hy2, add_zero]
  neg_mem' := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨?_, fun z => ?_⟩
    · show α'.d β.w (-x) = 0
      rw [α'.d_neg, hx1, neg_zero]
    · show α'.a z (-x) = 0
      rw [α'.a_neg, hx2, neg_zero]

theorem mem_Ker {β : Bip lam rho} {α' : Act rho lam X'} {y : X'} :
    y ∈ Ker β α' ↔ (α'.d β.w y = 0 ∧ ∀ z, α'.a z y = 0) := Iff.rfl

/-- Split-off at the sources: an indecomposable outside the into class is supported on the reflected part, with
zero arrows. -/
theorem split_source [IsSemisimpleRing D] (β : Bip lam rho) (α' : Act rho lam X') (hi : Indec α')
    (hn : ¬ Into β α') : (∀ y, α'.d β.w y = 0) ∧ (∀ z y, α'.a z y = 0) := by
  have hcomm : ∀ c x, α'.d β.w (α'.d c x) = α'.d c (α'.d β.w x) := fun c x => by
    rw [← α'.d_mul, mul_comm, α'.d_mul]
  have hK : ∀ c y, y ∈ Ker β α' → α'.d c y ∈ Ker β α' := by
    intro c y hy
    obtain ⟨h1, h2⟩ := mem_Ker.1 hy
    refine mem_Ker.2 ⟨?_, fun z => ?_⟩
    · rw [hcomm, h1, α'.d_zero]
    · rw [← α'.src, h2]
  obtain ⟨π, hπ1, hπ2, hπ3⟩ := exists_proj α' (Ker β α') hK
  have hwa : ∀ z y, α'.d β.w (α'.a z y) = α'.a z y := fun z y => by rw [← α'.tgt, β.hr, one_mul]
  have he : Equi α' α' (π.comp (AddMonoidHom.id X' - α'.dHom β.w)) := by
    refine ⟨fun c y => ?_, fun z y => ?_⟩
    · show π (α'.d c y - α'.d β.w (α'.d c y)) = α'.d c (π (y - α'.d β.w y))
      rw [hcomm c y, ← α'.d_sub, hπ1]
    · show π (α'.a z y - α'.d β.w (α'.a z y)) = α'.a z (π (y - α'.d β.w y))
      rw [hwa, sub_self, map_zero, (mem_Ker.1 (hπ2 _)).2 z]
  rcases hi.2 _ he (fun y => by
    show π (π (y - α'.d β.w y) - α'.d β.w (π (y - α'.d β.w y))) = π (y - α'.d β.w y)
    rw [(mem_Ker.1 (hπ2 _)).1, sub_zero, hπ3 _ (hπ2 _)]) with h0 | h1
  · refine (hn fun y hy1 hy2 => ?_).elim
    have h2 : π (y - α'.d β.w y) = 0 := h0 y
    rw [hy1, sub_zero, hπ3 y (mem_Ker.2 ⟨hy1, hy2⟩)] at h2
    exact h2
  · have hall : ∀ y, y ∈ Ker β α' := fun y => by
      have h2 : π (y - α'.d β.w y) = y := h1 y
      exact h2 ▸ hπ2 _
    exact ⟨fun y => (mem_Ker.1 (hall y)).1, fun z y => (mem_Ker.1 (hall y)).2 z⟩

/-- Factoring an additive map through a surjection that kills at least as much. -/
theorem lift_surj {W : Type} [AddCommGroup W] (g : E →+ X) (gs : Function.Surjective g) (q : E →+ W)
    (hq : ∀ y, g y = 0 → q y = 0) : ∃ s : X →+ W, ∀ y, s (g y) = q y := by
  choose r hr using gs
  refine ⟨AddMonoidHom.mk' (fun x => q (r x)) (fun x x' => ?_), fun y => ?_⟩
  · have h1 : q (r (x + x') - (r x + r x')) = 0 := hq _ (by rw [map_sub, map_add, hr, hr, hr, sub_self])
    rw [map_sub, map_add, sub_eq_zero] at h1
    exact h1
  · show q (r (g y)) = q y
    have h1 : q (r (g y) - y) = 0 := hq _ (by rw [map_sub, hr, sub_self])
    rw [map_sub, sub_eq_zero] at h1
    exact h1

/-- An action supported on the sinks is rigid (over a semisimple `D`). -/
theorem rigid_sink [IsSemisimpleRing D] (β : Bip lam rho) (α : Act lam rho X) (h1 : ∀ x, α.d β.w x = 0) :
    Rigid α := by
  intro E _ ε f g hf hg fi gs ex
  have hE1 : ∀ y, ε.d β.w y = 0 := by
    intro y
    have h2 : g (ε.d β.w y) = 0 := by rw [hg.d, h1]
    obtain ⟨x, hx⟩ := (ex _).1 h2
    have h3 : ε.d β.w (ε.d β.w y) = ε.d β.w y := by rw [← ε.d_mul, β.idem]
    rw [← h3, ← hx, ← hf.d, h1, map_zero]
  have hEa : ∀ z y, ε.a z y = 0 := fun z y => by
    have h2 : ε.a z (ε.d β.w y) = ε.a z y := by rw [← ε.src, β.hr, one_mul]
    rw [← h2, hE1, ε.a_zero]
  have hXa : ∀ z x, α.a z x = 0 := fun z x => by
    have h2 : α.a z (α.d β.w x) = α.a z x := by rw [← α.src, β.hr, one_mul]
    rw [← h2, h1, α.a_zero]
  obtain ⟨π, hπ1, hπ2, hπ3⟩ := exists_proj ε f.range (by
    rintro c y ⟨x, rfl⟩
    exact ⟨α.d c x, hf.d c x⟩)
  obtain ⟨s, hs⟩ := lift_surj g gs (AddMonoidHom.id E - π) (fun y hy => by
    obtain ⟨x, hx⟩ := (ex _).1 hy
    show y - π y = 0
    rw [hπ3 y ⟨x, hx⟩, sub_self])
  refine ⟨s, ⟨fun c x => ?_, fun z x => ?_⟩, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := gs x
    rw [← hg.d, hs, hs]
    show ε.d c y - π (ε.d c y) = ε.d c (y - π y)
    rw [hπ1, ε.d_sub]
  · rw [hXa, map_zero, hEa]
  · obtain ⟨y, rfl⟩ := gs x
    rw [hs]
    show g (y - π y) = g y
    obtain ⟨x', hx'⟩ := hπ2 y
    rw [map_sub, ← hx', (ex _).2 ⟨x', rfl⟩, sub_zero]

end FAMIN

namespace FAMIN

/-- The colour idempotent of the reversed species: the complementary idempotent. -/
def Bip.swap {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} (β : Bip lam rho) : Bip rho lam where
  w := 1 - β.w
  idem := by
    have h : (1 - β.w) * (1 - β.w) = 1 - β.w - β.w + β.w * β.w := by ring
    rw [h, β.idem]
    ring
  hr := by rw [map_sub, map_one, β.hl, sub_zero]
  hl := by rw [map_sub, map_one, β.hr, sub_self]

/-- A finite product of fields is a semisimple ring. -/
theorem semisimple_pi {B : Type} [Finite B] (F : B → Type) [∀ i, Field (F i)] : IsSemisimpleRing (∀ i, F i) :=
  inferInstance

/-- The dual-basis datum of a finite field over a subfield: the trace form, a basis and its dual basis. -/
theorem field_dual (F L : Type) [Field F] [Field L] [Finite L] (φ : F →+* L) :
    ∃ (n : ℕ) (u v : Fin n → L) (l : L →+ F), (∀ c z, l (φ c * z) = c * l z) ∧
      (∀ z, ∑ i, φ (l (z * v i)) * u i = z) ∧ (∀ z, ∑ i, φ (l (u i * z)) * v i = z) := by
  letI : Algebra F L := φ.toAlgebra
  haveI : Finite F := Finite.of_injective φ φ.injective
  haveI : FiniteDimensional F L := Module.Finite.of_finite
  haveI : Algebra.IsSeparable F L := inferInstance
  have hB : (Algebra.traceForm F L).Nondegenerate := by
    first
      | exact traceForm_nondegenerate F L
      | exact Algebra.traceForm_nondegenerate F L
  let b : Module.Basis (Fin (Module.finrank F L)) F L := Module.finBasis F L
  let b' : Module.Basis (Fin (Module.finrank F L)) F L := (Algebra.traceForm F L).dualBasis hB b
  have hbb : (Algebra.traceForm F L).dualBasis hB b' = b :=
    LinearMap.BilinForm.dualBasis_dualBasis hB (Algebra.traceForm_isSymm F) b
  have hsm : ∀ (c : F) (z : L), φ c * z = c • z := fun c z => (Algebra.smul_def c z).symm
  refine ⟨Module.finrank F L, b', b, (Algebra.trace F L).toAddMonoidHom, ?_, ?_, ?_⟩
  · intro c z
    show Algebra.trace F L (φ c * z) = c * Algebra.trace F L z
    rw [hsm, map_smul, smul_eq_mul]
  · intro z
    have h := b'.sum_repr z
    have h2 : ∀ i, b'.repr z i = Algebra.trace F L (z * b i) := fun i => by
      rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
    calc ∑ i, φ ((Algebra.trace F L).toAddMonoidHom (z * b i)) * b' i
        = ∑ i, b'.repr z i • b' i := Finset.sum_congr rfl fun i _ => by
          rw [h2 i, ← hsm]
          rfl
      _ = z := h
  · intro z
    have h := b.sum_repr z
    have h2 : ∀ i, b.repr z i = Algebra.trace F L (b' i * z) := fun i => by
      have e1 : b.repr z i = ((Algebra.traceForm F L).dualBasis hB b').repr z i := by rw [hbb]
      rw [e1, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, mul_comm]
    calc ∑ i, φ ((Algebra.trace F L).toAddMonoidHom (b' i * z)) * b i
        = ∑ i, b.repr z i • b i := Finset.sum_congr rfl fun i _ => by
          rw [h2 i, ← hsm]
          rfl
      _ = z := h

/-- The dual-basis datum of a finite product of finite field extensions, indexed by the edges. -/
theorem pi_dual {B E : Type} [Fintype E] [DecidableEq E] [DecidableEq B] (FD : B → Type) (FA : E → Type)
    [∀ i, Field (FD i)] [∀ e, Field (FA e)] [∀ e, Finite (FA e)] (s : E → B) (φ : ∀ e, FD (s e) →+* FA e)
    (rho : (∀ i, FD i) →+* (∀ e, FA e)) (hrho : ∀ c e, rho c e = φ e (c (s e))) : Nonempty (Dual rho) := by
  choose n u v l hlin h1 h2 using fun e => field_dual (FD (s e)) (FA e) (φ e)
  let eqv : (Σ e, Fin (n e)) ≃ Fin (Fintype.card (Σ e, Fin (n e))) := Fintype.equivFin _
  let L : (∀ e, FA e) →+ (∀ i, FD i) :=
    AddMonoidHom.mk' (fun z => ∑ e, Pi.single (s e) (l e (z e))) (by
      intro z z'
      simp only [Pi.add_apply, map_add, Pi.single_add, Finset.sum_add_distrib])
  have hLs : ∀ (z : ∀ e, FA e) (e : E) (y : FA e), L (z * Pi.single e y) = Pi.single (s e) (l e (z e * y)) := by
    intro z e y
    show ∑ e'', Pi.single (s e'') (l e'' ((z * Pi.single e y) e'')) = _
    rw [Finset.sum_eq_single e]
    · rw [Pi.mul_apply, Pi.single_eq_same]
    · intro e'' _ hne
      rw [Pi.mul_apply, Pi.single_eq_of_ne hne, mul_zero, map_zero, Pi.single_zero]
    · intro h
      exact absurd (Finset.mem_univ e) h
  have hrs : ∀ (e : E) (x : FD (s e)), rho (Pi.single (s e) x) e = φ e x := by
    intro e x
    rw [hrho, Pi.single_eq_same]
  have key : ∀ (z : ∀ e, FA e) (U V : ∀ e, Fin (n e) → FA e),
      (∀ e, ∑ i, φ e (l e (z e * V e i)) * U e i = z e) →
      ∑ i : Fin (Fintype.card (Σ e, Fin (n e))),
        rho (L (z * Pi.single (eqv.symm i).1 (V _ (eqv.symm i).2))) * Pi.single (eqv.symm i).1 (U _ (eqv.symm i).2)
          = z := by
    intro z U V hUV
    rw [Equiv.sum_comp eqv.symm (fun x : Σ e, Fin (n e) => rho (L (z * Pi.single x.1 (V _ x.2))) * Pi.single x.1 (U _ x.2)),
      Fintype.sum_sigma]
    funext e'
    rw [Finset.sum_apply, Finset.sum_eq_single e']
    · rw [Finset.sum_apply]
      rw [← hUV e']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.mul_apply, Pi.single_eq_same, hLs, hrs]
    · intro e _ hne
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Pi.mul_apply, Pi.single_eq_of_ne (Ne.symm hne), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ e') h
  refine ⟨⟨Fintype.card (Σ e, Fin (n e)), fun i => Pi.single (eqv.symm i).1 (u _ (eqv.symm i).2),
    fun i => Pi.single (eqv.symm i).1 (v _ (eqv.symm i).2), L, ?_, ?_, ?_⟩⟩
  · intro c z
    show ∑ e, Pi.single (s e) (l e ((rho c * z) e)) = c * ∑ e, Pi.single (s e) (l e (z e))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Pi.mul_apply, hrho, hlin]
    funext i
    by_cases h : i = s e
    · subst h
      rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.mul_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
  · intro z
    exact key z u v (fun e => h1 e (z e))
  · intro z
    have hk := key z v u (fun e => by
      have := h2 e (z e)
      simpa only [mul_comm (z e)] using this)
    simpa only [mul_comm z] using hk

end FAMIN

namespace FAMIN

/-- Two actions with the same two operations are equal. -/
theorem Act.ext' {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} {X : Type} [AddCommGroup X]
    {α γ : Act lam rho X} (hd : α.d = γ.d) (ha : α.a = γ.a) : α = γ := by
  cases α
  cases γ
  cases hd
  cases ha
  rfl

end FAMIN

namespace FAMIN

section simples

variable {B : Type} [Fintype B] [DecidableEq B] {FD : B → Type} [∀ i, Field (FD i)]
  {A : Type} [CommRing A]

/-- Step B: the simple action at the vertex `j`: the field of the vertex, with zero arrows. -/
def simpleAct (lam rho : (∀ i, FD i) →+* A) (j : B) : Act lam rho (FD j) where
  d c x := c j * x
  a _ _ := 0
  d_add c x y := mul_add _ _ _
  d_addl c c' x := by
    show (c j + c' j) * x = c j * x + c' j * x
    exact add_mul _ _ _
  d_one x := by
    show (1 : FD j) * x = x
    exact one_mul x
  d_mul c c' x := by
    show (c j * c' j) * x = c j * (c' j * x)
    exact mul_assoc _ _ _
  a_add _ _ _ := (add_zero 0).symm
  a_addl _ _ _ := (add_zero 0).symm
  tgt c _ _ := (mul_zero _).symm
  src _ _ _ := rfl
  sq _ _ _ := rfl

/-- Step B: the vertex simple is indecomposable. -/
theorem simple_indec (lam rho : (∀ i, FD i) →+* A) (j : B) : Indec (simpleAct lam rho j) := by
  refine ⟨⟨(1 : FD j), one_ne_zero⟩, fun e he hee => ?_⟩
  have hlin : ∀ x : FD j, e x = x * e 1 := fun x => by
    have h2 : e ((Pi.single j x : ∀ i, FD i) j * 1) = (Pi.single j x : ∀ i, FD i) j * e 1 :=
      he.d (Pi.single j x) 1
    rw [Pi.single_eq_same, mul_one] at h2
    exact h2
  have h1 : e 1 * e 1 = e 1 := by
    have h := hee 1
    rw [hlin (e 1)] at h
    exact h
  have h0 : e 1 * (e 1 - 1) = 0 := by rw [mul_sub, h1, mul_one, sub_self]
  rcases mul_eq_zero.1 h0 with h | h
  · left
    intro x
    rw [hlin x, h, mul_zero]
  · right
    intro x
    rw [hlin x, sub_eq_zero.1 h, mul_one]

/-- Step B: the vertex simple at a vertex where the colour idempotent vanishes (a sink) is rigid. -/
theorem simple_rigid [IsSemisimpleRing (∀ i, FD i)] {lam rho : (∀ i, FD i) →+* A} (β : Bip lam rho) (j : B)
    (hj : β.w j = 0) : Rigid (simpleAct lam rho j) :=
  rigid_sink β _ (fun x => by
    show β.w j * x = 0
    rw [hj, zero_mul])

/-- Step B: an indecomposable action with zero arrows is the simple action at one vertex `j`; every element of the
vertex algebra that acts by zero vanishes at `j`. -/
theorem simple_unique [IsSemisimpleRing (∀ i, FD i)] {lam rho : (∀ i, FD i) →+* A} {X : Type} [AddCommGroup X]
    (α : Act lam rho X) (hi : Indec α) (ha : ∀ z x, α.a z x = 0) :
    ∃ j, Iso (simpleAct lam rho j) α ∧ ∀ w : (∀ i, FD i), (∀ x, α.d w x = 0) → w j = 0 := by
  obtain ⟨⟨x, hx⟩, hI⟩ := hi
  have hsum : ∑ i, α.d (Pi.single i 1) x = x := by
    have h1 : (∑ i, (Pi.single i (1 : FD i) : ∀ i, FD i)) = 1 := Finset.univ_sum_single (1 : ∀ i, FD i)
    have h2 : α.d (∑ i, (Pi.single i (1 : FD i) : ∀ i, FD i)) x = ∑ i, α.d (Pi.single i 1) x :=
      map_sum (α.dHomL x) _ _
    rw [h1, α.d_one] at h2
    exact h2.symm
  obtain ⟨j, hj⟩ : ∃ j, α.d (Pi.single j 1) x ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hx (hsum.symm.trans (Finset.sum_eq_zero fun i _ => hcon i))
  have hsm : ∀ (c : ∀ i, FD i) (b : FD j), c * Pi.single j b = Pi.single j (c j * b) := by
    intro c b
    funext i
    by_cases h : i = j
    · subst h
      rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.mul_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
  let y : X := α.d (Pi.single j 1) x
  let φ : FD j →+ X := (α.dHomL y).comp (AddMonoidHom.single FD j)
  have hφ : ∀ b, φ b = α.d (Pi.single j b) y := fun _ => rfl
  have k1 : ∀ c b, α.d c (φ b) = φ (c j * b) := fun c b => by
    rw [hφ, hφ, ← α.d_mul, hsm]
  have k2 : φ 1 = y := by
    show α.d (Pi.single j 1) (α.d (Pi.single j 1) x) = α.d (Pi.single j 1) x
    rw [← α.d_mul, hsm, Pi.single_eq_same, mul_one]
  have inj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun b hb => ?_
    by_contra hb0
    have h3 : α.d (Pi.single j b⁻¹) (φ b) = y := by
      rw [k1, Pi.single_eq_same, inv_mul_cancel₀ hb0, k2]
    rw [hb, α.d_zero] at h3
    exact hj h3.symm
  obtain ⟨π, hπ1, hπ2, hπ3⟩ := exists_proj α (AddMonoidHom.range φ) (fun c x' hx' => by
    obtain ⟨b, rfl⟩ := hx'
    exact ⟨c j * b, (k1 c b).symm⟩)
  have surj : Function.Surjective φ := by
    rcases hI π ⟨hπ1, fun z x' => by rw [ha, map_zero, ha]⟩ (fun x' => hπ3 _ (hπ2 x')) with h | h
    · exfalso
      have h4 : π y = y := hπ3 y ⟨1, k2⟩
      exact hj ((h y).symm.trans h4).symm
    · intro x'
      have h5 := hπ2 x'
      rw [h x'] at h5
      exact h5
  refine ⟨j, ⟨AddEquiv.ofBijective φ ⟨inj, surj⟩, ⟨fun c b => (k1 c b).symm, fun z b => ?_⟩⟩, fun w hw => ?_⟩
  · show φ 0 = α.a z (φ b)
    rw [map_zero, ha]
  · have h6 : φ (w j * 1) = 0 := by rw [← k1, hw]
    have h7 := (injective_iff_map_eq_zero φ).1 inj _ h6
    rwa [mul_one] at h7

end simples

end FAMIN

namespace FAMIN

section dims

variable {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} {X : Type} [AddCommGroup X]
  {X' : Type} [AddCommGroup X']

/-- Step C: the sink reflection of a finite action is finite. -/
theorem finite_plus [Finite A] [Finite X] (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) :
    Finite (Plus β δ α) := by
  haveI : Finite (A →+ X) := Finite.of_injective (fun g : A →+ X => (g : A → X)) DFunLike.coe_injective
  infer_instance

/-- Step C: the source reflection of a finite action is finite. -/
theorem finite_minus [Finite A] [Finite X'] (β : Bip lam rho) (α' : Act rho lam X') :
    Finite (Minus β α') := by
  haveI : Finite (A →+ X') := Finite.of_injective (fun g : A →+ X' => (g : A → X')) DFunLike.coe_injective
  haveI : Finite (T β α') := inferInstance
  exact Finite.of_surjective (QuotientAddGroup.mk' (N β α')) (QuotientAddGroup.mk'_surjective _)

/-- The part of an action fixed by an element of the vertex algebra (for a vertex idempotent: the vertex space). -/
def Act.node (α : Act lam rho X) (ε : D) : AddSubgroup X where
  carrier := {x | α.d ε x = x}
  zero_mem' := α.d_zero ε
  add_mem' := by
    intro x y (hx : α.d ε x = x) (hy : α.d ε y = y)
    show α.d ε (x + y) = x + y
    rw [α.d_add, hx, hy]
  neg_mem' := by
    intro x (hx : α.d ε x = x)
    show α.d ε (-x) = -x
    rw [α.d_neg, hx]

/-- The source-side linear maps out of the arrow bimodule that are supported at `ε` on the target side. -/
def Hsub (α : Act lam rho X) (ε : D) : AddSubgroup (A →+ X) where
  carrier := {g | (∀ c z, g (rho c * z) = α.d c (g z)) ∧ ∀ z, g (lam ε * z) = g z}
  zero_mem' := ⟨fun c _ => (α.d_zero c).symm, fun _ => rfl⟩
  add_mem' := by
    rintro g g' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun c z => ?_, fun z => ?_⟩
    · show g (rho c * z) + g' (rho c * z) = α.d c (g z + g' z)
      rw [α.d_add, h1, h1']
    · show g (lam ε * z) + g' (lam ε * z) = g z + g' z
      rw [h2, h2']
  neg_mem' := by
    rintro g ⟨h1, h2⟩
    refine ⟨fun c z => ?_, fun z => ?_⟩
    · show -(g (rho c * z)) = α.d c (-(g z))
      rw [α.d_neg, h1]
    · show -(g (lam ε * z)) = -(g z)
      rw [h2]

theorem mem_Hsub {α : Act lam rho X} {ε : D} {g : A →+ X} :
    g ∈ Hsub α ε ↔ ((∀ c z, g (rho c * z) = α.d c (g z)) ∧ ∀ z, g (lam ε * z) = g z) := Iff.rfl

/-- The collected incoming map on the maps supported at `ε`. -/
def qmap (δ : Dual rho) (α : Act lam rho X) (ε : D) : Hsub α ε →+ X :=
  AddMonoidHom.mk' (fun g => ∑ i, α.a (δ.u i) (g.1 (δ.v i))) (by
    intro g g'
    show ∑ i, α.a (δ.u i) (g.1 (δ.v i) + g'.1 (δ.v i)) = _
    simp only [α.a_add, Finset.sum_add_distrib])

/-- Step C, the sink formula in counting form: for an action of the onto class and an idempotent `ε` of the vertex
algebra supported on the sinks, the `ε`-part of the sink reflection times the `ε`-part of the action has as many
elements as the group of source-side linear maps out of the arrow bimodule supported at `ε`. -/
theorem card_plus_sink [Finite A] [Finite X] (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X)
    (h : Onto β δ α) (ε : D) (hε : ε * ε = ε) (hw : ε * β.w = 0) :
    Nat.card ((plusAct β δ α).node ε) * Nat.card (α.node ε) = Nat.card (Hsub α ε) := by
  haveI : Finite (A →+ X) := Finite.of_injective (fun g : A →+ X => (g : A → X)) DFunLike.coe_injective
  have hq : ∀ g : Hsub α ε, α.d ε (qmap δ α ε g) = qmap δ α ε g := by
    intro g
    obtain ⟨h1, h2⟩ := mem_Hsub.1 g.2
    show α.d ε (∑ i, α.a (δ.u i) (g.1 (δ.v i))) = ∑ i, α.a (δ.u i) (g.1 (δ.v i))
    rw [α.d_sum]
    have e1 : ∀ i, α.d ε (α.a (δ.u i) (g.1 (δ.v i))) = α.a (lam ε * δ.u i) (g.1 (δ.v i)) :=
      fun i => (α.tgt _ _ _).symm
    simp only [e1]
    rw [← cas_inv δ α g.1 h1 (lam ε)]
    simp only [h2]
  have hrange : (qmap δ α ε).range = α.node ε := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact hq g
    · intro (hx : α.d ε x = x)
      have hwx : α.d β.w x = 0 := by
        rw [← hx, ← α.d_mul, mul_comm, hw, α.d_zerol]
      obtain ⟨g0, hg0, hsum⟩ := h x hwx
      refine ⟨⟨g0.comp (AddMonoidHom.mulLeft (lam ε)), mem_Hsub.2 ⟨?_, ?_⟩⟩, ?_⟩
      · intro c z
        show g0 (lam ε * (rho c * z)) = α.d c (g0 (lam ε * z))
        rw [mul_left_comm, hg0]
      · intro z
        show g0 (lam ε * (lam ε * z)) = g0 (lam ε * z)
        rw [← mul_assoc, ← map_mul, hε]
      · show ∑ i, α.a (δ.u i) (g0 (lam ε * δ.v i)) = x
        rw [cas_inv δ α g0 hg0 (lam ε)]
        have e1 : ∀ i, α.a (lam ε * δ.u i) (g0 (δ.v i)) = α.d ε (α.a (δ.u i) (g0 (δ.v i))) :=
          fun i => α.tgt _ _ _
        simp only [e1]
        rw [← α.d_sum, hsum, hx]
  have hk : Nat.card (qmap δ α ε).ker = Nat.card ((plusAct β δ α).node ε) := by
    let F : (qmap δ α ε).ker → (plusAct β δ α).node ε := fun k =>
      ⟨⟨((0 : X), k.1.1), mem_Plus.2 ⟨α.d_zero _, (mem_Hsub.1 k.1.2).1, AddMonoidHom.mem_ker.1 k.2⟩⟩, by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact α.d_zero ε
        · exact AddMonoidHom.ext fun z => (mem_Hsub.1 k.1.2).2 z⟩
    refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
    · intro k k' hkk
      have h3 : k.1.1 = k'.1.1 := congrArg (fun p : (plusAct β δ α).node ε => p.1.1.2) hkk
      exact Subtype.ext (Subtype.ext h3)
    · intro p
      obtain ⟨hp1, hp2, hp3⟩ := mem_Plus.1 p.1.2
      have hpn : (plusAct β δ α).d ε p.1 = p.1 := p.2
      have hx0 : p.1.1.1 = 0 := by
        have h4 : α.d ε p.1.1.1 = p.1.1.1 := congrArg (fun q : Plus β δ α => q.1.1) hpn
        rw [← h4, ← hp1, ← α.d_mul, hw, α.d_zerol]
      have hg : ∀ z, p.1.1.2 (lam ε * z) = p.1.1.2 z := fun z =>
        congrArg (fun q : Plus β δ α => q.1.2 z) hpn
      refine ⟨⟨⟨p.1.1.2, mem_Hsub.2 ⟨hp2, hg⟩⟩, AddMonoidHom.mem_ker.2 hp3⟩, ?_⟩
      exact Subtype.ext (Subtype.ext (Prod.ext hx0.symm rfl))
  have hc : Nat.card (qmap δ α ε).ker * Nat.card (qmap δ α ε).range = Nat.card (Hsub α ε) := by
    first
      | exact AddMonoidHom.card_ker_mul_card_range (qmap δ α ε)
      | (rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (qmap δ α ε).ker,
          Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (qmap δ α ε)).toEquiv, mul_comm])
  rw [← hc, hk, hrange]

/-- Step C, the unreflected colour: for an idempotent `ε` of the vertex algebra supported on the sources, the
`ε`-part of the sink reflection is the `ε`-part of the action. -/
theorem card_plus_source (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) (ε : D) (hw : ε * β.w = ε) :
    Nat.card ((plusAct β δ α).node ε) = Nat.card (α.node ε) := by
  have hl : lam ε = 0 := by rw [← hw, map_mul, β.hl, mul_zero]
  let F : (plusAct β δ α).node ε → α.node ε := fun p =>
    ⟨p.1.1.1, congrArg (fun q : Plus β δ α => q.1.1) (show (plusAct β δ α).d ε p.1 = p.1 from p.2)⟩
  have hg0 : ∀ p : (plusAct β δ α).node ε, p.1.1.2 = 0 := by
    intro p
    refine AddMonoidHom.ext fun z => ?_
    have h1 : p.1.1.2 (lam ε * z) = p.1.1.2 z :=
      congrArg (fun q : Plus β δ α => q.1.2 z) (show (plusAct β δ α).d ε p.1 = p.1 from p.2)
    rw [← h1, hl, zero_mul, map_zero]
    rfl
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro p p' hpp
    have h1 : p.1.1.1 = p'.1.1.1 := congrArg (fun x : α.node ε => x.1) hpp
    exact Subtype.ext (Subtype.ext (Prod.ext h1 ((hg0 p).trans (hg0 p').symm)))
  · intro x
    have hx : α.d ε x.1 = x.1 := x.2
    have hwx : α.d β.w x.1 = x.1 := by
      have h2 : α.d β.w (α.d ε x.1) = α.d ε x.1 := by rw [← α.d_mul, mul_comm, hw]
      rw [hx] at h2
      exact h2
    refine ⟨⟨⟨(x.1, 0), mem_Plus.2 ⟨hwx, fun c _ => (α.d_zero c).symm,
      Finset.sum_eq_zero fun i _ => α.a_zero _⟩⟩, ?_⟩, ?_⟩
    · exact Subtype.ext (Prod.ext hx (AddMonoidHom.ext fun _ => rfl))
    · exact Subtype.ext rfl

end dims

end FAMIN

namespace FAMIN

section dims2

variable {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} {X : Type} [AddCommGroup X]
  {X' : Type} [AddCommGroup X'] {Y : Type} [AddCommGroup Y]

/-- Isomorphic actions have vertex parts of the same size. -/
theorem card_node_iso {α : Act lam rho X} {γ : Act lam rho Y} (h : Iso α γ) (ε : D) :
    Nat.card (α.node ε) = Nat.card (γ.node ε) := by
  obtain ⟨e, he⟩ := h
  let F : α.node ε → γ.node ε := fun x =>
    ⟨e x.1, show γ.d ε (e x.1) = e x.1 from (he.d ε x.1).symm.trans (congrArg e x.2)⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro x x' hxx
    exact Subtype.ext (e.injective (congrArg (fun y : γ.node ε => y.1) hxx))
  · intro y
    have hy : γ.d ε y.1 = y.1 := y.2
    refine ⟨⟨e.symm y.1, ?_⟩, Subtype.ext (e.apply_symm_apply y.1)⟩
    show α.d ε (e.symm y.1) = e.symm y.1
    apply e.injective
    have h1 : e (α.d ε (e.symm y.1)) = γ.d ε (e (e.symm y.1)) := he.d ε (e.symm y.1)
    rw [h1, e.apply_symm_apply, hy]

/-- The source reflection of an action of the into class lies in the onto class. -/
theorem minus_onto (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (h : Into β α') :
    Onto β δ (minusAct β δ α') := (reflMinus β δ α' h).onto

/-- The second round trip as an isomorphism of actions. -/
theorem iso_plus_minus (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (h : Into β α') :
    Iso α' (plusAct β δ (minusAct β δ α')) := by
  obtain ⟨e, hd, ha⟩ := G1_plus_minus β δ α' h
  exact ⟨e, ⟨hd, ha⟩⟩

/-- The first round trip as an isomorphism of actions. -/
theorem iso_minus_plus (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) (h : Onto β δ α) :
    Iso (minusAct β δ (plusAct β δ α)) α := by
  obtain ⟨e, hd, ha⟩ := G1_minus_plus β δ α h
  exact ⟨e, ⟨hd, ha⟩⟩

end dims2

end FAMIN

namespace FAMIN

section classes

variable {B : Type} [Fintype B] [DecidableEq B] {FD : B → Type} [∀ i, Field (FD i)] {A : Type} [CommRing A]

/-- A species with its dual data: the target-side and source-side maps, the colour idempotent of the sources and
the dual-basis data on both sides. -/
structure Sys (FD : B → Type) [∀ i, Field (FD i)] (A : Type) [CommRing A] where
  lam : (∀ i, FD i) →+* A
  rho : (∀ i, FD i) →+* A
  β : Bip lam rho
  δ : Dual rho
  δ' : Dual lam

/-- The reversed species. -/
def Sys.swap (s : Sys FD A) : Sys FD A := ⟨s.rho, s.lam, s.β.swap, s.δ', s.δ⟩

/-- Step E: the class of the actions obtained from the simple action at the vertex `j`, a sink of the species
reversed `r` times, by `r` source reflections. -/
def Cls (j : B) : ℕ → ∀ (s : Sys FD A) (X : Type) [AddCommGroup X], Act s.lam s.rho X → Prop
  | 0, s, _, _, α => s.β.w j = 0 ∧ Iso (simpleAct s.lam s.rho j) α
  | r + 1, s, _, _, α => ∃ (X' : Type) (_ : AddCommGroup X') (α' : Act s.rho s.lam X'),
      Cls j r s.swap X' α' ∧ Into s.β α' ∧ Iso (minusAct s.β s.δ α') α

/-- Step E: the members of a class are indecomposable. -/
theorem Cls.indec (j : B) : ∀ (r : ℕ) (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X),
    Cls j r s X α → Indec α
  | 0, s, _, _, _, h => Indec.of_iso h.2 (simple_indec s.lam s.rho j)
  | r + 1, s, _, _, _, h => by
    obtain ⟨X', _, α', hc, hin, hiso⟩ := h
    exact Indec.of_iso hiso (indec_minus s.β s.δ α' hin (Cls.indec j r s.swap X' α' hc))

/-- Step E: the members of a class are rigid. -/
theorem Cls.rigid [IsSemisimpleRing (∀ i, FD i)] (j : B) :
    ∀ (r : ℕ) (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X), Cls j r s X α → Rigid α
  | 0, s, _, _, _, h => Rigid.of_iso h.2 (simple_rigid s.β j h.1)
  | r + 1, s, _, _, _, h => by
    obtain ⟨X', _, α', hc, hin, hiso⟩ := h
    exact Rigid.of_iso hiso (rigid_minus s.β s.δ α' hin (Cls.rigid j r s.swap X' α' hc))

/-- Step E: the members of a class are finite. -/
theorem Cls.finite [Finite A] [∀ i, Finite (FD i)] (j : B) :
    ∀ (r : ℕ) (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X), Cls j r s X α → Finite X
  | 0, _, _, _, _, h => by
    obtain ⟨e, _⟩ := h.2
    exact Finite.of_equiv _ e.toEquiv
  | r + 1, s, _, _, _, h => by
    obtain ⟨X', _, α', hc, _, hiso⟩ := h
    haveI : Finite X' := Cls.finite j r s.swap X' α' hc
    haveI := finite_minus s.β α'
    obtain ⟨e, _⟩ := hiso
    exact Finite.of_equiv _ e.toEquiv

/-- Step E: any two members of a class are isomorphic. -/
theorem Cls.unique (j : B) : ∀ (r : ℕ) (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X)
    (Y : Type) [AddCommGroup Y] (γ : Act s.lam s.rho Y), Cls j r s X α → Cls j r s Y γ → Iso α γ
  | 0, _, _, _, _, _, _, _, h, h' => Iso.trans (Iso.symm h.2) h'.2
  | r + 1, s, _, _, _, _, _, _, h, h' => by
    obtain ⟨X', _, α', hc, _, hiso⟩ := h
    obtain ⟨Y', _, γ', hc', _, hiso'⟩ := h'
    exact Iso.trans (Iso.symm hiso)
      (Iso.trans (Iso.minus s.β s.δ (Cls.unique j r s.swap X' α' Y' γ' hc hc')) hiso')

/-- Step E, the forward step of the coverage: an action of the onto class whose sink reflection lies in the class
of `r` steps (for the reversed species) lies in the class of `r + 1` steps. -/
theorem Cls.step (j : B) (r : ℕ) (s : Sys FD A) {X : Type} [AddCommGroup X] (α : Act s.lam s.rho X)
    (ho : Onto s.β s.δ α) (h : Cls j r s.swap (Plus s.β s.δ α) (plusAct s.β s.δ α)) : Cls j (r + 1) s X α :=
  ⟨Plus s.β s.δ α, inferInstance, plusAct s.β s.δ α, h, fun y hw ha => plus_into s.β s.δ α y hw ha,
    iso_minus_plus s.β s.δ α ho⟩

/-- Step E, the base of the coverage: an indecomposable action outside the onto class lies in the class of zero
steps of one sink. -/
theorem Cls.base [IsSemisimpleRing (∀ i, FD i)] (s : Sys FD A) {X : Type} [AddCommGroup X]
    (α : Act s.lam s.rho X) (hi : Indec α) (hn : ¬ Onto s.β s.δ α) : ∃ j, Cls j 0 s X α := by
  obtain ⟨hw, ha⟩ := split_sink s.β s.δ α hi hn
  obtain ⟨j, hiso, hj⟩ := simple_unique α hi ha
  exact ⟨j, hj s.β.w hw, hiso⟩

end classes

end FAMIN

namespace FAMIN

section cover

variable {B : Type} [Fintype B] [DecidableEq B] {FD : B → Type} [∀ i, Field (FD i)] {A : Type} [CommRing A]

/-- Step E, coverage reduced to a stopping bound: let `P s X α n` be any property of finite indecomposable actions
("the forward procedure stops within `n` steps") that forbids the onto class at `n = 0` and passes from `n + 1` to `n`
along the sink reflection of an action of the onto class. Then every finite indecomposable action with `P` for some
`n` lies in a class `Cls j r` with `r ≤ n`. -/
theorem Cls.cover [IsSemisimpleRing (∀ i, FD i)] [Finite A]
    (P : ∀ (s : Sys FD A) (X : Type) [AddCommGroup X], Act s.lam s.rho X → ℕ → Prop)
    (hzero : ∀ (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X),
      Finite X → Indec α → P s X α 0 → ¬ Onto s.β s.δ α)
    (hstep : ∀ (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X) (n : ℕ),
      Finite X → Indec α → P s X α (n + 1) → Onto s.β s.δ α →
        P s.swap (Plus s.β s.δ α) (plusAct s.β s.δ α) n) :
    ∀ (n : ℕ) (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X),
      Finite X → Indec α → P s X α n → ∃ j r, r ≤ n ∧ Cls j r s X α
  | 0, s, X, _, α, hf, hi, hp => by
    obtain ⟨j, hj⟩ := Cls.base s α hi (hzero s X α hf hi hp)
    exact ⟨j, 0, le_refl 0, hj⟩
  | n + 1, s, X, _, α, hf, hi, hp => by
    by_cases ho : Onto s.β s.δ α
    · haveI := hf
      obtain ⟨j, r, hr, hc⟩ := Cls.cover P hzero hstep n s.swap (Plus s.β s.δ α) (plusAct s.β s.δ α)
        (finite_plus s.β s.δ α) (indec_plus s.β s.δ α ho hi) (hstep s X α n hf hi hp ho)
      exact ⟨j, r + 1, Nat.succ_le_succ hr, Cls.step j r s α ho hc⟩
    · obtain ⟨j, hj⟩ := Cls.base s α hi ho
      exact ⟨j, 0, Nat.zero_le _, hj⟩

end cover

end FAMIN

namespace FAMIN

/-- Two colour idempotents with the same element are equal. -/
theorem Bip.ext' {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} {β γ : Bip lam rho}
    (h : β.w = γ.w) : β = γ := by
  cases β
  cases γ
  cases h
  rfl

/-- Reversing the colour idempotent twice gives it back: `1 - (1 - w) = w`. -/
theorem Bip.swap_swap {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} (β : Bip lam rho) :
    β.swap.swap = β := Bip.ext' (sub_sub_cancel 1 β.w)

/-- Step E, first point: the reversal of a species with dual data is an involution. -/
theorem Sys.swap_swap {B : Type} [Fintype B] [DecidableEq B] {FD : B → Type} [∀ i, Field (FD i)] {A : Type}
    [CommRing A] (s : Sys FD A) : s.swap.swap = s := by
  cases s with
  | mk lam rho β δ δ' =>
    show (⟨lam, rho, β.swap.swap, δ, δ'⟩ : Sys FD A) = ⟨lam, rho, β, δ, δ'⟩
    rw [Bip.swap_swap]

end FAMIN

namespace FAMIN

section count

variable {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} {X : Type} [AddCommGroup X]

/-- The part of an action fixed by the zero element is the zero group. -/
theorem card_node_zero (α : Act lam rho X) : Nat.card (α.node 0) = 1 := by
  haveI : Subsingleton (α.node 0) := ⟨fun x y => Subtype.ext (by
    have hx : α.d 0 x.1 = x.1 := x.2
    have hy : α.d 0 y.1 = y.1 := y.2
    rw [← hx, ← hy, α.d_zerol, α.d_zerol])⟩
  exact Nat.card_of_subsingleton (0 : α.node 0)

/-- Step C3, the general count: let `v i` be a finite family in the arrow bimodule with source-linear coordinate maps
`cf i` (expansion `c1`, linearity `c2`), and `η i` elements of the vertex algebra such that the coordinates are
orthogonal relative to `η` (`c3`) and the target-side support at `ε` is the source-side support at `η i` (`c4`, `c5`).
Then the source-linear maps supported at `ε` correspond to the families `x i` with `x i` fixed by `η i`. -/
theorem card_Hsub {ι : Type} [Fintype ι] [DecidableEq ι] (α : Act lam rho X) (ε : D)
    (v : ι → A) (cf : ι → A →+ D) (η : ι → D)
    (c1 : ∀ z, ∑ i, rho (cf i z) * v i = z)
    (c2 : ∀ i c z, cf i (rho c * z) = c * cf i z)
    (c3 : ∀ i k, cf i (v k) * η i = if i = k then η i else 0)
    (c4 : ∀ i, lam ε * v i = rho (η i) * v i)
    (c5 : ∀ i z, cf i (lam ε * z) = η i * cf i z) :
    Nat.card (Hsub α ε) = ∏ i, Nat.card (α.node (η i)) := by
  have hmem : ∀ (g : Hsub α ε) (i : ι), α.d (η i) (g.1 (v i)) = g.1 (v i) := by
    intro g i
    obtain ⟨h1, h2⟩ := mem_Hsub.mp g.2
    rw [← h1, ← c4, h2]
  let Φ : Hsub α ε → (∀ i, α.node (η i)) := fun g i => ⟨g.1 (v i), hmem g i⟩
  have hexp : ∀ (g : Hsub α ε) (z : A), g.1 z = ∑ i, α.d (cf i z) (g.1 (v i)) := by
    intro g z
    obtain ⟨h1, _⟩ := mem_Hsub.mp g.2
    have e : g.1 z = g.1 (∑ i, rho (cf i z) * v i) := by rw [c1 z]
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun i _ => h1 _ _
  have hinj : Function.Injective Φ := by
    intro g g' hgg
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro z
    rw [hexp g z, hexp g' z]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : (Φ g i).1 = (Φ g' i).1 := by rw [hgg]
    exact congrArg (α.d (cf i z)) hval
  have hsurj : Function.Surjective Φ := by
    intro x
    have hx : ∀ i, α.d (η i) (x i).1 = (x i).1 := fun i => (x i).2
    let g : A →+ X := AddMonoidHom.mk' (fun z => ∑ i, α.d (cf i z) (x i).1) (by
      intro z z'
      simp only [map_add, α.d_addl, Finset.sum_add_distrib])
    have hg : g ∈ Hsub α ε := by
      refine mem_Hsub.mpr ⟨fun c z => ?_, fun z => ?_⟩
      · show ∑ i, α.d (cf i (rho c * z)) (x i).1 = α.d c (∑ i, α.d (cf i z) (x i).1)
        rw [α.d_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [c2, α.d_mul]
      · show ∑ i, α.d (cf i (lam ε * z)) (x i).1 = ∑ i, α.d (cf i z) (x i).1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [c5, mul_comm, α.d_mul, hx]
    refine ⟨⟨g, hg⟩, ?_⟩
    funext k
    apply Subtype.ext
    show ∑ i, α.d (cf i (v k)) (x i).1 = (x k).1
    rw [Finset.sum_eq_single k]
    · have h := c3 k k
      rw [if_pos rfl] at h
      calc α.d (cf k (v k)) (x k).1 = α.d (cf k (v k)) (α.d (η k) (x k).1) := by rw [hx k]
        _ = α.d (cf k (v k) * η k) (x k).1 := (α.d_mul _ _ _).symm
        _ = (x k).1 := by rw [h, hx k]
    · intro i _ hne
      calc α.d (cf i (v k)) (x i).1 = α.d (cf i (v k)) (α.d (η i) (x i).1) := by rw [hx i]
        _ = α.d (cf i (v k) * η i) (x i).1 := (α.d_mul _ _ _).symm
        _ = 0 := by rw [c3 i k, if_neg hne, α.d_zerol]
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩), Nat.card_pi]

end count

section countpi

variable {B E : Type} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] (FD : B → Type) (FA : E → Type)
  [∀ i, Field (FD i)] [∀ e, Field (FA e)] [∀ e, Finite (FA e)] (s t : E → B)
  (φs : ∀ e, FD (s e) →+* FA e) (φt : ∀ e, FD (t e) →+* FA e)
  (lam rho : (∀ i, FD i) →+* (∀ e, FA e))

/-- Step C3, the edge count: for a species whose arrow bimodule is a finite product of fields indexed by the edges,
the edge `e` running from `s e` to `t e`, with the source-side degree `r e`, the source-linear maps out of the arrow
bimodule into an action that are supported at the vertex `j` are as many as the product, over the edges `e` into `j`,
of the `r e`-th power of the size of the vertex part at the source of `e`. -/
theorem card_Hsub_pi (hrho : ∀ c e, rho c e = φs e (c (s e))) (hlam : ∀ c e, lam c e = φt e (c (t e)))
    (r : E → ℕ) (hr : ∀ e, Nat.card (FA e) = Nat.card (FD (s e)) ^ r e)
    {X : Type} [AddCommGroup X] (α : Act lam rho X) (j : B) :
    Nat.card (Hsub α (Pi.single j 1)) =
      ∏ e ∈ Finset.univ.filter (fun e => t e = j), Nat.card (α.node (Pi.single (s e) 1)) ^ r e := by
  letI alg : ∀ e, Algebra (FD (s e)) (FA e) := fun e => (φs e).toAlgebra
  haveI finF : ∀ e, Finite (FD (s e)) := fun e => Finite.of_injective (φs e) (φs e).injective
  haveI fd : ∀ e, FiniteDimensional (FD (s e)) (FA e) := fun e => Module.Finite.of_finite
  let n : E → ℕ := fun e => Module.finrank (FD (s e)) (FA e)
  let b : ∀ e, Module.Basis (Fin (n e)) (FD (s e)) (FA e) := fun e => Module.finBasis (FD (s e)) (FA e)
  have hsm : ∀ (e : E) (c : FD (s e)) (z : FA e), φs e c * z = c • z := fun e c z => (Algebra.smul_def c z).symm
  have hn : ∀ e, n e = r e := by
    intro e
    haveI : Fintype (FD (s e)) := Fintype.ofFinite _
    haveI : Fintype (FA e) := Fintype.ofFinite _
    have h1 : Nat.card (FA e) = Nat.card (FD (s e)) ^ n e := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Module.card_eq_pow_finrank
    have h2 : 1 < Nat.card (FD (s e)) := Finite.one_lt_card
    exact Nat.pow_right_injective h2 (h1.symm.trans (hr e))
  let v : (Σ e, Fin (n e)) → (∀ e, FA e) := fun p => Pi.single p.1 (b p.1 p.2)
  let cf : (Σ e, Fin (n e)) → (∀ e, FA e) →+ (∀ i, FD i) := fun p =>
    AddMonoidHom.mk' (fun z => Pi.single (s p.1) ((b p.1).repr (z p.1) p.2)) (by
      intro z z'
      rw [Pi.add_apply, map_add, Finsupp.add_apply, Pi.single_add])
  let ηE : E → (∀ i, FD i) := fun e => if t e = j then Pi.single (s e) 1 else 0
  have c1 : ∀ z : (∀ e, FA e), ∑ p : Σ e, Fin (n e), rho (cf p z) * v p = z := by
    intro z
    rw [Fintype.sum_sigma]
    funext e'
    rw [Finset.sum_apply, Finset.sum_eq_single e']
    · rw [Finset.sum_apply]
      calc ∑ i : Fin (n e'), (rho (cf ⟨e', i⟩ z) * v ⟨e', i⟩) e'
          = ∑ i : Fin (n e'), (b e').repr (z e') i • b e' i := Finset.sum_congr rfl fun i _ => by
            show rho (Pi.single (s e') ((b e').repr (z e') i)) e' * (Pi.single e' (b e' i) : ∀ e, FA e) e' = _
            rw [hrho, Pi.single_eq_same, Pi.single_eq_same, hsm]
        _ = z e' := (b e').sum_repr (z e')
    · intro e _ hne
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      show rho (cf ⟨e, i⟩ z) e' * (Pi.single e (b e i) : ∀ e, FA e) e' = 0
      rw [Pi.single_eq_of_ne (Ne.symm hne), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ e') h
  have c2 : ∀ (p : Σ e, Fin (n e)) (c : ∀ i, FD i) (z : ∀ e, FA e), cf p (rho c * z) = c * cf p z := by
    intro p c z
    show Pi.single (s p.1) ((b p.1).repr ((rho c * z) p.1) p.2) =
      c * Pi.single (s p.1) ((b p.1).repr (z p.1) p.2)
    rw [Pi.mul_apply, hrho, hsm, map_smul, Finsupp.smul_apply, smul_eq_mul]
    funext i
    by_cases h : i = s p.1
    · subst h
      rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.mul_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
  have c3 : ∀ p q : Σ e, Fin (n e), cf p (v q) * ηE p.1 = if p = q then ηE p.1 else 0 := by
    rintro ⟨e, i⟩ ⟨e', k⟩
    show Pi.single (s e) ((b e).repr ((Pi.single e' (b e' k) : ∀ e, FA e) e) i) * ηE e = _
    by_cases he : e = e'
    · subst he
      rw [Pi.single_eq_same, Module.Basis.repr_self_apply]
      by_cases hik : k = i
      · subst hik
        rw [if_pos rfl, if_pos rfl]
        show Pi.single (s e) 1 * (if t e = j then Pi.single (s e) 1 else 0) =
          if t e = j then Pi.single (s e) 1 else 0
        split_ifs
        · rw [← Pi.single_mul, mul_one]
        · rw [mul_zero]
      · rw [if_neg hik, Pi.single_zero, zero_mul, if_neg]
        intro h
        exact hik (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
    · rw [Pi.single_eq_of_ne he, map_zero, Finsupp.zero_apply, Pi.single_zero, zero_mul, if_neg]
      intro h
      exact he (congrArg Sigma.fst h)
  have c4 : ∀ p : Σ e, Fin (n e), lam (Pi.single j 1) * v p = rho (ηE p.1) * v p := by
    rintro ⟨e, i⟩
    funext e'
    show lam (Pi.single j 1) e' * (Pi.single e (b e i) : ∀ e, FA e) e' =
      rho (ηE e) e' * (Pi.single e (b e i) : ∀ e, FA e) e'
    by_cases he : e' = e
    · subst he
      rw [hlam, hrho]
      show φt e' ((Pi.single j 1 : ∀ i, FD i) (t e')) * _ =
        φs e' ((if t e' = j then Pi.single (s e') 1 else 0 : ∀ i, FD i) (s e')) * _
      by_cases htj : t e' = j
      · have h1 : (Pi.single j 1 : ∀ i, FD i) (t e') = 1 := by
          rw [← htj]
          exact Pi.single_eq_same _ _
        rw [if_pos htj, h1, Pi.single_eq_same, Pi.single_eq_same, map_one, map_one]
      · have h0 : (Pi.single j 1 : ∀ i, FD i) (t e') = 0 := Pi.single_eq_of_ne htj _
        rw [if_neg htj, h0, Pi.zero_apply, map_zero, map_zero]
    · rw [Pi.single_eq_of_ne he, mul_zero, mul_zero]
  have c5 : ∀ (p : Σ e, Fin (n e)) (z : ∀ e, FA e), cf p (lam (Pi.single j 1) * z) = ηE p.1 * cf p z := by
    rintro ⟨e, i⟩ z
    show Pi.single (s e) ((b e).repr ((lam (Pi.single j 1) * z) e) i) =
      (if t e = j then Pi.single (s e) 1 else 0) * Pi.single (s e) ((b e).repr (z e) i)
    rw [Pi.mul_apply, hlam]
    by_cases htj : t e = j
    · have h1 : (Pi.single j 1 : ∀ i, FD i) (t e) = 1 := by
        rw [← htj]
        exact Pi.single_eq_same _ _
      rw [if_pos htj, h1, map_one, one_mul, ← Pi.single_mul, one_mul]
    · have h0 : (Pi.single j 1 : ∀ i, FD i) (t e) = 0 := Pi.single_eq_of_ne htj _
      simp only [if_neg htj, h0, map_zero, zero_mul, Finsupp.zero_apply, Pi.single_zero]
  rw [card_Hsub α (Pi.single j 1) v cf (fun p => ηE p.1) c1 c2 c3 c4 c5, Fintype.prod_sigma, Finset.prod_filter]
  refine Finset.prod_congr rfl fun e _ => ?_
  dsimp only
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hn e]
  show Nat.card (α.node (if t e = j then Pi.single (s e) 1 else 0)) ^ r e = _
  split_ifs with h
  · rfl
  · rw [card_node_zero, one_pow]

/-- Step C3, the numeric sink formula: for an action of the onto class and a sink `j`, the vertex part at `j` of the
sink reflection times the vertex part at `j` of the action has as many elements as the product, over the edges `e`
into `j`, of the `r e`-th power of the size of the vertex part at the source of `e`. -/
theorem card_plus_sink_pi (hrho : ∀ c e, rho c e = φs e (c (s e))) (hlam : ∀ c e, lam c e = φt e (c (t e)))
    (r : E → ℕ) (hr : ∀ e, Nat.card (FA e) = Nat.card (FD (s e)) ^ r e)
    {X : Type} [AddCommGroup X] [Finite X] (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X)
    (h : Onto β δ α) (j : B) (hj : β.w j = 0) :
    Nat.card ((plusAct β δ α).node (Pi.single j 1)) * Nat.card (α.node (Pi.single j 1)) =
      ∏ e ∈ Finset.univ.filter (fun e => t e = j), Nat.card (α.node (Pi.single (s e) 1)) ^ r e := by
  rw [← card_Hsub_pi FD FA s t φs φt lam rho hrho hlam r hr α j]
  refine card_plus_sink β δ α h (Pi.single j 1) ?_ ?_
  · rw [← Pi.single_mul, mul_one]
  · funext i
    show (Pi.single j 1 : ∀ i, FD i) i * β.w i = 0
    by_cases hi : i = j
    · subst hi
      rw [Pi.single_eq_same, one_mul, hj]
    · rw [Pi.single_eq_of_ne hi, zero_mul]

end countpi

end FAMIN

namespace FAMIN

section family

variable {B : Type} [Fintype B] [DecidableEq B] {FD : B → Type} [∀ i, Field (FD i)] {A : Type} [CommRing A]

/-- The species (for `true`) and its reversal (for `false`): the index is the colour reflected first. -/
def sysB (s0 : Sys FD A) : Bool → Sys FD A
  | true => s0
  | false => s0.swap

theorem sysB_swap (s0 : Sys FD A) (b : Bool) : (sysB s0 b).swap = sysB s0 (!b) := by
  cases b
  · exact Sys.swap_swap s0
  · rfl

/-- The sizes of the vertex parts of an action. -/
noncomputable def cnt {lam rho : (∀ i, FD i) →+* A} {X : Type} [AddCommGroup X] (α : Act lam rho X) : B → ℕ :=
  fun i => Nat.card (α.node (Pi.single i 1))

theorem cnt_iso {lam rho : (∀ i, FD i) →+* A} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {α : Act lam rho X} {γ : Act lam rho Y} (h : Iso α γ) : cnt α = cnt γ :=
  funext fun i => card_node_iso h (Pi.single i 1)

/-- The stopping property: the alternating procedure from `z`, first colour `b`, leaves `G` within `n + 1` steps. -/
def Stops {V : Type} (R : Bool → V → V) (G : V → Prop) : ℕ → Bool → V → Prop
  | 0, b, z => ¬ G (R b z)
  | n + 1, b, z => ¬ G (R b z) ∨ Stops R G n (!b) (R b z)

/-- The root interface of step D for a species `s0`: a vector `vec` of the sizes of the vertex parts, the two colour
reflections `R b`, the admissible vectors `G`, the positive roots `Φ` inside the roots `Ψ`, the simple roots `σ`, the
scales `τ` and the colouring, with the reflection formula on the onto class (`refl`), the termination (`stop`) and the
root lemmas as fields. -/
structure Roots (s0 : Sys FD A) (V : Type) [AddCommGroup V] [Module ℝ V] where
  vec : (B → ℕ) → V
  R : Bool → V → V
  G : V → Prop
  Φ : Set V
  Ψ : Set V
  σ : B → V
  τ : B → ℝ
  colr : B → Bool
  τ_pos : ∀ i, 0 < τ i
  G_vec : ∀ n, G (vec n)
  G_smul : ∀ (c : ℝ) (v : V), 0 < c → G v → G (c • v)
  R_R : ∀ b v, R b (R b v) = v
  R_smul : ∀ (b : Bool) (c : ℝ) (v : V), R b (c • v) = c • R b v
  refl : ∀ (b : Bool) (X : Type) [AddCommGroup X] (α : Act (sysB s0 b).lam (sysB s0 b).rho X), Finite X →
    Onto (sysB s0 b).β (sysB s0 b).δ α →
    vec (cnt (plusAct (sysB s0 b).β (sysB s0 b).δ α)) = R b (vec (cnt α))
  stop : ∀ (b : Bool) (v : V), G v → v ≠ 0 → ∃ n, Stops R G n b v
  vec_ne : ∀ (X : Type) [AddCommGroup X] (α : Act s0.lam s0.rho X), Finite X → Indec α → vec (cnt α) ≠ 0
  Φ_ne : ∀ x ∈ Φ, x ≠ 0
  Φ_G : ∀ x ∈ Φ, G x
  step : ∀ (b : Bool) (x : V), x ∈ Φ → (∃ i, colr i = b ∧ x = σ i) ∨ R b x ∈ Φ
  R_σ : ∀ i, R (colr i) (σ i) = -σ i
  neg_σ : ∀ (i : B) (c : ℝ), 0 < c → ¬ G (-(c • σ i))
  σ_inj : ∀ (i i' : B) (c : ℝ), 0 < c → σ i' = c • σ i → i = i'
  σ_Ψ : ∀ i, σ i ∈ Ψ
  R_Ψ : ∀ (b : Bool) (x : V), x ∈ Ψ → R b x ∈ Ψ
  pos : ∀ x ∈ Ψ, ∀ c : ℝ, 0 < c → G (c • x) → x ∈ Φ
  simple : ∀ (lam rho : (∀ i, FD i) →+* A) (j : B), vec (cnt (simpleAct lam rho j)) = τ j • σ j
  sink : ∀ i, colr i = true → s0.β.w i = 0
  source : ∀ i, colr i = false → s0.β.w i = 1

variable {s0 : Sys FD A} {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A vertex of colour `b` is a sink of the species indexed by `b`. -/
theorem Roots.w_zero (I : Roots s0 V) (b : Bool) (i : B) (h : I.colr i = b) : (sysB s0 b).β.w i = 0 := by
  cases b
  · show (1 - s0.β.w) i = 0
    rw [Pi.sub_apply, Pi.one_apply, I.source i h, sub_self]
  · exact I.sink i h

/-- A sink of the species indexed by `b` has colour `b`. -/
theorem Roots.colr_of_zero (I : Roots s0 V) (b : Bool) (i : B) (h : (sysB s0 b).β.w i = 0) : I.colr i = b := by
  cases b
  · cases hc : I.colr i
    · rfl
    · exfalso
      have h' : (1 : FD i) - s0.β.w i = 0 := h
      rw [I.sink i hc, sub_zero] at h'
      exact one_ne_zero h'
  · cases hc : I.colr i
    · exfalso
      have h' : s0.β.w i = 0 := h
      rw [I.source i hc] at h'
      exact one_ne_zero h'
    · rfl

/-- The reflection formula for the source reflection on the into class, from the formula on the onto class, the
round trip and the involution. -/
theorem Roots.refl_minus [Finite A] (I : Roots s0 V) (b : Bool) (X' : Type) [AddCommGroup X']
    (α' : Act (sysB s0 b).rho (sysB s0 b).lam X') (hf : Finite X') (hin : Into (sysB s0 b).β α') :
    I.vec (cnt (minusAct (sysB s0 b).β (sysB s0 b).δ α')) = I.R b (I.vec (cnt α')) := by
  haveI := hf
  have h1 := I.refl b _ (minusAct (sysB s0 b).β (sysB s0 b).δ α') (finite_minus (sysB s0 b).β α')
    (minus_onto (sysB s0 b).β (sysB s0 b).δ α' hin)
  have h2 : cnt α' = cnt (plusAct (sysB s0 b).β (sysB s0 b).δ (minusAct (sysB s0 b).β (sysB s0 b).δ α')) :=
    cnt_iso (iso_plus_minus (sysB s0 b).β (sysB s0 b).δ α' hin)
  rw [h2, h1, I.R_R]

/-- The stopping property carried through `Cls.cover`: the species is the given one or its reversal. -/
abbrev Roots.P (I : Roots s0 V) (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X) (n : ℕ) : Prop :=
  ∃ b, s = sysB s0 b ∧ Stops I.R I.G n b (I.vec (cnt α))

/-- Step E2, coverage: a finite indecomposable action whose vector stops within `n + 1` steps lies in a class. -/
theorem Roots.cover [IsSemisimpleRing (∀ i, FD i)] [Finite A] (I : Roots s0 V) (n : ℕ) (b : Bool) (X : Type)
    [AddCommGroup X] (α : Act (sysB s0 b).lam (sysB s0 b).rho X) (hf : Finite X) (hi : Indec α)
    (hs : Stops I.R I.G n b (I.vec (cnt α))) : ∃ j r, r ≤ n ∧ Cls j r (sysB s0 b) X α := by
  have hp : I.P (sysB s0 b) X α n := Exists.intro b (And.intro rfl hs)
  refine Cls.cover (fun s X _ α n => I.P s X α n) ?_ ?_ n (sysB s0 b) X α hf hi hp
  · intro s X _ α hf _ hp ho
    obtain ⟨b, hb, hs⟩ := hp
    subst hb
    have h1 := I.refl b X α hf ho
    have hs0 : ¬ I.G (I.R b (I.vec (cnt α))) := hs
    exact hs0 (by rw [← h1]; exact I.G_vec _)
  · intro s X _ α n hf _ hp ho
    obtain ⟨b, hb, hs⟩ := hp
    subst hb
    have h1 := I.refl b X α hf ho
    have hs' : ¬ I.G (I.R b (I.vec (cnt α))) ∨ Stops I.R I.G n (!b) (I.R b (I.vec (cnt α))) := hs
    show ∃ b', (sysB s0 b).swap = sysB s0 b' ∧
      Stops I.R I.G n b' (I.vec (cnt (plusAct (sysB s0 b).β (sysB s0 b).δ α)))
    refine Exists.intro (!b) (And.intro (sysB_swap s0 b) ?_)
    rcases hs' with h0 | h0
    · exact absurd (by rw [← h1]; exact I.G_vec _) h0
    · rw [h1]
      exact h0

/-- The vector of a member of a class is the scale at its end vertex times a root. -/
theorem Roots.trace [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V) :
    ∀ (r : ℕ) (b : Bool) (s : Sys FD A), s = sysB s0 b →
      ∀ (j : B) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X), Cls j r s X α →
        ∃ x ∈ I.Ψ, I.vec (cnt α) = I.τ j • x
  | 0, b, s, hs, j, X, _, α, h => by
    subst hs
    refine ⟨I.σ j, I.σ_Ψ j, ?_⟩
    rw [← cnt_iso h.2, I.simple]
  | r + 1, b, s, hs, j, X, _, α, h => by
    subst hs
    obtain ⟨X', _, α', hc, hin, hiso⟩ := h
    obtain ⟨x, hx, hv⟩ := Roots.trace I r (!b) (sysB s0 b).swap (sysB_swap s0 b) j X' α' hc
    have hf : Finite X' := Cls.finite j r (sysB s0 b).swap X' α' hc
    have hv' : I.vec (cnt α') = I.τ j • x := hv
    refine ⟨I.R b x, I.R_Ψ b x hx, ?_⟩
    rw [← cnt_iso hiso, I.refl_minus b X' α' hf hin, hv', I.R_smul]

/-- Step E2, classification: every finite indecomposable action of the species lies in a class, and its vector is the
scale at the end vertex times a positive root. -/
theorem Roots.classify [IsSemisimpleRing (∀ i, FD i)] [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V)
    (X : Type) [AddCommGroup X] (α : Act s0.lam s0.rho X) (hf : Finite X) (hi : Indec α) :
    ∃ x ∈ I.Φ, ∃ j r, Cls j r s0 X α ∧ I.vec (cnt α) = I.τ j • x := by
  obtain ⟨n, hn⟩ := I.stop true (I.vec (cnt α)) (I.G_vec _) (I.vec_ne X α hf hi)
  obtain ⟨j, r, _, hc⟩ := I.cover n true X α hf hi hn
  obtain ⟨x, hx, hv⟩ := I.trace r true s0 rfl j X α hc
  exact ⟨x, I.pos x hx (I.τ j) (I.τ_pos j) (by rw [← hv]; exact I.G_vec _), j, r, hc, hv⟩

/-- Step E1, the base: the simple action at a vertex of colour `b` realizes its simple root. -/
theorem Roots.realize_base (I : Roots s0 V) (b : Bool) (i : B) (hi : I.colr i = b) :
    ∃ (j : B) (r : ℕ) (X : Type) (_ : AddCommGroup X) (α : Act (sysB s0 b).lam (sysB s0 b).rho X),
      Cls j r (sysB s0 b) X α ∧ I.vec (cnt α) = I.τ j • I.σ i :=
  ⟨i, 0, FD i, inferInstance, simpleAct (sysB s0 b).lam (sysB s0 b).rho i,
    ⟨I.w_zero b i hi, Iso.refl _⟩, I.simple _ _ i⟩

/-- Step E1, the construction with eligibility: a positive root whose alternating sequence stops within `n + 1` steps
is realized by a member of a class; every source reflection on the way is eligible. -/
theorem Roots.realize_aux [IsSemisimpleRing (∀ i, FD i)] [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V) :
    ∀ (n : ℕ) (b : Bool) (s : Sys FD A), s = sysB s0 b → ∀ x ∈ I.Φ, Stops I.R I.G n b x →
      ∃ (j : B) (r : ℕ) (X : Type) (_ : AddCommGroup X) (α : Act s.lam s.rho X),
        Cls j r s X α ∧ I.vec (cnt α) = I.τ j • x
  | 0, b, s, hs, x, hx, hst => by
    subst hs
    rcases I.step b x hx with ⟨i, hi, hxi⟩ | hR
    · subst hxi
      exact I.realize_base b i hi
    · exact absurd (I.Φ_G _ hR) hst
  | n + 1, b, s, hs, x, hx, hst => by
    subst hs
    rcases I.step b x hx with ⟨i, hi, hxi⟩ | hR
    · subst hxi
      exact I.realize_base b i hi
    · have hG : I.G (I.R b x) := I.Φ_G _ hR
      have hst' : ¬ I.G (I.R b x) ∨ Stops I.R I.G n (!b) (I.R b x) := hst
      have hst2 : Stops I.R I.G n (!b) (I.R b x) := hst'.resolve_left (fun h => h hG)
      obtain ⟨j, r, X', _, α', hc, hv⟩ :=
        Roots.realize_aux I n (!b) (sysB s0 b).swap (sysB_swap s0 b) (I.R b x) hR hst2
      have hf : Finite X' := Cls.finite j r (sysB s0 b).swap X' α' hc
      have hind : Indec α' := Cls.indec j r (sysB s0 b).swap X' α' hc
      have hin : Into (sysB s0 b).β α' := by
        by_contra hno
        obtain ⟨hw, ha⟩ := split_source (sysB s0 b).β α' hind hno
        obtain ⟨i, hiso, hi⟩ := simple_unique α' hind ha
        have hci : I.colr i = b := I.colr_of_zero b i (hi (sysB s0 b).β.w hw)
        have h1 : I.vec (cnt α') = I.τ i • I.σ i := by rw [← cnt_iso hiso, I.simple]
        have h3 : I.R b (I.τ j • I.R b x) = I.R b (I.τ i • I.σ i) := by rw [← hv, h1]
        rw [I.R_smul, I.R_R, I.R_smul, ← hci, I.R_σ, smul_neg] at h3
        exact I.neg_σ i (I.τ i) (I.τ_pos i) (by
          rw [← h3]
          exact I.G_smul (I.τ j) x (I.τ_pos j) (I.Φ_G x hx))
      refine ⟨j, r + 1, Minus (sysB s0 b).β α', inferInstance, minusAct (sysB s0 b).β (sysB s0 b).δ α',
        ⟨X', inferInstance, α', hc, hin, Iso.refl _⟩, ?_⟩
      refine Eq.trans (I.refl_minus b X' α' hf hin) ?_
      show I.R b (I.vec (cnt α')) = I.τ j • x
      rw [hv, I.R_smul, I.R_R]

/-- Step E1, realization: every positive root is the vector, up to the scale at the end vertex, of a member of a
class of the species. -/
theorem Roots.realize [IsSemisimpleRing (∀ i, FD i)] [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V) (x : V)
    (hx : x ∈ I.Φ) : ∃ (j : B) (r : ℕ) (X : Type) (_ : AddCommGroup X) (α : Act s0.lam s0.rho X),
      Cls j r s0 X α ∧ I.vec (cnt α) = I.τ j • x := by
  obtain ⟨n, hn⟩ := I.stop true x (I.Φ_G x hx) (I.Φ_ne x hx)
  exact I.realize_aux n true s0 rfl x hx hn

/-- A member of a class of zero steps and a member of a class of at least one step have no proportional vectors. -/
theorem Roots.sep_aux [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V) (b : Bool) (j j' : B) (r' : ℕ)
    (X : Type) [AddCommGroup X] (α : Act (sysB s0 b).lam (sysB s0 b).rho X)
    (X' : Type) [AddCommGroup X'] (α' : Act (sysB s0 b).lam (sysB s0 b).rho X')
    (h : Cls j 0 (sysB s0 b) X α) (h' : Cls j' (r' + 1) (sysB s0 b) X' α')
    (c : ℝ) (hc : 0 < c) (hv : I.vec (cnt α') = c • I.vec (cnt α)) : False := by
  obtain ⟨Y, _, γ, hcY, hin, hiso⟩ := h'
  have hf : Finite Y := Cls.finite j' r' (sysB s0 b).swap Y γ hcY
  have hcj : I.colr j = b := I.colr_of_zero b j h.1
  have h1 : I.vec (cnt α) = I.τ j • I.σ j := by rw [← cnt_iso h.2, I.simple]
  have h2 : I.vec (cnt α') = I.R b (I.vec (cnt γ)) := by rw [← cnt_iso hiso, I.refl_minus b Y γ hf hin]
  have h4 : I.R b (I.vec (cnt α')) = I.vec (cnt γ) := by rw [h2, I.R_R]
  have h3 : I.vec (cnt γ) = -((c * I.τ j) • I.σ j) := by
    rw [← h4, hv, h1, I.R_smul, I.R_smul, ← hcj, I.R_σ, smul_neg, smul_neg, smul_smul]
  exact I.neg_σ j (c * I.τ j) (mul_pos hc (I.τ_pos j)) (by rw [← h3]; exact I.G_vec _)

/-- Step E3, separation: two members of classes of one species with proportional vectors lie in the same class. -/
theorem Roots.sep [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V) :
    ∀ (r r' : ℕ) (b : Bool) (s : Sys FD A), s = sysB s0 b →
      ∀ (j j' : B) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X) (X' : Type) [AddCommGroup X']
        (α' : Act s.lam s.rho X'), Cls j r s X α → Cls j' r' s X' α' →
        ∀ c : ℝ, 0 < c → I.vec (cnt α') = c • I.vec (cnt α) → r = r' ∧ j = j'
  | 0, 0, b, s, hs, j, j', X, _, α, X', _, α', h, h', c, hc, hv => by
    subst hs
    have h1 : I.vec (cnt α) = I.τ j • I.σ j := by rw [← cnt_iso h.2, I.simple]
    have h1' : I.vec (cnt α') = I.τ j' • I.σ j' := by rw [← cnt_iso h'.2, I.simple]
    have h5 : I.τ j' • I.σ j' = c • (I.τ j • I.σ j) := by rw [← h1', hv, h1]
    have hne : I.τ j' ≠ 0 := (I.τ_pos j').ne'
    refine ⟨rfl, I.σ_inj j j' (c * I.τ j / I.τ j') (div_pos (mul_pos hc (I.τ_pos j)) (I.τ_pos j')) ?_⟩
    calc I.σ j' = (I.τ j')⁻¹ • (I.τ j' • I.σ j') := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (c * I.τ j / I.τ j') • I.σ j := by
        rw [h5, smul_smul, smul_smul]
        congr 1
        ring
  | 0, r' + 1, b, s, hs, j, j', X, _, α, X', _, α', h, h', c, hc, hv => by
    subst hs
    exact (I.sep_aux b j j' r' X α X' α' h h' c hc hv).elim
  | r + 1, 0, b, s, hs, j, j', X, _, α, X', _, α', h, h', c, hc, hv => by
    subst hs
    refine (I.sep_aux b j' j r X' α' X α h' h c⁻¹ (inv_pos.mpr hc) ?_).elim
    rw [hv, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  | r + 1, r' + 1, b, s, hs, j, j', X, _, α, X', _, α', h, h', c, hc, hv => by
    subst hs
    obtain ⟨Y, _, γ, hcY, hin, hiso⟩ := h
    obtain ⟨Y', _, γ', hcY', hin', hiso'⟩ := h'
    have hf : Finite Y := Cls.finite j r (sysB s0 b).swap Y γ hcY
    have hf' : Finite Y' := Cls.finite j' r' (sysB s0 b).swap Y' γ' hcY'
    have h2 : I.vec (cnt α) = I.R b (I.vec (cnt γ)) := by rw [← cnt_iso hiso, I.refl_minus b Y γ hf hin]
    have h2' : I.vec (cnt α') = I.R b (I.vec (cnt γ')) := by
      rw [← cnt_iso hiso', I.refl_minus b Y' γ' hf' hin']
    have h4 : I.R b (I.vec (cnt α')) = I.vec (cnt γ') := by rw [h2', I.R_R]
    have h3 : I.vec (cnt γ') = c • I.vec (cnt γ) := by rw [← h4, hv, h2, I.R_smul, I.R_R]
    obtain ⟨hr, hj⟩ :=
      Roots.sep I r r' (!b) (sysB s0 b).swap (sysB_swap s0 b) j j' Y γ Y' γ' hcY hcY' c hc h3
    exact ⟨congrArg Nat.succ hr, hj⟩

/-- Step E3: two members of classes of the species whose vectors are the scales at their end vertices times one
vector are isomorphic. -/
theorem Roots.iso_of_vec [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V) (x : V) (j j' : B) (r r' : ℕ)
    (X : Type) [AddCommGroup X] (α : Act s0.lam s0.rho X) (X' : Type) [AddCommGroup X']
    (α' : Act s0.lam s0.rho X') (h : Cls j r s0 X α) (h' : Cls j' r' s0 X' α')
    (hv : I.vec (cnt α) = I.τ j • x) (hv' : I.vec (cnt α') = I.τ j' • x) : Iso α α' := by
  have hne : I.τ j ≠ 0 := (I.τ_pos j).ne'
  have e : I.τ j' / I.τ j * I.τ j = I.τ j' := by field_simp
  obtain ⟨hr, hj⟩ := I.sep r r' true s0 rfl j j' X α X' α' h h' (I.τ j' / I.τ j)
    (div_pos (I.τ_pos j') (I.τ_pos j)) (by rw [hv, hv', smul_smul, e])
  subst hr
  subst hj
  exact Cls.unique j r s0 X α X' α' h h'

end family

end FAMIN

section

namespace P6P34.Alternating

open F1 F16 P6V P6HLAY

open scoped ModuleCat.Algebra

open Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

noncomputable def col (c : Bool) (x : B →₀ ℝ) : B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs (χ.prod c) x

noncomputable def cut (x : B →₀ ℝ) := F49.tauC χ false x

noncomputable def last (i : B) : B →₀ ℝ := cut χ (-simpleRoot i)

noncomputable def firstRoot (i : B) : B →₀ ℝ := dv χ (-(last χ i))

theorem col_col (c : Bool) (x : B →₀ ℝ) : col χ c (col χ c x) = x :=
  F20.TauApi.TauInt.prod_prod_apply cs (F20.Glue.ofF16 χ) c x

theorem srpos (i : B) : simpleRoot i ∈ positiveRoots cs :=
  F20.TauApi.TauInt.simpleRoot_mem_positiveRoots cs i

theorem posmem {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) : x ∈ aPos cs :=
  (F16.mem_aPos cs x).mpr (Or.inl hx)

theorem last_white {i : B} (hi : χ.colour i = false) : last χ i = simpleRoot i :=
  F20.TauApi.TauInt.tauC_neg_simpleRoot_self (F20.Glue.ofF16 χ) hi

theorem last_black {i : B} (hi : χ.colour i = true) : last χ i = -simpleRoot i :=
  F20.TauApi.TauInt.tauC_neg_simpleRoot_of_ne (F20.Glue.ofF16 χ)
    (show χ.colour i ≠ false by simp [hi])

theorem first_dv (i : B) : firstRoot χ i = -(dv χ (last χ i)) :=
  map_neg (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)) _

theorem first_white {i : B} (hi : χ.colour i = false) :
    firstRoot χ i = simpleRoot i := by
  rw [first_dv, last_white χ hi]
  have e : dv χ (simpleRoot i) = -simpleRoot i :=
    F20.TauApi.TauInt.prod_simpleRoot_self cs (F20.Glue.ofF16 χ) hi
  rw [e, neg_neg]

theorem first_black {i : B} (hi : χ.colour i = true) :
    firstRoot χ i = col χ false (simpleRoot i) := by
  rw [firstRoot, last_black χ hi, neg_neg] <;> rfl

theorem first_pos (i : B) : firstRoot χ i ∈ positiveRoots cs := by
  cases ci : χ.colour i with
  | false => rw [first_white χ ci]; exact srpos (cs := cs) i
  | true =>
    rw [first_black χ ci]
    apply F20.TauApi.prod_mem_positiveRoots cs (F20.Glue.ofF16 χ) false _
      (srpos (cs := cs) i)
    intro j cj eq
    have ij : i = j := Finsupp.single_left_injective one_ne_zero eq
    change χ.colour j = false at cj
    exact Bool.noConfusion (ci.symm.trans (ij.symm ▸ cj))

noncomputable def eps := F19.epsForm χ.colour

noncomputable def eul (x y : B →₀ ℝ) := -(eps χ (col χ true x) y)

theorem eps_comm (x y : B →₀ ℝ) : eps χ x y = eps χ y x :=
  F19.FZ.epsForm_comm _ x y

theorem eps_sr (x : B →₀ ℝ) (i : B) :
    eps χ x (simpleRoot i) = (if χ.colour i then (1 : ℝ) else -1) * x i :=
  (eps_comm χ _ _).trans (F19.FZ.epsForm_simpleRoot_left _ i x)

theorem eps_dual (x y : B →₀ ℝ) :
    eps χ x (col χ false y) = -(eps χ (col χ true x) y) := by
  let c : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  have hh := F19.fz_b cs c.colour (F26.Glue.hc c) false x y
  change F19.epsForm c.colour x
      (F19.CoxeterSystem.geometricRepresentation cs (F19.tElt cs c.colour false) y) =
    -F19.epsForm c.colour
      (F19.CoxeterSystem.geometricRepresentation cs (F19.tElt cs c.colour true) x) y at hh
  rw [← F26.Glue.prod_eq_tElt cs c false, ← F26.Glue.prod_eq_tElt cs c true] at hh
  exact hh

theorem eul_first (x : B →₀ ℝ) (i : B) : eul χ x (firstRoot χ i) = x i := by
  cases ci : χ.colour i with
  | false =>
    have h : col χ true x i = x i :=
      F20.TauApi.TauInt.prod_apply_of_colour_ne cs (F20.Glue.ofF16 χ) true x
        (show χ.colour i ≠ true by simp [ci])
    rw [eul, first_white χ ci, eps_sr, h]
    simp [ci]
  | true =>
    rw [eul, first_black χ ci, eps_dual, col_col, eps_sr]
    simp [ci]

structure RootData where
  k : Type
  [fieldk : Field k]
  H : Type
  [ringH : Ring H]
  [algH : Algebra k H]
  [finH : Module.Finite k H]
  hered : IsHeredRing H
  root : (B →₀ ℝ) → ModuleCat.{0} H
  finite_root : ∀ x ∈ positiveRoots cs, Module.Finite H (root x)
  indec_root : ∀ x ∈ positiveRoots cs, IndecMod (root x)
  all_root : ∀ X : ModuleCat.{0} H, Module.Finite H X → IndecMod X →
    ∃ x ∈ positiveRoots cs, Nonempty (X ≅ root x)
  simple : ∀ i, IsSimpleModule H (root (simpleRoot i))
  all_simple : ∀ X : ModuleCat.{0} H, IsSimpleModule H X →
    ∃ i, Nonempty (X ≅ root (simpleRoot i))
  dimv : ModuleCat.{0} H → B → ℕ
  dimv_simple : ∀ i, dimv (root (simpleRoot i)) = Pi.single i 1
  add : ∀ (X Y Z : ModuleCat.{0} H), Module.Finite H Y → ∀ (f : X →ₗ[H] Y) (g : Y →ₗ[H] Z),
    Function.Injective f → Function.Surjective g → Function.Exact f g → dimv Y = dimv X + dimv Z
  t : B → ℝ
  t_pos : ∀ i, 0 < t i
  t_sq : ∀ i, t i ^ 2 = (Module.finrank k
    (root (simpleRoot i) ⟶ root (simpleRoot i)) : ℝ)
  ray : ∀ x ∈ positiveRoots cs, ∃ u : ℝ, 0 < u ∧
    ∀ i, (dimv (root x) i : ℝ) * t i = u * x i
  ev : B → B → ℤ
  euler : ∀ (N X P0 P1 : ModuleCat.{0} H), Module.Finite H N → Module.Finite H X →
    Module.Finite H P0 → Module.Finite H P1 → Module.Projective H P0 → Module.Projective H P1 →
    ∀ (f : P1 →ₗ[H] P0) (g : P0 →ₗ[H] N), Function.Injective f → Function.Surjective g →
      Function.Exact f g →
      (Module.finrank k (P0 ⟶ X) : ℤ) - (Module.finrank k (P1 ⟶ X) : ℤ)
        = ∑ i, ∑ j, (dimv N i : ℤ) * (dimv X j : ℤ) * ev i j
  ev_sym : ∀ i j, ((ev i j + ev j i : ℤ) : ℝ)
    = 2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)
  signs : ∀ x ∈ positiveRoots cs, ∀ y ∈ positiveRoots cs,
    (ExtZero (root x) (root y) ↔ 0 ≤ eul χ x y) ∧
      (HomZero (root x) (root y) ↔ eul χ x y ≤ 0)

attribute [local instance] RootData.fieldk RootData.ringH RootData.algH RootData.finH

variable {χ}

end P6P34.Alternating

namespace P6P34.Alternating.RankOne

open F1 F16 P6V P6HLAY

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

noncomputable def line : ModuleCat.{0} ℂ := ModuleCat.of ℂ ℂ

theorem simple_line : IsSimpleModule ℂ line := by
  change IsSimpleModule ℂ ℂ
  infer_instance

theorem finite_line : Module.Finite ℂ line := by
  change Module.Finite ℂ ℂ
  infer_instance

theorem dim_line : Module.finrank ℂ line = 1 := CommSemiring.finrank_self ℂ

theorem simple_indec {X : ModuleCat.{0} ℂ} (sim : IsSimpleModule ℂ X) : IndecMod X := by
  letI : IsSimpleModule ℂ X := sim
  refine ⟨IsSimpleModule.nontrivial ℂ X, ?_⟩
  intro p q hpq
  rcases eq_bot_or_eq_top p with eq | eq
  · exact Or.inl eq
  · exact Or.inr (by simpa [eq] using hpq.disjoint.eq_bot)

theorem iso_line {X : ModuleCat.{0} ℂ} (ind : IndecMod X) : Nonempty (X ≅ line) := by
  letI : Nontrivial X := ind.1
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let f : ℂ →ₗ[ℂ] X := LinearMap.toSpanSingleton ℂ X x
  have nf : f ≠ 0 := by
    intro eq
    have h1 : f 1 = x := one_smul _ _
    exact hx (h1.symm.trans (DFunLike.congr_fun eq 1))
  have hf : Function.Injective f := LinearMap.injective_of_ne_zero nf
  obtain ⟨Q, hq⟩ := (LinearMap.range f).exists_isCompl
  have eq := (ind.2 _ _ hq).resolve_left (fun hz => nf (LinearMap.range_eq_bot.mp hz))
  have sf : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    simpa [eq] using hq.codisjoint.eq_top
  let e := (LinearEquiv.ofBijective f ⟨hf, sf⟩).symm
  exact ⟨e.toModuleIso⟩

theorem hom_dim (X Y : ModuleCat.{0} ℂ) (hx : Module.Finite ℂ X) (hy : Module.Finite ℂ Y) :
    Module.finrank ℂ (X ⟶ Y) = Module.finrank ℂ X * Module.finrank ℂ Y := by
  letI : Module.Finite ℂ X := hx
  letI : Module.Finite ℂ Y := hy
  let e : (X ⟶ Y) ≃ₗ[ℂ] (X →ₗ[ℂ] Y) := ModuleCat.homLinearEquiv
  exact e.finrank_eq.trans (Module.finrank_linearMap ℂ ℂ X Y)

theorem exact_dim {X Y Z : ModuleCat.{0} ℂ} (hy : Module.Finite ℂ Y)
    {i : X →ₗ[ℂ] Y} {p : Y →ₗ[ℂ] Z} (hi : Function.Injective i)
    (hp : Function.Surjective p) (he : Function.Exact i p) :
    Module.finrank ℂ Y = Module.finrank ℂ X + Module.finrank ℂ Z := by
  letI : Module.Finite ℂ Y := hy
  have h := LinearMap.finrank_range_add_finrank_ker p
  rw [LinearMap.range_eq_top.mpr hp, finrank_top, he.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj hi] at h
  exact h.symm.trans (add_comm _ _)

theorem one_root (i : B) (hu : ∀ j : B, j = i) {x : B →₀ ℝ}
    (hx : x ∈ positiveRoots cs) : x = simpleRoot i := by
  rcases (F16.RkModel.mem_aPos_iff cs i hu x).mp (posmem hx) with e | e
  · exact e
  · exact (F16.RkModel.not_nonneg_neg i (e ▸ hx.2)).elim

theorem one_eul (χ : Bicolouring cs) (i : B) (hu : ∀ j : B, j = i)
    {x y : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (hy : y ∈ positiveRoots cs) :
    eul χ x y = 1 := by
  have eq : y = firstRoot χ i :=
    (one_root i hu hy).trans (one_root i hu (first_pos χ i)).symm
  rw [eq, eul_first, one_root i hu hx, F16.Glue.simpleRoot_apply_self]

noncomputable def data (χ : Bicolouring cs) (i : B) (hu : ∀ j : B, j = i) : RootData χ where
  k := ℂ
  H := ℂ
  hered := by
    intro P _ _ _ Q
    exact Module.projective_of_isSemisimpleRing ℂ Q
  root := fun _ => line
  finite_root := fun _ _ => finite_line
  indec_root := fun _ _ => simple_indec simple_line
  all_root := fun _ _ ind => ⟨simpleRoot i, srpos (cs := cs) i, iso_line ind⟩
  simple := fun _ => simple_line
  all_simple := fun _ sim => ⟨i, iso_line (simple_indec sim)⟩
  dimv := fun X _ => Module.finrank ℂ X
  dimv_simple := by
    intro j
    funext a
    rw [hu a, hu j]
    first
    | exact dim_line.trans (Pi.single_eq_same _ _).symm
    | (rw [dim_line]; simp)
    | simp [dim_line]
  add := by
    intro X Y Z hy f g hf hg he
    funext a
    exact exact_dim hy hf hg he
  t := fun _ => 1
  t_pos := fun _ => one_pos
  t_sq := by
    intro j
    rw [hom_dim line line finite_line finite_line, dim_line]
    norm_num
  ray := by
    intro x hx
    refine ⟨1, one_pos, ?_⟩
    intro j
    rw [one_root i hu hx, hu j, F16.Glue.simpleRoot_apply_self, dim_line]
    norm_num
  ev := fun _ _ => 1
  euler := by
    intro N X P₀ P₁ fn fx f₀ f₁ p₀ p₁ f g hf hg he
    rw [hom_dim P₀ X f₀ fx, hom_dim P₁ X f₁ fx, exact_dim f₀ hf hg he]
    rw [Fintype.sum_eq_single i]
    · rw [Fintype.sum_eq_single i]
      · push_cast
        ring
      · intro j hj
        exact (hj (hu j)).elim
    · intro j hj
      exact (hj (hu j)).elim
  ev_sym := by
    intro a b
    rw [hu a, hu b, F16.Glue.geometricForm_simpleRoot_self]
    norm_num
  signs := by
    intro x hx y hy
    rw [one_eul χ i hu hx hy]
    constructor
    · exact ⟨fun _ => zero_le_one,
        fun _ => P6P34.Dictionary.extZero_injective line line
          (Module.injective_of_isSemisimpleRing ℂ line)⟩
    · constructor
      · intro z
        have eq : (1 : ℂ) = 0 := DFunLike.congr_fun (z LinearMap.id) (1 : ℂ)
        exact (one_ne_zero eq).elim
      · intro h
        exact (not_le.mpr one_pos h).elim

end P6P34.Alternating.RankOne

end

section

namespace P6SCALE

open F36.Cryst

variable {B W : Type} [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Γ" => F36.coxeterGraph M

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "α" => F16.simpleRoot

def euler (χ : F16.Bicolouring cs) (d : B → ℕ) (i j : B) : ℤ :=
  if i = j then d i
  else if M i j = 2 then 0
  else if χ.colour i then 0 else -(max (d i) (d j) : ℕ)

end P6SCALE

end

namespace P6RAY

open F16 Classical

variable {B W : Type} [DecidableEq B] [Group W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "α" => F16.simpleRoot

local notation "G" => F16.CoxeterMatrix.geometricForm M

def OnRay (t : B → ℝ) (x : B →₀ ℝ) (u : ℝ) (n : B → ℕ) : Prop :=
  ∀ i, (n i : ℝ) * t i = u * x i

end P6RAY

namespace P6RAY

open F16 Classical P6P34.Alternating

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "α" => F16.simpleRoot

local notation "G" => F16.CoxeterMatrix.geometricForm M

variable (χ : Bicolouring cs) {d : B → ℕ} {t : B → ℝ}

variable (hs : ∀ i, t i ^ 2 = (d i : ℝ))

theorem form_sum (x : B →₀ ℝ) (j : B) :
    G (α j) x = ∑ i : B, x i * G (α j) (α i) := by
  have e : (∑ i : B, x i • α i) = x := by
    simpa only [simpleRoot, Finsupp.smul_single, smul_eq_mul, mul_one] using
      Finsupp.univ_sum_single x
  conv_lhs => rw [← e]
  simp only [map_sum, map_smul, smul_eq_mul]

end P6RAY

noncomputable section

namespace P6Species

open MulOpposite

abbrev k := ZMod 2

abbrev K (n : ℕ) := GaloisField 2 n

structure Spec (B E : Type) where
  d : B → ℕ
  m : E → ℕ
  src : E → B
  tgt : E → B
  atSrc : ∀ e, K (d (src e)) →ₐ[k] K (m e)
  atTgt : ∀ e, K (d (tgt e)) →ₐ[k] K (m e)

namespace Spec

variable {B E : Type} (S : Spec B E)

abbrev D := ∀ i : B, K (S.d i)

abbrev A := ∀ e : E, K (S.m e)

def leftMap : S.D →ₐ[k] S.A :=
  AlgHom.pi fun e => (S.atTgt e).comp (Pi.evalAlgHom k (fun i => K (S.d i)) (S.tgt e))

def rightMap : S.D →ₐ[k] S.A :=
  AlgHom.pi fun e => (S.atSrc e).comp (Pi.evalAlgHom k (fun i => K (S.d i)) (S.src e))

def fromOp : S.Dᵐᵒᵖ →+* S.A where
  toFun x := S.rightMap x.unop
  map_one' := S.rightMap.map_one
  map_zero' := S.rightMap.map_zero
  map_add' x y := S.rightMap.map_add x.unop y.unop
  map_mul' x y := by
    change S.rightMap (y.unop * x.unop) = S.rightMap x.unop * S.rightMap y.unop
    rw [mul_comm, map_mul]

instance leftAction : Module S.D S.A := Module.compHom S.A S.leftMap.toRingHom

instance rightAction : Module S.Dᵐᵒᵖ S.A := Module.compHom S.A S.fromOp

instance actionsComm : SMulCommClass S.D S.Dᵐᵒᵖ S.A where
  smul_comm x y a := mul_left_comm (S.leftMap x) (S.fromOp y) a

instance leftTower : IsScalarTower k S.D S.A where
  smul_assoc c x a := by
    change S.leftMap (c • x) * a = c • (S.leftMap x * a)
    rw [map_smul, smul_mul_assoc]

instance rightTower : IsScalarTower k S.Dᵐᵒᵖ S.A where
  smul_assoc c x a := by
    change S.rightMap (c • x.unop) * a = c • (S.rightMap x.unop * a)
    rw [map_smul, smul_mul_assoc]

abbrev H := TrivSqZeroExt S.D S.A

instance finiteH [Finite B] [Finite E] : Module.Finite k S.H := by
  haveI : Finite S.H := by
    change Finite (S.D × S.A)
    infer_instance
  infer_instance

end Spec

variable {B W : Type} [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

abbrev Arrow := {p : B × B // (F36.coxeterGraph M).Adj p.1 p.2 ∧ χ.colour p.1 = false}

end P6Species

namespace P6Species

theorem hereditary_of_split {R H : Type} [Ring R] [IsSemisimpleRing R] [Ring H]
    (i : R →+* H) (d : H →+* R) (hd : ∀ r, d (i r) = r)
    (e : H) (he : e * e = e)
    (hs : ∀ h, e * h = i (d h) * e)
    (ht : ∀ h, h * (1 - e) = (1 - e) * i (d h))
    (P : Type) [AddCommGroup P] [Module H P] [Module.Projective H P]
    (Q : Submodule H P) : Module.Projective H Q := by
  have hcomm (r : R) : e * i r = i r * e := by rw [hs, hd]
  suffices ∀ (U : Type) [AddCommGroup U] [Module H U] (f : U →ₗ[H] Q),
      Function.Surjective f → ∃ g : Q →ₗ[H] U, f.comp g = LinearMap.id by
    exact Module.Projective.of_lifting_property'' (fun f h => this _ f h)
  intro U _ _ f hf
  letI : Module R P := Module.compHom P i
  letI : Module R Q := Module.compHom Q i
  letI : Module R U := Module.compHom U i
  let fR : U →ₗ[R] Q :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun r v => map_smul f (i r) v }
  let incl : Q →ₗ[R] P :=
    { toFun := Q.subtype
      map_add' := map_add Q.subtype
      map_smul' := fun r q => map_smul Q.subtype (i r) q }
  obtain ⟨s, hsplit⟩ := IsSemisimpleModule.lifting_property fR hf (LinearMap.id : Q →ₗ[R] Q)
  obtain ⟨u, hu⟩ := IsSemisimpleModule.extension_property incl Q.subtype_injective s
  have hsf (q : Q) : f (s q) = q := LinearMap.congr_fun hsplit q
  have hue (q : Q) : u (e • (q : P)) = s (e • q) := LinearMap.congr_fun hu (e • q)
  let pr : U →ₗ[R] U :=
    { toFun := fun z => e • z
      map_add' := smul_add e
      map_smul' := by
        intro r z
        change e • (i r • z) = i r • (e • z)
        rw [← mul_smul, hcomm, mul_smul] }
  letI : Module H (LinearMap.range pr) := Module.compHom _ d
  let p : U →ₗ[H] LinearMap.range pr :=
    { toFun := fun z => ⟨pr z, ⟨z, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add pr x y)
      map_smul' := by
        intro h z
        apply Subtype.ext
        change e • (h • z) = i (d h) • (e • z)
        rw [← mul_smul, hs, mul_smul] }
  have hp : Function.Surjective p := by
    rintro ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩
  let G : P →ₗ[H] LinearMap.range pr :=
    { toFun := fun z => p (u (e • z))
      map_add' := by intro x y; rw [smul_add, map_add, map_add]
      map_smul' := by
        intro h z
        change p (u (e • (h • z))) = h • p (u (e • z))
        rw [← mul_smul, hs, mul_smul]
        change p (u (d h • (e • z))) = h • p (u (e • z))
        rw [map_smul]
        apply Subtype.ext
        exact map_smul pr (d h) (u (e • z)) }
  obtain ⟨L, hL⟩ := Module.projective_lifting_property p G hp
  have hL' (q : Q) : e • L (q : P) = e • s (e • q) := by
    rw [← hue]
    exact congrArg Subtype.val (LinearMap.congr_fun hL (q : P))
  let b : Q →ₗ[H] Q := LinearMap.id - f.comp (L.comp Q.subtype)
  have hb (q : Q) : (1 - e) • b q = b q := by
    suffices e • b q = 0 by rw [sub_smul, one_smul, this, sub_zero]
    change e • (q - f (L q)) = 0
    rw [smul_sub, ← map_smul, hL', map_smul, hsf, ← mul_smul, he, sub_self]
  have hb' (h : H) (q : Q) : b (h • q) = d h • b q := by
    rw [map_smul, ← hb q]
    change h • ((1 - e) • b q) = i (d h) • ((1 - e) • b q)
    have comm : i (d h) * (1 - e) = (1 - e) * i (d h) := by
      rw [mul_sub, sub_mul, one_mul, mul_one, hcomm]
    rw [← mul_smul, ht, ← mul_smul (i (d h)), comm]
  let c : Q →ₗ[H] U :=
    { toFun := fun q => (1 - e) • s (b q)
      map_add' := by intro x y; rw [map_add, map_add, smul_add]
      map_smul' := by
        intro h q
        change (1 - e) • s (b (h • q)) = h • ((1 - e) • s (b q))
        rw [hb', map_smul]
        change (1 - e) • (i (d h) • s (b q)) = h • ((1 - e) • s (b q))
        rw [← mul_smul, ← mul_smul, ht] }
  refine ⟨L.comp Q.subtype + c, ?_⟩
  apply LinearMap.ext
  intro q
  change f (L q + (1 - e) • s (b q)) = q
  rw [map_add, map_smul, hsf, hb]
  change f (L q) + (q - f (L q)) = q
  abel

end P6Species

namespace P6Species.Spec

variable {B E : Type} (S : Spec B E)

theorem arrow_product (x y : S.H) (e : E) :
    (x * y).snd e = S.atTgt e (x.fst (S.tgt e)) * y.snd e +
      S.atSrc e (y.fst (S.src e)) * x.snd e := rfl

theorem hered [Finite B] (col : B → Bool)
    (hc : ∀ a, col (S.src a) = false ∧ col (S.tgt a) = true)
    (P : Type) [AddCommGroup P] [Module S.H P] [Module.Projective S.H P]
    (Q : Submodule S.H P) : Module.Projective S.H Q := by
  let i : S.D →+* S.H := TrivSqZeroExt.inlHom S.D S.A
  let d : S.H →+* S.D := (TrivSqZeroExt.fstHom k S.D S.A).toRingHom
  let srcDiag : S.D := fun v => if col v then 0 else 1
  have idemp : srcDiag * srcDiag = srcDiag := by
    funext v
    simp only [Pi.mul_apply, srcDiag]
    split <;> simp
  have eqs (a : E) : srcDiag (S.src a) = 1 := by simp [srcDiag, (hc a).1]
  have eqt (a : E) : srcDiag (S.tgt a) = 0 := by simp [srcDiag, (hc a).2]
  refine hereditary_of_split i d (fun _ => rfl) (i srcDiag)
    (by rw [← map_mul, idemp]) ?_ ?_ P Q
  · intro x
    apply TrivSqZeroExt.ext
    · exact mul_comm srcDiag x.fst
    · funext a
      rw [S.arrow_product, S.arrow_product]
      change S.atTgt a (srcDiag (S.tgt a)) * x.snd a +
        S.atSrc a (x.fst (S.src a)) * 0 =
        S.atTgt a (x.fst (S.tgt a)) * 0 + S.atSrc a (srcDiag (S.src a)) * 0
      simp [eqt]
  · intro x
    rw [← map_one i, ← map_sub]
    apply TrivSqZeroExt.ext
    · exact mul_comm x.fst (1 - srcDiag)
    · funext a
      rw [S.arrow_product, S.arrow_product]
      change S.atTgt a (x.fst (S.tgt a)) * 0 +
        S.atSrc a ((1 - srcDiag : S.D) (S.src a)) * x.snd a =
        S.atTgt a ((1 - srcDiag : S.D) (S.tgt a)) * 0 + S.atSrc a (x.fst (S.src a)) * 0
      simp [eqs]

end P6Species.Spec

end

noncomputable section

namespace P6Species.Spec

open CategoryTheory

open scoped ModuleCat.Algebra

variable {B E : Type} (S : Spec B E)

def vertex (v : B) : S.H →ₐ[k] K (S.d v) :=
  (Pi.evalAlgHom k (fun i => K (S.d i)) v).comp (TrivSqZeroExt.fstHom k S.D S.A)

theorem vertex_surj (v : B) : Function.Surjective (S.vertex v) := by
  classical
  intro c
  refine ⟨TrivSqZeroExt.inl (Pi.single v c : S.D), ?_⟩
  change (Pi.single v c : S.D) v = c
  simp

def simple (v : B) : ModuleCat.{0} S.H :=
  letI : Module S.H (K (S.d v)) := Module.compHom _ (S.vertex v).toRingHom
  ModuleCat.of S.H (K (S.d v))

def read (v : B) (x : S.simple v) : K (S.d v) := x

def write (v : B) (x : K (S.d v)) : S.simple v := x

theorem isSimple (v : B) : IsSimpleModule S.H (S.simple v) := by
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  constructor
  · change Nontrivial (K (S.d v))
    infer_instance
  intro x hx y
  change (S.read v x) ≠ 0 at hx
  obtain ⟨h, eq⟩ := S.vertex_surj v (S.read v y / S.read v x)
  refine ⟨h, ?_⟩
  change S.vertex v h * (S.read v x) = S.read v y
  rw [eq, div_mul_cancel₀ _ hx]

end P6Species.Spec

end

noncomputable section

namespace P6Species.Spec

open CategoryTheory

variable {B E : Type} (S : Spec B E)

theorem kill (X : ModuleCat.{0} S.H) (hX : IsSimpleModule S.H X)
    (a : S.H) (ha : a.fst = 0) (x : X) : a • x = 0 := by
  by_contra ne
  obtain ⟨h, hh⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp hX).2 (a • x) ne x
  change h • (a • x) = x at hh
  have hz : a * (h * a) = 0 := by
    apply TrivSqZeroExt.ext
    · simp [ha]
    · simp [ha]
  apply ne
  calc
    a • x = a • (h • (a • x)) := congrArg (a • ·) hh.symm
    _ = 0 := by rw [← mul_smul h, ← mul_smul, hz, zero_smul]

theorem eq_action (X : ModuleCat.{0} S.H) (hX : IsSimpleModule S.H X)
    (a b : S.H) (hab : a.fst = b.fst) (x : X) : a • x = b • x := by
  have h := S.kill X hX (a - b) (by rw [TrivSqZeroExt.fst_sub, hab, sub_self]) x
  rw [sub_smul] at h
  exact sub_eq_zero.mp h

theorem all_simple [Finite B] (X : ModuleCat.{0} S.H) (hX : IsSimpleModule S.H X) :
    ∃ v, Nonempty (X ≅ S.simple v) := by
  classical
  letI := Fintype.ofFinite B
  letI := hX
  haveI := hX.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let j := TrivSqZeroExt.inlHom S.D S.A
  have hsum : ∑ v : B, j (Pi.single v 1) = 1 := by
    rw [← map_sum]
    suffices ∑ v : B, (Pi.single v 1 : S.D) = 1 by rw [this, map_one]
    funext w
    rw [Finset.sum_apply, Finset.sum_eq_single w]
    · simp
    · intro v _ hne
      exact Pi.single_eq_of_ne hne.symm _
    · simp
  obtain ⟨v, hv⟩ : ∃ v : B, j (Pi.single v 1) • x ≠ 0 := by
    by_contra! h
    apply hx
    calc
      x = (∑ v : B, j (Pi.single v 1)) • x := by rw [hsum, one_smul]
      _ = 0 := by rw [Finset.sum_smul]; simp [h]
  let f : S.simple v →ₗ[S.H] X :=
    { toFun := fun c => j (Pi.single v (S.read v c)) • x
      map_add' := by
        intro c d
        change j (Pi.single v (S.read v c + S.read v d)) • x = _
        rw [Pi.single_add, map_add, add_smul]
      map_smul' := by
        intro a c
        change j (Pi.single v (a.fst v * S.read v c)) • x =
          a • (j (Pi.single v (S.read v c)) • x)
        rw [← mul_smul]
        apply S.eq_action X hX
        exact Pi.single_mul_right (f := a.fst) (i := v) (S.read v c) }
  have hf : f ≠ 0 := fun hz => hv (LinearMap.congr_fun hz (S.write v 1))
  haveI := S.isSimple v
  exact ⟨v, ⟨(LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)).symm.toModuleIso⟩⟩

end P6Species.Spec

end

noncomputable section

namespace P6Species.Spec

variable {B E : Type} [DecidableEq B] (S : Spec B E)

def corner (v : B) (c : K (S.d v)) : S.H :=
  TrivSqZeroExt.inl (Pi.single v c : S.D)

theorem corner_add (v : B) (c d : K (S.d v)) :
    S.corner v (c + d) = S.corner v c + S.corner v d := by
  unfold corner
  rw [Pi.single_add, TrivSqZeroExt.inl_add]

theorem corner_mul (v : B) (c d : K (S.d v)) :
    S.corner v (c * d) = S.corner v c * S.corner v d := by
  unfold corner
  rw [Pi.single_mul, TrivSqZeroExt.inl_mul_inl]

theorem corner_zero (v : B) : S.corner v 0 = 0 := by
  simp [corner]

def node (X : ModuleCat.{0} S.H) (v : B) : AddSubgroup X where
  carrier := {x | S.corner v 1 • x = x}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    change S.corner v 1 • x = x at hx
    change S.corner v 1 • y = y at hy
    exact (smul_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  neg_mem' := by
    intro x hx
    change S.corner v 1 • x = x at hx
    exact (smul_neg _ x).trans (congrArg Neg.neg hx)

theorem fixed {X : ModuleCat.{0} S.H} {v : B} (x : S.node X v) :
    S.corner v 1 • (x : X) = (x : X) := x.property

instance nodeModule (X : ModuleCat.{0} S.H) (v : B) : Module (K (S.d v)) (S.node X v) where
  smul c x := ⟨S.corner v c • (x : X), by
    change S.corner v 1 • (S.corner v c • (x : X)) = S.corner v c • (x : X)
    rw [← mul_smul, ← S.corner_mul, one_mul]⟩
  one_smul x := Subtype.ext (S.fixed x)
  mul_smul c d x := by
    apply Subtype.ext
    change S.corner v (c * d) • (x : X) = S.corner v c • (S.corner v d • (x : X))
    rw [S.corner_mul, mul_smul]
  smul_zero c := Subtype.ext (smul_zero (S.corner v c))
  smul_add c x y := Subtype.ext (smul_add (S.corner v c) (x : X) (y : X))
  add_smul c d x := by
    apply Subtype.ext
    change S.corner v (c + d) • (x : X) = S.corner v c • (x : X) + S.corner v d • (x : X)
    rw [S.corner_add, add_smul]
  zero_smul x := by
    apply Subtype.ext
    change S.corner v 0 • (x : X) = 0
    rw [S.corner_zero, zero_smul]

variable {X Y Z : ModuleCat.{0} S.H}

def dimv (X : ModuleCat.{0} S.H) (v : B) : ℕ :=
  Module.finrank (K (S.d v)) (S.node X v)

theorem corner_simple (v i : B) (c : K (S.d v)) (x : S.simple i) :
    S.read i (S.corner v c • x) = (Pi.single v c : S.D) i * S.read i x := rfl

def nodeSimpleEquiv (i : B) : S.node (S.simple i) i ≃ₗ[K (S.d i)] K (S.d i) where
  toFun x := S.read i x
  invFun c := ⟨S.write i c, by
    change S.corner i 1 • S.write i c = S.write i c
    change S.read i (S.corner i 1 • S.write i c) = c
    rw [S.corner_simple, Pi.single_eq_same, one_mul]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' c x := by
    change S.read i (S.corner i c • (x : S.simple i)) = c * S.read i x
    rw [S.corner_simple, Pi.single_eq_same]
  left_inv _ := rfl
  right_inv _ := rfl

theorem dimv_simple (i : B) : S.dimv (S.simple i) = Pi.single i 1 := by
  funext v
  by_cases h : v = i
  · subst v
    unfold dimv
    rw [(S.nodeSimpleEquiv i).finrank_eq, Module.finrank_self, Pi.single_eq_same]
  · have hz (x : S.node (S.simple i) v) : x = 0 := by
      apply Subtype.ext
      have q := S.corner_simple v i 1 x
      rw [S.fixed, Pi.single_eq_of_ne (Ne.symm h), zero_mul] at q
      exact q
    haveI : Subsingleton (S.node (S.simple i) v) := ⟨fun x y => (hz x).trans (hz y).symm⟩
    rw [Pi.single_eq_of_ne h]
    exact Module.finrank_zero_of_subsingleton

end P6Species.Spec

end

namespace P6FAMILY

open F1 F16 P6HLAY P6P34.Alternating P6Species CategoryTheory Classical

open scoped ModuleCat.Algebra

set_option maxHeartbeats 2000000

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
  {E : Type} [Finite E] (S : Spec B E) (t : B → ℝ)

structure Family where
  obj : {x // x ∈ positiveRoots cs} → ModuleCat.{0} S.H
  finite : ∀ x, Module.Finite S.H (obj x)
  indec : ∀ x, IndecMod (obj x)
  rigid : ∀ x, ExtZero (obj x) (obj x)
  covers : ∀ X : ModuleCat.{0} S.H, Module.Finite S.H X → IndecMod X →
    ∃ x, Nonempty (X ≅ obj x)
  ray : ∀ x, ∃ u : ℝ, 0 < u ∧ P6RAY.OnRay t x.val u (S.dimv (obj x))

variable {S t χ}

variable (χ S t)

end P6FAMILY

noncomputable section

namespace P6Species.Spec

open CategoryTheory

open scoped ModuleCat.Algebra

variable {B E : Type} [DecidableEq B] (S : Spec B E)

instance nodeBase (X : ModuleCat.{0} S.H) (v : B) : Module k (S.node X v) :=
  Module.compHom _ (algebraMap k (K (S.d v)))

instance (priority := high) nodeBaseSmul (X : ModuleCat.{0} S.H) (v : B) :
    SMul k (S.node X v) := (S.nodeBase X v).toSMul

instance nodeTower (X : ModuleCat.{0} S.H) (v : B) :
    IsScalarTower k (K (S.d v)) (S.node X v) :=
  IsScalarTower.of_compHom k (K (S.d v)) (S.node X v)

end P6Species.Spec

end

namespace P6PROJECTIVE

open F16 P6HLAY P6Species CategoryTheory

open scoped ModuleCat.Algebra

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (χ : Bicolouring cs) (S : Spec B (Arrow χ))

def Arrows : Prop :=
  ∀ a, S.src a = a.val.1 ∧ S.tgt a = a.val.2 ∧
    χ.colour (S.src a) = false ∧ χ.colour (S.tgt a) = true ∧
    Module.finrank k (K (S.m a)) = max (S.d (S.src a)) (S.d (S.tgt a))

end P6PROJECTIVE

namespace FAMINB

open P6Species FAMIN

variable {B E : Type} (S : Spec B E)

noncomputable def actOf (X : Type) [AddCommGroup X] [Module S.H X] : Act S.leftMap.toRingHom S.rightMap.toRingHom X where
  d c x := (TrivSqZeroExt.inl c : S.H) • x
  a z x := (TrivSqZeroExt.inr z : S.H) • x
  d_add c x y := smul_add _ x y
  d_addl c c' x := by rw [TrivSqZeroExt.inl_add, add_smul]
  d_one x := by rw [TrivSqZeroExt.inl_one, one_smul]
  d_mul c c' x := by rw [← mul_smul, TrivSqZeroExt.inl_mul_inl]
  a_add z x y := smul_add _ x y
  a_addl z z' x := by rw [TrivSqZeroExt.inr_add, add_smul]
  tgt c z x := by
    rw [← mul_smul, TrivSqZeroExt.inl_mul_inr]
    rfl
  src c z x := by
    rw [← mul_smul, TrivSqZeroExt.inr_mul_inl]
    rfl
  sq z z' x := by rw [← mul_smul, TrivSqZeroExt.inr_mul_inr, zero_smul]

def modOf {X : Type} [AddCommGroup X] (α : Act S.leftMap.toRingHom S.rightMap.toRingHom X) : Module S.H X where
  smul h x := α.d h.fst x + α.a h.snd x
  one_smul x := by
    show α.d 1 x + α.a 0 x = x
    rw [α.d_one, α.a_zerol, add_zero]
  mul_smul h h' x := by
    show α.d (h.fst * h'.fst) x + α.a (h.fst • h'.snd + MulOpposite.op h'.fst • h.snd) x =
      α.d h.fst (α.d h'.fst x + α.a h'.snd x) + α.a h.snd (α.d h'.fst x + α.a h'.snd x)
    have e1 : α.a (h.fst • h'.snd) x = α.d h.fst (α.a h'.snd x) := α.tgt h.fst h'.snd x
    have e2 : α.a (MulOpposite.op h'.fst • h.snd) x = α.a h.snd (α.d h'.fst x) := α.src h'.fst h.snd x
    rw [α.d_mul, α.a_addl, α.d_add, α.a_add, α.sq, add_zero, e1, e2, add_assoc]
  smul_zero h := by
    show α.d h.fst 0 + α.a h.snd 0 = 0
    rw [α.d_zero, α.a_zero, add_zero]
  smul_add h x y := by
    show α.d h.fst (x + y) + α.a h.snd (x + y) = (α.d h.fst x + α.a h.snd x) + (α.d h.fst y + α.a h.snd y)
    rw [α.d_add, α.a_add]
    abel
  add_smul h h' x := by
    show α.d (h.fst + h'.fst) x + α.a (h.snd + h'.snd) x =
      (α.d h.fst x + α.a h.snd x) + (α.d h'.fst x + α.a h'.snd x)
    rw [α.d_addl, α.a_addl]
    abel
  zero_smul x := by
    show α.d 0 x + α.a 0 x = 0
    rw [α.d_zerol, α.a_zerol, add_zero]

variable {X Y : Type} [AddCommGroup X] [Module S.H X] [AddCommGroup Y] [Module S.H Y]

/-- (c) Linear maps are equivariant maps, and conversely. -/
theorem equi_of_linear (f : X →ₗ[S.H] Y) : Equi (actOf S X) (actOf S Y) f.toAddMonoidHom :=
  ⟨fun _ x => map_smul f _ x, fun _ x => map_smul f _ x⟩

def linear_of_equi (h : X →+ Y) (hh : Equi (actOf S X) (actOf S Y) h) : X →ₗ[S.H] Y where
  toFun := h
  map_add' := map_add h
  map_smul' r x := by
    have e1 : h ((TrivSqZeroExt.inl r.fst : S.H) • x) = (TrivSqZeroExt.inl r.fst : S.H) • h x := hh.d _ _
    have e2 : h ((TrivSqZeroExt.inr r.snd : S.H) • x) = (TrivSqZeroExt.inr r.snd : S.H) • h x := hh.a _ _
    show h (r • x) = r • h x
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq r, add_smul, add_smul, map_add, e1, e2]

theorem indecMod_of_indec (M : ModuleCat.{0} S.H) (h : Indec (actOf S M)) : P6HLAY.IndecMod M := by
  obtain ⟨⟨x, hx⟩, hI⟩ := h
  refine ⟨⟨⟨x, 0, hx⟩⟩, fun p q hpq => ?_⟩
  have hid : ∀ y : M, (p.subtype.comp (Submodule.linearProjOfIsCompl p q hpq))
      ((p.subtype.comp (Submodule.linearProjOfIsCompl p q hpq)) y) =
        (p.subtype.comp (Submodule.linearProjOfIsCompl p q hpq)) y := fun y =>
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hpq
      (Submodule.linearProjOfIsCompl p q hpq y))
  rcases hI (p.subtype.comp (Submodule.linearProjOfIsCompl p q hpq)).toAddMonoidHom
    (equi_of_linear S _) hid with h0 | h1
  · left
    refine (Submodule.eq_bot_iff p).2 fun y hy => ?_
    have h2 : ((Submodule.linearProjOfIsCompl p q hpq y : p) : M) = y :=
      congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hpq ⟨y, hy⟩)
    exact h2.symm.trans (h0 y)
  · right
    refine (Submodule.eq_bot_iff q).2 fun y hy => ?_
    have h2 : ((Submodule.linearProjOfIsCompl p q hpq y : p) : M) = 0 :=
      congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right hpq ⟨y, hy⟩)
    exact (h1 y).symm.trans h2

theorem extZero_of_rigid (M : ModuleCat.{0} S.H) (h : Rigid (actOf S M)) : P6HLAY.ExtZero M M := by
  intro N f g fi gs ex
  have hex : ∀ y, g.toAddMonoidHom y = 0 ↔ ∃ x, f.toAddMonoidHom x = y := fun y => ex y
  obtain ⟨s, hs, hgs⟩ := h N (actOf S N) f.toAddMonoidHom g.toAddMonoidHom (equi_of_linear S f)
    (equi_of_linear S g) fi gs hex
  exact ⟨linear_of_equi S s hs, LinearMap.ext fun x => hgs x⟩

section colour

variable [DecidableEq B] [DecidableEq E]

/-- The colour idempotent of a bicoloured species: the sum of the vertex idempotents of the colour `false`
(the sources), when every arrow runs from colour `false` to colour `true`. -/
noncomputable def bipOf (col : B → Bool) (hs : ∀ e, col (S.src e) = false) (ht : ∀ e, col (S.tgt e) = true) :
    Bip S.leftMap.toRingHom S.rightMap.toRingHom where
  w := fun i => if col i = false then 1 else 0
  idem := by
    funext i
    show (if col i = false then (1 : K (S.d i)) else 0) * (if col i = false then 1 else 0) =
      if col i = false then 1 else 0
    by_cases h : col i = false
    · rw [if_pos h, one_mul]
    · rw [if_neg h, zero_mul]
  hr := by
    funext e
    show S.atSrc e (if col (S.src e) = false then 1 else 0) = 1
    rw [if_pos (hs e), map_one]
  hl := by
    funext e
    show S.atTgt e (if col (S.tgt e) = false then 1 else 0) = 0
    rw [if_neg (by rw [ht e]; decide), map_zero]

end colour

end FAMINB

namespace FAMINB

open P6Species FAMIN

section data

variable {B E : Type} (S : Spec B E)

/-- Step A(2): the vertex algebra of a species on finitely many vertices is semisimple. -/
theorem semisimpleD [Finite B] : IsSemisimpleRing S.D := FAMIN.semisimple_pi _

/-- Step A(1), source side: the dual-basis datum of the arrow bimodule over the source-side map. -/
theorem dualRight [Fintype E] [DecidableEq E] [DecidableEq B] : Nonempty (Dual S.rightMap.toRingHom) :=
  FAMIN.pi_dual (fun i => K (S.d i)) (fun e => K (S.m e)) S.src (fun e => (S.atSrc e).toRingHom)
    S.rightMap.toRingHom (fun _ _ => rfl)

/-- Step A(1), target side: the dual-basis datum of the arrow bimodule over the target-side map. -/
theorem dualLeft [Fintype E] [DecidableEq E] [DecidableEq B] : Nonempty (Dual S.leftMap.toRingHom) :=
  FAMIN.pi_dual (fun i => K (S.d i)) (fun e => K (S.m e)) S.tgt (fun e => (S.atTgt e).toRingHom)
    S.leftMap.toRingHom (fun _ _ => rfl)

theorem actOf_modOf {Z : Type} [AddCommGroup Z] (α : Act S.leftMap.toRingHom S.rightMap.toRingHom Z) :
    @actOf B E S Z _ (modOf S α) = α := by
  refine Act.ext' ?_ ?_
  · funext c x
    show α.d c x + α.a 0 x = α.d c x
    rw [α.a_zerol, add_zero]
  · funext z x
    show α.d 0 x + α.a z x = α.a z x
    rw [α.d_zerol, zero_add]

theorem indec_of_indecMod (M : ModuleCat.{0} S.H) (h : P6HLAY.IndecMod M) : Indec (actOf S M) := by
  obtain ⟨hn, hI⟩ := h
  haveI := hn
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  refine ⟨⟨x, hx⟩, fun e he hee => ?_⟩
  let f : M →ₗ[S.H] M := linear_of_equi S e he
  have hff : ∀ y, f (f y) = f y := hee
  have hc : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
    refine IsCompl.of_eq ?_ ?_
    · refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
      obtain ⟨⟨x', rfl⟩, hk⟩ := Submodule.mem_inf.1 hy
      have h0 : f (f x') = 0 := LinearMap.mem_ker.1 hk
      rw [← hff x']
      exact h0
    · refine Submodule.eq_top_iff'.2 fun z => ?_
      refine Submodule.mem_sup.2 ⟨f z, ⟨z, rfl⟩, z - f z, ?_, by abel⟩
      show f (z - f z) = 0
      rw [map_sub, hff, sub_self]
  rcases hI _ _ hc with h0 | h1
  · left
    intro y
    have hy : f y ∈ LinearMap.range f := ⟨y, rfl⟩
    rw [h0] at hy
    exact (Submodule.mem_bot _).1 hy
  · right
    intro y
    have hy : f y - y ∈ LinearMap.ker f := by
      show f (f y - y) = 0
      rw [map_sub, hff, sub_self]
    rw [h1] at hy
    exact sub_eq_zero.1 ((Submodule.mem_bot _).1 hy)

theorem iso_of_iso (M N : ModuleCat.{0} S.H) (h : Iso (actOf S M) (actOf S N)) : Nonempty (M ≅ N) := by
  obtain ⟨e, he⟩ := h
  exact ⟨(LinearEquiv.ofBijective (linear_of_equi S e.toAddMonoidHom he) e.bijective).toModuleIso⟩

end data

end FAMINB

namespace FAMINB

open P6Species FAMIN

section endobjects

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] (S : Spec B E)

/-- The species of a Spec with a bicolouring, with its dual data on both sides (chosen). -/
noncomputable def sysOf (col : B → Bool) (hs : ∀ e, col (S.src e) = false) (ht : ∀ e, col (S.tgt e) = true) :
    Sys (fun i => K (S.d i)) S.A :=
  ⟨S.leftMap.toRingHom, S.rightMap.toRingHom, bipOf S col hs ht, Classical.choice (dualRight S),
    Classical.choice (dualLeft S)⟩

noncomputable def objOf {X : Type} [AddCommGroup X] (α : Act S.leftMap.toRingHom S.rightMap.toRingHom X) :
    ModuleCat.{0} S.H := @ModuleCat.of S.H _ X _ (modOf S α)

theorem cls_fields (col : B → Bool) (hs : ∀ e, col (S.src e) = false) (ht : ∀ e, col (S.tgt e) = true)
    (j : B) (r : ℕ) {X : Type} [AddCommGroup X] (α : Act S.leftMap.toRingHom S.rightMap.toRingHom X)
    (h : Cls j r (sysOf S col hs ht) X α) :
    Module.Finite S.H (objOf S α) ∧ P6HLAY.IndecMod (objOf S α) ∧ P6HLAY.ExtZero (objOf S α) (objOf S α) := by
  haveI : IsSemisimpleRing (∀ i, K (S.d i)) := semisimpleD S
  have hf : Finite X := Cls.finite j r (sysOf S col hs ht) X α h
  have hi : Indec (@actOf B E S X _ (modOf S α)) := by
    rw [actOf_modOf]
    exact Cls.indec j r (sysOf S col hs ht) X α h
  have hr : Rigid (@actOf B E S X _ (modOf S α)) := by
    rw [actOf_modOf]
    exact Cls.rigid j r (sysOf S col hs ht) X α h
  refine ⟨?_, indecMod_of_indec S (objOf S α) hi, extZero_of_rigid S (objOf S α) hr⟩
  haveI : Finite (objOf S α) := hf
  exact Module.Finite.of_finite

end endobjects

end FAMINB

namespace FAMINB

open P6Species FAMIN

section endobjects2

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] (S : Spec B E)

theorem iso_objOf (M : ModuleCat.{0} S.H) {X : Type} [AddCommGroup X]
    (α : Act S.leftMap.toRingHom S.rightMap.toRingHom X) (h : Iso (actOf S M) α) :
    Nonempty (M ≅ objOf S α) := by
  refine iso_of_iso S M (objOf S α) ?_
  show Iso (actOf S M) (@actOf B E S X _ (modOf S α))
  rw [actOf_modOf]
  exact h

theorem card_node {X : Type} [AddCommGroup X] [Finite X]
    (α : Act S.leftMap.toRingHom S.rightMap.toRingHom X) (v : B) :
    Nat.card (α.node (Pi.single v 1)) = Nat.card (K (S.d v)) ^ S.dimv (objOf S α) v := by
  have hmem : ∀ x : X, x ∈ α.node (Pi.single v 1) ↔ x ∈ S.node (objOf S α) v := by
    intro x
    show α.d (Pi.single v 1) x = x ↔ α.d (Pi.single v 1) x + α.a 0 x = x
    rw [α.a_zerol, add_zero]
  have e1 : Nat.card (α.node (Pi.single v 1)) = Nat.card (S.node (objOf S α) v) :=
    Nat.card_congr (Equiv.subtypeEquivRight hmem)
  haveI : Finite (objOf S α) := ‹Finite X›
  haveI : Fintype (K (S.d v)) := Fintype.ofFinite _
  haveI : Fintype (S.node (objOf S α) v) := Fintype.ofFinite _
  rw [e1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

end endobjects2

end FAMINB

namespace FAMROOTS

open F16 P6P34.Alternating

section roots

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

/-- D3 (second half): the product of the reflections of colour `b` sends a simple root of colour `b` to its negative. -/
theorem col_simple {b : Bool} {j : B} (hj : χ.colour j = b) :
    col χ b (F16.simpleRoot j) = -F16.simpleRoot j :=
  F20.TauApi.TauInt.prod_simpleRoot_self cs (F44.Bridge.to20 χ) hj

/-- D3 (first half): a positive root that is no simple root of colour `b` is sent to a positive root. -/
theorem col_pos (b : Bool) {x : B →₀ ℝ} (hx : x ∈ F16.positiveRoots cs)
    (hne : ∀ i, χ.colour i = b → x ≠ F16.simpleRoot i) : col χ b x ∈ F16.positiveRoots cs :=
  F20.TauApi.prod_mem_positiveRoots cs (F44.Bridge.to20 χ) b x hx hne

/-- The colour products send roots to roots. -/
theorem col_root (b : Bool) {x : B →₀ ℝ} (hx : x ∈ F16.roots cs) : col χ b x ∈ F16.roots cs :=
  F16.Glue.geometricRepresentation_mem_roots cs (χ.prod b) hx

/-- D4 (first half): a root with nonnegative coordinates is a positive root. -/
theorem pos_of_nonneg {x : B →₀ ℝ} (hx : x ∈ F16.roots cs) (h : ∀ i, 0 ≤ x i) : x ∈ F16.positiveRoots cs :=
  ⟨hx, h⟩

end roots

end FAMROOTS

namespace FAMROOTS

open F16 P6P34.Alternating Classical

section walk

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The alternating walk: `alt χ b k x` applies `k` colour products to `x`, the first one of colour `b`. -/
noncomputable def alt : Bool → ℕ → (B →₀ ℝ) → (B →₀ ℝ)
  | _, 0, x => x
  | b, k + 1, x => alt (!b) k (col χ b x)

theorem alt_two (b : Bool) (k : ℕ) (x : B →₀ ℝ) : alt χ b (k + 2) x = alt χ b k (col χ (!b) (col χ b x)) := by
  show alt χ (!(!b)) k (col χ (!b) (col χ b x)) = _
  rw [Bool.not_not]

theorem alt_even (b : Bool) (k : ℕ) (x : B →₀ ℝ) :
    alt χ b (2 * k) x = ρ ((χ.prod (!b) * χ.prod b) ^ k) x := by
  induction k generalizing x with
  | zero =>
    show x = ρ ((χ.prod (!b) * χ.prod b) ^ 0) x
    rw [pow_zero, F16.Glue.geometricRepresentation_one_apply]
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [e, alt_two, ih, pow_succ, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_mul_apply]
    rfl

/-- The orbit sum of a group element without a fixed vector is zero. -/
theorem orbit_sum (w : W) (hinj : ∀ y : B →₀ ℝ, ρ w y = y → y = 0) (x : B →₀ ℝ) :
    ∑ k ∈ Finset.range (orderOf w), ρ (w ^ k) x = 0 := by
  apply hinj
  rw [map_sum]
  have h1 : ∀ k, ρ w (ρ (w ^ k) x) = ρ (w ^ (k + 1)) x := by
    intro k
    rw [pow_succ', F16.Glue.geometricRepresentation_mul_apply]
  simp only [h1]
  have h2 := Finset.sum_range_succ (fun k => ρ (w ^ k) x) (orderOf w)
  have h3 := Finset.sum_range_succ' (fun k => ρ (w ^ k) x) (orderOf w)
  simp only [pow_orderOf_eq_one, pow_zero] at h2 h3
  exact add_right_cancel (h3.symm.trans h2)

theorem exists_neg (w : W) (hinj : ∀ y : B →₀ ℝ, ρ w y = y → y = 0) {x : B →₀ ℝ} (hx : x ≠ 0)
    (hnn : ∀ i, 0 ≤ x i) : ∃ k, k < orderOf w ∧ ∃ i, ρ (w ^ k) x i < 0 := by
  by_contra hcon
  push_neg at hcon
  apply hx
  ext i
  have hs : ∑ k ∈ Finset.range (orderOf w), (ρ (w ^ k) x) i = 0 := by
    rw [← Finsupp.finsetSum_apply, orbit_sum w hinj x]
    rfl
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k hk => hcon k (Finset.mem_range.mp hk) i)).mp hs 0 (Finset.mem_range.mpr (orderOf_pos w))
  rw [pow_zero, F16.Glue.geometricRepresentation_one_apply] at h0
  simpa using h0

theorem prod_swap_mul (b : Bool) : (χ.prod b * χ.prod (!b)) * (χ.prod (!b) * χ.prod b) = 1 := by
  rw [mul_assoc, ← mul_assoc (χ.prod (!b)), F44.Bridge.prod_mul_self, one_mul, F44.Bridge.prod_mul_self]

theorem cox_inj (b : Bool) : ∀ y : B →₀ ℝ, ρ (χ.prod (!b) * χ.prod b) y = y → y = 0 := by
  have hf : ∀ y : B →₀ ℝ, ρ (χ.prod true * χ.prod false) y = y → y = 0 := by
    intro y hy
    apply (F16.one_sub_cox_bijective cs χ).1.1
    rw [map_zero, LinearMap.sub_apply, LinearMap.id_apply, hy, sub_self]
  cases b
  · exact hf
  · intro y hy
    apply hf y
    have hy' : ρ (χ.prod false * χ.prod true) y = y := hy
    have h2 := congrArg (ρ (χ.prod true * χ.prod false)) hy'
    rw [← F16.Glue.geometricRepresentation_mul_apply] at h2
    have h1 : (χ.prod true * χ.prod false) * (χ.prod false * χ.prod true) = 1 := prod_swap_mul χ true
    rw [h1, F16.Glue.geometricRepresentation_one_apply] at h2
    exact h2.symm

theorem order_swap (b : Bool) :
    orderOf (χ.prod (!b) * χ.prod b) = orderOf (χ.prod true * χ.prod false) := by
  cases b
  · rfl
  · have h : χ.prod false * χ.prod true = (χ.prod true * χ.prod false)⁻¹ :=
      eq_inv_of_mul_eq_one_left (prod_swap_mul χ false)
    show orderOf (χ.prod false * χ.prod true) = _
    rw [h, orderOf_inv]

/-- The stopping predicate: within `n` steps the walk from `x` with first colour `b` has a negative coordinate. -/
def Stops (b : Bool) (x : B →₀ ℝ) (n : ℕ) : Prop := ∃ m, m ≤ n ∧ ∃ i, alt χ b m x i < 0

theorem Stops.mono {b : Bool} {x : B →₀ ℝ} {n n' : ℕ} (h : Stops χ b x n) (hn : n ≤ n') : Stops χ b x n' := by
  obtain ⟨m, hm, hi⟩ := h
  exact ⟨m, hm.trans hn, hi⟩

theorem stops_zero {b : Bool} {x : B →₀ ℝ} : Stops χ b x 0 ↔ ∃ i, x i < 0 := by
  constructor
  · rintro ⟨m, hm, i, hi⟩
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨0, le_refl 0, i, hi⟩

theorem stops_succ {b : Bool} {x : B →₀ ℝ} {n : ℕ} :
    Stops χ b x (n + 1) ↔ (∃ i, x i < 0) ∨ Stops χ (!b) (col χ b x) n := by
  constructor
  · rintro ⟨m, hm, i, hi⟩
    cases m with
    | zero => exact Or.inl ⟨i, hi⟩
    | succ m => exact Or.inr ⟨m, Nat.le_of_succ_le_succ hm, i, hi⟩
  · rintro (⟨i, hi⟩ | ⟨m, hm, i, hi⟩)
    · exact ⟨0, Nat.zero_le _, i, hi⟩
    · exact ⟨m + 1, Nat.succ_le_succ hm, i, hi⟩

/-- D2, termination by the orbit sum: a nonzero vector with nonnegative coordinates gets a negative coordinate within
twice the order of the bipartite Coxeter element many alternating steps, whatever the first colour. -/
theorem stops_of_nonneg (b : Bool) {x : B →₀ ℝ} (hx : x ≠ 0) (hnn : ∀ i, 0 ≤ x i) :
    Stops χ b x (2 * orderOf (χ.prod true * χ.prod false)) := by
  obtain ⟨k, hk, i, hi⟩ := exists_neg (χ.prod (!b) * χ.prod b) (cox_inj χ b) hx hnn
  rw [order_swap χ b] at hk
  refine ⟨2 * k, by omega, i, ?_⟩
  rw [alt_even]
  exact hi

end walk

end FAMROOTS

namespace FAMROOTS

open F16 P6P34.Alternating Classical

section scaled

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "α" => F16.simpleRoot

/-- The coordinates of a colour product (P6RAY.black_apply for either colour). -/
theorem col_apply (b : Bool) (x : B →₀ ℝ) (j : B) :
    col χ b x j = x j - (if χ.colour j = b then 2 * G (α j) x else 0) := by
  rw [col, F44.Bridge.prod_apply]
  simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_filter]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [F16.Glue.simpleRoot_apply_self]
  · intro i _ h
    simp [F16.simpleRoot, h]
  · simp

variable {d : B → ℕ} {t : B → ℝ}

/-- D1, the reflection formula of the scaled vector, from the exponent identity in Euler form. -/
theorem onRay_col (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j))
    (b : Bool) {x : B →₀ ℝ} {u : ℝ} {n n' : B → ℕ} (hn : P6RAY.OnRay t x u n)
    (hsrc : ∀ j, χ.colour j ≠ b → n' j = n j)
    (hsink : ∀ j, χ.colour j = b → ((d j : ℤ) * (n' j : ℤ) + (d j : ℤ) * (n j : ℤ)) =
      -∑ i ∈ Finset.univ.erase j, (P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ)) :
    P6RAY.OnRay t (col χ b x) u n' := by
  unfold P6RAY.OnRay at hn ⊢
  intro j
  rw [col_apply]
  by_cases hj : χ.colour j = b
  · rw [if_pos hj, P6RAY.form_sum]
    have h1 : ((d j : ℝ) * (n' j : ℝ) + (d j : ℝ) * (n j : ℝ)) =
        -∑ i ∈ Finset.univ.erase j,
          ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) * (n i : ℝ) := by
      have h0 := congrArg (fun z : ℤ => (z : ℝ)) (hsink j hj)
      push_cast at h0 ⊢
      exact h0
    have h2 : ((d j : ℝ) * (n' j : ℝ) + (d j : ℝ) * (n j : ℝ)) =
        -∑ i ∈ Finset.univ.erase j, (2 * t i * t j * G (α j) (α i)) * (n i : ℝ) := by
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [he i j, F16.Glue.geometricForm_comm (M := M) (α i) (α j)]
    have h3 : ∑ i, x i * G (α j) (α i) =
        x j * G (α j) (α j) + ∑ i ∈ Finset.univ.erase j, x i * G (α j) (α i) :=
      (Finset.add_sum_erase Finset.univ (fun i => x i * G (α j) (α i)) (Finset.mem_univ j)).symm
    have h4 : 2 * t j * (u * ∑ i ∈ Finset.univ.erase j, x i * G (α j) (α i)) =
        ∑ i ∈ Finset.univ.erase j, (2 * t i * t j * G (α j) (α i)) * (n i : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have h := hn i
      calc 2 * t j * (u * (x i * G (α j) (α i))) = 2 * t j * ((u * x i) * G (α j) (α i)) := by ring
        _ = 2 * t j * (((n i : ℝ) * t i) * G (α j) (α i)) := by rw [← h]
        _ = (2 * t i * t j * G (α j) (α i)) * (n i : ℝ) := by ring
    rw [← h4] at h2
    apply mul_left_cancel₀ (ne_of_gt (ht j))
    rw [h3, F16.Glue.geometricForm_simpleRoot_self, mul_one]
    have hd := hs j
    have hj0 := hn j
    linear_combination ((n' j : ℝ) + (n j : ℝ)) * hd + h2 - t j * hj0
  · rw [if_neg hj, sub_zero, hsrc j hj]
    exact hn j

/-- A sum over the arrows as a double sum over the vertices. -/
theorem sum_arrow (F : B → B → ℤ) :
    ∑ a : P6Species.Arrow χ, F a.val.1 a.val.2 =
      ∑ i, ∑ k, if ((F36.coxeterGraph M).Adj i k ∧ χ.colour i = false) then F i k else 0 := by
  have h1 : ∑ a : P6Species.Arrow χ, F a.val.1 a.val.2 =
      ∑ p ∈ Finset.univ.filter (fun p : B × B => (F36.coxeterGraph M).Adj p.1 p.2 ∧ χ.colour p.1 = false),
        F p.1 p.2 :=
    (Finset.sum_subtype _ (fun p => by simp) (fun p : B × B => F p.1 p.2)).symm
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]

theorem same_false (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j)) {i j : B} (hij : i ≠ j)
    (hi : χ.colour i = false) (hj : χ.colour j = false) : M i j = 2 := by
  by_contra hM
  have hM' : ¬ M j i = 2 := by rw [M.symmetric j i]; exact hM
  have hG : G (α i) (α j) = 0 :=
    F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij (hi.trans hj.symm)
  have h := he i j
  rw [hG, mul_zero] at h
  have h0 : P6SCALE.euler χ d i j + P6SCALE.euler χ d j i = 0 := by exact_mod_cast h
  have hdi : 0 < d i := by
    have h9 : (0 : ℝ) < (d i : ℝ) := by rw [← hs i]; exact pow_pos (ht i) 2
    exact_mod_cast h9
  have hi' : ¬ (χ.colour i = true) := by simp [hi]
  have hj' : ¬ (χ.colour j = true) := by simp [hj]
  unfold P6SCALE.euler at h0
  rw [if_neg hij, if_neg hM, if_neg hi', if_neg (Ne.symm hij), if_neg hM', if_neg hj'] at h0
  have h7 := le_max_left (d i) (d j)
  omega

/-- The arrow sum at a vertex of colour true (a sink of the given orientation) in Euler form. -/
theorem arrows_true (n : B → ℕ) {j : B} (hj : χ.colour j = true) :
    (∑ a : P6Species.Arrow χ,
      if a.val.2 = j then ((max (d a.val.1) (d a.val.2) : ℕ) : ℤ) * (n a.val.1 : ℤ) else 0) =
      -∑ i ∈ Finset.univ.erase j, (P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ) := by
  refine (sum_arrow χ (fun i k => if k = j then ((max (d i) (d k) : ℕ) : ℤ) * (n i : ℤ) else 0)).trans ?_
  let g : B → ℤ := fun i => if ((F36.coxeterGraph M).Adj i j ∧ χ.colour i = false) then
    ((max (d i) (d j) : ℕ) : ℤ) * (n i : ℤ) else 0
  have inner : ∀ i, (∑ k, if ((F36.coxeterGraph M).Adj i k ∧ χ.colour i = false) then
      (if k = j then ((max (d i) (d k) : ℕ) : ℤ) * (n i : ℤ) else 0) else 0) = g i := by
    intro i
    rw [Finset.sum_eq_single j]
    · simp [g]
    · intro k _ hk
      simp [hk]
    · simp
  have hjj : g j = 0 := by simp [g]
  have e1 : ∑ i, g i = ∑ i ∈ Finset.univ.erase j, g i := (Finset.sum_erase Finset.univ hjj).symm
  have e2 : ∀ i ∈ Finset.univ.erase j,
      g i = -((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ)) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    by_cases hM : M i j = 2
    · have hM' : M j i = 2 := by rw [M.symmetric j i]; exact hM
      simp [g, P6SCALE.euler, F36.Glue.coxeterGraph_adj_iff, hij, Ne.symm hij, hM, hM']
    · have hM' : ¬ M j i = 2 := by rw [M.symmetric j i]; exact hM
      cases hc : χ.colour i <;>
        simp [g, P6SCALE.euler, F36.Glue.coxeterGraph_adj_iff, hij, Ne.symm hij, hM, hM', hc, hj]
  calc _ = ∑ i, g i := Finset.sum_congr rfl (fun i _ => inner i)
    _ = ∑ i ∈ Finset.univ.erase j, g i := e1
    _ = ∑ i ∈ Finset.univ.erase j, -((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ)) :=
      Finset.sum_congr rfl e2
    _ = _ := Finset.sum_neg_distrib _

/-- The arrow sum at a vertex of colour false (a sink of the reversed orientation) in Euler form. -/
theorem arrows_false (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j)) (n : B → ℕ) {j : B} (hj : χ.colour j = false) :
    (∑ a : P6Species.Arrow χ,
      if a.val.1 = j then ((max (d a.val.1) (d a.val.2) : ℕ) : ℤ) * (n a.val.2 : ℤ) else 0) =
      -∑ i ∈ Finset.univ.erase j, (P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ) := by
  refine (sum_arrow χ (fun i k => if i = j then ((max (d i) (d k) : ℕ) : ℤ) * (n k : ℤ) else 0)).trans ?_
  let g : B → ℤ := fun k => if (F36.coxeterGraph M).Adj j k then
    ((max (d j) (d k) : ℕ) : ℤ) * (n k : ℤ) else 0
  have outer : (∑ i, ∑ k, if ((F36.coxeterGraph M).Adj i k ∧ χ.colour i = false) then
      (if i = j then ((max (d i) (d k) : ℕ) : ℤ) * (n k : ℤ) else 0) else 0) = ∑ k, g k := by
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [g, hj]
    · intro i _ hi
      refine Finset.sum_eq_zero (fun k _ => ?_)
      simp [hi]
    · simp
  have hjj : g j = 0 := by simp [g]
  have e1 : ∑ k, g k = ∑ k ∈ Finset.univ.erase j, g k := (Finset.sum_erase Finset.univ hjj).symm
  have e2 : ∀ i ∈ Finset.univ.erase j,
      g i = -((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ)) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    by_cases hM : M i j = 2
    · have hM' : M j i = 2 := by rw [M.symmetric j i]; exact hM
      simp [g, P6SCALE.euler, F36.Glue.coxeterGraph_adj_iff, hij, Ne.symm hij, hM, hM']
    · have hM' : ¬ M j i = 2 := by rw [M.symmetric j i]; exact hM
      have hc : χ.colour i = true := by
        by_contra hcf
        exact hM (same_false χ ht hs he hij (by simpa using hcf) hj)
      simp [g, P6SCALE.euler, F36.Glue.coxeterGraph_adj_iff, hij, Ne.symm hij, hM, hM', hc, hj]
  calc _ = ∑ k, g k := outer
    _ = ∑ k ∈ Finset.univ.erase j, g k := e1
    _ = ∑ i ∈ Finset.univ.erase j, -((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ)) :=
      Finset.sum_congr rfl e2
    _ = _ := Finset.sum_neg_distrib _

end scaled

end FAMROOTS

namespace FAMROOTS

open F16 P6P34.Alternating Classical

section ray

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "α" => F16.simpleRoot

variable {d : B → ℕ} {t : B → ℝ}

/-- D1 at the colour true (the sinks of the given orientation), exponent identity as a sum over the arrows into `j`. -/
theorem onRay_col_true (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j))
    {x : B →₀ ℝ} {u : ℝ} {n n' : B → ℕ} (hn : P6RAY.OnRay t x u n)
    (hsrc : ∀ j, χ.colour j = false → n' j = n j)
    (hsink : ∀ j, χ.colour j = true → ((d j : ℤ) * (n' j : ℤ) + (d j : ℤ) * (n j : ℤ)) =
      ∑ a : P6Species.Arrow χ,
        if a.val.2 = j then ((max (d a.val.1) (d a.val.2) : ℕ) : ℤ) * (n a.val.1 : ℤ) else 0) :
    P6RAY.OnRay t (col χ true x) u n' :=
  onRay_col χ ht hs he true hn (fun j hj => hsrc j (by simpa using hj))
    (fun j hj => (hsink j hj).trans (arrows_true χ n hj))

/-- D1 at the colour false (the sinks of the reversed orientation), exponent identity as a sum over the arrows out of
`j`. -/
theorem onRay_col_false (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j))
    {x : B →₀ ℝ} {u : ℝ} {n n' : B → ℕ} (hn : P6RAY.OnRay t x u n)
    (hsrc : ∀ j, χ.colour j = true → n' j = n j)
    (hsink : ∀ j, χ.colour j = false → ((d j : ℤ) * (n' j : ℤ) + (d j : ℤ) * (n j : ℤ)) =
      ∑ a : P6Species.Arrow χ,
        if a.val.1 = j then ((max (d a.val.1) (d a.val.2) : ℕ) : ℤ) * (n a.val.2 : ℤ) else 0) :
    P6RAY.OnRay t (col χ false x) u n' :=
  onRay_col χ ht hs he false hn (fun j hj => hsrc j (by simpa using hj))
    (fun j hj => (hsink j hj).trans (arrows_false χ ht hs he n hj))

theorem col_smul (b : Bool) (c : ℝ) (x : B →₀ ℝ) : col χ b (c • x) = c • col χ b x := by
  unfold col
  exact map_smul _ c x

/-- The scaled vector of a dimension vector: coordinates `n i * t i`. -/
noncomputable def zvec (t : B → ℝ) (n : B → ℕ) : B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (fun i => (n i : ℝ) * t i)

theorem zvec_apply (n : B → ℕ) (i : B) : zvec t n i = (n i : ℝ) * t i := by simp [zvec]

theorem onRay_zvec (n : B → ℕ) : P6RAY.OnRay t (zvec t n) 1 n := fun i => by rw [one_mul, zvec_apply]

theorem onRay_unique {x y : B →₀ ℝ} {u : ℝ} {n : B → ℕ} (hu : u ≠ 0) (hx : P6RAY.OnRay t x u n)
    (hy : P6RAY.OnRay t y u n) : x = y := by
  ext i
  exact mul_left_cancel₀ hu ((hx i).symm.trans (hy i))

theorem zvec_nonneg (ht : ∀ i, 0 < t i) (n : B → ℕ) (i : B) : 0 ≤ zvec t n i := by
  rw [zvec_apply]
  exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (ht i))

theorem zvec_ne_zero (ht : ∀ i, 0 < t i) {n : B → ℕ} {i : B} (hi : n i ≠ 0) : zvec t n ≠ 0 := by
  intro h
  have h1 : zvec t n i = 0 := by rw [h]; rfl
  rw [zvec_apply] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hi (by exact_mod_cast h2)
  · exact (ne_of_gt (ht i)) h2

/-- The scaled vector of the simple object at `j` is `t j` times the simple root. -/
theorem zvec_single (j : B) : zvec t (Pi.single j 1) = t j • F16.simpleRoot j := by
  ext i
  rw [zvec_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    simp [F16.Glue.simpleRoot_apply_self]
  · simp [F16.simpleRoot, Finsupp.single_apply, h, Ne.symm h]

end ray

end FAMROOTS

namespace FAMROOTS

open F16 P6P34.Alternating Classical

section cards

variable {B : Type} [Fintype B] [DecidableEq B]

/-- From cardinalities to exponents: if the vertex parts have `(2 ^ d i) ^ n i` and `(2 ^ d i) ^ n' i` elements, the
edge `e` has degree `r e` over its source side, and the count of the edge-count lemma holds at `j`, then the exponent
identity holds at `j`. -/
theorem exponent_of_card {E : Type} [Fintype E] (src tgt : E → B) (m r : E → ℕ) (d : B → ℕ)
    (c c' n n' : B → ℕ) (hc : ∀ i, c i = (2 ^ d i) ^ n i) (hc' : ∀ i, c' i = (2 ^ d i) ^ n' i)
    (hr : ∀ e, 2 ^ m e = (2 ^ d (src e)) ^ r e) (j : B)
    (h : c' j * c j = ∏ e ∈ Finset.univ.filter (fun e => tgt e = j), c (src e) ^ r e) :
    d j * n' j + d j * n j = ∑ e ∈ Finset.univ.filter (fun e => tgt e = j), m e * n (src e) := by
  have h1 : c' j * c j = 2 ^ (d j * n' j + d j * n j) := by
    rw [hc, hc', ← pow_mul, ← pow_mul, ← pow_add]
  have h2 : ∏ e ∈ Finset.univ.filter (fun e => tgt e = j), c (src e) ^ r e =
      2 ^ (∑ e ∈ Finset.univ.filter (fun e => tgt e = j), m e * n (src e)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl (fun e _ => ?_)
    calc c (src e) ^ r e = ((2 ^ d (src e)) ^ n (src e)) ^ r e := by rw [hc]
      _ = ((2 ^ d (src e)) ^ r e) ^ n (src e) := pow_right_comm _ _ _
      _ = (2 ^ m e) ^ n (src e) := by rw [← hr e]
      _ = 2 ^ (m e * n (src e)) := by rw [← pow_mul]
  exact Nat.pow_right_injective (le_refl 2) (h1.symm.trans (h.trans h2))

end cards

section spec

open P6Species

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "α" => F16.simpleRoot

variable {t : B → ℝ}

/-- D1 from the cardinalities, colour true (the given orientation; sinks = targets of the arrows). -/
theorem onRay_col_card_true (S : Spec B (Arrow χ)) (ha : P6PROJECTIVE.Arrows χ S)
    (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j))
    {x : B →₀ ℝ} {u : ℝ} {n n' : B → ℕ} (hn : P6RAY.OnRay t x u n)
    (c c' : B → ℕ) (r : Arrow χ → ℕ)
    (hc : ∀ i, c i = (2 ^ S.d i) ^ n i) (hc' : ∀ i, c' i = (2 ^ S.d i) ^ n' i)
    (hr : ∀ a, 2 ^ Module.finrank k (K (S.m a)) = (2 ^ S.d (S.src a)) ^ r a)
    (hsrc : ∀ j, χ.colour j = false → n' j = n j)
    (hsink : ∀ j, χ.colour j = true →
      c' j * c j = ∏ e ∈ Finset.univ.filter (fun e => S.tgt e = j), c (S.src e) ^ r e) :
    P6RAY.OnRay t (col χ true x) u n' := by
  refine onRay_col_true χ ht hs he hn hsrc (fun j hj => ?_)
  have h1 := exponent_of_card S.src S.tgt (fun a => Module.finrank k (K (S.m a))) r S.d c c' n n' hc hc' hr j
    (hsink j hj)
  have h3 : S.d j * n' j + S.d j * n j = ∑ a : Arrow χ,
      if a.val.2 = j then max (S.d a.val.1) (S.d a.val.2) * n a.val.1 else 0 := by
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    obtain ⟨e1, e2, -, -, e5⟩ := ha a
    rw [e5, e1, e2]
  have h4 := congrArg (fun z : ℕ => (z : ℤ)) h3
  push_cast at h4 ⊢
  exact h4

/-- D1 from the cardinalities, colour false (the reversed orientation; sinks = sources of the arrows). -/
theorem onRay_col_card_false (S : Spec B (Arrow χ)) (ha : P6PROJECTIVE.Arrows χ S)
    (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j))
    {x : B →₀ ℝ} {u : ℝ} {n n' : B → ℕ} (hn : P6RAY.OnRay t x u n)
    (c c' : B → ℕ) (r : Arrow χ → ℕ)
    (hc : ∀ i, c i = (2 ^ S.d i) ^ n i) (hc' : ∀ i, c' i = (2 ^ S.d i) ^ n' i)
    (hr : ∀ a, 2 ^ Module.finrank k (K (S.m a)) = (2 ^ S.d (S.tgt a)) ^ r a)
    (hsrc : ∀ j, χ.colour j = true → n' j = n j)
    (hsink : ∀ j, χ.colour j = false →
      c' j * c j = ∏ e ∈ Finset.univ.filter (fun e => S.src e = j), c (S.tgt e) ^ r e) :
    P6RAY.OnRay t (col χ false x) u n' := by
  refine onRay_col_false χ ht hs he hn hsrc (fun j hj => ?_)
  have h1 := exponent_of_card S.tgt S.src (fun a => Module.finrank k (K (S.m a))) r S.d c c' n n' hc hc' hr j
    (hsink j hj)
  have h3 : S.d j * n' j + S.d j * n j = ∑ a : Arrow χ,
      if a.val.1 = j then max (S.d a.val.1) (S.d a.val.2) * n a.val.2 else 0 := by
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    obtain ⟨e1, e2, -, -, e5⟩ := ha a
    rw [e5, e1, e2]
  have h4 := congrArg (fun z : ℕ => (z : ℤ)) h3
  push_cast at h4 ⊢
  exact h4

end spec

end FAMROOTS

namespace FAMIN

section nodepow

variable {B : Type} [Fintype B] [DecidableEq B] {FD : B → Type} [∀ i, Field (FD i)] {A : Type} [CommRing A]
  {lam rho : (∀ i, FD i) →+* A} {X : Type} [AddCommGroup X]

/-- The vertex part of a finite action at `i` is a vector space over the vertex field at `i`: its size is a power of
the size of that field. -/
theorem card_node_pow [∀ i, Finite (FD i)] [Finite X] (α : Act lam rho X) (i : B) :
    ∃ n : ℕ, Nat.card (α.node (Pi.single i 1)) = Nat.card (FD i) ^ n := by
  have hmem : ∀ (c : FD i) (x : X), α.d (Pi.single i c) x ∈ α.node (Pi.single i 1) := by
    intro c x
    show α.d (Pi.single i 1) (α.d (Pi.single i c) x) = α.d (Pi.single i c) x
    rw [← α.d_mul, ← Pi.single_mul, one_mul]
  letI : Module (FD i) (α.node (Pi.single i 1)) :=
    { smul := fun c x => ⟨α.d (Pi.single i c) x.1, hmem c x.1⟩
      one_smul := fun x => Subtype.ext (show α.d (Pi.single i 1) x.1 = x.1 from x.2)
      mul_smul := fun c c' x => Subtype.ext (by
        show α.d (Pi.single i (c * c')) x.1 = α.d (Pi.single i c) (α.d (Pi.single i c') x.1)
        rw [Pi.single_mul, α.d_mul])
      smul_zero := fun c => Subtype.ext (show α.d (Pi.single i c) 0 = 0 from α.d_zero _)
      smul_add := fun c x y => Subtype.ext
        (show α.d (Pi.single i c) (x.1 + y.1) = α.d (Pi.single i c) x.1 + α.d (Pi.single i c) y.1 from α.d_add _ _ _)
      add_smul := fun c c' x => Subtype.ext (by
        show α.d (Pi.single i (c + c')) x.1 = α.d (Pi.single i c) x.1 + α.d (Pi.single i c') x.1
        rw [Pi.single_add, α.d_addl])
      zero_smul := fun x => Subtype.ext (by
        show α.d (Pi.single i 0) x.1 = 0
        rw [Pi.single_zero, α.d_zerol]) }
  haveI : Fintype (FD i) := Fintype.ofFinite _
  haveI : Fintype (α.node (Pi.single i 1)) := Fintype.ofFinite _
  refine ⟨Module.finrank (FD i) (α.node (Pi.single i 1)), ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

theorem one_lt_card_field [∀ i, Finite (FD i)] (i : B) : 1 < Nat.card (FD i) := by
  haveI : Fintype (FD i) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

/-- The exponents of a size vector over the vertex fields. -/
noncomputable def lg (FD : B → Type) [∀ i, Field (FD i)] (c : B → ℕ) : B → ℕ :=
  fun i => Nat.log (Nat.card (FD i)) (c i)

/-- The size of the vertex part at `i` of a finite action is the size of the vertex field to its exponent. -/
theorem cnt_pow [∀ i, Finite (FD i)] [Finite X] (α : Act lam rho X) (i : B) :
    cnt α i = Nat.card (FD i) ^ lg FD (cnt α) i := by
  obtain ⟨n, hn⟩ := card_node_pow α i
  show Nat.card (α.node (Pi.single i 1)) =
    Nat.card (FD i) ^ Nat.log (Nat.card (FD i)) (Nat.card (α.node (Pi.single i 1)))
  rw [hn, Nat.log_pow (one_lt_card_field i)]

/-- The exponent vector of the simple action at `j` is the indicator of `j`. -/
theorem lg_simple [∀ i, Finite (FD i)] (lam rho : (∀ i, FD i) →+* A) (j : B) :
    lg FD (cnt (simpleAct lam rho j)) = Pi.single j 1 := by
  funext i
  show Nat.log (Nat.card (FD i)) (Nat.card ((simpleAct lam rho j).node (Pi.single i 1))) = (Pi.single j 1 : B → ℕ) i
  by_cases h : i = j
  · subst h
    have htop : (simpleAct lam rho i).node (Pi.single i 1) = ⊤ := by
      ext x
      simp only [AddSubgroup.mem_top, iff_true]
      show (Pi.single i (1 : FD i) : ∀ i, FD i) i * x = x
      rw [Pi.single_eq_same, one_mul]
    rw [htop, AddSubgroup.card_top, Pi.single_eq_same]
    have h1 := Nat.log_pow (one_lt_card_field (FD := FD) i) 1
    rwa [pow_one] at h1
  · have hbot : (simpleAct lam rho j).node (Pi.single i 1) = ⊥ := by
      ext x
      simp only [AddSubgroup.mem_bot]
      show (Pi.single i (1 : FD i) : ∀ i, FD i) j * x = x ↔ x = 0
      rw [Pi.single_eq_of_ne (Ne.symm h), zero_mul]
      exact ⟨fun hx => hx.symm, fun hx => hx.symm⟩
    rw [hbot, AddSubgroup.card_bot, Nat.log_one_right, Pi.single_eq_of_ne h]

/-- An indecomposable finite action has a vertex part with a nonzero exponent. -/
theorem lg_ne_zero [∀ i, Finite (FD i)] [Finite X] (α : Act lam rho X) (hi : Indec α) :
    ∃ i, lg FD (cnt α) i ≠ 0 := by
  by_contra hall
  have hall' : ∀ i, lg FD (cnt α) i = 0 := fun i => by
    by_contra h
    exact hall ⟨i, h⟩
  obtain ⟨x, hx⟩ := hi.1
  apply hx
  have hz : ∀ i, α.d (Pi.single i 1) x = 0 := by
    intro i
    have hc : Nat.card (α.node (Pi.single i 1)) = 1 := by
      have h := cnt_pow α i
      rw [hall' i, pow_zero] at h
      exact h
    have hsub : Subsingleton (α.node (Pi.single i 1)) := (Nat.card_eq_one_iff_unique.mp hc).1
    have hm : α.d (Pi.single i 1) x ∈ α.node (Pi.single i 1) := by
      show α.d (Pi.single i 1) (α.d (Pi.single i 1) x) = α.d (Pi.single i 1) x
      rw [← α.d_mul, ← Pi.single_mul, one_mul]
    exact congrArg Subtype.val (Subsingleton.elim (⟨_, hm⟩ : α.node (Pi.single i 1)) 0)
  have hsum : (∑ i, Pi.single i (1 : FD i) : ∀ i, FD i) = 1 := Finset.univ_sum_single (1 : ∀ i, FD i)
  have h2 : α.d (∑ i, Pi.single i (1 : FD i)) x = ∑ i, α.d (Pi.single i 1) x :=
    map_sum (α.dHomL x) (fun i => (Pi.single i (1 : FD i) : ∀ i, FD i)) Finset.univ
  calc x = α.d 1 x := (α.d_one x).symm
    _ = α.d (∑ i, Pi.single i (1 : FD i)) x := by rw [hsum]
    _ = ∑ i, α.d (Pi.single i 1) x := h2
    _ = 0 := Finset.sum_eq_zero (fun i _ => hz i)

end nodepow

end FAMIN

namespace FAMASM

open P6Species FAMIN

section fields

theorem card_K (n : ℕ) (h : n ≠ 0) : Nat.card (K n) = 2 ^ n := by
  have h1 := GaloisField.card 2 n h
  simpa [Nat.card_eq_fintype_card] using h1

theorem card_K_fin (n : ℕ) : Nat.card (K n) = 2 ^ Module.finrank k (K n) := by
  haveI : Fintype (K n) := Fintype.ofFinite _
  have h := Module.card_eq_pow_finrank (K := k) (V := K n)
  rw [Nat.card_eq_fintype_card, h, ZMod.card]

end fields

theorem stops_adapter {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) :
    ∀ (n : ℕ) (b : Bool) (z : B →₀ ℝ), (∀ i, 0 ≤ z i) → FAMROOTS.Stops χ b z (n + 1) →
      FAMIN.Stops (P6P34.Alternating.col χ) (fun z : B →₀ ℝ => ∀ i, 0 ≤ z i) n b z
  | 0, b, z, hz, h => by
    rcases (FAMROOTS.stops_succ χ).mp h with ⟨i, hi⟩ | h'
    · exact absurd (hz i) (not_le.mpr hi)
    · obtain ⟨i, hi⟩ := (FAMROOTS.stops_zero χ).mp h'
      show ¬ ∀ i, 0 ≤ P6P34.Alternating.col χ b z i
      exact fun hall => absurd (hall i) (not_le.mpr hi)
  | n + 1, b, z, hz, h => by
    rcases (FAMROOTS.stops_succ χ).mp h with ⟨i, hi⟩ | h'
    · exact absurd (hz i) (not_le.mpr hi)
    · by_cases hG : ∀ i, 0 ≤ P6P34.Alternating.col χ b z i
      · exact Or.inr (stops_adapter χ n (!b) (P6P34.Alternating.col χ b z) hG h')
      · exact Or.inl hG

end FAMASM

namespace FAMASM

open P6Species FAMIN F16 P6P34.Alternating Classical

section spec

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
  (S : Spec B (Arrow χ))

noncomputable def rs (a : Arrow χ) : ℕ := Nat.log (Nat.card (K (S.d (S.src a)))) (Nat.card (K (S.m a)))

noncomputable def rt (a : Arrow χ) : ℕ := Nat.log (Nat.card (K (S.d (S.tgt a)))) (Nat.card (K (S.m a)))

theorem card_rs (a : Arrow χ) : Nat.card (K (S.m a)) = Nat.card (K (S.d (S.src a))) ^ rs χ S a := by
  letI : Algebra (K (S.d (S.src a))) (K (S.m a)) := (S.atSrc a).toRingHom.toAlgebra
  haveI : Fintype (K (S.d (S.src a))) := Fintype.ofFinite _
  haveI : Fintype (K (S.m a)) := Fintype.ofFinite _
  have h : Nat.card (K (S.m a)) =
      Nat.card (K (S.d (S.src a))) ^ Module.finrank (K (S.d (S.src a))) (K (S.m a)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
  have h1 : 1 < Nat.card (K (S.d (S.src a))) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  show Nat.card (K (S.m a)) =
    Nat.card (K (S.d (S.src a))) ^ Nat.log (Nat.card (K (S.d (S.src a)))) (Nat.card (K (S.m a)))
  rw [h, Nat.log_pow h1]

theorem card_rt (a : Arrow χ) : Nat.card (K (S.m a)) = Nat.card (K (S.d (S.tgt a))) ^ rt χ S a := by
  letI : Algebra (K (S.d (S.tgt a))) (K (S.m a)) := (S.atTgt a).toRingHom.toAlgebra
  haveI : Fintype (K (S.d (S.tgt a))) := Fintype.ofFinite _
  haveI : Fintype (K (S.m a)) := Fintype.ofFinite _
  have h : Nat.card (K (S.m a)) =
      Nat.card (K (S.d (S.tgt a))) ^ Module.finrank (K (S.d (S.tgt a))) (K (S.m a)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
  have h1 : 1 < Nat.card (K (S.d (S.tgt a))) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  show Nat.card (K (S.m a)) =
    Nat.card (K (S.d (S.tgt a))) ^ Nat.log (Nat.card (K (S.d (S.tgt a)))) (Nat.card (K (S.m a)))
  rw [h, Nat.log_pow h1]

variable {t : B → ℝ}

theorem d_ne (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ)) (i : B) : S.d i ≠ 0 := by
  intro h0
  have h1 := hs i
  rw [h0, Nat.cast_zero] at h1
  exact (pow_pos (ht i) 2).ne' h1

theorem pow_rs (hd : ∀ i, S.d i ≠ 0) (a : Arrow χ) :
    2 ^ Module.finrank k (K (S.m a)) = (2 ^ S.d (S.src a)) ^ rs χ S a := by
  rw [← card_K_fin (S.m a), ← card_K (S.d (S.src a)) (hd _)]
  exact card_rs χ S a

theorem pow_rt (hd : ∀ i, S.d i ≠ 0) (a : Arrow χ) :
    2 ^ Module.finrank k (K (S.m a)) = (2 ^ S.d (S.tgt a)) ^ rt χ S a := by
  rw [← card_K_fin (S.m a), ← card_K (S.d (S.tgt a)) (hd _)]
  exact card_rt χ S a

/-- The scaled vector of a size vector: the coordinate at `i` is `t i` times the exponent of the size over the vertex
field at `i`. -/
noncomputable def vec (t : B → ℝ) (c : B → ℕ) : B →₀ ℝ := FAMROOTS.zvec t (lg (fun i => K (S.d i)) c)

/-- D1 joined to actions, given orientation: the scaled vector of the sink reflection of a finite action of the onto
class is the colour reflection (colour true) of its scaled vector. -/
theorem refl_true (ha : P6PROJECTIVE.Arrows χ S) (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j))
    (β : Bip S.leftMap.toRingHom S.rightMap.toRingHom) (δ : Dual S.rightMap.toRingHom)
    (hsink : ∀ i, χ.colour i = true → β.w i = 0) (hsource : ∀ i, χ.colour i = false → β.w i = 1)
    (X : Type) [AddCommGroup X] [Finite X] (α : Act S.leftMap.toRingHom S.rightMap.toRingHom X)
    (h : Onto β δ α) :
    vec χ S t (cnt (plusAct β δ α)) = col χ true (vec χ S t (cnt α)) := by
  haveI : Finite (Plus β δ α) := finite_plus β δ α
  have hd := d_ne χ S ht hs
  have hq : ∀ i, Nat.card (K (S.d i)) = 2 ^ S.d i := fun i => card_K _ (hd i)
  have hc : ∀ i, cnt α i = (2 ^ S.d i) ^ lg (fun i => K (S.d i)) (cnt α) i := fun i => by
    rw [← hq i]
    exact cnt_pow α i
  have hc' : ∀ i, cnt (plusAct β δ α) i = (2 ^ S.d i) ^ lg (fun i => K (S.d i)) (cnt (plusAct β δ α)) i :=
    fun i => by
      rw [← hq i]
      exact cnt_pow (plusAct β δ α) i
  have hsrc : ∀ j, χ.colour j = false →
      lg (fun i => K (S.d i)) (cnt (plusAct β δ α)) j = lg (fun i => K (S.d i)) (cnt α) j := by
    intro j hj
    have hw : (Pi.single j 1 : S.D) * β.w = Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij
        rw [Pi.mul_apply, Pi.single_eq_same, hsource i hj, mul_one]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hij, zero_mul]
    show Nat.log (Nat.card (K (S.d j))) (Nat.card ((plusAct β δ α).node (Pi.single j 1))) =
      Nat.log (Nat.card (K (S.d j))) (Nat.card (α.node (Pi.single j 1)))
    rw [card_plus_source β δ α (Pi.single j 1) hw]
  have hsk : ∀ j, χ.colour j = true →
      cnt (plusAct β δ α) j * cnt α j =
        ∏ e ∈ Finset.univ.filter (fun e => S.tgt e = j), cnt α (S.src e) ^ rs χ S e := by
    intro j hj
    exact card_plus_sink_pi (fun i => K (S.d i)) (fun e => K (S.m e)) S.src S.tgt
      (fun e => (S.atSrc e).toRingHom) (fun e => (S.atTgt e).toRingHom) S.leftMap.toRingHom S.rightMap.toRingHom
      (fun _ _ => rfl) (fun _ _ => rfl) (rs χ S) (card_rs χ S) β δ α h j (hsink j hj)
  have h1 := FAMROOTS.onRay_col_card_true χ S ha ht hs he
    (FAMROOTS.onRay_zvec (t := t) (lg (fun i => K (S.d i)) (cnt α)))
    (cnt α) (cnt (plusAct β δ α)) (rs χ S) hc hc' (pow_rs χ S hd) hsrc hsk
  exact FAMROOTS.onRay_unique one_ne_zero (FAMROOTS.onRay_zvec _) h1

/-- D1 joined to actions, reversed orientation: the same for the reversed species and the colour false. -/
theorem refl_false (ha : P6PROJECTIVE.Arrows χ S) (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j))
    (β : Bip S.rightMap.toRingHom S.leftMap.toRingHom) (δ : Dual S.leftMap.toRingHom)
    (hsink : ∀ i, χ.colour i = false → β.w i = 0) (hsource : ∀ i, χ.colour i = true → β.w i = 1)
    (X : Type) [AddCommGroup X] [Finite X] (α : Act S.rightMap.toRingHom S.leftMap.toRingHom X)
    (h : Onto β δ α) :
    vec χ S t (cnt (plusAct β δ α)) = col χ false (vec χ S t (cnt α)) := by
  haveI : Finite (Plus β δ α) := finite_plus β δ α
  have hd := d_ne χ S ht hs
  have hq : ∀ i, Nat.card (K (S.d i)) = 2 ^ S.d i := fun i => card_K _ (hd i)
  have hc : ∀ i, cnt α i = (2 ^ S.d i) ^ lg (fun i => K (S.d i)) (cnt α) i := fun i => by
    rw [← hq i]
    exact cnt_pow α i
  have hc' : ∀ i, cnt (plusAct β δ α) i = (2 ^ S.d i) ^ lg (fun i => K (S.d i)) (cnt (plusAct β δ α)) i :=
    fun i => by
      rw [← hq i]
      exact cnt_pow (plusAct β δ α) i
  have hsrc : ∀ j, χ.colour j = true →
      lg (fun i => K (S.d i)) (cnt (plusAct β δ α)) j = lg (fun i => K (S.d i)) (cnt α) j := by
    intro j hj
    have hw : (Pi.single j 1 : S.D) * β.w = Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij
        rw [Pi.mul_apply, Pi.single_eq_same, hsource i hj, mul_one]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hij, zero_mul]
    show Nat.log (Nat.card (K (S.d j))) (Nat.card ((plusAct β δ α).node (Pi.single j 1))) =
      Nat.log (Nat.card (K (S.d j))) (Nat.card (α.node (Pi.single j 1)))
    rw [card_plus_source β δ α (Pi.single j 1) hw]
  have hsk : ∀ j, χ.colour j = false →
      cnt (plusAct β δ α) j * cnt α j =
        ∏ e ∈ Finset.univ.filter (fun e => S.src e = j), cnt α (S.tgt e) ^ rt χ S e := by
    intro j hj
    exact card_plus_sink_pi (fun i => K (S.d i)) (fun e => K (S.m e)) S.tgt S.src
      (fun e => (S.atTgt e).toRingHom) (fun e => (S.atSrc e).toRingHom) S.rightMap.toRingHom S.leftMap.toRingHom
      (fun _ _ => rfl) (fun _ _ => rfl) (rt χ S) (card_rt χ S) β δ α h j (hsink j hj)
  have h1 := FAMROOTS.onRay_col_card_false χ S ha ht hs he
    (FAMROOTS.onRay_zvec (t := t) (lg (fun i => K (S.d i)) (cnt α)))
    (cnt α) (cnt (plusAct β δ α)) (rt χ S) hc hc' (pow_rt χ S hd) hsrc hsk
  exact FAMROOTS.onRay_unique one_ne_zero (FAMROOTS.onRay_zvec _) h1

/-- The species of a Spec whose arrows run from the colour false to the colour true. -/
noncomputable abbrev sys0 (ha : P6PROJECTIVE.Arrows χ S) : Sys (fun i => K (S.d i)) S.A :=
  FAMINB.sysOf S χ.colour (fun e => (ha e).2.2.1) (fun e => (ha e).2.2.2.1)

noncomputable def rootsOf (ha : P6PROJECTIVE.Arrows χ S) (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) :
    Roots (sys0 χ S ha) (B →₀ ℝ) where
  vec := vec χ S t
  R := col χ
  G := fun z => ∀ i, 0 ≤ z i
  Φ := F16.positiveRoots cs
  Ψ := F16.roots cs
  σ := F16.simpleRoot
  τ := t
  colr := χ.colour
  τ_pos := ht
  G_vec := fun n => FAMROOTS.zvec_nonneg ht _
  G_smul := by
    intro c v hc hv i
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg hc.le (hv i)
  R_R := fun b v => col_col χ b v
  R_smul := fun b c v => FAMROOTS.col_smul χ b c v
  refl := by
    intro b X _ α hf ho
    haveI := hf
    cases b
    · exact refl_false χ S ha ht hs he _ _
        (fun i hi => by
          show (1 : K (S.d i)) - (if χ.colour i = false then 1 else 0) = 0
          rw [if_pos hi, sub_self])
        (fun i hi => by
          show (1 : K (S.d i)) - (if χ.colour i = false then 1 else 0) = 1
          rw [if_neg (by rw [hi]; decide), sub_zero]) X α ho
    · exact refl_true χ S ha ht hs he _ _
        (fun i hi => by
          show (if χ.colour i = false then (1 : K (S.d i)) else 0) = 0
          rw [if_neg (by rw [hi]; decide)])
        (fun i hi => by
          show (if χ.colour i = false then (1 : K (S.d i)) else 0) = 1
          rw [if_pos hi]) X α ho
  stop := by
    intro b v hG hne
    exact ⟨2 * orderOf (χ.prod true * χ.prod false), stops_adapter χ _ b v hG
      (FAMROOTS.Stops.mono χ (FAMROOTS.stops_of_nonneg χ b hne hG) (Nat.le_succ _))⟩
  vec_ne := by
    intro X _ α hf hi
    haveI := hf
    obtain ⟨i, hi'⟩ := lg_ne_zero α hi
    exact FAMROOTS.zvec_ne_zero ht hi'
  Φ_ne := fun x hx => F16.Glue.root_ne_zero cs hx.1
  Φ_G := fun x hx => hx.2
  step := by
    intro b x hx
    by_cases h : ∃ i, χ.colour i = b ∧ x = F16.simpleRoot i
    · exact Or.inl h
    · exact Or.inr (FAMROOTS.col_pos χ b hx (fun i hi hxi => h ⟨i, hi, hxi⟩))
  R_σ := fun i => FAMROOTS.col_simple χ rfl
  neg_σ := by
    intro i c hc hG
    have h := hG i
    rw [Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul] at h
    have h1 : (F16.simpleRoot i : B →₀ ℝ) i = 1 := by simp [F16.simpleRoot]
    rw [h1] at h
    linarith
  σ_inj := by
    intro i i' c hc h
    by_contra hne
    have h1 := DFunLike.congr_fun h i'
    rw [Finsupp.smul_apply, smul_eq_mul] at h1
    have a1 : (F16.simpleRoot i' : B →₀ ℝ) i' = 1 := by simp [F16.simpleRoot]
    have a2 : (F16.simpleRoot i : B →₀ ℝ) i' = 0 := by simp [F16.simpleRoot, Finsupp.single_apply, hne]
    rw [a1, a2, mul_zero] at h1
    exact one_ne_zero h1
  σ_Ψ := fun i => F16.Glue.simpleRoot_mem_roots cs i
  R_Ψ := fun b x hx => FAMROOTS.col_root χ b hx
  pos := by
    intro x hx c hc hG
    refine FAMROOTS.pos_of_nonneg hx (fun i => ?_)
    have h := hG i
    rw [Finsupp.smul_apply, smul_eq_mul] at h
    by_contra hneg
    exact absurd h (not_le.mpr (mul_neg_of_pos_of_neg hc (not_le.mp hneg)))
  simple := by
    intro lam rho j
    show FAMROOTS.zvec t (lg (fun i => K (S.d i)) (cnt (simpleAct lam rho j))) = t j • F16.simpleRoot j
    rw [lg_simple]
    exact FAMROOTS.zvec_single j
  sink := by
    intro i hi
    show (if χ.colour i = false then (1 : K (S.d i)) else 0) = 0
    rw [if_neg (by rw [hi]; decide)]
  source := by
    intro i hi
    show (if χ.colour i = false then (1 : K (S.d i)) else 0) = 1
    rw [if_pos hi]

end spec

end FAMASM

namespace FAMASM

open P6Species FAMIN F16 P6P34.Alternating Classical

section assembly

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
  (S : Spec B (Arrow χ))

/-- A member of a class of the species of `S` whose scaled vector is the scale at its end vertex times `x`. -/
structure Mem (ha : P6PROJECTIVE.Arrows χ S) (t : B → ℝ) (x : B →₀ ℝ) where
  j : B
  r : ℕ
  X : Type
  [grp : AddCommGroup X]
  α : Act S.leftMap.toRingHom S.rightMap.toRingHom X
  cls : Cls j r (sys0 χ S ha) X α
  hv : vec χ S t (cnt α) = t j • x

attribute [instance] Mem.grp

/-- Every positive root is realized by a member of a class (from `Roots.realize` for the instance `rootsOf`). -/
theorem exists_mem (ha : P6PROJECTIVE.Arrows χ S) {t : B → ℝ} (ht : ∀ i, 0 < t i)
    (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j))
    (x : B →₀ ℝ) (hx : x ∈ F16.positiveRoots cs) : Nonempty (Mem χ S ha t x) := by
  haveI : IsSemisimpleRing (∀ i, K (S.d i)) := FAMINB.semisimpleD S
  obtain ⟨j, r, X, inst, α, hc, hv⟩ := (rootsOf χ S ha ht hs he).realize x hx
  exact ⟨{ j := j, r := r, X := X, grp := inst, α := α, cls := hc, hv := hv }⟩

theorem family (ha : P6PROJECTIVE.Arrows χ S) {t : B → ℝ} (ht : ∀ i, 0 < t i)
    (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) :
    Nonempty (P6FAMILY.Family (cs := cs) S t) := by
  haveI : IsSemisimpleRing (∀ i, K (S.d i)) := FAMINB.semisimpleD S
  have hq1 : ∀ i, 1 < Nat.card (K (S.d i)) := fun i => one_lt_card_field (FD := fun i => K (S.d i)) i
  let m : ∀ x : {x // x ∈ F16.positiveRoots cs}, Mem χ S ha t x.1 :=
    fun x => Classical.choice (exists_mem χ S ha ht hs he x.1 x.2)
  have hcov : ∀ X : ModuleCat.{0} S.H, Module.Finite S.H X → P6HLAY.IndecMod X →
      ∃ x, Nonempty (X ≅ FAMINB.objOf S (m x).α) := by
    intro X hfin hind
    haveI : Finite S.H := Module.finite_of_finite k
    haveI : Finite X := Module.finite_of_finite S.H
    have hi := FAMINB.indec_of_indecMod S X hind
    obtain ⟨x, hx, j, r, hcls, hv⟩ :=
      (rootsOf χ S ha ht hs he).classify X (FAMINB.actOf S X) inferInstance hi
    refine ⟨⟨x, hx⟩, ?_⟩
    have hiso : Iso (FAMINB.actOf S X) (m ⟨x, hx⟩).α :=
      (rootsOf χ S ha ht hs he).iso_of_vec x j (m ⟨x, hx⟩).j r (m ⟨x, hx⟩).r X (FAMINB.actOf S X)
        (m ⟨x, hx⟩).X (m ⟨x, hx⟩).α hcls (m ⟨x, hx⟩).cls hv (m ⟨x, hx⟩).hv
    exact FAMINB.iso_objOf S X (m ⟨x, hx⟩).α hiso
  have hray : ∀ x : {x // x ∈ F16.positiveRoots cs},
      ∃ u : ℝ, 0 < u ∧ P6RAY.OnRay t x.val u (S.dimv (FAMINB.objOf S (m x).α)) := by
    intro x
    haveI : Finite (m x).X := Cls.finite (m x).j (m x).r (sys0 χ S ha) (m x).X (m x).α (m x).cls
    have h2 : lg (fun i => K (S.d i)) (cnt (m x).α) = S.dimv (FAMINB.objOf S (m x).α) := by
      funext v
      show Nat.log (Nat.card (K (S.d v))) (Nat.card ((m x).α.node (Pi.single v 1))) = _
      rw [FAMINB.card_node S (m x).α v, Nat.log_pow (hq1 v)]
    have h1 : FAMROOTS.zvec t (lg (fun i => K (S.d i)) (cnt (m x).α)) = t (m x).j • x.1 := (m x).hv
    rw [h2] at h1
    refine ⟨t (m x).j, ht _, fun i => ?_⟩
    have h3 := DFunLike.congr_fun h1 i
    rw [FAMROOTS.zvec_apply, Finsupp.smul_apply, smul_eq_mul] at h3
    exact h3
  exact ⟨{
    obj := fun x => FAMINB.objOf S (m x).α
    finite := fun x => (FAMINB.cls_fields S χ.colour _ _ (m x).j (m x).r (m x).α (m x).cls).1
    indec := fun x => (FAMINB.cls_fields S χ.colour _ _ (m x).j (m x).r (m x).α (m x).cls).2.1
    rigid := fun x => (FAMINB.cls_fields S χ.colour _ _ (m x).j (m x).r (m x).α (m x).cls).2.2
    covers := hcov
    ray := hray }⟩

end assembly

end FAMASM
