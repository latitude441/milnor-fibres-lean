/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step19.Glue
public import Library.ParkingComplex.Step19.Defs
public import Library.ParkingComplex.Step19.Supp
public import Library.ParkingComplex.Step19.TProd
public import Library.ParkingComplex.Step19.FZ

@[expose] public section

/-!
# Almost positive roots: supports, and the compatibility degree

HAND PROOF. `supp_c`: a root whose support has no edge of the Coxeter graph is a simple root or its
negative. `fz_b`: `ε(u, t_e v) = -ε(t_(-e) u, v)` for the form `ε(u, v) = ∑_i ± u_i v_i` and the
products `t_+, t_-` of the simple reflections of one colour. `fz_d`: `D(-α_i, β) = max(β_i, 0)`.
`fz_e`: the degree `D` is symmetric, and it is invariant under the maps `τ_+` and `τ_-`. The proofs
are in the files on supports, on the products `t_e` and on the degree in this folder; this file puts
their hypotheses together.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F19

section SUPPD

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem supp_c [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k := by
  exact F19.Supp.supp_c cs

end SUPPD

section FZREX

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem fz_b [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (u v : B →₀ ℝ) :
    epsForm c u (CoxeterSystem.geometricRepresentation cs (tElt cs c e) v) =
      -epsForm c (CoxeterSystem.geometricRepresentation cs (tElt cs c (!e)) u) v := by
  exact F19.TProd.fz_b cs c hc e u v

theorem fz_d [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (i : B) :
    ∀ β ∈ aprRoots cs, fzD cs c (-simpleRoot i) β = max (β i) 0 := by
  exact F19.FZ.fz_d cs c hc i ⟨F19.TProd.tElt_apply cs c hc, F19.TProd.tElt_mul_self cs c hc⟩
    (fun e => F19.TProd.fz_a cs c hc e (F19.Supp.supp_c cs)) (F19.TProd.fz_b cs c hc)

theorem fz_e [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    ∀ α ∈ aprRoots cs, ∀ β ∈ aprRoots cs,
      fzD cs c α β = fzD cs c β α ∧ ∀ e, fzD cs c (tau cs c e α) (tau cs c e β) = fzD cs c α β := by
  exact F19.FZ.fz_e cs c hc ⟨F19.TProd.tElt_apply cs c hc, F19.TProd.tElt_mul_self cs c hc⟩
    (fun e => F19.TProd.fz_a cs c hc e (F19.Supp.supp_c cs)) (F19.TProd.fz_b cs c hc)

end FZREX

end F19
