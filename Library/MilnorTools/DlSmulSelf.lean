/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.GcdEqOneOfDvdTwo

@[expose] public section

/-!
# Degrees exist, and orders of eigenvalues are at most the Coxeter number

HAND PROOF. (1) `Nm` is the stabilizer of a subspace in the finite group, with its action on the subspace; an inverse is a power, so the stabilizer is closed
under inverses. (2) `deg_exists`: Chevalley's theorem gives basic invariants, and so the degrees, in the orthogonal model of the reflection group. Two matrices
that are inverse to one another carry them to the coordinates by simple roots. (3) `eig_dvd` (one half of a theorem of Springer): let `g v = a v` with `v ≠ 0`,
and suppose that the order of `a` divides no degree. For a basic invariant `p` of degree `d`, `p(v) = p(g v) = a^d p(v)`, so `p(v) = 0`. The invariants separate
the orbits, so `v` is in the orbit of `0`, a contradiction. (4) `eig_le`: all degrees are at most `h`, so the order of `a` is at most `h`.

FIDELITY. Support file. It states no printed result of the paper.
-/

section partPB

set_option linter.unusedSectionVars false

set_option linter.unusedDecidableInType false

namespace L101PL

open Finset Classical Module

open scoped LinearAlgebra.Projectivization

section plane

variable {V N : Type*} [AddCommGroup V] [Module ℂ V] [Group N] [Fintype N] [DistribMulAction N V] [SMulCommClass N ℂ V]

/-- the image of the group in the permutations of the projective line -/
noncomputable abbrev Ga (V N : Type*) [AddCommGroup V] [Module ℂ V] [Group N] [DistribMulAction N V] [SMulCommClass N ℂ V] : Subgroup (Equiv.Perm (ℙ ℂ V)) := (MulAction.toPermHom N (ℙ ℂ V)).range

noncomputable instance : Fintype (Ga V N) := Fintype.ofFinite _

end plane

end L101PL

end partPB

section partPD

set_option linter.unusedSectionVars false

set_option linter.unusedDecidableInType false

namespace L101PL

open Finset Classical Module

open scoped LinearAlgebra.Projectivization

open L101MS (ln ln_eval ln_ext ln_one ln_zero dl dl_apply hom_eval IsI)

open MvPolynomial (eval pderiv)

section form

variable {B G : Type*} [Fintype B] [Group G] [Finite G] (ρ : G →* Matrix B B ℂ) (D : ℕ)

variable {ρ D}

variable (ρ) in
/-- `g` maps `E` to itself -/
def Keeps (E : Submodule ℂ (B → ℂ)) (g : G) : Prop := ∀ x ∈ E, (ρ g).mulVec x ∈ E

/-- the normaliser of `E` -/
def Nm (ρ : G →* Matrix B B ℂ) (E : Submodule ℂ (B → ℂ)) : Subgroup G where
  carrier := {g | Keeps ρ E g}
  mul_mem' {a b} ha hb x hx := by rw [map_mul, ← Matrix.mulVec_mulVec]; exact ha _ (hb _ hx)
  one_mem' x hx := by rw [map_one, Matrix.one_mulVec]; exact hx
  inv_mem' {g} hg := by
    have h : ∀ k : ℕ, Keeps ρ E (g ^ k) := fun k => by
      induction k with
      | zero => intro x hx; rw [pow_zero, map_one, Matrix.one_mulVec]; exact hx
      | succ k ih => intro x hx; rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec]; exact ih _ (hg _ hx)
    have h1 : g⁻¹ = g ^ (orderOf g - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
    change Keeps ρ E g⁻¹
    rw [h1]; exact h _

instance (E : Submodule ℂ (B → ℂ)) : DistribMulAction (Nm ρ E) E where
  smul n v := ⟨(ρ n.1).mulVec v, n.2 _ v.2⟩
  one_smul v := Subtype.ext (by change (ρ 1).mulVec _ = _; rw [map_one, Matrix.one_mulVec])
  mul_smul m n v := Subtype.ext (by change (ρ (m.1 * n.1)).mulVec _ = (ρ m.1).mulVec ((ρ n.1).mulVec _); rw [map_mul, Matrix.mulVec_mulVec])
  smul_zero n := Subtype.ext (Matrix.mulVec_zero _)
  smul_add n v w := Subtype.ext (Matrix.mulVec_add _ _ _)

theorem Nm_smul {E : Submodule ℂ (B → ℂ)} (n : Nm ρ E) (v : E) : ((n • v : E) : B → ℂ) = (ρ n.1).mulVec v := rfl

instance (E : Submodule ℂ (B → ℂ)) : SMulCommClass (Nm ρ E) ℂ E :=
  ⟨fun n c v => Subtype.ext (by rw [Nm_smul, Submodule.coe_smul, Submodule.coe_smul, Nm_smul, Matrix.mulVec_smul])⟩

noncomputable instance (E : Submodule ℂ (B → ℂ)) : Fintype (Nm ρ E) := Fintype.ofFinite _

end form

end L101PL

end partPD

section partPE

set_option linter.unusedSectionVars false

set_option linter.unusedDecidableInType false

namespace L101PL

open Finset Classical Module F16

open L101MS (ln ln_eval ln_ext ln_one ln_zero dl dl_apply hom_eval IsI lsub lsub_eval lsub_hom rhoC Chev)

open MvPolynomial (eval pderiv)

section deg

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem deg_exists (hirr : IsIrreducible M) : ∃ d, SIGROWS.DegreesOf cs d := by
  obtain ⟨R⟩ := C86.exists_real cs
  obtain ⟨p, d, hp⟩ := NCL.chevalleyThm _ R.G (R.irr hirr)
  let QR : Matrix B (Fin (Fintype.card B)) ℝ := Matrix.of fun b k => R.φ.symm (WithLp.toLp 2 (Pi.single k 1)) b
  let QR' : Matrix (Fin (Fintype.card B)) B ℝ := Matrix.of fun k b => (R.φ (simpleRoot b)).ofLp k
  have e1 : ∀ x : NCL.EV (Fintype.card B), QR.mulVec x.ofLp = (R.φ.symm x : B →₀ ℝ) := fun x => by
    have hx : x = ∑ k, x.ofLp k • (WithLp.toLp 2 (Pi.single k 1) : NCL.EV (Fintype.card B)) := by
      ext i; simp [Pi.single_apply]
    funext b
    have h := congrArg (fun u => (Finsupp.lapply (R := ℝ) b) (R.φ.symm u)) hx
    simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul] at h
    rw [h, Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun i _ => by rw [mul_comm]; rfl
  have e2 : ∀ v : B →₀ ℝ, QR'.mulVec (v : B → ℝ) = (R.φ v).ofLp := fun v => by
    have hv : v = ∑ i, v i • simpleRoot i := by ext k; simp [simpleRoot]
    funext k
    have h := congrArg (fun u => (R.φ u).ofLp k) hv
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [h, Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun i _ => by rw [mul_comm]; rfl
  have e3 : QR * QR' = 1 := Matrix.ext_of_mulVec_single fun i => by
    have : (Pi.single i 1 : B → ℝ) = (simpleRoot i : B →₀ ℝ) := by funext k; simp [simpleRoot, Finsupp.single_apply, Pi.single_apply, eq_comm]
    rw [← Matrix.mulVec_mulVec, this, e2, e1, LinearEquiv.symm_apply_apply, Matrix.one_mulVec]
  have e4 : QR' * QR = 1 := NCL.mext fun x => by
    rw [← Matrix.mulVec_mulVec, e1, e2, LinearEquiv.apply_symm_apply, Matrix.one_mulVec]
  have e5 : ∀ w, QR * NCL.mat (R.f w) = C86.mR cs w * QR := fun w => by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    obtain ⟨v, hv⟩ := R.φ.surjective (WithLp.toLp 2 (Pi.single i 1))
    have hx : (Pi.single i 1 : Fin (Fintype.card B) → ℝ) = (R.φ v).ofLp := by rw [hv]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, NCL.mat_ofLp, e1, e1, R.apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, L101MS.mR_vec]
  let c : ℝ →+* ℂ := algebraMap ℝ ℂ
  have f3 : QR.map c * QR'.map c = 1 := by rw [← Matrix.map_mul, e3]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have f4 : QR'.map c * QR.map c = 1 := by rw [← Matrix.map_mul, e4]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have f5 : ∀ w, QR.map c * NCL.cmat (R.f w) = C86.mC cs w * QR.map c := fun w => by
    rw [NCL.cmat, C86.mC, ← Matrix.map_mul, ← Matrix.map_mul, e5]
  have f6 : ∀ w, QR'.map c * C86.mC cs w = NCL.cmat (R.f w) * QR'.map c := fun w => by
    calc QR'.map c * C86.mC cs w = QR'.map c * (C86.mC cs w * QR.map c) * QR'.map c := by rw [Matrix.mul_assoc, Matrix.mul_assoc, f3, Matrix.mul_one]
      _ = QR'.map c * (QR.map c * NCL.cmat (R.f w)) * QR'.map c := by rw [f5]
      _ = _ := by rw [← Matrix.mul_assoc (QR'.map c), f4, Matrix.one_mul]
  have hback : ∀ f, lsub (QR.map c) (lsub (QR'.map c) f) = f := fun f => MvPolynomial.funext fun x => by
    rw [lsub_eval, lsub_eval, Matrix.mulVec_mulVec, f4, Matrix.one_mulVec]
  refine ⟨d, fun j => lsub (QR'.map c) (p j), fun j => ⟨hp.pos j, lsub_hom _ (hp.hom j), fun w x => ?_⟩, ?_, fun f hf => ?_⟩
  · rw [lsub_eval, lsub_eval, Matrix.mulVec_mulVec, f6, ← Matrix.mulVec_mulVec]
    exact hp.inv _ ⟨w, rfl⟩ _ j
  · exact hp.alg.map' (f := lsub (QR'.map c)) fun f f' h => by rw [← hback f, ← hback f', h]
  · obtain ⟨q, hq⟩ := hp.gen (lsub (QR.map c) f) (by
      rintro g ⟨w, rfl⟩ x
      rw [lsub_eval, lsub_eval, Matrix.mulVec_mulVec, f5, ← Matrix.mulVec_mulVec]
      exact hf w _)
    rw [Algebra.adjoin_range_eq_range_aeval]
    refine ⟨q, MvPolynomial.funext fun x => ?_⟩
    have h1 : eval ((QR'.map c).mulVec x) (lsub (QR.map c) f) = eval x f := by rw [lsub_eval, Matrix.mulVec_mulVec, f3, Matrix.one_mulVec]
    rw [← h1, hq]
    change eval x (MvPolynomial.aeval _ q) = _
    rw [L101MS.eval_aeval, L101MS.eval_aeval]
    simp only [lsub_eval]

/-- the order of an eigenvalue of an element divides a degree (Springer 1974, Theorem 3.4, one half), for a finite matrix group with free invariants -/
theorem eig_dvd {G J : Type*} [Fintype J] [Group G] [Fintype G] {ρ : G →* Matrix B B ℂ} {d : J → ℕ} {p : J → MvPolynomial B ℂ} (hC : Chev ρ d p) (hpos : ∀ j, 0 < d j)
    {g : G} {v : B → ℂ} {a : ℂ} (hv : v ≠ 0) (h : (ρ g).mulVec v = a • v) : ∃ j, orderOf a ∣ d j := by
  by_contra hno
  push Not at hno
  have h1 : ∀ j, eval v (p j) = 0 := fun j => by
    have h2 := hC.inv j g v
    rw [h, hom_eval (hC.hom j)] at h2
    by_contra h3
    exact hno j (orderOf_dvd_of_pow_eq_one (mul_right_cancel₀ h3 (by rw [h2, one_mul])))
  have h0 : ∀ j, eval (0 : B → ℂ) (p j) = 0 := fun j => by
    have := hom_eval (hC.hom j) 0 (0 : B → ℂ)
    rwa [zero_smul, zero_pow (hpos j).ne', zero_mul] at this
  obtain ⟨k, hk⟩ := L101MS.orbit_sep ρ 0 v fun f hf => by
    obtain ⟨F, rfl⟩ := hC.exists_aeval hf
    rw [L101MS.eval_aeval, L101MS.eval_aeval]
    exact congrArg (fun u => eval u F) (funext fun j => by rw [h1, h0])
  rw [Matrix.mulVec_zero] at hk
  exact hv hk.symm

/-- the order of an eigenvalue of an element of `W` is at least 1 and at most the Coxeter number -/
theorem eig_le (hirr : IsIrreducible M) (χ : Bicolouring cs) {w : W} {v : B → ℂ} {a : ℂ} (hv : v ≠ 0) (h : (rhoC cs w).mulVec v = a • v) : 0 < orderOf a ∧ orderOf a ≤ χ.order := by
  have := Fintype.ofFinite W
  obtain ⟨d, hd⟩ := deg_exists (cs := cs) hirr
  obtain ⟨p, hC, hpos⟩ := L101MS.DegreesOf.chev cs hd
  obtain ⟨j, hj⟩ := eig_dvd hC hpos hv h
  obtain ⟨l, hl, hl2⟩ := L101MS.max_deg hirr χ hd
  refine ⟨Nat.pos_of_dvd_of_pos hj (hpos j), (Nat.le_of_dvd (hpos j) hj).trans ?_⟩
  by_cases hjl : j = l
  · rw [hjl, hl]
  · exact (hl2 j hjl).le

end deg

end L101PL

end partPE
