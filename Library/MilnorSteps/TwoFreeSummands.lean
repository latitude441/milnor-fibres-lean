/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.FpCountZero

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Lemma 7.8.

HAND PROOF

Lemma 7.8. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

Let $v=(x,a,b,c)$ and $d=\lambda(x)$. Then $a\Lambda+b\Lambda+c\Lambda+d\Lambda=\Lambda$. The maps $\Lambda\to\Lambda$ are the right multiplications, and $y\mapsto\lambda(y)w$ is a map $N\to\Lambda$. So shears add elements of $b\Lambda+c\Lambda+d\Lambda$ to $a$, and similarly for $b$ and $c$.

The ring $\Q\Gamma$ is artinian. So there are $u_1,u_2,u_3\in\Q\Gamma$ such that $a+bu_1+cu_2+du_3$ is a unit of $\Q\Gamma$. For $t\in\Z$ the determinant of the multiplication by $a+t(bu_1+cu_2+du_3)$ on $\Q\Gamma$ is a polynomial in $t$ that is not $0$ at $t=1$. So it is not $0$ for some multiple $t$ of the denominators of the $u_i$, and shears change $a$ to an element $a'\in\Lambda$ that is a unit of $\Q\Gamma$. The elements $a',b,c,d$ still generate the right ideal $\Lambda$. There is an integer $q\ge2$ with $q(a')^{-1}\in\Lambda$, so $q\Lambda\subset a'\Lambda$. The ring $\Lambda/q\Lambda$ is finite. So there are $u_i'\in\Lambda$ such that $b+a'u'_1+cu'_2+du'_3$ is a unit modulo $q$. Shears change $b$ to $b'=b+cu_2'+du_3'$. Then $a'\Lambda+b'\Lambda+q\Lambda=\Lambda$, so $a'\Lambda+b'\Lambda=\Lambda$. A shear with coefficients from $a'$ and $b'$ changes $c$ to $1$. Shears that start at the last summand change the other three components to $0$.

The first pivot of the Lean proof is a unit modulo 2. The print takes a unit of the rational group ring. So the Lean proof needs no theorem on the stable range.

FIDELITY STATEMENT

* `PLZ4.straighten` (Lemma 7.8). `Γ` is any finite group, `Λ = ℤΓ`, and modules are left modules.
  AI reader verdict: SAME as the printed statement 7.8: Any module N, three free summands, the last basis vector. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

set_option autoImplicit false

set_option maxHeartbeats 1000000

noncomputable section

namespace PLZ4

open Function

open scoped MonoidAlgebra

section shears

variable {R N : Type} [Ring R] [AddCommGroup N] [Module R N] {r : ℕ}

/-- A SHEAR of `N ⊕ R^r`: an automorphism that adds the image of one summand under an `R`-map to another summand; the summands are `N` and the `r` copies of `R`.
The three clauses: from `N` to the copy `i`; from the copy `i` to `N`; from the copy `i` to the copy `j`, `j ≠ i`. -/
def IsShear (T : (N × (Fin r → R)) ≃ₗ[R] (N × (Fin r → R))) : Prop :=
  (∃ (i : Fin r) (g : N →ₗ[R] R), ∀ x a, T (x, a) = (x, a + Pi.single i (g x))) ∨
  (∃ (i : Fin r) (g : R →ₗ[R] N), ∀ x a, T (x, a) = (x + g (a i), a)) ∨
  (∃ (i j : Fin r) (g : R →ₗ[R] R), i ≠ j ∧ ∀ x a, T (x, a) = (x, a + Pi.single j (g (a i))))

/-- a PRODUCT OF SHEARS: an element of the submonoid that the shears generate in the group of automorphisms (so a finite product of shears) -/
def IsShearProd (T : (N × (Fin r → R)) ≃ₗ[R] (N × (Fin r → R))) : Prop :=
  T ∈ Submonoid.closure {S : (N × (Fin r → R)) ≃ₗ[R] (N × (Fin r → R)) | IsShear S}

theorem IsShearProd.mul {S T : (N × (Fin r → R)) ≃ₗ[R] (N × (Fin r → R))} (hS : IsShearProd S) (hT : IsShearProd T) : IsShearProd (S * T) :=
  Submonoid.mul_mem _ hS hT

/-- the automorphism `z ↦ z + l(z) y`, for a linear form `l` with `l(y) = 0` -/
def trv (l : (N × (Fin r → R)) →ₗ[R] R) (y : N × (Fin r → R)) (h : l y = 0) : (N × (Fin r → R)) ≃ₗ[R] (N × (Fin r → R)) :=
  LinearEquiv.ofLinearMap (LinearMap.id + (LinearMap.toSpanSingleton R _ y).comp l) (LinearMap.id - (LinearMap.toSpanSingleton R _ y).comp l)
    (by ext z <;> simp [h]) (by ext z <;> simp [h])

theorem trv_apply (l : (N × (Fin r → R)) →ₗ[R] R) (y : N × (Fin r → R)) (h : l y = 0) (z : N × (Fin r → R)) : trv l y h z = z + l z • y := rfl

/-- right multiplication by `u` on `R` -/
def rm (u : R) : R →ₗ[R] R := LinearMap.toSpanSingleton R R u

/-- add `g(x)` to the copy `i` -/
theorem mvN (i : Fin r) (g : N →ₗ[R] R) : ∃ T : (N × (Fin r → R)) ≃ₗ[R] (N × (Fin r → R)), IsShearProd T ∧ ∀ x a, T (x, a) = (x, a + Pi.single i (g x)) := by
  have e : ∀ x a, trv (g.comp (LinearMap.fst R N (Fin r → R))) (0, Pi.single i 1) (by simp) (x, a) = (x, a + Pi.single i (g x)) := fun x a => by
    refine (trv_apply _ _ _ _).trans ?_
    refine Prod.ext (by simp) (funext fun j => ?_)
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  exact ⟨_, Submonoid.subset_closure (Or.inl ⟨i, g, e⟩), e⟩

/-- add `g(a_i)` to the component in `N` -/
theorem mvL (i : Fin r) (g : R →ₗ[R] N) : ∃ T : (N × (Fin r → R)) ≃ₗ[R] (N × (Fin r → R)), IsShearProd T ∧ ∀ x a, T (x, a) = (x + g (a i), a) := by
  have e : ∀ x a, trv ((LinearMap.proj i).comp (LinearMap.snd R N (Fin r → R))) (g 1, 0) (by simp) (x, a) = (x + g (a i), a) := fun x a => by
    refine (trv_apply _ _ _ _).trans ?_
    refine Prod.ext ?_ (by simp)
    have h : g (a i) = a i • g 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h]; rfl
  exact ⟨_, Submonoid.subset_closure (Or.inr (Or.inl ⟨i, g, e⟩)), e⟩

/-- add `a_i u` to the copy `j`, `j ≠ i` -/
theorem mvR {i j : Fin r} (hij : i ≠ j) (u : R) : ∃ T : (N × (Fin r → R)) ≃ₗ[R] (N × (Fin r → R)), IsShearProd T ∧ ∀ x a, T (x, a) = (x, a + Pi.single j (a i * u)) := by
  have e : ∀ x a, trv ((LinearMap.proj i).comp (LinearMap.snd R N (Fin r → R))) (0, Pi.single j u) (by simp [hij]) (x, a) = (x, a + Pi.single j (a i * u)) := fun x a => by
    refine (trv_apply _ _ _ _).trans ?_
    refine Prod.ext (by simp) (funext fun k => ?_)
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  exact ⟨_, Submonoid.subset_closure (Or.inr (Or.inr ⟨i, j, rm u, hij, e⟩)), e⟩

theorem add0 (p q r' z : R) : ![p, q, r'] + Pi.single 0 z = ![p + z, q, r'] := by
  funext i; fin_cases i
  · change p + (Pi.single 0 z : Fin 3 → R) 0 = p + z; rw [Pi.single_eq_same]
  · change q + (Pi.single 0 z : Fin 3 → R) 1 = q; rw [Pi.single_eq_of_ne (by decide), add_zero]
  · change r' + (Pi.single 0 z : Fin 3 → R) 2 = r'; rw [Pi.single_eq_of_ne (by decide), add_zero]

theorem add1 (p q r' z : R) : ![p, q, r'] + Pi.single 1 z = ![p, q + z, r'] := by
  funext i; fin_cases i
  · change p + (Pi.single 1 z : Fin 3 → R) 0 = p; rw [Pi.single_eq_of_ne (by decide), add_zero]
  · change q + (Pi.single 1 z : Fin 3 → R) 1 = q + z; rw [Pi.single_eq_same]
  · change r' + (Pi.single 1 z : Fin 3 → R) 2 = r'; rw [Pi.single_eq_of_ne (by decide), add_zero]

theorem add2 (p q r' z : R) : ![p, q, r'] + Pi.single 2 z = ![p, q, r' + z] := by
  funext i; fin_cases i
  · change p + (Pi.single 2 z : Fin 3 → R) 0 = p; rw [Pi.single_eq_of_ne (by decide), add_zero]
  · change q + (Pi.single 2 z : Fin 3 → R) 1 = q; rw [Pi.single_eq_of_ne (by decide), add_zero]
  · change r' + (Pi.single 2 z : Fin 3 → R) 2 = r' + z; rw [Pi.single_eq_same]

theorem fill_one {A B X Y : R} (h : A * X + B * Y = 1) (c : R) : c + A * (X * (1 - c)) + B * (Y * (1 - c)) = 1 := by
  rw [← mul_assoc, ← mul_assoc, add_assoc, ← add_mul, h, one_mul, add_sub_cancel]

/-- **lem:straighten for a ring with the two pivots**: see `straighten`. -/
theorem straighten_of (hs : NoJac.Short R) (v : N × (Fin 3 → R)) (l : (N × (Fin 3 → R)) →ₗ[R] R) (hl : l v = 1) :
    ∃ T : (N × (Fin 3 → R)) ≃ₗ[R] (N × (Fin 3 → R)), IsShearProd T ∧ T v = (0, Pi.single 2 1) := by
  obtain ⟨x, a⟩ := v
  let μ : N →ₗ[R] R := l.comp (LinearMap.inl R N _)
  have h0 : a 0 * l (0, Pi.single 0 1) + a 1 * l (0, Pi.single 1 1) + a 2 * l (0, Pi.single 2 1) + μ x * 1 = 1 := by
    have e : (x, a) = a 0 • ((0, Pi.single 0 1) : N × (Fin 3 → R)) + a 1 • (0, Pi.single 1 1) + a 2 • (0, Pi.single 2 1) + (x, 0) := by
      refine Prod.ext (by simp) (funext fun i => ?_)
      fin_cases i <;> simp
    have e' := congrArg l e
    rw [hl, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at e'
    rw [mul_one]; exact e'.symm
  obtain ⟨u, v', w, s, t, X, Y, hxy⟩ := hs (a 0) (a 1) (a 2) (μ x) ⟨_, _, _, _, h0⟩
  obtain ⟨T1, p1, e1⟩ := mvR (N := N) (r := 3) (i := 1) (j := 0) (by decide) u
  obtain ⟨T2, p2, e2⟩ := mvR (N := N) (r := 3) (i := 2) (j := 0) (by decide) v'
  obtain ⟨T3, p3, e3⟩ := mvN (r := 3) 0 ((rm w).comp μ)
  obtain ⟨T4, p4, e4⟩ := mvR (N := N) (r := 3) (i := 2) (j := 1) (by decide) s
  obtain ⟨T5, p5, e5⟩ := mvN (r := 3) 1 ((rm t).comp μ)
  obtain ⟨T6, p6, e6⟩ := mvR (N := N) (r := 3) (i := 0) (j := 2) (by decide) (X * (1 - a 2))
  obtain ⟨T7, p7, e7⟩ := mvR (N := N) (r := 3) (i := 1) (j := 2) (by decide) (Y * (1 - a 2))
  obtain ⟨T8, p8, e8⟩ := mvR (N := N) (r := 3) (i := 2) (j := 0) (by decide) (-(a 0 + a 1 * u + a 2 * v' + μ x * w))
  obtain ⟨T9, p9, e9⟩ := mvR (N := N) (r := 3) (i := 2) (j := 1) (by decide) (-(a 1 + a 2 * s + μ x * t))
  obtain ⟨T10, p10, e10⟩ := mvL (r := 3) 2 (LinearMap.toSpanSingleton R N (-x))
  refine ⟨T10 * (T9 * (T8 * (T7 * (T6 * (T5 * (T4 * (T3 * (T2 * T1)))))))),
    p10.mul (p9.mul (p8.mul (p7.mul (p6.mul (p5.mul (p4.mul (p3.mul (p2.mul p1)))))))), ?_⟩
  let A := a 0 + a 1 * u + a 2 * v' + μ x * w
  let B := a 1 + a 2 * s + μ x * t
  have a3 : a = ![a 0, a 1, a 2] := by funext i; fin_cases i <;> rfl
  have q3 : T3 (T2 (T1 (x, a))) = (x, ![A, a 1, a 2]) := by
    rw [e1, e2, e3]
    conv_lhs => rw [a3]
    simp only [add0, Matrix.cons_val]; rfl
  have q5 : T5 (T4 (x, ![A, a 1, a 2])) = (x, ![A, B, a 2]) := by
    rw [e4, e5, add1, add1]; rfl
  have q7 : T7 (T6 (x, ![A, B, a 2])) = (x, ![A, B, 1]) := by
    rw [e6, e7, add2, add2]
    exact congrArg (fun z => (x, ![A, B, z])) (fill_one hxy (a 2))
  have q9 : T9 (T8 (x, ![A, B, 1])) = (x, ![0, 0, 1]) := by
    rw [e8, e9, add0, add1]
    have h1 : A + 1 * -A = 0 := by rw [one_mul, add_neg_cancel]
    have h2 : B + 1 * -B = 0 := by rw [one_mul, add_neg_cancel]
    exact congrArg₂ (fun z z' => (x, ![z, z', 1])) h1 h2
  have q10 : T10 (x, ![0, 0, 1]) = (0, Pi.single 2 1) := by
    rw [e10]
    refine Prod.ext ?_ ?_
    · change x + (1 : R) • -x = 0; rw [one_smul, add_neg_cancel]
    · change (![0, 0, 1] : Fin 3 → R) = Pi.single 2 1
      have := add2 (0 : R) 0 0 1
      rw [zero_add] at this
      rw [← this, show (![0, 0, 0] : Fin 3 → R) = 0 by funext i; fin_cases i <;> rfl, zero_add]
  change T10 (T9 (T8 (T7 (T6 (T5 (T4 (T3 (T2 (T1 (x, a)))))))))) = _
  rw [q3, q5, q7, q9, q10]

end shears

section group

variable {Γ : Type} [Group Γ] [Finite Γ]

theorem straighten {N : Type} [AddCommGroup N] [Module ℤ[Γ] N] (v : N × (Fin 3 → ℤ[Γ])) (l : (N × (Fin 3 → ℤ[Γ])) →ₗ[ℤ[Γ]] ℤ[Γ]) (hl : l v = 1) :
    ∃ T : (N × (Fin 3 → ℤ[Γ])) ≃ₗ[ℤ[Γ]] (N × (Fin 3 → ℤ[Γ])), IsShearProd T ∧ T v = (0, Pi.single 2 1) := by
  have := Fintype.ofFinite Γ
  exact straighten_of (NoJac.short_integral Γ) v l hl

/-- `K` HAS A DIRECT SUMMAND ISOMORPHIC TO `R²`: `K` is the inner direct sum of two submodules `P`, `Q`, and `P` is isomorphic to `R²`. -/
def TwoFree (R K : Type) [Ring R] [AddCommGroup K] [Module R K] : Prop :=
  ∃ P Q : Submodule R K, IsCompl P Q ∧ Nonempty (P ≃ₗ[R] (Fin 2 → R))

/-- a direct summand `R²` is the same as two vectors and two linear forms with the values of a dual basis -/
theorem twoFree_iff_two (R K : Type) [Ring R] [AddCommGroup K] [Module R K] : TwoFree R K ↔ NoJac.Two R K := by
  constructor
  · rintro ⟨P, Q, h, ⟨e⟩⟩
    let π : K →ₗ[R] (Fin 2 → R) := e.toLinearMap.comp (P.projectionOnto Q h)
    have hπ : ∀ y, π (e.symm y : K) = y := fun y => by
      change e (P.projectionOnto Q h (e.symm y : K)) = y
      rw [Submodule.projectionOnto_apply_left, LinearEquiv.apply_symm_apply]
    refine ⟨e.symm (Pi.single 0 1), e.symm (Pi.single 1 1), (LinearMap.proj 0).comp π, (LinearMap.proj 1).comp π, ?_, ?_, ?_, ?_⟩ <;>
      simp [hπ]
  · rintro ⟨a, b, p, q, pa, pb, qa, qb⟩
    let i : (Fin 2 → R) →ₗ[R] K := (LinearMap.toSpanSingleton R K a).comp (LinearMap.proj 0) + (LinearMap.toSpanSingleton R K b).comp (LinearMap.proj 1)
    let π : K →ₗ[R] (Fin 2 → R) := LinearMap.pi ![p, q]
    have hi : ∀ y, i y = y 0 • a + y 1 • b := fun y => rfl
    have h : ∀ y, π (i y) = y := fun y => by
      funext j
      fin_cases j
      · change p (i y) = y 0; rw [hi, map_add, map_smul, map_smul, pa, pb]; simp
      · change q (i y) = y 1; rw [hi, map_add, map_smul, map_smul, qa, qb]; simp
    refine ⟨LinearMap.range i, LinearMap.ker π, IsCompl.of_eq ?_ ?_, ⟨(LinearEquiv.ofInjective i (LeftInverse.injective h)).symm⟩⟩
    · refine (Submodule.eq_bot_iff _).2 ?_
      rintro _ ⟨⟨y, rfl⟩, h1⟩
      have h2 : π (i y) = 0 := h1
      rw [h] at h2; rw [h2, map_zero]
    · refine (Submodule.eq_top_iff').2 fun z => ?_
      refine Submodule.mem_sup.2 ⟨i (π z), ⟨_, rfl⟩, z - i (π z), ?_, add_sub_cancel _ _⟩
      change π (z - i (π z)) = 0
      rw [map_sub, h, sub_self]

/-- the coefficient of 1, as an additive map -/
def co1 (Γ : Type) [Group Γ] : ℤ[Γ] →+ ℤ :=
  { toFun := fun x => x.coeff 1, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem twoFree_iff {K : Type} [AddCommGroup K] [Module ℤ[Γ] K] : TwoFree ℤ[Γ] K ↔ Fr1Eich.Reg2 Γ K := by
  classical
  have := Fintype.ofFinite Γ
  rw [twoFree_iff_two]
  refine ⟨?_, NoJac.two_of_reg2⟩
  rintro ⟨a, b, p, q, pa, pb, qa, qb⟩
  refine ⟨![a, b], fun i => (co1 Γ).comp ((![p, q] : Fin 2 → (K →ₗ[ℤ[Γ]] ℤ[Γ])) i).toAddMonoidHom, fun i j n => ?_⟩
  have e : (![p, q] : Fin 2 → (K →ₗ[ℤ[Γ]] ℤ[Γ])) i ((![a, b] : Fin 2 → K) j) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [pa, pb, qa, qb]
  change co1 Γ ((![p, q] : Fin 2 → (K →ₗ[ℤ[Γ]] ℤ[Γ])) i ((MonoidAlgebra.single n 1 : ℤ[Γ]) • (![a, b] : Fin 2 → K) j)) = _
  rw [map_smul, e, smul_eq_mul]
  by_cases hij : i = j
  · rw [ite_eq_left hij, mul_one]
    change (MonoidAlgebra.single n (1 : ℤ)).coeff 1 = _
    by_cases hn : n = 1
    · subst hn; simp [hij]
    · simp [hij, hn, MonoidAlgebra.coeff_single]
  · rw [ite_eq_right hij, mul_zero, map_zero, ite_eq_right fun h => hij h.1]

end group

end PLZ4

end
