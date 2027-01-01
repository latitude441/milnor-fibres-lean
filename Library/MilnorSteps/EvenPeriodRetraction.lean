/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.FacetBasis
public import Library.MilnorSteps.EvenRetraction

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Theorem 6.2.

HAND PROOF

Theorem 6.2. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

(1) $P$ is $W$-invariant of degree $2\kappa=D$. On $\Kper$ the vector $q(x)$ is real and not $0$, so $P(x)>0$. Let $dP_x=0$ and $u=q(x)$. For $b(x)=0$ we have $s_bu=q(s_bx)=u$, so $u\in Y_x$, and also $\overline u\in Y_x$. By (6.1) there is $y\in Y_x$ with $dq_x(y)=\overline u$. So $0=dP_x(y)=2\ip u{\overline u}=2|u|^2$, $q(x)=0$, and $x=0$. Part (2) is Theorem 4.1(1).

(3) For $0\le t\le1$ let $\sigma_t(a+\ii b)=a+\ii(1-t)b$. This map is linear over $\R$ and commutes with $W$ and complex conjugation. For $t<1$ it is injective and maps $\Vreg$ into itself, because a reflection that fixes $\sigma_t(y)$ fixes $y$. The map $q$ is proper, and it is a local homeomorphism at the points of $q^{-1}(\Vreg)\subset\Vreg$. So it is a finite covering over $\Vreg$. By the homotopy lifting property there is exactly one continuous map $S\colon[0,1)\times q^{-1}(\Vreg)\to q^{-1}(\Vreg)$ with $S(0,x)=x$ and $q(S(t,x))=\sigma_t(q(x))$.

\emph{$S$ extends continuously to $[0,1]\times\VC$.} The complement of $q^{-1}(\Vreg)$ is the zero set of the polynomial $\prod_bb\circ q\ne0$. Let $(t_0,x_0)\in[0,1]\times\VC$. For a small ball $B'$ at $x_0$ and an interval $J$ at $t_0$ the set $(J\cap[0,1))\times(B'\cap q^{-1}(\Vreg))$ is connected. Let $L$ be the finite set $q^{-1}(\sigma_{t_0}(q(x_0)))$, and choose disjoint small neighbourhoods of its points. As $q$ is proper, for small $J$ and $B'$ the values of $S$ on this set are in the union of these neighbourhoods, and by connectedness in only one of them. So $S$ has a limit at $(t_0,x_0)$. These limits define the continuous extension, and $q(S(t,x))=\sigma_t(q(x))$ holds for all $t$ and $x$. If $q(x)\in V$, then $S(t,x)$ stays in the finite set $q^{-1}(q(x))$, so $S(t,x)=x$. By the uniqueness of lifts and density $S$ commutes with $G$ and with complex conjugation, since $q(zwx)=z^\kappa wq(x)$ with $z^\kappa=\pm1$ for $z^D=1$.

Let $P(x)=1$ and $q(x)=a+\ii b$. Then $|a|^2-|b|^2=1$ and $\ip ab=0$, so $\nu=P(S(t,x))=|a|^2-(1-t)^2|b|^2$ is real and at least $1$. Put $h_t(x)=\nu^{-1/D}S(t,x)$. Then $P(h_t(x))=1$, $h_0=\id$, $h_t(x)=x$ for $x\in Z$, and $q(h_1(x))$ is a real multiple of $a\ne0$, so $h_1(x)\in Z$. If $h'_t$ is another homotopy with the stated property, then $\nu^{1/D}h'_t(x)$ is a lift of $\sigma_t(q(x))$ that starts at $x$. So $h'_t=h_t$ on the dense set $\{P=1\}\cap q^{-1}(\Vreg)$ and hence everywhere.

The proof of `Z3EvPer.even_period` shows that the points with `q(x)` real are in the period cone by the density of the regular points in the cone, and not by the openness of the finite map `q`.

FIDELITY STATEMENT

* `Z3EvPer.even_period` (Theorem 6.2). `Z2EVEN.even` is for each period map `Φ'` (a homeomorphism with the property `EXTENDM.IsHolForm`) and each polynomial map `q` with the properties of Proposition 6.1, with the equation of the period cone by `q` as one of them; `MilnorFibres.EvenMap.qmap_new` gives such a pair. `Z3EvPer.even_period` has the same conclusion for each period map with the clauses of Theorem 3.5 (`Z3Per.IsPR`) and each flat map `q`; there the equation of the cone is proved and not supposed. The roots have length 1 in Lean and length √2 in the paper. So `⟨q, q⟩` of Lean is one half of the printed form for the same `q`. The theorem holds for each such `q`, so also for `q` times √2; this step is by hand.
  AI reader verdict: SAME as the printed statement 6.2: All three parts, with the uniqueness of the homotopy; the formula for the period cone is not a hypothesis. The map q of Proposition 6.1 enters by its properties. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

set_option autoImplicit false


noncomputable section

namespace Z3EvPer

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open SOLM (IsSolm)

open HREALM (IsRealFormm)

open ORTHM (IsFramem)

open HOLM (FlatCo)

open MvPolynomial (eval pderiv C)

open Z3Flat Z3Per

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

section Pair

variable (hM : IsIrreducible M) (χ) (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
theorem kc_le {R R' : Reg cs → Set ((B → ℂ) → ℂ)} {Φ' Φ'' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') (hP2 : IsPR cs χ st m R' Φ'') : SETCMP.KC cs χ st m Φ' ⊆ SETCMP.KC cs χ st m Φ'' := by
  rintro z ⟨h0, e, he, rfl⟩
  have hRR : R = R' := real_uniq hM (by omega) hP.real hP2.real
  obtain ⟨Φ, hΦ, -, -, -⟩ := EXTENDM.restr hP.hol
  have h1 := SETCMP.cone_dense hM χ hm2 hst hΦ (show e ∈ SETCMP.K1 cs χ st m Φ' from he)
  have hc : IsClosed ((vcH cs).symm ⁻¹' (Φ'' ⁻¹' SETCMP.Cone1 cs χ st m)) := ((SETCMP.cone_closed hM χ hm2 hst).preimage Φ''.continuous).preimage (vcH cs).symm.continuous
  have h2 : {z | ∃ e' : Reg cs, vc cs e'.1 = z ∧ e'.1 ∈ SETCMP.K1 cs χ st m Φ'} ⊆ (vcH cs).symm ⁻¹' (Φ'' ⁻¹' SETCMP.Cone1 cs χ st m) := by
    rintro _ ⟨e', rfl, he'⟩
    have h3 : Φ'' e'.1 ∈ SETCMP.Cone1 cs χ st m := real_cone χ hM hm2 hst hP2 e' fun f hf => cone_real χ hM hm2 hst hP e' he' f (by rw [hRR]; exact hf)
    show Φ'' ((vcH cs).symm (vc cs e'.1)) ∈ SETCMP.Cone1 cs χ st m
    rw [show (vcH cs).symm (vc cs e'.1) = e'.1 from (vcH cs).symm_apply_apply e'.1]; exact h3
  have h4 : Φ'' ((vcH cs).symm (vc cs e)) ∈ SETCMP.Cone1 cs χ st m := hc.closure_subset_iff.2 h2 h1
  rw [show (vcH cs).symm (vc cs e) = e from (vcH cs).symm_apply_apply e] at h4
  exact ⟨h0, e, h4, rfl⟩

include hM hst hm2 in
/-- two period maps with real flat coordinates have the same period cone -/
theorem kc_eq {R R' : Reg cs → Set ((B → ℂ) → ℂ)} {Φ' Φ'' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') (hP2 : IsPR cs χ st m R' Φ'') : SETCMP.KC cs χ st m Φ' = SETCMP.KC cs χ st m Φ'' :=
  (kc_le χ hM hm2 hst hP hP2).antisymm (kc_le χ hM hm2 hst hP2 hP)

variable (he : Even m)

include hM hst hm2 he in
/-- `Z3Per.per_even` with one more clause: the period map glued from `Q` has real flat coordinates, and its period cone is the real locus of `Q` -/
theorem glue_pr {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRl cs χ m R) {Q : (B → ℂ) → B → ℂ} (hQ : EVEN.IsQ cs χ m Q) :
    ∃ Φ' : VC cs ≃ₜ VC cs, IsPR cs χ st m R Φ' ∧ ∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ i, (Q z i).im = 0 := by
  have hm : 1 ≤ m := by omega
  obtain ⟨Φ', hH, hΦ⟩ := EVMIL.glue cs hM χ m hm2 he st hst Q hQ
  refine ⟨Φ', ⟨hH, hR, fun e₁ C y f A x hA hx _ => ?_⟩, EVMIL.cone_eq hM χ hm2 he hst hΦ⟩
  have fin : ∀ {C : Set (ℤ × B)} {y f} {A : Set Cl}, Fct χ st m C y f A → ∃ A' : Finset Cl, (A' : Set Cl) = A := fun {C y f A} h => ⟨(FLATCHARTS.A_fin hM χ hst h).toFinset, by simp⟩
  obtain ⟨A, rfl⟩ := fin hA
  have fA : (A : Set Cl) ∈ Fcs χ st m := by rw [fct_fac hM χ hm hst hA 0]; exact fac_mem hM χ hm hst hA.clu _ _
  obtain ⟨Y, hY⟩ := GLU.yv_basis hM χ hm2 hst he fA
  obtain ⟨e, -, a2, -⟩ := GLU.cone_eq hM χ hst he hY hA hx
  let Y₁ : Module.Basis B ℝ (B → ℝ) := Y.reindex e.symm
  have hY₁ : ∀ i, Y₁ i = (y (x i) : B → ℝ) := fun i => by rw [Module.Basis.reindex_apply, Equiv.symm_symm, a2]
  let L := GLU.cL Y₁
  have hz : vc cs e₁.1 ∈ EVEN.Rg cs := (GLU.Rg_iff e₁.1).2 e₁.2
  refine ⟨fun z => L (Q z), ⟨fun i => ?_, ?_⟩, fun i => ?_, Eventually.of_forall fun e' w => ?_⟩
  · refine (hQ.sol _ hz _).2 ⟨fun k => L (fun j => if k = j then 1 else 0) i, Eventually.of_forall fun z => ?_⟩
    have := congrFun (LinearMap.pi_apply_eq_sum_univ L.toLinearEquiv.toLinearMap (Q z)) i
    refine this.trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  · obtain ⟨g, hg⟩ := (hQ.inv _).2 hz
    refine ⟨g.trans L, ?_⟩
    have := L.comp_fderiv (f := Q) (x := vc cs e₁.1)
    refine Eq.trans ?_ this.symm
    rw [← hg]; rfl
  · refine RAYM.real_germ hR.form (real_lin hR.form (f := fun i z => Q z i) (Z3Per.q_real hM hm he hR hQ e₁) fun k => Y₁.equivFun (fun j => if k = j then 1 else 0) i) (Eventually.of_forall fun z => ?_)
    have := congrFun (LinearMap.pi_apply_eq_sum_univ L.toLinearEquiv.toLinearMap (Q z)) i
    refine Eq.trans ?_ this.symm
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    refine Eq.trans ?_ (GLU.cL_apply Y₁ (fun j => if k = j then 1 else 0) i).symm
    have h1 : GLU.Rp (fun j => if k = j then (1 : ℂ) else 0) = fun j => if k = j then (1 : ℝ) else 0 := by funext j; simp only [GLU.Rp]; split_ifs <;> simp
    have h2 : GLU.Ip (fun j => if k = j then (1 : ℂ) else 0) = 0 := by funext j; simp only [GLU.Ip]; split_ifs <;> simp
    rw [h1, h2, map_zero]; simp
  · rintro ⟨D, y', f', A', x', G, lam, mu, g1, g2, g3, g4, g5, g6, g7, rfl⟩
    obtain ⟨A', rfl⟩ := fin g1
    obtain ⟨k1, k2⟩ := GLU.flat_D hM χ hm2 hst he hA g1 g2 hx g3 g4 g5 g6 g7
    simp only [← hY₁] at k1 k2
    show _ = L (Q (vc cs e'.1))
    rw [hΦ]
    funext i
    rw [GLU.cL_apply, k1, k2, GLU.eqF, GLU.eqF, mul_comm]; rfl

include hM hst hm2 he in
/-- **the equation of the period cone**, for each period map with real flat coordinates and each equivariant flat map `Q`: `K = {x ≠ 0 : Q(x) ∈ V}` -/
theorem kc_iff {R : Reg cs → Set ((B → ℂ) → ℂ)} {Φ' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') {Q : (B → ℂ) → B → ℂ} (hQ : EVEN.IsQ cs χ m Q) (z : B → ℂ) :
    z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ i, (Q z i).im = 0 := by
  obtain ⟨Φ'', h1, h2⟩ := glue_pr χ hM hm2 hst he hP.real hQ
  rw [kc_eq χ hM hm2 hst hP h1]; exact h2 z

variable {Φ' : VC cs ≃ₜ VC cs}

def EvenConcl (hH : EXTENDM.IsHolForm cs χ st m Φ') (q : B → MvPolynomial B ℂ) : Prop :=
    ∃ hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q),
      (∃ Q : MvPolynomial B ℝ, MvPolynomial.map (algebraMap ℝ ℂ) Q = EVMIL.sqQ M q) ∧
      (∀ z ∈ SETCMP.KC cs χ st m Φ', (eval z (EVMIL.sqQ M q)).im = 0 ∧ 0 < (eval z (EVMIL.sqQ M q)).re) ∧
      (∃ f : C(MILROT.KK hM χ hm2 hst hH, hP.Lev), (∀ x, (f x : B → ℂ) = (eval (x : B → ℂ) (EVMIL.sqQ M q)) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • (x : B → ℂ)) ∧ MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) f) ∧
      (∀ x : hP.Lev, x.1 ∈ SETCMP.KC cs χ st m Φ' ↔ ∀ i, (eval x.1 (q i)).im = 0) ∧
      (∃! H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = x) ∧ Z2EVEN.IsRay (q := q) hP H) ∧
      ∀ H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = x) → Z2EVEN.IsRay (q := q) hP H →
        (∀ x, (H (1, x)).1 ∈ SETCMP.KC cs χ st m Φ') ∧ (∀ t (x : hP.Lev), x.1 ∈ SETCMP.KC cs χ st m Φ' → H (t, x) = x) ∧
        (∀ (g : MILROT.GG cs (m * χ.order + 2)) t x, H (t, g • x) = g • H (t, x)) ∧
        ∀ x : hP.Lev, ∃ h : MILROT.cjv x.1 ∈ hP.Lev, ∀ t, (H (t, ⟨MILROT.cjv x.1, h⟩)).1 = MILROT.cjv (H (t, x)).1

include he in
/-- **thm:even for the period map of thm:period**: for each pair `(R, Φ')` with `IsPR` and each polynomial flat map `q` with `IsQ` -/
theorem even_period {R : Reg cs → Set ((B → ℂ) → ℂ)} (hP : IsPR cs χ st m R Φ') {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) : EvenConcl χ hM hm2 hst hP.hol q := by
  have hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1) := by
    obtain ⟨q', h1, h2⟩ := EVMIL.q_ex hQ
    intro i
    rw [show q i = q' i from NCL.pext fun z => congrFun (congrFun h2 z) i]; exact h1 i
  exact Z2EVEN.even hM χ hm2 hst hP.hol he hq hQ (kc_iff χ hM hm2 hst he hP hQ)

end Pair

end Z3EvPer

end
