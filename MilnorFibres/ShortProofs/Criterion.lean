/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.CriterionSteps

@[expose] public section

/-!
# Theorem 4.1

HAND PROOF

The proof of the paper on parking complexes and Milnor fibres of reflection groups, complete, in the notation of the paper.
Macros of the text below: \ip{a}{b} = <a, b>, \bk{a}{b} = <a | b>, \VC = V_C, \Kper = the period cone, \cM = the fan space, \cS = the local system of the flat functions, \Sig = Sigma^(m), \ii = i, \eps = epsilon, \pr = orthogonal projection, \St = star, \sh = shift by D.

For (1) and (2) we use only Proposition 3.7 (1)--(2) and Lemma 4.2 concerning the cone.

Perturbing $P_0$ along any good form gives the required $P$ by Lemma 4.4, using (1) for compactness of the unit section. For any such $P$ put $U=\{\Re P>0\}$, $Y=\{P=1\}$ and let $f\colon\Kper\to U$ be inclusion. The projection $\varrho=\Psi\varrho_0\Psi^{-1}$ of Lemma 4.2 deletes the second fan coordinates. Its zero set $\{0\}\cup\zeta\Kper$ misses $U$ since $P(\zeta x)=-P(x)$. Thus $r=\varrho|_U$ is a $G$-retraction with $rf=\id$.

For $H\le G$ put $s=\dim_\C E_H$. By (2) and Theorem 2.2 for $\Kper^H$, and Lemma 2.10 and Proposition 2.8 for $U^H$, both fixed sets have the homotopy type of a wedge of $(D-1)^s$ spheres of dimension $s-1$ if $s>0$. Hence $f^H$ is a homotopy equivalence by Lemma 4.3, using Hopficity of finitely generated free groups when $s=2$. For $s=0$ both sets are empty. By barycentric subdivision, (2) and Lemma 2.10, $\Kper$ and $U$ have $G$-CW type. Equivariant Whitehead gives a $G$-homotopy equivalence $f$, and composing with $\lambda\colon U\to Y$, $\lambda(x)=P(x)^{-1/D}x$, of that lemma proves (1).

Now (2) and Lemma 2.6 give (2) for $R$. For $R^{-1}$ apply this case to $\overline Q(x)=\overline{Q(\overline x)}$, good since $W$ is real, and twist both actions by $(w,z)\mapsto(w,z^{-1})$. Conjugation identifies the twisted fibre $\{\overline Q=1\}$ equivariantly with $\{Q=1\}$ since $\overline{z^{-1}wx}=zw\overline x$.

For (3) we compute the projection on rotation arcs. By Theorems 2.1 and 3.5 (1), $\Kper$ is stable under conjugation and $\varrho$ commutes with conjugation and positive scaling. For $x=\Psi(z)\in\Kper$ and $0\le\beta<\pi/D$, (4.1) with $t=\kappa\beta<\pi/2$ gives first part $\cos t\,z$ for $\Psi^{-1}(e^{\ii\beta}x)$. Since $\Psi(\cos t\,z)=(\cos t)^{1/\kappa}x$ by (1), conjugating for negative angles gives
\begin{equation}
\varrho(e^{\ii\beta}x)=(\cos\kappa\beta)^{1/\kappa}\,x\qquad(x\in\Kper,\ |\beta|<\pi/D).
\end{equation}
As $|\arg P(x)|<\pi/2$, taking $\beta=-\arg P(x)/D$ gives $\varrho\lambda(x)\in\R_{>0}x$. Thus $\lambda$ is constant precisely on positive rays and $\lambda\varrho\lambda=\lambda$ on $\Kper$. Consequently $\lambda$ identifies the compact ray space $\Kper/\R_{>0}\cong_G|\Delta|$ of (2) $G$-homeomorphically with $A_P$, which is therefore closed in $Y$, and $\sigma=\lambda\varrho|_Y$ retracts $Y$ onto $A_P$. Since $\sigma\lambda f=\lambda f$, cancelling the equivalence $\lambda f$ of (1) up to $G$-homotopy gives a $G$-homotopy $k_t$ from $\id_Y$ to $\sigma$.

Let $d(y)$ be the invariant distance to $A_P$. For some $\delta>0$ the segments $[k_u(y),k_u(\sigma(y))]$ lie in $U$ whenever $d(y)<\delta$ and $0\le u\le1$, by continuity and compactness of $A_P\times[0,1]^2$, since over $A_P$ they are single points of $Y$. With $s=s(y)=\min(1,d(y)/\delta)$ concatenate
\[
k_{ts}(y),\qquad
\lambda\bigl((1-t)k_s(y)+tk_s(\sigma(y))\bigr),\qquad
k_{(1-t)s}(\sigma(y))\qquad(0\le t\le1).
\]
For $s=1$ the segment degenerates by $\sigma^2=\sigma$. Since $\lambda|_Y=\id$, these paths join to give a $G$-homotopy from $\id_Y$ to $\sigma$ fixing $A_P$ throughout, as $s=0$ there.

For (4) carry $A_P$ and this homotopy to $\{Q=1\}$ by the $G$-diffeomorphism of Lemma 2.6, using $\overline Q$ and conjugation as in (2) for the negative sign.

The same proof step by step, with the names of the Lean lemmas:

(1) `P_0 + tQ` is good with positive real part on the cone `K` for some small `t` (Lemma 4.4). For such a `P` put `U = {Re P > 0}`, `Y = {P = 1}`. The projection `ϱ` of the period cone (Lemma 4.2) is 0 only on
`0` and `ζK`, and `P(ζx) = -P(x)`, so `ϱ` is a `G`-retraction of `U` onto `K`. For each `H ≤ G` the fixed sets of `K` and `U` are wedges of `(D-1)^s` spheres of dimension `s-1`, or both are empty. A map with a left inverse between such
wedges is a homotopy equivalence, as finitely generated free groups are Hopfian. The equivariant Whitehead theorem gives that `K → U` is a `G`-homotopy equivalence; compose with `λ : U → Y`, `λ(x) = P(x)^(-1/D) x`.
(2) `|Δ| ≃_G K` and the pencil lemma (`lev_homeo`) give one sign; the conjugate form and the twist `(w,z) ↦ (w,z⁻¹)` give the other one.
(3) On rotation arcs `ϱ(e^{iβ}x) = (cos κβ)^{1/κ} x` for `x ∈ K`, `|β| < π/D` (`radial`). As `|arg P(x)| < π/2`, `ϱλ(x)` is a positive multiple of `x`, and `λ` is constant on positive rays; so `λϱλ = λ` on `K` and `σ = λϱ|_Y` retracts `Y` onto
`A_P = λ(K)`. `λ` identifies the compact ray space `|Δ|` with `A_P`, which is closed. Because `σλ = λ` and `λ : K → Y` is a `G`-equivalence, `σ` is `G`-homotopic to the identity by some `k_t`. With `d(y)` the invariant distance to `A_P` and
`s = min(1, d/δ)` concatenate `k_{ts}(y)`, `λ((1-t) k_s(y) + t k_s(σy))`, `k_{(1-t)s}(σy)` (`MilnorFibres.StrongRetraction.sdr`). This homotopy fixes `A_P`.
(4) The map `|Δ| → A_P` and (3) give the claim for `P`; carry it to `Q` by the pencil homeomorphism, and to the other sign by conjugation.
DIFFERENCES TO THE PRINTED PROOF. The formula for negative `β` comes from the next rotation arc (`rt_two`), not from the conjugation. The ray space is `|Δ|` itself through the map `j` of `jmap`.
LIBRARY USED. The projection and its zeros (`MILROT.rr*`), the arc formula `MILROT.arc`, the wedge count of the fixed sets (`KK_wedge`, `lvl_wedge_free`), `GoodF.core2` and `hopf_all` (Whitehead and Hopf), `cpf_cone`, `SETCMP.pos_open`, `near_good`,
`Z2PENCIL.pencil` (Lemma 2.6).

FIDELITY STATEMENT

The statement of the paper:

Let $m\ge2$, and suppose that there is a homogeneous $W$-invariant polynomial $P_0$ on $\VC$ of degree $D$ with $\Re P_0(x)>0$ for all $x\in\Kper$, and that a good form exists. Then
\begin{enumerate}
\item there is a good form $P$ with $\Re P>0$ on $\Kper$, and for each such $P$ the map $x\mapsto P(x)^{-1/D}x$ is a $G$-homotopy equivalence $\Kper\to\{P=1\}$;
\item for each good form $Q$ and each of the two signs $\pm$, the complex $|\Delta|$, on which $e^{2\pi\ii/D}$ acts as $R^{\pm1}$, is $G$-homotopy equivalent to $\{Q=1\}$;
\item for each $P$ as in (1) the set $A_P=\{P(x)^{-1/D}x:x\in\Kper\}$ is closed in $\{P=1\}$, and it is a strong deformation retract of $\{P=1\}$ by a homotopy that commutes with $G$;
\item for each good form $Q$ and each of the two signs $\pm$, the fibre $\{Q=1\}$ contains a closed $G$-stable subset that is $G$-homeomorphic to $|\Delta|$, on which $e^{2\pi\ii/D}$ acts as $R^{\pm1}$, and that is a strong deformation retract of $\{Q=1\}$ by a homotopy that commutes with $G$.
\end{enumerate}

The Lean statement:

`KC cs χ st m Φ'` is the period cone of any map `Φ'` with the properties `IsHolForm` of the period theorem (one exists: `MPO.period`). `D = m h + 2`, `G = W × μ_D`. `IsRot χ m s a`: `W` acts as on `Δ` and `e^{2πi/D}` acts as the library
rotation or its inverse; both signs are covered. `CpfEquiv`: `G`-homotopy equivalence of `|Δ|` with the fibre. `IsSDR G A σ`: a homotopy through `G`-maps from the identity to `σ` that fixes `A` at all times; with `σ(y) ∈ A` this is a strong
deformation retraction. `CpfCore`: a closed embedding of `|Δ|` through a `G`-map whose image is such a retract. Clauses (1)-(4) are the printed ones, and no theorem is cited.
Two hypotheses are added: the homeomorphism `Φ'` with the properties `IsHolForm` and the involution `st` are given. `MilnorFibres.CriterionPrinted.criterion_printed` is the printed theorem without them.
-/
noncomputable section
namespace MilnorFibres.Criterion
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open ODDPLAN (IsPkg IsSt)
open N3REC HXP3T95HT MILROT MilnorFibres.StrongRetraction
open MvPolynomial (eval pderiv)
open Module (finrank)
open Topology
open scoped ContinuousMap

/-- the principal root: for `Re w > 0` the number `w^(-1/D)` is a positive number times `e^{iβ}` with `|β| < π/D` -/
theorem ex_polar {D : ℕ} (hD : D ≠ 0) {w : ℂ} (hw : 0 < w.re) : ∃ r β : ℝ, 0 < r ∧ |β| < Real.pi / D ∧ MILROT.ex D 0 w = Complex.exp ((β : ℂ) * Complex.I) * (r : ℂ) := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hD' : (0 : ℝ) < D := Nat.cast_pos.2 (Nat.pos_of_ne_zero hD)
  have ha := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
  refine ⟨Real.exp (-(Real.log ‖w‖) / D), -(w.arg) / D, Real.exp_pos _, ?_, ?_⟩
  · rw [abs_div, abs_neg, abs_of_pos hD']
    exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hD'
  · unfold MILROT.ex
    rw [Complex.cpow_def_of_ne_zero hw0, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [Complex.log]
    push_cast; ring

/-- `λ` is constant on positive rays -/
theorem ex_ray {D : ℕ} (hD : D ≠ 0) {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) : MILROT.ex D 0 ((r : ℂ) ^ D * w) * (r : ℂ) = MILROT.ex D 0 w := by
  have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hD
  have h1 : (r : ℂ) ^ D = ((r ^ D : ℝ) : ℂ) := by push_cast; rfl
  have h2 : 0 < r ^ D := pow_pos hr D
  unfold MILROT.ex
  rw [h1, Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 h2.ne') hw), Complex.cpow_def_of_ne_zero hw, Complex.log_ofReal_mul h2 hw, Real.log_pow]
  nth_rw 2 [← Real.exp_log hr]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; field_simp; ring

section Per
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- `|Δ|` with the action `a` is `G`-homeomorphic to a closed `G`-stable subset of `Y` that is a strong deformation retract of `Y` through `G`-maps -/
def CpfCore (χ : Bicolouring cs) (m : ℕ) (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (h : ∀ (g : GG cs (m * χ.order + 2)), ∀ t ∈ Kx χ m, t.image (a.smul g) ∈ Kx χ m)
    (Y : Type) [TopologicalSpace Y] [MulAction (GG cs (m * χ.order + 2)) Y] : Prop :=
  letI := a; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨h⟩; Core (GG cs (m * χ.order + 2)) (A := R (Kx χ m)) (Y := Y)

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

set_option maxHeartbeats 2000000 in
/-- clauses (1), (3) and the closed copy of `|Δ|` for one form with positive real part on the cone -/
theorem one_form {P : MvPolynomial B ℂ} (hP : IsGood cs (m * χ.order + 2) P) (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) :
    ∃ f : C(KK hM χ hm2 hst hH, hP.Lev), (∀ x, (f x : B → ℂ) = MILROT.ex (m * χ.order + 2) 0 (eval (x : B → ℂ) P) • (x : B → ℂ)) ∧ IsGHE (GG cs (m * χ.order + 2)) f ∧
      (IsClosed (Set.range f) ∧ ∃ σ : C(hP.Lev, hP.Lev), (∀ y, σ y ∈ Set.range f) ∧ IsSDR (GG cs (m * χ.order + 2)) (Set.range f) σ) ∧
      CpfCore χ m (vtA hM χ hm2) (fun g _ hs => mvx_kx hM χ hm2 g hs) hP.Lev := by
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  have hF := hP.goodF (by omega)
  have h1 := hP.hom
  have hD0 : m * χ.order + 2 ≠ 0 := by omega
  -- the projection has no zero on `U`
  have hne : ∀ z : hF.U, MILROT.rr χ st m Φ' z.1 ≠ 0 := fun z h => by
    have hz : 0 < (eval z.1 P).re := z.2
    obtain ⟨y, hy, e⟩ := rr_zero hM χ hm2 hst hH (fun h0 => hF.U_ne z.2 h0) h
    have h3 : Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) ^ (m * χ.order + 2) = -1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]; congr 1
      have : ((m : ℂ) * (χ.order : ℕ) + 2) ≠ 0 := by exact_mod_cast hD0
      push_cast; field_simp
    rw [e, ev_smul h1, h3] at hz
    have := hpos y hy
    simp at hz; linarith
  have hmem : ∀ z : hF.U, MILROT.rr χ st m Φ' z.1 ∈ KK hM χ hm2 hst hH := fun z => rr_mem hM χ hm2 hst hH (hne z)
  let r : C(hF.U, KK hM χ hm2 hst hH) := ⟨fun z => ⟨MILROT.rr χ st m Φ' z.1, hmem z⟩, ((rr_cont hM χ hm2 hst).comp continuous_subtype_val).subtype_mk hmem⟩
  have hr : Eqv (GG cs (m * χ.order + 2)) r := fun g z => Subtype.ext (rr_G hM χ hm2 hst hH g z.1)
  let i : C(KK hM χ hm2 hst hH, hF.U) := MILROT.inc (Q := KK hM χ hm2 hst hH) (U := hF.U) hpos
  let i' : C(hF.M, hF.U) := MILROT.inc hF.M_U
  let φ : C(KK hM χ hm2 hst hH, hF.M) := hF.lam.comp i
  have hφ : Eqv (GG cs (m * χ.order + 2)) φ := fun g z => hF.lam_eqv g (i z)
  -- the fixed sets are wedges of equal spheres
  obtain ⟨f', f1, f2, f3⟩ : ∃ f' : C(hF.M, KK hM χ hm2 hst hH), Eqv (GG cs (m * χ.order + 2)) f' ∧ GHo (GG cs (m * χ.order + 2)) (f'.comp φ) (ContinuousMap.id _) ∧ GHo (GG cs (m * χ.order + 2)) (φ.comp f') (ContinuousMap.id _) := by
    refine hF.core2 hopf_all (KK hM χ hm2 hst hH) hpos r hr (fun z => Subtype.ext (rr_id hM χ hm2 hst hH z.2)) fun H => ?_
    obtain ⟨u⟩ := KK_wedge hM χ hm2 hst hH H
    obtain ⟨a, b⟩ := lvl_wedge_free (by omega) h1 hF H
    rcases Nat.eq_zero_or_pos (finrank ℂ (fxS (Z := B → ℂ) H)) with h | h
    · refine Or.inl ⟨⟨fun x => ?_⟩, a h⟩
      have h5 : IsEmpty (P7C55S.SphereWedge ((finrank ℂ (fxS (Z := B → ℂ) H) : ℤ) - 1) ((m * χ.order + 1) ^ finrank ℂ (fxS (Z := B → ℂ) H))) := by
        rw [h]
        unfold P7C55S.SphereWedge P7C55S.sphereWedgeTop
        rw [ite_eq_left (by norm_num)]
        exact inferInstanceAs (IsEmpty Empty)
      exact h5.false (u.toFun x)
    · refine Or.inr ⟨_, _, ?_, b h⟩
      have h5 : (finrank ℂ (fxS (Z := B → ℂ) H) : ℤ) - 1 = ((finrank ℂ (fxS (Z := B → ℂ) H) - 1 : ℕ) : ℤ) := by omega
      rw [h5] at u
      obtain ⟨w⟩ := wdg7 ((m * χ.order + 1) ^ finrank ℂ (fxS (Z := B → ℂ) H)) (finrank ℂ (fxS (Z := B → ℂ) H) - 1)
      exact ⟨u.trans w⟩
  have φv : ∀ x, (φ x).1 = MILROT.ex (m * χ.order + 2) 0 (eval x.1 P) • x.1 := fun x => rfl
  -- `λ` is constant on rays
  have ray : ∀ (x x' : KK hM χ hm2 hst hH) (t : ℝ), 0 < t → x'.1 = (t : ℂ) • x.1 → φ x' = φ x := fun x x' t ht e => Subtype.ext (by
    have hx := hpos x.1 x.2
    rw [φv, φv, e, ev_smul h1, smul_smul, ex_ray hD0 (fun h => by rw [h] at hx; simp at hx) ht])
  -- `ϱ λ(x)` is on the ray of `x`
  have rl : ∀ x : KK hM χ hm2 hst hH, ∃ t : ℝ, 0 < t ∧ MILROT.rr χ st m Φ' (φ x).1 = (t : ℂ) • x.1 := fun x => by
    obtain ⟨a, β, ha, hβ, e⟩ := ex_polar hD0 (hpos x.1 x.2)
    have hβ' : |β| < Real.pi / ((m : ℝ) * χ.order + 2) := by push_cast at hβ; exact hβ
    obtain ⟨c1, c2⟩ := radial hM χ hm2 hst hH (KC_real hM χ hm2 hst hH ha x.2) hβ'
    refine ⟨(Real.cos (EXTENDM.ka χ m * β)) ^ (1 / EXTENDM.ka χ m) * a, mul_pos (Real.rpow_pos_of_pos c1 _) ha, ?_⟩
    rw [φv, e, mul_smul, c2, smul_smul, Complex.ofReal_mul]
  let σ : C(hF.M, hF.M) := φ.comp (r.comp i')
  have hσ : Eqv (GG cs (m * χ.order + 2)) σ := fun g y => (congrArg φ (hr g (i' y))).trans (hφ g _)
  have σφ : ∀ x, σ (φ x) = φ x := fun x => by
    obtain ⟨t, ht, e⟩ := rl x
    exact ray x (r (i' (φ x))) t ht e
  have hran : Set.range σ = Set.range φ := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨φ x, σφ x⟩
  -- the copy of the complex
  letI := vtA hM χ hm2
  haveI hinv : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨fun g _ hs => mvx_kx hM χ hm2 g hs⟩
  obtain ⟨j, j1, -, j3, j4⟩ := jmap hM χ hm2 hst hH
  haveI : CompactSpace (R (Kx χ m)) := co_compact
  let J : C(R (Kx χ m), hF.M) := φ.comp j
  have hJ : Function.Injective J := fun x x' h => by
    obtain ⟨t, ht, e⟩ := rl (j x)
    obtain ⟨t', ht', e'⟩ := rl (j x')
    refine j3 x x' t t' ht ht' ?_
    rw [← e, ← e']; exact congrArg (fun y : hF.M => MILROT.rr χ st m Φ' y.1) h
  have hJr : Set.range J = Set.range φ := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, t, ht, e⟩ := j4 x
      exact ⟨z, ray x (j z) t ht e⟩
  have hJc : IsClosedEmbedding J := J.continuous.isClosedEmbedding hJ
  -- the homotopy from the identity to `σ`
  have hk : GHo (GG cs (m * χ.order + 2)) (ContinuousMap.id hF.M) σ := by
    have k1 : GHo (GG cs (m * χ.order + 2)) (σ.comp (φ.comp f')) (σ.comp (ContinuousMap.id _)) := f3.left σ hσ
    have k2 : σ.comp (φ.comp f') = φ.comp f' := ContinuousMap.ext fun y => σφ _
    rw [k2] at k1
    exact f3.symm.trans k1
  have hlY : ∀ y : hF.M, hF.lam ⟨y.1, hF.M_U _ y.2⟩ = y := fun y => congrArg (fun q : C(hF.M, hF.M) => q y) hF.lam_inc
  have hS := sdr hF.U hF.M hF.U_open hF.M_U hF.lam hF.lam_eqv hlY σ hσ (fun y => σφ _) (by rw [hran, ← hJr]; exact isCompact_range J.continuous) hk
  rw [hran] at hS
  have hAc : IsClosed (Set.range φ) := by rw [← hJr]; exact hJc.isClosed_range
  have hSJ : IsSDR (GG cs (m * χ.order + 2)) (Set.range J) σ := by rw [hJr]; exact hS
  have hσJ : ∀ y, σ y ∈ Set.range J := fun y => by rw [hJr]; exact ⟨_, rfl⟩
  exact ⟨φ, φv, ⟨hφ, f', f1, f2, f3⟩, ⟨hAc, σ, fun y => ⟨_, rfl⟩, hS⟩, J, hJc, fun g a => (congrArg φ (j1 g a)).trans (hφ g _), σ, hσJ, hSJ⟩

include hM hm2 hst hH in
/-- a form near a form with positive real part on the period cone has this property too -/
theorem pos_near {P Q : MvPolynomial B ℂ} (h1 : P.IsHomogeneous (m * χ.order + 2)) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q)
    (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) : ∃ ε > 0, ∀ t : ℂ, ‖t‖ < ε → ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z (P + MvPolynomial.C t * Q)).re :=
  SETCMP.pos_open h1 (MILROT.KC_closed hM χ hm2 hst hH) (fun r hr z hz => MILROT.KC_real hM χ hm2 hst hH hr hz) (fun z hz => hz.1) hpos Q hQ.hom

include hM hm2 hst hH in
/-- Theorem 4.1 -/
theorem criterion_new {P₀ : MvPolynomial B ℂ} (h1 : P₀.IsHomogeneous (m * χ.order + 2)) (h2 : ∀ (w : W) z, eval (LINEZ.gC cs w z) P₀ = eval z P₀)
    (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P₀).re) (hex : ∃ Q : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) Q) :
    -- (1)
    ((∃ P : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) P ∧ ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) ∧
      ∀ (P : MvPolynomial B ℂ) (hP : IsGood cs (m * χ.order + 2) P), (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) →
        ∃ f : C(KK hM χ hm2 hst hH, hP.Lev), (∀ x, (f x : B → ℂ) = (eval (x : B → ℂ) P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • (x : B → ℂ)) ∧ IsGHE (GG cs (m * χ.order + 2)) f) ∧
    -- (2)
    (∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q) (s : Bool),
      ∃ (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (h : IsRot χ m s a), CpfEquiv χ m a h.inv hQ.Lev) ∧
    -- (3)
    (∀ (P : MvPolynomial B ℂ) (hP : IsGood cs (m * χ.order + 2) P), (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) →
      let A : Set hP.Lev := {y | ∃ x ∈ SETCMP.KC cs χ st m Φ', (y : B → ℂ) = (eval x P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • x}
      IsClosed A ∧ ∃ σ : C(hP.Lev, hP.Lev), (∀ y, σ y ∈ A) ∧ IsSDR (GG cs (m * χ.order + 2)) A σ) ∧
    -- (4)
    ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q) (s : Bool),
      ∃ (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (h : IsRot χ m s a), CpfCore χ m a h.inv hQ.Lev := by
  have hD0 : m * χ.order + 2 ≠ 0 := by omega
  have hx : ∀ w : ℂ, MILROT.ex (m * χ.order + 2) 0 w = w ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) := fun w => by
    unfold MILROT.ex; congr 1; push_cast; ring
  obtain ⟨P, hP, hp⟩ : ∃ P : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) P ∧ ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re := by
    obtain ⟨Q, hQ⟩ := hex
    obtain ⟨ε, hε, hs⟩ := pos_near hM χ hm2 hst hH h1 hQ hpos
    obtain ⟨t, ht, hg⟩ := near_good (cs := cs) hD0 h1 h2 hQ hε
    exact ⟨_, hg, hs t ht⟩
  obtain ⟨f, -, f2, -, f4⟩ := one_form hM χ hm2 hst hH hP hp
  -- the first sign, for each good form
  have s1 : ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q), CpfEquiv χ m (vtA hM χ hm2) (vtA_rot hM χ hm2).inv hQ.Lev := fun Q hQ => by
    obtain ⟨e, he⟩ := lev_homeo (by omega : 2 ≤ m * χ.order + 2) hP hQ
    have k1 : CpfEquiv χ m (vtA hM χ hm2) (vtA_rot hM χ hm2).inv hP.Lev := by
      letI := vtA hM χ hm2; haveI := vtA_inv hM χ hm2
      exact GEquiv.trans (cpf_cone hM χ hm2 hst hH) f2.gequiv
    exact ge_twist _ _ id (fun g x => rfl) e (fun g y => he g y) k1
  have s2 : ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q), CpfCore χ m (vtA hM χ hm2) (vtA_rot hM χ hm2).inv hQ.Lev := fun Q hQ => by
    obtain ⟨e, he⟩ := lev_homeo (by omega : 2 ≤ m * χ.order + 2) hP hQ
    exact Core.move _ _ id (fun g x => rfl) e (fun g y => he g y) f4
  refine ⟨⟨⟨P, hP, hp⟩, fun P hP hp => ?_⟩, fun Q hQ s => ?_, fun P hP hp => ?_, fun Q hQ s => ?_⟩
  · obtain ⟨f, f1, f2, -⟩ := one_form hM χ hm2 hst hH hP hp
    exact ⟨f, fun x => by rw [f1, hx], f2⟩
  · cases s
    · exact ⟨_, vtA_rot hM χ hm2, s1 Q hQ⟩
    · exact ⟨_, vtB_rot hM χ hm2, sign_two hM χ hm2 hQ (s1 _ hQ.cj)⟩
  · obtain ⟨f, f1, -, f3, -⟩ := one_form hM χ hm2 hst hH hP hp
    have e : {y : hP.Lev | ∃ x ∈ SETCMP.KC cs χ st m Φ', (y : B → ℂ) = (eval x P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • x} = Set.range f := by
      ext y; constructor
      · rintro ⟨x, hx1, hx2⟩; exact ⟨⟨x, hx1⟩, Subtype.ext (by rw [f1, hx]; exact hx2.symm)⟩
      · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, by rw [f1, hx]⟩
    dsimp only
    rw [e]; exact f3
  · cases s
    · exact ⟨_, vtA_rot hM χ hm2, s2 Q hQ⟩
    · refine ⟨_, vtB_rot hM χ hm2, Core.move _ _ (twg cs (m * χ.order + 2)) (fun g x => Subtype.ext (funext fun v => ?_)) (levC hQ) (fun g y => Subtype.ext (twg_cj hD0 g y.1)) (s2 _ hQ.cj)⟩
      rfl
end Per

end MilnorFibres.Criterion
