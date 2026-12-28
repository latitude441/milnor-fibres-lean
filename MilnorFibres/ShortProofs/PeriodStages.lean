/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.PeriodExistence
import Library.MilnorTools.GoodForm
import Library.MilnorSteps.RealLevelSets

/-!
# Proposition 6.6 and Lemmas 7.3, 7.4 and 7.6 for the period map of Theorem 3.5

PRINTED TEXT

Theorem 3.5: "Let $W$ be a finite irreducible reflection group of rank $n\ge1$ with a two-colouring, and let $m\ge2$. There is a homeomorphism $\Psi\colon\VC\to\VC$ with the following properties. \begin{enumerate} \item $\Psi(0)=0$, $\Psi(C)=C$, and $\Psi$ commutes with $W$, with complex conjugation and with multiplication by $\zeta=e^{\pi\ii/D}$. For $r>0$ we have $\Psi(r^\kappa z)=r\Psi(z)$. \item For each facet $A$ the set $\Psi(C_1(A)^\circ)$ consists of regular points, and near it there is a basis $u_a$, $a\in A$, of the real flat functions with \[ u_a\Bigl(\Psi\bigl(\textstyle\sum_{a'\in A}\psi_{a'}\rho_1(a')\bigr)\Bigr)=\psi_a . \] \item If a regular point $x$ has the property that all real flat functions are real at $x$, then $x\in\Psi(C_1)$. \end{enumerate}"

Proposition 6.6: "Let $m\ge2$, and let $W\times\Dih$ act on $\Delta$ as in Section 2.2. \begin{enumerate} \item The period cone $\Kper$ is stable under $W\times\Dih$. \item If there is a homogeneous $W$-invariant polynomial $P_0$ of degree $D$ with $\Re P_0>0$ on $\Kper$, then there is a good form $P$ with real coefficients and $\Re P>0$ on $\Kper$. \item For each good form $P$ with real coefficients and $\Re P>0$ on $\Kper$ there is a $W\times\Dih$-map $|\Delta|\to\{P=1\}$ that is a $W\times\mu_D$-homotopy equivalence. \end{enumerate}"

Lemma 7.3: "For each face $F$ let $z_F\in F$, and let $g=\prod_Fl_{z_F}$. This is a form of degree $D$, and there is a continuous function $\theta\colon\Kper\cap E\to\R$ with $g=|g|e^{\ii\theta}$ and $\theta(rx)=\theta(x)$ for $r>0$."

Lemma 7.4: "Let $y=\C x$ be special. \begin{enumerate} \item If $y\in\mathcal X$, then every good form is nonzero at $x$, and $y=E_{H'}$ for a closed group $H'\supsetneq H$. \item If $y\notin\mathcal X$, then every $\Gamma$-invariant form of degree $D$ on $E$ is zero at $x$. \end{enumerate}"

Lemma 7.6: "Let $s=2$, and suppose that $f|_E$ has a zero in $\PP(E)$ that is not special, or that the special lines in $\mathcal X$ form at most one $\overline\Gamma$-orbit. Then the condition of Lemma 7.2 holds for $H$."

HAND PROOF. By Theorem 3.5 there is a period map `Ψ` with a real form `R`; its inverse has flat coordinates near each point of an open star (`IsHolForm`). The proofs of the four statements use only this property of `Ψ⁻¹`, the invariance of the cone under `W`, the multiplication by `ζ` and complex conjugation, and the homotopy types of the
fixed complexes. So they hold for the cone of each period map. The library theorems `PLDIH.dihall`, `Z3Planes.lem_onezero`, `Z3Planes.lem_special` and `Z3Planes.lem_planestage` are these four statements. The action of `W × Dih` on `V_ℂ` is given by the matrices, the scalars and the conjugation, and the action on the complex by `W`, the rotation and
`S_1`; both are fixed by their values on generators. The unitary model of `V_ℂ` comes from an invariant inner product.

FIDELITY. `IsPeriodMap cs χ st m R Ψ` has the clauses (1), (2), (3) of Theorem 3.5 and, in addition, `IsHolForm` and `IsPR` for the inverse map. The theorem says that a period map exists, and that for EVERY period map `Ψ` the text of 6.6, 7.3, 7.4 and 7.6 holds for the cone of this `Ψ`. So the cone in these four statements is the
period cone of a map with the properties of Theorem 3.5; the earlier statements left this out. `Conj` (6.6) says also that the actions of `W × Dih` on `V_ℂ` and on the complex exist and are unique, for both signs of the rotation. `Models` says that the objects `E` and `A`, over which 7.3, 7.4 and 7.6 quantify, exist. In 7.6 `(w, k)` acts on the
complex as the `k`-th power of the library rotation times `w`, and on `E` as `exp(-2πi k/D) w`. The library rotation is `R⁻¹` of the paper. So `exp(2πi/D)` acts as `R`, and this is the sign of the paper: Section 7 says that complex conjugation reduces the claim to the action by `R`. `st` is the map `i ↦ i*`.

Reader verdicts:
- `MilnorFibres.PeriodStages.stages`: SAME, the printed statement 6.6: All three parts, for the period homeomorphism that this theorem also shows to exist.
- `MilnorFibres.PeriodStages.stages`: SAME, the printed statement 7.3: The statement of `Z3Planes.lem_onezero`, with the period homeomorphism shown to exist.
- `MilnorFibres.PeriodStages.stages`: SAME, the printed statement 7.4: The statement of `Z3Planes.lem_special`, with the period homeomorphism shown to exist.
- `MilnorFibres.PeriodStages.stages`: SAME, the printed statement 7.6: The statement of `Z3Planes.lem_planestage`, with the period homeomorphism shown to exist.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/


set_option autoImplicit false

set_option linter.all false

noncomputable section

namespace MilnorFibres.PeriodStages

section flat
open Topology Filter Set F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open ORTHM (IsFramem)

open MvPolynomial (eval)

open Z3Flat Z3Per

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

/-- **`Ψ` is a period map with the real form `R`**: the clauses (1), (2), (3) of Theorem 3.5, word for word those of `PeriodExistence.period_map` -/
def IsPeriodMap (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs) : Prop :=
    IsRl cs χ m R ∧ EXTENDM.IsHolForm cs χ st m Ψ.symm ∧ IsPR cs χ st m R Ψ.symm ∧
      (Ψ (toVC cs 0) = toVC cs 0 ∧ Ψ '' Ch cs = Ch cs ∧ (∀ (w : W) z, Ψ (w • z) = w • Ψ z) ∧ (∀ z, Ψ (cj cs z) = cj cs (Ψ z)) ∧
        (∀ z, Ψ (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) z) = zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (Ψ z)) ∧
        ∀ r : ℝ, 0 < r → ∀ z, Ψ ((r ^ (((m : ℝ) * χ.order + 2) / 2)) • z) = r • Ψ z) ∧
      (∀ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → (∀ z ∈ C1o cs χ m A, Ψ z ∈ Reg cs) ∧
        ∃ (a : B ≃ A) (O : Set (B → ℂ)) (u : (B → ℂ) → B → ℂ), IsOpen O ∧ (∀ z ∈ C1o cs χ m A, vc cs (Ψ z) ∈ O) ∧ (∀ z ∈ O, ∃ e : Reg cs, vc cs e.1 = z) ∧
          (∀ e : Reg cs, vc cs e.1 ∈ O → IsFramem cs χ m u e ∧ (∀ i, (fun z => u z i) ∈ R e) ∧ ∀ f ∈ R e, ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * u z i) ∧
          ∀ ψ : Cl → ℝ, (∀ a ∈ A, 0 < ψ a) → ∀ i, u (vc cs (Ψ (toVC cs (∑ a ∈ A, ψ a • rv χ m false a)))) i = ψ (a i).1) ∧
      ∀ e : Reg cs, (∀ f ∈ R e, (f (vc cs e.1)).im = 0) → e.1 ∈ Ψ '' SETCMP.Cone1 cs χ st m

theorem period_exists {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsPeriodMap cs χ st m R Ψ := PeriodExistence.period_map hM χ hm2 hst
end flat

section conj
open F1 F16 F18 F74 CLCHART VIII10A CLHALF CLFOLDOPP FUSSPL

open MILROT N3REC HXP3T95HT PLDIH

open MvPolynomial (eval pderiv)

open Topology Function

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
/-- the text of Proposition 6.6 for the cone `KC` of the map `Φ'`; the action of `W × Dih` on `V_ℂ` exists and is unique, and so does the one on the complex, for both signs of the rotation -/
def Conj {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) : Prop :=
    (∃! AC : MulAction (DG cs (m * χ.order + 2)) (B → ℂ), IsCj cs (m * χ.order + 2) AC) ∧
    (∀ s : Bool, ∃! a : MulAction (DG cs (m * χ.order + 2)) (MILROT.VT χ m), IsDih χ m s a) ∧
    ∀
    (AC : MulAction (DG cs (m * χ.order + 2)) (B → ℂ)), IsCj cs (m * χ.order + 2) AC →
    (∀ g, ∀ z ∈ SETCMP.KC cs χ st m Φ', AC.smul g z ∈ SETCMP.KC cs χ st m Φ') ∧
    (∀ P₀ : MvPolynomial B ℂ, P₀.IsHomogeneous (m * χ.order + 2) → (∀ (w : W) z, eval (LINEZ.gC cs w z) P₀ = eval z P₀) → (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P₀).re) →
      ∃ P : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) P ∧ (∀ z, eval (MILROT.cjv z) P = (starRingEnd ℂ) (eval z P)) ∧ ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) ∧
    ∀ (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P), (∀ z, eval (MILROT.cjv z) P = (starRingEnd ℂ) (eval z P)) → (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) →
      ∀ (s : Bool) (a : MulAction (DG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : IsDih χ m s a),
        letI := a; haveI : N3REC.GInv (DG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
        ∃ f : C(HXP3T95HT.R (MILROT.Kx χ m), hP.Lev), (∀ (g : DG cs (m * χ.order + 2)) t, (f (g • t)).1 = AC.smul g (f t).1) ∧
          ∃ f' : C(hP.Lev, HXP3T95HT.R (MILROT.Kx χ m)), (∀ w i (x y : hP.Lev), y.1 = AC.smul (w, DihedralGroup.r i) x.1 → f' y = ((w, DihedralGroup.r i) : DG cs (m * χ.order + 2)) • f' x) ∧
            (∃ H : C(unitInterval × HXP3T95HT.R (MILROT.Kx χ m), HXP3T95HT.R (MILROT.Kx χ m)), (∀ t, H (0, t) = f' (f t)) ∧ (∀ t, H (1, t) = t) ∧
              ∀ u w i t, H (u, ((w, DihedralGroup.r i) : DG cs (m * χ.order + 2)) • t) = ((w, DihedralGroup.r i) : DG cs (m * χ.order + 2)) • H (u, t)) ∧
            ∃ H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = f (f' x)) ∧ (∀ x, H (1, x) = x) ∧
              ∀ u w i (x y : hP.Lev), y.1 = AC.smul (w, DihedralGroup.r i) x.1 → (H (u, y)).1 = AC.smul (w, DihedralGroup.r i) (H (u, x)).1

theorem conj_of {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') : Conj cs χ st m Φ' :=
  ⟨⟨_, aC_ok (by omega), fun _ h => aC_uq (by omega) h⟩, fun s => ⟨_, aX_ok hM χ hm2 s, fun _ h => aX_uq hM χ hm2 h⟩, fun AC hAC => dihall B W M cs hM χ m hm2 st hst Φ' hH AC hAC⟩
end conj

section planes
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Fr1M Fr1Pl Fr1Q Z3Stage Z3Planes

open scoped ContinuousMap TensorProduct
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

section one
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec
/-- the text of Lemma 7.3 for the cone of the map `Φ'`: each model `E` of `V_ℂ`, each `H` with `dim E_H = 2` -/
def OneZero (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) : Prop :=
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ (H : Subgroup (GD χ m)), ds H = 2 → ∀
    (z : Face (Kp cs χ st m Φ' L H) → EH E H) (hz : ∀ F, z F ∈ F.1) (l : Face (Kp cs χ st m Φ' L H) → EH E H →ₗ[ℂ] ℂ) (hker : ∀ F, LinearMap.ker (l F) = Submodule.span ℂ {z F}) ,
    ∃ _ : Fintype (Face (Kp cs χ st m Φ' L H)), Fintype.card (Face (Kp cs χ st m Φ' L H)) = m * χ.order + 2 ∧ PolF (m * χ.order + 2) (fun x => ∏ F, l F x) ∧
      ∃ θ : EH E H → ℝ, ContinuousOn θ (Kp cs χ st m Φ' L H) ∧
        (∀ x ∈ Kp cs χ st m Φ' L H, ∏ F, l F x ≠ 0 ∧ ∏ F, l F x = (‖∏ F, l F x‖ : ℂ) * Complex.exp ((θ x : ℂ) * Complex.I)) ∧
        ∀ r : ℝ, 0 < r → ∀ x ∈ Kp cs χ st m Φ' L H, θ ((r : ℂ) • x) = θ x

theorem onezero_of {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') : OneZero cs χ st m Φ' :=
  fun E _ _ _ _ _ L hL H hd z hz l hker => lem_onezero hM hm2 hL H hd hst hH z hz l hker
end one

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
/-- the text of Lemma 7.4 for the cone of the map `Φ'` -/
def Special (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) : Prop :=
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ H : Subgroup (GD χ m), Closed E H → dm E H = 2 → ∀ (x : E) (hs : SpL H x),
    (InX cs χ st m Φ' L x → (∀ (f : E → ℂ) [Iv (GD χ m) f], PolF (m * χ.order + 2) f → (∀ y, y ≠ 0 → fderiv ℂ f y ≠ 0) → f x ≠ 0) ∧
      ∃ J : Subgroup (GD χ m), H < J ∧ Closed E J ∧ EH E J = Submodule.span ℂ {x}) ∧
    (¬ InX cs χ st m Φ' L x → ∀ (g : EH E H → ℂ) [Iv (Nq H) g], PolF (m * χ.order + 2) g → g ⟨x, hs.1⟩ = 0)

theorem special_of {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') : Special cs χ st m Φ' :=
  fun E _ _ _ _ _ L hL H hcl hd x hs => lem_special hM hm2 hL hcl hd hst hH hs

/-- the text of Lemma 7.6 for the cone of the map `Φ'` -/
def PlaneStage (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) : Prop :=
    ∀ (A : GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) (_ : IsFull A) [GInv (GD χ m) (KA A)]
      (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ (f : E → ℂ) [Iv (GD χ m) f], PolF (m * χ.order + 2) f → (∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) →
      ∀ H : Subgroup (GD χ m), Closed E H → dm E H = 2 → ∀
    (hO : (∃ x ∈ EH E H, x ≠ 0 ∧ f x = 0 ∧ ¬ SpL H x) ∨
      ∀ x y : E, SpL H x → InX cs χ st m Φ' L x → SpL H y → InX cs χ st m Φ' L y → ∃ g ∈ Subgroup.normalizer (H : Set (GD χ m)), ∃ c : ℂ, c ≠ 0 ∧ g • x = c • y) ,
    StP E (Xc A) (Lv f) H

theorem planestage_of {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') : PlaneStage cs χ st m Φ' :=
  fun A hA _ E _ _ _ _ _ L hL f _ hf nd H cl hd hO => lem_planestage A hA hM hm2 hL hf nd cl hd hst hH hO

/-- the objects over which Lemmas 7.3, 7.4 and 7.6 quantify exist: a unitary model `E` of `V_ℂ`, and the action `A` of the group on the vertices, which keeps the faces -/
def Models (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  (∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : FiniteDimensional ℂ E) (_ : DistribMulAction (GD χ m) E) (_ : UA (GD χ m) E) (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L) ∧
    ∃ A : GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m), IsFull A ∧ GInv (GD χ m) (KA A)

theorem models_of {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) (st : B → B) : Models cs χ st m := by
  obtain ⟨A, hA⟩ := exists_act cs χ m hM (by omega)
  exact ⟨Fr1Oj.model_ex hM χ m, A, hA, ginv A hA hM (by omega)⟩
end planes

section all
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open Z3Flat Z3Per
/-- **6.6, 7.3, 7.4 and 7.6 for the period map of Theorem 3.5.** Hand proof and fidelity: the head of the file. -/
theorem stages {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) :
    ∃ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
      -- there is a period map
      (∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsPeriodMap cs χ st m R Ψ) ∧ Models cs χ st m ∧
      -- and for EVERY period map `Ψ` the four statements hold for the period cone `Ψ(C_1)` without `0`
      ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsPeriodMap cs χ st m R Ψ →
        Conj cs χ st m Ψ.symm ∧ OneZero cs χ st m Ψ.symm ∧ Special cs χ st m Ψ.symm ∧ PlaneStage cs χ st m Ψ.symm := by
  obtain ⟨st, hst, -⟩ := PeriodExistence.star_unique hM χ
  refine ⟨st, hst, period_exists hM χ hm2 hst, models_of hM χ hm2 st, fun R Ψ h => ?_⟩
  have hH := h.2.1
  exact ⟨conj_of hM χ hm2 hst hH, onezero_of hM χ hm2 hst hH, special_of hM χ hm2 hst hH, planestage_of hM χ hm2 hst hH⟩
end all
end MilnorFibres.PeriodStages
end
#print axioms MilnorFibres.PeriodStages.stages
