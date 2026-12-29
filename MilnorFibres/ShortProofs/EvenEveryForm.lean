/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.Criterion
import Library.MilnorSteps.EvenPeriodRetraction
import Library.MilnorTools.PlanQmap

/-!
# Even levels: the Milnor fibre of every good form retracts onto a copy of the complex

SOURCE. The paper on cluster parking complexes and Milnor fibres of reflection groups, abstract: "At even levels for all groups ... each such fibre retracts equivariantly onto a copy of the complex", and the paragraph
of the introduction after Theorem 1.2: "Let `Q` be any good form, and let `m` be even ... Then the fibre `{Q=1}` contains a closed `W × μ_D`-stable subset that is `W × μ_D`-homeomorphic to `|CPF^(m)(W)|` and is a strong
deformation retract of the fibre by a homotopy that commutes with `W × μ_D`."

HAND PROOF. Let `m > 0` be even, so `m ≥ 2`.
1. The period map `Ψ` of Theorem 3.5 exists (`Z3Per.thm_period`), and the polynomial flat map `q` of Proposition 6.1 exists (`EV6Q.unitProof_QMAP`, `EVMIL.q_ex`).
2. By Theorem 6.2 (`Z3EvPer.even_period`) the form `P = ⟨q,q⟩` is good of degree `D = mh + 2`, and `P` is real and positive on the period cone.
3. So `P` is the form `P_0` that Theorem 4.1 needs, and a good form exists, namely `P`. Part (4) of Theorem 4.1 (`criterion_new`) gives for every good form `Q` and both signs an action of `W × μ_D` on the vertices with
the rule `IsRot`, a closed equivariant embedding `j` of the realization into `{Q = 1}`, and a homotopy through equivariant maps that is fixed on the image of `j` and ends in the image.
4. The rule `IsRot` determines the action (`rot_unique`), so the conclusion holds for each action with this rule. The set `A` is the image of `j`; it is `W × μ_D`-stable because `j` is equivariant.

FIDELITY. What the theorem says: `W` is any finite irreducible Coxeter group, `χ` any two-colouring, `m` any even number with `m > 0`, `D = m · χ.order + 2` with `χ.order` the Coxeter number. A good form of degree `D` exists. For each good
form `Q` of degree `D` and each sign `s` there is exactly one action of `W × μ_D` on the vertices of `CPF^(m)(W)` in which `W` acts as on the complex and `exp(2πi/D)` acts as the rotation `R` (`s = true`) or `R⁻¹` (`s = false`). For this action
there are a closed `W × μ_D`-stable set `A` in `hQ.Lev = {Q = 1}`, a homeomorphism `e` from the realization `|CPF^(m)(W)|` onto `A` that commutes with `W × μ_D`, and a continuous homotopy `H` on `{Q = 1}` from the identity to a map with values in `A`,
which fixes each point of `A` at all times and commutes with `W × μ_D`. No hypothesis is added and no published theorem is assumed.
What it does not say: that the homotopy commutes with complex conjugation (the paper does not claim it), a formula for `H` or `A`, and anything on odd levels.
-/
set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace MilnorFibres.EvenEveryForm
open F1 F16 F18 F74 CLCHART VIII10A CLHALF CLFOLDOPP FUSSPL
open MILROT N3REC MilnorFibres.StrongRetraction MilnorFibres.Criterion
open MvPolynomial (eval)
open Topology
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

section Rot
variable {cs : CoxeterSystem M W}
theorem act_pow {G Y : Type} [Group G] (a a' : MulAction G Y) (x : G) (h : ∀ v, a.smul x v = a'.smul x v) : ∀ (k : ℕ) v, a.smul (x ^ k) v = a'.smul (x ^ k) v := fun k => by
  induction k with
  | zero => intro v; rw [pow_zero]; exact (a.one_smul v).trans (a'.one_smul v).symm
  | succ k ih =>
    intro v; rw [pow_succ]
    exact (a.mul_smul _ _ v).trans ((congrArg (a.smul _) (h v)).trans ((ih _).trans (a'.mul_smul _ _ v).symm))

/-- the clauses of `IsRot` fix the action (the library has the same theorem, `MILROT.IsRot.unique`) -/
theorem rot_unique (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {s : Bool} {a a' : MulAction (GG cs (m * χ.order + 2)) (VT χ m)} (h : IsRot χ m s a) (h' : IsRot χ m s a') (g : GG cs (m * χ.order + 2)) (v : VT χ m) :
    a.smul g v = a'.smul g v := by
  have hD : m * χ.order + 2 ≠ 0 := by omega
  haveI : NeZero (m * χ.order + 2) := ⟨hD⟩
  have hp := Complex.isPrimitiveRoot_exp (m * χ.order + 2) hD
  let z0 : rootsOfUnity (m * χ.order + 2) ℂ := hp.toRootsOfUnity
  have hz0 : ((z0 : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ)) := rfl
  let g0 : GG cs (m * χ.order + 2) := ((1 : W), z0⁻¹)
  have hR0 : ∀ v : VT χ m, vv (mvx hM χ hm2 g0 v) = R3EVEN.fuR χ m (vv v) := fun v => mvx_R hM χ hm2 g0 v rfl (by
    change (((z0⁻¹ : rootsOfUnity _ ℂ) : ℂˣ) : ℂ)⁻¹ = _
    rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, inv_inv, hz0])
  have hR : ∀ v v' : VT χ m, R3EVEN.fuR χ m (vv v) = R3EVEN.fuR χ m (vv v') → v = v' := fun v v' e => by
    letI := vtA hM χ hm2
    have h1 : mvx hM χ hm2 g0 v = mvx hM χ hm2 g0 v' := vv_inj (by rw [hR0, hR0, e])
    exact MulAction.injective (α := GG cs (m * χ.order + 2)) (β := VT χ m) g0 h1
  let z1 : GG cs (m * χ.order + 2) := ((1 : W), z0)
  have k1 : ∀ v, a.smul z1 v = a'.smul z1 v := fun v => by
    have h1 := h.R z1 v rfl hz0
    have h2 := h'.R z1 v rfl hz0
    cases s with
    | true => exact vv_inj ((if_pos rfl ▸ h1).trans (if_pos rfl ▸ h2).symm)
    | false => exact hR _ _ (h1.trans h2.symm)
  have k2 := act_pow a a' z1 k1
  obtain ⟨k, -, hk⟩ := hp.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).1 g.2.2)
  have hz : ∀ k : ℕ, z1 ^ k = ((1 : W), z0 ^ k) := fun k => by
    induction k with
    | zero => exact (pow_zero z1).trans (Prod.ext rfl (pow_zero z0).symm)
    | succ k ih => rw [pow_succ, pow_succ, ih]; exact Prod.ext (one_mul _) rfl
  let g1 : GG cs (m * χ.order + 2) := (g.1, 1)
  have hg : g = g1 * z1 ^ k := by
    rw [hz]
    refine Prod.ext (mul_one _).symm ?_
    refine Eq.trans ?_ (one_mul (z0 ^ k)).symm
    refine Subtype.ext (Units.ext ?_)
    rw [← hk]; rfl
  rw [hg]
  refine (a.mul_smul _ _ v).trans (Eq.trans ?_ (a'.mul_smul _ _ v).symm)
  refine (congrArg (a.smul _) (k2 k v)).trans ?_
  exact vv_inj ((h.W _ _ rfl).trans (h'.W _ _ rfl).symm)
end Rot

/-- the rule `IsRot` determines the action -/
theorem rot_ext {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {s : Bool} {a a' : MulAction (GG cs (m * χ.order + 2)) (VT χ m)}
    (h : IsRot χ m s a) (h' : IsRot χ m s a') : a = a' :=
  MulAction.ext (funext fun g => funext fun v => rot_unique hM χ hm2 h h' g v)

/-- step 3 of the hand proof -/
theorem even_core (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 0 < m) (he : Even m) :
    (∃ Q : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) Q) ∧
    ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q) (s : Bool),
      ∃ (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (h : IsRot χ m s a), CpfCore χ m a h.inv hQ.Lev := by
  have hm2 : 2 ≤ m := by obtain ⟨k, rfl⟩ := he; omega
  obtain ⟨st, hst, R, Ψ, -, hP, -⟩ := Z3Per.thm_period (m := m) hM χ hm2
  obtain ⟨Q₀, hQ₀⟩ := EV6Q.unitProof_QMAP B W M cs hM χ m (by omega) he
  obtain ⟨q, -, rfl⟩ := EVMIL.q_ex hQ₀
  obtain ⟨hg, -, hpos, -⟩ := Z3EvPer.even_period χ hM hm2 hst he hP hQ₀
  exact ⟨⟨_, hg⟩, (criterion_new hM χ hm2 hst hP.hol hg.hom hg.inv (fun z hz => (hpos z hz).2) ⟨_, hg⟩).2.2.2⟩

/-- **Even levels, every good form.** Hand proof and fidelity: the head of the file. -/
theorem even_every_form (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 0 < m) (he : Even m) :
    (∃ Q : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) Q) ∧
    ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q) (s : Bool),
      (∃! a : MulAction (GG cs (m * χ.order + 2)) (VT χ m), IsRot χ m s a) ∧
      ∀ (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (h : IsRot χ m s a),
        letI := a
        haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨h.inv⟩
        ∃ A : Set hQ.Lev, IsClosed A ∧ (∀ (g : GG cs (m * χ.order + 2)), ∀ y ∈ A, g • y ∈ A) ∧
          (∃ e : HXP3T95HT.R (Kx χ m) ≃ₜ A, ∀ (g : GG cs (m * χ.order + 2)) t, (e (g • t) : hQ.Lev) = g • (e t : hQ.Lev)) ∧
          ∃ H : C(unitInterval × hQ.Lev, hQ.Lev), (∀ y, H (0, y) = y) ∧ (∀ y, H (1, y) ∈ A) ∧ (∀ t, ∀ y ∈ A, H (t, y) = y) ∧
            ∀ (g : GG cs (m * χ.order + 2)) t y, H (t, g • y) = g • H (t, y) := by
  have hm2 : 2 ≤ m := by obtain ⟨k, rfl⟩ := he; omega
  obtain ⟨h0, h1⟩ := even_core cs hM χ m hm he
  refine ⟨h0, fun Q hQ s => ?_⟩
  obtain ⟨a₀, r₀, hc⟩ := h1 Q hQ s
  refine ⟨⟨a₀, r₀, fun a' h' => rot_ext hM χ hm2 h' r₀⟩, fun a h => ?_⟩
  obtain rfl := rot_ext hM χ hm2 h r₀
  letI := a
  haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨h.inv⟩
  obtain ⟨j, j1, j2, σ, s1, H, k0, k1, k2, k3⟩ := hc
  refine ⟨Set.range j, j1.isClosed_range, ?_, ⟨j1.isEmbedding.toHomeomorph, fun g t => j2 g t⟩, H, k0, fun y => by rw [k1]; exact s1 y, k2, k3⟩
  rintro g _ ⟨t, rfl⟩
  exact ⟨g • t, j2 g t⟩
end MilnorFibres.EvenEveryForm
end
#print axioms MilnorFibres.EvenEveryForm.even_every_form
