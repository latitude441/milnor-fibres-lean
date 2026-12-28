/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.ProjectiveComplement
import MilnorFibres.ShortProofs.PuncturedSurface
import MilnorFibres.ShortProofs.RankTwoQuotient
import Mathlib.Topology.Algebra.Projectivization

/-!
# Remark 9.1: the quotient of the Milnor fibre by the rotation

PRINTED TEXT (Remark 9.1, second part). "We can also divide by $\mu_D$. The map $x\mapsto\C x$ induces a homeomorphism of $\{Q=1\}/\mu_D$ onto the complement of the hypersurface $\{Q=0\}$ in $\PP(\VC)$. Indeed, if $Q(z)\ne0$, then $Q(tz)=1$ for exactly $D$ numbers $t$, which form an orbit of $\mu_D$, and near each $z$ we can choose $t$ as a continuous function of $z$. So by Theorem 1.1, for $m\ge2$ and each good form $Q$, the quotient of $|\CPF^{(m)}(W)|$ by the group that the rotation $R$ generates is $W$-homotopy equivalent to this complement. Example 1.3 shows this for $\mathfrak S_3$ and $m=2$, where the hypersurface consists of $8$ points of the sphere."

HAND PROOF.
1. `Q(tz) = t^D Q(z)`. For `Q(z) ≠ 0` the equation `t^D = 1/Q(z)` has exactly `D` solutions, and the quotient of two of them is a `D`-th root of unity. Near `z0` the number `t(z) = t0 (Q(z0)/Q(z))^{1/D}` with the principal root is a continuous solution, where `t0` is a solution at `z0`.
2. The map `[x] ↦ ℂx` of `{Q = 1}/μ_D` is well defined, continuous, onto (step 1) and injective (step 1), and its inverse is continuous by the continuous choice of `t`. So it is a homeomorphism onto the space of the lines `ℂz` with `Q(z) ≠ 0`, with the quotient topology of `{Q ≠ 0}`. The projection `z ↦ ℂz` of the nonzero vectors on the projective space is open, and `{Q ≠ 0}` is open. So this quotient topology is the topology as a subspace of the projective space.
3. The homeomorphism commutes with `W`. The equivalence of Theorem 1.1 is compatible with the orbits of `μ_D`, so it induces a `W`-homotopy equivalence of the quotients.
4. For `S_3` and `m = 2` we have `h = 3` and `D = 8`. In two variables a good form of degree 8 is a product of 8 linear forms that are pairwise not proportional, so it has 8 zeros in the projective line. Part 3 is the equivalence.

FIDELITY STATEMENT.
`V_ℂ = B → ℂ` in the basis of the simple roots; `IsGood cs D Q`: `Q` is a good form of degree `D`; `hQ.Lev` is `{Q = 1}`; `QM cs D X` is the orbit space `X/μ_D` with the quotient topology. `Cpl Q` is the complement of the hypersurface `{Q = 0}` in Mathlib's projective space `ℙ ℂ (B → ℂ)`, with the topology of a subspace.
`rotation_quotient`: (1) there is a homeomorphism of `{Q = 1}/μ_D` onto `Cpl Q` that maps the class of `x` to the line `ℂx`; (2) for `Q(z) ≠ 0` the equation `Q(tz) = 1` has exactly `D` solutions `t`, and they are the `ζt₀`, `ζ^D = 1`, for each solution `t₀`; (3) near each `z₀` with `Q(z₀) ≠ 0` there is a solution `t = τ(z)` that is continuous in `z`.
`complement_equivalence`: `W` irreducible, `m ≥ 2`, `Q` any good form of degree `D = mh + 2`, `b` one of the two directions of the rotation. The quotient of the complex by `μ_D`, whose generator `e^{2πi/D}` acts as `R` or `R⁻¹`, is `W`-homotopy equivalent to `Cpl Q`, where `w` maps the line `ℂz` to `ℂ(wz)`.
`example_s3`: for each Coxeter system of type `A_2` and `m = 2`: `h = 3`, `D = 8`, and for each good form `Q` of degree `D` the hypersurface `{Q = 0}` in the projective line `ℙ(V_ℂ)` has exactly 8 points and the quotient of the complex is `W`-homotopy equivalent to its complement. That the projective line is the sphere `ℂ ∪ {∞}` by the ratio of the coordinates is `RankTwoQuotient.quotient_picture`.
No cited theorem.
Reader verdicts:
- `PROJQ.rotation_quotient`: STRONGER, Remark 9.1, the quotient by the rotation: The homeomorphism onto the subspace {Q not 0} of the projective space, exactly D solutions in one mu_D orbit, and the continuous local choice; also for reducible W and every degree D not 0.
- `PROJQ.complement_equivalence`: SAME, Remark 9.1, the quotient of the complex: The W-homotopy equivalence with the complement for m >= 2, each good form and both signs of the rotation.
- `PROJQ.example_s3`: SAME, Remark 9.1, the example of S_3: h = 3, D = 8, exactly 8 points, and the equivalence, for each good form of degree 8.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PROJQ
open F1 F16
open MvPolynomial (eval)
open Topology Filter
open N3REC HXP3T95HT MILROT
open scoped LinearAlgebra.Projectivization

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ}

/-- the complement of the hypersurface `{Q = 0}` in the projective space of `V_ℂ`, with the topology of a subspace -/
abbrev Cpl (Q : MvPolynomial B ℂ) : Type := {l : ℙ ℂ (B → ℂ) // eval l.rep Q ≠ 0}

section Hom
variable {Q : MvPolynomial B ℂ} (hQ : IsGood cs D Q)
include hQ

theorem rep_iff {z : B → ℂ} (hz : z ≠ 0) : eval (Projectivization.mk ℂ z hz).rep Q ≠ 0 ↔ eval z Q ≠ 0 := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
  rw [← hu, show u • z = (u : ℂ) • z from rfl, ev_smul hQ, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨pow_ne_zero _ u.ne_zero, h⟩⟩

theorem ne_of (hD : D ≠ 0) {z : B → ℂ} (h : eval z Q ≠ 0) : z ≠ 0 := by
  rintro rfl
  have := ev_smul hQ 0 (0 : B → ℂ)
  rw [zero_smul, zero_pow hD, zero_mul] at this
  exact h this

/-- the line of a point -/
def ln (hD : D ≠ 0) (z : NZ Q) : Cpl Q := ⟨Projectivization.mk ℂ z.1 (ne_of hQ hD z.2), (rep_iff hQ _).2 z.2⟩

theorem ln_cont (hD : D ≠ 0) : Continuous (ln hQ hD) :=
  (Projectivization.continuous_mk continuous_subtype_val fun z : NZ Q => ne_of hQ hD z.2).subtype_mk _

theorem ln_open (hD : D ≠ 0) : IsOpenMap (ln hQ hD) := by
  intro U hU
  have h1 : IsOpen (Subtype.val '' U : Set (B → ℂ)) := (isOpen_ne_fun (MvPolynomial.continuous_eval Q) continuous_const).isOpenMap_subtype_val _ hU
  have h2 := Projectivization.isOpenMap_mk' (K := ℂ) _ (h1.preimage (continuous_subtype_val (p := fun v : B → ℂ => v ≠ 0)))
  have h3 : ln hQ hD '' U = Subtype.val ⁻¹' (Projectivization.mk' ℂ '' ((↑) ⁻¹' (Subtype.val '' U) : Set {v : B → ℂ // v ≠ 0})) := by
    ext l
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z.1, ne_of hQ hD z.2⟩, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨z, hz, h⟩, e⟩
      refine ⟨z, hz, Subtype.ext ?_⟩
      rw [← e]
      show Projectivization.mk ℂ z.1 _ = Projectivization.mk ℂ v.1 v.2
      congr 1
  rw [h3]
  exact h2.preimage continuous_subtype_val

/-- the lines with the quotient topology are a subspace of the projective space -/
theorem lines_homeo (hD : D ≠ 0) : ∃ E : PC Q ≃ₜ Cpl Q, ∀ z : NZ Q, E (Quot.mk _ z) = ln hQ hD z := by
  let F : PC Q → Cpl Q := Quot.lift (ln hQ hD) (by
    rintro x y ⟨t, ht, h⟩
    exact Subtype.ext ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨t⁻¹, by rw [← h, smul_smul, inv_mul_cancel₀ ht, one_smul]⟩))
  have h1 : Continuous F := continuous_quot_lift _ (ln_cont hQ hD)
  have h2 : IsOpenMap F := fun U hU => by
    have : F '' U = ln hQ hD '' (Quot.mk _ ⁻¹' U) := by
      ext l; constructor
      · rintro ⟨⟨x⟩, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨Quot.mk _ x, hx, rfl⟩
    rw [this]; exact ln_open hQ hD _ (hU.preimage continuous_quot_mk)
  have h3 : Function.Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x⟩ ⟨y⟩ h
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 (congrArg Subtype.val h)
      refine (Quot.sound ⟨t, ?_, ht⟩).symm
      rintro rfl
      exact ne_of hQ hD x.2 (by rw [← ht, zero_smul])
    · rintro ⟨l, hl⟩
      exact ⟨Quot.mk _ ⟨l.rep, hl⟩, Subtype.ext l.mk_rep⟩
  exact ⟨IsHomeomorph.homeomorph F ⟨h1, h2, h3⟩, fun z => rfl⟩

/-- **The quotient of the Milnor fibre by the rotation.** Hand proof and fidelity: the head of the file. -/
theorem rotation_quotient (hD : D ≠ 0) :
    (∃ E : QM cs D hQ.Lev ≃ₜ Cpl Q, ∀ x : hQ.Lev, ∃ h0 : x.1 ≠ 0, (E (Quot.mk _ x)).1 = Projectivization.mk ℂ x.1 h0) ∧
    (∀ z : B → ℂ, eval z Q ≠ 0 → {t : ℂ | eval (t • z) Q = 1}.ncard = D ∧
      ∀ t₀ : ℂ, eval (t₀ • z) Q = 1 → {t : ℂ | eval (t • z) Q = 1} = {t | ∃ ζ : ℂ, ζ ^ D = 1 ∧ t = ζ * t₀}) ∧
    ∀ z₀ : B → ℂ, eval z₀ Q ≠ 0 → ∃ τ : (B → ℂ) → ℂ, ∀ᶠ z in 𝓝 z₀, ContinuousAt τ z ∧ eval (τ z • z) Q = 1 := by
  refine ⟨?_, fun z hz => ⟨?_, fun t₀ h0 => ?_⟩, fun z₀ hz => ?_⟩
  · obtain ⟨E1, h1⟩ := homeo hQ hD
    obtain ⟨E2, h2⟩ := lines_homeo hQ hD
    refine ⟨E1.trans E2, fun x => ?_⟩
    obtain ⟨h, e⟩ := h1 x
    refine ⟨ne_of hQ hD h, ?_⟩
    show (E2 (E1 _)).1 = _
    rw [e, h2]; rfl
  · have h1 := MilnorFibres.RankTwoQuotient.root_card (Nat.pos_of_ne_zero hD) hz
    rw [← h1]
    congr 1; ext t
    show eval (t • z) Q = 1 ↔ _
    rw [ev_smul hQ, mul_comm]; rfl
  · have k0 := h0
    rw [ev_smul hQ] at k0
    have ht : t₀ ≠ 0 := by rintro rfl; rw [zero_pow hD, zero_mul] at k0; exact zero_ne_one k0
    ext t
    show eval (t • z) Q = 1 ↔ _
    rw [ev_smul hQ]
    constructor
    · intro h
      refine ⟨t / t₀, ?_, (div_mul_cancel₀ _ ht).symm⟩
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ ht)]
      exact mul_right_cancel₀ hz (h.trans k0.symm)
    · rintro ⟨ζ, h, rfl⟩
      rw [mul_pow, h, one_mul]; exact k0
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (eval z₀ Q)⁻¹ (Nat.pos_of_ne_zero hD)
    have cQ : Continuous fun z => eval z Q := MvPolynomial.continuous_eval Q
    refine ⟨fun z => t * (eval z₀ Q / eval z Q) ^ ((D : ℂ)⁻¹), ?_⟩
    have c0 : ContinuousAt (fun z => eval z₀ Q / eval z Q) z₀ := continuousAt_const.div cQ.continuousAt hz
    have h1 : ∀ᶠ z in 𝓝 z₀, eval z₀ Q / eval z Q ∈ Complex.slitPlane :=
      c0.eventually (Complex.isOpen_slitPlane.mem_nhds (by show eval z₀ Q / eval z₀ Q ∈ _; rw [div_self hz]; exact Complex.one_mem_slitPlane))
    filter_upwards [h1, cQ.continuousAt.eventually_ne hz] with z h2 h3
    refine ⟨continuousAt_const.mul ((continuousAt_const.div cQ.continuousAt h3).cpow continuousAt_const h2), ?_⟩
    rw [ev_smul hQ, mul_pow, Complex.cpow_nat_inv_pow _ hD, ht, mul_assoc, div_mul_cancel₀ _ h3, inv_mul_cancel₀ hz]

/-- `W` acts on the complement: `w` maps the line `ℂz` to the line `ℂ(wz)` -/
theorem act_ex (hD : D ≠ 0) : ∃ a : MulAction W (Cpl Q), ∀ (w : W) (z : NZ Q), a.smul w (ln hQ hD z) = ln hQ hD ⟨LINEZ.gC cs w z.1, by rw [ev_W hQ]; exact z.2⟩ := by
  obtain ⟨E, hE⟩ := lines_homeo hQ hD
  letI := pAct hQ
  let a : MulAction W (Cpl Q) :=
    { smul := fun w l => E (w • E.symm l)
      one_smul := fun l => by show E ((1 : W) • E.symm l) = l; rw [one_smul, E.apply_symm_apply]
      mul_smul := fun w w' l => by show E ((w * w') • E.symm l) = E (w • E.symm (E (w' • E.symm l))); rw [E.symm_apply_apply, mul_smul] }
  refine ⟨a, fun w z => ?_⟩
  show E (w • E.symm (ln hQ hD z)) = _
  rw [← hE, E.symm_apply_apply, ← hE]; rfl
end Hom

/-- **The quotient of the complex by the rotation is `W`-homotopy equivalent to the complement in the projective space.** -/
theorem complement_equivalence (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q) (b : Bool) :
    ∃ (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (hr : IsRot χ m b a) (aP : MulAction W (Cpl Q)),
      letI := a; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨hr.inv⟩
      letI := aP
      (∀ (w : W) (z : B → ℂ) (h0 : z ≠ 0) (h : eval (Projectivization.mk ℂ z h0).rep Q ≠ 0),
        ∃ h1 : LINEZ.gC cs w z ≠ 0, (w • (⟨Projectivization.mk ℂ z h0, h⟩ : Cpl Q)).1 = Projectivization.mk ℂ (LINEZ.gC cs w z) h1) ∧
      GEquiv W (QM cs (m * χ.order + 2) (R (Kx χ m))) (Cpl Q) := by
  have hD : m * χ.order + 2 ≠ 0 := by omega
  obtain ⟨a, hr, h1, h2⟩ := projective_complement hM χ hm Q hQ b
  obtain ⟨aP, h3⟩ := act_ex hQ hD
  obtain ⟨E, hE⟩ := lines_homeo hQ hD
  refine ⟨a, hr, aP, ?_⟩
  letI := a; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨hr.inv⟩
  letI := aP
  refine ⟨fun w z h0 h => ?_, ?_⟩
  · have hz := (rep_iff hQ h0).1 h
    have h4 : eval (LINEZ.gC cs w z) Q ≠ 0 := by rw [ev_W hQ]; exact hz
    exact ⟨ne_of hQ hD h4, congrArg Subtype.val (h3 w ⟨z, hz⟩)⟩
  · letI := pAct hQ
    refine trans_homeo h2 E fun w y => ?_
    obtain ⟨z⟩ := y
    obtain ⟨h5, h6⟩ := h1 w z
    refine (congrArg E h6).trans ?_
    rw [hE]
    refine Eq.trans ?_ (congrArg (fun l => w • l) (hE z)).symm
    exact (h3 w z).symm

/-- **Example: `S_3` and `m = 2`.** The hypersurface has 8 points. -/
theorem example_s3 (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B} (hB : ∀ i, i = a ∨ i = b) (hab : a ≠ b) (h3 : M a b = 3) :
    χ.order = 3 ∧ 2 * χ.order + 2 = 8 ∧ ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (2 * χ.order + 2) Q),
      {l : ℙ ℂ (B → ℂ) | eval l.rep Q = 0}.ncard = 8 ∧
      ∀ s : Bool, ∃ (a : MulAction (GG cs (2 * χ.order + 2)) (VT χ 2)) (hr : IsRot χ 2 s a) (aP : MulAction W (Cpl Q)),
        letI := a; haveI : GInv (GG cs (2 * χ.order + 2)) (Kx χ 2) := ⟨hr.inv⟩
        letI := aP
        (∀ (w : W) (z : B → ℂ) (h0 : z ≠ 0) (h : eval (Projectivization.mk ℂ z h0).rep Q ≠ 0),
          ∃ h1 : LINEZ.gC cs w z ≠ 0, (w • (⟨Projectivization.mk ℂ z h0, h⟩ : Cpl Q)).1 = Projectivization.mk ℂ (LINEZ.gC cs w z) h1) ∧
        GEquiv W (QM cs (2 * χ.order + 2) (R (Kx χ 2))) (Cpl Q) := by
  have ho := MilnorFibres.RankTwoForm.a2_order cs χ hB h3
  have hM := MilnorFibres.RankTwoForm.a2_irr hB h3
  have hD : 2 * χ.order + 2 = 8 := by rw [ho]
  refine ⟨ho, hD, fun Q hQ => ⟨?_, fun s => complement_equivalence hM χ le_rfl Q hQ s⟩⟩
  have hQ8 : IsGood cs 8 Q := hD ▸ hQ
  let nd := MilnorFibres.PuncturedSurface.nd hB hab
  have h8 := ((MilnorFibres.PuncturedSurface.surface cs χ hB hab h3).2 Q hQ8).2.2.2.2.2.1
  let e : (B → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ nd.symm
  have he : ∀ z, eval (e z) (MvPolynomial.rename nd Q) = eval z Q := fun z => by
    rw [MvPolynomial.eval_rename]; congr 2; funext i
    show z (nd.symm (nd i)) = z i
    rw [Equiv.symm_apply_apply]
  have hP : ∀ (t : ℂ) (z : Fin 2 → ℂ), eval (t • z) (MvPolynomial.rename nd Q) = t ^ 8 * eval z (MvPolynomial.rename nd Q) :=
    SETCMP.eval_smul hQ8.hom.rename_isHomogeneous
  rw [← h8]
  have h9 : MilnorFibres.RankTwoForm.zeros (MvPolynomial.rename nd Q) = Projectivization.map e.toLinearMap e.injective '' {l : ℙ ℂ (B → ℂ) | eval l.rep Q = 0} := by
    have key : ∀ l : ℙ ℂ (B → ℂ), eval (Projectivization.map e.toLinearMap e.injective l).rep (MvPolynomial.rename nd Q) = 0 ↔ eval l.rep Q = 0 := fun l => by
      have h : Projectivization.map e.toLinearMap e.injective l = Projectivization.mk ℂ (e l.rep) (by simpa using l.rep_nonzero) := by
        conv_lhs => rw [← l.mk_rep]
        rfl
      rw [h]
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (e l.rep) (by simpa using l.rep_nonzero)
      rw [← hu, show u • e l.rep = (u : ℂ) • e l.rep from rfl, hP, he, mul_eq_zero]
      exact ⟨fun h => h.resolve_left (pow_ne_zero _ u.ne_zero), Or.inr⟩
    ext l
    constructor
    · intro hl
      have h1 : Projectivization.map e.toLinearMap e.injective (Projectivization.mk ℂ (e.symm l.rep) (by simpa using l.rep_nonzero)) = l := by
        conv_rhs => rw [← l.mk_rep]
        rw [Projectivization.map_mk]
        congr 1; exact e.apply_symm_apply _
      refine ⟨_, ?_, h1⟩
      refine (key _).1 ?_
      rw [h1]; exact hl
    · rintro ⟨l, hl, rfl⟩; exact (key l).2 hl
  rw [h9, Set.ncard_image_of_injective _ (Projectivization.map_injective e.toLinearMap e.injective)]
end PROJQ
end
#print axioms PROJQ.homeo
#print axioms PROJQ.rotation_quotient
#print axioms PROJQ.complement_equivalence
#print axioms PROJQ.example_s3
