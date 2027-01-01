/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.MainLevels

@[expose] public section

/-!
# The quotient by the rotation

PRINTED TEXT (Remark 9.1, second part). "We can also divide by $\mu_D$. The map $x\mapsto\C x$ induces a homeomorphism of $\{Q=1\}/\mu_D$ onto the complement of the hypersurface $\{Q=0\}$ in $\PP(\VC)$. Indeed, if $Q(z)\ne0$, then $Q(tz)=1$ for exactly $D$ numbers $t$, which form an orbit of $\mu_D$, and near each $z$ we can choose $t$ as a continuous function of $z$. So by Theorem 1.1, for $m\ge2$ and each good form $Q$, the quotient of $|\CPF^{(m)}(W)|$ by the group that the rotation $R$ generates is $W$-homotopy equivalent to this complement."

STATEMENT. Let `W` be a finite irreducible real reflection group, `m >= 2`, `D = m h + 2`, `Q` a good form of degree `D`, and let `R` be the rotation of the complex `CPF^(m)(W)`. The quotient of `|CPF^(m)(W)|` by the group that `R` generates is `W`-homotopy equivalent to the complement of the hypersurface `Q = 0` in the projective space of `V_C`.

HAND PROOF

1. By Theorem 1.1 `|CPF^(m)(W)|` and `{Q = 1}` are `W x mu_D`-homotopy equivalent, where `e^{2 pi i/D}` acts as `R` (or as its inverse). The two maps and the two homotopies are compatible with the orbits of `mu_D`. For a homotopy `H` this uses that `X x [0,1] -> (X/mu_D) x [0,1]` is a quotient map, as `[0,1]` is locally compact. So the quotients by `mu_D` are homotopy equivalent, and as `W` and `mu_D` commute, the maps and the homotopies on the quotients commute with `W`.
2. The map `{Q = 1}/mu_D -> {C z : Q(z) != 0}`, `[x] -> C x`, is well defined and continuous. It is onto: for `Q(z) != 0` take `t` with `t^D = 1/Q(z)`; then `Q(t z) = 1`. It is injective: if `Q(x) = Q(y) = 1` and `y = t x`, then `t^D = 1`. The inverse is continuous: near a point `z0` the number `t(z) = t(z0) (Q(z0)/Q(z))^{1/D}` with the principal root is continuous, and the inverse maps `C z` to the class of `t(z) z`.

WHAT LEAN STATES (`projective_complement`)

For an irreducible finite Coxeter system with a bicolouring, `m >= 2`, a good form `Q` of degree `D = m h + 2` and each of the two signs `b`: there is the action `a` of `W x mu_D` on the vertices of the complex in which `e^{2 pi i/D}` acts by the rotation or by its inverse (`IsRot`), and `|Delta|/mu_D` (`QM`, orbits of `1 x mu_D`, quotient topology) is `W`-homotopy equivalent to `PC Q`. Here `PC Q` is the space of the lines `C z` with `Q(z) != 0` with the quotient topology, and `w` in `W` maps `C z` to `C (w z)`; this formula is a part of the statement. The quotient topology on the set of these lines is the topology of an open subset of the projective space, because the set of the `z` with `Q(z) != 0` is open and stable under scalars.

DIFFERENCES. The homeomorphism of `{Q = 1}/mu_D` with the complement is step 2 of the hand proof and not a part of this statement. `mu_D` acts on the complex through the group that `R` generates.

AI reader verdict:
- `PROJQ.projective_complement`: WEAKER, Remark 9.1, the quotient by the rotation: Missing: {Q=1}/mu_D is homeomorphic to the complement by x -> Cx; exactly D numbers t with Q(tz)=1, one mu_D-orbit; the example of S_3. Given in full: the W-homotopy equivalence of |CPF^(m)|/<R> with the complement, m >= 2, each good Q.
The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
noncomputable section
namespace PROJQ
open F1 F16
open MvPolynomial (eval)
open Topology Filter
open N3REC HXP3T95HT MILROT

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ}

/-! ### the quotient of a space by `μ_D` -/
/-- the element `(1, ζ)` -/
def mu (cs : CoxeterSystem M W) (ζ : rootsOfUnity D ℂ) : GG cs D := ((1 : W), ζ)
theorem mu_comm (ζ : rootsOfUnity D ℂ) {g : GG cs D} : mu cs ζ * g = g * mu cs ζ := Prod.ext (by show 1 * g.1 = g.1 * 1; rw [one_mul, mul_one]) (mul_comm ζ g.2)
variable (cs D) in
/-- the space `X/μ_D` with the quotient topology, for a space `X` with an action of `W × μ_D` -/
abbrev QM (X : Type) [MulAction (GG cs D) X] : Type := Quot fun x y : X => ∃ ζ : rootsOfUnity D ℂ, mu cs ζ • x = y
/-- the element `(w, 1)` -/
def wo (cs : CoxeterSystem M W) (D : ℕ) (w : W) : GG cs D := (w, (1 : rootsOfUnity D ℂ))
/-- `W` acts on `X/μ_D` by `w [x] = [(w, 1) x]` -/
instance wAct (X : Type) [MulAction (GG cs D) X] : MulAction W (QM cs D X) where
  smul w := Quot.lift (fun x => Quot.mk _ (wo cs D w • x)) (by rintro x y ⟨ζ, rfl⟩; exact Quot.sound ⟨ζ, by rw [← mul_smul, ← mul_smul, mu_comm]⟩)
  one_smul := by rintro ⟨x⟩; exact congrArg _ (one_smul (GG cs D) x)
  mul_smul w w' := by
    rintro ⟨x⟩
    refine congrArg (Quot.mk _) ?_
    rw [← mul_smul]; congr 1
    exact Prod.ext rfl (one_mul (1 : rootsOfUnity D ℂ)).symm

/-- an equivariant map on the quotients -/
def pm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction (GG cs D) X] [MulAction (GG cs D) Y] (f : C(X, Y)) (hf : Eqv (GG cs D) f) : C(QM cs D X, QM cs D Y) :=
  ⟨Quot.lift (fun x => Quot.mk _ (f x)) (by rintro x y ⟨g, rfl⟩; exact Quot.sound ⟨g, (hf _ x).symm⟩), continuous_quot_lift _ (continuous_quot_mk.comp f.continuous)⟩

theorem pm_ho {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction (GG cs D) X] [MulAction (GG cs D) Y] {f f' : C(X, Y)} (hf : Eqv (GG cs D) f) (hf' : Eqv (GG cs D) f')
    (h : GHo (GG cs D) f f') : GHo W (pm f hf) (pm f' hf') := by
  obtain ⟨H, hH⟩ := h
  let k : QM cs D X × unitInterval → QM cs D Y := fun p => Quot.lift (fun x => Quot.mk _ (H (p.2, x))) (by rintro x y ⟨g, rfl⟩; exact Quot.sound ⟨g, (hH _ _ x).symm⟩) p.1
  have kc : Continuous k := isQuotientMap_quot_mk.continuous_lift_prod_left (g := k) (continuous_quot_mk.comp (H.continuous.comp (continuous_snd.prodMk continuous_fst)))
  refine ⟨⟨⟨fun p => k (p.2, p.1), kc.comp (continuous_snd.prodMk continuous_fst)⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨x⟩; exact congrArg _ (H.apply_zero x)
  · rintro ⟨x⟩; exact congrArg _ (H.apply_one x)
  · rintro w t ⟨x⟩; exact congrArg (Quot.mk _) (hH (wo cs D w) t x)

theorem quot_mu {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction (GG cs D) X] [MulAction (GG cs D) Y] (h : GEquiv (GG cs D) X Y) :
    GEquiv W (QM cs D X) (QM cs D Y) := by
  obtain ⟨f, f', h1, h2, h3, h4⟩ := h
  have i1 : Eqv (GG cs D) (f'.comp f) := fun g x => by show f' (f (g • x)) = g • f' (f x); rw [h1, h2]
  have i2 : Eqv (GG cs D) (f.comp f') := fun g x => by show f (f' (g • x)) = g • f (f' x); rw [h2, h1]
  refine ⟨pm f h1, pm f' h2, ?_, ?_, ?_, ?_⟩
  · rintro ζ ⟨x⟩; exact congrArg (Quot.mk _) (h1 _ x)
  · rintro ζ ⟨x⟩; exact congrArg (Quot.mk _) (h2 _ x)
  · have := pm_ho i1 (fun g x => rfl) h3
    rwa [show pm (f'.comp f) i1 = (pm f' h2).comp (pm f h1) from ContinuousMap.ext (by rintro ⟨x⟩; rfl),
      show pm (ContinuousMap.id X) (fun g x => rfl) = ContinuousMap.id (QM cs D X) from ContinuousMap.ext (by rintro ⟨x⟩; rfl)] at this
  · have := pm_ho i2 (fun g x => rfl) h4
    rwa [show pm (f.comp f') i2 = (pm f h1).comp (pm f' h2) from ContinuousMap.ext (by rintro ⟨x⟩; rfl),
      show pm (ContinuousMap.id Y) (fun g x => rfl) = ContinuousMap.id (QM cs D Y) from ContinuousMap.ext (by rintro ⟨x⟩; rfl)] at this

/-! ### the complement of the hypersurface `Q = 0` in the projective space -/

/-- the points `z` of `V_C` with `Q z ≠ 0` -/
abbrev NZ (Q : MvPolynomial B ℂ) : Type := {z : B → ℂ // eval z Q ≠ 0}
/-- the complement of `{Q = 0}` in the projective space of `V_C`: the lines `ℂ z` with `Q z ≠ 0`, with the quotient topology -/
abbrev PC (Q : MvPolynomial B ℂ) : Type := Quot fun x y : NZ Q => ∃ t : ℂ, t ≠ 0 ∧ t • x.1 = y.1

section Hom
variable {Q : MvPolynomial B ℂ} (hQ : IsGood cs D Q)

theorem c1 (z : B → ℂ) : (((1 : rootsOfUnity D ℂ) : ℂˣ) : ℂ) • z = z := by simp
theorem wo_smul (w : W) (z : B → ℂ) : wo cs D w • z = LINEZ.gC cs w z := c1 (D := D) _
theorem gC_one (z : B → ℂ) : LINEZ.gC cs (1 : W) z = z := (c1 (D := 1) _).symm.trans (one_smul (GG cs 1) z)
theorem gC_mul (w w' : W) (z : B → ℂ) : LINEZ.gC cs (w * w') z = LINEZ.gC cs w (LINEZ.gC cs w' z) := by
  rw [← wo_smul (D := 1), ← wo_smul (D := 1), ← wo_smul (D := 1), ← mul_smul]
  congr 1; exact Prod.ext rfl (one_mul (1 : rootsOfUnity 1 ℂ)).symm
include hQ
theorem ev_W (w : W) (z : B → ℂ) : eval (LINEZ.gC cs w z) Q = eval z Q := by
  have := hQ.inv' (wo cs D w) z
  rwa [wo_smul] at this

/-- `W` acts on the complement by `w [z] = [w z]` -/
@[instance_reducible] def pAct : MulAction W (PC Q) where
  smul w := Quot.lift (fun x => Quot.mk _ ⟨LINEZ.gC cs w x.1, by rw [ev_W hQ]; exact x.2⟩) (by
    rintro x y ⟨t, ht, h⟩; exact Quot.sound ⟨t, ht, by show t • LINEZ.gC cs w x.1 = LINEZ.gC cs w y.1; rw [← h, map_smul]⟩)
  one_smul := by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) (Subtype.ext (gC_one x.1))
  mul_smul w w' := by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) (Subtype.ext (gC_mul w w' x.1))

theorem ev_smul (t : ℂ) (z : B → ℂ) : eval (t • z) Q = t ^ D * eval z Q := SETCMP.eval_smul hQ.hom t z

theorem homeo (hD : D ≠ 0) : ∃ E : QM cs D hQ.Lev ≃ₜ PC Q, ∀ x : hQ.Lev, ∃ h, E (Quot.mk _ x) = Quot.mk _ ⟨x.1, h⟩ := by
  have hl : ∀ x : hQ.Lev, eval x.1 Q = 1 := fun x => x.2
  have hs : ∀ (ζ : rootsOfUnity D ℂ) (x : hQ.Lev), (mu cs ζ • x).1 = ((ζ : ℂˣ) : ℂ) • x.1 := fun ζ x => by
    show ((ζ : ℂˣ) : ℂ) • LINEZ.gC cs (1 : W) x.1 = _
    rw [gC_one]
  let j : hQ.Lev → NZ Q := fun x => ⟨x.1, by rw [hl]; exact one_ne_zero⟩
  have jc : Continuous j := continuous_subtype_val.subtype_mk _
  let F : QM cs D hQ.Lev → PC Q := Quot.lift (fun x => Quot.mk _ (j x)) (by
    rintro x y ⟨ζ, rfl⟩; exact Quot.sound ⟨_, (ζ : ℂˣ).ne_zero, (hs ζ x).symm⟩)
  have Fc : Continuous F := continuous_quot_lift _ (continuous_quot_mk.comp jc)
  -- the inverse
  have two : ∀ (z : B → ℂ) (t t' : ℂ) (h : eval (t • z) Q = 1) (h' : eval (t' • z) Q = 1), (Quot.mk _ ⟨t • z, h⟩ : QM cs D hQ.Lev) = Quot.mk _ ⟨t' • z, h'⟩ := fun z t t' h h' => by
    have h1 := h; have h1' := h'
    rw [ev_smul hQ] at h1 h1'
    have ht : t ≠ 0 := by rintro rfl; rw [zero_pow hD, zero_mul] at h1; exact zero_ne_one h1
    have hz : eval z Q ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
    have h2 : (t' / t) ^ D = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ ht)]
      exact mul_right_cancel₀ hz (h1'.trans h1.symm)
    haveI : NeZero D := ⟨hD⟩
    refine Quot.sound ⟨rootsOfUnity.mkOfPowEq (t' / t) h2, Subtype.ext ?_⟩
    rw [hs]
    show ((rootsOfUnity.mkOfPowEq (t' / t) h2 : ℂˣ) : ℂ) • t • z = t' • z
    rw [rootsOfUnity.coe_mkOfPowEq, smul_smul, div_mul_cancel₀ _ ht]
  have ex : ∀ z : NZ Q, ∃ t : ℂ, eval (t • z.1) Q = 1 := fun z => by
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (eval z.1 Q)⁻¹ (Nat.pos_of_ne_zero hD)
    exact ⟨t, by rw [ev_smul hQ, ht, inv_mul_cancel₀ z.2]⟩
  choose τ hτ using ex
  let g0 : NZ Q → QM cs D hQ.Lev := fun z => Quot.mk _ ⟨τ z • z.1, hτ z⟩
  have g0e : ∀ (z : NZ Q) (t : ℂ) (h : eval (t • z.1) Q = 1), g0 z = Quot.mk _ ⟨t • z.1, h⟩ := fun z t h => two z.1 _ _ _ _
  have g0c : Continuous g0 := by
    rw [continuous_iff_continuousAt]
    intro z0
    -- a root of `1/Q` near `z0`
    let c : NZ Q → ℂ := fun z => (eval z0.1 Q / eval z.1 Q)
    have cc : Continuous c := continuous_const.div ((MvPolynomial.continuous_eval Q).comp continuous_subtype_val) fun z => z.2
    have c0 : c z0 = 1 := div_self z0.2
    let u : NZ Q → ℂ := fun z => τ z0 * (c z) ^ ((D : ℂ)⁻¹)
    have uc : ContinuousAt u z0 := continuousAt_const.mul (cc.continuousAt.cpow continuousAt_const (by rw [c0]; exact Complex.one_mem_slitPlane))
    have ue : ∀ z, eval (u z • z.1) Q = 1 := fun z => by
      have h1 := hτ z0
      rw [ev_smul hQ] at h1 ⊢
      rw [mul_pow, Complex.cpow_nat_inv_pow _ hD]
      show τ z0 ^ D * (eval z0.1 Q / eval z.1 Q) * eval z.1 Q = 1
      rw [mul_assoc, div_mul_cancel₀ _ z.2]; exact h1
    have e : g0 = fun z => Quot.mk _ (⟨u z • z.1, ue z⟩ : hQ.Lev) := funext fun z => g0e z _ (ue z)
    rw [e]
    refine continuous_quot_mk.continuousAt.comp ?_
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 (uc.smul continuousAt_subtype_val)
  let G : PC Q → QM cs D hQ.Lev := Quot.lift g0 (by
    rintro x y ⟨t, ht, h⟩
    refine (g0e x (τ y * t) (by rw [mul_smul, h]; exact hτ y)).trans ?_
    refine congrArg (Quot.mk _) (Subtype.ext ?_)
    show (τ y * t) • x.1 = τ y • y.1
    rw [mul_smul, h])
  have Gc : Continuous G := continuous_quot_lift _ g0c
  refine ⟨⟨⟨F, G, ?_, ?_⟩, Fc, Gc⟩, fun x => ⟨(j x).2, rfl⟩⟩
  · rintro ⟨x⟩
    refine (g0e (j x) 1 (by rw [one_smul]; exact hl x)).trans (congrArg (Quot.mk _) (Subtype.ext (one_smul _ _)))
  · rintro ⟨z⟩
    refine Eq.symm (Quot.sound ⟨τ z, ?_, rfl⟩)
    intro h0
    have h1 := hτ z
    rw [h0, ev_smul hQ, zero_pow hD, zero_mul] at h1
    exact zero_ne_one h1
end Hom

theorem trans_homeo {G X Y Z : Type} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z]
    (h : GEquiv G X Y) (E : Y ≃ₜ Z) (hE : ∀ (g : G) y, E (g • y) = g • E y) : GEquiv G X Z := by
  obtain ⟨f, f', h1, h2, h3, ⟨H, hH⟩⟩ := h
  have hE' : ∀ (g : G) z, E.symm (g • z) = g • E.symm z := fun g z => by rw [E.symm_apply_eq, hE, E.apply_symm_apply]
  let e : C(Y, Z) := ⟨E, E.continuous⟩
  let e' : C(Z, Y) := ⟨E.symm, E.symm.continuous⟩
  refine ⟨e.comp f, f'.comp e', fun g x => ?_, fun g z => ?_, ?_, ⟨⟨⟨fun p => E (H (p.1, E.symm p.2)), by fun_prop⟩, fun z => ?_, fun z => ?_⟩, fun g t z => ?_⟩⟩
  · show E (f (g • x)) = g • E (f x); rw [h1, hE]
  · show f' (E.symm (g • z)) = g • f' (E.symm z); rw [hE', h2]
  · rwa [show (f'.comp e').comp (e.comp f) = f'.comp f from ContinuousMap.ext fun x => congrArg f' (E.symm_apply_apply _)]
  · show E (H (0, E.symm z)) = _; rw [H.apply_zero]; rfl
  · show E (H (1, E.symm z)) = _; rw [H.apply_one]; exact E.apply_symm_apply z
  · show E (H (t, E.symm (g • z))) = g • E (H (t, E.symm z)); rw [hE', hH, hE]

/-- **The quotient by the rotation.** -/
theorem projective_complement (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q) (b : Bool) :
    ∃ (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (hr : IsRot χ m b a),
      letI := a; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨hr.inv⟩
      letI := pAct hQ
      (∀ (w : W) (z : NZ Q), ∃ h, w • (Quot.mk _ z : PC Q) = Quot.mk _ ⟨LINEZ.gC cs w z.1, h⟩) ∧
      GEquiv W (QM cs (m * χ.order + 2) (R (Kx χ m))) (PC Q) := by
  obtain ⟨-, hall⟩ := PLZ1M.main_thm B W M cs hM χ m hm
  obtain ⟨a, hr, he⟩ := hall Q hQ b
  letI := a; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨hr.inv⟩
  letI := pAct hQ
  refine ⟨a, hr, fun w z => ⟨by rw [ev_W hQ]; exact z.2, rfl⟩, ?_⟩
  obtain ⟨E, hE⟩ := homeo hQ (by omega)
  refine trans_homeo (quot_mu he) E fun w y => ?_
  obtain ⟨x⟩ := y
  obtain ⟨h1, e1⟩ := hE x
  obtain ⟨h2, e2⟩ := hE (wo cs (m * χ.order + 2) w • x)
  show E (Quot.mk _ (wo cs (m * χ.order + 2) w • x)) = w • E (Quot.mk _ x)
  rw [e1, e2]
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show wo cs (m * χ.order + 2) w • x.1 = LINEZ.gC cs w x.1
  exact wo_smul _ _

end PROJQ
end
