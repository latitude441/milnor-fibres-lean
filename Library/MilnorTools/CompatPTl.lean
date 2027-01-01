/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OddeqLow
public import Library.MilnorTools.JoinAt
public import Library.MilnorTools.HopfGeTwo
public import Library.MilnorTools.MSignOfReindex
public import Library.MilnorTools.HasTypeOfPath

@[expose] public section

/-!
# Transport of the equivariant equivalence for odd m

HAND PROOF. The property `OddAt` of a system says: a good form of degree mh + 2 exists, and for each good form and each sign of the rotation the complex is equivariantly homotopy equivalent to the level Q = 1 of the form.
(1) An equivariant equivalence can be carried along an isomorphism of groups and two homeomorphisms that respect it (`ge_iso`). A bijection of vertices that keeps the faces gives a homeomorphism of the realizations (`rH`).
(2) The map k ↦ exp(−2πik/D) identifies W × ℤ/D with W × μ_D (`Phi`).
(3) A good form exists for each m ≥ 1. It is an earlier theorem, written here in the coordinates of the simple roots (`good_ex`).
(4) For odd m ≥ 3 the full equivalence theorem gives `OddAt` for one sign of the rotation (`bridge`). The complex conjugate form gives the other sign (`sign_two`).
(5) A bijection of the names of the nodes carries roots, weights, labels, compatibility, faces, rotation, action and good forms. So `OddAt` for the renamed system gives it for the first system (`odd_re`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/


set_option autoImplicit false

noncomputable section

namespace OddJoin

open F1 F16 N3REC HXP3T95HT

open MvPolynomial (eval pderiv rename)

open scoped TensorProduct

section Gen

variable {G G' : Type} [Group G] [Group G']

/-- an isomorphism of the groups and two homeomorphisms along it carry a `G'`-homotopy equivalence to a `G`-homotopy equivalence -/
theorem ge_iso (φ : G' ≃* G) {A A' Y Y' : Type} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace Y] [TopologicalSpace Y'] [MulAction G A] [MulAction G' A'] [MulAction G Y] [MulAction G' Y']
    (e : A' ≃ₜ A) (he : ∀ (g : G') a, e (g • a) = φ g • e a) (d : Y' ≃ₜ Y) (hd : ∀ (g : G') y, d (g • y) = φ g • d y) (h : GEquiv G' A' Y') : GEquiv G A Y := by
  obtain ⟨f, f', h1, h2, ⟨H, h3⟩, ⟨H', h4⟩⟩ := h
  have e' : ∀ (g : G) a, e.symm (g • a) = φ.symm g • e.symm a := fun g a => e.injective (by rw [he, MulEquiv.apply_symm_apply, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])
  have d' : ∀ (g : G) y, d.symm (g • y) = φ.symm g • d.symm y := fun g y => d.injective (by rw [hd, MulEquiv.apply_symm_apply, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])
  refine ⟨((⟨d, d.continuous⟩ : C(Y', Y)).comp f).comp ⟨e.symm, e.symm.continuous⟩, ((⟨e, e.continuous⟩ : C(A', A)).comp f').comp ⟨d.symm, d.symm.continuous⟩, fun g x => ?_, fun g y => ?_,
    ⟨⟨⟨fun p => e (H (p.1, e.symm p.2)), e.continuous.comp (H.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩, fun x => ?_, fun x => ?_⟩, fun g t x => ?_⟩,
    ⟨⟨⟨fun p => d (H' (p.1, d.symm p.2)), d.continuous.comp (H'.continuous.comp (continuous_fst.prodMk (d.symm.continuous.comp continuous_snd)))⟩, fun y => ?_, fun y => ?_⟩, fun g t y => ?_⟩⟩
  · change d (f (e.symm (g • x))) = g • d (f (e.symm x))
    rw [e', h1, hd, MulEquiv.apply_symm_apply]
  · change e (f' (d.symm (g • y))) = g • e (f' (d.symm y))
    rw [d', h2, he, MulEquiv.apply_symm_apply]
  · change e (H (0, e.symm x)) = e (f' (d.symm (d (f (e.symm x)))))
    rw [d.symm_apply_apply]; exact congrArg e (H.map_zero_left _)
  · change e (H (1, e.symm x)) = x
    exact (congrArg e (H.map_one_left _)).trans (e.apply_symm_apply x)
  · change e (H (t, e.symm (g • x))) = g • e (H (t, e.symm x))
    rw [e', h3, he, MulEquiv.apply_symm_apply]
  · change d (H' (0, d.symm y)) = d (f (e.symm (e (f' (d.symm y)))))
    rw [e.symm_apply_apply]; exact congrArg d (H'.map_zero_left _)
  · change d (H' (1, d.symm y)) = y
    exact (congrArg d (H'.map_one_left _)).trans (d.apply_symm_apply y)
  · change d (H' (t, d.symm (g • y))) = g • d (H' (t, d.symm y))
    rw [d', h4, hd, MulEquiv.apply_symm_apply]

variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] {K : Finset (Finset V)} {K' : Finset (Finset V')}

theorem rH1 (σ : V' ≃ V) (h : ∀ s : Finset V', s ∈ K' ↔ s.image σ ∈ K) (x : R K') : (fun v => x.1 (σ.symm v)) ∈ HXP3T95HW.Coord K := by
  obtain ⟨h0, h2, s, hs, h1⟩ := mem_co.1 x.2
  exact mem_co.2 ⟨fun a => h0 _, by rw [← h2]; exact Equiv.sum_comp σ.symm x.1, _, (h s).1 hs, fun a ha => h1 _ fun h' => ha (Finset.mem_image.2 ⟨_, h', σ.apply_symm_apply a⟩)⟩

theorem rH2 (σ : V' ≃ V) (h : ∀ s : Finset V', s ∈ K' ↔ s.image σ ∈ K) (x : R K) : (fun v => x.1 (σ v)) ∈ HXP3T95HW.Coord K' := by
  obtain ⟨h0, h2, s, hs, h1⟩ := mem_co.1 x.2
  refine mem_co.2 ⟨fun a => h0 _, by rw [← h2]; exact Equiv.sum_comp σ x.1, s.image σ.symm, (h _).2 ?_, fun a ha => h1 _ fun h' => ha (Finset.mem_image.2 ⟨_, h', σ.symm_apply_apply a⟩)⟩
  rw [Finset.image_image, show (σ ∘ σ.symm : V → V) = id from funext σ.apply_symm_apply, Finset.image_id]; exact hs

/-- a bijection of the vertices that carries the faces to the faces gives a homeomorphism of the realizations -/
def rH (σ : V' ≃ V) (h : ∀ s : Finset V', s ∈ K' ↔ s.image σ ∈ K) : R K' ≃ₜ R K where
  toFun x := ⟨fun v => x.1 (σ.symm v), rH1 σ h x⟩
  invFun x := ⟨fun v => x.1 (σ v), rH2 σ h x⟩
  left_inv x := Subtype.ext (funext fun v => congrArg x.1 (σ.symm_apply_apply v))
  right_inv x := Subtype.ext (funext fun v => congrArg x.1 (σ.apply_symm_apply v))
  continuous_toFun := (continuous_pi fun v => (continuous_apply (A := fun _ : V' => ℝ) (σ.symm v)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun v => (continuous_apply (A := fun _ : V => ℝ) (σ v)).comp continuous_subtype_val).subtype_mk _

theorem rH_smul (φ : G' ≃* G) [MulAction G V] [MulAction G' V'] [GInv G K] [GInv G' K'] (σ : V' ≃ V) (h : ∀ s : Finset V', s ∈ K' ↔ s.image σ ∈ K) (hσ : ∀ (g : G') v, σ (g • v) = φ g • σ v)
    (g : G') (x : R K') : rH σ h (g • x) = φ g • rH σ h x := by
  refine Subtype.ext (funext fun v => ?_)
  change x.1 (g⁻¹ • σ.symm v) = x.1 (σ.symm ((φ g)⁻¹ • v))
  refine congrArg x.1 (σ.injective ?_)
  rw [hσ, map_inv, σ.apply_symm_apply, σ.apply_symm_apply]

end Gen

section Bridge

open MILROT Fr1G3

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

def OddAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Prop :=
  (∃ Q : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) Q) ∧
  ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q) (s : Bool),
    ∃ (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (h : IsRot χ m s a), CpfEquiv χ m a h.inv hQ.Lev

variable {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)

/-- `k ↦ exp(-2πi k/D)`, the residues modulo `D` as roots of unity -/
def zeH : Multiplicative (ZMod (dg χ m)) →* rootsOfUnity (m * χ.order + 2) ℂ where
  toFun k := rootsOfUnity.mkOfPowEq ((sc χ m (Multiplicative.toAdd k).val)⁻¹) (by rw [inv_pow, sc_pow, inv_one])
  map_one' := by
    refine Subtype.ext (Units.ext ?_)
    change (sc χ m (ZMod.val (0 : ZMod (dg χ m))))⁻¹ = 1
    rw [ZMod.val_zero, Fr1Oj.sc_one, pow_zero, inv_one]
  map_mul' k l := by
    refine Subtype.ext (Units.ext ?_)
    change (sc χ m (ZMod.val (Multiplicative.toAdd k + Multiplicative.toAdd l)))⁻¹ = (sc χ m _)⁻¹ * (sc χ m _)⁻¹
    rw [Fr1Oj.sc_add, mul_inv]

theorem zeH_val (k : Multiplicative (ZMod (dg χ m))) : (((zeH χ m k : rootsOfUnity (m * χ.order + 2) ℂ) : ℂˣ) : ℂ) = (sc χ m (Multiplicative.toAdd k).val)⁻¹ := rfl

theorem zeH_inj : Function.Injective (zeH χ m) := fun k l h => by
  have h1 : (sc χ m (Multiplicative.toAdd k).val)⁻¹ = (sc χ m (Multiplicative.toAdd l).val)⁻¹ := by rw [← zeH_val, ← zeH_val, h]
  have h2 := inv_injective h1
  rw [Fr1Oj.sc_one, Fr1Oj.sc_one (Multiplicative.toAdd l).val] at h2
  have h3 : IsPrimitiveRoot (sc χ m 1) (dg χ m) := by
    have h4 := Complex.isPrimitiveRoot_exp (dg χ m) (NeZero.ne _)
    convert h4 using 1
    unfold sc dg; congr 1; push_cast; ring
  exact Multiplicative.toAdd.injective (ZMod.val_injective _ (h3.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2))

theorem zeH_surj : Function.Surjective (zeH χ m) := by
  haveI : NeZero (m * χ.order + 2) := dg_ne χ m
  have h1 : Nat.card (rootsOfUnity (m * χ.order + 2) ℂ) = Nat.card (Multiplicative (ZMod (dg χ m))) := by
    rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity ℂ (m * χ.order + 2), Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ((Nat.bijective_iff_injective_and_card _).2 ⟨zeH_inj χ m, h1.symm⟩).2

/-- the isomorphism `(w, k) ↦ (w, exp(-2πi k/D))` of the two groups -/
def Phi : GD χ m ≃* GG cs (m * χ.order + 2) := MulEquiv.prodCongr (MulEquiv.refl W) (MulEquiv.ofBijective (zeH χ m) ⟨zeH_inj χ m, zeH_surj χ m⟩)

theorem Phi_2 (g : GD χ m) : (((Phi χ m g).2 : ℂˣ) : ℂ) = (sc χ m (pr g).1)⁻¹ := rfl

/-- `W × ℤ/D` on `V_ℂ` in the coordinates of the simple roots -/
instance gdA : DistribMulAction (GD χ m) (B → ℂ) := DistribMulAction.compHom _ (Phi χ m).toMonoidHom

instance : SMulCommClass (GD χ m) ℂ (B → ℂ) := ⟨fun g c z => smul_comm (Phi χ m g) c z⟩

instance : SMulCommClass (GD χ m) ℝ (B → ℂ) := ⟨fun g c z => smul_comm (Phi χ m g) c z⟩

instance : ContinuousConstSMul (GD χ m) (B → ℂ) := ⟨fun g => continuous_const_smul (Phi χ m g)⟩

/-- the coordinates `V_ℂ → ℂ^B` in the simple roots -/
def lcx (B : Type) [Fintype B] [DecidableEq B] : ROTHOM.VC B ≃ₗ[ℂ] (B → ℂ) :=
  (LinearEquiv.baseChange ℝ ℂ (B →₀ ℝ) (B → ℝ) (Finsupp.linearEquivFunOnFinite ℝ ℝ B)).trans (TensorProduct.piScalarRight ℝ ℂ ℂ B)

theorem lcx_tmul (z : ℂ) (v : B →₀ ℝ) : lcx B (z ⊗ₜ v) = z • CLFOLDOPP.cv v := by
  funext i
  change TensorProduct.piScalarRight ℝ ℂ ℂ B (LinearEquiv.baseChange ℝ ℂ (B →₀ ℝ) (B → ℝ) (Finsupp.linearEquivFunOnFinite ℝ ℝ B) (z ⊗ₜ v)) i = _
  rw [LinearEquiv.baseChange_tmul, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  exact Complex.real_smul.trans (mul_comm _ _)

theorem lcx_act (w : W) (x : ROTHOM.VC B) : lcx B (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) x) = LINEZ.gC cs w (lcx B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z v => rw [LinearMap.baseChange_tmul, lcx_tmul, lcx_tmul, map_smul, LINEZ.gC_cv]

def euE : (B → ℂ) ≃ₗ[ℂ] Eu (GD χ m) B := LinearEquiv.ofLinear (euL' (G := GD χ m)) (euL (G := GD χ m)) rfl rfl

/-- the unitary model on `ℂ^B` -/
def Lm : ROTHOM.VC B ≃ₗ[ℂ] Eu (GD χ m) B := (lcx B).trans (euE χ m)

theorem Lm_vc : IsVC (χ := χ) (m := m) (Lm χ m) where
  w w x := by
    change (Phi χ m ((w, 1) : GD χ m)) • (lcx B x) = lcx B _
    rw [gg_smul, lcx_act, Phi_2]
    change (sc χ m (ZMod.val (0 : ZMod (dg χ m))))⁻¹ • _ = _
    rw [ZMod.val_zero, Fr1Oj.sc_one, pow_zero, inv_one, one_smul]; rfl
  z k x := by
    change (Phi χ m ((1, k) : GD χ m)) • (euL (G := GD χ m) x) = _
    rw [gg_smul, Phi_2]
    change _ • LINEZ.gC cs 1 (euL (G := GD χ m) x) = _
    rw [LINEZ.gC_one]; rfl

/-- **a good form exists**, every finite irreducible `W`, every `m ≥ 1`, no cited theorem -/
theorem good_ex (hM : F16.IsIrreducible M) (hm : 1 ≤ m) : ∃ Q : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) Q := by
  obtain ⟨f, hi, ⟨p, hp, hf⟩, nd⟩ := Fr1Oj.good_form (m := m) hM hm (Lm_vc χ m)
  let τ : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let T : (Fin (Fintype.card B) → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ (Eu (GD χ m) B)) → ℂ) := ((N3RATL.crd (Eu (GD χ m) B)).toLinearMap.comp (euE χ m).toLinearMap).comp (LinearMap.funLeft ℂ ℂ τ)
  let P : MvPolynomial B ℂ := rename τ.symm (N3LAST.lsub (LinearMap.toMatrix' T) p)
  have hP : ∀ z : B → ℂ, eval z P = f (euE χ m z) := fun z => by
    rw [hf]
    change eval z (rename τ.symm (N3LAST.lsub (LinearMap.toMatrix' T) p)) = _
    rw [MvPolynomial.eval_rename, N3LAST.eval_lsub, LinearMap.toMatrix'_mulVec]
    congr 1
    change eval (N3RATL.crd (Eu (GD χ m) B) (euE χ m fun i => z (τ.symm (τ i)))) = _
    simp only [Equiv.symm_apply_apply]
  have hE : evE (GD χ m) P = f := funext fun x => hP x
  refine ⟨P, (N3LAST.lsub_homog _ hp).rename_isHomogeneous, fun w z => ?_, crit_of (GD χ m) P (by rw [hE]; exact nd)⟩
  rw [hP, hP, ← hi.inv ((w, 1) : GD χ m) (euE χ m z)]
  congr 1
  change LINEZ.gC cs w z = Phi χ m ((w, 1) : GD χ m) • z
  rw [gg_smul, Phi_2]
  change _ = (sc χ m (ZMod.val (0 : ZMod (dg χ m))))⁻¹ • _
  rw [ZMod.val_zero, Fr1Oj.sc_one, pow_zero, inv_one, one_smul]; rfl

/-- the level `Q = 1` as a set of the model and as a set of `ℂ^B` -/
def lvH {Q : MvPolynomial B ℂ} (hQ : IsGood cs (m * χ.order + 2) Q) (hF : GoodF (GD χ m) (m * χ.order + 2) fun z : B → ℂ => eval z Q) : hF.M ≃ₜ hQ.Lev where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- **THE BRIDGE**: the sentence `ODDEQFULL` gives the sentence `OddAt`, with both signs of the rotation -/
theorem bridge (hM : F16.IsIrreducible M) (h : Fr1Oj.ODDEQFULL M) (hm : 3 ≤ m) (ho : Odd m) : OddAt cs χ m := by
  have hm2 : 2 ≤ m := by omega
  have key : ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q), CpfEquiv χ m (vtA hM χ hm2) (vtA_rot hM χ hm2).inv hQ.Lev := fun Q hQ => by
    letI := vtA hM χ hm2
    haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨(vtA_rot hM χ hm2).inv⟩
    change GEquiv (GG cs (m * χ.order + 2)) (R (Kx χ m)) hQ.Lev
    obtain ⟨⟨A, hA, hG⟩, -, h3⟩ := h W cs χ m hm ho
    have hF : GoodF (GD χ m) (m * χ.order + 2) fun z : B → ℂ => eval z Q := goodF_poly (by omega) hQ.hom (fun g z => hQ.inv' (Phi χ m g) z) hQ.crit
    haveI hiv : N3RATL.Iv (GD χ m) (evE (GD χ m) Q) := ⟨fun g x => hQ.inv' (Phi χ m g) x⟩
    have k := ((h3 A hA (Eu (GD χ m) B) (Lm χ m) (Lm_vc χ m)).2 (evE (GD χ m) Q) (polF hQ.hom) (fdE hF)).trans (lv_eq hF).symm
    let σ : VA A ≃ VT χ m := Equiv.refl _
    have hσ : ∀ s : Finset (VA A), s ∈ KA A ↔ s.image σ ∈ Kx χ m := fun s => by
      rw [mem_KA, mem_Kx, Finset.image_image]
      have : s.map (ia A) = s.image (vv ∘ σ) := by rw [Finset.map_eq_image]; rfl
      rw [this]
    have hσ2 : ∀ (g : GD χ m) (v : VA A), σ (g • v) = Phi χ m g • σ v := fun g v => by
      refine vv_inj ?_
      have h5 : vv (σ (g • v)) = FUSSRAY.rotT χ m (pr g) (vv (σ v)) := hA g v
      have h6 := rot_vert hM χ hm2 (pr g) (vv_mem (σ v))
      rw [h5]
      refine rc_inj hM χ hm2 h6 (vv_mem _) ?_
      refine (rc_row hM χ hm2 (pr g).1 (Phi χ m g) ?_ (vv_mem (σ v))).trans (mvx_rc hM χ hm2 (Phi χ m g) (σ v)).symm
      rw [Phi_2, inv_inv]; unfold sc; congr 1; push_cast; ring
    exact ge_iso (Phi χ m) (rH σ hσ) (rH_smul (Phi χ m) σ hσ hσ2) (lvH χ m hQ hF) (fun g y => Subtype.ext rfl) k
  refine ⟨good_ex χ m hM (by omega), fun Q hQ s => ?_⟩
  cases s with
  | false => exact ⟨_, vtA_rot hM χ hm2, key Q hQ⟩
  | true => exact ⟨_, vtB_rot hM χ hm2, sign_two hM χ hm2 hQ (key _ hQ.cj)⟩

end Bridge

open RELABELAux (tE tE_apply tE_simpleRoot tE_eq_simpleRoot tE_eq_neg_simpleRoot ex_tE rep_tE form_tE col_tE prod_reindexCol mem_positiveRoots_tE mem_aPos_tE)

section Re

open MILROT FUSS P1OF R3EVEN UCore

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder

variable {B B' W : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : B ≃ B') (m : ℕ)

theorem form_tt (u v : B →₀ ℝ) : F16.CoxeterMatrix.geometricForm (M.reindex e) (tE e u) (tE e v) = F16.CoxeterMatrix.geometricForm M u v := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single i r =>
    have h : (Finsupp.single i r : B →₀ ℝ) = r • simpleRoot i := by simp [simpleRoot]
    rw [h, map_smul, tE_simpleRoot, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, form_tE]

theorem pair_tE (x : B →₀ ℝ) (i : B) : TWM.corootPair (M.reindex e) (tE e x) (e i) = TWM.corootPair M x i := by
  unfold TWM.corootPair
  rw [← tE_simpleRoot, form_tt, form_tt]

include cs in
/-- the coroots separate the vectors -/
theorem pair_inj {x y : B →₀ ℝ} (h : ∀ i, TWM.corootPair M x i = TWM.corootPair M y i) : x = y := by
  have h1 : ∀ i, F16.CoxeterMatrix.geometricForm M (x - y) (simpleRoot i) = 0 := fun i => by
    have h2 := h i
    have h3 := F16.Glue.geometricForm_pos cs (simpleRoot i) (by simp [simpleRoot])
    unfold TWM.corootPair at h2
    rw [div_left_inj' h3.ne'] at h2
    rw [map_sub, LinearMap.sub_apply]; linarith
  have h2 : ∀ v : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (x - y) v = 0 := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
    | single i r =>
      have h : (Finsupp.single i r : B →₀ ℝ) = r • simpleRoot i := by simp [simpleRoot]
      rw [h, map_smul, h1, smul_zero]
  by_contra h3
  exact (F16.Glue.geometricForm_pos cs (x - y) (sub_ne_zero.2 h3)).ne' (h2 _)

include cs in
theorem fund_ex (k : B) : ∃ x : B →₀ ℝ, ∀ j, TWM.corootPair M x j = @ite ℝ (j = k) (Classical.propDecidable _) 1 0 := by
  classical
  let T : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun x i => TWM.corootPair M x i
      map_add' := fun x y => funext fun i => by
        change TWM.corootPair M (x + y) i = TWM.corootPair M x i + TWM.corootPair M y i
        unfold TWM.corootPair; rw [map_add, LinearMap.add_apply]; ring
      map_smul' := fun r x => funext fun i => by
        change TWM.corootPair M (r • x) i = r * TWM.corootPair M x i
        unfold TWM.corootPair; rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
  have hi : Function.Injective T := fun x y h => pair_inj (cs := cs) fun i => congrFun h i
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card])).1 hi
  obtain ⟨x, hx⟩ := hs fun j => if j = k then 1 else 0
  exact ⟨x, fun j => (congrFun hx j).trans (by congr)⟩

include cs in
theorem fund_sp (k j : B) : TWM.corootPair M (TWM.fundW M k) j = @ite ℝ (j = k) (Classical.propDecidable _) 1 0 := Classical.epsilon_spec (fund_ex (cs := cs) k) j

include cs in
/-- the fundamental weights -/
theorem fund_tE (k : B) : TWM.fundW (M.reindex e) (e k) = tE e (TWM.fundW M k) := by
  refine pair_inj (cs := cs.reindex e) fun i' => ?_
  obtain ⟨i, rfl⟩ := e.surjective i'
  rw [fund_sp (cs := cs.reindex e), pair_tE, fund_sp (cs := cs)]
  by_cases h : i = k
  · rw [if_pos h, if_pos (congrArg e h)]
  · rw [if_neg h, if_neg fun h' => h (e.injective h')]

theorem lam_tE (x : B →₀ ℝ) : TWU.lamV (reindexCol χ e) (tE e x) = tE e (TWU.lamV χ x) := by
  classical
  unfold TWU.lamV
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), map_sum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, fund_tE (cs := cs)]
  congr 2
  · exact congrArg x (e.symm_apply_apply i)
  · unfold TWU.epsCol
    exact if_congr (col_tE χ e true i) rfl rfl

/-- the labels -/
def tl : ((B →₀ ℝ) × ℕ) ≃ ((B' →₀ ℝ) × ℕ) := Equiv.prodCongr (tE e).toEquiv (Equiv.refl ℕ)

theorem tl_1 (a : (B →₀ ℝ) × ℕ) : (tl e a).1 = tE e a.1 := rfl

theorem tl_2 (a : (B →₀ ℝ) × ℕ) : (tl e a).2 = a.2 := rfl

theorem tl_mk (a : B →₀ ℝ) (k : ℕ) : tl e (a, k) = (tE e a, k) := rfl

theorem RP_tE (x : B →₀ ℝ) : RP (reindexCol χ e) (tE e x) = tE e (RP χ x) := by
  have c1 : (∃ j', (reindexCol χ e).colour j' = true ∧ tE e x = simpleRoot j') ↔ ∃ j, χ.colour j = true ∧ x = simpleRoot j := ex_tE (col_tE χ e true) fun i => tE_eq_simpleRoot e x i
  have c2 : (∃ i', (reindexCol χ e).colour i' = false ∧ tE e x = -simpleRoot i') ↔ ∃ i, χ.colour i = false ∧ x = -simpleRoot i := ex_tE (col_tE χ e false) fun i => tE_eq_neg_simpleRoot e x i
  unfold RP
  by_cases h1 : ∃ j, χ.colour j = true ∧ x = simpleRoot j
  · rw [if_pos h1, if_pos (c1.2 h1), map_neg]
  · rw [if_neg h1, if_neg (fun h => h1 (c1.1 h))]
    by_cases h2 : ∃ i, χ.colour i = false ∧ x = -simpleRoot i
    · rw [if_pos h2, if_pos (c2.2 h2), map_neg]
    · rw [if_neg h2, if_neg (fun h => h2 (c2.1 h)), prod_reindexCol, prod_reindexCol, rep_tE]

theorem rotP_tl (a : (B →₀ ℝ) × ℕ) : rotP (reindexCol χ e) m (tl e a) = tl e (rotP χ m a) := by
  unfold rotP
  have c : ((tl e a).1 ∈ positiveRoots (cs.reindex e) ∧ (tl e a).2 < m) ↔ (a.1 ∈ positiveRoots cs ∧ a.2 < m) := and_congr (mem_positiveRoots_tE cs e a.1) Iff.rfl
  by_cases h : a.1 ∈ positiveRoots cs ∧ a.2 < m
  · rw [if_pos h, if_pos (c.2 h)]; rfl
  · rw [if_neg h, if_neg (fun h' => h (c.1 h')), tl_1, RP_tE]; rfl

theorem rotP_it (n : ℕ) (a : (B →₀ ℝ) × ℕ) : (rotP (reindexCol χ e) m)^[n] (tl e a) = tl e ((rotP χ m)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rotP_tl]

theorem compatP_tl (a b : (B →₀ ℝ) × ℕ) : CompatP (reindexCol χ e) m (tl e a) (tl e b) ↔ CompatP χ m a b := by
  unfold CompatP
  refine exists_congr fun n => ?_
  rw [rotP_it, rotP_it]
  refine ex_tE (e := e) (fun i => ?_) (fun i => ?_)
  · rw [← tE_simpleRoot, ← map_neg, ← tl_mk, (tl e).injective.eq_iff]
  · rw [tl_1, tE_apply, Equiv.symm_apply_apply]

open Classical in
theorem labels_tl (a : (B →₀ ℝ) × ℕ) : tl e a ∈ labelsM (cs.reindex e) m ↔ a ∈ labelsM cs m := by
  unfold labelsM
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product, tl_1, tl_2, mem_aPos_tE, mem_positiveRoots_tE]

open Classical in
theorem gamma_tl (f : Finset ((B →₀ ℝ) × ℕ)) : f.image (tl e) ∈ gammaP (reindexCol χ e) m ↔ f ∈ gammaP χ m := by
  unfold gammaP
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine and_congr ?_ ?_
  · constructor
    · intro h a ha; exact (labels_tl e m a).1 (h (Finset.mem_image_of_mem _ ha))
    · intro h a' ha'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
      exact (labels_tl e m a).2 (h ha)
  · constructor
    · intro h a ha b hb hab
      exact (compatP_tl χ e m a b).1 (h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) fun h' => hab ((tl e).injective h'))
    · intro h a' ha' b' hb' hab
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
      exact (compatP_tl χ e m a b).2 (h a ha b hb fun h' => hab (by rw [h']))

/-- the vertices (root, colour, point) -/
def tv : FussVtx B ≃ FussVtx B' where
  toFun v := ⟨tE e v.root, v.colour, tE e v.pt⟩
  invFun v := ⟨(tE e).symm v.root, v.colour, (tE e).symm v.pt⟩
  left_inv v := by obtain ⟨a, k, y⟩ := v; simp
  right_inv v := by obtain ⟨a, k, y⟩ := v; simp

theorem tv_mk (a : B →₀ ℝ) (k : ℕ) (y : B →₀ ℝ) : tv e ⟨a, k, y⟩ = ⟨tE e a, k, tE e y⟩ := rfl

open Classical in
theorem pf_tv (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) : (pf χ f z).image (tv e) = pf (reindexCol χ e) (f.image (tl e)) z := by
  unfold pf
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun a _ => ?_
  change tv e ⟨a.1, a.2, F16.CoxeterSystem.geometricRepresentation cs z (TWU.lamV χ a.1)⟩ = ⟨tE e a.1, a.2, F16.CoxeterSystem.geometricRepresentation (cs.reindex e) z (TWU.lamV (reindexCol χ e) (tE e a.1))⟩
  rw [tv_mk, lam_tE, rep_tE]

open Classical in
theorem mem_cpfL (t : Finset (FussVtx B)) : t ∈ cpfL cs χ m ↔ ∃ f ∈ gammaP χ m, ∃ z : W, pf χ f z = t := by
  unfold cpfL
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  exact ⟨fun ⟨f, z, h1, h2⟩ => ⟨f, h1, z, h2⟩, fun ⟨f, h1, z, h2⟩ => ⟨f, z, h1, h2⟩⟩

open Classical in
theorem cpfL_tv (t : Finset (FussVtx B)) : t.image (tv e) ∈ cpfL (cs.reindex e) (reindexCol χ e) m ↔ t ∈ cpfL cs χ m := by
  rw [mem_cpfL, mem_cpfL]
  constructor
  · rintro ⟨f', hf, z, h⟩
    have h1 : (f'.image (tl e).symm).image (tl e) = f' := by
      rw [Finset.image_image, show (tl e ∘ (tl e).symm) = id from funext (tl e).apply_symm_apply, Finset.image_id]
    refine ⟨f'.image (tl e).symm, (gamma_tl χ e m _).1 (by rw [h1]; exact hf), z, Finset.image_injective (tv e).injective ?_⟩
    change (pf χ _ z).image (tv e) = t.image (tv e)
    rw [pf_tv, h1, h]
  · rintro ⟨f, hf, z, rfl⟩
    exact ⟨f.image (tl e), (gamma_tl χ e m f).2 hf, z, (pf_tv χ e f z).symm⟩

theorem fuAct_tv (w : W) (v : FussVtx B) : fuAct (cs.reindex e) w (tv e v) = tv e (fuAct cs w v) :=
  congrArg (FussVtx.mk (tE e v.root) v.colour) (rep_tE cs e w v.pt)

theorem fuR_tv (v : FussVtx B) : fuR (reindexCol χ e) m (tv e v) = tv e (fuR χ m v) := by
  obtain ⟨a, k, y⟩ := v
  have c0 : (tE e a ∈ positiveRoots (cs.reindex e) ∧ k < m) ↔ (a ∈ positiveRoots cs ∧ k < m) := and_congr (mem_positiveRoots_tE cs e a) Iff.rfl
  have c1 : ((∃ j', (reindexCol χ e).colour j' = true ∧ tE e a = simpleRoot j') ∨ ∃ i', (reindexCol χ e).colour i' = false ∧ tE e a = -simpleRoot i') ↔
      ((∃ j, χ.colour j = true ∧ a = simpleRoot j) ∨ ∃ i, χ.colour i = false ∧ a = -simpleRoot i) :=
    or_congr (ex_tE (col_tE χ e true) fun i => tE_eq_simpleRoot e a i) (ex_tE (col_tE χ e false) fun i => tE_eq_neg_simpleRoot e a i)
  rw [tv_mk]
  unfold fuR
  dsimp only
  by_cases h0 : a ∈ positiveRoots cs ∧ k < m
  · rw [if_pos h0, if_pos (c0.2 h0)]; rfl
  · rw [if_neg h0, if_neg (fun h => h0 (c0.1 h))]
    by_cases h1 : (∃ j, χ.colour j = true ∧ a = simpleRoot j) ∨ ∃ i, χ.colour i = false ∧ a = -simpleRoot i
    · rw [if_pos h1, if_pos (c1.2 h1), tv_mk, map_neg, map_neg]
    · rw [if_neg h1, if_neg (fun h => h1 (c1.1 h)), tv_mk, prod_reindexCol, prod_reindexCol, rep_tE]

theorem verts_tv (v : FussVtx B) : tv e v ∈ verts (cpfL (cs.reindex e) (reindexCol χ e) m) ↔ v ∈ verts (cpfL cs χ m) := by
  classical
  have h1 : ∀ {A : Type} [LinearOrder A] (X : Finset (Finset A)) (v : A), v ∈ verts X ↔ ({v} : Finset A) ∈ X := fun X v => F18.JoinApi.mem_verts_iff X v
  rw [h1, h1, ← cpfL_tv χ e m {v}, Finset.image_singleton]

/-- the vertices of the two complexes -/
def sg : VT (reindexCol χ e) m ≃ VT χ m :=
  ((tv e).subtypeEquiv fun v => (verts_tv χ e m v).symm).symm

theorem sg_symm (v : VT χ m) : vv ((sg χ e m).symm v) = tv e (vv v) := rfl

theorem sg_vv (v : VT (reindexCol χ e) m) : tv e (vv (sg χ e m v)) = vv v := by rw [← sg_symm, Equiv.symm_apply_apply]

theorem sg_kx (s : Finset (VT (reindexCol χ e) m)) : s ∈ Kx (reindexCol χ e) m ↔ s.image (sg χ e m) ∈ Kx χ m := by
  classical
  rw [mem_Kx, mem_Kx, ← cpfL_tv χ e m, Finset.image_image, Finset.image_image]
  have : s.image vv = s.image (tv e ∘ vv ∘ sg χ e m) := Finset.image_congr fun v _ => (sg_vv χ e m v).symm
  constructor
  · intro h; convert h using 1; rw [this]; ext; simp
  · intro h; convert h using 1; rw [this]; ext; simp

end Re

section Re2

open MILROT FUSS P1OF R3EVEN UCore

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder

variable {B B' W : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : B ≃ B') (m : ℕ)

theorem gC_app (cs : CoxeterSystem M W) (w : W) (z : B → ℂ) (j : B) : LINEZ.gC cs w z j = ∑ l, z l * ((F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot l) j : ℝ) : ℂ) := by
  simp [LINEZ.gC, ContinuousLinearMap.sum_apply, Finset.sum_apply]; rfl

/-- the action of `W` in the renamed coordinates -/
theorem gC_re (w : W) (z : B' → ℂ) : LINEZ.gC (cs.reindex e) w z ∘ e = LINEZ.gC cs w (z ∘ e) := by
  funext j
  change LINEZ.gC (cs.reindex e) w z (e j) = _
  rw [gC_app, gC_app, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← tE_simpleRoot, rep_tE, tE_apply, Equiv.symm_apply_apply]; rfl

/-- a good form in the renamed variables is good -/
theorem good_re {D : ℕ} {Q : MvPolynomial B ℂ} (hQ : IsGood cs D Q) : IsGood (cs.reindex e) D (rename e Q) where
  hom := hQ.hom.rename_isHomogeneous
  inv w z := by rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename, gC_re, hQ.inv]
  crit x hx := by
    have h := hQ.crit (x ∘ e) fun i => by
      have h1 := hx (e i)
      rwa [MvPolynomial.pderiv_rename e.injective, MvPolynomial.eval_rename] at h1
    funext i'
    have h2 := congrFun h (e.symm i')
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at h2

theorem good_re' {D : ℕ} {Q : MvPolynomial B' ℂ} (hQ : IsGood (cs.reindex e) D Q) : IsGood cs D (rename e.symm Q) where
  hom := hQ.hom.rename_isHomogeneous
  inv w z := by
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename, ← hQ.inv w (z ∘ e.symm)]
    congr 1; congr 1
    have h := gC_re (cs := cs) e w (z ∘ e.symm)
    rw [show (z ∘ e.symm) ∘ e = z from funext fun i => congrArg z (e.symm_apply_apply i)] at h
    rw [← h]
    exact funext fun i' => congrArg _ (e.apply_symm_apply i')
  crit x hx := by
    have h := hQ.crit (x ∘ e.symm) fun i' => by
      have h1 := hx (e.symm i')
      rwa [MvPolynomial.pderiv_rename e.symm.injective, MvPolynomial.eval_rename] at h1
    funext i
    have h2 := congrFun h (e i)
    rwa [Function.comp_apply, Equiv.symm_apply_apply] at h2

theorem dg_re : m * (reindexCol χ e).order + 2 = m * χ.order + 2 := by rw [SIGN1JOIN.order_re]

/-- the two groups `W × μ_D` -/
def gr : GG (cs.reindex e) (m * (reindexCol χ e).order + 2) ≃* GG cs (m * χ.order + 2) :=
  MulEquiv.prodCongr (MulEquiv.refl W) (MulEquiv.subgroupCongr (by rw [dg_re χ e m]))

theorem gr_1 (g : GG (cs.reindex e) (m * (reindexCol χ e).order + 2)) : (gr χ e m g).1 = g.1 := rfl

theorem gr_2 (g : GG (cs.reindex e) (m * (reindexCol χ e).order + 2)) : (((gr χ e m g).2 : ℂˣ) : ℂ) = ((g.2 : ℂˣ) : ℂ) := rfl

theorem gr_s2 (g : GG cs (m * χ.order + 2)) : ((((gr χ e m).symm g).2 : ℂˣ) : ℂ) = ((g.2 : ℂˣ) : ℂ) := rfl

theorem lvR1 {D D' : ℕ} {Q : MvPolynomial B ℂ} (hQ : IsGood cs D Q) (hQ' : IsGood (cs.reindex e) D' (rename e Q)) (z : hQ'.Lev) : z.1 ∘ e ∈ hQ.Lev := by
  have h : eval z.1 (rename e Q) = 1 := z.2
  rw [MvPolynomial.eval_rename] at h; exact h

theorem lvR2 {D D' : ℕ} {Q : MvPolynomial B ℂ} (hQ : IsGood cs D Q) (hQ' : IsGood (cs.reindex e) D' (rename e Q)) (z : hQ.Lev) : z.1 ∘ e.symm ∈ hQ'.Lev := by
  have h : eval z.1 Q = 1 := z.2
  change eval _ (rename e Q) = 1
  rw [MvPolynomial.eval_rename, show (z.1 ∘ e.symm) ∘ e = z.1 from funext fun i => congrArg z.1 (e.symm_apply_apply i)]; exact h

/-- the levels -/
def lvR {D D' : ℕ} {Q : MvPolynomial B ℂ} (hQ : IsGood cs D Q) (hQ' : IsGood (cs.reindex e) D' (rename e Q)) : hQ'.Lev ≃ₜ hQ.Lev where
  toFun z := ⟨z.1 ∘ e, lvR1 e hQ hQ' z⟩
  invFun z := ⟨z.1 ∘ e.symm, lvR2 e hQ hQ' z⟩
  left_inv z := Subtype.ext (funext fun i => congrArg z.1 (e.apply_symm_apply i))
  right_inv z := Subtype.ext (funext fun i => congrArg z.1 (e.symm_apply_apply i))
  continuous_toFun := (continuous_pi fun i => (continuous_apply (A := fun _ : B' => ℂ) (e i)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun i => (continuous_apply (A := fun _ : B => ℂ) (e.symm i)).comp continuous_subtype_val).subtype_mk _

/-- **RELABELLING**: the sentence for the system with renamed nodes gives the sentence for the system -/
theorem odd_re (h : OddAt (cs.reindex e) (reindexCol χ e) m) : OddAt cs χ m := by
  obtain ⟨⟨Q0, hQ0⟩, h2⟩ := h
  refine ⟨⟨rename e.symm Q0, dg_re χ e m ▸ good_re' e hQ0⟩, fun Q hQ s => ?_⟩
  have hQ' : IsGood (cs.reindex e) (m * (reindexCol χ e).order + 2) (rename e Q) := (dg_re χ e m).symm ▸ good_re e hQ
  obtain ⟨a', ha', hE⟩ := h2 _ hQ' s
  let σ := sg χ e m
  let φ := gr χ e m
  let a : MulAction (GG cs (m * χ.order + 2)) (VT χ m) :=
    { smul := fun g v => σ (a'.smul (φ.symm g) (σ.symm v))
      one_smul := fun v => by
        change σ (a'.smul (φ.symm 1) (σ.symm v)) = v
        rw [map_one]; exact (congrArg σ (a'.one_smul _)).trans (σ.apply_symm_apply v)
      mul_smul := fun g g' v => by
        change σ (a'.smul (φ.symm (g * g')) (σ.symm v)) = σ (a'.smul (φ.symm g) (σ.symm (σ (a'.smul (φ.symm g') (σ.symm v)))))
        rw [map_mul, σ.symm_apply_apply]; exact congrArg σ (a'.mul_smul _ _ _) }
  have has : ∀ g v, a.smul g v = σ (a'.smul (φ.symm g) (σ.symm v)) := fun g v => rfl
  have hv : ∀ g v, tv e (vv (a.smul g v)) = vv (a'.smul (φ.symm g) (σ.symm v)) := fun g v => sg_vv χ e m _
  have hinv : ∀ (g : GG cs (m * χ.order + 2)), ∀ t ∈ Kx χ m, t.image (a.smul g) ∈ Kx χ m := fun g t ht => by
    have h3 : t.image σ.symm ∈ Kx (reindexCol χ e) m := (sg_kx χ e m _).2 (by
      rw [Finset.image_image, show (sg χ e m ∘ σ.symm : _ → _) = id from funext σ.apply_symm_apply, Finset.image_id]; exact ht)
    have h4 := (sg_kx χ e m _).1 (ha'.inv (φ.symm g) _ h3)
    rw [Finset.image_image, Finset.image_image] at h4
    exact h4
  have ha : IsRot χ m s a :=
    { W := fun g v hg => (tv e).injective (by
        rw [hv, ha'.W (φ.symm g) (σ.symm v) (Subtype.ext (Units.ext ((gr_s2 χ e m g).trans (by rw [hg]; rfl))))]
        rw [sg_symm]; exact fuAct_tv e g.1 (vv v))
      R := fun g v hg hz => by
        have h5 := ha'.R (φ.symm g) (σ.symm v) hg (hz.trans (congrArg (fun d : ℕ => Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) (dg_re χ e m).symm))
        cases s with
        | true =>
          simp only [if_true] at h5 ⊢
          refine (tv e).injective ?_
          rw [hv, h5, sg_symm, fuR_tv]
        | false =>
          simp only [Bool.false_eq_true, if_false] at h5 ⊢
          refine (tv e).injective ?_
          rw [← fuR_tv, hv, h5, sg_symm]
      inv := hinv }
  refine ⟨a, ha, ?_⟩
  letI := a
  letI := a'
  haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨ha.inv⟩
  haveI : GInv (GG (cs.reindex e) (m * (reindexCol χ e).order + 2)) (Kx (reindexCol χ e) m) := ⟨ha'.inv⟩
  change GEquiv (GG cs (m * χ.order + 2)) (R (Kx χ m)) hQ.Lev
  refine ge_iso φ (rH σ (sg_kx χ e m)) (rH_smul φ σ (sg_kx χ e m) fun g v => ?_) (lvR e hQ hQ') (fun g y => Subtype.ext ?_) hE
  · change σ (a'.smul g v) = σ (a'.smul (φ.symm (φ g)) (σ.symm (σ v)))
    rw [φ.symm_apply_apply, σ.symm_apply_apply]
  · change (g • y.1) ∘ e = φ g • (y.1 ∘ e)
    rw [gg_smul, gg_smul, gr_2, gr_1, ← gC_re]; rfl

end Re2

section Join

open UCore

/-- the sentence for every finite Coxeter system of the named type `T`, every two-colouring, at the level `m` -/
def TypeOdd (T : TypeName) (m : ℕ) : Prop :=
  ∀ M : CoxeterMatrix (Fin T.rank), HasEntries T M → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs), OddAt cs χ m

theorem to_mat {T : TypeName} {m : ℕ} (M₀ : CoxeterMatrix (Fin T.rank)) (h0 : HasEntries T M₀) (h : ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M₀ W) (χ : Bicolouring cs), OddAt cs χ m) : TypeOdd T m := by
  intro M hM
  have : M = M₀ := by
    apply CoxeterMatrix.ext
    ext i j
    exact (hM i j).trans (h0 i j).symm
  rw [this]; exact h

theorem of_join {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} (h : MILJOIN.JoinAt cs χ m) : OddAt cs χ m := ⟨h.1, h.2.1⟩

end Join

end OddJoin

end
