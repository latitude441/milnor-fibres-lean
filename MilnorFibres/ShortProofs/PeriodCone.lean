/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.RealLocus
import Library.MilnorSteps.FacetBasis
import Library.MilnorTools.FermatFibBouquet

/-!
# Proposition 3.7: the period cone

From the paper on parking complexes and Milnor fibres of reflection groups. `K = Ψ(C_1) \ {0}` (Definition 3.6). (1) `K` is closed in `V_ℂ \ {0}` and stable under `G = W × μ_D` and under scaling by positive numbers. (2) `exp(2πi/D)` acts on `Δ = CPF^(m)(W)` as the rotation `R`; then `|Δ|` and `K`
are `G`-homotopy equivalent, and `K/ℝ_{>0}` is `G`-homeomorphic to `|Δ|`. (3) `K` is in `Σ^(m)(W)`.

HAND PROOF.
(1) `C_1` is a finite union of closed cones, so it is closed; it is stable under `W` and under `exp(2πi/D)`, because these permute the vectors `ρ_1(v)` and the facets. `Ψ` commutes with `W` and with `exp(πi/D)` and is a homeomorphism with `Ψ(r^κ z) = r Ψ(z)`. So `Ψ(C_1)` is closed and stable under `G`
and under positive factors.
(2) Each point of `C_1 \ {0}` is in exactly one way a sum of the `ψ_v ρ_1(v)` with positive `ψ_v` over a face. So `C_1 \ {0} = |Δ| × ℝ_{>0}`, with `G`. This gives the `G`-homotopy equivalence. For the second part: the map `|Δ| → C_1 \ {0} → K → K/ℝ_{>0}` is continuous, a bijection, and commutes with
`G`, because `Ψ` maps rays to rays. `|Δ|` is compact. The quotient is Hausdorff, because it embeds in the unit sphere by `z ↦ z/|z|`. So the map is a homeomorphism.
(3) `cone_sig`: the regular points of `K` are in `Σ` by Theorem 3.5 (2); they are dense in `K`; `Σ` is closed by Lemma 3.4.

FIDELITY. `period_cone` is for each finite irreducible `W`, `m ≥ 2`, and each pair `(R, Φ')` with `IsPR cs χ st m R Φ'`; `Ψ` is the inverse of `Φ'`. By `Z3Per.thm_period` such a pair exists, and it is the pair of Theorem 3.5; so the statement is for the `Ψ` of Theorem 3.5, and `R` is the real structure there. The
first line of the conclusion identifies `SETCMP.KC` with the set `K` of Definition 3.6, in the coordinates of `V_ℂ` at the simple roots. Closed in `V_ℂ \ {0}`: the preimage in the subtype of the points not `0` is closed. `GG cs D` is `W × μ_D`, `rootsOfUnity D`, and `(w, z)` acts on `V_ℂ` as `z w`. `VT χ m`
are the vertices, `rc` the vectors `ρ_1(v)`; the action of `G` on the vertices is fixed by the clause `ρ_1(g v) = g ρ_1(v)`, as `ρ_1` is injective; so `exp(2πi/D)` acts as the `R` of the paper by the law `ζ² ρ_1(v) = ρ_1(R v)` of Theorem 2.1. `HXP3T95HT.R (Kx χ m)` is the realisation `|Δ|`, `KK` is `K` with its
`G`-action, `GEquiv` is `G`-homotopy equivalence, `Ray (KK ..)` is the quotient `K/ℝ_{>0}` with the quotient topology. No theorem of a paper is a hypothesis. The proof is uniform in `W`. No difference from the paper.

READER VERDICTS

* `period_cone`: SAME as the printed statement 3.6: Item 1: the set used is Psi(C_1) without 0. The maps are a hypothesis here, and `thm_period` gives them. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `period_cone`: SAME as the printed statement 3.7: Items 2 to 4 are parts (1), (2), (3): the print also claims only the inclusion of K in Sigma. The maps are a hypothesis here, and `thm_period` gives them. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace MilnorFibres.PeriodCone

/-! ## The rays of a cone -/
section Abs
open Set Topology Function N3REC HXP3T95HT N3LAT MILROT
variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [DistribMulAction G Z] [SMulCommClass G ℝ Z] [ContinuousConstSMul G Z]

/-- two points are on the same ray -/
def raySet (C : SubMulAction G Z) : Setoid C where
  r z z' := ∃ r : ℝ, 0 < r ∧ z'.1 = r • z.1
  iseqv := ⟨fun z => ⟨1, one_pos, (one_smul _ _).symm⟩, fun {z z'} ⟨r, hr, h⟩ => ⟨r⁻¹, inv_pos.2 hr, by rw [h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩,
    fun {z z' z''} ⟨r, hr, h⟩ ⟨s, hs, h'⟩ => ⟨s * r, mul_pos hs hr, by rw [h', h, smul_smul]⟩⟩

/-- the space `C / ℝ_{>0}` of the rays of `C`, with the quotient topology -/
def Ray (C : SubMulAction G Z) : Type := Quotient (raySet C)
instance (C : SubMulAction G Z) : TopologicalSpace (Ray C) := inferInstanceAs (TopologicalSpace (Quotient (raySet C)))
/-- the ray of a point -/
def Ray.mk {C : SubMulAction G Z} (z : C) : Ray C := Quotient.mk (raySet C) z
theorem Ray.mk_c {C : SubMulAction G Z} : Continuous (Ray.mk (C := C)) := continuous_quotient_mk'
theorem Ray.eq {C : SubMulAction G Z} {z z' : C} : Ray.mk z = Ray.mk z' ↔ ∃ r : ℝ, 0 < r ∧ z'.1 = r • z.1 := Quotient.eq (r := raySet C)
/-- `G` acts on the rays -/
instance (C : SubMulAction G Z) : MulAction G (Ray C) where
  smul g := Quotient.map (sa := raySet C) (sb := raySet C) (fun z => g • z) (by
    rintro z z' ⟨r, hr, h⟩
    exact ⟨r, hr, by change g • z'.1 = r • g • z.1; rw [h, smul_comm]⟩)
  one_smul x := by
    induction x using Quotient.inductionOn with
    | _ z => exact congrArg (Quotient.mk (raySet C)) (one_smul G z)
  mul_smul g g' x := by
    induction x using Quotient.inductionOn with
    | _ z => exact congrArg (Quotient.mk (raySet C)) (mul_smul g g' z)
theorem Ray.smul_mk {C : SubMulAction G Z} (g : G) (z : C) : g • Ray.mk z = Ray.mk (g • z) := rfl

variable {V : Type} [Fintype V] [DecidableEq V] [MulAction G V] {L : Finset (Finset V)} [GInv G L]

/-- the realization of a complex is `G`-homeomorphic to the space of the rays of the cone over it -/
theorem cplx_ray (ρ : V → Z) (hρ : ∀ (g : G) v, ρ (g • v) = g • ρ v) (h0 : ∅ ∈ L)
    (uq : ∀ s ∈ L, ∀ t ∈ L, ∀ a b : V → ℝ, (∀ v, 0 ≤ a v) → (∀ v, 0 ≤ b v) → (∀ v, v ∉ s → a v = 0) → (∀ v, v ∉ t → b v = 0) → ∑ v, a v • ρ v = ∑ v, b v • ρ v → a = b)
    (C : SubMulAction G Z) (hC : ∀ z, z ∈ C ↔ z ≠ 0 ∧ ∃ s ∈ L, z ∈ F74.coneOf ρ s) :
    ∃ e : R L ≃ₜ Ray C, ∀ x (h : ∑ v, x.1 v • ρ v ∈ C), e x = Ray.mk ⟨_, h⟩ := by
  haveI := co_compact (L := L)
  let F0 : R L → Z := fun x => ∑ v, x.1 v • ρ v
  have F0c : Continuous F0 := continuous_finsetSum _ fun v _ => ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  have F0ne : ∀ x, F0 x ≠ 0 := fun x h => by
    obtain ⟨a, b, s, hs, c⟩ := mem_co.1 x.2
    have h1 := uq s hs ∅ h0 x.1 (fun _ => 0) a (fun _ => le_rfl) c (fun _ _ => rfl) (h.trans (by simp))
    rw [h1] at b; simp at b
  have F0C : ∀ x, F0 x ∈ C := fun x => by
    obtain ⟨a, b, s, hs, c⟩ := mem_co.1 x.2
    refine (hC _).2 ⟨F0ne x, s, hs, x.1, fun v _ => a v, ?_⟩
    exact (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [c v hv, zero_smul]).symm
  have Cp : ∀ z ∈ C, ∀ r : ℝ, 0 < r → r • z ∈ C := fun z hz r hr => by
    obtain ⟨h1, s, hs, l, hl, e⟩ := (hC z).1 hz
    exact (hC _).2 ⟨smul_ne_zero hr.ne' h1, s, hs, fun v => r * l v, fun v hv => mul_nonneg hr.le (hl v hv), by rw [e, Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [mul_smul]⟩
  have Cne : ∀ z : C, z.1 ≠ 0 := fun z => ((hC z.1).1 z.2).1
  let S : Type := {z : Z // z ∈ C ∧ ‖z‖ = 1}
  have np : ∀ z : C, 0 < ‖z.1‖ := fun z => norm_pos_iff.2 (Cne z)
  let n : C → S := fun z => ⟨‖z.1‖⁻¹ • z.1, Cp _ z.2 _ (inv_pos.2 (np z)), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (np z).ne']⟩
  have nc : Continuous n := (((continuous_norm.comp continuous_subtype_val).inv₀ fun z => (np z).ne').smul continuous_subtype_val).subtype_mk _
  -- the rays are the unit vectors
  let j : Ray C ≃ₜ S :=
    { toFun := Quotient.lift (s := raySet C) n (by
        rintro z z' ⟨r, hr, h⟩
        refine Subtype.ext ?_
        change ‖z.1‖⁻¹ • z.1 = ‖z'.1‖⁻¹ • z'.1
        rw [h, norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one])
      invFun := fun z => Ray.mk ⟨z.1, z.2.1⟩
      left_inv := fun x => by
        induction x using Quotient.inductionOn with
        | _ z => exact Ray.eq.2 ⟨‖z.1‖, np z, by change z.1 = ‖z.1‖ • ‖z.1‖⁻¹ • z.1; rw [smul_smul, mul_inv_cancel₀ (np z).ne', one_smul]⟩
      right_inv := fun z => Subtype.ext (by change ‖z.1‖⁻¹ • z.1 = z.1; rw [z.2.2, inv_one, one_smul])
      continuous_toFun := nc.quotient_lift _
      continuous_invFun := Ray.mk_c.comp (continuous_subtype_val.subtype_mk _) }
  let q : R L → S := fun x => n ⟨F0 x, F0C x⟩
  have qc : Continuous q := nc.comp (F0c.subtype_mk _)
  have gp : ∀ x, 0 < ‖F0 x‖ := fun x => norm_pos_iff.2 (F0ne x)
  have qi : Injective q := fun x y h => by
    have h1 : ‖F0 x‖⁻¹ • F0 x = ‖F0 y‖⁻¹ • F0 y := congrArg Subtype.val h
    obtain ⟨a, b, s, hs, c⟩ := mem_co.1 x.2
    obtain ⟨a', b', s', hs', c'⟩ := mem_co.1 y.2
    have px := inv_pos.2 (gp x)
    have py := inv_pos.2 (gp y)
    have h2 := uq s hs s' hs' (fun v => ‖F0 x‖⁻¹ * x.1 v) (fun v => ‖F0 y‖⁻¹ * y.1 v) (fun v => mul_nonneg px.le (a v)) (fun v => mul_nonneg py.le (a' v))
      (fun v hv => by change _ * _ = _; rw [c v hv, mul_zero]) (fun v hv => by change _ * _ = _; rw [c' v hv, mul_zero]) (by
        have e : ∀ (r : ℝ) (x : V → ℝ), ∑ v, (r * x v) • ρ v = r • ∑ v, x v • ρ v := fun r x => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [mul_smul]
        rw [e, e]; exact h1)
    have h3 : ‖F0 x‖⁻¹ = ‖F0 y‖⁻¹ := by
      have := congrArg (fun a : V → ℝ => ∑ v, a v) h2
      simp only [← Finset.mul_sum] at this
      rw [b, b', mul_one, mul_one] at this; exact this
    refine Subtype.ext (funext fun v => ?_)
    have h4 := congrFun h2 v
    change ‖F0 x‖⁻¹ * x.1 v = ‖F0 y‖⁻¹ * y.1 v at h4
    rw [h3] at h4
    exact mul_left_cancel₀ py.ne' h4
  have qs : Surjective q := fun z => by
    obtain ⟨h1, s, hs, l, hl, e⟩ := (hC z.1).1 z.2.1
    let l' : V → ℝ := fun v => if v ∈ s then l v else 0
    have l0 : ∀ v, 0 ≤ l' v := fun v => by change 0 ≤ if v ∈ s then l v else 0; split_ifs with h; exacts [hl v h, le_rfl]
    have l1 : ∀ v, v ∉ s → l' v = 0 := fun v hv => if_neg hv
    have e' : z.1 = ∑ v, l' v • ρ v := by
      rw [e]
      refine (Finset.sum_congr rfl fun v hv => ?_).trans (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [l1 v hv, zero_smul])
      change _ = (if v ∈ s then l v else 0) • ρ v
      rw [if_pos hv]
    have lp : 0 < ∑ v, l' v := by
      refine (Finset.sum_nonneg fun v _ => l0 v).lt_of_ne fun h => h1 ?_
      rw [e']
      exact Finset.sum_eq_zero fun v _ => by rw [(Finset.sum_eq_zero_iff_of_nonneg fun v _ => l0 v).1 h.symm v (Finset.mem_univ v), zero_smul]
    let x : R L := ⟨fun v => (∑ v, l' v)⁻¹ * l' v, mem_co.2 ⟨fun v => mul_nonneg (inv_nonneg.2 lp.le) (l0 v), by rw [← Finset.mul_sum, inv_mul_cancel₀ lp.ne'], s, hs, fun v hv => by rw [l1 v hv, mul_zero]⟩⟩
    have e2 : F0 x = (∑ v, l' v)⁻¹ • z.1 := by
      rw [e', Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ => by change (_ * _) • _ = _; rw [mul_smul]
    refine ⟨x, Subtype.ext ?_⟩
    change ‖F0 x‖⁻¹ • F0 x = z.1
    rw [e2, norm_smul, z.2.2, mul_one, norm_inv, Real.norm_of_nonneg lp.le, inv_inv, smul_smul, mul_inv_cancel₀ lp.ne', one_smul]
  let h : R L ≃ₜ S := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q ⟨qi, qs⟩) qc
  refine ⟨h.trans j.symm, fun x hx => ?_⟩
  change j.symm (q x) = _
  rw [Homeomorph.symm_apply_eq]; rfl

theorem cplx_ray_eqv (ρ : V → Z) (hρ : ∀ (g : G) v, ρ (g • v) = g • ρ v) {C : SubMulAction G Z} {e : R L ≃ₜ Ray C} (h : ∀ x (h : ∑ v, x.1 v • ρ v ∈ C), e x = Ray.mk ⟨_, h⟩) (hC : ∀ x : R L, ∑ v, x.1 v • ρ v ∈ C)
    (g : G) (x : R L) : e (g • x) = g • e x := by
  rw [h _ (hC _), h _ (hC x), Ray.smul_mk]
  congr 1
  refine Subtype.ext ?_
  change ∑ v, x.1 (g⁻¹ • v) • ρ v = g • ∑ v, x.1 v • ρ v
  rw [Finset.smul_sum, ← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm V)]
  refine Finset.sum_congr rfl fun v _ => ?_
  change x.1 (g⁻¹ • g • v) • ρ (g • v) = _
  rw [inv_smul_smul, hρ, ← smul_comm g]

omit [Finite G] [ContinuousConstSMul G Z] in
/-- a homeomorphism that maps rays to rays gives a homeomorphism of the spaces of rays -/
theorem ray_homeo {C C' : SubMulAction G Z} (e : C ≃ₜ C') (h : ∀ z z' : C, (∃ r : ℝ, 0 < r ∧ z'.1 = r • z.1) ↔ ∃ r : ℝ, 0 < r ∧ (e z').1 = r • (e z).1) :
    ∃ f : Ray C ≃ₜ Ray C', ∀ z, f (Ray.mk z) = Ray.mk (e z) :=
  ⟨{ toFun := Quotient.map (sa := raySet C) (sb := raySet C') e fun z z' h' => (h z z').1 h'
     invFun := Quotient.map (sa := raySet C') (sb := raySet C) e.symm fun z z' h' => (h _ _).2 (by rw [e.apply_symm_apply, e.apply_symm_apply]; exact h')
     left_inv := fun x => by
       induction x using Quotient.inductionOn with
       | _ z => exact congrArg (Quotient.mk (raySet C)) (e.symm_apply_apply z)
     right_inv := fun x => by
       induction x using Quotient.inductionOn with
       | _ z => exact congrArg (Quotient.mk (raySet C')) (e.apply_symm_apply z)
     continuous_toFun := e.continuous.quotient_map' _
     continuous_invFun := e.symm.continuous.quotient_map' _ }, fun z => rfl⟩
end Abs

/-! ## Regular points of the cone -/
section Reg
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open SOLM (IsSolm)
open HREALM (IsRealFormm)
open ORTHM (IsFramem)
open HOLM (FlatCo)
open ODDPLAN (uS)
open Z3Flat
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
variable {R : Reg cs → Set ((B → ℂ) → ℂ)}
open Z3Per MilnorFibres.RealLocus
section
variable (hM : IsIrreducible M) (χ) (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
include hM hst hm2 in
/-- at a regular point of the cone all real flat functions are real -/
theorem cone_real {Φ' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') (e : Reg cs) (h : Φ' e.1 ∈ SETCMP.Cone1 cs χ st m) : ∀ f ∈ R e, (f (vc cs e.1)).im = 0 := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A, hA, lam, hl, h⟩ := h
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hF.clu
  have hfl := cone_flat χ hM hm2 hst hA hl hF hx
  rw [← h] at hfl
  obtain ⟨g, hg, hgR, hgv⟩ := hP.perR e C y f (A : Set Cl) x hF hx ⟨_, hfl⟩
  have hv := hgv.self_of_nhds _ hfl
  intro φ hφ
  obtain ⟨c, hc⟩ := real_span hP.real.form hg hgR hφ
  rw [hc.self_of_nhds, ← hv, Complex.im_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [← Complex.ofReal_mul, Complex.ofReal_im]
end

/-- the period cone lies in `Σ`: clause (3) of Proposition 3.7 -/
theorem cone_sig (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {R : Reg cs → Set ((B → ℂ) → ℂ)} {Φ' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') :
    SETCMP.KC cs χ st m Φ' ⊆ Sig cs χ m R := by
  rintro z ⟨-, e, he, rfl⟩
  obtain ⟨Φ, hΦ, -, -, -⟩ := EXTENDM.restr hP.hol
  have h1 := SETCMP.cone_dense hM χ hm2 hst hΦ (show e ∈ SETCMP.K1 cs χ st m Φ' from he)
  refine (sig_closed hM hP.real.form).closure_subset_iff.2 ?_ h1
  rintro _ ⟨e', rfl, he'⟩
  obtain ⟨r, hr, h2⟩ := small_ex cs (vc cs e'.1)
  have hN : Nice cs (Metric.ball (vc cs e'.1) r) := ⟨Metric.isOpen_ball, convex_ball _ _, nm_iff.2 fun z hz b hb => h2 z hz b hb (pr_ne cs hb e'.2)⟩
  have h3 := Metric.mem_ball_self (x := vc cs e'.1) hr
  refine (sig_iff hM hP.real.form hN (subset_closure h3)).2 fun f hf => ⟨(f (vc cs e'.1)).re, ?_⟩
  have h4 := cone_real χ hM hm2 hst hP e' he' f (hf.2 e' h3)
  rw [show ((f (vc cs e'.1)).re : ℂ) = f (vc cs e'.1) from Complex.ext rfl (by simp [h4])]
  exact ((hf.1 _ h3).1.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
end Reg

/-! ## Proposition 3.7 -/
section Main
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open N3REC HXP3T95HT MILROT Z3Flat Z3Per MilnorFibres.RealLocus
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {m : ℕ}
variable (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm2 hst in
theorem Ps_scale {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') {s : ℝ} (hs : 0 < s) (z : B → ℂ) : ∃ r : ℝ, 0 < r ∧ (Ps Φ').symm (s • z) = r • (Ps Φ').symm z := by
  have hk : (0 : ℝ) < ((m : ℝ) * χ.order + 2) / 2 := by positivity
  refine ⟨s ^ (((m : ℝ) * χ.order + 2) / 2)⁻¹, Real.rpow_pos_of_pos hs _, ?_⟩
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  have h1 : ∀ e, (Ps Φ').symm (vc cs e) = vc cs (Φ'.symm e) := fun e => by rw [Homeomorph.symm_apply_eq, Ps_vc, Homeomorph.apply_symm_apply]
  have h2 : ∀ (r : ℝ) (e : VC cs), r • vc cs e = vc cs (r • e) := fun r e => by rw [vc_rsmul]; ext i; simp
  change (Ps Φ').symm (s • vc cs e) = _ • (Ps Φ').symm (vc cs e)
  rw [h2, h1, h1, h2, ← radial' χ hM hm2 hst hH (Real.rpow_pos_of_pos hs _), ← Real.rpow_mul hs.le, inv_mul_cancel₀ hk.ne', Real.rpow_one]

/-- **Proposition 3.7.** Hand proof and fidelity: the head of the file. -/
theorem period_cone {R : Reg cs → Set ((B → ℂ) → ℂ)} {Φ' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') :
    -- the period cone is `Ψ(C_1)` without `0`, `Ψ` the inverse of `Φ'`
    SETCMP.KC cs χ st m Φ' = vc cs '' (Φ'.symm '' SETCMP.Cone1 cs χ st m) \ {0} ∧
    -- (1)
    (IsClosed ((↑) ⁻¹' SETCMP.KC cs χ st m Φ' : Set {z : B → ℂ // z ≠ 0}) ∧
      (∀ (g : GG cs (m * χ.order + 2)), ∀ z ∈ SETCMP.KC cs χ st m Φ', g • z ∈ SETCMP.KC cs χ st m Φ') ∧ ∀ r : ℝ, 0 < r → ∀ z ∈ SETCMP.KC cs χ st m Φ', (r : ℂ) • z ∈ SETCMP.KC cs χ st m Φ') ∧
    -- (2)
    (letI := vtA hM χ hm2
     haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨fun g _ hs => mvx_kx hM χ hm2 g hs⟩
     (∀ (g : GG cs (m * χ.order + 2)) (v : VT χ m), rc χ (m := m) (vv (g • v)) = g • rc χ (m := m) (vv v)) ∧
     N3REC.GEquiv (GG cs (m * χ.order + 2)) (HXP3T95HT.R (Kx χ m)) (KK hM χ hm2 hst hP.hol) ∧
     ∃ e : HXP3T95HT.R (Kx χ m) ≃ₜ Ray (KK hM χ hm2 hst hP.hol), ∀ (g : GG cs (m * χ.order + 2)) x, e (g • x) = g • e x) ∧
    -- (3)
    SETCMP.KC cs χ st m Φ' ⊆ Sig cs χ m R := by
  have hH := hP.hol
  refine ⟨?_, ⟨?_, fun g z hz => KC_G hM χ hm2 hst hH g hz, fun r hr z hz => KC_real hM χ hm2 hst hH hr hz⟩, ⟨fun g v => mvx_rc hM χ hm2 g v, cpf_cone hM χ hm2 hst hH, ?_⟩, cone_sig hM χ hm2 hst hP⟩
  · ext z
    constructor
    · rintro ⟨h0, e, he, rfl⟩
      exact ⟨⟨e, ⟨Φ' e, he, Φ'.symm_apply_apply e⟩, rfl⟩, h0⟩
    · rintro ⟨⟨e, ⟨e', he', rfl⟩, rfl⟩, h0⟩
      exact ⟨h0, Φ'.symm e', by change Φ' (Φ'.symm e') ∈ SETCMP.Cone1 cs χ st m; rw [Homeomorph.apply_symm_apply]; exact he', rfl⟩
  · have h1 := (KC_closed hM χ hm2 hst hH).preimage (continuous_subtype_val (p := fun z : B → ℂ => z ≠ 0))
    convert h1 using 1
    ext z
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left z.2⟩
  · letI := vtA hM χ hm2
    haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨fun g _ hs => mvx_kx hM χ hm2 g hs⟩
    haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
    have uq := fun s (hs : s ∈ Kx χ m) t (ht : t ∈ Kx χ m) a b a0 b0 a1 b1 e => kx_uq hM χ hm2 hs ht (a := a) (b := b) a0 b0 a1 b1 e
    obtain ⟨e₁, h₁⟩ := cplx_ray (G := GG cs (m * χ.order + 2)) (L := Kx χ m) (fun v => rc χ (m := m) (vv v)) (fun g v => mvx_rc hM χ hm2 g v) (kx_empty hM χ hm2) uq (CC hM χ hm2 hst hH) (CC_iff hM χ hm2 hst hH)
    obtain ⟨F, hF, -⟩ := cplx_he (G := GG cs (m * χ.order + 2)) (L := Kx χ m) (fun v => rc χ (m := m) (vv v)) (fun g v => mvx_rc hM χ hm2 g v) (kx_empty hM χ hm2) uq (CC hM χ hm2 hst hH) (CC_iff hM χ hm2 hst hH)
    have he : ∀ z : KK hM χ hm2 hst hH, Ps Φ' z.1 ∈ CC hM χ hm2 hst hH := fun z => by
      change (Ps Φ').symm (Ps Φ' z.1) ∈ KK hM χ hm2 hst hH; rw [Homeomorph.symm_apply_apply]; exact z.2
    let e : CC hM χ hm2 hst hH ≃ₜ KK hM χ hm2 hst hH :=
      { toFun := fun z => ⟨(Ps Φ').symm z.1, z.2⟩
        invFun := fun z => ⟨Ps Φ' z.1, he z⟩
        left_inv := fun z => Subtype.ext ((Ps Φ').apply_symm_apply _)
        right_inv := fun z => Subtype.ext ((Ps Φ').symm_apply_apply _)
        continuous_toFun := ((Ps Φ').symm.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((Ps Φ').continuous.comp continuous_subtype_val).subtype_mk he }
    have hk : (0 : ℝ) < ((m : ℝ) * χ.order + 2) / 2 := by positivity
    obtain ⟨f, hf⟩ := ray_homeo e fun z z' => by
      constructor
      · rintro ⟨s, hs, h⟩
        obtain ⟨r, hr, h'⟩ := Ps_scale χ hM hm2 hst hH hs z.1
        exact ⟨r, hr, by change (Ps Φ').symm z'.1 = r • (Ps Φ').symm z.1; rw [h, h']⟩
      · rintro ⟨r, hr, h⟩
        have h2 : (Ps Φ').symm z'.1 = r • (Ps Φ').symm z.1 := h
        have hs := Real.rpow_pos_of_pos hr (((m : ℝ) * χ.order + 2) / 2)
        refine ⟨_, hs, (Ps Φ').symm.injective ?_⟩
        rw [h2]
        obtain ⟨y, hy⟩ := (vcH cs).surjective z.1
        have h3 : ∀ e, (Ps Φ').symm (vc cs e) = vc cs (Φ'.symm e) := fun e => by rw [Homeomorph.symm_apply_eq, Ps_vc, Homeomorph.apply_symm_apply]
        have h4 : ∀ (r : ℝ) (e : VC cs), r • vc cs e = vc cs (r • e) := fun r e => by rw [vc_rsmul]; ext i; simp
        rw [← hy]
        change r • (Ps Φ').symm (vc cs y) = (Ps Φ').symm (_ • vc cs y)
        rw [h4, h3, h3, h4, radial' χ hM hm2 hst hH hr]
    refine ⟨e₁.trans f, fun g x => ?_⟩
    have hC : ∀ x : HXP3T95HT.R (Kx χ m), ∑ v, x.1 v • rc χ (m := m) (vv v) ∈ CC hM χ hm2 hst hH := fun x => by rw [← hF x]; exact (F x).2
    have k1 := cplx_ray_eqv (G := GG cs (m * χ.order + 2)) (fun v => rc χ (m := m) (vv v)) (fun g v => mvx_rc hM χ hm2 g v) h₁ hC g x
    change f (e₁ (g • x)) = g • f (e₁ x)
    rw [k1]
    generalize e₁ x = y
    induction y using Quotient.inductionOn with
    | _ z =>
      change f (g • Ray.mk z) = g • f (Ray.mk z)
      rw [Ray.smul_mk, hf, hf, Ray.smul_mk]
      exact congrArg Ray.mk (Subtype.ext (Psi_G χ hH g z.1))
end Main
end MilnorFibres.PeriodCone
end
#print axioms MilnorFibres.PeriodCone.period_cone
