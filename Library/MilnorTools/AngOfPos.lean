/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.HopfGeTwo
import Library.MilnorTools.SpecialPt

/-!
# From an angle function on the period cone to the equivalence with the Milnor fibre

HAND PROOF. (1) `ang_red`, the general reduction. `F` is a form of degree `D` on a complex representation `Z` of a finite group `G`, invariant, with no critical point off 0. `K` is an invariant cone without 0, `F` is not 0 on `K`, and `F = |F| exp(iθ)` on `K` with a
continuous function `θ`. There is an equivariant retraction `ρ` of `Z` with `ρ(z) ∈ K` when `ρ(z) ≠ 0`, and `ρ(z) = 0` with `z ≠ 0` only for `z = η y`, `y ∈ K`, `η^D = -1`. As `F` is invariant, `θ(g x) - θ(x)` is a multiple of `2π`, and `θ` is invariant because `G` is finite
(`ang_inv`). `ang_ext` extends `θ` to all `z ≠ 0`, constant along the unit scalars. The map `f(x) = exp(-iθ(x)/D) x` goes from `K` to the set `U` where `Re F > 0`. The map `r(y) = ρ(exp(iθ(y)/D) y)` goes back: if it were 0, then `y = η exp(-iθ(k)/D) k` with `k ∈ K`, so
`F(y) = -|F(k)|`, against `Re F(y) > 0`. Both maps are equivariant, and `r f = 1`. For each subgroup the fixed sets of `K` and of the level of `F` are both empty or are wedges of the same number of spheres of the same dimension (hypothesis `hc`). So `f` is an equivariant homotopy
equivalence (`core3`). (2) `cpf_KE`: the complex is equivariantly equivalent to the period cone. The rays of the vertices span the cone over the complex, the cone deforms to the complex (`cplx_he`), and the period map is an equivariant homeomorphism between the two cones. (3)
`plane_red`: use (1) in the fixed space of a subgroup `H` of complex dimension at least 2, with the group `N(H)/H`. The hypotheses hold: the retraction `rE` commutes with the group, so it keeps the fixed space; the scalars `μ_D` are in the group (`mu_ex`); the cone is connected, because
it is a wedge of spheres of dimension at least 1; and a fixed set of a subgroup of `N(H)/H` is the fixed set of a subgroup of `G` (`fx_two`), so the counts of spheres on the two sides agree. (4) `near`: the form with the angle function can have critical points. Let `f` be a form without
critical points and `g` the form with the angle function. On the line `f + z (g - f)` only finitely many members have a critical point. Near `z = 1` the member is `g u` on the cone with `Re u > 0`, because `f/g` is bounded there (`bdd`). So some member without critical points has the angle
function `θ + arg u`. (5) `milrotplane_of`: put (3) and (4) together, and use that the levels of two forms without critical points and of the same degree are equivariantly equivalent (`om_same`).

FIDELITY. This is a support file. It states no printed result of the paper. `PLANEANG` (the existence of the angle function for planes) is a hypothesis of the last two theorems. It is not proved in this file.
-/

set_option autoImplicit false

set_option linter.all false

noncomputable section

namespace Fr1M

open MILROT Set Topology Function N3REC

open scoped ContinuousMap

section Abs

variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
  [DistribMulAction G Z] [SMulCommClass G ℝ Z] [SMulCommClass G ℂ Z] [ContinuousConstSMul G Z] {D : ℕ} {F : Z → ℂ} (hF : GoodF G D F)

/-- **THE REDUCTION ON AN ABSTRACT REPRESENTATION.** `K` is an invariant cone with an equivariant retraction `ρ` of the space, whose zeros are in `η K`, `η^D = -1`; the good form `F` has a continuous angle function on `K`. -/
theorem ang_red (K : SubMulAction G Z) (K0 : ∀ z ∈ K, z ≠ 0) (Kcl : IsClosed (insert 0 (K : Set Z))) (hpc : PreconnectedSpace K)
    (circ : ∀ z ∈ K, ∀ u : ℂ, ‖u‖ = 1 → u • z ∈ K → u ^ D = 1) (muD : ∀ u : ℂ, u ^ D = 1 → ∃ n : G, ∀ z : Z, n • z = u • z)
    (ρ : Z → Z) (ρc : Continuous ρ) (ρG : ∀ (g : G) z, ρ (g • z) = g • ρ z) (ρid : ∀ z ∈ K, ρ z = z) (ρm : ∀ z, ρ z ≠ 0 → ρ z ∈ K)
    (η : ℂ) (hη : ‖η‖ = 1) (hηD : η ^ D = -1) (ρ0 : ∀ z, z ≠ 0 → ρ z = 0 → ∃ y ∈ K, z = η • y)
    (th : C(K, ℝ)) (h0 : ∀ x : K, F x.1 ≠ 0) (hth : ∀ x : K, F x.1 = (‖F x.1‖ : ℂ) * Complex.exp ((th x : ℂ) * Complex.I))
    (hc : ∀ H : Subgroup G, SameW (Fx H K) (Fx H hF.M)) : GEquiv G K hF.M := by
  have hD := hF.hD
  have hinv : ∀ (g : G) (x : K), th (g • x) = th x := ang_inv (X := K) th fun g x => by
    have e1 : F (g • x).1 = F x.1 := hF.inv g x.1
    have e2 := hth (g • x)
    rw [e1] at e2
    have e3 := (hth x).symm.trans e2
    have e4 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))) e3
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e4.symm
    refine ⟨k, ?_⟩
    have e5 : ((th (g • x) : ℝ) : ℂ) = ((th x + k * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hk]; push_cast; ring
    exact_mod_cast e5
  obtain ⟨θ, t1, t2, t3⟩ := ang_ext K K0 Kcl th hinv fun x u hu h => by
    obtain ⟨n, hn⟩ := muD u (circ x.1 x.2 u hu h)
    have h2 : (⟨u • x.1, h⟩ : K) = n • x := Subtype.ext (hn x.1).symm
    rw [h2, hinv]
  have t2' : ∀ (u : ℂ) (hu : ‖u‖ = 1) (z : Z) (hz : z ≠ 0) (h' : u • z ≠ 0), θ ⟨u • z, h'⟩ = θ ⟨z, hz⟩ := fun u hu z hz h' => t2 ⟨u, mem_sphere_zero_iff_norm.2 hu⟩ ⟨z, hz⟩
  have fv : ∀ x : K, F (tw D (-(th x)) • x.1) = (‖F x.1‖ : ℂ) := fun x => by
    rw [hF.hom, tw_pow hD]
    conv_lhs => rw [hth x]
    rw [mul_left_comm, ← Complex.exp_add]
    have : ((-(th x) : ℝ) : ℂ) * Complex.I + (th x : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  have fU : ∀ x : K, tw D (-(th x)) • x.1 ∈ hF.U := fun x => by
    change 0 < (F (tw D (-(th x)) • x.1)).re
    rw [fv, Complex.ofReal_re]; exact norm_pos_iff.2 (h0 x)
  let f : C(K, hF.U) := ⟨fun x => ⟨tw D (-(th x)) • x.1, fU x⟩, (((tw_cont _).comp th.continuous.neg).smul continuous_subtype_val).subtype_mk fU⟩
  have hf : Eqv G f := fun g x => Subtype.ext (by
    change tw D (-(th (g • x))) • g • x.1 = g • tw D (-(th x)) • x.1
    rw [hinv, smul_comm g])
  let q : hF.U → Z := fun y => tw D (θ ⟨y.1, hF.U_ne y.2⟩) • y.1
  have qc : Continuous q := ((tw_cont _).comp (θ.continuous.comp (continuous_subtype_val.subtype_mk _))).smul continuous_subtype_val
  have q0 : ∀ y, q y ≠ 0 := fun y => smul_ne_zero (tw_ne _ _) (hF.U_ne y.2)
  have qn : ∀ y, ρ (q y) ≠ 0 := fun y h => by
    obtain ⟨k, hk, e⟩ := ρ0 _ (q0 y) h
    have hk0 := K0 k hk
    have e1 : θ ⟨y.1, hF.U_ne y.2⟩ = th ⟨k, hk⟩ := by
      have a1 := t2' _ (tw_norm D (θ ⟨y.1, hF.U_ne y.2⟩)) y.1 (hF.U_ne y.2) (q0 y)
      have a2 : (⟨q y, q0 y⟩ : {z : Z // z ≠ 0}) = ⟨η • k, e ▸ q0 y⟩ := Subtype.ext e
      have a3 := t2' η hη k hk0 (e ▸ q0 y)
      rw [← a1]
      change θ ⟨q y, q0 y⟩ = _
      rw [a2, a3]; exact t1 ⟨k, hk⟩
    have e2 : y.1 = η • tw D (-(th ⟨k, hk⟩)) • k := by
      have b1 : tw D (-(th ⟨k, hk⟩)) • q y = y.1 := by
        change tw D (-(th ⟨k, hk⟩)) • tw D (θ ⟨y.1, hF.U_ne y.2⟩) • y.1 = y.1
        rw [e1, smul_smul, mul_comm, tw_neg, one_smul]
      rw [← b1, e, smul_comm]
    have hy : 0 < (F y.1).re := y.2
    rw [e2, hF.hom, hηD, fv ⟨k, hk⟩] at hy
    have : 0 < ‖F k‖ := norm_pos_iff.2 (h0 ⟨k, hk⟩)
    simp at hy; linarith
  have qm : ∀ y, ρ (q y) ∈ K := fun y => ρm _ (qn y)
  let r : C(hF.U, K) := ⟨fun y => ⟨ρ (q y), qm y⟩, (ρc.comp qc).subtype_mk qm⟩
  have hr : Eqv G r := fun g y => Subtype.ext (by
    change ρ (tw D (θ ⟨g • y.1, _⟩) • g • y.1) = g • ρ (tw D (θ ⟨y.1, _⟩) • y.1)
    rw [← ρG, smul_comm g]
    have : θ ⟨g • y.1, hF.U_ne (g • y).2⟩ = θ ⟨y.1, hF.U_ne y.2⟩ := t3 g ⟨y.1, hF.U_ne y.2⟩
    rw [this])
  have hrK : ∀ x : K, r (f x) = x := fun x => Subtype.ext (by
    change ρ (tw D (θ ⟨tw D (-(th x)) • x.1, _⟩) • tw D (-(th x)) • x.1) = x.1
    rw [t2' _ (tw_norm _ _) x.1 (K0 _ x.2), t1, smul_smul, tw_neg, one_smul]
    exact ρid _ x.2)
  obtain ⟨f', a1, a2, a3⟩ := hF.core3 K f hf r hr hrK hc
  exact ⟨hF.lam.comp f, f', fun g x => (congrArg hF.lam (hf g x)).trans (hF.lam_eqv g (f x)), a1, a2, a3⟩

end Abs

end Fr1M

end

set_option autoImplicit false

set_option linter.all false

noncomputable section

namespace Fr1M

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set

open scoped ContinuousMap TensorProduct

instance uaR {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E] [UA G E] : SMulCommClass G ℝ E := ⟨fun g r x => by
  rw [← Complex.coe_smul, ← Complex.coe_smul]; exact UA.comm g _ x⟩

instance uaC {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E] [UA G E] : SMulCommClass G ℂ E := ⟨fun g r x => UA.comm g r x⟩

instance uaCC {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E] [UA G E] : ContinuousConstSMul G E :=
  ⟨fun g => (AddMonoidHomClass.isometry_of_norm (DistribSMul.toAddMonoidHom E g) (fun x => UA.nrm g x)).continuous⟩

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable {χ : Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

/-- the coordinates of a point of `E` in the basis of the simple roots, through `L : V_ℂ → E` -/
def co (cs : CoxeterSystem M W) (L : ROTHOM.VC B ≃ₗ[ℂ] E) : E ≃ₗ[ℝ] (B → ℂ) :=
  (L.symm.restrictScalars ℝ).trans ((N3Mixed.thE B).trans (kap cs))

variable (L : ROTHOM.VC B ≃ₗ[ℂ] E)

theorem co_L (y : ROTHOM.VC B) : co cs L (L y) = kap cs (N3Mixed.thE B y) := by
  change kap cs (N3Mixed.thE B (L.symm (L y))) = _
  rw [L.symm_apply_apply]

theorem co_exp (θ : ℝ) (x : E) : co cs L (Complex.exp (θ * Complex.I) • x) = Complex.exp (θ * Complex.I) • co cs L x := by
  change kap cs (N3Mixed.thE B (L.symm (Complex.exp (θ * Complex.I) • x))) = _
  rw [map_smul, N3Mixed.thE_mul, kap_rot]; rfl

theorem co_unit {u : ℂ} (hu : ‖u‖ = 1) (x : E) : co cs L (u • x) = u • co cs L x := by
  have h : u = Complex.exp ((u.arg : ℝ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at this; exact this.symm
  rw [h]; exact co_exp L _ x

theorem co_c : Continuous (co cs L) := LinearMap.continuous_of_finiteDimensional (co cs L).toLinearMap

theorem co_c' : Continuous (co cs L).symm := LinearMap.continuous_of_finiteDimensional (co cs L).symm.toLinearMap

theorem sc_exp (j : ℕ) : Fr1G3.sc χ m j = Complex.exp (((2 * Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) := by
  unfold Fr1G3.sc; congr 1; push_cast; ring

/-- the element `(w, exp(-2πik/D))` of `W × μ_D` for `(w, k)` -/
def ta (g : GD χ m) : GG cs (m * χ.order + 2) :=
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  (g.1, rootsOfUnity.mkOfPowEq (Fr1G3.sc χ m (pr g).1)⁻¹ (by rw [inv_pow, sc_pow, inv_one]))

theorem ta_inv (g : GD χ m) : (((ta g).2 : ℂˣ) : ℂ)⁻¹ = Complex.exp (((2 * Real.pi * ((pr g).1 : ℝ) / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) := by
  rw [← sc_exp]; exact inv_inv _

theorem ta_smul (g : GD χ m) (z : B → ℂ) : ta g • z = (Fr1G3.sc χ m (pr g).1)⁻¹ • LINEZ.gC cs g.1 z := rfl

variable {L} (hL : IsVC (χ := χ) (m := m) L)

include hL in
theorem co_G (g : GD χ m) (x : E) : co cs L (g • x) = ta g • co cs L x := by
  obtain ⟨y, rfl⟩ := L.surjective x
  rw [act_L hL, ta_smul]
  have h1 : ‖(Fr1G3.sc χ m (pr g).1)⁻¹‖ = 1 := by rw [norm_inv, sc_exp, Complex.norm_exp_ofReal_mul_I, inv_one]
  rw [co_unit L h1, co_L, co_L]
  congr 1
  letI := Fintype.ofFinite W
  have h2 := N3Mixed.thE_w (cs := cs) (pr g).2 y
  exact (congrArg (kap cs) h2).trans (kap_W _ _)

variable (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

/-- the period cone without `0` in `E` -/
def KE : SubMulAction (GD χ m) E := ⟨{x | co cs L x ∈ KK hM χ hm2 hst hH}, fun g x hx => by
  change co cs L (g • x) ∈ KK hM χ hm2 hst hH
  rw [co_G hL]; exact (KK hM χ hm2 hst hH).smul_mem _ hx⟩

/-- the cone over the complex in `E` -/
def CE : SubMulAction (GD χ m) E := ⟨{x | co cs L x ∈ CC hM χ hm2 hst hH}, fun g x hx => by
  change co cs L (g • x) ∈ CC hM χ hm2 hst hH
  rw [co_G hL]; exact (CC hM χ hm2 hst hH).smul_mem _ hx⟩

variable (A : GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) (hA : IsFull A) [GInv (GD χ m) (KA A)]

set_option maxHeartbeats 1600000 in
include hA in
/-- **the complex and the period cone in `E`**, for the action `IsFull` -/
theorem cpf_KE : GEquiv (GD χ m) (Xc A) (KE hL hM hm2 hst hH) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hvm : ∀ v : VA A, ia A v ∈ verts (P1OF.cpfL cs χ m) := fun v => v.2
  let ρ : VA A → E := fun v => (co cs L).symm (rc χ (m := m) (ia A v))
  have cρ : ∀ v, co cs L (ρ v) = rc χ (m := m) (ia A v) := fun v => (co cs L).apply_symm_apply _
  have hρ : ∀ (g : GD χ m) v, ρ (g • v) = g • ρ v := fun g v => (co cs L).injective (by
    rw [cρ, co_G hL, cρ, ia_smul A hA]
    exact rc_row hM χ hm2 (pr g).1 (ta g) (ta_inv g) (hvm v))
  let j : VA A ≃ VT χ m := ⟨fun v => ⟨ia A v, hvm v⟩, fun v => (⟨vv v, vv_mem v⟩ : N3Cor.Vx cs χ m), fun _ => rfl, fun _ => rfl⟩
  have jv : ∀ v, vv (j v) = ia A v := fun _ => rfl
  have kk : ∀ s : Finset (VA A), s ∈ KA A ↔ s.map j.toEmbedding ∈ Kx χ m := fun s => by
    rw [mem_KA, mem_Kx, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
    exact Iff.of_eq (congrArg (· ∈ P1OF.cpfL cs χ m) (by ext u; simp only [Finset.mem_image]; rfl))
  have cs' : ∀ a : VA A → ℝ, co cs L (∑ v, a v • ρ v) = ∑ v, a (j.symm v) • rc χ (m := m) (vv v) := fun a => by
    rw [map_sum, ← j.sum_comp]; exact Finset.sum_congr rfl fun v _ => by rw [map_smul, cρ, j.symm_apply_apply, jv]
  have cs2 : ∀ (s : Finset (VA A)) (a : VA A → ℝ), co cs L (∑ v ∈ s, a v • ρ v) = ∑ v ∈ s.map j.toEmbedding, a (j.symm v) • rc χ (m := m) (vv v) := fun s a => by
    rw [map_sum, Finset.sum_map]; exact Finset.sum_congr rfl fun v _ => by
      rw [map_smul, cρ]
      change _ = a (j.symm (j v)) • rc χ (m := m) (vv (j v))
      rw [j.symm_apply_apply, jv]
  obtain ⟨F, -, hF⟩ := cplx_he (G := GD χ m) (L := KA A) ρ hρ ((mem_KA A _).2 (by rw [Finset.map_empty]; exact (cpf_c hM hm1).1))
    (fun s hs t ht a b a0 b0 a1 b1 e => by
      have e' := congrArg (co cs L) e
      rw [cs', cs'] at e'
      have e2 := kx_uq hM χ hm2 ((kk s).1 hs) ((kk t).1 ht) (a := fun v => a (j.symm v)) (b := fun v => b (j.symm v)) (fun _ => a0 _) (fun _ => b0 _)
        (fun v hv => a1 _ fun h => hv (Finset.mem_map.2 ⟨_, h, j.apply_symm_apply v⟩)) (fun v hv => b1 _ fun h => hv (Finset.mem_map.2 ⟨_, h, j.apply_symm_apply v⟩)) e'
      funext v
      have e3 := congrFun e2 (j v)
      simpa only [j.symm_apply_apply] using e3)
    (CE hL hM hm2 hst hH) (fun z => by
      refine (CC_iff hM χ hm2 hst hH (co cs L z)).trans (and_congr (not_congr (map_eq_zero_iff _ (co cs L).injective)) ?_)
      constructor
      · rintro ⟨s, hs, l, hl, e⟩
        have h1 : (s.map j.symm.toEmbedding).map j.toEmbedding = s := by
          rw [Finset.map_map]; ext u; simp
        refine ⟨s.map j.symm.toEmbedding, (kk _).2 (by rw [h1]; exact hs), fun v => l (j v), fun v hv => ?_, (co cs L).injective ?_⟩
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
          change 0 ≤ l (j (j.symm u)); rw [j.apply_symm_apply]; exact hl u hu
        · rw [cs2, h1, e]; exact Finset.sum_congr rfl fun v _ => by rw [j.apply_symm_apply]
      · rintro ⟨s, hs, l, hl, e⟩
        refine ⟨_, (kk s).1 hs, fun v => l (j.symm v), fun v hv => ?_, ?_⟩
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
          change 0 ≤ l (j.symm (j u)); rw [j.symm_apply_apply]; exact hl u hu
        · exact (congrArg (co cs L) e).trans (cs2 s l))
  let P : E → E := fun x => (co cs L).symm (Ps Φ' (co cs L x))
  let P' : E → E := fun x => (co cs L).symm ((Ps Φ').symm (co cs L x))
  have cP : ∀ x, co cs L (P x) = Ps Φ' (co cs L x) := fun x => (co cs L).apply_symm_apply _
  have cP' : ∀ x, co cs L (P' x) = (Ps Φ').symm (co cs L x) := fun x => (co cs L).apply_symm_apply _
  have he : ∀ z : KE hL hM hm2 hst hH, P z.1 ∈ CE hL hM hm2 hst hH := fun z => by
    change (Ps Φ').symm (co cs L (P z.1)) ∈ KK hM χ hm2 hst hH; rw [cP, Homeomorph.symm_apply_apply]; exact z.2
  have he' : ∀ z : CE hL hM hm2 hst hH, P' z.1 ∈ KE hL hM hm2 hst hH := fun z => by
    change co cs L (P' z.1) ∈ KK hM χ hm2 hst hH; rw [cP']; exact z.2
  let e : CE hL hM hm2 hst hH ≃ₜ KE hL hM hm2 hst hH :=
    { toFun := fun z => ⟨P' z.1, he' z⟩
      invFun := fun z => ⟨P z.1, he z⟩
      left_inv := fun z => Subtype.ext ((co cs L).injective (by change co cs L (P (P' z.1)) = _; rw [cP, cP', Homeomorph.apply_symm_apply]))
      right_inv := fun z => Subtype.ext ((co cs L).injective (by change co cs L (P' (P z.1)) = _; rw [cP', cP, Homeomorph.symm_apply_apply]))
      continuous_toFun := (((co_c' L).comp ((Ps Φ').symm.continuous.comp (co_c L))).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (((co_c' L).comp ((Ps Φ').continuous.comp (co_c L))).comp continuous_subtype_val).subtype_mk _ }
  exact (subdiv (G := GD χ m) (K := KA A) (KA_cx A hM hm1)).trans (hF.gequiv.trans (N3RATL.GEq.of_homeo e fun g z => Subtype.ext ((co cs L).injective (by
    change co cs L (P' (g • z.1)) = co cs L (g • P' z.1)
    rw [cP', co_G hL, co_G hL, cP', Psi_G χ hH]))))

/-- the retraction onto the period cone in `E` -/
def rE (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) (L : ROTHOM.VC B ≃ₗ[ℂ] E) (x : E) : E := (co cs L).symm (rr χ st m Φ' (co cs L x))

theorem co_rE (x : E) : co cs L (rE cs χ st m Φ' L x) = rr χ st m Φ' (co cs L x) := (co cs L).apply_symm_apply _

include hM hm2 hst in
theorem rE_c : Continuous (rE cs χ st m Φ' L) := (co_c' L).comp ((rr_cont hM χ hm2 hst).comp (co_c L))

include hL hM hm2 hst hH in
theorem rE_G (g : GD χ m) (x : E) : rE cs χ st m Φ' L (g • x) = g • rE cs χ st m Φ' L x := (co cs L).injective (by
  rw [co_rE, co_G hL, co_G hL, co_rE, rr_G hM χ hm2 hst hH])

end Per

end Fr1M

end

set_option autoImplicit false

set_option linter.all false

noncomputable section

namespace Fr1M

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set

open scoped ContinuousMap TensorProduct

section two

variable {G : Type} [Group G] [Finite G]

/-- the fixed points of a subgroup of `N(H)/H` in the fixed set of `H` are the fixed points of one subgroup of `G` -/
theorem fx_two (H : Subgroup G) (J : Subgroup (Nq H)) : ∃ J' : Subgroup G, ∀ (X : Type) [TopologicalSpace X] [MulAction G X] (x : X),
    x ∈ Fx J' X ↔ ∃ h : x ∈ Fx H X, (⟨x, h⟩ : Fx H X) ∈ Fx J (Fx H X) := by
  by_cases hJ : J = ⊥
  · refine ⟨H, fun X _ _ x => ⟨fun h => ⟨h, fun g hg => ?_⟩, fun h => h.1⟩⟩
    rw [hJ, Subgroup.mem_bot] at hg; rw [hg, one_smul]
  · exact ⟨ovr H J, fun X _ _ x => mem_ovr H hJ x⟩

def fxh {H : Subgroup G} {J : Subgroup (Nq H)} {J' : Subgroup G} (X : Type) [TopologicalSpace X] [MulAction G X]
    (h : ∀ x : X, x ∈ Fx J' X ↔ ∃ h : x ∈ Fx H X, (⟨x, h⟩ : Fx H X) ∈ Fx J (Fx H X)) : Fx J (Fx H X) ≃ₜ Fx J' X where
  toFun x := ⟨x.1.1, (h _).2 ⟨x.1.2, x.2⟩⟩
  invFun x := ⟨⟨x.1, ((h _).1 x.2).choose⟩, ((h _).1 x.2).choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E] [UA G E]

theorem fx_dim {H : Subgroup G} {J : Subgroup (Nq H)} {J' : Subgroup G}
    (h : ∀ x : E, x ∈ Fx J' E ↔ ∃ h : x ∈ Fx H E, (⟨x, h⟩ : Fx H E) ∈ Fx J (Fx H E)) : Module.finrank ℂ (EH (EH E H) J) = dm E J' := by
  have e1 : ∀ x : EH E H, x ∈ EH (EH E H) J ↔ x.1 ∈ EH E J' := fun x => by
    rw [mem_EH]
    refine Iff.trans ?_ (h x.1).symm
    constructor
    · intro hx; exact ⟨x.2, fun q hq => Subtype.ext (congrArg Subtype.val (hx q hq))⟩
    · rintro ⟨_, hx⟩ q hq; exact Subtype.ext (congrArg Subtype.val (hx q hq))
  have e2 : (EH (EH E H) J).map (EH E H).subtype = EH E J' := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact (e1 y).1 hy
    · intro hx
      have hx' := ((h x).1 hx).choose
      exact ⟨⟨x, hx'⟩, (e1 ⟨x, hx'⟩).2 hx, rfl⟩
  unfold dm
  rw [← e2]
  exact ((Submodule.equivMapOfInjective _ (EH E H).injective_subtype _).finrank_eq)

end two

theorem goodF_of {N V : Type} [Group N] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction N V] {D : ℕ} (hD : D ≠ 0) {g : V → ℂ} [Iv N g] (hg : PolF D g)
    (nd : ∀ x, x ≠ 0 → fderiv ℂ g x ≠ 0) : GoodF N D g where
  hD := hD
  hom := hg.isF.hom
  inv := Iv.inv
  dif := hg.isF.cd
  crit z hz := by by_contra h; exact nd z h hz

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

variable {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hL : IsVC (χ := χ) (m := m) L)

include hL in
/-- the scalars `μ_D` are in the group -/
theorem mu_ex {u : ℂ} (hu : u ^ (m * χ.order + 2) = 1) : ∃ z : GD χ m, (∀ x : E, z • x = u • x) ∧ ∀ g : GD χ m, z * g = g * z := by
  have hD : m * χ.order + 2 ≠ 0 := by omega
  obtain ⟨i, hi, h⟩ := (Complex.isPrimitiveRoot_exp _ hD).eq_pow_of_pow_eq_one (ξ := u⁻¹) (by rw [inv_pow, hu, inv_one])
  have hs : Fr1G3.sc χ m i = u⁻¹ := by
    rw [← h, ← Complex.exp_nat_mul]; unfold Fr1G3.sc; congr 1; push_cast; ring
  refine ⟨(1, Multiplicative.ofAdd (i : ZMod (dg χ m))), fun x => ?_, fun g => Prod.ext (by change 1 * g.1 = g.1 * 1; rw [one_mul, mul_one]) (mul_comm _ _)⟩
  rw [hL.z]
  have hv : (Multiplicative.toAdd (Multiplicative.ofAdd (i : ZMod (dg χ m)))).val = i := ZMod.val_natCast_of_lt hi
  rw [hv, hs, inv_inv]

variable (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') (H : Subgroup (GD χ m))

/-- the period cone without `0` in the fixed space of `H` -/
def KH : SubMulAction (Nq H) (EH E H) := ⟨{x | x.1 ∈ KE hL hM hm2 hst hH}, fun q x hx => by
  induction q using QuotientGroup.induction_on with
  | _ n => exact (KE hL hM hm2 hst hH).smul_mem n.1 hx⟩

theorem KH_homeo : GEquiv (Nq H) (Fx H (KE hL hM hm2 hst hH)) (KH hL hM hm2 hst hH H) := by
  let e : Fx H (KE hL hM hm2 hst hH) ≃ₜ KH hL hM hm2 hst hH H :=
    { toFun := fun x => ⟨⟨x.1.1, fun g hg => congrArg Subtype.val (x.2 g hg)⟩, x.1.2⟩
      invFun := fun y => ⟨⟨y.1.1, y.2⟩, fun g hg => Subtype.ext (y.1.2 g hg)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  exact GEq.of_homeo e fun q x => by
    induction q using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (Subtype.ext rfl)

variable (A : GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) (hA : IsFull A) [GInv (GD χ m) (KA A)]

include hA in
theorem X_KH : GEquiv (Nq H) (Fx H (Xc A)) (KH hL hM hm2 hst hH H) := (GEq.fxN (cpf_KE hL hM hm2 hst hH A hA) H).trans (KH_homeo hL hM hm2 hst hH H)

include hL hM hm2 hst hH hA in
set_option maxHeartbeats 1000000 in
/-- **the plane reduction**: a form on the fixed space of `H` with an angle function on the period cone gives the equivalence with its level (every dimension `≥ 2` of the fixed space) -/
theorem plane_red (h2 : 2 ≤ dm E H) {g : EH E H → ℂ} [Iv (Nq H) g] (hg : PolF (m * χ.order + 2) g) (nd : ∀ x, x ≠ 0 → fderiv ℂ g x ≠ 0)
    (th : EH E H → ℝ) (thc : ContinuousOn th {x | co cs L x.1 ∈ SETCMP.KC cs χ st m Φ'})
    (hth : ∀ x : EH E H, co cs L x.1 ∈ SETCMP.KC cs χ st m Φ' → g x ≠ 0 ∧ g x = (‖g x‖ : ℂ) * Complex.exp ((th x : ℂ) * Complex.I)) :
    GEquiv (Nq H) (Fx H (Xc A)) (Lv g) := by
  have hDz : m * χ.order + 2 ≠ 0 := by omega
  let D := m * χ.order + 2
  have hF : GoodF (Nq H) D g := goodF_of hDz hg nd
  let K := KH hL hM hm2 hst hH H
  have EX := X_KH hL hM hm2 hst hH H A hA
  have R := cpf_recD hL A hA hM hm2
  have eM : GEquiv (Nq H) hF.M (Lv g) := by
    let e : hF.M ≃ₜ Lv g := { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
                              continuous_toFun := continuous_subtype_val.subtype_mk _, continuous_invFun := continuous_subtype_val.subtype_mk _ }
    exact GEq.of_homeo e fun q x => Subtype.ext rfl
  have co0 : ∀ {x : E}, x ≠ 0 → co cs L x ≠ 0 := fun hx h => hx ((map_eq_zero_iff _ (co cs L).injective).1 h)
  have K0 : ∀ z ∈ K, z ≠ 0 := fun z hz h => by
    have h1 := ((mem_KC χ hH _).1 (show co cs L z.1 ∈ SETCMP.KC cs χ st m Φ' from hz)).1
    exact h1 (by rw [h]; exact map_zero _)
  have hpc : PathConnectedSpace K := by
    have w := R.wed H (by omega)
    obtain ⟨w⟩ := w
    obtain ⟨u⟩ := GEq.he EX
    exact preconn_of_wedge (by omega) ⟨u.symm.trans w⟩
  have hηD : Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) ^ D = -1 := by
    change _ ^ (m * χ.order + 2) = _
    rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]; congr 1
    have : ((m : ℂ) * (χ.order : ℕ) + 2) ≠ 0 := by exact_mod_cast hDz
    push_cast; field_simp
  have ρm0 : ∀ x : EH E H, rE cs χ st m Φ' L x.1 ∈ EH E H := fun x g hg => by
    rw [← rE_G hL hM hm2 hst hH, x.2 g hg]
  have main : GEquiv (Nq H) K hF.M := ang_red hF K K0 (by
      have e : insert 0 (K : Set (EH E H)) = (fun x : EH E H => co cs L x.1) ⁻¹' insert 0 (SETCMP.KC cs χ st m Φ') := by
        ext x; constructor
        · rintro (rfl | h)
          · exact Or.inl (map_zero _)
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl (Subtype.ext ((map_eq_zero_iff _ (co cs L).injective).1 h))
          · exact Or.inr h
      rw [e]; exact (KC_closed hM χ hm2 hst hH).preimage ((co_c L).comp continuous_subtype_val)) inferInstance
    (fun z hz u hu h => by
      have h1 : u • co cs L z.1 ∈ SETCMP.KC cs χ st m Φ' := by rw [← co_unit L hu]; exact h
      exact circ hM χ hm2 hst hH hz hu h1)
    (fun u hu => by
      obtain ⟨z, h1, h3⟩ := mu_ex hL hu
      exact ⟨QuotientGroup.mk ⟨z, by rw [Subgroup.mem_normalizer_iff]; intro h; rw [h3, mul_inv_cancel_right]⟩, fun x => Subtype.ext (h1 x.1)⟩)
    (fun x => ⟨rE cs χ st m Φ' L x.1, ρm0 x⟩) (((rE_c hM hm2 hst).comp continuous_subtype_val).subtype_mk _)
    (fun q x => by
      induction q using QuotientGroup.induction_on with
      | _ n => exact Subtype.ext (rE_G hL hM hm2 hst hH n.1 x.1))
    (fun z hz => Subtype.ext ((co cs L).injective (by rw [co_rE]; exact rr_id hM χ hm2 hst hH hz)))
    (fun z hz => by
      change co cs L (rE cs χ st m Φ' L z.1) ∈ SETCMP.KC cs χ st m Φ'
      rw [co_rE]; refine rr_mem hM χ hm2 hst hH ?_
      rw [← co_rE]; exact co0 fun h => hz (Subtype.ext h))
    (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)) (Complex.norm_exp_ofReal_mul_I _) hηD
    (fun z hz h => by
      have h1 : rr χ st m Φ' (co cs L z.1) = 0 := by rw [← co_rE]; exact (congrArg (co cs L) (congrArg Subtype.val h)).trans (map_zero _)
      obtain ⟨y, hy, e⟩ := rr_zero hM χ hm2 hst hH (co0 fun h => hz (Subtype.ext h)) h1
      have e1 : z.1 = Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • (co cs L).symm y := (co cs L).injective (by
        rw [co_exp, LinearEquiv.apply_symm_apply]; exact e)
      have e2 : (co cs L).symm y ∈ EH E H := by
        have : (co cs L).symm y = (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I))⁻¹ • z.1 := by
          rw [e1, inv_smul_smul₀ (Complex.exp_ne_zero _)]
        rw [this]; exact (EH E H).smul_mem _ z.2
      refine ⟨⟨_, e2⟩, ?_, Subtype.ext e1⟩
      change co cs L ((co cs L).symm y) ∈ SETCMP.KC cs χ st m Φ'
      rw [LinearEquiv.apply_symm_apply]; exact hy)
    ⟨fun x : K => th x.1, thc.comp_continuous continuous_subtype_val fun x => x.2⟩ (fun x => (hth x.1 x.2).1) (fun x => (hth x.1 x.2).2) (fun J => by
      obtain ⟨J', hJ⟩ := fx_two H J
      have hd : Module.finrank ℂ (EH (EH E H) J) = dm E J' := fx_dim (hJ E)
      obtain ⟨u⟩ := EX.fxe J
      obtain ⟨v⟩ := eM.fxe J
      let w := (fxh (H := H) (J := J) (Xc A) (hJ (Xc A))).toHomotopyEquiv
      rcases Nat.eq_zero_or_pos (dm E J') with h | h
      · left
        have h3 := R.emp h
        have h4 := lv_emp (E := EH E H) J hg.isF (by omega) (hd.trans h)
        exact ⟨⟨fun x => (Set.eq_empty_iff_forall_notMem.1 h3) _ (w (u.symm x)).2⟩, ⟨fun x => (Set.eq_empty_iff_forall_notMem.1 h4) _ (v x).2⟩⟩
      · right
        obtain ⟨a⟩ := R.wed J' h
        obtain ⟨b⟩ := lv_wed (E := EH E H) J (t := m * χ.order) hg nd (by omega)
        rw [hd] at b
        exact ⟨_, _, ⟨u.symm.trans (w.trans a)⟩, ⟨v.trans b⟩⟩)
  exact EX.trans (main.trans eM)

end Per

section near

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {D : ℕ}

/-- a form without zero on a closed cone bounds each form of the same degree there -/
theorem bdd {f g : V → ℂ} (hf : IsF D f) (hg : IsF D g) {K : Set V} (hK : IsClosed (insert 0 K)) (hs : ∀ r : ℝ, 0 < r → ∀ z ∈ K, (r : ℂ) • z ∈ K) (h0 : ∀ z ∈ K, z ≠ 0) (h : ∀ z ∈ K, g z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ‖f z / g z‖ ≤ C := by
  let S : Set V := insert 0 K ∩ Metric.sphere 0 1
  have hS : IsCompact S := (isCompact_sphere _ _).inter_left hK
  have hSK : ∀ z ∈ S, z ∈ K := fun z hz => by
    rcases hz.1 with h1 | h1
    · have := hz.2; rw [h1] at this; simp at this
    · exact h1
  have hc : ContinuousOn (fun z : V => f z / g z) S := hf.cd.continuous.continuousOn.div hg.cd.continuous.continuousOn fun z hz => h z (hSK z hz)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc
  refine ⟨|C|, abs_nonneg _, fun z hz => ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (h0 z hz)
  let y : V := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hyS : y ∈ S := ⟨Or.inr (hs _ (inv_pos.2 hz0) z hz), by rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne']⟩
  have h1 := hC y hyS
  have e : ((‖z‖⁻¹ : ℝ) : ℂ) ^ D ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (inv_pos.2 hz0).ne')
  have h2 : f y / g y = f z / g z := by
    change f (_ • z) / g (_ • z) = _
    rw [hf.hom, hg.hom, mul_div_mul_left _ _ e]
  rw [h2] at h1; exact h1.trans (le_abs_self C)

/-- **the form need not be good**: near a form `g` without zero on the cone and with an angle function there is a good form with an angle function -/
theorem near {N : Type} [Group N] [DistribMulAction N V] {t : ℕ} {f g : V → ℂ} [Iv N f] [Iv N g] (hf : PolF (t + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (hg : PolF (t + 2) g)
    {K : Set V} (hK : IsClosed (insert 0 K)) (hs : ∀ r : ℝ, 0 < r → ∀ z ∈ K, (r : ℂ) • z ∈ K) (h0 : ∀ z ∈ K, z ≠ 0)
    {th : V → ℝ} (thc : ContinuousOn th K) (hth : ∀ x ∈ K, g x ≠ 0 ∧ g x = (‖g x‖ : ℂ) * Complex.exp ((th x : ℂ) * Complex.I)) :
    ∃ (g' : V → ℂ) (_ : Iv N g'), PolF (t + 2) g' ∧ (∀ x, x ≠ 0 → fderiv ℂ g' x ≠ 0) ∧ ∃ th' : V → ℝ, ContinuousOn th' K ∧ ∀ x ∈ K, g' x ≠ 0 ∧ g' x = (‖g' x‖ : ℂ) * Complex.exp ((th' x : ℂ) * Complex.I) := by
  obtain ⟨C, C0, hC⟩ := bdd hf.isF hg.isF hK hs h0 fun z hz => (hth z hz).1
  obtain ⟨bad, pF, -⟩ := Fr1Q.bad_set hf hg nd
  have hp : 0 < (C + 1)⁻¹ := by positivity
  obtain ⟨z, hz1, hz2⟩ : ∃ z : ℂ, ‖z - 1‖ < (C + 1)⁻¹ ∧ ∀ x : V, x ≠ 0 → fderiv ℂ (fun x => f x + z * (g x - f x)) x ≠ 0 := by
    by_contra h
    push Not at h
    refine (infinite_of_mem_nhds (1 : ℂ) (Metric.ball_mem_nhds (1 : ℂ) hp)) (bad.subset fun z hz => ?_)
    obtain ⟨x, hx, e⟩ := h z (by rw [← dist_eq_norm]; exact hz)
    exact fun h' => h' x hx e
  let u : V → ℂ := fun x => 1 + (z - 1) * (1 - f x / g x)
  have hr : ∀ x ∈ K, 0 < (u x).re := fun x hx => by
    have h5 : ‖(z - 1) * (1 - f x / g x)‖ < 1 := by
      rw [norm_mul]
      have h6 : ‖1 - f x / g x‖ ≤ C + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hC x hx])
      calc ‖z - 1‖ * ‖1 - f x / g x‖ ≤ ‖z - 1‖ * (C + 1) := mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
        _ < (C + 1)⁻¹ * (C + 1) := mul_lt_mul_of_pos_right hz1 (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have h7 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h5)).1
    change 0 < (1 + (z - 1) * (1 - f x / g x)).re
    rw [Complex.add_re, Complex.one_re]; linarith
  have hu : ∀ x ∈ K, f x + z * (g x - f x) = g x * u x := fun x hx => by
    have := (hth x hx).1
    change _ = g x * (1 + (z - 1) * (1 - f x / g x)); field_simp; ring
  have u0 : ∀ x ∈ K, u x ≠ 0 := fun x hx h => by have := hr x hx; rw [h] at this; exact lt_irrefl _ this
  have uc : ContinuousOn u K := continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub
    (hf.isF.cd.continuous.continuousOn.div hg.isF.cd.continuous.continuousOn fun x hx => (hth x hx).1)))
  refine ⟨fun x => f x + z * (g x - f x), ⟨fun n x => by rw [iv_eq f, iv_eq g]⟩, pF z, hz2, fun x => th x + Complex.arg (u x),
    thc.add fun x hx => (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hr x hx)))).comp_continuousWithinAt (uc x hx), fun x hx => ?_⟩
  change f x + z * (g x - f x) ≠ 0 ∧ f x + z * (g x - f x) = (‖f x + z * (g x - f x)‖ : ℂ) * Complex.exp (((th x + Complex.arg (u x) : ℝ) : ℂ) * Complex.I)
  rw [hu x hx]
  refine ⟨mul_ne_zero (hth x hx).1 (u0 x hx), ?_⟩
  rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add, mul_mul_mul_comm, Complex.norm_mul_exp_arg_mul_I, ← (hth x hx).2]

end near

def PLANEANG : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → Odd m →
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
    (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ (f : E → ℂ) [Iv (GD χ m) f], PolF (m * χ.order + 2) f → (∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) →
      ∀ H : Subgroup (GD χ m), Cl H → ds H = 2 →
        ∃ (st : B → B) (Φ' : VC cs ≃ₜ VC cs), (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧ EXTENDM.IsHolForm cs χ st m Φ' ∧
          ∃ (g : EH E H → ℂ) (_ : Iv (Nq H) g) (th : EH E H → ℝ), PolF (m * χ.order + 2) g ∧ ContinuousOn th {x | co cs L x.1 ∈ SETCMP.KC cs χ st m Φ'} ∧
            ∀ x : EH E H, co cs L x.1 ∈ SETCMP.KC cs χ st m Φ' → g x ≠ 0 ∧ g x = (‖g x‖ : ℂ) * Complex.exp ((th x : ℂ) * Complex.I)

/-- **MILROTPLANE from PLANEANG** -/
theorem milrotplane_of (h : PLANEANG) : Fr1Q.MILROTPLANE := by
  intro B W _ _ _ _ M cs hI χ m hm ho A hA _ E _ _ _ _ _ L hL f _ hf nd H hcl hd
  obtain ⟨st, Φ', hst, hH, g0, _, th0, hg0, thc0, hth0⟩ := h B W M cs hI χ m hm ho E L hL f hf nd H hcl hd
  have pf : PolF (m * χ.order + 2) (rs H f) := rs_pol H hf
  have ndf := rs_nd H hf.isF nd
  have cl : IsClosed (insert 0 {x : EH E H | co cs L x.1 ∈ SETCMP.KC cs χ st m Φ'}) := by
    have e : insert 0 {x : EH E H | co cs L x.1 ∈ SETCMP.KC cs χ st m Φ'} = (fun x : EH E H => co cs L x.1) ⁻¹' insert 0 (SETCMP.KC cs χ st m Φ') := by
      ext x; constructor
      · rintro (rfl | h)
        · exact Or.inl (map_zero _)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Subtype.ext ((map_eq_zero_iff _ (co cs L).injective).1 h))
        · exact Or.inr h
    rw [e]; exact (KC_closed hI χ hm hst hH).preimage ((co_c L).comp continuous_subtype_val)
  obtain ⟨g, _, hg, ndg, th, thc, hth⟩ := near (N := Nq H) (t := m * χ.order) pf ndf hg0 cl (fun r hr z hz => by
      have e1 : co cs L ((r : ℂ) • z.1) = (r : ℂ) • co cs L z.1 := by
        rw [Complex.coe_smul, map_smul, ← Complex.coe_smul]
      change co cs L ((r : ℂ) • z.1) ∈ SETCMP.KC cs χ st m Φ'
      rw [e1]; exact KC_real hI χ hm hst hH hr hz)
    (fun z hz h => ((mem_KC χ hH _).1 hz).1 (by rw [h]; exact map_zero _)) thc0 hth0
  have e1 := plane_red hL hI hm hst hH H A hA (by rw [dm_eq hL]; exact hd.ge) hg ndg th thc hth
  have e2 : GEquiv (Nq H) (Lv g) (Lv (rs H f)) := (lv_om hg.isF (by omega)).trans ((om_same hg pf ndg ndf).trans (lv_om pf.isF (by omega)).symm)
  have e3 : GEquiv (Nq H) (Fx H (Lv f)) (Lv (rs H f)) := GEq.of_homeo (lvH H) fun q x => by
    induction q using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (Subtype.ext rfl)
  exact e1.trans (e2.trans e3.symm)

theorem oddplanes_of (h : PLANEANG) : ODDPLANES := Fr1Q.oddplanes_of_milrot (milrotplane_of h)

end Fr1M

end
