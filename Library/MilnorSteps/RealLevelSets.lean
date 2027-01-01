/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.EvenLevelRays
public import Library.MilnorTools.DactFaithful

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Remark 6.7.

HAND PROOF

Remark 6.7. Let `m` be even, and let `q` and `P = ⟨q, q⟩` be as in Theorem 6.2. The homotopy of Theorem 6.2 (3) commutes with `W × μ_D` and with the conjugation, so `Z` is a `W × Dih`-equivariant strong deformation retract of `{P = 1}`. The period map takes the cone over the complex to the period cone and commutes with `W × Dih`. Each ray of the period cone meets `Z` in one point. So `Z` is `W × Dih`-homeomorphic to the complex.
The complex has a point that the conjugation fixes. An equivariant map would take it to a real point of `{-P = 1}`. But `P > 0` on `V \ {0}`, so there is no such point.

FIDELITY STATEMENT

* `PLDIH.dihev` (Remark 6.7). `real_level_sets` is the general argument, `even_example` the example for even `m`, `odd_example` the example with `𝔖_3` and `m = 3`. The number of arcs is given by a homeomorphism with 3 or 9 disjoint lines. `PLDIH.dihev` is more: for even `m` the set `Z` of Theorem 6.2 is a `W × Dih`-equivariant strong deformation retract and `W × Dih`-homeomorphic to the complex, as the text says after Proposition 6.6, and no continuous map from the complex to `{-P = 1}` carries the action of the conjugation to the conjugation.
  AI reader verdict: STRONGER than the printed statement 1.2: All of 1.2, for both signs of the rotation. WEAKER than the printed statement 6.7: Even m, P and -P only, with the conjugation S_1. Missing: any other action of conjugation on the complex, and the odd example (S_3, m = 3, 3 and 9 arcs). The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

set_option maxHeartbeats 1000000

noncomputable section

namespace PLDIH

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT MILROT

open MvPolynomial (eval)

open Topology Function

/-- the group `W × D_{2D}`; `DihedralGroup D` has order `2D` -/
abbrev DG {B W : Type} {M : CoxeterMatrix B} [Group W] (_cs : CoxeterSystem M W) (D : ℕ) : Type := W × DihedralGroup D

section Grp

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {D : ℕ}

/-- `exp(2πi/D)` as a root of unity -/
def z0 (D : ℕ) (hD : D ≠ 0) : rootsOfUnity D ℂ := haveI : NeZero D := ⟨hD⟩; (Complex.isPrimitiveRoot_exp D hD).toRootsOfUnity

theorem z0_val (hD : D ≠ 0) : ((z0 D hD : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) := rfl

theorem z0_pow (hD : D ≠ 0) : z0 D hD ^ D = 1 := Subtype.ext (z0 D hD).2

/-- `i ↦ exp(2πi/D)^i` on `ZMod D` -/
def zr (hD : D ≠ 0) : ZMod D →+ Additive (rootsOfUnity D ℂ) :=
  ZMod.lift D ⟨zmultiplesHom (Additive (rootsOfUnity D ℂ)) (Additive.ofMul (z0 D hD)), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, z0_pow]; rfl⟩

theorem zr_one (hD : D ≠ 0) : (zr hD 1).toMul = z0 D hD := by
  have h : zr hD ((1 : ℤ) : ZMod D) = Additive.ofMul (z0 D hD) := by
    unfold zr; rw [ZMod.lift_coe]; simp
  rw [Int.cast_one] at h; rw [h]; rfl

/-- `(w, i) ↦ (w, exp(2πi/D)^i)` -/
def ge (cs : CoxeterSystem M W) (hD : D ≠ 0) (w : W) (i : ZMod D) : GG cs D := (w, (zr hD i).toMul)

theorem ge_mul (hD : D ≠ 0) (w w' : W) (i j : ZMod D) : ge cs hD w i * ge cs hD w' j = ge cs hD (w * w') (i + j) :=
  Prod.ext rfl (congrArg Additive.toMul (map_add (zr hD) i j)).symm

theorem ge_one (hD : D ≠ 0) : ge cs hD 1 0 = 1 := Prod.ext rfl (congrArg Additive.toMul (map_zero (zr hD)))

theorem ge_tw (hD : D ≠ 0) (w : W) (i : ZMod D) : twg cs D (ge cs hD w i) = ge cs hD w (-i) :=
  Prod.ext rfl (congrArg Additive.toMul (map_neg (zr hD) i)).symm

theorem tw_tw (g : GG cs D) : twg cs D (twg cs D g) = g := Prod.ext rfl (inv_inv _)

/-- an action of `W × μ_D` and an involution `c` that inverts `μ_D` give an action of `W × D_{2D}`: `r i` acts as `exp(2πi/D)^i` and `s r^i` as `c` after it -/
@[reducible] def dA {X : Type} (hD : D ≠ 0) (a : MulAction (GG cs D) X) (c : X → X) (c2 : ∀ x, c (c x) = x) (ct : ∀ g x, c (a.smul g x) = a.smul (twg cs D g) (c x)) : MulAction (DG cs D) X where
  smul g x := match g.2 with
    | .r i => a.smul (ge cs hD g.1 i) x
    | .sr i => c (a.smul (ge cs hD g.1 i) x)
  one_smul x := by
    change a.smul (ge cs hD 1 0) x = x
    rw [ge_one]; exact a.one_smul x
  mul_smul g g' x := by
    obtain ⟨w, d⟩ := g; obtain ⟨w', d'⟩ := g'
    cases d with
    | r i => cases d' with
      | r j =>
        change a.smul (ge cs hD (w * w') (i + j)) x = a.smul (ge cs hD w i) (a.smul (ge cs hD w' j) x)
        rw [← ge_mul]; exact a.mul_smul _ _ x
      | sr j =>
        change c (a.smul (ge cs hD (w * w') (j - i)) x) = a.smul (ge cs hD w i) (c (a.smul (ge cs hD w' j) x))
        have h : a.smul (ge cs hD w i) (c (a.smul (ge cs hD w' j) x)) = c (a.smul (ge cs hD w (-i)) (a.smul (ge cs hD w' j) x)) := by
          refine Eq.symm ((ct _ _).trans ?_)
          rw [ge_tw, neg_neg]
        rw [h, show j - i = -i + j by ring, ← ge_mul]; exact congrArg c (a.mul_smul _ _ x)
    | sr i => cases d' with
      | r j =>
        change c (a.smul (ge cs hD (w * w') (i + j)) x) = c (a.smul (ge cs hD w i) (a.smul (ge cs hD w' j) x))
        rw [← ge_mul]; exact congrArg c (a.mul_smul _ _ x)
      | sr j =>
        change a.smul (ge cs hD (w * w') (j - i)) x = c (a.smul (ge cs hD w i) (c (a.smul (ge cs hD w' j) x)))
        rw [ct, ge_tw, c2, show j - i = -i + j by ring, ← ge_mul]; exact a.mul_smul _ _ x

/-- two actions of `W × D_{2D}` that agree on `W`, on the rotation `r 1` and on the reflection `sr 0` are equal -/
theorem act_ext {X : Type} (hD : D ≠ 0) (a b : MulAction (DG cs D) X) (h1 : ∀ w x, a.smul (w, 1) x = b.smul (w, 1) x)
    (h2 : ∀ x, a.smul (1, .r 1) x = b.smul (1, .r 1) x) (h3 : ∀ x, a.smul (1, .sr 0) x = b.smul (1, .sr 0) x) : a = b := by
  haveI : NeZero D := ⟨hD⟩
  have hr : ∀ i : ZMod D, ((1 : W), (DihedralGroup.r 1 : DihedralGroup D)) ^ i.val = ((1 : W), DihedralGroup.r i) := fun i => by
    rw [Prod.pow_mk, one_pow, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
  have k2 : ∀ (i : ZMod D) x, a.smul (1, .r i) x = b.smul (1, .r i) x := fun i x => by
    rw [← hr]; exact act_pow a b _ h2 _ x
  have k3 : ∀ w (i : ZMod D) x, a.smul (w, .r i) x = b.smul (w, .r i) x := fun w i x => by
    have h : ((w, DihedralGroup.r i) : DG cs D) = (w, 1) * (1, .r i) := by rw [Prod.mk_mul_mk, mul_one, one_mul]
    rw [h]
    exact (a.mul_smul _ _ x).trans ((congrArg (a.smul _) (k2 i x)).trans ((h1 w _).trans (b.mul_smul _ _ x).symm))
  refine MulAction.ext (funext fun g => funext fun x => ?_)
  obtain ⟨w, d⟩ := g
  cases d with
  | r i => exact k3 w i x
  | sr i =>
    have h : ((w, DihedralGroup.sr i) : DG cs D) = (1, .sr 0) * (w, .r i) := by
      rw [Prod.mk_mul_mk, one_mul, DihedralGroup.sr_mul_r, zero_add]
    change a.smul (w, .sr i) x = b.smul (w, .sr i) x
    rw [h]
    exact (a.mul_smul _ _ x).trans ((congrArg (a.smul _) (k3 w i x)).trans ((h3 _).trans (b.mul_smul _ _ x).symm))

end Grp

section Cpx

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)

include hM hm2 in
theorem S1_vert {v : FUSS.FussVtx B} (hv : v ∈ verts (P1OF.cpfL cs χ m)) : (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m v) ∈ verts (P1OF.cpfL cs χ m) :=
  (FUSSRAY.Rit (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl (by omega : 1 ≤ m) _ (FUSSRAY.S_vert (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl (by omega : 1 ≤ m) hv)).1

/-- the reflection `S₁ = R^(D-m) S` of the complex -/
def S1V (v : VT χ m) : VT χ m := ⟨(R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m (vv v)), S1_vert hM χ hm2 (vv_mem v)⟩

/-- complex conjugation carries the vector of `v` to the vector of `S₁ v` -/
theorem S1_rc (v : VT χ m) : rc χ (m := m) (vv (S1V hM χ hm2 v)) = cjv (rc χ (m := m) (vv v)) := by
  have h := (FUSSRAY.equiv_part (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl (by omega : 1 ≤ m) (vv_mem v)).2.2.2.2.2.1
  change kap cs (FUSSRAY.ray χ m false _) = cjv (kap cs _)
  rw [cjv_kap]
  exact congrArg (kap cs) h.symm

theorem S1_S1 (v : VT χ m) : S1V hM χ hm2 (S1V hM χ hm2 v) = v := vt_ext hM χ hm2 (by rw [S1_rc, S1_rc, cjv_cjv])

theorem cj_g {D : ℕ} (hD : D ≠ 0) (g : GG cs D) (z : B → ℂ) : cjv (g • z) = twg cs D g • cjv z := by
  conv_lhs => rw [← tw_tw g]
  exact twg_cj hD _ _

theorem S1_mv (g : GG cs (m * χ.order + 2)) (v : VT χ m) : S1V hM χ hm2 (mvx hM χ hm2 g v) = mvx hM χ hm2 (twg cs _ g) (S1V hM χ hm2 v) := vt_ext hM χ hm2 (by
  rw [S1_rc, mvx_rc, mvx_rc, S1_rc, cj_g (by omega)])

theorem S1_kx {s : Finset (VT χ m)} (hs : s ∈ Kx χ m) : s.image (S1V hM χ hm2) ∈ Kx χ m := by
  have hm : 1 ≤ m := by omega
  have hD : m * χ.order + 2 ≠ 0 := by omega
  haveI : NeZero (m * χ.order + 2) := ⟨hD⟩
  have hlt : m * χ.order + 2 - m < m * χ.order + 2 := by omega
  have h1 := FUSSFOLDDIH.dact_face (K := CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm (.sr 0) (mem_Kx.1 hs)
  have h2 := FUSSFOLDDIH.dact_face (K := CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm (.r ((m * χ.order + 2 - m : ℕ) : ZMod (m * χ.order + 2))) h1
  refine mem_Kx.2 ?_
  convert h2 using 1
  ext a
  simp only [Finset.mem_image]
  have hv : ((m * χ.order + 2 - m : ℕ) : ZMod (m * χ.order + 2)).val = m * χ.order + 2 - m := ZMod.val_cast_of_lt hlt
  have h0 : ∀ v, FUSSFOLDDIH.dact χ m (.sr 0 : DihedralGroup (m * χ.order + 2)) v = R3EVEN.fuS χ m v := fun v => by
    change R3EVEN.fuS χ m ((R3EVEN.fuR χ m)^[(0 : ZMod (m * χ.order + 2)).val] v) = _
    rw [ZMod.val_zero]; rfl
  have h3 : ∀ v, FUSSFOLDDIH.dact χ m (.r ((m * χ.order + 2 - m : ℕ) : ZMod (m * χ.order + 2))) v = (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] v := fun v => by
    change (R3EVEN.fuR χ m)^[((m * χ.order + 2 - m : ℕ) : ZMod (m * χ.order + 2)).val] v = _
    rw [hv]
  constructor
  · rintro ⟨_, ⟨v, h, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨v, h, rfl⟩, rfl⟩, by rw [h0, h3]; rfl⟩
  · rintro ⟨_, ⟨_, ⟨v, h, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, h, rfl⟩, by rw [h0, h3]; rfl⟩

end Cpx

section Cone

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

/-- the point of the cone over the complex with the barycentric coordinates `t` -/
def F0 (t : VT χ m → ℝ) : B → ℂ := ∑ v, t v • rc χ (m := m) (vv v)

theorem F0_cj (t : VT χ m → ℝ) : F0 χ (fun v => t (S1V hM χ hm2 v)) = cjv (F0 χ t) := by
  have h1 : cjv (F0 χ t) = ∑ v, t v • cjv (rc χ (m := m) (vv v)) := by
    funext i
    simp only [cjv, F0, Finset.sum_apply, Pi.smul_apply, map_sum, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [h1]
  refine Finset.sum_nbij' (fun v => S1V hM χ hm2 v) (fun v => S1V hM χ hm2 v) (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) (fun v _ => S1_S1 hM χ hm2 v) (fun v _ => S1_S1 hM χ hm2 v) fun v _ => ?_
  rw [S1_rc, cjv_cjv]

theorem F0_g (g : GG cs (m * χ.order + 2)) (t : VT χ m → ℝ) : F0 χ (fun v => t (mvx hM χ hm2 g⁻¹ v)) = g • F0 χ t := by
  letI := vtA hM χ hm2
  change ∑ v, t (g⁻¹ • v) • rc χ (m := m) (vv v) = g • ∑ v, t v • rc χ (m := m) (vv v)
  rw [Finset.smul_sum, ← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (VT χ m))]
  refine Finset.sum_congr rfl fun v _ => ?_
  change t (g⁻¹ • g • v) • rc χ (m := m) (vv (mvx hM χ hm2 g v)) = _
  rw [inv_smul_smul, mvx_rc, ← smul_comm g]

include hH in
/-- the period map commutes with complex conjugation -/
theorem Ps_cj (z : B → ℂ) : Ps Φ' (cjv z) = cjv (Ps Φ' z) := by
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  have h : ∀ e : VC cs, cjv (vc cs e) = vc cs (cj cs e) := fun e => by
    obtain ⟨v, rfl⟩ := (toVC cs).surjective e
    rw [← kap_apply, cjv_kap, kap_apply]
    unfold cj; rw [LinearEquiv.symm_apply_apply]
  rw [vcH_apply, h, Ps_vc, hH.2.2.1, Ps_vc, h]

include hM hm2 hst hH in
/-- the period cone is stable under complex conjugation -/
theorem KC_cj {z : B → ℂ} (hz : z ∈ SETCMP.KC cs χ st m Φ') : cjv z ∈ SETCMP.KC cs χ st m Φ' := by
  have h1 : Ps Φ' z ∈ CC hM χ hm2 hst hH := by
    change (Ps Φ').symm (Ps Φ' z) ∈ KK hM χ hm2 hst hH; rw [Homeomorph.symm_apply_apply]; exact hz
  obtain ⟨h2, s, hs, l, hl, e⟩ := (CC_iff hM χ hm2 hst hH _).1 h1
  have h3 : Ps Φ' (cjv z) ∈ CC hM χ hm2 hst hH := by
    rw [Ps_cj χ hH]
    refine (CC_iff hM χ hm2 hst hH _).2 ⟨fun h => h2 ?_, s.image (S1V hM χ hm2), S1_kx hM χ hm2 hs, fun v => l (S1V hM χ hm2 v), fun v hv => ?_, ?_⟩
    · rw [← cjv_cjv (Ps Φ' z), h]; exact funext fun _ => map_zero _
    · obtain ⟨v', h', rfl⟩ := Finset.mem_image.1 hv
      dsimp only; rw [S1_S1]; exact hl v' h'
    · rw [Finset.sum_image fun a _ b _ h => by rw [← S1_S1 hM χ hm2 a, h, S1_S1], e]
      funext i
      simp only [cjv, Finset.sum_apply, Pi.smul_apply, map_sum, Complex.real_smul, map_mul, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [S1_S1, S1_rc]; rfl
  have h4 : (Ps Φ').symm (Ps Φ' (cjv z)) ∈ KK hM χ hm2 hst hH := h3
  rw [Homeomorph.symm_apply_apply] at h4; exact h4

variable {N : (B → ℂ) → ℝ} (Nc : Continuous N) (Nh : ∀ (r : ℝ), 0 < r → ∀ z, N (r • z) = r ^ (m * χ.order + 2) * N z) (N0 : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < N z)

include hM hm2 hst hH in
theorem ray_p {t : ℝ} (ht : 0 < t) (z : B → ℂ) : Ps Φ' (t • z) = t ^ (((m : ℝ) * χ.order + 2) / 2) • Ps Φ' z := KEYEXT.ray_c hM χ (by omega) hst hH ht z

include hM hm2 hst hH Nh in
/-- a ray of the target meets the image of the level `N = 1` in at most one point -/
theorem ray_uq {x y : B → ℂ} (hx : N x = 1) (hy : N y = 1) {c : ℝ} (hc : 0 < c) (h : Ps Φ' x = c • Ps Φ' y) : x = y := by
  have hk : 0 < ((m : ℝ) * χ.order + 2) / 2 := by positivity
  have hd : 0 < c ^ (((m : ℝ) * χ.order + 2) / 2)⁻¹ := Real.rpow_pos_of_pos hc _
  have h1 : x = (c ^ (((m : ℝ) * χ.order + 2) / 2)⁻¹) • y := (Ps Φ').injective (by
    rw [h, ray_p hM χ hm2 hst hH hd, ← Real.rpow_mul hc.le, inv_mul_cancel₀ hk.ne', Real.rpow_one])
  have h2 := Nh _ hd y
  rw [← h1, hx, hy, mul_one] at h2
  have h3 := (pow_eq_one_iff_of_nonneg hd.le (by omega : m * χ.order + 2 ≠ 0)).1 h2.symm
  rw [h1, h3, one_smul]

include hM hm2 hst hH Nc Nh N0 in
/-- **the section of the period cone.** For a continuous `N`, positive on the cone and homogeneous of degree `D` for positive numbers, the complex is homeomorphic to
the part `N = 1` of the period cone, and each point goes to its own ray. -/
theorem sec : ∃ e : R (Kx χ m) ≃ₜ {z : B → ℂ // z ∈ SETCMP.KC cs χ st m Φ' ∧ N z = 1}, ∀ t, ∃ c : ℝ, 0 < c ∧ Ps Φ' (e t).1 = c • F0 χ t.1 := by
  haveI := co_compact (L := Kx χ m)
  have hC := CC_iff hM χ hm2 hst hH
  have hD1 : ((m * χ.order + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have uq : ∀ x y : R (Kx χ m), ∀ a b : ℝ, 0 < a → 0 < b → a • F0 χ x.1 = b • F0 χ y.1 → x = y := fun x y a b ha hb h => by
    obtain ⟨p, p1, s, hs, p2⟩ := mem_co.1 x.2
    obtain ⟨p', p1', s', hs', p2'⟩ := mem_co.1 y.2
    have h1 := kx_uq hM χ hm2 hs hs' (a := fun v => a * x.1 v) (b := fun v => b * y.1 v) (fun v => mul_nonneg ha.le (p v)) (fun v => mul_nonneg hb.le (p' v))
      (fun v hv => by rw [p2 v hv, mul_zero]) (fun v hv => by rw [p2' v hv, mul_zero]) (by
        simp only [mul_smul, ← Finset.smul_sum]; exact h)
    have h2 : a = b := by
      have := congrArg (fun f : VT χ m → ℝ => ∑ v, f v) h1
      simp only [← Finset.mul_sum] at this
      rwa [p1, p1', mul_one, mul_one] at this
    refine Subtype.ext (funext fun v => mul_left_cancel₀ hb.ne' ?_)
    have h3 := congrFun h1 v
    rwa [h2] at h3
  have Fc : Continuous fun x : R (Kx χ m) => F0 χ x.1 := continuous_finsetSum _ fun v _ => ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  have FC : ∀ x : R (Kx χ m), (Ps Φ').symm (F0 χ x.1) ∈ SETCMP.KC cs χ st m Φ' := fun x => by
    obtain ⟨p, p1, s, hs, p2⟩ := mem_co.1 x.2
    refine (hC _).2 ⟨fun h => ?_, s, hs, x.1, fun v _ => p v, (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [p2 v hv, zero_smul]).symm⟩
    have h1 := kx_uq hM χ hm2 hs (kx_empty hM χ hm2) (a := x.1) (b := fun _ => 0) p (fun _ => le_rfl) p2 (fun _ _ => rfl) (h.trans (by simp))
    rw [h1] at p1; simp at p1
  let u : R (Kx χ m) → B → ℂ := fun x => (Ps Φ').symm (F0 χ x.1)
  let r : R (Kx χ m) → ℝ := fun x => N (u x) ^ (-(((m * χ.order + 2 : ℕ) : ℝ))⁻¹)
  have hr : ∀ x, 0 < r x := fun x => Real.rpow_pos_of_pos (N0 _ (FC x)) _
  have uc : Continuous u := (Ps Φ').symm.continuous.comp Fc
  have rc' : Continuous r := (Nc.comp uc).rpow_const fun x => Or.inl (N0 _ (FC x)).ne'
  have fK : ∀ x, r x • u x ∈ SETCMP.KC cs χ st m Φ' := fun x => by
    have h1 : Ps Φ' (r x • u x) ∈ CC hM χ hm2 hst hH := by
      rw [ray_p hM χ hm2 hst hH (hr x), show Ps Φ' (u x) = F0 χ x.1 from (Ps Φ').apply_symm_apply _]
      obtain ⟨h2, s, hs, l, hl, e⟩ := (hC (F0 χ x.1)).1 (FC x)
      have hp := Real.rpow_pos_of_pos (hr x) (((m : ℝ) * χ.order + 2) / 2)
      refine (hC _).2 ⟨smul_ne_zero hp.ne' h2, s, hs, fun v => _ * l v, fun v hv => mul_nonneg hp.le (hl v hv), ?_⟩
      rw [e, Finset.smul_sum]
      exact Finset.sum_congr rfl fun v _ => (mul_smul _ _ _).symm
    have h4 : (Ps Φ').symm (Ps Φ' (r x • u x)) ∈ KK hM χ hm2 hst hH := h1
    rwa [Homeomorph.symm_apply_apply] at h4
  have fN : ∀ x, N (r x • u x) = 1 := fun x => by
    have hp := N0 _ (FC x)
    rw [Nh _ (hr x)]
    change (N (u x) ^ (-(((m * χ.order + 2 : ℕ) : ℝ))⁻¹)) ^ (m * χ.order + 2) * N (u x) = 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, neg_mul, inv_mul_cancel₀ hD1, Real.rpow_neg_one, inv_mul_cancel₀ hp.ne']
  have fP : ∀ x, Ps Φ' (r x • u x) = (r x ^ (((m : ℝ) * χ.order + 2) / 2)) • F0 χ x.1 := fun x => by
    rw [ray_p hM χ hm2 hst hH (hr x), show Ps Φ' (u x) = F0 χ x.1 from (Ps Φ').apply_symm_apply _]
  let f : R (Kx χ m) → {z : B → ℂ // z ∈ SETCMP.KC cs χ st m Φ' ∧ N z = 1} := fun x => ⟨r x • u x, fK x, fN x⟩
  have fc : Continuous f := (rc'.smul uc).subtype_mk _
  have fi : Injective f := fun x y h => by
    have h1 := congrArg (fun z : {z : B → ℂ // z ∈ SETCMP.KC cs χ st m Φ' ∧ N z = 1} => Ps Φ' z.1) h
    dsimp only [f] at h1
    rw [fP, fP] at h1
    exact uq x y _ _ (Real.rpow_pos_of_pos (hr x) _) (Real.rpow_pos_of_pos (hr y) _) h1
  have fs : Surjective f := fun z => by
    have h1 : Ps Φ' z.1 ∈ CC hM χ hm2 hst hH := by
      change (Ps Φ').symm (Ps Φ' z.1) ∈ KK hM χ hm2 hst hH; rw [Homeomorph.symm_apply_apply]; exact z.2.1
    obtain ⟨h2, s, hs, l, hl, e⟩ := (hC _).1 h1
    let l' : VT χ m → ℝ := fun v => if v ∈ s then l v else 0
    have l0 : ∀ v, 0 ≤ l' v := fun v => by change 0 ≤ if v ∈ s then l v else 0; split_ifs with h; exacts [hl v h, le_rfl]
    have e' : Ps Φ' z.1 = F0 χ l' := by
      rw [e]
      refine (Finset.sum_congr rfl fun v hv => ?_).trans (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => ?_)
      · rw [show l' v = l v from if_pos hv]
      · rw [show l' v = 0 from if_neg hv, zero_smul]
    have lp : 0 < ∑ v, l' v := (Finset.sum_nonneg fun v _ => l0 v).lt_of_ne fun h => h2 (by
      rw [e']
      exact Finset.sum_eq_zero fun v hv => by rw [(Finset.sum_eq_zero_iff_of_nonneg fun v _ => l0 v).1 h.symm v hv, zero_smul])
    let x : R (Kx χ m) := ⟨fun v => (∑ v, l' v)⁻¹ * l' v, mem_co.2 ⟨fun v => mul_nonneg (inv_nonneg.2 lp.le) (l0 v), by rw [← Finset.mul_sum, inv_mul_cancel₀ lp.ne'], s, hs, fun v hv => by rw [show l' v = 0 from if_neg hv, mul_zero]⟩⟩
    have e2 : F0 χ x.1 = (∑ v, l' v)⁻¹ • Ps Φ' z.1 := by
      rw [e']; unfold F0; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun v _ => mul_smul _ _ _
    refine ⟨x, Subtype.ext ?_⟩
    refine ray_uq hM χ hm2 hst hH Nh (fN x) z.2.2 (c := r x ^ (((m : ℝ) * χ.order + 2) / 2) * (∑ v, l' v)⁻¹) (mul_pos (Real.rpow_pos_of_pos (hr x) _) (inv_pos.2 lp)) ((fP x).trans ?_)
    rw [e2, smul_smul]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fi, fs⟩) fc, fun x => ⟨_, Real.rpow_pos_of_pos (hr x) _, fP x⟩⟩

end Cone

section Stm

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- `a` is the action of `W × D_{2D}` on the vertices of `CPF^(m)(W)` in which `W` acts by its action on the points, `r` acts as the rotation `R` (`s = true`) or as
`R⁻¹` (`s = false`), and the reflection `sr 0` acts as `S₁ = R^(D-m) S`, where `S` is the reflection automorphism `R3EVEN.fuS`; the action maps faces to faces. -/
structure IsDih (χ : Bicolouring cs) (m : ℕ) (s : Bool) (a : MulAction (DG cs (m * χ.order + 2)) (VT χ m)) : Prop where
  W : ∀ (w : W) v, vv (a.smul (w, 1) v) = R3EVEN.fuAct cs w (vv v)
  R : ∀ v, if s then vv (a.smul (1, .r 1) v) = R3EVEN.fuR χ m (vv v) else R3EVEN.fuR χ m (vv (a.smul (1, .r 1) v)) = vv v
  S : ∀ v, vv (a.smul (1, .sr 0) v) = (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m (vv v))
  inv : ∀ g, ∀ t ∈ Kx χ m, t.image (a.smul g) ∈ Kx χ m

/-- `a` is the action of `W × D_{2D}` on `V_ℂ` in which `W` acts linearly, `r` as the scalar `exp(2πi/D)` and `sr 0` as complex conjugation. -/
structure IsCj (cs : CoxeterSystem M W) (D : ℕ) (a : MulAction (DG cs D) (B → ℂ)) : Prop where
  W : ∀ (w : W) z, a.smul (w, 1) z = LINEZ.gC cs w z
  R : ∀ z, a.smul (1, .r 1) z = Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) • z
  S : ∀ z i, a.smul (1, .sr 0) z i = (starRingEnd ℂ) (z i)

end Stm

section Prf

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- the action on `V_ℂ` -/
@[reducible] def aC (cs : CoxeterSystem M W) {D : ℕ} (hD : D ≠ 0) : MulAction (DG cs D) (B → ℂ) := dA hD inferInstance cjv cjv_cjv fun g z => cj_g hD g z

theorem aC_ok {D : ℕ} (hD : D ≠ 0) : IsCj cs D (aC cs hD) where
  W w z := by
    change ge cs hD w 0 • z = _
    rw [gg_smul]; change (((zr hD 0).toMul : ℂˣ) : ℂ) • LINEZ.gC cs w z = _
    rw [map_zero]; exact one_smul _ _
  R z := by
    change ge cs hD 1 1 • z = _
    rw [gg_smul]; change (((zr hD 1).toMul : ℂˣ) : ℂ) • LINEZ.gC cs 1 z = _
    rw [zr_one, z0_val]; congr 1
    have := one_smul (GG cs D) z
    rw [gg_smul] at this
    exact (one_smul ℂ _).symm.trans this
  S z i := by
    change cjv (ge cs hD 1 0 • z) i = _
    rw [ge_one, one_smul]; rfl

theorem aC_uq {D : ℕ} (hD : D ≠ 0) {a : MulAction (DG cs D) (B → ℂ)} (h : IsCj cs D a) : a = aC cs hD :=
  act_ext hD _ _ (fun w z => (h.W w z).trans ((aC_ok hD).W w z).symm) (fun z => (h.R z).trans ((aC_ok hD).R z).symm) fun z => funext fun i => (h.S z i).trans ((aC_ok hD).S z i).symm

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)

/-- the two actions on the vertices -/
@[reducible] def aX : Bool → MulAction (DG cs (m * χ.order + 2)) (VT χ m)
  | false => dA (by omega) (vtA hM χ hm2) (S1V hM χ hm2) (S1_S1 hM χ hm2) fun g v => S1_mv hM χ hm2 g v
  | true => dA (by omega) (vtB hM χ hm2) (S1V hM χ hm2) (S1_S1 hM χ hm2) fun g v => S1_mv hM χ hm2 (twg cs _ g) v

theorem aX_ok (s : Bool) : IsDih χ m s (aX hM χ hm2 s) := by
  have hD : m * χ.order + 2 ≠ 0 := by omega
  have h0 : ∀ w : W, (ge cs hD w 0).2 = 1 := fun w => congrArg Additive.toMul (map_zero (zr hD))
  have h1 : (((ge cs hD (1 : W) 1).2 : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ)) := by
    change (((zr hD 1).toMul : ℂˣ) : ℂ) = _; rw [zr_one, z0_val]
  have k : ∀ (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (v : VT χ m), a.smul (ge cs hD (1 : W) 0) v = v := fun a v => by rw [ge_one]; exact a.one_smul v
  cases s with
  | false => exact
    { W := fun w v => (vtA_rot hM χ hm2).W (ge cs hD w 0) v (h0 w)
      R := fun v => (vtA_rot hM χ hm2).R (ge cs hD 1 1) v rfl h1
      S := fun v => congrArg (fun x => vv (S1V hM χ hm2 x)) (k (vtA hM χ hm2) v)
      inv := fun g t ht => by
        obtain ⟨w, d⟩ := g
        cases d with
        | r i => exact (vtA_rot hM χ hm2).inv (ge cs hD w i) t ht
        | sr i =>
          have h2 := S1_kx hM χ hm2 ((vtA_rot hM χ hm2).inv (ge cs hD w i) t ht)
          rw [Finset.image_image] at h2; exact h2 }
  | true => exact
    { W := fun w v => (vtB_rot hM χ hm2).W (ge cs hD w 0) v (h0 w)
      R := fun v => (vtB_rot hM χ hm2).R (ge cs hD 1 1) v rfl h1
      S := fun v => congrArg (fun x => vv (S1V hM χ hm2 x)) (k (vtB hM χ hm2) v)
      inv := fun g t ht => by
        obtain ⟨w, d⟩ := g
        cases d with
        | r i => exact (vtB_rot hM χ hm2).inv (ge cs hD w i) t ht
        | sr i =>
          have h2 := S1_kx hM χ hm2 ((vtB_rot hM χ hm2).inv (ge cs hD w i) t ht)
          rw [Finset.image_image] at h2; exact h2 }

include hM hm2 in
theorem aX_uq {s : Bool} {a : MulAction (DG cs (m * χ.order + 2)) (VT χ m)} (h : IsDih χ m s a) : a = aX hM χ hm2 s := by
  have hD : m * χ.order + 2 ≠ 0 := by omega
  have h' := aX_ok hM χ hm2 s
  refine act_ext hD _ _ (fun w v => vv_inj ((h.W w v).trans (h'.W w v).symm)) (fun v => ?_) fun v => vv_inj ((h.S v).trans (h'.S v).symm)
  have k1 := h.R v
  have k2 := h'.R v
  cases s with
  | true => exact vv_inj ((if_pos rfl ▸ k1).trans (if_pos rfl ▸ k2).symm)
  | false =>
    have e : R3EVEN.fuR χ m (vv (a.smul (1, .r 1) v)) = R3EVEN.fuR χ m (vv ((aX hM χ hm2 false).smul (1, .r 1) v)) := k1.trans k2.symm
    have h3 := (aX_ok hM χ hm2 true).R
    have h4 : (aX hM χ hm2 true).smul (1, .r 1) (a.smul (1, .r 1) v) = (aX hM χ hm2 true).smul (1, .r 1) ((aX hM χ hm2 false).smul (1, .r 1) v) :=
      vv_inj ((h3 _).trans (e.trans (h3 _).symm))
    letI := aX hM χ hm2 true
    exact MulAction.injective ((1, .r 1) : DG cs (m * χ.order + 2)) h4

variable {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hM hm2 hst hH in
/-- the period cone is stable under `W × D_{2D}` -/
theorem KC_dih (g : DG cs (m * χ.order + 2)) {z : B → ℂ} (hz : z ∈ SETCMP.KC cs χ st m Φ') : (aC cs (by omega : m * χ.order + 2 ≠ 0)).smul g z ∈ SETCMP.KC cs χ st m Φ' := by
  obtain ⟨w, d⟩ := g
  cases d with
  | r i => exact KC_G hM χ hm2 hst hH _ hz
  | sr i => exact KC_cj hM χ hm2 hst hH (KC_G hM χ hm2 hst hH _ hz)

include hst hH in
/-- **the complex and a level of the period cone**, with the group `W × D_{2D}` -/
theorem secD {N : (B → ℂ) → ℝ} (Nc : Continuous N) (Nh : ∀ (r : ℝ), 0 < r → ∀ z, N (r • z) = r ^ (m * χ.order + 2) * N z) (N0 : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < N z)
    (Ni : ∀ g z, N ((aC cs (by omega : m * χ.order + 2 ≠ 0)).smul g z) = N z) (s : Bool) :
    letI := aX hM χ hm2 s; haveI : GInv (DG cs (m * χ.order + 2)) (Kx χ m) := ⟨(aX_ok hM χ hm2 s).inv⟩
    ∃ e : R (Kx χ m) ≃ₜ {z : B → ℂ // z ∈ SETCMP.KC cs χ st m Φ' ∧ N z = 1}, ∀ (g : DG cs (m * χ.order + 2)) t, (e (g • t)).1 = (aC cs (by omega : m * χ.order + 2 ≠ 0)).smul g (e t).1 := by
  have hD : m * χ.order + 2 ≠ 0 := by omega
  obtain ⟨e, he⟩ := sec hM χ hm2 hst hH Nc Nh N0
  have hC1 : ∀ z, N (cjv z) = N z := fun z => by
    have h := Ni (1, .sr 0) z
    change N (cjv (ge cs hD 1 0 • z)) = _ at h
    rwa [ge_one, one_smul] at h
  have hg : ∀ w i z, N (ge cs hD w i • z) = N z := fun w i z => Ni (w, .r i) z
  have giv : ∀ w (i : ZMod (m * χ.order + 2)), (ge cs hD w i)⁻¹ = ge cs hD w⁻¹ (-i) := fun w i => Prod.ext rfl (congrArg Additive.toMul (map_neg (zr hD) i)).symm
  have q1 : ∀ w i (t t' : R (Kx χ m)), t'.1 = (fun v => t.1 (mvx hM χ hm2 (ge cs hD w i)⁻¹ v)) → (e t').1 = ge cs hD w i • (e t).1 := fun w i t t' h => by
    obtain ⟨a, ha, h1⟩ := he t
    obtain ⟨b, hb, h2⟩ := he t'
    refine ray_uq hM χ hm2 hst hH Nh (e t').2.2 ((hg w i _).trans (e t).2.2) (c := b * a⁻¹) (mul_pos hb (inv_pos.2 ha)) ?_
    rw [h2, h, F0_g, Ps_G χ hH, h1, smul_comm (ge cs hD w i) a, smul_smul, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
  have q2 : ∀ (t t' : R (Kx χ m)), t'.1 = (fun v => t.1 (S1V hM χ hm2 v)) → (e t').1 = cjv (e t).1 := fun t t' h => by
    obtain ⟨a, ha, h1⟩ := he t
    obtain ⟨b, hb, h2⟩ := he t'
    refine ray_uq hM χ hm2 hst hH Nh (e t').2.2 ((hC1 _).trans (e t).2.2) (c := b * a⁻¹) (mul_pos hb (inv_pos.2 ha)) ?_
    have h3 : ∀ (r : ℝ) (z : B → ℂ), cjv (r • z) = r • cjv z := fun r z => funext fun i => by
      simp only [cjv, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [h2, h, F0_cj, Ps_cj χ hH, h1, h3, smul_smul, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
  have sg : ∀ (a : MulAction (DG cs (m * χ.order + 2)) (VT χ m)) (h : ∀ g, ∀ t ∈ Kx χ m, t.image (a.smul g) ∈ Kx χ m),
      letI := a; haveI : GInv (DG cs (m * χ.order + 2)) (Kx χ m) := ⟨h⟩
      ∀ w i (t : R (Kx χ m)), (((w, .sr i) : DG cs (m * χ.order + 2)) • t) = ((1, .sr 0) : DG cs (m * χ.order + 2)) • ((w, .r i) : DG cs (m * χ.order + 2)) • t := fun a h => by
    letI := a; haveI : GInv (DG cs (m * χ.order + 2)) (Kx χ m) := ⟨h⟩
    intro w i t
    rw [← mul_smul, Prod.mk_mul_mk, one_mul, DihedralGroup.sr_mul_r, zero_add]
  have sC : ∀ w i z, (aC cs hD).smul (w, .sr i) z = cjv (ge cs hD w i • z) := fun w i z => rfl
  cases s with
  | false =>
    letI := aX hM χ hm2 false
    haveI : GInv (DG cs (m * χ.order + 2)) (Kx χ m) := ⟨(aX_ok hM χ hm2 false).inv⟩
    have r1 : ∀ w i (t : R (Kx χ m)), (e (((w, .r i) : DG cs (m * χ.order + 2)) • t)).1 = ge cs hD w i • (e t).1 := fun w i t => q1 w i t _ (funext fun v => by
      rw [giv]; rfl)
    have r2 : ∀ (t : R (Kx χ m)), (e (((1, .sr 0) : DG cs (m * χ.order + 2)) • t)).1 = cjv (e t).1 := fun t => q2 t _ (funext fun v => by
      change t.1 (S1V hM χ hm2 ((vtA hM χ hm2).smul (ge cs hD (1 : W)⁻¹ 0) v)) = _
      rw [inv_one, ge_one]; exact congrArg (fun x => t.1 (S1V hM χ hm2 x)) ((vtA hM χ hm2).one_smul v))
    refine ⟨e, fun g t => ?_⟩
    obtain ⟨w, d⟩ := g
    cases d with
    | r i => exact r1 w i t
    | sr i => rw [sg _ (aX_ok hM χ hm2 false).inv, r2, r1, sC]
  | true =>
    letI := aX hM χ hm2 true
    haveI : GInv (DG cs (m * χ.order + 2)) (Kx χ m) := ⟨(aX_ok hM χ hm2 true).inv⟩
    let κ : {z : B → ℂ // z ∈ SETCMP.KC cs χ st m Φ' ∧ N z = 1} ≃ₜ {z : B → ℂ // z ∈ SETCMP.KC cs χ st m Φ' ∧ N z = 1} :=
      { toFun := fun x => ⟨cjv x.1, KC_cj hM χ hm2 hst hH x.2.1, (hC1 _).trans x.2.2⟩
        invFun := fun x => ⟨cjv x.1, KC_cj hM χ hm2 hst hH x.2.1, (hC1 _).trans x.2.2⟩
        left_inv := fun x => Subtype.ext (cjv_cjv _)
        right_inv := fun x => Subtype.ext (cjv_cjv _)
        continuous_toFun := (cjv_c.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (cjv_c.comp continuous_subtype_val).subtype_mk _ }
    have r1 : ∀ w i (t : R (Kx χ m)), (e (((w, .r i) : DG cs (m * χ.order + 2)) • t)).1 = ge cs hD w (-i) • (e t).1 := fun w i t => q1 w (-i) t _ (funext fun v => by
      rw [giv, neg_neg]
      change t.1 (mvx hM χ hm2 (twg cs _ (ge cs hD w⁻¹ (-i))) v) = _
      rw [ge_tw, neg_neg])
    have r2 : ∀ (t : R (Kx χ m)), (e (((1, .sr 0) : DG cs (m * χ.order + 2)) • t)).1 = cjv (e t).1 := fun t => q2 t _ (funext fun v => by
      change t.1 (S1V hM χ hm2 ((vtB hM χ hm2).smul (ge cs hD (1 : W)⁻¹ 0) v)) = _
      rw [inv_one, ge_one]; exact congrArg (fun x => t.1 (S1V hM χ hm2 x)) ((vtB hM χ hm2).one_smul v))
    refine ⟨e.trans κ, fun g t => ?_⟩
    obtain ⟨w, d⟩ := g
    cases d with
    | r i =>
      change cjv (e (((w, .r i) : DG cs (m * χ.order + 2)) • t)).1 = ge cs hD w i • cjv (e t).1
      rw [r1, cj_g hD, ge_tw, neg_neg]
    | sr i =>
      change cjv (e (((w, .sr i) : DG cs (m * χ.order + 2)) • t)).1 = cjv (ge cs hD w i • cjv (e t).1)
      rw [sg _ (aX_ok hM χ hm2 true).inv, r2, r1]
      exact congrArg cjv (by rw [cj_g hD, ge_tw, neg_neg])

end Prf

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

def UNIT_DIHEV : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), Even m → 2 ≤ m →
    ∃ q : B → MvPolynomial B ℂ,
      (∀ i, (q i).IsHomogeneous ((m * χ.order + 2) / 2)) ∧
      (∀ (w : W) (z : B → ℂ), (fun i => eval (LINEZ.gC cs w z) (q i)) = LINEZ.gC cs w fun i => eval z (q i)) ∧
      (∀ (v : B → ℝ) i, (eval (fun j => (v j : ℂ)) (q i)).im = 0) ∧
      (∀ z : B → ℂ, (∀ i, eval z (q i) = 0) ↔ z = 0) ∧
      ∃ hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q),
        ∃ AC : MulAction (DG cs (m * χ.order + 2)) (B → ℂ), IsCj cs (m * χ.order + 2) AC ∧
        ∃ AY : MulAction (DG cs (m * χ.order + 2)) hP.Lev, (∀ g (x : hP.Lev), (AY.smul g x).1 = AC.smul g x.1) ∧
          (∀ g (x : hP.Lev), (∀ i, (eval x.1 (q i)).im = 0) → ∀ i, (eval (AY.smul g x).1 (q i)).im = 0) ∧
          (∃ H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = x) ∧ (∀ x i, (eval (H (1, x)).1 (q i)).im = 0) ∧
            (∀ t (x : hP.Lev), (∀ i, (eval x.1 (q i)).im = 0) → H (t, x) = x) ∧ ∀ g t x, H (t, AY.smul g x) = AY.smul g (H (t, x))) ∧
          (∀ s : Bool, ∃ a : MulAction (DG cs (m * χ.order + 2)) (MILROT.VT χ m), IsDih χ m s a) ∧
          ∀ (s : Bool) (a : MulAction (DG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : IsDih χ m s a),
            letI := a; haveI : N3REC.GInv (DG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
            (∃ e : HXP3T95HT.R (MILROT.Kx χ m) ≃ₜ {x : hP.Lev // ∀ i, (eval x.1 (q i)).im = 0}, ∀ (g : DG cs (m * χ.order + 2)) t, (e (g • t)).1 = AY.smul g (e t).1) ∧
            (letI := AY; N3REC.GEquiv (DG cs (m * χ.order + 2)) (HXP3T95HT.R (MILROT.Kx χ m)) hP.Lev) ∧
            ∃ hN : MILROT.IsGood cs (m * χ.order + 2) (-(EVMIL.sqQ M q)), (∀ z, eval (MILROT.cjv z) (-(EVMIL.sqQ M q)) = (starRingEnd ℂ) (eval z (-(EVMIL.sqQ M q)))) ∧
              ¬ ∃ f : C(HXP3T95HT.R (MILROT.Kx χ m), hN.Lev), ∀ t, (f (((1, DihedralGroup.sr 0) : DG cs (m * χ.order + 2)) • t)).1 = MILROT.cjv (f t).1

theorem dihev : UNIT_DIHEV := by
  intro B W _ _ M _ _ cs hM χ m he hm2
  have hD : m * χ.order + 2 ≠ 0 := by omega
  obtain ⟨st, hst, -⟩ := VIII11M.st_ex hM χ
  obtain ⟨-, -, key⟩ := unitProof_EVENFREE B W M cs hM χ m he hm2
  obtain ⟨Φ', hH, q, hq, hQ, hK, -, -, hP, -⟩ := key hM hm2 st hst
  obtain ⟨⟨H, ⟨h0, h1⟩, -⟩, h2⟩ := Z2EVEN.retraction hM χ hm2 he hQ hP
  obtain ⟨a1, a2, a3, a4⟩ := h2 H h0 h1
  have hd : m / 2 * χ.order + 1 = (m * χ.order + 2) / 2 := by
    obtain ⟨k, rfl⟩ := he
    rw [show (k + k) / 2 = k by omega, show (k + k) * χ.order = 2 * (k * χ.order) by ring]; omega
  have cjL : ∀ x : hP.Lev, cjv x.1 ∈ hP.Lev := fun x => by
    show eval (cjv x.1) (EVMIL.sqQ M q) = 1
    rw [PLZ1M.cj_sq χ hQ, show eval x.1 (EVMIL.sqQ M q) = 1 from x.2, map_one]
  let AY : MulAction (DG cs (m * χ.order + 2)) hP.Lev := dA hD inferInstance (fun x => ⟨cjv x.1, cjL x⟩) (fun x => Subtype.ext (cjv_cjv _)) fun g x => Subtype.ext (cj_g hD g x.1)
  have hAY : ∀ g (x : hP.Lev), (AY.smul g x).1 = (aC cs hD).smul g x.1 := fun g x => by
    obtain ⟨w, d⟩ := g; cases d <;> rfl
  have hZ : ∀ z : B → ℂ, (z ∈ SETCMP.KC cs χ st m Φ' ∧ (eval z (EVMIL.sqQ M q)).re = 1) ↔ (eval z (EVMIL.sqQ M q) = 1 ∧ ∀ i, (eval z (q i)).im = 0) := fun z => by
    constructor
    · rintro ⟨k1, k2⟩
      have k3 := (hK z).1 k1
      exact ⟨Complex.ext k2 (EVMIL.sq_pos hQ k3.1 k3.2).1, k3.2⟩
    · rintro ⟨k1, k2⟩
      refine ⟨(hK z).2 ⟨fun h => ?_, k2⟩, by rw [k1]; rfl⟩
      have h3 := SETCMP.eval_smul hP.hom (0 : ℂ) z
      rw [zero_smul, ← h, k1, zero_pow hD, zero_mul] at h3
      exact one_ne_zero h3
  have hst' : ∀ g (x : hP.Lev), (∀ i, (eval x.1 (q i)).im = 0) → ∀ i, (eval (AY.smul g x).1 (q i)).im = 0 := fun g x hx => by
    have k1 := KC_dih hM χ hm2 hst hH g ((hZ x.1).2 ⟨x.2, hx⟩).1
    rw [hAY]; exact ((hK _).1 k1).2
  have Hg : ∀ g t x, H (t, AY.smul g x) = AY.smul g (H (t, x)) := fun g t x => by
    have k : ∀ y : hP.Lev, H (t, ⟨cjv y.1, cjL y⟩) = ⟨cjv (H (t, y)).1, cjL _⟩ := fun y => by
      obtain ⟨h, k⟩ := a4 y; exact Subtype.ext (k t)
    obtain ⟨w, d⟩ := g
    cases d with
    | r i => exact a3 (ge cs hD w i) t x
    | sr i => exact (k (ge cs hD w i • x)).trans (Subtype.ext (congrArg (fun y : hP.Lev => cjv y.1) (a3 (ge cs hD w i) t x)))
  refine ⟨q, fun i => hd ▸ hq i, fun w z => ?_, fun v i => Z2EVEN.q_real hQ v i, fun z => ⟨fun h => GLU.Q_zero hQ (funext h), ?_⟩, hP, aC cs hD, aC_ok hD, AY, hAY, hst', ⟨H, h0, a1, a2, Hg⟩, fun s => ⟨_, aX_ok hM χ hm2 s⟩, fun s a h => ?_⟩
  · have := hQ.equi w z
    rwa [EVMIL.wC_gC, EVMIL.wC_gC] at this
  · rintro rfl i
    have := congrFun (hQ.hom 0 0) i
    rwa [zero_smul, zero_pow GLU.deg_ne, zero_smul] at this
  obtain rfl := aX_uq hM χ hm2 h
  letI := aX hM χ hm2 s
  haveI : N3REC.GInv (DG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
  have Ph : ∀ g z, eval ((aC cs hD).smul g z) (EVMIL.sqQ M q) = eval z (EVMIL.sqQ M q) ∨ eval ((aC cs hD).smul g z) (EVMIL.sqQ M q) = (starRingEnd ℂ) (eval z (EVMIL.sqQ M q)) := fun g z => by
    obtain ⟨w, d⟩ := g
    cases d with
    | r i => exact Or.inl (hP.inv' (ge cs hD w i) z)
    | sr i => exact Or.inr ((PLZ1M.cj_sq χ hQ _).trans (congrArg _ (hP.inv' (ge cs hD w i) z)))
  obtain ⟨e0, he0⟩ := secD hM χ hm2 hst hH (N := fun z => (eval z (EVMIL.sqQ M q)).re) (Complex.continuous_re.comp (MvPolynomial.continuous_eval _))
    (fun r _ z => by
      rw [show r • z = (r : ℂ) • z from (algebraMap_smul ℂ r z).symm, SETCMP.eval_smul hP.hom, ← Complex.ofReal_pow, Complex.re_ofReal_mul])
    (fun z hz => (EVMIL.sq_pos hQ ((hK z).1 hz).1 ((hK z).1 hz).2).2) (fun g z => by
      rcases Ph g z with k | k <;> simp only [k, Complex.conj_re]) s
  let κ : {z : B → ℂ // z ∈ SETCMP.KC cs χ st m Φ' ∧ (eval z (EVMIL.sqQ M q)).re = 1} ≃ₜ {x : hP.Lev // ∀ i, (eval x.1 (q i)).im = 0} :=
    { toFun := fun z => ⟨⟨z.1, ((hZ z.1).1 z.2).1⟩, ((hZ z.1).1 z.2).2⟩
      invFun := fun x => ⟨x.1.1, (hZ x.1.1).2 ⟨x.1.2, x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let e := e0.trans κ
  have hee : ∀ (g : DG cs (m * χ.order + 2)) t, (e (g • t)).1 = AY.smul g (e t).1 := fun g t => Subtype.ext ((he0 g t).trans (hAY g (e t).1).symm)
  refine ⟨⟨e, hee⟩, ?_, ?_⟩
  · letI := AY
    have es : ∀ (g : DG cs (m * χ.order + 2)) (y y' : {x : hP.Lev // ∀ i, (eval x.1 (q i)).im = 0}), y'.1 = AY.smul g y.1 → e.symm y' = g • e.symm y := fun g y y' h => e.injective (by
      rw [e.apply_symm_apply]; exact Subtype.ext (h.trans (by rw [hee, e.apply_symm_apply])))
    let H1 : C(hP.Lev, {x : hP.Lev // ∀ i, (eval x.1 (q i)).im = 0}) := ⟨fun x => ⟨H (1, x), a1 x⟩, (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    let f : C(HXP3T95HT.R (MILROT.Kx χ m), hP.Lev) := ⟨fun t => (e t).1, continuous_subtype_val.comp e.continuous⟩
    let f' : C(hP.Lev, HXP3T95HT.R (MILROT.Kx χ m)) := ⟨fun x => e.symm (H1 x), e.symm.continuous.comp H1.continuous⟩
    refine ⟨f, f', fun g t => hee g t, fun g x => es g _ _ (Hg g 1 x), ?_, ?_⟩
    · have k : f'.comp f = ContinuousMap.id _ := ContinuousMap.ext fun t => by
        change e.symm (H1 (e t).1) = t
        rw [show H1 (e t).1 = e t from Subtype.ext (a2 1 _ (e t).2), e.symm_apply_apply]
      rw [k]; exact GHo.refl _ fun _ _ => rfl
    · refine GHo.symm ⟨⟨H, fun x => h0 x, fun x => ?_⟩, fun g t x => Hg g t x⟩
      change H (1, x) = (e (e.symm (H1 x))).1
      rw [e.apply_symm_apply]; rfl
  · have hN : MILROT.IsGood cs (m * χ.order + 2) (-(EVMIL.sqQ M q)) :=
      { hom := hP.hom.neg
        inv := fun w z => by rw [map_neg, map_neg, hP.inv]
        crit := fun x hx => hP.crit x fun i => by have := hx i; rwa [map_neg, map_neg, neg_eq_zero] at this }
    refine ⟨hN, fun z => by rw [map_neg, map_neg, map_neg, PLZ1M.cj_sq χ hQ], ?_⟩
    rintro ⟨f, hf⟩
    haveI : Nonempty B := hM.1
    let v : B → ℂ := fun _ => ((1 : ℝ) : ℂ)
    have v0 : v ≠ 0 := fun h => by have := congrFun h (Classical.arbitrary B); simp [v] at this
    have vq : ∀ i, (eval v (q i)).im = 0 := fun i => Z2EVEN.q_real hQ (fun _ => 1) i
    have vc : cjv v = v := funext fun i => Complex.conj_ofReal _
    obtain ⟨p1, p2⟩ := EVMIL.sq_pos hQ v0 vq
    let r : ℝ := (eval v (EVMIL.sqQ M q)).re ^ (-(((m * χ.order + 2 : ℕ) : ℝ))⁻¹)
    have hr : 0 < r := Real.rpow_pos_of_pos p2 _
    have hx : eval ((r : ℂ) • v) (EVMIL.sqQ M q) = 1 := by
      rw [SETCMP.eval_smul hP.hom, show eval v (EVMIL.sqQ M q) = (((eval v (EVMIL.sqQ M q)).re : ℝ) : ℂ) from Complex.ext rfl (by rw [p1]; exact (Complex.ofReal_im _).symm), ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      have hD1 : ((m * χ.order + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have : r ^ (m * χ.order + 2) * (eval v (EVMIL.sqQ M q)).re = 1 := by
        rw [show r ^ (m * χ.order + 2) = ((eval v (EVMIL.sqQ M q)).re ^ (-(((m * χ.order + 2 : ℕ) : ℝ))⁻¹)) ^ (m * χ.order + 2) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul p2.le, neg_mul, inv_mul_cancel₀ hD1, Real.rpow_neg_one, inv_mul_cancel₀ p2.ne']
      rw [this, Complex.ofReal_one]
    let x : {x : hP.Lev // ∀ i, (eval x.1 (q i)).im = 0} := ⟨⟨(r : ℂ) • v, hx⟩, (EVMIL.loc_scale hQ hr ⟨v0, vq⟩).2⟩
    have hS : ((1, DihedralGroup.sr 0) : DG cs (m * χ.order + 2)) • e.symm x = e.symm x := e.injective (Subtype.ext (by
      rw [hee, e.apply_symm_apply]
      refine Subtype.ext ((hAY _ _).trans ?_)
      refine (funext fun i => (aC_ok hD).S _ i).trans ?_
      change cjv ((r : ℂ) • v) = (r : ℂ) • v
      rw [cjv_smul, vc, Complex.conj_ofReal]))
    have h5 := hf (e.symm x)
    rw [hS] at h5
    set y := (f (e.symm x)).1 with hy
    have y1 : eval y (EVMIL.sqQ M q) = -1 := by
      have : eval y (-(EVMIL.sqQ M q)) = 1 := (f (e.symm x)).2
      rw [map_neg] at this; rw [← neg_neg (MvPolynomial.eval y _), this]
    have y0 : y ≠ 0 := fun h => by
      have h3 := SETCMP.eval_smul hP.hom (0 : ℂ) y
      rw [zero_smul, ← h, y1, zero_pow hD, zero_mul] at h3
      norm_num at h3
    have yq : ∀ i, (eval y (q i)).im = 0 := fun i => by
      have h6 := PLZ1M.cj_eval χ hQ y i
      rw [← h5] at h6
      exact Complex.conj_eq_iff_im.1 h6.symm
    have h7 := (EVMIL.sq_pos hQ y0 yq).2
    rw [y1] at h7; norm_num at h7

end PLDIH

end
