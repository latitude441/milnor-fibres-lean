/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.ParkingSystem
import MilnorFibres.ShortProofs.InverseBranches

/-!
# The periodic points of the map `q` are simple (Theorem 6.8)

PRINTED TEXT (Theorem 6.8). "Let $r\ge1$ and $l=(\kappa^r-1)/h$. (1) All fixed points of $q^r$ are simple. (2) For each Coxeter element $c$ there is a bijection from $\{x\in\VC:q^r(x)=x\}$ to $\mathrm{Park}_c(l)$ that commutes with $W$ and carries the multiplication by $e^{2\pi\ii/(lh)}$ to the generator of the cyclic group of order $lh$." Here `m = 2k`, `kappa = kh + 1`, and `q` is the map of Proposition 6.1.

HAND PROOF

Put `f = q^r`, in orthonormal coordinates of `V_C`, and let `p` be a fixed point of `f`.
(a) `q` maps each mirror to itself, so the orbit of `p` stays in the intersection `Y` of the mirrors through `p`. By the determinant formula (6.1) the image of `dq(x)`, for `x` on a mirror `H`, is in `H`. So the image of `df(p)` is in `Y`, and a vector `v` with `df(p) v = v` is in `Y`.
(b) Let `B` be the union of the sections with `Y` of the mirrors that do not contain `Y`. Then `q(B)` is in `B`, `p` is not in `B`, and by (6.1) `d(f|_Y)(x)` is injective for `x` in `Y` with `f(x)` not in `B`. The map `f|_Y` is proper with `|x| <= |f(x)|` for large `x`, as it is homogeneous of degree `kappa^r > 1` with the only zero `0`. It has finitely many fixed points for the same reason.
(c) So the theorem `simple_of_finite` of the module `InverseBranches` (bounded inverse branches near `p`, their means, and the inverse function theorem) gives `v = 0`.
(d) `kappa^r - 1` is divisible by `kh`, where `h` is the order of a Coxeter element, so `q^r` is a system of degree `(l+1)h + 1` with `(l+1)h = kappa^r - 1`. All its fixed points are simple. The Lean form of Theorem 1.1 of the paper on the Strong Parking Conjecture gives the equivariant bijection with the `(l+1)`-noncrossing parking functions.

WHAT LEAN STATES (`periodic_points`)

`cs` is a Coxeter system of a finite group `W` with irreducible matrix `M`; `χ.order` is the order `h` of the Coxeter element; `k = j + 1`, so `m = 2k` and `kappa = (j+1) h + 1`; `pmap q` is the polynomial map with the components `q i`. `EVEN.IsQ` is the list of the properties of the map of Proposition 6.1, with one clause more (`chm`), which fixes the signs of the coordinates of `q` on the chamber. The theorem says:
* there is such a map `q` with homogeneous components of degree `kappa`;
* for each such `q` and each `r >= 1`, each `z` with `q^r(z) = z` and each `v` with `d(q^r)(z) v = v` satisfy `v = 0`;
* there are orthonormal coordinates `R` of the reflection representation, and for each such `R` the map `q^r` in these coordinates is a system of degree `(l+1) h + 1 = kappa^r` whose fixed points are all simple (`Reduced`), and `PaperP.IsoR c l`, the equivariant bijection of the paper on the Strong Parking Conjecture with `Park_c((kappa^r - 1)/h)`, holds for each Coxeter element `c`.

DIFFERENCES. The theorem holds for each map with the properties `EVEN.IsQ`, so for the maps `q` with the sign of the construction only; `periodic_points_printed` in the module `PeriodicPointsSigns` is for each map of Proposition 6.1, with either sign. The parameter `(kappa^r-1)/h` is `l + 1`. No theorem is assumed.

Reader verdict:
- `MilnorFibres.PeriodicPoints.periodic_points`: SAME for the maps `q` with the sign of the construction in the paper, and only for them (corrected after a second comparison), Theorem 6.8: For each r >= 1 no fixed point of q^r has the eigenvalue 1, and there is a bijection onto Park_c((kappa^r-1)/h) that commutes with W and with the cyclic group; the noncrossing parking functions, the rotation and the root of unity agree with the paper on the Strong Parking Conjecture. Extra: q exists, and each Coxeter element c is covered.
The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open MvPolynomial Module Matrix Set Filter Topology FLATMAP FLATFORM NCCount
open EVRETRACT (val val_deriv val_cont val_equ val_smul val_proper)

noncomputable section
namespace MilnorFibres.PeriodicPoints

variable {n : ℕ}

section Iter
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι]

theorem eval_bind (g : ι → MvPolynomial ι ℂ) (p : MvPolynomial ι ℂ) (x : ι → ℂ) : eval x (bind₁ g p) = eval (fun i => eval x (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- the polynomials of the `r`-fold composition of `f` -/
def iter (f : ι → MvPolynomial ι ℂ) : ℕ → ι → MvPolynomial ι ℂ
  | 0 => X
  | r + 1 => fun i => bind₁ (iter f r) (f i)

/-- the map of `ι → ℂ` with the components `f` -/
def pmap (f : ι → MvPolynomial ι ℂ) (x : ι → ℂ) : ι → ℂ := fun i => eval x (f i)

theorem pmap_iter (f : ι → MvPolynomial ι ℂ) (r : ℕ) (x : ι → ℂ) : pmap (iter f r) x = (pmap f)^[r] x := by
  induction r with
  | zero => funext i; exact eval_X i
  | succ r ih => rw [Function.iterate_succ_apply', ← ih]; funext i; exact eval_bind _ _ _

theorem iter_hom {f : ι → MvPolynomial ι ℂ} {D : ℕ} (hf : ∀ i, (f i).IsHomogeneous D) (r : ℕ) (i : ι) : (iter f r i).IsHomogeneous (D ^ r) := by
  induction r generalizing i with
  | zero => exact isHomogeneous_X _ _
  | succ r ih => exact (hf i).aeval _ ih

theorem iter_zero {f : ι → MvPolynomial ι ℂ} (h0 : ∀ x, (∀ i, eval x (f i) = 0) → x = 0) (r : ℕ) (x : ι → ℂ) (h : ∀ i, eval x (iter f r i) = 0) : x = 0 := by
  have h1 : (pmap f)^[r] x = 0 := by rw [← pmap_iter]; exact funext h
  clear h
  induction r generalizing x with
  | zero => exact h1
  | succ r ih => exact h0 x fun i => congrFun (ih _ h1) i

theorem pmap_smooth (f : ι → MvPolynomial ι ℂ) : ContDiff ℂ 2 (pmap f) := contDiff_pi.mpr fun i => by
  show ContDiff ℂ 2 fun x : ι → ℂ => eval x (f i)
  induction f i using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p j hp => simpa using hp.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).contDiff)
end Iter

theorem val_iter (f : Fin n → MvPolynomial (Fin n) ℂ) (r : ℕ) (x : Fin n → ℂ) : val (iter f r) x = (val f)^[r] x := pmap_iter f r x

/-- the chain rule -/
theorem evJ_iter (f : Fin n → MvPolynomial (Fin n) ℂ) (r : ℕ) (x v : Fin n → ℂ) : evJ (iter f (r + 1)) x *ᵥ v = evJ f ((val f)^[r] x) *ᵥ (evJ (iter f r) x *ᵥ v) := by
  have h1 := (val_deriv (iter f (r + 1)) x).hasFDerivAt
  have h2 : HasFDerivAt (val f) (LinearMap.toContinuousLinearMap (evJ f ((val f)^[r] x)).mulVecLin) (val (iter f r) x) := by
    rw [val_iter]; exact (val_deriv f _).hasFDerivAt
  have h3 := h2.comp x (val_deriv (iter f r) x).hasFDerivAt
  have e : val f ∘ val (iter f r) = val (iter f (r + 1)) := funext fun y => by rw [Function.comp_apply, val_iter, val_iter, Function.iterate_succ_apply']
  rw [e] at h3
  exact congrArg (fun T : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) => T v) (h1.unique h3)

variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}

/-- `f` maps each mirror to itself -/
theorem mirror_val (hf : Flat W h k f) {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : g ∈ W) (hb : IsReflIn b g) {x : Fin n → ℂ} (hx : NCL.cr b.ofLp ⬝ᵥ x = 0) :
    NCL.cr b.ofLp ⬝ᵥ val f x = 0 := (fix_iff hb _).mp (by rw [← val_equ hf hg, (fix_iff hb x).mpr hx])

theorem mirror_iter (hf : Flat W h k f) {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : g ∈ W) (hb : IsReflIn b g) {x : Fin n → ℂ} (hx : NCL.cr b.ofLp ⬝ᵥ x = 0) (r : ℕ) :
    NCL.cr b.ofLp ⬝ᵥ (val f)^[r] x = 0 := by
  induction r with
  | zero => exact hx
  | succ r ih => rw [Function.iterate_succ_apply']; exact mirror_val hf hg hb ih

/-- at a point of a mirror the image of `df` is in the mirror -/
theorem mirror_image (hf : Flat W h k f) (hk : 1 ≤ k) {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : g ∈ W) (hb : IsReflIn b g) {x : Fin n → ℂ} (hx : NCL.cr b.ofLp ⬝ᵥ x = 0) (v : Fin n → ℂ) :
    NCL.cr b.ofLp ⬝ᵥ (evJ f x *ᵥ v) = 0 := by
  have h1 : ∀ j, ∑ i, ((b.ofLp i : ℝ) : ℂ) * evJ f x i j = 0 := fun j => by
    obtain ⟨p, hp⟩ := row_dvd hf hg hb j
    have h2 := congrArg (eval x) hp
    rw [map_mul, map_pow, eval_lf, hx, zero_pow (by omega), zero_mul, map_sum] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]; rfl
  rw [dotProduct_mulVec]
  have h3 : NCL.cr b.ofLp ᵥ* evJ f x = 0 := funext h1
  rw [h3, zero_dotProduct]

/-- lower bound of the norm for large vectors -/
theorem grows [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (hkh : 1 ≤ k * h) : ∃ R0 : ℝ, ∀ x, R0 < ‖x‖ → ‖x‖ ≤ ‖val f x‖ := by
  obtain ⟨δ, hδ, hb⟩ := EVRETRACT.val_bound hf hd
  refine ⟨max 1 (1 / δ), fun x hx => ?_⟩
  have h1 : 1 < ‖x‖ := (le_max_left _ _).trans_lt hx
  have h2 : 1 / δ < ‖x‖ := (le_max_right _ _).trans_lt hx
  have hx0 : (0 : ℝ) < ‖x‖ := by linarith
  have hc : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  let y := ((‖x‖ : ℝ) : ℂ)⁻¹ • x
  have hy : ‖y‖ = 1 := by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hx0.ne']
  have hxy : x = ((‖x‖ : ℝ) : ℂ) • y := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h3 := hb y hy.ge
  rw [hy, mul_one] at h3
  have h4 : ‖val f x‖ = ‖x‖ ^ (k * h + 1) * ‖val f y‖ := by
    conv_lhs => rw [hxy, val_smul hf, norm_smul, norm_pow, Complex.norm_real, norm_norm]
  rw [h4, pow_succ]
  have h5 : ‖x‖ ≤ ‖x‖ ^ (k * h) := le_self_pow₀ h1.le (by omega)
  have h6 : 1 ≤ ‖x‖ * δ := by rw [div_lt_iff₀ hδ] at h2; exact h2.le
  calc ‖x‖ = 1 * ‖x‖ := (one_mul _).symm
    _ ≤ (‖x‖ * δ) * ‖x‖ := by gcongr
    _ ≤ (‖x‖ ^ (k * h) * ‖val f y‖) * ‖x‖ := by gcongr
    _ = _ := by ring

/-- **Each fixed point of each iterate is simple** (coordinates of `V`) -/
theorem iterate_simple [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (hk : 1 ≤ k) (hh : 1 ≤ h) {r : ℕ} (hr : 1 ≤ r) {p : Fin n → ℂ} (hp : (val f)^[r] p = p) {v : Fin n → ℂ} (hv : evJ (iter f r) p *ᵥ v = v) : v = 0 := by
  classical
  have hkh : 1 ≤ k * h := Nat.mul_pos hk hh
  let Y := flatOf W p
  -- step (a): the eigenvector is in `Y`
  have hvY : v ∈ Y := fun b g hg hb hbp => by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [← hv, evJ_iter]
    exact mirror_image hf hk hg hb (mirror_iter hf hg hb hbp s) _
  have hYf : ∀ y ∈ Y, val f y ∈ Y := fun y hy b g hg hb hbp => mirror_val hf hg hb (hy b g hg hb hbp)
  -- the restriction to `Y`
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective Y.subtype (LinearMap.ker_eq_bot.mpr Y.injective_subtype)
  have hπ' : ∀ (y : Fin n → ℂ) (hy : y ∈ Y), π y = ⟨y, hy⟩ := fun y hy => congrArg (fun T : Y →ₗ[ℂ] Y => T ⟨y, hy⟩) hπ
  let π' : (Fin n → ℂ) →L[ℂ] Y := LinearMap.toContinuousLinearMap π
  let G : Y → Y := fun y => π' (val f y.1)
  have hG : ∀ y : Y, (G y).1 = val f y.1 := fun y => congrArg Subtype.val (hπ' _ (hYf _ y.2))
  have hGi : ∀ (s : ℕ) (y : Y), (G^[s] y).1 = (val f)^[s] y.1 := fun s => by
    induction s with
    | zero => exact fun y => rfl
    | succ s ih => exact fun y => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hG, ih]
  have cval : ContDiff ℂ 2 (val f) := pmap_smooth f
  have cG : ContDiff ℂ 2 G := π'.contDiff.comp (cval.comp Y.subtypeL.contDiff)
  have cGi : ∀ s, ContDiff ℂ 2 (G^[s]) := fun s => by
    induction s with
    | zero => exact contDiff_id
    | succ s ih => rw [Function.iterate_succ']; exact cG.comp ih
  -- its derivative
  have dG : ∀ (s : ℕ) (y w : Y), (fderiv ℂ (G^[s]) y w).1 = evJ (iter f s) y.1 *ᵥ w.1 := fun s y w => by
    have h1 : HasFDerivAt (fun y : Y => (G^[s] y).1) (Y.subtypeL.comp (fderiv ℂ (G^[s]) y)) y := Y.subtypeL.hasFDerivAt.comp y (((cGi s).differentiable (by norm_num)) y).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Y => val (iter f s) y.1) ((LinearMap.toContinuousLinearMap (evJ (iter f s) y.1).mulVecLin).comp Y.subtypeL) y :=
      (val_deriv (iter f s) y.1).hasFDerivAt.comp y Y.subtypeL.hasFDerivAt
    have e : (fun y : Y => (G^[s] y).1) = fun y : Y => val (iter f s) y.1 := funext fun y => by rw [hGi, val_iter]
    rw [e] at h1
    exact congrArg (fun T : Y →L[ℂ] (Fin n → ℂ) => T w) (h1.unique h2)
  -- the bad set
  have := fin_refl (W := W)
  let B : Set Y := ⋃ s : Refl W, {y | NCL.cmat s.1 *ᵥ p ≠ p ∧ NCL.cmat s.1 *ᵥ y.1 = y.1}
  have hBc : IsClosed B := isClosed_iUnion_of_finite fun s => by
    by_cases h0 : NCL.cmat s.1 *ᵥ p ≠ p
    · have : {y : Y | NCL.cmat s.1 *ᵥ p ≠ p ∧ NCL.cmat s.1 *ᵥ y.1 = y.1} = {y : Y | NCL.cmat s.1 *ᵥ y.1 = y.1} := by ext y; simp [h0]
      rw [this]
      exact isClosed_eq (Continuous.matrix_mulVec continuous_const continuous_subtype_val) continuous_subtype_val
    · have : {y : Y | NCL.cmat s.1 *ᵥ p ≠ p ∧ NCL.cmat s.1 *ᵥ y.1 = y.1} = ∅ := by ext y; simp [not_not.mp h0]
      rw [this]; exact isClosed_empty
  have hB1 : MapsTo G B B := fun y hy => by
    obtain ⟨s, h1, h2⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨s, h1, by rw [hG, ← val_equ hf s.2.1, h2]⟩
  have hBi : ∀ s, MapsTo (G^[s]) B B := fun s => hB1.iterate s
  have hfl : ∀ y : Y, y ∉ B → ∀ w : Y, w.1 ∈ flatOf W y.1 := fun y hy w b g hg hb hby => by
    refine w.2 b g hg hb ?_
    by_contra h0
    exact hy (mem_iUnion.mpr ⟨⟨g, hg, b, hb⟩, fun h1 => h0 ((fix_iff hb p).mp h1), (fix_iff hb y.1).mpr hby⟩)
  have hinj : ∀ (s : ℕ) (y : Y), G^[s] y ∉ B → ∀ w : Y, evJ (iter f s) y.1 *ᵥ w.1 = 0 → w = 0 := fun s => by
    induction s with
    | zero =>
      intro y _ w hw
      have := dG 0 y w
      rw [hw] at this
      have h1 : fderiv ℂ (G^[0]) y w = w := by rw [Function.iterate_zero, fderiv_id]; rfl
      rw [h1] at this; exact Subtype.ext this
    | succ s ih =>
      intro y hy w hw
      rw [Function.iterate_succ_apply'] at hy
      have hs : G^[s] y ∉ B := fun h0 => hy (hB1 h0)
      rw [evJ_iter, ← hGi, ← dG] at hw
      have h1 := inj_on hf hd (G^[s] y).1 (hfl _ hs (fderiv ℂ (G^[s]) y w)) (zero_mem _) (by
        rw [mulVecLin_apply, mulVecLin_apply, hw, mulVec_zero])
      rw [dG] at h1
      exact ih y hs w h1
  have prG : IsProperMap G := by
    refine isProperMap_of_comp_of_inj cG.continuous continuous_subtype_val ?_ Subtype.val_injective
    have e : (Subtype.val ∘ G : Y → Fin n → ℂ) = val f ∘ Subtype.val := funext hG
    rw [e]
    exact (val_proper hf hd).comp (Submodule.closed_of_finiteDimensional Y).isClosedEmbedding_subtypeVal.isProperMap
  have prGi : ∀ s, IsProperMap (G^[s]) := fun s => by
    induction s with
    | zero => exact Homeomorph.isProperMap (Homeomorph.refl _)
    | succ s ih => rw [Function.iterate_succ']; exact prG.comp ih
  obtain ⟨R0, hR⟩ := grows hf hd hkh
  have hgr : ∀ (s : ℕ) (y : Y), R0 < ‖y‖ → ‖y‖ ≤ ‖G^[s] y‖ := fun s y hy => by
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      refine ih.trans ?_
      have := hR (G^[s] y).1 (hy.trans_le ih)
      rw [← hG] at this; exact this
  have hD : 2 ≤ (k * h + 1) ^ r := (by omega : 2 ≤ k * h + 1).trans (le_self_pow₀ (by omega) (by omega))
  have hfin : {y : Y | G^[r] y = y}.Finite := by
    have h1 := NRK1.fix_finite hD (iter f r) (iter_hom hf.hom r) (iter_zero (zero_of hf hd) r)
    refine (h1.preimage (Subtype.val_injective.injOn (s := univ)|>.mono (subset_univ _))).subset fun y hy i => ?_
    have h2 : val (iter f r) y.1 = y.1 := by rw [val_iter, ← hGi]; exact congrArg Subtype.val hy
    rw [map_sub, eval_X, sub_eq_zero]; exact congrFun h2 i
  let p' : Y := ⟨p, self_mem p⟩
  have hpB : p' ∉ B := fun h0 => by
    obtain ⟨s, h1, h2⟩ := mem_iUnion.mp h0
    exact h1 h2
  have h9 := InverseBranches.simple_of_finite (f := G^[r]) (B := B) (cGi r) hBc (hBi r)
    (fun y hy w hw => hinj r y hy w (by rw [← dG, hw]; rfl)) (prGi r) (hgr r) hfin hpB (Subtype.ext ((hGi r p').trans hp)) (v := ⟨v, hvY⟩) (Subtype.ext ((dG r p' ⟨v, hvY⟩).trans hv))
  exact congrArg Subtype.val h9

/-! ## The statement for the map of Proposition 6.1 -/
section Coxeter
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open EVMIL (T T_add T_smul T_inj0)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the coordinate change as a continuous linear map -/
def TL (R : C86.Rlz cs (Fintype.card B)) : (B → ℂ) →L[ℂ] (Fin (Fintype.card B) → ℂ) :=
  LinearMap.toContinuousLinearMap { toFun := T R, map_add' := T_add R, map_smul' := T_smul R }

theorem T_iter {R : C86.Rlz cs (Fintype.card B)} {q : B → MvPolynomial B ℂ} {f : Fin (Fintype.card B) → MvPolynomial (Fin (Fintype.card B)) ℂ} (h : ∀ z, T R (pmap q z) = val f (T R z)) (r : ℕ) (z : B → ℂ) :
    T R ((pmap q)^[r] z) = (val f)^[r] (T R z) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]

/-- **Each solution of `q^r(z) = z` is simple.** -/
theorem q_iterate_simple (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (j : ℕ) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ ((j + 1) + (j + 1)) (pmap q)) {r : ℕ} (hr : 1 ≤ r)
    {z : B → ℂ} (hz : (pmap q)^[r] z = z) {v : B → ℂ} (hv : fderiv ℂ (pmap q)^[r] z v = v) : v = 0 := by
  obtain ⟨R⟩ := C86.exists_real cs
  obtain ⟨f, hf, hd, -, h⟩ := EVFREE.flat_ex hM χ R (by omega : 1 ≤ j + 1) hQ
  have : Finite R.G := (R.irr hM).fin
  have hh : 1 ≤ χ.order := show 0 < χ.order from orderOf_pos _
  have h1 : HasFDerivAt (fun z => T R ((pmap q)^[r] z)) ((TL R).comp (fderiv ℂ (pmap q)^[r] z)) z := by
    have h2 : ContDiff ℂ 2 (pmap q)^[r] := by
      have : (pmap q)^[r] = pmap (iter q r) := funext fun x => (pmap_iter q r x).symm
      rw [this]; exact pmap_smooth _
    exact (TL R).hasFDerivAt.comp z ((h2.differentiable (by norm_num)) z).hasFDerivAt
  have h2 : HasFDerivAt (fun z => val (iter f r) (T R z)) ((LinearMap.toContinuousLinearMap (evJ (iter f r) (T R z)).mulVecLin).comp (TL R)) z :=
    HasFDerivAt.comp z (val_deriv (iter f r) (T R z)).hasFDerivAt (TL R).hasFDerivAt
  have e : (fun z => T R ((pmap q)^[r] z)) = fun z => val (iter f r) (T R z) := funext fun z => by rw [val_iter]; exact T_iter h r z
  rw [e] at h1
  have h3 : T R (fderiv ℂ (pmap q)^[r] z v) = evJ (iter f r) (T R z) *ᵥ T R v := congrArg (fun A : (B → ℂ) →L[ℂ] (Fin (Fintype.card B) → ℂ) => A v) (h1.unique h2)
  rw [hv] at h3
  exact T_inj0 R (iterate_simple hf hd (by omega) hh hr (by rw [← T_iter h, hz]) h3.symm)

/-- **The periodic points of `q` and the noncrossing parking functions.** -/
theorem periodic_points (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (j : ℕ) :
    (∃ q : B → MvPolynomial B ℂ, (∀ i, (q i).IsHomogeneous ((j + 1) * χ.order + 1)) ∧ EVEN.IsQ cs χ ((j + 1) + (j + 1)) (pmap q)) ∧
    ∀ q : B → MvPolynomial B ℂ, EVEN.IsQ cs χ ((j + 1) + (j + 1)) (pmap q) → ∀ r : ℕ, 1 ≤ r →
      (∀ z, (pmap q)^[r] z = z → ∀ v, fderiv ℂ (pmap q)^[r] z v = v → v = 0) ∧
      Nonempty (C86.Rlz cs (Fintype.card B)) ∧ ∀ R : C86.Rlz cs (Fintype.card B), NCCount.IsFinIrrRefl R.G ∧ (∃ c : R.G, NCCount.IsCoxeterElt R.G c) ∧
        ∃ f : Fin (Fintype.card B) → MvPolynomial (Fin (Fintype.card B)) ℂ, (∀ z, T R (pmap q z) = val f (T R z)) ∧ (∀ x, val (iter f r) x = (val f)^[r] x) ∧
          ∀ c : R.G, NCCount.IsCoxeterElt R.G c → orderOf c = χ.order ∧ ∃ l : ℕ, (l + 1) * orderOf c + 1 = ((j + 1) * χ.order + 1) ^ r ∧
            PaperP.IsSys R.G ((l + 1) * orderOf c + 1) (iter f r) ∧ PaperP.Reduced (iter f r) ∧ PaperP.IsoR c l (iter f r) := by
  refine ⟨((QLINK.unitProof_QLINK B W M cs hM χ j).1), fun q hQ r hr => ⟨fun z hz v hv => q_iterate_simple hM χ j hQ hr hz hv, C86.exists_real cs, fun R => ?_⟩⟩
  obtain ⟨f, hf, hd, -, h⟩ := EVFREE.flat_ex hM χ R (by omega : 1 ≤ j + 1) hQ
  have hW := R.irr hM
  have : Finite R.G := hW.fin
  have hc0 := R.cox rfl χ
  refine ⟨hW, ⟨_, hc0⟩, f, h, val_iter f r, fun c hc => ?_⟩
  have ho : orderOf c = χ.order := (VI97.order_eq hW hc hc0).trans (MulEquiv.orderOf_eq R.e _)
  have hh : 1 ≤ χ.order := by rw [← ho]; exact orderOf_pos _
  let κ := (j + 1) * χ.order + 1
  have h1 : 1 ≤ (j + 1) * χ.order := Nat.mul_pos (by omega) hh
  have hκ : κ ≤ κ ^ r := le_self_pow₀ (by omega) (by omega)
  obtain ⟨m, hm⟩ : (j + 1) * χ.order ∣ κ ^ r - 1 := by
    have := Nat.sub_dvd_pow_sub_pow κ 1 r
    rwa [one_pow] at this
  have hm0 : m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm; omega
  have hl : ((j + 1) * m - 1 + 1) * orderOf c + 1 = κ ^ r := by
    have : 1 ≤ (j + 1) * m := Nat.mul_pos (by omega) (by omega)
    rw [Nat.sub_add_cancel this, ho, show (j + 1) * m * χ.order = (j + 1) * χ.order * m by ring, ← hm]; omega
  have hsys : PaperP.IsSys R.G (((j + 1) * m - 1 + 1) * orderOf c + 1) (iter f r) := by
    rw [hl]
    refine ⟨⟨iter_hom hf.hom r, fun w x i => ?_⟩, iter_zero (zero_of hf hd) r⟩
    have h2 : ∀ s : ℕ, (val f)^[s] (NCL.cmat w.1 *ᵥ x) = NCL.cmat w.1 *ᵥ (val f)^[s] x := fun s => by
      induction s with
      | zero => rfl
      | succ s ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, val_equ hf w.2]
    have h3 := congrFun (h2 r) i
    rw [← val_iter, ← val_iter] at h3
    rw [C86.cM_eq]; exact h3
  have hred : PaperP.Reduced (iter f r) := fun x hx u hu => by
    refine iterate_simple hf hd (by omega) hh hr (p := x) ?_ hu
    rw [← val_iter]
    funext i
    exact hx i
  exact ⟨ho, _, hl, hsys, hred, (QLINK.iso_iff_reduced hW hc _ hsys).mpr hred⟩
end Coxeter

end MilnorFibres.PeriodicPoints
end

#print axioms MilnorFibres.PeriodicPoints.iterate_simple
#print axioms MilnorFibres.PeriodicPoints.q_iterate_simple
#print axioms MilnorFibres.PeriodicPoints.periodic_points
