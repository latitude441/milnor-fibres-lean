/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.Strong.Generic
public import Library.MilnorBase.ComplexReflection.GaloisTwists
public import Library.MilnorBase.ComplexReflection.GroupsForParking
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength

@[expose] public section

/-!
# A real reflection group as a complex reflection group

HAND PROOF. Let `W` be a finite irreducible real reflection group. The matrices in an orthonormal basis give an injective
homomorphism from `W` to the complex matrices.
(1) The complex representation is irreducible. Let `U` be a stable subspace. If `U` contains a simple root, the real vectors
in `U` are a stable real subspace that is not `0`, so they are all real vectors, and `U` is the whole space. If not, each
simple reflection fixes `U` pointwise, so a Coxeter element `c` does it also; but `c` has no fixed vector except `0`.
(2) For a simple reflection `s` the matrix `1 - s` has rank `1`, and the simple reflections generate `W`. So `W` is a
complex reflection group (`crg`).
(3) Let `h` be the order of `c`. All degrees are at most `h`, `c` has an eigenvector with a trivial stabilizer for a
primitive `h`-th root of unity, and `c` is a product of `n` reflections. So the theorem on complex reflection groups
`reflection_A` gives the duality of degrees and codegrees (`dual`).
(4) `c` is regular also for `exp(-2πi/h)`: use (3) for `c⁻¹`.
(5) The real and the complex fixed spaces have the same dimension, and the reflection length is the rank of `1 - g`. So the
real and the complex definitions give the same parking functions, the same action of `W` and the same cyclic generator
(`mem_park`, `Ps_act`, `Ps_gen`).

FIDELITY. This is a support file and it states no printed result of the papers.
-/

open MvPolynomial Module Matrix

namespace P6R95

variable {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))

/-- `W` as a group of complex matrices, on `V_ℂ`. -/
noncomputable abbrev cx : Subgroup (GL (Fin n) ℂ) := (GSTRONG.cρ W).range

end P6R95

namespace HXP6R95Aux

open P6R95 NCCount

open NCL (cmat cr re' im' ac EV)

open ComplexParking (IsCRG IsFinIrr IsRefl mat LPark cosetFix rlen)

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}

/-- `W` onto its group of complex matrices. -/
noncomputable def e (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) : W →* cx W := (GSTRONG.cρ W).rangeRestrict

theorem e_surj : Function.Surjective (e W) := (GSTRONG.cρ W).rangeRestrict_surjective

theorem mat_e (w : W) : mat (e W w) = cmat w.1 := rfl

theorem e_inj : Function.Injective (e W) := fun g h H => by
  have h1 : cmat g.1 = cmat h.1 := by rw [← mat_e, H, mat_e]
  refine Subtype.ext (LinearIsometryEquiv.ext fun x => WithLp.ofLp_injective 2 (funext fun i => ?_))
  have h2 := congrFun (NCL.cmat_real g x) i
  rw [h1, NCL.cmat_real h x] at h2
  exact (Complex.ofReal_injective h2).symm

/-- A `W`-invariant complex subspace is `0` or everything. -/
theorem irr {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (U : Submodule ℂ (Fin n → ℂ)) (hU : ∀ w : W, ∀ x ∈ U, cmat w.1 *ᵥ x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  obtain ⟨α, s, hs, hcs⟩ := NCL.cox_sys hc
  by_cases h : ∃ i, ac α i ∈ U
  · right
    obtain ⟨i, hi⟩ := h
    let E : Submodule ℝ (EV n) :=
      { carrier := {x | cr x.ofLp ∈ U}
        add_mem' := fun {a b} ha hb => by
          have : cr (a + b).ofLp = cr a.ofLp + cr b.ofLp := by funext i; simp [cr]
          change cr (a + b).ofLp ∈ U
          rw [this]; exact U.add_mem ha hb
        zero_mem' := by
          have : cr (0 : EV n).ofLp = 0 := by funext i; simp [cr]
          change cr (0 : EV n).ofLp ∈ U
          rw [this]; exact U.zero_mem
        smul_mem' := fun r a ha => by
          have : cr (r • a).ofLp = (r : ℂ) • cr a.ofLp := by funext i; simp [cr]
          change cr (r • a).ofLp ∈ U
          rw [this]; exact U.smul_mem _ ha }
    have hE : ∀ x : EV n, x ∈ E ↔ cr x.ofLp ∈ U := fun x => Iff.rfl
    rcases hW.irr E (fun g hg x hx => by
        rw [hE, ← NCL.cmat_real ⟨g, hg⟩ x]
        exact hU ⟨g, hg⟩ _ hx) with h1 | h1
    · have h2 : α i ∈ E := hi
      rw [h1, Submodule.mem_bot] at h2
      exact absurd h2 (α.ne_zero i)
    · have h2 : ∀ x : Fin n → ℝ, cr x ∈ U := fun x => by
        have : WithLp.toLp 2 x ∈ E := by rw [h1]; exact Submodule.mem_top
        exact this
      refine eq_top_iff.mpr fun z _ => ?_
      rw [NCL.re_im z]
      exact U.add_mem (h2 _) (U.smul_mem _ (h2 _))
  · left
    push Not at h
    have h1 : ∀ i, ∀ z ∈ U, cmat (s i).1 *ᵥ z = z := fun i z hz => by
      have h2 := hU (s i) z hz
      rw [hs.capply] at h2 ⊢
      have h3 : (2 * (ac α i ⬝ᵥ z)) • ac α i ∈ U := by
        have := U.sub_mem hz h2
        rwa [sub_sub_cancel] at this
      have h4 : 2 * (ac α i ⬝ᵥ z) = 0 := by
        by_contra h5
        exact h i ((U.smul_mem_iff h5).mp h3)
      rw [h4, zero_smul, sub_zero]
    have h2 : ∀ w : W, ∀ z ∈ U, cmat w.1 *ᵥ z = z := fun w => by
      have hw : w ∈ Subgroup.closure (Set.range s) := by rw [hs.gen]; exact Subgroup.mem_top w
      induction hw using Subgroup.closure_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h1 i
      | one => intro z _; rw [NCL.cmat_one, one_mulVec]
      | mul x y _ _ hx hy => intro z hz; rw [NCL.cmat_mul, ← mulVec_mulVec, hy z hz, hx z hz]
      | inv x _ hx =>
        intro z hz
        have h3 : cmat (x⁻¹ * x).1 *ᵥ z = z := by rw [inv_mul_cancel, NCL.cmat_one, one_mulVec]
        rwa [NCL.cmat_mul, ← mulVec_mulVec, hx z hz] at h3
    exact (Submodule.eq_bot_iff U).mpr fun z hz => NCL.cox_fixC hc z (h2 c z hz)

/-- A simple reflection is a reflection of the complex group. -/
theorem refl {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (hs : NCL.Sys W α s) (i : Fin n) : IsRefl (e W (s i)) := by
  have h1 : 1 - mat (e W (s i)) = vecMulVec ((2 : ℂ) • ac α i) (ac α i) := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [sub_mulVec, one_mulVec, mat_e, hs.capply, sub_sub_cancel, vecMulVec_mulVec]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  unfold ComplexParking.IsRefl
  refine le_antisymm (by rw [h1]; exact rank_vecMulVec_le _ _) (Nat.one_le_iff_ne_zero.mpr fun h0 => ?_)
  have h4 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
  have h2 : ac α i ≠ 0 := fun h3 => α.ne_zero i (WithLp.ofLp_injective 2 (funext fun k => Complex.ofReal_injective (congrFun h3 k)))
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h2
  have h3 := congrFun (LinearMap.congr_fun h4 (Pi.single k 1)) k
  rw [mulVecLin_apply, h1, mulVec_single_one, Matrix.col_apply, vecMulVec_apply] at h3
  simp only [Pi.smul_apply, smul_eq_mul, LinearMap.zero_apply, Pi.zero_apply] at h3
  exact hk (by simpa using h3)

theorem n_pos (hW : IsFinIrrRefl W) : 0 < n := by
  have := hW.nontriv
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact absurd this (not_nontrivial _)
  · exact h

theorem crg {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) : IsCRG (cx W) := by
  obtain ⟨α, s, hs, hcs⟩ := NCL.cox_sys hc
  have := hW.fin
  refine { finite := Finite.of_surjective _ (e_surj (W := W)), irr := fun U hU => irr hW hc U fun w x hx => hU (e W w) x hx, nontriv := ⟨e W c, fun h => ?_⟩, gen := ?_ }
  · have h1 : cmat c.1 = 1 := by rw [← mat_e, h]; rfl
    have h2 := NCL.cox_fixC hc (fun _ => 1) (by rw [h1, one_mulVec])
    exact one_ne_zero (congrFun h2 ⟨0, n_pos hW⟩)
  · have h1 := congrArg (Subgroup.map (e W)) hs.gen
    rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective _ e_surj] at h1
    rw [eq_top_iff, ← h1]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact refl hs i

theorem deg_of {d : Fin n → ℕ} {p : Fin n → MvPolynomial (Fin n) ℂ} (hp : NCL.BasicInv W p d) : ComplexParking.IsDegrees (cx W) d := by
  refine ⟨p, hp.hom, fun i w x => ?_, fun f hf => hp.gen f fun g hg x => hf (e W ⟨g, hg⟩) x⟩
  obtain ⟨w, rfl⟩ := e_surj w
  exact hp.inv w.1 w.2 x i

theorem not_fix {v : Fin n → ℂ} (hv : ∀ g ∈ W, cmat g *ᵥ v = v → g = 1) (r : cx W) (hr : IsRefl r) : mat r *ᵥ v ≠ v := by
  obtain ⟨w, rfl⟩ := e_surj r
  intro h
  have h1 : w = 1 := Subtype.ext (hv w.1 w.2 h)
  unfold ComplexParking.IsRefl at hr
  rw [h1, mat_e, NCL.cmat_one, sub_self, Matrix.rank_zero] at hr
  exact zero_ne_one hr

theorem order_pos (hW : IsFinIrrRefl W) (c : W) : 0 < orderOf c := by
  have := hW.fin
  exact orderOf_pos c

theorem dual {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) : ComplexParking.IsDuality (cx W) (orderOf c) := by
  have hG := crg hW hc
  have hh := order_pos hW c
  obtain ⟨p, d, hp⟩ := NCL.chevalleyThm n W hW
  obtain ⟨⟨last, l1, l2⟩, -, v, v1, v2, -⟩ := NCL.coxeterThm n W c p d hW hc hp
  obtain ⟨-, ds, hds⟩ := ComplexParking.exists_degrees hG
  obtain ⟨α, s, hs, hcs⟩ := NCL.cox_sys hc
  refine (ComplexParking.duality_iff_lists hG (deg_of hp) hds).mpr
    ((ComplexParking.reflection_A hG hh (Complex.isPrimitiveRoot_exp _ hh.ne') (deg_of hp) hds).mpr ⟨e W c, ?_⟩)
  refine { prim := Complex.isPrimitiveRoot_exp _ hh.ne', deg := ⟨d, deg_of hp, fun i => ?_⟩, reg := ⟨v, not_fix v2, v1⟩, len := ⟨fun i => e W (s i), refl hs, ?_⟩ }
  · by_cases h : i = last
    · rw [h, l1]
    · exact (l2 i h).le
  · rw [hcs, map_list_prod, List.map_ofFn]; rfl

theorem regular {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) :
    ComplexParking.WellGen.IsRegEl (e W c) (Complex.exp (2 * Real.pi * Complex.I / orderOf c))⁻¹ := by
  obtain ⟨p, d, hp⟩ := NCL.chevalleyThm n W hW
  obtain ⟨-, -, v, v1, v2, -⟩ := NCL.coxeterThm n W c⁻¹ p d hW (C86.cox_inv hc) hp
  rw [orderOf_inv] at v1
  refine ⟨v, not_fix v2, ?_⟩
  have h1 : cmat (c * c⁻¹).1 *ᵥ v = v := by rw [mul_inv_cancel, NCL.cmat_one, one_mulVec]
  rw [NCL.cmat_mul, ← mulVec_mulVec, v1, mulVec_smul] at h1
  rw [mat_e, eq_inv_smul_iff₀ (Complex.exp_ne_zero _)]
  exact h1

theorem real : ComplexParking.Galois.IsRealGroup (cx W) := by
  refine ⟨1, fun w i j => ?_⟩
  obtain ⟨w, rfl⟩ := e_surj w
  rw [inv_one, Units.val_one, one_mul, mul_one, mat_e]
  exact Complex.ofReal_im _

theorem fix_iff (x t : W) : (∀ v : EV n, x.1 v = v → t.1 v = v) ↔ ∀ y : Fin n → ℂ, mat (e W x) *ᵥ y = y → mat (e W t) *ᵥ y = y := by
  have h0 : ∀ (g : W) (v : Fin n → ℝ), NCL.mat g.1 *ᵥ v = v ↔ g.1 (WithLp.toLp 2 v) = WithLp.toLp 2 v := fun g v => by
    rw [NCL.mat_mulVec]
    exact ⟨fun h => WithLp.ofLp_injective 2 h, fun h => congrArg WithLp.ofLp h⟩
  constructor
  · intro h y hy
    rw [mat_e, NCL.cmat_ri, h0, h0] at hy ⊢
    exact ⟨h _ hy.1, h _ hy.2⟩
  · intro h v hv
    have h1 := h (cr v.ofLp) (by rw [mat_e, NCL.cmat_real, hv])
    rw [mat_e, NCL.cmat_real] at h1
    exact WithLp.ofLp_injective 2 (funext fun i => Complex.ofReal_injective (congrFun h1 i))

/-- A pair for `W` as a pair for the complex group. -/
noncomputable def Ps {k : ℕ} (a : Set W × (Fin k → W)) : Set (cx W) × (Fin k → cx W) := (e W '' a.1, fun i => e W (a.2 i))

theorem Ps_inj {k : ℕ} : Function.Injective (Ps (W := W) (k := k)) := fun a b h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (e_inj.image_injective h1) (funext fun i => e_inj (congrFun h2 i))

theorem Ps_surj {k : ℕ} : Function.Surjective (Ps (W := W) (k := k)) := fun b => by
  obtain ⟨S, hS⟩ := (e_surj (W := W)).image_surjective b.1
  choose f hf using fun i => e_surj (W := W) (b.2 i)
  exact ⟨(S, f), Prod.ext hS (funext hf)⟩

theorem image_coset (u x : W) : e W '' coset W u x = cosetFix (e W u) (e W x) := by
  ext g
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨e W t, (fix_iff x t).mp ht, map_mul _ _ _⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨t, rfl⟩ := e_surj t
    exact ⟨u * t, ⟨t, (fix_iff x t).mpr ht, rfl⟩, map_mul _ _ _⟩

theorem len_eq {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (g : W) : refLen W g = (1 - mat (e W g)).rank := by
  classical
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨D, -, hρ⟩ := NCL.exists_dat NCL.chevalleyThm NCL.coxeterThm W c (fun y g hg h => NCL.steinbergW hW hc y g hg h) hW hc
  rw [NCL.refLen_cod D hρ]
  have h1 := LinearMap.finrank_range_add_finrank_ker (1 - mat (e W g)).mulVecLin
  have h2 : LinearMap.ker (1 - mat (e W g)).mulVecLin = D.fixS g := by
    ext x
    rw [D.mem_fixS, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero, NCL.Dat.act_apply, NCL.Dat.R, hρ]
    exact eq_comm
  rw [h2, finrank_fintype_fun_eq_card] at h1
  rw [Matrix.rank, NCL.Dat.cod]
  omega

theorem mem_park {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (k : ℕ) (a : Set W × (Fin (k + 1) → W)) :
    Ps a ∈ LPark (e W c) k ↔ a ∈ C86.RPark W c k := by
  rw [ComplexParking.LPark_eq (crg hW hc).toIsFinIrr (dual hW hc) ((ComplexParking.WellGen.regFor (crg hW hc) _ _).mpr (regular hW hc)) k]
  have hn : refLen W c = n := (C86.exists_points hW hc 0).1
  have h1 : (∃ u, e W '' a.1 = cosetFix u (e W (a.2 0))) ↔ ∃ u, a.1 = coset W u (a.2 0) := by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨u, rfl⟩ := e_surj u
      rw [← image_coset] at hu
      exact ⟨u, e_inj.image_injective hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨e W u, by rw [hu, image_coset]⟩
  have h2 : (List.ofFn fun i => e W (a.2 i)).prod = e W c ↔ (List.ofFn a.2).prod = c := by
    rw [show (List.ofFn fun i => e W (a.2 i)) = (List.ofFn a.2).map (e W) by rw [List.map_ofFn]; rfl, ← map_list_prod]
    exact e_inj.eq_iff
  have h3 : ∑ i, (1 - mat (e W (a.2 i))).rank = n ↔ ∑ i, refLen W (a.2 i) = refLen W c := by
    simp only [len_eq hW hc] at hn ⊢
    rw [hn]
  exact and_congr h1 (and_congr h2 h3)

theorem Ps_act (w : W) {k : ℕ} (a : Set W × (Fin k → W)) : Ps (C86.Ract W w a) = ComplexParking.Ract (e W w) (Ps a) := by
  refine Prod.ext (Set.ext fun g => ?_) rfl
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨e W t, ⟨t, ht, rfl⟩, map_mul _ _ _⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨w * t, ⟨t, ht, rfl⟩, map_mul _ _ _⟩

theorem Ps_gen (c : W) {m : ℕ} (a : Set W × (Fin (m + 2) → W)) : Ps (C86.Rgen W c a) = ComplexParking.Rgen (e W c) (Ps a) := by
  have h1 : e W ((List.ofFn (Fin.init a.2)).prod * c⁻¹) = (List.ofFn (Fin.init (Ps a).2)).prod * (e W c)⁻¹ := by
    rw [map_mul, map_inv, map_list_prod, List.map_ofFn]; rfl
  refine Prod.ext (Set.ext fun g => ?_) (funext fun i => ?_)
  · constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨e W t, ⟨t, ht, rfl⟩, by rw [map_mul, h1]⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨t, ht, rfl⟩, by rw [map_mul, h1]⟩
  · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · change e W (c * a.2 (Fin.last _) * c⁻¹ * a.2 0 * (c * a.2 (Fin.last _) * c⁻¹)⁻¹) = _
      simp only [map_mul, map_inv]; rfl
    · change e W (c * a.2 (Fin.last _) * c⁻¹) = _
      simp only [map_mul, map_inv]; rfl
    · rfl

theorem conj_ze {h : ℕ} (u : ℤ) : (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I / h) ^ u) = (Complex.exp (2 * Real.pi * Complex.I / h) ^ u)⁻¹ := by
  rw [map_zpow₀, ← Complex.exp_conj, ← _root_.inv_zpow, ← Complex.exp_neg]
  congr 2
  rw [map_div₀, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat, mul_neg, neg_div]

end HXP6R95Aux
