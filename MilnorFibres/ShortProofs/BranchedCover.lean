/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.HomologyOfCovers

/-!
# The first homology of the affine curve `y^d = ∏ (x - a)`

HAND PROOF. Let `A` be a finite set of complex numbers with different real parts, and for an open interval `J` of the real line let `Y_J` be the part of the curve `y^d = ∏ (x - a)`, `a` in `A`, over the strip of the `x` with real part in `J`. The map `T(x, y) = (x, ζ y)`, with `ζ = exp(2πi/d)`, acts on it.
1. On a strip without roots each factor `x - a` has a continuous `d`-th root, because the strip is on one side of `a`. So there is a continuous `g` with `g(x)^d = ∏ (x - a)`.
2. (`base`) If the strip has exactly one root `a_0`, then `y^d = (x - a_0) g(x)^d`, and `w = y/g(x)` is a coordinate of `Y_J` with `w^d = x - a_0`. The maps `w ↦ t w` contract `Y_J` to a point.
3. (`sheets`) If the strip has no root, then `y/g(x)` is a `d`-th root of 1, and `Y_J` is homotopy equivalent to the set of the `d` roots of 1, which `T` permutes transitively.
4. (`strip`) If the strip has `k + 1` roots, `H_1(Y_J)` is free of the rank `k (d - 1)`, `Y_J` is path connected, and `1 + T_* + ... + T_*^(d-1) = 0` on `H_1(Y_J)`: use induction on `k`, cut the strip between the two roots with the largest real parts, and use `HomologyOfCovers.glue`.

FIDELITY STATEMENT. These are lemmas for the genus of a plane curve (`PlaneCurveHomology`). They are not in the paper. No cited theorem.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.BranchedCover
open MilnorFibres.HomologyOfCovers Set Topology
variable {k : Type} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k] [CharZero k]

/-- the curve `y^d = p(x)` over the set `S` -/
def Cu (d : ℕ) (p : ℂ → ℂ) (S : Set ℂ) : Type := {q : ℂ × ℂ // q.1 ∈ S ∧ q.2 ^ d = p q.1}
instance topCu (d : ℕ) (p : ℂ → ℂ) (S : Set ℂ) : TopologicalSpace (Cu d p S) := instTopologicalSpaceSubtype
/-- the root of unity -/
def ze (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
theorem ze_prim {d : ℕ} (hd : 1 ≤ d) : IsPrimitiveRoot (ze d) d := Complex.isPrimitiveRoot_exp d (by omega)
theorem ze_pow {d : ℕ} (hd : 1 ≤ d) : ze d ^ d = 1 := (ze_prim hd).pow_eq_one

variable {d : ℕ} (hd : 1 ≤ d) {p : ℂ → ℂ} {S : Set ℂ}
/-- the map `T(x, y) = (x, ζ y)` -/
def Tu (hd : 1 ≤ d) (p : ℂ → ℂ) (S : Set ℂ) : C(Cu d p S, Cu d p S) where
  toFun q := ⟨(q.1.1, ze d * q.1.2), q.2.1, by rw [mul_pow, ze_pow hd, one_mul]; exact q.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp continuous_subtype_val).prodMk (continuous_const.mul (continuous_snd.comp continuous_subtype_val))

theorem Tu_it (j : ℕ) (q : Cu d p S) : ((Tu hd p S)^[j] q).1 = (q.1.1, ze d ^ j * q.1.2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    show (((Tu hd p S)^[j] q).1.1, ze d * ((Tu hd p S)^[j] q).1.2) = _
    rw [ih, pow_succ', mul_assoc]
theorem Tu_ord (q : Cu d p S) : (Tu hd p S)^[d] q = q := Subtype.ext (by rw [Tu_it, ze_pow hd, one_mul])

theorem cx {S : Set ℂ} (hS : Convex ℝ S) {a x : ℂ} (ha : a ∈ S) (hx : x ∈ S) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : a + (t : ℂ) * (x - a) ∈ S := by
  have := hS ha hx (sub_nonneg.2 h1) h0 (by ring)
  convert this using 1
  simp only [Complex.real_smul]; push_cast; ring

/-- the part over a convex set with exactly one branch point is contractible -/
theorem base (hd : 1 ≤ d) (hS : Convex ℝ S) {a : ℂ} (ha : a ∈ S) {g : ℂ → ℂ} (hg : ContinuousOn g S) (h0 : ∀ x ∈ S, g x ≠ 0) (hp : ∀ x ∈ S, p x = (x - a) * g x ^ d) : ContractibleSpace (Cu d p S) := by
  have mS : ∀ (t : unitInterval) (q : Cu d p S), a + ((t.1 ^ d : ℝ) : ℂ) * (q.1.1 - a) ∈ S := fun t q => cx hS ha q.2.1 (pow_nonneg t.2.1 d) (pow_le_one₀ t.2.1 t.2.2)
  have c1 : Continuous fun z : unitInterval × Cu d p S => a + ((z.1.1 ^ d : ℝ) : ℂ) * (z.2.1.1 - a) := by
    have := continuous_subtype_val.comp (continuous_snd (X := unitInterval) (Y := Cu d p S))
    have h2 : Continuous fun z : unitInterval × Cu d p S => (z.1.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have h3 : Continuous fun z : unitInterval × Cu d p S => z.2.1.1 := continuous_fst.comp this
    exact continuous_const.add ((Complex.continuous_ofReal.comp (h2.pow d)).mul (h3.sub continuous_const))
  let H : ContinuousMap.Homotopy (ContinuousMap.const (Cu d p S) (⟨(a, 0), ha, by rw [zero_pow (by omega), hp a ha, sub_self, zero_mul]⟩ : Cu d p S)) (ContinuousMap.id (Cu d p S)) :=
    { toFun := fun z => ⟨(a + ((z.1.1 ^ d : ℝ) : ℂ) * (z.2.1.1 - a), (z.1.1 : ℂ) * (z.2.1.2 / g z.2.1.1) * g (a + ((z.1.1 ^ d : ℝ) : ℂ) * (z.2.1.1 - a))), mS _ _, by
        have e := z.2.2.2
        rw [hp _ z.2.2.1] at e
        show ((z.1.1 : ℂ) * (z.2.1.2 / g z.2.1.1) * _) ^ d = p _
        rw [hp _ (mS _ _), mul_pow, mul_pow, div_pow, e, mul_div_assoc, div_self (pow_ne_zero _ (h0 _ z.2.2.1))]
        push_cast; ring⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (c1.prodMk ?_) _
        have h1 := continuous_subtype_val.comp (continuous_snd (X := unitInterval) (Y := Cu d p S))
        have h2 : Continuous fun z : unitInterval × Cu d p S => ((z.1.1 : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
        have h3 : Continuous fun z : unitInterval × Cu d p S => z.2.1.1 := continuous_fst.comp h1
        have h4 : Continuous fun z : unitInterval × Cu d p S => z.2.1.2 := continuous_snd.comp h1
        exact (h2.mul (h4.div (hg.comp_continuous h3 fun z => z.2.2.1) fun z => h0 _ z.2.2.1)).mul (hg.comp_continuous c1 fun z => mS _ _)
      map_zero_left := fun q => Subtype.ext (by
        show (a + (((0 : ℝ) ^ d : ℝ) : ℂ) * (q.1.1 - a), ((0 : ℝ) : ℂ) * _ * _) = (a, (0 : ℂ))
        rw [zero_pow (by omega)]; simp)
      map_one_left := fun q => Subtype.ext (by
        show (a + (((1 : ℝ) ^ d : ℝ) : ℂ) * (q.1.1 - a), ((1 : ℝ) : ℂ) * (q.1.2 / g q.1.1) * g (a + (((1 : ℝ) ^ d : ℝ) : ℂ) * (q.1.1 - a))) = q.1
        have e : a + (((1 : ℝ) ^ d : ℝ) : ℂ) * (q.1.1 - a) = q.1.1 := by rw [one_pow]; push_cast; ring
        rw [e]; push_cast
        rw [one_mul, div_mul_cancel₀ _ (h0 _ q.2.1)]) }
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨H.symm⟩⟩

/-- the roots of 1 -/
abbrev Mu (d : ℕ) : Type := {z : ℂ // z ^ d = 1}
theorem mu_fin (hd : 1 ≤ d) : Finite (Mu d) ∧ Nat.card (Mu d) = d := by
  have h : ∀ z : ℂ, z ∈ Polynomial.nthRootsFinset d (1 : ℂ) ↔ z ^ d = 1 := fun z => Polynomial.mem_nthRootsFinset (by omega) 1
  let e : Mu d ≃ {z // z ∈ Polynomial.nthRootsFinset d (1 : ℂ)} := Equiv.subtypeEquivRight fun z => (h z).symm
  exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, (ze_prim hd).card_nthRootsFinset]⟩

/-- the part over a convex set without branch points: `d` contractible sheets that `T` permutes transitively -/
theorem sheets (hd : 1 ≤ d) (hS : Convex ℝ S) {a : ℂ} (ha : a ∈ S) {g : ℂ → ℂ} (hg : ContinuousOn g S) (h0 : ∀ x ∈ S, g x ≠ 0) (hp : ∀ x ∈ S, p x = g x ^ d) :
    Nonempty (ContinuousMap.HomotopyEquiv (Cu d p S) (Mu d)) ∧ ∀ q q' : Cu d p S, ∃ j, Joined q' ((Tu hd p S)^[j] q) := by
  haveI := (mu_fin hd).1
  haveI : NeZero d := ⟨by omega⟩
  have m1 : ∀ q : Cu d p S, (q.1.2 / g q.1.1) ^ d = 1 := fun q => by
    rw [div_pow, q.2.2, hp _ q.2.1, div_self (pow_ne_zero _ (h0 _ q.2.1))]
  have cg : Continuous fun q : Cu d p S => q.1.2 / g q.1.1 := (continuous_snd.comp continuous_subtype_val).div (hg.comp_continuous (continuous_fst.comp continuous_subtype_val) fun q => q.2.1) fun q => h0 _ q.2.1
  let c : C(Cu d p S, Mu d) := ⟨fun q => ⟨q.1.2 / g q.1.1, m1 q⟩, cg.subtype_mk _⟩
  let s : C(Mu d, Cu d p S) := ⟨fun m => ⟨(a, m.1 * g a), ha, by rw [mul_pow, m.2, one_mul, hp a ha]⟩, continuous_of_discreteTopology⟩
  have mS : ∀ (t : unitInterval) (q : Cu d p S), a + (t.1 : ℂ) * (q.1.1 - a) ∈ S := fun t q => cx hS ha q.2.1 t.2.1 t.2.2
  have c1 : Continuous fun z : unitInterval × Cu d p S => a + (z.1.1 : ℂ) * (z.2.1.1 - a) := by
    have h1 := continuous_subtype_val.comp (continuous_snd (X := unitInterval) (Y := Cu d p S))
    have h2 : Continuous fun z : unitInterval × Cu d p S => (z.1.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have h3 : Continuous fun z : unitInterval × Cu d p S => z.2.1.1 := continuous_fst.comp h1
    exact continuous_const.add ((Complex.continuous_ofReal.comp h2).mul (h3.sub continuous_const))
  let H : ContinuousMap.Homotopy (s.comp c) (ContinuousMap.id (Cu d p S)) :=
    { toFun := fun z => ⟨(a + (z.1.1 : ℂ) * (z.2.1.1 - a), (z.2.1.2 / g z.2.1.1) * g (a + (z.1.1 : ℂ) * (z.2.1.1 - a))), mS _ _, by
        show ((z.2.1.2 / g z.2.1.1) * _) ^ d = p _
        rw [mul_pow, m1, one_mul, hp _ (mS _ _)]⟩
      continuous_toFun := Continuous.subtype_mk (c1.prodMk ((cg.comp continuous_snd).mul (hg.comp_continuous c1 fun z => mS _ _))) _
      map_zero_left := fun q => Subtype.ext (by
        show (a + ((0 : ℝ) : ℂ) * (q.1.1 - a), (q.1.2 / g q.1.1) * g (a + ((0 : ℝ) : ℂ) * (q.1.1 - a))) = (a, (q.1.2 / g q.1.1) * g a)
        rw [Complex.ofReal_zero, zero_mul, add_zero])
      map_one_left := fun q => Subtype.ext (by
        show (a + ((1 : ℝ) : ℂ) * (q.1.1 - a), (q.1.2 / g q.1.1) * g (a + ((1 : ℝ) : ℂ) * (q.1.1 - a))) = q.1
        rw [Complex.ofReal_one, one_mul, add_sub_cancel, div_mul_cancel₀ _ (h0 _ q.2.1)]) }
  have cs : ∀ m, c (s m) = m := fun m => Subtype.ext (by show m.1 * g a / g a = m.1; rw [mul_div_assoc, div_self (h0 a ha), mul_one])
  refine ⟨⟨⟨c, s, ⟨H⟩, by rw [show c.comp s = ContinuousMap.id _ from ContinuousMap.ext cs]⟩⟩, fun q q' => ?_⟩
  have J : ∀ q, Joined (s (c q)) q := fun q => ⟨⟨⟨fun t => H (t, q), H.continuous.comp (Continuous.prodMk continuous_id continuous_const)⟩, H.apply_zero q, H.apply_one q⟩⟩
  obtain ⟨j, -, hj⟩ := (ze_prim hd).eq_pow_of_pow_eq_one (ξ := (c q').1 / (c q).1) (by rw [div_pow, (c q').2, (c q).2, div_one])
  refine ⟨j, (J q').symm.trans ?_⟩
  have e : c q' = c ((Tu hd p S)^[j] q) := Subtype.ext (by
    show (c q').1 = ((Tu hd p S)^[j] q).1.2 / g ((Tu hd p S)^[j] q).1.1
    have hq : (c q).1 ≠ 0 := fun h => by have := (c q).2; rw [h, zero_pow (by omega)] at this; exact zero_ne_one this
    rw [Tu_it hd, hj]
    show _ = _ / (c q).1 * q.1.2 / g q.1.1
    rw [mul_div_assoc, show q.1.2 / g q.1.1 = (c q).1 from rfl, div_mul_cancel₀ _ hq])
  rw [e]; exact J _

/-- a continuous root of a product over a strip that contains no zero of it -/
theorem root (hd : 1 ≤ d) {J : Set ℝ} (hJ : J.OrdConnected) (A : Finset ℂ) (h : ∀ a ∈ A, a.re ∉ J) :
    ∃ g : ℂ → ℂ, ContinuousOn g {x | x.re ∈ J} ∧ (∀ x, x.re ∈ J → g x ≠ 0) ∧ ∀ x, x.re ∈ J → ∏ a ∈ A, (x - a) = g x ^ d := by
  classical
  have key : ∃ g : ℂ → ℂ, ContinuousOn g {x | x.re ∈ J} ∧ ∀ x, x.re ∈ J → ∏ a ∈ A, (x - a) = g x ^ d := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, continuousOn_const, fun x _ => by simp⟩
    | insert a A ha ih =>
      obtain ⟨g, g1, g2⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
      have hJa := h a (Finset.mem_insert_self _ _)
      have one : ∃ f : ℂ → ℂ, ContinuousOn f {x | x.re ∈ J} ∧ ∀ x, x.re ∈ J → x - a = f x ^ d := by
        by_cases hc : ∃ b ∈ J, b < a.re
        · obtain ⟨b, hb, hba⟩ := hc
          have h1 : ∀ x ∈ J, x < a.re := fun x hx => by
            by_contra h2
            exact hJa (hJ.out hb hx ⟨hba.le, not_lt.1 h2⟩)
          refine ⟨fun x => (-1 : ℂ) ^ ((d : ℂ)⁻¹) * (a - x) ^ ((d : ℂ)⁻¹), ?_, fun x hx => ?_⟩
          · refine continuousOn_const.mul (ContinuousOn.cpow_const (continuousOn_const.sub continuousOn_id) fun x hx => ?_)
            exact Or.inl (by show 0 < (a - x).re; rw [Complex.sub_re]; exact sub_pos.2 (h1 _ hx))
          · rw [mul_pow, Complex.cpow_nat_inv_pow _ (by omega), Complex.cpow_nat_inv_pow _ (by omega)]; ring
        · refine ⟨fun x => (x - a) ^ ((d : ℂ)⁻¹), ?_, fun x hx => (Complex.cpow_nat_inv_pow _ (by omega)).symm⟩
          refine ContinuousOn.cpow_const (continuousOn_id.sub continuousOn_const) fun x hx => ?_
          refine Or.inl ?_
          show 0 < (x - a).re
          rw [Complex.sub_re]
          refine sub_pos.2 (lt_of_le_of_ne (not_lt.1 fun h2 => hc ⟨_, hx, h2⟩) fun h2 => hJa (by rw [h2]; exact hx))
      obtain ⟨f, f1, f2⟩ := one
      exact ⟨fun x => f x * g x, f1.mul g1, fun x hx => by rw [Finset.prod_insert ha, f2 x hx, g2 x hx, mul_pow]⟩
  obtain ⟨g, g1, g2⟩ := key
  refine ⟨g, g1, fun x hx h0 => ?_, g2⟩
  have := g2 x hx
  rw [h0, zero_pow (by omega), Finset.prod_eq_zero_iff] at this
  obtain ⟨a, ha, h1⟩ := this
  exact h a ha (by rw [← sub_eq_zero.1 h1]; exact hx)

theorem strip_convex {J : Set ℝ} (hJ : J.OrdConnected) : Convex ℝ {x : ℂ | x.re ∈ J} := hJ.convex.is_linear_preimage Complex.reLm.isLinear

/-- the part over a smaller set as a subset -/
def sub (d : ℕ) (p : ℂ → ℂ) {S S' : Set ℂ} (U : Set (Cu d p S)) (h : ∀ q : Cu d p S, q ∈ U ↔ q.1.1 ∈ S') (h' : S' ⊆ S) : U ≃ₜ Cu d p S' where
  toFun q := ⟨q.1.1, (h q.1).1 q.2, q.1.2.2⟩
  invFun q := ⟨⟨q.1, h' q.2.1, q.2.2⟩, (h _).2 q.2.1⟩
  left_inv q := rfl
  right_inv q := rfl
  continuous_toFun := Continuous.subtype_mk (show Continuous fun q : U => (q.1.1 : ℂ × ℂ) from continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (show Continuous fun q : Cu d p S' => (⟨q.1, h' q.2.1, q.2.2⟩ : Cu d p S) from continuous_subtype_val.subtype_mk _) _

/-- **the curve over a strip with `n + 1` branch points** -/
theorem strip (hd : 1 ≤ d) (A : Finset ℂ) (hA : ∀ a ∈ A, ∀ b ∈ A, a.re = b.re → a = b) (n : ℕ) : ∀ (J : Set ℝ), IsOpen J → J.OrdConnected → {a : ℂ | a ∈ A ∧ a.re ∈ J}.ncard = n + 1 →
    Cov k (Tu hd (fun x => ∏ a ∈ A, (x - a)) {x | x.re ∈ J}) d (n * (d - 1)) := by
  classical
  -- one branch point
  have one : ∀ (J : Set ℝ), J.OrdConnected → ∀ r ∈ A, r.re ∈ J → (∀ a ∈ A, a.re ∈ J → a = r) → ContractibleSpace (Cu d (fun x => ∏ a ∈ A, (x - a)) {x | x.re ∈ J}) := fun J hJ r hr hrJ h1 => by
    obtain ⟨g, g1, g2, g3⟩ := root hd hJ (A.erase r) fun a ha h => (Finset.mem_erase.1 ha).1 (h1 a (Finset.mem_erase.1 ha).2 h)
    refine base hd (strip_convex hJ) (a := r) hrJ g1 g2 fun x hx => ?_
    show ∏ a ∈ A, (x - a) = _
    rw [← g3 x hx, Finset.mul_prod_erase A (fun a => x - a) hr]
  induction n with
  | zero =>
    intro J oJ hJ hn
    obtain ⟨r, hr⟩ := Set.ncard_eq_one.1 hn
    have m := hr.symm ▸ Set.mem_singleton r
    haveI := one J hJ r m.1 m.2 fun a ha h => by have : a ∈ ({r} : Set ℂ) := hr ▸ ⟨ha, h⟩; exact this
    rw [zero_mul]
    exact Cov.zero _ d
  | succ n ih =>
    intro J oJ hJ hn
    let F := A.filter fun a => a.re ∈ J
    have hF : {a : ℂ | a ∈ A ∧ a.re ∈ J} = (F : Set ℂ) := by ext a; simp [F]
    rw [hF, Set.ncard_coe_finset] at hn
    obtain ⟨r, hr, hr1⟩ := F.exists_max_image (fun a => a.re) (Finset.card_pos.1 (by omega))
    have hn1 : (F.erase r).card = n + 1 := by rw [Finset.card_erase_of_mem hr, hn]; rfl
    obtain ⟨s, hs, hs1⟩ := (F.erase r).exists_max_image (fun a => a.re) (Finset.card_pos.1 (by omega))
    obtain ⟨hsr, hsF⟩ := Finset.mem_erase.1 hs
    obtain ⟨hrA, hrJ⟩ := Finset.mem_filter.1 hr
    obtain ⟨hsA, hsJ⟩ := Finset.mem_filter.1 hsF
    have hlt : s.re < r.re := lt_of_le_of_ne (hr1 s hsF) fun h => hsr (hA s hsA r hrA h)
    let b0 := (2 * s.re + r.re) / 3
    let b1 := (s.re + 2 * r.re) / 3
    have l0 : s.re < b0 := by show _ < (2 * s.re + r.re) / 3; linarith
    have l1 : b0 < b1 := by show (2 * s.re + r.re) / 3 < (s.re + 2 * r.re) / 3; linarith
    have l2 : b1 < r.re := by show (s.re + 2 * r.re) / 3 < _; linarith
    have mid : ∀ a ∈ A, a.re ∈ J → a = r ∨ a.re ≤ s.re := fun a ha h => by
      by_cases e : a = r
      · exact Or.inl e
      · exact Or.inr (hs1 a (Finset.mem_erase.2 ⟨e, Finset.mem_filter.2 ⟨ha, h⟩⟩))
    set p : ℂ → ℂ := fun x => ∏ a ∈ A, (x - a) with hp
    let J1 := J ∩ Iio b1
    let J2 := J ∩ Ioi b0
    let J3 := J ∩ Ioo b0 b1
    have o1 : J1.OrdConnected := hJ.inter ordConnected_Iio
    have o2 : J2.OrdConnected := hJ.inter ordConnected_Ioi
    have o3 : J3.OrdConnected := hJ.inter ordConnected_Ioo
    have cre : Continuous fun q : Cu d p {x | x.re ∈ J} => q.1.1.re := Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)
    let U : Set (Cu d p {x | x.re ∈ J}) := {q | q.1.1.re < b1}
    let V : Set (Cu d p {x | x.re ∈ J}) := {q | b0 < q.1.1.re}
    let eU := sub d p U (S' := {x | x.re ∈ J1}) (fun q => ⟨fun h => ⟨q.2.1, h⟩, fun h => h.2⟩) fun x hx => hx.1
    let eV := sub d p V (S' := {x | x.re ∈ J2}) (fun q => ⟨fun h => ⟨q.2.1, h⟩, fun h => h.2⟩) fun x hx => hx.1
    let eI := sub d p (U ∩ V) (S' := {x | x.re ∈ J3}) (fun q => ⟨fun h => ⟨q.2.1, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩) fun x hx => hx.1
    have C1 := ih J1 (oJ.inter isOpen_Iio) o1 (by
      have : {a : ℂ | a ∈ A ∧ a.re ∈ J1} = ((F.erase r : Finset ℂ) : Set ℂ) := by
        ext a
        simp only [Set.mem_setOf_eq, Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨Finset.mem_filter.2 ⟨h1, h2⟩, fun e => by rw [e] at h3; exact absurd h3 (not_lt.2 l2.le)⟩
        · rintro ⟨h1, h2⟩
          obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
          exact ⟨h3, h4, lt_of_le_of_lt ((mid a h3 h4).resolve_left h2) (l0.trans l1)⟩
      rw [this, Set.ncard_coe_finset, hn1])
    haveI K2 : ContractibleSpace (Cu d p {x | x.re ∈ J2}) := one J2 o2 r hrA ⟨hrJ, l1.trans l2⟩ fun a ha h => (mid a ha h.1).resolve_right fun h1 => absurd h.2 (not_lt.2 (h1.trans l0.le))
    haveI KV : ContractibleSpace V := eV.contractibleSpace
    obtain ⟨g, g1, g2, g3⟩ := root hd o3 A fun a ha h => by
      rcases mid a ha h.1 with h1 | h1
      · rw [h1] at h; exact absurd h.2.2 (not_lt.2 l2.le)
      · exact absurd h.2.1 (not_lt.2 (h1.trans l0.le))
    have bm : (((b0 + b1) / 2 : ℝ) : ℂ) ∈ {x : ℂ | x.re ∈ J3} := by
      show (((b0 + b1) / 2 : ℝ) : ℂ).re ∈ J3
      rw [Complex.ofReal_re]
      exact ⟨hJ.out hsJ hrJ ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    obtain ⟨⟨E⟩, hj⟩ := sheets hd (strip_convex o3) bm g1 g2 g3
    haveI := (mu_fin hd).1
    have tU : MapsTo (Tu hd p {x | x.re ∈ J}) U U := fun q h => h
    have tV : MapsTo (Tu hd p {x | x.re ∈ J}) V V := fun q h => h
    have key := glue (k := k) (U := U) (V := V) (isOpen_lt cre continuous_const) (isOpen_lt continuous_const cre)
      (Set.eq_univ_of_forall fun q => (lt_or_ge q.1.1.re b1).imp id fun h => l1.trans_le h) (Tu hd p {x | x.re ∈ J}) tU tV hd (Tu_ord hd)
      (C1.homeo eU.symm fun q => rfl) inferInstance (h1_contr k V) (mu_fin hd).2 (eI.toHomotopyEquiv.trans E) (fun q q' => by
        obtain ⟨j, hj⟩ := hj (eI q) (eI q')
        refine ⟨j, ?_⟩
        have e : ∀ i, eI.symm ((Tu hd p {x | x.re ∈ J3})^[i] (eI q)) = (rs (Tu hd p {x | x.re ∈ J}) (tU.inter_inter tV))^[i] q := fun i => by
          induction i with
          | zero => exact eI.symm_apply_apply q
          | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
        have := hj.map eI.symm.continuous
        rw [e, eI.symm_apply_apply] at this
        exact this)
    rw [Nat.succ_mul]; exact key
end MilnorFibres.BranchedCover
end
#print axioms MilnorFibres.BranchedCover.strip
