/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.StokTransfer

/-!
# Twists of the special lines on a fixed plane, and one stage of an equivariant map

HAND PROOF. A special line of a fixed plane is a line that an element of `N = N(H)/H` other than 1 fixes. `f` is an invariant form of degree `D = t + 2` with a critical point only at `0`.
(1) `stage_sp`, `fin_sp`: a homotopy equivalence of the parts with larger stabilizers extends to the fixed set of `H`, if it can be corrected on the free orbits. `special_pt`: a point of the level with a stabilizer in `N` lies on a special line.
(2) `plane_st`: let the fixed complex and the plane part of the level be `N`-homotopy equivalent. The equivalence can differ from the given map on the special lines only by powers of the rotation `ζ`. If all special lines are in one orbit, one power of the central rotation corrects it. If each special line has a twist, a composite of twists corrects it.
(3) `move_zeros`: let `h` have a zero `p₀` whose line has only scalars as stabilizer. In coordinates `h` is divisible by the product of the area forms with the translates of `p₀` (`div_all`). Replace `p₀` by a vector `s` in this product. The two products change under `N` by the same factor, so the new form `k` is invariant. It is 0 on the orbit of the line of `s`, and it is not 0 at the other vectors at which `h` is not 0.
(4) `twistV`: take the pencil `h + z (k - h)`. Only finitely many members have a critical point outside 0 (`bad_set`). Let `z` go once around 1 on a small circle. The levels along the path are equivariantly homotopy equivalent, and on each special line the equivalence is the scalar that keeps the value 1 (`pencilF`, `track`). On the orbit of the line of `s` the value is `(1 - z) h`, so the loop gives the rotation by `2π/D`. On the other special lines the value stays near `k`, so the loop gives the identity. An equivariant homotopy cannot move the finitely many points with a stabilizer (`still`).
(5) `twist_plane` moves this to a fixed plane of a group, and `oddplanes_of_milrot` puts (2) and (5) together for the complex of a Coxeter group.

FIDELITY. This is a support file. It states no printed result of the paper. `MILROTPLANE` (the homotopy equivalence at a fixed plane) is a statement that is not proved in this file; `oddplanes_of_milrot` has it as a hypothesis.
-/

set_option autoImplicit false

set_option linter.all false

noncomputable section

namespace Fr1Q

open N3CANC N3LAT N3RATL N3REC Topology Set Topology.RelCWComplex ContinuousMap Fr1G3

open scoped unitInterval ContinuousMap

section tools

variable {G : Type} [Group G] [Finite G] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] {c : NCW G X} {δ : Subgroup G → ℕ} {b : ℕ → ℕ} (H : Subgroup G)

/-- the stage in the terms of `X^H` (library `stage_of2`, here for a target that is only a space with action) -/
theorem stage_sp
    (h : ∀ g : C((Subtype.val ⁻¹' Sg H X : Set (Fx H X)), (Subtype.val ⁻¹' Sg H Y : Set (Fx H Y))),
      (∀ (n : Nq H) (x : Fx H X) (hx : x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))) (hx' : n • x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))), (g ⟨n • x, hx'⟩ : Fx H Y) = n • (g ⟨x, hx⟩ : Fx H Y)) →
      (∀ (J : Subgroup G) (hJ : H < J), ∃ e : Fx J X ≃ₕ Fx J Y, ∀ x : Fx J X, (e x : Y) = (g ⟨⟨x.1, Fx_anti hJ.le x.2⟩, Fx_sub_Sg hJ x.2⟩ : Fx H Y).1) →
      ∃ f : C(Fx H X, Fx H Y), (∀ (n : Nq H) (x : Fx H X), f (n • x) = n • f x) ∧ (∀ x : (Subtype.val ⁻¹' Sg H X : Set (Fx H X)), f x = g x) ∧ ∃ e : Fx H X ≃ₕ Fx H Y, e.toFun = f) :
    StOK X Y H := by
  classical
  intro f hc he hJ
  have hm1 : MapsTo f (Sg H X) (Sg H Y) := fun x hx => lt_of_lt_of_le hx (mem_Fx.1 ((hJ _ hx).maps (mem_Fx.2 le_rfl)))
  let g : C((Subtype.val ⁻¹' Sg H X : Set (Fx H X)), (Subtype.val ⁻¹' Sg H Y : Set (Fx H Y))) :=
    ⟨fun x => ⟨⟨f x.1.1, Sg_sub (hm1 x.2)⟩, hm1 x.2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact hc.comp_continuous (by fun_prop) fun x => x.2⟩
  obtain ⟨F, F1, F2, ⟨e, F3⟩⟩ := h g (by
    intro n x hx hx'
    induction n using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (he n.1 n.2 x.1 hx)) (fun J hJ' => (hJ J hJ').imp fun e he x => he x)
  let F' : X → Y := fun x => if h : x ∈ Fx H X then (F ⟨x, h⟩ : Y) else f x
  have hF' : ∀ x (h : x ∈ Fx H X), F' x = F ⟨x, h⟩ := fun x h => dite_eq_left h
  refine ⟨F', fun n hn x hx => ?_, fun x hx => ?_, e, fun x => ?_⟩
  · rw [hF' x hx, hF' _ (mk_norm H hn hx)]
    exact congrArg Subtype.val (F1 (QuotientGroup.mk ⟨n, hn⟩) ⟨x, hx⟩)
  · rw [hF' x (Sg_sub hx)]
    exact congrArg Subtype.val (F2 ⟨⟨x, Sg_sub hx⟩, hx⟩)
  · rw [hF' x x.2, ← F3]

/-- the correction on the free orbits (library `fin2`, here for a target that is only a space with action) -/
theorem fin_sp [RelCWComplex.Finite (univ : Set X)] (R : RecD c δ b) (hJ1 : ∀ J, H < J → δ J ≤ 1) (pB : PathConnectedSpace (Fx H Y)) (dX : ∀ n ≥ 2, IsEmpty (@cell (Fx H X) _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) n))
    (g : C((Subtype.val ⁻¹' Sg H X : Set (Fx H X)), (Subtype.val ⁻¹' Sg H Y : Set (Fx H Y))))
    (hg : ∀ (n : Nq H) (x : Fx H X) (hx : x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))) (hx' : n • x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))), (g ⟨n • x, hx'⟩ : Fx H Y) = n • (g ⟨x, hx⟩ : Fx H Y))
    (F1 : C(Fx H X, Fx H Y)) (hF1 : Eqv (Nq H) F1) (e1 : Fx H X ≃ₕ Fx H Y) (he1 : e1.toFun = F1)
    (hp : ∀ (x : Fx H X) (hx : x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X))), (∃ n : Nq H, n ≠ 1 ∧ n • x = x) → ∃ p : C(I, Fx H Y), p 0 = F1 x ∧ p 1 = g ⟨x, hx⟩ ∧ ∀ n : Nq H, n • x = x → n • p = p) :
    ∃ f : C(Fx H X, Fx H Y), (∀ (n : Nq H) (x : Fx H X), f (n • x) = n • f x) ∧ (∀ x : (Subtype.val ⁻¹' Sg H X : Set (Fx H X)), f x = g x) ∧ ∃ e : Fx H X ≃ₕ Fx H Y, e.toFun = f := by
  classical
  have fS := R.finS hJ1
  have inv : ∀ n : Nq H, ∀ a ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X)), n • a ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X)) := fun n a ha => @NCW.Sub.set_inv (Nq H) _ (Fx H X) _ _ _ _ (cwF c H) (ncwF c H) (sgS c H) n a ha
  let _ : CWComplex (univ : Set (Fx H X)) := cwF c H
  let cA : NCW (Nq H) (Fx H X) := ncwF c H
  have ne : Nonempty C(I, Fx H Y) := pB.nonempty.map fun y => ContinuousMap.const _ y
  obtain ⟨h, q1, q2⟩ := eqch (N := Nq H) (T := C(I, Fx H Y)) (Subtype.val ⁻¹' Sg H X : Set (Fx H X)) inv (fun x p => ∀ hx : x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X)), p 0 = F1 x ∧ p 1 = g ⟨x, hx⟩)
    (fun n x p hx hp hx' => ⟨by change n • p 0 = _; rw [(hp hx).1, hF1], by change n • p 1 = _; rw [(hp hx).2, hg n x hx hx']⟩) (fun x hx => by
      by_cases hn : ∃ n : Nq H, n ≠ 1 ∧ n • x = x
      · obtain ⟨p, p0, p1, p2⟩ := hp x hx hn
        exact ⟨p, fun _ => ⟨p0, p1⟩, p2⟩
      · push Not at hn
        obtain ⟨p⟩ := pB.joined (F1 x) (g ⟨x, hx⟩)
        refine ⟨p.toContinuousMap, fun _ => ⟨p.source, p.target⟩, fun n h => ?_⟩
        rw [show n = 1 from by by_contra h'; exact hn n h' h, one_smul])
  obtain ⟨F, r1, r2, r3⟩ := nhep cA (sgS c H) (sgS_free c H) 2 dX F1 hF1 ⟨fun x => h x.1, by exact continuous_of_discreteTopology (α := (Subtype.val ⁻¹' Sg H X : Set (Fx H X)))⟩ (fun n x hx hx' => q2 n x hx) (fun a => (q1 a.1 a.2 a.2).1)
  obtain ⟨e, he⟩ := he_congr e1 F (he1 ▸ r3.hom)
  exact ⟨F, r1, fun x => (r2 x).trans (q1 x.1 x.2 x.2).2, e, he⟩

/-- an equivariant homotopy from the identity moves no point of a finite fixed set -/
theorem still {N A : Type} [Group N] [TopologicalSpace A] [T2Space A] [MulAction N A] {u : C(A, A)} (h : GHo N u (ContinuousMap.id A)) (n : N) (hf : (Fx (Subgroup.zpowers n) A).Finite) (x : A) (hx : n • x = x) : u x = x := by
  obtain ⟨K, hK⟩ := h
  have hm : ∀ t : I, K (t, x) ∈ Fx (Subgroup.zpowers n) A := fun t => mem_Fx.2 ((Subgroup.zpowers_le).2 (show n • K (t, x) = K (t, x) by rw [← hK, hx]))
  have hF : _root_.Finite (Fx (Subgroup.zpowers n) A) := hf
  have h1 : Continuous fun t : I => (⟨K (t, x), hm t⟩ : Fx (Subgroup.zpowers n) A) := by fun_prop
  have h2 := PreconnectedSpace.constant (α := I) (Y := Fx (Subgroup.zpowers n) A) inferInstance h1 (x := 0) (y := 1)
  have h3 := congrArg Subtype.val h2
  change K (0, x) = K (1, x) at h3
  rw [K.apply_zero, K.apply_one] at h3
  exact h3

end tools

section plane

variable {G : Type} [Group G] [Finite G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E] [UA G E] {H : Subgroup G} {f : E → ℂ} [Iv G f]

/-- a fixed point of an element that is not 1 of `N(H)/H`, on a fixed plane of a closed `H`: its line is a special line, and the line is the fixed space of the subgroup over the element -/
theorem special_pt (hcl : Closed E H) (h2 : dm E H = 2) (n : Nq H) (hn : n ≠ 1) (y : Fx H (Lv f)) (hD : f 0 ≠ 1) (hy : n • y = y) :
    y.1.1 ≠ 0 ∧ dm E (ovr H (Subgroup.zpowers n)) = 1 ∧ EH E (ovr H (Subgroup.zpowers n)) = Submodule.span ℂ {y.1.1} ∧ Special H y.1.1 := by
  have y0 : y.1.1 ≠ 0 := fun h => hD (by rw [← h]; exact y.1.2)
  have hK : Subgroup.zpowers n ≠ ⊥ := fun h => hn (Subgroup.zpowers_eq_bot.1 h)
  have hyH : y.1.1 ∈ EH E H := fun g hg => congrArg Subtype.val (y.2 g hg)
  have hyJ : y.1.1 ∈ EH E (ovr H (Subgroup.zpowers n)) := by
    have h3 : y.1 ∈ Fx (ovr H (Subgroup.zpowers n)) (Lv f) := (mem_ovr H hK y.1).2 ⟨y.2, mem_Fx.2 ((Subgroup.zpowers_le).2 hy)⟩
    exact fun g hg => congrArg Subtype.val (h3 g hg)
  have hlt := hcl _ (ovr_lt H hK)
  have h1 : dm E (ovr H (Subgroup.zpowers n)) = 1 := by
    have : 0 < dm E (ovr H (Subgroup.zpowers n)) := Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, hyJ⟩, fun h => y0 (congrArg Subtype.val h)⟩
    omega
  have hs : EH E (ovr H (Subgroup.zpowers n)) = Submodule.span ℂ {y.1.1} := by
    symm
    refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hyJ) ?_
    rw [finrank_span_singleton y0]; exact h1.symm
  refine ⟨y0, h1, hs, hyH, y0, ⟨_, hs⟩, ?_⟩
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective n
  have hky : k.1 • y.1.1 = y.1.1 := congrArg (fun z : Fx H (Lv f) => z.1.1) hy
  refine ⟨k.1, k.2, ⟨1, by rw [one_smul]; exact hky⟩, ?_⟩
  rintro ⟨a, ha⟩
  have a1 : a = 1 := by
    have h4 := ha _ hyH
    rw [hky] at h4
    have h5 : (a - 1) • y.1.1 = 0 := by rw [sub_smul, one_smul, ← h4, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right y0)
  have h6 : EH E H ≤ EH E (ovr H (Subgroup.zpowers (QuotientGroup.mk k : Nq H))) := fun x hx => by
    refine (mem_ovr H hK x).2 ⟨hx, mem_Fx.2 ((Subgroup.zpowers_le).2 ?_)⟩
    exact Subtype.ext ((ha x hx).trans (by rw [a1, one_smul]))
  exact absurd (Submodule.finrank_mono h6) (not_le.2 hlt)

end plane

end Fr1Q

end

set_option autoImplicit false

set_option linter.all false

noncomputable section

namespace Fr1Q

open N3CANC N3LAT N3RATL N3REC Topology Set Topology.RelCWComplex ContinuousMap Fr1G3

open scoped unitInterval ContinuousMap

/-- a point with a stabilizer in `N(H)/H` -/
def Mk {A N : Type} [Group N] [MulAction N A] (y : A) : Prop := ∃ n : N, n ≠ 1 ∧ n • y = y

theorem Mk.sm {A N : Type} [Group N] [MulAction N A] {y : A} (h : Mk (N := N) y) (m : N) : Mk (N := N) (m • y) := by
  obtain ⟨n, hn, h⟩ := h
  refine ⟨m * n * m⁻¹, fun h' => hn ?_, by rw [mul_smul, mul_smul, inv_smul_smul, h]⟩
  exact conj_eq_one_iff.1 h'

section defs

variable {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E] [UA G E]

/-- the lines of `x` and `y` are in one orbit of the normalizer of `H` -/
def SameO (H : Subgroup G) (x y : E) : Prop := ∃ g ∈ Subgroup.normalizer (H : Set G), ∃ c : ℂ, c ≠ 0 ∧ g • x = c • y

/-- **The twist of one special line**: an equivariant self-equivalence of the plane part of the level `{f = 1}` that is the rotation `ζ` on the points with a stabilizer on the lines in the orbit of the line of `s`,
and the identity on all other points with a stabilizer -/
def TwistAt (f : E → ℂ) [Iv G f] (H : Subgroup G) (ζ : ℂ) (s : Fx H (Lv f)) : Prop :=
  ∃ T : C(Fx H (Lv f), Fx H (Lv f)), Eqv (Nq H) T ∧ (∃ e : Fx H (Lv f) ≃ₕ Fx H (Lv f), e.toFun = T) ∧
    ∀ y : Fx H (Lv f), Mk (N := Nq H) y → (SameO H s.1.1 y.1.1 → (T y).1.1 = ζ • y.1.1) ∧ (¬ SameO H s.1.1 y.1.1 → T y = y)

theorem SameO.rfl' {H : Subgroup G} (x : E) : SameO H x x := ⟨1, one_mem _, 1, one_ne_zero, by rw [one_smul, one_smul]⟩

theorem SameO.symm {H : Subgroup G} {x y : E} (h : SameO H x y) : SameO H y x := by
  obtain ⟨g, hg, c, hc, h⟩ := h
  refine ⟨g⁻¹, inv_mem hg, c⁻¹, inv_ne_zero hc, ?_⟩
  rw [inv_smul_eq_iff, UA.comm, h, inv_smul_smul₀ hc]

theorem SameO.trans {H : Subgroup G} {x y w : E} (h : SameO H x y) (h' : SameO H y w) : SameO H x w := by
  obtain ⟨g, hg, c, hc, h⟩ := h
  obtain ⟨g', hg', c', hc', h'⟩ := h'
  exact ⟨g' * g, mul_mem hg' hg, c * c', mul_ne_zero hc hc', by rw [mul_smul, h, UA.comm, h', mul_smul]⟩

end defs

section plane

variable {G : Type} [Group G] [Finite G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E] [UA G E]
  {X : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]

set_option maxHeartbeats 1000000 in
/-- **The implication on one plane.** If `X^H` and the plane part of the level are `N(H)/H`-homotopy equivalent, and the special lines are in one orbit or each of them has a twist, then the plane stage is possible. -/
theorem plane_st {c : NCW G X} {b : ℕ → ℕ} (R : RecD c (dm E) b) {H : Subgroup G} (hcl : Closed E H) (h2 : dm E H = 2) {t : ℕ} {f : E → ℂ} [Iv G f] (hf : PolF (t + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    (z : G) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (t + 2)) (hz : ∀ x : E, z • x = ζ • x) (hzc : ∀ g : G, z * g = g * z) (EE : GEquiv (Nq H) (Fx H X) (Fx H (Lv f)))
    (hO : (∀ s : Fx H (Lv f), Mk (N := Nq H) s → TwistAt f H ζ s) ∨ ∀ x y : E, Special H x → Special H y → SameO H x y) : StOK X (Lv f) H := by
  classical
  have hF := hf.isF
  have f0 : f 0 ≠ 1 := by rw [hF.zero (by omega)]; exact zero_ne_one
  have T2 : T2Space (Lv f) := inferInstanceAs (T2Space {x : E // f x = 1})
  have hJ1 : ∀ J, H < J → dm E J ≤ 1 := fun J hJ => by have := hcl J hJ; omega
  have zne : ∀ n : Nq H, n ≠ 1 → Subgroup.zpowers n ≠ ⊥ := fun n hn h => hn (Subgroup.zpowers_eq_bot.1 h)
  have fX : ∀ n : Nq H, n ≠ 1 → (Fx (Subgroup.zpowers n) (Fx H X)).Finite := fun n hn => by
    have := R.finP (hJ1 _ (ovr_lt H (zne n hn)))
    exact Finite.of_injective _ (fxq H X (zne n hn)).injective
  have fY : ∀ n : Nq H, n ≠ 1 → (Fx (Subgroup.zpowers n) (Fx H (Lv f))).Finite := fun n hn => by
    rcases (Fx (Subgroup.zpowers n) (Fx H (Lv f))).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · rw [h]; exact Set.finite_empty
    · have h1 := (special_pt hcl h2 n hn y f0 (hy n (Subgroup.mem_zpowers n))).2.1
      have h3 := lv_fin (ovr H (Subgroup.zpowers n)) hf nd h1
      have h4 : _root_.Finite (Fx (ovr H (Subgroup.zpowers n)) (Lv f)) := Finite.of_injective _ (lvH (f := f) (ovr H (Subgroup.zpowers n))).injective
      exact Finite.of_injective _ (fxq H (Lv f) (zne n hn)).injective
  obtain ⟨φ, φ', p1, p2, p3, p4⟩ := EE
  have r1 : ∀ x, Mk (N := Nq H) x → φ' (φ x) = x := fun x ⟨n, hn, h⟩ => still p3 n (fX n hn) x h
  have r2 : ∀ y, Mk (N := Nq H) y → φ (φ' y) = y := fun y ⟨n, hn, h⟩ => still p4 n (fY n hn) y h
  let qz : Nq H := QuotientGroup.mk ⟨z, by
    rw [Subgroup.mem_normalizer_iff]; intro h; rw [hzc, mul_inv_cancel_right]⟩
  have qc : ∀ n : Nq H, qz * n = n * qz := fun n => by
    induction n using QuotientGroup.induction_on with
    | _ n => exact congrArg QuotientGroup.mk (Subtype.ext (hzc n.1))
  have qck : ∀ (k : ℕ) (n : Nq H), qz ^ k * n = n * qz ^ k := fun k n => (Commute.pow_left (qc n) k)
  have qv : ∀ (k : ℕ) (y : Fx H (Lv f)), (qz ^ k • y).1.1 = ζ ^ k • y.1.1 := fun k => by
    induction k with
    | zero => intro y; rw [pow_zero, pow_zero, one_smul, one_smul]
    | succ k ih =>
      intro y
      rw [pow_succ, mul_smul, ih, pow_succ, mul_smul]
      exact congrArg (ζ ^ k • ·) (hz y.1.1)
  have eqp : ∀ (y w : Fx H (Lv f)) (a : ℂ), w.1.1 = a • y.1.1 → ∃ k : ℕ, w = qz ^ k • y := fun y w a h => by
    have h1 : a ^ (t + 2) = 1 := by
      have h3 : f w.1.1 = 1 := w.1.2
      have h4 : f y.1.1 = 1 := y.1.2
      rw [h, hF.hom, h4, mul_one] at h3; exact h3
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨k, Subtype.ext (Subtype.ext (by rw [qv, hk, h]))⟩
  have spec : ∀ y : Fx H (Lv f), Mk (N := Nq H) y → Special H y.1.1 := fun y ⟨n, hn, h⟩ => (special_pt hcl h2 n hn y f0 h).2.2.2
  have pB : PathConnectedSpace (Fx H (Lv f)) := by
    have h := lv_wed H hf nd (by change 0 < dm E H; omega)
    rw [show Module.finrank ℂ (EH E H) = 2 from h2] at h
    exact preconn_of_wedge le_rfl h
  have dX : ∀ n ≥ 2, IsEmpty (@cell (Fx H X) _ (univ : Set (Fx H X)) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF c H)) n) := fun n hn => ⟨fun e => by have := R.dim H n (upc c H e).1 (upc c H e).2; omega⟩
  refine stage_sp H fun g hg he => ?_
  have sg : ∀ x : Fx H X, Mk (N := Nq H) x → x ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X)) := fun x ⟨n, hn, h⟩ => ns_sg H x n hn h
  have mk' : ∀ y : Fx H (Lv f), Mk (N := Nq H) y → Mk (N := Nq H) (φ' y) := fun y ⟨n, hn, h⟩ => ⟨n, hn, by rw [← p2, h]⟩
  let β : Fx H (Lv f) → Fx H (Lv f) := fun y => if h : φ' y ∈ (Subtype.val ⁻¹' Sg H X : Set (Fx H X)) then (g ⟨φ' y, h⟩ : Fx H (Lv f)) else y
  have hβ : ∀ y (h : Mk (N := Nq H) y), β y = g ⟨φ' y, sg _ (mk' y h)⟩ := fun y h => dite_eq_left (sg _ (mk' y h))
  have be : ∀ (n : Nq H) y, Mk (N := Nq H) y → β (n • y) = n • β y := fun n y h => by
    rw [hβ y h, hβ _ (h.sm n)]
    have h3 := hg n (φ' y) (sg _ (mk' y h)) (by rw [← p2]; exact sg _ (mk' _ (h.sm n)))
    rw [← h3]
    exact congrArg (fun a => (g a : Fx H (Lv f))) (Subtype.ext (p2 n y))
  have bk : ∀ y, Mk (N := Nq H) y → ∃ k : ℕ, β y = qz ^ k • y := fun y h => by
    obtain ⟨n, hn, h1⟩ := id h
    have h3 : n • β y = β y := by rw [← be n y h, h1]
    obtain ⟨-, -, h4, -⟩ := special_pt hcl h2 n hn y f0 h1
    have h5 : (β y).1.1 ∈ EH E (ovr H (Subgroup.zpowers n)) := by
      have h6 : (β y).1 ∈ Fx (ovr H (Subgroup.zpowers n)) (Lv f) := (mem_ovr H (zne n hn) _).2 ⟨(β y).2, mem_Fx.2 ((Subgroup.zpowers_le).2 h3)⟩
      exact fun g hg => congrArg Subtype.val (h6 g hg)
    rw [h4] at h5
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h5
    exact eqp y _ a ha.symm
  have orb : ∀ (s y : Fx H (Lv f)) (k : ℕ), Mk (N := Nq H) s → Mk (N := Nq H) y → SameO H s.1.1 y.1.1 → β s = qz ^ k • s → β y = qz ^ k • y := fun s y k hs hy ⟨g0, hg0, a, ha, h⟩ hk => by
    let m : Nq H := QuotientGroup.mk ⟨g0, hg0⟩
    obtain ⟨j, hj⟩ := eqp y (m • s) a h
    have h3 : β (m • s) = qz ^ k • m • s := by rw [be m s hs, hk, ← mul_smul, ← mul_smul, qck]
    rw [hj, be _ y hy] at h3
    have h4 : qz ^ k • qz ^ j • y = qz ^ j • qz ^ k • y := by rw [← mul_smul, ← mul_smul, qck]
    exact smul_left_cancel _ (h3.trans h4)
  have key : ∃ T : C(Fx H (Lv f), Fx H (Lv f)), Eqv (Nq H) T ∧ (∃ e : Fx H (Lv f) ≃ₕ Fx H (Lv f), e.toFun = T) ∧ ∀ y, Mk (N := Nq H) y → T y = β y := by
    rcases hO with hO | hO
    ·
      have pw : ∀ s : Fx H (Lv f), Mk (N := Nq H) s → ∀ k : ℕ, ∃ T : C(Fx H (Lv f), Fx H (Lv f)), Eqv (Nq H) T ∧ (∃ e : Fx H (Lv f) ≃ₕ Fx H (Lv f), e.toFun = T) ∧
          ∀ y, Mk (N := Nq H) y → (SameO H s.1.1 y.1.1 → T y = qz ^ k • y) ∧ (¬ SameO H s.1.1 y.1.1 → T y = y) := fun s hs k => by
        obtain ⟨T, t1, ⟨e, t2⟩, t3⟩ := hO s hs
        induction k with
        | zero => exact ⟨ContinuousMap.id _, fun _ _ => rfl, ⟨ContinuousMap.HomotopyEquiv.refl _, rfl⟩, fun y _ => ⟨fun _ => by rw [pow_zero, one_smul]; rfl, fun _ => rfl⟩⟩
        | succ k ih =>
          obtain ⟨T', u1, ⟨e', u2⟩, u3⟩ := ih
          have tq : ∀ y, Mk (N := Nq H) y → SameO H s.1.1 y.1.1 → T y = qz ^ 1 • y := fun y hy h => Subtype.ext (Subtype.ext (by rw [qv, pow_one]; exact (t3 y hy).1 h))
          refine ⟨T.comp T', fun n y => ?_, ⟨e'.trans e, by rw [← t2, ← u2]; rfl⟩, fun y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
          · change T (T' (n • y)) = n • T (T' y); rw [u1, t1]
          · change T (T' y) = _
            rw [(u3 y hy).1 h, t1, tq y hy h, ← mul_smul, ← pow_add]
          · change T (T' y) = _
            rw [(u3 y hy).2 h]; exact (t3 y hy).2 h
      have fin : {y : Fx H (Lv f) | Mk (N := Nq H) y}.Finite := by
        refine (Set.finite_iUnion (fun n : {n : Nq H // n ≠ 1} => fY n.1 n.2)).subset fun y ⟨n, hn, h⟩ => mem_iUnion.2 ⟨⟨n, hn⟩, mem_Fx.2 ((Subgroup.zpowers_le).2 h)⟩
      have ind : ∀ S : Finset (Fx H (Lv f)), (∀ s ∈ S, Mk (N := Nq H) s) → ∃ T : C(Fx H (Lv f), Fx H (Lv f)), Eqv (Nq H) T ∧ (∃ e : Fx H (Lv f) ≃ₕ Fx H (Lv f), e.toFun = T) ∧
          ∀ y, Mk (N := Nq H) y → ((∃ s ∈ S, SameO H s.1.1 y.1.1) → T y = β y) ∧ ((∀ s ∈ S, ¬ SameO H s.1.1 y.1.1) → T y = y) := fun S => by
        induction S using Finset.induction_on with
        | empty => exact fun _ => ⟨ContinuousMap.id _, fun _ _ => rfl, ⟨ContinuousMap.HomotopyEquiv.refl _, rfl⟩, fun y _ => ⟨fun ⟨s, hs, _⟩ => absurd hs (Finset.notMem_empty _), fun _ => rfl⟩⟩
        | insert s S hs ih =>
          intro hS
          obtain ⟨T, t1, ⟨e, t2⟩, t3⟩ := ih fun s' h => hS s' (Finset.mem_insert_of_mem h)
          have ms := hS s (Finset.mem_insert_self _ _)
          by_cases hin : ∃ s' ∈ S, SameO H s'.1.1 s.1.1
          · refine ⟨T, t1, ⟨e, t2⟩, fun y hy => ⟨fun ⟨s0, h0, h1⟩ => (t3 y hy).1 ?_, fun h => (t3 y hy).2 fun s' h' => h s' (Finset.mem_insert_of_mem h')⟩⟩
            rcases Finset.mem_insert.1 h0 with rfl | h0
            · obtain ⟨s', h3, h4⟩ := hin; exact ⟨s', h3, h4.trans h1⟩
            · exact ⟨s0, h0, h1⟩
          · obtain ⟨k, hk⟩ := bk s ms
            obtain ⟨T', u1, ⟨e', u2⟩, u3⟩ := pw s ms k
            refine ⟨T'.comp T, fun n y => ?_, ⟨e.trans e', by rw [← t2, ← u2]; rfl⟩, fun y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
            · change T' (T (n • y)) = n • T' (T y); rw [t1, u1]
            · change T' (T y) = _
              by_cases h1 : SameO H s.1.1 y.1.1
              · rw [(t3 y hy).2 fun s' h' h3 => hin ⟨s', h', h3.trans h1.symm⟩, (u3 y hy).1 h1, orb s y k ms hy h1 hk]
              · obtain ⟨s0, h0, h3⟩ := h
                have h4 : s0 ∈ S := (Finset.mem_insert.1 h0).resolve_left fun h => h1 (h ▸ h3)
                obtain ⟨j, hj⟩ := bk y hy
                rw [(t3 y hy).1 ⟨s0, h4, h3⟩, hj, u1, (u3 y hy).2 h1]
            · change T' (T y) = _
              rw [(t3 y hy).2 fun s' h' => h s' (Finset.mem_insert_of_mem h')]
              exact (u3 y hy).2 (h s (Finset.mem_insert_self _ _))
      obtain ⟨T, t1, t2, t3⟩ := ind fin.toFinset fun s hs => fin.mem_toFinset.1 hs
      exact ⟨T, t1, t2, fun y hy => (t3 y hy).1 ⟨y, fin.mem_toFinset.2 hy, SameO.rfl' _⟩⟩
    ·
      by_cases h : ∃ y0 : Fx H (Lv f), Mk (N := Nq H) y0
      · obtain ⟨y0, h0⟩ := h
        obtain ⟨k, hk⟩ := bk y0 h0
        let e := Homeomorph.smul (α := Fx H (Lv f)) (qz ^ k)
        refine ⟨⟨fun y => qz ^ k • y, e.continuous⟩, fun n y => ?_, ⟨e.toHomotopyEquiv, rfl⟩, fun y hy => ?_⟩
        · change qz ^ k • n • y = n • qz ^ k • y
          rw [← mul_smul, ← mul_smul, qck]
        · exact (orb y0 y k h0 hy (hO _ _ (spec y0 h0) (spec y hy)) hk).symm
      · exact ⟨ContinuousMap.id _, fun _ _ => rfl, ⟨ContinuousMap.HomotopyEquiv.refl _, rfl⟩, fun y hy => absurd ⟨y, hy⟩ h⟩
  obtain ⟨T, t1, ⟨e, t2⟩, t3⟩ := key
  let eΦ : Fx H X ≃ₕ Fx H (Lv f) := ⟨φ, φ', p3.hom, p4.hom⟩
  refine fin_sp H R hJ1 pB dX g hg (T.comp φ) (fun n x => ?_) (eΦ.trans e) (by rw [← t2]; rfl) fun x hx hm => ?_
  · change T (φ (n • x)) = n • T (φ x); rw [p1, t1]
  · have hm' : Mk (N := Nq H) (φ x) := by obtain ⟨n, hn, h⟩ := hm; exact ⟨n, hn, by rw [← p1, h]⟩
    have h3 : T (φ x) = g ⟨x, hx⟩ := by
      rw [t3 _ hm', hβ _ hm']
      exact congrArg (fun a => (g a : Fx H (Lv f))) (Subtype.ext (r1 x hm))
    refine ⟨ContinuousMap.const _ (g ⟨x, hx⟩ : Fx H (Lv f)), h3.symm, rfl, fun n h => ContinuousMap.ext fun _ => ?_⟩
    change n • (g ⟨x, hx⟩ : Fx H (Lv f)) = g ⟨x, hx⟩
    rw [← hg n x hx (by rw [h]; exact hx)]
    exact congrArg (fun a => (g a : Fx H (Lv f))) (Subtype.ext h)

end plane

end Fr1Q

end

set_option autoImplicit false

set_option linter.all false

noncomputable section

namespace Fr1Q

open N3CANC N3LAT N3RATL N3REC Topology Set Topology.RelCWComplex ContinuousMap Fr1G3 Metric

open scoped unitInterval ContinuousMap

section tr

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E] [UA G E] {D : ℕ}

/-- library `om_cmp`, with the formula of the map -/
theorem om_cmpF {F F' : E → ℂ} [Iv G F] [Iv G F'] (hF : IsF D F) (hF' : IsF D F') (hD : 1 ≤ D) {u : E → E} (cu : Continuous u) (hu : ∀ (g : G) x, u (g • x) = g • u x) {τ η : ℝ}
    (hη : 0 ≤ η) (P : PushOK F u τ η) (P' : PushOK F' u τ η) (hd : ∀ x : E, ‖x‖ = 1 → |(F x).re - (F' x).re| < η) :
    ∃ (k : C(Om F, Om F')) (k' : C(Om F', Om F)), Eqv G k ∧ Eqv G k' ∧ GHo G (k'.comp k) (ContinuousMap.id _) ∧ GHo G (k.comp k') (ContinuousMap.id _) ∧ ∀ x, (k x).1 = ps u τ 1 x.1 := by
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have a1 : ∀ x : Om F, 0 < (F' x.1).re + 1 * η := fun x => by have := abs_lt.1 (hd x.1 x.2.1); have := x.2.2; linarith
  have a2 : ∀ x : Om F', 0 < (F x.1).re + 1 * η := fun x => by have := abs_lt.1 (hd x.1 x.2.1); have := x.2.2; linarith
  let k : C(Om F, Om F') := ⟨fun x => ⟨ps u τ 1 x.1, ps_pos hF' hD P' x.2.1 o1 (a1 x)⟩, (ps_cont hF' hD cu P' continuous_subtype_val continuous_const (fun x => x.2.1) (fun _ => o1) a1).subtype_mk _⟩
  let k' : C(Om F', Om F) := ⟨fun x => ⟨ps u τ 1 x.1, ps_pos hF hD P x.2.1 o1 (a2 x)⟩, (ps_cont hF hD cu P continuous_subtype_val continuous_const (fun x => x.2.1) (fun _ => o1) a2).subtype_mk _⟩
  exact ⟨k, k', fun g x => Subtype.ext (ps_smul hu τ 1 g x.1), fun g x => Subtype.ext (ps_smul hu τ 1 g x.1), (ps_ho hF hD cu hu hη P (k'.comp k) fun x => rfl).symm,
    (ps_ho hF' hD cu hu hη P' (k.comp k') fun x => rfl).symm, fun _ => rfl⟩

/-- library `lv_om`, with the formulas of the two maps -/
theorem lv_omF {f : E → ℂ} [Iv G f] (hf : IsF D f) (hD : 1 ≤ D) :
    ∃ (k : C(Lv f, Om f)) (k' : C(Om f, Lv f)), Eqv G k ∧ Eqv G k' ∧ GHo G (k'.comp k) (ContinuousMap.id _) ∧ GHo G (k.comp k') (ContinuousMap.id _) ∧ (∀ x, (k x).1 = nm x.1) ∧
      ∀ x, (k' x).1 = (f x.1) ^ (((-(1 / D : ℝ) : ℝ)) : ℂ) • x.1 := by
  have cf := hf.cd.continuous
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have p1 : ∀ x : Lv f, 0 < (f x.1).re := fun x => by rw [x.2]; exact one_pos
  have q1 : ∀ x : Om f, f ((f x.1) ^ (((-(1 / D : ℝ) : ℝ)) : ℂ) • x.1) = 1 := fun x => by rw [hf.hom, cpow_D x.2.2 hD]; simp
  have cw : ∀ {A : Type} [TopologicalSpace A] {x : A → Om f} {s : A → ℝ}, Continuous x → Continuous s → Continuous fun a => (f (x a).1) ^ (((-(s a / D : ℝ) : ℝ)) : ℂ) • (x a).1 := by
    intro A _ x s cx cs
    have c1 : Continuous fun a => (x a).1 := continuous_subtype_val.comp cx
    refine Continuous.smul (Continuous.cpow (cf.comp c1) (Complex.continuous_ofReal.comp ((cs.div_const _).neg)) fun a => Or.inl (x a).2.2) c1
  let k : C(Lv f, Om f) := ⟨fun x => ⟨nm x.1, hf.nm_re hD (p1 x)⟩, (nm_cont continuous_subtype_val fun x => hf.ne hD (p1 x)).subtype_mk _⟩
  let k' : C(Om f, Lv f) := ⟨fun x => ⟨_, q1 x⟩, (cw continuous_id continuous_const).subtype_mk _⟩
  have r1 : ∀ p : I × Om f, 0 < (f ((f p.2.1) ^ (((-(p.1.1 / D : ℝ) : ℝ)) : ℂ) • p.2.1)).re := fun p => by
    rw [hf.hom, cpow_D p.2.2.2 hD]; exact cpow_re p.2.2.2 (by linarith [p.1.2.2]) (by linarith [p.1.2.1])
  refine ⟨k, k', fun g x => Subtype.ext (nm_smul g x.1), fun g x => Subtype.ext ?_, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · change (f (g • x.1)) ^ (((-(1 / D : ℝ) : ℝ)) : ℂ) • (g • x.1) = g • ((f x.1) ^ (((-(1 / D : ℝ) : ℝ)) : ℂ) • x.1)
    rw [iv_eq f g x.1, UA.comm]
  · have e : k'.comp k = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun x => Subtype.ext ?_
      change (f (nm x.1)) ^ (((-(1 / D : ℝ) : ℝ)) : ℂ) • nm x.1 = x.1
      have hx : 0 < ‖x.1‖ := norm_pos_iff.2 (hf.ne hD (p1 x))
      have e1 : f (nm x.1) = (((‖x.1‖⁻¹) ^ D : ℝ) : ℂ) := by unfold nm; rw [hf.homR, x.2, mul_one]
      rw [e1, ← Complex.ofReal_cpow (by positivity), Complex.coe_smul, Real.rpow_neg (by positivity), one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega), inv_inv]
      unfold nm
      rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
    rw [e]
    exact ⟨ContinuousMap.Homotopy.refl _, fun g t x => rfl⟩
  · refine GHo.symm ⟨⟨⟨fun p => ⟨_, hf.nm_re hD (r1 p)⟩, (nm_cont (cw continuous_snd (continuous_subtype_val.comp continuous_fst)) fun p => hf.ne hD (r1 p)).subtype_mk _⟩,
      fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩, fun g t x => Subtype.ext ?_⟩
    · change nm ((f x.1) ^ (((-((0 : ℝ) / D : ℝ) : ℝ)) : ℂ) • x.1) = x.1
      rw [zero_div, neg_zero, Complex.ofReal_zero, Complex.cpow_zero, one_smul, nm_one x.2.1]
    · rfl
    · change nm ((f (g • x.1)) ^ (((-(t.1 / D : ℝ) : ℝ)) : ℂ) • (g • x.1)) = g • nm ((f x.1) ^ (((-(t.1 / D : ℝ) : ℝ)) : ℂ) • x.1)
      rw [iv_eq f g x.1, ← UA.comm, nm_smul]

/-- the data of an equivariant homotopy equivalence `u`, with its inverse -/
def EqD (G : Type) [Group G] {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B] (u : C(A, B)) (u' : C(B, A)) : Prop :=
  Eqv G u ∧ Eqv G u' ∧ GHo G (u'.comp u) (ContinuousMap.id A) ∧ GHo G (u.comp u') (ContinuousMap.id B)

theorem EqD.trans {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [MulAction G A] [MulAction G B] [MulAction G C] {f : C(A, B)} {f' : C(B, A)} {u : C(B, C)} {u' : C(C, B)} (h : EqD G f f') (h' : EqD G u u') :
    EqD G (u.comp f) (f'.comp u') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := h'
  refine ⟨fun g x => ?_, fun g x => ?_, ?_, ?_⟩
  · change u (f (g • x)) = g • u (f x); rw [h1, k1]
  · change f' (u' (g • x)) = g • f' (u' x); rw [k2, h2]
  · exact ((k3.right f h1).left f' h2).trans h3
  · exact ((h4.right u' k2).left u k1).trans k4

theorem EqD.symm {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B] {f : C(A, B)} {f' : C(B, A)} (h : EqD G f f') : EqD G f' f := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem EqD.he {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B] {f : C(A, B)} {f' : C(B, A)} (h : EqD G f f') : ∃ e : A ≃ₕ B, e.toFun = f := ⟨⟨f, f', h.2.2.1.hom, h.2.2.2.hom⟩, rfl⟩

variable [FiniteDimensional ℂ E]

/-- Euler's formula -/
theorem euler {f : E → ℂ} (hf : IsF D f) (x : E) : fderiv ℂ f x x = D * f x := by
  have h1 : HasDerivAt (fun c : ℂ => c • x) x 1 := by simpa using (hasDerivAt_id (1 : ℂ)).smul_const x
  have h2 : HasFDerivAt f (fderiv ℂ f x) ((1 : ℂ) • x) := by rw [one_smul]; exact ((hf.cd.differentiable one_ne_zero) x).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (1 : ℂ) h1
  have h4 : HasDerivAt (fun c : ℂ => c ^ D * f x) ((D : ℂ) * 1 ^ (D - 1) * f x) 1 := by simpa using (hasDerivAt_pow D (1 : ℂ)).mul_const (f x)
  have h5 : (f ∘ fun c : ℂ => c • x) = fun c : ℂ => c ^ D * f x := funext fun c => hf.hom c x
  rw [h5] at h3
  rw [h3.unique h4, one_pow, mul_one]

/-- the gradient on an eigenline -/
theorem gr_eig {f : E → ℂ} (hf : IsF D f) {x : E} (hx : ‖x‖ = 1) {a : ℂ} (h : gr f x = a • x) : a = (starRingEnd ℂ) (D * f x) := by
  have h1 := gr_inner f x x
  rw [h, inner_smul_left, euler hf, inner_self_eq_norm_sq_to_K, hx] at h1
  rw [← h1]; simp

/-- **Local constancy with the values on the eigenlines of the gradient.** -/
theorem pencilF (hD : 1 ≤ D) {f g : E → ℂ} [Iv G f] (hf : IsF D f) (hg : IsF D g) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) :
    ∃ ε > 0, ∀ z : ℂ, ‖z‖ < ε → ∀ (_ : Iv G fun x => f x + z * g x), ∃ (k : C(Lv f, Lv fun x => f x + z * g x)) (k' : C((Lv fun x => f x + z * g x), Lv f)), EqD G k k' ∧
      ∀ w : Lv f, (∀ c : ℂ, ∃ a : ℂ, gr f (c • w.1) = a • c • w.1) → ∃ u v : ℝ, |v| < Real.pi / D ∧ (k w).1 = Complex.exp (u + v * Complex.I) • w.1 := by
  obtain ⟨τ, hτ, ε, hε, η, hη, h⟩ := push_unif hf.cd hg.cd nd
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hg.cd.continuous.continuousOn
  have hC1 : 0 < |C| + 1 := by positivity
  refine ⟨min ε (η / (|C| + 1)), lt_min hε (by positivity), fun z hz _ => ?_⟩
  have h0 : PushOK f (gr f) τ η := by have := h 0 (by simpa using hε); simpa using this
  have iz : IsF D fun x => f x + z * g x := ⟨hf.cd.add (contDiff_const.mul hg.cd), fun c x => by rw [hf.hom, hg.hom]; ring⟩
  obtain ⟨k, k', k1, k2, k3, k4, k5⟩ := om_cmpF (G := G) hf iz hD (gr_cont hf.cd) (fun g x => gr_smul (hf.cd.differentiable one_ne_zero) g x) hη.le h0 (h z (lt_of_lt_of_le hz (min_le_left _ _))) fun x hx => by
    rw [Complex.add_re, sub_add_cancel_left, abs_neg]
    refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
    rw [norm_mul]
    have h1 := hC x (by simpa using hx)
    have h2 := (lt_div_iff₀ hC1).1 (lt_of_lt_of_le hz (min_le_right _ _))
    have h3 := le_abs_self C
    nlinarith [norm_nonneg z, norm_nonneg (g x)]
  obtain ⟨a, a', a1, a2, a3, a4, a5, a6⟩ := lv_omF (G := G) hf hD
  obtain ⟨b, b', b1, b2, b3, b4, b5, b6⟩ := lv_omF (G := G) iz hD
  refine ⟨b'.comp (k.comp a), (a'.comp k').comp b, (EqD.trans (⟨a1, a2, a3, a4⟩ : EqD G a a') (⟨k1, k2, k3, k4⟩ : EqD G k k')).trans (⟨b2, b1, b4, b3⟩ : EqD G b' b), fun w hw => ?_⟩
  have w0 : w.1 ≠ 0 := hf.ne hD (by rw [w.2]; exact one_pos)
  have wp : 0 < ‖w.1‖ := norm_pos_iff.2 w0
  have e1 : (a w).1 = nm w.1 := a5 w
  obtain ⟨α, hα⟩ := hw ((‖w.1‖⁻¹ : ℝ) : ℂ)
  rw [Complex.coe_smul] at hα
  have hα' : gr f (nm w.1) = α • nm w.1 := hα
  have hα2 := gr_eig hf (nm_norm w0) hα'
  have e2 : f (nm w.1) = (((‖w.1‖⁻¹) ^ D : ℝ) : ℂ) := by unfold nm; rw [hf.homR, w.2, mul_one]
  have hα3 : α = ((D * (‖w.1‖⁻¹) ^ D : ℝ) : ℂ) := by
    rw [hα2, e2, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.conj_ofReal]
  have hs : 0 < 1 + τ * (D * (‖w.1‖⁻¹) ^ D) := by positivity
  obtain ⟨r, hr, e3⟩ : ∃ r : ℝ, 0 < r ∧ (k (a w)).1 = r • w.1 := by
    have e4 : (k (a w)).1 = nm (nm w.1 + ((1 : ℝ) * τ) • gr f (nm w.1)) := by rw [k5, e1]; rfl
    have e5 : nm w.1 + ((1 : ℝ) * τ) • gr f (nm w.1) = ((1 + τ * (D * (‖w.1‖⁻¹) ^ D)) * ‖w.1‖⁻¹) • w.1 := by
      rw [hα', hα3, Complex.coe_smul, one_mul]; unfold nm; module
    rw [e5] at e4
    have p : 0 < (1 + τ * (D * (‖w.1‖⁻¹) ^ D)) * ‖w.1‖⁻¹ := mul_pos hs (inv_pos.2 wp)
    refine ⟨_, ?_, e4.trans (by unfold nm; rw [smul_smul])⟩
    refine mul_pos (inv_pos.2 (norm_pos_iff.2 (smul_ne_zero p.ne' w0))) p
  have e6 := b6 (k (a w))
  set q : ℂ := f (k (a w)).1 + z * g (k (a w)).1 with hq
  have q0 : 0 < q.re := (k (a w)).2.2
  have qne : q ≠ 0 := fun h => by rw [h] at q0; exact lt_irrefl _ q0
  have qa : |q.arg| < Real.pi / 2 := by rw [Complex.abs_arg_lt_pi_div_two_iff]; exact Or.inl q0
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨-(1 / D) * Real.log ‖q‖ + Real.log r, -(1 / D) * q.arg, ?_, ?_⟩
  · rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / D), div_eq_mul_inv Real.pi, mul_comm Real.pi, one_div]
    exact mul_lt_mul_of_pos_left (by linarith [Real.pi_pos]) (inv_pos.2 hD')
  · change (b' (k (a w))).1 = _
    rw [e6, e3, ← Complex.coe_smul r w.1, smul_smul]
    congr 1
    rw [Complex.cpow_def_of_ne_zero qne]
    have : (r : ℂ) = Complex.exp (Real.log r) := by rw [← Complex.ofReal_exp, Real.exp_log hr]
    rw [this, ← Complex.exp_add]
    congr 1
    rw [Complex.log]; push_cast; ring

end tr

end Fr1Q

end

set_option autoImplicit false

set_option linter.all false

noncomputable section

namespace Fr1Q

open N3CANC N3LAT N3RATL N3REC Topology Set Topology.RelCWComplex ContinuousMap Fr1G3 Metric

open scoped unitInterval ContinuousMap

section pl

variable {N V : Type} [Group N] [Finite N] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction N V] [UA N V]

/-- the fixed space of an element that is not 1, on a plane with a faithful action -/
theorem fix_line (h2 : Module.finrank ℂ V = 2) (hfa : ∀ n : N, (∀ y : V, n • y = y) → n = 1) {n : N} (hn : n ≠ 1) {v : V} (hv : v ≠ 0) (h : n • v = v) :
    EH V (Subgroup.zpowers n) = Submodule.span ℂ {v} ∧ Module.finrank ℂ (EH V (Subgroup.zpowers n)) = 1 := by
  have m : v ∈ EH V (Subgroup.zpowers n) := fun g hg => (Subgroup.zpowers_le (H := MulAction.stabilizer N v)).2 h hg
  have h1 : Module.finrank ℂ (EH V (Subgroup.zpowers n)) = 1 := by
    have a : 0 < Module.finrank ℂ (EH V (Subgroup.zpowers n)) := Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, m⟩, fun h => hv (congrArg Subtype.val h)⟩
    have b : Module.finrank ℂ (EH V (Subgroup.zpowers n)) < 2 := by
      rw [← h2]
      refine Submodule.finrank_lt fun e => hn (hfa n fun y => ?_)
      exact (e.ge (Submodule.mem_top) : y ∈ EH V (Subgroup.zpowers n)) n (Subgroup.mem_zpowers n)
    omega
  refine ⟨?_, h1⟩
  symm
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 m) ?_
  rw [finrank_span_singleton hv, h1]

theorem on_line (h2 : Module.finrank ℂ V = 2) (hfa : ∀ n : N, (∀ y : V, n • y = y) → n = 1) {n : N} (hn : n ≠ 1) {v : V} (hv : v ≠ 0) (h : n • v = v) {w : V} (hw : n • w = w) : ∃ a : ℂ, w = a • v := by
  have m : w ∈ EH V (Subgroup.zpowers n) := fun g hg => (Subgroup.zpowers_le (H := MulAction.stabilizer N w)).2 hw hg
  rw [(fix_line h2 hfa hn hv h).1] at m
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 m
  exact ⟨a, ha.symm⟩

variable {t : ℕ}

theorem fin_fix (h2 : Module.finrank ℂ V = 2) (hfa : ∀ n : N, (∀ y : V, n • y = y) → n = 1) {g : V → ℂ} [Iv N g] (hg : PolF (t + 2) g) (nd : ∀ x, x ≠ 0 → fderiv ℂ g x ≠ 0) {n : N} (hn : n ≠ 1) :
    (Fx (Subgroup.zpowers n) (Lv g)).Finite := by
  rcases (Fx (Subgroup.zpowers n) (Lv g)).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h]; exact Set.finite_empty
  · have y0 : y.1 ≠ 0 := hg.isF.ne (by omega) (by rw [y.2]; exact one_pos)
    have h3 := lv_fin (Subgroup.zpowers n) hg nd (fix_line h2 hfa hn y0 (congrArg Subtype.val (hy n (Subgroup.mem_zpowers n)))).2
    exact Finite.of_injective _ (lvH (f := g) (Subgroup.zpowers n)).injective

theorem eig (h2 : Module.finrank ℂ V = 2) (hfa : ∀ n : N, (∀ y : V, n • y = y) → n = 1) {g : V → ℂ} [Iv N g] (hg : PolF (t + 2) g) {n : N} (hn : n ≠ 1) {v : V} (hv : v ≠ 0) (h : n • v = v) : ∃ a : ℂ, gr g v = a • v :=
  on_line h2 hfa hn hv h (by rw [← gr_smul (hg.isF.cd.differentiable one_ne_zero), h])

/-- a good form is not zero on a fixed line -/
theorem fix_ne (h2 : Module.finrank ℂ V = 2) (hfa : ∀ n : N, (∀ y : V, n • y = y) → n = 1) {g : V → ℂ} [Iv N g] (hg : PolF (t + 2) g) (nd : ∀ x, x ≠ 0 → fderiv ℂ g x ≠ 0) {n : N} (hn : n ≠ 1) {v : V} (hv : v ≠ 0) (h : n • v = v) : g v ≠ 0 := fun h0 => by
  obtain ⟨a, ha⟩ := eig h2 hfa hg hn hv h
  have h1 := gr_inner g v v
  rw [ha, inner_smul_left, euler hg.isF, h0, mul_zero] at h1
  have h3 : a = 0 := by
    rcases mul_eq_zero.1 h1 with h3 | h3
    · simpa using h3
    · exact absurd (inner_self_eq_zero.1 h3) hv
  exact gr_ne (nd v hv) (by rw [ha, h3, zero_smul])

/-- **The values on the special lines along a path of good forms in a pencil.** -/
theorem track (h2 : Module.finrank ℂ V = 2) (hfa : ∀ n : N, (∀ y : V, n • y = y) → n = 1) {h d : V → ℂ} [iv : ∀ z : ℂ, Iv N fun x => h x + z * d x] (pF : ∀ z : ℂ, PolF (t + 2) fun x => h x + z * d x) (pd : PolF (t + 2) d)
    {zz : ℝ → ℂ} (cz : Continuous zz) (nd : ∀ s, ∀ x, x ≠ 0 → fderiv ℂ (fun x => h x + zz s * d x) x ≠ 0) (S : Finset V) (cov : ∀ w : V, w ≠ 0 → (∃ n : N, n ≠ 1 ∧ n • w = w) → ∃ y ∈ S, ∃ c : ℂ, w = c • y)
    (l : ℝ → V → ℂ) (cl : ∀ y ∈ S, Continuous fun s => l s y) (el : ∀ y ∈ S, ∀ s, Complex.exp ((t + 2 : ℕ) * l s y) * (h y + zz s * d y) = h y + zz 0 * d y) (s0 s1 : ℝ) :
    ∃ (k : C(Lv fun x => h x + zz s0 * d x, Lv fun x => h x + zz s1 * d x)) (k' : C(Lv fun x => h x + zz s1 * d x, Lv fun x => h x + zz s0 * d x)), EqD N k k' ∧
      ∀ w, Mk (N := N) w → ∀ y ∈ S, ∀ c : ℂ, w.1 = c • y → (k w).1 = Complex.exp (l s1 y - l s0 y) • w.1 := by
  have T2 : ∀ g : V → ℂ, T2Space (Lv g) := fun g => inferInstanceAs (T2Space {x : V // g x = 1})
  have ne0 : ∀ s (w : Lv fun x => h x + zz s * d x), w.1 ≠ 0 := fun s w => (pF (zz s)).isF.ne (by omega) (show 0 < (h w.1 + zz s * d w.1).re from (congrArg Complex.re (show h w.1 + zz s * d w.1 = 1 from w.2)).symm ▸ one_pos)
  have hD : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
  refine isPreconnected_univ.induction₂ (fun s0 s1 => ∃ (k : C(Lv fun x => h x + zz s0 * d x, Lv fun x => h x + zz s1 * d x)) (k' : C(Lv fun x => h x + zz s1 * d x, Lv fun x => h x + zz s0 * d x)), EqD N k k' ∧
      ∀ w, Mk (N := N) w → ∀ y ∈ S, ∀ c : ℂ, w.1 = c • y → (k w).1 = Complex.exp (l s1 y - l s0 y) • w.1) (fun s _ => ?_) (fun s s' s'' _ _ _ h1 h3 => ?_) (fun s s' _ _ h1 => ?_) (mem_univ s0) (mem_univ s1)
  ·
    obtain ⟨ε, hε, H⟩ := pencilF (G := N) (by omega : 1 ≤ t + 2) (pF (zz s)).isF pd.isF (nd s)
    rw [nhdsWithin_univ]
    have ev1 : ∀ᶠ s' in 𝓝 s, ‖zz s' - zz s‖ < ε := by
      have := (cz.tendsto s).eventually (Metric.ball_mem_nhds (zz s) hε)
      exact this.mono fun s' h => by have h' : dist (zz s') (zz s) < ε := h; rwa [dist_eq_norm] at h'
    have ev2 : ∀ᶠ s' in 𝓝 s, ∀ y ∈ S, |(l s' y - l s y).im| < Real.pi / ((t + 2 : ℕ) : ℝ) := by
      refine (Filter.eventually_all_finset S).2 fun y hy => ?_
      have c1 : Continuous fun s' => |(l s' y - l s y).im| := (Complex.continuous_im.comp ((cl y hy).sub continuous_const)).abs
      refine (c1.tendsto s).eventually_lt_const ?_
      rw [sub_self, Complex.zero_im, abs_zero]; positivity
    filter_upwards [ev1, ev2] with s' h1 h3
    have e : (fun x => (h x + zz s * d x) + (zz s' - zz s) * d x) = fun x => h x + zz s' * d x := funext fun x => by ring
    have H1 := H (zz s' - zz s) h1
    have H2 : ∀ k0 : V → ℂ, (fun x => (h x + zz s * d x) + (zz s' - zz s) * d x) = k0 → ∀ _ : Iv N k0, ∃ (k : C(Lv fun x => h x + zz s * d x, Lv k0)) (k' : C(Lv k0, Lv fun x => h x + zz s * d x)), EqD N k k' ∧
      ∀ w : Lv fun x => h x + zz s * d x, (∀ c : ℂ, ∃ a : ℂ, gr (fun x => h x + zz s * d x) (c • w.1) = a • c • w.1) → ∃ u v : ℝ, |v| < Real.pi / ((t + 2 : ℕ) : ℝ) ∧ (k w).1 = Complex.exp (u + v * Complex.I) • w.1 := by
      rintro _ rfl i; exact H1 i
    obtain ⟨k, k', hk, hw⟩ := H2 _ e (iv (zz s'))
    refine ⟨k, k', hk, fun w ⟨n, hn, hnw⟩ y hy c hc => ?_⟩
    have hnw' : n • w.1 = w.1 := congrArg Subtype.val hnw
    obtain ⟨u, v, hv, hkw⟩ := hw w fun c => by
      by_cases hc : c = 0
      · refine ⟨0, ?_⟩
        rw [hc, zero_smul, smul_zero]
        have h5 := gr_smul (G := N) ((pF (zz s)).isF.cd.differentiable one_ne_zero)
        obtain ⟨a, ha⟩ : ∃ a : ℂ, gr (fun x => h x + zz s * d x) (0 : V) = a • w.1 := on_line h2 hfa hn (ne0 s w) hnw' (by rw [← h5, smul_zero])
        have h6 : fderiv ℂ (fun x => h x + zz s * d x) (0 : V) = 0 := by
          have F0 := (pF (zz s)).isF
          have h7 : ∀ x : V, HasDerivAt (fun c : ℂ => c ^ (t + 2) * (h x + zz s * d x)) (fderiv ℂ (fun x => h x + zz s * d x) (0 : V) x) 0 := fun x => by
            have q1 : HasDerivAt (fun c : ℂ => c • x) x 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const x
            have q2 : HasFDerivAt (fun x => h x + zz s * d x) (fderiv ℂ (fun x => h x + zz s * d x) (0 : V)) ((0 : ℂ) • x) := by rw [zero_smul]; exact ((F0.cd.differentiable one_ne_zero) 0).hasFDerivAt
            have q3 := q2.comp_hasDerivAt (0 : ℂ) q1
            have q5 : ((fun x => h x + zz s * d x) ∘ fun c : ℂ => c • x) = fun c : ℂ => c ^ (t + 2) * (h x + zz s * d x) := funext fun c => F0.hom c x
            rwa [q5] at q3
          refine ContinuousLinearMap.ext fun x => ?_
          have q6 : HasDerivAt (fun c : ℂ => c ^ (t + 2) * (h x + zz s * d x)) 0 0 := by
            have := (hasDerivAt_pow (t + 2) (0 : ℂ)).mul_const (h x + zz s * d x)
            simpa using this
          exact (h7 x).unique q6
        unfold gr; rw [h6, map_zero]
      · exact eig h2 hfa (pF (zz s)) hn (smul_ne_zero hc (ne0 s w)) (by rw [UA.comm, hnw'])
    rw [hkw]
    congr 1
    have a1 : h y + zz s' * d y ≠ 0 ∨ True := Or.inr trivial
    have b1 := (pF (zz s)).isF.hom c y
    have b2 := (pF (zz s')).isF.hom c y
    have b3 : h w.1 + zz s * d w.1 = 1 := w.2
    have b4 : h (k w).1 + zz s' * d (k w).1 = 1 := (k w).2
    have b5 := (pF (zz s')).isF.hom (Complex.exp (u + v * Complex.I)) w.1
    beta_reduce at b1 b2 b5
    rw [← hkw, b4, hc, b2] at b5
    rw [hc, b1] at b3
    have b6 := el y hy s
    have b7 := el y hy s'
    set δ := l s' y - l s y with hδ
    have b8 : Complex.exp ((t + 2 : ℕ) * (u + v * Complex.I) - (t + 2 : ℕ) * δ) = 1 := by
      have c1 : Complex.exp ((t + 2 : ℕ) * l s' y) = Complex.exp ((t + 2 : ℕ) * δ) * Complex.exp ((t + 2 : ℕ) * l s y) := by rw [← Complex.exp_add]; congr 1; rw [hδ]; ring
      have c2 : h y + zz s * d y = Complex.exp ((t + 2 : ℕ) * δ) * (h y + zz s' * d y) := mul_left_cancel₀ (Complex.exp_ne_zero ((t + 2 : ℕ) * l s y)) (by linear_combination b6 - b7 + c1 * (h y + zz s' * d y))
      rw [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _), Complex.exp_nat_mul]
      rw [c2] at b3
      have c3 : c ^ (t + 2) * (h y + zz s' * d y) ≠ 0 := fun h0 => by rw [h0, mul_zero] at b5; exact one_ne_zero b5
      refine mul_right_cancel₀ c3 ?_
      rw [← b5, ← b3]; ring
    obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.1 b8
    have im := congrArg Complex.im hn'
    have b9 := h3 y hy
    have im' : ((t + 2 : ℕ) : ℝ) * (v - δ.im) = n * (2 * Real.pi) := by
      have : (((t + 2 : ℕ) : ℂ) * (u + v * Complex.I) - ((t + 2 : ℕ) : ℂ) * δ).im = ((t + 2 : ℕ) : ℝ) * (v - δ.im) := by
        rw [← mul_sub, Complex.mul_im]; simp
      rw [← this, im]
      simp
    have n0 : n = 0 := by
      have q1 : |v - δ.im| < 2 * (Real.pi / ((t + 2 : ℕ) : ℝ)) := lt_of_le_of_lt (abs_sub _ _) (by linarith)
      have q2 : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        rw [← im', abs_mul, abs_of_pos hD]
        calc _ < ((t + 2 : ℕ) : ℝ) * (2 * (Real.pi / ((t + 2 : ℕ) : ℝ))) := mul_lt_mul_of_pos_left q1 hD
          _ = 2 * Real.pi := by field_simp
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at q2
      have q3 : |(n : ℝ)| < 1 := by
        by_contra h; push Not at h
        nlinarith [Real.two_pi_pos]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast q3)
    rw [n0] at hn'
    have hD' : ((t + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : t + 2 ≠ 0)
    have fin : ((t + 2 : ℕ) : ℂ) * ((u + v * Complex.I) - δ) = 0 := by rw [mul_sub, hn']; simp
    exact congrArg Complex.exp (sub_eq_zero.1 ((mul_eq_zero.1 fin).resolve_left hD'))
  · obtain ⟨k, k', hk, hw⟩ := h1
    obtain ⟨u, u', hu, hw'⟩ := h3
    refine ⟨u.comp k, k'.comp u', hk.trans hu, fun w hm y hy c hc => ?_⟩
    have e1 := hw w hm y hy c hc
    have hm' : Mk (N := N) (k w) := by obtain ⟨n, hn, h⟩ := hm; exact ⟨n, hn, by rw [← hk.1, h]⟩
    have e2 := hw' (k w) hm' y hy (Complex.exp (l s' y - l s y) * c) (by rw [e1, hc, smul_smul])
    change (u (k w)).1 = _
    rw [e2, e1, smul_smul, ← Complex.exp_add]
    congr 2; ring
  · obtain ⟨k, k', hk, hw⟩ := h1
    refine ⟨k', k, hk.symm, fun v hm y hy c hc => ?_⟩
    obtain ⟨n, hn, h⟩ := hm
    have hf := still hk.2.2.2 n (fin_fix h2 hfa (pF (zz s')) (nd s') hn) v h
    have h4 : n • k' v = k' v := by rw [← hk.2.1, h]
    obtain ⟨a, ha⟩ := on_line h2 hfa hn (ne0 s' v) (congrArg Subtype.val h) (congrArg Subtype.val h4)
    have e1 := hw (k' v) ⟨n, hn, h4⟩ y hy (a * c) (ha.trans (by rw [hc, smul_smul]))
    have e2 : (k (k' v)).1 = v.1 := congrArg Subtype.val hf
    rw [e2] at e1
    rw [e1, smul_smul, ← Complex.exp_add, show l s y - l s' y + (l s' y - l s y) = 0 by ring, Complex.exp_zero, one_smul]

end pl

end Fr1Q

end

set_option autoImplicit false

set_option linter.all false

noncomputable section

namespace Fr1Q

open N3CANC N3LAT N3RATL N3REC N3LAST MvPolynomial Fr1G3

/-- the area form of two vectors of `ℂ²` -/
def om2 (y p : Fin 2 → ℂ) : ℂ := y 0 * p 1 - y 1 * p 0

theorem om2_zero {y p : Fin 2 → ℂ} (hp : p ≠ 0) (h : om2 y p = 0) : ∃ c : ℂ, y = c • p := by
  unfold om2 at h
  by_cases h0 : p 0 = 0
  · have h1 : p 1 ≠ 0 := fun h1 => hp (funext fun i => by fin_cases i <;> assumption)
    refine ⟨y 1 / p 1, funext fun i => ?_⟩
    fin_cases i
    · change y 0 = y 1 / p 1 * p 0
      rw [h0, mul_zero, sub_zero] at h
      rw [h0, mul_zero]; exact (mul_eq_zero.1 h).resolve_right h1
    · change y 1 = y 1 / p 1 * p 1; field_simp
  · refine ⟨y 0 / p 0, funext fun i => ?_⟩
    fin_cases i
    · change y 0 = y 0 / p 0 * p 0; field_simp
    · change y 1 = y 0 / p 0 * p 1; field_simp; linear_combination -h

/-- a binary form that is 0 at `(1, 0)` is divisible by the second variable -/
theorem div_X {D : ℕ} {q : Po 2} (hq : q.IsHomogeneous (D + 1)) (h : eval ![1, 0] q = 0) : ∃ q' : Po 2, q'.IsHomogeneous D ∧ ∀ u, eval u q = u 1 * eval u q' := by
  classical
  have dg : ∀ m ∈ q.support, m 0 + m 1 = D + 1 := fun m hm => by
    have h1 := hq (mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
    simpa [Fin.sum_univ_two] using h1
  have key : ∀ m ∈ q.support, m 1 ≠ 0 := fun m hm h1 => by
    rw [eval_eq', Finset.sum_eq_single m] at h
    · rw [Fin.prod_univ_two, h1] at h
      simp at h
      exact (mem_support_iff.1 hm) h
    · intro d hd hne
      have h2 : d 1 ≠ 0 := fun h2 => hne (Finsupp.ext fun i => by
        have a := dg m hm; have b := dg d hd
        fin_cases i
        · change d 0 = m 0; omega
        · change d 1 = m 1; omega)
      rw [Fin.prod_univ_two]; simp [h2]
    · intro h'; exact absurd hm h'
  refine ⟨∑ m ∈ q.support, monomial (m - Finsupp.single 1 1) (q.coeff m), IsHomogeneous.sum _ _ _ fun m hm => ?_, fun u => ?_⟩
  · refine isHomogeneous_monomial _ ?_
    have a := dg m hm; have b := key m hm
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    simp; omega
  · rw [eval_eq', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have b := key m hm
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Fin.prod_univ_two]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero b
    have e0 : (m - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 = m 0 := by simp
    have e1 : (m - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 = j := by simp [hj]
    rw [e0, e1, hj, pow_succ]; ring

/-- a binary form that is 0 at `p` is divisible by the area form with `p` -/
theorem div_one {D : ℕ} {q : Po 2} (hq : q.IsHomogeneous (D + 1)) {p : Fin 2 → ℂ} (hp : p ≠ 0) (h : eval p q = 0) : ∃ q' : Po 2, q'.IsHomogeneous D ∧ ∀ y, eval y q = om2 y p * eval y q' := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℂ, a * p 0 + b * p 1 = 1 := by
    by_cases h0 : p 0 = 0
    · have h1 : p 1 ≠ 0 := fun h1 => hp (funext fun i => by fin_cases i <;> assumption)
      exact ⟨0, 1 / p 1, by field_simp; simp⟩
    · exact ⟨1 / p 0, 0, by field_simp; simp⟩
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![p 0, -b; p 1, a]
  let M' : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; -p 1, p 0]
  obtain ⟨q1, h1, h2⟩ := div_X (lsub_homog M hq) (by
    rw [eval_lsub]
    have : M.mulVec ![1, 0] = p := funext fun i => by fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [this, h])
  refine ⟨-lsub M' q1, (lsub_homog M' h1).neg, fun y => ?_⟩
  have h3 := h2 (M'.mulVec y)
  have e1 : M.mulVec (M'.mulVec y) = y := funext fun i => by
    fin_cases i
    · simp [M, M', Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination y 0 * hab
    · simp [M, M', Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination y 1 * hab
  have e2 : (M'.mulVec y) 1 = -om2 y p := by simp [M', om2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [eval_lsub, e1, e2] at h3
  rw [h3, map_neg, eval_lsub]; ring

/-- division by the product over finitely many zeros on different lines -/
theorem div_all {τ : Type} [DecidableEq τ] {D : ℕ} {q : Po 2} (hq : q.IsHomogeneous D) {y0 : Fin 2 → ℂ} (hy0 : eval y0 q ≠ 0) (pt : τ → Fin 2 → ℂ) (T : Finset τ) :
    (∀ i ∈ T, pt i ≠ 0 ∧ eval (pt i) q = 0) → (∀ i ∈ T, ∀ j ∈ T, i ≠ j → om2 (pt i) (pt j) ≠ 0) → ∃ (D' : ℕ) (q' : Po 2), D' + T.card = D ∧ q'.IsHomogeneous D' ∧ ∀ y, eval y q = eval y q' * ∏ i ∈ T, om2 y (pt i) := by
  induction T using Finset.induction_on with
  | empty => exact fun _ _ => ⟨D, q, by simp, hq, fun y => by simp⟩
  | insert a T ha ih =>
    intro h1 h2
    obtain ⟨D', q', e, hq', h3⟩ := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi)) fun i hi j hj => h2 i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have h4 : eval (pt a) q' = 0 := by
      have h5 := h3 (pt a)
      rw [(h1 a (Finset.mem_insert_self _ _)).2] at h5
      refine (mul_eq_zero.1 h5.symm).resolve_right (Finset.prod_ne_zero_iff.2 fun i hi => h2 a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) ?_)
      rintro rfl; exact ha hi
    rcases D' with _ | D'
    · exfalso
      have h5 : q' = C (q'.coeff 0) := (totalDegree_eq_zero_iff_eq_C).1 (Nat.le_zero.1 hq'.totalDegree_le)
      rw [h5, eval_C] at h4
      refine hy0 ?_
      rw [h3, h5, eval_C, h4, zero_mul]
    · obtain ⟨q2, h5, h6⟩ := div_one hq' (h1 a (Finset.mem_insert_self _ _)).1 h4
      refine ⟨D', q2, by rw [Finset.card_insert_of_notMem ha]; omega, h5, fun y => ?_⟩
      rw [h3, h6, Finset.prod_insert ha]; ring

end Fr1Q

end

set_option autoImplicit false

set_option linter.all false

noncomputable section

namespace Fr1Q

open N3CANC N3LAT N3RATL N3REC N3LAST MvPolynomial Fr1G3

section fm

variable {N V : Type} [Group N] [Finite N] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction N V] [UA N V]

/-- a form in given coordinates of a plane -/
theorem toL {D : ℕ} (L : V ≃ₗ[ℂ] (Fin 2 → ℂ)) {f : V → ℂ} (hf : PolF D f) : ∃ q : Po 2, q.IsHomogeneous D ∧ ∀ x, f x = eval (L x) q := by
  obtain ⟨p, hp, e⟩ := hf
  let A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (crd V).toLinearMap ∘ₗ L.symm.toLinearMap
  refine ⟨lsub (LinearMap.toMatrix' A) p, lsub_homog _ hp, fun x => ?_⟩
  rw [e, eval_lsub, LinearMap.toMatrix'_mulVec]
  change _ = eval (crd V (L.symm (L x))) p
  rw [L.symm_apply_apply]

/-- the elements that act as scalars -/
def Scl (N V : Type) [Group N] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [DistribMulAction N V] [UA N V] : Subgroup N where
  carrier := {n | ∃ c : ℂ, ∀ y : V, n • y = c • y}
  one_mem' := ⟨1, fun y => by rw [one_smul, one_smul]⟩
  mul_mem' := by rintro a b ⟨c, hc⟩ ⟨d, hd⟩; exact ⟨c * d, fun y => by rw [mul_smul, hd, UA.comm, hc, smul_smul, mul_comm]⟩
  inv_mem' := by
    rintro a ⟨c, hc⟩
    refine ⟨c⁻¹, fun y => ?_⟩
    by_cases h0 : c = 0
    · have h1 : ∀ y : V, y = 0 := fun y => by
        have h2 := hc y; rw [h0, zero_smul] at h2
        have h3 := congrArg (a⁻¹ • ·) h2
        simpa using h3
      rw [h1 (a⁻¹ • y), h1 (c⁻¹ • y)]
    · rw [inv_smul_eq_iff, UA.comm, hc, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- the lines of `x` and `y` are in one orbit -/
def SameN (N : Type) {V : Type} [Group N] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [DistribMulAction N V] (x y : V) : Prop := ∃ n : N, ∃ c : ℂ, c ≠ 0 ∧ n • x = c • y

set_option maxHeartbeats 1000000 in
/-- **A free orbit of zeros can be moved to the orbit of a given line**: there is an invariant form of the same degree that is zero on the orbit of the line of `s`, and that is not zero at each vector outside this orbit at which `h` is not zero. -/
theorem move_zeros (h2 : Module.finrank ℂ V = 2) {D : ℕ} {h : V → ℂ} [Iv N h] (hh : PolF D h) {p0 : V} (p00 : p0 ≠ 0) (hp0 : h p0 = 0) (free : ∀ n : N, (∃ c : ℂ, n • p0 = c • p0) → n ∈ Scl N V)
    {s : V} (s0 : s ≠ 0) (hs : h s ≠ 0) : ∃ k : V → ℂ, PolF D k ∧ (∀ (n : N) y, k (n • y) = k y) ∧ (∀ y, SameN N s y → k y = 0) ∧ ∀ y, h y ≠ 0 → ¬ SameN N s y → k y ≠ 0 := by
  classical
  let L : V ≃ₗ[ℂ] (Fin 2 → ℂ) := LinearEquiv.ofFinrankEq V (Fin 2 → ℂ) (by rw [h2]; simp)
  let Q := N ⧸ Scl N V
  have fQ : Fintype Q := Fintype.ofFinite Q
  have sm0 : ∀ (n : N) {x : V}, x ≠ 0 → n • x ≠ 0 := fun n x hx h => hx (by simpa using congrArg (n⁻¹ • ·) h)
  have L0 : ∀ {x : V}, x ≠ 0 → L x ≠ 0 := fun {x} hx h => hx ((LinearEquiv.map_eq_zero_iff L).1 h)
  let pt : V → Q → Fin 2 → ℂ := fun p q => L (q.out • p)
  have dt : ∀ n : N, ∃ δ : ℂ, ∀ x y : V, om2 (L (n • x)) (L (n • y)) = δ * om2 (L x) (L y) := fun n => by
    let A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := L.toLinearMap ∘ₗ (lin (E := V) n).toLinearMap ∘ₗ L.symm.toLinearMap
    have hA : ∀ x : V, L (n • x) = (LinearMap.toMatrix' A).mulVec (L x) := fun x => by
      rw [LinearMap.toMatrix'_mulVec]
      change _ = L (n • L.symm (L x)); rw [L.symm_apply_apply]
    refine ⟨(LinearMap.toMatrix' A).det, fun x y => ?_⟩
    rw [hA, hA, Matrix.det_fin_two]
    simp only [om2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  choose δ hδ using dt
  have sc : ∀ (n : N) (q : Q), ∃ c : ℂ, ∀ p : V, (n⁻¹ * q.out) • p = c • (n⁻¹ • q : Q).out • p := fun n q => by
    have h1 : (QuotientGroup.mk (n⁻¹ * q.out) : Q) = (n⁻¹ • q : Q) := by
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    obtain ⟨c, hc⟩ : ((n⁻¹ • q : Q).out)⁻¹ * (n⁻¹ * q.out) ∈ Scl N V := by
      refine QuotientGroup.eq.1 ?_
      rw [h1]; exact QuotientGroup.out_eq' _
    refine ⟨c, fun p => ?_⟩
    rw [← UA.comm, ← hc, ← mul_smul, mul_inv_cancel_left]
  choose γ hγ using sc
  have hom : ∀ (c : ℂ) (u v : Fin 2 → ℂ), om2 u (c • v) = c * om2 u v := fun c u v => by simp only [om2, Pi.smul_apply, smul_eq_mul]; ring
  let QQ : V → V → ℂ := fun p y => ∏ q : Q, om2 (L y) (pt p q)
  let χ : N → ℂ := fun n => ∏ q : Q, δ n * γ n q
  have hQ : ∀ (n : N) (p y : V), QQ p (n • y) = χ n * QQ p y := fun n p y => by
    have e1 : ∀ q : Q, om2 (L (n • y)) (pt p q) = (δ n * γ n q) * om2 (L y) (pt p (n⁻¹ • q)) := fun q => by
      have e2 : q.out • p = n • ((n⁻¹ * q.out) • p) := by rw [mul_smul, smul_inv_smul]
      change om2 (L (n • y)) (L (q.out • p)) = _
      rw [e2, hδ, hγ, map_smul, hom, mul_assoc]
    change ∏ q : Q, om2 (L (n • y)) (pt p q) = _
    rw [Finset.prod_congr rfl fun q _ => e1 q, Finset.prod_mul_distrib]
    congr 1
    exact Fintype.prod_equiv (MulAction.toPerm (n⁻¹ : N)) _ _ fun q => rfl
  obtain ⟨q, hq, eq⟩ := toL L hh
  obtain ⟨D', q', eD, hq', e'⟩ := div_all hq (y0 := L s) (by rw [← eq]; exact hs) (pt p0) (Finset.univ : Finset Q) (fun i _ => ⟨L0 (sm0 _ p00), by
      change eval (L (i.out • p0)) q = 0
      rw [← eq, iv_eq h, hp0]⟩) fun i _ j _ hij h0 => hij (by
    obtain ⟨c, hc⟩ := om2_zero (L0 (sm0 _ p00)) h0
    have h3 : i.out • p0 = c • j.out • p0 := L.injective ((show L (i.out • p0) = c • L (j.out • p0) from hc).trans (LinearEquiv.map_smul L c _).symm)
    have h4 : (j.out)⁻¹ * i.out ∈ Scl N V := free _ ⟨c, by rw [mul_smul, h3, UA.comm, inv_smul_smul]⟩
    have h5 := QuotientGroup.eq.2 h4
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h5
    exact h5.symm)
  let P : V → ℂ := fun y => eval (L y) q'
  have hP : ∀ y, h y = P y * QQ p0 y := fun y => by rw [eq, e']
  have pP : PolF D' P := PolF.mk' hq' L.toLinearMap
  let qq : V → Po 2 := fun p => ∏ i : Q, (C (pt p i 1) * X 0 - C (pt p i 0) * X 1)
  have qe : ∀ p u, eval u (qq p) = ∏ i : Q, om2 u (pt p i) := fun p u => by
    change eval u (∏ i : Q, (C (pt p i 1) * X 0 - C (pt p i 0) * X 1)) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [om2]; ring
  have qhom : ∀ p, (qq p).IsHomogeneous (Fintype.card Q) := fun p => by
    have h1 := IsHomogeneous.prod (Finset.univ : Finset Q) (fun i => (C (pt p i 1) * X 0 - C (pt p i 0) * X 1 : Po 2)) (fun _ => 1) fun i _ => by
      have a := (isHomogeneous_C (Fin 2) (pt p i 1)).mul (isHomogeneous_X ℂ (0 : Fin 2))
      have b := (isHomogeneous_C (Fin 2) (pt p i 0)).mul (isHomogeneous_X ℂ (1 : Fin 2))
      rw [zero_add] at a b
      exact a.sub b
    simpa using h1
  have hPn : ∀ (n : N) y, P (n • y) * χ n = P y := fun n y => by
    obtain ⟨r, -, er⟩ := toL L (pP.comp (lin (E := V) n).toLinearMap)
    have h1 : (r * C (χ n) - q') * qq p0 = 0 := by
      refine MvPolynomial.funext fun u => ?_
      obtain ⟨y, rfl⟩ := L.surjective u
      rw [map_mul, map_sub, map_mul, eval_C, qe, map_zero, ← er]
      have h3 : P (n • y) * (χ n * QQ p0 y) = P y * QQ p0 y := by rw [← hQ, ← hP, ← hP, iv_eq h]
      change (P (n • y) * χ n - P y) * QQ p0 y = 0
      linear_combination h3
    have h4 : qq p0 ≠ 0 := fun h0 => hs (by
      rw [hP]; change _ * ∏ q : Q, om2 (L s) (pt p0 q) = 0
      rw [← qe, h0, map_zero, mul_zero])
    have h5 := (mul_eq_zero.1 h1).resolve_right h4
    have h6 := congrArg (eval (L y)) h5
    rw [map_sub, map_mul, eval_C, map_zero, ← er] at h6
    exact sub_eq_zero.1 h6
  have out1 : ∃ c : ℂ, ∀ y : V, ((QuotientGroup.mk 1 : Q)).out • y = c • y := by
    have h1 : (1 : N)⁻¹ * ((QuotientGroup.mk 1 : Q)).out ∈ Scl N V := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
    rw [inv_one, one_mul] at h1; exact h1
  have kinv : ∀ (n : N) y, P (n • y) * QQ s (n • y) = P y * QQ s y := fun n y => by rw [hQ, ← mul_assoc, hPn]
  refine ⟨fun y => P y * QQ s y, ?_, kinv, fun y ⟨n, c, hc, h3⟩ => ?_, fun y hy hn h0 => ?_⟩
  · have h1 := PolF.mk' (E := V) (hq'.mul (qhom s)) L.toLinearMap
    rw [show D' + Fintype.card Q = D from eD] at h1
    have e : (fun x : V => eval (L.toLinearMap x) (q' * qq s)) = fun y => P y * QQ s y := funext fun y => by
      change eval (L y) (q' * qq s) = _
      rw [map_mul, qe]
    rwa [e] at h1
  · have h4 : P y * QQ s y = P (n⁻¹ • y) * QQ s (n⁻¹ • y) := (kinv n⁻¹ y).symm
    have h5 : n⁻¹ • y = c⁻¹ • s := by rw [inv_smul_eq_iff, UA.comm, h3, smul_smul, inv_mul_cancel₀ hc, one_smul]
    change P y * QQ s y = 0
    rw [h4, h5]
    have h6 : QQ s (c⁻¹ • s) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk 1 : Q)) ?_
      obtain ⟨a, ha⟩ := out1
      change om2 (L (c⁻¹ • s)) (L (_ • s)) = 0
      rw [ha, map_smul, map_smul]; simp only [om2, Pi.smul_apply, smul_eq_mul]; ring
    rw [h6, mul_zero]
  · rcases mul_eq_zero.1 h0 with h3 | h3
    · exact hy (by rw [hP, h3, zero_mul])
    · obtain ⟨i, -, h4⟩ := Finset.prod_eq_zero_iff.1 h3
      obtain ⟨c, hc⟩ := om2_zero (L0 (sm0 _ s0)) h4
      have h5 : y = c • i.out • s := L.injective ((show L y = c • L (i.out • s) from hc).trans (LinearEquiv.map_smul L c _).symm)
      have c0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at h5
        obtain ⟨p, hp, e⟩ := id hh
        by_cases hD0 : D = 0
        ·
          have h7 := (hh.isF).hom 0 p0
          rw [hD0, pow_zero, one_mul, zero_smul] at h7
          exact hy (by rw [h5, h7, hp0])
        · exact hy (by rw [h5]; exact hh.isF.zero (by omega))
      exact hn ⟨i.out, c⁻¹, inv_ne_zero c0, by rw [h5, smul_smul, inv_mul_cancel₀ c0, one_smul]⟩

end fm

end Fr1Q

end

set_option autoImplicit false

set_option linter.all false

noncomputable section

namespace Fr1Q

open N3CANC N3LAT N3RATL N3REC N3LAST Fr1G3 Topology Set ContinuousMap

open scoped unitInterval

section lp

variable {N V : Type} [Group N] [Finite N] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction N V] [UA N V] {t : ℕ}

/-- the bad members of the pencil of `h` and `k` are finite in number (library `bad_fin`) -/
theorem bad_set {h k : V → ℂ} (hh : PolF (t + 2) h) (hk : PolF (t + 2) k) (nd : ∀ x, x ≠ 0 → fderiv ℂ h x ≠ 0) :
    {z : ℂ | ¬ ∀ x : V, x ≠ 0 → fderiv ℂ (fun x => h x + z * (k x - h x)) x ≠ 0}.Finite ∧ (∀ z : ℂ, PolF (t + 2) fun x => h x + z * (k x - h x)) ∧ PolF (t + 2) fun x => k x - h x := by
  obtain ⟨p, hp, ep⟩ := hh
  obtain ⟨q, hq, eq⟩ := hk
  have hF : ∀ (z : ℂ) x, h x + z * (k x - h x) = MvPolynomial.eval (crd V x) (p + MvPolynomial.C z * (q - p)) := fun z x => by rw [ep, eq]; simp
  refine ⟨?_, fun z => ⟨_, hp.add (by have := (MvPolynomial.isHomogeneous_C (Fin (Module.finrank ℂ V)) z).mul (hq.sub hp); rwa [zero_add] at this), hF z⟩, ⟨q - p, hq.sub hp, fun x => by change k x - h x = _; rw [ep, eq, map_sub]⟩⟩
  refine (bad_fin (t := t + 1) hp (hq.sub hp) ((nd_iff ep).1 nd)).subset fun z hz => ?_
  exact fun h1 => hz ((nd_iff (hF z)).2 h1)

set_option maxHeartbeats 1000000 in
/-- **The twist on a plane.** `N` acts faithfully on a plane, `h` is a good invariant form of degree `D` with a free orbit of zeros. Then the rotation of one orbit of special lines is given by an equivariant self-equivalence of the level that is the identity on the other special lines. -/
theorem twistV (h2 : Module.finrank ℂ V = 2) (hfa : ∀ n : N, (∀ y : V, n • y = y) → n = 1) {h : V → ℂ} [Iv N h] (hh : PolF (t + 2) h) (nd : ∀ x, x ≠ 0 → fderiv ℂ h x ≠ 0)
    {p0 : V} (p00 : p0 ≠ 0) (hp0 : h p0 = 0) (free : ∀ n : N, (∃ c : ℂ, n • p0 = c • p0) → n ∈ Scl N V)
    (z : N) (hz : ∀ x : V, z • x = Complex.exp (2 * Real.pi * Complex.I / ((t + 2 : ℕ) : ℂ)) • x) (s : Lv h) (hs : Mk (N := N) s) :
    ∃ T T' : C(Lv h, Lv h), EqD N T T' ∧ ∀ y, Mk (N := N) y → (SameN N s.1 y.1 → T y = z • y) ∧ (¬ SameN N s.1 y.1 → T y = y) := by
  classical
  have hne : ∀ y : Lv h, y.1 ≠ 0 := fun y => hh.isF.ne (by omega) (by rw [y.2]; exact one_pos)
  have hD' : ((t + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : t + 2 ≠ 0)
  obtain ⟨k, pk, kinv, k0, k1⟩ := move_zeros h2 hh p00 hp0 free (hne s) (by rw [s.2]; exact one_ne_zero)
  obtain ⟨bad, pF, pd⟩ := bad_set hh pk nd
  have iv : ∀ z : ℂ, Iv N fun x => h x + z * (k x - h x) := fun z => ⟨fun n x => by rw [iv_eq h, kinv]⟩
  have fin : {y : Lv h | Mk (N := N) y}.Finite := by
    refine (Set.finite_iUnion (fun n : {n : N // n ≠ 1} => fin_fix h2 hfa hh nd n.2)).subset fun y ⟨n, hn, h⟩ => mem_iUnion.2 ⟨⟨n, hn⟩, mem_Fx.2 ((Subgroup.zpowers_le).2 h)⟩
  let S : Finset V := fin.toFinset.image Subtype.val
  have mS : ∀ y ∈ S, h y = 1 ∧ y ≠ 0 := fun y hy => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy; exact ⟨w.2, hne w⟩
  have cov : ∀ w : V, w ≠ 0 → (∃ n : N, n ≠ 1 ∧ n • w = w) → ∃ y ∈ S, ∃ c : ℂ, w = c • y := fun w hw ⟨n, hn, hnw⟩ => by
    have h3 := fix_ne h2 hfa hh nd hn hw hnw
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (h w) (by omega : 0 < t + 2)
    have c0 : c ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hc; exact h3 hc.symm
    have h4 : h (c⁻¹ • w) = 1 := by rw [hh.isF.hom, ← hc, ← mul_pow, inv_mul_cancel₀ c0, one_pow]
    refine ⟨c⁻¹ • w, Finset.mem_image.2 ⟨⟨c⁻¹ • w, h4⟩, fin.mem_toFinset.2 ⟨n, hn, Subtype.ext ?_⟩, rfl⟩, c, by rw [smul_inv_smul₀ c0]⟩
    change n • c⁻¹ • w = c⁻¹ • w
    rw [UA.comm, hnw]
  have ev1 : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 1 → ∀ x : V, x ≠ 0 → fderiv ℂ (fun x => h x + z * (k x - h x)) x ≠ 0 := by
    have h3 : (({z : ℂ | ¬ ∀ x : V, x ≠ 0 → fderiv ℂ (fun x => h x + z * (k x - h x)) x ≠ 0} \ {1})ᶜ) ∈ 𝓝 (1 : ℂ) := (bad.subset diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [h3] with z hz hz1
    by_contra h4
    exact hz ⟨h4, hz1⟩
  have ev2 : ∀ᶠ z in 𝓝 (1 : ℂ), ∀ y ∈ S, k y ≠ 0 → ‖(h y + z * (k y - h y)) / k y - 1‖ < 1 := by
    refine (Filter.eventually_all_finset S).2 fun y hy => ?_
    by_cases h3 : k y = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd h3 h
    · have c1 : Continuous fun z : ℂ => ‖(h y + z * (k y - h y)) / k y - 1‖ := by fun_prop
      refine ((c1.tendsto 1).eventually_lt_const ?_).mono fun _ h _ => h
      rw [show (h y + 1 * (k y - h y)) / k y = 1 by rw [one_mul, add_sub_cancel, div_self h3], sub_self, norm_zero]; exact one_pos
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  let ρ : ℝ := ε / 2
  have hρ : 0 < ρ := by positivity
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  let zz : ℝ → ℂ := fun u => 1 + ρ * Complex.exp (-(2 * Real.pi * u) * Complex.I)
  have cz : Continuous zz := by fun_prop
  have zn : ∀ u, ‖zz u - 1‖ = ρ := fun u => by
    change ‖1 + ρ * Complex.exp (-(2 * Real.pi * u) * Complex.I) - 1‖ = ρ
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have : (-(2 * Real.pi * u) * Complex.I : ℂ) = ((-(2 * Real.pi * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
  have zd : ∀ u, dist (zz u) 1 < ε := fun u => by rw [dist_eq_norm, zn]; exact half_lt_self hε
  have z1 : ∀ u, zz u ≠ 1 := fun u h => by have := zn u; rw [h, sub_self, norm_zero] at this; exact hρ.ne this
  have zz01 : zz 1 = zz 0 := by
    change 1 + ρ * Complex.exp (-(2 * Real.pi * (1 : ℝ)) * Complex.I) = 1 + ρ * Complex.exp (-(2 * Real.pi * (0 : ℝ)) * Complex.I)
    have : (-(2 * Real.pi * (1 : ℝ)) * Complex.I : ℂ) = -(2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I]; simp
  let l : ℝ → V → ℂ := fun u y => if k y = 0 then 2 * Real.pi * Complex.I * u / ((t + 2 : ℕ) : ℂ) else
    (Complex.log ((h y + zz 0 * (k y - h y)) / k y) - Complex.log ((h y + zz u * (k y - h y)) / k y)) / ((t + 2 : ℕ) : ℂ)
  have sl : ∀ y ∈ S, k y ≠ 0 → ∀ u, (h y + zz u * (k y - h y)) / k y ∈ Complex.slitPlane := fun y hy h3 u => by
    have h4 := Complex.mem_slitPlane_of_norm_lt_one ((H (zd u)).2 y hy h3)
    rwa [add_sub_cancel] at h4
  have cl : ∀ y ∈ S, Continuous fun u => l u y := fun y hy => by
    by_cases h3 : k y = 0
    · have : (fun u => l u y) = fun u : ℝ => 2 * Real.pi * Complex.I * u / ((t + 2 : ℕ) : ℂ) := funext fun u => if_pos h3
      rw [this]; fun_prop
    · have : (fun u => l u y) = fun u : ℝ => (Complex.log ((h y + zz 0 * (k y - h y)) / k y) - Complex.log ((h y + zz u * (k y - h y)) / k y)) / ((t + 2 : ℕ) : ℂ) := funext fun u => if_neg h3
      rw [this]
      refine (continuous_const.sub (Continuous.clog ?_ fun u => sl y hy h3 u)).div_const _
      fun_prop
  have el : ∀ y ∈ S, ∀ u, Complex.exp ((t + 2 : ℕ) * l u y) * (h y + zz u * (k y - h y)) = h y + zz 0 * (k y - h y) := fun y hy u => by
    by_cases h3 : k y = 0
    · have e1 : l u y = 2 * Real.pi * Complex.I * u / ((t + 2 : ℕ) : ℂ) := if_pos h3
      rw [e1, mul_div_cancel₀ _ hD', h3]
      change Complex.exp (2 * Real.pi * Complex.I * u) * (h y + (1 + ρ * Complex.exp (-(2 * Real.pi * u) * Complex.I)) * (0 - h y)) = h y + (1 + ρ * Complex.exp (-(2 * Real.pi * (0 : ℝ)) * Complex.I)) * (0 - h y)
      have e2 : Complex.exp (2 * Real.pi * Complex.I * u) * Complex.exp (-(2 * Real.pi * u) * Complex.I) = 1 := by
        rw [← Complex.exp_add, show (2 * Real.pi * Complex.I * u + -(2 * Real.pi * u) * Complex.I : ℂ) = 0 by ring, Complex.exp_zero]
      have e3 : Complex.exp (-(2 * Real.pi * (0 : ℝ)) * Complex.I) = 1 := by simp
      rw [e3]
      linear_combination (-(ρ : ℂ) * h y) * e2
    · have e1 : l u y = (Complex.log ((h y + zz 0 * (k y - h y)) / k y) - Complex.log ((h y + zz u * (k y - h y)) / k y)) / ((t + 2 : ℕ) : ℂ) := if_neg h3
      have a0 := Complex.slitPlane_ne_zero (sl y hy h3 0)
      have a1 := Complex.slitPlane_ne_zero (sl y hy h3 u)
      rw [e1, mul_div_cancel₀ _ hD', Complex.exp_sub, Complex.exp_log a0, Complex.exp_log a1]
      have a2 : h y + zz u * (k y - h y) ≠ 0 := fun h => a1 (by rw [h, zero_div])
      rw [div_div_div_cancel_right₀ h3, div_mul_cancel₀ _ a2]
  obtain ⟨K, K', hK, hKw⟩ := track h2 hfa pF pd cz (fun u => (H (zd u)).1 (z1 u)) S cov l cl el 0 1
  have close : ∀ a : ℂ, a = zz 0 → ∀ (K : C(Lv fun x => h x + zz 0 * (k x - h x), Lv fun x => h x + a * (k x - h x))) (K' : C(Lv fun x => h x + a * (k x - h x), Lv fun x => h x + zz 0 * (k x - h x))), EqD N K K' →
      (∀ w, Mk (N := N) w → ∀ y ∈ S, ∀ c : ℂ, w.1 = c • y → (K w).1 = Complex.exp (l 1 y - l 0 y) • w.1) →
      ∃ (R R' : C(Lv fun x => h x + zz 0 * (k x - h x), Lv fun x => h x + zz 0 * (k x - h x))), EqD N R R' ∧ ∀ w, Mk (N := N) w → ∀ y ∈ S, ∀ c : ℂ, w.1 = c • y → (R w).1 = Complex.exp (l 1 y - l 0 y) • w.1 := by
    rintro _ rfl K K' a b; exact ⟨K, K', a, b⟩
  obtain ⟨R, R', hR, hRw⟩ := close _ zz01 K K' hK hKw
  have nd0 := (H (zd 0)).1 (z1 0)
  have E : GEquiv N (Lv h) (Lv fun x => h x + zz 0 * (k x - h x)) :=
    ((lv_om hh.isF (by omega)).trans (om_same (t := t + 1) hh (pF (zz 0)) nd nd0)).trans (lv_om (pF (zz 0)).isF (by omega)).symm
  obtain ⟨Ψ, Ψ', q1, q2, q3, q4⟩ := E
  have T2 : T2Space (Lv h) := inferInstanceAs (T2Space {x : V // h x = 1})
  have hE : EqD N Ψ Ψ' := ⟨q1, q2, q3, q4⟩
  refine ⟨Ψ'.comp (R.comp Ψ), (Ψ'.comp R').comp Ψ, (hE.trans hR).trans hE.symm, fun y hy => ?_⟩
  obtain ⟨n, hn, hny⟩ := id hy
  have r1 : Ψ' (Ψ y) = y := still q3 n (fin_fix h2 hfa hh nd hn) y hny
  have m1 : n • Ψ y = Ψ y := by rw [← q1, hny]
  obtain ⟨a, ha⟩ := on_line h2 hfa hn (hne y) (congrArg Subtype.val hny) (congrArg Subtype.val m1)
  have yS : y.1 ∈ S := Finset.mem_image.2 ⟨y, fin.mem_toFinset.2 hy, rfl⟩
  have e1 := hRw (Ψ y) ⟨n, hn, m1⟩ y.1 yS a ha
  constructor
  · intro hsy
    have e2 : l 1 y.1 - l 0 y.1 = 2 * Real.pi * Complex.I / ((t + 2 : ℕ) : ℂ) := by
      have a1 : l 1 y.1 = 2 * Real.pi * Complex.I * (1 : ℝ) / ((t + 2 : ℕ) : ℂ) := if_pos (k0 _ hsy)
      have a0 : l 0 y.1 = 2 * Real.pi * Complex.I * (0 : ℝ) / ((t + 2 : ℕ) : ℂ) := if_pos (k0 _ hsy)
      rw [a1, a0]; push_cast; ring
    rw [e2, ← hz] at e1
    have e3 : R (Ψ y) = z • Ψ y := Subtype.ext e1
    change Ψ' (R (Ψ y)) = _
    rw [e3, q2, r1]
  · intro hsy
    have h3 : k y.1 ≠ 0 := k1 _ (by rw [y.2]; exact one_ne_zero) hsy
    have e2 : l 1 y.1 - l 0 y.1 = 0 := by
      have a1 : l 1 y.1 = (Complex.log ((h y.1 + zz 0 * (k y.1 - h y.1)) / k y.1) - Complex.log ((h y.1 + zz 1 * (k y.1 - h y.1)) / k y.1)) / ((t + 2 : ℕ) : ℂ) := if_neg h3
      have a0 : l 0 y.1 = (Complex.log ((h y.1 + zz 0 * (k y.1 - h y.1)) / k y.1) - Complex.log ((h y.1 + zz 0 * (k y.1 - h y.1)) / k y.1)) / ((t + 2 : ℕ) : ℂ) := if_neg h3
      rw [a1, a0, zz01, sub_self]
    rw [e2, Complex.exp_zero, one_smul] at e1
    have e3 : R (Ψ y) = Ψ y := Subtype.ext e1
    change Ψ' (R (Ψ y)) = _
    rw [e3, r1]

end lp

end Fr1Q

end

set_option autoImplicit false

set_option linter.all false

noncomputable section

namespace Fr1Q

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor Topology Set N3REC N3RATL N3CANC N3LAT AbstractSimplicialComplex Fr1G3

open scoped ContinuousMap MonoidAlgebra

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section tw

variable {G : Type} [Group G] [Finite G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E] [UA G E]

theorem lvH_sm {H : Subgroup G} {f : E → ℂ} [Iv G f] (n : Nq H) (x : Fx H (Lv f)) : lvH (f := f) H (n • x) = n • lvH (f := f) H x := by
  induction n using QuotientGroup.induction_on with
  | _ n => exact Subtype.ext (Subtype.ext rfl)

theorem lvH_sm' {H : Subgroup G} {f : E → ℂ} [Iv G f] (n : Nq H) (x : Lv (rs H f)) : (lvH (f := f) H).symm (n • x) = n • (lvH (f := f) H).symm x :=
  (lvH (f := f) H).injective (by rw [lvH_sm, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])

/-- **Step (1) of Lemma 7.2 of the row ODDPLANES**: at a fixed plane with a free orbit of zeros each special line has a twist -/
theorem twist_plane {t : ℕ} {f : E → ℂ} [Iv G f] (hf : PolF (t + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) {H : Subgroup G} (hcl : Closed E H) (h2 : dm E H = 2) (hfr : FreeZero f H)
    (z : G) (hz : ∀ x : E, z • x = Complex.exp (2 * Real.pi * Complex.I / ((t + 2 : ℕ) : ℂ)) • x) (hzc : ∀ g : G, z * g = g * z) (s : Fx H (Lv f)) (hs : Mk (N := Nq H) s) :
    TwistAt f H (Complex.exp (2 * Real.pi * Complex.I / ((t + 2 : ℕ) : ℂ))) s := by
  classical
  let e := lvH (f := f) H
  have hfa : ∀ n : Nq H, (∀ y : EH E H, n • y = y) → n = 1 := fun n h => by
    by_contra hn
    have hK : Subgroup.zpowers n ≠ ⊥ := fun h => hn (Subgroup.zpowers_eq_bot.1 h)
    have h6 : EH E H ≤ EH E (ovr H (Subgroup.zpowers n)) := fun x hx => (mem_ovr H hK x).2 ⟨hx, mem_Fx.2 ((Subgroup.zpowers_le).2 (show n • (⟨x, hx⟩ : Fx H E) = ⟨x, hx⟩ from
      Subtype.ext (congrArg (fun y : EH E H => y.1) (h ⟨x, hx⟩))))⟩
    exact absurd (Submodule.finrank_mono h6) (not_le.2 (hcl _ (ovr_lt H hK)))
  obtain ⟨p0, hp, p00, hp0, free⟩ := hfr
  let qz : Nq H := QuotientGroup.mk ⟨z, by rw [Subgroup.mem_normalizer_iff]; intro h; rw [hzc, mul_inv_cancel_right]⟩
  have ms : ∀ y : Fx H (Lv f), Mk (N := Nq H) y → Mk (N := Nq H) (e y) := fun y ⟨n, hn, h⟩ => ⟨n, hn, by rw [← lvH_sm, h]⟩
  obtain ⟨T, T', hT, hw⟩ := twistV (N := Nq H) (V := EH E H) (h := rs H f) h2 hfa (rs_pol H hf) (rs_nd H hf.isF nd) (p0 := ⟨p0, hp⟩) (fun h => p00 (congrArg Subtype.val h)) hp0 (fun n ⟨c, hc⟩ => by
      induction n using QuotientGroup.induction_on with
      | _ k =>
        obtain ⟨a, ha⟩ := free k.1 k.2 ⟨c, congrArg Subtype.val hc⟩
        exact ⟨a, fun y => Subtype.ext (ha y.1 y.2)⟩) qz (fun x => Subtype.ext (hz x.1)) (e s) (ms s hs)
  obtain ⟨eT, heT⟩ := hT.he
  refine ⟨⟨fun y => e.symm (T (e y)), by fun_prop⟩, fun n y => ?_, ⟨(e.toHomotopyEquiv.trans eT).trans e.symm.toHomotopyEquiv, ?_⟩, fun y hy => ?_⟩
  · change e.symm (T (e (n • y))) = n • e.symm (T (e y))
    rw [lvH_sm, hT.1, lvH_sm']
  · refine ContinuousMap.ext fun y => ?_
    change e.symm (eT.toFun (e y)) = e.symm (T (e y)); rw [heT]
  · have hsame : SameO H s.1.1 y.1.1 ↔ SameN (Nq H) (e s).1 (e y).1 := by
      constructor
      · rintro ⟨g, hg, c, hc, h⟩; exact ⟨QuotientGroup.mk ⟨g, hg⟩, c, hc, Subtype.ext h⟩
      · rintro ⟨n, c, hc, h⟩
        induction n using QuotientGroup.induction_on with
        | _ k => exact ⟨k.1, k.2, c, hc, congrArg Subtype.val h⟩
    obtain ⟨w1, w2⟩ := hw (e y) (ms y hy)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change (e.symm (T (e y))).1.1 = _
      rw [w1 (hsame.1 h)]
      exact hz y.1.1
    · change e.symm (T (e y)) = y
      rw [w2 (fun h' => h (hsame.2 h')), e.symm_apply_apply]

end tw

/-- **MILROTPLANE, odd `m ≥ 3`**: at each fixed plane the fixed complex and the plane part of the level `{f = 1}` are `N(H)/H`-homotopy equivalent. A named hypothesis here. -/
def MILROTPLANE : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → Odd m →
  ∀ (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (_ : IsFull A) [GInv (GD χ m) (KA A)] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
    (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ (f : E → ℂ) [Iv (GD χ m) f], PolF (m * χ.order + 2) f → (∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) →
      ∀ H : Subgroup (GD χ m), Cl H → ds H = 2 → GEquiv (Nq H) (Fx H (Xc A)) (Fx H (Lv f))

/-- **ODDPLANES from MILROTPLANE.** -/
theorem oddplanes_of_milrot (h1 : MILROTPLANE) : ODDPLANES := by
  intro B W _ _ _ _ M cs hI χ m hm ho A hA _ E _ _ _ _ _ L hL f _ hf nd H hcl hd hO
  classical
  have e : ∀ H : Subgroup (GD χ m), dm E H = ds H := dm_eq hL
  have cl : Closed E H := fun J hJ => by rw [e, e]; exact hcl J hJ
  have hd' : dm E H = 2 := (e H).trans hd
  have ez : (Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ))) = sc χ m 1 := by
    unfold sc; congr 1; push_cast; ring
  have h1' : (1 : ℕ) < dg χ m := by unfold dg; omega
  have v1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod (dg χ m)))).val = 1 := by
    change (1 : ZMod (dg χ m)).val = 1
    have : Fact (1 < dg χ m) := ⟨h1'⟩
    exact ZMod.val_one _
  let z : GD χ m := (1, (Multiplicative.ofAdd (1 : ZMod (dg χ m)))⁻¹)
  have hz : ∀ x : E, z • x = Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ)) • x := fun x => by
    rw [ez]
    have h3 : z = ((1, Multiplicative.ofAdd (1 : ZMod (dg χ m))) : GD χ m)⁻¹ := by ext <;> simp [z]
    rw [h3, inv_smul_eq_iff, UA.comm, hL.z, v1, smul_inv_smul₀ (sc_ne _)]
  have hzc : ∀ g : GD χ m, z * g = g * z := fun g => Prod.ext (by change 1 * g.1 = g.1 * 1; rw [one_mul, mul_one]) (mul_comm _ _)
  exact plane_st (cpf_recD hL A hA hI hm) cl hd' hf nd z (Complex.isPrimitiveRoot_exp (m * χ.order + 2) (by omega)) hz hzc (h1 B W M cs hI χ m hm ho A hA E L hL f hf nd H hcl hd)
    (hO.imp (fun h => twist_plane hf nd cl hd' h z hz hzc) id)

end Fr1Q

end
