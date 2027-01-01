/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BasicPair
public import Library.MilnorTools.NegativeSimpleNotPos

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Transfer of the star property between two charts

HAND PROOF. The result (`unitProof_STB`): under the named earlier statements, which are its hypotheses, the star property for a simplicial cone in the closed
chamber implies the star property for a chart.

(1) `face_of_summands`: let `D` be the closed cone on which each root has one sign (`common_side`), and let `T` be a cone in `D` that contains both summands
whenever it contains a sum of two elements of `D`. Then `T` is a face. Take `u`, the sum of the rays of `T`. A root that is 0 at `u` is 0 at all rays.
Conversely let `x ∈ D` be 0 at all roots that are 0 at `u`. For small `t > 0`, `u - t x` is in `D`, and `u = t x + (u - t x)`, so `x ∈ T`.

(2) `cell_smallest`, `new_iff`: the smallest cone at a point is its cell, so the two descriptions of the new points agree.

(3) `selected_iff`: the rays that the chart selects, pulled back by the frame element `h`, span exactly the points of the chart cone in the closed chamber. The
coefficients of the other rays are 0.

(4) `new_sets`, `transfer`: so the two sets of new points are equal. Apply the star property to the rays that were pulled back, and translate the walls back
(`selected_wall`).

FIDELITY. Support file: it states no printed result of a paper.
-/

namespace STR

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `v` is in the cone of the vectors `λ_b`, `b ∈ S`. -/
def InCone (Q : CoxFactor) (S : Finset (Q.B →₀ ℝ)) (v : Q.B →₀ ℝ) : Prop :=
  ∃ t : (Q.B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ t b) ∧ v = ∑ b ∈ S, t b • lam Q b

/-- `T = S(v)`: the label set of the smallest cone of the fan that contains `v`. -/
def IsS (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (v : Q.B →₀ ℝ) : Prop :=
  T ∈ gammaC Q.chi ∧ InCone Q T v ∧ ∀ S ∈ gammaC Q.chi, InCone Q S v → T ⊆ S

/-- `v` is NEW: no root of `N(q)` is orthogonal to all `λ_b`, `b ∈ S(v)`. -/
def NewV (Q : CoxFactor) (q v : Q.B →₀ ℝ) : Prop :=
  ∃ T, IsS Q T v ∧ ∀ g ∈ HXU06.Nq Q q, ¬ ∀ b ∈ T, bf Q g (lam Q b) = 0

/-- `v` is REALISED: the roots of `Φ_G` orthogonal to `v` are orthogonal to all `λ_b`, `b ∈ S(v)`. -/
def RealV (Q : CoxFactor) (q v : Q.B →₀ ℝ) : Prop :=
  ∃ T, IsS Q T v ∧ ∀ g ∈ RSD.PhiG Q q, bf Q g v = 0 → ∀ b ∈ T, bf Q g (lam Q b) = 0

/-- The cone of the vectors `r_1, ..., r_n`. -/
def ConeR (Q : CoxFactor) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ) :=
  {v | ∃ t : Fin n → ℝ, (∀ k, 0 ≤ t k) ∧ v = ∑ k, t k • r k}

/-- `A` is a face of `D_q`: the points of `D_q` that are orthogonal to the roots of `Φ_G` orthogonal to one point `u` of `D_q`. -/
def IsFaceDq (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (A : Set (Q.B →₀ ℝ)) : Prop :=
  ∃ u ∈ RSD.Dq Q F q, A = {x | x ∈ RSD.Dq Q F q ∧ ∀ g ∈ RSD.PhiG Q q, bf Q g u = 0 → bf Q g x = 0}

/-- The cone of `r_1, ..., r_n` is a CHART CONE for `w`, with the rays `r_k`: there is a face `A` of `D_q` with `w A = -A`, the cone is `{v ∈ A : w v = -v}` and it
lies in `C_0`; the `r_k` are linearly independent. -/
def ChartCone (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) : Prop :=
  LinearIndependent ℝ r ∧ ConeR Q n r ⊆ FRC.C0v Q F ∧
    ∃ A, IsFaceDq Q F q A ∧ (∀ x, x ∈ A ↔ -grp Q w x ∈ A) ∧ ConeR Q n r = {v | v ∈ A ∧ grp Q w v = -v}

/-- The set of the new points of the cone of the `r_k` (as functions, where the topology is). -/
def NewK (Q : CoxFactor) (q : Q.B →₀ ℝ) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) : Set (Q.B → ℝ) :=
  {y | ∃ v : Q.B →₀ ℝ, ⇑v = y ∧ v ∈ ConeR Q n r ∧ NewV Q q v}

/-- The connected component of the new points of the cone that contains `v0`. -/
def Xc (Q : CoxFactor) (q : Q.B →₀ ℝ) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) (v0 : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {v | ⇑v ∈ connectedComponentIn (NewK Q q n r) ⇑v0}

/-- The wall `t_k = 0` of the cone: the points with coefficient `0` at `r_k`. -/
def WallR (Q : CoxFactor) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) (k : Fin n) : Set (Q.B →₀ ℝ) :=
  {v | ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧ t k = 0 ∧ v = ∑ i, t i • r i}

/-- The setting of STAR: `q_J = 0`, `N(q)` not empty, `w` elliptic, a chart cone with its rays, and a point `v0` of it that is new and realised. -/
def Setting (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) (v0 : Q.B →₀ ℝ) : Prop :=
  FRC.QJ0 Q F q ∧ (HXU06.Nq Q q).Nonempty ∧ FRC.Ell Q q w ∧ ChartCone Q F q w n r ∧ v0 ∈ ConeR Q n r ∧ NewV Q q v0 ∧ RealV Q q v0

/-- STAR at the factor `Q`: if the component `X` of `v0` meets the wall `t_k = 0` for every `k ∈ Z`, then `X` has a point on all these walls. -/
def StarAt (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) (v0 : Q.B →₀ ℝ), Setting Q F q w n r v0 →
    ∀ Z : Set (Fin n), (∀ k ∈ Z, ∃ v ∈ Xc Q q n r v0, v ∈ WallR Q n r k) → ∃ p ∈ Xc Q q n r v0, ∀ k ∈ Z, p ∈ WallR Q n r k

end STR

namespace STB

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def UNIT_STB : Prop := RSD.RSD_2 → FRC.FRC_A → FRC.FRC_B → CHT.CHT_B → CHT.CHT_C → CHT.CHT_S → ∀ Q : CoxFactor, STR.StarAt Q → CHT.StarAt Q

end STB

namespace HXSTBAux

open F1 F16 F18 HXRF RSIDE HXU06

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open F16.Glue FRC RSD CHT

open scoped BigOperators

variable (Q : CoxFactor)

local notation "V" => Q.B →₀ ℝ

private theorem form_move (s : Q.G) (a x : V) :
    bf Q (grp Q s⁻¹ a) x = bf Q a (grp Q s x) := by
  have e := geometricForm_geometricRepresentation Q.cs s (grp Q s⁻¹ a) x
  change bf Q (grp Q s (grp Q s⁻¹ a)) (grp Q s x) = _ at e
  rw [grp_inv_apply] at e
  exact e.symm

private theorem inv_fix {s : Q.G} {x : V} (h : grp Q s x = x) : grp Q s⁻¹ x = x := by
  calc
    _ = grp Q s⁻¹ (grp Q s x) := congrArg _ h.symm
    _ = x := geometricRepresentation_inv_apply_apply Q.cs _ _

private theorem phi_transport {s : Q.G} {q r : V} (hs : grp Q s q = q)
    (hr : r ∈ RSD.PhiG Q q) : grp Q s r ∈ RSD.PhiG Q q := by
  refine ⟨geometricRepresentation_mem_roots Q.cs s hr.1, ?_⟩
  simpa only [inv_inv, inv_fix Q hs] using (form_move Q s⁻¹ r q).trans
    (show bf Q r (grp Q s⁻¹ q) = 0 by rw [inv_fix Q hs]; exact hr.2)

private theorem ell_conj {q : V} {w s : Q.G} (hw : FRC.Ell Q q w)
    (hs : grp Q s q = q) : FRC.Ell Q q (s⁻¹ * w * s) := by
  intro x
  have conj : grp Q (s⁻¹ * w * s) x = x ↔ grp Q w (grp Q s x) = grp Q s x := by
    rw [mul_assoc, U09b2Aux.group_mul, U09b2Aux.group_mul]
    constructor
    · intro e
      simpa only [grp_inv_apply] using congrArg (grp Q s) e
    · intro e
      rw [e]; exact geometricRepresentation_inv_apply_apply Q.cs _ _
  rw [conj, hw]
  constructor
  · intro H r hr
    have h := H _ (phi_transport Q hs hr)
    rw [← form_move] at h
    simpa only [show grp Q s⁻¹ (grp Q s r) = r from geometricRepresentation_inv_apply_apply Q.cs _ _] using h
  · intro H r hr
    rw [← form_move]
    exact H _ (phi_transport Q (inv_fix Q hs) hr)

private theorem conj_neg (g h : Q.G) (x : V) :
    grp Q (h⁻¹ * g * h) x = -x ↔ InE Q g (grp Q h x) := by
  unfold InE
  rw [mul_assoc, U09b2Aux.group_mul, U09b2Aux.group_mul]
  constructor
  · intro e
    simpa only [grp_inv_apply, map_neg] using congrArg (grp Q h) e
  · intro e
    rw [e, map_neg]
    exact congrArg Neg.neg (geometricRepresentation_inv_apply_apply Q.cs _ _)

private theorem negative_root {q g : V} (hg : g ∈ PhiG Q q) : -g ∈ PhiG Q q := by
  refine ⟨(F8.neg_mem_roots_iff Q.cs _).2 hg.1,?_⟩
  simpa only [bf,map_neg,LinearMap.neg_apply,neg_eq_zero] using hg.2

private theorem common_side (F : Refl) (one : RSD_2) {q : V} (hq : QJ0 Q F q) {g : V} (hg : g ∈ PhiG Q q) :
    (∀ z ∈ Dq Q F q, 0 ≤ bf Q g z) ∨ (∀ z ∈ Dq Q F q, bf Q g z ≤ 0) := by
  obtain ⟨⟨y,_,hreg,he⟩,_⟩ := one Q F q hq
  rcases lt_or_gt_of_ne (hreg g hg) with hn|hp
  · right
    intro z hz
    rw [he] at hz
    have hneg : 0 < bf Q (-g) y := by simpa [bf] using (neg_pos.mpr hn)
    have h := hz.2 (-g) (negative_root Q hg) hneg
    simpa [bf] using h
  · exact Or.inl (fun z hz => (he ▸ hz).2 g hg hp)

private theorem perturb {x v : V} : ∃ t : ℝ, 0 < t ∧
    ∀ g ∈ roots Q.cs, 0 < bf Q g x → 0 < bf Q g (x + t • v) := by
  have h : ∀ᶠ t : ℝ in nhds 0, ∀ g ∈ roots Q.cs,
      0 < bf Q g x → 0 < bf Q g x + t * bf Q g v := by
    apply (Filter.eventually_all_finite (F70.Ncp.roots_finite Q.cs)).mpr
    intro g _
    by_cases hp : 0 < bf Q g x
    · have hc : Continuous (fun t : ℝ => bf Q g x + t * bf Q g v) := by fun_prop
      have he : ∀ᶠ t : ℝ in nhds 0, 0 < bf Q g x + t * bf Q g v :=
        (isOpen_lt continuous_const hc).mem_nhds
        (show (0 : ℝ) < bf Q g x + 0 * bf Q g v by simpa using hp)
      exact he.mono (fun _ ht _ => ht)
    · exact Filter.Eventually.of_forall (fun _ H => (hp H).elim)
  have h' := h.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨t, ht, hp⟩ := (h'.and (show ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
    0 < t from self_mem_nhdsWithin)).exists
  exact ⟨t, hp, by simpa [bf] using ht⟩

open STR

private theorem generator_mem {n : ℕ} (u : Fin n → V) (i : Fin n) :
    u i ∈ ConeR Q n u := by
  classical
  exact ⟨fun j => if j = i then 1 else 0, fun j => by by_cases e : j = i <;> simp [e], by simp⟩

private theorem face_of_summands (one : RSD_2) {F : Refl} {q : V} (hq : QJ0 Q F q)
    {n : ℕ} (r : Fin n → V) (inside : ConeR Q n r ⊆ Dq Q F q)
    (summand : ∀ x ∈ Dq Q F q, ∀ y ∈ Dq Q F q, x + y ∈ ConeR Q n r → x ∈ ConeR Q n r) :
    IsFaceDq Q F q (ConeR Q n r) := by
  classical
  let u := ∑ i, r i
  have hu : u ∈ ConeR Q n r := ⟨fun _ => 1, fun _ => zero_le_one, by simp [u]⟩
  have hd := inside hu
  refine ⟨u, hd, Set.ext fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨inside hx, fun g hg hzero => ?_⟩
    have hz : ∑ i, bf Q g (r i) = 0 := by simpa [u, bf] using hzero
    have hri : ∀ i, r i ∈ Dq Q F q := fun i => inside (generator_mem Q r i)
    have hall : ∀ i, bf Q g (r i) = 0 := by
      rcases common_side Q F one hq hg with hp | hn
      · intro i
        have hle := Finset.single_le_sum (f := fun j => bf Q g (r j))
          (fun j _ => hp _ (hri j)) (Finset.mem_univ i)
        linarith [hp _ (hri i)]
      · intro i
        have hle := Finset.single_le_sum (f := fun j => -(bf Q g (r j)))
          (fun j _ => neg_nonneg.mpr (hn _ (hri j))) (Finset.mem_univ i)
        rw [Finset.sum_neg_distrib, hz, neg_zero] at hle
        linarith [hn _ (hri i)]
    obtain ⟨a, _, rfl⟩ := hx
    change (F16.CoxeterMatrix.geometricForm Q.M g) _ = 0
    simp only [map_sum, map_smul, smul_eq_mul]
    simpa [bf] using Finset.sum_eq_zero (s := Finset.univ)
      (f := fun i => a i * bf Q g (r i)) (fun i _ => by rw [hall, mul_zero])
  · rintro ⟨hx, hface⟩
    obtain ⟨⟨z, _, _, desc⟩, _⟩ := one Q F q hq
    have hxu := hx
    rw [desc] at hxu
    have hdu := hd
    rw [desc] at hdu
    obtain ⟨t, ht, hpert⟩ := perturb Q (x := u) (v := -x)
    have htx : t • x ∈ Dq Q F q := by
      rw [desc]
      refine ⟨Submodule.smul_mem _ _ hxu.1, fun g hg hp => ?_⟩
      simpa [bf] using mul_nonneg ht.le (hxu.2 g hg hp)
    have hrem : u + t • (-x) ∈ Dq Q F q := by
      rw [desc]
      refine ⟨Submodule.add_mem _ hdu.1 (Submodule.smul_mem _ _ (Submodule.neg_mem _ hxu.1)), ?_⟩
      intro g hg hp
      rcases (hdu.2 g hg hp).eq_or_lt with hz | hpos
      · have hxg := hface g hg hz.symm
        have hu0 := hz.symm
        simp only [bf] at hu0 hxg
        simp [bf, hu0, hxg]
      · exact (hpert g hg.1 hpos).le
    have he : t • x + (u + t • (-x)) = u := by rw [smul_neg]; abel
    obtain ⟨a, ha, hsum⟩ := summand _ htx _ hrem (by rw [he]; exact hu)
    refine ⟨fun i => t⁻¹ * a i, fun i => mul_nonneg (inv_nonneg.mpr ht.le) (ha i), ?_⟩
    calc
      x = t⁻¹ • (t • x) := by rw [inv_smul_smul₀ ht.ne']
      _ = _ := by rw [hsum, Finset.smul_sum]; simp only [mul_smul]

private theorem cell_smallest (fa : FRC_A) {F : Refl} {v : V} (hv : v ∈ C0v Q F)
    {T : Finset V} (hc : Cell Q F T v) : IsS Q T v := by
  obtain ⟨t, ht, he⟩ := hc.2
  exact ⟨hc.1.1, ⟨t, fun a ha => (ht a ha).le, he⟩, (((fa Q F).1 v hv).2 T hc).2⟩

private theorem new_iff (fa : FRC_A) {F : Refl} {q v : V} (hv : v ∈ C0v Q F) :
    NewV Q q v ↔ ∀ T, Cell Q F T v → REA.NewT Q q T := by
  constructor
  · rintro ⟨S, hS, hn⟩ T hT
    have ht := cell_smallest Q fa hv hT
    have eq := Finset.Subset.antisymm (hS.2.2 T ht.1 ht.2.1) (ht.2.2 S hS.1 hS.2.1)
    subst S
    exact hn
  · intro h
    obtain ⟨T, ht, _⟩ := ((fa Q F).1 v hv).1
    exact ⟨T, cell_smallest Q fa hv ht, h T ht⟩

private theorem coord_unique {k : ℕ} {u : Fin k → V} (ind : LinearIndependent ℝ u)
    {a b : Fin k → ℝ} (e : ∑ i, a i • u i = ∑ i, b i • u i) : a = b := by
  have hz : ∑ i, (a i - b i) • u i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, e, sub_self]
  exact funext fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ind _ hz i)

private noncomputable def extendCoeff {k n : ℕ} (f : Fin n → Fin k) (a : Fin n → ℝ)
    (i : Fin k) : ℝ := ∑ j, if f j = i then a j else 0

private theorem extend_at {k n : ℕ} {f : Fin n → Fin k} (hf : Function.Injective f)
    (a : Fin n → ℝ) (j : Fin n) : extendCoeff f a (f j) = a j := by
  classical
  simp [extendCoeff, hf.eq_iff]

private theorem extend_off {k n : ℕ} {f : Fin n → Fin k} {i : Fin k}
    (hi : i ∉ Set.range f) (a : Fin n → ℝ) : extendCoeff f a i = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  exact ite_eq_right (fun eq => hi ⟨j, eq⟩)

private theorem extend_nonneg {k n : ℕ} (f : Fin n → Fin k) {a : Fin n → ℝ}
    (ha : ∀ j, 0 ≤ a j) (i : Fin k) : 0 ≤ extendCoeff f a i := by
  exact Finset.sum_nonneg fun j _ => by split <;> simp [ha]

private theorem extend_sum {k n : ℕ} (f : Fin n → Fin k) (u : Fin k → V)
    (a : Fin n → ℝ) :
    ∑ i, extendCoeff f a i • u i = ∑ j, a j • u (f j) := by
  classical
  simp only [extendCoeff, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [ite_smul]

private theorem restrict_sum {k n : ℕ} {f : Fin n → Fin k} (hf : Function.Injective f)
    (u : Fin k → V) (a : Fin k → ℝ) (ha : ∀ i, i ∉ Set.range f → a i = 0) :
    ∑ i, a i • u i = ∑ j, a (f j) • u (f j) := by
  have eq : extendCoeff f (a ∘ f) = a := by
    funext i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hi
      exact extend_at hf _ j
    · rw [extend_off hi, ha i hi]
  simpa only [eq, Function.comp_apply] using extend_sum Q f u (a ∘ f)

private theorem pulled_independent {h : Q.G} {k : ℕ} {r : Fin k → V}
    (hr : LinearIndependent ℝ r) : LinearIndependent ℝ (fun i => grp Q h⁻¹ (r i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a hz
  apply Fintype.linearIndependent_iff.mp hr a
  simpa only [map_sum, map_smul, map_zero, grp_inv_apply] using congrArg (grp Q h) hz

private theorem pulled_chamber {q d : V} {h g : Q.G} {k : ℕ} {r : Fin k → V}
    (hr : IsRays Q q g d k r) (x : V) :
    grp Q h x ∈ ChE Q q g d ↔ x ∈ ConeR Q k (fun i => grp Q h⁻¹ (r i)) := by
  rw [hr.2]
  constructor
  · rintro ⟨a,ha,e⟩
    refine ⟨a,ha,?_⟩
    have inv : grp Q h⁻¹ (grp Q h x) = x := geometricRepresentation_inv_apply_apply Q.cs _ _
    simpa only [inv, map_sum, map_smul] using
      congrArg (grp Q h⁻¹) e
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,by simp only [map_sum, map_smul, grp_inv_apply]⟩

private theorem selected_summand {F : Refl} {q d : V} {g h : Q.G} {k n : ℕ}
    {r : Fin k → V} (hr : IsRays Q q g d k r)
    (hs : ∀ x ∈ Dq Q F q, ∀ y ∈ Dq Q F q, grp Q h (x+y) ∈ ChE Q q g d →
      grp Q h x ∈ ChE Q q g d ∧ grp Q h y ∈ ChE Q q g d)
    {f : Fin n → Fin k} (hf : Function.Injective f) :
    ∀ x ∈ Dq Q F q, ∀ y ∈ Dq Q F q,
      x+y ∈ ConeR Q n (fun j => grp Q h⁻¹ (r (f j))) →
      x ∈ ConeR Q n (fun j => grp Q h⁻¹ (r (f j))) := by
  let u := fun i => grp Q h⁻¹ (r i)
  intro x hx y hy hxy
  obtain ⟨c,hc,hsum⟩ := hxy
  have he : x+y = ∑ i, extendCoeff f c i • u i := hsum.trans (extend_sum Q f u c).symm
  have hd := hs x hx y hy ((pulled_chamber Q hr _).2 ⟨_, extend_nonneg f hc, he⟩)
  obtain ⟨a,ha,ea⟩ := (pulled_chamber Q hr x).1 hd.1
  obtain ⟨b,hb,eb⟩ := (pulled_chamber Q hr y).1 hd.2
  have eq : (fun i => a i + b i) = extendCoeff f c := by
    apply coord_unique Q (pulled_independent Q (h := h) hr.1)
    change ∑ i, (a i + b i) • u i = _
    simp only [add_smul, Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) ea eb).symm.trans he
  refine ⟨fun j => a (f j),fun j => ha _, ea.trans (restrict_sum Q hf u a ?_)⟩
  intro i hi
  have hi' : a i + b i = 0 := (congrFun eq i).trans (extend_off hi c)
  linarith [ha i, hb i]

private theorem selected_iff (cc : CHT_C) {F : Refl} {q d : V} {g h : Q.G}
    (hq : QJ0 Q F q) (hg : Ell Q q g) (hd : RegE Q q g d) (hh : Frame Q F q g d h)
    {n k : ℕ} {r : Fin k → V} (hr : IsRays Q q g d k r) {f : Fin n → Fin k}
    (hf : Function.Injective f) (range_f : ∀ i, i ∈ Set.range f ↔ ChartRay Q F h k r i)
    (x : V) : x ∈ ConeR Q n (fun j => grp Q h⁻¹ (r (f j))) ↔
      grp Q h x ∈ ChE Q q g d ∧ x ∈ C0v Q F := by
  let u := fun i => grp Q h⁻¹ (r i)
  have support_iff (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) :
      (∑ i, a i • u i) ∈ C0v Q F ↔ ∀ i, 0 < a i → ChartRay Q F h k r i := by
    simpa only [map_sum,map_smul,u,ChartRay] using
      (cc Q F q g hq hg d hd).2 k r hr h hh.1 hh.2 a ha
  constructor
  · rintro ⟨b,hb,hx⟩
    have he : x = ∑ i, extendCoeff f b i • u i := hx.trans (extend_sum Q f u b).symm
    refine ⟨(pulled_chamber Q hr x).2 ⟨_,extend_nonneg f hb,he⟩, ?_⟩
    rw [he]
    apply (support_iff _ (extend_nonneg f hb)).2
    intro i hi
    apply (range_f i).1
    by_contra hoff
    rw [extend_off hoff] at hi
    exact hi.false
  · rintro ⟨hch,hc⟩
    obtain ⟨a,ha,he⟩ := (pulled_chamber Q hr x).1 hch
    have hs := (support_iff a ha).1 (he ▸ hc)
    refine ⟨fun j => a (f j),fun j => ha _,he.trans (restrict_sum Q hf u a ?_)⟩
    intro i hoff
    exact le_antisymm (le_of_not_gt fun hp => hoff ((range_f i).2 (hs i hp))) (ha i)

private theorem selected_wall {n k : ℕ} {h : Q.G} {r : Fin k → V}
    (hr : LinearIndependent ℝ r) {f : Fin n → Fin k} (hf : Function.Injective f)
    {x : V} (hx : x ∈ ConeR Q n (fun j => grp Q h⁻¹ (r (f j)))) (j : Fin n) :
    OnWall Q h k r (f j) ⇑x ↔ x ∈ WallR Q n (fun j => grp Q h⁻¹ (r (f j))) j := by
  let u := fun i => grp Q h⁻¹ (r i)
  constructor
  · rintro ⟨s,hs,hsum⟩
    obtain ⟨a,ha,he⟩ := hx
    have h₁ : x = ∑ i, s i • u i := by
      have hv := DFunLike.coe_injective hsum
      simpa only [map_sum,map_smul,u] using hv
    have h₂ := he.trans (extend_sum Q f u a).symm
    have eq := coord_unique Q (pulled_independent Q (h := h) hr) (h₂.symm.trans h₁)
    exact ⟨a,ha,(extend_at hf a j).symm.trans ((congrFun eq (f j)).trans hs),he⟩
  · rintro ⟨a,_,hz,he⟩
    refine ⟨extendCoeff f a,(extend_at hf a j).trans hz,?_⟩
    apply congrArg (fun v : V => (⇑v : Q.B → ℝ))
    simpa only [map_sum,map_smul,u] using he.trans (extend_sum Q f u a).symm

private theorem chart_of_face {F : Refl} {q : V} {w : Q.G} {n : ℕ} {r : Fin n → V}
    (ind : LinearIndependent ℝ r) (inside : ConeR Q n r ⊆ C0v Q F)
    (face : IsFaceDq Q F q (ConeR Q n r))
    (eigen : ∀ x ∈ ConeR Q n r, grp Q w x = -x) : ChartCone Q F q w n r := by
  refine ⟨ind, inside, ConeR Q n r, face, ?_, Set.ext fun x => ⟨fun hx => ⟨hx,eigen x hx⟩, fun hx => hx.1⟩⟩
  intro x
  constructor
  · intro hx
    rwa [eigen x hx,neg_neg]
  · intro hx
    have e := eigen _ hx
    rw [map_neg,neg_neg] at e
    have e' := congrArg (grp Q w⁻¹) (neg_eq_iff_eq_neg.mp e)
    have inv (z : V) : grp Q w⁻¹ (grp Q w z) = z :=
      geometricRepresentation_inv_apply_apply Q.cs _ _
    rw [map_neg,inv,inv] at e'
    rwa [e',neg_neg] at hx

private theorem new_sets (fa : FRC_A) {F : Refl} {q d : V} {g h : Q.G}
    {n : ℕ} {r : Fin n → V}
    (desc : ∀ v, v ∈ ConeR Q n r ↔ grp Q h v ∈ ChE Q q g d ∧ v ∈ C0v Q F) :
    REA.NewIn Q F q (KD Q F q g d h) = NewK Q q n r := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨⟨v,rfl,hch,hc⟩,hnew⟩
    exact ⟨v,rfl,(desc v).2 ⟨hch,hc⟩,(new_iff Q fa hc).2 (fun T => hnew v T rfl)⟩
  · rintro ⟨v,rfl,hcone,hnew⟩
    obtain ⟨hch,hc⟩ := (desc v).1 hcone
    refine ⟨⟨v,rfl,hch,hc⟩, ?_⟩
    intro v' T eq hT
    have ev' : v' = v := DFunLike.coe_injective eq
    subst v'
    exact (new_iff Q fa hc).1 hnew T hT

private theorem transfer (one : RSD_2) (fa : FRC_A) (fb : FRC_B) (cc : CHT_C) (cs : CHT_S)
    (star : STR.StarAt Q) : CHT.StarAt Q := by
  classical
  intro F q g hq hN hg d hd h hh k r hr v0 T0 hK hcell hn hreal
  let I := {i : Fin k // ChartRay Q F h k r i}
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let f : Fin n → Fin k := fun j => (e j).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have range_f (i) : i ∈ Set.range f ↔ ChartRay Q F h k r i := by
    constructor
    · rintro ⟨j,rfl⟩
      exact (e j).property
    · intro hi
      refine ⟨e.symm ⟨i,hi⟩, ?_⟩
      simp [f]
  let u : Fin n → V := fun j => grp Q h⁻¹ (r (f j))
  let w := h⁻¹ * g * h
  have hw : Ell Q q w := ell_conj Q hg hh.1
  have desc (v : V) : v ∈ ConeR Q n u ↔ grp Q h v ∈ ChE Q q g d ∧ v ∈ C0v Q F :=
    selected_iff Q cc hq hg hd hh hr hf range_f v
  have inside : ConeR Q n u ⊆ Dq Q F q := by
    intro x hx
    have hmem := hh.2 _ ((desc x).1 hx).1
    have inv : grp Q h⁻¹ (grp Q h x) = x := geometricRepresentation_inv_apply_apply Q.cs _ _
    rwa [inv] at hmem
  have eigen (x : V) (hx : x ∈ ConeR Q n u) : grp Q w x = -x :=
    (conj_neg Q g h x).2 ((desc x).1 hx).1.1
  have face := face_of_summands Q one hq u inside
    (selected_summand Q hr ((cs Q F q g hq hg d hd h hh).1) hf)
  have ind : LinearIndependent ℝ u := (pulled_independent Q (h := h) hr.1).comp f hf
  have chart := chart_of_face Q ind (fun _ hx => ((desc _).1 hx).2) face eigen
  obtain ⟨v', eqv, hch, hc⟩ := hK
  have ev' : v' = v0 := DFunLike.coe_injective eqv
  subst v'
  have vcone := (desc _).2 ⟨hch,hc⟩
  have small := cell_smallest Q fa hc hcell
  have setting : Setting Q F q w n u v0 :=
    ⟨hq,hN,hw,chart,vcone,⟨T0,small,hn⟩,⟨T0,small,(fb Q F q w hq hw _ hc (eigen _ vcone) T0 hcell).2 hreal⟩⟩
  rw [new_sets Q fa desc]
  let Z : Set (Fin n) := {j | ∃ x ∈ Xc Q q n u v0, x ∈ WallR Q n u j}
  obtain ⟨p,hp,hwalls⟩ := star F q w n u v0 setting Z (fun _ hj => hj)
  have component_cone {x : V} (hx : x ∈ Xc Q q n u v0) : x ∈ ConeR Q n u := by
    obtain ⟨v,ev,hv,_⟩ := connectedComponentIn_subset (NewK Q q n u) ⇑v0 hx
    have ex : v = x := DFunLike.coe_injective ev
    subst v
    exact hv
  refine ⟨⇑p,hp,?_⟩
  intro i hi hmeet
  obtain ⟨j,rfl⟩ := (range_f i).2 hi
  apply (selected_wall Q hr.1 hf (component_cone hp) j).2
  apply hwalls j
  obtain ⟨y,hy,hywall⟩ := hmeet
  obtain ⟨x,rfl,hx,_⟩ := connectedComponentIn_subset (NewK Q q n u) ⇑v0 hy
  exact ⟨x,hy,(selected_wall Q hr.1 hf hx j).1 hywall⟩

end HXSTBAux

theorem STB.unitProof_STB : STB.UNIT_STB := by
  intro one fa fb _ cc cs Q star
  exact HXSTBAux.transfer Q one fa fb cc cs star
