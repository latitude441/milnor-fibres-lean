/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BasicPair
public import Library.MilnorTools.BrOfLe
public import Library.MilnorTools.FaceOfSummands
public import Library.MilnorTools.FrontierNotLocallyInKernel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# From a component of the space to a component of a chart cone

HAND PROOF of `star_at_vector`. `q` is a vector orthogonal to the simple roots of one colour, `Φ_G` is the set of the roots orthogonal to `q`, `w` acts on the span of `Φ_G` without a fixed vector, and `K` is a simplicial cone of vectors that `w` negates. `O` is the union of the cones of the fan in the hyperplanes of the positive roots with a negative pairing with `q`. `Y` is the component of `v₀` in the complement of `O`, and `X` is the component of `v₀` in `K ∖ O`. The hypothesis on `Y` gives a point `p ∈ Y` that is orthogonal to each root of `Φ_G` whose fan wall meets `Y`.
1. (`component_iff`) `K` and `Y` are convex, so `X = K ∩ Y`.
2. (`root_vanish`) If a root `g ∈ Φ_G` is orthogonal to some `v ∈ X`, then its wall in the fan meets `Y` at `v`, because the cell of `v` is realised by `w` (`component_real`). So `(g, p) = 0`.
3. (`projectPairing`) Let `k` be the orthogonal projection of `p` to the span of `Φ_G`. Then `(g, k) = (g, p)` for all `g ∈ Φ_G`.
4. (`face_tangent`, `projection_mem`) Take the segment from `v₀` to `k`. A point of it in the closed chamber of `Φ_G` is in `K`: a vector of the span that is orthogonal to all roots orthogonal to a vector negated by `w` is negated by `w` too (`face_neg`). It is also in `Y`, because it has the same pairings with `Φ_G` as a point of the segment from `v₀` to `p` in the convex set `Y`, and the difference can be removed by the mirror that keeps `Y` (`mirror_component`).
5. (`segment_stays`) If the segment left the chamber, then at the first contact with a wall `g` step 2 would give `(g, k) = 0`, and the segment could not cross this wall. So `k ∈ X`.
6. Let `X` meet the wall number `j` of `K` at `v`. Each root that is `0` on the face of `v` is `0` at `k` by step 2, so `k` is in this wall (`face_tangent`). So the one point `k ∈ X` is in all walls of `K` that `X` meets.
`real_of_perps` shows that a cell is realised by `w` if all roots orthogonal to `q` and `v` are orthogonal to its weight vectors.

FIDELITY. This is a support file. It states no printed result. The statements `RSD_2`, `WAL_A`, `FRC_A`, `FRC_B`, `FRC_C`, `REA_A` and `CVX_A` are hypotheses of `UNIT_VST`; other files prove them.
-/

namespace VST

open F1 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- VSTAR at the factor `Q` and the vector `q`: for every component `Y` of `V - O` (`O` the union of the cones of the fan inside the hyperplanes of the roots of `N(q)`; `Y` the component of a
point `y0` outside `O`) there is `p ∈ Y` orthogonal to every positive root `g` of `Φ_G` for which some point of `Y` lies in a cone of the fan inside the hyperplane of `g`. -/
def VstarQ (Q : CoxFactor) (q : Q.B →₀ ℝ) : Prop :=
  ∀ y0 : Q.B →₀ ℝ, ⇑y0 ∉ HXU06.ZN Q (HXU06.Nq Q q) → ∃ p ∈ SNV.Yc Q q y0,
    ∀ g ∈ RSD.PhiG Q q, IsPosRoot Q g → (∃ y ∈ SNV.Yc Q q y0, ⇑y ∈ HXU06.SigmaT Q g) → bf Q g p = 0

/-- VSTAR at the factor `Q`: at every vector `q` that is not dominant (`N(q)` is not empty). -/
def VstarAt (Q : CoxFactor) : Prop := ∀ q : Q.B →₀ ℝ, (HXU06.Nq Q q).Nonempty → VstarQ Q q

/-- VSTAR at the one vector `q` gives the conclusion of STAR in every setting with this `q`. -/
def VST_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) (v0 : Q.B →₀ ℝ), STR.Setting Q F q w n r v0 → VstarQ Q q →
    ∀ Z : Set (Fin n), (∀ k ∈ Z, ∃ v ∈ STR.Xc Q q n r v0, v ∈ STR.WallR Q n r k) → ∃ p ∈ STR.Xc Q q n r v0, ∀ k ∈ Z, p ∈ STR.WallR Q n r k

/-- VSTAR gives STAR, at every factor. -/
def VST_B : Prop := ∀ Q : CoxFactor, VstarAt Q → STR.StarAt Q

def UNIT_VST : Prop := RSD.RSD_2 → WAL.WAL_A → FRC.FRC_A → FRC.FRC_B → FRC.FRC_C → REA.REA_A → CVX.CVX_A → VST_A ∧ VST_B

end VST

namespace HXVSTAux

open F1 F16 F18 HXRF RSIDE HXU06 RSD FRC STR SNV DIMC

open F16.Glue

open scoped BigOperators

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor)

local notation "V" => Q.B →₀ ℝ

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

theorem form_move (s : Q.G) (a x : V) :
    bf Q (grp Q s⁻¹ a) x = bf Q a (grp Q s x) := by
  have e := geometricForm_geometricRepresentation Q.cs s (grp Q s⁻¹ a) x
  change bf Q (grp Q s (grp Q s⁻¹ a)) (grp Q s x) = _ at e
  rw [grp_inv_apply] at e
  exact e.symm

theorem inv_fix {s : Q.G} {x : V} (h : grp Q s x = x) : grp Q s⁻¹ x = x := by
  calc
    _ = grp Q s⁻¹ (grp Q s x) := congrArg _ h.symm
    _ = x := geometricRepresentation_inv_apply_apply Q.cs _ _

theorem phi_transport {s : Q.G} {q r : V} (hs : grp Q s q = q)
    (hr : r ∈ RSD.PhiG Q q) : grp Q s r ∈ RSD.PhiG Q q := by
  refine ⟨geometricRepresentation_mem_roots Q.cs s hr.1, ?_⟩
  simpa only [inv_inv, inv_fix Q hs] using (form_move Q s⁻¹ r q).trans
    (show bf Q r (grp Q s⁻¹ q) = 0 by rw [inv_fix Q hs]; exact hr.2)

theorem fixes_of_two {q v : V} {s : Q.G} (hq : grp Q s q = q) (hv : grp Q s v = v)
    (x : V) (H : ∀ r, IsPosRoot Q r → bf Q r q = 0 → bf Q r v = 0 → bf Q r x = 0) :
    grp Q s x = x := by
  let U := Submodule.span ℝ ({q,v} : Set V)
  have hk : U ≤ LinearMap.ker (grp Q s - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro z (rfl | hz)
    · exact sub_eq_zero.mpr hq
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact sub_eq_zero.mpr hv
  apply LD3AAux.fixer_of_perpendicular Q U s (fun z hz => sub_eq_zero.mp (hk hz)) x
  intro r hr h
  exact H r hr (h q (Submodule.subset_span (by simp))) (h v (Submodule.subset_span (by simp)))

private theorem span_transport {q x : V} {s : Q.G} (hs : grp Q s q = q)
    (hx : x ∈ Submodule.span ℝ (PhiG Q q)) : grp Q s x ∈ Submodule.span ℝ (PhiG Q q) := by
  apply Submodule.span_induction (p := fun z _ => grp Q s z ∈ Submodule.span ℝ (PhiG Q q)) _ _ _ _ hx
  · exact fun g hg => Submodule.subset_span (phi_transport Q hs hg)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

private theorem span_perp {q z : V} (hz : ∀ g ∈ PhiG Q q, bf Q g z = 0)
    {x : V} (hx : x ∈ Submodule.span ℝ (PhiG Q q)) : bf Q x z = 0 := by
  apply Submodule.span_induction (p := fun a _ => bf Q a z = 0) _ _ _ _ hx
  · exact hz
  · simp [bf]
  · intro a b _ _ ha hb
    simpa only [bf, map_add, LinearMap.add_apply, ha, hb, add_zero] using
      (show bf Q a z + bf Q b z = 0 by rw [ha,hb,add_zero])
  · intro c a _ ha
    change F16.CoxeterMatrix.geometricForm Q.M (c • a) z = 0
    rw [map_smul, LinearMap.smul_apply, show F16.CoxeterMatrix.geometricForm Q.M a z = 0 from ha, smul_zero]

private theorem self_zero {x : V} (hx : bf Q x x = 0) : x = 0 := by
  by_contra hn
  exact (geometricForm_pos Q.cs x hn).ne' hx

theorem class_fix (F : Refl) {x : V}
    (h : ∀ i, InJ Q F i → bf Q (simpleRoot i) x = 0) :
    grp Q (Q.chi.prod (jcol F)) x = x := by
  apply U09b3Aux.col_fix
  intro i hi
  have e := h i ((U06dAux.colorJ Q F i).mpr hi)
  change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
  rw [geometricRepresentation_simple_apply]
  change x - (2 * bf Q (simpleRoot i) x) • simpleRoot i = x
  simp [e]

theorem class_neg (F : Refl) {v : V} (hv : v ∈ FRC.C0v Q F) :
    grp Q (Q.chi.prod (jcol F)) v = -v := by
  obtain ⟨t,_,h,rfl⟩ := hv
  rw [map_smul,map_sum,← smul_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : InJ Q F j
  · have col := (U06dAux.colorJ Q F j).mp hj
    rw [map_smul,← col,U09b2Aux.own_colour_neg,smul_neg]
  · simp [h j hj]

private theorem face_neg {q u x : V} {w : Q.G} (hell : Ell Q q w)
    (hu : grp Q w u = -u) (hx : x ∈ Submodule.span ℝ (PhiG Q q))
    (hwall : ∀ g ∈ PhiG Q q, bf Q g u = 0 → bf Q g x = 0) : grp Q w x = -x := by
  have hq := (hell q).2 (fun _ hg => hg.2)
  have hhq : grp Q (w*w) q = q := by rw [U09b2Aux.group_mul,hq,hq]
  have hhd : grp Q (w*w) u = u := by rw [U09b2Aux.group_mul,hu,map_neg,hu,neg_neg]
  have hxx := fixes_of_two Q hhq hhd x (fun r hr hrq hrd => hwall r ⟨hr.1,hrq⟩ hrd)
  rw [U09b2Aux.group_mul] at hxx
  have hfix : grp Q w (x + grp Q w x) = x + grp Q w x := by rw [map_add,hxx,add_comm]
  have hz := self_zero Q (span_perp Q ((hell _).1 hfix)
    (Submodule.add_mem _ hx (span_transport Q hq hx)))
  change grp Q w x = -x
  exact eq_neg_of_add_eq_zero_left (show grp Q w x + x = 0 by rwa [add_comm])

private theorem projectPairing (Q : CoxFactor) (W : Submodule ℝ (Q.B →₀ ℝ)) (z : Q.B →₀ ℝ) :
    ∃ y ∈ W, ∀ g ∈ W, bf Q g y = bf Q g z := by
  let B : LinearMap.BilinForm ℝ (Q.B →₀ ℝ) := F16.CoxeterMatrix.geometricForm Q.M
  let A := B.restrict W
  have definite (x : W) (hx : A x x = 0) : x = 0 := by
    apply Subtype.ext
    by_contra hn
    exact (F16.Glue.geometricForm_pos Q.cs x.val hn).ne' hx
  have hA : A.Nondegenerate :=
    ⟨fun x hx => definite x (hx x), fun x hx => definite x (hx x)⟩
  have hRefl : B.IsRefl := fun x y h => (U09b2Aux.pair_comm Q y x).trans h
  have htop : W ⊔ B.orthogonal W = ⊤ :=
    (LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
      (B := B) (W := W) hRefl hA).sup_eq_top
  have hz : z ∈ W ⊔ B.orthogonal W := by rw [htop]; exact Submodule.mem_top
  obtain ⟨y, hy, t, ht, rfl⟩ := Submodule.mem_sup.mp hz
  refine ⟨y, hy, ?_⟩
  intro g hg
  change B g y = B g (y + t)
  rw [map_add, show B g t = 0 from ht g hg, add_zero]

private theorem small_shift {ι : Type*} (S : Set ι) (hS : S.Finite) (a b : ι → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ S, 0 < a i → 0 < a i + t * b i := by
  have h : ∀ᶠ t : ℝ in nhds 0, ∀ i ∈ S, 0 < a i → 0 < a i + t * b i := by
    apply (Filter.eventually_all_finite hS).mpr
    intro i _
    by_cases hp : 0 < a i
    · have hc : Continuous (fun t : ℝ => a i + t * b i) := by fun_prop
      have he : ∀ᶠ t : ℝ in nhds 0, 0 < a i + t * b i :=
        (isOpen_lt continuous_const hc).mem_nhds (by simpa using hp)
      exact he.mono (fun _ ht _ => ht)
    · exact Filter.Eventually.of_forall (fun _ H => (hp H).elim)
  have h' := h.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨t, ht, hp⟩ := (h'.and (show ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
    0 < t from self_mem_nhdsWithin)).exists
  exact ⟨t,hp,ht⟩

private theorem coeff_unique {n : ℕ} {r : Fin n → V} (hi : LinearIndependent ℝ r)
    {a b : Fin n → ℝ} (h : ∑ i, a i • r i = ∑ i, b i • r i) : ∀ i, a i = b i := by
  have hz : ∑ i, (a i - b i) • r i = 0 := by simp only [sub_smul,Finset.sum_sub_distrib,h,sub_self]
  exact fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hi _ hz i)

private theorem face_coeff {n : ℕ} {r : Fin n → V} (hi : LinearIndependent ℝ r)
    {Z : Set (Fin n)} {x : V} : x ∈ FaceZ Q n r Z ↔
    ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i ∈ Z, a i = 0) ∧ x = ∑ i, a i • r i := by
  constructor
  · rintro ⟨⟨a,ha,he⟩,hw⟩
    refine ⟨a,ha,fun i h => ?_,he⟩
    obtain ⟨b,_,hz,hb⟩ := hw i h
    exact (coeff_unique Q hi (he.symm.trans hb) i).trans hz
  · rintro ⟨a,ha,hz,he⟩
    exact ⟨⟨a,ha,he⟩,fun i h => ⟨a,ha,hz i h,he⟩⟩

/-- The root hyperplanes containing the common face may be read at its sum of rays. -/
private theorem face_base (one : RSD_2) (F : Refl) {q : V} {w : Q.G} {n : ℕ} {r : Fin n → V}
    (hq : QJ0 Q F q) (chart : ChartCone Q F q w n r) (Z : Set (Fin n)) :
    ∃ u ∈ FaceZ Q n r Z, ∀ g ∈ PhiG Q q, bf Q g u = 0 → ∀ z ∈ FaceZ Q n r Z, bf Q g z = 0 := by
  classical
  let a (i : Fin n) : ℝ := if i ∈ Z then 0 else 1
  have ha (i) : 0 ≤ a i := by simp [a]; split <;> norm_num
  let u : V := ∑ i, a i • r i
  refine ⟨u,(face_coeff Q chart.1).2 ⟨a,ha,fun i hi => by simp [a,hi],rfl⟩,?_⟩
  intro g hg he z hz
  obtain ⟨A,⟨v,hv,hA⟩,_,hK⟩ := chart.2.2
  have ray (i : Fin n) : r i ∈ Dq Q F q := by
    have inK : r i ∈ ConeR Q n r :=
      ⟨fun j => if j = i then 1 else 0, fun j => by by_cases e : j = i <;> simp [e],by simp⟩
    rw [hK] at inK
    have inA := inK.1
    rw [hA] at inA
    exact inA.1
  have hsum : ∑ i, a i * bf Q g (r i) = 0 := by simpa [u,bf] using he
  have hzall : ∀ i, a i * bf Q g (r i) = 0 := by
    rcases common_side Q F one hq hg with hp | hn
    · exact fun i => (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (ha j) (hp _ (ray j)))).mp hsum i (Finset.mem_univ i)
    · exact fun i => (Finset.sum_eq_zero_iff_of_nonpos
        (fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha j) (hn _ (ray j)))).mp hsum i (Finset.mem_univ i)
  obtain ⟨b,_,hb,rfl⟩ := (face_coeff Q chart.1).1 hz
  change gf Q g (∑ i, b i • r i) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ Z
  · simp [hb i hi]
  · have hri : bf Q g (r i) = 0 := by simpa [a,hi] using hzall i
    simpa [bf,gf] using congrArg (fun v : ℝ => b i * v) hri

/-- A vector tangent to all active root walls is negated by the class product.
If it satisfies the chamber inequalities it belongs to the specified ray face. -/
private theorem face_tangent (one : RSD_2) (F : Refl) {q x : V} {w : Q.G} {n : ℕ} {r : Fin n → V}
    (hq : QJ0 Q F q) (hw : Ell Q q w) (chart : ChartCone Q F q w n r) (Z : Set (Fin n))
    (hspan : x ∈ Submodule.span ℝ (PhiG Q q))
    (orth : ∀ g ∈ PhiG Q q, (∀ z ∈ FaceZ Q n r Z, bf Q g z = 0) → bf Q g x = 0) :
    grp Q (cJ Q F) x = -x ∧ (x ∈ Dq Q F q → x ∈ FaceZ Q n r Z) := by
  classical
  obtain ⟨u,hu,hbase⟩ := face_base Q one F hq chart Z
  obtain ⟨A,⟨v,hv,hA⟩,_,hK⟩ := chart.2.2
  have huK : u ∈ ConeR Q n r := hu.1
  have hu' := huK
  rw [hK] at hu'
  obtain ⟨huA,hwu⟩ := hu'
  rw [hA] at huA
  have vanish := fun g hg hzero => orth g hg (hbase g hg hzero)
  have hwx := face_neg Q hw hwu hspan vanish
  obtain ⟨⟨y,_,_,heq⟩,_⟩ := one Q F q hq
  obtain ⟨t,ht,hts⟩ := small_shift (roots Q.cs) (F70.Ncp.roots_finite Q.cs) (fun g => bf Q g u) (fun g => -bf Q g x)
  let p := u - t • x
  have hpD : p ∈ Dq Q F q := by
    rw [heq]
    refine ⟨Submodule.sub_mem _ huA.1.1 (Submodule.smul_mem _ t hspan),?_⟩
    intro g hg hpos
    have hn := (heq ▸ huA.1).2 g hg hpos
    by_cases hz : bf Q g u = 0
    · simp [p,bf] at hz ⊢
      simpa [p,bf,hz] using (show 0 ≤ -(t * bf Q g x) by rw [vanish g hg (by exact hz)]; simp)
    · have h := (hts g hg.1 (lt_of_le_of_ne hn (Ne.symm hz))).le
      simpa [p,bf,sub_eq_add_neg] using h
  have hpK : p ∈ ConeR Q n r := by
    rw [hK]
    refine ⟨?_,?_⟩
    · rw [hA]
      exact ⟨hpD,fun g hg hz => by
        have e := huA.2 g hg hz
        have f := vanish g hg e
        simp_all [p,bf]⟩
    · simp [p,map_sub,map_smul,hwu,hwx,smul_neg]
      abel
  have hcu := class_neg Q F (chart.2.1 huK)
  have hcp := class_neg Q F (chart.2.1 hpK)
  have hc : grp Q (cJ Q F) x = -x := by
    change grp Q (cJ Q F) (u - t • x) = -(u - t • x) at hcp
    change grp Q (cJ Q F) u = -u at hcu
    rw [map_sub,map_smul,hcu,neg_sub] at hcp
    apply smul_right_injective _ ht.ne'
    change t • grp Q (cJ Q F) x = t • (-x)
    rw [smul_neg]
    calc
      _ = -u - (-u - t • grp Q (cJ Q F) x) := by abel
      _ = -(t • x) := by rw [hcp]; abel
  refine ⟨hc,fun hx => ?_⟩
  have hxK : x ∈ ConeR Q n r := by
    rw [hK]
    exact ⟨hA ▸ ⟨hx,fun g hg hz => vanish g hg (huA.2 g hg hz)⟩,hwx⟩
  obtain ⟨b,hb,eb⟩ := hxK
  obtain ⟨a,ha,haz,ea⟩ := (face_coeff Q chart.1).1 hu
  obtain ⟨d,hd,ed⟩ := hpK
  have coeffs : ∑ i, a i • r i = ∑ i, (d i + t * b i) • r i := by
    rw [← ea]
    simp only [add_smul,Finset.sum_add_distrib,← smul_smul,← Finset.smul_sum,← eb,← ed,p,sub_add_cancel]
  refine (face_coeff Q chart.1).2 ⟨b,hb,fun i hi => ?_,eb⟩
  have eqn := coeff_unique Q chart.1 coeffs i
  rw [haz i hi] at eqn
  exact le_antisymm (le_of_not_gt (fun h => by linarith [mul_pos ht h,hd i])) (hb i)

theorem partner_mem (F : Refl) {T : Finset V} (hT : IsOmFace Q F T) {b : V} (hb : b ∈ T) :
    cKb Q F b ∈ T := by
  rw [← hT.2.2]
  exact Finset.mem_image.mpr ⟨b,hb,by cases F <;> rfl⟩

theorem class_p (F : Refl) (a : V) : grp Q (Q.chi.prod (jcol F)) (Pv Q F a) = Pv Q F a := by
  have hl : lam Q (cKb Q F a) = -U09b3Aux.col Q (jcol F) (lam Q a) := by
    cases F <;> exact U09b3Aux.lam_cKb Q _ _
  change U09b3Aux.col Q _ _ = _
  simp only [Pv,hl,sub_neg_eq_add,map_smul,map_add,U09b3Aux.col_col,add_comm]

theorem real_of_perps (fb : FRC.FRC_B) (F : Refl) {q v : V} {w : Q.G} {S : Finset V}
    (hq : FRC.QJ0 Q F q) (hw : FRC.Ell Q q w) (hv : v ∈ FRC.C0v Q F) (neg : grp Q w v = -v)
    (cell : FRC.Cell Q F S v)
    (H : ∀ r, IsPosRoot Q r → bf Q r q = 0 → bf Q r v = 0 → WAL.Perp Q S r) :
    FRC.RealAt Q F w S := by
  let c := Q.chi.prod (jcol F)
  have wq : grp Q w q = q := (hw q).mpr fun r hr => hr.2
  have sq : grp Q (c*w) q = q := by rw [U09b2Aux.group_mul,wq]; exact class_fix Q F hq
  have sv : grp Q (c*w) v = v := by rw [U09b2Aux.group_mul,neg,map_neg,class_neg Q F hv,neg_neg]
  apply ((fb Q F q w hq hw v hv neg S cell).1).mpr
  intro a ha
  apply (hw _).mp
  have hs := fixes_of_two Q sq sv (Pv Q F a) (by
    intro r hr rq rv
    have pp := H r hr rq rv
    have h₁ := pp a ha
    have h₂ := pp _ (partner_mem Q F cell.1 ha)
    simp only [bf] at h₁ h₂
    simp [Pv,bf,h₁,h₂])
  rw [U09b2Aux.group_mul] at hs
  have hh := congrArg (U09b3Aux.col Q (jcol F)) hs
  change U09b3Aux.col Q _ (U09b3Aux.col Q _ _) = _ at hh
  rw [U09b3Aux.col_col] at hh
  exact hh.trans (class_p Q F a)

private theorem negPositive (Q : CoxFactor) {g : Q.B →₀ ℝ}
    (hn : IsNegRoot Q g) : IsPosRoot Q (-g) :=
  ⟨(F8.neg_mem_roots_iff Q.cs _).mpr hn.1, fun i => neg_nonneg.mpr (hn.2 i)⟩

open HXU06.U06dAux Set

local notation "E" => (Q.B → ℝ)

theorem actCol_q0 {F : F16.Refl} {q : Q.B →₀ ℝ} (h : FRC.QJ0 Q F q) : actCol Q (jcol F) q = q := by
  change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
  rw [F44.Bridge.prod_apply, Finset.sum_eq_zero, sub_zero]
  intro i hi
  have hh := h i ((colorJ Q F i).mpr (Finset.mem_filter.mp hi).2)
  change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) q = 0 at hh
  simp [hh]

theorem Nq_stable0 {F : F16.Refl} {q r : Q.B →₀ ℝ} (hq : FRC.QJ0 Q F q) (hr : r ∈ Nq Q q) :
    actCol Q (jcol F) r ∈ Nq Q q := by
  refine ⟨F20.TauApi.prod_mem_positiveRoots Q.cs (F20.Glue.ofF16 Q.chi) _ _ hr.1 ?_, ?_⟩
  · intro j hj eq
    have hz := hq j ((colorJ Q F j).mpr hj)
    exact hr.2.ne (eq ▸ hz)
  · have hi : gf Q (actCol Q (jcol F) r) (actCol Q (jcol F) q) = gf Q r q :=
      F16.Glue.geometricForm_geometricRepresentation Q.cs _ r q
    rw [actCol_q0 Q hq] at hi
    exact hi.trans_lt hr.2

section Rotation

variable (F : F16.Refl)

theorem bad_sigma0 {q : Q.B →₀ ℝ} (hq : FRC.QJ0 Q F q) {x : Q.B → ℝ}
    (hR : x ∈ sector Q F) (hx : x ∈ Bad Q (Nq Q q)) : sigmaL Q F x ∈ Bad Q (Nq Q q) := by
  classical
  obtain ⟨r,hr,T,hT,hp,t,ht,rfl⟩ := hx
  let S := T.image (kAct Q F)
  have hS := rot_support Q F hT ht hR
  have hinj : Function.Injective (kAct Q F) := F16.Glue.geometricRepresentation_apply_injective Q.cs _
  let u := fun b : Q.B →₀ ℝ => weight Q t (kAct Q F b)
  have he : kAct Q F (mix Q (fun a : T => a.val) t) = ∑ b ∈ S, u b • b := by
    rw [expand, map_sum, Finset.sum_image hinj.injOn]
    simp only [u,map_smul,actCol_twice,kAct]
  rw [sigma_coe,he]
  apply mem_bad_of_sum Q (Nq_stable0 Q hq hr) hS
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    change gf Q (actCol Q (jcol F) r) (lam Q (actCol Q (!(jcol F)) a)) = 0
    rw [lam_actCol, map_neg]
    have hi : gf Q (actCol Q (jcol F) r) (actCol Q (jcol F) (lam Q a)) = gf Q r (lam Q a) :=
      F16.Glue.geometricForm_geometricRepresentation Q.cs _ _ _
    rw [hi, hp a ha, neg_zero]
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    simpa [u, kAct, actCol_twice, weight,ha] using (ht ⟨a,ha⟩).le

end Rotation

theorem new_iff_out (wa : WAL.WAL_A) (fa : FRC.FRC_A) (F : Refl) (q v : V)
    (hv : v ∈ FRC.C0v Q F) : NewV Q q v ↔ (toPi Q v) ∉ ZN Q (Nq Q q) := by
  obtain ⟨T, hc, _⟩ := (((fa Q F).1 v hv).1)
  obtain ⟨hT, t, ht, he⟩ := hc
  have hmin := ((((fa Q F).1 v hv).2 T ⟨hT,t,ht,he⟩).2)
  have hs : IsS Q T v := ⟨hT.1, ⟨t, fun b hb => (ht b hb).le, he⟩, hmin⟩
  have wall (d : V) (hd : d ∈ Nq Q q) :
      WAL.Perp Q T d ↔ toPi Q v ∈ SigmaT Q d := by
    obtain ⟨ew, ew'⟩ := wa Q F d hd.1
    rw [ew, he]
    exact ew' T hT.1 t ht
  constructor
  · rintro ⟨S,hS,hn⟩ ⟨d,hd,hw⟩
    have eq := Finset.Subset.antisymm (hS.2.2 T hs.1 hs.2.1) (hs.2.2 S hS.1 hS.2.1)
    subst S
    exact hn d hd ((wall d hd).mpr hw)
  · intro hout
    exact ⟨T, hs, fun d hd hp => hout ⟨d, hd, (wall d hd).mp hp⟩⟩

/-- The sector where the rotation of labels is linear, in fan coordinates. -/
noncomputable def fanSector (F : Refl) : Set E := (lamHomeo Q).symm ⁻¹' sector Q F

noncomputable def mirror (F : Refl) : E →ₗ[ℝ] E :=
  (lamHomeo Q).toLinearEquiv.toLinearMap.comp ((sigmaL Q F).comp
    (lamHomeo Q).symm.toLinearEquiv.toLinearMap)

theorem mirror_lam (F : Refl) (x : E) :
    mirror Q F (lamHomeo Q x) = lamHomeo Q (sigmaL Q F x) := by
  change lamHomeo Q (sigmaL Q F ((lamHomeo Q).symm (lamHomeo Q x))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem mirror_coe (F : Refl) (v : V) :
    mirror Q F (toPi Q v) = toPi Q (-actCol Q (jcol F) v) := by
  obtain ⟨a,rfl⟩ := (lamE Q).surjective v
  change mirror Q F (⇑(lam Q a)) = _
  rw [← lamHomeo_coe, mirror_lam, sigma_coe, lamHomeo_coe, lam_actCol]
  rfl

theorem sector_c0 (fa : FRC.FRC_A) (F : Refl) {v : V} (hv : v ∈ FRC.C0v Q F) :
    toPi Q v ∈ fanSector Q F := by
  obtain ⟨T, ⟨hT,t,ht,rfl⟩, _⟩ := (((fa Q F).1 v hv).1)
  let a : V := ∑ b ∈ T, t b • b
  have he : lamHomeo Q (toPi Q a) = toPi Q (∑ b ∈ T, t b • lam Q b) := by
    rw [show toPi Q a = ⇑a from rfl, lamHomeo_coe]
    apply congrArg DFunLike.coe
    change lamE Q (∑ b ∈ T, t b • b) = _
    simp only [map_sum, map_smul]
    rfl
  rw [← he]
  change (lamHomeo Q).symm (lamHomeo Q (toPi Q a)) ∈ sector Q F
  rw [ContinuousLinearEquiv.symm_apply_apply]
  intro j _
  change 0 ≤ (∑ b ∈ T, t b • b) j
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun b hb => mul_nonneg (ht b hb).le ((hT.2.1 b hb).1.2 j)

theorem sector_shift (F : Refl) {q : V} (hq : FRC.QJ0 Q F q) {x : E}
    (hx : x ∈ fanSector Q F) (t : ℝ) : x + t • (toPi Q q) ∈ fanSector Q F := by
  obtain ⟨a,ha⟩ := (lamE Q).surjective q
  change lam Q a = q at ha
  have hpre : (lamHomeo Q).symm (toPi Q q) = toPi Q a := by
    apply (lamHomeo Q).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, show toPi Q a = ⇑a from rfl, lamHomeo_coe, ha]
    rfl
  intro j hj
  have hj0 : a j = 0 := by
    rw [← pair_lam Q a j, ha, show gf Q (simpleRoot j) q = 0 from hq j hj, mul_zero]
  change 0 ≤ (lamHomeo Q).symm (x + t • (toPi Q q)) j
  simpa only [map_add, map_smul, hpre, Pi.add_apply, Pi.smul_apply,
    show (toPi Q a) j = a j from rfl, hj0, smul_zero, add_zero] using
    (show 0 ≤ (lamHomeo Q).symm x j from hx j hj)

theorem mirror_out (F : Refl) {q : V} (hq : FRC.QJ0 Q F q) {x : E}
    (hs : x ∈ fanSector Q F) (hx : x ∉ ZN Q (Nq Q q)) :
    mirror Q F x ∉ ZN Q (Nq Q q) := by
  obtain ⟨z,rfl⟩ := (lamHomeo Q).surjective x
  change (lamHomeo Q).symm (lamHomeo Q z) ∈ sector Q F at hs
  rw [ContinuousLinearEquiv.symm_apply_apply] at hs
  rw [mirror_lam, ← bad_iff]
  intro hbad
  obtain ⟨v,rfl⟩ := (toPi Q).surjective z
  have he : sigmaL Q F (toPi Q v) = toPi Q (kAct Q F v) := sigma_coe Q F v
  have hsr : sigmaL Q F (toPi Q v) ∈ sector Q F := by
    rw [he]
    intro j hj
    change 0 ≤ kAct Q F v j
    rw [show kAct Q F v j = v j from kcoord Q F v ⟨j,hj⟩]
    exact hs j hj
  have h := bad_sigma0 Q F hq hsr hbad
  rw [he, show toPi Q (kAct Q F v) = ⇑(kAct Q F v) from rfl, sigma_coe,
    show kAct Q F (kAct Q F v) = v from actCol_twice Q _ v] at h
  exact hx ((bad_iff Q _ _).mp h)

theorem mirror_component (fa : FRC.FRC_A) (cv : CVX.CVX_A) (F : Refl) {q v0 : V}
    (hq : FRC.QJ0 Q F q) (hv0 : v0 ∈ FRC.C0v Q F) (hout : toPi Q v0 ∉ ZN Q (Nq Q q)) :
    let Y := connectedComponentIn (ZN Q (Nq Q q))ᶜ (toPi Q v0)
    ∀ x ∈ Y, x ∈ fanSector Q F → mirror Q F x ∈ Y := by
  intro Y x hx hs
  have hc := (cv Q q _ hout).2
  have hsconv : Convex ℝ (sector Q F) := by
    intro u hu v hv b c hb hc _ j hj
    exact add_nonneg (mul_nonneg hb (hu j hj)) (mul_nonneg hc (hv j hj))
  have hsc : Convex ℝ (fanSector Q F) :=
    hsconv.linear_preimage (lamHomeo Q).symm.toLinearEquiv.toLinearMap
  have him := (hc.inter hsc).isPreconnected.image (mirror Q F)
      (mirror Q F).continuous_of_finiteDimensional.continuousOn
  apply him.subset_connectedComponentIn _ _ ⟨x,⟨hx,hs⟩,rfl⟩
  · refine ⟨toPi Q v0, ⟨mem_connectedComponentIn hout,sector_c0 Q fa F hv0⟩,?_⟩
    rw [mirror_coe, show actCol Q (jcol F) v0 = -v0 from class_neg Q F hv0,neg_neg]
  · rintro _ ⟨u,⟨hu,hR⟩,rfl⟩
    exact mirror_out Q F hq hR (connectedComponentIn_subset _ _ hu)

theorem cone_convex (n : ℕ) (r : Fin n → V) : Convex ℝ (ConeR Q n r) := by
  rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩ b c hb hc _
  refine ⟨fun k => b * t k + c * u k, fun k => add_nonneg (mul_nonneg hb (ht k)) (mul_nonneg hc (hu k)), ?_⟩
  simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]

private theorem cone_data {F : Refl} {q v : V} {w : Q.G} {n : ℕ} {r : Fin n → V}
    (chart : ChartCone Q F q w n r) (hv : v ∈ ConeR Q n r) :
    v ∈ Dq Q F q ∧ v ∈ C0v Q F ∧ grp Q w v = -v := by
  obtain ⟨A, ⟨u, hu, hA⟩, _, hK⟩ := chart.2.2
  have h := hv
  rw [hK] at h
  exact ⟨((hA ▸ h.1) : v ∈ {x | x ∈ Dq Q F q ∧ ∀ g ∈ PhiG Q q,
    bf Q g u = 0 → bf Q g x = 0}).1, chart.2.1 hv, h.2⟩

private theorem component_iff (wa : WAL.WAL_A) (fa : FRC_A) (cv : CVX.CVX_A)
    {F : Refl} {q v0 : V} {w : Q.G} {n : ℕ} {r : Fin n → V}
    (st : Setting Q F q w n r v0) (v : V) :
    v ∈ Xc Q q n r v0 ↔ v ∈ ConeR Q n r ∧ v ∈ Yc Q q v0 := by
  obtain ⟨_, _, _, chart, hK0, hn0, _⟩ := st
  let Z := ZN Q (Nq Q q)
  let Y := connectedComponentIn Zᶜ (toPi Q v0)
  let K := (toPi Q) '' ConeR Q n r
  have hK (z : V) : toPi Q z ∈ K ↔ z ∈ ConeR Q n r := (toPi Q).injective.mem_set_image
  have hnK : NewK Q q n r = K ∩ Zᶜ := by
    ext x
    obtain ⟨z,rfl⟩ := (toPi Q).surjective x
    constructor
    · rintro ⟨u,he,hu,hn⟩
      have e : u = z := (toPi Q).injective he
      subst u
      exact ⟨(hK z).mpr hu,(new_iff_out Q wa fa F q z (chart.2.1 hu)).mp hn⟩
    · rintro ⟨hz,ho⟩
      have hk := (hK z).mp hz
      exact ⟨z,rfl,hk,(new_iff_out Q wa fa F q z (chart.2.1 hk)).mpr ho⟩
  have ho0 := (new_iff_out Q wa fa F q v0 (chart.2.1 hK0)).mp hn0
  have h0K := (hK v0).mpr hK0
  have hKY : Convex ℝ K := (cone_convex Q n r).linear_image (toPi Q).toLinearMap
  have yc : Convex ℝ Y := (cv Q q _ ho0).2
  change toPi Q v ∈ connectedComponentIn (NewK Q q n r) (toPi Q v0) ↔ _ ∧ toPi Q v ∈ Y
  rw [hnK]
  constructor
  · intro hx
    exact ⟨(hK v).mp (connectedComponentIn_subset _ _ hx).1,
      (isPreconnected_connectedComponentIn (F := K ∩ Zᶜ) (x := toPi Q v0)).subset_connectedComponentIn
        (mem_connectedComponentIn ⟨h0K,ho0⟩) (fun _ h => (connectedComponentIn_subset _ _ h).2) hx⟩
  · rintro ⟨hv,hy⟩
    have sub : K ∩ Y ⊆ K ∩ Zᶜ := fun x hx => ⟨hx.1,connectedComponentIn_subset _ _ hx.2⟩
    apply (hKY.inter yc).isPreconnected.subset_connectedComponentIn
      ⟨h0K,mem_connectedComponentIn ho0⟩ sub
    exact ⟨(hK v).mpr hv,hy⟩

private theorem cell_smallest (fa : FRC_A) (F : Refl) {v : V} {T : Finset V}
    (hv : v ∈ C0v Q F) (hc : Cell Q F T v) : IsS Q T v := by
  obtain ⟨hT,t,ht,he⟩ := hc
  exact ⟨hT.1,⟨t, fun b hb => (ht b hb).le, he⟩,
    (((fa Q F).1 v hv).2 T ⟨hT,t,ht,he⟩).2⟩

private theorem smallest_unique {v : V} {T S : Finset V} (hT : IsS Q T v) (hS : IsS Q S v) :
    T = S := Finset.Subset.antisymm (hT.2.2 _ hS.1 hS.2.1) (hS.2.2 _ hT.1 hT.2.1)

private theorem component_real (fa : FRC_A) (fb : FRC_B) (rea : REA.REA_A)
    {F : Refl} {q v0 v : V} {w : Q.G} {n : ℕ} {r : Fin n → V}
    (st : Setting Q F q w n r v0) (hv : v ∈ Xc Q q n r v0)
    {T : Finset V} (cell : Cell Q F T v) : RealAt Q F w T := by
  obtain ⟨hq,_,hw,chart,hK0,hn0,S,hS,hr0⟩ := st
  let K := (toPi Q) '' ConeR Q n r
  have hK (u : V) : toPi Q u ∈ K ↔ u ∈ ConeR Q n r := (toPi Q).injective.mem_set_image
  have hd := cone_data Q chart hK0
  obtain ⟨T0, hc0, _⟩ := (((fa Q F).1 v0 hd.2.1).1)
  have eq0 := smallest_unique Q hS (cell_smallest Q fa F hd.2.1 hc0)
  subst S
  have real0 := real_of_perps Q fb F hq hw hd.2.1 hd.2.2 hc0
    (fun g hp hqg hvg => hr0 g ⟨hp.1,hqg⟩ hvg)
  have eqNew : NewK Q q n r = REA.NewIn Q F q K := by
    ext y
    obtain ⟨z,rfl⟩ := (toPi Q).surjective y
    constructor
    · rintro ⟨u,eu,hu,T',ht',hn'⟩
      have e : u = z := (toPi Q).injective eu
      subst u
      refine ⟨(hK z).2 hu, ?_⟩
      intro x T ex hc
      have e : x = z := (toPi Q).injective ex
      subst x
      have e := smallest_unique Q ht' (cell_smallest Q fa F (chart.2.1 hu) hc)
      exact e ▸ hn'
    · rintro ⟨hk,hn⟩
      have hz := (hK z).1 hk
      obtain ⟨T',hc,_⟩ := (((fa Q F).1 z (chart.2.1 hz)).1)
      exact ⟨z,rfl,hz,T',cell_smallest Q fa F (chart.2.1 hz) hc,hn z T' rfl hc⟩
  have base : toPi Q v0 ∈ NewK Q q n r := ⟨v0,rfl,hK0,hn0⟩
  change toPi Q v ∈ connectedComponentIn (NewK Q q n r) (toPi Q v0) at hv
  rw [eqNew] at base hv
  exact rea Q F q w hq hw K (fun u hu => cone_data Q chart ((hK u).1 hu)) _ base
    v0 T0 rfl hc0 real0 _ hv v T rfl cell

private theorem root_vanish (wa : WAL.WAL_A) (fa : FRC_A) (fb : FRC_B)
    (rea : REA.REA_A) (cv : CVX.CVX_A) {F : Refl} {q v0 p : V} {w : Q.G} {n : ℕ}
    {r : Fin n → V} (st : Setting Q F q w n r v0)
    (hp : ∀ g ∈ PhiG Q q, IsPosRoot Q g →
      (∃ y ∈ Yc Q q v0, ⇑y ∈ SigmaT Q g) → bf Q g p = 0)
    {g v : V} (hg : g ∈ PhiG Q q) (hv : v ∈ Xc Q q n r v0) (hz : bf Q g v = 0) :
    bf Q g p = 0 := by
  obtain ⟨hK,hy⟩ := (component_iff Q wa fa cv st v).1 hv
  have hd := cone_data Q st.2.2.2.1 hK
  obtain ⟨T,hc,_⟩ := (((fa Q F).1 v hd.2.1).1)
  have hr := component_real Q fa fb rea st hv hc
  have hall := (fb Q F q w st.1 st.2.2.1 v hd.2.1 hd.2.2 T hc).2 hr
  have pos (d : V) (hφ : d ∈ PhiG Q q) (hdp : IsPosRoot Q d) (hvz : bf Q d v = 0) :
      bf Q d p = 0 := by
    apply hp d hφ hdp
    refine ⟨v,hy,?_⟩
    obtain ⟨hT,t,ht,he⟩ := hc
    obtain ⟨ew,ew'⟩ := wa Q F d hdp
    rw [ew, he]
    exact (ew' T hT.1 t ht).1 (hall d hφ hvz)
  rcases U09b2Aux.sign_root Q hg.1 with h | h
  · exact pos g hg ⟨hg.1,h⟩ hz
  · simpa [bf] using pos (-g) (negative_root Q hg) (negPositive Q ⟨hg.1,h⟩) (by simpa [bf] using hz)

private theorem projection_mem (wa : WAL.WAL_A) (fa : FRC_A) (cv : CVX.CVX_A)
    {F : Refl} {q v0 y k : V} {w : Q.G} {n : ℕ} {r : Fin n → V}
    (st : Setting Q F q w n r v0) (hy : y ∈ Yc Q q v0) (hk : k ∈ ConeR Q n r)
    (hpair : ∀ g ∈ PhiG Q q, bf Q g k = bf Q g y) : k ∈ Xc Q q n r v0 := by
  have setting := st
  obtain ⟨hq,_,_,chart,hK0,hn0,_⟩ := st
  have h0 := chart.2.1 hK0
  have hout := (new_iff_out Q wa fa F q v0 h0).1 hn0
  let d := y - k
  have de : k + d = y := by dsimp [d]; abel
  have dq : QJ0 Q F d := by
    intro j hj
    have he := hpair (simpleRoot j) ⟨simpleRoot_mem_roots Q.cs j,hq j hj⟩
    change gf Q (simpleRoot j) (y-k) = 0
    rw [map_sub, show gf Q (simpleRoot j) y = gf Q (simpleRoot j) k from he.symm,sub_self]
  have hs := sector_shift Q F dq (sector_c0 Q fa F (chart.2.1 hk)) 1
  rw [one_smul, ← map_add, de] at hs
  have hm := mirror_component Q fa cv F hq h0 hout (toPi Q y) hy hs
  rw [mirror_coe] at hm
  have he : -actCol Q (jcol F) y = k - d := by
    change -grp Q (Q.chi.prod (jcol F)) y = _
    rw [← de,map_add,class_neg Q F (chart.2.1 hk),class_fix Q F dq]
    abel
  rw [he] at hm
  have hav := (cv Q q _ hout).2 hy hm (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+(1/2:ℝ)=1)
  have heq : (1/2:ℝ) • y + (1/2:ℝ) • (k-d) = k := by rw [← de]; module
  apply (component_iff Q wa fa cv setting _).2
  refine ⟨hk,?_⟩
  change (1/2:ℝ) • toPi Q y + (1/2:ℝ) • toPi Q (k-d) ∈ _ at hav
  rwa [← map_smul,← map_smul,← map_add,heq] at hav

/-- A segment cannot exit a finite intersection of closed half-spaces if,
at every feasible contact, the other endpoint lies on the contacting hyperplane. -/
private theorem segment_stays {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i)
    (contact : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      (∀ i ∈ S, 0 ≤ (1-s) * a i + s * b i) →
      ∀ i ∈ S, (1-s) * a i + s * b i = 0 → b i = 0) :
    ∀ i ∈ S, 0 ≤ b i := by
  classical
  intro i hi
  by_contra! hn
  let bad := S.filter (fun j => b j < 0)
  let t (j : ι) := a j / (a j - b j)
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image bad t ⟨i, Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨hjS,hbj⟩ := Finset.mem_filter.mp hj
  have hdj : 0 < a j - b j := by linarith [ha j hjS]
  have ht0 : 0 ≤ t j := div_nonneg (ha j hjS) hdj.le
  have ht1 : t j ≤ 1 := (div_le_iff₀ hdj).2 (by linarith)
  have hpos (l) (hl : l ∈ S) : 0 ≤ (1-t j) * a l + t j * b l := by
    by_cases hlb : b l < 0
    · have hdl : 0 < a l - b l := by linarith [ha l hl]
      have hm := (le_div_iff₀ hdl).1 (hmin l (Finset.mem_filter.mpr ⟨hl,hlb⟩))
      linarith only [hm]
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (ha l hl)) (mul_nonneg ht0 (le_of_not_gt hlb))
  have eq : (1-t j) * a j + t j * b j = 0 := by
    have h : t j * (a j - b j) = a j := div_mul_cancel₀ _ hdj.ne'
    linarith only [h]
  exact hbj.ne (contact (t j) ht0 ht1 hpos j hjS eq)

private theorem star_at_vector (one : RSD_2) (wa : WAL.WAL_A) (fa : FRC_A) (fb : FRC_B)
    (rea : REA.REA_A) (cv : CVX.CVX_A) : VST.VST_A := by
  classical
  intro Q F q w n r v0 st vstar Z meets
  have hq := st.1
  have hw := st.2.2.1
  have chart := st.2.2.2.1
  have hK0 := st.2.2.2.2.1
  have hd0 := cone_data Q chart hK0
  have hout := (new_iff_out Q wa fa F q v0 hd0.2.1).1 st.2.2.2.2.2.1
  have hy0 : v0 ∈ Yc Q q v0 := mem_connectedComponentIn hout
  have hx0 := (component_iff Q wa fa cv st v0).2 ⟨hK0,hy0⟩
  obtain ⟨p,hp,hperp⟩ := vstar v0 hout
  have vanish (g) (hg : g ∈ PhiG Q q) (v) (hv : v ∈ Xc Q q n r v0) (hz : bf Q g v = 0) :
      bf Q g p = 0 := root_vanish Q wa fa fb rea cv st hperp hg hv hz
  let W := Submodule.span ℝ (PhiG Q q)
  obtain ⟨k,hk,pair⟩ := projectPairing Q W p
  have root_pair (g) (hg : g ∈ PhiG Q q) : bf Q g k = bf Q g p :=
    pair g (Submodule.subset_span hg)
  obtain ⟨⟨u,_,_,chamber⟩,_⟩ := one Q F q hq
  have hfin : (PhiG Q q).Finite := (F70.Ncp.roots_finite Q.cs).subset fun _ hg => hg.1
  let S := hfin.toFinset.filter (fun g => 0 < bf Q g u)
  have memS (g) : g ∈ S ↔ g ∈ PhiG Q q ∧ 0 < bf Q g u := by simp [S]
  let x (s : ℝ) := (1-s) • v0 + s • k
  let y (s : ℝ) := (1-s) • v0 + s • p
  have evalx (g s) : bf Q g (x s) = (1-s) * bf Q g v0 + s * bf Q g k := by simp [x,bf]
  have inX (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
      (pos : ∀ g ∈ S, 0 ≤ (1-s) * bf Q g v0 + s * bf Q g k) : x s ∈ Xc Q q n r v0 := by
    have hspan : x s ∈ W := W.add_mem (W.smul_mem _ hd0.1.1) (W.smul_mem _ hk)
    have hd : x s ∈ Dq Q F q := by
      rw [chamber]
      exact ⟨hspan, fun g hg hgu => (evalx g s) ▸ pos g ((memS g).2 ⟨hg,hgu⟩)⟩
    have tangent := face_tangent Q one F hq hw chart (∅ : Set (Fin n)) hspan (by
      intro g hg allzero
      have h0 := allzero v0 ⟨hK0, by simp⟩
      have hpz := vanish g hg v0 hx0 h0
      rw [evalx,h0,root_pair g hg,hpz]
      ring)
    have hy : y s ∈ Yc Q q v0 := by
      change toPi Q ((1-s) • v0 + s • p) ∈ connectedComponentIn (ZN Q (Nq Q q))ᶜ (toPi Q v0)
      rw [map_add,map_smul,map_smul]
      exact (cv Q q _ hout).2 hy0 hp (sub_nonneg.mpr hs') hs (by ring)
    apply projection_mem Q wa fa cv st hy ((tangent.2 hd).1)
    intro g hg
    rw [evalx,root_pair g hg]
    simp [y,bf]
  have admissible := segment_stays S (fun g => bf Q g v0) (fun g => bf Q g k)
    (fun g hg => ((chamber ▸ hd0.1).2 g ((memS g).1 hg).1 ((memS g).1 hg).2)) (by
      intro s hs hs' pos g hg hz
      have hg' := ((memS g).1 hg).1
      exact (root_pair g hg').trans (vanish g hg' _ (inX s hs hs' pos) ((evalx g s).trans hz)))
  have hlast := inX 1 (by norm_num) (by norm_num) (fun g hg => by simpa using admissible g hg)
  have hkX : k ∈ Xc Q q n r v0 := by simpa [x] using hlast
  have hkD := (cone_data Q chart ((component_iff Q wa fa cv st k).1 hkX).1).1
  refine ⟨k,hkX,?_⟩
  intro j hj
  obtain ⟨v,hv,hwall⟩ := meets j hj
  have hvK := ((component_iff Q wa fa cv st v).1 hv).1
  have hvF : v ∈ FaceZ Q n r {j} := ⟨hvK, fun l hl => (Set.mem_singleton_iff.mp hl) ▸ hwall⟩
  have hface := face_tangent Q one F hq hw chart {j} hk (by
    intro g hg allzero
    exact (root_pair g hg).trans (vanish g hg v hv (allzero v hvF)))
  exact (hface.2 hkD).2 j (Set.mem_singleton j)

end HXVSTAux

theorem VST.unitProof_VST : VST.UNIT_VST := by
  intro one walls faces realFaces _ realised convex
  have a := HXVSTAux.star_at_vector one walls faces realFaces realised convex
  refine ⟨a, ?_⟩
  intro Q vstar F q w n r v0 setting
  exact a Q F q w n r v0 setting (vstar q setting.2.1)
