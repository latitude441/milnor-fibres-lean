/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.RealQuadric
import MilnorFibres.ShortProofs.PeriodCone
import MilnorFibres.ShortProofs.PeriodExistence

/-!
# Section 1.2: the unit sphere of `V` is a simplicial complex

PRINTED TEXT (after Theorem 1.2): "The model for such statements is a theorem of Orlik [Orlik 1990] on the invariant of least degree of a Shephard group: its Milnor fibre has an equivariant strong deformation retraction onto a simplicial complex (see also [Orlik and Reiner and Shepler 2002, Theorem~10]). For a real group this degree is $2$, and the unit sphere of $V$ is such a retract of $\{\ip xx=1\}$."

HAND PROOF. Let `ω_i` be the fundamental weights. The vertices are the vectors `w ω_i`. A set of vertices is a face if one `w` in `W` maps all its members into the closed chamber `C`; then `w` maps them to different fundamental weights, because a point of `C` is the only point of its orbit in `C`. Let `w_0` be the longest element. It maps the simple root `i` to minus the simple root `st i`, so `-w_0 ω_i = ω_(st i)`, and `-w_0` maps `C` to `C`. So `W` and `-1` permute the vertices and the faces.
Each vector `y` of `V` is a combination with coefficients `≥ 0` of the vertices of a face: take `w` with `w y` in `C`; then `w y` is the sum of the `(α_j, w y) ω_j`. The coefficients are unique: let `z` be such a sum over the face `s` with `w_1`, and over the face `t` with `w_2`. Then `g = w_2 w_1^(-1)` maps the point `x = w_1 z` of `C` to the point `w_2 z` of `C`, so `g x = x`, and `g` is in the parabolic subgroup of the walls of `x`. If the vertex `u = w_1^(-1) ω_j` has the coefficient `a_u > 0` in the first sum, then `(α_j, x) = a_u > 0`, so `g` fixes `ω_j`, `w_2 u = ω_j`, and the coefficient of `u` in the second sum is `(α_j, w_2 z) = (α_j, x) = a_u`. So the two sums are equal.
So the realization of the complex is, with the group action, homeomorphic to the space of the rays of `V` without `0` (theorem `cplx_ray` of the module on the period cone), and that space to the unit sphere by `z ↦ z/|z|`.

FIDELITY. `RealSphere M` is the unit sphere of `V` as a subset of `V_ℂ = B → ℂ`, the set of the `x` with real coordinates and `⟨x, x⟩ = 1` (module RealQuadric; its theorem `sphere_retract` is the retraction, which commutes with `W`, `-1` and the conjugation). `GG cs 2` is `W × {1, -1}`, acting on `V_ℂ`. The theorem gives a finite simplicial complex `L` (`F1.IsComplex`: a finite set of finite sets of vertices, with the empty set, closed under subsets) on a finite set of vertices with an action of the group that keeps `L`, vectors `ρ v`, different for different vertices, and a homeomorphism `e` from the realization `|L|` to the sphere that commutes with the group and is `Σ x_v ρ_v` divided by its length. The realization `HXP3T95HT.R L` is the set of the barycentric coordinates with support in a face. `W` is a finite irreducible Coxeter group, as in the paper.

Reader verdict:
- `MilnorFibres.SphereComplex.sphere_complex`: WEAKER, Section 1.1, paragraph after Theorem 1.2: "the unit sphere S(V), which the mirrors cut into the Coxeter complex of W, is a retract of the quadric": Some finite complex with an equivariant homeomorphism to S(V); missing: that it is the Coxeter complex cut out by the mirrors, and that the sphere is a retract of the quadric.
The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.SphereComplex
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open N3REC HXP3T95HT
open LOC6Z (bil)
open MILROT (GG gg_smul cjv cjv_smul cjv_W)
open MilnorFibres.PeriodCone MilnorFibres.RealQuadric
attribute [local instance high] Finset.decidableDforallFinset
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
local notation "bf" => F16.CoxeterMatrix.geometricForm M
local notation "ro" => F16.CoxeterSystem.geometricRepresentation cs

theorem reV_cv (y : B →₀ ℝ) : reV (cv y : B → ℂ) = y := by ext i; exact Complex.ofReal_re _
theorem reV_neg (z : B → ℂ) : reV (-z) = -reV z := by ext i; exact Complex.neg_re _
theorem reV_smul (r : ℝ) (z : B → ℂ) : reV (r • z) = r • reV z := by
  ext i; change (r • z i).re = r * (z i).re; rw [Complex.real_smul, Complex.re_ofReal_mul]
/-- the real parts, as a linear map -/
def rL : (B → ℂ) →ₗ[ℝ] (B →₀ ℝ) := ⟨⟨reV, fun x y => by ext i; exact Complex.add_re _ _⟩, reV_smul⟩
/-- the inclusion of `V`, as a linear map -/
def cL : (B →₀ ℝ) →ₗ[ℝ] (B → ℂ) := ⟨⟨fun y => cv y, fun x y => funext fun i => Complex.ofReal_add _ _⟩, fun r y => funext fun i => by change ((r * y i : ℝ) : ℂ) = r • (y i : ℂ); rw [Complex.ofReal_mul, Complex.real_smul]⟩
theorem real_eq {z : B → ℂ} (h : cjv z = z) : z = cv (reV z) := funext fun i => (Complex.conj_eq_iff_re.1 (congrFun h i)).symm
theorem cj_cv (y : B →₀ ℝ) : cjv (cv y : B → ℂ) = cv y := funext fun i => Complex.conj_ofReal _
theorem cv_neg (y : B →₀ ℝ) : (cv (-y) : B → ℂ) = -cv y := funext fun i => Complex.ofReal_neg _
theorem rg (w : W) (z : B → ℂ) : reV (LINEZ.gC cs w z) = ro w (reV z) := (gC_split cs w z).1
theorem ro_mul (w w' : W) (y : B →₀ ℝ) : ro (w * w') y = ro w (ro w' y) := by rw [map_mul]; rfl
theorem ro_inv (w : W) (y : B →₀ ℝ) : ro w⁻¹ (ro w y) = y := by rw [← ro_mul, inv_mul_cancel, map_one]; rfl
theorem ro_inv' (w : W) (y : B →₀ ℝ) : ro w (ro w⁻¹ y) = y := by rw [← ro_mul, mul_inv_cancel, map_one]; rfl
theorem gC_inj (w : W) {x y : B → ℂ} (h : LINEZ.gC cs w x = LINEZ.gC cs w y) : x = y := by
  have := congrArg (LINEZ.gC cs w⁻¹) h
  rwa [← LINEZ.gC_mul, ← LINEZ.gC_mul, inv_mul_cancel, LINEZ.gC_one, LINEZ.gC_one] at this

theorem pm (u : rootsOfUnity 2 ℂ) : ((u : ℂˣ) : ℂ) = 1 ∨ ((u : ℂˣ) : ℂ) = -1 := by
  have h := u.2
  rw [mem_rootsOfUnity] at h
  have h1 : ((u : ℂˣ) : ℂ) ^ 2 = 1 := by simpa using congrArg Units.val h
  have h2 : (((u : ℂˣ) : ℂ) - 1) * (((u : ℂˣ) : ℂ) + 1) = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left

/-- the vertices: the vectors `w ω_i` -/
def Vt (ω : B → B →₀ ℝ) : Type := {z : B → ℂ // ∃ w : W, ∃ i, z = cv (ro w (ω i))}
instance (ω : B → B →₀ ℝ) : _root_.Finite (Vt cs ω) := by
  refine Finite.of_surjective (fun p : W × B => (⟨_, p.1, p.2, rfl⟩ : Vt cs ω)) ?_
  rintro ⟨_, w, i, rfl⟩; exact ⟨(w, i), rfl⟩
instance (ω : B → B →₀ ℝ) : Fintype (Vt cs ω) := Fintype.ofFinite _
instance (ω : B → B →₀ ℝ) : DecidableEq (Vt cs ω) := Classical.decEq _

/-- `W × {1, -1}` acts on the vertices -/
@[reducible] def actV (ω : B → B →₀ ℝ) (hn : ∀ i, ∃ w : W, ∃ j, -ω i = ro w (ω j)) : MulAction (GG cs 2) (Vt cs ω) where
  smul g v := ⟨g • v.1, by
    obtain ⟨w, i, h⟩ := v.2
    rw [gg_smul, h, LINEZ.gC_cv, ← ro_mul]
    rcases pm g.2 with h1 | h1
    · exact ⟨_, _, by rw [h1, one_smul]⟩
    · obtain ⟨w', j, h2⟩ := hn i
      refine ⟨g.1 * w * w', j, ?_⟩
      rw [h1, neg_one_smul, ← cv_neg, ← map_neg, h2, ← ro_mul]⟩
  one_smul v := Subtype.ext (one_smul (GG cs 2) v.1)
  mul_smul g g' v := Subtype.ext (mul_smul g g' v.1)

/-- `w z` is in the closed chamber -/
def Cha (w : W) (z : B → ℂ) : Prop := ∀ i, 0 ≤ bf (simpleRoot i) (reV (LINEZ.gC cs w z))

open Classical in
/-- the faces: the sets of vertices in one closed chamber -/
def Ls (ω : B → B →₀ ℝ) : Finset (Finset (Vt cs ω)) := Finset.univ.filter fun s => ∃ w : W, ∀ v ∈ s, Cha cs w v.1
theorem mem_Ls {ω : B → B →₀ ℝ} {s : Finset (Vt cs ω)} : s ∈ Ls cs ω ↔ ∃ w : W, ∀ v ∈ s, Cha cs w v.1 := by simp [Ls]

variable {ω : B → B →₀ ℝ} (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)

include hω in
theorem om_cl (i : B) : ∀ j, 0 ≤ bf (simpleRoot j) (ω i) := fun j => by rw [hω]; split_ifs <;> norm_num

include cs in
theorem ext_bf {x y : B →₀ ℝ} (h : ∀ j, bf (simpleRoot j) x = bf (simpleRoot j) y) : x = y := by
  by_contra hne
  have h1 := F16.Glue.geometricForm_pos cs (x - y) (sub_ne_zero.2 hne)
  have h2 : ∀ u, bf u (x - y) = 0 := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
    | single i r =>
      have : (Finsupp.single i r : B →₀ ℝ) = r • simpleRoot i := by ext k; simp [simpleRoot, Finsupp.single_apply]
      rw [this, map_smul, LinearMap.smul_apply, map_sub, h i, sub_self, smul_zero]
  rw [h2] at h1; exact lt_irrefl _ h1

include hω in
theorem wv {w : W} (v : Vt cs ω) (h : Cha cs w v.1) : ∃ j, LINEZ.gC cs w v.1 = cv (ω j) := by
  obtain ⟨w', i, e⟩ := v.2
  refine ⟨i, ?_⟩
  unfold Cha at h
  rw [e, LINEZ.gC_cv, ← ro_mul] at h ⊢
  have h1 : ro (w * w') (ω i) = ω i := F9.Glue.eq_of_mem_closedChamber cs (x := ω i) (w := w * w') (om_cl hω i) (fun j => by have := h j; rwa [reV_cv] at this)
  rw [h1]

include hω in
theorem pair {w : W} {s : Finset (Vt cs ω)} (hs : ∀ v ∈ s, Cha cs w v.1) {a : Vt cs ω → ℝ} (a0 : ∀ v, v ∉ s → a v = 0) {u : Vt cs ω} {j : B} (hu : LINEZ.gC cs w u.1 = cv (ω j)) :
    bf (simpleRoot j) (ro w (reV (∑ v, a v • v.1))) = a u := by
  have h1 : reV (∑ v, a v • v.1) = ∑ v, a v • reV v.1 := by
    change rL _ = _; rw [map_sum]; exact Finset.sum_congr rfl fun v _ => map_smul rL _ _
  rw [h1, map_sum, map_sum, Finset.sum_eq_single u (fun v _ hv => ?_) (fun h => (h (Finset.mem_univ u)).elim)]
  · rw [map_smul, map_smul, ← rg, hu, reV_cv, hω, if_pos rfl, smul_eq_mul, mul_one]
  · by_cases h2 : v ∈ s
    · obtain ⟨k, hk⟩ := wv cs hω v (hs v h2)
      rw [map_smul, map_smul, ← rg, hk, reV_cv, hω, if_neg, smul_zero]
      rintro rfl
      exact hv (Subtype.ext (gC_inj cs w (hk.trans hu.symm)))
    · rw [a0 v h2, zero_smul, map_zero, map_zero]

theorem cha_sum {w : W} {s : Finset (Vt cs ω)} (hs : ∀ v ∈ s, Cha cs w v.1) {a : Vt cs ω → ℝ} (ap : ∀ v, 0 ≤ a v) (a0 : ∀ v, v ∉ s → a v = 0) (j : B) :
    0 ≤ bf (simpleRoot j) (ro w (reV (∑ v, a v • v.1))) := by
  have h1 : reV (∑ v, a v • v.1) = ∑ v, a v • reV v.1 := by
    change rL _ = _; rw [map_sum]; exact Finset.sum_congr rfl fun v _ => map_smul rL _ _
  rw [h1, map_sum, map_sum]
  refine Finset.sum_nonneg fun v _ => ?_
  rw [map_smul, map_smul, smul_eq_mul]
  by_cases h2 : v ∈ s
  · exact mul_nonneg (ap v) (by rw [← rg]; exact hs v h2 j)
  · rw [a0 v h2, zero_mul]

include hω in
theorem uq1 {s t : Finset (Vt cs ω)} (hs : s ∈ Ls cs ω) (ht : t ∈ Ls cs ω) {a b : Vt cs ω → ℝ} (ap : ∀ v, 0 ≤ a v) (bp : ∀ v, 0 ≤ b v) (a0 : ∀ v, v ∉ s → a v = 0) (b0 : ∀ v, v ∉ t → b v = 0)
    (h : ∑ v, a v • v.1 = ∑ v, b v • v.1) (u : Vt cs ω) (hu : 0 < a u) : b u = a u := by
  obtain ⟨w1, h1⟩ := (mem_Ls cs).1 hs
  obtain ⟨w2, h2⟩ := (mem_Ls cs).1 ht
  have us : u ∈ s := by_contra fun h' => hu.ne' (a0 u h')
  obtain ⟨j, hj⟩ := wv cs hω u (h1 u us)
  let x := ro w1 (reV (∑ v, a v • v.1))
  have x1 : ∀ i, 0 ≤ bf (simpleRoot i) x := cha_sum cs h1 ap a0
  have e1 : ro (w2 * w1⁻¹) x = ro w2 (reV (∑ v, b v • v.1)) := by rw [ro_mul, ro_inv, h]
  have x2 : ∀ i, 0 ≤ bf (simpleRoot i) (ro (w2 * w1⁻¹) x) := by rw [e1]; exact cha_sum cs h2 bp b0
  have h3 : ro (w2 * w1⁻¹) x = x := F9.Glue.eq_of_mem_closedChamber cs (x := x) (w := w2 * w1⁻¹) x1 x2
  have h4 := (F9.Glue.fix_iff_mem_parabolic cs (x := x) x1 (w2 * w1⁻¹)).1 h3
  have h5 : bf (simpleRoot j) x = a u := pair cs hω h1 a0 hj
  have h6 : ro (w2 * w1⁻¹) (ω j) = ω j := (F9.Glue.fixer_fundamentalWeights cs (ω := ω) hω {i | bf (simpleRoot i) x = 0}ᶜ (w2 * w1⁻¹)).2 (by rw [compl_compl]; exact h4) j (fun h7 => hu.ne' (h5.symm.trans h7))
  have h7 : LINEZ.gC cs w2 u.1 = cv (ω j) := by
    have h8 : LINEZ.gC cs (w2 * w1⁻¹) (cv (ω j)) = cv (ω j) := by rw [LINEZ.gC_cv, h6]
    rw [← hj, ← LINEZ.gC_mul, inv_mul_cancel_right] at h8
    rw [h8, hj]
  rw [← pair cs hω h2 b0 h7, ← e1, h3, h5]

/-- the vectors of `V` that are not `0` -/
def Cr : SubMulAction (GG cs 2) (B → ℂ) := ⟨{z | z ≠ 0 ∧ cjv z = z}, fun g z hz => by
  refine ⟨fun h => hz.1 ?_, ?_⟩
  · have := congrArg (g⁻¹ • ·) h; simpa using this
  · rw [gg_smul, cjv_smul, cjv_W, hz.2]
    rcases pm g.2 with h | h <;> rw [h] <;> simp⟩

include hω in
theorem cover (z : B → ℂ) : z ∈ Cr cs ↔ z ≠ 0 ∧ ∃ s ∈ Ls cs ω, z ∈ F74.coneOf (fun v : Vt cs ω => v.1) s := by
  refine and_congr_right fun h0 => ⟨fun hz => ?_, ?_⟩
  · have hz := real_eq hz
    obtain ⟨w, hw⟩ := F9.Glue.exists_mem_closedChamber cs (reV z)
    haveI : Nonempty B := by by_contra hB; exact h0 (funext fun i => (hB ⟨i⟩).elim)
    let f : B → Vt cs ω := fun j => ⟨cv (ro w⁻¹ (ω j)), w⁻¹, j, rfl⟩
    have ff : ∀ j, LINEZ.gC cs w (f j).1 = cv (ω j) := fun j => by change LINEZ.gC cs w (cv _) = _; rw [LINEZ.gC_cv, ro_inv']
    have fi : Function.Injective f := fun i j h => by
      have h1 : (cv (ω i) : B → ℂ) = cv (ω j) := by rw [← ff, ← ff, h]
      have h2 := congrArg (fun z => bf (simpleRoot i) (reV z)) h1
      simp only [reV_cv, hω] at h2
      by_contra hne
      simp [hne] at h2
    have hc : ro w (reV z) = ∑ j, bf (simpleRoot j) (ro w (reV z)) • ω j := ext_bf cs fun k => by
      rw [map_sum, Finset.sum_eq_single k (fun j _ hj => by rw [map_smul, hω, if_neg hj.symm, smul_zero]) (fun h => (h (Finset.mem_univ k)).elim), map_smul, hω, if_pos rfl, smul_eq_mul, mul_one]
    have hw : ∀ i, 0 ≤ bf (simpleRoot i) (ro w (reV z)) := hw
    refine ⟨Finset.univ.image f, (mem_Ls cs).2 ⟨w, fun v hv j => ?_⟩, fun v => bf (simpleRoot (Function.invFun f v)) (ro w (reV z)), fun v _ => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      rw [ff, reV_cv]; exact om_cl hω i j
    · exact hw _
    · rw [Finset.sum_image fun i _ j _ h => fi h]
      have h1 : reV z = ∑ j, bf (simpleRoot j) (ro w (reV z)) • ro w⁻¹ (ω j) := by
        have := congrArg (ro w⁻¹) hc
        rw [ro_inv, map_sum] at this
        exact this.trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
      have h2 : z = cL (reV z) := hz
      conv_lhs => rw [h2, h1, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      change _ = bf (simpleRoot (Function.invFun f (f j))) (ro w (reV z)) • cv (ro w⁻¹ (ω j))
      rw [Function.leftInverse_invFun fi j]; rfl
  · rintro ⟨s, -, l, -, e⟩
    rw [e]
    funext i
    change (starRingEnd ℂ) ((∑ v ∈ s, l v • v.1) i) = _
    rw [Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨w, j, h⟩ := v.2
    rw [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, h]; congr 1; exact Complex.conj_ofReal _

/-- the length `⟨z, z⟩^(1/2)` of a real vector -/
def len (M : CoxeterMatrix B) (z : B → ℂ) : ℝ := √(2 * F16.CoxeterMatrix.geometricForm M (reV z) (reV z))
theorem len_c : Continuous (len M) := Real.continuous_sqrt.comp (continuous_const.mul (bf_cont reV fun i => Complex.continuous_re.comp (continuous_apply i)))
theorem len_smul {r : ℝ} (hr : 0 ≤ r) (z : B → ℂ) : len M (r • z) = r * len M z := by
  unfold len
  have h1 : bf (r • reV z) (r • reV z) = r * (r * bf (reV z) (reV z)) := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [reV_smul, h1, show 2 * (r * (r * bf (reV z) (reV z))) = r ^ 2 * (2 * bf (reV z) (reV z)) by ring, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
theorem len_G (g : GG cs 2) (z : B → ℂ) : len M (g • z) = len M z := by
  have h : bf (reV (g • z)) (reV (g • z)) = bf (reV z) (reV z) := by
    rw [gg_smul]
    rcases pm g.2 with h | h
    · rw [h, one_smul, rg, F16.Glue.geometricForm_geometricRepresentation]
    · rw [h, neg_one_smul, reV_neg, rg, map_neg, map_neg, LinearMap.neg_apply, neg_neg, F16.Glue.geometricForm_geometricRepresentation]
  unfold len; rw [h]
theorem len_pos {z : B → ℂ} (hz : z ∈ Cr cs) : 0 < len M z := by
  refine Real.sqrt_pos.2 (mul_pos two_pos (F16.Glue.geometricForm_pos cs _ fun h => hz.1 ?_))
  rw [real_eq hz.2, h]; funext i; exact Complex.ofReal_zero
theorem sph_iff {z : B → ℂ} (hz : cjv z = z) : z ∈ RealSphere M ↔ len M z = 1 := by
  have h1 : z ∈ Quad M ↔ 2 * bf (reV z) (reV z) = 1 := by
    have h2 := quad_iff (M := M) (reV z) 0
    have h3 : (cv (reV z) + Complex.I • cv (0 : B →₀ ℝ) : B → ℂ) = z := by
      conv_rhs => rw [real_eq hz]
      funext i; simp [cv_ap]
    rw [h3] at h2; simpa using h2
  unfold len
  rw [Real.sqrt_eq_one, ← h1]
  exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩

/-- **the unit sphere of `V` is a finite simplicial complex, with the group** -/
theorem sphere_complex (hM : F16.IsIrreducible M) (χ : Bicolouring cs) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : MulAction (GG cs 2) V) (L : Finset (Finset V)) (_ : GInv (GG cs 2) L) (ρ : V → B → ℂ) (e : HXP3T95HT.R L ≃ₜ RealSphere M),
      F1.IsComplex L ∧ Function.Injective ρ ∧ (∀ (g : GG cs 2) v, ρ (g • v) = g • ρ v) ∧ (∀ (g : GG cs 2) x, (e (g • x)).1 = g • (e x).1) ∧
        ∀ x, ∃ r : ℝ, 0 < r ∧ (e x).1 = r • ∑ v, x.1 v • ρ v := by
  classical
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  have hω : ∀ i j, bf (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  obtain ⟨st, hst, -⟩ := MilnorFibres.PeriodExistence.star_unique hM χ
  have si : Function.Injective st := fun i j h => by
    have h1 : ro (Fw χ χ.order) (simpleRoot i) = ro (Fw χ χ.order) (simpleRoot j) := by rw [hst, hst, h]
    have h2 := congrArg (ro (Fw χ χ.order)⁻¹) h1
    rw [ro_inv, ro_inv] at h2
    by_contra hne
    have := congrArg (fun y : B →₀ ℝ => y i) h2
    simp [simpleRoot, Finsupp.single_apply, Ne.symm hne] at this
  have ss : Function.Surjective st := Finite.surjective_of_injective si
  -- the longest element and minus one
  have lo : ∀ (i : B) (y : B →₀ ℝ), bf (simpleRoot (st i)) (-ro (Fw χ χ.order) y) = bf (simpleRoot i) y := fun i y => by
    have h1 : (simpleRoot (st i) : B →₀ ℝ) = -ro (Fw χ χ.order) (simpleRoot i) := by rw [hst, neg_neg]
    rw [h1, map_neg, map_neg, LinearMap.neg_apply, neg_neg, F16.Glue.geometricForm_geometricRepresentation]
  have hn : ∀ i, ∃ w : W, ∃ j, -ω i = ro w (ω j) := fun i => by
    refine ⟨(Fw χ χ.order)⁻¹, st i, ?_⟩
    have h1 : -ro (Fw χ χ.order) (ω i) = ω (st i) := ext_bf cs fun k => by
      obtain ⟨k, rfl⟩ := ss k
      rw [lo, hω, hω]; exact if_congr si.eq_iff.symm rfl rfl
    rw [← h1, map_neg, ro_inv]
  letI := actV cs ω hn
  have hc : F1.IsComplex (Ls cs ω) := ⟨(mem_Ls cs).2 ⟨1, fun v hv => (Finset.notMem_empty v hv).elim⟩, fun s hs t ht => by
    obtain ⟨w, hw⟩ := (mem_Ls cs).1 hs
    exact (mem_Ls cs).2 ⟨w, fun v hv => hw v (ht hv)⟩⟩
  haveI hG : GInv (GG cs 2) (Ls cs ω) := ⟨fun g s hs => by
    obtain ⟨w, hw⟩ := (mem_Ls cs).1 hs
    have h0 : ∀ v : Vt cs ω, (g • v).1 = g • v.1 := fun v => rfl
    rcases pm g.2 with h | h
    · refine (mem_Ls cs).2 ⟨w * g.1⁻¹, fun v hv i => ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      rw [h0, gg_smul, h, one_smul, ← LINEZ.gC_mul, inv_mul_cancel_right]; exact hw u hu i
    · refine (mem_Ls cs).2 ⟨Fw χ χ.order * (w * g.1⁻¹), fun v hv i => ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨i, rfl⟩ := ss i
      rw [h0, gg_smul, h, neg_one_smul, map_neg, ← LINEZ.gC_mul, mul_assoc, inv_mul_cancel_right, LINEZ.gC_mul, reV_neg, rg cs (Fw χ χ.order), lo]
      exact hw u hu i⟩
  have hρ : ∀ (g : GG cs 2) (v : Vt cs ω), (g • v).1 = g • v.1 := fun g v => rfl
  have UQ : ∀ s ∈ Ls cs ω, ∀ t ∈ Ls cs ω, ∀ a b : Vt cs ω → ℝ, (∀ v, 0 ≤ a v) → (∀ v, 0 ≤ b v) → (∀ v, v ∉ s → a v = 0) → (∀ v, v ∉ t → b v = 0) → ∑ v, a v • v.1 = ∑ v, b v • v.1 → a = b :=
    fun s hs t ht a b ap bp a0 b0 h => funext fun u => by
      rcases (ap u).lt_or_eq with h1 | h1
      · exact (uq1 cs hω hs ht ap bp a0 b0 h u h1).symm
      · rcases (bp u).lt_or_eq with h2 | h2
        · exact uq1 cs hω ht hs bp ap b0 a0 h.symm u h2
        · rw [← h1, ← h2]
  obtain ⟨F, hF, -⟩ := MILROT.cplx_he (G := GG cs 2) (L := Ls cs ω) (fun v => v.1) hρ hc.1 UQ (Cr cs) (cover cs hω)
  obtain ⟨e, he⟩ := cplx_ray (G := GG cs 2) (L := Ls cs ω) (fun v => v.1) hρ hc.1 UQ (Cr cs) (cover cs hω)
  have hC : ∀ x : HXP3T95HT.R (Ls cs ω), ∑ v, x.1 v • v.1 ∈ Cr cs := fun x => by rw [← hF x]; exact (F x).2
  have rr : ∀ (r : ℝ) (z : B → ℂ), r • z = (r : ℂ) • z := fun r z => (algebraMap_smul ℂ r z).symm
  have cr : ∀ (r : ℝ) {z : B → ℂ}, cjv z = z → cjv (r • z) = r • z := fun r z h => by rw [rr, cjv_smul, Complex.conj_ofReal, h]
  have nS : ∀ z : Cr cs, (len M z.1)⁻¹ • z.1 ∈ RealSphere M := fun z => by
    refine (sph_iff (cr _ z.2.2)).2 ?_
    rw [len_smul (inv_nonneg.2 (len_pos cs z.2).le), inv_mul_cancel₀ (len_pos cs z.2).ne']
  have Sn : ∀ z : RealSphere M, z.1 ∈ Cr cs := fun z => ⟨fun h => by
    have := (sph_iff z.2.2).1 z.2
    rw [h] at this; unfold len at this
    rw [show reV (0 : B → ℂ) = 0 from by ext i; exact Complex.zero_re] at this; simp at this, z.2.2⟩
  let n : Cr cs → RealSphere M := fun z => ⟨_, nS z⟩
  have nc : Continuous n := (((len_c.comp continuous_subtype_val).inv₀ fun z => (len_pos cs z.2).ne').smul continuous_subtype_val).subtype_mk _
  let k : Ray (Cr cs) ≃ₜ RealSphere M :=
    { toFun := Quotient.lift (s := raySet (Cr cs)) n (by
        rintro z z' ⟨r, hr, h⟩
        refine Subtype.ext ?_
        change (len M z.1)⁻¹ • z.1 = (len M z'.1)⁻¹ • z'.1
        rw [h, len_smul hr.le, smul_smul, mul_inv, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one])
      invFun := fun z => Ray.mk ⟨z.1, Sn z⟩
      left_inv := fun x => by
        induction x using Quotient.inductionOn with
        | _ z => exact Ray.eq.2 ⟨len M z.1, len_pos cs z.2, by change z.1 = len M z.1 • (len M z.1)⁻¹ • z.1; rw [smul_smul, mul_inv_cancel₀ (len_pos cs z.2).ne', one_smul]⟩
      right_inv := fun z => Subtype.ext (by change (len M z.1)⁻¹ • z.1 = z.1; rw [(sph_iff z.2.2).1 z.2, inv_one, one_smul])
      continuous_toFun := nc.quotient_lift _
      continuous_invFun := Ray.mk_c.comp (continuous_subtype_val.subtype_mk _) }
  have ek : ∀ x, ((e.trans k) x).1 = (len M (∑ v, x.1 v • v.1))⁻¹ • ∑ v, x.1 v • v.1 := fun x => by
    change (k (e x)).1 = _
    rw [he x (hC x)]; rfl
  have sg : ∀ (g : GG cs 2) (x : HXP3T95HT.R (Ls cs ω)), ∑ v, (g • x).1 v • v.1 = g • ∑ v, x.1 v • v.1 := fun g x => by
    change ∑ v, x.1 (g⁻¹ • v) • v.1 = _
    rw [Finset.smul_sum, ← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (Vt cs ω))]
    refine Finset.sum_congr rfl fun v _ => ?_
    change x.1 (g⁻¹ • g • v) • (g • v).1 = _
    rw [inv_smul_smul, hρ, ← smul_comm g]
  refine ⟨Vt cs ω, inferInstance, inferInstance, actV cs ω hn, Ls cs ω, hG, fun v => v.1, e.trans k, hc, Subtype.val_injective, hρ, fun g x => ?_, fun x => ⟨_, inv_pos.2 (len_pos cs (hC x)), ek x⟩⟩
  rw [ek, ek, sg, len_G, smul_comm g]
end MilnorFibres.SphereComplex
end
#print axioms MilnorFibres.SphereComplex.sphere_complex
