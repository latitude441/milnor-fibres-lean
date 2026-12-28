/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.SphereComplex

/-!
# After Theorem 1.2: the mirrors cut the unit sphere of `V` into the Coxeter complex, and the sphere is a retract of the quadric

PRINTED TEXT (Section 1.1, after Theorem 1.2): "The quadric retracts to this sphere: a point $y=a+\ii b$ with $a,b\in V$ moves along the positive multiples of $a+\ii(1-t)b$. [...] The same picture with $q=\id$ has the degree $D=2$, and it is the classical one: the unit sphere $S(V)$, which the mirrors cut into the Coxeter complex of $W$, is a retract of the quadric."

HAND PROOF. The complex, its vertices `w ω_i`, its faces (the sets of vertices in one closed chamber) and the homeomorphism `e` to the sphere are those of the theorem `sphere_complex`; its proof is repeated because the statement there does not name the vertices. New is the description of the open cells. Let `z(x) = ∑ x_v v`; `e(x)` is a positive multiple of `z(x)`.
(a) Let `x` and `y` have the same support. It is in a face `s`; let `w` map the vertices of `s` into the closed chamber. For a root `b` the root `w b` is a combination of the simple roots with coefficients all `≥ 0` or all `≤ 0`. So the numbers `(b, v) = (w b, w v)`, `v` in `s`, are all `≥ 0` or all `≤ 0`, and the sign of `(b, z(x)) = ∑ x_v (b, v)` depends only on the set of the `v` with `x_v > 0`. So it is the same for `y`.
(b) Let `(b, z(x))` and `(b, z(y))` have the same sign for each root `b`. Let `x_u > 0`, `s` a face that contains the support of `x`, and `w` as before. Then `w z(x)` is in the closed chamber, so `(α_i, w z(x)) = (w⁻¹α_i, z(x)) ≥ 0`, and the same holds for `p = w z(y)`. `w u = ω_j` for some `j`, and `(α_j, w z(x)) = x_u > 0`, so `(α_j, p) > 0`. Let `w'` belong in the same way to `y`. Then `g = w' w⁻¹` maps the point `p` of the closed chamber to a point of the closed chamber, so `g p = p`, `g` is in the parabolic subgroup of the walls of `p`, and `g ω_j = ω_j`. So `w' u = ω_j`, and `y_u = (α_j, w' z(y)) = (α_j, p) > 0`. By symmetry the supports are equal.
The retraction: for `x = a + ib` on the quadric `⟨a, a⟩ - ⟨b, b⟩ = 1` and `⟨a, b⟩ = 0`. For `0 ≤ t ≤ 1` the number `⟨a, a⟩ - t²⟨b, b⟩` is `≥ 1`, so the point `(a + itb)/(⟨a, a⟩ - t²⟨b, b⟩)^(1/2)` is on the quadric. For `t = 1` it is `x`, for `t = 0` it is real, and for real `x` it is `x`. (The theorem `sphere_retract` of the module RealQuadric has another path.)

FIDELITY. `RealSphere M` is `S(V)` as a subset of `V_ℂ = B → ℂ`: real coordinates and `⟨x, x⟩ = 1`. `Quad M` is the quadric `⟨x, x⟩ = 1` in `V_ℂ`. `GG cs 2` is `W × {1, -1}`. `reV` is the vector of the real parts; for a point of the sphere it is the point itself as a vector of `V`.
The theorem gives a finite simplicial complex `L` with a `W × {1, -1}`-equivariant homeomorphism `e` of its realization to `S(V)`, where `e(x)` is `∑ x_v ρ_v` divided by its length, such that: the vectors `ρ_v` are exactly the vectors `w ω_i`, `ω_i` the dual basis of the simple roots; a set of vertices is a face if and only if one `w` maps all its members into the closed chamber; and two points of `|L|` are in the same open simplex (the same coordinates are `0`) if and only if their images in `S(V)` have for each root `b` the same sign of `(b, ·)`, that is, they are on the same mirrors and on the same side of each other mirror. The last clause says that the open simplices are the pieces into which the mirrors cut the sphere; this complex of pieces is the Coxeter complex.
Last clause: a homotopy `H` of the quadric in itself along the printed paths (`H t (a + ib)` is a positive multiple of `a + itb`) with `H 1 = id`, `H 0` in the sphere, `H t` the identity on the sphere, which commutes with `W`, `-1` and the conjugation (the parameter of the print is `1 - t`). `W` finite irreducible. No cited theorem.

Reader verdicts:
- `MilnorFibres.CoxeterSphere.coxeter_sphere`: STRONGER, Section 1.1, the sentence after Theorem 1.2 (sphere, Coxeter complex, retract of the quadric): It gives the triangulation of S(V) by the Coxeter complex (cells = sign patterns of the roots) and the retraction along the positive multiples of a+i(1-t)b (Lean runs t backwards); it adds the compatibility with W, -1 and the conjugation.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.CoxeterSphere
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open N3REC HXP3T95HT
open LOC6Z (bil)
open MILROT (GG gg_smul cjv cjv_smul cjv_W)
open MilnorFibres.PeriodCone MilnorFibres.RealQuadric MilnorFibres.SphereComplex
attribute [local instance high] Finset.decidableDforallFinset
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
local notation "bf" => F16.CoxeterMatrix.geometricForm M
local notation "ro" => F16.CoxeterSystem.geometricRepresentation cs

theorem sgn_sum {V : Type} [Fintype V] {a b c : V → ℝ} (a0 : ∀ v, 0 ≤ a v) (b0 : ∀ v, 0 ≤ b v) (h : ∀ v, a v = 0 ↔ b v = 0) (hc : ∀ v, a v ≠ 0 → 0 ≤ c v) :
    SignType.sign (∑ v, a v * c v) = SignType.sign (∑ v, b v * c v) := by
  have k : ∀ {a b : V → ℝ}, (∀ v, 0 ≤ a v) → (∀ v, 0 ≤ b v) → (∀ v, a v = 0 ↔ b v = 0) → (∀ v, a v ≠ 0 → 0 ≤ c v) → 0 < ∑ v, a v * c v → 0 < ∑ v, b v * c v := fun {a b} a0 b0 h hc h1 => by
    have p : ∀ v, 0 ≤ b v * c v := fun v => by
      by_cases hv : a v = 0
      · rw [(h v).1 hv, zero_mul]
      · exact mul_nonneg (b0 v) (hc v hv)
    obtain ⟨v, -, hv⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : V => (0 : ℝ)) (g := fun v => a v * c v) (by simpa using h1)
    have hv1 : a v ≠ 0 := fun h => by simp [h] at hv
    have hv2 : 0 < c v := (hc v hv1).lt_of_ne fun h => by simp [← h] at hv
    exact lt_of_lt_of_le (mul_pos ((b0 v).lt_of_ne fun h' => hv1 ((h v).2 h'.symm)) hv2) (Finset.single_le_sum (fun v _ => p v) (Finset.mem_univ v))
  have n1 : 0 ≤ ∑ v, a v * c v := Finset.sum_nonneg fun v _ => by
    by_cases hv : a v = 0
    · rw [hv, zero_mul]
    · exact mul_nonneg (a0 v) (hc v hv)
  have hc' : ∀ v, b v ≠ 0 → 0 ≤ c v := fun v hv => hc v fun h' => hv ((h v).1 h')
  have n2 : 0 ≤ ∑ v, b v * c v := Finset.sum_nonneg fun v _ => by
    by_cases hv : b v = 0
    · rw [hv, zero_mul]
    · exact mul_nonneg (b0 v) (hc' v hv)
  rcases n1.lt_or_eq with h1 | h1
  · rw [sign_pos h1, sign_pos (k a0 b0 h hc h1)]
  · rcases n2.lt_or_eq with h2 | h2
    · exact absurd h1 (k b0 a0 (fun v => (h v).symm) hc' h2).ne
    · rw [← h1, ← h2]

theorem bf_sum {ω : B → B →₀ ℝ} (b : B →₀ ℝ) (a : Vt cs ω → ℝ) : bf b (reV (∑ v, a v • v.1)) = ∑ v, a v * bf b (reV v.1) := by
  have h1 : reV (∑ v, a v • v.1) = ∑ v, a v • reV v.1 := by
    change rL _ = _; rw [map_sum]; exact Finset.sum_congr rfl fun v _ => map_smul rL _ _
  rw [h1, map_sum]; exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]

/-- a nonnegative combination of simple roots is nonnegative on the closed chamber -/
theorem nn_cha {u y : B →₀ ℝ} (hu : IsNonneg u) (hy : ∀ i, 0 ≤ bf (simpleRoot i) y) : 0 ≤ bf u y := by
  have e : u = ∑ i, u i • simpleRoot i := by ext j; simp [simpleRoot, Finsupp.single_apply]
  rw [e, map_sum, LinearMap.sum_apply]
  exact Finset.sum_nonneg fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_nonneg (hu i) (hy i)

theorem mv_bf (w : W) (b y : B →₀ ℝ) : bf (ro w b) (ro w y) = bf b y := F16.Glue.geometricForm_geometricRepresentation cs w b y

variable {ω : B → B →₀ ℝ} (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)

/-- (a): the signs depend only on the support -/
theorem sgn_of_supp {s : Finset (Vt cs ω)} (hs : s ∈ Ls cs ω) {a a' : Vt cs ω → ℝ} (ap : ∀ v, 0 ≤ a v) (ap' : ∀ v, 0 ≤ a' v) (a0 : ∀ v, v ∉ s → a v = 0) (h : ∀ v, a v = 0 ↔ a' v = 0) {b : B →₀ ℝ} (hb : b ∈ roots cs) :
    SignType.sign (bf b (reV (∑ v, a v • v.1))) = SignType.sign (bf b (reV (∑ v, a' v • v.1))) := by
  obtain ⟨w, hw⟩ := (mem_Ls cs).1 hs
  have hv : ∀ v ∈ s, ∀ i, 0 ≤ bf (simpleRoot i) (ro w (reV v.1)) := fun v hv i => by have := hw v hv i; rwa [SphereComplex.rg] at this
  rw [bf_sum, bf_sum]
  obtain ⟨u, hu, h1 | h1⟩ := LINEZ.root_sign cs (F16.Glue.geometricRepresentation_mem_roots cs w hb)
  · refine sgn_sum ap ap' h fun v hv' => ?_
    rw [← mv_bf cs w, h1]; exact nn_cha hu (hv v (by_contra fun h' => hv' (a0 v h')))
  · have k := sgn_sum (c := fun v => -bf b (reV v.1)) ap ap' h fun v hv' => by
      rw [← mv_bf cs w, h1, map_neg, LinearMap.neg_apply, neg_neg]; exact nn_cha hu (hv v (by_contra fun h' => hv' (a0 v h')))
    simp only [mul_neg, Finset.sum_neg_distrib, Left.sign_neg] at k
    exact neg_injective k

include hω in
/-- (b): the signs determine the support -/
theorem supp_of_sgn {s t : Finset (Vt cs ω)} (hs : s ∈ Ls cs ω) (ht : t ∈ Ls cs ω) {a a' : Vt cs ω → ℝ} (ap : ∀ v, 0 ≤ a v) (ap' : ∀ v, 0 ≤ a' v) (a0 : ∀ v, v ∉ s → a v = 0) (a0' : ∀ v, v ∉ t → a' v = 0)
    (h : ∀ b ∈ roots cs, SignType.sign (bf b (reV (∑ v, a v • v.1))) = SignType.sign (bf b (reV (∑ v, a' v • v.1)))) (u : Vt cs ω) (hu : 0 < a u) : 0 < a' u := by
  obtain ⟨w1, h1⟩ := (mem_Ls cs).1 hs
  obtain ⟨w2, h2⟩ := (mem_Ls cs).1 ht
  have us : u ∈ s := by_contra fun h' => hu.ne' (a0 u h')
  obtain ⟨j, hj⟩ := wv cs hω u (h1 u us)
  have h' : ∀ i, SignType.sign (bf (simpleRoot i) (ro w1 (reV (∑ v, a v • v.1)))) = SignType.sign (bf (simpleRoot i) (ro w1 (reV (∑ v, a' v • v.1)))) := fun i => by
    have e : ∀ y : B →₀ ℝ, bf (simpleRoot i) (ro w1 y) = bf (ro w1⁻¹ (simpleRoot i)) y := fun y => by rw [← mv_bf cs w1⁻¹ (simpleRoot i), ro_inv]
    rw [e, e]
    exact h _ (F16.Glue.geometricRepresentation_mem_roots cs _ (((CLHREAL.mem_PR (cs := cs)).1 (CLHREAL.simple_PR cs i)).1))
  let x := ro w1 (reV (∑ v, a' v • v.1))
  have x1 : ∀ i, 0 ≤ bf (simpleRoot i) x := fun i => by
    have h3 := cha_sum cs h1 ap a0 i
    rw [← sign_nonneg_iff] at h3 ⊢
    rw [← h' i]; exact h3
  have hx : 0 < bf (simpleRoot j) x := by
    have h3 : 0 < bf (simpleRoot j) (ro w1 (reV (∑ v, a v • v.1))) := by rw [pair cs hω h1 a0 hj]; exact hu
    rw [← sign_eq_one_iff] at h3 ⊢
    rw [← h' j]; exact h3
  have e1 : ro (w2 * w1⁻¹) x = ro w2 (reV (∑ v, a' v • v.1)) := by rw [ro_mul, ro_inv]
  have x2 : ∀ i, 0 ≤ bf (simpleRoot i) (ro (w2 * w1⁻¹) x) := by rw [e1]; exact cha_sum cs h2 ap' a0'
  have h3 : ro (w2 * w1⁻¹) x = x := F9.Glue.eq_of_mem_closedChamber cs (x := x) (w := w2 * w1⁻¹) x1 x2
  have h4 := (F9.Glue.fix_iff_mem_parabolic cs (x := x) x1 (w2 * w1⁻¹)).1 h3
  have h6 : ro (w2 * w1⁻¹) (ω j) = ω j := (F9.Glue.fixer_fundamentalWeights cs (ω := ω) hω {i | bf (simpleRoot i) x = 0}ᶜ (w2 * w1⁻¹)).2 (by rw [compl_compl]; exact h4) j (fun h7 => hx.ne' h7)
  have h7 : LINEZ.gC cs w2 u.1 = cv (ω j) := by
    have h8 : LINEZ.gC cs (w2 * w1⁻¹) (cv (ω j)) = cv (ω j) := by rw [LINEZ.gC_cv, h6]
    rw [← hj, ← LINEZ.gC_mul, inv_mul_cancel_right] at h8
    rw [h8, hj]
  rw [← pair cs hω h2 a0' h7, ← e1, h3]; exact hx

/-- the factor that brings `a + i t b` back to the quadric -/
def nf (M : CoxeterMatrix B) (t : ℝ) (x : B → ℂ) : ℝ := (√(2 * F16.CoxeterMatrix.geometricForm M (reV x) (reV x) - t ^ 2 * (2 * F16.CoxeterMatrix.geometricForm M (imV x) (imV x))))⁻¹
/-- `a + ib` moves along the positive multiples of `a + itb` -/
def Hp (M : CoxeterMatrix B) (t : ℝ) (x : B → ℂ) : B → ℂ := nf M t x • (cv (reV x) + Complex.I • cv (t • imV x))

/-- **the retraction of the quadric to the sphere along the printed paths** -/
theorem retract : ∃ H : ℝ → (B → ℂ) → B → ℂ, ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Quad M) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Quad M, H t x ∈ Quad M ∧ ∃ r : ℝ, 0 < r ∧ H t x = r • (cv (reV x) + Complex.I • cv (t • imV x))) ∧
      (∀ x ∈ Quad M, H 1 x = x) ∧ (∀ x ∈ Quad M, H 0 x ∈ RealSphere M) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ RealSphere M, H t x = x) ∧
      (∀ (w : W) t x, H t (LINEZ.gC cs w x) = LINEZ.gC cs w (H t x)) ∧ (∀ t x, H t (-x) = -H t x) ∧ ∀ t x, H t (cjv x) = cjv (H t x) := by
  have po : ∀ v : B →₀ ℝ, 0 ≤ bf v v := CLBOUND.bf_nonneg cs
  have q1 : ∀ x ∈ Quad M, 2 * bf (reV x) (reV x) - 2 * bf (imV x) (imV x) = 1 ∧ bf (reV x) (imV x) = 0 := fun x hx => by
    rw [split x] at hx; exact (quad_iff _ _).1 hx
  have real : ∀ v : B →₀ ℝ, cjv (cv v : B → ℂ) = cv v := fun v => funext fun i => Complex.conj_ofReal _
  have im0 : ∀ x : B → ℂ, cjv x = x → imV x = 0 := fun x hx => by
    ext i; exact Complex.conj_eq_iff_im.1 (congrFun hx i)
  have ps : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Quad M, 0 < 2 * bf (reV x) (reV x) - t ^ 2 * (2 * bf (imV x) (imV x)) := fun t ht x hx => by
    have h1 := (q1 x hx).1
    have h2 := po (imV x)
    have h3 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
    nlinarith
  have eH : ∀ t x, Hp M t x = cv (nf M t x • reV x) + Complex.I • cv ((nf M t x * t) • imV x) := fun t x => by
    unfold Hp; funext i; simp [cv_ap]; ring
  have hQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Quad M, Hp M t x ∈ Quad M := fun t ht x hx => by
    rw [eH]
    refine (quad_iff _ _).2 ⟨?_, ?_⟩
    · have h4 : nf M t x ^ 2 * (2 * bf (reV x) (reV x) - t ^ 2 * (2 * bf (imV x) (imV x))) = 1 := by
        unfold nf; rw [inv_pow, Real.sq_sqrt (ps t ht x hx).le, inv_mul_cancel₀ (ps t ht x hx).ne']
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      linear_combination h4
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, (q1 x hx).2, mul_zero]
  have h0 : ∀ x : B → ℂ, Hp M 0 x = cv (nf M 0 x • reV x) := fun x => by rw [eH, mul_zero, zero_smul]; funext i; simp [cv_ap]
  refine ⟨Hp M, ?_, fun t ht x hx => ⟨hQ t ht x hx, _, inv_pos.2 (Real.sqrt_pos.2 (ps t ht x hx)), rfl⟩, fun x hx => ?_, fun x hx => ⟨hQ 0 ⟨le_rfl, zero_le_one⟩ x hx, by rw [h0]; exact real _⟩, fun t ht x hx => ?_, fun w t x => ?_, fun t x => ?_, fun t x => ?_⟩
  · have c1 : ∀ i, Continuous fun x : B → ℂ => reV x i := fun i => Complex.continuous_re.comp (continuous_apply i)
    have c2 : ∀ i, Continuous fun x : B → ℂ => imV x i := fun i => Complex.continuous_im.comp (continuous_apply i)
    have c3 := bf_cont (M := M) reV c1
    have c4 := bf_cont (M := M) imV c2
    have c5 : ContinuousOn (fun p : ℝ × (B → ℂ) => nf M p.1 p.2) (Icc 0 1 ×ˢ Quad M) := by
      unfold nf
      refine ContinuousOn.inv₀ (Real.continuous_sqrt.comp ((continuous_const.mul (c3.comp continuous_snd)).sub ((continuous_fst.pow 2).mul (continuous_const.mul (c4.comp continuous_snd))))).continuousOn fun p hp => ?_
      exact (Real.sqrt_pos.2 (ps p.1 hp.1 p.2 hp.2)).ne'
    refine continuousOn_pi.2 fun i => ?_
    have e : (fun p : ℝ × (B → ℂ) => Function.uncurry (Hp M) p i) = fun p => ((nf M p.1 p.2 : ℝ) : ℂ) * (((reV p.2 i : ℝ) : ℂ) + Complex.I * ((p.1 * imV p.2 i : ℝ) : ℂ)) := by
      funext p; change (nf M p.1 p.2 • (cv (reV p.2) + Complex.I • cv (p.1 • imV p.2)) : B → ℂ) i = _; rw [Pi.smul_apply, Complex.real_smul]; rfl
    rw [e]
    refine (Complex.continuous_ofReal.comp_continuousOn c5).mul (Continuous.continuousOn ?_)
    exact (Complex.continuous_ofReal.comp ((c1 i).comp continuous_snd)).add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fst.mul ((c2 i).comp continuous_snd))))
  · have h3 : nf M 1 x = 1 := by unfold nf; rw [one_pow, one_mul, (q1 x hx).1, Real.sqrt_one, inv_one]
    unfold Hp; rw [h3, one_smul, one_smul]; exact (split x).symm
  · have h1 := im0 x hx.2
    have h2 := (q1 x hx.1).1
    have h3 : nf M t x = 1 := by
      unfold nf; rw [h1] at h2 ⊢
      simp only [map_zero, mul_zero, sub_zero] at h2 ⊢
      rw [h2, Real.sqrt_one, inv_one]
    unfold Hp; rw [h3, h1, one_smul, smul_zero]; conv_rhs => rw [split x, h1]
  · obtain ⟨h1, h2⟩ := gC_split cs w x
    have h3 : nf M t (LINEZ.gC cs w x) = nf M t x := by
      unfold nf; rw [h1, h2, F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_geometricRepresentation]
    rw [eH, eH, h3, h1, h2, map_add, map_smul, LINEZ.gC_cv, LINEZ.gC_cv, map_smul, map_smul]
  · have h1 : reV (-x) = -reV x := by ext i; rfl
    have h2 : imV (-x) = -imV x := by ext i; rfl
    have h3 : nf M t (-x) = nf M t x := by unfold nf; rw [h1, h2]; simp
    rw [eH, eH, h3, h1, h2]; funext i; simp [cv_ap]; ring
  · have h1 : reV (cjv x) = reV x := by ext i; exact Complex.conj_re _
    have h2 : imV (cjv x) = -imV x := by ext i; exact Complex.conj_im _
    have h3 : nf M t (cjv x) = nf M t x := by unfold nf; rw [h1, h2]; simp
    rw [eH, eH, h3, h1, h2]; funext i; simp [cv_ap, cjv]

/-- **the mirrors cut the unit sphere into the Coxeter complex, and the sphere is a retract of the quadric** -/
theorem coxeter_sphere (hM : F16.IsIrreducible M) (χ : Bicolouring cs) :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : MulAction (GG cs 2) V) (L : Finset (Finset V)) (_ : GInv (GG cs 2) L) (ρ : V → B → ℂ) (e : HXP3T95HT.R L ≃ₜ RealSphere M),
      F1.IsComplex L ∧ Function.Injective ρ ∧ (∀ (g : GG cs 2) v, ρ (g • v) = g • ρ v) ∧ (∀ (g : GG cs 2) x, (e (g • x)).1 = g • (e x).1) ∧
        (∀ x, ∃ r : ℝ, 0 < r ∧ (e x).1 = r • ∑ v, x.1 v • ρ v) ∧
        -- the vertices are the `w ω_i`, the faces the sets of vertices in one closed chamber
        (∃ ω : B → B →₀ ℝ, (∀ i j, bf (simpleRoot j) (ω i) = if j = i then 1 else 0) ∧ Set.range ρ = {z | ∃ w : W, ∃ i, z = cv (ro w (ω i))}) ∧
        (∀ s, s ∈ L ↔ ∃ w : W, ∀ v ∈ s, ∀ i, 0 ≤ bf (simpleRoot i) (reV (LINEZ.gC cs w (ρ v)))) ∧
        -- the open simplices are the pieces into which the mirrors cut the sphere
        ∀ x y, (∀ v, x.1 v = 0 ↔ y.1 v = 0) ↔ ∀ b ∈ roots cs, SignType.sign (bf b (reV (e x).1)) = SignType.sign (bf b (reV (e y).1))) ∧
    -- the retraction
    ∃ H : ℝ → (B → ℂ) → B → ℂ, ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Quad M) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Quad M, H t x ∈ Quad M ∧ ∃ r : ℝ, 0 < r ∧ H t x = r • (cv (reV x) + Complex.I • cv (t • imV x))) ∧
      (∀ x ∈ Quad M, H 1 x = x) ∧ (∀ x ∈ Quad M, H 0 x ∈ RealSphere M) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ RealSphere M, H t x = x) ∧
      (∀ (w : W) t x, H t (LINEZ.gC cs w x) = LINEZ.gC cs w (H t x)) ∧ (∀ t x, H t (-x) = -H t x) ∧ ∀ t x, H t (cjv x) = cjv (H t x) := by
  refine ⟨?_, retract cs⟩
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
  refine ⟨Vt cs ω, inferInstance, inferInstance, actV cs ω hn, Ls cs ω, hG, fun v => v.1, e.trans k, hc, Subtype.val_injective, hρ, fun g x => ?_, fun x => ⟨_, inv_pos.2 (len_pos cs (hC x)), ek x⟩,
    ⟨ω, hω, Subtype.range_coe_subtype⟩, fun s => mem_Ls cs, fun x y => ?_⟩
  rotate_left
  · have sr : ∀ (b : B →₀ ℝ) (x : HXP3T95HT.R (Ls cs ω)), SignType.sign (bf b (reV ((e.trans k) x).1)) = SignType.sign (bf b (reV (∑ v, x.1 v • v.1))) := fun b x => by
      rw [ek, reV_smul, map_smul, smul_eq_mul, sign_mul, sign_pos (inv_pos.2 (len_pos cs (hC x))), one_mul]
    obtain ⟨x0, -, s, hs, x1⟩ := mem_co.1 x.2
    obtain ⟨y0, -, t, ht, y1⟩ := mem_co.1 y.2
    constructor
    · intro h b hb
      rw [sr, sr]; exact sgn_of_supp cs hs x0 y0 x1 h hb
    · intro h v
      have h' : ∀ b ∈ roots cs, SignType.sign (bf b (reV (∑ v, x.1 v • v.1))) = SignType.sign (bf b (reV (∑ v, y.1 v • v.1))) := fun b hb => by rw [← sr, ← sr]; exact h b hb
      constructor
      · intro hv; by_contra hv'
        exact (supp_of_sgn cs hω ht hs y0 x0 y1 x1 (fun b hb => (h' b hb).symm) v ((y0 v).lt_of_ne fun h => hv' h.symm)).ne' hv
      · intro hv; by_contra hv'
        exact (supp_of_sgn cs hω hs ht x0 y0 x1 y1 h' v ((x0 v).lt_of_ne fun h => hv' h.symm)).ne' hv
  rw [ek, ek, sg, len_G, smul_comm g]
end MilnorFibres.CoxeterSphere
end
#print axioms MilnorFibres.CoxeterSphere.coxeter_sphere
