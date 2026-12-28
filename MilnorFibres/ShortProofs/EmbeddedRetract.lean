/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.RotationArcs
import MilnorFibres.ShortProofs.Criterion
import Library.MilnorLevels.LevelOneFree

/-!
# Theorem 4.1 (3) and (4) with the cone C_1 itself, for every level m ≥ 1, so at the level one

SOURCE. Theorem 4.1 (3), (4) and Remark 9.3 of the paper on parking complexes and Milnor fibres. The remark gives parts (1) and (2) at the level one. The rotation arcs of the pairs `(A, A)`, which span cones by `MilnorFibres.RotationArcs.self_cone`, give the step for the parts (3) and (4).

STATEMENT. Let `m ≥ 1`, `D = mh+2`.
(`first_part`) For `x ∈ C_1` and `|β| ≤ α = π/D` the first part of `e^{iβ} x` in the fan is `(sin(α-|β|)/sin α) x`.
Let `P_0` be a `W`-invariant form of degree `D` with `Re P_0 > 0` on `C_1` without `0`.
(3) For each good form `P` of degree `D` with `Re P > 0` on `C_1` without `0` the set `A_P = {P(x)^{-1/D} x : x ∈ C_1, x ≠ 0}` is closed in `{P = 1}`, and it is a strong deformation retract of `{P = 1}` by a homotopy that
commutes with `W × μ_D`.
(4) For each good form `Q` of degree `D` and each of the two signs the fibre `{Q = 1}` contains a closed stable subset that is `W × μ_D`-homeomorphic to `|Δ|`, on which `e^{2πi/D}` acts as `R^{±1}`, and that is a strong
deformation retract of `{Q = 1}` by a homotopy that commutes with `W × μ_D`.
For `m = 1` and rank at most two there is such a form `P_0` (Remark 9.3), so (4) holds with no hypothesis on a form.

HAND PROOF.
Let `ϱ_0` be the first part of a point of the fan. It is continuous, commutes with `W × μ_D` and with conjugation, is the identity on `C_1`, and is `0` only on `ζ C_1`.
1. For `x ∈ C_1` and `|β| ≤ α = π/D` we have `ϱ_0(e^{iβ} x) = (sin(α-|β|)/sin α) x`. For `β ≥ 0` this is the rotation arc of the pair `(A, A)`. For `β < 0` conjugate: `C_1` is stable under conjugation and `ϱ_0` commutes with it.
2. Let `P` be good with `Re P > 0` on `K = C_1 \ {0}`, `U = {Re P > 0}`, `Y = {P = 1}`, `λ(x) = P(x)^{-1/D} x`. By Remark 9.3 with `Ψ = id` the map `λ : K → Y` is a `W × μ_D`-homotopy equivalence. As `|arg P(x)| < π/2`,
`λ(x)` is a positive multiple of `e^{iβ} x` with `|β| < α`, so by 1 `ϱ_0 λ(x)` is a positive multiple of `x`. As `λ` is constant on rays, `λ ϱ_0 λ = λ` on `K`, and `σ = λ ϱ_0` retracts `Y` onto `λ(K) = A_P`. Also `λ` separates
the rays of `K`. So the compact space `|Δ|` of the rays of `K` goes homeomorphically onto `A_P`, which is closed.
3. `σ λ = λ` and `λ` is an equivalence, so `σ` is homotopic to the identity through `W × μ_D`-maps. The general lemma `MilnorFibres.StrongRetraction.sdr` changes the homotopy into one that fixes `A_P`. This is (3).
4. By Lemma 4.4 there is a good `P` near `P_0`. The fibres of two good forms of one degree are `W × μ_D`-homeomorphic (Lemma 2.6). This gives (4) for one sign, and conjugation gives the other sign.

FIDELITY STATEMENT.
`LEVONE.Cone χ m` is `C_1`, the union of the cones spanned by the `ρ_1(v)`, `v` in a face of `Δ`. `IsGood cs D P`: `P` is homogeneous of degree `D`, invariant, and `0` is its only critical point. `hP.Lev` is `{P = 1}`.
`GG cs D` is `W × μ_D`. `IsSDR G A σ`: a homotopy through `G`-maps from the identity to `σ` that fixes `A` at all times. `CpfCore`: a closed embedding of `|Δ|` through a `G`-map whose image is such a retract.
`IsRot χ m s a`: the action `a` of `W × μ_D` on `Δ` is the one of the paper, with the rotation or its inverse. `Ψ = id` throughout: for another `Ψ` as in Remark 9.3 nothing is claimed. No cited hypothesis.
Reader verdicts, against the last paragraph of Remark 9.3 (a retraction at level one):
- `first_part`, `embedded_retract`: STRONGER; every m >= 1. The form with positive real part is a hypothesis of `embedded_retract`.
- `rank_two`: SAME.
The statements and their definitions were read first, without the proof, and then compared with the printed text, by a separate AI reader. The entry of Remark 9.3 in CORRESPONDENCE.md has the printed text and the full lines.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.EmbeddedRetract
open F1 F16 F18 F74 CLCHART MILROT N3REC HXP3T95HT MilnorFibres.StrongRetraction
open FUSSRED (Cop lft S12)
open MvPolynomial (eval)
open Module (finrank)
open Topology
open scoped ContinuousMap
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

/-- the identity as the period map -/
theorem idE (χ : Bicolouring cs) (m : ℕ) : LEVONE.IsEqv χ m (Homeomorph.refl (B → ℂ)) := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem idR : LEVONE.IsRad (Homeomorph.refl (B → ℂ)) := fun t ht z => ⟨t, ht, rfl⟩

/-- the cone `C_1` without `0`, as an invariant set -/
abbrev K := LEVONE.KP hM χ hm (idE χ m)

theorem ff_isFan : FANONE.IsFan cs χ m (LEVONE.FF hM χ hm) := ⟨(LEVONE.FF_fan hM χ hm).1, (LEVONE.FF_fan hM χ hm).2.1⟩

/-- the angle `π / D` -/
def al (χ : Bicolouring cs) (m : ℕ) : ℝ := Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)

/-- the first part on a rotation arc, `0 ≤ β ≤ π/D` -/
theorem rt0_arc {x : B → ℂ} (hx : x ∈ LEVONE.Cone χ m) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ al χ m) :
    LEVONE.rt0 hM χ hm (Complex.exp ((β : ℂ) * Complex.I) • x) = (Real.sin (al χ m - β) / Real.sin (al χ m)) • x := by
  classical
  obtain ⟨s, hs, l, hl, e⟩ := hx
  let v : (B →₀ ℝ) × (B →₀ ℝ) := ∑ a ∈ s, l a • FUSSRAY.ray χ m false a
  have ev : kap cs v = x := by rw [e, map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  obtain ⟨a, b, ha, hb, a0, b0, -, -, -, hc, e2, -⟩ := RotationArcs.arc hM χ hm (ff_isFan hM χ hm) hs hl (x := v) rfl (α := al χ m) rfl h0 h1
  rw [← ha, ← ev, ← kap_rot, e2]
  let k : Cop Bool (FUSS.FussVtx B) → ℝ := fun p => if p.cp = false then a * l p.vx else b * l p.vx
  have hk : ∀ p ∈ FUSSFAN.cc s s, 0 ≤ k p := fun p hp => by
    simp only [k]
    rcases FUSSFAN.mem_cc.1 hp with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [if_pos h]; exact mul_nonneg a0 (hl _ h')
    · rw [if_neg (by rw [h]; simp)]; exact mul_nonneg b0 (hl _ h')
  have e3 : kap cs (∑ v ∈ s, (a * l v) • FUSSRAY.ray χ m false v + ∑ v ∈ s, (b * l v) • FUSSRAY.ray χ m true v) = ∑ p ∈ FUSSFAN.cc s s, k p • LEVONE.rcv χ m p := by
    rw [FUSSFAN.cc_sum, map_add, map_sum, map_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun v _ => by simp [k, LEVONE.rcv]
  have hc' : FUSSFAN.cc s s ∈ LEVONE.FF hM χ hm := hc
  have key := LEVONE.half_cone (fun p : Cop Bool (FUSS.FussVtx B) => p.cp = false) (LEVONE.FF_c hM χ hm) hc' hk
  rw [e3]
  refine key.trans ?_
  rw [FUSSFAN.cc_sum, map_sum, Finset.smul_sum]
  simp [k, LEVONE.rcv, smul_smul]

/-- conjugation as a real linear map -/
def cjL : (B → ℂ) →ₗ[ℝ] (B → ℂ) where
  toFun := cjv
  map_add' x y := funext fun i => map_add _ _ _
  map_smul' t x := funext fun i => by
    change (starRingEnd ℂ) ((t : ℂ) * x i) = (t : ℂ) * (starRingEnd ℂ) (x i)
    rw [map_mul, Complex.conj_ofReal]

/-- the first part commutes with conjugation -/
theorem rt0_cj (y : B → ℂ) : LEVONE.rt0 hM χ hm (cjv y) = cjv (LEVONE.rt0 hM χ hm y) := by
  have hL := (FANONE.unitProof_FANONE.1 B W M cs hM χ m hm).2.1 _ (ff_isFan hM χ hm)
  have U := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm
  refine LEVONE.half_eqv (fun a => a.cp = false) (LEVONE.FF_c hM χ hm) (cjL (B := B)) (fun x y e => ?_) (lft (S12 χ m)) (fun c hc => hL.setC c hc) (fun c hc a ha => ?_) (fun a => Iff.rfl) y
  · rw [← cjv_cjv x, ← cjv_cjv y]; exact congrArg cjv e
  · have hv := LEVONE.FF_v hM χ hm hc ha
    obtain ⟨b, v⟩ := a
    change cjv (kap cs (FUSSRAY.ray χ m b v)) = kap cs (FUSSRAY.ray χ m b (S12 χ m b v))
    rw [cjv_kap]
    cases b
    · exact congrArg (kap cs) (U.1 v hv).2.2.2.2.2.1
    · exact congrArg (kap cs) (U.1 v hv).2.2.2.2.2.2

include hM hm in
theorem Cone_cj {y : B → ℂ} (hy : y ∈ LEVONE.Cone χ m) : cjv y ∈ LEVONE.Cone χ m := by
  rw [← LEVONE.rt0_id hM χ hm hy, ← rt0_cj]; exact LEVONE.rt0_mem hM χ hm _

/-- the first part on rotation arcs, `|β| ≤ π/D` -/
theorem first_part' {x : B → ℂ} (hx : x ∈ LEVONE.Cone χ m) {β : ℝ} (hβ : |β| ≤ al χ m) :
    LEVONE.rt0 hM χ hm (Complex.exp ((β : ℂ) * Complex.I) • x) = (Real.sin (al χ m - |β|) / Real.sin (al χ m)) • x := by
  rcases le_or_gt 0 β with h | h
  · rw [abs_of_nonneg h] at hβ ⊢
    exact rt0_arc hM χ hm hx h hβ
  · rw [abs_of_neg h] at hβ ⊢
    have h1 := rt0_arc hM χ hm (Cone_cj hM χ hm hx) (β := -β) (by linarith) hβ
    have h2 := congrArg cjv h1
    rw [← rt0_cj, cjv_smul, cjv_cjv] at h2
    have e1 : (starRingEnd ℂ) (Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) = Complex.exp ((β : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; congr 1; push_cast; ring
    rw [e1] at h2
    rw [h2]
    have := (cjL (B := B)).map_smul (Real.sin (al χ m - -β) / Real.sin (al χ m)) (cjv x)
    refine this.trans ?_
    change _ • cjv (cjv x) = _
    rw [cjv_cjv]

/-- the first part on an open arc is a positive multiple -/
theorem radial {x : B → ℂ} (hx : x ∈ LEVONE.Cone χ m) {β : ℝ} (hβ : |β| < al χ m) :
    0 < Real.sin (al χ m - |β|) / Real.sin (al χ m) ∧ LEVONE.rt0 hM χ hm (Complex.exp ((β : ℂ) * Complex.I) • x) = (Real.sin (al χ m - |β|) / Real.sin (al χ m)) • x := by
  obtain ⟨p0, p1⟩ := RotationArcs.al_bd χ m
  change 0 < al χ m at p0
  change al χ m ≤ _ at p1
  have hpi := Real.pi_pos
  have hb0 := abs_nonneg β
  exact ⟨div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (Real.sin_pos_of_pos_of_lt_pi p0 (by linarith)), first_part' hM χ hm hx hβ.le⟩

/-- **the first part of a rotated point of the cone**, `|β| ≤ π/D`. Hand proof and fidelity: the head of the file. -/
theorem first_part (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {x : B → ℂ} (hx : x ∈ LEVONE.Cone χ m) {β : ℝ} (hβ : |β| ≤ al χ m) :
    LEVONE.rt0 hM χ hm (Complex.exp ((β : ℂ) * Complex.I) • x) = (Real.sin (al χ m - |β|) / Real.sin (al χ m)) • x := first_part' hM χ hm hx hβ

/-- the map `j` from the complex to the cone -/
theorem jmap : letI := LEVONE.vtA hM χ hm; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨fun g _ hs => LEVONE.mvx_kx hM χ hm g hs⟩
    ∃ j : C(R (Kx χ m), K hM χ hm), Eqv (GG cs (m * χ.order + 2)) j ∧
      (∀ x x', ∀ r r' : ℝ, 0 < r → 0 < r' → (r : ℂ) • (j x).1 = (r' : ℂ) • (j x').1 → x = x') ∧ ∀ z : K hM χ hm, ∃ x, ∃ r : ℝ, 0 < r ∧ (j x).1 = (r : ℂ) • z.1 := by
  letI := LEVONE.vtA hM χ hm
  haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨fun g _ hs => LEVONE.mvx_kx hM χ hm g hs⟩
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  obtain ⟨F, F1, F2, -⟩ := cplx_he (G := GG cs (m * χ.order + 2)) (L := Kx χ m) (fun v => rc χ (m := m) (vv v)) (fun g v => LEVONE.mvx_rc hM χ hm g v) (LEVONE.kx_empty hM χ hm)
    (fun s hs t ht a b a0 b0 a1 b1 e => LEVONE.kx_uq hM χ hm hs ht a0 b0 a1 b1 e) (LEVONE.CC hM χ hm (idE χ m)) (LEVONE.CC_iff hM χ hm (idE χ m))
  let j : C(R (Kx χ m), K hM χ hm) := ⟨fun x => ⟨(F x).1, (F x).2⟩, (continuous_subtype_val.comp F.continuous).subtype_mk _⟩
  have hj : ∀ x, (j x).1 = ∑ v, x.1 v • rc χ (m := m) (vv v) := fun x => F1 x
  have hr : ∀ (r : ℝ) (z : B → ℂ), (r : ℂ) • z = r • z := fun r z => algebraMap_smul ℂ r z
  refine ⟨j, fun g x => Subtype.ext ?_, fun x x' r r' hr0 hr' h => ?_, fun z => ?_⟩
  · change (F (g • x)).1 = g • (F x).1
    rw [F2 g x]; rfl
  · rw [hr, hr, hj, hj, Finset.smul_sum, Finset.smul_sum] at h
    simp only [smul_smul] at h
    obtain ⟨a, b, s, hs, c⟩ := mem_co.1 x.2
    obtain ⟨a', b', s', hs', c'⟩ := mem_co.1 x'.2
    have h2 := LEVONE.kx_uq hM χ hm hs hs' (fun v => mul_nonneg hr0.le (a v)) (fun v => mul_nonneg hr'.le (a' v)) (fun v hv => by rw [c v hv, mul_zero]) (fun v hv => by rw [c' v hv, mul_zero]) h
    have h3 : r = r' := by
      have := congrArg (fun a : VT χ m → ℝ => ∑ v, a v) h2
      simp only [← Finset.mul_sum] at this
      rwa [b, b', mul_one, mul_one] at this
    refine Subtype.ext (funext fun v => ?_)
    have h4 := congrFun h2 v
    simp only [h3] at h4
    exact mul_left_cancel₀ hr'.ne' h4
  · have hz : z.1 ∈ LEVONE.CC hM χ hm (idE χ m) := z.2
    obtain ⟨h1, s, hs, l, hl, e⟩ := (LEVONE.CC_iff hM χ hm (idE χ m) _).1 hz
    let l' : VT χ m → ℝ := fun v => if v ∈ s then l v else 0
    have l0 : ∀ v, 0 ≤ l' v := fun v => by change 0 ≤ if v ∈ s then l v else 0; split_ifs with h; exacts [hl v h, le_rfl]
    have l1 : ∀ v, v ∉ s → l' v = 0 := fun v hv => if_neg hv
    have e' : z.1 = ∑ v, l' v • rc χ (m := m) (vv v) := by
      rw [e]
      refine (Finset.sum_congr rfl fun v hv => ?_).trans (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [l1 v hv, zero_smul])
      change _ = (if v ∈ s then l v else 0) • _
      rw [if_pos hv]
    have lp : 0 < ∑ v, l' v := by
      refine (Finset.sum_nonneg fun v _ => l0 v).lt_of_ne fun h => h1 ?_
      rw [e']
      exact Finset.sum_eq_zero fun v hv => by rw [(Finset.sum_eq_zero_iff_of_nonneg fun v _ => l0 v).1 h.symm v hv, zero_smul]
    let x : R (Kx χ m) := ⟨fun v => (∑ v, l' v)⁻¹ * l' v, mem_co.2 ⟨fun v => mul_nonneg (inv_nonneg.2 lp.le) (l0 v), by rw [← Finset.mul_sum, inv_mul_cancel₀ lp.ne'], s, hs, fun v hv => by rw [l1 v hv, mul_zero]⟩⟩
    refine ⟨x, (∑ v, l' v)⁻¹, inv_pos.2 lp, ?_⟩
    rw [hr, hj, e', Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ => by change (_ * _) • _ = _; rw [mul_smul]

set_option maxHeartbeats 2000000 in
/-- part (3) and the closed copy of `|Δ|` for one form with positive real part on the cone -/
theorem one_form {P : MvPolynomial B ℂ} (hP : IsGood cs (m * χ.order + 2) P) (hpos : ∀ z ∈ K hM χ hm, 0 < (eval z P).re) :
    ∃ f : C(K hM χ hm, hP.Lev), (∀ x, (f x : B → ℂ) = MILROT.ex (m * χ.order + 2) 0 (eval (x : B → ℂ) P) • (x : B → ℂ)) ∧ IsGHE (GG cs (m * χ.order + 2)) f ∧
      (IsClosed (Set.range f) ∧ ∃ σ : C(hP.Lev, hP.Lev), (∀ y, σ y ∈ Set.range f) ∧ IsSDR (GG cs (m * χ.order + 2)) (Set.range f) σ) ∧
      Criterion.CpfCore χ m (LEVONE.vtA hM χ hm) (fun g _ hs => LEVONE.mvx_kx hM χ hm g hs) hP.Lev := by
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  have hF := hP.goodF (by omega)
  have h1 := hP.hom
  have hD0 : m * χ.order + 2 ≠ 0 := by omega
  -- the projection has no zero on `U`
  have hne : ∀ z : hF.U, LEVONE.rt0 hM χ hm z.1 ≠ 0 := fun z h => by
    have hz : 0 < (eval z.1 P).re := z.2
    obtain ⟨y, hy, e⟩ := LEVONE.rr1_zero hM χ hm (idE χ m) (fun h0 => hF.U_ne z.2 h0) h
    rw [e, ev_smul h1, LEVONE.eta_pow] at hz
    have := hpos y hy
    simp at hz; linarith
  have hmem : ∀ z : hF.U, LEVONE.rt0 hM χ hm z.1 ∈ K hM χ hm := fun z => ⟨hne z, LEVONE.rt0_mem hM χ hm _⟩
  let r : C(hF.U, K hM χ hm) := ⟨fun z => ⟨LEVONE.rt0 hM χ hm z.1, hmem z⟩, ((LEVONE.rt0_cont hM χ hm).comp continuous_subtype_val).subtype_mk hmem⟩
  have hr : Eqv (GG cs (m * χ.order + 2)) r := fun g z => Subtype.ext (LEVONE.rt0_G hM χ hm g z.1)
  let i' : C(hF.M, hF.U) := MILROT.inc hF.M_U
  obtain ⟨φ0, φ1, hφ, f', f1, f2, f3⟩ := LEVONE.red_all_free hM χ hm (idE χ m) hP hpos
  let φ : C(K hM χ hm, hF.M) := φ0
  have hφ : Eqv (GG cs (m * χ.order + 2)) φ := hφ
  have φv : ∀ x, (φ x).1 = MILROT.ex (m * χ.order + 2) 0 (eval x.1 P) • x.1 := fun x => by
    refine (φ1 x).trans ?_
    unfold MILROT.ex SETCMP.rho
    congr 2
    push_cast; ring
  -- `λ` is constant on rays
  have ray : ∀ (x x' : K hM χ hm) (t : ℝ), 0 < t → x'.1 = (t : ℂ) • x.1 → φ x' = φ x := fun x x' t ht e => Subtype.ext (by
    have hx := hpos x.1 x.2
    rw [φv, φv, e, ev_smul h1, smul_smul, Criterion.ex_ray hD0 (fun h => by rw [h] at hx; simp at hx) ht])
  -- `ϱ λ(x)` is on the ray of `x`
  have rl : ∀ x : K hM χ hm, ∃ t : ℝ, 0 < t ∧ LEVONE.rt0 hM χ hm (φ x).1 = (t : ℂ) • x.1 := fun x => by
    obtain ⟨a, β, ha, hβ, e⟩ := Criterion.ex_polar hD0 (hpos x.1 x.2)
    have hβ' : |β| < al χ m := by unfold al; push_cast at hβ; exact hβ
    obtain ⟨c1, c2⟩ := radial hM χ hm (LEVONE.Cone_pos χ x.2.2 ha.le) hβ'
    refine ⟨Real.sin (al χ m - |β|) / Real.sin (al χ m) * a, mul_pos c1 ha, ?_⟩
    have hra : (a : ℂ) • x.1 = a • x.1 := algebraMap_smul ℂ a x.1
    rw [φv, e, mul_smul, hra]
    refine c2.trans ?_
    rw [smul_smul]
    exact (algebraMap_smul ℂ _ x.1).symm
  let σ : C(hF.M, hF.M) := φ.comp (r.comp i')
  have hσ : Eqv (GG cs (m * χ.order + 2)) σ := fun g y => (congrArg φ (hr g (i' y))).trans (hφ g _)
  have σφ : ∀ x, σ (φ x) = φ x := fun x => by
    obtain ⟨t, ht, e⟩ := rl x
    exact ray x (r (i' (φ x))) t ht e
  have hran : Set.range σ = Set.range φ := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨φ x, σφ x⟩
  -- the copy of the complex
  letI := LEVONE.vtA hM χ hm
  haveI hinv : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨fun g _ hs => LEVONE.mvx_kx hM χ hm g hs⟩
  obtain ⟨j, j1, j3, j4⟩ := jmap hM χ hm
  haveI : CompactSpace (R (Kx χ m)) := co_compact
  let J : C(R (Kx χ m), hF.M) := φ.comp j
  have hJ : Function.Injective J := fun x x' h => by
    obtain ⟨t, ht, e⟩ := rl (j x)
    obtain ⟨t', ht', e'⟩ := rl (j x')
    refine j3 x x' t t' ht ht' ?_
    rw [← e, ← e']; exact congrArg (fun y : hF.M => LEVONE.rt0 hM χ hm y.1) h
  have hJr : Set.range J = Set.range φ := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, t, ht, e⟩ := j4 x
      exact ⟨z, ray x (j z) t ht e⟩
  have hJc : IsClosedEmbedding J := J.continuous.isClosedEmbedding hJ
  -- the homotopy from the identity to `σ`
  have hk : GHo (GG cs (m * χ.order + 2)) (ContinuousMap.id hF.M) σ := by
    have k1 : GHo (GG cs (m * χ.order + 2)) (σ.comp (φ.comp f')) (σ.comp (ContinuousMap.id _)) := GHo.left f3 σ hσ
    have k2 : σ.comp (φ.comp f') = φ.comp f' := ContinuousMap.ext fun y => σφ _
    rw [k2] at k1
    exact GHo.trans (GHo.symm f3) k1
  have hlY : ∀ y : hF.M, hF.lam ⟨y.1, hF.M_U _ y.2⟩ = y := fun y => congrArg (fun q : C(hF.M, hF.M) => q y) hF.lam_inc
  have hS := sdr hF.U hF.M hF.U_open hF.M_U hF.lam hF.lam_eqv hlY σ hσ (fun y => σφ _) (by rw [hran, ← hJr]; exact isCompact_range J.continuous) hk
  rw [hran] at hS
  have hAc : IsClosed (Set.range φ) := by rw [← hJr]; exact hJc.isClosed_range
  have hSJ : IsSDR (GG cs (m * χ.order + 2)) (Set.range J) σ := by rw [hJr]; exact hS
  have hσJ : ∀ y, σ y ∈ Set.range J := fun y => by rw [hJr]; exact ⟨_, rfl⟩
  exact ⟨φ, φv, ⟨hφ, f', f1, f2, f3⟩, ⟨hAc, σ, fun y => ⟨_, rfl⟩, hS⟩, J, hJc, fun g a => (congrArg φ (j1 g a)).trans (hφ g _), σ, hσJ, hSJ⟩

/-- **Theorem 4.1 (3) and (4) with `Ψ = id`, for every level `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem embedded_retract (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {P₀ : MvPolynomial B ℂ} (h1 : P₀.IsHomogeneous (m * χ.order + 2)) (h2 : ∀ (w : W) z, eval (LINEZ.gC cs w z) P₀ = eval z P₀)
    (hpos : ∀ z ∈ LEVONE.Cone χ m, z ≠ 0 → 0 < (eval z P₀).re) :
    -- (3)
    (∀ (P : MvPolynomial B ℂ) (hP : IsGood cs (m * χ.order + 2) P), (∀ z ∈ LEVONE.Cone χ m, z ≠ 0 → 0 < (eval z P).re) →
      let A : Set hP.Lev := {y | ∃ x ∈ LEVONE.Cone χ m, x ≠ 0 ∧ (y : B → ℂ) = (eval x P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • x}
      IsClosed A ∧ ∃ σ : C(hP.Lev, hP.Lev), (∀ y, σ y ∈ A) ∧ IsSDR (GG cs (m * χ.order + 2)) A σ) ∧
    -- (4)
    ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q) (s : Bool),
      ∃ (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (h : IsRot χ m s a), Criterion.CpfCore χ m a h.inv hQ.Lev := by
  have hD0 : m * χ.order + 2 ≠ 0 := by omega
  have hx : ∀ w : ℂ, MILROT.ex (m * χ.order + 2) 0 w = w ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) := fun w => by
    unfold MILROT.ex; congr 1; push_cast; ring
  have s2 : ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q), Criterion.CpfCore χ m (LEVONE.vtA hM χ hm) (LEVONE.vtA_rot hM χ hm).inv hQ.Lev := fun Q hQ => by
    obtain ⟨P, hP, hp⟩ := LEVONE.good_near hM χ hm (idE χ m) idR hD0 ⟨h1, h2⟩ hQ fun z hz => hpos z hz.2 hz.1
    obtain ⟨-, -, -, -, f4⟩ := one_form hM χ hm hP hp
    obtain ⟨e, he⟩ := Criterion.lev_homeo (by omega : 2 ≤ m * χ.order + 2) hP hQ
    exact Core.move _ _ id (fun g x => rfl) e (fun g y => he g y) f4
  refine ⟨fun P hP hp => ?_, fun Q hQ s => ?_⟩
  · obtain ⟨f, f1, -, f3, -⟩ := one_form hM χ hm hP fun z hz => hp z hz.2 hz.1
    have e : {y : hP.Lev | ∃ x ∈ LEVONE.Cone χ m, x ≠ 0 ∧ (y : B → ℂ) = (eval x P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • x} = Set.range f := by
      ext y; constructor
      · rintro ⟨x, hx1, hx0, hx2⟩; exact ⟨⟨x, hx0, hx1⟩, Subtype.ext (by rw [f1, hx]; exact hx2.symm)⟩
      · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2.2, x.2.1, by rw [f1, hx]⟩
    dsimp only
    rw [e]; exact f3
  · cases s
    · exact ⟨_, LEVONE.vtA_rot hM χ hm, s2 Q hQ⟩
    · refine ⟨_, LEVONE.vtB_rot hM χ hm, Core.move _ _ (twg cs (m * χ.order + 2)) (fun g x => Subtype.ext (funext fun v => ?_)) (levC hQ) (fun g y => Subtype.ext (twg_cj hD0 g y.1)) (s2 _ hQ.cj)⟩
      rfl

/-- **rank at most two at the level one**: each fibre `{Q = 1}` of a good form of degree `h+2` contains the complex as a closed strong deformation retract, with no hypothesis on a form. -/
theorem rank_two (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (hB : Fintype.card B ≤ 2) (Q : MvPolynomial B ℂ) (hQ : IsGood cs (1 * χ.order + 2) Q) (s : Bool) :
    ∃ (a : MulAction (GG cs (1 * χ.order + 2)) (VT χ 1)) (h : IsRot χ 1 s a), Criterion.CpfCore χ 1 a h.inv hQ.Lev := by
  haveI : Nonempty B := hM.1
  have hc := Fintype.card_pos (α := B)
  have hf : ∃ f : MvPolynomial B ℂ, LEVONE.IsInv cs (1 * χ.order + 2) f ∧ ∀ z : B → ℂ, z ≠ 0 → z ∈ LEVONE.Cone χ 1 → 0 < (eval z f).re := by
    rcases (by omega : Fintype.card B = 1 ∨ Fintype.card B = 2) with h | h
    · obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 h
      obtain ⟨f, hf, hpos⟩ := LEVONE.form_one hM χ le_rfl hi
      exact ⟨f, ⟨hf.hom, hf.inv⟩, hpos⟩
    · exact LEVONE.form_two hM χ h
  obtain ⟨f, hf, hpos⟩ := hf
  exact (embedded_retract hM χ le_rfl hf.hom hf.inv fun z hz h0 => hpos z h0 hz).2 Q hQ s

end MilnorFibres.EmbeddedRetract
end
#print axioms MilnorFibres.EmbeddedRetract.first_part
#print axioms MilnorFibres.EmbeddedRetract.embedded_retract
#print axioms MilnorFibres.EmbeddedRetract.rank_two
