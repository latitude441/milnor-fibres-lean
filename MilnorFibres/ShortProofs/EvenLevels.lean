/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.EvenRetraction
public import Library.MilnorSteps.IsAutOf
public import Library.MilnorSteps.CplxRayEqv
public import Library.MilnorSteps.TurnCongr

@[expose] public section

/-!
# Remark 6.3, the end of Remark 6.4, and Example 6.5

HAND PROOF

**Remark 6.3, first sentence** (`retraction_fixed`). For each subgroup `H ≤ G` the homotopy `h_t` of Theorem 6.2 preserves `{P = 1} ∩ E_H`.
*Proof.* `h_t` commutes with `G`. So `g h_t(x) = h_t(g x) = h_t(x)` for `g ∈ H` and `x ∈ E_H`.
The second sentence of the remark is about the proof of Theorem 6.2 and states nothing.

**Remark 6.4, the last sentences** (`two_sets`). Let `m = 2k`. The sets `{q(x) = x}` and `{q(x) ∈ V, ⟨q(x), q(x)⟩ = 1}` are different, and the cyclic groups that act on them have the orders `kh` and `D = 2(kh + 1)`.
*Proof.* `q(0) = 0`, so `0` is in the first set, and it is not in the second one. The map `q` is homogeneous of degree `kh + 1`. If `ω^(kh) = 1`, then `q(ωx) = ω q(x)`. If `ζ^D = 1`, then `ζ^(kh+1) = ±1` and `q(ζx) = ±q(x)`. Finally `2(kh+1) > kh`.

**Example 6.5.** (1) (`rank_one_level_two`) For `n = 1` and `m = 2` we have `h = 2`, `D = 6`, `q(x) = c x³`, `P = c² x⁶` with a real `c ≠ 0`, the period cone is `{x ≠ 0 : x³ ∈ ℝ}`, and it is the union of six rays, one for each vertex of the complex.
*Proof.* `q` is homogeneous of degree `3` and real on `V`, and it is not `0`. A number `x ≠ 0` has a real cube exactly if it is a positive multiple of a sixth root of unity. The complex has six vertices, the period map takes the ray of each vertex to a ray of the cone, and different
vertices have different rays.
(2) (`rank_one_level_one`) For `q(x) = c x²` the formula gives `c² x⁴` and the four rays with `x² ∈ ℝ`; `x²` is invariant under `W`, and `q` is not equivariant. *Proof.* The reflection is `x ↦ -x`.
(3) (`monodromy_odd`) For `n ≥ 2` and odd `m` the local system of the flat functions has a nontrivial monodromy on `V_reg`.
*Proof.* Let the node `i` be joined to the node `k`, and let `u_i, u_k` be the flat functions of Lemma 3.2 with the factors `1` or `i^m`. A continuation along the half turn at the wall `k`, followed by `s_k`, maps `u_i` to `u_i + γ u_k` with a constant `γ ≠ 0`, and for odd `m`
it maps `u_k` to `u_k`. Suppose that `u_i` is the restriction of a one-valued flat function `F` on `V_reg`. Then `F ∘ s_k = u_i + γ u_k` near the chamber, and `F = F ∘ s_k ∘ s_k = u_i + 2γ u_k`. So `u_k = 0`, but `u_k` is not `0` at the fundamental weight `ω_k`.

FIDELITY STATEMENT

**The Lean statements and the text.**
* `V_ℂ = B → ℂ` in the coordinates of the simple roots; the invariant form has the value `1` at a simple root, and it has the value `2` in the text. So `EVMIL.sqQ M q` is `⟨q, q⟩ / 2` of the text. A positive scaling of `q` changes one into the other.
* The hypotheses on `q` in `retraction_fixed` and `rank_one_level_two` are the properties of the map `q` of Proposition 6.1 and the description of the period cone by `q` of the same proposition. `Φ'` is a period map, and `SETCMP.KC` is its cone.
* In `retraction_fixed` the homotopy is any continuous `h` with `h(0, x) = x` that moves each point as Theorem 6.2 says (`Z2EVEN.IsRay`). The theorem gives such an `h`.
* `two_sets` needs only that `q` is homogeneous of degree `kh + 1`. The other sentences of Remark 6.4 are in `QLINK.unitProof_QLINK` and `QLINK.iso_iff_reduced`. The sentence "We do not know whether it holds for all `W` and `k`" states nothing.
* `rank_one_level_two` gives the bijection of the six vertices with the sixth roots of unity: the period map takes the ray of the vertex `v` to the ray of the root `e v`.
* `rank_one_level_one` has the formula of the text for each real `c ≠ 0`. "Four rays" is: each point of the set is on the ray of exactly one of the four fourth roots of unity.
* `monodromy_odd`: the monodromy is not trivial if there is a flat function on the tube over the chamber that is not the restriction of a one-valued flat function on `V_reg`. `V_reg` is the complement of the mirrors (`EVEN.Rg`). For trivial monodromy
  each flat function on the tube, which is simply connected, has such a continuation. The level `m = 1` is included.

READER VERDICTS

* `retraction_fixed` (Remark 6.3)
  AI reader verdict: SAME as the printed Remark 6.3: first sentence, for each subgroup H of G, with q and h given as in 6.1 and 6.2(3); the second sentence is about the method. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `two_sets` (Remark 6.4)
  AI reader verdict: SAME as the printed Remark 6.4, last sentences: the two sets differ (by the point 0), they are stable under the roots of unity of order kh and D = 2(kh+1), and kh is not D; the rest of the remark is not in this theorem. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `rank_one_level_two` (Example 6.5)
  AI reader verdict: SAME as the printed Example 6.5: h = 2, D = 6, q = c x^3, P = c^2 x^6 with c real and not 0, the period cone x^3 real, six rays, one for each vertex; q, the period map and the description of the cone are the objects of 6.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `rank_one_level_one` (Example 6.5)
  AI reader verdict: SAME as the printed Example 6.5: c x^2 gives c^2 x^4 and the four rays with x^2 real; x^2 is W-invariant, and c x^2 is not equivariant. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `monodromy_odd` (Example 6.5)
  AI reader verdict: SAME as the printed Example 6.5: for n >= 2 and odd m a flat function on the tube has no single-valued extension to the regular points; the tube is convex, so this is nontrivial monodromy. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MilnorFibres.EvenLevels
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open MvPolynomial (eval C)
open Topology Filter MILROT

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem sq_one {z : ℂ} (h : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  have h1 : (z - 1) * (z + 1) = 0 := by linear_combination h
  exact (mul_eq_zero.1 h1).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left

/-- **Remark 6.3.** -/
theorem retraction_fixed (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')
    (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i))
    (hK : ∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ i, (eval z (q i)).im = 0) (hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q))
    (h : C(unitInterval × hP.Lev, hP.Lev)) (h0 : ∀ x, h (0, x) = x) (h1 : Z2EVEN.IsRay (q := q) hP h)
    (H : Subgroup (GG cs (m * χ.order + 2))) (t : unitInterval) (x : hP.Lev) (hx : ∀ g ∈ H, g • x.1 = x.1) : ∀ g ∈ H, g • (h (t, x)).1 = (h (t, x)).1 := by
  obtain ⟨hP', -, -, -, -, -, h2⟩ := Z2EVEN.even hM χ hm2 hst hH he hq hQ hK
  intro g hg
  have h3 := (h2 h h0 h1).2.2.1 g t x
  have h4 : g • x = x := Subtype.ext (hx g hg)
  rw [h4] at h3
  exact (congrArg Subtype.val h3).symm

/-- **Remark 6.4, the last two sentences.** -/
theorem two_sets (χ : Bicolouring cs) {k : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ χ.order) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (k * χ.order + 1)) :
    let S : Set (B → ℂ) := {x | (fun i => eval x (q i)) = x}
    let Z : Set (B → ℂ) := {x | (∀ i, (eval x (q i)).im = 0) ∧ eval x (EVMIL.sqQ M q) = 1}
    -- the origin is in one of the sets and not in the other one
    ((0 : B → ℂ) ∈ S ∧ (0 : B → ℂ) ∉ Z ∧ S ≠ Z) ∧
    -- the scalars of order dividing `k h` act on the first set, and those of order dividing `D = 2 k h + 2` act on the second set
    (∀ ω : ℂ, ω ^ (k * χ.order) = 1 → ∀ x ∈ S, ω • x ∈ S) ∧ (∀ ζ : ℂ, ζ ^ (2 * k * χ.order + 2) = 1 → ∀ x ∈ Z, ζ • x ∈ Z) ∧
    -- the two orders are different
    2 * k * χ.order + 2 = 2 * (k * χ.order + 1) ∧ k * χ.order ≠ 2 * (k * χ.order + 1) := by
  intro S Z
  have hz : ∀ i, eval (0 : B → ℂ) (q i) = 0 := fun i => by
    have := SETCMP.eval_smul (hq i) (0 : ℂ) 0
    rwa [zero_smul, zero_pow (by omega), zero_mul] at this
  have h0 : (0 : B → ℂ) ∈ S := funext hz
  have h1 : (0 : B → ℂ) ∉ Z := fun h => by
    have := h.2
    simp only [EVMIL.sqQ, map_sum, map_mul, hz, mul_zero, Finset.sum_const_zero] at this
    exact zero_ne_one this
  refine ⟨⟨h0, h1, fun h => h1 (h ▸ h0)⟩, fun ω hω x hx => ?_, fun ζ hζ x hx => ⟨fun i => ?_, ?_⟩, by ring, by omega⟩
  · funext i
    have h2 : eval x (q i) = x i := congrFun hx i
    rw [SETCMP.eval_smul (hq i), h2, pow_succ, hω, one_mul]; rfl
  · have h2 : (ζ ^ (k * χ.order + 1)) ^ 2 = 1 := by rw [← pow_mul, ← hζ]; congr 1; ring
    rw [SETCMP.eval_smul (hq i)]
    rcases sq_one h2 with h | h
    · rw [h, one_mul]; exact hx.1 i
    · rw [h, neg_one_mul, Complex.neg_im, hx.1 i, neg_zero]
  · have h2 : ζ ^ (k * χ.order + 1) * ζ ^ (k * χ.order + 1) = 1 := by rw [← pow_add, ← hζ]; congr 1; ring
    have h3 := hx.2
    simp only [EVMIL.sqQ, map_sum, map_mul, MvPolynomial.eval_C, SETCMP.eval_smul (hq _)] at h3 ⊢
    rw [← h3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    linear_combination (((F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) : ℝ) : ℂ) * eval x (q i) * eval x (q j)) * h2

/-! ## Rank one -/

/-- the points `z ≠ 0` with `z ^ k` real are on `2 k` rays, one through each root of unity of order dividing `2 k` -/
theorem real_power {k : ℕ} (hk : k ≠ 0) {z : ℂ} : (z ≠ 0 ∧ (z ^ k).im = 0) ↔ ∃! ζ : ℂ, ζ ^ (2 * k) = 1 ∧ ∃ r : ℝ, 0 < r ∧ z = r * ζ := by
  have nz : ∀ ζ : ℂ, ζ ^ (2 * k) = 1 → ‖ζ‖ = 1 := fun ζ h => Complex.norm_eq_one_of_pow_eq_one h (by omega)
  constructor
  · rintro ⟨h0, h⟩
    have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 h0
    have hn' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
    refine ⟨z / ‖z‖, ⟨?_, ‖z‖, hn, by field_simp⟩, ?_⟩
    · have h1 : z ^ k = ((z ^ k).re : ℂ) := Complex.ext rfl (by rw [h, Complex.ofReal_im])
      have h2 : (z ^ k).re ^ 2 = (‖z‖ ^ k) ^ 2 := by
        have h3 : ‖z ^ k‖ = |(z ^ k).re| := by rw [h1, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
        rw [← sq_abs, ← h3, norm_pow]
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hn'), mul_comm 2 k, pow_mul, pow_mul, h1]
      exact_mod_cast h2
    · rintro ζ ⟨h1, r, hr, h2⟩
      have h3 : ‖z‖ = r := by rw [h2, norm_mul, nz ζ h1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [h3, h2]; field_simp [Complex.ofReal_ne_zero.2 hr.ne']
  · rintro ⟨ζ, ⟨h1, r, hr, rfl⟩, -⟩
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') fun h => by rw [h, zero_pow (by omega)] at h1; exact zero_ne_one h1, ?_⟩
    have h2 : (ζ ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm k 2, h1]
    rw [mul_pow, ← Complex.ofReal_pow]
    rcases sq_one h2 with h | h <;> rw [h] <;> simp [← Complex.ofReal_pow]

/-- the number of the roots of unity -/
theorem card_roots {n : ℕ} (hn : n ≠ 0) : Nat.card {ζ : ℂ // ζ ^ n = 1} = n := by
  haveI : NeZero n := ⟨hn⟩
  have h := (Complex.isPrimitiveRoot_exp n hn).card_nthRootsFinset
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun ζ => ?_)) ((Nat.card_eq_finsetCard _).trans h)
  rw [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn)]

/-- in rank one a form is a monomial -/
theorem form_one [Unique B] {P : MvPolynomial B ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (z : B → ℂ) : eval z P = eval (fun _ => 1) P * z default ^ n := by
  have h : z = z default • fun _ : B => (1 : ℂ) := by funext i; rw [Unique.eq_default i]; simp
  conv_lhs => rw [h]
  rw [SETCMP.eval_smul hP, mul_comm]

section Rays
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hM hm2 hst hH in
/-- the period map carries rays onto rays -/
theorem scale_back {r : ℝ} (hr : 0 < r) (z : B → ℂ) : ∃ s : ℝ, 0 < s ∧ (Ps Φ').symm (s • z) = r • (Ps Φ').symm z := by
  refine ⟨_, Real.rpow_pos_of_pos hr (((m : ℝ) * χ.order + 2) / 2), ?_⟩
  obtain ⟨y, rfl⟩ := (vcH cs).surjective z
  have h3 : ∀ e, (Ps Φ').symm (vc cs e) = vc cs (Φ'.symm e) := fun e => by rw [Homeomorph.symm_apply_eq, Ps_vc, Homeomorph.apply_symm_apply]
  have h4 : ∀ (r : ℝ) (e : VC cs), r • vc cs e = vc cs (r • e) := fun r e => by rw [Z3Per.vc_rsmul]; ext i; simp
  change (Ps Φ').symm (_ • vc cs y) = r • (Ps Φ').symm (vc cs y)
  rw [h4, h3, h3, h4, Z3Per.radial' χ hM hm2 hst hH hr]

include hM hm2 in
theorem vertex_face (v : VT χ m) : ({v} : Finset (VT χ m)) ∈ Kx χ m := by
  refine mem_Kx.2 ?_
  have h1 := (Finset.mem_filter.1 (vv_mem v)).2
  convert h1 using 1
  ext x; simp

include hM hm2 in
theorem rc_ne (v : VT χ m) : rc χ (m := m) (vv v) ≠ 0 := fun h => by
  have := Z2FAN.rc_li hM χ hm2 (vertex_face hM χ hm2 v) (fun _ => 1) (by rw [Finset.sum_singleton, h, smul_zero]) v (Finset.mem_singleton_self v)
  exact one_ne_zero this

include hM hm2 hst hH in
/-- in rank one the period cone is the disjoint union of the rays through the images of the vertices -/
theorem cone_rays [Unique B] : (∀ v : VT χ m, (Ps Φ').symm (rc χ (m := m) (vv v)) ∈ SETCMP.KC cs χ st m Φ') ∧
    (∀ z ∈ SETCMP.KC cs χ st m Φ', ∃ v : VT χ m, ∃ r : ℝ, 0 < r ∧ z = r • (Ps Φ').symm (rc χ (m := m) (vv v))) ∧
    ∀ (v w : VT χ m) (r : ℝ), 0 < r → (Ps Φ').symm (rc χ (m := m) (vv v)) = r • (Ps Φ').symm (rc χ (m := m) (vv w)) → v = w := by
  classical
  have h1 : ∀ t ∈ Kx χ m, ∀ v ∈ t, ∀ w ∈ t, v = w := fun t ht v hv w hw => by
    by_contra hne
    have h2 := Z2FAN.rc_li hM χ hm2 ht (fun x => if x = v then rc χ (m := m) (vv w) default else if x = w then -rc χ (m := m) (vv v) default else 0) (by
      rw [← Finset.sum_subset (s₁ := {v, w}) (by intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx; exacts [hv, Finset.mem_singleton.1 hx ▸ hw])
        (fun x _ hx => by
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          rw [if_neg hx.1, if_neg hx.2, zero_smul]), Finset.sum_pair hne, if_pos rfl, if_neg (Ne.symm hne), if_pos rfl]
      funext i
      rw [Unique.eq_default i]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring) v hv
    rw [if_pos rfl] at h2
    exact rc_ne hM χ hm2 w (funext fun i => by rw [Unique.eq_default i, h2]; rfl)
  refine ⟨fun v => ?_, fun z hz => ?_, fun v w r hr h => ?_⟩
  · refine (CC_iff hM χ hm2 hst hH _).2 ⟨rc_ne hM χ hm2 v, {v}, vertex_face hM χ hm2 v, fun _ => 1, fun _ _ => zero_le_one, by rw [Finset.sum_singleton, one_smul]⟩
  · have h2 : Ps Φ' z ∈ CC hM χ hm2 hst hH := by change (Ps Φ').symm (Ps Φ' z) ∈ SETCMP.KC cs χ st m Φ'; rwa [Homeomorph.symm_apply_apply]
    obtain ⟨h0, s, hs, l, l0, e⟩ := (CC_iff hM χ hm2 hst hH _).1 h2
    rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact absurd (e.trans Finset.sum_empty) h0
    · have h3 : s = {v} := Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => h1 s hs w hw v hv⟩
      subst h3
      rw [Finset.sum_singleton] at e
      have h4 : 0 < l v := lt_of_le_of_ne (l0 v hv) fun h => h0 (by rw [e, ← h, zero_smul])
      obtain ⟨r, hr, h5⟩ := Z3Kper.Ps_scale χ hM hm2 hst hH h4 (rc χ (m := m) (vv v))
      exact ⟨v, r, hr, by rw [← h5]; exact ((Ps Φ').symm_apply_apply z).symm.trans (congrArg _ e)⟩
  · obtain ⟨s, hs, h2⟩ := scale_back hM χ hm2 hst hH hr (rc χ (m := m) (vv w))
    have h3 := (Ps Φ').symm.injective (h.trans h2.symm)
    have h4 := kx_uq hM χ hm2 (vertex_face hM χ hm2 v) (vertex_face hM χ hm2 w) (a := Pi.single v 1) (b := Pi.single w s)
      (fun x => by by_cases hx : x = v <;> simp [Pi.single_apply, hx]) (fun x => by by_cases hx : x = w <;> simp [Pi.single_apply, hx, hs.le])
      (fun x hx => by simp [Pi.single_apply, Finset.mem_singleton.not.1 hx]) (fun x hx => by simp [Pi.single_apply, Finset.mem_singleton.not.1 hx])
      (by rw [Finset.sum_eq_single v (fun x _ hx => by simp [Pi.single_apply, hx]) (by simp), Finset.sum_eq_single w (fun x _ hx => by simp [Pi.single_apply, hx]) (by simp)]; simpa using h3)
    by_contra hne
    have h5 := congrFun h4 v
    simp [Pi.single_apply, hne] at h5
end Rays

/-- **Example 6.5, first part.** -/
theorem rank_one_level_two (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (b : B) (hb : ∀ j, j = b) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st 2 Φ')
    {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (2 / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ 2 fun z i => eval z (q i))
    (hK : ∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st 2 Φ' ↔ z ≠ 0 ∧ ∀ i, (eval z (q i)).im = 0) :
    χ.order = 2 ∧ 2 * χ.order + 2 = 6 ∧
    (∃ c : ℝ, c ≠ 0 ∧ (∀ z : B → ℂ, eval z (q b) = c * z b ^ 3) ∧ ∀ z : B → ℂ, eval z (EVMIL.sqQ M q) = c ^ 2 * z b ^ 6) ∧
    (∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st 2 Φ' ↔ z ≠ 0 ∧ (z b ^ 3).im = 0) ∧
    -- the cone is the union of six rays, one for each vertex
    Fintype.card (VT χ 2) = 6 ∧
    ∃ e : VT χ 2 ≃ {ζ : ℂ // ζ ^ 6 = 1}, ∀ (v : VT χ 2) (z : B → ℂ),
      (∃ r : ℝ, 0 < r ∧ z = r • (Ps Φ').symm (rc χ (m := 2) (vv v))) ↔ ∃ r : ℝ, 0 < r ∧ z b = r * (e v).1 := by
  classical
  letI : Unique B := ⟨⟨b⟩, hb⟩
  have ho : χ.order = 2 := HOLA1.order_two cs χ (fun i j h => absurd ((hb i).trans (hb j).symm) h) b
  have hq3 : ∀ i, (q i).IsHomogeneous 3 := fun i => by have := hq i; rwa [ho] at this
  have hg : F16.CoxeterMatrix.geometricForm M (simpleRoot b) (simpleRoot b) = 1 := by
    simp [F16.CoxeterMatrix.geometricForm, simpleRoot]
  -- the coefficient of `q`
  have hc : ∃ c : ℝ, c ≠ 0 ∧ ∀ z : B → ℂ, eval z (q b) = c * z b ^ 3 := by
    have h1 : (starRingEnd ℂ) (eval (fun _ => 1) (q b)) = eval (fun _ => 1) (q b) := by
      have := congrFun (hQ.real fun _ => 1) b
      simp only [map_one] at this
      exact this.symm
    have h2 := Complex.conj_eq_iff_re.1 h1
    have h3 : ∀ z : B → ℂ, eval z (q b) = (eval (fun _ => 1) (q b)).re * z b ^ 3 := fun z => by rw [h2]; exact form_one (hq3 b) z
    refine ⟨_, fun h0 => ?_, h3⟩
    obtain ⟨δ, hδ, h4⟩ := hQ.grow
    have h5 := h4 fun _ => 1
    have h6 : (fun i => eval (fun _ : B => (1 : ℂ)) (q i)) = 0 := funext fun i => by rw [hb i, h3, h0]; simp
    have h7 : (fun _ : B => (1 : ℂ)) ≠ 0 := fun h => one_ne_zero (congrFun h b)
    rw [h6, norm_zero] at h5
    exact absurd h5 (not_le.2 (mul_pos hδ (pow_pos (norm_pos_iff.2 h7) _)))
  obtain ⟨c, hc0, hc⟩ := hc
  have hcone : ∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st 2 Φ' ↔ z ≠ 0 ∧ (z b ^ 3).im = 0 := fun z => by
    rw [hK]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h i => ?_⟩
    · have h1 := h b
      rw [hc, Complex.im_ofReal_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left hc0
    · rw [hb i, hc, Complex.im_ofReal_mul, h, mul_zero]
  have hz : ∀ z : B → ℂ, z ≠ 0 ↔ z b ≠ 0 := fun z => not_congr ⟨fun h => by rw [h]; rfl, fun h => funext fun i => by rw [hb i, h]; rfl⟩
  have hroot : ∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st 2 Φ' ↔ ∃! ζ : ℂ, ζ ^ 6 = 1 ∧ ∃ r : ℝ, 0 < r ∧ z b = r * ζ := fun z => by
    rw [hcone, hz]; exact real_power (k := 3) (by norm_num)
  obtain ⟨r1, r2, r3⟩ := cone_rays hM χ le_rfl hst hH
  choose f hf hfu using fun v => (hroot _).1 (r1 v)
  have hbij : Function.Bijective fun v : VT χ 2 => (⟨f v, (hf v).1⟩ : {ζ : ℂ // ζ ^ 6 = 1}) := by
    constructor
    · intro v w h
      have h0 : f v = f w := congrArg Subtype.val h
      obtain ⟨r, hr, h1⟩ := (hf v).2
      obtain ⟨r', hr', h2⟩ := (hf w).2
      refine r3 v w (r / r') (div_pos hr hr') (funext fun i => ?_)
      rw [hb i, h1, Pi.smul_apply, h2, h0, Complex.real_smul]
      push_cast
      field_simp [Complex.ofReal_ne_zero.2 hr'.ne']
    · rintro ⟨ζ, hζ⟩
      have h0 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ (by norm_num)
      obtain ⟨v, r, hr, h1⟩ := r2 (fun _ => ζ) ((hroot _).2 ⟨ζ, ⟨hζ, 1, one_pos, by simp⟩, by
        rintro ζ' ⟨h2, r, hr, h3⟩
        have h4 : ‖ζ'‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h2 (by norm_num)
        have h5 := congrArg norm h3
        rw [norm_mul, h4, h0, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le] at h5
        rw [h3, ← h5]; simp⟩)
      refine ⟨v, Subtype.ext (hfu v ζ ⟨hζ, r⁻¹, inv_pos.2 hr, ?_⟩).symm⟩
      have h2 : ζ = r • (Ps Φ').symm (rc χ (m := 2) (vv v)) b := congrFun h1 b
      rw [Complex.real_smul] at h2
      push_cast
      rw [h2, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne')]
  refine ⟨ho, by rw [ho], ⟨c, hc0, hc, fun z => ?_⟩, hcone, ?_, Equiv.ofBijective _ hbij, fun v z => ?_⟩
  · simp only [EVMIL.sqQ, map_sum, map_mul, MvPolynomial.eval_C]
    rw [Fintype.sum_eq_single b fun i h => absurd (hb i) h, Fintype.sum_eq_single b fun i h => absurd (hb i) h, hg, hc]
    push_cast; ring
  · rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective _ hbij)]
    exact card_roots (by norm_num)
  · change _ ↔ ∃ r : ℝ, 0 < r ∧ z b = r * f v
    obtain ⟨r', hr', h1⟩ := (hf v).2
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r * r', mul_pos hr hr', ?_⟩
      rw [Pi.smul_apply, h1, Complex.real_smul]; push_cast; ring
    · rintro ⟨r, hr, h2⟩
      refine ⟨r / r', div_pos hr hr', funext fun i => ?_⟩
      rw [hb i, h2, Pi.smul_apply, h1, Complex.real_smul]
      push_cast
      field_simp [Complex.ofReal_ne_zero.2 hr'.ne']

/-- in rank one the reflection is `-1` -/
theorem reflection_one (b : B) (hb : ∀ j, j = b) (z : B → ℂ) : LINEZ.gC cs (cs.simple b) z = -z := by
  rw [← EVMIL.wC_gC]
  letI : Unique B := ⟨⟨b⟩, hb⟩
  have h1 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple b) (simpleRoot b) = -simpleRoot b := by
    rw [F16.Glue.geometricRepresentation_simple_apply]
    simp [F16.CoxeterMatrix.geometricForm, simpleRoot, two_smul]
  funext i
  rw [EVEN.wC, Fintype.sum_eq_single b fun j h => absurd (hb j) h, h1, hb i]
  simp [cv, simpleRoot]

/-- **Example 6.5, second part.** -/
theorem rank_one_level_one (b : B) (hb : ∀ j, j = b) {c : ℝ} (hc : c ≠ 0) :
    -- `P = c² x⁴`, and the points with `x²` real are on four rays
    (∀ z : ℂ, (c * z ^ 2) * (c * z ^ 2) = (c : ℂ) ^ 2 * z ^ 4) ∧ (∀ z : ℂ, (z ≠ 0 ∧ (c * z ^ 2).im = 0) ↔ ∃! ζ : ℂ, ζ ^ 4 = 1 ∧ ∃ r : ℝ, 0 < r ∧ z = r * ζ) ∧
    Nat.card {ζ : ℂ // ζ ^ 4 = 1} = 4 ∧
    -- `x²` is invariant under `W`, and so `q` is not equivariant
    (∀ (w : W) (z : B → ℂ), LINEZ.gC cs w z b ^ 2 = z b ^ 2) ∧
    ¬ ∀ (w : W) (z : B → ℂ), (fun i => (c : ℂ) * LINEZ.gC cs w z i ^ 2) = LINEZ.gC cs w fun i => (c : ℂ) * z i ^ 2 := by
  refine ⟨fun z => by ring, fun z => ?_, card_roots (by norm_num), fun w => ?_, fun h => ?_⟩
  · rw [← real_power (k := 2) (by norm_num), Complex.im_ofReal_mul]
    simp [hc]
  · refine cs.simple_induction_left (p := fun w => ∀ z : B → ℂ, LINEZ.gC cs w z b ^ 2 = z b ^ 2) w (fun z => ?_) fun w i hw z => ?_
    · rw [LINEZ.gC_one]
    · have h1 : LINEZ.gC cs (cs.simple i * w) z = LINEZ.gC cs (cs.simple i) (LINEZ.gC cs w z) := LINEZ.gC_mul cs _ _ z
      rw [h1, hb i, reflection_one b hb, Pi.neg_apply, neg_sq, hw]
  · have h1 := congrFun (h (cs.simple b) fun _ => 1) b
    rw [reflection_one b hb, reflection_one b hb] at h1
    simp only [Pi.neg_apply, neg_sq, one_pow, mul_one] at h1
    exact hc (by exact_mod_cast self_eq_neg.1 h1)

/-! ## The monodromy at odd levels -/

/-- the positions of two joined nodes -/
theorem joined (hM : F16.IsIrreducible M) (hn : 2 ≤ Fintype.card B) : ∃ i k : B, i ≠ k ∧ M i k ≠ 2 := by
  by_contra h
  push Not at h
  obtain ⟨i, k, hik⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card B)
  exact hik ((VEDGE.con_const hM (fun x => x) fun i l h1 h2 => absurd (h i l h1) h2) i k)

/-- **Example 6.5, third part.** -/
theorem monodromy_odd (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (hn : 2 ≤ Fintype.card B) {m : ℕ} (ho : Odd m) :
    ∃ f : (B → ℂ) → ℂ, (∀ z ∈ OBEDGE.tube M, SOLM.IsSolm cs χ m f z) ∧
      ¬ ∃ F : (B → ℂ) → ℂ, (∀ z ∈ EVEN.Rg cs, SOLM.IsSolm cs χ m F z) ∧ ∀ z ∈ OBEDGE.tube M, F z = f z := by
  have hm : 1 ≤ m := ho.pos
  obtain ⟨ω, hω⟩ : ∃ ω : B → B →₀ ℝ, F8.IsFundamentalWeights M ω := F8.exists_isFundamentalWeights cs
  obtain ⟨p, hb, -, -, -, hpos, -, -, -, ht⟩ := Z3Wall.lem_wall hM χ hm hω
  obtain ⟨i, k, hik, hM2⟩ := joined hM hn
  set u : B → (B → ℂ) → ℂ := fun l z => ODDPLAN.uS χ m l * p l z with hu
  have hsol : ∀ l, ∀ z ∈ OBEDGE.tube M, SOLM.IsSolm cs χ m (u l) z := fun l z hz => by
    have := (SOLM.isSol_lin cs χ m ((hb l).1 z hz) ((hb l).1 z hz) (ODDPLAN.uS χ m l) 0).1
    exact SOLM.isSol_congr cs χ m (Eventually.of_forall fun y => by simp [hu]) this
  refine ⟨u i, hsol i, ?_⟩
  rintro ⟨F, hF, hFu⟩
  have tubeR : ∀ z ∈ OBEDGE.tube M, z ∈ EVEN.Rg cs := fun z hz v hv => OBEDGE.noMirror_tube cs z hz v hv
  have DR : ∀ z ∈ CLHREAL.Dj cs 1 k, z ∈ EVEN.Rg cs := fun z hz v hv h0 => by
    by_cases h : v.1 = simpleRoot k
    · have h1 := hz.2
      rw [← h, h0] at h1; simp at h1
    · have h1 := hz.1 v hv h
      rw [h0] at h1; simp at h1
  -- a global flat function has the half turn `F ∘ s_k`
  have turn : ∀ G : (B → ℂ) → ℂ, (∀ z ∈ EVEN.Rg cs, SOLM.IsSolm cs χ m G z) → HREALM.IsTurnm cs χ m 1 k G fun z => G (CLHREAL.wC cs (cs.simple k) z) := fun G hG =>
    ⟨G, fun z hz => hG z (DR z hz), fun _ _ _ => rfl, fun z _ _ => by rw [CLHREAL.wa_eq]⟩
  have act : ∀ G : (B → ℂ) → ℂ, (∀ z ∈ EVEN.Rg cs, SOLM.IsSolm cs χ m G z) → ∀ z ∈ EVEN.Rg cs, SOLM.IsSolm cs χ m (fun z => G (CLHREAL.wC cs (cs.simple k) z)) z := fun G hG z hz =>
    HREALM.sol_act cs χ m (cs.simple k) (hG _ (GLU.Rg_W (cs.simple k) hz))
  -- the constant of the half turn
  set γ : ℂ := (if χ.colour k = true then 1 else (-1) ^ m) * (Z3Wall.Gam M k i : ℂ) with hγ
  have hγ0 : γ ≠ 0 := by
    refine mul_ne_zero (by split_ifs; exacts [one_ne_zero, pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)]) (Complex.ofReal_ne_zero.2 ?_)
    have h1 : M k i ≠ 1 := fun h => M.off_diagonal k i (Ne.symm hik) h
    have h2 : M k i ≠ 2 := fun h => hM2 (by rw [← h]; exact M.symmetric i k)
    refine mul_ne_zero two_ne_zero (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩))
    · have : (0 : ℝ) ≤ Real.pi / M k i := by positivity
      linarith [Real.pi_pos]
    · rcases Nat.eq_zero_or_pos (M k i) with h | h
      · rw [h]; simp [Real.pi_pos]
      · have h3 : 3 ≤ M k i := by omega
        have h4 : (3 : ℝ) ≤ M k i := by exact_mod_cast h3
        rw [div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith [Real.pi_pos]
  have T1 : HREALM.IsTurnm cs χ m 1 k (u i) fun z => u i z + γ * u k z := by
    have h := ht k i
    unfold Z3Wall.Tq at h
    simpa only [if_neg hik] using h
  have T2 : HREALM.IsTurnm cs χ m 1 k (u k) (u k) := by
    have h := ht k k
    unfold Z3Wall.Tq at h
    simpa only [if_pos, ho.add_one.neg_one_pow, one_mul] using h
  have sum2 : ∀ (f g : (B → ℂ) → ℂ) (a : ℂ), (∀ z ∈ OBEDGE.tube M, SOLM.IsSolm cs χ m f z) → (∀ z ∈ OBEDGE.tube M, SOLM.IsSolm cs χ m g z) → ∀ z ∈ OBEDGE.tube M, SOLM.IsSolm cs χ m (fun z => f z + a * g z) z := fun f g a h1 h2 z hz => by
    have := (SOLM.isSol_lin cs χ m (h1 z hz) (h2 z hz) 1 a).1
    exact SOLM.isSol_congr cs χ m (Eventually.of_forall fun y => by simp) this
  let F' : (B → ℂ) → ℂ := fun z => F (CLHREAL.wC cs (cs.simple k) z)
  have e1 : ∀ z ∈ OBEDGE.tube M, F' z = u i z + γ * u k z := by
    refine HREALM.turn_uniq' cs χ m (Or.inl rfl) (fun z hz => act F hF z (tubeR z hz)) (sum2 _ _ γ (hsol i) (hsol k)) ?_ T1
    exact HREALM.turn_congr cs χ m (turn F hF) (fun z hz => (hFu z hz).symm) fun _ _ => rfl
  have T3 : HREALM.IsTurnm cs χ m 1 k (fun z => u i z + γ * u k z) fun z => (u i z + γ * u k z) + γ * u k z := by
    have h := HREALM.turn_sum cs χ m (Finset.univ : Finset (Fin 2)) (f := ![u i, u k]) (g := ![fun z => u i z + γ * u k z, u k]) (fun l => by fin_cases l; exacts [T1, T2]) ![1, γ]
    simpa [Fin.sum_univ_two] using h
  have e2 : ∀ z ∈ OBEDGE.tube M, F' (CLHREAL.wC cs (cs.simple k) z) = (u i z + γ * u k z) + γ * u k z := by
    refine HREALM.turn_uniq' cs χ m (Or.inl rfl) (fun z hz => act F' (act F hF) z (tubeR z hz)) (sum2 _ _ γ (sum2 _ _ γ (hsol i) (hsol k)) (hsol k)) ?_ T3
    exact HREALM.turn_congr cs χ m (turn F' (act F hF)) (fun z hz => (e1 z hz).symm) fun _ _ => rfl
  -- the reflection is an involution
  have e3 : ∀ z ∈ OBEDGE.tube M, u k z = 0 := fun z hz => by
    have h1 := e2 z hz
    have h2 : F' (CLHREAL.wC cs (cs.simple k) z) = F z := by
      change F (CLHREAL.wC cs (cs.simple k) (CLHREAL.wC cs (cs.simple k) z)) = F z
      rw [← CLHREAL.wC_mul, cs.simple_mul_simple_self, CLHREAL.wC_one]
    rw [h2, hFu z hz] at h1
    have h3 : (2 * γ) * u k z = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero hγ0)
  have hu0 : ODDPLAN.uS χ m k ≠ 0 := by unfold ODDPLAN.uS; split_ifs; exacts [pow_ne_zero _ Complex.I_ne_zero, one_ne_zero]
  have hcl : cv (ω k) ∈ closure (OBEDGE.tube M) := by rw [CLBOUND.cv_re2c]; exact CLBOUND.re2c_cl cs χ hM (CLBOUND.wt_cl hω k)
  haveI := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Tendsto (p k) (𝓝[OBEDGE.tube M] cv (ω k)) (𝓝 (p k (cv (ω k)))) := ((hb k).2 _ hcl).mono_left (nhdsWithin_mono _ subset_closure)
  have h2 : Tendsto (p k) (𝓝[OBEDGE.tube M] cv (ω k)) (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ((mul_eq_zero.1 (e3 z hz)).resolve_left hu0).symm)
  have h3 := (hpos k).2
  rw [tendsto_nhds_unique h1 h2] at h3
  exact lt_irrefl _ h3

end MilnorFibres.EvenLevels
end
