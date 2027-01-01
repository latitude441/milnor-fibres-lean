/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ZtZtNe

@[expose] public section

/-!
# The complex and the fan in rank one

HAND PROOF. In rank one `h = 2` and `W` acts by `±1`. Each face of `CPF^(m)(W)` has at most one vertex, and the vertices are one orbit of the rotation, with `mh + 2 = 2m + 2` elements. Multiplication by `ζ = exp(πi/(2m+2))` permutes the
`4m + 4` rays of the two copies in one cycle `zt`. Let `PP` be the cones on the sets `{a, ζa}` and their faces. (1) `two_step`: `ζ² = 2 cos(t) ζ - 1`, so the two cones at a ray are on opposite sides of it. (2) `one_cone`, `gen`: the point
`y + ζy` is in one cone only. (3) By the criterion for complete fans, (1) and (2) show that `PP` is a complete fan. (4) `keep`: `W`, `ζ` and the conjugation commute with `zt` or invert it, so they permute the cones. The
number of the maximal cones is `4m + 4` (`unitProof_FUSSA1`).

FIDELITY. This is a support file; it states no printed result.
-/

namespace FUSSA1

open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

/-- **THE FUSS FAN OF `A_1`, FOR EVERY `m`.** Let `W` have rank one. Then `h = 2`. For each `m ≥ 1` there is an invariant Fuss fan `Φ` (`FUSSRED.IsFussFan`) that complex conjugation
and multiplication by `ζ` also keep; `ζ` acts on the rays of the vertices as the vertex map `zt`. The fan has `4m + 4` maximal cones, and these are the cones on the pairs
`{a, ζ a}`, `a` a vertex of one of the two copies. -/
def UNIT_FUSSA1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 1 →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → χ.order = 2 ∧
      (∀ a : Cop Bool (FussVtx B), a.vx ∈ verts (cpfL cs χ m) →
        ray χ m (zt χ m a).cp (zt χ m a).vx = rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m a.cp a.vx)) ∧
      ∃ Φ, IsFussFan cs χ m Φ ∧ ConjInv χ m Φ ∧ (∀ c ∈ Φ, c.image (zt χ m) ∈ Φ) ∧ (facets Φ).card = 4 * m + 4 ∧
        ∀ c, c ∈ facets Φ ↔ ∃ a : Cop Bool (FussVtx B), a.vx ∈ verts (cpfL cs χ m) ∧ c = {a, zt χ m a}

end FUSSA1

namespace FUSSA1

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Plane

variable {B : Type}

/-- a nonzero `y` and `i y` are independent over `ℝ` -/
theorem cx_ind {y : (B →₀ ℝ) × (B →₀ ℝ)} (hy : y ≠ 0) {α β : ℝ} (h : α • y + β • rotL B (Real.pi / 2) y = 0) : α = 0 ∧ β = 0 := by
  rw [rotL_apply, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, zero_smul, one_smul, zero_sub, _root_.add_zero, smul_neg] at h1 h2
  have e1 : (α ^ 2 + β ^ 2) • y.1 = 0 := by
    have : (α ^ 2 + β ^ 2) • y.1 = α • (α • y.1 + -(β • y.2)) + β • (α • y.2 + β • y.1) := by module
    rw [this, h1, h2]; simp
  have e2 : (α ^ 2 + β ^ 2) • y.2 = 0 := by
    have : (α ^ 2 + β ^ 2) • y.2 = α • (α • y.2 + β • y.1) - β • (α • y.1 + -(β • y.2)) := by module
    rw [this, h1, h2]; simp
  have e3 : α ^ 2 + β ^ 2 = 0 := by
    by_contra h0
    exact hy (Prod.ext ((smul_eq_zero.1 e1).resolve_left h0) ((smul_eq_zero.1 e2).resolve_left h0))
  exact ⟨by nlinarith [sq_nonneg α, sq_nonneg β], by nlinarith [sq_nonneg α, sq_nonneg β]⟩

theorem both_zero {l l' A A' : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hA : 0 < A) (hA' : 0 < A') (h : l * A + l' * A' = 0) : l = 0 ∧ l' = 0 := by
  have h1 := mul_nonneg hl hA.le
  have h2 := mul_nonneg hl' hA'.le
  exact ⟨(mul_eq_zero.1 (by linarith : l * A = 0)).resolve_right hA.ne', (mul_eq_zero.1 (by linarith : l' * A' = 0)).resolve_right hA'.ne'⟩

theorem rot_dec (θ : ℝ) (y : (B →₀ ℝ) × (B →₀ ℝ)) : rotL B θ y = Real.cos θ • y + Real.sin θ • rotL B (Real.pi / 2) y := by
  rw [rotL_apply, rotL_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext <;> simp <;> ring

/-- a combination of two turned copies of `y` -/
theorem comb_dec (l l' θ θ' : ℝ) (y : (B →₀ ℝ) × (B →₀ ℝ)) :
    l • rotL B θ y + l' • rotL B θ' y = (l * Real.cos θ + l' * Real.cos θ') • y + (l * Real.sin θ + l' * Real.sin θ') • rotL B (Real.pi / 2) y := by
  rw [rot_dec θ, rot_dec θ']; module

theorem pair_ind {y : (B →₀ ℝ) × (B →₀ ℝ)} (hy : y ≠ 0) {t : ℝ} (ht : Real.sin t ≠ 0) {l l' : ℝ} (h : l • y + l' • rotL B t y = 0) : l = 0 ∧ l' = 0 := by
  have h0 : l • rotL B 0 y + l' • rotL B t y = 0 := by rw [show rotL B 0 y = y by rw [rotL_apply]; simp]; exact h
  rw [comb_dec] at h0
  obtain ⟨h1, h2⟩ := cx_ind hy h0
  rw [Real.sin_zero, mul_zero, _root_.zero_add] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_right ht
  rw [h3, Real.cos_zero] at h1
  exact ⟨by linarith, h3⟩

/-- `ζ² = 2 cos t ζ - 1` -/
theorem two_step (t : ℝ) (y : (B →₀ ℝ) × (B →₀ ℝ)) : rotL B t (rotL B t y) = (2 * Real.cos t) • rotL B t y - y := by
  rw [← rotL_add, rot_dec (t + t), rot_dec t, Real.cos_add, Real.sin_add]
  have : Real.cos t * Real.cos t - Real.sin t * Real.sin t = 2 * Real.cos t * Real.cos t - 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
  rw [this]; module

/-- **the point of one cone**: `y + ζ y` is in the cone on `ζ^a y`, `ζ^(a+1) y` only for `a = 0`, with both coefficients positive -/
theorem one_cone {y : (B →₀ ℝ) × (B →₀ ℝ)} (hy : y ≠ 0) {L : ℕ} (hL : 2 ≤ L) {a : ℤ} (ha : -(L : ℤ) < a) (ha' : a ≤ L) {l l' : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (h : l • rotL B (Real.pi * a / L) y + l' • rotL B (Real.pi * (a + 1) / L) y = y + rotL B (Real.pi / L) y) : a = 0 ∧ 0 < l ∧ 0 < l' := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hpi := Real.pi_pos
  set s := Real.pi / (2 * L) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < Real.pi / 2 := by
    rw [hs, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith)
  have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith, hs1⟩
  have h2 := congrArg (rotL B (-s)) h
  have t1 : Real.pi * a / L = 2 * a * s := by rw [hs]; field_simp
  have t2 : Real.pi * (a + 1) / L = (2 * a + 2) * s := by rw [hs]; field_simp
  have t3 : Real.pi / L = 2 * s := by rw [hs]; field_simp
  rw [map_add, map_add, map_smul, map_smul, t1, t2, t3, ← rotL_add, ← rotL_add, ← rotL_add, show -s + 2 * a * s = (2 * a - 1) * s by ring,
    show -s + (2 * a + 2) * s = (2 * a + 1) * s by ring, show -s + 2 * s = s by ring, comb_dec] at h2
  have h3 : rotL B (-s) y + rotL B s y = (2 * Real.cos s) • y + (0 : ℝ) • rotL B (Real.pi / 2) y := by
    have := comb_dec 1 1 (-s) s y
    rw [one_smul, one_smul, Real.cos_neg, Real.sin_neg] at this
    rw [this]; congr 2 <;> ring
  rw [h3] at h2
  have h4 : (l * Real.cos ((2 * a - 1) * s) + l' * Real.cos ((2 * a + 1) * s) - 2 * Real.cos s) • y +
      (l * Real.sin ((2 * a - 1) * s) + l' * Real.sin ((2 * a + 1) * s)) • rotL B (Real.pi / 2) y = 0 := by
    have h5 := sub_eq_zero.2 h2
    rw [← h5]; module
  obtain ⟨g1, g2⟩ := cx_ind hy h4
  have hLs : (2 * (L : ℝ)) * s = Real.pi := by rw [hs]; field_simp
  have sgn : ∀ n : ℤ, 0 < n → n < 2 * L → 0 < Real.sin ((n : ℝ) * s) := by
    intro n h0 h1
    have h0' : (0 : ℝ) < n := by exact_mod_cast h0
    have h1' : (n : ℝ) < 2 * L := by exact_mod_cast h1
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos h0' hs0) (by rw [← hLs]; exact mul_lt_mul_of_pos_right h1' hs0)
  have c1 : (2 * (a : ℝ) - 1) * s = ((2 * a - 1 : ℤ) : ℝ) * s := by push_cast; ring
  have c2 : (2 * (a : ℝ) + 1) * s = ((2 * a + 1 : ℤ) : ℝ) * s := by push_cast; ring
  rcases lt_trichotomy a 0 with h0 | h0 | h0
  · exfalso
    have e1 : Real.sin ((2 * (a : ℝ) - 1) * s) < 0 := by
      have := sgn (1 - 2 * a) (by omega) (by omega)
      rw [show ((1 - 2 * a : ℤ) : ℝ) * s = -((2 * (a : ℝ) - 1) * s) by push_cast; ring, Real.sin_neg] at this; linarith
    have e2 : Real.sin ((2 * (a : ℝ) + 1) * s) < 0 := by
      have := sgn (-1 - 2 * a) (by omega) (by omega)
      rw [show ((-1 - 2 * a : ℤ) : ℝ) * s = -((2 * (a : ℝ) + 1) * s) by push_cast; ring, Real.sin_neg] at this; linarith
    obtain ⟨hl0, hl0'⟩ := both_zero hl hl' (neg_pos.2 e1) (neg_pos.2 e2) (by linarith)
    rw [hl0, hl0'] at g1; linarith
  · subst h0
    refine ⟨rfl, ?_⟩
    simp only [Int.cast_zero, mul_zero, zero_sub, _root_.zero_add, neg_mul, one_mul, Real.cos_neg, Real.sin_neg] at g1 g2
    have e : (l' - l) * Real.sin s = 0 := by linarith
    have e' : l' = l := by linarith [(mul_eq_zero.1 e).resolve_right hsin.ne']
    rw [e'] at g1 ⊢
    have : 0 < l := by
      rcases eq_or_lt_of_le hl with h | h
      · rw [← h] at g1; linarith
      · exact h
    exact ⟨this, this⟩
  · exfalso
    have e1 : 0 < Real.sin ((2 * (a : ℝ) - 1) * s) := by rw [c1]; exact sgn _ (by omega) (by omega)
    rcases eq_or_lt_of_le ha' with h1 | h1
    · have ha1 : (a : ℝ) = L := by exact_mod_cast h1
      rw [ha1, show (2 * (L : ℝ) - 1) * s = Real.pi - s by rw [← hLs]; ring, show (2 * (L : ℝ) + 1) * s = s + Real.pi by rw [← hLs]; ring, Real.cos_pi_sub,
        Real.cos_add_pi] at g1
      linarith [mul_nonneg hl hcos.le, mul_nonneg hl' hcos.le]
    · have e2 : 0 < Real.sin ((2 * (a : ℝ) + 1) * s) := by rw [c2]; exact sgn _ (by omega) (by omega)
      obtain ⟨hl0, hl0'⟩ := both_zero hl hl' e1 e2 g2
      rw [hl0, hl0'] at g1; linarith

end Plane

end FUSSA1

namespace FUSSA1

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section One

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m) (hB : Fintype.card Q.B = 1)

local notation "XX" => P1OF.cpfL Q.cs χ m

local notation "Vx" => FUSS.FussVtx Q.B

local notation "stp" => fun (n : ℤ) => rotL Q.B (Real.pi * (n : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2))

include hB in
theorem one_node (i j : Q.B) : i = j := (Fintype.card_le_one_iff.1 hB.le) i j

include hB in
theorem h_two (i : Q.B) (χ' : Bicolouring Q.cs) : χ'.order = 2 := by
  have hs1 : Q.cs.simple i ≠ 1 := fun h => by
    have := Q.cs.length_simple i
    rw [h, Q.cs.length_one] at this; exact absurd this (by decide)
  have hW2 : ∀ g : Q.G, g = 1 ∨ g = Q.cs.simple i := by
    intro g
    refine Q.cs.simple_induction_left (p := fun g => g = 1 ∨ g = Q.cs.simple i) g (Or.inl rfl) ?_
    intro w j hw
    obtain rfl := one_node Q hB i j
    rcases hw with rfl | rfl
    · exact Or.inr (mul_one _)
    · exact Or.inl (Q.cs.simple_mul_simple_self i)
  have hW : Nat.card Q.G = 2 := by
    classical
    have : Fintype Q.G := Fintype.ofFinite Q.G
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_two]
    exact ⟨1, Q.cs.simple i, hs1.symm, Finset.ext fun g => by simp [hW2 g]⟩
  have h1 := SGINST.two_le_order Q.cs χ' Q.irr
  have h2 : χ'.order ∣ Nat.card Q.G := orderOf_dvd_natCard _
  rw [hW] at h2
  exact le_antisymm (Nat.le_of_dvd two_pos h2) h1

theorem fin_one : Module.finrank ℝ (Q.B →₀ ℝ) = Fintype.card Q.B := Module.finrank_finsupp_self ℝ

include hχ hm hB in
theorem face_one {t : Finset Vx} (ht : t ∈ XX) : t = ∅ ∨ ∃ v ∈ verts XX, t = {v} := by
  have h := (pts_ind Q hχ hm ht).fintype_card_le_finrank
  rw [fin_one, hB, Fintype.card_coe] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
  · exact Or.inl (Finset.card_eq_zero.1 h)
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
    exact Or.inr ⟨v, face_vert Q hχ hm ht (Finset.mem_singleton_self v), rfl⟩

include hχ hm in
theorem vert_face {v : Vx} (hv : v ∈ verts XX) : ({v} : Finset Vx) ∈ XX := (Finset.mem_filter.1 hv).2

include hB in
/-- in rank one each element of `W` is `±1` on `V` -/
theorem pm (w : Q.G) (y : Q.B →₀ ℝ) (hy : y ≠ 0) : grp Q w y = y ∨ grp Q w y = -y := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' y hy).1 (by rw [fin_one, hB]) (grp Q w y)
  have h1 : bf Q (grp Q w y) (grp Q w y) = bf Q y y := by rw [bf_grp]
  rw [← hc, bf_smul, smul_bf] at h1
  have h2 := form_pos Q hy
  have h3 : (c - 1) * (c + 1) = 0 := by
    have : (c - 1) * (c + 1) * bf Q y y = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).resolve_right h2.ne'
  rcases mul_eq_zero.1 h3 with h | h
  · left; rw [← hc, show c = 1 by linarith, one_smul]
  · right; rw [← hc, show c = -1 by linarith, neg_smul, one_smul]

include hχ hm hB in
/-- the vertices form one orbit of `R` -/
theorem one_orbit {v v0 : Vx} (hv : v ∈ verts XX) (hv0 : v0 ∈ verts XX) : ∃ k : ℕ, k < m * hh Q + 2 ∧ v = (R3EVEN.fuR χ m)^[k] v0 := by
  obtain ⟨⟨x, p⟩, h1, ⟨z, hz⟩, rfl⟩ := (mem_verts Q hχ hm v).1 hv
  obtain ⟨⟨x', p'⟩, h1', ⟨z', hz'⟩, rfl⟩ := (mem_verts Q hχ hm v0).1 hv0
  dsimp only at h1 h1' hz hz'
  subst hz hz'
  have key : ∀ {x : (Q.B →₀ ℝ) × ℕ} (_ : Lab Q m true x) (z : Q.G), ray χ m false (cv Q m (x, grp Q z (vec Q m true x))) =
      phv (m * hh Q) ((m : ℤ) * (slc Q true x.1 : ℤ) - 2 * ((x.2 : ℤ) - 1)) (grp Q z (L Q true x.1)) := by
    intro x hx z
    have h3 := vec_sgn (lab_le Q m hx) z
    unfold pv at h3
    dsimp only at h3
    rw [ray_cv Q hχ hm false hx, ← rotL_phv, h3, rotL_phv]
    exact phv_same (by simp [bt]) _
  obtain ⟨n, hn, hn1, -, -⟩ := lab_slc h1
  obtain ⟨n', hn', hn1', -, -⟩ := lab_slc h1'
  obtain ⟨j, g, hj, hL, -⟩ := L_weight Q (lab_pos Q m h1) hn
  obtain ⟨j', g', hj', hL', -⟩ := L_weight Q (lab_pos Q m h1') hn'
  obtain rfl := one_node Q hB j j'
  have h2 : hh Q = 2 := h_two Q hB j Q.chi
  have hnn : n = n' := by
    rw [hj, fr_true, fr_true] at hj'
    have h3 : decide (n % 2 = 0) = decide (n' % 2 = 0) := by simpa using hj'
    have h4 : n % 2 = 0 ↔ n' % 2 = 0 := decide_eq_decide.1 h3
    omega
  have hray : ∃ k : ℤ, ray χ m false (cv Q m (x, grp Q z (vec Q m true x))) = stp (-2 * k) (ray χ m false (cv Q m (x', grp Q z' (vec Q m true x')))) := by
    rw [key h1 z, key h1' z', hn, hn', hnn, hL, hL', ← grp_mul, ← grp_mul]
    dsimp only
    have h5 : grp Q (z * g) (om Q j) = grp Q (z' * g') (om Q j) ∨ grp Q (z * g) (om Q j) = -grp Q (z' * g') (om Q j) := by
      rcases pm Q hB (z * g) (om Q j) (om_ne Q j) with e | e <;> rcases pm Q hB (z' * g') (om Q j) (om_ne Q j) with e' | e' <;> rw [e, e'] <;> simp
    rcases h5 with e | e
    · refine ⟨(x.2 : ℤ) - x'.2, ?_⟩
      rw [rotL_phv, e]
      exact phv_same (by ring) _
    · refine ⟨(x.2 : ℤ) - x'.2 + (m + 1), ?_⟩
      rw [rotL_phv, e]
      exact phv_neg 0 (by rw [h2]; push_cast; ring) _
  obtain ⟨k, hk⟩ := hray
  set N : ℤ := ((m * hh Q : ℕ) : ℤ) + 2 with hN
  have hNp : 0 < N := by omega
  have hk0 := Int.emod_nonneg k hNp.ne'
  have hk1 := Int.emod_lt_of_pos k hNp
  obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le hk0
  refine ⟨k', by omega, ray_inj' Q hχ hm hv (Rit Q hχ hm k' hv0).1 (b := false) ?_⟩
  rw [(Rit Q hχ hm k' hv0).2 false, hk]
  have h6 := stp_add Q (m := m) (2 * N * (-(k / N))) (-2 * (k' : ℤ)) (ray χ m false (cv Q m (x', grp Q z' (vec Q m true x'))))
  have h7 := stp_full Q (m := m) (-(k / N)) (stp (-2 * (k' : ℤ)) (ray χ m false (cv Q m (x', grp Q z' (vec Q m true x')))))
  have h8 : 2 * N * (-(k / N)) + -2 * (k' : ℤ) = -2 * k := by
    have := Int.emod_add_mul_ediv k N
    rw [hk'] at this
    change (k' : ℤ) + N * (k / N) = k at this
    linear_combination (-2) * this
  rw [h8] at h6
  exact (h6.symm.trans h7)

include hχ hm hB in
theorem verts_card {v0 : Vx} (hv0 : v0 ∈ verts XX) : (verts XX).card = m * hh Q + 2 := by
  have hh' := hh_order Q hχ
  have e : verts XX = (Finset.range (m * hh Q + 2)).image fun k => (R3EVEN.fuR χ m)^[k] v0 := by
    ext v
    rw [Finset.mem_image]
    constructor
    · intro hv
      obtain ⟨k, h1, h2⟩ := one_orbit Q hχ hm hB hv hv0
      exact ⟨k, Finset.mem_range.2 h1, h2.symm⟩
    · rintro ⟨k, -, rfl⟩; exact (Rit Q hχ hm k hv0).1
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  have key : ∀ i j : ℕ, i < j → j < m * hh Q + 2 → (R3EVEN.fuR χ m)^[i] v0 ≠ (R3EVEN.fuR χ m)^[j] v0 := by
    intro i j hij hj h
    have h1 := (group_rel Q hχ hm (Rit Q hχ hm i hv0).1).2.1 (j - i) (by omega) (by rw [← hh']; omega)
    apply h1
    rw [← Function.iterate_add_apply, show j - i + i = j by omega]; exact h.symm
  intro i hi j hj h
  have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
  have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (key i j h1 hj')
  · exact h1
  · exact absurd h.symm (key j i h1 hi')

/-- the ray of a vertex of a copy -/
noncomputable def rr (χ : Bicolouring Q.cs) (m : ℕ) (a : Cop Bool Vx) : (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := ray χ m a.cp a.vx

include hχ hm in
theorem rr_inj {a b : Cop Bool Vx} (ha : a.vx ∈ verts XX) (hb : b.vx ∈ verts XX) (h : rr Q χ m a = rr Q χ m b) : a = b := by
  obtain ⟨h1, h2⟩ := ray_inj Q hχ hm ha hb one_pos (h.trans (one_smul ℝ _).symm)
  cases a; cases b; simp only at h1 h2; rw [h1, h2]

theorem zt_cp (a : Cop Bool Vx) : (zt χ m a).cp = !a.cp := by obtain ⟨b, v⟩ := a; cases b <;> rfl

theorem zt_ne (a : Cop Bool Vx) : zt χ m a ≠ a := fun h => by
  have := zt_cp Q (χ := χ) (m := m) a
  rw [h] at this; revert this; cases a.cp <;> decide

include hχ hm in
theorem zt_vert {a : Cop Bool Vx} (ha : a.vx ∈ verts XX) : (zt χ m a).vx ∈ verts XX := by
  obtain ⟨b, v⟩ := a
  cases b
  · exact ha
  · exact (Rit Q hχ hm _ ha).1

include hχ hm in
theorem zt_rr {a : Cop Bool Vx} (ha : a.vx ∈ verts XX) : rr Q χ m (zt χ m a) = stp 1 (rr Q χ m a) := by
  obtain ⟨b, v⟩ := a
  cases b
  · exact ray_tt Q hχ v
  · change ray χ m false ((R3EVEN.fuR χ m)^[m * χ.order + 1] v) = stp 1 (ray χ m true v)
    rw [(Rit Q hχ hm _ ha).2 false, ray_tt Q hχ, stp_add]
    have h := stp_full Q (m := m) (-1) (stp 2 (ray χ m false v))
    rw [stp_add] at h
    rw [show (1 : ℤ) + 1 = 2 from rfl, ← h]
    dsimp only
    rw [show (-2 * ((m * χ.order + 1 : ℕ) : ℤ)) = 2 * (((m * hh Q : ℕ) : ℤ) + 2) * -1 + 2 by rw [hh_order Q hχ]; push_cast; ring]

include hχ hm in
theorem zt_inj {a b : Cop Bool Vx} (ha : a.vx ∈ verts XX) (hb : b.vx ∈ verts XX) (h : zt χ m a = zt χ m b) : a = b := by
  refine rr_inj Q hχ hm ha hb ?_
  have h1 : stp 1 (rr Q χ m a) = stp 1 (rr Q χ m b) := by rw [← zt_rr Q hχ hm ha, ← zt_rr Q hχ hm hb, h]
  have h2 := congrArg (stp (-1)) h1
  rw [stp_add, stp_add] at h2
  exact ((stp_zero Q _).symm.trans h2).trans (stp_zero Q _)

include hχ hm in
theorem pred {a : Cop Bool Vx} (ha : a.vx ∈ verts XX) : ∃ b : Cop Bool Vx, b.vx ∈ verts XX ∧ zt χ m b = a := by
  obtain ⟨b, v⟩ := a
  cases b
  · refine ⟨⟨true, R3EVEN.fuR χ m v⟩, R_vert Q hχ hm ha, ?_⟩
    have h := (group_rel Q hχ hm ha).1
    change (⟨false, (R3EVEN.fuR χ m)^[m * χ.order + 1] (R3EVEN.fuR χ m v)⟩ : Cop Bool Vx) = ⟨false, v⟩
    rw [← Function.iterate_succ_apply]; exact congrArg _ h
  · exact ⟨⟨false, v⟩, ha, rfl⟩

theorem sin_ne : Real.sin (Real.pi * (((1 : ℤ)) : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2)) ≠ 0 := by
  have hp := Real.pi_pos
  refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [div_lt_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ ((m * hh Q : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at this ⊢
  nlinarith

include hχ hm in
theorem rr_ne {a : Cop Bool Vx} (ha : a.vx ∈ verts XX) : rr Q χ m a ≠ 0 := ray_ne Q hχ hm a.cp ha

include hχ hm in
theorem rr_ind {a : Cop Bool Vx} (ha : a.vx ∈ verts XX) {l l' : ℝ} (h : l • rr Q χ m a + l' • rr Q χ m (zt χ m a) = 0) : l = 0 ∧ l' = 0 := by
  rw [zt_rr Q hχ hm ha] at h
  exact pair_ind (rr_ne Q hχ hm ha) (sin_ne Q) h

include hχ hm in
theorem rr_two {a : Cop Bool Vx} (ha : a.vx ∈ verts XX) : ∃ t : ℝ, rr Q χ m (zt χ m (zt χ m a)) = t • rr Q χ m (zt χ m a) - rr Q χ m a := by
  refine ⟨2 * Real.cos (Real.pi * (((1 : ℤ)) : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2)), ?_⟩
  rw [zt_rr Q hχ hm (zt_vert Q hχ hm ha), zt_rr Q hχ hm ha]
  exact two_step _ _

include hχ hm in
theorem zt_zt_ne {a : Cop Bool Vx} (ha : a.vx ∈ verts XX) : zt χ m (zt χ m a) ≠ a := by
  intro h
  obtain ⟨t, ht⟩ := rr_two Q hχ hm ha
  rw [h] at ht
  have := (rr_ind Q hχ hm ha (l := -2) (l' := t) (by rw [show t • rr Q χ m (zt χ m a) = rr Q χ m a + rr Q χ m a by nth_rewrite 1 [ht]; abel]; module)).1
  norm_num at this

end One

end FUSSA1

namespace FUSSA1

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Fan

open Classical

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m) (hB : Fintype.card Q.B = 1)

local notation "XX" => P1OF.cpfL Q.cs χ m

local notation "Vx" => FUSS.FussVtx Q.B

local notation "stp" => fun (n : ℤ) => rotL Q.B (Real.pi * (n : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2))

theorem stp_congr {n n' : ℤ} (h : n = n') (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : stp n z = stp n' z := by rw [h]

/-- the vertices of the two copies -/
noncomputable def UU (χ : Bicolouring Q.cs) (m : ℕ) : Finset (Cop Bool Vx) := (verts (P1OF.cpfL Q.cs χ m)).image (Cop.mk false) ∪ (verts (P1OF.cpfL Q.cs χ m)).image (Cop.mk true)

theorem mem_UU {a : Cop Bool Vx} : a ∈ UU Q χ m ↔ a.vx ∈ verts XX := by
  obtain ⟨b, v⟩ := a
  unfold UU
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩) <;> · obtain ⟨-, rfl⟩ := Cop.mk.inj h; exact hx
  · intro h
    cases b
    · exact Or.inl ⟨v, h, rfl⟩
    · exact Or.inr ⟨v, h, rfl⟩

/-- the fan -/
noncomputable def PP (χ : Bicolouring Q.cs) (m : ℕ) : Finset (Finset (Cop Bool Vx)) := (UU Q χ m).powerset.filter fun c => ∃ a ∈ UU Q χ m, c ⊆ {a, zt χ m a}

include hχ hm in
theorem mem_PP {c : Finset (Cop Bool Vx)} : c ∈ PP Q χ m ↔ ∃ a : Cop Bool Vx, a.vx ∈ verts XX ∧ c ⊆ {a, zt χ m a} := by
  unfold PP
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨-, a, ha, h⟩; exact ⟨a, (mem_UU Q).1 ha, h⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨h.trans ?_, a, (mem_UU Q).2 ha, h⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (mem_UU Q).2 ha
    · rw [Finset.mem_singleton.1 hx]; exact (mem_UU Q).2 (zt_vert Q hχ hm ha)

theorem pair_card (a : Cop Bool Vx) : ({a, zt χ m a} : Finset (Cop Bool Vx)).card = 2 := Finset.card_pair (zt_ne Q a).symm

include hχ hm in
theorem mem_fac {c : Finset (Cop Bool Vx)} : c ∈ facets (PP Q χ m) ↔ ∃ a : Cop Bool Vx, a.vx ∈ verts XX ∧ c = {a, zt χ m a} := by
  unfold F1.facets
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, h⟩ := (mem_PP Q hχ hm).1 h1
    exact ⟨a, ha, h2 _ ((mem_PP Q hχ hm).2 ⟨a, ha, Finset.Subset.refl _⟩) h⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(mem_PP Q hχ hm).2 ⟨a, ha, Finset.Subset.refl _⟩, fun t ht hs => ?_⟩
    obtain ⟨b, -, hb⟩ := (mem_PP Q hχ hm).1 ht
    refine Finset.eq_of_subset_of_card_le hs ((Finset.card_le_card hb).trans ?_)
    rw [pair_card, pair_card]

include hχ hm in
theorem PP_cx {a : Cop Bool Vx} (ha : a.vx ∈ verts XX) : IsComplex (PP Q χ m) := by
  refine ⟨(mem_PP Q hχ hm).2 ⟨a, ha, Finset.empty_subset _⟩, fun s hs t ht => ?_⟩
  obtain ⟨b, hb, h⟩ := (mem_PP Q hχ hm).1 hs
  exact (mem_PP Q hχ hm).2 ⟨b, hb, ht.trans h⟩

theorem er1 {a b : Cop Bool Vx} (h : a ≠ b) : ({a, b} : Finset (Cop Bool Vx)).erase a = {b} := by
  ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact absurd h2 h1
    · exact h2
  · rintro rfl; exact ⟨h.symm, Or.inr rfl⟩

theorem er2 {a b : Cop Bool Vx} (h : a ≠ b) : ({a, b} : Finset (Cop Bool Vx)).erase b = {a} := by rw [Finset.pair_comm]; exact er1 Q h.symm

include hχ hm in
/-- the facets that contain `zt a` -/
theorem fac_up {a : Cop Bool Vx} (ha : a.vx ∈ verts XX) {c : Finset (Cop Bool Vx)} (hc : c ∈ facets (PP Q χ m)) (h : {zt χ m a} ⊆ c) :
    c = {a, zt χ m a} ∨ c = {zt χ m a, zt χ m (zt χ m a)} := by
  obtain ⟨b, hb, rfl⟩ := (mem_fac Q hχ hm).1 hc
  rcases Finset.mem_insert.1 (Finset.singleton_subset_iff.1 h) with h1 | h1
  · right; rw [h1]
  · left; rw [zt_inj Q hχ hm ha hb (Finset.mem_singleton.1 h1)]

theorem lin_two {y y' : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)} (h : ∀ l l' : ℝ, l • y + l' • y' = 0 → l = 0 ∧ l' = 0) (hB : Fintype.card Q.B = 1) :
    ∃ ℓ : ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ℝ, ℓ y = 1 ∧ ℓ y' = 0 := by
  have hI : LinearIndependent ℝ ![y, y'] := LinearIndependent.pair_iff.2 h
  have hc : Fintype.card (Fin 2) = Module.finrank ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) := by rw [Module.finrank_prod, fin_one, hB]; rfl
  let b := basisOfLinearIndependentOfCardEqFinrank hI hc
  have hb : ∀ i, b i = ![y, y'] i := fun i => by rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨b.coord 0, ?_, ?_⟩
  · have := hb 0
    rw [show y = b 0 from this.symm, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  · have := hb 1
    rw [show y' = b 1 from this.symm, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (by decide)]

include hχ hm hB in
/-- each vertex of the copies has the ray of a given vertex, turned by `a` steps, `-L < a ≤ L` -/
theorem turn {a a0 : Cop Bool Vx} (ha : a.vx ∈ verts XX) (ha0 : a0.vx ∈ verts XX) :
    ∃ k : ℤ, -((m * hh Q + 2 : ℕ) : ℤ) < k ∧ k ≤ ((m * hh Q + 2 : ℕ) : ℤ) ∧ rr Q χ m a = stp k (rr Q χ m a0) := by
  have h1 : ∃ k : ℤ, rr Q χ m a = stp k (rr Q χ m a0) := by
    obtain ⟨k, -, hk⟩ := one_orbit Q hχ hm hB ha ha0
    have hbt : ∀ b (v : Vx), ray χ m b v = stp (bt b) (ray χ m false v) := by
      intro b v
      cases b
      · exact (stp_zero Q _).symm
      · exact ray_tt Q hχ v
    refine ⟨bt a.cp + (-2 * k + -bt a0.cp), ?_⟩
    unfold rr
    rw [hbt a.cp, hbt a0.cp, hk, (Rit Q hχ hm k ha0).2 false, stp_add, stp_add]
    exact stp_congr Q (by ring) _
  obtain ⟨k, hk⟩ := h1
  set N : ℤ := ((m * hh Q + 2 : ℕ) : ℤ) with hN
  have hNp : 0 < N := by omega
  have hf : ∀ j : ℤ, stp (k + 2 * N * j) (rr Q χ m a0) = stp k (rr Q χ m a0) := by
    intro j
    have := stp_full Q (m := m) j (stp k (rr Q χ m a0))
    rw [stp_add] at this
    rw [← this]
    exact stp_congr Q (by rw [hN]; push_cast; ring) _
  have h2 := Int.emod_nonneg (k + N - 1) (show (2 * N) ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (k + N - 1) (show 0 < 2 * N by omega)
  have h4 := Int.emod_add_mul_ediv (k + N - 1) (2 * N)
  refine ⟨k + 2 * N * (-((k + N - 1) / (2 * N))), ?_, ?_, by rw [hk]; exact (hf _).symm⟩
  · rw [mul_neg]; omega
  · rw [mul_neg]; omega

include hχ hm hB in
/-- the generic point is in one maximal cone only, with positive coefficients -/
theorem gen {a a0 : Cop Bool Vx} (ha : a.vx ∈ verts XX) (ha0 : a0.vx ∈ verts XX) {l l' : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (h : l • rr Q χ m a + l' • rr Q χ m (zt χ m a) = rr Q χ m a0 + rr Q χ m (zt χ m a0)) : a = a0 ∧ 0 < l ∧ 0 < l' := by
  obtain ⟨k, h1, h2, h3⟩ := turn Q hχ hm hB ha ha0
  rw [zt_rr Q hχ hm ha, zt_rr Q hχ hm ha0, h3, stp_add] at h
  dsimp only at h
  have hc : ((m * hh Q : ℕ) : ℝ) + 2 = ((m * hh Q + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hc] at h
  have h4 := one_cone (rr_ne Q hχ hm ha0) (L := m * hh Q + 2) (by omega) h1 h2 hl hl' (by
    rw [show Real.pi * ((k : ℝ) + 1) / ((m * hh Q + 2 : ℕ) : ℝ) = Real.pi * ((1 + k : ℤ) : ℝ) / ((m * hh Q + 2 : ℕ) : ℝ) by push_cast; ring,
      show Real.pi / ((m * hh Q + 2 : ℕ) : ℝ) = Real.pi * ((1 : ℤ) : ℝ) / ((m * hh Q + 2 : ℕ) : ℝ) by push_cast; ring]
    exact h)
  refine ⟨rr_inj Q hχ hm ha ha0 ?_, h4.2⟩
  rw [h3, h4.1]; exact stp_zero Q _

include hχ hm hB in
theorem cert {a0 : Cop Bool Vx} (ha0 : a0.vx ∈ verts XX) : Nonempty (F76.FanCert (⊤ : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) (rr Q χ m) (PP Q χ m)) := by
  have hsum : ∀ (a : Cop Bool Vx) (l : Cop Bool Vx → ℝ), ∑ x ∈ ({a, zt χ m a} : Finset (Cop Bool Vx)), l x • rr Q χ m x = l a • rr Q χ m a + l (zt χ m a) • rr Q χ m (zt χ m a) :=
    fun a l => Finset.sum_pair (zt_ne Q a).symm
  refine ⟨⟨PP_cx Q hχ hm ha0, ?_, ?_, fun _ _ _ _ => Submodule.mem_top, ?_, ?_, rr Q χ m a0 + rr Q χ m (zt χ m a0), Submodule.mem_top, ?_, ?_⟩⟩
  · intro c hc
    obtain ⟨a, -, rfl⟩ := (mem_fac Q hχ hm).1 hc
    rw [pair_card, finrank_top, Module.finrank_prod, fin_one, hB]
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := (mem_fac Q hχ hm).1 hc
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    let l : Cop Bool Vx → ℝ := fun y => if h : y ∈ ({a, zt χ m a} : Finset (Cop Bool Vx)) then g ⟨y, h⟩ else 0
    have hl : ∀ x : ({a, zt χ m a} : Finset (Cop Bool Vx)), l x.1 = g x := fun x => by simp only [l]; rw [dite_eq_left x.2]
    have h0 : ∑ y ∈ ({a, zt χ m a} : Finset (Cop Bool Vx)), l y • rr Q χ m y = 0 := by
      rw [← Finset.sum_coe_sort _ (fun y => l y • rr Q χ m y), ← hg]
      exact Finset.sum_congr rfl fun y _ => by rw [hl]
    rw [hsum] at h0
    obtain ⟨h1, h2⟩ := rr_ind Q hχ hm ha h0
    rw [← hl]
    rcases Finset.mem_insert.1 x.2 with h | h
    · rw [h]; exact h1
    · rw [Finset.mem_singleton.1 h]; exact h2
  · intro c hc x hx
    obtain ⟨a, ha, rfl⟩ := (mem_fac Q hχ hm).1 hc
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [er1 Q (zt_ne Q x).symm]
      refine ⟨{zt χ m x, zt χ m (zt χ m x)}, ⟨(mem_fac Q hχ hm).2 ⟨_, zt_vert Q hχ hm ha, rfl⟩, ?_, by simp⟩, ?_⟩
      · intro h
        have : x ∈ ({zt χ m x, zt χ m (zt χ m x)} : Finset (Cop Bool Vx)) := by rw [h]; simp
        rcases Finset.mem_insert.1 this with h1 | h1
        · exact zt_ne Q x h1.symm
        · exact zt_zt_ne Q hχ hm ha (Finset.mem_singleton.1 h1).symm
      · rintro c' ⟨h1, h2, h3⟩
        exact (fac_up Q hχ hm ha h1 h3).resolve_left h2
    · obtain rfl := Finset.mem_singleton.1 hx
      rw [er2 Q (zt_ne Q a).symm]
      obtain ⟨b, hb, rfl⟩ := pred Q hχ hm ha
      refine ⟨{b, zt χ m b}, ⟨(mem_fac Q hχ hm).2 ⟨_, hb, rfl⟩, ?_, by simp⟩, ?_⟩
      · intro h
        have : b ∈ ({zt χ m b, zt χ m (zt χ m b)} : Finset (Cop Bool Vx)) := by rw [← h]; simp
        rcases Finset.mem_insert.1 this with h1 | h1
        · exact zt_ne Q b h1.symm
        · exact zt_zt_ne Q hχ hm hb (Finset.mem_singleton.1 h1).symm
      · rintro c' ⟨h1, h2, h3⟩
        exact (fac_up Q hχ hm hb h1 h3).resolve_right h2
  · intro c hc x hx c' hc' hne hs
    obtain ⟨a, ha, rfl⟩ := (mem_fac Q hχ hm).1 hc
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [er1 Q (zt_ne Q x).symm] at hs ⊢
      obtain ⟨ℓ, h1, h2⟩ := lin_two Q (fun l l' => rr_ind Q hχ hm ha) hB
      refine ⟨ℓ, h1, fun b hb => by rw [Finset.mem_singleton.1 hb]; exact h2, fun b hb hbc => ?_⟩
      rw [(fac_up Q hχ hm ha hc' hs).resolve_left hne] at hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact absurd (by simp) hbc
      · obtain ⟨t, ht⟩ := rr_two Q hχ hm ha
        rw [Finset.mem_singleton.1 hb, ht, map_sub, map_smul, h1, h2, smul_zero]; norm_num
    · obtain rfl := Finset.mem_singleton.1 hx
      rw [er2 Q (zt_ne Q a).symm] at hs ⊢
      obtain ⟨ℓ, h1, h2⟩ := lin_two Q (y := rr Q χ m (zt χ m a)) (y' := rr Q χ m a) (fun l l' h => (rr_ind Q hχ hm ha ((add_comm _ _).trans h)).symm) hB
      refine ⟨ℓ, h1, fun b hb => by rw [Finset.mem_singleton.1 hb]; exact h2, fun d hd hdc => ?_⟩
      obtain ⟨b, hb, rfl⟩ := pred Q hχ hm ha
      rw [(fac_up Q hχ hm hb hc' hs).resolve_right hne] at hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · obtain ⟨t, ht⟩ := rr_two Q hχ hm hb
        have h3 : rr Q χ m d = t • rr Q χ m (zt χ m d) - rr Q χ m (zt χ m (zt χ m d)) := by rw [ht]; abel
        rw [h3, map_sub, map_smul, h1, h2, smul_zero]; norm_num
      · rw [Finset.mem_singleton.1 hd] at hdc; exact absurd (by simp) hdc
  · rintro c hc s hs ⟨l, hl, hp⟩
    obtain ⟨a, ha, rfl⟩ := (mem_fac Q hχ hm).1 hc
    let l1 : Cop Bool Vx → ℝ := fun x => if x ∈ s then l x else 0
    have hl1 : ∀ x, 0 ≤ l1 x := fun x => by simp only [l1]; split_ifs with h; exacts [hl x h, le_rfl]
    have h1 : ∑ x ∈ ({a, zt χ m a} : Finset (Cop Bool Vx)), l1 x • rr Q χ m x = rr Q χ m a0 + rr Q χ m (zt χ m a0) := by
      rw [hp]
      simp only [l1, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hs.1]
    rw [hsum] at h1
    obtain ⟨-, h2, h3⟩ := gen Q hχ hm hB ha ha0 (hl1 _) (hl1 _) h1
    apply hs.2
    intro x hx
    by_contra hxs
    have h4 : l1 x = 0 := by simp only [l1]; rw [ite_eq_right hxs]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [h4] at h2; exact lt_irrefl _ h2
    · rw [← Finset.mem_singleton.1 hx, h4] at h3; exact lt_irrefl _ h3
  · refine ⟨{a0, zt χ m a0}, ⟨(mem_fac Q hχ hm).2 ⟨a0, ha0, rfl⟩, fun _ => 1, fun _ _ => zero_le_one, by rw [hsum, one_smul, one_smul]⟩, ?_⟩
    rintro c ⟨hc, l, hl, hp⟩
    obtain ⟨a, ha, rfl⟩ := (mem_fac Q hχ hm).1 hc
    rw [hsum] at hp
    rw [(gen Q hχ hm hB ha ha0 (hl a (by simp)) (hl _ (by simp)) hp.symm).1]

include hχ hm in
/-- a vertex map that commutes with `zt`, or inverts it, keeps the fan -/
theorem keep {T : Cop Bool Vx → Cop Bool Vx} (hT : ∀ a : Cop Bool Vx, a.vx ∈ verts XX → (T a).vx ∈ verts XX)
    (h : ∀ a : Cop Bool Vx, a.vx ∈ verts XX → T (zt χ m a) = zt χ m (T a) ∨ zt χ m (T (zt χ m a)) = T a) {c : Finset (Cop Bool Vx)} (hc : c ∈ PP Q χ m) : c.image T ∈ PP Q χ m := by
  obtain ⟨a, ha, hca⟩ := (mem_PP Q hχ hm).1 hc
  have h1 := Finset.image_subset_image (f := T) hca
  rw [Finset.image_insert, Finset.image_singleton] at h1
  rcases h a ha with e | e
  · exact (mem_PP Q hχ hm).2 ⟨T a, hT a ha, by rw [← e]; exact h1⟩
  · exact (mem_PP Q hχ hm).2 ⟨T (zt χ m a), hT _ (zt_vert Q hχ hm ha), by rw [e, Finset.pair_comm]; exact h1⟩

include hχ hm hB in
theorem halves (b : Bool) (s : Finset Vx) : s.image (Cop.mk b) ∈ PP Q χ m ↔ s ∈ XX := by
  constructor
  · intro h
    obtain ⟨a, ha, h1⟩ := (mem_PP Q hχ hm).1 h
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨v, hv⟩
    · exact (cpf_cx Q hχ hm).1
    · have key : ∀ x ∈ s, ∃ d : Cop Bool Vx, d ∈ ({a, zt χ m a} : Finset (Cop Bool Vx)) ∧ d.cp = b ∧ d.vx = x := fun x hx => ⟨_, h1 (Finset.mem_image_of_mem _ hx), rfl, rfl⟩
      have hone : ∀ x ∈ s, x = v := by
        intro x hx
        obtain ⟨d, hd, hd1, hd2⟩ := key x hx
        obtain ⟨e, he, he1, he2⟩ := key v hv
        have hcp := zt_cp Q (χ := χ) (m := m) a
        have : d = e := by
          rcases Finset.mem_insert.1 hd with rfl | hd <;> rcases Finset.mem_insert.1 he with rfl | he
          · rfl
          · rw [Finset.mem_singleton.1 he, hcp, hd1] at he1; exact absurd he1 (by cases b <;> decide)
          · rw [Finset.mem_singleton.1 hd, hcp, he1] at hd1; exact absurd hd1 (by cases b <;> decide)
          · rw [Finset.mem_singleton.1 hd, Finset.mem_singleton.1 he]
        rw [← hd2, ← he2, this]
      have hs : s = {v} := Finset.eq_singleton_iff_unique_mem.2 ⟨hv, hone⟩
      obtain ⟨d, hd, -, hd2⟩ := key v hv
      rw [hs]
      refine vert_face Q hχ hm ?_
      rw [← hd2]
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact ha
      · rw [Finset.mem_singleton.1 hd]; exact zt_vert Q hχ hm ha
  · intro h
    rcases face_one Q hχ hm hB h with rfl | ⟨v, hv, rfl⟩
    · rw [Finset.image_empty]
      obtain ⟨i⟩ : Nonempty Q.B := Q.irr.1
      have hx : Lab Q m true (simpleRoot i, 1) := Or.inl ⟨simple_pos Q i, le_rfl, hm⟩
      exact (mem_PP Q hχ hm).2 ⟨⟨b, cv Q m ((simpleRoot i, 1), grp Q 1 (vec Q m true (simpleRoot i, 1)))⟩, (mem_verts Q hχ hm _).2 ⟨_, hx, ⟨1, rfl⟩, rfl⟩, Finset.empty_subset _⟩
    · rw [Finset.image_singleton]
      exact (mem_PP Q hχ hm).2 ⟨⟨b, v⟩, hv, by simp⟩

include hχ hm hB in
theorem main : χ.order = 2 ∧
      (∀ a : Cop Bool Vx, a.vx ∈ verts XX → ray χ m (zt χ m a).cp (zt χ m a).vx = rotL Q.B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m a.cp a.vx)) ∧
      ∃ Φ, IsFussFan Q.cs χ m Φ ∧ ConjInv χ m Φ ∧ (∀ c ∈ Φ, c.image (zt χ m) ∈ Φ) ∧ (facets Φ).card = 4 * m + 4 ∧
        ∀ c, c ∈ facets Φ ↔ ∃ a : Cop Bool Vx, a.vx ∈ verts XX ∧ c = {a, zt χ m a} := by
  obtain ⟨i⟩ : Nonempty Q.B := Q.irr.1
  have hx : Lab Q m true (simpleRoot i, 1) := Or.inl ⟨simple_pos Q i, le_rfl, hm⟩
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 ∈ verts XX := ⟨cv Q m ((simpleRoot i, 1), grp Q 1 (vec Q m true (simpleRoot i, 1))), (mem_verts Q hχ hm _).2 ⟨_, hx, ⟨1, rfl⟩, rfl⟩⟩
  have hh' := hh_order Q hχ
  have h2 := h_two Q hB i χ
  obtain ⟨hcert⟩ := cert Q hχ hm hB (a0 := ⟨false, v0⟩) hv0
  have hfan : IsCompleteFan ⊤ (rr Q χ m) (PP Q χ m) :=
    F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ hcert
  have comm : ∀ (T : Cop Bool Vx → Cop Bool Vx) (σ : ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) → ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) (hT : ∀ a : Cop Bool Vx, a.vx ∈ verts XX → (T a).vx ∈ verts XX),
      (∀ a : Cop Bool Vx, a.vx ∈ verts XX → rr Q χ m (T a) = σ (rr Q χ m a)) → (∀ z, σ (stp 1 z) = stp 1 (σ z)) → ∀ a : Cop Bool Vx, a.vx ∈ verts XX → T (zt χ m a) = zt χ m (T a) := by
    intro T σ hT h1 h3 a ha
    have hz := zt_vert Q hχ hm ha
    refine rr_inj Q hχ hm (hT _ hz) (zt_vert Q hχ hm (hT a ha)) ?_
    rw [h1 _ hz, zt_rr Q hχ hm ha, h3, zt_rr Q hχ hm (hT a ha), h1 a ha]
  refine ⟨h2, ?_, PP Q χ m, ⟨hfan, halves Q hχ hm hB, ?_, ?_⟩, ?_, ?_, ?_, fun c => mem_fac Q hχ hm⟩
  · intro a ha
    have h := zt_rr Q hχ hm ha
    have hang : Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) = Real.pi * (((1 : ℤ)) : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2) := by rw [hh']; push_cast; ring
    rw [hang]; exact h
  · intro w c hc
    have hT : ∀ a : Cop Bool Vx, a.vx ∈ verts XX → (lft (fun _ => R3EVEN.fuAct Q.cs w) a).vx ∈ verts XX := fun a ha => W_vert Q hχ hm w ha
    exact keep Q hχ hm hT (fun a ha => Or.inl (comm _ (wL Q.cs w) hT (fun a _ => ray_W Q hχ w a.cp a.vx) (fun z => wL_rotL Q w _ z) a ha)) hc
  · intro c hc
    have hT : ∀ a : Cop Bool Vx, a.vx ∈ verts XX → (lft (fun _ => R3EVEN.fuR χ m) a).vx ∈ verts XX := fun a ha => R_vert Q hχ hm ha
    exact keep Q hχ hm hT (fun a ha => Or.inl (comm _ (stp (-2)) hT (fun a ha => ray_R Q hχ hm a.cp ha) (fun z => by rw [stp_add, stp_add]; exact stp_congr Q (by ring) z) a ha)) hc
  · intro c hc
    have hcj : ∀ a : Cop Bool Vx, a.vx ∈ verts XX → (lft (S12 χ m) a).vx ∈ verts XX ∧ rr Q χ m (lft (S12 χ m) a) = cj (rr Q χ m a) := by
      rintro ⟨b, v⟩ hv
      obtain ⟨-, -, hS, -, -, h5, h6⟩ := equiv_part Q hχ hm hv
      cases b
      · exact ⟨(Rit Q hχ hm _ hS).1, h5.symm⟩
      · exact ⟨(Rit Q hχ hm _ hS).1, h6.symm⟩
    refine keep Q hχ hm (fun a ha => (hcj a ha).1) (fun a ha => Or.inr ?_) hc
    have hz := zt_vert Q hχ hm ha
    refine rr_inj Q hχ hm (zt_vert Q hχ hm (hcj _ hz).1) (hcj a ha).1 ?_
    rw [zt_rr Q hχ hm (hcj _ hz).1, (hcj _ hz).2, (hcj a ha).2, zt_rr Q hχ hm ha, cj_stp, stp_add]
    exact stp_zero Q _
  · intro c hc
    exact keep Q hχ hm (fun a ha => zt_vert Q hχ hm ha) (fun a _ => Or.inl rfl) hc
  · have e : facets (PP Q χ m) = (UU Q χ m).image fun a => ({a, zt χ m a} : Finset (Cop Bool Vx)) := by
      ext c
      rw [mem_fac Q hχ hm, Finset.mem_image]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, (mem_UU Q).2 ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, (mem_UU Q).1 ha, h.symm⟩⟩
    have hU : (UU Q χ m).card = 4 * m + 4 := by
      unfold UU
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (FUSSRED.mk_inj false), Finset.card_image_of_injective _ (FUSSRED.mk_inj true), verts_card Q hχ hm hB hv0, hh', h2]
      · ring
      · rw [Finset.disjoint_left]
        intro x h1 h3
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨_, -, h⟩ := Finset.mem_image.1 h3
        exact absurd (Cop.mk.inj h).1 (by decide)
    rw [e, Finset.card_image_of_injOn, hU]
    intro a ha b hb h
    have ha' := (mem_UU Q).1 (Finset.mem_coe.1 ha)
    have h1 : a ∈ ({b, zt χ m b} : Finset (Cop Bool Vx)) := by dsimp only at h; rw [← h]; simp
    have h3 : b ∈ ({a, zt χ m a} : Finset (Cop Bool Vx)) := by dsimp only at h; rw [h]; simp
    rcases Finset.mem_insert.1 h1 with h4 | h4
    · exact h4
    · rcases Finset.mem_insert.1 h3 with h5 | h5
      · exact h5.symm
      · exfalso
        have h6 := Finset.mem_singleton.1 h4
        rw [Finset.mem_singleton.1 h5] at h6
        exact zt_zt_ne Q hχ hm ha' h6.symm

end Fan

theorem unitProof_FUSSA1 : UNIT_FUSSA1 := by
  intro B W _ _ M _ _ cs hirr hB χ m hm
  have h := main (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hm hB
  convert h

end FUSSA1
