/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.IsolNotRel
public import Library.MilnorTools.ForkAltProdZero

@[expose] public section

/-!
# The rays of the generalized cluster complex with a group action, and the dimension bound

HAND PROOF. Let `h` be the order of the Coxeter element. A vertex `v` with label `(b, c)` and point `p` gets the phase number `n = m t - (mh + 2)(number of half turns)`, where `t` is the position of the label. Its two rays are `ζ^n p` and `ζ^(n+1) p`, with `ζ = e^(πi/(mh+2))`.
(1) In the coded model the phase number of a label of slice `s` and colour `c`, `1 ≤ c ≤ m`, is `m s - 2(c - 1)`; the first and last colours have a sign change (`ph`). A case distinction on the colour shows that the rotation `R` lowers the phase number by 2 (`pv_RR`), and that the reflection `S` conjugates the ray and lowers the number by `2m` (`pv_SS`). The group `W` acts on `p` and keeps the phase number. This gives the equivariance (`equiv_part`).
(2) Different vertices have different rays (`ray_inj`). The point of a label is in the orbit of a fundamental weight `ω_j`, and slice and node determine the root (`L_weight`). If two rays agree, then the two real points are proportional, and the phase numbers differ by a multiple `k(mh + 2)`. If `k` is even, then the weights have the same node, and the bounds for slice and colour give equal labels (`arith_even`). If `k` is odd, then the nodes are opposite, and the same bounds give a contradiction (`arith_odd`).
(3) The points of a face are linearly independent over the real numbers, so the rays are linearly independent over the complex numbers (`face_ind`): multiplication of each vector by a phase changes nothing.
(4) The relations `R^(mh+2) = 1`, `S² = 1`, `(SR)² = 1`, and the fact that no smaller power of `R` fixes a vertex, follow from (1) and (2) (`group_rel`).
(5) The bound (`bound`). Let `Λ` be a set of orbits that together form a face over a real subspace `Y`. The sum of the rays over each orbit lies in the eigenspace, because the maps permute the orbit. These sums and their multiples by `i` are independent by (3). So `2|Λ|` is at most the real dimension of the eigenspace. For a proper power of `R` on the whole space the eigenspace is 0, so only the empty face is stable (`no_stable`).

FIDELITY. This is a support file. It states no printed result of the paper. The definition `wL` (the action of `w` on pairs of real vectors) is used in the statements of `MilnorFibres/`, with the complexified space written as pairs (real part, imaginary part).
-/

namespace FUSSRAY

open F1 F16 FUSS P1OF R3EVEN ROTCM

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- The number of half turns of a point vertex `(a, p)`: `k - 1` for a label `b^k` or `-α_i` (colour 1), `i ∈ K`, and `m - 1` for `-α_j`, `j ∈ J`. -/
noncomputable def turns {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (v : FussVtx B) : ℕ :=
  if ∃ j, χ.colour j = true ∧ v.root = -simpleRoot j then m - 1 else v.colour - 1

/-- The phase number `m t - (mh + 2) (turns)`, where `t` is the position of the label (`P1OF.pos`, from `0` to `mh + 1`) and `h` is the order of the Coxeter element. -/
noncomputable def phase [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (v : FussVtx B) : ℤ :=
  (m : ℤ) * (pos χ m (v.root, v.colour) : ℤ) - ((m : ℤ) * (χ.order : ℤ) + 2) * (turns χ m v : ℤ)

/-- The rays of the two copies, in `V ⊗ ℂ = V × V` (real part, imaginary part): with `ζ = exp(πi/(mh + 2))` and the phase number `n` of `v = (a, p)`, the vector
`ρ₁(v) = ζ^n p` (`b = false`) and `ρ₂(v) = ζ^(n+1) p` (`b = true`). As `ζ^(mh+2) = -1`, `ρ₁(v) = ζ^(m t) y` with `y = (-1)^(turns) p`. -/
noncomputable def ray [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (b : Bool) (v : FussVtx B) : (B →₀ ℝ) × (B →₀ ℝ) :=
  rotL B (Real.pi * ((phase χ m v : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)) (v.pt, 0)

/-- Complex conjugation on `V ⊗ ℂ`. -/
noncomputable def cj (z : (B →₀ ℝ) × (B →₀ ℝ)) : (B →₀ ℝ) × (B →₀ ℝ) := (z.1, -z.2)

/-- `w ∈ W` on `V ⊗ ℂ`. -/
noncomputable def wL (cs : CoxeterSystem M W) (w : W) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation cs w) (F16.CoxeterSystem.geometricRepresentation cs w)

open Classical in
/-- The part of `CPF^(m)(W)` over a real subspace `Y` of `V`: the faces with all points in `Y`. -/
noncomputable def cpfmOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) : Finset (Finset (FussVtx B)) :=
  (cpfL cs χ m).filter fun t => ∀ v ∈ t, v.pt ∈ Y

/-- The vertex map `R^j ∘ w`, for `p = (j, w)`. -/
noncomputable def rotT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (p : ℕ × W) (v : FussVtx B) : FussVtx B :=
  (fuR χ m)^[p.1] (fuAct cs p.2 v)

/-- The space of the `z ∈ Y ⊗ ℂ` with `w z = exp(2πi j/(mh + 2)) z` for all `(j, w) ∈ H`, as a real vector space. -/
noncomputable def eigS [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℕ × W)) :
    Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) :=
  Y.prod Y ⊓ ⨅ p ∈ H, LinearMap.ker (wL cs p.2 - rotL B (2 * Real.pi * (p.1 : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2)))

end Defs

def UNIT_FUSSRAY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∀ v ∈ verts (cpfL cs χ m),
        (∀ w : W, fuAct cs w v ∈ verts (cpfL cs χ m) ∧ ∀ b, ray χ m b (fuAct cs w v) = wL cs w (ray χ m b v)) ∧
        fuR χ m v ∈ verts (cpfL cs χ m) ∧ fuS χ m v ∈ verts (cpfL cs χ m) ∧
        rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m false v) = ray χ m true v ∧
        rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m true (fuR χ m v)) = ray χ m false v ∧
        cj (ray χ m false v) = ray χ m false ((fuR χ m)^[m * χ.order + 2 - m] (fuS χ m v)) ∧
        cj (ray χ m true v) = ray χ m true ((fuR χ m)^[m * χ.order + 2 - m + 1] (fuS χ m v))) ∧
      (∀ v ∈ verts (cpfL cs χ m), ∀ b, ray χ m b v ≠ 0 ∧
        ∀ v' ∈ verts (cpfL cs χ m), ∀ b' (c : ℝ), 0 < c → ray χ m b v = c • ray χ m b' v' → b = b' ∧ v = v') ∧
      (∀ t ∈ cpfL cs χ m, ∀ b, LinearIndependent ℝ
        (Sum.elim (fun v : t => ray χ m b (v : FussVtx B)) (fun v : t => rotL B (Real.pi / 2) (ray χ m b (v : FussVtx B))))) ∧
      (∀ v ∈ verts (cpfL cs χ m), (fuR χ m)^[m * χ.order + 2] v = v ∧ (∀ j, 0 < j → j < m * χ.order + 2 → (fuR χ m)^[j] v ≠ v) ∧
        fuS χ m (fuS χ m v) = v ∧ fuS χ m (fuR χ m (fuS χ m (fuR χ m v))) = v) ∧
      (∀ (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℕ × W)), ∀ Λ ∈ orbitS (cpfmOn cs χ m Y) (rotT χ m '' H),
        2 * Λ.card ≤ Module.finrank ℝ (eigS χ m Y H)) ∧
      ∀ j, 0 < j → j < m * χ.order + 2 → ∀ t ∈ cpfL cs χ m, t.image (fuR χ m)^[j] = t → t = ∅

end FUSSRAY

namespace FUSSRAY

open F1 F16 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Phv

variable {B : Type}

theorem rotL_phv (H : ℕ) (n j : ℤ) (y : B →₀ ℝ) : rotL B (Real.pi * (j : ℝ) / ((H : ℝ) + 2)) (phv H n y) = phv H (n + j) y := by
  have key : Real.pi * (((n + j : ℤ)) : ℝ) / ((H : ℝ) + 2) = Real.pi * (j : ℝ) / ((H : ℝ) + 2) + Real.pi * (n : ℝ) / ((H : ℝ) + 2) := by
    push_cast; ring
  simp only [rotL_apply, phv, key, Real.cos_add, Real.sin_add, smul_smul, ← sub_smul, ← add_smul]

theorem cj_phv (H : ℕ) (n : ℤ) (y : B →₀ ℝ) : cj (phv H n y) = phv H (-n) y := by
  have key : Real.pi * (((-n : ℤ)) : ℝ) / ((H : ℝ) + 2) = -(Real.pi * (n : ℝ) / ((H : ℝ) + 2)) := by push_cast; ring
  unfold cj phv
  dsimp only
  rw [key, Real.cos_neg, Real.sin_neg, neg_smul]

/-- the phase number modulo `2(H + 2)` -/
theorem phv_mod {H : ℕ} {n n' : ℤ} (k : ℤ) (h : n' = n + 2 * ((H : ℤ) + 2) * k) (y : B →₀ ℝ) : phv H n' y = phv H n y := by
  refine phv_congr ?_ y
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨-k, by rw [h]; push_cast; ring⟩

/-- a half turn negates the vector -/
theorem phv_neg {H : ℕ} {n n' : ℤ} (k : ℤ) (h : n' = n + ((H : ℤ) + 2) * (2 * k + 1)) (y : B →₀ ℝ) : phv H n' (-y) = phv H n y := by
  rw [← phv_half H n y]
  exact phv_mod k (by rw [h]; push_cast; ring) _

theorem phv_same {H : ℕ} {n n' : ℤ} (h : n' = n) (y : B →₀ ℝ) : phv H n' y = phv H n y := by rw [h]

/-- two phase vectors on one ray -/
theorem phv_ray {H : ℕ} {n n' : ℤ} {y y' : B →₀ ℝ} {c : ℝ} (hc : 0 < c) (hy' : y' ≠ 0) (h : phv H n y = c • phv H n' y') :
    ∃ k : ℤ, n - n' = k * ((H : ℤ) + 2) ∧ ((Even k ∧ y = c • y') ∨ (Odd k ∧ y = -(c • y'))) := by
  have hd : ((H : ℝ) + 2) ≠ 0 := by positivity
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [phv, Prod.smul_fst, Prod.smul_snd, smul_smul] at h1 h2
  set a := Real.pi * (n : ℝ) / ((H : ℝ) + 2) with ha
  set a' := Real.pi * (n' : ℝ) / ((H : ℝ) + 2) with ha'
  have e1 : y = (c * Real.cos (a - a')) • y' := by
    have : y = Real.cos a • (Real.cos a • y) + Real.sin a • (Real.sin a • y) := by
      rw [smul_smul, smul_smul, ← add_smul, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_smul]
    rw [this, h1, h2, smul_smul, smul_smul, ← add_smul, Real.cos_sub]
    congr 1; ring
  have e2 : (c * Real.sin (a - a')) • y' = 0 := by
    have : Real.sin a • (Real.cos a • y) - Real.cos a • (Real.sin a • y) = 0 := by rw [smul_smul, smul_smul, mul_comm, sub_self]
    rw [h1, h2, smul_smul, smul_smul, ← sub_smul] at this
    rw [← this, Real.sin_sub]
    congr 1; ring
  have e3 : Real.sin (a - a') = 0 := by
    rcases smul_eq_zero.1 e2 with h | h
    · exact (mul_eq_zero.1 h).resolve_left hc.ne'
    · exact absurd h hy'
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 e3
  have hk' : ((n : ℝ) - n') = k * ((H : ℝ) + 2) := by
    have : (k : ℝ) * Real.pi * ((H : ℝ) + 2) = Real.pi * (n : ℝ) - Real.pi * (n' : ℝ) := by
      rw [hk, ha, ha']; field_simp
    have h3 := Real.pi_ne_zero
    have : Real.pi * (((n : ℝ) - n') - k * ((H : ℝ) + 2)) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left h3
    linarith
  refine ⟨k, by exact_mod_cast hk', ?_⟩
  rcases Int.even_or_odd k with he | ho
  · refine Or.inl ⟨he, ?_⟩
    rw [e1, ← hk, Real.cos_int_mul_pi, he.neg_one_zpow, mul_one]
  · refine Or.inr ⟨ho, ?_⟩
    rw [e1, ← hk, Real.cos_int_mul_pi, ho.neg_one_zpow, mul_neg_one, neg_smul]

end Phv

section Code

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- the phase number of a coded label -/
noncomputable def ph (x : (Q.B →₀ ℝ) × ℕ) : ℤ :=
  (m : ℤ) * (slc Q true x.1 : ℤ) - 2 * ((x.2 : ℤ) - 1) + if x.2 = 0 then -((m : ℤ) * (hh Q : ℤ) + 2) else if x.2 = m + 1 then (m : ℤ) * (hh Q : ℤ) + 2 else 0

theorem ph_mid {b : Q.B →₀ ℝ} {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ m) : ph Q m (b, c) = (m : ℤ) * (slc Q true b : ℤ) - 2 * ((c : ℤ) - 1) := by
  unfold ph; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), _root_.add_zero]

theorem ph_zero {b : Q.B →₀ ℝ} (hb : Sn Q true b) : ph Q m (b, 0) = 0 := by
  obtain ⟨i, hi, rfl⟩ := hb
  unfold ph; dsimp only; rw [ite_eq_left rfl, slc_snd Q hi]; push_cast; ring

theorem ph_last {b : Q.B →₀ ℝ} (hb : P1MK.Fst Q true b) : ph Q m (b, m + 1) = (m : ℤ) * (hh Q : ℤ) + 2 - m := by
  obtain ⟨j, hj, rfl⟩ := hb
  unfold ph; dsimp only; rw [ite_eq_right (by omega), ite_eq_left rfl, slc_fst Q hj]; push_cast; ring

/-- the phase vector of a pair -/
noncomputable def pv (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := phv (m * hh Q) (ph Q m v.1) v.2

variable {Q m}

/-- THE ROTATION turns the phase vector by `-2` steps -/
theorem pv_RR (hm : 1 ≤ m) {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m true v.1) :
    pv Q m (RR Q m true v) = phv (m * hh Q) (ph Q m v.1 - 2) v.2 := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  have hpos : IsPosRoot Q b := lab_pos Q m hv
  unfold pv
  by_cases h0 : c = 0
  · subst h0
    have hb : Sn Q true b := by
      rcases hv with ⟨_, h, _⟩ | ⟨_, i, hi, he⟩ | ⟨h, _⟩
      · dsimp only at h; omega
      · exact ⟨i, hi, he⟩
      · dsimp only at h; omega
    rw [RR_zero, ph_mid Q m le_rfl hm]
    dsimp only
    rw [ph_zero Q m hb]
    obtain ⟨i, hi, rfl⟩ := hb
    rw [slc_snd Q hi]
    exact phv_neg 0 (by push_cast; ring) p
  · by_cases h1 : c < m
    · rw [RR_mid _ _ _ (by omega) h1]
      dsimp only
      rw [ph_mid Q m (by omega) (by omega), ph_mid Q m (by omega) (by omega)]
      exact phv_same (by push_cast; ring) p
    · by_cases h2 : c = m
      · subst h2
        by_cases hf : P1MK.Fst Q true b
        · rw [RR_fst_m hf hm]
          dsimp only
          rw [ph_last Q c hf, ph_mid Q c hm le_rfl]
          obtain ⟨j, hj, rfl⟩ := hf
          rw [slc_fst Q hj]
          exact phv_neg 0 (by push_cast; ring) p
        · rw [RR_ord_m hf hm]
          have hs := slc_ord Q (d := true) hpos hf
          by_cases hs2 : Sn Q true (col Q (!true) b)
          · rw [ite_eq_left hs2]
            dsimp only
            rw [ph_zero Q c hs2, ph_mid Q c hm le_rfl]
            obtain ⟨i, hi, he⟩ := hs2
            rw [he, slc_fst Q (by rw [hi]; decide)] at hs
            exact phv_same (by rw [← hs]; push_cast; ring) p
          · rw [ite_eq_right hs2]
            dsimp only
            rw [ph_mid Q c le_rfl hm, ph_mid Q c hm le_rfl]
            have hp1 := ord_pos Q hpos hf
            have hs3 := slc_ord Q (d := false) hp1 (fun h => hs2 ((sn_iff Q).2 h))
            simp only [Bool.not_true, Bool.not_false] at hs hs3 ⊢
            exact phv_same (by rw [← hs, ← hs3]; push_cast; ring) p
      · have h3 := lab_le Q m hv
        obtain rfl : c = m + 1 := by dsimp only at h3; omega
        have hf : P1MK.Fst Q true b := by
          rcases hv with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · dsimp only at h; omega
          · dsimp only at h; omega
          · exact h
        rw [RR_fst_last hf]
        dsimp only
        rw [ph_last Q m hf, ph_mid Q m le_rfl hm]
        obtain ⟨j, hj, rfl⟩ := hf
        have hj' : Q.chi.colour j = false := by simpa using hj
        have hs := slc_ord Q (d := false) (simple_pos Q j) (snd_not_fst hj')
        rw [slc_snd Q hj'] at hs
        exact phv_same (by rw [← hs, show (!false) = true from rfl]; push_cast; ring) p

/-- THE REFLECTION conjugates the phase vector and turns it by `-2m` steps -/
theorem pv_SS (hm : 1 ≤ m) {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m true v.1) :
    pv Q m (SS Q m true v) = phv (m * hh Q) (-ph Q m v.1 - 2 * m) v.2 := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  have hpos : IsPosRoot Q b := lab_pos Q m hv
  have h3 := lab_le Q m hv
  dsimp only at h3
  unfold pv
  by_cases hl : c = m + 1
  · subst hl
    have hf : P1MK.Fst Q true b := by
      rcases hv with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · dsimp only at h; omega
      · dsimp only at h; omega
      · exact h
    rw [SS_last]
    dsimp only
    rw [ph_last Q m hf]
    exact phv_mod 1 (by push_cast; ring) p
  · by_cases hs : Sn Q true b
    · rw [SS_snd hs (by omega)]
      have hsl : slc Q true b = hh Q := by obtain ⟨i, hi, rfl⟩ := hs; exact slc_snd Q hi
      by_cases h0 : c = 0
      · subst h0
        rw [ite_eq_left (Or.inl rfl)]
        dsimp only
        rw [Nat.sub_zero, ph_zero Q m hs, ph_mid Q m hm le_rfl, hsl]
        exact phv_neg 0 (by push_cast; ring) p
      · by_cases h1 : c = m
        · subst h1
          rw [ite_eq_left (Or.inr rfl)]
          dsimp only
          rw [Nat.sub_self, ph_zero Q c hs, ph_mid Q c hm le_rfl, hsl]
          exact phv_neg 0 (by push_cast; ring) p
        · rw [ite_eq_right (by omega)]
          dsimp only
          rw [ph_mid Q m (by omega) (by omega), ph_mid Q m (by omega) (by omega), hsl]
          exact phv_mod 1 (by push_cast [Nat.cast_sub (show c ≤ m by omega)]; ring) p
    · have h1 : 1 ≤ c := by
        rcases hv with ⟨_, h, _⟩ | ⟨_, i, hi, he⟩ | ⟨h, _⟩
        · exact h
        · exact absurd ⟨i, hi, he⟩ hs
        · dsimp only at h; omega
      rw [SS_ord hs (by omega)]
      dsimp only
      have hc := slc_col Q hpos hs
      rw [ph_mid Q m (by omega) (by omega), ph_mid Q m (by omega) (by omega), ← hc]
      exact phv_neg 0 (by push_cast [Nat.cast_sub (show c ≤ m + 1 by omega)]; ring) p

end Code

end FUSSRAY

namespace FUSSRAY

open F1 F16 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Weight

open Classical

variable (Q : CoxFactor)

/-- the fundamental weight of the node `j` (for the form with norm 1 on the roots, up to the factor 2) -/
noncomputable def om (j : Q.B) : Q.B →₀ ℝ := L Q (!Q.chi.colour j) (simpleRoot j)

theorem bf_om (i j : Q.B) : bf Q (simpleRoot i) (om Q j) = if i = j then 1 / 2 else 0 := by
  unfold om
  rw [L_pair]
  by_cases h : i = j
  · subst h
    rw [ite_eq_right (by cases Q.chi.colour i <;> decide), ite_eq_left rfl, simple_self]
  · rw [simple_ne Q (fun h' => h h'.symm), ite_eq_right h]; simp

theorem om_ne (j : Q.B) : om Q j ≠ 0 := by
  intro h
  have := bf_om Q j j
  rw [h, ite_eq_left rfl] at this
  simp [bf] at this

theorem grp_inj (g : Q.G) {x y : Q.B →₀ ℝ} (h : grp Q g x = grp Q g y) : x = y := by rw [← inv_grp g x, h, inv_grp]

theorem grp_ne (g : Q.G) {x : Q.B →₀ ℝ} (h : x ≠ 0) : grp Q g x ≠ 0 := fun h' => h (grp_inj Q g (by rw [h', map_zero]))

theorem form_pos {x : Q.B →₀ ℝ} (h : x ≠ 0) : 0 < bf Q x x := F16.Glue.geometricForm_pos Q.cs x h

theorem dom_uniq {x : Q.B →₀ ℝ} {g : Q.G} (hx : ∀ i, 0 ≤ bf Q (simpleRoot i) x) (hy : ∀ i, 0 ≤ bf Q (simpleRoot i) (grp Q g x)) : grp Q g x = x :=
  F8.eq_of_mem_closedChamber Q.cs (x := x) (w := g) hx hy

/-- two weights on one ray -/
theorem om_ray {i j : Q.B} {g g' : Q.G} {c : ℝ} (hc : 0 < c) (h : grp Q g (om Q i) = c • grp Q g' (om Q j)) : i = j := by
  have h1 : grp Q (g'⁻¹ * g) (om Q i) = c • om Q j := by rw [grp_mul, h, map_smul, inv_grp]
  have hn : ∀ k l, 0 ≤ bf Q (simpleRoot k) (om Q l) := fun k l => by rw [bf_om]; split_ifs <;> norm_num
  have h2 := dom_uniq Q (g := g'⁻¹ * g) (hn · i) (fun k => by rw [h1, bf_smul]; exact mul_nonneg hc.le (hn k j))
  rw [h1] at h2
  by_contra hij
  have h3 := bf_om Q i i
  rw [← h2, bf_smul, bf_om, ite_eq_right hij, ite_eq_left rfl] at h3
  norm_num at h3

theorem eo_om (j : Q.B) : eo Q (om Q j) = om Q (pe Q j) := by
  unfold om
  rw [← eo_L, pe_spec, pe_colour, fr_not]

/-- two weights on opposite rays -/
theorem om_opp {i j : Q.B} {g g' : Q.G} {c : ℝ} (hc : 0 < c) (h : grp Q g (om Q i) = -(c • grp Q g' (om Q j))) : i = pe Q j := by
  refine om_ray Q (g := g) (g' := g' * W0 Q) hc ?_
  have h1 : grp Q (W0 Q) (om Q (pe Q j)) = -om Q j := by
    rw [← eo_om, eo_apply, map_neg, ← grp_mul, W0_two, U09b3Aux.one_apply]
  rw [h, grp_mul, h1, map_neg, smul_neg]

theorem fr_true (n : ℕ) : fr true n = decide (n % 2 = 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fr_succ, ih]
    by_cases h : n % 2 = 0
    · rw [decide_eq_true h, decide_eq_false (show ¬ (n + 1) % 2 = 0 by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (show (n + 1) % 2 = 0 by omega)]; rfl

/-- the vectors along the walk of a root -/
theorem L_walk (n : ℕ) : ∀ (d : Bool) (b : Q.B →₀ ℝ), ∃ g, L Q (fr d n) (grp Q (gw Q d n) b) = grp Q g (L Q d b) := by
  induction n with
  | zero => intro d b; exact ⟨1, by rw [U09b3Aux.one_apply]; change L Q d (grp Q 1 b) = _; rw [U09b3Aux.one_apply]⟩
  | succ n ih =>
    intro d b
    obtain ⟨g, hg⟩ := ih (!d) (col Q (!d) b)
    refine ⟨g * Q.chi.prod d, ?_⟩
    change L Q (fr (!d) n) (grp Q (gw Q (!d) n * Q.chi.prod (!d)) b) = _
    rw [grp_mul, grp_mul]
    exact hg.trans (by rw [L_col])

/-- the vector of a label is in the orbit of the weight of its node; the root is given by the node and the slice -/
theorem L_weight {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) {n : ℕ} (hn : slc Q true b = n + 1) :
    ∃ j g, Q.chi.colour j = !fr true n ∧ L Q true b = grp Q g (om Q j) ∧ grp Q (gw Q true n) b = simpleRoot j := by
  obtain ⟨j, hj, he⟩ := walk Q n true b hb hn
  obtain ⟨g, hg⟩ := L_walk Q n true b
  have hj' := ne_iff.1 hj
  refine ⟨j, g⁻¹, hj', ?_, he⟩
  unfold om
  rw [hj', Bool.not_not, ← he, hg, inv_grp]

end Weight

/-- the arithmetic of the case of one ray -/
theorem arith_even {m h n n' c c' : ℕ} {k δ : ℤ} (hh : 1 ≤ h) (hn : n < h) (hn' : n' < h) (hc : c ≤ m + 1) (hc' : c' ≤ m + 1)
    (hδ : -1 ≤ δ ∧ δ ≤ 1) (hk : Even k) (hp : n % 2 = n' % 2) (h0 : c = 0 → n + 1 = h) (h0' : c' = 0 → n' + 1 = h) (h1 : c = m + 1 → n = 0) (h1' : c' = m + 1 → n' = 0)
    (e : (m : ℤ) * (n - n') - 2 * (c - c') + δ = k * (m * h + 2)) : n = n' ∧ c = c' ∧ δ = 0 := by
  obtain ⟨k1, rfl⟩ := hk
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (n : ℤ) - n' = 2 * a := ⟨((n : ℤ) - n') / 2, by omega⟩
  rw [ha] at e
  have e' : 2 * ((m : ℤ) * a) - 2 * (c - c') + δ = 2 * (k1 * (m * h + 2)) := by linarith
  have hδ0 : δ = 0 := by omega
  have e2 : (m : ℤ) * a - (c - c') = k1 * (m * h + 2) := by omega
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have b1 : (m : ℤ) * (2 * a) ≤ m * (h - 1) := mul_le_mul_of_nonneg_left (by omega) hm
  have b2 : (m : ℤ) * (-(h - 1)) ≤ m * (2 * a) := mul_le_mul_of_nonneg_left (by omega) hm
  have b3 : (m : ℤ) ≤ m * h := le_mul_of_one_le_right hm (by exact_mod_cast hh)
  have hk1 : k1 = 0 := by
    rcases lt_trichotomy k1 0 with hlt | hlt | hlt
    · have : k1 * ((m : ℤ) * h + 2) ≤ (-1) * (m * h + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith
    · exact hlt
    · have : 1 * ((m : ℤ) * h + 2) ≤ k1 * (m * h + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith
  subst hk1
  have e3 : (m : ℤ) * a = c - c' := by linarith
  have ha0 : a = 0 := by
    rcases lt_trichotomy a 0 with h | h | h
    · have : (m : ℤ) * a ≤ m * (-1) := mul_le_mul_of_nonneg_left (by omega) hm
      omega
    · exact h
    · have : (m : ℤ) * 1 ≤ m * a := mul_le_mul_of_nonneg_left (by omega) hm
      omega
  subst ha0
  rw [mul_zero] at e3
  exact ⟨by omega, by omega, hδ0⟩

/-- the arithmetic of the case of opposite rays: it does not occur -/
theorem arith_odd {m h n n' c c' : ℕ} {k δ : ℤ} (hh : 1 ≤ h) (hn : n < h) (hn' : n' < h) (hc : c ≤ m + 1) (hc' : c' ≤ m + 1)
    (hδ : -1 ≤ δ ∧ δ ≤ 1) (hk : Odd k) (hp : n % 2 = (n' + h) % 2) (h0 : c = 0 → n + 1 = h) (h0' : c' = 0 → n' + 1 = h) (h1 : c = m + 1 → n = 0) (h1' : c' = m + 1 → n' = 0)
    (e : (m : ℤ) * (n - n') - 2 * (c - c') + δ = k * (m * h + 2)) : False := by
  obtain ⟨k1, rfl⟩ := hk
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (n : ℤ) - n' = h + 2 * a := ⟨((n : ℤ) - n' - h) / 2, by omega⟩
  rw [ha] at e
  have e' : 2 * ((m : ℤ) * a) - 2 * (c - c') + δ - 2 = 2 * (k1 * (m * h + 2)) := by linarith
  have hδ0 : δ = 0 := by omega
  have e2 : (m : ℤ) * a - (c - c') - 1 = k1 * (m * h + 2) := by omega
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have b1 : (m : ℤ) * a ≤ m * (-1) := mul_le_mul_of_nonneg_left (by omega) hm
  have b2 : (m : ℤ) * (-(h - 1)) ≤ m * a := mul_le_mul_of_nonneg_left (by omega) hm
  have b3 : (m : ℤ) ≤ m * h := le_mul_of_one_le_right hm (by exact_mod_cast hh)
  have hk1 : k1 = 0 ∨ k1 = -1 := by
    rcases lt_trichotomy k1 (-1) with hlt | hlt | hlt
    · have : k1 * ((m : ℤ) * h + 2) ≤ (-2) * (m * h + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith
    · exact Or.inr hlt
    · rcases eq_or_lt_of_le (show 0 ≤ k1 by omega) with hlt | hlt
      · exact Or.inl hlt.symm
      · have : 1 * ((m : ℤ) * h + 2) ≤ k1 * (m * h + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        nlinarith
  rcases hk1 with rfl | rfl
  · have e3 : (m : ℤ) * a = c - c' + 1 := by linarith
    omega
  · have e3 : (m : ℤ) * (a + h) = c - c' - 1 := by rw [mul_add]; linarith
    have : (m : ℤ) * 1 ≤ m * (a + h) := mul_le_mul_of_nonneg_left (by omega) hm
    omega

section Dist

open Classical

variable {Q : CoxFactor} {m : ℕ}

theorem vec_sgn {x : (Q.B →₀ ℝ) × ℕ} (hx : x.2 ≤ m + 1) (z : Q.G) :
    pv Q m (x, grp Q z (vec Q m true x)) = phv (m * hh Q) ((m : ℤ) * (slc Q true x.1 : ℤ) - 2 * ((x.2 : ℤ) - 1)) (grp Q z (L Q true x.1)) := by
  unfold pv ph vec
  dsimp only
  by_cases h0 : x.2 = 0
  · rw [ite_eq_left h0, ite_eq_right (by omega), map_neg]
    exact phv_neg (-1) (by push_cast; ring) _
  · by_cases h1 : x.2 = m + 1
    · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (by omega), map_neg]
      exact phv_neg 0 (by push_cast; ring) _
    · rw [ite_eq_right h0, ite_eq_right h1]
      rw [ite_eq_left (show 1 ≤ x.2 ∧ x.2 ≤ m by omega), _root_.add_zero]

/-- a label has slice between 1 and `h`; the labels with colour 0 have slice `h` and those with colour `m + 1` slice 1 -/
theorem lab_slc {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) : ∃ n, slc Q true x.1 = n + 1 ∧ n < hh Q ∧ (x.2 = 0 → n + 1 = hh Q) ∧ (x.2 = m + 1 → n = 0) := by
  obtain ⟨h1, h2, -⟩ := slc_spec Q (lab_pos Q m hx) true
  refine ⟨slc Q true x.1 - 1, by omega, by omega, fun h => ?_, fun h => ?_⟩
  · rcases hx with ⟨_, h', _⟩ | ⟨_, i, hi, he⟩ | ⟨h', _⟩
    · omega
    · rw [he, slc_snd Q hi]; have := hh_pos Q; omega
    · omega
  · rcases hx with ⟨_, _, h'⟩ | ⟨h', _⟩ | ⟨_, j, hj, he⟩
    · omega
    · omega
    · rw [he, slc_fst Q hj]

/-- **DIFFERENT RAYS**, in the coded model; `β, β' ∈ {0, 1}` are the numbers of the copies -/
theorem ray_code {x x' : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) (hx' : Lab Q m true x') {z z' : Q.G} {β β' : ℤ} (hβ : 0 ≤ β ∧ β ≤ 1) (hβ' : 0 ≤ β' ∧ β' ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (h : phv (m * hh Q) ((m : ℤ) * (slc Q true x.1 : ℤ) - 2 * ((x.2 : ℤ) - 1) + β) (grp Q z (L Q true x.1)) =
      c • phv (m * hh Q) ((m : ℤ) * (slc Q true x'.1 : ℤ) - 2 * ((x'.2 : ℤ) - 1) + β') (grp Q z' (L Q true x'.1))) :
    β = β' ∧ x = x' ∧ grp Q z (L Q true x.1) = grp Q z' (L Q true x'.1) := by
  obtain ⟨n, hn, hn1, hn2, hn3⟩ := lab_slc hx
  obtain ⟨n', hn', hn1', hn2', hn3'⟩ := lab_slc hx'
  obtain ⟨j, g, hj, hL, hs⟩ := L_weight Q (lab_pos Q m hx) hn
  obtain ⟨j', g', hj', hL', hs'⟩ := L_weight Q (lab_pos Q m hx') hn'
  have hy' : grp Q z' (L Q true x'.1) ≠ 0 := by rw [hL']; exact grp_ne Q _ (grp_ne Q _ (om_ne Q j'))
  obtain ⟨k, hk, hc2⟩ := phv_ray hc hy' h
  rw [hn, hn'] at hk
  have e : (m : ℤ) * ((n : ℤ) - n') - 2 * ((x.2 : ℤ) - x'.2) + (β - β') = k * (m * hh Q + 2) := by
    rw [show (m : ℤ) * hh Q = ((m * hh Q : ℕ) : ℤ) by push_cast; ring, ← hk]; push_cast; ring
  have hq := hh_pos Q
  have hl := lab_le Q m hx
  have hl' := lab_le Q m hx'
  rw [hL, hL', ← grp_mul, ← grp_mul] at hc2
  rw [fr_true] at hj hj'
  rcases hc2 with ⟨he, h2⟩ | ⟨ho, h2⟩
  · have hij := om_ray Q hc h2
    have hp : n % 2 = n' % 2 := by
      rw [← hij, hj] at hj'
      have h3 : decide (n % 2 = 0) = decide (n' % 2 = 0) := by simpa using hj'
      have h4 : n % 2 = 0 ↔ n' % 2 = 0 := decide_eq_decide.1 h3
      omega
    obtain ⟨h5, h6, h7⟩ := arith_even hq hn1 hn1' hl hl' (by omega) he hp hn2 hn2' hn3 hn3' e
    have h8 : x.1 = x'.1 := grp_inj Q (gw Q true n) (by rw [hs, h5, hs', hij])
    refine ⟨by omega, Prod.ext h8 h6, ?_⟩
    have h9 : bf Q (grp Q z (L Q true x.1)) (grp Q z (L Q true x.1)) = bf Q (grp Q z' (L Q true x.1)) (grp Q z' (L Q true x.1)) := by rw [bf_grp, bf_grp]
    have h10 : grp Q z (L Q true x.1) = c • grp Q z' (L Q true x.1) := by
      calc grp Q z (L Q true x.1) = grp Q (z * g) (om Q j) := by rw [hL, ← grp_mul]
        _ = c • grp Q (z' * g') (om Q j') := h2
        _ = c • grp Q z' (L Q true x.1) := by rw [h8, hL', ← grp_mul]
    rw [h10, bf_smul, smul_bf] at h9
    have h11 : 0 < bf Q (grp Q z' (L Q true x.1)) (grp Q z' (L Q true x.1)) := by
      rw [h8]; exact form_pos Q hy'
    have h12 : c = 1 := by
      have : (c - 1) * (c + 1) * bf Q (grp Q z' (L Q true x.1)) (grp Q z' (L Q true x.1)) = 0 := by linear_combination h9
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h | h <;> linarith
      · exact absurd h h11.ne'
    rw [h10, h12, one_smul, h8]
  · exfalso
    have hij := om_opp Q hc h2
    have hp : n % 2 = (n' + hh Q) % 2 := by
      have h3 : Q.chi.colour j = !fr true (n' + hh Q) := by rw [hij, pe_colour, hj', ← fr_true, ← fr_not, ← fr_add, fr_not]
      rw [hj, fr_true] at h3
      have h3 : decide (n % 2 = 0) = decide ((n' + hh Q) % 2 = 0) := by simpa using h3
      have h4 := decide_eq_decide.1 h3
      omega
    exact arith_odd hq hn1 hn1' hl hl' (by omega) ho hp hn2 hn2' hn3 hn3' e

end Dist

end FUSSRAY

namespace FUSSRAY

open F1 F16 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Pts

open Classical

variable {Q : CoxFactor} {m : ℕ}

/-- the point of a pair is in the orbit of the vector of its label -/
def Pt (Q : CoxFactor) (m : ℕ) (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : Prop := ∃ z, v.2 = grp Q z (vec Q m true v.1)

theorem vec_in {b : Q.B →₀ ℝ} {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ m) : vec Q m true (b, c) = L Q true b := by unfold vec; rw [ite_eq_left ⟨h1, h2⟩]

theorem vec_out {b : Q.B →₀ ℝ} {c : ℕ} (h : ¬ (1 ≤ c ∧ c ≤ m)) : vec Q m true (b, c) = -L Q true b := by unfold vec; rw [ite_eq_right h]

/-- the vector of `c_K b` -/
theorem L_col_true (b : Q.B →₀ ℝ) : L Q true b = -col Q false (L Q true (col Q true b)) := by
  have h := L_col Q false b
  rw [show (!false) = true from rfl] at h
  rw [h, col_col, ← L_not]; rfl

theorem L_col_false (b : Q.B →₀ ℝ) : L Q true b = -col Q true (L Q true (col Q false b)) := by
  have h := L_col Q true b
  rw [show (!true) = false from rfl] at h
  have h2 : L Q false (col Q false b) = -L Q true (col Q false b) := L_not Q true _
  rw [h2] at h
  rw [← map_neg, h, col_col]

theorem Pt_RR (hm : 1 ≤ m) {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m true v.1) (hp : Pt Q m v) : Pt Q m (RR Q m true v) := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  obtain ⟨z, hz⟩ := hp
  dsimp only at hz
  subst hz
  have h3 := lab_le Q m hv
  dsimp only at h3
  by_cases h0 : c = 0
  · subst h0
    rw [RR_zero]
    exact ⟨z, by dsimp only; rw [vec_in le_rfl hm, vec_out (by omega), map_neg, neg_neg]⟩
  · by_cases h1 : c < m
    · rw [RR_mid _ _ _ (by omega) h1]
      exact ⟨z, by dsimp only; rw [vec_in (by omega) (by omega), vec_in (by omega) (by omega)]⟩
    · by_cases hf : P1MK.Fst Q true b
      · by_cases h2 : c = m
        · subst h2
          rw [RR_fst_m hf hm]
          exact ⟨z, by dsimp only; rw [vec_in hm le_rfl, vec_out (by omega), map_neg]⟩
        · obtain rfl : c = m + 1 := by omega
          rw [RR_fst_last hf]
          refine ⟨z * Q.chi.prod false, ?_⟩
          dsimp only
          rw [vec_out (by omega), vec_in le_rfl hm, grp_mul, L_col_true b, neg_neg]
      · obtain rfl : c = m := by
          rcases hv with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · dsimp only at h; omega
          · dsimp only at h; omega
          · exact absurd h hf
        rw [RR_ord_m hf hm]
        rw [vec_in hm le_rfl]
        by_cases hs : Sn Q true (col Q (!true) b)
        · rw [ite_eq_left hs]
          refine ⟨z * Q.chi.prod true, ?_⟩
          dsimp only
          rw [vec_out (by omega), grp_mul, map_neg]
          conv_lhs => rw [L_col_false b]
          rfl
        · rw [ite_eq_right hs]
          refine ⟨z * Q.chi.prod true * Q.chi.prod false, ?_⟩
          dsimp only
          rw [vec_in le_rfl hm, grp_mul, grp_mul]
          congr 1
          conv_lhs => rw [L_col_false b]
          rw [show (!true) = false from rfl, L_col_true (col Q false b), map_neg, neg_neg]

theorem Pt_SS (hm : 1 ≤ m) {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m true v.1) (hp : Pt Q m v) : Pt Q m (SS Q m true v) := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  obtain ⟨z, hz⟩ := hp
  dsimp only at hz
  subst hz
  have h3 := lab_le Q m hv
  dsimp only at h3
  by_cases hl : c = m + 1
  · subst hl
    rw [SS_last]
    exact ⟨z, rfl⟩
  · by_cases hs : Sn Q true b
    · rw [SS_snd hs (by omega)]
      refine ⟨z, ?_⟩
      dsimp only
      by_cases h0 : c = 0
      · subst h0
        rw [ite_eq_left (Or.inl rfl), vec_out (by omega), vec_in (by omega) (by omega), map_neg, neg_neg]
      · by_cases h1 : c = m
        · subst h1
          rw [ite_eq_left (Or.inr rfl), vec_in (by omega) (by omega), vec_out (by omega), map_neg]
        · rw [ite_eq_right (by omega), vec_in (by omega) (by omega), vec_in (by omega) (by omega)]
    · have h1 : 1 ≤ c := by
        rcases hv with ⟨_, h, _⟩ | ⟨_, i, hi, he⟩ | ⟨h, _⟩
        · exact h
        · exact absurd ⟨i, hi, he⟩ hs
        · dsimp only at h; omega
      rw [SS_ord hs (by omega)]
      refine ⟨z * Q.chi.prod false, ?_⟩
      dsimp only
      rw [vec_in (by omega) (by omega), vec_in (by omega) (by omega), grp_mul]
      conv_lhs => rw [L_col_true b]
      rw [map_neg, neg_neg]

/-- the image of a label under `S` is a label -/
theorem SS_lab {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m true v.1) : Lab Q m true (SS Q m true v).1 := by
  have h : (SS Q m true v).1 = tS Q m v.1 := by
    have hs : ∀ b, Sn Q true b ↔ Snd Q b := fun b => Iff.rfl
    unfold SS tS
    simp only [hs]
    split_ifs <;> rfl
  rw [h]; exact tS_lab Q m hv

end Pts

section Bridge

open Classical

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ}

include hχ in
theorem hh_order : hh Q = χ.order := by
  change orderOf (Q.chi.prod true * Q.chi.prod false) = orderOf (χ.prod true * χ.prod false)
  rw [hχ, P1MKB.swapC_prod, P1MKB.swapC_prod]
  simp only [Bool.not_true, Bool.not_false]
  exact SemiconjBy.orderOf_eq (χ.prod true) (by simp [SemiconjBy, mul_assoc])

include hχ in
theorem rl : Rl Q true χ := by
  refine ⟨fun i => ?_, by rw [hχ]; exact P1MKB.swapC_prod χ true, by rw [hχ]; exact P1MKB.swapC_prod χ false⟩
  rw [qf_colour Q hχ i]; simp

include hχ in
/-- the slice of the paper is the slice of the coded model -/
theorem slice_eq {b : Q.B →₀ ℝ} (hb : b ∈ positiveRoots Q.cs) : P1OF.sliceOf χ b = slc Q true b := by
  have hhh := hh_order Q hχ
  have halt : ∀ (k : ℕ) (e : Bool), (RSIDE.alt Q e k : Q.G) = altProd (χ.prod (!e)) (χ.prod e) k := by
    intro k
    induction k with
    | zero => intro e; rfl
    | succ k ih =>
      intro e
      have h1 : RSIDE.alt Q e (k + 1) = Q.chi.prod e * RSIDE.alt Q (!e) k := rfl
      have h2 : (altProd (χ.prod (!e)) (χ.prod e) (k + 1) : Q.G) = χ.prod (!e) * altProd (χ.prod e) (χ.prod (!e)) k := rfl
      have h3 : Q.chi.prod e = χ.prod (!e) := by rw [hχ]; exact P1MKB.swapC_prod χ e
      rw [h1, h2, h3, ih, Bool.not_not]
  have hgrp : ∀ (s : ℕ) (i : Q.B), HXRF.grp Q (RSIDE.uw Q F16.Refl.S (s - 1)) (simpleRoot i) =
      CoxeterSystem.geometricRepresentation Q.cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) := by
    intro s i
    change CoxeterSystem.geometricRepresentation Q.cs (RSIDE.alt Q false (s - 1)) (simpleRoot i) = _
    rw [halt]; rfl
  have baux : ∀ (x : Bool) (P : Prop) [Decidable P], ((!x) = false ↔ P) ↔ x = decide P := fun x P _ => by cases x <;> simp
  have hc : ∀ i, Q.chi.colour i = !χ.colour i := qf_colour Q hχ
  have hslAux : ∀ (s : ℕ) (i : Q.B) (b : Q.B →₀ ℝ), 1 ≤ s → s ≤ χ.order →
      (RSIDE.InSlice Q F16.Refl.S s i b ↔ (χ.colour i = decide (s % 2 = 1) ∧
        CoxeterSystem.geometricRepresentation Q.cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) = b)) := by
    intro s i b h1 h2
    have hord : Q.chi.order = χ.order := hhh
    unfold RSIDE.InSlice
    constructor
    · rintro (⟨h0, -⟩ | ⟨-, -, hJ, hb⟩ | ⟨h0, -⟩)
      · omega
      · have hJ' : (Q.chi.colour i = false ↔ s % 2 = 1) := hJ
        rw [hc] at hJ'
        exact ⟨(baux _ _).1 hJ', by rw [hb, hgrp]⟩
      · rw [hord] at h0; omega
    · rintro ⟨hc', hb⟩
      have hJ' : (Q.chi.colour i = false ↔ s % 2 = 1) := by rw [hc]; exact (baux _ _).2 hc'
      exact Or.inr (Or.inl ⟨h1, by rw [hord]; exact h2, hJ', by rw [← hb, hgrp]⟩)
  obtain ⟨h1, h2, i, hi⟩ := slc_spec Q hb true
  have hU := (SLC.unitProof_SLC.1 Q (P1MK.Fr true)).2.2.2.2
  have h2' : slc Q true b ≤ χ.order := by rw [← hhh]; exact h2
  have hmem : P1OF.InSlice χ (slc Q true b) b := ⟨h1, h2', i, (hslAux _ i b h1 h2').1 hi⟩
  have hset : {s | P1OF.InSlice χ s b} = {slc Q true b} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs1, hs2, j, hj⟩
      exact (hU b s j _ i ((hslAux s j b hs1 hs2).2 hj) hi).1
    · rintro rfl; exact hmem
  unfold P1OF.sliceOf
  rw [hset, csInf_singleton]

include hχ in
/-- the phase number of a vertex in the coded model -/
theorem phase_cv (hm : 1 ≤ m) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) (p : Q.B →₀ ℝ) : phase χ m (cv Q m (x, p)) = ph Q m x := by
  have hhh := hh_order Q hχ
  have hc := qf_colour Q hχ
  obtain ⟨b, c⟩ := x
  rcases hx with ⟨hb, h1, h2⟩ | ⟨h0, i, hi, he⟩ | ⟨h0, j, hj, he⟩
  · dsimp only at hb h1 h2
    have e : cv Q m ((b, c), p) = ⟨b, c, p⟩ := by unfold cv; rw [icode_pos ⟨h1, h2⟩]
    have n1 : ∀ i, b ≠ -simpleRoot i := npos hb
    rw [e, ph_mid Q m h1 h2]
    unfold phase turns P1OF.pos
    dsimp only
    rw [ite_eq_right (fun ⟨i, _, h⟩ => n1 i h), ite_eq_right (fun ⟨i, _, h⟩ => n1 i h), ite_eq_right (fun ⟨i, _, h⟩ => n1 i h), slice_eq Q hχ hb]
    push_cast [Nat.cast_sub h1]; ring
  · dsimp only at h0 he
    subst h0 he
    have hi' : χ.colour i = false := by have h := hc i; rw [hi] at h; simpa using h.symm
    have e : cv Q m ((simpleRoot i, 0), p) = ⟨-simpleRoot i, 1, p⟩ := by unfold cv; rw [icode_end (by omega)]
    rw [e, ph_zero Q m ⟨i, hi, rfl⟩]
    unfold phase turns P1OF.pos
    dsimp only
    rw [ite_eq_left ⟨i, hi', rfl⟩, ite_eq_right (by
      rintro ⟨j, hj, h⟩
      rw [← simple_inj Q (neg_injective h), hi'] at hj
      exact absurd hj (by decide))]
    simp
  · dsimp only at h0 he
    subst h0 he
    have hj' : χ.colour j = true := by have h := hc j; by_contra h'; exact hj (by rw [h]; simpa using h')
    have e : cv Q m ((simpleRoot j, m + 1), p) = ⟨-simpleRoot j, 1, p⟩ := by unfold cv; rw [icode_end (by omega)]
    rw [e, ph_last Q m ⟨j, hj, rfl⟩]
    unfold phase turns P1OF.pos
    dsimp only
    rw [ite_eq_right (by
      rintro ⟨i, hi, h⟩
      rw [← simple_inj Q (neg_injective h), hj'] at hi
      exact absurd hi (by decide)), ite_eq_left ⟨j, hj', rfl⟩, ite_eq_left ⟨j, hj', rfl⟩, hhh]
    push_cast [Nat.cast_sub hm]; ring

/-- the number of the copy -/
def bt (b : Bool) : ℤ := if b then 1 else 0

include hχ in
theorem ray_eq (b : Bool) (v : FUSS.FussVtx Q.B) : ray χ m b v = phv (m * hh Q) (phase χ m v + bt b) v.pt := by
  unfold ray
  rw [rotL_apply]
  unfold phv
  rw [hh_order Q hχ]
  dsimp only
  have e : (((phase χ m v + bt b : ℤ)) : ℝ) = (phase χ m v : ℝ) + if b = true then 1 else 0 := by
    unfold bt; cases b <;> simp
  rw [e, smul_zero, smul_zero, sub_zero, _root_.add_zero]
  push_cast
  rfl

include hχ in
theorem ray_cv (hm : 1 ≤ m) (b : Bool) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) (p : Q.B →₀ ℝ) :
    ray χ m b (cv Q m (x, p)) = phv (m * hh Q) (ph Q m x + bt b) p := by rw [ray_eq Q hχ, phase_cv Q hχ hm hx]; rfl

include hχ in
/-- the vertices of the complex -/
theorem mem_verts (hm : 1 ≤ m) (v : FUSS.FussVtx Q.B) : v ∈ verts (P1OF.cpfL Q.cs χ m) ↔ ∃ u : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ), Lab Q m true u.1 ∧ Pt Q m u ∧ v = cv Q m u := by
  have hr := rl Q hχ
  have key : v ∈ verts (P1OF.cpfL Q.cs χ m) ↔ ∃ t ∈ P1OF.cpfL Q.cs χ m, v ∈ t := by
    unfold verts
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨_, h⟩; exact ⟨{v}, h, Finset.mem_singleton_self v⟩
    · rintro ⟨t, ht, hv⟩
      refine ⟨⟨t, ht, hv⟩, ?_⟩
      obtain ⟨g, z, hg, rfl⟩ := (mem_cpfL_d Q m hr hm t).1 ht
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      refine (mem_cpfL_d Q m hr hm _).2 ⟨{y}, z, ⟨fun x hx => hg.1 x (Finset.mem_singleton.1 hx ▸ hy), fun x hx x' hx' hne => ?_⟩, by rw [Finset.image_singleton]⟩
      exact absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hx').symm) hne
  rw [key]
  constructor
  · rintro ⟨t, ht, hv⟩
    obtain ⟨g, z, hg, rfl⟩ := (mem_cpfL_d Q m hr hm t).1 ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨(y, _), hg.1 y hy, ⟨z, rfl⟩, rfl⟩
  · rintro ⟨⟨x, p⟩, hx, ⟨z, hz⟩, rfl⟩
    dsimp only at hx hz
    subst hz
    refine ⟨_, (mem_cpfL_d Q m hr hm _).2 ⟨{x}, z, ⟨fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hx, fun y hy y' hy' hne => ?_⟩, rfl⟩, ?_⟩
    · exact absurd ((Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hy').symm) hne
    · rw [Finset.image_singleton]; exact Finset.mem_singleton_self _

end Bridge

end FUSSRAY

namespace FUSSRAY

open F1 F16 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Final

open Classical

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

local notation "XX" => P1OF.cpfL Q.cs χ m

local notation "HH" => m * hh Q

local notation "stp" => fun (n : ℤ) => rotL Q.B (Real.pi * (n : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2))

theorem cv_pt (u : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : (cv Q m u).pt = u.2 := rfl

include hχ hm in
theorem R_vert {v : FUSS.FussVtx Q.B} (hv : v ∈ verts XX) : R3EVEN.fuR χ m v ∈ verts XX := by
  obtain ⟨u, h1, h2, rfl⟩ := (mem_verts Q hχ hm v).1 hv
  rw [fuR_cv (rl Q hχ) hm h1]
  exact (mem_verts Q hχ hm _).2 ⟨_, RR_lab hm h1, Pt_RR hm h1 h2, rfl⟩

include hχ hm in
theorem S_vert {v : FUSS.FussVtx Q.B} (hv : v ∈ verts XX) : R3EVEN.fuS χ m v ∈ verts XX := by
  obtain ⟨u, h1, h2, rfl⟩ := (mem_verts Q hχ hm v).1 hv
  rw [fuS_cv (rl Q hχ) hm h1]
  exact (mem_verts Q hχ hm _).2 ⟨_, SS_lab h1, Pt_SS hm h1 h2, rfl⟩

include hχ hm in
theorem W_vert (w : Q.G) {v : FUSS.FussVtx Q.B} (hv : v ∈ verts XX) : R3EVEN.fuAct Q.cs w v ∈ verts XX := by
  obtain ⟨⟨x, p⟩, h1, ⟨z, hz⟩, rfl⟩ := (mem_verts Q hχ hm v).1 hv
  dsimp only at h1 hz
  subst hz
  exact (mem_verts Q hχ hm _).2 ⟨(x, grp Q (w * z) (vec Q m true x)), h1, ⟨w * z, rfl⟩, by rw [grp_mul]; rfl⟩

include hχ in
theorem ray_W (w : Q.G) (b : Bool) (v : FUSS.FussVtx Q.B) : ray χ m b (R3EVEN.fuAct Q.cs w v) = wL Q.cs w (ray χ m b v) := by
  rw [ray_eq Q hχ, ray_eq Q hχ]
  unfold phv wL
  rw [LinearMap.prodMap_apply]
  dsimp only
  rw [map_smul, map_smul]
  rfl

include hχ in
theorem ray_tt (v : FUSS.FussVtx Q.B) : ray χ m true v = stp 1 (ray χ m false v) := by
  rw [ray_eq Q hχ, ray_eq Q hχ]
  dsimp only
  rw [rotL_phv]
  exact phv_same (by unfold bt; simp) _

include hχ hm in
/-- the rotation turns the rays by `-2` steps -/
theorem ray_R (b : Bool) {v : FUSS.FussVtx Q.B} (hv : v ∈ verts XX) : ray χ m b (R3EVEN.fuR χ m v) = stp (-2) (ray χ m b v) := by
  obtain ⟨⟨x, p⟩, h1, h2, rfl⟩ := (mem_verts Q hχ hm v).1 hv
  rw [fuR_cv (rl Q hχ) hm h1]
  have h3 := pv_RR hm h1
  rw [show RR Q m true (x, p) = ((RR Q m true (x, p)).1, (RR Q m true (x, p)).2) from rfl, ray_cv Q hχ hm b (RR_lab hm h1), ray_cv Q hχ hm b h1]
  unfold pv at h3
  dsimp only at h3 ⊢
  rw [← rotL_phv, h3, rotL_phv, rotL_phv]
  exact phv_same (by ring) _

include hχ hm in
theorem ray_S (b : Bool) {v : FUSS.FussVtx Q.B} (hv : v ∈ verts XX) : ray χ m b (R3EVEN.fuS χ m v) = stp (2 * bt b - 2 * m) (cj (ray χ m b v)) := by
  obtain ⟨⟨x, p⟩, h1, h2, rfl⟩ := (mem_verts Q hχ hm v).1 hv
  rw [fuS_cv (rl Q hχ) hm h1]
  have h3 := pv_SS hm h1
  rw [show SS Q m true (x, p) = ((SS Q m true (x, p)).1, (SS Q m true (x, p)).2) from rfl, ray_cv Q hχ hm b (SS_lab h1), ray_cv Q hχ hm b h1]
  unfold pv at h3
  dsimp only at h3 ⊢
  rw [cj_phv, ← rotL_phv, h3, rotL_phv, rotL_phv]
  exact phv_same (by ring) _

theorem stp_add (n n' : ℤ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : stp n (stp n' z) = stp (n + n') z := by
  dsimp only
  rw [← rotL_add]
  congr 2
  push_cast; ring

theorem stp_zero (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : stp 0 z = z := by
  dsimp only
  rw [rotL_apply]; simp

theorem stp_full (k : ℤ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : stp (2 * ((HH : ℕ) + 2) * k) z = z := by
  dsimp only
  have h : Real.pi * (((2 * (((HH : ℕ) : ℤ) + 2) * k : ℤ)) : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2) = (k : ℝ) * (2 * Real.pi) := by
    have : (((m * hh Q : ℕ) : ℝ) + 2) ≠ 0 := by positivity
    push_cast at this ⊢
    field_simp
  rw [h, rotL_apply, Real.cos_int_mul_two_pi, Real.sin_eq_zero_iff.2 ⟨2 * k, by push_cast; ring⟩]
  simp

theorem cj_stp (n : ℤ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : cj (stp n z) = stp (-n) (cj z) := by
  dsimp only
  have h : Real.pi * (((-n : ℤ)) : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2) = -(Real.pi * (n : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2)) := by push_cast; ring
  rw [h, rotL_apply, rotL_apply, Real.cos_neg, Real.sin_neg]
  unfold cj
  dsimp only
  ext <;> simp <;> ring

theorem cj_cj (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : cj (cj z) = z := by unfold cj; simp

include hχ hm in
theorem Rit (j : ℕ) {v : FUSS.FussVtx Q.B} (hv : v ∈ verts XX) :
    (R3EVEN.fuR χ m)^[j] v ∈ verts XX ∧ ∀ b, ray χ m b ((R3EVEN.fuR χ m)^[j] v) = stp (-2 * j) (ray χ m b v) := by
  induction j with
  | zero => exact ⟨hv, fun b => by rw [Function.iterate_zero, id, show (-2 * ((0 : ℕ) : ℤ)) = 0 by simp]; exact (stp_zero Q _).symm⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨R_vert Q hχ hm ih.1, fun b => ?_⟩
    rw [ray_R Q hχ hm b ih.1, ih.2 b, stp_add, show (-2 : ℤ) + -2 * (j : ℤ) = -2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring]

theorem vec_L_ne {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) (z : Q.G) : grp Q z (vec Q m true x) ≠ 0 := by
  obtain ⟨n, hn, -⟩ := lab_slc hx
  obtain ⟨j, g, -, hL, -⟩ := L_weight Q (lab_pos Q m hx) hn
  refine grp_ne Q z ?_
  unfold vec
  split_ifs
  · rw [hL]; exact grp_ne Q g (om_ne Q j)
  · rw [hL, neg_ne_zero]; exact grp_ne Q g (om_ne Q j)

include hχ hm in
theorem pt_ne {v : FUSS.FussVtx Q.B} (hv : v ∈ verts XX) : v.pt ≠ 0 := by
  obtain ⟨⟨x, p⟩, h1, ⟨z, hz⟩, rfl⟩ := (mem_verts Q hχ hm v).1 hv
  dsimp only at hz
  subst hz
  exact vec_L_ne Q h1 z

include hχ hm in
theorem ray_ne (b : Bool) {v : FUSS.FussVtx Q.B} (hv : v ∈ verts XX) : ray χ m b v ≠ 0 := by
  intro h
  rw [ray_eq Q hχ] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [phv, Prod.fst_zero, Prod.snd_zero] at h1 h2
  have h3 := (smul_eq_zero.1 h1).resolve_right (pt_ne Q hχ hm hv)
  have h4 := (smul_eq_zero.1 h2).resolve_right (pt_ne Q hχ hm hv)
  have h5 := Real.sin_sq_add_cos_sq (Real.pi * (((phase χ m v + bt b : ℤ)) : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2))
  rw [h3, h4] at h5
  norm_num at h5

include hχ hm in
/-- **DIFFERENT RAYS** -/
theorem ray_inj {v v' : FUSS.FussVtx Q.B} (hv : v ∈ verts XX) (hv' : v' ∈ verts XX) {b b' : Bool} {c : ℝ} (hc : 0 < c) (h : ray χ m b v = c • ray χ m b' v') :
    b = b' ∧ v = v' := by
  obtain ⟨⟨x, p⟩, h1, ⟨z, hz⟩, rfl⟩ := (mem_verts Q hχ hm v).1 hv
  obtain ⟨⟨x', p'⟩, h1', ⟨z', hz'⟩, rfl⟩ := (mem_verts Q hχ hm v').1 hv'
  dsimp only at h1 h1' hz hz'
  subst hz hz'
  have key : ∀ (b : Bool) {x : (Q.B →₀ ℝ) × ℕ} (_ : Lab Q m true x) (z : Q.G), ray χ m b (cv Q m (x, grp Q z (vec Q m true x))) =
      phv (m * hh Q) ((m : ℤ) * (slc Q true x.1 : ℤ) - 2 * ((x.2 : ℤ) - 1) + bt b) (grp Q z (L Q true x.1)) := by
    intro b x hx z
    have h3 := vec_sgn (lab_le Q m hx) z
    unfold pv at h3
    dsimp only at h3
    rw [ray_cv Q hχ hm b hx, ← rotL_phv, h3, rotL_phv]
  rw [key b h1 z, key b' h1' z'] at h
  have hb : ∀ b, 0 ≤ bt b ∧ bt b ≤ 1 := fun b => by cases b <;> simp [bt]
  obtain ⟨h2, h3, h4⟩ := ray_code h1 h1' (hb b) (hb b') hc h
  subst h3
  refine ⟨by revert h2; cases b <;> cases b' <;> simp [bt], ?_⟩
  congr 2
  unfold vec
  split_ifs
  · exact h4
  · rw [map_neg, map_neg, h4]

include hχ hm in
theorem ray_inj' {v v' : FUSS.FussVtx Q.B} (hv : v ∈ verts XX) (hv' : v' ∈ verts XX) {b : Bool} (h : ray χ m b v = ray χ m b v') : v = v' :=
  (ray_inj Q hχ hm hv hv' one_pos (h.trans (one_smul ℝ _).symm)).2

end Final

end FUSSRAY

namespace FUSSRAY

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Final2

open Classical

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

local notation "XX" => P1OF.cpfL Q.cs χ m

local notation "HH" => m * hh Q

local notation "stp" => fun (n : ℤ) => rotL Q.B (Real.pi * (n : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2))

include hχ hm in
theorem face_vert {t : Finset (FUSS.FussVtx Q.B)} (ht : t ∈ XX) {v : FUSS.FussVtx Q.B} (hv : v ∈ t) : v ∈ verts XX := by
  obtain ⟨g, z, hg, rfl⟩ := (mem_cpfL_d Q m (rl Q hχ) hm t).1 ht
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
  exact (mem_verts Q hχ hm _).2 ⟨(y, _), hg.1 y hy, ⟨z, rfl⟩, rfl⟩

include hχ hm in
/-- the points of a face are linearly independent -/
theorem pts_ind {t : Finset (FUSS.FussVtx Q.B)} (ht : t ∈ XX) : LinearIndependent ℝ (fun v : t => (v : FUSS.FussVtx Q.B).pt) := by
  obtain ⟨g, z, hg, rfl⟩ := (mem_cpfL_d Q m (rl Q hχ) hm t).1 ht
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  obtain ⟨y, hy, ha⟩ := Finset.mem_image.1 a.2
  obtain ⟨r, -, h1, h2⟩ := wall Q m hg hy
  have h3 : bf Q (∑ i, c i • (i : FUSS.FussVtx Q.B).pt) (grp Q z r) = 0 := by rw [hc]; simp [bf]
  rw [bf_sum, Finset.sum_eq_single a] at h3
  · rw [smul_bf, ← ha, cv_pt, bf_grp, bf_comm] at h3
    exact (mul_eq_zero.1 h3).resolve_right h2
  · intro b _ hb
    obtain ⟨y', hy', hb'⟩ := Finset.mem_image.1 b.2
    have hne : y' ≠ y := fun h => hb (Subtype.ext (by rw [← hb', ← ha, h]))
    rw [smul_bf, ← hb', cv_pt, bf_grp, bf_comm, h1 y' hy' hne, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- vectors `ζ_v p_v` with independent real `p_v` are independent over `ℂ` -/
theorem ind_sum {ι : Type} [Fintype ι] (p : ι → Q.B →₀ ℝ) (hp : LinearIndependent ℝ p) (θ : ι → ℝ) :
    LinearIndependent ℝ (Sum.elim (fun v => rotL Q.B (θ v) (p v, 0)) (fun v => rotL Q.B (Real.pi / 2) (rotL Q.B (θ v) (p v, 0)))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at hc
  have e1 : ∑ v, (c (Sum.inl v) * Real.cos (θ v) - c (Sum.inr v) * Real.sin (θ v)) • p v = 0 := by
    have h := congrArg Prod.fst hc
    rw [Prod.fst_sum] at h
    rw [← Prod.fst_zero (M := Q.B →₀ ℝ) (N := Q.B →₀ ℝ), ← h]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, rotL_apply, Real.cos_pi_div_two, Real.sin_pi_div_two, Prod.smul_fst, Prod.fst_add]
    module
  have e2 : ∑ v, (c (Sum.inl v) * Real.sin (θ v) + c (Sum.inr v) * Real.cos (θ v)) • p v = 0 := by
    have h := congrArg Prod.snd hc
    rw [Prod.snd_sum] at h
    rw [← Prod.snd_zero (M := Q.B →₀ ℝ) (N := Q.B →₀ ℝ), ← h]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, rotL_apply, Real.cos_pi_div_two, Real.sin_pi_div_two, Prod.smul_snd, Prod.snd_add]
    module
  have g1 := Fintype.linearIndependent_iff.1 hp _ e1
  have g2 := Fintype.linearIndependent_iff.1 hp _ e2
  rintro (v | v)
  · linear_combination (Real.cos (θ v)) * g1 v + (Real.sin (θ v)) * g2 v - (c (Sum.inl v)) * Real.sin_sq_add_cos_sq (θ v)
  · linear_combination (-Real.sin (θ v)) * g1 v + (Real.cos (θ v)) * g2 v - (c (Sum.inr v)) * Real.sin_sq_add_cos_sq (θ v)

include hχ hm in
theorem face_ind {t : Finset (FUSS.FussVtx Q.B)} (ht : t ∈ XX) (b : Bool) : LinearIndependent ℝ
    (Sum.elim (fun v : t => ray χ m b (v : FUSS.FussVtx Q.B)) (fun v : t => rotL Q.B (Real.pi / 2) (ray χ m b (v : FUSS.FussVtx Q.B)))) :=
  ind_sum Q (fun v : t => (v : FUSS.FussVtx Q.B).pt) (pts_ind Q hχ hm ht) _

include hχ hm in
theorem group_rel {v : FUSS.FussVtx Q.B} (hv : v ∈ verts XX) : (R3EVEN.fuR χ m)^[m * χ.order + 2] v = v ∧
    (∀ j, 0 < j → j < m * χ.order + 2 → (R3EVEN.fuR χ m)^[j] v ≠ v) ∧
    R3EVEN.fuS χ m (R3EVEN.fuS χ m v) = v ∧ R3EVEN.fuS χ m (R3EVEN.fuR χ m (R3EVEN.fuS χ m (R3EVEN.fuR χ m v))) = v := by
  have hh' := hh_order Q hχ
  rw [← hh']
  have hS := S_vert Q hχ hm hv
  have hR := R_vert Q hχ hm hv
  have hSR := S_vert Q hχ hm hR
  have hRSR := R_vert Q hχ hm hSR
  refine ⟨?_, fun j h0 h1 he => ?_, ?_, ?_⟩
  · refine ray_inj' Q hχ hm (Rit Q hχ hm _ hv).1 hv (b := false) ?_
    rw [(Rit Q hχ hm _ hv).2 false]
    have := stp_full Q (m := m) (-1) (ray χ m false v)
    rw [show (2 * (((m * hh Q : ℕ) : ℤ) + 2) * (-1)) = -2 * ((m * hh Q + 2 : ℕ) : ℤ) by push_cast; ring] at this
    exact this
  · have h2 := (Rit Q hχ hm j hv).2 false
    rw [he, ray_eq Q hχ] at h2
    dsimp only at h2
    rw [rotL_phv] at h2
    obtain ⟨k, hk, hk2⟩ := phv_ray one_pos (pt_ne Q hχ hm hv) (h2.trans (one_smul ℝ _).symm)
    rcases hk2 with ⟨⟨k1, rfl⟩, -⟩ | ⟨-, h3⟩
    · have h4 : (j : ℤ) = k1 * (((m * hh Q : ℕ) : ℤ) + 2) := by linarith
      have h5 : (0 : ℤ) < j := by exact_mod_cast h0
      have h6 : (j : ℤ) < ((m * hh Q : ℕ) : ℤ) + 2 := by exact_mod_cast h1
      have h7 : 0 < k1 := by
        by_contra h
        have : k1 * (((m * hh Q : ℕ) : ℤ) + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
        omega
      have : 1 * (((m * hh Q : ℕ) : ℤ) + 2) ≤ k1 * (((m * hh Q : ℕ) : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
    · rw [one_smul] at h3
      exact pt_ne Q hχ hm hv (self_eq_neg.1 h3)
  · refine ray_inj' Q hχ hm (S_vert Q hχ hm hS) hv (b := false) ?_
    rw [ray_S Q hχ hm false hS, ray_S Q hχ hm false hv, cj_stp, cj_cj, stp_add]
    rw [show (2 * bt false - 2 * (m : ℤ)) + -(2 * bt false - 2 * (m : ℤ)) = 0 by ring]
    exact stp_zero Q _
  · refine ray_inj' Q hχ hm (S_vert Q hχ hm hRSR) hv (b := false) ?_
    rw [ray_S Q hχ hm false hRSR, ray_R Q hχ hm false hSR, ray_S Q hχ hm false hR, ray_R Q hχ hm false hv, cj_stp, cj_stp, cj_stp, cj_stp, cj_cj, stp_add, stp_add, stp_add]
    rw [show (2 * bt false - 2 * (m : ℤ)) + - -2 + -(2 * bt false - 2 * (m : ℤ)) + - - -2 = 0 by ring]
    exact stp_zero Q _

include hχ hm in
theorem cpf_cx : IsComplex XX := by
  refine ⟨(mem_cpfL_d Q m (rl Q hχ) hm ∅).2 ⟨∅, 1, ⟨by simp, by simp⟩, by simp⟩, fun s hs t hts => ?_⟩
  obtain ⟨g, z, hg, rfl⟩ := (mem_cpfL_d Q m (rl Q hχ) hm s).1 hs
  obtain ⟨g', hg', rfl⟩ := Finset.subset_image_iff.1 hts
  exact (mem_cpfL_d Q m (rl Q hχ) hm _).2 ⟨g', z, face_sub Q m hg (by exact_mod_cast hg'), rfl⟩

include hχ hm in
theorem on_cx (Y : Submodule ℝ (Q.B →₀ ℝ)) : IsComplex (cpfmOn Q.cs χ m Y) := by
  have h := cpf_cx Q hχ hm
  unfold cpfmOn
  refine ⟨Finset.mem_filter.2 ⟨h.1, by simp⟩, fun s hs t hts => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_filter.2 ⟨h.2 s h1 t hts, fun v hv => h2 v (hts hv)⟩

theorem mem_eigS (Y : Submodule ℝ (Q.B →₀ ℝ)) (H : Set (ℕ × Q.G)) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) :
    z ∈ eigS χ m Y H ↔ (z.1 ∈ Y ∧ z.2 ∈ Y) ∧ ∀ p ∈ H, wL Q.cs p.2 z = rotL Q.B (2 * Real.pi * (p.1 : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2)) z := by
  unfold eigS
  rw [Submodule.mem_inf, Submodule.mem_prod]
  refine and_congr Iff.rfl ?_
  simp [Submodule.mem_iInf, sub_eq_zero]

theorem wL_rotL (w : Q.G) (θ : ℝ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : wL Q.cs w (rotL Q.B θ z) = rotL Q.B θ (wL Q.cs w z) := by
  unfold wL
  rw [LinearMap.prodMap_apply, LinearMap.prodMap_apply]
  simp only [rotL_apply, map_sub, map_add, map_smul]

include hχ hm in
/-- the vertex map `R^j w` on the rays -/
theorem ray_row (p : ℕ × Q.G) {v : FUSS.FussVtx Q.B} (hv : v ∈ verts XX) :
    rotL Q.B (2 * Real.pi * (p.1 : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m false (rotT χ m p v)) = wL Q.cs p.2 (ray χ m false v) := by
  unfold rotT
  rw [(Rit Q hχ hm p.1 (W_vert Q hχ hm p.2 hv)).2 false, ray_W Q hχ]
  have h : 2 * Real.pi * (p.1 : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2) = Real.pi * (((2 * (p.1 : ℤ) : ℤ)) : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2) := by
    rw [hh_order Q hχ]; push_cast; ring
  rw [h]
  have h2 := stp_add Q (m := m) (2 * (p.1 : ℤ)) (-2 * (p.1 : ℤ)) (wL Q.cs p.2 (ray χ m false v))
  rw [show (2 * (p.1 : ℤ)) + (-2 * (p.1 : ℤ)) = 0 by ring] at h2
  exact h2.trans (stp_zero Q _)

include hχ hm in
/-- **THE DIMENSION BOUND** -/
theorem bound (Y : Submodule ℝ (Q.B →₀ ℝ)) (H : Set (ℕ × Q.G)) {S : Finset (AtomOf (FUSS.FussVtx Q.B))}
    (hS : S ∈ orbitS (cpfmOn Q.cs χ m Y) (rotT χ m '' H)) : 2 * S.card ≤ Module.finrank ℝ (eigS χ m Y H) := by
  have hcx := on_cx Q hχ hm Y
  obtain ⟨h1, h2⟩ := mem_orbitS.1 hS
  have hd := disj hcx h1
  have hU : S.biUnion AtomOf.val ∈ XX := (Finset.mem_filter.1 h2).1
  let r0 : FUSS.FussVtx Q.B → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := fun v => ray χ m false v
  let r1 : FUSS.FussVtx Q.B → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := fun v => rotL Q.B (Real.pi / 2) (r0 v)
  have hY : ∀ z ∈ eigS χ m Y H, ∀ θ, rotL Q.B θ z ∈ eigS χ m Y H := by
    intro z hz θ
    rw [mem_eigS] at hz ⊢
    refine ⟨⟨?_, ?_⟩, fun p hp => ?_⟩
    · rw [rotL_apply]; exact Y.sub_mem (Y.smul_mem _ hz.1.1) (Y.smul_mem _ hz.1.2)
    · rw [rotL_apply]; exact Y.add_mem (Y.smul_mem _ hz.1.1) (Y.smul_mem _ hz.1.2)
    · rw [wL_rotL, hz.2 p hp, rotL_comm]
  have hf0 : ∀ A ∈ S, orbitSum r0 A ∈ eigS χ m Y H := by
    intro A hA
    obtain ⟨hAX, -, hAT, -⟩ := mem_atomsS.1 (atom_val (h1 hA))
    obtain ⟨hA1, hA2⟩ := Finset.mem_filter.1 hAX
    rw [mem_eigS]
    refine ⟨⟨?_, ?_⟩, fun p hp => ?_⟩
    · unfold orbitSum
      rw [Prod.fst_sum]
      refine Y.sum_mem fun v hv => ?_
      change (ray χ m false v).1 ∈ Y
      rw [ray_eq Q hχ]; exact Y.smul_mem _ (hA2 v hv)
    · unfold orbitSum
      rw [Prod.snd_sum]
      refine Y.sum_mem fun v hv => ?_
      change (ray χ m false v).2 ∈ Y
      rw [ray_eq Q hχ]; exact Y.smul_mem _ (hA2 v hv)
    · have hT := hAT _ ⟨p, hp, rfl⟩
      unfold orbitSum
      rw [map_sum, map_sum]
      have h := Finset.sum_image (f := fun v => rotL Q.B (2 * Real.pi * (p.1 : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2)) (r0 v)) (OrbitApi.injOn_of_image_eq hT)
      rw [hT] at h
      rw [h]
      exact Finset.sum_congr rfl fun v hv => (ray_row Q hχ hm p (face_vert Q hχ hm hA1 hv)).symm
  have hr1 : ∀ A : AtomOf (FUSS.FussVtx Q.B), orbitSum r1 A = rotL Q.B (Real.pi / 2) (orbitSum r0 A) := fun A => by
    unfold orbitSum; rw [map_sum]
  have hf1 : ∀ A ∈ S, orbitSum r1 A ∈ eigS χ m Y H := fun A hA => by rw [hr1]; exact hY _ (hf0 A hA) _
  let F : S ⊕ S → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := Sum.elim (fun A => orbitSum r0 A.1) (fun A => orbitSum r1 A.1)
  have hF : LinearIndependent ℝ F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let α : AtomOf (FUSS.FussVtx Q.B) → ℝ := fun A => if h : A ∈ S then c (Sum.inl ⟨A, h⟩) else 0
    let β : AtomOf (FUSS.FussVtx Q.B) → ℝ := fun A => if h : A ∈ S then c (Sum.inr ⟨A, h⟩) else 0
    have hα : ∀ x : S, α x.1 = c (Sum.inl x) := fun x => by simp [α]
    have hβ : ∀ x : S, β x.1 = c (Sum.inr x) := fun x => by simp [β]
    have e1 : ∑ A ∈ S, α A • orbitSum r0 A + ∑ A ∈ S, β A • orbitSum r1 A = 0 := by
      have h := hc
      rw [Fintype.sum_sum_type] at h
      rw [← S.sum_coe_sort fun A => α A • orbitSum r0 A, ← S.sum_coe_sort fun A => β A • orbitSum r1 A, ← h]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by rw [hα]; rfl
      · exact Finset.sum_congr rfl fun x _ => by rw [hβ]; rfl
    rw [sum_cf hd α r0, sum_cf hd β r1, ← Finset.sum_coe_sort (S.biUnion AtomOf.val) (fun a => cf S α a • r0 a), ← Finset.sum_coe_sort (S.biUnion AtomOf.val) (fun a => cf S β a • r1 a)] at e1
    have h3 := Fintype.linearIndependent_iff.1 (face_ind Q hχ hm hU false) (Sum.elim (fun v => cf S α v) (fun v => cf S β v)) (by
      rw [Fintype.sum_sum_type]; exact e1)
    have key : ∀ A ∈ S, α A = 0 ∧ β A = 0 := by
      intro A hA
      obtain ⟨v, hv⟩ := (mem_atomsS.1 (atom_val (h1 hA))).2.1
      have hvU : v ∈ S.biUnion AtomOf.val := Finset.mem_biUnion.2 ⟨A, hA, hv⟩
      have g1 := h3 (Sum.inl ⟨v, hvU⟩)
      have g2 := h3 (Sum.inr ⟨v, hvU⟩)
      rw [Sum.elim_inl, cf_eq hd α hA hv] at g1
      rw [Sum.elim_inr, cf_eq hd β hA hv] at g2
      exact ⟨g1, g2⟩
    rintro (x | x)
    · rw [← hα]; exact (key x.1 x.2).1
    · rw [← hβ]; exact (key x.1 x.2).2
  have h3 := finrank_span_eq_card hF
  have h4 : Submodule.span ℝ (Set.range F) ≤ eigS χ m Y H := by
    rw [Submodule.span_le]
    rintro _ ⟨x | x, rfl⟩
    · exact hf0 x.1 x.2
    · exact hf1 x.1 x.2
  have h5 := Submodule.finrank_mono h4
  rw [h3, Fintype.card_sum, Fintype.card_coe] at h5
  omega

include hχ hm in
/-- no face is stable under a rotation that is not the identity -/
theorem no_stable {j : ℕ} (h0 : 0 < j) (h1 : j < m * χ.order + 2) {t : Finset (FUSS.FussVtx Q.B)} (ht : t ∈ XX) (hT : t.image (R3EVEN.fuR χ m)^[j] = t) : t = ∅ := by
  by_contra hne
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have hact : rotT χ m (j, (1 : Q.G)) = (R3EVEN.fuR χ m)^[j] := by
    funext v
    unfold rotT
    dsimp only
    congr 1
    unfold R3EVEN.fuAct
    rw [map_one]; rfl
  have htY : t ∈ cpfmOn Q.cs χ m ⊤ := Finset.mem_filter.2 ⟨ht, fun _ _ => Submodule.mem_top⟩
  obtain ⟨S, hS, hU⟩ := exists_face (𝒯 := rotT χ m '' {((j, 1) : ℕ × Q.G)}) (on_cx Q hχ hm ⊤) htY (by
    rintro _ ⟨p, hp, rfl⟩
    rw [Set.mem_singleton_iff.1 hp, hact]; exact hT)
  have hb := bound Q hχ hm ⊤ _ hS
  have hz : eigS χ m (⊤ : Submodule ℝ (Q.B →₀ ℝ)) {((j, 1) : ℕ × Q.G)} = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [mem_eigS] at hz
    have h2 := hz.2 (j, 1) rfl
    have h3 : wL Q.cs (1 : Q.G) z = z := by unfold wL; rw [map_one]; rfl
    dsimp only at h2
    rw [h3] at h2
    set θ := 2 * Real.pi * (j : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2) with hθ
    have hL : (0 : ℝ) < (m : ℝ) * (χ.order : ℝ) + 2 := by positivity
    have hj : (j : ℝ) < (m : ℝ) * (χ.order : ℝ) + 2 := by exact_mod_cast h1
    have hc : Real.cos θ ≠ 1 := by
      intro h
      have h4 : 0 < θ := by rw [hθ]; have : (0 : ℝ) < j := by exact_mod_cast h0
                            positivity
      have h5 : θ < 2 * Real.pi := by
        rw [hθ, div_lt_iff₀ hL]
        exact mul_lt_mul_of_pos_left hj (by positivity)
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff θ).1 h
      rw [← hn] at h4 h5
      have hp := Real.pi_pos
      have h6 : (0 : ℝ) < n := by by_contra h'; nlinarith
      have h7 : (n : ℝ) < 1 := by by_contra h'; nlinarith
      have h8 : 0 < n := by exact_mod_cast h6
      have h9 : n < 1 := by exact_mod_cast h7
      omega
    rw [rotL_apply] at h2
    have e1 := congrArg Prod.fst h2
    have e2 := congrArg Prod.snd h2
    dsimp only at e1 e2
    have hsc := Real.sin_sq_add_cos_sq θ
    have k1 : (2 - 2 * Real.cos θ) • z.1 = 0 := by
      have a1 : (1 - Real.cos θ) • z.1 + Real.sin θ • z.2 = 0 := by rw [sub_smul, one_smul]; nth_rewrite 1 [e1]; abel
      have a2 : (1 - Real.cos θ) • z.2 - Real.sin θ • z.1 = 0 := by rw [sub_smul, one_smul]; nth_rewrite 1 [e2]; abel
      have a3 : (1 - Real.cos θ) • ((1 - Real.cos θ) • z.1 + Real.sin θ • z.2) - Real.sin θ • ((1 - Real.cos θ) • z.2 - Real.sin θ • z.1) = 0 := by rw [a1, a2]; simp
      rw [← a3, show (2 - 2 * Real.cos θ) = (1 - Real.cos θ) * (1 - Real.cos θ) + Real.sin θ * Real.sin θ by linear_combination -hsc]
      module
    have k2 : (2 - 2 * Real.cos θ) • z.2 = 0 := by
      have a1 : (1 - Real.cos θ) • z.1 + Real.sin θ • z.2 = 0 := by rw [sub_smul, one_smul]; nth_rewrite 1 [e1]; abel
      have a2 : (1 - Real.cos θ) • z.2 - Real.sin θ • z.1 = 0 := by rw [sub_smul, one_smul]; nth_rewrite 1 [e2]; abel
      have a3 : (1 - Real.cos θ) • ((1 - Real.cos θ) • z.2 - Real.sin θ • z.1) + Real.sin θ • ((1 - Real.cos θ) • z.1 + Real.sin θ • z.2) = 0 := by rw [a1, a2]; simp
      rw [← a3, show (2 - 2 * Real.cos θ) = (1 - Real.cos θ) * (1 - Real.cos θ) + Real.sin θ * Real.sin θ by linear_combination -hsc]
      module
    have hne2 : (2 - 2 * Real.cos θ) ≠ 0 := fun h => hc (by linarith)
    exact Prod.ext ((smul_eq_zero.1 k1).resolve_left hne2) ((smul_eq_zero.1 k2).resolve_left hne2)
  rw [hz, finrank_bot] at hb
  have hS0 : S = ∅ := Finset.card_eq_zero.1 (by omega)
  rw [hS0, Finset.biUnion_empty] at hU
  rw [← hU] at hv
  exact absurd hv (Finset.notMem_empty v)

include hχ hm in
/-- the equivariance part for one vertex -/
theorem equiv_part {v : FUSS.FussVtx Q.B} (hv : v ∈ verts XX) :
    (∀ w : Q.G, R3EVEN.fuAct Q.cs w v ∈ verts XX ∧ ∀ b, ray χ m b (R3EVEN.fuAct Q.cs w v) = wL Q.cs w (ray χ m b v)) ∧
    R3EVEN.fuR χ m v ∈ verts XX ∧ R3EVEN.fuS χ m v ∈ verts XX ∧
    rotL Q.B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m false v) = ray χ m true v ∧
    rotL Q.B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m true (R3EVEN.fuR χ m v)) = ray χ m false v ∧
    cj (ray χ m false v) = ray χ m false ((R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m v)) ∧
    cj (ray χ m true v) = ray χ m true ((R3EVEN.fuR χ m)^[m * χ.order + 2 - m + 1] (R3EVEN.fuS χ m v)) := by
  have hho := hh_order Q hχ
  have hS := S_vert Q hχ hm hv
  have hR := R_vert Q hχ hm hv
  have hang : Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) = Real.pi * (((1 : ℤ)) : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2) := by rw [hho]; push_cast; ring
  have hle : m ≤ m * hh Q + 2 := (Nat.le_mul_of_pos_right m (hh_pos Q)).trans (by omega)
  refine ⟨fun w => ⟨W_vert Q hχ hm w hv, fun b => ray_W Q hχ w b v⟩, hR, hS, ?_, ?_, ?_, ?_⟩
  · rw [hang, ray_tt Q hχ]
  · rw [hang, ray_tt Q hχ, ray_R Q hχ hm false hv]
    have h := stp_add Q (m := m) 1 (1 + -2) (ray χ m false v)
    rw [← stp_add Q (m := m) 1 (-2)] at h
    exact h.trans (stp_zero Q _)
  · rw [← hho, (Rit Q hχ hm _ hS).2 false, ray_S Q hχ hm false hv, stp_add]
    have h := stp_full Q (m := m) (-1) (cj (ray χ m false v))
    rw [show (2 * (((m * hh Q : ℕ) : ℤ) + 2) * (-1)) = -2 * ((m * hh Q + 2 - m : ℕ) : ℤ) + (2 * bt false - 2 * (m : ℤ)) by
      push_cast [Nat.cast_sub hle, bt]; simp; ring] at h
    exact h.symm
  · rw [← hho, (Rit Q hχ hm _ hS).2 true, ray_S Q hχ hm true hv, stp_add]
    have h := stp_full Q (m := m) (-1) (cj (ray χ m true v))
    rw [show (2 * (((m * hh Q : ℕ) : ℤ) + 2) * (-1)) = -2 * ((m * hh Q + 2 - m + 1 : ℕ) : ℤ) + (2 * bt true - 2 * (m : ℤ)) by
      push_cast [Nat.cast_sub hle, bt]; simp; ring] at h
    exact h.symm

end Final2

theorem unitProof_FUSSRAY : UNIT_FUSSRAY := by
  intro B W _ _ M _ _ cs hirr χ m hm
  let Q := CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
  refine ⟨fun v hv => equiv_part Q (χ := χ) rfl hm hv, fun v hv b => ⟨ray_ne Q (χ := χ) rfl hm b hv, fun v' hv' b' c hc h => ray_inj Q (χ := χ) rfl hm hv hv' hc h⟩,
    fun t ht b => ?_, fun v hv => group_rel Q (χ := χ) rfl hm hv, fun Y H Λ hΛ => ?_, fun j h0 h1 t ht hT => ?_⟩
  · convert face_ind Q (χ := χ) rfl hm ht b
  · convert bound Q (χ := χ) rfl hm Y H (S := Λ) ?_
    convert hΛ
  · refine no_stable Q (χ := χ) rfl hm h0 h1 ht ?_
    convert hT

end FUSSRAY
