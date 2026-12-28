/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.LevelOneSteps
import Library.MilnorSteps.FanSigns

/-!
# Remark 9.3: the vectors `l_x` and the compatible places for n = 2

PRINTED TEXT. "For $t\in\Z$ let $e_t\in V$ be the vector with $z_1(e_t)=e^{\pi\ii t/h}$. We choose the coordinates such that $\omega_i$ is a positive multiple of $e_0$ for $i\in I_0$ and of $e_1$ for $i\in I_1$. Then $l_x$ is a positive multiple of $e_t$ for the place $x$ of time $t$, and places of the times $t<t'\le t+h+1$ are lifts of
compatible labels if and only if $t'-t$ is $1$ or $h+1$."

HAND PROOF. Let `k` and `j` be the nodes in `I_0` and `I_1`. The two fundamental weights have the same length, and the angle between them is `π/h`. So there is an `ℝ`-linear bijection `z_1 : V → ℂ` with `z_1(ω_k) = 1` and `z_1(ω_j) = e^(πi/h)`. Let `e_t = z_1⁻¹(e^(πit/h))`. The reflections `s_k` and `s_j` map `e_t` to `e_(2-t)` and `e_(-t)`,
so `γ = s_k s_j` maps `e_t` to `e_(t+2)`. A place of the time `t` has the node `k` for even `t` and `j` for odd `t`, and `l_x = γ^(t/2) ω_k` for even `t` and `l_x = γ^((t+1)/2) s_k ω_j` for odd `t`, so `l_x = e_t`. As `d_x = (1 - γ) l_x`, the number `⟨d_y, l_x⟩` for the times `t` of `y` and `t'` of `x` is a positive multiple of
`cos((t-t')π/h) - cos((t+2-t')π/h) = 2 sin(π/h) sin((t+1-t')π/h)`. It is `0` if and only if `h` divides `t' - t - 1`. For `1 ≤ t' - t ≤ h + 1 = D - 1` this says `t' - t = 1` or `t' - t = h + 1`. The times `t'` and `t` are in the range of the definition of compatibility, so the labels are compatible if and only if this number is `0`.

FIDELITY. `W` is any irreducible Coxeter group with two nodes, `h = χ.order ≥ 3`, `m = 1`. `IsPl χ x` says that `x = (t, i)` is a place, `lv χ x = l_x`, `Cp χ st 1 x y` says that the labels of `x` and `y` are compatible, `st` is `i ↦ i*`. `L` is the function `z_1` on `V`; it is a bijection, so `e t` is THE vector with `z_1(e_t) = e^(πit/h)`.
In these coordinates the positive multiples of the print are `1`: `ω_k = e_0`, `ω_j = e_1` and `l_x = e_t`. The coordinate of the print may differ by a positive factor; then the multiple is this factor or its inverse.

Reader verdict:
- `MilnorFibres.LevelOnePlaces.places`: WEAKER, Remark 9.3, n = 2: Only the vectors e_t and the compatible places. Missing: the criterion for m = 1, the positive real part of f, and Theorem 1.1 for m = 1, n <= 2.
The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.LevelOnePlaces
open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED FUSSPL VIII11M FUSSI2
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- **Remark 9.3, the places for `n = 2`.** Hand proof and fidelity: the head of the file. -/
theorem places (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (hB : Fintype.card B = 2) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    ∃ (k j : B) (L : (B →₀ ℝ) →ₗ[ℝ] ℂ) (e : ℤ → B →₀ ℝ), 3 ≤ χ.order ∧ (∀ i, i = k ∨ i = j) ∧ χ.colour k = false ∧ χ.colour j = true ∧
      -- `z_1 = L` is a bijection `V → ℂ`, and `e_t` is the vector with `z_1(e_t) = exp(π i t/h)`
      Function.Bijective L ∧ (∀ t : ℤ, L (e t) = Complex.exp (Real.pi * Complex.I * t / χ.order)) ∧
      -- `ω_i = e_0` for the node in `I_0` and `ω_i = e_1` for the node in `I_1`
      TWM.fundW M k = e 0 ∧ TWM.fundW M j = e 1 ∧
      -- `l_x = e_t` for the place `x` of time `t`
      (∀ x : ℤ × B, IsPl χ x → lv χ x = e x.1) ∧
      -- places of the times `t < t' ≤ t + h + 1` are lifts of compatible labels if and only if `t' - t` is `1` or `h + 1`
      ∀ x y : ℤ × B, IsPl χ x → IsPl χ y → x.1 < y.1 → y.1 ≤ x.1 + χ.order + 1 → (Cp χ st 1 x y ↔ y.1 - x.1 = 1 ∨ y.1 - x.1 = χ.order + 1) := by
  classical
  obtain ⟨k, j, ck, cj, hkj, hall, hMo, hh, p1, p2⟩ := FUSSI2.nodes cs hM hB χ
  obtain ⟨L, hL⟩ := LEVONE.L_ex (cs := cs) hkj hB hh
  obtain ⟨st', V, -, h1, -⟩ := FUSSPL.unitProof_FUSSPL B W M cs hM χ 1 le_rfl
  have hMk : M k j = χ.order := hMo.symm
  have pl' : ∀ x : ℤ × B, IsPl χ x → x = (x.1, nd k j x.1) := by
    rintro ⟨t, i⟩ hx
    unfold IsPl at hx
    unfold nd
    dsimp only at hx ⊢
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · rcases hall i with rfl | rfl
      · simp [h]
      · rw [cj, h] at hx; exact absurd hx (by decide)
    · rcases hall i with rfl | rfl
      · rw [ck, h] at hx; exact absurd hx (by decide)
      · simp [h]
  have hl' : ∀ t, lv χ (t, nd k j t) = ev M k j χ.order t := by
    intro t
    unfold lv Fw nd
    dsimp only
    rw [p1, p2, F16.Glue.geometricRepresentation_mul_apply]
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · rw [if_pos h, if_pos h, F16.Glue.geometricRepresentation_one_apply, ← ev_zero (M := M) (k := k) (j := j) hh, gam_ev cs hkj hall hMk hh]
      congr 1; omega
    · rw [if_neg (by omega), if_neg (by omega), ← ev_one (M := M) (k := k) (j := j) hh, (refl_ev cs hkj hall hMk hh _).1, gam_ev cs hkj hall hMk hh]
      congr 1; omega
  have hl : ∀ x : ℤ × B, IsPl χ x → lv χ x = ev M k j χ.order x.1 := fun x hx => by
    conv_lhs => rw [pl' x hx]
    exact hl' x.1
  have hd : ∀ x : ℤ × B, IsPl χ x → dv χ x = ev M k j χ.order x.1 - ev M k j χ.order (x.1 + 2) := fun x hx => by
    rw [(h1 _ hx).2.1.2.2, hl x hx, p1, p2]
    have := gam_ev cs hkj hall hMk hh 1 x.1
    rw [zpow_one] at this
    rw [this]; rfl
  obtain ⟨β, hβ, hform⟩ := form_ev cs hkj hall hMk hh
  have pair0 : ∀ x y : ℤ × B, IsPl χ x → IsPl χ y → (bk χ x y = 0 ↔ (χ.order : ℤ) ∣ x.1 + 1 - y.1) := fun x y hx hy => by
    have b0 : bk χ x y = 0 ↔ F16.CoxeterMatrix.geometricForm M (dv χ x) (lv χ y) = 0 := by
      show 2 * F16.CoxeterMatrix.geometricForm M (dv χ x) (lv χ y) = 0 ↔ _
      constructor
      · intro h; linarith
      · intro h; rw [h, mul_zero]
    generalize ht : x.1 = t at *
    generalize ht' : y.1 = t' at *
    rw [b0, hd x hx, hl y hy, ht, ht', map_sub, LinearMap.sub_apply, hform, hform, ← sin_dvd (by omega : 0 < χ.order)]
    have e : β * Real.cos (((t - t' : ℤ) : ℝ) * (Real.pi / χ.order)) - β * Real.cos (((t + 2 - t' : ℤ) : ℝ) * (Real.pi / χ.order)) =
        2 * β * Real.sin (Real.pi / χ.order) * Real.sin (((t + 1 - t' : ℤ) : ℝ) * (Real.pi / χ.order)) := by
      rw [show ((t - t' : ℤ) : ℝ) * (Real.pi / χ.order) = ((t + 1 - t' : ℤ) : ℝ) * (Real.pi / χ.order) - Real.pi / χ.order by push_cast; ring,
        show ((t + 2 - t' : ℤ) : ℝ) * (Real.pi / χ.order) = ((t + 1 - t' : ℤ) : ℝ) * (Real.pi / χ.order) + Real.pi / χ.order by push_cast; ring, Real.cos_sub, Real.cos_add]
      ring
    rw [e]
    have s0 := sψ (h := χ.order) hh
    constructor
    · intro h; exact (mul_eq_zero.1 h).resolve_left (by positivity)
    · intro h; rw [h, mul_zero]
  have hsin : 0 < Real.sin (Real.pi / χ.order) := sψ (h := χ.order) hh
  have im : ∀ θ : ℝ, (LEVONE.ex θ).im = Real.sin θ := fun θ => by unfold LEVONE.ex; exact Complex.exp_ofReal_mul_I_im θ
  have L0 : L (ev M k j χ.order 0) = 1 := by rw [hL]; simp [LEVONE.ex_zero]
  have L1 : L (ev M k j χ.order 1) = LEVONE.ex (Real.pi / χ.order) := by rw [hL]; simp
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, b, rfl⟩ := LEVONE.span_ev (cs := cs) hkj hB hh x
    rw [map_add, map_smul, map_smul, L0, L1] at hx
    have i1 := congrArg Complex.im hx
    simp [im] at i1
    have b0 : b = 0 := i1.resolve_right hsin.ne'
    rw [b0] at hx ⊢
    have i2 := congrArg Complex.re hx
    simp at i2
    rw [i2]; simp
  have hsur : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_finsupp_self, hB, Complex.finrank_real_complex])).1 hinj
  refine ⟨k, j, L, ev M k j χ.order, hh, hall, ck, cj, ⟨hinj, hsur⟩, fun t => ?_, (ev_zero hh).symm, (ev_one hh).symm, hl, fun x y hx hy h0 h2 => ?_⟩
  · rw [hL]; unfold LEVONE.ex; congr 1; push_cast; ring
  · obtain ⟨-, c1, cs1⟩ := PLZ5.compat_iff cs hM χ 1 le_rfl st hst y x hy hx
    have hL1 : Lp χ 1 = χ.order + 2 := by unfold Lp; push_cast; ring
    have r := c1 y x (SL_refl χ y) (SL_refl χ x) (by omega) (by rw [hL1]; omega)
    rw [← cs1, r, pair0 x y hx hy]
    constructor
    · rintro ⟨c, hc⟩
      have hp : (0 : ℤ) < χ.order := by omega
      have c0 : c < 1 := by by_contra hn; push Not at hn; nlinarith
      have c1 : -2 < c := by by_contra hn; push Not at hn; nlinarith
      rcases (by omega : c = 0 ∨ c = -1) with rfl | rfl
      · left; linarith
      · right; linarith
    · rintro (h | h)
      · exact ⟨0, by linarith⟩
      · exact ⟨-1, by linarith⟩
end MilnorFibres.LevelOnePlaces
end
#print axioms MilnorFibres.LevelOnePlaces.places
