/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.RemovableFinite
import Library.MilnorTools.FrameSymm

/-!
# Proposition A.13, first step: the linear model of the reflection group

HAND PROOF

Let `W` act linearly on a real space `R` with `dim R = dim V`, and let `F : V → R` be a homeomorphism with `F ∘ g = g ∘ F` for all `g ∈ W`. (In the proof of Proposition A.13, `R` is the real form of the linear space `U`, and `F` is the evaluation on `V`.)

1. An average over `W` gives a positive form `q` on `R` that is invariant (`form_ex`).
2. The fixed space of `s_j` in `R` is the image under `F` of the mirror `H_j`. The set `V ∖ H_j` is not connected, so the complement of the fixed space is not connected, and the fixed space has codimension one. So `s_j` is the reflection in a unit vector `n_j` (`refl_of`). The function `q(n_j, F(x))` has no zero on the open chamber `C`, so it has one sign there; choose `n_j` such that it is positive.
3. Let `i ≠ j` and `q(n_i, n_j) = -cos θ`, `0 < θ < π`. Put `β_k = (sin((k+1)θ) n_i + sin(kθ) n_j) / sin θ`. Then `β_0 = n_i`, `β_1 = s_i n_j` and `s_i s_j β_k = β_(k+2)`. So each `β_k` is an image of `n_i` or `n_j` under `W`, and `q(β_k, F(x))` has no zero for `x ∈ C`, since no root vanishes on `C` (`free`). So it has one sign on `C`,
and by continuity a weak sign on the closed chamber. At a point of the closed chamber that is on the wall `H_i` only, and at one that is on the wall `H_j` only, this gives `sin((k+1)θ) sin(kθ) ≥ 0`.
4. Let `N` be the order of `s_i s_j`. From `(s_i s_j)^N = 1` and `β_(2N) = β_0` it follows that `sin(Nθ) = 0`. If `sin(kθ) = 0` with `1 ≤ k < N`, then `(s_i s_j)^k` fixes `n_i` and `n_j`; it is an isometry of finite order that is the identity on the span and on the orthogonal space, so it is `1`, against `k < N`. By step 3 the numbers `sin(kθ)`, `0 < k < N`, are positive, so `Nθ = π` (`angle`). So `q(n_i, n_j) = -cos(π/N) = <α_i, α_j>`.
5. The linear map `L : V → R`, `α_j ↦ n_j`, is an isometry onto `R` and commutes with each `s_j`, so with `W`.
6. Let `F(u) = L(v)`. If `u ∈ C`, then `<α_j, v> = q(n_j, F(u)) > 0` for all `j`, so `v ∈ C`. If `v ∈ C`, then the continuous function `x ↦ <α_j, F⁻¹(L(x))>` has no zero on `C`: a zero gives `s_j x = x`. It is positive at a point `x` with `L(x) = F(u₁)`, `u₁ ∈ C`, and `C` is connected. So `u ∈ C`. Hence `L(C) = F(C)`.

FIDELITY STATEMENT

`linear_model`: for a finite Coxeter group with its geometric representation on `V`, a linear action `T` of `W` on a real space `R` of the dimension of `V`, and a homeomorphism `F` of `V` onto `R` that commutes with the two actions, there is a linear isomorphism `L` of `V` onto `R` that commutes with the actions, and for `F(u) = L(v)` the point `v` is in the open chamber exactly when `u` is.
This is the sentence of the printed proof "On it the s_j are reflections, their fixed spaces being homeomorphic to R^(n-1), and bound the image chamber. For an invariant metric its angles are π/ord(s_i s_j), so matching inward unit normals gives a W-isometry onto V."
Difference: the print gets the codimension from the dimension of the fixed space, the module from the disconnected complement. No irreducibility is assumed. No theorem is cited.
-/

namespace MilnorFibres.LinearModel
set_option linter.all false
open Topology Filter
open F1 F16 F18

section Form
variable {W R : Type} [Group W] [Finite W] [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

/-- an invariant positive form -/
theorem form_ex (T : W → R →ₗ[ℝ] R) (Tm : ∀ g h x, T (g * h) x = T g (T h x)) (T1 : ∀ x, T 1 x = x) :
    ∃ q : R →ₗ[ℝ] R →ₗ[ℝ] ℝ, (∀ x y, q x y = q y x) ∧ (∀ x, x ≠ 0 → 0 < q x x) ∧ ∀ g x y, q (T g x) (T g y) = q x y := by
  classical
  have := Fintype.ofFinite W
  let b := Module.finBasis ℝ R
  let q : R →ₗ[ℝ] R →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => ∑ g : W, ∑ i, b.repr (T g x) i * b.repr (T g y) i)
    (fun x x' y => by simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun x y y' => by simp only [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm])
  have hq : ∀ x y, q x y = ∑ g : W, ∑ i, b.repr (T g x) i * b.repr (T g y) i := fun x y => rfl
  refine ⟨q, fun x y => ?_, fun x hx => ?_, fun g x y => ?_⟩
  · rw [hq, hq]; exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [hq]
    have h1 : ∀ g : W, 0 ≤ ∑ i, b.repr (T g x) i * b.repr (T g x) i := fun g => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun g _ => h1 g) (Finset.mem_univ (1 : W)))
    rw [T1]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => hx ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h.symm
    exact b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => mul_self_eq_zero.1 (h2 i (Finset.mem_univ i)))
  · rw [hq, hq]
    simp only [← Tm]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => rfl

/-- an isometric linear map whose fixed space has a disconnected complement is the reflection in one vector -/
theorem refl_of (q : R →ₗ[ℝ] R →ₗ[ℝ] ℝ) (qs : ∀ x y, q x y = q y x) (qp : ∀ x, x ≠ 0 → 0 < q x x) (S : R →ₗ[ℝ] R) (hS : ∀ x y, q (S x) (S y) = q x y)
    (h2 : ∀ x, S (S x) = x) (hd : ¬ IsConnected {x | S x ≠ x}) (hn : ∃ x, S x ≠ x) : ∃ v, q v v = 1 ∧ ∀ y, S y = y - (2 * q v y) • v := by
  let F : Submodule ℝ R := LinearMap.ker (S - LinearMap.id)
  have hF : ∀ x, x ∈ F ↔ S x = x := fun x => by simp [F, sub_eq_zero]
  have hc : (Fᶜ : Set R) = {x | S x ≠ x} := by ext x; exact not_congr (hF x)
  have h3 : ¬ 1 < Module.rank ℝ (R ⧸ F) := fun h => hd (hc ▸ isConnected_compl_of_one_lt_codim h)
  obtain ⟨y₀, hy⟩ := hn
  have h4 : F.mkQ y₀ ≠ 0 := fun h => hy ((hF _).1 ((Submodule.Quotient.mk_eq_zero F).1 h))
  have h5 : Module.finrank ℝ (R ⧸ F) = 1 := by
    have : Nontrivial (R ⧸ F) := ⟨⟨_, 0, h4⟩⟩
    have h6 : 0 < Module.finrank ℝ (R ⧸ F) := Module.finrank_pos
    have h7 : Module.finrank ℝ (R ⧸ F) ≤ 1 := by
      have := not_lt.1 h3
      rw [← Module.finrank_eq_rank] at this
      exact_mod_cast this
    omega
  have h6 : ∀ y, ∃ c : ℝ, S y = y - c • (y₀ - S y₀) := fun y => by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h5 h4 (F.mkQ y)
    have : y - c • y₀ ∈ F := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
      exact sub_eq_zero.2 hc.symm
    have := (hF _).1 this
    rw [map_sub, map_smul] at this
    exact ⟨c, by rw [smul_sub, show S y = (S y - c • S y₀) + c • S y₀ by abel, this]; abel⟩
  set v := y₀ - S y₀ with hv
  have v0 : v ≠ 0 := fun h => hy (sub_eq_zero.1 h).symm
  have Sv : S v = -v := by rw [hv, map_sub, h2]; abel
  have qv := qp v v0
  have h7 : ∀ y, S y = y - (2 * q v y / q v v) • v := fun y => by
    obtain ⟨c, hc⟩ := h6 y
    have h8 := hS v y
    rw [Sv, hc, map_neg, LinearMap.neg_apply, map_sub, map_smul, smul_eq_mul] at h8
    rw [hc]; congr 2
    rw [eq_div_iff qv.ne']; linarith
  have sq : √(q v v) * √(q v v) = q v v := Real.mul_self_sqrt qv.le
  have s0 : √(q v v) ≠ 0 := (Real.sqrt_pos.2 qv).ne'
  refine ⟨(√(q v v))⁻¹ • v, ?_, fun y => ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, sq, inv_mul_cancel₀ qv.ne']
  · rw [h7, smul_smul]; congr 2
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [show 2 * ((√(q v v))⁻¹ * q v y) * (√(q v v))⁻¹ = 2 * q v y * (√(q v v) * √(q v v))⁻¹ by rw [mul_inv]; ring, sq]; rfl
end Form

/-- the angle of two neighbouring walls -/
theorem angle {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) {m : ℕ} (hm : 2 ≤ m) (hz : Real.sin (m * θ) = 0) (hn : ∀ k : ℕ, 1 ≤ k → k < m → Real.sin (k * θ) ≠ 0)
    (hs : ∀ k : ℕ, 0 ≤ Real.sin ((k + 1 : ℕ) * θ) * Real.sin (k * θ)) : m * θ = Real.pi := by
  have key : ∀ k : ℕ, 1 ≤ k → k < m → 0 < Real.sin (k * θ) ∧ k * θ < Real.pi := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [Nat.cast_one, one_mul]; exact ⟨Real.sin_pos_of_pos_of_lt_pi h0 h1, h1⟩
    | succ k hk ih =>
      intro hk'
      obtain ⟨i1, i2⟩ := ih (by omega)
      have h3 : 0 < Real.sin ((k + 1 : ℕ) * θ) := lt_of_le_of_ne (nonneg_of_mul_nonneg_left (hs k) i1) (hn _ (by omega) hk').symm
      refine ⟨h3, ?_⟩
      by_contra h
      have h4 : ((k + 1 : ℕ) : ℝ) * θ = k * θ + θ := by push_cast; ring
      have h5 : Real.sin ((k + 1 : ℕ) * θ) ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := ((k + 1 : ℕ) : ℝ) * θ - Real.pi) (by linarith) (by rw [h4]; linarith)
        rw [Real.sin_sub_pi] at this; linarith
      linarith
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨-, i2⟩ := key j (by omega) (by omega)
  have h4 : ((j + 1 : ℕ) : ℝ) * θ = j * θ + θ := by push_cast; ring
  have h5 : 0 < ((j + 1 : ℕ) : ℝ) * θ := by positivity
  rw [Real.sin_eq_zero_iff] at hz
  obtain ⟨n, hn'⟩ := hz
  have hp := Real.pi_pos
  have n1 : 0 < n := by
    have : (0 : ℝ) < n := by by_contra h; push Not at h; nlinarith
    exact_mod_cast this
  have n2 : n < 2 := by
    have : (n : ℝ) < 2 := by by_contra h; push Not at h; nlinarith
    exact_mod_cast this
  have : n = 1 := by omega
  rw [← hn', this]; simp

section Cox
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

theorem form_sum (u v : B →₀ ℝ) : bf u v = ∑ i, u i * bf (simpleRoot i) v := by
  conv_lhs => rw [LINEZ.sum_simple u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

include cs in
theorem pts (c : B → ℝ) : ∃ v : B →₀ ℝ, ∀ j, bf (simpleRoot j) v = c j := by
  let A : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun j => bf (simpleRoot j)
  have hi : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra h
    have h1 := F16.Glue.geometricForm_pos cs v h
    rw [form_sum] at h1
    refine absurd (Finset.sum_eq_zero fun i _ => ?_) h1.ne'
    rw [show bf (simpleRoot i) v = 0 from congrFun hv i, mul_zero]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) (by simp)).1 hi
  obtain ⟨v, hv⟩ := hs c
  exact ⟨v, fun j => congrFun hv j⟩

/-- no root is zero at a point of the chamber -/
theorem free {v : B →₀ ℝ} (hv : ∀ j, 0 < bf (simpleRoot j) v) (g : W) (l : B) : bf (σ g (simpleRoot l)) v ≠ 0 := by
  have hr : σ g (simpleRoot l) ∈ roots cs := ⟨g, l, rfl⟩
  have pos : ∀ u : B →₀ ℝ, u ≠ 0 → (∀ i, 0 ≤ u i) → 0 < bf u v := fun u hu h => by
    rw [form_sum]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_nonneg (h i) (hv i).le) fun h1 => hu ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (h i) (hv i).le).1 h1.symm
    exact Finsupp.ext fun i => (mul_eq_zero.1 (h2 i (Finset.mem_univ i))).resolve_right (hv i).ne'
  have h0 := LINEZ.root_ne cs hr
  rcases (F8.root_nonneg_or_nonpos cs _ hr).1 with h | h
  · exact (pos _ h0 h).ne'
  · have := pos (-σ g (simpleRoot l)) (neg_ne_zero.2 h0) fun i => by have := h i; simpa using this
    rw [map_neg, LinearMap.neg_apply] at this
    linarith

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

/-- **THE LINEAR MODEL.** Let `W` act linearly on a real space of the dimension of `V`, and let a homeomorphism from `V` onto this space commute with `W`. Then there is a linear isomorphism of `V` onto it that commutes with `W`
and has the same image of the open chamber. -/
theorem linear_model (hd : Module.finrank ℝ R = Fintype.card B) (T : W → R →ₗ[ℝ] R) (Tm : ∀ g h x, T (g * h) x = T g (T h x)) (T1 : ∀ x, T 1 x = x)
    (F : (B → ℝ) ≃ₜ R) (hF : ∀ g (v : B →₀ ℝ), F ⇑(σ g v) = T g (F ⇑v)) :
    ∃ L : (B →₀ ℝ) ≃ₗ[ℝ] R, (∀ g v, L (σ g v) = T g (L v)) ∧ ∀ v u : B →₀ ℝ, F ⇑u = L v → ((∀ j, 0 < bf (simpleRoot j) v) ↔ ∀ j, 0 < bf (simpleRoot j) u) := by
  classical
  obtain ⟨q, qs, qp, qi⟩ := form_ex T Tm T1
  -- continuous functions on `V`
  let e : (B →₀ ℝ) ≃ₗ[ℝ] (B → ℝ) := Finsupp.linearEquivFunOnFinite ℝ ℝ B
  have he : ∀ v : B →₀ ℝ, e v = ⇑v := fun v => rfl
  let lf : B → (B → ℝ) →ₗ[ℝ] ℝ := fun j => bf (simpleRoot j) ∘ₗ e.symm.toLinearMap
  have lfe : ∀ j v, lf j (e v) = bf (simpleRoot j) v := fun j v => by simp [lf]
  have lfc : ∀ j, Continuous (lf j) := fun j => LinearMap.continuous_of_finiteDimensional _
  let C : Set (B → ℝ) := {x | ∀ j, 0 < lf j x}
  have hCc : Convex ℝ C := fun x hx y hy a b ha hb hab j => by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_add] at hab; rw [← h, hab, zero_mul, one_mul, zero_add]; exact hy j
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hx j)) (mul_nonneg hb (hy j).le)
  obtain ⟨v₁, hv₁⟩ := pts cs fun _ => 1
  have h1C : e v₁ ∈ C := fun j => by rw [lfe, hv₁]; exact one_pos
  -- a continuous function without zeros on `C` has one sign
  have sgn : ∀ φ : (B → ℝ) → ℝ, Continuous φ → (∀ x ∈ C, φ x ≠ 0) → (∀ x ∈ C, 0 < φ x) ∨ ∀ x ∈ C, φ x < 0 := fun φ hφ h0 => by
    by_contra h
    push Not at h
    obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := h
    obtain ⟨z, hz, h3⟩ := hCc.isPreconnected.intermediate_value hx hy hφ.continuousOn ⟨h1, h2⟩
    exact h0 z hz h3
  have clo : ∀ φ : (B → ℝ) → ℝ, Continuous φ → (∀ x ∈ C, 0 < φ x) → ∀ x, (∀ j, 0 ≤ lf j x) → 0 ≤ φ x := fun φ hφ h0 x hx => by
    have h1 : Tendsto (fun t : ℝ => φ (x + t • e v₁)) (𝓝[>] 0) (𝓝 (φ x)) := by
      have : Continuous fun t : ℝ => φ (x + t • e v₁) := by fun_prop
      have := this.tendsto 0; rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine (h0 _ fun j => ?_).le
    rw [map_add, map_smul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hx j) (mul_pos ht (h1C j))
  -- the generators are reflections
  have fx : ∀ g (v : B →₀ ℝ), T g (F (e v)) = F (e v) ↔ σ g v = v := fun g v => by
    rw [he, ← hF]; constructor
    · intro h; exact e.injective (F.injective h)
    · intro h; rw [h]
  have sfix : ∀ j (v : B →₀ ℝ), σ (cs.simple j) v = v ↔ bf (simpleRoot j) v = 0 := fun j v => by
    rw [F16.Glue.geometricRepresentation_simple_apply, sub_eq_self, smul_eq_zero, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · norm_num at h
      · exact h
      · exact absurd h (Finsupp.single_ne_zero.2 one_ne_zero)
    · exact fun h => Or.inl (Or.inr h)
  have hr : ∀ j, ∃ v, q v v = 1 ∧ ∀ y, T (cs.simple j) y = y - (2 * q v y) • v := fun j => by
    refine refl_of q qs qp _ (qi _) (fun x => by rw [← Tm, cs.simple_mul_simple_self, T1]) (fun hc => ?_) ⟨F (e v₁), fun h => ?_⟩
    · have h1 : F.symm '' {x | T (cs.simple j) x ≠ x} = {x | lf j x ≠ 0} := by
        ext x
        obtain ⟨v, rfl⟩ := e.surjective x
        constructor
        · rintro ⟨y, hy, h⟩
          have : y = F (e v) := by rw [← h, Homeomorph.apply_symm_apply]
          rw [this] at hy
          show lf j _ ≠ 0; rw [lfe]
          exact fun h => hy ((fx _ _).2 ((sfix j v).2 h))
        · intro h
          refine ⟨F (e v), fun h' => h ?_, F.symm_apply_apply _⟩
          show lf j _ = 0; rw [lfe]
          exact (sfix j v).1 ((fx _ _).1 h')
      have h2 : IsPreconnected {x | lf j x ≠ 0} := h1 ▸ (hc.isPreconnected.image _ F.symm.continuous.continuousOn)
      have a1 : lf j (e v₁) = 1 := by rw [lfe, hv₁]
      have a2 : lf j (-e v₁) = -1 := by rw [map_neg, a1]
      obtain ⟨z, hz, h3⟩ := h2.intermediate_value (show -e v₁ ∈ _ by show _ ≠ _; rw [a2]; norm_num) (show e v₁ ∈ _ by show _ ≠ _; rw [a1]; norm_num) (lfc j).continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ by rw [a1, a2]; norm_num)
      exact hz h3
    · have := (sfix j v₁).1 ((fx _ _).1 h)
      rw [hv₁] at this; exact one_ne_zero this
  -- the sign
  have hn : ∀ j, ∃ v, q v v = 1 ∧ (∀ y, T (cs.simple j) y = y - (2 * q v y) • v) ∧ ∀ x ∈ C, 0 < q v (F x) := fun j => by
    obtain ⟨v, h1, h2⟩ := hr j
    have qc : Continuous fun x => q v (F x) := (LinearMap.continuous_of_finiteDimensional (q v)).comp F.continuous
    rcases sgn _ qc (fun x hx h => by
        obtain ⟨u, rfl⟩ := e.surjective x
        have h3 := (sfix j u).1 ((fx _ _).1 (by rw [h2, h]; simp))
        have := hx j; rw [lfe, h3] at this; exact lt_irrefl _ this) with h | h
    · exact ⟨v, h1, h2, h⟩
    · refine ⟨-v, by simpa using h1, fun y => by rw [h2]; simp, fun x hx => ?_⟩
      have := h x hx; rw [map_neg, LinearMap.neg_apply]; linarith
  choose n n1 n2 n3 using hn
  have qc : ∀ u, Continuous fun x => q u (F x) := fun u => (LinearMap.continuous_of_finiteDimensional (q u)).comp F.continuous
  have nz : ∀ g l, ∀ x ∈ C, q (T g (n l)) (F x) ≠ 0 := fun g l x hx h => by
    obtain ⟨v, rfl⟩ := e.surjective x
    have h1 : q (n l) (F (e (σ g⁻¹ v))) = 0 := by
      rw [he, hF, ← qi g, ← Tm, mul_inv_cancel, T1]; exact h
    have h2 := (sfix l _).1 ((fx (cs.simple l) (σ g⁻¹ v)).1 (by rw [n2, h1]; simp))
    refine free cs (v := v) (fun j => by have := hx j; rwa [lfe] at this) g l ?_
    rw [← F16.Glue.geometricForm_geometricRepresentation cs g⁻¹, F16.Glue.geometricRepresentation_inv_apply_apply]; exact h2
  -- the angles
  have ang : ∀ i j, q (n i) (n j) = bf (simpleRoot i) (simpleRoot j) := fun i j => by
    by_cases hij : i = j
    · subst hij; rw [n1, F16.Glue.geometricForm_simpleRoot_self]
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
    set a := n i with ha
    set b := n j with hb
    have qba : q b a = q a b := qs _ _
    have ne : ∀ ε : ℝ, ε * ε = 1 → a ≠ ε • b := fun ε hε h => by
      have h1 : ∀ v : B →₀ ℝ, σ (cs.simple i) v = σ (cs.simple j) v := fun v => by
        refine e.injective (F.injective ?_)
        rw [he, he, hF, hF, n2, n2, ← ha, ← hb, h]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul]
        rw [show 2 * (ε * q b (F ⇑v)) * ε = (ε * ε) * (2 * q b (F ⇑v)) by ring, hε, one_mul]
      have h2 := congrArg (fun v : B →₀ ℝ => v i) (h1 (simpleRoot i))
      rw [F16.Glue.geometricRepresentation_simple_simpleRoot, F16.Glue.geometricRepresentation_simple_apply] at h2
      simp [simpleRoot, Finsupp.single_apply, Ne.symm hij] at h2
      norm_num at h2
    have c1 : q a b < 1 := by
      have := qp (a - b) (sub_ne_zero.2 (by simpa using ne 1 (by norm_num)))
      simp only [map_sub, LinearMap.sub_apply, n1, qba, ← ha, ← hb] at this
      rw [ha, hb, n1, n1] at this; rw [ha, hb]; linarith
    have c2 : -1 < q a b := by
      have := qp (a + b) (fun h => ne (-1) (by norm_num) (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h))
      simp only [map_add, LinearMap.add_apply, qba] at this
      rw [ha, hb, n1, n1] at this; rw [ha, hb]; linarith
    set θ := Real.arccos (-q a b) with hθ
    have cs1 : q a b = -Real.cos θ := by rw [hθ, Real.cos_arccos (by linarith) (by linarith), neg_neg]
    have t0 : 0 < θ := Real.arccos_pos.2 (by linarith)
    have t1 : θ < Real.pi := by rw [hθ]; exact lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by have := Real.arccos_eq_pi.1 h; linarith
    have sp := Real.sin_pos_of_pos_of_lt_pi t0 t1
    let S : ℕ → R := fun k => Real.sin ((k + 1 : ℕ) * θ) • a + Real.sin (k * θ) • b
    have Ta : ∀ x y : ℝ, T (cs.simple i) (x • a + y • b) = (2 * Real.cos θ * y - x) • a + y • b := fun x y => by
      rw [n2, ← ha, map_add, map_smul, map_smul, cs1, ha, n1, ← ha, smul_eq_mul, smul_eq_mul]; module
    have Tb : ∀ x y : ℝ, T (cs.simple j) (x • a + y • b) = x • a + (2 * Real.cos θ * x - y) • b := fun x y => by
      rw [n2, ← hb, map_add, map_smul, map_smul, qba, cs1, hb, n1, ← hb, smul_eq_mul, smul_eq_mul]; module
    have sr : ∀ x : ℝ, 2 * Real.cos θ * Real.sin (x + θ) - Real.sin x = Real.sin (x + 2 * θ) := fun x => by
      rw [show x + 2 * θ = (x + θ) + θ by ring]
      conv_lhs => rw [show Real.sin x = Real.sin ((x + θ) - θ) by ring_nf]
      rw [Real.sin_sub, Real.sin_add (x + θ) θ]; ring
    have Sr : ∀ k, T (cs.simple i * cs.simple j) (S k) = S (k + 2) := fun k => by
      rw [Tm]; show T _ (T _ (_ • a + _ • b)) = _ • a + _ • b
      rw [Tb, show 2 * Real.cos θ * Real.sin ((k + 1 : ℕ) * θ) - Real.sin (k * θ) = Real.sin ((k + 2 : ℕ) * θ) by
        have := sr (k * θ); push_cast; rw [show ((k : ℝ) + 1) * θ = k * θ + θ by ring, this]; ring_nf, Ta,
        show 2 * Real.cos θ * Real.sin ((k + 2 : ℕ) * θ) - Real.sin ((k + 1 : ℕ) * θ) = Real.sin ((k + 2 + 1 : ℕ) * θ) by
        have := sr ((k + 1) * θ); push_cast; rw [show ((k : ℝ) + 2) * θ = (k + 1) * θ + θ by ring, this]; ring_nf]
    have im : ∀ k, (∃ g l, S k = Real.sin θ • T g (n l)) ∧ ∃ g l, S (k + 1) = Real.sin θ • T g (n l) := fun k => by
      induction k with
      | zero =>
        refine ⟨⟨1, i, ?_⟩, cs.simple i, j, ?_⟩
        · rw [T1]; simp [S]; rfl
        · have h := Ta 0 1
          rw [zero_smul, zero_add, one_smul] at h
          rw [← hb, h, smul_add, smul_smul]
          show Real.sin ((0 + 1 + 1 : ℕ) * θ) • a + Real.sin ((0 + 1 : ℕ) * θ) • b = _
          have := sr 0
          simp only [zero_add, Real.sin_zero, sub_zero] at this
          rw [show (((0 + 1 + 1 : ℕ) : ℝ)) * θ = 2 * θ by push_cast; ring, ← this, show (((0 + 1 : ℕ) : ℝ)) * θ = θ by push_cast; ring]
          congr 2; ring
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        obtain ⟨g, l, h⟩ := ih.1
        exact ⟨cs.simple i * cs.simple j * g, l, by rw [← Sr, h, map_smul, Tm (cs.simple i * cs.simple j) g]⟩
    have hs : ∀ k : ℕ, 0 ≤ Real.sin ((k + 1 : ℕ) * θ) * Real.sin (k * θ) := fun k => by
      obtain ⟨g, l, h⟩ := (im k).1
      have h0 : ∀ x ∈ C, q (S k) (F x) ≠ 0 := fun x hx => by
        rw [h, map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_ne_zero sp.ne' (nz g l x hx)
      have hSk : ∀ y, q (S k) y = Real.sin ((k + 1 : ℕ) * θ) * q a y + Real.sin (k * θ) * q b y := fun y => by simp [S]
      -- points on the two walls
      have wall : ∀ p r : B, p ≠ r → ∃ x, (∀ l, 0 ≤ lf l x) ∧ q (n p) (F x) = 0 ∧ 0 < q (n r) (F x) := fun p r hpr => by
        obtain ⟨v, hv⟩ := pts cs fun l => if l = p then 0 else 1
        have hv0 : ∀ l, 0 ≤ lf l (e v) := fun l => by rw [lfe, hv]; split_ifs <;> norm_num
        have h3 : ∀ l, bf (simpleRoot l) v = 0 ↔ q (n l) (F (e v)) = 0 := fun l => by
          rw [← sfix, ← fx, n2, sub_eq_self, smul_eq_zero, mul_eq_zero]
          constructor
          · rintro ((h | h) | h)
            · norm_num at h
            · exact h
            · exfalso; have := n1 l; rw [h] at this; simp at this
          · exact fun h => Or.inl (Or.inr h)
        refine ⟨e v, hv0, (h3 p).1 (by rw [hv]; simp), lt_of_le_of_ne (clo _ (qc _) (n3 r) _ hv0) fun h => ?_⟩
        have := (h3 r).2 h.symm
        rw [hv, if_neg hpr.symm] at this; exact one_ne_zero this
      obtain ⟨x, hx, x1, x2⟩ := wall i j hij
      obtain ⟨y, hy, y1, y2⟩ := wall j i (Ne.symm hij)
      have ex : q (S k) (F x) = Real.sin (k * θ) * q b (F x) := by rw [hSk, ha, x1, mul_zero, zero_add]
      have ey : q (S k) (F y) = Real.sin ((k + 1 : ℕ) * θ) * q a (F y) := by rw [hSk, hb, y1, mul_zero, add_zero]
      rcases sgn _ (qc (S k)) h0 with h | h
      · have k1 := clo _ (qc (S k)) h x hx
        have k2 := clo _ (qc (S k)) h y hy
        rw [ex] at k1; rw [ey] at k2
        exact mul_nonneg (nonneg_of_mul_nonneg_left k2 y2) (nonneg_of_mul_nonneg_left k1 x2)
      · have hc' : Continuous fun x => -q (S k) (F x) := (qc (S k)).neg
        have k1 := clo _ hc' (fun x hx => neg_pos.2 (h x hx)) x hx
        have k2 := clo _ hc' (fun x hx => neg_pos.2 (h x hx)) y hy
        rw [ex, ← neg_mul] at k1; rw [ey, ← neg_mul] at k2
        have := mul_nonneg (nonneg_of_mul_nonneg_left k2 y2) (nonneg_of_mul_nonneg_left k1 x2)
        rwa [neg_mul_neg] at this
    -- the powers of the product
    have pw : ∀ k : ℕ, T ((cs.simple i * cs.simple j) ^ k) a = (Real.sin θ)⁻¹ • S (2 * k) ∧ T ((cs.simple i * cs.simple j) ^ k) (T (cs.simple i) b) = (Real.sin θ)⁻¹ • S (2 * k + 1) := fun k => by
      induction k with
      | zero =>
        refine ⟨?_, ?_⟩
        · rw [pow_zero, T1]; simp [S, smul_smul, inv_mul_cancel₀ sp.ne']
        · rw [pow_zero, T1]
          have h := Ta 0 1
          rw [zero_smul, zero_add, one_smul] at h
          rw [h]
          show _ = _ • (Real.sin ((2 * 0 + 1 + 1 : ℕ) * θ) • a + Real.sin ((2 * 0 + 1 : ℕ) * θ) • b)
          have := sr 0
          simp only [zero_add, Real.sin_zero, sub_zero] at this
          rw [show (((2 * 0 + 1 + 1 : ℕ) : ℝ)) * θ = 2 * θ by push_cast; ring, ← this, show (((2 * 0 + 1 : ℕ) : ℝ)) * θ = θ by push_cast; ring, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ sp.ne', one_smul]
          congr 2; field_simp; ring
      | succ k ih =>
        rw [pow_succ', Tm (cs.simple i * cs.simple j) _ a, Tm (cs.simple i * cs.simple j) _ (T (cs.simple i) b), ih.1, ih.2, map_smul, map_smul, Sr, Sr]
        exact ⟨rfl, rfl⟩
    have oq := F16.Glue.orderOf_simple_mul_simple cs i j
    have m0 : M i j ≠ 0 := by
      rw [← oq]; exact (orderOf_pos _).ne'
    have m1 : M i j ≠ 1 := fun h => hij ((M.off_diagonal i j).mt (not_not.2 h) |> not_not.1)
    have tr : ∀ x : ℝ, Real.sin (2 * x + θ) = Real.sin (2 * x) * Real.cos θ + (1 - 2 * Real.sin x ^ 2) * Real.sin θ := fun x => by
      rw [Real.sin_add, Real.cos_two_mul, Real.cos_sq']; ring
    have li : ∀ x y : ℝ, x • a + y • b = 0 → x = 0 ∧ y = 0 := fun x y h => by
      have h1 := congrArg (q a) h
      have h2 := congrArg (q b) h
      simp only [map_add, map_smul, smul_eq_mul, map_zero, qba] at h1 h2
      rw [ha, n1, ← ha] at h1; rw [hb, n1, ← hb] at h2
      have h3 : 0 < 1 - q a b ^ 2 := by nlinarith
      have h4 : y * (1 - q a b ^ 2) = 0 := by linear_combination h2 - q a b * h1
      have h5 := (mul_eq_zero.1 h4).resolve_right h3.ne'
      rw [h5] at h1; exact ⟨by linarith, h5⟩
    have hz : Real.sin (M i j * θ) = 0 := by
      have h1 := (pw (M i j)).1
      rw [show (cs.simple i * cs.simple j) ^ M i j = 1 by rw [← oq, pow_orderOf_eq_one], T1] at h1
      have h2 : S (2 * M i j) = Real.sin θ • a := by rw [h1, smul_smul, mul_inv_cancel₀ sp.ne', one_smul]
      obtain ⟨k1, k2⟩ := li (Real.sin ((2 * M i j + 1 : ℕ) * θ) - Real.sin θ) (Real.sin ((2 * M i j : ℕ) * θ)) (by
        rw [sub_smul, ← h2]; show _ • a - (_ • a + _ • b) + _ • b = 0; abel)
      have k3 := tr (M i j * θ)
      rw [show 2 * ((M i j : ℝ) * θ) + θ = (2 * M i j + 1 : ℕ) * θ by push_cast; ring, show 2 * ((M i j : ℝ) * θ) = (2 * M i j : ℕ) * θ by push_cast; ring, k2] at k3
      have k4 : Real.sin (M i j * θ) ^ 2 * Real.sin θ = 0 := by linear_combination (-1 / 2) * k1 + (1 / 2) * k3
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 k4).resolve_right sp.ne')
    have hne : ∀ k : ℕ, 1 ≤ k → k < M i j → Real.sin (k * θ) ≠ 0 := fun k hk hk' h => by
      have s2 : Real.sin (2 * (k * θ)) = 0 := by rw [Real.sin_two_mul, h]; ring
      have s3 : Real.sin (2 * (k * θ) + θ) = Real.sin θ := by rw [tr, s2, h]; ring
      have s4 : Real.sin (2 * (k * θ) + 2 * θ) = 2 * Real.cos θ * Real.sin θ := by rw [← sr, s2, s3]; ring
      obtain ⟨p1, p2⟩ := pw k
      set g := (cs.simple i * cs.simple j) ^ k with hg
      have f1 : T g a = a := by
        rw [p1]; show _ • (_ • a + _ • b) = a
        rw [show ((2 * k + 1 : ℕ) : ℝ) * θ = 2 * (k * θ) + θ by push_cast; ring, show ((2 * k : ℕ) : ℝ) * θ = 2 * (k * θ) by push_cast; ring, s2, s3, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ sp.ne', one_smul]
      have f2 : T g b = b := by
        have h1 := Ta 0 1
        rw [zero_smul, zero_add, one_smul] at h1
        rw [h1, map_add, map_smul, f1] at p2
        have h2 : (Real.sin θ)⁻¹ • S (2 * k + 1) = (2 * Real.cos θ * 1 - 0) • a + b := by
          show _ • (_ • a + _ • b) = _
          rw [show ((2 * k + 1 + 1 : ℕ) : ℝ) * θ = 2 * (k * θ) + 2 * θ by push_cast; ring, show ((2 * k + 1 : ℕ) : ℝ) * θ = 2 * (k * θ) + θ by push_cast; ring, s3, s4, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ sp.ne', one_smul]
          congr 2; field_simp; ring
        rw [h2] at p2; exact add_left_cancel p2
      have all : ∀ x, T g x = x := fun x => by
        set d := T g x - x with hd'
        have d1 : ∀ u, T g u = u → q u d = 0 := fun u hu => by
          rw [hd', map_sub]; nth_rw 1 [← hu]; rw [qi, sub_self]
        have d2 : T (cs.simple i) d = d := by rw [n2, d1 _ f1]; simp
        have d3 : T (cs.simple j) d = d := by rw [n2, d1 _ f2]; simp
        have d4 : T g d = d := by
          have : ∀ N : ℕ, T ((cs.simple i * cs.simple j) ^ N) d = d := fun N => by
            induction N with
            | zero => rw [pow_zero, T1]
            | succ N ih => rw [pow_succ, Tm, Tm, d3, d2, ih]
          exact this k
        have d5 : ∀ N : ℕ, T (g ^ N) x = x + (N : ℝ) • d := fun N => by
          induction N with
          | zero => rw [pow_zero, T1]; simp
          | succ N ih => rw [pow_succ', Tm, ih, map_add, map_smul, d4, show T g x = x + d by rw [hd']; abel]; push_cast; module
        have d6 := d5 (orderOf g)
        rw [pow_orderOf_eq_one, T1, left_eq_add, smul_eq_zero] at d6
        have : ((orderOf g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (orderOf_pos g).ne'
        exact sub_eq_zero.1 (d6.resolve_left this)
      have g1 : g = 1 := F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => by
        rw [map_one]; exact (fx g v).1 (all _))
      have := orderOf_dvd_of_pow_eq_one g1
      rw [oq] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have := angle t0 t1 (by omega) hz hne hs
    rw [cs1, ← this, mul_div_cancel_left₀ _ (by exact_mod_cast m0)]
  -- the linear map
  let L : (B →₀ ℝ) →ₗ[ℝ] R := Finsupp.linearCombination ℝ n
  have Ls : ∀ i, L (simpleRoot i) = n i := fun i => by simp [L, simpleRoot]
  have qL : ∀ j v, q (n j) (L v) = bf (simpleRoot j) v := fun j v => by
    conv_lhs => rw [LINEZ.sum_simple v]
    conv_rhs => rw [LINEZ.sum_simple v]
    simp only [map_sum, map_smul, Ls, ang]
  have Lg : ∀ g v, L (σ g v) = T g (L v) := fun g => by
    refine cs.simple_induction (p := fun g => ∀ v, L (σ g v) = T g (L v)) g (fun i v => ?_) (fun v => ?_) fun g h h1 h2 v => ?_
    · rw [F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, Ls, n2, qL]
    · rw [map_one, T1]; rfl
    · rw [F16.Glue.geometricRepresentation_mul_apply, h1, h2, Tm]
  have Li : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra h
    have h1 := F16.Glue.geometricForm_pos cs v h
    rw [form_sum] at h1
    refine absurd (Finset.sum_eq_zero fun i _ => ?_) h1.ne'
    rw [← qL, hv, map_zero, mul_zero]
  let L' : (B →₀ ℝ) ≃ₗ[ℝ] R := LinearEquiv.ofInjectiveOfFinrankEq L Li (by rw [hd]; simp)
  have hL' : ∀ v, L' v = L v := fun v => rfl
  have back : ∀ v u : B →₀ ℝ, F ⇑u = L' v → (∀ j, 0 < bf (simpleRoot j) u) → ∀ j, 0 < bf (simpleRoot j) v := fun v u h hu j => by
    rw [← qL, ← hL', ← h]
    exact n3 j (e u) fun j => by rw [lfe]; exact hu j
  refine ⟨L', fun g v => by rw [hL', hL', Lg], fun v u h => ⟨fun hv j => ?_, back v u h⟩⟩
  -- the function `α_j ∘ F⁻¹ ∘ L` on the chamber
  let φ : (B → ℝ) → ℝ := fun x => lf j (F.symm (L (e.symm x)))
  have hφ : Continuous φ := (lfc j).comp (F.symm.continuous.comp (LinearMap.continuous_of_finiteDimensional (L ∘ₗ e.symm.toLinearMap)))
  have φe : ∀ v u : B →₀ ℝ, F ⇑u = L v → φ (e v) = bf (simpleRoot j) u := fun v u h => by
    show lf j (F.symm (L (e.symm (e v)))) = _
    rw [LinearEquiv.symm_apply_apply, ← h, Homeomorph.symm_apply_apply]; exact lfe j u
  have hex : ∀ v : B →₀ ℝ, ∃ u : B →₀ ℝ, F ⇑u = L v := fun v => ⟨e.symm (F.symm (L v)), by rw [← he, LinearEquiv.apply_symm_apply, Homeomorph.apply_symm_apply]⟩
  have h0 : ∀ x ∈ C, φ x ≠ 0 := fun x hx h' => by
    obtain ⟨w, rfl⟩ := e.surjective x
    obtain ⟨u', hu'⟩ := hex w
    rw [φe w u' hu'] at h'
    have h3 := (sfix j u').2 h'
    have h4 : L (σ (cs.simple j) w) = L w := by rw [Lg, ← hu', ← hF, h3]
    have := hx j
    rw [lfe, (sfix j w).1 (Li h4)] at this; exact lt_irrefl _ this
  have hvC : e v ∈ C := fun j => by rw [lfe]; exact hv j
  rcases sgn φ hφ h0 with h' | h'
  · have := h' _ hvC; rwa [φe v u h] at this
  · exfalso
    obtain ⟨w, hw⟩ := L'.surjective (F ⇑v₁)
    have hw' : ∀ j, 0 < bf (simpleRoot j) w := back w v₁ hw.symm fun j => by rw [hv₁]; exact one_pos
    have := h' (e w) fun j => by rw [lfe]; exact hw' j
    rw [φe w v₁ hw.symm, hv₁] at this; norm_num at this
end Cox
end MilnorFibres.LinearModel

#print axioms MilnorFibres.LinearModel.linear_model
