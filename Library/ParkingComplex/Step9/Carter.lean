/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step9.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

@[expose] public section

/-!
# The formula of Carter for the reflection length

HAND PROOF. The theorem says that the least number of reflections with product `w` is the dimension `d(w)` of the range of `w - 1`, for a finite
group; so it is `n` minus the dimension of the fixed space. (1) `d(w)` is not larger: a reflection `t` has `d(t) ≤ 1`, and `t w - 1 = t (w - 1) + (t -
1)`, so each factor adds at most one. (2) For the other direction use induction on `d(w)`. If `w ≠ 1`, by hypothesis some root `β` is orthogonal to
the fixed space of `w`. The range of `w - 1` is the orthogonal space of the fixed space (invariance and positive definiteness of the form), so `β = w
y - y` for some `y`. Then the reflection `t` of `β` sends `w y` to `y`, because `w y` and `y` have the same norm. So `t w` fixes `y` and all vectors
that `w` fixes, and `d(t w) < d(w)`. By induction `t w` is a product of at most `d(t w)` reflections, and `w = t (t w)` needs at most one more.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F9.Carter

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `σ(1) - 1 = 0`, so its range has dimension `0`. -/
theorem finrank_range_one (cs : CoxeterSystem M W) :
    Module.finrank ℝ
      (LinearMap.range (CoxeterSystem.geometricRepresentation cs 1 - LinearMap.id)) = 0 := by
  have h : CoxeterSystem.geometricRepresentation cs 1 - LinearMap.id = 0 := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sub_apply, LinearMap.id_apply, Glue.geometricRepresentation_one_apply, sub_self,
      LinearMap.zero_apply]
  rw [h, LinearMap.range_zero, finrank_bot]

/-- (R) A reflection `t` acts as `v ↦ v - 2 B(β, v) β` for a root `β` (`β ≠ 0`, `B(β, β) = 1`). -/
theorem exists_root_of_isReflection (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) :
    ∃ β : B →₀ ℝ, β ≠ 0 ∧ CoxeterMatrix.geometricForm M β β = 1 ∧
      ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs t v =
        v - (2 * CoxeterMatrix.geometricForm M β v) • β := by
  obtain ⟨u, i, rfl⟩ := ht
  exact ⟨CoxeterSystem.geometricRepresentation cs u (simpleRoot i),
    Glue.root_ne_zero cs ⟨u, i, rfl⟩, Glue.geometricForm_root_self cs u i,
    fun v => Glue.geometricRepresentation_conj_apply cs u i v⟩

/-- (R) For a reflection `t`, `range (σ(t) - 1)` has dimension at most `1`. -/
theorem finrank_range_sub_id_le_one [Finite B] (cs : CoxeterSystem M W) {t : W}
    (ht : cs.IsReflection t) :
    Module.finrank ℝ
      (LinearMap.range (CoxeterSystem.geometricRepresentation cs t - LinearMap.id)) ≤ 1 := by
  obtain ⟨β, hβ0, -, hβ⟩ := exists_root_of_isReflection cs ht
  have hle : LinearMap.range (CoxeterSystem.geometricRepresentation cs t - LinearMap.id) ≤
      Submodule.span ℝ {β} := by
    intro x hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    rw [LinearMap.sub_apply, LinearMap.id_apply, hβ v, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self β))
  calc _ ≤ Module.finrank ℝ (Submodule.span ℝ {β}) := Submodule.finrank_mono hle
    _ = 1 := finrank_span_singleton hβ0

/-- (≥) one step: `d(t w) ≤ d(w) + 1` for a reflection `t`. -/
theorem finrank_range_mul_le [Finite B] (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t)
    (w : W) :
    Module.finrank ℝ
        (LinearMap.range (CoxeterSystem.geometricRepresentation cs (t * w) - LinearMap.id)) ≤
      Module.finrank ℝ
          (LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) + 1 := by
  have hdec : CoxeterSystem.geometricRepresentation cs (t * w) - LinearMap.id =
      LinearMap.comp (CoxeterSystem.geometricRepresentation cs t)
          (CoxeterSystem.geometricRepresentation cs w - LinearMap.id) +
        (CoxeterSystem.geometricRepresentation cs t - LinearMap.id) := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_sub, Glue.geometricRepresentation_mul_apply]
    abel
  rw [hdec]
  calc _ ≤ Module.finrank ℝ
        (LinearMap.range (LinearMap.comp (CoxeterSystem.geometricRepresentation cs t)
            (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) ⊔
          LinearMap.range (CoxeterSystem.geometricRepresentation cs t - LinearMap.id) :
            Submodule ℝ (B →₀ ℝ)) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ Module.finrank ℝ
          (LinearMap.range (LinearMap.comp (CoxeterSystem.geometricRepresentation cs t)
            (CoxeterSystem.geometricRepresentation cs w - LinearMap.id))) +
        Module.finrank ℝ
          (LinearMap.range (CoxeterSystem.geometricRepresentation cs t - LinearMap.id)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ _ := by
        have h1 : Module.finrank ℝ
            (LinearMap.range (LinearMap.comp (CoxeterSystem.geometricRepresentation cs t)
              (CoxeterSystem.geometricRepresentation cs w - LinearMap.id))) ≤
            Module.finrank ℝ
              (LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) := by
          rw [LinearMap.range_comp]
          exact Submodule.finrank_map_le _ _
        have h2 := finrank_range_sub_id_le_one cs ht
        omega

/-- (≥) `d(t_1 ⋯ t_k) ≤ k` for reflections `t_1, …, t_k`. -/
theorem finrank_range_prod_le [Finite B] (cs : CoxeterSystem M W) :
    ∀ ts : List W, (∀ t ∈ ts, cs.IsReflection t) →
      Module.finrank ℝ
          (LinearMap.range (CoxeterSystem.geometricRepresentation cs ts.prod - LinearMap.id)) ≤
        ts.length
  | [], _ => by
    rw [List.prod_nil, finrank_range_one]
    exact Nat.zero_le _
  | t :: ts, h => by
    rw [List.prod_cons, List.length_cons]
    have h1 := finrank_range_mul_le cs (h t (by simp)) ts.prod
    have h2 := finrank_range_prod_le cs ts (fun t' ht' => h t' (by simp [ht']))
    omega

/-- (S) The set defining `reflLength cs w` is nonempty (a word in the simple reflections). -/
theorem reflLength_set_nonempty (cs : CoxeterSystem M W) (w : W) :
    {k : ℕ | ∃ ts : List W, ts.length = k ∧ (∀ t ∈ ts, cs.IsReflection t) ∧ ts.prod = w}.Nonempty := by
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced w
  refine ⟨(ω.map cs.simple).length, ω.map cs.simple, rfl, ?_, rfl⟩
  intro t ht
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
  exact cs.isReflection_simple i

/-- (S) A list of `reflLength cs w` reflections with product `w`. -/
theorem exists_list_reflLength (cs : CoxeterSystem M W) (w : W) :
    ∃ ts : List W, ts.length = reflLength cs w ∧ (∀ t ∈ ts, cs.IsReflection t) ∧ ts.prod = w := by
  unfold reflLength
  exact Nat.sInf_mem (reflLength_set_nonempty cs w)

/-- (S) `reflLength cs w` is at most the length of any list of reflections with product `w`. -/
theorem reflLength_le_length (cs : CoxeterSystem M W) {w : W} (ts : List W)
    (hts : ∀ t ∈ ts, cs.IsReflection t) (hprod : ts.prod = w) : reflLength cs w ≤ ts.length := by
  unfold reflLength
  exact Nat.sInf_le ⟨ts, rfl, hts, hprod⟩

/-- `reflLength cs 1 = 0`. -/
theorem reflLength_one (cs : CoxeterSystem M W) : reflLength cs (1 : W) = 0 :=
  Nat.le_zero.mp (reflLength_le_length cs [] (by simp) rfl)

/-- `reflLength cs (t v) ≤ reflLength cs v + 1` for a reflection `t`. -/
theorem reflLength_mul_le (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) (v : W) :
    reflLength cs (t * v) ≤ reflLength cs v + 1 := by
  obtain ⟨ts, hlen, hts, hprod⟩ := exists_list_reflLength cs v
  have h := reflLength_le_length cs (t :: ts)
    (by
      intro t' h'
      rcases List.mem_cons.mp h' with h'' | h''
      · rw [h'']; exact ht
      · exact hts t' h'')
    (by rw [List.prod_cons, hprod])
  rw [List.length_cons, hlen] at h
  exact h

/-- (≥) `d(w) ≤ reflLength cs w`. -/
theorem finrank_le_reflLength [Finite B] (cs : CoxeterSystem M W) (w : W) :
    Module.finrank ℝ
        (LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) ≤
      reflLength cs w := by
  obtain ⟨ts, hlen, hts, hprod⟩ := exists_list_reflLength cs w
  have h := finrank_range_prod_le cs ts hts
  rw [hprod, hlen] at h
  exact h

/-- (⊥) For finite `W`: a vector `β` that is `B`-orthogonal to the fixed space of `σ(w)` lies in
`range (σ(w) - 1)` (the range is the orthogonal complement of the fixed space). -/
theorem mem_range_of_perp [Finite W] (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : ∀ x : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w x = x →
      CoxeterMatrix.geometricForm M β x = 0) :
    β ∈ LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id) := by
  have : Finite B := Glue.finite_index cs
  have hrefl : (CoxeterMatrix.geometricForm M).IsRefl := fun x y h => by
    rw [Glue.geometricForm_comm]; exact h
  have hle : LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id) ≤
      (CoxeterMatrix.geometricForm M).orthogonal
        (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) := by
    intro x hx
    obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hn
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    have hinv := Glue.geometricForm_geometricRepresentation cs w n z
    rw [hn] at hinv
    rw [hinv, sub_self]
  have hbot : LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id) ⊓
      (CoxeterMatrix.geometricForm M).orthogonal ⊤ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    have h0 : CoxeterMatrix.geometricForm M x x = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hx.2) x Submodule.mem_top
    rw [Submodule.mem_bot]
    by_contra hne
    exact absurd h0 (ne_of_gt (Glue.geometricForm_pos cs x hne))
  have hdim := LinearMap.BilinForm.finrank_add_finrank_orthogonal hrefl
    (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id))
  rw [hbot, finrank_bot, add_zero] at hdim
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)
  have heq : LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id) =
      (CoxeterMatrix.geometricForm M).orthogonal
        (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  rw [heq, LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hn
  rw [Glue.geometricForm_comm]
  exact hβ n hn

/-- (≤) one step: for finite `W` with `RootPerpFix cs` and `w ≠ 1`, some reflection `t` has `d(t w) < d(w)`. -/
theorem exists_reflection_step [Finite W] (cs : CoxeterSystem M W) (hroot : RootPerpFix cs) (w : W)
    (hw : w ≠ 1) :
    ∃ t : W, cs.IsReflection t ∧
      Module.finrank ℝ
          (LinearMap.range (CoxeterSystem.geometricRepresentation cs (t * w) - LinearMap.id)) <
        Module.finrank ℝ
          (LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) := by
  have : Finite B := Glue.finite_index cs
  obtain ⟨β, ⟨u, i, hu⟩, hβ⟩ := hroot w hw
  have hβ0 : β ≠ 0 := Glue.root_ne_zero cs ⟨u, i, hu⟩
  have h11 : CoxeterMatrix.geometricForm M β β = 1 := by
    rw [← hu]; exact Glue.geometricForm_root_self cs u i
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (mem_range_of_perp cs w hβ)
  rw [LinearMap.sub_apply, LinearMap.id_apply] at hy
  have hwy : CoxeterSystem.geometricRepresentation cs w y = β + y := sub_eq_iff_eq_add.mp hy
  have hby : CoxeterMatrix.geometricForm M β y = -(1 / 2) := by
    have h11' := h11
    rw [← hy] at h11' ⊢
    have hinv := Glue.geometricForm_geometricRepresentation cs w y y
    have hcomm := Glue.geometricForm_comm (M := M) y (CoxeterSystem.geometricRepresentation cs w y)
    simp only [map_sub, LinearMap.sub_apply] at h11' ⊢
    linear_combination (-1 / 2 : ℝ) * h11' + (1 / 2 : ℝ) * hinv - (1 / 2 : ℝ) * hcomm
  set t : W := u * cs.simple i * u⁻¹ with ht_def
  have hT : ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs t v =
      v - (2 * CoxeterMatrix.geometricForm M β v) • β := by
    intro v
    rw [ht_def, Glue.geometricRepresentation_conj_apply cs u i v, hu]
  refine ⟨t, ⟨u, i, rfl⟩, ?_⟩
  have hFF' : LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id) <
      LinearMap.ker (CoxeterSystem.geometricRepresentation cs (t * w) - LinearMap.id) := by
    rw [IsConcreteLE.lt_iff_le_and_exists]
    refine ⟨?_, y, ?_, ?_⟩
    · intro x hx
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx ⊢
      rw [Glue.geometricRepresentation_mul_apply, hx, hT, hβ x hx, mul_zero, zero_smul, sub_zero]
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
        Glue.geometricRepresentation_mul_apply, hT]
      have hB2 : CoxeterMatrix.geometricForm M β (CoxeterSystem.geometricRepresentation cs w y) =
          1 / 2 := by
        rw [hwy, map_add, h11, hby]; norm_num
      rw [hB2, hwy]
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, add_sub_cancel_left]
    · intro hyF
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply] at hyF
      rw [hyF] at hy
      exact hβ0 hy.symm
  have hlt := Submodule.finrank_lt_finrank_of_lt hFF'
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (CoxeterSystem.geometricRepresentation cs (t * w) - LinearMap.id)
  omega

/-- (≤) `reflLength cs w ≤ d(w)`, by strong induction on `d(w)`. -/
theorem reflLength_le_finrank [Finite W] (cs : CoxeterSystem M W) (hroot : RootPerpFix cs) :
    ∀ n : ℕ, ∀ w : W,
      Module.finrank ℝ
          (LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) = n →
        reflLength cs w ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    by_cases h1 : w = 1
    · rw [h1, reflLength_one]
      exact Nat.zero_le _
    · obtain ⟨t, ht, hlt⟩ := exists_reflection_step cs hroot w h1
      rw [hw] at hlt
      have h2 := ih _ hlt (t * w) rfl
      have h3 := reflLength_mul_le cs ht (t * w)
      rw [← mul_assoc, ht.mul_self, one_mul] at h3
      omega

theorem carter_reflLength' [Finite W] (cs : CoxeterSystem M W) (hroot : RootPerpFix cs) (w : W) :
    reflLength cs w =
      Module.finrank ℝ (LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) := by
  have : Finite B := Glue.finite_index cs
  exact le_antisymm (reflLength_le_finrank cs hroot _ w rfl) (finrank_le_reflLength cs w)

theorem carter_reflLength_add_finrank_ker' [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (hroot : RootPerpFix cs) (w : W) :
    reflLength cs w +
        Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) =
      Fintype.card B := by
  rw [carter_reflLength' cs hroot w, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_finsupp_self]

end F9.Carter
