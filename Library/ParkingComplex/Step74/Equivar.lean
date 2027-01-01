/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step74.Def
public import Library.ParkingComplex.Step44.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The rays of the doubled complex and the group

HAND PROOF. A vertex of the doubled complex is a vertex `(a, y)` of the parking complex with a choice of one of two copies. Its ray is `(cos θ · y,
sin θ · y)`, where `θ` is `π/(h+2)` times the number `k(a)` of the decoration, plus one step on the second copy. The theorem `xiRay_xiT_vtx` says that
the map `T_w`, which is `S w` on the first copy and `S R w` on the second, satisfies: ray of `T_w v` = `σ_w` (ray of `v`), with `σ_w(p, q) = (w p, -w
q)`. (1) `σ_w` changes the sign of the angle and applies `w` to the vector. (2) A half turn of the angle and a sign change of the vector cancel, so
the ray does not change under a "twist". (3) The rules of the decoration say how `k` changes under `R` (by `2`) and under `S` (to the negative), up to
a twist, at the base vertices; as the maps commute with the group, they hold at each vertex (`liftR`, `liftS`). (4) Put together, the angle of `T_w v`
is the negative of the angle of `v` on each copy, up to a twist.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F74.Equivar

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] XiVtx.linearOrder

section Phase

variable {B : Type}

private noncomputable def E (h : ℕ) (n : ℤ) (y : B →₀ ℝ) : (B →₀ ℝ) × (B →₀ ℝ) :=
  (Real.cos (Real.pi * (n : ℝ) / ((h : ℝ) + 2)) • y, Real.sin (Real.pi * (n : ℝ) / ((h : ℝ) + 2)) • y)

/-- Periodicity: `ζ^n` depends only on `n` modulo `2 (h + 2)`. -/
private theorem E_congr {h : ℕ} {n n' : ℤ} (hn : (n : ZMod (2 * (h + 2))) = (n' : ZMod (2 * (h + 2))))
    (y : B →₀ ℝ) : E h n y = E h n' y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hn
  obtain ⟨j, hj⟩ := hn
  have hd : ((h : ℝ) + 2) ≠ 0 := by positivity
  have hj' : (n' : ℝ) = (n : ℝ) + 2 * ((h : ℝ) + 2) * (j : ℝ) := by
    have h1 := congrArg (fun t : ℤ => (t : ℝ)) hj
    push_cast at h1
    linarith
  have key : Real.pi * (n' : ℝ) / ((h : ℝ) + 2) =
      Real.pi * (n : ℝ) / ((h : ℝ) + 2) + (j : ℝ) * (2 * Real.pi) := by
    rw [hj']
    field_simp
  simp only [E, key, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- A half turn: `ζ^(n + h + 2) (-y) = ζ^n y`. -/
private theorem E_half (h : ℕ) (n : ℤ) (y : B →₀ ℝ) :
    E h (n + ((h + 2 : ℕ) : ℤ)) (-y) = E h n y := by
  have hd : ((h : ℝ) + 2) ≠ 0 := by positivity
  have key : Real.pi * (((n + ((h + 2 : ℕ) : ℤ) : ℤ)) : ℝ) / ((h : ℝ) + 2) =
      Real.pi * (n : ℝ) / ((h : ℝ) + 2) + Real.pi := by
    push_cast
    field_simp
  simp only [E, key, Real.cos_add_pi, Real.sin_add_pi, neg_smul_neg]

/-- A `Twist` gives equal phase vectors, after a common shift `e` of both angle indices. -/
private theorem twist_E {h : ℕ} {y' y : B →₀ ℝ} {k' k : ZMod (2 * (h + 2))} (hT : Twist (h + 2) y' y k' k)
    (e : ZMod (2 * (h + 2))) {n' n : ℤ} (hn' : (n' : ZMod (2 * (h + 2))) = k' + e)
    (hn : (n : ZMod (2 * (h + 2))) = k + e) : E h n' y' = E h n y := by
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact E_congr (hn'.trans hn.symm) _
  · have h2 : (n' : ZMod (2 * (h + 2))) = ((n + ((h + 2 : ℕ) : ℤ) : ℤ) : ZMod (2 * (h + 2))) := by
      rw [hn', Int.cast_add, hn, Int.cast_natCast]
      ring
    rw [E_congr h2, E_half]

/-- A `Twist` survives negating both angle indices (`-(h + 2) = h + 2` in `ZMod (2 (h + 2))`). -/
private theorem twist_neg {h : ℕ} {y' y : B →₀ ℝ} {k' k : ZMod (2 * (h + 2))}
    (hT : Twist (h + 2) y' y k' k) : Twist (h + 2) y' y (-k') (-k) := by
  rcases hT with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · exact Or.inl ⟨h1, rfl⟩
  · refine Or.inr ⟨h1, ?_⟩
    have h2 : ((h + 2 : ℕ) : ZMod (2 * (h + 2))) + ((h + 2 : ℕ) : ZMod (2 * (h + 2))) = 0 := by
      rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
    linear_combination (-1 : ZMod (2 * (h + 2))) * h2

/-- A `Twist` survives a linear map applied to both vectors. -/
private theorem twist_map {n m : ℕ} (L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) {y' y : B →₀ ℝ} {k' k : ZMod n}
    (hT : Twist m y' y k' k) : Twist m (L y') (L y) k' k := by
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨map_neg L y, rfl⟩

/-- `x.val`, read in `ℤ` and cast back, is `x`. -/
private theorem cast_val {n : ℕ} [NeZero n] (x : ZMod n) : (((x.val : ℕ) : ℤ) : ZMod n) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

end Phase

section Lift

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `σ_w` on a phase vector: `σ_w (ζ^n y) = ζ^(-n) σ(w) y`. -/
private theorem sigmaW_E (cs : CoxeterSystem M W) (w : W) (h : ℕ) (n : ℤ) (y : B →₀ ℝ) :
    sigmaW cs w (E h n y) = E h (-n) (CoxeterSystem.geometricRepresentation cs w y) := by
  simp only [sigmaW, E, LinearMap.prodMap_apply, LinearMap.neg_apply, map_smul, Int.cast_neg, mul_neg,
    neg_div, Real.cos_neg, Real.sin_neg, neg_smul, smul_neg]

variable [Fintype B]

/-- `xiRay` on the copy `X+` (`half = false`): the phase vector of the angle index. -/
private theorem xiRay_false {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (x : CPFVtx B) :
    xiRay χ k ⟨false, x⟩ = E χ.order ((k x.root).val : ℤ) x.pt := by
  simp [xiRay, xiAngle, E]

/-- `xiRay` on the copy `X-` (`half = true`): one half step on. -/
private theorem xiRay_true {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (x : CPFVtx B) :
    xiRay χ k ⟨true, x⟩ = E χ.order (((k x.root).val : ℤ) + 1) x.pt := by
  simp [xiRay, xiAngle, E]

/-- `u0 = chooseU χ a x_a` fixes `x_a`, hence so does `u0⁻¹`. -/
private theorem chooseU_base_inv (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (chooseU χ a (xv χ a))⁻¹ (xv χ a) = xv χ a := by
  have hu0 : CoxeterSystem.geometricRepresentation cs (chooseU χ a (xv χ a)) (xv χ a) = xv χ a :=
    F44.Vert.chooseU_spec χ ⟨1, by rw [map_one, Module.End.one_apply]⟩
  calc CoxeterSystem.geometricRepresentation cs (chooseU χ a (xv χ a))⁻¹ (xv χ a)
      = CoxeterSystem.geometricRepresentation cs (chooseU χ a (xv χ a))⁻¹
          (CoxeterSystem.geometricRepresentation cs (chooseU χ a (xv χ a)) (xv χ a)) := by rw [hu0]
    _ = xv χ a := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- The translation `g = chooseU χ a z * u0⁻¹` carries the base vertex label `x_a` to `z` (`z ∈ W x_a`). -/
private theorem lift_base (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a z : B →₀ ℝ}
    (hz : ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) = z) :
    CoxeterSystem.geometricRepresentation cs (chooseU χ a z * (chooseU χ a (xv χ a))⁻¹) (xv χ a) = z := by
  rw [map_mul, Module.End.mul_apply, chooseU_base_inv, F44.Vert.chooseU_spec χ hz]

/-- ... and the label `σ(u0 g') x'` of the image of the base vertex to the label `σ(chooseU χ a z * g') x'`. -/
private theorem lift_img (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a z x' : B →₀ ℝ) (g' : W) :
    CoxeterSystem.geometricRepresentation cs (chooseU χ a z * (chooseU χ a (xv χ a))⁻¹)
        (CoxeterSystem.geometricRepresentation cs (chooseU χ a (xv χ a) * g') x') =
      CoxeterSystem.geometricRepresentation cs (chooseU χ a z * g') x' := by
  rw [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel_left]

/-- `xiT` on the copy `X+`: `T_{S,w} = S ∘ w`. -/
private theorem xiT_false {cs : CoxeterSystem M W} (χ : Bicolouring cs) (w : W) (x : CPFVtx B) :
    xiT χ w ⟨false, x⟩ = ⟨false, Sx χ (act cs w x)⟩ :=
  rfl

/-- `xiT` on the copy `X-`: `T_{SR,w} = S ∘ R ∘ w`. -/
private theorem xiT_true {cs : CoxeterSystem M W} (χ : Bicolouring cs) (w : W) (x : CPFVtx B) :
    xiT χ w ⟨true, x⟩ = ⟨true, Sx χ (Rx χ (act cs w x))⟩ :=
  rfl

variable [Finite W]

/-- Rule (R) of the decoration at EVERY vertex `(a, z)`, `z ∈ W x_a` (hk gives it at the base vertex `(a, x_a)`). -/
private theorem liftR (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {a z : B →₀ ℝ} (ha : a ∈ aPos cs)
    (hz : ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) = z) :
    Twist (χ.order + 2) (Rx χ ⟨a, z⟩).pt z (k (Rphi χ a)) (k a + 2) := by
  have key := twist_map (CoxeterSystem.geometricRepresentation cs (chooseU χ a z * (chooseU χ a (xv χ a))⁻¹))
    (hk.2.2.1 a ha)
  have e1 : CoxeterSystem.geometricRepresentation cs (chooseU χ a z * (chooseU χ a (xv χ a))⁻¹)
      (Rx χ ⟨a, xv χ a⟩).pt = (Rx χ ⟨a, z⟩).pt :=
    lift_img cs χ a z (xv χ (Rphi χ a)) (kappa χ a)
  rw [e1, lift_base cs χ hz] at key
  exact key

/-- Rule (S) of the decoration at EVERY vertex `(a, z)`, `z ∈ W x_a`. -/
private theorem liftS (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {a z : B →₀ ℝ} (ha : a ∈ aPos cs)
    (hz : ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) = z) :
    Twist (χ.order + 2) (Sx χ ⟨a, z⟩).pt z (k (Sphi χ a)) (-k a) := by
  have key := twist_map (CoxeterSystem.geometricRepresentation cs (chooseU χ a z * (chooseU χ a (xv χ a))⁻¹))
    (hk.2.2.2 a ha)
  have e1 : CoxeterSystem.geometricRepresentation cs (chooseU χ a z * (chooseU χ a (xv χ a))⁻¹)
      (Sx χ ⟨a, xv χ a⟩).pt = (Sx χ ⟨a, z⟩).pt :=
    lift_img cs χ a z (xv χ (Sphi χ a)) (lam χ a)
  rw [e1, lift_base cs χ hz] at key
  exact key

end Lift

section Equivar

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xiRay_xiT_vtx (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W) (v : XiVtx B)
    (hv : v.vtx ∈ verts (cpf cs χ)) : xiRay χ k (xiT χ w v) = sigmaW cs w (xiRay χ k v) := by
  have : NeZero (2 * (χ.order + 2)) := ⟨by omega⟩
  obtain ⟨b, ⟨a, y⟩⟩ := v
  obtain ⟨ha, u, hy⟩ := (F44.Vert.mem_verts_cpf cs χ ⟨a, y⟩).1 hv
  change a ∈ aPos cs at ha
  change y = CoxeterSystem.geometricRepresentation cs u (xv χ a) at hy
  have hz : ∃ u' : W, CoxeterSystem.geometricRepresentation cs u' (xv χ a) =
      CoxeterSystem.geometricRepresentation cs w y :=
    ⟨w * u, by rw [hy, map_mul, Module.End.mul_apply]⟩
  cases b with
  | false =>
    have hS := liftS cs χ k hk ha hz
    rw [xiT_false, xiRay_false, xiRay_false, sigmaW_E]
    exact twist_E hS 0 (n' := ((k (Sphi χ a)).val : ℤ)) (n := -((k a).val : ℤ))
      (by rw [cast_val, add_zero]) (by rw [Int.cast_neg, cast_val, add_zero])
  | true =>
    have hR := liftR cs χ k hk ha hz
    have hRa : Rphi χ a ∈ aPos cs := (F44.Bridge.rphi_bijOn cs χ).mapsTo ha
    have hz1 : ∃ u' : W, CoxeterSystem.geometricRepresentation cs u' (xv χ (Rphi χ a)) =
        (Rx χ ⟨a, CoxeterSystem.geometricRepresentation cs w y⟩).pt :=
      ⟨chooseU χ a (CoxeterSystem.geometricRepresentation cs w y) * kappa χ a, rfl⟩
    have hS := liftS cs χ k hk hRa hz1
    have hA := twist_E hS 1 (n' := ((k (Sphi χ (Rphi χ a))).val : ℤ) + 1)
      (n := -((k (Rphi χ a)).val : ℤ) + 1)
      (by rw [Int.cast_add, cast_val, Int.cast_one])
      (by rw [Int.cast_add, Int.cast_neg, cast_val, Int.cast_one])
    have hB := twist_E (twist_neg hR) 1 (n' := -((k (Rphi χ a)).val : ℤ) + 1)
      (n := -(((k a).val : ℤ) + 1))
      (by rw [Int.cast_add, Int.cast_neg, cast_val, Int.cast_one])
      (by rw [Int.cast_neg, Int.cast_add, cast_val, Int.cast_one]; ring)
    rw [xiT_true, xiRay_true, xiRay_true, sigmaW_E]
    exact hA.trans hB

theorem xiRay_xiT (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W) :
    ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, xiRay χ k (xiT χ w v) = sigmaW cs w (xiRay χ k v) := by
  intro c hc v hv
  exact xiRay_xiT_vtx cs χ k hk w v (F74.Def.mem_verts_of_mem_Xi cs χ ω k hc hv)

end Equivar

end F74.Equivar
