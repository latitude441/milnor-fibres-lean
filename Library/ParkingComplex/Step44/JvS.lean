/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step44.CpfAut
public import Library.ParkingComplex.Step44.SLift

@[expose] public section

/-!
# `S` is an automorphism of `CPF(W)`

HAND PROOF. On the vertices `S(a, y) = (S a, ε(a) y)` with `ε(a) = 1` for `a = -α_i`, `i` white, and
`ε(a) = -1` for the other roots. The criterion of the file `CpfAut` asks for one element `g` for
each face `f`, with `g x_(S a) = ε(a) x_a` for all `a ∈ f`.

`witness_S`: take `g = (∏ s_j) c_w` with the product over the white `j` with `-α_j ∈ f`. (1) For `a
= -α_i`, `i` white, `S a = a` and `c_w x_a = x_a + α_i`. The factor `s_i` sends this vector to
`x_a`, and the other factors fix both vectors. (2) For `a = ±α_i`, `i` black, `S a = -a`, and `c_w`
fixes `x_a`, as do all factors `s_j`; so `g x_(S a) = -x_a`. (3) For each other root `a`, which is
positive, `S a = c_b a`, so `c_w x_(S a) = -x_a`. For a factor `s_j` the root `-α_j` is compatible
with `a`, so `a_j = 0` and `s_j` fixes `x_a`.

`S` keeps compatibility, so it maps faces of the cluster complex to faces. So the criterion applies
(`jvS_amb`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F44

namespace JvS

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `S(f) ∈ Γ` for `f ∈ Γ`. -/
theorem sphi_gammaC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : ∀ f ∈ gammaC χ, f.image (Sphi χ) ∈ gammaC χ := by
  intro f hf
  rw [Bridge.mem_gammaC_iff] at hf ⊢
  refine ⟨fun b hb => ?_, fun b1 hb1 b2 hb2 hne => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact Bridge.sphi_mem_aPos cs χ (hf.1 ha)
  · obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.1 hb1
    obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.1 hb2
    have hne' : a1 ≠ a2 := fun h => hne (congrArg (Sphi χ) h)
    exact (Bridge.compat_sphi cs hirr χ (hf.1 ha1) (hf.1 ha2) hne').2 (hf.2 a1 ha1 a2 ha2 hne')

open Classical in
/-- The sign of `S`: `1` on `-Π_w`, `-1` elsewhere (S-LIFT). -/
noncomputable def signS [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℝ :=
  if ∃ i, χ.colour i = false ∧ a = -simpleRoot i then 1 else -1

theorem signS_cases [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    signS χ a = 1 ∨ signS χ a = -1 := by
  unfold signS
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem signS_sphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : signS χ (Sphi χ a) = signS χ a := by
  have hiff : (∃ i, χ.colour i = false ∧ Sphi χ a = -simpleRoot i) ↔
      ∃ i, χ.colour i = false ∧ a = -simpleRoot i := by
    constructor
    · rintro ⟨i, hi, h⟩
      refine ⟨i, hi, ?_⟩
      rw [← Bridge.sphi_sphi cs χ ha, h, Vert.sphi_white χ hi]
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, Vert.sphi_white χ hi⟩
  unfold signS
  by_cases h : ∃ i, χ.colour i = false ∧ a = -simpleRoot i
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]

theorem list_prod_fix (cs : CoxeterSystem M W) (L : List W) (v : B →₀ ℝ)
    (h : ∀ w ∈ L, F16.CoxeterSystem.geometricRepresentation cs w v = v) :
    F16.CoxeterSystem.geometricRepresentation cs L.prod v = v := by
  induction L with
  | nil => rw [List.prod_nil, F16.Glue.geometricRepresentation_one_apply]
  | cons w L ih =>
    rw [List.prod_cons, F16.Glue.geometricRepresentation_mul_apply,
      ih (fun w' hw' => h w' (List.mem_cons_of_mem w hw')), h w (List.mem_cons.2 (Or.inl rfl))]

theorem list_prod_hit (cs : CoxeterSystem M W) (p : B → W) {u v : B →₀ ℝ} {i : B} (L : List B)
    (hnd : L.Nodup) (hi : i ∈ L) (hpi : F16.CoxeterSystem.geometricRepresentation cs (p i) u = v)
    (hrest : ∀ j ∈ L, j ≠ i → F16.CoxeterSystem.geometricRepresentation cs (p j) u = u ∧
      F16.CoxeterSystem.geometricRepresentation cs (p j) v = v) :
    F16.CoxeterSystem.geometricRepresentation cs (L.map p).prod u = v := by
  induction L with
  | nil => exact absurd hi (by simp)
  | cons j L ih =>
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply]
    obtain ⟨hjL, hnd'⟩ := List.nodup_cons.1 hnd
    by_cases hij : j = i
    · subst hij
      rw [list_prod_fix cs _ u (fun w hw => ?_), hpi]
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
      exact (hrest k (List.mem_cons_of_mem _ hk) (fun h => hjL (h ▸ hk))).1
    · have hiL : i ∈ L := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h.symm hij
        · exact h
      rw [ih hnd' hiL (fun k hk hki => hrest k (List.mem_cons_of_mem _ hk) hki)]
      exact (hrest j (List.mem_cons.2 (Or.inl rfl)) hij).2

theorem neg_simpleRoot_apply_ne {i j : B} (hij : j ≠ i) : (-simpleRoot i : B →₀ ℝ) j = 0 := by
  classical
  simp [simpleRoot, hij]

theorem simpleRoot_apply_ne {i j : B} (hij : j ≠ i) : (simpleRoot i : B →₀ ℝ) j = 0 := by
  classical
  simp [simpleRoot, hij]

/-- `λ_f`: one `g` with `σ(g) x_{S a} = signS(a) x_a` for all `a ∈ f` (`+` on `-Π_w`); `g = (∏ s_j over white j with
`-α_j ∈ f`) c_w`. -/
theorem witness_S [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : ∀ f ∈ gammaC χ, ∃ g : W, ∀ a ∈ f,
      F16.CoxeterSystem.geometricRepresentation cs g (xv χ (Sphi χ a)) = signS χ a • xv χ a := by
  classical
  intro f hf
  have hf' := (Bridge.mem_gammaC_iff χ f).1 hf
  set L : List B := (Finset.univ.filter (fun j => χ.colour j = false ∧ -simpleRoot j ∈ f)).toList
  have hLnd : L.Nodup := Finset.nodup_toList _
  have hLw : ∀ j ∈ L, χ.colour j = false ∧ -simpleRoot j ∈ f := fun j hj =>
    (Finset.mem_filter.1 (Finset.mem_toList.1 hj)).2
  refine ⟨(L.map cs.simple).prod * χ.prod false, fun a ha => ?_⟩
  rw [F16.Glue.geometricRepresentation_mul_apply]
  by_cases h1 : ∃ i, χ.colour i = false ∧ a = -simpleRoot i
  ·
    obtain ⟨i, hi, rfl⟩ := h1
    have hsign : signS χ (-simpleRoot i) = 1 := by
      unfold signS
      rw [ite_eq_left ⟨i, hi, rfl⟩]
    rw [Vert.sphi_white χ hi, Orth.cw_xv_neg_white cs χ hi, hsign, one_smul]
    have hiL : i ∈ L := Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, ha⟩)
    refine list_prod_hit cs cs.simple L hLnd hiL (Orth.simple_xv_neg_white cs χ hi) (fun j hj hji => ?_)
    have hjw := (hLw j hj).1
    exact ⟨Orth.simple_xv_neg_white_ne cs χ hi hjw hji,
      Orth.simple_fix_white cs χ _ hjw (neg_simpleRoot_apply_ne hji)⟩
  · have hsign : signS χ a = -1 := by
      unfold signS
      rw [ite_eq_right h1]
    rw [hsign, neg_one_smul]
    by_cases h2 : ∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)
    ·
      obtain ⟨i, hi, hai⟩ := h2
      have haj : ∀ j, χ.colour j = false → a j = 0 := by
        intro j hj
        have hji : j ≠ i := fun h => by
          rw [h, hi] at hj
          exact Bool.noConfusion hj
        rcases hai with rfl | rfl
        · exact simpleRoot_apply_ne hji
        · exact neg_simpleRoot_apply_ne hji
      have hS : Sphi χ a = -a := by
        rcases hai with rfl | rfl
        · exact Vert.sphi_black_pos χ hi
        · rw [Vert.sphi_black_neg χ hi, neg_neg]
      rw [hS, Orth.xv_neg, map_neg, Orth.cw_fix cs χ a haj, map_neg]
      congr 1
      refine list_prod_fix cs _ _ (fun w hw => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
      have hjw := (hLw j hj).1
      exact Orth.simple_fix_white cs χ a hjw (haj j hjw)
    ·
      have ha_aPos : a ∈ aPos cs := hf'.1 ha
      have hpos : a ∈ positiveRoots cs := by
        rcases (Bridge.mem_aPos cs a).1 ha_aPos with h | ⟨i, rfl⟩
        · exact h
        · exfalso
          cases hc : χ.colour i
          · exact h1 ⟨i, hc, rfl⟩
          · exact h2 ⟨i, hc, Or.inr rfl⟩
      rw [Vert.sphi_other χ h1 h2, (Bridge.x_comm cs χ a).1, map_neg,
        ← F16.Glue.geometricRepresentation_mul_apply cs (χ.prod false) (χ.prod false),
        Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply, map_neg]
      congr 1
      refine list_prod_fix cs _ _ (fun w hw => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
      obtain ⟨hjw, hjf⟩ := hLw j hj
      have hne : -simpleRoot j ≠ a := fun h => h1 ⟨j, hjw, h.symm⟩
      exact Orth.simple_fix_white cs χ a hjw
        ((Bridge.compat_neg_simpleRoot cs hirr χ j hpos).1 (hf'.2 _ hjf a ha hne))

theorem jvS_amb [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    IsSimpAut (cpf cs χ) (Fx χ F16.Refl.S) ∧
      (∀ u : W, ∀ v ∈ verts (cpf cs χ),
        Fx χ F16.Refl.S (act cs u v) = act cs u (Fx χ F16.Refl.S v)) ∧
      ∀ v ∈ verts (cpf cs χ), Fx χ F16.Refl.S (Fx χ F16.Refl.S v) = v := by
  refine CpfAut.jv_of_rule cs χ (Fx χ F16.Refl.S) (Sphi χ) (signS χ)
    (fun a ha => Bridge.sphi_mem_aPos cs χ ha) (fun a ha => Bridge.sphi_sphi cs χ ha)
    (fun a _ => signS_cases χ a) (fun a ha => signS_sphi cs χ ha) (fun v hv => ?_)
    (sphi_gammaC cs hirr χ) (witness_S cs hirr χ)
  show Sx χ v = _
  rw [SLift.slift cs χ v hv]
  unfold signS
  split_ifs <;> simp

end JvS

end F44
