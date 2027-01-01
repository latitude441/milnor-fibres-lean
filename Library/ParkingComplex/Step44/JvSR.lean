/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step44.CpfAut
public import Library.ParkingComplex.Step44.RLift

@[expose] public section

/-!
# `S R` is an automorphism of `CPF(W)`

HAND PROOF. On the vertices `S R(a, y) = (S R a, ε(a) y)` with `ε(a) = 1` for `a = -α_i`, `i` black,
and `ε(a) = -1` for the other roots. This uses the statement on the levels, which is a hypothesis
here. On the almost positive roots other than `-α_i`, `i` black, `S R` is `c_w`.

`witness_SR`: for a face `f` take `g = (∏ c_w s_j c_w) c_w c_b c_w` with the product over the black
`j` with `-α_j ∈ f`. (1) For `a = -α_i`, `i` black, `S R a = a` and `c_w c_b c_w x_a = x_a + c_w
α_i`; the factor `c_w s_i c_w` sends this vector to `x_a`, and the other factors fix both vectors.
(2) For the other roots `S R a = c_w a` and `x_(c_w a) = -c_w c_b c_w x_a`, so `c_w c_b c_w x_(S R
a) = -x_a`. For a factor of `j` the coordinate `a_j` is `0`, because `-α_j` is compatible with `a`;
so the reflection `c_w s_j c_w` fixes `x_a`.

`S R` keeps compatibility, so the criterion of the file `CpfAut` applies (`jvSR_amb`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F44

namespace JvSR

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `S R(f) ∈ Γ` for `f ∈ Γ`. -/
theorem srphi_gammaC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : ∀ f ∈ gammaC χ, f.image (fun a => Sphi χ (Rphi χ a)) ∈ gammaC χ := by
  intro f hf
  rw [Bridge.mem_gammaC_iff] at hf ⊢
  refine ⟨fun b hb => ?_, fun b1 hb1 b2 hb2 hne => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact Bridge.srphi_mem_aPos cs χ (hf.1 ha)
  · obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.1 hb1
    obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.1 hb2
    have hne' : a1 ≠ a2 := fun h => hne (congrArg (fun a => Sphi χ (Rphi χ a)) h)
    exact (Bridge.compat_srphi cs hirr χ (hf.1 ha1) (hf.1 ha2) hne').2 (hf.2 a1 ha1 a2 ha2 hne')

open Classical in
/-- The sign of `S R`: `1` on `-Π_b`, `-1` elsewhere (SR-LIFT). -/
noncomputable def signSR [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℝ :=
  if ∃ i, χ.colour i = true ∧ a = -simpleRoot i then 1 else -1

theorem signSR_cases [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    signSR χ a = 1 ∨ signSR χ a = -1 := by
  unfold signSR
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem signSR_srphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : signSR χ (Sphi χ (Rphi χ a)) = signSR χ a := by
  have hiff : (∃ i, χ.colour i = true ∧ Sphi χ (Rphi χ a) = -simpleRoot i) ↔
      ∃ i, χ.colour i = true ∧ a = -simpleRoot i := by
    constructor
    · rintro ⟨i, hi, h⟩
      refine ⟨i, hi, ?_⟩
      rw [← Bridge.srphi_srphi cs χ ha, h, Vert.srphi_neg_black χ hi]
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, Vert.srphi_neg_black χ hi⟩
  unfold signSR
  by_cases h : ∃ i, χ.colour i = true ∧ a = -simpleRoot i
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

theorem cwcbcw_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    χ.prod false * χ.prod true * χ.prod false * (χ.prod false * χ.prod true * χ.prod false) = 1 := by
  have hw := Bridge.prod_mul_self cs χ false
  have hb := Bridge.prod_mul_self cs χ true
  simp only [mul_assoc]
  rw [← mul_assoc (χ.prod false) (χ.prod false), hw, one_mul, ← mul_assoc (χ.prod true) (χ.prod true), hb,
    one_mul, hw]

/-- `μ_f`: one `g` with `σ(g) x_{S R a} = signSR(a) x_a` for all `a ∈ f` (`+` on `-Π_b`); `g = (∏ c_w s_j c_w over
black j with `-α_j ∈ f`) c_w c_b c_w`. No (L1). -/
theorem witness_SR [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : ∀ f ∈ gammaC χ, ∃ g : W, ∀ a ∈ f,
      F16.CoxeterSystem.geometricRepresentation cs g (xv χ (Sphi χ (Rphi χ a))) = signSR χ a • xv χ a := by
  classical
  intro f hf
  have hf' := (Bridge.mem_gammaC_iff χ f).1 hf
  set K : List B := (Finset.univ.filter (fun j => χ.colour j = true ∧ -simpleRoot j ∈ f)).toList
  have hKnd : K.Nodup := Finset.nodup_toList _
  have hKb : ∀ j ∈ K, χ.colour j = true ∧ -simpleRoot j ∈ f := fun j hj =>
    (Finset.mem_filter.1 (Finset.mem_toList.1 hj)).2
  refine ⟨(K.map (fun j => χ.prod false * cs.simple j * χ.prod false)).prod *
    (χ.prod false * χ.prod true * χ.prod false), fun a ha => ?_⟩
  rw [F16.Glue.geometricRepresentation_mul_apply]
  have ha_aPos : a ∈ aPos cs := hf'.1 ha
  by_cases h1 : ∃ i, χ.colour i = true ∧ a = -simpleRoot i
  ·
    obtain ⟨i, hi, rfl⟩ := h1
    have hsign : signSR χ (-simpleRoot i) = 1 := by
      unfold signSR
      rw [ite_eq_left ⟨i, hi, rfl⟩]
    rw [Vert.srphi_neg_black χ hi, Orth.cwcbcw_xv_neg_black cs χ hi, hsign, one_smul]
    have hiK : i ∈ K := Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, ha⟩)
    refine list_prod_hit cs (fun j => χ.prod false * cs.simple j * χ.prod false) K hKnd hiK
      (Orth.conj_xv_neg_black cs χ hi) (fun j hj hji => ?_)
    have hjb := (hKb j hj).1
    exact ⟨Orth.conj_xv_neg_black_ne cs χ hi hjb hji,
      Orth.conj_fix_black cs χ _ hjb (neg_simpleRoot_apply_ne hji)⟩
  ·
    have hsign : signSR χ a = -1 := by
      unfold signSR
      rw [ite_eq_right h1]
    rw [hsign, neg_one_smul, Vert.srphi_other cs χ ha_aPos h1, (Bridge.x_comm cs χ a).2, map_neg,
      ← F16.Glue.geometricRepresentation_mul_apply cs (χ.prod false * χ.prod true * χ.prod false)
        (χ.prod false * χ.prod true * χ.prod false),
      cwcbcw_mul_self cs χ, F16.Glue.geometricRepresentation_one_apply, map_neg]
    congr 1
    refine list_prod_fix cs _ _ (fun w hw => ?_)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
    obtain ⟨hjb, hjf⟩ := hKb j hj
    refine Orth.conj_fix_black cs χ a hjb ?_
    rcases (Bridge.mem_aPos cs a).1 ha_aPos with hpos | ⟨k, rfl⟩
    ·
      have hne : -simpleRoot j ≠ a := fun h => h1 ⟨j, hjb, h.symm⟩
      exact (Bridge.compat_neg_simpleRoot cs hirr χ j hpos).1 (hf'.2 _ hjf a ha hne)
    ·
      have hjk : j ≠ k := fun h => h1 ⟨k, h ▸ hjb, rfl⟩
      exact neg_simpleRoot_apply_ne hjk

theorem jvSR_amb [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    IsSimpAut (cpf cs χ) (Fx χ F16.Refl.SR) ∧
      (∀ u : W, ∀ v ∈ verts (cpf cs χ),
        Fx χ F16.Refl.SR (act cs u v) = act cs u (Fx χ F16.Refl.SR v)) ∧
      ∀ v ∈ verts (cpf cs χ), Fx χ F16.Refl.SR (Fx χ F16.Refl.SR v) = v := by
  refine CpfAut.jv_of_rule cs χ (Fx χ F16.Refl.SR) (fun a => Sphi χ (Rphi χ a)) (signSR χ)
    (fun a ha => Bridge.srphi_mem_aPos cs χ ha) (fun a ha => Bridge.srphi_srphi cs χ ha)
    (fun a _ => signSR_cases χ a) (fun a ha => signSR_srphi cs χ ha) (fun v hv => ?_)
    (srphi_gammaC cs hirr χ) (witness_SR cs hirr χ)
  show SRx χ v = _
  rw [(RLift.rlift cs χ hL v hv).2]
  unfold signSR
  split_ifs <;> simp

end JvSR

end F44
