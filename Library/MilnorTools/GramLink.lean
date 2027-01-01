/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.HopfGeTwo
public import Library.MilnorTools.TypeDThree

@[expose] public section

/-!
# A model of the root system, and an invariant form that is positive on the period cone

HAND PROOF.
1. `gram_link`: if two nodes are joined in the Coxeter graph then `M_ij > 2`, so the entry `-2 cos(π/M_ij)` is not `0`. The graph is connected, so a property of the nodes that passes along the entries that are not `0` holds for all nodes when it holds for one.
2. `model_ex`: the geometric form is positive definite, so there is a linear isometry from it to a Euclidean space. With the factor `√2` the simple roots have length `√2` and the Gram matrix `2 B(α_i, α_j)`. The image of the roots is finite, spans the space, is stable under its reflections and has the images of the simple roots as a simple system. It is irreducible by step 1.
3. `pos_base`: `setcmp` gives, for odd `m ≥ 3`, a period map whose period cone goes into the set of the paths with real end values, for each Euclidean model. The hypothesis `POSODDS` gives an invariant form of degree `mh + 2` whose real part is positive on this set. Written in the coordinates of the simple roots it is a homogeneous polynomial `P`. It is invariant under `W`, because each `w` is an element of the reflection group of the model, and its real part is positive on the period cone. The cone is stable under `W`, under the roots of unity of order `mh + 2` and under positive scalars by the same properties of the period map.
4. `irrH3x`: the graph of `H₃` is connected; the two edges from the middle node are read from the matrix by a finite check.

FIDELITY. This is a support file. It states no printed result: `pos_base` has the hypothesis `POSODDS` for the type of the group.
-/


set_option autoImplicit false

noncomputable section

open Topology Filter Set

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open ODDPLAN (IsPkg IsSt)

open FOLDU SETCMP

open scoped InnerProductSpace

section Mod

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "gf" => F16.CoxeterMatrix.geometricForm M

theorem gram_two (i j : B) : THMRED.gramOf M i j = 2 * gf (simpleRoot i) (simpleRoot j) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]; unfold THMRED.gramOf; ring

theorem gram_link (hM : F16.IsIrreducible M) (p : B → Prop) (hp : ∀ i j, p i → THMRED.gramOf M i j ≠ 0 → p j) (i j : B) (hi : p i) : p j := by
  obtain ⟨w⟩ := hM.2.preconnected i j
  induction w with
  | nil => exact hi
  | @cons x y z h w ih =>
    refine ih (hp _ _ hi fun h0 => ?_)
    have h3 : M x y ≠ 2 := by
      obtain ⟨hne, h3⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
      rcases h3 with h3 | h3
      · intro e; rw [e] at h3; exact absurd h3 (by simp)
      · intro e; rw [M.symmetric x y] at e; rw [e] at h3; exact absurd h3 (by simp)
    have h1 : x ≠ y := h.ne
    have h4 : M x y ≠ 1 := M.off_diagonal x y h1
    unfold THMRED.gramOf at h0
    have h5 : 0 < Real.cos (Real.pi / M x y) := by
      rcases Nat.eq_zero_or_pos (M x y) with h6 | h6
      · rw [h6]; simp
      · refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
        · have : 0 < Real.pi / M x y := div_pos Real.pi_pos (by exact_mod_cast h6)
          linarith [Real.pi_pos]
        · refine div_lt_div_of_pos_left Real.pi_pos (by norm_num) ?_
          exact_mod_cast (by omega : 2 < M x y)
    linarith

include cs in
/-- **THE MODEL** -/
theorem model_ex (hM : F16.IsIrreducible M) : ∃ (a : B → EuclideanSpace ℝ (Fin (Fintype.card B))) (Φ : Set (EuclideanSpace ℝ (Fin (Fintype.card B)))), THMRED.Realizes (THMRED.gramOf M) Φ a := by
  classical
  obtain ⟨φ, hφ⟩ := OBEDGE.ex_model cs
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  let E := EuclideanSpace ℝ (Fin (Fintype.card B))
  let ψ : (B →₀ ℝ) ≃ₗ[ℝ] E := φ.trans (LinearEquiv.smulOfNeZero ℝ E (√2) h2)
  have hψ : ∀ x y, ⟪ψ x, ψ y⟫_ℝ = 2 * gf x y := fun x y => by
    change ⟪√2 • φ x, √2 • φ y⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right, hφ, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  let a : B → E := fun i => ψ (simpleRoot i)
  let Φ : Set E := ψ '' roots cs
  have ha : a = ψ ∘ (Finsupp.basisSingleOne (R := ℝ) (ι := B)) := by funext i; simp [a, simpleRoot]
  have hmem : ∀ i, a i ∈ Φ := fun i => ⟨_, F16.Glue.simpleRoot_mem_roots cs i, rfl⟩
  have hgram : ∀ i j, ⟪a i, a j⟫_ℝ = THMRED.gramOf M i j := fun i j => (hψ _ _).trans (gram_two i j).symm
  have hsp : Submodule.span ℝ (Set.range a) = ⊤ := by
    rw [ha, Set.range_comp]
    have h3 := Submodule.map_span ψ.toLinearMap (Set.range (Finsupp.basisSingleOne (R := ℝ) (ι := B)))
    rw [Module.Basis.span_eq, Submodule.map_top, LinearEquiv.range] at h3
    exact h3.symm
  have hfin : (roots cs).Finite := by
    have : roots cs = Set.range fun p : W × B => ρ cs p.1 (simpleRoot p.2) := by
      ext v; constructor
      · rintro ⟨w, i, rfl⟩; exact ⟨(w, i), rfl⟩
      · rintro ⟨⟨w, i⟩, rfl⟩; exact ⟨w, i, rfl⟩
    rw [this]; exact Set.finite_range _
  have hroot : IsRootSystem Φ := by
    refine ⟨hfin.image _, ?_, ?_⟩
    · rintro _ ⟨u, ⟨w, i, rfl⟩, rfl⟩
      rw [hψ, F16.Glue.geometricForm_root_self]; norm_num
    · rintro _ ⟨u, ⟨w, i, rfl⟩, rfl⟩ _ ⟨v, hv, rfl⟩
      refine ⟨ρ cs (w * cs.simple i * w⁻¹) v, F16.Glue.geometricRepresentation_mem_roots cs _ hv, ?_⟩
      rw [refl_apply2 (by rw [hψ, F16.Glue.geometricForm_root_self]; norm_num), hψ, ← map_smul, ← map_sub]
      congr 1
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, F16.Glue.geometricRepresentation_apply_inv_apply]
      congr 2
      have h := F16.Glue.geometricForm_geometricRepresentation cs w (simpleRoot i) (ρ cs w⁻¹ v)
      rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
      rw [h]
  have hsimple : IsSimpleSystem Φ a := by
    refine ⟨hmem, ?_, ?_⟩
    · rw [ha]; exact (Finsupp.basisSingleOne (R := ℝ) (ι := B)).linearIndependent.map' ψ.toLinearMap ψ.ker
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨fun i => u i, ?_, ?_⟩
      · have h : u = ∑ i, u i • simpleRoot i := by
          ext j; simp [simpleRoot, Finsupp.single_apply]
        conv_lhs => rw [h]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
      · exact (F73.Bridge.root_nonneg_or_nonpos cs hu).1
  refine ⟨a, Φ, hroot, hsimple, ⟨?_, fun S hS => ?_⟩, hgram⟩
  · obtain ⟨i⟩ := hM.1
    exact ⟨a i, 0, fun h => by have := hroot.norm _ (hmem i); rw [h] at this; simp at this⟩
  · have h3 : ∀ i, a i ∉ S → ∀ x ∈ S, ⟪a i, x⟫_ℝ = 0 := by
      intro i hi' x hx
      by_contra hne
      have h4 := hS _ (Subgroup.subset_closure ⟨a i, hmem i, rfl⟩) x hx
      rw [refl_apply2 (hroot.norm _ (hmem i))] at h4
      have h5 : ⟪a i, x⟫_ℝ • a i ∈ S := by simpa using sub_mem hx h4
      exact hi' ((Submodule.smul_mem_iff _ hne).1 h5)
    by_cases h4 : ∃ i, a i ∈ S
    · right
      obtain ⟨i, hi'⟩ := h4
      have h5 := gram_link hM (fun i => a i ∈ S) (fun i j hi1 hij => by
        by_contra hj
        have := h3 j hj _ hi1
        rw [real_inner_comm, hgram] at this
        exact hij this) i
      rw [← top_le_iff, ← hsp, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact h5 j hi'
    · left
      push Not at h4
      rw [Submodule.eq_bot_iff]
      intro x hx
      have h5 : ∀ u ∈ Submodule.span ℝ (Set.range a), ⟪u, x⟫_ℝ = 0 := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h3 i (h4 i) x hx
        | zero => simp
        | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
        | smul c y _ hy => rw [real_inner_smul_left, hy, mul_zero]
      exact inner_self_eq_zero.1 (h5 x (by rw [hsp]; trivial))

end Mod

end MILROT

end

noncomputable section

open Topology Filter Set

namespace SETCMP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open ODDPLAN (IsPkg IsSt)

open FOLDU

open scoped InnerProductSpace

/-- the period cone of a type with the sentence `POSODDS`, its symmetries, and an invariant form that is positive on it -/
theorem pos_base {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : Odd m) (hm2 : 2 ≤ m) (hPO : REDS.POSODDS.{0} (THMRED.gramOf M) m) (st : B → B) (hst : IsSt cs χ st) :
    ∃ Φ' : VC cs ≃ₜ VC cs, EXTENDM.IsHolForm cs χ st m Φ' ∧
      (∀ w : W, ∀ z ∈ KC cs χ st m Φ', LINEZ.gC cs w z ∈ KC cs χ st m Φ') ∧
      (∀ ζ : ℂ, ζ ^ (m * χ.order + 2) = 1 → ∀ z ∈ KC cs χ st m Φ', ζ • z ∈ KC cs χ st m Φ') ∧
      (∀ r : ℝ, 0 < r → ∀ z ∈ KC cs χ st m Φ', (r : ℂ) • z ∈ KC cs χ st m Φ') ∧ IsClosed (insert 0 (KC cs χ st m Φ')) ∧ (KC cs χ st m Φ').Nonempty ∧
      ∃ P : MvPolynomial B ℂ, P.IsHomogeneous (m * χ.order + 2) ∧ (∀ (w : W) z, MvPolynomial.eval (LINEZ.gC cs w z) P = MvPolynomial.eval z P) ∧
        ∀ z ∈ KC cs χ st m Φ', 0 < (MvPolynomial.eval z P).re := by
  have hne : Nonempty B := hM.1
  obtain ⟨Φ', hH, hsc, ⟨e₁, he₁⟩, hin⟩ := setcmp.{0} cs hM χ m hm hm2 st hst
  obtain ⟨a, Ψ, hR⟩ := MILROT.model_ex cs hM
  have hG : IsGram M a := fun i j => (hR.gram i j).trans (MILROT.gram_two i j)
  have hs := hR.simple
  obtain ⟨l, hl, hlo⟩ := order_ex hG hR.root hs (THMRED.span_top hR.root hs hR.irred) χ
  have hcol : THMRED.IsCol (THMRED.gramOf M) χ.colour := fun i j hij h hc => h (by
    rw [MILROT.gram_two, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij hc, mul_zero])
  obtain ⟨f, hf, hfW, hfp⟩ := hPO χ.colour hcol _ Ψ a hR l hl
  rw [hlo] at hf hfp
  obtain ⟨P, hP, hPf⟩ := poly_ex hf a
  set D := m * χ.order + 2 with hD
  have hD0 : D ≠ 0 := by omega
  have hinv : ∀ (w : W) z, MvPolynomial.eval (LINEZ.gC cs w z) P = MvPolynomial.eval z P := fun w z => by
    obtain ⟨v, rfl⟩ := LINEZ.vc_surj cs z
    obtain ⟨g, hg, h⟩ := act_ex (cs := cs) hG hR.root hs w
    rw [LINEZ.gC_vc', hPf, hPf, TC_vc, TC_vc, ← hfW g hg (Tr a v.1, Tr a v.2)]
    simp only [h]; rfl
  have hpos : ∀ z ∈ KC cs χ st m Φ', 0 < (MvPolynomial.eval z P).re := by
    rintro _ ⟨h0, e, he, rfl⟩
    rw [hPf]
    exact hfp _ (hin _ Ψ a hG hR.root hs e he) fun h => h0 (TC_inj hs h)
  have hvz : ∀ z ∈ KC cs χ st m Φ', ∀ c : ℂ, c ≠ 0 → c • z ≠ 0 := fun z hz c hc => smul_ne_zero hc hz.1
  have hW : ∀ w : W, ∀ z ∈ KC cs χ st m Φ', LINEZ.gC cs w z ∈ KC cs χ st m Φ' := by
    rintro w _ ⟨h0, e, he, rfl⟩
    refine ⟨fun h => h0 ?_, w • e, ?_, (LINEZ.gC_vc cs w e).symm⟩
    · have h1 : LINEZ.gC cs w⁻¹ (LINEZ.gC cs w (vc cs e)) = vc cs e := by rw [LINEZ.gC_vc, LINEZ.gC_vc, inv_smul_smul]
      rw [← h1, h, map_zero]
    · show Φ' (w • e) ∈ Cone1 cs χ st m
      rw [hH.2.1]; exact cone_W hM χ hm2 hst w he
  have hrot : ∀ z ∈ KC cs χ st m Φ', Complex.exp (2 * Real.pi * Complex.I / (D : ℕ)) • z ∈ KC cs χ st m Φ' := by
    rintro _ ⟨h0, e, he, rfl⟩
    refine ⟨smul_ne_zero (Complex.exp_ne_zero _) h0, zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) e), ?_, ?_⟩
    · show Φ' (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) e)) ∈ Cone1 cs χ st m
      rw [hH.2.2.2.1, hH.2.2.2.1]; exact cone_rot hM χ hm2 hst he
    · rw [EXTENDM.zc_mv, EXTENDM.zc_mv, vc_mv, vc_mv, smul_smul, ← Complex.exp_add]
      congr 2
      rw [hD]; push_cast; ring
  have hroot : ∀ ζ : ℂ, ζ ^ D = 1 → ∀ z ∈ KC cs χ st m Φ', ζ • z ∈ KC cs χ st m Φ' := fun ζ hζ z hz => by
    obtain ⟨k, -, rfl⟩ := (Complex.isPrimitiveRoot_exp D hD0).eq_pow_of_pow_eq_one hζ
    induction k with
    | zero => simpa using hz
    | succ k ih => rw [pow_succ', mul_smul]; exact hrot _ (ih (by rw [← pow_mul, mul_comm k D, pow_mul, (Complex.isPrimitiveRoot_exp D hD0).pow_eq_one, one_pow]))
  have hscale : ∀ r : ℝ, 0 < r → ∀ z ∈ KC cs χ st m Φ', (r : ℂ) • z ∈ KC cs χ st m Φ' := by
    rintro r hr _ ⟨h0, e, he, rfl⟩
    refine ⟨smul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h0, _, hsc e he (Real.log r), ?_⟩
    rw [vc_mv, ← Complex.ofReal_exp, Real.exp_log hr]
  have hne' : (KC cs χ st m Φ').Nonempty := by
    refine ⟨vc cs e₁.1, fun h => ?_, e₁.1, he₁, rfl⟩
    have h1 := pr_ne cs (u := simpleRoot hne.some) ⟨1, _, by rw [map_one]; rfl⟩ e₁.2
    rw [h, map_zero] at h1; exact h1 rfl
  refine ⟨Φ', hH, hW, hroot, hscale, ?_, hne', P, hP, hinv, hpos⟩
  · have h1 : insert 0 (KC cs χ st m Φ') = vcH cs '' K1 cs χ st m Φ' := by
      ext z
      constructor
      · rintro (rfl | ⟨-, e, he, rfl⟩)
        · refine ⟨0, ?_, ?_⟩
          · show Φ' 0 ∈ Cone1 cs χ st m
            have h2 : Φ' (toVC cs 0) = toVC cs 0 := hH.1
            rw [map_zero] at h2
            rw [h2]; exact cone_zero hM χ hm2 hst
          · funext i; show vc cs 0 i = 0; show ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0; simp
        · exact ⟨e, he, rfl⟩
      · rintro ⟨e, he, rfl⟩
        by_cases h : vc cs e = 0
        · exact Or.inl h
        · exact Or.inr ⟨h, e, he, rfl⟩
    rw [h1]
    exact (vcH cs).isClosedMap _ ((cone_closed hM χ hm2 hst).preimage Φ'.continuous)

end SETCMP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP MvPolynomial

theorem irrH3x : F16.IsIrreducible CoxeterMatrix.H₃ := by
  have h : ∀ i : Fin 3, (F16.coxeterGraph CoxeterMatrix.H₃).Reachable i 1 := fun i => by
    by_cases hi : i = 1
    · rw [hi]
    · refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hi, Or.inl ?_⟩)
      revert hi; revert i; decide
  exact ⟨⟨0⟩, ⟨fun i j => (h i).trans (h j).symm⟩⟩

end
