/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SignFan
public import Library.MilnorTools.ForkAltProdZero

@[expose] public section

/-!
# The multiplication by `ζ = e^(iπ/(h+2))` acts on the doubled cluster complex

HAND PROOF. The complex `Xi` has two copies of the vertices of the cluster complex, and a facet is a pair of facets, one in each copy, that are linked. The vertex map `Zv` sends `v` in the first copy to `v` in the second copy, and `v` in the second copy to `R v` in the first copy, with `R` the rotation.
1. `ray_true`, `ray_R0`: the angle of the ray of `v` in the second copy is the angle in the first copy plus `π/(h+2)`, and `R` turns the rays by two such steps. By the addition formulas of sine and cosine, the ray of `Zv v` is `ζ` times the ray of `v`.
2. `adj_zeta`: if `v` in the first copy and `w` in the second copy are linked, then `R w` and `v` are linked. The link condition is written by the levels of the roots. The proof collects the facts about levels (each positive or negative simple root has one level from `0` to `h+1`; `R` adds `2` to the level modulo `h+2`, and changes the sign of the point when the level passes `h`), and about the alternating products of the two colour products on the fundamental weights. With these facts `ROTCM.mixedAdj_zeta` gives the claim.
3. `Xi_zeta`: a face of `Xi` lies in a facet from a linked pair `(f, g)`. The image of this facet by `Zv` is the facet from the pair `(R g, f)`. `R g` is a facet, and by step 2 the pair is linked. So the image of the face is a face.

FIDELITY. This is a support file and states no printed result.
-/

namespace FANZETA

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Multiplication by `ζ = exp(iπ/(h+2))` on `V ⊕ iV` (pairs of a real and an imaginary part). -/
noncomputable def zmul (χ : Bicolouring cs) (z : (B →₀ ℝ) × (B →₀ ℝ)) : (B →₀ ℝ) × (B →₀ ℝ) :=
  (Real.cos (Real.pi / ((χ.order : ℝ) + 2)) • z.1 - Real.sin (Real.pi / ((χ.order : ℝ) + 2)) • z.2,
    Real.sin (Real.pi / ((χ.order : ℝ) + 2)) • z.1 + Real.cos (Real.pi / ((χ.order : ℝ) + 2)) • z.2)

end Defs

end FANZETA

namespace FANZETA

open F1 F16 F74

open HXT41 (levIdx)

open ROTCM (altInv rev_omega wrap_omega)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Zeta

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- the rule of the mixed pairs under the quarter of the rotation: if `v` (first copy) and `w` (second copy) are linked, so are `R w` and `v`
(the step `hZ` in the proof of `ROTCM.mixedAdj_rot`) -/
theorem adj_zeta (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {v w : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hw : w ∈ verts (cpf cs χ))
    (h : mixedAdj cs χ ω k v w) : mixedAdj cs χ ω k (Rx χ w) v := by
  have hDEC := HXT41.eq_kDec_of_isDecoration cs hM χ hk
  have hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a) := HXT41.levIdx_spec cs hM χ
  have hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p := HXT41.levIdx_eq cs hM χ
  have hABS : ∀ {v w : CPFVtx B}, v.root ∈ aPos cs → w.root ∈ aPos cs → absDk χ k v w = ((levIdx χ w.root : ℤ) + 1 - (levIdx χ v.root : ℤ)).natAbs :=
    HXT43.absDk_eq cs χ k hDEC hSPEC
  have hL := F44.OptApi.levelsL1_at cs hM χ
  have hsq : ∀ e : Bool, χ.prod e * χ.prod e = 1 := F44.Bridge.prod_mul_self cs χ
  have hINV : ∀ (e : Bool) (L : ℕ), (altProd (χ.prod e) (χ.prod (!e)) L)⁻¹ =
      if L % 2 = 0 then altProd (χ.prod (!e)) (χ.prod e) L else altProd (χ.prod e) (χ.prod (!e)) L := fun e L => altInv (hsq e) (hsq _) L
  have hFIX : ∀ (e : Bool) {j : B}, χ.colour j ≠ e → CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω j) = ω j := HXT71.prod_omega cs χ hω
  have hRED : ∀ (e : Bool) (L : ℕ) {j : B}, (Even L ↔ χ.colour j ≠ e) →
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) (L + 1)) (ω j) =
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) L) (ω j) := HXT71.altProd_succ_omega cs χ hω
  have hAW : χ.AWWord := (F16.Glue.awWord_iff_F9 χ).mpr (F9.lemmaAW_word cs ((F16.Glue.isIrreducible_iff_F9 M).mp hM) (F16.Glue.toF9 χ))
  have hW0 := HXT71.longest_mul_longest cs
  have hROOT : ∀ {v : CPFVtx B}, v ∈ verts (cpf cs χ) → v.root ∈ aPos cs := fun h => ((F44.Vert.mem_verts_cpf cs χ _).1 h).1
  have htop := F44.top_levels cs χ hL
  have hRXV : ∀ {w : CPFVtx B}, w ∈ verts (cpf cs χ) → Rx χ w ∈ verts (cpf cs χ) := F47.OptApi.rx_mem_verts cs χ
  have hRX : ∀ {w : CPFVtx B}, w ∈ verts (cpf cs χ) → Rx χ w = ⟨Rphi χ w.root, if χ.order ≤ levIdx χ w.root then -w.pt else w.pt⟩ := by
    intro w hw
    rw [(F44.rx_eq cs χ hL w hw).1]
    have hr := hROOT hw
    have hiff : ((∃ i, χ.colour i = false ∧ w.root = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ w.root = -simpleRoot i) ↔ χ.order ≤ levIdx χ w.root := by
      constructor
      · rintro (h | h)
        · have : w.root ∈ lev χ χ.order := by rw [htop.1]; exact h
          rw [hLEV (by omega) this]
        · have : w.root ∈ lev χ (χ.order + 1) := by rw [htop.2]; exact h
          rw [hLEV (by omega) this]; omega
      · intro h
        obtain ⟨h1, h2⟩ := hSPEC hr
        rcases (show levIdx χ w.root = χ.order ∨ levIdx χ w.root = χ.order + 1 by omega) with e | e
        · rw [e, htop.1] at h2; exact Or.inl h2
        · rw [e, htop.2] at h2; exact Or.inr h2
    by_cases h : χ.order ≤ levIdx χ w.root
    · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.1 h')]
  have hLEVR : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ (Rphi χ a) = if levIdx χ a < χ.order then levIdx χ a + 2 else levIdx χ a - χ.order := by
    intro a ha
    obtain ⟨h1, h2⟩ := hSPEC ha
    have h3 : Rphi χ a ∈ lev χ ((levIdx χ a + 2) % (χ.order + 2)) := by
      rw [← hL.2.2 _ h1]; exact ⟨a, h2, rfl⟩
    have h4 := hLEV (by have := Nat.mod_lt (levIdx χ a + 2) (show 0 < χ.order + 2 by omega); omega) h3
    rw [h4]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show levIdx χ a + 2 = (levIdx χ a - χ.order) + (χ.order + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact ROTCM.mixedAdj_zeta cs hM χ hω k (rev_omega cs χ hINV hFIX hRED) (wrap_omega cs χ hINV hFIX hRED hW0 (HXT71.altProd_mul_longest cs hM χ) hAW)
      hROOT (fun ha => (hSPEC ha).1) hABS hRX hRXV hLEVR
      (HXT70.colour_label cs χ hω hSPEC (HXT42.lev_even cs hM χ hω) (HXT42.lev_odd cs hM χ hω)) hW0 (HXT71.longest_omega cs hω) hv hw h

/-- the vertex map of `ζ` -/
noncomputable def Zv {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : XiVtx B) : XiVtx B := if v.half then ⟨false, Rx χ v.vtx⟩ else ⟨true, v.vtx⟩

theorem Zv_true {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : CPFVtx B) : Zv χ ⟨true, v⟩ = ⟨false, Rx χ v⟩ := rfl

theorem zmul_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : (B →₀ ℝ) × (B →₀ ℝ)) : zmul χ z = ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)) z := rfl

theorem ray_true {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : CPFVtx B) :
    xiRay χ k ⟨true, v⟩ = zmul χ (xiRay χ k ⟨false, v⟩) := by
  have e : xiAngle χ k ⟨true, v⟩ = Real.pi / ((χ.order : ℝ) + 2) + xiAngle χ k ⟨false, v⟩ := by unfold xiAngle; simp; ring
  unfold xiRay zmul
  rw [e, Real.cos_add, Real.sin_add]
  simp only [smul_smul, ← sub_smul, ← add_smul]

theorem ray_R0 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : xiRay χ k ⟨false, Rx χ v⟩ = zmul χ (xiRay χ k ⟨true, v⟩) := by
  rw [ROTCM.ray_R cs χ k hk false hv, ray_true, zmul_eq, zmul_eq, ← ROTCM.rotL_add]
  congr 2; ring

theorem Xi_zeta (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) : c.image (Zv χ) ∈ Xi cs χ ω k := by
  classical
  unfold Xi at hc ⊢
  obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
  unfold xiFacets at hf
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨hq', hadj⟩ := Finset.mem_filter.1 hq
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq'
  have hV : ∀ {s : Finset (CPFVtx B)}, s ∈ F1.facets (cpf cs χ) → ∀ v ∈ s, v ∈ verts (cpf cs χ) := fun hs v hv =>
    cpf_face_subset_verts cs χ _ (Finset.mem_filter.1 hs).1 hv
  have hR := ROTCM.facet_R (F18.CoxFactor.mk B M W cs χ hM) h2
  refine Finset.mem_biUnion.2 ⟨(q.2.image (Rx χ)).image (XiVtx.mk false) ∪ q.1.image (XiVtx.mk true), ?_, ?_⟩
  · unfold xiFacets
    refine Finset.mem_image.2 ⟨(q.2.image (Rx χ), q.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hR, h1⟩, ?_⟩, rfl⟩
    intro v hv v' hv'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    exact adj_zeta cs hM χ hω k hk (hV h1 _ hv') (hV h2 x hx) (hadj _ hv' x hx)
  · rw [Finset.mem_powerset] at hcf ⊢
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 (hcf hv) with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy))

end Zeta

end FANZETA
