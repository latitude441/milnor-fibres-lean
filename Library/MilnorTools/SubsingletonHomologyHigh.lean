/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ShellOfKey
public import Library.MilnorTools.OsignInsertDelete

@[expose] public section

/-!
# The reduced rational homology of the cluster complex is zero below the top degree

HAND PROOF. (1) `entry_eq`: the entry of the integral boundary matrix at a face `s` and a facet `t` of `s` is the entry of the rational one: both are the sign of the vertex `s ∖ t`, and both are 0 if `t` is not in `s`.
(2) `hq_of_hz`: if the reduced integral homology in the degree `k - 1` is 0, so is the rational one. Let `z` be a rational cycle. Multiply it with a common denominator `d` (`clear_den`): `d z` is an integral cycle. So it is an integral boundary `∂ b`, and `z = ∂(b/d)` (`lift_boundary`).
(3) `homology_ne_dim`: for a Cohen-Macaulay complex the homology is 0 in each degree that is not the dimension. Below the dimension this is the definition at the link of the empty face, which is the complex. Above it there are no faces.
(4) `xc_image`, `xc_shellable`, `xc_dim`: the complex `CPF(W)` with its vertices as a type is the complex `CPF(W)`; it is shellable and has the dimension `|B| - 1` (`CPFS.unitProof_CPFS`). A shellable complex is Cohen-Macaulay (`SHCM.unitProof_SHCM`). So (2) and (3) give the result (`unitProof_G1D`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace G1D

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def UNIT_G1D : Prop := LTJ.G1

end G1D

namespace HXG1DAux

open Finset F1

section Bridge

variable {V : Type} [Fintype V] [LinearOrder V]

def icoef (s t : Finset V) : ℤ := ∑ v ∈ s, if s.erase v = t then F1.sign s v else 0

def eG (X : Finset (Finset V)) (k : ℕ) (n : ℤ) (hn : n + 1 = k) : LCTRO.Fc V X k ≃ faces X n where
  toFun σ := ⟨σ.1, by
    simp only [faces, Finset.mem_filter]
    exact ⟨σ.2.1, by rw [σ.2.2, hn]⟩⟩
  invFun t := ⟨t.1, by
    have h := t.2
    simp only [faces, Finset.mem_filter] at h
    exact ⟨h.1, by omega⟩⟩
  left_inv σ := rfl
  right_inv t := rfl

theorem entry_eq (s t : Finset V) (hc : s.card = t.card + 1) : ((icoef s t : ℤ) : ℚ) = LCTRO.bcoef s t := by
  unfold LCTRO.bcoef icoef
  by_cases ht : t ⊆ s
  · rw [if_pos ⟨ht, hc.symm⟩]
    have hfilt : s.filter (fun v => s.erase v = t) = s \ t := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hv, he⟩
        refine ⟨hv, fun hvt => ?_⟩
        rw [← he] at hvt
        simp at hvt
      · rintro ⟨hv, hvt⟩
        refine ⟨hv, ?_⟩
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rw [Finset.mem_erase]
          exact ⟨fun h => hvt (h ▸ hx), ht hx⟩
        · rw [Finset.card_erase_of_mem hv]
          omega
    rw [← Finset.sum_filter, hfilt]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    simp [F1.sign]
  · rw [if_neg (fun h => ht h.1)]
    have : ∀ v ∈ s, ¬ s.erase v = t := by
      intro v _ he
      exact ht (he ▸ Finset.erase_subset v s)
    rw [Finset.sum_eq_zero (fun v hv => if_neg (this v hv))]
    simp

/-- Clearing denominators: a rational vector times a common denominator is integral. -/
theorem clear_den {ι : Type} [Fintype ι] (z : ι → ℚ) :
    ∃ (d : ℕ) (zi : ι → ℤ), 0 < d ∧ ∀ i, (zi i : ℚ) = (d : ℚ) * z i := by
  refine ⟨∏ i, (z i).den, fun i => (((∏ j, (z j).den) / (z i).den : ℕ) : ℤ) * (z i).num, ?_, ?_⟩
  · exact Finset.prod_pos (fun i _ => (z i).den_pos)
  · intro i
    have hd : (z i).den ∣ ∏ j, (z j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨c, hc⟩ := hd
    have hpos : 0 < (z i).den := (z i).den_pos
    dsimp only
    rw [hc, Nat.mul_div_cancel_left c hpos]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring

/-- An integer boundary relation lifts a rational vector to a rational boundary. -/
theorem lift_boundary {ι κ : Type} [Fintype ι] [Fintype κ] (Bq : Matrix ι κ ℚ) (Bz : Matrix ι κ ℤ)
    (hB : ∀ i l, ((Bz i l : ℤ) : ℚ) = Bq i l) (z : ι → ℚ)
    (hyp : ∀ (d : ℕ) (zi : ι → ℤ), 0 < d → (∀ i, (zi i : ℚ) = d * z i) → ∃ b : κ → ℤ, Bz.mulVec b = zi) :
    ∃ w : κ → ℚ, Bq.mulVec w = z := by
  obtain ⟨d, zi, hd, hzi⟩ := clear_den z
  obtain ⟨b, hb⟩ := hyp d zi hd hzi
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨fun l => (b l : ℚ) / d, ?_⟩
  funext i
  have h1 := congrFun hb i
  have h2 := hzi i
  rw [← h1] at h2
  simp only [Matrix.mulVec, dotProduct] at h2 ⊢
  push_cast at h2
  have : ∑ l, Bq i l * ((b l : ℚ) / d) = (∑ l, ((Bz i l : ℤ) : ℚ) * (b l : ℚ)) / d := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    rw [← hB i l]
    ring
  rw [this, h2]
  field_simp

/-- The rational cycle condition in LCTRO's indexing, read face by face. -/
theorem cycle_rows (X : Finset (Finset V)) (k : ℕ) (z : LCTRO.Fc V X k → ℚ) (hz : z ∈ LCTRO.Z V X k)
    (τ : Finset V) (hτ : τ ∈ X) (hk : τ.card + 1 = k) :
    ∑ σ : LCTRO.Fc V X k, LCTRO.bcoef σ.1 τ * z σ = 0 := by
  cases k with
  | zero => omega
  | succ j =>
    simp only [LCTRO.Z, LinearMap.mem_ker] at hz
    have := congrFun hz ⟨τ, hτ, by omega⟩
    unfold LCTRO.bd at this
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    exact this

theorem hq_of_hz (X : Finset (Finset V)) (k : ℕ) (h : Subsingleton (homology X ((k : ℤ) - 1))) :
    Subsingleton (LCTRO.H V X k) := by
  have key : ∀ z ∈ LCTRO.Z V X k, z ∈ LCTRO.B V X k := by
    intro z hz
    have hlift := lift_boundary (Matrix.of (fun (τ : LCTRO.Fc V X k) (σ : LCTRO.Fc V X (k + 1)) => LCTRO.bcoef σ.1 τ.1))
      (Matrix.of (fun (τ : LCTRO.Fc V X k) (σ : LCTRO.Fc V X (k + 1)) => icoef σ.1 τ.1))
      (fun τ σ => by simp only [Matrix.of_apply]; exact entry_eq σ.1 τ.1 (by rw [σ.2.2, τ.2.2])) z ?_
    · obtain ⟨w, hw⟩ := hlift
      exact ⟨w, hw⟩
    intro d zi hd hzi
    let e1 := eG X k ((k : ℤ) - 1) (by ring)
    let e2 := eG X (k + 1) ((k : ℤ) - 1 + 1) (by push_cast; ring)
    let c : Chains X ((k : ℤ) - 1) := fun t => zi (e1.symm t)
    have hc : c ∈ LinearMap.ker (F1.bd X ((k : ℤ) - 1) ((k : ℤ) - 1 - 1)) := by
      rw [LinearMap.mem_ker]
      funext t'
      have h2 := t'.2
      simp only [faces, Finset.mem_filter] at h2
      have hk1 : t'.1.card + 1 = k := by omega
      have hrow := cycle_rows X k z hz t'.1 h2.1 hk1
      show (∑ s : faces X ((k : ℤ) - 1), F1.bdMatrix X ((k : ℤ) - 1) ((k : ℤ) - 1 - 1) t' s * c s) = 0
      rw [← Equiv.sum_comp e1]
      apply Int.cast_injective (α := ℚ)
      push_cast
      have : ∀ σ : LCTRO.Fc V X k,
          ((F1.bdMatrix X ((k : ℤ) - 1) ((k : ℤ) - 1 - 1) t' (e1 σ) : ℤ) : ℚ) * ((c (e1 σ) : ℤ) : ℚ) =
            (d : ℚ) * (LCTRO.bcoef σ.1 t'.1 * z σ) := by
        intro σ
        have he := entry_eq σ.1 t'.1 (by rw [σ.2.2]; omega)
        have hce : c (e1 σ) = zi σ := by simp [c]
        rw [hce, hzi]
        have hm : F1.bdMatrix X ((k : ℤ) - 1) ((k : ℤ) - 1 - 1) t' (e1 σ) = icoef σ.1 t'.1 := rfl
        rw [hm, he]
        ring
      rw [Finset.sum_congr rfl (fun σ _ => this σ), ← Finset.mul_sum, hrow]
      simp
    have h0 : (Submodule.Quotient.mk ⟨c, hc⟩ : homology X ((k : ℤ) - 1)) = 0 := Subsingleton.elim _ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
    obtain ⟨b', hb'⟩ := h0
    refine ⟨fun σ => b' (e2 σ), ?_⟩
    funext τ
    have hbτ := congrFun hb' (e1 τ)
    have hct : c (e1 τ) = zi τ := by simp [c]
    simp only [Submodule.coe_subtype] at hbτ
    rw [hct] at hbτ
    rw [← hbτ]
    show (∑ σ : LCTRO.Fc V X (k + 1), icoef σ.1 τ.1 * b' (e2 σ)) =
      ∑ s : faces X ((k : ℤ) - 1 + 1), F1.bdMatrix X ((k : ℤ) - 1 + 1) ((k : ℤ) - 1) (e1 τ) s * b' s
    rw [← Equiv.sum_comp e2]
    rfl
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on with
  | H x =>
    induction b using Submodule.Quotient.induction_on with
    | H y =>
      show (Submodule.Quotient.mk x : (LCTRO.Z V X k) ⧸ _) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      exact (LCTRO.B V X k).sub_mem (key x.1 x.2) (key y.1 y.2)

end Bridge

section Conc

variable {V : Type} [LinearOrder V]

theorem link_empty (Δ : Finset (Finset V)) : link Δ ∅ = Δ := by
  ext t
  simp [link]

theorem faces_eq_empty (Δ : Finset (Finset V)) {i : ℤ} (hi : dim Δ < i) : faces Δ i = ∅ := by
  apply Finset.filter_false_of_mem
  intro s hs hc
  have h1 : s.card ≤ Δ.sup Finset.card := Finset.le_sup (f := Finset.card) hs
  have h2 : ((s.card : ℕ) : ℤ) ≤ ((Δ.sup Finset.card : ℕ) : ℤ) := by exact_mod_cast h1
  unfold dim at hi
  omega

theorem subsingleton_homology_high (Δ : Finset (Finset V)) {i : ℤ} (hi : dim Δ < i) :
    Subsingleton (homology Δ i) := by
  have : IsEmpty (faces Δ i) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨s, hs⟩ := x
    rw [faces_eq_empty Δ hi] at hs
    simp at hs
  have : Subsingleton (Chains Δ i) := inferInstance
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on with
  | H x =>
    induction b using Submodule.Quotient.induction_on with
    | H y =>
      congr 1
      exact Subtype.ext (Subsingleton.elim _ _)

/-- Reduced homology over `ℤ` of a Cohen-Macaulay complex vanishes in every degree other than the dimension. -/
theorem homology_ne_dim (Δ : Finset (Finset V)) (h : IsCM Δ) (i : ℤ) (hi : i ≠ dim Δ) :
    Subsingleton (homology Δ i) := by
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have := h.2 ∅ h.1.1 i (by rwa [link_empty])
    rwa [link_empty] at this
  · exact subsingleton_homology_high Δ hgt

end Conc

section CPF

open F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem xc_image (Q : CoxFactor) :
    (LTJ.Xc Q).image (Finset.map (Function.Embedding.subtype _)) = cpf Q.cs Q.chi := by
  classical
  ext f
  simp only [Finset.mem_image, LTJ.Xc, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact hs
  · intro hf
    have hv : ∀ v ∈ f, v ∈ verts (cpf Q.cs Q.chi) := by
      intro v hv
      simp only [verts, Finset.mem_filter, Finset.mem_biUnion, id]
      exact ⟨⟨f, hf, hv⟩, (cpf_isComplex Q.cs Q.chi).2 f hf {v} (Finset.singleton_subset_iff.mpr hv)⟩
    refine ⟨f.subtype (fun v => v ∈ verts (cpf Q.cs Q.chi)), ?_, ?_⟩
    · rw [Finset.subtype_map_of_mem hv]
      exact hf
    · exact Finset.subtype_map_of_mem hv

theorem xc_shellable (Q : CoxFactor) : SHL.Shellable (LTJ.Xc Q) := by
  have h := (CPFS.unitProof_CPFS.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi).1
  rw [← xc_image Q] at h
  exact (HXSHCMAux.shellable_map_iff _ _).mp h

theorem xc_dim (Q : CoxFactor) : dim (LTJ.Xc Q) + 1 = (Fintype.card Q.B : ℤ) := by
  have h := (CPFS.unitProof_CPFS.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi).2
  rw [← xc_image Q] at h
  have hs : ((LTJ.Xc Q).image (Finset.map (Function.Embedding.subtype _))).sup Finset.card =
      (LTJ.Xc Q).sup Finset.card := by
    rw [Finset.sup_image]
    congr 1
    funext s
    simp
  unfold dim at h ⊢
  rw [hs] at h
  exact h

end CPF

end HXG1DAux

open F1 F16 F18 in
attribute [local instance high] Finset.decidableDforallFinset in
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder in
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite in
theorem G1D.unitProof_G1D : G1D.UNIT_G1D := by
  intro Q k hk
  apply HXG1DAux.hq_of_hz
  have hcm : IsCM (LTJ.Xc Q) := SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ (HXG1DAux.xc_shellable Q)
  have hdim := HXG1DAux.xc_dim Q
  apply HXG1DAux.homology_ne_dim _ hcm
  intro he
  apply hk
  omega
