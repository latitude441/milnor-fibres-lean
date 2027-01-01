/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step72.PosFace
public import Library.ParkingComplex.Step72.NegPart
public import Library.ParkingComplex.Step72.Lev
public import Library.ParkingComplex.Step72.Par
public import Library.ParkingComplex.Step72.Points
public import Library.ParkingComplex.Step72.Rot

@[expose] public section

/-!
# The vectors of a face of the cluster complex span a fixed space

HAND PROOF. Let `f` be a face of the cluster complex of an irreducible system. The theorem `full_face_fix` says that the vectors `x_a`, `a ∈ f`, are
linearly independent and that their span is the fixed space of some group element. Let `N` be the set of the nodes `i` with `-α_i ∈ f`, and `f⁺` the
set of the positive roots in `f`. Compatibility with `-α_i` means that the coordinate at `i` is `0`, so the roots of `f⁺` have coordinates only in
`J`, the complement of `N`. Put `f⁺` in the order of rising levels. By `pos_face_fix_on` the fixed space of `t_(r_1) ... t_(r_k) c_J` is the sum of
the space orthogonal to the `α_j`, `j ∈ J`, and the span of the `x_r`, `r ∈ f⁺`, and its dimension is `|N| + |f⁺| = |f|`. Let `p` be the product of
the white reflections of `N`; it fixes the `x_r`, `r ∈ f⁺`, and sends `x_(-α_i)`, `i ∈ N`, to `± x_(ρ_i)`, `ρ_i = R(-α_i)`, and these span the
orthogonal space. So the conjugate of the element by `p` has the fixed space spanned by all the `x_a`. The span has dimension `|f|`, so the vectors
are independent.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F72.FullFace

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem full_face_fix [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) :
    LinearIndependent ℝ (fun a : f => xv χ (a : B →₀ ℝ)) ∧
      ∃ z : W, LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs z - 1) =
        Submodule.span ℝ (xv χ '' (f : Set (B →₀ ℝ))) := by
  classical
  have memF : ∀ (s : Finset (Finset (B →₀ ℝ))) (p : Finset (B →₀ ℝ) → Prop) (inst : DecidablePred p)
      (a : Finset (B →₀ ℝ)), a ∈ @Finset.filter _ p inst s ↔ a ∈ s ∧ p a := by
    intro s p inst a
    exact Finset.mem_filter
  unfold gammaC at hf
  have hgf := (memF _ _ _ _).mp hf
  have hfA : f ⊆ aPos cs := Finset.mem_powerset.mp hgf.1
  have hfC : ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b := hgf.2
  set N : Finset B := Finset.univ.filter (fun i => -simpleRoot i ∈ f) with hN
  set X : Finset (B →₀ ℝ) := N.image (fun i => -simpleRoot i) with hX
  set fp : Finset (B →₀ ℝ) := f \ X with hfp
  have hXf : X ⊆ f := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hi).2
  have hinj : Function.Injective (fun i : B => -simpleRoot i) := by
    intro i j hij
    exact F59.BaseApi.bh_simpleRoot_injective (neg_inj.mp hij)
  have hXcard : X.card = N.card := Finset.card_image_of_injective _ hinj
  have hfp_pos : ∀ r ∈ fp, r ∈ positiveRoots cs := by
    intro r hr
    obtain ⟨hrf, hrX⟩ := Finset.mem_sdiff.mp hr
    rcases (F44.Bridge.mem_aPos cs r).mp (hfA hrf) with hpos | ⟨j, rfl⟩
    · exact hpos
    · exfalso
      exact hrX (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrf⟩, rfl⟩)
  have hfp_van : ∀ r ∈ fp, ∀ i ∈ N, r i = 0 := by
    intro r hr i hi
    obtain ⟨hrf, hrX⟩ := Finset.mem_sdiff.mp hr
    have hif : -simpleRoot i ∈ f := (Finset.mem_filter.mp hi).2
    have hne : -simpleRoot i ≠ r := by
      rintro rfl
      exact hrX (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    exact (Rot.compat_neg_simpleRoot cs χ i (hfA hrf)).mp (hfC _ hif r hrf hne)
  obtain ⟨l, hlnd, hlfp, hlord⟩ := Lev.exists_sorted cs hirr χ fp hfp_pos
  have hmeml : ∀ r, r ∈ l ↔ r ∈ fp := by
    intro r
    rw [← hlfp, List.mem_toFinset]
  have hface : l.toFinset ∈ gammaC χ := by
    rw [hlfp]
    unfold gammaC
    refine (memF _ _ _ _).mpr ⟨Finset.mem_powerset.mpr ((Finset.sdiff_subset).trans hfA), ?_⟩
    intro a ha b hb hab
    exact hfC a (Finset.sdiff_subset ha) b (Finset.sdiff_subset hb) hab
  set J : Finset B := Nᶜ with hJ
  obtain ⟨hker, hdim⟩ := PosFace.pos_face_fix_on cs hirr χ J l hlnd
    (fun r hr => hfp_pos r ((hmeml r).mp hr))
    (fun r hr i hi => hfp_van r ((hmeml r).mp hr) i (by simpa [hJ] using hi)) hface hlord
  set zJ : W := (l.map (rootRefl cs)).prod * (prodOn cs χ J true * prodOn cs χ J false) with hzJ
  set K : Submodule ℝ (B →₀ ℝ) :=
    LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs zJ - 1) with hK
  set g : W := prodOn cs χ N false with hg
  set ψ : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := F16.CoxeterSystem.geometricRepresentation cs g with hψ
  have hψψ : ∀ v, ψ (ψ v) = v := by
    intro v
    show F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ N false)
      (F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ N false) v) = v
    rw [← F16.Glue.geometricRepresentation_mul_apply, Prim.prodOn_mul_self,
      F16.Glue.geometricRepresentation_one_apply]
  have hnegpt : ∀ i ∈ N, ψ (xv χ (-simpleRoot i)) =
      if χ.colour i = true then -xv χ (rhoLev χ i) else xv χ (rhoLev χ i) :=
    fun i hi => NegPart.negpt cs χ N hi
  have hfixv : ∀ r ∈ fp, ψ (xv χ r) = xv χ r :=
    fun r hr => NegPart.fix_xv_of_vanish cs χ N r (hfp_van r hr)
  have hperp : ((⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j))) :
      Submodule ℝ (B →₀ ℝ)) = Submodule.span ℝ ((fun i => xv χ (rhoLev χ i)) '' (N : Set B)) :=
    NegPart.perp_eq_span cs χ N
  have hA : Submodule.span ℝ (ψ '' (xv χ '' (f : Set (B →₀ ℝ)))) = K := by
    rw [hker]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨y, ⟨a, ha, rfl⟩, rfl⟩
      by_cases haX : a ∈ X
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp haX
        refine Submodule.mem_sup_left ?_
        rw [hperp]
        have hmem : xv χ (rhoLev χ i) ∈
            Submodule.span ℝ ((fun i => xv χ (rhoLev χ i)) '' (N : Set B)) :=
          Submodule.subset_span ⟨i, hi, rfl⟩
        rw [hnegpt i hi]
        split_ifs
        · exact Submodule.neg_mem _ hmem
        · exact hmem
      · have hafp : a ∈ fp := Finset.mem_sdiff.mpr ⟨ha, haX⟩
        refine Submodule.mem_sup_right ?_
        rw [hfixv a hafp]
        exact Submodule.subset_span ⟨a, (hmeml a).mpr hafp, rfl⟩
    · refine sup_le ?_ ?_
      · rw [hperp, Submodule.span_le]
        rintro x ⟨i, hi, rfl⟩
        have hif : -simpleRoot i ∈ f := (Finset.mem_filter.mp hi).2
        have hmem : ψ (xv χ (-simpleRoot i)) ∈ Submodule.span ℝ (ψ '' (xv χ '' (f : Set (B →₀ ℝ)))) :=
          Submodule.subset_span ⟨xv χ (-simpleRoot i), ⟨-simpleRoot i, hif, rfl⟩, rfl⟩
        rw [hnegpt i hi] at hmem
        split_ifs at hmem
        · simpa using Submodule.neg_mem _ hmem
        · exact hmem
      · rw [Submodule.span_le]
        rintro x ⟨r, hr, rfl⟩
        have hrfp : r ∈ fp := (hmeml r).mp hr
        have hrf : r ∈ f := (Finset.mem_sdiff.mp hrfp).1
        rw [SetLike.mem_coe, ← hfixv r hrfp]
        exact Submodule.subset_span ⟨xv χ r, ⟨r, hrf, rfl⟩, rfl⟩
  have hB : Submodule.span ℝ (xv χ '' (f : Set (B →₀ ℝ))) = K.map ψ := by
    rw [← hA, Submodule.map_span, Set.image_image]
    simp only [hψψ, Set.image_id']
  have hconj : ∀ v, F16.CoxeterSystem.geometricRepresentation cs (g * zJ * g) v =
      ψ (F16.CoxeterSystem.geometricRepresentation cs zJ (ψ v)) := by
    intro v
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
  have hmemK : ∀ u, u ∈ K ↔ F16.CoxeterSystem.geometricRepresentation cs zJ u = u := by
    intro u
    rw [hK, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  have hC : LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (g * zJ * g) - 1) = K.map ψ := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, Submodule.mem_map]
    constructor
    · intro hv
      refine ⟨ψ v, (hmemK _).mpr ?_, hψψ v⟩
      rw [hconj] at hv
      have h2 := congrArg ψ hv
      rwa [hψψ] at h2
    · rintro ⟨u, hu, rfl⟩
      rw [hconj, hψψ, (hmemK u).mp hu]
  have hmapmap : (K.map ψ).map ψ = K := by
    rw [← Submodule.map_comp]
    have : ψ ∘ₗ ψ = LinearMap.id := LinearMap.ext hψψ
    rw [this, Submodule.map_id]
  have hDim : Module.finrank ℝ (K.map ψ) = Module.finrank ℝ K := by
    apply le_antisymm (Submodule.finrank_map_le ψ K)
    calc Module.finrank ℝ K = Module.finrank ℝ ((K.map ψ).map ψ) := by rw [hmapmap]
      _ ≤ Module.finrank ℝ (K.map ψ) := Submodule.finrank_map_le ψ _
  have hNle : N.card ≤ Fintype.card B := Finset.card_le_univ N
  have hJcard : J.card = Fintype.card B - N.card := by rw [hJ, Finset.card_compl]
  have hlen : l.length = fp.card := by rw [← hlfp, List.toFinset_card_of_nodup hlnd]
  have hfpcard : fp.card = f.card - N.card := by rw [hfp, Finset.card_sdiff_of_subset hXf, hXcard]
  have hNf : N.card ≤ f.card := hXcard ▸ Finset.card_le_card hXf
  have hfinK : Module.finrank ℝ K = f.card := by
    rw [hdim, hJcard, hlen, hfpcard]
    omega
  refine ⟨?_, ⟨g * zJ * g, by rw [hC, hB]⟩⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe]
  have hrange : Set.range (fun a : f => xv χ (a : B →₀ ℝ)) = xv χ '' (f : Set (B →₀ ℝ)) := by
    ext x
    simp
  rw [hrange, Set.finrank, hB, hDim, hfinK]

end F72.FullFace
