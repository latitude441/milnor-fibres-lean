/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.ActOne
public import Library.MilnorLevels.VertexMoves
public import Library.MilnorTools.ImageCones

@[expose] public section

/-!
# The symmetries of the doubled cluster fan

HAND PROOF. The doubled cluster fan is complete (imported). An injective linear map that takes the rays of a face to positive multiples of the rays of its image face takes the cone onto the cone (`image_cone`). The induced map on the finite set
of cones is injective, so it is onto (`image_cones`). Use this for three kinds of maps: `W`, the multiplication by `ζ = exp(πi/(h+2))`, and the complex conjugation. On the rays, `ζ` takes the first copy of a vertex to the second copy, and the second copy
to the first copy of its image under the rotation of the cluster complex; the conjugation acts by the two reflections `S` and `SR` of the complex. So each map permutes the cones (`Xi_act`, `Xi_zeta`, `xiSym_glue`).

FIDELITY. This is a support file; it states no printed result.
-/

namespace FANZETA

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Complex conjugation on `V ⊕ iV`. -/
noncomputable def conj (z : (B →₀ ℝ) × (B →₀ ℝ)) : (B →₀ ℝ) × (B →₀ ℝ) := (z.1, -z.2)

/-- An element `w` of the group on `V ⊕ iV`. -/
noncomputable def wmul (cs : CoxeterSystem M W) (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : (B →₀ ℝ) × (B →₀ ℝ) :=
  (F16.CoxeterSystem.geometricRepresentation cs w z.1, F16.CoxeterSystem.geometricRepresentation cs w z.2)

/-- The set of the cones of the doubled cluster fan. -/
noncomputable def cones [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) :
    Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) := {K | ∃ c ∈ Xi cs χ ω k, K = coneOf (xiRay χ k) c}

end Defs

def UNIT_FANZETA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ((∀ w : W, (fun K => wmul cs w '' K) '' cones cs χ ω k = cones cs χ ω k) ∧
        (fun K => zmul χ '' K) '' cones cs χ ω k = cones cs χ ω k ∧
        (fun K => conj '' K) '' cones cs χ ω k = cones cs χ ω k) ∧
      ∀ v ∈ verts (cpf cs χ),
        (∀ w : W, act cs w v ∈ verts (cpf cs χ) ∧ ∀ b, wmul cs w (xiRay χ k ⟨b, v⟩) = xiRay χ k ⟨b, act cs w v⟩) ∧
        (Rx χ v ∈ verts (cpf cs χ) ∧ zmul χ (xiRay χ k ⟨false, v⟩) = xiRay χ k ⟨true, v⟩ ∧ zmul χ (xiRay χ k ⟨true, v⟩) = xiRay χ k ⟨false, Rx χ v⟩) ∧
        Sx χ v ∈ verts (cpf cs χ) ∧ SRx χ v ∈ verts (cpf cs χ) ∧ conj (xiRay χ k ⟨false, v⟩) = xiRay χ k ⟨false, Sx χ v⟩ ∧
          conj (xiRay χ k ⟨true, v⟩) = xiRay χ k ⟨true, SRx χ v⟩

end FANZETA

namespace FANZETA

open F1 F16 F74

open HXT41 (levIdx)

open ROTCM (altInv rev_omega wrap_omega)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Cone

variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U}

/-- a linear injective map that sends the rays of a face to the rays of the image face sends the cone to the cone -/
theorem image_cone {c : Finset ι} (hI : LinearIndependent ℝ fun a : c => ρ (a : ι)) (L : U →ₗ[ℝ] U) (hL : Function.Injective L) (Z : ι → ι)
    (hZ : ∀ a ∈ c, ρ (Z a) = L (ρ a)) : L '' coneOf ρ c = coneOf ρ (c.image Z) := by
  have hinj : Set.InjOn Z c := by
    intro a ha b hb h
    have h1 : ρ a = ρ b := hL (by rw [← hZ a ha, ← hZ b hb, h])
    exact congrArg Subtype.val (hI.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h1)
  ext x
  constructor
  · rintro ⟨y, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨fun b => ∑ a ∈ c, if Z a = b then l a else 0, fun b _ => Finset.sum_nonneg fun a ha => by split_ifs; exacts [hl a ha, le_rfl], ?_⟩
    rw [Finset.sum_image hinj, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, hZ a ha]
    congr 1
    show l a = ∑ x ∈ c, if Z x = Z a then l x else 0
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left rfl]
    · intro b hb hne; rw [ite_eq_right fun h => hne (hinj hb ha h)]
    · intro h; exact absurd ha h
  · rintro ⟨l, hl, rfl⟩
    refine ⟨∑ a ∈ c, l (Z a) • ρ a, ⟨fun a => l (Z a), fun a ha => hl _ (Finset.mem_image_of_mem _ ha), rfl⟩, ?_⟩
    rw [Finset.sum_image hinj, map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, hZ a ha]

theorem image_cones {Φ : Finset (Finset ι)} (hI : ∀ c ∈ Φ, LinearIndependent ℝ fun a : c => ρ (a : ι)) (L : U →ₗ[ℝ] U) (hL : Function.Injective L) (Z : ι → ι)
    (hZ : ∀ c ∈ Φ, ∀ a ∈ c, ρ (Z a) = L (ρ a)) (hΦ : ∀ c ∈ Φ, c.image Z ∈ Φ) :
    (fun K => L '' K) '' {K | ∃ c ∈ Φ, K = coneOf ρ c} = {K | ∃ c ∈ Φ, K = coneOf ρ c} := by
  have hfin : {K | ∃ c ∈ Φ, K = coneOf ρ c}.Finite := by
    refine (Φ.finite_toSet.image (coneOf ρ)).subset ?_
    rintro K ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ hfin
  · rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, hΦ c hc, image_cone (hI c hc) L hL Z (hZ c hc)⟩
  · rw [Set.ncard_image_of_injective _ (Set.image_injective.2 hL)]

end Cone

section Zeta

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem rotL_inj (θ : ℝ) : Function.Injective (ROTCM.rotL B θ) := by
  have h : ∀ z, ROTCM.rotL B (-θ) (ROTCM.rotL B θ z) = z := fun z => by
    rw [← ROTCM.rotL_add, neg_add_cancel, ROTCM.rotL_apply]; simp
  exact Function.LeftInverse.injective h

end Zeta

theorem unitProof_FANZETA : UNIT_FANZETA := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hvx : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, v.vtx ∈ verts (cpf cs χ) := fun c hc v hv => F74.Def.mem_verts_of_mem_Xi cs χ ω k hc hv
  have hwr : ∀ (w : W) (v : XiVtx B), xiRay χ k ⟨v.half, act cs w v.vtx⟩ = LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation cs w)
      (F16.CoxeterSystem.geometricRepresentation cs w) (xiRay χ k v) := fun w v => by
    simp only [xiRay, xiAngle, act, LinearMap.prodMap_apply, map_smul]
  have hconj : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), sigmaW cs 1 z = conj z := fun z => by simp [sigmaW, conj]
  have hS : ∀ v : XiVtx B, v.vtx ∈ verts (cpf cs χ) → xiRay χ k (xiT χ 1 v) = conj (xiRay χ k v) := fun v hv => by
    rw [F74.Equivar.xiRay_xiT_vtx cs χ k hk 1 v hv, hconj]
  have hTf : ∀ v : CPFVtx B, xiT χ (1 : W) ⟨false, v⟩ = ⟨false, Sx χ v⟩ := fun v => by
    have := F74.Def.act_one cs v
    simp only [xiT, Tmap, this]; rfl
  have hTt : ∀ v : CPFVtx B, xiT χ (1 : W) ⟨true, v⟩ = ⟨true, SRx χ v⟩ := fun v => by
    have := F74.Def.act_one cs v
    simp only [xiT, Tmap, this]; rfl
  have hSym : ∀ c ∈ Xi cs χ ω k, c.image (xiT χ (1 : W)) ∈ Xi cs χ ω k := fun c hc => by
    have h := F78.xiSym_glue B W M cs hM χ ω hω k hk 1
    unfold XiSymAt at h
    rw [← h]; exact Finset.mem_image_of_mem _ hc
  refine ⟨⟨fun w => ?_, ?_, ?_⟩, fun v hv => ⟨fun w => ⟨F44.Vert.act_mem_verts cs χ w hv, fun b => (hwr w ⟨b, v⟩).symm⟩,
    ⟨F47.OptApi.rx_mem_verts cs χ hv, (ray_true χ k v).symm, (ray_R0 cs χ k hk hv).symm⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact image_cones hF.2.2.1 (LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation cs w) (F16.CoxeterSystem.geometricRepresentation cs w))
      (Function.Injective.prodMap (F16.Glue.geometricRepresentation_apply_injective cs w) (F16.Glue.geometricRepresentation_apply_injective cs w))
      (ROTCM.liftXi (act cs w)) (fun c _ v _ => hwr w v) (fun c hc => ROTCM.Xi_act cs χ ω k w hc)
  · refine image_cones hF.2.2.1 (ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2))) (rotL_inj _) (Zv χ) (fun c hc v hv => ?_) (fun c hc => Xi_zeta cs hM χ hω k hk hc)
    have h := hvx c hc v hv
    obtain ⟨b, v⟩ := v
    cases b
    · exact ray_true χ k v
    · exact ray_R0 cs χ k hk h
  · have h := image_cones hF.2.2.1 (sigmaW cs 1) (fun x y h => by
        rw [hconj, hconj] at h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext h1 (neg_injective h2)) (xiT χ 1)
      (fun c hc v hv => F74.Equivar.xiRay_xiT_vtx cs χ k hk 1 v (hvx c hc v hv)) hSym
    have e : (fun K => conj '' K) = fun K : Set ((B →₀ ℝ) × (B →₀ ℝ)) => sigmaW cs 1 '' K := by
      funext K; exact congrArg (fun f => f '' K) (funext fun z => (hconj z).symm)
    rw [e]; exact h
  · exact F52.Shared.sx_mem_verts (F18.CoxFactor.mk B M W cs χ hM) hv
  · exact F52.Shared.srx_mem_verts (F18.CoxFactor.mk B M W cs χ hM) hv
  · rw [← hTf, hS _ hv]
  · rw [← hTt, hS _ hv]

end FANZETA
