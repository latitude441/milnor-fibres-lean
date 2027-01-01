/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step47.Basic
public import Library.ParkingComplex.Step47.Shared

@[expose] public section

/-!
# A diagram automorphism is an automorphism of `CPF(W)`

HAND PROOF. Let `δ` be a permutation of the simple roots that keeps the matrix and the colours. It
acts on vertices by `δ(a, y) = (δ a, δ y)`. It respects compatibility, and `δ x_a = x_(δ a)`. For
each `u ∈ W` there is `u'` with `δ u = u' δ` on the space. So the face of `f` and `u` goes to the
face of `δ(f)` and `u'` (`dc_image_mem_cpf`). The same holds for `δ⁻¹`, which is the inverse map, so
`δ` is a bijection of the vertices that respects faces in both directions.

If `φ` is an endomorphism of `W` with `φ(s_i) = s_(δ i)`, then `δ u = φ(u) δ` for each `u`: this
holds for the generators and thus for products. So `δ(u · v) = φ(u) · δ(v)` on vertices
(`diag_cpf`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F47

namespace CpfDiagApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `δ⁻¹` keeps the Coxeter matrix when `δ` does. -/
theorem dc_symm_hM (δ : Equiv.Perm B) (hδM : ∀ i i', M (δ i) (δ i') = M i i') :
    ∀ i i', M (δ.symm i) (δ.symm i') = M i i' := by
  intro i i'
  have h := hδM (δ.symm i) (δ.symm i')
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h.symm

/-- `δ⁻¹` keeps the colouring when `δ` does. -/
theorem dc_symm_hc {cs : CoxeterSystem M W} (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδc : ∀ i, χ.colour (δ i) = χ.colour i) : ∀ i, χ.colour (δ.symm i) = χ.colour i := by
  intro i
  have h := hδc (δ.symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- `dact δ ∘ dact δ⁻¹ = id`. -/
theorem dc_dact_dact_symm (δ : Equiv.Perm B) (v : CPFVtx B) : dact δ (dact δ.symm v) = v := by
  cases v with
  | mk r p =>
    simp only [F18.dact, ← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]

/-- `dact δ⁻¹ ∘ dact δ = id`. -/
theorem dc_dact_symm_dact (δ : Equiv.Perm B) (v : CPFVtx B) : dact δ.symm (dact δ v) = v := by
  cases v with
  | mk r p =>
    simp only [F18.dact, ← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]

/-- `dact δ` is injective. -/
theorem dc_dact_injective (δ : Equiv.Perm B) : Function.Injective (dact δ) := by
  intro v w h
  rw [← dc_dact_symm_dact δ v, h, dc_dact_symm_dact δ w]

/-- `(s.image (dact δ)).image (dact δ⁻¹) = s`. -/
theorem dc_image_image (δ : Equiv.Perm B) (s : Finset (CPFVtx B)) :
    (s.image (dact δ)).image (dact δ.symm) = s := by
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    rw [dc_dact_symm_dact]
    exact hx
  · intro hv
    exact ⟨dact δ v, ⟨v, hv, rfl⟩, dc_dact_symm_dact δ v⟩

theorem dc_mem_verts_iff {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (v : V) :
    v ∈ F16.verts X ↔ ({v} : Finset V) ∈ X := by
  unfold F16.verts
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [Finset.mem_biUnion]
  exact ⟨{v}, h, Finset.mem_singleton_self v⟩

/-- The vertices of `X = CPF(W)`: `(a, y)` with `a ∈ Φ_{≥-1}` and `y ∈ W x_a`. -/
theorem dc_mem_verts_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : CPFVtx B) :
    v ∈ F16.verts (cpf cs χ) ↔
      v.root ∈ aPos cs ∧ ∃ u : W, v.pt = F16.CoxeterSystem.geometricRepresentation cs u (xv χ v.root) := by
  rw [dc_mem_verts_iff]
  exact F16.singleton_mem_cpf cs χ v

/-- `δ` maps `Φ_{≥-1}` into itself (membership form of `Shared.l0_aPos`). -/
theorem dc_mapDomain_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (δ : Equiv.Perm B) (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Finsupp.mapDomain δ a ∈ aPos cs := by
  have h : Finsupp.mapDomain δ a ∈ Finsupp.mapDomain δ '' (aPos cs : Set (B →₀ ℝ)) := ⟨a, ha, rfl⟩
  rw [F47.Shared.l0_aPos cs χ δ hδM hδc] at h
  exact h

/-- `dact δ` maps the vertices of `CPF(W)` to vertices. -/
theorem dc_dact_mem_verts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (δ : Equiv.Perm B) (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i)
    {v : CPFVtx B} (hv : v ∈ F16.verts (cpf cs χ)) : dact δ v ∈ F16.verts (cpf cs χ) := by
  rw [dc_mem_verts_cpf] at hv ⊢
  obtain ⟨hroot, u, hu⟩ := hv
  obtain ⟨u', hu'⟩ := F47.Shared.l0_conj cs χ δ hδM hδc u
  refine ⟨dc_mapDomain_mem_aPos cs χ δ hδM hδc hroot, u', ?_⟩
  show Finsupp.mapDomain δ v.pt =
    F16.CoxeterSystem.geometricRepresentation cs u' (xv χ (Finsupp.mapDomain δ v.root))
  rw [hu, hu', F47.Shared.l0_xv cs χ δ hδM hδc]

/-- `dact δ` is a bijection of the vertex set of `CPF(W)` onto itself. -/
theorem dc_bijOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (δ : Equiv.Perm B) (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) :
    Set.BijOn (dact δ) ↑(F16.verts (cpf cs χ)) ↑(F16.verts (cpf cs χ)) := by
  refine ⟨fun v hv => dc_dact_mem_verts cs χ δ hδM hδc hv, (dc_dact_injective δ).injOn,
    fun v hv => ?_⟩
  exact ⟨dact δ.symm v,
    dc_dact_mem_verts cs χ δ.symm (dc_symm_hM δ hδM) (dc_symm_hc χ δ hδc) hv, dc_dact_dact_symm δ v⟩

open Classical in
theorem dc_image_mem_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (δ : Equiv.Perm B) (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i)
    {s t : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ) (ht : ∀ v, v ∈ t ↔ ∃ w ∈ s, dact δ w = v) :
    t ∈ cpf cs χ := by
  rw [F16.CpfApi.mem_cpf_iff] at hs ⊢
  obtain ⟨f, hf, u, h⟩ := hs
  obtain ⟨u', hu'⟩ := F47.Shared.l0_conj cs χ δ hδM hδc u
  have hf' := (F47.Shared.l0_gamma cs χ δ hδM hδc f).mp hf
  refine ⟨_, hf', u', fun v => ?_⟩
  rw [ht]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (h w).mp hw
    refine ⟨Finsupp.mapDomain δ a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    show (⟨Finsupp.mapDomain δ a,
        F16.CoxeterSystem.geometricRepresentation cs u' (xv χ (Finsupp.mapDomain δ a))⟩ : CPFVtx B) =
      ⟨Finsupp.mapDomain δ a,
        Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation cs u (xv χ a))⟩
    rw [hu', F47.Shared.l0_xv cs χ δ hδM hδc]
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩, (h _).mpr ⟨a, ha, rfl⟩, ?_⟩
    show (⟨Finsupp.mapDomain δ a,
        Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation cs u (xv χ a))⟩ : CPFVtx B) =
      ⟨Finsupp.mapDomain δ a,
        F16.CoxeterSystem.geometricRepresentation cs u' (xv χ (Finsupp.mapDomain δ a))⟩
    rw [hu', F47.Shared.l0_xv cs χ δ hδM hδc]

/-- The `φ` clause on points: if `φ(s_i) = s_{δ i}` for every `i`, then `δ σ(u) = σ(φ u) δ` on `V`
(`CoxeterSystem.simple_induction`; generators by `Shared.l0_simple`). -/
theorem dc_mapDomain_sigma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (δ : Equiv.Perm B) (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i)
    (φ : W →* W) (hφ : ∀ i, φ (cs.simple i) = cs.simple (δ i)) (u : W) :
    ∀ y : B →₀ ℝ, Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation cs u y) =
      F16.CoxeterSystem.geometricRepresentation cs (φ u) (Finsupp.mapDomain δ y) := by
  refine cs.simple_induction (p := fun u => ∀ y : B →₀ ℝ,
    Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation cs u y) =
      F16.CoxeterSystem.geometricRepresentation cs (φ u) (Finsupp.mapDomain δ y)) u ?_ ?_ ?_
  · intro i y
    rw [hφ i]
    exact F47.Shared.l0_simple cs χ δ hδM hδc i y
  · intro y
    rw [map_one φ, F16.Glue.geometricRepresentation_one_apply,
      F16.Glue.geometricRepresentation_one_apply]
  · intro w w' hw hw' y
    have h1 : ∀ y : B →₀ ℝ, Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation cs w y) =
        F16.CoxeterSystem.geometricRepresentation cs (φ w) (Finsupp.mapDomain δ y) := hw
    have h2 : ∀ y : B →₀ ℝ, Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation cs w' y) =
        F16.CoxeterSystem.geometricRepresentation cs (φ w') (Finsupp.mapDomain δ y) := hw'
    rw [map_mul φ, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
      h1, h2]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem diag_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) :
    (∀ a, Finsupp.mapDomain δ (xv χ a) = xv χ (Finsupp.mapDomain δ a)) ∧
      IsSimpAut (cpf cs χ) (dact δ) ∧
      ∀ φ : W →* W, (∀ i, φ (cs.simple i) = cs.simple (δ i)) →
        ∀ (u : W) (v : CPFVtx B), dact δ (act cs u v) = act cs (φ u) (dact δ v) := by
  refine ⟨F47.Shared.l0_xv cs χ δ hδM hδc, ⟨dc_bijOn cs χ δ hδM hδc, fun s _ => ⟨fun hs => ?_, fun hs => ?_⟩⟩,
    fun φ hφ u v => ?_⟩
  · exact dc_image_mem_cpf cs χ δ hδM hδc hs (fun v => Finset.mem_image)
  · have h := dc_image_mem_cpf cs χ δ.symm (dc_symm_hM δ hδM) (dc_symm_hc χ δ hδc) hs
      (t := (s.image (dact δ)).image (dact δ.symm)) (fun v => Finset.mem_image)
    rwa [dc_image_image] at h
  · show (⟨Finsupp.mapDomain δ v.root,
        Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation cs u v.pt)⟩ : CPFVtx B) =
      ⟨Finsupp.mapDomain δ v.root,
        F16.CoxeterSystem.geometricRepresentation cs (φ u) (Finsupp.mapDomain δ v.pt)⟩
    rw [dc_mapDomain_sigma cs χ δ hδM hδc φ hφ u]

end Exports

end CpfDiagApi

end F47
