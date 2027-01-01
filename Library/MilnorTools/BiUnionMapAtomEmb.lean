/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LColFalse
public import Library.ParkingComplex.Step59.OppAux

@[expose] public section

/-!
# What an invariant fan on two copies of the complex gives for the orbit complexes

HAND PROOF. A Fuss fan `Φ` is a complete simplicial fan in `V ⊗ ℂ` on two copies of the vertices of the complex `X`, such that `Φ` induces `X` on each copy and is invariant under `W` and the rotation `R`. (1) `atom_one`, `atom_half`: an orbit of vertices (an atom) of `Φ` lies in one copy, because the maps keep the copies and an
atom is minimal. So the atoms of `Φ` are the atoms of the two copies of `X`. `half_iso`: the orbit complex of `Φ`, restricted to the atoms of one copy, is the orbit complex of `X`. The two sets of atoms are disjoint and cover all atoms (`hf_disj`, `hf_cover`). (2) `orbitS_part`: to restrict to the faces that a
set of maps keeps, and then to take the orbit complex, is the same as the orbit complex for all these maps together. A face is invariant under elements of `W` if and only if they fix its points, because a face has at most one vertex over each label (`inv_iff_pts`). (3) `rot_part`: the maps of the group act linearly on the rays, so
the orbit complex of `Φ` is a complete fan in the space of the fixed points (`traceS`), and it is a sphere of dimension `2s - 1`, where `2s` is the real dimension of this space. Its two halves are copies of the orbit complex of `X`. Each half has dimension at most `s - 1` (`bound`). By duality in the sphere, two
complementary halves with these dimensions are Cohen-Macaulay of dimension exactly `s - 1` (`cm_halves`). (4) `refl_part`: the same with complex conjugation times `w`. The fixed space is the product of the fixed spaces of `w` and of `-w`, so its dimension is `d`, and Alexander duality in the sphere (`dual_halves`) gives the isomorphism
between the homology of one half and the cohomology of the other half. `dim_sq`: if `w` keeps `Y`, then `Y ∩ ker(w² - 1)` is the direct sum of the two eigenspaces, by `x = (x + w x)/2 + (x - w x)/2`. (5) `nogo_one`: a point fixed by `R^j`, `0 < j < m h + 2`, is in the cone of an invariant face. No nonempty face
of `X` is invariant under `R^j` (`no_stable`), and each atom is in one copy, so the face is empty and the point is 0. (6) `nogo_two`: in `V ⊗ ℝ³` with `m = 2`, let the permutation of the copies have order dividing `d` with `2d < 2h + 2`. Then `R^(2d)` keeps each copy and fixes the points `(0, v)`, against (5). (7)
`perm_small`: a permutation of at most three points has a power 1 with exponent at most 3, and at most 2 for two points. This is a check of all cases by computation. As `h ≥ 2`, and `h ≥ 3` for rank at least 2, (6) applies.

FIDELITY. This is a support file. It states no printed result of the paper. The existence of an invariant fan is a hypothesis in the rotation part and in the reflection part. The no-go part has no such hypothesis.
-/

namespace FUSSRED

open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY

/-- A vertex `vx` of `V` in the copy `cp`. -/
structure Cop (κ V : Type) where
  /-- the copy -/
  cp : κ
  /-- the vertex -/
  vx : V

/-- A linear order on `Cop κ V` (any order would do); a local instance. -/
@[instance_reducible]
noncomputable def Cop.linearOrder (κ V : Type) : LinearOrder (Cop κ V) := IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

/-- The vertex map that acts by `T r` on the copy `r`. -/
def lft {κ V : Type} (T : κ → V → V) (a : Cop κ V) : Cop κ V := ⟨a.cp, T a.cp a.vx⟩

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def S12 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : Bool → FussVtx B → FussVtx B
  | false => fun v => (fuR χ m)^[m * χ.order + 2 - m] (fuS χ m v)
  | true => fun v => (fuR χ m)^[m * χ.order + 2 - m + 1] (fuS χ m v)

/-- `Φ` is an invariant FUSS FAN: a complete simplicial fan in `V ⊗ ℂ` on the rays `ρ₁(v), ρ₂(v)` of two copies of the vertex set of `CPF^(m)(W)` (`FUSSRAY.ray`), such that
the faces of `Φ` in each copy are the faces of `CPF^(m)(W)`, and such that the maps `w ∈ W` and `R` (on both copies) map faces to faces. -/
def IsFussFan [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B)))) : Prop :=
  IsCompleteFan ⊤ (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) Φ ∧
  (∀ (b : Bool) (s : Finset (FussVtx B)), s.image (Cop.mk b) ∈ Φ ↔ s ∈ cpfL cs χ m) ∧
  (∀ w : W, ∀ c ∈ Φ, c.image (lft fun _ => fuAct cs w) ∈ Φ) ∧
  ∀ c ∈ Φ, c.image (lft fun _ => fuR χ m) ∈ Φ

/-- `Φ` is invariant under complex conjugation: the vertex map `S₁` on the first copy and `S₂` on the second copy maps faces to faces. -/
def ConjInv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B)))) : Prop :=
  ∀ c ∈ Φ, c.image (lft (S12 χ m)) ∈ Φ

/-- The action of `R` on `V ⊗ ℝ³ = (V ⊗ ℂ) × V` at `m = 2`: `exp(-2πi/(2h + 2))` on `V ⊗ ℂ` and `-1` on the last factor. -/
noncomputable def R3 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    (((B →₀ ℝ) × (B →₀ ℝ)) × (B →₀ ℝ)) →ₗ[ℝ] (((B →₀ ℝ) × (B →₀ ℝ)) × (B →₀ ℝ)) :=
  LinearMap.prodMap (rotL B (-(2 * Real.pi) / (2 * (χ.order : ℝ) + 2))) (-LinearMap.id)

end Defs

/-- **ROTATION PART** (a REDUCTION: the hypothesis is the existence of an invariant Fuss fan). For every set `D ⊆ W`, with `Y` the space of the points that `D` fixes, and every
set `H` of pairs `(j, w)`: the orbit complex of the maps `R^j w`, `(j, w) ∈ H`, on the part of `CPF^(m)(W)` over `Y` is pure and Cohen-Macaulay over `ℤ`, and its dimension is
`s - 1`, where `2s` is the real dimension of the space of the `z ∈ Y ⊗ ℂ` with `w z = exp(2πi j/L) z` for all `(j, w) ∈ H`. -/
def ROTRED : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ Φ, IsFussFan cs χ m Φ → ∀ (D : Set W) (H : Set (ℕ × W)),
      IsPure (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) ∧ IsCM (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) ∧
        2 * (dim (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) + 1) = (Module.finrank ℝ (eigS χ m (fixSet cs D) H) : ℤ)

/-- **REFLECTION PART** (a REDUCTION: the hypothesis is the existence of an invariant Fuss fan that conjugation also keeps). For `D`, `Y` as before and `w ∈ W` let `K₁`, `K₂` be
the orbit complexes of `S₁ w` and of `S₂ w` on the part of `CPF^(m)(W)` over `Y`, and `d = dim (Y ∩ ker(w - 1)) + dim (Y ∩ ker(w + 1))`. Then
`H̃_i(K₁; ℤ) ≅ H̃^(d-2-i)(K₂; ℤ)` for each integer `i`. If `w` maps `Y` into `Y`, then `d = dim (Y ∩ ker(w² - 1))`. -/
def REFRED : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ Φ, IsFussFan cs χ m Φ → ConjInv χ m Φ → ∀ (D : Set W) (w : W),
      let Y := fixSet cs D
      let g := F16.CoxeterSystem.geometricRepresentation cs w
      let d := Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g - 1)) + Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g + 1))
      (∀ i : ℤ, Nonempty (homology (orbitS (cpfmOn cs χ m Y) {fun v => S12 χ m false (fuAct cs w v)}) i ≃ₗ[ℤ]
        cohomology (orbitS (cpfmOn cs χ m Y) {fun v => S12 χ m true (fuAct cs w v)}) ((d : ℤ) - 2 - i))) ∧
      ((∀ y ∈ Y, g y ∈ Y) → d = Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g * g - 1)))

/-- **NO-GO PART**, with no hypothesis on the existence of a fan. (1) Let `Φ` be a complete simplicial fan in a real space `E`, on the rays `ρ(r, v)`, `r` in a set `κ`
of copies and `v` a vertex of `CPF^(m)(W)`, such that each face of `Φ` in one copy is a face of `CPF^(m)(W)`. Let `0 < j < L`, and let `σ` be a linear map that acts on the rays as
`R^j` on each copy, such that `R^j` maps faces to faces. Then `σ` fixes only the point 0 of `E`.
(2) `m = 2`: let `κ` be a set of copies and `π` a permutation of `κ` with `π^d = 1`, `0 < d`, `2d < 2h + 2`. Then no complete simplicial fan in `V ⊗ ℝ³` has the rays `ρ(r, v)`
of the copies, induces only faces of `CPF^(2)(W)` in each copy, and is invariant under `R`, where `R` maps `(r, v)` to `(π r, R v)` and acts on `V ⊗ ℝ³` by `R3`.
(3) In particular there is no such fan with at most two copies, and none with at most three copies if the rank is at least 2. -/
def NOGO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ m : ℕ, 1 ≤ m → ∀ (U κ : Type) [AddCommGroup U] [Module ℝ U] (E : Submodule ℝ U) (ρ : Cop κ (FussVtx B) → U)
      (Φ : Finset (Finset (Cop κ (FussVtx B)))) (σ : U →ₗ[ℝ] U) (j : ℕ), 0 < j → j < m * χ.order + 2 → IsCompleteFan E ρ Φ →
      (∀ r s, s.image (Cop.mk r) ∈ Φ → s ∈ cpfL cs χ m) → (∀ c ∈ Φ, ∀ a ∈ c, ρ ⟨a.cp, (fuR χ m)^[j] a.vx⟩ = σ (ρ a)) →
      (∀ c ∈ Φ, c.image (lft fun _ => (fuR χ m)^[j]) ∈ Φ) → ∀ x ∈ E, σ x = x → x = 0) ∧
    (∀ (κ : Type) (π : Equiv.Perm κ) (d : ℕ), 0 < d → 2 * d < 2 * χ.order + 2 → π ^ d = 1 →
      ¬ ∃ (ρ : Cop κ (FussVtx B) → ((B →₀ ℝ) × (B →₀ ℝ)) × (B →₀ ℝ)) (Φ : Finset (Finset (Cop κ (FussVtx B)))), IsCompleteFan ⊤ ρ Φ ∧
        (∀ r s, s.image (Cop.mk r) ∈ Φ → s ∈ cpfL cs χ 2) ∧ (∀ c ∈ Φ, ∀ a ∈ c, ρ ⟨π a.cp, fuR χ 2 a.vx⟩ = R3 χ (ρ a)) ∧
        ∀ c ∈ Φ, c.image (fun a => ⟨π a.cp, fuR χ 2 a.vx⟩) ∈ Φ) ∧
    (∀ (κ : Type) [Fintype κ] (π : Equiv.Perm κ), Fintype.card κ ≤ 2 ∨ (Fintype.card κ ≤ 3 ∧ 2 ≤ Fintype.card B) →
      ¬ ∃ (ρ : Cop κ (FussVtx B) → ((B →₀ ℝ) × (B →₀ ℝ)) × (B →₀ ℝ)) (Φ : Finset (Finset (Cop κ (FussVtx B)))), IsCompleteFan ⊤ ρ Φ ∧
        (∀ r s, s.image (Cop.mk r) ∈ Φ → s ∈ cpfL cs χ 2) ∧ (∀ c ∈ Φ, ∀ a ∈ c, ρ ⟨π a.cp, fuR χ 2 a.vx⟩ = R3 χ (ρ a)) ∧
        ∀ c ∈ Φ, c.image (fun a => ⟨π a.cp, fuR χ 2 a.vx⟩) ∈ Φ)

def UNIT_FUSSRED : Prop := ROTRED ∧ REFRED ∧ NOGO

end FUSSRED

namespace FUSSRED

open F1 F16 F74 ROTCM

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder Cop.linearOrder

section Copies

variable {κ V : Type} [LinearOrder V] {X : Finset (Finset V)} {Φ : Finset (Finset (Cop κ V))} {𝒯 : Set (κ → V → V)}

theorem mk_inj (b : κ) : Function.Injective (Cop.mk (V := V) b) := fun _ _ h => (Cop.mk.inj h).2

/-- the maps on the copy `b` -/
def At (b : κ) (𝒯 : Set (κ → V → V)) : Set (V → V) := (fun T => T b) '' 𝒯

theorem lft_mk (b : κ) (T : κ → V → V) (s : Finset V) : (s.image (Cop.mk b)).image (lft T) = (s.image (T b)).image (Cop.mk b) := by
  rw [Finset.image_image, Finset.image_image]; rfl

theorem inv_lft {b : κ} {s : Finset V} : Inv (lft '' 𝒯) (s.image (Cop.mk b)) ↔ Inv (At b 𝒯) s := by
  constructor
  · rintro h _ ⟨T, hT, rfl⟩
    have := h (lft T) ⟨T, hT, rfl⟩
    rw [lft_mk] at this
    exact Finset.image_injective (mk_inj b) this
  · rintro h _ ⟨T, hT, rfl⟩
    rw [lft_mk, h (T b) ⟨T, hT, rfl⟩]

/-- an atom of a complex on copies lies in one copy -/
theorem atom_one (hΦ : IsComplex Φ) {a : Finset (Cop κ V)} (ha : a ∈ atomsS Φ (lft '' 𝒯)) : ∃ b, ∃ s : Finset V, s.Nonempty ∧ s.image (Cop.mk b) = a := by
  classical
  obtain ⟨haΦ, ⟨v, hv⟩, haT, hmin⟩ := mem_atomsS.1 ha
  have h1 : a.filter (fun w => w.cp = v.cp) = a := by
    refine hmin _ (hΦ.2 _ haΦ _ (Finset.filter_subset _ _)) (Finset.filter_subset _ _) ⟨v, Finset.mem_filter.2 ⟨hv, rfl⟩⟩
      (inv_sub haT (Finset.filter_subset _ _) ?_)
    rintro _ ⟨T, hT, rfl⟩ x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨inv_mem haT ⟨T, hT, rfl⟩ hx1, hx2⟩
  refine ⟨v.cp, a.image Cop.vx, ⟨_, Finset.mem_image_of_mem _ hv⟩, ?_⟩
  rw [Finset.image_image]
  ext w
  constructor
  · intro hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    have : x.cp = v.cp := by rw [← h1] at hx; exact (Finset.mem_filter.1 hx).2
    change (⟨v.cp, x.vx⟩ : Cop κ V) ∈ a
    rw [← this]; exact hx
  · intro hw
    have : w.cp = v.cp := by rw [← h1] at hw; exact (Finset.mem_filter.1 hw).2
    refine Finset.mem_image.2 ⟨w, hw, ?_⟩
    change (⟨v.cp, w.vx⟩ : Cop κ V) = w
    rw [← this]

/-- an atom of the complex on copies is an atom of `X` in one copy -/
theorem atom_half (hΦ : IsComplex Φ) (hX : ∀ (b : κ) (s : Finset V), s.image (Cop.mk b) ∈ Φ ↔ s ∈ X) {a : Finset (Cop κ V)} :
    a ∈ atomsS Φ (lft '' 𝒯) ↔ ∃ b, ∃ s ∈ atomsS X (At b 𝒯), s.image (Cop.mk b) = a := by
  constructor
  · intro ha
    obtain ⟨b, s, hsn, rfl⟩ := atom_one hΦ ha
    obtain ⟨haΦ, -, haT, hmin⟩ := mem_atomsS.1 ha
    refine ⟨b, s, mem_atomsS.2 ⟨(hX b _).1 haΦ, hsn, inv_lft.1 haT, ?_⟩, rfl⟩
    intro t ht hts htn htT
    exact Finset.image_injective (mk_inj b) (hmin (t.image (Cop.mk b)) ((hX _ _).2 ht) (Finset.image_subset_image hts) (htn.image _) (inv_lft.2 htT))
  · rintro ⟨b, s, hs, rfl⟩
    obtain ⟨hsX, hsn, hsT, hmin⟩ := mem_atomsS.1 hs
    refine mem_atomsS.2 ⟨(hX _ _).2 hsX, hsn.image _, inv_lft.2 hsT, fun t ht hts htn htT => ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.subset_image_iff.1 hts
    rw [hmin r ((hX _ _).1 ht) (Finset.coe_subset.1 hr) (Finset.image_nonempty.1 htn) (inv_lft.1 htT)]

/-- atoms of the copy `b` -/
noncomputable def atomEmb (b : κ) : AtomOf V ↪ AtomOf (Cop κ V) :=
  ⟨fun A => ⟨A.val.image (Cop.mk b)⟩, fun A A' h => by
    cases A
    cases A'
    congr 1
    exact Finset.image_injective (mk_inj b) (congrArg AtomOf.val h)⟩

theorem biUnion_map_atomEmb (b : κ) (A : Finset (AtomOf V)) : (A.map (atomEmb b)).biUnion AtomOf.val = (A.biUnion AtomOf.val).image (Cop.mk b) := by
  ext v
  rw [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hvx⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hvx
    exact ⟨y, Finset.mem_biUnion.2 ⟨a, ha, hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 hy
    exact ⟨atomEmb b a, Finset.mem_map_of_mem _ ha, Finset.mem_image_of_mem _ hya⟩

open Classical in
/-- the atoms in the copy `b` -/
noncomputable def hf (Φ : Finset (Finset (Cop κ V))) (𝒯 : Set (κ → V → V)) (b : κ) : Finset (AtomOf (Cop κ V)) :=
  (verts (orbitS Φ (lft '' 𝒯))).filter fun A => ∀ v ∈ A.val, v.cp = b

theorem mem_hf0 {b : κ} {x : AtomOf (Cop κ V)} : x ∈ hf Φ 𝒯 b ↔ x ∈ verts (orbitS Φ (lft '' 𝒯)) ∧ ∀ v ∈ x.val, v.cp = b := by
  classical
  unfold hf; simp only [Finset.mem_filter]

theorem mem_hf (hΦ : IsComplex Φ) (hX : ∀ (b : κ) (s : Finset V), s.image (Cop.mk b) ∈ Φ ↔ s ∈ X) {b : κ} {x : AtomOf (Cop κ V)} :
    x ∈ hf Φ 𝒯 b ↔ ∃ s ∈ atomsS X (At b 𝒯), atomEmb b ⟨s⟩ = x := by
  rw [mem_hf0, verts_orbitS]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨b', s, hs, hsx⟩ := (atom_half hΦ hX).1 (atom_val h1)
    obtain ⟨v, hv⟩ := (mem_atomsS.1 hs).2.1
    have : b' = b := h2 ⟨b', v⟩ (by rw [← hsx]; exact Finset.mem_image_of_mem _ hv)
    subst this
    refine ⟨s, hs, ?_⟩
    cases x
    exact congrArg AtomOf.mk hsx
  · rintro ⟨s, hs, rfl⟩
    refine ⟨Finset.mem_map.2 ⟨_, (atom_half hΦ hX).2 ⟨b, s, hs, rfl⟩, rfl⟩, fun v hv => ?_⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hv
    rfl

/-- **each copy induces the orbit complex of `X`** -/
theorem half_iso (hΦ : IsComplex Φ) (hX : ∀ (b : κ) (s : Finset V), s.image (Cop.mk b) ∈ Φ ↔ s ∈ X) (hXc : IsComplex X) (b : κ) :
    SimpIso (induced (orbitS Φ (lft '' 𝒯)) (hf Φ 𝒯 b)) (orbitS X (At b 𝒯)) := by
  classical
  have e : induced (orbitS Φ (lft '' 𝒯)) (hf Φ 𝒯 b) = (orbitS X (At b 𝒯)).image (Finset.map (atomEmb b)) := by
    ext A
    unfold induced
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      have hA : (((atomsS X (At b 𝒯)).map (AtomOf.emb V)).filter fun a => atomEmb b a ∈ A).map (atomEmb b) = A := by
        ext x
        rw [Finset.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact (Finset.mem_filter.1 ha).2
        · intro hx
          obtain ⟨t, ht, rfl⟩ := (mem_hf hΦ hX).1 (h2 hx)
          exact ⟨⟨t⟩, Finset.mem_filter.2 ⟨Finset.mem_map_of_mem _ ht, hx⟩, rfl⟩
      refine ⟨_, mem_orbitS.2 ⟨Finset.filter_subset _ _, ?_⟩, hA⟩
      rw [← hX b, ← biUnion_map_atomEmb, hA]
      exact (mem_orbitS.1 h1).2
    · rintro ⟨A', hA', rfl⟩
      obtain ⟨h1, h2⟩ := mem_orbitS.1 hA'
      have hs : A'.map (atomEmb b) ⊆ hf Φ 𝒯 b := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (h1 ha)
        exact (mem_hf hΦ hX).2 ⟨t, ht, rfl⟩
      refine ⟨mem_orbitS.2 ⟨hs.trans ?_, ?_⟩, hs⟩
      · exact fun x hx => by rw [← verts_orbitS]; exact (mem_hf0.1 hx).1
      · rw [biUnion_map_atomEmb, hX]; exact h2
  rw [e]
  exact Glue.simpIso_symm _ _ ((Glue.simpIso_iff_F11 _ _).2 (F11.Iso.simpIso_image (atomEmb b) (orbitS X (At b 𝒯)) (orbitS_isComplex hXc)))

theorem hf_cover {Φ : Finset (Finset (Cop Bool V))} {𝒯 : Set (Bool → V → V)} (hΦ : IsComplex Φ) (hX : ∀ (b : Bool) (s : Finset V), s.image (Cop.mk b) ∈ Φ ↔ s ∈ X) :
    verts (orbitS Φ (lft '' 𝒯)) ⊆ hf Φ 𝒯 false ∪ hf Φ 𝒯 true := by
  intro x hx
  rw [verts_orbitS] at hx
  obtain ⟨b, s, hs, hsx⟩ := (atom_half hΦ hX).1 (atom_val hx)
  have hx' : atomEmb b ⟨s⟩ = x := by cases x; exact congrArg AtomOf.mk hsx
  cases b
  · exact Finset.mem_union_left _ ((mem_hf hΦ hX).2 ⟨s, hs, hx'⟩)
  · exact Finset.mem_union_right _ ((mem_hf hΦ hX).2 ⟨s, hs, hx'⟩)

theorem hf_disj {Φ : Finset (Finset (Cop Bool V))} {𝒯 : Set (Bool → V → V)} (hΦ : IsComplex Φ) (hX : ∀ (b : Bool) (s : Finset V), s.image (Cop.mk b) ∈ Φ ↔ s ∈ X) :
    Disjoint (hf Φ 𝒯 false) (hf Φ 𝒯 true) := by
  classical
  rw [Finset.disjoint_left]
  intro x h0 h1
  obtain ⟨s, hs, rfl⟩ := (mem_hf hΦ hX).1 h0
  obtain ⟨v, hv⟩ := (mem_atomsS.1 hs).2.1
  exact Bool.false_ne_true ((mem_hf0.1 h1).2 ⟨false, v⟩ (Finset.mem_image_of_mem _ hv))

/-- a part of `X` that is given by invariance under the maps of `𝒟` -/
theorem orbitS_part {X' : Finset (Finset V)} {𝒟 𝒮 : Set (V → V)} (hm : ∀ s, s ∈ X' ↔ s ∈ X ∧ Inv 𝒟 s) : orbitS X' 𝒮 = orbitS X (𝒟 ∪ 𝒮) := by
  have hat : atomsS X' 𝒮 = atomsS X (𝒟 ∪ 𝒮) := by
    ext s
    rw [mem_atomsS, mem_atomsS, inv_union, hm]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨h1, h3, ⟨h2, h4⟩, fun t ht hts htn htT => h5 t ((hm t).2 ⟨ht, (inv_union.1 htT).1⟩) hts htn (inv_union.1 htT).2⟩
    · rintro ⟨h1, h3, ⟨h2, h4⟩, h5⟩
      exact ⟨⟨h1, h2⟩, h3, h4, fun t ht hts htn htT => h5 t ((hm t).1 ht).1 hts htn (inv_union.2 ⟨((hm t).1 ht).2, htT⟩)⟩
  ext A
  rw [mem_orbitS, mem_orbitS, hat]
  refine and_congr_right fun hA => ?_
  rw [hm]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have := union_inv hA
  rw [inv_union] at this
  exact this.1

end Copies

section Dual

theorem push_cohomology {V W : Type} [LinearOrder V] [LinearOrder W] (f : V ↪o W) (X : Finset (Finset V)) (i : ℤ) :
    Nonempty (cohomology (F10.push f X) i ≃ₗ[ℤ] cohomology X i) := by
  let e (j : ℤ) := F10.Stellar.pchainEquiv f X j
  have h (m n : ℤ) (φ : Cochains (F10.push f X) m) :
      (e n).symm.dualMap (cobd (F10.push f X) m n φ) = cobd X m n ((e m).symm.dualMap φ) := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearEquiv.dualMap_apply, cobd, LinearMap.dualMap_apply]
    have he : e m (bd (F10.push f X) n m ((e n).symm x)) = bd X n m x := by
      simpa only [e, LinearEquiv.apply_symm_apply] using F10.Stellar.bd_pchainEquiv f X n m ((e n).symm x)
    rw [← he, LinearEquiv.symm_apply_apply]
  exact F4.RelChain.homologyLike_equiv _ _ _ _ ((e (i - 1)).symm.dualMap) ((e i).symm.dualMap) ((e (i + 1)).symm.dualMap) (h (i - 1) i) (h i (i + 1))

theorem simpIso_cohomology {V W : Type} [LinearOrder V] [LinearOrder W] {X : Finset (Finset V)} {Y : Finset (Finset W)} (h : SimpIso X Y) (i : ℤ) :
    Nonempty (cohomology X i ≃ₗ[ℤ] cohomology Y i) := by
  obtain ⟨e, he⟩ := (Glue.simpIso_iff_F11 X Y).mp h
  obtain ⟨hX, hY, he⟩ := (F11.Iso.isSimpIsoMap_iff_relabel X Y e).mp he
  have h₁ := push_cohomology (OrderEmbedding.subtype (· ∈ F11.verts X)) (F11.Iso.res X) i
  have h₃ := push_cohomology (OrderEmbedding.subtype (· ∈ F11.verts Y)) (F11.Iso.res Y) i
  have h₂ := F4.RelChain.relabel_cohomology' e (F11.Iso.res X) i
  rw [F11.Iso.push_res X hX] at h₁
  rw [F11.Iso.push_res Y hY] at h₃
  rw [he] at h₂
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  obtain ⟨e₃⟩ := h₃
  exact ⟨e₁.trans (e₂.trans e₃.symm)⟩

/-- Alexander duality for a set of vertices and its complement, up to isomorphism -/
theorem dual_fin {V V₀ V₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder V₀] [LinearOrder V₁] (Ψ : Finset (Finset V)) (N : ℤ) (hΨ : IsHomologySphere Ψ N)
    (A₀ A₁ : Finset V) (hc : ∀ x, x ∈ A₁ ↔ x ∉ A₀) (K₀ : Finset (Finset V₀)) (K₁ : Finset (Finset V₁))
    (h₀ : SimpIso (induced Ψ A₀) K₀) (h₁ : SimpIso (induced Ψ A₁) K₁) (i : ℤ) : Nonempty (homology K₀ i ≃ₗ[ℤ] cohomology K₁ (N - 1 - i)) := by
  obtain rfl : A₁ = A₀ᶜ := by ext x; rw [hc, Finset.mem_compl]
  have t₁ : Nonempty (homology (induced Ψ A₀) i ≃ₗ[ℤ] homology K₀ i) := (Glue.simpIso_homIso _ _ h₀).2 i
  have t₂ : Nonempty (homology (induced Ψ A₀) i ≃ₗ[ℤ] cohomology (induced Ψ A₀ᶜ) (N - 1 - i)) := F1.alexander_duality Ψ N hΨ A₀ i
  have t₃ : Nonempty (cohomology (induced Ψ A₀ᶜ) (N - 1 - i) ≃ₗ[ℤ] cohomology K₁ (N - 1 - i)) := simpIso_cohomology h₁ (N - 1 - i)
  exact t₁.elim fun e₁ => t₂.elim fun e₂ => t₃.elim fun e₃ => ⟨e₁.symm.trans (e₂.trans e₃)⟩

theorem dual_halves {V V₀ V₁ : Type} [LinearOrder V] [LinearOrder V₀] [LinearOrder V₁] (Ψ : Finset (Finset V)) (N : ℤ) (hΨ : IsHomologySphere Ψ N)
    (A₀ A₁ : Finset V) (hcov : verts Ψ ⊆ A₀ ∪ A₁) (hdis : Disjoint A₀ A₁) (K₀ : Finset (Finset V₀)) (K₁ : Finset (Finset V₁))
    (h₀ : SimpIso (induced Ψ A₀) K₀) (h₁ : SimpIso (induced Ψ A₁) K₁) (i : ℤ) : Nonempty (homology K₀ i ≃ₗ[ℤ] cohomology K₁ (N - 1 - i)) := by
  have hsub : ∀ s ∈ Ψ, s ⊆ F11.verts Ψ := F11.Iso.subset_verts_of_isComplex Ψ hΨ.1
  have hS : IsHomologySphere (F11.Iso.res Ψ) N := by
    have h := hΨ
    rw [← F11.Iso.push_res Ψ hsub] at h
    exact (F10.Stellar.push_isHomologySphere_iff _ _ N).1 h
  refine dual_fin (F11.Iso.res Ψ) N hS (A₀.subtype fun x => x ∈ F11.verts Ψ) (A₁.subtype fun x => x ∈ F11.verts Ψ) (fun x => ?_) K₀ K₁
    (F16.Glue.simpIso_trans _ _ _ (F74.Sph.simpIso_induced_res Ψ hΨ.1 hS.1 _ A₀ fun x => Finset.mem_subtype) h₀)
    (F16.Glue.simpIso_trans _ _ _ (F74.Sph.simpIso_induced_res Ψ hΨ.1 hS.1 _ A₁ fun x => Finset.mem_subtype) h₁) i
  rw [Finset.mem_subtype, Finset.mem_subtype]
  constructor
  · exact fun h h' => Finset.disjoint_left.1 hdis h' h
  · intro h
    rcases Finset.mem_union.1 (hcov x.2) with h' | h'
    · exact absurd h' h
    · exact h'

end Dual

end FUSSRED

namespace FUSSRED

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Parts

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

local notation "XX" => P1OF.cpfL Q.cs χ m

local notation "Vx" => FUSS.FussVtx Q.B

include hχ hm in
/-- a face has at most one vertex over each label -/
theorem lab_inj {t : Finset Vx} (ht : t ∈ XX) {v w : Vx} (hv : v ∈ t) (hw : w ∈ t) (h1 : v.root = w.root) (h2 : v.colour = w.colour) : v = w := by
  classical
  unfold P1OF.cpfL at ht
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ht
  unfold P1OF.pf at hv hw
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hw
  obtain rfl : a = b := Prod.ext h1 h2
  rfl

include hχ hm in
/-- a face is invariant under a set of elements of `W` if and only if they fix each of its points -/
theorem inv_iff_pts (D : Set Q.G) {s : Finset Vx} (hs : s ∈ XX) : Inv ((fun g => R3EVEN.fuAct Q.cs g) '' D) s ↔ ∀ v ∈ s, v.pt ∈ fixSet Q.cs D := by
  constructor
  · intro h v hv
    rw [mem_fixSet]
    intro g hg
    have h1 := inv_mem h ⟨g, hg, rfl⟩ hv
    exact congrArg FUSS.FussVtx.pt (lab_inj Q hχ hm hs h1 hv rfl rfl)
  · rintro h _ ⟨g, hg, rfl⟩
    have : s.image (R3EVEN.fuAct Q.cs g) = s.image id := Finset.image_congr fun v hv => by
      have h1 := (mem_fixSet Q D _).1 (h v hv) g hg
      obtain ⟨a, k, y⟩ := v
      change (⟨a, k, F16.CoxeterSystem.geometricRepresentation Q.cs g y⟩ : Vx) = ⟨a, k, y⟩
      rw [show F16.CoxeterSystem.geometricRepresentation Q.cs g y = y from h1]
    change s.image (R3EVEN.fuAct Q.cs g) = s
    rw [this, Finset.image_id]

include hχ hm in
theorem mem_on (D : Set Q.G) (s : Finset Vx) : s ∈ cpfmOn Q.cs χ m (fixSet Q.cs D) ↔ s ∈ XX ∧ Inv ((fun g => R3EVEN.fuAct Q.cs g) '' D) s := by
  classical
  unfold cpfmOn
  simp only [Finset.mem_filter]
  exact and_congr_right fun hs => (inv_iff_pts Q hχ hm D hs).symm

variable {Φ : Finset (Finset (Cop Bool (FUSS.FussVtx Q.B)))}

include hχ hm in
theorem fan_vert (hF : IsFussFan Q.cs χ m Φ) {c : Finset (Cop Bool Vx)} (hc : c ∈ Φ) {a : Cop Bool Vx} (ha : a ∈ c) : a.vx ∈ verts XX := by
  have h1 : ({a} : Finset (Cop Bool Vx)) ∈ Φ := hF.1.1.2 c hc _ (Finset.singleton_subset_iff.2 ha)
  have h2 : ({a.vx} : Finset Vx) ∈ XX := (hF.2.1 a.cp _).1 (by rw [Finset.image_singleton]; exact h1)
  exact face_vert Q hχ hm h2 (Finset.mem_singleton_self _)

theorem lft_comp {κ V : Type} [LinearOrder V] (T T' : κ → V → V) (c : Finset (Cop κ V)) : (c.image (lft T)).image (lft T') = c.image (lft fun r v => T' r (T r v)) := by
  rw [Finset.image_image]; rfl

theorem fan_rot (hF : IsFussFan Q.cs χ m Φ) (p : ℕ × Q.G) {c : Finset (Cop Bool Vx)} (hc : c ∈ Φ) : c.image (lft fun _ => rotT χ m p) ∈ Φ := by
  obtain ⟨j, w⟩ := p
  have hI : ∀ j : ℕ, c.image (lft fun _ => rotT χ m (j, w)) ∈ Φ := by
    intro j
    induction j with
    | zero => exact hF.2.2.1 w c hc
    | succ j ih =>
      have h := hF.2.2.2 _ ih
      rw [lft_comp] at h
      have e : (fun (_ : Bool) v => R3EVEN.fuR χ m (rotT χ m (j, w) v)) = fun _ => rotT χ m (j + 1, w) := by
        funext _ v; unfold rotT; dsimp only; rw [Function.iterate_succ_apply']
      rwa [e] at h
  exact hI j

/-- `z ↦ exp(iθ) w z` -/
noncomputable def lin (θ : ℝ) (w : Q.G) : ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) := rotL Q.B θ ∘ₗ wL Q.cs w

theorem rotL_inv (θ : ℝ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : rotL Q.B θ (rotL Q.B (-θ) z) = z := by
  rw [← rotL_add, add_neg_cancel, rotL_apply]; simp

theorem rotL_inv' (θ : ℝ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : rotL Q.B (-θ) (rotL Q.B θ z) = z := by
  rw [← rotL_add, neg_add_cancel, rotL_apply]; simp

noncomputable def ang (χ : Bicolouring Q.cs) (m j : ℕ) : ℝ := 2 * Real.pi * (j : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2)

include hχ hm in
theorem ray_row' (b : Bool) (p : ℕ × Q.G) {v : Vx} (hv : v ∈ verts XX) : ray χ m b (rotT χ m p v) = lin Q (-ang Q χ m p.1) p.2 (ray χ m b v) := by
  have h : rotL Q.B (ang Q χ m p.1) (ray χ m b (rotT χ m p v)) = wL Q.cs p.2 (ray χ m b v) := by
    have h0 := ray_row Q hχ hm p hv
    cases b
    · exact h0
    · have ht := fun u => ray_tt Q hχ (m := m) u
      dsimp only at ht
      rw [ht, ht, rotL_comm, wL_rotL]
      exact congrArg _ h0
  unfold lin
  rw [LinearMap.comp_apply, ← h, rotL_inv']

theorem lin_fix (θ : ℝ) (w : Q.G) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : lin Q (-θ) w z = z ↔ wL Q.cs w z = rotL Q.B θ z := by
  unfold lin
  rw [LinearMap.comp_apply]
  constructor
  · intro h
    conv_rhs => rw [← h]
    rw [rotL_inv]
  · intro h; rw [h, rotL_inv']

/-- `z ∈ Y ⊗ ℂ` if and only if every element of `D` fixes `z` -/
theorem mem_YC (D : Set Q.G) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : (z.1 ∈ fixSet Q.cs D ∧ z.2 ∈ fixSet Q.cs D) ↔ ∀ g ∈ D, wL Q.cs g z = z := by
  rw [mem_fixSet, mem_fixSet]
  constructor
  · intro h g hg; exact Prod.ext (h.1 g hg) (h.2 g hg)
  · intro h; exact ⟨fun g hg => congrArg Prod.fst (h g hg), fun g hg => congrArg Prod.snd (h g hg)⟩

theorem at_const (𝒮 : Set (Vx → Vx)) (b : Bool) : At b ((fun T => fun _ : Bool => T) '' 𝒮) = 𝒮 := by
  unfold At; rw [Set.image_image]; simp

include hχ hm in
/-- **ROTATION PART** -/
theorem rot_part (hF : IsFussFan Q.cs χ m Φ) (D : Set Q.G) (H : Set (ℕ × Q.G)) :
    IsPure (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) ∧ IsCM (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) ∧
      2 * (dim (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) + 1) = (Module.finrank ℝ (eigS χ m (fixSet Q.cs D) H) : ℤ) := by
  let H' : Set (ℕ × Q.G) := ((fun g => ((0 : ℕ), g)) '' D) ∪ H
  have hD : (fun g => R3EVEN.fuAct Q.cs g) '' D ∪ rotT χ m '' H = rotT χ m '' H' := by
    rw [Set.image_union, Set.image_image]; rfl
  have hK : orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H) = orbitS XX (rotT χ m '' H') := by
    rw [orbitS_part (mem_on Q hχ hm D), hD]
  let ℋ : Set ((Cop Bool Vx → Cop Bool Vx) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))) :=
    (fun p => (lft fun _ => rotT χ m p, lin Q (-ang Q χ m p.1) p.2)) '' H'
  have hT := traceS hF.1 ℋ
    (by
      rintro _ ⟨p, _, rfl⟩ c hc ⟨b, v⟩ ha
      exact ray_row' Q hχ hm b p (fan_vert Q hχ hm hF hc ha))
    (by
      rintro _ ⟨p, _, rfl⟩ c hc
      exact fan_rot Q hF p hc)
  have e1 : Prod.fst '' ℋ = lft '' ((fun T => fun _ : Bool => T) '' (rotT χ m '' H')) := by simp only [ℋ, Set.image_image]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ℋ, LinearMap.ker (σ - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) = eigS χ m (fixSet Q.cs D) H := by
    ext z
    rw [fix_iff, mem_eigS, mem_YC]
    constructor
    · intro h
      have h' : ∀ p ∈ H', lin Q (-ang Q χ m p.1) p.2 z = z := fun p hp => h.2 _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨fun g hg => ?_, fun p hp => (lin_fix Q _ _ z).1 (h' p (Or.inr hp))⟩
      have := (lin_fix Q _ _ z).1 (h' (0, g) (Or.inl ⟨g, hg, rfl⟩))
      rw [this]; unfold ang; rw [rotL_apply]; simp
    · rintro ⟨h1, h2⟩
      refine ⟨Submodule.mem_top, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine (lin_fix Q _ _ z).2 ?_
      rcases hp with ⟨g, hg, rfl⟩ | hp
      · rw [h1 g hg]; unfold ang; rw [rotL_apply]; simp
      · exact h2 p hp
  rw [e1, e2] at hT
  have hS := F74.fanSphere _ _ (eigS χ m (fixSet Q.cs D) H) _ _ hT
  have hcx := cpf_cx Q hχ hm
  have i0 := half_iso (𝒯 := (fun T => fun _ : Bool => T) '' (rotT χ m '' H')) hF.1.1 hF.2.1 hcx false
  have i1 := half_iso (𝒯 := (fun T => fun _ : Bool => T) '' (rotT χ m '' H')) hF.1.1 hF.2.1 hcx true
  rw [at_const, ← hK] at i0 i1
  have hb : 2 * (dim (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)) + 1) ≤ (Module.finrank ℝ (eigS χ m (fixSet Q.cs D) H) : ℤ) := by
    have h : (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) (rotT χ m '' H)).sup Finset.card ≤ Module.finrank ℝ (eigS χ m (fixSet Q.cs D) H) / 2 := Finset.sup_le fun S hS => by
      have := bound Q hχ hm _ H hS
      omega
    unfold dim
    omega
  obtain ⟨c0, -, hd⟩ := cm_halves _ _ hS _ _ (hf_cover hF.1.1 hF.2.1) (hf_disj hF.1.1 hF.2.1) _ _ i0 i1 (by omega)
  exact ⟨F10.isPure_of_isCM _ c0, c0, by omega⟩

end Parts

end FUSSRED

namespace FUSSRED

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Parts2

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

local notation "XX" => P1OF.cpfL Q.cs χ m

local notation "Vx" => FUSS.FussVtx Q.B

local notation "gg" => fun w => F16.CoxeterSystem.geometricRepresentation Q.cs w

variable {Φ : Finset (Finset (Cop Bool (FUSS.FussVtx Q.B)))}

/-- `z ↦ w conj(z)` -/
noncomputable def cjL (w : Q.G) : ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) :=
  LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation Q.cs w) (-F16.CoxeterSystem.geometricRepresentation Q.cs w)

include hχ hm in
theorem ray_refl (b : Bool) (w : Q.G) {v : Vx} (hv : v ∈ verts XX) : ray χ m b (S12 χ m b (R3EVEN.fuAct Q.cs w v)) = cjL Q w (ray χ m b v) := by
  have hw := W_vert Q hχ hm w hv
  obtain ⟨h1, -, -, -, -, h2, h3⟩ := equiv_part Q hχ hm hw
  have h4 : ray χ m b (S12 χ m b (R3EVEN.fuAct Q.cs w v)) = cj (ray χ m b (R3EVEN.fuAct Q.cs w v)) := by
    cases b
    · exact h2.symm
    · exact h3.symm
  rw [h4, ray_W Q hχ]
  rfl

theorem finrank_prod' {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] (p q : Submodule ℝ U) :
    Module.finrank ℝ ↥(p.prod q) = Module.finrank ℝ p + Module.finrank ℝ q := by
  rw [← Module.finrank_prod]
  exact LinearEquiv.finrank_eq
    { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      invFun := fun z => ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

include hχ hm in
/-- **REFLECTION PART** -/
theorem refl_part (hF : IsFussFan Q.cs χ m Φ) (hC : ConjInv χ m Φ) (D : Set Q.G) (w : Q.G) (i : ℤ) :
    Nonempty (homology (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) {fun v => S12 χ m false (R3EVEN.fuAct Q.cs w v)}) i ≃ₗ[ℤ]
      cohomology (orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) {fun v => S12 χ m true (R3EVEN.fuAct Q.cs w v)})
        (((Module.finrank ℝ ↥(fixSet Q.cs D ⊓ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w - 1)) +
          Module.finrank ℝ ↥(fixSet Q.cs D ⊓ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w + 1)) : ℕ) : ℤ) - 2 - i)) := by
  let T0 : Bool → Vx → Vx := fun b v => S12 χ m b (R3EVEN.fuAct Q.cs w v)
  let ℋ : Set ((Bool → Vx → Vx) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))) :=
    ((fun g => (fun _ => R3EVEN.fuAct Q.cs g, wL Q.cs g)) '' D) ∪ {(T0, cjL Q w)}
  let 𝒯 : Set (Bool → Vx → Vx) := Prod.fst '' ℋ
  have hAt : ∀ b, At b 𝒯 = (fun g => R3EVEN.fuAct Q.cs g) '' D ∪ {T0 b} := by
    intro b
    simp only [At, 𝒯, ℋ, Set.image_union, Set.image_image, Set.image_singleton]
  have hK : ∀ b, orbitS (cpfmOn Q.cs χ m (fixSet Q.cs D)) {T0 b} = orbitS XX (At b 𝒯) := fun b => by
    rw [orbitS_part (mem_on Q hχ hm D), hAt]
  let ℋ' : Set ((Cop Bool Vx → Cop Bool Vx) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))) := (fun p => (lft p.1, p.2)) '' ℋ
  have hT := traceS hF.1 ℋ'
    (by
      rintro _ ⟨p, hp, rfl⟩ c hc ⟨b, v⟩ ha
      have hv := fan_vert Q hχ hm hF hc ha
      rcases hp with ⟨g, _, rfl⟩ | hp
      · exact ray_W Q hχ g b v
      · obtain rfl := Set.mem_singleton_iff.1 hp
        exact ray_refl Q hχ hm b w hv)
    (by
      rintro _ ⟨p, hp, rfl⟩ c hc
      rcases hp with ⟨g, _, rfl⟩ | hp
      · exact hF.2.2.1 g c hc
      · obtain rfl := Set.mem_singleton_iff.1 hp
        have h := hC _ (hF.2.2.1 w c hc)
        rw [lft_comp] at h
        exact h)
  have e1 : Prod.fst '' ℋ' = lft '' 𝒯 := by simp only [ℋ', 𝒯, Set.image_image]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ℋ', LinearMap.ker (σ - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) =
      (fixSet Q.cs D ⊓ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w - 1)).prod
        (fixSet Q.cs D ⊓ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w + 1)) := by
    ext z
    rw [fix_iff, Submodule.mem_prod, Submodule.mem_inf, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
    have hz : cjL Q w z = z ↔ (F16.CoxeterSystem.geometricRepresentation Q.cs w - 1) z.1 = 0 ∧ (F16.CoxeterSystem.geometricRepresentation Q.cs w + 1) z.2 = 0 := by
      rw [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply, Module.End.one_apply, sub_eq_zero]
      unfold cjL
      rw [LinearMap.prodMap_apply, Prod.ext_iff]
      refine and_congr Iff.rfl ?_
      rw [LinearMap.neg_apply]
      constructor
      · intro h; nth_rewrite 2 [← h]; exact add_neg_cancel _
      · intro h; exact neg_eq_of_add_eq_zero_right h
    constructor
    · rintro ⟨-, h⟩
      have h1 := (mem_YC Q D z).2 fun g hg => h _ ⟨_, ⟨_, Or.inl ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      have h2 := hz.1 (h _ ⟨_, ⟨_, Or.inr rfl, rfl⟩, rfl⟩)
      exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨Submodule.mem_top, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rcases hp with ⟨g, hg, rfl⟩ | hp
      · exact (mem_YC Q D z).1 ⟨h1, h3⟩ g hg
      · obtain rfl := Set.mem_singleton_iff.1 hp
        exact hz.2 ⟨h2, h4⟩
  rw [e1, e2] at hT
  have hS := F74.fanSphere _ _ _ _ _ hT
  rw [finrank_prod'] at hS
  have hcx := cpf_cx Q hχ hm
  have i0 := half_iso (𝒯 := 𝒯) hF.1.1 hF.2.1 hcx false
  have i1 := half_iso (𝒯 := 𝒯) hF.1.1 hF.2.1 hcx true
  rw [← hK] at i0 i1
  have h := dual_halves _ _ hS _ _ (hf_cover hF.1.1 hF.2.1) (hf_disj hF.1.1 hF.2.1) _ _ i0 i1 i
  have hN : ∀ N : ℤ, N - 1 - 1 - i = N - 2 - i := fun N => by ring
  rw [hN] at h
  exact h

theorem dim_sq {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] (Y : Submodule ℝ U) (g : U →ₗ[ℝ] U) (hY : ∀ y ∈ Y, g y ∈ Y) :
    Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g - 1)) + Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g + 1)) = Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g * g - 1)) := by
  have m1 : ∀ x, x ∈ Y ⊓ LinearMap.ker (g - 1) ↔ x ∈ Y ∧ g x = x := fun x => by simp [sub_eq_zero]
  have m2 : ∀ x, x ∈ Y ⊓ LinearMap.ker (g + 1) ↔ x ∈ Y ∧ g x = -x := fun x => by simp [add_eq_zero_iff_eq_neg]
  have m3 : ∀ x, x ∈ Y ⊓ LinearMap.ker (g * g - 1) ↔ x ∈ Y ∧ g (g x) = x := fun x => by simp [sub_eq_zero]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Y ⊓ LinearMap.ker (g - 1)) (Y ⊓ LinearMap.ker (g + 1))
  have hinf : (Y ⊓ LinearMap.ker (g - 1)) ⊓ (Y ⊓ LinearMap.ker (g + 1)) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    have h3 := ((m1 x).1 h1).2
    have h4 := ((m2 x).1 h2).2
    rw [h3] at h4
    have h5 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 2 [h4]; exact add_neg_cancel x
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  have hsup : (Y ⊓ LinearMap.ker (g - 1)) ⊔ (Y ⊓ LinearMap.ker (g + 1)) = Y ⊓ LinearMap.ker (g * g - 1) := by
    apply le_antisymm
    · refine sup_le (fun x hx => ?_) (fun x hx => ?_)
      · obtain ⟨h1, h2⟩ := (m1 x).1 hx
        exact (m3 x).2 ⟨h1, by rw [h2, h2]⟩
      · obtain ⟨h1, h2⟩ := (m2 x).1 hx
        exact (m3 x).2 ⟨h1, by rw [h2, map_neg, h2, neg_neg]⟩
    · intro x hx
      obtain ⟨h1, h2⟩ := (m3 x).1 hx
      rw [Submodule.mem_sup]
      refine ⟨(1 / 2 : ℝ) • (x + g x), (m1 _).2 ⟨Y.smul_mem _ (Y.add_mem h1 (hY x h1)), by rw [map_smul, map_add, h2, add_comm]⟩,
        (1 / 2 : ℝ) • (x - g x), (m2 _).2 ⟨Y.smul_mem _ (Y.sub_mem h1 (hY x h1)), by rw [map_smul, map_sub, h2, ← smul_neg, neg_sub]⟩, ?_⟩
      rw [← smul_add]
      have : x + g x + (x - g x) = (2 : ℝ) • x := by module
      rw [this, smul_smul]; norm_num
  rw [hinf, finrank_bot, _root_.add_zero, hsup] at h
  exact h.symm

include hχ hm in
/-- **NO-GO**, first part -/
theorem nogo_one {U κ : Type} [AddCommGroup U] [Module ℝ U] {E : Submodule ℝ U} {ρ : Cop κ Vx → U} {Φ : Finset (Finset (Cop κ Vx))} {σ : U →ₗ[ℝ] U} {j : ℕ}
    (h0 : 0 < j) (h1 : j < m * χ.order + 2) (hF : IsCompleteFan E ρ Φ) (hX : ∀ r s, s.image (Cop.mk r) ∈ Φ → s ∈ XX)
    (hρ : ∀ c ∈ Φ, ∀ a ∈ c, ρ ⟨a.cp, (R3EVEN.fuR χ m)^[j] a.vx⟩ = σ (ρ a)) (hI : ∀ c ∈ Φ, c.image (lft fun _ => (R3EVEN.fuR χ m)^[j]) ∈ Φ) {x : U} (hx : x ∈ E) (hσ : σ x = x) :
    x = 0 := by
  let T : κ → Vx → Vx := fun _ => (R3EVEN.fuR χ m)^[j]
  have hT := traceS hF {(lft T, σ)}
    (by
      intro p hp c hc a ha
      obtain rfl := Set.mem_singleton_iff.1 hp
      exact hρ c hc a ha)
    (by
      intro p hp c hc
      obtain rfl := Set.mem_singleton_iff.1 hp
      exact hI c hc)
  obtain ⟨S, hS, hxS⟩ := hT.2.2.2.2 x (fix_iff.2 ⟨hx, by rintro _ ⟨p, hp, rfl⟩; obtain rfl := Set.mem_singleton_iff.1 hp; exact hσ⟩)
  have hS0 : S = ∅ := by
    by_contra hne
    obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hat := atom_val ((mem_orbitS.1 hS).1 hA)
    have e : Prod.fst '' ({(lft T, σ)} : Set ((Cop κ Vx → Cop κ Vx) × (U →ₗ[ℝ] U))) = lft '' {T} := by rw [Set.image_singleton, Set.image_singleton]
    rw [e] at hat
    obtain ⟨b, s, hsn, hs⟩ := atom_one hF.1 hat
    obtain ⟨h2, -, h3, -⟩ := mem_atomsS.1 hat
    rw [← hs] at h2 h3
    have h4 : s.image (R3EVEN.fuR χ m)^[j] = s := inv_lft.1 h3 _ ⟨T, rfl, rfl⟩
    exact hsn.ne_empty (no_stable Q hχ hm h0 h1 (hX b s h2) h4)
  obtain ⟨l, -, hl⟩ := hxS
  rw [hl, hS0, Finset.sum_empty]

end Parts2

end FUSSRED

namespace FUSSRED

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Parts3

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vx" => FUSS.FussVtx Q.B

theorem R3_snd (n : ℕ) (v : Q.B →₀ ℝ) : (R3 χ ^ n) (0, v) = (0, (-1 : ℝ) ^ n • v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    unfold R3
    rw [LinearMap.prodMap_apply, map_zero, LinearMap.neg_apply, LinearMap.id_apply, pow_succ', neg_one_mul, neg_smul]

include hχ in
/-- **NO-GO**, `m = 2` -/
theorem nogo_two (i : Q.B) {κ : Type} (π : Equiv.Perm κ) {d : ℕ} (hd : 0 < d) (hd2 : 2 * d < 2 * χ.order + 2) (hπ : π ^ d = 1)
    (ρ : Cop κ Vx → ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) × (Q.B →₀ ℝ)) (Φ : Finset (Finset (Cop κ Vx))) (hF : IsCompleteFan ⊤ ρ Φ)
    (hX : ∀ r s, s.image (Cop.mk r) ∈ Φ → s ∈ P1OF.cpfL Q.cs χ 2) (hρ : ∀ c ∈ Φ, ∀ a ∈ c, ρ ⟨π a.cp, R3EVEN.fuR χ 2 a.vx⟩ = R3 χ (ρ a))
    (hI : ∀ c ∈ Φ, c.image (fun a => ⟨π a.cp, R3EVEN.fuR χ 2 a.vx⟩) ∈ Φ) : False := by
  let T : Cop κ Vx → Cop κ Vx := fun a => ⟨π a.cp, R3EVEN.fuR χ 2 a.vx⟩
  have hit : ∀ (n : ℕ) (a : Cop κ Vx), T^[n] a = ⟨(π ^ n) a.cp, (R3EVEN.fuR χ 2)^[n] a.vx⟩ := by
    intro n a
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', Function.iterate_succ_apply']; rfl
  have hIn : ∀ n : ℕ, ∀ c ∈ Φ, c.image T^[n] ∈ Φ := by
    intro n c hc
    induction n with
    | zero => rw [Function.iterate_zero, Finset.image_id]; exact hc
    | succ n ih =>
      have h := hI _ ih
      rw [Finset.image_image] at h
      rw [Function.iterate_succ']; exact h
  have hρn : ∀ n : ℕ, ∀ c ∈ Φ, ∀ a ∈ c, ρ (T^[n] a) = (R3 χ ^ n) (ρ a) := by
    intro n c hc a ha
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', Module.End.mul_apply, ← ih]
      exact hρ _ (hIn n c hc) _ (Finset.mem_image_of_mem _ ha)
  have hπ2 : π ^ (2 * d) = 1 := by rw [mul_comm, pow_mul, hπ, one_pow]
  have hT : ∀ a, T^[2 * d] a = lft (fun _ => (R3EVEN.fuR χ 2)^[2 * d]) a := fun a => by rw [hit, hπ2]; rfl
  have h := nogo_one Q hχ (m := 2) (by norm_num) (σ := R3 χ ^ (2 * d)) (j := 2 * d) (by omega) (by omega) hF hX
    (fun c hc a ha => by rw [← hρn _ c hc a ha, hT]; rfl)
    (fun c hc => by
      have e : c.image (lft fun _ : κ => (R3EVEN.fuR χ 2)^[2 * d]) = c.image T^[2 * d] := Finset.image_congr fun a _ => (hT a).symm
      rw [e]; exact hIn _ c hc)
    (x := (0, simpleRoot i)) Submodule.mem_top (by rw [R3_snd, pow_mul, neg_one_sq, one_pow, one_smul])
  have h1 : (simpleRoot i : Q.B →₀ ℝ) = 0 := congrArg Prod.snd h
  have h2 := simple_self Q i
  rw [h1] at h2
  simp [bf] at h2

/-- a permutation of at most three points has order at most three -/
theorem perm_small {κ : Type} [Fintype κ] (π : Equiv.Perm κ) (h : Fintype.card κ ≤ 3) : ∃ d, 0 < d ∧ d ≤ 3 ∧ (Fintype.card κ ≤ 2 → d ≤ 2) ∧ π ^ d = 1 := by
  have key : ∀ n ≤ 3, ∀ p : Equiv.Perm (Fin n), p ^ 2 = 1 ∨ (3 ≤ n ∧ p ^ 3 = 1) := by
    intro n hn
    interval_cases n <;> decide
  have e : Equiv.Perm κ ≃* Equiv.Perm (Fin (Fintype.card κ)) := (Fintype.equivFin κ).permCongrHom
  rcases key _ h (e π) with h1 | ⟨h1, h2⟩
  · exact ⟨2, by norm_num, by norm_num, fun _ => le_rfl, e.injective (by rw [map_pow, h1, map_one])⟩
  · exact ⟨3, by norm_num, le_rfl, fun h' => by omega, e.injective (by rw [map_pow, h2, map_one])⟩

end Parts3

theorem unitProof_FUSSRED : UNIT_FUSSRED := by
  refine ⟨?_, ?_, ?_⟩
  · intro B W _ _ M _ _ cs hirr χ m hm Φ hF D H
    exact rot_part (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hm hF D H
  · intro B W _ _ M _ _ cs hirr χ m hm Φ hF hC D w
    exact ⟨refl_part (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hm hF hC D w, dim_sq _ _⟩
  · intro B W _ _ M _ _ cs hirr χ
    let Q := CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
    obtain ⟨i⟩ := hirr.1
    have h2 := SGINST.two_le_order cs χ hirr
    refine ⟨?_, ?_, ?_⟩
    · intro m hm U κ _ _ E ρ Φ σ j h0 h1 hF hX hρ hI x hx hσ
      exact nogo_one Q (χ := χ) rfl hm h0 h1 hF hX hρ hI hx hσ
    · rintro κ π d hd hd2 hπ ⟨ρ, Φ, hF, hX, hρ, hI⟩
      exact nogo_two Q (χ := χ) rfl i π hd hd2 hπ ρ Φ hF hX hρ hI
    · rintro κ _ π hκ ⟨ρ, Φ, hF, hX, hρ, hI⟩
      obtain ⟨d, h3, h4, h5, h6⟩ := perm_small π (by omega)
      refine nogo_two Q (χ := χ) rfl i π h3 ?_ h6 ρ Φ hF hX hρ hI
      rcases hκ with h | ⟨h, h'⟩
      · have := h5 h; omega
      · obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
        obtain ⟨w⟩ := hirr.2.preconnected i j
        have h7 : 3 ≤ χ.order := by
          cases w with
          | nil => exact absurd rfl hj
          | cons hadj _ => exact F59.OppAux.three_le_order χ hadj
        omega

end FUSSRED
