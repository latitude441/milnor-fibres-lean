/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SignFan
public import Library.MilnorTools.SheetMemFacets
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step74.Main
public import Library.ParkingComplex.Step78.Main
public import Library.ParkingComplex.Step80.Opt9x
public import Library.ParkingComplex.Step76.OneSheet
public import Library.ParkingComplex.Step79.Base
public import Library.ParkingComplex.Step4.Main
public import Library.ParkingComplex.Step71.Dim
public import Library.ParkingComplex.Step10.Main

@[expose] public section

/-!
# The orbit complexes of the rotation and of elements of `W` are Cohen-Macaulay

HAND PROOF. Let a set of vertex maps act on a complex. An atom is a minimal nonempty invariant face.
Atoms are disjoint, each invariant face is a union of atoms (`exists_face`), and the invariant
faces, read as sets of atoms, are the orbit complex. (1) Fans (`traceS`). Let a complete simplicial
fan have linear maps that match the vertex maps. Then the orbit complex, with the orbit sums as
rays, is a complete fan in the common fixed space. Independence and intersections follow because
atoms are disjoint. For the cover, let `x` be fixed and let `c` be the smallest face whose cone
contains `x`; `x` is also in the cone of the image of `c`, so `c` is invariant, and the coefficients
of `x` are constant on atoms because they are unique. (2) The rotation. The rotation `R` keeps the
adjacency of the doubled cluster fan: first, a mixed pair `(v, w)` goes to the mixed pair `(R w, v)`
(`mixedAdj_zeta`); the proof is by cases on the levels, with the word identities for alternating
products and the longest element (`rev_omega`, `wrap_omega`). Two uses give `mixedAdj_rot`. With the
rule for the decorations (`twist_R`), `R` acts on the rays as the multiplication by `e^(2πi/(h+2))`
(`ray_R`). The group `W` acts also (`Xi_act`). (3) The two halves. Each atom of the doubled complex
lies in one copy, and each copy induces the orbit complex `X` (`half_iso`). (4) The bound. Let a
face of `X` have `t` atoms. The points of a face are independent (`pts_indep`), so the `t` orbit
sums and their turns by a right angle are `2t` independent real vectors of the fixed space `F`. So
`2 (dim X + 1) ≤ dim F` (`card_bound`). (5) The result (`rows_cm`). By (1) and (2) the doubled orbit
complex is a homology sphere of dimension `dim F - 1`. It has two complementary full subcomplexes
isomorphic to `X`, and by (4) the sum of their dimensions is small enough for the duality lemma
`cm_halves`: both are Cohen-Macaulay over `ℤ` and equality holds in (4). So `X` is pure and
Cohen-Macaulay over `ℤ`, and `2 (dim X + 1) = dim_ℝ F`, for each set of maps `R^j ∘ u`, `u ∈ W`,
that is, `z ↦ e^(2πij/(h+2)) u z`. (6) A face is invariant under a set of elements of `W` if and
only if the elements fix each of its points, because a face has at most one vertex for each root
(`inv_iff_pts`).

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. The hypotheses are that `W` is finite and irreducible with a given two-colouring of
the diagram.
-/

set_option linter.unusedSectionVars false

set_option linter.deprecated false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

set_option linter.unusedTactic false

set_option linter.unnecessarySeqFocus false

set_option linter.unreachableTactic false

namespace ROTCM

open F1 F16 F74 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Defs

variable {V : Type*} [LinearOrder V]

/-- `s` is invariant under every map of the set `𝒯`. -/
def Inv (𝒯 : Set (V → V)) (s : Finset V) : Prop := ∀ T ∈ 𝒯, s.image T = s

open Classical in
/-- The atoms of a complex `Y` under a set `𝒯` of vertex maps: the minimal nonempty faces that are invariant under every map of `𝒯`. -/
noncomputable def atomsS (Y : Finset (Finset V)) (𝒯 : Set (V → V)) : Finset (Finset V) :=
  Y.filter fun s => s.Nonempty ∧ Inv 𝒯 s ∧ ∀ t ∈ Y, t ⊆ s → t.Nonempty → Inv 𝒯 t → t = s

/-- The orbit complex of `Y` under `𝒯`: the vertices are the atoms, and a set of atoms is a face if and only if its union is a face of `Y`. -/
noncomputable def orbitS (Y : Finset (Finset V)) (𝒯 : Set (V → V)) : Finset (Finset (AtomOf V)) :=
  ((atomsS Y 𝒯).map (AtomOf.emb V)).powerset.filter fun A => A.biUnion AtomOf.val ∈ Y

end Defs

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the vertex map `R^j ∘ u` of `CPF(W)`, for `p = (j, u)` -/
noncomputable def rowT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (p : ℕ × W) (v : CPFVtx B) : CPFVtx B := (Rx χ)^[p.1] (act cs p.2 v)

/-- multiplication by `exp(iθ)` on `V ⊗ ℂ = V × V` (real part, imaginary part) -/
noncomputable def rotL (B : Type) (θ : ℝ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  LinearMap.prod (Real.cos θ • LinearMap.fst ℝ _ _ - Real.sin θ • LinearMap.snd ℝ _ _) (Real.sin θ • LinearMap.fst ℝ _ _ + Real.cos θ • LinearMap.snd ℝ _ _)

/-- the linear map `z ↦ exp(2πi j/(h + 2)) · u z` of `V ⊗ ℂ`, for `p = (j, u)` -/
noncomputable def rowL [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (p : ℕ × W) :
    ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  rotL B (2 * Real.pi * (p.1 : ℝ) / ((χ.order : ℝ) + 2)) ∘ₗ
    LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation cs p.2) (F16.CoxeterSystem.geometricRepresentation cs p.2)

/-- the common fixed space in `V ⊗ ℂ` of the maps of `H` (a real vector space) -/
noncomputable def rowFix [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (H : Set (ℕ × W)) : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) :=
  ⨅ p ∈ H, LinearMap.ker (rowL χ p - 1)

end Defs

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the points of `V` that every element of `D` fixes. If `D` is a set of reflections, this is a flat (an intersection of reflecting hyperplanes). -/
noncomputable def fixSet (cs : CoxeterSystem M W) (D : Set W) : Submodule ℝ (B →₀ ℝ) := ⨅ g ∈ D, LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs g - 1)

open Classical in
/-- the part of `CPF(W)` over a subspace `Y` of `V`: the faces with all points in `Y` -/
noncomputable def cpfOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) : Finset (Finset (CPFVtx B)) :=
  (cpf cs χ).filter fun s => ∀ v ∈ s, v.pt ∈ Y

end Defs

end ROTCM

namespace ROTCM

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Basic

variable {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} {𝒯 : Set (V → V)}

theorem mem_atomsS {s : Finset V} : s ∈ atomsS Y 𝒯 ↔ s ∈ Y ∧ s.Nonempty ∧ Inv 𝒯 s ∧ ∀ t ∈ Y, t ⊆ s → t.Nonempty → Inv 𝒯 t → t = s := by
  classical
  unfold atomsS; simp only [Finset.mem_filter]

theorem mem_orbitS {A : Finset (AtomOf V)} : A ∈ orbitS Y 𝒯 ↔ A ⊆ (atomsS Y 𝒯).map (AtomOf.emb V) ∧ A.biUnion AtomOf.val ∈ Y := by
  unfold orbitS; rw [Finset.mem_filter, Finset.mem_powerset]

theorem inv_singleton {T : V → V} {s : Finset V} : Inv {T} s ↔ s.image T = s := by simp [Inv]

/-- for one map this is the orbit complex of the project -/
theorem orbitS_singleton (T : V → V) : orbitS Y {T} = orbitC Y T := by
  have h : atomsS Y {T} = atoms Y T := by
    ext s; rw [mem_atomsS, OrbitApi.mem_atoms_iff]; simp only [inv_singleton]
  unfold orbitS orbitC; rw [h]

theorem atom_val {A : AtomOf V} (hA : A ∈ (atomsS Y 𝒯).map (AtomOf.emb V)) : A.val ∈ atomsS Y 𝒯 := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hA; exact hs

theorem inv_sub {a t : Finset V} (ha : Inv 𝒯 a) (hta : t ⊆ a) (h : ∀ T ∈ 𝒯, ∀ x ∈ t, T x ∈ t) : Inv 𝒯 t := fun T hT =>
  OrbitApi.image_eq_of_subset (ha T hT) hta (h T hT)

theorem inv_mem {a : Finset V} (ha : Inv 𝒯 a) {T : V → V} (hT : T ∈ 𝒯) {x : V} (hx : x ∈ a) : T x ∈ a := OrbitApi.mem_of_image_eq (ha T hT) hx

theorem exists_atomS (hY : IsComplex Y) {s : Finset V} (hs : s ∈ Y) (hT : Inv 𝒯 s) {v : V} (hv : v ∈ s) : ∃ a ∈ atomsS Y 𝒯, a ⊆ s ∧ v ∈ a := by
  classical
  obtain ⟨a, haC, hmin⟩ := Finset.exists_min_image (Y.filter fun t => t ⊆ s ∧ v ∈ t ∧ Inv 𝒯 t) Finset.card
    ⟨s, Finset.mem_filter.2 ⟨hs, Finset.Subset.refl s, hv, hT⟩⟩
  obtain ⟨haY, has, hva, haT⟩ := Finset.mem_filter.1 haC
  refine ⟨a, mem_atomsS.2 ⟨haY, ⟨v, hva⟩, haT, fun t htY hta htn htT => ?_⟩, has, hva⟩
  by_cases hvt : v ∈ t
  · exact Finset.eq_of_subset_of_card_le hta (hmin t (Finset.mem_filter.2 ⟨htY, hta.trans has, hvt, htT⟩))
  · exfalso
    have hd : Inv 𝒯 (a \ t) := fun T hT => OrbitApi.image_sdiff_eq (haT T hT) hta (htT T hT)
    have h1 := hmin (a \ t) (Finset.mem_filter.2 ⟨hY.2 a haY _ Finset.sdiff_subset, Finset.sdiff_subset.trans has, Finset.mem_sdiff.2 ⟨hva, hvt⟩, hd⟩)
    have h2 : (a \ t).card < a.card := by
      rw [Finset.card_sdiff_of_subset hta]
      have := Finset.card_le_card hta
      have := htn.card_pos
      omega
    omega

theorem atomS_eq (hY : IsComplex Y) {a b : Finset V} (ha : a ∈ atomsS Y 𝒯) (hb : b ∈ atomsS Y 𝒯) {v : V} (hva : v ∈ a) (hvb : v ∈ b) : a = b := by
  obtain ⟨haY, -, haT, hamin⟩ := mem_atomsS.1 ha
  obtain ⟨-, -, hbT, hbmin⟩ := mem_atomsS.1 hb
  have hiY : a ∩ b ∈ Y := hY.2 a haY (a ∩ b) Finset.inter_subset_left
  have hiT : Inv 𝒯 (a ∩ b) := inv_sub haT Finset.inter_subset_left fun T hT x hx =>
    Finset.mem_inter.2 ⟨inv_mem haT hT (Finset.mem_inter.1 hx).1, inv_mem hbT hT (Finset.mem_inter.1 hx).2⟩
  have hn : (a ∩ b).Nonempty := ⟨v, Finset.mem_inter.2 ⟨hva, hvb⟩⟩
  exact (hamin _ hiY Finset.inter_subset_left hn hiT).symm.trans (hbmin _ hiY Finset.inter_subset_right hn hiT)

theorem disj (hY : IsComplex Y) {S : Finset (AtomOf V)} (hS : S ⊆ (atomsS Y 𝒯).map (AtomOf.emb V)) :
    Set.PairwiseDisjoint (S : Set (AtomOf V)) AtomOf.val := by
  intro A hA B hB hne
  change Disjoint A.val B.val
  rw [Finset.disjoint_left]
  intro v hvA hvB
  apply hne
  have h : A.val = B.val := atomS_eq hY (atom_val (hS (Finset.mem_coe.1 hA))) (atom_val (hS (Finset.mem_coe.1 hB))) hvA hvB
  cases A; cases B; exact congrArg AtomOf.mk h

theorem orbitS_isComplex (hY : IsComplex Y) : IsComplex (orbitS Y 𝒯) := by
  refine ⟨mem_orbitS.2 ⟨Finset.empty_subset _, by rw [Finset.biUnion_empty]; exact hY.1⟩, fun A hA B hBA => ?_⟩
  obtain ⟨h1, h2⟩ := mem_orbitS.1 hA
  exact mem_orbitS.2 ⟨hBA.trans h1, hY.2 _ h2 _ (Finset.biUnion_subset_biUnion_of_subset_left _ hBA)⟩

theorem union_inv {S : Finset (AtomOf V)} (hS : S ⊆ (atomsS Y 𝒯).map (AtomOf.emb V)) : Inv 𝒯 (S.biUnion AtomOf.val) := fun T hT => by
  rw [Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun A hA => (mem_atomsS.1 (atom_val (hS hA))).2.2.1 T hT

theorem verts_orbitS : verts (orbitS Y 𝒯) = (atomsS Y 𝒯).map (AtomOf.emb V) := by
  ext x
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨-, hx⟩
    exact (mem_orbitS.1 hx).1 (Finset.mem_singleton_self x)
  · intro hx
    have h : ({x} : Finset (AtomOf V)) ∈ orbitS Y 𝒯 := mem_orbitS.2 ⟨Finset.singleton_subset_iff.2 hx, by
      rw [Finset.singleton_biUnion]; exact (mem_atomsS.1 (atom_val hx)).1⟩
    exact ⟨⟨{x}, h, Finset.mem_singleton_self x⟩, h⟩

/-- every invariant face is the union of a face of the orbit complex -/
theorem exists_face (hY : IsComplex Y) {s : Finset V} (hs : s ∈ Y) (hT : Inv 𝒯 s) : ∃ S ∈ orbitS Y 𝒯, S.biUnion AtomOf.val = s := by
  classical
  have hU : (((atomsS Y 𝒯).filter fun a => a ⊆ s).map (AtomOf.emb V)).biUnion AtomOf.val = s := by
    rw [OrbitApi.biUnion_map_emb]
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
      exact (Finset.mem_filter.1 ha).2 hva
    · intro v hv
      obtain ⟨a, ha, has, hva⟩ := exists_atomS hY hs hT hv
      exact Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨ha, has⟩, hva⟩
  exact ⟨_, mem_orbitS.2 ⟨Finset.map_subset_map.2 (Finset.filter_subset _ _), by rw [hU]; exact hs⟩, hU⟩

end Basic

section Fan

open F74

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} {𝒯 : Set (ι → ι)}

/-- the coefficient of a vertex in a combination of orbit sums -/
noncomputable def cf (S : Finset (AtomOf ι)) (l : AtomOf ι → ℝ) (a : ι) : ℝ := ∑ B ∈ S, if a ∈ B.val then l B else 0

theorem cf_eq {S : Finset (AtomOf ι)} (hd : Set.PairwiseDisjoint (S : Set (AtomOf ι)) AtomOf.val) (l : AtomOf ι → ℝ) {A : AtomOf ι} (hA : A ∈ S)
    {a : ι} (ha : a ∈ A.val) : cf S l a = l A := by
  unfold cf
  rw [Finset.sum_eq_single A]
  · rw [ite_eq_left ha]
  · intro B hB hBA
    rw [ite_eq_right fun haB => Finset.disjoint_left.1 (hd (Finset.mem_coe.2 hA) (Finset.mem_coe.2 hB) hBA.symm) ha haB]
  · exact fun h => absurd hA h

theorem sum_cf {S : Finset (AtomOf ι)} (hd : Set.PairwiseDisjoint (S : Set (AtomOf ι)) AtomOf.val) (l : AtomOf ι → ℝ) (ρ : ι → U) :
    ∑ A ∈ S, l A • orbitSum ρ A = ∑ a ∈ S.biUnion AtomOf.val, cf S l a • ρ a := by
  rw [Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl fun A hA => ?_
  unfold orbitSum
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [cf_eq hd l hA ha]

theorem eq_zero_of {c : Finset ι} (hI : LinearIndependent ℝ (fun a : c => ρ (a : ι))) {f : ι → ℝ} (h : ∑ a ∈ c, f a • ρ a = 0) {a : ι} (ha : a ∈ c) : f a = 0 := by
  have h' : ∑ x : c, f (x : ι) • ρ (x : ι) = 0 := by rw [c.sum_coe_sort (fun x => f x • ρ x)]; exact h
  exact Fintype.linearIndependent_iff.1 hI (fun x => f (x : ι)) h' ⟨a, ha⟩

theorem eq_of {c : Finset ι} (hI : LinearIndependent ℝ (fun a : c => ρ (a : ι))) {f g : ι → ℝ} (h : ∑ a ∈ c, f a • ρ a = ∑ a ∈ c, g a • ρ a) {a : ι} (ha : a ∈ c) : f a = g a := by
  have : ∑ x ∈ c, (f x - g x) • ρ x = 0 := by simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, sub_eq_zero]; exact h
  exact sub_eq_zero.1 (eq_zero_of hI (f := fun x => f x - g x) this ha)

/-- a family of orbit sums over disjoint sets is independent if the vectors on the union are -/
theorem indep_orbit {S : Finset (AtomOf ι)} (hd : Set.PairwiseDisjoint (S : Set (AtomOf ι)) AtomOf.val) (hn : ∀ A ∈ S, A.val.Nonempty)
    (hI : LinearIndependent ℝ (fun a : (S.biUnion AtomOf.val : Finset ι) => ρ (a : ι))) : LinearIndependent ℝ (fun A : S => orbitSum ρ (A : AtomOf ι)) := by
  refine Fintype.linearIndependent_iff.2 fun g hg x0 => ?_
  let l : AtomOf ι → ℝ := fun A => if h : A ∈ S then g ⟨A, h⟩ else 0
  have hl : ∀ x : S, l (x : AtomOf ι) = g x := fun x => by simp [l]
  have h0 : ∑ A ∈ S, l A • orbitSum ρ A = 0 := by
    rw [← S.sum_coe_sort (fun A => l A • orbitSum ρ A), ← hg]
    exact Finset.sum_congr rfl fun x _ => by rw [hl]
  rw [sum_cf hd] at h0
  obtain ⟨a, ha⟩ := hn x0.1 x0.2
  have := eq_zero_of hI h0 (Finset.mem_biUnion.2 ⟨x0.1, x0.2, ha⟩)
  rwa [cf_eq hd l x0.2 ha, hl] at this

theorem fix_iff {E : Submodule ℝ U} {Sg : Set (U →ₗ[ℝ] U)} {x : U} : x ∈ E ⊓ ⨅ σ ∈ Sg, LinearMap.ker (σ - 1) ↔ x ∈ E ∧ ∀ σ ∈ Sg, σ x = x := by
  simp [Submodule.mem_inf, Submodule.mem_iInf, sub_eq_zero]

/-- **THE TRACE FAN OF A SET OF MAPS.** Let `Φ` be a complete simplicial fan in `E` and `ℋ` a set of pairs (vertex map `T`, linear map `σ`) such that
`T` maps faces to faces and the ray of `T a` is `σ` of the ray of `a`. Then the orbit complex of `Φ` under the vertex maps, with the orbit sums as rays, is a
complete simplicial fan in the space of the points of `E` that every `σ` fixes. -/
theorem traceS (hF : IsCompleteFan E ρ Φ) (ℋ : Set ((ι → ι) × (U →ₗ[ℝ] U))) (hρ : ∀ p ∈ ℋ, ∀ c ∈ Φ, ∀ a ∈ c, ρ (p.1 a) = p.2 (ρ a))
    (hΦ : ∀ p ∈ ℋ, ∀ c ∈ Φ, c.image p.1 ∈ Φ) :
    IsCompleteFan (E ⊓ ⨅ σ ∈ Prod.snd '' ℋ, LinearMap.ker (σ - 1)) (orbitSum ρ) (orbitS Φ (Prod.fst '' ℋ)) := by
  have hcx := hF.1
  have hσ : ∀ p ∈ ℋ, ∀ c ∈ Φ, c.image p.1 = c → ∀ m : ι → ℝ, p.2 (∑ a ∈ c, m a • ρ a) = ∑ a ∈ c, m a • ρ (p.1 a) := by
    intro p hp c hc _ m
    rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, hρ p hp c hc a ha]
  have hre : ∀ p ∈ ℋ, ∀ c ∈ Φ, c.image p.1 = c → ∀ f : ι → U, ∑ a ∈ c, f (p.1 a) = ∑ a ∈ c, f a := by
    intro p hp c hc hT f
    have h := Finset.sum_image (f := f) (OrbitApi.injOn_of_image_eq hT)
    rw [hT] at h
    exact h.symm
  refine ⟨orbitS_isComplex hcx, ?_, ?_, ?_, ?_⟩
  · intro S hS A hA
    obtain ⟨hAY, -, hAT, -⟩ := mem_atomsS.1 (atom_val ((mem_orbitS.1 hS).1 hA))
    rw [fix_iff]
    refine ⟨Submodule.sum_mem E fun a ha => hF.2.1 A.val hAY a ha, ?_⟩
    rintro σ ⟨p, hp, rfl⟩
    have hT := hAT p.1 ⟨p, hp, rfl⟩
    unfold orbitSum
    rw [map_sum, ← hre p hp A.val hAY hT ρ]
    exact Finset.sum_congr rfl fun a ha => (hρ p hp A.val hAY a ha).symm
  · intro S hS
    obtain ⟨h1, h2⟩ := mem_orbitS.1 hS
    exact indep_orbit (disj hcx h1) (fun A hA => (mem_atomsS.1 (atom_val (h1 hA))).2.1) (hF.2.2.1 _ h2)
  · intro S hS S' hS'
    obtain ⟨h1, h2⟩ := mem_orbitS.1 hS
    obtain ⟨h1', h2'⟩ := mem_orbitS.1 hS'
    have hd := disj hcx h1
    have hd' := disj hcx h1'
    have key : ∀ {R : Finset (AtomOf ι)}, R ⊆ (atomsS Φ (Prod.fst '' ℋ)).map (AtomOf.emb ι) → ∀ l : AtomOf ι → ℝ, (∀ A ∈ R, 0 ≤ l A) →
        ∑ A ∈ R, l A • orbitSum ρ A ∈ coneOf ρ (R.biUnion AtomOf.val) := by
      intro R hR l hl
      refine ⟨cf R l, fun a ha => ?_, sum_cf (disj hcx hR) l ρ⟩
      obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
      rw [cf_eq (disj hcx hR) l hA haA]; exact hl A hA
    ext x
    constructor
    · rintro ⟨⟨l, hl, hx⟩, ⟨l', hl', hx'⟩⟩
      have hm : x ∈ coneOf ρ (S.biUnion AtomOf.val ∩ S'.biUnion AtomOf.val) := by
        rw [← hF.2.2.2.1 _ h2 _ h2']
        exact ⟨hx ▸ key h1 l hl, hx' ▸ key h1' l' hl'⟩
      obtain ⟨m, hm0, hxm⟩ := hm
      have hz : ∀ A ∈ S, A ∉ S' → l A = 0 := by
        intro A hA hA'
        obtain ⟨a, ha⟩ := (mem_atomsS.1 (atom_val (h1 hA))).2.1
        have haU : a ∈ S.biUnion AtomOf.val := Finset.mem_biUnion.2 ⟨A, hA, ha⟩
        have haU' : a ∉ S.biUnion AtomOf.val ∩ S'.biUnion AtomOf.val := by
          intro h
          obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 h).2
          have : A.val = B.val := atomS_eq hcx (atom_val (h1 hA)) (atom_val (h1' hB)) ha haB
          have : A = B := by cases A; cases B; exact congrArg AtomOf.mk this
          exact hA' (this ▸ hB)
        have e : ∑ b ∈ S.biUnion AtomOf.val, cf S l b • ρ b =
            ∑ b ∈ S.biUnion AtomOf.val, (if b ∈ S.biUnion AtomOf.val ∩ S'.biUnion AtomOf.val then m b else 0) • ρ b := by
          rw [← sum_cf hd l ρ, ← hx, hxm]
          simp only [ite_smul, zero_smul]
          rw [Finset.sum_ite_mem, ← Finset.inter_assoc, Finset.inter_self]
        have := eq_of (hF.2.2.1 _ h2) e haU
        rwa [cf_eq hd l hA ha, ite_eq_right haU'] at this
      refine ⟨l, fun A hA => hl A (Finset.mem_inter.1 hA).1, ?_⟩
      rw [hx]
      refine (Finset.sum_subset Finset.inter_subset_left fun A hA hA' => ?_).symm
      rw [hz A hA fun h => hA' (Finset.mem_inter.2 ⟨hA, h⟩), zero_smul]
    · rintro ⟨l, hl, hx⟩
      have ext0 : ∀ R : Finset (AtomOf ι), S ∩ S' ⊆ R → x ∈ coneOf (orbitSum ρ) R := by
        intro R hR
        refine ⟨fun A => if A ∈ S ∩ S' then l A else 0, fun A _ => ?_, ?_⟩
        · dsimp only
          split_ifs with h
          · exact hl A h
          · exact le_rfl
        · rw [hx]
          simp only [ite_smul, zero_smul]
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hR]
      exact ⟨ext0 S Finset.inter_subset_left, ext0 S' Finset.inter_subset_right⟩
  · intro x hx
    classical
    rw [fix_iff] at hx
    obtain ⟨hxE, hxf⟩ := hx
    obtain ⟨c0, hc0, hx0⟩ := hF.2.2.2.2 x hxE
    obtain ⟨c, hcC, hmin⟩ := Finset.exists_min_image (Φ.filter fun c => x ∈ coneOf ρ c) Finset.card ⟨c0, Finset.mem_filter.2 ⟨hc0, hx0⟩⟩
    obtain ⟨hc, m, hm0, hxm⟩ := Finset.mem_filter.1 hcC
    have hinv : ∀ p ∈ ℋ, c.image p.1 = c := by
      intro p hp
      have hc' := hΦ p hp c hc
      have hle : (c.image p.1).card ≤ c.card := Finset.card_image_le
      have hx' : x ∈ coneOf ρ (c.image p.1) := by
        have e : x = ∑ a ∈ c, m a • ρ (p.1 a) := by
          have h := hxf p.2 ⟨p, hp, rfl⟩
          rw [hxm, map_sum] at h
          rw [hxm]
          exact h.symm.trans (Finset.sum_congr rfl fun a ha => by rw [map_smul, hρ p hp c hc a ha])
        refine ⟨fun b => ∑ a ∈ c with p.1 a = b, m a, fun b _ => Finset.sum_nonneg fun a ha => hm0 a (Finset.mem_filter.1 ha).1, ?_⟩
        rw [e, ← Finset.sum_fiberwise_of_maps_to (g := p.1) (t := c.image p.1) (fun a ha => Finset.mem_image_of_mem _ ha)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]
      have hx2 : x ∈ coneOf ρ (c ∩ c.image p.1) := by
        rw [← hF.2.2.2.1 c hc _ hc']
        exact ⟨⟨m, hm0, hxm⟩, hx'⟩
      have hle2 := hmin (c ∩ c.image p.1) (Finset.mem_filter.2 ⟨hcx.2 c hc _ Finset.inter_subset_left, hx2⟩)
      have h1 : c ∩ c.image p.1 = c := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle2
      exact (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h1) hle).symm
    have hI : Inv (Prod.fst '' ℋ) c := by rintro T ⟨p, hp, rfl⟩; exact hinv p hp
    obtain ⟨S, hS, hSc⟩ := exists_face hcx hc hI
    obtain ⟨h1, h2⟩ := mem_orbitS.1 hS
    have hmT : ∀ p ∈ ℋ, ∀ a ∈ c, m (p.1 a) = m a := by
      intro p hp a ha
      have hT := hinv p hp
      have e1 : ∑ a ∈ c, m a • ρ (p.1 a) = ∑ a ∈ c, m (p.1 a) • ρ (p.1 a) := by
        rw [hre p hp c hc hT fun b => m b • ρ b, ← hxm, ← hσ p hp c hc hT m, ← hxm]
        exact hxf p.2 ⟨p, hp, rfl⟩
      have hinj := OrbitApi.injOn_of_image_eq hT
      have hsurj : ∀ b ∈ c, ∃ a ∈ c, p.1 a = b := fun b hb => by rw [← hT] at hb; exact Finset.mem_image.1 hb
      choose! q hq hq' using hsurj
      have hqp : ∀ a ∈ c, q (p.1 a) = a := fun a ha => hinj (Finset.mem_coe.2 (hq _ (OrbitApi.mem_of_image_eq hT ha))) (Finset.mem_coe.2 ha) (hq' _ (OrbitApi.mem_of_image_eq hT ha))
      have e2 : ∑ b ∈ c, m (q b) • ρ b = ∑ b ∈ c, m b • ρ b := by
        rw [← hre p hp c hc hT fun b => m b • ρ b, ← hre p hp c hc hT fun b => m (q b) • ρ b, ← e1]
        exact Finset.sum_congr rfl fun a ha => by rw [hqp a ha]
      have := eq_of (hF.2.2.1 c hc) (f := fun b => m (q b)) (g := m) e2 (OrbitApi.mem_of_image_eq hT ha)
      rw [← this, hqp a ha]
    have hconst : ∀ A ∈ S, ∀ a ∈ A.val, ∀ b ∈ A.val, m a = m b := by
      intro A hA a ha b hb
      obtain ⟨hAY, -, hAT, hAm⟩ := mem_atomsS.1 (atom_val (h1 hA))
      have hAc : A.val ⊆ c := by rw [← hSc]; exact Finset.subset_biUnion_of_mem AtomOf.val hA
      have ht : A.val.filter (fun x => m x = m b) = A.val := by
        refine hAm _ (hcx.2 _ hAY _ (Finset.filter_subset _ _)) (Finset.filter_subset _ _) ⟨b, Finset.mem_filter.2 ⟨hb, rfl⟩⟩ ?_
        refine inv_sub hAT (Finset.filter_subset _ _) ?_
        rintro T ⟨p, hp, rfl⟩ y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
        exact Finset.mem_filter.2 ⟨inv_mem hAT ⟨p, hp, rfl⟩ hy1, (hmT p hp y (hAc hy1)).trans hy2⟩
      rw [← ht] at ha
      exact (Finset.mem_filter.1 ha).2
    let l : AtomOf ι → ℝ := fun A => if h : A.val.Nonempty then m h.choose else 0
    have hl : ∀ A ∈ S, ∀ a ∈ A.val, l A = m a := by
      intro A hA a ha
      have hn : A.val.Nonempty := ⟨a, ha⟩
      have : l A = m hn.choose := by simp only [l]; rw [dite_eq_left hn]
      rw [this]; exact hconst A hA _ hn.choose_spec a ha
    refine ⟨S, hS, l, fun A hA => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := (mem_atomsS.1 (atom_val (h1 hA))).2.1
      rw [hl A hA a ha]
      exact hm0 a (by rw [← hSc]; exact Finset.mem_biUnion.2 ⟨A, hA, ha⟩)
    · rw [sum_cf (disj hcx h1) l ρ, hSc, hxm]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← hSc] at ha
      obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
      rw [cf_eq (disj hcx h1) l hA haA, hl A hA a haA]

end Fan

end ROTCM

namespace ROTCM

open F1 F16 F74 F18

open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section ForkHelpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem fork_altProd_zero {G : Type*} [Monoid G] (x y : G) : altProd x y 0 = 1 := rfl

theorem fork_altProd_succ {G : Type*} [Monoid G] (x y : G) (n : ℕ) :
    altProd x y (n + 1) = x * altProd y x n := rfl

/-- `t_b² = 1`, read off the altProd inverse at `L = 1`. -/
theorem fork_prod_sq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hINV : ∀ (e : Bool) (L : ℕ), (altProd (χ.prod e) (χ.prod (!e)) L)⁻¹ =
      if L % 2 = 0 then altProd (χ.prod (!e)) (χ.prod e) L else altProd (χ.prod e) (χ.prod (!e)) L)
    (b : Bool) : χ.prod b * χ.prod b = 1 := by
  have h := hINV b 1
  have h1 : altProd (χ.prod b) (χ.prod (!b)) 1 = χ.prod b := by simp [altProd]
  rw [h1, if_neg (show ¬ ((1 : ℕ) % 2 = 0) by decide)] at h
  calc χ.prod b * χ.prod b = χ.prod b * (χ.prod b)⁻¹ := by rw [h]
    _ = 1 := mul_inv_cancel _

/-- LEMMA REV with the colours as variables. -/
theorem fork_rev_core [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ}
    (hINV : ∀ (e : Bool) (L : ℕ), (altProd (χ.prod e) (χ.prod (!e)) L)⁻¹ =
      if L % 2 = 0 then altProd (χ.prod (!e)) (χ.prod e) L else altProd (χ.prod e) (χ.prod (!e)) L)
    (hFIX : ∀ (e : Bool) {j : B}, χ.colour j ≠ e →
      CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω j) = ω j)
    (hRED : ∀ (e : Bool) (L : ℕ) {j : B}, (Even L ↔ χ.colour j ≠ e) →
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) (L + 1)) (ω j) =
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) L) (ω j))
    (i j : B) (e f : Bool) (hei : χ.colour i = e) (hfj : χ.colour j = f) (L : ℕ) :
    ∃ s : W, CoxeterSystem.geometricRepresentation cs s (ω j) = ω j ∧
      CoxeterSystem.geometricRepresentation cs
          (s * (altProd (χ.prod e) (χ.prod (!e)) L)⁻¹) (ω i) =
        CoxeterSystem.geometricRepresentation cs
          (altProd (χ.prod f) (χ.prod (!f)) L) (ω i) := by
  have hsq := fork_prod_sq cs χ hINV
  have hsame : (altProd (χ.prod e) (χ.prod (!e)) L)⁻¹ = altProd (χ.prod f) (χ.prod (!f)) L →
      ∃ s : W, CoxeterSystem.geometricRepresentation cs s (ω j) = ω j ∧
        CoxeterSystem.geometricRepresentation cs
            (s * (altProd (χ.prod e) (χ.prod (!e)) L)⁻¹) (ω i) =
          CoxeterSystem.geometricRepresentation cs
            (altProd (χ.prod f) (χ.prod (!f)) L) (ω i) := by
    intro hy
    exact ⟨1, F16.Glue.geometricRepresentation_one_apply cs _, by rw [one_mul, hy]⟩
  rcases L with _ | n
  · exact hsame (by simp [altProd])
  · have hflip : (altProd (χ.prod e) (χ.prod (!e)) (n + 1))⁻¹ = altProd (χ.prod (!f)) (χ.prod f) (n + 1) →
        (Even n ↔ χ.colour i ≠ f) →
        ∃ s : W, CoxeterSystem.geometricRepresentation cs s (ω j) = ω j ∧
          CoxeterSystem.geometricRepresentation cs
              (s * (altProd (χ.prod e) (χ.prod (!e)) (n + 1))⁻¹) (ω i) =
            CoxeterSystem.geometricRepresentation cs
              (altProd (χ.prod f) (χ.prod (!f)) (n + 1)) (ω i) := by
      intro hy hpar
      refine ⟨χ.prod (!f), hFIX (!f) (j := j) (by rw [hfj]; cases f <;> decide), ?_⟩
      rw [hy]
      have h2 : χ.prod (!f) * altProd (χ.prod (!f)) (χ.prod f) (n + 1) =
          altProd (χ.prod f) (χ.prod (!f)) n := by
        rw [fork_altProd_succ, ← mul_assoc, hsq, one_mul]
      rw [h2]
      exact (hRED f n hpar).symm
    have hinv := hINV e (n + 1)
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rw [if_neg (show ¬ ((n + 1) % 2 = 0) by omega)] at hinv
      cases e <;> cases f
      · exact hsame hinv
      · exact hflip hinv (by rw [Nat.even_iff, hei]; simp [hn])
      · exact hflip hinv (by rw [Nat.even_iff, hei]; simp [hn])
      · exact hsame hinv
    · rw [if_pos (show (n + 1) % 2 = 0 by omega)] at hinv
      cases e <;> cases f
      · exact hflip hinv (by rw [Nat.even_iff, hei]; simp [hn])
      · exact hsame hinv
      · exact hsame hinv
      · exact hflip hinv (by rw [Nat.even_iff, hei]; simp [hn])

end ForkHelpers

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- LEMMA REV (zeta pair, the reversal): `u^(e_j)_L ω_i ∈ Stab(ω_j) · (u^(e_i)_L)⁻¹ ω_i`. -/
theorem rev_omega [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ}
    (hINV : ∀ (e : Bool) (L : ℕ), (altProd (χ.prod e) (χ.prod (!e)) L)⁻¹ =
      if L % 2 = 0 then altProd (χ.prod (!e)) (χ.prod e) L else altProd (χ.prod e) (χ.prod (!e)) L)
    (hFIX : ∀ (e : Bool) {j : B}, χ.colour j ≠ e →
      CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω j) = ω j)
    (hRED : ∀ (e : Bool) (L : ℕ) {j : B}, (Even L ↔ χ.colour j ≠ e) →
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) (L + 1)) (ω j) =
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) L) (ω j))
    (i j : B) (L : ℕ) :
    ∃ s : W, CoxeterSystem.geometricRepresentation cs s (ω j) = ω j ∧
      CoxeterSystem.geometricRepresentation cs
          (s * (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) L)⁻¹) (ω i) =
        CoxeterSystem.geometricRepresentation cs
          (altProd (χ.prod (χ.colour j)) (χ.prod (!χ.colour j)) L) (ω i) := by
  exact fork_rev_core cs χ hINV hFIX hRED i j (χ.colour i) (χ.colour j) rfl rfl L

/-- THE WRAP IDENTITY (zeta pair, CASE 2): under the parity condition,
`u^(e_j)_(h - dk) ω_i ∈ Stab(ω_j) · w₀ (u^(e_i)_(dk - 2))⁻¹ ω_i`. -/
theorem wrap_omega [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ}
    (hINV : ∀ (e : Bool) (L : ℕ), (altProd (χ.prod e) (χ.prod (!e)) L)⁻¹ =
      if L % 2 = 0 then altProd (χ.prod (!e)) (χ.prod e) L else altProd (χ.prod e) (χ.prod (!e)) L)
    (hFIX : ∀ (e : Bool) {j : B}, χ.colour j ≠ e →
      CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω j) = ω j)
    (hRED : ∀ (e : Bool) (L : ℕ) {j : B}, (Even L ↔ χ.colour j ≠ e) →
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) (L + 1)) (ω j) =
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) L) (ω j))
    (hW0W0 : longest cs Set.univ * longest cs Set.univ = 1)
    (hRIGHT : ∀ (e : Bool) {L : ℕ}, L + 1 ≤ χ.order →
      altProd (χ.prod e) (χ.prod (!e)) L * longest cs Set.univ =
        χ.prod (!e) * altProd (χ.prod e) (χ.prod (!e)) (χ.order - L - 1))
    (hAW : χ.AWWord)
    (i j : B) (dk : ℕ) (hdk : dk ≤ χ.order + 2)
    (hpar : χ.colour j = χ.colour i ↔ ¬ Even (dk + χ.order)) :
    ∃ s : W, CoxeterSystem.geometricRepresentation cs s (ω j) = ω j ∧
      CoxeterSystem.geometricRepresentation cs
          (s * longest cs Set.univ * (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (dk - 2))⁻¹) (ω i) =
        CoxeterSystem.geometricRepresentation cs
          (altProd (χ.prod (χ.colour j)) (χ.prod (!χ.colour j)) (χ.order - dk)) (ω i) := by
  have g1 : ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs 1 v = v :=
    F16.Glue.geometricRepresentation_one_apply cs
  have gm : ∀ (a b : W) (v : B →₀ ℝ), CoxeterSystem.geometricRepresentation cs (a * b) v =
      CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs b v) :=
    F16.Glue.geometricRepresentation_mul_apply cs
  have hsq := fork_prod_sq cs χ hINV
  have hAWe : ∀ b : Bool, altProd (χ.prod b) (χ.prod (!b)) χ.order = longest cs Set.univ := by
    intro b
    cases b
    · exact hAW.2
    · exact hAW.1
  have hw0inv : (longest cs Set.univ)⁻¹ = longest cs Set.univ := inv_eq_of_mul_eq_one_right hW0W0
  have hfixi : CoxeterSystem.geometricRepresentation cs (χ.prod (!χ.colour i)) (ω i) = ω i :=
    hFIX (!χ.colour i) (j := i) (by generalize χ.colour i = b; cases b <;> decide)
  have hpos : 0 < χ.order := by
    unfold Bicolouring.order
    exact orderOf_pos _
  rcases Nat.lt_or_ge χ.order dk with hbig | hsmall
  · rcases (show dk = χ.order + 1 ∨ dk = χ.order + 2 by omega) with h1 | h2
    ·
      subst h1
      refine ⟨1, g1 _, ?_⟩
      have hL : χ.order + 1 - 2 = χ.order - 1 := by omega
      have hR : χ.order - (χ.order + 1) = 0 := by omega
      rw [hL, hR]
      have hr := hRIGHT (χ.colour i) (L := χ.order - 1) (by omega)
      have hM : χ.order - (χ.order - 1) - 1 = 0 := by omega
      rw [hM, fork_altProd_zero, mul_one] at hr
      have key : 1 * longest cs Set.univ * (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i))
          (χ.order - 1))⁻¹ = χ.prod (!χ.colour i) := by
        rw [one_mul, ← hw0inv, ← mul_inv_rev, hr, inv_eq_of_mul_eq_one_right (hsq _)]
      rw [key, hfixi, fork_altProd_zero, g1]
    ·
      subst h2
      refine ⟨1, g1 _, ?_⟩
      have hL : χ.order + 2 - 2 = χ.order := by omega
      have hR : χ.order - (χ.order + 2) = 0 := by omega
      rw [hL, hR, hAWe, one_mul, mul_inv_cancel, fork_altProd_zero]
  · rcases Nat.eq_zero_or_pos dk with h0 | hdpos
    ·
      subst h0
      refine ⟨1, g1 _, ?_⟩
      rw [Nat.zero_sub, Nat.sub_zero, fork_altProd_zero, inv_one, mul_one, one_mul, hAWe]
    ·
      have hL1 : dk - 2 + 1 ≤ χ.order := by omega
      have hr := hRIGHT (χ.colour i) hL1
      have hk : longest cs Set.univ *
          (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (dk - 2))⁻¹ =
          (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (χ.order - (dk - 2) - 1))⁻¹ *
            χ.prod (!χ.colour i) := by
        rw [← hw0inv, ← mul_inv_rev, hr, mul_inv_rev, inv_eq_of_mul_eq_one_right (hsq _)]
      have key : ∀ s : W, s * longest cs Set.univ *
          (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (dk - 2))⁻¹ =
          s * (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (χ.order - (dk - 2) - 1))⁻¹ *
            χ.prod (!χ.colour i) := by
        intro s
        rw [mul_assoc s, hk, ← mul_assoc]
      obtain ⟨s, hs, hs2⟩ := fork_rev_core cs χ hINV hFIX hRED i j (χ.colour i) (χ.colour j) rfl rfl
        (χ.order - (dk - 2) - 1)
      refine ⟨s, hs, ?_⟩
      rw [key, gm, hfixi, hs2]
      rcases (show dk = 1 ∨ 2 ≤ dk by omega) with hd1 | hd2
      · have hidx : χ.order - (dk - 2) - 1 = χ.order - dk := by omega
        rw [hidx]
      · have hidx : χ.order - (dk - 2) - 1 = (χ.order - dk) + 1 := by omega
        rw [hidx]
        apply hRED
        have hev : Even (χ.order - dk) ↔ Even (dk + χ.order) := by
          rw [Nat.even_iff, Nat.even_iff]
          constructor <;> intro h <;> omega
        rw [hev]
        constructor
        · intro he hij
          exact (hpar.mp hij.symm) he
        · intro hne
          by_contra hn
          exact hne (hpar.mpr hn).symm

end Theorems

section Pair

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- THE ZETA PAIR LEMMA: `mixedAdj v w → mixedAdj (Rx w) v` (the copies exchanged). -/
theorem mixedAdj_zeta [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hREV : ∀ (i j : B) (L : ℕ), ∃ s : W, CoxeterSystem.geometricRepresentation cs s (ω j) = ω j ∧
      CoxeterSystem.geometricRepresentation cs
          (s * (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) L)⁻¹) (ω i) =
        CoxeterSystem.geometricRepresentation cs
          (altProd (χ.prod (χ.colour j)) (χ.prod (!χ.colour j)) L) (ω i))
    (hWRAP : ∀ (i j : B) (dk : ℕ), dk ≤ χ.order + 2 → (χ.colour j = χ.colour i ↔ ¬ Even (dk + χ.order)) →
      ∃ s : W, CoxeterSystem.geometricRepresentation cs s (ω j) = ω j ∧
        CoxeterSystem.geometricRepresentation cs
            (s * longest cs Set.univ * (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (dk - 2))⁻¹) (ω i) =
          CoxeterSystem.geometricRepresentation cs
            (altProd (χ.prod (χ.colour j)) (χ.prod (!χ.colour j)) (χ.order - dk)) (ω i))
    (hROOT : ∀ {v : CPFVtx B}, v ∈ verts (cpf cs χ) → v.root ∈ aPos cs)
    (hLEV : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1)
    (hABS : ∀ {v w : CPFVtx B}, v.root ∈ aPos cs → w.root ∈ aPos cs →
      absDk χ k v w = ((levIdx χ w.root : ℤ) + 1 - (levIdx χ v.root : ℤ)).natAbs)
    (hRX : ∀ {w : CPFVtx B}, w ∈ verts (cpf cs χ) →
      Rx χ w = ⟨Rphi χ w.root, if χ.order ≤ levIdx χ w.root then -w.pt else w.pt⟩)
    (hRXV : ∀ {w : CPFVtx B}, w ∈ verts (cpf cs χ) → Rx χ w ∈ verts (cpf cs χ))
    (hLEVR : ∀ {a : B →₀ ℝ}, a ∈ aPos cs →
      levIdx χ (Rphi χ a) = if levIdx χ a < χ.order then levIdx χ a + 2 else levIdx χ a - χ.order)
    (hCOL : ∀ {v : CPFVtx B}, v ∈ verts (cpf cs χ) → ∀ (g : W) {i : B} {t : ℝ}, 0 < t →
      CoxeterSystem.geometricRepresentation cs g v.pt = t • ω i → (χ.colour i = false ↔ Even (levIdx χ v.root)))
    (hW0W0 : longest cs Set.univ * longest cs Set.univ = 1)
    (hW0OM : ∀ i : B,
      CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (ω i) = -ω (opp cs Set.univ i))
    {v w : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hw : w ∈ verts (cpf cs χ)) (hadj : mixedAdj cs χ ω k v w) :
    mixedAdj cs χ ω k (Rx χ w) v := by
  have g1 : ∀ x : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs 1 x = x :=
    F16.Glue.geometricRepresentation_one_apply cs
  have gm : ∀ (a b : W) (x : B →₀ ℝ), CoxeterSystem.geometricRepresentation cs (a * b) x =
      CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs b x) :=
    F16.Glue.geometricRepresentation_mul_apply cs
  obtain ⟨g, i, j, t, s, ht, hs, hgv, hgw⟩ := hadj
  have hvr := hROOT hv
  have hwr := hROOT hw
  have hRw := hRXV hw
  have hRwr := hROOT hRw
  have ha := hLEV hvr
  have hb := hLEV hwr
  have habs1 := hABS hvr hwr
  have habs2 := hABS hRwr hvr
  have hrx := hRX hw
  have hlr := hLEVR hwr
  have hRroot : (Rx χ w).root = Rphi χ w.root := by rw [hrx]
  rw [hRroot, hlr] at habs2
  by_cases hcase : levIdx χ w.root < χ.order
  ·
    rw [if_pos hcase] at habs2
    have hRpt : (Rx χ w).pt = w.pt := by rw [hrx, if_neg (not_le.mpr hcase)]
    have hdk : absDk χ k (Rx χ w) v = absDk χ k v w := by
      rw [habs1, habs2]
      omega
    obtain ⟨s1, hs1, hs1'⟩ := hREV i j (absDk χ k v w - 2)
    refine ⟨s1 * (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k v w - 2))⁻¹ * g,
      j, i, s, t, hs, ht, ?_, ?_⟩
    · rw [hRpt, gm, hgw, map_smul, ← gm, inv_mul_cancel_right, hs1]
    · rw [hdk, gm, hgv, map_smul, hs1']
  ·
    have hcase' : χ.order ≤ levIdx χ w.root := not_lt.mp hcase
    rw [if_neg hcase] at habs2
    have hRpt : (Rx χ w).pt = -w.pt := by rw [hrx, if_pos hcase']
    obtain ⟨dk, hdkdef⟩ : ∃ dk : ℕ, dk = levIdx χ w.root + 1 - levIdx χ v.root := ⟨_, rfl⟩
    have hd1 : absDk χ k v w = dk := by
      rw [habs1]
      omega
    have hd2 : absDk χ k (Rx χ w) v = χ.order + 2 - dk := by
      rw [habs2]
      omega
    have hdkle : dk ≤ χ.order + 2 := by omega
    have hidx : χ.order + 2 - dk - 2 = χ.order - dk := by omega
    have hw0inv : (longest cs Set.univ)⁻¹ = longest cs Set.univ := inv_eq_of_mul_eq_one_right hW0W0
    have hneg : -ω j = CoxeterSystem.geometricRepresentation cs (longest cs Set.univ)
        (ω (opp cs Set.univ j)) := by
      have h1 := hW0OM j
      have h2 : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ)
          (CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (ω j)) = ω j := by
        rw [← gm, hW0W0, g1]
      rw [h1, map_neg] at h2
      rw [← h2, neg_neg]
    have hgw' : CoxeterSystem.geometricRepresentation cs g (Rx χ w).pt =
        s • CoxeterSystem.geometricRepresentation cs
          (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (dk - 2) * longest cs Set.univ)
          (ω (opp cs Set.univ j)) := by
      rw [hRpt, map_neg, hgw, hd1, gm, ← hneg, map_neg, smul_neg]
    have hg1 : CoxeterSystem.geometricRepresentation cs
        ((altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (dk - 2) * longest cs Set.univ)⁻¹ * g)
          (Rx χ w).pt = s • ω (opp cs Set.univ j) := by
      rw [gm, hgw', map_smul, ← gm, inv_mul_cancel, g1]
    have hcolv := hCOL hv g ht hgv
    have hcolR := hCOL hRw _ hs hg1
    rw [hRroot, hlr, if_neg hcase] at hcolR
    have hpar : χ.colour (opp cs Set.univ j) = χ.colour i ↔ ¬ Even (dk + χ.order) := by
      rw [Nat.even_iff] at hcolv hcolR ⊢
      have hbool : ∀ x y : Bool, x = y ↔ (x = false ↔ y = false) := by
        intro x y
        cases x <;> cases y <;> simp
      rw [hbool, hcolR, hcolv]
      omega
    obtain ⟨s1, hs1, hs1'⟩ := hWRAP i (opp cs Set.univ j) dk hdkle hpar
    refine ⟨s1 * longest cs Set.univ *
        (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (dk - 2))⁻¹ * g,
      opp cs Set.univ j, i, s, t, hs, ht, ?_, ?_⟩
    · have hre : s1 * longest cs Set.univ *
          (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (dk - 2))⁻¹ * g =
          s1 * ((altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (dk - 2) *
            longest cs Set.univ)⁻¹ * g) := by
        rw [mul_inv_rev, hw0inv]
        simp only [mul_assoc]
      rw [hre, gm, hg1, map_smul, hs1]
    · rw [hd2, hidx, gm, hgv, map_smul, hs1']

end Pair

section Rot

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem altInv {G : Type*} [Group G] : ∀ {x y : G}, x * x = 1 → y * y = 1 → ∀ L : ℕ, (altProd x y L)⁻¹ = if L % 2 = 0 then altProd y x L else altProd x y L
  | x, y, hx, hy, 0 => by simp [altProd]
  | x, y, hx, hy, L + 1 => by
    have key : ∀ (n : ℕ) (x y : G), altProd x y (n + 1) = altProd x y n * (if n % 2 = 0 then x else y) := by
      intro n
      induction n with
      | zero => intro x y; simp [altProd]
      | succ n ih =>
        intro x y
        rw [altProd, ih y x, altProd, mul_assoc]
        congr 2
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · rw [if_pos h, if_neg (by omega)]
        · rw [if_neg (by omega), if_pos (by omega)]
    conv_lhs => rw [altProd]
    rw [mul_inv_rev, altInv hy hx L, inv_eq_of_mul_eq_one_right hx]
    rcases Nat.mod_two_eq_zero_or_one L with h | h
    · rw [if_pos h, if_neg (by omega), key L x y, if_pos h]
    · rw [if_neg (by omega), if_pos (by omega), key L y x, if_neg (by omega)]

/-- **the rotation keeps the mixed faces**: if `v` and `w` are adjacent across the two copies, so are `R v` and `R w` -/
theorem mixedAdj_rot (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {v w : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hw : w ∈ verts (cpf cs χ))
    (hadj : mixedAdj cs χ ω k v w) : mixedAdj cs χ ω k (Rx χ v) (Rx χ w) := by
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
    · rw [if_pos h, if_pos (hiff.2 h)]
    · rw [if_neg h, if_neg fun h' => h (hiff.1 h')]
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
  have hZ : ∀ {v w : CPFVtx B}, v ∈ verts (cpf cs χ) → w ∈ verts (cpf cs χ) → mixedAdj cs χ ω k v w → mixedAdj cs χ ω k (Rx χ w) v := by
    intro v w hv hw h
    exact mixedAdj_zeta cs hM χ hω k (rev_omega cs χ hINV hFIX hRED) (wrap_omega cs χ hINV hFIX hRED hW0 (HXT71.altProd_mul_longest cs hM χ) hAW)
      hROOT (fun ha => (hSPEC ha).1) hABS hRX hRXV hLEVR
      (HXT70.colour_label cs χ hω hSPEC (HXT42.lev_even cs hM χ hω) (HXT42.lev_odd cs hM χ hω)) hW0 (HXT71.longest_omega cs hω) hv hw h
  exact hZ (hRXV hw) hv (hZ hv hw hadj)

end Rot

end ROTCM

namespace ROTCM

open F1 F16 F74 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem rotL_apply {B : Type} (θ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    rotL B θ z = (Real.cos θ • z.1 - Real.sin θ • z.2, Real.sin θ • z.1 + Real.cos θ • z.2) := rfl

theorem rotL_add {B : Type} (θ η : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : rotL B (θ + η) z = rotL B θ (rotL B η z) := by
  simp only [rotL_apply, Real.cos_add, Real.sin_add]
  ext <;> simp <;> ring

theorem rotL_comm {B : Type} (θ η : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : rotL B θ (rotL B η z) = rotL B η (rotL B θ z) := by
  rw [← rotL_add, ← rotL_add, add_comm]

section Phase

variable {B : Type}

/-- the phase vector `ζ^n y`, `ζ = exp(iπ/(h+2))` -/
noncomputable def phv (h : ℕ) (n : ℤ) (y : B →₀ ℝ) : (B →₀ ℝ) × (B →₀ ℝ) :=
  (Real.cos (Real.pi * (n : ℝ) / ((h : ℝ) + 2)) • y, Real.sin (Real.pi * (n : ℝ) / ((h : ℝ) + 2)) • y)

theorem phv_congr {h : ℕ} {n n' : ℤ} (hn : (n : ZMod (2 * (h + 2))) = (n' : ZMod (2 * (h + 2)))) (y : B →₀ ℝ) : phv h n y = phv h n' y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hn
  obtain ⟨j, hj⟩ := hn
  have hd : ((h : ℝ) + 2) ≠ 0 := by positivity
  have hj' : (n' : ℝ) = (n : ℝ) + 2 * ((h : ℝ) + 2) * (j : ℝ) := by
    have h1 := congrArg (fun t : ℤ => (t : ℝ)) hj
    push_cast at h1
    linarith
  have key : Real.pi * (n' : ℝ) / ((h : ℝ) + 2) = Real.pi * (n : ℝ) / ((h : ℝ) + 2) + (j : ℝ) * (2 * Real.pi) := by
    rw [hj']; field_simp
  simp only [phv, key, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem phv_half (h : ℕ) (n : ℤ) (y : B →₀ ℝ) : phv h (n + ((h + 2 : ℕ) : ℤ)) (-y) = phv h n y := by
  have hd : ((h : ℝ) + 2) ≠ 0 := by positivity
  have key : Real.pi * (((n + ((h + 2 : ℕ) : ℤ) : ℤ)) : ℝ) / ((h : ℝ) + 2) = Real.pi * (n : ℝ) / ((h : ℝ) + 2) + Real.pi := by
    push_cast; field_simp
  simp only [phv, key, Real.cos_add_pi, Real.sin_add_pi, neg_smul_neg]

theorem phv_twist {h : ℕ} {y' y : B →₀ ℝ} {k' k : ZMod (2 * (h + 2))} (hT : Twist (h + 2) y' y k' k) (e : ZMod (2 * (h + 2))) {n' n : ℤ}
    (hn' : (n' : ZMod (2 * (h + 2))) = k' + e) (hn : (n : ZMod (2 * (h + 2))) = k + e) : phv h n' y' = phv h n y := by
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact phv_congr (hn'.trans hn.symm) _
  · have h2 : (n' : ZMod (2 * (h + 2))) = ((n + ((h + 2 : ℕ) : ℤ) : ℤ) : ZMod (2 * (h + 2))) := by
      rw [hn', Int.cast_add, hn, Int.cast_natCast]; ring
    rw [phv_congr h2, phv_half]

theorem rot_phv (h : ℕ) (n : ℤ) (y : B →₀ ℝ) : rotL B (2 * Real.pi / ((h : ℝ) + 2)) (phv h n y) = phv h (n + 2) y := by
  have key : Real.pi * (((n + 2 : ℤ)) : ℝ) / ((h : ℝ) + 2) = 2 * Real.pi / ((h : ℝ) + 2) + Real.pi * (n : ℝ) / ((h : ℝ) + 2) := by
    push_cast; ring
  simp only [rotL_apply, phv, key, Real.cos_add, Real.sin_add, smul_smul, ← sub_smul, ← add_smul]

end Phase

section Lift

variable {B : Type}

/-- the liftXi of a vertex map to the doubled complex: the same map on both copies -/
def liftXi (T : CPFVtx B → CPFVtx B) (v : XiVtx B) : XiVtx B := ⟨v.half, T v.vtx⟩

theorem liftXi_mk (T : CPFVtx B → CPFVtx B) (b : Bool) (s : Finset (CPFVtx B)) : (s.image (XiVtx.mk b)).image (liftXi T) = (s.image T).image (XiVtx.mk b) := by
  rw [Finset.image_image, Finset.image_image]; rfl

end Lift

section Rows

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem ray_phv {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (b : Bool) (x : CPFVtx B) :
    xiRay χ k ⟨b, x⟩ = phv χ.order (((k x.root).val : ℤ) + if b then 1 else 0) x.pt := by
  cases b <;> simp [xiRay, xiAngle, phv]

theorem cast_val' {n : ℕ} [NeZero n] (x : ZMod n) : (((x.val : ℕ) : ℤ) : ZMod n) = x := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- the rule (R) of the decoration at every vertex -/
theorem twist_R (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : Twist (χ.order + 2) (Rx χ v).pt v.pt (k (Rphi χ v.root)) (k v.root + 2) := by
  obtain ⟨a, z⟩ := v
  obtain ⟨ha, u, hy⟩ := (F44.Vert.mem_verts_cpf cs χ ⟨a, z⟩).1 hv
  change a ∈ aPos cs at ha
  change z = CoxeterSystem.geometricRepresentation cs u (xv χ a) at hy
  have h1 : CoxeterSystem.geometricRepresentation cs (chooseU χ a (xv χ a)) (xv χ a) = xv χ a :=
    F44.Vert.chooseU_spec χ ⟨1, by rw [map_one, Module.End.one_apply]⟩
  have h2 : CoxeterSystem.geometricRepresentation cs (chooseU χ a z) (xv χ a) = z := F44.Vert.chooseU_spec χ ⟨u, hy.symm⟩
  have h1' : CoxeterSystem.geometricRepresentation cs (chooseU χ a (xv χ a))⁻¹ (xv χ a) = xv χ a := by
    have h3 := congrArg (CoxeterSystem.geometricRepresentation cs (chooseU χ a (xv χ a))⁻¹) h1
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h3
    exact h3.symm
  set g := chooseU χ a z * (chooseU χ a (xv χ a))⁻¹ with hg
  have e1 : CoxeterSystem.geometricRepresentation cs g (Rx χ ⟨a, xv χ a⟩).pt = (Rx χ ⟨a, z⟩).pt := by
    change CoxeterSystem.geometricRepresentation cs g (CoxeterSystem.geometricRepresentation cs (chooseU χ a (xv χ a) * kappa χ a) (xv χ (Rphi χ a))) =
      CoxeterSystem.geometricRepresentation cs (chooseU χ a z * kappa χ a) (xv χ (Rphi χ a))
    rw [← Module.End.mul_apply, ← map_mul, hg, mul_assoc, inv_mul_cancel_left]
  have e2 : CoxeterSystem.geometricRepresentation cs g (xv χ a) = z := by
    rw [hg, map_mul, Module.End.mul_apply, h1', h2]
  have key := hk.2.2.1 a ha
  change Twist (χ.order + 2) (Rx χ ⟨a, z⟩).pt z (k (Rphi χ a)) (k a + 2)
  rcases key with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨by rw [← e1, h, e2], h'⟩
  · exact Or.inr ⟨by rw [← e1, h, map_neg, e2], h'⟩

/-- `R` acts on the rays of the doubled fan as the scalar `exp(2πi/(h+2))`, on both copies -/
theorem ray_R (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (b : Bool)
    {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : xiRay χ k ⟨b, Rx χ v⟩ = rotL B (2 * Real.pi / ((χ.order : ℝ) + 2)) (xiRay χ k ⟨b, v⟩) := by
  have : NeZero (2 * (χ.order + 2)) := ⟨by omega⟩
  rw [ray_phv, ray_phv, rot_phv]
  refine phv_twist (twist_R cs χ k hk hv) (if b then 1 else 0) ?_ ?_
  · rw [Int.cast_add, cast_val']; cases b <;> simp <;> rfl
  · rw [Int.cast_add, Int.cast_add, cast_val']; cases b <;> simp; ring

/-- `R^j ∘ u` acts on the rays of the doubled fan as the linear map `exp(2πi j/(h+2)) u` -/
theorem ray_row (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (b : Bool)
    (p : ℕ × W) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    xiRay χ k ⟨b, rowT χ p v⟩ = rowL χ p (xiRay χ k ⟨b, v⟩) ∧ rowT χ p v ∈ verts (cpf cs χ) := by
  obtain ⟨j, u⟩ := p
  have hv' : act cs u v ∈ verts (cpf cs χ) := F44.Vert.act_mem_verts cs χ u hv
  have h0 : xiRay χ k ⟨b, act cs u v⟩ = LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation cs u) (F16.CoxeterSystem.geometricRepresentation cs u) (xiRay χ k ⟨b, v⟩) := by
    simp only [xiRay, xiAngle, act, LinearMap.prodMap_apply, map_smul]
  change xiRay χ k ⟨b, (Rx χ)^[j] (act cs u v)⟩ = rotL B (2 * Real.pi * (j : ℝ) / ((χ.order : ℝ) + 2)) (LinearMap.prodMap _ _ (xiRay χ k ⟨b, v⟩)) ∧ (Rx χ)^[j] (act cs u v) ∈ _
  rw [← h0]
  induction j with
  | zero => simp [rotL_apply, hv']
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_, F47.OptApi.rx_mem_verts cs χ ih.2⟩
    rw [ray_R cs χ k hk b ih.2, ih.1, ← rotL_add]
    congr 2
    push_cast
    ring

/-- `R` maps facets of `CPF(W)` to facets -/
theorem facet_R (Q : CoxFactor) {s : Finset (CPFVtx Q.B)} (hs : s ∈ F1.facets (cpf Q.cs Q.chi)) : s.image (Rx Q.chi) ∈ F1.facets (cpf Q.cs Q.chi) := by
  classical
  obtain ⟨hB, hF⟩ := F52.Shared.rx_isSimpAut Q
  unfold F1.facets at hs ⊢
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  have hsv := cpf_face_subset_verts Q.cs Q.chi s h1
  refine Finset.mem_filter.2 ⟨(hF s hsv).1 h1, fun t ht hst => ?_⟩
  have htv := cpf_face_subset_verts Q.cs Q.chi t ht
  let r := (verts (cpf Q.cs Q.chi)).filter fun v => Rx Q.chi v ∈ t
  have hr : r.image (Rx Q.chi) = t := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.mem_filter.1 hx).2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hB.surjOn (Finset.mem_coe.2 (htv hy))
      exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hy⟩, rfl⟩
  have hrX : r ∈ cpf Q.cs Q.chi := (hF r (Finset.filter_subset _ _)).2 (by rw [hr]; exact ht)
  have hsr : s ⊆ r := fun v hv => Finset.mem_filter.2 ⟨hsv hv, hst (Finset.mem_image_of_mem _ hv)⟩
  rw [h2 r hrX hsr, hr]

end Rows

end ROTCM

namespace ROTCM

open F1 F16 F74 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Sym

theorem rho_mul {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (g g' : W) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (g * g') v = F16.CoxeterSystem.geometricRepresentation cs g (F16.CoxeterSystem.geometricRepresentation cs g' v) := by
  rw [map_mul]; rfl

section XiAct

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem Xi_act (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (g : W)
    {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) : c.image (liftXi (act cs g)) ∈ Xi cs χ ω k := by
  classical
  have hfac : ∀ p ∈ F1.facets (cpf cs χ), p.image (act cs g) ∈ F1.facets (cpf cs χ) := by
    intro p hp
    rw [F74.Act.mem_facets_cpf_iff] at hp ⊢
    obtain ⟨C, hC, u, rfl⟩ := hp
    refine ⟨C, hC, g * u, ?_⟩
    rw [Finset.image_image]
    refine Finset.image_congr fun a _ => ?_
    simp only [Function.comp, act, rho_mul]
  unfold Xi at hc ⊢
  obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
  unfold xiFacets at hf
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp1
  refine Finset.mem_biUnion.2 ⟨(p.1.image (act cs g)).image (XiVtx.mk false) ∪ (p.2.image (act cs g)).image (XiVtx.mk true), ?_, ?_⟩
  · unfold xiFacets
    refine Finset.mem_image.2 ⟨(p.1.image (act cs g), p.2.image (act cs g)), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hfac _ h1, hfac _ h2⟩, ?_⟩, rfl⟩
    intro v hv v' hv'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv'
    exact (F74.Act.mixedAdj_act cs χ ω k g x y).2 (hp2 x hx y hy)
  · refine Finset.mem_powerset.2 ((Finset.image_subset_image (Finset.mem_powerset.1 hcf)).trans ?_)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 hv with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy))
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy))

end XiAct

/-- each pair of clusters has a sheet (proof of `L90SPH.u1e`) -/
theorem u1e : U1E := by
  obtain ⟨h91, h92, h93, h94, -, -, -⟩ := F80.Opt9x.hx9x
  exact F78.u1e_glue h91 h92 h93 h94 SIGFAN.middle

/-- **the maps `R^j ∘ u`, on both copies at once, map faces of the doubled fan to faces** -/
theorem Xi_row (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2)))
    (hk : IsDecoration Q.cs Q.chi k) (p : ℕ × Q.G) {c : Finset (XiVtx Q.B)} (hc : c ∈ Xi Q.cs Q.chi ω k) :
    c.image (liftXi (rowT Q.chi p)) ∈ Xi Q.cs Q.chi ω k := by
  classical
  have hR : ∀ {c : Finset (XiVtx Q.B)}, c ∈ Xi Q.cs Q.chi ω k → c.image (liftXi (Rx Q.chi)) ∈ Xi Q.cs Q.chi ω k := by
    intro c hc
    unfold Xi at hc ⊢
    obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
    unfold xiFacets at hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨hq', hadj⟩ := Finset.mem_filter.1 hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq'
    have hV : ∀ {s : Finset (CPFVtx Q.B)}, s ∈ F1.facets (cpf Q.cs Q.chi) → ∀ v ∈ s, v ∈ verts (cpf Q.cs Q.chi) := fun hs v hv =>
      cpf_face_subset_verts Q.cs Q.chi _ (Finset.mem_filter.1 hs).1 hv
    refine Finset.mem_biUnion.2 ⟨(q.1.image (Rx Q.chi)).image (XiVtx.mk false) ∪ (q.2.image (Rx Q.chi)).image (XiVtx.mk true), ?_, ?_⟩
    · unfold xiFacets
      refine Finset.mem_image.2 ⟨(q.1.image (Rx Q.chi), q.2.image (Rx Q.chi)), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨facet_R Q h1, facet_R Q h2⟩, ?_⟩, rfl⟩
      intro v hv v' hv'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv'
      exact mixedAdj_rot Q.cs Q.irr Q.chi hω k hk (hV h1 x hx) (hV h2 y hy) (hadj x hx y hy)
    · rw [Finset.mem_powerset, ← liftXi_mk, ← liftXi_mk, ← Finset.image_union]
      exact Finset.image_subset_image (Finset.mem_powerset.1 hcf)
  obtain ⟨j, u⟩ := p
  have hA : c.image (liftXi (act Q.cs u)) ∈ Xi Q.cs Q.chi ω k :=
    Xi_act Q.cs Q.chi ω k u hc
  have hI : ∀ j : ℕ, c.image (liftXi (rowT Q.chi (j, u))) ∈ Xi Q.cs Q.chi ω k := by
    intro j
    induction j with
    | zero => exact hA
    | succ j ih =>
      have e : c.image (liftXi (rowT Q.chi (j + 1, u))) = (c.image (liftXi (rowT Q.chi (j, u)))).image (liftXi (Rx Q.chi)) := by
        rw [Finset.image_image]
        refine Finset.image_congr fun v _ => ?_
        change (⟨v.half, (Rx Q.chi)^[j + 1] (act Q.cs u v.vtx)⟩ : XiVtx Q.B) = ⟨v.half, Rx Q.chi ((Rx Q.chi)^[j] (act Q.cs u v.vtx))⟩
        rw [Function.iterate_succ_apply']
      rw [e]; exact hR ih
  exact hI j

end Sym

section Halves

variable {B : Type} {X : Finset (Finset (CPFVtx B))} {Φ : Finset (Finset (XiVtx B))} {𝒯 : Set (CPFVtx B → CPFVtx B)}

theorem mk_inj (b : Bool) : Function.Injective (XiVtx.mk (B := B) b) := fun _ _ h => (XiVtx.mk.inj h).2

theorem inv_liftXi {b : Bool} {s : Finset (CPFVtx B)} : Inv (liftXi '' 𝒯) (s.image (XiVtx.mk b)) ↔ Inv 𝒯 s := by
  constructor
  · intro h T hT
    have := h (liftXi T) ⟨T, hT, rfl⟩
    rw [liftXi_mk] at this
    exact Finset.image_injective (mk_inj b) this
  · rintro h _ ⟨T, hT, rfl⟩
    rw [liftXi_mk, h T hT]

/-- an atom of the doubled complex lies in one copy, and it is an atom of `X` there -/
theorem atom_half (hΦ : IsComplex Φ) (hX : ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Φ ↔ s ∈ X) {a : Finset (XiVtx B)} :
    a ∈ atomsS Φ (liftXi '' 𝒯) ↔ ∃ b, ∃ s ∈ atomsS X 𝒯, s.image (XiVtx.mk b) = a := by
  constructor
  · intro ha
    obtain ⟨haΦ, ⟨v, hv⟩, haT, hmin⟩ := mem_atomsS.1 ha
    have h1 : a.filter (fun w => w.half = v.half) = a := by
      refine hmin _ (hΦ.2 _ haΦ _ (Finset.filter_subset _ _)) (Finset.filter_subset _ _) ⟨v, Finset.mem_filter.2 ⟨hv, rfl⟩⟩
        (inv_sub haT (Finset.filter_subset _ _) ?_)
      rintro _ ⟨T, hT, rfl⟩ x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨inv_mem haT ⟨T, hT, rfl⟩ hx1, hx2⟩
    have h2 : (a.image XiVtx.vtx).image (XiVtx.mk v.half) = a := by
      rw [Finset.image_image]
      ext w
      constructor
      · intro hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        have : x.half = v.half := by rw [← h1] at hx; exact (Finset.mem_filter.1 hx).2
        change (⟨v.half, x.vtx⟩ : XiVtx B) ∈ a
        rw [← this]; exact hx
      · intro hw
        have : w.half = v.half := by rw [← h1] at hw; exact (Finset.mem_filter.1 hw).2
        refine Finset.mem_image.2 ⟨w, hw, ?_⟩
        change (⟨v.half, w.vtx⟩ : XiVtx B) = w
        rw [← this]
    refine ⟨v.half, a.image XiVtx.vtx, mem_atomsS.2 ⟨(hX v.half _).1 (by rw [h2]; exact haΦ), ⟨_, Finset.mem_image_of_mem _ hv⟩, inv_liftXi.1 (by rw [h2]; exact haT), ?_⟩, h2⟩
    intro t ht hts htn htT
    have := hmin (t.image (XiVtx.mk v.half)) ((hX _ _).2 ht) (by rw [← h2]; exact Finset.image_subset_image hts) (htn.image _) (inv_liftXi.2 htT)
    rw [← h2] at this
    exact Finset.image_injective (mk_inj _) this
  · rintro ⟨b, s, hs, rfl⟩
    obtain ⟨hsX, hsn, hsT, hmin⟩ := mem_atomsS.1 hs
    refine mem_atomsS.2 ⟨(hX _ _).2 hsX, hsn.image _, inv_liftXi.2 hsT, fun t ht hts htn htT => ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.subset_image_iff.1 hts
    rw [hmin r ((hX _ _).1 ht) (Finset.coe_subset.1 hr) (Finset.image_nonempty.1 htn) (inv_liftXi.1 htT)]

/-- the atoms in the copy `b` -/
noncomputable def hf (Φ : Finset (Finset (XiVtx B))) (𝒯 : Set (CPFVtx B → CPFVtx B)) (b : Bool) : Finset (AtomOf (XiVtx B)) :=
  halfAtoms (orbitS Φ (liftXi '' 𝒯)) b

theorem mem_hf (hΦ : IsComplex Φ) (hX : ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Φ ↔ s ∈ X) {b : Bool} {x : AtomOf (XiVtx B)} :
    x ∈ hf Φ 𝒯 b ↔ ∃ s ∈ atomsS X 𝒯, F74.RowIso.atomEmb b ⟨s⟩ = x := by
  unfold hf halfAtoms
  rw [Finset.mem_filter, verts_orbitS]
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
theorem half_iso (hΦ : IsComplex Φ) (hX : ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Φ ↔ s ∈ X) (hXc : IsComplex X) (b : Bool) :
    SimpIso (induced (orbitS Φ (liftXi '' 𝒯)) (hf Φ 𝒯 b)) (orbitS X 𝒯) := by
  have e : induced (orbitS Φ (liftXi '' 𝒯)) (hf Φ 𝒯 b) = (orbitS X 𝒯).image (Finset.map (F74.RowIso.atomEmb b)) := by
    ext A
    unfold induced
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      have hA : (((atomsS X 𝒯).map (AtomOf.emb (CPFVtx B))).filter fun a => F74.RowIso.atomEmb b a ∈ A).map (F74.RowIso.atomEmb b) = A := by
        ext x
        rw [Finset.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact (Finset.mem_filter.1 ha).2
        · intro hx
          obtain ⟨t, ht, rfl⟩ := (mem_hf hΦ hX).1 (h2 hx)
          exact ⟨⟨t⟩, Finset.mem_filter.2 ⟨Finset.mem_map_of_mem _ ht, hx⟩, rfl⟩
      refine ⟨_, mem_orbitS.2 ⟨Finset.filter_subset _ _, ?_⟩, hA⟩
      rw [← hX b, ← F74.RowIso.biUnion_map_atomEmb, hA]
      exact (mem_orbitS.1 h1).2
    · rintro ⟨A', hA', rfl⟩
      obtain ⟨h1, h2⟩ := mem_orbitS.1 hA'
      have hs : A'.map (F74.RowIso.atomEmb b) ⊆ hf Φ 𝒯 b := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (h1 ha)
        exact (mem_hf hΦ hX).2 ⟨t, ht, rfl⟩
      refine ⟨mem_orbitS.2 ⟨hs.trans ?_, ?_⟩, hs⟩
      · rw [← verts_orbitS]; exact Finset.filter_subset _ _
      · rw [F74.RowIso.biUnion_map_atomEmb, hX]; exact h2
  rw [e]
  exact Glue.simpIso_symm _ _ ((Glue.simpIso_iff_F11 _ _).2 (F11.Iso.simpIso_image (F74.RowIso.atomEmb b) (orbitS X 𝒯) (orbitS_isComplex hXc)))

theorem hf_cover (hΦ : IsComplex Φ) (hX : ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Φ ↔ s ∈ X) :
    verts (orbitS Φ (liftXi '' 𝒯)) ⊆ hf Φ 𝒯 false ∪ hf Φ 𝒯 true := by
  intro x hx
  rw [verts_orbitS] at hx
  obtain ⟨b, s, hs, hsx⟩ := (atom_half hΦ hX).1 (atom_val hx)
  have hx' : F74.RowIso.atomEmb b ⟨s⟩ = x := by cases x; exact congrArg AtomOf.mk hsx
  cases b
  · exact Finset.mem_union_left _ ((mem_hf hΦ hX).2 ⟨s, hs, hx'⟩)
  · exact Finset.mem_union_right _ ((mem_hf hΦ hX).2 ⟨s, hs, hx'⟩)

theorem hf_disj (hΦ : IsComplex Φ) (hX : ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Φ ↔ s ∈ X) : Disjoint (hf Φ 𝒯 false) (hf Φ 𝒯 true) := by
  rw [Finset.disjoint_left]
  intro x h0 h1
  obtain ⟨s, hs, rfl⟩ := (mem_hf hΦ hX).1 h0
  obtain ⟨v, hv⟩ := (mem_atomsS.1 hs).2.1
  exact Bool.false_ne_true ((Finset.mem_filter.1 h1).2 ⟨false, v⟩ (Finset.mem_image_of_mem _ hv))

theorem cm_fin {V V₀ V₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder V₀] [LinearOrder V₁] (Ψ : Finset (Finset V)) (N : ℤ) (hΨ : IsHomologySphere Ψ N)
    (A₀ A₁ : Finset V) (hc : ∀ x, x ∈ A₁ ↔ x ∉ A₀) (K₀ : Finset (Finset V₀)) (K₁ : Finset (Finset V₁))
    (h₀ : SimpIso (induced Ψ A₀) K₀) (h₁ : SimpIso (induced Ψ A₁) K₁) (hd : dim K₀ + dim K₁ ≤ N - 1) :
    IsCM K₀ ∧ IsCM K₁ ∧ dim K₀ + dim K₁ = N - 1 := by
  obtain rfl : A₁ = A₀ᶜ := by ext x; rw [hc, Finset.mem_compl]
  rw [← F71.Dim.dim_eq_of_simpIso _ _ h₀, ← F71.Dim.dim_eq_of_simpIso _ _ h₁] at hd
  obtain ⟨⟨-, c0⟩, ⟨-, c1⟩⟩ := F4.completion_isCM _ N _ hΨ hd
  have he := (F4.completion_facets _ N _ hΨ hd).2.2.1
  rw [F71.Dim.dim_eq_of_simpIso _ _ h₀, F71.Dim.dim_eq_of_simpIso _ _ h₁] at he
  exact ⟨(F16.Glue.simpIso_isCM _ _ h₀).1 c0, (F16.Glue.simpIso_isCM _ _ h₁).1 c1, he⟩

/-- complementary halves of a homology sphere with small dimensions are Cohen-Macaulay (vertex types that need not be finite) -/
theorem cm_halves {V V₀ V₁ : Type} [LinearOrder V] [LinearOrder V₀] [LinearOrder V₁] (Ψ : Finset (Finset V)) (N : ℤ) (hΨ : IsHomologySphere Ψ N)
    (A₀ A₁ : Finset V) (hcov : verts Ψ ⊆ A₀ ∪ A₁) (hdis : Disjoint A₀ A₁) (K₀ : Finset (Finset V₀)) (K₁ : Finset (Finset V₁))
    (h₀ : SimpIso (induced Ψ A₀) K₀) (h₁ : SimpIso (induced Ψ A₁) K₁) (hd : dim K₀ + dim K₁ ≤ N - 1) :
    IsCM K₀ ∧ IsCM K₁ ∧ dim K₀ + dim K₁ = N - 1 := by
  have hsub : ∀ s ∈ Ψ, s ⊆ F11.verts Ψ := F11.Iso.subset_verts_of_isComplex Ψ hΨ.1
  have hS : IsHomologySphere (F11.Iso.res Ψ) N := by
    have h := hΨ
    rw [← F11.Iso.push_res Ψ hsub] at h
    exact (F10.Stellar.push_isHomologySphere_iff _ _ N).1 h
  refine cm_fin (F11.Iso.res Ψ) N hS (A₀.subtype fun x => x ∈ F11.verts Ψ) (A₁.subtype fun x => x ∈ F11.verts Ψ) (fun x => ?_) K₀ K₁
    (F16.Glue.simpIso_trans _ _ _ (F74.Sph.simpIso_induced_res Ψ hΨ.1 hS.1 _ A₀ fun x => Finset.mem_subtype) h₀)
    (F16.Glue.simpIso_trans _ _ _ (F74.Sph.simpIso_induced_res Ψ hΨ.1 hS.1 _ A₁ fun x => Finset.mem_subtype) h₁) hd
  rw [Finset.mem_subtype, Finset.mem_subtype]
  constructor
  · exact fun h h' => Finset.disjoint_left.1 hdis h' h
  · intro h
    rcases Finset.mem_union.1 (hcov x.2) with h' | h'
    · exact absurd h' h
    · exact h'

end Halves

end ROTCM

namespace ROTCM

open F1 F16 F74 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Dim

/-- the points of the vertices of a face are linearly independent -/
theorem pts_indep (Q : CoxFactor) {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) : LinearIndependent ℝ (fun v : s => (v : CPFVtx Q.B).pt) := by
  obtain ⟨p, hp, hsp⟩ := F74.Act.exists_facet_cpf Q.cs Q.chi hs
  obtain ⟨C, hC, u, rfl⟩ := (F74.Act.mem_facets_cpf_iff Q.cs Q.chi p).1 hp
  have hcard := F79.Base.clusterPure Q.cs Q.chi C hC
  have hspan := F76.OneSheet.span_xv_eq_top Q.cs Q.chi C hC.1 hcard
  have hli : LinearIndependent ℝ (fun a : C => xv Q.chi (a : Q.B →₀ ℝ)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by rw [Fintype.card_coe, hcard, Module.finrank_finsupp_self])
  have hinj : Function.Injective (F16.CoxeterSystem.geometricRepresentation Q.cs u) := by
    intro x y h
    have := congrArg (F16.CoxeterSystem.geometricRepresentation Q.cs u⁻¹) h
    rwa [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, Module.End.one_apply] at this
  have hli' := hli.map' (F16.CoxeterSystem.geometricRepresentation Q.cs u) (LinearMap.ker_eq_bot.2 hinj)
  have hv : ∀ v : s, (v : CPFVtx Q.B).root ∈ C ∧ (v : CPFVtx Q.B).pt = F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi (v : CPFVtx Q.B).root) := by
    intro v
    obtain ⟨a, ha, hav⟩ := Finset.mem_image.1 (hsp v.2)
    rw [← hav]; exact ⟨ha, rfl⟩
  let e : s → C := fun v => ⟨(v : CPFVtx Q.B).root, (hv v).1⟩
  have he : Function.Injective e := by
    intro v w h
    have h1 : (v : CPFVtx Q.B).root = (w : CPFVtx Q.B).root := congrArg Subtype.val h
    have h2 : (v : CPFVtx Q.B).pt = (w : CPFVtx Q.B).pt := by rw [(hv v).2, (hv w).2, h1]
    apply Subtype.ext
    obtain ⟨⟨a, y⟩, _⟩ := v
    obtain ⟨⟨a', y'⟩, _⟩ := w
    simp only at h1 h2
    subst h1; subst h2; rfl
  have h := hli'.comp e he
  have hE : (fun v : s => (v : CPFVtx Q.B).pt) = (F16.CoxeterSystem.geometricRepresentation Q.cs u ∘ fun a : C => xv Q.chi (a : Q.B →₀ ℝ)) ∘ e := funext fun v => (hv v).2
  rw [hE]; exact h

/-- the rotation by a right angle commutes with the maps of the rows -/
theorem rowL_rotL (Q : CoxFactor) (p : ℕ × Q.G) (θ : ℝ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : rowL Q.chi p (rotL Q.B θ z) = rotL Q.B θ (rowL Q.chi p z) := by
  have h : ∀ z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ), rowL Q.chi p z = rotL Q.B (2 * Real.pi * (p.1 : ℝ) / ((Q.chi.order : ℝ) + 2))
      (F16.CoxeterSystem.geometricRepresentation Q.cs p.2 z.1, F16.CoxeterSystem.geometricRepresentation Q.cs p.2 z.2) := fun z => rfl
  rw [h, h, rotL_comm]
  congr 1
  simp only [rotL_apply, map_sub, map_add, map_smul]

theorem mem_rowFix (Q : CoxFactor) (H : Set (ℕ × Q.G)) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) : z ∈ rowFix Q.chi H ↔ ∀ p ∈ H, rowL Q.chi p z = z := by
  simp [rowFix, Submodule.mem_iInf, sub_eq_zero]

/-- **the dimension bound**: a face with `t` atoms gives `2t` independent vectors in the common fixed space -/
theorem card_bound (Q : CoxFactor) (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))) (hk : IsDecoration Q.cs Q.chi k) (H : Set (ℕ × Q.G))
    {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)) : 2 * S.card ≤ Module.finrank ℝ (rowFix Q.chi H) := by
  have hcx := F16.cpf_isComplex Q.cs Q.chi
  obtain ⟨h1, h2⟩ := mem_orbitS.1 hS
  have hd := disj hcx h1
  let r0 : CPFVtx Q.B → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := fun v => xiRay Q.chi k ⟨false, v⟩
  let r1 : CPFVtx Q.B → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := fun v => rotL Q.B (Real.pi / 2) (r0 v)
  have hf0 : ∀ A ∈ S, orbitSum r0 A ∈ rowFix Q.chi H := by
    intro A hA
    obtain ⟨hAX, -, hAT, -⟩ := mem_atomsS.1 (atom_val (h1 hA))
    rw [mem_rowFix]
    intro p hp
    have hT := hAT _ ⟨p, hp, rfl⟩
    unfold orbitSum
    rw [map_sum]
    have h := Finset.sum_image (f := r0) (OrbitApi.injOn_of_image_eq hT)
    rw [hT] at h
    rw [h]
    exact Finset.sum_congr rfl fun v hv => ((ray_row Q.cs Q.chi k hk false p (cpf_face_subset_verts Q.cs Q.chi _ hAX hv)).1).symm
  have hr1 : ∀ A : AtomOf (CPFVtx Q.B), orbitSum r1 A = rotL Q.B (Real.pi / 2) (orbitSum r0 A) := fun A => by
    unfold orbitSum; rw [map_sum]
  have hf1 : ∀ A ∈ S, orbitSum r1 A ∈ rowFix Q.chi H := by
    intro A hA
    rw [mem_rowFix]
    intro p hp
    rw [hr1, rowL_rotL, (mem_rowFix Q H _).1 (hf0 A hA) p hp]
  let F : S ⊕ S → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := Sum.elim (fun A => orbitSum r0 A.1) (fun A => orbitSum r1 A.1)
  have hF : LinearIndependent ℝ F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let α : AtomOf (CPFVtx Q.B) → ℝ := fun A => if h : A ∈ S then c (Sum.inl ⟨A, h⟩) else 0
    let β : AtomOf (CPFVtx Q.B) → ℝ := fun A => if h : A ∈ S then c (Sum.inr ⟨A, h⟩) else 0
    have hα : ∀ x : S, α x.1 = c (Sum.inl x) := fun x => by simp [α]
    have hβ : ∀ x : S, β x.1 = c (Sum.inr x) := fun x => by simp [β]
    have e1 : ∑ A ∈ S, α A • orbitSum r0 A + ∑ A ∈ S, β A • orbitSum r1 A = 0 := by
      have h := hc
      rw [Fintype.sum_sum_type] at h
      rw [← S.sum_coe_sort fun A => α A • orbitSum r0 A, ← S.sum_coe_sort fun A => β A • orbitSum r1 A, ← h]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by rw [hα]; rfl
      · exact Finset.sum_congr rfl fun x _ => by rw [hβ]; rfl
    rw [sum_cf hd α r0, sum_cf hd β r1] at e1
    have hy := pts_indep Q h2
    let θ : CPFVtx Q.B → ℝ := fun v => xiAngle Q.chi k ⟨false, v⟩
    have e2 : ∑ v ∈ S.biUnion AtomOf.val, (cf S α v * Real.cos (θ v) - cf S β v * Real.sin (θ v)) • v.pt = 0 := by
      have h := congrArg Prod.fst e1
      rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum, ← Finset.sum_add_distrib] at h
      rw [← Prod.fst_zero (M := Q.B →₀ ℝ) (N := Q.B →₀ ℝ), ← h]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [r1, r0, rotL_apply, xiRay, θ, Real.cos_pi_div_two, Real.sin_pi_div_two, Prod.smul_fst]
      module
    have e3 : ∑ v ∈ S.biUnion AtomOf.val, (cf S α v * Real.sin (θ v) + cf S β v * Real.cos (θ v)) • v.pt = 0 := by
      have h := congrArg Prod.snd e1
      rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum, ← Finset.sum_add_distrib] at h
      rw [← Prod.snd_zero (M := Q.B →₀ ℝ) (N := Q.B →₀ ℝ), ← h]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [r1, r0, rotL_apply, xiRay, θ, Real.cos_pi_div_two, Real.sin_pi_div_two, Prod.smul_snd]
      module
    have key : ∀ A ∈ S, α A = 0 ∧ β A = 0 := by
      intro A hA
      obtain ⟨v, hv⟩ := (mem_atomsS.1 (atom_val (h1 hA))).2.1
      have hvU : v ∈ S.biUnion AtomOf.val := Finset.mem_biUnion.2 ⟨A, hA, hv⟩
      have g1 := eq_zero_of (ρ := fun v : CPFVtx Q.B => v.pt) hy e2 hvU
      have g2 := eq_zero_of (ρ := fun v : CPFVtx Q.B => v.pt) hy e3 hvU
      rw [cf_eq hd α hA hv, cf_eq hd β hA hv] at g1 g2
      have g3 := Real.sin_sq_add_cos_sq (θ v)
      constructor
      · linear_combination (Real.cos (θ v)) * g1 + (Real.sin (θ v)) * g2 - (α A) * g3
      · linear_combination (-Real.sin (θ v)) * g1 + (Real.cos (θ v)) * g2 - (β A) * g3
    rintro (x | x)
    · rw [← hα]; exact (key x.1 x.2).1
    · rw [← hβ]; exact (key x.1 x.2).2
  have h3 := finrank_span_eq_card hF
  have h4 : Submodule.span ℝ (Set.range F) ≤ rowFix Q.chi H := by
    rw [Submodule.span_le]
    rintro _ ⟨x | x, rfl⟩
    · exact hf0 x.1 x.2
    · exact hf1 x.1 x.2
  have h5 := Submodule.finrank_mono h4
  rw [h3, Fintype.card_sum, Fintype.card_coe] at h5
  omega

end Dim

/-- **THE ROTATION ROWS, ALL AT ONCE.** For every finite irreducible coloured Coxeter system and every set `H` of pairs `(j, u)`, the orbit complex of the
maps `R^j ∘ u`, `(j, u) ∈ H`, on `CPF(W)` is pure and Cohen-Macaulay over `ℤ`, and twice (its dimension + 1) is the real dimension of the common fixed space of the
maps `z ↦ exp(2πi j/(h + 2)) u z` of `V ⊗ ℂ`. -/
theorem rows_cm (Q : CoxFactor) (H : Set (ℕ × Q.G)) :
    IsPure (orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)) ∧ IsCM (orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)) ∧
      2 * (dim (orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)) + 1) = (Module.finrank ℝ (rowFix Q.chi H) : ℤ) := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights Q.cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue Q.B Q.G Q.M Q.cs Q.irr Q.chi
  have hF : IsCompleteFan ⊤ (xiRay Q.chi k) (Xi Q.cs Q.chi ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  have hU := u1e Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  have hX : ∀ (b : Bool) (s : Finset (CPFVtx Q.B)), s.image (XiVtx.mk b) ∈ Xi Q.cs Q.chi ω k ↔ s ∈ cpf Q.cs Q.chi := F74.xi_half_faces Q.cs Q.chi ω k hU
  have hcx := F16.cpf_isComplex Q.cs Q.chi
  let ℋ : Set ((XiVtx Q.B → XiVtx Q.B) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))) := (fun p => (liftXi (rowT Q.chi p), rowL Q.chi p)) '' H
  have hT := traceS hF ℋ
    (by
      rintro _ ⟨p, _, rfl⟩ c hc ⟨b, v⟩ ha
      exact (ray_row Q.cs Q.chi k hk b p (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k hc ha)).1)
    (by
      rintro _ ⟨p, _, rfl⟩ c hc
      exact Xi_row Q hω k hk p hc)
  have e1 : Prod.fst '' ℋ = liftXi '' (rowT Q.chi '' H) := by simp only [ℋ, Set.image_image]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ℋ, LinearMap.ker (σ - 1) : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) = rowFix Q.chi H := by
    ext z
    rw [fix_iff, mem_rowFix]
    constructor
    · exact fun h p hp => h.2 _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · rintro h
      refine ⟨Submodule.mem_top, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact h p hp
  rw [e1, e2] at hT
  have hS := F74.fanSphere _ _ (rowFix Q.chi H) _ _ hT
  have hb : 2 * (dim (orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)) + 1) ≤ (Module.finrank ℝ (rowFix Q.chi H) : ℤ) := by
    have h : (orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H)).sup Finset.card ≤ Module.finrank ℝ (rowFix Q.chi H) / 2 := Finset.sup_le fun S hS => by
      have := card_bound Q k hk H hS
      omega
    unfold dim
    omega
  obtain ⟨c0, -, hd⟩ := cm_halves _ _ hS _ _ (hf_cover hF.1 hX) (hf_disj hF.1 hX) _ _ (half_iso hF.1 hX hcx false) (half_iso hF.1 hX hcx true) (by omega)
  exact ⟨F10.isPure_of_isCM _ c0, c0, by omega⟩

end ROTCM

namespace ROTCM

open F1 F16 F74 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem mem_fixSet (Q : CoxFactor) (D : Set Q.G) (x : Q.B →₀ ℝ) : x ∈ fixSet Q.cs D ↔ ∀ g ∈ D, F16.CoxeterSystem.geometricRepresentation Q.cs g x = x := by
  simp [fixSet, Submodule.mem_iInf, sub_eq_zero]

/-- a face has at most one vertex over each label -/
theorem root_inj (Q : CoxFactor) {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) {v w : CPFVtx Q.B} (hv : v ∈ s) (hw : w ∈ s) (h : v.root = w.root) : v = w := by
  obtain ⟨p, hp, hsp⟩ := F74.Act.exists_facet_cpf Q.cs Q.chi hs
  obtain ⟨C, hC, u, rfl⟩ := (F74.Act.mem_facets_cpf_iff Q.cs Q.chi p).1 hp
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hsp hv)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (hsp hw)
  simp only at h
  rw [h]

/-- a face is invariant under a set of elements of `W` if and only if they fix each of its points -/
theorem inv_iff_pts (Q : CoxFactor) (D : Set Q.G) {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    Inv (rowT Q.chi '' ((fun g => ((0 : ℕ), g)) '' D)) s ↔ ∀ v ∈ s, v.pt ∈ fixSet Q.cs D := by
  constructor
  · intro h v hv
    rw [mem_fixSet]
    intro g hg
    have h1 := inv_mem h ⟨(0, g), ⟨g, hg, rfl⟩, rfl⟩ hv
    have h2 : rowT Q.chi (0, g) v = v := root_inj Q hs h1 hv rfl
    exact congrArg CPFVtx.pt h2
  · rintro h _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have : s.image (rowT Q.chi (0, g)) = s.image id := Finset.image_congr fun v hv => by
      have h1 := (mem_fixSet Q D _).1 (h v hv) g hg
      obtain ⟨a, y⟩ := v
      change (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs g y⟩ : CPFVtx Q.B) = ⟨a, y⟩
      rw [show F16.CoxeterSystem.geometricRepresentation Q.cs g y = y from h1]
    rw [this, Finset.image_id]

theorem inv_union {V : Type*} [LinearOrder V] {𝒯 𝒯' : Set (V → V)} {s : Finset V} : Inv (𝒯 ∪ 𝒯') s ↔ Inv 𝒯 s ∧ Inv 𝒯' s := by
  simp only [Inv, Set.mem_union]
  exact ⟨fun h => ⟨fun T hT => h T (Or.inl hT), fun T hT => h T (Or.inr hT)⟩, fun h T hT => hT.elim (h.1 T) (h.2 T)⟩

theorem rowL_zero (Q : CoxFactor) (g : Q.G) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) :
    rowL Q.chi (0, g) z = (F16.CoxeterSystem.geometricRepresentation Q.cs g z.1, F16.CoxeterSystem.geometricRepresentation Q.cs g z.2) := by
  unfold rowL
  rw [LinearMap.comp_apply, LinearMap.prodMap_apply, rotL_apply]
  simp

end ROTCM
