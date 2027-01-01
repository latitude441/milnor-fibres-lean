/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step49.Basic
public import Library.ParkingComplex.Step49.BaseApi
public import Library.ParkingComplex.Step49.C1Api
public import Library.ParkingComplex.Step49.ProdApiAuxBlock
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step18.Main

@[expose] public section

/-!
# The parking complex of a product

HAND PROOF. Let the nodes of a Coxeter system be divided into blocks with no edges between different blocks. The theorem `prod_cpf` says that the join
of the parking complexes of the blocks is isomorphic to the parking complex of the system. The vertex `(a, p)` of the block `j` goes to `(E_j a, E_j
p)`, with `E_j` the inclusion of the coordinates. (1) The key fact is `iota_eq_iff`: if `u` acts on the blocks as `(g_j)`, then the vertex `(j, v)`
goes to `(E_j a, u x_(E_j a))` exactly when `v = (a, g_j x_a)`, because `x_(E_j a) = E_j x_a`. (2) The map is a bijection of the vertices: each almost
positive root lies in exactly one block, and each element of the group acts on the blocks as a tuple. (3) A face is given by a compatible set of roots
and one group element. Roots of different blocks are always compatible, and in one block compatibility is that of the block. So the faces of the join
and of the parking complex correspond (`faces`). (4) The map commutes with the group, because the product of the images of the `g_j` acts on the block
`j` as `g_j`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F49

namespace ProdApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

open ProdApiAuxBlock

variable {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {pres : ParaPres B W}

noncomputable def iotaMap (pres : ParaPres B W) : PVtx pres → CPFVtx B := fun x =>
  ⟨Finsupp.mapDomain (pres.e (ofLex x).1) (ofLex x).2.root,
    Finsupp.mapDomain (pres.e (ofLex x).1) (ofLex x).2.pt⟩

theorem iotaMap_toLex (pres : ParaPres B W) (j : Fin pres.r) (v : CPFVtx (pres.Q j).B) :
    iotaMap pres (toLex (⟨j, v⟩ : Σ j, CPFVtx (pres.Q j).B)) =
      ⟨Finsupp.mapDomain (pres.e j) v.root, Finsupp.mapDomain (pres.e j) v.pt⟩ := rfl

theorem exists_toLex (x : PVtx pres) :
    ∃ (j : Fin pres.r) (v : CPFVtx (pres.Q j).B), x = toLex (⟨j, v⟩ : Σ j, CPFVtx (pres.Q j).B) := by
  refine ⟨(ofLex x).1, (ofLex x).2, ?_⟩
  simp

theorem cpfVtx_ext {B' : Type} {v w : CPFVtx B'} (h1 : v.root = w.root) (h2 : v.pt = w.pt) : v = w := by
  cases v
  cases w
  simp only at h1 h2
  rw [h1, h2]

theorem mem_verts_cpfP (j : Fin pres.r) (v : CPFVtx (pres.Q j).B) :
    (toLex (⟨j, v⟩ : Σ j, CPFVtx (pres.Q j).B) : PVtx pres) ∈ verts (cpfP pres) ↔
      v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi) :=
  F18.mem_verts_joinF (fun j => cpf (pres.Q j).cs (pres.Q j).chi)
    (fun j => cpf_isComplex (pres.Q j).cs (pres.Q j).chi) j v

theorem mem_verts_cpf' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : CPFVtx B) :
    v ∈ verts (cpf cs χ) ↔
      v.root ∈ aPos cs ∧ ∃ u : W, v.pt = F16.CoxeterSystem.geometricRepresentation cs u (xv χ v.root) :=
  (F18.JoinApi.mem_verts_iff _ _).trans (singleton_mem_cpf cs χ v)

/-- Faces of `cpfP pres` by fibres: in every factor a face `(f, u)` of `cpf (Q j)`. -/
theorem mem_cpfP_iff (t : Finset (PVtx pres)) :
    t ∈ cpfP pres ↔ ∀ j : Fin pres.r, ∃ f ∈ gammaC (pres.Q j).chi, ∃ u : (pres.Q j).G,
      ∀ v : CPFVtx (pres.Q j).B, (toLex (⟨j, v⟩ : Σ j, CPFVtx (pres.Q j).B) : PVtx pres) ∈ t ↔
        ∃ a ∈ f, (⟨a, F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs u
          (xv (pres.Q j).chi a)⟩ : CPFVtx (pres.Q j).B) = v := by
  unfold cpfP
  rw [F18.mem_joinF_iff]
  constructor
  · intro H j
    obtain ⟨s, hs, hts⟩ := H j
    obtain ⟨f, hf, u, hfu⟩ := (F16.CpfApi.mem_cpf_iff _ _ s).1 hs
    exact ⟨f, hf, u, fun v => (hts v).trans (hfu v)⟩
  · intro H j
    obtain ⟨f, hf, u, hfu⟩ := H j
    refine ⟨f.image fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs u
      (xv (pres.Q j).chi a)⟩ : CPFVtx (pres.Q j).B), ?_, fun v => ?_⟩
    · exact (F16.CpfApi.mem_cpf_iff _ _ _).2 ⟨f, hf, u, fun v => Finset.mem_image⟩
    · rw [hfu v, Finset.mem_image]

/-- Equivariance: `ι (g . x) = (pelt g) . ι x`. -/
theorem equivar (h : PD cs χ pres) (g : ∀ j, (pres.Q j).G) :
    ∀ x ∈ verts (cpfP pres), iotaMap pres (pact pres g x) = act cs (pelt pres g) (iotaMap pres x) := by
  intro x _
  obtain ⟨j, v, rfl⟩ := exists_toLex x
  show (⟨Finsupp.mapDomain (pres.e j) v.root, Finsupp.mapDomain (pres.e j)
      (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs (g j) v.pt)⟩ : CPFVtx B) =
    ⟨Finsupp.mapDomain (pres.e j) v.root, F16.CoxeterSystem.geometricRepresentation cs (pelt pres g)
      (Finsupp.mapDomain (pres.e j) v.pt)⟩
  rw [pelt_act h g j]

section FiniteW

variable [Fintype B] [Finite W]

/-- THE KEY VERTEX EQUATION: for `u` acting on the blocks as the tuple `g`, the vertex `(j, v)` of `cpfP`
goes to the vertex `(E_j a', σ(u) x_{E_j a'})` of `cpf cs χ` iff `v = (a', σ_j(g j) x_{a'})`. -/
theorem iota_eq_iff (h : PD cs χ pres) {u : W} {g : ∀ j, (pres.Q j).G}
    (hu : ∀ (j : Fin pres.r) (v : (pres.Q j).B →₀ ℝ),
      F16.CoxeterSystem.geometricRepresentation cs u (Finsupp.mapDomain (pres.e j) v) =
        Finsupp.mapDomain (pres.e j) (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs (g j) v))
    (j : Fin pres.r) (v : CPFVtx (pres.Q j).B) (a' : (pres.Q j).B →₀ ℝ) :
    iotaMap pres (toLex (⟨j, v⟩ : Σ j, CPFVtx (pres.Q j).B)) =
        (⟨Finsupp.mapDomain (pres.e j) a',
          F16.CoxeterSystem.geometricRepresentation cs u (xv χ (Finsupp.mapDomain (pres.e j) a'))⟩ :
            CPFVtx B) ↔
      v = ⟨a', F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs (g j) (xv (pres.Q j).chi a')⟩ := by
  have hi := Finsupp.mapDomain_injective (M := ℝ) (h.e_inj j)
  obtain ⟨r, p⟩ := v
  rw [iotaMap_toLex, xv_block h, hu j, CPFVtx.mk.injEq, CPFVtx.mk.injEq]
  exact and_congr hi.eq_iff hi.eq_iff

/-- The vertex map is a bijection of the vertex sets. -/
theorem bijOn (h : PD cs χ pres) :
    Set.BijOn (iotaMap pres) ↑(verts (cpfP pres)) ↑(verts (cpf cs χ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, v, rfl⟩ := exists_toLex x
    rw [Finset.mem_coe, mem_verts_cpfP] at hx
    obtain ⟨hr, g0, hg0⟩ := (mem_verts_cpf' _ _ v).1 hx
    rw [Finset.mem_coe, iotaMap_toLex, mem_verts_cpf']
    refine ⟨aPos_mem_block h j hr, pres.iota j g0, ?_⟩
    show Finsupp.mapDomain (pres.e j) v.pt = _
    rw [xv_block h, act_block h, ← hg0]
  · intro x hx y hy hxy
    obtain ⟨j, v, rfl⟩ := exists_toLex x
    obtain ⟨k, w, rfl⟩ := exists_toLex y
    rw [Finset.mem_coe, mem_verts_cpfP] at hx
    obtain ⟨hr, -⟩ := (mem_verts_cpf' _ _ v).1 hx
    rw [iotaMap_toLex, iotaMap_toLex] at hxy
    obtain ⟨h1, h2⟩ := CPFVtx.mk.inj hxy
    obtain rfl : j = k := block_eq h hr h1
    have hi := Finsupp.mapDomain_injective (M := ℝ) (h.e_inj j)
    rw [cpfVtx_ext (hi h1) (hi h2)]
  · intro y hy
    obtain ⟨hr, u, hu⟩ := (mem_verts_cpf' _ _ y).1 (Finset.mem_coe.1 hy)
    obtain ⟨j, a', ha', hja⟩ := aPos_cover h hr
    obtain ⟨g, hg⟩ := tuple_exists h u
    refine ⟨toLex (⟨j, ⟨a', F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs (g j)
      (xv (pres.Q j).chi a')⟩⟩ : Σ j, CPFVtx (pres.Q j).B), ?_, ?_⟩
    · rw [Finset.mem_coe, mem_verts_cpfP, mem_verts_cpf']
      exact ⟨ha', g j, rfl⟩
    · rw [(iota_eq_iff h hg j _ a').2 rfl]
      apply cpfVtx_ext
      · exact hja
      · show _ = y.pt
        rw [hu, hja]

/-- Faces of `cpfP pres` are exactly the preimages of the faces of `cpf cs χ` (within the vertices). -/
theorem faces (h : PD cs χ pres) :
    ∀ t ⊆ verts (cpfP pres), t ∈ cpfP pres ↔ t.image (iotaMap pres) ∈ cpf cs χ := by
  intro t ht
  constructor
  · intro htf
    rw [mem_cpfP_iff] at htf
    choose F hF U hFU using htf
    have hu := pelt_act h U
    rw [F16.CpfApi.mem_cpf_iff]
    classical
    refine ⟨Finset.univ.biUnion fun j => (F j).image (Finsupp.mapDomain (pres.e j)), ?_, pelt pres U, ?_⟩
    · rw [F16.CpfApi.mem_gammaC_iff]
      constructor
      · intro a ha
        obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 ha
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hj
        exact aPos_mem_block h j (((F16.CpfApi.mem_gammaC_iff _ _).1 (hF j)).1 ha')
      · intro a ha b hb hab
        obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 ha
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hj
        obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hb
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hk
        by_cases hjk : j = k
        · subst hjk
          have hne : a' ≠ b' := fun e => hab (by rw [e])
          exact (compat_block h j a' b').2
            (((F16.CpfApi.mem_gammaC_iff _ _).1 (hF j)).2 a' ha' b' hb' hne)
        · exact compat_cross h hjk (((F16.CpfApi.mem_gammaC_iff _ _).1 (hF j)).1 ha') b'
    · intro y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨j, v, rfl⟩ := exists_toLex x
        obtain ⟨a', ha', hv⟩ := (hFU j v).1 hx
        refine ⟨Finsupp.mapDomain (pres.e j) a', ?_, ?_⟩
        · exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ ha'⟩
        · exact ((iota_eq_iff h hu j v a').2 hv.symm).symm
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 ha
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hj
        refine ⟨toLex (⟨j, ⟨a', F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs (U j)
          (xv (pres.Q j).chi a')⟩⟩ : Σ j, CPFVtx (pres.Q j).B), ?_, ?_⟩
        · exact (hFU j _).2 ⟨a', ha', rfl⟩
        · exact (iota_eq_iff h hu j _ a').2 rfl
  · intro himg
    rw [F16.CpfApi.mem_cpf_iff] at himg
    obtain ⟨f, hf, u, hfu⟩ := himg
    obtain ⟨g, hg⟩ := tuple_exists h u
    rw [mem_cpfP_iff]
    intro j
    classical
    refine ⟨(aPos (pres.Q j).cs).filter (fun a' => Finsupp.mapDomain (pres.e j) a' ∈ f), ?_, g j,
      fun v => ?_⟩
    · rw [F16.CpfApi.mem_gammaC_iff]
      refine ⟨Finset.filter_subset _ _, fun a' ha' b' hb' hab => ?_⟩
      obtain ⟨-, ha2⟩ := Finset.mem_filter.1 ha'
      obtain ⟨-, hb2⟩ := Finset.mem_filter.1 hb'
      have hne : Finsupp.mapDomain (pres.e j) a' ≠ Finsupp.mapDomain (pres.e j) b' :=
        fun e => hab (Finsupp.mapDomain_injective (h.e_inj j) e)
      exact (compat_block h j a' b').1 (((F16.CpfApi.mem_gammaC_iff _ _).1 hf).2 _ ha2 _ hb2 hne)
    · constructor
      · intro hv
        obtain ⟨hvr, -⟩ := (mem_verts_cpf' _ _ v).1 ((mem_verts_cpfP j v).1 (ht hv))
        have hm : iotaMap pres (toLex (⟨j, v⟩ : Σ j, CPFVtx (pres.Q j).B)) ∈ t.image (iotaMap pres) :=
          Finset.mem_image_of_mem _ hv
        obtain ⟨a, ha, hav⟩ := (hfu _).1 hm
        have hroot : a = Finsupp.mapDomain (pres.e j) v.root := congrArg CPFVtx.root hav
        refine ⟨v.root, Finset.mem_filter.2 ⟨hvr, hroot ▸ ha⟩, ?_⟩
        refine ((iota_eq_iff h hg j v v.root).1 ?_).symm
        rw [← hav, hroot]
      · rintro ⟨a', ha', hav⟩
        obtain ⟨-, ha2⟩ := Finset.mem_filter.1 ha'
        have hy : (⟨Finsupp.mapDomain (pres.e j) a', F16.CoxeterSystem.geometricRepresentation cs u
            (xv χ (Finsupp.mapDomain (pres.e j) a'))⟩ : CPFVtx B) ∈ t.image (iotaMap pres) :=
          (hfu _).2 ⟨Finsupp.mapDomain (pres.e j) a', ha2, rfl⟩
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hy
        obtain ⟨k, w, rfl⟩ := exists_toLex x
        obtain ⟨hwr, -⟩ := (mem_verts_cpf' _ _ w).1 ((mem_verts_cpfP k w).1 (ht hx))
        have hr : Finsupp.mapDomain (pres.e k) w.root = Finsupp.mapDomain (pres.e j) a' :=
          congrArg CPFVtx.root hxy
        obtain rfl : k = j := block_eq h hwr hr
        have hw := (iota_eq_iff h hg _ w a').1 hxy
        rw [← hav, ← hw]
        exact hx

end FiniteW

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem prod_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (pres : ParaPres B W)
    (hgen : ∀ j i, pres.iota j ((pres.Q j).cs.simple i) = cs.simple (pres.e j i))
    (hmat : ∀ j i i', (pres.Q j).M i i' = M (pres.e j i) (pres.e j i'))
    (hcol : ∀ j i, (pres.Q j).chi.colour i = χ.colour (pres.e j i))
    (hinj : Function.Injective (fun p : Σ j, (pres.Q j).B => pres.e p.1 p.2))
    (hcross : ∀ j j' i i', j ≠ j' → M (pres.e j i) (pres.e j' i') = 2)
    (hcov : ∀ b, ∃ j i, pres.e j i = b) :
    let ι : PVtx pres → CPFVtx B := fun x =>
      ⟨Finsupp.mapDomain (pres.e (ofLex x).1) (ofLex x).2.root,
        Finsupp.mapDomain (pres.e (ofLex x).1) (ofLex x).2.pt⟩
    Set.BijOn ι ↑(verts (cpfP pres)) ↑(verts (cpf cs χ)) ∧
      (∀ t ⊆ verts (cpfP pres), t ∈ cpfP pres ↔ t.image ι ∈ cpf cs χ) ∧
      ∀ (g : ∀ j, (pres.Q j).G), ∀ x ∈ verts (cpfP pres), ι (pact pres g x) = act cs (pelt pres g) (ι x) := by
  have hD : ProdApiAuxBlock.PD cs χ pres := ⟨hgen, hmat, hcol, hinj, hcross, hcov⟩
  exact ⟨bijOn hD, faces hD, fun g => equivar hD g⟩

end Exports

end ProdApi

end F49
