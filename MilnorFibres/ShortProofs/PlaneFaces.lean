/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.PlaneGraph

/-!
# Section 7.2: the faces of the plane graph

PRINTED TEXT (Section 7.2): "By the theorem of Schoenflies an embedded finite graph in the sphere is tame [Mohar and Thomassen 2001, Chapter~2]. So the complement of $\mathcal X$ has $D$ components, the \emph{faces}. Each face $F$ is an open disc, and there is a continuous map from the closed disc to $\overline F$ that is a homeomorphism from the interior to $F$ and maps the boundary circle to a closed walk $\partial F$ in $\mathcal X$."

HAND PROOF. `face_card`: let `K = K_per ∩ E` and let `U` be the open set of the `x ≠ 0` in `E` whose line does not meet `K`. The map `x ↦ ℂx` from `U` to the complement of `𝒳` is continuous, open and onto, and a component `C` of `U` contains `cx` with `x`, for each `c ≠ 0`. So the images of the components of `U` are connected, open and disjoint and cover the complement of `𝒳`: they are its components. There are `D` components of `U` (`Z3Planes.lem_onezero`).
`face_disc`: by `plane_graph` the set `𝒳` is a connected finite graph in the sphere `ℙ(E)`; apply the cited theorem to it.

FIDELITY. `PFace X` is the set of the components of the complement of `X`. `face_card` has no hypothesis on faces: the complement of `𝒳 = Lines (K_per ∩ E)` in `ℙ(E)` has exactly `D = mh + 2` components.
`DiscFace F a b` is the printed property of a face: a map `f` on the closed unit disc of `ℂ`, continuous, with image the closure of `F`, a homeomorphism from the open disc onto `F`, and the circle is cut into finitely many arcs, each of which runs once through one edge `b j` (in one of the two directions; `φ` is a continuous bijection of intervals), or, for a graph that is one point, stays at a vertex. This is a closed walk.
CITED THEOREM, as a named hypothesis: `SchoenfliesFaces V`, for a complex plane `V`: each face of each connected finite graph in the sphere `ℙ(V)` has this property (theorem of Schoenflies; Mohar and Thomassen, Graphs on Surfaces, 2001, Chapter 2). The paper cites the same theorem at this place. It is stated for all connected finite graphs, not for the graph of the paper. `face_disc` uses it; `face_card` and `plane_graph` do not. The number of the vertices and edges in `face_disc` is that of `plane_graph`, for the same graph structure.

Reader verdicts:
- `MilnorFibres.PlaneGraph.face_disc`: WEAKER, Section 7.2 Planes: "Each face F is an open disc ... maps the boundary circle to a closed walk": The conclusion matches, but it is conditional on the hypothesis SchoenfliesFaces, which is the whole statement on the disc and the closed walk for every connected finite graph; the paper cites the tameness and deduces this. Missing: that deduction.
- `MilnorFibres.PlaneGraph.face_card`: SAME, Section 7.2 Planes: "the complement of X has D components": Exactly mh+2 connected components for each H with dim E_H = 2 and m >= 2; no hypothesis on planar graphs; it holds for every homeomorphism with the listed properties.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.PlaneGraph
open Topology Set Metric
open scoped LinearAlgebra.Projectivization

/-- the faces of a set: the components of its complement -/
def PFace {T : Type} [TopologicalSpace T] (X : Set T) : Set (Set T) := {C | ∃ l ∈ Xᶜ, C = connectedComponentIn Xᶜ l}

/-- the face `F` of the graph with the vertices `a` and the edges `b` is an open disc, and its boundary is a closed walk -/
def DiscFace {T : Type} [TopologicalSpace T] (F : Set T) {v e : ℕ} (a : Fin v → T) (b : Fin e → ℝ → T) : Prop :=
  ∃ f : ℂ → T, ContinuousOn f (closedBall 0 1) ∧ f '' closedBall 0 1 = closure F ∧ f '' ball 0 1 = F ∧ IsEmbedding (fun z : ball (0 : ℂ) 1 => f z.1) ∧
    ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 2 * Real.pi ∧ ∀ k < n, t k < t (k + 1) ∧
      ((∃ (j : Fin e) (φ : ℝ → ℝ), ContinuousOn φ (Icc (t k) (t (k + 1))) ∧ BijOn φ (Icc (t k) (t (k + 1))) (Icc (-1) 1) ∧
          ∀ s ∈ Icc (t k) (t (k + 1)), f (Complex.exp ((s : ℂ) * Complex.I)) = b j (φ s)) ∨
        ∃ i : Fin v, ∀ s ∈ Icc (t k) (t (k + 1)), f (Complex.exp ((s : ℂ) * Complex.I)) = a i)

/-- **cited**: the faces of a connected finite graph in the sphere `ℙ(V)` are open discs with closed walks as boundaries (Schoenflies; Mohar and Thomassen, Graphs on Surfaces, 2001, Chapter 2) -/
def SchoenfliesFaces (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] : Prop :=
  Module.finrank ℂ V = 2 → ∀ (X : Set (ℙ ℂ V)) (v e : ℕ) (a : Fin v → ℙ ℂ V) (b : Fin e → ℝ → ℙ ℂ V), IsGr X a b → IsConnected X → ∀ F ∈ PFace X, DiscFace F a b

section Cone
open Fr1Pl Z3Planes
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem mk_mem {C : Set V} (hC : ∀ x ∈ C, ∀ c : ℂ, c ≠ 0 → c • x ∈ C) {x : V} (h : x ≠ 0) : Projectivization.mk ℂ x h ∈ Lines C ↔ x ∈ C := by
  constructor
  · rintro ⟨y, hy, hy0, e⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 e
    rw [← hc]
    exact hC y hy c fun h0 => h (by rw [← hc, h0, zero_smul])
  · intro hx; exact ⟨x, hx, h, rfl⟩

theorem mk_K {K : Set V} (K0 : ∀ x ∈ K, x ≠ 0) {x : V} (h : x ≠ 0) : Projectivization.mk ℂ x h ∈ (Lines K)ᶜ ↔ x ∈ Uc K := by
  have h1 : Projectivization.mk ℂ x h ∈ Lines K ↔ x ∈ CK K := by
    constructor
    · rintro ⟨y, hy, hy0, e⟩
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 e.symm
      exact ⟨c, fun h0 => hy0 (by rw [← hc, h0, zero_smul]), by rw [hc]; exact hy⟩
    · rintro ⟨c, hc, hx⟩
      exact ⟨_, hx, K0 _ hx, ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, rfl⟩).symm⟩
  rw [mem_compl_iff, h1]
  exact ⟨fun h2 => ⟨h, h2⟩, fun h2 => h2.2⟩

theorem lines_open {C : Set V} (hC : IsOpen C) : IsOpen (Lines C) := by
  have h1 : Lines C = Projectivization.mk' ℂ '' ((↑) ⁻¹' C : Set {v : V // v ≠ 0}) := by
    ext l; constructor
    · rintro ⟨x, hx, h, rfl⟩; exact ⟨⟨x, h⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, hx, x.2, rfl⟩
  rw [h1]
  exact Projectivization.isOpenMap_mk' _ (hC.preimage continuous_subtype_val)

theorem lines_conn {C : Set V} (hC : IsPreconnected C) (h0 : ∀ x ∈ C, x ≠ 0) : IsPreconnected (Lines C) := by
  haveI : PreconnectedSpace C := Subtype.preconnectedSpace hC
  have h1 : Lines C = range fun x : C => Projectivization.mk ℂ x.1 (h0 x.1 x.2) := by
    ext l; constructor
    · rintro ⟨x, hx, h, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, h0 x.1 x.2, rfl⟩
  rw [h1]
  exact isPreconnected_range (Projectivization.continuous_mk continuous_subtype_val fun x : C => h0 x.1 x.2)

theorem comp_lines {K : Set V} (K0 : ∀ x ∈ K, x ≠ 0) (oU : IsOpen (Uc K)) {x : V} (hx : x ∈ Uc K) :
    connectedComponentIn (Lines K)ᶜ (Projectivization.mk ℂ x hx.1) = Lines (connectedComponentIn (Uc K) x) := by
  have cU : connectedComponentIn (Uc K) x ⊆ Uc K := connectedComponentIn_subset _ _
  have cc : ∀ y ∈ connectedComponentIn (Uc K) x, ∀ c : ℂ, c ≠ 0 → c • y ∈ connectedComponentIn (Uc K) x := fun y hy c hc => comp_c hy hc
  have mx := mem_connectedComponentIn hx
  refine Subset.antisymm ?_ ?_
  · have o2 : IsOpen (Uc K \ connectedComponentIn (Uc K) x) := isOpen_iff_mem_nhds.2 fun y hy => by
      refine Filter.mem_of_superset (oU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy.1)) fun z hz => ⟨connectedComponentIn_subset _ _ hz, fun h => hy.2 ?_⟩
      rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hz]; exact mem_connectedComponentIn hy.1
    refine IsPreconnected.subset_left_of_subset_union (lines_open oU.connectedComponentIn) (lines_open o2) ?_ ?_ ?_ isPreconnected_connectedComponentIn
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨y, hy, h, rfl⟩ ⟨z, hz, hz0, e⟩
      refine hz.2 ((mk_mem cc hz0).1 ?_)
      rw [← e]; exact ⟨y, hy, h, rfl⟩
    · intro l hl
      have hl := connectedComponentIn_subset _ _ hl
      induction l using Projectivization.ind with
      | h y hy =>
        have h1 := (mk_K K0 hy).1 hl
        by_cases h2 : y ∈ connectedComponentIn (Uc K) x
        · exact Or.inl ⟨y, h2, hy, rfl⟩
        · exact Or.inr ⟨y, ⟨h1, h2⟩, hy, rfl⟩
    · exact ⟨_, mem_connectedComponentIn ((mk_K K0 hx.1).2 hx), x, mx, hx.1, rfl⟩
  · refine IsPreconnected.subset_connectedComponentIn (lines_conn isPreconnected_connectedComponentIn fun y hy => (cU hy).1) ⟨x, mx, hx.1, rfl⟩ ?_
    rintro _ ⟨y, hy, h, rfl⟩
    exact (mk_K K0 h).2 (cU hy)

/-- the components of the cone over the complement and the components of the complement -/
theorem face_bij {K : Set V} (K0 : ∀ x ∈ K, x ≠ 0) (oU : IsOpen (Uc K)) : Nat.card (PFace (Lines K)) = Nat.card (Face K) := by
  refine (Nat.card_congr (Equiv.ofBijective (fun F : Face K => (⟨Lines F.1, ?_⟩ : PFace (Lines K))) ⟨?_, ?_⟩)).symm
  · obtain ⟨x, hx, h⟩ := F.2
    exact ⟨_, (mk_K K0 hx.1).2 hx, by rw [h]; exact (comp_lines K0 oU hx).symm⟩
  · rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ h
    have h1 : Lines (connectedComponentIn (Uc K) x) = Lines (connectedComponentIn (Uc K) y) := congrArg Subtype.val h
    have h2 : Projectivization.mk ℂ x hx.1 ∈ Lines (connectedComponentIn (Uc K) y) := by rw [← h1]; exact ⟨x, mem_connectedComponentIn hx, hx.1, rfl⟩
    have h3 := (mk_mem (fun z hz c hc => comp_c hz hc) hx.1).1 h2
    exact Subtype.ext (connectedComponentIn_eq h3).symm
  · rintro ⟨_, l, hl, rfl⟩
    induction l using Projectivization.ind with
    | h x hx =>
      have h1 := (mk_K K0 hx).1 hl
      exact ⟨⟨_, x, h1, rfl⟩, Subtype.ext (comp_lines K0 oU h1).symm⟩

theorem form_ex (h2 : Module.finrank ℂ V = 2) {z : V} (hz : z ≠ 0) : ∃ l : V →ₗ[ℂ] ℂ, LinearMap.ker l = Submodule.span ℂ {z} := by
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℂ {z})
  rw [h2, finrank_span_singleton hz] at h1
  let e : (V ⧸ Submodule.span ℂ {z}) ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self]; omega)
  refine ⟨e.toLinearMap ∘ₗ Submodule.mkQ _, ?_⟩
  rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
end Cone

section Main
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Filter Fr1M Fr1Pl Fr1Pr Z3Planes
open scoped LinearAlgebra.Projectivization
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E}

/-- **the complement of the plane graph has `D` components** -/
theorem face_card (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) (H : Subgroup (GD χ m)) (hd : ds H = 2) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ') :
    Nat.card (PFace (Lines (Kp cs χ st m Φ' L H))) = m * χ.order + 2 := by
  classical
  obtain ⟨h2, -, -, -, -, ρ, hP⟩ := inst_all hI hm hL H hd hst hH
  rw [face_bij hP.K0 (Uc_open hP)]
  have h1 : ∀ F : Face (Kp cs χ st m Φ' L H), ∃ z, z ∈ F.1 ∧ z ≠ 0 := fun F => by
    obtain ⟨x, hx, h⟩ := F.2
    exact ⟨x, by rw [h]; exact mem_connectedComponentIn hx, hx.1⟩
  choose z hz hz0 using h1
  choose l hl using fun F => form_ex h2 (hz0 F)
  obtain ⟨_, h3, -⟩ := lem_onezero hI hm hL H hd hst hH z hz l hl
  rw [Nat.card_eq_fintype_card, h3]

/-- **the faces are open discs with closed walks as boundaries**, from the cited theorem -/
theorem face_disc {H : Subgroup (GD χ m)} (hS : SchoenfliesFaces (EH E H)) (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) (hd : ds H = 2) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ') :
    ∃ (v e : ℕ) (a : Fin v → ℙ ℂ (EH E H)) (b : Fin e → ℝ → ℙ ℂ (EH E H)), v + (m * χ.order + 2) = e + 2 ∧ IsGr (Lines (Kp cs χ st m Φ' L H)) a b ∧
      ∀ F ∈ PFace (Lines (Kp cs χ st m Φ' L H)), DiscFace F a b := by
  obtain ⟨h2, -⟩ := inst_all hI hm hL H hd hst hH
  obtain ⟨h1, v, e, hv, a, b, hg⟩ := plane_graph hI hm hL H hd hst hH
  exact ⟨v, e, a, b, hv, hg, hS h2 _ v e a b hg h1.isConnected⟩
end Main
end MilnorFibres.PlaneGraph
end
#print axioms MilnorFibres.PlaneGraph.face_card
#print axioms MilnorFibres.PlaneGraph.face_disc
