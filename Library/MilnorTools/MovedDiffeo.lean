/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.AllOfHol

@[expose] public section

/-!
# The complex structure on the tropical space of an exchange graph

HAND PROOF. `A` is an exchange graph with the matrix of a bipartite quiver at one vertex, `X` its tropical space, `𝒮 ⊆ X × X` the space with the charts `ϖ(σ, τ)`, and `S` the space of the pairs of functions on the labels of the clusters. There is a homeomorphism `T` between the functions on the labels and `X` that takes the coordinates at a cluster to the coordinates at a vertex. Everything is a translation by `T`.
(1) `good_of`: each vertex of `A` is a cluster with names for its labels, and each cluster is a vertex; the proof follows the flips from the first vertex.
(2) The maximal cones are the sets of the points with support in a cluster (`sig_eq`), and the cones of the fan are the sets `F_c` of the points with support in a set `F` that is contained in a cluster (`Sig_iff`). The open star of the cone of `F` is the set of the points whose support contains `F` (`star_iff`).
(3) `off_eq`, `glue_iff`: the class of a point modulo the span of the cone of `F` can be read at one vertex, in the coordinates outside `F`. By induction on flips at labels outside `F`: the mutation changes the coordinates outside `F` by a rule that uses only the coordinate of the flip. So the condition of an interior class is that the coordinates outside `F` are positive (`int_iff`).
(4) So `U(σ, τ)` is the domain of a flat chart of `S`, moved by `T × T` (`U_iff`). The linear map that extends the change of coordinates on a cone is the inverse of a matrix of `g`-vectors, and it is unique, because the cone spans the space (`mu_iff`). With this formula `ϖ(σ, τ)` is the flat chart (`f41`, `varpi_iff`; two maps that are continuous and agree on the parts of the domain are equal).
(5) `chart_iff`: the charts of `𝒮` are exactly the flat charts of `S`, moved by the homeomorphism. If a homeomorphism moves the charts of one atlas to the charts of the other, the changes of charts are the same maps; so the second space is also a complex manifold, and the homeomorphism is biholomorphic (`moved_trans`, `moved_mfd`, `moved_diffeo`).
(6) `unitProof_BRCHART`: (1) to (5) give the clauses on the cones, the maps `ϖ`, the atlas and the manifold. With the biholomorphic map from the orbit space of the regular points to `S` (an earlier theorem) this gives a biholomorphic map from the orbit space to `𝒮`. `unitProof_ADE` applies this to the exchange graph of a simply laced quiver.

FIDELITY. This is a support file. It states no printed result of the paper.  The definitions follow a paper of Bridgeland and Ruddat, and the comments give its sections and formulas. Their theorem on the space of stability conditions is only the named hypothesis `BridgelandRuddat94For`; it is not proved here.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

open Topology Filter

open scoped Manifold ContDiff

namespace BRCHART

open CLCHART (TropAtlas)

section Source

variable (A : TropAtlas)

/-- Formula (17): the maximal tropical cone `σ^a = φ(a)⁻¹(ℝ_(≥0)^(I(a)))`. -/
def sig (a : A.V) : Set A.X := {x | ∀ i, 0 ≤ x.1 a i}

/-- Formula (18): the set `τ(s) = φ(s)(τ) ⊆ ℝ^(I(s))`. -/
def inCh (s : A.V) (τ : Set A.X) : Set (A.I s → ℝ) := (fun x : A.X => x.1 s) '' τ

/-- `F` is a face of the convex cone `K` in a real vector space: `F = K ∩ {l = 0}` for a linear form `l` that is `≥ 0` on `K` (the definition of toric geometry, which the source uses). -/
def IsFace {E : Type} [AddCommGroup E] [Module ℝ E] (F K : Set E) : Prop := ∃ l : E →ₗ[ℝ] ℝ, (∀ v ∈ K, 0 ≤ l v) ∧ F = {v | v ∈ K ∧ l v = 0}

/-- Section 4.3: a subset `τ ⊆ σ` is a face of the maximal tropical cone `σ` if for some vertex `s` the set `τ(s)` is a face of the cone `σ(s)`. -/
def IsTFace (τ σ : Set A.X) : Prop := τ ⊆ σ ∧ ∃ s : A.V, IsFace (inCh A s τ) (inCh A s σ)

/-- Section 4.3: the tropical fan `Σ`, the set of the tropical cones; a tropical cone is a face of a maximal tropical cone. -/
def Sig : Set (Set A.X) := {τ | ∃ a : A.V, IsTFace A τ (sig A a)}

/-- Section 8.1: the relative interior `int(τ) = τ ∖ ⋃_(τ' ⊊ τ) τ'`, the union over the cones `τ' ∈ Σ`. -/
def rint (τ : Set A.X) : Set A.X := {x | x ∈ τ ∧ ∀ τ' ∈ Sig A, τ' ⊂ τ → x ∉ τ'}

/-- Section 8.1: the open star `star⁰(τ) = ⋃_(τ ⊆ τ') int(τ')`, the union over the cones `τ' ∈ Σ`. -/
def star0 (τ : Set A.X) : Set A.X := {x | ∃ τ' ∈ Sig A, τ ⊆ τ' ∧ x ∈ rint A τ'}

/-- Section 7.1: the subspace `⟨τ(s)⟩ ⊆ ℝ^(I(s))` spanned by `τ(s)`. -/
def spn (s : A.V) (τ : Set A.X) : Submodule ℝ (A.I s → ℝ) := Submodule.span ℝ (inCh A s τ)

/-- Section 7.1, diagrams (38), (39): the space `X/⟨τ⟩`, glued from the quotients `ℝ^(I(s)) / ⟨τ(s)⟩` for the vertices `s` with `τ ⊆ σ^s`. Two points of `X` have the same class if they have the same class in each of these quotients. -/
def glue (τ : Set A.X) : Setoid A.X where
  r x x' := ∀ s : A.V, τ ⊆ sig A s → x.1 s - x'.1 s ∈ spn A s τ
  iseqv := ⟨fun x s _ => by rw [sub_self]; exact Submodule.zero_mem _, fun h s hs => by rw [← neg_sub]; exact Submodule.neg_mem _ (h s hs),
    fun h h' s hs => by rw [← sub_add_sub_cancel]; exact Submodule.add_mem _ (h s hs) (h' s hs)⟩

/-- Diagram (39): the map `q_τ : X → X/⟨τ⟩`. The space `X/⟨τ⟩` has the quotient topology. -/
def qt (τ : Set A.X) : A.X → Quotient (glue A τ) := Quotient.mk (glue A τ)

/-- Section 8.1: `U(σ, τ) = {(x, y) : q_τ(x) ∈ int(q_τ(σ)) and y ∈ star⁰(τ)}`. -/
def U (σ τ : Set A.X) : Set (A.X × A.X) := {p | qt A τ p.1 ∈ interior (qt A τ '' σ) ∧ p.2 ∈ star0 A τ}

/-- Formula (40): `φ_S(a)(x, y) = φ(a)(x) + i φ(a)(y)`. -/
noncomputable def phS (a : A.V) (p : A.X × A.X) : A.I a → ℂ := fun i => (p.1.1 a i : ℂ) + (p.2.1 a i : ℂ) * Complex.I

/-- Formula (19), Section 5.1: `μ` is the linear map `μ_σ(s₁, s₂) : ℝ^(I(s₁)) → ℝ^(I(s₂))` that extends `φ(s₁, s₂) : σ(s₁) → σ(s₂)`. -/
def IsMu (σ : Set A.X) (s₁ s₂ : A.V) (μ : (A.I s₁ → ℝ) →ₗ[ℝ] (A.I s₂ → ℝ)) : Prop := ∀ w ∈ inCh A s₁ σ, μ w = A.φ s₁ s₂ w

/-- Formula (22): the map on complex vectors that `μ` induces, `μ(u + iv) = μ(u) + i μ(v)`. -/
noncomputable def muC {I J : Type} (μ : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (w : I → ℂ) : J → ℂ := fun j => (μ (fun i => (w i).re) j : ℂ) + (μ (fun i => (w i).im) j : ℂ) * Complex.I

/-- Lemma 8.3 and formula (41): `w` is the map `ϖ(σ, τ) : U(σ, τ) → ℂ^(I(s))` for `σ = σ^s`: continuous on `U(σ, τ)`, and for EACH vertex `a` with `τ ⊆ σ^a` it is `μ_σ(a, s) ∘ φ_S(a)` on `U(σ, τ) ∩ (X × σ^a)`. (The values of `w` outside `U(σ, τ)` have no meaning.) -/
def IsVarpi (s : A.V) (τ : Set A.X) (w : A.X × A.X → A.I s → ℂ) : Prop :=
  ContinuousOn w (U A (sig A s) τ) ∧ ∀ a : A.V, τ ⊆ sig A a → ∀ μ, IsMu A (sig A s) a s μ → ∀ p ∈ U A (sig A s) τ, p.2 ∈ sig A a → w p = muC μ (phS A a p)

/-- Section 8.3: `e` is a chart `ϖ(σ, τ)` on the subset `U(σ, τ)` of `𝒮`, for cones `τ ⊆ σ` in `Σ` with `σ = σ^s` maximal. The coordinates have the names `I(s)`; the bijection `o : B ≃ I(s)` numbers them, so that all charts go to one space `ℂ^B`. -/
def IsChart {B : Type} (e : OpenPartialHomeomorph A.S (B → ℂ)) : Prop :=
  ∃ (s : A.V) (τ : Set A.X) (o : B ≃ A.I s) (w : A.X × A.X → A.I s → ℂ), τ ∈ Sig A ∧ τ ⊆ sig A s ∧ IsVarpi A s τ w ∧
    e.source = {p | p.1 ∈ U A (sig A s) τ} ∧ ∀ p ∈ e.source, ∀ i, e p i = w p.1 (o i)

/-- The structure of a space with charts on `𝒮` whose atlas is the set of the charts of the source, Section 8.3 (with all numberings of the coordinates). -/
def IsAtlas {B : Type} (c : ChartedSpace (B → ℂ) A.S) : Prop := c.atlas = {e | IsChart A e}

end Source

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

def UNIT_BRCHART : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (A : TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (o₀ i) (o₀ j) = v0 χ i j) →
    ((∀ a s : A.V, ∃! μ, IsMu A (sig A s) a s μ) ∧
      (∀ τ ∈ Sig A, ∀ a : A.V, τ ⊆ sig A a → ∃ h : Quotient (glue A τ) ≃ₜ (A.I a → ℝ) ⧸ spn A a τ, ∀ x, h (qt A τ x) = (spn A a τ).mkQ (x.1 a)) ∧
      ∀ τ ∈ Sig A, ∀ s : A.V, τ ⊆ sig A s → IsOpen (U A (sig A s) τ) ∧ U A (sig A s) τ ⊆ A.S ∧
        (∃ w, IsVarpi A s τ w) ∧ ∀ w w', IsVarpi A s τ w → IsVarpi A s τ w' → Set.EqOn w w' (U A (sig A s) τ)) ∧
    (∀ p ∈ A.S, ∃ s, ∃ τ ∈ Sig A, τ ⊆ sig A s ∧ p ∈ U A (sig A s) τ) ∧
    (∀ τ ∈ Sig A, ∀ s : A.V, τ ⊆ sig A s → Nonempty (B ≃ A.I s) ∧ ∀ o : B ≃ A.I s, ∃ (e : OpenPartialHomeomorph A.S (B → ℂ)) (w : A.X × A.X → A.I s → ℂ),
      IsChart A e ∧ IsVarpi A s τ w ∧ e.source = {p | p.1 ∈ U A (sig A s) τ} ∧ ∀ p ∈ e.source, ∀ i, e p i = w p.1 (o i)) ∧
    (∃ c : ChartedSpace (B → ℂ) A.S, IsAtlas A c) ∧
    ∀ c : ChartedSpace (B → ℂ) A.S, IsAtlas A c →
      letI := c
      letI := CLMFD.sCharted χ hM
      IsManifold 𝓘(ℂ, B → ℂ) ω A.S ∧
      (∀ T : TT χ ≃ₜ A.X, JOIN68.IsTheta cs χ A s₀ o₀ T →
        (∃ Θ : CS χ ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ A.S, ∀ z, (Θ z).1 = (T z.1.1, T z.1.2)) ∧
        ∀ e : OpenPartialHomeomorph A.S (B → ℂ), IsChart A e ↔
          ∃ α : CLHALF.Idx χ, (∀ z : TT χ × TT χ, ∀ h : (T z.1, T z.2) ∈ A.S, (⟨_, h⟩ : A.S) ∈ e.source ↔ z ∈ Ut χ α) ∧ ∀ z ∈ Ut χ α, ∀ h : (T z.1, T z.2) ∈ A.S, e ⟨_, h⟩ = wm χ α z) ∧
      Nonempty (Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ A.S)

/-- **The quivers of the source.** `W` simply laced, `Q` any orientation of its diagram, `A` any exchange graph with the matrix `VIII10C.quivM` of `Q` (arrows `i → j` minus arrows `j → i`) at some vertex: `𝒮`, with the atlas of the source, is biholomorphic to `V_ℂ^reg / W`. -/
def UNIT_ADE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) →
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M → ∀ (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀), (∀ i j, A.v s₀ (e i) (e j) = VIII10C.quivM B i j) →
      (∃ c : ChartedSpace (B → ℂ) A.S, IsAtlas A c) ∧ ∀ c : ChartedSpace (B → ℂ) A.S, IsAtlas A c →
        letI := c
        IsManifold 𝓘(ℂ, B → ℂ) ω A.S ∧ Nonempty (Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ A.S)

/-- **The named hypothesis**, the conclusion of Bridgeland and Ruddat, Theorem 9.4, for a complex manifold `X`: `X` and `𝒮` (with the atlas of the source) are isomorphic complex manifolds. Their theorem says this for `X = Stab(D)/Br(D)`, `D` the CY3 category of an exchange graph of finite type.
Here `X` is any space with charts, in any universe. `UNIT_STAB` takes `X = Stab(D)/Br(D)`. -/
def BridgelandRuddat94For.{u, v, w} {B : Type} [Fintype B] (A : TropAtlas) (c : ChartedSpace (B → ℂ) A.S) {E : Type u} {H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H] (J : ModelWithCorners ℂ E H)
    (X : Type w) [TopologicalSpace X] [ChartedSpace H X] : Prop :=
  letI := c
  Nonempty (X ≃ₘ^ω⟮J, 𝓘(ℂ, B → ℂ)⟯ A.S)

end BRCHART

end

section

open Topology Filter

namespace BRCHART

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FANCHAR (Lists mem_ap)

/-- a point of `X` is known from its coordinates at one vertex -/
theorem X_ext {A : TropAtlas} (t : A.V) {x x' : A.X} (h : x.1 t = x'.1 t) : x = x' := Subtype.ext (funext fun s => by rw [x.2 t s, x'.2 t s, h])

section P1

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

variable {A : TropAtlas} (T : TT χ ≃ₜ A.X)

/-- at the vertex `s`, with the numbering `o`, the chart is `q_c` -/
def Vx (s : A.V) (o : B ≃ A.I s) (c : B → B →₀ ℝ) : Prop := Lists χ c ∧ ∀ (φ : TT χ) (i : B), (T φ).1 s (o i) = q χ c φ.1 i

/-- the vertices of `A` are the clusters -/
structure Good : Prop where
  num : ∀ s : A.V, Nonempty (B ≃ A.I s)
  list : ∀ (s : A.V) (o : B ≃ A.I s), ∃ c, Vx cs χ T s o c
  vert : ∀ c, Lists χ c → ∃ (s : A.V) (o : B ≃ A.I s), Vx cs χ T s o c

theorem good_of (hM : IsIrreducible M) {s₀ : A.V} {o₀ : B ≃ A.I s₀} (he : ∀ i j, A.v s₀ (o₀ i) (o₀ j) = v0 χ i j) (hT : JOIN68.IsTheta cs χ A s₀ o₀ T) : Good cs χ T := by
  have key : ∀ s : A.V, ∃ (p : B ≃ A.I s) (a : B → B →₀ ℝ), Vx cs χ T s p a := fun s => by
    obtain ⟨v, f, p, hr, -, h2⟩ := vertex_reach A o₀ he s
    obtain ⟨a, ha, -, h3⟩ := reach_list cs χ hM hr
    refine ⟨p, a, ha, fun φ i => ?_⟩
    obtain ⟨d, hd, h1⟩ := TT_list cs χ φ.2
    have h4 : (fun i => (T φ).1 s₀ (o₀ i)) = q χ O φ.1 := funext fun i => hT _ ((isG_GG cs χ hM (lists_O cs χ)).2 rfl) φ i
    have h5 := congrFun (h3 _ (trop_ofF cs χ hd h1)) i
    rw [Q_ofF, Q_ofF] at h5
    rw [(T φ).2 s₀ s, h2, h4]
    exact h5
  refine ⟨fun s => ⟨(key s).choose⟩, fun s o => ?_, fun c hc => ?_⟩
  · obtain ⟨p, a, ha, h⟩ := key s
    refine ⟨a ∘ (o.trans p.symm), lists_perm cs χ ha _, fun φ i => ?_⟩
    rw [q_perm cs χ hM ha, ← h]; simp
  · obtain ⟨v, f, p, hr, hf⟩ := list_reach cs χ hM hc
    obtain ⟨t, f', -, h2⟩ := reach_vertex A o₀ he hr
    refine ⟨t, p.trans f', hc, fun φ i => ?_⟩
    obtain ⟨d, hd, h1⟩ := TT_list cs χ φ.2
    have h3 := hf _ (trop_ofF cs χ hd h1) i
    rw [Q_ofF, Q_ofF] at h3
    have h4 : (fun i => (T φ).1 s₀ (o₀ i)) = q χ O φ.1 := funext fun i => hT _ ((isG_GG cs χ hM (lists_O cs χ)).2 rfl) φ i
    rw [(T φ).2 s₀ t]
    show A.φ s₀ t _ (f' (p i)) = _
    rw [h2, h4]
    exact h3.symm

variable {T} (hM : IsIrreducible M)

/-- the set of the points with support in `F` -/
def Fc (T : TT χ ≃ₜ A.X) (F : Finset (B →₀ ℝ)) : Set A.X := {x | ∀ b : Lbl cs, (T.symm x).1 b ≠ 0 → b.1 ∈ F}

theorem mem_Fc {F : Finset (B →₀ ℝ)} {φ : TT χ} : T φ ∈ Fc cs χ T F ↔ ∀ b : Lbl cs, φ.1 b ≠ 0 → b.1 ∈ F := by
  unfold Fc; show (∀ b : Lbl cs, (T.symm (T φ)).1 b ≠ 0 → b.1 ∈ F) ↔ _; rw [T.symm_apply_apply]

theorem Fc_mono {F F' : Finset (B →₀ ℝ)} (h : F ⊆ F') : Fc cs χ T F ⊆ Fc cs χ T F' := fun _ hx b hb => h (hx b hb)

theorem Fc_sub {F F' : Finset (B →₀ ℝ)} (hF : ∀ y ∈ F, y ∈ aPos cs) (h : Fc cs χ T F ⊆ Fc cs χ T F') : F ⊆ F' := fun y hy => by
  have h1 : T ⟨Pi.single ⟨y, hF y hy⟩ 1, single_TT cs χ _⟩ ∈ Fc cs χ T F := (mem_Fc cs χ).2 fun b hb => by
    by_contra h2
    exact hb (Pi.single_eq_of_ne (fun h3 => h2 (by rw [h3]; exact hy)) _)
  have h4 : (Pi.single (⟨y, hF y hy⟩ : Lbl cs) (1 : ℝ) : Lbl cs → ℝ) ⟨y, hF y hy⟩ = 1 := Pi.single_eq_same _ _
  exact (mem_Fc cs χ).1 (h h1) ⟨y, hF y hy⟩ fun h0 => one_ne_zero (α := ℝ) (h4.symm.trans h0)

theorem has_pos {d : B → B →₀ ℝ} (hd : Lists χ d) {F : Finset (B →₀ ℝ)} (h : Has d F) : ∀ y ∈ F, y ∈ aPos cs := fun y hy => by
  obtain ⟨j, rfl⟩ := h y hy
  exact mem_ap cs χ hd j

include hM in
theorem mem_sig {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) {φ : TT χ} : T φ ∈ sig A s ↔ φ.1 ∈ TTD χ c := by
  constructor
  · intro h1; exact cone_of_nonneg cs χ hM h.1 fun i => by rw [← h.2]; exact h1 _
  · intro h1 i
    obtain ⟨j, rfl⟩ := o.surjective i
    rw [h.2, q_own cs χ hM h.1 h1]
    exact φ.2.1 _

include hM in
theorem sig_eq {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) : sig A s = Fc cs χ T (Finset.univ.image c) := by
  ext x; obtain ⟨φ, rfl⟩ := T.surjective x
  rw [mem_sig cs χ hM h, mem_Fc]
  constructor
  · intro h1 b hb; obtain ⟨j, hj⟩ := h1.2 b hb; exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩
  · intro h1; exact ⟨φ.2, fun b hb => by obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (h1 b hb); exact ⟨j, hj⟩⟩

include hM in
theorem Fc_sig {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) {F : Finset (B →₀ ℝ)} (hF : ∀ y ∈ F, y ∈ aPos cs) : Fc cs χ T F ⊆ sig A s ↔ Has c F := by
  rw [sig_eq cs χ hM h]
  constructor
  · intro h1 y hy; obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Fc_sub cs χ hF h1 hy); exact ⟨j, hj⟩
  · intro h1; exact Fc_mono cs χ fun y hy => by obtain ⟨j, hj⟩ := h1 y hy; exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩

/-- the point of one label -/
noncomputable def sg {c : B → B →₀ ℝ} (hc : Lists χ c) (i : B) : TT χ := ⟨Pi.single (lab hc i) 1, single_TT cs χ _⟩

theorem sg_TTD {c : B → B →₀ ℝ} (hc : Lists χ c) (i : B) : (sg cs χ hc i).1 ∈ TTD χ c := ⟨(sg cs χ hc i).2, fun b hb => ⟨i, by
  by_contra h
  exact hb (Pi.single_eq_of_ne (fun h1 => h (by rw [h1]; rfl)) _)⟩⟩

theorem sg_lab {c : B → B →₀ ℝ} (hc : Lists χ c) (i j : B) : (sg cs χ hc i).1 (lab hc j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl]; exact Pi.single_eq_same _ _
  · rw [ite_eq_right h]; exact Pi.single_eq_of_ne (fun h1 => h (lab_inj cs χ hc h1).symm) _

include hM in
/-- the coordinates at the vertex `t` on the cone of the cluster `c` -/
theorem at_t {t : A.V} {o : B ≃ A.I t} {d : B → B →₀ ℝ} (h : Vx cs χ T t o d) {c : B → B →₀ ℝ} (hc : Lists χ c) {φ : TT χ} (hφ : φ.1 ∈ TTD χ c) :
    (T φ).1 t = fun j => (Gm cs χ d c).mulVec (fun i => φ.1 (lab hc i)) (o.symm j) := funext fun j => by
  obtain ⟨i, rfl⟩ := o.surjective j
  rw [h.2, o.symm_apply_apply, q_TTD cs χ hc hφ.2 χ d]

include hM in
theorem Sig_iff (hG : Good cs χ T) (τ : Set A.X) : τ ∈ Sig A ↔ ∃ (F : Finset (B →₀ ℝ)) (d : B → B →₀ ℝ), Lists χ d ∧ Has d F ∧ τ = Fc cs χ T F := by
  constructor
  · rintro ⟨a, h0, t, l, h1, h2⟩
    obtain ⟨oa⟩ := hG.num a
    obtain ⟨ot⟩ := hG.num t
    obtain ⟨c, hc⟩ := hG.list a oa
    obtain ⟨d, hd⟩ := hG.list t ot
    let L : (B → ℝ) →ₗ[ℝ] ℝ := l ∘ₗ (LinearMap.funLeft ℝ ℝ ot.symm) ∘ₗ (Gm cs χ d c).mulVecLin
    have hL : ∀ φ : TT χ, φ.1 ∈ TTD χ c → l ((T φ).1 t) = ∑ i, φ.1 (lab hc.1 i) * L (fun j => if i = j then 1 else 0) := fun φ hφ => by
      have e : l ((T φ).1 t) = L (fun i => φ.1 (lab hc.1 i)) := by rw [at_t cs χ hM hd hc.1 hφ]; rfl
      rw [e, LinearMap.pi_apply_eq_sum_univ L]; rfl
    have hpos : ∀ i, 0 ≤ L (fun j => if i = j then 1 else 0) := fun i => by
      have h3 := h1 _ ⟨T (sg cs χ hc.1 i), (mem_sig cs χ hM hc).2 (sg_TTD cs χ hc.1 i), rfl⟩
      have h4 := hL _ (sg_TTD cs χ hc.1 i)
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [sg_lab, ite_eq_right hj.symm, zero_mul]) fun h => absurd (Finset.mem_univ _) h, sg_lab, ite_eq_left rfl, one_mul] at h4
      rw [← h4]; exact h3
    refine ⟨(Finset.univ.filter fun i => L (fun j => if i = j then 1 else 0) = 0).image c, c, hc.1, fun y hy => ?_, ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hy; exact ⟨i, hi⟩
    · ext x; obtain ⟨φ, rfl⟩ := T.surjective x
      rw [mem_Fc]
      constructor
      · intro hx b hb
        have h3 := (mem_sig cs χ hM hc).1 (h0 hx)
        have h4 : (T φ).1 t ∈ inCh A t τ := ⟨_, hx, rfl⟩
        rw [h2] at h4
        have h5 := hL φ h3
        rw [h4.2] at h5
        obtain ⟨j, hj⟩ := h3.2 b hb
        have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (φ.2.1 (lab hc.1 i)) (hpos i)).1 h5.symm j (Finset.mem_univ j)
        have h7 : φ.1 (lab hc.1 j) ≠ 0 := by rwa [show lab hc.1 j = b from Subtype.ext hj]
        exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, (mul_eq_zero.1 h6).resolve_left h7⟩, hj⟩
      · intro hx
        have h3 : φ.1 ∈ TTD χ c := ⟨φ.2, fun b hb => by obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hx b hb); exact ⟨j, hj⟩⟩
        have h4 : (T φ).1 t ∈ inCh A t τ := by
          rw [h2]
          refine ⟨⟨_, (mem_sig cs χ hM hc).2 h3, rfl⟩, ?_⟩
          show l ((T φ).1 t) = 0
          rw [hL φ h3]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases h5 : φ.1 (lab hc.1 i) = 0
          · rw [h5, zero_mul]
          · obtain ⟨j, hj, h6⟩ := Finset.mem_image.1 (hx _ h5)
            obtain rfl : j = i := hc.1.1 h6
            rw [(Finset.mem_filter.1 hj).2, mul_zero]
        obtain ⟨x', hx', h5⟩ := h4
        rwa [← X_ext t h5]
  · rintro ⟨F, d, hd, hF, rfl⟩
    obtain ⟨a, o, ha⟩ := hG.vert d hd
    have hs := (Fc_sig cs χ hM ha (has_pos cs χ hd hF)).2 hF
    let l : (A.I a → ℝ) →ₗ[ℝ] ℝ := ∑ j ∈ Finset.univ.filter (fun j => d j ∉ F), LinearMap.proj (o j)
    have hl : ∀ φ : TT χ, φ.1 ∈ TTD χ d → l ((T φ).1 a) = ∑ j ∈ Finset.univ.filter (fun j => d j ∉ F), φ.1 (lab hd j) := fun φ hφ => by
      show (∑ j ∈ Finset.univ.filter (fun j => d j ∉ F), LinearMap.proj (o j) : (A.I a → ℝ) →ₗ[ℝ] ℝ) ((T φ).1 a) = _
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      show (T φ).1 a (o j) = _
      rw [ha.2, q_own cs χ hM hd hφ]
    refine ⟨a, hs, a, l, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨φ, rfl⟩ := T.surjective x
      show 0 ≤ l ((T φ).1 a)
      rw [hl φ ((mem_sig cs χ hM ha).1 hx)]
      exact Finset.sum_nonneg fun j _ => φ.2.1 _
    · ext v
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨φ, rfl⟩ := T.surjective x
        refine ⟨⟨_, hs hx, rfl⟩, ?_⟩
        show l ((T φ).1 a) = 0
        rw [hl φ ((mem_sig cs χ hM ha).1 (hs hx))]
        refine Finset.sum_eq_zero fun j hj => ?_
        by_contra h
        exact (Finset.mem_filter.1 hj).2 ((mem_Fc cs χ).1 hx _ h)
      · rintro ⟨⟨x, hx, rfl⟩, h⟩
        obtain ⟨φ, rfl⟩ := T.surjective x
        have h3 := (mem_sig cs χ hM ha).1 hx
        have h4 : l ((T φ).1 a) = 0 := h
        rw [hl φ h3] at h4
        refine ⟨_, (mem_Fc cs χ).2 fun b hb => ?_, rfl⟩
        obtain ⟨j, hj⟩ := h3.2 b hb
        by_contra h5
        have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => φ.2.1 (lab hd j)).1 h4 j (Finset.mem_filter.2 ⟨Finset.mem_univ j, by rw [hj]; exact h5⟩)
        exact hb (by rwa [show lab hd j = b from Subtype.ext hj] at h6)

include hM in
/-- the open star of the cone of `F`: the points whose support contains `F` -/
theorem star_iff (hG : Good cs χ T) {F : Finset (B →₀ ℝ)} {d : B → B →₀ ℝ} (hd : Lists χ d) (hF : Has d F) {φ : TT χ} : T φ ∈ star0 A (Fc cs χ T F) ↔ ∀ b : Lbl cs, b.1 ∈ F → φ.1 b ≠ 0 := by
  obtain ⟨e, he, hφe⟩ := TT_list cs χ φ.2
  have hs : Has e (supp cs φ.1) := has_supp cs hφe.2
  have hS : Fc cs χ T (supp cs φ.1) ∈ Sig A := (Sig_iff cs χ hM hG _).2 ⟨_, e, he, hs, rfl⟩
  have hin : T φ ∈ Fc cs χ T (supp cs φ.1) := (mem_Fc cs χ).2 fun b hb => (mem_supp cs).2 ⟨b, hb, rfl⟩
  constructor
  · rintro ⟨τ', hτ', h1, h2, h3⟩ b hb h0
    obtain ⟨F', d', hd', hF', rfl⟩ := (Sig_iff cs χ hM hG _).1 hτ'
    have h4 : supp cs φ.1 ⊆ F' := fun y hy => by obtain ⟨b', hb', rfl⟩ := (mem_supp cs).1 hy; exact (mem_Fc cs χ).1 h2 b' hb'
    refine h3 _ hS ⟨Fc_mono cs χ h4, fun h5 => ?_⟩ hin
    have h6 := Fc_sub cs χ (has_pos cs χ hd' hF') h5 (Fc_sub cs χ (has_pos cs χ hd hF) h1 hb)
    obtain ⟨b', hb', h7⟩ := (mem_supp cs).1 h6
    exact hb' (by rwa [Subtype.ext h7])
  · intro h
    refine ⟨_, hS, Fc_mono cs χ fun y hy => (mem_supp cs).2 ⟨⟨y, has_pos cs χ hd hF y hy⟩, h _ hy, rfl⟩, hin, fun τ'' h1 h2 h3 => ?_⟩
    obtain ⟨F'', d'', hd'', hF'', rfl⟩ := (Sig_iff cs χ hM hG _).1 h1
    exact h2.2 (Fc_mono cs χ fun y hy => by obtain ⟨b', hb', rfl⟩ := (mem_supp cs).1 hy; exact (mem_Fc cs χ).1 h3 b' hb')

end P1

end BRCHART

end

section

open Topology Filter

namespace BRCHART

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FANCHAR (Lists mem_ap)

section P2

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

variable {A : TropAtlas} {T : TT χ ≃ₜ A.X} (hM : IsIrreducible M)

include hM in
/-- the span of the face of `F` at the vertex of the cluster `d` -/
theorem mem_spn {a : A.V} {o : B ≃ A.I a} {d : B → B →₀ ℝ} (h : Vx cs χ T a o d) {F : Finset (B →₀ ℝ)} (hF : Has d F) {v : A.I a → ℝ} :
    v ∈ spn A a (Fc cs χ T F) ↔ ∀ i, d i ∉ F → v (o i) = 0 := by
  have hs := (Fc_sig cs χ hM h (has_pos cs χ h.1 hF)).2 hF
  constructor
  · intro hv i hi
    refine Submodule.span_induction (p := fun v _ => v (o i) = 0) ?_ rfl (fun x y _ _ hx hy => ?_) (fun c x _ hx => ?_) hv
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨φ, rfl⟩ := T.surjective x
      show (T φ).1 a (o i) = 0
      rw [h.2, q_own cs χ hM h.1 ((mem_sig cs χ hM h).1 (hs hx))]
      by_contra h0
      exact hi ((mem_Fc cs χ).1 hx _ h0)
    · show x (o i) + y (o i) = 0; rw [hx, hy, add_zero]
    · show c * x (o i) = 0; rw [hx, mul_zero]
  · intro hv
    have e : v = ∑ i, v (o i) • (T (sg cs χ h.1 i)).1 a := by
      funext j; obtain ⟨j, rfl⟩ := o.surjective j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · show _ = v (o j) * _
        rw [h.2, q_own cs χ hM h.1 (sg_TTD cs χ h.1 j)]
        show _ = v (o j) * (sg cs χ h.1 j).1 (lab h.1 j)
        rw [sg_lab, ite_eq_left rfl, mul_one]
      · intro i _ hi
        show v (o i) * _ = 0
        rw [h.2, q_own cs χ hM h.1 (sg_TTD cs χ h.1 i)]
        show v (o i) * (sg cs χ h.1 i).1 (lab h.1 j) = 0
        rw [sg_lab, ite_eq_right hi, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : d i ∈ F
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (mem_Fc cs χ).2 fun b hb => ?_, rfl⟩)
      have h1 : b = lab h.1 i := by by_contra h2; exact hb (Pi.single_eq_of_ne h2 _)
      rw [h1]; exact hi
    · rw [hv i hi, zero_smul]; exact Submodule.zero_mem _

include hM in
/-- Lemma 7.1 of the source, in the labels: if two points have equal coordinates outside `F` at one cluster that contains `F`, then so at each other such cluster -/
theorem off_eq {F : Finset (B →₀ ℝ)} {φ φ' : TT χ} {c : B → B →₀ ℝ} (hc : Lists χ c) (hF : Has c F) (h : ∀ i, c i ∉ F → q χ c φ.1 i = q χ c φ'.1 i) {d : B → B →₀ ℝ} (hd : Lists χ d) (hF' : Has d F) :
    ∀ i, d i ∉ F → q χ d φ.1 i = q χ d φ'.1 i := by
  refine star_ind cs χ hM (τ := F) (fun a => ∀ i, a i ∉ F → q χ a φ.1 i = q χ a φ'.1 i) (fun a e ha h i hi => ?_) (fun a a' k hf hk hk' hat hat' h1 i hi => ?_) hc hF h hd hF'
  · rw [q_perm cs χ hM ha, q_perm cs χ hM ha]; exact h _ hi
  · obtain ⟨m1, m2⟩ := mutq cs χ hM hf φ.2
    obtain ⟨n1, n2⟩ := mutq cs χ hM hf φ'.2
    have hk0 : qC (GG cs χ a) φ.1 k = qC (GG cs χ a) φ'.1 k := h1 k hk
    show qC (GG cs χ a') φ.1 i = qC (GG cs χ a') φ'.1 i
    by_cases hik : i = k
    · subst hik; rw [m1, n1, hk0]
    · have hi' : qC (GG cs χ a) φ.1 i = qC (GG cs χ a) φ'.1 i := h1 i (by rw [← hf.2.2.1 i hik]; exact hi)
      rcases le_total 0 (qC (GG cs χ a) φ.1 k) with h0 | h0
      · rw [(m2 i hik).1 h0, (n2 i hik).1 (hk0 ▸ h0), hi', hk0]
      · rw [(m2 i hik).2 h0, (n2 i hik).2 (hk0 ▸ h0), hi', hk0]

include hM in
/-- the classes of `X/⟨τ⟩` are read at ONE vertex -/
theorem glue_iff (hG : Good cs χ T) {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) {F : Finset (B →₀ ℝ)} (hF : Has c F) (φ φ' : TT χ) :
    qt A (Fc cs χ T F) (T φ) = qt A (Fc cs χ T F) (T φ') ↔ ∀ i, c i ∉ F → q χ c φ.1 i = q χ c φ'.1 i := by
  have hp := has_pos cs χ h.1 hF
  have h0 : qt A (Fc cs χ T F) (T φ) = qt A (Fc cs χ T F) (T φ') ↔ ∀ s : A.V, Fc cs χ T F ⊆ sig A s → (T φ).1 s - (T φ').1 s ∈ spn A s (Fc cs χ T F) := Quotient.eq (r := glue A (Fc cs χ T F))
  rw [h0]
  constructor
  · intro h1 i hi
    have h2 := (mem_spn cs χ hM h hF).1 (h1 s ((Fc_sig cs χ hM h hp).2 hF)) i hi
    rw [← h.2, ← h.2]; exact sub_eq_zero.1 h2
  · intro h1 a ha
    obtain ⟨oa⟩ := hG.num a
    obtain ⟨d, hd⟩ := hG.list a oa
    have hFd := (Fc_sig cs χ hM hd hp).1 ha
    refine (mem_spn cs χ hM hd hFd).2 fun i hi => ?_
    show (T φ).1 a (oa i) - (T φ').1 a (oa i) = 0
    rw [hd.2, hd.2, off_eq cs χ hM h.1 hF h1 hd.1 hFd i hi, sub_self]

include hM in
/-- the point with given coordinates at `c` -/
theorem pt_ex {c : B → B →₀ ℝ} (hc : Lists χ c) (y : B → ℝ) : ∃ φ : TT χ, q χ c φ.1 = y := (homeo cs χ hM hc).surjective y

include hM in
/-- the condition `q_τ(x) ∈ int(q_τ(σ))` in coordinates -/
theorem int_iff (hG : Good cs χ T) {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) {F : Finset (B →₀ ℝ)} (hF : Has c F) (φ : TT χ) :
    qt A (Fc cs χ T F) (T φ) ∈ interior (qt A (Fc cs χ T F) '' sig A s) ↔ ∀ i, c i ∉ F → 0 < q χ c φ.1 i := by
  let Z : Set A.X := {x | ∀ i, c i ∉ F → 0 < x.1 s (o i)}
  have hco : ∀ i, Continuous fun x : A.X => x.1 s (o i) := fun i => (continuous_apply _).comp ((continuous_apply s).comp continuous_subtype_val)
  have hZ : IsOpen Z := by
    have : Z = ⋂ i ∈ Finset.univ.filter (fun i => c i ∉ F), {x : A.X | 0 < x.1 s (o i)} := by ext x; simp [Z]
    rw [this]
    exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (hco i)
  have hcq : Continuous (qt A (Fc cs χ T F)) := continuous_quotient_mk'
  constructor
  · intro h1 i hi
    have h2 : IsOpen (qt A (Fc cs χ T F) ⁻¹' interior (qt A (Fc cs χ T F) '' sig A s)) := isOpen_interior.preimage hcq
    have h3 : ∀ ψ : TT χ, qt A (Fc cs χ T F) (T ψ) ∈ interior (qt A (Fc cs χ T F) '' sig A s) → 0 ≤ q χ c ψ.1 i := fun ψ hψ => by
      obtain ⟨x, hx, h4⟩ := interior_subset hψ
      obtain ⟨ψ', rfl⟩ := T.surjective x
      rw [← (glue_iff cs χ hM hG h hF ψ' ψ).1 h4 i hi, ← h.2]; exact hx _
    have hhom := (homeo cs χ hM h.1)
    let e := hhom.homeomorph
    let γ : ℝ → TT χ := fun t => e.symm (q χ c φ.1 - t • (Pi.single i 1 : B → ℝ))
    have hγ : Continuous γ := e.symm.continuous.comp (by fun_prop)
    have hγq : ∀ t, q χ c (γ t).1 = q χ c φ.1 - t • (Pi.single i 1 : B → ℝ) := fun t => e.apply_symm_apply _
    have hγ0 : γ 0 = φ := e.injective (by show q χ c (γ 0).1 = q χ c φ.1; rw [hγq, zero_smul, sub_zero])
    have h5 : ∀ᶠ t in 𝓝 (0 : ℝ), T (γ t) ∈ qt A (Fc cs χ T F) ⁻¹' interior (qt A (Fc cs χ T F) '' sig A s) :=
      (T.continuous.comp hγ).continuousAt.eventually (h2.mem_nhds (Set.mem_preimage.2 (by show qt A (Fc cs χ T F) (T (γ 0)) ∈ interior (qt A (Fc cs χ T F) '' sig A s); rw [hγ0]; exact h1)))
    obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.1 h5
    have h7 := h3 _ (h6 (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith))
    rw [hγq] at h7
    have h8 : (q χ c φ.1 - (ε / 2) • (Pi.single i 1 : B → ℝ)) i = q χ c φ.1 i - ε / 2 := by simp
    rw [h8] at h7; linarith
  · intro h1
    refine mem_interior.2 ⟨qt A (Fc cs χ T F) '' Z, ?_, ?_, ⟨T φ, fun i hi => by rw [h.2]; exact h1 i hi, rfl⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨ψ, rfl⟩ := T.surjective x
      obtain ⟨ψ', hψ'⟩ := pt_ex cs χ hM h.1 fun i => max 0 (q χ c ψ.1 i)
      refine ⟨T ψ', fun j => ?_, (glue_iff cs χ hM hG h hF ψ' ψ).2 fun i hi => ?_⟩
      · obtain ⟨i, rfl⟩ := o.surjective j
        rw [h.2, hψ']; exact le_max_left _ _
      · rw [hψ']; exact max_eq_right (by have := hx i hi; rw [h.2] at this; exact this.le)
    · refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
      have : qt A (Fc cs χ T F) ⁻¹' (qt A (Fc cs χ T F) '' Z) = Z := by
        refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
        rintro x ⟨x', hx', h2⟩
        obtain ⟨ψ, rfl⟩ := T.surjective x
        obtain ⟨ψ', rfl⟩ := T.surjective x'
        intro i hi
        rw [h.2, ← (glue_iff cs χ hM hG h hF ψ' ψ).1 h2 i hi, ← h.2]; exact hx' i hi
      show IsOpen (qt A (Fc cs χ T F) ⁻¹' (qt A (Fc cs χ T F) '' Z))
      rw [this]; exact hZ

open Classical in
include hM in
/-- **the domains agree**: `U(σ^s, τ)` is the set `U(c, β)` of the flat chart, moved by `ϑ × ϑ` -/
theorem U_iff (hG : Good cs χ T) {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) {F : Finset (B →₀ ℝ)} (hF : Has c F) (z : TT χ × TT χ) :
    (T z.1, T z.2) ∈ U A (sig A s) (Fc cs χ T F) ↔ z ∈ Ut χ (⟨c, h.1⟩, Finset.univ.filter fun i => c i ∈ F) := by
  show (qt A _ (T z.1) ∈ interior _ ∧ T z.2 ∈ star0 A _) ↔ (∀ i ∈ Finset.univ.filter (fun i => c i ∈ F), 0 < z.2.1 (lab h.1 i)) ∧ ∀ i, i ∉ Finset.univ.filter (fun i => c i ∈ F) → 0 < q χ c z.1.1 i
  rw [int_iff cs χ hM hG h hF, star_iff cs χ hM hG h.1 hF, and_comm]
  refine and_congr ⟨fun h1 i hi => ?_, fun h1 b hb => ?_⟩ ⟨fun h1 i hi => h1 i fun h2 => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h2⟩), fun h1 i hi => h1 i fun h2 => hi (Finset.mem_filter.1 h2).2⟩
  · exact lt_of_le_of_ne (z.2.2.1 _) (h1 (lab h.1 i) (Finset.mem_filter.1 hi).2).symm
  · obtain ⟨i, hi⟩ := hF _ hb
    rw [show b = lab h.1 i from Subtype.ext hi.symm]
    exact (h1 i (Finset.mem_filter.2 ⟨Finset.mem_univ i, by rw [hi]; exact hb⟩)).ne'

end P2

end BRCHART

end

section

open Topology Filter

namespace BRCHART

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FANCHAR (Lists mem_ap)

section P3

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

variable {A : TropAtlas} {T : TT χ ≃ₜ A.X} (hM : IsIrreducible M)

/-- the linear map of the matrix `G(d, c)⁻¹`, from the coordinates at the vertex of `d` to those at the vertex of `c` -/
noncomputable def mu0 {a s : A.V} (oa : B ≃ A.I a) (o : B ≃ A.I s) (d c : B → B →₀ ℝ) : (A.I a → ℝ) →ₗ[ℝ] (A.I s → ℝ) :=
  (LinearMap.funLeft ℝ ℝ o.symm) ∘ₗ (Gm cs (QGFan.op χ) c d).mulVecLin ∘ₗ (LinearMap.funLeft ℝ ℝ oa)

theorem mu0_apply {a s : A.V} (oa : B ≃ A.I a) (o : B ≃ A.I s) (d c : B → B →₀ ℝ) (v : A.I a → ℝ) (i : B) :
    mu0 cs χ oa o d c v (o i) = (Gm cs (QGFan.op χ) c d).mulVec (fun j => v (oa j)) i := by
  show (Gm cs (QGFan.op χ) c d).mulVec (fun j => v (oa j)) (o.symm (o i)) = _
  rw [o.symm_apply_apply]

include hM in
/-- formula (19): the linear map that extends the chart change on `σ^s` is that of `G(d, c)⁻¹`, and there is only one -/
theorem mu_iff {a s : A.V} {oa : B ≃ A.I a} {o : B ≃ A.I s} {d c : B → B →₀ ℝ} (ha : Vx cs χ T a oa d) (h : Vx cs χ T s o c) (μ : (A.I a → ℝ) →ₗ[ℝ] (A.I s → ℝ)) :
    IsMu A (sig A s) a s μ ↔ μ = mu0 cs χ oa o d c := by
  have h1 : IsMu A (sig A s) a s (mu0 cs χ oa o d c) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨φ, rfl⟩ := T.surjective x
    have hφ := (mem_sig cs χ hM h).1 hx
    show mu0 cs χ oa o d c ((T φ).1 a) = A.φ a s ((T φ).1 a)
    rw [← (T φ).2 a s]
    funext j; obtain ⟨i, rfl⟩ := o.surjective j
    have e : (fun j => (T φ).1 a (oa j)) = (Gm cs χ d c).mulVec fun i => φ.1 (lab h.1 i) := by
      rw [← q_TTD cs χ h.1 hφ.2 χ d]; exact funext fun j => ha.2 φ j
    rw [mu0_apply, e, Matrix.mulVec_mulVec, Gm_op' cs χ hM ha.1 h.1, Matrix.one_mulVec, h.2, q_own cs χ hM h.1 hφ]
  refine ⟨fun hμ => LinearMap.ext fun v => ?_, fun e => e ▸ h1⟩
  let y : B → ℝ := (Gm cs (QGFan.op χ) c d).mulVec fun j => v (oa j)
  have hv : v = ∑ i, y i • (T (sg cs χ h.1 i)).1 a := by
    funext j; obtain ⟨j, rfl⟩ := oa.surjective j
    have e1 : ∀ i, (T (sg cs χ h.1 i)).1 a (oa j) = Gm cs χ d c j i := fun i => by
      rw [ha.2]; exact q_single cs χ d (lab h.1 i) j
    rw [Finset.sum_apply]
    have e2 : (Gm cs χ d c).mulVec y j = v (oa j) := by
      show (Gm cs χ d c).mulVec ((Gm cs (QGFan.op χ) c d).mulVec fun j => v (oa j)) j = _
      rw [Matrix.mulVec_mulVec, Gm_op cs χ hM ha.1 h.1, Matrix.one_mulVec]
    rw [← e2]
    exact Finset.sum_congr rfl fun i _ => by show _ = y i * _; rw [e1, mul_comm]
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (T (sg cs χ h.1 i)).1 a ∈ inCh A a (sig A s) := ⟨_, (mem_sig cs χ hM h).2 (sg_TTD cs χ h.1 i), rfl⟩
  rw [map_smul, map_smul, hμ _ h2, h1 _ h2]

include hM in
/-- formula (41) for the flat chart -/
theorem f41 {a s : A.V} {oa : B ≃ A.I a} {o : B ≃ A.I s} {d c : B → B →₀ ℝ} (ha : Vx cs χ T a oa d) (h : Vx cs χ T s o c) {β : Finset B} {z : TT χ × TT χ} (hz : z ∈ Ut χ (⟨c, h.1⟩, β))
    (hy : z.2.1 ∈ TTD χ d) (i : B) : muC (mu0 cs χ oa o d c) (phS A a (T z.1, T z.2)) (o i) = wm χ (⟨c, h.1⟩, β) z i := by
  have e1 : (fun j => (phS A a (T z.1, T z.2) j).re) = (T z.1).1 a := funext fun j => by
    show (((T z.1).1 a j : ℂ) + ((T z.2).1 a j : ℂ) * Complex.I).re = _; simp
  have e2 : (fun j => (phS A a (T z.1, T z.2) j).im) = (T z.2).1 a := funext fun j => by
    show (((T z.1).1 a j : ℂ) + ((T z.2).1 a j : ℂ) * Complex.I).im = _; simp
  have e3 : (fun j => (T z.1).1 a (oa j)) = q χ d z.1.1 := funext fun j => ha.2 _ j
  have e4 : (fun j => (T z.2).1 a (oa j)) = q χ d z.2.1 := funext fun j => ha.2 _ j
  show ((mu0 cs χ oa o d c (fun j => (phS A a (T z.1, T z.2) j).re) (o i) : ℝ) : ℂ) + ((mu0 cs χ oa o d c (fun j => (phS A a (T z.1, T z.2) j).im) (o i) : ℝ) : ℂ) * Complex.I = _
  rw [e1, e2, mu0_apply, mu0_apply, e3, e4, chart_re cs χ hM hz ha.1 hy, chart_im cs χ hM h.1 ha.1 hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Gm_op' cs χ hM ha.1 h.1, Matrix.one_mulVec, Matrix.one_mulVec]
  rfl

theorem wm_cont (α : CLHALF.Idx χ) : Continuous (wm χ α) := continuous_pi fun i =>
  (Complex.continuous_ofReal.comp ((continuous_apply i).comp ((q_cont cs χ χ _).comp continuous_fst))).add
    ((Complex.continuous_ofReal.comp ((continuous_apply i).comp ((q_cont cs χ (QGFan.op χ) _).comp continuous_snd))).mul continuous_const)

open Classical in
include hM in
/-- **Lemma 8.3 for the flat charts**: the maps `ϖ(σ^s, τ)` of the source are the maps `w_(c, β)`, up to the names of the coordinates -/
theorem varpi_iff (hG : Good cs χ T) {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) {F : Finset (B →₀ ℝ)} (hF : Has c F) (w : A.X × A.X → A.I s → ℂ) :
    IsVarpi A s (Fc cs χ T F) w ↔ ∀ z ∈ Ut χ (⟨c, h.1⟩, Finset.univ.filter fun i => c i ∈ F), ∀ i, w (T z.1, T z.2) (o i) = wm χ (⟨c, h.1⟩, Finset.univ.filter fun i => c i ∈ F) z i := by
  have hp := has_pos cs χ h.1 hF
  constructor
  · rintro ⟨-, h2⟩ z hz i
    obtain ⟨d, hd, hy⟩ := TT_list cs χ z.2.2
    obtain ⟨a, oa, ha⟩ := hG.vert d hd
    have hFd : Has d F := fun y hy' => by
      obtain ⟨j, rfl⟩ := hF y hy'
      exact hy.2 (lab h.1 j) (hz.1 j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hy'⟩)).ne'
    rw [h2 a ((Fc_sig cs χ hM ha hp).2 hFd) _ ((mu_iff cs χ hM ha h _).2 rfl) _ ((U_iff cs χ hM hG h hF z).2 hz) ((mem_sig cs χ hM ha).2 hy)]
    exact f41 cs χ hM ha h hz hy i
  · intro h1
    refine ⟨?_, fun a _ μ hμ p hp' hy => ?_⟩
    · have hc : Continuous fun p : A.X × A.X => fun j : A.I s => wm χ (⟨c, h.1⟩, Finset.univ.filter fun i => c i ∈ F) (T.symm p.1, T.symm p.2) (o.symm j) :=
        continuous_pi fun j => (continuous_apply (o.symm j)).comp ((wm_cont cs χ _).comp ((T.symm.continuous.comp continuous_fst).prodMk (T.symm.continuous.comp continuous_snd)))
      refine hc.continuousOn.congr fun p hp' => ?_
      obtain ⟨x, y⟩ := p
      obtain ⟨φ, rfl⟩ := T.surjective x
      obtain ⟨ψ, rfl⟩ := T.surjective y
      funext j; obtain ⟨i, rfl⟩ := o.surjective j
      show _ = wm χ _ (T.symm (T φ), T.symm (T ψ)) (o.symm (o i))
      rw [T.symm_apply_apply, T.symm_apply_apply, o.symm_apply_apply]
      exact h1 (φ, ψ) ((U_iff cs χ hM hG h hF (φ, ψ)).1 hp') i
    · obtain ⟨x, y⟩ := p
      obtain ⟨φ, rfl⟩ := T.surjective x
      obtain ⟨ψ, rfl⟩ := T.surjective y
      obtain ⟨oa⟩ := hG.num a
      obtain ⟨d, ha⟩ := hG.list a oa
      have hz := (U_iff cs χ hM hG h hF (φ, ψ)).1 hp'
      obtain rfl := (mu_iff cs χ hM ha h μ).1 hμ
      funext j; obtain ⟨i, rfl⟩ := o.surjective j
      rw [h1 (φ, ψ) hz i]
      exact (f41 cs χ hM ha h hz ((mem_sig cs χ hM ha).1 hy) i).symm

include hM in
/-- diagram (39): the chart `X/⟨τ⟩ → ℝ^(I(a)) / ⟨τ(a)⟩` is a homeomorphism -/
theorem dia39 (hG : Good cs χ T) {τ : Set A.X} (hτ : τ ∈ Sig A) (a : A.V) (ha : τ ⊆ sig A a) :
    ∃ h : Quotient (glue A τ) ≃ₜ (A.I a → ℝ) ⧸ spn A a τ, ∀ x, h (qt A τ x) = (spn A a τ).mkQ (x.1 a) := by
  obtain ⟨F, d0, hd0, hF0, rfl⟩ := (Sig_iff cs χ hM hG _).1 hτ
  obtain ⟨oa⟩ := hG.num a
  obtain ⟨d, hd⟩ := hG.list a oa
  have hF := (Fc_sig cs χ hM hd (has_pos cs χ hd0 hF0)).1 ha
  have hch : IsHomeomorph fun x : A.X => x.1 a := unitProof_CLSPACE.2.1 A a
  let f : A.X → (A.I a → ℝ) ⧸ spn A a (Fc cs χ T F) := fun x => (spn A a (Fc cs χ T F)).mkQ (x.1 a)
  have hf : Continuous f := continuous_quot_mk.comp hch.continuous
  have hfo : IsOpenMap f := (Submodule.isOpenMap_mkQ _).comp hch.isOpenMap
  have hker : ∀ x x', f x = f x' ↔ qt A (Fc cs χ T F) x = qt A (Fc cs χ T F) x' := fun x x' => by
    obtain ⟨φ, rfl⟩ := T.surjective x
    obtain ⟨φ', rfl⟩ := T.surjective x'
    rw [glue_iff cs χ hM hG hd hF]
    refine (Submodule.Quotient.eq _).trans ((mem_spn cs χ hM hd hF).trans (forall₂_congr fun i _ => ?_))
    show (T φ).1 a (oa i) - (T φ').1 a (oa i) = 0 ↔ _
    rw [hd.2, hd.2, sub_eq_zero]
  let g : Quotient (glue A (Fc cs χ T F)) → (A.I a → ℝ) ⧸ spn A a (Fc cs χ T F) := Quotient.lift f fun x x' h => (hker x x').2 (Quotient.sound h)
  have hg : IsHomeomorph g := by
    refine ⟨hf.quotient_lift _, fun V hV => ?_, ⟨fun u v => ?_, fun y => ?_⟩⟩
    · have : g '' V = f '' (qt A (Fc cs χ T F) ⁻¹' V) := by
        ext y; constructor
        · rintro ⟨u, hu, rfl⟩; obtain ⟨x, rfl⟩ := Quotient.exists_rep u; exact ⟨x, hu, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, rfl⟩
      rw [this]; exact hfo _ (hV.preimage continuous_quotient_mk')
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep u
      obtain ⟨x', rfl⟩ := Quotient.exists_rep v
      exact fun h => (hker x x').1 h
    · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨x, rfl⟩ := hch.surjective v
      exact ⟨qt A _ x, rfl⟩
  exact ⟨hg.homeomorph, fun x => rfl⟩

end P3

end BRCHART

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace BRCHART

section P4

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- `e` is the chart `c`, moved by the homeomorphism `Θ` -/
def Moved (Θ : M ≃ₜ N) (c : OpenPartialHomeomorph M E) (e : OpenPartialHomeomorph N E) : Prop := (∀ m, Θ m ∈ e.source ↔ m ∈ c.source) ∧ ∀ m ∈ c.source, e (Θ m) = c m

theorem moved_symm {Θ : M ≃ₜ N} {c : OpenPartialHomeomorph M E} {e : OpenPartialHomeomorph N E} (h : Moved Θ c e) (x : E) : (x ∈ e.target ↔ x ∈ c.target) ∧ (x ∈ c.target → e.symm x = Θ (c.symm x)) := by
  have h1 : x ∈ c.target → x ∈ e.target ∧ e.symm x = Θ (c.symm x) := fun hx => by
    have h2 := c.map_target hx
    have h3 := (h.1 _).2 h2
    have h4 : e (Θ (c.symm x)) = x := by rw [h.2 _ h2, c.right_inv hx]
    exact ⟨h4 ▸ e.map_source h3, by rw [← h4, e.left_inv h3, h4]⟩
  refine ⟨⟨fun hx => ?_, fun hx => (h1 hx).1⟩, fun hx => (h1 hx).2⟩
  obtain ⟨m, hm⟩ := Θ.surjective (e.symm x)
  have h2 : m ∈ c.source := (h.1 m).1 (hm ▸ e.map_target hx)
  have h3 : c m = x := by rw [← h.2 m h2, hm, e.right_inv hx]
  exact h3 ▸ c.map_source h2

theorem moved_trans {Θ : M ≃ₜ N} {c c' : OpenPartialHomeomorph M E} {e e' : OpenPartialHomeomorph N E} (h : Moved Θ c e) (h' : Moved Θ c' e') : e.symm ≫ₕ e' ≈ c.symm ≫ₕ c' := by
  have h1 : ∀ x, x ∈ (e.symm ≫ₕ e').source ↔ x ∈ (c.symm ≫ₕ c').source := fun x => by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    show (x ∈ e.target ∧ e.symm x ∈ e'.source) ↔ (x ∈ c.target ∧ c.symm x ∈ c'.source)
    refine ⟨fun hx => ?_, fun hx => ⟨(moved_symm h x).1.2 hx.1, ?_⟩⟩
    · have h2 := (moved_symm h x).1.1 hx.1
      refine ⟨h2, (h'.1 _).1 ?_⟩
      rw [← (moved_symm h x).2 h2]; exact hx.2
    · rw [(moved_symm h x).2 hx.1]; exact (h'.1 _).2 hx.2
  refine ⟨Set.ext h1, fun x hx => ?_⟩
  have h2 : x ∈ c.target ∧ c.symm x ∈ c'.source := by
    have := (h1 x).1 hx; rwa [OpenPartialHomeomorph.trans_source] at this
  show e' (e.symm x) = c' (c.symm x)
  rw [(moved_symm h x).2 h2.1, h'.2 _ h2.2]

theorem moved_mfd [cM : ChartedSpace E M] [cN : ChartedSpace E N] (Θ : M ≃ₜ N) (h : ∀ e ∈ atlas E N, ∃ c ∈ atlas E M, Moved Θ c e) [IsManifold 𝓘(ℂ, E) ω M] : IsManifold 𝓘(ℂ, E) ω N := by
  have : HasGroupoid N (contDiffGroupoid ω 𝓘(ℂ, E)) := ⟨fun {e e'} he he' => by
    obtain ⟨c, hc, h1⟩ := h e he
    obtain ⟨c', hc', h2⟩ := h e' he'
    exact (contDiffGroupoid ω 𝓘(ℂ, E)).mem_of_eqOnSource (StructureGroupoid.compatible _ hc hc') (moved_trans h1 h2)⟩
  exact IsManifold.mk' _ _ _

/-- a homeomorphism that moves the charts to the charts is biholomorphic -/
noncomputable def moved_diffeo [cM : ChartedSpace E M] [cN : ChartedSpace E N] (Θ : M ≃ₜ N) (h : ∀ e ∈ atlas E N, ∃ c ∈ atlas E M, Moved Θ c e) [IsManifold 𝓘(ℂ, E) ω M] : M ≃ₘ^ω⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N where
  toEquiv := Θ.toEquiv
  contMDiff_toFun := fun m => by
    have := moved_mfd Θ h
    obtain ⟨c, hc, h1⟩ := h (chartAt E (Θ m)) (chart_mem_atlas E (Θ m))
    have hm : m ∈ c.source := (h1.1 m).1 (mem_chart_source E (Θ m))
    have a1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c m := (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)).contMDiffAt (c.open_source.mem_nhds hm)
    have ht : c m ∈ (chartAt E (Θ m)).target := (moved_symm h1 _).1.2 (c.map_source hm)
    have a2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E (Θ m)).symm (c m) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas E (Θ m)))).contMDiffAt ((chartAt E (Θ m)).open_target.mem_nhds ht)
    refine (a2.comp m a1).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hm] with m' hm'
    show Θ m' = (chartAt E (Θ m)).symm (c m')
    rw [(moved_symm h1 _).2 (c.map_source hm'), c.left_inv hm']
  contMDiff_invFun := fun n => by
    have := moved_mfd Θ h
    obtain ⟨c, hc, h1⟩ := h (chartAt E n) (chart_mem_atlas E n)
    have hn := mem_chart_source E n
    have a1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E n) n := (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas E n))).contMDiffAt ((chartAt E n).open_source.mem_nhds hn)
    have ht : chartAt E n n ∈ c.target := (moved_symm h1 _).1.1 ((chartAt E n).map_source hn)
    have a2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm (chartAt E n n) := (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)).contMDiffAt (c.open_target.mem_nhds ht)
    refine (a2.comp n a1).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E n).open_source.mem_nhds hn] with n' hn'
    show Θ.symm n' = c.symm (chartAt E n n')
    have h2 := (moved_symm h1 _).2 ((moved_symm h1 _).1.1 ((chartAt E n).map_source hn'))
    rw [(chartAt E n).left_inv hn'] at h2
    exact (congrArg Θ.symm h2).trans (Θ.symm_apply_apply _)

end P4

end BRCHART

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace BRCHART

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FANCHAR (Lists mem_ap)

section P5

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

variable {A : TropAtlas} {T : TT χ ≃ₜ A.X} (hM : IsIrreducible M)

/-- `ϑ × ϑ` as a homeomorphism from `S = CS χ` to `𝒮` -/
noncomputable def Th (hS : ∀ z, z ∈ CS χ ↔ (T.prodCongr T) z ∈ A.S) : CS χ ≃ₜ A.S := (T.prodCongr T).subtype hS

include hM in
/-- **the charts of the source are the flat charts, moved by `ϑ × ϑ`** -/
theorem chart_iff (hG : Good cs χ T) (hS : ∀ z, z ∈ CS χ ↔ (T.prodCongr T) z ∈ A.S) (e : OpenPartialHomeomorph A.S (B → ℂ)) :
    IsChart A e ↔ ∃ α : CLHALF.Idx χ, Moved (Th cs χ hS) (CLMFD.sCh χ hM α) e := by
  classical
  constructor
  · rintro ⟨s, τ, o, w, hτ, hs, hw, h1, h2⟩
    obtain ⟨F, d0, hd0, hF0, rfl⟩ := (Sig_iff cs χ hM hG _).1 hτ
    obtain ⟨c, hc⟩ := hG.list s o
    have hF := (Fc_sig cs χ hM hc (has_pos cs χ hd0 hF0)).1 hs
    have h3 : ∀ m : CS χ, Th cs χ hS m ∈ e.source ↔ m ∈ (CLMFD.sCh χ hM (⟨c, hc.1⟩, Finset.univ.filter fun i => c i ∈ F)).source := fun m => by
      rw [h1, CLMFD.sCh_source]; exact U_iff cs χ hM hG hc hF m.1
    refine ⟨(⟨c, hc.1⟩, Finset.univ.filter fun i => c i ∈ F), h3, fun m hm => funext fun i => ?_⟩
    rw [h2 _ ((h3 m).2 hm) i, CLMFD.sCh_apply]
    rw [CLMFD.sCh_source] at hm
    exact (varpi_iff cs χ hM hG hc hF w).1 hw m.1 hm i
  · rintro ⟨⟨⟨c, hc⟩, β⟩, h1, h2⟩
    obtain ⟨s, o, h⟩ := hG.vert c hc
    have hF : Has c (β.image c) := fun y hy => by obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hy; exact ⟨i, hi⟩
    have hβ : (Finset.univ.filter fun i => c i ∈ β.image c) = β := by
      ext i; rw [Finset.mem_filter]
      exact ⟨fun hi => by obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hi.2; rwa [← hc.1 e], fun hi => ⟨Finset.mem_univ i, Finset.mem_image_of_mem _ hi⟩⟩
    have hU := U_iff cs χ hM hG h hF
    rw [hβ] at hU
    have hV := varpi_iff cs χ hM hG h hF
    rw [hβ] at hV
    have h3 : e.source = {p | p.1 ∈ U A (sig A s) (Fc cs χ T (β.image c))} := by
      ext p; obtain ⟨m, rfl⟩ := (Th cs χ hS).surjective p
      rw [h1, CLMFD.sCh_source]; exact (hU m.1).symm
    refine ⟨s, Fc cs χ T (β.image c), o, fun p j => wm χ (⟨c, hc⟩, β) (T.symm p.1, T.symm p.2) (o.symm j), (Sig_iff cs χ hM hG _).2 ⟨_, c, hc, hF, rfl⟩, (Fc_sig cs χ hM h (has_pos cs χ hc hF)).2 hF, (hV _).2 fun z hz i => ?_, h3, fun p hp i => ?_⟩
    · show wm χ _ (T.symm (T z.1), T.symm (T z.2)) (o.symm (o i)) = _
      rw [T.symm_apply_apply, T.symm_apply_apply, o.symm_apply_apply]
    · obtain ⟨m, rfl⟩ := (Th cs χ hS).surjective p
      rw [h2 m ((h1 m).1 hp), CLMFD.sCh_apply]
      show _ = wm χ _ (T.symm (T m.1.1), T.symm (T m.1.2)) (o.symm (o i))
      rw [T.symm_apply_apply, T.symm_apply_apply, o.symm_apply_apply]

/-- the flat chart, moved by a homeomorphism -/
theorem moved_ex {E M N : Type} [NormedAddCommGroup E] [TopologicalSpace M] [TopologicalSpace N] (Θ : M ≃ₜ N) (c : OpenPartialHomeomorph M E) : ∃ e : OpenPartialHomeomorph N E, Moved Θ c e :=
  ⟨Θ.symm.toOpenPartialHomeomorph ≫ₕ c, fun m => by
    rw [OpenPartialHomeomorph.trans_source]
    show (True ∧ Θ.symm (Θ m) ∈ c.source) ↔ _
    rw [Θ.symm_apply_apply, true_and], fun m _ => by show c (Θ.symm (Θ m)) = c m; rw [Θ.symm_apply_apply]⟩

end P5

theorem each_chart (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (A : TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (o₀ i) (o₀ j) = v0 χ i j) :
    ∀ τ ∈ Sig A, ∀ s : A.V, τ ⊆ sig A s → Nonempty (B ≃ A.I s) ∧ ∀ o : B ≃ A.I s, ∃ (e : OpenPartialHomeomorph A.S (B → ℂ)) (w : A.X × A.X → A.I s → ℂ),
      IsChart A e ∧ IsVarpi A s τ w ∧ e.source = {p | p.1 ∈ U A (sig A s) τ} ∧ ∀ p ∈ e.source, ∀ i, e p i = w p.1 (o i) := by
  classical
  obtain ⟨-, ⟨Ψ, -, -, -, h5⟩, -⟩ := HOLALL.unitProof_HOLALL B W M cs hM χ
  obtain ⟨T, hT, -⟩ := h5 A s₀ o₀ he
  have hG := good_of cs χ T hM he hT
  have hS : ∀ z, z ∈ CS χ ↔ (T.prodCongr T) z ∈ A.S := HOLALL.theta_S hM he hT
  intro τ hτ s hs
  refine ⟨hG.num s, fun o => ?_⟩
  obtain ⟨F, d0, hd0, hF0, rfl⟩ := (Sig_iff cs χ hM hG _).1 hτ
  obtain ⟨c, hc⟩ := hG.list s o
  have hF := (Fc_sig cs χ hM hc (has_pos cs χ hd0 hF0)).1 hs
  obtain ⟨e, h1, h2⟩ := moved_ex (Th cs χ hS) (CLMFD.sCh χ hM (⟨c, hc.1⟩, Finset.univ.filter fun i => c i ∈ F))
  have hw : IsVarpi A s (Fc cs χ T F) (fun p j => wm χ (⟨c, hc.1⟩, Finset.univ.filter fun i => c i ∈ F) (T.symm p.1, T.symm p.2) (o.symm j)) :=
    (varpi_iff cs χ hM hG hc hF _).2 fun z _ i => by
      show wm χ _ (T.symm (T z.1), T.symm (T z.2)) (o.symm (o i)) = _
      rw [T.symm_apply_apply, T.symm_apply_apply, o.symm_apply_apply]
  have h3 : e.source = {p | p.1 ∈ U A (sig A s) (Fc cs χ T F)} := by
    ext p; obtain ⟨m, rfl⟩ := (Th cs χ hS).surjective p
    rw [h1, CLMFD.sCh_source]; exact (U_iff cs χ hM hG hc hF m.1).symm
  have h4 : ∀ p ∈ e.source, ∀ i, e p i = (fun (p : A.X × A.X) j => wm χ (⟨c, hc.1⟩, Finset.univ.filter fun i => c i ∈ F) (T.symm p.1, T.symm p.2) (o.symm j)) p.1 (o i) := fun p hp i => by
    obtain ⟨m, rfl⟩ := (Th cs χ hS).surjective p
    rw [h2 m ((h1 m).1 hp), CLMFD.sCh_apply]
    show _ = wm χ _ (T.symm (T m.1.1), T.symm (T m.1.2)) (o.symm (o i))
    rw [T.symm_apply_apply, T.symm_apply_apply, o.symm_apply_apply]
  exact ⟨e, _, ⟨s, _, o, _, hτ, hs, hw, h3, h4⟩, hw, h3, h4⟩

theorem unitProof_BRCHART : UNIT_BRCHART := by
  classical
  intro B W _ _ M _ _ cs hM χ A s₀ o₀ he
  obtain ⟨-, ⟨Ψ, -, -, -, h5⟩, -⟩ := HOLALL.unitProof_HOLALL B W M cs hM χ
  have key : ∀ T : TT χ ≃ₜ A.X, JOIN68.IsTheta cs χ A s₀ o₀ T → Good cs χ T ∧ ∀ z, z ∈ CS χ ↔ (T.prodCongr T) z ∈ A.S := fun T hT => ⟨good_of cs χ T hM he hT, HOLALL.theta_S hM he hT⟩
  obtain ⟨T, hT, -⟩ := h5 A s₀ o₀ he
  obtain ⟨hG, hS⟩ := key T hT
  have hU : ∀ τ ∈ Sig A, ∀ s : A.V, τ ⊆ sig A s → ∃ (o : B ≃ A.I s) (c : B → B →₀ ℝ) (h : Vx cs χ T s o c) (F : Finset (B →₀ ℝ)), Has c F ∧ τ = Fc cs χ T F := fun τ hτ s hs => by
    obtain ⟨F, d0, hd0, hF0, rfl⟩ := (Sig_iff cs χ hM hG _).1 hτ
    obtain ⟨o⟩ := hG.num s
    obtain ⟨c, hc⟩ := hG.list s o
    exact ⟨o, c, hc, F, (Fc_sig cs χ hM hc (has_pos cs χ hd0 hF0)).1 hs, rfl⟩
  have hex : ∀ α : CLHALF.Idx χ, ∃ e : OpenPartialHomeomorph A.S (B → ℂ), IsChart A e ∧ Moved (Th cs χ hS) (CLMFD.sCh χ hM α) e := fun α => by
    obtain ⟨e, h⟩ := moved_ex (Th cs χ hS) (CLMFD.sCh χ hM α)
    exact ⟨e, (chart_iff cs χ hM hG hS e).2 ⟨α, h⟩, h⟩
  have hcov : ∀ p : A.S, ∃ e : OpenPartialHomeomorph A.S (B → ℂ), IsChart A e ∧ p ∈ e.source := fun p => by
    obtain ⟨m, rfl⟩ := (Th cs χ hS).surjective p
    obtain ⟨α, hα⟩ := (CS_iff cs χ hM m.1).1 m.2
    obtain ⟨e, h1, h2⟩ := hex α
    exact ⟨e, h1, (h2.1 m).2 (by rw [CLMFD.sCh_source]; exact hα)⟩
  refine ⟨⟨fun a s => ?_, fun τ hτ a ha => dia39 cs χ hM hG hτ a ha, fun τ hτ s hs => ?_⟩, fun p hp => ?_, each_chart B W M cs hM χ A s₀ o₀ he, ⟨⟨{e | IsChart A e}, fun p => (hcov p).choose, fun p => (hcov p).choose_spec.2, fun p => (hcov p).choose_spec.1⟩, rfl⟩, fun c hc => ?_⟩
  · obtain ⟨oa⟩ := hG.num a
    obtain ⟨o⟩ := hG.num s
    obtain ⟨d, hd⟩ := hG.list a oa
    obtain ⟨c, hc⟩ := hG.list s o
    exact ⟨mu0 cs χ oa o d c, (mu_iff cs χ hM hd hc _).2 rfl, fun μ hμ => (mu_iff cs χ hM hd hc μ).1 hμ⟩
  · obtain ⟨o, c, h, F, hF, rfl⟩ := hU τ hτ s hs
    have h1 : U A (sig A s) (Fc cs χ T F) = (fun p : A.X × A.X => (T.symm p.1, T.symm p.2)) ⁻¹' Ut χ (⟨c, h.1⟩, Finset.univ.filter fun i => c i ∈ F) := by
      ext ⟨x, y⟩
      obtain ⟨φ, rfl⟩ := T.surjective x
      obtain ⟨ψ, rfl⟩ := T.surjective y
      rw [U_iff cs χ hM hG h hF (φ, ψ)]
      show _ ↔ (T.symm (T φ), T.symm (T ψ)) ∈ Ut χ (⟨c, h.1⟩, Finset.univ.filter fun i => c i ∈ F)
      rw [T.symm_apply_apply, T.symm_apply_apply]
    refine ⟨?_, fun p hp => ?_, ⟨fun p j => wm χ (⟨c, h.1⟩, Finset.univ.filter fun i => c i ∈ F) (T.symm p.1, T.symm p.2) (o.symm j), (varpi_iff cs χ hM hG h hF _).2 fun z _ i => ?_⟩, fun w w' hw hw' p hp => ?_⟩
    · rw [h1]; exact (Ut_open cs χ _).preimage ((T.symm.continuous.comp continuous_fst).prodMk (T.symm.continuous.comp continuous_snd))
    · obtain ⟨x, y⟩ := p
      obtain ⟨φ, rfl⟩ := T.surjective x
      obtain ⟨ψ, rfl⟩ := T.surjective y
      exact (hS (φ, ψ)).1 ((CS_iff cs χ hM _).2 ⟨_, (U_iff cs χ hM hG h hF (φ, ψ)).1 hp⟩)
    · show wm χ _ (T.symm (T z.1), T.symm (T z.2)) (o.symm (o i)) = _
      rw [T.symm_apply_apply, T.symm_apply_apply, o.symm_apply_apply]
    · obtain ⟨x, y⟩ := p
      obtain ⟨φ, rfl⟩ := T.surjective x
      obtain ⟨ψ, rfl⟩ := T.surjective y
      have hz := (U_iff cs χ hM hG h hF (φ, ψ)).1 hp
      funext j; obtain ⟨i, rfl⟩ := o.surjective j
      exact ((varpi_iff cs χ hM hG h hF w).1 hw (φ, ψ) hz i).trans ((varpi_iff cs χ hM hG h hF w').1 hw' (φ, ψ) hz i).symm
  · obtain ⟨e, ⟨s, τ, o, w, hτ, hs, -, h1, -⟩, h2⟩ := hcov ⟨p, hp⟩
    rw [h1] at h2
    exact ⟨s, τ, hτ, hs, h2⟩
  · let _ := c
    let _ := CLMFD.sCharted χ hM
    have hmf : IsManifold 𝓘(ℂ, B → ℂ) ω (CS χ) := CLMFD.s_mfd χ hM
    have hmv : ∀ T : TT χ ≃ₜ A.X, ∀ hT : JOIN68.IsTheta cs χ A s₀ o₀ T, ∀ e ∈ atlas (B → ℂ) A.S, ∃ c ∈ atlas (B → ℂ) (CS χ), Moved (Th cs χ (key T hT).2) c e := fun T hT e he' => by
      have h1 : IsChart A e := by have : e ∈ c.atlas := he'; rw [hc] at this; exact this
      obtain ⟨α, h2⟩ := (chart_iff cs χ hM (key T hT).1 (key T hT).2 e).1 h1
      exact ⟨_, ⟨α, rfl⟩, h2⟩
    refine ⟨moved_mfd _ (hmv T hT), fun T hT => ⟨⟨moved_diffeo _ (hmv T hT), fun z => rfl⟩, fun e => (chart_iff cs χ hM (key T hT).1 (key T hT).2 e).trans (exists_congr fun α => ?_)⟩, ⟨Ψ.trans (moved_diffeo _ (hmv T hT))⟩⟩
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun z h => ?_, fun z hz h => ?_⟩
      · have h3 := h1 ⟨z, ((key T hT).2 z).2 h⟩
        rwa [CLMFD.sCh_source] at h3
      · exact h2 ⟨z, ((key T hT).2 z).2 h⟩ (by rw [CLMFD.sCh_source]; exact hz)
    · rintro ⟨h1, h2⟩
      refine ⟨fun m => ?_, fun m hm => ?_⟩
      · rw [CLMFD.sCh_source]; exact h1 m.1 (((key T hT).2 m.1).1 m.2)
      · rw [CLMFD.sCh_source] at hm
        exact h2 m.1 hm (((key T hT).2 m.1).1 m.2)

theorem unitProof_ADE : UNIT_ADE := by
  intro B W _ _ M _ _ cs hM hs _ _ hQ A s₀ e he
  obtain ⟨χ⟩ := VIII10C.colouring cs
  obtain ⟨t, f, hf⟩ := VIII10C.orient_belongs cs hM hs hQ χ A s₀ e he
  obtain ⟨-, -, -, h1, h2⟩ := unitProof_BRCHART B W M cs hM χ A t f hf
  exact ⟨h1, fun c hc => ⟨(h2 c hc).1, (h2 c hc).2.2⟩⟩

end BRCHART

end
