/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ListOfFace

@[expose] public section

/-!
# The stability space of a cluster exchange graph and the complement of the mirrors

HAND PROOF.
1. (`atlas_S`) A point is a pair `(y, x)` of tropical points, with coordinates `(y_i, x_i)` in the chart of each seed; the charts are glued by tropical mutations. The space `S` is the set of the points for which some seed has, for each `i`, `y_i > 0`, or `y_i = 0` and `x_i > 0`. A path in the exchange graph from the first seed is a word of mutations, so each point can be written in the chart of the first seed.
2. (`mut_exch`, `mut_Q`, `reach_list`, `list_reach`, `mem_S`) The transposed exchange matrices of the clusters change by the matrix mutation at a flip, and the coordinates in the flat charts change by the tropical mutation. So the seeds that mutations reach are the clusters, and the charts of the two sides agree.
3. (`pt_wd`, `main_top`) Let `p` be the map from the points of the fan to `S` that forgets the element of `W` in a cone. It is well defined on common faces, and on each closed cone it is the restriction of an injective linear map. The cones are finite in number, closed, and cover the space. So `p` is continuous and proper, so it is closed. It is onto.
4. (`pt_orbit`, `fibres`) Two points have the same image if and only if an element of `W` carries one to the other.
5. (`preimage_S`, `adapted_reg`) The image of a point is in `S` if and only if the point is on no mirror, if and only if its stabiliser is trivial. For this, take a cone that contains the point and is adapted to it: in the chart of its cluster `x_i ≥ 0` for each `i` with `y_i = 0`. Then the point is on a mirror if and only if `y_i = x_i = 0` for some `i`.
6. (`line_once`, `reg_path`) A complex line through two regular points meets each mirror in at most one point. So the complement of the mirrors is path-connected.
7. A closed continuous map stays a quotient map over a subset of the target. So the regular orbit space, with the quotient topology, is homeomorphic to the stability space.

FIDELITY. This is a support file for the paper and states no numbered result of it. The definitions of the space, the atlas and the mutations are those of the literature on stability conditions and cluster spaces, written for the exchange graph of a finite Coxeter group.
-/

namespace CLCHART

open F1 F16 F74 CLJUMP CLSTAB

open FANCHAR (Lists IsWindow)

section BR

/-- Matrix mutation at `k` (Bridgeland-Ruddat, Definition 2.1, rule (E4), first formula), with the index sets of the two seeds identified along the edge bijection. -/
noncomputable def mutM {I : Type} [DecidableEq I] (v : Matrix I I ℝ) (k : I) : Matrix I I ℝ := fun i j =>
  if i = k ∨ j = k then -v i j
  else if 0 ≤ v i k ∧ 0 ≤ v k j then v i j + v i k * v k j
  else if v i k ≤ 0 ∧ v k j ≤ 0 then v i j - v i k * v k j
  else v i j

/-- Tropical mutation at `k` (Bridgeland-Ruddat, Section 3.3, the limit formula for `φ_{ℝ^t}(s₁, s₂)`). -/
noncomputable def mutT {I : Type} [DecidableEq I] (v : Matrix I I ℝ) (k : I) (w : I → ℝ) : I → ℝ := fun j =>
  if j = k then -w k
  else if 0 ≤ v k j then w j + v k j * max 0 (w k)
  else w j + v k j * max 0 (-w k)

/-- The semi-closed upper half-plane `{0 ≤ arg z < π}` without 0 (Bridgeland-Ruddat, Section 8.1). -/
def Hhalf : Set ℂ := {z | z ≠ 0 ∧ 0 ≤ Complex.arg z ∧ Complex.arg z < Real.pi}

/-- The tropical data of an exchange graph (Bridgeland-Ruddat, Definition 2.1 and Section 3.3): vertices `V`, the edges `I s` at the vertex `s`, exchange matrices `v`, end points `tgt`, edge bijections
`ρ`, and the transition maps `φ s t = φ_{ℝ^t}(s, t)` with the cocycle rule; mutation rules on each edge; the graph is connected. (Real entries are allowed; an exchange graph has integer entries.) -/
structure TropAtlas where
  V : Type
  I : V → Type
  dec : ∀ s, DecidableEq (I s)
  v : ∀ s, Matrix (I s) (I s) ℝ
  tgt : ∀ s, I s → V
  ρ : ∀ (s : V) (i : I s), I s ≃ I (tgt s i)
  φ : ∀ s t, (I s → ℝ) → (I t → ℝ)
  φ_self : ∀ s w, φ s s w = w
  φ_comp : ∀ s t u w, φ t u (φ s t w) = φ s u w
  mut_v : ∀ s i j k, v (tgt s i) (ρ s i j) (ρ s i k) = mutM (v s) i j k
  mut_φ : ∀ s i w j, φ s (tgt s i) w (ρ s i j) = mutT (v s) i w j
  conn : ∀ s t, Relation.ReflTransGen (fun a b => ∃ i, tgt a i = b) s t

/-- The tropical cluster space: the copies of `ℝ^{I(s)}` glued by the transition maps; a point is the family of its coordinates in all charts. -/
def TropAtlas.X (A : TropAtlas) : Type := {w : ∀ s, A.I s → ℝ // ∀ s t, w t = A.φ s t (w s)}

/-- The cluster stability space (Bridgeland-Ruddat, Definition 8.1): the points `(x, y)` of `X × X` such that at some vertex `a` all coordinates of `φ(a)(x) + i φ(a)(y)` lie in the semi-closed half-plane. -/
def TropAtlas.S (A : TropAtlas) : Set (A.X × A.X) := {p | ∃ a : A.V, ∀ i : A.I a, ((p.1.1 a i : ℂ) + (p.2.1 a i : ℂ) * Complex.I) ∈ Hhalf}

/-- `φ` is the coordinate change from the first seed (with the matrix `v₀`) to a seed with the matrix `v` along some word of mutations. -/
inductive Reach {I : Type} [DecidableEq I] (v₀ : Matrix I I ℝ) : Matrix I I ℝ → ((I → ℝ) → (I → ℝ)) → Prop
  | base : Reach v₀ v₀ id
  | step {v : Matrix I I ℝ} {φ : (I → ℝ) → (I → ℝ)} (k : I) : Reach v₀ v φ → Reach v₀ (mutM v k) (mutT v k ∘ φ)

/-- The cluster stability space of the matrix `v₀`, written in the chart of the first seed. -/
def S {I : Type} [DecidableEq I] (v₀ : Matrix I I ℝ) : Set ((I → ℝ) × (I → ℝ)) :=
  {p | ∃ v φ, Reach v₀ v φ ∧ ∀ i, ((φ p.1 i : ℂ) + (φ p.2 i : ℂ) * Complex.I) ∈ Hhalf}

end BR

section Cox

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- The bipartite matrix of the colouring: `2 cos(π/m_ij)` from white (`false`) to black (`true`), the negative from black to white. -/
noncomputable def v0 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Matrix B B ℝ := fun i j =>
  if χ.colour i = false ∧ χ.colour j = true then 2 * Real.cos (Real.pi / M i j)
  else if χ.colour i = true ∧ χ.colour j = false then -(2 * Real.cos (Real.pi / M i j))
  else 0

/-- `V_ℂ = V + iV`, a pair `(real part, imaginary part)` in the coordinates of the simple roots, with the product topology. -/
@[nolint unusedArguments]
def VC (_ : CoxeterSystem M W) : Type := (B → ℝ) × (B → ℝ)

noncomputable instance : TopologicalSpace (VC cs) := inferInstanceAs (TopologicalSpace ((B → ℝ) × (B → ℝ)))

noncomputable instance : AddCommGroup (VC cs) := inferInstanceAs (AddCommGroup ((B → ℝ) × (B → ℝ)))

noncomputable instance : Module ℝ (VC cs) := inferInstanceAs (Module ℝ ((B → ℝ) × (B → ℝ)))

/-- the pair of coordinate vectors of a pair of vectors -/
noncomputable def toVC : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] VC cs :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ B).prodCongr (Finsupp.linearEquivFunOnFinite ℝ ℝ B)

/-- `W` acts on `V_ℂ` by the reflection representation on both parts. -/
noncomputable instance : MulAction W (VC cs) where
  smul g e := toVC cs (CLSTAB.act cs g ((toVC cs).symm e))
  one_smul e := by
    show toVC cs (CLSTAB.act cs 1 ((toVC cs).symm e)) = e
    have : CLSTAB.act cs 1 ((toVC cs).symm e) = (toVC cs).symm e := by unfold CLSTAB.act; rw [LinearMap.prodMap_apply, map_one]; rfl
    rw [this, LinearEquiv.apply_symm_apply]
  mul_smul g g' e := by
    show toVC cs (CLSTAB.act cs (g * g') ((toVC cs).symm e)) = toVC cs (CLSTAB.act cs g ((toVC cs).symm (toVC cs (CLSTAB.act cs g' ((toVC cs).symm e)))))
    rw [act_mul, LinearEquiv.symm_apply_apply]

/-- The complement of the complexified reflecting hyperplanes: no reflection of `W` fixes the point. -/
def Reg : Set (VC cs) := {e | ∀ t : W, cs.IsReflection t → t • e ≠ e}

theorem reg_smul (g : W) {e : VC cs} (he : e ∈ Reg cs) : g • e ∈ Reg cs := fun t ht h =>
  he (g⁻¹ * t * g) (by simpa using ht.conj g⁻¹) (by rw [mul_smul, mul_smul, h, inv_smul_smul])

noncomputable instance : MulAction W (Reg cs) where
  smul g e := ⟨g • e.1, reg_smul cs g e.2⟩
  one_smul e := Subtype.ext (one_smul W e.1)
  mul_smul g g' e := Subtype.ext (mul_smul g g' e.1)

/-- `p` forgets the mark in `W` of the straight fan: the point with the coefficients `y` on the cluster `a` of the first copy and `x` on the cluster `b` of the second copy, in the chamber with the mark `g`, goes to
the pair (`x` on `b`, `y` on `a`) of points of the tropical space, in the coordinates `q_i = ∑ G_ij x_j` of the cluster of the negative simple roots. -/
def IsForget (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (p : VC cs → (B → ℝ) × (B → ℝ)) : Prop :=
  ∀ (g : W) (a b : B → B →₀ ℝ) (r : W) (y x : B → ℝ) (G H : Matrix B B ℝ), Lists χ a → Lists χ b → IsTrans χ a b r → (∀ i, 0 ≤ y i) → (∀ j, 0 ≤ x j) →
    IsWindow χ (fun i => -simpleRoot i) b G → IsWindow χ (fun i => -simpleRoot i) a H →
    p (toVC cs (CLSTAB.act cs g (pt cs χ k a b r y x))) = (fun i => ∑ j, G i j * x j, fun i => ∑ j, H i j * y j)

end Cox

def UNIT_CLCHART : Prop :=
  (∀ (A : TropAtlas) (I : Type) [DecidableEq I] (v₀ : Matrix I I ℝ) (s₀ : A.V) (e : I ≃ A.I s₀), (∀ i j, A.v s₀ (e i) (e j) = v₀ i j) →
    Function.Bijective (fun x : A.X => fun i => x.1 s₀ (e i)) ∧
    ∀ p : A.X × A.X, p ∈ A.S ↔ ((fun i => p.1.1 s₀ (e i), fun i => p.2.1 s₀ (e i)) : (I → ℝ) × (I → ℝ)) ∈ S v₀) ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)), IsDecoration cs χ k →
    (∃! p : VC cs → (B → ℝ) × (B → ℝ), IsForget cs χ k p) ∧
    (∀ p : VC cs → (B → ℝ) × (B → ℝ), IsForget cs χ k p →
      Topology.IsQuotientMap p ∧ IsProperMap p ∧ (∀ u v, p u = p v ↔ ∃ g : W, g • v = u) ∧
      p ⁻¹' S (v0 χ) = Reg cs ∧ (∀ e, e ∈ Reg cs ↔ ∀ w : W, w • e = e → w = 1) ∧ IsPathConnected (Reg cs) ∧
      ∃ h : Set.MapsTo p (Reg cs) (S (v0 χ)), IsQuotientCoveringMap (h.restrict p (Reg cs) (S (v0 χ))) W ∧ IsCoveringMap (h.restrict p (Reg cs) (S (v0 χ)))) ∧
    ((∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ i j, v0 χ i j = if M i j = 3 then (if χ.colour i = false then 1 else -1) else 0)

end CLCHART

namespace CLCHART

section BRproof

theorem mem_Hhalf (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I) ∈ Hhalf ↔ 0 < b ∨ b = 0 ∧ 0 < a := by
  have him : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
  have hre : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
  generalize ((a : ℂ) + (b : ℂ) * Complex.I) = z at him hre
  subst him hre
  unfold Hhalf
  rw [Set.mem_ofPred_eq, Complex.arg_nonneg_iff, lt_iff_le_and_ne, ne_eq, ne_eq, Complex.arg_eq_pi_iff]
  constructor
  · rintro ⟨h0, h1, -, h2⟩
    rcases h1.eq_or_lt with h | h
    · right
      refine ⟨h.symm, ?_⟩
      by_contra hc
      rcases (not_lt.1 hc).eq_or_lt with h3 | h3
      · exact h0 (Complex.ext h3 h.symm)
      · exact h2 ⟨h3, h.symm⟩
    · exact Or.inl h
  · rintro (h | ⟨h, h'⟩)
    · exact ⟨fun hz => by rw [hz] at h; simp at h, h.le, Complex.arg_le_pi _, fun hz => by linarith [hz.2]⟩
    · exact ⟨fun hz => by rw [hz] at h'; simp at h', h.ge, Complex.arg_le_pi _, fun hz => by linarith [hz.1]⟩

theorem mutM_congr {I J : Type} [DecidableEq I] [DecidableEq J] (e : I ≃ J) {v : Matrix I I ℝ} {u : Matrix J J ℝ} (h : ∀ i j, u (e i) (e j) = v i j) (k i j : I) :
    mutM u (e k) (e i) (e j) = mutM v k i j := by
  unfold mutM; simp only [h, e.injective.eq_iff]

theorem mutT_congr {I J : Type} [DecidableEq I] [DecidableEq J] (e : I ≃ J) {v : Matrix I I ℝ} {u : Matrix J J ℝ} (h : ∀ i j, u (e i) (e j) = v i j) (k : I) {w : I → ℝ} {z : J → ℝ}
    (hw : ∀ i, z (e i) = w i) (j : I) : mutT u (e k) z (e j) = mutT v k w j := by
  unfold mutT; simp only [h, hw, e.injective.eq_iff]

variable (A : TropAtlas) {I : Type} [DecidableEq I] {v₀ : Matrix I I ℝ} {s₀ : A.V} (e : I ≃ A.I s₀) (he : ∀ i j, A.v s₀ (e i) (e j) = v₀ i j)

include he in
theorem reach_vertex {v : Matrix I I ℝ} {φ : (I → ℝ) → (I → ℝ)} (h : Reach v₀ v φ) :
    ∃ (s : A.V) (f : I ≃ A.I s), (∀ i j, A.v s (f i) (f j) = v i j) ∧ ∀ w : A.I s₀ → ℝ, ∀ i, A.φ s₀ s w (f i) = φ (fun i => w (e i)) i := by
  induction h with
  | base => exact ⟨s₀, e, he, fun w i => by rw [A.φ_self]; rfl⟩
  | @step v φ k _ ih =>
    obtain ⟨s, f, h1, h2⟩ := ih
    let _ := A.dec
    refine ⟨A.tgt s (f k), f.trans (A.ρ s (f k)), fun i j => ?_, fun w i => ?_⟩
    · show A.v _ (A.ρ s (f k) (f i)) (A.ρ s (f k) (f j)) = _
      rw [A.mut_v]; exact mutM_congr f h1 k i j
    · show A.φ _ _ w (A.ρ s (f k) (f i)) = _
      rw [← A.φ_comp s₀ s, A.mut_φ]
      exact mutT_congr f h1 k (h2 w) i

include he in
theorem vertex_reach (s : A.V) :
    ∃ (v : Matrix I I ℝ) (φ : (I → ℝ) → (I → ℝ)) (f : I ≃ A.I s), Reach v₀ v φ ∧ (∀ i j, A.v s (f i) (f j) = v i j) ∧ ∀ w : A.I s₀ → ℝ, ∀ i, A.φ s₀ s w (f i) = φ (fun i => w (e i)) i := by
  induction A.conn s₀ s with
  | refl => exact ⟨v₀, id, e, .base, he, fun w i => by rw [A.φ_self]; rfl⟩
  | @tail s t _ hst ih =>
    obtain ⟨m, rfl⟩ := hst
    obtain ⟨v, φ, f, h0, h1, h2⟩ := ih
    obtain ⟨k, rfl⟩ := f.surjective m
    let _ := A.dec
    refine ⟨_, _, f.trans (A.ρ s (f k)), .step k h0, fun i j => ?_, fun w i => ?_⟩
    · show A.v _ (A.ρ s (f k) (f i)) (A.ρ s (f k) (f j)) = _
      rw [A.mut_v]; exact mutM_congr f h1 k i j
    · show A.φ _ _ w (A.ρ s (f k) (f i)) = _
      rw [← A.φ_comp s₀ s, A.mut_φ]
      exact mutT_congr f h1 k (h2 w) i

include he in
theorem atlas_S : Function.Bijective (fun x : A.X => fun i => x.1 s₀ (e i)) ∧
    ∀ p : A.X × A.X, p ∈ A.S ↔ ((fun i => p.1.1 s₀ (e i), fun i => p.2.1 s₀ (e i)) : (I → ℝ) × (I → ℝ)) ∈ S v₀ := by
  refine ⟨⟨fun x y h => Subtype.ext (funext fun s => ?_), fun w => ?_⟩, fun p => ⟨fun ⟨a, ha⟩ => ?_, fun ⟨v, φ, h, hp⟩ => ?_⟩⟩
  · have : x.1 s₀ = y.1 s₀ := funext fun j => by simpa using congrFun h (e.symm j)
    rw [x.2 s₀ s, y.2 s₀ s, this]
  · refine ⟨⟨fun s => A.φ s₀ s fun j => w (e.symm j), fun s t => (A.φ_comp _ _ _ _).symm⟩, funext fun i => ?_⟩
    show A.φ s₀ s₀ _ (e i) = w i
    rw [A.φ_self]; simp
  · obtain ⟨v, φ, f, h0, -, h2⟩ := vertex_reach A e he a
    refine ⟨v, φ, h0, fun i => ?_⟩
    have := ha (f i)
    rwa [p.1.2 s₀ a, p.2.2 s₀ a, h2, h2] at this
  · obtain ⟨s, f, -, h2⟩ := reach_vertex A e he h
    refine ⟨s, fun j => ?_⟩
    obtain ⟨i, rfl⟩ := f.surjective j
    rw [p.1.2 s₀ s, p.2.2 s₀ s, h2, h2]
    exact hp i

end BRproof

end CLCHART

namespace CLCHART

open F1 F16 F74 CLJUMP CLSTAB

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance] XiVtx.linearOrder

theorem two_sub {U I : Type} [AddCommGroup U] [Module ℝ U] [Fintype I] (f h : I → U) (y x y' x' : I → ℝ) :
    ∑ i, (y - y') i • f i + ∑ i, (x - x') i • h i = (∑ i, y i • f i + ∑ i, x i • h i) - (∑ i, y' i • f i + ∑ i, x' i • h i) := by
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; abel

theorem two_add {U I : Type} [AddCommGroup U] [Module ℝ U] [Fintype I] (f h : I → U) (y x y' x' : I → ℝ) :
    ∑ i, (y + y') i • f i + ∑ i, (x + x') i • h i = (∑ i, y i • f i + ∑ i, x i • h i) + (∑ i, y' i • f i + ∑ i, x' i • h i) := by
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

theorem two_smul' {U I : Type} [AddCommGroup U] [Module ℝ U] [Fintype I] (f h : I → U) (c : ℝ) (y x : I → ℝ) :
    ∑ i, (c • y) i • f i + ∑ i, (c • x) i • h i = c • (∑ i, y i • f i + ∑ i, x i • h i) := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_add]

section Core

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "β" => F16.CoxeterMatrix.geometricForm M

/-- the first cluster: the negative simple roots -/
noncomputable def O (i : B) : B →₀ ℝ := -simpleRoot i

theorem lists_O : Lists χ (O (B := B)) := ⟨(L73W.init_enum cs χ).inj, (L73W.init_enum cs χ).cluster⟩

theorem v0_eq (i j : B) : v0 χ i j = L73W.clExch cs χ (O (B := B)) j i := by
  unfold O
  rw [L73W.init_exch cs χ j i]
  simp only [F16.Glue.geometricForm_simpleRoot_simpleRoot, M.symmetric j i]
  unfold v0
  cases χ.colour i <;> cases χ.colour j <;> simp

/-- the transposed exchange matrix mutates by the rule of Bridgeland and Ruddat -/
theorem mut_exch {a a' : B → B →₀ ℝ} {k : B} (hM : IsIrreducible M) (hf : IsFlipAt χ a a' k) (i j : B) :
    L73W.clExch cs χ a' j i = mutM (fun i j => L73W.clExch cs χ a j i) k i j := by
  have h := (L73W.cluster_flip cs χ hM (isEnum cs χ hf.1) (isEnum cs χ hf.2.1) k hf.2.2.1 hf.2.2.2).1 j i
  rw [h]
  unfold mutM
  simp only [or_comm (a := j = k)]
  split_ifs with h1 h2 h3
  · rfl
  · rw [posPart_eq_self.2 h2.1, posPart_eq_self.2 h2.2, negPart_eq_zero.2 h2.1, negPart_eq_zero.2 h2.2]; ring
  · rw [posPart_eq_zero.2 h3.1, posPart_eq_zero.2 h3.2, negPart_eq_neg.2 h3.1, negPart_eq_neg.2 h3.2]; ring
  · rcases le_total 0 (L73W.clExch cs χ a k i) with h4 | h4 <;> rcases le_total 0 (L73W.clExch cs χ a j k) with h5 | h5
    · exact absurd ⟨h4, h5⟩ h2
    · rw [posPart_eq_zero.2 h5, negPart_eq_zero.2 h4]; ring
    · rw [posPart_eq_zero.2 h4, negPart_eq_zero.2 h5]; ring
    · exact absurd ⟨h4, h5⟩ h3

include hM in
/-- the chart coordinates change by the tropical mutation of Bridgeland and Ruddat -/
theorem mut_Q {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {φ : (B →₀ ℝ) →₀ ℝ} (hφ : Trop cs χ φ) :
    Q cs χ a' φ = mutT (fun i j => L73W.clExch cs χ a j i) k (Q cs χ a φ) := by
  obtain ⟨h1, h2⟩ := Q_flip cs χ hM hf hφ
  funext i
  unfold mutT
  by_cases hi : i = k
  · rw [ite_eq_left hi, hi, h1]
  rw [ite_eq_right hi]
  rcases le_total 0 (Q cs χ a φ k) with h | h
  · rw [h2 1 (Or.inl rfl) (by linarith) i hi, max_eq_right h, max_eq_left (by linarith : -Q cs χ a φ k ≤ 0), one_mul]
    split_ifs with h3
    · rw [max_eq_left h3]
    · rw [max_eq_right (not_le.1 h3).le]; ring
  · rw [h2 (-1) (Or.inr rfl) (by linarith) i hi, max_eq_left h, max_eq_right (by linarith : 0 ≤ -Q cs χ a φ k)]
    split_ifs with h3
    · rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith [not_le.1 h3])]; ring

include hM in
/-- each word of mutations is a path of clusters -/
theorem reach_list {v : Matrix B B ℝ} {f : (B → ℝ) → (B → ℝ)} (h : Reach (v0 χ) v f) :
    ∃ a, Lists χ a ∧ (∀ i j, v i j = L73W.clExch cs χ a j i) ∧ ∀ φ, Trop cs χ φ → f (Q cs χ O φ) = Q cs χ a φ := by
  induction h with
  | base => exact ⟨O, lists_O cs χ, v0_eq cs χ, fun _ _ => rfl⟩
  | @step v f k _ ih =>
    obtain ⟨a, ha, h1, h2⟩ := ih
    obtain ⟨a', hf⟩ := flip_exists cs χ hM ha k
    have hv : v = fun i j => L73W.clExch cs χ a j i := funext fun i => funext fun j => h1 i j
    refine ⟨a', hf.2.1, fun i j => ?_, fun φ hφ => ?_⟩
    · rw [mut_exch cs χ hM hf, hv]
    · rw [mut_Q cs χ hM hf hφ, Function.comp, h2 φ hφ, hv]

include hM in
/-- each cluster is reached by a word of mutations, up to the numbering -/
theorem list_reach {a : B → B →₀ ℝ} (ha : Lists χ a) :
    ∃ v f, ∃ p : B ≃ B, Reach (v0 χ) v f ∧ ∀ φ, Trop cs χ φ → ∀ i, Q cs χ a φ i = f (Q cs χ O φ) (p i) := by
  obtain ⟨w, e, hp, he⟩ := L73W.enum_path cs χ (isEnum cs χ (lists_O cs χ)) ha.2
  have hE : Lists χ e ∧ ∃ f, Reach (v0 χ) (fun i j => L73W.clExch cs χ e j i) f ∧ ∀ φ, Trop cs χ φ → f (Q cs χ O φ) = Q cs χ e φ := by
    clear he
    induction hp with
    | nil =>
      refine ⟨lists_O cs χ, id, ?_, fun _ _ => rfl⟩
      rw [show (fun i j => L73W.clExch cs χ (O (B := B)) j i) = v0 χ from funext fun i => funext fun j => (v0_eq cs χ i j).symm]
      exact .base
    | @snoc w b k c _ h ih =>
      obtain ⟨hb, f, h1, h2⟩ := ih
      have hf : IsFlipAt χ b c k := ⟨hb, ⟨h.2.1.1, h.2.1.2⟩, h.2.2.1, h.2.2.2⟩
      refine ⟨hf.2.1, mutT (fun i j => L73W.clExch cs χ b j i) k ∘ f, ?_, fun φ hφ => ?_⟩
      · rw [show (fun i j => L73W.clExch cs χ c j i) = mutM (fun i j => L73W.clExch cs χ b j i) k from funext fun i => funext fun j => mut_exch cs χ hM hf i j]
        exact .step k h1
      · rw [mut_Q cs χ hM hf hφ, Function.comp, h2 φ hφ]
  obtain ⟨p, hpe⟩ := L73W.same_image_perm ha.1 he.symm
  obtain ⟨hl, f, h1, h2⟩ := hE
  refine ⟨_, f, p, h1, fun φ hφ i => ?_⟩
  rw [h2 φ hφ, show a = e ∘ p from funext hpe, Q_perm cs χ hM hl]

include hM in
/-- the cluster stability space in the terms of the clusters -/
theorem mem_S {φ ψ : (B →₀ ℝ) →₀ ℝ} (hφ : Trop cs χ φ) (hψ : Trop cs χ ψ) :
    (Q cs χ O φ, Q cs χ O ψ) ∈ S (v0 χ) ↔ ∃ a, Lists χ a ∧ ∀ i, 0 < Q cs χ a ψ i ∨ Q cs χ a ψ i = 0 ∧ 0 < Q cs χ a φ i := by
  constructor
  · rintro ⟨v, f, h, hp⟩
    obtain ⟨a, ha, -, h2⟩ := reach_list cs χ hM h
    refine ⟨a, ha, fun i => ?_⟩
    have := hp i
    rwa [mem_Hhalf, h2 φ hφ, h2 ψ hψ] at this
  · rintro ⟨a, ha, hp⟩
    obtain ⟨v, f, p, h, h2⟩ := list_reach cs χ hM ha
    refine ⟨v, f, h, fun i => ?_⟩
    have := hp (p.symm i)
    rw [h2 φ hφ, h2 ψ hψ, Equiv.apply_symm_apply] at this
    rwa [mem_Hhalf]

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}

theorem pt_vec (g : W) (a b : B → B →₀ ℝ) (r : W) (y x : B → ℝ) : CLSTAB.act cs g (pt cs χ k a b r y x) =
    (vec a y).sum (fun e t => t • xiRay χ k ⟨false, ⟨e, σ g (xv χ e)⟩⟩) + (vec b x).sum (fun e t => t • xiRay χ k ⟨true, ⟨e, σ (g * r) (xv χ e)⟩⟩) := by
  rw [act_pt, sum_lists (fun e => xiRay χ k ⟨false, ⟨e, σ g (xv χ e)⟩⟩), sum_lists (fun e => xiRay χ k ⟨true, ⟨e, σ (g * r) (xv χ e)⟩⟩)]

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

include hM hω hk in
/-- the rays of a chamber are independent -/
theorem pt_inj {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {r : W} (hr : IsTrans χ a b r) (g : W) {y x : B → ℝ} (h : CLSTAB.act cs g (pt cs χ k a b r y x) = 0) : y = 0 ∧ x = 0 := by
  classical
  have hF := (xiFan cs χ hM hω hk).2.2.1 _ (Finset.mem_filter.1 (Fac_facet cs χ hM hω hk ha hb hr g)).1
  have hs := spread (xiRay χ k) (Fac cs χ a b r g) (fun i => ⟨false, ⟨a i, σ g (xv χ (a i))⟩⟩) (fun j => ⟨true, ⟨b j, σ (g * r) (xv χ (b j))⟩⟩)
      (fun i => (mem_F cs χ).2 ⟨⟨i, rfl⟩, rfl⟩) (fun i => (mem_T cs χ).2 ⟨⟨i, rfl⟩, rfl⟩) y x
  rw [act_pt, hs] at h
  have h0 := fun p hp => ROTCM.eq_zero_of hF h (a := p) hp
  constructor
  · funext i
    have := h0 _ ((mem_F cs χ).2 ⟨⟨i, rfl⟩, rfl⟩)
    rw [Finset.sum_eq_single i, ite_eq_left rfl, Finset.sum_eq_zero, add_zero] at this
    · exact this
    · intro j _; rw [ite_eq_right]; intro hc; cases (XiVtx.mk.inj hc).1
    · intro j _ hj; rw [ite_eq_right]; intro hc; exact hj (ha.1 (CPFVtx.mk.inj (XiVtx.mk.inj hc).2).1).symm
    · simp
  · funext i
    have := h0 _ ((mem_T cs χ).2 ⟨⟨i, rfl⟩, rfl⟩)
    rw [Finset.sum_eq_zero, zero_add, Finset.sum_eq_single i, ite_eq_left rfl] at this
    · exact this
    · intro j _ hj; rw [ite_eq_right]; intro hc; exact hj (hb.1 (CPFVtx.mk.inj (XiVtx.mk.inj hc).2).1).symm
    · simp
    · intro j _; rw [ite_eq_right]; intro hc; cases (XiVtx.mk.inj hc).1

include hM hω hk in
/-- (well defined) the two combinations of labels do not depend on the chamber of the point -/
theorem pt_wd {a b a' b' : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {r r' : W} (hr : IsTrans χ a b r) (ha' : Lists χ a') (hb' : Lists χ b') (hr' : IsTrans χ a' b' r')
    {g g' : W} {y x y' x' : B → ℝ} (hy : ∀ i, 0 ≤ y i) (hx : ∀ i, 0 ≤ x i) (hy' : ∀ i, 0 ≤ y' i) (hx' : ∀ i, 0 ≤ x' i)
    (h : CLSTAB.act cs g (pt cs χ k a b r y x) = CLSTAB.act cs g' (pt cs χ k a' b' r' y' x')) : vec a y = vec a' y' ∧ vec b x = vec b' x' := by
  have hF := xiFan cs χ hM hω hk
  obtain ⟨l1, hl1, hs1, hy1, hx1⟩ := pt_sum cs χ (k := k) (a := a) (b := b) (r := r) g hy hx
  obtain ⟨l2, hl2, hs2, -, -⟩ := pt_sum cs χ (k := k) (a := a') (b := b') (r := r') g' hy' hx'
  have hc := (Finset.mem_filter.1 (Fac_facet cs χ hM hω hk ha hb hr g)).1
  have hc' := (Finset.mem_filter.1 (Fac_facet cs χ hM hω hk ha' hb' hr' g')).1
  have hin : ∑ p ∈ Fac cs χ a b r g, l1 p • xiRay χ k p ∈ coneOf (xiRay χ k) (Fac cs χ a' b' r' g') := by
    rw [← hs1, h, hs2]; exact ⟨l2, fun p _ => hl2 p, rfl⟩
  have h1 : ∀ e, vec a y e ≠ 0 → (∃ i, a' i = e) ∧ σ g (xv χ e) = σ g' (xv χ e) := fun e he => by
    obtain ⟨i, rfl⟩ : ∃ i, a i = e := by by_contra hcon; push Not at hcon; exact he (vec_out y hcon)
    rw [vec_apply ha.1] at he
    exact (mem_F cs χ).1 (fan_min hF hc hc' hl1 hin ((mem_F cs χ).2 ⟨⟨i, rfl⟩, rfl⟩) ((lt_of_le_of_ne (hy i) he.symm).trans_le (hy1 i)))
  have h2 : ∀ e, vec b x e ≠ 0 → (∃ i, b' i = e) ∧ σ (g * r) (xv χ e) = σ (g' * r') (xv χ e) := fun e he => by
    obtain ⟨i, rfl⟩ : ∃ i, b i = e := by by_contra hcon; push Not at hcon; exact he (vec_out x hcon)
    rw [vec_apply hb.1] at he
    exact (mem_T cs χ).1 (fan_min hF hc hc' hl1 hin ((mem_T cs χ).2 ⟨⟨i, rfl⟩, rfl⟩) ((lt_of_le_of_ne (hx i) he.symm).trans_le (hx1 i)))
  have e1 := eq_vec ha'.1 fun e he => (h1 e he).1
  have e2 := eq_vec hb'.1 fun e he => (h2 e he).1
  have h3 : CLSTAB.act cs g' (pt cs χ k a' b' r' (fun j => vec a y (a' j)) (fun j => vec b x (b' j))) = CLSTAB.act cs g' (pt cs χ k a' b' r' y' x') := by
    rw [← h, pt_vec, pt_vec, ← e1, ← e2]
    congr 1
    · exact Finset.sum_congr rfl fun e he => by simp only; rw [(h1 e (Finsupp.mem_support_iff.1 he)).2]
    · exact Finset.sum_congr rfl fun e he => by simp only; rw [(h2 e (Finsupp.mem_support_iff.1 he)).2]
  have h4 : CLSTAB.act cs g' (pt cs χ k a' b' r' ((fun j => vec a y (a' j)) - y') ((fun j => vec b x (b' j)) - x')) = 0 := by
    have : pt cs χ k a' b' r' ((fun j => vec a y (a' j)) - y') ((fun j => vec b x (b' j)) - x') = pt cs χ k a' b' r' (fun j => vec a y (a' j)) (fun j => vec b x (b' j)) - pt cs χ k a' b' r' y' x' := by
      unfold pt
      exact two_sub (fun i => xiRay χ k ⟨false, ⟨a' i, xv χ (a' i)⟩⟩) (fun j => xiRay χ k ⟨true, ⟨b' j, σ r' (xv χ (b' j))⟩⟩) _ _ _ _
    rw [this, map_sub, h3, sub_self]
  obtain ⟨h5, h6⟩ := pt_inj cs χ hM hω hk ha' hb' hr' g' h4
  rw [e1, e2, sub_eq_zero.1 h5, sub_eq_zero.1 h6]; exact ⟨rfl, rfl⟩

include hM in
/-- (one orbit) two chambers and points with the same combinations of labels differ by an element of the group -/
theorem pt_orbit {a b a' b' : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {r r' : W} (hr : IsTrans χ a b r) (ha' : Lists χ a') (hb' : Lists χ b') (hr' : IsTrans χ a' b' r')
    {y x y' x' : B → ℝ} (h1 : vec a y = vec a' y') (h2 : vec b x = vec b' x') :
    ∃ g : W, pt cs χ k a b r y x = CLSTAB.act cs g (pt cs χ k a' b' r' y' x') := by
  classical
  have hone : ∀ v, CLSTAB.act cs 1 v = v := fun v => by unfold CLSTAB.act; rw [LinearMap.prodMap_apply, map_one]; rfl
  let τ : Finset (B →₀ ℝ) := (vec a y).support
  have hsup : ∀ {c : B → B →₀ ℝ} {z : B → ℝ}, vec a y = vec c z → Has c τ := fun {c z} h e he => by
    have := Finsupp.mem_support_iff.1 he
    rw [h] at this; by_contra hc; push Not at hc; exact this (vec_out z hc)
  obtain ⟨g, r1, hr1, hgf, hgr⟩ : ∃ g r1, IsTrans χ a' b r1 ∧ (∀ e ∈ τ, σ g (xv χ e) = xv χ e) ∧ g * r1 = r := by
    refine star_ind cs χ hM (τ := τ) (fun a => ∃ g r', IsTrans χ a b r' ∧ (∀ e ∈ τ, σ g (xv χ e) = xv χ e) ∧ g * r' = r) (fun a e _ ⟨g, r', h1, h2⟩ => ⟨g, r', by simpa using trans_perm cs χ h1 e (Equiv.refl B), h2⟩)
      (fun a a' m hf hm _ hH _ ⟨g, r1, h1, h2, h3⟩ => ?_) ha (hsup rfl) ⟨1, r, hr, fun e _ => by rw [map_one]; rfl, one_mul r⟩ ha' (hsup h1)
    obtain ⟨r2, hr2, -⟩ := trans_exists cs χ hM hf.2.1 hb
    obtain ⟨R, hR, -⟩ := dual_exists cs χ hM hf.1
    refine ⟨g * (r1 * r2⁻¹), r2, hr2, fun e he => ?_, by rw [← h3]; group⟩
    rcases jump cs χ hM hf hb hR h1 hr2 with ⟨-, j1⟩ | ⟨-, j1⟩
    · obtain ⟨n, rfl⟩ := hH e he
      have hnm : m ≠ n := fun h => hm (h ▸ he)
      rw [mul_ap, refl_fix cs χ hR hnm (t := r1 * r2⁻¹) (fun v => by rw [mul_ap, j1, ap_inv]), h2 _ he]
    · rw [j1, mul_inv_cancel, mul_one, h2 e he]
  refine ⟨g, ?_⟩
  rw [← hone (pt cs χ k a b r y x), pt_vec, pt_vec, ← h1, ← h2, one_mul]
  congr 1
  · refine Finset.sum_congr rfl fun e he => ?_
    simp only; rw [hgf e he, map_one]; rfl
  · refine Finset.sum_congr rfl fun e he => ?_
    have he := Finsupp.mem_support_iff.1 he
    obtain ⟨j, rfl⟩ : ∃ j, b j = e := by by_contra hc; push Not at hc; exact he (vec_out x hc)
    obtain ⟨j', hj'⟩ : ∃ j', b' j' = b j := by by_contra hc; push Not at hc; rw [h2] at he; exact he (vec_out x' hc)
    simp only
    rw [← hgr, mul_ap, mul_ap, trans_col cs χ hM ha' hb hr1 j]
    conv_rhs => rw [← hj', trans_col cs χ hM ha' hb' hr' j', hj']

end Core

end CLCHART

namespace CLCHART

open F1 F16 F74 CLJUMP CLSTAB

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

attribute [local instance] XiVtx.linearOrder

section Top

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

instance : T2Space (VC cs) := inferInstanceAs (T2Space ((B → ℝ) × (B → ℝ)))

instance : IsTopologicalAddGroup (VC cs) := inferInstanceAs (IsTopologicalAddGroup ((B → ℝ) × (B → ℝ)))

instance : ContinuousSMul ℝ (VC cs) := inferInstanceAs (ContinuousSMul ℝ ((B → ℝ) × (B → ℝ)))

instance : FiniteDimensional ℝ (VC cs) := inferInstanceAs (FiniteDimensional ℝ ((B → ℝ) × (B → ℝ)))

/-- the action as a linear map -/
noncomputable def rho (g : W) : VC cs →ₗ[ℝ] VC cs := (toVC cs).toLinearMap ∘ₗ CLSTAB.act cs g ∘ₗ (toVC cs).symm.toLinearMap

theorem smul_eq (g : W) (e : VC cs) : g • e = rho cs g e := rfl

theorem smul_toVC (g : W) (v : (B →₀ ℝ) × (B →₀ ℝ)) : g • toVC cs v = toVC cs (CLSTAB.act cs g v) := by
  rw [smul_eq]; unfold rho
  simp

theorem cont_smul (g : W) : Continuous fun e : VC cs => g • e := (rho cs g).continuous_of_finiteDimensional

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}

/-- the linear map of a chamber -/
noncomputable def ptL (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (a b : B → B →₀ ℝ) (r g : W) : ((B → ℝ) × (B → ℝ)) →ₗ[ℝ] VC cs where
  toFun z := toVC cs (CLSTAB.act cs g (pt cs χ k a b r z.1 z.2))
  map_add' z z' := by
    rw [← map_add, ← map_add]; congr 2
    unfold pt
    exact two_add (fun i => xiRay χ k ⟨false, ⟨a i, xv χ (a i)⟩⟩) (fun j => xiRay χ k ⟨true, ⟨b j, σ r (xv χ (b j))⟩⟩) _ _ _ _
  map_smul' c z := by
    rw [RingHom.id_apply, ← map_smul, ← map_smul]; congr 2
    unfold pt
    exact two_smul' (fun i => xiRay χ k ⟨false, ⟨a i, xv χ (a i)⟩⟩) (fun j => xiRay χ k ⟨true, ⟨b j, σ r (xv χ (b j))⟩⟩) _ _ _

/-- the linear map of the coordinates of a chamber -/
noncomputable def cfL (a b : B → B →₀ ℝ) : ((B → ℝ) × (B → ℝ)) →ₗ[ℝ] ((B → ℝ) × (B → ℝ)) where
  toFun z := (fun i => ∑ j, z.2 j * col cs χ O (b j) i, fun i => ∑ j, z.1 j * col cs χ O (a j) i)
  map_add' z z' := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [mul_assoc, Finset.mul_sum]

theorem cfL_eq (a b : B → B →₀ ℝ) (z : (B → ℝ) × (B → ℝ)) : cfL cs χ a b z = (Q cs χ O (vec b z.2), Q cs χ O (vec a z.1)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact (Q_vec cs χ O b z.2 i).symm
  · exact (Q_vec cs χ O a z.1 i).symm

include hM in
theorem coord_inj {b : B → B →₀ ℝ} (hb : Lists χ b) {x : B → ℝ} (h : Q cs χ O (vec b x) = 0) : x = 0 := by
  have h1 : vec b x = vec b x⁺ - vec b x⁻ := by
    unfold vec
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finsupp.single_sub, ← Pi.sub_apply, posPart_sub_negPart]
  rw [h1, map_sub, sub_eq_zero] at h
  have h2 := (bij cs χ hM (lists_O cs χ)).1 _ _ (trop_vec cs χ hb (x := x⁺) fun j => posPart_nonneg x j) (trop_vec cs χ hb (x := x⁻) fun j => negPart_nonneg x j) h
  rw [← posPart_sub_negPart x]
  funext j
  have := DFunLike.congr_fun h2 (b j)
  rw [vec_apply hb.1, vec_apply hb.1] at this
  rw [Pi.sub_apply, this, sub_self]; rfl

include hM in
theorem cfL_inj {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) : Function.Injective (cfL cs χ a b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  rw [cfL_eq] at hz
  exact Prod.ext (coord_inj cs χ hM ha (congrArg Prod.snd hz)) (coord_inj cs χ hM hb (congrArg Prod.fst hz))

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

include hM hω hk in
theorem ptL_inj {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {r : W} (hr : IsTrans χ a b r) (g : W) : Function.Injective (ptL cs χ k a b r g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨h1, h2⟩ := pt_inj cs χ hM hω hk ha hb hr g (y := z.1) (x := z.2) ((toVC cs).map_eq_zero_iff.1 hz)
  exact Prod.ext h1 h2

include hM hω hk in
theorem cover (e : VC cs) : ∃ (g : W) (a b : B → B →₀ ℝ) (r : W) (y x : B → ℝ), Lists χ a ∧ Lists χ b ∧ IsTrans χ a b r ∧ (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ x j) ∧
    e = toVC cs (CLSTAB.act cs g (pt cs χ k a b r y x)) := by
  obtain ⟨g, a, b, r, y, x, h1, h2, h3, h4, h5, h6⟩ := cover_pt cs χ hM hω hk ((toVC cs).symm e)
  exact ⟨g, a, b, r, y, x, h1, h2, h3, h4, h5, by rw [← h6, LinearEquiv.apply_symm_apply]⟩

include hM in
theorem window {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) : ∃ G : Matrix B B ℝ, IsWindow χ a b G := (((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a b ha hb).1).exists

include hM in
theorem win_Q {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {G : Matrix B B ℝ} (hG : IsWindow χ a b G) (x : B → ℝ) : (fun i => ∑ j, G i j * x j) = Q cs χ a (vec b x) := funext fun i => by
  rw [Q_vec]; exact Finset.sum_congr rfl fun j _ => by rw [col_win cs χ hM ha hb hG, mul_comm]

include hM in
/-- the map in the terms of the combinations of labels -/
theorem forget_eq {p : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k p) {g : W} {a b : B → B →₀ ℝ} {r : W} {y x : B → ℝ} (ha : Lists χ a) (hb : Lists χ b) (hr : IsTrans χ a b r)
    (hy : ∀ i, 0 ≤ y i) (hx : ∀ j, 0 ≤ x j) : p (toVC cs (CLSTAB.act cs g (pt cs χ k a b r y x))) = (Q cs χ O (vec b x), Q cs χ O (vec a y)) := by
  obtain ⟨G, hG⟩ := window cs χ hM (lists_O cs χ) hb
  obtain ⟨H, hH⟩ := window cs χ hM (lists_O cs χ) ha
  rw [hp g a b r y x G H ha hb hr hy hx hG hH, ← win_Q cs χ hM (lists_O cs χ) hb hG, ← win_Q cs χ hM (lists_O cs χ) ha hH]

include hM hω hk in
theorem forget_unique : ∃! p : VC cs → (B → ℝ) × (B → ℝ), IsForget cs χ k p := by
  choose g a b r y x ha hb hr hy hx he using cover cs χ hM hω hk
  refine ⟨fun e => (Q cs χ O (vec (b e) (x e)), Q cs χ O (vec (a e) (y e))), fun g' a' b' r' y' x' G H ha' hb' hr' hy' hx' hG hH => ?_, fun p hp => funext fun e => ?_⟩
  · obtain ⟨h1, h2⟩ := pt_wd cs χ hM hω hk (ha _) (hb _) (hr _) ha' hb' hr' (hy _) (hx _) hy' hx' ((toVC cs).injective (he (toVC cs (CLSTAB.act cs g' (pt cs χ k a' b' r' y' x'))))).symm
    show (_, _) = _
    rw [h1, h2, ← win_Q cs χ hM (lists_O cs χ) hb' hG, ← win_Q cs χ hM (lists_O cs χ) ha' hH]
  · conv_lhs => rw [he e]
    exact forget_eq cs χ hM hp (ha e) (hb e) (hr e) (hy e) (hx e)

/-- the chambers -/
def Idx : Type := {q : (B → aPos cs) × (B → aPos cs) × W × W // Lists χ (fun i => (q.1 i : B →₀ ℝ)) ∧ Lists χ (fun i => (q.2.1 i : B →₀ ℝ)) ∧ IsTrans χ (fun i => (q.1 i : B →₀ ℝ)) (fun i => (q.2.1 i : B →₀ ℝ)) q.2.2.1}

instance : Finite (Idx cs χ) := inferInstanceAs (Finite {q : (B → aPos cs) × (B → aPos cs) × W × W // _})

/-- the closed orthant -/
def orth : Set ((B → ℝ) × (B → ℝ)) := {z | (∀ i, 0 ≤ z.1 i) ∧ ∀ i, 0 ≤ z.2 i}

omit [Fintype B] [DecidableEq B] in
theorem orth_closed : IsClosed (orth (B := B)) := by
  have : orth (B := B) = Set.Ici 0 := by ext z; exact Iff.rfl
  rw [this]; exact isClosed_Ici

include hM hω hk in
theorem main_top {p : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k p) : Continuous p ∧ IsProperMap p ∧ Function.Surjective p := by
  have hdim : ∀ q : Idx cs χ, ∃ T : ((B → ℝ) × (B → ℝ)) ≃ₗ[ℝ] VC cs, ∀ z, T z = ptL cs χ k (fun i => (q.1.1 i : B →₀ ℝ)) (fun i => (q.1.2.1 i : B →₀ ℝ)) q.1.2.2.1 q.1.2.2.2 z := fun q =>
    ⟨LinearMap.linearEquivOfInjective _ (ptL_inj cs χ hM hω hk q.2.1 q.2.2.1 q.2.2.2 q.1.2.2.2) rfl, fun z => rfl⟩
  have hdim' : ∀ q : Idx cs χ, ∃ P : ((B → ℝ) × (B → ℝ)) ≃ₗ[ℝ] ((B → ℝ) × (B → ℝ)), ∀ z, P z = cfL cs χ (fun i => (q.1.1 i : B →₀ ℝ)) (fun i => (q.1.2.1 i : B →₀ ℝ)) z := fun q =>
    ⟨LinearMap.linearEquivOfInjective _ (cfL_inj cs χ hM q.2.1 q.2.2.1) rfl, fun z => rfl⟩
  choose T hT using hdim
  choose P hP using hdim'
  have hpT : ∀ q, ∀ z ∈ orth (B := B), p (T q z) = P q z := fun q z hz => by
    rw [hT, hP, cfL_eq]; exact forget_eq cs χ hM hp q.2.1 q.2.2.1 q.2.2.2 hz.1 hz.2
  have hTc : ∀ q, Continuous (T q) := fun q => (T q).toLinearMap.continuous_of_finiteDimensional
  have hTc' : ∀ q, Continuous (T q).symm := fun q => (T q).symm.toLinearMap.continuous_of_finiteDimensional
  have hPc : ∀ q, Continuous (P q) := fun q => (P q).toLinearMap.continuous_of_finiteDimensional
  have hPc' : ∀ q, Continuous (P q).symm := fun q => (P q).symm.toLinearMap.continuous_of_finiteDimensional
  have hcov : ∀ e, ∃ q, (T q).symm e ∈ orth (B := B) := fun e => by
    obtain ⟨g, a, b, r, y, x, ha, hb, hr, hy, hx, he⟩ := cover cs χ hM hω hk e
    obtain ⟨q, hq⟩ : ∃ q : Idx cs χ, ptL cs χ k (fun i => (q.1.1 i : B →₀ ℝ)) (fun i => (q.1.2.1 i : B →₀ ℝ)) q.1.2.2.1 q.1.2.2.2 (y, x) = e :=
      ⟨⟨(fun i => ⟨a i, mem_ap cs χ ha i⟩, fun i => ⟨b i, mem_ap cs χ hb i⟩, r, g), ha, hb, hr⟩, he.symm⟩
    refine ⟨q, ?_⟩
    have : (T q).symm e = (y, x) := (LinearEquiv.symm_apply_eq _).2 (hq.symm.trans (hT q (y, x)).symm)
    rw [this]; exact ⟨hy, hx⟩
  have hcont : Continuous p := by
    refine (locallyFinite_of_finite fun q => (T q).symm ⁻¹' orth (B := B)).continuous (Set.eq_univ_of_forall fun e => ?_) (fun q => orth_closed.preimage (hTc' q)) fun q => ?_
    · obtain ⟨q, hq⟩ := hcov e; exact Set.mem_iUnion.2 ⟨q, hq⟩
    · refine ((hPc q).comp (hTc' q)).continuousOn.congr fun e he => ?_
      have := hpT q _ he
      rwa [LinearEquiv.apply_symm_apply] at this
  refine ⟨hcont, isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun K hK => ?_⟩, fun s => ?_⟩
  · have : p ⁻¹' K = ⋃ q, T q '' (((P q).symm '' K) ∩ orth (B := B)) := by
      ext e
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro he
        obtain ⟨q, hq⟩ := hcov e
        have h1 := hpT q _ hq
        rw [LinearEquiv.apply_symm_apply] at h1
        exact ⟨q, (T q).symm e, ⟨⟨p e, he, by rw [h1, LinearEquiv.symm_apply_apply]⟩, hq⟩, by simp⟩
      · rintro ⟨q, z, ⟨⟨s, hs, rfl⟩, hz⟩, rfl⟩
        rw [hpT q _ hz, LinearEquiv.apply_symm_apply]; exact hs
    rw [this]
    exact isCompact_iUnion fun q => ((hK.image (hPc' q)).inter_right orth_closed).image (hTc q)
  · obtain ⟨φ, hφ, h1⟩ := (bij cs χ hM (lists_O cs χ)).2 s.1
    obtain ⟨ψ, hψ, h2⟩ := (bij cs χ hM (lists_O cs χ)).2 s.2
    obtain ⟨h3, b, hb, h4⟩ := hφ
    obtain ⟨h5, a, ha, h6⟩ := hψ
    obtain ⟨r, hr, -⟩ := trans_exists cs χ hM ha hb
    refine ⟨toVC cs (CLSTAB.act cs 1 (pt cs χ k a b r (fun j => ψ (a j)) fun j => φ (b j))), ?_⟩
    rw [forget_eq cs χ hM hp ha hb hr (fun i => h5 _) (fun i => h3 _), ← eq_vec hb.1 h4, ← eq_vec ha.1 h6, h1, h2]

include hM hω hk in
theorem fibres {p : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k p) (u v : VC cs) : p u = p v ↔ ∃ g : W, g • v = u := by
  obtain ⟨g', a', b', r', y', x', ha', hb', hr', hy', hx', rfl⟩ := cover cs χ hM hω hk v
  constructor
  · obtain ⟨g, a, b, r, y, x, ha, hb, hr, hy, hx, rfl⟩ := cover cs χ hM hω hk u
    rw [forget_eq cs χ hM hp ha hb hr hy hx, forget_eq cs χ hM hp ha' hb' hr' hy' hx']
    intro h
    have hi := (bij cs χ hM (lists_O cs χ)).1
    have h1 := hi _ _ (trop_vec cs χ hb hx) (trop_vec cs χ hb' hx') (congrArg Prod.fst h)
    have h2 := hi _ _ (trop_vec cs χ ha hy) (trop_vec cs χ ha' hy') (congrArg Prod.snd h)
    obtain ⟨m, hm⟩ := pt_orbit cs χ hM (k := k) ha hb hr ha' hb' hr' h2 h1
    refine ⟨g * m * g'⁻¹, ?_⟩
    rw [smul_toVC, ← act_mul, hm, ← act_mul, inv_mul_cancel_right]
  · rintro ⟨g, rfl⟩
    rw [smul_toVC, ← act_mul, forget_eq cs χ hM hp ha' hb' hr' hy' hx', forget_eq cs χ hM hp ha' hb' hr' hy' hx']

theorem reg_smul_iff (g : W) (e : VC cs) : g • e ∈ Reg cs ↔ e ∈ Reg cs :=
  ⟨fun h => by have := reg_smul cs g⁻¹ h; rwa [inv_smul_smul] at this, reg_smul cs g⟩

include hM hω hk in
/-- the free points of an adapted chart -/
theorem adapted_reg {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {r : W} (hr : IsTrans χ a b r) {y x : B → ℝ} (hy : ∀ i, 0 ≤ y i) (hx : ∀ j, 0 ≤ x j)
    (had : ∀ i, y i = 0 → 0 ≤ Q cs χ a (vec b x) i) :
    (toVC cs (pt cs χ k a b r y x) ∈ Reg cs ↔ ¬ ∃ i, y i = 0 ∧ Q cs χ a (vec b x) i = 0) ∧
    ((∀ w : W, w • toVC cs (pt cs χ k a b r y x) = toVC cs (pt cs χ k a b r y x) → w = 1) ↔ ¬ ∃ i, y i = 0 ∧ Q cs χ a (vec b x) i = 0) := by
  obtain ⟨G, hG⟩ := window cs χ hM ha hb
  obtain ⟨R, hR, -⟩ := dual_exists cs χ hM ha
  have hq : ∀ i, ∑ j, G i j * x j = Q cs χ a (vec b x) i := congrFun (win_Q cs χ hM ha hb hG x)
  obtain ⟨-, -, -, h1, h2⟩ := (unitProof_CLSTAB B W M cs hM χ ω hω k hk).2.2.2.2.2 a b r y x G R ha hb hr hG hR hy hx (by simpa only [hq] using had)
  simp only [hq] at h1 h2
  rw [← h1]
  refine ⟨?_, ?_⟩
  · unfold Reg
    simp only [Set.mem_ofPred_eq, smul_toVC, ne_eq, (toVC cs).injective.eq_iff]
    push Not; rfl
  · rw [h1, ← h2]
    simp only [smul_toVC, (toVC cs).injective.eq_iff]
    push Not
    exact ⟨fun h w hw hc => hw (h w hc), fun h w hc => by by_contra hw; exact h w hw hc⟩

include hM hω hk in
theorem preimage_S {p : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k p) (e : VC cs) : (p e ∈ S (v0 χ) ↔ e ∈ Reg cs) ∧ (e ∈ Reg cs ↔ ∀ w : W, w • e = e → w = 1) := by
  obtain ⟨g, c, b, r0, y0, x, hc, hb, hr0, hy0, hx, rfl⟩ := cover cs χ hM hω hk e
  obtain ⟨g', a, r, y, ha, hr, hy, -, -, had, h⟩ := adapt_pt cs χ hM (k := k) hc hb hr0 hy0 hx
  rw [h, ← act_mul]
  generalize g * g' = m
  obtain ⟨h1, h2⟩ := adapted_reg cs χ hM hω hk ha hb hr hy hx had
  have hself : ∀ {c : B → B →₀ ℝ} (_ : Lists χ c) (z : B → ℝ), Q cs χ c (vec c z) = z := fun hc z => funext fun i => by
    rw [Q_vec]; simp only [col_self cs χ hM hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  constructor
  · rw [forget_eq cs χ hM hp ha hb hr hy hx, mem_S cs χ hM (trop_vec cs χ hb hx) (trop_vec cs χ ha hy), ← smul_toVC, reg_smul_iff]
    constructor
    · rintro ⟨c, hc, hs⟩
      have hy' : ∀ i, 0 ≤ Q cs χ c (vec a y) i := fun i => (hs i).elim le_of_lt fun h => h.1.ge
      have e1 : vec a y = vec c (Q cs χ c (vec a y)) := (bij cs χ hM hc).1 _ _ (trop_vec cs χ ha hy) (trop_vec cs χ hc hy') (hself hc _).symm
      obtain ⟨r', hr', -⟩ := trans_exists cs χ hM hc hb
      obtain ⟨m', hm'⟩ := pt_orbit cs χ hM (k := k) ha hb hr hc hb hr' e1 rfl
      rw [hm', ← smul_toVC, reg_smul_iff]
      refine (adapted_reg cs χ hM hω hk hc hb hr' hy' hx fun i hi => ?_).1.2 ?_
      · exact (hs i).elim (fun h => absurd hi h.ne') fun h => h.2.le
      · rintro ⟨i, hi, hi'⟩
        exact (hs i).elim (fun h => h.ne' hi) fun h => h.2.ne' hi'
    · intro hreg
      refine ⟨a, ha, fun i => ?_⟩
      rw [hself ha]
      rcases (hy i).eq_or_lt with h3 | h3
      · exact Or.inr ⟨h3.symm, lt_of_le_of_ne (had i h3.symm) fun h4 => h1.1 hreg ⟨i, h3.symm, h4.symm⟩⟩
      · exact Or.inl h3
  · rw [← smul_toVC, reg_smul_iff, h1, ← h2]
    constructor
    · intro h w hw
      have := h (m⁻¹ * w * m) (by rw [mul_smul, mul_smul, hw, inv_smul_smul])
      have h3 := congrArg (fun z => m * z * m⁻¹) this
      simpa [mul_assoc] using h3
    · intro h w hw
      have := h (m * w * m⁻¹) (by rw [mul_smul, inv_smul_smul, mul_smul, hw])
      have h3 := congrArg (fun z => m⁻¹ * z * m) this
      simpa [mul_assoc] using h3

end Top

end CLCHART

namespace CLCHART

open F1 F16 F74 CLJUMP CLSTAB

open FANCHAR (Lists IsWindow)

open Topology

section Final

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- multiplication by `i` -/
noncomputable def J : VC cs →ₗ[ℝ] VC cs :=
  (toVC cs).toLinearMap ∘ₗ ((-LinearMap.snd ℝ (B →₀ ℝ) (B →₀ ℝ)).prod (LinearMap.fst ℝ (B →₀ ℝ) (B →₀ ℝ))) ∘ₗ (toVC cs).symm.toLinearMap

theorem J_J (e : VC cs) : J cs (J cs e) = -e := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  unfold J
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.prod_apply]
  rw [← map_neg]; rfl

theorem J_rho (g : W) (e : VC cs) : rho cs g (J cs e) = J cs (rho cs g e) := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  unfold J rho CLSTAB.act
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.prod_apply, LinearMap.prodMap_apply]
  exact congrArg (toVC cs) (Prod.ext (map_neg _ _) rfl)

/-- a complex line that starts at a point that is not fixed meets the fixed space of `t` in at most one point -/
theorem line_once {t : W} {u d : VC cs} (hu : t • u ≠ u) : {z : ℂ | t • (u + z.re • d + z.im • J cs d) = u + z.re • d + z.im • J cs d}.Subsingleton := by
  intro z hz z' hz'
  by_contra hne
  let D : VC cs →ₗ[ℝ] VC cs := rho cs t - LinearMap.id
  have hDJ : ∀ e, D (J cs e) = J cs (D e) := fun e => by simp only [D, LinearMap.sub_apply, LinearMap.id_apply, J_rho, map_sub]
  have h0 : ∀ z : ℂ, t • (u + z.re • d + z.im • J cs d) = u + z.re • d + z.im • J cs d → D u + z.re • D d + z.im • J cs (D d) = 0 := fun z hz => by
    rw [smul_eq] at hz
    have : D (u + z.re • d + z.im • J cs d) = 0 := by simp only [D, LinearMap.sub_apply, LinearMap.id_apply, hz, sub_self]
    rwa [map_add, map_add, map_smul, map_smul, hDJ] at this
  have h1 := h0 z hz
  have h2 := h0 z' hz'
  obtain ⟨s, hs⟩ : ∃ s, s = z.re - z'.re := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = z.im - z'.im := ⟨_, rfl⟩
  have h3 : s • D d + m • J cs (D d) = 0 := by
    have : s • D d + m • J cs (D d) = (D u + z.re • D d + z.im • J cs (D d)) - (D u + z'.re • D d + z'.im • J cs (D d)) := by rw [hs, hm]; module
    rw [this, h1, h2, sub_self]
  have h4 : s • J cs (D d) - m • D d = 0 := by
    have := congrArg (J cs) h3
    rw [map_add, map_smul, map_smul, J_J, map_zero, smul_neg] at this
    rw [sub_eq_add_neg]; exact this
  have h5 : (s ^ 2 + m ^ 2) • D d = 0 := by
    have : (s ^ 2 + m ^ 2) • D d = s • (s • D d + m • J cs (D d)) - m • (s • J cs (D d) - m • D d) := by module
    rw [this, h3, h4, smul_zero, smul_zero, sub_self]
  have h6 : s ^ 2 + m ^ 2 ≠ 0 := fun h => by
    have h7 : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg m]
    have h8 : m = 0 := by nlinarith [sq_nonneg s, sq_nonneg m]
    exact hne (Complex.ext (by linarith) (by linarith))
  have h7 : D d = 0 := (smul_eq_zero.1 h5).resolve_left h6
  rw [h7, map_zero, smul_zero, smul_zero, add_zero, add_zero] at h1
  exact hu (sub_eq_zero.1 h1)

theorem reg_path {u₀ : VC cs} (h0 : u₀ ∈ Reg cs) : IsPathConnected (Reg cs) := by
  refine ⟨u₀, h0, fun {v} hv => ?_⟩
  let f : ℂ → VC cs := fun z => u₀ + z.re • (v - u₀) + z.im • J cs (v - u₀)
  have hf : Continuous f := by
    have h1 : Continuous fun z : ℂ => z.re • (v - u₀) := Complex.continuous_re.smul continuous_const
    have h2 : Continuous fun z : ℂ => z.im • J cs (v - u₀) := Complex.continuous_im.smul continuous_const
    exact (continuous_const.add h1).add h2
  have f0 : f 0 = u₀ := by simp [f]
  have f1 : f 1 = v := by simp [f]
  let bad : Set ℂ := ⋃ t : {t : W // cs.IsReflection t}, {z | t.1 • f z = f z}
  have hbad : bad.Countable := Set.countable_iUnion fun t => (line_once cs (h0 t.1 t.2)).countable
  have hg : ∀ z, z ∈ badᶜ ↔ f z ∈ Reg cs := fun z => by
    simp only [bad, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t.1 t.2⟩
  have hp := Set.Countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) hbad
  obtain ⟨γ, hγ⟩ := hp.joinedIn 0 ((hg 0).2 (f0 ▸ h0)) 1 ((hg 1).2 (f1 ▸ hv))
  exact ⟨(γ.map hf).cast f0.symm f1.symm, fun t => (hg _).1 (hγ t)⟩

theorem restr_quot {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y} (hc : IsClosedMap p) (hp : Continuous p) (hs : Function.Surjective p) (T : Set Y) (R : Set X) (hR : p ⁻¹' T = R)
    (h : Set.MapsTo p R T) : IsQuotientMap (h.restrict p R T) := by
  subst hR
  have h1 : IsClosedMap (T.restrictPreimage p) := hc.restrictPreimage T
  exact h1.isQuotientMap hp.restrictPreimage (T.restrictPreimage_surjective hs)

theorem v0_simply (hs : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (i j : B) : v0 χ i j = if M i j = 3 then (if χ.colour i = false then 1 else -1) else 0 := by
  unfold v0
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal]; cases χ.colour i <;> simp
  rcases hs i j hij with h | h
  · rw [h]; cases χ.colour i <;> cases χ.colour j <;> simp
  · have hc : χ.colour i ≠ χ.colour j := fun hc => by
      have := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij hc
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h] at this
      norm_num [Real.cos_pi_div_three] at this
    rw [h]
    cases h1 : χ.colour i <;> cases h2 : χ.colour j <;> simp_all [Real.cos_pi_div_three]

end Final

theorem unitProof_CLCHART : UNIT_CLCHART := by
  refine ⟨fun A I _ v₀ s₀ e he => atlas_S A e he, fun B W _ _ M _ _ cs hM χ ω hω k hk => ⟨forget_unique cs χ hM hω hk, fun p hp => ?_, v0_simply cs χ⟩⟩
  obtain ⟨hc, hpr, hs⟩ := main_top cs χ hM hω hk hp
  have hf := fibres cs χ hM hω hk hp
  have hS := preimage_S cs χ hM hω hk hp
  have hpre : p ⁻¹' S (v0 χ) = Reg cs := Set.ext fun e => (hS e).1
  have hm : Set.MapsTo p (Reg cs) (S (v0 χ)) := fun e he => (hS e).1.2 he
  have hq := restr_quot hpr.isClosedMap hc hs _ _ hpre hm
  have hcov : IsQuotientCoveringMap (hm.restrict p (Reg cs) (S (v0 χ))) W := by
    refine { toIsQuotientMap := hq, continuous_const_smul := fun g => ?_, apply_eq_iff_mem_orbit := fun {u v} => ?_, disjoint := fun e => ?_ }
    · exact ((cont_smul cs g).comp continuous_subtype_val).subtype_mk _
    · rw [Subtype.ext_iff]
      refine (hf u.1 v.1).trans ?_
      exact ⟨fun ⟨g, hg⟩ => ⟨g, Subtype.ext hg⟩, fun ⟨g, hg⟩ => ⟨g, congrArg Subtype.val hg⟩⟩
    · have hfree := (hS e.1).2.1 e.2
      have h1 : ∀ g : W, ∃ N ∈ 𝓝 e, g ≠ 1 → ∀ u ∈ N, g • u ∉ N := fun g => by
        by_cases hg : g = 1
        · exact ⟨Set.univ, Filter.univ_mem, fun h => absurd hg h⟩
        have hne : g • e ≠ e := fun h => hg (hfree g (congrArg Subtype.val h))
        obtain ⟨U, V, hU, hV, heU, heV, hd⟩ := t2_separation hne
        have hcg : Continuous fun u : Reg cs => g • u := ((cont_smul cs g).comp continuous_subtype_val).subtype_mk _
        exact ⟨V ∩ (fun u => g • u) ⁻¹' U, (hV.inter (hU.preimage hcg)).mem_nhds ⟨heV, heU⟩, fun _ u hu hgu => Set.disjoint_left.1 hd hu.2 hgu.1⟩
      choose N hN hN' using h1
      refine ⟨⋂ g, N g, Filter.iInter_mem.2 hN, fun g ⟨u, ⟨w, hw, hwu⟩, hu⟩ => ?_⟩
      by_contra hg
      subst hwu
      exact hN' g hg w (Set.mem_iInter.1 hw g) (Set.mem_iInter.1 hu g)
  obtain ⟨u₀, hu₀⟩ := hs ((0 : B → ℝ), (fun _ => 1 : B → ℝ))
  have h0 : u₀ ∈ Reg cs := (hS u₀).1.1 (by
    rw [hu₀]
    exact ⟨_, _, .base, fun i => (mem_Hhalf _ _).2 (Or.inl one_pos)⟩)
  exact ⟨hpr.isClosedMap.isQuotientMap hc hs, hpr, hf, hpre, fun e => (hS e).2, reg_path cs h0, hm, hcov, hcov.isCoveringMap⟩

end CLCHART
