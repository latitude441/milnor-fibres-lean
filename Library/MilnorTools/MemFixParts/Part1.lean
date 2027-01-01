/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.PureMinusOne
public import Library.ParkingComplex.Step81.Main

@[expose] public section

/-!
# The sum of the two face-size bounds, and the dimension of the orbit-face complexes

HAND PROOF. `D` is a connected diagram of a finite Coxeter group with the colour classes `J`, `K`. For `v ∈ W_D` let `n(v; J)` be the maximum, over the conjugates `w` of `v`, of the number of the positive roots `a` that are orthogonal to all `α_k`, `k ∈ K`, and whose `J`-part satisfies `w(a_J) = -a_J`. A normal form of `y` is a conjugate `t ∈ W_L` whose fixed space is the orthogonal space of the roots of `L`. Its value is `r(y; J) = |J ∖ L| + ∑ n(t_C; J ∩ C)`, the sum over the components `C` of `L`.
1. (`branchLaw`) `2 r(y; J) = dim Fix(y) + dim Fix(-y) + |J| - |K| - ε`, with the fixed spaces taken in the span of `D`. The correction `ε` is `0`, `2` or `-2`. It is not `0` only if the roots orthogonal to both fixed spaces have a component with one node of degree three and three arms of odd length on which `y` acts as an element of its group. The sign depends on the colour of the node of degree three of `D`.
2. Reduction. The dimensions add over the components of `L`. The correction adds too, because a connected finite diagram has at most one node of degree three (`correction_split_at_representative`). So it is sufficient to prove the formula for an elliptic `v`, that is `Fix(v) = 0` (`branchlaw_from_proper_support`).
3. The elliptic cases.
(a) `-1` is not an eigenvalue of `v`. Then `n(v; J) = 0`, because a root in the count gives an eigenvector of `-1`. The rank is even. The diagram is a path or has one node of degree three, and `|J| - |K|` is counted in each case (`elliptic_law_no_real_eigenspaces`).
(b) `v² = 1`. Then `v = -1`, and `n(v; J)` is `|J|` (`elliptic_law_involution`). In rank `≤ 2` an elliptic `v` is in case (a) or is `-1` (`elliptic_law_rank_le_two`).
(c) `D` is a path. If `-1 ∉ W_D`, all bonds are `3` or the rank is `2` (`path_premise`). The first case is a computation with permutations (`elliptic_law_path`).
(d) `-1 ∈ W_D`. The parabolic formula (`parabolicCountFormula`) says that `n(v; J)` is `0` for odd `h`. For even `h` it is the largest number of nodes of one colour that can be omitted from the support of a conjugate of `-v`. The colour depends on `h` modulo `4`. This gives the law with the correction of `-v`, which is the correction of `v` (`central_elliptic_count`, `correction_central_product`). If the correction can be nonzero, then `D` is not a path, and `h` is not divisible by `4`: a Coxeter element of a simply laced tree is a rational matrix with trace `-1`, and a rational matrix with an even positive power equal to `-1` has trace `0` (`central_branched_order`).
(e) `D` is not a path and `-1 ∉ W_D`. Then `n(v; J) + n(v; K) = dim Fix(-v)` (`noncentral_negative_count`), `n(v; J) - n(v; K) = |J| - |K|` (`noncentral_colour_difference`), and the correction is `0` (`noncentral_elliptic_correction`).
4. (`LSSUMID.unitProof_SUMID`) Add the formulas of step 1 for `J` and for `K`. The corrections cancel (`correction_add_swap`). So `r(y; J) + r(y; K) = dim Fix(y) + dim Fix(-y)`, which is the dimension of the kernel of `y² - 1` in the span of `D` (`squareFixed_finrank`).
5. (`LSSUMFR.unitProof_SUMFR`) The same identity holds for the numbers `ρ_F(u)`, `F = S` or `SR`, of the reflection representation, by a comparison of the definitions.
6. (`dimRho_all`) `dim K(F, u) + 1 = ρ_F(u)`. By induction on the rank, the links of the vertices give `ρ_F(u) ≤ dim K(F, u) + 1` for both `F` (`lower_step`). An imported theorem says that the sum of the two numbers `dim K(F, u) + 1` is at most `dim ker(u² - 1)` (`dim_upper_all`), and this is the sum of the two `ρ_F(u)` by step 5. So both inequalities are equalities.
7. (`L65CT.closed`) So each face of `K(F, u)` has at most `ρ_F(u)` atoms, and some face has exactly `ρ_F(u)` atoms.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace L65C31

open scoped RealInnerProductSpace

section Defs

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The reflection of `V` in the hyperplane orthogonal to `a`: `s_a x = x - (2⟪a,x⟫/⟪a,a⟫) a`. -/
noncomputable def sref (a : V) : Module.End ℝ V where
  toFun x := x - (2 * ⟪a, x⟫ / ⟪a, a⟫) • a
  map_add' x y := by
    simp only [inner_add_right]
    module
  map_smul' c x := by
    simp only [RingHom.id_apply, real_inner_smul_right]
    module

/-- `g ∈ W_S`: `g` is a product of simple reflections `s_{α i}` with `i ∈ S` (each is its own inverse, so these products
form the whole parabolic group `W_S`). -/
def InW {ι : Type} (α : ι → V) (S : Set ι) (g : Module.End ℝ V) : Prop :=
  ∃ l : List ι, (∀ i ∈ l, i ∈ S) ∧ g = (l.map fun i => sref (α i)).prod

/-- The Coxeter diagram of the simple system `α`: distinct nodes `i, j` are joined exactly when `⟪α i, α j⟫ ≠ 0`. -/
def diagram {ι : Type} (α : ι → V) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ⟪α i, α j⟫ ≠ 0
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩
  loopless := by
    constructor
    intro i h
    exact h.1 rfl

/-- Adjacency inside the vertex set `S` (the induced subdiagram of `S`). -/
def AdjIn {ι : Type} (α : ι → V) (S : Set ι) (i j : ι) : Prop := i ∈ S ∧ j ∈ S ∧ (diagram α).Adj i j

/-- `S` is connected: nonempty, and any two of its vertices are joined by a path inside `S`. -/
def Connected {ι : Type} (α : ι → V) (S : Set ι) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, Relation.ReflTransGen (AdjIn α S) i j

/-- `D` is a connected component of `L`: the vertices of `L` joined to some `i ∈ L` by a path inside `L`. -/
def IsComp {ι : Type} (α : ι → V) (L D : Set ι) : Prop :=
  ∃ i ∈ L, D = {j | j ∈ L ∧ Relation.ReflTransGen (AdjIn α L) i j}

/-- `a` is a positive root of the parabolic subsystem of `D`: `a = g (α i)` with `g ∈ W_D`, `i ∈ D`, and `a` a combination of
the simple roots `α i`, `i ∈ D`, with all coefficients `≥ 0`. -/
def IsPosRootIn {ι : Type} (α : ι → V) (D : Finset ι) (a : V) : Prop :=
  (∃ g, InW α (D : Set ι) g ∧ ∃ i ∈ D, a = g (α i)) ∧
  ∃ c : ι → ℝ, a = ∑ i ∈ D, c i • α i ∧ ∀ i ∈ D, 0 ≤ c i

open Classical in
/-- `aX` is the part `a_X` of `a ∈ span Π_D` on the simple roots of `X`: for the coefficients `c` of `a` on `Π_D`
(unique, `α` being linearly independent), `aX = Σ_{i ∈ D, i ∈ X} c_i α_i`. -/
def IsPartOn {ι : Type} (α : ι → V) (D : Finset ι) (X : Set ι) (a aX : V) : Prop :=
  ∃ c : ι → ℝ, a = ∑ i ∈ D, c i • α i ∧ aX = ∑ i ∈ D with i ∈ X, c i • α i

open Classical in
/-- `N_D(w;X)`: the number of positive roots `a` of `D` with `(a, α_k) = 0` for every `k ∈ D \ X` and `w(a_X) = -a_X`. -/
noncomputable def NCount {ι : Type} (α : ι → V) (D : Finset ι) (X : Set ι) (w : Module.End ℝ V) : ℕ :=
  Set.ncard {a : V | IsPosRootIn α D a ∧ (∀ k ∈ D, k ∉ X → ⟪a, α k⟫ = 0) ∧
    ∀ aX, IsPartOn α D X a aX → w aX = -aX}

/-- `w` is `W_S`-conjugate to `u`: `w = g u g⁻¹` for some `g ∈ W_S` (written `w g = g u`; `g` is invertible). -/
def ConjIn {ι : Type} (α : ι → V) (S : Set ι) (u w : Module.End ℝ V) : Prop :=
  ∃ g, InW α S g ∧ w * g = g * u

/-- `n_D(u;X)`: the maximum of `N_D(w;X)` over the `W_D`-conjugacy class of `u`. -/
noncomputable def nMax {ι : Type} (α : ι → V) (D : Finset ι) (X : Set ι) (u : Module.End ℝ V) : ℕ :=
  sSup {N : ℕ | ∃ w, ConjIn α (D : Set ι) u w ∧ N = NCount α D X w}

/-- `(L, t)` is a normal form of `u ∈ W_C`: `L ⊆ C`, `t` is `W_C`-conjugate to `u`, `t ∈ W_L`, and
`Fix(t) = (span Π_L)^⊥`. -/
def IsNormalForm {ι : Type} (α : ι → V) (C L : Finset ι) (u t : Module.End ℝ V) : Prop :=
  L ⊆ C ∧ ConjIn α (C : Set ι) u t ∧ InW α (L : Set ι) t ∧
  ∀ v : V, t v = v ↔ ∀ i ∈ L, ⟪α i, v⟫ = 0

/-- `r` is the value `r_C(u;X)` at the normal form `(L, t)`: `r = |X \ L| + Σ_D n_D(t_D; X ∩ D)` over the connected
components `D` of `L` (listed by `comps`), `t_D ∈ W_D` the `D`-part of `t` (it acts as `t` on `span Π_D`). -/
def RValueAt {ι : Type} [DecidableEq ι] (α : ι → V) (X : Finset ι) (L : Finset ι) (t : Module.End ℝ V) (r : ℕ) : Prop :=
  ∃ (comps : Finset (Finset ι)) (tD : Finset ι → Module.End ℝ V),
    (∀ D : Finset ι, D ∈ comps ↔ IsComp α (L : Set ι) (D : Set ι)) ∧
    (∀ D ∈ comps, InW α (D : Set ι) (tD D) ∧
      ∀ v ∈ Submodule.span ℝ (α '' (D : Set ι)), tD D v = t v) ∧
    r = (X \ L).card + ∑ D ∈ comps, nMax α D ((X ∩ D : Finset ι) : Set ι) (tD D)

end Defs

end L65C31

namespace LSC31U

open L65C31

open scoped RealInnerProductSpace

/-- `X` and `Y` are the two colour classes of `D`: a partition of `D` into two pairwise orthogonal vertex sets. -/
def AreColourClasses {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [DecidableEq ι]
    (α : ι → V) (D X Y : Finset ι) : Prop :=
  X ∪ Y = D ∧ Disjoint X Y ∧
  (∀ i ∈ X, ∀ j ∈ X, ¬ (diagram α).Adj i j) ∧ (∀ i ∈ Y, ∀ j ∈ Y, ¬ (diagram α).Adj i j)

/-- `X` is a colour class of `D`: one of the two classes of a bipartition of `D` into pairwise orthogonal vertex sets. -/
def IsColourClass {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [DecidableEq ι]
    (α : ι → V) (D X : Finset ι) : Prop :=
  ∃ Y : Finset ι, AreColourClasses α D X Y

/-- `w0` is the longest element of `W_D`: `w0 ∈ W_D` and `w0` sends every positive root of `D` to a negative root of `D`. -/
def IsLongestIn {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
    (α : ι → V) (D : Finset ι) (w0 : Module.End ℝ V) : Prop :=
  InW α (D : Set ι) w0 ∧ ∀ a : V, IsPosRootIn α D a → IsPosRootIn α D (-(w0 a))

/-- `τ` is the diagram automorphism of `D` induced by `-w0` on its simple roots: `τ` maps `D` to `D` and `-w0 (α i) = α (τ i)` on `D`. -/
def IsOppositionAuto {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
    (α : ι → V) (D : Finset ι) (w0 : Module.End ℝ V) (τ : ι → ι) : Prop :=
  (∀ i ∈ D, τ i ∈ D) ∧ ∀ i ∈ D, -(w0 (α i)) = α (τ i)

/-- `c` is a Coxeter element of `W_D`: the product of the simple reflections of `D` in some order (each vertex of `D` once). -/
def IsCoxeterElement {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
    (α : ι → V) (D : Finset ι) (c : Module.End ℝ V) : Prop :=
  ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l ↔ i ∈ D) ∧ c = (l.map fun i => sref (α i)).prod

open Classical in
/-- `F*(v; S) := max{|I| : I ⊆ S, some W_D-conjugate w of v has w0 * w ∈ W_{D \ I}}`. -/
noncomputable def FStar {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [DecidableEq ι]
    (α : ι → V) (D : Finset ι) (w0 v : Module.End ℝ V) (S : Finset ι) : ℕ :=
  sSup {k : ℕ | ∃ I : Finset ι, I ⊆ S ∧ ∃ w, ConjIn α (D : Set ι) v w ∧
    InW α ((D \ I : Finset ι) : Set ι) (w0 * w) ∧ k = I.card}

open Classical in
/-- (T8) Parabolic formula: `n_D(v;X) = 0` for odd `h`, `F*(v; Y ∩ Fix(τ))` for `h ≡ 0 (mod 4)`, `F*(v; X ∩ Fix(τ))` for `h ≡ 2 (mod 4)`. -/
def T8Statement : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : Type) [Fintype ι] [DecidableEq ι] (α : ι → V),
    LinearIndependent ℝ α →
    (∀ i, ‖α i‖ = 1) →
    (∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m)) →
    ∀ (D X Y : Finset ι), Connected α (D : Set ι) → AreColourClasses α D X Y →
    ∀ (w0 : Module.End ℝ V) (τ : ι → ι) (c : Module.End ℝ V),
    IsLongestIn α D w0 → IsOppositionAuto α D w0 τ → IsCoxeterElement α D c →
    ∀ v : Module.End ℝ V, InW α (D : Set ι) v →
    (Odd (orderOf c) → nMax α D (X : Set ι) v = 0) ∧
    (orderOf c % 4 = 0 → nMax α D (X : Set ι) v = FStar α D w0 v (Y.filter (fun i => τ i = i))) ∧
    (orderOf c % 4 = 2 → nMax α D (X : Set ι) v = FStar α D w0 v (X.filter (fun i => τ i = i)))

/-- `-1 ∈ W_D`: some element of `W_D` acts as `-1` on `span Π_D`. -/
def HasNegOneIn {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
    (α : ι → V) (D : Finset ι) : Prop :=
  ∃ g, InW α (D : Set ι) g ∧ ∀ v ∈ Submodule.span ℝ (α '' (D : Set ι)), g v = -v

/-- `D` is a path diagram: its vertices can be listed `l = [v_0, ..., v_{m-1}]` without repetition so that two
vertices of `D` are adjacent iff they are consecutive in `l`. -/
def IsPathDiagram {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
    (α : ι → V) (D : Finset ι) : Prop :=
  ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l ↔ i ∈ D) ∧
    ∀ a b : Fin l.length, a.val < b.val → ((diagram α).Adj (l.get a) (l.get b) ↔ a.val + 1 = b.val)

/-- `t` is elliptic on `D`: `Fix(t)` contains no nonzero vector of `span Π_D`. -/
def IsEllipticIn {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
    (α : ι → V) (D : Finset ι) (t : Module.End ℝ V) : Prop :=
  ∀ v ∈ Submodule.span ℝ (α '' (D : Set ι)), t v = v → v = 0

open Classical in
/-- (T9) Equality SWI: `n_D(v;X) - n_D(v;Y) = |X| - |Y|` for elliptic `v` when `D` is a path or `-1` is outside `W_D`. -/
def T9Statement : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : Type) [Fintype ι] [DecidableEq ι] (α : ι → V),
    LinearIndependent ℝ α →
    (∀ i, ‖α i‖ = 1) →
    (∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m)) →
    ∀ (D X Y : Finset ι), Connected α (D : Set ι) → AreColourClasses α D X Y →
    (IsPathDiagram α D ∨ ¬ HasNegOneIn α D) →
    ∀ v : Module.End ℝ V, InW α (D : Set ι) v → IsEllipticIn α D v →
    (nMax α D (X : Set ι) v : ℤ) - (nMax α D (Y : Set ι) v : ℤ) = (X.card : ℤ) - (Y.card : ℤ)

end LSC31U

namespace LSSUMID

open L65C31 LSC31U

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type} {α : ι → V}

noncomputable def colourWord (α : ι → V) (J : Finset ι) : Module.End ℝ V :=
  (J.toList.map (fun i => sref (α i))).prod

abbrev parSpan (α : ι → V) (D : Finset ι) := Submodule.span ℝ (α '' (D : Set ι))

def values [DecidableEq ι] (α : ι → V) (D J : Finset ι) (y : Module.End ℝ V) : Set ℕ :=
  {r | ∃ L t, IsNormalForm α D L y t ∧ RValueAt α J L t r}

/-- A connected standard parabolic with its two colours. All dimensions below
are taken in its simple-root span, including for nonessential ambient actions. -/
structure DiagramData (α : ι → V) [DecidableEq ι] where
  D : Finset ι
  J : Finset ι
  K : Finset ι
  independent : LinearIndependent ℝ α
  unit : ∀ i, ‖α i‖ = 1
  angle : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
    ⟪α i,α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m)
  connected : Connected α (D : Set ι)
  colours : AreColourClasses α D J K

variable [DecidableEq ι]

noncomputable abbrev cox (F : DiagramData α) := colourWord α F.J * colourWord α F.K

noncomputable abbrev fixedWithin (α : ι → V) (D : Finset ι) (y : Module.End ℝ V) : Submodule ℝ V :=
  parSpan α D ⊓ LinearMap.ker (y-1)

noncomputable abbrev fixDim (α : ι → V) (D : Finset ι) (y : Module.End ℝ V) : ℤ :=
  Module.finrank ℝ (fixedWithin α D y)

def correctionRoots (α : ι → V) (D : Finset ι) (y : Module.End ℝ V) : Set V :=
  {a | IsPosRootIn α D a ∧ ∀ z ∈ fixedWithin α D y ⊔ fixedWithin α D (-y), ⟪a,z⟫ = 0}

def simpleRays (R : Set V) : Set V :=
  {a ∈ R | a ∉ Submodule.span NNReal (R \ {a})}

open Classical in
noncomputable def branchNodes {η : Type} (β : η → V) (C : Finset η) : Finset η :=
  C.filter fun i => (C.filter fun j => (diagram β).Adj i j).card = 3

open Classical in
noncomputable def correction (F : DiagramData α) (y : Module.End ℝ V) : ℤ :=
  if ∃ (C : Finset V) (b : V), IsComp (id : V → V) (simpleRays (correctionRoots α F.D y)) C ∧
    b ∈ branchNodes (id : V → V) C ∧
    (∀ A : Finset V, IsComp (id : V → V) (C.erase b : Finset V) A →
      IsPathDiagram (id : V → V) A ∧ Odd A.card) ∧
    ∃ v, InW (id : V → V) (C : Set V) v ∧ ∀ z ∈ Submodule.span ℝ (C : Set V), y z = v z
  then if (F.J ∩ branchNodes α F.D).Nonempty then -2 else 2
  else 0

/-- Claim C3 (the sum identity at one normal form): for every connected bicoloured parabolic `F`, every `y ∈ W_D`, every normal
form `(L, t)` of `y` and the values `r`, `s` of `r_D(y;J)` and `r_D(y;K)` at `(L, t)`, `r + s = dim (span D ∩ ker (y^2 - 1))`. -/
def SUMID : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : Type) [Fintype ι] [DecidableEq ι] (α : ι → V)
    (F : DiagramData α) (y : Module.End ℝ V), InW α (F.D : Set ι) y →
    ∀ (L : Finset ι) (t : Module.End ℝ V), IsNormalForm α F.D L y t →
    ∀ r s : ℕ, RValueAt α F.J L t r → RValueAt α F.K L t s →
      r + s = Module.finrank ℝ (parSpan α F.D ⊓ LinearMap.ker (y * y - 1) : Submodule ℝ V)

def UNIT_SUMID : Prop := SUMID

end LSSUMID

namespace HXSUMIDAux

namespace InvolutionCount

namespace FLK

open Matrix

abbrev Vec (n : ℕ) := Fin n → ℝ

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def form {n : ℕ} (B : Mat n) (x y : Vec n) : ℝ := x ⬝ᵥ (B *ᵥ y)

def root {n : ℕ} (j : Fin n) : Vec n := Pi.single j 1

def IsFinCox {n : ℕ} (B : Mat n) : Prop :=
  B.PosDef ∧ ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ B i j = -Real.sqrt (B i i * B j j) * Real.cos (Real.pi / m) ∧
    (m % 2 = 1 → B i i = B j j)

def IsFinIrr {n : ℕ} (B : Mat n) : Prop :=
  IsFinCox B ∧ 0 < n ∧ ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, B i j ≠ 0

noncomputable def refl {n : ℕ} (B : Mat n) (r : Vec n) : Mat n :=
  1 - (2 / form B r r) • vecMulVec r (B *ᵥ r)

noncomputable def sref {n : ℕ} (B : Mat n) (i : Fin n) : Mat n := refl B (root i)

def InW {n : ℕ} (B : Mat n) (g : Mat n) : Prop := ∃ l : List (Fin n), g = (l.map (sref B)).prod

def InWL {n : ℕ} (B : Mat n) (L : Finset (Fin n)) (g : Mat n) : Prop :=
  ∃ l : List (Fin n), (∀ i ∈ l, i ∈ L) ∧ g = (l.map (sref B)).prod

def IsRoot {n : ℕ} (B : Mat n) (r : Vec n) : Prop := ∃ (g : Mat n) (i : Fin n), InW B g ∧ r = g *ᵥ root i

def IsPosRoot {n : ℕ} (B : Mat n) (r : Vec n) : Prop := IsRoot B r ∧ ∀ i, 0 ≤ r i

def VL {n : ℕ} (L : Finset (Fin n)) : Submodule ℝ (Vec n) := Submodule.span ℝ (root '' (L : Set (Fin n)))

def Fix {n : ℕ} (g : Mat n) : Submodule ℝ (Vec n) := LinearMap.ker (Matrix.toLin' (g - 1))

def Neg {n : ℕ} (g : Mat n) : Submodule ℝ (Vec n) := LinearMap.ker (Matrix.toLin' (g + 1))

noncomputable def lT {n : ℕ} (g : Mat n) : ℕ := (1 - g).rank

def IsBip {n : ℕ} (B : Mat n) (χ : Fin n → ℤ) : Prop :=
  (∀ j, χ j = 0 ∨ χ j = 1) ∧ ∀ i j, i ≠ j → B i j ≠ 0 → χ i ≠ χ j

noncomputable def colProdL {n : ℕ} (B : Mat n) (χ : Fin n → ℤ) (e : ℤ) (L : Finset (Fin n)) : Mat n :=
  1 - ∑ j, if χ j = e ∧ j ∈ L then (2 / B j j) • vecMulVec (root j) (B *ᵥ root j) else 0

noncomputable def colProd {n : ℕ} (B : Mat n) (χ : Fin n → ℤ) (e : ℤ) : Mat n := colProdL B χ e Finset.univ

end FLK

namespace FLKAux

open Matrix

variable {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ} {e : ℤ}

theorem mem_fix {g : FLK.Mat n} {x : FLK.Vec n} :
    x ∈ FLK.Fix g ↔ g *ᵥ x = x := by
  simp [FLK.Fix, Matrix.toLin'_apply, sub_eq_zero]

theorem mem_neg {g : FLK.Mat n} {x : FLK.Vec n} :
    x ∈ FLK.Neg g ↔ g *ᵥ x = -x := by
  simp [FLK.Neg, Matrix.toLin'_apply, eq_neg_iff_add_eq_zero]

def colourNodes (χ : Fin n → ℤ) (e : ℤ) := Finset.univ.filter fun i => χ i = e

noncomputable def correction (B : FLK.Mat n) (i : Fin n) : FLK.Mat n :=
  (2 / B i i) • vecMulVec (FLK.root i) (B *ᵥ FLK.root i)

theorem colour_sum :
    FLK.colProd B χ e = 1 - ∑ i ∈ colourNodes χ e, correction B i := by
  simp [FLK.colProd, FLK.colProdL, colourNodes, correction, Finset.sum_filter]

theorem root_form (i : Fin n) (x : FLK.Vec n) :
    FLK.form B (FLK.root i) x = (B *ᵥ x) i := by
  simp [FLK.form, FLK.root, single_dotProduct]

theorem sref_eq (i : Fin n) : FLK.sref B i = 1 - correction B i := by
  rw [FLK.sref, FLK.refl, root_form]
  simp [correction, FLK.root, Matrix.col_apply]

theorem same_colour_orthogonal (hχ : FLK.IsBip B χ) {i j : Fin n}
    (hne : i ≠ j) (h : χ i = χ j) : B i j = 0 := by
  by_contra hn
  exact hχ.2 i j hne hn h

theorem correction_mul {i j : Fin n} (h : B j i = 0) :
    correction B i * correction B j = 0 := by
  simp [correction, Matrix.vecMulVec_mul_vecMulVec, FLK.root, dotProduct_single, Matrix.col_apply, h]

theorem colour_word (hχ : FLK.IsBip B χ) :
    FLK.InWL B (colourNodes χ e) (FLK.colProd B χ e) := by
  classical
  let J := colourNodes χ e
  suffices ∀ S : Finset (Fin n), S ⊆ J → FLK.InWL B J (1 - ∑ i ∈ S, correction B i) by
    rw [colour_sum]
    exact this J (by rfl)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨[], by simp, by simp⟩
  | @insert i T hi ih =>
    intro hS
    obtain ⟨l, hl, he⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hS)
    have hiJ := hS (Finset.mem_insert_self i T)
    have hz : correction B i * (∑ j ∈ T, correction B j) = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j hj
      apply correction_mul
      apply same_colour_orthogonal hχ (i := j) (j := i) (fun h => hi (h ▸ hj))
      have hjJ := hS (Finset.mem_insert_of_mem hj)
      exact (Finset.mem_filter.mp hjJ).2.trans (Finset.mem_filter.mp hiJ).2.symm
    refine ⟨i :: l, ?_, ?_⟩
    · simpa using And.intro hiJ hl
    · simp only [List.map_cons, List.prod_cons, ← he, sref_eq, Finset.sum_insert hi]
      rw [sub_mul, one_mul, mul_sub, mul_one, hz]
      abel

theorem correction_act (hB : FLK.IsFinIrr B) (i : Fin n) (x : FLK.Vec n) :
    correction B i *ᵥ x = ((2 / B i i) * (B *ᵥ x) i) • FLK.root i := by
  have hs : B.col i = B i := by
    ext j
    exact hB.1.1.isHermitian.apply i j
  rw [correction, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  have h : B *ᵥ FLK.root i = B i := (Matrix.mulVec_single_one B i).trans hs
  rw [h]
  ext j
  change (2 / B i i) * (FLK.root i j * (B *ᵥ x) i) = (2 / B i i * (B *ᵥ x) i) * FLK.root i j
  ring

theorem colour_act (hB : FLK.IsFinIrr B) (x : FLK.Vec n) :
    FLK.colProd B χ e *ᵥ x =
      x - ∑ i ∈ colourNodes χ e, ((2 / B i i) * (B *ᵥ x) i) • FLK.root i := by
  simp only [colour_sum, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec,
    correction_act hB]

theorem colour_act_at (hB : FLK.IsFinIrr B) (x : FLK.Vec n) (j : Fin n) :
    (FLK.colProd B χ e *ᵥ x) j =
      x j - if χ j = e then (2 / B j j) * (B *ᵥ x) j else 0 := by
  classical
  rw [colour_act hB, Pi.sub_apply, Finset.sum_apply]
  congr 1
  by_cases hj : χ j = e
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp [FLK.root]
    · intro i _ hij
      simp [FLK.root, Pi.single_eq_of_ne hij.symm]
    · simp [colourNodes, hj]
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hij : j ≠ i := fun h => hj (h ▸ (Finset.mem_filter.mp hi).2)
    simp [FLK.root, Pi.single_eq_of_ne hij]

theorem colour_root (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
    {i : Fin n} (hi : χ i = e) : FLK.colProd B χ e *ᵥ FLK.root i = -FLK.root i := by
  ext j
  rw [colour_act_at hB]
  by_cases hj : j = i
  · subst j
    have hp : B i i ≠ 0 := hB.1.1.diag_pos.ne'
    norm_num [hi, FLK.root, Matrix.col_apply, hp]
  · by_cases hc : χ j = e
    · have hz := same_colour_orthogonal hχ hj (hc.trans hi.symm)
      simp [hc, FLK.root, Matrix.col_apply, hz, Pi.single_eq_of_ne hj]
    · simp [hc, FLK.root, Pi.single_eq_of_ne hj]

theorem fix_iff_pairings (hB : FLK.IsFinIrr B) (x : FLK.Vec n) :
    FLK.colProd B χ e *ᵥ x = x ↔ ∀ i ∈ colourNodes χ e, (B *ᵥ x) i = 0 := by
  constructor
  · intro hx i hi
    have hh := congrFun hx i
    rw [colour_act_at hB, ite_eq_left (Finset.mem_filter.mp hi).2] at hh
    exact (mul_eq_zero.mp (by linarith : 2 / B i i * (B *ᵥ x) i = 0)).resolve_left
      (div_ne_zero (by norm_num) hB.1.1.diag_pos.ne')
  · intro hx
    ext i
    rw [colour_act_at hB]
    by_cases hi : χ i = e
    · simp [hi, hx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)]
    · simp [hi]

theorem finrank_VL (S : Finset (Fin n)) : Module.finrank ℝ (FLK.VL S) = S.card := by
  have h : LinearIndependent ℝ (FLK.root (n := n)) := by
    have hh : (FLK.root (n := n)) = (Pi.basisFun ℝ (Fin n) : Fin n → FLK.Vec n) :=
      funext fun i => (Pi.basisFun_apply ℝ (Fin n) i).symm
    rw [hh]
    exact (Pi.basisFun ℝ (Fin n)).linearIndependent
  rw [FLK.VL, Set.image_eq_range]
  exact (Module.finrank_eq_card_basis (Module.Basis.span
    (h.comp (fun i : S => i.val) Subtype.val_injective))).trans (Fintype.card_coe S)

theorem colour_neg (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
    FLK.Neg (FLK.colProd B χ e) = FLK.VL (colourNodes χ e) := by
  apply le_antisymm
  · intro x hx
    have h : (∑ i ∈ colourNodes χ e, ((2 / B i i) * (B *ᵥ x) i) • FLK.root i) ∈
        FLK.VL (colourNodes χ e) := by
      apply Submodule.sum_mem
      intro i hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    have ha := (mem_neg.mp hx)
    rw [colour_act hB] at ha
    have he : x = (1 / 2 : ℝ) •
        (∑ i ∈ colourNodes χ e, ((2 / B i i) * (B *ᵥ x) i) • FLK.root i) := by
      have he' := congrArg (fun v : FLK.Vec n => x - v) ha
      simp only [sub_sub_cancel, sub_neg_eq_add] at he'
      rw [he', ← two_smul ℝ x, smul_smul]
      norm_num
    exact he ▸ Submodule.smul_mem _ _ h
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact mem_neg.mpr (colour_root hB hχ (Finset.mem_filter.mp hi).2)

theorem colour_complementary (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
    IsCompl (FLK.Fix (FLK.colProd B χ e)) (FLK.Neg (FLK.colProd B χ e)) := by
  let c := FLK.colProd B χ e
  apply IsCompl.of_eq
  · apply eq_bot_iff.mpr
    intro x hx
    have h₁ : c *ᵥ x = x := mem_fix.mp hx.1
    have h₂ : c *ᵥ x = -x := mem_neg.mp hx.2
    rw [Submodule.mem_bot]
    ext i
    have h := congrFun (h₁.symm.trans h₂) i
    change x i = -(x i) at h
    change x i = 0
    linarith
  · apply top_unique
    intro x _
    let z := (1 / 2 : ℝ) • (x - c *ᵥ x)
    have hz : z ∈ FLK.Neg c := by
      rw [colour_neg hB hχ]
      apply Submodule.smul_mem
      dsimp [c]
      rw [colour_act hB, sub_sub_cancel]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    apply Submodule.mem_sup.mpr
    refine ⟨x-z, mem_fix.mpr ?_, z, hz, sub_add_cancel _ _⟩
    rw [Matrix.mulVec_sub, show FLK.colProd B χ e *ᵥ z = -z from mem_neg.mp hz]
    change c *ᵥ x - -z = x - z
    dsimp [z]
    module

theorem colour_square (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
    FLK.colProd B χ e * FLK.colProd B χ e = 1 := by
  let c := FLK.colProd B χ e
  apply Matrix.mulVec_injective
  funext x
  have hx : x ∈ FLK.Fix c ⊔ FLK.Neg c := (colour_complementary hB hχ).sup_eq_top ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  change (c * c) *ᵥ (a + b) = _
  simp [← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, mem_fix.mp ha, mem_neg.mp hb]

theorem fix_neg (g : FLK.Mat n) : FLK.Fix (-g) = FLK.Neg g := by
  ext x
  rw [mem_fix, mem_neg, Matrix.neg_mulVec, neg_eq_iff_eq_neg]

theorem rank_fix (g : FLK.Mat n) :
    FLK.lT g + Module.finrank ℝ (FLK.Fix g) = n := by
  have hh := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (1-g))
  have hker : LinearMap.ker (Matrix.toLin' (1-g)) = FLK.Fix g := by
    ext x
    simp [mem_fix, Matrix.toLin'_apply, sub_eq_zero, eq_comm]
  rw [hker] at hh
  change FLK.lT g + Module.finrank ℝ (FLK.Fix g) = Module.finrank ℝ (FLK.Vec n) at hh
  simpa using hh

theorem group_product {a b : FLK.Mat n} (ha : FLK.InW B a) (hb : FLK.InW B b) :
    FLK.InW B (a*b) := by
  obtain ⟨l, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  exact ⟨l++m, by simp⟩

theorem col_in_group (hχ : FLK.IsBip B χ) : FLK.InW B (FLK.colProd B χ e) := by
  obtain ⟨l, _, hl⟩ := colour_word hχ (e := e)
  exact ⟨l, hl⟩

theorem supported_mem_VL (S : Finset (Fin n)) (x : FLK.Vec n)
    (hs : ∀ i ∉ S, x i = 0) : x ∈ FLK.VL S := by
  classical
  have h : x = ∑ i ∈ S, x i • FLK.root i := by
    ext j
    by_cases hj : j ∈ S
    · rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [FLK.root]
      · intro i _ hi
        simp [FLK.root, Pi.single_eq_of_ne hi.symm]
      · simp [hj]
    · rw [hs j hj, Finset.sum_apply, Finset.sum_eq_zero]
      intro i hi
      simp [FLK.root, Pi.single_eq_of_ne (show j ≠ i from fun h => hj (h ▸ hi))]
  rw [h]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem action_root {g : FLK.Mat n} {x : FLK.Vec n} (hg : FLK.InW B g) (hx : FLK.IsRoot B x) :
    FLK.IsRoot B (g *ᵥ x) := by
  obtain ⟨w, i, hw, rfl⟩ := hx
  exact ⟨g*w, i, group_product hg hw, Matrix.mulVec_mulVec _ _ _⟩

theorem simple_flip (hB : FLK.IsFinIrr B) (i : Fin n) :
    FLK.sref B i *ᵥ FLK.root i = -FLK.root i := by
  rw [sref_eq, Matrix.sub_mulVec, Matrix.one_mulVec, correction_act hB]
  have h : (B *ᵥ FLK.root i) i = B i i := congrFun (Matrix.mulVec_single_one B i) i
  rw [h, div_mul_cancel₀ _ hB.1.1.diag_pos.ne', two_smul]
  abel

theorem neg_root (hB : FLK.IsFinIrr B) {x : FLK.Vec n} (hx : FLK.IsRoot B x) :
    FLK.IsRoot B (-x) := by
  obtain ⟨g, i, hg, rfl⟩ := hx
  refine ⟨g*(FLK.sref B i), i, group_product hg ⟨[i], by simp⟩, ?_⟩
  rw [← Matrix.mulVec_mulVec, simple_flip hB, Matrix.mulVec_neg]

theorem fix_one_dim {a b g : FLK.Mat n} (hg : IsUnit g) (h : g*a = b*g) :
    Module.finrank ℝ (FLK.Neg a) = Module.finrank ℝ (FLK.Neg b) := by
  have hr : (1-(-a)).rank = (1-(-b)).rank := by
    have he : g*(1-(-a)) = (1-(-b))*g := by
      simp [mul_add, add_mul, h]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hg
    exact (Matrix.rank_mul_eq_right_of_isUnit_det g _ hdet).symm.trans
      ((congrArg Matrix.rank he).trans (Matrix.rank_mul_eq_left_of_isUnit_det g _ hdet))
  have h₁ := rank_fix (-a)
  have h₂ := rank_fix (-b)
  rw [fix_neg, FLK.lT] at h₁ h₂
  omega

theorem reflection_powers {a b : FLK.Mat n} (ha : a*a = 1) (hb : b*b = 1) (k : ℕ) :
    b*(a*b)^k = (b*a)^k*b ∧ (a*b)^k*(b*a)^k = 1 ∧ (b*a)^k*(a*b)^k = 1 := by
  have hab : (a*b)*(b*a) = 1 := by rw [mul_assoc, ← mul_assoc b, hb, one_mul, ha]
  have hba : (b*a)*(a*b) = 1 := by rw [mul_assoc, ← mul_assoc a, ha, one_mul, hb]
  have hc : Commute (a*b) (b*a) := hab.trans hba.symm
  refine ⟨?_, by rw [← hc.mul_pow, hab, one_pow], by rw [← hc.symm.mul_pow, hba, one_pow]⟩
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← mul_assoc b, ← mul_assoc, ← pow_succ]

theorem simple_isRoot (i : Fin n) : FLK.IsRoot B (FLK.root i) :=
  ⟨1, i, ⟨[], rfl⟩, by simp⟩

theorem simple_inW (i : Fin n) : FLK.InW B (FLK.sref B i) := ⟨[i], by simp⟩

theorem root_colour_span (hB : FLK.IsFinIrr B) (_hχ : FLK.IsBip B χ)
    (hsign : ∀ r : FLK.Vec n, FLK.IsRoot B r → r ≠ 0 ∧ ((∀ i, 0 ≤ r i) ∨ (∀ i, r i ≤ 0)))
    (hred : ∀ (i : Fin n) (a : ℝ), 0 < a → FLK.IsRoot B (a • FLK.root i) → a = 1)
    {r : FLK.Vec n} (hr : FLK.IsRoot B r) (hn : r ∈ FLK.Neg (FLK.colProd B χ e)) :
    ∃ i ∈ colourNodes χ e, r = FLK.root i ∨ r = -FLK.root i := by
  have pos (x : FLK.Vec n) (hx : FLK.IsRoot B x) (hnx : x ∈ FLK.Neg (FLK.colProd B χ e)) (hp : ∀ i, 0 ≤ x i) :
      ∃ i ∈ colourNodes χ e, x = FLK.root i := by
    have hex : ∃ i, 0 < x i := by
      by_contra! hall
      exact (hsign x hx).1 (funext fun i => le_antisymm (hall i) (hp i))
    obtain ⟨i, hi⟩ := hex
    have hh := congrFun (mem_neg.mp hnx) i
    rw [colour_act_at hB] at hh
    change _ = -(x i) at hh
    have hc : χ i = e := by
      by_contra he
      rw [ite_eq_right he, sub_zero] at hh
      linarith
    rw [ite_eq_left hc] at hh
    have hsimple : FLK.sref B i *ᵥ x = x - ((2/B i i)*(B *ᵥ x) i) • FLK.root i := by
      rw [sref_eq, Matrix.sub_mulVec, Matrix.one_mulVec, correction_act hB]
    rcases (hsign _ (action_root (simple_inW i) hx)).2 with hs | hs
    · have hnn := hs i
      rw [hsimple] at hnn
      simp [FLK.root] at hnn
      linarith
    · have heq : x = x i • FLK.root i := by
        ext j
        by_cases hij : j = i
        · simp [hij, FLK.root]
        · have hnn := hs j
          rw [hsimple] at hnn
          simp [FLK.root, Pi.single_eq_of_ne hij] at hnn ⊢
          exact le_antisymm hnn (hp j)
      have hscalar := hred i (x i) hi (heq ▸ hx)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, by simpa [hscalar] using heq⟩
  rcases (hsign r hr).2 with hp | hp
  · obtain ⟨i, hi, h⟩ := pos r hr hn hp
    exact ⟨i, hi, Or.inl h⟩
  · obtain ⟨i, hi, h⟩ := pos (-r) (neg_root hB hr) ((FLK.Neg _).neg_mem hn) (fun i => neg_nonneg.mpr (hp i))
    exact ⟨i, hi, Or.inr (neg_eq_iff_eq_neg.mp h)⟩

noncomputable def positiveRep (r : FLK.Vec n) : FLK.Vec n := by
  classical
  exact if ∀ i, 0 ≤ r i then r else -r

theorem positiveRep_spec (hB : FLK.IsFinIrr B)
    (hsign : ∀ r : FLK.Vec n, FLK.IsRoot B r → r ≠ 0 ∧ ((∀ i, 0 ≤ r i) ∨ (∀ i, r i ≤ 0)))
    {r : FLK.Vec n} (hr : FLK.IsRoot B r) :
    FLK.IsPosRoot B (positiveRep r) ∧ (positiveRep r = r ∨ positiveRep r = -r) := by
  classical
  unfold positiveRep
  split_ifs with h
  · exact ⟨⟨hr,h⟩, Or.inl rfl⟩
  · have hn := ((hsign _ hr).2).resolve_left h
    exact ⟨⟨neg_root hB hr, fun i => neg_nonneg.mpr (hn i)⟩, Or.inr rfl⟩

theorem conjugate_colour_count (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
    (hsign : ∀ r : FLK.Vec n, FLK.IsRoot B r → r ≠ 0 ∧ ((∀ i, 0 ≤ r i) ∨ (∀ i, r i ≤ 0)))
    (hred : ∀ (i : Fin n) (a : ℝ), 0 < a → FLK.IsRoot B (a • FLK.root i) → a = 1)
    (T P Q : FLK.Mat n) (a : ℤ) (hP : FLK.InW B P) (hQ : FLK.InW B Q)
    (hpq : P*Q = 1) (hqp : Q*P = 1) (hT : T = -(P * FLK.colProd B χ a * Q)) :
    {r : FLK.Vec n | FLK.IsPosRoot B r ∧ T *ᵥ r = r}.ncard = Module.finrank ℝ (FLK.Fix T) := by
  classical
  let J := colourNodes χ a
  let f := FLK.colProd B χ a
  let im (i : Fin n) := P *ᵥ FLK.root i
  have him (i : Fin n) : Q *ᵥ im i = FLK.root i := by simp [im, Matrix.mulVec_mulVec, hqp]
  have himroot (i : Fin n) : FLK.IsRoot B (im i) := action_root hP (simple_isRoot i)
  have hinv (r : FLK.Vec n) : P *ᵥ (Q *ᵥ r) = r := by rw [Matrix.mulVec_mulVec, hpq, Matrix.one_mulVec]
  have he : Q*(-T) = f*Q := by rw [hT, neg_neg, ← mul_assoc, ← mul_assoc, hqp, one_mul]
  have hdim := fix_one_dim (b := f) (a := -T) (g := Q) (show IsUnit Q from ⟨⟨Q,P,hqp,hpq⟩,rfl⟩) he
  rw [← fix_neg (-T), neg_neg, show FLK.Neg f = _ from colour_neg hB hχ, finrank_VL] at hdim
  rw [hdim, ← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun i _ => positiveRep (im i))
  · intro i hi
    obtain ⟨hpos, hs⟩ := positiveRep_spec hB hsign (himroot i)
    have hc := colour_root hB hχ (Finset.mem_filter.mp hi).2
    have hfix : T *ᵥ im i = im i := by
      rw [hT, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, him, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_neg, neg_neg]
    refine ⟨hpos, ?_⟩
    rcases hs with h | h
    · rwa [h]
    · rw [h, Matrix.mulVec_neg, hfix]
  · intro i j _ _ hij
    by_contra hne
    have hh := congrArg (fun v : FLK.Vec n => (Q *ᵥ v) i) hij
    rcases (positiveRep_spec hB hsign (himroot i)).2 with hi | hi <;>
      rcases (positiveRep_spec hB hsign (himroot j)).2 with hj | hj <;>
      simp [hi, hj, him, Matrix.mulVec_neg, FLK.root, Pi.single_eq_of_ne hne] at hh
  · rintro r ⟨hpos, hfix⟩
    have hmem : Q *ᵥ r ∈ FLK.Neg f := by
      rw [mem_neg, Matrix.mulVec_mulVec, ← he, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec, hfix, Matrix.mulVec_neg]
    obtain ⟨i, hi, his⟩ := root_colour_span hB hχ hsign hred (action_root hQ hpos.1) hmem
    refine ⟨i, hi, ?_⟩
    have hsigns : r = im i ∨ r = -im i := by
      rcases his with hh | hh
      · exact Or.inl ((hinv r).symm.trans (congrArg (P *ᵥ ·) hh))
      · exact Or.inr ((hinv r).symm.trans ((congrArg (P *ᵥ ·) hh).trans (Matrix.mulVec_neg _ _)))
    rcases hsigns with rfl | rfl
    · simp [positiveRep, hpos.2]
    · have hn : ¬ ∀ k, 0 ≤ im i k := by
        intro hp
        apply (hsign _ (himroot i)).1
        ext k
        exact le_antisymm (neg_nonneg.mp (hpos.2 k)) (hp k)
      simp [positiveRep, hn]

theorem group_pow {g : FLK.Mat n} (hg : FLK.InW B g) (k : ℕ) :
    FLK.InW B (g^k) := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih => rw [pow_succ]; exact group_product ih hg

theorem simple_square (hB : FLK.IsFinIrr B) (i : Fin n) : FLK.sref B i * FLK.sref B i = 1 := by
  let s := FLK.sref B i
  apply Matrix.mulVec_injective
  funext x
  have h : s *ᵥ x = x - ((2 / B i i)*(B *ᵥ x) i) • FLK.root i := by
    rw [show s = 1-correction B i from sref_eq _, Matrix.sub_mulVec, Matrix.one_mulVec, correction_act hB]
  change (s*s) *ᵥ x = _
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_sub, Matrix.mulVec_smul, h, show s *ᵥ _ = _ from simple_flip hB i,
    smul_neg, Matrix.one_mulVec]
  abel

theorem root_ne_zero (hB : FLK.IsFinIrr B) {x : FLK.Vec n} (hx : FLK.IsRoot B x) : x ≠ 0 := by
  obtain ⟨g, i, ⟨l, rfl⟩, rfl⟩ := hx
  have hg : IsUnit (l.map (FLK.sref B)).prod := by
    induction l with
    | nil => simp
    | cons j l ih =>
      have hs := simple_square hB j
      exact (show IsUnit (FLK.sref B j) from ⟨⟨_,_,hs,hs⟩,rfl⟩).mul ih
  intro hz
  have he : FLK.root i = 0 := Matrix.mulVec_injective_of_isUnit hg (by simpa using hz)
  have hh := congrFun he i
  simp [FLK.root] at hh

theorem word_preserves_length (hB : FLK.IsFinIrr B) (l : List (Fin n)) (x : FLK.Vec n) :
    FLK.form B ((l.map (FLK.sref B)).prod *ᵥ x) ((l.map (FLK.sref B)).prod *ᵥ x) = FLK.form B x x := by
  have refl_len (i : Fin n) (v : FLK.Vec n) :
      FLK.form B (FLK.sref B i *ᵥ v) (FLK.sref B i *ᵥ v) = FLK.form B v v := by
    let α := FLK.root i
    let k := (2 / B i i) * (B *ᵥ v) i
    have ha : FLK.sref B i *ᵥ v = v-k • α := by
      rw [sref_eq, Matrix.sub_mulVec, Matrix.one_mulVec, correction_act hB]
    have hc : B *ᵥ α = B i := by
      ext j
      rw [show B *ᵥ α = B.col i from Matrix.mulVec_single_one B i]
      exact hB.1.1.isHermitian.apply i j
    have h₁ : α ⬝ᵥ (B *ᵥ v) = (B *ᵥ v) i := root_form i v
    have h₂ : v ⬝ᵥ (B *ᵥ α) = (B *ᵥ v) i := by rw [hc, dotProduct_comm]; rfl
    have h₃ : α ⬝ᵥ (B *ᵥ α) = B i i := by rw [hc]; simp [α,FLK.root,single_dotProduct]
    simp only [ha, FLK.form, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, h₁,h₂,h₃, smul_eq_mul]
    dsimp only [k]
    field_simp [(hB.1.1.diag_pos (i := i)).ne']
    ring
  induction l with
  | nil => simp
  | cons i l ih =>
    simpa only [List.map_cons,List.prod_cons, ← Matrix.mulVec_mulVec, refl_len] using ih

inductive Walk (B : FLK.Mat n) : ℕ → FLK.Mat n → Prop
  | nil : Walk B 0 1
  | snoc {k g} (w : Walk B k g) (i : Fin n) : Walk B (k+1) (g * FLK.sref B i)

theorem walk_mul {k l : ℕ} {g h : FLK.Mat n} (p : Walk B k g) (q : Walk B l h) :
    Walk B (k+l) (g*h) := by
  induction q with
  | nil => simpa using p
  | snoc q i ih => simpa [mul_assoc, Nat.add_assoc] using ih.snoc i

theorem walk_group {k : ℕ} {g : FLK.Mat n} (p : Walk B k g) : FLK.InW B g := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | snoc w i ih => exact group_product ih (simple_inW i)

theorem group_walk {g : FLK.Mat n} (hg : FLK.InW B g) : ∃ k, Walk B k g := by
  obtain ⟨l,rfl⟩ := hg
  induction l with
  | nil => exact ⟨0, Walk.nil⟩
  | cons i l ih =>
    obtain ⟨k,h⟩ := ih
    have hi : Walk B 1 (FLK.sref B i) := by simpa using (Walk.nil (B := B)).snoc i
    exact ⟨1+k, walk_mul hi h⟩

theorem walk_unit (hB : FLK.IsFinIrr B) {k : ℕ} {g : FLK.Mat n} (p : Walk B k g) : IsUnit g := by
  induction p with
  | nil => exact isUnit_one
  | snoc w i ih =>
    have hh := simple_square hB i
    exact ih.mul (show IsUnit (FLK.sref B i) from ⟨⟨_,_,hh,hh⟩,rfl⟩)

theorem form_symm (hB : FLK.IsFinIrr B) (x y : FLK.Vec n) : FLK.form B x y = FLK.form B y x := by
  unfold FLK.form dotProduct Matrix.mulVec
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : B j i = B i j := hB.1.1.isHermitian.apply i j
  rw [h]
  ring

theorem form_plus (hB : FLK.IsFinIrr B) (x y : FLK.Vec n) :
    FLK.form B (x+y) (x+y) = FLK.form B x x + 2*FLK.form B x y + FLK.form B y y := by
  have hh := form_symm hB y x
  simp only [FLK.form, Matrix.mulVec_add, add_dotProduct, dotProduct_add] at *
  linarith

theorem group_isometry (hB : FLK.IsFinIrr B) {g : FLK.Mat n} (hg : FLK.InW B g) (x y : FLK.Vec n) :
    FLK.form B (g *ᵥ x) (g *ᵥ y) = FLK.form B x y := by
  obtain ⟨l,rfl⟩ := hg
  have hh := word_preserves_length hB l (x+y)
  rw [Matrix.mulVec_add, form_plus hB, form_plus hB x y, word_preserves_length hB, word_preserves_length hB] at hh
  linarith

theorem conjugate_simple (hB : FLK.IsFinIrr B) {g : FLK.Mat n} (hg : FLK.InW B g)
    {i j : Fin n} (he : g *ᵥ FLK.root i = FLK.root j) : g * FLK.sref B i = FLK.sref B j * g := by
  have formdiag (i : Fin n) : FLK.form B (FLK.root i) (FLK.root i) = B i i := by
    rw [root_form, FLK.root, Matrix.mulVec_single_one, Matrix.col_apply]
  have hd := group_isometry hB hg (FLK.root i) (FLK.root i)
  rw [he, formdiag, formdiag] at hd
  apply Matrix.mulVec_injective
  funext x
  have hp := group_isometry hB hg (FLK.root i) x
  rw [he, root_form, root_form] at hp
  simp only [← Matrix.mulVec_mulVec, sref_eq, Matrix.sub_mulVec, Matrix.one_mulVec, correction_act hB,
    Matrix.mulVec_sub, Matrix.mulVec_smul, he, hp, hd]

noncomputable def rootLength (B : FLK.Mat n) (i : Fin n) : ℝ := Real.sqrt (B i i)

noncomputable def unitRoot (B : FLK.Mat n) (i : Fin n) : FLK.Vec n := (rootLength B i)⁻¹ • FLK.root i

theorem rootLength_pos (hB : FLK.IsFinIrr B) (i : Fin n) : 0 < rootLength B i :=
  Real.sqrt_pos_of_pos hB.1.1.diag_pos

theorem from_unitRoot (hB : FLK.IsFinIrr B) (i : Fin n) :
    rootLength B i • unitRoot B i = FLK.root i := by
  simp [unitRoot, smul_smul, (rootLength_pos hB i).ne']

theorem reflect_pair (hB : FLK.IsFinIrr B) (i j : Fin n) (φ : ℝ)
    (hij : B i j = -(rootLength B i * rootLength B j) * Real.cos φ) :
    FLK.sref B i *ᵥ unitRoot B j = unitRoot B j + (2*Real.cos φ) • unitRoot B i := by
  have hden : B i i = rootLength B i * rootLength B i := (Real.mul_self_sqrt hB.1.1.diag_pos.le).symm
  rw [unitRoot, Matrix.mulVec_smul, sref_eq, Matrix.sub_mulVec, Matrix.one_mulVec, correction_act hB]
  rw [show (B *ᵥ FLK.root j) i = B i j from congrFun (Matrix.mulVec_single_one B j) i, hij, hden]
  simp only [unitRoot, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp [(rootLength_pos hB i).ne', (rootLength_pos hB j).ne']

theorem reflect_self (hB : FLK.IsFinIrr B) (i : Fin n) :
    FLK.sref B i *ᵥ unitRoot B i = -unitRoot B i := by simp [unitRoot, Matrix.mulVec_smul, simple_flip hB]

noncomputable def stair (m r : ℕ) : ℝ := Real.sin ((r:ℝ)*(Real.pi/m)) / Real.sin (Real.pi/m)

theorem angle_sin_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.sin (Real.pi/m) := by
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < m)).mpr
  have h : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  nlinarith [mul_pos Real.pi_pos (sub_pos.mpr h)]

theorem stair_one {m : ℕ} (hm : 2 ≤ m) : stair m 1 = 1 := by
  simp [stair, (angle_sin_pos hm).ne']

theorem stair_last {m : ℕ} (hm : 2 ≤ m) :
    stair m m = 0 ∧ stair m (m-1) = 1 := by
  have h : (m:ℝ)*(Real.pi/m) = Real.pi := by field_simp
  have he : ((m-1:ℕ):ℝ)*(Real.pi/m) = Real.pi - Real.pi/m := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, one_mul, h]
  simp [stair, h, he, Real.sin_pi_sub, (angle_sin_pos hm).ne']

theorem stair_pos {m r : ℕ} (hm : 2 ≤ m) (h₁ : 0 < r) (h₂ : r < m) : 0 < stair m r := by
  apply div_pos _ (angle_sin_pos hm)
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  have hφ : (0:ℝ) < Real.pi/m := by positivity
  have h := mul_lt_mul_of_pos_right ((Nat.cast_lt (α := ℝ)).mpr h₂) hφ
  rwa [show (m:ℝ)*(Real.pi/m) = Real.pi by field_simp] at h

theorem stair_rec {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    stair m (r+2) = 2*Real.cos (Real.pi/m)*stair m (r+1) - stair m r := by
  let φ := Real.pi/(m:ℝ)
  have hh := Real.sin_add (((r:ℝ)+1)*φ) φ
  have hh' := Real.sin_sub (((r:ℝ)+1)*φ) φ
  rw [show ((r:ℝ)+1)*φ+φ = ((r:ℝ)+2)*φ by ring] at hh
  rw [show ((r:ℝ)+1)*φ-φ = (r:ℝ)*φ by ring] at hh'
  unfold stair
  push_cast
  change Real.sin (((r:ℝ)+2)*φ)/Real.sin φ =
    2*Real.cos φ*(Real.sin (((r:ℝ)+1)*φ)/Real.sin φ)-Real.sin ((r:ℝ)*φ)/Real.sin φ
  field_simp [show Real.sin φ ≠ 0 from (angle_sin_pos hm).ne']
  rw [mul_comm φ ((r:ℝ)+1)]
  linarith

def GoodRoot (x : FLK.Vec n) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ j : Fin n, ∀ a : ℝ, 0 < a → x = a • FLK.root j → a = 1

theorem good_simple (i : Fin n) : GoodRoot (FLK.root i) := by
  constructor
  · intro j
    by_cases h : j=i <;> simp [FLK.root, h]
  · intro j a ha he
    by_cases hh : j=i
    · subst j
      have h := congrFun he i
      simpa [FLK.root] using h.symm
    · have h := congrFun he i
      simp [FLK.root, Pi.single_eq_of_ne (Ne.symm hh)] at h

theorem good_pair {x y : FLK.Vec n} (hx : GoodRoot x) (hy : GoodRoot y) (hne : x ≠ y)
    (hnx : x ≠ 0) (hny : y ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : GoodRoot (a • x + b • y) := by
  refine ⟨fun i => add_nonneg (mul_nonneg ha.le (hx.1 i)) (mul_nonneg hb.le (hy.1 i)), ?_⟩
  intro j c _ he
  exfalso
  have hoff (i : Fin n) (hi : i ≠ j) : x i = 0 ∧ y i = 0 := by
    have h := congrFun he i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, FLK.root, Pi.single_eq_of_ne hi, mul_zero] at h
    constructor <;> nlinarith [mul_nonneg ha.le (hx.1 i), mul_nonneg hb.le (hy.1 i), hx.1 i, hy.1 i]
  have onray (v : FLK.Vec n) (hv : ∀ i, i ≠ j → v i = 0) : v = v j • FLK.root j := by
    ext i
    by_cases h : i = j <;> simp [FLK.root, h, hv]
  have ex := onray x (fun i hi => (hoff i hi).1)
  have ey := onray y (fun i hi => (hoff i hi).2)
  have xpos : 0 < x j := lt_of_le_of_ne (hx.1 j) (fun h => hnx (by simpa [← h] using ex))
  have ypos : 0 < y j := lt_of_le_of_ne (hy.1 j) (fun h => hny (by simpa [← h] using ey))
  apply hne
  calc
    x = FLK.root j := by simpa [hx.2 j _ xpos ex] using ex
    _ = y := by simpa [hy.2 j _ ypos ey] using ey.symm

def GoodOrShort (B : FLK.Mat n) (N : ℕ) (w : FLK.Mat n) (i : Fin n) : Prop :=
  GoodRoot (w *ᵥ FLK.root i) ∨ ∃ k < N, Walk B k (w * FLK.sref B i)

theorem simple_walk (i : Fin n) : Walk B 1 (FLK.sref B i) := by
  simpa using (Walk.nil (B := B)).snoc i

theorem alternating_descent (hB : FLK.IsFinIrr B) {N m : ℕ} (hm : 2 ≤ m) (i : Fin n)
    (past : ∀ l < N, ∀ v, Walk B l v → ∀ a, GoodOrShort B l v a) :
    ∀ l r (v P P' : FLK.Mat n) (a b : Fin n), Walk B l v → 0 < r → r < m → l+r ≤ N → a ≠ b →
    P = FLK.sref B a * P' → Walk B (r-1) P' →
    (FLK.sref B a *ᵥ unitRoot B b = unitRoot B b + (2*Real.cos (Real.pi/m)) • unitRoot B a) →
    (FLK.sref B b *ᵥ unitRoot B a = unitRoot B a + (2*Real.cos (Real.pi/m)) • unitRoot B b) →
    (m%2 = 1 → rootLength B a = rootLength B b) →
    rootLength B i = (if r%2 = 0 then rootLength B a else rootLength B b) →
    P *ᵥ unitRoot B i = stair m (r+1) • unitRoot B a + stair m r • unitRoot B b →
    GoodOrShort B N (v*P) i := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro r v P P' a b hv hr hrm hN hne hP hP' hab hba hodd hlen hvec
    have hPwalk : Walk B r P := by
      rw [hP, show r = 1+(r-1) by omega]
      exact walk_mul (simple_walk a) hP'
    rcases past l (by omega) v hv a with hga | ⟨l',hl',hva⟩
    swap
    · right
      refine ⟨l'+(r-1)+1, by omega, ?_⟩
      rw [hP, ← mul_assoc v]
      exact (walk_mul hva hP').snoc i
    rcases past l (by omega) v hv b with hgb | hbshort
    · left
      by_cases hend : r+1=m
      · have hl : rootLength B i = rootLength B b := by
          split at hlen <;> first | exact hlen | exact hlen.trans (hodd (by omega))
        have hu : P *ᵥ unitRoot B i = unitRoot B b := by
          rw [hvec, hend, (stair_last hm).1, show r=m-1 by omega, (stair_last hm).2, zero_smul, zero_add, one_smul]
        have he : P *ᵥ FLK.root i = FLK.root b := by
          rw [← from_unitRoot hB i, Matrix.mulVec_smul, hu, hl, from_unitRoot hB]
        rwa [← Matrix.mulVec_mulVec, he]
      · have hcomb : (v*P) *ᵥ FLK.root i =
            (rootLength B i * (stair m (r+1) * (rootLength B a)⁻¹)) • (v *ᵥ FLK.root a) +
            (rootLength B i * (stair m r * (rootLength B b)⁻¹)) • (v *ᵥ FLK.root b) := by
          rw [← Matrix.mulVec_mulVec]
          conv_lhs => rw [← from_unitRoot hB i, Matrix.mulVec_smul, hvec]
          simp only [unitRoot, smul_add, Matrix.mulVec_add, Matrix.mulVec_smul, smul_smul]
        rw [hcomb]
        apply good_pair hga hgb
        · intro h
          have he := Matrix.mulVec_injective_of_isUnit (walk_unit hB hv) h
          have h := congrFun he a
          simp [FLK.root, Pi.single_eq_of_ne hne] at h
        · exact root_ne_zero hB (action_root (walk_group hv) (simple_isRoot a))
        · exact root_ne_zero hB (action_root (walk_group hv) (simple_isRoot b))
        · exact mul_pos (rootLength_pos hB _) (mul_pos (stair_pos hm (by omega) (by omega)) (inv_pos.mpr (rootLength_pos hB _)))
        · exact mul_pos (rootLength_pos hB _) (mul_pos (stair_pos hm hr hrm) (inv_pos.mpr (rootLength_pos hB _)))
    · obtain ⟨l',hl',hvb⟩ := hbshort
      by_cases hend : r+1=m
      · have hl : rootLength B i = rootLength B b := by
          split at hlen <;> first | exact hlen | exact hlen.trans (hodd (by omega))
        have hu : P *ᵥ unitRoot B i = unitRoot B b := by
          rw [hvec, hend, (stair_last hm).1, show r=m-1 by omega, (stair_last hm).2, zero_smul, zero_add, one_smul]
        have he : P *ᵥ FLK.root i = FLK.root b := by
          rw [← from_unitRoot hB i, Matrix.mulVec_smul, hu, hl, from_unitRoot hB]
        right
        refine ⟨l'+r, by omega, ?_⟩
        rw [mul_assoc, conjugate_simple hB (walk_group hPwalk) he, ← mul_assoc]
        exact walk_mul hvb hPwalk
      · have hnew : (FLK.sref B b * P) *ᵥ unitRoot B i =
            stair m (r+1+1) • unitRoot B b + stair m (r+1) • unitRoot B a := by
          rw [← Matrix.mulVec_mulVec, hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hba, reflect_self hB,
            show r+1+1 = r+2 by omega, stair_rec hm r]
          module
        have hh := ih l' hl' (r+1) (v*FLK.sref B b) (FLK.sref B b * P) P b a hvb
          (by omega) (by omega) (by omega) hne.symm rfl (by simpa using hPwalk) hba hab
          (fun h => (hodd h).symm) (by split at hlen <;> split <;> first | assumption | omega) hnew
        rwa [mul_assoc, ← mul_assoc (FLK.sref B b), simple_square hB, one_mul] at hh

theorem good_or_shorten (hB : FLK.IsFinIrr B) (N : ℕ) :
    ∀ w, Walk B N w → ∀ i, GoodOrShort B N w i := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro w hw i
    cases hw with
    | nil => left; simpa using good_simple i
    | @snoc k v hv j =>
      by_cases he : i=j
      · subst j
        right
        exact ⟨k, by omega, by rwa [mul_assoc, simple_square hB, mul_one]⟩
      · obtain ⟨m,hm,hangle,hodd⟩ := hB.1.2 j i (Ne.symm he)
        have hang : B j i = -(rootLength B j * rootLength B i)*Real.cos (Real.pi/m) := by
          simpa [rootLength, Real.sqrt_mul hB.1.1.diag_pos.le] using hangle
        have hang' : B i j = -(rootLength B i * rootLength B j)*Real.cos (Real.pi/m) := by
          have hs : B i j = B j i := hB.1.1.isHermitian.apply j i
          rw [hs, hang, mul_comm (rootLength B i)]
        apply alternating_descent hB hm i ih k 1 v (FLK.sref B j) 1 j i hv (by decide) (by omega)
          (by omega) (Ne.symm he) (mul_one _).symm Walk.nil (reflect_pair hB j i _ hang) (reflect_pair hB i j _ hang')
          (fun h => congrArg Real.sqrt (hodd h)) (by simp)
        rw [reflect_pair hB j i _ hang, stair_rec hm 0, stair_one hm, show stair m 0=0 by simp [stair]]
        module

theorem good_signed_word (hB : FLK.IsFinIrr B) (N : ℕ) :
    ∀ w, Walk B N w → ∀ i, GoodRoot (w *ᵥ FLK.root i) ∨ GoodRoot (-(w *ᵥ FLK.root i)) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro w hw i
    rcases good_or_shorten hB N w hw i with hg | ⟨k,hk,hw'⟩
    · exact Or.inl hg
    · have h := ih k hk _ hw' i
      rw [← Matrix.mulVec_mulVec, simple_flip hB i, Matrix.mulVec_neg, neg_neg] at h
      exact h.symm

theorem good_signed_root (hB : FLK.IsFinIrr B) {r : FLK.Vec n} (hr : FLK.IsRoot B r) :
    GoodRoot r ∨ GoodRoot (-r) := by
  obtain ⟨g,i,hg,rfl⟩ := hr
  obtain ⟨k,hk⟩ := group_walk hg
  exact good_signed_word hB k g hk i

theorem root_sign_coherence (hB : FLK.IsFinIrr B) (r : FLK.Vec n) (hr : FLK.IsRoot B r) :
    (∀ i, 0 ≤ r i) ∨ (∀ i, r i ≤ 0) := by
  rcases good_signed_root hB hr with h | h
  · exact Or.inl h.1
  · exact Or.inr fun i => neg_nonneg.mp (h.1 i)

theorem simple_ray_reduced (hB : FLK.IsFinIrr B) (i : Fin n) (a : ℝ) (ha : 0 < a)
    (hr : FLK.IsRoot B (a • FLK.root i)) : a = 1 := by
  rcases good_signed_root hB hr with h | h
  · exact h.2 i a ha rfl
  · have hh := h.1 i
    simp [FLK.root] at hh
    linarith

theorem offdiag_nonpos (hB : FLK.IsFinIrr B) {i j : Fin n} (hi : i ≠ j) : B i j ≤ 0 := by
  obtain ⟨m,hm,h,_⟩ := hB.1.2 i j hi
  rw [h]
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _))
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · have hp : 0 ≤ Real.pi / m := by positivity
    linarith [Real.pi_pos]
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr
    have h : (2:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)]

noncomputable def adjacency (B : FLK.Mat n) (χ : Fin n → ℤ) := FLK.colProd B χ 0 + FLK.colProd B χ 1

theorem adjacency_colours (he : e = 0 ∨ e = 1) :
    adjacency B χ = FLK.colProd B χ e + FLK.colProd B χ (1-e) := by
  rcases he with rfl | rfl <;> simp [adjacency, add_comm]

theorem adjacency_act (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (x : FLK.Vec n) (i : Fin n) :
    (adjacency B χ *ᵥ x) i = 2*x i - (2/B i i)*(B *ᵥ x) i := by
  rw [adjacency, Matrix.add_mulVec, Pi.add_apply, colour_act_at hB, colour_act_at hB]
  rcases hχ.1 i with h | h <;> simp [h] <;> ring

theorem adjacency_entries (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (i j : Fin n) :
    adjacency B χ i j = if i=j then 0 else -(2/B i i)*B i j := by
  have h := adjacency_act hB hχ (FLK.root j) i
  by_cases he : i=j
  · subst j
    simpa [FLK.root, Matrix.col_apply, (hB.1.1.diag_pos (i := i)).ne'] using h
  · simpa [FLK.root, Matrix.col_apply, Pi.single_eq_of_ne he, he] using h

theorem adjacency_nonneg (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (i j : Fin n) :
    0 ≤ adjacency B χ i j := by
  rw [adjacency_entries hB hχ]
  split
  · rfl
  · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_nonneg (by norm_num) hB.1.1.diag_pos.le))
      (offdiag_nonpos hB (by assumption))

theorem positive_weight (hB : FLK.IsFinIrr B) :
    ∃ p : FLK.Vec n, (∀ i, 0 < p i) ∧ B *ᵥ p = fun _ => 1 := by
  let p := B⁻¹ *ᵥ (fun _ => (1:ℝ))
  have hp : B *ᵥ p = fun _ => 1 := by
    dsimp [p]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.1.1.det_pos.ne'), Matrix.one_mulVec]
  let y (i : Fin n) := min (p i) 0
  let z (i : Fin n) := max (p i) 0
  have hde : p = y + z := by
    funext i
    change p i = min (p i) 0 + max (p i) 0
    rw [min_add_max,add_zero]
  have hcross : 0 ≤ FLK.form B y z := by
    unfold FLK.form dotProduct Matrix.mulVec
    apply Finset.sum_nonneg
    intro i _
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_nonneg
    intro j _
    by_cases hh : i=j
    · subst j
      rcases le_total (p i) 0 with hl | hl <;> simp [y,z,hl]
    · exact mul_nonneg_of_nonpos_of_nonpos (min_le_right _ _) (mul_nonpos_of_nonpos_of_nonneg
        (offdiag_nonpos hB hh) (le_max_right _ _))
  have hy0 : y = 0 := by
    by_contra hh
    have hpos : 0 < FLK.form B y y := by simpa [FLK.form] using hB.1.1.dotProduct_mulVec_pos hh
    have hle : FLK.form B y p ≤ 0 := by
      simp only [FLK.form,hp,dotProduct,mul_one]
      exact Finset.sum_nonpos fun _ _ => min_le_right _ _
    have he : FLK.form B y p = FLK.form B y y + FLK.form B y z := by
      conv_lhs => rw [hde,FLK.form,Matrix.mulVec_add,dotProduct_add]
      rfl
    linarith
  have hnn (i : Fin n) : 0 ≤ p i := by
    have hh : min (p i) 0 = 0 := congrFun hy0 i
    exact hh ▸ min_le_left _ _
  refine ⟨p, fun i => ?_, hp⟩
  by_contra! hh
  have hz := le_antisymm hh (hnn i)
  have hle : (B *ᵥ p) i ≤ 0 := by
    change ∑ j, B i j * p j ≤ 0
    apply Finset.sum_nonpos
    intro j _
    by_cases he : i=j
    · subst j; simp [hz]
    · exact mul_nonpos_of_nonpos_of_nonneg (offdiag_nonpos hB he) (hnn j)
  rw [hp] at hle
  norm_num at hle

theorem concave_sequence_impossible (y t : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hy : ∀ k, 0 ≤ y k) (ht : ∀ k, 0 ≤ t k) (h₀ : 0 < y 0) (hb : ∀ k, y k ≤ C*t k)
    (hrec : ∀ k, y (k+2) = 2*y (k+1) - y k - t (k+1)) : False := by
  let d (k : ℕ) := y (k+1) - y k
  have hd : Antitone d := antitone_nat_of_succ_le fun k => by dsimp [d]; linarith [hrec k, ht (k+1)]
  have hd₀ (k : ℕ) : 0 ≤ d k := by
    by_contra! hh
    have hlin (j : ℕ) : y (k+j) ≤ y k + (j:ℝ)*d k := by
      induction j with
      | zero => simp
      | succ j ih =>
        have h := hd (show k ≤ k+j by omega)
        change y (k+j+1) - y (k+j) ≤ d k at h
        rw [Nat.add_succ, Nat.cast_succ, add_mul, one_mul]
        linarith only [h, ih]
    obtain ⟨j,hj⟩ := exists_nat_gt (y k / -(d k))
    have h' := (div_lt_iff₀ (neg_pos.mpr hh)).mp hj
    nlinarith [hlin j, hy (k+j)]
  have hmono : Monotone y := monotone_nat_of_le_succ fun k => sub_nonneg.mp (hd₀ k)
  let ε := y 0/C
  have he : 0 < ε := div_pos h₀ hC
  have hlower (k : ℕ) : ε ≤ t k := (div_le_iff₀ hC).mpr (by rw [mul_comm]; exact (hmono (Nat.zero_le k)).trans (hb k))
  have hlin (k : ℕ) : d k ≤ d 0 - (k:ℝ)*ε := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hdec : d (k+1) = d k - t (k+1) := by dsimp [d]; linarith [hrec k]
      rw [hdec]; push_cast
      linarith [hlower (k+1)]
  obtain ⟨k,hk⟩ := exists_nat_gt (d 0 / ε)
  linarith [(div_lt_iff₀ he).mp hk, hlin k, hd₀ k]

noncomputable def chain (H : FLK.Mat n) : ℕ → FLK.Mat n
  | 0 => 1
  | 1 => H
  | k+2 => H*chain H (k+1) - chain H k

theorem chain_commute (H : FLK.Mat n) : ∀ k, Commute (chain H k) H
  | 0 => Commute.one_left _
  | 1 => Commute.refl _
  | k+2 => ((Commute.refl H).mul_left (chain_commute H (k+1))).sub_left (chain_commute H k)

def tone (a : ℤ) (k : ℕ) := if k%2=0 then a else 1-a

theorem tone_succ (a : ℤ) (k : ℕ) : tone a (k+1) = 1-tone a k := by
  unfold tone; split <;> split <;> omega

theorem tone_other (a : ℤ) (k : ℕ) : tone (1-a) k = 1-tone a k := by
  unfold tone; split <;> omega

theorem tone_binary {a : ℤ} (h : a=0 ∨ a=1) (k : ℕ) : tone a k=0 ∨ tone a k=1 := by
  unfold tone; split <;> omega

def Supported (χ : Fin n → ℤ) (a : ℤ) (v : FLK.Vec n) : Prop := ∀ j, χ j ≠ a → v j=0

theorem chain_support (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (i : Fin n) :
    ∀ k, Supported χ (tone (χ i) k) ((chain (adjacency B χ) k).col i) := by
  let H := adjacency B χ
  have hstep (a : ℤ) (ha : a=0 ∨ a=1) (x : FLK.Vec n) (hx : Supported χ a x) :
      Supported χ (1-a) (H *ᵥ x) := by
    intro j hj
    have hj' := hχ.1 j
    have hja : χ j=a := by omega
    change ∑ l, H j l * x l = 0
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : χ l=a
    · have he : H j l=0 := by
        rw [show H=adjacency B χ by rfl, adjacency_entries hB hχ]
        split
        · rfl
        · rw [same_colour_orthogonal hχ (by assumption) (hja.trans hl.symm), mul_zero]
      simp [he]
    · simp [hx _ hl]
  have hc (k : ℕ) : (chain H (k+2)).col i = H *ᵥ (chain H (k+1)).col i - (chain H k).col i := by
    ext j; rfl
  change ∀ k, Supported χ (tone (χ i) k) ((chain H k).col i)
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro j hj
    have hn : j ≠ i := fun h => hj (h ▸ rfl)
    simp [chain, Matrix.col_apply, hn]
  | one =>
    have hh := hstep (χ i) (hχ.1 i) (FLK.root i) (by
      intro j hj
      have hn : j ≠ i := fun h => hj (h ▸ rfl)
      simp [FLK.root,Pi.single_eq_of_ne hn])
    simpa [tone, chain, FLK.root, Matrix.mulVec_single_one] using hh
  | more k h₀ h₁ =>
    have hh := hstep _ (tone_binary (hχ.1 i) (k+1)) _ h₁
    intro j hj
    rw [hc,Pi.sub_apply]
    rw [tone_succ] at hj
    rw [hh j hj, h₀ j (by rw [tone_succ] at hj; omega), sub_zero]

noncomputable def alt (B : FLK.Mat n) (χ : Fin n → ℤ) (a : ℤ) : ℕ → FLK.Mat n
  | 0 => 1
  | k+1 => FLK.colProd B χ (tone a k) * alt B χ a k

theorem alt_inW (hχ : FLK.IsBip B χ) (a : ℤ) : ∀ k, FLK.InW B (alt B χ a k)
  | 0 => ⟨[],rfl⟩
  | k+1 => group_product (col_in_group hχ) (alt_inW hχ a k)

theorem supported_actions (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) {a : ℤ} (ha : a=0 ∨ a=1)
    {x : FLK.Vec n} (hx : Supported χ a x) :
    FLK.colProd B χ a *ᵥ x = -x ∧ FLK.colProd B χ (1-a) *ᵥ x = adjacency B χ *ᵥ x + x := by
  have h : x ∈ FLK.Neg (FLK.colProd B χ a) := by
    rw [colour_neg hB hχ]
    apply supported_mem_VL
    simpa [colourNodes,Supported] using hx
  refine ⟨mem_neg.mp h, ?_⟩
  rw [adjacency_colours ha, Matrix.add_mulVec, mem_neg.mp h]
  abel

theorem alternating_columns (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (i : Fin n) :
    ∀ k, alt B χ (1-χ i) (k+1) *ᵥ FLK.root i =
      (chain (adjacency B χ) (k+1)).col i + (chain (adjacency B χ) k).col i := by
  let H := adjacency B χ
  intro k
  induction k with
  | zero =>
    have hs : Supported χ (χ i) (FLK.root i) := by
      intro j hj
      have hn : j ≠ i := fun h => hj (h ▸ rfl)
      simp [FLK.root,Pi.single_eq_of_ne hn]
    have h := (supported_actions hB hχ (hχ.1 i) hs).2
    have hone : (1 : FLK.Mat n).col i = FLK.root i := (Matrix.mulVec_single_one _ i).symm.trans (Matrix.one_mulVec _)
    simpa [alt,tone,chain,hone,FLK.root,Matrix.mulVec_single_one] using h
  | succ k ih =>
    let v (r : ℕ) := (chain H r).col i
    have h₀ := supported_actions hB hχ (tone_binary (hχ.1 i) k) (chain_support hB hχ i k)
    have h₁ := supported_actions hB hχ (tone_binary (hχ.1 i) (k+1)) (chain_support hB hχ i (k+1))
    have hc : v (k+1+1) = H *ᵥ v (k+1) - v k := by ext j; rfl
    rw [alt, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, tone_other, h₁.2]
    rw [tone_succ, sub_sub_cancel, h₀.1]
    change H *ᵥ v (k+1) + v (k+1) + -v k = v (k+1+1)+v (k+1)
    rw [hc]; abel

theorem chain_next_nonneg (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (k : ℕ)
    (hC : ∀ i j, 0 ≤ chain (adjacency B χ) k i j)
    (hn : ∀ i, (chain (adjacency B χ) k).col i ≠ 0) :
    ∀ j i, 0 ≤ chain (adjacency B χ) (k+1) j i := by
  intro j i
  let H := adjacency B χ
  let x := (chain H k).col i
  let y := (chain H (k+1)).col i
  have disj (p : Fin n) : x p=0 ∨ y p=0 := by
    by_cases h : χ p=tone (χ i) k
    · right
      exact chain_support hB hχ i (k+1) p (by rw [tone_succ,h]; omega)
    · exact Or.inl (chain_support hB hχ i k p h)
  have hh : FLK.IsRoot B (y+x) := by
    rw [show y+x = _ from (alternating_columns hB hχ i k).symm]
    exact action_root (alt_inW hχ _ _) (simple_isRoot i)
  rcases root_sign_coherence hB _ hh with h | h
  · rcases disj j with h₁ | h₂
    · change 0 ≤ y j
      simpa [Pi.add_apply,h₁] using h j
    · exact h₂.ge
  · exfalso
    apply hn i
    ext p
    rcases disj p with h₁ | h₂
    · exact h₁
    · change x p = 0
      have hh := h p
      change y p + x p ≤ 0 at hh
      rw [h₂,zero_add] at hh
      exact le_antisymm hh (hC p i)

theorem zero_column_propagates (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
    (C : FLK.Mat n) (hc : Commute C (adjacency B χ)) (hnn : ∀ i j, 0 ≤ C i j)
    {p : Fin n} (hp : C.col p=0) : C=0 := by
  classical
  let S := Finset.univ.filter fun i => C.col i=0
  have hmem (i : Fin n) : i ∈ S ↔ C.col i=0 := by simp [S]
  by_cases hs : S=Finset.univ
  · ext i j
    exact congrFun ((hmem j).mp (hs ▸ Finset.mem_univ _)) i
  · obtain ⟨i,hi,j,hj,hedge⟩ := hB.2.2 S ⟨p,(hmem p).mpr hp⟩ hs
    exfalso
    apply hj; apply (hmem j).mpr
    ext l
    have he : i ≠ j := fun h => hj (h ▸ hi)
    have hji : B j i ≠ 0 := by rwa [show B j i = B i j from hB.1.1.isHermitian.apply i j]
    have hpos : 0 < adjacency B χ j i := by
      rw [adjacency_entries hB hχ, ite_eq_right (Ne.symm he)]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos (by norm_num) hB.1.1.diag_pos))
        (lt_of_le_of_ne (offdiag_nonpos hB (Ne.symm he)) hji)
    have heq : (∑ a, C l a * adjacency B χ a i) = 0 := by
      change (C * adjacency B χ) l i = 0
      rw [hc.eq, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [show C k i=0 from congrFun ((hmem i).mp hi) k, mul_zero]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg (hnn l a) (adjacency_nonneg hB hχ a i))).mp heq j (Finset.mem_univ _)
    exact (mul_eq_zero.mp hz).resolve_right hpos.ne'

theorem some_chain_zero (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
    ∃ k, (∀ i j, 0 ≤ chain (adjacency B χ) k i j) ∧ chain (adjacency B χ) (k+1)=0 := by
  classical
  let H := adjacency B χ
  let C := chain H
  by_contra hn
  have hpos (k : ℕ) : (∀ i j, 0 ≤ C k i j) ∧ C k ≠ 0 := by
    induction k with
    | zero =>
      constructor
      · intro i j
        simp [C,chain,Matrix.one_apply]; split <;> norm_num
      · have h := hB.2.1
        let i : Fin n := ⟨0,h⟩
        intro hz
        have hh := congrArg (fun M : FLK.Mat n => M i i) hz
        simp [C,chain] at hh
    | succ k ih =>
      refine ⟨chain_next_nonneg hB hχ k ih.1 (fun i hz => ih.2 (zero_column_propagates hB hχ _ (chain_commute H k) ih.1 hz)), ?_⟩
      exact fun hz => hn ⟨k,ih.1,hz⟩
  obtain ⟨p,hp,hpB⟩ := positive_weight hB
  let w (i : Fin n) := B i i * p i / 2
  have hw (i : Fin n) : 0 < w i := div_pos (mul_pos hB.1.1.diag_pos (hp i)) (by norm_num)
  let v (k : ℕ) := C k *ᵥ (fun _ => (1:ℝ))
  let y (k : ℕ) := w ⬝ᵥ v k
  let t (k : ℕ) := ∑ i, v k i
  have hv (k : ℕ) (i : Fin n) : 0 ≤ v k i := by
    change 0 ≤ ∑ j, C k i j * 1
    exact Finset.sum_nonneg fun j _ => mul_nonneg ((hpos k).1 i j) zero_le_one
  let K := 1 + ∑ i, w i
  have hsum : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => (hw i).le
  have hK : 0 < K := by dsimp [K]; linarith
  apply concave_sequence_impossible y t K hK
  · intro k; exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (hv k i)
  · intro k; exact Finset.sum_nonneg fun i _ => hv k i
  · have h : y 0 = ∑ i, w i := by simp [y,v,C,chain,dotProduct]
    rw [h]
    exact Finset.sum_pos' (fun i _ => (hw i).le) ⟨⟨0,hB.2.1⟩, Finset.mem_univ _, hw _⟩
  · intro k
    dsimp only [y,t,dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (hv k i)
    have hh := Finset.single_le_sum (f := w) (fun j _ => (hw j).le) (Finset.mem_univ i)
    dsimp only [K]; linarith
  · intro k
    have hrec : v (k+2) = H *ᵥ v (k+1) - v k := by
      simp only [v,C,chain,Matrix.sub_mulVec,Matrix.mulVec_mulVec]
    have hact (x : FLK.Vec n) : w ⬝ᵥ (H *ᵥ x) = 2*(w ⬝ᵥ x) - ∑ i, x i := by
      have he := form_symm hB p x
      simp only [FLK.form,hpB,dotProduct,mul_one] at he
      unfold dotProduct
      rw [← he,Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [show H=adjacency B χ by rfl, adjacency_act hB hχ]
      dsimp only [w]
      field_simp [(hB.1.1.diag_pos (i := i)).ne']
    change w ⬝ᵥ v (k+2) = _
    rw [hrec,dotProduct_sub,hact]
    dsimp only [y,t]
    ring

theorem alt_peel (a : ℤ) : ∀ k, alt B χ a (k+1) = alt B χ (1-a) k * FLK.colProd B χ a
  | 0 => by simp [alt,tone]
  | k+1 => by
    change FLK.colProd B χ (tone a (k+1)) * alt B χ a (k+1) =
      (FLK.colProd B χ (tone (1-a) k) * alt B χ (1-a) k) * FLK.colProd B χ a
    rw [alt_peel a k,tone_succ,tone_other,mul_assoc]

theorem alt_even (a : ℤ) : ∀ s, alt B χ a (2*s) = (FLK.colProd B χ (1-a)*FLK.colProd B χ a)^s
  | 0 => by simp [alt]
  | s+1 => by
    rw [show 2*(s+1) = 2*s+1+1 by omega, alt, alt, alt_even a s,
      show tone a (2*s+1)=1-a by simp [tone], show tone a (2*s)=a by simp [tone], pow_succ']
    simp only [mul_assoc]

theorem alternating_endpoint (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) {k : ℕ}
    (hz : chain (adjacency B χ) (k+1) = 0) {a : ℤ} (ha : a=0 ∨ a=1) :
    alt B χ a (k+2) = -chain (adjacency B χ) k := by
  let H := adjacency B χ
  have hnext : chain H (k+2) = -chain H k := by rw [chain, show chain H (k+1)=0 from hz, mul_zero, zero_sub]
  ext j i
  suffices hh : alt B χ a (k+2) *ᵥ FLK.root i = (-chain H k) *ᵥ FLK.root i from
    (by simpa only [FLK.root,Matrix.mulVec_single_one,Matrix.col_apply] using congrFun hh j)
  rw [Matrix.neg_mulVec, show chain H k *ᵥ FLK.root i = (chain H k).col i from Matrix.mulVec_single_one _ _]
  by_cases he : a = χ i
  · subst a
    rw [alt_peel, ← Matrix.mulVec_mulVec, colour_root hB hχ rfl, Matrix.mulVec_neg, alternating_columns hB hχ, hz]
    simp only [show (0 : FLK.Mat n).col i = 0 by rfl, zero_add, H]
  · have ht := hχ.1 i
    have he' : a=1-χ i := by omega
    rw [he', alternating_columns hB hχ i (k+1), hz, show chain (adjacency B χ) (k+1+1) = _ from hnext]
    exact add_zero _

theorem nonnegative_group_element (hB : FLK.IsFinIrr B) {M : FLK.Mat n}
    (hg : FLK.InW B M) (hp : ∀ i j, 0 ≤ M i j) : M = 1 := by
  classical
  have finish {k : ℕ} {g : FLK.Mat n} (h : Walk B k g)
      (hmin : ∀ r, Walk B r g → k ≤ r) (hn : ∀ i j, 0 ≤ g i j) : g = 1 := by
    cases h with
    | nil => rfl
    | @snoc k v hv i =>
      exfalso
      rcases good_or_shorten hB k v hv i with hgood | ⟨r, hr, hrw⟩
      · apply root_ne_zero hB (action_root (walk_group hv) (simple_isRoot i))
        ext j
        have hcol : 0 ≤ ((v * FLK.sref B i) *ᵥ FLK.root i) j := by
          simpa only [FLK.root, Matrix.mulVec_single_one, Matrix.col_apply] using hn j i
        rw [← Matrix.mulVec_mulVec, simple_flip hB, Matrix.mulVec_neg] at hcol
        exact le_antisymm (neg_nonneg.mp hcol) (hgood.1 j)
      · have := hmin r hrw
        omega
  exact finish (Nat.find_spec (group_walk hg)) (fun _ hw => Nat.find_min' (group_walk hg) hw) hp

theorem perpendicular_colour_count (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
    (hneg : FLK.InW B (-1)) :
    {r : FLK.Vec n | FLK.IsPosRoot B r ∧ ∀ i ∈ colourNodes χ 0, (B *ᵥ r) i = 0}.ncard =
      n - (colourNodes χ 0).card := by
  classical
  let a := FLK.colProd B χ 1
  let b := FLK.colProd B χ 0
  obtain ⟨k, hp, hz⟩ := some_chain_zero hB hχ
  have halt := alternating_endpoint hB hχ hz (a := 0) (Or.inl rfl)
  have hg := group_product hneg (alt_inW hχ 0 (k+2))
  rw [halt, neg_mul_neg, one_mul] at hg
  have hM := nonnegative_group_element hB hg hp
  have hk : k % 2 = 0 := by
    by_contra h
    let i : Fin n := ⟨0, hB.2.1⟩
    have hi := hχ.1 i
    have hh := chain_support hB hχ i k i (by simp [tone, h]; omega)
    rw [hM] at hh
    simp at hh
  let s := (k+2)/2
  have hs : k+2 = 2*s := by dsimp [s]; omega
  rw [hs, alt_even, hM] at halt
  have hpow : (a*b)^s = -1 := by simpa [a,b] using halt
  have ha : a*a=1 := colour_square hB hχ
  have hb : b*b=1 := colour_square hB hχ
  have hwa : FLK.InW B a := col_in_group hχ
  have hwb : FLK.InW B b := col_in_group hχ
  have hT : b = -(b*(a*b)^s) := by simp [hpow]
  have hsign (r : FLK.Vec n) (hr : FLK.IsRoot B r) := And.intro (root_ne_zero hB hr) (root_sign_coherence hB r hr)
  have hc : {r : FLK.Vec n | FLK.IsPosRoot B r ∧ b *ᵥ r = r}.ncard = Module.finrank ℝ (FLK.Fix b) := by
    rcases Nat.even_or_odd s with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨hcomm, hl, hr⟩ := reflection_powers ha hb j
      apply conjugate_colour_count hB hχ hsign (simple_ray_reduced hB) _ ((b*a)^j) ((a*b)^j) 0
        (group_pow (group_product hwb hwa) _) (group_pow (group_product hwa hwb) _) hr hl
      calc
        b = -(b*(a*b)^s) := hT
        _ = -(((b*a)^j)*b*(a*b)^j) := by rw [hj, pow_add, ← mul_assoc, hcomm]
    · obtain ⟨hcomm, hl, hr⟩ := reflection_powers ha hb j
      let P := (b*a)^j*b
      let Q := b*(a*b)^j
      have hpq : P*Q = 1 := by
        dsimp [P,Q]; rw [mul_assoc, ← mul_assoc b, hb, one_mul, hr]
      have hqp : Q*P = 1 := by
        dsimp [P,Q]; rw [mul_assoc, ← mul_assoc ((a*b)^j), hl, one_mul, hb]
      apply conjugate_colour_count hB hχ hsign (simple_ray_reduced hB) _ P Q 1
        (group_product (group_pow (group_product hwb hwa) _) hwb)
        (group_product hwb (group_pow (group_product hwa hwb) _)) hpq hqp
      have hlen : s = j+1+j := by omega
      calc
        b = -(b*(a*b)^s) := hT
        _ = -(((b*a)^j*b)*a*(b*(a*b)^j)) := by
          rw [hlen, pow_add, pow_succ, ← mul_assoc, ← mul_assoc, hcomm]
          simp only [mul_assoc]
          rw [hcomm]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (FLK.Fix b) (FLK.Neg b)
  have hcomp := colour_complementary hB hχ (e := 0)
  rw [hcomp.sup_eq_top, hcomp.inf_eq_bot, colour_neg hB hχ, finrank_VL] at hd
  simp at hd
  simp_rw [← fix_iff_pairings hB]
  rw [hc]
  omega

theorem finite_group (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
    Set.Finite {g : FLK.Mat n | FLK.InW B g} := by
  classical
  obtain ⟨k,hp,hz⟩ := some_chain_zero hB hχ
  let M := -chain (adjacency B χ) k
  have hM : FLK.InW B M := by
    change FLK.InW B (-chain (adjacency B χ) k)
    rw [← alternating_endpoint hB hχ hz (a := 0) (Or.inl rfl)]
    exact alt_inW hχ 0 (k+2)
  obtain ⟨d,hd⟩ := group_walk hM
  have hu := walk_unit hB hd
  have bounded {r : ℕ} {g : FLK.Mat n} (w : Walk B r g)
      (hmin : ∀ l, Walk B l g → r ≤ l) : ∃ l ≤ d, Walk B l (M*g) := by
    induction w with
    | nil => exact ⟨d,le_rfl,by simpa using hd⟩
    | @snoc r g w i ih =>
      have hprev (l) (h : Walk B l g) : r ≤ l := by have := hmin _ (h.snoc i); omega
      obtain ⟨l,hl,hw⟩ := ih hprev
      rcases good_or_shorten hB r g w i with hgood | ⟨s,hs,hw'⟩
      · rcases good_or_shorten hB l (M*g) hw i with hgood' | ⟨s,hs,hw'⟩
        · exfalso
          let y := g *ᵥ FLK.root i
          have hh : M *ᵥ y = 0 := by
            ext a
            have h₁ := hgood'.1 a
            rw [← Matrix.mulVec_mulVec] at h₁
            apply le_antisymm _ h₁
            rw [show M = -chain (adjacency B χ) k from rfl, Matrix.neg_mulVec]
            change -(∑ j, chain (adjacency B χ) k a j * y j) ≤ 0
            exact neg_nonpos.mpr (Finset.sum_nonneg (fun j _ => mul_nonneg (hp a j) (hgood.1 j)))
          apply root_ne_zero hB (action_root (group_product hM (walk_group w)) (simple_isRoot i))
          simpa only [← Matrix.mulVec_mulVec] using hh
        · exact ⟨s,by omega,by simpa only [mul_assoc] using hw'⟩
      · have := hmin _ hw'; omega
  have layers (l : ℕ) : Set.Finite {g : FLK.Mat n | Walk B l g} := by
    induction l with
    | zero =>
      apply (Set.finite_singleton 1).subset
      rintro g (w : Walk B 0 g)
      cases w
      rfl
    | succ l ih =>
      apply (ih.prod (Set.finite_univ (α := Fin n)) |>.image
        (fun gi : FLK.Mat n × Fin n => gi.1 * FLK.sref B gi.2)).subset
      rintro g (w : Walk B (l+1) g)
      cases w with
      | snoc w i => exact ⟨(_,i),⟨w,Set.mem_univ _⟩,rfl⟩
  have hh := (Finset.range (d+1)).finite_toSet.biUnion (fun j _ => layers j)
  apply Set.Finite.of_finite_image (f := fun g : FLK.Mat n => M*g) _ hu.mul_right_injective.injOn
  apply hh.subset
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨l,hl,hw⟩ := bounded (Nat.find_spec (group_walk hg))
    (fun j hj => Nat.find_min' (group_walk hg) hj)
  exact Set.mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr (by omega),hw⟩

end FLKAux

open L65C31

open scoped RealInnerProductSpace

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {α : ι → V}

open Matrix

theorem gram_pair {n : ℕ} (β : Fin n → V) (i : Fin n) (x : FLK.Vec n) :
    ((Matrix.gram ℝ β) *ᵥ x) i = ⟪β i, Fintype.linearCombination ℝ β x⟫ := by
  simp [Matrix.mulVec, dotProduct, Fintype.linearCombination_apply, inner_sum,
    real_inner_smul_right, mul_comm]

theorem word_coordinates {n : ℕ} (β : Fin n → V)
    (hB : FLK.IsFinIrr (Matrix.gram ℝ β)) (l : List (Fin n)) (x : FLK.Vec n) :
    Fintype.linearCombination ℝ β ((l.map (FLK.sref (Matrix.gram ℝ β))).prod *ᵥ x) =
      (l.map (fun j => sref (β j))).prod (Fintype.linearCombination ℝ β x) := by
  have step (i : Fin n) (y : FLK.Vec n) :
      Fintype.linearCombination ℝ β (FLK.sref (Matrix.gram ℝ β) i *ᵥ y) =
        sref (β i) (Fintype.linearCombination ℝ β y) := by
    rw [FLKAux.sref_eq, Matrix.sub_mulVec, Matrix.one_mulVec, FLKAux.correction_act hB,
      map_sub, map_smul, gram_pair, FLK.root, Fintype.linearCombination_apply_single, one_smul]
    simp only [Matrix.gram_apply, sref, LinearMap.coe_mk, AddHom.coe_mk, div_mul_eq_mul_div]
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, Module.End.mul_apply,
      step, ih]

theorem lift_word {n : ℕ} {C : Finset ι} (e : Fin n ≃ ↥C)
    (l : List ι) (hl : ∀ i ∈ l, i ∈ C) :
    ∃ k : List (Fin n), k.map (fun j => (e j).val) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons i l ih =>
    obtain ⟨k, hk⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    exact ⟨e.symm ⟨i, hl i List.mem_cons_self⟩ :: k, by simp [hk]⟩

theorem connected_gram {C : Finset ι} {n : ℕ} (e : Fin n ≃ ↥C)
    (hli : LinearIndependent ℝ α) (hn : ∀ i, ‖α i‖ = 1)
    (ha : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (hc : Connected α (C : Set ι)) : FLK.IsFinIrr (Matrix.gram ℝ (fun j => α (e j))) := by
  classical
  let f (j : Fin n) : ι := (e j).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let β := α ∘ f
  let B := Matrix.gram ℝ β
  change FLK.IsFinIrr B
  have hd (j : Fin n) : B j j = 1 := by
    change ⟪α (f j), α (f j)⟫ = 1
    rw [real_inner_self_eq_norm_sq, hn]; norm_num
  obtain ⟨i, hi⟩ := hc.1
  refine ⟨⟨Matrix.posDef_gram_of_linearIndependent (hli.comp f hf), ?_⟩,
    Nat.zero_lt_of_lt (e.symm ⟨i,hi⟩).isLt, ?_⟩
  · intro j k hjk
    obtain ⟨m, hm, he⟩ := ha _ _ (hf.ne hjk)
    exact ⟨m, hm, by simpa [hd, hn, B, β, f, real_inner_self_eq_norm_sq] using he,
      fun _ => (hd _).trans (hd _).symm⟩
  · intro S hS hne
    obtain ⟨p, hp⟩ := hS
    obtain ⟨q, hq⟩ : ∃ q, q ∉ S := by
      by_contra! hh
      exact hne (Finset.eq_univ_of_forall hh)
    by_contra! hnedge
    have closed {j : ι} (path : Relation.ReflTransGen (AdjIn α (C : Set ι)) (f p) j) :
        ∃ k ∈ S, f k = j := by
      induction path with
      | refl => exact ⟨p,hp,rfl⟩
      | @tail u v _ h ih =>
        obtain ⟨k,hk,rfl⟩ := ih
        let j := e.symm ⟨v,h.2.1⟩
        have hj : f j = v := by simp [f,j]
        refine ⟨j, ?_, hj⟩
        by_contra hnot
        apply h.2.2.2
        rw [← hj]
        exact hnedge k hk j hnot
    obtain ⟨k, hk, he⟩ := closed (hc.2 (f p) (e p).property (f q) (e q).property)
    exact hq (hf he ▸ hk)

theorem reindex_sum {C : Finset ι} {n : ℕ} (e : Fin n ≃ ↥C) (c : ι → ℝ) :
    Fintype.linearCombination ℝ (fun j => α (e j)) (fun j => c (e j)) =
      ∑ i ∈ C, c i • α i := by
  rw [Fintype.linearCombination_apply]
  exact (e.sum_comp (fun i : C => c i • α i)).trans (C.sum_coe_sort (fun i => c i • α i))

theorem positive_coordinates {C : Finset ι} {n : ℕ} (e : Fin n ≃ ↥C)
    (hli : LinearIndependent ℝ α) (hB : FLK.IsFinIrr (Matrix.gram ℝ (fun j => α (e j))))
    (a : V) : IsPosRootIn α C a ↔
      ∃ x, FLK.IsPosRoot (Matrix.gram ℝ (fun j => α (e j))) x ∧
        Fintype.linearCombination ℝ (fun j => α (e j)) x = a := by
  classical
  let β : Fin n → V := fun j => α (e j)
  let B := Matrix.gram ℝ β
  let F := Fintype.linearCombination ℝ β
  have hF : Function.Injective F :=
    (hli.comp (fun j : Fin n => (e j).val) (Subtype.val_injective.comp e.injective)).fintypeLinearCombination_injective
  have hroot (j : Fin n) : F (FLK.root j) = β j := by simp [F, FLK.root]
  constructor
  · rintro ⟨⟨g, ⟨l,hl,rfl⟩, i, hi, he⟩, c, hsum, hc⟩
    obtain ⟨k, rfl⟩ := lift_word e l hl
    let j := e.symm ⟨i,hi⟩
    let M := (k.map (FLK.sref B)).prod
    have hv : F (M *ᵥ FLK.root j) = a := by
      rw [show F (M *ᵥ FLK.root j) = (k.map (fun j => sref (β j))).prod (F (FLK.root j))
        from word_coordinates β hB _ _, hroot, he]
      simp [j, β, List.map_map, Function.comp_def]
    refine ⟨M *ᵥ FLK.root j, ⟨⟨M,j,⟨k,rfl⟩,rfl⟩, ?_⟩, hv⟩
    have heq : M *ᵥ FLK.root j = fun s => c (e s) :=
      hF (hv.trans (hsum.trans (reindex_sum e c).symm))
    intro s
    rw [heq]; exact hc _ (e s).property
  · rintro ⟨x, ⟨⟨M, j, ⟨k,rfl⟩, rfl⟩, hpos⟩, rfl⟩
    let x := (k.map (FLK.sref B)).prod *ᵥ FLK.root j
    let c (i : ι) := if hi : i ∈ C then x (e.symm ⟨i,hi⟩) else 0
    have hce : (fun s => c (e s)) = x := by ext s; simp [c, (e s).property]
    refine ⟨⟨_, ⟨k.map (fun j => (e j).val), ?_, rfl⟩, (e j).val, (e j).property, ?_⟩,
      c, ?_, ?_⟩
    · intro i hi
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hi
      exact (e v).property
    · simpa [List.map_map, Function.comp_def, Fintype.linearCombination_apply_single, FLK.root, β] using
        word_coordinates β hB k (FLK.root j)
    · change F x = _
      rw [← hce]
      exact reindex_sum e c
    · intro i hi
      simpa [c,hi,x,B,β] using hpos (e.symm ⟨i,hi⟩)

theorem negation_coordinates {C : Finset ι} {n : ℕ} (e : Fin n ≃ ↥C)
    (hli : LinearIndependent ℝ α) (hB : FLK.IsFinIrr (Matrix.gram ℝ (fun j => α (e j))))
    (hz : LSC31U.HasNegOneIn α C) : FLK.InW (Matrix.gram ℝ (fun j => α (e j))) (-1) := by
  classical
  let β : Fin n → V := fun j => α (e j)
  let B := Matrix.gram ℝ β
  let F := Fintype.linearCombination ℝ β
  have hF : Function.Injective F :=
    (hli.comp (fun j : Fin n => (e j).val) (Subtype.val_injective.comp e.injective)).fintypeLinearCombination_injective
  obtain ⟨_, ⟨l,hl,rfl⟩, hz⟩ := hz
  obtain ⟨k,rfl⟩ := lift_word e l hl
  refine ⟨k, Matrix.ext_of_mulVec_single (fun j => ?_)⟩
  apply hF
  change F ((-1 : FLK.Mat n) *ᵥ FLK.root j) = F ((k.map (FLK.sref B)).prod *ᵥ FLK.root j)
  rw [Matrix.neg_mulVec, Matrix.one_mulVec, map_neg, word_coordinates β hB]
  have hroot : F (FLK.root j) = β j := by simp [F,FLK.root]
  change -(F (FLK.root j)) = (k.map (fun s => sref (β s))).prod (F (FLK.root j))
  rw [hroot]
  simpa [β, List.map_map, Function.comp_def] using
    (hz (β j) (Submodule.subset_span ⟨_, (e j).property, rfl⟩)).symm

theorem component_root_count [DecidableEq ι] {C X : Finset ι}
    (hli : LinearIndependent ℝ α) (hn : ∀ i, ‖α i‖ = 1)
    (ha : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (hc : Connected α (C : Set ι)) (hX : LSC31U.IsColourClass α C X)
    (hz : LSC31U.HasNegOneIn α C) :
    Set.ncard {a : V | IsPosRootIn α C a ∧ ∀ i ∈ C, i ∉ X → ⟪a, α i⟫ = 0} = X.card := by
  classical
  let n := Fintype.card ↥C
  let e : Fin n ≃ ↥C := (Fintype.equivFin _).symm
  let f (i : Fin n) : ι := (e i).val
  let β := α ∘ f
  let B := Matrix.gram ℝ β
  let F := Fintype.linearCombination ℝ β
  let χ (i : Fin n) : ℤ := if f i ∈ X then 1 else 0
  have hB : FLK.IsFinIrr B := connected_gram e hli hn ha hc
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hF : Function.Injective F := (hli.comp f hf).fintypeLinearCombination_injective
  obtain ⟨Y, hU, _, hX, hY⟩ := hX
  have other {i : ι} (hi : i ∈ C) (hx : i ∉ X) : i ∈ Y := by
    rw [← hU, Finset.mem_union] at hi
    exact hi.resolve_left hx
  have hχ : FLK.IsBip B χ := by
    constructor
    · intro i; by_cases hi : f i ∈ X <;> simp [χ, hi]
    · intro i j hij hb
      have hed : (diagram α).Adj (f i) (f j) := ⟨hf.ne hij, hb⟩
      by_cases hi : f i ∈ X <;> by_cases hj : f j ∈ X
      · exact ((hX _ hi _ hj) hed).elim
      · simp [χ,hi,hj]
      · simp [χ,hi,hj]
      · exact ((hY _ (other (e i).property hi) _ (other (e j).property hj)) hed).elim
  have hm (i : Fin n) : i ∈ FLKAux.colourNodes χ 0 ↔ f i ∉ X := by
    by_cases h : f i ∈ X <;> simp [FLKAux.colourNodes, χ, h]
  have hor (x : FLK.Vec n) :
      (∀ j ∈ FLKAux.colourNodes χ 0, (B *ᵥ x) j = 0) ↔
      (∀ i ∈ C, i ∉ X → ⟪F x, α i⟫ = 0) := by
    have hp (j : Fin n) : (B *ᵥ x) j = ⟪F x, α (f j)⟫ :=
      (gram_pair β j x).trans (real_inner_comm _ _)
    constructor
    · intro h i hi hix
      let j := e.symm ⟨i,hi⟩
      have hj : f j = i := by simp [f,j]
      have he := h j ((hm j).mpr (hj ▸ hix))
      rwa [hp, hj] at he
    · intro h j hj
      rw [hp]; exact h _ (e j).property ((hm j).mp hj)
  have hcard : (FLKAux.colourNodes χ 0).card = (C \ X).card := by
    apply Finset.card_bij (fun i _ => f i)
    · intro i hi; exact Finset.mem_sdiff.mpr ⟨(e i).property, (hm i).mp hi⟩
    · exact fun _ _ _ _ he => hf he
    · intro i hi
      let j := e.symm ⟨i,(Finset.mem_sdiff.mp hi).1⟩
      have hj : f j = i := by simp [f,j]
      exact ⟨j, (hm j).mpr (hj ▸ (Finset.mem_sdiff.mp hi).2), hj⟩
  calc
    _ = {x : FLK.Vec n | FLK.IsPosRoot B x ∧
        ∀ j ∈ FLKAux.colourNodes χ 0, (B *ᵥ x) j = 0}.ncard := by
      symm
      apply Set.ncard_congr (fun x _ => F x)
      · intro x hx
        exact ⟨(positive_coordinates e hli hB _).mpr ⟨x,hx.1,rfl⟩, (hor x).mp hx.2⟩
      · exact fun _ _ _ _ he => hF he
      · rintro v ⟨hv, hvperp⟩
        obtain ⟨x, hx, rfl⟩ := (positive_coordinates e hli hB _).mp hv
        exact ⟨x, ⟨hx, (hor x).mpr hvperp⟩, rfl⟩
    _ = n - (FLKAux.colourNodes χ 0).card :=
      FLKAux.perpendicular_colour_count hB hχ (negation_coordinates e hli hB hz)
    _ = _ := by
      have hXC : X ⊆ C := hU ▸ Finset.subset_union_left
      have he := Finset.card_sdiff_add_card_eq_card hXC
      rw [hcard, show n = C.card from Fintype.card_coe C]
      omega

theorem reindexed_colouring [DecidableEq ι] {n : ℕ} {C X Y : Finset ι}
    (e : Fin n ≃ ↥C) (hc : LSC31U.AreColourClasses α C X Y) :
    FLK.IsBip (Matrix.gram ℝ (fun i => α (e i))) (fun i => if (e i).val ∈ X then 0 else 1) := by
  classical
  let f (i : Fin n) := (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hy (i) (h : f i ∉ X) : f i ∈ Y :=
    (Finset.mem_union.mp (hc.1 ▸ (e i).property : f i ∈ X ∪ Y)).resolve_left h
  refine ⟨fun i => by by_cases hi : (e i).val ∈ X <;> simp [hi],?_⟩
  intro i j hij hb
  have hadj : (diagram α).Adj (f i) (f j) := ⟨hf.ne hij,hb⟩
  change (if f i ∈ X then (0:ℤ) else 1) ≠ (if f j ∈ X then 0 else 1)
  by_cases hi : f i ∈ X <;> by_cases hj : f j ∈ X
  · exact (hc.2.2.1 _ hi _ hj hadj).elim
  · simp [hi,hj]
  · simp [hi,hj]
  · exact (hc.2.2.2 _ (hy i hi) _ (hy j hj) hadj).elim

theorem finite_positive_roots [DecidableEq ι] {C X Y : Finset ι}
    (hli : LinearIndependent ℝ α) (hn : ∀ i, ‖α i‖ = 1)
    (ha : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (hc : Connected α (C : Set ι)) (hcols : LSC31U.AreColourClasses α C X Y) :
    Set.Finite {a : V | IsPosRootIn α C a} := by
  classical
  let n := Fintype.card ↥C
  let e : Fin n ≃ ↥C := (Fintype.equivFin _).symm
  let β := fun i : Fin n => α (e i)
  let B := Matrix.gram ℝ β
  have hB : FLK.IsFinIrr B := connected_gram e hli hn ha hc
  have hg := FLKAux.finite_group hB (reindexed_colouring e hcols)
  apply (hg.prod (Set.finite_univ (α := Fin n)) |>.image (fun gi : FLK.Mat n × Fin n =>
    Fintype.linearCombination ℝ β (gi.1 *ᵥ FLK.root gi.2))).subset
  intro a ha'
  obtain ⟨x,⟨⟨g,i,hg,rfl⟩,_⟩,hx⟩ := (positive_coordinates e hli hB a).mp ha'
  exact ⟨(g,i),⟨hg,Set.mem_univ _⟩,hx⟩

theorem coordinates_of_word {n : ℕ} {D : Finset ι}
    (e : Fin n ≃ ↥D) (hB : FLK.IsFinIrr (Matrix.gram ℝ (fun i => α (e i))))
    {g : Module.End ℝ V} (hg : InW α (D : Set ι) g) :
    ∃ M, FLK.InW (Matrix.gram ℝ (fun i => α (e i))) M ∧
      ∀ x, Fintype.linearCombination ℝ (fun i => α (e i)) (M *ᵥ x) =
        g (Fintype.linearCombination ℝ (fun i => α (e i)) x) := by
  obtain ⟨l,hl,rfl⟩ := hg
  obtain ⟨k,rfl⟩ := lift_word e l hl
  refine ⟨_,⟨k,rfl⟩,?_⟩
  intro x
  simpa only [List.map_map,Function.comp_def] using (word_coordinates (fun i => α (e i)) hB k x)

end InvolutionCount

open L65C31 LSC31U LSSUMID

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type} {α : ι → V} {S : Set ι}

theorem word_mono {T : Set ι} (sub : S ⊆ T) {g : Module.End ℝ V}
    (hw : InW α S g) : InW α T g := by
  obtain ⟨l,hl,eq⟩ := hw
  exact ⟨l,fun i hi => sub (hl i hi),eq⟩

open InvolutionCount in
theorem signed_root [DecidableEq ι] (F : DiagramData α) {g : Module.End ℝ V}
    (hg : InW α (F.D : Set ι) g) {i : ι} (hi : i ∈ F.D) :
    IsPosRootIn α F.D (g (α i)) ∨ IsPosRootIn α F.D (-(g (α i))) := by
  classical
  let e := (Fintype.equivFin ↥F.D).symm
  let β := fun j => α (e j)
  let B := Matrix.gram ℝ β
  let m := e.symm ⟨i,hi⟩
  let T := Fintype.linearCombination ℝ β
  have hB : FLK.IsFinIrr B := connected_gram e F.independent F.unit F.angle F.connected
  obtain ⟨M,hM,rep⟩ := coordinates_of_word e hB hg
  let x := Matrix.mulVec M (FLK.root m)
  have root : FLK.IsRoot B x := ⟨M,m,hM,rfl⟩
  have eq : T x = g (α i) := by
    simpa [T,x,FLK.root,β,m] using rep (FLK.root m)
  rcases FLKAux.root_sign_coherence hB _ root with pos|neg
  · exact Or.inl ((positive_coordinates e F.independent hB _).mpr ⟨x,⟨root,pos⟩,eq⟩)
  · exact Or.inr ((positive_coordinates e F.independent hB _).mpr
      ⟨-x,⟨FLKAux.neg_root hB root,fun j => neg_nonneg.mpr (neg j)⟩,(map_neg T x).trans (congrArg Neg.neg eq)⟩)

theorem word_one : InW α S 1 := ⟨[], by simp, by simp⟩

theorem word_mul {g h : Module.End ℝ V} (hg : InW α S g) (hh : InW α S h) :
    InW α S (g * h) := by
  obtain ⟨l, hl, rfl⟩ := hg
  obtain ⟨k, hk, rfl⟩ := hh
  refine ⟨l ++ k, ?_, by simp⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (hl i) (hk i)

theorem reflection_square (a : V) (ha : ‖a‖ = 1) : sref a * sref a = 1 := by
  have h : ⟪a, a⟫ = 1 := by simp [ha]
  ext x
  change x - (2 * ⟪a, x⟫ / ⟪a, a⟫) • a -
    (2 * ⟪a, x - (2 * ⟪a, x⟫ / ⟪a, a⟫) • a⟫ / ⟪a, a⟫) • a = x
  simp only [inner_sub_right, real_inner_smul_right, h, div_one, mul_one]
  module

theorem word_inverse (hα : ∀ i, ‖α i‖ = 1) {g : Module.End ℝ V}
    (hg : InW α S g) : ∃ k, InW α S k ∧ k * g = 1 ∧ g * k = 1 := by
  obtain ⟨l, hl, rfl⟩ := hg
  induction l with
  | nil => exact ⟨1, word_one, by simp, by simp⟩
  | cons i l ih =>
    obtain ⟨k, hk, hk₁, hk₂⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    have hi : InW α S (sref (α i)) :=
      ⟨[i], by simpa using hl i (by simp), by simp⟩
    have hs := reflection_square (α i) (hα i)
    refine ⟨k * sref (α i), word_mul hk hi, ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons]
      rw [mul_assoc, ← mul_assoc (sref (α i)), hs, one_mul, hk₁]
    · simp only [List.map_cons, List.prod_cons]
      rw [mul_assoc, ← mul_assoc _ k, hk₂, one_mul, hs]

theorem word_displacement {S : Set ι} {g : Module.End ℝ V} (hg : InW α S g) (z : V) :
    g z - z ∈ Submodule.span ℝ (α '' S) := by
  obtain ⟨l,hl,rfl⟩ := hg
  induction l with
  | nil => simp
  | cons i l ih =>
    have h := ih (fun j hj => hl j (by simp [hj]))
    let y := (l.map (fun i => sref (α i))).prod z
    have hi := Submodule.subset_span (R := ℝ) (s := α '' S) ⟨i,hl i (by simp),rfl⟩
    change y - (2 * ⟪α i,y⟫ / ⟪α i,α i⟫) • α i - z ∈ _
    rw [show y - (2 * ⟪α i,y⟫ / ⟪α i,α i⟫) • α i - z =
      (y-z) - (2 * ⟪α i,y⟫ / ⟪α i,α i⟫) • α i by abel]
    exact Submodule.sub_mem _ h (Submodule.smul_mem _ _ hi)

theorem normal_components_disjoint {L C E : Finset ι}
    (hC : IsComp α (L : Set ι) (C : Set ι)) (hE : IsComp α (L : Set ι) (E : Set ι))
    (hne : C ≠ E) : Disjoint C E := by
  classical
  let R := AdjIn α (L : Set ι)
  have sym {i j} (h : Relation.ReflTransGen R i j) : Relation.ReflTransGen R j i := by
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.head ⟨he.2.1,he.1,(diagram α).adj_symm he.2.2⟩
  apply Finset.disjoint_left.mpr
  intro a h₁ h₂
  obtain ⟨i,hi,he⟩ := hC
  obtain ⟨j,hj,hf⟩ := hE
  change a ∈ (C : Set ι) at h₁
  change a ∈ (E : Set ι) at h₂
  rw [he] at h₁
  rw [hf] at h₂
  have hij : Relation.ReflTransGen R i j := h₁.2.trans (sym h₂.2)
  apply hne
  apply Finset.coe_injective
  rw [he,hf]
  exact Set.ext fun b => ⟨fun h => ⟨h.1,(sym hij).trans h.2⟩,
    fun h => ⟨h.1,hij.trans h.2⟩⟩

theorem component_colour_card [DecidableEq ι] {L : Finset ι}
    (comps : Finset (Finset ι)) (hc : ∀ C, C ∈ comps ↔ IsComp α (L : Set ι) (C : Set ι))
    (X : Finset ι) : ∑ C ∈ comps, (X ∩ C).card = (X ∩ L).card := by
  classical
  let R := AdjIn α (L : Set ι)
  have hdis : (comps : Set (Finset ι)).PairwiseDisjoint (fun C => X ∩ C) := fun C hC E hE hne =>
    (normal_components_disjoint ((hc _).mp hC) ((hc _).mp hE) hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hun : comps.biUnion (fun C => X ∩ C) = X ∩ L := by
    ext a
    constructor
    · intro ha
      obtain ⟨C,hc',h⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨i,_,he⟩ := (hc C).mp hc'
      have ha' : a ∈ (C : Set ι) := (Finset.mem_inter.mp h).2
      rw [he] at ha'
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,ha'.1⟩
    · intro ha
      obtain ⟨hx,hl⟩ := Finset.mem_inter.mp ha
      let C := L.filter (fun j => Relation.ReflTransGen R a j)
      have hc' : IsComp α (L : Set ι) (C : Set ι) :=
        ⟨a,hl,Set.ext (fun _ => Finset.mem_filter)⟩
      exact Finset.mem_biUnion.mpr ⟨C,(hc _).mpr hc',Finset.mem_inter.mpr ⟨hx,
        Finset.mem_filter.mpr ⟨hl,.refl⟩⟩⟩
  exact (Finset.card_biUnion hdis).symm.trans (congrArg Finset.card hun)

variable [DecidableEq ι]

theorem fixDim_conj (F : DiagramData α) {y t : Module.End ℝ V}
    (h : ConjIn α (F.D : Set ι) y t) : fixDim α F.D y = fixDim α F.D t := by
  obtain ⟨g,hg,conj⟩ := h
  obtain ⟨k,hk,kg,gk⟩ := word_inverse F.unit hg
  have move {s v a : Module.End ℝ V} (ha : InW α (F.D : Set ι) a) (e : v*a=a*s)
      (z : fixedWithin α F.D s) : a z ∈ fixedWithin α F.D v := by
    have h : s z=z := sub_eq_zero.mp z.2.2
    refine ⟨?_,?_⟩
    · change a z ∈ parSpan α F.D
      simpa only [sub_add_cancel] using (parSpan α F.D).add_mem (word_displacement ha z) z.2.1
    · change v (a z) - a z = 0
      exact sub_eq_zero.mpr ((congrArg (fun m : Module.End ℝ V => m (z:V)) e).trans (congrArg a h))
  have back : y*k=k*t := by
    calc
      y*k=(k*(g*y))*k := by rw [←mul_assoc,kg,one_mul]
      _=k*t := by rw [←conj,mul_assoc,mul_assoc,gk,mul_one]
  let equiv : fixedWithin α F.D y ≃ₗ[ℝ] fixedWithin α F.D t := {
    toFun z := ⟨g z,move hg conj z⟩
    invFun z := ⟨k z,move hk back z⟩
    left_inv z := Subtype.ext (congrArg (fun a : Module.End ℝ V => a (z:V)) kg)
    right_inv z := Subtype.ext (congrArg (fun a : Module.End ℝ V => a (z:V)) gk)
    map_add' _ _ := Subtype.ext (map_add g _ _)
    map_smul' _ _ := Subtype.ext (map_smul g _ _) }
  exact_mod_cast equiv.finrank_eq

theorem span_rank (F : DiagramData α) (S : Finset ι) : Module.finrank ℝ (parSpan α S) = S.card := by
  have lin := F.independent.comp (fun i : S => i.val) Subtype.val_injective
  have eq : α '' (S : Set ι) = Set.range (fun i : S => α i) := Set.image_eq_range ..
  unfold parSpan
  rw [eq]
  simpa only [Function.comp_def,Fintype.card_coe] using finrank_span_eq_card lin

theorem link6_normal_fixed_dimension (F : DiagramData α) {L : Finset ι} {y t : Module.End ℝ V}
    (normal : IsNormalForm α F.D L y t) : fixDim α F.D y = (F.D.card : ℤ)-L.card := by
  classical
  let P := parSpan α F.D
  let Q := parSpan α L
  let : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (F.D.finite_toSet.image α)
  have rank := Submodule.finrank_add_inf_finrank_orthogonal
    (show Q ≤ P from Submodule.span_mono (Set.image_mono normal.1))
  have eq : fixedWithin α F.D t = Qᗮ ⊓ P := by
    ext z
    change (z∈P ∧ t z-z=0) ↔ z∈Qᗮ ∧ z∈P
    rw [sub_eq_zero,normal.2.2.2]
    have orth : z∈Qᗮ ↔ ∀ i∈L, ⟪α i,z⟫=0 := by
      rw [Submodule.mem_orthogonal]
      constructor
      · intro H i hi; exact H _ (Submodule.subset_span ⟨i,hi,rfl⟩)
      · intro h q hq
        induction hq using Submodule.span_induction with
        | mem x hx => obtain ⟨i,hi,rfl⟩ := hx; exact h _ hi
        | zero => simp
        | add _ _ _ _ h k => rw [inner_add_left,h,k,add_zero]
        | smul c _ _ h => rw [real_inner_smul_left,h,mul_zero]
    rw [orth,and_comm]
  rw [←eq] at rank
  change Module.finrank ℝ (parSpan α L) + Module.finrank ℝ (fixedWithin α F.D t) =
    Module.finrank ℝ (parSpan α F.D) at rank
  rw [span_rank F,span_rank F] at rank
  rw [fixDim_conj F normal.2.1]
  unfold fixDim
  omega

/-- The global branch law follows by summing the elliptic component laws
and identifying the negative eigenspaces and branch correction. -/
theorem link6_from_component_laws (F : DiagramData α) {y t : Module.End ℝ V} {L : Finset ι}
    (hn : IsNormalForm α F.D L y t) {r : ℕ} (hr : RValueAt α F.J L t r)
    (geometry : ∀ (comps : Finset (Finset ι)) (v : Finset ι → Module.End ℝ V),
      (∀ C, C ∈ comps ↔ IsComp α (L : Set ι) (C : Set ι)) →
      (∀ C ∈ comps, InW α (C : Set ι) (v C) ∧ ∀ z ∈ parSpan α C, v C z = t z) →
      fixDim α F.D (-y) = ∑ C ∈ comps, fixDim α C (-(v C)) ∧
      ∃ E : Finset ι → ℤ, correction F y = ∑ C ∈ comps, E C ∧
        ∀ C ∈ comps, 2*(nMax α C ((F.J∩C : Finset ι) : Set ι) (v C) : ℤ) =
          fixDim α C (-(v C)) + ((F.J∩C).card:ℤ) - ((F.K∩C).card:ℤ) - E C) :
    2 * (r : ℤ) = fixDim α F.D y + fixDim α F.D (-y) +
      (F.J.card : ℤ) - (F.K.card : ℤ) - correction F y := by
  classical
  obtain ⟨comps,v,mem,actions,calcR⟩ := hr
  obtain ⟨neg,E,branch,each⟩ := geometry comps v mem actions
  have fixed := link6_normal_fixed_dimension F hn
  have localSum := Finset.sum_congr (s₁ := comps) rfl each
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib] at localSum
  have Jsum := component_colour_card comps mem F.J
  have Ksum := component_colour_card comps mem F.K
  have Dcard := Finset.card_union_of_disjoint F.colours.2.1
  rw [F.colours.1] at Dcard
  have Lcard : L.card=(F.J∩L).card+(F.K∩L).card := by
    rw [←Finset.card_union_of_disjoint (F.colours.2.1.mono Finset.inter_subset_left Finset.inter_subset_left),
      ←Finset.union_inter_distrib_right,F.colours.1,Finset.inter_eq_right.mpr hn.1]
  have Jcard := Finset.card_sdiff_add_card_inter F.J L
  simp only [←Nat.cast_sum] at localSum neg
  omega

omit [DecidableEq ι] in
theorem comp_subset {L C : Finset ι} (h : IsComp α (L : Set ι) (C : Set ι)) :
    C ⊆ L := by
  obtain ⟨i, hi, e⟩ := h
  intro j hj
  change j ∈ (C : Set ι) at hj
  rw [e] at hj
  exact hj.1

theorem normal_factor_elliptic (F : DiagramData α) {y t v : Module.End ℝ V}
    {L C : Finset ι} (hn : IsNormalForm α F.D L y t)
    (hc : IsComp α (L : Set ι) (C : Set ι)) (he : ∀ z ∈ parSpan α C, v z = t z) :
    IsEllipticIn α C v := by
  intro z hz hfix
  have h := (hn.2.2.2 z).mp ((he z hz).symm.trans hfix)
  have orth : ∀ x ∈ parSpan α C, ⟪x,z⟫ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact h i (comp_subset hc hi)
    | zero => simp
    | add _ _ _ _ ha hb => simp [inner_add_left, ha, hb]
    | smul c _ _ ha => simp [real_inner_smul_left, ha]
  exact inner_self_eq_zero.mp (orth z hz)

noncomputable def sumComponents {κ : Type} [Fintype κ] (P : κ → Submodule ℝ V) :
    (∀ i, P i) →ₗ[ℝ] V where
  toFun x := ∑ i, (x i : V)
  map_add' x z := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

theorem component_sum_bijective [Fintype ι] (F : DiagramData α) {L : Finset ι}
    (comps : Finset (Finset ι)) (hc : ∀ C, C ∈ comps ↔ IsComp α (L : Set ι) (C : Set ι)) :
    Function.Injective (sumComponents fun C : comps => parSpan α C.val) ∧
      parSpan α L ≤ LinearMap.range (sumComponents fun C : comps => parSpan α C.val) := by
  classical
  let P := fun C : comps => parSpan α C.val
  let m := sumComponents P
  have onto : parSpan α L ≤ LinearMap.range m := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    let C := L.filter (fun j => Relation.ReflTransGen (AdjIn α (L : Set ι)) i j)
    have hC : C ∈ comps := (hc C).mpr ⟨i,hi,Set.ext fun _ => Finset.mem_filter⟩
    let I : comps := ⟨C,hC⟩
    have hiC : i ∈ C := Finset.mem_filter.mpr ⟨hi,.refl⟩
    let x : P I := ⟨α i,Submodule.subset_span ⟨i,hiC,rfl⟩⟩
    refine ⟨Pi.single I x, ?_⟩
    change ∑ j : comps, (((Pi.single I x : ∀ k, P k) j) : V) = α i
    rw [Finset.sum_eq_single I]
    · simp [x]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  have lands (x : ∀ i, P i) : m x ∈ parSpan α L := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.span_mono (Set.image_mono (comp_subset ((hc _).mp i.2))) (x i).2
  let T := m.codRestrict (parSpan α L) lands
  have surj : Function.Surjective T := by
    intro z
    obtain ⟨x, hx⟩ := onto z.2
    exact ⟨x,Subtype.ext hx⟩
  let (i : comps) : FiniteDimensional ℝ (P i) :=
    FiniteDimensional.span_of_finite ℝ (i.val.finite_toSet.image α)
  let : FiniteDimensional ℝ (parSpan α L) := FiniteDimensional.span_of_finite ℝ (L.finite_toSet.image α)
  have dims : Module.finrank ℝ (∀ i, P i) = Module.finrank ℝ (parSpan α L) := by
    rw [Module.finrank_pi_fintype,span_rank F]
    simp only [P,span_rank F,Finset.sum_coe_sort]
    simpa using component_colour_card comps hc Finset.univ
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr surj
  exact ⟨fun _ _ e => inj (Subtype.ext e),onto⟩

omit [DecidableEq ι] in
theorem negFixed_iff (D : Finset ι) (v : Module.End ℝ V) (x : V) :
    x ∈ fixedWithin α D (-v) ↔ x ∈ parSpan α D ∧ v x = -x := by
  change (x ∈ parSpan α D ∧ -(v x) - x = 0) ↔ _
  rw [sub_eq_zero,neg_eq_iff_eq_neg]

omit [DecidableEq ι] in
theorem negative_vector_mem_span {D : Finset ι} {v : Module.End ℝ V}
    (hv : InW α (D : Set ι) v) {z : V} (hz : v z = -z) : z ∈ parSpan α D := by
  have h := word_displacement hv z
  rw [hz] at h
  have sz : (- (1/2) : ℝ) • (-z - z) = z := by module
  rw [← sz]
  exact Submodule.smul_mem _ _ h

/-- At every normal form, the negative eigenspace has the sum of the dimensions
of the negative eigenspaces of its parabolic factors. -/
theorem normal_negative_dimension [Fintype ι] (F : DiagramData α) {y t : Module.End ℝ V}
    {L : Finset ι} (hn : IsNormalForm α F.D L y t)
    (comps : Finset (Finset ι)) (v : Finset ι → Module.End ℝ V)
    (hc : ∀ C, C ∈ comps ↔ IsComp α (L : Set ι) (C : Set ι))
    (hv : ∀ C ∈ comps, InW α (C : Set ι) (v C) ∧ ∀ z ∈ parSpan α C, v C z = t z) :
    fixDim α F.D (-y) = ∑ C ∈ comps, fixDim α C (-(v C)) := by
  classical
  have conj : ConjIn α (F.D : Set ι) (-y) (-t) := by
    obtain ⟨g, hg, e⟩ := hn.2.1
    exact ⟨g, hg, by rw [neg_mul,mul_neg,e]⟩
  rw [fixDim_conj F conj]
  let P := fun C : comps => parSpan α C.val
  let M := fun C : comps => fixedWithin α C.val (-(v C.val))
  let N := fixedWithin α F.D (-t)
  obtain ⟨inj,onto⟩ := component_sum_bijective F comps hc
  have equivariant (x : ∀ i, P i) :
      (∑ C : comps, v C.val (x C)) = t (sumComponents P x) := by
    change _ = t (∑ C : comps, (x C : V))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (hv _ i.2).2 _ (x i).2
  let inc (x : ∀ i, M i) (i : comps) : P i := ⟨x i,(x i).2.1⟩
  have lands (x : ∀ i, M i) : sumComponents M x ∈ N := by
    apply (negFixed_iff F.D t _).mpr
    constructor
    · apply Submodule.sum_mem
      intro i _
      have sub := (comp_subset ((hc _).mp i.2)).trans hn.1
      exact Submodule.span_mono (Set.image_mono sub) (inc x i).2
    · change t (sumComponents P (inc x)) = -(∑ i : comps, (x i : V))
      rw [← equivariant,←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => ((negFixed_iff _ _ _).mp (x i).2).2
  let A := (sumComponents M).codRestrict N lands
  have hinj : Function.Injective A := by
    intro x z h
    have e : inc x = inc z := inj (congrArg Subtype.val h)
    exact funext fun i => Subtype.ext (congrArg (fun q : P i => (q : V)) (congrFun e i))
  have hsurj : Function.Surjective A := by
    intro z
    have hz := ((negFixed_iff F.D t _).mp z.2).2
    have hL := negative_vector_mem_span hn.2.2.1 hz
    obtain ⟨x, hx⟩ := onto hL
    let u (i : comps) : P i := ⟨v i.val (x i), by
      simpa only [sub_add_cancel] using (P i).add_mem
        (word_displacement (hv _ i.2).1 (x i)) (x i).2⟩
    have he : sumComponents P u = sumComponents P (-x) := by
      change (∑ i : comps, v i.val (x i)) = sumComponents P (-x)
      rw [equivariant, map_neg]
      change t (sumComponents P x) = -(sumComponents P x)
      rw [show sumComponents P x = z from hx,hz]
    have hu : u = -x := inj he
    let f (i : comps) : M i := ⟨x i,(negFixed_iff _ _ _).mpr
      ⟨(x i).2,congrArg Subtype.val (congrFun hu i)⟩⟩
    exact ⟨f,Subtype.ext hx⟩
  let (i : comps) : FiniteDimensional ℝ (P i) :=
    FiniteDimensional.span_of_finite ℝ (i.val.finite_toSet.image α)
  let (i : comps) : FiniteDimensional ℝ (M i) := Submodule.finiteDimensional_of_le inf_le_left
  have dims := (LinearEquiv.ofBijective A ⟨hinj,hsurj⟩).finrank_eq.symm
  rw [Module.finrank_pi_fintype] at dims
  rw [←Finset.sum_coe_sort comps (fun C => fixDim α C (-(v C)))]
  unfold fixDim
  exact_mod_cast dims

omit [DecidableEq ι] in
theorem comp_connected {L C : Finset ι} (h : IsComp α (L : Set ι) (C : Set ι)) :
    Connected α (C : Set ι) := by
  obtain ⟨o,ho,hC⟩ := h
  have mem (i : ι) : i ∈ C ↔ i ∈ L ∧ Relation.ReflTransGen (AdjIn α (L : Set ι)) o i := by
    change i ∈ (C : Set ι) ↔ _
    rw [hC]; rfl
  have path {i : ι} (p : Relation.ReflTransGen (AdjIn α (L : Set ι)) o i) :
      i ∈ C ∧ Relation.ReflTransGen (AdjIn α (C : Set ι)) o i := by
    induction p with
    | refl => exact ⟨(mem o).2 ⟨ho,.refl⟩,.refl⟩
    | tail p e ih =>
      have hi := (mem _).2 ⟨e.2.1,p.tail e⟩
      exact ⟨hi,ih.2.tail ⟨ih.1,hi,e.2.2⟩⟩
  have rev {a b} (p : Relation.ReflTransGen (AdjIn α (C : Set ι)) a b) :
      Relation.ReflTransGen (AdjIn α (C : Set ι)) b a := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.head ⟨e.2.1,e.1,(diagram α).adj_symm e.2.2⟩
  exact ⟨⟨o,(mem _).2 ⟨ho,.refl⟩⟩,fun i hi j hj =>
    (rev (path ((mem i).1 hi).2).2).trans (path ((mem j).1 hj).2).2⟩

/-- A normal-support component, with the two colours induced by the original diagram. -/
def componentDiagram (F : DiagramData α) {L C : Finset ι} (hL : L ⊆ F.D)
    (hc : IsComp α (L : Set ι) (C : Set ι)) : DiagramData α where
  D := C
  J := F.J ∩ C
  K := F.K ∩ C
  independent := F.independent
  unit := F.unit
  angle := F.angle
  connected := comp_connected hc
  colours := by
    refine ⟨?_,F.colours.2.1.mono Finset.inter_subset_left Finset.inter_subset_left,?_,?_⟩
    · rw [← Finset.union_inter_distrib_right,F.colours.1,Finset.inter_eq_right.mpr ((comp_subset hc).trans hL)]
    · intro i hi j hj; exact F.colours.2.2.1 i (Finset.mem_inter.mp hi).1 j (Finset.mem_inter.mp hj).1
    · intro i hi j hj; exact F.colours.2.2.2 i (Finset.mem_inter.mp hi).1 j (Finset.mem_inter.mp hj).1

/-- The two remaining Coxeter statements suffice: the intrinsic law for an elliptic
element and additivity of the intrinsic correction over a normal support. -/
theorem branchlaw_from_elliptic [Fintype ι] (F : DiagramData α) {y t : Module.End ℝ V}
    {L : Finset ι} (hn : IsNormalForm α F.D L y t) {r : ℕ} (hr : RValueAt α F.J L t r)
    (elliptic : ∀ (G : DiagramData α) (v : Module.End ℝ V), InW α (G.D : Set ι) v →
      IsEllipticIn α G.D v →
      2 * (nMax α G.D (G.J : Set ι) v : ℤ) = fixDim α G.D (-v) +
        (G.J.card : ℤ) - (G.K.card : ℤ) - correction G v)
    (split : ∀ (comps : Finset (Finset ι)) (v : Finset ι → Module.End ℝ V)
      (hc : ∀ C, C ∈ comps ↔ IsComp α (L : Set ι) (C : Set ι)),
      (∀ C ∈ comps, InW α (C : Set ι) (v C) ∧ ∀ z ∈ parSpan α C, v C z = t z) →
      correction F y = ∑ i : comps, correction (componentDiagram F hn.1 ((hc _).mp i.2)) (v i.val)) :
    2 * (r : ℤ) = fixDim α F.D y + fixDim α F.D (-y) +
      (F.J.card : ℤ) - (F.K.card : ℤ) - correction F y := by
  classical
  apply link6_from_component_laws F hn hr
  intro comps v hc hv
  let E (C : Finset ι) := if h : C ∈ comps then
    correction (componentDiagram F hn.1 ((hc C).mp h)) (v C) else 0
  refine ⟨normal_negative_dimension F hn comps v hc hv,E,?_,?_⟩
  · rw [split comps v hc hv,← Finset.sum_coe_sort comps E]
    exact Finset.sum_congr rfl fun (i : comps) _ => by simp [E,i.2]
  · intro C hC
    have h := (hc C).mp hC
    have law := elliptic (componentDiagram F hn.1 h) (v C) (hv C hC).1
      (normal_factor_elliptic F hn h (hv C hC).2)
    simpa only [E,dite_eq_left hC,componentDiagram] using law

omit [DecidableEq ι] in
theorem count_zero_of_no_neg (hα : ∀ i, ‖α i‖ = 1) {D : Finset ι} {X : Set ι}
    {w : Module.End ℝ V} (hw : ∀ x, w x = -x → x = 0) : NCount α D X w = 0 := by
  classical
  unfold NCount
  suffices h : {a : V | IsPosRootIn α D a ∧ (∀ k ∈ D, k ∉ X → ⟪a, α k⟫ = 0) ∧
      ∀ aX, IsPartOn α D X a aX → w aX = -aX} = ∅ by rw [h, Set.ncard_empty]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro a ⟨⟨⟨g, hg, i, _, hai⟩, c, hac, _⟩, ho, hneg⟩
  let x := ∑ i ∈ D with i ∈ X, c i • α i
  have hx : x = 0 := hw x (hneg x ⟨c, hac, rfl⟩)
  have hax : ⟪a, a⟫ = ⟪a, x⟫ := by
    calc
      ⟪a, a⟫ = ⟪a, ∑ i ∈ D, c i • α i⟫ := congrArg (fun b => ⟪a, b⟫) hac
      _ = ⟪a, x⟫ := by
        unfold x
        simp only [inner_sum, real_inner_smul_right, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hjX : j ∈ X
        · simp [hjX, real_inner_smul_right]
        · simp [hjX, ho j hj hjX]
  rw [hx, inner_zero_right] at hax
  obtain ⟨k, _, hkg, _⟩ := word_inverse hα hg
  have hz : g (α i) = 0 := hai.symm.trans (inner_self_eq_zero.mp hax)
  have hi : α i = 0 := by
    calc
      α i = (k * g) (α i) := by rw [hkg, Module.End.one_apply]
      _ = 0 := by rw [Module.End.mul_apply, hz, map_zero]
  simpa [hi] using hα i

/-- A parabolic element with zero negative eigenspace has zero maximal count. -/
theorem nMax_zero_of_negFixed_eq_bot (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (hm : fixedWithin α F.D (-y) = ⊥) :
    nMax α F.D (F.J : Set ι) y = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro _ ⟨w,⟨g,hg,conj⟩,rfl⟩
  apply Nat.le_of_eq
  apply count_zero_of_no_neg F.unit
  obtain ⟨k,_,kg,gk⟩ := word_inverse F.unit hg
  have back : y * k = k * w := by
    calc
      y * k = (k * (g * y)) * k := by rw [←mul_assoc,kg,one_mul]
      _ = k * w := by rw [←conj,mul_assoc k,mul_assoc w,gk,mul_one]
  intro x hx
  have hneg : y (k x) = -(k x) := by
    change (y * k) x = _
    rw [back,Module.End.mul_apply,hx,map_neg]
  have hmem := (negFixed_iff (α := α) F.D y (k x)).mpr ⟨negative_vector_mem_span hy hneg,hneg⟩
  rw [hm] at hmem
  have zero : k x = 0 := hmem
  calc
    x = (g * k) x := by rw [gk,Module.End.one_apply]
    _ = 0 := by rw [Module.End.mul_apply,zero,map_zero]

theorem simple_positive (D : Finset ι) (i : ι) (hi : i ∈ D) :
    IsPosRootIn α D (α i) := by
  refine ⟨⟨1,word_one,i,hi,rfl⟩,fun j => if i = j then 1 else 0,?_,?_⟩
  · simp [Finset.sum_ite_eq,ite_smul,hi]
  · intro j _; by_cases h : i = j <;> simp [h]

/-- When the two real eigenspaces vanish, each extreme correction root is one
of the original simple roots. -/
theorem simpleRays_subset_of_no_real_eigenspaces (F : DiagramData α) {y : Module.End ℝ V}
    (hp : fixedWithin α F.D y = ⊥) (hm : fixedWithin α F.D (-y) = ⊥) :
    simpleRays (correctionRoots α F.D y) ⊆ α '' (F.D : Set ι) := by
  classical
  intro a ha
  obtain ⟨c,expr,hc⟩ := ha.1.1.2
  by_contra hnot
  apply ha.2
  let H := Submodule.span NNReal (correctionRoots α F.D y \ {a})
  change a ∈ H
  rw [expr]
  apply H.sum_mem
  intro i hi
  have hiR : α i ∈ correctionRoots α F.D y := by
    refine ⟨simple_positive _ i hi,?_⟩
    intro z hz
    have hz0 : z = 0 := by simpa [hp,hm] using hz
    simp [hz0]
  have mem : α i ∈ H := Submodule.subset_span ⟨hiR,fun eq => hnot ⟨i,hi,eq⟩⟩
  exact H.smul_mem (⟨c i,hc i hi⟩ : NNReal) mem

open Classical in
/-- The elliptic formula on balanced diagrams of maximum degree two when the
element has neither real eigenvalue. -/
theorem elliptic_law_balanced_degree_two (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (hp : fixedWithin α F.D y = ⊥)
    (hm : fixedWithin α F.D (-y) = ⊥) (bal : F.J.card = F.K.card)
    (deg : ∀ i ∈ F.D, (F.D.filter fun j => (diagram α).Adj i j).card ≤ 2) :
    2 * (nMax α F.D (F.J : Set ι) y : ℤ) =
      fixDim α F.D (-y) + (F.J.card : ℤ) - (F.K.card : ℤ) - correction F y := by
  classical
  have hE : correction F y = 0 := by
    unfold correction
    apply ite_eq_right
    rintro ⟨C,b,comp,hb,_⟩
    obtain ⟨o,ho,e⟩ := comp
    have sub (z) (hz : z ∈ C) : z ∈ α '' (F.D : Set ι) := by
      apply simpleRays_subset_of_no_real_eigenspaces F hp hm
      change z ∈ (C : Set V) at hz
      rw [e] at hz
      exact hz.1
    obtain ⟨hbC,hthree⟩ := Finset.mem_filter.mp hb
    obtain ⟨i,hi,rfl⟩ := sub b hbC
    have inc : (C.filter fun z => (diagram (id : V → V)).Adj (α i) z) ⊆
        (F.D.filter fun j => (diagram α).Adj i j).image α := by
      intro z hz
      obtain ⟨hzC,adj⟩ := Finset.mem_filter.mp hz
      obtain ⟨j,hj,rfl⟩ := sub _ hzC
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,⟨fun h => adj.1 (congrArg α h),adj.2⟩⟩,rfl⟩
    have le := (Finset.card_le_card inc).trans Finset.card_image_le
    have small := deg i hi
    omega
  have d : fixDim α F.D (-y) = 0 := by
    have e := congrArg (fun S : Submodule ℝ V => Module.finrank ℝ S) hm
    simpa [fixDim] using congrArg (fun n : ℕ => (n : ℤ)) e
  simp [nMax_zero_of_negFixed_eq_bot F hy hm,d,bal,hE]

omit [DecidableEq ι] in
theorem preserves_parSpan {D : Finset ι} {v : Module.End ℝ V}
    (hv : InW α (D : Set ι) v) {x : V} (hx : x ∈ parSpan α D) : v x ∈ parSpan α D := by
  simpa only [sub_add_cancel] using (parSpan α D).add_mem (word_displacement hv x) hx

/-- An involution on the simple-root span has no correction roots. -/
theorem correctionRoots_of_involution (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (sq : ∀ z ∈ parSpan α F.D, y (y z) = z) :
    correctionRoots α F.D y = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨⟨⟨g,hg,i,_,eg⟩,c,ec,_⟩,orth⟩ := ha
  have mem : a ∈ parSpan α F.D := by
    rw [ec]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j,hj,rfl⟩)
  have ya := preserves_parSpan hy mem
  have hp : a + y a ∈ fixedWithin α F.D y := by
    refine ⟨(parSpan α F.D).add_mem mem ya,?_⟩
    change y (a + y a) - (a + y a) = 0
    rw [map_add,sq _ mem,add_comm,sub_self]
  have hm : a - y a ∈ fixedWithin α F.D (-y) := by
    apply (negFixed_iff _ _ _).mpr
    exact ⟨(parSpan α F.D).sub_mem mem ya,by rw [map_sub,sq _ mem,neg_sub]⟩
  have p := orth _ (Submodule.mem_sup_left hp)
  have m := orth _ (Submodule.mem_sup_right hm)
  rw [inner_add_right] at p
  rw [inner_sub_right] at m
  have aa : ⟪a,a⟫ = 0 := by linarith only [p,m]
  have az : a = 0 := inner_self_eq_zero.mp aa
  obtain ⟨k,_,kg,_⟩ := word_inverse F.unit hg
  have hi : α i = 0 := calc
    α i = (k * g) (α i) := by rw [kg,Module.End.one_apply]
    _ = 0 := by rw [Module.End.mul_apply,←eg,az,map_zero]
  simpa [hi] using F.unit i

theorem correction_of_involution (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (sq : ∀ z ∈ parSpan α F.D, y (y z) = z) :
    correction F y = 0 := by
  classical
  unfold correction
  apply ite_eq_right
  rintro ⟨C,b,⟨o,ho,_⟩,_⟩
  have none := correctionRoots_of_involution F hy sq
  simp [simpleRays,none] at ho

theorem conj_square_one (F : DiagramData α) {y t : Module.End ℝ V}
    (c : ConjIn α (F.D : Set ι) y t) (sq : y*y=1) : t*t=1 := by
  obtain ⟨g,hg,conj⟩ := c
  obtain ⟨k,_,_,gk⟩ := word_inverse F.unit hg
  have ttg : (t*t)*g=g := by rw [mul_assoc,conj,←mul_assoc t,conj,mul_assoc,sq,mul_one]
  calc
    t*t = (t*t)*(g*k) := by rw [gk,mul_one]
    _ = 1 := by rw [←mul_assoc,ttg,gk]

omit [DecidableEq ι] in
theorem word_norm (hα : ∀ i, ‖α i‖ = 1) {g : Module.End ℝ V}
    (hg : InW α S g) (x : V) : ‖g x‖ = ‖x‖ := by
  obtain ⟨l, hl, rfl⟩ := hg
  clear hl
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    refine Eq.trans ?_ ih
    generalize (List.map (fun i => sref (α i)) l).prod x = y
    change ‖y - (2 * ⟪α i, y⟫ / ⟪α i, α i⟫) • α i‖ = ‖y‖
    have haa : ⟪α i, α i⟫ = 1 := by simp [hα]
    rw [haa, div_one]
    have hs : ⟪y - (2 * ⟪α i, y⟫) • α i, y - (2 * ⟪α i, y⟫) • α i⟫ = ⟪y, y⟫ := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        haa, real_inner_comm y (α i)]
      ring
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hs
    nlinarith [norm_nonneg (y - (2 * ⟪α i, y⟫) • α i), norm_nonneg y]

omit [DecidableEq ι] in
theorem posRoot_norm (hα : ∀ i, ‖α i‖ = 1) {D : Finset ι} {a : V}
    (ha : IsPosRootIn α D a) : ‖a‖ = 1 := by
  obtain ⟨⟨g, hg, i, _, rfl⟩, _⟩ := ha
  exact (word_norm hα hg _).trans (hα i)

theorem pairing_vector (F : DiagramData α) (d : ι → ℝ) :
    ∃ w : V, ∀ j ∈ F.D, ⟪α j,w⟫ = d j := by
  classical
  let β := fun j : F.D => α j
  let e := fun j : F.D => d j.val
  let G := Matrix.gram ℝ β
  let f := G⁻¹.mulVec e
  have he : G.mulVec f = e := by
    have hd : IsUnit G.det := isUnit_iff_ne_zero.mpr
      (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
        (F.independent.comp _ Subtype.val_injective : LinearIndependent ℝ β))
    dsimp only [f]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  refine ⟨∑ j : F.D, f j • β j, ?_⟩
  intro j hj
  simpa [β,e,f,G,Matrix.mulVec,dotProduct,inner_sum,real_inner_smul_right,mul_comm]
    using congrFun he (⟨j,hj⟩ : F.D)

theorem separator (F : DiagramData α) (i : ι) :
    ∃ w : V, ∀ j ∈ F.D, ⟪α j,w⟫ = if j = i then 0 else 1 :=
  pairing_vector F _

theorem simpleRays_eq_of_no_real_eigenspaces (F : DiagramData α) {y : Module.End ℝ V}
    (hp : fixedWithin α F.D y = ⊥) (hm : fixedWithin α F.D (-y) = ⊥) :
    simpleRays (correctionRoots α F.D y) = α '' (F.D : Set ι) := by
  classical
  apply Set.Subset.antisymm (simpleRays_subset_of_no_real_eigenspaces F hp hm)
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨w, hw⟩ := separator F i
  refine ⟨⟨simple_positive _ i hi,?_⟩,?_⟩
  · intro z hz
    have hz0 : z = 0 := by simpa [hp,hm] using hz
    simp [hz0]
  · intro mem
    have strict (a : V) (ha : IsPosRootIn α F.D a) (hne : a ≠ α i) : 0 < ⟪a,w⟫ := by
      obtain ⟨c,ec,hc⟩ := ha.2
      have form : ⟪a,w⟫ = ∑ j ∈ F.D, c j * ⟪α j,w⟫ := by
        conv_lhs => rw [ec,sum_inner]
        simp only [real_inner_smul_left]
      have nn j (hj : j ∈ F.D) : 0 ≤ c j * ⟪α j,w⟫ := by rw [hw j hj]; split <;> simp [hc j hj]
      by_contra! nonpos
      have sum0 := le_antisymm (form ▸ nonpos) (Finset.sum_nonneg nn)
      have van j (hj : j ∈ F.D) (hji : j ≠ i) : c j = 0 := by
        have z := (Finset.sum_eq_zero_iff_of_nonneg nn).mp sum0 j hj
        simpa [hw j hj,hji] using z
      have on : a = c i • α i := ec.trans (Finset.sum_eq_single i
        (fun j hj hji => by rw [van j hj hji,zero_smul]) (fun h => (h hi).elim))
      have hn := posRoot_norm F.unit ha
      rw [on,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hc i hi),F.unit,mul_one] at hn
      exact hne (by simpa [hn] using on)
    have cone (z : V) (hz : z ∈ Submodule.span NNReal (correctionRoots α F.D y \ {α i})) :
        z = 0 ∨ 0 < ⟪z,w⟫ := by
      induction hz using Submodule.span_induction with
      | mem x hx => exact Or.inr (strict x hx.1.1 hx.2)
      | zero => exact Or.inl rfl
      | add x z _ _ hx hz =>
        rcases hx with rfl | hx
        · simpa using hz
        rcases hz with rfl | hz
        · simpa using Or.inr hx
        exact Or.inr (by rw [inner_add_left]; positivity)
      | smul c z _ hz =>
        by_cases hc : c = 0
        · simp [hc]
        rcases hz with rfl | hz
        · simp
        right
        change 0 < ⟪(c : ℝ) • z,w⟫
        rw [real_inner_smul_left]
        exact mul_pos (by exact_mod_cast lt_of_le_of_ne (show 0 ≤ c from zero_le) (Ne.symm hc)) hz
    rcases cone (α i) mem with z | pos
    · simpa [z] using F.unit i
    · simp [hw i hi] at pos

/-- Two missing real eigenspaces force even rank on the simple-root span. -/
theorem even_rank_of_no_real_eigenspaces (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (hp : fixedWithin α F.D y = ⊥)
    (hm : fixedWithin α F.D (-y) = ⊥) : Even F.D.card := by
  by_contra h
  have odd := Nat.not_even_iff_odd.mp h
  let P := parSpan α F.D
  let : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (F.D.finite_toSet.image α)
  let T : Module.End ℝ P := y.restrict (fun x hx => preserves_parSpan hy hx)
  have hdeg : Odd T.charpoly.natDegree := by rw [LinearMap.charpoly_natDegree,span_rank F]; exact odd
  obtain ⟨c,hc⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hdeg
  obtain ⟨x,he,hn⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly T c).mpr hc).exists_hasEigenvector
  have ex : y (x:V) = c • (x:V) := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp he)
  have xn : (x:V) ≠ 0 := fun e => hn (Subtype.ext e)
  have normed := word_norm F.unit hy (x:V)
  rw [ex,norm_smul,Real.norm_eq_abs] at normed
  have ac : |c| = 1 := by
    have npos := norm_pos_iff.mpr xn
    nlinarith [normed]
  have zero (hx : (x : V) ∈ (⊥ : Submodule ℝ V)) : False := xn hx
  rcases abs_choice c with e | e
  · have one : c = 1 := e.symm.trans ac
    have mem : (x:V) ∈ fixedWithin α F.D y := ⟨x.2,sub_eq_zero.mpr (by simpa [one] using ex)⟩
    exact zero (hp ▸ mem)
  · have neg : c = -1 := by linarith
    have mem := (negFixed_iff (α := α) F.D y (x:V)).mpr ⟨x.2,by simpa [neg] using ex⟩
    exact zero (hm ▸ mem)

open Classical in
/-- The three-odd-arm test on one connected diagram, expressed without a group element. -/
def hasOddBranch {η : Type} (β : η → V) (D : Finset η) : Prop :=
  ∃ b ∈ branchNodes β D, ∀ A : Finset η, IsComp β (D.erase b : Finset η) A →
    IsPathDiagram β A ∧ Odd A.card

theorem map_reach {η κ : Type} {β : η → V} {γ : κ → V} {S : Set η} {T : Set κ}
    (f : η → κ) (mem : ∀ i ∈ S, f i ∈ T)
    (edge : ∀ i ∈ S, ∀ j ∈ S, (diagram β).Adj i j → (diagram γ).Adj (f i) (f j))
    {i j : η} (p : Relation.ReflTransGen (AdjIn β S) i j) :
    Relation.ReflTransGen (AdjIn γ T) (f i) (f j) := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨mem _ e.1,mem _ e.2.1,edge _ e.1 _ e.2.1 e.2.2⟩

theorem image_connected (F : DiagramData α) :
    Connected (id : V → V) (α '' (F.D : Set ι)) := by
  refine ⟨F.connected.1.image α,?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  exact map_reach (β := α) (γ := id) (S := (F.D : Set ι)) (T := α '' (F.D : Set ι))
    α (fun a ha => ⟨a,ha,rfl⟩)
    (fun a _ b _ e => ⟨fun h => e.1 (F.independent.injective h),e.2⟩) (F.connected.2 _ hi _ hj)

omit [DecidableEq ι] in
theorem comp_of_connected_iff {η : Type} {β : η → V} {S T : Set η}
    (conn : Connected β S) : IsComp β S T ↔ T = S := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact Set.ext fun j => ⟨And.left,fun hj => ⟨hj,conn.2 _ hi _ hj⟩⟩
  · rintro rfl
    obtain ⟨i,hi⟩ := conn.1
    exact ⟨i,hi,Set.ext fun j => ⟨fun hj => ⟨hj,conn.2 _ hi _ hj⟩,And.left⟩⟩

omit [DecidableEq ι] in
theorem inW_image {D : Finset ι} {y : Module.End ℝ V} (hy : InW α (D : Set ι) y) :
    InW (id : V → V) (α '' (D : Set ι)) y := by
  obtain ⟨l,mem,rfl⟩ := hy
  refine ⟨l.map α,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact ⟨i,mem _ hi,rfl⟩
  · simp [List.map_map,Function.comp_def]

open Classical in
theorem correction_no_real_eigenspaces (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (hp : fixedWithin α F.D y = ⊥)
    (hm : fixedWithin α F.D (-y) = ⊥) :
    correction F y = if hasOddBranch (id : V → V) (F.D.image α) then
      (if (F.J ∩ branchNodes α F.D).Nonempty then -2 else 2) else 0 := by
  classical
  unfold correction
  rw [simpleRays_eq_of_no_real_eigenspaces F hp hm]
  have unique (C : Finset V) : IsComp (id : V → V) (α '' (F.D : Set ι)) (C : Set V) ↔ C = F.D.image α := by
    rw [comp_of_connected_iff (image_connected F),← Finset.coe_image]
    exact Finset.coe_inj
  congr 1
  apply propext
  constructor
  · rintro ⟨C,b,hC,hb,arms,_⟩
    obtain rfl := (unique C).mp hC
    exact ⟨b,hb,arms⟩
  · rintro ⟨b,hb,arms⟩
    exact ⟨_,b,(unique _).mpr rfl,hb,arms,y,by simpa using inW_image hy,fun _ _ => rfl⟩

section Reindex

open Classical

variable {η κ : Type} {β : η → V} {γ : κ → V}

theorem path_image {D : Finset η} (p : IsPathDiagram β D)
    (f : η → κ) (inj : Set.InjOn f (D : Set η))
    (adj : ∀ i ∈ D, ∀ j ∈ D, (diagram γ).Adj (f i) (f j) ↔ (diagram β).Adj i j) :
    IsPathDiagram γ (D.image f) := by
  classical
  obtain ⟨l,nd,mem,edge⟩ := p
  refine ⟨l.map f,nd.map_on (fun i hi j hj e => inj ((mem i).mp hi) ((mem j).mp hj) e),?_,?_⟩
  · intro k
    simp only [List.mem_map,Finset.mem_image]
    exact exists_congr fun j => and_congr_left fun _ => mem j
  · intro a b hab
    let i : Fin l.length := ⟨a.val,by simpa using a.isLt⟩
    let j : Fin l.length := ⟨b.val,by simpa using b.isLt⟩
    have ei : (l.map f).get a = f (l.get i) := by simp [i,List.get_eq_getElem]
    have ej : (l.map f).get b = f (l.get j) := by simp [j,List.get_eq_getElem]
    rw [ei,ej,adj _ ((mem _).mp (List.get_mem ..)) _ ((mem _).mp (List.get_mem ..))]
    exact edge i j hab

theorem image_reach_iff (f : η → κ) (g : κ → η) (left : Function.LeftInverse g f)
    (adj : ∀ i j, (diagram γ).Adj (f i) (f j) ↔ (diagram β).Adj i j)
    {S : Set η} {i j : η} :
    Relation.ReflTransGen (AdjIn γ (f '' S)) (f i) (f j) ↔ Relation.ReflTransGen (AdjIn β S) i j := by
  constructor
  · intro p
    have back := map_reach (β := γ) (γ := β) (S := f '' S) (T := S) g
      (by rintro _ ⟨a,ha,rfl⟩; rwa [left]) (by
        rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ e
        rw [left,left]; exact (adj a b).mp e) p
    rwa [left,left] at back
  · exact map_reach (β := β) (γ := γ) (S := S) (T := f '' S) f
      (fun a ha => ⟨a,ha,rfl⟩) (fun a _ b _ => (adj a b).mpr)

theorem image_comp_iff (f : η → κ) (g : κ → η) (left : Function.LeftInverse g f)
    (adj : ∀ i j, (diagram γ).Adj (f i) (f j) ↔ (diagram β).Adj i j)
    {S T : Set η} : IsComp γ (f '' S) (f '' T) ↔ IsComp β S T := by
  have reach {i j : η} : Relation.ReflTransGen (AdjIn γ (f '' S)) (f i) (f j) ↔
      Relation.ReflTransGen (AdjIn β S) i j := image_reach_iff f g left adj
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,e⟩
    refine ⟨i,hi,Set.ext fun j => ?_⟩
    have eq := Set.ext_iff.mp e (f j)
    change f j ∈ f '' T ↔ f j ∈ f '' S ∧ _ at eq
    simpa [Set.mem_image, left.injective.eq_iff,reach] using eq
  · rintro ⟨i,hi,e⟩
    refine ⟨f i,⟨i,hi,rfl⟩,Set.ext fun z => ?_⟩
    constructor
    · rintro ⟨j,hj,rfl⟩
      rw [e] at hj
      exact ⟨⟨j,hj.1,rfl⟩,(image_reach_iff f g left adj).mpr hj.2⟩
    · rintro ⟨⟨j,hj,rfl⟩,q⟩
      exact ⟨j,e.symm ▸ ⟨hj,(image_reach_iff f g left adj).mp q⟩,rfl⟩

theorem image_branch_mem (f : η → κ) (inj : Function.Injective f)
    (adj : ∀ i j, (diagram γ).Adj (f i) (f j) ↔ (diagram β).Adj i j)
    (D : Finset η) (b : η) :
    f b ∈ branchNodes γ (D.image f) ↔ b ∈ branchNodes β D := by
  classical
  have nb : (D.image f).filter (fun x => (diagram γ).Adj (f b) x) =
      (D.filter fun j => (diagram β).Adj b j).image f := by
    ext z
    constructor
    · intro h
      obtain ⟨hz,edge⟩ := Finset.mem_filter.mp h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,(adj _ _).mp edge⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hd,edge⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hd,(adj _ _).mpr edge⟩
  simp [branchNodes,nb,Finset.card_image_of_injective _ inj,Finset.mem_image,inj.eq_iff]

theorem image_oddBranch_iff (f : η → κ) (g : κ → η) (left : Function.LeftInverse g f)
    (adj : ∀ i j, (diagram γ).Adj (f i) (f j) ↔ (diagram β).Adj i j)
    (D : Finset η) : hasOddBranch γ (D.image f) ↔ hasOddBranch β D := by
  classical
  have erase (b) : (D.image f).erase (f b) = (D.erase b).image f :=
    (Finset.image_erase left.injective D b).symm
  have comp (b) (A : Finset η) :
      IsComp γ (((D.image f).erase (f b) : Finset κ) : Set κ) ((A.image f : Finset κ) : Set κ) ↔
        IsComp β (D.erase b : Finset η) A := by
    rw [erase,Finset.coe_image,Finset.coe_image]
    exact image_comp_iff f g left adj
  constructor
  · rintro ⟨z,hz,arms⟩
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
    refine ⟨b,(image_branch_mem f left.injective adj D b).mp hz,?_⟩
    intro A hA
    obtain ⟨hp,ho⟩ := arms (A.image f) ((comp b A).mpr hA)
    have inv : (A.image f).image g = A := by
      rw [Finset.image_image,show g ∘ f = id from funext left,Finset.image_id]
    have back := path_image (β := γ) (γ := β) hp g (by
      intro x hx z hz e
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      rw [left,left] at e; rw [e]) (by
      intro x hx z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      rw [left,left]; exact (adj i j).symm)
    exact ⟨inv ▸ back,by simpa only [Finset.card_image_of_injective _ left.injective] using ho⟩
  · rintro ⟨b,hb,arms⟩
    refine ⟨f b,(image_branch_mem f left.injective adj D b).mpr hb,?_⟩
    intro B hB
    have sub := comp_subset hB
    let A := B.image g
    have img : A.image f = B := by
      ext z
      constructor
      · intro h
        obtain ⟨_,h₁,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨i,_,ei⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (sub hw)).2
        rw [← ei,left i]
        rwa [ei]
      · intro hz
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (sub hz)).2
        exact Finset.mem_image.mpr ⟨g (f i),Finset.mem_image_of_mem _ hz,by rw [left]⟩
    obtain ⟨hp,ho⟩ := arms A ((comp b A).mp (img.symm ▸ hB))
    rw [← img,Finset.card_image_of_injective _ left.injective]
    exact ⟨path_image hp f left.injective.injOn (fun i _ j _ => adj i j),ho⟩

end Reindex

open Classical in
theorem correction_eq_diagram_test (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (hp : fixedWithin α F.D y = ⊥)
    (hm : fixedWithin α F.D (-y) = ⊥) :
    correction F y = if hasOddBranch α F.D then
      (if (F.J ∩ branchNodes α F.D).Nonempty then -2 else 2) else 0 := by
  classical
  obtain ⟨i,hi⟩ := F.connected.1
  let : Nonempty ι := ⟨i⟩
  have inj := F.independent.injective
  have adj (i j : ι) : (diagram (id : V → V)).Adj (α i) (α j) ↔ (diagram α).Adj i j := by
    change (α i ≠ α j ∧ _) ↔ i ≠ j ∧ _
    simp [inj.eq_iff]
  rw [correction_no_real_eigenspaces F hy hp hm,image_oddBranch_iff α _ (Function.leftInverse_invFun inj) adj]

omit [DecidableEq ι] in
theorem conj_trans {u v w : Module.End ℝ V}
    (huv : ConjIn α S u v) (hvw : ConjIn α S v w) : ConjIn α S u w := by
  obtain ⟨g, hg, he⟩ := huv
  obtain ⟨k, hk, hf⟩ := hvw
  exact ⟨k * g, word_mul hk hg, by rw [← mul_assoc, hf, mul_assoc, he, mul_assoc]⟩

omit [DecidableEq ι] in
theorem conj_symm (hα : ∀ i, ‖α i‖ = 1) {u v : Module.End ℝ V}
    (hc : ConjIn α S u v) : ConjIn α S v u := by
  obtain ⟨g, hg, he⟩ := hc
  obtain ⟨k, hk, hkg, hgk⟩ := word_inverse hα hg
  refine ⟨k, hk, ?_⟩
  calc
    u * k = (k * (g * u)) * k := by rw [← mul_assoc, hkg, one_mul]
    _ = k * v := by rw [← he, mul_assoc k, mul_assoc v, hgk, mul_one]

omit [DecidableEq ι] in
theorem nMax_conj (hα : ∀ i, ‖α i‖ = 1) {D : Finset ι} {u t : Module.End ℝ V}
    (hc : ConjIn α (D : Set ι) u t) (X : Set ι) :
    nMax α D X u = nMax α D X t := by
  unfold nMax
  congr 1
  ext n
  constructor
  · rintro ⟨w, hw, he⟩
    exact ⟨w, conj_trans (conj_symm hα hc) hw, he⟩
  · rintro ⟨w, hw, he⟩
    exact ⟨w, conj_trans hc hw, he⟩

omit [DecidableEq ι] in
theorem parabolic_fixes_perpendicular {g : Module.End ℝ V} (hg : InW α S g)
    {z : V} (hz : ∀ i ∈ S, ⟪α i,z⟫ = 0) : g z = z := by
  obtain ⟨l,hl,rfl⟩ := hg
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih (fun j hj => hl j (by simp [hj]))]
    change z - (2 * ⟪α i,z⟫ / ⟪α i,α i⟫) • α i = z
    simp [hz i (hl i (by simp))]

theorem value_full_support (F : DiagramData α) {y t : Module.End ℝ V}
    (hn : IsNormalForm α F.D F.D y t) {r : ℕ} (hr : RValueAt α F.J F.D t r) :
    r = nMax α F.D (F.J : Set ι) y := by
  classical
  obtain ⟨comps,v,hc,hv,er⟩ := hr
  have single : comps = {F.D} := by
    ext C
    rw [hc,comp_of_connected_iff F.connected,Finset.coe_inj,Finset.mem_singleton]
  have md : F.D ∈ comps := single ▸ Finset.mem_singleton_self _
  have veq : v F.D = t := by
    let P := parSpan α F.D
    let : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (F.D.finite_toSet.image α)
    ext z
    obtain ⟨a,ha,b,hb,rfl⟩ := P.exists_add_mem_mem_orthogonal z
    have orth : ∀ i ∈ (F.D : Set ι), ⟪α i,b⟫ = 0 := fun i hi =>
      (Submodule.mem_orthogonal _ _).mp hb _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    rw [map_add,map_add,(hv _ md).2 a ha,parabolic_fixes_perpendicular (hv _ md).1 orth,
      parabolic_fixes_perpendicular hn.2.2.1 orth]
  have sub : F.J ⊆ F.D := F.colours.1 ▸ Finset.subset_union_left
  rw [er,single,Finset.sum_singleton,veq,Finset.sdiff_eq_empty_iff_subset.mpr sub,
    Finset.card_empty,zero_add,Finset.inter_eq_left.mpr sub,nMax_conj F.unit hn.2.1]

theorem branchlaw_from_proper_support [Fintype ι] (F : DiagramData α) {y t : Module.End ℝ V}
    {L : Finset ι} (hn : IsNormalForm α F.D L y t) {r : ℕ} (hr : RValueAt α F.J L t r)
    (hy : InW α (F.D : Set ι) y)
    (elliptic : ∀ (G : DiagramData α) (v : Module.End ℝ V), InW α (G.D : Set ι) v →
      IsEllipticIn α G.D v →
      2 * (nMax α G.D (G.J : Set ι) v : ℤ) = fixDim α G.D (-v) +
        (G.J.card : ℤ) - (G.K.card : ℤ) - correction G v)
    (split : L ≠ F.D → ∀ (comps : Finset (Finset ι)) (v : Finset ι → Module.End ℝ V)
      (hc : ∀ C, C ∈ comps ↔ IsComp α (L : Set ι) (C : Set ι)),
      (∀ C ∈ comps, InW α (C : Set ι) (v C) ∧ ∀ z ∈ parSpan α C, v C z = t z) →
      correction F y = ∑ i : comps, correction (componentDiagram F hn.1 ((hc _).mp i.2)) (v i.val)) :
    2 * (r : ℤ) = fixDim α F.D y + fixDim α F.D (-y) +
      (F.J.card : ℤ) - (F.K.card : ℤ) - correction F y := by
  classical
  by_cases h : L = F.D
  · subst L
    have zero : fixDim α F.D y = 0 := by simpa using link6_normal_fixed_dimension F hn
    let : FiniteDimensional ℝ (parSpan α F.D) := FiniteDimensional.span_of_finite ℝ (F.D.finite_toSet.image α)
    let : FiniteDimensional ℝ (fixedWithin α F.D y) := Submodule.finiteDimensional_of_le inf_le_left
    have dim : Module.finrank ℝ (fixedWithin α F.D y) = 0 := by exact_mod_cast zero
    have bot := Submodule.finrank_eq_zero.mp dim
    have he : IsEllipticIn α F.D y := by
      intro x hx hyx
      have hmem : x ∈ fixedWithin α F.D y := ⟨hx,sub_eq_zero.mpr hyx⟩
      rwa [bot] at hmem
    rw [value_full_support F hn hr,zero,zero_add]
    exact elliptic F y hy he
  · exact branchlaw_from_elliptic F hn hr elliptic (split h)

def colourSign (J K : Finset ι) (i : ι) : ℤ :=
  (if i ∈ J then 1 else 0) - (if i ∈ K then 1 else 0)

def excess (J K C : Finset ι) : ℤ := ((J ∩ C).card : ℤ) - ((K ∩ C).card : ℤ)

theorem excess_sum (J K C : Finset ι) :
    excess J K C = ∑ i ∈ C, colourSign J K i := by
  classical
  simp [excess,colourSign,Finset.sum_sub_distrib,Finset.inter_comm]

theorem sign_on_edge (F : DiagramData α) {i j : ι} (hi : i ∈ F.D) (hj : j ∈ F.D)
    (e : (diagram α).Adj i j) : colourSign F.J F.K j = -colourSign F.J F.K i := by
  rw [← F.colours.1,Finset.mem_union] at hi hj
  have dis := Finset.disjoint_left.mp F.colours.2.1
  rcases hi with h | h
  · have k := hj.resolve_left (fun hj => F.colours.2.2.1 i h j hj e)
    have nj : j ∉ F.J := fun q => dis q k
    simp [colourSign,h,k,dis h,nj]
  · have k := hj.resolve_right (fun hj => F.colours.2.2.2 i h j hj e)
    have ni : i ∉ F.J := fun q => dis q h
    simp [colourSign,h,k,dis k,ni]

omit [DecidableEq ι] in
theorem even_chain_sum (s : ι → ℤ) (l : List ι)
    (alt : l.IsChain (fun i j => s j = -s i)) (even : Even l.length) :
    (l.map s).sum = 0 := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton x => simp at even
  | cons_cons x y l ih _ =>
    have neg := (List.isChain_cons_cons.mp alt).1
    have tail := (List.isChain_cons_cons.mp alt).2.tail
    have he : Even l.length := by
      rw [Nat.even_iff] at even ⊢
      simp only [List.length_cons] at even
      omega
    simp [ih tail he,neg]

/-- An even path contributes zero to the colour imbalance, including when it is
an arm with the central vertex attached. -/
theorem even_path_excess (F : DiagramData α) {C : Finset ι} (sub : C ⊆ F.D)
    (p : IsPathDiagram α C) (even : Even C.card) : excess F.J F.K C = 0 := by
  classical
  obtain ⟨l,nd,mem,edge⟩ := p
  have seteq : l.toFinset = C := Finset.ext fun i => by simp [mem]
  have alt : l.IsChain (fun i j => colourSign F.J F.K j = -colourSign F.J F.K i) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    let a : Fin l.length := ⟨i,by omega⟩
    let b : Fin l.length := ⟨i+1,hi⟩
    exact sign_on_edge F (sub ((mem _).mp (List.get_mem l a))) (sub ((mem _).mp (List.get_mem l b)))
      ((edge a b (by dsimp [a,b]; omega)).mpr rfl)
  rw [excess_sum,←seteq,List.sum_toFinset _ nd]
  exact even_chain_sum _ l alt (by simpa [← seteq,List.toFinset_card_of_nodup nd] using even)

open Classical in
theorem degree_le_two_of_path {D : Finset ι} (path : IsPathDiagram α D) :
    ∀ i ∈ D, (D.filter fun j => (diagram α).Adj i j).card ≤ 2 := by
  classical
  obtain ⟨l,nd,mem,edge⟩ := path
  intro i hi
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp ((mem i).mpr hi)
  let get (j : ℕ) := if h : j < l.length then l.get ⟨j,h⟩ else i
  have inc : (D.filter fun j => (diagram α).Adj i j) ⊆ {get (a.val-1),get (a.val+1)} := by
    intro z hz
    obtain ⟨hz,adj⟩ := Finset.mem_filter.mp hz
    obtain ⟨b,hb⟩ := List.mem_iff_get.mp ((mem z).mpr hz)
    rw [←ha,←hb] at adj
    rcases lt_trichotomy a.val b.val with ab | eq | ba
    · have v := (edge a b ab).mp adj
      simp [get,v,b.isLt,←hb]
    · exact (adj.1 (congrArg l.get (Fin.ext eq))).elim
    · have v := (edge b a ba).mp adj.symm
      have vb : a.val-1=b.val := by omega
      simp [get,vb,b.isLt,←hb]
  exact (Finset.card_le_card inc).trans (Finset.card_le_two)

open Classical in
theorem elliptic_law_path_no_real (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (hp : fixedWithin α F.D y = ⊥)
    (hm : fixedWithin α F.D (-y) = ⊥) (p : IsPathDiagram α F.D) :
    2 * (nMax α F.D (F.J : Set ι) y : ℤ) = fixDim α F.D (-y) +
      (F.J.card : ℤ) - (F.K.card : ℤ) - correction F y := by
  have Jsub : F.J ⊆ F.D := F.colours.1 ▸ Finset.subset_union_left
  have Ksub : F.K ⊆ F.D := F.colours.1 ▸ Finset.subset_union_right
  have h := even_path_excess F Finset.Subset.rfl p (even_rank_of_no_real_eigenspaces F hy hp hm)
  simp only [excess,Finset.inter_eq_left.mpr Jsub,Finset.inter_eq_left.mpr Ksub] at h
  exact elliptic_law_balanced_degree_two F hy hp hm (by omega) (degree_le_two_of_path p)

open Classical in
def IsTriodDiagram {η : Type} (β : η → V) (D : Finset η) : Prop :=
  ∃ (b : η) (arms : Finset (Finset η)), branchNodes β D = {b} ∧ arms.card = 3 ∧
    (∀ C, C ∈ arms ↔ IsComp β (D.erase b : Finset η) C) ∧
    ∀ C ∈ arms, IsPathDiagram β C ∧ IsPathDiagram β (insert b C)

open Classical in
theorem triod_excess (F : DiagramData α) (shape : IsTriodDiagram α F.D)
    (rank : Even F.D.card) : (F.J.card : ℤ) - (F.K.card : ℤ) =
      if hasOddBranch α F.D then (if (F.J ∩ branchNodes α F.D).Nonempty then -2 else 2) else 0 := by
  classical
  obtain ⟨b,arms,branch,count,comps,paths⟩ := shape
  have hb : b ∈ F.D := (Finset.mem_filter.mp (show b ∈ branchNodes α F.D by rw [branch]; simp)).1
  let rest := @Finset.erase ι (fun a c => Classical.propDecidable (a = c)) F.D b
  change ∀ C, C ∈ arms ↔ IsComp α (rest : Set ι) (C : Set ι) at comps
  have dc : (fun a c : ι => Classical.propDecidable (a = c)) = (inferInstance : DecidableEq ι) :=
    Subsingleton.elim _ _
  have restmem (i : ι) : i ∈ rest ↔ i ≠ b ∧ i ∈ F.D := by
    dsimp only [rest]
    rw [dc]
    exact Finset.mem_erase
  let s := colourSign F.J F.K
  have add_b (A : Finset ι) (h : b ∉ A) :
      excess F.J F.K (insert b A) = s b + excess F.J F.K A := by
    rw [excess_sum,excess_sum,Finset.sum_insert h]
  have e_arm (C : Finset ι) (hC : C ∈ arms) :
      excess F.J F.K C = if Odd C.card then -s b else 0 := by
    have sub := comp_subset ((comps C).mp hC)
    have inside : C ⊆ F.D := fun i hi => ((restmem i).mp (sub hi)).2
    have bn : b ∉ C := fun h => ((restmem b).mp (sub h)).1 rfl
    by_cases ho : Odd C.card
    · rw [ite_eq_left ho]
      have ei : Even (insert b C).card := by
        rw [Finset.card_insert_of_notMem bn,Nat.even_iff]
        rw [Nat.odd_iff] at ho; omega
      have pa := (paths C hC).2
      rw [dc] at pa
      have z := even_path_excess F (Finset.insert_subset hb inside) pa ei
      rw [add_b C bn] at z
      omega
    · rw [ite_eq_right ho]
      exact even_path_excess F inside (paths C hC).1 (Nat.not_odd_iff_even.mp ho)
  let odds := arms.filter fun C => Odd C.card
  have num : odds.card ≤ 3 := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq count
  have total : excess F.J F.K rest = ∑ C ∈ arms, excess F.J F.K C := by
    simp only [excess,Finset.sum_sub_distrib,← Nat.cast_sum,component_colour_card arms comps]
  have atRest : excess F.J F.K rest = -(odds.card : ℤ) * s b := by
    rw [total,Finset.sum_congr rfl e_arm]
    simp [←Finset.sum_filter,odds]
  have whole : insert b rest = F.D := by ext i; simp only [Finset.mem_insert,restmem]; grind
  have bn : b ∉ rest := fun h => ((restmem b).mp h).1 rfl
  have Jsub : F.J ⊆ F.D := F.colours.1 ▸ Finset.subset_union_left
  have Ksub : F.K ⊆ F.D := F.colours.1 ▸ Finset.subset_union_right
  have eq := add_b rest bn
  rw [whole,atRest] at eq
  simp only [excess,Finset.inter_eq_left.mpr Jsub,Finset.inter_eq_left.mpr Ksub] at eq
  have allOdd : hasOddBranch α F.D ↔ odds.card = 3 := by
    have iff : odds = arms ↔ ∀ C ∈ arms, Odd C.card := Finset.filter_eq_self
    have cardiff : odds.card = 3 ↔ odds = arms := by
      constructor
      · intro h
        exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      · intro h; rw [h,count]
    rw [cardiff,iff]
    constructor
    · rintro ⟨q,hq,h⟩
      obtain rfl : q = b := by simpa [branch] using hq
      exact fun C hC => (h C ((comps C).mp hC)).2
    · intro h
      refine ⟨b,by simp [branch],fun C hc => ?_⟩
      have hC := (comps C).mpr hc
      exact ⟨(paths C hC).1,h C hC⟩
  have size := Finset.card_union_of_disjoint F.colours.2.1
  rw [F.colours.1] at size
  obtain ⟨m,hm⟩ := rank
  have sign := Finset.mem_union.mp (show b ∈ F.J ∪ F.K from F.colours.1.symm ▸ hb)
  rw [propext allOdd]
  rw [branch]
  rcases sign with j | k
  · have nk := Finset.disjoint_left.mp F.colours.2.1 j
    simp [s,colourSign,j,nk] at eq
    have present : (F.J ∩ {b}).Nonempty := ⟨b,Finset.mem_inter.mpr ⟨j,by simp⟩⟩
    rw [ite_eq_left present]
    split <;> omega
  · have nj : b ∉ F.J := fun j => Finset.disjoint_left.mp F.colours.2.1 j k
    simp [s,colourSign,nj,k] at eq
    have absent : ¬(F.J ∩ {b}).Nonempty := by
      rintro ⟨x,hx⟩
      obtain ⟨hj,he⟩ := Finset.mem_inter.mp hx
      exact nj (Finset.mem_singleton.mp he ▸ hj)
    rw [ite_eq_right absent]
    split <;> omega

theorem elliptic_law_triod_no_real (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (hp : fixedWithin α F.D y = ⊥)
    (hm : fixedWithin α F.D (-y) = ⊥) (shape : IsTriodDiagram α F.D) :
    2 * (nMax α F.D (F.J : Set ι) y : ℤ) = fixDim α F.D (-y) +
      (F.J.card : ℤ) - (F.K.card : ℤ) - correction F y := by
  have d : fixDim α F.D (-y) = 0 := by
    have e := congrArg (fun S : Submodule ℝ V => Module.finrank ℝ S) hm
    simpa [fixDim] using congrArg (fun n : ℕ => (n : ℤ)) e
  rw [nMax_zero_of_negFixed_eq_bot F hy hm,d,correction_eq_diagram_test F hy hp hm]
  have e := triod_excess F shape (even_rank_of_no_real_eigenspaces F hy hp hm)
  omega

def OrderedPath {η : Type} (β : η → V) (l : List η) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, i.val < j.val →
    ((diagram β).Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val)

theorem ordered_prepend {η : Type} {β : η → V} {p a : η} {l : List η}
    (path : OrderedPath β (a :: l)) (new : p ∉ a :: l)
    (edge : ∀ z ∈ a :: l, (diagram β).Adj p z ↔ z = a) : OrderedPath β (p :: a :: l) := by
  refine ⟨List.nodup_cons.mpr ⟨new,path.1⟩,?_⟩
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · intro j
    refine Fin.cases ?_ (fun m => ?_) j
    · intro bad; exact (Nat.lt_irrefl _ bad).elim
    · intro _
      change (diagram β).Adj p ((a :: l).get m) ↔ 0 + 1 = m.val + 1
      rw [edge _ (List.get_mem ..)]
      change (a :: l).get m = (a :: l).get 0 ↔ _
      rw [path.1.get_inj_iff,Fin.ext_iff]
      simp
  · intro j
    refine Fin.cases ?_ (fun m => ?_) j
    · intro bad; exact (Nat.not_lt_zero _ bad).elim
    · intro lt
      have h : k.val < m.val := Nat.lt_of_succ_lt_succ lt
      exact (path.2 k m h).trans (by simp [Fin.val_succ])

open Classical in
noncomputable def neighborsIn {η : Type} (β : η → V) (D : Finset η) (i : η) :=
  D.filter fun j => (diagram β).Adj i j

open Classical in
theorem path_from_endpoint {η : Type} {β : η → V}
    (D : Finset η) (a : η) (ha : a ∈ D) (conn : Connected β (D : Set η))
    (degree : ∀ i ∈ D, (neighborsIn β D i).card ≤ 2)
    (leaf : (neighborsIn β D a).card ≤ 1) :
    ∃ l : List η, (a :: l).toFinset = D ∧ OrderedPath β (a :: l) := by
  classical
  by_cases neighbor : ∃ b ∈ D, (diagram β).Adj a b
  · obtain ⟨b,hb,ab⟩ := neighbor
    have uniq (z) (hz : z ∈ D) (az : (diagram β).Adj a z) : z = b :=
      Finset.card_le_one_iff.mp leaf (Finset.mem_filter.mpr ⟨hz,az⟩) (Finset.mem_filter.mpr ⟨hb,ab⟩)
    let T := D.erase a
    have bt : b ∈ T := Finset.mem_erase.mpr ⟨ab.ne.symm,hb⟩
    let f (i : η) := if i = a then b else i
    have mem (i : η) (hi : i ∈ D) : f i ∈ T := by
      by_cases e : i = a <;> simp [f,e,T,ab.ne.symm,hb,hi]
    have edge {i j : η} (h : AdjIn β (D : Set η) i j) :
        Relation.ReflTransGen (AdjIn β (T : Set η)) (f i) (f j) := by
      obtain ⟨hi,hj,ij⟩ := h
      by_cases ei : i = a
      · subst i
        obtain rfl : j = b := uniq _ hj ij
        simp [f]
        exact .refl
      by_cases ej : j = a
      · subst j
        obtain rfl : i = b := uniq _ hi ij.symm
        simp [f]
        exact .refl
      exact .single ⟨mem _ hi,mem _ hj,by simpa [f,ei,ej] using ij⟩
    have maps {i j : η} (p : Relation.ReflTransGen (AdjIn β (D : Set η)) i j) :
        Relation.ReflTransGen (AdjIn β (T : Set η)) (f i) (f j) := by
      induction p with
      | refl => exact .refl
      | tail _ e ih => exact ih.trans (edge e)
    have cT : Connected β (T : Set η) := by
      refine ⟨⟨b,bt⟩,?_⟩
      intro i hi j hj
      have ei := Finset.mem_erase.mp hi
      have ej := Finset.mem_erase.mp hj
      simpa [f,ei.1,ej.1] using maps (conn.2 i ei.2 j ej.2)
    have monot (i) : neighborsIn β T i ⊆ neighborsIn β D i :=
      Finset.filter_subset_filter _ (Finset.erase_subset a D)
    have nbr : neighborsIn β T b = (neighborsIn β D b).erase a := by
      ext i; simp [neighborsIn,T,and_assoc]
    have leafT : (neighborsIn β T b).card ≤ 1 := by
      have memA : a ∈ neighborsIn β D b := Finset.mem_filter.mpr ⟨ha,ab.symm⟩
      rw [nbr,Finset.card_erase_of_mem memA]
      have bound := degree b hb
      omega
    obtain ⟨l,setT,path⟩ := path_from_endpoint T b bt cT
      (fun i hi => (Finset.card_le_card (monot i)).trans (degree i (Finset.mem_of_mem_erase hi))) leafT
    have entries (z) : z ∈ b :: l ↔ z ∈ T := by rw [←setT,List.mem_toFinset]
    refine ⟨b :: l,?_,ordered_prepend path (fun h => (Finset.mem_erase.mp ((entries _).mp h)).1 rfl) ?_⟩
    · simp [setT,T,ha]
    · intro z hz
      exact ⟨uniq z (Finset.mem_of_mem_erase ((entries z).mp hz)),fun e => e.symm ▸ ab⟩
  · have only (z) (hz : z ∈ D) : z = a := by
      have p := conn.2 a ha z hz
      induction p with
      | refl => rfl
      | tail _ e ih =>
        have prev := ih e.1
        exact (neighbor ⟨_,e.2.1,prev ▸ e.2.2⟩).elim
    refine ⟨[],?_,by simp [OrderedPath]⟩
    ext z
    simpa using (show z = a ↔ z ∈ D from ⟨fun h => h.symm ▸ ha,only z⟩)
termination_by D.card
decreasing_by exact Finset.card_erase_lt_of_mem ha

theorem path_of_endpoint {η : Type} {β : η → V}
    {D : Finset η} {a : η} (ha : a ∈ D) (conn : Connected β (D : Set η))
    (degree : ∀ i ∈ D, (neighborsIn β D i).card ≤ 2) (leaf : (neighborsIn β D a).card ≤ 1) :
    IsPathDiagram β D := by
  classical
  obtain ⟨l,e,p⟩ := path_from_endpoint D a ha conn degree leaf
  exact ⟨a :: l,p.1,fun i => by rw [←e,List.mem_toFinset],p.2⟩

namespace GramTree

open Matrix

variable {δ : Type} [Fintype δ] [DecidableEq δ]

def IsFin (B : Matrix δ δ ℝ) : Prop :=
  B.PosDef ∧
  (∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ B i j = -Real.sqrt (B i i * B j j) * Real.cos (Real.pi / m))

/-- The Coxeter diagram of `B`: nodes `δ`; distinct nodes `i, j` are joined exactly when `B i j ≠ 0` (label `m_ij ≥ 3`;
label `2` means no edge). -/
def diagram (B : Matrix δ δ ℝ) : SimpleGraph δ :=
  SimpleGraph.fromRel (fun i j => B i j ≠ 0)

open Classical in
/-- The degree of a node in the diagram: the number of nodes joined to it. -/
noncomputable def deg (B : Matrix δ δ ℝ) (v : δ) : ℕ :=
  (Finset.univ.filter (fun j => (diagram B).Adj v j)).card

/-- The edge weight `p_ij = 2 cos(π/m_ij) = -2 (α_i, α_j) / √((α_i,α_i)(α_j,α_j))`; `p = 1` is label `3`. -/
noncomputable def weight (B : Matrix δ δ ℝ) (i j : δ) : ℝ :=
  -2 * B i j / Real.sqrt (B i i * B j j)

variable {B : Matrix δ δ ℝ}

omit [Fintype δ] [DecidableEq δ] in
theorem off_nonpos (h : IsFin B) {i j : δ} (hne : i ≠ j) : B i j ≤ 0 := by
  obtain ⟨m, hm, he⟩ := h.2 i j hne
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hangle : Real.pi / (m : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm'
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi / (m : ℝ))
    (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi) hangle
  rw [Real.cos_pi_div_two] at hc
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hc

omit [Fintype δ] [DecidableEq δ] in
theorem weight_symm (h : IsFin B) (i j : δ) :
    weight B i j = weight B j i := by
  have hs : B j i = B i j := by simpa using h.1.isHermitian.apply i j
  unfold weight
  rw [hs, mul_comm (B i i) (B j j)]

omit [Fintype δ] [DecidableEq δ] in
theorem weight_bounds (h : IsFin B) {i j : δ} (e : (diagram B).Adj i j) :
    1 ≤ weight B i j ∧ (weight B i j = 1 ∨ Real.sqrt 2 ≤ weight B i j) := by
  obtain ⟨hne, hor⟩ := (SimpleGraph.fromRel_adj _ _ _).mp e
  have hs : B j i = B i j := by simpa using h.1.isHermitian.apply i j
  have hn : B i j ≠ 0 := by simpa [hs] using hor
  obtain ⟨m, hm, he⟩ := h.2 i j hne
  have hd : 0 < Real.sqrt (B i i * B j j) :=
    Real.sqrt_pos.2 (mul_pos h.1.diag_pos h.1.diag_pos)
  have hw : weight B i j = 2 * Real.cos (Real.pi / m) := by
    unfold weight
    rw [he]
    field_simp
  have h3 : m ≠ 2 := by
    rintro rfl
    simp [Real.cos_pi_div_two] at he
    exact hn he
  rw [hw]
  by_cases h3' : m = 3
  · subst m
    norm_num [Real.cos_pi_div_three]
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi / (m : ℝ))
    (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi)
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0:ℝ) < 4) hm')
  rw [Real.cos_pi_div_four] at hc
  constructor
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  · exact Or.inr (by linarith)

theorem positive_solution (h : IsFin B) :
    ∃ x : δ → ℝ, (∀ i, 0 ≤ x i) ∧ B.mulVec x = fun _ => 1 := by
  classical
  let x := B⁻¹.mulVec (fun _ => (1 : ℝ))
  have hx : B.mulVec x = fun _ => 1 := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.1.det_pos.ne')]
    simp
  refine ⟨x, ?_, hx⟩
  let u : δ → ℝ := fun i => min (x i) 0
  have hu : u = 0 := by
    by_contra hn
    have hp := h.1.dotProduct_mulVec_pos hn
    have hsum : ∑ i, u i * B.mulVec u i ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      by_cases hi : 0 ≤ x i
      · simp [u, min_eq_right hi]
      have hrow : B.mulVec x i ≤ B.mulVec u i := by
        change (∑ j, B i j * x j) ≤ ∑ j, B i j * u j
        apply Finset.sum_le_sum
        intro j _
        by_cases heq : i = j
        · subst j
          simp [u, min_eq_left (le_of_not_ge hi)]
        exact mul_le_mul_of_nonpos_left (min_le_left _ _) (off_nonpos h heq)
      rw [hx] at hrow
      exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (by dsimp at hrow; linarith)
    have hp' : 0 < ∑ i, u i * B.mulVec u i := by simpa [dotProduct] using hp
    linarith
  intro i
  have hi := congrFun hu i
  simpa [u, min_eq_right_iff] using hi

theorem potential (h : IsFin B) :
    ∃ f : δ → ℝ, (∀ i, 0 ≤ f i) ∧
      ∀ (i : δ) (s : Finset δ), (∀ j ∈ s, (diagram B).Adj i j) →
        ∑ j ∈ s, weight B i j * f j < 2 * f i := by
  classical
  obtain ⟨x, hx, hrow⟩ := positive_solution h
  let d : δ → ℝ := fun i => Real.sqrt (B i i)
  have hd (i) : 0 < d i := Real.sqrt_pos.2 h.1.diag_pos
  let f := fun i => d i * x i
  refine ⟨f, fun i => mul_nonneg (hd i).le (hx i), ?_⟩
  intro i s hs
  let a := fun j => (if j = i then 2 * f i else 0) - (2 / d i) * (B i j * x j)
  have heq (j) (hne : i ≠ j) : a j = weight B i j * f j := by
    dsimp [a, weight, f]
    rw [ite_eq_right (Ne.symm hne), Real.sqrt_mul (h.1.diag_pos.le)]
    change _ = -2 * B i j / (d i * d j) * (d j * x j)
    field_simp [(hd i).ne', (hd j).ne']
    ring
  have ha (j) : 0 ≤ a j := by
    by_cases he : j = i
    · subst j
      have hh : d i ^ 2 = B i i := Real.sq_sqrt h.1.diag_pos.le
      simp only [a, f, ite_true, eq_self]
      rw [← hh]
      field_simp [(hd i).ne']
      nlinarith
    dsimp [a]
    rw [ite_eq_right he, zero_sub]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (off_nonpos h (Ne.symm he)) (hx j)))
  calc
    ∑ j ∈ s, weight B i j * f j = ∑ j ∈ s, a j :=
      Finset.sum_congr rfl fun j hj => (heq j (hs j hj).ne).symm
    _ ≤ ∑ j, a j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ha j
    _ = 2 * f i - (2 / d i) * 1 := by
      simp only [a, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.mul_sum]
      change _ - 2 / d i * B.mulVec x i = _
      rw [hrow]
    _ < 2 * f i := by
      have hp := div_pos (by norm_num : (0 : ℝ) < 2) (hd i)
      linarith

structure Budget (B : Matrix δ δ ℝ) where
  fin : IsFin B
  f : δ → ℝ
  nonneg : ∀ i, 0 ≤ f i
  row : ∀ (i : δ) (s : Finset δ), (∀ j ∈ s, (diagram B).Adj i j) →
    ∑ j ∈ s, weight B i j * f j < 2 * f i

variable (A : Budget B)

omit [Fintype δ] [DecidableEq δ] in
theorem cost_ge {i j} (e : (diagram B).Adj i j) :
    A.f j ≤ weight B i j * A.f j := by
  simpa using mul_le_mul_of_nonneg_right (weight_bounds A.fin e).1 (A.nonneg j)

omit [Fintype δ] [DecidableEq δ] in
theorem one_cost {i j} (e : (diagram B).Adj i j) :
    weight B i j * A.f j < 2 * A.f i := by
  classical
  simpa using A.row i {j} (by simpa using e)

omit [Fintype δ] in
theorem pair_cost {i j k} (ej : (diagram B).Adj i j)
    (ek : (diagram B).Adj i k) (hne : j ≠ k) :
    weight B i j * A.f j + weight B i k * A.f k < 2 * A.f i := by
  classical
  rw [← Finset.sum_pair (f := fun v => weight B i v * A.f v) hne]
  apply A.row
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> assumption

theorem half_lt_cost {i j} (e : (diagram B).Adj i j) :
    A.f i / 2 < weight B i j * A.f j := by
  linarith [cost_ge A e.symm, one_cost A e.symm, cost_ge A e]

omit [Fintype δ] [DecidableEq δ] in
theorem light_of_fall {i j} (e : (diagram B).Adj i j)
    (fall : weight B i j * A.f j < A.f i) : weight B i j = 1 := by
  rcases (weight_bounds A.fin e).2 with h | h
  · exact h
  have hp : 0 < weight B i j := lt_of_lt_of_le zero_lt_one (weight_bounds A.fin e).1
  have hr := one_cost A e.symm
  rw [weight_symm A.fin j i] at hr
  have hsq : (2 : ℝ) ≤ weight B i j ^ 2 := by
    nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg (2:ℝ)] : -weight B i j ≤ Real.sqrt 2) h,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [mul_lt_mul_of_pos_left hr hp, mul_le_mul_of_nonneg_right hsq (A.nonneg i)]

noncomputable def neighbors (B : Matrix δ δ ℝ) (i : δ) : Finset δ :=
  open Classical in Finset.univ.filter fun j => (diagram B).Adj i j

omit [DecidableEq δ] in
@[simp] theorem mem_neighbors {i j} :
    j ∈ neighbors B i ↔ (diagram B).Adj i j := by classical simp [neighbors]

theorem many_cost {i : δ} {s : Finset δ} (hs : s.Nonempty)
    (hadj : ∀ j ∈ s, (diagram B).Adj i j) :
    (s.card : ℝ) * (A.f i / 2) < ∑ j ∈ s, weight B i j * A.f j := by
  simpa using Finset.sum_lt_sum_of_nonempty hs (fun j hj => half_lt_cost A (hadj j hj))

include A in
theorem degree_le (i : δ) : deg B i ≤ 3 := by
  by_contra! h
  let s := neighbors B i
  have hcard : 4 ≤ s.card := by change 4 ≤ deg B i; omega
  have hcast : (4 : ℝ) ≤ s.card := by exact_mod_cast hcard
  have hadj : ∀ j ∈ s, (diagram B).Adj i j := fun _ hj => mem_neighbors.mp hj
  have hlow := many_cost A (Finset.card_pos.mp (by omega : 0 < s.card)) hadj
  have hupp := A.row i s hadj
  nlinarith [mul_le_mul_of_nonneg_right hcast (A.nonneg i)]

theorem branch_fall {i j} (hb : 3 ≤ deg B i) (e : (diagram B).Adj i j) :
    weight B i j * A.f j < A.f i := by
  classical
  let s := neighbors B i
  have hj : j ∈ s := mem_neighbors.mpr e
  have hs : 3 ≤ s.card := hb
  have hcard : 2 ≤ (s.erase j).card := by rw [Finset.card_erase_of_mem hj]; omega
  have hcast : (2 : ℝ) ≤ (s.erase j).card := by exact_mod_cast hcard
  have hadj : ∀ k ∈ s, (diagram B).Adj i k := fun _ hk => mem_neighbors.mp hk
  have hlow := many_cost A (Finset.card_pos.mp (by omega : 0 < (s.erase j).card))
    (fun k hk => hadj k (Finset.mem_of_mem_erase hk))
  have hupp := A.row i s hadj
  rw [← Finset.sum_erase_add s _ hj] at hupp
  nlinarith [mul_le_mul_of_nonneg_right hcast (A.nonneg i)]

include A in
theorem acyclic : (diagram B).IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨u, hu, hmin⟩ := c.support.toFinset.exists_min_image A.f
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hum := List.mem_toFinset.mp hu
  let p := c.rotate u hum
  have hp : p.IsCycle := hc.rotate hum
  have hn : ¬p.Nil := hp.not_nil
  have es := p.adj_snd hn
  have et := (p.adj_penultimate hn).symm
  have hsmall (k : ℕ) : A.f u ≤ A.f (p.getVert k) := by
    apply hmin _ (List.mem_toFinset.mpr _)
    exact (c.mem_support_rotate_iff u hum).mp (p.getVert_mem_support k)
  have hs : A.f u ≤ A.f p.snd := hsmall 1
  have ht : A.f u ≤ A.f p.penultimate := hsmall (p.length - 1)
  linarith [pair_cost A es et hp.snd_ne_penultimate, cost_ge A es, cost_ge A et]

inductive Descent (A : Budget B) (b : δ) : δ → Prop where
  | root : Descent A b b
  | step {u v} : Descent A b u → (diagram B).Adj u v → A.f v < A.f u →
      weight B u v = 1 → Descent A b v

theorem descent_neighbor {b u v : δ} (hb : 3 ≤ deg B b) (hu : Descent A b u)
    (e : (diagram B).Adj u v) : Descent A b v ∧ weight B u v = 1 := by
  cases hu with
  | root =>
    have h := branch_fall A hb e
    have h1 := light_of_fall A e h
    exact ⟨.step .root e (lt_of_le_of_lt (cost_ge A e) h) h1, h1⟩
  | @step k u hk eku hlt hw =>
    by_cases he : k = v
    · subst v
      exact ⟨hk, (weight_symm A.fin u k).trans hw⟩
    have hsum := pair_cost A eku.symm e he
    have hfall : weight B u v * A.f v < A.f u := by linarith [cost_ge A eku.symm]
    have h1 := light_of_fall A e hfall
    exact ⟨.step (.step hk eku hlt hw) e (lt_of_le_of_lt (cost_ge A e) hfall) h1, h1⟩

theorem descend_walk {b u v : δ} (hb : 3 ≤ deg B b)
    (p : (diagram B).Walk u v) (hu : Descent A b u) : Descent A b v := by
  induction p with
  | nil => exact hu
  | cons e _ ih => exact ih (descent_neighbor A hb hu e).1

theorem all_descend {b : δ} (hb : 3 ≤ deg B b) (hc : (diagram B).Connected)
    (v : δ) : Descent A b v := by
  obtain ⟨p⟩ := hc.preconnected b v
  exact descend_walk A hb p .root

include A in
theorem branch_unique {b v : δ} (hb : 3 ≤ deg B b) (hv : 3 ≤ deg B v)
    (hc : (diagram B).Connected) : b = v := by
  have h := all_descend A hb hc v
  cases h with
  | root => rfl
  | step _ e hlt _ =>
    exact False.elim ((not_lt_of_ge (cost_ge A e.symm)) ((branch_fall A hv e.symm).trans hlt))

theorem budget_of_fin (h : IsFin B) : Nonempty (Budget B) := by
  obtain ⟨f, hf, hr⟩ := potential h
  exact ⟨⟨h, f, hf, hr⟩⟩

theorem tree_shape (h : IsFin B) (connected : (diagram B).Connected) :
    (diagram B).IsTree ∧ (∀ v, deg B v ≤ 3) ∧
      ∀ u v, deg B u = 3 → deg B v = 3 → u = v := by
  obtain ⟨A⟩ := budget_of_fin h
  exact ⟨⟨connected, acyclic A⟩,degree_le A,
    fun _ _ hu hv => branch_unique A hu.ge hv.ge connected⟩

end GramTree

omit [DecidableEq ι] in
theorem induced_connected {D : Finset ι} (hc : Connected α (D : Set ι)) :
    ((diagram α).induce (D : Set ι)).Connected := by
  let G := (diagram α).induce (D : Set ι)
  have walk {i j} (p : Relation.ReflTransGen (AdjIn α (D : Set ι)) i j) :
      ∀ (hi : i ∈ D) (hj : j ∈ D), G.Reachable ⟨i,hi⟩ ⟨j,hj⟩ := by
    induction p with
    | refl => intro hi _; exact .refl _
    | tail _ e ih =>
      intro hi hj
      exact (ih hi e.1).trans (show G.Adj ⟨_,e.1⟩ ⟨_,hj⟩ from e.2.2).reachable
  let : Nonempty D := hc.1.to_subtype
  exact ⟨fun i j => walk (hc.2 i.val i.2 j.val j.2) i.2 j.2⟩

open Classical in
theorem induced_degree (D : Finset ι) (i : D) :
    ((diagram α).induce (D : Set ι)).degree i = (neighborsIn α D i.val).card := by
  classical
  let G := (diagram α).induce (D : Set ι)
  have eq : (G.neighborFinset i).image Subtype.val = neighborsIn α D i.val := by
    ext j
    constructor
    · intro h
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨k.2,(G.mem_neighborFinset i k).mp hk⟩
    · intro h
      obtain ⟨hj,adj⟩ := Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨⟨j,hj⟩,(G.mem_neighborFinset i _).mpr adj,rfl⟩
  rw [←eq,Finset.card_image_of_injective _ Subtype.val_injective,G.card_neighborFinset_eq_degree]

open Classical in
theorem finite_diagram_tree (F : DiagramData α) :
    ((diagram α).induce (F.D : Set ι)).IsTree ∧
      (∀ i ∈ F.D, (neighborsIn α F.D i).card ≤ 3) ∧
      ∀ u ∈ F.D, ∀ v ∈ F.D, (neighborsIn α F.D u).card = 3 →
        (neighborsIn α F.D v).card = 3 → u = v := by
  classical
  let β := fun i : F.D => α i.val
  let B := Matrix.gram ℝ β
  have fin : GramTree.IsFin B := by
    refine ⟨Matrix.posDef_gram_of_linearIndependent (F.independent.comp _ Subtype.val_injective),?_⟩
    intro i j hij
    obtain ⟨m,hm,e⟩ := F.angle i.val j.val (fun eq => hij (Subtype.ext eq))
    exact ⟨m,hm,by simpa [B,Matrix.gram_apply,β,F.unit] using e⟩
  let G := (diagram α).induce (F.D : Set ι)
  have same : GramTree.diagram B = G := by
    ext i j
    change (SimpleGraph.fromRel (fun i j => B i j ≠ 0)).Adj i j ↔ (diagram α).Adj i.val j.val
    rw [SimpleGraph.fromRel_adj]
    change (i ≠ j ∧ (⟪α i.val,α j.val⟫ ≠ 0 ∨ ⟪α j.val,α i.val⟫ ≠ 0)) ↔
      i.val ≠ j.val ∧ ⟪α i.val,α j.val⟫ ≠ 0
    rw [real_inner_comm (α j.val) (α i.val),or_self]
    exact and_congr (not_congr Subtype.ext_iff) Iff.rfl
  have deg (i : F.D) : GramTree.deg B i = (neighborsIn α F.D i.val).card := by
    rw [←induced_degree F.D i,←SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
    unfold GramTree.deg
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change (GramTree.diagram B).Adj i j ↔ G.Adj i j
    rw [same]
  obtain ⟨tree,bound,unique⟩ := GramTree.tree_shape fin (same.symm ▸ induced_connected F.connected)
  refine ⟨show G.IsTree from same ▸ tree, fun i hi => (deg ⟨i,hi⟩) ▸ bound ⟨i,hi⟩, ?_⟩
  intro i hi j hj di dj
  exact congrArg Subtype.val (unique ⟨i,hi⟩ ⟨j,hj⟩ ((deg _).trans di) ((deg _).trans dj))

open Classical in
open scoped Sym2 in
theorem distinct_arms {η : Type} {β : η → V} (D : Finset η) {b i j : η}
    (tree : ((diagram β).induce (D : Set η)).IsTree) (hb : b ∈ D)
    (hi : i ∈ neighborsIn β D b) (hj : j ∈ neighborsIn β D b)
    (p : Relation.ReflTransGen (AdjIn β (D.erase b : Finset η)) i j) : i = j := by
  classical
  by_contra ne
  obtain ⟨im,bi⟩ := Finset.mem_filter.mp hi
  obtain ⟨jm,bj⟩ := Finset.mem_filter.mp hj
  let G := (diagram β).induce (D : Set η)
  let B : D := ⟨b,hb⟩
  let I : D := ⟨i,im⟩
  let J : D := ⟨j,jm⟩
  let H := G.deleteEdges {s(B,I)}
  have bad := SimpleGraph.isBridge_iff.mp
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic (show G.Adj B I from bi))
  have lift {x z} (q : Relation.ReflTransGen (AdjIn β (D.erase b : Finset η)) x z) :
      ∀ (hx : x ∈ D) (hz : z ∈ D), H.Reachable ⟨x,hx⟩ ⟨z,hz⟩ := by
    induction q with
    | refl => intro hx _; exact .refl _
    | tail _ e ih =>
      intro hx hz
      have xp := Finset.mem_erase.mp e.1
      have zp := Finset.mem_erase.mp e.2.1
      apply (ih hx xp.2).trans
      apply SimpleGraph.Adj.reachable
      refine SimpleGraph.deleteEdges_adj.mpr ⟨e.2.2,?_⟩
      intro mem
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp mem) with m|m
      · exact xp.1 (congrArg Subtype.val m.1)
      · exact zp.1 (congrArg Subtype.val m.2)
  have bjH : H.Adj B J := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨bj,?_⟩
    intro mem
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp mem) with m|m
    · exact ne (congrArg Subtype.val m.2.symm)
    · exact bi.ne (congrArg Subtype.val m.1)
  exact bad (bjH.reachable.trans (lift p im jm).symm)

open Classical in
theorem connected_insert_adj {η : Type} {β : η → V} {b i : η} {C : Finset η}
    (hi : i ∈ C) (bi : (diagram β).Adj b i) (conn : Connected β (C : Set η)) :
    Connected β (insert b C : Finset η) := by
  classical
  let S := insert b C
  have sub : C ⊆ S := Finset.subset_insert _ _
  have lift {x z} (p : Relation.ReflTransGen (AdjIn β (C : Set η)) x z) :
      Relation.ReflTransGen (AdjIn β (S : Set η)) x z := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail ⟨sub e.1,sub e.2.1,e.2.2⟩
  have toI (x) (hx : x ∈ S) : Relation.ReflTransGen (AdjIn β (S : Set η)) x i := by
    rcases Finset.mem_insert.mp hx with rfl|m
    · exact .single ⟨Finset.mem_insert_self ..,sub hi,bi⟩
    · exact lift (conn.2 x m i hi)
  refine ⟨⟨i,sub hi⟩,?_⟩
  intro x hx z hz
  apply (toI x hx).trans
  rcases Finset.mem_insert.mp hz with rfl|m
  · exact .single ⟨sub hi,Finset.mem_insert_self ..,bi.symm⟩
  · exact lift (conn.2 i hi z m)

open Classical in
theorem tree_path_or_triod {η : Type} {β : η → V} (D : Finset η)
    (conn : Connected β (D : Set η)) (tree : ((diagram β).induce (D : Set η)).IsTree)
    (bound : ∀ i ∈ D, (neighborsIn β D i).card ≤ 3)
    (uniq : ∀ u ∈ D, ∀ v ∈ D, (neighborsIn β D u).card = 3 →
      (neighborsIn β D v).card = 3 → u = v) :
    IsPathDiagram β D ∨ IsTriodDiagram β D := by
  classical
  by_cases branch : ∃ b ∈ D, (neighborsIn β D b).card = 3
  case neg =>
    left
    have small (x) (hx : x ∈ D) : (neighborsIn β D x).card ≤ 2 := by
      exact Nat.le_of_lt_succ (lt_of_le_of_ne (bound x hx) (fun e => branch ⟨x,hx,e⟩))
    cases subsingleton_or_nontrivial D with
    | inl single =>
      obtain ⟨a,ha⟩ := conn.1
      apply path_of_endpoint ha conn small
      apply Finset.card_le_one_iff.mpr
      intro i j hi hj
      exact congrArg Subtype.val (single.elim (⟨i,(Finset.mem_filter.mp hi).1⟩ : D)
        ⟨j,(Finset.mem_filter.mp hj).1⟩)
    | inr nontriv =>
      obtain ⟨a,leaf⟩ := tree.exists_vert_degree_one_of_nontrivial
      exact path_of_endpoint a.2 conn small ((induced_degree D a).symm.trans leaf).le
  case pos =>
    right
    obtain ⟨b,hb,db⟩ := branch
    let T := D.erase b
    let N := neighborsIn β D b
    let C (i : η) := T.filter fun j => Relation.ReflTransGen (AdjIn β (T : Set η)) i j
    have im {i} (hi : i ∈ N) : i ∈ T := by
      obtain ⟨m,e⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_erase.mpr ⟨e.ne.symm,m⟩
    have ci {i} (hi : i ∈ N) : i ∈ C i := Finset.mem_filter.mpr ⟨im hi,.refl⟩
    have cc {i} (hi : i ∈ N) : IsComp β (T : Set η) (C i : Set η) :=
      ⟨i,im hi,Set.ext fun _ => Finset.mem_filter⟩
    have cover (x) (hx : x ∈ D) : x = b ∨ ∃ i ∈ N, x ∈ C i := by
      have p := conn.2 b hb x hx
      clear hx
      induction p with
      | refl => exact Or.inl rfl
      | @tail u z _ e ih =>
        by_cases last : z = b
        · exact Or.inl last
        right
        have mt := Finset.mem_erase.mpr ⟨last,e.2.1⟩
        rcases ih with rfl|⟨i,hi,ip⟩
        · have nn : _ ∈ N := Finset.mem_filter.mpr ⟨e.2.1,e.2.2⟩
          exact ⟨_,nn,ci nn⟩
        · obtain ⟨mp,q⟩ := Finset.mem_filter.mp ip
          exact ⟨i,hi,Finset.mem_filter.mpr ⟨mt,q.tail ⟨mp,mt,e.2.2⟩⟩⟩
    have same {i j} (hi : i ∈ N) (hj : j ∈ N) (m : j ∈ C i) : i = j :=
      distinct_arms D tree hb hi hj (Finset.mem_filter.mp m).2
    have small {z} (hz : z ∈ T) : (neighborsIn β D z).card ≤ 2 := by
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp hz
      exact Nat.le_of_lt_succ (lt_of_le_of_ne (bound z m) (fun e => ne (uniq z m b hb e db)))
    let arms := N.image C
    refine ⟨b,arms,?_,?_,?_,?_⟩
    · ext x
      change (x ∈ D.filter fun j => (neighborsIn β D j).card = 3) ↔ _
      simp only [Finset.mem_filter,Finset.mem_singleton]
      exact ⟨fun h => uniq x h.1 b hb h.2 db,fun e => e.symm ▸ ⟨hb,db⟩⟩
    · change (N.image C).card = 3
      rw [Finset.card_image_of_injOn]
      · exact db
      · intro i hi j hj eq
        exact same hi hj (eq ▸ ci hj)
    · intro A
      constructor
      · rintro h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact cc hi
      · intro h
        obtain ⟨x,hx,eq⟩ := h
        have mt := Finset.mem_erase.mp hx
        obtain ha|⟨i,hi,mem⟩ := cover x mt.2
        · exact (mt.1 ha).elim
        have xa : x ∈ A := by
          change x ∈ (A : Set η)
          rw [eq]
          exact ⟨hx,.refl⟩
        have eqA : C i = A := by
          by_contra ne
          exact Finset.disjoint_left.mp (normal_components_disjoint (cc hi) ⟨x,hx,eq⟩ ne) mem xa
        exact Finset.mem_image.mpr ⟨i,hi,eqA⟩
    · intro A m
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp m
      have base := comp_connected (cc hi)
      have sub : C i ⊆ T := Finset.filter_subset _ _
      have subD : insert b (C i) ⊆ D := Finset.insert_subset hb (sub.trans (Finset.erase_subset ..))
      have bi : (diagram β).Adj b i := (Finset.mem_filter.mp hi).2
      have mono {P : Finset η} (e : P ⊆ D) (z) : neighborsIn β P z ⊆ neighborsIn β D z :=
        Finset.filter_subset_filter _ e
      have degC (z) (hz : z ∈ C i) : (neighborsIn β (C i) z).card ≤ 2 :=
        (Finset.card_le_card (mono (sub.trans (Finset.erase_subset ..)) z)).trans (small (sub hz))
      have leafI : (neighborsIn β (C i) i).card ≤ 1 := by
        have mem : b ∈ neighborsIn β D i := Finset.mem_filter.mpr ⟨hb,bi.symm⟩
        have inc : neighborsIn β (C i) i ⊆ (neighborsIn β D i).erase b := by
          intro z hz
          have h := Finset.mem_filter.mp hz
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (sub h.1)).1,
            Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (sub h.1),h.2⟩⟩
        have ct := Finset.card_le_card inc
        rw [Finset.card_erase_of_mem mem] at ct
        have := small (im hi)
        omega
      have leafB : (neighborsIn β (insert b (C i)) b).card ≤ 1 := by
        have only (z) (hz : z ∈ neighborsIn β (insert b (C i)) b) : z = i := by
          obtain ⟨mz,adj⟩ := Finset.mem_filter.mp hz
          obtain eq|c := Finset.mem_insert.mp mz
          · exact (adj.ne eq.symm).elim
          · exact (same hi (Finset.mem_filter.mpr ⟨subD mz,adj⟩) c).symm
        exact Finset.card_le_one_iff.mpr fun {x z} hx hz => (only x hx).trans (only z hz).symm
      refine ⟨path_of_endpoint (ci hi) base degC leafI,
        path_of_endpoint (Finset.mem_insert_self ..) (connected_insert_adj (ci hi) bi base) ?_ leafB⟩
      intro z hz
      obtain rfl|m := Finset.mem_insert.mp hz
      · omega
      · exact (Finset.card_le_card (mono subD z)).trans (small (sub m))

theorem elliptic_law_no_real_eigenspaces (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (hp : fixedWithin α F.D y = ⊥)
    (hm : fixedWithin α F.D (-y) = ⊥) :
    2 * (nMax α F.D (F.J : Set ι) y : ℤ) = fixDim α F.D (-y) +
      (F.J.card : ℤ) - (F.K.card : ℤ) - correction F y := by
  obtain ⟨tree,bound,unique⟩ := finite_diagram_tree F
  rcases tree_path_or_triod F.D F.connected tree bound unique with path|triod
  · exact elliptic_law_path_no_real F hy hp hm path
  · exact elliptic_law_triod_no_real F hy hp hm triod

theorem positive_root_halfspace (F : DiagramData α) :
    ∃ w : V, ∀ a, IsPosRootIn α F.D a → 0 < ⟪a,w⟫ := by
  obtain ⟨w,hw⟩ := pairing_vector F (fun _ => 1)
  refine ⟨w,?_⟩
  intro a ha
  obtain ⟨d,rep,nn⟩ := ha.2
  have pairing : ⟪a,w⟫ = ∑ j ∈ F.D, d j := by
    conv_lhs => rw [rep,sum_inner]
    apply Finset.sum_congr rfl
    intro j hj
    rw [real_inner_smul_left,hw j hj,mul_one]
  rw [pairing]
  apply lt_of_le_of_ne (Finset.sum_nonneg nn)
  intro e
  have zero := (Finset.sum_eq_zero_iff_of_nonneg nn).mp e.symm
  have za : a = 0 := rep.trans (Finset.sum_eq_zero fun j hj => by rw [zero j hj,zero_smul])
  simpa [za] using posRoot_norm F.unit ha

def perpendicularRoots (F : DiagramData α) : Set V :=
  {a | IsPosRootIn α F.D a ∧ ∀ k ∈ F.D, k ∉ F.J → ⟪a,α k⟫ = 0}

theorem count_when_negates_span (F : DiagramData α) {y : Module.End ℝ V}
    (neg : ∀ x ∈ parSpan α F.D, y x = -x) :
    nMax α F.D (F.J : Set ι) y = (perpendicularRoots F).ncard := by
  classical
  have counts (w : Module.End ℝ V) (hc : ConjIn α (F.D : Set ι) y w) :
      NCount α F.D (F.J : Set ι) w = (perpendicularRoots F).ncard := by
    obtain ⟨g,hg,eq⟩ := hc
    obtain ⟨k,hk,_,gk⟩ := word_inverse F.unit hg
    unfold NCount
    congr 1
    ext a
    constructor
    · intro h; exact ⟨h.1,h.2.1⟩
    · intro ha
      refine ⟨ha.1,ha.2,?_⟩
      rintro x ⟨d,_,rep⟩
      have hx : x ∈ parSpan α F.D := by
        rw [rep]
        apply Submodule.sum_mem
        intro i hi
        simp only [Finset.mem_filter] at hi
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi.1,rfl⟩)
      have back : g (k x) = x := congrArg (fun u : Module.End ℝ V => u x) gk
      calc
        w x = (w*g) (k x) := by rw [Module.End.mul_apply,back]
        _ = -x := by rw [eq,Module.End.mul_apply,neg _ (preserves_parSpan hk hx),map_neg,back]
  unfold nMax
  have eq : {n | ∃ w, ConjIn α (F.D : Set ι) y w ∧ n = NCount α F.D (F.J : Set ι) w} =
      {(perpendicularRoots F).ncard} := by
    ext n
    constructor
    · rintro ⟨w,hw,rfl⟩; exact counts w hw
    · rintro h
      have self : ConjIn α (F.D : Set ι) y y := ⟨1,word_one,by simp⟩
      exact ⟨y,self,h.trans (counts y self).symm⟩
  rw [eq,csSup_singleton]

theorem elliptic_law_when_negates_span (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (neg : ∀ x ∈ parSpan α F.D, y x = -x) :
    (2 * (nMax α F.D (F.J : Set ι) y : ℤ) = fixDim α F.D (-y) +
      (F.J.card : ℤ) - (F.K.card : ℤ) - correction F y) ↔
      (perpendicularRoots F).ncard = F.J.card := by
  have full : fixedWithin α F.D (-y) = parSpan α F.D := by
    ext x
    exact ⟨And.left,fun h => (negFixed_iff _ _ _).mpr ⟨h,neg x h⟩⟩
  have dim : fixDim α F.D (-y) = (F.D.card : ℤ) :=
    congrArg (fun n : ℕ => (n : ℤ)) ((congrArg (fun M : Submodule ℝ V => Module.finrank ℝ M) full).trans
      (span_rank F _))
  have size := Finset.card_union_of_disjoint F.colours.2.1
  rw [F.colours.1] at size
  rw [count_when_negates_span F neg,dim,correction_of_involution F hy
    (fun x hx => by rw [neg x hx,map_neg,neg x hx,neg_neg])]
  omega

theorem elliptic_involution_negates (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (he : IsEllipticIn α F.D y)
    (sq : ∀ x ∈ parSpan α F.D, y (y x) = x) :
    ∀ x ∈ parSpan α F.D, y x = -x := by
  intro x hx
  have remove := he (y x + x) ((parSpan α F.D).add_mem (preserves_parSpan hy hx) hx)
    (by rw [map_add,sq x hx,add_comm])
  exact eq_neg_of_add_eq_zero_left remove

theorem law_of_negates_span (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (neg : ∀ x ∈ parSpan α F.D, y x = -x) :
    2 * (nMax α F.D (F.J : Set ι) y : ℤ) = fixDim α F.D (-y) +
      (F.J.card : ℤ) - (F.K.card : ℤ) - correction F y := by
  exact (elliptic_law_when_negates_span F hy neg).mpr
    (InvolutionCount.component_root_count F.independent F.unit F.angle F.connected ⟨F.K,F.colours⟩ ⟨y,hy,neg⟩)

theorem elliptic_law_involution (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (he : IsEllipticIn α F.D y) (sq : y*y=1) :
    2 * (nMax α F.D (F.J : Set ι) y : ℤ) = fixDim α F.D (-y) +
      (F.J.card : ℤ) - (F.K.card : ℤ) - correction F y :=
  law_of_negates_span F hy (elliptic_involution_negates F hy he
    (fun x _ => congrArg (fun u : Module.End ℝ V => u x) sq))

theorem elliptic_law_rank_one (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (hp : fixedWithin α F.D y = ⊥)
    (card : F.D.card = 1) :
    2 * (nMax α F.D (F.J : Set ι) y : ℤ) = fixDim α F.D (-y) +
      (F.J.card : ℤ) - (F.K.card : ℤ) - correction F y := by
  by_cases hm : fixedWithin α F.D (-y) = ⊥
  · exact elliptic_law_no_real_eigenspaces F hy hp hm
  let P := parSpan α F.D
  let M := fixedWithin α F.D (-y)
  let : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (F.D.finite_toSet.image α)
  let : FiniteDimensional ℝ M := Submodule.finiteDimensional_of_le (show M ≤ P from inf_le_left)
  have nonzero : Module.finrank ℝ M ≠ 0 := fun e => hm (Submodule.finrank_eq_zero.mp e)
  have dim : Module.finrank ℝ P = 1 := (span_rank F _).trans card
  have full : M = P := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  exact law_of_negates_span F hy (fun x hx =>
    ((negFixed_iff _ _ _).mp (show x ∈ M from full.symm ▸ hx)).2)

theorem elliptic_law_rank_le_two (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (he : IsEllipticIn α F.D y)
    (hp : fixedWithin α F.D y = ⊥) (small : F.D.card ≤ 2) :
    2 * (nMax α F.D (F.J : Set ι) y : ℤ) = fixDim α F.D (-y) +
      (F.J.card : ℤ) - (F.K.card : ℤ) - correction F y := by
  by_cases one : F.D.card = 1
  · exact elliptic_law_rank_one F hy hp one
  have ne : F.D.Nonempty := F.connected.1
  have rank : F.D.card = 2 := by have := ne.card_pos; omega
  by_cases hm : fixedWithin α F.D (-y) = ⊥
  · exact elliptic_law_no_real_eigenspaces F hy hp hm
  obtain ⟨x,hx,xne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  obtain ⟨xm,neg⟩ := (negFixed_iff _ _ _).mp hx
  let P := parSpan α F.D
  let : Fact (Module.finrank ℝ P = 2) := ⟨(span_rank F F.D).trans rank⟩
  have pair {v : V} (hv : y v = -v) (w : V) : ⟪v,y w⟫ = -⟪v,w⟫ := by
    have h := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) y).mp (word_norm F.unit hy) v w
    rw [hv,inner_neg_left] at h; linarith
  apply law_of_negates_span F hy
  intro u hu
  let z := y u + u
  apply eq_neg_of_add_eq_zero_left
  change z = 0
  by_contra zn
  have zm : z ∈ P := P.add_mem (preserves_parSpan hy hu) hu
  have xz : ⟪x,z⟫ = 0 := by simp [z,inner_add_right,pair neg]
  have xy : ⟪x,y z⟫ = 0 := by rw [pair neg,xz,neg_zero]
  have mem := Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
    (𝕜 := ℝ) (v := (⟨x,xm⟩ : P)) (w := (⟨z,zm⟩ : P)) (u := (⟨y z,preserves_parSpan hy zm⟩ : P))
    (fun h => xne (congrArg Subtype.val h)) (fun h => zn (congrArg Subtype.val h)) xy xz
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  have cz : c • z = y z := congrArg Subtype.val hc
  have norm := word_norm F.unit hy z
  rw [←cz,norm_smul,Real.norm_eq_abs] at norm
  have cn : |c| = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr zn) (by simpa using norm : |c| * ‖z‖ = 1 * ‖z‖)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp cn with e|e
  · exact zn (he z zm (by simpa [e] using cz.symm))
  · have yz : y z = -z := by simpa [e] using cz.symm
    have zz : ⟪z,z⟫ = 0 := by
      conv_lhs => rhs; change y u + u
      rw [inner_add_right,pair yz,neg_add_cancel]
    exact zn (inner_self_eq_zero.mp zz)

theorem branchlaw_involution [Fintype ι] (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (sq : y*y=1) {r : ℕ} (hr : r ∈ values α F.D F.J y) :
    2 * (r : ℤ) = fixDim α F.D y + fixDim α F.D (-y) + (F.J.card : ℤ) - F.K.card - correction F y := by
  classical
  obtain ⟨L,t,hn,hr⟩ := hr
  have tt := conj_square_one F hn.2.1 sq
  apply link6_from_component_laws F hn hr
  intro comps v hc hv
  refine ⟨normal_negative_dimension F hn comps v hc hv,fun _ => 0,?_,?_⟩
  · rw [correction_of_involution F hy (fun x _ => congrArg (fun g : Module.End ℝ V => g x) sq)]
    simp
  intro C hC
  let G := componentDiagram F hn.1 ((hc C).mp hC)
  obtain ⟨group,act⟩ := hv C hC
  have vsq (x) (hx : x ∈ parSpan α C) : v C (v C x) = x := by
    rw [act _ (preserves_parSpan group hx),act x hx]
    exact congrArg (fun g : Module.End ℝ V => g x) tt
  have neg := elliptic_involution_negates G group (normal_factor_elliptic F hn ((hc C).mp hC) act) vsq
  have law := law_of_negates_span G group neg
  rw [correction_of_involution G group vsq] at law
  simpa only [G,componentDiagram] using law

theorem positive_rep_on_span (F : DiagramData α) {L : Finset ι} (sub : L ⊆ F.D)
    {a : V} (root : IsPosRootIn α F.D a) (mem : a ∈ parSpan α L) :
    ∃ c : ι → ℝ, a = ∑ i ∈ L, c i • α i ∧ ∀ i ∈ L, 0 ≤ c i := by
  classical
  obtain ⟨w,hw⟩ := pairing_vector F (fun j => if j ∈ L then 0 else 1)
  have orth {z} (h : z ∈ parSpan α L) : ⟪z,w⟫ = 0 := by
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,hi,rfl⟩ := hz
      change i ∈ L at hi
      simp [hw i (sub hi),hi]
    | zero => simp
    | add _ _ _ _ h k => rw [inner_add_left,h,k,add_zero]
    | smul _ _ _ h => rw [real_inner_smul_left,h,mul_zero]
  obtain ⟨c,rep,pos⟩ := root.2
  have zero := orth mem
  rw [rep,sum_inner] at zero
  simp only [real_inner_smul_left] at zero
  have nn (j) (hj : j ∈ F.D) : 0 ≤ c j * ⟪α j,w⟫ := by
    rw [hw j hj]; split <;> simp [pos j hj]
  refine ⟨c,rep.trans (Finset.sum_subset sub ?_).symm,fun i hi => pos i (sub hi)⟩
  intro i hi hn
  have h := (Finset.sum_eq_zero_iff_of_nonneg nn).mp zero i hi
  simp [hw i hi,hn] at h
  rw [h,zero_smul]

theorem reflection_positive_unless_simple (F : DiagramData α) {a : V}
    (root : IsPosRootIn α F.D a) {i : ι} (hi : i ∈ F.D) (ne : a ≠ α i) :
    IsPosRootIn α F.D (sref (α i) a) := by
  classical
  obtain ⟨g,hg,j,hj,eq⟩ := root.1
  have gen : InW α (F.D : Set ι) (sref (α i)) := ⟨[i],by simpa using hi,by simp⟩
  have sign := signed_root F (word_mul gen hg) hj
  rw [Module.End.mul_apply,←eq] at sign
  apply sign.resolve_right
  intro neg
  obtain ⟨w,hw⟩ := separator F i
  have ip : ⟪α i,w⟫ = 0 := by simp [hw _ hi]
  have pair : ⟪sref (α i) a,w⟫ = ⟪a,w⟫ := by
    change ⟪a - _ • α i,w⟫ = _
    rw [inner_sub_left,real_inner_smul_left,ip,mul_zero,sub_zero]
  have nonneg {z} (hz : IsPosRootIn α F.D z) : 0 ≤ ⟪z,w⟫ := by
    obtain ⟨d,rep,nn⟩ := hz.2
    rw [rep,sum_inner]
    exact Finset.sum_nonneg fun j hj => by
      rw [real_inner_smul_left,hw j hj]; split <;> simp [nn j hj]
  have n := nonneg neg
  rw [inner_neg_left,pair,neg_nonneg] at n
  have hzero := le_antisymm n (nonneg root)
  obtain ⟨c,rep,pos⟩ := root.2
  rw [rep,sum_inner] at hzero
  simp only [real_inner_smul_left] at hzero
  have nn (j) (hj : j ∈ F.D) : 0 ≤ c j * ⟪α j,w⟫ := by
    rw [hw j hj]; split <;> simp [pos j hj]
  have on : a = c i • α i := rep.trans (Finset.sum_eq_single i (fun j hj hji => by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg nn).mp hzero j hj
    simp [hw j hj,hji] at hz
    rw [hz,zero_smul]) (fun h => (h hi).elim))
  have norm := posRoot_norm F.unit root
  rw [on,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pos _ hi),F.unit,mul_one] at norm
  exact ne (by simpa [norm] using on)

theorem positive_root_restriction (F : DiagramData α) {L : Finset ι} (sub : L ⊆ F.D) (a : V) :
    IsPosRootIn α L a ↔ IsPosRootIn α F.D a ∧ a ∈ parSpan α L := by
  classical
  constructor
  · rintro ⟨⟨g,hg,i,hi,eq⟩,d,rep,nn⟩
    have sum : ∑ j ∈ F.D, (if j ∈ L then d j else 0) • α j = ∑ j ∈ L, d j • α j := by
      simp only [ite_smul,zero_smul,←Finset.sum_filter]
      have eq : F.D.filter (· ∈ L) = L := by ext j; exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
      rw [eq]
    refine ⟨⟨⟨g,word_mono sub hg,i,sub hi,eq⟩,fun j => if j ∈ L then d j else 0,rep.trans sum.symm,?_⟩,?_⟩
    · intro j _; by_cases h : j ∈ L <;> simp [h,nn]
    · rw [rep]
      exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  · rintro ⟨root,mem⟩
    obtain ⟨w,hw⟩ := pairing_vector F (fun _ => 1)
    let R := {b : V | IsPosRootIn α F.D b ∧ ∃ g, InW α (L : Set ι) g ∧ b = g a}
    have fin : R.Finite := (InvolutionCount.finite_positive_roots F.independent F.unit F.angle
      F.connected F.colours).subset (fun _ h => h.1)
    obtain ⟨b,⟨br,g,hg,eq⟩,least⟩ := Set.exists_min_image R (fun x => ⟪x,w⟫) fin
      ⟨a,root,1,word_one,rfl⟩
    have bm : b ∈ parSpan α L := eq ▸ preserves_parSpan hg mem
    obtain ⟨c,rep,nn⟩ := positive_rep_on_span F sub br bm
    have edge : ∃ i ∈ L, 0 < ⟪α i,b⟫ := by
      by_contra! bad
      have h : ⟪b,b⟫ ≤ 0 := calc
        _ = ⟪∑ i ∈ L, c i • α i,b⟫ := congrArg (fun z => ⟪z,b⟫) rep
        _ ≤ 0 := by
          rw [sum_inner]
          exact Finset.sum_nonpos (fun i hi => by rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos (nn i hi) (bad i hi))
      rw [real_inner_self_eq_norm_sq,posRoot_norm F.unit br] at h
      norm_num at h
    obtain ⟨i,hi,pos⟩ := edge
    have simple : b = α i := by
      by_contra other
      have si : InW α (L : Set ι) (sref (α i)) := ⟨[i],by simpa using hi,by simp⟩
      have hs := least (sref (α i) b) ⟨reflection_positive_unless_simple F br (sub hi) other,
        sref (α i) * g,word_mul si hg,by rw [Module.End.mul_apply,←eq]⟩
      change ⟪b,w⟫ ≤ ⟪b - (2*⟪α i,b⟫ / ⟪α i,α i⟫) • α i,w⟫ at hs
      rw [inner_sub_left,real_inner_smul_left,hw _ (sub hi)] at hs
      have unit : ⟪α i,α i⟫ = 1 := by simp [F.unit]
      rw [unit,div_one,mul_one] at hs
      linarith
    obtain ⟨k,hk,kg,_⟩ := word_inverse F.unit hg
    refine ⟨⟨k,hk,i,hi,?_⟩,positive_rep_on_span F sub root mem⟩
    rw [←simple,eq,←Module.End.mul_apply,kg,Module.End.one_apply]

omit [DecidableEq ι] in
theorem component_factor {L C : Finset ι} (comp : IsComp α (L : Set ι) (C : Set ι))
    {t : Module.End ℝ V} (ht : InW α (L : Set ι) t) :
    ∃ v, InW α (C : Set ι) v ∧ ∀ z ∈ parSpan α C, v z = t z := by
  classical
  obtain ⟨o,ho,hC⟩ := comp
  have perp (i) (hi : i ∈ L) (nout : i ∉ C) (z) (hz : z ∈ parSpan α C) : ⟪α i,z⟫ = 0 := by
    induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨j,hj,rfl⟩ := h
      rw [hC] at hj
      by_contra hn
      have ne : i ≠ j := fun e => nout (by change i ∈ (C : Set ι); rw [hC,e]; exact hj)
      exact nout (show i ∈ (C : Set ι) from hC ▸ ⟨hi,hj.2.tail ⟨hj.1,hi,
        ne.symm,by rwa [real_inner_comm]⟩⟩)
    | zero => simp
    | add _ _ _ _ h k => rw [inner_add_right,h,k,add_zero]
    | smul a x _ h => rw [real_inner_smul_right,h,mul_zero]
  obtain ⟨l,hl,rfl⟩ := ht
  induction l with
  | nil => exact ⟨1,word_one,fun z _ => rfl⟩
  | cons i l ih =>
    obtain ⟨v,hv,eq⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    by_cases hi : i ∈ C
    · exact ⟨sref (α i)*v,word_mul ⟨[i],by simpa using hi,by simp⟩ hv,
        fun z hz => congrArg (sref (α i)) (eq z hz)⟩
    · refine ⟨v,hv,?_⟩
      intro z hz
      change v z = sref (α i) ((l.map (fun j => sref (α j))).prod z)
      rw [←eq z hz]
      have mem : v z ∈ parSpan α C := by
        simpa only [sub_add_cancel] using (parSpan α C).add_mem (word_displacement hv z) hz
      change v z = v z - (2 * ⟪α i,v z⟫ / ⟪α i,α i⟫) • α i
      simp [perp i (hl i (List.mem_cons_self ..)) hi _ mem]

omit [DecidableEq ι] in
theorem root_mem_span {D : Finset ι} {a : V} (h : IsPosRootIn α D a) : a ∈ parSpan α D := by
  obtain ⟨c,e,_⟩ := h.2
  rw [e]
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)

theorem correction_root_mem_normal_span (F : DiagramData α) {y t : Module.End ℝ V}
    {L : Finset ι} (hn : IsNormalForm α F.D L y t) {a : V} (h : a ∈ correctionRoots α F.D t) :
    a ∈ parSpan α L := by
  let P := parSpan α L
  let : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (L.finite_toSet.image α)
  have sub : P ≤ parSpan α F.D := Submodule.span_mono (Set.image_mono hn.1)
  obtain ⟨p,hp,q,hq,eq⟩ := P.exists_add_mem_mem_orthogonal a
  have qm : q ∈ parSpan α F.D := by
    have d := (parSpan α F.D).sub_mem (root_mem_span h.1) (sub hp)
    rwa [eq,add_sub_cancel_left] at d
  have fix : t q = q := (hn.2.2.2 q).mpr (fun j hj =>
    (Submodule.mem_orthogonal _ _).mp hq _ (Submodule.subset_span ⟨j,hj,rfl⟩))
  have f : q ∈ fixedWithin α F.D t := ⟨qm,sub_eq_zero.mpr fix⟩
  have inner := h.2 q (Submodule.mem_sup_left f)
  rw [eq,inner_add_left,(Submodule.mem_orthogonal _ _).mp hq p hp,zero_add] at inner
  simpa [eq,inner_self_eq_zero.mp inner] using hp

theorem factors_preserve_correction_space (F : DiagramData α) {y t : Module.End ℝ V}
    {L C : Finset ι} (hn : IsNormalForm α F.D L y t) (hc : IsComp α (L : Set ι) (C : Set ι))
    {v : Module.End ℝ V} (hv : InW α (C : Set ι) v) (act : ∀ z ∈ parSpan α C, v z = t z)
    {a : V} (root : IsPosRootIn α C a) :
    a ∈ correctionRoots α F.D t ↔ a ∈ correctionRoots α C v := by
  let P := parSpan α C
  let : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (C.finite_toSet.image α)
  have sub := (comp_subset hc).trans hn.1
  have spans : P ≤ parSpan α F.D := Submodule.span_mono (Set.image_mono sub)
  have ap : a ∈ P := root_mem_span root
  have re := (positive_root_restriction F sub a).mp root
  constructor
  · intro h
    refine ⟨root,fun z hz => h.2 z ?_⟩
    apply (show fixedWithin α C v ⊔ fixedWithin α C (-v) ≤ fixedWithin α F.D t ⊔ fixedWithin α F.D (-t) from ?_) hz
    refine sup_le_sup (fun x hx => ⟨spans hx.1,?_⟩) (fun x hx => ?_)
    · exact sub_eq_zero.mpr ((act x hx.1).symm.trans (sub_eq_zero.mp hx.2))
    · obtain ⟨m,e⟩ := (negFixed_iff _ _ _).mp hx
      exact (negFixed_iff _ _ _).mpr ⟨spans m,(act x m).symm.trans e⟩
  · intro h
    have pair (x z : V) : ⟪t x,t z⟫ = ⟪x,z⟫ :=
      (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) t).mp (word_norm F.unit hn.2.2.1) x z
    have orth {q} (hq : q ∈ Pᗮ) : t q ∈ Pᗮ := by
      obtain ⟨k,hk,_,vk⟩ := word_inverse F.unit hv
      apply (Submodule.mem_orthogonal _ _).mpr
      intro x hx
      have km := preserves_parSpan hk hx
      have id : t (k x) = x := (act (k x) km).symm.trans (congrArg (fun m : Module.End ℝ V => m x) vk)
      exact (id ▸ pair (k x) q).trans ((Submodule.mem_orthogonal _ _).mp hq _ km)
    have pieces (z) (p q : V) (hp : p ∈ P) (hq : q ∈ Pᗮ) (eq : p+q=z) (e : ℝ)
        (ev : t z = e • z) : v p = e • p := by
      have diff : t p - e • p = e • q - t q := by
        rw [←eq,map_add,smul_add] at ev
        rw [sub_eq_sub_iff_add_eq_add]
        simpa [add_comm (e • q) (e • p)] using ev
      have cp : t p - e • p ∈ P := (act p hp) ▸ P.sub_mem (preserves_parSpan hv hp) (P.smul_mem _ hp)
      have cq : t p - e • p ∈ Pᗮ := diff.symm ▸ (Pᗮ).sub_mem ((Pᗮ).smul_mem _ hq) (orth hq)
      exact (act p hp).trans (sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp cq _ cp)))
    refine ⟨re.1,?_⟩
    rintro z hz
    obtain ⟨z₁,h₁,z₂,h₂,rfl⟩ := Submodule.mem_sup.mp hz
    rw [inner_add_right]
    obtain ⟨p,hp,q,hq,e⟩ := P.exists_add_mem_mem_orthogonal z₁
    obtain ⟨p',hp',q',hq',e'⟩ := P.exists_add_mem_mem_orthogonal z₂
    have pos := pieces z₁ p q hp hq e.symm 1 (by simpa using sub_eq_zero.mp h₁.2)
    have neg := pieces z₂ p' q' hp' hq' e'.symm (-1) (by simpa using ((negFixed_iff _ _ _).mp h₂).2)
    have fp : p ∈ fixedWithin α C v := ⟨hp,sub_eq_zero.mpr (by simpa using pos)⟩
    have fm := (negFixed_iff (α := α) C v p').mpr ⟨hp',by simpa using neg⟩
    rw [e,e',inner_add_right,inner_add_right,h.2 _ (Submodule.mem_sup_left fp),
      h.2 _ (Submodule.mem_sup_right fm),(Submodule.mem_orthogonal _ _).mp hq a ap,
      (Submodule.mem_orthogonal _ _).mp hq' a ap,zero_add,zero_add]

theorem correctionRoots_normal_components (F : DiagramData α) {y t : Module.End ℝ V}
    {L : Finset ι} (hn : IsNormalForm α F.D L y t)
    (comps : Finset (Finset ι)) (v : Finset ι → Module.End ℝ V)
    (hc : ∀ C, C ∈ comps ↔ IsComp α (L : Set ι) (C : Set ι))
    (hv : ∀ C ∈ comps, InW α (C : Set ι) (v C) ∧ ∀ z ∈ parSpan α C, v C z = t z) (a : V) :
    a ∈ correctionRoots α F.D t ↔ ∃ C ∈ comps, a ∈ correctionRoots α C (v C) := by
  classical
  constructor
  · intro h
    have root := (positive_root_restriction F hn.1 a).mpr ⟨h.1,correction_root_mem_normal_span F hn h⟩
    obtain ⟨g,hg,i,hi,eq⟩ := root.1
    let C := L.filter fun j => Relation.ReflTransGen (AdjIn α (L : Set ι)) i j
    have cc : IsComp α (L : Set ι) (C : Set ι) := ⟨i,hi,Set.ext fun _ => Finset.mem_filter⟩
    have inC : i ∈ C := Finset.mem_filter.mpr ⟨hi,.refl⟩
    have elem := (hc C).mpr cc
    obtain ⟨u,hu,act⟩ := component_factor cc hg
    have simpMem : α i ∈ parSpan α C := Submodule.subset_span ⟨i,inC,rfl⟩
    have am : a ∈ parSpan α C := by rw [eq,←act _ simpMem]; exact preserves_parSpan hu simpMem
    have localRoot := (positive_root_restriction F ((comp_subset cc).trans hn.1) a).mpr ⟨h.1,am⟩
    exact ⟨C,elem,(factors_preserve_correction_space F hn cc (hv C elem).1 (hv C elem).2 localRoot).mp h⟩
  · rintro ⟨C,elem,ha⟩
    exact (factors_preserve_correction_space F hn ((hc _).mp elem) (hv C elem).1 (hv C elem).2 ha.1).mpr ha

theorem component_spans_orthogonal {L C E : Finset ι}
    (hc : IsComp α (L : Set ι) (C : Set ι)) (he : IsComp α (L : Set ι) (E : Set ι))
    (ne : C ≠ E) : parSpan α E ≤ (parSpan α C)ᗮ := by
  have dis := Finset.disjoint_left.mp (normal_components_disjoint hc he ne)
  have cross (i) (hi : i ∈ C) (j) (hj : j ∈ E) : ⟪α i,α j⟫ = 0 := by
    by_contra hz
    have ij : i ≠ j := fun e => dis (e ▸ hi) hj
    obtain ⟨x,hx,eq⟩ := hc
    change i ∈ (C : Set ι) at hi
    have hm := eq ▸ hi
    have inL := comp_subset he hj
    have mem : j ∈ (C : Set ι) := by
      rw [eq]
      exact ⟨inL,hm.2.tail ⟨hm.1,inL,ij,hz⟩⟩
    exact dis mem hj
  apply Submodule.span_le.mpr
  rintro z ⟨j,hj,rfl⟩
  apply (Submodule.mem_orthogonal _ _).mpr
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨i,hi,rfl⟩ := h; exact cross i hi j hj
  | zero => simp
  | add x z _ _ h k => rw [inner_add_left,h,k,add_zero]
  | smul c x _ h => rw [real_inner_smul_left,h,mul_zero]

theorem simpleRays_of_orthogonal_union {κ : Type} (P : κ → Submodule ℝ V)
    [∀ i, FiniteDimensional ℝ (P i)] (R : Set V) (T : κ → Set V)
    (un : ∀ a, a ∈ R ↔ ∃ i, a ∈ T i) (mem : ∀ i, T i ⊆ P i)
    (orth : ∀ i j, i ≠ j → P j ≤ (P i)ᗮ) (a : V) :
    a ∈ simpleRays R ↔ ∃ i, a ∈ simpleRays (T i) := by
  classical
  have incl (i) : T i ⊆ R := fun b hb => (un b).mpr ⟨i,hb⟩
  constructor
  · intro ra
    obtain ⟨i,hi⟩ := (un a).mp ra.1
    exact ⟨i,hi,fun bad => ra.2 (Submodule.span_mono (Set.sdiff_subset_sdiff_left (incl i)) bad)⟩
  · rintro ⟨i,ra⟩
    refine ⟨incl i ra.1,?_⟩
    let M := Submodule.span NNReal (T i \ {a})
    have project {x} (hx : x ∈ Submodule.span NNReal (R \ {a})) : (P i).starProjection x ∈ M := by
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j,hj⟩ := (un z).mp hz.1
        by_cases eq : i = j
        · subst j
          rw [Submodule.starProjection_eq_self_iff.mpr (mem i hj)]
          exact Submodule.subset_span ⟨hj,hz.2⟩
        · rw [((P i).starProjection_apply_eq_zero_iff).mpr (orth i j eq (mem j hj))]
          exact M.zero_mem
      | zero => simp [M]
      | add x z _ _ h k => rw [map_add]; exact M.add_mem h k
      | smul c x _ h =>
        change (P i).starProjection ((c:ℝ) • x) ∈ M
        rw [map_smul]
        exact M.smul_mem c h
    intro bad
    have m := project bad
    rw [Submodule.starProjection_eq_self_iff.mpr (mem i ra.1)] at m
    exact ra.2 m

theorem simpleRays_normal_components (F : DiagramData α) {y t : Module.End ℝ V}
    {L : Finset ι} (hn : IsNormalForm α F.D L y t)
    (comps : Finset (Finset ι)) (v : Finset ι → Module.End ℝ V)
    (hc : ∀ C, C ∈ comps ↔ IsComp α (L : Set ι) (C : Set ι))
    (hv : ∀ C ∈ comps, InW α (C : Set ι) (v C) ∧ ∀ z ∈ parSpan α C, v C z = t z) (a : V) :
    a ∈ simpleRays (correctionRoots α F.D t) ↔ ∃ i : comps, a ∈ simpleRays (correctionRoots α i.val (v i.val)) := by
  let P (i : comps) := parSpan α i.val
  let (i : comps) : FiniteDimensional ℝ (P i) := FiniteDimensional.span_of_finite ℝ (i.val.finite_toSet.image α)
  apply simpleRays_of_orthogonal_union P
  · intro b
    constructor
    · intro h
      obtain ⟨C,hC,root⟩ := (correctionRoots_normal_components F hn comps v hc hv b).mp h
      exact ⟨⟨C,hC⟩,root⟩
    · rintro ⟨i,hi⟩
      exact (correctionRoots_normal_components F hn comps v hc hv b).mpr ⟨i.val,i.2,hi⟩
  · exact fun i z hz => root_mem_span hz.1
  · exact fun i j ne => component_spans_orthogonal ((hc i.val).mp i.2) ((hc j.val).mp j.2)
      (fun eq => ne (Subtype.ext eq))

theorem components_of_separated_union {κ η : Type} (β : η → V) (R : Set η) (T : κ → Set η)
    (cover : ∀ x, x ∈ R ↔ ∃ i, x ∈ T i)
    (closed : ∀ i, ∀ x ∈ T i, ∀ z ∈ R, (diagram β).Adj x z → z ∈ T i) (A : Set η) :
    IsComp β R A ↔ ∃ i, IsComp β (T i) A := by
  have out (i) {x z} (h : Relation.ReflTransGen (AdjIn β (T i)) x z) :
      Relation.ReflTransGen (AdjIn β R) x z :=
    map_reach id (fun w hw => (cover w).mpr ⟨i,hw⟩) (fun _ _ _ _ e => e) h
  have stay (i) {x z} (hx : x ∈ T i) (h : Relation.ReflTransGen (AdjIn β R) x z) :
      z ∈ T i ∧ Relation.ReflTransGen (AdjIn β (T i)) x z := by
    induction h with
    | refl => exact ⟨hx,.refl⟩
    | tail _ e ih =>
      have mem := closed i _ ih.1 _ e.2.1 e.2.2
      exact ⟨mem,ih.2.tail ⟨ih.1,mem,e.2.2⟩⟩
  have eq (i) (x) (hx : x ∈ T i) :
      {z | z ∈ R ∧ Relation.ReflTransGen (AdjIn β R) x z} =
        {z | z ∈ T i ∧ Relation.ReflTransGen (AdjIn β (T i)) x z} :=
    Set.ext fun z => ⟨fun h => stay i hx h.2,fun h => ⟨(cover z).mpr ⟨i,h.1⟩,out i h.2⟩⟩
  constructor
  · rintro ⟨x,hx,desc⟩
    obtain ⟨i,mem⟩ := (cover x).mp hx
    exact ⟨i,x,mem,desc.trans (eq i x mem)⟩
  · rintro ⟨i,x,hx,desc⟩
    exact ⟨x,(cover x).mpr ⟨i,hx⟩,desc.trans (eq i x hx).symm⟩

open Classical in
def hasCorrectionBranch (R : Set V) (y : Module.End ℝ V) : Prop :=
  ∃ (C : Finset V) (b : V), IsComp (id : V → V) (simpleRays R) C ∧
    b ∈ branchNodes (id : V → V) C ∧
    (∀ A : Finset V, IsComp (id : V → V) (C.erase b : Finset V) A →
      IsPathDiagram (id : V → V) A ∧ Odd A.card) ∧
    ∃ w, InW (id : V → V) (C : Set V) w ∧ ∀ z ∈ Submodule.span ℝ (C : Set V), y z = w z

theorem branch_test_normal_components (F : DiagramData α) {y t : Module.End ℝ V}
    {L : Finset ι} (hn : IsNormalForm α F.D L y t)
    (comps : Finset (Finset ι)) (v : Finset ι → Module.End ℝ V)
    (hc : ∀ C, C ∈ comps ↔ IsComp α (L : Set ι) (C : Set ι))
    (hv : ∀ C ∈ comps, InW α (C : Set ι) (v C) ∧ ∀ z ∈ parSpan α C, v C z = t z) :
    hasCorrectionBranch (correctionRoots α F.D t) t ↔
      ∃ i : comps, hasCorrectionBranch (correctionRoots α i.val (v i.val)) (v i.val) := by
  let T (i : comps) := simpleRays (correctionRoots α i.val (v i.val))
  let R := simpleRays (correctionRoots α F.D t)
  have cover (x) : x ∈ R ↔ ∃ i, x ∈ T i := simpleRays_normal_components F hn comps v hc hv x
  have eq (A : Finset V) := components_of_separated_union id R T cover (by
    intro i x hx z hz edge
    obtain ⟨j,m⟩ := (cover z).mp hz
    by_cases eq : i = j
    · exact eq ▸ m
    · have orth := component_spans_orthogonal ((hc i.val).mp i.2) ((hc j.val).mp j.2)
          (fun e => eq (Subtype.ext e)) (root_mem_span m.1.1)
      exact (edge.2 ((Submodule.mem_orthogonal _ _).mp orth x (root_mem_span hx.1.1))).elim) (A : Set V)
  have sub {A : Finset V} {i : comps} (c : IsComp id (T i) A) :
      Submodule.span ℝ (A : Set V) ≤ parSpan α i.val := by
    apply Submodule.span_le.mpr
    obtain ⟨w,_,desc⟩ := c
    intro x hx
    rw [desc] at hx
    exact root_mem_span hx.1.1.1
  constructor
  · rintro ⟨A,b,c,branch,arms,w,hw,act⟩
    obtain ⟨i,ci⟩ := (eq A).mp c
    exact ⟨i,A,b,ci,branch,arms,w,hw,fun z hz => ((hv _ i.2).2 z (sub ci hz)).trans (act z hz)⟩
  · rintro ⟨i,A,b,ci,branch,arms,w,hw,act⟩
    exact ⟨A,b,(eq A).mpr ⟨i,ci⟩,branch,arms,w,hw,
      fun z hz => ((hv _ i.2).2 z (sub ci hz)).symm.trans (act z hz)⟩

theorem group_finite (F : DiagramData α) : {g | InW α (F.D : Set ι) g}.Finite := by
  classical
  let W := {g | InW α (F.D : Set ι) g}
  let P := parSpan α F.D
  let : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (F.D.finite_toSet.image α)
  let R := {a | IsPosRootIn α F.D a}
  have fin : R.Finite := InvolutionCount.finite_positive_roots F.independent F.unit F.angle F.connected F.colours
  let A := R ∪ (Neg.neg '' R)
  have fa : A.Finite := fin.union (fin.image _)
  let : Finite A := fa
  have signed (g : W) (i : F.D) : g.val (α i) ∈ A := by
    rcases signed_root F g.2 i.2 with h|h
    · exact Or.inl h
    · exact Or.inr ⟨_,h,neg_neg _⟩
  let f (g : W) (i : F.D) : A := ⟨_,signed g i⟩
  have inj : Function.Injective f := by
    intro g h eq
    apply Subtype.ext
    ext x
    obtain ⟨a,ha,b,hb,rfl⟩ := P.exists_add_mem_mem_orthogonal x
    have same : g.val a = h.val a := by
      induction ha using Submodule.span_induction with
      | mem a hm =>
        obtain ⟨i,hi,rfl⟩ := hm
        exact congrArg Subtype.val (congrFun eq (⟨i,hi⟩ : F.D))
      | zero => simp
      | add _ _ _ _ e d => simp [e,d]
      | smul _ _ _ e => simp [e]
    have perp : ∀ i ∈ (F.D : Set ι), ⟪α i,b⟫ = 0 := fun i hi =>
      (Submodule.mem_orthogonal _ _).mp hb _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    rw [map_add,map_add,same,parabolic_fixes_perpendicular g.2 perp,parabolic_fixes_perpendicular h.2 perp]
  exact Finite.of_injective f inj

theorem regular_in_subspace (F : DiagramData α) (H : Submodule ℝ V) :
    ∃ u ∈ H, ∀ a, IsPosRootIn α F.D a → (⟪a,u⟫ = 0 ↔ ∀ z ∈ H, ⟪a,z⟫ = 0) := by
  classical
  have choose (S : Finset V) : ∃ u ∈ H, ∀ a ∈ S, ⟪a,u⟫ = 0 → ∀ z ∈ H, ⟪a,z⟫ = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,H.zero_mem,by simp⟩
    | @insert a S _ ih =>
      obtain ⟨u,hu,good⟩ := ih
      by_cases orth : ∀ z ∈ H, ⟪a,z⟫ = 0
      · exact ⟨u,hu,fun b hb => (Finset.mem_insert.mp hb).elim (fun e _ => e ▸ orth) (good b)⟩
      push_neg at orth
      obtain ⟨v,hv,av⟩ := orth
      let bad := (insert a S).image (fun b => -⟪b,u⟫ / ⟪b,v⟫)
      obtain ⟨c,hc⟩ := (bad.finite_toSet).exists_notMem
      refine ⟨u+c • v,H.add_mem hu (H.smul_mem _ hv),?_⟩
      intro b hb e
      rw [inner_add_right,real_inner_smul_right] at e
      have zero : ⟪b,v⟫ = 0 := by
        by_contra nn
        apply hc
        refine Finset.mem_image.mpr ⟨b,hb,?_⟩
        apply (div_eq_iff nn).mpr
        linarith
      have bu : ⟪b,u⟫=0 := by simpa [zero] using e
      rcases Finset.mem_insert.mp hb with rfl|m
      · exact (av zero).elim
      · exact good b m bu
  let R := {a | IsPosRootIn α F.D a}
  have fin : R.Finite := InvolutionCount.finite_positive_roots F.independent F.unit F.angle F.connected F.colours
  obtain ⟨u,hu,h⟩ := choose fin.toFinset
  exact ⟨u,hu,fun a ha => ⟨h a (fin.mem_toFinset.mpr ha),fun all => all u hu⟩⟩

theorem dominant_pair (F : DiagramData α) (u d : V) :
    ∃ g, InW α (F.D : Set ι) g ∧ (∀ i ∈ F.D, 0 ≤ ⟪α i,g u⟫) ∧
      ∀ i ∈ F.D, ⟪α i,g u⟫ = 0 → 0 ≤ ⟪α i,g d⟫ := by
  classical
  let W := {g | InW α (F.D : Set ι) g}
  have fin : W.Finite := group_finite F
  obtain ⟨ρ,pair⟩ := pairing_vector F (fun _ => 1)
  obtain ⟨p,hp,best⟩ := Set.exists_max_image W (fun g => ⟪g u,ρ⟫) fin ⟨1,word_one⟩
  let T := {g ∈ W | ⟪g u,ρ⟫ = ⟪p u,ρ⟫}
  obtain ⟨g,hg,second⟩ := Set.exists_max_image T (fun g => ⟪g d,ρ⟫) (fin.subset fun _ h => h.1) ⟨p,hp,rfl⟩
  have move (i) (hi : i ∈ F.D) : sref (α i)*g ∈ W :=
    word_mul ⟨[i],by simpa using hi,by simp⟩ hg.1
  have score (i) (hi : i ∈ F.D) (x : V) :
      ⟪(sref (α i)*g) x,ρ⟫ = ⟪g x,ρ⟫ - 2*⟪α i,g x⟫ := by
    change ⟪g x - _ • α i,ρ⟫ = _
    rw [inner_sub_left,real_inner_smul_left,pair _ hi,show ⟪α i,α i⟫=1 by simp [F.unit],div_one,mul_one]
  refine ⟨g,hg.1,?_,?_⟩
  · intro i hi
    have h := best _ (move i hi)
    change ⟪(sref (α i)*g) u,ρ⟫ ≤ ⟪p u,ρ⟫ at h
    rw [score _ hi,←hg.2] at h
    linarith
  · intro i hi zero
    have m : sref (α i)*g ∈ T := ⟨move i hi,by rw [score _ hi,zero,mul_zero,sub_zero,hg.2]⟩
    have h := second _ m
    change ⟪(sref (α i)*g) d,ρ⟫ ≤ ⟪g d,ρ⟫ at h
    rw [score _ hi] at h
    linarith

theorem signed_image (F : DiagramData α) {g : Module.End ℝ V}
    (hg : InW α (F.D : Set ι) g) {a : V} (ha : IsPosRootIn α F.D a) :
    IsPosRootIn α F.D (g a) ∨ IsPosRootIn α F.D (-g a) := by
  obtain ⟨v,hv,i,hi,rfl⟩ := ha.1
  exact signed_root F (word_mul hg hv) hi

theorem standard_positive_slice_with_point (F : DiagramData α) (H : Submodule ℝ V) :
    ∃ (M : Finset ι) (g k : Module.End ℝ V), M ⊆ F.D ∧ InW α (F.D : Set ι) g ∧
      InW α (F.D : Set ι) k ∧ k*g=1 ∧ g*k=1 ∧ ∃ u ∈ H,
      (∀ i ∈ F.D, 0 ≤ ⟪α i,g u⟫) ∧ M = (F.D.filter fun i => ⟪α i,g u⟫=0) ∧
      g '' {a : V | IsPosRootIn α F.D a ∧ ∀ z ∈ H, ⟪a,z⟫=0} = {b | IsPosRootIn α M b} := by
  classical
  obtain ⟨u,hu,regular⟩ := regular_in_subspace F H
  obtain ⟨d,height⟩ := positive_root_halfspace F
  obtain ⟨g,hg,dom,secondary⟩ := dominant_pair F u d
  obtain ⟨k,hk,kg,gk⟩ := word_inverse F.unit hg
  let M := F.D.filter fun i => ⟪α i,g u⟫=0
  have sub : M ⊆ F.D := Finset.filter_subset _ _
  have pair (x z) : ⟪g x,g z⟫ = ⟪x,z⟫ :=
    (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) g).mp (word_norm F.unit hg) x z
  have back (b z) : ⟪k b,z⟫ = ⟪b,g z⟫ := by
    have e : g (k b) = b := congrArg (fun f : Module.End ℝ V => f b) gk
    rw [←pair (k b) z,e]
  have wall {b} (br : IsPosRootIn α F.D b) (zero : ⟪b,g u⟫=0) : IsPosRootIn α M b := by
    apply (positive_root_restriction F sub b).mpr
    refine ⟨br,?_⟩
    obtain ⟨c,rep,nn⟩ := br.2
    rw [rep,sum_inner] at zero
    simp only [real_inner_smul_left] at zero
    have off (i) (hi : i ∈ F.D) (outside : i ∉ M) : c i • α i = 0 := by
      have nonzero : ⟪α i,g u⟫ ≠ 0 := fun e => outside (Finset.mem_filter.mpr ⟨hi,e⟩)
      have all (j) (hj : j ∈ F.D) := mul_nonneg (nn j hj) (dom j hj)
      rw [(mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg all).mp zero i hi)).resolve_right nonzero,zero_smul]
    rw [rep,←Finset.sum_subset sub off]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
  have localPair {b} (br : IsPosRootIn α M b) : ⟪b,g u⟫=0 ∧ 0 < ⟪b,g d⟫ := by
    obtain ⟨c,rep,nn⟩ := br.2
    constructor
    · rw [rep,sum_inner]
      exact Finset.sum_eq_zero fun j hj => by
        rw [real_inner_smul_left,(Finset.mem_filter.mp hj).2,mul_zero]
    · have n : 0 ≤ ⟪b,g d⟫ := by
        rw [rep,sum_inner]
        exact Finset.sum_nonneg fun i hi => by
          rw [real_inner_smul_left]
          exact mul_nonneg (nn i hi) (secondary i (sub hi) (Finset.mem_filter.mp hi).2)
      apply lt_of_le_of_ne n
      intro eq
      have zero := (back b d).trans eq.symm
      rcases signed_image F hk ((positive_root_restriction F sub b).mp br).1 with h|h
      · exact (height _ h).ne' zero
      · have pos := height _ h; rw [inner_neg_left,zero,neg_zero] at pos; exact pos.false
  refine ⟨M,g,k,sub,hg,hk,kg,gk,u,hu,dom,rfl,?_⟩
  ext b
  constructor
  · rintro ⟨a,⟨ha,orth⟩,rfl⟩
    have zero := (pair a u).trans (orth u hu)
    rcases signed_image F hg ha with br|br
    · exact wall br zero
    · have h := (localPair (wall br (by rw [inner_neg_left,zero,neg_zero]))).2
      rw [inner_neg_left,pair] at h
      linarith [height a ha]
  · intro br
    obtain ⟨zero,pos⟩ := localPair br
    have root : IsPosRootIn α F.D (k b) := by
      apply (signed_image F hk ((positive_root_restriction F sub b).mp br).1).resolve_right
      intro bad
      have h := height _ bad
      rw [inner_neg_left,back] at h
      linarith
    exact ⟨k b,⟨root,(regular _ root).mp ((back b u).trans zero)⟩,
      congrArg (fun f : Module.End ℝ V => f b) gk⟩

theorem standard_positive_slice (F : DiagramData α) (H : Submodule ℝ V) :
    ∃ (M : Finset ι) (g k : Module.End ℝ V), M ⊆ F.D ∧ InW α (F.D : Set ι) g ∧
      InW α (F.D : Set ι) k ∧ k*g=1 ∧ g*k=1 ∧
      g '' {a : V | IsPosRootIn α F.D a ∧ ∀ z ∈ H, ⟪a,z⟫=0} = {b | IsPosRootIn α M b} := by
  obtain ⟨M,g,k,sub,hg,hk,kg,gk,_,_,_,_,eq⟩ := standard_positive_slice_with_point F H
  exact ⟨M,g,k,sub,hg,hk,kg,gk,eq⟩

theorem map_simple_ray {R T : Set V} {g k : Module.End ℝ V}
    (kg : k*g=1) (eq : g '' R=T) {a : V} (ra : a ∈ simpleRays R) :
    g a ∈ simpleRays T := by
  have back (x) : k (g x) = x := congrArg (fun f : Module.End ℝ V => f x) kg
  refine ⟨eq ▸ ⟨a,ra.1,rfl⟩,?_⟩
  intro bad
  let P := Submodule.span NNReal (R \ {a})
  have f {z} (hz : z ∈ Submodule.span NNReal (T \ {g a})) : k z ∈ P := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z,hz,rfl⟩ := (show x ∈ g '' R from eq.symm ▸ hx.1)
      rw [back]
      exact Submodule.subset_span ⟨hz,fun e => hx.2 (congrArg g e)⟩
    | zero => simp [P]
    | add x z _ _ h j => rw [map_add]; exact P.add_mem h j
    | smul c x _ h => change k ((c:ℝ) • x) ∈ P; rw [map_smul]; exact P.smul_mem c h
  have hx := f bad
  rw [back] at hx
  exact ra.2 hx

theorem extreme_parabolic_simple {M : Finset ι} {a : V}
    (ra : a ∈ simpleRays {x | IsPosRootIn α M x}) : a ∈ α '' (M : Set ι) := by
  classical
  by_contra h
  apply ra.2
  let P := Submodule.span NNReal ({x | IsPosRootIn α M x} \ {a})
  obtain ⟨c,rep,nn⟩ := ra.1.2
  change a ∈ P
  rw [rep]
  apply P.sum_mem
  intro i hi
  exact P.smul_mem (⟨_,nn i hi⟩ : NNReal) (Submodule.subset_span ⟨simple_positive _ i hi,fun e => h ⟨i,hi,e⟩⟩)

theorem correction_branch_location (F : DiagramData α) (y : Module.End ℝ V)
    (h : hasCorrectionBranch (correctionRoots α F.D y) y) : (branchNodes α F.D).Nonempty := by
  classical
  obtain ⟨M,g,k,sub,hg,_,kg,_,eq⟩ := standard_positive_slice F (fixedWithin α F.D y ⊔ fixedWithin α F.D (-y))
  change g '' correctionRoots α F.D y = {b | IsPosRootIn α M b} at eq
  obtain ⟨C,b,⟨o,ho,desc⟩,branch,_⟩ := h
  have simple (z) (hz : z ∈ C) : g z ∈ α '' (M : Set ι) := by
    change z ∈ (C : Set V) at hz
    rw [desc] at hz
    exact extreme_parabolic_simple (map_simple_ray kg eq hz.1)
  have bm := (Finset.mem_filter.mp branch).1
  obtain ⟨i,hi,ib⟩ := simple b bm
  let N := neighborsIn (id : V → V) C b
  have degree : N.card = 3 := (Finset.mem_filter.mp branch).2
  have inj : Function.Injective g := fun a d e => by
    have left (z) : k (g z) = z := congrArg (fun f : Module.End ℝ V => f z) kg
    simpa only [left] using congrArg k e
  have inc : N.image g ⊆ (neighborsIn α F.D i).image α := by
    intro z m
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨xc,adj⟩ := Finset.mem_filter.mp hx
    obtain ⟨j,hj,jx⟩ := simple x xc
    have ip := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) g).mp (word_norm F.unit hg) b x
    refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨sub hj,?_,?_⟩,jx⟩
    · intro e
      exact adj.1 (inj (ib.symm.trans ((congrArg α e).trans jx)))
    · rw [ib,jx,ip]
      exact adj.2
  have deg := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ F.independent.injective,degree] at deg
  exact ⟨i,Finset.mem_filter.mpr ⟨sub hi,le_antisymm ((finite_diagram_tree F).2.1 i (sub hi)) deg⟩⟩

open Classical in
theorem correction_as_test (F : DiagramData α) (y : Module.End ℝ V) :
    correction F y = if hasCorrectionBranch (correctionRoots α F.D y) y then
      (if (F.J ∩ branchNodes α F.D).Nonempty then -2 else 2) else 0 := by
  classical
  unfold correction hasCorrectionBranch
  rfl

open Classical in
theorem correction_split_at_representative (F : DiagramData α) {y t : Module.End ℝ V}
    {L : Finset ι} (hn : IsNormalForm α F.D L y t)
    (comps : Finset (Finset ι)) (v : Finset ι → Module.End ℝ V)
    (hc : ∀ C, C ∈ comps ↔ IsComp α (L : Set ι) (C : Set ι))
    (hv : ∀ C ∈ comps, InW α (C : Set ι) (v C) ∧ ∀ z ∈ parSpan α C, v C z = t z) :
    correction F t = ∑ i : comps, correction (componentDiagram F hn.1 ((hc _).mp i.2)) (v i.val) := by
  classical
  let G (i : comps) := componentDiagram F hn.1 ((hc _).mp i.2)
  let test (i : comps) := hasCorrectionBranch (correctionRoots α i.val (v i.val)) (v i.val)
  have sub (i : comps) : i.val ⊆ F.D := (comp_subset ((hc _).mp i.2)).trans hn.1
  obtain ⟨_,bound,uniq⟩ := finite_diagram_tree F
  have lift (i : comps) {b} (m : b ∈ branchNodes α i.val) : b ∈ branchNodes α F.D := by
    obtain ⟨hb,eq⟩ := Finset.mem_filter.mp m
    have inc : neighborsIn α i.val b ⊆ neighborsIn α F.D b := Finset.filter_subset_filter _ (sub i)
    have lb := Finset.card_le_card inc
    change (neighborsIn α i.val b).card = 3 at eq
    exact Finset.mem_filter.mpr ⟨sub i hb,le_antisymm (bound b (sub i hb)) (eq ▸ lb)⟩
  have unique {a b} (a₁ : a ∈ branchNodes α F.D) (b₁ : b ∈ branchNodes α F.D) : a = b := by
    obtain ⟨ma,da⟩ := Finset.mem_filter.mp a₁
    obtain ⟨mb,db⟩ := Finset.mem_filter.mp b₁
    exact uniq a ma b mb da db
  have localBranch (i : comps) (h : test i) : (branchNodes α i.val).Nonempty :=
    correction_branch_location (G i) (v i.val) h
  have all := branch_test_normal_components F hn comps v hc hv
  rw [correction_as_test]
  by_cases existsBranch : ∃ i : comps, test i
  · obtain ⟨i,hi⟩ := existsBranch
    rw [if_pos (all.mpr ⟨i,hi⟩)]
    obtain ⟨b,hb⟩ := localBranch i hi
    have top := lift i hb
    have colour : ((G i).J ∩ branchNodes α (G i).D).Nonempty ↔ (F.J ∩ branchNodes α F.D).Nonempty := by
      constructor
      · rintro ⟨a,m⟩
        obtain ⟨j,branch⟩ := Finset.mem_inter.mp m
        exact ⟨a,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp j).1,lift i branch⟩⟩
      · rintro ⟨a,m⟩
        obtain ⟨j,branch⟩ := Finset.mem_inter.mp m
        have ab := unique branch top
        exact ⟨b,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ab ▸ j,(Finset.mem_filter.mp hb).1⟩,hb⟩⟩
    rw [Finset.sum_eq_single i]
    · change _ = correction (G i) (v i.val)
      change hasCorrectionBranch (correctionRoots α (G i).D (v i.val)) (v i.val) at hi
      rw [correction_as_test,if_pos hi]
      by_cases m : (F.J ∩ branchNodes α F.D).Nonempty
      · rw [if_pos m,if_pos (colour.mpr m)]
      · rw [if_neg m,if_neg (fun h => m (colour.mp h))]
    · intro j _ ne
      change correction (G j) (v j.val) = 0
      rw [correction_as_test]
      apply if_neg
      intro testJ
      obtain ⟨a,ha⟩ := localBranch j testJ
      have ab := unique (lift j ha) top
      exact Finset.disjoint_left.mp
        (normal_components_disjoint ((hc _).mp j.2) ((hc _).mp i.2) (fun e => ne (Subtype.ext e)))
        ((Finset.mem_filter.mp ha).1) (ab ▸ (Finset.mem_filter.mp hb).1)
    · simp
  · rw [if_neg (fun h => existsBranch (all.mp h))]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [correction_as_test]
    exact if_neg (fun hi => existsBranch ⟨i,hi⟩)

theorem transport_reflection_word {S : Set V} {w s : Module.End ℝ V}
    (hw : InW id S w) (pair : ∀ a z, ⟪s a,s z⟫ = ⟪a,z⟫) :
    ∃ u, InW id (s '' S) u ∧ ∀ z, u (s z) = s (w z) := by
  obtain ⟨l,hl,rfl⟩ := hw
  refine ⟨_,⟨l.map s,?_,rfl⟩,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact ⟨a,hl a ha,rfl⟩
  · induction l with
    | nil => intro z; rfl
    | cons a l ih =>
      intro z
      simp only [List.map_cons,List.prod_cons,Module.End.mul_apply,id_eq]
      have ih' := ih (fun j m => hl j (List.mem_cons_of_mem _ m)) z
      simp only [id_eq] at ih'
      rw [ih']
      change s _ - (2 * ⟪s a,s _⟫ / ⟪s a,s a⟫) • s a = s (_ - _ • a)
      rw [pair,pair,map_sub,map_smul]

theorem branch_test_image {R T : Set V} {y t s : Module.End ℝ V}
    (sq : s*s=1) (pair : ∀ a z, ⟪s a,s z⟫ = ⟪a,z⟫)
    (eq : s '' R=T) (comm : t*s=s*y) :
    hasCorrectionBranch R y → hasCorrectionBranch T t := by
  classical
  have inv (z) : s (s z) = z := congrArg (fun f : Module.End ℝ V => f z) sq
  have adj (a z : V) : (diagram id).Adj (s a) (s z) ↔ (diagram id).Adj a z := by
    change (_ ≠ _ ∧ ⟪s a,s z⟫ ≠ 0) ↔ (_ ≠ _ ∧ ⟪a,z⟫ ≠ 0)
    simp only [(Function.LeftInverse.injective inv).ne_iff,pair]
  have back : s '' T = R := by rw [←eq,Set.image_image]; simpa only [inv,Set.image_id']
  have rays : s '' simpleRays R = simpleRays T := by
    ext x
    constructor
    · rintro ⟨a,h,rfl⟩; exact map_simple_ray sq eq h
    · intro h; exact ⟨s x,map_simple_ray sq back h,inv x⟩
  rintro ⟨C,b,hC,hb,arms,w,hw,act⟩
  let A := C.image s
  have comp : IsComp id (simpleRays T) (A : Set V) := by
    rw [←rays,show (A : Set V)=s '' (C : Set V) from Finset.coe_image]
    exact (image_comp_iff s s inv adj).mpr hC
  obtain ⟨b',hb',arms'⟩ := (image_oddBranch_iff s s inv adj C).mpr ⟨b,hb,arms⟩
  obtain ⟨u,hu,uw⟩ := transport_reflection_word hw pair
  refine ⟨A,b',comp,hb',arms',u,by simpa [A] using hu,?_⟩
  intro z hz
  have m : s z ∈ Submodule.span ℝ (C : Set V) := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      rw [inv]; exact Submodule.subset_span ha
    | zero => simp
    | add x z _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  have c := congrArg (fun f : Module.End ℝ V => f (s z)) comm
  change t (s (s z)) = s (y (s z)) at c
  rw [inv,act _ m,←uw,inv] at c
  exact c

theorem simple_axis_in_slice (F : DiagramData α) {i : ι} (hi : i ∈ F.D)
    {R : Set V} (sub : R ⊆ {a | IsPosRootIn α F.D a}) (mem : α i ∈ R) :
    α i ∈ simpleRays R := by
  have hp : fixedWithin α F.D (0 : Module.End ℝ V) = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    have e := sub_eq_zero.mp hz.2
    simpa using e.symm
  have hm : fixedWithin α F.D (-(0 : Module.End ℝ V)) = ⊥ := by simpa using hp
  have big : α i ∈ simpleRays (correctionRoots α F.D (0 : Module.End ℝ V)) :=
    (simpleRays_eq_of_no_real_eigenspaces F hp hm).symm ▸ ⟨i,hi,rfl⟩
  refine ⟨mem,fun h => big.2 (Submodule.span_mono ?_ h)⟩
  intro b hb
  exact ⟨⟨sub hb.1,fun z hz => by
    have zero : z=0 := by simpa only [hp,hm,sup_bot_eq,Submodule.mem_bot] using hz
    simp [zero]⟩,hb.2⟩

theorem simple_axis_component {R : Set V} {C : Finset V} {a : V}
    (ray : a ∈ simpleRays R) (comp : IsComp id (simpleRays R) (C : Set V)) :
    ∃ u, InW id (C : Set V) u ∧ ∀ z ∈ Submodule.span ℝ (C : Set V), sref a z = u z := by
  classical
  by_cases ha : a ∈ C
  · exact ⟨sref a,⟨[a],by simpa using ha,by simp⟩,fun _ _ => rfl⟩
  refine ⟨1,word_one,?_⟩
  obtain ⟨o,ho,desc⟩ := comp
  have orth (x) (hx : x ∈ (C : Set V)) : ⟪a,x⟫ = 0 := by
    rw [desc] at hx
    by_contra hn
    have ne : x ≠ a := fun e => ha (show a ∈ (C : Set V) from desc ▸ (e ▸ hx))
    have edge : (diagram id).Adj x a := ⟨ne,by change ⟪x,a⟫ ≠ 0; rwa [real_inner_comm]⟩
    exact ha (show a ∈ (C : Set V) from desc ▸ ⟨ray,hx.2.tail ⟨hx.1,ray,edge⟩⟩)
  intro z hz
  have perp : ⟪a,z⟫=0 := by
    induction hz using Submodule.span_induction with
    | mem x hx => exact orth x hx
    | zero => simp
    | add _ _ _ _ e f => rw [inner_add_right,e,f,add_zero]
    | smul _ _ _ e => rw [real_inner_smul_right,e,mul_zero]
  change z - (2 * ⟪a,z⟫ / _) • a = z
  simp [perp]

theorem branch_test_internal_reflection {R : Set V} {a : V} {y t : Module.End ℝ V}
    (ray : a ∈ simpleRays R) (sq : sref a * sref a=1) (eq : t*sref a=sref a*y) :
    hasCorrectionBranch R y → hasCorrectionBranch R t := by
  classical
  rintro ⟨C,b,hC,hb,arms,w,hw,act⟩
  obtain ⟨u,hu,su⟩ := simple_axis_component ray hC
  let P := Submodule.span ℝ (C : Set V)
  have stable {f : Module.End ℝ V} (h : InW id (C : Set V) f) {z} (hz : z ∈ P) : f z ∈ P := by
    have h := word_displacement h z
    simp only [Set.image_id] at h
    simpa only [sub_add_cancel] using P.add_mem h hz
  refine ⟨C,b,hC,hb,arms,u*w*u,word_mul (word_mul hu hw) hu,?_⟩
  intro z hz
  have inv : sref a (sref a z) = z := congrArg (fun f : Module.End ℝ V => f z) sq
  have c := congrArg (fun f : Module.End ℝ V => f (sref a z)) eq
  change t (sref a (sref a z)) = sref a (y (sref a z)) at c
  rw [inv,su _ hz,act _ (stable hu hz),su _ (stable hw (stable hu hz))] at c
  exact c

theorem correction_test_reflection (F : DiagramData α) {i : ι} (hi : i ∈ F.D)
    {y t : Module.End ℝ V} (e : t*sref (α i) = sref (α i)*y) :
    hasCorrectionBranch (correctionRoots α F.D y) y → hasCorrectionBranch (correctionRoots α F.D t) t := by
  classical
  let s := sref (α i)
  let H (v : Module.End ℝ V) := fixedWithin α F.D v ⊔ fixedWithin α F.D (-v)
  have sq : s*s=1 := reflection_square _ (F.unit i)
  have inv (z) : s (s z)=z := congrArg (fun f : Module.End ℝ V => f z) sq
  have hs : InW α (F.D : Set ι) s := ⟨[i],by simpa using hi,by simp [s]⟩
  have pair := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) s).mp (word_norm F.unit hs)
  have move {u v : Module.End ℝ V} (c : v*s=s*u) {z} (hz : z ∈ fixedWithin α F.D u) :
      s z ∈ fixedWithin α F.D v := by
    refine ⟨preserves_parSpan hs hz.1,?_⟩
    exact sub_eq_zero.mpr ((congrArg (fun f : Module.End ℝ V => f z) c).trans (congrArg s (sub_eq_zero.mp hz.2)))
  have sumMove {u v : Module.End ℝ V} (c : v*s=s*u) {z} (hz : z ∈ H u) : s z ∈ H v := by
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,move c hp,_,move (by rw [neg_mul,mul_neg,c]) hq,rfl⟩
  have forward : t*s=s*y := e
  have reverse : y*s=s*t := by
    calc
      y*s = s*(s*y)*s := by rw [←mul_assoc,sq,one_mul]
      _ = s*t := by rw [←forward,mul_assoc,mul_assoc,sq,mul_one]
  have orth {u v : Module.End ℝ V} (c : u*s=s*v) (a) (m : ∀ z ∈ H u, ⟪a,z⟫=0) :
      ∀ z ∈ H v, ⟪s a,z⟫=0 := by
    intro z hz
    calc
      ⟪s a,z⟫ = ⟪s a,s (s z)⟫ := by rw [inv]
      _ = 0 := (pair _ _).trans (m _ (sumMove c hz))
  by_cases inside : α i ∈ correctionRoots α F.D y
  · have stay (z) (hz : z ∈ H y) : s z=z := by
      change z - (2 * ⟪α i,z⟫ / _) • α i = z
      simp [inside.2 z hz]
    have same : H y=H t := by
      ext z
      exact ⟨fun hz => stay _ hz ▸ sumMove forward hz,fun hz => by
        have m := sumMove reverse hz
        have eq := (inv z).symm.trans (stay _ m)
        exact eq.symm ▸ m⟩
    have roots : correctionRoots α F.D y = correctionRoots α F.D t := by
      change {a | IsPosRootIn α F.D a ∧ ∀ z ∈ H y, _} = {a | IsPosRootIn α F.D a ∧ ∀ z ∈ H t, _}
      rw [same]
    rw [←roots]
    exact branch_test_internal_reflection (simple_axis_in_slice F hi (fun _ h => h.1) inside) sq e
  · apply branch_test_image sq pair _ e
    have self : s (α i) = -α i := by
      change α i - (2 * ⟪α i,α i⟫ / ⟪α i,α i⟫) • α i = -α i
      rw [show ⟪α i,α i⟫=1 by simp [F.unit],mul_one,div_one]; module
    have out : α i ∉ correctionRoots α F.D t := by
      intro mem
      apply inside
      refine ⟨simple_positive _ i hi,?_⟩
      intro z hz
      have h := orth forward _ mem.2 z hz
      rwa [self,inner_neg_left,neg_eq_zero] at h
    ext b
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨reflection_positive_unless_simple F ha.1 hi (fun e => inside (e ▸ ha)),orth reverse _ ha.2⟩
    · intro hb
      exact ⟨s b,⟨reflection_positive_unless_simple F hb.1 hi (fun e => out (e ▸ hb)),orth forward _ hb.2⟩,inv b⟩

theorem correction_conj (F : DiagramData α) {y t : Module.End ℝ V}
    (conj : ConjIn α (F.D : Set ι) y t) : correction F y = correction F t := by
  classical
  let test (v : Module.End ℝ V) := hasCorrectionBranch (correctionRoots α F.D v) v
  have transport {u v} (c : ConjIn α (F.D : Set ι) u v) (h : test u) : test v := by
    obtain ⟨_,⟨l,hl,rfl⟩,e⟩ := c
    induction l generalizing v with
    | nil => simp only [List.map_nil,List.prod_nil,mul_one,one_mul] at e; exact e.symm ▸ h
    | cons i l ih =>
      let s := sref (α i)
      let g := (l.map fun j => sref (α j)).prod
      have hi := hl i (List.mem_cons_self ..)
      have sq : s*s=1 := reflection_square _ (F.unit i)
      change v*(s*g)=(s*g)*u at e
      have move : (s*v*s)*g=g*u := by
        calc
          (s*v*s)*g = s*(v*(s*g)) := by simp only [mul_assoc]
          _ = g*u := by rw [e,←mul_assoc,←mul_assoc,sq,one_mul]
      have hmid := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) move
      exact correction_test_reflection F hi (y := s*v*s) (t := v)
        (by change v*s=s*(s*v*s); rw [←mul_assoc,←mul_assoc,sq,one_mul]) hmid
  have both : test y ↔ test t := ⟨transport conj,transport (conj_symm F.unit conj)⟩
  rw [correction_as_test,correction_as_test]
  by_cases h : test y
  · exact (if_pos h).trans (if_pos (both.mp h)).symm
  · exact (if_neg h).trans (if_neg (fun ht => h (both.mpr ht))).symm

theorem inW_ext_on_span {D : Finset ι}
    {g h : Module.End ℝ V} (hg : InW α (D : Set ι) g) (hh : InW α (D : Set ι) h)
    (he : ∀ x ∈ Submodule.span ℝ (α '' (D : Set ι)), g x = h x) : g = h := by
  let P := Submodule.span ℝ (α '' (D : Set ι))
  let _ : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (D.finite_toSet.image α)
  have htop : P ⊔ Pᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
  ext x
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (htop.ge (Submodule.mem_top (x := x)))
  have hz' : ∀ i ∈ (D : Set ι), ⟪α i, z⟫ = 0 := fun i hi =>
    (P.mem_orthogonal _).mp hz _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  rw [map_add, map_add, he y hy, parabolic_fixes_perpendicular hg hz', parabolic_fixes_perpendicular hh hz']

theorem orthogonal_to_support_iff {L : Finset ι} {x : V} :
    x ∈ (Submodule.span ℝ (α '' (L : Set ι)))ᗮ ↔ ∀ i ∈ L, ⟪α i, x⟫ = 0 := by
  constructor
  · intro hx i hi
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro hx
    have hle : Submodule.span ℝ (α '' (L : Set ι)) ≤ (ℝ ∙ x)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hx i hi)
    intro y hy
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hy)

theorem colour_flip [DecidableEq ι] {D X : Finset ι}
    (hc : LSC31U.IsColourClass α D X) {i j : ι} (h : AdjIn α (D : Set ι) i j) :
    j ∈ X ↔ i ∉ X := by
  obtain ⟨Y, hpart, hd, hX, hY⟩ := hc
  have cover (k : ι) (hk : k ∈ D) : k ∈ X ∨ k ∈ Y :=
    Finset.mem_union.mp (by rwa [hpart])
  constructor
  · exact fun hj hi => hX i hi j hj h.2.2
  · intro hi
    exact (cover j h.2.1).resolve_right (fun hj => hY i ((cover i h.1).resolve_left hi) j hj h.2.2)

section SimplePath

local notation "δ[" a "," k "]" => (if k = a then (1 : ℝ) else 0)

/-- The coordinates on the span of a simple path identify its generating reflections
with adjacent transpositions. The sum of the coordinates of a vector in the span is zero. -/
theorem simple_path_coordinates {E : Finset ι} (hli : LinearIndependent ℝ α)
    (hn : ∀ i, ‖α i‖ = 1) (hp : LSC31U.IsPathDiagram α E)
    (hsimple : ∀ i j, AdjIn α (E : Set ι) i j → -2 * ⟪α i, α j⟫ = 1) :
    ∃ (n : ℕ) (s : Fin n → ι) (T : V →ₗ[ℝ] (Fin (n+1) → ℝ)),
      n = E.card ∧ Function.Injective s ∧ (∀ i, i ∈ E ↔ ∃ j, s j = i) ∧
      (∀ i j : Fin n, i.val+1 = j.val → (diagram α).Adj (s i) (s j)) ∧
      (∀ i k, T (α (s i)) k = ((if k = Fin.castSucc i then (1 : ℝ) else 0) - (if k = Fin.succ i then (1 : ℝ) else 0))) ∧
      (∀ x ∈ Submodule.span ℝ (α '' (E : Set ι)), ∑ k, T x k = 0) ∧
      (∀ x ∈ Submodule.span ℝ (α '' (E : Set ι)), ∀ i, 2 * ⟪α (s i), x⟫ = T x i.castSucc - T x i.succ) ∧
      (∀ x ∈ Submodule.span ℝ (α '' (E : Set ι)), T x = 0 → x = 0) ∧
      (∀ i, ∀ x ∈ Submodule.span ℝ (α '' (E : Set ι)), ∀ k,
        T (sref (α (s i)) x) k = T x (Equiv.swap i.castSucc i.succ k)) := by
  classical
  obtain ⟨l, hl, hm, hedge⟩ := hp
  let n := l.length
  let s : Fin n → ι := l.get
  have hinj : Function.Injective s := List.nodup_iff_injective_get.mp hl
  have hall (i : ι) : i ∈ E ↔ ∃ j, s j = i := (hm i).symm.trans List.mem_iff_get
  have hsE (i : Fin n) : s i ∈ E := (hall _).mpr ⟨i, rfl⟩
  have hcard : n = E.card := by
    have hh : l.toFinset = E := Finset.ext fun i => (List.mem_toFinset.trans (hm i))
    rw [← hh, List.toFinset_card_of_nodup hl]
  let inc (i : Fin n) (k : Fin (n+1)) := ((if k = Fin.castSucc i then (1 : ℝ) else 0) - (if k = Fin.succ i then (1 : ℝ) else 0))
  let lc := Finsupp.linearCombination ℝ (α ∘ s)
  obtain ⟨r, hr⟩ := lc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hli.comp s hinj))
  let T := (Finsupp.linearCombination ℝ inc).comp r
  have Ti (i : Fin n) : T (α (s i)) = inc i := by
    have h := DFunLike.congr_fun hr (Finsupp.single i 1)
    change r (Finsupp.linearCombination ℝ (α ∘ s) (Finsupp.single i 1)) = Finsupp.single i 1 at h
    simp [Finsupp.linearCombination_single] at h
    change Finsupp.linearCombination ℝ inc (r (α (s i))) = inc i
    simp [h, Finsupp.linearCombination_single]
  let P := Submodule.span ℝ (α '' (E : Set ι))
  have hsum (x : V) (hx : x ∈ P) : ∑ k, T x k = 0 := by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨_, hi, rfl⟩ := hz
      obtain ⟨i, rfl⟩ := (hall _).mp hi
      simp [Ti, inc, Finset.sum_sub_distrib]
    | zero => simp
    | add x y _ _ hx hy => simpa [Finset.sum_add_distrib, hx, hy]
    | smul c x _ hx => simp [← Finset.mul_sum, hx]
  have gram (i j : Fin n) : 2 * ⟪α (s i), α (s j)⟫ = inc j i.castSucc - inc j i.succ := by
    have hij₁ : i.castSucc.val = i.val := rfl
    simp only [inc, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    by_cases he : i.val = j.val
    · obtain rfl : i = j := Fin.ext he
      simp [real_inner_self_eq_norm_sq, hn]
      <;> ring
    have hsi := hinj.ne (show i ≠ j from fun h => he (congrArg Fin.val h))
    have hj' : i.val+1 ≠ j.val+1 := by omega
    by_cases h₁ : i.val+1 = j.val
    · have ha := (hedge i j (by omega)).mpr h₁
      have h := hsimple _ _ ⟨hsE i, hsE j, ha⟩
      simp [he, hj', h₁, show i.val ≠ j.val+1 by omega]; linarith
    by_cases h₂ : i.val = j.val+1
    · have ha := (hedge j i (by omega)).mpr h₂.symm
      have h := hsimple _ _ ⟨hsE i, hsE j, (diagram α).adj_symm ha⟩
      simp [he, hj', h₁, h₂, show j.val+1+1 ≠ j.val by omega]; linarith
    have hzero : ⟪α (s i), α (s j)⟫ = 0 := by
      by_contra h
      have ha : (diagram α).Adj (s i) (s j) := ⟨hsi,h⟩
      rcases lt_or_gt_of_ne he with hlt | hlt
      · exact h₁ ((hedge i j hlt).mp ha)
      · exact h₂ ((hedge j i hlt).mp ((diagram α).adj_symm ha)).symm
    simp [he, hj', h₁, h₂, hzero]
  have pair (x : V) (hx : x ∈ P) (i : Fin n) : 2 * ⟪α (s i), x⟫ = T x i.castSucc - T x i.succ := by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨_, hi, rfl⟩ := hz
      obtain ⟨j, rfl⟩ := (hall _).mp hi
      simpa [Ti] using gram i j
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_right]; linarith
    | smul c x _ hx => simp [real_inner_smul_right]; nlinarith [congrArg (c * ·) hx]
  refine ⟨n, s, T, hcard, hinj, hall, fun i j h => (hedge i j (by omega)).mpr h,
    fun i k => congrFun (Ti i) k, hsum, pair, ?_, ?_⟩
  · intro x hx hzero
    have hx' : x ∈ Pᗮ := orthogonal_to_support_iff.mpr (by
      intro j hj
      obtain ⟨i, rfl⟩ := (hall _).mp hj
      have hh := pair x hx i
      simp [hzero] at hh
      linarith)
    exact inner_self_eq_zero.mp ((P.mem_orthogonal x).mp hx' x hx)
  · intro i x hx k
    change T (x - (2 * ⟪α (s i), x⟫ / ⟪α (s i), α (s i)⟫) • α (s i)) k = _
    rw [real_inner_self_eq_norm_sq, hn, one_pow, div_one, pair x hx, map_sub, map_smul, Ti]
    by_cases ha : k = i.castSucc
    · subst k; simp [inc, Fin.ext_iff, Equiv.swap_apply_def]
    by_cases hb : k = i.succ
    · subst k; simp [inc, Fin.ext_iff, Equiv.swap_apply_def]
    · simp [inc, ha, hb, Equiv.swap_apply_def]

set_option quotPrecheck false in
local notation "spanE[" a "," e "]" => Submodule.span ℝ (a '' (e : Set _))

theorem path_actions {E : Finset ι} {n : ℕ} (s : Fin n → ι)
    (hall : ∀ i, i ∈ E ↔ ∃ j, s j = i) (T : V →ₗ[ℝ] (Fin (n+1) → ℝ))
    (hr : ∀ i, ∀ x ∈ spanE[α,E], ∀ k, T (sref (α (s i)) x) k = T x (Equiv.swap i.castSucc i.succ k)) :
    (∀ g, InW α (E : Set ι) g → ∃ σ : Equiv.Perm (Fin (n+1)),
      ∀ x ∈ spanE[α,E], ∀ k, T (g x) (σ k) = T x k) ∧
    (∀ σ : Equiv.Perm (Fin (n+1)), ∃ g, InW α (E : Set ι) g ∧
      ∀ x ∈ spanE[α,E], ∀ k, T (g x) (σ k) = T x k) := by
  classical
  let A (g : Module.End ℝ V) (σ : Equiv.Perm (Fin (n+1))) :=
    ∀ x ∈ spanE[α,E], ∀ k, T (g x) (σ k) = T x k
  have one : A 1 1 := fun _ _ _ => rfl
  have gen (i : Fin n) : A (sref (α (s i))) (Equiv.swap i.castSucc i.succ) := by
    intro x hx k
    simpa using hr i x hx (Equiv.swap i.castSucc i.succ k)
  have mul {g h : Module.End ℝ V} {σ τ} (hg : A g σ) (hw : InW α (E : Set ι) h) (hh : A h τ) :
      A (g*h) (σ*τ) := by
    intro x hx k
    exact (hg _ (preserves_parSpan hw hx) _).trans (hh x hx k)
  constructor
  · rintro g ⟨l, hl, rfl⟩
    induction l with
    | nil => exact ⟨1, one⟩
    | cons i l ih =>
      have hl' := fun j (hj : j ∈ l) => hl j (by simp [hj])
      obtain ⟨σ, hσ⟩ := ih hl'
      obtain ⟨t, rfl⟩ := (hall i).mp (hl i (by simp))
      exact ⟨_, mul (gen t) ⟨l,hl',rfl⟩ hσ⟩
  · intro σ
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction with
    | mem σ h =>
      obtain ⟨i,rfl⟩ := h
      exact ⟨_, ⟨[s i], by simpa using (hall (s i)).mpr ⟨i, rfl⟩, by simp⟩, gen i⟩
    | one => exact ⟨1, word_one, one⟩
    | mul σ τ _ _ hσ hτ =>
      obtain ⟨g,hg,hg'⟩ := hσ
      obtain ⟨h,hh,hh'⟩ := hτ
      exact ⟨g*h, word_mul hg hh, mul hg' hh hh'⟩

theorem path_coordinate_range {E : Finset ι} {n : ℕ} (s : Fin n → ι)
    (hall : ∀ i, i ∈ E ↔ ∃ j, s j = i) (T : V →ₗ[ℝ] (Fin (n+1) → ℝ))
    (hT : ∀ i k, T (α (s i)) k = ((if k = Fin.castSucc i then (1 : ℝ) else 0) - (if k = Fin.succ i then (1 : ℝ) else 0))) (z : Fin (n+1) → ℝ) (hz : ∑ i, z i = 0) :
    ∃ y ∈ spanE[α,E], T y = z := by
  classical
  have lift (p : Fin (n+1)) : ∃ x ∈ spanE[α,E], ∀ k, T x k = δ[p,k] - δ[0,k] := by
    induction p using Fin.induction with
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | succ i ih =>
      obtain ⟨x, hx, he⟩ := ih
      refine ⟨x - α (s i), Submodule.sub_mem _ hx (Submodule.subset_span ⟨s i,(hall _).mpr ⟨i,rfl⟩,rfl⟩), ?_⟩
      intro k
      simp only [map_sub, Pi.sub_apply, he, hT]; ring
  choose x hx he using lift
  refine ⟨∑ i, z i • x i, Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hx i)), ?_⟩
  funext k
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]
  simp [mul_ite]

theorem path_positions_one_cycle {E : Finset ι} {n : ℕ} (T : V →ₗ[ℝ] (Fin (n+1) → ℝ))
    (hz : ∀ x ∈ spanE[α,E], T x = 0 → x = 0)
    (hrange : ∀ z : Fin (n+1) → ℝ, ∑ k, z k = 0 → ∃ y ∈ spanE[α,E], T y = z)
    {f : Module.End ℝ V} (hf : InW α (E : Set ι) f) (hell : LSC31U.IsEllipticIn α E f)
    (σ : Equiv.Perm (Fin (n+1))) (hσ : ∀ x ∈ spanE[α,E], ∀ k, T (f x) (σ k) = T x k) :
    ∀ p q, σ.SameCycle p q := by
  classical
  intro p q
  by_contra h
  let b (k : Fin (n+1)) : ℝ := if σ.SameCycle p k then 1 else 0
  let μ := (∑ k, b k) / (n+1)
  let z (k : Fin (n+1)) := b k - μ
  have hsum : ∑ k, z k = 0 := by
    simp [z, Finset.sum_sub_distrib, μ]
    field_simp <;> ring
  obtain ⟨y, hy, he⟩ := hrange z hsum
  have heq : T (f y - y) = 0 := by
    funext k
    obtain ⟨k, rfl⟩ := σ.surjective k
    simp [hσ y hy, he, z, b, Equiv.Perm.sameCycle_apply_right]
  have hfix := sub_eq_zero.mp (hz _ (Submodule.sub_mem _ (preserves_parSpan hf hy) hy) heq)
  have hy₀ := hell y hy hfix
  have hp := congrFun he p
  have hq := congrFun he q
  simp [hy₀, z, b, h, Equiv.Perm.SameCycle.rfl] at hp hq
  linarith

theorem path_rotate_representative {E : Finset ι} {n : ℕ} (hn : 0 < n)
    (T : V →ₗ[ℝ] (Fin (n+1) → ℝ)) (hz : ∀ x ∈ spanE[α,E], T x = 0 → x = 0)
    {f : Module.End ℝ V} (hf : InW α (E : Set ι) f) (σ : Equiv.Perm (Fin (n+1)))
    (hσ : ∀ x ∈ spanE[α,E], ∀ k, T (f x) (σ k) = T x k) (hc : ∀ p q, σ.SameCycle p q)
    (lift : ∀ τ : Equiv.Perm (Fin (n+1)), ∃ g, InW α (E : Set ι) g ∧
      ∀ x ∈ spanE[α,E], ∀ k, T (g x) (τ k) = T x k) :
    ∃ w, InW α (E : Set ι) w ∧ ConjIn α (E : Set ι) f w ∧
      ∀ x ∈ spanE[α,E], ∀ k, T (w x) (finRotate _ k) = T x k := by
  classical
  have hn' : 2 ≤ n+1 := by omega
  have hnfix (p : Fin (n+1)) : σ p ≠ p := by
    intro h
    have h₁ := (hc p 0).eq_of_left h
    have h₂ := (hc p (Fin.last n)).eq_of_left h
    have h₃ := congrArg Fin.val (h₁.symm.trans h₂)
    simp at h₃
    omega
  have hcycle : σ.IsCycle := ⟨0, hnfix 0, fun {j} _ => hc _ j⟩
  have hsupp : σ.support = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => Equiv.Perm.mem_support.mpr (hnfix i)
  have htype : σ.cycleType = {n+1} := by rw [hcycle.cycleType, hsupp]; simp
  have hconj' : IsConj σ (finRotate (n+1)) := Equiv.Perm.isConj_of_cycleType_eq
    (htype.trans (cycleType_finRotate_of_le hn').symm)
  obtain ⟨τ, hconj⟩ := isConj_iff.mp hconj'
  have heq : τ * σ = finRotate _ * τ := by rw [← hconj, mul_assoc (τ * σ), inv_mul_cancel, mul_one]
  obtain ⟨g, hg, hg'⟩ := lift τ
  obtain ⟨w, hw, hw'⟩ := lift (finRotate _)
  refine ⟨w, hw, ⟨g, hg, inW_ext_on_span (word_mul hw hg) (word_mul hg hf) ?_⟩, hw'⟩
  intro x hx
  apply sub_eq_zero.mp
  apply hz _ (Submodule.sub_mem _ (preserves_parSpan (word_mul hw hg) hx) (preserves_parSpan (word_mul hg hf) hx))
  funext k
  obtain ⟨j, rfl⟩ := (τ * σ).surjective k
  simp only [map_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Module.End.mul_apply]
  calc
    _ = T (w (g x)) ((finRotate (n+1) * τ) j) := by rw [heq]
    _ = T x j := (hw' _ (preserves_parSpan hg hx) _).trans (hg' _ hx _)
    _ = _ := ((hg' _ (preserves_parSpan hf hx) _).trans (hσ _ hx _)).symm

theorem path_root_positions {E : Finset ι} {n : ℕ} (s : Fin n → ι)
    (hall : ∀ i, i ∈ E ↔ ∃ j, s j = i) (T : V →ₗ[ℝ] (Fin (n+1) → ℝ))
    (hT : ∀ i k, T (α (s i)) k = ((if k = Fin.castSucc i then (1 : ℝ) else 0) - (if k = Fin.succ i then (1 : ℝ) else 0)))
    (act : ∀ g, InW α (E : Set ι) g → ∃ σ : Equiv.Perm (Fin (n+1)),
      ∀ x ∈ spanE[α,E], ∀ k, T (g x) (σ k) = T x k)
    {a : V} (ha : IsPosRootIn α E a) :
    ∃ p q : Fin (n+1), p ≠ q ∧ ∀ k, T a k = δ[p,k] - δ[q,k] := by
  obtain ⟨⟨g, hg, j, hj, rfl⟩, _⟩ := ha
  obtain ⟨i, rfl⟩ := (hall _).mp hj
  obtain ⟨σ,hσ⟩ := act g hg
  refine ⟨σ i.castSucc, σ i.succ, σ.injective.ne (by simp [Fin.ext_iff]), ?_⟩
  intro k
  obtain ⟨k, rfl⟩ := σ.surjective k
  rw [hσ _ (Submodule.subset_span ⟨_,hj,rfl⟩), hT]
  simp

theorem positive_root_mem {E : Finset ι} {a : V} (ha : IsPosRootIn α E a) : a ∈ spanE[α,E] := by
  obtain ⟨⟨g, hg, j, hj, rfl⟩, _⟩ := ha
  exact preserves_parSpan hg (Submodule.subset_span ⟨_,hj,rfl⟩)

theorem path_colour_parity [DecidableEq ι] {E A B : Finset ι} {n : ℕ} (hn : 0 < n)
    (s : Fin n → ι) (hs : ∀ i, i ∈ E ↔ ∃ j, s j = i)
    (hadj : ∀ i j : Fin n, i.val+1 = j.val → (diagram α).Adj (s i) (s j))
    (hcol : LSC31U.AreColourClasses α E A B) (hfirst : s ⟨0,hn⟩ ∈ A) :
    (∀ i : Fin n, s i ∈ A ↔ i.val % 2 = 0) ∧ (∀ i : Fin n, s i ∈ B ↔ i.val % 2 = 1) := by
  have hmem (i : Fin n) := (hs _).mpr ⟨i,rfl⟩
  have hA (k : ℕ) : ∀ h : k < n, s ⟨k,h⟩ ∈ A ↔ k%2 = 0 := by
    induction k with
    | zero => simp [hfirst]
    | succ k ih =>
      intro h
      let i : Fin n := ⟨k,by omega⟩
      let j : Fin n := ⟨k+1,h⟩
      have hflip := colour_flip (X := A) ⟨B,hcol⟩ (show AdjIn α (E : Set ι) (s i) (s j)
        from ⟨hmem i,hmem j,hadj i j rfl⟩)
      change s j ∈ A ↔ _
      rw [hflip, show s i ∈ A ↔ k%2=0 from ih i.isLt]
      omega
  refine ⟨fun i => hA i.val i.isLt, ?_⟩
  intro i
  have hh := hmem i
  rw [← hcol.1, Finset.mem_union] at hh
  have hdis : s i ∈ A → s i ∉ B := fun h => Finset.disjoint_left.mp hcol.2.1 h
  have h := hA i.val i.isLt
  change s i ∈ A ↔ _ at h
  have heq : s i ∈ B ↔ s i ∉ A := ⟨fun hb ha => hdis ha hb, hh.resolve_left⟩
  rw [heq,h]
  omega

theorem parity_colour_card [DecidableEq ι] {E A : Finset ι} {n : ℕ}
    (s : Fin n → ι) (hinj : Function.Injective s) (hs : ∀ i, i ∈ E ↔ ∃ j, s j = i) (hAE : A ⊆ E)
    (r : ℕ) (hr : r < 2) (hA : ∀ i : Fin n, s i ∈ A ↔ i.val%2 = r) : A.card = (n+1-r)/2 := by
  classical
  let f (k : Fin ((n+1-r)/2)) : Fin n := ⟨2*k.val+r,by have := k.isLt; omega⟩
  have hfinj : Function.Injective f := by
    intro i j h; have hh := congrArg Fin.val h; change 2*i.val+r = 2*j.val+r at hh; apply Fin.ext; omega
  let e : Fin ((n+1-r)/2) ↪ ι := ⟨s ∘ f, hinj.comp hfinj⟩
  have he : Finset.univ.map e = A := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      apply (hA (f j)).mpr; change (2*j.val+r)%2=r; omega
    · intro hi
      obtain ⟨j, rfl⟩ := (hs i).mp (hAE hi)
      have hj := (hA j).mp hi
      let k : Fin ((n+1-r)/2) := ⟨j.val/2, by have := j.isLt; omega⟩
      refine Finset.mem_map.mpr ⟨k, Finset.mem_univ _, congrArg s (Fin.ext ?_)⟩
      change 2*(j.val/2)+r = j.val; omega
  rw [← he]; simp

theorem incidence_sum {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (k : Fin (n+1)) :
    (∑ i : Fin n with P i, ((if k = Fin.castSucc i then (1 : ℝ) else 0) - (if k = Fin.succ i then (1 : ℝ) else 0))) =
      (if ∃ i, P i ∧ k = i.castSucc then (1 : ℝ) else 0) -
      (if ∃ i, P i ∧ k = i.succ then (1 : ℝ) else 0) := by
  classical
  have h (f : Fin n → Fin (n+1)) (hf : Function.Injective f) :
      (∑ i : Fin n with P i, δ[f i,k]) = if ∃ i, P i ∧ k = f i then 1 else 0 := by
    by_cases he : ∃ i, P i ∧ k = f i
    · obtain ⟨i, hi, hk⟩ := he
      rw [if_pos ⟨i,hi,hk⟩, Finset.sum_eq_single i]
      · simp [hk]
      · intro j hj hne; simp [hk, hf.eq_iff, hne.symm]
      · simp [hi]
    · rw [if_neg he]
      apply Finset.sum_eq_zero
      intro i hi
      simp [show k ≠ f i from fun hh => he ⟨i, (Finset.mem_filter.mp hi).2, hh⟩]
  rw [Finset.sum_sub_distrib, h _ (Fin.castSucc_injective n), h _ (Fin.succ_injective n)]

theorem total_incidence {n : ℕ} (k : Fin (n+1)) :
    (∑ i : Fin n, ((if k = Fin.castSucc i then (1 : ℝ) else 0) - (if k = Fin.succ i then (1 : ℝ) else 0))) = δ[0,k] - δ[Fin.last n,k] := by
  have h := incidence_sum (fun _ : Fin n => True) k
  have h₁ : (∃ i : Fin n, k = i.castSucc) ↔ k.val < n := by
    constructor
    · rintro ⟨i,rfl⟩; exact i.isLt
    · exact fun hk => ⟨⟨k.val,hk⟩,rfl⟩
  have h₂ : (∃ i : Fin n, k = i.succ) ↔ 0 < k.val := by
    constructor
    · rintro ⟨i,rfl⟩; simp
    · intro hk; refine ⟨⟨k.val-1,by have := k.isLt; omega⟩, Fin.ext ?_⟩
      simp; omega
  simp only [true_and, Finset.filter_true, h₁, h₂] at h
  have hk := k.isLt
  rw [h]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  split_ifs <;> first | omega | norm_num

theorem even_incidence {n : ℕ} (hn : n%2 = 1) (k : Fin (n+1)) :
    (∑ i : Fin n with i.val%2 = 0, ((if k = Fin.castSucc i then (1 : ℝ) else 0) - (if k = Fin.succ i then (1 : ℝ) else 0))) = if k.val%2 = 0 then 1 else -1 := by
  rw [incidence_sum]
  have h₁ : (∃ i : Fin n, i.val%2=0 ∧ k = i.castSucc) ↔ k.val%2=0 := by
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro h; exact ⟨⟨k.val,by have := k.isLt; omega⟩,h,rfl⟩
  have h₂ : (∃ i : Fin n, i.val%2=0 ∧ k = i.succ) ↔ k.val%2=1 := by
    constructor
    · rintro ⟨i,hi,rfl⟩; change (i.val+1)%2=1; omega
    · intro h; refine ⟨⟨k.val-1,by have := k.isLt; omega⟩, ?_, Fin.ext ?_⟩
      · change (k.val-1)%2=0; omega
      · simp; omega
  simp only [h₁,h₂]
  split_ifs <;> first | omega | norm_num

theorem counted_path_endpoints {E X : Finset ι} {n : ℕ} (hn : 0 < n)
    (s : Fin n → ι) (hall : ∀ i, i ∈ E ↔ ∃ j, s j = i)
    (r : ℕ) (hr : r < 2) (hX : ∀ i : Fin n, s i ∈ X ↔ i.val%2 = r)
    (T : V →ₗ[ℝ] (Fin (n+1) → ℝ)) (hT : ∀ i k, T (α (s i)) k = ((if k = Fin.castSucc i then (1 : ℝ) else 0) - (if k = Fin.succ i then (1 : ℝ) else 0)))
    (pair : ∀ x ∈ spanE[α,E], ∀ i, 2 * ⟪α (s i), x⟫ = T x i.castSucc - T x i.succ)
    {a : V} (ha : IsPosRootIn α E a) (ho : ∀ j ∈ E, j ∉ X → ⟪a, α j⟫ = 0)
    {p q : Fin (n+1)} (hpq : p ≠ q) (hval : ∀ k, T a k = δ[p,k] - δ[q,k]) :
    r = 0 ∧ n%2 = 1 ∧ p = 0 ∧ q = Fin.last n := by
  classical
  have hs (i : Fin n) := (hall _).mpr ⟨i,rfl⟩
  have avoid (i : Fin n) (hi : s i ∉ X) : p ≠ i.castSucc ∧ p ≠ i.succ ∧ q ≠ i.castSucc ∧ q ≠ i.succ := by
    have eq := pair a (positive_root_mem ha) i
    have orth := ho _ (hs i) hi
    rw [real_inner_comm, orth, hval, hval] at eq
    have hne : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
    split_ifs at eq <;> grind
  have edge (k : Fin (n+1)) (hk : ∀ i : Fin n, s i ∉ X → k ≠ i.castSucc ∧ k ≠ i.succ) :
      k = 0 ∨ k = Fin.last n := by
    by_contra! h
    have h₁ : k.val ≠ 0 := fun hh => h.1 (Fin.ext hh)
    have h₂ : k.val ≠ n := fun hh => h.2 (Fin.ext hh)
    let i : Fin n := ⟨k.val, by have := k.isLt; omega⟩
    let j : Fin n := ⟨k.val-1, by have := k.isLt; omega⟩
    have hi : s i ∈ X := by by_contra H; exact (hk i H).1 rfl
    have hj : s j ∈ X := by
      by_contra H; apply (hk j H).2; apply Fin.ext; change k.val = k.val-1+1; omega
    have hi' : k.val%2=r := (hX i).mp hi
    have hj' : (k.val-1)%2=r := (hX j).mp hj
    omega
  have he₁ := edge p (fun i h => ⟨(avoid i h).1, (avoid i h).2.1⟩)
  have he₂ := edge q (fun i h => (avoid i h).2.2)
  have hpos : 0 ≤ T a 0 := by
    obtain ⟨_, c, hc, hpos⟩ := ha
    rw [hc, map_sum, Finset.sum_apply]
    apply Finset.sum_nonneg
    intro j hj
    obtain ⟨i,rfl⟩ := (hall _).mp hj
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, hT]
    apply mul_nonneg (hpos _ hj)
    have hh : (0 : Fin (n+1)) ≠ i.succ := by simp [Fin.ext_iff]
    simp only [if_neg hh, sub_zero]; split_ifs <;> norm_num
  have hp : p = 0 := by
    rcases he₁ with hp | hp
    · exact hp
    · rcases he₂ with hq | hq
      · by_contra hh
        have := hval 0
        rw [if_neg (Ne.symm hh), if_pos hq.symm] at this
        linarith
      · exact (hpq (hp.trans hq.symm)).elim
  have hq := he₂.resolve_left (fun hh => hpq (hp.trans hh.symm))
  let i : Fin n := ⟨0,hn⟩
  let j : Fin n := ⟨n-1,by omega⟩
  have hi : s i ∈ X := by by_contra h; exact (avoid i h).1 hp
  have hj : s j ∈ X := by
    by_contra h; apply (avoid j h).2.2.2; rw [hq]; apply Fin.ext; change n = n-1+1; omega
  have h₁ : 0%2=r := (hX i).mp hi
  have h₂ : (n-1)%2=r := (hX j).mp hj
  exact ⟨by omega,by omega,hp,hq⟩

theorem path_nMax_eq {E : Finset ι} {X : Set ι} {f : Module.End ℝ V} {N : ℕ}
    (hle : ∀ w, NCount α E X w ≤ N) (hex : ∃ w, ConjIn α (E : Set ι) f w ∧ N ≤ NCount α E X w) :
    nMax α E X f = N := by
  obtain ⟨w, hw, hN⟩ := hex
  let S := {k : ℕ | ∃ g, ConjIn α (E : Set ι) f g ∧ k = NCount α E X g}
  have hmem : NCount α E X w ∈ S := ⟨w,hw,rfl⟩
  have upper : N ∈ upperBounds S := by rintro k ⟨g,_,rfl⟩; exact hle g
  exact le_antisymm (csSup_le ⟨_,hmem⟩ upper) (hN.trans (le_csSup ⟨N,upper⟩ hmem))

theorem simple_path_nMax [DecidableEq ι] {E X : Finset ι} {n : ℕ} (hn : 0 < n)
    (s : Fin n → ι) (hinj : Function.Injective s) (hall : ∀ i, i ∈ E ↔ ∃ j, s j = i)
    (hli : LinearIndependent ℝ α) (r : ℕ) (hr : r < 2) (hX : ∀ i : Fin n, s i ∈ X ↔ i.val%2 = r)
    (T : V →ₗ[ℝ] (Fin (n+1) → ℝ)) (hT : ∀ i k, T (α (s i)) k = ((if k = Fin.castSucc i then (1 : ℝ) else 0) - (if k = Fin.succ i then (1 : ℝ) else 0)))
    (pair : ∀ x ∈ spanE[α,E], ∀ i, 2 * ⟪α (s i), x⟫ = T x i.castSucc - T x i.succ)
    (hz : ∀ x ∈ spanE[α,E], T x = 0 → x = 0)
    (act : ∀ g, InW α (E : Set ι) g → ∃ σ : Equiv.Perm (Fin (n+1)),
      ∀ x ∈ spanE[α,E], ∀ k, T (g x) (σ k) = T x k)
    (lift : ∀ σ : Equiv.Perm (Fin (n+1)), ∃ g, InW α (E : Set ι) g ∧
      ∀ x ∈ spanE[α,E], ∀ k, T (g x) (σ k) = T x k)
    {f w : Module.End ℝ V} (hw : ConjIn α (E : Set ι) f w)
    (rot : ∀ x ∈ spanE[α,E], ∀ k, T (w x) (finRotate _ k) = T x k)
    (hW : InW α (E : Set ι) w) : nMax α E (X : Set ι) f = if r = 0 ∧ n%2=1 then 1 else 0 := by
  classical
  let P := spanE[α,E]
  let a := ∑ j ∈ E, α j
  let C (u : Module.End ℝ V) := {x : V | IsPosRootIn α E x ∧ (∀ j ∈ E, j ∉ X → ⟪x,α j⟫=0) ∧
    ∀ y, IsPartOn α E (X : Set ι) x y → u y = -y}
  have ea {x y : V} (hx : x ∈ P) (hy : y ∈ P) (he : T x = T y) : x = y :=
    sub_eq_zero.mp (hz _ (P.sub_mem hx hy) (by rw [map_sub, he, sub_self]))
  have hs (i : Fin n) := (hall _).mpr ⟨i,rfl⟩
  have hS (F : ι → V) : (∑ j ∈ E, F j) = ∑ i, F (s i) := by
    let e : Fin n ↪ ι := ⟨s,hinj⟩
    have he : Finset.univ.map e = E := Finset.ext fun j => by simp [e,hall]
    rw [← he]; simp [e]
  have haP : a ∈ P := Submodule.sum_mem _ fun j hj => Submodule.subset_span ⟨j,hj,rfl⟩
  have haT (k : Fin (n+1)) : T a k = δ[0,k] - δ[Fin.last n,k] := by
    simp only [a, hS, map_sum, Finset.sum_apply, hT, total_incidence]
  have counted (v : Module.End ℝ V) {x : V} (hx : x ∈ C v) : (r=0 ∧ n%2=1) ∧ x = a := by
    obtain ⟨p,q,hpq,hval⟩ := path_root_positions s hall T hT act hx.1
    obtain ⟨hr,hn,rfl,rfl⟩ := counted_path_endpoints hn s hall r hr hX T hT pair hx.1 hx.2.1 hpq hval
    exact ⟨⟨hr,hn⟩, ea (positive_root_mem hx.1) haP (funext fun k => (hval k).trans (haT k).symm)⟩
  by_cases cond : r=0 ∧ n%2=1
  swap
  · rw [if_neg cond]
    apply path_nMax_eq (fun v => ?_) ⟨w,hw,Nat.zero_le _⟩
    change (C v).ncard ≤ 0
    have hempty : C v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => cond (counted v hx).1
    simp [hempty]
  rw [if_pos cond]
  obtain ⟨rfl,hodd⟩ := cond
  have sub (v : Module.End ℝ V) : C v ⊆ {a} := fun _ hx => (counted v hx).2
  apply path_nMax_eq (fun v => by simpa [NCount, C] using Set.ncard_le_ncard (sub v)) ⟨w,hw,?_⟩
  change 1 ≤ (C w).ncard
  suffices ha : a ∈ C w by
    have heq : C w = {a} := subset_antisymm (sub w) (Set.singleton_subset_iff.mpr ha)
    simp [heq]
  let i : Fin n := ⟨0, hn⟩
  have hi : α (s i) ∈ P := Submodule.subset_span ⟨_, hs i, rfl⟩
  have hl : (0 : Fin (n+1)) ≠ Fin.last n := by simp [Fin.ext_iff]; omega
  let τ := Equiv.swap i.succ (Fin.last n)
  have hτ₀ : τ i.castSucc = 0 := by
    change Equiv.swap i.succ (Fin.last n) 0 = 0
    exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) hl
  have hτ₁ : τ i.succ = Fin.last n := Equiv.swap_apply_left ..
  obtain ⟨g,hg,hg'⟩ := lift τ
  have hga : g (α (s i)) = a := by
    apply ea (preserves_parSpan hg hi) haP
    funext k
    obtain ⟨k,rfl⟩ := τ.surjective k
    rw [hg' _ hi, hT, haT, ← hτ₀, ← hτ₁]
    simp
  refine ⟨⟨⟨g,hg,s i,hs i,hga.symm⟩, fun _ => 1, by simp [a], by simp⟩, ?_, ?_⟩
  · intro j hj hnot
    obtain ⟨k,rfl⟩ := (hall _).mp hj
    have hk : k.val%2 ≠ 0 := fun h => hnot ((hX k).mpr h)
    have hh := pair a haP k
    rw [haT, haT] at hh
    have H₁ : k.castSucc ≠ 0 := by intro h; have H := congrArg Fin.val h; simp at H; omega
    have H₂ : k.castSucc ≠ Fin.last n := by simp [Fin.ext_iff, k.isLt.ne]
    have H₃ : k.succ ≠ (0 : Fin (n+1)) := by simp [Fin.ext_iff]
    have H₄ : k.succ ≠ Fin.last n := by intro h; have H := congrArg Fin.val h; simp at H; omega
    rw [if_neg H₁, if_neg H₂, if_neg H₃, if_neg H₄] at hh
    rw [real_inner_comm]
    linarith
  · intro y hy
    obtain ⟨c, hc, hy⟩ := hy
    have hones : ∀ j ∈ E, c j = 1 := linearIndependent_iff'ₛ.mp hli E c (fun _ => 1) (by simpa [a] using hc.symm)
    have hfilter : @Finset.filter ι (fun j => j ∈ (X : Set ι))
        (fun j => Classical.propDecidable _) E = E.filter (fun j => j ∈ X) := by ext j; simp
    rw [hfilter] at hy
    have hyP : y ∈ P := hy ▸ Submodule.sum_mem _ (fun j hj => P.smul_mem _ (Submodule.subset_span
      ⟨j, (Finset.mem_filter.mp hj).1, rfl⟩))
    have hy' : y = ∑ k : Fin n with k.val%2=0, α (s k) := by
      rw [hy, Finset.sum_filter, hS, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      simp [hones _ (hs k), hX k]
    have hyT (k : Fin (n+1)) : T y k = if k.val%2=0 then 1 else -1 := by
      rw [hy', map_sum, Finset.sum_apply]
      simpa only [hT] using even_incidence hodd k
    apply ea (preserves_parSpan hW hyP) (P.neg_mem hyP)
    funext k
    obtain ⟨k,rfl⟩ := (finRotate (n+1)).surjective k
    rw [rot _ hyP, map_neg, Pi.neg_apply, hyT, hyT]
    by_cases hk : k = Fin.last n
    · subst k; simp [finRotate_last, hodd]
    · rw [coe_finRotate_of_ne_last hk]
      split_ifs <;> first | omega | norm_num

theorem rotation_negative_dimension (F : DiagramData α) {n : ℕ}
    (T : V →ₗ[ℝ] (Fin (n+1) → ℝ)) (hz : ∀ x ∈ parSpan α F.D, T x=0 → x=0)
    {w : Module.End ℝ V} (rot : ∀ x ∈ parSpan α F.D, ∀ k, T (w x) (finRotate _ k)=T x k) :
    fixDim α F.D (-w) ≤ 1 ∧ (fixDim α F.D (-w) ≠ 0 → n%2=1) := by
  let P := fixedWithin α F.D (-w)
  have alt (x : P) (k : Fin (n+1)) : T x k = if k.val%2=0 then T x 0 else -T x 0 := by
    obtain ⟨xm,xw⟩ := (negFixed_iff _ _ _).mp x.2
    induction k using Fin.induction with
    | zero => simp
    | succ i ih =>
      have step := rot x xm i.castSucc
      rw [xw,map_neg,Pi.neg_apply,show finRotate (n+1) i.castSucc=i.succ from finRotate_of_lt i.isLt] at step
      rw [ih] at step
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      split_ifs at * <;> first | linarith | omega
  let f : P →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Fin (n+1))).comp (T.comp P.subtype)
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have z : T x 0 = 0 := hx
    apply Subtype.ext
    apply hz _ x.2.1
    funext k
    simp [alt x k,z]
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  have bound : Module.finrank ℝ P ≤ 1 := by simpa using dim
  refine ⟨by exact_mod_cast bound,?_⟩
  intro nonzero
  by_contra no
  have even : n%2=0 := by omega
  have bot : P=⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    let v : P := ⟨x,hx⟩
    have last := alt v (Fin.last n)
    simp only [Fin.val_last,even,if_true] at last
    obtain ⟨xm,xw⟩ := (negFixed_iff _ _ _).mp hx
    have step := rot x xm (Fin.last n)
    rw [finRotate_last,xw,map_neg,Pi.neg_apply] at step
    change T x (Fin.last n)=T x 0 at last
    have z : f v=0 := by change T x 0=0; linarith
    exact congrArg Subtype.val (inj (z.trans (map_zero f).symm))
  exact nonzero (by change (Module.finrank ℝ P : ℤ)=0; rw [bot]; simp)

theorem elliptic_law_simply_laced_path (F : DiagramData α) {v : Module.End ℝ V}
    (group : InW α (F.D : Set ι) v) (ell : IsEllipticIn α F.D v) (path : IsPathDiagram α F.D)
    (simple : ∀ i j, AdjIn α (F.D : Set ι) i j → -2 * ⟪α i,α j⟫=1) :
    2 * (nMax α F.D (F.J : Set ι) v : ℤ) = fixDim α F.D (-v) +
      (F.J.card : ℤ) - (F.K.card : ℤ) - correction F v := by
  classical
  by_cases zero : fixedWithin α F.D (-v)=⊥
  · exact elliptic_law_no_real_eigenspaces F group
      (eq_bot_iff.mpr fun x hx => ell x hx.1 (sub_eq_zero.mp hx.2)) zero
  have corr : correction F v=0 := by
    rw [correction_as_test]
    apply if_neg
    intro h
    obtain ⟨i,hi⟩ := correction_branch_location F v h
    have ⟨hi,d⟩ := Finset.mem_filter.mp hi
    have two := degree_le_two_of_path path i hi
    omega
  obtain ⟨n,s,T,sz,inj,all,adj,cols,_,pair,hz,hr⟩ := simple_path_coordinates F.independent F.unit path simple
  have pos : 0<n := sz ▸ (show F.D.Nonempty from F.connected.1).card_pos
  obtain ⟨act,lift⟩ := path_actions s all T hr
  obtain ⟨σ,hσ⟩ := act v group
  have cyc := path_positions_one_cycle T hz (path_coordinate_range s all T cols) group ell σ hσ
  obtain ⟨w,hw,conj,rot⟩ := path_rotate_representative pos T hz group σ hσ cyc lift
  have negc : ConjIn α (F.D : Set ι) (-v) (-w) := by
    obtain ⟨g,hg,e⟩ := conj
    exact ⟨g,hg,by rw [neg_mul,mul_neg,e]⟩
  have dim := rotation_negative_dimension F T hz rot
  rw [←fixDim_conj F negc] at dim
  let : FiniteDimensional ℝ (parSpan α F.D) := FiniteDimensional.span_of_finite ℝ (F.D.finite_toSet.image α)
  let : FiniteDimensional ℝ (fixedWithin α F.D (-v)) := Submodule.finiteDimensional_of_le (show fixedWithin α F.D (-v) ≤ parSpan α F.D from inf_le_left)
  have nz : Module.finrank ℝ (fixedWithin α F.D (-v)) ≠ 0 := fun e => zero (Submodule.finrank_eq_zero.mp e)
  have posDim : 0 < fixDim α F.D (-v) := by exact_mod_cast Nat.pos_of_ne_zero nz
  have odd := dim.2 posDim.ne'
  have one : fixDim α F.D (-v)=1 := by omega
  rw [one,corr]
  have left (A B : Finset ι) (col : AreColourClasses α F.D A B) (first : s ⟨0,pos⟩ ∈ A) :
      nMax α F.D (A : Set ι) v = 1 ∧ nMax α F.D (B : Set ι) v = 0 ∧ A.card = B.card+1 := by
    obtain ⟨hA,hB⟩ := path_colour_parity pos s all adj col first
    have ca := parity_colour_card s inj all (col.1 ▸ Finset.subset_union_left : A ⊆ F.D) 0 (by decide) hA
    have cb := parity_colour_card s inj all (col.1 ▸ Finset.subset_union_right : B ⊆ F.D) 1 (by decide) hB
    refine ⟨?_,?_,by omega⟩
    · simpa [odd] using simple_path_nMax pos s inj all F.independent 0 (by decide) hA T cols pair hz act lift conj rot hw
    · simpa using simple_path_nMax pos s inj all F.independent 1 (by decide) hB T cols pair hz act lift conj rot hw
  by_cases first : s ⟨0,pos⟩ ∈ F.J
  · obtain ⟨h,_,c⟩ := left _ _ F.colours first
    rw [h,c]; push_cast; ring
  · have m := (all _).mpr ⟨(⟨0,pos⟩ : Fin n),rfl⟩
    rw [←F.colours.1,Finset.mem_union] at m
    obtain ⟨_,h,c⟩ := left _ _ ⟨(Finset.union_comm ..).trans F.colours.1,F.colours.2.1.symm,
      F.colours.2.2.2,F.colours.2.2.1⟩ (m.resolve_left first)
    rw [h,c]; push_cast; ring

end SimplePath

theorem branchlaw_from_normal_factors [Fintype ι] (F : DiagramData α) {y t : Module.End ℝ V}
    {L : Finset ι} (hn : IsNormalForm α F.D L y t) {r : ℕ} (hr : RValueAt α F.J L t r)
    (laws : ∀ (C : Finset ι) (hC : IsComp α (L : Set ι) (C : Set ι)) (w : Module.End ℝ V),
      InW α (C : Set ι) w → (∀ z ∈ parSpan α C, w z=t z) →
      2*(nMax α C ((F.J ∩ C : Finset ι) : Set ι) w : ℤ) = fixDim α C (-w) +
        ((F.J ∩ C).card : ℤ) - (F.K ∩ C).card - correction (componentDiagram F hn.1 hC) w) :
    2 * (r : ℤ) = fixDim α F.D y + fixDim α F.D (-y) + (F.J.card : ℤ) - F.K.card - correction F y := by
  classical
  apply link6_from_component_laws F hn hr
  intro comps v hc hv
  let E (C : Finset ι) := if h : C ∈ comps then
    correction (componentDiagram F hn.1 ((hc C).mp h)) (v C) else 0
  refine ⟨normal_negative_dimension F hn comps v hc hv,E,?_,?_⟩
  · rw [correction_conj F hn.2.1,correction_split_at_representative F hn comps v hc hv,←Finset.sum_coe_sort comps E]
    exact Finset.sum_congr rfl fun (i : comps) _ => by simp [E,i.2]
  · intro C hC
    simpa only [E,dite_eq_left hC] using laws C ((hc C).mp hC) (v C) (hv C hC).1 (hv C hC).2

theorem branchlaw_of_no_negative_eigenspace [Fintype ι] (F : DiagramData α) {y : Module.End ℝ V}
    (empty : fixedWithin α F.D (-y)=⊥) {r : ℕ} (hr : r ∈ values α F.D F.J y) :
    2 * (r : ℤ) = fixDim α F.D y + fixDim α F.D (-y) + (F.J.card : ℤ) - F.K.card - correction F y := by
  classical
  obtain ⟨L,t,hn,hr⟩ := hr
  have conj : ConjIn α (F.D : Set ι) (-y) (-t) := by
    obtain ⟨g,hg,e⟩ := hn.2.1
    exact ⟨g,hg,by rw [neg_mul,mul_neg,e]⟩
  have dim := fixDim_conj F conj
  rw [show fixDim α F.D (-y)=0 by
    change (Module.finrank ℝ (fixedWithin α F.D (-y)) : ℤ)=0
    rw [empty]; simp] at dim
  let : FiniteDimensional ℝ (parSpan α F.D) := FiniteDimensional.span_of_finite ℝ (F.D.finite_toSet.image α)
  let : FiniteDimensional ℝ (fixedWithin α F.D (-t)) := Submodule.finiteDimensional_of_le (show fixedWithin α F.D (-t) ≤ parSpan α F.D from inf_le_left)
  have bot : fixedWithin α F.D (-t)=⊥ := Submodule.finrank_eq_zero.mp (by exact_mod_cast dim.symm)
  apply branchlaw_from_normal_factors F hn hr
  intro C comp w hw act
  let G := componentDiagram F hn.1 comp
  have ell := normal_factor_elliptic F hn comp act
  apply elliptic_law_no_real_eigenspaces G hw (eq_bot_iff.mpr fun x hx => ell x hx.1 (sub_eq_zero.mp hx.2))
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨xm,neg⟩ := (negFixed_iff _ _ _).mp hx
  have sub : (C : Set ι) ⊆ F.D := (comp_subset comp).trans hn.1
  have mt : x ∈ fixedWithin α F.D (-t) := (negFixed_iff _ _ _).mpr
    ⟨Submodule.span_mono (Set.image_mono sub) xm,(act x xm).symm.trans neg⟩
  rwa [bot] at mt

namespace ParabolicCount

open L65C31 LSC31U

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} {α : ι → V}

theorem word_fixed (l : List ι) (x : V)
    (h : ∀ i ∈ l, sref (α i) x = x) :
    ((l.map fun i => sref (α i)).prod) x = x := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), h i (by simp)]

theorem word_negates (l : List ι) (j : ι) (x : V)
    (hn : l.Nodup) (hj : j ∈ l) (hneg : sref (α j) x = -x)
    (hfix : ∀ i ∈ l, i ≠ j → sref (α i) x = x) :
    ((l.map fun i => sref (α i)).prod) x = -x := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [word_fixed l x (fun k hk => hfix k (List.mem_cons_of_mem _ hk)
          (fun he => hi (he ▸ hk))), hneg]
    · have hij : i ≠ j := fun he => hi (he ▸ hj)
      rw [ih hn hj (fun k hk => hfix k (List.mem_cons_of_mem _ hk)),
        map_neg, hfix i (by simp) hij]

theorem colour_negates (S : Finset ι) (hunit : ∀ i, ‖α i‖ = 1)
    (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ (diagram α).Adj i j)
    {j : ι} (hj : j ∈ S) :
    ((S.toList.map fun i => sref (α i)).prod) (α j) = -α j := by
  apply word_negates S.toList j (α j) S.nodup_toList (by simpa using hj)
  · change α j - (2 * ⟪α j, α j⟫ / ⟪α j, α j⟫) • α j = -α j
    rw [real_inner_self_eq_norm_sq, hunit j]
    norm_num
    module
  · intro i hi hij
    have hzero : ⟪α i, α j⟫ = 0 := by
      by_contra hne
      exact hind i (by simpa using hi) j hj ⟨hij, hne⟩
    simp [sref, hzero]

variable [DecidableEq ι]

/-- For the bipartite Coxeter product in the order Y then X, the X-part of a
root orthogonal to Y satisfies (1 - c) aX = 2a. -/
theorem bipartite_part_identity {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
    (hunit : ∀ i, ‖α i‖ = 1) {a aX : V} (hp : IsPartOn α D X a aX)
    (horth : ∀ k ∈ D, k ∉ X → ⟪a, α k⟫ = 0) :
    let sx := (X.toList.map fun i => sref (α i)).prod
    let sy := (Y.toList.map fun i => sref (α i)).prod
    aX - (sy * sx) aX = (2 : ℝ) • a := by
  classical
  obtain ⟨hD, hdis, hX, hY⟩ := hcol
  obtain ⟨f, ha, hpart⟩ := hp
  have hx : aX = ∑ i ∈ X, f i • α i := by
    refine hpart.trans (Finset.sum_congr ?_ (fun _ _ => rfl))
    ext i
    simp [← hD]
  rw [← hD, Finset.sum_union hdis] at ha
  let sx := (X.toList.map fun i => sref (α i)).prod
  let sy := (Y.toList.map fun i => sref (α i)).prod
  let aY := ∑ i ∈ Y, f i • α i
  have hxy : a = aX + aY := by simpa only [hx, aY] using ha
  have hflip (S : Finset ι) (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ (diagram α).Adj i j) :
      ((S.toList.map fun i => sref (α i)).prod) (∑ i ∈ S, f i • α i) =
        -(∑ i ∈ S, f i • α i) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, colour_negates S hunit hind hi, smul_neg]
  have hxneg : sx aX = -aX := by rw [hx]; exact hflip X hX
  have hyneg : sy aY = -aY := hflip Y hY
  have hyfix : sy a = a := by
    apply word_fixed
    intro k hk
    have hy : k ∈ Y := by simpa using hk
    have hz := horth k (hD ▸ Finset.mem_union_right X hy)
      (fun hkx => Finset.disjoint_left.mp hdis hkx hy)
    rw [real_inner_comm] at hz
    simp [sref, hz]
  have hsum : sy aX + -aY = a := by rwa [← hyneg, ← map_add, ← hxy]
  change aX - sy (sx aX) = (2 : ℝ) • a
  rw [hxneg, map_neg, sub_neg_eq_add, two_smul]
  calc
    aX + sy aX = (aX + aY) + (sy aX + -aY) := by abel
    _ = a + a := by rw [← hxy, hsum]

/-- Convert simultaneous reversal of indexed X-parts into the equality of the
two maxima. The parabolic subgroup may be witnessed by a different conjugate. -/
theorem maxima_of_root_indexing (D X S : Finset ι) (w0 v : Module.End ℝ V)
    (root : ι → V) (hinj : Set.InjOn root (S : Set ι))
    (hroots : root '' (S : Set ι) =
      {a : V | IsPosRootIn α D a ∧ ∀ k ∈ D, k ∉ X → ⟪a, α k⟫ = 0})
    (hpar : ∀ (I : Finset ι) (_ : I ⊆ S),
      (∃ w, ConjIn α (D : Set ι) v w ∧
        ∀ i ∈ I, ∀ z, IsPartOn α D X (root i) z → w z = -z) ↔
      (∃ w, ConjIn α (D : Set ι) v w ∧ InW α ((D \ I : Finset ι) : Set ι) (w0 * w))) :
    nMax α D X v = FStar α D w0 v S := by
  classical
  let good (w : Module.End ℝ V) := S.filter (fun i =>
    ∀ z, IsPartOn α D X (root i) z → w z = -z)
  have hsub (w) : good w ⊆ S := Finset.filter_subset _ _
  have hcount (w) : NCount α D X w = (good w).card := by
    unfold NCount
    have heq : {a : V | IsPosRootIn α D a ∧
        (∀ k ∈ D, k ∉ (X : Set ι) → ⟪a, α k⟫ = 0) ∧
        ∀ z, IsPartOn α D X a z → w z = -z} = root '' (good w : Set ι) := by
      ext a
      constructor
      · rintro ⟨hpos, ho, hz⟩
        obtain ⟨i, hi, rfl⟩ := hroots.symm ▸ (show a ∈
          {b : V | IsPosRootIn α D b ∧ ∀ k ∈ D, k ∉ X → ⟪b, α k⟫ = 0} from ⟨hpos, ho⟩)
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hz⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨his, hz⟩ := Finset.mem_filter.mp hi
        have hr : root i ∈ root '' (S : Set ι) := ⟨i, his, rfl⟩
        rw [hroots] at hr
        exact ⟨hr.1, hr.2, hz⟩
    rw [heq, (hinj.mono (show (good w : Set ι) ⊆ S from hsub w)).ncard_image,
      Set.ncard_coe_finset]
  unfold nMax FStar
  apply le_antisymm
  · apply csSup_le'
    rintro k ⟨w, hw, rfl⟩
    apply le_csSup
    · refine ⟨S.card, ?_⟩
      rintro k ⟨I, hi, u, hu, hp, rfl⟩
      exact Finset.card_le_card hi
    · obtain ⟨u, hu, hp⟩ := (hpar (good w) (hsub w)).mp
        ⟨w, hw, fun i hi => (Finset.mem_filter.mp hi).2⟩
      exact ⟨good w, hsub w, u, hu, hp, hcount w⟩
  · apply csSup_le'
    rintro k ⟨I, hi, u, hu, hp, rfl⟩
    obtain ⟨w, hw, hI⟩ := (hpar I hi).mpr ⟨u, hu, hp⟩
    apply le_csSup_of_le _ (show NCount α D X w ∈
      {n : ℕ | ∃ g, ConjIn α (D : Set ι) v g ∧ n = NCount α D X g} from ⟨w, hw, rfl⟩)
    · rw [hcount]
      exact Finset.card_le_card (fun i (hiI : i ∈ I) => Finset.mem_filter.mpr ⟨hi hiI, hI i hiI⟩)
    · refine ⟨S.card, ?_⟩
      rintro n ⟨g, hg, rfl⟩
      rw [hcount]
      exact Finset.card_le_card (hsub g)

theorem sref_apply_unit {b : V} (hb : ‖b‖ = 1) (x : V) :
    sref b x = x - (2 * ⟪b, x⟫) • b := by
  simp [sref, hb]

theorem sref_square {b : V} (hb : ‖b‖ = 1) : sref b * sref b = 1 := by
  ext x
  simp only [Module.End.mul_apply, Module.End.one_apply, sref_apply_unit hb,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hb, one_pow, mul_one]
  module

theorem sref_comm {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a, b⟫ = 0) :
    Commute (sref a) (sref b) := by
  have ho' : ⟪b, a⟫ = 0 := by rwa [real_inner_comm]
  change sref a * sref b = sref b * sref a
  ext x
  simp only [Module.End.mul_apply, sref_apply_unit ha, sref_apply_unit hb,
    inner_sub_right, real_inner_smul_right, ho, ho', mul_zero, sub_zero]
  abel

omit [DecidableEq ι] in
theorem colour_square (S : Finset ι) (hunit : ∀ i, ‖α i‖ = 1)
    (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ (diagram α).Adj i j) :
    (S.toList.map fun i => sref (α i)).prod ^ 2 = 1 := by
  suffices h : ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ∈ S) →
      (l.map fun i => sref (α i)).prod ^ 2 = 1 by
    exact h S.toList S.nodup_toList (by simp)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro hn hin
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    have hsub : ∀ j ∈ l, j ∈ S := fun j hj => hin j (List.mem_cons_of_mem _ hj)
    have hc : Commute (sref (α i)) (l.map fun j => sref (α j)).prod := by
      apply Commute.list_prod_right
      rintro _ hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      apply sref_comm (hunit i) (hunit j)
      by_contra hne
      exact hind i (hin i (by simp)) j (hsub j hj) ⟨fun hij => hi (hij ▸ hj), hne⟩
    rw [List.map_cons, List.prod_cons, hc.mul_pow, ih hn hsub, mul_one, pow_two, sref_square (hunit i)]

theorem odd_orbit_ne_neg (q : Module.End ℝ V) (hodd : Odd (orderOf q))
    {x : V} (hx : x ≠ 0) (r s : ℕ) : (q ^ r) x ≠ -((q ^ s) x) := by
  intro he
  have hcomm (p t : ℕ) : (q ^ p) ((q ^ t) x) = (q ^ t) ((q ^ p) x) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, Nat.add_comm]
  have hpow (k : ℕ) : (q ^ (r * k)) x = (-1 : ℝ) ^ k • (q ^ (s * k)) x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm, pow_add, Module.End.mul_apply, ih, map_smul,
        hcomm r (s * k), he, map_neg, smul_neg, Nat.mul_succ, pow_add q, Module.End.mul_apply,
        pow_succ, mul_neg_one, neg_smul]
  have hperiod (j : ℕ) : q ^ (j * orderOf q) = 1 := by
    rw [Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have h := hpow (orderOf q)
  rw [hperiod, hperiod, hodd.neg_one_pow, neg_one_smul, Module.End.one_apply] at h
  have hz := congrArg (fun y => ⟪x, y⟫) h
  simp only [inner_neg_right] at hz
  have hz' : ⟪x, x⟫ = 0 := by linarith only [hz]
  exact hx (inner_self_eq_zero.mp hz')

theorem bipartite_power_reverse (sx sy : Module.End ℝ V)
    (hx2 : sx * sx = 1) (hy2 : sy * sy = 1) (k : ℕ) :
    (sy * sx) ^ k * sy * (sy * sx) ^ k = sy := by
  let q := sy * sx
  change q ^ k * sy * q ^ k = sy
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = q * (q ^ k * sy * q ^ k) * q := by
        conv_lhs => lhs; lhs; rw [pow_succ']
        conv_lhs => rhs; rw [pow_succ]
        simp only [mul_assoc]
      _ = sy * (sx * (sy * sy) * sx) := by rw [ih]; simp only [q, mul_assoc]
      _ = sy := by rw [hy2, mul_one, hx2, mul_one]

omit [DecidableEq ι] in
theorem word_sub_mem_span (S : Set ι) (l : List ι) (hunit : ∀ i, ‖α i‖ = 1)
    (hl : ∀ i ∈ l, i ∈ S) (z : V) :
    ((l.map fun i => sref (α i)).prod) z - z ∈ Submodule.span ℝ (α '' S) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, sref_apply_unit (hunit i)]
    rw [sub_right_comm]
    exact Submodule.sub_mem _ (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hl i (by simp), rfl⟩))

omit [DecidableEq ι] in
theorem word_fixed_orthogonal (l : List ι) (hl : l.Nodup)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1) {z : V}
    (hfix : ((l.map fun i => sref (α i)).prod) z = z) :
    ∀ i ∈ l, ⟪α i, z⟫ = 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hl
    let t := (l.map fun j => sref (α j)).prod
    let k := 2 * ⟪α i, t z⟫
    change sref (α i) (t z) = z at hfix
    rw [sref_apply_unit (hunit i)] at hfix
    change t z - k • α i = z at hfix
    have hdiff : k • α i = t z - z :=
      (sub_sub_cancel (t z) (k • α i)).symm.trans (congrArg (t z - ·) hfix)
    have hk : k = 0 := by
      apply linearIndependent_iff_eq_zero_of_smul_mem_span.mp hli i
      rw [hdiff]
      exact word_sub_mem_span (Set.univ \ {i}) l hunit
        (fun j hj => ⟨Set.mem_univ _, fun hji => hi ((Set.mem_singleton_iff.mp hji) ▸ hj)⟩) z
    rw [hk, zero_smul, sub_zero] at hfix
    change 2 * ⟪α i, t z⟫ = 0 at hk
    rw [hfix] at hk
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · linarith
    · exact ih hn hfix j hj

omit [DecidableEq ι] in
/-- On the parabolic span, the equation (1 - c)z = b uniquely determines z
for every ordering of the simple reflections. -/
theorem coxeter_difference_injective {D : Finset ι} {q : Module.End ℝ V}
    (hc : IsCoxeterElement α D q) (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1) :
    Set.InjOn (fun z => z - q z) (Submodule.span ℝ (α '' (D : Set ι)) : Set V) := by
  intro u hu v hv he
  change u - q u = v - q v at he
  have hfix : q (u - v) = u - v := by
    rw [map_sub]
    have hh := congrArg (fun t => (u - t) - q v) he
    abel_nf at hh ⊢
    exact hh
  obtain ⟨l, hn, hl, rfl⟩ := hc
  have ho := word_fixed_orthogonal l hn hli hunit hfix
  have hperp : ∀ y ∈ Submodule.span ℝ (α '' (D : Set ι)), ⟪y, u - v⟫ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact ho i ((hl i).mpr hi)
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul r x _ hx => simp [real_inner_smul_left, hx]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hperp _ (Submodule.sub_mem _ hu hv)))

/-- If the Y-reflection acts in an orbit by k ↦ -k-e and negation acts by
a half-period, its fixed phases are exactly the two opposite quarter phases.
Here e = 0 denotes a Y-seed and e = 1 denotes an X-seed. -/
theorem fixed_phases_of_even_order {h k e : ℕ} (hpos : 0 < h) (heven : h % 2 = 0)
    (hk : k < h) (he : e ≤ 1) :
    (2 * k + e) % h = h / 2 ↔ e = h / 2 % 2 ∧ (k = h / 4 ∨ k = h / 4 + h / 2) := by
  by_cases hsmall : 2 * k + e < h
  · rw [Nat.mod_eq_of_lt hsmall]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : h ≤ 2 * k + e),
      Nat.mod_eq_of_lt (by omega : 2 * k + e - h < h)]
    omega

theorem square_one_injective (s : Module.End ℝ V) (hs : s * s = 1) :
    Function.Injective s :=
  (show Function.LeftInverse s s from fun x => DFunLike.congr_fun hs x).injective

omit [DecidableEq ι] in
/-- In a bipartite root-orbit parametrization, a root fixed by the Y-product
has an opposition-fixed label, the prescribed colour, and a quarter phase. -/
theorem fixed_root_phase (sx sy : Module.End ℝ V) (hx2 : sx * sx = 1) (hy2 : sy * sy = 1)
    (D : Finset ι) (seed : ι → V) (τ : ι → ι) (e : ι → ℕ)
    {h : ℕ} (hpos : 0 < h) (heven : h % 2 = 0) :
    let q := sy * sx
    (∀ i ∈ D, e i ≤ 1) →
    (∀ i ∈ D, τ i ∈ D) →
    (∀ i ∈ D, (q ^ e i) (sy (seed i)) = -seed i) →
    (∀ i ∈ D, (q ^ (h / 2)) (seed (τ i)) = -seed i) →
    (∀ i ∈ D, ∀ j ∈ D, ∀ k l : ℕ,
      ((q ^ k) (seed i) = (q ^ l) (seed j)) ↔ i = j ∧ k % h = l % h) →
    ∀ i ∈ D, ∀ k < h, sy ((q ^ k) (seed i)) = (q ^ k) (seed i) ↔
      τ i = i ∧ e i = h / 2 % 2 ∧ (k = h / 4 ∨ k = h / 4 + h / 2) := by
  intro q he hτ hflip hopp horb i hi k hk
  have hqi : Function.Injective q :=
    (square_one_injective sy hy2).comp (square_one_injective sx hx2)
  have hinj : Function.Injective ⇑(q ^ (e i + k)) := by
    rw [Module.End.coe_pow]
    exact hqi.iterate _
  have hleft : (q ^ (e i + k)) (sy ((q ^ k) (seed i))) = -seed i := by
    have hh := DFunLike.congr_fun (bipartite_power_reverse sx sy hx2 hy2 k) (seed i)
    change (q ^ k) (sy ((q ^ k) (seed i))) = sy (seed i) at hh
    rw [pow_add, Module.End.mul_apply, hh, hflip i hi]
  have hright : (q ^ (e i + k)) ((q ^ k) (seed i)) = (q ^ (2 * k + e i)) (seed i) := by
    rw [← Module.End.mul_apply, ← pow_add, show e i + k + k = 2 * k + e i by omega]
  rw [← hinj.eq_iff, hleft, hright, ← hopp i hi, eq_comm,
    horb i hi (τ i) (hτ i hi), Nat.mod_eq_of_lt (by omega : h / 2 < h),
    fixed_phases_of_even_order hpos heven hk (he i hi)]
  exact and_congr_left' eq_comm

omit [DecidableEq ι] in
theorem part_unique {D : Finset ι} {X : Set ι} {a u v : V}
    (hli : LinearIndependent ℝ α) (hu : IsPartOn α D X a u) (hv : IsPartOn α D X a v) : u = v := by
  classical
  obtain ⟨f, hf, rfl⟩ := hu
  obtain ⟨g, hg, rfl⟩ := hv
  apply Finset.sum_congr rfl
  intro i hi
  rw [linearIndependent_iff'ₛ.mp hli D f g (hf.symm.trans hg) i (Finset.mem_filter.mp hi).1]

omit [DecidableEq ι] in
theorem inW_mul {D : Set ι} {u v : Module.End ℝ V}
    (hu : InW α D u) (hv : InW α D v) : InW α D (u * v) := by
  obtain ⟨l, hl, rfl⟩ := hu
  obtain ⟨t, ht, rfl⟩ := hv
  exact ⟨l ++ t, fun i hi => (List.mem_append.mp hi).elim (hl i) (ht i), by simp⟩

omit [DecidableEq ι] in
theorem inW_injective {D : Set ι} (hunit : ∀ i, ‖α i‖ = 1)
    {u : Module.End ℝ V} (hu : InW α D u) : Function.Injective u := by
  obtain ⟨l, hl, rfl⟩ := hu
  clear hl
  induction l with
  | nil => exact Function.injective_id
  | cons i l ih => exact (square_one_injective _ (sref_square (hunit i))).comp ih

omit [DecidableEq ι] in
theorem conjugate_again {D : Set ι} {v w : Module.End ℝ V}
    (g : V ≃ₗ[ℝ] V) (hg : InW α D g.toLinearMap) (hw : ConjIn α D v w) :
    ConjIn α D v (g.toLinearMap * w * g.symm.toLinearMap) := by
  obtain ⟨u, hu, h⟩ := hw
  refine ⟨g.toLinearMap * u, inW_mul hg hu, ?_⟩
  ext x
  have hh := DFunLike.congr_fun h x
  change w (u x) = u (v x) at hh
  simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hh]

/-- A single Weyl element carrying fundamental-weight rays to the X-parts of
the eligible roots suffices. The only subgroup calculation is the usual
pointwise stabilizer of the corresponding fundamental weights. -/
theorem maxima_of_transported_weights (D X S : Finset ι) (w0 v : Module.End ℝ V)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1) (hw0 : InW α D w0)
    (root weight : ι → V) (hinj : Set.InjOn root (S : Set ι))
    (hroots : root '' (S : Set ι) =
      {a : V | IsPosRootIn α D a ∧ ∀ k ∈ D, k ∉ X → ⟪a, α k⟫ = 0})
    (g : V ≃ₗ[ℝ] V) (hg : InW α D g.toLinearMap) (hgi : InW α D g.symm.toLinearMap)
    (hray : ∀ i ∈ S, ∃ r : ℝ, r ≠ 0 ∧ IsPartOn α D X (root i) (r • g (weight i)))
    (hopp : ∀ i ∈ S, w0 (weight i) = -(weight i))
    (hstab : ∀ (I : Finset ι) (_ : I ⊆ S) (w : Module.End ℝ V) (_ : ConjIn α D v w),
       InW α ((D \ I : Finset ι) : Set ι) (w0 * w) ↔ ∀ i ∈ I, (w0 * w) (weight i) = weight i) :
    nMax α D X v = FStar α D w0 v S := by
  apply maxima_of_root_indexing D X S w0 v root hinj hroots
  intro I hI
  have htest (w : Module.End ℝ V) {i : ι} (hi : i ∈ I) :
      (∀ z, IsPartOn α D X (root i) z → w z = -z) ↔ w (g (weight i)) = -g (weight i) := by
    obtain ⟨r, hr, hz⟩ := hray i (hI hi)
    constructor
    · intro hh
      have eq := congrArg (fun z : V => r⁻¹ • z) (hh _ hz)
      simpa [map_smul, smul_smul, hr] using eq
    · intro hh z hp
      rw [part_unique hli hp hz, map_smul, hh, smul_neg]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain hu := conjugate_again g.symm hgi hw
    refine ⟨_, hu, (hstab I hI _ hu).mpr ?_⟩
    intro i hi
    simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
      (htest w hi).mp (h i hi), map_neg, LinearEquiv.symm_apply_apply, hopp i (hI hi), neg_neg]
  · rintro ⟨w, hw, hp⟩
    refine ⟨_, conjugate_again g hg hw, ?_⟩
    intro i hi
    have hfix := (hstab I hI w hw).mp hp i hi
    have hneg : w (weight i) = -weight i := by
      apply inW_injective hunit hw0
      rw [map_neg, hopp i (hI hi), neg_neg]
      exact hfix
    apply (htest _ hi).mpr
    simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      hneg, map_neg]

theorem bipartite_is_coxeter {D X Y : Finset ι} (hcol : AreColourClasses α D X Y) :
    IsCoxeterElement α D ((Y.toList.map fun i => sref (α i)).prod *
      (X.toList.map fun i => sref (α i)).prod) := by
  obtain ⟨hD, hd, _, _⟩ := hcol
  refine ⟨Y.toList ++ X.toList, List.nodup_append'.mpr ⟨Y.nodup_toList, X.nodup_toList, ?_⟩,
    ?_, by simp⟩
  · intro i hy hx
    exact Finset.disjoint_left.mp hd (by simpa using hx) (by simpa using hy)
  · intro i
    simp [← hD, or_comm]

/-- If an eligible root is a multiple of a Coxeter translate of (1-q)ω,
its X-part is the same translate of ω with twice that multiplier. -/
theorem translated_weight_part {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1) {ω a z : V}
    (hω : ω ∈ Submodule.span ℝ (α '' (D : Set ι)))
    (hp : IsPartOn α D X a z) (ho : ∀ i ∈ D, i ∉ X → ⟪a, α i⟫ = 0)
    (k : ℕ) (r : ℝ) :
    let q := (Y.toList.map fun i => sref (α i)).prod * (X.toList.map fun i => sref (α i)).prod
    a = r • (q ^ k) (ω - q ω) → z = (2 * r) • (q ^ k) ω := by
  intro q ha
  have hq : IsCoxeterElement α D q := bipartite_is_coxeter hcol
  apply coxeter_difference_injective hq hli hunit
  · obtain ⟨f, _, hz⟩ := hp
    rw [hz]
    apply Submodule.sum_mem
    intro i hi
    simp only [Finset.mem_filter] at hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi.1, rfl⟩)
  · apply Submodule.smul_mem
    have hpres (b : V) (hb : b ∈ Submodule.span ℝ (α '' (D : Set ι))) :
        q b ∈ Submodule.span ℝ (α '' (D : Set ι)) := by
      obtain ⟨l, _, hl, hprod⟩ := hq
      have hm := word_sub_mem_span (D : Set ι) l hunit (fun i hi => (hl i).mp hi) b
      rw [← hprod] at hm
      simpa only [sub_add_cancel] using Submodule.add_mem _ hm hb
    clear ha
    induction k with
    | zero => simpa using hω
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hpres _ ih
  · have hpart : z - q z = (2 : ℝ) • a := bipartite_part_identity hcol hunit hp ho
    have hc : (q ^ k) (q ω) = q ((q ^ k) ω) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']
    change z - q z = (2 * r) • (q ^ k) ω - q ((2 * r) • (q ^ k) ω)
    rw [hpart, ha, map_sub, hc, map_smul, smul_smul, smul_sub]

omit [DecidableEq ι] in
theorem inner_of_coxeter_angles (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    {i j : ι} (hij : i ≠ j) : ⟪α i, α j⟫ = 0 ∨ ⟪α i, α j⟫ ≤ -(1/2 : ℝ) := by
  obtain ⟨m, hm, h⟩ := hang i j hij
  simp only [hunit, one_mul, neg_one_mul] at h
  by_cases hm2 : m = 2
  · left
    simpa [hm2, Real.cos_pi_div_two] using h
  · right
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
    have ht := Real.cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ Real.pi / (m : ℝ) by positivity)
      (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos])
      (show Real.pi / (m : ℝ) ≤ Real.pi / 3 from div_le_div_of_nonneg_left Real.pi_pos.le
        (by norm_num) hm3)
    rw [Real.cos_pi_div_three] at ht
    linarith

/-- In each nonempty induced subdiagram there is a vertex with at most one
neighbour. Positivity of the squared norm of the sum of its roots detects it. -/
theorem diagram_leaf (hunit : ∀ i, ‖α i‖ = 1) (hli : LinearIndependent ℝ α)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (D : Finset ι) (hne : D.Nonempty) :
    ∃ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, (diagram α).Adj i j → (diagram α).Adj i k → j = k := by
  classical
  let s := ∑ i ∈ D, α i
  have hs : s ≠ 0 := by
    intro hz
    have hc : ∑ i ∈ D, (1 : ℝ) • α i = 0 := by simpa [s] using hz
    obtain ⟨i, hi⟩ := hne
    exact one_ne_zero (linearIndependent_iff'.mp hli D (fun _ => 1) hc i hi)
  have hpos : 0 < ⟪s, s⟫ := real_inner_self_pos.mpr hs
  obtain ⟨i, hi, hrow⟩ : ∃ i ∈ D, 0 < ⟪α i, s⟫ := by
    by_contra! hn
    have hle := Finset.sum_nonpos hn
    rw [← sum_inner] at hle
    exact hpos.not_ge hle
  refine ⟨i, hi, ?_⟩
  intro j hj k hk hij hik
  by_contra hjk
  have hb {l : ι} (hd : (diagram α).Adj i l) : ⟪α i, α l⟫ ≤ -(1/2 : ℝ) :=
    (inner_of_coxeter_angles hunit hang hd.1).resolve_left hd.2
  have hbound := Finset.sum_le_sum (s := D) (f := fun l => ⟪α i, α l⟫)
    (g := fun l => (if l = i then (1 : ℝ) else 0) + (if l = j then -(1/2 : ℝ) else 0) +
      (if l = k then -(1/2 : ℝ) else 0)) (by
      intro l hl
      by_cases hli' : l = i
      · subst l
        simp [hij.1, hik.1, hunit]
      by_cases hlj : l = j
      · subst l
        simpa [hli', hjk] using hb hij
      by_cases hlk : l = k
      · subst l
        simpa [hli', hlj] using hb hik
      simp only [hli', hlj, hlk, ite_false, add_zero]
      rcases inner_of_coxeter_angles hunit hang (Ne.symm hli') with he | he <;> linarith)
  simp [Finset.sum_add_distrib, hi, hj, hk] at hbound
  rw [← inner_sum] at hbound
  change 0 < ⟪α i, ∑ j ∈ D, α j⟫ at hrow
  linarith

theorem swap_product_order {G : Type*} [Group G] (x y : G) :
    orderOf (x * y) = orderOf (y * x) :=
  (show SemiconjBy y (x * y) (y * x) by simp [SemiconjBy, mul_assoc]).orderOf_eq y

theorem absorb_leaf {G : Type*} [Group G] (f : ι → G) (D : Finset ι) {a b : ι}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    (hcomm : ∀ j ∈ D, j ≠ a → j ≠ b → Commute (f a) (f j))
    (l : List ι) (hn : l.Nodup) (hl : ∀ i, i ∈ l ↔ i ∈ D) :
    ∃ t : List ι, t.Nodup ∧ (∀ i, i ∈ t ↔ i ∈ D.erase a) ∧
      orderOf ((l.map f).prod) = orderOf ((t.map (fun j => if j = b then f b * f a else f j)).prod) := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem ((hl b).mpr hb)
  have hrot := List.perm_append_comm (l₁ := u) (l₂ := b :: v)
  have hn' : (b :: (v ++ u)).Nodup := hrot.nodup_iff.mp hn
  have hm' (i) : i ∈ b :: (v ++ u) ↔ i ∈ D := hrot.mem_iff.symm.trans (hl i)
  have hmem : a ∈ v ++ u := (List.mem_cons.mp ((hm' a).mpr ha)).resolve_left hab
  obtain ⟨p, t, hsplit⟩ := List.append_of_mem hmem
  rw [hsplit] at hn'
  simp only [hsplit] at hm'
  have hb' := (List.nodup_cons.mp hn').1
  obtain ⟨hp, hat, hdis⟩ := List.nodup_append'.mp (List.nodup_cons.mp hn').2
  have hap : a ∉ p := fun h => hdis h (List.mem_cons_self ..)
  have hat' := List.nodup_cons.mp hat
  have hbfree : b ∉ p ++ t := by grind
  refine ⟨b :: (p ++ t), List.nodup_cons.mpr ⟨hbfree, List.nodup_append'.mpr
    ⟨hp, hat'.2, fun _ h1 h2 => hdis h1 (List.mem_cons_of_mem a h2)⟩⟩, ?_, ?_⟩
  · intro j
    simp only [Finset.mem_erase, ← hm', List.mem_append, List.mem_cons]
    grind
  · have hmap : (p ++ t).map (fun j => if j = b then f b * f a else f j) = (p ++ t).map f := by
      apply List.map_congr_left
      intro j hj
      have hne : j ≠ b := fun h => hbfree (h ▸ hj)
      simp [hne]
    have hc : Commute (f a) (p.map f).prod := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact hcomm j ((hm' j).mp (by simp [hj])) (fun h => hap (h ▸ hj))
        (fun h => hbfree (List.mem_append_left _ (h ▸ hj)))
    calc
      _ = orderOf (((b :: (v ++ u)).map f).prod) := by
        simpa [List.map_append, List.prod_append, mul_assoc] using
          swap_product_order (u.map f).prod ((b :: v).map f).prod
      _ = _ := by
        rw [hsplit, List.map_cons, List.map_cons, hmap]
        simp only [ite_true, List.map_append, List.prod_append, List.prod_cons, List.map_cons]
        rw [← mul_assoc (p.map f).prod, ← hc.eq, mul_assoc]
        simp only [mul_assoc]

theorem word_order_independent {G : Type*} [Group G]
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m)) (D : Finset ι) :
    ∀ (f : ι → G), (∀ i ∈ D, ∀ j ∈ D, i ≠ j → ¬ (diagram α).Adj i j → Commute (f i) (f j)) →
    ∀ l t : List ι, l.Nodup → t.Nodup → (∀ i, i ∈ l ↔ i ∈ D) → (∀ i, i ∈ t ↔ i ∈ D) →
    orderOf (l.map f).prod = orderOf (t.map f).prod := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro f hf l t hnl hnt hl ht
    by_cases hsmall : D.card ≤ 1
    · have hperm := (List.perm_ext_iff_of_nodup hnt hnl).mpr (fun i => (ht i).trans (hl i).symm)
      have heq : l.toFinset = D := Finset.ext (by simpa using hl)
      rw [← heq, List.toFinset_card_of_nodup hnl] at hsmall
      cases l with
      | nil => rw [List.perm_nil.mp hperm]
      | cons i l =>
        cases l with
        | nil => rw [List.perm_singleton.mp hperm]
        | cons j l => simp at hsmall
    obtain ⟨a, ha, hleaf⟩ := diagram_leaf hunit hli hang D (Finset.card_pos.mp (by omega))
    obtain ⟨b, hb, hab, hnb⟩ : ∃ b ∈ D, a ≠ b ∧ ∀ j ∈ D, (diagram α).Adj a j → j = b := by
      by_cases h : ∃ b ∈ D, (diagram α).Adj a b
      · obtain ⟨b, hb, hne⟩ := h
        exact ⟨b, hb, hne.1, fun j hj hadj => hleaf j hj b hb hadj hne⟩
      · obtain ⟨b, hb, hab⟩ : ∃ b ∈ D, a ≠ b := by
          by_contra! hsingle
          have hsub : D ⊆ {a} := fun j hj => Finset.mem_singleton.mpr (hsingle j hj).symm
          exact hsmall (by simpa using Finset.card_le_card hsub)
        exact ⟨b, hb, hab, fun j hj hadj => (h ⟨j, hj, hadj⟩).elim⟩
    have hc (j) (hj : j ∈ D) (hja : j ≠ a) (hjb : j ≠ b) : Commute (f a) (f j) :=
      hf a ha j hj hja.symm (fun hadj => hjb (hnb j hj hadj))
    obtain ⟨l', hnl', hl', heql⟩ := absorb_leaf f D ha hb hab hc l hnl hl
    obtain ⟨t', hnt', ht', heqt⟩ := absorb_leaf f D ha hb hab hc t hnt ht
    refine heql.trans (Eq.trans ?_ heqt.symm)
    apply ih (D.erase a) (Finset.erase_ssubset ha) _ _ l' t' hnl' hnt' hl' ht'
    intro i hi j hj hij hne
    obtain ⟨hia, hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨hja, hj⟩ := Finset.mem_erase.mp hj
    have hbase := hf i hi j hj hij hne
    by_cases hib : i = b
    · subst i
      simpa [hij.symm] using hbase.mul_left (hc j hj hja hij.symm)
    by_cases hjb : j = b
    · subst j
      simpa [hib] using hbase.mul_right (hc i hi hia hib).symm
    simpa [hib, hjb] using hbase

theorem coxeter_elements_same_order (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    {D : Finset ι} {c q : Module.End ℝ V} (hc : IsCoxeterElement α D c)
    (hq : IsCoxeterElement α D q) : orderOf c = orderOf q := by
  let f (i : ι) : (Module.End ℝ V)ˣ :=
    ⟨sref (α i), sref (α i), sref_square (hunit i), sref_square (hunit i)⟩
  have hprod (l : List ι) : ((l.map f).prod : Module.End ℝ V) = (l.map fun i => sref (α i)).prod := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons, List.prod_cons, Units.val_mul, ih]; rfl
  obtain ⟨l, hn, hl, rfl⟩ := hc
  obtain ⟨t, hm, ht, rfl⟩ := hq
  rw [← hprod, ← hprod, orderOf_units, orderOf_units]
  apply word_order_independent hli hunit hang D f _ l t hn hm hl ht
  intro i _ j _ hij hne
  have horth : ⟪α i, α j⟫ = 0 := by by_contra hh; exact hne ⟨hij, hh⟩
  exact Units.ext (sref_comm (hunit i) (hunit j) horth).eq

omit [DecidableEq ι] in
theorem positive_not_negative {D : Finset ι} (hli : LinearIndependent ℝ α)
    (hunit : ∀ i, ‖α i‖ = 1) {a : V} (hp : IsPosRootIn α D a) : ¬ IsPosRootIn α D (-a) := by
  intro hn
  obtain ⟨⟨g, hg, i, _, he⟩, f, hf, hpos⟩ := hp
  obtain ⟨_, t, ht, hneg⟩ := hn
  have hs : ∑ j ∈ D, f j • α j = ∑ j ∈ D, (-t j) • α j := by
    simp only [neg_smul, Finset.sum_neg_distrib, ← hf, ← ht, neg_neg]
  have hzero : a = 0 := by
    rw [hf]
    apply Finset.sum_eq_zero
    intro j hj
    have hcoeff := linearIndependent_iff'ₛ.mp hli D f (fun j => -t j) hs j hj
    have hf0 : f j = 0 := by linarith [hpos j hj, hneg j hj]
    simp [hf0]
  have hi0 : α i = 0 := inW_injective hunit hg (by rw [← he, hzero, map_zero])
  simpa [hi0] using hunit i

theorem fixed_by_colour_iff {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1) (a : V) :
    ((Y.toList.map fun i => sref (α i)).prod) a = a ↔ ∀ i ∈ D, i ∉ X → ⟪a, α i⟫ = 0 := by
  obtain ⟨hD, hd, _, _⟩ := hcol
  constructor
  · intro ha i hi hix
    have hy : i ∈ Y := (Finset.mem_union.mp (hD.symm ▸ hi)).resolve_left hix
    rw [real_inner_comm]
    exact word_fixed_orthogonal Y.toList Y.nodup_toList hli hunit ha i (by simpa using hy)
  · intro ho
    apply word_fixed
    intro i hi
    have hy : i ∈ Y := by simpa using hi
    have hz := ho i (hD ▸ Finset.mem_union_right X hy) (fun hx => Finset.disjoint_left.mp hd hx hy)
    rw [real_inner_comm] at hz
    simp [sref, hz]

/-- For an even bipartite orbit table, select the positive root at one of
the two opposite quarter phases for each eligible opposition-fixed label. -/
theorem even_root_indexing {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (seed : ι → V) (τ : ι → ι) {h : ℕ} (hpos : 0 < h) (heven : h % 2 = 0) :
    let sx := (X.toList.map fun i => sref (α i)).prod
    let sy := (Y.toList.map fun i => sref (α i)).prod
    let q := sy * sx
    let e := fun i => if i ∈ X then 1 else 0
    let S := (if h % 4 = 0 then Y else X).filter (fun i => τ i = i)
    (∀ i ∈ D, τ i ∈ D) →
    (∀ i ∈ D, (q ^ e i) (sy (seed i)) = -seed i) →
    (∀ i ∈ D, (q ^ (h / 2)) (seed (τ i)) = -seed i) →
    (∀ i ∈ D, ∀ j ∈ D, ∀ k l : ℕ,
      ((q ^ k) (seed i) = (q ^ l) (seed j)) ↔ i = j ∧ k % h = l % h) →
    (∀ a, (IsPosRootIn α D a ∨ IsPosRootIn α D (-a)) ↔
      ∃ i ∈ D, ∃ k < h, a = (q ^ k) (seed i)) →
    ∃ root : ι → V, Set.InjOn root (S : Set ι) ∧
      root '' (S : Set ι) = {a : V | IsPosRootIn α D a ∧ ∀ k ∈ D, k ∉ X → ⟪a, α k⟫ = 0} ∧
      ∀ i ∈ S, root i = (q ^ (h/4)) (seed i) ∨ root i = -((q ^ (h/4)) (seed i)) := by
  classical
  intro sx sy q e S hτ hflip hopp horb hcover
  have he (i : ι) : e i ≤ 1 := by dsimp only [e]; split <;> decide
  have hx2 : sx * sx = 1 := by simpa only [pow_two] using colour_square X hunit hcol.2.2.1
  have hy2 : sy * sy = 1 := by simpa only [pow_two] using colour_square Y hunit hcol.2.2.2
  have hphase := fixed_root_phase sx sy hx2 hy2 D seed τ e hpos heven (fun i _ => he i)
    hτ hflip hopp horb
  have hS (i : ι) : i ∈ S ↔ i ∈ D ∧ τ i = i ∧ e i = h / 2 % 2 := by
    have hD := hcol.1
    have hdis := Finset.disjoint_left.mp hcol.2.1
    by_cases hmod : h % 4 = 0
    · have ht : h / 2 % 2 = 0 := by omega
      by_cases hix : i ∈ X <;> simp [S, e, hmod, ht, ← hD, hix]
      grind
    · have ht : h / 2 % 2 = 1 := by omega
      by_cases hix : i ∈ X <;> simp [S, e, hmod, ht, ← hD, hix]
  let b (i : ι) := (q ^ (h / 4)) (seed i)
  let root (i : ι) := if IsPosRootIn α D (b i) then b i else -b i
  have hb (i : ι) : root i = b i ∨ root i = -b i := by dsimp [root]; split <;> tauto
  have hpositive (i : ι) (hi : i ∈ D) : IsPosRootIn α D (root i) := by
    have hp := (hcover (b i)).mpr ⟨i, hi, h/4, by omega, rfl⟩
    dsimp only [root]
    split <;> tauto
  have hhalf (i : ι) (hi : i ∈ S) : (q ^ (h/4 + h/2)) (seed i) = -b i := by
    obtain ⟨hid, ht, _⟩ := (hS i).mp hi
    have hh := hopp i hid
    rw [ht] at hh
    rw [pow_add, Module.End.mul_apply, hh, map_neg]
  have hindex (i : ι) (hi : i ∈ S) : ∃ k, root i = (q ^ k) (seed i) := by
    rcases hb i with h1 | h2
    · exact ⟨h/4, h1⟩
    · exact ⟨h/4 + h/2, h2.trans (hhalf i hi).symm⟩
  refine ⟨root, ?_, ?_, fun i _ => hb i⟩
  · intro i hi j hj hij
    obtain ⟨k, hki⟩ := hindex i hi
    obtain ⟨l, hlj⟩ := hindex j hj
    exact ((horb i ((hS i).mp hi).1 j ((hS j).mp hj).1 k l).mp (hki.symm.trans (hij.trans hlj))).1
  · ext a
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hid, ht, hc⟩ := (hS i).mp hi
      refine ⟨hpositive i hid, (fixed_by_colour_iff hcol hli hunit _).mp ?_⟩
      have hh : sy (b i) = b i := (hphase i hid (h/4) (by omega)).mpr ⟨ht, hc, Or.inl rfl⟩
      change sy (root i) = root i
      rcases hb i with h1 | h2
      · rw [h1, hh]
      · rw [h2, map_neg, hh]
    · rintro ⟨hp, ho⟩
      obtain ⟨i, hid, k, hk, rfl⟩ := (hcover a).mp (Or.inl hp)
      obtain ⟨ht, hc, hkm⟩ := (hphase i hid k hk).mp ((fixed_by_colour_iff hcol hli hunit _).mpr ho)
      have hi := (hS i).mpr ⟨hid, ht, hc⟩
      refine ⟨i, hi, ?_⟩
      rcases hkm with rfl | rfl
      · simp [root, hp, b]
      · rw [hhalf i hi] at hp ⊢
        exact ite_eq_right (fun h => positive_not_negative hli hunit h hp)

/-- Fundamental weights in the parabolic span, normalized by pairing with
the coroots 2αᵢ. This construction works in an arbitrary ambient space. -/
theorem exists_parabolic_weights (D : Finset ι) (hli : LinearIndependent ℝ α) :
    ∃ weight : ι → V, (∀ i ∈ D, weight i ∈ Submodule.span ℝ (α '' (D : Set ι))) ∧
      ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0 := by
  classical
  let vec : D → V := fun i => α i
  have hind : LinearIndependent ℝ vec := hli.comp _ Subtype.val_injective
  let P := Submodule.span ℝ (Set.range vec)
  let b : Module.Basis D ℝ P := Module.Basis.span hind
  let _ : FiniteDimensional ℝ P := Module.Finite.of_basis b
  let ω (i : D) : P := (InnerProductSpace.toDual ℝ P).symm ((b.coord i).toContinuousLinearMap)
  let weight (i : ι) : V := if hi : i ∈ D then (1/2 : ℝ) • (ω ⟨i, hi⟩ : V) else 0
  have hr : Set.range vec = α '' (D : Set ι) := by ext x; simp [vec]
  refine ⟨weight, ?_, ?_⟩
  · intro i hi
    simp only [weight, dite_eq_left hi, ← hr]
    exact Submodule.smul_mem _ _ (ω ⟨i, hi⟩).property
  · intro i hi j hj
    let ii : D := ⟨i, hi⟩
    let jj : D := ⟨j, hj⟩
    have hp : ⟪ω ii, b jj⟫ = (b.coord ii) (b jj) := InnerProductSpace.toDual_symm_apply
    have hb : (b jj : V) = α j := Module.Basis.coe_span_apply hind jj
    change ⟪(ω ii : V), (b jj : V)⟫ = _ at hp
    rw [hb, real_inner_comm] at hp
    simp only [weight, dite_eq_left hi, real_inner_smul_right]
    change (1/2 : ℝ) * ⟪α j, (ω ii : V)⟫ = _
    rw [hp]
    by_cases hij : j = i
    · subst j
      simp [ii, jj]
    · have hsub : ii ≠ jj := fun h => hij (congrArg Subtype.val h).symm
      simp [hij, hsub]

omit [DecidableEq ι] in
theorem inW_inner {D : Set ι} {w : Module.End ℝ V} (hw : InW α D w)
    (hunit : ∀ i, ‖α i‖ = 1) (x y : V) : ⟪w x, w y⟫ = ⟪x, y⟫ := by
  have hrefl (i : ι) (u v : V) : ⟪sref (α i) u, sref (α i) v⟫ = ⟪u, v⟫ := by
    simp only [sref_apply_unit (hunit i), inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit i, one_pow]
    rw [real_inner_comm u (α i)]
    ring
  obtain ⟨l, hl, rfl⟩ := hw
  clear hl
  induction l with
  | nil => rfl
  | cons i l ih => simpa only [List.map_cons, List.prod_cons, Module.End.mul_apply, hrefl] using ih

/-- At a label fixed by opposition the longest element negates its
fundamental weight, including when the ambient representation has a
nontrivial orthogonal complement. -/
theorem opposition_negates_weight {D : Finset ι} {w0 : Module.End ℝ V} {τ : ι → ι}
    (hw : InW α D w0) (hτ : IsOppositionAuto α D w0 τ)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1) {i : ι} (hi : i ∈ D)
    (hfix : τ i = i) {ω : V} (hω : ω ∈ Submodule.span ℝ (α '' (D : Set ι)))
    (hwgt : ∀ j ∈ D, ⟪α j, ω⟫ = if j = i then (1/2 : ℝ) else 0) : w0 ω = -ω := by
  have hτinj {a b : ι} (ha : a ∈ D) (hb : b ∈ D) (hh : τ a = τ b) : a = b := by
    apply hli.injective
    apply inW_injective hunit hw
    exact neg_injective ((hτ.2 a ha).trans ((congrArg α hh).trans (hτ.2 b hb).symm))
  let p (a : D) : D := ⟨τ a, hτ.1 a a.property⟩
  have hsur : Function.Surjective p := Finite.surjective_of_injective (fun a b hh =>
    Subtype.ext (hτinj a.property b.property (congrArg Subtype.val hh)))
  have ho (j : ι) (hj : j ∈ D) : ⟪α j, w0 ω + ω⟫ = 0 := by
    obtain ⟨k, hk⟩ := hsur ⟨j, hj⟩
    have hkj : τ k = j := congrArg Subtype.val hk
    have he : ⟪α j, w0 ω⟫ = -⟪α k, ω⟫ := by
      rw [← hkj, ← hτ.2 k k.property, inner_neg_left, inW_inner hw hunit]
    rw [inner_add_right, he, hwgt j hj, hwgt k k.property]
    by_cases hh : (k : ι) = i
    · have hj' : j = i := hkj.symm.trans ((congrArg τ hh).trans hfix)
      simp [hh, hj']
    · have hj' : j ≠ i := fun he => hh (hτinj k.property hi (hkj.trans (he.trans hfix.symm)))
      simp [hh, hj']
  have hz : ∀ z ∈ Submodule.span ℝ (α '' (D : Set ι)), ⟪z, w0 ω + ω⟫ = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact ho j hj
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul r x _ hx => simp [real_inner_smul_left, hx]
  have hm : w0 ω ∈ Submodule.span ℝ (α '' (D : Set ι)) := by
    obtain ⟨l, hl, he⟩ := hw
    have h := word_sub_mem_span (D : Set ι) l hunit hl ω
    rw [← he] at h
    simpa only [sub_add_cancel] using Submodule.add_mem _ h hω
  exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp (hz _ (Submodule.add_mem _ hm hω)))

theorem weight_seed_flip {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
    (hunit : ∀ i, ‖α i‖ = 1)
    (weight : ι → V) (hwgt : ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0) :
    let sx := (X.toList.map fun i => sref (α i)).prod
    let sy := (Y.toList.map fun i => sref (α i)).prod
    let q := sy * sx
    let seed := fun i => weight i - q (weight i)
    ∀ i ∈ D, (q ^ (if i ∈ X then (1 : ℕ) else 0)) (sy (seed i)) = -(seed i) := by
  intro sx sy q seed i hi
  have hXD : X ⊆ D := hcol.1 ▸ Finset.subset_union_left
  have hYD : Y ⊆ D := hcol.1 ▸ Finset.subset_union_right
  have hstill (T : Finset ι) (hTD : T ⊆ D) {i : ι} (hi : i ∈ D) (hout : i ∉ T) :
      ((T.toList.map fun j => sref (α j)).prod) (weight i) = weight i := by
    apply word_fixed
    intro j hj
    have hj' : j ∈ T := by simpa using hj
    have hne : j ≠ i := fun heq => hout (heq ▸ hj')
    simp [sref, hwgt i hi j (hTD hj'), hne]
  have hx2 : sx * sx = 1 := by simpa only [pow_two] using colour_square X hunit hcol.2.2.1
  have hy2 : sy * sy = 1 := by simpa only [pow_two] using colour_square Y hunit hcol.2.2.2
  have hcancel : sy (q (weight i)) = sx (weight i) :=
    DFunLike.congr_fun hy2 (sx (weight i))
  by_cases hix : i ∈ X
  · have hsy : sy (weight i) = weight i :=
      hstill Y hYD hi (Finset.disjoint_left.mp hcol.2.1 hix)
    have hqsx : q (sx (weight i)) = weight i := by
      exact (congrArg sy (DFunLike.congr_fun hx2 (weight i))).trans hsy
    simp [hix, seed, map_sub, hcancel, hsy, hqsx]
  · have hsx : sx (weight i) = weight i := hstill X hXD hi hix
    have hq : q (weight i) = sy (weight i) := by simp only [q, Module.End.mul_apply, hsx]
    have hsysy : sy (sy (weight i)) = weight i := DFunLike.congr_fun hy2 (weight i)
    simp only [hix, ite_false, pow_zero, Module.End.one_apply, seed, hq, map_sub, hsysy, neg_sub]

/-- The even formula from the bipartite root orbit theorem, its half-turn
action, and the chamber stabilizer theorem for the fundamental weights. -/
theorem even_nMax_of_bipartite_orbits {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (w0 v : Module.End ℝ V) (τ : ι → ι) (hw0 : InW α D w0) (hτ : IsOppositionAuto α D w0 τ)
    (weight : ι → V) (hspan : ∀ i ∈ D, weight i ∈ Submodule.span ℝ (α '' (D : Set ι)))
    (hwgt : ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0)
    (hstab : ∀ (I : Finset ι) (_ : I ⊆ D) (w : Module.End ℝ V) (_ : ConjIn α D v w),
      InW α ((D \ I : Finset ι) : Set ι) (w0 * w) ↔ ∀ i ∈ I, (w0 * w) (weight i) = weight i) :
    let sx := (X.toList.map fun i => sref (α i)).prod
    let sy := (Y.toList.map fun i => sref (α i)).prod
    let q := sy * sx
    let h := orderOf q
    let seed := fun i => weight i - q (weight i)
    0 < h → h % 2 = 0 →
    (∀ i ∈ D, (q ^ (h/2)) (seed (τ i)) = -seed i) →
    (∀ i ∈ D, ∀ j ∈ D, ∀ k l : ℕ,
      ((q ^ k) (seed i) = (q ^ l) (seed j)) ↔ i = j ∧ k % h = l % h) →
    (∀ a, (IsPosRootIn α D a ∨ IsPosRootIn α D (-a)) ↔
      ∃ i ∈ D, ∃ k < h, a = (q ^ k) (seed i)) →
    nMax α D X v = FStar α D w0 v ((if h % 4 = 0 then Y else X).filter (fun i => τ i = i)) := by
  classical
  intro sx sy q h seed hpos heven hhalf horb hcover
  have hXD : X ⊆ D := hcol.1 ▸ Finset.subset_union_left
  have hYD : Y ⊆ D := hcol.1 ▸ Finset.subset_union_right
  have hflip := weight_seed_flip hcol hunit weight hwgt
  obtain ⟨root, hinj, hroots, hray⟩ := even_root_indexing hcol hli hunit seed τ hpos heven
    hτ.1 hflip hhalf horb hcover
  let S := (if h % 4 = 0 then Y else X).filter (fun i => τ i = i)
  have hSD : S ⊆ D := by
    intro i hi
    have ht := (Finset.mem_filter.mp hi).1
    split at ht
    · exact hYD ht
    · exact hXD ht
  let m := h/4
  have hm : m ≤ h := by dsimp only [m]; omega
  have hleft : q ^ (h-m) * q ^ m = 1 := by rw [← pow_add, Nat.sub_add_cancel hm, pow_orderOf_eq_one]
  have hright : q ^ m * q ^ (h-m) = 1 := by rw [← pow_add, Nat.add_sub_of_le hm, pow_orderOf_eq_one]
  let g : V ≃ₗ[ℝ] V := { (q ^ m) with
    invFun := fun z => (q ^ (h-m)) z
    left_inv := fun z => DFunLike.congr_fun hleft z
    right_inv := fun z => DFunLike.congr_fun hright z }
  have hqW : InW α D q := by
    obtain ⟨l, _, hl, he⟩ := bipartite_is_coxeter hcol
    exact ⟨l, fun i hi => (hl i).mp hi, he⟩
  have hpowW (k : ℕ) : InW α D (q ^ k) := by
    induction k with
    | zero => exact ⟨[], by simp, by simp⟩
    | succ k ih => rw [pow_succ]; exact inW_mul ih hqW
  apply maxima_of_transported_weights D X S w0 v hli hunit hw0 root weight hinj hroots g
    (hpowW m) (hpowW (h-m))
  · intro i hi
    have hmem : root i ∈ root '' (S : Set ι) := ⟨i, hi, rfl⟩
    rw [hroots] at hmem
    obtain ⟨f, hf, _⟩ := hmem.1.2
    obtain ⟨z, hz⟩ : ∃ z, IsPartOn α D X (root i) z := ⟨_, f, hf, rfl⟩
    obtain ⟨r, hr, he⟩ : ∃ r : ℝ, r ≠ 0 ∧ root i = r • (q ^ m) (seed i) := by
      rcases hray i hi with he | he
      · exact ⟨1, one_ne_zero, by simpa only [one_smul] using he⟩
      · exact ⟨-1, by norm_num, by simpa only [neg_one_smul] using he⟩
    have heq := translated_weight_part hcol hli hunit (hspan i (hSD hi)) hz hmem.2 m r he
    exact ⟨2 * r, mul_ne_zero (by norm_num) hr, heq ▸ hz⟩
  · intro i hi
    exact opposition_negates_weight hw0 hτ hli hunit (hSD hi) (Finset.mem_filter.mp hi).2
      (hspan i (hSD hi)) (hwgt i (hSD hi))
  · exact fun I hI w hw => hstab I (hI.trans hSD) w hw

theorem simple_positive {D : Finset ι} {j : ι} (hj : j ∈ D) :
    IsPosRootIn α D (α j) := by
  refine ⟨⟨1, ⟨[], by simp, rfl⟩, j, hj, rfl⟩,
    fun k => if k = j then 1 else 0, ?_, ?_⟩
  · simp [ite_smul, hj]
  · intro k _
    by_cases hk : k = j <;> simp [hk]

theorem simple_wall_crossing {D : Finset ι} {j : ι} (hj : j ∈ D)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1) {a : V}
    (hpos : IsPosRootIn α D a) (hneg : IsPosRootIn α D (-(sref (α j) a))) : a = α j := by
  obtain ⟨⟨g, hg, i, _, hroot⟩, f, hf, hfpos⟩ := hpos
  obtain ⟨_, t, ht, htpos⟩ := hneg
  let r := 2 * ⟪α j, a⟫
  have heq : ∑ k ∈ D, (f k + t k) • α k = ∑ k ∈ D, (if k = j then r else 0) • α k := by
    calc
      _ = a + -(sref (α j) a) := by simp only [add_smul, Finset.sum_add_distrib, ← hf, ← ht]
      _ = r • α j := by rw [sref_apply_unit (hunit j)]; dsimp only [r]; abel
      _ = _ := by simp [ite_smul, hj]
  have hline : a = f j • α j := by
    rw [hf]
    apply Finset.sum_eq_single_of_mem j hj
    intro k hk hne
    have hz := linearIndependent_iff'ₛ.mp hli D (fun l => f l + t l)
      (fun l => if l = j then r else 0) heq k hk
    simp only [hne, ite_false] at hz
    have : f k = 0 := by linarith [hfpos k hk, htpos k hk]
    simp [this]
  have hnorm : ⟪a, a⟫ = 1 := by
    rw [hroot, inW_inner hg hunit, real_inner_self_eq_norm_sq, hunit, one_pow]
  rw [hline, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit] at hnorm
  have hm : (f j - 1) * (f j + 1) = 0 := by nlinarith
  have hz := (mul_eq_zero.mp hm).resolve_right (by linarith [hfpos j hj])
  have hj1 : f j = 1 := by linarith
  simpa only [hj1, one_smul] using hline

theorem crossing_in_word {D : Finset ι} (hli : LinearIndependent ℝ α)
    (hunit : ∀ i, ‖α i‖ = 1)
    (hsign : ∀ g, InW α D g → ∀ i ∈ D,
      IsPosRootIn α D (g (α i)) ∨ IsPosRootIn α D (-(g (α i))))
    (p : List ι) (hp : ∀ i ∈ p, i ∈ D) {i : ι} (hi : i ∈ D)
    (hbad : ¬ IsPosRootIn α D (((p.map fun j => sref (α j)).prod) (α i))) :
    ∃ a j t, p = a ++ j :: t ∧ ((t.map fun k => sref (α k)).prod) (α i) = α j := by
  induction p with
  | nil => exact (hbad (simple_positive hi)).elim
  | cons j p ih =>
    have hsub : ∀ k ∈ p, k ∈ D := fun k hk => hp k (List.mem_cons_of_mem _ hk)
    by_cases htail : IsPosRootIn α D (((p.map fun k => sref (α k)).prod) (α i))
    · have hw : InW α D (((j :: p).map fun k => sref (α k)).prod) := ⟨_, hp, rfl⟩
      have hn := (hsign _ hw i hi).resolve_left hbad
      exact ⟨[], j, p, rfl, simple_wall_crossing (hp j (by simp)) hli hunit htail hn⟩
    · obtain ⟨a, u, t, he, hact⟩ := ih hsub htail
      exact ⟨j :: a, u, t, by simp [he], hact⟩

omit [DecidableEq ι] in
theorem intertwine_reflection {D : Set ι} (hunit : ∀ i, ‖α i‖ = 1)
    {g : Module.End ℝ V} (hg : InW α D g) {i j : ι} (he : g (α i) = α j) :
    g * sref (α i) = sref (α j) * g := by
  ext x
  have hin : ⟪α j, g x⟫ = ⟪α i, x⟫ := he ▸ inW_inner hg hunit (α i) x
  simp only [Module.End.mul_apply, sref_apply_unit (hunit i), sref_apply_unit (hunit j),
    map_sub, map_smul, he, hin]

theorem positive_word {D : Finset ι} (hli : LinearIndependent ℝ α)
    (hunit : ∀ i, ‖α i‖ = 1)
    (hsign : ∀ g, InW α D g → ∀ i ∈ D,
      IsPosRootIn α D (g (α i)) ∨ IsPosRootIn α D (-(g (α i))))
    {w : Module.End ℝ V} (hw : InW α D w) :
    ∃ l : List ι, (∀ i ∈ l, i ∈ D) ∧ w = (l.map fun i => sref (α i)).prod ∧
      ∀ p i s, l = p ++ i :: s →
        IsPosRootIn α D (((p.map fun j => sref (α j)).prod) (α i)) := by
  classical
  let good (n : ℕ) := ∃ l : List ι, l.length = n ∧ (∀ i ∈ l, i ∈ D) ∧
    w = (l.map fun i => sref (α i)).prod
  have hex : ∃ n, good n := by
    obtain ⟨l, hl, he⟩ := hw
    exact ⟨l.length, l, rfl, hl, he⟩
  obtain ⟨l, hlen, hl, hprod⟩ := Nat.find_spec hex
  refine ⟨l, hl, hprod, ?_⟩
  intro p i s hs
  by_contra hbad
  have hsub : ∀ u ∈ p, u ∈ D := fun u hu => hl u (by rw [hs]; exact List.mem_append_left _ hu)
  obtain ⟨a, j, t, hp, he⟩ := crossing_in_word hli hunit hsign p hsub (hl i (by simp [hs])) hbad
  have htin : ∀ u ∈ t, u ∈ D := fun u hu => hsub u (by simp [hp, hu])
  have hswap := intertwine_reflection hunit (show InW α D ((t.map fun k => sref (α k)).prod) from
    ⟨t, htin, rfl⟩) he
  have hshort : good (a ++ t ++ s).length := by
    refine ⟨_, rfl, ?_, ?_⟩
    · intro u hu
      apply hl
      simp only [hs, hp, List.mem_append, List.mem_cons] at *
      tauto
    · rw [hprod, hs, hp]
      simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
      calc
        _ = (a.map fun k => sref (α k)).prod * (sref (α j) *
          (((t.map fun k => sref (α k)).prod * sref (α i)) * (s.map fun k => sref (α k)).prod)) := by
          simp only [mul_assoc]
        _ = _ := by rw [hswap]; simp only [mul_assoc, ← mul_assoc (sref (α j)) (sref (α j)),
          sref_square (hunit j), one_mul]
  have hmin := Nat.find_min' hex hshort
  rw [← hlen, hs, hp] at hmin
  simp at hmin

theorem sum_weights_positive {D : Finset ι} (weight : ι → V)
    (hwgt : ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0)
    (hunit : ∀ i, ‖α i‖ = 1) {a : V} (hp : IsPosRootIn α D a) :
    0 < ⟪∑ i ∈ D, weight i, a⟫ := by
  let ρ := ∑ i ∈ D, weight i
  have hρ (j : ι) (hj : j ∈ D) : ⟪ρ, α j⟫ = (1/2 : ℝ) := by
    rw [real_inner_comm]
    dsimp only [ρ]
    rw [inner_sum]
    calc
      _ = ∑ i ∈ D, (if j = i then (1/2 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun i hi => hwgt i hi j hj)
      _ = _ := by simp [hj]
  change 0 < ⟪ρ, a⟫
  obtain ⟨⟨g, hg, j, _, ha⟩, f, hf, hn⟩ := hp
  obtain ⟨k, hk, hfk⟩ : ∃ k ∈ D, 0 < f k := by
    by_contra! hz
    have ha0 : a = 0 := hf.trans (Finset.sum_eq_zero fun k hk => by
      rw [le_antisymm (hz k hk) (hn k hk), zero_smul])
    have hj0 : α j = 0 := inW_injective hunit hg (by rw [← ha, ha0, map_zero])
    simpa [hj0] using hunit j
  rw [hf, inner_sum]
  apply Finset.sum_pos'
  · intro u hu
    rw [real_inner_smul_right, hρ u hu]
    exact mul_nonneg (hn u hu) (by norm_num)
  · exact ⟨k, hk, by rw [real_inner_smul_right, hρ k hk]; positivity⟩

/-- Sign coherence for the actual reflection roots suffices for the
standard parabolic stabilizer criterion used in the even formula. -/
theorem weight_stabilizer_of_root_signs {D : Finset ι} (I : Finset ι) (hI : I ⊆ D)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hsign : ∀ g, InW α D g → ∀ i ∈ D,
      IsPosRootIn α D (g (α i)) ∨ IsPosRootIn α D (-(g (α i))))
    (weight : ι → V) (hwgt : ∀ i ∈ D, ∀ j ∈ D,
      ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0)
    {w : Module.End ℝ V} (hw : InW α D w) :
    InW α ((D \ I : Finset ι) : Set ι) w ↔ ∀ i ∈ I, w (weight i) = weight i := by
  classical
  constructor
  · rintro ⟨l, hl, rfl⟩ i hi
    apply word_fixed
    intro j hj
    obtain ⟨hjd, hji⟩ := Finset.mem_sdiff.mp (hl j hj)
    have hne : j ≠ i := fun he => hji (he ▸ hi)
    simp [sref, hwgt i (hI hi) j hjd, hne]
  · intro hfix
    let ρ := ∑ i ∈ D, weight i
    have hpositive (a : V) (hp : IsPosRootIn α D a) : 0 < ⟪ρ, a⟫ :=
      sum_weights_positive weight hwgt hunit hp
    obtain ⟨l, hl, he, hprefix⟩ := positive_word hli hunit hsign hw
    refine ⟨l, ?_, he⟩
    intro i hi
    refine Finset.mem_sdiff.mpr ⟨hl i hi, ?_⟩
    intro hiI
    let value (p : List ι) := ⟪ρ, ((p.map fun j => sref (α j)).prod) (weight i)⟫
    have hmon (s : List ι) : ∀ p, l = p ++ s →
        value l ≤ value p ∧ (i ∈ s → value l < value p) := by
      induction s with
      | nil =>
        intro p hp
        simp_all only [List.append_nil, List.not_mem_nil, false_implies, le_refl, and_self]
      | cons j s ih =>
        intro p hp
        have hnext := ih (p ++ [j]) (by simpa using hp)
        have hj : j ∈ D := hl j (by simp [hp])
        have hpos := hpositive _ (hprefix p j s hp)
        have hstep : value p - value (p ++ [j]) =
            if j = i then ⟪ρ, ((p.map fun k => sref (α k)).prod) (α j)⟫ else 0 := by
          simp only [value, List.map_append, List.prod_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply, sref_apply_unit (hunit j),
            hwgt i (hI hiI) j hj, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
          split <;> ring
        by_cases hji : j = i
        · subst j
          simp at hstep
          have hgt : value (p ++ [i]) < value p := by linarith
          exact ⟨hnext.1.trans hgt.le, fun _ => hnext.1.trans_lt hgt⟩
        · simp [hji] at hstep
          have hequal : value p = value (p ++ [j]) := by linarith
          rw [hequal]
          exact ⟨hnext.1, fun hm => hnext.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm hji))⟩
    have hstrict := (hmon l [] rfl).2 hi
    simp [value, ← he, hfix i hiI] at hstrict

omit [DecidableEq ι] in
theorem conjIn_mem {D : Set ι} (hunit : ∀ i, ‖α i‖ = 1)
    {v w : Module.End ℝ V} (hv : InW α D v) (hw : ConjIn α D v w) : InW α D w := by
  obtain ⟨g, hg, he⟩ := hw
  have hright : ∃ t, InW α D t ∧ g * t = 1 := by
    clear he
    obtain ⟨l, hl, rfl⟩ := hg
    induction l with
    | nil => exact ⟨1, ⟨[], by simp, rfl⟩, rfl⟩
    | cons i l ih =>
      obtain ⟨t, ht, hgt⟩ := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      have hi : InW α D (sref (α i)) := ⟨[i], by simpa using hl i (by simp), by simp⟩
      refine ⟨t * sref (α i), inW_mul ht hi, ?_⟩
      simp only [List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc (l.map _).prod t,
        hgt, one_mul, sref_square (hunit i)]
  obtain ⟨t, ht, hgt⟩ := hright
  have h := congrArg (fun f : Module.End ℝ V => f * t) he
  change (w * g) * t = (g * v) * t at h
  rw [mul_assoc w, hgt, mul_one] at h
  exact h ▸ inW_mul (inW_mul hg hv) ht

theorem parabolic_formula_of_root_orbits {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    {w0 c v : Module.End ℝ V} {τ : ι → ι} (hw0 : IsLongestIn α D w0)
    (hτ : IsOppositionAuto α D w0 τ) (hc : IsCoxeterElement α D c) (hv : InW α D v)
    (weight : ι → V) (hspan : ∀ i ∈ D, weight i ∈ Submodule.span ℝ (α '' (D : Set ι)))
    (hwgt : ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0)
    (hsign : ∀ g, InW α D g → ∀ i ∈ D,
      IsPosRootIn α D (g (α i)) ∨ IsPosRootIn α D (-(g (α i)))) :
    let sx := (X.toList.map fun i => sref (α i)).prod
    let sy := (Y.toList.map fun i => sref (α i)).prod
    let q := sy * sx
    let h := orderOf q
    let seed := fun i => weight i - q (weight i)
    0 < h →
    (∀ a, (IsPosRootIn α D a ∨ IsPosRootIn α D (-a)) ↔
      ∃ i ∈ D, ∃ k < h, a = (q ^ k) (seed i)) →
    (∀ i ∈ D, ∀ j ∈ D, ∀ k l : ℕ,
      ((q ^ k) (seed i) = (q ^ l) (seed j)) ↔ i = j ∧ k % h = l % h) →
    (h % 2 = 0 → ∀ i ∈ D, (q ^ (h/2)) (seed (τ i)) = -seed i) →
    (Odd (orderOf c) → nMax α D X v = 0) ∧
    (orderOf c % 4 = 0 → nMax α D X v = FStar α D w0 v (Y.filter fun i => τ i = i)) ∧
    (orderOf c % 4 = 2 → nMax α D X v = FStar α D w0 v (X.filter fun i => τ i = i)) := by
  classical
  intro sx sy q h seed hpos hcover horb hhalf
  have horder : orderOf c = h := coxeter_elements_same_order hli hunit hang hc (bipartite_is_coxeter hcol)
  rw [horder]
  constructor
  · intro hodd
    have hx2 : sx * sx = 1 := by simpa only [pow_two] using colour_square X hunit hcol.2.2.1
    have hy2 : sy * sy = 1 := by simpa only [pow_two] using colour_square Y hunit hcol.2.2.2
    have hnone (a : V) (hp : IsPosRootIn α D a) (ho : ∀ j ∈ D, j ∉ X → ⟪a, α j⟫ = 0) : False := by
      have ha : a ≠ 0 := fun he => positive_not_negative hli hunit hp (by simpa [he] using hp)
      have hfix := (fixed_by_colour_iff hcol hli hunit a).mpr ho
      obtain ⟨i, hi, k, _, rfl⟩ := (hcover a).mp (Or.inl hp)
      have hs : seed i ≠ 0 := fun he => ha (by rw [he, map_zero])
      have hh := DFunLike.congr_fun (bipartite_power_reverse sx sy hx2 hy2 k) (seed i)
      change (q ^ k) (sy ((q ^ k) (seed i))) = sy (seed i) at hh
      rw [hfix, ← Module.End.mul_apply, ← pow_add] at hh
      let e := if i ∈ X then 1 else 0
      have hf : (q ^ e) (sy (seed i)) = -(seed i) := weight_seed_flip hcol hunit weight hwgt i hi
      apply odd_orbit_ne_neg q hodd hs (e + (k+k)) 0
      simp only [pow_add q e (k+k), Module.End.mul_apply, hh, hf, pow_zero, Module.End.one_apply]
    apply Nat.eq_zero_of_le_zero
    apply csSup_le'
    rintro n ⟨w, hw, rfl⟩
    unfold NCount
    have he : {a : V | IsPosRootIn α D a ∧
        (∀ k ∈ D, k ∉ (X : Set ι) → ⟪a, α k⟫ = 0) ∧
        ∀ z, IsPartOn α D X a z → w z = -z} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun a ha => hnone a ha.1 ha.2.1)
    rw [he, Set.ncard_empty]
  · have hval (hev : h % 2 = 0) : nMax α D X v =
        FStar α D w0 v ((if h % 4 = 0 then Y else X).filter fun i => τ i = i) :=
      even_nMax_of_bipartite_orbits hcol hli hunit w0 v τ hw0.1 hτ
        weight hspan hwgt (fun I hI w hw => weight_stabilizer_of_root_signs I hI hli hunit hsign
          weight hwgt (inW_mul hw0.1 (conjIn_mem hunit hv hw))) hpos hev (hhalf hev) horb hcover
    constructor
    · intro hh
      simpa [hh] using hval (by omega)
    · intro hh
      have hne : h % 4 ≠ 0 := by omega
      simpa [hne] using hval (by omega)

theorem finite_positive_roots {D : Finset ι} {w0 : Module.End ℝ V}
    (hw0 : IsLongestIn α D w0) (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hsign : ∀ g, InW α D g → ∀ i ∈ D,
      IsPosRootIn α D (g (α i)) ∨ IsPosRootIn α D (-(g (α i)))) :
    {a | IsPosRootIn α D a}.Finite := by
  have hinv (l : List ι) (hl : ∀ i ∈ l, i ∈ D) :
      {a | IsPosRootIn α D a ∧ ¬ IsPosRootIn α D (((l.map fun i => sref (α i)).prod) a)}.Finite := by
    induction l with
    | nil => simp
    | cons j l ih =>
      let t := (l.map fun i => sref (α i)).prod
      have hl' : ∀ i ∈ l, i ∈ D := fun i hi => hl i (List.mem_cons_of_mem _ hi)
      have htW : InW α D t := ⟨l, hl', rfl⟩
      have hh := (Set.finite_singleton (α j)).preimage (inW_injective hunit htW).injOn
      apply ((ih hl').union hh).subset
      rintro a ⟨hp, hn⟩
      by_cases ht : IsPosRootIn α D (t a)
      · right
        obtain ⟨⟨g, hg, i, hi, he⟩, _⟩ := hp
        have hg' : InW α D (((j :: l).map fun k => sref (α k)).prod * g) :=
          inW_mul ⟨_, hl, rfl⟩ hg
        have hs := hsign _ hg' i hi
        rw [Module.End.mul_apply, ← he] at hs
        exact simple_wall_crossing (hl j (by simp)) hli hunit ht (hs.resolve_left hn)
      · exact Or.inl ⟨hp, ht⟩
  obtain ⟨⟨l, hl, he⟩, hlong⟩ := hw0
  apply (hinv l hl).subset
  intro a ha
  exact ⟨ha, fun hp => positive_not_negative hli hunit hp (he ▸ hlong a ha)⟩

theorem inW_eq_one_of_fixes {D : Finset ι} {g : Module.End ℝ V}
    (hunit : ∀ i, ‖α i‖ = 1) (hg : InW α D g) (hfix : ∀ i ∈ D, g (α i) = α i) : g = 1 := by
  ext x
  change g x = x
  have hm : g x - x ∈ Submodule.span ℝ (α '' (D : Set ι)) := by
    obtain ⟨l, hl, rfl⟩ := hg
    exact word_sub_mem_span (D : Set ι) l hunit hl x
  have hp : ∀ y ∈ Submodule.span ℝ (α '' (D : Set ι)), ⟪y, g x - x⟫ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      rw [inner_sub_right, ← hfix i hi, inW_inner hg hunit, hfix i hi, sub_self]
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul r x _ hx => simp [real_inner_smul_left, hx]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hp _ hm))

theorem finite_order_of_root_signs {D : Finset ι} {w0 g : Module.End ℝ V}
    (hw0 : IsLongestIn α D w0) (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hsign : ∀ w, InW α D w → ∀ i ∈ D,
      IsPosRootIn α D (w (α i)) ∨ IsPosRootIn α D (-(w (α i))))
    (hg : InW α D g) : 0 < orderOf g := by
  classical
  let R := {a | IsPosRootIn α D a ∨ IsPosRootIn α D (-a)}
  have hfin := finite_positive_roots hw0 hli hunit hsign
  have hR : R.Finite := hfin.union (hfin.preimage neg_injective.injOn)
  let _ : Fintype R := hR.fintype
  have hp (n : ℕ) : InW α D (g ^ n) := by
    induction n with
    | zero => exact ⟨[], by simp, by simp⟩
    | succ n ih => rw [pow_succ]; exact inW_mul ih hg
  let image (n : ℕ) (i : D) : R := ⟨(g ^ n) (α i), hsign _ (hp n) i i.property⟩
  obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite image
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm he.symm (by omega)
  have hdiff : g ^ (n-m) = 1 := by
    apply inW_eq_one_of_fixes hunit (hp (n-m))
    intro i hi
    have hh := congrArg (fun f : D → R => (f ⟨i, hi⟩ : V)) he
    change (g ^ m) (α i) = (g ^ n) (α i) at hh
    apply inW_injective hunit (hp m)
    rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact hh.symm
  exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨n - m, by omega, hdiff⟩).orderOf_pos

open CoxeterSystem

theorem alternating_root {i j : ι} {θ : ℝ} (hunit : ∀ k, ‖α k‖ = 1)
    (hangle : ⟪α i, α j⟫ = -Real.cos θ) (hs : Real.sin θ ≠ 0) (n : ℕ) :
    let r (k : ℕ) := Real.sin ((k : ℝ) * θ) / Real.sin θ
    (((alternatingWord i j n).map fun k => sref (α k)).prod) (α i) =
      if Even n then r (n + 1) • α i + r n • α j else r n • α i + r (n + 1) • α j := by
  intro r
  have hrec (k : ℕ) : r (k+2) = 2 * Real.cos θ * r (k+1) - r k := by
    dsimp only [r]
    push_cast
    rw [show ((k : ℝ) + 2) * θ = ((k : ℝ) + 1) * θ + θ by ring,
      show (k : ℝ) * θ = ((k : ℝ) + 1) * θ - θ by ring,
      Real.sin_add, Real.sin_sub]
    ring
  have hself (u : ι) : sref (α u) (α u) = -α u := by
    rw [sref_apply_unit (hunit u), real_inner_self_eq_norm_sq, hunit, one_pow, mul_one]
    module
  have hxy : sref (α i) (α j) = α j + (2 * Real.cos θ) • α i := by
    rw [sref_apply_unit (hunit i), hangle]
    module
  have hyx : sref (α j) (α i) = α i + (2 * Real.cos θ) • α j := by
    have hy : ⟪α j, α i⟫ = -Real.cos θ := by rwa [real_inner_comm]
    rw [sref_apply_unit (hunit j), hy]
    module
  induction n with
  | zero => simp [r, alternatingWord, hs]
  | succ n ih =>
    rw [alternatingWord_succ', List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
    by_cases he : Even n
    · have hn : ¬ Even (n+1) := by simp only [Nat.even_iff] at he ⊢; omega
      simp only [he, hn, ite_true, ite_false, map_add, map_smul, hself, hyx]
      rw [hrec]
      module
    · have hn : Even (n+1) := by simp only [Nat.even_iff] at he ⊢; omega
      simp only [he, hn, ite_true, ite_false, map_add, map_smul, hself, hxy]
      rw [hrec]
      module

theorem alternating_braid {i j : ι} {m : ℕ} (hm : 2 ≤ m)
    (hunit : ∀ k, ‖α k‖ = 1)
    (hangle : ⟪α i, α j⟫ = -Real.cos (Real.pi / m)) :
    ((alternatingWord i j m).map fun k => sref (α k)).prod =
    ((alternatingWord j i m).map fun k => sref (α k)).prod := by
  let θ := Real.pi / (m : ℝ)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hπ : θ < Real.pi := div_lt_self Real.pi_pos hm1
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ hπ
  let k := m-1
  have hsucc : k+1 = m := by dsimp only [k]; omega
  have htime : (m : ℝ) * θ = Real.pi := by dsimp only [θ]; field_simp
  have hprev : (k : ℝ) * θ = Real.pi - θ := by
    have hh : (k : ℝ) + 1 = m := by exact_mod_cast hsucc
    rw [← hh] at htime
    linarith
  let a := if Even k then j else i
  have hx : (((alternatingWord i j k).map fun u => sref (α u)).prod) (α i) = α a := by
    have hh := alternating_root hunit (θ := θ) hangle hsin.ne' k
    dsimp only at hh
    rw [hsucc, htime, hprev, Real.sin_pi, Real.sin_pi_sub, div_self hsin.ne'] at hh
    by_cases he : Even k <;> simpa [he, a] using hh
  have hg : InW α Set.univ (((alternatingWord i j k).map fun u => sref (α u)).prod) :=
    ⟨_, by simp, rfl⟩
  have hc := intertwine_reflection hunit hg hx
  rw [← hsucc, alternatingWord_succ' i, alternatingWord_succ j, List.map_cons, List.prod_cons]
  simpa only [List.concat_eq_append, List.map_append, List.prod_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hc.symm

theorem alternating_mem {i j u : ι} {k : ℕ} (hu : u ∈ alternatingWord i j k) :
    u = i ∨ u = j := by
  induction k with
  | zero => simp [alternatingWord] at hu
  | succ k ih =>
    rw [alternatingWord_succ'] at hu
    rcases List.mem_cons.mp hu with hh | hh
    · split at hh <;> tauto
    · exact ih hh

theorem alternating_suffix (i j : ι) {m k : ℕ} (hm : m ≤ k) :
    ∃ p, alternatingWord i j k = p ++ alternatingWord i j m := by
  induction k, hm using Nat.le_induction with
  | base => exact ⟨[], rfl⟩
  | succ k hk ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨_ :: p, by rw [alternatingWord_succ', hp]; rfl⟩

/-- The length-m braid prevents an alternating suffix of length at least m
from being followed by its next letter in a shortest word of its parity. -/
theorem alternating_length_bound {D : Finset ι} {i j : ι} (hi : i ∈ D) (hj : j ∈ D)
    {m : ℕ} (hm : 2 ≤ m) (hunit : ∀ k, ‖α k‖ = 1) (hang : ⟪α i, α j⟫ = -Real.cos (Real.pi / m))
    (p : List ι) (hp : ∀ u ∈ p, u ∈ D) (k : ℕ) :
    let word := p ++ alternatingWord i j k ++ [i]
    (∀ t : List ι, (∀ u ∈ t, u ∈ D) →
      (t.map fun u => sref (α u)).prod = (word.map fun u => sref (α u)).prod →
      t.length % 2 = word.length % 2 → word.length ≤ t.length) → k < m := by
  intro word hred
  by_contra! hle
  obtain ⟨a, ha⟩ := alternating_suffix i j hle
  let b := alternatingWord i j (m-1)
  have hb : alternatingWord j i m = b ++ [i] := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), alternatingWord_succ]
    exact List.concat_eq_append ..
  have hbr := alternating_braid hm hunit hang
  have hlen := congrArg List.length ha
  simp only [length_alternatingWord, List.length_append] at hlen
  have hshort := hred (p ++ a ++ b) (by
      intro u hu
      rcases List.mem_append.mp hu with hpa | hbu
      · rcases List.mem_append.mp hpa with hpu | hau
        · exact hp u hpu
        · have := alternating_mem (show u ∈ alternatingWord i j k by simp [ha, hau])
          exact this.elim (fun eq => eq ▸ hi) (fun eq => eq ▸ hj)
      · exact (alternating_mem hbu).elim (fun eq => eq ▸ hi) (fun eq => eq ▸ hj)) (by
      dsimp only [word]
      simp only [ha, List.map_append, List.prod_append, hbr, hb, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      simp only [mul_assoc, sref_square (hunit i), mul_one]) (by
      simp only [word, b, List.length_append, List.length_cons, List.length_nil, length_alternatingWord]
      omega)
  simp only [word, b, List.length_append, List.length_cons, List.length_nil, length_alternatingWord] at hshort
  omega

theorem extend_positive_alternating {D : Finset ι} {i j : ι} (hi : i ∈ D)
    {m k : ℕ} (hm : 2 ≤ m) (hk : k < m) (hunit : ∀ u, ‖α u‖ = 1)
    (hang : ⟪α i, α j⟫ = -Real.cos (Real.pi / m))
    {p g : Module.End ℝ V} (hg : InW α D g)
    (he : g = p * ((alternatingWord i j k).map fun u => sref (α u)).prod)
    (hpi : IsPosRootIn α D (p (α i))) (hpj : IsPosRootIn α D (p (α j))) :
    IsPosRootIn α D (g (α i)) := by
  let θ := Real.pi / (m : ℝ)
  let r (l : ℕ) := Real.sin ((l : ℝ) * θ) / Real.sin θ
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hπ : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ hπ
  have htime : (m : ℝ) * θ = Real.pi := by dsimp only [θ]; field_simp
  have hnon (l : ℕ) (hl : l ≤ m) : 0 ≤ r l := by
    apply div_nonneg _ hsin.le
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hθ.le).trans_eq htime
  obtain ⟨f, hf, hfp⟩ := hpi.2
  obtain ⟨t, ht, htp⟩ := hpj.2
  have hcomb (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      ∃ c : ι → ℝ, x • p (α i) + y • p (α j) = ∑ u ∈ D, c u • α u ∧ ∀ u ∈ D, 0 ≤ c u := by
    refine ⟨fun u => x * f u + y * t u, ?_, fun u hu => add_nonneg (mul_nonneg hx (hfp u hu))
      (mul_nonneg hy (htp u hu))⟩
    simp [hf, ht, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
  refine ⟨⟨g, hg, i, hi, rfl⟩, ?_⟩
  have hroot := alternating_root hunit (θ := θ) hang hsin.ne' k
  change _ = if Even k then r (k+1) • α i + r k • α j else r k • α i + r (k+1) • α j at hroot
  rw [he, Module.End.mul_apply, hroot]
  split
  · rw [map_add, map_smul, map_smul]
    exact hcomb _ _ (hnon _ (by omega)) (hnon _ hk.le)
  · rw [map_add, map_smul, map_smul]
    exact hcomb _ _ (hnon _ hk.le) (hnon _ (by omega))

/-- Root sign coherence in the concrete reflection representation. Strip a
maximal alternating suffix from a shortest word of a given parity. The
two-generator sine formula has nonnegative coefficients before the braid. -/
theorem root_signs_of_angles (D : Finset ι) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m)) :
    ∀ g, InW α D g → ∀ i ∈ D, IsPosRootIn α D (g (α i)) ∨ IsPosRootIn α D (-(g (α i))) := by
  classical
  let E (l : List ι) := (l.map fun j => sref (α j)).prod
  let inside (l : List ι) := ∀ u ∈ l, u ∈ D
  let R (l : List ι) := ∀ t, inside t → E t = E l → t.length % 2 = l.length % 2 → l.length ≤ t.length
  have app (p t) : E (p ++ t) = E p * E t := by simp [E]
  have single (i) : E [i] = sref (α i) := by simp [E]
  have both {p t : List ι} (hp : inside p) (ht : inside t) : inside (p ++ t) :=
    fun u hu => (List.mem_append.mp hu).elim (hp u) (ht u)
  have one {i : ι} (hi : i ∈ D) : inside [i] := by simpa [inside] using hi
  have transfer {l t : List ι} (hr : R l) (he : E l = E t) (hn : l.length = t.length) : R t := by
    intro u hu heu hn'
    exact hn ▸ hr u hu (heu.trans he.symm) (hn ▸ hn')
  have shortestPrefix (p t : List ι) (ht : inside t) (hr : R (p ++ t)) : R p := by
    intro u hu he hn
    have hh := hr (u ++ t) (both hu ht) (by rw [app, app, he])
      (by simp [Nat.add_mod, hn])
    simpa using hh
  have strip (p : List ι) (i : ι) (hi : i ∈ D) (hr : R p) (hbad : ¬ R (p ++ [i])) :
      ∃ t, inside t ∧ E p = E t * sref (α i) ∧ p.length = t.length + 1 := by
    simp only [R, not_forall, not_le] at hbad
    obtain ⟨t, ht, het, hn, hlt⟩ := hbad
    rw [app, single] at het
    have he : E p = E t * sref (α i) := by rw [het, mul_assoc, sref_square (hunit i), mul_one]
    simp only [List.length_append, List.length_singleton] at hn hlt
    have hle := hr (t ++ [i]) (both ht (one hi)) (by rw [app, single, ← he])
      (by simp only [List.length_append, List.length_singleton]; omega)
    simp only [List.length_append, List.length_singleton] at hle
    exact ⟨t, ht, he, by omega⟩
  have asc (n : ℕ) : ∀ l : List ι, l.length = n → inside l → ∀ i ∈ D,
      R (l ++ [i]) → IsPosRootIn α D ((E l) (α i)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hlen hl i hi hri
      by_cases hnil : l = []
      · subst l
        exact simple_positive hi
      let j := l.getLast hnil
      let l₀ := l.dropLast
      have hl₀ : l₀ ++ [j] = l := List.dropLast_append_getLast hnil
      have hj : j ∈ D := hl j (by rw [← hl₀]; simp)
      have hl₀in : inside l₀ := fun u hu => hl u (by rw [← hl₀]; simp [hu])
      have hij : i ≠ j := by
        intro he
        have h := hri l₀ hl₀in (by rw [← hl₀, app, app, single, single, he, mul_assoc,
          sref_square (hunit j), mul_one]) (by rw [← hl₀, he]; simp)
        rw [← hl₀] at h
        simp at h
      obtain ⟨m, hm, hangle⟩ := hang i j hij
      simp only [hunit, one_mul, neg_one_mul] at hangle
      let A := alternatingWord i j
      have hinside (s) : inside (A s) := fun u hu =>
        (alternating_mem hu).elim (fun he => he ▸ hi) (fun he => he ▸ hj)
      let fits (s : ℕ) := ∃ p : List ι, inside p ∧ E l = E p * E (A s) ∧ l.length = p.length + s
      have h1 : fits 1 := by
        refine ⟨l₀, hl₀in, ?_, ?_⟩
        · conv_lhs => rw [← hl₀, app]
          rfl
        · conv_lhs => rw [← hl₀]
          simp
      have hlpos : 1 ≤ l.length := List.length_pos_iff.mpr hnil
      let k := Nat.findGreatest fits l.length
      have hkpos : 1 ≤ k := Nat.le_findGreatest hlpos h1
      obtain ⟨p, hp, hprod, hpk⟩ : fits k := Nat.findGreatest_spec hlpos h1
      have hE : E l = E (p ++ A k) := by rw [app, hprod]
      have hL : l.length = (p ++ A k).length := by simpa [A] using hpk
      have hrPA := transfer (shortestPrefix l [i] (one hi) hri) hE hL
      have hkm := alternating_length_bound hi hj hm hunit hangle p hp k
        (transfer hri (by rw [app, app, hE]) (by simp [hL, A, Nat.add_assoc]))
      have hrp := shortestPrefix p (A k) (hinside k) hrPA
      let d := k-1
      have hd : k = d+1 := by dsimp only [d]; omega
      let u := if Even d then j else i
      let z := if Even k then j else i
      have hsplit : A k = u :: A d :=
        (congrArg A hd).trans (alternatingWord_succ' i j d)
      have hzsplit : A (k+1) = z :: A k := alternatingWord_succ' i j k
      have huz : (u = i ∧ z = j) ∨ (u = j ∧ z = i) := by
        by_cases hed : Even d
        · have hek : ¬ Even k := by simp only [Nat.even_iff] at hed ⊢; omega
          simp [u, z, hed, hek]
        · have hek : Even k := by simp only [Nat.even_iff] at hed ⊢; omega
          simp [u, z, hed, hek]
      have hzin : z ∈ D := by
        rcases huz with ⟨_, he⟩ | ⟨_, he⟩
        · simpa only [he] using hj
        · simpa only [he] using hi
      have hru : R (p ++ [u]) := by
        apply shortestPrefix _ (A d) (hinside d)
        simpa only [hsplit, List.append_assoc, List.singleton_append] using hrPA
      have hrz : R (p ++ [z]) := by
        by_contra hbad
        obtain ⟨t, ht, he, hn⟩ := strip p z hzin hrp hbad
        have hf : fits (k+1) := by
          refine ⟨t, ht, ?_, by omega⟩
          rw [hprod, he, hzsplit, mul_assoc]
          rfl
        exact Nat.findGreatest_is_greatest (by omega : k < k+1) (by omega : k+1 ≤ l.length) hf
      have hp' := ih p.length (by omega) p rfl hp
      apply extend_positive_alternating hi hm hkm hunit hangle
        (show InW α D (E l) from ⟨l, hl, rfl⟩) hprod
      · apply hp' i hi
        rcases huz with ⟨he, _⟩ | ⟨_, he⟩
        · exact he ▸ hru
        · exact he ▸ hrz
      · apply hp' j hj
        rcases huz with ⟨_, he⟩ | ⟨he, _⟩
        · exact he ▸ hrz
        · exact he ▸ hru
  intro g hg i hi
  let fit (n : ℕ) := ∃ l : List ι, l.length = n ∧ inside l ∧ g = E l
  have hfit : ∃ n, fit n := by obtain ⟨l, hl, h⟩ := hg; exact ⟨_, l, rfl, hl, h⟩
  obtain ⟨l, hn, hl, he⟩ := Nat.find_spec hfit
  have hr : R l := fun t ht hEq _ => hn ▸ Nat.find_min' hfit ⟨t, rfl, ht, he.trans hEq.symm⟩
  by_cases hri : R (l ++ [i])
  · exact Or.inl (he ▸ asc l.length l rfl hl i hi hri)
  obtain ⟨t, ht, het, hnt⟩ := strip l i hi hr hri
  have hrt : R (t ++ [i]) := transfer hr (by rw [app, single, het]) (by simpa using hnt)
  have hp := asc t.length t rfl ht i hi hrt
  have hself : sref (α i) (α i) = -α i := by
    rw [sref_apply_unit (hunit i), real_inner_self_eq_norm_sq, hunit, one_pow, mul_one]; module
  right
  simpa only [he, het, Module.End.mul_apply, hself, map_neg, neg_neg] using hp

theorem inW_pow {D : Finset ι} {g : Module.End ℝ V} (hg : InW α D g) (k : ℕ) :
    InW α D (g ^ k) := by
  induction k with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ k ih => rw [pow_succ]; exact inW_mul ih hg

theorem signed_root_witness {D : Finset ι} (hunit : ∀ i, ‖α i‖ = 1) {a : V}
    (ha : IsPosRootIn α D a ∨ IsPosRootIn α D (-a)) :
    ∃ g, InW α D g ∧ ∃ i ∈ D, a = g (α i) := by
  rcases ha with hp | hn
  · exact hp.1
  obtain ⟨g, hg, i, hi, he⟩ := hn.1
  refine ⟨g * sref (α i), inW_mul hg ⟨[i], by simpa using hi, by simp⟩, i, hi, ?_⟩
  have hs : sref (α i) (α i) = -α i := by
    rw [sref_apply_unit (hunit i), real_inner_self_eq_norm_sq, hunit, one_pow, mul_one]
    module
  rw [Module.End.mul_apply, hs, map_neg, ← he, neg_neg]

theorem colour_weight {D S : Finset ι} (hS : S ⊆ D)
    (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ (diagram α).Adj i j)
    (hunit : ∀ i, ‖α i‖ = 1) (weight : ι → V)
    (hwgt : ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0)
    {i : ι} (hi : i ∈ D) :
    ((S.toList.map fun u => sref (α u)).prod) (weight i) =
      if i ∈ S then weight i - α i else weight i := by
  have hs (j : ι) (hj : j ∈ S) (hne : j ≠ i) : sref (α j) (weight i) = weight i := by
    simp [sref, hwgt i hi j (hS hj), hne]
  by_cases his : i ∈ S
  · rw [ite_eq_left his]
    obtain ⟨p, t, he⟩ := List.append_of_mem (show i ∈ S.toList by simpa using his)
    have hn := S.nodup_toList
    rw [he] at hn
    obtain ⟨_, hnt, hdis⟩ := List.nodup_append'.mp hn
    have ht (j : ι) (hj : j ∈ t) : j ∈ S := by
      rw [← Finset.mem_toList, he]; simp [hj]
    have hp (j : ι) (hj : j ∈ p) : j ∈ S := by
      rw [← Finset.mem_toList, he]; simp [hj]
    have hit := (List.nodup_cons.mp hnt).1
    have hip : i ∉ p := fun h => hdis h (List.mem_cons_self ..)
    have htfix := word_fixed t (weight i) (fun j hj => hs j (ht j hj) (fun eq => hit (eq ▸ hj)))
    have hpfix := word_fixed p (weight i) (fun j hj => hs j (hp j hj) (fun eq => hip (eq ▸ hj)))
    have hpα : ((p.map fun j => sref (α j)).prod) (α i) = α i := by
      apply word_fixed
      intro j hj
      have hz : ⟪α j, α i⟫ = 0 := by
        by_contra hh
        exact hind j (hp j hj) i his ⟨fun eq => hip (eq ▸ hj), hh⟩
      simp [sref, hz]
    have hsi : sref (α i) (weight i) = weight i - α i := by
      rw [sref_apply_unit (hunit i), hwgt i hi i hi]
      norm_num
    rw [he, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      Module.End.mul_apply, Module.End.mul_apply, htfix, hsi, map_sub, hpfix, hpα]
  · rw [ite_eq_right his]
    apply word_fixed
    intro j hj
    have hjs : j ∈ S := by simpa using hj
    exact hs j hjs (fun eq => his (eq ▸ hjs))

theorem colour_crossing {D S : Finset ι} (hS : S ⊆ D)
    (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ (diagram α).Adj i j)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hsign : ∀ w, InW α D w → ∀ i ∈ D,
      IsPosRootIn α D (w (α i)) ∨ IsPosRootIn α D (-(w (α i))))
    {a : V} (hp : IsPosRootIn α D a)
    (hneg : ¬ IsPosRootIn α D (((S.toList.map fun u => sref (α u)).prod) a)) :
    ∃ i ∈ S, a = α i := by
  suffices hh : ∀ l : List ι, l.Nodup → (∀ u ∈ l, u ∈ S) →
      ¬ IsPosRootIn α D (((l.map fun u => sref (α u)).prod) a) → ∃ i ∈ S, a = α i by
    exact hh S.toList S.nodup_toList (by simp) hneg
  intro l
  induction l with
  | nil => intro _ _ hn; exact (hn hp).elim
  | cons j l ih =>
    intro hn hsub hbad
    obtain ⟨hjnot, hnl⟩ := List.nodup_cons.mp hn
    have hs (u) (hu : u ∈ l) := hsub u (List.mem_cons_of_mem _ hu)
    have hjs := hsub j (List.mem_cons_self ..)
    let t := (l.map fun u => sref (α u)).prod
    by_cases htail : IsPosRootIn α D (t a)
    · obtain ⟨g, hg, i, hi, he⟩ := hp.1
      have hsW : InW α D (((j :: l).map fun u => sref (α u)).prod * g) :=
        inW_mul ⟨_, fun u hu => hS (hsub u hu), rfl⟩ hg
      have hsign' := hsign _ hsW i hi
      rw [Module.End.mul_apply, ← he] at hsign'
      have heq : t a = α j := simple_wall_crossing (hS hjs) hli hunit htail (hsign'.resolve_left hbad)
      have hfix : t (α j) = α j := by
        apply word_fixed
        intro u hu
        have hz : ⟪α u, α j⟫ = 0 := by
          by_contra hne
          exact hind u (hs u hu) j hjs ⟨fun he => hjnot (he ▸ hu), hne⟩
        simp [sref, hz]
      exact ⟨j, hjs, inW_injective hunit (show InW α D t from ⟨l, fun u hu => hS (hs u hu), rfl⟩)
        (heq.trans hfix.symm)⟩
    · exact ih hnl hs htail

theorem bipartite_seeds {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
    (hunit : ∀ i, ‖α i‖ = 1) (weight : ι → V)
    (hwgt : ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0) :
    let sx := (X.toList.map fun u => sref (α u)).prod
    let sy := (Y.toList.map fun u => sref (α u)).prod
    ∀ i ∈ D, weight i - (sy * sx) (weight i) = if i ∈ X then sy (α i) else α i := by
  intro sx sy i hi
  have hx : sx (weight i) = _ := colour_weight (hcol.1 ▸ Finset.subset_union_left)
    hcol.2.2.1 hunit weight hwgt hi
  have hy : sy (weight i) = _ := colour_weight (hcol.1 ▸ Finset.subset_union_right)
    hcol.2.2.2 hunit weight hwgt hi
  by_cases hix : i ∈ X
  · have hiy := Finset.disjoint_left.mp hcol.2.1 hix
    simp only [hix, hiy, ite_true, ite_false] at hx hy ⊢
    rw [Module.End.mul_apply, hx, map_sub, hy, sub_sub_cancel]
  · have hiy := (Finset.mem_union.mp (hcol.1.symm ▸ hi)).resolve_left hix
    simp only [hix, hiy, ite_true, ite_false] at hx hy ⊢
    rw [Module.End.mul_apply, hx, hy, sub_sub_cancel]

/-- Every signed root lies in a Coxeter orbit of (1-q)ωᵢ. A finite orbit
sums to zero and must pass from a negative root to a positive root; the
crossed simple wall determines its seed. -/
theorem bipartite_orbit_coverage {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hsign : ∀ w, InW α D w → ∀ i ∈ D,
      IsPosRootIn α D (w (α i)) ∨ IsPosRootIn α D (-(w (α i))))
    (weight : ι → V) (hwgt : ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0) :
    let sx := (X.toList.map fun u => sref (α u)).prod
    let sy := (Y.toList.map fun u => sref (α u)).prod
    let q := sy * sx
    let h := orderOf q
    let seed := fun i => weight i - q (weight i)
    0 < h → ∀ a, (IsPosRootIn α D a ∨ IsPosRootIn α D (-a)) ↔
      ∃ i ∈ D, ∃ k < h, a = (q ^ k) (seed i) := by
  classical
  intro sx sy q h seed hpos a
  have hX : X ⊆ D := hcol.1 ▸ Finset.subset_union_left
  have hY : Y ⊆ D := hcol.1 ▸ Finset.subset_union_right
  have hxW : InW α D sx := ⟨_, fun j hj => hX (by simpa using hj), rfl⟩
  have hyW : InW α D sy := ⟨_, fun j hj => hY (by simpa using hj), rfl⟩
  have hqW : InW α D q := inW_mul hyW hxW
  have hseed (i : ι) (hi : i ∈ D) : seed i = if i ∈ X then sy (α i) else α i :=
    bipartite_seeds hcol hunit weight hwgt i hi
  constructor
  · intro ha
    obtain ⟨g, hg, j, hj, hgj⟩ := signed_root_witness hunit ha
    let b (k : ℕ) := (q ^ k) a
    have hsignb (k : ℕ) : IsPosRootIn α D (b k) ∨ IsPosRootIn α D (-(b k)) := by
      have hh := hsign _ (inW_mul (inW_pow hqW k) hg) j hj
      simpa only [b, Module.End.mul_apply, ← hgj] using hh
    have hbmem (k : ℕ) : b k ∈ Submodule.span ℝ (α '' (D : Set ι)) := by
      obtain ⟨u, hu, i, hi, hei⟩ := signed_root_witness hunit (hsignb k)
      obtain ⟨l, hl, rfl⟩ := hu
      have hdiff := word_sub_mem_span (D : Set ι) l hunit hl (α i)
      rw [hei]
      have hm : α i ∈ Submodule.span ℝ (α '' (D : Set ι)) := Submodule.subset_span ⟨i, hi, rfl⟩
      simpa only [sub_add_cancel] using Submodule.add_mem _ hdiff hm
    let total := ∑ k ∈ Finset.range h, b k
    have htotal : total = 0 := by
      apply coxeter_difference_injective (bipartite_is_coxeter hcol) hli hunit
        (Submodule.sum_mem _ (fun k _ => hbmem k)) (Submodule.zero_mem _)
      have hfix : q total = total := by
        change q (∑ k ∈ Finset.range h, b k) = _
        rw [map_sum]
        have hstep (k : ℕ) : q (b k) = b (k+1) := by simp [b, pow_succ', Module.End.mul_apply]
        simp_rw [hstep]
        have ht := (Finset.sum_range_succ' b h).symm.trans (Finset.sum_range_succ b h)
        have hperiod : b h = b 0 := by simp [b, h, pow_orderOf_eq_one]
        rw [hperiod] at ht
        exact add_right_cancel ht
      change total - q total = 0 - q 0
      rw [hfix, map_zero, sub_self, sub_self]
    let ρ := ∑ i ∈ D, weight i
    have hsum : (∑ k ∈ Finset.range h, ⟪ρ, b k⟫) = 0 := by
      rw [← inner_sum]
      change ⟪ρ, total⟫ = 0
      rw [htotal, inner_zero_right]
    obtain ⟨p, hph, hp⟩ : ∃ p < h, IsPosRootIn α D (b p) := by
      by_contra! hno
      have hlt (k : ℕ) (hk : k < h) : ⟪ρ, b k⟫ < 0 := by
        have hh := sum_weights_positive weight hwgt hunit ((hsignb k).resolve_left (hno k hk))
        simp only [inner_neg_right, neg_pos] at hh
        exact hh
      have hn := Finset.sum_neg (s := Finset.range h)
        (fun k hk => hlt k (Finset.mem_range.mp hk)) (Finset.nonempty_range_iff.mpr hpos.ne')
      linarith
    obtain ⟨n, hnh, hn⟩ : ∃ n < h, ¬IsPosRootIn α D (b n) := by
      by_contra! hno
      have hh := Finset.sum_pos (s := Finset.range h)
        (fun k hk => sum_weights_positive weight hwgt hunit (hno k (Finset.mem_range.mp hk)))
        (Finset.nonempty_range_iff.mpr hpos.ne')
      change 0 < ∑ k ∈ Finset.range h, ⟪ρ, b k⟫ at hh
      linarith
    obtain ⟨k, hk, hk1⟩ : ∃ k, ¬ IsPosRootIn α D (b k) ∧ IsPosRootIn α D (b (k+1)) := by
      by_contra hno
      have hall (t : ℕ) : ¬ IsPosRootIn α D (b (n+t)) := by
        induction t with
        | zero => simpa using hn
        | succ t ih => exact fun hpos' => hno ⟨n+t, ih, hpos'⟩
      have he := hall (h-n+p)
      rw [show n + (h-n+p) = h+p by omega] at he
      have hb : b (h+p) = b p := by simp [b, h, pow_add, pow_orderOf_eq_one]
      exact he (hb ▸ hp)
    have hbn := (hsignb k).resolve_left hk
    have hbnext : q (b k) = b (k+1) := by simp [b, pow_succ', Module.End.mul_apply]
    have hnot : ¬ IsPosRootIn α D (q (-(b k))) := by
      rw [map_neg, hbnext]
      exact positive_not_negative hli hunit hk1
    obtain ⟨i, hi, he⟩ : ∃ i ∈ D, b (k+1) = seed i := by
      by_cases hxp : IsPosRootIn α D (sx (-(b k)))
      · obtain ⟨i, hiy, hei⟩ := colour_crossing hY hcol.2.2.2 hli hunit hsign hxp hnot
        have hix : i ∉ X := fun hi => Finset.disjoint_left.mp hcol.2.1 hi hiy
        have hh := congrArg sy hei
        change q (-(b k)) = sy (α i) at hh
        rw [map_neg, hbnext, colour_negates Y hunit hcol.2.2.2 hiy] at hh
        refine ⟨i, hY hiy, ?_⟩
        simpa only [hseed i (hY hiy), hix, ite_false] using neg_injective hh
      · obtain ⟨i, hix, hei⟩ := colour_crossing hX hcol.2.2.1 hli hunit hsign hbn hxp
        have hh : b k = -α i := neg_eq_iff_eq_neg.mp hei
        refine ⟨i, hX hix, ?_⟩
        rw [← hbnext, hh]
        change sy (sx (-α i)) = seed i
        rw [map_neg, colour_negates X hunit hcol.2.2.1 hix, neg_neg]
        simpa [hix] using (hseed i (hX hix)).symm
    let t := (k+1) % h
    have hts : (q ^ t) a = seed i := by simpa only [t, h, pow_mod_orderOf, b] using he
    have hback : (q ^ (h-t)) (seed i) = a := by
      rw [← hts, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel (Nat.mod_lt _ hpos).le]
      simp only [h, pow_orderOf_eq_one, Module.End.one_apply]
    exact ⟨i, hi, (h-t) % h, Nat.mod_lt _ hpos, by simpa only [h, pow_mod_orderOf] using hback.symm⟩
  · rintro ⟨i, hi, k, _, rfl⟩
    by_cases hix : i ∈ X
    · have hh := hsign _ (inW_mul (inW_pow hqW k) hyW) i hi
      rw [hseed i hi, ite_eq_left hix]
      exact hh
    · have hh := hsign _ (inW_pow hqW k) i hi
      simpa only [hseed i hi, hix, ite_false] using hh

theorem dominant_word_height {D : Finset ι} (hunit : ∀ i, ‖α i‖ = 1)
    (weight : ι → V) (hwgt : ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0)
    (l : List ι) (hl : ∀ i ∈ l, i ∈ D)
    (hprefix : ∀ p i s, l = p ++ i :: s → IsPosRootIn α D (((p.map fun j => sref (α j)).prod) (α i)))
    (x : V) (hdom : ∀ i ∈ D, 0 ≤ ⟪α i, x⟫) :
    let ρ := ∑ i ∈ D, weight i
    let g := (l.map fun i => sref (α i)).prod
    ⟪ρ, g x⟫ ≤ ⟪ρ, x⟫ ∧ (∀ j ∈ l, 0 < ⟪α j, x⟫ → ⟪ρ, g x⟫ < ⟪ρ, x⟫) := by
  intro ρ g
  let F (t : List ι) := ⟪ρ, ((t.map fun i => sref (α i)).prod) x⟫
  have hmon (t : List ι) : ∀ p, l = p ++ t →
      F l ≤ F p ∧ (∀ j ∈ t, 0 < ⟪α j, x⟫ → F l < F p) := by
    induction t with
    | nil => intro p hp; simp_all
    | cons j t ih =>
      intro p hp
      have hn := ih (p ++ [j]) (by simpa using hp)
      have hj := hl j (by simp [hp])
      have hstep : F p - F (p ++ [j]) =
          (2 * ⟪α j, x⟫) * ⟪ρ, ((p.map fun u => sref (α u)).prod) (α j)⟫ := by
        simp [F, List.map_append, List.prod_append, Module.End.mul_apply, sref_apply_unit (hunit j),
          inner_sub_right, real_inner_smul_right]
      have hpos := sum_weights_positive weight hwgt hunit (hprefix p j t hp)
      change 0 < ⟪ρ, ((p.map fun u => sref (α u)).prod) (α j)⟫ at hpos
      have hweak : F (p ++ [j]) ≤ F p := sub_nonneg.mp
        (hstep ▸ mul_nonneg (mul_nonneg (by norm_num) (hdom j hj)) hpos.le)
      refine ⟨hn.1.trans hweak, ?_⟩
      intro u hu hu'
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hn.1.trans_lt (sub_pos.mp (hstep ▸ mul_pos (mul_pos (by norm_num) hu') hpos))
      · exact (hn.2 u hu hu').trans_le hweak
  exact hmon l [] rfl

theorem backwards_word {D : Finset ι} (hunit : ∀ i, ‖α i‖ = 1)
    {g : Module.End ℝ V} (hg : InW α D g) : ∃ t, InW α D t ∧ t * g = 1 := by
  obtain ⟨l, hl, rfl⟩ := hg
  induction l with
  | nil => exact ⟨1, ⟨[], by simp, rfl⟩, rfl⟩
  | cons i l ih =>
    obtain ⟨t, ht, hcan⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    have hi : InW α D (sref (α i)) := ⟨[i], by simpa using hl i (by simp), by simp⟩
    refine ⟨t * sref (α i), inW_mul ht hi, ?_⟩
    simp only [List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc (sref (α i)) (sref (α i)),
      sref_square (hunit i), one_mul, hcan]

/-- Distinct fundamental weights in the closed chamber lie in distinct
parabolic-group orbits. -/
theorem weight_label_unique {D : Finset ι} (hli : LinearIndependent ℝ α)
    (hunit : ∀ i, ‖α i‖ = 1)
    (hsign : ∀ w, InW α D w → ∀ i ∈ D,
      IsPosRootIn α D (w (α i)) ∨ IsPosRootIn α D (-(w (α i))))
    (weight : ι → V) (hwgt : ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0)
    {w : Module.End ℝ V} (hw : InW α D w) {i j : ι} (hi : i ∈ D) (hj : j ∈ D)
    (he : w (weight i) = weight j) : i = j := by
  let ρ := ∑ u ∈ D, weight u
  have dom (u : ι) (hu : u ∈ D) (k : ι) (hk : k ∈ D) : 0 ≤ ⟪α k, weight u⟫ := by
    rw [hwgt u hu k hk]; split <;> norm_num
  obtain ⟨l, hl, hw', hpre⟩ := positive_word hli hunit hsign hw
  have hf := dominant_word_height hunit weight hwgt l hl hpre (weight i) (dom i hi)
  obtain ⟨t, ht, hback⟩ := backwards_word hunit hw
  obtain ⟨r, hr, ht', hpre'⟩ := positive_word hli hunit hsign ht
  have hb := (dominant_word_height hunit weight hwgt r hr hpre' (weight j) (dom j hj)).1
  have htw : t (weight j) = weight i := by rw [← he, ← Module.End.mul_apply, hback, Module.End.one_apply]
  dsimp only at hf hb
  rw [← ht', htw] at hb
  rw [← hw', he] at hf
  have hnot : i ∉ l := fun h => (hf.2 i h (by rw [hwgt i hi i hi]; norm_num)).not_ge hb
  have hfix : w (weight i) = weight i := by
    rw [hw']
    apply word_fixed
    intro k hk
    have hne : k ≠ i := fun hh => hnot (hh ▸ hk)
    simp [sref, hwgt i hi k (hl k hk), hne]
  by_contra hij
  have htest := congrArg (fun z => ⟪α i, z⟫) (hfix.symm.trans he)
  change ⟪α i, weight i⟫ = ⟪α i, weight j⟫ at htest
  simp [hwgt i hi i hi, hwgt j hj i hi, hij] at htest

/-- A Coxeter power fixing one fundamental weight fixes all of them: the
dominant vector 2ωᵢ - αᵢ has positive pairing at every neighbour of i. -/
theorem weight_period {D X Y : Finset ι} (hconn : Connected α D)
    (hcol : AreColourClasses α D X Y) (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (hsign : ∀ w, InW α D w → ∀ i ∈ D,
      IsPosRootIn α D (w (α i)) ∨ IsPosRootIn α D (-(w (α i))))
    (weight : ι → V) (hwgt : ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0)
    (n : ℕ) {i : ι} (hi : i ∈ D) :
    let sx := (X.toList.map fun u => sref (α u)).prod
    let sy := (Y.toList.map fun u => sref (α u)).prod
    let q := sy * sx
    (q ^ n) (weight i) = weight i → q ^ n = 1 := by
  intro sx sy q hfix
  have hqW : InW α D q := by
    obtain ⟨l, _, hl, he⟩ := bipartite_is_coxeter hcol
    exact ⟨l, fun u hu => (hl u).mp hu, he⟩
  let g := q ^ n
  have hgW : InW α D g := inW_pow hqW n
  have hcomm (z : V) : g (q z) = q (g z) := by
    change (q ^ n) (q z) = q ((q^n) z)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']
  have hsimp (u : ι) (hu : u ∈ D) (hwu : g (weight u) = weight u) : g (α u) = α u := by
    have hseed := bipartite_seeds hcol hunit weight hwgt u hu
    change weight u - q (weight u) = (if u ∈ X then sy (α u) else α u) at hseed
    have hh := congrArg g hseed
    change g (weight u - q (weight u)) = _ at hh
    rw [map_sub, hcomm, hwu, hseed] at hh
    by_cases hux : u ∈ X
    · simp only [hux, ite_true] at hh
      have hq : q (α u) = -(sy (α u)) := by
        change sy (sx (α u)) = _
        rw [show sx (α u) = -α u from colour_negates X hunit hcol.2.2.1 hux, map_neg]
      apply inW_injective hunit hqW
      rw [← hcomm, hq, map_neg, ← hh]
    · simpa only [hux, ite_false] using hh.symm
  obtain ⟨l, hl, he, hpre⟩ := positive_word hli hunit hsign hgW
  have spread {u v : ι} (hadj : AdjIn α (D : Set ι) u v)
      (hu : g (weight u) = weight u) : g (weight v) = weight v := by
    let z := (2 : ℝ) • weight u - α u
    have hz : g z = z := by simp only [z, map_sub, map_smul, hu, hsimp u hadj.1 hu]
    have hdom (k) (hk : k ∈ D) : 0 ≤ ⟪α k, z⟫ := by
      simp only [z, inner_sub_right, real_inner_smul_right, hwgt u hadj.1 k hk]
      by_cases hku : k = u
      · subst k; simp [hunit]
      · simp only [hku, ite_false, mul_zero, zero_sub, neg_nonneg]
        rcases inner_of_coxeter_angles hunit hang hku with hz | hb <;> linarith
    have hb : 0 < ⟪α v, z⟫ := by
      have hne : v ≠ u := hadj.2.2.1.symm
      have hno : ⟪α v, α u⟫ ≠ 0 := by rw [real_inner_comm]; exact hadj.2.2.2
      have hh := (inner_of_coxeter_angles hunit hang hne).resolve_left hno
      simp only [z, inner_sub_right, real_inner_smul_right, hwgt u hadj.1 v hadj.2.1,
        hne, ite_false, mul_zero, zero_sub, neg_pos]
      linarith
    have havoid : v ∉ l := by
      intro hv
      have hh := (dominant_word_height hunit weight hwgt l hl hpre z hdom).2 v hv hb
      rw [← he, hz] at hh
      exact lt_irrefl _ hh
    rw [he]
    apply word_fixed
    intro k hk
    have hne : k ≠ v := fun hkv => havoid (hkv ▸ hk)
    simp [sref, hwgt v hadj.2.1 k (hl k hk), hne]
  apply inW_eq_one_of_fixes hunit hgW
  intro j hj
  apply hsimp j hj
  have hr := hconn.2 i hi j hj
  clear hj
  induction hr with
  | refl => exact hfix
  | tail _ hadj ih => exact spread hadj ih

theorem inW_preserves_span {D : Finset ι} (hunit : ∀ i, ‖α i‖ = 1)
    {g : Module.End ℝ V} (hg : InW α D g) {x : V} (hx : x ∈ Submodule.span ℝ (α '' (D : Set ι))) :
    g x ∈ Submodule.span ℝ (α '' (D : Set ι)) := by
  obtain ⟨l, hl, rfl⟩ := hg
  simpa only [sub_add_cancel] using Submodule.add_mem _ (word_sub_mem_span (D : Set ι) l hunit hl x) hx

theorem seed_power_injective {D X Y : Finset ι} (hconn : Connected α D)
    (hcol : AreColourClasses α D X Y) (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (hsign : ∀ w, InW α D w → ∀ i ∈ D,
      IsPosRootIn α D (w (α i)) ∨ IsPosRootIn α D (-(w (α i))))
    (weight : ι → V) (hspan : ∀ i ∈ D, weight i ∈ Submodule.span ℝ (α '' (D : Set ι)))
    (hwgt : ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0) :
    let sx := (X.toList.map fun u => sref (α u)).prod
    let sy := (Y.toList.map fun u => sref (α u)).prod
    let q := sy * sx
    let h := orderOf q
    let seed := fun i => weight i - q (weight i)
    0 < h → ∀ i ∈ D, ∀ j ∈ D, ∀ k l : ℕ,
      ((q ^ k) (seed i) = (q ^ l) (seed j)) ↔ i = j ∧ k % h = l % h := by
  intro sx sy q h seed hpos i hi j hj k l
  have hc : IsCoxeterElement α D q := bipartite_is_coxeter hcol
  have hqW : InW α D q := by
    obtain ⟨t, _, ht, he⟩ := hc
    exact ⟨t, fun u hu => (ht u).mp hu, he⟩
  have hdiff (r : ℕ) (s : ι) : (q ^ r) (seed s) = (q ^ r) (weight s) - q ((q ^ r) (weight s)) := by
    simp only [seed, map_sub]
    rw [← Module.End.mul_apply, ← Module.End.mul_apply q (q^r), ← pow_succ, ← pow_succ']
  constructor
  · intro he
    have hwt := coxeter_difference_injective hc hli hunit
      (inW_preserves_span hunit (inW_pow hqW k) (hspan i hi))
      (inW_preserves_span hunit (inW_pow hqW l) (hspan j hj)) ((hdiff k i).symm.trans (he.trans (hdiff l j)))
    let n := h - l % h
    have hh : q ^ n * q ^ l = 1 := by
      conv_lhs => rhs; rw [← pow_mod_orderOf q l]
      rw [← pow_add, show n + l % orderOf q = h from Nat.sub_add_cancel (Nat.mod_lt l hpos).le,
        pow_orderOf_eq_one]
    have hact : (q ^ (n+k)) (weight i) = weight j := by
      rw [pow_add, Module.End.mul_apply, hwt, ← Module.End.mul_apply, hh, Module.End.one_apply]
    have hij := weight_label_unique hli hunit hsign weight hwgt (inW_pow hqW (n+k)) hi hj hact
    subst j
    have hid : q ^ (n+k) = 1 := weight_period hconn hcol hli hunit hang hsign weight hwgt (n+k) hi hact
    have hpow : q ^ k = q ^ l := by
      have hcomm : q ^ l * q ^ n = 1 := by rw [← pow_add, Nat.add_comm, pow_add, hh]
      rw [pow_add] at hid
      calc
        _ = (q ^ l * q ^ n) * q ^ k := by rw [hcomm, one_mul]
        _ = q ^ l := by rw [mul_assoc, hid, mul_one]
    exact ⟨rfl, (isOfFinOrder_iff_pow_eq_one.mpr ⟨h, hpos, pow_orderOf_eq_one q⟩).pow_eq_pow_iff_modEq.mp hpow⟩
  · rintro ⟨rfl, hm⟩
    have he : q ^ k = q ^ l := by
      rw [← pow_mod_orderOf q k, ← pow_mod_orderOf q l, show k % orderOf q = l % orderOf q from hm]
    rw [he]

theorem opposition_on_weights {D : Finset ι} {w0 : Module.End ℝ V} {τ : ι → ι}
    (hw : InW α D w0) (hτ : IsOppositionAuto α D w0 τ)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (weight : ι → V) (hspan : ∀ i ∈ D, weight i ∈ Submodule.span ℝ (α '' (D : Set ι)))
    (hwgt : ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0)
    (i : ι) (hi : i ∈ D) : w0 (weight i) = -weight (τ i) := by
  have hinj {a b : ι} (ha : a ∈ D) (hb : b ∈ D) (hh : τ a = τ b) : a = b := by
    apply hli.injective
    apply inW_injective hunit hw
    exact neg_injective ((hτ.2 a ha).trans ((congrArg α hh).trans (hτ.2 b hb).symm))
  let p (a : D) : D := ⟨τ a, hτ.1 a a.property⟩
  have hsur : Function.Surjective p := Finite.surjective_of_injective (fun a b hh =>
    Subtype.ext (hinj a.property b.property (congrArg Subtype.val hh)))
  let z := w0 (weight i) + weight (τ i)
  have ho (j : ι) (hj : j ∈ D) : ⟪α j, z⟫ = 0 := by
    obtain ⟨k, hk⟩ := hsur ⟨j, hj⟩
    have hkj : τ k = j := congrArg Subtype.val hk
    have he : ⟪α j, w0 (weight i)⟫ = -⟪α k, weight i⟫ := by
      rw [← hkj, ← hτ.2 k k.property, inner_neg_left, inW_inner hw hunit]
    simp only [z, inner_add_right, he, hwgt i hi k k.property, hwgt (τ i) (hτ.1 i hi) j hj]
    by_cases hh : (k : ι) = i
    · simp [hh, ← hkj]
    · have hne : j ≠ τ i := fun hh' => hh (hinj k.property hi (hkj.trans hh'))
      simp [hh, hne]
  have hz : ∀ x ∈ Submodule.span ℝ (α '' (D : Set ι)), ⟪x, z⟫ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact ho j hj
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul r x _ hx => simp [real_inner_smul_left, hx]
  exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp
    (hz z (Submodule.add_mem _ (inW_preserves_span hunit hw (hspan i hi)) (hspan _ (hτ.1 i hi)))))

theorem seed_half_turn {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
    (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    {w0 : Module.End ℝ V} {τ : ι → ι} (hw : InW α D w0) (hτ : IsOppositionAuto α D w0 τ)
    (hsign : ∀ w, InW α D w → ∀ i ∈ D,
      IsPosRootIn α D (w (α i)) ∨ IsPosRootIn α D (-(w (α i))))
    (weight : ι → V) (hspan : ∀ i ∈ D, weight i ∈ Submodule.span ℝ (α '' (D : Set ι)))
    (hwgt : ∀ i ∈ D, ∀ j ∈ D, ⟪α j, weight i⟫ = if j = i then (1/2 : ℝ) else 0) :
    let sx := (X.toList.map fun u => sref (α u)).prod
    let sy := (Y.toList.map fun u => sref (α u)).prod
    let q := sy * sx
    let h := orderOf q
    let seed := fun i => weight i - q (weight i)
    0 < h →
    (∀ a, (IsPosRootIn α D a ∨ IsPosRootIn α D (-a)) ↔
      ∃ i ∈ D, ∃ k < h, a = (q ^ k) (seed i)) →
    (∀ i ∈ D, ∀ j ∈ D, ∀ k l : ℕ,
      ((q ^ k) (seed i) = (q ^ l) (seed j)) ↔ i = j ∧ k % h = l % h) →
    h % 2 = 0 → ∀ i ∈ D, (q ^ (h/2)) (seed (τ i)) = -seed i := by
  intro sx sy q h seed hpos hcover horb hev i hi
  have hc : IsCoxeterElement α D q := bipartite_is_coxeter hcol
  have hqW : InW α D q := by
    obtain ⟨l, _, hl, he⟩ := hc
    exact ⟨l, fun u hu => (hl u).mp hu, he⟩
  have hs := (hcover (seed i)).mpr ⟨i, hi, 0, hpos, by simp⟩
  have hneg : IsPosRootIn α D (-seed i) ∨ IsPosRootIn α D (-(-seed i)) := by
    simpa only [neg_neg] using hs.symm
  obtain ⟨j, hj, t, ht, he⟩ := (hcover (-seed i)).mp hneg
  have htseed := he.symm
  have hdiff : (q^t) (seed j) = (q^t) (weight j) - q ((q^t) (weight j)) := by
    simp only [seed, map_sub]
    rw [← Module.End.mul_apply, ← Module.End.mul_apply q (q^t), ← pow_succ, ← pow_succ']
  have hwt : (q^t) (weight j) = -weight i := by
    apply coxeter_difference_injective hc hli hunit (inW_preserves_span hunit (inW_pow hqW t) (hspan j hj))
      (Submodule.neg_mem _ (hspan i hi))
    change (q^t) (weight j) - q ((q^t) (weight j)) = -weight i - q (-weight i)
    rw [← hdiff, htseed, map_neg]
    simp [seed, sub_eq_add_neg, add_comm]
  have hlabel : j = τ i := by
    apply weight_label_unique hli hunit hsign weight hwgt (inW_mul hw (inW_pow hqW t)) hj (hτ.1 i hi)
    rw [Module.End.mul_apply, hwt, map_neg, opposition_on_weights hw hτ hli hunit weight hspan hwgt i hi, neg_neg]
  have htn : t ≠ 0 := by
    rintro rfl
    have hp := congrArg (fun z => ⟪α i, z⟫) hwt
    change ⟪α i, weight j⟫ = ⟪α i, -weight i⟫ at hp
    simp only [inner_neg_right, hwgt i hi i hi, hwgt j hj i hi] at hp
    split at hp <;> norm_num at hp
  let e (u : ι) : ℕ := if u ∈ X then 1 else 0
  have hf (u : ι) (hu : u ∈ D) : (q ^ e u) (sy (seed u)) = -seed u :=
    weight_seed_flip hcol hunit weight hwgt u hu
  have hx2 : sx * sx = 1 := by simpa only [pow_two] using colour_square X hunit hcol.2.2.1
  have hy2 : sy * sy = 1 := by simpa only [pow_two] using colour_square Y hunit hcol.2.2.2
  have hr := DFunLike.congr_fun (bipartite_power_reverse sx sy hx2 hy2 t) (seed j)
  change (q^t) (sy ((q^t) (seed j))) = sy (seed j) at hr
  rw [htseed, map_neg, map_neg] at hr
  have hr' : (q^t) (sy (seed i)) = -sy (seed j) := neg_eq_iff_eq_neg.mp hr
  have heq : (q^(2*t+e j)) (seed j) = (q^(e i)) (seed j) := calc
    _ = (q^(t+e j)) ((q^t) (seed j)) := by rw [← Module.End.mul_apply, ← pow_add]; congr 2 <;> omega
    _ = -(q^(t+e j)) (seed i) := by rw [htseed, map_neg]
    _ = (q^(t+e j)) ((q^(e i)) (sy (seed i))) := by rw [hf i hi, map_neg]
    _ = (q^(e i)) ((q^(e j)) ((q^t) (sy (seed i)))) := by
      rw [← Module.End.mul_apply (q ^ e j) (q ^ t), ← pow_add,
        ← Module.End.mul_apply (q ^ e i) (q ^ (e j + t)), ← pow_add,
        ← Module.End.mul_apply (q ^ (t + e j)) (q ^ e i), ← pow_add,
        show t + e j + e i = e i + (e j + t) by omega]
    _ = (q^(e i)) (seed j) := by rw [hr', map_neg, hf j hj, neg_neg]
  have hm := ((horb j hj j hj _ _).mp heq).2
  have hsmall (u : ι) : e u ≤ 1 := by dsimp only [e]; split <;> decide
  have hei := hsmall i
  have hej := hsmall j
  have heh : e i < h := by omega
  rw [Nat.mod_eq_of_lt heh] at hm
  have hge : h ≤ 2*t+e j := by
    by_contra! hh
    rw [Nat.mod_eq_of_lt hh] at hm
    omega
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (show 2*t+e j-h < h by omega)] at hm
  have htime : t = h/2 := by omega
  simpa only [← hlabel, ← htime] using htseed

end ParabolicCount

theorem parabolicCountFormula : LSC31U.T8Statement := by
  intro V _ _ ι _ _ α hli hunit hang D X Y hconn hcol w0 τ c hw0 hτ hc v hv
  obtain ⟨weight, hspan, hwgt⟩ := ParabolicCount.exists_parabolic_weights D hli
  have hsign := ParabolicCount.root_signs_of_angles D hunit hang
  have hcox := ParabolicCount.bipartite_is_coxeter hcol
  obtain ⟨l, _, hl, he⟩ := hcox
  have hpos := ParabolicCount.finite_order_of_root_signs hw0 hli hunit hsign
    ⟨l, fun u hu => (hl u).mp hu, he⟩
  have hcover := ParabolicCount.bipartite_orbit_coverage hcol hli hunit hsign weight hwgt hpos
  have horb := ParabolicCount.seed_power_injective hconn hcol hli hunit hang hsign weight hspan hwgt hpos
  exact ParabolicCount.parabolic_formula_of_root_orbits hcol hli hunit hang hw0 hτ hc hv
    weight hspan hwgt hsign hpos hcover horb
    (ParabolicCount.seed_half_turn hcol hli hunit hw0.1 hτ hsign weight hspan hwgt hpos hcover horb)

open Classical in
theorem support_of_dominant_fixed (F : DiagramData α) {L : Finset ι} (sub : L ⊆ F.D)
    {w : Module.End ℝ V} (hw : InW α (L : Set ι) w) (x : V) (fix : w x=x)
    (dom : ∀ i ∈ L, 0 ≤ ⟪α i,x⟫) :
    InW α ((L.filter fun i => ⟪α i,x⟫=0 : Finset ι) : Set ι) w := by
  classical
  obtain ⟨d,height⟩ := positive_root_halfspace F
  have signed (g) (hg : InW α (L : Set ι) g) (i) (hi : i ∈ L) :
      IsPosRootIn α L (g (α i)) ∨ IsPosRootIn α L (-g (α i)) := by
    have m := preserves_parSpan hg (Submodule.subset_span ⟨i,hi,rfl⟩)
    rcases signed_root F (word_mono sub hg) (sub hi) with h|h
    · exact Or.inl ((positive_root_restriction F sub _).mpr ⟨h,m⟩)
    · exact Or.inr ((positive_root_restriction F sub _).mpr ⟨h,(parSpan α L).neg_mem m⟩)
  obtain ⟨l,hl,prod,positivePrefix⟩ := ParabolicCount.positive_word F.independent F.unit signed hw
  let value (p : List ι) := ⟪((p.map fun i => sref (α i)).prod) x,d⟫
  have step (p : List ι) (i) (s : List ι) (eq : l=p++i::s) :
      value (p++[i]) = value p - (2*⟪α i,x⟫) * ⟪((p.map fun j => sref (α j)).prod) (α i),d⟫ := by
    simp only [value,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,Module.End.mul_apply,ParabolicCount.sref_apply_unit (F.unit i),map_sub,map_smul,
      inner_sub_left,real_inner_smul_left]
  have total : value l = value [] := by simp [value,←prod,fix]
  have descend (s : List ι) : ∀ p, l=p++s → value l ≤ value p ∧
      (value l = value p → ∀ j ∈ s, ⟪α j,x⟫=0) := by
    induction s with
    | nil => intro p eq; simp_all
    | cons i s ih =>
      intro p eq
      obtain ⟨le,zero⟩ := ih (p++[i]) (by simpa using eq)
      have step := step p i s eq
      have pos := height _ ((positive_root_restriction F sub _).mp (positivePrefix p i s eq)).1
      have nonneg := dom i (hl i (by simp [eq]))
      have rel : value (p++[i]) ≤ value p := by rw [step]; nlinarith
      refine ⟨le.trans rel,?_⟩
      intro same j hj
      have atNext : value l = value (p++[i]) := le_antisymm le (rel.trans same.ge)
      rcases List.mem_cons.mp hj with rfl|h
      · rw [←atNext,same] at step
        rcases (mul_eq_zero.mp (by linarith : (2*⟪α j,x⟫) * _ = 0)).resolve_right pos.ne' with e
        linarith
      · exact zero atNext j h
  exact ⟨l,fun i hi => Finset.mem_filter.mpr ⟨hl i hi,(descend l [] rfl).2 total i hi⟩,prod⟩

theorem normal_form_within_support (F : DiagramData α) {L : Finset ι} (sub : L ⊆ F.D)
    {w : Module.End ℝ V} (hw : InW α (L : Set ι) w) :
    ∃ M t, M ⊆ L ∧ IsNormalForm α F.D M w t := by
  classical
  let H := LinearMap.ker (w-1)
  obtain ⟨u,hu,regular⟩ := regular_in_subspace F H
  have fu : w u=u := sub_eq_zero.mp hu
  let W := {g | InW α (L : Set ι) g}
  have fin : W.Finite := (group_finite F).subset fun _ h => word_mono sub h
  obtain ⟨d,pair⟩ := pairing_vector F (fun _ => 1)
  obtain ⟨q,hq,best⟩ := Set.exists_max_image W (fun g => ⟪g u,d⟫) fin ⟨1,word_one⟩
  obtain ⟨k,hk,kq,qk⟩ := word_inverse F.unit hq
  let t := q*w*k
  have tw : InW α (L : Set ι) t := word_mul (word_mul hq hw) hk
  have tq : t*q=q*w := by simp [t,mul_assoc,kq]
  have wk : w*k=k*t := by simp [t,←mul_assoc,kq]
  have fx : t (q u)=q u := (congrArg (fun f : Module.End ℝ V => f u) tq).trans (congrArg q fu)
  have dom (i) (hi : i ∈ L) : 0 ≤ ⟪α i,q u⟫ := by
    have e := best (sref (α i)*q) (word_mul ⟨[i],by simpa using hi,by simp⟩ hq)
    change ⟪sref (α i) (q u),d⟫ ≤ ⟪q u,d⟫ at e
    rw [ParabolicCount.sref_apply_unit (F.unit i),inner_sub_left,real_inner_smul_left,pair i (sub hi)] at e
    linarith
  let M := L.filter fun i => ⟪α i,q u⟫=0
  have mL : M ⊆ L := Finset.filter_subset ..
  have tm : InW α (M : Set ι) t := support_of_dominant_fixed F sub tw _ fx dom
  have back (z) : q (k z)=z := congrArg (fun f : Module.End ℝ V => f z) qk
  have ip := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) q).mp (word_norm F.unit hq)
  refine ⟨M,t,mL,mL.trans sub,⟨q,word_mono sub hq,tq⟩,tm,?_⟩
  intro z
  constructor
  · intro fz i hi
    obtain ⟨iL,orth⟩ := Finset.mem_filter.mp hi
    have kz : k z ∈ H := sub_eq_zero.mpr ((congrArg (fun f : Module.End ℝ V => f z) wk).trans (congrArg k fz))
    have zero : ⟪k (α i),u⟫=0 := by rw [←ip,back]; exact orth
    have all : ⟪k (α i),k z⟫=0 := by
      rcases signed_root F (word_mono sub hk) (sub iL) with h|h
      · exact (regular _ h).mp zero _ kz
      · have eq := (regular _ h).mp (by rw [inner_neg_left,zero,neg_zero]) _ kz
        simpa only [inner_neg_left,neg_eq_zero] using eq
    rwa [←ip,back,back] at all
  · exact parabolic_fixes_perpendicular tm

theorem fixed_eq_bot_of_dim_zero (F : DiagramData α) {v : Module.End ℝ V}
    (zero : fixDim α F.D v = 0) : fixedWithin α F.D v = ⊥ := by
  let : FiniteDimensional ℝ (parSpan α F.D) := FiniteDimensional.span_of_finite ℝ (F.D.finite_toSet.image α)
  let : FiniteDimensional ℝ (fixedWithin α F.D v) := Submodule.finiteDimensional_of_le (show fixedWithin α F.D v ≤ parSpan α F.D from inf_le_left)
  exact Submodule.finrank_eq_zero.mp (by exact_mod_cast zero)

theorem normal_value_of_no_negative_eigenspace (F : DiagramData α)
    {u t : Module.End ℝ V} {L : Finset ι} (hn : IsNormalForm α F.D L u t)
    (zero : fixedWithin α F.D (-u)=⊥) : RValueAt α F.J L t (F.J \ L).card := by
  classical
  have z : fixDim α F.D (-u)=0 := by
    change (Module.finrank ℝ (fixedWithin α F.D (-u)) : ℤ)=0
    rw [zero]; simp
  have neg : ConjIn α (F.D : Set ι) (-u) (-t) := by
    obtain ⟨g,hg,e⟩ := hn.2.1
    exact ⟨g,hg,by rw [neg_mul,mul_neg,e]⟩
  have zt := fixed_eq_bot_of_dim_zero F ((fixDim_conj F neg).symm.trans z)
  let comps : Finset (Finset ι) := L.powerset.filter fun (C : Finset ι) => IsComp α (L : Set ι) (C : Set ι)
  have hc (C : Finset ι) : C ∈ comps ↔ IsComp α (L : Set ι) (C : Set ι) :=
    ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (comp_subset h),h⟩⟩
  have existsFactor (C : Finset ι) : ∃ w : Module.End ℝ V, C ∈ comps →
      InW α (C : Set ι) w ∧ ∀ z ∈ parSpan α C, w z=t z := by
    by_cases h : C ∈ comps
    · obtain ⟨w,hw⟩ := component_factor ((hc C).mp h) hn.2.2.1
      exact ⟨w,fun _ => hw⟩
    · exact ⟨1,fun m => (h m).elim⟩
  choose v hv using existsFactor
  refine ⟨comps,v,hc,hv,?_⟩
  rw [Finset.sum_eq_zero,add_zero]
  intro C hC
  let G := componentDiagram F hn.1 ((hc C).mp hC)
  apply nMax_zero_of_negFixed_eq_bot G (hv C hC).1
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨xm,xv⟩ := (negFixed_iff _ _ _).mp hx
  have sub : (C : Set ι) ⊆ F.D := (comp_subset ((hc C).mp hC)).trans hn.1
  have mem : x ∈ fixedWithin α F.D (-t) := (negFixed_iff _ _ _).mpr
    ⟨Submodule.span_mono (Set.image_mono sub) xm,((hv C hC).2 _ xm).symm.trans xv⟩
  rwa [zt] at mem

theorem central_square_commute (F : DiagramData α) {z : Module.End ℝ V}
    (hz : InW α (F.D : Set ι) z) (neg : ∀ x ∈ parSpan α F.D, z x = -x) :
    z*z=1 ∧ ∀ {q : Module.End ℝ V}, InW α (F.D : Set ι) q → q*z=z*q := by
  constructor
  · apply inW_ext_on_span (word_mul hz hz) word_one
    intro x hx
    rw [Module.End.mul_apply,neg _ (preserves_parSpan hz hx),neg _ hx,neg_neg,Module.End.one_apply]
  · intro q hq
    apply inW_ext_on_span (word_mul hq hz) (word_mul hz hq)
    intro x hx
    rw [Module.End.mul_apply,Module.End.mul_apply,neg _ (preserves_parSpan hq hx),neg _ hx,map_neg]

theorem central_parabolic_maximum [Fintype ι] (F : DiagramData α) {z v : Module.End ℝ V}
    (hz : InW α (F.D : Set ι) z) (act : ∀ x ∈ parSpan α F.D, z x = -x)
    (hv : InW α (F.D : Set ι) v) (ell : IsEllipticIn α F.D v) :
    2 * (FStar α F.D z v F.J : ℤ) = fixDim α F.D (-v) + (F.J.card : ℤ) -
      F.K.card - correction F (z*v) := by
  classical
  obtain ⟨sq,comm⟩ := central_square_commute F hz act
  have eq : fixedWithin α F.D (z*v)=fixedWithin α F.D (-v) := by
    ext x
    change (_ ∧ z (v x)-x=0) ↔ (_ ∧ -(v x)-x=0)
    exact and_congr_right fun m => by rw [act _ (preserves_parSpan hv m)]
  have zero : fixedWithin α F.D (-(z*v))=⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨m,ne⟩ := (negFixed_iff _ _ _).mp hx
    change z (v x) = -x at ne
    rw [act _ (preserves_parSpan hv m),neg_inj] at ne
    exact ell _ m ne
  let A := fixDim α F.D (-v) + (F.J.card : ℤ) - F.K.card - correction F (z*v)
  have size (M : Finset ι) (w : Module.End ℝ V) (hn : IsNormalForm α F.D M (z*v) w) :
      2*((F.J \ M).card : ℤ) = A := by
    have h := branchlaw_of_no_negative_eigenspace F zero
      ⟨M,w,hn,normal_value_of_no_negative_eigenspace F hn zero⟩
    have d : fixDim α F.D (z*v)=fixDim α F.D (-v) := congrArg (fun P : Submodule ℝ V => (Module.finrank ℝ P : ℤ)) eq
    have d' : fixDim α F.D (-(z*v))=0 := by change (Module.finrank ℝ (fixedWithin α F.D (-(z*v))) : ℤ)=0; rw [zero]; simp
    simpa only [d,d',add_zero,A] using h
  have lift {u t} (c : ConjIn α (F.D : Set ι) u t) : ConjIn α (F.D : Set ι) (z*u) (z*t) := by
    obtain ⟨q,hq,e⟩ := c
    exact ⟨q,hq,by rw [mul_assoc,e,←mul_assoc,←comm hq,mul_assoc]⟩
  let S := {k : ℕ | ∃ I : Finset ι, I ⊆ F.J ∧ ∃ w, ConjIn α (F.D : Set ι) v w ∧
    InW α ((F.D \ I : Finset ι) : Set ι) (z*w) ∧ k=I.card}
  obtain ⟨M,t,m,hn⟩ := normal_form_within_support F Finset.Subset.rfl (word_mul hz hv)
  have sm : 2*((F.J \ M).card : ℤ)=A := size M t hn
  have hit : (F.J \ M).card ∈ S := by
    have c := lift hn.2.1
    rw [←mul_assoc,sq,one_mul] at c
    refine ⟨_,Finset.sdiff_subset, z*t,c,?_,rfl⟩
    rw [←mul_assoc,sq,one_mul]
    exact word_mono (fun i hi => Finset.mem_sdiff.mpr ⟨m hi,fun h => (Finset.mem_sdiff.mp h).2 hi⟩) hn.2.2.1
  have upper {k : ℕ} (hk : k ∈ S) : k ≤ (F.J \ M).card := by
    obtain ⟨I,sub,w,c,mem,rfl⟩ := hk
    obtain ⟨N,b,lb,norm⟩ := normal_form_within_support F Finset.sdiff_subset mem
    have sz := size N b ⟨norm.1,conj_trans (lift c) norm.2.1,norm.2.2⟩
    have inc : I ⊆ F.J \ N := fun i hi => Finset.mem_sdiff.mpr ⟨sub hi,fun n => (Finset.mem_sdiff.mp (lb n)).2 hi⟩
    have := Finset.card_le_card inc
    omega
  have val : sSup S = (F.J \ M).card := le_antisymm (csSup_le' fun _ => upper)
    (le_csSup ⟨_,fun _ h => upper h⟩ hit)
  change 2 * ((sSup S : ℕ) : ℤ) = A
  rwa [val]

def swapDiagram (F : DiagramData α) : DiagramData α :=
  { F with J := F.K, K := F.J, colours := ⟨(Finset.union_comm ..).trans F.colours.1,
      F.colours.2.1.symm,F.colours.2.2.2,F.colours.2.2.1⟩ }

theorem correction_zero_of_path (F : DiagramData α) (path : IsPathDiagram α F.D)
    (v : Module.End ℝ V) : correction F v=0 := by
  classical
  rw [correction_as_test]
  apply if_neg
  intro h
  obtain ⟨i,m⟩ := correction_branch_location F v h
  have ⟨hi,deg⟩ := Finset.mem_filter.mp m
  have le := degree_le_two_of_path path i hi
  omega

theorem central_count_clauses [Fintype ι] (F : DiagramData α) {z c v : Module.End ℝ V}
    (hz : InW α (F.D : Set ι) z) (act : ∀ x ∈ parSpan α F.D, z x = -x)
    (hc : IsCoxeterElement α F.D c) (hv : InW α (F.D : Set ι) v) :
    (Odd (orderOf c) → nMax α F.D (F.J : Set ι) v = 0) ∧
    (orderOf c % 4=0 → nMax α F.D (F.J : Set ι) v = FStar α F.D z v F.K) ∧
    (orderOf c % 4=2 → nMax α F.D (F.J : Set ι) v = FStar α F.D z v F.J) := by
  have longest : IsLongestIn α F.D z := ⟨hz,fun a ha => by rw [act a (root_mem_span ha),neg_neg]; exact ha⟩
  have opp : IsOppositionAuto α F.D z id :=
    ⟨fun _ h => h,fun i hi => by rw [act _ (Submodule.subset_span ⟨i,hi,rfl⟩),neg_neg]; rfl⟩
  simpa using
    parabolicCountFormula V ι α F.independent F.unit F.angle F.D F.J F.K F.connected F.colours
      z id c longest opp hc v hv

theorem central_parity [Fintype ι] (F : DiagramData α) {z c : Module.End ℝ V}
    (hz : InW α (F.D : Set ι) z) (act : ∀ x ∈ parSpan α F.D, z x = -x)
    (hc : IsCoxeterElement α F.D c) : ¬ Odd (orderOf c) ∧ (orderOf c % 4=0 → F.J.card=F.K.card) := by
  classical
  let G := swapDiagram F
  have count (H : DiagramData α) (same : H.D=F.D) : nMax α H.D (H.J : Set ι) z = H.J.card := by
    have hneg : ∀ x ∈ parSpan α H.D,z x = -x := same.symm ▸ act
    rw [count_when_negates_span H hneg]
    exact InvolutionCount.component_root_count H.independent H.unit H.angle H.connected ⟨H.K,H.colours⟩
      ⟨z,same.symm ▸ hz,hneg⟩
  have cJ := central_count_clauses F hz act hc hz
  have cK := central_count_clauses G hz act hc hz
  have j := count F rfl
  have k := count G rfl
  change nMax α F.D (F.K : Set ι) z=F.K.card at k
  constructor
  · intro odd
    have ej := j.symm.trans (cJ.1 odd)
    have ek := k.symm.trans (cK.1 odd)
    have size := Finset.card_union_of_disjoint F.colours.2.1
    rw [F.colours.1,ej,ek] at size
    have pos := (show F.D.Nonempty from F.connected.1).card_pos
    omega
  · intro h
    have sq := (central_square_commute F hz act).1
    have eq := j.symm.trans (cJ.2.1 h)
    rw [eq]
    unfold FStar
    apply le_antisymm (csSup_le' ?_) (le_csSup ?_ ?_)
    · rintro _ ⟨I,sub,_,_,_,rfl⟩; exact Finset.card_le_card sub
    · refine ⟨F.K.card,?_⟩
      rintro _ ⟨I,sub,_,_,_,rfl⟩; exact Finset.card_le_card sub
    · exact ⟨F.K,Finset.Subset.rfl,z,⟨1,word_one,by simp⟩,sq.symm ▸ word_one,rfl⟩

end HXSUMIDAux
